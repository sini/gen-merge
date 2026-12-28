"""Differential scheduling and failure controls against the reviewed indexed judge."""

import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

SRC = Path(__file__).resolve().parent
INDEX = "ed7001add74529cd90f2791149523dad324736b6"
REAL = shutil.which("jq")
assert REAL and __debug__
SHIM = r"""#!/usr/bin/env python3
import json,os,sys,subprocess
args = sys.argv[1:]
fault = os.environ["FAULT"]
if fault == "missing":
    sys.exit(127)
if args[0] == "-jn":
    plan = json.loads(args[9])
    files = args[12:-2:3]
    startup = bool(files) and "/chunk/" not in files[0]
    entry = ["startup"] if startup else ["batch", len(plan), len(files)]
elif args[0] == "-rn":
    entry = ["direct" if any(x.endswith("/old") for x in args) else "startup"]
else:
    entry = ["reference"]
with open(os.environ["CALLS"],"a") as out:
    print(json.dumps(entry),file=out)
cmd = [os.environ["JQ_REAL"], *args]
if entry[0]=="startup" and fault=="startup":
    sys.exit(5)
if entry[0]!="batch" or not fault:
    os.execv(cmd[0],cmd)
p = subprocess.run(cmd,stdout=subprocess.PIPE)
if p.returncode: sys.exit(p.returncode)
data = p.stdout
if fault=="error":
    sys.stdout.buffer.write(data[:7])
    sys.exit(5)
if fault=="truncate": data=data[:-1]
if fault=="drop": data=data[data.index(b"\n")+1:]; data=data[sum(map(int,p.stdout.split(b"\n",1)[0].split()[1:])):]
if fault=="append": data+=b"0 0 0\n"
if fault=="reorder": data=b"1"+data[1:]
sys.stdout.buffer.write(data)
"""


def main(d):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=d, text=True).strip()

    git("init", "-qb", "main")
    git("config", "user.name", "fixture")
    git("config", "user.email", "fixture@example.invalid")
    git("config", "commit.gpgsign", "false")
    old, new, tools, ci = [d / n for n in ("parent", "candidate", "tools", "ci")]
    for folder in (old, new, tools, ci):
        folder.mkdir()
    for name in ("modules-sh-ratchet.sh", "modules-sh-ratchet.jq", "ratchet-index.py"):
        (old / name).write_bytes(subprocess.check_output(["git", "show", INDEX + ":ci/" + name], cwd=SRC))
        shutil.copyfile(SRC / name, new / name)
    assert (old / "modules-sh-ratchet.jq").read_bytes() == (new / "modules-sh-ratchet.jq").read_bytes()
    driver = new / "ratchet-compare.py"
    source = (SRC / driver.name).read_text()
    driver.write_text(source)
    (tools / "jq").write_text(SHIM)
    (tools / "jq").chmod(0o755)
    trace = d / "trace"

    def run(arm, fault=""):
        trace.write_text("")
        env = dict(
            os.environ,
            PATH=str(tools) + os.pathsep + os.environ["PATH"],
            FAULT=fault,
            CALLS=str(trace),
            JQ_REAL=REAL,
            PYTHONDONTWRITEBYTECODE="1",
        )
        env.pop("GITHUB_EVENT_PATH", None)
        if arm == old and not fault:
            env["PATH"] = os.environ["PATH"]
        r = subprocess.run(["bash", arm / "modules-sh-ratchet.sh"], cwd=d, env=env, capture_output=True, timeout=90)
        return r, [json.loads(x) for x in trace.read_text().splitlines()]

    def count(calls, chunks, direct=0):
        assert [x[1:] for x in calls if x[0] == "batch"] == chunks, calls
        assert calls.count(["direct"]) == direct, calls
        assert calls.count(["startup"]) == 6, calls

    def pair(label, chunks, rc=0, direct=0, fault=""):
        p, _ = run(old)
        r, calls = run(new, fault)
        assert p.returncode == r.returncode == rc and p.stdout == r.stdout, (label, p, r)
        count(calls, chunks, direct)
        print(label, rc, chunks, "direct", direct)
        return r

    def change(value, verdict="PASS", evaluator="e", kind="item"):
        return json.dumps(
            dict(key={"kind": kind}, verdict=verdict, perf={evaluator: {"gen": {"bytes": value, "thunks": value}}}),
            ensure_ascii=False,
        )

    def commit(msg):
        git("add", "-A", "--", "ci", "lib")
        git("commit", "-qm", msg)
        return git("rev-parse", "HEAD")

    def branch(name):
        git("checkout", "-qb", name, base)

    (d / "lib").mkdir()
    (d / "lib/default.nix").write_text("{}")
    refs = ("nixpkgs", "home-manager", "flake-parts-src", "nix-fast-build", "hercules-ci-effects")
    nodes = {k: {"locked": {"rev": "a" * 40}} for k in refs}
    nodes["root"] = {"inputs": {k: k for k in refs}}
    nodes["member"] = {"locked": {"owner": "sini", "repo": "gen-example", "rev": "a" * 40}}
    (ci / "flake.lock").write_text(json.dumps({"root": "root", "nodes": nodes}))
    for name in ("modules-sh", "hm-bar", "nixos-bar", "fp-bar"):
        (ci / (name + "-baseline.jsonl")).write_text(change(40))
    reg = ci / "nixos-bar-baseline.jsonl"
    base = commit("base")
    for n in range(39, 6, -1):
        reg.write_text(change(n))
        commit("lower")
    chunks = [[1, 2]] * 33
    pair("33 pairs", chunks)
    p, calls = run(old, "count")
    assert p.returncode == 0 and calls.count(["direct"]) == 66
    try:
        count(calls, chunks)
    except AssertionError:
        print("two-call parent rejected by invocation count")
    else:
        raise AssertionError("parent passed the one-call budget")
    branch("alias")
    reg.unlink()
    commit("delete\n\nNixos-Bar-Decrease: 8255e9251328 correction gone")
    reg.write_text(change(40))
    commit("restore")
    both = [[1, 2]] * 2
    p = pair("missing and repeated content", both)
    assert b"admitted " in p.stdout
    pair("partial jq failure", both, direct=4, fault="error")
    for fault in ("truncate", "drop", "append", "reorder"):
        r, calls = run(new, fault)
        assert r.returncode == 2 and not r.stdout and ["direct"] not in calls, (fault, r)
    # An omitted empty slurp can give byte-identical replay. Only the count kills it.
    driver.write_text(
        source.replace('{"s0": old, "s1": current}', '{k:v for k,v in (("s0",old),("s1",current)) if v}')
    )
    r, calls = run(new)
    assert r.returncode == 0 and r.stdout == p.stdout and calls.count(["direct"]) == 4, (r, calls)
    assert [c for c in calls if c[0] == "batch"] == [["batch", 1, 1]] * 2
    try:
        count(calls, both)
    except AssertionError:
        print("omit-slot killed by zero fallback")
    else:
        raise AssertionError("the ordinary fallback control is blind")
    driver.write_text(source)

    # A comparison dismissed for missing slots, even with correct stdout, is a failed control.
    def mutant(name, before, after, fault=""):
        assert source.count(before) == 1, before
        driver.write_text(source.replace(before, after))
        print("mutant", name)
        r, calls = run(new, fault)
        driver.write_text(source)
        return r, calls

    r, calls = mutant(
        "always replay", "if subprocess.run([*args", "if directory.name == 'chunk' or subprocess.run([*args"
    )
    assert r.stdout == p.stdout and calls.count(["direct"]) == 4
    r, calls = mutant("skip replay", "return False", "raise ValueError('lost replay')", "error")
    assert r.returncode == 2 and r.stdout != p.stdout
    r, calls = mutant(
        "replay bad frames",
        "        split(stream, plan, directory)",
        "        try: split(stream, plan, directory)\n        except ValueError: return False",
        "truncate",
    )
    assert r.returncode == 0 and r.stdout == p.stdout and calls.count(["direct"]) == 4
    # An absent non-empty input must never be interpreted as an empty register.
    missing = source.replace("if ($ARGS.named | has($a) and has($b)) then", "if true then").replace(
        "$ARGS.named[$a] as $x", "($ARGS.named[$a] // []) as $x"
    )
    missing = missing.replace("$ARGS.named[$b] as $y", "($ARGS.named[$b] // []) as $y")
    missing = missing.replace(
        "for slot, blob in slots.items():",
        "for slot, blob in slots.items():\n        if directory.name == 'chunk' and blob: continue",
    )
    assert missing != source
    driver.write_text(missing)
    wrong, _ = run(new)
    assert wrong.returncode == 0 and wrong.stdout != p.stdout and b"admitted " not in wrong.stdout
    driver.write_text(source)
    branch("text")
    odd = "tab\tline\nπ"
    reg.write_text(change(1, evaluator=odd))
    commit("introduce")
    reg.write_text(change(2, "FAIL", odd))
    tip = commit("unadmitted")
    assert b"REFUSED" in pair("utf8", [[1, 2]] * 2, 1).stdout
    for before, after in [
        ("$f,$r", "$r,$f"),
        ("__ratchet($x;$y;", "__ratchet($y;$x;"),
        ("if $rise then", "if false then"),
        ("keyform:$form", "keyform:null"),
    ]:
        assert before in source
        driver.write_text(source.replace(before, after))
        bad, _ = run(new)
        assert bad.returncode == 2 and b"CONTROL FAILED" in bad.stderr, bad
        driver.write_text(source)
    # Only falls are live when the rise trailer is disabled.
    for folder in (new, old):
        script = folder / "modules-sh-ratchet.sh"
        script.write_text(script.read_text().replace("Nixos-Bar-Decrease Bar-Perf-Rise", "Nixos-Bar-Decrease -"))
    red = pair("disabled rise", [[1, 2]] * 2, 1)
    assert b"perf rise" not in red.stdout and b"PASS -> FAIL" in red.stdout
    for folder in (new, old):
        script = folder / "modules-sh-ratchet.sh"
        script.write_text(script.read_text().replace("Nixos-Bar-Decrease -", "Nixos-Bar-Decrease Bar-Perf-Rise"))
    git("commit", "--allow-empty", "-qm", "stamp\n\nBar-Registers-Unmoved: " + tip + " run 2")
    for fault in ("missing", "startup"):
        r, _ = run(new, fault)
        p, _ = run(old, "missing")
        assert p.stdout == r.stdout and r.stdout.startswith(b"stamp ") and r.returncode == p.returncode == 2
    # The legacy key form reaches the driver only through the modules-sh register.
    branch("legacy")
    (ci / "modules-sh-baseline.jsonl").write_text(change(41, "FAIL"))
    commit("legacy fall and rise")
    red = pair("legacy form", [[1, 2]], 1)
    assert b"PASS -> FAIL" in red.stdout and b"perf rise" in red.stdout
    # A failed present read follows a printing pair, never a silent deletion.
    branch("unreadable")
    reg.write_text(change(41))
    middle = commit("middle")
    reg.write_text(change(42))
    newest = commit("print")
    shim = tools / "git"
    shim.write_text(
        '#!/bin/sh\nif [ "$1" = show ] && [ "$2" = "'
        + middle
        + '^:ci/nixos-bar-baseline.jsonl" ]; then echo read-fault >&2; exit 1; fi\nexec "'
        + shutil.which("git")
        + '" "$@"\n'
    )
    shim.chmod(0o755)
    p, _ = run(old, "count")
    r, calls = run(new)
    assert p.returncode == r.returncode == 2 and p.stdout == r.stdout and newest[:9].encode() in r.stdout
    assert p.stderr == r.stderr and b"read-fault" in r.stderr and calls.count(["direct"]) == 0, (p, r, calls)
    shim.unlink()
    for name, bad, part in (("json", "{", "falls"), ("type", '{"key":{},"verdict":"PASS","perf":1}', "rises")):
        branch(name)
        reg.write_text(bad)
        badrev = commit("broken")
        reg.write_text(change(1))
        broken = commit("bad old")
        reg.write_text(change(2))
        printed = commit("first")
        p, _ = run(old)
        r, calls = run(new)
        assert p.returncode == r.returncode == 2 and p.stdout == r.stdout and printed[:9].encode() in r.stdout, (p, r)
        if name == "type":
            broken = badrev
        reason = f"CONTROL FAILED: cannot read {part} for {broken[:9]}".encode()
        assert reason in p.stderr and reason in r.stderr, (p.stderr, r.stderr)
    # Use the actual predicate, binary output and both direct key encodings.
    helper = runpy.run_path(str(driver))
    predicate = new / "modules-sh-ratchet.jq"
    wrapper = d / "driver.jq"
    wrapper.write_bytes(helper["WRAPPER"] + predicate.read_bytes() + helper["TAIL"])
    for form in ("json", "legacy"):
        for enabled in (True, False):
            blobs = {"s0": change(1, evaluator=odd).encode(), "s1": change(2, "FAIL", odd).encode()}
            assert helper["compare"](d, wrapper, form, enabled, [[0, "s0", "s1"]], blobs)
            for part in ("fall", "rise"):
                args = [
                    REAL,
                    "-rn",
                    "--arg",
                    "keyform",
                    form,
                    "--slurpfile",
                    "old",
                    d / "s0",
                    "--slurpfile",
                    "new",
                    d / "s1",
                ]
                if part == "rise":
                    args += ["--arg", "part", "rise"]
                want = b"" if part == "rise" and not enabled else subprocess.check_output(args + ["-f", predicate])
                assert (d / ("0." + part)).read_bytes() == want
    split = helper["split"]
    split(io.BytesIO(b"0 3 0\na\0b"), [[0, "x", "y"]], d)
    assert (d / "0.fall").read_bytes() == b"a\0b"
    print("failure order, stamp, frame and NUL controls passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as root:
        main(Path(root))
