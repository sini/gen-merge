"""Stage ordered register pairs for the shell. No admission or history decisions."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory



# The predicate reads only $old, $new and $ARGS.named.{keyform,part}.
# Recheck this wrapper before changing those dependencies.
WRAPPER = b"""def __ratchet($old; $new; $ARGS):
"""
TAIL = b"""
;
def body(rows): [rows | if type == "string" then . + "\\n" else error("non-string row") end] | join("");
$plan[] as [$i,$a,$b] |
if ($ARGS.named | has($a) and has($b)) then
  $ARGS.named[$a] as $x | $ARGS.named[$b] as $y |
  body(__ratchet($x;$y;{named:{keyform:$form},positional:[]})) as $f |
  (if $rise then body(__ratchet($x;$y;{named:{keyform:$form,part:"rise"},positional:[]})) else "" end) as $r |
  "\\($i) \\($f|utf8bytelength) \\($r|utf8bytelength)\\n",$f,$r
else error("missing register slot") end
"""


def split(stream, plan, directory):
    for i, _, _ in plan:
        fields = stream.readline().split(b" ")
        if len(fields) != 3 or not fields[2].endswith(b"\n"):
            raise ValueError("missing frame")
        _, f, r = map(int, fields)
        if min(f, r) < 0 or fields != [str(i).encode(), str(f).encode(), f"{r}\n".encode()]:
            raise ValueError("invalid ordinal or lengths")
        for part, size in (("fall", f), ("rise", r)):
            data = stream.read(size)
            if len(data) != size:
                raise ValueError("truncated frame")
            (directory / f"{i}.{part}").write_bytes(data)
    if stream.read(1):
        raise ValueError("extra frame data")


def compare(directory, wrapper, form, rise, plan, slots):
    args = ["jq", "-jn", "--arg", "form", form, "--argjson", "rise", json.dumps(rise),
            "--argjson", "plan", json.dumps(plan)]
    for slot, blob in slots.items():
        file = directory / slot
        file.write_bytes(blob)
        args.extend(["--slurpfile", slot, file])
    with (directory / "frames").open("w+b") as stream:
        if subprocess.run([*args, "-f", wrapper], stdout=stream, stderr=subprocess.DEVNULL).returncode:
            return False
        stream.seek(0)
        split(stream, plan, directory)
    return True


def check(directory, wrapper, predicate):
    def sample(n, verdict):
        cost = {"thunks": n, "bytes": n}
        row = {"key": {"kind": "test"}, "verdict": verdict, "perf": {"e": {"gen": cost}}}
        return json.dumps(row).encode()

    slots = {"s0": sample(1, "PASS"), "s1": sample(2, "FAIL")}
    for form in ("legacy", "json"):
        if not compare(directory, wrapper, form, True, [[0, "s0", "s1"]], slots):
            raise ValueError("jq wrapper unavailable")
        for part in ("fall", "rise"):
            args = ["jq", "-rn", "--arg", "keyform", form, "--slurpfile", "old", directory / "s0",
                    "--slurpfile", "new", directory / "s1"]
            if part == "rise":
                args.extend(["--arg", "part", part])
            want = subprocess.check_output([*args, "-f", predicate])
            if not want or want != (directory / ("0." + part)).read_bytes():
                raise ValueError("jq wrapper differs from direct " + part)


class ReadFailure(Exception):
    pass


def read(spec, reg):
    result = subprocess.run(["git", "show", spec], capture_output=True)
    if result.returncode == 0:
        return result.stdout
    rev = spec.split(":", 1)[0]
    if not subprocess.run(["git", "rev-parse", "--verify", "-q", rev + "^{commit}"],
                          stdout=subprocess.DEVNULL).returncode:
        tree = subprocess.run(["git", "ls-tree", rev, "--", reg], stdout=subprocess.PIPE)
        if tree.returncode == 0 and not tree.stdout:
            return b""
    raise ReadFailure(spec, result.stderr)


def publish(mode, count):
    # Bash consumes the entire chunk before its directory can be recycled.
    print(mode, count, flush=True)
    if sys.stdin.readline() != "next\n":
        sys.exit(2)


def run(tmp, reg, form, rise):
    predicate = Path(__file__).with_name("modules-sh-ratchet.jq")
    wrapper = tmp / "compare.jq"
    if not wrapper.exists():
        wrapper.write_bytes(WRAPPER + predicate.read_bytes() + TAIL)
        with TemporaryDirectory(dir=tmp) as d:
            check(Path(d), wrapper, predicate)
    revisions = (tmp / "revisions").read_text().splitlines()
    directory = tmp / "chunk"
    directory.mkdir(exist_ok=True)
    for i, new in enumerate(revisions[:-1]):
        try:
            old = read(new + "^:" + reg, reg)
            current = read(new + ":" + reg, reg)
        except ReadFailure as error:
            spec, diagnostic = error.args
            sys.stderr.buffer.write(diagnostic)
            sys.stderr.buffer.flush()
            print("failed", spec, flush=True)
            return
        ok = compare(directory, wrapper, form, rise != "-", [[i, "s0", "s1"]], {"s0": old, "s1": current})
        publish("frames" if ok else "direct", 1)
        for file in directory.iterdir():
            file.unlink()
    publish("done", 0)


if __name__ == "__main__":
    run(Path(sys.argv[1]), *sys.argv[2:])
