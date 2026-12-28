"""Differential controls against the pre-index judge on local Git histories."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


ORIGINAL = "1c244ac76845d86285499b4cdbfc49e2aee588a6"


def main():
    src = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        old = d / "old"
        old.mkdir()
        for f in ("modules-sh-ratchet.sh", "modules-sh-ratchet.jq"):
            (old / f).write_bytes(subprocess.check_output(["git", "show", ORIGINAL + ":ci/" + f], cwd=src))
        ci = d / "ci"
        ci.mkdir()
        for f in ("modules-sh-ratchet.sh", "modules-sh-ratchet.jq", "ratchet-index.py", "ratchet-compare.py"):
            shutil.copyfile(src / f, ci / f)

        def git(*args, env=None):
            return subprocess.check_output(["git", *args], cwd=d, text=True, env=env).strip()

        def commit(msg, when=None):
            git("add", "--", "ci", "lib")
            env = dict(os.environ, GIT_AUTHOR_DATE=when, GIT_COMMITTER_DATE=when) if when else None
            git("commit", "--allow-empty", "-qm", msg, env=env)
            return git("rev-parse", "HEAD")

        def run(script, before=None, tools=None):
            env = dict(os.environ)
            env.pop("GITHUB_EVENT_PATH", None)
            if tools:
                env["PATH"] = str(tools) + os.pathsep + env["PATH"]
            if before:
                event = d / "event"
                event.write_text(json.dumps({"forced": True, "before": before}))
                env["GITHUB_EVENT_PATH"] = str(event)
            return subprocess.run(["bash", str(script / "modules-sh-ratchet.sh")], cwd=d,
                                  env=env, capture_output=True)

        # One invocation per ordinary pair. Count forced
        # comparisons independently so a replay cannot hide among them.
        counter = d / "counter"
        counter.mkdir()
        trace = d / "calls"
        jq = counter / "jq"
        jq.write_text("""#!/usr/bin/env bash
case "$1 $*" in
  "-jn "*/chunk/*) echo batch ;;
  "-rn "*/old" "*) echo direct ;;
  "-jn "*|"-rn "*) echo startup ;;
  *) echo reference ;;
esac >>calls
exec """ + shutil.which("jq") + ' "$@"\n')
        jq.chmod(0o755)

        def compare(label, rc, *receipts, before=None):
            a = run(old, before)
            trace.write_text("")
            b = run(ci, before, counter)
            calls = trace.read_text().splitlines()
            batches = forced = 0
            for fixture in ("modules-sh", "nixos-bar", "hm-bar", "fp-bar"):
                regpath = "ci/" + fixture + "-baseline.jsonl"
                changes = set(git("rev-list", "--first-parent", "HEAD", "--", regpath).splitlines())
                stamps = git("log", "--first-parent", "--format=%H", "--grep=^stamp$", "HEAD").splitlines()
                batches += len(changes.union(stamps)) - 1
                if before:
                    gone = git("rev-list", "--first-parent", before, "--", regpath).splitlines()
                    lost = set(git("rev-list", before, "^HEAD").splitlines())
                    forced += bool(gone) + len(lost.intersection(gone[:-1]))
            assert calls.count("batch") == batches, (label, calls, batches)
            assert calls.count("startup") == (6 if batches else 0), (label, calls)
            assert calls.count("direct") == 2 * forced, (label, calls, forced)
            assert a.returncode == b.returncode == rc, (label, a, b)
            assert a.stdout == b.stdout, (a.stdout, b.stdout)
            lines = b.stdout.decode().splitlines()
            for prefix, fragment in receipts:
                assert any(line.startswith(prefix) and fragment in line for line in lines), (label, lines)
            print(label, rc, sha256(b.stdout).hexdigest()[:16])
            return b.stdout

        git("init", "-qb", "main")
        git("config", "user.name", "fixture")
        git("config", "user.email", "fixture@example.invalid")
        git("config", "commit.gpgsign", "false")
        refs = ["nixpkgs", "home-manager", "flake-parts-src", "nix-fast-build", "hercules-ci-effects"]
        nodes = {k: {"locked": {"rev": "a"*40}} for k in refs}
        nodes["root"] = {"inputs": {k: k for k in refs}}
        nodes["member"] = {"locked": {"owner": "sini", "repo": "gen-example", "rev": "a"*40}}
        (ci / "flake.lock").write_text(json.dumps({"nodes": nodes, "root": "root"}))
        (d / "lib").mkdir()
        (d / "lib/default.nix").write_text("{}")
        key = '{"kind":"unit"}'
        h = sha256((key + "\te").encode()).hexdigest()[:12]
        arm = "nixos-bar"
        reg = ci / (arm + "-baseline.jsonl")

        def change(n, verdict="PASS"):
            def cost(value):
                return {"thunks": value, "bytes": 1}
            row = {"key": json.loads(key), "verdict": verdict, "perf": {"e": {"gen": cost(n), "ref": cost(1)}}}
            reg.write_text(json.dumps(row)+"\n")

        change(1)
        for other in ("modules-sh", "hm-bar", "fp-bar"):
            shutil.copyfile(reg, ci / (other+"-baseline.jsonl"))
        base = commit("base")
        exact = h + " floor den-hoag-only"
        wild = arm + ":* owner den-hoag-later"
        tag = "Bar-Perf-Rise: "
        change(2)
        rise = commit("cross parity\n\n" + tag + arm + ":* parity")
        red = compare("unadmitted", 1, ("REFUSED " + rise[:9], h))
        git("checkout", "-qb", "sibling", base)
        commit("side only\n\n" + tag + exact)
        git("checkout", "-q", "main")
        assert compare("unmerged excluded", 1) == red
        git("merge", "-q", "--no-ff", "-m", "merge side", "sibling")
        answer = compare("merged-only receipt", 0, ("admitted " + rise[:9], exact))
        assert compare("same DAG replay", 0) == answer
        git("checkout", "-qb", "late", rise)
        commit("later correction\n\n" + tag + exact + "\n" + tag + wild)
        compare("first valid exact after ineligible wildcard", 0, ("admitted ", exact))
        git("checkout", "-qb", "displaced", base)
        change(2)
        gone = commit("first wildcard\n\n" + tag + wild + "\n" + tag + exact)
        compare("wildcard before exact", 0, ("admitted ", wild))
        git("checkout", "-qb", "replacement", base)
        change(3)
        new = commit("replacement only\n\n" + tag + exact)
        compare("ordered force ranges", 0, ("admitted " + new[:9], exact),
                ("admitted replaced:" + gone[:9], wild), ("admitted forced:" + gone[:9], exact), before=gone)
        git("checkout", "-qb", "erased", base)
        commit("no receipt")
        compare("erased refusal", 1, ("REFUSED replaced:" + rise[:9], h), before=rise)
        change(1, "FAIL")
        fall = commit("lost answer")
        compare("lost answer", 1, ("REFUSED " + fall[:9], "PASS -> FAIL"))
        fh = sha256(key.encode()).hexdigest()[:12]
        corrected = commit("admit fall\n\nNixos-Bar-Decrease: " + fh + " correction fixture")
        commit(f"stamp\n\nBar-Registers-Unmoved: {corrected} run 123")
        compare("later fall trailer and valid stamp", 0, ("admitted ", fh + " correction fixture"), ("stamp ", "run 123"))
        commit("bad stamp\n\nBar-Registers-Unmoved: broken")
        compare("stamp refused", 1, ("REFUSED stamp ", "broken"))
        def branch(name):
            git("checkout", "-qb", name, base)

        def add_second():
            with reg.open("a") as rows:
                rows.write(json.dumps({"key": {"kind": "unit2"}, "verdict": "PASS"})+"\n")

        decrease = "Nixos-Bar-Decrease: " + fh + " correction "
        branch("old-boundary")
        add_second()
        commit("old\n\n" + decrease + "on old")
        change(1, "FAIL")
        add_second()
        commit("fall")
        compare("c1 exclude old endpoint", 1, ("REFUSED ", "PASS -> FAIL"))

        branch("skew")
        add_second()
        commit("before", "@1700000200 +0000")
        change(1, "FAIL")
        add_second()
        commit("fall", "@1700000300 +0000")
        branch("early-side")
        commit("early\n\n" + decrease + "skewed side", "@1700000150 +0000")
        git("checkout", "-q", "skew")
        git("merge", "-q", "--no-ff", "-m", "merge earlier side", "early-side")
        commit("linear tail")
        compare("c2 skewed merged side", 0, ("admitted ", "correction skewed side"))

        branch("junk")
        change(2)
        commit("rise\n\n" + tag + exact + " junk")
        compare("c3 reject trailing junk", 1, ("REFUSED ", "no Bar-Perf-Rise"))
        branch("wild-set")
        change(2)
        commit("rise\n\n" + tag + arm + ":* set")
        compare("c4 set requires exact hash", 1, ("REFUSED ", "no Bar-Perf-Rise"))

        branch("gone")
        change(2)
        only = commit("rise")
        branch("since")
        add_second()
        commit("new row")
        commit("late\n\n" + tag + exact)
        compare("c5 receipt only in replacement suffix", 0,
                ("admitted replaced:" + only[:9], exact), before=only)

        branch("duplicates")
        change(2)
        commit("rise\n\n" + "\n".join(tag + h + " " + c for c in ("set", "reanchor", "set")))
        compare("c6 last refusal reason", 1, ("REFUSED ", "summed set did not move"))
        branch("newest")
        change(2)
        commit("rise")
        commit("first\n\n" + tag + exact)
        commit("second\n\n" + tag + h + " floor den-hoag-newer")
        compare("c7 first of two valid receipts", 0, ("admitted ", exact))

        branch("deleted")
        reg.unlink()
        deleted = commit("delete\n\n" + decrease + "register retired")
        compare("c8 admitted deletion", 0, ("admitted "+deleted[:9], "PASS -> ABSENT"))
        change(1)
        commit("re-add")
        compare("c9 re-add", 0, ("admitted "+deleted[:9], "PASS -> ABSENT"))
        branch("renamed")
        parked = ci / "parked.jsonl"
        reg.rename(parked)
        away = commit("park\n\n" + decrease + "parked")
        parked.rename(reg)
        commit("restore")
        compare("c12 rename away and back", 0, ("admitted "+away[:9], "correction parked"))

        # A failed blob read for a present path must never masquerade as a deletion.
        tools = d / "tools"
        tools.mkdir()
        shim = tools / "git"
        shim.write_text('#!/bin/sh\ncase "$1 $2" in "show "*:ci/nixos-bar-baseline.jsonl) exit 1;; esac\n'
                        'exec "' + shutil.which("git") + '" "$@"\n')
        shim.chmod(0o700)
        bad = run(ci, tools=tools)
        assert bad.returncode == 2 and b"CONTROL FAILED: cannot read" in bad.stderr, bad
        print("present register read failure", bad.returncode)


if __name__ == "__main__":
    main()
