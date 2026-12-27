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
        for f in ("modules-sh-ratchet.sh", "modules-sh-ratchet.jq", "ratchet-index.py"):
            shutil.copyfile(src / f, ci / f)

        def git(*args):
            return subprocess.check_output(["git", *args], cwd=d, text=True).strip()

        def commit(msg):
            git("add", "--", "ci", "lib")
            git("commit", "--allow-empty", "-qm", msg)
            return git("rev-parse", "HEAD")

        def run(script, before=None):
            env = dict(os.environ)
            env.pop("GITHUB_EVENT_PATH", None)
            if before:
                event = d / "event"
                event.write_text(json.dumps({"forced": True, "before": before}))
                env["GITHUB_EVENT_PATH"] = str(event)
            return subprocess.run(["bash", str(script / "modules-sh-ratchet.sh")], cwd=d,
                                  env=env, capture_output=True)

        def compare(label, rc, *receipts, before=None):
            a, b = run(old, before), run(ci, before)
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
        # A missing register must never look like an empty successful comparison.
        reg.unlink()
        commit("missing input")
        bad = run(ci)
        assert bad.returncode == 2 and b"CONTROL FAILED" in bad.stderr, bad
        print("missing register refused", bad.returncode)


if __name__ == "__main__":
    main()
