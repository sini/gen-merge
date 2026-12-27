"""Local disposable history. No network, Nix, remote updates or CI."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

TOOLS = ["modules-sh-ratchet.sh", "modules-sh-ratchet.jq", "ratchet-cache.py"]
BARS = ["modules-sh", "nixos-bar", "hm-bar", "fp-bar"]


def main():
    src = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        ci = d / "ci"
        ci.mkdir()
        for f in TOOLS:
            shutil.copyfile(src / f, ci / f)
        approval = d / ".git" / "approval"

        def git(*args):
            return subprocess.check_output(["git", *args], cwd=d, text=True).strip()

        def commit(msg):
            git("add", "-A")
            git("commit", "--allow-empty", "-qm", msg)
            return git("rev-parse", "HEAD")

        def run(*args, expect=0, event=None):
            env = dict(os.environ, LC_ALL="C")
            for k in ("GITHUB_EVENT_PATH", "GITHUB_ACTIONS", "CI"):
                env.pop(k, None)
            if event:
                env["GITHUB_EVENT_PATH"] = str(event)
            p = subprocess.run(["bash", "ci/modules-sh-ratchet.sh", *args], cwd=d,
                               env=env, capture_output=True)
            assert p.returncode == expect, (args, p.returncode, p.stdout[-400:], p.stderr[-500:])
            return p.stdout, p.stderr

        git("init", "-qb", "main")
        git("config", "user.name", "fixture")
        git("config", "user.email", "fixture@example.invalid")
        git("config", "commit.gpgsign", "false")
        approval.write_text("first")
        refs = ["nixpkgs", "home-manager", "flake-parts-src", "nix-fast-build", "hercules-ci-effects"]
        nodes = {k: {"locked": {"rev": "a"*40}} for k in refs}
        nodes["root"] = {"inputs": {k: k for k in refs}}
        nodes["member"] = {"locked": {"owner": "sini", "repo": "gen-example", "rev": "a"*40}}
        (ci/"flake.lock").write_text(json.dumps({"nodes": nodes, "root": "root"}))
        (d/"lib").mkdir()
        (d/"lib/default.nix").write_text("{}")
        row = {"key": {"kind": "unit"}, "verdict": "PASS"}
        for arm in BARS:
            (ci/(arm+"-baseline.jsonl")).write_text(json.dumps(row)+"\n")
        reg = ci/"nixos-bar-baseline.jsonl"
        a = commit("fixture")
        reg.write_text(json.dumps(dict(row, verdict="FAIL"))+"\n")
        red = commit("a loss without a trailer")
        git("update-ref", "refs/remotes/origin/main", red)
        loss, _ = run("--cache-seed", red, approval, expect=1)
        assert b"REFUSED " in loss and not list((d/".git/ratchet-checkpoints").iterdir())
        key = re.search(rb"REFUSED \w+ (\w{12}) ", loss)[1].decode()
        trailer = f"Nixos-Bar-Decrease: {key} correction fixture"
        commit("admit the loss\n\n"+trailer)
        reg.write_text(json.dumps(row)+"\n")
        tip = commit("restore a passing row")
        git("update-ref", "refs/remotes/origin/main", tip)
        cold, receipt = run("--cache-seed", tip, approval)
        pin = re.search(rb"GREEN \w+ (\w{64})", receipt)[1].decode()
        use = ["--cache-use", pin, approval]
        warm, log = run(*use)
        assert b"reused=2 judged=0" in log and cold == warm == run()[0] and b"admitted " in warm
        # Must keep the oldest admission and price a new stamp.
        stamp = commit("stamp\n\nBar-Registers-Unmoved: "+tip+" run 123\n"+trailer+" later")
        warm, log = run(*use)
        assert b"reused=2 judged=1" in log and warm == run()[0] and b"stamp " in warm
        assert b"fixture later" not in warm
        assert b"only the expected main" in run("--cache-seed", stamp, approval, expect=2)[1]
        approval.write_text("other")
        assert b"REJECTED" in run(*use, expect=2)[1]
        approval.write_text("first")
        f = d/".git/ratchet-checkpoints"/pin
        data = f.read_bytes()
        for mutant in (data[:100], data.replace(b"complete-green", b"refused")):
            f.write_bytes(mutant)
            assert b"stale or damaged" in run(*use, expect=2)[1]
        f.write_bytes(data)
        (ci/TOOLS[1]).write_text("# changed\n")
        assert b"REJECTED" in run(*use, expect=2)[1]
        git("restore", "ci/"+TOOLS[1])
        # The displaced walk uses file revisions, excluding stamps. End the
        # previous trailer range at an actual file revision before planting.
        reg.write_text(json.dumps(row)+"\n\n")
        boundary = commit("new register interval")
        reg.write_text(json.dumps(dict(row, verdict="FAIL"))+"\n")
        erased = commit("another unapproved loss")
        assert run(*use, expect=1)[0] == run(expect=1)[0]
        git("checkout", "-q", "--detach", boundary)
        commit("replacement without the lost row")
        event = d/".git/event"
        event.write_text(json.dumps({"forced": True, "before": erased}))
        forced, log = run(*use, event=event, expect=1)
        assert b"REJECTED: forced replacement" in log and b"reused=" not in log
        assert b"REFUSED replaced:"+erased[:9].encode() in forced
        assert forced == run(event=event, expect=1)[0]
        print(log.decode().strip())
        print(next(l for l in forced.decode().splitlines() if l.startswith("REFUSED replaced:")))
        git("checkout", "-q", "--detach", a)
        commit("wrong history")
        assert b"REJECTED" in run(*use, expect=2)[1]
        print("green replay, stamps, non-main, approval, stale, truncated, altered jq, new refusal, forced and divergent controls passed")


if __name__ == "__main__":
    main()
