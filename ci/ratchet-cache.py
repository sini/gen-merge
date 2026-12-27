"""Opt-in local checkpoint for modules-sh-ratchet.sh. The shell remains the only judge.

Trust boundary: a private Git common directory and its owner, as for the repo itself.
No download, imported transcript or cross-runner cache. Retain the printed SHA256.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def git(*args, data=None):
    return subprocess.check_output(["git", *args], input=data)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def file_hash(name):
    return sha(Path(name).read_bytes())


def context(seed, head, approval, shell, specs):
    # An immutable commit binds its parents, messages and trees. Reject alternate
    # histories. Check that all objects are still available before omitting any read.
    require(re.fullmatch("[0-9a-f]{40}", seed), "expected full main SHA")
    require(git("rev-parse", "--is-shallow-repository").strip() == b"false", "shallow history")
    require(not os.environ.get("GIT_REPLACE_REF_BASE") and not os.environ.get("GIT_GRAFT_FILE")
            and not git("replace", "-l") and not Path(git("rev-parse", "--git-path", "info/grafts").decode().strip()).exists(),
            "replacement objects or grafts")
    main = git("rev-parse", "--verify", "refs/remotes/origin/main^{commit}").decode().strip()
    git("merge-base", "--is-ancestor", seed, main)
    git("merge-base", "--is-ancestor", seed, head)
    require(not git("rev-list", "--merges", seed + ".." + head), "nonlinear extension")
    # Every added commit must extend the single parent. Never reuse over an
    # intervening edit of the ratchet or the approval/reference cohort.
    files = ["ci/modules-sh-ratchet.sh", "ci/modules-sh-ratchet.jq", "ci/ratchet-cache.py"]
    require(not git("log", "--format=%H", seed + ".." + head, "--", *files, "ci/flake.lock"),
            "code or lock changed since seed")
    code = {f: file_hash(f) for f in files}
    for f in files:
        require(code[f] == sha(git("show", seed + ":" + f)), "uncommitted ratchet code " + f)
    objects = git("rev-list", "--objects", "--no-object-names", seed)
    available = git("cat-file", "--batch-check", data=objects)
    require(len(available.splitlines()) == len(objects.splitlines()) and b" missing" not in available,
            "incomplete object inventory")
    require(file_hash("ci/flake.lock") == sha(git("show", seed + ":ci/flake.lock")), "working reference lock changed")
    tools = {name: file_hash(shutil.which(name)) for name in ("git", "jq", "grep", "sha256sum", "cut")}
    tools.update(bash=file_hash(shell), python=file_hash(sys.executable))
    # Capture effective trailer parsing, including configuration and encoding,
    # without persisting arbitrary Git configuration or the user's environment.
    keys = sorted({key for spec in specs for key in spec.split()[2:4] if key != "-"})
    fields = "".join("%x00%(trailers:key=" + key + ",valueonly)" for key in keys)
    messages = git("log", "--reverse", "--no-notes", "--format=%H%x00%P%x00%T%x00%B" + fields, seed)
    return dict(version=1, seed=seed, specs=specs, code=code, tools=tools,
                history=sha(messages), inventory=sha(b"\n".join(sorted(available.splitlines()))), approval=file_hash(approval),
                ci_lock=sha(git("show", seed + ":ci/flake.lock")),
                locale={k: os.getenv(k) for k in ("LC_ALL", "LANG", "LC_CTYPE", "LC_COLLATE")})


def register_ids(specs):
    return [s.split()[0].split("/")[-1].removesuffix("-baseline.jsonl") for s in specs]


def blob_pairs(reg, revs):
    # The register preimage is new^1, not necessarily the preceding stamp.
    names = [s for r in revs[:-1] for s in (r + "^1:" + reg, r + ":" + reg)]
    query = "".join(k + "\n" for k in names).encode()
    blobs = git("cat-file", "--batch-check=%(objectname)", data=query).decode().splitlines()
    require(len(blobs) == len(names) and all(re.fullmatch("[0-9a-f]{40}", b) for b in blobs),
            "incomplete register history")
    return list(zip(blobs[::2], blobs[1::2]))


def verdicts(directory, specs):
    arms = {}
    for spec, arm in zip(specs, register_ids(specs)):
        reg = spec.split()[0]
        revs = (directory / arm).read_text().splitlines()
        require(revs and all(re.fullmatch("[0-9a-f]{40}", r) for r in revs), "bad revision list")
        blobs = blob_pairs(reg, revs)
        rows = []
        for i, r in enumerate(revs[:-1]):
            detail = (directory / (arm + "." + r)).read_bytes()
            require(all(line.startswith(b"admitted " + r[:9].encode() + b" ") for line in detail.splitlines()),
                    "non-green output")
            rows.append([blobs[i], base64.b64encode(detail).decode()])
        arms[arm] = dict(revs=revs, rows=rows)
    return arms


def main():
    action, root, arg, approval, shell, *specs = sys.argv[1:]
    tmp = Path(root)
    current = git("rev-parse", "--verify", "HEAD").decode().strip()
    store = Path(git("rev-parse", "--path-format=absolute", "--git-common-dir").decode().strip()) / "ratchet-checkpoints"
    store.mkdir(mode=0o700, exist_ok=True)
    require(not store.is_symlink() and store.stat().st_uid == os.getuid() and not store.stat().st_mode & 0o077,
            "unsafe checkpoint directory")
    if action == "use":
        require(re.fullmatch("[0-9a-f]{64}", arg), "expected receipt SHA256")
        raw = (store / arg).read_bytes()
        require(sha(raw) == arg, "stale or damaged receipt")
        receipt = json.loads(raw)
        sig = receipt["context"]
        require(receipt["status"] == "complete-green" and sig == context(sig["seed"], current, approval, shell, specs),
                "stale checkpoint context")
        for spec, arm in zip(specs, register_ids(specs)):
            record = receipt["arms"][arm]
            revs, rows = record["revs"], record["rows"]
            require(revs and len(revs) == len(rows) + 1, "incomplete checkpoint")
            require([tuple(pair) for pair, _ in rows] == blob_pairs(spec.split()[0], revs),
                    "register blobs differ")
            (tmp / arm).write_text("".join(r+"\n" for r in revs))
            with (tmp / (arm+".out")).open("wb") as out:
                for _, text in rows:
                    out.write(base64.b64decode(text, validate=True))
        return
    require(current == arg == git("rev-parse", "refs/remotes/origin/main").decode().strip(),
            "only the expected main tip can seed")
    sig = context(arg, current, approval, shell, specs)
    if action == "seed":
        (tmp / "context").write_bytes(encode(sig))
        return
    require(action == "publish" and (tmp / "context").read_bytes() == encode(sig), "inputs moved during traversal")
    arms = verdicts(tmp, specs)
    require(sum(len(a["rows"]) for a in arms.values()) == int((tmp / "checked").read_text()), "partial traversal")
    data = encode(dict(context=sig, status="complete-green", arms=arms))
    key = sha(data)
    with tempfile.NamedTemporaryFile(dir=store, delete=False) as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(f.name, store / key)
    print("ratchet-cache GREEN", arg, key, file=sys.stderr)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as exc:
        sys.exit(f"ratchet-cache REJECTED: {exc}")
