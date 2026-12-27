"""Per-invocation trailer index. No verdicts, persistent data or register selection."""

from hashlib import sha256
from heapq import merge
from itertools import count
import json
from pathlib import Path
import re
import subprocess
import sys


def field(key):
    return f"%(trailers:key={key},valueonly)"


def candidates(table, kind, depth, text, order):
    # Keep duplicates and line order, including interleaved arm-wide and exact receipts.
    for line in text.split(b"\n"):
        token, space, _ = line.partition(b" ")
        if space and re.fullmatch(rb"[a-f0-9]{12}|[a-z0-9-]+:\*", token):
            bucket = table.setdefault(kind, {}).setdefault(token.decode("ascii"), [])
            bucket.append((next(order), depth, line.decode("latin1")))


def build(path, *specs):
    keys = sorted({k for spec in specs for k in spec.split()[2:4] if k != "-"})
    fmt = "%x00".join(["%H", "%P", *map(field, keys)])
    # Read ordinary Git order. Only the linear tail can be cut by position.
    # A comparison crossing a merge needs Git's range-specific reachability.
    raw = subprocess.check_output(["git", "log", "--reverse", "-z", "--format=" + fmt, "HEAD"])
    parts = raw.split(b"\0")
    size = len(keys) + 2
    if parts.pop() or not parts or len(parts) % size:
        raise ValueError("incomplete Git trailer inventory")
    linear, table = {}, {}
    records = []
    for i in reversed(range(0, len(parts), size)):
        commit, parents, *values = parts[i : i + size]
        linear[commit.decode("ascii")] = len(records)
        if len(parents.split()) != 1:
            break
        records.append(values)
    order = count()
    for depth, values in reversed(list(enumerate(records))):
        for key, text in zip(keys, values):
            candidates(table, key, depth, text, order)
    path.write_text(json.dumps([linear, table], separators=(",", ":")), encoding="ascii")


def native(keys, ranges):
    # Includes merged side branches. Replaced history precedes the replacement
    # suffix even when the latter has earlier dates. Keep each Git range intact.
    table = {}
    order = count()
    for span in ranges:
        for key in keys:
            if key != "-":
                text = subprocess.check_output(["git", "log", "--reverse", "--format=" + field(key), span])
                candidates(table, key, 0, text, order)
    return table


def emit(path, row, arm, decrease, rise, label, old, *ranges):
    linear, table = json.loads(path.read_bytes())
    if ":" in label or old not in linear or ranges != (old + "..HEAD",):
        table = native((decrease, rise), ranges)
        limit = 1
    else:
        limit = linear[old]
    fall, grow = sys.stdin.buffer.read().split(b"\0")
    pattern = row.encode("ascii")
    dec = re.compile(rb"relock " + pattern + rb"|correction .+")
    inc = re.compile(rb"reanchor|parity|(?:floor|owner) " + pattern)
    out = sys.stdout.buffer
    for key, block in ((decrease, fall), (rise, grow)):
        entries = table.get(key, {})
        wildcard = entries.get(arm + ":*", []) if key == rise else []
        for line in block.split(b"\n") if block else ():
            # The jq predicate emits a JSON key, then (for rises) evaluator.
            fields = re.split(rb"\t+", line, maxsplit=2)
            identity = b"\t".join(fields[:2]) if key == rise else fields[0]
            h = sha256(identity).hexdigest()[:12]
            out.write(h.encode("ascii") + b"\0")
            for _, depth, value in merge(entries.get(h, []), wildcard):
                if depth < limit:
                    text = value.encode("latin1")
                    tail = text.partition(b" ")[2]
                    match = (dec if key == decrease else inc).fullmatch(tail)
                    if match or (key == rise and value.startswith(h + " ") and tail == b"set"):
                        out.write(text + b"\0")
            out.write(b"\0")


if __name__ == "__main__":
    mode, file, *args = sys.argv[1:]
    {"build": build, "emit": emit}[mode](Path(file), *args)
