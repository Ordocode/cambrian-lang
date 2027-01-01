#!/usr/bin/env python3
# Copyright (C) 2025-2026 The Cambrian Authors
# SPDX-License-Identifier: GPL-3.0-only

"""Compare two transpiler binaries over the repository corpus.

Both binaries read one copy of the tracked corpus files. Each input gets its own
output directory per side (project YAMLs are copied with `output_dir` rewritten),
so runs are independent and outputs can be compared input by input.

Inputs:
- every YAML with a top-level `sources:` key (project mode, target from the YAML);
- every `contracts/**/*.cam` except `.test.cam` / `.fuzz.cam` / `.invariant.cam`,
  in single-file mode for `--target evm` and `--target lean`.

Classes: identical, emitted-differently, newly-rejected, newly-accepted,
diagnostics-changed (both accept, different diagnostic codes), both-fail(-different).
Exit status is 0 iff every input is `identical` or `both-fail`.

    scripts/emission-differential.py --base-bin /tmp/main-bin/cambrian-transpiler \\
        --new-bin target/release/cambrian-transpiler --out /tmp/emdiff [--filter REGEX]
"""

import argparse
import collections
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

CORPUS = ["contracts", "examples", "stdlib", "cambrian-predict/fixtures/predictable-corpus"]
SINGLE_TARGETS = ["evm", "lean"]
SKIP_SUFFIXES = (".test.cam", ".fuzz.cam", ".invariant.cam")
TIMEOUT_SECS = 180
OK_CLASSES = {"identical", "both-fail"}


def export_tree(repo, rev, dest):
    """Tracked corpus files at `rev`, or as in the working tree when `rev` is None.

    Not `git archive`: it drops `export-ignore` paths (public-release exclusions).
    """
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    if rev is None:
        listed = subprocess.run(["git", "-C", str(repo), "ls-files", "-z", "--", *CORPUS],
                                check=True, capture_output=True).stdout.split(b"\0")
        for rel in filter(None, listed):
            rel = rel.decode()
            if (repo / rel).is_file():
                (dest / rel).parent.mkdir(parents=True, exist_ok=True)
                (dest / rel).write_bytes((repo / rel).read_bytes())
        return
    listed = subprocess.run(["git", "-C", str(repo), "ls-tree", "-r", "-z", rev, "--", *CORPUS],
                            check=True, capture_output=True).stdout.split(b"\0")
    for entry in filter(None, listed):
        meta, rel = entry.decode().split("\t", 1)
        mode = meta.split()[0]
        data = subprocess.run(["git", "-C", str(repo), "show", f"{rev}:{rel}"],
                              check=True, capture_output=True).stdout
        (dest / rel).parent.mkdir(parents=True, exist_ok=True)
        if mode == "120000":
            os.symlink(data.decode(), dest / rel)
        else:
            (dest / rel).write_bytes(data)


def jobs(src):
    out = []
    for root in CORPUS:
        for y in sorted((src / root).rglob("*")):
            if y.suffix not in (".yaml", ".yml") or not y.is_file():
                continue
            try:
                text = y.read_text()
            except UnicodeDecodeError:
                continue
            if re.search(r"^sources\s*:", text, re.M):
                out.append({"id": f"proj:{y.relative_to(src)}", "kind": "proj", "path": y})
    for cam in sorted((src / "contracts").rglob("*.cam")):
        if cam.name.endswith(SKIP_SUFFIXES):
            continue
        for target in SINGLE_TARGETS:
            out.append({"id": f"file:{cam.relative_to(src)}:{target}", "kind": "file",
                        "path": cam, "target": target})
    return out


def tree_hash(d):
    res = {}
    if not d.exists():
        return res
    for p in sorted(d.rglob("*")):
        if p.is_file() and "lib" not in p.relative_to(d).parts[:1] and ".lake" not in p.parts:
            data = p.read_bytes().replace(str(d).encode(), b"@OUT@")
            res[str(p.relative_to(d))] = hashlib.sha1(data).hexdigest()
    return res


def diag_codes(stdout):
    for line in reversed(stdout.strip().splitlines()):
        try:
            doc = json.loads(line)
        except json.JSONDecodeError:
            continue
        return sorted(f"{d.get('severity', '?')[0]}:{d.get('code', '?')}"
                      for d in doc.get("diagnostics", []))
    return []


def run(job, side, binary, work):
    safe = re.sub(r"[^A-Za-z0-9_.-]", "_", job["id"])
    outdir = work / "out" / side / safe
    if outdir.exists():
        shutil.rmtree(outdir)
    outdir.mkdir(parents=True)
    if job["kind"] == "file":
        cmd = [binary, job["path"].name, "-o", str(outdir), "--target", job["target"]]
        cwd = job["path"].parent
    else:
        y = job["path"]
        text = y.read_text()
        if re.search(r"^output_dir\s*:", text, re.M):
            text = re.sub(r"^output_dir\s*:.*$", f"output_dir: {outdir}", text, flags=re.M)
        else:
            text += f"\noutput_dir: {outdir}\n"
        tmp = y.with_name(f".emdiff-{side}-{y.name}")
        tmp.write_text(text)
        cmd = [binary, "--project", tmp.name]
        cwd = y.parent
    try:
        p = subprocess.run([*map(str, cmd), "--diagnostic-format", "json"], cwd=cwd,
                           capture_output=True, text=True, timeout=TIMEOUT_SECS)
        rc, codes, err = p.returncode, diag_codes(p.stdout), p.stderr.strip().splitlines()[-3:]
    except subprocess.TimeoutExpired:
        rc, codes, err = "timeout", [], []
    return {"rc": rc, "codes": codes, "stderr_tail": err, "files": tree_hash(outdir)}


def classify(b, n):
    bok, nok = b["rc"] == 0, n["rc"] == 0
    if not bok and not nok:
        return "both-fail" if b["codes"] == n["codes"] else "both-fail-different"
    if bok and not nok:
        return "newly-rejected"
    if not bok and nok:
        return "newly-accepted"
    if b["files"] != n["files"]:
        return "emitted-differently"
    if b["codes"] != n["codes"]:
        return "diagnostics-changed"
    return "identical"


def counter_delta(a, b):
    return sorted((collections.Counter(b) - collections.Counter(a)).elements()), \
        sorted((collections.Counter(a) - collections.Counter(b)).elements())


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base-bin", required=True, type=Path)
    ap.add_argument("--new-bin", required=True, type=Path)
    ap.add_argument("--rev", help="git revision whose corpus is used (default: working tree)")
    ap.add_argument("--out", required=True, type=Path)
    ap.add_argument("--filter", help="only inputs whose id matches this regex")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    args = ap.parse_args()

    repo = Path(__file__).resolve().parent.parent
    work = args.out.resolve()
    src = work / "src"
    export_tree(repo, args.rev, src)
    bins = {"base": str(args.base_bin.resolve()), "new": str(args.new_bin.resolve())}
    js = [j for j in jobs(src) if not args.filter or re.search(args.filter, j["id"])]

    results = collections.defaultdict(dict)
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        futures = {pool.submit(run, j, side, b, work): (j["id"], side)
                   for j in js for side, b in bins.items()}
        for fut in concurrent.futures.as_completed(futures):
            jid, side = futures[fut]
            results[jid][side] = fut.result()

    summary = []
    for j in js:
        b, n = results[j["id"]]["base"], results[j["id"]]["new"]
        changed = sorted(set(b["files"]) ^ set(n["files"])
                         | {k for k in set(b["files"]) & set(n["files"]) if b["files"][k] != n["files"][k]})
        added, removed = counter_delta(b["codes"], n["codes"])
        summary.append({"id": j["id"], "class": classify(b, n),
                        "base": {k: v for k, v in b.items() if k != "files"},
                        "new": {k: v for k, v in n.items() if k != "files"},
                        "codes_added": added, "codes_removed": removed,
                        "changed_files": changed})
    (work / "summary.json").write_text(json.dumps(summary, indent=1))

    counts = collections.Counter(s["class"] for s in summary)
    print(dict(sorted(counts.items())))
    for s in summary:
        if s["class"] in OK_CLASSES:
            continue
        detail = f"+{s['codes_added']} -{s['codes_removed']}"
        if s["class"] == "emitted-differently":
            detail += f" files={s['changed_files'][:5]}"
        print(f"  {s['class']:20} {s['id']}  {detail}")
    print(f"summary: {work / 'summary.json'}")
    return 0 if set(counts) <= OK_CLASSES else 1


if __name__ == "__main__":
    sys.exit(main())
