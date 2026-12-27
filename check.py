"""Build a source-locked selection of period theorems and their applications.

Use "lake env python check.py" after obtaining the source and Mathlib cache.
The upstream checkout is read only. Every original source is checked against
its pinned Git blob ID. Local input files are checked against SHA-256.
"""
from __future__ import annotations
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

from selected_source import CHANGED, select

BASE = Path(__file__).resolve().parent
PLAN = json.loads((BASE / "sources.json").read_text(encoding="utf-8"))
BUILD = BASE / "build"
STAGED = BUILD / "source"
OUT = BUILD / "lib" / "lean"
LOG = BUILD / "logs"
IDENT = re.compile(r"^\w+(?:\.\w+)*$")


def path(name):
    if not IDENT.fullmatch(name):
        raise ValueError(f"Invalid module name {name!r}")
    return Path(*name.split(".")).with_suffix(".lean")


def digest(raw):
    return sha256(raw).hexdigest()


def load_selection(targets, upstream):
    chosen = {}
    busy = set()
    def visit(name):
        if name in chosen:
            return
        if name in busy:
            raise ValueError(f"Dependency cycle at {name}")
        busy.add(name)
        rel = path(name)
        vendor = name in PLAN["oai"]
        entry = PLAN["oai" if vendor else "local"][name]
        deps = entry["deps"] + entry.get("oai", [])
        for parent in deps:
            visit(parent)
        src = (upstream / "lean" if vendor else BASE) / rel
        raw = src.read_bytes()
        if vendor:
            blob = sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            if blob != entry["blob"]:
                raise ValueError(f"Original Git blob differs for {name}")
            raw = select(name, raw)
            projected = entry.get("selected_sha256")
            if bool(projected) != (name in CHANGED):
                raise ValueError(f"Unexpected selection status for {name}")
            if projected and digest(raw) != projected:
                raise ValueError(f"Unexpected proof file after selection at {name}")
        elif digest(raw) != entry["sha256"]:
            raise ValueError(f"Local source differs for {name}")
        target = STAGED / rel
        if not target.exists() or target.read_bytes() != raw:
            target.parent.mkdir(exist_ok=True, parents=True)
            target.write_bytes(raw)
        h = sha256(raw)
        h.update(PLAN["lean"].encode())
        h.update(PLAN["mathlib"].encode())
        for parent in deps:
            h.update(chosen[parent][1].encode())
        chosen[name] = (deps, h.hexdigest())
        busy.remove(name)
    for target in targets:
        visit(target)
    return chosen


def compile_module(name, key, lean, env, resume):
    rel = path(name)
    out = (OUT / rel).with_suffix(".olean")
    record = (LOG / rel).with_suffix(".ok")
    report = (LOG / rel).with_suffix(".log")
    if resume and out.is_file() and record.is_file() and record.read_text() == key:
        return "cached"
    out.parent.mkdir(exist_ok=True, parents=True)
    report.parent.mkdir(exist_ok=True, parents=True)
    if record.is_file():
        record.unlink()
    cmd = [lean, "-j1"]
    if name in PLAN["oai"]:
        cmd.append("-DautoImplicit=false")
    if name in CHANGED:
        cmd.append("-DElab.async=false")
    cmd += ["-o", str(out), str(rel)]
    with report.open("wb") as f:
        code = subprocess.run(cmd, cwd=STAGED, env=env, stdout=f,
                              stderr=subprocess.STDOUT).returncode
    transcript = report.read_text(encoding="utf-8", errors="replace")
    if code or not out.is_file() or "declaration uses " + chr(96) + "sorry" in transcript:
        raise RuntimeError(f"Compilation failed for {name}. See {report}\n{transcript[-2200:]}")
    record.write_bytes(key.encode())
    return "built"


def substantial(name):
    return name in CHANGED or any(t in name for t in (
        ".Proofs.", ".Deep.Absolute.PP", ".Deep.Relative.", ".Deep.Frob.",
        ".MumfordTate.M.MarkModel", ".Geo.Katz.", "PeriodInputs"))


def build(selection, lean, env, jobs, resume):
    done = set()
    dependents = {}
    queue = []
    count = {}
    for name, (deps, _) in selection.items():
        count[name] = len(set(deps))
        if not count[name]:
            queue.append(name)
        for p in set(deps):
            dependents.setdefault(p, []).append(name)
    active = {}
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while queue or active:
            while queue and len(active) < jobs:
                if any(substantial(k) for k in active.values()) or (substantial(queue[-1]) and active):
                    break
                name = queue.pop()
                task = pool.submit(compile_module, name, selection[name][1], lean, env, resume)
                active[task] = name
            for task in wait(active, return_when=FIRST_COMPLETED).done:
                name = active.pop(task)
                status = task.result()
                done.add(name)
                if name in PLAN["local"] or len(done) % 50 == 0:
                    print(f"{len(done)}/{len(selection)} {status} {name}", flush=True)
                for child in dependents.get(name, []):
                    count[child] -= 1
                    if count[child] == 0:
                        queue.append(child)
    if len(done) != len(selection):
        raise RuntimeError("Incomplete build")
    print(f"Checked selection of {len(done)} modules in {time.monotonic()-start:.1f} seconds.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, default=BASE/".inputs"/"math")
    parser.add_argument("--only", nargs="+", metavar="MODULE", help="Restrict to a transitive closure")
    parser.add_argument("--check-sources", action="store_true")
    parser.add_argument("--resume", action="store_true", help="Reuse this workspace's own previous build")
    parser.add_argument("--jobs", type=int, default=1)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--scan", action="store_true", help="Audit the graph without a second replay")
    mode.add_argument("--over", metavar="FILE", help="Replay over previously compiled upstream imports")
    parser.add_argument("--replay", nargs="+", metavar="NAME",
                        help="After the build, give one module and one or more theorem names")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    targets = args.only or PLAN["targets"]
    if not set(targets) <= set(PLAN["local"]):
        parser.error("Requested module absent from sources.json")
    chosen = load_selection(targets, args.upstream.resolve())
    print(f"Validated {len(chosen)} source files", flush=True)
    if args.check_sources:
        return
    lean = shutil.which("lean")
    if not lean:
        raise RuntimeError("Lean not found on PATH")
    version = subprocess.check_output([lean, "--version"], text=True)
    if "version " + PLAN["lean"] + "," not in version:
        raise RuntimeError(f"Unexpected toolchain {version}")
    print(version.strip())
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(OUT)] + [
        str((Path.cwd()/part).resolve()) for part in env.get("LEAN_PATH","").split(os.pathsep) if part])
    env["LEAN_NUM_THREADS"] = "1"
    build(chosen, lean, env, args.jobs, args.resume)
    if args.replay:
        if len(args.replay) < 2 or args.replay[0] not in chosen:
            parser.error("--replay requires a built module followed by theorem names")
        audit = ["--scan"] if args.scan else ["--over", args.over] if args.over else []
        subprocess.run([lean, "-j1", "--run", "Verify.lean", *audit, *args.replay],
                       cwd=BASE, env=env, check=True)


if __name__ == "__main__":
    main()
