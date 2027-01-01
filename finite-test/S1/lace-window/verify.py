"""Rebuild selected Lean endpoints and all local imports, then replay each module."""
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "interlacing" / "proofs"


def sources(endpoints):
    files = {}
    graph = {}

    def visit(name):
        if name in files:
            return
        options = [d / (name + ".lean") for d in (HERE, PREVIOUS)]
        path, = (p for p in options if p.is_file())
        code = path.read_text()
        if re.search(r"\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|run_tac)\b", code):
            raise ValueError("Unexpected declaration in " + name)
        files[name] = path
        graph[name] = [dep for dep in re.findall(r"^import +([\w.]+)", code, re.M)
                       if not dep.startswith("Mathlib.")]
        for dep in graph[name]:
            visit(dep)

    for name in endpoints:
        visit(name)
    return files, graph


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--geometry", action="store_true", help="include the actual tetrahedral realization")
    parser.add_argument("-j", type=int, default=2)
    args = parser.parse_args()
    endpoints = ["WindowColumns", "WindowGlue", "WindowSharp"]
    if args.geometry:
        endpoints.append("WindowGeometry")
    files, graph = sources(endpoints)
    with tempfile.TemporaryDirectory(prefix="lace-window-") as tmp:
        root = Path(tmp).resolve()
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join([str(root)] + [
            str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p])

        def run(*cmd):
            result = subprocess.run(cmd, cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            if result.returncode or "sorryAx" in result.stdout:
                raise RuntimeError(f"{cmd}\n{result.stdout}")
            return result.stdout.strip()

        version = run("lean", "--version")
        if not re.search(r"\bversion 4\.29\.1\b", version):
            raise RuntimeError(version)
        print(version, flush=True)

        for name, path in files.items():
            shutil.copyfile(path, root / (name + ".lean"))

        def build(name):
            src = root / (name + ".lean")
            out = run("lean", "-j1", "-DwarningAsError=true", "-o", name + ".olean", src.name)
            if name.startswith("Window"):
                print(out, flush=True)

        def replay(name):
            msg = run("leanchecker", "-v", name)
            if msg != "replaying " + name:
                raise RuntimeError(msg)
            snapshot = (root / (name + ".lean")).read_bytes()
            if snapshot != files[name].read_bytes():
                raise RuntimeError("source changed during verification: " + name)
            digest = hashlib.sha256(snapshot).hexdigest()
            return f"{digest}  {name}  compiled and replayed"

        order = TopologicalSorter(graph)
        order.prepare()
        with ThreadPoolExecutor(max_workers=args.j) as pool:
            while order.is_active():
                group = sorted(order.get_ready())
                list(pool.map(build, group))
                order.done(*group)
            for line in pool.map(replay, sorted(files)):
                print(line, flush=True)
        print(len(files), "modules compiled and replayed")


if __name__ == "__main__":
    main()
