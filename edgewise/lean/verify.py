"""Rebuild the local Lean proofs and optionally replay them with Lean's kernel."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SHARED = HERE.parents[1] / 'subdivision' / 'lean' / 'proofs'
SHARED_MODULES = """SplineBinet SplineCommon SplineInsertion SplineLace SplineProduct
SplineSection SplineTN TNProductCoeff TNProductDelta TNProductDiff TNProductField
TNProductGrid TNProductWindow""".split()
IMPORT = re.compile(r'^import +([\w.]+)$', re.M)


def port(text):
    """Mechanical Mathlib spelling updates in the temporary copies only."""
    return (text.replace('if_true', 'ite_true').replace('if_false', 'ite_false')
            .replace('if_neg', 'ite_eq_right').replace('if_pos', 'ite_eq_left')
            .replace('finset_sum_coeff', 'finsetSum_coeff')
            .replace('coeff_monomial, Finset.', 'coeff_monomial, Finsupp.single_apply, Finset.'))


def run(cmd, cwd, env):
    proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    if proc.returncode or 'sorryAx' in proc.stdout:
        raise RuntimeError(f"{cmd} exited with {proc.returncode}\n{proc.stdout}")
    return proc.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('-j', type=int, default=2, help='maximum parallel compilers')
    args = parser.parse_args()
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    version = run(['lean', '--version'], HERE, env)
    if not re.search(r'\bversion 4\.36\.0\b', version):
        raise RuntimeError(version)
    print(version, flush=True)
    files = [SHARED / (n+'.lean') for n in SHARED_MODULES]
    files += sorted((HERE/'proofs').glob('*.lean'))
    names = {f.stem for f in files}
    if len(names) != len(files) or not {'Edgewise', 'EdgeExample'} <= names:
        raise RuntimeError('Missing main theorems or duplicate file names')
    with tempfile.TemporaryDirectory(prefix='edgewise-') as temp:
        root = Path(temp).resolve()
        folder = root
        env['LEAN_PATH'] = os.pathsep.join([str(root)] + [
            str(Path(p).resolve()) for p in env.get('LEAN_PATH', '').split(os.pathsep) if p])
        graph = {}
        for path in files:
            src = path.read_text()
            if re.search(r'\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|run_tac)\b', src):
                raise RuntimeError(str(path))
            if path.parent == SHARED:
                src = port(src)
            graph[path.stem] = {n for n in IMPORT.findall(src)
                                if not n.startswith(('Mathlib.', 'RealRooted.'))}
            if not graph[path.stem] <= names:
                raise RuntimeError(f'Unresolved import in {path}')
            (folder/path.name).write_text(src)
        order = TopologicalSorter(graph)
        order.prepare()

        def compile_one(name):
            out = run(['lean', '-j1', '-DwarningAsError=true', '-R', str(root),
                       '-o', str(folder/(name+'.olean')), str(folder/(name+'.lean'))], root, env)
            if name in {'EdgeKernel', 'EdgeInput', 'EdgeBridge', 'Edgewise', 'EdgeExample'}:
                print(out, flush=True)
            if name == 'Edgewise':
                for goal in ('question62', 'both_comparisons', 'from_subdivision_formulas'):
                    line = next((s for s in out.splitlines() if f"'Edge.{goal}'" in s), '')
                    if not line.endswith('[propext, Classical.choice, Quot.sound]'):
                        raise RuntimeError(f'Unexpected axiom report for {goal}: {line}')
            print(sha256((folder/(name+'.lean')).read_bytes()).hexdigest(), name,
                  'compiled', flush=True)

        with ThreadPoolExecutor(max_workers=args.j) as pool:
            while order.is_active():
                group = sorted(order.get_ready())
                list(pool.map(compile_one, group))
                order.done(*group)

        def replay_one(name):
            # A separate process per module also isolates the checker's imported environment.
            out = run(['leanchecker', '-v', name], root, env)
            if out != 'replaying ' + name:
                raise RuntimeError((name, out))
            print(name, 'replayed', flush=True)

        if args.replay:
            with ThreadPoolExecutor(max_workers=args.j) as pool:
                list(pool.map(replay_one, sorted(names)))
        print(len(files), 'modules compiled' + (' and replayed' if args.replay else ''))


if __name__ == '__main__':
    main()
