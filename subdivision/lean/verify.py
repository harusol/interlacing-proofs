"""Recompile the proof modules in a new directory. Optionally run leanchecker."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from graphlib import TopologicalSorter

ROOT = Path(__file__).resolve().parent


def run(command, cwd, env):
    proc = subprocess.run(command, cwd=cwd, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode or 'sorryAx' in proc.stdout:
        raise RuntimeError(f'{command}\n{proc.stdout}')
    return proc.stdout.strip()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true', help='replay each module after compilation')
    parser.add_argument('-j', type=int, default=2, help='number of simultaneous processes')
    args = parser.parse_args()
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    version = run(['lean', '--version'], ROOT, env)
    if not re.search(r'\bversion 4\.29\.1\b', version):
        raise RuntimeError('Expected Lean 4.29.1, got ' + version)
    print(version, flush=True)
    dirs = [ROOT/'proofs']
    with tempfile.TemporaryDirectory(prefix='interlacing-') as tmp:
        work = Path(tmp).resolve()
        src, build = work/'src', work/'build'
        src.mkdir()
        build.mkdir()
        imports = {}
        for folder in dirs:
            for path in sorted(folder.glob('*.lean')):
                content = path.read_text()
                if path.stem in imports or re.search(
                        r'\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|run_tac)\b', content):
                    raise RuntimeError(str(path))
                imports[path.stem] = {m for m in re.findall(r'^import +([\w.]+)', content, re.M)
                                      if not m.startswith('Mathlib.')}
                shutil.copyfile(path, src/path.name)
        if not {'CombineFinish', 'Question63', 'Eight', 'FourCriterion', 'FourCarriers', 'TetraFinish'} <= imports.keys():
            raise RuntimeError('missing endpoint')
        if any(not deps <= imports.keys() for deps in imports.values()):
            raise RuntimeError('unresolved import')
        env['LEAN_PATH'] = os.pathsep.join([str(build)] + [
            str(Path(p).resolve()) for p in env.get('LEAN_PATH', '').split(os.pathsep) if p])
        order = TopologicalSorter(imports)
        order.prepare()

        def compile_one(name):
            f = src/(name+'.lean')
            output = run(['lean', '-j1', '-DwarningAsError=true', '-R', str(src),
                          '-o', str(build/(name+'.olean')), str(f)], src, env)
            if name in ('EulerianTN','Question63','CombineFinish','Eight',
                        'TetraFinish','FourCriterion','FourCarriers','AllSections'):
                print(output, flush=True)
            print(sha256(f.read_bytes()).hexdigest(), name, 'compiled', flush=True)

        def replay_one(name):
            output = run(['leanchecker', '-v', name], src, env)
            if output != 'replaying '+name:
                raise RuntimeError((name, output))
            print(name, 'replayed', flush=True)

        with ThreadPoolExecutor(max_workers=args.j) as pool:
            while order.is_active():
                group = sorted(order.get_ready())
                list(pool.map(compile_one, group))
                order.done(*group)
            if args.replay:
                list(pool.map(replay_one, sorted(imports)))
        print(len(imports), 'modules compiled' + (' and replayed' if args.replay else ''))


if __name__ == '__main__':
    main()
