"""Run the documented Python checks. Lean has separate build instructions."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CHECKS = [
    ("staircase", "certificate/diff.py"),
    ("staircase", "certificate/outer.py"),
    ("subdivision", "tetra.py"),
    ("subdivision", "tetra.py", "--test"),
    ("subdivision", "knots.py"),
    ("subdivision", "criterion.py", "--test"),
    ("subdivision", "factor_certificate.py"),
    ("edgewise", "check.py"),
    ("finite-test/S1/lace-window", "test_window.py"),
    ("finite-test/S1/lace-window", "check_geometry.py"),
    ("finite-test/S1/lace-window", "check_solid.py"),
]


def main():
    if sys.version_info < (3, 9):
        sys.exit("Python 3.9 or newer is required.")
    for directory, script, *args in CHECKS:
        print(f"\n>>> {directory}/{script}", *args, flush=True)
        # Ignore PYTHONOPTIMIZE so assertions stay active in each subprocess.
        result = subprocess.run(
            [sys.executable, "-E", "-s", "-B", script, *args],
            cwd=ROOT / directory,
        )
        if result.returncode:
            sys.exit(f"Check failed in {directory}/{script} (exit {result.returncode})")
    print(f"\nAll {len(CHECKS)} Python checks passed. Lean was not run.")


if __name__ == "__main__":
    main()
