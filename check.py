"""Run the public numerical and combinatorial checks. No network access is needed."""

import argparse
import os
import subprocess
import sys
from importlib.util import find_spec
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CHECKS = {
    "windows": ("examples/windows/check.py",),
    "classes": ("examples/parallel-classes/check.py",),
    "parity": ("papers/petersen-parity/check_signs.py",),
    "subgraphs": ("papers/potential-subgraphs/verify_note.py",),
    "critical": ("papers/critical-group/check_profile.py",),
    "ranks": (
        "papers/rank-bounds/check_arithmetic.py",
        "papers/rank-bounds/check_quinary.py",
        "papers/rank-bounds/check_parity.py",
        "papers/rank-bounds/check_joint_bound.py",
    ),
    "swap": ("papers/planar-swap/check_swap.py",),
    "rigidity": ("papers/rigidity/check_rigidity.py",),
    "obstacles": ("papers/ruling-out/check_obstacles.py",),
    "latin": ("papers/latin-square-parity/check_parity.py",),
    "cycles": ("papers/cycle-lengths/check_deletions.py",),
    "planes": (
        "papers/projective-planes/check_planes.py",
        "papers/projective-planes/check_orders.py",
    ),
    "planar": ("papers/planar-planes/check_planar.py",),
    "three": ("papers/three-branches/check_three.py",),
    "distance": ("papers/close-graphs/check_distance.py",),
    "pentagons": ("papers/pentagon-systems/check_pentagons.py",),
    "independent": (
        "papers/independent-sets/check_sets.py",
        "papers/independent-sets/families.py",
        "papers/independent-sets/overlap.py",
    ),
    "small": ("papers/small-graphs/check_cases.py",),
    "turns": ("papers/alternating-graphs/check_alternating.py",),
    "order-two": ("papers/order-two/check_order_two.py",),
    "distance-regular": ("papers/distance-regular/check_arrays.py",),
    "apart": (
        "papers/telling-apart/check_apart.py",
        "papers/telling-apart/check_one_round.py",
        "papers/telling-apart/check_families.py",
        "papers/telling-apart/check_half.py",
    ),
    "many": (
        "papers/many-branches/check_shears.py",
        "papers/many-branches/check_join.py",
    ),
    "robber": ("papers/telling-apart/check_robber.py",),
    "target": ("papers/latin-target/check_ternary.py", "papers/latin-target/check_cyclic.py"),
    "dense": ("papers/dense-pieces/check_dense.py",),
    "hamilton": (
        "papers/hamilton-cycles/check_cycles.py",
        "papers/hamilton-cycles/games729/check.py",
    ),
    "alike": ("papers/alike-edges/check_explicit.py",),
    "families": (
        "papers/close-families/check_steps.py",
        "papers/close-families/check_pairs.py",
        "papers/close-families/check_sharp.py",
        "papers/close-families/check_regular.py",
        "papers/close-families/check_hexagon.py",
    ),
    "four-hundred": ("papers/graph-400/check_parameters.py",),
    "balance": ("papers/balanced-colourings/check_balance.py",),
    "conway": ("papers/vertex-transitive/check_conway.py",),
    "erased": ("papers/strongly-regular-erased/check_restore.py",),
    "forced": (
        "papers/forced-structure/check_exchange.py",
        "papers/forced-structure/check_hyperovals.py",
    ),
    "changed": (
        "papers/changed-blocks/check_curve.py",
        "papers/changed-blocks/check_exchange50.py",
    ),
    "sums": ("papers/sum-graphs/check_forced.py",),
    "triples": ("papers/linear-spaces/examples.py",),
    "spaces": (
        "papers/planes-and-spaces/check_spaces.py",
        "papers/planes-and-spaces/check_cube.py",
    ),
    "branches": (
        "papers/kept-branches/check_branches.py",
        "papers/kept-branches/check_forty_eight.py",
        "papers/kept-branches/test_facts.py",
    ),
    "coverings": ("papers/extremal-coverings/check_coverings.py",),
    "central": ("papers/central-vertices/check_central.py",),
    "almost": ("papers/almost-planes/search_small.py",),
    "one-at-a-time": ("papers/one-at-a-time/check_example.py",),
    "completing": ("papers/completing/check_completing.py",),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", nargs="?", choices=["all", *CHECKS], default="all")
    parser.add_argument(
        "-v", "--verbose", action="store_true", help="show the individual calculations"
    )
    args = parser.parse_args()
    if sys.version_info < (3, 10):
        parser.error("Use Python 3.10 or later.")
    groups = list(CHECKS) if args.group == "all" else [args.group]
    if {"subgraphs", "ranks", "planes", "distance", "turns", "apart", "many", "hamilton", "families", "independent", "balance", "spaces", "triples"}.intersection(groups) and find_spec("numpy") is None:
        parser.error("The subgraph, rank, plane, distance, turns, apart, many, hamilton, families, independent, balance, spaces and triples checks need NumPy. Run python3 -m pip install numpy.")
    if "independent" in groups and find_spec("sympy") is None:
        parser.error("The independent set checks need SymPy. Run python3 -m pip install sympy.")
    if {"ranks", "turns"}.intersection(groups) and find_spec("sympy") is None:
        parser.error("The rank and turns checks also need SymPy. Run python3 -m pip install 'numpy>=2' sympy.")
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    env["PYTHONUTF8"] = "1"
    env["OPENBLAS_NUM_THREADS"] = "1"
    env["OMP_NUM_THREADS"] = "1"
    count = 0
    for group in groups:
        for script in CHECKS[group]:
            print(f"Checking {script}", flush=True)
            result = subprocess.run(
                [sys.executable, "-B", str(ROOT / script)],
                cwd=ROOT,
                env=env,
                encoding="utf-8",
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                check=False,
            )
            if result.returncode or args.verbose:
                print(result.stdout, end="")
            if result.returncode:
                raise SystemExit(f"Failed at {script}")
            count += 1
    print(f"Passed {count} of {count} checks.")


if __name__ == "__main__":
    main()
