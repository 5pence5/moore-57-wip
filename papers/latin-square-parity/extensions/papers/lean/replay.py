"""Replay the finite proofs with the imports used in this draft.
Run in the Paper 8 Lean project environment (instructions in the README).
"""

import argparse
import os
import subprocess
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MODULES = {
    "Defs": "8f64cffec3fe77548a7e1396187a42c913334a461904352442f8a3ebaf02e2a8",
    "Sign": "a2f212402de19b80950114c63246f4da257af3b284cfb7c269510900540672df",
    "Span": "df528fe14116bfbc1d2840242b6de87482fc6cdfa77a38328416eadfbdd62b7e",
    "Sites": "314f2fd68dee39a8faa6b9f8ac7a96e1681cf1647a58f4eebb267508e30ad761",
    "Explicit": "ffd66963d65c362e94997f86c96f5d1407b41cc0479f6f26fd4c5b37447f172a",
    "Products": "b3041c17c9438e2aa9631695bbef6caa43c3a4be5486e00798a4470948304985",
}
IMPORTS = """import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity"""
EXPECTED = [
    "MolsParity.parityVector_of_factors",
    "LineCorrection.pathCoefficients",
    "LineCorrection.pathNecessary",
    "ConnectedSwitches.pathPair",
    "ConnectedSwitches.connectedSums",
]


def prepare(source, work):
    target = work / "MolsParity"
    target.mkdir()
    for name, sha in MODULES.items():
        f = name + ".lean"
        s = (source / "MolsParity" / f).read_text()
        if name == "Defs":
            s = s.replace("import Mathlib\n", IMPORTS + "\n", 1)
        if name == "Sign":
            s = s.replace(
                "finTwoArrowEquiv]", "finTwoArrowEquiv, Matrix.mulVec_diagonal]", 1
            )
        if sha256(s.encode()).hexdigest() != sha:
            raise RuntimeError(
                "Source mismatch in "
                + name
                + ". Use the version of Paper 8 specified in the README."
            )
        (target / f).write_text(s)
    for f in ["Composite.lean", "ConnectedSwitches.lean", "LineCorrection.lean"]:
        (work / f).write_bytes((HERE / f).read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "source", type=Path, nargs="?", default=Path.cwd(), help="Paper 8 Lean root"
    )
    parser.add_argument(
        "--prepare-only", action="store_true", help="Only verify dependency digests"
    )
    opts = parser.parse_args()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        prepare(opts.source.resolve(), work)
        print("Verified the six dependency source digests.", flush=True)
        if opts.prepare_only:
            return
        env = os.environ.copy()
        paths = [
            str(Path(d).resolve())
            for d in env.get("LEAN_PATH", "").split(os.pathsep)
            if d
        ]
        env["LEAN_PATH"] = os.pathsep.join([str(work)] + paths)
        result = ""
        for name in ["MolsParity/" + m for m in MODULES] + [
            "Composite",
            "LineCorrection",
            "ConnectedSwitches",
        ]:
            print("Checking " + name, flush=True)
            run = subprocess.run(
                ["lean", "-o", name + ".olean", name + ".lean"],
                cwd=work,
                check=False,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            print(run.stdout, end="", flush=True)
            run.check_returncode()
            result += run.stdout
        for theorem in EXPECTED:
            msg = f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if msg not in result:
                raise RuntimeError("Unexpected or missing axiom list for " + theorem)
        print("Passed.")


if __name__ == "__main__":
    main()
