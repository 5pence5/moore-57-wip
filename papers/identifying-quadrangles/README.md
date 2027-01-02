# Programs for paper 25

[Small identifying sets in generalised quadrangles](identifying-quadrangles.pdf). AI wrote all of the programs. [`lean/`](lean/) has formal proofs of the general theorems.

All three programs need NumPy and [galois](https://pypi.org/project/galois/), and take a few seconds to a minute. They are not part of `check.py`.

| Program | What it does |
|---|---|
| `check_resolving.py` | Builds the sets of Theorem 2.1 in W(q) for q = 2, 3, 4, 5, 7, 8, 9 and in one other quadrangle of order 8, and compares the distances of all vertices. At q = 2, which the theorem leaves out, only some choices work. The last line starts from a point that is not regular, and there the construction fails. |
| `check_codes.py` | Builds the codes of Theorem 1.2 for q = 3, 4, 5, 7 and, for T₂\*(O), q = 4, 8, and tests every vertex. |
| `check_six_lines.py q` | Looks for the six lines of Theorem 1.3 at q = 2, 3 or 4 and tests the code on every point. |
