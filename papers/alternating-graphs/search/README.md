# Searches for paper 16

These programs and logs support Theorem 1.3 of [Graphs that take turns at the Moore condition](../alternating-graphs.pdf). They need [python-sat](https://pysathq.github.io/) and run from this directory. AI generated all of them.

| Program | What it does |
|---|---|
| `cen.py k d case [period]` | One search with a centre. The case is `A1`, `A2` or `B`. |
| `tri4.py k d r lo hi [period]` | One search rooted at a vertex in exactly `r` triangles, when every vertex is in `lo` to `hi` triangles. |
| `cubec.py k d seconds workers [period]` | Splits cases A1 and A2 by the edges inside each branch. |
| `cube4.py k d r hi seconds workers [period]` | Splits the other searches in the same way. |
| `separate_encoding.py` | The separately written encoding for degree 5. |
| `second_program.py k r inner [lo hi [miss_u miss_w]]` | The separately written program for degree 6. It shares no code with the others. |
| `second6.py workers seconds` | Runs all degree 6 pieces of the second program. |

`d` is the number of graphs in the sequence required to have no 4-cycle. Here it is 2. With period 2 the first graph must also return. The environment variable `SOLVER=glucose4` changes the solver from CaDiCaL to Glucose.

| Result | Commands | Confirmed by |
|---|---|---|
| Degree 5, any number of graphs | `cubec.py 5 2 900 4`, `cen.py 5 2 B`, `cube4.py 5 2 2 2 900 4` | Two solvers and a second program |
| Degree 6, two graphs | `cubec.py 6 2 2000 4 2`, `cen.py 6 1 B`, `cube4.py 6 2 3 3 2000 4 2`, `cube4.py 6 2 2 2 2000 4 2` | A second program: `second6.py 4 2000`, logs `degree6_second_*.txt` |

The logs list each piece with its outcome and the time in seconds. `UNSAT` means that the piece has no solution. Some pieces in degree 6 take more than ten minutes. In the second program's log for the cases with a centre, some pieces were run whole that `second6.py` now splits. We stored no certificates of unsatisfiability.

`average_triangles.py` is separate from these searches. For each denominator r up to 10 it lists the degrees k that Section 5 of the paper leaves when the average number of triangles at a vertex is C/r. It needs `sympy` and prints pairs (k, C).

`simple_groups_993.py` does the finite checks in the proofs of Lemma 5.4 and Theorem 1.4. It needs `sympy`, takes about a second and ends with `all checks passed`.
