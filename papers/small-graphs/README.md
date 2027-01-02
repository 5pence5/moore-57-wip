# Programs for paper 19

[Small graphs that a Moore graph of degree 57 must contain](small-graphs.pdf) uses these programs. AI wrote all of them. [`lean/`](lean/) has formal
proofs of Theorems 1.1, 1.3, 1.4 and 1.5, and of parts 1 to 3 of Theorem 1.2. Part 4 of Theorem 1.2, on 14 vertices, is only partly in Lean.

| Program | What it does | Needs |
|---|---|---|
| `check_cases.py` | The 23 case analyses on 13 vertices. `python3 check_cases.py all` also checks the 368 on 14 vertices. Takes a few seconds. | Python 3.10 |
| `check_f2.py`, `check_cycle.py` | The finite steps in the proofs of Proposition 4.3 and Theorem 1.3 | NetworkX, SymPy |
| [`rules/`](rules/) | The searches for stiff graphs, the case analyses, and the programs that write the generated Lean files | pynauty, g++ |
| [`first-version/`](first-version/) | The programs of the first version of the paper, which counted copies. They reach the same result on 13 vertices in another way. | See its README |

## What has not been checked

- No person has read the proofs.
- On 14 vertices, Lean checks that 368 listed graphs occur. That the list of 379 stiff graphs is complete rests on two programs that agree. That 11 further graphs reduce only to X rests on one program, `rules/u14.py`.
- The numbers of graphs, such as 347,160, come from programs.
- The floating-point linear program on 15 vertices in Section 8 is a remark, and its code is not here.
