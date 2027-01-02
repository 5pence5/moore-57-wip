# Programs for paper 19

[Small graphs that a Moore graph of degree 57 must contain](small-graphs.pdf) uses these programs. AI wrote all of them. [`lean/`](lean/) has formal
proofs of Theorem 1.2 and Propositions 3.1 and 3.2. Theorem 1.1 is not proved in Lean.

| Program | What it does | Needs |
|---|---|---|
| `check_cases.py` | The five case analyses on 13 vertices, in a second or two. `python3 check_cases.py all` runs all 67 with `cases.cpp`, in under a minute. | Python 3.10, and g++ for all 67 |
| `check_f1.py`, `check_f2.py`, `check_cycle.py` | The finite steps in the proofs of Propositions 3.1 and 3.2 and Theorem 1.2 | NetworkX, SymPy |
| `count/counts.py M 57 out.pkl` | The count of every graph on at most M vertices | pynauty, and `geng` from nauty |
| `count/forced.py`, `count/exact13.py`, `count/exact14.py` | The counting steps for 12, 13 and 14 vertices, in exact arithmetic | SciPy, and NetworkX for 14 |
| `count/hs_check.py`, `count/hs_check13.py` | Compares the formulas at degree 7 with direct counts in the Hoffman–Singleton graph | NetworkX |
| `search/search.py` | The search that found the case analyses | NumPy, python-sat, a C++ compiler |

To repeat the counting, run these from `count/`. Everything up to 13 vertices takes a few minutes. The step to 14 takes longer and more memory.

```sh
python3 counts.py 12 57 c12.pkl && python3 forced.py c12.pkl
python3 counts.py 13 57 c13.pkl && python3 exact13.py c13.pkl
python3 counts.py 14 57 c14.pkl && python3 exact14.py c14.pkl
python3 counts.py 12 7 c12_7.pkl && python3 hs_check.py c12_7.pkl
python3 counts.py 13 7 c13_7.pkl && python3 hs_check13.py c13_7.pkl
```

Expected: four graphs marked `undecided` at 12 vertices, which Propositions 3.1 and 3.2 settle, one graph left at 13, and 38 left on at most 14 vertices.

## What has not been checked

- No person or second AI has read the argument for 13 and 14 vertices.
- The formulas on 14 vertices come from one program. Those on at most 13 were compared with direct counts at degree 7.
- The floating-point linear program on 15 vertices in Section 6 is a remark, and its code is not here.
