# Programs for paper 23

[Small dense pieces in graphs near the Moore bound](dense-pieces.pdf). AI wrote all of the programs. [`lean/`](lean/) has formal proofs of everything except the bipartite Theorem 1.6, and of Theorem 1.3 from degree 16 on.

| Program | What it does | Needs |
|---|---|---|
| `check_dense.py` | Checks the five graphs, the inequality and the constants, and samples the construction. Takes a few seconds. | Python 3.10 |
| `list_overlaps.py` | Lists all ways in which two pentagons on the same edge and path can overlap, and the dense graphs that result | NetworkX |
| `count_hs.py` | Counts the attached pentagons in the Hoffman–Singleton graph. There are two on each of the 252,000 sets. | NetworkX |
| `sample_cycles.py` | The full samples quoted in Section 7. Takes longer. | Python 3.10 |

`list_overlaps.py` prints six dense graphs. Five are the graphs of Theorem 1.3, and the sixth, with 25 edges, contains the Petersen graph.
