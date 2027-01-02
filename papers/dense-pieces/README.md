# Programs for paper 23

[Small dense pieces in graphs near the Moore bound](dense-pieces.pdf). AI wrote all of the programs. [`lean/`](lean/) has formal proofs of all eight theorems.

| Program | What it does | Needs |
|---|---|---|
| `check_dense.py` | Checks the five graphs, the inequality and the constants, and samples the construction. Takes a few seconds. | Python 3.10 |
| `list_overlaps.py` | Lists all ways in which two pentagons on the same edge and path can overlap, and the dense graphs that result | NetworkX |
| `meet.py` | Finds the ways in which a Petersen graph and a copy of U, or two copies of U, can meet (end of Section 3). Two copies of U take about ten minutes and 1 GB of memory. | Python 3.10 |
| `count_hs.py` | Counts the attached pentagons in the Hoffman–Singleton graph. There are two on each of the 252,000 sets. | NetworkX |
| `sample_cycles.py` | The full samples quoted in Section 8. Takes longer. | Python 3.10 |

`list_overlaps.py` prints six dense graphs. Five are the graphs of Theorem 1.3, and the sixth, with 25 edges, contains the Petersen graph.
