# Sets determined by their pair counts

[Back to the collection](../../README.md)

[The paper](recovering-sets.pdf) ([source](recovering-sets.tex)) takes a list of sets and asks when you can recover them from how often each pair of points occurs together. If there are m sets with at least n points each, and any two share at most M points, you can whenever M(m + 2) < 2n. This limit cannot be raised. It follows that a few erased blocks of a design, or erased vertices of a strongly regular graph, can be restored in only one way. It says nothing about whether a graph of degree 57 exists.

[Paper 40](../strongly-regular-erased/) continues this for strongly regular graphs, with one inequality that also gives the number 111 for degree 57.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. The case M = 1 with sets of equal size is a theorem of Gray and Ramsay from 2000. We make no claim of priority for the rest.

- [`lean/`](lean/) proves the main theorem, the exact limit, and the results on designs and strongly regular graphs.
- `check_sets.py m` tests the main theorem for m sets with linear programmes. Use m = 4 or 5, or `check_sets.py 6 3000` for a sample. It needs NumPy, SciPy and NetworkX.
- `check_symplectic.py` builds strongly regular graphs in which four erased vertices can be restored in two ways. It needs NumPy.
