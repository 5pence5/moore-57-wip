# Restoring erased vertices of a Moore graph

[Back to the collection](../../README.md)

[The paper](erased-vertices.pdf) ([source](erased-vertices.tex)) shows that any 111 erased vertices of a Moore graph of degree 57 could be restored in only one way, and describes exactly which sets of 112 could not. The general number is 2k − 3 for degree k ≥ 7. It says nothing about whether the graph of degree 57 exists.

[Paper 40](../strongly-regular-erased/) continues this for strongly regular graphs, with one inequality that also gives the number 111 for degree 57.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority.

- [`lean/`](lean/) proves the main theorem and the statement on extending isomorphisms.
- `check_erased.py petersen` tests all sets of up to five vertices of the Petersen graph. `check_erased.py rook` checks the example with 16 vertices.
- `check_hs.py 150 1` samples sets of 11 and 12 vertices of the Hoffman–Singleton graph. It takes a few minutes.
- `check_twenty.py` checks a set of 20 vertices that contains no pair set and can be restored in two ways.

The programs need the package `python-sat`.
