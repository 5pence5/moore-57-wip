# How many branches determine a Moore graph

[Back to the collection](../../README.md)

[The paper](kept-branches.pdf) ([source](kept-branches.tex)) shows that any 49 of the 57 branches around a vertex of a Moore graph of degree 57 would determine the rest of the graph. So 456 erased vertices could be restored in at most one way. In general, m branches can be erased from a graph of degree k if k − m ≥ (m − 1)² and k − m > m. In the graph of degree 7, four branches are enough and three are not. Whether 48 branches are enough at degree 57 is open. The paper says nothing about whether the graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority.

- [`lean/`](lean/) proves the main theorem, its consequence for symmetries, and the test with integer vectors.
- `check_branches.py` checks the statements about the graph of degree 7 exactly, and the arithmetic for 48 branches at degree 57. It uses only the standard library and takes less than a second.
