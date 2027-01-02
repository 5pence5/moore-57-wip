# Graphs forced in large sum graphs

[Back to the collection](../../README.md)

[The paper](sum-graphs.pdf) ([source](sum-graphs.tex)) takes a set S in a finite abelian group of odd order and joins two elements when their sum is in S. It describes exactly the finite graphs that appear for every large enough S. It says nothing about whether the graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority.

- [`lean/`](lean/) proves the description and the result on odd graphs. The corollary on polarity graphs and the examples are by hand.
- `check_forced.py` checks which of twelve well-known graphs are forced. It uses only the standard library and takes about a second.
