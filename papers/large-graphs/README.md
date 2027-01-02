# Large graphs of fixed diameter for every large degree

[Back to the collection](../../README.md)

[The paper](large-graphs.pdf) ([source](large-graphs.tex)) asks how many vertices a graph can have when each vertex has at most Δ neighbours and any two are joined by a short path. For paths of at most two steps the limit is Δ² + 1. The paper reaches Δ² − Δ^1.513 for every large Δ. The best bound we found in the literature is Δ² − 2Δ^1.525. For almost every Δ the paper reaches Δ² − Δ^1.051. The same method gives bounds for every fixed path length, and for bipartite graphs. It says nothing about whether a graph with 3,250 vertices and degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. Our search for earlier work was short, so we make no claim of priority.

- [`lean/`](lean/) proves most of the paper from Jia's published theorem on primes in short intervals. Its README lists the four small cases that are proved on paper only.
- `check_products.py` checks small products for paths of two and three steps.
- `check_flags.py` checks a case with four steps and a bipartite graph. It needs NumPy.
- `check_regular.py 53 59 12 40` builds a graph of degree 59 with 2,968 vertices and checks it from its edges. `check_regular.py table` recomputes the table.
