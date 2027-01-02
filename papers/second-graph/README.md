# Points, planes and a second Moore graph

[Back to the collection](../../README.md)

[The paper](second-graph.pdf) ([source](second-graph.tex)) looks at a plan that Gordon Royle [suggested in 2009](https://symomega.wordpress.com/2009/09/11/i-want-more-moore-graphs/): build a Moore graph of degree 57 from the 400 points and 2,850 lines of the projective space PG(3,7). If such a graph exists, exchanging the points for the planes gives a second Moore graph, and the paper proves that the two are never isomorphic. So there is no such graph, or there are at least two. It does not say which.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority. The exchange itself is not new: it is in [paper 54](../changed-blocks/), and it is a case of the design switching of [Ihringer and Simoens](https://arxiv.org/abs/2508.11523).

- [`lean/`](lean/) proves all results about degree 57 and the general exchange.
- `check_known.py` tries the exchange on the known graphs with 50, 56 and 77 vertices. Its results are in `check_output.txt`. It needs the Python package `networkx` and a C compiler, and is not part of `check.py`.
