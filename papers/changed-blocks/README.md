# How many blocks must change

[Back to the collection](../../README.md)

[The paper](changed-blocks.pdf) ([source](changed-blocks.tex)) compares two families of sets that contain every pair of points equally often. It asks how many sets must differ if only a few may differ at each point, and applies the answer to Moore graphs. It puts several bounds of [paper 26](../recovering-sets/), [paper 27](../erased-vertices/), [paper 40](../strongly-regular-erased/) and [paper 44](../forced-structure/) on one curve, and says which parts they already had. It says nothing about whether the graph of degree 57 exists.

With 47 of the 57 branches kept, 117 of the 560 erased neighbourhoods determine the whole graph, and a second completion would change at least 444. Whether 47 branches alone determine the graph is open.

This is version 3. Version 2 improved 239 and 322 to 117 and 444. Version 3 adds credit: the exchange of points and planes is a case of the design switching of [Ihringer and Simoens](https://arxiv.org/abs/2508.11523), and Gordon Royle [suggested](https://symomega.wordpress.com/2009/09/11/i-want-more-moore-graphs/) the use of PG(3,7) in 2009. [Paper 68](../second-graph/) shows that the exchanged graph is a different one. All versions are of 2 January 2027.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority. If two sets share at most one point, both ends of the curve were known: one is a theorem of Deza, the other is due to Gray and Ramsay.

- [`lean/`](lean/) proves the main results. The general curve (Proposition 1.2), the example that shows Theorem 1.1 is sharp, and Theorem 1.5 on exactly 400 vertices are by hand.
- `check_curve.py` computes the numbers on the curve.
- `check_exchange50.py` exchanges 15 points for 15 planes in the graph of degree 7 and checks that the result is again a Moore graph.

Both programs use only the standard library and take about a second.
