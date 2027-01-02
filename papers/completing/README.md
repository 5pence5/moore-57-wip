# Completing a Moore graph that lacks a few vertices

[Back to the collection](../../README.md)

[The paper](completing.pdf) ([source](completing.tex)) takes a graph on k² + 1 vertices that satisfies the rule for a Moore graph of degree k outside a small set of vertices. Nothing is assumed about that set. For k ≥ 17 and at most (4k − 1)/3 vertices in the set, the edges inside it can be replaced so that the whole graph becomes a Moore graph. At degree 57 this allows 75 of the 3,250 vertices. The vertices are put back one at a time.

As an application, suppose that in a 57-regular graph on 3,250 vertices some 71 vertices meet every pair that breaks the rule. Then the graph is a Moore graph, or a Moore graph after one edge swap, or at least 224 of its vertices do not reach all others in two steps. [Paper 58](../central-vertices/) had this for 29 vertices. The paper does not decide whether the graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority. We found no earlier theorem of this kind for Moore graphs, which does not show that the result is new. For projective planes similar theorems are known, and the paper names some.

- [`lean/`](lean/) proves all theorems of the paper.
- [`check_completing.py`](check_completing.py) checks the example of degree 4 and the numbers in the text. It uses only the standard library and takes less than a second.
