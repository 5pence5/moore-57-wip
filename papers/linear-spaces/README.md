# Planar graphs determine Steiner systems and Latin squares

[Back to the collection](../../README.md)

[The paper](linear-spaces.pdf) ([source](linear-spaces.tex)) is about systems of points and lines in which any two points lie on exactly one line, with at least three points on every line and not all points on one line. Two such systems that are quantum isomorphic are isomorphic, and none of them has quantum symmetry. This covers all Steiner systems S(2, k, v) with v > k ≥ 3. The same holds for Latin squares and sets of orthogonal Latin squares. So the numbers of maps from planar graphs determine the strongly regular graphs that come from these systems, apart from small cases. The paper continues [paper 45](../planes-and-spaces/), which treats projective planes. It says nothing about the graph of degree 57.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. Our searches found no earlier source for the main results, and we make no claim of priority.

- [`lean/`](lean/) proves Theorems 1.1, 1.2 and 1.3 and part 1 of Theorem 1.4.
- `examples.py` builds the systems of parts 2 and 3 of Theorem 1.4 for small m and checks the degrees and the quantum isomorphism. It needs NumPy and takes a few seconds.
