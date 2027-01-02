# Planar graphs tell projective planes apart, but not projective spaces

[Back to the collection](../../README.md)

[The paper](planes-and-spaces.pdf) ([source](planes-and-spaces.tex)) shows that the numbers of maps from planar graphs determine every finite projective plane, up to exchanging points and lines. It also shows that the incidence graph of a finite projective plane has no quantum symmetry. In dimension three and above, planar graphs are not enough: for every even q there is a different design with the same counts as the points and hyperplanes of PG(d,q). The paper continues [paper 11](../planar-planes/) and replaces its conjectures, two of which were false. It says nothing about the graph of degree 57.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. Two quick searches found no earlier source for the main results, and we make no claim of priority.

- [`lean/`](lean/) proves the theorems on planes, and the smallest example for spaces, with 15 points.
- `check_spaces.py` builds the examples for PG(3,2) and PG(3,4) and checks them in whole numbers.
- `check_cube.py` shows that two designs on 31 points have different numbers of maps from the cube graph.

Both programs need NumPy and take a few seconds.
