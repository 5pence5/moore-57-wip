# Almost projective planes

[Back to the collection](../../README.md)

[The paper](almost-planes.pdf) ([source](almost-planes.tex)) takes n² + n + 1 points and as many lines, with n + 1 points on every line and n + 1 lines on every point. In a projective plane any two points are on exactly one common line, and any two lines share exactly one point. How close can such a structure come without being a plane? At least n + 2 points and at least n + 2 lines must break the rule, and at least 2n of one of the two kinds. If no two lines have the same points and no two points are on the same lines, at least 2n of both kinds break it. Exchanging two incidences of a plane gives exactly 2n of each.

The paper also shows when a faulty structure can be repaired by changes inside a small set, for planes, symmetric designs and strongly regular graphs. For planes it is enough that at most n + 1 lines cause all the faults between lines, by a lemma of James Davies. It says nothing about whether the graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority.

Version 2 (2 January 2027) adds the bound for both kinds (Theorem 1.3), the repair of up to n + 1 lines (Theorem 1.5) and a bound for symmetric designs (Theorem 1.8). Theorems 1.3, 1.4, 1.5 and 4.1 of version 1 are now 1.4, 1.6, 1.7 and 5.1.

- [`lean/`](lean/) proves all the theorems.
- [`search_small.py`](search_small.py) looks for structures with few wrong lines at orders 2 and 3. Run `python3 search_small.py`. It needs only Python and takes a few seconds. With `--full` it also covers order 4.
