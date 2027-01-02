# Restoring a Moore graph one vertex at a time

[Back to the collection](../../README.md)

[The paper](one-at-a-time.pdf) ([source](one-at-a-time.tex)) asks how many vertices of a Moore graph can be erased so that the graph on the others still determines the whole graph. An erased vertex may be singled out late, when others are already back. At degree 57 some 262 vertices always come back one at a time, and never more than 750 do. When several neighbours of one vertex may come back together, 657 erased vertices are possible. [Paper 35](../kept-branches/) had 513. It says nothing about whether the graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority. The rule for one vertex at a time is known in graph theory as zero forcing.

- [`lean/`](lean/) proves every result except the upper bound of 750, which is by hand.
- `check_example.py` checks the example with 25 erased vertices, an order in which 21 vertices of the graph of degree 7 come back, and the numbers in the text. It uses only the standard library and takes less than a second.
