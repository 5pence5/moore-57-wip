# How much of a structure determines the rest

[Back to the collection](../../README.md)

[The paper](forced-structure.pdf) ([source](forced-structure.tex)) erases blocks of a regular structure, with a limit on how many are erased at each point and none on the total, and asks when there is only one way back. It treats designs, projective planes, strongly regular graphs, generalised quadrangles and hexagons, and compares the result with [paper 35](../kept-branches/) and [paper 40](../strongly-regular-erased/). It says nothing about whether the graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority. For M = 1 the main bound is a theorem of Deza, and the general bound follows from work of Füredi.

- [`lean/`](lean/) proves the main bounds. The statements that they are sharp, and Theorem 1.6 on projective planes, are by hand.
- `check_exchange.py` checks the examples in which the bound is reached, in small cases.
- `check_hyperovals.py` finds two pairs of quadrangles, of orders (3, 5) and (7, 9), with half of the lines changed at each point.

Both programs use only the standard library and take a few seconds.
