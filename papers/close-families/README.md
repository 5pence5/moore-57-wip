# When close graphs, designs and quadrangles are the same

[Back to the collection](../../README.md)

[The paper](close-families.pdf) ([source](close-families.tex)) shows that two generalised quadrangles or hexagons of order (q,q), or two strongly regular graphs or symmetric designs of large degree with few common neighbours, are isomorphic if they agree on enough incidences. It also gives two different quadrangles that are close together, and shows that for the quadrangle W(q), with q a large power of two, no different quadrangle is much closer. It says nothing about whether a graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority.

- [`lean/`](lean/) proves Theorems 1.1 and 1.5, and Theorem 1.2(2) for even q. Theorem 1.2(1), Theorem 1.2(2) for odd q, and Theorems 1.3 and 1.4 are proved by hand only.
- `check_pairs.py` builds the two close quadrangles for q = 8 and counts where they differ. Use `python3 check_pairs.py 16` for q = 16. Both need NumPy and take a few seconds.
- `check_steps.py` tests the lemmas on relabelled small examples, and builds the Latin square graphs of Proposition 1.6.
- `check_sharp.py` tests the counts of Section 6 on relabelled quadrangles and on the close pair.
- `check_regular.py` tests the Lean definition of regular pairs on W(2), W(3) and W(4). It holds for 2 and 4, as it should.
- `check_hexagon.py` tests the counting table of Section 7 on hexagons of orders 2 and 3.
