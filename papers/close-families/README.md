# When close graphs, designs and quadrangles are the same

[Back to the collection](../../README.md)

[The paper](close-families.pdf) ([source](close-families.tex)) shows that two generalised quadrangles of large order (q,q), or two strongly regular graphs or symmetric designs of large degree with few common neighbours, are isomorphic if they agree on enough incidences. It also gives two different quadrangles that are close together. It says nothing about whether a graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority.

- [`lean/`](lean/) proves Theorems 1.1 and 1.3.
- `check_pairs.py` builds the two close quadrangles for q = 8 and counts where they differ. Use `python3 check_pairs.py 16` for q = 16. Both need NumPy and take a few seconds.
- `check_steps.py` tests the lemmas on relabelled small examples, and builds the Latin square graphs of Proposition 1.4.
