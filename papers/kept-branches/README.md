# How many branches determine a Moore graph

[Back to the collection](../../README.md)

[The paper](kept-branches.pdf) ([source](kept-branches.tex)) shows that any 48 of the 57 branches around a vertex of a Moore graph of degree 57 would determine the rest of the graph. So 513 erased vertices could be restored in at most one way. In general, m branches can be erased from a graph of degree k if k − m ≥ (m − 1)². In the graph of degree 7, four branches are enough and three are not. The case of 48 branches at degree 57 lies below this bound and has its own proof, with 156 certificates in exact integers. Whether 47 branches are enough at degree 57 is open. The paper says nothing about whether the graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority.

- [`lean/`](lean/) proves both theorems, their consequences for symmetries, and the test with integer vectors.
- `check_branches.py` checks the statements about the graph of degree 7 exactly, and some arithmetic for 48 branches at degree 57.
- `check_forty_eight.py` checks the certificates for 48 branches, which are in `certificates.json`, in exact fractions.
- `test_facts.py` tests the counting facts behind them on the false sets in the graph of degree 7.

The programs use only the standard library and take about five seconds together.
