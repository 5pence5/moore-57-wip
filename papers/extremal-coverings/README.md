# Coverings with the smallest new eigenvalues

[Back to the collection](../../README.md)

[The paper](extremal-coverings.pdf) ([source](extremal-coverings.tex)) asks how small the new eigenvalues of a covering of a graph can be when the graph has no short cycles, and which coverings reach the limit. It says nothing about whether the graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority. Related papers on generalised Moore geometries were seen only as abstracts.

- [`lean/`](lean/) proves the theorems on regular graphs. Theorem 1.5 on signed graphs, most of the results on root systems and the results on two different degrees are by hand, some with a computer search. Section 7 of the paper has the full list.
- `check_coverings.py` checks the six coverings of cubic graphs, the two signed graphs missing from a 2020 theorem, and small examples of level three. It uses only the standard library and takes under a second.
- [`search/`](search/) has the searches.
