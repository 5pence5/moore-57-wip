# Nearly balanced two-colourings of sets that meet in few points

[Back to the collection](../../README.md)

[The paper](balanced-colourings.pdf) ([source](balanced-colourings.tex)) colours points red and blue so that many sets are nearly balanced at once. It applies when any two of the sets share few points. In every projective plane of order 101, some colouring has difference at most 28 on each line. Independent random colours with a union bound give 38. For very large planes, published results without explicit constants are stronger.

As an example, a Moore graph of degree 57, if one exists, has equal halves with difference at most 19 at each vertex, and the largest difference is never below 7. This says nothing about whether the graph exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority.

- [`lean/`](lean/) proves all the numbered theorems.
- `check_balance.py` recomputes the table and the comparison numbers. It needs NumPy and takes a few seconds.
