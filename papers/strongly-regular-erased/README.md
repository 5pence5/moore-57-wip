# Erased vertices of strongly regular graphs

[Back to the collection](../../README.md)

[The paper](strongly-regular-erased.pdf) ([source](strongly-regular-erased.tex)) gives one inequality that says how many erased vertices of a strongly regular graph can always be restored in only one way. For a Moore graph of degree 57 it gives 111, the number of [paper 27](../erased-vertices/). It also shows that much larger sets can be restored if no vertex has many neighbours among the erased ones. It says nothing about whether the graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority.

- [`lean/`](lean/) proves the three theorems and the statement on branches.
- `check_restore.py` carries out the construction for symplectic graphs in four cases and checks the numbers in the text. It uses only the standard library and takes less than a minute.
