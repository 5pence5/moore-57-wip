# Latin squares in which almost all rows commute

[Back to the collection](../../README.md)

[The paper](commuting-rows.pdf) ([source](commuting-rows.tex)) reads the rows of a Latin square as permutations. They all commute exactly when the square is the table of an abelian group, up to renaming. It finds, for every order, the least number of pairs of rows that do not commute when not all of them do. It also shows that if more than 7/8 of all ordered pairs of rows commute, then more than 3/4 of the rows lie in one abelian group, and that 7/8 cannot be lowered. It says nothing about whether the graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority.

- [`lean/`](lean/) proves the main theorem, with the examples that reach the number, the theorem on squares in which most rows commute, and the criterion for sets of permutations.
- [`complete_lists.cpp`](complete_lists.cpp) goes through all Latin squares of a small order. Compile it with `g++ -O3 -march=native` and give it the order. It prints how many squares have each number of failing pairs. The least nonzero numbers at orders 5, 6 and 7 are 6, 3 and 12, in agreement with the theorem. It is not part of `check.py`.
