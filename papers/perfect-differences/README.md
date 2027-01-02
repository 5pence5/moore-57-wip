# Nearly perfect difference sets

[Back to the collection](../../README.md)

[The paper](perfect-differences.pdf) ([source](perfect-differences.tex)) takes n + 1 elements of a finite abelian group. In a perfect difference set every nonzero element of the group is a difference of two of them in exactly one way. How close can a set come without being perfect? For even n, if all differences are distinct and e ≥ 1 elements are not differences, then n + 1 < (e + 2)². So a modular Golomb ruler with an odd number of marks, at least 9, never misses exactly one difference.

Known examples have e = n − 1, and the true size of the gap is open. The paper says nothing about whether the graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority. One paper from 2008 with a similar title could not be checked.

- [`lean/`](lean/) proves the main theorems. Proposition 4.1 is by hand.
