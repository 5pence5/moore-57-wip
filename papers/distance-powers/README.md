# Powers of the distance in graphs with classical parameters

[Back to the collection](../../README.md)

[The paper](distance-powers.pdf) ([source](distance-powers.tex)) takes a graph and a number x, and forms the matrix with entry x^d(u,v) at two vertices u and v, where d is the distance. For which x is this matrix positive semidefinite? Voit asked this for distance-regular graphs in 2022 and answered it for Hamming graphs. The paper answers it for the distance-regular graphs with classical parameters b ≥ 1 and α ≥ 0, such as Johnson, Grassmann, dual polar and bilinear forms graphs. It also shows that the distance to a random vertex behaves like the number of heads in independent tosses of biased coins. It says nothing about the graph of degree 57.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority. Parts were known: the paper says which, and names a paper from June 2026 from which the real zeros follow when b > 1. Our searches did not find the full answer, which does not show that it is new.

- [`lean/`](lean/) proves all the theorems. That the named families have classical parameters is quoted from the literature. The examples and the last remarks in the paper are by hand or by computer.
