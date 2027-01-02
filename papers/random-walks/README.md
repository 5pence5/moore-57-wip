# Random walks on graphs and coin tosses

[Back to the collection](../../README.md)

[The paper](random-walks.pdf) ([source](random-walks.tex)) starts a random walk at a vertex of a graph and looks at the distance from the start after n steps. For Johnson graphs, halved cubes, Grassmann graphs and bilinear forms graphs over fields with at least three elements, this distance behaves, for every n, like the number of heads in d independent tosses of biased coins, where d is the diameter. For the Hamming graph of words of length d ≥ 2 over N letters, the same is true exactly when N ≥ 4d − 1. The paper says nothing about the graph of degree 57.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority. For Johnson graphs with steps at random times, the result was known, and the paper gives the source. Our searches did not find the theorems of the paper, which does not show that they are new.

- [`lean/`](lean/) proves the main theorem. That the named families have the required parameters is quoted from the literature. The theorem on Hamming graphs is proved by hand.
