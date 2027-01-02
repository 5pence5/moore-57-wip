# Central vertices in radial Moore graphs of radius two

[Back to the collection](../../README.md)

[The paper](central-vertices.pdf) ([source](central-vertices.tex)) takes a graph in which every vertex has k neighbours and which has k² + 1 vertices. A vertex is central if it reaches every other vertex in at most two steps. If all are central, the graph is a Moore graph. How many can be central if not all are? Ceresuela and López asked for better bounds in 2024. Theirs leaves at least 6 vertices that are not central. The paper proves that there are at least 2k for every k ≥ 7, and many more for most k. For k ≥ 9,000 a graph with at most 4k − 6 is a Moore graph, or a Moore graph after one edge swap.

For degree 57 there are at least 181, and at least 226 if they all have the same number of neighbours among themselves. If the Moore graph of degree 57 exists, changing two of its edges gives a graph with exactly 222. So a proof of "none or at least 223" would show that it does not exist. The paper does not prove this, and it does not decide whether the graph exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority. Our searches found no better bound at radius two, which does not show that the result is new. We could not read the paper "Ranking measures for radially Moore graphs" by Capdevila, Conde, Exoo, Gimbert and López.

- [`lean/`](lean/) proves the theorems. One constant, 4^(−1/3), is proved only on paper.
- [`check_central.py`](check_central.py) checks the numbers for degrees 3, 4 and 7, and the finite check behind the number 181. It needs only Python and takes a few seconds.
