# Graphs of girth five that split into few blocks

[Back to the collection](../../README.md)

[The paper](block-patterns.pdf) ([source](block-patterns.tex)) is about large graphs with no triangles and no 4-cycles. Erdős conjectured that such a graph on n vertices has at most about (n/2)^(3/2) edges. This was disproved in late 2026. The paper proves the bound for two kinds of graph.

1. Graphs whose vertices split into at most C√n blocks, with no edges inside a block and no three blocks joined in a triangle. Here C is any fixed number and n is large. There is also a version for patterns with some triangles.
2. Graphs on a finite abelian group in which x and y are joined when x + y lies in a fixed set. Here the bound is best possible.

It says nothing about whether a graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. Our searches found no earlier proof of these results, and we make no claim of priority.

- [lean](lean/) has a full Lean proof of both theorems.
- `abelian_sets.cpp` finds the largest set for the second result in a given group. `abelian_sets_output.txt` has its output for 15 groups of order 16 to 146. Build it with `g++ -O2 -std=c++17 abelian_sets.cpp`, and run it with 1, a time limit in seconds, and the orders of the cyclic factors. For example, `./a.out 1 60 4 4 4` takes the group Z₄³.
