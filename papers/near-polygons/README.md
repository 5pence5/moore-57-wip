# Graphs close to the bipartite Moore bound

[Back to the collection](../../README.md)

Write B(d,k) = 2(1 + (d−1) + … + (d−1)^(k−1)). A graph with all degrees at least d and girth at least 2k has at least B(d,k) vertices. A bipartite graph with all degrees at most d and diameter k has at most B(d,k).

[The paper](near-polygons.pdf) ([source](near-polygons.tex)) shows that for k = 5 and every k ≥ 7 the distance from this bound grows without limit with d, in both problems. For k = 4 and k = 6 it is zero or grows without limit. This is [checked in Lean](lean/) with nothing assumed.

For k ≥ 7 the distance also exceeds a fixed power of d. That part is by hand, uses Roth's theorem, and has been read only by its author.

**The method builds on other people's work.** The corresponding problem for odd girth was settled in November and December 2026 by [Garbe](https://arxiv.org/abs/2611.26037), [Henriksson](https://hexagonmath.org/2612.07673), [Ganz](https://hexagonmath.org/2612.12044), and OpenAI Codex with C. Davis.

None of this says anything about whether a graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. Keyword searches found no earlier statement of the theorems. We make no claim of priority.
