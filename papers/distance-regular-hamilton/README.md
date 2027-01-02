# Large distance-regular graphs have Hamilton cycles

[Back to the collection](../../README.md)

**Most of this proof is by other people.** The main argument is [Matija Bucić's Lean proof](https://laxarchive.org/lax-983985/index.html) for vertex-transitive graphs, and the same method was found on paper by [Ma and Zhao](https://hexagonmath.org/2612.05935v2), both in December 2026. Small degrees are covered by a theorem of Bang, Dubickas, Koolen and Moulton ([2015](https://arxiv.org/abs/0909.5253)). What is added here is a replacement for the two places where symmetry was used.

[The paper](distance-regular-hamilton.pdf) ([source](distance-regular-hamilton.tex)) has two theorems, both [checked in Lean](lean/).

1. There is one degree d₀ such that every connected graph of degree at least d₀ has a cycle through all vertices, if its edges are a union of relations of a homogeneous coherent configuration. This includes vertex-transitive graphs, distance-regular graphs and association schemes. Nothing is assumed.
2. All but finitely many distance-regular graphs have a cycle through all vertices. [Pyber](https://arxiv.org/abs/1409.3041) conjectured this in 2014. The Lean proof takes the 2015 theorem as a hypothesis: for each degree at least three there are only finitely many distance-regular graphs.

The proof gives no value of d₀ and no list of exceptions. None of this says anything about whether a graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. Keyword searches found no earlier statement of the second theorem. We make no claim of priority.

**Licence.** The folder [lean](lean/) is under the [Apache License 2.0](lean/LICENSE), because most of it is Bucić's work. It is not part of the public domain dedication of this repository.
