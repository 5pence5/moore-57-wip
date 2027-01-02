# Distances, cuts and matchings

[Back to the collection](../../README.md)

[The paper](antipodal.pdf) ([source](antipodal.tex)) settles three published questions for one class of graphs: the distance-regular graphs of diameter three in which being equal or at distance three is an equivalence relation.

1. If such a graph has v vertices and is not bipartite, fewer than 3√v ln v + 1 vertices are enough to tell all vertices apart by their distances. Bailey noted in 2018 that no general bound was known.
2. Suppose that removing a set of vertices leaves a disconnected graph without isolated vertices. Then the set has at least as many vertices as an edge has neighbours. This answers Problem 41 of van Dam, Koolen and Tanaka for the class.
3. Any fewer than k/2 disjoint edges lie in a perfect matching if the number of vertices is even. Cioabă, Koolen and Li conjectured this in 2017 for all distance-regular graphs of diameter at least three.

It also gives the exact rule for the second question in strongly regular graphs with λ < k/2. That part uses a theorem of Zhang and Li from 2026. The paper says nothing about whether a graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. Our searches found no earlier proof of these results, and we make no claim of priority.

- [lean](lean/) has a full Lean proof of the three results. The rule for strongly regular graphs is proved there with the theorem of Zhang and Li as a hypothesis.

The programs behind the count of 153 graphs out of 161 in Section 7 are not included.
