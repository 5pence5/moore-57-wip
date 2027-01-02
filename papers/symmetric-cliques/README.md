# Hamilton cycles in symmetric graphs with cliques

[Back to the collection](../../README.md)

[The paper](symmetric-cliques.pdf) ([source](symmetric-cliques.tex)) is about connected graphs that look the same from every vertex and whose vertices split into cliques, in a way that the symmetries respect. A clique is a set of vertices that are all joined to each other. Such a graph has a cycle through all vertices in each of these cases.

1. The cliques have at least 12 vertices. The parts need not be complete: in a part of h vertices, (h + 27)/2 neighbours for each vertex are enough.
2. The cliques have at least four vertices and are joined in rows with at least 24 vertices each. For triangles, rows of at least 12 triangles are enough.

The paper also covers Cayley graphs on a union of r ≥ 2 subgroups, each of order at least 2r and none inside another. For two subgroups the degree can be as small as 5.

**What was known.** Two results of December 2026, by [Bucić](https://laxarchive.org/lax-983985/index.html) and by [Ma and Zhao](https://hexagonmath.org/pdf/2612.05935v2), show that one fixed degree is enough for all connected graphs that look the same from every vertex. They give no value for it. Our results start at small degrees but need the cliques. If each vertex has only one edge out of its clique, the answer follows from work of Alspach and Connor. The last step for overlapping cliques is a theorem of Gu, Lai and Song. We did not find the two statements above in earlier work, but we make no claim of priority.

**How it was checked.** [`lean/`](lean/) proves these results with nothing assumed. Section 7 has better numbers, such as cliques of size 8 in place of 12. Those are on paper only, and only their author has read them. Cliques of size four to seven are open in general.

`stack_links.cpp` tries every way to prescribe disjoint links between the vertices of a short row of cliques. Section 7 uses it for rows of two cliques of size four or six. Each run takes at most a few seconds.

```sh
g++ -O2 -o stack_links stack_links.cpp
./stack_links 4 2 1 0 0 0
./stack_links 6 2 1 0 0 0
```

Look for `tested 764 fail 0 undecided 0` and `tested 140152 fail 0 undecided 0`.

None of this says anything about whether a graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally.
