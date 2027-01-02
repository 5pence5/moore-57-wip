# Hamilton cycles in vertex-transitive graphs

[Back to the collection](../../README.md)

[The paper](all-vertex-transitive.pdf) ([source](all-vertex-transitive.tex)) has one theorem in two strengths. A graph is vertex-transitive if it looks the same from every vertex. There is a constant C such that every connected vertex-transitive graph on n ≥ 3 vertices has a cycle through all vertices, if its degree is

1. at least C(log n)¹³/log log n, proved by hand;
2. at least C(log n)³³, [proved in Lean](lean/) with nothing assumed.

Lovász asked in 1969 whether every connected vertex-transitive graph has a path through all vertices. The constant C in the Lean proof is enormous, so the theorem says nothing about graphs of moderate size.

**This is a second proof, and the theorem is not new.** Two results of December 2026 are stronger. [Bucić's Lean proof](https://laxarchive.org/lax-983985/index.html) and [Ma and Zhao, Theorem 1.1](https://hexagonmath.org/pdf/2612.05935v2) each show that one fixed degree is enough, whatever the number of vertices. We learned of both after writing our proofs, and have read their statements only. Our method is different, and the Lean proof gives an explicit, though enormous, constant.

**Other earlier work.** For Cayley graphs the first statement is a theorem in a [research draft of September 2026](https://github.com/PalomarArchive/ShengtongZhang-alt--lovasz-opus--32b678aa320e) by Bradač, Bucić, Christoph, Hunter, Janzer and Müyesser, which also has a Lean proof. Most of our proof by hand is theirs, and it quotes several of their lemmas. What we add is a step from Cayley graphs to all vertex-transitive graphs. Our Lean files do not use theirs.

None of this says anything about whether a graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority for the result or the method.
