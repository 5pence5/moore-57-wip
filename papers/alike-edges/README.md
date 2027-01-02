# Hamilton cycles in graphs whose edges are alike

[Back to the collection](../../README.md)

[The paper](alike-edges.pdf) ([source](alike-edges.tex)) has three groups of results.

1. For each D, all but finitely many distance-regular graphs of diameter at most D have a Hamilton cycle. Pyber conjectured this in 2014 for all diameters together. More than 10⁷⁹ vertices are enough for diameter three. All but finitely many members of every known infinite family of distance-regular graphs have one too.
2. Edge-transitive graphs have a Hamilton cycle if the degree is larger than a stated power of the diameter and of the logarithm of the number of vertices.
3. If a generating set of a finite group contains a large enough conjugacy class of a normal non-abelian simple subgroup, the Cayley graph has a Hamilton cycle, whatever the other generators are. The theorem behind it also holds for vertex-transitive graphs in which one class of edges forms good expanders, bipartite or not (Theorems 7.1 and 8.1).

**Earlier work, added later.** A [research draft of September 2026](https://github.com/PalomarArchive/ShengtongZhang-alt--lovasz-opus--32b678aa320e) by Bradač, Bucić, Christoph, Hunter, Janzer and Müyesser proves that every large connected Cayley graph of degree at least C(log n)¹³/log log n has a Hamilton cycle, and its proof has been checked in Lean. It covers Theorems 1.4 and 6.2 of this paper, so those two are not new. Christoph, Hunter and Sudakov ([arXiv 2609.30165](https://arxiv.org/abs/2609.30165)) announce related results for vertex-transitive graphs. Two results of December 2026 go much further: [Bucić's Lean proof](https://laxarchive.org/lax-983985/index.html) and [Ma and Zhao, Theorem 1.1](https://hexagonmath.org/pdf/2612.05935v2) show that every connected vertex-transitive graph of large enough degree has a Hamilton cycle. So none of our results on vertex-transitive graphs are new, apart from stated numbers. The results on distance-regular graphs are not affected, since those need not be vertex-transitive.

**Later work.** [Paper 57](../distance-regular-hamilton/README.md) proves Pyber's conjecture for all diameters together, by changing Bucić's proof, and using a theorem of 2015 for small degrees. It contains the statements here that all but finitely many distance-regular graphs of some kind have a Hamilton cycle. It gives no numbers, so those for diameters three and four are only in this paper.

None of them says anything about whether a graph of degree 57 exists.

Groups 1 and 2 use a theorem of Müyesser ([arXiv 2609.35766](https://arxiv.org/abs/2609.35766)). Section 9 proves it again with every constant written out, and for bipartite graphs too. The method is Müyesser's. Group 3 and the theorems behind it use special cases of a theorem of Bradač and Janzer ([arXiv 2605.15043](https://arxiv.org/abs/2605.15043)). Section 10 proves these cases in another way, so nothing rests on that preprint. Theorem 1.4 also uses a theorem of Liebeck and Shalev (2001) on finite simple groups.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. Our searches found no earlier proof of the other results, and we make no claim of priority.

- `check_explicit.py` checks the numerical conditions of section 9, the two small gadgets used there, and the sizes for each diameter. It takes less than a second and needs only Python.
- [lean](lean/) has Lean proofs of the main theorems, with larger exponents than on paper. The only hypothesis left is the theorem of Liebeck and Shalev, for Theorem 1.4. The numbers such as 10⁷⁹ are proved by hand.
