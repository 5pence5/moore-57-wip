# The degree-57 Moore graph problem

Can a simple undirected graph have **3,250 vertices**, exactly **57 neighbours** at every vertex, and a path of at most two steps between any two vertices?

**The question remains open.** This collection contains working papers, partial constructions and tests of proposed arguments. No paper here claims a solution.

**Jack Eames**

AI generated all the research, proofs, code and writing in this collection. The drafts have not been externally peer reviewed. This edition is dated 2 January 2027.

## Where to start

[The reader's guide](GUIDE.md) picks five papers to read first. It then says in a line or two what each of the others shows and how it was checked.

[The problem in ten vertices](notes/first-steps.md) explains the counting argument using the Petersen graph. It then shows why the same question at degree 57 leads to a matrix with just three eigenvalues.

For a concrete result, start with [paper 2](papers/potential-subgraphs/potential-subgraphs.pdf). A 22-branch example passes a numerical test on its eigenvalues. Yet there are just **224** ways to attach an outside leaf to all 22 branches. A full graph would need **at least 1,960**. One badly placed pair of leaves is already enough to rule it out.

## Working papers

| Paper | Main question | Files |
|---|---|---|
| 1. Petersen subgraphs and parity | Could every six-cycle lie in a Petersen subgraph? | [PDF](papers/petersen-parity/petersen-parity.pdf) · [Source and checks](papers/petersen-parity/) · [Lean proof](papers/petersen-parity/lean/) |
| 2. Potential subgraphs | Which local constructions can we rule out as pieces of a full graph? | [PDF](papers/potential-subgraphs/potential-subgraphs.pdf) · [Source and checks](papers/potential-subgraphs/) · [Lean proof](papers/potential-subgraphs/lean/) |
| 3. The critical group | What would the Laplacian rank modulo five determine? Includes an exact sequence for strongly regular graphs. | [PDF](papers/critical-group/critical-group.pdf) · [Source and checks](papers/critical-group/) · [Lean proof](papers/critical-group/lean/) |
| 4. Rank bounds | How small could the ranks in characteristics three and five be? | [PDF](papers/rank-bounds/rank-bounds.pdf) · [Source and checks](papers/rank-bounds/) · [Lean proof](papers/rank-bounds/lean/) |
| 5. A planar formula for the swap | How can counts of planar patterns give the counts of all patterns? | [PDF](papers/planar-swap/planar-swap.pdf) · [Source and checks](papers/planar-swap/) · [Lean proof](papers/planar-swap/lean/) |
| 6. Nearby Moore graphs | Could two nonisomorphic degree-57 graphs share almost all of their edges? | [PDF](papers/rigidity/rigidity.pdf) · [Source and checks](papers/rigidity/) · [Lean proof](papers/rigidity/lean/) |
| 7. Why it is hard to rule out | Which kinds of argument cannot settle degree 57 on their own? | [PDF](papers/ruling-out/ruling-out.pdf) · [Source and checks](papers/ruling-out/) · [Lean proof of part](papers/ruling-out/lean/) |
| 9. Cycles and deleted vertices | If the graph exists, which cycle lengths must it contain, and how many vertices or edges can be deleted with a Hamilton cycle always left? | [PDF](papers/cycle-lengths/cycle-lengths.pdf) · [Source and checks](papers/cycle-lengths/) · [Lean proofs](papers/cycle-lengths/lean/) |
| 12. Three branches | At which degrees can three branches be built with every edge that touches them? | [PDF](papers/three-branches/three-branches.pdf) · [Source and checks](papers/three-branches/) · [Lean proof](papers/three-branches/lean/) |
| 18. Finding a vertex from its distances | How many distances do you need to find a vertex, if it stays put or if it moves each round? At degree 57 the answers would be exactly 111 and 56. Includes the former paper 22. | [PDF](papers/telling-apart/telling-apart.pdf) · [Source and checks](papers/telling-apart/) · [Lean proof](papers/telling-apart/lean/) |
| 19. Small graphs that must occur | Which small graphs does every degree-57 graph contain? Includes every sparse enough graph on up to 31 vertices. A similar result holds at large degree for all graphs without 4-cycles that have nearly the largest number of edges. The list for 14 vertices rests partly on computer programs. | [PDF](papers/small-graphs/small-graphs.pdf) · [Source and checks](papers/small-graphs/) · [Lean proof up to the 14-vertex list](papers/small-graphs/lean/) |
| 21. Many branches | How many branches can be built at once when the degree is large? At every large degree k, at least the 40th root of k. At some degrees, a quarter of the 5th root of k − 1. | [PDF](papers/many-branches/many-branches.pdf) · [Source and checks](papers/many-branches/) · [Lean proofs of weaker bounds](papers/many-branches/lean/) |
| 22. Finding a moving robber | Now part of paper 18. | [Paper 18](papers/telling-apart/telling-apart.pdf) · [Earlier version](papers/moving-robber/moving-robber.pdf) |
| 23. Small dense pieces | Must a degree-57 graph contain a small piece in which every vertex has three neighbours? Yes, one on at most 15 vertices, and one of five explicit graphs must occur. Every edge lies in a Petersen graph or in one particular graph on 15 vertices. Such a piece also occurs in every regular graph without 3- or 4-cycles that is close to the smallest possible size. With 30 vertices it is enough to be within any fixed factor of that size, if the degree is large. | [PDF](papers/dense-pieces/dense-pieces.pdf) · [Source and checks](papers/dense-pieces/) · [Lean proof](papers/dense-pieces/lean/) |
| 27. Erased vertices | If some vertices of the graph are erased, can they be restored in only one way? Any 111 can. Some sets of 112 cannot, and the paper says which. | [PDF](papers/erased-vertices/erased-vertices.pdf) · [Source and checks](papers/erased-vertices/) · [Lean proof](papers/erased-vertices/lean/) |
| 35. How many branches are enough | If whole branches around a vertex are erased, do the others determine the graph? At degree 57 any 49 branches do, so 456 erased vertices can be restored in at most one way. At degree 7 four branches are enough and three are not. | [PDF](papers/kept-branches/kept-branches.pdf) · [Source and checks](papers/kept-branches/) · [Lean proof](papers/kept-branches/lean/) |

AI generated all of papers 9, 12, 18, 19, 21, 22, 23, 27 and 35, and Jack Eames claims no credit for the mathematics.

## Related combinatorics

Work in this section is not about the degree-57 graph. AI generated all of papers 8, 10, 11, 13, 14, 15, 16, 17, 20, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43 and 44, and Jack Eames claims no credit for the mathematics.

| Paper | Main question | Files |
|---|---|---|
| 8. Parities of orthogonal Latin squares | Does every combination of signs that the known rules allow occur? Yes, at every order from an explicit bound on. | [PDF](papers/latin-square-parity/latin-square-parity.pdf) · [Source and checks](papers/latin-square-parity/) · [Lean proof](papers/latin-square-parity/lean/) |
| 10. Distances between projective planes | How few incidences can change to turn one projective plane into a different one? | [PDF](papers/projective-planes/projective-planes.pdf) · [Source and checks](papers/projective-planes/) · [Lean proof](papers/projective-planes/lean/) |
| 11. Planar graphs and projective planes | Which projective planes can be recognised by counting maps from planar graphs? | [PDF](papers/planar-planes/planar-planes.pdf) · [Source and checks](papers/planar-planes/) · [Lean proof](papers/planar-planes/lean/) |
| 13. Close strongly regular graphs | How few edges can change to turn one strongly regular graph into another with the same parameters? | [PDF](papers/close-graphs/close-graphs.pdf) · [Source and checks](papers/close-graphs/) · [Lean proof](papers/close-graphs/lean/) |
| 14. Five-cycles in the Hoffman–Singleton graph | Can some of its 5-cycles use every two-edge path exactly once? We have not settled whether the answer is already known. | [PDF](papers/pentagon-systems/pentagon-systems.pdf) · [Source and checks](papers/pentagon-systems/) · [Lean proof](papers/pentagon-systems/lean/) |
| 15. Independent sets just below the Hoffman bound | When must the largest independent set in a strongly regular graph be smaller than the standard limits allow, and how much can two of the largest size share? | [PDF](papers/independent-sets/independent-sets.pdf) · [Source and checks](papers/independent-sets/) · [Lean proof](papers/independent-sets/lean/) |
| 16. Graphs that take turns | What if several graphs take turns, each joining the pairs with no common neighbour in the one before? | [PDF](papers/alternating-graphs/alternating-graphs.pdf) · [Source and checks](papers/alternating-graphs/) · [Lean proof](papers/alternating-graphs/lean/) |
| 17. Automorphisms of order two | When must a symmetry of order two of a strongly regular graph fix a vertex? And which groups can give such a graph? | [PDF](papers/order-two/order-two.pdf) · [Source and checks](papers/order-two/) · [Lean proof](papers/order-two/lean/) |
| 20. Hamilton cycles | When do few common neighbours force a cycle through all vertices? An explicit condition for every graph, and a count of how many survive deleted edges. Among connected strongly regular graphs only the Petersen graph has no such cycle, as Brouwer and Haemers conjectured in 2008. | [PDF](papers/hamilton-cycles/hamilton-cycles.pdf) · [Source and checks](papers/hamilton-cycles/) · [Lean proof](papers/hamilton-cycles/lean/) |
| 24. Close graphs, designs and quadrangles | When must two graphs or designs that agree almost everywhere be the same? For quadrangles of order (q,q) with q ≥ 300, when they differ in fewer than q³/100 incidences. For W(q) the right constant is 2 when q is a large power of two. | [PDF](papers/close-families/close-families.pdf) · [Source and checks](papers/close-families/) · [Lean proof](papers/close-families/lean/) |
| 25. Small identifying sets in quadrangles | How few points and lines let you recognise every vertex of a generalised quadrangle? Three published upper bounds are improved. | [PDF](papers/identifying-quadrangles/identifying-quadrangles.pdf) · [Source and checks](papers/identifying-quadrangles/) · [Lean proof of the main steps](papers/identifying-quadrangles/lean/) |
| 26. Recovering sets | When can you recover a list of sets from how often each pair of points occurs together? Gives an exact limit, and uses it to restore erased blocks of designs and erased vertices of strongly regular graphs. | [PDF](papers/recovering-sets/recovering-sets.pdf) · [Source and checks](papers/recovering-sets/) · [Lean proof](papers/recovering-sets/lean/) |
| 28. A moving target in a Latin square | A target moves among the cells of an n × n Latin square. How many distances must you learn each round to find it? About n for almost every square, but only about 2n/3 for some, such as the tables of cyclic groups. For group tables there is a rule. | [PDF](papers/latin-target/latin-target.pdf) · [Source and notes](papers/latin-target/) · [Lean proof, including cyclic groups](papers/telling-apart/lean/) |
| 29. A graph on 400 vertices | Could a strongly regular graph with 400 vertices, 21 neighbours each, have a symmetry of order two? No, if the graph exists at all. The same holds for many other sizes, by a condition that can be checked by hand. We have not settled whether this is already known. | [PDF](papers/graph-400/graph-400.pdf) · [Source and checks](papers/graph-400/) · [Lean proof](papers/graph-400/lean/) |
| 30. Graphs whose edges are alike | Does every large distance-regular graph have a cycle through all vertices? Yes for each fixed diameter, and above 10⁷⁹ vertices when the diameter is three. Also for many graphs with enough symmetry, assuming one recent theorem. | [PDF](papers/alike-edges/alike-edges.pdf) · [Source and checks](papers/alike-edges/) · [Lean proof of the main steps](papers/alike-edges/lean/) |
| 31. Large graphs of small diameter | How many vertices can a graph have if each has at most Δ neighbours and any two are at most two steps apart? For every large Δ, at least Δ² − Δ^1.513. Also covers every other fixed number of steps. | [PDF](papers/large-graphs/large-graphs.pdf) · [Source and checks](papers/large-graphs/) · [Lean proof of most of it](papers/large-graphs/lean/) |
| 32. Symmetries of order two beyond strongly regular graphs | When must a symmetry of order two of a distance-regular graph fix a vertex? It must for generalised hexagons and for graphs of flags of projective planes of odd order, so the latter are never Cayley graphs. This closes the last open case in a classification published in 2017. | [PDF](papers/distance-regular/distance-regular.pdf) · [Source and checks](papers/distance-regular/) · [Lean proof](papers/distance-regular/lean/) |
| 33. Girth five and block patterns | Erdős conjectured that a large graph without 3- or 4-cycles has at most about (n/2)^(3/2) edges, and this was disproved in 2026. Which graphs still obey the bound? Those that split into about √n blocks with no triangle of blocks, and those given by sums in an abelian group. | [PDF](papers/block-patterns/block-patterns.pdf) · [Source and checks](papers/block-patterns/) · [Lean proof](papers/block-patterns/lean/) |
| 34. Nearly balanced two-colourings | If sets of points meet each other in few points, how evenly can two colours split all of them at once? Includes explicit numbers for projective planes, and for the degree-57 graph as an example. | [PDF](papers/balanced-colourings/balanced-colourings.pdf) · [Source and checks](papers/balanced-colourings/) · [Lean proof](papers/balanced-colourings/lean/) |
| 36. Telling vertices apart by distance | How many distances do you need to tell all vertices of a distance-regular graph apart? Babai's bound from 1981 grows like the square root of the number of vertices. From diameter four on the cube root is enough, and the power keeps falling as the diameter grows. | [PDF](papers/metric-dimension/metric-dimension.pdf) · [Source and checks](papers/metric-dimension/) · [Lean proof](papers/metric-dimension/lean/) |
| 37. Distances, cuts and matchings | Three published questions on distance-regular graphs, about telling vertices apart, cutting the graph and extending matchings. Settled for those of diameter three in which being equal or at distance three is an equivalence relation. | [PDF](papers/antipodal/antipodal.pdf) · [Source](papers/antipodal/) · [Lean proof](papers/antipodal/lean/) |
| 38. Fewer cops on graphs of diameter two | In the game of cops and robbers, how many cops can always catch the robber on a graph with n vertices where any two are at most two steps apart? About 1.213√n are enough, where the bound from 2013 was 1.414√n. About √n, the conjectured number, are enough if any two vertices share few neighbours, for strongly regular graphs, and for graphs with equal degrees in which any two vertices share at most √n/(ln n)² neighbours. There are similar results for bipartite graphs of diameter three. | [PDF](papers/fewer-cops/fewer-cops.pdf) · [Source](papers/fewer-cops/) · [Lean proof](papers/fewer-cops/lean/) |
| 39. Vertex-transitive graphs in Conway's family | Conway asked for a graph on 99 vertices where adjacent vertices have one common neighbour and all others have two. Such graphs can only have 9, 99, 243, 6,273 or 494,019 vertices. Which of them can look the same from every vertex? Only those with 9 or 243. For a family without triangles, infinitely many possible sizes have no graph that looks the same from every vertex. A graph on 6,273 vertices has at most 995,328 symmetries. | [PDF](papers/vertex-transitive/vertex-transitive.pdf) · [Source and checks](papers/vertex-transitive/) · [Lean proof of the main steps](papers/vertex-transitive/lean/) |
| 40. Erased vertices of strongly regular graphs | How many erased vertices can always be restored in only one way, and which larger sets can? One inequality answers the first question for all strongly regular graphs and gives 111 at degree 57. Sets of any size can be restored if no vertex has many neighbours in them. | [PDF](papers/strongly-regular-erased/strongly-regular-erased.pdf) · [Source and checks](papers/strongly-regular-erased/) · [Lean proof](papers/strongly-regular-erased/lean/) |
| 41. Permutation codes of distance n − 1 | How many permutations of n symbols can be chosen so that any two agree in at most one position? At least n^(1.1−ε) for large n, where the bound from 2020 was n^1.0797. The proof uses a published theorem on primes in short intervals and the linear sieve. | [PDF](papers/permutation-codes/permutation-codes.pdf) · [Source](papers/permutation-codes/) · [Lean proof from one stated number-theory input](papers/permutation-codes/lean/) |
| 42. The Petersen graph is not countable | Must a graph without 4-cycles contain about as many copies of a fixed graph as its edge densities predict? Conlon, Fox, Sudakov and Zhao asked in 2021 about the Petersen graph and the dodecahedron. It fails for the Petersen graph and for three more graphs that come from theorems of plane geometry. The dodecahedron is still open. | [PDF](papers/counting-petersen/counting-petersen.pdf) · [Source](papers/counting-petersen/) · [Lean proof](papers/counting-petersen/lean/) |
| 43. Cops on graphs of small diameter | How many cops can always catch the robber on a graph with n vertices when the distances are bounded by a fixed number? A constant times √n · ln n · ln ln n are enough, where a November 2026 preprint by Erde had √n · (ln n)². | [PDF](papers/small-diameter/small-diameter.pdf) · [Source](papers/small-diameter/) · [Lean proof](papers/small-diameter/lean/) |
| 44. How much of a structure determines the rest | Erase some lines of a projective plane, blocks of a design or lines of a generalised quadrangle, with a limit at each point but none on the total. When is there only one way back? One bound answers this for several families, with the examples that reach it. For planes, whether it can be reached leads to a question of Bruck from 1973. | [PDF](papers/forced-structure/forced-structure.pdf) · [Source and checks](papers/forced-structure/) · [Lean proof of the main bounds](papers/forced-structure/lean/) |

## A question to work on

Fix a root and follow all the matchings touching seven of its branches. **Can these matchings cover every required pair exactly once with at most 266 pentagons among the selected leaves?**

- [Four exact examples](examples/windows/README.md) show how to count the pairs and pentagons. The seven-branch example has 504 pentagons.
- [The 21-class example](examples/parallel-classes/README.md) shows why two simpler tests both pass on a pattern with zero pentagons. Its completion remains open.
- [When a partial graph determines the rest](notes/completion.md) gives a proof for the case of 53 or more selected branches.

## Check the results

With Python 3.10 or later, run this from the repository root to check the four examples using only the standard library.

```sh
python3 check.py windows -v
```

[Reproduction instructions](CHECKS.md) cover all forty-seven scripts, the NumPy or SymPy dependency for seventeen of them, and how to rebuild the PDFs. The checks verify specific calculations. The mathematical arguments still need independent scrutiny.

Corrections are welcome in [Issues](https://github.com/5pence5/moore-57-wip/issues). Please include the paper and theorem number, or the example and the smallest calculation that shows the problem.

## Reuse and citation

Everything here is free for anyone to use, for any purpose. Jack Eames has dedicated the papers, notes, data and code to the public domain under [CC0 1.0](LICENSE), as far as the law allows. You may copy, change, share or sell them without asking and without giving credit. The fonts embedded in the PDFs keep their own licences.

If you would like to cite the collection, use [CITATION.cff](CITATION.cff) or GitHub's "Cite this repository" button. Citing is welcome but not required.
