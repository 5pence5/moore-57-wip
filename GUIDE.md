# A reader's guide to the papers

[Back to the collection](README.md)

**Jack Eames**

AI generated all the research, proofs, code and writing in this collection, including this guide. Jack Eames claims no credit for the mathematics. The papers have not been externally peer reviewed.

**None of these papers settles degree 57.** Nobody knows whether the graph exists. A result about "the degree-57 graph" says what would be true if it did.

**Novelty is not settled for any paper.** Searches for earlier work were limited, and no paper claims priority. The notes below say where a paper names a reason that its result may be known.

## Read these first

New to the problem? Begin with [the problem in ten vertices](notes/first-steps.md).

1. **[7. Why it is hard to rule out](papers/ruling-out/ruling-out.pdf).** Which kinds of argument cannot settle degree 57 on their own. It is the best overview of the problem. *Part in Lean. The rest is by hand, with some published theorems and computer calculations.*
2. **[1. Petersen subgraphs and parity](papers/petersen-parity/petersen-parity.pdf).** Every six-cycle in the known graphs of degrees 3 and 7 lies in a Petersen graph. At degree 57 some six-cycle would not. *This theorem is in Lean. The upper bound on the number of Petersen graphs is by hand.*
3. **[23. Small dense pieces](papers/dense-pieces/dense-pieces.pdf).** A short count shows that the degree-57 graph would contain one of five small graphs. *All theorems in Lean.*
4. **[20. Hamilton cycles](papers/hamilton-cycles/hamilton-cycles.pdf).** Every connected strongly regular graph except the Petersen graph has a cycle through all vertices, as Brouwer and Haemers conjectured in 2008. *All theorems in Lean.*
5. **[8. Parities of orthogonal Latin squares](papers/latin-square-parity/latin-square-parity.pdf).** Every combination of signs that the known rules allow occurs for orthogonal Latin squares of large order, as Francetić, Herke and Wanless conjectured. *The conjecture is in Lean. A stronger result uses a published sieve estimate.*

## All the others

The note after each result says how it was checked. "In Lean" means that the proof assistant Lean has checked the main theorems, as the paper reports. "By hand" means a written proof that Lean has not checked. Each paper has the exact conditions and lists what is left out of Lean.

### The degree-57 graph

A *branch* is a neighbour of a fixed vertex, together with its own other neighbours.

- **[2. Potential subgraphs](papers/potential-subgraphs/potential-subgraphs.pdf).** Three explicit pieces with 22, 23 and 30 branches look right locally but cannot lie in the full graph. *In Lean. Some counts are by computer. The 30-branch piece is classical.*
- **[3. The critical group](papers/critical-group/critical-group.pdf).** One unknown rank modulo 5 would determine the graph's critical group, a finite group built from its Laplacian matrix. *In Lean at degree 57. The general formula is by hand.*
- **[4. Rank bounds](papers/rank-bounds/rank-bounds.pdf).** Two ranks of the graph's matrix, modulo 3 and 5, would be odd and at least 431 and 441. *In Lean. A stronger joint bound is by computer.*
- **[5. A planar formula for the swap](papers/planar-swap/planar-swap.pdf).** One explicit formula turns counts of planar patterns into counts of all patterns. *In Lean. The consequences are by hand. That some formula exists was known.*
- **[6. Nearby Moore graphs](papers/rigidity/rigidity.pdf).** Two degree-57 graphs on the same vertices that differ in at most 2,983 edges each way are isomorphic. *In Lean.*
- **[9. Cycles and deleted vertices](papers/cycle-lengths/cycle-lengths.pdf).** The graph would have a cycle of every length from 5 to 3,250, and a Hamilton cycle after any 26 vertices or any 55 edges are deleted. *In Lean. Results on smaller graphs are by computer.*
- **[12. Three branches](papers/three-branches/three-branches.pdf).** Three branches can be built at degree 3 and at every degree from 7 on, but not at degrees 4, 5 and 6. *In Lean.*
- **[18. Finding a vertex from its distances](papers/telling-apart/telling-apart.pdf).** Locating a fixed vertex would take exactly 111 distances, and a moving one exactly 56 in each round. Includes the former paper 22. *In Lean at degree 57. Some small related cases use a published bound or a computer.*
- **[19. Small graphs that must occur](papers/small-graphs/small-graphs.pdf).** Every sparse enough graph without 3- or 4-cycles on up to 31 vertices would occur. *In Lean. A separate list for 14 vertices rests partly on computer programs.*
- **[21. Many branches](papers/many-branches/many-branches.pdf).** At every large degree k, at least k^(1/40) branches can be built at once. *By hand, using a published sieve theorem. Weaker bounds are in Lean.*
- **[27. Erased vertices](papers/erased-vertices/erased-vertices.pdf).** Any 111 erased vertices could be restored in only one way. *In Lean.*
- **[35. How many branches are enough](papers/kept-branches/kept-branches.pdf).** Any 49 of the 57 branches, with their root, would determine the whole graph. *In Lean. The result at degree 7 is by computer.*

### Related combinatorics

- **[10. Distances between projective planes](papers/projective-planes/projective-planes.pdf).** Two nonisomorphic projective planes of order n ≥ 16 differ in at least 2(n² − n) places. *In Lean for n ≥ 64. A computer covers orders 16 to 63.*
- **[11. Planar graphs and projective planes](papers/planar-planes/planar-planes.pdf).** Counting maps from five planar graphs is enough to recognise the classical projective planes. *In Lean. The link to quantum isomorphism uses a published theorem, affine planes are by hand, and orders 9 and 16 are by computer. Two conjectures in earlier versions were false, and paper 45 corrects them.*
- **[13. Close strongly regular graphs](papers/close-graphs/close-graphs.pdf).** Two different strongly regular graphs with the same parameters differ in at least a number of edges given by a simple formula. *In Lean. The results on switching are by hand, and one of them may be known.*
- **[14. Five-cycles in the Hoffman–Singleton graph](papers/pentagon-systems/pentagon-systems.pdf).** No set of 5-cycles in the Hoffman–Singleton graph uses every two-edge path exactly once. *In Lean. May be known: most of the main survey was not seen.*
- **[15. Independent sets just below the Hoffman bound](papers/independent-sets/independent-sets.pdf).** A short condition shows when the largest independent set is smaller than the usual bounds allow, and a second result limits how much two can share. *In Lean. The tables are by computer. The second result may be known.*
- **[16. Graphs that take turns](papers/alternating-graphs/alternating-graphs.pdf).** If two graphs each join the pairs with no common neighbour in the other, and look the same from every vertex, they are one known Moore graph. *Main step in Lean. The last step is by hand and uses the classification of finite simple groups.*
- **[17. Automorphisms of order two](papers/order-two/order-two.pdf).** A parity condition forces every symmetry of order two of a strongly regular graph to fix a vertex. *In Lean. One further theorem assumes two published ones. May be known: some papers could not be obtained.*
- **[24. Close graphs, designs and quadrangles](papers/close-families/close-families.pdf).** Two generalised quadrangles of order (q, q) with q ≥ 300 are isomorphic if fewer than q³/100 incidences of one are missing from the other. For W(q) with q a large power of two the nearest different quadrangle is about 2q³ incidences away. Two different generalised hexagons of order (q, q) differ in at least c·q⁵ incidences. *The bounds q³/100 and 2q³ for W(q) with q even are in Lean. The pair at 2q³ − 2q², the bounds for other q and quadrangles, and the hexagon theorem are by hand.*
- **[25. Small identifying sets in quadrangles](papers/identifying-quadrangles/identifying-quadrangles.pdf).** Three published bounds on sets that tell the vertices of a generalised quadrangle apart are improved. *General arguments in Lean. The facts about specific quadrangles are by hand.*
- **[26. Recovering sets](papers/recovering-sets/recovering-sets.pdf).** Sets with small overlaps are determined by how often each pair of points occurs together, up to an exact limit. *In Lean. One case was known.*
- **[28. A moving target in a Latin square](papers/latin-target/latin-target.pdf).** Finding a moving target takes about n distances a round in almost every n × n Latin square, but only about 2n/3 in some, such as the addition tables of large abelian groups. For symmetric groups it takes about 3n/4. *The lower bound and the results for abelian and symmetric groups are in Lean in full. The result for almost every square uses a published theorem.*
- **[29. A graph on 400 vertices](papers/graph-400/graph-400.pdf).** A strongly regular graph with parameters (400, 21, 2, 1), if it exists, has no symmetry of order two. *In Lean. May be known: one related paper could not be read.*
- **[30. Graphs whose edges are alike](papers/alike-edges/alike-edges.pdf).** For each fixed diameter, all but finitely many distance-regular graphs have a cycle through all vertices. *The new steps are in Lean, assuming theorems on expanders. Explicit numbers are by hand. Results on groups and on graphs with enough symmetry rest on a 2026 preprint whose proof was not read. For Cayley graphs, a September 2026 draft by other authors has a more general result.*
- **[31. Large graphs of small diameter](papers/large-graphs/large-graphs.pdf).** For every large Δ, some graph of degree Δ and diameter two has at least Δ² − Δ^1.513 vertices. *In Lean, assuming Jia's published theorem on primes. Some bounds for other diameters are by hand.*
- **[32. Symmetries of order two beyond strongly regular graphs](papers/distance-regular/distance-regular.pdf).** The flag graph of a projective plane of odd order is never a Cayley graph, which closes the last open case of a 2017 classification. *In Lean for the parameters. The link to the geometry is by hand. The result also follows from two old theorems of Baer.*
- **[33. Girth five and block patterns](papers/block-patterns/block-patterns.pdf).** A bound conjectured by Erdős fails in general but holds for two classes of graphs without 3- or 4-cycles. *In Lean.*
- **[34. Nearly balanced two-colourings](papers/balanced-colourings/balanced-colourings.pdf).** If sets meet each other in few points, two colours can split all of them nearly evenly, with explicit numbers. *In Lean. Most of a table is by computer. The key step may be known.*
- **[36. Telling vertices apart by distance](papers/metric-dimension/metric-dimension.pdf).** Babai's 1981 bound on the distances needed to tell vertices apart is improved for primitive distance-regular graphs of diameter three or more. *In Lean.*
- **[37. Distances, cuts and matchings](papers/antipodal/antipodal.pdf).** Three published questions are settled for antipodal distance-regular graphs of diameter three. *In Lean.*
- **[38. Fewer cops on graphs of diameter two](papers/fewer-cops/fewer-cops.pdf).** In cops and robbers, about 1.213√n cops are enough on large graphs of diameter two, where the bound from 2013 was 1.414√n. About √n, as conjectured, are enough if any two vertices share few neighbours, for strongly regular graphs, and for graphs with equal degrees in which any two vertices share at most √n/(ln n)² neighbours. *In Lean.*
- **[39. Vertex-transitive graphs in Conway's family](papers/vertex-transitive/vertex-transitive.pdf).** Suppose adjacent vertices have one common neighbour and all others have two. If such a graph, other than a triangle, looks the same from every vertex, it has 9 or 243 vertices. For a family without triangles, infinitely many possible sizes have no graph that looks the same from every vertex. *Main steps in Lean, including the one for solvable symmetry groups in the family. That it covers infinitely many sizes, and the step to all symmetry groups, are by hand. The rest is by hand and uses the classification of finite simple groups and a theorem of Wilbrink.*
- **[40. Erased vertices of strongly regular graphs](papers/strongly-regular-erased/strongly-regular-erased.pdf).** One inequality says how many erased vertices can always be restored in only one way, and it gives the 111 of paper 27. Much larger sets can be restored if they are spread out. *In Lean, except the examples with symplectic graphs and random sets, which are by hand.*
- **[41. Permutation codes of distance n − 1](papers/permutation-codes/permutation-codes.pdf).** For large n there are at least n^(1.1−ε) permutations of n symbols with any two agreeing in at most one position, where the bound from 2020 was n^1.0797. *In Lean from one stated input on primes in short intervals. That input follows by hand from two published theorems, on primes in short intervals and on the linear sieve, and is not in Lean.*
- **[42. The Petersen graph is not countable](papers/counting-petersen/counting-petersen.pdf).** A graph without 4-cycles can have its edges spread as expected and still contain no Petersen graph. This answers half of a question from 2021. Three more graphs fail in the same way, and the dodecahedron is still open. *In Lean.*
- **[43. Cops on graphs of small diameter](papers/small-diameter/small-diameter.pdf).** In cops and robbers, a constant times √n · ln n · ln ln n cops are enough at every fixed diameter, where a November 2026 preprint had √n · (ln n)². *In Lean, except a remark on expanders. At diameter two, paper 38 is stronger.*
- **[44. How much of a structure determines the rest](papers/forced-structure/forced-structure.pdf).** If at most m erased blocks pass through each point and two blocks share at most M points, blocks with more than M(m² − m + 1) points can be restored in only one way. Similar bounds hold for strongly regular graphs, generalised quadrangles and hexagons. *The bounds are in Lean. That they are sharp, and the link to a question of Bruck on projective planes, is by hand with published theorems. For M = 1 the bound on sets is a theorem of Deza, and the general bound follows from work of Füredi.*
- **[45. Planes, spaces and planar graphs](papers/planes-and-spaces/planes-and-spaces.pdf).** Counting maps from all planar graphs determines every finite projective plane, up to exchanging points and lines, but not every projective space of dimension three or more. *Planes, and the smallest example for spaces, are in Lean. The other spaces are by hand. The link from planar counts uses a published theorem.*

Found a mistake, or an earlier source for a result? Please open an [issue](https://github.com/5pence5/moore-57-wip/issues).
