# What transfers from OpenAI's mathematics collection?

AI-generated research note, January 2027. This is a working argument for review. The source snapshot is [openai/math at a2bbc6f](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/README.md). I searched the [catalogue](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/CONTENTS.md) and [overview](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/overview.tex), which describe 821 manuscripts in 386 families. I read the relevant formal statement and the geometric construction below. This was a screen of the collection, not a proof audit of all the papers.

## 1. The input used in the growth paper

[Family 384](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/384.md) proves Dirichlet GRH. The [Lean proof](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) includes the declaration **OAI.NumberTheory.GRH.generalized_riemann_hypothesis**. The [formalisation manifest](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/formalization.yaml) identifies this proof file separately from the challenge statement. A placeholder in a challenge is not part of the submitted proof. See the independent verification reports at [MIT](https://math.mit.edu/~drew/grh/) and [Waterloo](https://math.uwaterloo.ca/~mrubinst/openai_erh/).

The primitive-character formulation suffices. A character induced by a primitive character has an $L$-function differing by finitely many factors $1-\chi^*(p)p^{-s}$. Their zeros have real part zero. The modulus-one case also gives RH. These are the hypotheses in [Korsky, version 1](https://hexagonmath.org/pdf/2612.00072v1).

This changes the comparison. Beth and Lu are historical benchmarks. Korsky's $n^{1/5}/(\log n)^4$ is the relevant ordinary lower bound in the sources reviewed. [Extension I](Latin-square-growth.pdf) proposes to retain this rate while prescribing the parities of individual lines. It still depends on the estimates in the preprint. The proof of GRH does not verify those estimates.

## 2. A test of the balanced counterexamples to Ryser's covering conjecture

The [balanced prime-order construction in family 162](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Balanced-Counterexamples-to-Rysers-Conjecture-at-Prime-Orders-September-27-2026/build/construction.tex) is closely related to orthogonal arrays. This is the covering problem for intersecting partite hypergraphs. Ryser's odd-order Latin transversal conjecture is a separate problem.

In the affine plane of order $q$, encode a point by the line through it in each of the $q+1$ directions. Each pair of coordinates determines the point. The source merges two parallel lines $M_g^0,M_g^1$ into a single block in each direction $g$, and splits two other lines. Its retained set $X$ includes the set $R$ of all points off every split line. Its smaller set $R_0$ also avoids each $M_g^1$. The source's occupancy condition gives at least $b=\lceil\rho q\rceil$ points of $R$ on **each** constituent. For $M_g^0$ this follows already from the estimate on $R_0$. Here $\rho>0$ is fixed in the construction.

### A lower bound on how many point-words need repair

**Claim.** Drop any $t<b$ directions. Put $r=q+1-t$. To get a partial orthogonal array in the retained directions, at least

$$
\left\lceil \frac{r(b-t)^2}{q+r-1}\right\rceil
$$

of the point-words in $R$ must be changed or removed. A word counts as changed if any of its retained entries changes. The same bound holds if more symbols or more words may be added. It also survives coordinate permutations and bijective relabelling in each coordinate.

**Proof.** For a retained direction $g$, choose points $x$ and $y$ of $R$ on opposite constituents. They agree in $g$ by the merger. They also agree in the direction of their joining line, because it is unsplit. The two directions are different. Fixing $x$, each omitted direction accounts for at most one possible $y$, by intersection with the opposite parallel line.

Consequently, if any point-word from the first constituent survives unchanged, at most $t$ words from the second can survive unchanged. Otherwise the whole first constituent in $R$ was touched. Either way choose one line $L_g$ containing at least $b-t$ touched points.

Let $D$ be the touched points of $R$ and let $m_x$ count chosen lines through a plane point $x$. The chosen lines are in different directions. Summing their incidences and their ordered pair intersections over the plane gives

$$
\sum_x m_x^2=rq+r(r-1).
$$

But $\sum_{x\in D}m_x\ge r(b-t)$. Cauchy–Schwarz proves the claim.

With all directions present this gives at least $b^2(q+1)/(2q)$ touched words. Even for $t\le b/2$ it gives $\Omega_\rho(q^2)$. Thus a repair affecting only $o(q^2)$ words cannot turn this construction into a partial orthogonal array at nearly full width. This conclusion concerns the specified mergers and the indicated scale of retained width.

### Exactly which deletions work on the unsplit points?

With all directions present, a subset of $R$ has no repeated pairs **if and only if** in each direction it entirely avoids one constituent of the merged pair. Necessity is the joining-line argument. For sufficiency, after avoiding one side the merged symbol can be renamed as the remaining line, and every point-word is then an ordinary affine-plane word. Thus the minimum number of deletions on $R$ equals

$$
\min_{\epsilon_g\in\{0,1\}}\left|R\cap\bigcup_{g}M_g^{\epsilon_g}\right|.
$$

In particular the source's $R_0$ gives a positive example. It has at least $(q-3)b$ points, by summing the occupancy lower bound over the $q-3$ lines of any one direction outside the deleted set. After discarding unused symbols and renaming labels, it extends inside the usual order-$q$ affine array. Its linearity has a cost for the covering problem. One parallel class of at most $q$ labels covers it.

The argument for subsets of $R$ uses no assertion about the designated four-point configurations on split lines. The lower bound on repairs of $X$ follows because every repair must in particular work on $R$.

### Finite checks

[merged.py](checks/merged.py) tests the deduction with one merged pair in each direction. It uses the full plane and the plane with a parabola omitted. These are test cases for the merger argument alone. They do not instantiate the full covering counterexample. The code enumerates every choice of one constituent per direction, checks the surviving pairs and tests the projection argument for up to two omitted directions.

| $q$ | Points | $b$ | Lower bound, all directions | Minimum deletions |
| --- | ---: | ---: | ---: | ---: |
| 5 | 25 | 5 | 15 | 17 |
| 5 | 20 | 3 | 6 | 12 |
| 7 | 49 | 7 | 28 | 31 |
| 7 | 42 | 5 | 15 | 26 |
| 11 | 121 | 11 | 66 | 71 |
| 11 | 110 | 9 | 45 | 60 |

## 3. Other candidates screened

| Family | Test for applicability |
| --- | --- |
| [012. Consecutive integers](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf) | Large prime factors in typical consecutive integers do not ensure that the complementary factors support the needed arrays, or supply uniform choices in prescribed short intervals. |
| [113. Counting perfect matchings](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/A-Fully-Polynomial-Randomized-Approximation-Scheme-for-Perfect-Matchings-in-General-Graphs-September-23-2026/main.pdf) | An ordinary matching between columns and symbols can complete a single unconstrained row. A transversal also needs all colours distinct. The bipartite incidence matrix forgetting colours loses essential information. |
| [120. Exact matching](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Almost-Linear-Time-Maximum-Cardinality-Matching-in-Sparse-General-Graphs-September-24-2026/main.pdf) | A prescribed-degree graph routine is unnecessary for Extension I. The two-class graphs need only degree parities, solved by a spanning tree. |
| [131. Mixing of switches](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Polynomial-Mixing-of-the-Switch-Chain-for-Every-Graphical-Degree-Sequence-September-25-2026/main.pdf) | The chain preserves degrees of a simple graph. Latin trades preserve simultaneous pair counts in three or more parts. The theorem supplies no mixing estimate on those states. |
| [175. Graph decompositions](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Graph-Decompositions-at-the-Integral-Expectation-Threshold-October-5-2026/graph-threshold-decompositions.pdf) | Its separate piece embeddings may disagree on common vertices. The integral decomposition used in Extension II needs a single exact partition of all uncovered cross-part pairs. |

The catalogue screen justifies using 384 and studying 162 directly. It does not exclude a more indirect use of the other methods.
