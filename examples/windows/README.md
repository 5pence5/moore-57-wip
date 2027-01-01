# Exact windows on five, six and seven fibres

[Back to the collection](../../README.md) · [What is a fibre?](../../notes/first-steps.md)

An exact window $L(57,t)$ specifies every matching touching $t$ selected **inside** fibres. Matchings between the other **outside** fibres are left blank. For each pair of leaves in different inside fibres there must be exactly one route of length one or two.

The examples below are partial graphs on all 3,250 vertices. Every inside leaf already has its 57 neighbours. An outside leaf has just $t+1$ neighbours, including its centre. That gap is why a successful check does not construct a Moore graph.

```sh
python3 check.py windows -v
```

Run this at the repository root. The [checker](check.py) needs only Python 3.10 or later. It reads the matchings directly and checks every required pair.

| Data | Inside fibres | Outside classes | Pairs checked | Inside pentagons | Improving swaps |
|---|---:|---:|---:|---:|---:|
| [Five A](five-a.json) | 5 | 52 | 31,360 | 0 | 0 of 260 |
| [Five B](five-b.json) | 5 | 52 | 31,360 | 0 | 0 of 260 |
| [Six](six.json) | 6 | 51 | 47,040 | 144 | 300 of 306 |
| [Seven](seven.json) | 7 | 50 | 65,856 | 504 | 350 of 350 |

## Related partial graphs

Smith and Montemanni study a different kind of partial graph in [Potential subgraphs of the missing Moore graph](https://doi.org/10.3390/sym16121563) (*Symmetry* 16, 2024, 1563). They construct examples on up to 20 fibres, using cyclic shifts for the matchings. Their graphs contain no triangles or squares, so two inside leaves have **at most** one short route between them. The matchings to the other fibres are not part of the data.

The windows here use fewer fibres but include those outside matchings. Every inside leaf has all 57 neighbours, and each pair in the table has **exactly** one route. Neither kind of example shows that a Moore graph exists. [Paper 2](../../papers/potential-subgraphs/potential-subgraphs.pdf) discusses the first kind, including a classical example on 30 fibres.

## How to read the files

Each leaf has a fibre number and a label from 0 to 55. Inside fibres are numbered from 0 to $t-1$. The outside fibres are indexed locally by $o=0,\ldots,56-t$, so their global numbers are $t+o$.

- `P["i,j"][x]` gives the label in inside fibre $j$ matched to label $x$ in inside fibre $i$, with $i\lt j$.
- `Q["o,i"][x]` gives the label in inside fibre $i$ matched to label $x$ in outside fibre $t+o$.
- Each list is a permutation. Take its inverse to travel the other way.

For example, in [Seven](seven.json) the first entry of `P["0,1"]` is 26. Starting at label 0 in fibre 0, we reach label 26 in fibre 1 directly. The 55 routes through the other fibres must reach the 55 remaining labels exactly once. The checker repeats this for every starting label and inside fibre pair.

## The two five-fibre examples

Both have connected graphs on the 280 inside leaves and contain no Petersen graph anywhere in the specified edges. The two examples differ even after relabelling. Their visible three-fibre returns have 140 and 70 cycles of length three, respectively.

To check for a Petersen copy, try every vertex as its centre and every triple $i,j,k$ of its neighbours. In the Petersen graph the other six vertices form a hexagon whose parents occur in the order $i,j,k,i,j,k$. Once a starting vertex under $i$ is chosen, each next vertex must be the unique common neighbour of the previous vertex and the next parent. The checker tests every possible start, rejecting triangles and squares when it builds the common-neighbour table.

## What one swap can tell us

Following three matchings around fibres $i,j,k$ gives a permutation of the 56 starting labels. Write $w(i,j,k)$ for its number of transpositions in cycle notation. Choosing another starting fibre or direction preserves this count.

For a set $S$ of $t$ fibres, let $I$ sum $w$ over triples in $S$, and let $M$ sum it over triples with exactly two members in $S$. All these matchings are visible. In a full graph at a fixed root, choose $S$ minimising $I$. Exchanging any $i$ in $S$ for any $b$ outside it cannot lower $I$. Thus

$$
\sum_{\lbrace j,k\rbrace\subseteq S\setminus\lbrace i\rbrace} w(j,k,b)
\ge
\sum_{\lbrace j,k\rbrace\subseteq S\setminus\lbrace i\rbrace} w(j,k,i).
$$

Adding the inequalities gives $(t-2)M\ge 3(57-t)I$. Each mixed triple occurs for $t-2$ departing choices. Each inside triple loses one of its three members for each outside choice.

For seven fibres there are 350 exchanges and the sum requires $M\ge30I$. Our example has $I=980$ and $M=0$. Every exchange lowers $I$ by 420. This only rules it out as a **minimising** choice. The other seven-sets of a full graph would have no obligation to minimise $I$.

## Why 266 pentagons?

Count cycles of length five using only inside leaves. The five fibres must be distinct. Two occurrences of a fibre at distance two would contradict the matching rule, and two consecutive leaves cannot belong to the same fibre.

In a full graph, fix four distinct fibres in order and choose a starting label in the first. Follow the matchings to the fourth fibre. The endpoints cannot be adjacent, since that would close a square. Their unique common neighbour is a leaf in a fifth fibre. It cannot be in either middle fibre, by uniqueness of the matchings and the absence of triangles.

All 56 starting labels therefore give one closing choice each across the 53 possible fifth fibres. Averaged over ordered lists of five distinct fibres, the number of starting labels that return to themselves is $56/53$.

Seven fibres have $7\cdot6\cdot5\cdot4\cdot3$ such lists. An undirected pentagon appears ten times, once for each starting point and direction. Averaging over all seven-sets in the full graph gives

$$
\frac{7\cdot6\cdot5\cdot4\cdot3}{10}\frac{56}{53}
= \frac{14112}{53} \approx 266.26.
$$

Some seven-set must therefore have at most 266 pentagons. This selection can differ from the set minimising $I$. The example with 504 pentagons leaves the question open.

**Next question.** Does an exact seven-fibre window with at most 266 inside pentagons exist? [A zero-pentagon pattern](../parallel-classes/README.md) passes two weaker tests, but only part of its outside data is known.
