# The problem in ten vertices

[Back to the collection](../README.md) · [Try the examples](../examples/windows/README.md)

Imagine a network where each vertex has three neighbours. From a vertex $v$, you can reach at most three others in one step. Each of those has only two unused edges, so you can reach at most six more in two steps.

Counting the starting vertex gives $1+3+3\cdot2=10$. Reaching all ten requires that **every second step takes you to a different new vertex**, provided you do not go straight back.

The Petersen graph achieves this. Here is the full graph drawn in two pieces. The six leaves on the left reappear on the right.

![The root has neighbours A, B and C. Their six leaves form the cycle A0, B0, C0, A1, B1, C1.](petersen.svg)

Look at the two leaves under B. Starting at **A0**, the edge to **B0** takes one step. The route to **B1** takes two, via **C1**. Each destination gets exactly one short route. If two different two-step routes reached the same destination, their four edges would form a square.

## Why 3,250?

For degree $k$, the same count gives the **Moore bound** for diameter two.

$$
1+k+k(k-1)=k^2+1.
$$

If a graph attains this bound, a triangle would waste a step and a square would count a destination twice. Every nonadjacent pair therefore has exactly one common neighbour, and adjacent vertices have none. Conversely, a regular graph on this many vertices without triangles or squares fills the bound at every root.

[Hoffman and Singleton](https://doi.org/10.1147/rd.45.0497) showed that the only possible degrees for diameter two are 2, 3, 7 and 57.

| Degree | Vertices | Example or status |
|---:|---:|---|
| 2 | 5 | Pentagon |
| 3 | 10 | Petersen graph |
| 7 | 50 | Hoffman–Singleton graph |
| 57 | 3,250 | Open |

## What has to match?

At degree 57 a root has 57 neighbours, called **centres**. Each centre has 56 other neighbours. We call this set of leaves a **fibre** and the centre together with its fibre a **branch**.

There are no edges within a fibre because each would form a triangle with the centre. A leaf can have at most one neighbour in any other fibre because two would make a square through that fibre’s centre. Its remaining 56 edges must therefore go one each to the other 56 fibres. Between any two fibres the edges form a **perfect matching**.

The rule from A0 to B0 and B1 now has 56 destinations. One is reached directly. The other 55 are reached through the 55 other fibres, one per fibre. [The window examples](../examples/windows/README.md) let you check this rule for selected pairs of fibres.

## The matrix behind the papers

Write $A$ for the adjacency matrix. The entry $(A^2)_{ij}$ counts two-step walks from $i$ to $j$. On the diagonal this count is 57. Off the diagonal it is zero for an edge and one for a nonedge. With $I$ the identity and $J$ the all-ones matrix, we get

$$
A^2+A=56I+J.
$$

The constant vector has eigenvalue 57. On its orthogonal complement, $J$ vanishes and each eigenvalue satisfies $(x-7)(x+8)=0$. The remaining multiplicities add to 3,249. Since the diagonal of $A$ is zero, the eigenvalues sum to zero. This gives the spectrum

$$
57\quad\text{once},\qquad 7\quad\text{1,729 times},\qquad -8\quad\text{1,520 times}.
$$

[Paper 2](../papers/potential-subgraphs/potential-subgraphs.pdf) uses this short list to test smaller graphs. [Papers 3](../papers/critical-group/critical-group.pdf) and [4](../papers/rank-bounds/rank-bounds.pdf) ask what happens when we compute with integers modulo a prime.

## A converse using only nonnegative entries

Here is a way to see how much of the graph is encoded by the spectrum. Suppose a real symmetric matrix $A$ has the three eigenvalues above with the stated multiplicities, and **all its entries are nonnegative**. We can recover the graph without assuming that the entries are integers.

The trace of $A$ is zero, so every diagonal entry vanishes. The trace of $A^3$ is also zero. As each term $A_{uv}A_{vw}A_{wu}$ is nonnegative, all such products vanish. In particular $A_{uv}\gt 0$ implies $(A^2)_{uv}=0$.

Take a nonnegative unit eigenvector $w$ for 57 by Perron–Frobenius. Applying the polynomial $(x-7)(x+8)$ to $A$ gives

$$
A^2+A-56I=3250ww^{\mathsf T}.
$$

Thus every positive entry is $A_{uv}=3250w_uw_v$. If $w_v=0$, its entire row vanishes, contradicting $(A^2)_{vv}=56+3250w_v^2$. Hence every $w_v$ is positive.

At vertex $v$, the equation $Aw=57w$ now gives $\sum_{u:A_{uv}\gt 0}w_u^2=57/3250$. Summing the squares of the row entries yields

$$
56+3250w_v^2=(A^2)_{vv}=3250\cdot57w_v^2.
$$

It follows that $w_v^2=1/3250$ for every vertex. Each positive entry of $A$ is therefore 1, and the matrix satisfies the Moore equation. The diagonal of the equation forces degree 57 and the off-diagonal entries give the required short routes.

This leaves the difficult part intact. Can such a nonnegative symmetric matrix exist?
