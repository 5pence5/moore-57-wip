# When a partial graph determines the rest

[Back to the collection](../README.md) · [Exact windows and examples](../examples/windows/README.md)

**Claim.** At degree 57, any exact window with at least 53 inside fibres extends uniquely to a Moore graph. The hypothesis includes all matchings touching those fibres and the unique-route condition on their cross pairs.

This gives a possible target for a construction. Finding even one such window would settle existence. The explicit windows in this collection reach seven fibres.

**Related work.** The GitHub project [LING71671/moore57](https://github.com/LING71671/moore57) is reported to bound how many ways a large set of branches can be completed. We have not been able to check its contents or dates, so we do not know how far it overlaps with this claim. We make no claim of priority.

## The missing edges

Let $t$ be the number of inside fibres, $s=57-t$ the number outside, and $c=s-1$. Every outside leaf needs $c$ new neighbours. When $s$ is zero or one all matchings are already present. In the remaining cases with $t\ge53$ we have

$$
t>sc^2>c^2.
$$

Write $P$ for the adjacency matrix on the inside leaves. Write $Q$ for the outside-by-inside matrix recording which leaves are joined. Let $K$ have entry 1 when two outside leaves belong to different fibres and 0 otherwise. Use $K_{\rm in}$ for the inside version, and $J$ for a matrix of ones of the required size.

The route condition says

$$
P^2+P+Q^{\mathsf T}Q=56I+K_{\rm in}.
$$

Define the following three matrices.

| Matrix | Meaning of an entry |
|---|---|
| $H=tI+K-QQ^{\mathsf T}$ | $H_{uv}=1$ if two outside leaves in different fibres have no common inside neighbour. |
| $Y=J-Q-QP$ | $Y_{ua}=1$ if the outside leaf $u$ has no route to the inside leaf $a$ directly or through an inside leaf. Call $a$ missing from $u$. |
| $T=YQ^{\mathsf T}$ | $T_{uv}$ counts the inside neighbours of $v$ missing from $u$. |

The first two matrices are binary. A repeated inside route would violate the unique-route condition on a pair of inside leaves. For example, two outside leaves sharing two inside neighbours would give those inside neighbours two routes. Each outside leaf has $c$ neighbours in $H$ in each other outside fibre, since the $t$ inside neighbours rule out distinct leaves there. Thus $H$ has row sum $c^2$.

Each outside leaf misses $c$ leaves in each inside fibre, since it sees one directly and $t-1$ via other inside fibres. Likewise each inside leaf is missing from $c$ leaves of each outside fibre. The formula $T=tJ-QQ^{\mathsf T}-QPQ^{\mathsf T}$ shows that $T$ is symmetric, and $0\le T_{uv}\le t$.

## Three identities

The following identities will locate the missing edges and check that they work.

$$
\begin{aligned}
YP &= cJ-cQ-HQ,\\
TQ &= tY+c^2J-HY,\\
YY^{\mathsf T} &= tcI+(t-c)H+c^2J-H^2-T.
\end{aligned}
$$

For the first identity, expand $YP$ using the route condition and $QK_{\rm in}=(t-1)J$. The result is $-56Q+QQ^{\mathsf T}Q$. Substitute $QQ^{\mathsf T}=tI+K-H$ and use $KQ=cJ$.

For the second, $Q^{\mathsf T}Q$ commutes with $P$ by the route condition and the regular matching blocks. Also $JQ^{\mathsf T}Q=QQ^{\mathsf T}J=stJ$. It follows that $TQ=YQ^{\mathsf T}Q=QQ^{\mathsf T}Y$. Use $KY=c^2J$.

For the third, expand $Y(J-Q^{\mathsf T}-PQ^{\mathsf T})$ using the first identity. This gives $(cI+H)(tI+K-H)-T$. Since $H$ has $c$ neighbours in every other outside fibre, $(cI+H)K=c^2J$.

## Which pairs must become edges?

Call $u,v$ a **full pair** if $T_{uv}=t$. This means every inside neighbour of $v$ is missing from $u$.

1. **There is a gap.** If a pair is not full, choose an inside neighbour $a$ of $v$ with $Y_{ua}=0$. The second identity bounds the sum over all outside neighbours of $a$. Since $v$ is one of them, $0\le T_{uv}\le\sum_{w\sim a}T_{uw}\le c^2$.
2. **Every missing leaf has one full partner.** Suppose $Y_{ua}=1$. The $s$ terms $T_{uw}$ for outside neighbours $w$ of $a$ sum to a value between $t$ and $t+c^2$. With no full term the sum is at most $sc^2\lt t$. With two, it is at least $2t\gt t+c^2$.
3. **Full pairs have the right degrees.** Let $F$ be the binary matrix of full pairs. It is symmetric with zero diagonal. Step 2 and the definition of a full pair give $FQ=Y$. The $tc$ missing leaves of $u$ are partitioned into sets of size $t$, so $F$ is $c$-regular. The third identity gives $T_{uv}\le c^2$ for distinct $u,v$ with $H_{uv}=0$. Hence $F$ has no edges within a fibre.

## Checking the completion

Set $G=F^2+F-cI-H$. Substituting $FQ=Y$ gives

$$
YP=FQP=F(J-Q-Y)=cJ-Y-F^2Q.
$$

The first identity therefore implies $GQ=0$. On the subspace of vectors with sum zero on each outside fibre, $QQ^{\mathsf T}=tI-H$ is invertible because $H$ is symmetric of degree $c^2\lt t$. This subspace is invariant under $H$ by the regularity of its blocks. Since $GQQ^{\mathsf T}=0$, each row of $G$ is constant on each fibre.

The diagonal of $G$ vanishes, so $G$ vanishes within fibres. In particular two distinct leaves of the same fibre have no common $F$-neighbour. Each leaf therefore has exactly one $F$-neighbour in each of the $c$ other fibres. Over any other fibre the row sum of $G$ is $(c-1)+1-c=0$. Constancy on that fibre forces every entry to be zero.

Thus $F^2+F+QQ^{\mathsf T}=56I+K$ and $FQ+Q+QP=J$. Together with the inside route condition these give the required leaf equations. Restoring the centres and root now gives the full Moore graph.

Finally, the outside adjacency matrix $B$ of any completion has $BQ=Y$. Every edge of $B$ must therefore be a full pair. Since both $B$ and $F$ have degree $c$, they coincide. This proves uniqueness.
