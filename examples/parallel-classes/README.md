# A zero-pentagon pattern with 21 complete classes

[Back to the collection](../../README.md) · [Why the pentagon count matters](../windows/README.md#why-266-pentagons)

Can seven fibres with **no inside pentagons** be part of an exact window? This example gets 21 of the 50 required classes into place. Two different ways of relaxing the remaining conditions both succeed. The example leaves simultaneous completion open.

From the repository root, run

```sh
python3 check.py classes -v
```

The [checker](check.py) reads [the certificate](classes.json) and works entirely with integers, clearing the denominators of the rational weights.

## What a class has to cover

The inside pattern specifies seven sets of 56 leaves and one matching between each pair of sets. There are 65,856 pairs of leaves in distinct sets. Direct edges and two-step paths through an inside leaf account for 7,056 pairs. The remaining **58,800** pairs need a common neighbour outside.

Each outside leaf must select one leaf in each inside fibre. This gives a **row** of seven leaves covering 21 pairs. A row is legal if every one of its pairs still needs a route. A **parallel class** is a set of 56 rows in which each of the 392 inside leaves occurs exactly once. A full window requires 50 such classes, with no pair covered twice.

The certificate contains 21 classes covering $21\cdot56\cdot21=24{,}696$ distinct pairs. It also gives a further class on unused pairs. The two calculations below start from the same 21 classes, so there are **34,104** remaining pairs in each calculation.

## What the two tests miss

Assign a weight to each legal row. Require the weights covering every remaining pair to sum to 1. Each leaf has 29 outstanding partners in any other fibre, so its total incident weight is 29.

| Test | What the certificate gives | Why more is needed |
|---|---|---|
| Nonnegative rational weights | Every pair has total weight 1. Dividing all weights by 29 gives 29 identical fractional classes. | A fraction of a row cannot be selected in a graph. |
| Integer weights of either sign | Every pair again has total weight 1. Take 28 copies of the extra class and use the remaining signed weights for the last class. | Negative weights can cancel repeated uses of a row. |

For the second test, if $w$ denotes the integer solution and $v$ the extra class, the last class has weights $w-28v$. The total at each leaf is $29-28=1$.

These are **different solutions**. A completion needs a single choice of 29 classes with all weights either zero or one. Neither test supplies that choice.

## Reading the certificate

The inside leaf numbered $x$ belongs to fibre $\lfloor x/56\rfloor$. The list `inside` contains the 1,176 matching edges. The keys `H_generators` and `P_generators` give permutations generating groups of orders 28 and 196.

To expand `classes`, first take the two row orbits under the smaller group in each entry, then take the images of their union under the larger group. The checker expands `extra_class` under the smaller group. Each entry of `rational` or `integer` assigns a weight to every distinct image of its row under the larger group. The script checks the expanded rows and the sum on every pair.
