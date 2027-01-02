# Lean proof of paper 34

This directory proves the theorems of [Nearly balanced two-colourings of sets that meet in few points](../balanced-colourings.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no `native_decide`. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1, 3k ≤ 10mμ | `Halving.General.explicit_free` | `Random` |
| Theorem 1.1, 3k > 10mμ | `Halving.General.split_private` | `AnySize` |
| One bound for both cases, with 1 + 5mμ/k in the logarithm | `Halving.General.explicit_any` | `AnySize` |
| Theorem 1.2 | `Halving.General.explicit`, and `graph` for regular graphs | `Random` |
| Theorem 2.1 | `Halving.General.exists_of_light`, and `exists_colouring` for condition (2) | `Random` |
| The recolouring step | `red_le_of_min`, `red_le_of_min_half` | `General` |
| Proposition 3.1 | `Halving.Plane.phi_sum` | `Plane` |
| Theorem 3.2 | `Halving.Plane.order_49`, `order_64`, `order_81`, `order_101`, `order_128` | `PlaneTable` |
| Theorem 3.2 for any order, given one inequality | `Halving.Plane.of_good` | `Plane` |
| Theorem 4.1 | `Halving.halving`, `Halving.seven_eq` | `Main` |
| Appendix A | `Step`, `Process`, `Majority`, `Pair`, `Number` | |

Projective planes are Mathlib's `Configuration.ProjectivePlane`. The Moore graph is `G.IsSRGWith 3250 57 0 1`. `Count` counts sets of one size by reading a digit of a large integer.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

`leanchecker` also accepts the files. Run it on one file at a time to save memory, for example `lake env leanchecker Halving.Main`.
