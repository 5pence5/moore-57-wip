# Lean proof of the main theorem of paper 1

This directory proves Theorem 1.1, Corollary 1.2, Theorem 1.4 (1), Theorem 7.1, Theorem 8.1,
Proposition 8.2 and the first statement of Theorem 9.2 of
[The missing Moore graph is not built from Petersen graphs](../petersen-parity.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it. There is no `sorry`, no added axiom and no unproved
hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `theorem_1_1` | `Main.lean` |
| Corollary 1.2, both parts | `corollary_1_2` | `Main.lean` |
| Proposition 2.4, (2) ⇒ (1) | `SixCyclesInPetersen.involutional` | `Graph.lean` |
| Proposition 2.4, (3) ⇒ (1) | `Moore.exists_petersenMinus` | `Main.lean` |
| Lemma 3.1 | `Moore.factor` | `Main.lean` |
| Lemma 3.2, the pentagram | `Moore.pentagram` | `Main.lean` |
| Lemmas 4.1 and 4.2, shared matchings | `prod_rows` | `Shared.lean` |
| Lemma 4.3, link to the graph | `Moore.Grid.sign_pair` | `Grid.lean` |
| Proposition 4.4, c(u,v) = q_u q_v | `Moore.shared` | `Grid.lean` |
| Regular, k² + 1 vertices, girth ≥ 5 gives the working definition | `Moore.of_girth` | `Main.lean` |
| Latin square parity, used for Theorem 7.1 | `latin_parity` | `Latin.lean` |
| An identity for two unjoined vertices, used for Theorem 7.1 | `Moore.chord` | `Pentagon.lean` |
| Theorem 7.1, the product around a pentagon, no involution assumed | `Moore.pentagon` | `Pentagon.lean` |
| Theorem 7.1, c(u,v) = −ε h_u h_v for some signs h | `Moore.exists_h` | `Colouring.lean` |
| Theorem 8.1, the two-colouring, any k ≡ 1 (mod 4) | `theorem_8_1` (signs: `Moore.exists_phi`) | `Colouring.lean` |
| Theorem 1.4 (1) and Proposition 8.2, at most 52,681 saturated edges | `saturated_le` | `Cut.lean` |
| Theorem 9.2, first statement, at most 377 good vertices | `good_le` | `Good.lean` |
| The hypotheses can be met: the Petersen graph | `petersen_moore`, `petersen_six_cycles` | `Example.lean` |

To trust the result, read the statements of `theorem_1_1` and `corollary_1_2` and the definitions `petersen`,
`petersenMinus` and `SixCyclesInPetersen`. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

## Not covered

The rest of Section 6 (edge costs and the first Petersen count), the case of equality in Theorem 9.2 and Section 10 are not formalised. In
Lean, "saturated" means that every claw at `u` containing `v` has an involutive return map (`InvolutiveAt`). That this is
the same as lying in 43,120 Petersen subgraphs is not formalised.

## Where the Lean proof differs from the paper

- Section 4 of the paper uses a constant κ_m for each size. In Lean two rows are compared directly, and no constant appears.
- Theorem 7.1 is proved in Lean by the longer argument of an earlier version of the paper, with Latin squares. The one-page argument now in the paper is not in Lean.
- Theorem 8.1 is proved for every k ≡ 1 (mod 4), and Proposition 8.2 for k = 57.
