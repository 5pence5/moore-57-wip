# Lean proof for paper 57

This directory proves both theorems of [Large distance-regular graphs have Hamilton cycles](../distance-regular-hamilton.pdf).

**Most of these files are Matija Bucić's.** `Lax983985Proofs/` is an edited copy of nine files from [his proof](https://github.com/mbucic4/hamilton-cycles-lax/tree/4bf40357f5bed782fe7aba216fce86cff2e90601) that connected vertex-transitive graphs of large degree have Hamilton cycles (commit 4bf4035, [Lax archive entry](https://laxarchive.org/lax-983985/index.html)).

- `Estimates`, `Switches`, `Layers`, `Layout`, `Returns` and `Conclusion` were changed on 2 January 2027, and say so in their first lines. About 700 of the 60,000 lines differ. [CHANGES.diff](CHANGES.diff) lists every change except those notes.
- `Transport`, `Access` and `Enumeration` are unchanged.
- `Cfg/` (1,300 lines) is new.

**Licence.** His files are under the Apache License 2.0, and so is this whole directory, including `Cfg/`. See [LICENSE](LICENSE). The public domain dedication of the rest of the repository does not apply here.

## Statements (`Cfg/Main.lean`)

```lean
theorem uniform_hamiltonian : ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
    d₀ ≤ d → G.Connected → (∀ v, (G.neighborSet v).ncard = d) → IsUniform G →
      G.IsHamiltonian

theorem distanceRegular_hamiltonian (hF : FinitelyManyOfDegree) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), DistanceRegular G →
      N < Fintype.card V → G.IsHamiltonian
```

- `IsUniform` means that the edges are a union of relations of a homogeneous coherent configuration (`Cfg/Config.lean`, `Cfg/Sharp.lean`).
- `DistanceRegular` means connected, with all intersection numbers well defined.
- `FinitelyManyOfDegree` is **a hypothesis, not proved here**: for each degree at least 3 the number of vertices of a distance-regular graph is bounded. It is the theorem of Bang, Dubickas, Koolen and Moulton ([arXiv 0909.5253](https://arxiv.org/abs/0909.5253)). Degrees 0, 1 and 2 are included in the Lean proof.
- `transitive_hamiltonian` is the vertex-transitive case, which is the theorem of Bucić and of Ma and Zhao.

There is no `sorry` and no added axiom. The theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which the last lines of `Cfg/Main.lean` print.

Lean 4 (v4.33.0) with the Mathlib revision in `lakefile.toml`. To check it, run `lake exe cache get` and then `lake build` in this directory. The build takes about six minutes.

## Where the new steps are

| Files | Content |
|---|---|
| `Cfg/Config` | matrices that are constant on relations: products, inverses, row sums |
| `Cfg/Energy`, `Cfg/Sharp` | the best constant at an edge depends only on its relation (`best_inv`), and the double cover (Section 3) |
| `Cfg/Cover`, `Cfg/Even` | the even cover (`even_cover`, Section 4) |
| `Cfg/Swap` | exchanging the two sheets of the double cover keeps every relation |
| `Cfg/Main` | the final theorems |
