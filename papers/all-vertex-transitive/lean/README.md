# Lean proof for paper 47

This directory proves Theorem 1.2 of [Hamilton cycles in vertex-transitive graphs](../all-vertex-transitive.pdf). The stronger Theorem 1.1 is not in Lean.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. The theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which the last line of `VT/Final.lean` prints.

```lean
theorem vertex_transitive_hamiltonian :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      G.Connected → (∀ x y, ∃ φ : G ≃g G, φ x = y) → G.IsRegularOfDegree d →
      C * Real.log (Fintype.card V) ^ 33 ≤ d → G.IsHamiltonian
```

`Connected`, `IsRegularOfDegree`, `≃g` and `IsHamiltonian` are Mathlib's own definitions. To trust the result, read the statement. Lean checks the rest. The proof gives C = 2⁴⁷⁴·4³³.

To check it, run `lake exe cache get` and then `lake build` in this directory.

The theorem is not new: [Bucić's Lean proof](https://laxarchive.org/lax-983985/index.html) of December 2026 needs only one fixed degree, whatever the number of vertices, but does not compute it. None of those files are used here.

The plan (a template, random copies of it, a spanning piece in each copy, joining edges) is that of the September 2026 draft by Bradač, Bucić, Christoph, Hunter, Janzer and Müyesser on Cayley graphs. None of their Lean files are used. Section 8 of the paper says what is done differently.

| Files | Content |
|---|---|
| `VT/Stage`, `Template` | an invariant subgraph H and two disjoint sets with expansion between them (`exists_template`) |
| `VT/Pick`, `Setup` | random copies of the template, and exact weights on them (`pick`, `setup`) |
| `VT/Signs`, `Slots`, `Round`, `Reserve`, `Random` | random choices, made with signs |
| `VT/Norm`, `Disp`, `Gap` | the normalised matrix of a copy, and its gap |
| `VT/Allot` | every vertex gets a part (`allot`) |
| `VT/Thin`, `Part` | inside a part, a subgraph that is nearly regular and has a gap (`part_graph`) |
| `VT/Local`, `LocalCover` | disjoint paths through all vertices of a part, with prescribed ends |
| `VT/Mader` | the double cover stays connected after few vertices are deleted (`robust`) |
| `VT/Cut`, `Parts`, `Join`, `JoinB` | the joining edges, by a flow and Hall's theorem (`exists_joinsB`) |
| `VT/Glue`, `Param` | the theorem with all numbers as parameters (`sys_ham`) |
| `VT/Numbers`, `Numbers2`, `Final` | the choice of the numbers, and the theorem |
| `UniformPaths` | orbits of edges, cuts and joining edges, from paper 30 |
| `HamExp`, `HamJoin` | Hamilton cycles and path covers in nearly regular graphs with an eigenvalue gap, following Müyesser ([arXiv 2609.35766](https://arxiv.org/abs/2609.35766)) and Bradač and Janzer ([arXiv 2605.15043](https://arxiv.org/abs/2605.15043)), with higher powers |
