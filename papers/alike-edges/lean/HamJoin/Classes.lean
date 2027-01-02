import HamExp.Final
import UniformPaths.Recurrence
import UniformPaths.Transitive
import UniformPaths.Bipartite
import UniformPaths.Cayley
import HamJoin.Cover
import HamJoin.CoverBip

/-! # Hamilton cycles with nothing assumed

`HamExp` proves the two statements `SpectralHam` and `SpectralHamBip` that `UniformPaths` takes as
hypotheses, and this folder proves the other two, `PathCover` and `PathCoverBip`. -/
open Finset SimpleGraph
namespace HamJoin
open UniformPaths Classical

theorem spectralHam : UniformPaths.SpectralHam 12 8 := HamExp.spectralHam
theorem spectralHamBip : UniformPaths.SpectralHamBip 12 8 := HamExp.spectralHamBip

/-- All but finitely many distance-regular graphs of diameter at most `D` have a Hamilton cycle. -/
theorem distanceRegular_fixed_diameter (D : ℕ) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), DistanceRegular G →
      (∀ x y, G.dist x y ≤ D) → N ≤ Fintype.card V → G.IsHamiltonian :=
  distanceRegular_hamiltonian_fixed_diameter spectralHam spectralHamBip D

/-- Large distance-regular graphs with degree at least a fixed power of the diameter. -/
theorem distanceRegular : ∃ m N : ℕ, 0 < m ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ), DistanceRegular G →
      G.IsRegularOfDegree k → (∀ x y, G.dist x y ≤ D) → D ^ m ≤ k → N ≤ Fintype.card V →
      G.IsHamiltonian :=
  distanceRegular_hamiltonian spectralHam spectralHamBip

/-- Any diameter, integral eigenvalues with a three-term recurrence, `p ≠ ±2`. -/
theorem distanceRegular_recurrence :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (D : ℕ),
      DistanceRegular G → (∀ x y, G.dist x y ≤ D) → IntegralRecurrence G D →
      N ≤ Fintype.card V → G.IsHamiltonian :=
  distanceRegular_hamiltonian_of_recurrence spectralHam spectralHamBip

/-- Connected edge-transitive regular graphs, `k ≥ C D ^ 24 (log n) ^ 8`. -/
theorem edgeTransitive : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ), EdgeTransitive G → G.Connected →
      G.IsRegularOfDegree k → 0 < k → (∀ x y, G.dist x y ≤ D) →
      C * ((D : ℝ) ^ 2) ^ 12 * (Real.log (Fintype.card V)) ^ 8 ≤ k → G.IsHamiltonian :=
  edgeTransitive_hamiltonian spectralHam spectralHamBip

/-- Vertex-transitive graphs in which every edge at a vertex is alike with a share `1/r` of them. -/
theorem vertexTransitive : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ) (r : ℝ),
      (∀ x y : V, ∃ g : G ≃g G, g x = y) → 1 ≤ r →
      (∀ u v, G.Adj u v → (k : ℝ) ≤ r * #{w | ∃ g : G ≃g G, g u = u ∧ g v = w}) →
      G.Connected → G.IsRegularOfDegree k → 0 < k → (∀ x y, G.dist x y ≤ D) →
      C * (r * D ^ 2) ^ 12 * (Real.log (Fintype.card V)) ^ 8 ≤ k → G.IsHamiltonian :=
  vertexTransitive_hamiltonian spectralHam spectralHamBip

/-- **Connected expanders.** In a regular graph which expands and is far from bipartite, any two
different vertices are the ends of a path through all vertices. No symmetry is needed. -/
theorem expander_path : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (d : ℕ) (γ ε : ℝ) (x y : V), G.IsRegularOfDegree d → 0 < γ → γ ≤ 1 → 0 < ε →
      ε ≤ 1 → Expands G d γ → FarFromBipartite G d ε → x ≠ y →
      C * (Real.log (Fintype.card V) / (γ * ε)) ^ 24 ≤ d →
      ∃ l : List V, l.IsChain G.Adj ∧ l.head? = some x ∧ l.getLast? = some y ∧ l.Nodup ∧ ∀ v, v ∈ l := by
  obtain ⟨C, hC, H⟩ := pathCover
  refine ⟨C, hC, ?_⟩
  intro V _ G _ d γ ε x y hG hγ hγ1 hε hε1 hE hB hxy h
  obtain ⟨P, hP⟩ := H V G d γ ε Unit (fun _ => x) (fun _ => y) hG hγ hγ1 hε hε1 hE hB
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => hxy) (by simpa using h)
  exact ⟨P (), hP.chain _, hP.head _, hP.last _, hP.nodup _, fun v => by
    obtain ⟨_, hi⟩ := hP.cover v; exact hi⟩

/-- **Two sides.** The same for bipartite graphs, with one end in each part. -/
theorem expander_path_bipartite : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (d : ℕ) (γ : ℝ) (x y : V) (c : V → Bool), G.IsRegularOfDegree d →
      (∀ u v, G.Adj u v → c u ≠ c v) → #{v | c v = true} = #{v | c v = false} → 0 < γ → γ ≤ 1 →
      Expands G d γ → c x = true → c y = false →
      C * (Real.log (Fintype.card V) / γ) ^ 24 ≤ d →
      ∃ l : List V, l.IsChain G.Adj ∧ l.head? = some x ∧ l.getLast? = some y ∧ l.Nodup ∧ ∀ v, v ∈ l := by
  obtain ⟨C, hC, H⟩ := pathCoverBip
  refine ⟨C, hC, ?_⟩
  intro V _ G _ d γ x y c hG hc hcc hγ hγ1 hE hx hy h
  obtain ⟨P, hP⟩ := H V G d γ Unit (fun _ => x) (fun _ => y) c hc hcc
    (fun v => ⟨(hG v).le, by rw [hG v]; omega⟩) hγ hγ1 hE
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => hx) (fun _ => hy) (by simpa using h)
  exact ⟨P (), hP.chain _, hP.head _, hP.last _, hP.nodup _, fun v => by
    obtain ⟨_, hi⟩ := hP.cover v; exact hi⟩

/-- **Connected vertex-transitive graphs with expanding pieces.** The pieces are the components of a
spanning subgraph `H` kept by the symmetries; `G` itself need not expand. -/
theorem transitive : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G H : SimpleGraph V) (d : ℕ) (γ ε : ℝ),
      G.Connected → H ≤ G → (∀ x y, ∃ σ ∈ Sym' G H, σ x = y) → (∀ x, #{y | H.Adj x y} = d) →
      0 < γ → γ ≤ 1 → 0 < ε → ε ≤ 1 →
      (∀ q : H.ConnectedComponent,
        Expands (H.comap (Subtype.val : {v // H.connectedComponentMk v = q} → V)) d γ ∧
        FarFromBipartite (H.comap (Subtype.val : {v // H.connectedComponentMk v = q} → V)) d ε) →
      C * (Real.log (Fintype.card V) / (γ * ε)) ^ 49 ≤ d → G.IsHamiltonian :=
  transitive_hamiltonian 24 pathCover

/-- The same when the pieces are bipartite. -/
theorem transitive_bipartite : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G H : SimpleGraph V) (d : ℕ)
      (γ : ℝ) (c : V → Bool), G.Connected → H ≤ G → (∀ x y, ∃ σ ∈ Sym' G H, σ x = y) →
      (∀ x, #{y | H.Adj x y} = d) → (∀ x y, H.Adj x y → c x ≠ c y) → 0 < γ → γ ≤ 1 →
      (∀ q : H.ConnectedComponent,
        Expands (H.comap (Subtype.val : {v // H.connectedComponentMk v = q} → V)) d γ) →
      C * (Real.log (Fintype.card V) / γ) ^ 99 ≤ d → G.IsHamiltonian :=
  transitive_hamiltonian_bipartite 24 pathCoverBip

/-- **Groups with a rich normal part.** -/
theorem normal : ∃ C : ℝ, 0 < C ∧ ∀ (Γ : Type) [Group Γ] [Fintype Γ] (N : Subgroup Γ) [N.Normal]
      (G : SimpleGraph Γ) (H : SimpleGraph N) (S : Set Γ) (d : ℕ) (γ ε : ℝ),
      (∀ g, ∀ s ∈ S, s ≠ 1 → G.Adj g (g * s)) → Subgroup.closure S = ⊤ →
      (∀ (g : Γ) (m n : N), H.Adj m n → G.Adj (g * m) (g * n)) →
      H.IsRegularOfDegree d → 0 < γ → γ ≤ 1 → 0 < ε → ε ≤ 1 → Expands H d γ →
      FarFromBipartite H d ε → 2 ≤ Fintype.card Γ →
      C * (Real.log (Fintype.card Γ) ^ 2 / (γ * ε)) ^ 25 ≤ d → G.IsHamiltonian :=
  normal_hamiltonian pathCover

/-- **Cayley graphs with a large class of a normal simple subgroup.** The only assumption left is
`ClassWidth`, a consequence of the theorem of Liebeck and Shalev (2001) on finite simple groups. -/
theorem cayley {c : ℝ} (hw : ClassWidth c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Γ : Type) [Group Γ] [Fintype Γ] (N : Subgroup Γ) [N.Normal]
      [IsSimpleGroup N] (S : Set Γ) (x : N), (∃ g h : N, g * h ≠ h * g) → x ≠ 1 →
      (∀ y : N, y ∈ cls1 x → (y : Γ) ∈ S) → Subgroup.closure S = ⊤ →
      K * Real.log (Fintype.card Γ) ^ (4 * (24 + 1)) ≤ #{y : N | y ∈ cls1 x} → (cay S).IsHamiltonian :=
  cayley_hamiltonian pathCover hw

end HamJoin

#print axioms HamJoin.distanceRegular_fixed_diameter
#print axioms HamJoin.distanceRegular
#print axioms HamJoin.distanceRegular_recurrence
#print axioms HamJoin.edgeTransitive
#print axioms HamJoin.vertexTransitive
#print axioms HamJoin.pathCover
#print axioms HamJoin.pathCoverBip
#print axioms HamJoin.expander_path
#print axioms HamJoin.expander_path_bipartite
#print axioms HamJoin.transitive
#print axioms HamJoin.transitive_bipartite
#print axioms HamJoin.normal
#print axioms HamJoin.cayley
