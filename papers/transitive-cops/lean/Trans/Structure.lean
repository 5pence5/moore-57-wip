import Trans.Reduce

/-!
# From the structure theorem to the quotient used by the cops

`TesseraTointon` is the only thing that is assumed and not proved in this project. It is part of
Corollary 2.5 of R. Tessera and M. Tointon, arXiv 1908.06044, for the full automorphism group.
-/

open Finset
open scoped Classical

namespace Cops

/-- Every vertex can be mapped to every other one by an automorphism. -/
def VertexTransitive {V : Type} (G : SimpleGraph V) : Prop := ∀ x y, ∃ f : G ≃g G, f x = y

/-- `Q` is the diameter. -/
def IsDiam {V : Type} (G : SimpleGraph V) (Q : ℕ) : Prop :=
  (∃ u v, G.dist u v = Q) ∧ ∀ u v, G.dist u v ≤ Q

/-- **The assumed theorem** (Tessera and Tointon, arXiv 1908.06044, Corollary 2.5, parts (i), (ii), (iii)).
A connected vertex-transitive graph of large diameter `Q`, with `Q ≥ (n / β(1))^δ`, has a normal group `H` of
automorphisms whose orbits have diameter at most `Q^(1/2 + μ)`, such that the quotient `Aut G / H` has an
abelian subgroup of bounded index. -/
def TesseraTointon : Prop :=
  ∀ δ > (0 : ℝ), ∀ μ > (0 : ℝ), ∃ n₀ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (Q : ℕ),
    G.Connected → VertexTransitive G → IsDiam G Q → n₀ ≤ Q →
    (∀ x, ((Fintype.card V : ℝ) / #(univ.filter fun y => G.dist x y ≤ 1)) ^ δ ≤ Q) →
    ∃ (H : Subgroup (G ≃g G)) (_ : H.Normal) (B : Subgroup ((G ≃g G) ⧸ H)),
      (∀ x, ∀ h ∈ H, (G.dist x (h x) : ℝ) ≤ (Q : ℝ) ^ (1 / 2 + μ)) ∧
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) ∧ B.index ≤ C

section

variable {V : Type} {G : SimpleGraph V}

lemma dist_iso (f : G ≃g G) (x y : V) : G.dist (f x) (f y) = G.dist x y := by
  have h : ∀ (f : G ≃g G) x y, G.Reachable x y → G.dist (f x) (f y) ≤ G.dist x y := by
    intro f x y hr
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have := SimpleGraph.dist_le (p.map f.toHom)
    rw [SimpleGraph.Walk.length_map, hp] at this
    exact this
  by_cases hr : G.Reachable x y
  · refine (h f x y hr).antisymm ?_
    have := h f.symm (f x) (f y) (hr.map f.toHom)
    simpa using this
  · rw [SimpleGraph.dist_eq_zero_of_not_reachable hr, SimpleGraph.dist_eq_zero_of_not_reachable]
    intro h'
    apply hr
    have := h'.map f.symm.toHom
    simpa using this

lemma VertexTransitive.balls [Fintype V] [Nonempty V] (h : VertexTransitive G) : ∃ β, Balls G β := by
  obtain ⟨o⟩ := ‹Nonempty V›
  refine ⟨fun s => #(univ.filter fun y => G.dist o y ≤ s), fun x s => ?_⟩
  obtain ⟨f, rfl⟩ := h o x
  symm
  refine card_bij (fun y _ => f y) (fun y hy => ?_) (fun a _ b _ hab => f.injective hab) fun y hy => ?_
  · simpa [dist_iso] using hy
  · refine ⟨f.symm y, ?_, by simp⟩
    have := dist_iso f o (f.symm y)
    simp only [RelIso.apply_symm_apply] at this
    simpa [← this] using hy

/-- The quotient graph. -/
def quoGraph (H : Subgroup (G ≃g G)) : SimpleGraph (MulAction.orbitRel.Quotient H V) where
  Adj w w' := w ≠ w' ∧ ∃ x y, G.Adj x y ∧ Quotient.mk _ x = w ∧ Quotient.mk _ y = w'
  symm := ⟨fun w w' ⟨h, x, y, a, b, c⟩ => ⟨h.symm, y, x, a.symm, c, b⟩⟩
  loopless := ⟨fun w h => h.1 rfl⟩

/-- The action of the automorphisms on the orbits of a normal subgroup. -/
def quoHom (H : Subgroup (G ≃g G)) [hN : H.Normal] :
    (G ≃g G) →* Equiv.Perm (MulAction.orbitRel.Quotient H V) where
  toFun f :=
    { toFun := Quotient.map' f fun x y ⟨h, hh⟩ => ⟨⟨f * h * f⁻¹, hN.conj_mem _ h.2 _⟩, by
        subst hh
        change (f * h * f⁻¹) (f y) = f (h.1 y)
        simp [RelIso.mul_apply]⟩
      invFun := Quotient.map' (f⁻¹ : G ≃g G) fun x y ⟨h, hh⟩ => ⟨⟨f⁻¹ * h * f, by
          simpa using hN.conj_mem _ h.2 f⁻¹⟩, by
        subst hh
        change (f⁻¹ * h * f) (f⁻¹ y) = f⁻¹ (h.1 y)
        simp [RelIso.mul_apply]⟩
      left_inv := fun w => by
        induction w using Quotient.inductionOn
        simp only [Quotient.map'_mk'']
        congr 1
        exact RelIso.symm_apply_apply f _
      right_inv := fun w => by
        induction w using Quotient.inductionOn
        simp only [Quotient.map'_mk'']
        congr 1
        exact RelIso.apply_symm_apply f _ }
  map_one' := by
    ext w; induction w using Quotient.inductionOn; rfl
  map_mul' f g := by
    ext w; induction w using Quotient.inductionOn; rfl

lemma quoHom_mk (H : Subgroup (G ≃g G)) [H.Normal] (f : G ≃g G) (x : V) :
    quoHom H f (Quotient.mk _ x) = Quotient.mk _ (f x) := rfl

lemma quoHom_ker (H : Subgroup (G ≃g G)) [H.Normal] : H ≤ (quoHom H).ker := by
  intro h hh
  rw [MonoidHom.mem_ker]
  ext w
  induction w using Quotient.inductionOn with
  | h x =>
    rw [quoHom_mk]
    exact Quotient.sound ⟨⟨h, hh⟩, rfl⟩

/-- The action of the quotient group on the orbits. -/
def quoHom' (H : Subgroup (G ≃g G)) [H.Normal] :
    ((G ≃g G) ⧸ H) →* Equiv.Perm (MulAction.orbitRel.Quotient H V) :=
  QuotientGroup.lift H (quoHom H) (quoHom_ker H)

lemma quoHom'_mk (H : Subgroup (G ≃g G)) [H.Normal] (f : G ≃g G) (x : V) :
    quoHom' H (QuotientGroup.mk f) (Quotient.mk _ x) = Quotient.mk _ (f x) := rfl

end

/-- In an orbit of a group of automorphisms there is a vertex close to any given one. -/
lemma orbit_near {W A K : Type} [Fintype K] [Group A] [MulAction A W] {H : SimpleGraph W} (hH : H.Connected)
    (act : ∀ (a : A) u v, H.dist (a • u) (a • v) = H.dist u v) (κ : W → K)
    (hκ : ∀ u v, κ u = κ v → ∃ a : A, a • v = u) (hκ' : ∀ (a : A) u, κ (a • u) = κ u) (w x : W) :
    ∃ y, κ y = κ x ∧ H.dist w y ≤ Fintype.card K := by
  have hex : ∃ d, ∃ y, κ y = κ x ∧ H.dist w y = d := ⟨_, x, rfl, rfl⟩
  obtain ⟨y, hy, hd⟩ := Nat.find_spec hex
  have hmin : ∀ z, κ z = κ x → Nat.find hex ≤ H.dist w z := fun z hz => Nat.find_min' hex ⟨z, hz, rfl⟩
  refine ⟨y, hy, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist w y
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (Fintype.card K + 1), i < j ∧ κ (p.getVert i) = κ (p.getVert j) := by
    obtain ⟨i, j, h1, h2⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card K + 1) => κ (p.getVert i)) (by simp)
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨i, j, h, h2⟩
    · exact ⟨j, i, h, h2.symm⟩
  obtain ⟨a, ha⟩ := hκ _ _ he
  have h1 := SimpleGraph.dist_le (p.take i)
  have h2 := SimpleGraph.dist_le (p.drop j)
  rw [SimpleGraph.Walk.take_length] at h1
  rw [SimpleGraph.Walk.drop_length] at h2
  have h3 := hmin (a • y) (by rw [hκ', hy])
  have h4 := hH.dist_triangle (u := w) (v := p.getVert i) (w := a • y)
  have h5 : H.dist (p.getVert i) (a • y) = H.dist (p.getVert j) y := by rw [← ha, act]
  have := j.2
  have : i.1 < j.1 := hij
  omega

/-- **The link.** The conclusion of the structure theorem gives the data used in `ahead`. -/
theorem exists_quot {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (hT : VertexTransitive G)
    (N : Subgroup (G ≃g G)) [hN : N.Normal] (B : Subgroup ((G ≃g G) ⧸ N)) {L C : ℕ}
    (hL : ∀ x, ∀ h ∈ N, G.dist x (h x) ≤ L) (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hC : B.index ≤ C) :
    ∃ (W A K : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : CommGroup A) (_ : MulAction A W) (_ : Fintype A)
      (_ : Fintype K) (_ : Nonempty K) (I : ℕ), H.Connected ∧ Nonempty (Quot G H A K L I) ∧
        I ≤ 2 * C.factorial ∧ Fintype.card K ≤ 2 * C.factorial := by
  have hne := hG.nonempty
  have hfinA : Finite (G ≃g G) := Finite.of_injective (fun f : G ≃g G => (f : V → V)) DFunLike.coe_injective
  set Γ := (G ≃g G) ⧸ N with hΓ
  have hfin : Finite Γ := inferInstanceAs (Finite ((G ≃g G) ⧸ N))
  set W := MulAction.orbitRel.Quotient N V with hW
  set A₀ : Subgroup Γ := B.normalCore with hA₀
  have hA₀B : A₀ ≤ B := B.normalCore_le
  let iC : CommGroup A₀ := { (inferInstance : Group A₀) with
    mul_comm := fun a b => Subtype.ext (hB _ (hA₀B a.2) _ (hA₀B b.2)) }
  let iA : MulAction A₀ W := MulAction.compHom W ((quoHom' N).comp A₀.subtype)
  have hsmul : ∀ (a : A₀) (w : W), a • w = quoHom' N a w := fun _ _ => rfl
  let iW : Fintype W := Fintype.ofFinite W
  let iAf : Fintype A₀ := Fintype.ofFinite A₀
  let K := MulAction.orbitRel.Quotient A₀ W
  let iK : Fintype K := Fintype.ofFinite K
  let κ : W → K := Quotient.mk _
  set H := quoGraph N with hH
  have hπ : ∀ x y, G.Adj x y → Step H (Quotient.mk _ x) (Quotient.mk _ y) := by
    intro x y hxy
    by_cases h : (Quotient.mk _ x : W) = Quotient.mk _ y
    · exact .inl h
    · exact .inr ⟨h, x, y, hxy, rfl, rfl⟩
  obtain ⟨v₀⟩ := hne
  have hHc : H.Connected := by
    have : Nonempty W := ⟨Quotient.mk _ v₀⟩
    refine ⟨fun w w' => ?_⟩
    induction w using Quotient.inductionOn with | h x => ?_
    induction w' using Quotient.inductionOn with | h y => ?_
    obtain ⟨p⟩ := hG.preconnected x y
    induction p with
    | nil => exact .refl _
    | cons h p ih =>
      rcases hπ _ _ h with h' | h'
      · rw [h']; exact ih
      · exact h'.reachable.trans ih
  have hact : ∀ (a : A₀) (u v : W), H.Adj u v → H.Adj (a • u) (a • v) := by
    rintro ⟨a, ha⟩ u v ⟨h1, x, y, h2, rfl, rfl⟩
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨fun h => h1 (MulAction.injective (⟨_, ha⟩ : A₀) h), f x, f y, f.map_rel_iff.2 h2, rfl, rfl⟩
  have hdist : ∀ (a : A₀) (u v : W), H.dist (a • u) (a • v) = H.dist u v := by
    have h : ∀ (a : A₀) u v, H.dist (a • u) (a • v) ≤ H.dist u v := by
      intro a u v
      obtain ⟨p, hp⟩ := hHc.exists_walk_length_eq_dist u v
      let f : H →g H := ⟨fun u => a • u, fun h => hact a _ _ h⟩
      have := SimpleGraph.dist_le (p.map f)
      rw [SimpleGraph.Walk.length_map, hp] at this
      exact this
    intro a u v
    refine (h a u v).antisymm ?_
    have := h a⁻¹ (a • u) (a • v)
    rwa [inv_smul_smul, inv_smul_smul] at this
  have hκ : ∀ u v, κ u = κ v → ∃ a : A₀, a • v = u := fun u v h => Quotient.exact h
  have hκ' : ∀ (a : A₀) u, κ (a • u) = κ u := fun a u => Quotient.sound ⟨a, rfl⟩
  set w₀ : W := Quotient.mk _ v₀ with hw₀
  have hsurj : ∀ k : K, ∃ y, κ y = k ∧ H.dist w₀ y ≤ Fintype.card K := by
    intro k
    obtain ⟨x, rfl⟩ := Quotient.exists_rep k
    exact orbit_near hHc hdist κ hκ hκ' w₀ x
  choose o ho1 ho2 using hsurj
  -- the number of orbits
  have hidx : A₀.index ≤ C.factorial := by
    have h1 : A₀.index ≤ (B.index).factorial := by
      rw [hA₀, B.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index, ← Nat.card_perm]
      exact Nat.card_le_card_of_injective _ Subtype.val_injective
    exact h1.trans (Nat.factorial_le hC)
  have hKc : Fintype.card K ≤ C.factorial := by
    refine le_trans ?_ hidx
    have : Fintype (Γ ⧸ A₀) := Fintype.ofFinite _
    rw [Subgroup.index, Nat.card_eq_fintype_card]
    refine Fintype.card_le_of_surjective (fun q : Γ ⧸ A₀ => Quotient.liftOn' q (fun γ => κ (quoHom' N γ w₀)) ?_) ?_
    · intro γ γ' h
      rw [QuotientGroup.leftRel_apply] at h
      have h2 : γ' * γ⁻¹ ∈ A₀ := by
        have := (B.normalCore_normal).conj_mem _ h γ
        have e : γ * (γ⁻¹ * γ') * γ⁻¹ = γ' * γ⁻¹ := by group
        rwa [e] at this
      have h3 : quoHom' N γ' w₀ = (⟨_, h2⟩ : A₀) • quoHom' N γ w₀ := by
        rw [hsmul]
        change _ = (quoHom' N (γ' * γ⁻¹) * quoHom' N γ) w₀
        rw [← map_mul, inv_mul_cancel_right]
      rw [h3, hκ']
    · intro k
      obtain ⟨w, rfl⟩ := Quotient.exists_rep k
      obtain ⟨x, rfl⟩ := Quotient.exists_rep w
      obtain ⟨f, rfl⟩ := hT v₀ x
      exact ⟨Quotient.mk'' (QuotientGroup.mk f), rfl⟩
  refine ⟨W, A₀, K, iW, H, iC, iA, iAf, iK, ⟨κ w₀⟩, 2 * Fintype.card K, hHc, ⟨?_⟩, by omega, by omega⟩
  exact
    { π := Quotient.mk _
      adj := hπ
      lift := by
        rintro x w ⟨h1, x', y', h2, h3, rfl⟩
        obtain ⟨⟨f, hf⟩, h4⟩ := Quotient.exact h3
        -- `f x = x'`
        have h4' : f x = x' := h4
        refine ⟨f⁻¹ y', ?_, ?_⟩
        · have : G.Adj (f⁻¹ x') (f⁻¹ y') := (f⁻¹ : G ≃g G).map_rel_iff.2 h2
          rw [← h4'] at this
          simpa using this
        · exact Quotient.sound ⟨⟨f⁻¹, N.inv_mem hf⟩, rfl⟩
      fibre := by
        intro x y h
        obtain ⟨⟨f, hf⟩, h4⟩ := Quotient.exact h
        have h4' : f y = x := h4
        rw [← h4', SimpleGraph.dist_comm]; exact hL y f hf
      act := hact
      o := o
      orbit := fun u => by
        obtain ⟨a, ha⟩ := hκ u (o (κ u)) (ho1 _).symm
        exact ⟨a, κ u, ha⟩
      near := fun k k' => by
        have := hHc.dist_triangle (u := o k) (v := w₀) (w := o k')
        rw [SimpleGraph.dist_comm] at this
        have h1 := ho2 k
        have h2 := ho2 k'
        rw [SimpleGraph.dist_comm (u := o k) (v := w₀)] at this
        rw [SimpleGraph.dist_comm] at this
        omega
      onto := fun k => Quotient.exists_rep _ }

end Cops
