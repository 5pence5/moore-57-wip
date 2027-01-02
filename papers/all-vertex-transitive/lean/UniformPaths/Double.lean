import UniformPaths.Assemble
import UniformPaths.Orbits
import UniformPaths.Transitive
import UniformPaths.Cuts
import UniformPaths.Random
import UniformPaths.Balance

/-!
# The double cover

An edge of `G` with a direction is an edge of the double cover of `G` on `V × Bool`. The components
of the double cover of `H` are the nodes. A set of directed edges with as many edges out of every
node as into it is balanced in every piece of `H`.
-/

open Finset Classical Submodule

namespace UniformPaths

section dbl

variable {V : Type} [Fintype V] {G H : SimpleGraph V}

/-- The double cover. -/
def dbl (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj a b := G.Adj a.1 b.1 ∧ a.2 ≠ b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

lemma dbl_mono (h : H ≤ G) : dbl H ≤ dbl G := fun _ _ k => ⟨h k.1, k.2⟩

lemma dbl_trans (trans : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y) (a b : V × Bool) :
    ∃ σ ∈ Sym' (dbl G) (dbl H), σ a = b := by
  obtain ⟨σ, hσ, h⟩ := trans a.1 b.1
  by_cases hab : a.2 = b.2
  · exact ⟨σ.prodCongr (Equiv.refl _), ⟨fun x y => by simp [dbl, hσ.1], fun x y => by
      simp [dbl, hσ.2]⟩, Prod.ext h hab⟩
  · refine ⟨σ.prodCongr Equiv.boolNot, ⟨fun x y => by simp [dbl, hσ.1], fun x y => by
      simp [dbl, hσ.2]⟩, Prod.ext h ?_⟩
    show (!a.2) = b.2
    revert hab; cases a.2 <;> cases b.2 <;> simp

lemma dbl_lift {x y : V} (h : G.Reachable x y) (i : Bool) : ∃ j, (dbl G).Reachable (x, j) (y, i) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨i, .rfl⟩
  | cons e _ ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨!j, (SimpleGraph.Adj.reachable ?_).trans hj⟩
    exact ⟨e, by cases j <;> simp⟩

lemma dbl_lift' {x y : V} (h : G.Reachable x y) (i : Bool) : ∃ j, (dbl G).Reachable (x, i) (y, j) := by
  obtain ⟨j, hj⟩ := dbl_lift h.symm i; exact ⟨j, hj.symm⟩

lemma dbl_down {a b : V × Bool} (h : (dbl G).Reachable a b) : G.Reachable a.1 b.1 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons e _ ih => exact e.1.reachable.trans ih

/-- Each node has as many vertices on one level as on the other. -/
lemma levels {d : ℕ} (hd : 0 < d) (hreg : ∀ x, #{y | H.Adj x y} = d) (z : (dbl H).ConnectedComponent) :
    #{v | (dbl H).connectedComponentMk (v, false) = z} =
      #{v | (dbl H).connectedComponentMk (v, true) = z} := by
  refine Nat.eq_of_mul_eq_mul_right hd ?_
  have adj : ∀ x y, H.Adj x y → (dbl H).connectedComponentMk (x, false) =
      (dbl H).connectedComponentMk (y, true) := fun x y h =>
    SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable ⟨h, by simp⟩)
  have h1 : #{e : V × V | H.Adj e.1 e.2 ∧ (dbl H).connectedComponentMk (e.1, false) = z} =
      #{v | (dbl H).connectedComponentMk (v, false) = z} * d := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst)
      (t := ({v | (dbl H).connectedComponentMk (v, false) = z} : Finset V))
      (fun e he => by simp at he ⊢; exact he.2), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    rw [← hreg v]
    refine card_bij (fun e _ => e.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h; simp only [mem_filter, mem_univ, true_and] at h ⊢; rw [← h.2]; exact h.1.1
    · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
      simp only [mem_filter, mem_univ, true_and] at h h' e; rw [h.2, h'.2, e]
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb hv ⊢
      exact ⟨(v, b), ⟨⟨hb, hv⟩, rfl⟩, rfl⟩
  have h2 : #{e : V × V | H.Adj e.1 e.2 ∧ (dbl H).connectedComponentMk (e.1, false) = z} =
      #{v | (dbl H).connectedComponentMk (v, true) = z} * d := by
    have : ({e : V × V | H.Adj e.1 e.2 ∧ (dbl H).connectedComponentMk (e.1, false) = z} : Finset _) =
        ({e : V × V | H.Adj e.1 e.2 ∧ (dbl H).connectedComponentMk (e.2, true) = z} : Finset _) := by
      ext e
      simp only [mem_filter, mem_univ, true_and]
      exact and_congr_right fun h => by rw [adj _ _ h]
    rw [this, card_eq_sum_card_fiberwise (f := Prod.snd)
      (t := ({v | (dbl H).connectedComponentMk (v, true) = z} : Finset V))
      (fun e he => by simp at he ⊢; exact he.2), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    rw [← hreg v]
    refine card_bij (fun e _ => e.1) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h; simp only [mem_filter, mem_univ, true_and] at h ⊢; rw [← h.2]
      exact h.1.1.symm
    · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
      simp only [mem_filter, mem_univ, true_and] at h h' e; rw [h.2, h'.2, e]
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb hv ⊢
      exact ⟨(b, v), ⟨⟨hb.symm, hv⟩, rfl⟩, rfl⟩
  rw [← h1, h2]

/-- A nonempty union of nodes is as large as a piece. -/
lemma dbl_large {h : ℕ} (hp : ∀ x, h ≤ #{y | H.Reachable x y}) (X : Finset (V × Bool))
    (hX : Closed (dbl H) X) (hne : X.Nonempty) : h ≤ #X := by
  obtain ⟨⟨x, i⟩, hx⟩ := hne
  refine (hp x).trans ?_
  refine le_trans (card_le_card fun y hy => ?_) (card_image_le (s := X) (f := Prod.fst))
  obtain ⟨j, hj⟩ := dbl_lift' (mem_filter.1 hy).2 i
  exact mem_image.2 ⟨(y, j), closed_reach hX hx hj, rfl⟩

end dbl

section connect

variable {V P A : Type} [Fintype V] [Fintype P] [Fintype A]

/-- **Connecting arcs without common vertices.** -/
theorem connect [Nonempty P] (x y : A → V) (π : V → P) (S : Finset A) (l : ℕ)
    (hv : ∀ v, #{a ∈ S | x a = v ∨ y a = v} ≤ l)
    (cut : ∀ Y : Finset P, Y.Nonempty → Y ≠ univ →
      8 * l < #{a ∈ S | π (x a) ∈ Y ∧ π (y a) ∉ Y}) :
    ∃ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, Meet x y a b → a = b) ∧
      ∀ Y : Finset P, Y.Nonempty → Y ≠ univ →
        ∃ a ∈ T, ¬ (π (x a) ∈ Y ↔ π (y a) ∈ Y) := by
  let p : S → P := fun e => π (x e.1)
  let q : S → P := fun e => π (y e.1)
  obtain ⟨F, hF, hspan⟩ := exists_basis (K := ZMod 2) (v := vv p q)
    (a := fun d : S × Bool => x d.1) (b := fun d => y d.1) (by
    intro I Z hI ⟨e₀, he₀⟩ hZ
    by_contra hcon
    have hcon : ∀ e, vv p q e ∉ span (ZMod 2) (vv p q '' (I : Set _)) → x e.1 ∈ Z ∨ y e.1 ∈ Z := by
      intro e he
      by_contra h'
      push Not at h'
      exact hcon ⟨e, he, h'.1, h'.2⟩
    set U := span (ZMod 2) (vv p q '' (I : Set (S × Bool))) with hU
    have hUr : Module.finrank (ZMod 2) U = #I := by
      have := finrank_span_eq_card (R := ZMod 2) (b := fun x : I => vv p q x) hI
      rw [Fintype.card_coe] at this
      rw [← this, hU, Set.image_eq_range]; rfl
    have hr := rank_le (U := U) p q
    rw [hUr] at hr
    have hpos : 0 < #(classes U) := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      rw [h0, ← hUr, add_zero] at hr
      have : U = span (ZMod 2) (Set.range (vv p q)) :=
        Submodule.eq_of_le_of_finrank_le (span_mono (Set.image_subset_range _ _)) hr
      exact he₀ (this ▸ subset_span ⟨e₀, rfl⟩)
    let bad : Finset A := {a ∈ S | x a ∈ Z ∨ y a ∈ Z}
    have hbad : #bad ≤ #Z * l := by
      have : bad ⊆ Z.biUnion fun v => {a ∈ S | x a = v ∨ y a = v} := by
        intro a ha
        obtain ⟨h1, h2⟩ := mem_filter.1 ha
        rw [mem_biUnion]
        rcases h2 with h2 | h2
        · exact ⟨_, h2, mem_filter.2 ⟨h1, Or.inl rfl⟩⟩
        · exact ⟨_, h2, mem_filter.2 ⟨h1, Or.inr rfl⟩⟩
      exact (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ fun v _ => hv v)
    have s1 : (8 * l + 1) * #(classes U) ≤
        ∑ z ∈ classes U, #{a ∈ S | π (x a) ∈ z.2 ∧ π (y a) ∉ z.2} := by
      rw [mul_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun z hz => ?_
      simp only [classes, mem_filter, mem_univ, true_and] at hz
      obtain ⟨h1, c, h2⟩ := hz
      exact cut z.2 (h2 ▸ ⟨c, self_mem_qcl _ _⟩) h1
    have s2 : ∑ z ∈ classes U, #{a ∈ S | π (x a) ∈ z.2 ∧ π (y a) ∉ z.2} ≤ #bad * 2 := by
      simp only [card_filter]
      rw [sum_comm]
      have : ∀ a ∈ S, ∑ z ∈ classes U, (if π (x a) ∈ z.2 ∧ π (y a) ∉ z.2 then 1 else 0) ≤
          if x a ∈ Z ∨ y a ∈ Z then 2 else 0 := by
        intro a ha
        rw [← card_filter]
        by_cases hb : x a ∈ Z ∨ y a ∈ Z
        · rw [ite_eq_left hb]
          have : ({z ∈ classes U | π (x a) ∈ z.2 ∧ π (y a) ∉ z.2} : Finset (Bool × Finset P)) ⊆
              {(false, qcl U false (π (x a))), (true, qcl U true (π (x a)))} := by
            rintro ⟨i, Y⟩ hz
            simp only [classes, mem_filter, mem_univ, true_and] at hz
            obtain ⟨⟨-, c, rfl⟩, h', -⟩ := hz
            rw [← qcl_eq h']; cases i <;> simp
          exact (card_le_card this).trans card_le_two
        · rw [ite_eq_right hb, Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
          rintro ⟨i, Y⟩ hz ⟨h1, h2⟩
          simp only [classes, mem_filter, mem_univ, true_and] at hz
          obtain ⟨-, c, rfl⟩ := hz
          refine hb (hcon (⟨a, ha⟩, i) ?_)
          rw [vv_eq]
          intro h'
          have h3 := mem_qcl.2 h'
          rw [qcl_eq h1] at h3
          exact h2 h3
      refine (sum_le_sum this).trans (le_of_eq ?_)
      rw [← sum_filter, sum_const, smul_eq_mul]
    have s3 : #Z * l ≤ 4 * #(classes U) * l := Nat.mul_le_mul_right _ (by omega)
    have s4 : (8 * l + 1) * #(classes U) ≤ 8 * #(classes U) * l := by
      calc _ ≤ #bad * 2 := s1.trans s2
        _ ≤ (4 * #(classes U) * l) * 2 := Nat.mul_le_mul_right _ (hbad.trans s3)
        _ = _ := by ring
    have : (8 * l + 1) * #(classes U) = 8 * #(classes U) * l + #(classes U) := by ring
    omega)
  refine ⟨(F.filter fun d => d.2 = true).image fun d => d.1.1, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨d, -, rfl⟩ := mem_image.1 ha; exact d.1.2
  · intro a ha b hb h
    obtain ⟨d, hd, rfl⟩ := mem_image.1 ha
    obtain ⟨d', hd', rfl⟩ := mem_image.1 hb
    rw [hF.2 d (mem_filter.1 hd).1 d' (mem_filter.1 hd').1 h]
  · intro Y hY hYu
    by_contra hcon
    push Not at hcon
    let φ : (P × Bool → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ c ∈ Y, LinearMap.proj (c, true)
    have hφ : ∀ e, φ (vv p q (e, true)) =
        (if p e ∈ Y then 1 else 0) + if q e ∈ Y then 1 else 0 := by
      intro e
      simp only [φ, LinearMap.sum_apply, LinearMap.proj_apply, vv, uu, dl, ite_true, Pi.add_apply,
        sum_add_distrib, Pi.single_apply, sum_ite_eq']
    have hφ' : ∀ e, φ (vv p q (e, false)) = 0 := by
      intro e
      simp [φ, LinearMap.sum_apply, vv]
    have hker : ∀ d, vv p q d ∈ LinearMap.ker φ := by
      intro d
      refine (span_le.2 ?_ : span (ZMod 2) (vv p q '' (F : Set _)) ≤ LinearMap.ker φ) (hspan d)
      rintro _ ⟨⟨e, i⟩, he, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      cases i
      · exact hφ' e
      · rw [hφ]
        have := hcon e.1 (mem_image.2 ⟨(e, true), mem_filter.2 ⟨he, rfl⟩, rfl⟩)
        by_cases h : q e ∈ Y
        · rw [ite_eq_left (this.2 h), ite_eq_left h]; decide
        · rw [ite_eq_right (fun k => h (this.1 k)), ite_eq_right h]; simp
    obtain ⟨a, ha⟩ := card_pos.1 ((Nat.zero_le _).trans_lt (cut Y hY hYu))
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 ha
    have h4 := hker (⟨a, h1⟩, true)
    rw [LinearMap.mem_ker, hφ, ite_eq_left h2, ite_eq_right h3] at h4
    simp at h4

end connect

end UniformPaths
