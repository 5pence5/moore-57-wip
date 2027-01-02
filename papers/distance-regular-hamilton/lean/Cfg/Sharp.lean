import Cfg.Energy

/-! # The best constant at a pair of vertices depends only on the relation of the pair.
This replaces the use of automorphisms in the weighting argument. -/

open Finset Matrix
open scoped Classical

namespace Cfg

variable {V : Type} [Fintype V] {ι : Type} {c : V → V → ι}

/-- The edges of `G` are a union of relations of `c`. -/
def Union (c : V → V → ι) (G : SimpleGraph V) : Prop :=
  ∀ x y x' y', c x y = c x' y' → (G.Adj x y ↔ G.Adj x' y')

/-- The best constant in `(Qf x - Qf y)^2 ≤ b * energy R f`. -/
noncomputable def best (R Q : Matrix V V ℝ) (x y : V) : ℝ :=
  dif x y ⬝ᵥ ((Q * (S R 1)⁻¹ * Q) *ᵥ dif x y)

theorem best_eq {R Q : Matrix V V ℝ} (hQ : Sto Q) (x y : V) :
    best R Q x y = (Q *ᵥ dif x y) ⬝ᵥ ((S R 1)⁻¹ *ᵥ (Q *ᵥ dif x y)) := by
  rw [best, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, hQ.transpose]

theorem B_one {R : Matrix V V ℝ} (f : V → ℝ) : B R 1 f = energy R f := by
  rw [B, energy_eq Sto.one (R *ᵥ f)]; simp

theorem best_nonneg {R Q : Matrix V V ℝ} (hR : Sto R) (hQ : Sto Q) (hJ : Joined R) (x y : V) :
    0 ≤ best R Q x y := by
  rw [best_eq hQ, Sinv_quad hR Sto.one hJ]; exact S_psd hR Sto.one _

theorem best_bound {R Q : Matrix V V ℝ} (hR : Sto R) (hQ : Sto Q) (hJ : Joined R) (x y : V)
    (f : V → ℝ) : ((Q *ᵥ f) x - (Q *ᵥ f) y) ^ 2 ≤ best R Q x y * energy R f := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  set a := (∑ z, f z) / Fintype.card V with ha
  have h := dual_cs hR Sto.one hJ (Q *ᵥ dif x y) (fun z => f z - a)
  rw [cst_dot hQ, ← best_eq hQ, S_quad hR Sto.one, R_shift hQ, B_one, energy_shift] at h
  have h0 : ∑ z, (f z - a) = 0 := by
    rw [sum_sub_distrib]; simp [ha]; field_simp; simp
  rw [h0] at h
  simpa using h

/-- A function showing that the constant cannot be lowered. -/
theorem best_test {R Q : Matrix V V ℝ} (hR : Sto R) (hQ : Sto Q) (hJ : Joined R) (x y : V) :
    ∃ f : V → ℝ, (Q *ᵥ f) x - (Q *ᵥ f) y = best R Q x y ∧ energy R f ≤ best R Q x y := by
  refine ⟨(S R 1)⁻¹ *ᵥ (Q *ᵥ dif x y), ?_, ?_⟩
  · rw [best_eq hQ, cst_dot hQ]
  · rw [best_eq hQ, Sinv_quad hR Sto.one hJ, S_quad hR Sto.one, B_one]
    have : 0 ≤ (∑ z, ((S R 1)⁻¹ *ᵥ (Q *ᵥ dif x y)) z) ^ 2 / (Fintype.card V : ℝ) := by positivity
    linarith

theorem best_inv (hc : Coherent c) {R Q : Matrix V V ℝ} (hR : Sto R) (hJ : Joined R)
    (iR : Inv c R) (iQ : Inv c Q) : Inv c (best R Q) := by
  have hS : Inv c (S R 1) :=
    Inv.add (Inv.add (hc.inv_one.sub iR)
      (hc.inv_mul (hc.inv_mul iR (hc.inv_one.sub hc.inv_one)) iR)) (fun _ _ _ _ _ => rfl)
  have hN : Inv c (Q * (S R 1)⁻¹ * Q) :=
    hc.inv_mul (hc.inv_mul iQ (hc.inv_inv hS (S_unit hR Sto.one hJ))) iQ
  intro x y x' y' h
  simp only [best, dif_quad]
  rw [hN x y x' y' h, hN y x y' x' (hc.swap _ _ _ _ h), hN x x x' x' (hc.diag _ _),
    hN y y y' y' (hc.diag _ _)]

/-! ### Uniform graphs -/

/-- The edges are a union of relations of some homogeneous coherent configuration. -/
def IsUniform (G : SimpleGraph V) : Prop :=
  ∃ (ι : Type) (c : V → V → ι), Coherent c ∧ Union c G

/-- Two pairs lie in one relation of some configuration for `G`. -/
def Rel (G : SimpleGraph V) (x y x' y' : V) : Prop :=
  ∃ (ι : Type) (c : V → V → ι), Coherent c ∧ Union c G ∧ c x y = c x' y'

/-- `M` is constant on the relations of every configuration for `G`. -/
def Coh (G : SimpleGraph V) (M : V → V → ℝ) : Prop :=
  ∀ x y x' y', Rel G x y x' y' → M x y = M x' y'

theorem Coh.inv {G : SimpleGraph V} {M : Matrix V V ℝ} (h : Coh G M) (hc : Coherent c)
    (hU : Union c G) : Inv c M := fun x y x' y' e => h x y x' y' ⟨ι, c, hc, hU, e⟩

theorem IsUniform.row {G : SimpleGraph V} (h : IsUniform G) {M : Matrix V V ℝ} (hM : Coh G M)
    (x x' : V) : ∑ z, M x z = ∑ z, M x' z := by
  obtain ⟨ι, c, hc, hU⟩ := h
  exact hc.row_sum (hM.inv hc hU) x x'

theorem Union.adj {G : SimpleGraph V} {x y x' y' : V} (h : Rel G x y x' y') :
    G.Adj x y ↔ G.Adj x' y' := by
  obtain ⟨_, c, _, hU, e⟩ := h; exact hU _ _ _ _ e

theorem IsUniform.degree {G : SimpleGraph V} (h : IsUniform G) (x x' : V) :
    (G.neighborSet x).ncard = (G.neighborSet x').ncard := by
  have key : ∀ x, ((G.neighborSet x).ncard : ℝ) = ∑ z, if G.Adj x z then (1 : ℝ) else 0 := by
    intro x
    have e : G.neighborSet x = ↑(univ.filter fun z => G.Adj x z) := by ext z; simp
    rw [e, Set.ncard_coe_finset]; simp
  have := h.row (M := fun x z => if G.Adj x z then (1 : ℝ) else 0)
    (fun x y x' y' e => by simp only [Union.adj e]) x x'
  rw [← key, ← key] at this
  exact_mod_cast this

/-! ### The double cover -/

def und : V ⊕ V → V := Sum.elim id id
def side : V ⊕ V → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem sum_ext {p q : V ⊕ V} (h : und p = und q) (h' : side p = side q) : p = q := by
  rcases p with p | p <;> rcases q with q | q <;> simp_all [und, side]

/-- The configuration on the double cover. -/
def dcol (c : V → V → ι) : V ⊕ V → V ⊕ V → ι × Bool :=
  fun p q => (c (und p) (und q), xor (side p) (side q))

def mk (x : V) (b : Bool) : V ⊕ V := if b then .inr x else .inl x

@[simp] theorem und_mk (x : V) (b : Bool) : und (mk x b) = x := by cases b <;> rfl
@[simp] theorem side_mk (x : V) (b : Bool) : side (mk x b) = b := by cases b <;> rfl

theorem dcol_coherent (hc : Coherent c) : Coherent (dcol c) where
  diag p q := by simp [dcol, hc.diag (und p) (und q)]
  off_diag p q r h := by
    simp only [dcol, Prod.mk.injEq, Bool.xor_self] at h
    exact sum_ext (hc.off_diag _ _ _ h.1) (by simpa using h.2)
  swap p q p' q' h := by
    simp only [dcol, Prod.mk.injEq] at h ⊢
    exact ⟨hc.swap _ _ _ _ h.1, by rw [Bool.xor_comm, h.2, Bool.xor_comm]⟩
  count p q p' q' h i j := by
    simp only [dcol, Prod.mk.injEq] at h
    have key : ∀ p q : V ⊕ V, (univ.filter fun z => dcol c p z = i ∧ dcol c z q = j).card =
        if xor (side p) (side q) = xor i.2 j.2 then
          (univ.filter fun z => c (und p) z = i.1 ∧ c z (und q) = j.1).card else 0 := by
      intro p q
      split_ifs with hx
      · refine card_bij' (fun z _ => und z) (fun z _ => mk z (xor (side p) i.2)) ?_ ?_ ?_ ?_
        · intro z hz
          simp only [dcol, mem_filter, mem_univ, true_and, Prod.ext_iff] at hz ⊢
          exact ⟨hz.1.1, hz.2.1⟩
        · intro z hz
          simp only [dcol, mem_filter, mem_univ, true_and, Prod.ext_iff, und_mk, side_mk] at hz ⊢
          refine ⟨⟨hz.1, by simp⟩, hz.2, ?_⟩
          revert hx
          cases side p <;> cases side q <;> cases i.2 <;> cases j.2 <;> decide
        · intro z hz
          simp only [dcol, mem_filter, mem_univ, true_and, Prod.ext_iff] at hz
          refine sum_ext (by simp) ?_
          rw [side_mk, ← hz.1.2]; simp
        · intro z _; simp
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro z _ hz
        simp only [dcol, Prod.ext_iff] at hz
        apply hx
        rw [← hz.1.2, ← hz.2.2]
        cases side p <;> cases side q <;> cases side z <;> rfl
    have fin := (key p q).trans (Eq.trans
      (by rw [h.2, hc.count _ _ _ _ h.1]) (key p' q').symm)
    convert fin

theorem dcol_union {G : SimpleGraph V} (hU : Union c G) :
    Union (dcol c) G.bipartiteDoubleCover := by
  have key : ∀ p q : V ⊕ V, G.bipartiteDoubleCover.Adj p q ↔
      G.Adj (und p) (und q) ∧ xor (side p) (side q) = true := by
    rintro (p | p) (q | q) <;> simp [und, side]
  intro p q p' q' e
  simp only [dcol, Prod.mk.injEq] at e
  rw [key, key, hU _ _ _ _ e.1, e.2]

theorem IsUniform.cover {G : SimpleGraph V} (h : IsUniform G) :
    IsUniform G.bipartiteDoubleCover := by
  obtain ⟨ι, c, hc, hU⟩ := h
  exact ⟨ι × Bool, dcol c, dcol_coherent hc, dcol_union hU⟩

end Cfg
