import MetricDimension.Ternary

/-! The strategy for the addition table of `(ZMod 3)^(k+2)`. It finds the target within three rounds. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension
lemma mem_cls {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Y P : Finset V} {u v : V} : u ∈ cls G Y P v ↔ u ∈ Y ∧ ∀ p ∈ P, G.dist u p = G.dist v p := by
  simp [cls]

namespace Ternary

variable {k m : ℕ}

lemma neg_twoG (x : G3 k) : -(x + x) = x := Prod.ext (neg_two _) (Prod.ext (neg_two _) (neg_twoW _))

lemma threeG (x : G3 k) : x + x + x = 0 := Prod.ext (three _) (Prod.ext (three _) (threeW _))

/-- The probes on the diagonal. -/
def diag (a : ZMod 3) : Finset (G3 k × G3 k) := (univ.filter fun y : G3 k => y.1 ≠ a).image fun y => (y, y)

lemma card_diag (a : ZMod 3) : (diag (k := k) a).card ≤ 2 * 3 ^ (k + 1) := by
  refine card_image_le.trans ?_
  have : (univ.filter fun y : G3 k => y.1 ≠ a) = (univ.erase a) ×ˢ univ := by
    ext y; simp
  rw [this, card_product]
  simp [ZMod.card, pow_succ]
  omega

lemma near_diag (y : G3 k) (X : G3 k × G3 k) : near (y, y) X ↔ ∃ i, crd X i = y := by
  have : ∀ i, crd (y, y) i = y := fun i => by
    fin_cases i
    · rfl
    · rfl
    · exact neg_twoG y
  simp only [near, this]

/-- The places with all coordinates in a line `x, x + d, x - d` of the group. -/
def Flat (x d : G3 k) (X : G3 k × G3 k) : Prop := ∀ i, crd X i = x ∨ crd X i = x + d ∨ crd X i = x - d

lemma exists_equiv {d : G3 k} (hd : d ≠ 0) : ∃ ψ : G3 k ≃ₗ[ZMod 3] G3 k, ψ (0, 1, 0) = d := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have e0 : ((0, 1, 0) : G3 k) ≠ 0 := fun e => by
    have := congrArg (fun z : G3 k => z.2.1) e; simp at this
  let f := (LinearEquiv.toSpanNonzeroSingleton (ZMod 3) (G3 k) _ e0).symm.trans
    (LinearEquiv.toSpanNonzeroSingleton (ZMod 3) (G3 k) _ hd)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_⟩
  have h1 := hg ⟨(0, 1, 0), Submodule.mem_span_singleton_self _⟩
  rw [← h1]
  have h2 : (LinearEquiv.toSpanNonzeroSingleton (ZMod 3) (G3 k) _ e0) 1
      = ⟨(0, 1, 0), Submodule.mem_span_singleton_self _⟩ :=
    Subtype.ext (by simp [LinearEquiv.toSpanNonzeroSingleton_apply])
  simp only [f, LinearEquiv.trans_apply]
  rw [← h2, LinearEquiv.symm_apply_apply]
  simp [LinearEquiv.toSpanNonzeroSingleton_apply]

/-- A target on one of the nine lines of a small table is found in one round. -/
lemma win_last (hm : 2 * 3 ^ (k + 1) + 2 ≤ m) {x d : G3 k} (hd : d ≠ 0) {Y : Finset (G3 k × G3 k)}
    (hY : ∀ X ∈ Y, ∃ i, crd X i = x ∨ crd X i = x + d ∨ crd X i = x - d) : Win (tab (G3 k)) m Y := by
  classical
  obtain ⟨S, cS, hS⟩ := last k
  obtain ⟨ψ, hψ⟩ := exists_equiv hd
  let g : G3 k × G3 k → G3 k × G3 k := fun X => (x + ψ X.1, x + ψ X.2)
  have cg : ∀ X i, crd (g X) i = x + ψ (crd X i) := fun X i => by
    fin_cases i
    · rfl
    · rfl
    · change -(x + ψ X.1 + (x + ψ X.2)) = x + ψ (-(X.1 + X.2))
      rw [map_neg, map_add]
      nth_rw 3 [← neg_twoG x]
      abel
  have ginj : ∀ X Z, g X = g Z ↔ X = Z := fun X Z =>
    ⟨fun e => Prod.ext (ψ.injective (add_left_cancel (Prod.mk.inj e).1))
      (ψ.injective (add_left_cancel (Prod.mk.inj e).2)), fun e => by rw [e]⟩
  have gn : ∀ p X, near (g p) (g X) ↔ near p X := fun p X => by
    simp only [near, cg, add_right_inj, ψ.injective.eq_iff]
  have gs : ∀ X, ∃ Z, g Z = X := fun X =>
    ⟨(ψ.symm (X.1 - x), ψ.symm (X.2 - x)), by simp [g]⟩
  refine .probe Y (S.image g) ((card_image_le.trans cS).trans hm) fun v hv hc => ?_
  refine absurd hc (not_lt.mpr (Finset.card_le_one.mpr ?_))
  have on : ∀ Z, g Z ∈ Y → ∃ i a, crd Z i = (0, a, 0) := fun Z hZ => by
    have sc : ∀ a : ZMod 3, ψ (0, a, 0) = a • d := fun a => by
      rw [← hψ, ← map_smul]; congr 1; simp
    obtain ⟨i, hi⟩ := hY _ hZ
    rw [cg] at hi
    rcases hi with h | h | h
    · exact ⟨i, 0, ψ.injective (by rw [sc, zero_smul]; simpa using h)⟩
    · exact ⟨i, 1, ψ.injective (by rw [sc, one_smul]; exact add_left_cancel h)⟩
    · refine ⟨i, -1, ψ.injective ?_⟩
      rw [sc, neg_smul, one_smul]
      rw [sub_eq_add_neg] at h; exact add_left_cancel h
  have all : ∀ X ∈ cls (tab (G3 k)) Y (S.image g) v, X = v := fun X hX => by
    obtain ⟨hXY, h⟩ := mem_cls.mp hX
    obtain ⟨X, rfl⟩ := gs X
    obtain ⟨v, rfl⟩ := gs v
    refine congrArg g (hS X v (on X hXY) (on v hv) fun p hp => ?_)
    have := same (h (g p) (mem_image_of_mem g hp))
    rwa [ginj, ginj, gn, gn] at this
  exact fun a ha b hb => (all a ha).trans (all b hb).symm

lemma good_flat (hm : 2 * 3 ^ (k + 1) + 2 ≤ m) {x d : G3 k} {A : Finset (G3 k × G3 k)}
    (hA : ∀ X ∈ A, Flat x d X) : Good (tab (G3 k)) m A := by
  by_cases hd : d = 0
  · refine good_sub (v := (x, x)) fun X hX => ?_
    have := hA X hX
    simp only [Flat, hd, add_zero, sub_zero, or_self] at this
    exact Prod.ext (this 0) (this 1)
  · intro _
    refine win_last hm (x := x) hd fun X hX => ?_
    obtain ⟨a, ha, i, hi⟩ := cl_crd hX
    exact ⟨i, by rw [hi]; exact hA a ha i⟩

/-- The answers of the diagonal probes give the three coordinates, up to order, unless all of them are
in the class that is not probed. -/
lemma diag_flat (a : ZMod 3) {X Z : G3 k × G3 k} (hX : ¬ ∀ i, (crd X i).1 = a)
    (h : ∀ y : G3 k, y.1 ≠ a → ((∃ i, crd Z i = y) ↔ ∃ i, crd X i = y)) :
    Flat (crd X 0) (crd X 1 - crd X 0) Z := by
  have third : ∀ (X : G3 k × G3 k) (i j : Fin 3), i ≠ j → ∃ l, l ≠ i ∧ l ≠ j ∧
      crd X l = -(crd X i + crd X j) := by
    intro X i j ij
    have s := crd_sum X
    have s0 : crd X 0 = -(crd X 1 + crd X 2) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact s)
    have s1 : crd X 1 = -(crd X 0 + crd X 2) :=
      eq_neg_of_add_eq_zero_left (by rw [← s]; abel)
    have s2 : crd X 2 = -(crd X 0 + crd X 1) := rfl
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at ij <;>
      first
        | exact ⟨0, by decide, by decide, s0⟩
        | exact ⟨1, by decide, by decide, s1⟩
        | exact ⟨2, by decide, by decide, s2⟩
        | exact ⟨0, by decide, by decide, by rw [add_comm]; exact s0⟩
        | exact ⟨1, by decide, by decide, by rw [add_comm]; exact s1⟩
        | exact ⟨2, by decide, by decide, by rw [add_comm]; exact s2⟩
  have mem : ∀ i, ∃ j, crd X j = crd Z i := by
    intro i
    by_cases hi : (crd Z i).1 = a
    · obtain ⟨j, hj⟩ : ∃ j, (crd Z j).1 ≠ a := by
        by_contra q
        push Not at q
        refine hX fun l => ?_
        by_contra r
        obtain ⟨j, hj⟩ := (h _ r).mpr ⟨l, rfl⟩
        exact r (by rw [← hj]; exact q j)
      have ij : i ≠ j := fun e => hj (e ▸ hi)
      obtain ⟨l, _, _, hl⟩ := third Z i j ij
      have hl1 : (crd Z l).1 = -(a + (crd Z j).1) := by rw [hl, ← hi]; rfl
      have small : ∀ a b : ZMod 3, b ≠ a → -(a + b) ≠ a ∧ -(a + b) ≠ b := by decide
      obtain ⟨n1, n2⟩ := small a _ hj
      obtain ⟨u, hu⟩ := (h _ hj).mp ⟨j, rfl⟩
      obtain ⟨v, hv⟩ := (h _ (by rw [hl1]; exact n1)).mp ⟨l, rfl⟩
      have uv : u ≠ v := fun e => n2 (by rw [← hl1, ← hu, ← hv, e])
      obtain ⟨t, _, _, ht⟩ := third X u v uv
      refine ⟨t, ?_⟩
      rw [ht, hu, hv, hl]; abel
    · exact (h _ hi).mp ⟨i, rfl⟩
  intro i
  obtain ⟨j, hj⟩ := mem i
  rw [← hj]
  have s2 : crd X 2 = crd X 0 - (crd X 1 - crd X 0) := by
    change -(crd X 0 + crd X 1) = _
    have := threeG (crd X 0)
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]; abel
  fin_cases j
  · exact .inl rfl
  · exact .inr (.inl (by simp))
  · exact .inr (.inr s2)

lemma cls_diag {a : ZMod 3} {Y : Finset (G3 k × G3 k)} {X Z : G3 k × G3 k}
    (h : Z ∈ cls (tab (G3 k)) Y (diag a) X) (y : G3 k) (hy : y.1 ≠ a) :
    (∃ i, crd Z i = y) ↔ ∃ i, crd X i = y := by
  have := (same ((mem_cls.mp h).2 (y, y) (mem_image.mpr ⟨y, by simp [hy], rfl⟩))).2
  rwa [near_diag, near_diag] at this

lemma good_diag (hm : 2 * 3 ^ (k + 1) + 2 ≤ m) {a : ZMod 3} {Y : Finset (G3 k × G3 k)} {X : G3 k × G3 k}
    (hX : ¬ ∀ i, (crd X i).1 = a) : Good (tab (G3 k)) m (cls (tab (G3 k)) Y (diag a) X) :=
  good_flat hm fun _ hZ => diag_flat a hX (cls_diag hZ)

/-- **Theorem.** In the addition table of `(ZMod 3)^(k+2)`, of order `n = 3^(k+2)`, the target can
always be found with `2 n / 3 + 2` probes in each round. -/
theorem ternary_win (k : ℕ) : 2 * 3 ^ (k + 1) + 2 ∈ probeNumbers (tab (G3 k)) := by
  refine .probe univ (diag 0) ((card_diag 0).trans (by omega)) fun X _ hc => ?_
  by_cases hX : ∀ i, (crd X i).1 = 0
  · refine .probe _ (diag 1) ((card_diag 1).trans (by omega)) fun Z hZ hc' => ?_
    refine good_diag le_rfl (fun q => ?_) hc'
    obtain ⟨W, hW, i, hi⟩ := cl_crd hZ
    have W0 : (crd W i).1 = 0 := by
      by_contra r
      obtain ⟨j, hj⟩ := (cls_diag hW _ r).mp ⟨i, rfl⟩
      exact r (by rw [← hj]; exact hX j)
    have := q i
    rw [hi, W0] at this
    exact absurd this (by decide)
  · exact good_diag le_rfl hX hc

/-- The localization number of this table of order `n` is between `2 n / 3` and `2 n / 3 + 2`. -/
theorem ternary_bounds (k : ℕ) {m : ℕ} (h : IsLeast (probeNumbers (tab (G3 k))) m) :
    2 * 3 ^ (k + 1) ≤ m ∧ m ≤ 2 * 3 ^ (k + 1) + 2 := by
  refine ⟨?_, h.2 (ternary_win k)⟩
  have := latin_two_thirds isLatin h.1
  have c : Fintype.card (G3 k) = 3 * 3 ^ (k + 1) := by simp [G3, ZMod.card, pow_succ]; ring
  rw [c] at this
  omega

end Ternary
end MetricDimension
