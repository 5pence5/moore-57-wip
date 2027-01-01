import MolsParity.Defs

/-!
# Lemma 3.1: differences of quadratic residue vectors span everything
-/

namespace MolsParity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `0` if `x` is a nonzero square and `1` otherwise (only used for `x ≠ 0`). -/
def qr (x : F) : ZMod 2 := if quadraticChar F x = 1 then 0 else 1

theorem qr_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : qr (x * y) = qr x + qr y := by
  unfold qr
  rw [map_mul]
  rcases quadraticChar_dichotomy hx with h | h <;>
    rcases quadraticChar_dichotomy hy with h' | h' <;> rw [h, h'] <;> decide

theorem qr_eq_iff {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    qr x = qr y ↔ quadraticChar F x = quadraticChar F y := by
  unfold qr
  rcases quadraticChar_dichotomy hx with h | h <;>
    rcases quadraticChar_dichotomy hy with h' | h' <;> rw [h, h'] <;> decide

/-- The vector `s(a)` of the paper: entry `ij` is `0` if `a_j - a_i` is a square, else `1`. -/
def resVec {k : ℕ} (a : Fin k ↪ F) (p : Pairs k) : ZMod 2 := qr (a p.1.2 - a p.1.1)

/-- `χ(x(1 - x))` is not constant on `F \ {0, 1}` when `F` has odd order at least `5`. -/
theorem exists_residue_change (hF : ringChar F ≠ 2) (h5 : 5 ≤ Fintype.card F) :
    ∃ x c : F, x ≠ 0 ∧ x ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      quadraticChar F (x * (1 - x)) ≠ quadraticChar F (c * (1 - c)) := by
  by_contra hcon
  push Not at hcon
  have hJ := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
  rw [(quadraticChar_isQuadratic F).inv] at hJ
  let T : Finset F := (Finset.univ.erase 0).erase 1
  have hT : T.card = Fintype.card F - 2 := by
    rw [Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (by simp), Finset.card_univ]
    omega
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨c, hc⟩ := hTne
  have hc' : c ≠ 1 ∧ c ≠ 0 := by simpa [T] using hc
  have hsum : jacobiSum (quadraticChar F) (quadraticChar F)
      = ∑ x ∈ T, quadraticChar F (c * (1 - c)) := by
    unfold jacobiSum
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x ≠ 1 ∧ x ≠ 0 := by simpa [T] using hx
      rw [← map_mul]
      exact hcon x c hx'.2 hx'.1 hc'.2 hc'.1
    · intro x _ hx
      have : x = 1 ∨ x = 0 := by
        by_contra h; push Not at h; exact hx (by simp [T, h.1, h.2])
      rcases this with rfl | rfl <;> simp
  rw [hsum, Finset.sum_const, hT, nsmul_eq_mul] at hJ
  have hcc : c * (1 - c) ≠ 0 := mul_ne_zero hc'.2 (sub_ne_zero.2 hc'.1.symm)
  have hn : (3 : ℤ) ≤ ((Fintype.card F - 2 : ℕ) : ℤ) := by omega
  rcases quadraticChar_dichotomy hcc with h | h <;>
    rcases quadraticChar_dichotomy (neg_ne_zero.2 (one_ne_zero (α := F))) with h' | h' <;>
    rw [h, h'] at hJ <;> omega

/-- **Lemma 3.1**, in a slightly stronger form with the map `a₀` fixed. If `F` has odd order `q`
and `k ≤ q - 2`, the vectors `s(a) - s(a₀)`, over all injective `a`, span `F₂^(k choose 2)`. -/
theorem span_resVec {k : ℕ} (hF : ringChar F ≠ 2) (hk : k + 2 ≤ Fintype.card F)
    (a₀ : Fin k ↪ F) :
    Submodule.span (ZMod 2) (Set.range fun a : Fin k ↪ F => resVec a - resVec a₀) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have hconst : ∀ a : Fin k ↪ F, f (resVec a) = f (resVec a₀) := fun a => by
    have := hf (Submodule.subset_span ⟨a, rfl⟩)
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
  let c : Pairs k → ZMod 2 := fun p => f fun j => if p = j then 1 else 0
  have hfc : ∀ v, f v = ∑ p, v p * c p := fun v => LinearMap.pi_apply_eq_sum_univ f v
  obtain ⟨p₀, hp₀⟩ : ∃ p, c p ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (LinearMap.ext fun v => by simp [hfc, h])
  obtain ⟨⟨u, w⟩, huw⟩ := p₀
  have huw' : u < w := huw
  have hF5 : 5 ≤ Fintype.card F := by
    have := FiniteField.odd_card_of_char_ne_two hF
    have h1 := u.isLt; have h2 := w.isLt
    have : (u : ℕ) < w := huw'
    omega
  obtain ⟨x, y, hx0, hx1, hy0, hy1, hxy⟩ := exists_residue_change hF hF5
  have hxy' : x ≠ y := by rintro rfl; exact hxy rfl
  -- values for the other columns, away from `x, y, 0, 1`
  obtain ⟨g⟩ : Nonempty ({j : Fin k // j ∉ ({u, w} : Finset (Fin k))} ↪
      {z : F // z ∉ ({x, y, 0, 1} : Finset F)}) := by
    apply Function.Embedding.nonempty_of_card_le
    have h4 : ({x, y, 0, 1} : Finset F).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy', hx0, hx1]),
        Finset.card_insert_of_notMem (by simp [hy0, hy1]), Finset.card_pair zero_ne_one]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
      Finset.card_pair huw'.ne, Fintype.card_fin, h4]
    omega
  let b : F → F → Fin k → F := fun s t j =>
    if h : j ∈ ({u, w} : Finset (Fin k)) then (if j = u then s else t) else (g ⟨j, h⟩ : F)
  have hb : ∀ s t, s ∈ ({x, y} : Finset F) → t ∈ ({0, 1} : Finset F) →
      Function.Injective (b s t) := by
    intro s t hs ht i j hij
    have hg : ∀ z, (g z : F) ≠ s ∧ (g z : F) ≠ t := by
      intro z
      have := (g z).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this hs ht
      constructor <;> rintro h <;> grind
    have hst : s ≠ t := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
      grind
    simp only [b] at hij
    split_ifs at hij with h1 h2 h3 h4 h5 h6 h7
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton] at *
      grind
  have mx : x ∈ ({x, y} : Finset F) := by simp
  have my : y ∈ ({x, y} : Finset F) := by simp
  have m0 : (0 : F) ∈ ({0, 1} : Finset F) := by simp
  have m1 : (1 : F) ∈ ({0, 1} : Finset F) := by simp
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  have hS : f (resVec ⟨b x 0, hb x 0 mx m0⟩) + f (resVec ⟨b x 1, hb x 1 mx m1⟩)
      + f (resVec ⟨b y 0, hb y 0 my m0⟩) + f (resVec ⟨b y 1, hb y 1 my m1⟩) = 0 := by
    rw [hconst, hconst ⟨b x 1, _⟩, hconst ⟨b y 0, _⟩, hconst ⟨b y 1, _⟩, two, zero_add, two]
  simp only [hfc, ← Finset.sum_add_distrib, ← add_mul] at hS
  rw [Finset.sum_eq_single ⟨(u, w), huw⟩] at hS
  · have hS' := (mul_eq_zero.1 hS).resolve_right hp₀
    have bu : ∀ s t, b s t u = s := fun s t => by simp [b]
    have bw : ∀ s t, b s t w = t := fun s t => by simp [b, huw'.ne']
    simp only [resVec, Function.Embedding.coeFn_mk, bu, bw] at hS'
    have n1 : (0 : F) - x ≠ 0 := by simpa using hx0
    have n2 : (0 : F) - y ≠ 0 := by simpa using hy0
    have n3 : (1 : F) - x ≠ 0 := sub_ne_zero.2 hx1.symm
    have n4 : (1 : F) - y ≠ 0 := sub_ne_zero.2 hy1.symm
    rw [← qr_mul n1 n3, add_assoc, ← qr_mul n2 n4] at hS'
    have hS2 : qr ((0 - x) * (1 - x)) = qr ((0 - y) * (1 - y)) := by
      have : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact this _ _ hS'
    rw [qr_eq_iff (mul_ne_zero n1 n3) (mul_ne_zero n2 n4)] at hS2
    have e1 : ∀ z : F, (0 - z) * (1 - z) = (-1) * (z * (1 - z)) := fun z => by ring
    rw [e1, e1, map_mul, map_mul (quadraticChar F) (-1) (y * (1 - y))] at hS2
    have hm : quadraticChar F (-1) ≠ 0 := by
      rw [Ne, quadraticChar_eq_zero_iff]; exact neg_ne_zero.2 one_ne_zero
    exact hxy (mul_left_cancel₀ hm hS2)
  · rintro ⟨⟨i, j⟩, hij⟩ - hne'
    have hij' : i < j := hij
    have hne2 : ¬(i = u ∧ j = w) := by
      rintro ⟨rfl, rfl⟩; exact hne' rfl
    apply mul_eq_zero_of_left
    simp only [resVec, Function.Embedding.coeFn_mk]
    have key : (∀ s t t', b s t j - b s t i = b s t' j - b s t' i) ∨
        (∀ s s' t, b s t j - b s t i = b s' t j - b s' t i) := by
      simp only [b, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : i = u
      · left; intro s t t'
        have h2 : j ≠ w := fun h => hne2 ⟨h1, h⟩
        have h3 : j ≠ u := by rintro rfl; exact hij'.ne h1
        simp [h1, h2, h3]
      · by_cases h2 : j = u
        · left; intro s t t'
          have h3 : i ≠ w := by rintro rfl; rw [h2] at hij'; exact absurd hij' huw'.asymm
          simp [h1, h2, h3]
        · right; intro s s' t; simp [h1, h2]
    rcases key with h | h
    · rw [h x 0 1, h y 0 1, two, zero_add, two]
    · rw [h x y 0, h x y 1]
      have : ∀ a b : ZMod 2, a + b + a + b = 0 := by decide
      exact this _ _
  · intro h; exact absurd (Finset.mem_univ _) h

end MolsParity
