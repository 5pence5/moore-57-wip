/-
The inside matchings are given by explicit polynomials in the slopes, so that all token classes
are different. The two rounds of transfers turn the inside pairs into the pairs of the deleted classes.
-/
import Every.Choose

open Finset
set_option linter.unusedSectionVars false

namespace Every

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] {u : ℕ} [NeZero u]

local notation "κ" => algebraMap (ZMod p) K

abbrev T6 (K : Type) := Fin 6 → K

variable (s : Fin (u + 1) → K) (ta : K)

/-- The `x`-part of the matching between branches `i` and `j`. -/
def gg (i j : Fin (u + 1)) (x : ZMod p) : T6 K := (s j - s i) • ![0, 0, 0, 0, κ x, 0]

/-- The `y`-part of the matching between branches `i` and `j`. -/
def hh (i j : Fin (u + 1)) (y : ZMod p) : T6 K :=
  (s j - s i) • ![s j + s i, s j ^ 2 + s j * s i + s i ^ 2, s i * s j, s i * s j * (s j + s i), 0, κ y]

/-- The deleted classes. -/
def zz (l : Fin u) : T6 K := ![0, 0, 0, 0, s l.castSucc, ta]

def rot (x : ZMod p) (l : Fin u) : Fin u := l + Fin.ofNat u x.val

/-- Round 1 and round 2 tokens, divided by `s j - s i`. -/
def nt (i j m : Fin (u + 1)) (a b : K) : T6 K :=
  ![s i + s j, s i ^ 2 + s i * s j + s j ^ 2, s m * (s i + s j - s m),
    s m * (s i ^ 2 + s i * s j + s j ^ 2 - s m ^ 2), a, b]

theorem gg_self (i) (x : ZMod p) : gg s i i x = 0 := by simp [gg]
theorem hh_self (i) (x : ZMod p) : hh s i i x = 0 := by simp [hh]
theorem gg_neg (i j) (x : ZMod p) : gg s j i x = - gg s i j x := by
  ext k; fin_cases k <;> simp [gg]
  ring
theorem hh_neg (i j) (x : ZMod p) : hh s j i x = - hh s i j x := by
  ext k; fin_cases k <;> simp [hh] <;> ring

theorem tok1 (i j m) (x y : ZMod p) :
    gg s i m x + gg s m j x + (hh s i m y + hh s m j y) = (s j - s i) • nt s i j m (κ x) (κ y) := by
  ext k; fin_cases k <;> simp [gg, hh, nt] <;> ring

theorem tok2 (i j m) (l : Fin u) (y : ZMod p) :
    hh s i m y + hh s m j y + (s j - s i) • zz s ta l =
      (s j - s i) • nt s i j m (s l.castSucc) (κ y + ta) := by
  ext k; fin_cases k <;> simp [hh, nt, zz] <;> ring

variable {s}

theorem nt_inj (hs : Function.Injective s) {i j m i' j' m' : Fin (u + 1)} {a b a' b' : K}
    (hij : i < j) (hij' : i' < j') (hm : m ≠ i) (hm' : m' ≠ i')
    (h : nt s i j m a b = nt s i' j' m' a' b') : i = i' ∧ j = j' ∧ m = m' ∧ a = a' ∧ b = b' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  simp [nt] at h0 h1 h2 h3 h4 h5
  have e2 : s i * s j = s i' * s j' := by
    linear_combination (s i + s j + s i' + s j') * h0 - h1
  have f1 : (s i - s i') * (s i - s j') = 0 := by linear_combination s i * h0 - e2
  have hi : i = i' := by
    rcases mul_eq_zero.1 f1 with f | f
    · exact hs (sub_eq_zero.1 f)
    · have e : i = j' := hs (sub_eq_zero.1 f)
      have e' : j = i' := hs (by rw [e] at h0; linear_combination h0)
      subst e e'; exact absurd hij hij'.asymm
  subst hi
  have hj : j = j' := hs (by linear_combination h0)
  subst hj
  refine ⟨rfl, rfl, ?_, h4, h5⟩
  have f2 : (s m - s m') * (s i + s j - s m - s m') = 0 := by linear_combination h2
  rcases mul_eq_zero.1 f2 with f | f
  · exact hs (sub_eq_zero.1 f)
  by_contra hne
  have hd : s m - s m' ≠ 0 := fun h => hne (hs (sub_eq_zero.1 h))
  have f3 : (s m - s m') * (s i ^ 2 + s i * s j + s j ^ 2 - s m ^ 2 - s m * s m' - s m' ^ 2) = 0 := by
    linear_combination h3
  have f4 := (mul_eq_zero.1 f3).resolve_left hd
  have f5 : (s m - s i) * (s m - s j) = 0 := by
    linear_combination (s i + s j + s m') * f - f4
  rcases mul_eq_zero.1 f5 with g | g
  · exact hm (hs (sub_eq_zero.1 g))
  · exact hm' (hs (by linear_combination -f - g))

theorem rot_inj (hp : p ≤ u) {x y : ZMod p} {l : Fin u} (h : rot x l = rot y l) : x = y := by
  have h1 := add_left_cancel h
  have h2 := congrArg Fin.val h1
  simp only [Fin.ofNat] at h2
  rw [Nat.mod_eq_of_lt ((ZMod.val_lt x).trans_le hp), Nat.mod_eq_of_lt ((ZMod.val_lt y).trans_le hp)] at h2
  exact ZMod.val_injective p h2

/-! ### The transfers -/

/-- Pair of branches, the index of `m`, the round, the line. -/
abbrev Th (p u : ℕ) := {q : Fin (u + 1) × Fin (u + 1) // q.1 < q.2} × Fin u × Bool × ZMod p

variable (s) in
def GG (i j : Fin (u + 1)) (l : Fin u) (x : ZMod p) : T6 K := gg s i (i.succAbove l) x + gg s (i.succAbove l) j x
variable (s) in
def HH (i j : Fin (u + 1)) (l : Fin u) (y : ZMod p) : T6 K := hh s i (i.succAbove l) y + hh s (i.succAbove l) j y
variable (s) in
def WW (i j : Fin (u + 1)) (l : Fin u) (x : ZMod p) : T6 K := (s j - s i) • zz s ta (rot x l)

variable (s) in
def par (θ : Th p u) : Par p (T6 K) (Fin (u + 1)) :=
  let i := θ.1.1.1
  let j := θ.1.1.2
  if θ.2.2.1 then ⟨i, j, true, θ.2.2.2, fun x => HH s i j θ.2.1 θ.2.2.2 + WW s ta i j θ.2.1 x,
    -HH s i j θ.2.1 θ.2.2.2⟩
  else ⟨i, j, false, θ.2.2.2, fun y => GG s i j θ.2.1 θ.2.2.2 + HH s i j θ.2.1 y,
    WW s ta i j θ.2.1 θ.2.2.2 - GG s i j θ.2.1 θ.2.2.2⟩

theorem par_i (θ : Th p u) : (par s ta θ).i = θ.1.1.1 := by unfold par; split <;> rfl
theorem par_j (θ : Th p u) : (par s ta θ).j = θ.1.1.2 := by unfold par; split <;> rfl

/-- The token classes. -/
theorem par_tok (hs : Function.Injective s) (θ : Th p u) (c : ZMod p) :
    (par s ta θ).r s • (par s ta θ).d c = -(nt s θ.1.1.1 θ.1.1.2 (θ.1.1.1.succAbove θ.2.1)
      (if θ.2.2.1 then s (rot c θ.2.1).castSucc else κ θ.2.2.2)
      (if θ.2.2.1 then κ θ.2.2.2 + ta else κ c)) := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, l, e, x⟩ := θ
  have h0 : s i - s j ≠ 0 := fun h => (ne_of_lt hij) (hs (sub_eq_zero.1 h))
  have key : ∀ v : T6 K, (s i - s j)⁻¹ • ((s j - s i) • v) = -v := by
    intro v
    rw [smul_smul, show (s i - s j)⁻¹ * (s j - s i) = -1 by field_simp; ring, neg_one_smul]
  cases e
  · simp only [Par.r, par, Bool.false_eq_true, ite_false, GG, HH, tok1, key]
  · simp only [Par.r, par, ite_true, HH, WW, tok2, key]

theorem par_tk (hs : Function.Injective s) (hp : p ≤ u) (ht : ∀ a b : ZMod p, κ a ≠ κ b + ta)
    (θ θ' : Th p u) (c c' : ZMod p)
    (h : (par s ta θ).r s • (par s ta θ).d c = (par s ta θ').r s • (par s ta θ').d c') :
    θ = θ' ∧ c = c' := by
  rw [par_tok ta hs, par_tok ta hs, neg_inj] at h
  obtain ⟨⟨⟨i, j⟩, hij⟩, l, e, x⟩ := θ
  obtain ⟨⟨⟨i', j'⟩, hij'⟩, l', e', x'⟩ := θ'
  obtain ⟨h1, h2, h3, h4, h5⟩ := nt_inj hs hij hij' (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) h
  simp only at h1 h2 h3 h4 h5
  subst h1 h2
  obtain rfl := Fin.succAbove_right_injective h3
  cases e <;> cases e' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h4 h5
  · rw [kinj h4, kinj h5]; simp
  · exact absurd h5 (ht _ _)
  · exact absurd h5.symm (ht _ _)
  · rw [kinj (add_right_cancel h5), rot_inj hp (Fin.castSucc_injective _ (hs h4))]; simp

/-- No token class is a deleted class. -/
theorem par_zz (hs : Function.Injective s) (θ : Th p u) (c : ZMod p) (l : Fin u) :
    zz s ta l ≠ -((par s ta θ).r s • (par s ta θ).d c) := by
  rw [par_tok ta hs, neg_neg]
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [nt, zz] at h0 h1
  have h2 : s θ.1.1.1 * s θ.1.1.1 = 0 := by
    linear_combination s θ.1.1.2 * h0 - h1
  have h3 : s θ.1.1.1 = 0 := mul_self_eq_zero.1 h2
  exact (ne_of_lt θ.1.2) (hs (by rw [h3]; rw [h3] at h0; linear_combination h0))

end Every
