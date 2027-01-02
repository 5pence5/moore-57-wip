import ExtremalCovers.Arith

/-! Integer squares of the roots of `F_m` are impossible for `m ≥ 5`. -/

open Real

namespace ExtremalCovers

/-- reduced denominator of `t / q` -/
def den (q t : ℕ) : ℕ := q / Nat.gcd t q

/-- the angle `φ` sits in the `i`-th window -/
def Loc (q n i : ℕ) (φ : ℝ) : Prop :=
  i * π / n - π / (2 * n * q) < φ ∧ φ < i * π / n

/-- if the located angle is exactly `π/g`, then `g i - n` is a small positive integer -/
lemma loc_exact {q n i g : ℕ} (hq : 0 < q) (hn : 0 < n) (hg : 0 < g) (h : Loc q n i (π / g)) :
    n < g * i ∧ 2 * q * (g * i) < 2 * q * n + g := by
  obtain ⟨h1, h2⟩ := h
  have hpi := pi_pos
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have g0 : (0 : ℝ) < g := by exact_mod_cast hg
  constructor
  · rw [div_lt_div_iff₀ g0 n0] at h2
    have : (n : ℝ) < g * i := by nlinarith
    exact_mod_cast this
  · have e : i * π / n - π / (2 * n * q) = π * ((2 * q * i - 1) / (2 * n * q)) := by field_simp
    rw [e, div_eq_mul_one_div π (g : ℝ)] at h1
    have h1 := lt_of_mul_lt_mul_left h1 hpi.le
    rw [div_lt_div_iff₀ (by positivity) g0] at h1
    have : (2 : ℝ) * q * (g * i) < 2 * q * n + g := by linarith
    exact_mod_cast this

lemma angle_of_cos {φ b : ℝ} (h0 : 0 < φ) (h1 : φ < π / 2) (hb0 : 0 ≤ b) (hb : b ≤ π)
    (h : cos (2 * φ) = cos b) : φ = b / 2 := by
  have := injOn_cos ⟨by linarith, by linarith⟩ ⟨hb0, hb⟩ h
  linarith

section
variable {q n : ℕ} {φ : ℕ → ℝ} {t : ℕ → ℕ}

/-- an integer value of `a = t/q` pins the angle -/
lemma int_val (hq : 2 ≤ q) {i : ℕ} (hn : 0 < n) (h0 : 0 < φ i) (h1 : φ i < π / 2)
    (hl : Loc q n i (φ i)) (ht : (t i : ℝ) = q * (2 + 2 * cos (2 * φ i))) {b : ℕ} (hb : t i = q * b) :
    q = 2 ∧ 6 * i = n + 1 := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpi := pi_pos
  rw [hb] at ht
  push_cast at ht
  have hab : (b : ℝ) = 2 + 2 * cos (2 * φ i) := mul_left_cancel₀ q0.ne' ht
  have c1 : cos (2 * φ i) < 1 := by
    rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have c2 : -1 < cos (2 * φ i) := by
    rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl (by linarith)
  have b1 : 0 < b := by have : (0 : ℝ) < b := by linarith
                        exact_mod_cast this
  have b2 : b < 4 := by have : (b : ℝ) < 4 := by linarith
                        exact_mod_cast this
  interval_cases b
  · have : φ i = (2 * (π / 3)) / 2 := by
      apply angle_of_cos h0 h1 (by positivity) (by linarith)
      rw [cos_two_mul (π / 3), cos_pi_div_three]; push_cast at hab; linarith
    rw [show (2 * (π / 3)) / 2 = π / (3 : ℕ) by push_cast; ring] at this
    rw [this] at hl
    obtain ⟨a, b⟩ := loc_exact (by omega) hn (by norm_num) hl
    exfalso; nlinarith
  · have : φ i = (π / 2) / 2 := by
      apply angle_of_cos h0 h1 (by positivity) (by linarith)
      rw [cos_pi_div_two]; push_cast at hab; linarith
    rw [show (π / 2) / 2 = π / (4 : ℕ) by push_cast; ring] at this
    rw [this] at hl
    obtain ⟨a, b⟩ := loc_exact (by omega) hn (by norm_num) hl
    exfalso; nlinarith
  · have : φ i = (π / 3) / 2 := by
      apply angle_of_cos h0 h1 (by positivity) (by linarith)
      rw [cos_pi_div_three]; push_cast at hab; linarith
    rw [show (π / 3) / 2 = π / (6 : ℕ) by push_cast; ring] at this
    rw [this] at hl
    obtain ⟨a, b⟩ := loc_exact (by omega) hn (by norm_num) hl
    have : q < 3 := by nlinarith
    have hq2 : q = 2 := by omega
    subst hq2
    exact ⟨rfl, by omega⟩

/-- an angle close to a limit with integer value forces that value -/
lemma near_int (hq : 2 ≤ q) {i : ℕ} (hn : 7 ≤ n) (hl : Loc q n i (φ i))
    (ht : (t i : ℝ) = q * (2 + 2 * cos (2 * φ i))) {b : ℕ}
    (hb : (b : ℝ) = 2 + 2 * cos (2 * (i * π / n))) : t i = q * b := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have n0 : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := abs_cos_sub_cos_le (2 * φ i) (2 * (i * π / n))
  have hd : |2 * φ i - 2 * (i * π / n)| ≤ 2 * (π / (2 * n * q)) := by
    rw [abs_le]; constructor <;> linarith [hl.1, hl.2, (by positivity : 0 < π / (2 * n * q))]
  have he : (t i : ℝ) - q * b = 2 * q * (cos (2 * φ i) - cos (2 * (i * π / n))) := by rw [ht, hb]; ring
  have hf : |(t i : ℝ) - q * b| < 1 := by
    rw [he, abs_mul, abs_of_pos (by positivity)]
    calc 2 * q * |cos (2 * φ i) - cos (2 * (i * π / n))| ≤ 2 * q * (2 * (π / (2 * n * q))) := by
          gcongr; exact hc.trans hd
      _ = 2 * π / n := by field_simp
      _ < 1 := by rw [div_lt_one (by linarith)]; linarith [pi_lt_d2]
  have : |((t i : ℤ) - (q * b : ℕ) : ℤ)| < 1 := by
    have : ((|((t i : ℤ) - (q * b : ℕ) : ℤ)| : ℤ) : ℝ) < 1 := by push_cast; exact hf
    exact_mod_cast this
  have := Int.abs_lt_one_iff.1 this
  omega

lemma den_spec (hq : 0 < q) (t : ℕ) : ∃ g b : ℕ, 0 < g ∧ t = g * b ∧ q = g * den q t ∧
    Nat.Coprime b (den q t) ∧ 0 < den q t := by
  refine ⟨Nat.gcd t q, t / Nat.gcd t q, Nat.gcd_pos_of_pos_right _ hq, ?_, ?_, ?_, ?_⟩
  · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  · exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hq)
  · exact Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hq)

/-- doubling the angle: `t_j/q` is very close to `(t_i/q - 2)^2` -/
lemma doubling (hq : 2 ≤ q) (hn : 10 ≤ n) {i j : ℕ} (hij : j = 2 * i ∨ j + 2 * i = n)
    (hli : Loc q n i (φ i)) (hlj : Loc q n j (φ j)) :
    |(2 + 2 * cos (2 * φ j)) - (2 * cos (2 * φ i)) ^ 2| < (1.9 : ℝ) / (q : ℝ) := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have n0 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < π / (2 * n * q) := by positivity
  have e : (2 + 2 * cos (2 * φ j)) - (2 * cos (2 * φ i)) ^ 2
      = 2 * (cos (2 * φ j) - cos (4 * φ i)) := by
    rw [show 4 * φ i = 2 * (2 * φ i) by ring, cos_two_mul (2 * φ i)]; ring
  have hlast : 2 * (6 * (π / (2 * n * q))) < (1.9 : ℝ) / (q : ℝ) := by
    rw [show 2 * (6 * (π / (2 * n * q))) = (6 * π / n) / q by field_simp]
    apply div_lt_div_of_pos_right _ q0
    rw [div_lt_iff₀ (by linarith)]; linarith [pi_lt_d2]
  obtain ⟨i1, i2⟩ := hli
  obtain ⟨j1, j2⟩ := hlj
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hlast
  rcases hij with h | h
  · refine (abs_cos_sub_cos_le _ _).trans ?_
    have : (j : ℝ) * π / n = 2 * (i * π / n) := by rw [h]; push_cast; ring
    rw [this] at j1 j2
    rw [abs_le]; constructor <;> linarith
  · rw [← cos_two_pi_sub (4 * φ i)]
    refine (abs_cos_sub_cos_le _ _).trans ?_
    have : (j : ℝ) * π / n = π - 2 * (i * π / n) := by
      have h' : (j : ℝ) = n - 2 * i := by rw [← h]; push_cast; ring
      rw [h']; field_simp
    rw [this] at j1 j2
    rw [abs_le]; constructor <;> linarith

/-- the core contradiction for `n = m + 1 ≥ 8` -/
theorem core (hq : 2 ≤ q) (hn : n = 8 ∨ n = 9 ∨ 10 ≤ n)
    (hφ0 : ∀ i, 1 ≤ i → 2 * i < n → 0 < φ i) (hφ1 : ∀ i, 1 ≤ i → 2 * i < n → φ i < π / 2)
    (hl : ∀ i, 1 ≤ i → 2 * i < n → Loc q n i (φ i))
    (ht : ∀ i, 1 ≤ i → 2 * i < n → (t i : ℝ) = q * (2 + 2 * cos (2 * φ i)))
    (hc : ∀ i j, 1 ≤ i → 2 * i < n → 1 ≤ j → 2 * j < n → i ≠ j →
      Nat.Coprime (den q (t i)) (den q (t j))) : False := by
  have hpi := pi_pos
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hiv : ∀ i, 1 ≤ i → 2 * i < n → ∀ b, t i = q * b → q = 2 ∧ 6 * i = n + 1 := fun i a b c d =>
    int_val hq (by omega) (hφ0 i a b) (hφ1 i a b) (hl i a b) (ht i a b) d
  have h3 : ∀ i, n ≠ 3 * i := by
    intro i h
    have a : 1 ≤ i := by omega
    have b : 2 * i < n := by omega
    have := hiv i a b 1 (near_int hq (by omega) (hl i a b) (ht i a b) (by
      rw [h]; push_cast
      rw [show (2 : ℝ) * (i * π / (3 * i)) = 2 * (π / 3) by
        have : (i : ℝ) ≠ 0 := by positivity
        field_simp, cos_two_mul, cos_pi_div_three]; norm_num))
    omega
  have h4 : ∀ i, n ≠ 4 * i := by
    intro i h
    have a : 1 ≤ i := by omega
    have b : 2 * i < n := by omega
    have := hiv i a b 2 (near_int hq (by omega) (hl i a b) (ht i a b) (by
      rw [h]; push_cast
      rw [show (2 : ℝ) * (i * π / (4 * i)) = π / 2 by
        have : (i : ℝ) ≠ 0 := by positivity
        field_simp; norm_num, cos_pi_div_two]; norm_num))
    omega
  have hn10 : 10 ≤ n := by
    rcases hn with h | h | h
    · exact absurd h (by have := h4 2; omega)
    · exact absurd h (by have := h3 3; omega)
    · exact h
  have hden1 : ∀ i, 1 ≤ i → 2 * i < n → den q (t i) = 1 → q = 2 ∧ 6 * i = n + 1 := by
    intro i a b h
    obtain ⟨g, b', hg, e1, e2, -, -⟩ := den_spec (by omega : 0 < q) (t i)
    rw [h, mul_one] at e2
    exact hiv i a b b' (by rw [e1, ← e2])
  by_cases hq2 : q = 2
  · have hd : ∀ i, den q (t i) = 1 ∨ den q (t i) = 2 := by
      intro i
      obtain ⟨g, b', hg, e1, e2, -, h0⟩ := den_spec (by omega : 0 < q) (t i)
      have : den q (t i) ∣ 2 := by rw [hq2] at e2 ⊢; exact ⟨g, by rw [mul_comm]; exact e2⟩
      have := Nat.le_of_dvd (by norm_num) this
      omega
    have two : ∀ i j, 1 ≤ i → 2 * i < n → 1 ≤ j → 2 * j < n → i ≠ j →
        den q (t i) = 1 ∨ den q (t j) = 1 := by
      intro i j a b c d e
      have := hc i j a b c d e
      rcases hd i with h | h
      · exact Or.inl h
      · rcases hd j with h' | h'
        · exact Or.inr h'
        · rw [h, h'] at this; norm_num at this
    have i1 := hden1 1 (by omega) (by omega)
    have i2 := hden1 2 (by omega) (by omega)
    have i3 := hden1 3 (by omega) (by omega)
    have a := two 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    have b := two 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    have c := two 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
      first
        | (have := i1 a; have := i2 c; omega)
        | (have := i1 a; have := i3 c; omega)
        | (have := i2 a; have := i1 b; omega)
        | (have := i2 a; have := i3 b; omega)
  have hge : ∀ i, 1 ≤ i → 2 * i < n → 2 ≤ den q (t i) := by
    intro i a b
    obtain ⟨-, -, -, -, -, -, h0⟩ := den_spec (by omega : 0 < q) (t i)
    by_contra h
    exact hq2 (hden1 i a b (by omega)).1
  -- the index with the smallest denominator
  set I := (Finset.range n).filter (fun i => 1 ≤ i ∧ 2 * i < n) with hI
  have memI : ∀ i, i ∈ I ↔ 1 ≤ i ∧ 2 * i < n := by intro i; simp [hI]; omega
  obtain ⟨i, hi, hmin⟩ := I.exists_min_image (fun i => den q (t i)) ⟨1, (memI 1).2 (by omega)⟩
  obtain ⟨i1, i2⟩ := (memI i).1 hi
  obtain ⟨j, hj1, hj2, hji, hdbl⟩ : ∃ j, 1 ≤ j ∧ 2 * j < n ∧ j ≠ i ∧ (j = 2 * i ∨ j + 2 * i = n) := by
    by_cases h : 2 * (2 * i) < n
    · exact ⟨2 * i, by omega, h, by omega, Or.inl rfl⟩
    · exact ⟨n - 2 * i, by omega, by have := h4 i; omega, by have := h3 i; omega, Or.inr (by omega)⟩
  obtain ⟨k, l, k1, k2, l1, l2, hkl, hki, hkj, hli, hlj⟩ : ∃ k l, 1 ≤ k ∧ 2 * k < n ∧ 1 ≤ l ∧
      2 * l < n ∧ k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by
    have hcard : 1 < ((({1, 2, 3, 4} : Finset ℕ).erase i).erase j).card := by
      have a := Finset.pred_card_le_card_erase (s := ({1, 2, 3, 4} : Finset ℕ)) (a := i)
      have b := Finset.pred_card_le_card_erase (s := ({1, 2, 3, 4} : Finset ℕ).erase i) (a := j)
      have c : ({1, 2, 3, 4} : Finset ℕ).card = 4 := rfl
      omega
    obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.1 hcard
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hk hl
    exact ⟨k, l, by omega, by omega, by omega, by omega, hkl, hk.2.1, hk.1, hl.2.1, hl.1⟩
  have cij := hc i j i1 i2 hj1 hj2 hji.symm
  have cik := hc i k i1 i2 k1 k2 hki.symm
  have cil := hc i l i1 i2 l1 l2 hli.symm
  have cjk := hc j k hj1 hj2 k1 k2 hkj.symm
  have cjl := hc j l hj1 hj2 l1 l2 hlj.symm
  have ckl := hc k l k1 k2 l1 l2 hkl
  have mk := hmin k ((memI k).2 ⟨k1, k2⟩)
  have ml := hmin l ((memI l).2 ⟨l1, l2⟩)
  have g1 := hge i i1 i2
  have g2 := hge j hj1 hj2
  obtain ⟨gi, bi, gi0, ti, qi, coi, -⟩ := den_spec (by omega : 0 < q) (t i)
  obtain ⟨gj, bj, gj0, tj, qj, coj, -⟩ := den_spec (by omega : 0 < q) (t j)
  obtain ⟨gk, -, -, -, qk, -, -⟩ := den_spec (by omega : 0 < q) (t k)
  obtain ⟨gl, -, -, -, ql, -, -⟩ := den_spec (by omega : 0 < q) (t l)
  have tri := ht i i1 i2
  have trj := ht j hj1 hj2
  have hD := doubling hq hn10 hdbl (hl i i1 i2) (hl j hj1 hj2)
  generalize den q (t i) = ci at *
  generalize den q (t j) = cj at *
  generalize den q (t k) = ck at *
  generalize den q (t l) = cl at *
  have hprod : ci * cj * (ck * cl) ≤ q := by
    apply Nat.le_of_dvd (by omega)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · exact Nat.Coprime.mul_right (Nat.Coprime.mul_left cik cjk) (Nat.Coprime.mul_left cil cjl)
    · exact cij.mul_dvd_of_dvd_of_dvd ⟨gi, by linarith⟩ ⟨gj, by linarith⟩
    · exact ckl.mul_dvd_of_dvd_of_dvd ⟨gk, by linarith⟩ ⟨gl, by linarith⟩
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have ci0 : (0 : ℝ) < ci := by exact_mod_cast (by omega : 0 < ci)
  have cj0 : (0 : ℝ) < cj := by exact_mod_cast (by omega : 0 < cj)
  have ai : 2 * cos (2 * φ i) = bi / ci - 2 := by
    have : (gi : ℝ) ≠ 0 := by positivity
    have e : (q : ℝ) = gi * ci := by exact_mod_cast qi
    rw [ti, e] at tri; push_cast at tri
    have : (bi : ℝ) = ci * (2 + 2 * cos (2 * φ i)) := by
      apply mul_left_cancel₀ this; linarith
    rw [this]; field_simp; ring
  have aj : 2 + 2 * cos (2 * φ j) = bj / cj := by
    have : (gj : ℝ) ≠ 0 := by positivity
    have e : (q : ℝ) = gj * cj := by exact_mod_cast qj
    rw [tj, e] at trj; push_cast at trj
    have : (bj : ℝ) = cj * (2 + 2 * cos (2 * φ j)) := by
      apply mul_left_cancel₀ this; linarith
    rw [this]; field_simp
  rw [ai, aj] at hD
  set E : ℤ := ci ^ 2 * bj - cj * (bi - 2 * ci) ^ 2 with hE
  have hE0 : E ≠ 0 := by
    intro h
    have h1 : (ci : ℤ) ∣ cj * (bi - 2 * ci) ^ 2 := ⟨ci * bj, by rw [hE] at h; linarith⟩
    have h2 : IsCoprime (ci : ℤ) (cj * (bi - 2 * ci) ^ 2) := by
      apply IsCoprime.mul_right (Nat.isCoprime_iff_coprime.2 cij)
      apply IsCoprime.pow_right
      have := (Nat.isCoprime_iff_coprime.2 coi.symm : IsCoprime (ci : ℤ) bi)
      have := this.add_mul_left_right (-2)
      convert this using 1; ring
    have h3 := h2.isUnit_of_dvd' dvd_rfl h1
    have := Int.isUnit_iff.1 h3
    omega
  have hER : (E : ℝ) = ci ^ 2 * cj * (bj / cj - (bi / ci - 2) ^ 2) := by
    rw [hE]; push_cast; field_simp
  have h1 : (1 : ℝ) ≤ |(E : ℝ)| := by exact_mod_cast Int.one_le_abs hE0
  rw [hER, abs_mul, abs_of_pos (by positivity)] at h1
  have h2 : (1 : ℝ) < ci ^ 2 * cj * (1.9 / q) := lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hD (by positivity))
  rw [mul_div_assoc', lt_div_iff₀ q0, one_mul] at h2
  have h3 : (ci : ℝ) * cj * (ck * cl) ≤ q := by exact_mod_cast hprod
  have h4' : (ci : ℝ) * cj * (ck * cl) < ci * cj * (ci * 1.9) := by nlinarith
  have h5 := lt_of_mul_lt_mul_left h4' (by positivity)
  have hck : ci < ck := lt_of_le_of_ne mk (fun h => by rw [h, Nat.coprime_self] at cik; omega)
  have hcl : ci < cl := lt_of_le_of_ne ml (fun h => by rw [h, Nat.coprime_self] at cil; omega)
  have a1 : (ci : ℝ) + 1 ≤ ck := by exact_mod_cast hck
  have a2 : (ci : ℝ) + 1 ≤ cl := by exact_mod_cast hcl
  have a3 : (2 : ℝ) ≤ ci := by exact_mod_cast g1
  nlinarith

end

end ExtremalCovers
