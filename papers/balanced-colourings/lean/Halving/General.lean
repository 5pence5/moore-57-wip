import Mathlib

/-!
# Two-colourings of sets that meet in few points

`E i` are sets of size `k`, any two of which meet in at most `μ` points. Colour `S` red and the
other points blue. We choose `S` so that a weight is least and show every set is nearly balanced.
-/

open Finset

namespace Halving.General

set_option linter.unusedSectionVars false

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- number of red points of set `i` -/
def r (E : ι → Finset V) (S : Finset V) (i : ι) : ℕ := #(E i ∩ S)

/-- the total weight -/
def Phi (E : ι → Finset V) (k : ℕ) (g : ℕ → ℝ) (S : Finset V) : ℝ :=
  ∑ i, (g (r E S i) + g (k - r E S i))

/-- a weight: it grows by a factor at most `1 + ρ`, and by at least `ρ` from `P` on -/
structure Weight (P : ℕ) (g : ℕ → ℝ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  nonneg : ∀ i, 0 ≤ g i
  mono : Monotone g
  slow : ∀ i, g (i + 1) - g i ≤ ρ * g i
  fast : ∀ i, P ≤ i → ρ ≤ g (i + 1) - g i

variable {E : ι → Finset V} {k μ P : ℕ} {g : ℕ → ℝ} {ρ : ℝ}

lemma r_le (hk : ∀ i, #(E i) = k) (S : Finset V) (i : ι) : r E S i ≤ k :=
  (card_le_card inter_subset_left).trans (hk i).le

lemma r_compl (hk : ∀ i, #(E i) = k) (S : Finset V) (i : ι) : r E Sᶜ i = k - r E S i := by
  have h := card_inter_add_card_sdiff (E i) S
  have e : E i ∩ Sᶜ = E i \ S := by ext; simp
  rw [r, r, e, ← hk i]; omega

lemma Phi_compl (hk : ∀ i, #(E i) = k) (S : Finset V) : Phi E k g Sᶜ = Phi E k g S := by
  refine sum_congr rfl fun i _ => ?_
  rw [r_compl hk, Nat.sub_sub_self (r_le hk S i), add_comm]

lemma r_erase {S : Finset V} {u : V} (hu : u ∈ S) (i : ι) :
    r E S i = r E (S.erase u) i + if u ∈ E i then 1 else 0 := by
  unfold r
  split_ifs with h
  · rw [inter_erase, card_erase_add_one (mem_inter.2 ⟨h, hu⟩)]
  · rw [inter_erase, erase_eq_of_notMem (by simp [h]), add_zero]

lemma r_insert {S : Finset V} {u : V} (hu : u ∉ S) (i : ι) :
    r E (insert u S) i = r E S i + if u ∈ E i then 1 else 0 := by
  have := r_erase (E := E) (mem_insert_self u S) i
  rwa [erase_insert hu] at this

/-- exchanging a red `u` and a blue `v`: change in the weight of one set -/
lemma swap_le (W : Weight P g ρ) {p a c : ℕ} (ha : a ≤ 1) (hc : c ≤ 1) (hap : a ≤ p)
    (hck : p + c ≤ k + a) (hpk : p ≤ k) :
    g (p - a + c) + g (k - (p - a + c)) - (g p + g (k - p)) ≤
      ρ * (a * g (k - p) + c * g p) := by
  have h1 := W.nonneg p
  have h2 := W.nonneg (k - p)
  have hρ := W.pos.le
  interval_cases a <;> interval_cases c
  · simp
  · have e1 := W.slow p
    have e2 : g (k - (p + 1)) ≤ g (k - p) := W.mono (by omega)
    simp; linarith
  · have e1 := W.slow (k - p)
    have e2 : g (p - 1) ≤ g p := W.mono (by omega)
    have e3 : k - (p - 1) = k - p + 1 := by omega
    simp [e3]; linarith
  · have e3 : p - 1 + 1 = p := by omega
    simp only [e3, Nat.cast_one, one_mul, sub_self]
    positivity

/-- the same for the set we repair -/
lemma own_le (W : Weight P g ρ) {p : ℕ} (hp : P + 1 ≤ p) (hpk : p ≤ k) :
    g (p - 1) + g (k - (p - 1)) - (g p + g (k - p)) ≤ ρ * g (k - p) - ρ := by
  have e1 := W.slow (k - p)
  have e3 : k - (p - 1) = k - p + 1 := by omega
  have e2 := W.fast (p - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at e2
  rw [e3]; linarith

/-- **Free version.** If `S` has least weight among all colourings and the weight is small, no set
has more than `P` red points. -/
theorem red_le_of_min (W : Weight P g ρ) (hk : ∀ i, #(E i) = k)
    (hμ : ∀ i j, i ≠ j → #(E i ∩ E j) ≤ μ) (S : Finset V)
    (hmin : ∀ T, Phi E k g S ≤ Phi E k g T)
    (hs : μ * Phi E k g S < (P + 1) * (1 - g (k - (P + 1)))) (w : ι) : r E S w ≤ P := by
  by_contra hlt
  push Not at hlt
  set p := r E S w with hp
  have hpk : p ≤ k := r_le hk S w
  have hρ := W.pos
  have hPhi : 0 ≤ Phi E k g S := sum_nonneg fun i _ => add_nonneg (W.nonneg _) (W.nonneg _)
  have ht : 0 < 1 - g (k - (P + 1)) := by
    have : 0 ≤ (μ : ℝ) * Phi E k g S := by positivity
    by_contra h
    have : ((P : ℝ) + 1) * (1 - g (k - (P + 1))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith
  set R := E w ∩ S with hR
  have key : 0 ≤ ∑ u ∈ R, (Phi E k g (S.erase u) - Phi E k g S) :=
    sum_nonneg fun u _ => sub_nonneg.2 (hmin _)
  have step : ∀ u ∈ R, Phi E k g (S.erase u) - Phi E k g S ≤
      -ρ + ρ * g (k - p) + ∑ y ∈ univ.erase w, (if u ∈ E y then ρ * g (k - r E S y) else 0) := by
    intro u hu
    have huS := (mem_inter.1 hu).2
    have huw := (mem_inter.1 hu).1
    rw [Phi, Phi, ← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ w)]
    refine add_le_add ?_ (sum_le_sum fun y _ => ?_)
    · have e := r_erase (E := E) huS w
      rw [ite_eq_left huw] at e
      have e' : r E (S.erase u) w = p - 1 := by omega
      rw [e', ← hp]
      have := own_le (k := k) W hlt hpk
      linarith
    · have e := r_erase (E := E) huS y
      have hy := r_le hk S y
      split_ifs at e ⊢ with h
      · have := swap_le (k := k) W (p := r E S y) (a := 1) (c := 0) le_rfl zero_le_one
          (by omega) (by omega) hy
        have e' : r E (S.erase u) y = r E S y - 1 := by omega
        rw [e']; simpa using this
      · rw [e]; simp
  have h2 := key.trans (sum_le_sum step)
  rw [sum_add_distrib, sum_const, sum_comm] at h2
  have h3 : ∑ y ∈ univ.erase w, ∑ u ∈ R, (if u ∈ E y then ρ * g (k - r E S y) else 0) ≤
      ρ * (μ * Phi E k g S) := by
    calc _ ≤ ∑ y ∈ univ.erase w, ρ * (μ * g (k - r E S y)) := by
          refine sum_le_sum fun y hy => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have : #(R.filter (· ∈ E y)) ≤ μ := by
            refine (card_le_card ?_).trans (hμ w y (ne_of_mem_erase hy).symm)
            intro u hu
            simp only [hR, mem_filter, mem_inter] at hu ⊢
            exact ⟨hu.1.1, hu.2⟩
          have h' : (#(R.filter (· ∈ E y)) : ℝ) ≤ μ := by exact_mod_cast this
          have := mul_le_mul_of_nonneg_right h' (mul_nonneg hρ.le (W.nonneg (k - r E S y)))
          linarith
      _ ≤ ∑ y, ρ * (μ * g (k - r E S y)) := by
          refine sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun y _ _ => ?_
          have := W.nonneg (k - r E S y)
          positivity
      _ ≤ _ := by
          rw [← mul_sum, ← mul_sum]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hρ.le
          exact sum_le_sum fun y _ => le_add_of_nonneg_left (W.nonneg _)
  have hc : (#R : ℝ) = p := rfl
  rw [nsmul_eq_mul, hc] at h2
  have h4 : ρ * ((p : ℝ) * (1 - g (k - p))) ≤ ρ * (μ * Phi E k g S) := by linarith
  have h5 := le_of_mul_le_mul_left h4 hρ
  have h6 : g (k - p) ≤ g (k - (P + 1)) := W.mono (by omega)
  have h7 : ((P : ℝ) + 1) ≤ p := by exact_mod_cast hlt
  have h8 : ((P : ℝ) + 1) * (1 - g (k - (P + 1))) ≤ p * (1 - g (k - p)) := by gcongr
  linarith

/-- **Equal halves.** The same for the least weight among colourings with equally many points
of each colour. -/
theorem red_le_of_min_half (W : Weight P g ρ) (hk : ∀ i, #(E i) = k)
    (hμ : ∀ i j, i ≠ j → #(E i ∩ E j) ≤ μ) (S : Finset V) {h : ℕ} (hS : #Sᶜ = h)
    (hmin : ∀ T, #T = #S → Phi E k g S ≤ Phi E k g T)
    (hs : μ * Phi E k g S < (P + 1) * (1 - g (k - (P + 1))))
    (hb : k * Phi E k g S < ((h : ℝ) - k + P + 1) * (1 - g (k - (P + 1)))) (w : ι) :
    r E S w ≤ P := by
  by_contra hlt
  push Not at hlt
  set p := r E S w with hp
  have hpk : p ≤ k := r_le hk S w
  have hρ := W.pos
  have hPhi : 0 ≤ Phi E k g S := sum_nonneg fun i _ => add_nonneg (W.nonneg _) (W.nonneg _)
  set t := 1 - g (k - (P + 1)) with htdef
  have ht : 0 < t := by
    have : 0 ≤ (μ : ℝ) * Phi E k g S := by positivity
    by_contra h
    have : ((P : ℝ) + 1) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith
  set R := E w ∩ S with hR
  set U := Sᶜ \ E w with hU
  have hUc : (#U : ℝ) = h - k + p := by
    have h1 := card_inter_add_card_sdiff Sᶜ (E w)
    have h2 : #(Sᶜ ∩ E w) = k - p := by rw [inter_comm]; exact r_compl hk S w
    rw [← hU, hS, h2] at h1
    have h3 : #U + k = h + p := by omega
    have : (#U : ℝ) + k = h + p := by exact_mod_cast h3
    linarith
  have key : 0 ≤ ∑ u ∈ R, ∑ v ∈ U, (Phi E k g (insert v (S.erase u)) - Phi E k g S) := by
    refine sum_nonneg fun u hu => sum_nonneg fun v hv => sub_nonneg.2 (hmin _ ?_)
    have huS := (mem_inter.1 hu).2
    have hvS : v ∉ S := by simpa using (mem_sdiff.1 hv).1
    rw [card_insert_of_notMem (fun h => hvS (mem_of_mem_erase h)), card_erase_add_one huS]
  have step : ∀ u ∈ R, ∀ v ∈ U, Phi E k g (insert v (S.erase u)) - Phi E k g S ≤
      -ρ + ρ * g (k - p) + ∑ y ∈ univ.erase w, ((if u ∈ E y then ρ * g (k - r E S y) else 0) +
        (if v ∈ E y then ρ * g (r E S y) else 0)) := by
    intro u hu v hv
    have huS := (mem_inter.1 hu).2
    have huw := (mem_inter.1 hu).1
    have hvS : v ∉ S := by simpa using (mem_sdiff.1 hv).1
    have hvw := (mem_sdiff.1 hv).2
    have hv' : v ∉ S.erase u := fun h => hvS (mem_of_mem_erase h)
    rw [Phi, Phi, ← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ w)]
    refine add_le_add ?_ (sum_le_sum fun y _ => ?_)
    · have e := r_erase (E := E) huS w
      rw [ite_eq_left huw] at e
      have e' : r E (insert v (S.erase u)) w = p - 1 := by
        rw [r_insert hv', ite_eq_right hvw]; omega
      rw [e', ← hp]
      have := own_le (k := k) W hlt hpk
      linarith
    · have e := r_erase (E := E) huS y
      have e2 := r_insert (E := E) hv' y
      have hy := r_le hk S y
      have hy' := r_le hk (insert v (S.erase u)) y
      have := swap_le (k := k) W (p := r E S y) (a := if u ∈ E y then 1 else 0)
        (c := if v ∈ E y then 1 else 0) (by split_ifs <;> omega) (by split_ifs <;> omega)
        (by omega) (by omega) hy
      have e' : r E (insert v (S.erase u)) y =
        r E S y - (if u ∈ E y then 1 else 0) + if v ∈ E y then 1 else 0 := by omega
      rw [e']
      refine this.trans (le_of_eq ?_)
      split_ifs <;> simp <;> ring
  have h2 := key.trans (sum_le_sum fun u hu => sum_le_sum (step u hu))
  have h3 : ∑ u ∈ R, ∑ v ∈ U, (-ρ + ρ * g (k - p) +
      ∑ y ∈ univ.erase w, ((if u ∈ E y then ρ * g (k - r E S y) else 0) +
        (if v ∈ E y then ρ * g (r E S y) else 0))) =
      #R * #U * (-ρ + ρ * g (k - p)) + ∑ y ∈ univ.erase w,
        (#U * (#(R.filter (· ∈ E y)) * (ρ * g (k - r E S y))) +
          #R * (#(U.filter (· ∈ E y)) * (ρ * g (r E S y)))) := by
    have c1 : ∑ v ∈ U, ∑ y ∈ univ.erase w, (if v ∈ E y then ρ * g (r E S y) else 0) =
        ∑ y ∈ univ.erase w, (#(U.filter (· ∈ E y)) * (ρ * g (r E S y))) := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    have c2 : ∑ u ∈ R, ∑ y ∈ univ.erase w, (if u ∈ E y then ρ * g (k - r E S y) else 0) =
        ∑ y ∈ univ.erase w, (#(R.filter (· ∈ E y)) * (ρ * g (k - r E S y))) := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← c1, ← c2, mul_sum]
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [h3] at h2
  have hfin : ∑ y ∈ univ.erase w,
        (#U * (#(R.filter (· ∈ E y)) * (ρ * g (k - r E S y))) +
          #R * (#(U.filter (· ∈ E y)) * (ρ * g (r E S y)))) ≤
      ρ * ∑ y, (#U * (μ * g (k - r E S y)) + p * (k * g (r E S y))) := by
    rw [mul_sum]
    refine (sum_le_sum fun y hy => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset w univ) fun y _ _ => ?_)
    · have a1 : #(R.filter (· ∈ E y)) ≤ μ := by
        refine (card_le_card ?_).trans (hμ w y (ne_of_mem_erase hy).symm)
        intro u hu
        simp only [hR, mem_filter, mem_inter] at hu ⊢
        exact ⟨hu.1.1, hu.2⟩
      have a2 : #(U.filter (· ∈ E y)) ≤ k := by
        rw [← hk y]; exact card_le_card fun u hu => (mem_filter.1 hu).2
      have a1' : (#(R.filter (· ∈ E y)) : ℝ) ≤ μ := by exact_mod_cast a1
      have a2' : (#(U.filter (· ∈ E y)) : ℝ) ≤ k := by exact_mod_cast a2
      have b1 := mul_nonneg hρ.le (W.nonneg (k - r E S y))
      have b2 := mul_nonneg hρ.le (W.nonneg (r E S y))
      have c1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a1' b1)
        (Nat.cast_nonneg (α := ℝ) #U)
      have c2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a2' b2)
        (Nat.cast_nonneg (α := ℝ) #R)
      have hc : (#R : ℝ) = p := rfl
      rw [hc] at c2 ⊢
      linarith
    · have := W.nonneg (k - r E S y)
      have := W.nonneg (r E S y)
      positivity
  have hc : (#R : ℝ) = p := rfl
  set a := ∑ y, g (k - r E S y)
  set c := ∑ y, g (r E S y)
  have hac : Phi E k g S = c + a := sum_add_distrib
  have ha : 0 ≤ a := sum_nonneg fun _ _ => W.nonneg _
  have hc0 : 0 ≤ c := sum_nonneg fun _ _ => W.nonneg _
  have e1 : ∑ y, (#U * (μ * g (k - r E S y)) + p * (k * g (r E S y))) =
      #U * (μ * a) + p * (k * c) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
  rw [e1] at hfin
  have h6 : g (k - p) ≤ g (k - (P + 1)) := W.mono (by omega)
  have h7 : ((P : ℝ) + 1) ≤ p := by exact_mod_cast hlt
  have h4 : ρ * ((p : ℝ) * #U * (1 - g (k - p))) ≤ ρ * (#U * (μ * a) + p * (k * c)) := by
    rw [hc] at h2 hfin; linarith
  have h5 := le_of_mul_le_mul_left h4 hρ
  have hU0 : 0 < (#U : ℝ) := by
    have : 0 ≤ (k : ℝ) * Phi E k g S := by positivity
    have := (mul_pos_iff_of_pos_right ht).1 (this.trans_lt hb)
    linarith
  have hp0 : (0 : ℝ) < p := by linarith [Nat.cast_nonneg (α := ℝ) P]
  have f1 : μ * (c + a) < p * t := by
    rw [hac] at hs; exact hs.trans_le (by gcongr)
  have f2 : k * (c + a) < #U * t := by
    rw [hac] at hb; exact hb.trans_le (by gcongr; linarith)
  have h8 : (p : ℝ) * #U * t ≤ p * #U * (1 - g (k - p)) := by
    refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- combine
  have g1 : #U * (μ * (c + a)) * a ≤ #U * (p * t) * a := by gcongr
  have g2 : p * (k * (c + a)) * c ≤ p * (#U * t) * c := by gcongr
  rcases (add_nonneg hc0 ha).eq_or_lt with h0 | h0
  · have a0 : a = 0 := by linarith
    have c0 : c = 0 := by linarith
    rw [a0, c0] at h5
    have : 0 < (p : ℝ) * #U * t := by positivity
    linarith
  · have : (p * #U * t) * (c + a) ≤ (#U * (μ * a) + p * (k * c)) * (c + a) :=
      mul_le_mul_of_nonneg_right (h8.trans h5) h0.le
    rcases ha.eq_or_lt with a0 | a0
    · have g2' : p * (k * (c + a)) * c < p * (#U * t) * c := by
        have : 0 < c := by linarith
        gcongr
      nlinarith
    · have g1' : #U * (μ * (c + a)) * a < #U * (p * t) * a := by gcongr
      nlinarith

end Halving.General
