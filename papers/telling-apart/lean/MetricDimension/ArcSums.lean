import MetricDimension.ArcWeights

/-! Weights that hit the classes `1, …, L` once modulo `p`, for all sums that the strategy needs. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

namespace Sys
variable {M M' : ℝ} {f g : Fin 3 → ℤ → ℝ} {P Q : (Fin 3 → ℤ) → Prop}

/-- Triples with positive weight have a positive load in each direction. -/
lemma supp (h : Sys M f P) : Sys M f fun t => P t ∧ ∀ d, f d (t d) ≠ 0 := by
  obtain ⟨w, w0, w1, w2, w3⟩ := h
  classical
  refine ⟨w, w0, fun t ht => ⟨w1 t ht, fun d => ?_⟩, w2, w3⟩
  rw [← w2, Finsupp.mapDomain, Finsupp.sum_apply]
  have a : 0 < w t := lt_of_le_of_ne (w0 t) (Ne.symm (Finsupp.mem_support_iff.mp ht))
  have b := single_le_sum (s := w.support) (f := fun t' => (Finsupp.single (t' d) (w t')) (t d))
    (fun t' _ => by rw [Finsupp.single_apply]; split_ifs <;> [exact w0 _; exact le_rfl]) ht
  simp only [Finsupp.single_eq_same] at b
  exact (a.trans_le b).ne'

/-- The average over the three turns. -/
lemma avg (h : Sys M f P) : Sys M (fun _ v => (f 0 v + f 1 v + f 2 v) / 3) fun t => ∃ e : Fin 3, P fun d => t (d - e) := by
  have a := fun e => ((h.turn e).weaken (Q := fun t => ∃ e : Fin 3, P fun d => t (d - e)) fun t q => ⟨e, q⟩).smul (c := 1 / 3) (by norm_num)
  exact (((a 0).add (a 1)).add (a 2)).congr (fun d v => by
    fin_cases d
    · show 1 / 3 * f 0 v + 1 / 3 * f 1 v + 1 / 3 * f 2 v = _; ring
    · show 1 / 3 * f 1 v + 1 / 3 * f 2 v + 1 / 3 * f 0 v = _; ring
    · show 1 / 3 * f 2 v + 1 / 3 * f 0 v + 1 / 3 * f 1 v = _; ring) (by ring)

end Sys

/-- Weights modulo `p` with sum `S` and load one on `1, …, L`. -/
def Hits (p L S : ℤ) (P : (Fin 3 → ℤ) → Prop) : Prop :=
  ∃ (M : ℝ) (f : Fin 3 → ℤ → ℝ) (b : ℤ), Sys M f (fun t => p ∣ t 0 + t 1 + t 2 - S ∧ P t) ∧ M ≤ 2 / 3 * p ∧
    (∀ d v, f d v ≤ 1) ∧ (∀ d v, 1 ≤ v → v ≤ L → f d v = 1) ∧ (∀ d v, f d v ≠ 0 → b ≤ v ∧ v < b + p) ∧ b ≤ 1 ∧ L < b + p

lemma Hits.reflect {p L S : ℤ} {P : (Fin 3 → ℤ) → Prop} (h : Hits p L S P) :
    Hits p L (3 * (L + 1) - S) fun t => P fun d => L + 1 - t d := by
  obtain ⟨M, f, b, a1, a2, a3, a4, a5, a6, a7⟩ := h
  refine ⟨M, _, L + 2 - b - p, (a1.reflect (L + 1)).weaken fun t ht => ⟨?_, ht.2⟩, a2, fun d v => a3 _ _, fun d v h1 h2 => a4 _ _ (by omega) (by omega),
    fun d v h => ?_, by omega, by omega⟩
  · obtain ⟨c, hc⟩ := ht.1
    exact ⟨-c, by linarith⟩
  · have := a5 _ _ h; omega

lemma Hits.weaken {p L S : ℤ} {P Q : (Fin 3 → ℤ) → Prop} (h : Hits p L S P) (k : ∀ t, P t → Q t) : Hits p L S Q := by
  obtain ⟨M, f, b, a1, a2⟩ := h
  exact ⟨M, f, b, a1.weaken fun t ht => ⟨ht.1, k t ht.2⟩, a2⟩

/-- Three different indices. -/
lemma third (P : Fin 3 → Prop) (h : ∀ e, P e) : P 0 ∧ P 1 ∧ P 2 := ⟨h 0, h 1, h 2⟩

namespace Sys
/-- An even piece that begins after `u`, moved up by one in the direction that is different. -/
lemma evenUp (k : ℕ) (k1 : 1 ≤ k) (u : ℤ) : Sys (2 * k)
    (fun d v => if d = 0 then (if u + 2 ≤ v ∧ v ≤ u + 2 * k then 1 else if v = u + 1 ∨ v = u + 2 * k + 1 then 1 / 2 else 0) else if u + 1 ≤ v ∧ v ≤ u + 2 * k then 1 else 0)
    fun t => t 0 + t 1 + t 2 = 3 * k + 2 + 3 * u ∧ (t 1 - t 2 = k ∨ t 1 - t 2 = -k ∨ t 1 - t 2 = 1 - k ∨ t 1 - t 2 = k + 1) := by
  refine (((Sys.even k k1).shift ![u + 1, u, u]).weaken fun t h => ?_).congr (fun d v => ?_) rfl
  · obtain ⟨h1, h2⟩ := h
    simp at h1 h2; exact ⟨by linarith, h2⟩
  · have e1 : (1 ≤ v - (u + 1) ∧ v - (u + 1) ≤ 2 * (k : ℤ) - 1) ↔ (u + 2 ≤ v ∧ v ≤ u + 2 * k) := by omega
    have e2 : (v - (u + 1) = 0 ∨ v - (u + 1) = 2 * (k : ℤ)) ↔ (v = u + 1 ∨ v = u + 2 * k + 1) := by omega
    have e3 : (1 ≤ v - u ∧ v - u ≤ 2 * (k : ℤ)) ↔ (u + 1 ≤ v ∧ v ≤ u + 2 * k) := by omega
    fin_cases d
    · show (if 1 ≤ v - (u + 1) ∧ v - (u + 1) ≤ 2 * (k : ℤ) - 1 then (1 : ℝ) else if v - (u + 1) = 0 ∨ v - (u + 1) = 2 * (k : ℤ) then 1 / 2 else 0) =
        if u + 2 ≤ v ∧ v ≤ u + 2 * k then 1 else if v = u + 1 ∨ v = u + 2 * k + 1 then 1 / 2 else 0
      simp only [e1, e2]
    · show (if 1 ≤ v - u ∧ v - u ≤ 2 * (k : ℤ) then (1 : ℝ) else 0) = if u + 1 ≤ v ∧ v ≤ u + 2 * k then 1 else 0
      simp only [e3]
    · show (if 1 ≤ v - u ∧ v - u ≤ 2 * (k : ℤ) then (1 : ℝ) else 0) = if u + 1 ≤ v ∧ v ≤ u + 2 * k then 1 else 0
      simp only [e3]

/-- An odd piece that begins after `u`, moved up by one in the first direction. -/
lemma oddUp (k : ℕ) (u : ℤ) : Sys (2 * k + 1)
    (fun d v => if d = 0 then (if u + 2 ≤ v ∧ v ≤ u + 2 * k + 2 then 1 else 0) else if u + 1 ≤ v ∧ v ≤ u + 2 * k + 1 then 1 else 0)
    fun t => t 0 + t 1 + t 2 = 3 * k + 4 + 3 * u ∧ (1 ≤ k → ¬ (t 0 = u + k + 2 ∧ t 1 = u + k + 1)) ∧ (t 2 - t 1 = k ∨ t 1 - t 2 = k + 1) := by
  refine ((((Sys.odd k).turn 2).shift ![u + 1, u, u]).weaken fun t h => ?_).congr (fun d v => ?_) rfl
  · obtain ⟨h1, h2, h3⟩ := h
    have e0 : (0 - 2 : Fin 3) = 1 := rfl
    have e1 : (1 - 2 : Fin 3) = 2 := rfl
    have e2 : (2 - 2 : Fin 3) = 0 := rfl
    simp [e0, e1, e2] at h1 h2 h3
    exact ⟨by linarith, fun k1 h => h2 k1 (by omega) (by omega), by omega⟩
  · have e1 : (1 ≤ v - (u + 1) ∧ v - (u + 1) ≤ 2 * (k : ℤ) + 1) ↔ (u + 2 ≤ v ∧ v ≤ u + 2 * k + 2) := by omega
    have e3 : (1 ≤ v - u ∧ v - u ≤ 2 * (k : ℤ) + 1) ↔ (u + 1 ≤ v ∧ v ≤ u + 2 * k + 1) := by omega
    fin_cases d
    · show (if 1 ≤ v - (u + 1) ∧ v - (u + 1) ≤ 2 * (k : ℤ) + 1 then (1 : ℝ) else 0) = if u + 2 ≤ v ∧ v ≤ u + 2 * k + 2 then 1 else 0
      simp only [e1]
    · show (if 1 ≤ v - u ∧ v - u ≤ 2 * (k : ℤ) + 1 then (1 : ℝ) else 0) = if u + 1 ≤ v ∧ v ≤ u + 2 * k + 1 then 1 else 0
      simp only [e3]
    · show (if 1 ≤ v - u ∧ v - u ≤ 2 * (k : ℤ) + 1 then (1 : ℝ) else 0) = if u + 1 ≤ v ∧ v ≤ u + 2 * k + 1 then 1 else 0
      simp only [e3]

/-- Some weight on a triple `(q, g, g)`. -/
lemma fill (c : ℝ) (hc : 0 ≤ c) (q g : ℤ) : Sys c (fun d v => if d = 0 then (if v = q then c else 0) else if v = g then c else 0)
    fun t => t 0 = q ∧ t 1 = g ∧ t 2 = g := by
  refine (((Sys.one ![q, g, g]).smul hc).weaken fun t h => ?_).congr (fun d v => ?_) (mul_one c)
  · rw [h]; exact ⟨rfl, rfl, rfl⟩
  · fin_cases d
    · show c * (if v = q then 1 else 0) = if v = q then c else 0
      split_ifs <;> simp
    · show c * (if v = g then 1 else 0) = if v = g then c else 0
      split_ifs <;> simp
    · show c * (if v = g then 1 else 0) = if v = g then c else 0
      split_ifs <;> simp
end Sys

/-- Weights that are averaged over the directions. -/
lemma Hits.of {p L S b : ℤ} {M : ℝ} {f : Fin 3 → ℤ → ℝ} {P Q : (Fin 3 → ℤ) → Prop} (h : Sys M f P) (hM : M ≤ 2 / 3 * p)
    (h1 : ∀ v, f 0 v + f 1 v + f 2 v ≤ 3) (h2 : ∀ v, 1 ≤ v → v ≤ L → f 0 v + f 1 v + f 2 v = 3)
    (h3 : ∀ v, ¬ (b ≤ v ∧ v < b + p) → f 0 v + f 1 v + f 2 v = 0) (b1 : b ≤ 1) (b2 : L < b + p)
    (hP : ∀ t, P t → (∃ c, t 0 + t 1 + t 2 = S + p * c) ∧ ∀ e : Fin 3, Q fun d => t (d + e)) : Hits p L S Q := by
  refine ⟨M, _, b, h.avg.weaken fun t ⟨e, ht⟩ => ⟨?_, ?_⟩, hM, fun d v => by have := h1 v; linarith, fun d v v1 v2 => by rw [h2 v v1 v2]; norm_num,
    fun d v => not_imp_comm.mp fun q => by rw [h3 v q]; norm_num, b1, b2⟩
  · have : t 0 + t 1 + t 2 = t (0 - e) + t (1 - e) + t (2 - e) := by
      fin_cases e
      · rfl
      · show _ = t 2 + t 0 + t 1; ring
      · show _ = t 1 + t 2 + t 0; ring
    obtain ⟨c, hc⟩ := (hP _ ht).1
    exact ⟨c, by rw [this, hc]; ring⟩
  · have := (hP _ ht).2 e
    simpa using this

section
variable (m k : ℕ)

/-- `p = 3m+2`, all classes in one odd piece. -/
theorem hits_two_start : Hits (3 * m + 2) (2 * m + 1) (3 * m + 3) fun t => 1 ≤ m → ¬ (t 0 = m + 1 ∧ t 1 = m + 1) := by
  refine ⟨_, _, 0, (Sys.odd m).weaken fun t ht => ⟨⟨0, by rw [ht.1]; ring⟩, ht.2.1⟩, by push_cast; linarith, fun d v => ?_, fun d v h1 h2 => ?_, fun d v h => ?_, by omega, by omega⟩
  · split_ifs <;> norm_num
  · rw [ite_eq_left ⟨h1, h2⟩]
  · split_ifs at h with q <;> [omega; exact absurd rfl h]

/-- `p = 3m+2`, sum `3k+3`: a low odd piece and a high even piece. -/
theorem hits_two (km : k + 1 ≤ m) : Hits (3 * m + 2) (2 * m + 1) (3 * k + 3) fun _ => True := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' km
  refine Hits.of (b := 0) ((((Sys.odd k).weaken (Q := fun t => ∃ c : ℤ, t 0 + t 1 + t 2 = (3 * k + 3) + (3 * (j + (k + 1) : ℕ) + 2) * c) fun t ht => ⟨0, by rw [ht.1]; ring⟩).add
    ((Sys.evenUp (j + 1) (by omega) (2 * k + 1)).weaken fun t ht => ⟨1, by rw [ht.1]; push_cast; ring⟩)).add
    ((Sys.fill (1 / 4) (by norm_num) (3 * (j + (k + 1) : ℕ) + 1 - k) (2 * k + 2)).weaken fun t ht => ⟨1, by rw [ht.1, ht.2.1, ht.2.2]; push_cast; ring⟩)) ?_ (fun v => ?_)
    (fun v h1 h2 => ?_) (fun v h => ?_) (by omega) (by omega) fun t ht => ⟨ht, fun _ => trivial⟩
  · push_cast; linarith
  all_goals
    simp only [↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq]
    repeat' split
    all_goals first | (exfalso; omega) | (norm_num; done)

/-- `p = 3m+1`, all classes in one even piece. -/
theorem hits_one_start (m3 : 3 ≤ m) : Hits (3 * m + 1) (2 * m) (3 * m + 1)
    fun t => ¬ (t 0 = m + 1 ∧ t 1 = m ∧ t 2 = m) ∧ ¬ (t 1 = m + 1 ∧ t 2 = m ∧ t 0 = m) ∧ ¬ (t 2 = m + 1 ∧ t 0 = m ∧ t 1 = m) := by
  refine Hits.of (b := 0) (((Sys.even m (by omega)).weaken (Q := fun t => (∃ c : ℤ, t 0 + t 1 + t 2 = (3 * m + 1) + (3 * m + 1) * c) ∧
      ¬ (t 0 = m + 1 ∧ t 1 = m ∧ t 2 = m) ∧ ¬ (t 1 = m + 1 ∧ t 2 = m ∧ t 0 = m) ∧ ¬ (t 2 = m + 1 ∧ t 0 = m ∧ t 1 = m))
      fun t ht => ⟨⟨0, by rw [ht.1]; ring⟩, by omega, by omega, by omega⟩).add
    ((Sys.fill (1 / 4) (by norm_num) (2 * m + 2) (2 * m)).weaken fun t ht => ⟨⟨1, by rw [ht.1, ht.2.1, ht.2.2]; ring⟩, by omega, by omega, by omega⟩)) ?_ (fun v => ?_)
    (fun v h1 h2 => ?_) (fun v h => ?_) (by omega) (by omega) fun t ht => ⟨ht.1, fun e => ?_⟩
  · push_cast; linarith
  iterate 3
    · simp only [↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq]
      repeat' split
      all_goals first | (exfalso; omega) | (norm_num; done)
  · obtain ⟨_, a, b, c⟩ := ht
    fin_cases e
    · exact ⟨a, b, c⟩
    · exact ⟨b, c, a⟩
    · exact ⟨c, a, b⟩

/-- `p = 3m+1`, sum `3k+3`: two odd pieces. The middle of the high piece is not used. -/
theorem hits_one_odd (km : k + 1 ≤ m) : Hits (3 * m + 1) (2 * m) (3 * k + 3) fun t => k + 3 ≤ m →
    ¬ (t 0 = m + k + 2 ∧ t 1 = m + k + 1 ∧ t 2 = m + k + 1) ∧ ¬ (t 1 = m + k + 2 ∧ t 2 = m + k + 1 ∧ t 0 = m + k + 1) ∧
      ¬ (t 2 = m + k + 2 ∧ t 0 = m + k + 1 ∧ t 1 = m + k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' km
  have mm : ((j + (k + 1) : ℕ) : ℤ) = j + k + 1 := by push_cast; ring
  rw [mm]
  refine Hits.of (b := 0) ((((Sys.odd k).supp.weaken (Q := fun t => (∃ c : ℤ, t 0 + t 1 + t 2 = (3 * k + 3) + (3 * (j + k + 1) + 1) * c) ∧
      (2 ≤ j → ¬ (t 0 = j + k + 1 + k + 2 ∧ t 1 = j + k + 1 + k + 1 ∧ t 2 = j + k + 1 + k + 1) ∧ ¬ (t 1 = j + k + 1 + k + 2 ∧ t 2 = j + k + 1 + k + 1 ∧ t 0 = j + k + 1 + k + 1) ∧
        ¬ (t 2 = j + k + 1 + k + 2 ∧ t 0 = j + k + 1 + k + 1 ∧ t 1 = j + k + 1 + k + 1)))
      fun t ht => ⟨⟨0, by rw [ht.1.1]; ring⟩, fun j1 => ?_⟩).add
    ((Sys.oddUp j (2 * k + 1)).supp.weaken fun t ht => ⟨⟨1, by rw [ht.1.1]; ring⟩, fun j1 => ?_⟩)).add
    ((Sys.fill (1 / 2) (by norm_num) (3 * (j + k + 1) - k) (2 * k + 2)).weaken fun t ht => ⟨⟨1, by rw [ht.1, ht.2.1, ht.2.2]; ring⟩, fun j1 => ⟨by omega, by omega, by omega⟩⟩)) ?_ (fun v => ?_)
    (fun v h1 h2 => ?_) (fun v h => ?_) (by omega) (by omega) fun t ht => ⟨ht.1, fun e j1 => ?_⟩
  · have a := ht.2 0
    have b := ht.2 1
    have a : t 0 ≤ 2 * k + 1 := by by_contra q'; exact a (ite_eq_right (by omega))
    have b : t 1 ≤ 2 * k + 1 := by by_contra q'; exact b (ite_eq_right (by omega))
    exact ⟨by omega, by omega, by omega⟩
  · have a := ht.2 0
    have s := ht.1.1
    have q := ht.1.2.1 (by omega)
    have q' := ht.1.2.2
    exact ⟨by omega, by omega, by omega⟩
  · push_cast; linarith
  iterate 3
    · simp only [↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq]
      repeat' split
      all_goals first | (exfalso; omega) | (norm_num; done)
  · obtain ⟨_, a⟩ := ht
    obtain ⟨a, b, c⟩ := a (by omega)
    fin_cases e
    · exact ⟨a, b, c⟩
    · exact ⟨b, c, a⟩
    · exact ⟨c, a, b⟩

set_option maxHeartbeats 1000000 in
/-- `p = 3m+1`, sum `3k+1`: two even pieces. If `m = 2k`, then three triples are not used. -/
theorem hits_one_even (k1 : 1 ≤ k) (km : k + 1 ≤ m) : Hits (3 * m + 1) (2 * m) (3 * k + 1) fun t => m = 2 * k → 3 ≤ k → ∀ o : Fin 3,
    ¬ (t o = 3 * k ∧ t (o + 1) = 3 * k + 1 ∧ t (o + 2) = 3 * k + 1) ∧ ¬ (t o = k ∧ t (o + 1) = 3 * k + 1) ∧
      ¬ (t o = k ∧ t (o + 2) = 3 * k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' km
  have mm : ((j + (k + 1) : ℕ) : ℤ) = j + k + 1 := by push_cast; ring
  rw [mm]
  let P : (Fin 3 → ℤ) → Prop := fun t => j + (k + 1) = 2 * k → 3 ≤ k → ∀ o : Fin 3,
    ¬ (t o = 3 * k ∧ t (o + 1) = 3 * k + 1 ∧ t (o + 2) = 3 * k + 1) ∧ ¬ (t o = k ∧ t (o + 1) = 3 * k + 1) ∧
      ¬ (t o = k ∧ t (o + 2) = 3 * k + 1)
  have hP : ∀ t : Fin 3 → ℤ, (j + (k + 1) = 2 * k → 3 ≤ k →
      (¬ (t 0 = 3 * k ∧ t 1 = 3 * k + 1 ∧ t 2 = 3 * k + 1) ∧ ¬ (t 0 = k ∧ t 1 = 3 * k + 1) ∧ ¬ (t 0 = k ∧ t 2 = 3 * k + 1)) ∧
      (¬ (t 1 = 3 * k ∧ t 2 = 3 * k + 1 ∧ t 0 = 3 * k + 1) ∧ ¬ (t 1 = k ∧ t 2 = 3 * k + 1) ∧ ¬ (t 1 = k ∧ t 0 = 3 * k + 1)) ∧
      (¬ (t 2 = 3 * k ∧ t 0 = 3 * k + 1 ∧ t 1 = 3 * k + 1) ∧ ¬ (t 2 = k ∧ t 0 = 3 * k + 1) ∧ ¬ (t 2 = k ∧ t 1 = 3 * k + 1))) → P t :=
    fun t h h1 h2 o => by
      obtain ⟨a, b, c⟩ := h h1 h2
      fin_cases o
      · exact a
      · exact b
      · exact c
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (k = 1 ∧ q = 0) ∨ (k ≠ 1 ∧ q = 3 * (j + k + 1) + 2 - k) := by
    by_cases k = 1 <;> [exact ⟨0, .inl ⟨‹_›, rfl⟩⟩; exact ⟨_, .inr ⟨‹_›, rfl⟩⟩]
  refine Hits.of (b := 0) (Q := P) (((((Sys.even k k1).supp.weaken (Q := fun t => (∃ c : ℤ, t 0 + t 1 + t 2 = (3 * k + 1) + (3 * (j + k + 1) + 1) * c) ∧ P t)
      fun t ht => ⟨⟨0, by rw [ht.1.1]; ring⟩, hP t fun j1 k3 => ?_⟩).add
    ((Sys.evenUp (j + 1) (by omega) (2 * k)).supp.weaken fun t ht => ⟨⟨1, by rw [ht.1.1]; push_cast; ring⟩, hP t fun j1 k3 => ?_⟩)).add
    ((Sys.fill (1 / 4) (by norm_num) q (2 * k)).weaken fun t ht => ⟨?_, hP t fun j1 k3 => ?_⟩)).add
    ((Sys.fill (1 / 4) (by norm_num) (3 * (j + k + 1) - k) (2 * k + 1)).weaken fun t ht => ⟨⟨1, by rw [ht.1, ht.2.1, ht.2.2]; ring⟩, hP t fun j1 k3 => ?_⟩)) ?_ (fun v => ?_)
    (fun v h1 h2 => ?_) (fun v h => ?_) (by omega) (by omega) fun t ht => ⟨ht.1, fun e j1 k3 o => ?_⟩
  · have a := ht.2 0
    have b := ht.2 1
    have a : t 0 ≤ 2 * k := by by_contra q'; exact a (by simp only [↓reduceIte]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    have b : t 1 ≤ 2 * k := by by_contra q'; exact b (by simp only [one_ne_zero, ↓reduceIte]; rw [ite_eq_right (by omega)])
    refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
  · have b := ht.2 1
    have c := ht.2 2
    have b : 2 * k + 1 ≤ t 1 ∧ t 1 ≤ 2 * k + 2 * (j + 1 : ℕ) := by by_contra q'; exact b (by simp only [one_ne_zero, ↓reduceIte]; rw [ite_eq_right q'])
    have c : 2 * k + 1 ≤ t 2 ∧ t 2 ≤ 2 * k + 2 * (j + 1 : ℕ) := by by_contra q'; exact c (by simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; rw [ite_eq_right q'])
    have a := ht.1
    push_cast at a b c
    refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
  · rw [ht.1, ht.2.1, ht.2.2]
    rcases hq with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨0, by rw [h]; push_cast; ring⟩
    · exact ⟨1, by ring⟩
  · refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
  · refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
  · push_cast; linarith
  iterate 3
    · simp only [↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq]
      repeat' split
      all_goals first | (exfalso; omega) | (norm_num; done)
  · have := ht.2 j1 k3 (o + e)
    have e1 : o + e + 1 = o + 1 + e := by abel
    have e2 : o + e + 2 = o + 2 + e := by abel
    rwa [e1, e2] at this

end

/-- The weights for `p = 13`. -/
def thirteen : Fin 17 → Fin 3 → ℤ := ![![1, 2, 4], ![1, 3, 3], ![2, 1, 4], ![2, 4, 1], ![3, 2, 2], ![3, 3, 1], ![4, 1, 2], ![4, 10, 6], ![5, 4, 11],
  ![5, 7, 8], ![6, 6, 8], ![6, 7, 7], ![7, 8, 5], ![7, 8, 5], ![8, 5, 7], ![8, 6, 6], ![12, 5, 3]]

lemma hits_thirteen : Hits 13 8 7 fun t => ¬ (t 2 = 6 ∧ t 0 = 7 ∧ t 1 = 7) ∧ ¬ (t 2 = 2 ∧ t 0 = 7) ∧ ¬ (t 2 = 2 ∧ t 1 = 7) := by
  classical
  have r1 : ∀ d i, 0 ≤ thirteen i d ∧ thirteen i d < 13 := by decide
  have r2 : ∀ d, ∀ v : Fin 13, (univ.filter fun i => thirteen i d = (v.val : ℤ)).card ≤ 2 := by decide +kernel
  have r3 : ∀ d, ∀ v : Fin 13, 1 ≤ v.val → v.val ≤ 8 → (univ.filter fun i => thirteen i d = (v.val : ℤ)).card = 2 := by decide +kernel
  have out : ∀ d v, ¬ (0 ≤ v ∧ v < 13) → (univ.filter fun i => thirteen i d = v).card = 0 := fun d v h => by
    rw [card_eq_zero, filter_eq_empty_iff]; intro i _ e; exact h (e ▸ r1 d i)
  have big : ∀ v : ℤ, 0 ≤ v ∧ v < 13 → ∃ u : Fin 13, (u.val : ℤ) = v := fun v h => ⟨⟨v.toNat, by omega⟩, by show ((v.toNat : ℕ) : ℤ) = v; omega⟩
  refine ⟨17 / 2, fun d v => (1 / 2 : ℝ) * (univ.filter fun i => thirteen i d = v).card, 0, ?_, by norm_num, fun d v => ?_, fun d v h1 h2 => ?_, fun d v h => ?_, by norm_num, by norm_num⟩
  · refine ⟨∑ i, Finsupp.single (thirteen i) (1 / 2), fun t => ?_, fun t ht => ?_, fun d v => ?_, ?_⟩
    · rw [Finsupp.finsetSum_apply]
      exact sum_nonneg fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num
    · obtain ⟨i, hi, h⟩ := mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have := Finsupp.support_single_subset h
      rw [mem_singleton] at this
      rw [this]
      clear * -
      revert i; decide
    · beta_reduce
      rw [Finsupp.mapDomain_finsetSum, Finsupp.finsetSum_apply, card_filter, Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Finsupp.mapDomain_single, Finsupp.single_apply]
      by_cases q : thirteen i d = v
      · simp [q]
      · simp [q, Ne.symm q]
    · rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
      simp [Finsupp.sum_single_index]; norm_num
  · by_cases q : 0 ≤ v ∧ v < 13
    · obtain ⟨u, rfl⟩ := big v q
      have : ((univ.filter fun i => thirteen i d = (u.val : ℤ)).card : ℝ) ≤ 2 := by exact_mod_cast r2 d u
      beta_reduce; linarith
    · beta_reduce; rw [out d v q]; norm_num
  · obtain ⟨u, rfl⟩ := big v ⟨by omega, by omega⟩
    beta_reduce; rw [r3 d u (by omega) (by omega)]; norm_num
  · by_contra q
    exact h (by beta_reduce; rw [out d v (by omega)]; norm_num)

end MetricDimension
