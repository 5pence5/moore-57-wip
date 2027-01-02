import MetricDimension.ArcRound

/-! One round in a quotient of order `p`, where all lines that are not hit lie in three arcs. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

lemma cast_ne {p : ℕ} (a e : ℤ) (h1 : p * a < e) (h2 : e < p * (a + 1)) : ((e : ℤ) : ZMod p) ≠ 0 := fun h => by
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp h
  have p0 : (0 : ℤ) ≤ p := by positivity
  have : a < k := by by_contra q; nlinarith
  have : k < a + 1 := by by_contra q; nlinarith
  omega

lemma f11 (d : Fin 3) : d + 1 + 1 = d + 2 := by revert d; decide
lemma f12 (d : Fin 3) : d + 1 + 2 = d := by revert d; decide
lemma f21 (d : Fin 3) : d + 2 + 1 = d := by revert d; decide
lemma f22 (d : Fin 3) : d + 2 + 2 = d + 1 := by revert d; decide
lemma n10 (d : Fin 3) : d + 1 ≠ d := by revert d; decide
lemma n20 (d : Fin 3) : d + 2 ≠ d := by revert d; decide
lemma n21 (d : Fin 3) : d + 2 ≠ d + 1 := by revert d; decide

/-- A function on the directions, given from direction `d` on. -/
def at3 {A : Type} (d : Fin 3) (x y z : A) : Fin 3 → A := fun e => if e = d then x else if e = d + 1 then y else z
section
variable {A : Type} (d : Fin 3) (x y z : A)
lemma at3_0 : at3 d x y z d = x := by simp [at3]
lemma at3_1 : at3 d x y z (d + 1) = y := by simp [at3, n10]
lemma at3_2 : at3 d x y z (d + 2) = z := by simp [at3, n20, n21]
end

lemma sum3 {A : Type} [AddCommGroup A] (f : Fin 3 → A) (d : Fin 3) : f 0 + f 1 + f 2 = f d + f (d + 1) + f (d + 2) := by
  fin_cases d
  · rfl
  · show _ = f 1 + f 2 + f 0; abel
  · show _ = f 2 + f 0 + f 1; abel

open Classical in
/-- Knowledge from two properties. -/
noncomputable def mkK {C : Type} (K N : Fin 3 → C → Prop) : Know C := ⟨fun d r => decide (K d r), fun d r => decide (N d r)⟩

section
variable {C : Type} {K N : Fin 3 → C → Prop} {d : Fin 3} {r : C}
@[simp] lemma mkK_K : (mkK K N).K d r = true ↔ K d r := by simp [mkK]
@[simp] lemma mkK_N : (mkK K N).N d r = true ↔ N d r := by simp [mkK]
end

section
variable {I : Type} [Fintype I] [DecidableEq I] {L : I → I → I} {p : ℕ} {M : ℕ} {q : Fin 3 → I → ZMod p}

lemma win_none : WinK L M q (mkK (fun _ _ => False) fun _ _ => False) := by
  rintro Y ⟨l, -, l2, h⟩
  have : Y = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨d, k | k⟩ := h x hx
    · exact mkK_K.mp k
    · exact mkK_N.mp (l2 d _ k)
  subst this
  exact .probe _ ∅ (by simp) fun v hv _ => absurd hv (by simp [cls, cl])

/-- All that a strategy in the quotient uses. -/
structure Game (L : I → I → I) (M : ℕ) (q : Fin 3 → I → ZMod p) (H : ℤ) : Prop where
  latin : IsLatin L
  six : ∀ K : Finset (I × I), K.card ≤ 6 → Win (latinGraph L) M (cl (latinGraph L) K)
  sum : ∀ x, q 0 (lab L 0 x) + q 1 (lab L 1 x) + q 2 (lab L 2 x) = 0
  round : ∀ (S : ℤ) (P : (Fin 3 → ℤ) → Prop), Hits p H S P → ∀ c : Fin 3 → ZMod p, c 0 + c 1 + c 2 + S = 0 →
    Round L M q (fun d => {r | ∀ v : ℤ, 1 ≤ v → v ≤ H → r ≠ c d + v})
      {r | r 0 + r 1 + r 2 = 0 ∧ ∃ t, P t ∧ ∀ d, r d = c d + t d ∧ ∀ v : ℤ, 1 ≤ v → v ≤ H → r d = c d + v → t d = v}

variable {H : ℤ} {m : ℕ}

lemma unhit [NeZero p] (hp : (p : ℤ) = H + 1 + m) (H0 : 0 ≤ H) {c r : ZMod p} (h : ∀ v : ℤ, 1 ≤ v → v ≤ H → r ≠ c + v) : ∃ j : ℤ, 0 ≤ j ∧ j ≤ m ∧ r = c - j := by
  have p0 : (0 : ℤ) < p := by omega
  have a := Int.emod_nonneg ((c - r).cast : ℤ) p0.ne'
  have b := Int.emod_lt_of_pos ((c - r).cast : ℤ) p0
  have e : ((((c - r).cast : ℤ) % p : ℤ) : ZMod p) = c - r := by simp
  refine ⟨((c - r).cast : ℤ) % p, a, ?_, by rw [e]; ring⟩
  by_contra n
  refine h (p - ((c - r).cast : ℤ) % p) (by omega) (by omega) ?_
  rw [Int.cast_sub, e]; simp

/-- **A round after which each answer leaves one named line, or nothing.** -/
theorem arc_step [NeZero p] (g : Game L M q H) (hp : (p : ℤ) = H + 1 + m) (H0 : 0 ≤ H) {S : ℤ} {P : (Fin 3 → ℤ) → Prop} (hh : Hits p H S P) (c : Fin 3 → ZMod p)
    (hc : c 0 + c 1 + c 2 + S = 0) (K N : Fin 3 → ZMod p → Prop)
    (h1 : ∀ d r, K d r → ∀ j : ℤ, 0 ≤ j → j ≤ m → r ≠ c d - j)
    (h2 : ∀ d r, N d r ∨ K d r → ∃ s', WinK L M q s' ∧ ∀ j k : ℤ, 0 ≤ j → j ≤ m → 0 ≤ k → k ≤ m →
      r + (c (d + 1) - j) + (c (d + 2) - k) = 0 → s'.N d r ∧ s'.K (d + 1) (c (d + 1) - j) ∧ s'.K (d + 2) (c (d + 2) - k))
    (h3 : ∀ r t : Fin 3 → _, r 0 + r 1 + r 2 = 0 → P t → (∀ d, r d = c d + t d ∧ ∀ v : ℤ, 1 ≤ v → v ≤ H → r d = c d + v → t d = v) →
      ∀ d e, d ≠ e → K d (r d) → K e (r e) →
      (∃ j k : ℤ, 0 ≤ j ∧ j ≤ m ∧ 0 ≤ k ∧ k ≤ m ∧ r d + (c (d + 1) - j) + (c (d + 2) - k) = 0) →
      (∃ j k : ℤ, 0 ≤ j ∧ j ≤ m ∧ 0 ≤ k ∧ k ≤ m ∧ r e + (c (e + 1) - j) + (c (e + 2) - k) = 0) → False) : WinK L M q (mkK K N) := by
  have out : ∀ {d r}, K d r → ¬ (∀ v : ℤ, 1 ≤ v → v ≤ H → r ≠ c d + v) := fun {d r} k u => by
    obtain ⟨j, a, b, e⟩ := unhit hp H0 u
    exact h1 d r k j a b e
  have two : ∀ {t : Fin 3 → ZMod p} {d}, t 0 + t 1 + t 2 = 0 → (∀ e, e ≠ d → ∀ v : ℤ, 1 ≤ v → v ≤ H → t e ≠ c e + v) →
      ∃ j k : ℤ, 0 ≤ j ∧ j ≤ m ∧ 0 ≤ k ∧ k ≤ m ∧ t d + (c (d + 1) - j) + (c (d + 2) - k) = 0 ∧ t (d + 1) = c (d + 1) - j ∧ t (d + 2) = c (d + 2) - k := fun {t d} s u => by
    obtain ⟨j, a, b, e⟩ := unhit hp H0 (u (d + 1) (n10 d))
    obtain ⟨k, a', b', e'⟩ := unhit hp H0 (u (d + 2) (n20 d))
    exact ⟨j, k, a, b, a', b', by rw [← e, ← e', ← sum3]; exact s, e, e'⟩
  have rest : ∀ {s' : Know (ZMod p)} {t : Fin 3 → ZMod p} {d}, s'.K (d + 1) (t (d + 1)) → s'.K (d + 2) (t (d + 2)) → ∀ e, e ≠ d → s'.K e (t e) := fun {s' t d} a b e ed => by
    rcases three_cov d e with rfl | rfl | rfl
    · exact absurd rfl ed
    · exact a
    · exact b
  refine WinK.step g.latin (g.round S P hh c hc) g.six (ok := fun t => t 0 + t 1 + t 2 = 0) g.sum _
    ⟨_, win_none, fun t _ u ⟨d, k⟩ => absurd (u d) (out (mkK_K.mp k))⟩ (fun d r => ?_) fun r ⟨r0, t, ht, hr⟩ => ?_
  · by_cases nk : N d r ∨ K d r
    · obtain ⟨s', w, h⟩ := h2 d r nk
      refine ⟨s', w, fun t t0 td u _ => ?_⟩
      obtain ⟨j, k, a, b, a', b', z, e, e'⟩ := two t0 u
      rw [td] at z
      obtain ⟨x1, x2, x3⟩ := h j k a b a' b' z
      exact ⟨x1, rest (by rw [e]; exact x2) (by rw [e']; exact x3)⟩
    · refine ⟨_, win_none, fun t t0 td u h => absurd ?_ nk⟩
      rcases h with h | ⟨e, h⟩
      · exact .inl (mkK_N.mp h)
      · by_cases ed : e = d
        · subst ed; exact .inr (td ▸ mkK_K.mp h)
        · exact absurd (u e ed) (out (mkK_K.mp h))
  · let V : Fin 3 → Prop := fun d => K d (r d) ∧ ∃ j k : ℤ, 0 ≤ j ∧ j ≤ m ∧ 0 ≤ k ∧ k ≤ m ∧ r d + (c (d + 1) - j) + (c (d + 2) - k) = 0
    have isV : ∀ d (t' : Fin 3 → ZMod p), t' 0 + t' 1 + t' 2 = 0 → t' d = r d → (∀ e, e ≠ d → t' e ∈ {r | ∀ v : ℤ, 1 ≤ v → v ≤ H → r ≠ c e + v}) →
        (∃ e, (mkK K N).K e (t' e)) → V d := fun d t' s e u ⟨f, k⟩ => by
      have k := mkK_K.mp k
      obtain ⟨j, k', a, b, a', b', z, _⟩ := two s u
      by_cases fd : f = d
      · subst fd; exact ⟨e ▸ k, j, k', a, b, a', b', by rw [← e]; exact z⟩
      · exact absurd (u f fd) (out k)
    by_cases ex : ∃ d, V d
    · obtain ⟨d, kd, vd⟩ := ex
      obtain ⟨s', w, h⟩ := h2 d (r d) (.inr kd)
      refine ⟨s', w, fun e t' s et u kk => ?_⟩
      obtain ⟨ke, ve⟩ := isV e t' s et u kk
      have : e = d := by
        by_contra ne
        exact h3 r t r0 ht hr e d ne ke kd ve vd
      subst this
      obtain ⟨j, k, a, b, a', b', z, y, y'⟩ := two s u
      rw [et] at z
      obtain ⟨x1, x2, x3⟩ := h j k a b a' b' z
      exact ⟨x1, rest (by rw [y]; exact x2) (by rw [y']; exact x3)⟩
    · exact ⟨_, win_none, fun d t' s e u k => absurd ⟨d, isV d t' s e u k⟩ ex⟩

/-- The target is on the named line `x` in direction `d`, and its next line is in one of `n` classes from `a` on. -/
def TK (d : Fin 3) (x a : ZMod p) (n : ℤ) : Fin 3 → ZMod p → Prop :=
  at3 d (fun _ => False) (fun r => ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ r = a + i) fun r => ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ r = -x - a - i
def TN (d : Fin 3) (x : ZMod p) : Fin 3 → ZMod p → Prop := at3 d (fun r => r = x) (fun _ => False) fun _ => False

/-- A round after which each answer leaves a short arc on one named line. -/
theorem arc_step2 [NeZero p] (g : Game L M q H) (hp : (p : ℤ) = H + 1 + m) (Hm : (m : ℤ) ≤ H) (m1 : 1 ≤ m)
    (win : ∀ d x a, WinK L M q (mkK (TK d x a m) (TN d x))) {S : ℤ} {P : (Fin 3 → ℤ) → Prop} (hh : Hits p H S P) (c : Fin 3 → ZMod p)
    (hc : c 0 + c 1 + c 2 + S = 0) (K N : Fin 3 → ZMod p → Prop)
    (h1 : ∀ d r, K d r → ∀ j : ℤ, 0 ≤ j → j ≤ m → r ≠ c d - j)
    (h2 : ∀ d r, N d r ∨ K d r → r + c (d + 1) + c (d + 2) ≠ (m : ℤ))
    (h3 : ∀ r t : Fin 3 → _, r 0 + r 1 + r 2 = 0 → P t → (∀ d, r d = c d + t d ∧ ∀ v : ℤ, 1 ≤ v → v ≤ H → r d = c d + v → t d = v) →
      ∀ d e, d ≠ e → K d (r d) → K e (r e) →
      (∃ j k : ℤ, 0 ≤ j ∧ j ≤ m ∧ 0 ≤ k ∧ k ≤ m ∧ r d + (c (d + 1) - j) + (c (d + 2) - k) = 0) →
      (∃ j k : ℤ, 0 ≤ j ∧ j ≤ m ∧ 0 ≤ k ∧ k ≤ m ∧ r e + (c (e + 1) - j) + (c (e + 2) - k) = 0) → False) : WinK L M q (mkK K N) := by
  refine arc_step g hp (by omega) hh c hc K N h1 (fun d r nk => ?_) h3
  have n := h2 d r nk
  have key : ∀ z : ℤ, (∀ j k : ℤ, 0 ≤ j → j ≤ m → 0 ≤ k → k ≤ m → r + (c (d + 1) - j) + (c (d + 2) - k) = 0 → z ≤ j ∧ j ≤ z + m - 1) →
      ∃ s', WinK L M q s' ∧ ∀ j k : ℤ, 0 ≤ j → j ≤ m → 0 ≤ k → k ≤ m →
      r + (c (d + 1) - j) + (c (d + 2) - k) = 0 → s'.N d r ∧ s'.K (d + 1) (c (d + 1) - j) ∧ s'.K (d + 2) (c (d + 2) - k) := fun z hz => by
    refine ⟨_, win d r (c (d + 1) - (z + m - 1 : ℤ)), fun j k a b a' b' e => ?_⟩
    obtain ⟨u, v⟩ := hz j k a b a' b' e
    refine ⟨mkK_N.mpr ?_, mkK_K.mpr ?_, mkK_K.mpr ?_⟩
    · rw [TN, at3_0]
    · rw [TK, at3_1]; exact ⟨z + m - 1 - j, by omega, by omega, by push_cast; ring⟩
    · rw [TK, at3_2]; exact ⟨z + m - 1 - j, by omega, by omega, by push_cast; linear_combination e⟩
  by_cases sm : ∃ j k : ℤ, 0 ≤ j ∧ j ≤ m ∧ 0 ≤ k ∧ k ≤ m ∧ r + (c (d + 1) - j) + (c (d + 2) - k) = 0
  · obtain ⟨j, k, a, b, a', b', e⟩ := sm
    have same : ∀ j' k' : ℤ, 0 ≤ j' → j' ≤ m → 0 ≤ k' → k' ≤ m → r + (c (d + 1) - j') + (c (d + 2) - k') = 0 → j' + k' = j + k := fun j' k' x1 x2 x3 x4 e' => by
      have z : ((j' + k' - j - k : ℤ) : ZMod p) = 0 := by push_cast; linear_combination e - e'
      by_contra ne
      rcases lt_or_gt_of_ne ne with l | l
      · exact cast_ne (-1) _ (by omega) (by omega) z
      · exact cast_ne 0 _ (by omega) (by omega) z
    have jk : j + k ≠ m := fun x => n (by rw [← x]; push_cast; linear_combination e)
    rcases lt_or_gt_of_ne jk with l | l
    · exact key 0 fun j' k' x1 x2 x3 x4 e' => by have := same j' k' x1 x2 x3 x4 e'; omega
    · exact key 1 fun j' k' x1 x2 x3 x4 e' => by have := same j' k' x1 x2 x3 x4 e'; omega
  · exact key 0 fun j k a b a' b' e => absurd ⟨j, k, a, b, a', b', e⟩ sm

end

end MetricDimension
