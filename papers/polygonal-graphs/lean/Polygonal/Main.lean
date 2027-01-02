import Polygonal.Graph

/-! # Polygonal graphs of every degree and every girth -/
set_option linter.unusedSectionVars false
namespace Polygonal
open Finset

section alt
variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module R V]
variable {q : R}

lemma alt_ne {a b : ι} (h : a ≠ b) (n : ℕ) : alt a b n ≠ alt a b (n + 1) := by
  unfold alt
  rcases Nat.even_or_odd n with e | e
  · have : ¬ Even (n + 1) := Nat.not_even_iff_odd.2 e.add_one
    simp [e, this, h]
  · have : Even (n + 1) := e.add_one
    have h2 : ¬ Even n := Nat.not_even_iff_odd.2 e
    simp [h2, this, h.symm]

lemma alt_add_two (a b : ι) (n : ℕ) : alt a b (n + 2) = alt a b n := by
  unfold alt; simp [Nat.even_add]

lemma alt_or (a b : ι) (n : ℕ) :
    (alt a b n = a ∧ alt a b (n + 1) = b) ∨ (alt a b n = b ∧ alt a b (n + 1) = a) := by
  unfold alt
  rcases Nat.even_or_odd n with e | e
  · have : ¬ Even (n + 1) := Nat.not_even_iff_odd.2 e.add_one
    simp [e, this]
  · have : Even (n + 1) := e.add_one
    have h2 : ¬ Even n := Nat.not_even_iff_odd.2 e
    simp [h2, this]

lemma alt_state (e : ι → V) {a b : ι} (h : a ≠ b) (n : ℕ) :
    fr q e (alt a b) (n + 1) (alt a b (n + 1)) = U q (n + 2) • e a + U q (n + 1) • e b ∧
    fr q e (alt a b) (n + 1) (alt a b n) = -(U q (n + 1) • e a + U q n • e b) ∧
    dp q e (alt a b) (n + 1)
      = (∑ i ∈ range (n + 1), U q (i + 1)) • e a + (∑ i ∈ range (n + 1), U q i) • e b ∧
    ∀ j, j ≠ a → j ≠ b → fr q e (alt a b) (n + 1) j = e j + q • dp q e (alt a b) (n + 1) := by
  induction n with
  | zero =>
    have h0 : alt a b 0 = a := rfl
    have h1 : alt a b 1 = b := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [fr, zero_add, h0, h1, step_ne _ h.symm, U]; simp [add_comm]
    · simp [fr, h0, U]
    · simp [dp, fr, h0, U]
    · intro j hj _
      simp [fr, dp, h0, step_ne _ hj]
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have d : dp q e (alt a b) (n + 1 + 1)
        = dp q e (alt a b) (n + 1) + fr q e (alt a b) (n + 1) (alt a b (n + 1)) := rfl
    have f : fr q e (alt a b) (n + 1 + 1)
        = step q (fr q e (alt a b) (n + 1)) (alt a b (n + 1)) := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [f, alt_add_two, step_ne _ (alt_ne h n), i1, i2]
      simp only [U, smul_add, smul_smul, sub_smul, neg_add]; module
    · rw [f, step_self, i1]
    · rw [d, i3, i1, sum_range_succ (fun i => U q (i + 1)) (n + 1),
        sum_range_succ (fun i => U q i) (n + 1)]; module
    · intro j ha hb
      have : j ≠ alt a b (n + 1) := by
        rcases alt_or a b n with h' | h' <;> rw [h'.2] <;> assumption
      rw [f, step_ne _ this, i4 j ha hb, d, smul_add, add_assoc]
end alt

variable {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the coefficients that have to stay apart -/
def Sm (m : ℕ) (ι : Type) [DecidableEq ι] : Set (Ar m) :=
  {a | ∃ w : ℕ → ι, ∃ n ≤ m, ∃ j, a = cf (qA m) w n j}

lemma Sm_finite (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] : (Sm m ι).Finite := by
  let F : (Fin m → ι) × Fin (m + 1) × ι → Ar m := fun p =>
    cf (qA m) (fun k => if h : k < m then p.1 ⟨k, h⟩ else p.2.2) p.2.1 p.2.2
  refine (Set.finite_range F).subset ?_
  rintro _ ⟨w, n, hn, j, rfl⟩
  refine ⟨(fun i => w i, ⟨n, by omega⟩, j), ?_⟩
  exact (dp_congr _ fun k hk => by simp [show k < m by omega]).2

section ring
variable {R : Type} [CommRing R] [Nontrivial R] (σ : Ar m →+* R)
  (hσ : ∀ a ∈ Sm m ι, ∀ b ∈ Sm m ι, σ a = σ b → a = b)
include hσ

lemma sep {w w' : ℕ → ι} {n n' : ℕ} (hn : n ≤ m) (hn' : n' ≤ m) {j : ι}
    (h : cf (σ (qA m)) w n j = cf (σ (qA m)) w' n' j) :
    cf (qr m) w n j = cf (qr m) w' n' j := by
  rw [← cf_map, ← cf_map] at h
  have := congrArg (Ar m).val.toRingHom (hσ _ ⟨w, n, hn, j, rfl⟩ _ ⟨w', n', hn', j, rfl⟩ h)
  rw [cf_map, cf_map] at this
  exact this

/-- Two walks from one vertex in different directions meet first after `m` steps in all. -/
lemma meet (hm : 3 ≤ m) {x : ι → R} {e : ι → (ι → R)} {he} {w w' : ℕ → ι}
    (hw : ∀ n, w n ≠ w (n + 1)) (hw' : ∀ n, w' n ≠ w' (n + 1)) (h0 : w 0 ≠ w' 0)
    {a b : ℕ} (hb : b ≤ 1) (hpos : 0 < 2 * a + b) (hle : 2 * a + b ≤ m)
    (h : pt (σ (qA m)) x e he w (a + b) = pt (σ (qA m)) x e he w' a) :
    2 * a + b = m ∧ (∀ k < a + b, w k = alt (w 0) (w' 0) k) ∧
      ∀ k < a, w' k = alt (w' 0) (w 0) k := by
  have hc : ∀ j, cf (qr m) w (a + b) j = cf (qr m) w' a j := by
    intro j
    apply sep σ hσ (by omega) (by omega)
    have h1 := mk_eq h
    rw [sub_right_inj, dp_eq_sum, dp_eq_sum, ← sub_eq_zero, ← sum_sub_distrib] at h1
    simp only [← sub_smul] at h1
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 he _ h1 j)
  have hU : ∀ s, 1 ≤ s → s + 1 ≤ (m + 1) / 2 → 0 < U (qr m) s :=
    fun s h1 h2 => U_pos hm h1 (by omega)
  have hU' : ∀ s, s + 1 ≤ (m + 1) / 2 → 0 ≤ U (qr m) s := by
    intro s h2
    rcases Nat.eq_zero_or_pos s with rfl | h1
    · simp [U]
    · exact (hU s h1 h2).le
  have hW : ∀ s, s + 2 ≤ (m + 1) / 2 → 1 ≤ W (qr m) s := fun s h2 => W_ge hm (by omega)
  let g (a b : ι) : ι → ℝ := fun i => (if i = a then (1 : ℝ) else 0) - if i = b then 1 else 0
  have ga : ∀ a b : ι, a ≠ b → g a b a = 1 := fun a b h => by simp [g, h]
  have gb : ∀ a b : ι, a ≠ b → g a b b = -1 := fun a b h => by simp [g, h.symm]
  have gz : ∀ a b j : ι, j ≠ a → j ≠ b → g a b j = 0 := fun a b j h h' => by simp [g, h, h']
  have gg : ∀ a b j : ι, j ≠ a → -1 ≤ g a b j := fun a b j h => by
    simp only [g, ite_eq_right h]; split_ifs <;> norm_num
  have e1 := cf_sub (q := qr m) w (a + b) (w 0) (w' 0)
  have e2 := cf_sub (q := qr m) w' a (w' 0) (w 0)
  have l1 := dp_ge hU' hW (ga _ _ h0) (gg (w 0) (w' 0)) hw (n := a + b) (by omega)
  have l2 := dp_ge hU' hW (ga _ _ h0.symm) (gg (w' 0) (w 0)) hw' (n := a) (by omega)
  have e3 : dp (qr m) (g (w 0) (w' 0)) w (a + b) + dp (qr m) (g (w' 0) (w 0)) w' a = 0 := by
    change dp (qr m) _ w (a + b) + dp (qr m) _ w' a = 0
    rw [e1, e2, hc, hc]; ring
  have hlen : 2 * a + b = m := by
    by_contra hne
    have := U_sum_pos hm hb hpos (by omega)
    linarith
  have hz := U_sum_zero hm hlen
  exact ⟨hlen,
    dp_eq hU hW (ga _ _ h0) (gb _ _ h0) (gz _ _) hw (n := a + b) (by omega) (by linarith),
    dp_eq hU hW (ga _ _ h0.symm) (gb _ _ h0.symm) (gz _ _) hw' (n := a) (by omega) (by linarith)⟩

/-- A walk on `ℤ` without backtracking: forward and backward words from any place. -/
lemma words {c : ℤ → Vtx R ι} (hc : ∀ n, (G (σ (qA m)) ι).Adj (c n) (c (n + 1)))
    (hb : ∀ n, c n ≠ c (n + 2)) (t : ℤ) {x e he} (ht : c t = mk x e he) :
    ∃ w w' : ℕ → ι, (∀ n, w n ≠ w (n + 1)) ∧ (∀ n, w' n ≠ w' (n + 1)) ∧ w 0 ≠ w' 0 ∧
      (∀ n : ℕ, c (t + n) = pt (σ (qA m)) x e he w n) ∧
      ∀ n : ℕ, c (t - n) = pt (σ (qA m)) x e he w' n := by
  obtain ⟨w, hw⟩ := exists_word (q := σ (qA m)) (fun n : ℕ => c (t + n))
    (fun n => by have := hc (t + n); push_cast; rwa [← add_assoc]) x e he (by simpa using ht)
  obtain ⟨w', hw'⟩ := exists_word (q := σ (qA m)) (fun n : ℕ => c (t - n))
    (fun n => by
      have := (hc (t - (n + 1))).symm
      rw [show t - ((n:ℤ) + 1) + 1 = t - n by ring] at this; push_cast; exact this)
    x e he (by simpa using ht)
  refine ⟨w, w', fun n => pt_ne (q := σ (qA m)) x e he w n ?_,
    fun n => pt_ne (q := σ (qA m)) x e he w' n ?_, ?_, hw, hw'⟩
  · rw [← hw, ← hw]; have := hb (t + n); push_cast; rwa [← add_assoc]
  · rw [← hw', ← hw']; have := (hb (t - (n + 2))).symm
    rw [show t - ((n:ℤ) + 2) + 2 = t - n by ring] at this; push_cast; exact this
  · intro h
    have h1 := hw 1
    have h2 := hw' 1
    have h3 : pt (σ (qA m)) x e he w 1 = pt (σ (qA m)) x e he w' 1 :=
      pt_congr x e he fun k hk => by obtain rfl : k = 0 := by omega
                                     exact h
    have h4 := hb (t - 1)
    apply h4
    rw [show t - 1 + 2 = t + 1 by ring]
    simpa using h2.trans (h3.symm.trans h1.symm)

/-- No closed part shorter than `m`. -/
lemma no_short (hm : 3 ≤ m) {c : ℤ → Vtx R ι}
    (hc : ∀ n, (G (σ (qA m)) ι).Adj (c n) (c (n + 1)))
    (hb : ∀ n, c n ≠ c (n + 2)) {i : ℤ} {l : ℕ} (hl : 0 < l) (h : c i = c (i + l)) : m ≤ l := by
  by_contra hlt
  obtain ⟨x, e, he, ht⟩ := exists_mk (c (i + (l / 2 : ℕ)))
  obtain ⟨w, w', h1, h2, h3, h4, h5⟩ := words σ hσ hc hb _ ht
  have := (meet σ hσ hm h1 h2 h3 (a := l / 2) (b := l % 2) (by omega) (by omega) (by omega) (by
    rw [← h4, ← h5]
    rw [show i + ((l / 2 : ℕ) : ℤ) + ((l / 2 + l % 2 : ℕ) : ℤ) = i + l by omega,
      show i + ((l / 2 : ℕ) : ℤ) - ((l / 2 : ℕ) : ℤ) = i by ring]
    exact h.symm)).1
  omega

omit hσ in
lemma two_ne {l : ℕ} (hl : 3 ≤ l) : ((2 : ℕ) : ZMod l) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h; have := Nat.le_of_dvd (by norm_num) h; omega

lemma cyc_ge (hm : 3 ≤ m) {l : ℕ} (hl : 3 ≤ l) {c : ZMod l → Vtx R ι}
    (hc : ∀ i, (G (σ (qA m)) ι).Adj (c i) (c (i + 1))) (hi : Function.Injective c) : m ≤ l := by
  apply no_short σ hσ hm (c := fun n : ℤ => c n) (i := 0)
  case hc => intro n; push_cast; exact hc _
  case hb =>
    intro n h
    have := hi h
    push_cast at this
    exact two_ne hl (by simpa using this)
  case hl => omega
  case h => simp

/-- **Existence and uniqueness of the cycle.** -/
theorem unique_cycle (hm : 3 ≤ m) (u v w : Vtx R ι) (huv : (G (σ (qA m)) ι).Adj u v)
    (hvw : (G (σ (qA m)) ι).Adj v w) (huw : u ≠ w) :
    ∃! c : ZMod m → Vtx R ι, c (-1) = u ∧ c 0 = v ∧ c 1 = w ∧ Function.Injective c ∧
      ∀ i, (G (σ (qA m)) ι).Adj (c i) (c (i + 1)) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨x, e, he, rfl⟩ := exists_mk v
  obtain ⟨a, rfl⟩ := adj_iff.1 hvw
  obtain ⟨b, rfl⟩ := adj_iff.1 huv.symm
  have hab : a ≠ b := by rintro rfl; exact huw rfl
  set q := σ (qA m) with hq
  have Uq : ∀ n, U q n = σ (U (qA m) n) := fun n => (U_map σ _ n).symm
  have Uv : ∀ n, ((U (qA m) n : Ar m) : ℝ) = U (qr m) n := fun n =>
    U_map (Ar m).val.toRingHom (qA m) n
  have um : U q m = 0 := by
    rw [Uq, show U (qA m) m = 0 from Subtype.ext (by rw [Uv, U_m hm]; rfl), map_zero]
  have us : U q (m + 1) = 1 := by
    rw [Uq, show U (qA m) (m + 1) = 1 from Subtype.ext (by rw [Uv, U_succ hm]; rfl), map_one]
  have up : U q (m - 1) = -1 := by
    rw [Uq, show U (qA m) (m - 1) = -1 from Subtype.ext (by rw [Uv, U_pred hm]; rfl), map_neg,
      map_one]
  have uz : ∑ i ∈ range m, U q i = 0 := by
    simp only [Uq]
    rw [← map_sum, show ∑ i ∈ range m, U (qA m) i = 0 from
      Subtype.ext (by push_cast; simp only [Uv]; exact U_sum_range hm), map_zero]
  have uz' : ∑ i ∈ range m, U q (i + 1) = 0 := by
    have := sum_range_succ' (fun i => U q i) m
    rw [sum_range_succ, uz, um] at this
    simpa [U] using this.symm
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨s1, s2, s3, s4⟩ := alt_state (q := q) e hab k
  rw [← hk] at s1 s2 s3 s4
  rw [show k + 2 = m + 1 by omega, us, um, one_smul, zero_smul,
    add_zero] at s1
  rw [show k = m - 1 by omega, um, up] at s2
  rw [uz, uz', zero_smul, zero_smul, add_zero] at s3
  simp only [s3, smul_zero, add_zero] at s4
  set P := pt q x e he (alt a b) with hP
  have P0 : P 0 = mk x e he := pt_zero ..
  have Pm : P m = P 0 := by
    rw [P0]
    refine mk_congr (by rw [s3, sub_zero]) (Set.Subset.antisymm ?_ ?_)
    · rintro _ ⟨j, rfl⟩
      by_cases h1 : j = alt a b m
      · rw [h1, s1]; exact ⟨_, rfl⟩
      · by_cases h2 : j = alt a b (m - 1)
        · rw [h2, s2]; exact ⟨b, by simp⟩
        · have h3 := alt_or a b (m - 1)
          rw [show m - 1 + 1 = m by omega] at h3
          refine ⟨j, (s4 j ?_ ?_).symm⟩ <;> rintro rfl <;> rcases h3 with h3 | h3 <;>
            simp_all
    · rintro _ ⟨j, rfl⟩
      by_cases h1 : j = a
      · exact ⟨_, s1.trans (by rw [h1])⟩
      · by_cases h2 : j = b
        · exact ⟨_, s2.trans (by rw [h2]; simp)⟩
        · exact ⟨j, s4 j h1 h2⟩
  have P1 : P 1 = mk (x - e a) (step q e a) (step_li he a) :=
    mk_congr (by simp [dp, fr, alt]) (by simp [fr, alt])
  have Pl : P (m - 1) = mk (x - e b) (step q e b) (step_li he b) := by
    have h1 : (G q ι).Adj (P (m - 1)) (P 0) := by
      rw [← Pm]; have := pt_adj (q := q) x e he (alt a b) (m - 1)
      rwa [show m - 1 + 1 = m by omega] at this
    rw [P0] at h1
    obtain ⟨i, hi⟩ := adj_iff.1 h1.symm
    have h2 := mk_eq hi
    have h3 : dp q e (alt a b) m
        = dp q e (alt a b) (m - 1) + fr q e (alt a b) (m - 1) (alt a b (m - 1)) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rfl
    have h4 : fr q e (alt a b) (m - 1) (alt a b (m - 1)) = - e b := by
      have h5 : fr q e (alt a b) m (alt a b (m - 1))
          = - fr q e (alt a b) (m - 1) (alt a b (m - 1)) := by
        conv_lhs => rw [show fr q e (alt a b) m = fr q e (alt a b) ((m - 1) + 1) by
          rw [show m - 1 + 1 = m by omega]]
        exact step_self _ _
      rw [s2] at h5
      rw [← neg_eq_iff_eq_neg.2 h5]; simp
    rw [s3, h4] at h3
    have h5 : e i = e b := by
      rw [sub_right_inj] at h2
      rw [← h2]; exact (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h3.symm))
    rw [hi, he.injective h5]
  have hinjP : ∀ n, P n ≠ P (n + 2) := by
    intro n h
    have h1 := mk_eq h
    rw [sub_right_inj] at h1
    have h2 : dp q e (alt a b) (n + 2) = dp q e (alt a b) n
        + (fr q e (alt a b) n (alt a b n) + step q (fr q e (alt a b) n) (alt a b n) (alt a b (n + 1))) := by
      simp only [dp, fr, add_assoc]
    rw [h2, left_eq_add, step_ne _ (alt_ne hab n).symm] at h1
    have li := fr_li (q := q) he (alt a b) n
    have hne := alt_ne hab n
    generalize alt a b n = i at *
    generalize alt a b (n + 1) = j at *
    have h3 := Fintype.linearIndependent_iff.1 li
      (Pi.single i (1 + q) + Pi.single j 1) (by
        simp only [Pi.add_apply, add_smul, sum_add_distrib]
        simp only [Pi.single_apply, ite_smul, zero_smul, sum_ite_eq', mem_univ, if_true]
        rw [← h1]; module) j
    simp [hne.symm] at h3
  have hval : ∀ z : ZMod m, (z + 1).val = if z.val + 1 = m then 0 else z.val + 1 := by
    intro z
    have hz := ZMod.val_lt z
    rw [ZMod.val_add, ZMod.val_one'' (by omega)]
    split_ifs with h
    · rw [h]; exact Nat.mod_self m
    · exact Nat.mod_eq_of_lt (by omega)
  let c : ZMod m → Vtx R ι := fun z => P z.val
  have cn : ∀ z : ZMod m, c (z + 1) = P (z.val + 1) := by
    intro z
    simp only [c, hval]; split_ifs with h
    · rw [h, Pm]
    · rfl
  have cadj : ∀ i, (G q ι).Adj (c i) (c (i + 1)) := by
    intro z; rw [cn]; exact pt_adj ..
  have c0 : c 0 = mk x e he := by simp [c, P0]
  have c1 : c 1 = mk (x - e a) (step q e a) (step_li he a) := by
    have := cn 0; rw [zero_add, ZMod.val_zero, zero_add, P1] at this; exact this
  have cm : c (-1) = mk (x - e b) (step q e b) (step_li he b) := by
    have h1 : (-1 : ZMod m).val = m - 1 := by
      subst hk; exact ZMod.val_neg_one k
    simp only [c, h1, Pl]
  have cb : ∀ z, c z ≠ c (z + 2) := by
    intro z
    have h2 : z + 2 = (z + 1) + 1 := by ring
    rw [h2, cn, hval]
    by_cases h : z.val + 1 = m
    · rw [ite_eq_left h]
      have h3 : z = -1 := by
        apply ZMod.val_injective m
        subst hk; rw [ZMod.val_neg_one]; omega
      rw [h3, cm, zero_add, P1]
      intro h4
      exact hab (he.injective (by simpa using (mk_eq h4).symm))
    · rw [ite_eq_right h]; exact hinjP _
  have cinj : Function.Injective c := by
    have main : ∀ i j : ZMod m, i.val < j.val → c i ≠ c j := by
      intro i j hij h
      have hj := ZMod.val_lt j
      have := no_short σ hσ hm (c := fun n : ℤ => c n) (i := i.val) (l := j.val - i.val)
        (fun n => by push_cast; exact cadj _) (fun n => by push_cast; exact cb _) (by omega) (by
          rw [show ((i.val : ℤ) + ((j.val - i.val : ℕ) : ℤ)) = (j.val : ℤ) by omega]
          simpa using h)
      omega
    intro i j h
    rcases lt_trichotomy i.val j.val with h1 | h1 | h1
    · exact absurd h (main _ _ h1)
    · exact ZMod.val_injective m h1
    · exact absurd h.symm (main _ _ h1)
  -- any such cycle agrees with the word description
  have det : ∀ d : ZMod m → Vtx R ι, d (-1) = mk (x - e b) (step q e b) (step_li he b) →
      d 0 = mk x e he → d 1 = mk (x - e a) (step q e a) (step_li he a) → Function.Injective d →
      (∀ i, (G q ι).Adj (d i) (d (i + 1))) → 
      (∀ n < m / 2 + m % 2 + 1, d (n : ℕ) = pt q x e he (alt a b) n) ∧
      ∀ n < m / 2 + 1, d (-(n : ℕ)) = pt q x e he (alt b a) n := by
    intro d dm d0 d1 di da
    obtain ⟨w, w', h1, h2, h3, h4, h5⟩ := words σ hσ (c := fun n : ℤ => d n)
      (fun n => by push_cast; exact da _)
      (fun n h => by
        have := di h
        push_cast at this
        exact two_ne hm (by simpa using this)) 0 (x := x) (e := e) (he := he) (by simpa using d0)
    have w0 : w 0 = a := by
      have := h4 1
      simp only [zero_add, Nat.cast_one, Int.cast_one, d1] at this
      have := mk_eq this
      simp only [dp, fr, zero_add, sub_right_inj] at this
      exact (he.injective this).symm
    have w0' : w' 0 = b := by
      have := h5 1
      simp only [zero_sub, Nat.cast_one, Int.cast_neg, Int.cast_one, dm] at this
      have := mk_eq this
      simp only [dp, fr, zero_add, sub_right_inj] at this
      exact (he.injective this).symm
    obtain ⟨-, k1, k2⟩ := meet σ hσ hm h1 h2 h3 (a := m / 2) (b := m % 2) (he := he) (x := x)
      (by omega) (by omega) (by omega) (by
        rw [← h4, ← h5]
        congr 1
        have : ((m / 2 + m % 2 : ℕ) : ZMod m) = -((m / 2 : ℕ) : ZMod m) := by
          rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add,
            show m / 2 + m % 2 + m / 2 = m by omega, ZMod.natCast_self]
        simpa only [zero_add, zero_sub, Int.cast_neg, Int.cast_natCast] using this)
    rw [w0, w0'] at k1 k2
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · have := h4 n
      simp only [zero_add, Int.cast_natCast] at this
      rw [this]; exact pt_congr x e he fun i hi => k1 i (by omega)
    · have := h5 n
      simp only [zero_sub, Int.cast_neg, Int.cast_natCast] at this
      rw [this]; exact pt_congr x e he fun i hi => k2 i (by omega)
  refine ⟨c, ⟨cm, c0, c1, cinj, cadj⟩, ?_⟩
  rintro d ⟨dm, d0, d1, di, da⟩
  obtain ⟨p1, p2⟩ := det d dm d0 d1 di da
  obtain ⟨q1, q2⟩ := det c cm c0 c1 cinj cadj
  funext z
  by_cases h : z.val < m / 2 + m % 2 + 1
  · have a1 := p1 _ h; have a2 := q1 _ h
    rw [ZMod.natCast_zmod_val] at a1 a2; rw [a1, a2]
  · have hz := ZMod.val_lt z
    have h' : m - z.val < m / 2 + 1 := by omega
    have a1 := p2 _ h'; have a2 := q2 _ h'
    have e1 : (-((m - z.val : ℕ) : ZMod m)) = z := by
      rw [Nat.cast_sub hz.le, ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
    rw [e1] at a1 a2; rw [a1, a2]
end ring

/-- A cycle given by a map on `ZMod l` is a cycle in the sense of Mathlib. -/
lemma cycle_of_map {V : Type*} {G : SimpleGraph V} {l : ℕ} (hl : 3 ≤ l) (c : ZMod l → V)
    (hc : ∀ i, G.Adj (c i) (c (i + 1))) (hi : Function.Injective c) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = l := by
  rw [← SimpleGraph.cycleGraph_isContained_iff (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
  refine ⟨⟨⟨fun i => c i, ?_⟩, hi⟩⟩
  intro i j hij
  rw [SimpleGraph.cycleGraph_adj] at hij
  rcases hij with h | h
  · have : (i : ZMod (k + 2)) = (j : ZMod (k + 2)) + 1 := by
      have h' : (i : ZMod (k + 2)) - j = 1 := h
      rw [← h']; exact (add_sub_cancel _ _).symm
    change G.Adj (c i) (c j)
    rw [this]; exact (hc j).symm
  · have : (j : ZMod (k + 2)) = (i : ZMod (k + 2)) + 1 := by
      have h' : (j : ZMod (k + 2)) - i = 1 := h
      rw [← h']; exact (add_sub_cancel _ _).symm
    change G.Adj (c i) (c j)
    rw [this]; exact hc i

lemma map_of_cycle {V : Type*} {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    ∃ c : ZMod p.length → V, (∀ i, G.Adj (c i) (c (i + 1))) ∧ Function.Injective c := by
  have h3 := hp.three_le_length
  have h := (SimpleGraph.cycleGraph_isContained_iff (G := G) (n := p.length) (by omega)).2
    ⟨v, p, hp, rfl⟩
  revert h h3
  generalize p.length = l
  intro h3 ⟨f⟩
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
  refine ⟨fun i => f.toHom (i : Fin (k + 2)), fun i => f.toHom.map_rel ?_, f.injective⟩
  refine SimpleGraph.cycleGraph_adj.2 (Or.inr ?_)
  exact add_sub_cancel_left (i : ZMod (k + 2)) 1

/-- **Main theorem.** For every degree `r ≥ 2` and every `m ≥ 3` there is a finite `r`-regular
graph of girth `m` in which every path with two edges lies in exactly one cycle of length `m`. -/
theorem exists_polygonal (r m : ℕ) (hr : 2 ≤ r) (hm : 3 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree r ∧ G.girth = m ∧
      ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
        ∃! c : ZMod m → V, c (-1) = u ∧ c 0 = v ∧ c 1 = w ∧ Function.Injective c ∧
          ∀ i, G.Adj (c i) (c (i + 1)) := by
  classical
  obtain ⟨R, _, _, _, σ, hσ⟩ := exists_ring (Sm m (Fin r)) (Sm_finite m (Fin r))
  have fin : Finite (Vtx R (Fin r)) := by unfold Vtx; infer_instance
  let _ := Fintype.ofFinite (Vtx R (Fin r))
  refine ⟨Vtx R (Fin r), inferInstance, inferInstance, G (σ (qA m)) (Fin r), inferInstance,
    by simpa using degree_eq (q := σ (qA m)) (ι := Fin r) (R := R), ?_,
    unique_cycle σ hσ hm⟩
  have li : LinearIndependent R (fun i : Fin r => (Pi.single i 1 : Fin r → R)) := by
    have := (Pi.basisFun R (Fin r)).linearIndependent
    have h : (fun i : Fin r => (Pi.single i 1 : Fin r → R)) = Pi.basisFun R (Fin r) := by
      funext i; simp
    rw [h]; exact this
  let v := mk 0 _ li
  let a : Fin r := ⟨0, by omega⟩
  let b : Fin r := ⟨1, by omega⟩
  obtain ⟨c, ⟨-, -, -, hi, hc⟩, -⟩ := unique_cycle σ hσ hm _ v _
    ((adj_iff (q := σ (qA m))).2 ⟨a, rfl⟩).symm (adj_iff.2 ⟨b, rfl⟩) (by
      intro h
      have h1 := mk_eq h
      rw [sub_right_inj] at h1
      have h2 : a = b := li.injective h1
      exact absurd (congrArg Fin.val h2) (by simp [a, b]))
  obtain ⟨_, p, hp, hl⟩ := cycle_of_map hm c hc hi
  rw [SimpleGraph.girth_eq_iff_egirth_eq_of_ne_zero (by omega)]
  have hle := hp.egirth_le_length
  rw [hl] at hle
  refine le_antisymm hle ?_
  rw [SimpleGraph.le_egirth]
  intro _ p hp
  obtain ⟨c, hc, hi⟩ := map_of_cycle hp
  exact_mod_cast cyc_ge σ hσ hm hp.three_le_length hc hi
end Polygonal
