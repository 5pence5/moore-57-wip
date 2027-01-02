import MetricDimension.Thirds

/-! The first three rounds in a cyclic group, with about `2n/3` probes each. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension.Thirds

variable (n : ℕ) [NeZero n]

lemma seen_co {P : Finset (ZMod n × ZMod n)} {d : Fin 3} {i : ZMod n} (h : ∃ x ∈ P, co n d x = gg n d i) :
    Seen (Seven.add n) P d i := by
  obtain ⟨x, hx, e⟩ := h
  exact ⟨x, hx, (lab_co n).mpr e⟩

lemma col_lab (d : Fin 3) (x : ZMod n × ZMod n) : col n d (lab (Seven.add n) d x) = cf n (co n d x).val := rfl

/-- One more cell for each of a few lines. -/
lemma repair {B : Fin 3 → Finset (ZMod n)} {c : ℕ} {G : Fin 3 → ZMod n → ZMod n × ZMod n → Prop}
    (h : ∀ d, ∀ v ∈ B d, ∃ x, co n d x = v ∧ G d v x) (hB : ∀ d, (B d).card ≤ c) :
    ∃ R : Finset (ZMod n × ZMod n), R.card ≤ 3 * c ∧ (∀ d, ∀ v ∈ B d, ∃ x ∈ R, co n d x = v) ∧
      ∃ r : Fin 3 → ZMod n → ZMod n × ZMod n, ∀ x ∈ R, ∃ d, ∃ v ∈ B d, x = r d v ∧ co n d x = v ∧ G d v x := by
  classical
  have h' : ∀ d v, ∃ x, v ∈ B d → co n d x = v ∧ G d v x := fun d v => by
    by_cases hv : v ∈ B d
    · obtain ⟨x, hx⟩ := h d v hv; exact ⟨x, fun _ => hx⟩
    · exact ⟨(0, 0), fun q => absurd q hv⟩
  choose r hr using h'
  refine ⟨univ.biUnion fun d => (B d).image (r d), ?_, fun d v hv => ⟨r d v, ?_, (hr d v hv).1⟩, r, fun x hx => ?_⟩
  · exact card_biUnion_le.trans ((sum_le_sum fun d _ => card_image_le.trans (hB d)).trans (by simp))
  · exact mem_biUnion.mpr ⟨d, mem_univ _, mem_image_of_mem _ hv⟩
  · obtain ⟨d, _, hd⟩ := mem_biUnion.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hd
    exact ⟨d, v, hv, rfl, hr d v hv⟩

/-- On a line there are as many cells as we like, so some cell avoids a few given lines. -/
lemma avoid {d e f : Fin 3} (ed : e ≠ d) (fd : f ≠ d) (ef : e ≠ f) (v : ZMod n) (S : Finset (ZMod n))
    (F : Finset (Fin 3 × ZMod n)) (hF : F.card < S.card) :
    ∃ b ∈ S, ∃ x, co n d x = v ∧ co n e x = b ∧ co n f x = kap n - v - b ∧ (e, co n e x) ∉ F ∧ (f, co n f x) ∉ F := by
  classical
  by_contra H
  push Not at H
  have hc : ∀ b, ∃ x, co n d x = v ∧ co n e x = b ∧ co n f x = kap n - v - b := fun b => cell3 n ed fd ef _ _ _ (by ring)
  choose x h1 h2 h3 using hc
  have h4 : ∀ b ∈ S, (e, b) ∈ F ∨ (f, kap n - v - b) ∈ F := fun b hb => by
    have := H b hb (x b) (h1 b) (h2 b) (h3 b)
    rw [h2, h3] at this
    by_cases q : (e, b) ∈ F
    · exact Or.inl q
    · exact Or.inr (this q)
  let φ : ZMod n → Fin 3 × ZMod n := fun b => if (e, b) ∈ F then (e, b) else (f, kap n - v - b)
  refine absurd (card_le_card_of_injOn φ (s := S) (t := F) (fun b hb => ?_) fun b _ b' _ q => ?_) (by omega)
  · show φ b ∈ F
    simp only [φ]; split_ifs with q
    · exact q
    · exact (h4 b hb).resolve_left q
  · simp only [φ] at q
    split_ifs at q
    · exact (Prod.ext_iff.mp q).2
    · exact absurd (Prod.ext_iff.mp q).1 ef
    · exact absurd (Prod.ext_iff.mp q).1 ef.symm
    · have := (Prod.ext_iff.mp q).2; simpa using this

/-- `N` consecutive coordinates. -/
def run (a N : ℕ) : Finset (ZMod n) := (range N).image fun j => ((a + j : ℕ) : ZMod n)

lemma run_card {a N : ℕ} (h : a + N ≤ n) : (run n a N).card = N := by
  unfold run
  rw [card_image_of_injOn, card_range]
  intro x hx y hy q
  have hx := mem_range.mp hx
  have hy := mem_range.mp hy
  have := congrArg ZMod.val q
  simp only at this
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  omega

lemma cf_cast {k : ℕ} (h : k < n) : cf n ((k : ZMod n)).val = cf n k := by rw [ZMod.val_natCast_of_lt h]

lemma cf_zero {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n / 3) : cf n k = 0 := by
  unfold cf; rw [if_neg (by omega), if_pos h']

lemma cf_one {k : ℕ} (h : n / 3 + 1 ≤ k) (h' : k ≤ 2 * (n / 3) + n % 3 / 2) : cf n k = 1 := by
  unfold cf; rw [if_neg (by omega), if_neg (by omega), if_pos h']

lemma cf_two {k : ℕ} (h : 2 * (n / 3) + n % 3 / 2 + 1 ≤ k) : cf n k = 2 := by
  unfold cf; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma not_miss {W : Fin 3 → Fin 4} {M : Finset (ZMod n × ZMod n)} {d : Fin 3} {v : ZMod n} (h : cf n v.val ≠ W d)
    (hv : v ∉ miss n W M d) : ∃ x ∈ M, co n d x = v := by
  by_contra q; push Not at q
  exact hv (mem_filter.mpr ⟨mem_univ _, h, q⟩)

/-- **Any pattern.** About `2n/3` probes reach all lines outside a pattern of colours. -/
theorem third (hn : 30 ≤ n) (W : Fin 3 → Fin 4) (hW : ∀ d, W d ≠ 3) :
    ∃ P : Finset (ZMod n × ZMod n), P.card ≤ 2 * (n / 3) + 100 ∧ ∀ d i, col n d i ≠ W d → Seen (Seven.add n) P d i := by
  classical
  obtain ⟨M, M1, _, M3⟩ := matching n hn W hW
  obtain ⟨R, R1, R2, _⟩ := repair n (B := miss n W M) (G := fun _ _ _ => True) (fun d v _ => by
    obtain ⟨e, f, ed, fd, ef, _⟩ := others d
    obtain ⟨x, hx, _⟩ := cell3 n ed fd ef v 0 (kap n - v) (by ring)
    exact ⟨x, hx, trivial⟩) M3
  refine ⟨M ∪ R, (card_union_le _ _).trans (by omega), fun d i hi => seen_co n ?_⟩
  by_cases hv : gg n d i ∈ miss n W M d
  · obtain ⟨x, hx, q⟩ := R2 d _ hv; exact ⟨x, mem_union_right _ hx, q⟩
  · obtain ⟨x, hx, q⟩ := not_miss n hi hv; exact ⟨x, mem_union_left _ hx, q⟩

/-- **The second round.** -/
theorem second (hn : 30 ≤ n) (o : Fin 3) (a b : Fin 4) (hab : Two a b) (p : ZMod n × ZMod n) :
    ∃ P : Finset (ZMod n × ZMod n), P.card ≤ 2 * (n / 3) + 100 ∧
      (∀ d i, col n d i ≠ pat o a b d → Seen (Seven.add n) P d i) ∧
      (∀ q ∈ P, ∀ r ∈ P, cf n (co n o q).val = 1 → co n o q = co n o r → q = r) ∧
      (∀ d, d ≠ o → ∀ q ∈ P, ∀ r ∈ P, co n d q = co n d p → co n d r = co n d p → q = r) ∧
      (∀ q ∈ P, ∀ d, d ≠ o → co n d q = co n d p → cf n (co n o q).val ≠ 1 ∧
        ∀ e, e ≠ o → co n e q = co n e p → e = d) := by
  classical
  set W := pat o a b
  obtain ⟨M, M1, M2, M3⟩ := matching n hn W fun d => (pat_one o a b hab d).2
  let N := M.filter fun x => ∀ d, d ≠ o → co n d x ≠ co n d p
  let X := M.filter fun x => ¬ ∀ d, d ≠ o → co n d x ≠ co n d p
  have cX : X.card ≤ 3 := by
    have : X ⊆ univ.biUnion fun d : Fin 3 => M.filter fun x => co n d x = co n d p := fun x hx => by
      obtain ⟨xM, q⟩ := mem_filter.mp hx
      push Not at q
      obtain ⟨d, _, h⟩ := q
      exact mem_biUnion.mpr ⟨d, mem_univ _, mem_filter.mpr ⟨xM, h⟩⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ((sum_le_sum fun d _ => (show _ ≤ 1 from ?_)).trans (by simp)))
    exact card_le_one.mpr fun x hx y hy => M2 d x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have cm : ∀ d, (miss n W N d).card ≤ 14 := fun d => by
    have : miss n W N d ⊆ miss n W M d ∪ X.image (co n d) := fun v hv => by
      obtain ⟨_, v1, v2⟩ := mem_filter.mp hv
      by_cases q : v ∈ miss n W M d
      · exact mem_union_left _ q
      · obtain ⟨x, hx, e⟩ := not_miss n v1 q
        refine mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, fun h => v2 x (mem_filter.mpr ⟨hx, h⟩) e⟩, e⟩)
    have a1 := card_le_card this
    have a2 := card_union_le (miss n W M d) (X.image (co n d))
    have a3 := card_image_le (s := X) (f := co n d)
    have := M3 d
    omega
  let F : Finset (Fin 3 × ZMod n) := univ.image fun e => (e, co n e p)
  have cF : F.card ≤ 3 := card_image_le.trans (by simp)
  have nF : ∀ e x, (e, co n e x) ∉ F → co n e x ≠ co n e p := fun e x h q =>
    h (mem_image.mpr ⟨e, mem_univ _, by rw [q]⟩)
  obtain ⟨R, R1, R2, r, R3⟩ := repair n (B := miss n W N)
    (G := fun d _ x => (d ≠ o → cf n (co n o x).val ≠ 1) ∧ ∀ e, e ≠ o → e ≠ d → co n e x ≠ co n e p) (fun d v _ => by
      have cr := run_card n (a := 1) (N := 4) (by omega)
      by_cases dO : d = o
      · obtain ⟨e, f, ed, fd, ef, all⟩ := others d
        obtain ⟨_, _, x, x1, _, _, x4, x5⟩ := avoid n ed fd ef v (run n 1 4) F (by omega)
        refine ⟨x, x1, fun q => absurd dO q, fun g _ gd => ?_⟩
        rcases all g gd with rfl | rfl
        · exact nF _ _ x4
        · exact nF _ _ x5
      · have : ∃ f, f ≠ d ∧ o ≠ f ∧ ∀ g, g ≠ d → g = o ∨ g = f :=
          (by decide : ∀ d o : Fin 3, ¬ d = o → ∃ f, f ≠ d ∧ o ≠ f ∧ ∀ g, g ≠ d → g = o ∨ g = f) d o dO
        obtain ⟨f, fd, of, all⟩ := this
        obtain ⟨b, hb, x, x1, x2, _, x4, x5⟩ := avoid n (Ne.symm dO) fd of v (run n 1 4) F (by omega)
        refine ⟨x, x1, fun _ => ?_, fun g gO gd => ?_⟩
        · obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
          have hj := mem_range.mp hj
          rw [x2, cf_cast n (by omega), cf_zero n (by omega) (by omega)]; decide
        · rcases all g gd with rfl | rfl
          · exact absurd rfl gO
          · exact nF _ _ x5) cm
  have spec : ∀ q ∈ N ∪ R, ∀ d, d ≠ o → co n d q = co n d p → ∃ v, q = r d v ∧ v = co n d p ∧ cf n (co n o q).val ≠ 1 ∧
      ∀ e, e ≠ o → e ≠ d → co n e q ≠ co n e p := fun q hq d dO h => by
    rcases mem_union.mp hq with hq | hq
    · exact absurd h ((mem_filter.mp hq).2 d dO)
    · obtain ⟨d', v, _, e1, e2, e3, e4⟩ := R3 q hq
      by_cases dd : d = d'
      · subst dd; exact ⟨v, e1, e2.symm.trans h, e3 dO, e4⟩
      · exact absurd h (e4 d dO dd)
  refine ⟨N ∪ R, (card_union_le _ _).trans ?_, fun d i hi => seen_co n ?_, ?_, ?_, ?_⟩
  · have := card_le_card (filter_subset (fun x => ∀ d, d ≠ o → co n d x ≠ co n d p) M)
    change N.card ≤ _ at this
    omega
  · by_cases hv : gg n d i ∈ miss n W N d
    · obtain ⟨x, hx, q⟩ := R2 d _ hv; exact ⟨x, mem_union_right _ hx, q⟩
    · obtain ⟨x, hx, q⟩ := not_miss n hi hv; exact ⟨x, mem_union_left _ hx, q⟩
  · have mix : ∀ x ∈ R, cf n (co n o x).val = 1 → ∃ v ∈ miss n W N o, x = r o v ∧ co n o x = v := fun x hx h => by
      obtain ⟨d, v, hv, e1, e2, e3, _⟩ := R3 x hx
      by_cases dO : d = o
      · subst dO; exact ⟨v, hv, e1, e2⟩
      · exact absurd h (e3 dO)
    intro x hx y hy h1 h
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact M2 o x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 h
    · obtain ⟨v, hv, _, e⟩ := mix y hy (h ▸ h1)
      exact absurd (h.trans e) ((mem_filter.mp hv).2.2 x hx)
    · obtain ⟨v, hv, _, e⟩ := mix x hx h1
      exact absurd (h.symm.trans e) ((mem_filter.mp hv).2.2 y hy)
    · obtain ⟨v, _, e, e'⟩ := mix x hx h1
      obtain ⟨w, _, f, f'⟩ := mix y hy (h ▸ h1)
      rw [e, f, ← e', ← f', h]
  · intro d dO x hx y hy h h'
    obtain ⟨v, e, e', _⟩ := spec x hx d dO h
    obtain ⟨w, f, f', _⟩ := spec y hy d dO h'
    rw [e, f, e', f']
  · intro x hx d dO h
    obtain ⟨_, _, _, e, f⟩ := spec x hx d dO h
    exact ⟨e, fun g gO q => by by_contra c; exact f g gO c q⟩

/-- The two lines for which the first round needs its own cells. -/
def crn (i : Bool) : ℕ := if i then n / 3 else 2 * (n / 3) + 1

lemma kap_eq : (n % 3 = 0 ∧ kap n = 1) ∨ (1 ≤ n % 3 ∧ n % 3 ≤ 2 ∧ kap n = 0) := by
  unfold kap; split_ifs <;> omega

lemma corner (hn : 300 ≤ n) (d : Fin 3) (i : Bool) (F : Finset (Fin 3 × ZMod n)) (hF : F.card < 30) :
    ∃ x, co n d x = (crn n i : ℕ) ∧ ∀ e, e ≠ d → cf n (co n e x).val ≠ 1 ∧ (e, co n e x) ∉ F := by
  obtain ⟨e, f, ed, fd, ef, all⟩ := others d
  have hk := kap_eq n
  cases i
  · obtain ⟨b, hb, x, x1, x2, x3, x4, x5⟩ := avoid n ed fd ef ((crn n false : ℕ) : ZMod n) (run n 2 30) F
      (by rw [run_card n (by omega)]; exact hF)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    have hj := mem_range.mp hj
    have y3 : co n f x = ((n / 3 + n % 3 + kap n - 3 - j : ℕ) : ZMod n) := by
      have : (n / 3 + n % 3 + kap n - 3 - j) + (crn n false + (2 + j)) = kap n + n := by
        simp only [crn, Bool.false_eq_true, if_false]; omega
      have := congrArg (Nat.cast : ℕ → ZMod n) this
      rw [x3]; push_cast at this ⊢
      rw [ZMod.natCast_self] at this
      linear_combination -this
    refine ⟨x, x1, fun g gd => ?_⟩
    rcases all g gd with rfl | rfl
    · refine ⟨?_, x4⟩
      rw [x2, cf_cast n (by omega), cf_zero n (by omega) (by omega)]; decide
    · refine ⟨?_, x5⟩
      rw [y3, cf_cast n (by omega), cf_zero n (by omega) (by omega)]; decide
  · obtain ⟨b, hb, x, x1, x2, x3, x4, x5⟩ := avoid n ed fd ef ((crn n true : ℕ) : ZMod n) (run n (2 * (n / 3) + 10) 30) F
      (by rw [run_card n (by omega)]; exact hF)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    have hj := mem_range.mp hj
    have y3 : co n f x = ((3 * (n / 3) + 2 * (n % 3) + kap n - 10 - j : ℕ) : ZMod n) := by
      have : (3 * (n / 3) + 2 * (n % 3) + kap n - 10 - j) + (crn n true + (2 * (n / 3) + 10 + j)) = kap n + n + n := by
        simp only [crn, if_true]; omega
      have := congrArg (Nat.cast : ℕ → ZMod n) this
      rw [x3]; push_cast at this ⊢
      rw [ZMod.natCast_self] at this
      linear_combination -this
    refine ⟨x, x1, fun g gd => ?_⟩
    rcases all g gd with rfl | rfl
    · refine ⟨?_, x4⟩
      rw [x2, cf_cast n (by omega), cf_two n (by omega)]; decide
    · refine ⟨?_, x5⟩
      rw [y3, cf_cast n (by omega), cf_two n (by omega)]; decide

/-- Every other line without colour `1` has a cell with two lines of colour `1`. -/
lemma ones (hn : 300 ≤ n) (d : Fin 3) (v : ZMod n) (hv : cf n v.val ≠ 1) (h0 : v ≠ (crn n true : ℕ))
    (h1 : v ≠ (crn n false : ℕ)) : ∃ x, co n d x = v ∧ ∀ e, e ≠ d → cf n (co n e x).val = 1 := by
  obtain ⟨e, f, ed, fd, ef, all⟩ := others d
  have hk := kap_eq n
  have vl := ZMod.val_lt v
  have vv := ZMod.natCast_zmod_val v
  have h0 : v.val ≠ n / 3 := fun q => h0 (by rw [← vv, q]; rfl)
  have h1 : v.val ≠ 2 * (n / 3) + 1 := fun q => h1 (by rw [← vv, q]; rfl)
  have hv : v.val ≤ n / 3 ∨ 2 * (n / 3) + n % 3 / 2 < v.val := by
    by_contra q; push Not at q; exact hv (cf_one n (by omega) (by omega))
  have : ∃ b c m : ℕ, n / 3 + 1 ≤ b ∧ b ≤ 2 * (n / 3) + n % 3 / 2 ∧ n / 3 + 1 ≤ c ∧ c ≤ 2 * (n / 3) + n % 3 / 2 ∧
      v.val + b + c = kap n + n * m := by
    have : ∃ T m : ℕ, 2 * (n / 3) + 2 ≤ T ∧ T ≤ 4 * (n / 3) + 2 * (n % 3 / 2) ∧ v.val + T = kap n + n * m := by
      rcases hv with hv | hv
      · exact ⟨kap n + n - v.val, 1, by omega, by omega, by omega⟩
      · exact ⟨kap n + n * 2 - v.val, 2, by omega, by omega, by omega⟩
    obtain ⟨T, m, t1, t2, t3⟩ := this
    by_cases q : T ≤ 3 * (n / 3) + 1 + n % 3 / 2
    · exact ⟨n / 3 + 1, T - (n / 3 + 1), m, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨2 * (n / 3) + n % 3 / 2, T - (2 * (n / 3) + n % 3 / 2), m, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨b, c, m, b1, b2, c1, c2, s⟩ := this
  obtain ⟨x, x1, x2, x3⟩ := cell3 n ed fd ef v (b : ZMod n) (c : ZMod n) (by
    have := congrArg (Nat.cast : ℕ → ZMod n) s
    push_cast at this
    rw [ZMod.natCast_self, zero_mul, add_zero, vv] at this; exact this)
  refine ⟨x, x1, fun g gd => ?_⟩
  rcases all g gd with rfl | rfl
  · rw [x2, cf_cast n (by omega), cf_one n b1 b2]
  · rw [x3, cf_cast n (by omega), cf_one n c1 c2]

/-- Cells for these special lines, no two on a line. -/
lemma corners (hn : 300 ≤ n) (S : Finset (Fin 3 × Bool)) : ∃ Q : Finset (ZMod n × ZMod n), Q.card ≤ S.card ∧
    (∀ s ∈ S, ∃ x ∈ Q, co n s.1 x = (crn n s.2 : ℕ)) ∧
    (∀ x ∈ Q, ∀ e i, co n e x = (crn n i : ℕ) → (e, i) ∈ S) ∧
    ∀ d, ∀ x ∈ Q, ∀ y ∈ Q, co n d x = co n d y → x = y := by
  classical
  have cne : ((crn n true : ℕ) : ZMod n) ≠ (crn n false : ℕ) := fun q => by
    have := congrArg ZMod.val q
    rw [ZMod.val_natCast_of_lt (by simp only [crn, if_true]; omega),
      ZMod.val_natCast_of_lt (by simp only [crn, Bool.false_eq_true, if_false]; omega)] at this
    simp [crn] at this; omega
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | insert s S hs ih =>
    obtain ⟨Q, Q1, Q2, Q3, Q4⟩ := ih
    obtain ⟨d, i⟩ := s
    have cS : S.card ≤ 6 := (card_le_univ S).trans (by simp)
    let F : Finset (Fin 3 × ZMod n) := (univ : Finset (Fin 3 × Bool)).image (fun t => (t.1, ((crn n t.2 : ℕ) : ZMod n))) ∪
      (univ ×ˢ Q).image fun t => (t.1, co n t.1 t.2)
    have cF : F.card < 30 := by
      have a1 : ((univ : Finset (Fin 3 × Bool)).image (fun t => (t.1, ((crn n t.2 : ℕ) : ZMod n)))).card ≤ 6 :=
        card_image_le.trans (by simp)
      have a2 : (((univ : Finset (Fin 3)) ×ˢ Q).image fun t => (t.1, co n t.1 t.2)).card ≤ 3 * Q.card :=
        card_image_le.trans (by simp [card_product])
      have a3 := card_union_le ((univ : Finset (Fin 3 × Bool)).image (fun t => (t.1, ((crn n t.2 : ℕ) : ZMod n))))
        (((univ : Finset (Fin 3)) ×ˢ Q).image fun t => (t.1, co n t.1 t.2))
      have : F.card ≤ _ := a3
      omega
    obtain ⟨x, x1, x2⟩ := corner n hn d i F cF
    have nc : ∀ e, e ≠ d → ∀ j, co n e x ≠ (crn n j : ℕ) := fun e ed j q =>
      (x2 e ed).2 (mem_union_left _ (mem_image.mpr ⟨(e, j), mem_univ _, by rw [q]⟩))
    have nq : ∀ e, ∀ y ∈ Q, co n e x ≠ co n e y := fun e y hy q => by
      by_cases ed : e = d
      · subst ed; exact hs (Q3 y hy e i (q.symm.trans x1))
      · exact (x2 e ed).2 (mem_union_right _ (mem_image.mpr ⟨(e, y), mem_product.mpr ⟨mem_univ _, hy⟩, by simp only; rw [q]⟩))
    refine ⟨insert x Q, ?_, fun s hs' => ?_, fun y hy e j q => ?_, fun e y hy z hz q => ?_⟩
    · rw [card_insert_of_notMem hs]
      exact (card_insert_le _ _).trans (by omega)
    · rcases mem_insert.mp hs' with rfl | h
      · exact ⟨x, mem_insert_self _ _, x1⟩
      · obtain ⟨y, hy, q⟩ := Q2 s h; exact ⟨y, mem_insert_of_mem hy, q⟩
    · rcases mem_insert.mp hy with rfl | hy
      · by_cases ed : e = d
        · subst ed
          have : i = j := by
            have q := x1.symm.trans q
            cases i <;> cases j <;> first | rfl | exact absurd q cne | exact absurd q.symm cne
          subst this; exact mem_insert_self _ _
        · exact absurd q (nc e ed j)
      · exact mem_insert_of_mem (Q3 y hy e j q)
    · rcases mem_insert.mp hy with hy | hy <;> rcases mem_insert.mp hz with hz | hz
      · rw [hy, hz]
      · rw [hy] at q; exact absurd q (nq e z hz)
      · rw [hz] at q; exact absurd q.symm (nq e y hy)
      · exact Q4 e y hy z hz q

/-- **The first round.** -/
theorem first (hn : 300 ≤ n) : ∃ P : Finset (ZMod n × ZMod n), P.card ≤ 2 * (n / 3) + 100 ∧
    (∀ d i, col n d i ≠ 1 → Seen (Seven.add n) P d i) ∧
    ∀ d, ∀ x ∈ P, ∀ y ∈ P, cf n (co n d x).val ≠ 1 → co n d x = co n d y → x = y := by
  classical
  let W : Fin 3 → Fin 4 := fun _ => 1
  obtain ⟨M, M1, M2, M3⟩ := matching n (by omega) W fun d => by show (1 : Fin 4) ≠ 3; decide
  obtain ⟨Q, Q1, Q2, _, Q4⟩ := corners n hn univ
  have Q1 : Q.card ≤ 6 := Q1.trans (by simp)
  let M' := M.filter fun x => ∀ d, ∀ y ∈ Q, co n d x ≠ co n d y
  let X := M.filter fun x => ¬ ∀ d, ∀ y ∈ Q, co n d x ≠ co n d y
  let N := M' ∪ Q
  have cX : X.card ≤ 18 := by
    have : X ⊆ ((univ : Finset (Fin 3)) ×ˢ Q).biUnion fun t => M.filter fun x => co n t.1 x = co n t.1 t.2 := fun x hx => by
      obtain ⟨xM, q⟩ := mem_filter.mp hx
      push Not at q
      obtain ⟨d, y, hy, h⟩ := q
      exact mem_biUnion.mpr ⟨(d, y), mem_product.mpr ⟨mem_univ _, hy⟩, mem_filter.mpr ⟨xM, h⟩⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ((sum_le_sum fun t _ => (show _ ≤ 1 from ?_)).trans ?_))
    · exact card_le_one.mpr fun x hx y hy => M2 t.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    · simp [card_product]; omega
  have cm : ∀ d, (miss n W N d).card ≤ 29 := fun d => by
    have : miss n W N d ⊆ miss n W M d ∪ X.image (co n d) := fun v hv => by
      obtain ⟨_, v1, v2⟩ := mem_filter.mp hv
      by_cases q : v ∈ miss n W M d
      · exact mem_union_left _ q
      · obtain ⟨x, hx, e⟩ := not_miss n v1 q
        exact mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, fun h =>
          v2 x (mem_union_left _ (mem_filter.mpr ⟨hx, h⟩)) e⟩, e⟩)
    have a1 := card_le_card this
    have a2 := card_union_le (miss n W M d) (X.image (co n d))
    have a3 := card_image_le (s := X) (f := co n d)
    have := M3 d
    omega
  have Ninj : ∀ d, ∀ x ∈ N, ∀ y ∈ N, co n d x = co n d y → x = y := fun d x hx y hy h => by
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact M2 d x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 h
    · exact absurd h ((mem_filter.mp hx).2 d y hy)
    · exact absurd h.symm ((mem_filter.mp hy).2 d x hx)
    · exact Q4 d x hx y hy h
  obtain ⟨R, R1, R2, r, R3⟩ := repair n (B := miss n W N)
    (G := fun d _ x => ∀ e, e ≠ d → cf n (co n e x).val = 1) (fun d v hv => by
      obtain ⟨_, v1, v2⟩ := mem_filter.mp hv
      have nc : ∀ i, v ≠ (crn n i : ℕ) := fun i q => by
        obtain ⟨x, hx, e⟩ := Q2 (d, i) (mem_univ _)
        exact v2 x (mem_union_right _ hx) (e.trans q.symm)
      exact ones n hn d v v1 (nc true) (nc false)) cm
  have mix : ∀ d, ∀ x ∈ R, cf n (co n d x).val ≠ 1 → ∃ v ∈ miss n W N d, x = r d v ∧ co n d x = v := fun d x hx h => by
    obtain ⟨d', v, hv, e1, e2, e3⟩ := R3 x hx
    by_cases dd : d = d'
    · subst dd; exact ⟨v, hv, e1, e2⟩
    · exact absurd (e3 d dd) h
  refine ⟨N ∪ R, (card_union_le _ _).trans ?_, fun d i hi => seen_co n ?_, fun d x hx y hy h1 h => ?_⟩
  · have a1 : M'.card ≤ M.card := card_le_card (filter_subset _ _)
    have a2 : N.card ≤ M'.card + Q.card := card_union_le _ _
    omega
  · by_cases hv : gg n d i ∈ miss n W N d
    · obtain ⟨x, hx, q⟩ := R2 d _ hv; exact ⟨x, mem_union_right _ hx, q⟩
    · obtain ⟨x, hx, q⟩ := not_miss n (W := W) hi hv; exact ⟨x, mem_union_left _ hx, q⟩
  · rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact Ninj d x hx y hy h
    · obtain ⟨v, hv, _, e⟩ := mix d y hy (h ▸ h1)
      exact absurd (h.trans e) ((mem_filter.mp hv).2.2 x hx)
    · obtain ⟨v, hv, _, e⟩ := mix d x hx h1
      exact absurd (h.symm.trans e) ((mem_filter.mp hv).2.2 y hy)
    · obtain ⟨v, _, e, e'⟩ := mix d x hx h1
      obtain ⟨w, _, f, f'⟩ := mix d y hy (h ▸ h1)
      rw [e, f, ← e', ← f', h]

end MetricDimension.Thirds
