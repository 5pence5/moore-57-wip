import MetricDimension.Rounds

/-! Weights on the triples of classes in a finite quotient give a round, and the theorem for groups whose
order is divisible by three. -/

open Finset Filter

namespace MetricDimension

section
variable {Q : Type} [AddCommGroup Q]

/-- The triple with sum zero that has `r` in direction `d` and `a` in the next one. -/
def tri (d : Fin 3) (r a : Q) : Fin 3 → Q := fun e => if e = d then r else if e = d + 1 then a else -r - a

lemma tri_eq {d : Fin 3} {t : Fin 3 → Q} (h : t (d + 1) + t (d + 2) = -t d) : t = tri d (t d) (t (d + 1)) := by
  funext e
  unfold tri
  rcases three_cov d e with rfl | rfl | rfl
  · simp
  · rw [if_neg (three_one d), if_pos rfl]
  · have : d + 2 ≠ d + 1 := by clear * -; revert d; decide
    rw [if_neg (three_two d), if_neg this, ← h, add_sub_cancel_left]

/-- The weight on a class. -/
def cload [Fintype Q] (w : (Fin 3 → Q) → ℝ) (d : Fin 3) (r : Q) : ℝ := ∑ a, w (tri d r a)

end

lemma fiber_sum {G Q : Type} [AddCommGroup G] [Fintype G] [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    (π : G →+ Q) (hπ : Function.Surjective π) (f : Q → ℝ) :
    ∑ y, f (π y) = Fintype.card G / Fintype.card Q * ∑ a, f a := by
  classical
  have q0 : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ a, (univ.filter fun y => π y = a).card = (univ.filter fun y => π y = 0).card := fun a => by
    obtain ⟨z, rfl⟩ := hπ a
    exact card_equiv (Equiv.subRight z) fun y => by simp [sub_eq_zero]
  have h2 : Fintype.card Q * (univ.filter fun y => π y = 0).card = Fintype.card G := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := univ) (f := fun y => π y)
      fun _ _ => mem_coe.mpr (mem_univ _)
    rw [sum_congr rfl fun a _ => h1 a, sum_const, card_univ, card_univ, smul_eq_mul] at this
    exact this.symm
  have h3 : ((univ.filter fun y => π y = 0).card : ℝ) = Fintype.card G / Fintype.card Q := by
    rw [eq_div_iff q0.ne', mul_comm]; exact_mod_cast h2
  rw [← sum_fiberwise univ (fun y => π y), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2], sum_const, nsmul_eq_mul, h1, h3]

/-- The classes of the lines of the addition table in the quotient. -/
def clas {G Q : Type} [AddCommGroup G] [AddCommGroup Q] (π : G →+ Q) (d : Fin 3) (i : G) : Q := π (co d i)

lemma clas_sum {G Q : Type} [AddCommGroup G] [AddCommGroup Q] (π : G →+ Q) (x : G × G) (d : Fin 3) :
    clas π (d + 1) (lab (table G) (d + 1) x) + clas π (d + 2) (lab (table G) (d + 2) x) =
      -clas π d (lab (table G) d x) := by
  unfold clas; rw [← map_add, co_sum, map_neg]

theorem round_wide {ε : ℝ} (hε : 0 < ε) (K : ℝ) : ∃ n0 : ℕ, ∀ (G Q : Type) [AddCommGroup G] [Fintype G]
    [DecidableEq G] [AddCommGroup Q] [Fintype Q] [DecidableEq Q], n0 ≤ Fintype.card G →
    ∀ π : G →+ Q, Function.Surjective π → ∀ w : (Fin 3 → Q) → ℝ, (∀ t, 0 ≤ w t) →
      (∀ t, t 0 + t 1 + t 2 = 0 → w t * Fintype.card Q ≤ K) → (∀ d r, cload w d r ≤ 1) →
      ∑ r, cload w 0 r ≤ (2 / 3 + ε) * Fintype.card Q → ∀ Bad : Fin 3 → Finset Q,
      (∀ d, ((Bad d).card : ℝ) ≤ ε / 200 * Fintype.card Q) →
      Round (table G) ⌊(2 / 3 + 2 * ε) * (Fintype.card G : ℝ)⌋₊ (clas π) (fun d => {r | cload w d r < 1 ∧ r ∉ Bad d})
        {t | t 0 + t 1 + t 2 = 0 ∧ 0 < w t} := by
  obtain ⟨δ, hδ, n1, hP⟩ := place_wide hε K
  obtain ⟨n2, hn2⟩ := exists_nat_ge (200 / ε)
  refine ⟨max n1 n2, fun G Q _ _ _ _ _ _ hn π hπ w w0 wK w1 wt Bad cB N cN => ?_⟩
  set n := Fintype.card G with hnd
  have n0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have q1 : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have h := table_latin (G := G)
  let W : G × G → ℝ := fun x => w (fun e => clas π e (lab (table G) e x)) * (Fintype.card Q / n)
  have cc : ∀ d (y : G), co d (co d y) = y := fun d y => by unfold co; split_ifs <;> simp
  have ld : ∀ d i, load (table G) W d i = cload w d (clas π d i) := fun d i => by
    have d1 := three_one d
    have : load (table G) W d i = ∑ y : G, w (tri d (clas π d i) (π y)) * (Fintype.card Q / n) := by
      unfold load
      refine sum_bij (fun x _ => co (d + 1) (lab (table G) (d + 1) x)) (fun _ _ => mem_univ _) (fun x hx y hy e =>
        h.lab_inj d1.symm ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (co_inj _ e)) (fun y _ => ?_) fun x hx => ?_
      · obtain ⟨x, x1, x2⟩ := h.meet d1.symm i (co (d + 1) y)
        exact ⟨x, mem_filter.mpr ⟨mem_univ _, x1⟩, by rw [x2, cc]⟩
      · show w _ * _ = _
        have := tri_eq (t := fun e => clas π e (lab (table G) e x)) (clas_sum π x d)
        rw [this, (mem_filter.mp hx).2]; rfl
    rw [this, ← sum_mul, fiber_sum π hπ fun a => w (tri d (clas π d i) a)]
    rw [← hnd]; unfold cload; field_simp
  have s0 : ∀ x : G × G, clas π 0 (lab (table G) 0 x) + clas π 1 (lab (table G) 1 x) + clas π 2 (lab (table G) 2 x) = 0 := fun x => by
    have e : clas π 1 (lab (table G) 1 x) + clas π 2 (lab (table G) 2 x) = -clas π 0 (lab (table G) 0 x) := clas_sum π x 0
    rw [add_assoc, e, add_neg_cancel]
  let BL : Fin 3 → Finset G := fun d => univ.filter fun i => clas π d i ∈ Bad d
  have cBL : ∀ d, ((BL d).card : ℝ) = n / Fintype.card Q * (Bad d).card := fun d => by
    have a := fiber_sum π hπ fun r => if r ∈ Bad d then (1 : ℝ) else 0
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one] at a
    rw [← a, sum_boole]
    have : (BL d).card = (univ.filter fun y => π y ∈ Bad d).card := card_bij (fun i _ => co d i) (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
      (fun i _ j _ e => co_inj _ e) fun y hy => ⟨co d y, mem_filter.mpr ⟨mem_univ _, by
        show π (co d (co d y)) ∈ _; rw [cc]; exact (mem_filter.mp hy).2⟩, cc d y⟩
    exact_mod_cast this
  obtain ⟨P, H, cP, ZH, -, hv, li, po, hi⟩ := hP G (table G) h ((le_max_left _ _).trans hn) W
    (fun x => mul_nonneg (w0 _) (by positivity))
    (fun x => by
      calc W x * n = w (fun e => clas π e (lab (table G) e x)) * Fintype.card Q := by simp only [W]; field_simp
        _ ≤ K := wK _ (s0 x))
    (fun d i => by rw [ld]; exact w1 _ _) (fun d => N d ∪ BL d) (fun d => by
      have a : ((N d).card : ℝ) ≤ 1 := by exact_mod_cast cN d
      have b : 200 / ε ≤ n := hn2.trans (by exact_mod_cast (le_max_right _ _).trans hn)
      rw [div_le_iff₀ hε] at b
      have c : ((N d ∪ BL d).card : ℝ) ≤ (N d).card + (BL d).card := by exact_mod_cast card_union_le _ _
      have e := mul_le_mul_of_nonneg_left (cB d) (show (0 : ℝ) ≤ n / Fintype.card Q by positivity)
      have f : (n : ℝ) / Fintype.card Q * (ε / 200 * Fintype.card Q) = ε / 200 * n := by field_simp
      rw [cBL] at c; rw [f] at e; linarith)
  refine ⟨P, H, Nat.le_floor (cP.trans ?_), fun d => subset_union_left.trans (ZH d), hv, li, fun d i hh x hx e => ⟨s0 x, ?_⟩, fun d i hh u => hi d i hh ?_⟩
  · have : ∑ x, W x = n / Fintype.card Q * ∑ r, cload w 0 r := by
      rw [← sum_load (L := table G) W 0, sum_congr rfl fun i _ => ld 0 i]
      have := fiber_sum π hπ fun r => cload w 0 r
      rw [← this]; rfl
    rw [this]
    have a := mul_le_mul_of_nonneg_left wt (show (0 : ℝ) ≤ n / Fintype.card Q by positivity)
    have b : (n : ℝ) / Fintype.card Q * ((2 / 3 + ε) * Fintype.card Q) = (2 / 3 + ε) * n := by field_simp
    rw [b] at a; linarith
  · have := po d i hh x hx e
    exact pos_of_mul_pos_left this (by positivity)
  · rw [ld]
    have u : ¬ (cload w d (clas π d i) < 1 ∧ clas π d i ∉ Bad d) := u
    have : ¬ cload w d (clas π d i) < 1 := fun q => u ⟨q, fun b => hh (ZH d (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, b⟩)))⟩
    linarith [not_lt.mp this]

theorem round_types {ε : ℝ} (hε : 0 < ε) (q0 : ℕ) : ∃ n0 : ℕ, ∀ (G Q : Type) [AddCommGroup G] [Fintype G]
    [DecidableEq G] [AddCommGroup Q] [Fintype Q] [DecidableEq Q], n0 ≤ Fintype.card G → Fintype.card Q ≤ q0 →
    ∀ π : G →+ Q, Function.Surjective π → ∀ w : (Fin 3 → Q) → ℝ, (∀ t, 0 ≤ w t) → (∀ d r, cload w d r ≤ 1) →
      ∑ r, cload w 0 r ≤ (2 / 3 + ε) * Fintype.card Q →
      Round (table G) ⌊(2 / 3 + 2 * ε) * (Fintype.card G : ℝ)⌋₊ (clas π) (fun d => {r | cload w d r < 1}) {t | 0 < w t} := by
  obtain ⟨n0, h⟩ := round_wide hε q0
  refine ⟨n0, fun G Q _ _ _ _ _ _ hn hq π hπ w w0 w1 wt => ?_⟩
  have wle : ∀ t : Fin 3 → Q, t 0 + t 1 + t 2 = 0 → w t ≤ 1 := fun t ht => by
    have ht : t (0 + 1) + t (0 + 2) = -t 0 := eq_neg_of_add_eq_zero_right (by rw [← add_assoc]; exact ht)
    rw [tri_eq ht]
    exact (single_le_sum (f := fun a => w (tri 0 (t 0) a)) (fun _ _ => w0 _) (mem_univ _)).trans (w1 0 (t 0))
  have q1 : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have r := h G Q hn π hπ w w0 (fun t ht => by
    have b : (Fintype.card Q : ℝ) ≤ q0 := by exact_mod_cast hq
    calc _ ≤ 1 * (Fintype.card Q : ℝ) := mul_le_mul_of_nonneg_right (wle t ht) q1.le
      _ ≤ q0 := by linarith) w1 wt (fun _ => ∅) (fun _ => by simp; positivity)
  have e : (fun d => {r | cload w d r < 1}) = fun d : Fin 3 => {r : Q | cload w d r < 1 ∧ r ∉ (∅ : Finset Q)} := by funext d; simp
  rw [e]
  intro N cN
  obtain ⟨P, H, a1, a2, a3, a4, a5, a6⟩ := r N cN
  exact ⟨P, H, a1, a2, a3, a4, fun d i hi x hx e => (a5 d i hi x hx e).2, a6⟩

/-- All that a strategy may use: the probes of the last round, and rounds from weights in one quotient. -/
theorem win_six {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}
    (h : ∀ K : Finset (G × G), K.card ≤ 6 → ∃ P : Finset (G × G), P.card ≤ m ∧
      ∀ x ∈ cl (latinGraph (table G)) K, ∀ y ∈ cl (latinGraph (table G)) K,
        (∀ p ∈ P, (latinGraph (table G)).dist x p = (latinGraph (table G)).dist y p) → x = y)
    (K : Finset (G × G)) (cK : K.card ≤ 6) : Win (latinGraph (table G)) m (cl (latinGraph (table G)) K) := by
  obtain ⟨P, cP, hP⟩ := h K cK
  refine .probe _ P cP fun v hv hc => absurd hc (not_lt.mpr (Finset.card_le_one.mpr fun x hx y hy => ?_))
  obtain ⟨x1, x2⟩ := mem_cls.mp hx
  obtain ⟨y1, y2⟩ := mem_cls.mp hy
  exact hP x x1 y y1 fun p hp => (x2 p hp).trans (y2 p hp).symm

/-- A cell after a move shares a line with a cell before it. -/
lemma cl_line {I : Type} [Fintype I] [DecidableEq I] {L : I → I → I} {Z : Finset (I × I)} {x : I × I}
    (hx : x ∈ cl (latinGraph L) Z) : ∃ z ∈ Z, ∃ d, lab L d x = lab L d z := by
  obtain ⟨y, hy, rfl | q⟩ := mem_cl.mp hx
  · exact ⟨x, hy, 0, rfl⟩
  · obtain ⟨_, d, hd⟩ := latin_adj.mp q
    exact ⟨y, hy, d, hd⟩

lemma win_empty {I : Type} [Fintype I] [DecidableEq I] {L : I → I → I} {m : ℕ} {Z : Finset (I × I)}
    (hZ : ∀ x ∈ Z, False) : Win (latinGraph L) m (cl (latinGraph L) Z) := by
  refine .probe _ ∅ (by simp) fun v hv _ => ?_
  obtain ⟨z, hz, _⟩ := cl_line hv
  exact (hZ z hz).elim

/-- **Quotient `Z/3`.** -/
theorem win_three {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {m : ℕ} (π : G →+ ZMod 3)
    (six : ∀ K : Finset (G × G), K.card ≤ 6 → Win (latinGraph (table G)) m (cl (latinGraph (table G)) K))
    (R : ∀ u : ZMod 3, ∃ S, Round (table G) m (clas π) (fun _ => {u}) S) :
    m ∈ probeNumbers (latinGraph (table G)) := by
  have h := table_latin (G := G)
  have third : ∀ (x : G × G) (u : ZMod 3) (d : Fin 3), (∀ e, e ≠ d → clas π e (lab (table G) e x) ∈ ({u} : Set (ZMod 3))) →
      ∀ e, clas π e (lab (table G) e x) = u := fun x u d hx => by
    have a1 : clas π (d + 1) (lab (table G) (d + 1) x) = u := hx _ (three_one d)
    have a2 : clas π (d + 2) (lab (table G) (d + 2) x) = u := hx _ (three_two d)
    have a := clas_sum π x d
    rw [a1, a2] at a
    have a0 : clas π d (lab (table G) d x) = u := by
      generalize clas π d (lab (table G) d x) = v at a
      clear * - a; revert u v; decide
    intro e
    rcases three_cov d e with rfl | rfl | rfl <;> assumption
  -- second round
  have second : ∀ Z : Finset (G × G), (∀ x ∈ Z, ∀ e, clas π e (lab (table G) e x) = 0) →
      Win (latinGraph (table G)) m (cl (latinGraph (table G)) Z) := fun Z hZ => by
    obtain ⟨S, hS⟩ := R 1
    have no : ∀ x ∈ cl (latinGraph (table G)) Z, ∀ d, (∀ e, e ≠ d → clas π e (lab (table G) e x) ∈ ({1} : Set (ZMod 3))) → False := fun x hx d a => by
      obtain ⟨z, hz, e, he⟩ := cl_line hx
      have b := third x 1 d a e
      rw [he, hZ z hz e] at b
      exact absurd b (by decide)
    refine round_win h hS six _ (fun _ => ∅) (by simp) (fun Y hY a => win_empty fun x hx => ?_)
      (fun Y hY d i a => win_empty fun x hx => ?_) fun Y hY p _ a => win_empty fun x hx => ?_
    · exact no x (hY hx) 0 fun e _ => (a x hx e).1
    · exact no x (hY hx) d fun e ed => ((a x hx).2 e ed).1
    · obtain ⟨d, _, _, b⟩ := a x hx
      exact no x (hY hx) d fun e ed => (b e ed).1
  obtain ⟨S, hS⟩ := R 0
  refine round_win h hS six _ (fun _ => ∅) (by simp) (fun Y hY a => second _ fun x hx => ?_)
    (fun Y hY d i a => second _ fun x hx => ?_) fun Y hY p _ a => second _ fun x hx => ?_
  · exact third x 0 0 fun e _ => (a x hx e).1
  · exact third x 0 d fun e ed => ((a x hx).2 e ed).1
  · obtain ⟨d, _, _, b⟩ := a x hx
    exact third x 0 d fun e ed => (b e ed).1

/-- **Groups with a homomorphism onto `Z/3`.** -/
theorem abelian_three {ε : ℝ} (hε : 0 < ε) : ∃ n0 : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    n0 ≤ Fintype.card G → ∀ π : G →+ ZMod 3, Function.Surjective π →
      ⌊(2 / 3 + ε) * (Fintype.card G : ℝ)⌋₊ ∈ probeNumbers (latinGraph (table G)) := by
  obtain ⟨n1, h1⟩ := last_abelian hε
  obtain ⟨n2, h2⟩ := round_types (half_pos hε) 3
  refine ⟨max n1 n2, fun G _ _ _ hn π hπ => win_three π (win_six fun K cK => ?_) fun u => ?_⟩
  · obtain ⟨P, cP, hP⟩ := h1 G ((le_max_left _ _).trans hn) K cK
    exact ⟨P, Nat.le_floor cP, hP⟩
  · let w : (Fin 3 → ZMod 3) → ℝ := fun t => if t 0 = t 1 ∧ t 0 = t 2 ∧ t 0 ≠ u then 1 else 0
    have cw : ∀ d r, cload w d r = if r = u then 0 else 1 := fun d r => by
      have : ∀ a, w (tri d r a) = if a = r then (if r = u then 0 else 1) else 0 := fun a => by
        simp only [w]
        have : (tri d r a 0 = tri d r a 1 ∧ tri d r a 0 = tri d r a 2 ∧ tri d r a 0 ≠ u) ↔ a = r ∧ r ≠ u := by
          unfold tri; clear * -; revert d r a u; decide
        simp only [this]
        by_cases p : a = r <;> by_cases q : r = u <;> simp [p, q]
      unfold cload
      rw [sum_congr rfl fun a _ => this a, sum_ite_eq' univ]; simp
    have := h2 G (ZMod 3) ((le_max_right _ _).trans hn) (by simp) π hπ w (fun t => by simp only [w]; split_ifs <;> norm_num)
      (fun d r => by rw [cw]; split_ifs <;> norm_num)
      (by
        have s : ∑ r : ZMod 3, cload w 0 r = 2 := by
          rw [sum_congr rfl fun r _ => cw 0 r]
          have : ∀ r : ZMod 3, (if r = u then (0 : ℝ) else 1) = 1 - if r = u then 1 else 0 := fun r => by split_ifs <;> norm_num
          rw [sum_congr rfl fun r _ => this r, sum_sub_distrib, sum_ite_eq' univ]; simp; norm_num
        rw [s, ZMod.card]; push_cast; linarith)
    refine ⟨{t | 0 < w t}, ?_⟩
    have e1 : 2 * (ε / 2) = ε := by ring
    have e2 : (fun d => {r | cload w d r < 1}) = fun _ : Fin 3 => ({u} : Set (ZMod 3)) := by
      funext d; ext r
      simp only [cw, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      split_ifs with q <;> simp [q]
    rw [e1, e2] at this
    exact this

end MetricDimension
