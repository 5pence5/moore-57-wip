import Interp
import Frame

/-!
# A plane that is locally close to a plane over a field is equal to it
-/

open Finset Classical Polynomial

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

variable {P L : Type*} [Fintype P] [Fintype L] {I J : P → L → Prop} {n R : ℕ}
variable {K : Type*} [Field K]

/-- coordinates of a plane over `K` -/
structure Coord (I : P → L → Prop) (pt : P → Fin 3 → K) (ln : L → Fin 3 → K) : Prop where
  mem : ∀ x m, I x m ↔ ln m ⬝ᵥ pt x = 0
  inj : ∀ x y (k : K), pt x = k • pt y → x = y
  surj : ∀ v, v ≠ 0 → ∃ x, ∃ k : K, k ≠ 0 ∧ pt x = k • v
  span : ∀ x w y m, I x m → I w m → I y m → x ≠ w → ∃ a b : K, pt y = a • pt x + b • pt w

variable {pt : P → Fin 3 → K} {ln : L → Fin 3 → K}

/-- the points of a line other than `p` -/
lemma Coord.par (H : Coord I pt ln) {x₀ p : P} {m : L} (h : I x₀ m) (hp : I p m) (hne : x₀ ≠ p) :
    ∃ (xx : K → P) (kk : K → K), (∀ a, kk a ≠ 0 ∧ pt (xx a) = kk a • (pt x₀ + a • pt p) ∧
      I (xx a) m ∧ xx a ≠ p) ∧ Function.Injective xx ∧ ∀ y, I y m → y ≠ p → ∃ a, xx a = y := by
  have h0 : ∀ a b : K, a • pt x₀ + b • pt p = 0 → a = 0 := by
    intro a b hh
    by_contra ha
    refine hne (H.inj x₀ p (-(a⁻¹ * b)) ?_)
    have h2 := congrArg (fun v => a⁻¹ • v) (eq_neg_of_add_eq_zero_left hh)
    simp only [smul_smul, inv_mul_cancel₀ ha, one_smul, smul_neg] at h2
    rw [h2, neg_smul]
  have hp0 : pt p ≠ 0 := by
    intro hh
    exact hne (H.inj p x₀ 0 (by rw [hh, zero_smul])).symm
  have h1 : ∀ a : K, pt x₀ + a • pt p ≠ 0 := fun a hh =>
    one_ne_zero (h0 1 a (by rw [one_smul]; exact hh))
  choose xx kk h2 h3 using fun a : K => H.surj _ (h1 a)
  refine ⟨xx, kk, fun a => ⟨h2 a, h3 a, ?_, ?_⟩, ?_, ?_⟩
  · rw [H.mem, h3, dotProduct_smul, dotProduct_add, dotProduct_smul, (H.mem _ _).1 h,
      (H.mem _ _).1 hp]; simp
  · intro e
    have := h3 a
    rw [e] at this
    refine h2 a (h0 (kk a) (kk a * a - 1) ?_)
    rw [smul_add, smul_smul] at this
    rw [sub_smul, one_smul, ← add_sub_assoc, ← this, sub_self]
  · intro a b e
    have e1 := (h3 a).symm.trans ((congrArg pt e).trans (h3 b))
    have e2 : (kk a - kk b) • pt x₀ + (kk a * a - kk b * b) • pt p = 0 := by
      rw [smul_add, smul_add, smul_smul, smul_smul] at e1
      rw [sub_smul, sub_smul, ← sub_eq_zero.2 e1]; abel
    have e3 := sub_eq_zero.1 (h0 _ _ e2)
    rw [e3, sub_self, zero_smul, zero_add] at e2
    have e4 := (smul_eq_zero.1 e2).resolve_right hp0
    exact mul_left_cancel₀ (h2 b) (sub_eq_zero.1 e4)
  · intro y hy hyp
    obtain ⟨a, b, e⟩ := H.span x₀ p y m h hp hy hne
    have ha : a ≠ 0 := by
      rintro rfl
      exact hyp (H.inj y p b (by rw [e, zero_smul, zero_add]))
    refine ⟨a⁻¹ * b, H.inj _ y (kk (a⁻¹ * b) * a⁻¹) ?_⟩
    rw [h3, e, smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ha,
      mul_one, mul_assoc]

/-- the product of the lines gained by `x`, at the vector `v` -/
def FF (I J : P → L → Prop) (ln : L → Fin 3 → K) (x : P) (v : Fin 3 → K) : K :=
  ∏ k ∈ GG I J x, ln k ⬝ᵥ v

lemma FF_smul (x : P) (k : K) (v : Fin 3 → K) :
    FF I J ln x (k • v) = k ^ #(GG I J x) * FF I J ln x v := by
  simp [FF, dotProduct_smul, prod_mul_distrib]

lemma FF_cross (hI : Pl I n) (H : Coord I pt ln) {x w : P} {m : L} (hx : Gd I J x m)
    (hw : Gd I J w m) (hne : x ≠ w) :
    FF I J ln w (pt x) * FF I J ln x (pt w) = FF I J ln w (pt w) * FF I J ln x (pt x) := by
  obtain ⟨-, g, hg, hg'⟩ := hx.bij hI
  obtain ⟨-, g', hq, hq'⟩ := hw.bij hI
  have e1 : ∀ v, FF I J ln x v = ∏ o ∈ OO I J m, ln (g o) ⬝ᵥ v := fun v =>
    (prod_nbij g (fun o ho => hg.mapsTo ho) hg.injOn hg.surjOn fun _ _ => rfl).symm
  have e2 : ∀ v, FF I J ln w v = ∏ o ∈ OO I J m, ln (g' o) ⬝ᵥ v := fun v =>
    (prod_nbij g' (fun o ho => hq.mapsTo ho) hq.injOn hq.surjOn fun _ _ => rfl).symm
  rw [e1, e1, e2, e2, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun o ho => ?_
  obtain ⟨a, b, e⟩ := H.span x w o m hx.1 hw.1 (mem_OO.1 ho).1 hne
  have h1 := (H.mem _ _).1 (hg' o ho)
  have h2 := (H.mem _ _).1 (hq' o ho)
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1 h2
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      rw [ha, zero_smul, zero_smul, add_zero] at e
      exact hne ((H.inj o x 0 (by rw [e, zero_smul])).symm.trans (H.inj o w 0 (by rw [e, zero_smul])))
    have h3 : ln (g o) ⬝ᵥ pt w = 0 := by
      rw [ha, zero_mul, zero_add] at h1; exact (mul_eq_zero.1 h1).resolve_left hb
    have h4 : ln (g' o) ⬝ᵥ pt w = 0 := by
      rw [ha, zero_mul, zero_add] at h2; exact (mul_eq_zero.1 h2).resolve_left hb
    rw [h3, h4]; ring
  · refine mul_left_cancel₀ ha ?_
    linear_combination (ln (g o) ⬝ᵥ pt w) * h2 - (ln (g' o) ⬝ᵥ pt w) * h1

lemma FF_cross' (hI : Pl I n) (H : Coord I pt ln) {x w : P} {m : L} (hx : Gd I J x m)
    (hw : Gd I J w m) (hne : x ≠ w) {k k' : K} {v v' : Fin 3 → K} (hk : k ≠ 0) (hk' : k' ≠ 0)
    (e : pt x = k • v) (e' : pt w = k' • v') :
    FF I J ln w v * FF I J ln x v' = FF I J ln w v' * FF I J ln x v := by
  have h := FF_cross (ln := ln) hI H hx hw hne
  have hc : #(GG I J x) = #(GG I J w) := (hx.bij hI).1.trans (hw.bij hI).1.symm
  rw [e, e', FF_smul, FF_smul, FF_smul, FF_smul, hc] at h
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero #(GG I J w) hk) (pow_ne_zero #(GG I J w) hk')) ?_
  linear_combination h

lemma FF_ne (H : Coord I pt ln) {x : P} {k : K} {v : Fin 3 → K} (e : pt x = k • v) :
    FF I J ln x v ≠ 0 := by
  refine prod_ne_zero_iff.2 fun l hl h0 => (mem_GG.1 hl).2 ((H.mem _ _).2 ?_)
  rw [e, dotProduct_smul, h0, smul_zero]

/-- `FF` along a line as a polynomial -/
def PP (I J : P → L → Prop) (ln : L → Fin 3 → K) (x : P) (v v' : Fin 3 → K) : K[X] :=
  ∏ k ∈ GG I J x, (C (ln k ⬝ᵥ v) + C (ln k ⬝ᵥ v') * X)

lemma PP_eval (x : P) (v v' : Fin 3 → K) (b : K) :
    (PP I J ln x v v').eval b = FF I J ln x (v + b • v') := by
  rw [PP, FF, eval_prod]
  refine prod_congr rfl fun k _ => ?_
  simp only [eval_add, eval_mul, eval_C, eval_X, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

lemma PP_deg (x : P) (v v' : Fin 3 → K) : (PP I J ln x v v').natDegree ≤ #(GG I J x) := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [card_eq_sum_ones]
  refine sum_le_sum fun k _ => ?_
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  simpa using natDegree_C_mul_X_pow_le (ln k ⬝ᵥ v') 1

lemma PP_ne (H : Coord I pt ln) (hI : Pl I n) {x w p : P} {u : L} (hw : I w u) (hp : I p u)
    (hne : w ≠ p) (hu : u ∉ GG I J x) : PP I J ln x (pt w) (pt p) ≠ 0 := by
  refine prod_ne_zero_iff.2 fun k hk h0 => ?_
  have h1 := congrArg (fun q => q.coeff 0) h0
  have h2 := congrArg (fun q => q.coeff 1) h0
  simp only [coeff_add, coeff_C_zero, mul_coeff_zero, coeff_X_zero, mul_zero, add_zero,
    coeff_zero] at h1
  simp only [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_zero, coeff_C_succ, zero_add] at h2
  have : k = u := (hI.uq ((H.mem _ _).2 h1) ((H.mem _ _).2 h2) hw hp).resolve_left hne
  exact hu (this ▸ hk)

/-- **Local closeness implies equality.** -/
theorem rigid [Fintype K] (hI : Pl I n) (hJ : Pl J n) (H : Coord I pt ln) (hK : Fintype.card K = n)
    (hG : ∀ x, #(GG I J x) ≤ R) (hO : ∀ m, #(OO I J m) ≤ R) (hE : 2000 * (R + R * R) ≤ n) :
    ∀ m, OO I J m = ∅ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨m₁, hm₁⟩ := hcon
  obtain ⟨m₀, u, hm₀, hu, b1, b2, b3⟩ := exists_frame hI hJ hG hO hE hm₁
  set E := R + R * R with hEd
  have h2n := hI.two
  have hum : m₀ ≠ u := by
    rintro rfl
    obtain ⟨o, ho⟩ := hm₀
    exact hu o ho (mem_OO.1 ho).1
  obtain ⟨p, hp0, hpu⟩ := hI.mt m₀ u hum
  have hex : ∀ m, ∃ x, I x m ∧ x ≠ p := by
    intro m
    have h1 : 1 < #{x | I x m} := by rw [hI.on]; omega
    obtain ⟨x, hx, hxp⟩ := exists_mem_ne h1 p
    exact ⟨x, by simpa using hx, hxp⟩
  obtain ⟨x₀, hx₀, hx₀p⟩ := hex m₀
  obtain ⟨w₀, hw₀, hw₀p⟩ := hex u
  obtain ⟨xx, kx, h1x, ix, sx⟩ := H.par hx₀ hp0 hx₀p
  obtain ⟨ww, kw, h1w, iw, sw⟩ := H.par hw₀ hpu hw₀p
  have hxw : ∀ a b, xx a ≠ ww b := by
    intro a b e
    exact (hI.uq (h1x a).2.2.1 hp0 (e ▸ (h1w b).2.2.1) hpu).elim (h1x a).2.2.2 hum
  set t := #(OO I J m₀) with ht
  have ht1 : 1 ≤ t := card_pos.2 hm₀
  have htR : t ≤ R := hO m₀
  let bad : K → K → Prop := fun a b => ∃ m, I (xx a) m ∧ I (ww b) m ∧
    ¬ (Gd I J (xx a) m ∧ Gd I J (ww b) m)
  set X0 : Finset K := {a | Gd I J (xx a) m₀ ∧ u ∉ GG I J (xx a) ∧ ¬ Db I J (xx a) u ∧
    #{b | bad a b} ≤ n / 10} with hX0
  have cX : n ≤ #X0 + 850 * E := by
    have a1 : #{a | ¬ Gd I J (xx a) m₀} ≤ 24 * E :=
      (card_le_card_of_injOn xx (fun a ha => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (h1x a).2.2.1,
        (mem_filter.1 ha).2⟩)) ix.injOn).trans b1
    have a2 : #{a | u ∈ GG I J (xx a)} ≤ R := by
      refine (card_le_card_of_injOn xx (t := OO J I u) (fun a ha => ?_) ix.injOn).trans
        ((card_OO_swap hI hJ u).symm.le.trans (hO u))
      exact mem_coe.2 (mem_OO.2 (mem_GG.1 (mem_filter.1 ha).2))
    have a3 : #{a | Db I J (xx a) u} ≤ 75 * E :=
      (card_le_card_of_injOn xx (fun a ha => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (h1x a).2.2.1,
        (mem_filter.1 ha).2⟩)) ix.injOn).trans b3
    have a4 : #{a | ¬ #{b | bad a b} ≤ n / 10} ≤ 750 * E := by
      have c1 : ∑ a, #{b | bad a b} ≤ 75 * (n * E) := by
        rw [← card_sigma]
        refine (card_le_card_of_injOn (fun z => (xx z.1, ww z.2)) ?_ ?_).trans b2
        · rintro ⟨a, b⟩ hz
          have := (mem_filter.1 (mem_sigma.1 (mem_coe.1 hz)).2).2
          exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (h1x a).2.2.1, (h1w b).2.2.1, hxw a b, this⟩)
        · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ e
          obtain ⟨e1, e2⟩ := Prod.mk.inj e
          exact Sigma.ext (ix e1) (heq_of_eq (iw e2))
      have c2 : #{a | ¬ #{b | bad a b} ≤ n / 10} * (n / 10 + 1) ≤ ∑ a, #{b | bad a b} := by
        rw [← smul_eq_mul]
        refine (card_nsmul_le_sum _ _ _ fun a ha => ?_).trans (sum_le_sum_of_subset (subset_univ _))
        have := (mem_filter.1 ha).2; omega
      have c3 : n ≤ 10 * (n / 10 + 1) := by omega
      have c4 := c2.trans c1
      refine Nat.le_of_mul_le_mul_left (c := n) ?_ (by omega)
      calc _ ≤ 10 * (n / 10 + 1) * #{a | ¬ #{b | bad a b} ≤ n / 10} := Nat.mul_le_mul_right _ c3
        _ = 10 * (#{a | ¬ #{b | bad a b} ≤ n / 10} * (n / 10 + 1)) := by ring
        _ ≤ 10 * (75 * (n * E)) := Nat.mul_le_mul_left _ c4
        _ = _ := by ring
    have a5 : (univ : Finset K) ⊆ (((X0 ∪ ({a | ¬ Gd I J (xx a) m₀} : Finset K)) ∪
        ({a | u ∈ GG I J (xx a)} : Finset K)) ∪ ({a | Db I J (xx a) u} : Finset K)) ∪
        ({a | ¬ #{b | bad a b} ≤ n / 10} : Finset K) := by
      intro a _
      simp only [mem_union, mem_filter, mem_univ, true_and, hX0]
      tauto
    have a6 := card_le_card a5
    rw [card_univ, hK] at a6
    have a7 := card_union_le (((X0 ∪ ({a | ¬ Gd I J (xx a) m₀} : Finset K)) ∪
        ({a | u ∈ GG I J (xx a)} : Finset K)) ∪ ({a | Db I J (xx a) u} : Finset K))
        ({a | ¬ #{b | bad a b} ≤ n / 10} : Finset K)
    have a8 := card_union_le ((X0 ∪ ({a | ¬ Gd I J (xx a) m₀} : Finset K)) ∪
        ({a | u ∈ GG I J (xx a)} : Finset K)) ({a | Db I J (xx a) u} : Finset K)
    have a9 := card_union_le (X0 ∪ ({a | ¬ Gd I J (xx a) m₀} : Finset K))
        ({a | u ∈ GG I J (xx a)} : Finset K)
    have a10 := card_union_le X0 ({a | ¬ Gd I J (xx a) m₀} : Finset K)
    have : R ≤ E := Nat.le_add_right _ _
    omega
  have hRE : R ≤ E := Nat.le_add_right _ _
  have hRR : R * R ≤ E := Nat.le_add_left _ _
  have hE1 : 1 ≤ E := by omega
  have gt : ∀ a ∈ X0, #(GG I J (xx a)) = t := fun a ha => ((mem_filter.1 ha).2.1.bij hI).1
  have zero_iff : ∀ a g, (PP I J ln (xx a) (pt w₀) (pt p)).eval g = 0 ↔
      ∃ k ∈ GG I J (xx a), I (ww g) k := by
    intro a g
    rw [PP_eval, FF, prod_eq_zero_iff]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    rw [H.mem, (h1w g).2.1, dotProduct_smul, smul_eq_mul, mul_eq_zero]
    simp [(h1w g).1]
  let B : K → K[X] := fun b => if #(GG I J (ww b)) = t then
    C (FF I J ln (ww b) (pt w₀ + b • pt p))⁻¹ * PP I J ln (ww b) (pt x₀) (pt p) else 0
  have key := fun g => interp (A := fun a => PP I J ln (xx a) (pt w₀) (pt p)) (B := B)
    (c := fun a => FF I J ln (xx a) (pt x₀ + a • pt p)) (t := t) (s := t / 4) (X := X0) (Y := univ)
    (f := n / 10) (fun a ha => PP_ne H hI hw₀ hpu hw₀p (mem_filter.1 ha).2.2.1)
    (fun a ha => (PP_deg _ _ _).trans (gt a ha).le)
    (fun b _ => by
      simp only [B]; split_ifs with h
      · exact (natDegree_C_mul_le _ _).trans ((PP_deg _ _ _).trans h.le)
      · simp)
    (fun a ha => by
      refine le_trans (card_le_card fun b hb => ?_) (mem_filter.1 ha).2.2.2.2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have hb := (mem_filter.1 hb).2
      by_contra hnb
      obtain ⟨m, q1, q2⟩ := hI.jn _ _ (hxw a b)
      have hgd : Gd I J (xx a) m ∧ Gd I J (ww b) m := by
        by_contra hh; exact hnb ⟨m, q1, q2, hh⟩
      have hc : #(GG I J (ww b)) = t := by
        rw [(hgd.2.bij hI).1, ← (hgd.1.bij hI).1, gt a ha]
      refine hb ?_
      simp only [B, ite_eq_left hc]
      have f1 := FF_cross' (ln := ln) hI H hgd.1 hgd.2 (hxw a b) (h1x a).1 (h1w b).1 (h1x a).2.1 (h1w b).2.1
      have f2 := FF_ne (J := J) H (h1w b).2.1
      rw [eval_mul, eval_C, PP_eval, PP_eval]
      field_simp
      linear_combination f1)
    (by omega)
    (by
      rw [card_univ, hK]
      have c1 : t + 2 * (t / 4) + 2 ≤ 6 * (t / 4 + 1) := by omega
      have c2 : (t + t / 4 + 1) * t ≤ 3 * E := by
        have : t + t / 4 + 1 ≤ 3 * R := by omega
        calc _ ≤ 3 * R * R := Nat.mul_le_mul this htR
          _ ≤ _ := by nlinarith
      have c3 : 6 * (n / 10) + 3 * E < n := by omega
      calc _ ≤ 6 * (t / 4 + 1) * (n / 10) + (t / 4 + 1) * (3 * E) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ c1) (Nat.mul_le_mul_left _ c2)
        _ = (t / 4 + 1) * (6 * (n / 10) + 3 * E) := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_left c3 (by omega))
    g (fun a _ => FF_ne H (h1x a).2.1)
  by_cases huniv : ∃ g, #X0 ≤ #{a ∈ X0 | (PP I J ln (xx a) (pt w₀) (pt p)).eval g = 0} + (t + 2 * (t / 4))
  · obtain ⟨g, hg⟩ := huniv
    have hgm : ¬ I (ww g) m₀ := fun h =>
      (hI.uq h hp0 (h1w g).2.2.1 hpu).elim (h1w g).2.2.2 hum
    have c1 : #{a ∈ X0 | (PP I J ln (xx a) (pt w₀) (pt p)).eval g = 0} ≤ t * R := by
      refine card_le_mul _ (OO I J m₀) (fun a o => ∃ k ∈ GG I J (xx a), I (ww g) k ∧ I o k) R ?_ ?_
      · intro a ha
        obtain ⟨ha, hz⟩ := mem_filter.1 ha
        obtain ⟨k, hk, hk'⟩ := (zero_iff a g).1 hz
        obtain ⟨o, ho, hok⟩ := (mem_filter.1 ha).2.1.meets hI hk
        exact ⟨o, ho, k, hk, hk', hok⟩
      · intro o ho
        have hne : ww g ≠ o := fun e => hgm (e ▸ (mem_OO.1 ho).1)
        obtain ⟨k₀, q1, q2⟩ := hI.jn _ _ hne
        refine (card_le_card_of_injOn xx (t := OO J I k₀) (fun a ha => ?_) ix.injOn).trans
          ((card_OO_swap hI hJ k₀).symm.le.trans (hO k₀))
        obtain ⟨k, hk, r1, r2⟩ := (mem_filter.1 ha).2
        have : k = k₀ := (hI.uq r1 r2 q1 q2).resolve_left hne
        subst this
        exact mem_coe.2 (mem_OO.2 (mem_GG.1 hk))
    have c2 : t * R ≤ R * R := Nat.mul_le_mul_right _ htR
    omega
  · push Not at huniv
    have c1 : ∀ g, #{a ∈ X0 | (PP I J ln (xx a) (pt w₀) (pt p)).eval g = 0} ≤ 2 * (t / 4) :=
      fun g => (key g).resolve_right (not_le.2 (huniv g))
    have c2 : ∀ a ∈ X0, t ≤ #{g | (PP I J ln (xx a) (pt w₀) (pt p)).eval g = 0} := by
      intro a ha
      obtain ⟨g0, g1, g2, -⟩ := (mem_filter.1 ha).2
      have : ∀ k ∈ GG I J (xx a), ∃ g, I (ww g) k := by
        intro k hk
        have hku : k ≠ u := fun e => g1 (e ▸ hk)
        obtain ⟨y, y1, y2⟩ := hI.mt k u hku
        have hyp : y ≠ p := by
          rintro rfl
          obtain ⟨o, ho, hok⟩ := g0.meets hI hk
          have hkm : k ≠ m₀ := fun e => (mem_GG.1 hk).2 (e ▸ g0.1)
          have : o = y := (hI.uq hok y1 (mem_OO.1 ho).1 hp0).resolve_right hkm
          exact hu o ho (this ▸ y2)
        obtain ⟨g, rfl⟩ := sw y y2 hyp
        exact ⟨g, y1⟩
      choose! q hq using this
      rw [← gt a ha]
      refine card_le_card_of_injOn q (fun k hk => mem_coe.2 (mem_filter.2 ⟨mem_univ _,
        (zero_iff a _).2 ⟨k, hk, hq k hk⟩⟩)) fun k hk k' hk' e => ?_
      by_contra hne
      exact g2 ⟨k, hk, k', hk', hne, ww (q k), (h1w _).2.2.1, hq k hk, e ▸ hq k' hk'⟩
    have c3 := sum_le_sum c2
    rw [← sum_swap X0 (fun a g => (PP I J ln (xx a) (pt w₀) (pt p)).eval g = 0), sum_const,
      smul_eq_mul] at c3
    have c4 := c3.trans (sum_le_sum fun g _ => c1 g)
    rw [sum_const, card_univ, hK, smul_eq_mul] at c4
    have c5 : 2 * (#X0 * t) ≤ n * t := by
      calc _ ≤ 2 * (n * (2 * (t / 4))) := Nat.mul_le_mul_left _ c4
        _ = n * (4 * (t / 4)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have c6 : 2 * #X0 ≤ n := Nat.le_of_mul_le_mul_right (by linarith) ht1
    omega

end

end DesarguesGap
