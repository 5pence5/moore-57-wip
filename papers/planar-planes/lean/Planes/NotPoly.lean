import Planes.VerifyM
import Planes.Exchange
import Planes.Classical

/-!
# A planar count that is not a polynomial in q

`mobP` is a planar graph with 32 vertices. Up to a polynomial in the order, its count in a plane is the number of
Möbius-Kantor configurations: points `p0, ..., p7` and lines through `p_i, p_(i+1), p_(i+3)`, indices modulo 8. In the
plane over a field such a configuration gives a root of `t² + t + 1`. So the plane over `ZMod p` has none when `p` is 2
modulo 3, and it has one when `p = 7`. A polynomial cannot do this.
-/

open Configuration Function Matrix
open scoped Classical LinearAlgebra.Projectivization

namespace Planes
universe u

/-- The planar graph with 32 vertices. -/
def mobP : Pattern := [(0, 0), (0, 8), (0, 13), (1, 6), (1, 9), (1, 14), (2, 1), (2, 9), (2, 10), (3, 3), (3, 8), (3, 11), (4, 4), (4, 11), (4, 12), (5, 2), (5, 5), (5, 10), (6, 3), (6, 5), (6, 13), (7, 7), (7, 14), (7, 15), (8, 0), (8, 7), (8, 8), (9, 0), (9, 6), (9, 14), (10, 1), (10, 9), (10, 15), (11, 2), (11, 3), (11, 11), (12, 1), (12, 4), (12, 12), (13, 2), (13, 4), (13, 10), (14, 5), (14, 6), (14, 13), (15, 7), (15, 12), (15, 15)]

/-- The Möbius-Kantor pattern. -/
def mkP : Pattern := [(0, 0), (1, 0), (3, 0), (1, 1), (2, 1), (4, 1), (2, 2), (3, 2), (5, 2), (3, 3), (4, 3), (6, 3), (4, 4), (5, 4), (7, 4), (5, 5), (6, 5), (0, 5), (6, 6), (7, 6), (1, 6), (7, 7), (0, 7), (2, 7)]

def mkPairs : List Pair := [(true, 0, 7), (true, 4, 5), (false, 0, 1), (false, 0, 2), (false, 5, 6)]

/-! ### Counts up to polynomials -/

/-- `a` times a power of the number of points is `c` times `b`, up to a polynomial in the order. -/
def Near (c : ℤ) (a : ℕ) (E F : Pattern) : Prop :=
  ∃ (k : ℕ) (p : Polynomial ℤ), ∀ (P L : Type u) [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L],
    (Fintype.card P : ℤ) ^ k * ((Fintype.card P : ℤ) ^ a * count P L E - c * count P L F) =
      p.eval (ProjectivePlane.order P L : ℤ)

theorem Near.trans {c d : ℤ} {a b : ℕ} {E F G : Pattern} (h : Near.{u} c a E F) (h' : Near.{u} d b F G) :
    Near.{u} (c * d) (a + b) E G := by
  obtain ⟨k, p, h⟩ := h
  obtain ⟨l, q, h'⟩ := h'
  refine ⟨k + l, ptsPoly ^ (b + l) * p + Polynomial.C c * ptsPoly ^ k * q, fun P L _ _ _ _ => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, eval_ptsPoly, ← h P L, ← h' P L]
  ring

theorem near_step {E : Pattern} {x y l m : Fin 16} (hxy : x ≠ y) (hlm : l ≠ m)
    (h1 : ((x : ℕ), (l : ℕ)) ∈ E) (h2 : ((x : ℕ), (m : ℕ)) ∈ E) (h3 : ((y : ℕ), (l : ℕ)) ∈ E)
    (h4 : ((y : ℕ), (m : ℕ)) ∈ E) (hb1 : Blind.{u} (mergeP x y E)) (hb2 : Blind.{u} (mergeL l m E)) :
    Near.{u} (-1) 2 E (both x y l m E) := by
  obtain ⟨k1, p1, hb1⟩ := hb1
  obtain ⟨k2, p2, hb2⟩ := hb2
  refine ⟨k1 + k2, ptsPoly * ptsPoly ^ k2 * p1 + ptsPoly * ptsPoly ^ k1 * p2, fun P L _ _ _ _ => ?_⟩
  have e := count_c4 (P := P) (L := L) hxy hlm h1 h2 h3 h4
  rw [card_eq P L] at e
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, eval_ptsPoly, ← hb1 P L, ← hb2 P L]
  unfold both
  linear_combination (Fintype.card P : ℤ) ^ (k1 + k2) * e

def mob1 : Pattern := both 0 8 0 8 mobP
def mob2 : Pattern := both 1 9 6 14 mob1
def mob3 : Pattern := both 2 10 1 9 mob2
def mob4 : Pattern := both 3 11 3 11 mob3
def mob5 : Pattern := both 4 12 4 12 mob4
def mob6 : Pattern := both 5 13 2 10 mob5
def mob7 : Pattern := both 6 14 5 13 mob6
def mob8 : Pattern := both 7 15 7 15 mob7

def graphList : List Pattern := [mergeP 0 8 mobP, mergeL 0 8 mobP, mergeP 1 9 mob1, mergeL 6 14 mob1, mergeP 2 10 mob2, mergeL 1 9 mob2, mergeP 3 11 mob3, mergeL 3 11 mob3, mergeP 4 12 mob4, mergeL 4 12 mob4, mergeP 5 13 mob5, mergeL 2 10 mob5, mergeP 6 14 mob6, mergeL 5 13 mob6, mergeP 7 15 mob7, mergeL 7 15 mob7]

theorem graph_all : ∀ F ∈ graphList, Blind.{u} F :=
  forall_of_refs DataM.tree_ok (cs := DataM.graphQ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
theorem mob_near : Near.{u} 1 16 mobP mob8 := by
  have g : ∀ i (h : i < 16), Blind.{u} (graphList[i]'h) := fun i h => graph_all _ (List.getElem_mem h)
  have n0 : Near.{u} (-1) 2 mobP mob1 := near_step (x := 0) (y := 8) (l := 0) (m := 8) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (g 0 (by decide)) (g 1 (by decide))
  have n1 : Near.{u} (-1) 2 mob1 mob2 := near_step (x := 1) (y := 9) (l := 6) (m := 14) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (g 2 (by decide)) (g 3 (by decide))
  have n2 : Near.{u} (-1) 2 mob2 mob3 := near_step (x := 2) (y := 10) (l := 1) (m := 9) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (g 4 (by decide)) (g 5 (by decide))
  have n3 : Near.{u} (-1) 2 mob3 mob4 := near_step (x := 3) (y := 11) (l := 3) (m := 11) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (g 6 (by decide)) (g 7 (by decide))
  have n4 : Near.{u} (-1) 2 mob4 mob5 := near_step (x := 4) (y := 12) (l := 4) (m := 12) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (g 8 (by decide)) (g 9 (by decide))
  have n5 : Near.{u} (-1) 2 mob5 mob6 := near_step (x := 5) (y := 13) (l := 2) (m := 10) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (g 10 (by decide)) (g 11 (by decide))
  have n6 : Near.{u} (-1) 2 mob6 mob7 := near_step (x := 6) (y := 14) (l := 5) (m := 13) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (g 12 (by decide)) (g 13 (by decide))
  have n7 : Near.{u} (-1) 2 mob7 mob8 := near_step (x := 7) (y := 15) (l := 7) (m := 15) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (g 14 (by decide)) (g 15 (by decide))
  exact ((((((n0.trans n1).trans n2).trans n3).trans n4).trans n5).trans n6).trans n7

theorem mob8_sub : ∀ e ∈ mob8, e ∈ mkP := by decide +kernel
theorem mkP_sub : ∀ e ∈ mkP, e ∈ mob8 := by decide +kernel

theorem mob8_eq (P L : Type u) [Membership P L] [Fintype P] [Fintype L] : count P L mob8 = count P L mkP :=
  cnt_congr fun _ => ⟨fun hs i j hij => hs i j (mkP_sub _ hij), fun hs i j hij => hs i j (mob8_sub _ hij)⟩

/-- The count with conditions is a polynomial, up to a power of the number of points. -/
theorem countD_poly : ∀ {ps : List Pair} {E : Pattern}, Good ps → (∀ F ∈ quo ps E, Blind.{u} F) →
    ∃ (k : ℕ) (p : Polynomial ℤ), ∀ (P L : Type u) [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L],
      (Fintype.card P : ℤ) ^ k * countD P L ps E = p.eval (ProjectivePlane.order P L : ℤ)
  | [], E, _, h => by
    obtain ⟨k, p, h⟩ := h E (List.mem_singleton_self E)
    refine ⟨k, p, fun P L _ _ _ _ => ?_⟩
    have h2 : countD P L [] E = count P L E := cnt_congr fun s => by simp [Dist]
    rw [h2, h P L]
  | q :: ps, E, hg, h => by
    obtain ⟨k, p, h1⟩ := countD_poly hg.2.2 fun F hF => h F (List.mem_append_left _ hF)
    obtain ⟨l, r, h2⟩ := countD_poly hg.2.2 fun F hF => h F (List.mem_append_right _ hF)
    refine ⟨k + l + 1, ptsPoly * ptsPoly ^ l * p - ptsPoly ^ k * r, fun P L _ _ _ _ => ?_⟩
    have e := countD_cons (P := P) (L := L) hg.1 hg.2.1 E
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, eval_ptsPoly, ← h1 P L, ← h2 P L]
    linear_combination (Fintype.card P : ℤ) ^ (k + l) * e

theorem countD_near : ∀ {ps : List Pair} {E : Pattern}, Good ps → (∀ F ∈ (quo ps E).tail, Blind.{u} F) →
    ∃ (k : ℕ) (p : Polynomial ℤ), ∀ (P L : Type u) [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L],
      (Fintype.card P : ℤ) ^ k * (count P L E - countD P L ps E) = p.eval (ProjectivePlane.order P L : ℤ)
  | [], E, _, _ => by
    refine ⟨0, 0, fun P L _ _ _ _ => ?_⟩
    have h2 : countD P L [] E = count P L E := cnt_congr fun s => by simp [Dist]
    rw [h2]; simp
  | q :: ps, E, hg, h => by
    rw [quo, List.tail_append_of_ne_nil (quo_ne_nil _ _)] at h
    obtain ⟨k, p, h1⟩ := countD_near hg.2.2 fun F hF => h F (List.mem_append_left _ hF)
    obtain ⟨l, r, h2⟩ := countD_poly hg.2.2 fun F hF => h F (List.mem_append_right _ hF)
    refine ⟨k + l + 1, ptsPoly * ptsPoly ^ l * p + ptsPoly ^ k * r, fun P L _ _ _ _ => ?_⟩
    have e := countD_cons (P := P) (L := L) hg.1 hg.2.1 E
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, eval_ptsPoly, ← h1 P L, ← h2 P L]
    linear_combination -(Fintype.card P : ℤ) ^ (k + l) * e

/-- **The planar graph counts Möbius-Kantor configurations**, up to a polynomial in the order. -/
theorem mob_count : ∃ (k : ℕ) (p : Polynomial ℤ), ∀ (P L : Type u) [Membership P L] [ProjectivePlane P L] [Fintype P]
    [Fintype L], (Fintype.card P : ℤ) ^ k * ((Fintype.card P : ℤ) ^ 16 * count P L mobP - countD P L mkPairs mkP) =
      p.eval (ProjectivePlane.order P L : ℤ) := by
  obtain ⟨k, p, h⟩ := mob_near.{u}
  obtain ⟨l, q, h'⟩ := countD_near.{u} (ps := mkPairs) (E := mkP) (by decide +kernel)
    (forall_of_refs DataM.tree_ok (cs := DataM.mkQ) (by decide +kernel) (by decide +kernel))
  refine ⟨k + l, ptsPoly ^ l * p + ptsPoly ^ k * q, fun P L _ _ _ _ => ?_⟩
  have h1 := h P L
  rw [mob8_eq] at h1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, eval_ptsPoly, ← h1, ← h' P L]
  ring

/-! ### Möbius-Kantor configurations over a field -/

theorem mk_distinct {P L : Type u} [Membership P L] [ProjectivePlane P L]
    {p0 p1 p2 p3 p4 p5 p6 p7 : P} {l0 l1 l2 l3 l4 l5 l6 l7 : L}
    (h00 : p0 ∈ l0) (h01 : p1 ∈ l0) (h03 : p3 ∈ l0) (h11 : p1 ∈ l1) (h12 : p2 ∈ l1) (h14 : p4 ∈ l1) (h22 : p2 ∈ l2) (h23 : p3 ∈ l2) (h25 : p5 ∈ l2) (h33 : p3 ∈ l3) (h34 : p4 ∈ l3) (h36 : p6 ∈ l3) (h44 : p4 ∈ l4) (h45 : p5 ∈ l4) (h47 : p7 ∈ l4) (h55 : p5 ∈ l5) (h56 : p6 ∈ l5) (h50 : p0 ∈ l5) (h66 : p6 ∈ l6) (h67 : p7 ∈ l6) (h61 : p1 ∈ l6) (h77 : p7 ∈ l7) (h70 : p0 ∈ l7) (h72 : p2 ∈ l7)
    (m07 : l0 ≠ l7) (m45 : l4 ≠ l5) (n01 : p0 ≠ p1) (n02 : p0 ≠ p2) (n56 : p5 ≠ p6) :
    (p0 ≠ p3 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p2 ≠ p4 ∧ p1 ≠ p2 ∧ p0 ≠ p7 ∧ p2 ≠ p7 ∧ p2 ≠ p5 ∧ p3 ≠ p5 ∧ p2 ≠ p3 ∧ p3 ≠ p6 ∧ p4 ≠ p6 ∧ p3 ≠ p4 ∧ p4 ≠ p7 ∧ p5 ≠ p7 ∧ p4 ≠ p5 ∧ p5 ≠ p0 ∧ p6 ≠ p0 ∧ p5 ≠ p6 ∧ p6 ≠ p1 ∧ p7 ≠ p1 ∧ p6 ≠ p7) ∧ p2 ∉ l0 := by
  have key := fun (p q : P) (l k : L) (h1 : p ∈ l) (h2 : q ∈ l) (h3 : p ∈ k) (h4 : q ∈ k) =>
    Nondegenerate.eq_or_eq h1 h2 h3 h4
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> grind (branches := 30) (ematch := 20)

/-- A Möbius-Kantor configuration in the plane over a field gives a root of `t² + t + 1`. -/
theorem root_of_mk {K : Type u} [Field K] [DecidableEq K]
    {p0 p1 p2 p3 p4 p5 p6 p7 l0 l1 l2 l3 l4 l5 l6 l7 : ℙ K (Fin 3 → K)}
    (h00 : p0 ∈ l0) (h01 : p1 ∈ l0) (h03 : p3 ∈ l0) (h11 : p1 ∈ l1) (h12 : p2 ∈ l1) (h14 : p4 ∈ l1) (h22 : p2 ∈ l2) (h23 : p3 ∈ l2) (h25 : p5 ∈ l2) (h33 : p3 ∈ l3) (h34 : p4 ∈ l3) (h36 : p6 ∈ l3) (h44 : p4 ∈ l4) (h45 : p5 ∈ l4) (h47 : p7 ∈ l4) (h55 : p5 ∈ l5) (h56 : p6 ∈ l5) (h50 : p0 ∈ l5) (h66 : p6 ∈ l6) (h67 : p7 ∈ l6) (h61 : p1 ∈ l6) (h77 : p7 ∈ l7) (h70 : p0 ∈ l7) (h72 : p2 ∈ l7)
    (m07 : l0 ≠ l7) (m45 : l4 ≠ l5) (n01 : p0 ≠ p1) (n02 : p0 ≠ p2) (n56 : p5 ≠ p6) :
    ∃ t : K, t ^ 2 + t + 1 = 0 := by
  obtain ⟨⟨d03, d13, d14, d24, d12, d07, d27, d25, d35, d23, d36, d46, d34, d47, d57, d45, d50, d60, d56, d61, d71, d67⟩, off⟩ := mk_distinct h00 h01 h03 h11 h12 h14 h22 h23 h25 h33 h34 h36 h44 h45 h47 h55 h56 h50 h66 h67 h61 h77 h70 h72 m07 m45 n01 n02 n56
  obtain ⟨s0, t0, hs0, ht0, e0⟩ := relation h03 h00 h01 d03 d13 n01
  obtain ⟨s1, t1, hs1, ht1, e1⟩ := relation h14 h11 h12 d14 d24 d12
  obtain ⟨s2, t2, hs2, ht2, e2⟩ := relation h77 h70 h72 d07 d27 n02
  obtain ⟨s3, t3, hs3, ht3, e3⟩ := relation h25 h22 h23 d25 d35 d23
  obtain ⟨s4, t4, hs4, ht4, e4⟩ := relation h36 h33 h34 d36 d46 d34
  obtain ⟨s5, t5, hs5, ht5, e5⟩ := relation h47 h44 h45 d47 d57 d45
  obtain ⟨s6, t6, hs6, ht6, e6⟩ := relation h50 h55 h56 d50 d60 d56
  obtain ⟨s7, t7, hs7, ht7, e7⟩ := relation h61 h66 h67 d61 d71 d67
  have ind : ∀ x y z : K, x • p0.rep + y • p1.rep + z • p2.rep = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
    intro x y z h
    have hz : z = 0 := by
      have := congrArg (· ⬝ᵥ l0.rep) h
      simp only [add_dotProduct, smul_dotProduct, (mem_rep _ _).1 h00, (mem_rep _ _).1 h01, mul_zero, zero_add,
        zero_dotProduct, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right fun h => off ((mem_rep _ _).2 h)
    have hx : x = 0 := by
      by_contra hx
      refine n01 (eq_of_smul (s := -x⁻¹ * y) ?_)
      rw [hz, zero_smul, add_zero] at h
      have := congrArg (x⁻¹ • ·) h
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hx, one_smul, smul_zero] at this
      rw [eq_neg_of_add_eq_zero_left this, neg_mul, neg_smul]
    refine ⟨hx, ?_, hz⟩
    rw [hx, hz, zero_smul, zero_smul, zero_add, add_zero] at h
    exact (smul_eq_zero.1 h).resolve_right p1.rep_ne_zero
  -- p3 = s0 p0 + t0 p1, p4 = s1 p1 + t1 p2, p7 = s2 p0 + t2 p2, p5 = s3 p2 + t3 p3, p6 = s4 p3 + t4 p4
  obtain ⟨a1, a2, a3⟩ := ind (t5 * t3 * s0 - s2) (s5 * s1 + t5 * t3 * t0) (s5 * t1 + t5 * s3 - t2) (by
    have e := e5; rw [e2, e3, e1, e0] at e
    linear_combination (norm := module) -e)
  obtain ⟨b1, b2, b3⟩ := ind (s6 * t3 * s0 + t6 * s4 * s0 - 1) (s6 * t3 * t0 + t6 * (s4 * t0 + t4 * s1)) (s6 * s3 + t6 * t4 * t1) (by
    have e := e6; rw [e4, e3, e1, e0] at e
    linear_combination (norm := module) -e)
  obtain ⟨c1, c2, c3⟩ := ind (s7 * s4 * s0 + t7 * s2) (s7 * (s4 * t0 + t4 * s1) - 1) (s7 * t4 * t1 + t7 * t2) (by
    have e := e7; rw [e4, e2, e1, e0] at e
    linear_combination (norm := module) -e)
  -- with T = s0 s1 t2 and S = s2 t0 t1
  have q1 : t3 * (s0 * s1 * t2 + s2 * t0 * t1) = s2 * s3 * s1 := by
    linear_combination (-t3 * s0 * s1) * a3 + (t3 * s0 * t1) * a2 - (t3 * t0 * t1 - s3 * s1) * a1
  have q2 : t4 * t1 * t3 * t0 = s3 * (s4 * t0 + t4 * s1) := by
    refine mul_left_cancel₀ (mul_ne_zero hs6 ht6) ?_
    linear_combination (s6 * t3 * t0) * b3 - (s6 * s3) * b2
  have q3 : s4 * s0 * t2 = t4 * t1 * s2 := by
    refine mul_left_cancel₀ (mul_ne_zero hs7 ht7) ?_
    linear_combination (t7 * t2) * c1 - (t7 * s2) * c3
  have hS : s2 * t0 * t1 ≠ 0 := mul_ne_zero (mul_ne_zero hs2 ht0) ht1
  have main : (s0 * s1 * t2) ^ 2 + (s0 * s1 * t2) * (s2 * t0 * t1) + (s2 * t0 * t1) ^ 2 = 0 := by
    refine mul_left_cancel₀ (mul_ne_zero ht3 ht4) ?_
    linear_combination (s0 * s1 * t2 + s2 * t0 * t1) * t4 * q1 - (s1 * s2 * s0 * t2) * q2 - (s1 * s2 * s3 * t0) * q3
  refine ⟨(s0 * s1 * t2) / (s2 * t0 * t1), ?_⟩
  field_simp
  linear_combination main

theorem mob_side (b c : Fin 16 → Bool) (h : ∀ i j : Fin 16, ((i : ℕ), (j : ℕ)) ∈ mobP → c j = !b i) :
    (∀ i, b i = b 0) ∧ ∀ j, c j = !b 0 := by
  have l0 : c 0 = !b 0 := by rw [h 0 0 (by decide)]
  have l8 : c 8 = !b 0 := by rw [h 0 8 (by decide)]
  have l13 : c 13 = !b 0 := by rw [h 0 13 (by decide)]
  have p3 : b 3 = b 0 := by have e := h 3 8 (by decide); rw [l8] at e; simpa using e.symm
  have l11 : c 11 = !b 0 := by rw [h 3 11 (by decide), p3]
  have p4 : b 4 = b 0 := by have e := h 4 11 (by decide); rw [l11] at e; simpa using e.symm
  have l12 : c 12 = !b 0 := by rw [h 4 12 (by decide), p4]
  have p6 : b 6 = b 0 := by have e := h 6 13 (by decide); rw [l13] at e; simpa using e.symm
  have p8 : b 8 = b 0 := by have e := h 8 0 (by decide); rw [l0] at e; simpa using e.symm
  have l7 : c 7 = !b 0 := by rw [h 8 7 (by decide), p8]
  have p9 : b 9 = b 0 := by have e := h 9 0 (by decide); rw [l0] at e; simpa using e.symm
  have l6 : c 6 = !b 0 := by rw [h 9 6 (by decide), p9]
  have l14 : c 14 = !b 0 := by rw [h 9 14 (by decide), p9]
  have p11 : b 11 = b 0 := by have e := h 11 11 (by decide); rw [l11] at e; simpa using e.symm
  have p12 : b 12 = b 0 := by have e := h 12 12 (by decide); rw [l12] at e; simpa using e.symm
  have p14 : b 14 = b 0 := by have e := h 14 6 (by decide); rw [l6] at e; simpa using e.symm
  have p15 : b 15 = b 0 := by have e := h 15 7 (by decide); rw [l7] at e; simpa using e.symm
  have l15 : c 15 = !b 0 := by rw [h 15 15 (by decide), p15]
  have p1 : b 1 = b 0 := by have e := h 1 6 (by decide); rw [l6] at e; simpa using e.symm
  have l9 : c 9 = !b 0 := by rw [h 1 9 (by decide), p1]
  have p2 : b 2 = b 0 := by have e := h 2 9 (by decide); rw [l9] at e; simpa using e.symm
  have l10 : c 10 = !b 0 := by rw [h 2 10 (by decide), p2]
  have l3 : c 3 = !b 0 := by rw [h 3 3 (by decide), p3]
  have l4 : c 4 = !b 0 := by rw [h 4 4 (by decide), p4]
  have p5 : b 5 = b 0 := by have e := h 5 10 (by decide); rw [l10] at e; simpa using e.symm
  have l5 : c 5 = !b 0 := by rw [h 6 5 (by decide), p6]
  have p7 : b 7 = b 0 := by have e := h 7 7 (by decide); rw [l7] at e; simpa using e.symm
  have p10 : b 10 = b 0 := by have e := h 10 9 (by decide); rw [l9] at e; simpa using e.symm
  have l2 : c 2 = !b 0 := by rw [h 11 2 (by decide), p11]
  have l1 : c 1 = !b 0 := by rw [h 12 1 (by decide), p12]
  have p13 : b 13 = b 0 := by have e := h 13 2 (by decide); rw [l2] at e; simpa using e.symm
  constructor
  · intro i; fin_cases i
    exacts [rfl, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
  · intro j; fin_cases j
    exacts [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15]


/-! ### The planes over `ZMod p` -/

/-- The plane over `K`. -/
abbrev PG (K : Type u) [Field K] := ℙ K (Fin 3 → K)

/-- Without a root of `t² + t + 1` there is no Möbius-Kantor configuration. -/
theorem countD_zero {K : Type u} [Field K] [DecidableEq K] [Fintype (PG K)] (h : ∀ t : K, t ^ 2 + t + 1 ≠ 0) :
    countD (PG K) (PG K) mkPairs mkP = 0 := by
  refine Finset.sum_eq_zero fun s _ => ite_eq_right ?_
  rintro ⟨hs, hd⟩
  have m : ∀ i j : Fin 16, ((i : ℕ), (j : ℕ)) ∈ mkP → s.1 i ∈ s.2 j := hs
  simp only [Dist, mkPairs, Equal, ite_true, Bool.false_eq_true, ite_false, true_and] at hd
  obtain ⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩ := hd
  obtain ⟨t, ht⟩ := root_of_mk
    (m 0 0 (by decide))
    (m 1 0 (by decide))
    (m 3 0 (by decide))
    (m 1 1 (by decide))
    (m 2 1 (by decide))
    (m 4 1 (by decide))
    (m 2 2 (by decide))
    (m 3 2 (by decide))
    (m 5 2 (by decide))
    (m 3 3 (by decide))
    (m 4 3 (by decide))
    (m 6 3 (by decide))
    (m 4 4 (by decide))
    (m 5 4 (by decide))
    (m 7 4 (by decide))
    (m 5 5 (by decide))
    (m 6 5 (by decide))
    (m 0 5 (by decide))
    (m 6 6 (by decide))
    (m 7 6 (by decide))
    (m 1 6 (by decide))
    (m 7 7 (by decide))
    (m 0 7 (by decide))
    (m 2 7 (by decide))
    d5 d4 d3 d2 d1
  exact h t ht

def vP (i : Fin 16) : Fin 3 → ZMod 7 :=
  (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![0, 1, 1], ![1, 1, 3], ![1, 3, 2], ![1, 0, 2]] : Fin 8 → Fin 3 → ZMod 7)
    ⟨i % 8, Nat.mod_lt _ (by decide)⟩

def vL (i : Fin 16) : Fin 3 → ZMod 7 :=
  (![![0, 0, 1], ![1, 0, 0], ![1, -1, 0], ![1, -1, 1], ![2, 1, -1], ![0, 3, -1], ![2, 0, -1], ![0, 1, 0]] : Fin 8 → Fin 3 → ZMod 7)
    ⟨i % 8, Nat.mod_lt _ (by decide)⟩

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem vP_ne (i : Fin 16) : vP i ≠ 0 := by revert i; decide
theorem vL_ne (i : Fin 16) : vL i ≠ 0 := by revert i; decide

/-- The plane over `ZMod 7` has a Möbius-Kantor configuration. -/
theorem countD_seven [Fintype (PG (ZMod 7))] : 0 < countD (PG (ZMod 7)) (PG (ZMod 7)) mkPairs mkP := by
  let p : Fin 16 → PG (ZMod 7) := fun i => Projectivization.mk _ (vP i) (vP_ne i)
  let l : Fin 16 → PG (ZMod 7) := fun i => Projectivization.mk _ (vL i) (vL_ne i)
  have mem : ∀ i j, p i ∈ l j ↔ vP i ⬝ᵥ vL j = 0 := fun i j => Projectivization.orthogonal_mk (vP_ne i) (vL_ne j)
  have hs : Sat mkP ((p, l) : Asg (PG (ZMod 7)) (PG (ZMod 7))) := by
    intro i j hij
    refine (mem i j).2 ?_
    revert i j; decide
  have np : ∀ i j k, vP i ⬝ᵥ vL k = 0 → vP j ⬝ᵥ vL k ≠ 0 → p i ≠ p j := fun i j k h1 h2 e =>
    h2 ((mem j k).1 (e ▸ (mem i k).2 h1))
  have nl : ∀ i j k, vP k ⬝ᵥ vL i = 0 → vP k ⬝ᵥ vL j ≠ 0 → l i ≠ l j := fun i j k h1 h2 e =>
    h2 ((mem k j).1 (e ▸ (mem k i).2 h1))
  have hd : Dist mkPairs ((p, l) : Asg (PG (ZMod 7)) (PG (ZMod 7))) := by
    simp only [Dist, mkPairs, Equal, ite_true, Bool.false_eq_true, ite_false, true_and]
    exact ⟨⟨⟨⟨np 5 6 2 (by decide) (by decide), np 0 2 0 (by decide) (by decide)⟩, np 0 1 7 (by decide) (by decide)⟩,
      nl 4 5 4 (by decide) (by decide)⟩, nl 0 7 1 (by decide) (by decide)⟩
  unfold countD cnt
  refine Finset.sum_pos' (fun s _ => by split_ifs <;> simp) ⟨(p, l), Finset.mem_univ _, ?_⟩
  rw [ite_eq_left ⟨hs, hd⟩]; exact one_pos

/-- The plane over a field is its own dual. -/
theorem count_self_dual {K : Type u} [Field K] [DecidableEq K] [Fintype (PG K)] (E : Pattern) :
    count (Dual (PG K)) (Dual (PG K)) E = count (PG K) (PG K) E := by
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : Sat (P := Dual (PG K)) (L := Dual (PG K)) E s ↔ Sat (P := PG K) (L := PG K) E s := by
    refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
    have h1 : ((show Dual (PG K) from s.1 i) ∈ (show Dual (PG K) from s.2 j)) ↔
      ((show PG K from s.2 j) ∈ (show PG K from s.1 i)) := Iff.rfl
    refine h1.trans ((mem_rep _ _).trans (Iff.trans ?_ (mem_rep _ _).symm))
    rw [dotProduct_comm]
  by_cases h' : Sat (P := PG K) (L := PG K) E s
  · exact (ite_eq_left (h.2 h')).trans (ite_eq_left h').symm
  · exact (ite_eq_right (mt h.1 h')).trans (ite_eq_right h').symm

/-- No root of `t² + t + 1` modulo a prime that is 2 modulo 3. -/
theorem no_root {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2) (t : ZMod p) : t ^ 2 + t + 1 ≠ 0 := by
  intro h
  have h3 : t ^ 3 = 1 := by linear_combination (t - 1) * h
  have h1 : t ≠ 1 := by
    rintro rfl
    have : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
    have := (ZMod.natCast_eq_zero_iff _ _).1 this
    have := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 this
    omega
  have h0 : t ≠ 0 := by rintro rfl; simp at h
  have ho : orderOf t = 3 := orderOf_eq_prime h3 h1
  have := ho ▸ ZMod.orderOf_dvd_card_sub_one h0
  have := (Fact.out : p.Prime).two_le
  omega

/-- **A planar count that is not a polynomial.** For the planar graph `mobP` with 32 vertices there is no polynomial `r`
such that the number of homomorphisms to the incidence graph of the plane over `ZMod p` is `r(p)` for all primes `p`. -/
theorem not_polynomial : ¬ ∃ r : Polynomial ℚ, ∀ (p : ℕ) [Fact p.Prime],
    (homs (patG mobP) (inc (PG (ZMod p)) (PG (ZMod p))) : ℚ) = r.eval (p : ℚ) := by
  rintro ⟨r, hr⟩
  obtain ⟨k, q, h⟩ := mob_count.{0}
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have key : ∀ (p : ℕ) [Fact p.Prime] [Fintype (PG (ZMod p))],
      ((ptsPoly.map f) ^ (k + 16) * r - 2 * q.map f).eval (p : ℚ) =
        2 * ((Fintype.card (PG (ZMod p)) : ℚ) ^ k * (countD (PG (ZMod p)) (PG (ZMod p)) mkPairs mkP : ℚ)) := by
    intro p _ _
    have ho : ProjectivePlane.order (PG (ZMod p)) (PG (ZMod p)) = p := by rw [order_field, Nat.card_zmod]
    have e1 := homs_pat (P := PG (ZMod p)) (L := PG (ZMod p)) mob_side
    rw [count_self_dual] at e1
    have e2 := h (PG (ZMod p)) (PG (ZMod p))
    have e3 := eval_ptsPoly (PG (ZMod p)) (PG (ZMod p))
    rw [ho] at e2 e3
    have cast : ∀ g : Polynomial ℤ, (g.map f).eval (p : ℚ) = ((g.eval (p : ℤ) : ℤ) : ℚ) := fun g => by
      simp [f]
    have e1' := congrArg (Int.cast (R := ℚ)) e1
    push_cast at e1'
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, cast, ← e2, e3, ← hr p, e1']
    push_cast
    simp only [Polynomial.eval_ofNat]
    ring
  have zero : (ptsPoly.map f) ^ (k + 16) * r - 2 * q.map f = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    have inf : {p : ℕ | p.Prime ∧ p % 3 = 2}.Infinite := by
      refine Set.infinite_of_forall_exists_gt fun N => ?_
      obtain ⟨p, hN, hp, h⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 3) (a := 2) (by decide) N
      refine ⟨p, ⟨hp, ?_⟩, hN⟩
      have := (ZMod.natCast_eq_natCast_iff' p 2 3).1 (by exact_mod_cast h)
      simpa using this
    refine (inf.image (Nat.cast_injective (R := ℚ)).injOn).mono ?_
    rintro _ ⟨p, ⟨hp, hp3⟩, rfl⟩
    have := Fact.mk hp
    have := Fintype.ofFinite (PG (ZMod p))
    change Polynomial.eval _ _ = 0
    rw [key p, countD_zero (no_root hp3)]; simp
  have := Fintype.ofFinite (PG (ZMod 7))
  have h7 := key 7
  rw [zero, Polynomial.eval_zero] at h7
  have hc := countD_seven
  have hv := card_P_ne (PG (ZMod 7)) (PG (ZMod 7))
  have h1 : (countD (PG (ZMod 7)) (PG (ZMod 7)) mkPairs mkP : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have h2 : (Fintype.card (PG (ZMod 7)) : ℚ) ≠ 0 := by exact_mod_cast hv
  exact absurd h7.symm (mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero _ h2) h1))

end Planes
