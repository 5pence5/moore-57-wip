import Halving.Random

/-!
# Projective planes: colour each point by the majority of its lines

`S` is a set of `K` red lines. A point is red when more than half of its lines are in `S`; a tie is
settled by a set `τ` of points. For a line `l`, the other lines split into the pencils at the points
of `l`, so the total weight of `l` over all `S` and `τ` is a product.
-/

open Finset Configuration

namespace Halving.Plane

set_option linter.unusedSectionVars false

/-- digit of a weighted count; as `count_digit`, with values up to `M` -/
theorem digit_weighted {V : Type*} [Fintype V] [DecidableEq V] (B K M : ℕ) (F : Finset V → ℕ)
    (hF : ∀ S, F S ≤ M) (hB : 2 ^ Fintype.card V * M < B) (hK : K ≤ Fintype.card V) :
    ∑ S ∈ powersetCard K (univ : Finset V), F S =
      (∑ S : Finset V, B ^ #S * F S) / B ^ K % B := by
  set c : ℕ → ℕ := fun i => ∑ S ∈ powersetCard i (univ : Finset V), F S with hc
  have h1 : ∑ S : Finset V, B ^ #S * F S = ∑ i ∈ range (Fintype.card V + 1), c i * B ^ i := by
    rw [← powerset_univ, sum_powerset, card_univ]
    refine sum_congr rfl fun i _ => ?_
    rw [hc, sum_mul]
    exact sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2, mul_comm]
  rw [h1, digit_sum B c (fun i => ?_) _ K (by omega)]
  refine lt_of_le_of_lt ?_ hB
  calc c i ≤ ∑ S ∈ powersetCard i (univ : Finset V), M := sum_le_sum fun S _ => hF S
    _ ≤ ∑ S ∈ (univ : Finset V).powerset, M :=
        sum_le_sum_of_subset fun S hS => mem_powerset.2 (mem_powersetCard.1 hS).1
    _ = 2 ^ Fintype.card V * M := by simp

/-- weight of a point with `t` red lines out of `k`: `hi` if it is red, `lo` if it is blue -/
def W (k hi lo t : ℕ) : ℕ := if k < 2 * t then 2 * hi else if 2 * t = k then hi + lo else 2 * lo

/-- one pencil of `q` further lines, `e = 1` if the line itself is red -/
def pencil (q B hi lo e : ℕ) : ℕ := ∑ j ∈ range (q + 1), q.choose j * (B ^ j * W (q + 1) hi lo (j + e))

def total (q B hi lo : ℕ) : ℕ := pencil q B hi lo 0 ^ (q + 1) + B * pencil q B hi lo 1 ^ (q + 1)

variable {Pt L : Type*} [Membership Pt L] [Fintype Pt] [DecidableEq Pt] [Fintype L]
    [DecidableEq L] [ProjectivePlane Pt L] [∀ (p : Pt) (l : L), Decidable (p ∈ l)]

/-- points of a line -/
def pts (Pt : Type*) {L : Type*} [Membership Pt L] [Fintype Pt]
    [∀ (p : Pt) (l : L), Decidable (p ∈ l)] (l : L) : Finset Pt := univ.filter fun p => p ∈ l
/-- lines through a point -/
def thr (L : Type*) {Pt : Type*} [Membership Pt L] [Fintype L]
    [∀ (p : Pt) (l : L), Decidable (p ∈ l)] (p : Pt) : Finset L := univ.filter fun l => p ∈ l

lemma card_pts (l : L) : #(pts Pt l) = ProjectivePlane.order Pt L + 1 := by
  rw [← ProjectivePlane.pointCount_eq Pt l, pointCount, Nat.card_eq_fintype_card,
    Fintype.card_subtype, pts]

lemma card_thr (p : Pt) : #(thr L p) = ProjectivePlane.order Pt L + 1 := by
  rw [← ProjectivePlane.lineCount_eq L p, lineCount, Nat.card_eq_fintype_card,
    Fintype.card_subtype, thr]

def D (l : L) (p : Pt) : Finset L := (thr L p).erase l

lemma D_disj (l : L) : ∀ p ∈ pts Pt l, ∀ p' ∈ pts Pt l, p ≠ p' → Disjoint (D l p) (D l p') := by
  intro p hp p' hp' h
  rw [disjoint_left]
  intro m hm hm'
  simp only [D, thr, pts, mem_erase, mem_filter, mem_univ, true_and] at hm hm' hp hp'
  exact (Nondegenerate.eq_or_eq hp hp' hm.2 hm'.2).elim h fun e => hm.1 e.symm

lemma l_notMem (l : L) : l ∉ (pts Pt l).biUnion (D l) := by simp [D]

lemma univ_eq (l : L) : (univ : Finset L) = insert l ((pts Pt l).biUnion (D l)) := by
  symm; rw [eq_univ_iff_forall]; intro m
  by_cases h : m = l
  · exact h ▸ mem_insert_self _ _
  refine mem_insert_of_mem (mem_biUnion.2 ?_)
  have := HasPoints.mkPoint_ax (P := Pt) (Ne.symm h)
  exact ⟨HasPoints.mkPoint (Ne.symm h), by simpa [pts] using this.1,
    by simpa [D, thr, h] using this.2⟩

/-- number of red lines through `p` -/
def deg (S : Finset L) (p : Pt) : ℕ := #(S ∩ thr L p)

variable (B hi lo : ℕ)

lemma part_sum (l : L) (e : ℕ) (f : Finset L → Finset L)
    (hf : ∀ S ⊆ (pts Pt l).biUnion (D l), #(f S) = #S + e ∧
      ∀ p ∈ pts Pt l, deg (f S) p = #(S ∩ D l p) + e) :
    ∑ S ∈ ((pts Pt l).biUnion (D l)).powerset,
      B ^ #(f S) * ∏ p ∈ pts Pt l, W (ProjectivePlane.order Pt L + 1) hi lo (deg (f S) p) =
      B ^ e * pencil (ProjectivePlane.order Pt L) B hi lo e ^ (ProjectivePlane.order Pt L + 1) := by
  set q := ProjectivePlane.order Pt L with hq
  have h := sum_blocks (pts Pt l) (D l) (D_disj l)
    (fun _ R => B ^ #R * W (q + 1) hi lo (#R + e))
  have h2 : ∀ p ∈ pts Pt l, ∑ R ∈ (D l p).powerset, B ^ #R * W (q + 1) hi lo (#R + e) =
      pencil q B hi lo e := by
    intro p hp
    have hc : #(D l p) = q := by
      rw [D, card_erase_of_mem (by simpa [pts, thr] using hp), card_thr]; rfl
    rw [sum_size (D l p) fun j => B ^ j * W (q + 1) hi lo (j + e), hc]
    rfl
  rw [prod_congr rfl h2, prod_const, card_pts] at h
  rw [← h, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hS := mem_powerset.1 hS
  obtain ⟨h3, h4⟩ := hf S hS
  have h5 : #S = ∑ p ∈ pts Pt l, #(S ∩ D l p) := by
    rw [← card_biUnion, ← inter_biUnion, inter_eq_left.2 hS]
    intro p hp p' hp' hne
    exact (D_disj l p hp p' hp' hne).mono inter_subset_right inter_subset_right
  rw [h3, prod_mul_distrib, prod_pow_eq_pow_sum, ← h5, prod_congr rfl fun p hp => by rw [h4 p hp]]
  rw [pow_add]; ring

lemma line_sum (l : L) :
    ∑ S : Finset L, B ^ #S *
      ∏ p ∈ pts Pt l, W (ProjectivePlane.order Pt L + 1) hi lo (deg S p) =
      total (ProjectivePlane.order Pt L) B hi lo := by
  have hl := l_notMem (Pt := Pt) l
  have hmem : ∀ p ∈ pts Pt l, l ∈ thr L p := fun p hp => by simpa [pts, thr] using hp
  have h0 := part_sum B hi lo l 0 id fun S hS => ⟨rfl, fun p hp => by
    have : l ∉ S := fun h => hl (hS h)
    rw [deg, add_zero]
    congr 1; ext m; simp only [D, mem_inter, mem_erase, id]
    exact ⟨fun h => ⟨h.1, fun e => this (e ▸ h.1), h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩⟩
  have h1 := part_sum B hi lo l 1 (insert l) fun S hS =>
    ⟨card_insert_of_notMem fun h => hl (hS h), fun p hp => by
      have : l ∉ S := fun h => hl (hS h)
      rw [deg, insert_inter_of_mem (hmem p hp), card_insert_of_notMem (by simp [this])]
      congr 2; ext m; simp only [D, mem_inter, mem_erase]
      exact ⟨fun h => ⟨h.1, fun e => this (e ▸ h.1), h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩⟩
  simp only [id] at h0
  rw [← powerset_univ, univ_eq (Pt := Pt) l, sum_point hl, h0, h1]
  simp [total]

/-- red points -/
def col (k : ℕ) (S : Finset L) (τ : Finset Pt) : Finset Pt :=
  univ.filter fun p => k < 2 * deg S p ∨ (2 * deg S p = k ∧ p ∈ τ)

omit [ProjectivePlane Pt L] in
/-- sum over the ways to settle ties -/
lemma tie_sum (k : ℕ) (S : Finset L) (l : L) :
    ∑ τ : Finset Pt, ∏ p ∈ pts Pt l, (if p ∈ col k S τ then hi else lo) =
      2 ^ (Fintype.card Pt - #(pts Pt l)) * ∏ p ∈ pts Pt l, W k hi lo (deg S p) := by
  have h := sum_split (R := ℕ) (disjoint_compl_right (a := pts Pt l)) (C := univ) (by simp)
    (fun τ => ∏ p ∈ pts Pt l, (if p ∈ col k S τ then hi else lo)) (fun _ => 1)
  rw [powerset_univ] at h
  simp only [mul_one, sum_const, card_powerset, card_compl, smul_eq_mul] at h
  have h1 : ∀ τ : Finset Pt, ∏ p ∈ pts Pt l, (if p ∈ col k S (τ ∩ pts Pt l) then hi else lo) =
      ∏ p ∈ pts Pt l, (if p ∈ col k S τ then hi else lo) := fun τ =>
    prod_congr rfl fun p hp => by simp [col, hp]
  rw [sum_congr rfl fun τ _ => h1 τ] at h
  rw [h, mul_comm]; congr 1
  have h2 := prod_add (fun p => if k < 2 * deg S p ∨ 2 * deg S p = k then hi else lo)
    (fun p => if k < 2 * deg S p then hi else lo) (pts Pt l)
  have h3 : ∀ p, (if k < 2 * deg S p ∨ 2 * deg S p = k then hi else lo) +
      (if k < 2 * deg S p then hi else lo) = W k hi lo (deg S p) := fun p => by
    unfold W; split_ifs <;> omega
  rw [← prod_congr rfl fun p _ => h3 p, h2]
  refine sum_congr rfl fun τ hτ => ?_
  have hτ := mem_powerset.1 hτ
  rw [← prod_sdiff hτ, mul_comm]
  congr 1
  · exact prod_congr rfl fun p hp => by simp [col, hp]
  · exact prod_congr rfl fun p hp => by simp [col, (mem_sdiff.1 hp).2]

/-- the two weights of a line -/
lemma weights (b : ℕ) (T : Finset Pt) (l : L) :
    b ^ #(pts Pt l ∩ T) = ∏ p ∈ pts Pt l, (if p ∈ T then b else 1) ∧
    b ^ #(pts Pt l \ T) = ∏ p ∈ pts Pt l, (if p ∈ T then 1 else b) := by
  constructor
  · rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter]
  · rw [prod_ite, prod_const, prod_const, one_pow, one_mul, filter_notMem_eq_sdiff]

def phi (b : ℕ) (T : Finset Pt) (l : L) : ℕ := b ^ #(pts Pt l ∩ T) + b ^ #(pts Pt l \ T)

/-- digit `K` in base `B` -/
def dig (B K x : ℕ) : ℕ := x / B ^ K % B

lemma prod_W_le {b : ℕ} (hb : 1 ≤ b) (k : ℕ) (S : Finset L) (l : L) :
    ∏ p ∈ pts Pt l, W k b 1 (deg S p) ≤ (2 * b) ^ #(pts Pt l) ∧
    ∏ p ∈ pts Pt l, W k 1 b (deg S p) ≤ (2 * b) ^ #(pts Pt l) := by
  constructor <;> refine prod_le_pow_card _ _ _ fun p _ => ?_ <;> unfold W <;> split_ifs <;> omega

/-- Sum of the weight of a line over all `K`-sets of lines and all ways to settle ties. -/
lemma phi_sum {b B K : ℕ} (hb : 1 ≤ b) (hK : K ≤ Fintype.card L)
    (hB : 2 ^ Fintype.card L * (2 * b) ^ (ProjectivePlane.order Pt L + 1) < B) (l : L) :
    ∑ S ∈ powersetCard K (univ : Finset L), ∑ τ : Finset Pt,
      phi b (col (ProjectivePlane.order Pt L + 1) S τ) l =
    2 ^ (Fintype.card Pt - (ProjectivePlane.order Pt L + 1)) *
      (dig B K (total (ProjectivePlane.order Pt L) B b 1) +
        dig B K (total (ProjectivePlane.order Pt L) B 1 b)) := by
  set k := ProjectivePlane.order Pt L + 1 with hk
  have hc : #(pts Pt l) = k := card_pts l
  have h1 : ∀ S : Finset L, ∑ τ : Finset Pt, phi b (col k S τ) l =
      2 ^ (Fintype.card Pt - k) * (∏ p ∈ pts Pt l, W k b 1 (deg S p) +
        ∏ p ∈ pts Pt l, W k 1 b (deg S p)) := fun S => by
    unfold phi
    rw [sum_add_distrib, sum_congr rfl fun τ _ => (weights b (col k S τ) l).1,
      sum_congr rfl fun τ _ => (weights b (col k S τ) l).2, tie_sum, tie_sum, hc]; ring
  rw [sum_congr rfl fun S _ => h1 S, ← mul_sum, sum_add_distrib,
    digit_weighted B K ((2 * b) ^ k) _ (fun S => hc ▸ (prod_W_le hb k S l).1) hB hK,
    digit_weighted B K ((2 * b) ^ k) _ (fun S => hc ▸ (prod_W_le hb k S l).2) hB hK,
    line_sum, line_sum]
  rfl

lemma choose_dig {m K B : ℕ} (hB : 2 ^ m < B) (hK : K ≤ m) : m.choose K = dig B K ((1 + B) ^ m) := by
  have h := digit_weighted (V := Fin m) B K 1 (fun _ => 1) (fun _ => le_rfl)
    (by simpa using hB) (by simpa using hK)
  have h2 : ∑ S : Finset (Fin m), B ^ #S * 1 = (1 + B) ^ m := by
    have := Finset.prod_one_add (f := fun _ : Fin m => B) univ
    simpa using this.symm
  rw [h2] at h
  simpa [dig] using h

/-- the condition on the order `q`: size of the red set of lines `K`, base `2^s`, weight `b` -/
def Good (q P K s b : ℕ) : Prop :=
  let m := q ^ 2 + q + 1
  let B := 2 ^ s
  let c := 2 ^ (q + 1) * dig B K ((1 + B) ^ m) * (P + 1)
  m * (dig B K (total q B b 1) + dig B K (total q B 1 b)) + c * b ^ (q + 1 - (P + 1)) < c * b ^ P

instance (q P K s b : ℕ) : Decidable (Good q P K s b) := by unfold Good; infer_instance

/-- **Majority colouring.** If the numerical condition holds for `q`, the points of every projective
plane of order `q` have a colouring with at most `P` points of each colour on every line. -/
theorem of_good (P K s b : ℕ) (hb : 2 ≤ b)
    (hK : K ≤ ProjectivePlane.order Pt L ^ 2 + ProjectivePlane.order Pt L + 1)
    (hB : 2 ^ (ProjectivePlane.order Pt L ^ 2 + ProjectivePlane.order Pt L + 1) *
      (2 * b) ^ (ProjectivePlane.order Pt L + 1) < 2 ^ s)
    (hG : Good (ProjectivePlane.order Pt L) P K s b) :
    ∃ T : Finset Pt, ∀ l : L, #(pts Pt l ∩ T) ≤ P ∧ #(pts Pt l \ T) ≤ P := by
  have hL : Fintype.card L = ProjectivePlane.order Pt L ^ 2 + ProjectivePlane.order Pt L + 1 :=
    ProjectivePlane.card_lines Pt L
  have hP : Fintype.card Pt = ProjectivePlane.order Pt L ^ 2 + ProjectivePlane.order Pt L + 1 :=
    ProjectivePlane.card_points Pt L
  unfold Good at hG
  dsimp only at hG
  rw [← hL] at hK hB hG
  have hsum := fun l : L => phi_sum (Pt := Pt) (b := b) (by omega) hK hB l
  set k := ProjectivePlane.order Pt L + 1 with hk
  set d := dig (2 ^ s) K (total (ProjectivePlane.order Pt L) (2 ^ s) b 1) +
        dig (2 ^ s) K (total (ProjectivePlane.order Pt L) (2 ^ s) 1 b)
  have hB' : 2 ^ Fintype.card L < 2 ^ s :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hB
  rw [← choose_dig hB' hK] at hG
  set C := (Fintype.card L).choose K
  have hC : 0 < C := Nat.choose_pos hK
  have hkP : k ≤ Fintype.card Pt := by rw [hP, hk]; nlinarith
  -- a colouring with weight at most the average
  obtain ⟨T, hT⟩ : ∃ T : Finset Pt, 2 ^ k * C * ∑ l : L, phi b T l ≤ Fintype.card L * d := by
    by_contra hne
    push Not at hne
    have h1 : ∑ S ∈ powersetCard K (univ : Finset L), ∑ τ : Finset Pt, Fintype.card L * d <
        ∑ S ∈ powersetCard K (univ : Finset L), ∑ τ : Finset Pt,
          2 ^ k * C * ∑ l : L, phi b (col k S τ) l := by
      refine sum_lt_sum_of_nonempty (powersetCard_nonempty.2 (by simpa using hK)) fun S _ => ?_
      exact sum_lt_sum_of_nonempty univ_nonempty fun τ _ => hne _
    have h2 : ∑ S ∈ powersetCard K (univ : Finset L), ∑ τ : Finset Pt,
          2 ^ k * C * ∑ l : L, phi b (col k S τ) l =
        2 ^ k * C * ∑ l : L, (2 ^ (Fintype.card Pt - k) * d) := by
      have e : ∑ l : L, (2 ^ (Fintype.card Pt - k) * d) =
          ∑ S ∈ powersetCard K (univ : Finset L), ∑ τ : Finset Pt, ∑ l : L, phi b (col k S τ) l := by
        rw [sum_congr rfl fun (l : L) _ => (hsum l).symm, sum_comm]
        exact sum_congr rfl fun S _ => sum_comm
      rw [e, mul_sum]
      exact sum_congr rfl fun S _ => (mul_sum _ _ _).symm
    rw [h2] at h1
    simp only [sum_const, card_powersetCard, card_univ, smul_eq_mul, Fintype.card_finset] at h1
    have h3 : 2 ^ Fintype.card Pt = 2 ^ (Fintype.card Pt - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkP]
    rw [h3] at h1
    exact absurd h1 (not_lt.2 (le_of_eq (by ring)))
  -- pass to the least weight
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hbP : (0 : ℝ) < (b : ℝ) ^ P := by positivity
  let E : L → Finset Pt := pts Pt
  let g : ℕ → ℝ := fun i => (b : ℝ) ^ i / (b : ℝ) ^ P
  have hE : ∀ l, #(E l) = k := card_pts
  have hμ : ∀ l m, l ≠ m → #(E l ∩ E m) ≤ 1 := fun l m hlm => by
    rw [card_le_one]
    intro x hx y hy
    simp only [E, pts, mem_inter, mem_filter, mem_univ, true_and] at hx hy
    exact (Nondegenerate.eq_or_eq hx.1 hy.1 hx.2 hy.2).resolve_right hlm
  have hPhi : General.Phi E k g T = ((∑ l : L, phi b T l : ℕ) : ℝ) / (b : ℝ) ^ P := by
    unfold General.Phi
    push_cast [phi]
    rw [sum_div]
    refine sum_congr rfl fun l _ => ?_
    have e : k - General.r E T l = #(pts Pt l \ T) := by
      have := card_inter_add_card_sdiff (E l) T
      rw [hE l] at this
      simp only [General.r, E] at this ⊢; omega
    rw [e, add_div]; rfl
  have hlight : ((1 : ℕ) : ℝ) * General.Phi E k g T < (P + 1) * (1 - g (k - (P + 1))) := by
    have h1 : 2 ^ k * C * (∑ l : L, phi b T l) + 2 ^ k * C * (P + 1) * b ^ (k - (P + 1)) <
        2 ^ k * C * (P + 1) * b ^ P := (Nat.add_le_add_right hT _).trans_lt hG
    have h2 : (∑ l : L, phi b T l) + (P + 1) * b ^ (k - (P + 1)) < (P + 1) * b ^ P := by
      refine lt_of_mul_lt_mul_left (a := 2 ^ k * C) ?_ (Nat.zero_le _)
      calc _ = _ := by ring
        _ < _ := h1
        _ = _ := by ring
    have h3 : ((∑ l : L, phi b T l : ℕ) : ℝ) + (P + 1) * (b : ℝ) ^ (k - (P + 1)) <
        (P + 1) * (b : ℝ) ^ P := by exact_mod_cast h2
    rw [hPhi, Nat.cast_one, one_mul, div_lt_iff₀ hbP]
    have : ((P : ℝ) + 1) * (1 - g (k - (P + 1))) * (b : ℝ) ^ P =
        (P + 1) * (b : ℝ) ^ P - (P + 1) * (b : ℝ) ^ (k - (P + 1)) := by
      simp only [g]; field_simp
    linarith
  exact General.exists_of_light (General.weight_exp hb1) hE hμ T hlight

end Halving.Plane
