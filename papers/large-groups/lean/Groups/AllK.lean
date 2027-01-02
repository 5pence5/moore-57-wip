import Groups.Rules

/-! # One family for all sizes of the groups

The second coordinate of a leaf lies in a set `Y` of residues. With `d = |Y|` every leaf has `d` ends, there are
`q d²` kernels of `s` vertices and `2 q³ d` leaves, and `m` cops do not win if `6 m < q (d - 1)`. -/

namespace Chase
open Finset
namespace HM
set_option linter.unusedSectionVars false

variable (q s : ℕ) (Y : Finset (ZMod q))
abbrev F : Type := ZMod q
abbrev Lf : Type := F q × Y × F q × F q
abbrev Ke : Type := Y × Y × F q
abbrev Vt : Type := (Ke q Y × Fin s) ⊕ (Bool × Lf q Y)

variable {q s Y}

/-- The kernel as seen from the side `σ`. -/
def fl (σ : Bool) (j : Ke q Y) : Ke q Y := if σ then (j.2.1, j.1, -j.2.2) else j

lemma fl_inj {σ : Bool} {i j : Ke q Y} (h : fl σ i = fl σ j) : i = j := by
  obtain ⟨a, b, c⟩ := i; obtain ⟨a', b', c'⟩ := j
  cases σ <;> simp [fl] at h ⊢ <;> tauto

lemma fl_surj (σ : Bool) (j : Ke q Y) : ∃ i, fl σ i = j := by
  obtain ⟨a, b, c⟩ := j
  cases σ
  · exact ⟨(a, b, c), rfl⟩
  · exact ⟨(b, a, -c), by simp [fl]⟩

/-- The end of the leaf `l` on side `σ` with second coordinate `M`. -/
def en (σ : Bool) (l : Lf q Y) (M : Y) : Ke q Y := fl σ (l.2.1, M, l.2.2.2 - l.1 * M)

/-- The two equations. -/
def Eq2 (θ : F q) (l m : Lf q Y) : Prop :=
  l.2.2.1 + m.2.2.1 = l.1 * m.1 + θ * l.2.1 * m.2.1 ∧ l.2.2.2 + m.2.2.2 = l.1 * m.2.1 + l.2.1 * m.1

lemma Eq2.symm {θ : F q} {l m : Lf q Y} (h : Eq2 θ l m) : Eq2 θ m l :=
  ⟨by linear_combination h.1, by linear_combination h.2⟩

/-- Both leaves of a hyperedge see the same kernel. -/
lemma en_eq {θ : F q} {l m : Lf q Y} (h : Eq2 θ l m) (σ : Bool) : en σ l m.2.1 = en (!σ) m l.2.1 := by
  have := h.2
  cases σ
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    change l.2.2.2 - l.1 * m.2.1 = -(m.2.2.2 - m.1 * l.2.1)
    linear_combination this
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    change -(l.2.2.2 - l.1 * m.2.1) = m.2.2.2 - m.1 * l.2.1
    linear_combination -this

lemma en_not (σ : Bool) (z : Lf q Y) (M : Y) : en (!σ) z M = fl σ (M, z.2.1, z.1 * M - z.2.2.2) := by
  cases σ
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    change -(z.2.2.2 - z.1 * M) = z.1 * M - z.2.2.2
    ring
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    change z.2.2.2 - z.1 * M = -(z.1 * M - z.2.2.2)
    ring

lemma eq_not {σ τ : Bool} (h : ¬ τ = σ) : τ = !σ := by
  revert h; cases τ <;> cases σ <;> decide

variable [hq : Fact q.Prime]

noncomputable instance : DecidableEq (Vt q s Y) := Classical.decEq _

noncomputable def edge (s : ℕ) (j : Ke q Y) (l m : Lf q Y) : Finset (Vt q s Y) :=
  (univ.image fun x : Fin s => (Sum.inl (j, x) : Vt q s Y)) ∪ {Sum.inr (false, l), Sum.inr (true, m)}

variable (s) in
def Hy (θ : F q) : Set (Finset (Vt q s Y)) := {e | ∃ l m, Eq2 θ l m ∧ e = edge s (en false l m.2.1) l m}

@[simp] lemma inl_mem {j w : Ke q Y} {x : Fin s} {l m : Lf q Y} : (Sum.inl (w, x) : Vt q s Y) ∈ edge s j l m ↔ w = j := by
  simp [edge, eq_comm]

@[simp] lemma inr_mem {j : Ke q Y} {z : Bool × Lf q Y} {l m : Lf q Y} :
    (Sum.inr z : Vt q s Y) ∈ edge s j l m ↔ z = (false, l) ∨ z = (true, m) := by simp [edge]

lemma uniform {θ : F q} {e : Finset (Vt q s Y)} (he : e ∈ Hy s θ) : #e = s + 2 := by
  obtain ⟨l, m, -, rfl⟩ := he
  rw [edge, card_union_of_disjoint, card_image_of_injective, card_univ, Fintype.card_fin, card_pair]
  · simp
  · intro a b h; simpa using h
  · rw [disjoint_left]; rintro v hv; obtain ⟨x, -, rfl⟩ := mem_image.1 hv; simp

/-- Two joined leaves and their kernel form a hyperedge, seen from either side. -/
lemma exists_edge {θ : F q} (σ : Bool) {l m : Lf q Y} (h : Eq2 θ l m) : ∃ e ∈ Hy s θ,
    Sum.inr (σ, l) ∈ e ∧ Sum.inr (!σ, m) ∈ e ∧ ∀ x, Sum.inl (en σ l m.2.1, x) ∈ e := by
  cases σ
  · exact ⟨_, ⟨l, m, h, rfl⟩, by simp, by simp, by simp⟩
  · refine ⟨_, ⟨m, l, h.symm, rfl⟩, by simp, by simp, fun x => ?_⟩
    rw [inl_mem, en_eq h true]; rfl

/-- The cop at `v` touches the kernel `j`. -/
def Touch (v : Vt q s Y) (j : Ke q Y) : Prop := match v with
  | Sum.inl w => w.1 = j
  | Sum.inr z => ∃ M, en z.1 z.2 M = j

def In (v : Vt q s Y) (j : Ke q Y) : Prop := match v with
  | Sum.inl w => w.1 = j
  | Sum.inr _ => False

lemma In.touch {v : Vt q s Y} {j : Ke q Y} (h : In v j) : Touch v j := by
  rcases v with w | z
  exacts [h, h.elim]

lemma touch_of_move {θ : F q} {v w : Vt q s Y} {j : Ke q Y} (h : HMove (Hy s θ) v w) (hw : In w j) : Touch v j := by
  rcases w with ⟨i, x⟩ | z
  swap
  · exact hw.elim
  obtain rfl : i = j := hw
  rcases h with rfl | ⟨e, ⟨l, m, h1, rfl⟩, hv, hx⟩
  · rfl
  · obtain rfl := inl_mem.1 hx
    rcases v with ⟨w, x'⟩ | z
    · exact inl_mem.1 hv
    · rcases inr_mem.1 hv with rfl | rfl
      exacts [⟨_, rfl⟩, ⟨_, (en_eq h1 false).symm⟩]

/-- Who is near a leaf. -/
lemma near_leaf {θ : F q} {v : Vt q s Y} {σ : Bool} {m : Lf q Y} (h : HMove (Hy s θ) v (Sum.inr (σ, m))) :
    v = Sum.inr (σ, m) ∨ (∃ M, In v (en σ m M)) ∨ ∃ z, v = Sum.inr (!σ, z) ∧ Eq2 θ z m := by
  rcases h with rfl | ⟨e, ⟨l₁, m₁, h1, rfl⟩, hv, hx⟩
  · exact Or.inl rfl
  · rcases inr_mem.1 hx with hx | hx <;> (rw [Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx) <;> rcases v with ⟨w, x'⟩ | z
    · exact Or.inr (Or.inl ⟨m₁.2.1, inl_mem.1 hv⟩)
    · rcases inr_mem.1 hv with rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inr ⟨_, rfl, h1.symm⟩)]
    · exact Or.inr (Or.inl ⟨l₁.2.1, (inl_mem.1 hv).trans (en_eq h1 false)⟩)
    · rcases inr_mem.1 hv with rfl | rfl
      exacts [Or.inr (Or.inr ⟨_, rfl, h1⟩), Or.inl rfl]

/-- The leaf joined to `l` with first coordinates `m₁, m₂`. -/
def opt (θ : F q) (l : Lf q Y) (m : F q × Y) : Lf q Y :=
  (m.1, m.2, l.1 * m.1 + θ * l.2.1 * m.2 - l.2.2.1, l.1 * m.2 + l.2.1 * m.1 - l.2.2.2)

lemma opt_eq2 (θ : F q) (l : Lf q Y) (m : F q × Y) : Eq2 θ l (opt θ l m) := ⟨by simp [opt], by simp [opt]⟩

/-- Two different leaves of one side have at most one common neighbour on the other. -/
lemma codegree {θ : F q} (hθ : ¬ IsSquare θ) {l z m m' : Lf q Y} (hne : z ≠ l) (h1 : Eq2 θ l m) (h2 : Eq2 θ z m)
    (h3 : Eq2 θ l m') (h4 : Eq2 θ z m') : m.1 = m'.1 ∧ m.2.1 = m'.2.1 := by
  obtain ⟨x, hx⟩ : ∃ x, x = l.1 - z.1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : F q, y = l.2.1 - z.2.1 := ⟨_, rfl⟩
  have e1 : x * (m.1 - m'.1) + θ * y * (m.2.1 - m'.2.1) = 0 := by
    rw [hx, hy]; linear_combination -h1.1 + h2.1 + h3.1 - h4.1
  have e2 : x * (m.2.1 - m'.2.1) + y * (m.1 - m'.1) = 0 := by
    rw [hx, hy]; linear_combination -h1.2 + h2.2 + h3.2 - h4.2
  have hN : x ^ 2 - θ * y ^ 2 ≠ 0 := by
    intro h0
    by_cases hy0 : y = 0
    · have hx0 : x = 0 := by rw [hy0] at h0; simpa using h0
      have a1 : l.1 = z.1 := sub_eq_zero.1 (hx ▸ hx0)
      have a2 : l.2.1 = z.2.1 := Subtype.ext (sub_eq_zero.1 (hy ▸ hy0))
      refine hne (Prod.ext a1.symm (Prod.ext a2.symm (Prod.ext ?_ ?_)))
      · have := h1.1; have h := h2.1; rw [← a1, ← a2] at h; linear_combination h - this
      · have := h1.2; have h := h2.2; rw [← a1, ← a2] at h; linear_combination h - this
    · exact hθ ⟨x / y, by field_simp; linear_combination -h0⟩
  constructor
  · have : (x ^ 2 - θ * y ^ 2) * (m.1 - m'.1) = 0 := by linear_combination x * e1 - θ * y * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hN)
  · have : (x ^ 2 - θ * y ^ 2) * ((m.2.1 : F q) - m'.2.1) = 0 := by linear_combination x * e2 - y * e1
    exact Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hN))

/-- One cop is near at most one of the robber's options, if he is not at the robber's place and not in the kernel used. -/
lemma near_one {θ : F q} (hθ : ¬ IsSquare θ) {σ : Bool} {l : Lf q Y} {v : Vt q s Y} (hv : v ≠ Sum.inr (σ, l)) {m m' : F q × Y}
    (h1 : ¬ In v (en σ l m.2)) (h2 : ¬ In v (en σ l m'.2)) (h3 : HMove (Hy s θ) v (Sum.inr (!σ, opt θ l m)))
    (h4 : HMove (Hy s θ) v (Sum.inr (!σ, opt θ l m'))) : m = m' := by
  have key : ∀ (m : F q × Y) M, en (!σ) (opt θ l m) M = fl σ (M, m.2, m.1 * M - (opt θ l m).2.2.2) := by
    intro m M; rw [en_not]; rfl
  rcases v with ⟨w, x⟩ | ⟨τ, z⟩
  · have a : ∀ m : F q × Y, HMove (Hy s θ) (Sum.inl (w, x)) (Sum.inr (!σ, opt θ l m)) →
        ∃ M, w = fl σ (M, m.2, m.1 * M - (opt θ l m).2.2.2) := by
      intro m h
      rcases near_leaf h with h | ⟨M, h⟩ | ⟨z, h, -⟩
      · simp at h
      · exact ⟨M, (show w = _ from h).trans (key m M)⟩
      · simp at h
    obtain ⟨M, hM⟩ := a m h3
    obtain ⟨M', hM'⟩ := a m' h4
    have e := fl_inj (hM.symm.trans hM')
    simp only [Prod.mk.injEq, opt] at e
    obtain ⟨rfl, e2, e3⟩ := e
    have hMa : M ≠ l.2.1 := by
      rintro rfl
      refine h1 ?_
      change w = _
      rw [hM, en]
      congr 1
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [opt]; ring
    refine Prod.ext ?_ e2
    have : ((M : F q) - l.2.1) * (m.1 - m'.1) = 0 := by rw [e2] at e3; linear_combination e3
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun h => hMa (Subtype.ext h)))
  · have a : ∀ m : F q × Y, HMove (Hy s θ) (Sum.inr (τ, z)) (Sum.inr (!σ, opt θ l m)) →
        (τ = !σ ∧ z = opt θ l m) ∨ (τ = σ ∧ Eq2 θ z (opt θ l m)) := by
      intro m h
      rcases near_leaf h with h | ⟨M, h⟩ | ⟨z', h, h'⟩
      · left; simpa using h
      · exact h.elim
      · right; simp at h; exact ⟨h.1, h.2 ▸ h'⟩
    rcases a m h3 with ⟨t1, r1⟩ | ⟨t1, r1⟩ <;> rcases a m' h4 with ⟨t2, r2⟩ | ⟨t2, r2⟩
    · have := r1.symm.trans r2
      simp only [opt, Prod.mk.injEq] at this
      exact Prod.ext this.1 this.2.1
    · rw [t1] at t2; cases σ <;> simp at t2
    · rw [t1] at t2; cases σ <;> simp at t2
    · have hne : z ≠ l := by rintro rfl; exact hv (by rw [t1])
      have := codegree hθ hne (opt_eq2 θ l m) r1 (opt_eq2 θ l m') r2
      exact Prod.ext this.1 this.2

/-- One cop touches at most `q` further ends of all the options together. -/
lemma touch_few (θ : F q) (σ : Bool) (l : Lf q Y) (v : Vt q s Y) (S : Finset ((F q × Y) × Y))
    (hS : ∀ t ∈ S, t.2 ≠ l.2.1 ∧ Touch v (en (!σ) (opt θ l t.1) t.2)) : #S ≤ #Y := by
  have key : ∀ (m : F q × Y) M, en (!σ) (opt θ l m) M = fl σ (M, m.2, m.1 * (M - l.2.1) - l.1 * m.2 + l.2.2.2) := by
    intro m M; rw [en_not]; congr 1; refine Prod.ext rfl (Prod.ext rfl ?_); simp only [opt]; ring
  have cancel : ∀ {M : Y} {x y : F q}, M ≠ l.2.1 → x * ((M : F q) - l.2.1) = y * ((M : F q) - l.2.1) → x = y := fun h h' =>
    mul_right_cancel₀ (sub_ne_zero.2 fun e => h (Subtype.ext e)) h'
  have hc : Fintype.card Y = #Y := Fintype.card_coe Y
  have viaM : (∀ t ∈ S, ∀ t' ∈ S, t.2 = t'.2 → t = t') → #S ≤ #Y := fun h => by
    exact (card_le_card_of_injOn (fun t => t.2) (fun _ _ => mem_univ _) fun t ht t' ht' e => h t ht t' ht' e).trans_eq (card_univ.trans hc)
  have via2 : (∀ t ∈ S, ∀ t' ∈ S, t.1.2 = t'.1.2 → t = t') → #S ≤ #Y := fun h => by
    exact (card_le_card_of_injOn (fun t => t.1.2) (fun _ _ => mem_univ _) fun t ht t' ht' e => h t ht t' ht' e).trans_eq (card_univ.trans hc)
  rcases v with ⟨w, x⟩ | ⟨τ, z⟩
  · refine viaM fun t ht t' ht' e => ?_
    obtain ⟨h1, h2⟩ := hS t ht
    obtain ⟨h3, h4⟩ := hS t' ht'
    have e' := fl_inj (((key _ _).symm.trans ((show w = _ from h2).symm.trans h4)).trans (key _ _))
    simp only [Prod.mk.injEq] at e'
    obtain ⟨-, e2, e3⟩ := e'
    rw [← e, e2] at e3
    exact Prod.ext (Prod.ext (cancel h1 (by linear_combination e3)) e2) e
  · by_cases hτ : τ = σ
    · subst hτ
      have a : ∀ t ∈ S, t.2 = z.2.1 ∧ t.1.1 * ((t.2 : F q) - l.2.1) = z.2.2.2 - z.1 * t.1.2 + l.1 * t.1.2 - l.2.2.2 := by
        intro t ht
        obtain ⟨M, hM⟩ := (hS t ht).2
        have e' := fl_inj (hM.trans (key _ _))
        simp only [Prod.mk.injEq] at e'
        obtain ⟨e1, rfl, e3⟩ := e'
        exact ⟨e1.symm, by linear_combination -e3⟩
      refine via2 fun t ht t' ht' e => ?_
      have b := a t ht; have b' := a t' ht'
      have e2 : t.2 = t'.2 := b.1.trans b'.1.symm
      refine Prod.ext (Prod.ext (cancel (hS t ht).1 ?_) e) e2
      rw [b.2, e, e2, b'.2]
    · have hτ' : τ = !σ := eq_not hτ
      subst hτ'
      have key' := en_not σ z
      have a : ∀ t ∈ S, t.1.2 = z.2.1 ∧ t.1.1 * ((t.2 : F q) - l.2.1) = z.1 * t.2 - z.2.2.2 + l.1 * t.1.2 - l.2.2.2 := by
        intro t ht
        obtain ⟨M, hM⟩ := (hS t ht).2
        have e' := fl_inj (((key' M).symm.trans hM).trans (key _ _))
        simp only [Prod.mk.injEq] at e'
        obtain ⟨rfl, e2, e3⟩ := e'
        exact ⟨e2.symm, by linear_combination -e3⟩
      refine viaM fun t ht t' ht' e => ?_
      have b := a t ht; have b' := a t' ht'
      have e2 : t.1.2 = t'.1.2 := b.1.trans b'.1.symm
      refine Prod.ext (Prod.ext (cancel (hS t ht).1 ?_) e2) e
      rw [b.2, e, e2, b'.2]

section Game
variable {I : Type} [Fintype I]
open Classical in
/-- The robber is at a leaf, nobody is near, and about half of its ends are untouched. -/
def Good (θ : F q) (c : I → Vt q s Y) (σ : Bool) (l : Lf q Y) : Prop :=
  (∀ k, ¬ HMove (Hy s θ) (c k) (Sum.inr (σ, l))) ∧ 2 * #(univ.filter fun M => ∃ k, Touch (c k) (en σ l M)) ≤ #Y + 1

open Classical in
/-- From a leaf that is not occupied and has enough open ends the robber can go on. -/
lemma step {θ : F q} (hθ : ¬ IsSquare θ) (hI : 6 * Fintype.card I < q * (#Y - 1)) (c : I → Vt q s Y) (σ : Bool) (l : Lf q Y)
    (h1 : ∀ k, c k ≠ Sum.inr (σ, l)) (h2 : 2 * #(univ.filter fun M => ∃ k, In (c k) (en σ l M)) ≤ #Y + 1) :
    ∃ m, Good θ c (!σ) (opt θ l m) := by
  have hc : Fintype.card (F q) = q := ZMod.card q
  have hY : Fintype.card Y = #Y := Fintype.card_coe Y
  have hq0 : 0 < #Y := by
    by_contra h
    rw [show #Y = 0 by omega] at hI; simp at hI
  set U := univ.filter fun M : Y => ¬ ∃ k, In (c k) (en σ l M) with hU
  have hUc : #Y ≤ 2 * #U + 1 := by
    have : #(univ.filter fun M => ∃ k, In (c k) (en σ l M)) + #U = #Y :=
      (card_filter_add_card_filter_not (s := (univ : Finset Y)) _).trans (card_univ.trans hY)
    omega
  set O : Finset (F q × Y) := univ ×ˢ U with hO
  have hOc : #O = q * #U := by rw [hO, card_product, card_univ, hc]
  -- options with a cop near
  set N := O.filter fun m => ∃ k, HMove (Hy s θ) (c k) (Sum.inr (!σ, opt θ l m)) with hN
  have hNc : #N ≤ Fintype.card I := by
    rcases isEmpty_or_nonempty I with hE | hE
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ ⟨k, _⟩ => hE.elim k)]
      exact Nat.zero_le _
    choose! f hf using fun m (hm : m ∈ N) => (mem_filter.1 hm).2
    rw [← card_univ]
    refine card_le_card_of_injOn f (fun _ _ => mem_univ _) fun m hm m' hm' e => ?_
    have a := hf m hm; have a' := hf m' hm'
    have b : ∀ m ∈ N, ∀ k, ¬ In (c k) (en σ l m.2) := fun m hm k hk =>
      (mem_filter.1 (mem_product.1 (mem_filter.1 hm).1).2).2 ⟨k, hk⟩
    exact near_one hθ (h1 (f m)) (b m hm _) (by rw [e]; exact b m' hm' _) a (by rw [e]; exact a')
  -- options with too many touched ends
  let W : F q × Y → Finset Y := fun m => univ.filter fun M => M ≠ l.2.1 ∧ ∃ k, Touch (c k) (en (!σ) (opt θ l m) M)
  set B := O.filter fun m => #Y ≤ 2 * #(W m) with hB
  have hBc : #B ≤ 2 * Fintype.card I := by
    have a1 : #B * #Y ≤ 2 * ∑ m ∈ B, #(W m) := by
      rw [mul_sum, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun m hm => (mem_filter.1 hm).2
    have a2 : ∑ m ∈ B, #(W m) ≤ Fintype.card I * #Y := by
      rw [← card_sigma]
      let S : I → Finset ((F q × Y) × Y) := fun k =>
        univ.filter fun t => t.2 ≠ l.2.1 ∧ Touch (c k) (en (!σ) (opt θ l t.1) t.2)
      have a3 : #(univ.biUnion S) ≤ Fintype.card I * #Y := by
        rw [← card_univ]
        exact card_biUnion_le_card_mul _ _ _ fun k _ => touch_few θ σ l (c k) _ fun t ht => (mem_filter.1 ht).2
      refine le_trans ?_ a3
      refine card_le_card_of_injOn (fun t => (t.1, t.2)) (fun t ht => ?_) fun t _ t' _ e => ?_
      · obtain ⟨-, h⟩ := mem_sigma.1 (mem_coe.1 ht)
        obtain ⟨-, h, k, hk⟩ := mem_filter.1 h
        exact mem_coe.2 (mem_biUnion.2 ⟨k, mem_univ _, mem_filter.2 ⟨mem_univ _, h, hk⟩⟩)
      · obtain ⟨a, b⟩ := t; obtain ⟨a', b'⟩ := t'
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e; rfl
    have a4 : #B * #Y ≤ (2 * Fintype.card I) * #Y := by nlinarith
    exact Nat.le_of_mul_le_mul_right a4 hq0
  have hlt : #(N ∪ B) < #O := by
    have := card_union_le N B
    have h3 : q * (#Y - 1) ≤ 2 * (q * #U) := by
      have : #Y - 1 ≤ 2 * #U := by omega
      calc q * (#Y - 1) ≤ q * (2 * #U) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    rw [hOc]; omega
  obtain ⟨m, hmO, hm⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [mem_union, not_or] at hm
  refine ⟨m, fun k hk => hm.1 (mem_filter.2 ⟨hmO, k, hk⟩), ?_⟩
  have h5 : 2 * #(W m) < #Y := by
    by_contra! h; exact hm.2 (mem_filter.2 ⟨hmO, h⟩)
  have h6 : (univ.filter fun M => ∃ k, Touch (c k) (en (!σ) (opt θ l m) M)) ⊆ insert l.2.1 (W m) := fun M hM => by
    rw [mem_insert]
    by_cases h : M = l.2.1
    · exact Or.inl h
    · exact Or.inr (mem_filter.2 ⟨mem_univ _, h, (mem_filter.1 hM).2⟩)
  have h7 := (card_le_card h6).trans (card_insert_le _ _)
  omega

open Classical in
lemma not_win {θ : F q} (hθ : ¬ IsSquare θ) (hI : 6 * Fintype.card I < q * (#Y - 1)) :
    ∀ (t : ℕ) (c : I → Vt q s Y) (σ : Bool) (l : Lf q Y), Good θ c σ l → ¬ Win (HMove (Hy s θ)) t c (Sum.inr (σ, l))
  | 0, c, σ, l, hg => fun ⟨k, hk⟩ => hg.1 k (Or.inl hk)
  | t + 1, c, σ, l, hg => by
    rintro (⟨k, hk⟩ | ⟨c', hc, ⟨k, hk⟩ | hw⟩)
    · exact hg.1 k (Or.inl hk)
    · exact hg.1 k (hk ▸ hc k)
    · obtain ⟨m, hm⟩ := step hθ hI c' σ l (fun k hk => hg.1 k (hk ▸ hc k)) (le_trans (Nat.mul_le_mul_left 2 (card_le_card
        fun M hM => by
          obtain ⟨-, k, hk⟩ := mem_filter.1 hM
          exact mem_filter.2 ⟨mem_univ _, k, touch_of_move (hc k) hk⟩)) hg.2)
      obtain ⟨e, he, e1, e2, -⟩ := exists_edge (s := s) σ (opt_eq2 θ l m)
      exact not_win hθ hI t c' _ _ hm (hw _ (Or.inr ⟨e, he, e1, e2⟩))

/-- **The robber escapes** from fewer than `q (d - 1) / 6` cops. -/
theorem robber {θ : F q} (hθ : ¬ IsSquare θ) (hI : 6 * Fintype.card I < q * (#Y - 1)) :
    ¬ CopsWin (HMove (Hy (Y := Y) s θ)) I := by
  classical
  rintro ⟨c, hc⟩
  -- an imagined leaf with nobody on it and nobody in its kernels
  let g : I → Y × F q := fun k => match c k with
    | Sum.inl w => (w.1.1, w.1.2.2)
    | Sum.inr z => (z.2.2.1, z.2.2.2.2)
  obtain ⟨p, hp⟩ : ∃ p, ∀ k, g k ≠ p := by
    by_contra! h
    have := Fintype.card_le_of_surjective g h
    rw [Fintype.card_prod, ZMod.card, Fintype.card_coe, mul_comm] at this
    have h2 : q * (#Y - 1) ≤ q * #Y := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  obtain ⟨m, hm⟩ := step hθ hI c false (0, p.1, 0, p.2) (fun k hk => hp k (by simp only [g, hk])) (by
    rw [filter_eq_empty_iff.2]
    · simp
    · rintro M - ⟨k, hk⟩
      refine hp k ?_
      rcases h : c k with ⟨w, x⟩ | z
      · rw [h] at hk
        have hk : w = _ := hk
        simp only [g, h, hk, en, fl]; simp
      · rw [h] at hk; exact hk.elim)
  obtain ⟨t, ht⟩ := hc (Sum.inr (!false, opt θ (0, p.1, 0, p.2) m))
  exact not_win hθ hI t c _ _ hm ht
end Game

/-- The hypergraph is connected. -/
theorem connected (θ : F q) (hs : 0 < s) (hY : 2 ≤ #Y) (a b : Vt q s Y) : Relation.ReflTransGen (HMove (Hy s θ)) a b := by
  let o : Fin s := ⟨0, hs⟩
  have hsym : ∀ u v : Vt q s Y, HMove (Hy s θ) u v → HMove (Hy s θ) v u := by
    rintro u v (rfl | ⟨e, he, h1, h2⟩)
    exacts [Or.inl rfl, Or.inr ⟨e, he, h2, h1⟩]
  have hl : ∀ σ l M x, HMove (Hy s θ) (Sum.inr (σ, l) : Vt q s Y) (Sum.inl (en σ l M, x)) := fun σ l M x => by
    obtain ⟨e, he, h1, -, h3⟩ := exists_edge (s := s) σ (opt_eq2 θ l (0, M))
    exact Or.inr ⟨e, he, h1, h3 x⟩
  have two : ∀ σ l M M' x x', Relation.ReflTransGen (HMove (Hy s θ)) (Sum.inl (en σ l M, x) : Vt q s Y) (Sum.inl (en σ l M', x')) :=
    fun σ l M M' x x' => (Relation.ReflTransGen.single (hsym _ _ (hl σ l M x))).tail (hl σ l M' x')
  have ker : ∀ (A M : Y) (T : F q) (A' M' : Y) (T' : F q) x x', Relation.ReflTransGen (HMove (Hy s θ)) (Sum.inl ((A, M, T), x) : Vt q s Y)
      (Sum.inl ((A', M', T'), x')) := by
    intro A M T A' M' T' x x'
    -- first to `(A, M' + 1, T')`, then to `(A, M', T')`, and the same for the other side
    have one : ∀ (A M : Y) (T : F q) (M' : Y) (T' : F q) x x', M ≠ M' → Relation.ReflTransGen (HMove (Hy s θ)) (Sum.inl ((A, M, T), x) : Vt q s Y)
        (Sum.inl ((A, M', T'), x')) := by
      intro A M T M' T' x x' h
      have h' : (M : F q) - M' ≠ 0 := sub_ne_zero.2 fun e => h (Subtype.ext e)
      have := two false ((T' - T) / ((M : F q) - (M' : F q)), A, 0, T + (T' - T) / ((M : F q) - (M' : F q)) * M) M M' x x'
      have e1 : en false ((T' - T) / ((M : F q) - (M' : F q)), A, 0, T + (T' - T) / ((M : F q) - (M' : F q)) * M) M = (A, M, T) := by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change T + (T' - T) / ((M : F q) - (M' : F q)) * M - (T' - T) / ((M : F q) - (M' : F q)) * M = T
        ring
      have e2 : en false ((T' - T) / ((M : F q) - (M' : F q)), A, 0, T + (T' - T) / ((M : F q) - (M' : F q)) * M) M' = (A, M', T') := by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change T + (T' - T) / ((M : F q) - (M' : F q)) * M - (T' - T) / ((M : F q) - (M' : F q)) * M' = T'
        field_simp; ring
      rwa [e1, e2] at this
    have oth : ∀ (A A' M : Y) (T : F q) x x', Relation.ReflTransGen (HMove (Hy s θ)) (Sum.inl ((A, M, T), x) : Vt q s Y)
        (Sum.inl ((A', M, T), x')) := by
      intro A A' M T x x'
      have := two true (0, M, 0, -T) A A' x x'
      simpa [en, fl] using this
    obtain ⟨M₂, hne⟩ : ∃ M₂ : Y, M₂ ≠ M' := by
      have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.1 (by rw [Fintype.card_coe]; omega)
      exact exists_ne M'
    by_cases h : M = M₂
    · exact (one A M T M' T' x o (h ▸ hne)).trans (oth A A' M' T' o x')
    · exact ((one A M T M₂ T' x o h).trans (one A M₂ T' M' T' o o hne)).trans (oth A A' M' T' o x')
  have toK : ∀ v : Vt q s Y, ∃ j x, HMove (Hy s θ) v (Sum.inl (j, x)) := by
    rintro (⟨j, x⟩ | ⟨σ, l⟩)
    exacts [⟨j, x, Or.inl rfl⟩, ⟨_, o, hl σ l l.2.1 o⟩]
  obtain ⟨⟨A, M, T⟩, x, hx⟩ := toK a
  obtain ⟨⟨A', M', T'⟩, x', hx'⟩ := toK b
  exact ((Relation.ReflTransGen.single hx).trans (ker A M T A' M' T' x x')).tail (hsym _ _ hx')

lemma card_vt : Fintype.card (Vt q s Y) = s * (q * #Y ^ 2) + 2 * (q ^ 3 * #Y) := by
  simp only [Vt, Lf, Ke, F, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_coe, Fintype.card_fin, Fintype.card_bool]
  ring

end HM

/-- **One family.** For every odd prime `q`, every `3 ≤ d ≤ q` and every `s ≥ 1` there is a connected `(s+2)`-uniform hypergraph with
`s q d² + 2 q³ d` vertices on which `m` cops do not win if `6 m < q (d - 1)`. -/
theorem family (q d s : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hd : 3 ≤ d) (hdq : d ≤ q) (hs : 0 < s) :
    ∃ (V : Type) (_ : Fintype V) (H : Set (Finset V)), Fintype.card V = s * (q * d ^ 2) + 2 * (q ^ 3 * d) ∧
      (∀ e ∈ H, #e = s + 2) ∧ (∀ a b, Relation.ReflTransGen (HMove H) a b) ∧
      ∀ (I : Type) (_ : Fintype I), 6 * Fintype.card I < q * (d - 1) → ¬ CopsWin (HMove H) I := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨θ, hθ⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by rw [ZMod.ringChar_zmod_n]; exact h2)
  obtain ⟨Y, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset (ZMod q))) (n := d) (by rw [card_univ, ZMod.card]; exact hdq)
  exact ⟨HM.Vt q s Y, inferInstance, HM.Hy s θ, HM.card_vt, fun e he => HM.uniform he, HM.connected θ hs (by omega),
    fun I _ hI => HM.robber hθ hI⟩

/-- **Large groups do not help.** For every `k ≥ 3` there are connected `k`-uniform hypergraphs with arbitrarily many vertices on
which no team of at most `√n / 20` cops wins, where `n` is the number of vertices. -/
theorem sqrt_needed (k : ℕ) (hk : 3 ≤ k) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (H : Set (Finset V)),
    N ≤ Fintype.card V ∧ (∀ e ∈ H, #e = k) ∧ (∀ a b, Relation.ReflTransGen (HMove H) a b) ∧
    ∀ (I : Type) (_ : Fintype I), (Fintype.card I : ℝ) ≤ √(Fintype.card V) / 20 → ¬ CopsWin (HMove H) I := by
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (N + k + 10)
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 2 := ⟨k - 2, by omega⟩
  obtain ⟨V, iV, H, hcard, h1, h2, h3⟩ := family q q s hprime (by omega) (by omega) le_rfl (by omega)
  replace hcard : Fintype.card V = s * q ^ 3 + 2 * q ^ 4 := by rw [hcard]; ring
  refine ⟨V, iV, H, ?_, h1, h2, fun I iI hI => h3 I iI ?_⟩
  · rw [hcard]
    have : q ≤ q ^ 4 := Nat.le_self_pow (by norm_num) q
    omega
  · have h1 : (Fintype.card (V) : ℝ) ≤ (2 * q ^ 2) ^ 2 := by
      have hsq : s * q ^ 3 ≤ q * q ^ 3 := Nat.mul_le_mul_right _ (by omega)
      have : Fintype.card (V) ≤ (2 * q ^ 2) ^ 2 := by rw [hcard]; nlinarith [Nat.zero_le (q ^ 4)]
      exact_mod_cast this
    have h2 : √(Fintype.card (V) : ℝ) ≤ 2 * q ^ 2 := Real.sqrt_le_iff.2 ⟨by positivity, h1⟩
    have h3 : (Fintype.card I : ℝ) ≤ q ^ 2 / 10 := by linarith
    have h4 : 10 * Fintype.card I ≤ q ^ 2 := by
      have : (10 * Fintype.card I : ℝ) ≤ q ^ 2 := by linarith
      exact_mod_cast this
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith

/-- **The conjecture fails for every large `k`.** For every constant `C` and every `k > 400 C²` with `k ≥ 3` there are
connected `k`-uniform hypergraphs with arbitrarily many vertices on which `C √(n/k)` cops do not win. -/
theorem hypergraph_conjecture_false_all (C : ℝ) (k : ℕ) (hk : 3 ≤ k) (hC : 400 * C ^ 2 ≤ k) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (H : Set (Finset V)), N ≤ Fintype.card V ∧ (∀ e ∈ H, #e = k) ∧
      (∀ a b, Relation.ReflTransGen (HMove H) a b) ∧ ∀ (I : Type) (_ : Fintype I),
        (Fintype.card I : ℝ) ≤ C * √(Fintype.card V / k) → ¬ CopsWin (HMove H) I := by
  obtain ⟨V, i, H, h1, h2, h3, h4⟩ := sqrt_needed k hk N
  refine ⟨V, i, H, h1, h2, h3, fun I _ hI => h4 I _ (hI.trans ?_)⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [Real.sqrt_div (Nat.cast_nonneg _), mul_div_assoc', div_le_div_iff₀ (Real.sqrt_pos.2 hk0) (by norm_num)]
  have h5 : C * 20 ≤ √k := Real.le_sqrt_of_sq_le (by nlinarith)
  nlinarith [Real.sqrt_nonneg (Fintype.card V : ℝ)]

end Chase
