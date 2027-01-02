import MooreWindows.OrderAvoid

/-!
# How many cyclic orders avoid b given pairs

Among the 57! orders of 57 objects, at least (56-b)(55-b)/(56*55) of them keep
each of b given pairs apart, for b at most 54. This is exact when the b pairs
all contain the same object.

The proof adds one pair (u,v) at a time. If u is followed by v, reverse the segment
from v to a later object. At most b of the 54 possible reversals
bring a pair of the old list together, and the new order determines the old one.
-/
namespace MooreWindows.Short.Ring
open Finset
noncomputable section

open Classical in
/-- Orders in which no pair of B is consecutive, in either direction. -/
@[irreducible] def avoiding (B : Finset (Branch × Branch)) : Finset (Equiv.Perm Branch) :=
  univ.filter fun e => ∀ i, (i,after e i) ∉ B ∧ (after e i,i) ∉ B

theorem mem_avoiding {B : Finset (Branch × Branch)} {e : Equiv.Perm Branch} :
    e ∈ avoiding B ↔ ∀ i, (i,after e i) ∉ B ∧ (after e i,i) ∉ B := by
  unfold avoiding; simp

/-- Reverse the positions 1, ..., k of an order. -/
def rev (d : Equiv.Perm Branch) (k : ℕ) (hk : k < 57) : Equiv.Perm Branch :=
  (flipTo_flipTo k hk).toPerm.trans d

theorem rev_apply (d : Equiv.Perm Branch) (k : ℕ) (hk : k < 57) (p : Fin 57) :
    rev d k hk p = d (flipTo k hk p) := rfl

theorem rev_zero (d : Equiv.Perm Branch) (k : ℕ) (hk : k < 57) : rev d k hk 0 = d 0 := by
  rw [rev_apply,flipTo_out (by simp)]

theorem rev_at (d : Equiv.Perm Branch) (k : ℕ) (hk : k < 57) (h1 : 1 ≤ k) :
    rev d k hk ⟨k,hk⟩ = d 1 := by
  rw [rev_apply]
  congr 1
  apply Fin.ext
  rw [flipTo_in (j := ⟨k,hk⟩) ⟨h1,le_rfl⟩]
  change k + 1 - k = 1
  omega

/-- A symmetric relation between neighbours survives a reversal if it holds for
the two new neighbouring pairs. -/
theorem rev_keeps {P : Branch → Branch → Prop} (sym : ∀ i j, P i j → P j i)
    (d : Equiv.Perm Branch) (h : ∀ p, P (d p) (d (p+1))) {k : ℕ} (h2 : 2 ≤ k) (hk : k < 56)
    (g1 : P (d 0) (d ⟨k,by omega⟩)) (g2 : P (d 1) (d ⟨k+1,by omega⟩)) (p : Fin 57) :
    P (rev d k (by omega) p) (rev d k (by omega) (p+1)) := by
  have s := val_succ p
  have pl := p.isLt
  rw [rev_apply,rev_apply]
  by_cases p0 : p = 0
  · subst p0
    rw [flipTo_out (j := 0) (by simp)]
    have b : flipTo k (by omega) (0+1) = ⟨k,by omega⟩ := by
      apply Fin.ext
      rw [flipTo_in (by rw [s]; simp; omega),s]
      simp
    rwa [b]
  have pv : p.val ≠ 0 := fun h => p0 (Fin.ext h)
  by_cases h1 : p.val < k
  · rw [ite_eq_right (by omega)] at s
    have a : flipTo k (by omega) p = flipTo k (by omega) (p+1) + 1 := by
      apply Fin.ext
      rw [flipTo_in (by omega),val_succ,flipTo_in (by omega),ite_eq_right (by omega)]
      omega
    rw [a]
    exact sym _ _ (h _)
  by_cases pk : p.val = k
  · rw [ite_eq_right (by omega)] at s
    have a : flipTo k (by omega) p = 1 := by
      apply Fin.ext
      rw [flipTo_in (by omega),pk]
      change _ = 1
      omega
    have b : flipTo k (by omega) (p+1) = ⟨k+1,by omega⟩ := by
      rw [flipTo_out (by omega)]
      exact Fin.ext (by rw [s,pk])
    rwa [a,b]
  · rw [flipTo_out (j := p) (by omega),flipTo_out (j := p+1) (by rw [s]; split <;> omega)]
    exact h p

/-- The reversals at u that bring a pair of B together: at most one for each pair. -/
theorem few_bad (B : Finset (Branch × Branch)) (d : Equiv.Perm Branch) :
    ∃ K ⊆ Icc 2 55, 54 - #B ≤ #K ∧ ∀ k ∈ K, ∃ (h2 : 2 ≤ k) (hk : k < 56),
      ((d 0,d ⟨k,by omega⟩) ∉ B ∧ (d ⟨k,by omega⟩,d 0) ∉ B) ∧
      ((d 1,d ⟨k+1,by omega⟩) ∉ B ∧ (d ⟨k+1,by omega⟩,d 1) ∉ B) := by
  classical
  let at' := fun i => (d.symm i).val
  have at_d (p : Fin 57) : at' (d p) = p.val := by simp [at']
  have dne {p q : Fin 57} (h : p.val ≠ q.val) : d p ≠ d q :=
    fun e => h (congrArg Fin.val (d.injective e))
  let g : Branch × Branch → ℕ := fun p =>
    if p.1 = d 0 then at' p.2 else if p.2 = d 0 then at' p.1 else
    if p.1 = d 1 then at' p.2 - 1 else at' p.1 - 1
  refine ⟨Icc 2 55 \ B.image g,sdiff_subset,?_,?_⟩
  · have := le_card_sdiff (B.image g) (Icc 2 55)
    have := card_image_le (s := B) (f := g)
    rw [Nat.card_Icc] at *
    omega
  · intro k hk
    obtain ⟨hk,no⟩ := mem_sdiff.mp hk
    obtain ⟨h2,hk⟩ := mem_Icc.mp hk
    have n1 : d ⟨k,by omega⟩ ≠ d 0 := dne (by change k ≠ 0; omega)
    have n3 : d ⟨k+1,by omega⟩ ≠ d 0 := dne (by change k+1 ≠ 0; omega)
    have n4 : d ⟨k+1,by omega⟩ ≠ d 1 := dne (by change k+1 ≠ 1; omega)
    have n5 : d 1 ≠ d 0 := dne (by decide)
    refine ⟨h2,by omega,⟨fun h => no ?_,fun h => no ?_⟩,fun h => no ?_,fun h => no ?_⟩
    · refine mem_image.mpr ⟨_,h,?_⟩
      simp only [g]; rw [ite_eq_left trivial,at_d]
    · refine mem_image.mpr ⟨_,h,?_⟩
      simp only [g]; rw [ite_eq_right n1,ite_eq_left trivial,at_d]
    · refine mem_image.mpr ⟨_,h,?_⟩
      simp only [g]; rw [ite_eq_right n5,ite_eq_right n3,ite_eq_left trivial,at_d]; simp
    · refine mem_image.mpr ⟨_,h,?_⟩
      simp only [g]; rw [ite_eq_right n3,ite_eq_right n5,ite_eq_right n4,at_d]; simp

private theorem good_iff {B : Finset (Branch × Branch)} {e : Equiv.Perm Branch} :
    e ∈ avoiding B ↔ ∀ p, (e p,e (p+1)) ∉ B ∧ (e (p+1),e p) ∉ B := by
  rw [mem_avoiding]
  constructor
  · intro h p
    have := h (e p)
    rwa [after_e] at this
  · intro h i
    obtain ⟨p,rfl⟩ := e.surjective i
    rw [after_e]
    exact h p

open Classical in
/-- Orders with u followed by v, against orders with u and v apart. -/
theorem switch (B : Finset (Branch × Branch)) (u v : Branch) :
    #((avoiding B).filter fun e => after e u = v) * (54 - #B) ≤ #(avoiding (insert (u,v) B)) := by
  let K := (avoiding B).filter fun e => after e u = v
  let D : Equiv.Perm Branch → Equiv.Perm Branch := fun e => turn e (e.symm u)
  have D0 (e) : D e 0 = u := by
    change e (0 + e.symm u) = u
    rw [zero_add,e.apply_symm_apply]
  have D1 {e} (he : e ∈ K) : D e 1 = v := by
    have h := (mem_filter.mp he).2
    have : after (D e) (D e 0) = D e (0+1) := after_e _ _
    rw [D0,after_turn,h] at this
    rw [this]; rfl
  have DB {e} (he : e ∈ K) : D e ∈ avoiding B := by
    have h := (mem_filter.mp he).1
    rw [mem_avoiding] at h ⊢
    simpa only [D,after_turn] using h
  have ex (e) (he : e ∈ K) := few_bad B (D e)
  choose! S hS big good using ex
  let F : (Σ _ : Equiv.Perm Branch, ℕ) → Equiv.Perm Branch := fun q =>
    if h : q.2 < 57 then turn (rev (D q.1) q.2 h) (-(q.1.symm u)) else q.1
  have Fe {e k} (hk : k < 57) : F ⟨e,k⟩ = turn (rev (D e) k hk) (-(e.symm u)) := dite_eq_left hk
  have lower : #K * (54 - #B) ≤ #(K.sigma S) := by
    rw [card_sigma]
    exact card_nsmul_le_sum _ _ _ big
  refine lower.trans (card_le_card_of_injOn F ?_ ?_)
  · rintro ⟨e,k⟩ hq
    obtain ⟨he,hk⟩ := mem_sigma.mp hq
    obtain ⟨h2,h56,g1,g2⟩ := good e he k hk
    have keep := rev_keeps (P := fun i j => (i,j) ∉ B ∧ (j,i) ∉ B) (fun _ _ h => h.symm)
      (D e) (good_iff.mp (DB he)) h2 h56 g1 g2
    rw [Fe (by omega),mem_coe,mem_avoiding,after_turn]
    have inB := mem_avoiding.mp (good_iff.mpr keep)
    have s0 : after (rev (D e) k (by omega)) u = D e ⟨k,by omega⟩ := by
      have := after_e (rev (D e) k (by omega)) 0
      rw [rev_zero,D0] at this
      rw [this,rev_apply]
      congr 1
      apply Fin.ext
      rw [flipTo_in (by change 1 ≤ 1 ∧ 1 ≤ k; omega)]
      change k + 1 - 1 = k
      omega
    have s1 : after (rev (D e) k (by omega)) v = D e ⟨k+1,by omega⟩ := by
      have := after_e (rev (D e) k (by omega)) ⟨k,by omega⟩
      rw [rev_at _ _ _ (by omega),D1 he] at this
      rw [this,rev_apply]
      have hv := val_succ ⟨k,by omega⟩
      rw [ite_eq_right (by change k ≠ 56; omega)] at hv
      rw [flipTo_out (by rw [hv]; change ¬ (1 ≤ k+1 ∧ k+1 ≤ k); omega)]
      congr 1
      exact Fin.ext hv
    have a0 : D e ⟨k,by omega⟩ ≠ v := by
      rw [← D1 he]
      intro h
      have := congrArg Fin.val ((D e).injective h)
      change k = 1 at this; omega
    have a1 : D e ⟨k+1,by omega⟩ ≠ u := by
      rw [← D0 e]
      intro h
      have := congrArg Fin.val ((D e).injective h)
      change k+1 = 0 at this; omega
    intro i
    constructor <;> intro h <;> rcases mem_insert.mp h with h|h
    · obtain ⟨h',h⟩ := Prod.ext_iff.mp h
      simp only at h h'
      rw [h'] at h
      exact a0 (s0.symm.trans h)
    · exact (inB i).1 h
    · obtain ⟨h,h'⟩ := Prod.ext_iff.mp h
      simp only at h h'
      rw [h'] at h
      exact a1 (s1.symm.trans h)
    · exact (inB i).2 h
  · rintro ⟨e,k⟩ hq ⟨e',k'⟩ hq' h
    obtain ⟨he,hk⟩ := mem_sigma.mp hq
    obtain ⟨he',hk'⟩ := mem_sigma.mp hq'
    obtain ⟨h2,h56,_⟩ := good e he k hk
    obtain ⟨h2',h56',_⟩ := good e' he' k' hk'
    rw [Fe (by omega),Fe (by omega)] at h
    have at_s (e : Equiv.Perm Branch) (k : ℕ) (hk : k < 57) :
        turn (rev (D e) k hk) (-(e.symm u)) (e.symm u) = u := by
      rw [turn_apply,add_neg_cancel,rev_zero,D0]
    have hs : e.symm u = e'.symm u := by
      have a := at_s e k (by omega)
      rw [h] at a
      exact (turn (rev (D e') k' (by omega)) (-(e'.symm u))).injective (a.trans (at_s e' k' (by omega)).symm)
    have hr : rev (D e) k (by omega) = rev (D e') k' (by omega) := by
      apply Equiv.ext
      intro p
      have := congrArg (fun z : Equiv.Perm Branch => z (p + e.symm u)) h
      simp only [turn_apply,← hs,add_neg_cancel_right] at this
      exact this
    have hkk : k = k' := by
      have a := rev_at (D e) k (by omega) (by omega)
      rw [hr,D1 he,← D1 he',← rev_at (D e') k' (by omega) (by omega)] at a
      exact congrArg Fin.val ((rev (D e') k' (by omega)).injective a)
    subst hkk
    have hd : D e = D e' := by
      apply Equiv.ext
      intro p
      have := congrArg (fun z : Equiv.Perm Branch => z (flipTo k (by omega) p)) hr
      simp only [rev_apply,flipTo_flipTo k _ p] at this
      exact this
    have : e = e' := by
      apply Equiv.ext
      intro p
      have := congrArg (fun z : Equiv.Perm Branch => z (p - e.symm u)) hd
      simp only [D,turn_apply,← hs,sub_add_cancel] at this
      exact this
    rw [this]

/-- Adding one pair to a list of b pairs keeps the fraction (54-b)/(56-b). -/
theorem add_pair (B : Finset (Branch × Branch)) (p : Branch × Branch) (hB : #B ≤ 54) :
    #(avoiding B) * (54 - #B) ≤ #(avoiding (insert p B)) * (56 - #B) := by
  classical
  obtain ⟨u,v⟩ := p
  have swap : avoiding (insert (v,u) B) = avoiding (insert (u,v) B) := by
    ext e
    simp only [mem_avoiding,mem_insert,not_or,Prod.mk.injEq]
    constructor <;> intro h i <;> obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h i <;>
      exact ⟨⟨fun h => h3 h.symm,h2⟩,fun h => h1 h.symm,h4⟩
  have a := switch B u v
  have b := switch B v u
  rw [swap] at b
  have cov : avoiding B ⊆ avoiding (insert (u,v) B) ∪
      (((avoiding B).filter fun e => after e u = v) ∪ (avoiding B).filter fun e => after e v = u) := by
    intro e he
    by_cases h1 : after e u = v
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨he,h1⟩))
    by_cases h2 : after e v = u
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨he,h2⟩))
    refine mem_union_left _ (mem_avoiding.mpr fun i => ?_)
    have := mem_avoiding.mp he i
    constructor <;> intro h <;> rcases mem_insert.mp h with h|h
    · obtain ⟨h',h⟩ := Prod.ext_iff.mp h
      simp only at h h'
      rw [h'] at h; exact h1 h
    · exact this.1 h
    · obtain ⟨h,h'⟩ := Prod.ext_iff.mp h
      simp only at h h'
      rw [h'] at h; exact h2 h
    · exact this.2 h
  have c := (card_le_card cov).trans (card_union_le _ _)
  have d := c.trans (Nat.add_le_add_left (card_union_le _ _) _)
  have e : 56 - #B = (54 - #B) + 2 := by omega
  rw [e]
  refine (Nat.mul_le_mul_right _ d).trans ?_
  rw [add_mul,add_mul,mul_add]
  omega

/-- At least (56-b)(55-b)/(56*55) of all orders avoid b given pairs. -/
theorem many_avoid (B : Finset (Branch × Branch)) (hB : #B ≤ 54) :
    Nat.factorial 57 * ((56 - #B) * (55 - #B)) ≤ 3080 * #(avoiding B) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have : avoiding ∅ = univ := by ext e; simp [mem_avoiding]
    rw [this,card_univ,Fintype.card_perm,Fintype.card_fin,card_empty]
    generalize Nat.factorial 57 = N
    omega
  | insert p B hp ih =>
    rw [card_insert_of_notMem hp] at hB ⊢
    have h1 := ih (by omega)
    have h2 := add_pair B p (by omega)
    generalize Nat.factorial 57 = N at *
    obtain ⟨t,ht⟩ : ∃ t, 54 - #B = t := ⟨_,rfl⟩
    rw [show 56 - #B = t+2 by omega,show 55 - #B = t+1 by omega] at h1
    rw [ht,show 56 - #B = t+2 by omega] at h2
    rw [show 56 - (#B+1) = t+1 by omega,show 55 - (#B+1) = t by omega]
    refine Nat.le_of_mul_le_mul_left (c := t+2) ?_ (by omega)
    calc (t+2) * (N * ((t+1)*t)) = N * ((t+2)*(t+1)) * t := by ring
      _ ≤ 3080 * #(avoiding B) * t := Nat.mul_le_mul_right _ h1
      _ = 3080 * (#(avoiding B) * t) := by ring
      _ ≤ 3080 * (#(avoiding (insert p B)) * (t+2)) := Nat.mul_le_mul_left _ h2
      _ = (t+2) * (3080 * #(avoiding (insert p B))) := by ring

end
end MooreWindows.Short.Ring
