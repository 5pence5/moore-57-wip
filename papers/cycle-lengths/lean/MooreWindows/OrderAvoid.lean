import MooreWindows.Ring
import Mathlib.Order.Interval.Finset.Nat

/-!
# A cyclic order avoiding 54 pairs

Among 57 objects, any 54 unordered pairs can be kept from being neighbours
in some cyclic order. If an order has a bad neighbouring pair, one of
54 segment reversals removes it without creating another one.
-/
namespace MooreWindows.Short.Ring
open Finset
noncomputable section

/-- Reverse the positions 1, ..., k. -/
def flipTo (k : ℕ) (hk : k < 57) (j : Fin 57) : Fin 57 :=
  if h : 1 ≤ j.val ∧ j.val ≤ k then ⟨k+1-j.val,by omega⟩ else j

theorem flipTo_in {k : ℕ} {hk : k < 57} {j : Fin 57} (h : 1 ≤ j.val ∧ j.val ≤ k) :
    (flipTo k hk j).val = k+1-j.val := by rw [flipTo,dite_eq_left h]

theorem flipTo_out {k : ℕ} {hk : k < 57} {j : Fin 57} (h : ¬ (1 ≤ j.val ∧ j.val ≤ k)) :
    flipTo k hk j = j := by rw [flipTo,dite_eq_right h]

theorem flipTo_flipTo (k : ℕ) (hk : k < 57) : Function.Involutive (flipTo k hk) := by
  intro j
  by_cases h : 1 ≤ j.val ∧ j.val ≤ k
  · apply Fin.ext
    have e := flipTo_in (hk := hk) h
    rw [flipTo_in (by omega)]
    omega
  · rw [flipTo_out h,flipTo_out h]

theorem val_succ (p : Fin 57) : (p+1).val = if p.val = 56 then 0 else p.val+1 := by
  have := p.isLt
  rw [Fin.val_add]
  change (p.val + 1) % 57 = _
  split <;> omega

open Classical in
def faults (Bad : Branch → Branch → Prop) (e : Equiv.Perm Branch) : Finset (Fin 57) :=
  univ.filter fun p => Bad (e p) (e (p+1))

theorem mem_faults {Bad : Branch → Branch → Prop} {e : Equiv.Perm Branch} {p : Fin 57} :
    p ∈ faults Bad e ↔ Bad (e p) (e (p+1)) := by simp [faults]

/-- A reversal with two good new pairs removes the fault at position 0. -/
theorem fewer {Bad : Branch → Branch → Prop} (sym : ∀ i j, Bad i j → Bad j i)
    (e : Equiv.Perm Branch) (h0 : Bad (e 0) (e 1)) {k : ℕ} (h2 : 2 ≤ k) (hk : k < 56)
    (g1 : ¬ Bad (e 0) (e ⟨k,by omega⟩)) (g2 : ¬ Bad (e 1) (e ⟨k+1,by omega⟩)) :
    ∃ e' : Equiv.Perm Branch, #(faults Bad e') < #(faults Bad e) := by
  let F := flipTo k (by omega : k < 57)
  refine ⟨(flipTo_flipTo k (by omega)).toPerm.trans e,?_⟩
  have ap (p) : (((flipTo_flipTo k (by omega)).toPerm.trans e : Equiv.Perm Branch)) p = e (F p) := rfl
  let g : Fin 57 → Fin 57 := fun p => if h : 1 ≤ p.val ∧ p.val < k then ⟨k-p.val,by omega⟩ else p
  have gi {p : Fin 57} (h : 1 ≤ p.val ∧ p.val < k) : (g p).val = k-p.val := by
    simp only [g]; rw [dite_eq_left h]
  have go {p : Fin 57} (h : ¬ (1 ≤ p.val ∧ p.val < k)) : g p = p := by
    simp only [g]; rw [dite_eq_right h]
  have z : (0 : Fin 57) ∈ faults Bad e := mem_faults.mpr h0
  refine lt_of_le_of_lt (card_le_card_of_injOn g ?_ ?_) (card_erase_lt_of_mem z)
  · intro p hp
    have hp : Bad (e (F p)) (e (F (p+1))) := mem_faults.mp hp
    have s := val_succ p
    have pl := p.isLt
    apply mem_erase.mpr
    by_cases h : 1 ≤ p.val ∧ p.val < k
    · have ne : p.val ≠ 56 := by omega
      rw [ite_eq_right ne] at s
      have a : F p = g p + 1 := by
        apply Fin.ext
        rw [flipTo_in (by omega),val_succ,gi h,ite_eq_right (by omega)]
        omega
      have b : F (p+1) = g p := by
        apply Fin.ext
        rw [flipTo_in (by omega),gi h]
        omega
      refine ⟨fun h0 => ?_,?_⟩
      · have := gi h
        rw [h0] at this
        change 0 = _ at this
        omega
      · rw [a,b] at hp
        exact mem_faults.mpr (sym _ _ hp)
    · rw [go h]
      by_cases p0 : p = 0
      · subst p0
        rw [show F 0 = 0 from flipTo_out (by simp)] at hp
        have b : F (0+1) = ⟨k,by omega⟩ := by
          apply Fin.ext
          rw [flipTo_in (by rw [s]; simp; omega),s]
          simp
        rw [b] at hp
        exact (g1 hp).elim
      by_cases pk : p.val = k
      · have a : F p = 1 := by
          apply Fin.ext
          rw [flipTo_in (by omega),pk]
          change _ = 1
          omega
        have b : F (p+1) = ⟨k+1,by omega⟩ := by
          rw [ite_eq_right (by omega)] at s
          rw [show F (p+1) = p+1 from flipTo_out (by omega)]
          exact Fin.ext (by rw [s,pk])
        rw [a,b] at hp
        exact (g2 hp).elim
      have pv : p.val ≠ 0 := fun h => p0 (Fin.ext h)
      refine ⟨p0,mem_faults.mpr ?_⟩
      rw [show F p = p from flipTo_out (by omega),
        show F (p+1) = p+1 from flipTo_out (by rw [s]; split <;> omega)] at hp
      exact hp
  · intro p _ q _ h
    by_cases hp : 1 ≤ p.val ∧ p.val < k <;> by_cases hq : 1 ≤ q.val ∧ q.val < k
    · have := congrArg Fin.val h
      rw [gi hp,gi hq] at this
      exact Fin.ext (by omega)
    · have := congrArg Fin.val h
      rw [gi hp,go hq] at this
      omega
    · have := congrArg Fin.val h
      rw [go hp,gi hq] at this
      omega
    · rwa [go hp,go hq] at h

theorem avoid (B : Finset (Branch × Branch)) (hB : #B ≤ 54) :
    ∃ e : Equiv.Perm Branch, ∀ i, (i,after e i) ∉ B ∧ (after e i,i) ∉ B := by
  classical
  let Bad : Branch → Branch → Prop := fun i j => (i,j) ∈ B ∨ (j,i) ∈ B
  have sym : ∀ i j, Bad i j → Bad j i := fun i j h => h.symm
  have ex : ∃ n, ∃ e : Equiv.Perm Branch, #(faults Bad e) = n := ⟨_,1,rfl⟩
  obtain ⟨e,he⟩ := Nat.find_spec ex
  have least (e' : Equiv.Perm Branch) : #(faults Bad e) ≤ #(faults Bad e') := by
    rw [he]; exact Nat.find_min' ex ⟨e',rfl⟩
  by_cases h : ∃ p, Bad (e p) (e (p+1))
  · exfalso
    obtain ⟨s,hs⟩ := h
    let d := turn e s
    have same : #(faults Bad d) ≤ #(faults Bad e) := by
      apply card_le_card_of_injOn (fun p => p+s)
      · intro p hp
        have := mem_faults.mp hp
        apply mem_faults.mpr
        rwa [turn_apply,turn_apply,add_right_comm] at this
      · intro p _ q _ h; exact add_right_cancel h
    have d0 : Bad (d 0) (d 1) := by
      change Bad (e (0+s)) (e (1+s))
      rwa [zero_add,add_comm]
    let B' := B.filter fun p => p ≠ (d 0,d 1) ∧ p ≠ (d 1,d 0)
    have small : #B' ≤ 53 := by
      have : B' ⊂ B := by
        rw [filter_ssubset]
        rcases d0 with h|h
        · exact ⟨_,h,fun h => h.1 rfl⟩
        · exact ⟨_,h,fun h => h.2 rfl⟩
      have := card_lt_card this
      omega
    let at' := fun i => (d.symm i).val
    have at_d (p : Fin 57) : at' (d p) = p.val := by simp [at']
    have dne {p q : Fin 57} (h : p.val ≠ q.val) : d p ≠ d q :=
      fun e => h (congrArg Fin.val (d.injective e))
    let g : Branch × Branch → ℕ := fun p =>
      if p.1 = d 0 then at' p.2 else if p.2 = d 0 then at' p.1 else
      if p.1 = d 1 then at' p.2 - 1 else at' p.1 - 1
    have sur : Set.SurjOn g ↑B' ↑(Icc 2 55) := by
      intro k hk
      obtain ⟨h2,hk⟩ := mem_Icc.mp (mem_coe.mp hk)
      have no : ¬ (¬ Bad (d 0) (d ⟨k,by omega⟩) ∧ ¬ Bad (d 1) (d ⟨k+1,by omega⟩)) := by
        rintro ⟨g1,g2⟩
        obtain ⟨e',he'⟩ := fewer sym d d0 h2 (by omega) g1 g2
        have := least e'
        omega
      have n1 : d ⟨k,by omega⟩ ≠ d 0 := dne (by change k ≠ 0; omega)
      have n2 : d ⟨k,by omega⟩ ≠ d 1 := dne (by change k ≠ 1; omega)
      have n3 : d ⟨k+1,by omega⟩ ≠ d 0 := dne (by change k+1 ≠ 0; omega)
      have n4 : d ⟨k+1,by omega⟩ ≠ d 1 := dne (by change k+1 ≠ 1; omega)
      have n5 : d 1 ≠ d 0 := dne (by decide)
      rw [not_and_or,not_not,not_not] at no
      rcases no with (h|h)|(h|h)
      · refine ⟨_,mem_filter.mpr ⟨h,?_,?_⟩,?_⟩
        · exact fun h => n2 (Prod.ext_iff.mp h).2
        · exact fun h => n5 (Prod.ext_iff.mp h).1.symm
        · simp only [g]; rw [ite_eq_left trivial,at_d]
      · refine ⟨_,mem_filter.mpr ⟨h,?_,?_⟩,?_⟩
        · exact fun h => n1 (Prod.ext_iff.mp h).1
        · exact fun h => n2 (Prod.ext_iff.mp h).1
        · simp only [g]; rw [ite_eq_right n1,ite_eq_left trivial,at_d]
      · refine ⟨_,mem_filter.mpr ⟨h,?_,?_⟩,?_⟩
        · exact fun h => n5 (Prod.ext_iff.mp h).1
        · exact fun h => n3 (Prod.ext_iff.mp h).2
        · simp only [g]; rw [ite_eq_right n5,ite_eq_right n3,ite_eq_left trivial,at_d]; simp
      · refine ⟨_,mem_filter.mpr ⟨h,?_,?_⟩,?_⟩
        · exact fun h => n3 (Prod.ext_iff.mp h).1
        · exact fun h => n4 (Prod.ext_iff.mp h).1
        · simp only [g]; rw [ite_eq_right n3,ite_eq_right n5,ite_eq_right n4,at_d]; simp
    have := card_le_card_of_surjOn g sur
    rw [Nat.card_Icc] at this
    omega
  · refine ⟨e,fun i => ?_⟩
    obtain ⟨p,rfl⟩ := e.surjective i
    rw [after_e]
    exact not_or.mp (fun hb => h ⟨p,hb⟩)

end
end MooreWindows.Short.Ring
