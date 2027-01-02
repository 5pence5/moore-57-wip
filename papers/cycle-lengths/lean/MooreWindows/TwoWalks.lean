import MooreWindows.Walk

/-!
# Two independent walks rarely meet

Two walks from the same leaf go through the same set of branches in independent
random orders. They meet in a new last branch only if they were together before or
if that branch contains their one common neighbour.
-/
namespace MooreWindows.Laps
open Finset
noncomputable section
open Classical
variable {I : Type} [DecidableEq I] (G : Fibres I)

/-- Pairs of orders of S for which the two walks from s end together. -/
def meet (s : Leaf I) (S : Finset I) : ℚ :=
  ∑ l ∈ orders S, ∑ k ∈ orders S, ind (walk G s l = walk G s k)

/-- Group the orders by their last branch. -/
theorem lastSum {S : Finset I} (hS : 0 < #S) (f : List I → ℚ) :
    ∑ l ∈ orders S, f l = ∑ i ∈ S, ∑ l ∈ orders (S.erase i), f (l ++ [i]) := by
  rw [sum_sigma']
  have split {l : List I} (hl : l ∈ orders S) : ∃ k i, l = k ++ [i] := by
    have h : l ≠ [] := by rintro rfl; have := order_length hl; simp at this; omega
    exact ⟨_,_,(List.dropLast_append_getLast h).symm⟩
  have mem (l : List I) (i : I) : l ++ [i] ∈ orders S ↔ i ∈ S ∧ l ∈ orders (S.erase i) := by
    simp only [mem_orders,List.nodup_append,List.toFinset_append]
    constructor
    · rintro ⟨⟨h1,_,h3⟩,h4⟩
      have hi : i ∉ l := fun h => h3 i h i (by simp) rfl
      refine ⟨by rw [← h4]; simp,h1,?_⟩
      rw [← h4]
      ext a
      by_cases e : a = i
      · subst e; simp [hi]
      · simp [e]
    · rintro ⟨h1,h2,h3⟩
      refine ⟨⟨h2,by simp,?_⟩,?_⟩
      · intro a ha b hb e
        have hb : b = i := by simpa using hb
        have : a ∈ S.erase i := by rw [← h3]; simpa using ha
        exact (mem_erase.mp this).1 (e.trans hb)
      · rw [h3]
        ext a
        by_cases e : a = i
        · subst e; simp [h1]
        · simp [e]
  symm
  refine sum_bij (fun p _ => p.2 ++ [p.1]) ?_ ?_ ?_ ?_
  · rintro ⟨i,l⟩ h
    obtain ⟨h1,h2⟩ := mem_sigma.mp h
    exact (mem l i).mpr ⟨h1,h2⟩
  · rintro ⟨i,l⟩ _ ⟨j,k⟩ _ h
    obtain ⟨h1,h2⟩ := List.append_inj' h rfl
    simp only at h1 h2
    simp only [List.cons.injEq,and_true] at h2
    subst h1 h2
    rfl
  · intro l hl
    obtain ⟨k,i,rfl⟩ := split hl
    exact ⟨⟨i,k⟩,mem_sigma.mpr ((mem k i).mp hl),rfl⟩
  · intros; rfl

/-- Two walks that end together have the same last branch. -/
theorem meet_last (s : Leaf I) {S : Finset I} (hS : 0 < #S) :
    meet G s S = ∑ i ∈ S, ∑ l ∈ orders (S.erase i), ∑ k ∈ orders (S.erase i),
      ind (move G (walk G s l) i = move G (walk G s k) i) := by
  unfold meet
  rw [lastSum hS]
  refine sum_congr rfl fun i hi => sum_congr rfl fun l _ => ?_
  rw [lastSum hS,sum_eq_single_of_mem i hi]
  · simp only [concat]; rfl
  · intro j _ hj
    refine sum_eq_zero fun k _ => ?_
    have : walk G s (l ++ [i]) ≠ walk G s (k ++ [j]) := by
      intro h
      have h := congrArg Prod.fst h
      rw [concat,concat] at h
      have e1 : (walk G (walk G s l) [i]).1 = i := branch G _ i
      have e2 : (walk G (walk G s k) [j]).1 = j := branch G _ j
      exact hj (by rw [← e1,h,e2])
    simp [ind,this]

/-- Choose the last branch first, or the earlier branches first. -/
theorem choose_last (R : Finset I) (j : ℕ) (F : Finset I → I → ℚ) :
    ∑ S ∈ R.powersetCard (j+1), ∑ i ∈ S, F (S.erase i) i =
      ∑ T ∈ R.powersetCard j, ∑ i ∈ R \ T, F T i := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2,p.2⟩) (fun p _ => ⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S,i⟩ h
    obtain ⟨h1,h2⟩ := mem_sigma.mp h
    obtain ⟨h1,h3⟩ := mem_powersetCard.mp h1
    simp only at h1 h2 h3
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans h1,?_⟩,
      mem_sdiff.mpr ⟨h1 h2,notMem_erase _ _⟩⟩
    rw [card_erase_of_mem h2,h3]; rfl
  · rintro ⟨T,i⟩ h
    obtain ⟨h1,h2⟩ := mem_sigma.mp h
    obtain ⟨h1,h3⟩ := mem_powersetCard.mp h1
    obtain ⟨h2,h4⟩ := mem_sdiff.mp h2
    simp only at h1 h2 h3 h4
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset h2 h1,?_⟩,mem_insert_self _ _⟩
    rw [card_insert_of_notMem h4,h3]
  · rintro ⟨S,i⟩ h
    have := (mem_sigma.mp h).2
    simp only at this
    simp only [insert_erase this]
  · rintro ⟨T,i⟩ h
    have := (mem_sdiff.mp (mem_sigma.mp h).2).2
    simp only at this
    simp only [erase_insert this]
  · intros; rfl

theorem meet_step {R : Finset I} {s : Leaf I} (hs : s.1 ∉ R) {j : ℕ} (hj : j < #R) :
    ∑ S ∈ R.powersetCard (j+1), meet G s S ≤
      (#R - j : ℚ) * (∑ S ∈ R.powersetCard j, meet G s S) + (#R).choose j * (j.factorial:ℚ)^2 := by
  let F : Finset I → I → ℚ := fun T i => ∑ l ∈ orders T, ∑ k ∈ orders T,
    ind (move G (walk G s l) i = move G (walk G s k) i)
  have e : ∑ S ∈ R.powersetCard (j+1), meet G s S =
      ∑ S ∈ R.powersetCard (j+1), ∑ i ∈ S, F (S.erase i) i :=
    sum_congr rfl fun S hS => meet_last G s (by rw [(mem_powersetCard.mp hS).2]; omega)
  rw [e,choose_last R j F,mul_sum]
  have c : ((#R).choose j * (j.factorial:ℚ)^2) = ∑ T ∈ R.powersetCard j, (j.factorial:ℚ)^2 := by
    rw [sum_const,card_powersetCard,nsmul_eq_mul]
  rw [c,← sum_add_distrib]
  refine sum_le_sum fun T hT => ?_
  obtain ⟨TR,cT⟩ := mem_powersetCard.mp hT
  have fac : (j.factorial:ℚ)^2 = ∑ _l ∈ orders T, ∑ _k ∈ orders T, (1:ℚ) := by
    simp only [sum_const,nsmul_eq_mul,order_size,cT]; ring
  rw [fac]
  unfold meet F
  rw [sum_comm,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun l hl => ?_
  rw [sum_comm,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  by_cases h : walk G s l = walk G s k
  · rw [h]
    have : (#(R \ T) : ℚ) = #R - j := by
      rw [card_sdiff_of_subset TR,cT,Nat.cast_sub hj.le]
    simp only [ind,ite_true,sum_const,nsmul_eq_mul,this]
    linarith
  · have out {i} (hi : i ∈ R \ T) {m} (hm : m ∈ orders T) : (walk G s m).1 ≠ i :=
      avoids G (fun e => hs (e ▸ (mem_sdiff.mp hi).1))
        (fun e => (mem_sdiff.mp hi).2 ((order_mem hm).mp e))
    rw [ind_card]
    have one : #((R \ T).filter fun i => move G (walk G s l) i = move G (walk G s k) i) ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => ?_
      obtain ⟨a1,a2⟩ := mem_filter.mp ha
      obtain ⟨b1,b2⟩ := mem_filter.mp hb
      have := unique G _ _ _ _ h (step G (out a1 hl)) (a2 ▸ step G (out a1 hk))
        (step G (out b1 hl)) (b2 ▸ step G (out b1 hk))
      rw [← branch G (walk G s l) a,this,branch]
    have z : ind (walk G s l = walk G s k) = 0 := by simp [ind,h]
    rw [z,mul_zero,zero_add]
    exact_mod_cast one

/-- The average chance to meet is at most b after j steps. -/
def Rare (s : Leaf I) (R : Finset I) (j : ℕ) (b : ℚ) : Prop :=
  ∑ S ∈ R.powersetCard j, meet G s S ≤ b * ((#R).choose j * (j.factorial:ℚ)^2)

variable {G} {s : Leaf I} {R : Finset I}

theorem Rare.step (hs : s.1 ∉ R) {j : ℕ} {b c : ℚ} (h : Rare G s R j b) (hj : j + 15 ≤ #R)
    (hc : b + 1/15 ≤ c * (j+1)) : Rare G s R (j+1) c := by
  have a := meet_step G hs (show j < #R by omega)
  have n : (15:ℚ) ≤ #R - j := by
    have : ((j + 15 : ℕ) : ℚ) ≤ #R := by exact_mod_cast hj
    push_cast at this; linarith
  have q : ((#R).choose (j+1) : ℚ) * (j+1) = (#R).choose j * (#R - j) := by
    have := Nat.choose_succ_right_eq (#R) j
    have h2 : ((#R - j : ℕ) : ℚ) = #R - j := Nat.cast_sub (by omega)
    rw [← h2]; exact_mod_cast this
  have f : ((j+1).factorial : ℚ) = (j+1) * j.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  unfold Rare at h ⊢
  refine a.trans ?_
  let P := ((#R).choose j : ℚ) * (j.factorial:ℚ)^2
  have hP : 0 ≤ P := by positivity
  have e : c * (((#R).choose (j+1) : ℚ) * ((j+1).factorial:ℚ)^2) = (#R - j) * (c * (j+1)) * P := by
    rw [f]
    calc _ = c * (((#R).choose (j+1) : ℚ) * (j+1)) * (j+1) * (j.factorial:ℚ)^2 := by ring
      _ = _ := by rw [q]; ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ #R - j by linarith)
  have h2 : (#R - j) * (b * P) + P ≤ (#R - j) * (c * (j+1)) * P := by
    have : (#R - j) * b + 1 ≤ (#R - j) * (c * (j+1)) := by nlinarith
    nlinarith
  linarith

theorem rare_zero : Rare G s R 0 1 := by
  simp [Rare,meet,orders,ind,walk]

theorem rare_thirteen (hs : s.1 ∉ R) (hR : 28 ≤ #R) : Rare G s R 13 (57/10000) := by
  have h1 : Rare G s R 1 (107/100) := rare_zero.step hs (by omega) (by norm_num)
  have h2 : Rare G s R 2 (57/100) := h1.step hs (by omega) (by norm_num)
  have h3 : Rare G s R 3 (213/1000) := h2.step hs (by omega) (by norm_num)
  have h4 : Rare G s R 4 (7/100) := h3.step hs (by omega) (by norm_num)
  have h5 : Rare G s R 5 (274/10000) := h4.step hs (by omega) (by norm_num)
  have h6 : Rare G s R 6 (158/10000) := h5.step hs (by omega) (by norm_num)
  have h7 : Rare G s R 7 (118/10000) := h6.step hs (by omega) (by norm_num)
  have h8 : Rare G s R 8 (99/10000) := h7.step hs (by omega) (by norm_num)
  have h9 : Rare G s R 9 (86/10000) := h8.step hs (by omega) (by norm_num)
  have h10 : Rare G s R 10 (76/10000) := h9.step hs (by omega) (by norm_num)
  have h11 : Rare G s R 11 (68/10000) := h10.step hs (by omega) (by norm_num)
  have h12 : Rare G s R 12 (62/10000) := h11.step hs (by omega) (by norm_num)
  exact h12.step hs (by omega) (by norm_num)

theorem rare (hs : s.1 ∉ R) (hR : 28 ≤ #R) {j : ℕ} (h1 : 14 ≤ j) (h2 : j + 14 ≤ #R) :
    Rare G s R j (181/2500/j) := by
  have low : ∀ k, k + 28 ≤ #R → Rare G s R (13+k) (57/10000) := by
    intro k
    induction k with
    | zero => intro _; exact rare_thirteen hs hR
    | succ k ih =>
      intro hk
      refine (ih (by omega)).step hs (by omega) ?_
      push_cast
      have : (0:ℚ) ≤ k := by positivity
      linarith
  obtain ⟨k,rfl⟩ : ∃ k, j = 13 + k + 1 := ⟨j-14,by omega⟩
  refine (low k (by omega)).step hs (by omega) ?_
  push_cast
  have : (0:ℚ) < 13 + k + 1 := by positivity
  rw [div_mul_cancel₀ _ this.ne']
  norm_num

end
end MooreWindows.Laps
