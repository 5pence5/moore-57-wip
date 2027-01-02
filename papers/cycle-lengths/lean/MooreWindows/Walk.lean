import MooreWindows.GraphPentagons
import MooreWindows.Mixing
import MooreWindows.Orders

/-! # The branch walk and its endpoint distribution -/
namespace MooreWindows.Laps
open Finset
noncomputable section
open Classical
variable {I : Type} [DecidableEq I] (G : Fibres I)

def move (s : Leaf I) (i : I) : Leaf I :=
  if h : s.1 ≠ i then (G.matching s i h).choose else s

theorem branch (s : Leaf I) (i : I) : (move G s i).1 = i := by
  by_cases h : s.1 ≠ i
  · rw [move,dite_eq_left h]
    exact (G.matching s i h).choose_spec.1.1
  · simp [move,not_ne_iff.mp h]

theorem step {s : Leaf I} {i : I} (h : s.1 ≠ i) : G.adj s (move G s i) := by
  rw [move,dite_eq_left h]
  exact (G.matching s i h).choose_spec.1.2

theorem matchAt {s v : Leaf I} (hv : G.adj s v) : move G s v.1 = v := by
  rw [move,dite_eq_left (G.diff hv)]
  exact ((G.matching s _ (G.diff hv)).choose_spec.2 v ⟨rfl,hv⟩).symm

theorem unique : Unique G.adj := by
  intro u w x y hne hux hwx huy hwy
  by_cases h : u.1 = w.1
  · exfalso
    apply hne
    calc
      u = move G x u.1 := (matchAt G (G.symm hux)).symm
      _ = move G x w.1 := by rw [h]
      _ = w := matchAt G (G.symm hwx)
  · exact (G.close h (G.clean (G.symm hux) (G.symm hwx))).unique ⟨hux,hwx⟩ ⟨huy,hwy⟩

def walk (s : Leaf I) (l : List I) := l.foldl (move G) s

theorem concat (s : Leaf I) (l k : List I) :
    walk G s (l ++ k) = walk G (walk G s l) k := List.foldl_append

theorem last_pos (s : Leaf I) (l : List I) (h : l ≠ []) : (walk G s l).1 = l.getLast h := by
  have aux (k : List I) (b : I) : (walk G s (k ++ [b])).1 = b := by
    rw [concat]; exact branch G (walk G s k) b
  simpa only [List.dropLast_append_getLast] using aux l.dropLast (l.getLast h)

theorem avoids {z : I} {s : Leaf I} {l : List I} (hs : s.1 ≠ z) (hl : z ∉ l) :
    (walk G s l).1 ≠ z := by
  by_cases h : l = []
  · subst l; exact hs
  · rw [last_pos G s l h]
    exact fun he => hl (he ▸ List.getLast_mem h)

theorem backwards (s w : Leaf I) (k : List I) (hk : k.Nodup) (hs : s.1 ∉ k) (hw : w.1 ∉ k) :
    G.adj (walk G s k.reverse) w ↔ G.adj s (walk G w k) := by
  induction k generalizing w with
  | nil => rfl
  | cons i k ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hk
    simp only [List.mem_cons,not_or] at hs hw
    have hx := avoids G hs.1 (show i ∉ k.reverse by simpa using hi)
    have hy : (move G w i).1 ∉ k := by rwa [branch]
    rw [List.reverse_cons, concat]
    change G.adj (move G (walk G s k.reverse) i) w ↔ G.adj s (walk G (move G w i) k)
    rw [← ih (move G w i) ht hs.2 hy]
    constructor
    · intro e
      have h := matchAt G (G.symm e)
      rw [branch] at h
      rw [h]
      exact step G hx
    · intro e
      have h := matchAt G e
      rw [branch] at h
      rw [h]
      exact G.symm (step G hw.1)

/-- A uniform upper bound for all sets of size *at least* n.
The comparison is made after clearing the factorial denominator. -/
def Cap (n : ℕ) (p : ℚ) :=
  ∀ (R : Finset I), n ≤ #R → ∀ s w : Leaf I, s.1 ∉ R → w.1 ∉ R →
    ∑ l ∈ orders R, ind (G.adj (walk G s l) w) ≤ p * (orders R).card

theorem trivialCap (n : ℕ) : Cap G n 1 := by
  intro R _ s w _ _
  simpa only [sum_const, nsmul_eq_mul, mul_one, one_mul] using
    (sum_le_sum (s := orders R) (fun l _ => ind_le (G.adj (walk G s l) w)))

theorem endpoint {j : ℕ} {p : ℚ} (hp : Cap G (j-1) p) (hp0 : 0 ≤ p)
    (hj : 0 < j) {R : Finset I} (hr : j ≤ #R) {s : Leaf I} (hs : s.1 ∉ R) :
    Atoms (orders R) (walk G s) (p / j) := by
  intro z
  let A := (orders R).filter (fun l => walk G s l = z)
  have ends {l : List I} (hl : l ∈ A) : l.dropLast ++ [z.1] = l := by
    obtain ⟨ho,he⟩ := mem_filter.mp hl
    have hn : l ≠ [] := by have := order_length ho; intro h; rw [h] at this; simp at this; omega
    rw [← he, last_pos G s l hn, List.dropLast_append_getLast]
  rw [ind_card]
  by_cases hz : z.1 ∈ R
  · let B := (orders (R.erase z.1)).filter (fun l => G.adj (walk G s l) z)
    have hm : ∀ l ∈ A, l.dropLast ∈ B := by
      intro l hl
      obtain ⟨ho,he⟩ := mem_filter.mp hl
      rw [← ends hl] at ho he
      obtain ⟨hn,ht⟩ := mem_orders.mp ho
      rw [List.nodup_append] at hn
      rw [List.toFinset_append] at ht
      have hnz : z.1 ∉ l.dropLast := fun h => hn.2.2 _ h _ (by simp) rfl
      have hset : l.dropLast.toFinset = R.erase z.1 := by
        rw [← ht]
        ext a
        by_cases h : a = z.1 <;> simp [h,hnz]
      rw [concat] at he
      have hv := avoids G (s := s) (z := z.1) (fun h => hs (h.symm ▸ hz)) hnz
      refine mem_filter.mpr ⟨mem_orders.mpr ⟨hn.1,hset⟩,?_⟩
      exact (show move G (walk G s l.dropLast) z.1 = z from he) ▸ step G hv
    have hc : #A ≤ #B := card_le_card_of_injOn List.dropLast hm (by
      intro l hl k hk he
      exact (ends hl).symm.trans ((congrArg (· ++ [z.1]) he).trans (ends hk)))
    have hh := hp (R.erase z.1) (by rw [card_erase_of_mem hz]; omega)
      s z (fun h => hs (mem_of_mem_erase h)) (notMem_erase _ _)
    rw [ind_card] at hh
    apply le_trans (show (#A:ℚ) ≤ (#B:ℚ) by exact_mod_cast hc)
    apply le_trans hh
    rw [order_size,order_size,card_erase_of_mem hz]
    have hfac : R.card.factorial = R.card * (R.card-1).factorial := by
      have h := Nat.factorial_succ (#R-1)
      rwa [Nat.sub_add_cancel (show 1 ≤ #R by omega)] at h
    rw [hfac, Nat.cast_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℚ) < j)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) hp0
  · have he : A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      apply hz
      apply (order_mem (mem_filter.mp hl).1).mp
      simpa [ends hl] using (show z.1 ∈ l.dropLast ++ [z.1] by simp)
    change (#A:ℚ) ≤ _
    rw [he, card_empty, Nat.cast_zero]
    positivity


theorem recurrence {j k : ℕ} {p q c : ℚ} (hj : 0 < j) (hk : 0 < k)
    (hp : Cap G (j-1) p) (hq : Cap G (k-1) q)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hc : 0 ≤ c)
    (ha : p/j ≤ c) (hc' : (p/j)*c+q/k ≤ c^2) : Cap G (j+k) c := by
  intro R hr s w hs hw
  have hconst : c * (orders R).card = ∑ _l ∈ orders R, c := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  have hjr : j ≤ #R := by omega
  rw [hconst, cutSum R hjr, cutSum R hjr (fun _ => c)]
  apply sum_le_sum
  intro S hS
  obtain ⟨hsr,hjs⟩ := mem_powersetCard.mp hS
  have hkr : k ≤ #(R \ S) := by rw [card_sdiff_of_subset hsr,hjs]; omega
  have hs' : s.1 ∉ S := fun h => hs (hsr h)
  have hw' : w.1 ∉ R \ S := fun h => hw (mem_sdiff.mp h).1
  have mix1 := endpoint G hp hp0 hj hjs.ge hs'
  have mix2 := endpoint G hq hq0 hk hkr hw'
  have h := mix (unique G) mix1 mix2 (by positivity) hc ha hc'
  apply le_trans _ (h.trans_eq (by simp only [sum_const,nsmul_eq_mul]; ring))
  apply sum_le_sum
  intro l hl
  apply sum_le_sum
  intro m hm
  have hsl : (walk G s l).1 ∉ m := by
    intro hv
    have h := mem_sdiff.mp ((order_mem hm).mp hv)
    by_cases he : l = []
    · subst l; exact hs h.1
    · exact h.2 ((order_mem hl).mp (by rw [last_pos G s l he]; exact List.getLast_mem he))
  rw [concat, backwards G _ w m (mem_orders.mp hm).1 hsl
    (fun h => hw' ((order_mem hm).mp h))]

set_option maxHeartbeats 800000 in
/-- Exact rational version of the table, with upward rounding checked
at every step instead of evaluating square roots numerically. -/
theorem cap53 : Cap G 53 (69/1000) := by
  have h5 : Cap G 5 (880/1000) := by
    apply recurrence G (j := 2) (k := 3) (by decide) (by decide) (trivialCap G _) (trivialCap G _) <;> norm_num
  have h6 : Cap G 6 (768/1000) := by
    apply recurrence G (j := 3) (k := 3) (by decide) (by decide) (trivialCap G _) (trivialCap G _) <;> norm_num
  have h7 : Cap G 7 (694/1000) := by
    apply recurrence G (j := 3) (k := 4) (by decide) (by decide) (trivialCap G _) (trivialCap G _) <;> norm_num
  have h8 : Cap G 8 (641/1000) := by
    apply recurrence G (j := 4) (k := 4) (by decide) (by decide) (trivialCap G _) (trivialCap G _) <;> norm_num
  have h11 : Cap G 11 (480/1000) := by
    apply recurrence G (j := 4) (k := 7) (by decide) (by decide) (trivialCap G _) h6 <;> norm_num
  have h14 : Cap G 14 (377/1000) := by
    apply recurrence G (j := 6) (k := 8) (by decide) (by decide) h5 h7 <;> norm_num
  have h15 : Cap G 15 (351/1000) := by
    apply recurrence G (j := 6) (k := 9) (by decide) (by decide) h5 h8 <;> norm_num
  have h24 : Cap G 24 (198/1000) := by
    apply recurrence G (j := 8) (k := 16) (by decide) (by decide) h7 h15 <;> norm_num
  have h37 : Cap G 37 (112/1000) := by
    apply recurrence G (j := 12) (k := 25) (by decide) (by decide) h11 h24 <;> norm_num
  apply recurrence G (j := 15) (k := 38) (by decide) (by decide) h14 h37 <;> norm_num

/-- The number of starting leaves that close in one lap. -/
def singles (i : I) (l : List I) :=
  (univ.filter fun a : Fin 56 => G.adj (walk G (i,a) l) (i,a)).card

theorem expectation {R : Finset I} (hr : 53 ≤ #R) {i : I} (hi : i ∉ R) :
    (∑ l ∈ orders R, (singles G i l : ℚ)) ≤ (56 * (69/1000)) * (orders R).card := by
  have hh := sum_le_sum (s := (univ : Finset (Fin 56)))
    (fun a _ => cap53 G R hr (i,a) (i,a) hi hi)
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  simp only [singles,ind_card] at *
  norm_num at *
  linarith

theorem few {R : Finset I} (hr : 53 ≤ #R) {i : I} (hi : i ∉ R) :
    ∃ l ∈ orders R, singles G i l ≤ 3 := by
  by_contra! hn
  have hh := sum_le_sum (s := orders R) (f := fun _ => (4:ℚ))
    (g := fun l => (singles G i l : ℚ)) (fun l hl => by
      have h : 4 ≤ singles G i l := hn l hl
      exact_mod_cast h)
  rw [sum_const,nsmul_eq_mul] at hh
  have h0 : 0 < ((orders R).card : ℚ) := by
    rw [order_size]; exact_mod_cast Nat.factorial_pos _
  linarith [expectation G hr hi]

end
end MooreWindows.Laps
