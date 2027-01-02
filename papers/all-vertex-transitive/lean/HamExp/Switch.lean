import Mathlib

/-! Merging cycles with switches. -/
open Finset
namespace HamExp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- connected component of `v` as a finset -/
noncomputable def cmp (H : SimpleGraph V) (v : V) : Finset V := by
  classical exact univ.filter fun w => H.Reachable v w

lemma mem_cmp {H : SimpleGraph V} {v w : V} : w ∈ cmp H v ↔ H.Reachable v w := by
  classical simp [cmp]

/-- handshake inside one component -/
lemma even_odd_in_cmp (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    Even ((cmp H v).filter fun w => Odd (H.degree w)).card := by
  classical
  have h1 : ∑ w ∈ cmp H v, H.degree w = ∑ e ∈ H.edgeFinset.filter (fun e => ∃ x ∈ e, x ∈ cmp H v), 2 := by
    have : ∀ w, H.degree w = ∑ e ∈ H.edgeFinset, if w ∈ e then 1 else 0 := by
      intro w
      rw [← card_filter, ← H.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter]
    simp only [this]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun e he => ?_
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e with | _ x y =>
    have hxy : H.Adj x y := he
    have hiff : x ∈ cmp H v ↔ y ∈ cmp H v := by
      rw [mem_cmp, mem_cmp]
      exact ⟨fun h => h.trans hxy.reachable, fun h => h.trans hxy.symm.reachable⟩
    rw [← card_filter]
    by_cases hx : x ∈ cmp H v
    · have hy := hiff.1 hx
      have : (cmp H v).filter (fun w => w ∈ s(x, y)) = {x, y} := by
        ext w; simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl) <;> simp [hx, hy]
      rw [this, card_pair hxy.ne, ite_eq_left ⟨x, by simp, hx⟩]
    · have hy : y ∉ cmp H v := fun h => hx (hiff.2 h)
      rw [ite_eq_right (by rintro ⟨z, hz, hz'⟩; rcases Sym2.mem_iff.1 hz with rfl | rfl <;> contradiction),
        card_eq_zero, filter_eq_empty_iff]
      intro w hw hw'
      rcases Sym2.mem_iff.1 hw' with rfl | rfl <;> contradiction
  have h2 : Even (∑ w ∈ cmp H v, H.degree w) := by
    rw [h1, sum_const, smul_eq_mul]; exact even_two.mul_left _
  rwa [even_sum_iff_even_card_odd] at h2

/-- edges of a matching of the cycle `c 0, …, c (2r-1)` -/
def M0 (c : ℕ → V) (r : ℕ) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => ∃ j < r, x = c (2*j) ∧ y = c (2*j+1)
def M1 (c : ℕ → V) (r : ℕ) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => (∃ j, j + 1 < r ∧ x = c (2*j+1) ∧ y = c (2*j+2)) ∨
    (x = c (2*r-1) ∧ y = c 0)

/-- index of the fourth terminal -/
def d4 (r : ℕ) : ℕ := if r = 2 then 3 else 4

/-- the pairs of a gadget that have to be joined from outside -/
def chord (r : ℕ) (i j : ℕ) : Prop :=
  (∃ k, 1 ≤ k ∧ k + 3 ≤ r ∧ i = 2*k+1 ∧ j = 2*k+4) ∨ (3 ≤ r ∧ i = 2*r-3 ∧ j = 2*r-1)

lemma M0_adj {c : ℕ → V} {r : ℕ} (hc : ∀ i < 2*r, ∀ j < 2*r, c i = c j → i = j) {j : ℕ} (hj : j < r) :
    (M0 c r).Adj (c (2*j)) (c (2*j+1)) := by
  rw [M0, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl ⟨j, hj, rfl, rfl⟩⟩
  have := hc _ (by omega) _ (by omega) h; omega

lemma M1_adj {c : ℕ → V} {r : ℕ} (hc : ∀ i < 2*r, ∀ j < 2*r, c i = c j → i = j) {j : ℕ} (hj : j+1 < r) :
    (M1 c r).Adj (c (2*j+1)) (c (2*j+2)) := by
  rw [M1, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl (Or.inl ⟨j, hj, rfl, rfl⟩)⟩
  have := hc _ (by omega) _ (by omega) h; omega

lemma M1_adj' {c : ℕ → V} {r : ℕ} (hr : 2 ≤ r) (hc : ∀ i < 2*r, ∀ j < 2*r, c i = c j → i = j) :
    (M1 c r).Adj (c (2*r-1)) (c 0) := by
  rw [M1, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have := hc _ (by omega) _ (by omega) h; omega

section gadget
variable {H : SimpleGraph V} {c : ℕ → V} {r : ℕ} (hr : 2 ≤ r)
  (hc : ∀ i < 2*r, ∀ j < 2*r, c i = c j → i = j)
  (hch : ∀ i j, chord r i j → H.Reachable (c i) (c j))
include hr hc hch

/-- with the first matching: `c 0 ~ c 1`, and everything else is joined -/
lemma F0_reach : (H ⊔ M0 c r).Reachable (c 0) (c 1) ∧
    ∀ i, 2 ≤ i → i < 2*r → (H ⊔ M0 c r).Reachable (c 2) (c i) := by
  set F := H ⊔ M0 c r
  have e : ∀ j < r, F.Reachable (c (2*j)) (c (2*j+1)) := fun j hj =>
    ((M0_adj hc hj).reachable).mono le_sup_right
  have ch : ∀ i j, chord r i j → F.Reachable (c i) (c j) := fun i j h => (hch i j h).mono le_sup_left
  refine ⟨e 0 (by omega), ?_⟩
  by_cases h2 : r = 2
  · subst h2
    intro i h1 h2
    obtain rfl | rfl : i = 2 ∨ i = 3 := by omega
    · exact .refl _
    · exact e 1 (by omega)
  have h3 : 3 ≤ r := by omega
  -- every odd vertex reaches `c 3` or `c 5`, by steps of four
  have step : ∀ k, 1 ≤ k → k + 3 ≤ r → F.Reachable (c (2*k+1)) (c (2*k+5)) := fun k h1 h2 =>
    (ch _ _ (Or.inl ⟨k, h1, h2, rfl, rfl⟩)).trans (by have := e (k+2) (by omega); convert this using 2)
  have odd : ∀ k, 1 ≤ k → k < r → F.Reachable (c (if k % 2 = 1 then 3 else 5)) (c (2*k+1)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro h1 hk
      by_cases h : k ≤ 2
      · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
        · simp
        · simp
      · have := ih (k-2) (by omega) (by omega) (by omega)
        have s := step (k-2) (by omega) (by omega)
        rw [show (k-2) % 2 = k % 2 by omega] at this
        rw [show 2*(k-2)+5 = 2*k+1 by omega] at s
        exact this.trans s
  have join : F.Reachable (c 3) (c 5) := by
    have l := ch _ _ (Or.inr ⟨h3, rfl, rfl⟩)
    have o1 := odd (r-1) (by omega) (by omega)
    have o2 := odd (r-2) (by omega) (by omega)
    rw [show 2*(r-1)+1 = 2*r-1 by omega] at o1
    rw [show 2*(r-2)+1 = 2*r-3 by omega] at o2
    have := o2.trans (l.trans o1.symm)
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at this; exact this.symm
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)] at this; exact this
  have odd' : ∀ k, 1 ≤ k → k < r → F.Reachable (c 2) (c (2*k+1)) := by
    intro k h1 hk
    refine (e 1 (by omega)).trans ?_
    have := odd k h1 hk
    split_ifs at this
    · exact this
    · exact join.trans this
  intro i h1 h2
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · exact (odd' k (by omega) (by omega)).trans (e k (by omega)).symm
  · exact odd' k (by omega) (by omega)

/-- with the second matching: `c 1 ~ c 2`, and everything else is joined to `c 0` -/
lemma F1_reach : (H ⊔ M1 c r).Reachable (c 1) (c 2) ∧
    ∀ i, 3 ≤ i → i < 2*r → (H ⊔ M1 c r).Reachable (c 0) (c i) := by
  set F := H ⊔ M1 c r
  have e : ∀ j, j+1 < r → F.Reachable (c (2*j+1)) (c (2*j+2)) := fun j hj =>
    ((M1_adj hc hj).reachable).mono le_sup_right
  have e' : F.Reachable (c (2*r-1)) (c 0) := ((M1_adj' hr hc).reachable).mono le_sup_right
  have ch : ∀ i j, chord r i j → F.Reachable (c i) (c j) := fun i j h => (hch i j h).mono le_sup_left
  refine ⟨e 0 (by omega), ?_⟩
  by_cases h2 : r = 2
  · subst h2
    intro i h1 h2
    obtain rfl : i = 3 := by omega
    exact e'.symm
  have h3 : 3 ≤ r := by omega
  -- descending along odd vertices
  have odd : ∀ m, m + 2 ≤ r → 1 ≤ r - 1 - m → F.Reachable (c 0) (c (2*(r-1-m)+1)) := by
    intro m
    induction m with
    | zero => intro _ _; rw [show 2*(r-1-0)+1 = 2*r-1 by omega]; exact e'.symm
    | succ m ih =>
      intro h1 h2
      have := ih (by omega) (by omega)
      by_cases hm : m = 0
      · subst hm
        have l := ch _ _ (Or.inr ⟨h3, rfl, rfl⟩)
        rw [show 2*(r-1-0)+1 = 2*r-1 by omega] at this
        rw [show 2*(r-1-(0+1))+1 = 2*r-3 by omega]
        exact this.trans l.symm
      · have a := e (r-1-m) (by omega)
        have b := ch _ _ (Or.inl ⟨r-1-(m+1), h2, by omega, rfl, rfl⟩)
        rw [show 2*(r-1-(m+1))+4 = 2*(r-1-m)+2 by omega] at b
        exact this.trans (a.trans b.symm)
  have odd' : ∀ k, 1 ≤ k → k < r → F.Reachable (c 0) (c (2*k+1)) := by
    intro k h1 hk
    have := odd (r-1-k) (by omega) (by omega)
    rwa [show r-1-(r-1-k) = k by omega] at this
  intro i h1 h2
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · have := (odd' (k-1) (by omega) (by omega)).trans (e (k-1) (by omega))
    rwa [show 2*(k-1)+2 = 2*k by omega] at this
  · exact odd' k (by omega) (by omega)

/-- **One switch.** One of the two matchings joins the whole gadget, and keeps all connections
which the other one makes. -/
theorem switch [DecidableRel H.Adj]
    (hodd : ∀ v, Odd (H.degree v) ↔ ∃ i < 2*r, v = c i) :
    ∃ b : Bool, (∀ i < 2*r, ∀ j < 2*r,
        (H ⊔ (if b then M1 c r else M0 c r)).Reachable (c i) (c j)) ∧
      ∀ u v, (H ⊔ (if b then M0 c r else M1 c r)).Reachable u v →
        (H ⊔ (if b then M1 c r else M0 c r)).Reachable u v := by
  classical
  obtain ⟨a0, a1⟩ := F0_reach hr hc hch
  obtain ⟨b0, b1⟩ := F1_reach hr hc hch
  -- keeping connections is automatic once the gadget is joined
  have keep : ∀ A B : SimpleGraph V, (∀ x y, A.Adj x y → (∃ i < 2*r, x = c i) ∧ ∃ j < 2*r, y = c j) →
      (∀ i < 2*r, ∀ j < 2*r, (H ⊔ B).Reachable (c i) (c j)) →
      ∀ u v, (H ⊔ A).Reachable u v → (H ⊔ B).Reachable u v := by
    intro A B hA hB u v ⟨p⟩
    induction p with
    | nil => exact .refl _
    | cons h p ih =>
      refine .trans ?_ ih
      rcases h with h | h
      · exact SimpleGraph.Adj.reachable (Or.inl h)
      · obtain ⟨⟨i, hi, rfl⟩, j, hj, rfl⟩ := hA _ _ h
        exact hB i hi j hj
  have hM0 : ∀ x y, (M0 c r).Adj x y → (∃ i < 2*r, x = c i) ∧ ∃ j < 2*r, y = c j := by
    intro x y h
    rw [M0, SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · exact ⟨⟨_, by omega, rfl⟩, _, by omega, rfl⟩
    · exact ⟨⟨_, by omega, rfl⟩, _, by omega, rfl⟩
  have hM1 : ∀ x y, (M1 c r).Adj x y → (∃ i < 2*r, x = c i) ∧ ∃ j < 2*r, y = c j := by
    intro x y h
    rw [M1, SimpleGraph.fromRel_adj] at h
    rcases h.2 with (⟨j, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨j, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    all_goals exact ⟨⟨_, by omega, rfl⟩, _, by omega, rfl⟩
  by_cases hcase : ∃ i, 2 ≤ i ∧ i < 2*r ∧ H.Reachable (c 0) (c i)
  · obtain ⟨i, h1, h2, h3⟩ := hcase
    have all : ∀ j < 2*r, (H ⊔ M0 c r).Reachable (c 0) (c j) := by
      intro j hj
      have h3' := h3.mono (le_sup_left : H ≤ H ⊔ M0 c r)
      rcases Nat.lt_or_ge j 2 with h | h
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · exact .refl _
        · exact a0
      · exact h3'.trans ((a1 i h1 h2).symm.trans (a1 j h hj))
    have all' : ∀ i < 2*r, ∀ j < 2*r, (H ⊔ M0 c r).Reachable (c i) (c j) :=
      fun i hi j hj => (all i hi).symm.trans (all j hj)
    exact ⟨false, by simpa using all', by simpa using keep _ _ hM1 all'⟩
  · push Not at hcase
    have h01 : H.Reachable (c 0) (c 1) := by
      by_contra h01
      have h := even_odd_in_cmp H (c 0)
      have : (cmp H (c 0)).filter (fun w => Odd (H.degree w)) = {c 0} := by
        ext w; simp only [mem_filter, mem_cmp, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨i, hi, rfl⟩ := (hodd w).1 h2
          rcases Nat.lt_or_ge i 2 with h | h
          · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
            · rfl
            · exact absurd h1 h01
          · exact absurd h1 (hcase i h hi)
        · rintro rfl; exact ⟨.refl _, (hodd _).2 ⟨0, by omega, rfl⟩⟩
      rw [this, card_singleton] at h; exact absurd h (by decide)
    have all : ∀ j < 2*r, (H ⊔ M1 c r).Reachable (c 0) (c j) := by
      intro j hj
      have h3' := h01.mono (le_sup_left : H ≤ H ⊔ M1 c r)
      rcases Nat.lt_or_ge j 3 with h | h
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        · exact .refl _
        · exact h3'
        · exact h3'.trans b0
      · exact b1 j h hj
    have all' : ∀ i < 2*r, ∀ j < 2*r, (H ⊔ M1 c r).Reachable (c i) (c j) :=
      fun i hi j hj => (all i hi).symm.trans (all j hj)
    exact ⟨true, by simpa using all', by simpa using keep _ _ hM0 all'⟩
end gadget

end HamExp
