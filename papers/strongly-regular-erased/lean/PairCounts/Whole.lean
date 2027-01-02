import PairCounts.Classes
import PairCounts.Few

/-!
# Erased vertices of a strongly regular graph, edges inside the erased set included

`restore_whole`: let `M ≥ max (l, m)` and `D ≤ 2` with `M + D ≥ l + 2`. If
`M (s + 2) + (2 - D) min (l, (s - 2) / 2) + D (s - 1) < 2 k`, where `s = |S|`, the graph is restored in
only one way. Nothing is assumed about the edges inside `S`. In Lean the inequality is doubled.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PairCounts

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {A B : SimpleGraph V} {S : Finset V} {k l m M D : ℕ}

/-- Common neighbours of `a` and `j`, with `M - l` added when they are adjacent. -/
theorem SRG.common_le (hA : SRG A k l m) (hl : l ≤ M) (hm : m ≤ M) {a j : V} (h : j ≠ a) :
    #{p | A.Adj p a ∧ A.Adj j p} + (if A.Adj j a then M - l else 0) ≤ M := by
  have e : univ.filter (fun p => A.Adj p a ∧ A.Adj j p) = univ.filter fun p => A.Adj p j ∧ A.Adj p a := by
    ext p; simp [A.adj_comm j p, and_comm]
  rw [e]
  by_cases h1 : A.Adj j a
  · rw [hA.adj _ _ h1]; simp [h1]; omega
  · rw [hA.non _ _ h h1]; simpa [h1] using hm

/-- Counting all neighbours of `a` with weights on `S`. `F` is a set of exceptions. -/
theorem count (hA : SRG A k l m) (hl : l ≤ M) (hm : m ≤ M) (hD : l + 2 ≤ M + D) {a : V} (w : V → ℕ) (hw : w a = 0)
    (F : Finset V) (hF : ∀ x ∉ S, A.Adj x a → x ∉ F → 2 ≤ ∑ j ∈ S with A.Adj j x, w j) :
    2 * k ≤ M * ∑ j ∈ S, w j + 2 * #F + 2 * #{p ∈ S | A.Adj p a ∧ p ∉ F ∧ w p = 0} +
      D * #{p ∈ S | A.Adj p a ∧ w p ≠ 0} := by
  have h1 : 2 * k = ∑ p with A.Adj p a, 2 := by rw [sum_const, hA.deg, smul_eq_mul, mul_comm]
  have h2 : ∀ p ∈ ({p | A.Adj p a} : Finset V), 2 ≤ (∑ j ∈ S with A.Adj j p, w j) +
      (if p ∈ S then (M - l) * w p else 0) + (if p ∈ F then 2 else 0) +
      (if p ∈ S ∧ p ∉ F ∧ w p = 0 then 2 else 0) + (if p ∈ S ∧ w p ≠ 0 then D else 0) := fun p hp => by
    rw [mem_filter] at hp
    by_cases hf : p ∈ F
    · simp only [hf, ite_true]; omega
    by_cases hs : p ∈ S
    · by_cases h0 : w p = 0
      · simp [hf, hs, h0]
      · have : (M - l) * 1 ≤ (M - l) * w p := Nat.mul_le_mul_left _ (by omega)
        simp only [hs, h0, ite_true, ne_eq, not_false_eq_true, and_self]; omega
    · have := hF p hs hp.2 hf; omega
  have h3 := sum_le_sum h2
  rw [← h1, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib] at h3
  have e1 : ∑ p with A.Adj p a, (if p ∈ F then 2 else 0) ≤ 2 * #F := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (card_le_card fun p hp => (mem_filter.1 hp).2)
  have e2 : ∑ p with A.Adj p a, (if p ∈ S ∧ p ∉ F ∧ w p = 0 then 2 else 0) ≤
      2 * #{p ∈ S | A.Adj p a ∧ p ∉ F ∧ w p = 0} := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_left _ (card_le_card fun p hp => ?_)
    simp only [mem_filter, mem_univ, true_and] at hp ⊢; tauto
  have e4 : ∑ p with A.Adj p a, (if p ∈ S ∧ w p ≠ 0 then D else 0) ≤
      D * #{p ∈ S | A.Adj p a ∧ w p ≠ 0} := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_left _ (card_le_card fun p hp => ?_)
    simp only [mem_filter, mem_univ, true_and] at hp ⊢; tauto
  have e3 : ∑ p with A.Adj p a, (∑ j ∈ S with A.Adj j p, w j) +
      ∑ p with A.Adj p a, (if p ∈ S then (M - l) * w p else 0) ≤ M * ∑ j ∈ S, w j := by
    have f1 : ∑ p with A.Adj p a, (∑ j ∈ S with A.Adj j p, w j) =
        ∑ j ∈ S, #{p | A.Adj p a ∧ A.Adj j p} * w j := by
      simp only [sum_filter]
      rw [← sum_filter, sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, filter_filter]
    have f2 : ∑ p with A.Adj p a, (if p ∈ S then (M - l) * w p else 0) =
        ∑ j ∈ S, (if A.Adj j a then M - l else 0) * w j := by
      rw [← sum_filter, filter_filter]
      simp only [ite_mul, zero_mul]
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext; simp [and_comm]
    rw [f1, f2, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j = a
    · subst hj; simp [hw]
    · rw [← add_mul]; exact Nat.mul_le_mul_right _ (hA.common_le hl hm hj)
  omega

/-- The count for one of two classes `P`, `Q` that change together, when `P` lies in one
neighbourhood. -/
theorem side_count (hA : SRG A k l m) (hl : l ≤ M) (hm : m ≤ M) (hD : l + 2 ≤ M + D) (hD2 : D ≤ 2) {P Q : Finset V} (hP : P ⊆ S)
    (hQ : Q ⊆ S) (hPQ : Disjoint P Q) {a c y : V} (ha : a ∈ P) (hc : c ∈ P) (hca : c ≠ a)
    (hy : ∀ p ∈ P, A.Adj p y)
    (h : ∀ x ∉ S, A.Adj x a → (∀ p ∈ P, A.Adj p x) ∨
      2 ≤ ∑ j ∈ S with A.Adj j x, if j ∈ P then 0 else if j ∈ Q then 2 else 1) :
    2 * k + M * #P ≤ M * (#S + #Q + 2) + (2 - D) * min l (#P - 1) + D * (#S - 1) := by
  let w : V → ℕ := fun j => if j ∈ P then 0 else if j ∈ Q then 2 else 1
  let F : Finset V := {x | A.Adj x a ∧ ∀ p ∈ P, A.Adj p x}
  have h1 := count (S := S) hA hl hm hD (a := a) w (by simp [w, ha]) F fun x hx hxa hxF => by
    rcases h x hx hxa with h2 | h2
    · exact absurd (by simp only [F, mem_filter, mem_univ, true_and]; exact ⟨hxa, h2⟩) hxF
    · exact h2
  have hF : #F ≤ M := by
    refine (card_le_card (t := ({p | A.Adj p a ∧ A.Adj c p} : Finset V)) fun x hx => ?_).trans
      (le_trans (Nat.le_add_right _ _) (hA.common_le hl hm hca))
    simp only [F, mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨hx.1, hx.2 c hc⟩
  have hE : #{p ∈ S | A.Adj p a ∧ p ∉ F ∧ w p = 0} ≤ min l (#P - 1) := by
    have sub : ({p ∈ S | A.Adj p a ∧ p ∉ F ∧ w p = 0} : Finset V) ⊆ {p ∈ P | A.Adj p a} := fun p hp => by
      rw [mem_filter] at hp ⊢
      refine ⟨?_, hp.2.1⟩
      by_contra h3; have := hp.2.2.2; simp only [w, h3, ite_false] at this; split_ifs at this
    refine (card_le_card sub).trans (le_min ?_ ?_)
    · rw [← hA.adj a y (hy a ha)]
      refine card_le_card fun p hp => ?_
      rw [mem_filter] at hp; simp [hp.2, hy p hp.1]
    · rw [← card_erase_of_mem ha]
      refine card_le_card fun p hp => ?_
      rw [mem_filter] at hp
      exact mem_erase.2 ⟨fun e => A.loopless.irrefl a (e ▸ hp.2), hp.1⟩
  have hR : #{p ∈ S | A.Adj p a ∧ p ∉ F ∧ w p = 0} + #{p ∈ S | A.Adj p a ∧ w p ≠ 0} ≤ #S - 1 := by
    rw [← card_erase_of_mem (hP ha), ← card_union_of_disjoint]
    · refine card_le_card fun p hp => ?_
      rcases mem_union.1 hp with hp | hp <;> rw [mem_filter] at hp <;>
        exact mem_erase.2 ⟨fun e => A.loopless.irrefl a (e ▸ hp.2.1), hp.1⟩
    · rw [disjoint_left]; intro p hp hp'
      exact (mem_filter.1 hp').2.2 (mem_filter.1 hp).2.2.2
  have hs : ∑ j ∈ S, w j + #P = #S + #Q := by
    have e1 : #P = ∑ j ∈ S, if j ∈ P then 1 else 0 := by
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 hP]
    have e2 : #Q = ∑ j ∈ S, if j ∈ Q then 1 else 0 := by
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 hQ]
    rw [e1, e2, card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : j ∈ P
    · simp [w, h1, disjoint_left.1 hPQ h1]
    · by_cases h2 : j ∈ Q <;> simp [w, h1, h2]
  have e := congrArg (M * ·) hs
  simp only [mul_add] at e ⊢
  have : M * 2 = 2 * M := mul_comm _ _
  interval_cases D <;> omega

/-- The traces of the vertices of `U`. -/
noncomputable def tr (G : SimpleGraph V) (S U : Finset V) : U → Finset V := fun a => out G S a

theorem T_tr {G : SimpleGraph V} {U : Finset V} {x : V} (hx : x ∉ S) :
    (T (tr G S U) x).map (Function.Embedding.subtype _) = {j ∈ U | G.Adj j x} := by
  ext j; simp [tr, hx]; tauto

/-- If some erased vertices have traces with equal pair counts and no common trace, `S` is large. -/
theorem no_common (hA : SRG A k l m) (hB : SRG B k l m) (hl : l ≤ M) (hm : m ≤ M)
    (hD : l + 2 ≤ M + D) (hD2 : D ≤ 2)
    {U U' : Finset V} (hU : U ⊆ S) (hU' : U' ⊆ S) (hne : U.Nonempty)
    (h : SamePairs (tr A S U) (tr B S U')) (hno : ∀ i j, tr A S U i ≠ tr B S U' j) :
    4 * k ≤ 2 * (M * (#S + 2)) + (2 - D) * min (2 * l) (#S - 2) + 2 * (D * (#S - 1)) := by
  have : Nonempty U := hne.to_subtype
  -- translate the weights
  have conv : ∀ {G : SimpleGraph V} {U : Finset V}, U ⊆ S → ∀ (P Q : Finset U), Disjoint P Q → ∀ x ∉ S,
      2 ≤ #(T (tr G S U) x \ P) + #(T (tr G S U) x ∩ Q) →
      2 ≤ ∑ j ∈ S with G.Adj j x, if j ∈ P.map (Function.Embedding.subtype _) then 0 else
        if j ∈ Q.map (Function.Embedding.subtype _) then 2 else 1 := by
    intro G U hU P Q hPQ x hx h2
    have e : ∑ j ∈ T (tr G S U) x, (if j ∈ P then 0 else if j ∈ Q then 2 else 1) =
        #(T (tr G S U) x \ P) + #(T (tr G S U) x ∩ Q) := by
      rw [← filter_mem_eq_inter, sdiff_eq_filter, card_filter, card_filter, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases h3 : j ∈ P
      · simp [h3, disjoint_left.1 hPQ h3]
      · by_cases h4 : j ∈ Q <;> simp [h3, h4]
    rw [← e] at h2
    refine h2.trans ?_
    have e' : ∑ j ∈ T (tr G S U) x, (if j ∈ P then 0 else if j ∈ Q then 2 else 1) =
        ∑ j ∈ U with G.Adj j x, if j ∈ P.map (Function.Embedding.subtype _) then 0 else
        if j ∈ Q.map (Function.Embedding.subtype _) then 2 else 1 := by
      rw [← T_tr hx, sum_map]
      refine sum_congr rfl fun j _ => ?_
      have m1 : ∀ R : Finset U, ((Function.Embedding.subtype (· ∈ U)) j ∈
        R.map (Function.Embedding.subtype _)) ↔ j ∈ R := fun R => mem_map' _
      simp only [m1]
    rw [e']
    exact sum_le_sum_of_subset (filter_subset_filter _ hU)
  have adj : ∀ {G : SimpleGraph V} {U : Finset V} {P : Finset U} {x : V}, P ⊆ T (tr G S U) x →
      ∀ p ∈ P.map (Function.Embedding.subtype _), G.Adj p x := by
    intro G U P x h1 p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
    have := h1 hq; rw [mem_T] at this; exact (mem_out.1 this).2
  have sub : ∀ {U : Finset V} (P : Finset U), U ⊆ S → P.map (Function.Embedding.subtype _) ⊆ S :=
    fun P hU p hp => by obtain ⟨q, _, rfl⟩ := mem_map.1 hp; exact hU q.2
  rcases dichotomy h hno with ⟨a, Z, haZ, hZ, h1⟩ | ⟨P, Q, P', Q', y, d1, d2, c1, c2, y1, y2,
      ⟨a, ha, c, hc, hca, ha'⟩, b, hb, d, hd, hdb, hb'⟩
  · have h2 := count (S := S) hA hl hm hD (a := a) (fun j => if j ∈ ({a} : Finset U).map (Function.Embedding.subtype _)
        then 0 else if j ∈ Z.map (Function.Embedding.subtype _) then 2 else 1) (by simp) ∅
      fun x hx hxa _ => conv hU {a} Z (by simpa using haZ) x hx (by
        rw [sdiff_singleton_eq_erase]; convert h1 x (mem_out.2 ⟨hx, hxa.symm⟩))
    have e0 : ({p ∈ S | A.Adj p a ∧ p ∉ (∅ : Finset V) ∧ (if p ∈ ({a} : Finset U).map (Function.Embedding.subtype _)
        then 0 else if p ∈ Z.map (Function.Embedding.subtype _) then 2 else 1) = 0} : Finset V) = ∅ := by
      rw [filter_eq_empty_iff]; rintro p _ ⟨h3, -, h4⟩
      have hpa : p ≠ a := fun e => A.loopless.irrefl (a : V) (e ▸ h3)
      have : p ∉ ({a} : Finset U).map (Function.Embedding.subtype _) := by simpa using hpa
      simp only [this, ite_false] at h4; split_ifs at h4
    rw [e0] at h2
    have hs : ∑ j ∈ S, (if j ∈ ({a} : Finset U).map (Function.Embedding.subtype _)
        then 0 else if j ∈ Z.map (Function.Embedding.subtype _) then 2 else 1) ≤ #S + 2 := by
      have haS : (a : V) ∈ S := hU a.2
      rw [← add_sum_erase _ _ haS]
      have e1 : ∀ j ∈ S.erase (a : V), (if j ∈ ({a} : Finset U).map (Function.Embedding.subtype _)
        then 0 else if j ∈ Z.map (Function.Embedding.subtype _) then 2 else 1) ≤
          1 + if j ∈ Z.map (Function.Embedding.subtype _) then 1 else 0 := fun j _ => by split_ifs <;> simp
      have e2 := sum_le_sum e1
      rw [sum_add_distrib, ← card_eq_sum_ones, ← card_filter, card_erase_of_mem haS] at e2
      have e3 : #{j ∈ S.erase (a : V) | j ∈ Z.map (Function.Embedding.subtype _)} ≤ 3 :=
        (card_le_card fun j hj => (mem_filter.1 hj).2).trans (by rw [card_map]; exact hZ)
      have := card_pos.2 ⟨_, haS⟩
      have e4 : (if (a : V) ∈ ({a} : Finset U).map (Function.Embedding.subtype _)
        then 0 else if (a : V) ∈ Z.map (Function.Embedding.subtype _) then 2 else 1) = 0 := by simp
      rw [e4]
      omega
    have := Nat.mul_le_mul_left M hs
    simp only [card_empty] at h2
    have hR : #{p ∈ S | A.Adj p a ∧ (if p ∈ ({a} : Finset U).map (Function.Embedding.subtype _)
        then 0 else if p ∈ Z.map (Function.Embedding.subtype _) then 2 else 1) ≠ 0} ≤ #S - 1 := by
      rw [← card_erase_of_mem (hU a.2)]
      refine card_le_card fun p hp => ?_
      rw [mem_filter] at hp
      exact mem_erase.2 ⟨fun e => A.loopless.irrefl (a : V) (e ▸ hp.2.1), hp.1⟩
    have := Nat.mul_le_mul_left D hR
    omega
  · have key : ∀ {G : SimpleGraph V} {U : Finset V} (hG : SRG G k l m) (hU : U ⊆ S) {P Q : Finset U}
        (hPQ : Disjoint P Q) {a c : U} (ha : a ∈ P) (hc : c ∈ P) (hca : c ≠ a)
        (hy : P ⊆ T (tr G S U) y) (hh : Heavy (tr G S U) a P Q),
        2 * k + M * #P ≤ M * (#S + #Q + 2) + (2 - D) * min l (#P - 1) + D * (#S - 1) := by
      intro G U hG hU P Q hPQ a c ha hc hca hy hh
      have := side_count (S := S) hG hl hm hD hD2 (P := P.map (Function.Embedding.subtype _))
        (Q := Q.map (Function.Embedding.subtype _)) (sub P hU) (sub Q hU)
        (by rw [disjoint_map]; exact hPQ) (a := a) (c := c) (y := y) (mem_map_of_mem _ ha)
        (mem_map_of_mem _ hc) (fun e => hca (Subtype.ext e)) (adj hy) fun x hx hxa => by
          rcases hh x (mem_out.2 ⟨hx, hxa.symm⟩) with h3 | h3
          · exact .inl (adj h3)
          · exact .inr (conv hU P Q hPQ x hx (by convert h3))
      rwa [card_map, card_map] at this
    have h1 := key hA hU d1 ha hc hca y1 ha'
    have h2 := key hB hU' d2.symm hb hd hdb y2 hb'
    rw [c1, c2] at h2
    have h3 : #P + #Q ≤ #S := by
      rw [← card_union_of_disjoint d1, ← card_map (Function.Embedding.subtype _)]
      exact card_le_card (sub _ hU)
    have h4 := card_pos.2 ⟨a, ha⟩
    have h5 : 0 < #Q := by rw [← c2]; exact card_pos.2 ⟨b, hb⟩
    simp only [mul_add] at h1 h2 ⊢
    interval_cases D <;> omega

/-- All traces agree. -/
theorem traces_match (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S) (hl : l ≤ M)
    (hm : m ≤ M) (hD : l + 2 ≤ M + D) (hD2 : D ≤ 2)
    (hS : 2 * (M * (#S + 2)) + (2 - D) * min (2 * l) (#S - 2) + 2 * (D * (#S - 1)) < 4 * k) :
    ∀ (n : ℕ) (U U' : Finset V), U ⊆ S → U' ⊆ S → #U = n → #U' = n →
      (∀ x ∉ S, ∀ y ∉ S, #{u ∈ U | A.Adj u x ∧ A.Adj u y} = #{u ∈ U' | B.Adj u x ∧ B.Adj u y}) →
      U.val.map (out A S) = U'.val.map (out B S) := by
  intro n
  induction n with
  | zero => intro U U' _ _ h1 h2 _; rw [card_eq_zero.1 h1, card_eq_zero.1 h2]; rfl
  | succ n ih =>
    intro U U' hU hU' h1 h2 hp
    have sp : SamePairs (tr A S U) (tr B S U') := fun x y => by
      have e1 := card_T_sub (out A S) U x y
      have e2 := card_T_sub (out B S) U' x y
      suffices hs : #{i ∈ U | x ∈ out A S i ∧ y ∈ out A S i} = #{i ∈ U' | x ∈ out B S i ∧ y ∈ out B S i} by
        have := e1.trans (hs.trans e2.symm)
        convert this <;> rfl
      by_cases hx : x ∈ S
      · simp [hx]
      by_cases hy : y ∈ S
      · simp [hy]
      simpa [hx, hy] using hp x hx y hy
    obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ U, ∃ j ∈ U', out A S i = out B S j := by
      by_contra hc; push Not at hc
      have := no_common hA hB hl hm hD hD2 hU hU' (card_pos.1 (by omega)) sp fun i j => hc i i.2 j j.2
      omega
    have e := ih (U.erase i) (U'.erase j) ((erase_subset _ _).trans hU) ((erase_subset _ _).trans hU')
      (by rw [card_erase_of_mem hi]; omega) (by rw [card_erase_of_mem hj]; omega) fun x hx y hy => by
        have := hp x hx y hy
        have hc : ∀ z ∉ S, (A.Adj i z ↔ B.Adj j z) := fun z hz => by
          have := congrArg (z ∈ ·) hij; simpa [hz] using this
        rw [← insert_erase hi, ← insert_erase hj, filter_insert, filter_insert, hc x hx, hc y hy] at this
        split_ifs at this
        · rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp)] at this; omega
        · exact this
    rw [← insert_erase hi, ← insert_erase hj, insert_val_of_notMem (notMem_erase _ _),
      insert_val_of_notMem (notMem_erase _ _), Multiset.map_cons, Multiset.map_cons, e, hij]

/-- With equal traces, the edges inside `S` are the same too. -/
theorem inside_whole (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S) (hl : l ≤ M)
    (hm : m ≤ M) (hD : l + 2 ≤ M + D) (hD2 : D ≤ 2)
    (hS : 2 * (M * (#S + 2)) + (2 - D) * min (2 * l) (#S - 2) + 2 * (D * (#S - 1)) < 4 * k)
    (ho : ∀ a ∈ S, ∀ x ∉ S, (A.Adj a x ↔ B.Adj a x)) {a s : V} (ha : a ∈ S) (hs : s ∈ S)
    (h1 : A.Adj a s) : B.Adj a s := by
  by_contra h2
  let D' : Finset V := {t ∈ S | A.Adj a t ∧ ¬ B.Adj a t}
  let E : Finset V := {t ∈ S | B.Adj a t ∧ ¬ A.Adj a t}
  have hDE : #D' = #E := by
    have e1 := split S fun u => A.Adj u a
    have e2 := split S fun u => B.Adj u a
    have e3 : ({u ∈ Sᶜ | A.Adj u a} : Finset V) = {u ∈ Sᶜ | B.Adj u a} := filter_congr fun u hu => by
      rw [A.adj_comm, B.adj_comm]; exact ho a ha u (mem_compl.1 hu)
    rw [hA.deg, e3] at e1; rw [hB.deg] at e2
    have e4 : #{u ∈ S | A.Adj u a} = #D' + #{t ∈ S | A.Adj a t ∧ B.Adj a t} := by
      rw [← card_union_of_disjoint]
      · congr 1; ext t; simp only [D', mem_union, mem_filter, A.adj_comm t a]; tauto
      · rw [disjoint_left]; intro t ht ht'; simp only [D', mem_filter] at ht ht'; tauto
    have e5 : #{u ∈ S | B.Adj u a} = #E + #{t ∈ S | A.Adj a t ∧ B.Adj a t} := by
      rw [← card_union_of_disjoint]
      · congr 1; ext t; simp only [E, mem_union, mem_filter, B.adj_comm t a]; tauto
      · rw [disjoint_left]; intro t ht ht'; simp only [E, mem_filter] at ht ht'; tauto
    omega
  have hsD : s ∈ D' := by simp only [D', mem_filter]; exact ⟨hs, h1, h2⟩
  have haD : a ∉ D' := fun h3 => A.loopless.irrefl a (mem_filter.1 h3).2.1
  have haE : a ∉ E := fun h3 => B.loopless.irrefl a (mem_filter.1 h3).2.1
  have dDE : Disjoint D' E := by
    rw [disjoint_left]; intro t ht ht'; exact (mem_filter.1 ht').2.2 (mem_filter.1 ht).2.1
  let O : Finset V := (S.erase a) \ (D' ∪ E)
  have hO : #O + 2 * #D' + 1 = #S := by
    have e1 : D' ∪ E ⊆ S.erase a := union_subset
      (fun t ht => mem_erase.2 ⟨fun e => haD (e ▸ ht), (mem_filter.1 ht).1⟩)
      (fun t ht => mem_erase.2 ⟨fun e => haE (e ▸ ht), (mem_filter.1 ht).1⟩)
    have e2 := card_sdiff_add_card_eq_card e1
    rw [card_union_of_disjoint dDE, card_erase_of_mem ha] at e2
    have := card_pos.2 ⟨a, ha⟩
    simp only [O]; omega
  -- every neighbour of `s` is counted
  have cover : ({z | A.Adj z s} : Finset V) ⊆ (E.biUnion fun t => {z | (A.Adj z s ∧ A.Adj t z) ∨
      (z = t ∧ A.Adj t s)}) ∪ ({z ∈ D' | A.Adj z s} ∪ insert a O) := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    by_cases hzS : z ∈ S
    · by_cases h3 : z = a
      · simp [h3]
      by_cases h4 : z ∈ D'
      · simp [h4, hz]
      by_cases h5 : z ∈ E
      · exact mem_union_left _ (mem_biUnion.2 ⟨z, h5, by simp [hz]⟩)
      · refine mem_union_right _ (mem_union_right _ (mem_insert_of_mem ?_))
        simp only [O, mem_sdiff, mem_erase, mem_union, not_or]; exact ⟨⟨h3, hzS⟩, h4, h5⟩
    · refine mem_union_left _ (mem_biUnion.2 ?_)
      have hne : a ≠ z := fun e => hzS (e ▸ ha)
      have e1 : #{u | A.Adj u a ∧ A.Adj u z} = #{u | B.Adj u a ∧ B.Adj u z} := by
        by_cases h3 : A.Adj a z
        · rw [hA.adj _ _ h3, hB.adj _ _ ((ho a ha z hzS).1 h3)]
        · rw [hA.non _ _ hne h3, hB.non _ _ hne fun h4 => h3 ((ho a ha z hzS).2 h4)]
      have e2 : ({u ∈ Sᶜ | A.Adj u a ∧ A.Adj u z} : Finset V) = {u ∈ Sᶜ | B.Adj u a ∧ B.Adj u z} :=
        filter_congr fun u hu => by
          rw [h u z (mem_compl.1 hu) hzS, A.adj_comm u a, B.adj_comm u a, ho a ha u (mem_compl.1 hu)]
      rw [split S fun u => A.Adj u a ∧ A.Adj u z, split S fun u => B.Adj u a ∧ B.Adj u z, e2] at e1
      have e3 : #{u ∈ S | A.Adj u a ∧ A.Adj u z} = #{u ∈ S | B.Adj u a ∧ B.Adj u z} := by omega
      by_contra hc; push Not at hc
      have sub : ({u ∈ S | B.Adj u a ∧ B.Adj u z} : Finset V) ⊆ {u ∈ S | A.Adj u a ∧ A.Adj u z} := by
        intro u hu; rw [mem_filter] at hu ⊢
        have h6 := (ho u hu.1 z hzS).2 hu.2.2
        refine ⟨hu.1, ?_, h6⟩
        by_contra h7
        exact hc u (mem_filter.2 ⟨hu.1, hu.2.1.symm, fun h8 => h7 h8.symm⟩) (by simp [hz, h6])
      have := eq_of_subset_of_card_le sub e3.le
      have h5 : s ∈ ({u ∈ S | A.Adj u a ∧ A.Adj u z} : Finset V) := by simp [hs, h1.symm, hz.symm]
      rw [← this, mem_filter] at h5
      exact h2 h5.2.1.symm
  have c1 := card_le_card cover
  rw [hA.deg] at c1
  have c2 := card_union_le (E.biUnion fun t => {z | (A.Adj z s ∧ A.Adj t z) ∨ (z = t ∧ A.Adj t s)})
    ({z ∈ D' | A.Adj z s} ∪ insert a O)
  have c3 := card_union_le ({z ∈ D' | A.Adj z s} : Finset V) (insert a O)
  have c4 := card_insert_le a O
  have c5 : #(E.biUnion fun t => {z | (A.Adj z s ∧ A.Adj t z) ∨ (z = t ∧ A.Adj t s)}) ≤ #E * (M + D / 2) := by
    refine card_biUnion_le_card_mul _ _ _ fun t ht => ?_
    have hts : t ≠ s := fun e => disjoint_left.1 dDE hsD (e ▸ ht)
    have hc := hA.common_le hl hm hts
    by_cases h3 : A.Adj t s
    · simp only [h3, and_true]
      have : ({z | (A.Adj z s ∧ A.Adj t z) ∨ z = t} : Finset V) ⊆
          insert t ({z | A.Adj z s ∧ A.Adj t z} : Finset V) := by
        intro z hz; simp only [mem_filter, mem_univ, true_and, mem_insert] at hz ⊢; tauto
      have := (card_le_card this).trans (card_insert_le _ _)
      simp only [h3, ite_true] at hc; omega
    · simp only [h3, ite_false, and_false, or_false] at hc ⊢; omega
  have c6 : #{z ∈ D' | A.Adj z s} ≤ l := by
    rw [← hA.adj a s h1]
    refine card_le_card fun z hz => ?_
    simp only [D', mem_filter, mem_univ, true_and] at hz ⊢; exact ⟨hz.1.2.1.symm, hz.2⟩
  have c7 : #{z ∈ D' | A.Adj z s} ≤ #D' - 1 := by
    rw [← card_erase_of_mem hsD]
    refine card_le_card fun z hz => ?_
    rw [mem_filter] at hz; exact mem_erase.2 ⟨fun e => A.loopless.irrefl s (e ▸ hz.2), hz.1⟩
  have c8 := card_pos.2 ⟨s, hsD⟩
  rw [← hDE] at c5
  have c9 : 2 * (M * (#S + 2)) = 4 * (#D' * M) + 2 * (M * (#O + 3)) := by rw [← hO]; ring
  have c11 : #D' * (M + D / 2) = #D' * M + #D' * (D / 2) := by ring
  interval_cases D
  · have c10 : 2 * (#O + 3) ≤ M * (#O + 3) := Nat.mul_le_mul_right _ (by omega)
    omega
  · have c10 : 1 * (#O + 3) ≤ M * (#O + 3) := Nat.mul_le_mul_right _ (by omega)
    omega
  · omega

/-- **Erased vertices of a strongly regular graph.** Let `M ≥ max (l, m)` and `D ≤ 2` with
`M + D ≥ l + 2`. If `M (s + 2) + (2 - D) min (l, (s - 2) / 2) + D (s - 1) < 2 k`, where `s = |S|`, the
graph is restored in only one way, up to a permutation of `S`. The erased vertices may have any edges
among them. -/
theorem restore_whole (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S) (hl : l ≤ M)
    (hm : m ≤ M) (hD : l + 2 ≤ M + D) (hD2 : D ≤ 2)
    (hS : 2 * (M * (#S + 2)) + (2 - D) * min (2 * l) (#S - 2) + 2 * (D * (#S - 1)) < 4 * k) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj (σ u) (σ v) ↔ B.Adj u v := by
  have e := traces_match hA hB h hl hm hD hD2 hS #S S S Subset.rfl Subset.rfl rfl rfl
    fun x hx y hy => pairs hA hB h hx hy
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm S, ∀ a : S, out A S (τ a) = out B S a :=
    exists_match (fun a : S => out B S a) (fun a : S => out A S a) fun c => by
      have e' := congrArg (Multiset.count c) e
      have tr : ∀ G : SimpleGraph V, Multiset.count c (S.val.map (out G S)) = #{x : S | out G S x = c} := fun G => by
        rw [Multiset.count_map, ← card_map (Function.Embedding.subtype (· ∈ S)), card_def]
        congr 1
        rw [← filter_val]; congr 1
        ext z; simp [eq_comm, and_comm]
      rw [tr, tr] at e'; convert e'.symm
  let σ : Equiv.Perm V := Equiv.Perm.ofSubtype τ
  have fixed : ∀ u ∉ S, σ u = u := fun u hu => Equiv.Perm.ofSubtype_apply_of_not_mem τ hu
  have inS : ∀ u (hu : u ∈ S), σ u = τ ⟨u, hu⟩ := fun u hu => Equiv.Perm.ofSubtype_apply_of_mem τ hu
  refine ⟨σ, fixed, ?_⟩
  have ho : ∀ a ∈ S, ∀ x ∉ S, ((A.comap σ).Adj a x ↔ B.Adj a x) := fun a ha x hx => by
    have := congrArg (x ∈ ·) (hτ ⟨a, ha⟩)
    simp only [mem_out, hx, not_false_eq_true, true_and, eq_iff_iff] at this
    rw [SimpleGraph.comap_adj, fixed x hx, inS a ha]; exact this
  have ag : Agree (A.comap σ) B S := fun u v hu hv => by
    rw [SimpleGraph.comap_adj, fixed u hu, fixed v hv]; exact h u v hu hv
  intro u v
  change (A.comap σ).Adj u v ↔ B.Adj u v
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · exact ⟨inside_whole (hA.comap σ) hB ag hl hm hD hD2 hS ho hu hv,
      inside_whole hB (hA.comap σ) (fun u v hu hv => (ag u v hu hv).symm) hl hm hD hD2 hS
        (fun a ha x hx => (ho a ha x hx).symm) hu hv⟩
  · exact ho u hu v hv
  · rw [(A.comap σ).adj_comm, B.adj_comm]; exact ho v hv u hu
  · exact ag u v hu hv

end PairCounts
