import Few.Count
import Few.Branch

/-!
# 47 kept branches: a second completion changes at least 322 neighbourhoods
-/

namespace Few

open Finset
open scoped Classical

/-- Counting for sets of 47 points with at most ten blocks on a point. -/
theorem arith47 {α : Type*} [DecidableEq α] {D L : Finset α} (hL : L ⊆ D) (h0 : L.Nonempty) (h1 : #L < #D)
    (t : α → ℕ) (hD : #D = 47) (ht : ∀ z ∈ D, t z ≤ 10)
    (ha : ∀ z ∈ D, #D - 1 ≤ t z * (#L - 1)) (ho : ∀ z ∈ D \ L, #L ≤ t z) :
    368 ≤ ∑ z ∈ D, t z := by
  obtain ⟨z0, hz0⟩ : (D \ L).Nonempty := card_pos.1 (by rw [card_sdiff_of_subset hL]; omega)
  have h2 := (ho z0 hz0).trans (ht z0 (mem_sdiff.1 hz0).1)
  have h3 := ha z0 (mem_sdiff.1 hz0).1
  have h4 := ht z0 (mem_sdiff.1 hz0).1
  have h6 : 6 ≤ #L := by
    by_contra h
    have : t z0 * (#L - 1) ≤ 10 * 4 := Nat.mul_le_mul h4 (by omega)
    omega
  have key : ∀ u v, (∀ z ∈ L, u ≤ t z) → (∀ z ∈ D \ L, v ≤ t z) → #L * u + (47 - #L) * v ≤ ∑ z ∈ D, t z :=
    fun u v hu hv => hD ▸ sum_low hL t u v hu hv
  have low : ∀ c u, #L = c → (u - 1) * (c - 1) < 46 → ∀ z ∈ D, u ≤ t z := fun c u hc hu z hz => by
    by_contra h
    have h7 := ha z hz
    rw [hD, hc] at h7
    have : t z * (c - 1) ≤ (u - 1) * (c - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hc : #L = 6 ∨ #L = 7 ∨ #L = 8 ∨ #L = 9 ∨ #L = 10 := by omega
  rcases hc with h | h | h | h | h
  · have := key 10 10 (fun z hz => low 6 10 h (by norm_num) z (hL hz)) fun z hz => low 6 10 h (by norm_num) z (mem_sdiff.1 hz).1
    rw [h] at this; omega
  · have := key 8 8 (fun z hz => low 7 8 h (by norm_num) z (hL hz)) fun z hz => low 7 8 h (by norm_num) z (mem_sdiff.1 hz).1
    rw [h] at this; omega
  · have := key 7 8 (fun z hz => low 8 7 h (by norm_num) z (hL hz)) fun z hz => h ▸ ho z hz
    rw [h] at this; omega
  · have := key 6 9 (fun z hz => low 9 6 h (by norm_num) z (hL hz)) fun z hz => h ▸ ho z hz
    rw [h] at this; omega
  · have := key 6 10 (fun z hz => low 10 6 h (by norm_num) z (hL hz)) fun z hz => h ▸ ho z hz
    rw [h] at this; omega

end Few

namespace Kept.Sys

open Finset
open scoped Classical

variable {L X E X' E' : Type*} [Fintype L] [Fintype X] [Fintype E] [Fintype X'] [Fintype E']
  {J N : L → L → Prop}

theorem pair_count (S : Sys L X E J N 47) (p q : L) :
    #{x | p ∈ S.tr x ∧ q ∈ S.tr x} = if p = q then Fintype.card E else if J p q then 1 else 0 := by
  split_ifs with h h1
  · subst h; simpa using S.through p
  · obtain ⟨_, x, hx, hy⟩ := (S.joined p q).1 h1
    refine card_eq_one.2 ⟨x, ?_⟩
    ext y; simp only [mem_filter, mem_univ, true_and, mem_tr, mem_singleton]
    exact ⟨fun h2 => S.lin y x p q h h2.1 h2.2 hx hy, fun h2 => h2 ▸ ⟨hx, hy⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨h2, h3⟩
    exact h1 ((S.joined p q).2 ⟨h, x, by simpa using h2, by simpa using h3⟩)

/-- **A second completion changes at least 322 traces.** -/
theorem changed322 (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (hE : Fintype.card E = 10)
    (hE' : Fintype.card E' = 10) (hL : Fintype.card L = 2632) :
    (∀ x, ∃ y, S'.tr y = S.tr x) ∨ 322 ≤ #{x | S'.New S x} := by
  have lin : ∀ x ∈ (univ : Finset X), ∀ y ∈ (univ : Finset X), x ≠ y → #(S.tr x ∩ S.tr y) ≤ 1 :=
    fun x _ y _ h => S.meet_one h.symm
  have lin' : ∀ x ∈ (univ : Finset X'), ∀ y ∈ (univ : Finset X'), x ≠ y → #(S'.tr x ∩ S'.tr y) ≤ 1 :=
    fun x _ y _ h => S'.meet_one h.symm
  have hc : ∀ p q, #{x ∈ (univ : Finset X) | p ∈ S.tr x ∧ q ∈ S.tr x} =
      #{x ∈ (univ : Finset X') | p ∈ S'.tr x ∧ q ∈ S'.tr x} := fun p q => by
    rw [S.pair_count, S'.pair_count, hE, hE']
  have e1 : Few.new S.tr S'.tr univ univ = ({x | S'.New S x} : Finset X) := by
    ext x; rw [Few.mem_new, mem_filter]; exact ⟨fun h => ⟨mem_univ _, fun y => h.2 y (mem_univ _)⟩, fun h => ⟨mem_univ _, fun y _ => h.2 y⟩⟩
  have e2 : Few.new S'.tr S.tr univ univ = ({x | S.New S' x} : Finset X') := by
    ext x; rw [Few.mem_new, mem_filter]; exact ⟨fun h => ⟨mem_univ _, fun y => h.2 y (mem_univ _)⟩, fun h => ⟨mem_univ _, fun y _ => h.2 y⟩⟩
  have i1 : ∀ i ∈ (univ : Finset X), ∀ j ∈ (univ : Finset X), S.tr i = S.tr j → i = j :=
    fun i _ j _ h => S.tr_inj (by norm_num) h
  have i2 : ∀ i ∈ (univ : Finset X'), ∀ j ∈ (univ : Finset X'), (∃ k ∈ (univ : Finset X), S.tr k = S'.tr i) →
      S'.tr i = S'.tr j → i = j := fun i _ j _ _ h => S'.tr_inj (by norm_num) h
  have same : #{x | S'.New S x} = #{x | S.New S' x} := by
    have := Few.count_new S.tr S'.tr univ univ i1 i2 (fun _ => True) (by
      simpa using (S.card_erased hE hL).trans (S'.card_erased hE' hL).symm)
    simpa [e1, e2] using this
  have g := Few.general S.tr S'.tr univ univ (n := 47) (m := 10) (M := 1) (f := 321) (by norm_num)
    (fun i _ => (S.card_tr i).ge) lin lin' hc (fun p => by
      refine (card_le_card (filter_subset_filter _ (subset_univ _))).trans ?_
      have := S.through p; rw [hE] at this; simpa using this.le)
    (fun D Z t h0 h1 h2 h3 h4 h5 h6 h7 => by
      have hD : #D = 47 := by
        rcases h0 with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
        · exact S.card_tr i
        · exact S'.card_tr i
      have := Few.arith47 h1 h2 h3 t hD h5 h6 (by simpa using h7)
      omega) le_rfl
  rcases g with h | h | h
  · left; intro x
    by_contra hno
    have : x ∈ Few.new S.tr S'.tr univ univ := Few.mem_new.2 ⟨mem_univ _, fun j _ e => hno ⟨j, e⟩⟩
    rw [h] at this; exact absurd this (notMem_empty x)
  · right; rw [e1] at h; omega
  · right; rw [e2] at h; omega

/-- 239 common traces, on whatever branches, are enough. -/
theorem all239 (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (hE : Fintype.card E = 10)
    (hE' : Fintype.card E' = 10) (hL : Fintype.card L = 2632) (C : Finset X) (hC : 239 ≤ #C)
    (h : ∀ x ∈ C, ∃ y, S'.tr y = S.tr x) : (∀ x, ∃ y, S'.tr y = S.tr x) ∧ ∀ y, ∃ x, S.tr x = S'.tr y := by
  have hX := S.card_erased hE hL
  have h1 : #{x | S'.New S x} + #C ≤ Fintype.card X := by
    rw [← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy⟩ := h x hx'
      exact (mem_filter.1 hx).2 y hy
  have h4 := (S.changed322 S' hE hE' hL).resolve_right (by omega)
  refine ⟨h4, ?_⟩
  choose f hf using h4
  have hfi : Function.Injective f := fun x y e => S.tr_inj (by norm_num) (by rw [← hf, ← hf, e])
  have hfs := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfi, hX.trans (S'.card_erased hE' hL).symm⟩).2
  intro y
  obtain ⟨x, rfl⟩ := hfs y
  exact ⟨x, (hf x).symm⟩

end Kept.Sys

namespace Kept

open Finset
open scoped Classical

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
  {r : V} {r' : V'} {E : Finset V} {E' : Finset V'} {k : ℕ}

/-- **239 neighbourhoods anywhere.** Erase ten branches. If 239 of the 560 erased leaves keep their
neighbourhood, on whatever branches, the isomorphism of the kept parts extends. -/
theorem extends_239 (hG : Moore G 57) (hG' : Moore G' 57) (hE : ∀ e ∈ E, G.Adj r e)
    (hE' : ∀ e ∈ E', G'.Adj r' e) (h : #E = 10) (h' : #E' = 10)
    (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v})
    (H : 239 ≤ #{x : Lost G r E | ∃ y : Lost G' r' E', Same φ x.1 y.1}) :
    ∃ ψ : G ≃g G', ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 := by
  obtain ⟨c, hc⟩ := card_pos.1 (by omega : 0 < #E)
  have hr := root_root hG hG' hE hE' ⟨c, hc⟩ (card_pos.1 (by omega)) (by omega) φ
  obtain ⟨S, S', T, _, b1, b2, m⟩ := pair hG hG' hE hE' (t := 47) (by omega) (by omega) φ hr
  have hL : Fintype.card (Leaf G r E) = 2632 := by rw [card_leaf hG hE, h]
  have cE : Fintype.card E = 10 := by simpa using h
  have cE' : Fintype.card E' = 10 := by simpa using h'
  obtain ⟨h4, h5⟩ := S.all239 S' cE cE' hL _ H fun x hx => by
    obtain ⟨y, hy⟩ := (mem_filter.1 hx).2
    exact ⟨y, (m _ _).2 hy⟩
  have : Nonempty (Leaf G r E) := leaf_nonempty hG hE (by omega) (by omega)
  obtain ⟨ψ, ε, i1, _, i3⟩ := S.unique_of S' (cE.trans cE'.symm) (by omega) h4 h5
  have i4 : ∀ x, S'.tr (ψ x) = S.tr x := fun x => by ext p; simp [i1]
  refine extends_branch hG hG' hE hE' h h' φ hr hc (ε ⟨c, hc⟩).2 (fun x h1 h2 => ?_) fun y h1 h2 => ?_
  · have h6 := i3 ⟨x, isLost hG hE hc h2 h1⟩
    rw [(b1 _ ⟨c, hc⟩).2 h1] at h6
    exact ⟨_, (b2 _ _).1 h6, lost_ne hG' hE' _, (m _ _).1 (i4 _)⟩
  · obtain ⟨x, hx⟩ := ψ.surjective ⟨y, isLost hG' hE' (ε ⟨c, hc⟩).2 h2 h1⟩
    have h6 := i3 x
    rw [hx, (b2 _ _).2 h1] at h6
    have h7 := i4 x
    rw [hx] at h7
    exact ⟨x.1, (b1 _ _).1 (ε.injective h6).symm, lost_ne hG hE x, (m _ _).1 h7⟩

end Kept
