import PairCounts.Thin

/-!
# Whole branches of a Moore graph

`restore_branches`: erase `b` neighbours of a vertex `r` together with all their other neighbours. If
`(b - 1)^2 < k - b` the graph is restored in only one way. At degree 57 this allows seven branches,
399 vertices.
-/

set_option linter.unusedSectionVars false

namespace PairCounts

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {A B G : SimpleGraph V} {S : Finset V} {k b : ℕ} {r : V}

/-- `S` consists of whole branches at `r`. -/
structure Whole (G : SimpleGraph V) (r : V) (S : Finset V) : Prop where
  root : r ∉ S
  kept : ∀ v ∉ S, v ≠ r → ∀ c ∈ S, G.Adj r c → ¬ G.Adj v c
  erased : ∀ x ∈ S, ¬ G.Adj r x → ∃ c ∈ S, G.Adj r c ∧ G.Adj c x

/-- Whether `S` consists of whole branches can be seen on the kept graph. -/
theorem Whole.transfer (hA : SRG A k 0 1) (hB : SRG B k 0 1) (h : Agree A B S) (w : Whole A r S) :
    Whole B r S where
  root := w.root
  kept v hv hvr c hc hrc hvc := by
    by_cases h1 : A.Adj r v
    · exact hB.no_tri ((h _ _ w.root hv).1 h1) hvc hrc
    obtain ⟨c', h2, h3⟩ := hA.ex hvr.symm h1
    by_cases h4 : c' ∈ S
    · exact w.kept v hv hvr c' h4 h2.symm h3.symm
    · rcases hB.one ((h _ _ h4 w.root).1 h2).symm ((h _ _ h4 hv).1 h3) hrc hvc.symm with e | e
      · exact hvr e.symm
      · exact h4 (e ▸ hc)
  erased x hx hrx := by
    obtain ⟨c, h1, h2⟩ := hB.ex (u := r) (v := x) (fun e => w.root (by rw [e]; exact hx)) hrx
    by_contra hn
    have hc : c ∉ S := fun hc => hn ⟨c, hc, h1.symm, h2⟩
    have h1' := (h _ _ hc w.root).2 h1
    have e0 : ({u ∈ S | A.Adj u c} : Finset V) = ∅ := by
      rw [filter_eq_empty_iff]; intro u hu huc
      by_cases h3 : A.Adj r u
      · exact hA.no_tri h1' h3 huc.symm
      · obtain ⟨c', h4, h5, h6⟩ := w.erased u hu h3
        rcases hA.one h5 h6 h1'.symm huc.symm with e | e
        · exact w.root (e ▸ hu)
        · exact hc (e ▸ h4)
    have e1 := split S fun u => A.Adj u c
    have e2 := split S fun u => B.Adj u c
    have e3 : ({u ∈ Sᶜ | A.Adj u c} : Finset V) = {u ∈ Sᶜ | B.Adj u c} :=
      filter_congr fun u hu => h u c (mem_compl.1 hu) hc
    rw [hA.deg, e0, e3] at e1; rw [hB.deg] at e2
    have := card_pos.2 ⟨x, (mem_filter (p := fun u => B.Adj u c)).2 ⟨hx, h2.symm⟩⟩
    simp only [card_empty] at e1; omega

/-- A name for the branch of each erased vertex. -/
theorem Whole.exists_name (w : Whole G r S) : ∃ φ : V → V, ∀ i ∈ S, φ i ∈ S ∧ G.Adj r (φ i) ∧
    (φ i = i ∨ (¬ G.Adj r i ∧ G.Adj (φ i) i)) := by
  have : ∀ i, ∃ c, i ∈ S → c ∈ S ∧ G.Adj r c ∧ (c = i ∨ (¬ G.Adj r i ∧ G.Adj c i)) := fun i => by
    by_cases hi : i ∈ S
    · by_cases h : G.Adj r i
      · exact ⟨i, fun _ => ⟨hi, h, .inl rfl⟩⟩
      · obtain ⟨c, h1, h2, h3⟩ := w.erased i hi h; exact ⟨c, fun _ => ⟨h1, h2, .inr ⟨h, h3⟩⟩⟩
    · exact ⟨i, fun h => absurd h hi⟩
  choose φ hφ using this
  exact ⟨φ, hφ⟩

/-- Two neighbours of `y` in the same branch are equal. -/
theorem name_inj (hG : SRG G k 0 1) {φ : V → V} (hφ : ∀ i ∈ S, φ i ∈ S ∧ G.Adj r (φ i) ∧
    (φ i = i ∨ (¬ G.Adj r i ∧ G.Adj (φ i) i))) {y : V} (hy : ¬ (y ∈ S ∧ G.Adj r y)) {i j : V} (hi : i ∈ S)
    (hj : j ∈ S) (h1 : G.Adj y i) (h2 : G.Adj y j) (e : φ i = φ j) : i = j := by
  obtain ⟨a1, a2, a3⟩ := hφ i hi
  obtain ⟨b1, b2, b3⟩ := hφ j hj
  rcases a3 with a3 | ⟨a3, a4⟩ <;> rcases b3 with b3 | ⟨b3, b4⟩
  · rw [← a3, e, b3]
  · rw [← e, a3] at b4; exact (hG.no_tri h1 b4 h2).elim
  · rw [e, b3] at a4; exact (hG.no_tri h2 a4 h1).elim
  · rw [← e] at b4
    rcases hG.one h1 a4.symm h2 b4.symm with e' | e'
    · exact absurd ⟨e' ▸ a1, e' ▸ a2⟩ hy
    · exact e'

theorem Whole.card_le (hG : SRG G k 0 1) (w : Whole G r S) (hb : #{c ∈ S | G.Adj r c} = b) {y : V}
    (hy : ¬ (y ∈ S ∧ G.Adj r y)) : #{i ∈ S | G.Adj y i} ≤ b := by
  obtain ⟨φ, hφ⟩ := w.exists_name
  rw [← hb]
  refine card_le_card_of_injOn φ (fun i hi => ?_) fun i hi j hj e => ?_
  · have := hφ i (mem_filter.1 hi).1; exact mem_filter.2 ⟨this.1, this.2.1⟩
  · have hi := mem_filter.1 hi; have hj := mem_filter.1 hj
    exact name_inj hG hφ hy hi.1 hj.1 hi.2 hj.2 e

theorem Whole.walks_le (hG : SRG G k 0 1) (w : Whole G r S) (hb : #{c ∈ S | G.Adj r c} = b) {y j : V}
    (hy : y ∉ S) (hj : j ∈ S) (hyj : ¬ G.Adj y j) : #(walks G S y j) ≤ b - 1 := by
  obtain ⟨φ, hφ⟩ := w.exists_name
  have hjr := (hφ j hj)
  rw [← hb, ← card_erase_of_mem (mem_filter.2 ⟨hjr.1, hjr.2.1⟩)]
  have key : ∀ i x, (i, x) ∈ walks G S y j → i ∈ S ∧ G.Adj y i ∧ x ∉ S ∧ G.Adj i x ∧ G.Adj x j := fun i x h => by
    simpa [walks] using h
  refine card_le_card_of_injOn (fun p => φ p.1) (fun p hp => ?_) ?_
  · obtain ⟨i, x⟩ := p
    obtain ⟨h1, h2, h3, h4, h5⟩ := key i x hp
    have hi := hφ i h1
    refine mem_erase.2 ⟨fun e => ?_, mem_filter.2 ⟨hi.1, hi.2.1⟩⟩
    change φ i = φ j at e
    have hxr : x ≠ r := by
      rintro rfl
      have hyr : y ≠ x := fun e => hyj (e ▸ h5)
      exact w.kept y hy hyr i h1 h4.symm h2
    have := name_inj hG hφ (y := x) (fun h => h3 h.1) h1 hj h4.symm h5 e
    exact hyj (this ▸ h2)
  · rintro ⟨i, x⟩ hp ⟨i', x'⟩ hp' e
    obtain ⟨h1, h2, h3, h4, h5⟩ := key i x hp
    obtain ⟨g1, g2, g3, g4, g5⟩ := key i' x' hp'
    have e1 := name_inj hG hφ (y := y) (fun h => hy h.1) h1 g1 h2 g2 e
    subst e1
    rcases hG.one h4 h5 g4 g5 with e2 | e2
    · exact absurd (e2 ▸ h2) hyj
    · rw [e2]

/-- **Whole branches.** -/
theorem restore_branches (hA : SRG A k 0 1) (hB : SRG B k 0 1) (h : Agree A B S) (hk : 7 ≤ k)
    (w : Whole A r S) (hb : #{c ∈ S | A.Adj r c} = b) (hkb : (b - 1) ^ 2 < k - b) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) := by
  have w' := w.transfer hA hB h
  have hb' : #{c ∈ S | B.Adj r c} = b := by
    have e1 := split S fun u => A.Adj u r
    have e2 := split S fun u => B.Adj u r
    have e3 : ({u ∈ Sᶜ | A.Adj u r} : Finset V) = {u ∈ Sᶜ | B.Adj u r} :=
      filter_congr fun u hu => h u r (mem_compl.1 hu) w.root
    rw [hA.deg, e3] at e1; rw [hB.deg] at e2
    simp only [A.adj_comm r, B.adj_comm r] at hb ⊢; omega
  have small : #{a ∈ S | #(out A S a) < k - b} ≤ b := by
    rw [← hb]
    refine card_le_card fun a ha => ?_
    rw [mem_filter] at ha ⊢
    refine ⟨ha.1, ?_⟩
    by_contra h1
    have h2 := w.card_le hA hb (y := a) fun h => h1 h.2
    have h3 := deg_split (S := S) hA a
    simp only [A.adj_comm a] at h2
    omega
  have num : b * (b - 1 - 1) + 1 < k - b ∧ 1 < k - b ∧ b < k - b := by
    rcases Nat.lt_or_ge b 3 with h1 | h1
    · interval_cases b <;> simp at hkb ⊢ <;> omega
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1
      have e1 : 3 + c - 1 - 1 = c + 1 := by omega
      have e2 : 3 + c - 1 = c + 2 := by omega
      rw [e2] at hkb; rw [e1]
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  refine restore_thin hA hB h (M := 1) (D := 0) (t := b) (d := b - 1) (n := k - b) (by omega) le_rfl
    (fun x hx => w.card_le hA hb fun h => hx h.1) (fun x hx => w'.card_le hB hb' fun h => hx h.1)
    (fun y hy j hj => w.walks_le hA hb hy hj) (fun y hy j hj => w'.walks_le hB hb' hy hj) num.1 num.2.1
    (by omega) (by omega) (.inr ⟨rfl, rfl, rfl, rfl⟩) ?_
  simp only [mul_zero, zero_le, inf_of_le_left, zero_mul]
  omega

/-- At degree 57: seven whole branches, 399 vertices. -/
theorem restore_seven (hA : SRG A 57 0 1) (hB : SRG B 57 0 1) (h : Agree A B S) (w : Whole A r S)
    (hb : #{c ∈ S | A.Adj r c} ≤ 7) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) := by
  refine restore_branches hA hB h (by norm_num) w rfl ?_
  have h1 : (#{c ∈ S | A.Adj r c} - 1) ^ 2 ≤ 6 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

end PairCounts
