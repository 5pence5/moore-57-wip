import PairCounts.Unique

/-!
# Erased vertices of a strongly regular graph
-/

set_option linter.unusedSectionVars false

namespace PairCounts

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Strongly regular with parameters `(v, k, l, m)`, stated by counting common neighbours. -/
structure SRG (G : SimpleGraph V) (k l m : ℕ) : Prop where
  deg : ∀ x, #{u | G.Adj u x} = k
  adj : ∀ x y, G.Adj x y → #{u | G.Adj u x ∧ G.Adj u y} = l
  non : ∀ x y, x ≠ y → ¬ G.Adj x y → #{u | G.Adj u x ∧ G.Adj u y} = m

/-- The same edges outside `S`. -/
def Agree (A B : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v, u ∉ S → v ∉ S → (A.Adj u v ↔ B.Adj u v)

/-- The neighbours of `a` outside `S`. -/
noncomputable def out (G : SimpleGraph V) (S : Finset V) (a : V) : Finset V := {x | x ∉ S ∧ G.Adj a x}

@[simp] theorem mem_out {G : SimpleGraph V} {S : Finset V} {a x : V} :
    x ∈ out G S a ↔ x ∉ S ∧ G.Adj a x := by simp [out]

variable {A B : SimpleGraph V} {S : Finset V} {k l m M n : ℕ}

theorem split (S : Finset V) (p : V → Prop) [DecidablePred p] : #{u | p u} = #{u ∈ S | p u} + #{u ∈ Sᶜ | p u} := by
  rw [← card_union_of_disjoint]
  · congr 1; ext z; simp; tauto
  · rw [disjoint_left]; intro z hz; simp at hz ⊢; tauto

theorem SRG.comap (hB : SRG B k l m) (s : Equiv.Perm V) : SRG (B.comap s) k l m := by
  have key : ∀ (p : V → Prop) [DecidablePred p], #{u | p (s u)} = #{u | p u} := fun p _ => by
    rw [← card_map s.toEmbedding]; congr 1; ext z; simp only [mem_map, mem_filter, mem_univ, true_and]
    exact ⟨by rintro ⟨u, h, rfl⟩; exact h, fun h => ⟨s.symm z, by simpa using h, by simp⟩⟩
  constructor
  · intro x; exact (key fun u => B.Adj u (s x)).trans (hB.deg _)
  · intro x y h; exact (key fun u => B.Adj u (s x) ∧ B.Adj u (s y)).trans (hB.adj _ _ h)
  · intro x y h h'
    exact (key fun u => B.Adj u (s x) ∧ B.Adj u (s y)).trans (hB.non _ _ (s.injective.ne h) h')

/-- Common neighbours in `S` of two vertices outside `S`. -/
theorem pairs (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S) {x y : V} (hx : x ∉ S)
    (hy : y ∉ S) : #{u ∈ S | A.Adj u x ∧ A.Adj u y} = #{u ∈ S | B.Adj u x ∧ B.Adj u y} := by
  have h1 : #{u | A.Adj u x ∧ A.Adj u y} = #{u | B.Adj u x ∧ B.Adj u y} := by
    by_cases hxy : x = y
    · subst hxy; simp only [and_self]; rw [hA.deg, hB.deg]
    · by_cases h2 : A.Adj x y
      · rw [hA.adj _ _ h2, hB.adj _ _ ((h x y hx hy).1 h2)]
      · rw [hA.non _ _ hxy h2, hB.non _ _ hxy fun h3 => h2 ((h x y hx hy).2 h3)]
  have h2 : ({u ∈ Sᶜ | A.Adj u x ∧ A.Adj u y} : Finset V) = {u ∈ Sᶜ | B.Adj u x ∧ B.Adj u y} :=
    filter_congr fun u hu => by rw [h u x (mem_compl.1 hu) hx, h u y (mem_compl.1 hu) hy]
  rw [split S fun u => A.Adj u x ∧ A.Adj u y, split S fun u => B.Adj u x ∧ B.Adj u y, h2] at h1
  omega

theorem out_inter (hA : SRG A k l m) (hl : l ≤ M) (hm : m ≤ M) {a b : V} (hab : a ≠ b) :
    #(out A S a ∩ out A S b) ≤ M := by
  refine (card_le_card (t := ({u | A.Adj u a ∧ A.Adj u b} : Finset V)) ?_).trans ?_
  · intro x hx; simp only [mem_inter, mem_out] at hx; simp [hx.1.2.symm, hx.2.2.symm]
  · by_cases h : A.Adj a b
    · rw [hA.adj _ _ h]; exact hl
    · rw [hA.non _ _ hab h]; exact hm

/-- If `a` has a neighbour `s ∈ S` in `A` and not in `B`, it has many that are in `B` and not in `A`. -/
theorem swap_in (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S) (hl : l ≤ M) (hm : m ≤ M)
    (ho : ∀ a ∈ S, out A S a = out B S a) (hn : ∀ a ∈ S, n ≤ #(out A S a)) {a s : V} (ha : a ∈ S)
    (hs : s ∈ S) (h1 : A.Adj a s) (h2 : ¬ B.Adj a s) :
    n ≤ #{t ∈ S | B.Adj a t ∧ ¬ A.Adj a t} * M := by
  have hoa : ∀ {t x}, t ∈ S → x ∉ S → (A.Adj t x ↔ B.Adj t x) := fun {t x} ht hx => by
    have := congrArg (x ∈ ·) (ho t ht); simpa [hx] using this
  have cover : out A S s ⊆ ({t ∈ S | B.Adj a t ∧ ¬ A.Adj a t} : Finset V).biUnion
      fun t => out A S s ∩ out A S t := by
    intro x hx
    have hx' := mem_out.1 hx
    have e1 : #{u | A.Adj u a ∧ A.Adj u x} = #{u | B.Adj u a ∧ B.Adj u x} := by
      have hne : a ≠ x := fun e => hx'.1 (e ▸ ha)
      by_cases h3 : A.Adj a x
      · rw [hA.adj _ _ h3, hB.adj _ _ ((hoa ha hx'.1).1 h3)]
      · rw [hA.non _ _ hne h3, hB.non _ _ hne fun h4 => h3 ((hoa ha hx'.1).2 h4)]
    have e2 : ({u ∈ Sᶜ | A.Adj u a ∧ A.Adj u x} : Finset V) = {u ∈ Sᶜ | B.Adj u a ∧ B.Adj u x} :=
      filter_congr fun u hu => by
        rw [h u x (mem_compl.1 hu) hx'.1, A.adj_comm u a, B.adj_comm u a, hoa ha (mem_compl.1 hu)]
    rw [split S fun u => A.Adj u a ∧ A.Adj u x, split S fun u => B.Adj u a ∧ B.Adj u x, e2] at e1
    have e3 : #{u ∈ S | A.Adj u a ∧ A.Adj u x} = #{u ∈ S | B.Adj u a ∧ B.Adj u x} := by omega
    obtain ⟨t, ht, ht'⟩ : ∃ t ∈ ({u ∈ S | B.Adj u a ∧ B.Adj u x} : Finset V),
        t ∉ ({u ∈ S | A.Adj u a ∧ A.Adj u x} : Finset V) := by
      by_contra hc; push Not at hc
      have := eq_of_subset_of_card_le (fun t ht => hc t ht) e3.le
      have h5 : s ∈ ({u ∈ S | A.Adj u a ∧ A.Adj u x} : Finset V) := by simp [hs, h1.symm, hx'.2]
      rw [← this, mem_filter] at h5
      exact h2 h5.2.1.symm
    rw [mem_filter] at ht
    have h6 : A.Adj t x := (hoa ht.1 hx'.1).2 ht.2.2
    refine mem_biUnion.2 ⟨t, ?_, mem_inter.2 ⟨hx, mem_out.2 ⟨hx'.1, h6⟩⟩⟩
    rw [mem_filter]
    exact ⟨ht.1, ht.2.1.symm, fun h7 => ht' (by rw [mem_filter]; exact ⟨ht.1, h7.symm, h6⟩)⟩
  refine (hn s hs).trans ((card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ fun t ht => ?_))
  rw [mem_filter] at ht
  exact out_inter hA hl hm fun e => ht.2.2 (e ▸ h1)

theorem eq_of_out (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S) (hl : l ≤ M) (hm : m ≤ M)
    (ho : ∀ a ∈ S, out A S a = out B S a) (hn : ∀ a ∈ S, n ≤ #(out A S a))
    (hS : M * (#S + 2) < 2 * n) : A = B := by
  have main : ∀ a ∈ S, ∀ s ∈ S, (A.Adj a s ↔ B.Adj a s) := by
    intro a ha
    by_contra hc; push Not at hc
    have h' : Agree B A S := fun u v hu hv => (h u v hu hv).symm
    have ho' : ∀ a ∈ S, out B S a = out A S a := fun a ha => (ho a ha).symm
    have hn' : ∀ a ∈ S, n ≤ #(out B S a) := fun a ha => by rw [← ho a ha]; exact hn a ha
    have n0 : 0 < n := by omega
    have pos : ∀ (p : V → Prop) [DecidablePred p], n ≤ #{t ∈ S | p t} * M → ∃ t ∈ S, p t := fun p _ h1 => by
      have : 0 < #{t ∈ S | p t} := Nat.pos_of_ne_zero fun h2 => by rw [h2] at h1; omega
      obtain ⟨t, ht⟩ := card_pos.1 this
      exact ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
    have both : n ≤ #{t ∈ S | B.Adj a t ∧ ¬ A.Adj a t} * M ∧
        n ≤ #{t ∈ S | A.Adj a t ∧ ¬ B.Adj a t} * M := by
      obtain ⟨s, hs, h1 | h1⟩ := hc
      · have h2 := swap_in hA hB h hl hm ho hn ha hs h1.1 h1.2
        obtain ⟨t, ht, h3⟩ := pos (fun t => B.Adj a t ∧ ¬ A.Adj a t) h2
        exact ⟨h2, swap_in hB hA h' hl hm ho' hn' ha ht h3.1 h3.2⟩
      · have h2 := swap_in hB hA h' hl hm ho' hn' ha hs h1.2 h1.1
        obtain ⟨t, ht, h3⟩ := pos (fun t => A.Adj a t ∧ ¬ B.Adj a t) h2
        exact ⟨swap_in hA hB h hl hm ho hn ha ht h3.1 h3.2, h2⟩
    have h4 : #{t ∈ S | B.Adj a t ∧ ¬ A.Adj a t} + #{t ∈ S | A.Adj a t ∧ ¬ B.Adj a t} ≤ #S := by
      rw [← card_union_of_disjoint]
      · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      · rw [disjoint_left]; intro z hz hz'; rw [mem_filter] at hz hz'; exact hz.2.2 hz'.2.1
    have h5 := Nat.mul_le_mul_right M h4
    rw [add_mul] at h5
    nlinarith [both.1, both.2]
  have cross : ∀ a ∈ S, ∀ x ∉ S, (A.Adj a x ↔ B.Adj a x) := fun a ha x hx => by
    have := congrArg (x ∈ ·) (ho a ha); simpa [hx] using this
  ext u v
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · exact main u hu v hv
  · exact cross u hu v hv
  · rw [A.adj_comm, B.adj_comm]; exact cross v hv u hu
  · exact h u v hu hv

/-- **Erased vertices of a strongly regular graph.** If every erased vertex has at least `n`
neighbours outside `S`, `M` bounds both numbers of common neighbours, and `M (|S| + 2) < 2 n`, then
the graph is restored in only one way, up to a permutation of `S`. -/
theorem restore_srg (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S) (hl : l ≤ M)
    (hm : m ≤ M) (hn : ∀ a ∈ S, n ≤ #(out A S a)) (hS : M * (#S + 2) < 2 * n) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj (σ u) (σ v) ↔ B.Adj u v := by
  obtain ⟨τ, hτ⟩ := unique (N := fun a : S => out A S a) (N' := fun a : S => out B S a) (M := M)
    (n := n) (fun x y => by
      rw [card_T_sub, card_T_sub]
      by_cases hx : x ∈ S
      · simp [hx]
      by_cases hy : y ∈ S
      · simp [hy]
      simpa [hx, hy] using pairs hA hB h hx hy)
    (fun a b hab => out_inter hA hl hm fun e => hab (Subtype.ext e)) (fun a => hn a a.2)
    (by rwa [Fintype.card_coe])
  let σ : Equiv.Perm V := Equiv.Perm.ofSubtype τ
  have fixed : ∀ u ∉ S, σ u = u := fun u hu => Equiv.Perm.ofSubtype_apply_of_not_mem τ hu
  have inS : ∀ u (hu : u ∈ S), σ u = τ ⟨u, hu⟩ := fun u hu => Equiv.Perm.ofSubtype_apply_of_mem τ hu
  have memS : ∀ u ∈ S, σ u ∈ S := fun u hu => by rw [inS u hu]; exact (τ ⟨u, hu⟩).2
  refine ⟨σ, fixed, ?_⟩
  have ho : ∀ a ∈ S, out (A.comap σ) S a = out B S a := fun a ha => by
    have h1 : out B S a = out A S (τ ⟨a, ha⟩) := hτ ⟨a, ha⟩
    rw [h1]; ext x; simp only [mem_out, SimpleGraph.comap_adj]
    constructor <;> rintro ⟨h2, h3⟩ <;> refine ⟨h2, ?_⟩
    · rwa [fixed x h2, inS a ha] at h3
    · rwa [fixed x h2, inS a ha]
  have hA' := hA.comap σ
  have e : A.comap σ = B := eq_of_out hA' hB
    (fun u v hu hv => by rw [SimpleGraph.comap_adj, fixed u hu, fixed v hv]; exact h u v hu hv)
    hl hm ho (fun a ha => by
      rw [ho a ha, show out B S a = out A S (τ ⟨a, ha⟩) from hτ ⟨a, ha⟩]; exact hn _ (τ ⟨a, ha⟩).2) hS
  intro u v
  rw [← e]; rfl

end PairCounts
