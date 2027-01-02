import Mathlib

/-!
# Balancing with Hall's theorem

An arc `a` goes from the node `α (x a)` to the node `β (y a)`. Some nodes need more arcs out than
in, and others the opposite. If enough arcs leave every set of nodes, then there are arcs, no two
with the same tail or the same head, that meet all needs exactly.
-/

open Finset Classical

namespace UniformPaths

variable {V A Z : Type*} [Fintype V] [Fintype A] [Fintype Z]

theorem balance (x y : A → V) (α β : V → Z) (S : Finset A)
    (ne : ∀ a ∈ S, α (x a) ≠ β (y a)) (l : ℕ) (hl : 0 < l)
    (hx : ∀ v, #{a ∈ S | x a = v} ≤ l) (hy : ∀ v, #{a ∈ S | y a = v} ≤ l)
    (lev : ∀ z, #{v | α v = z} = #{v | β v = z}) (din dout : Z → ℕ)
    (tot : ∑ z, din z = ∑ z, dout z)
    (cut : ∀ Y : Finset Z, l * ∑ z ∈ Y, din z ≤
      #{a ∈ S | α (x a) ∈ Y ∧ β (y a) ∉ Y} + l * ∑ z ∈ Y, dout z) :
    ∃ M ⊆ S, (∀ a ∈ M, ∀ b ∈ M, x a = x b → a = b) ∧ (∀ a ∈ M, ∀ b ∈ M, y a = y b → a = b) ∧
      ∀ z, #{a ∈ M | α (x a) = z} + dout z = #{a ∈ M | β (y a) = z} + din z := by
  rcases isEmpty_or_nonempty A with hA | hA
  · have hle : ∀ z ∈ (univ : Finset Z), din z ≤ dout z := fun z _ => by
      have := cut {z}
      rw [card_eq_zero.2 (Subsingleton.elim _ _), zero_add, sum_singleton, sum_singleton] at this
      exact Nat.le_of_mul_le_mul_left this hl
    have h := (sum_eq_sum_iff_of_le hle).1 tot
    exact ⟨∅, empty_subset _, by simp, by simp, fun z => by simp [h z (mem_univ z)]⟩
  let L := V ⊕ Σ z, Fin (din z)
  let R := V ⊕ Σ z, Fin (dout z)
  let zL : L → Z := Sum.elim α Sigma.fst
  let zR : R → Z := Sum.elim β Sigma.fst
  have cnt : ∀ (d : Z → ℕ) (γ : V → Z) (Y : Finset Z),
      #{u : V ⊕ Σ z, Fin (d z) | Sum.elim γ Sigma.fst u ∈ Y} = #{v | γ v ∈ Y} + ∑ z ∈ Y, d z := by
    intro d γ Y
    have : ({u : V ⊕ Σ z, Fin (d z) | Sum.elim γ Sigma.fst u ∈ Y} : Finset _) =
        ({v | γ v ∈ Y} : Finset V).disjSum (Y.sigma fun z => univ) := by
      ext u; cases u <;> simp
    rw [this, card_disjSum, card_sigma]; simp
  have fib : ∀ Y : Finset Z, #{v | α v ∈ Y} = #{v | β v ∈ Y} := by
    intro Y
    have : ∀ γ : V → Z, #{v | γ v ∈ Y} = ∑ z ∈ Y, #{v | γ v = z} := by
      intro γ
      rw [card_eq_sum_card_fiberwise (f := γ) (t := Y) (fun v hv => by simpa using hv)]
      refine sum_congr rfl fun z hz => ?_
      rw [filter_filter]; congr 1; ext v
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hz, h⟩⟩
    rw [this, this]; exact sum_congr rfl fun z _ => lev z
  have cL : ∀ Y, #{u | zL u ∈ Y} = #{v | α v ∈ Y} + ∑ z ∈ Y, din z := cnt din α
  have cR : ∀ Y, #{u | zR u ∈ Y} = #{v | α v ∈ Y} + ∑ z ∈ Y, dout z := fun Y => by
    rw [fib]; exact cnt dout β Y
  let t : L → Finset R := fun u => {r | zL u = zR r ∨ ∃ a ∈ S, u = Sum.inl (x a) ∧ r = Sum.inl (y a)}
  obtain ⟨f, finj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 (by
    intro s
    set Y := s.image zL with hY
    set N : Finset A := {a ∈ S | α (x a) ∈ Y ∧ β (y a) ∉ Y} with hN
    set B : Finset R := {u | zR u ∈ Y} with hB
    let N₁ : Finset A := {a ∈ N | Sum.inl (x a) ∈ s}
    let N₂ : Finset A := {a ∈ N | Sum.inl (x a) ∉ s}
    let H' : Finset R := N₁.image fun a => Sum.inl (y a)
    have hdis : Disjoint B H' := by
      rw [disjoint_left]
      rintro r hr hr'
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hr'
      have h1 := (mem_filter.1 hr).2
      exact (mem_filter.1 (mem_filter.1 ha).1).2.2 h1
    have hsub : B ∪ H' ⊆ s.biUnion t := by
      intro r hr
      rw [mem_biUnion]
      rcases mem_union.1 hr with hr | hr
      · obtain ⟨u, hu, h⟩ := mem_image.1 (mem_filter.1 hr).2
        exact ⟨u, hu, mem_filter.2 ⟨mem_univ _, Or.inl h⟩⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hr
        exact ⟨_, (mem_filter.1 ha).2, mem_filter.2 ⟨mem_univ _, Or.inr
          ⟨a, (mem_filter.1 (mem_filter.1 ha).1).1, rfl, rfl⟩⟩⟩
    have b0 := card_le_card hsub
    rw [card_union_of_disjoint hdis] at b0
    have b1 : #N₁ ≤ l * #H' := by
      refine card_le_mul_card_image _ _ fun r hr => ?_
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hr
      refine le_trans (card_le_card fun b hb => ?_) (hy (y a))
      obtain ⟨h1, h2⟩ := mem_filter.1 hb
      exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 h1).1).1, Sum.inl_injective h2⟩
    have hsL : s ⊆ ({u | zL u ∈ Y} : Finset L) := fun u hu =>
      mem_filter.2 ⟨mem_univ _, mem_image_of_mem _ hu⟩
    have b2 : #N₂ ≤ l * #(({u | zL u ∈ Y} : Finset L) \ s) := by
      refine card_le_mul_card_image_of_maps_to (f := fun a => (Sum.inl (x a) : L)) ?_ _ ?_
      · intro a ha
        obtain ⟨h1, h2⟩ := mem_filter.1 ha
        exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 h1).2.1⟩, h2⟩
      · rintro (v | v) _
        · refine le_trans (card_le_card fun b hb => ?_) (hx v)
          obtain ⟨h1, h2⟩ := mem_filter.1 hb
          exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 h1).1).1, Sum.inl_injective h2⟩
        · simp
    have b3 : #N₁ + #N₂ = #N := card_filter_add_card_filter_not _
    have b4 := card_sdiff_add_card_eq_card hsL
    have b5 := cut Y
    have b6 := cL Y
    have b7 : #B = _ := cR Y
    set m := #(({u | zL u ∈ Y} : Finset L) \ s)
    rw [← b4] at b6
    have b8 : l * (m + #s) ≤ l * (m + #H' + #B) := by
      calc l * (m + #s) = l * #{v | α v ∈ Y} + l * ∑ z ∈ Y, din z := by rw [b6]; ring
        _ ≤ l * #{v | α v ∈ Y} + (#N + l * ∑ z ∈ Y, dout z) := by gcongr
        _ ≤ l * #{v | α v ∈ Y} + ((l * #H' + l * m) + l * ∑ z ∈ Y, dout z) := by gcongr; omega
        _ = _ := by rw [b7]; ring
    have := Nat.le_of_mul_le_mul_left b8 hl
    omega)
  have hcard : Fintype.card L = Fintype.card R := by
    simp only [L, R, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, tot]
  have fbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨finj, hcard⟩
  let U : Finset L := {u | zL u ≠ zR (f u)}
  have hU : ∀ u ∈ U, ∃ a ∈ S, u = Sum.inl (x a) ∧ f u = Sum.inl (y a) := fun u hu =>
    ((mem_filter.1 (hf u)).2).resolve_left (mem_filter.1 hu).2
  choose! arc arcS arcx arcy using hU
  have arcinj : Set.InjOn arc U := fun u hu u' hu' h =>
    (arcx u hu).trans ((congrArg (fun a => Sum.inl (x a)) h).trans (arcx u' hu').symm)
  refine ⟨U.image arc, fun a ha => ?_, ?_, ?_, fun z => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 ha; exact arcS u hu
  · intro a ha b hb h
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
    obtain ⟨u', hu', rfl⟩ := mem_image.1 hb
    have : u = u' := (arcx u hu).trans ((congrArg Sum.inl h).trans (arcx u' hu').symm)
    rw [this]
  · intro a ha b hb h
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
    obtain ⟨u', hu', rfl⟩ := mem_image.1 hb
    have : f u = f u' := (arcy u hu).trans ((congrArg Sum.inl h).trans (arcy u' hu').symm)
    rw [finj this]
  · have im : ∀ (P : A → Prop) (P' : L → Prop), (∀ u ∈ U, (P (arc u) ↔ P' u)) →
        #{a ∈ U.image arc | P a} = #{u ∈ U | P' u} := by
      intro P P' h
      rw [filter_image, card_image_of_injOn (arcinj.mono fun u hu => (mem_filter.1 (mem_coe.1 hu)).1)]
      congr 1
      exact filter_congr h
    have i1 := im (fun a => α (x a) = z) (fun u => zL u = z) fun u hu => by
      rw [show zL u = α (x (arc u)) from congrArg zL (arcx u hu)]
    have i2 := im (fun a => β (y a) = z) (fun u => zR (f u) = z) fun u hu => by
      rw [show zR (f u) = β (y (arc u)) from congrArg zR (arcy u hu)]
    have k1 := cL {z}
    have k2 := cR {z}
    simp only [mem_singleton, sum_singleton] at k1 k2
    have k3 : #{r | zR r = z} = #{u | zR (f u) = z} := by
      symm
      refine card_bij (fun u _ => f u) (fun u hu => by simpa using hu) (fun _ _ _ _ h => finj h) ?_
      intro r hr
      obtain ⟨u, rfl⟩ := fbij.2 r
      exact ⟨u, by simpa using hr, rfl⟩
    have k4 : #{u | zL u = z} = #{u | zL u = zR (f u) ∧ zL u = z} + #{u ∈ U | zL u = z} := by
      rw [← card_union_of_disjoint]
      · congr 1; ext u; simp only [U, mem_union, mem_filter, mem_univ, true_and]; tauto
      · rw [disjoint_left]; intro u h1 h2
        simp only [U, mem_filter, mem_univ, true_and] at h1 h2; exact h2.1 h1.1
    have k5 : #{u | zR (f u) = z} = #{u | zL u = zR (f u) ∧ zL u = z} +
        #{u ∈ U | zR (f u) = z} := by
      rw [← card_union_of_disjoint]
      · congr 1; ext u; simp only [U, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · intro h
          by_cases h' : zL u = zR (f u)
          · exact Or.inl ⟨h', h'.trans h⟩
          · exact Or.inr ⟨h', h⟩
        · rintro (⟨h, h'⟩ | ⟨_, h⟩)
          · exact h.symm.trans h'
          · exact h
      · rw [disjoint_left]; intro u h1 h2
        simp only [U, mem_filter, mem_univ, true_and] at h1 h2; exact h2.1 h1.1
    omega

end UniformPaths
