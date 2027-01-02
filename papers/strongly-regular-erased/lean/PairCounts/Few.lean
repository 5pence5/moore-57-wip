import PairCounts.Graphs

/-!
# Any few erased vertices

`restore_three`: three erased vertices of a strongly regular graph.
`restore_params`: a bound in the parameters alone.
`restore_private`, `restore_amply`: graphs in which two vertices that are not adjacent have `0` or
`m ≥ 2` common neighbours. This covers distance-regular graphs of every diameter.
-/

set_option linter.unusedSectionVars false

namespace PairCounts

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {A B : SimpleGraph V} {S : Finset V} {k l m M : ℕ}

theorem out_ge (hA : SRG A k l m) {a : V} (ha : a ∈ S) : k + 1 ≤ #(out A S a) + #S := by
  have h := hA.deg a
  rw [split S fun u => A.Adj u a] at h
  have h1 : #{u ∈ S | A.Adj u a} ≤ #(S.erase a) := card_le_card fun u hu => by
    rw [mem_filter] at hu; exact mem_erase.2 ⟨fun e => A.loopless.irrefl a (e ▸ hu.2), hu.1⟩
  have h2 : ({u ∈ Sᶜ | A.Adj u a} : Finset V) = out A S a := by
    ext u; simp [A.adj_comm]
  rw [card_erase_of_mem ha] at h1
  rw [h2] at h
  have := card_pos.2 ⟨a, ha⟩
  omega

/-- A bound in the parameters alone. -/
theorem restore_params (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S) (hl : l ≤ M)
    (hm : m ≤ M) (hS : M * (#S + 2) + 2 * #S < 2 * (k + 1)) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj (σ u) (σ v) ↔ B.Adj u v :=
  restore_srg (n := k + 1 - #S) hA hB h hl hm (fun a ha => by have := out_ge hA ha; omega) (by omega)

/-- Adjacent vertices have `l` common neighbours, and two others have none or `m`. -/
structure Amply (G : SimpleGraph V) (k l m : ℕ) : Prop where
  deg : ∀ x, #{u | G.Adj u x} = k
  adj : ∀ x y, G.Adj x y → #{u | G.Adj u x ∧ G.Adj u y} = l
  non : ∀ x y, x ≠ y → ¬ G.Adj x y →
    #{u | G.Adj u x ∧ G.Adj u y} = 0 ∨ #{u | G.Adj u x ∧ G.Adj u y} = m

theorem SRG.amply (h : SRG A k l m) : Amply A k l m := ⟨h.deg, h.adj, fun x y h1 h2 => .inr (h.non x y h1 h2)⟩

/-- Two outside vertices with exactly one common neighbour in `S` keep exactly one. -/
theorem one_pair (hm : 2 ≤ m) (hA : Amply A k l m) (hB : Amply B k l m) (h : Agree A B S) {x y : V}
    (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) (h1 : #{u ∈ S | A.Adj u x ∧ A.Adj u y} = 1) :
    #{u ∈ S | B.Adj u x ∧ B.Adj u y} = 1 := by
  have h2 : ({u ∈ Sᶜ | A.Adj u x ∧ A.Adj u y} : Finset V) = {u ∈ Sᶜ | B.Adj u x ∧ B.Adj u y} :=
    filter_congr fun u hu => by rw [h u x (mem_compl.1 hu) hx, h u y (mem_compl.1 hu) hy]
  have e1 := split S fun u => A.Adj u x ∧ A.Adj u y
  have e2 := split S fun u => B.Adj u x ∧ B.Adj u y
  rw [h2] at e1
  by_cases h3 : A.Adj x y
  · have := hA.adj _ _ h3; have := hB.adj _ _ ((h x y hx hy).1 h3); omega
  · have h4 := hA.non _ _ hxy h3
    have h5 := hB.non _ _ hxy fun h4 => h3 ((h x y hx hy).2 h4)
    omega

theorem size_eq (hA : Amply A k l m) (hB : Amply B k l m) (h : Agree A B S) {x : V} (hx : x ∉ S) :
    #{u ∈ S | A.Adj u x} = #{u ∈ S | B.Adj u x} := by
  have h2 : ({u ∈ Sᶜ | A.Adj u x} : Finset V) = {u ∈ Sᶜ | B.Adj u x} :=
    filter_congr fun u hu => by rw [h u x (mem_compl.1 hu) hx]
  have e1 := split S fun u => A.Adj u x
  have e2 := split S fun u => B.Adj u x
  rw [h2] at e1
  have := hA.deg x; have := hB.deg x; omega

theorem Amply.comap (hB : Amply B k l m) (s : Equiv.Perm V) : Amply (B.comap s) k l m := by
  have key : ∀ (p : V → Prop) [DecidablePred p], #{u | p (s u)} = #{u | p u} := fun p _ => by
    rw [← card_map s.toEmbedding]; congr 1; ext z; simp only [mem_map, mem_filter, mem_univ, true_and]
    exact ⟨by rintro ⟨u, h, rfl⟩; exact h, fun h => ⟨s.symm z, by simpa using h, by simp⟩⟩
  constructor
  · intro x; exact (key fun u => B.Adj u (s x)).trans (hB.deg _)
  · intro x y h; exact (key fun u => B.Adj u (s x) ∧ B.Adj u (s y)).trans (hB.adj _ _ h)
  · intro x y h h'
    have := hB.non _ _ (s.injective.ne h) h'
    rw [← key fun u => B.Adj u (s x) ∧ B.Adj u (s y)] at this
    exact this

/-- With equal outside neighbourhoods and private neighbours, no edge inside `S` can change. -/
theorem inside (hm : 2 ≤ m) (hA : Amply A k l m) (hB : Amply B k l m) (h : Agree A B S)
    (ho : ∀ a ∈ S, ∀ x ∉ S, (A.Adj a x ↔ B.Adj a x))
    (hp : ∀ a ∈ S, ∃ x ∉ S, A.Adj a x ∧ ∀ b ∈ S, A.Adj b x → b = a) {a b : V} (ha : a ∈ S)
    (hb : b ∈ S) (h1 : A.Adj a b) : B.Adj a b := by
  by_contra h2
  obtain ⟨x, hx, hbx, hx'⟩ := hp b hb
  have hax : ¬ A.Adj a x := fun h3 => A.loopless.irrefl b (by have := hx' a ha h3; rwa [this] at h1)
  have hne : a ≠ x := fun e => hx (e ▸ ha)
  have e0 : ({u ∈ Sᶜ | A.Adj u a ∧ A.Adj u x} : Finset V) = {u ∈ Sᶜ | B.Adj u a ∧ B.Adj u x} :=
    filter_congr fun u hu => by
      rw [h u x (mem_compl.1 hu) hx, A.adj_comm u a, B.adj_comm u a, ho a ha u (mem_compl.1 hu)]
  have e1 := split S fun u => A.Adj u a ∧ A.Adj u x
  have e2 := split S fun u => B.Adj u a ∧ B.Adj u x
  have e3 : ({u ∈ S | A.Adj u a ∧ A.Adj u x} : Finset V) = {b} := by
    ext u; simp only [mem_filter, mem_singleton]
    exact ⟨fun h3 => hx' u h3.1 h3.2.2, fun e => e ▸ ⟨hb, h1.symm, hbx⟩⟩
  have e4 : ({u ∈ S | B.Adj u a ∧ B.Adj u x} : Finset V) = ∅ := by
    rw [filter_eq_empty_iff]; rintro u hu ⟨h3, h4⟩
    have := hx' u hu ((ho u hu x hx).2 h4)
    exact h2 (this ▸ h3.symm)
  rw [e0, e3, card_singleton] at e1
  rw [e4, card_empty] at e2
  have h5 := hA.non _ _ hne hax
  have h6 := hB.non _ _ hne fun h3 => hax ((ho a ha x hx).2 h3)
  omega

/-- **Private neighbours.** If each erased vertex has a neighbour outside `S` that is adjacent to no
other erased vertex, and `m ≥ 2`, the graph is restored in only one way. -/
theorem restore_private (hm : 2 ≤ m) (hA : Amply A k l m) (hB : Amply B k l m) (h : Agree A B S)
    (hp : ∀ a ∈ S, ∃ x ∉ S, A.Adj a x ∧ ∀ b ∈ S, A.Adj b x → b = a) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) := by
  choose! x hx hax hx' using hp
  have TA : ∀ a ∈ S, ({u ∈ S | A.Adj u (x a)} : Finset V) = {a} := fun a ha => by
    ext u; simp only [mem_filter, mem_singleton]
    exact ⟨fun h1 => hx' a ha u h1.1 h1.2, fun e => by rw [e]; exact ⟨ha, hax a ha⟩⟩
  have hf : ∀ a ∈ S, ∃ c, ({u ∈ S | B.Adj u (x a)} : Finset V) = {c} := fun a ha => by
    rw [← card_eq_one, ← size_eq hA hB h (hx a ha), TA a ha, card_singleton]
  choose! f hf using hf
  have fS : ∀ a ∈ S, f a ∈ S := fun a ha => by
    have : f a ∈ ({u ∈ S | B.Adj u (x a)} : Finset V) := by rw [hf a ha]; simp
    exact (mem_filter.1 this).1
  have fx : ∀ a ∈ S, ∀ u ∈ S, B.Adj u (x a) → u = f a := fun a ha u hu h1 => by
    have : u ∈ ({u ∈ S | B.Adj u (x a)} : Finset V) := by simp [hu, h1]
    rw [hf a ha] at this; simpa using this
  have fa : ∀ a ∈ S, B.Adj (f a) (x a) := fun a ha => by
    have : f a ∈ ({u ∈ S | B.Adj u (x a)} : Finset V) := by rw [hf a ha]; simp
    exact (mem_filter.1 this).2
  have h' : Agree B A S := fun u v hu hv => (h u v hu hv).symm
  -- neighbours are carried over
  have carry : ∀ a ∈ S, ∀ z ∉ S, A.Adj a z → B.Adj (f a) z := fun a ha z hz h1 => by
    by_cases e : x a = z
    · exact e ▸ fa a ha
    have h2 : ({u ∈ S | A.Adj u (x a) ∧ A.Adj u z} : Finset V) = {a} := by
      ext u; simp only [mem_filter, mem_singleton]
      exact ⟨fun h3 => hx' a ha u h3.1 h3.2.1, fun e => by rw [e]; exact ⟨ha, hax a ha, h1⟩⟩
    have h3 := one_pair hm hA hB h (hx a ha) hz e (by rw [h2, card_singleton])
    obtain ⟨c, hc⟩ := card_eq_one.1 h3
    have h4 : c ∈ ({u ∈ S | B.Adj u (x a) ∧ B.Adj u z} : Finset V) := by rw [hc]; simp
    rw [mem_filter] at h4
    rw [← fx a ha c h4.1 h4.2.1]; exact h4.2.2
  have finj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b := fun a ha b hb e => by
    by_contra hab
    have hne : x a ≠ x b := fun e' => hab (hx' b hb a ha (e' ▸ hax a ha))
    have h2 : ({u ∈ S | B.Adj u (x a) ∧ B.Adj u (x b)} : Finset V) = {f a} := by
      ext u; simp only [mem_filter, mem_singleton]
      exact ⟨fun h3 => fx a ha u h3.1 h3.2.1, fun e' => e' ▸ ⟨fS a ha, fa a ha, e ▸ fa b hb⟩⟩
    have h3 := one_pair hm hB hA h' (hx a ha) (hx b hb) hne (by rw [h2, card_singleton])
    obtain ⟨c, hc⟩ := card_eq_one.1 h3
    have h4 : c ∈ ({u ∈ S | A.Adj u (x a) ∧ A.Adj u (x b)} : Finset V) := by rw [hc]; simp
    rw [mem_filter] at h4
    exact hab ((hx' a ha c h4.1 h4.2.1).symm.trans (hx' b hb c h4.1 h4.2.2))
  let g : V → V := fun u => if u ∈ S then f u else u
  have ginj : Function.Injective g := fun u v e => by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [g, hu, hv, ite_true, ite_false] at e
    · exact finj u hu v hv e
    · exact absurd (e ▸ fS u hu) hv
    · exact absurd (e ▸ fS v hv) hu
    · exact e
  let σ : Equiv.Perm V := Equiv.ofBijective g ginj.bijective_of_finite
  have σS : ∀ u ∈ S, σ u = f u := fun u hu => by simp [σ, g, hu]
  have σO : ∀ u ∉ S, σ u = u := fun u hu => by simp [σ, g, hu]
  have imS : S.image f = S := eq_of_subset_of_card_le
    (fun u hu => by obtain ⟨a, ha, rfl⟩ := mem_image.1 hu; exact fS a ha)
    (by rw [card_image_of_injOn fun a ha b hb => finj a ha b hb])
  -- and nothing is added
  have cross : ∀ a ∈ S, ∀ z ∉ S, (A.Adj a z ↔ B.Adj (f a) z) := fun a ha z hz => by
    refine ⟨carry a ha z hz, fun h1 => ?_⟩
    have h2 : ({u ∈ S | A.Adj u z} : Finset V).image f = {u ∈ S | B.Adj u z} := by
      refine eq_of_subset_of_card_le (fun u hu => ?_) ?_
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 hu
        rw [mem_filter] at hc ⊢; exact ⟨fS c hc.1, carry c hc.1 z hz hc.2⟩
      · rw [card_image_of_injOn, size_eq hA hB h hz]
        intro a ha b hb e; simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
        exact finj a ha.1 b hb.1 e
    have h3 : f a ∈ ({u ∈ S | B.Adj u z} : Finset V) := by simp [fS a ha, h1]
    rw [← h2] at h3
    obtain ⟨c, hc, e⟩ := mem_image.1 h3
    rw [mem_filter] at hc
    rw [← finj c hc.1 a ha e]; exact hc.2
  have hB' := hB.comap σ
  have ag : Agree A (B.comap σ) S := fun u v hu hv => by
    simp only [SimpleGraph.comap_adj]; rw [σO u hu, σO v hv]; exact h u v hu hv
  have ag' : Agree (B.comap σ) A S := fun u v hu hv => (ag u v hu hv).symm
  have ho : ∀ a ∈ S, ∀ z ∉ S, (A.Adj a z ↔ (B.comap σ).Adj a z) := fun a ha z hz => by
    simp only [SimpleGraph.comap_adj]; rw [σS a ha, σO z hz]; exact cross a ha z hz
  have hp1 : ∀ a ∈ S, ∃ x ∉ S, A.Adj a x ∧ ∀ b ∈ S, A.Adj b x → b = a :=
    fun a ha => ⟨x a, hx a ha, hax a ha, hx' a ha⟩
  have hp2 : ∀ a ∈ S, ∃ x ∉ S, (B.comap σ).Adj a x ∧ ∀ b ∈ S, (B.comap σ).Adj b x → b = a :=
    fun a ha => ⟨x a, hx a ha, (ho a ha _ (hx a ha)).1 (hax a ha),
      fun b hb h1 => hx' a ha b hb ((ho b hb _ (hx a ha)).2 h1)⟩
  refine ⟨σ, σO, fun u v => ?_⟩
  change A.Adj u v ↔ (B.comap σ).Adj u v
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · exact ⟨inside hm hA hB' ag ho hp1 hu hv,
      inside hm hB' hA ag' (fun a ha z hz => (ho a ha z hz).symm) hp2 hu hv⟩
  · exact ho u hu v hv
  · rw [A.adj_comm, (B.comap σ).adj_comm]; exact ho v hv u hu
  · exact ag u v hu hv

/-- **Distance-regular graphs of every diameter.** If `m ≥ 2` and `(|S| - 1) · max (l + 1) m < k`,
the graph is restored in only one way. -/
theorem restore_amply (hm : 2 ≤ m) (hA : Amply A k l m) (hB : Amply B k l m) (h : Agree A B S)
    (hl : l + 1 ≤ M) (hmM : m ≤ M) (hS : (#S - 1) * M < k) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) := by
  refine restore_private hm hA hB h fun a ha => ?_
  by_contra hc; push Not at hc
  have cover : ({u | A.Adj u a} : Finset V) ⊆ (S.erase a).biUnion
      fun b => {u | A.Adj u a ∧ (u = b ∨ A.Adj u b)} := fun u hu => by
    simp only [mem_filter, mem_univ, true_and] at hu
    simp only [mem_biUnion, mem_erase, mem_filter, mem_univ, true_and]
    by_cases h1 : u ∈ S
    · exact ⟨u, ⟨fun e => A.loopless.irrefl a (e ▸ hu), h1⟩, hu, .inl rfl⟩
    · obtain ⟨b, hb, h2, h3⟩ := hc u h1 hu.symm
      exact ⟨b, ⟨h3, hb⟩, hu, .inr h2.symm⟩
  have h1 := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ M fun b hb => ?_)
  · rw [hA.deg, card_erase_of_mem ha] at h1; omega
  · have hb := (mem_erase.1 hb).1
    by_cases h2 : A.Adj b a
    · have h3 : ({u | A.Adj u a ∧ (u = b ∨ A.Adj u b)} : Finset V) ⊆
          insert b ({u | A.Adj u b ∧ A.Adj u a} : Finset V) := fun u hu => by
        simp only [mem_filter, mem_univ, true_and, mem_insert] at hu ⊢; tauto
      have := (card_le_card h3).trans (card_insert_le _ _)
      rw [hA.adj _ _ h2] at this; omega
    · have h3 : ({u | A.Adj u a ∧ (u = b ∨ A.Adj u b)} : Finset V) ⊆
          ({u | A.Adj u b ∧ A.Adj u a} : Finset V) := fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        rcases hu with ⟨h4, rfl | h5⟩
        · exact absurd h4 h2
        · exact ⟨h5, h4⟩
      have := card_le_card h3
      have := hA.non _ _ hb h2
      omega

/-! ### Three erased vertices -/

/-- `a` is a point and `a'` a point, or both are the complement of one. -/
def Like {m : ℕ} (a a' : Finset (Fin m)) (i j : Fin m) : Prop := (a = {i} ∧ a' = {j}) ∨ (a = {i}ᶜ ∧ a' = {j}ᶜ)

instance {m : ℕ} (a a' : Finset (Fin m)) (i j : Fin m) : Decidable (Like a a' i j) := by
  unfold Like; exact @instDecidableOr _ _ (@instDecidableAnd _ _ (Finset.decidableEq _ _) (Finset.decidableEq _ _))
    (@instDecidableAnd _ _ (Finset.decidableEq _ _) (Finset.decidableEq _ _))

section
attribute [-instance] Classical.propDecidable

theorem like_fun : ∀ m ≤ 3, ∀ i j j' : Fin m,
    (#({i} ∩ {i} : Finset (Fin m)) = #({j} ∩ {j'} : Finset (Fin m)) → j = j') ∧
    (#({i} ∩ {i}ᶜ : Finset (Fin m)) = #({j} ∩ {j'}ᶜ : Finset (Fin m)) → j = j') ∧
    (#({i}ᶜ ∩ {i} : Finset (Fin m)) = #({j}ᶜ ∩ {j'} : Finset (Fin m)) → j = j') ∧
    (#({i}ᶜ ∩ {i}ᶜ : Finset (Fin m)) = #({j}ᶜ ∩ {j'}ᶜ : Finset (Fin m)) → j = j') := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem like_end : ∀ m ≤ 3, ∀ a a' : Finset (Fin m), #a = #a' → ∀ σ : Equiv.Perm (Fin m),
    (∀ i j, ((a = {i} ∧ a' = {j}) ∨ (a = {i}ᶜ ∧ a' = {j}ᶜ)) → σ i = j) → ∀ i, i ∈ a ↔ σ i ∈ a' := by
  decide +kernel
end

/-- Two families of subsets of a set with at most three elements, with the same sizes of
intersections, differ by a permutation of that set. -/
theorem fin_match {X : Type*} {m : ℕ} (hm : m ≤ 3) (T T' : X → Finset (Fin m))
    (h : ∀ x y, #(T x ∩ T y) = #(T' x ∩ T' y)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ x i, i ∈ T x ↔ σ i ∈ T' x := by
  let R : Fin m → Fin m → Prop := fun i j => ∃ x, Like (T x) (T' x) i j
  have h1 : ∀ i j j', R i j → R i j' → j = j' := by
    rintro i j j' ⟨x, hx⟩ ⟨y, hy⟩
    have := h x y; have q := like_fun m hm i j j'
    rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hy with ⟨c, d⟩ | ⟨c, d⟩ <;> rw [a, b, c, d] at this
    · exact q.1 (by convert this)
    · exact q.2.1 (by convert this)
    · exact q.2.2.1 (by convert this)
    · exact q.2.2.2 (by convert this)
  have h2 : ∀ i i' j, R i j → R i' j → i = i' := by
    rintro i i' j ⟨x, hx⟩ ⟨y, hy⟩
    have := (h x y).symm; have q := like_fun m hm j i i'
    rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hy with ⟨c, d⟩ | ⟨c, d⟩ <;> rw [a, b, c, d] at this
    · exact q.1 (by convert this)
    · exact q.2.1 (by convert this)
    · exact q.2.2.1 (by convert this)
    · exact q.2.2.2 (by convert this)
  let D : Finset (Fin m) := {i | ∃ j, R i j}
  have hf : ∀ i, ∃ j, i ∈ D → R i j := fun i => by
    by_cases h : ∃ j, R i j
    · obtain ⟨j, hj⟩ := h; exact ⟨j, fun _ => hj⟩
    · exact ⟨i, fun hi => absurd (by simpa [D] using hi) h⟩
  choose f hf using hf
  have inj : Function.Injective fun i : {i // i ∈ D} => f i := fun i i' e =>
    Subtype.ext (h2 _ _ _ (hf i i.2) (by have := hf i' i'.2; simp only at e; rwa [← e] at this))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : {i // i ∈ D} => (i : Fin m))
    (fun i => f i) Subtype.val_injective inj
  have ext : ∀ i j, R i j → σ i = j := fun i j hij => by
    have hi : i ∈ D := by simp only [D, mem_filter, mem_univ, true_and]; exact ⟨j, hij⟩
    exact (hσ ⟨i, hi⟩).trans (h1 _ _ _ (hf i hi) hij)
  refine ⟨σ, fun x i => like_end m hm (T x) (T' x) (by simpa using h x x) σ
    (fun i j hij => ext i j ⟨x, ?_⟩) i⟩
  rcases hij with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨a, b⟩
  · exact .inr ⟨by convert a, by convert b⟩

/-- A graph on at most three vertices is determined by its degrees. -/
theorem few_degrees {m : ℕ} (hm : m ≤ 3) (r r' : Fin m → Fin m → ℕ) (h0 : ∀ i, r i i = 0)
    (h0' : ∀ i, r' i i = 0) (hs : ∀ i j, r i j = r j i) (hs' : ∀ i j, r' i j = r' j i)
    (h : ∀ i, ∑ j, r i j = ∑ j, r' i j) : r = r' := by
  ext i j
  interval_cases m
  · exact i.elim0
  · fin_cases i; fin_cases j; simp [h0, h0']
  · simp only [Fin.forall_fin_two, Fin.sum_univ_two] at *
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · simp only [Fin.forall_fin_succ, Fin.sum_univ_three] at *
    simp at *
    fin_cases i <;> fin_cases j <;> simp <;> omega

/-- **Three erased vertices.** Any three vertices of a strongly regular graph are restored in only
one way, up to their names. -/
theorem restore_three (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S) (hS : #S ≤ 3) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) := by
  let e : Fin #S ≃ S := S.equivFin.symm
  have im : ∀ (G : SimpleGraph V) (p : V → Prop) [DecidablePred p], #{i : Fin #S | p (e i)} = #{u ∈ S | p u} := fun G p _ => by
    rw [← card_map (e.toEmbedding.trans (Function.Embedding.subtype _))]
    congr 1; ext u
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.trans_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨(e i).2, hi⟩
    · rintro ⟨hu, hp⟩; exact ⟨e.symm ⟨u, hu⟩, by simpa using hp, by simp⟩
  obtain ⟨τ, hτ⟩ := fin_match (X := {x // x ∉ S}) hS (fun x => {i | A.Adj (e i) x})
    (fun x => {i | B.Adj (e i) x}) fun x y => by
      rw [← filter_and, ← filter_and]
      exact (im A fun u => A.Adj u x ∧ A.Adj u y).trans ((pairs hA hB h x.2 y.2).trans
        (im B fun u => B.Adj u x ∧ B.Adj u y).symm)
  simp only [mem_filter, mem_univ, true_and] at hτ
  let ρ : Equiv.Perm S := (e.symm.trans τ).trans e
  let σ : Equiv.Perm V := Equiv.Perm.ofSubtype ρ
  have σO : ∀ u ∉ S, σ u = u := fun u hu => Equiv.Perm.ofSubtype_apply_of_not_mem ρ hu
  have σS : ∀ i, σ (e i) = e (τ i) := fun i => by
    rw [show σ (e i) = ρ (e i) from Equiv.Perm.ofSubtype_apply_coe ρ (e i)]; simp [ρ]
  have hB' := hB.comap σ
  have cross : ∀ a ∈ S, ∀ z ∉ S, (A.Adj a z ↔ (B.comap σ).Adj a z) := fun a ha z hz => by
    have := hτ ⟨z, hz⟩ (e.symm ⟨a, ha⟩)
    have h2 := σS (e.symm ⟨a, ha⟩)
    simp only [Equiv.apply_symm_apply] at this h2
    rw [SimpleGraph.comap_adj, σO z hz, h2]; exact this
  have deg : ∀ a ∈ S, #{u ∈ S | A.Adj u a} = #{u ∈ S | (B.comap σ).Adj u a} := fun a ha => by
    have e1 := split S fun u => A.Adj u a
    have e2 := split S fun u => (B.comap σ).Adj u a
    have e3 : ({u ∈ Sᶜ | A.Adj u a} : Finset V) = {u ∈ Sᶜ | (B.comap σ).Adj u a} :=
      filter_congr fun u hu => by
        rw [A.adj_comm, (B.comap σ).adj_comm]; exact cross a ha u (mem_compl.1 hu)
    rw [hA.deg, e3] at e1; have e4 := e2.symm.trans (hB'.deg a); omega
  have key := few_degrees hS (fun i j => if A.Adj (e i) (e j) then 1 else 0)
    (fun i j => if (B.comap σ).Adj (e i) (e j) then 1 else 0) (by simp) (by simp)
    (fun i j => by simp only [A.adj_comm]) (fun i j => by simp only [(B.comap σ).adj_comm])
    fun i => by
      simp only [sum_boole, Nat.cast_id]
      have := deg (e i) (e i).2
      have := (im A fun u => A.Adj u (e i)).trans (this.trans (im B fun u => (B.comap σ).Adj u (e i)).symm)
      simpa only [A.adj_comm (e i), (B.comap σ).adj_comm (e i)] using this
  refine ⟨σ, σO, fun u v => ?_⟩
  change A.Adj u v ↔ (B.comap σ).Adj u v
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · have := congrFun (congrFun key (e.symm ⟨u, hu⟩)) (e.symm ⟨v, hv⟩)
    simp only [Equiv.apply_symm_apply] at this
    by_cases h1 : A.Adj u v <;> by_cases h2 : (B.comap σ).Adj u v 
    · exact iff_of_true h1 h2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)] at this; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)] at this; omega
    · exact iff_of_false h1 h2
  · exact cross u hu v hv
  · rw [A.adj_comm, (B.comap σ).adj_comm]; exact cross v hv u hu
  · simp only [SimpleGraph.comap_adj]; rw [σO u hu, σO v hv]; exact h u v hu hv

end PairCounts
