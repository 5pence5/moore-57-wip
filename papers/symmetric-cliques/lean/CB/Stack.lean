import CB.Glue

/-!
# Stacks of cliques

`v (i, c)` with `i < m` are the vertices of a stack: the vertices with the same `i` form a clique with
`s ≥ 3` vertices, and `v (i, c)` is joined to `v (i+1, c)`. All other vertices of the graph lie inside
given paths between vertices of the stack. If every clique has at least two vertices that no path
uses, there is a Hamilton cycle that contains all the paths. The proof removes the cliques one at a
time from the bottom.
-/

open Finset Classical UniformPaths

namespace CB

section pair

variable {I V : Type} {Γ : SimpleGraph V} {v : I → V}

/-- One more piece leads out after an edge to a vertex `y` that is a piece by itself. -/
lemma R.rung {D C : Finset I} {μ : I → I} (h : R Γ v D μ) (hCD : C ⊆ D)
    (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Γ.Adj (v x) (v y)) {x y : I} (hx : x ∈ C) (hy : y ∈ D)
    (hyC : y ∉ C) (sy : μ y = y) (a : Γ.Adj (v x) (v y)) (od : ¬ Even #{x ∈ C | μ x ∉ C})
    (ot : ∃ t ∈ C, μ t ∉ C ∧ t ≠ x) :
    ∃ μ', R Γ v (D \ C) μ' ∧ ∀ z, z ∉ C → z ≠ y → μ z = z → μ' z = z := by
  have iD := h.inv
  have hxD := hCD hx
  have hyx : y ≠ x := fun e => hyC (e ▸ hx)
  have hyμ : y ≠ μ x := fun e => hyx (by rw [← iD x hxD, ← e, sy])
  have g := h.glue hxD hy hyx hyμ a
  have back : ∀ z ∈ C, z ≠ μ x → μ z ≠ x := fun z hz h1 e => h1 (by rw [← e, iD z (hCD hz)])
  have gy : ∀ z ∈ C, z ≠ μ x → gμ μ x y z = μ z := by
    intro z hz h1
    have : z ≠ y := fun e => hyC (e ▸ hz)
    simp [gμ, h1, sy, this]
  have gx : gμ μ x y (μ x) = y := by simp [gμ, sy]
  let C1 : Finset I := {z ∈ C | z = μ x ∨ z ≠ x}
  have m1 : ∀ z, z ∈ C1 ↔ z ∈ C ∧ (z = μ x ∨ z ≠ x) := by simp [C1]
  have sub : C1 ⊆ C := filter_subset _ _
  have hT : Even #{z ∈ C1 | gμ μ x y z ∉ C1} ∧ ∃ z ∈ C1, gμ μ x y z ∉ C1 := by
    by_cases hm : μ x ∈ C
    · have e : ({z ∈ C1 | gμ μ x y z ∉ C1} : Finset I) = insert (μ x) {z ∈ C | μ z ∉ C} := by
        ext z
        simp only [mem_filter, mem_insert, m1]
        by_cases h1 : z = μ x
        · subst h1; simp [gx, hm, hyC]
        · by_cases h2 : z ∈ C
          · rw [gy z h2 h1]
            have := back z h2 h1
            by_cases h3 : z = x
            · subst h3; simp [h1, hm]
            · simp [h1, h2, h3, this]
          · simp [h1, h2]
      refine ⟨?_, μ x, by simp [m1, hm], by rw [gx, m1]; exact fun h => hyC h.1⟩
      rw [e, card_insert_of_notMem (by simp [iD x hxD, hx])]
      exact Nat.even_add_one.2 od
    · have e : ({z ∈ C1 | gμ μ x y z ∉ C1} : Finset I) = ({z ∈ C | μ z ∉ C} : Finset I).erase x := by
        ext z
        simp only [mem_filter, mem_erase, m1]
        by_cases h2 : z ∈ C
        · have h1 : z ≠ μ x := fun e => hm (e ▸ h2)
          rw [gy z h2 h1]
          have := back z h2 h1
          simp [h1, h2, this]
        · simp [h2]
      obtain ⟨t, t1, t2, t3⟩ := ot
      have ht : t ∈ ({z ∈ C1 | gμ μ x y z ∉ C1} : Finset I) := by rw [e]; simp [t1, t2, t3]
      refine ⟨?_, t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
      rw [e, card_erase_of_mem (by simp [hx, hm])]
      have := Nat.not_even_iff_odd.1 od
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by omega⟩
  obtain ⟨μ', r, s⟩ := R.even _ (C := C1) le_rfl g (by
    intro z hz
    obtain ⟨h1, h2⟩ := (m1 z).1 hz
    rw [mem_gD]
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨fun e => hyC (e ▸ h1), h2, hCD h1⟩))
    (fun a ha b hb => cl a (sub ha) b (sub hb)) hT.1 hT.2
  refine ⟨μ', ?_, fun z h1 h2 h3 => s z (fun h => h1 (sub h)) ?_⟩
  · have e : gD D μ x y \ C1 = D \ C := by
      ext z
      rw [mem_sdiff, mem_sdiff, mem_gD, m1, sy]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h1 with h1 | h1 | ⟨h1, h3, h4⟩
        · exact ⟨h1 ▸ h.mem x hxD, fun h3 => h2 ⟨h3, Or.inl h1⟩⟩
        · exact ⟨h1 ▸ hy, h1 ▸ hyC⟩
        · exact ⟨h4, fun h5 => h2 ⟨h5, Or.inr h3⟩⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, fun h => h2 h.1⟩
        by_cases h3 : z = y
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr ⟨h3, fun e => h2 (e ▸ hx), h1⟩)
    rwa [e] at r
  · have : z ≠ μ x := by
      intro e
      have : z = x := by rw [← h3, e, iD x hxD]
      exact h1 (this ▸ hx)
    simp [gμ, this, sy, h2, h3]

/-- No piece leads out of `C`. Use two edges that leave `C`, to `y` and `y'`. -/
lemma R.pair {D C E : Finset I} {μ : I → I} (h : R Γ v D μ) (hCD : C ⊆ D)
    (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Γ.Adj (v x) (v y)) (inn : ∀ x ∈ C, μ x ∈ C) {x x' y y' : I}
    (hx : x ∈ C) (hx' : x' ∈ C) (hy : y ∈ D) (hy' : y' ∈ D) (hyC : y ∉ C) (hyC' : y' ∉ C)
    (sy : μ y = y) (hxx : x ≠ x') (hl : μ x ≠ x') (hyy : y ≠ y') (a : Γ.Adj (v x) (v y))
    (a' : Γ.Adj (v x') (v y')) (hE : ∀ z, z ∈ E ↔ z ∈ D ∧ z ∉ C ∧ (z = μ y' ∨ z ≠ y')) :
    R Γ v E (fun z => if z = y then μ y' else if z = μ y' then y else μ z) := by
  have iD := h.inv
  have hxD := hCD hx; have hxD' := hCD hx'
  have oC : ∀ z ∈ D, z ∉ C → μ z ∉ C := fun z hz h1 h2 => h1 (by rw [← iD z hz]; exact inn _ h2)
  have hw := oC y' hy' hyC'
  have wy : μ y' ≠ y := fun e => hyy (by rw [← iD y' hy', e, sy])
  have hμ : μ x ≠ μ x' := fun e => hxx (by rw [← iD x hxD, e, iD x' hxD'])
  have hl' : μ x' ≠ x := fun e => hl (by rw [← e, iD x' hxD'])
  have ne : ∀ {p q : I}, p ∈ C → q ∉ C → p ≠ q := fun hp hq e => hq (e ▸ hp)
  have ix := inn x hx; have ix' := inn x' hx'
  have g := h.glue hxD' hy' (ne hx' hyC').symm (ne ix' hyC').symm a'
  have g1 : gμ μ x' y' (μ x') = μ y' := by simp [gμ]
  have g2 : ∀ z, z ≠ μ x' → z ≠ μ y' → gμ μ x' y' z = μ z := by
    intro z h1 h2; simp [gμ, h1, h2]
  have gx : gμ μ x' y' x = μ x := g2 x hl'.symm (ne hx hw)
  have gy : gμ μ x' y' y = y := by rw [g2 y (ne ix' hyC).symm wy.symm, sy]
  have k := g.glue (x := x) (y := y)
    (mem_gD.2 (Or.inr (Or.inr ⟨ne hx hyC', hxx, hxD⟩)))
    (mem_gD.2 (Or.inr (Or.inr ⟨hyy, (ne hx' hyC).symm, hy⟩)))
    (ne hx hyC).symm (by rw [gx]; exact (ne ix hyC).symm) a
  set μ2 := gμ (gμ μ x' y') x y with hμ2
  have k1 : μ2 (μ x) = y := by simp [hμ2, gμ, hl'.symm, ne hx hw, (ne ix' hyC).symm, wy.symm, sy]
  have gen : ∀ z, z ≠ μ x → z ≠ y → μ2 z = gμ μ x' y' z := by
    intro z h1 h2
    change (if z = gμ μ x' y' x then gμ μ x' y' y else if z = gμ μ x' y' y then gμ μ x' y' x else
      gμ μ x' y' z) = _
    rw [gx, gy]; simp [h1, h2]
  have k2 : μ2 (μ x') = μ y' := by rw [gen _ hμ.symm (ne ix' hyC), g1]
  let C2 : Finset I := {z ∈ C | (z = μ x' ∨ z ≠ x') ∧ (z = μ x ∨ z ≠ x)}
  have m2 : ∀ z, z ∈ C2 ↔ z ∈ C ∧ (z = μ x' ∨ z ≠ x') ∧ (z = μ x ∨ z ≠ x) := by simp [C2]
  have memk : ∀ z, z ∈ gD (gD D μ x' y') (gμ μ x' y') x y ↔ z = μ x ∨ z = y ∨
      z ≠ y ∧ z ≠ x ∧ (z = μ x' ∨ z = μ y' ∨ z ≠ y' ∧ z ≠ x' ∧ z ∈ D) := by
    intro z; rw [mem_gD, mem_gD, gx, gy]
  have r := k.two _ (C := C2) le_rfl ?_ (fun a ha b hb => cl a ((m2 a).1 ha).1 b ((m2 b).1 hb).1)
    (μ x) ((m2 _).2 ⟨ix, Or.inr hl, Or.inl rfl⟩) (μ x') ((m2 _).2 ⟨ix', Or.inl rfl, Or.inr hl'⟩)
    hμ (by rw [k1, m2]; exact fun h => hyC h.1) (by rw [k2, m2]; exact fun h => hw h.1) ?_
  · have e : gD (gD D μ x' y') (gμ μ x' y') x y \ C2 = E := by
      ext z
      rw [mem_sdiff, memk, m2, hE]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h1 with h1 | h1 | ⟨h1, h3, h4 | h4 | ⟨h4, h5, h6⟩⟩
        · subst h1; exact absurd ⟨ix, Or.inr hl, Or.inl rfl⟩ h2
        · subst h1; exact ⟨hy, hyC, Or.inr hyy⟩
        · subst h4; exact absurd ⟨ix', Or.inl rfl, Or.inr hl'⟩ h2
        · subst h4; exact ⟨h.mem y' hy', hw, Or.inl rfl⟩
        · exact ⟨h6, fun h7 => h2 ⟨h7, Or.inr h5, Or.inr h3⟩, Or.inr h4⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, fun h => h2 h.1⟩
        by_cases h4 : z = y
        · exact Or.inr (Or.inl h4)
        · refine Or.inr (Or.inr ⟨h4, (ne hx h2).symm, ?_⟩)
          rcases h3 with h3 | h3
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr ⟨h3, (ne hx' h2).symm, h1⟩)
    rw [e] at r
    refine r.congr fun z hz => ?_
    obtain ⟨h1, h2, h3⟩ := (hE z).1 hz
    change _ = if z = μ2 (μ x) then μ2 (μ x') else if z = μ2 (μ x') then μ2 (μ x) else μ2 z
    rw [k1, k2]
    by_cases h4 : z = y
    · simp [h4]
    by_cases h5 : z = μ y'
    · simp [h5]
    simp only [h4, h5, ite_false]
    rw [gen z (ne ix h2).symm h4, g2 z (ne ix' h2).symm h5]
  · intro z hz
    obtain ⟨h1, h2, h3⟩ := (m2 z).1 hz
    rw [memk]
    rcases h3 with h3 | h3
    · exact Or.inl h3
    · refine Or.inr (Or.inr ⟨ne h1 hyC, h3, ?_⟩)
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inr ⟨ne h1 hyC', h2, hCD h1⟩)
  · intro z hz h3 h4
    obtain ⟨h1, h5, h6⟩ := (m2 z).1 hz
    rw [gen z h3 (ne h1 hyC), g2 z h4 (ne h1 hw), m2]
    exact ⟨inn z h1, Or.inr fun e => h4 (by rw [← e, iD z (hCD h1)]),
      Or.inr fun e => h3 (by rw [← e, iD z (hCD h1)])⟩

end pair

section choice

variable {s : ℕ}

/-- At most two elements are pairwise linked. -/
lemma linked_le_two {N : Fin s → Fin s → Prop} (fn : ∀ a b c, N a b → N a c → b = c)
    {Φ : Finset (Fin s)} (al : ∀ a ∈ Φ, ∀ b ∈ Φ, a ≠ b → N a b) : #Φ ≤ 2 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩ := two_lt_card.1 (not_le.1 hc)
  exact h3 (fn a b c (al a ha b hb h1) (al a ha c hc h2))

/-- The choice of the two columns. `Φ` are the free columns of the next clique, `T` those with a path
to a later clique, `Φ'` the free columns of the clique after it. -/
lemma choose_columns (hs : 3 ≤ s) {N : Fin s → Fin s → Prop} (fn : ∀ a b c, N a b → N a c → b = c)
    {Φ T B : Finset (Fin s)} (hΦ : 2 ≤ #Φ) (hT : Disjoint T Φ) (par : Even (#Φᶜ + #T))
    (hB : B = univ ∨ ∃ h, B = univ.erase h ∧ Even s)
    (al : ∀ a ∈ Φ, a ∈ B → ∀ b ∈ Φ, b ∈ B → a ≠ b → N a b) :
    (T = ∅ → Even s) ∧ ∀ Φ' : Finset (Fin s), ∃ a ∈ Φ, a ∈ B ∧ ∃ x, x ∉ Φ ∧ x ∈ B ∧ ¬ N a x ∧
      (2 ≤ #Φ' → ∀ q, (if x ∈ T then insert a (T.erase x) else T) = {q} →
        ∃ c ∈ Φ', c ≠ x ∧ c ≠ q) := by
  have cc : #Φ + #Φᶜ = s := by rw [card_add_card_compl, Fintype.card_fin]
  have al' : ∀ a ∈ Φ ∩ B, ∀ b ∈ Φ ∩ B, a ≠ b → N a b := fun a ha b hb =>
    al a (mem_inter.1 ha).1 (mem_inter.1 ha).2 b (mem_inter.1 hb).1 (mem_inter.1 hb).2
  have le2 := linked_le_two fn al'
  have TΦ : ∀ q ∈ T, q ∉ Φ := fun q h1 h2 => disjoint_left.1 hT h1 h2
  constructor
  · rintro rfl
    rcases hB with rfl | ⟨h, rfl, he⟩
    · rw [inter_univ] at le2
      have : #Φ = 2 := by omega
      rw [this] at cc; rw [card_empty, add_zero] at par
      rw [← cc]; exact (even_two).add par
    · exact he
  intro Φ'
  by_cases one : ∃ q, T = {q}
  · obtain ⟨q, rfl⟩ := one
    have hq := TΦ q (mem_singleton_self q)
    have key : q ∈ B ∧ 1 < #(Φ ∩ B) := by
      rcases hB with rfl | ⟨h, rfl, he⟩
      · rw [inter_univ]; exact ⟨mem_univ _, by omega⟩
      · have h3 : 3 ≤ #Φ := by
          rw [card_singleton] at par
          rcases (by omega : #Φ = 2 ∨ 3 ≤ #Φ) with h2 | h2
          · obtain ⟨k, hk⟩ := par; obtain ⟨l, hl⟩ := he; omega
          · exact h2
        have hh : h ∈ Φ := by
          by_contra hh
          have : Φ ∩ univ.erase h = Φ := inter_eq_left.2 fun x hx =>
            mem_erase.2 ⟨fun e => hh (e ▸ hx), mem_univ _⟩
          rw [this] at le2; omega
        have : Φ ∩ univ.erase h = Φ.erase h := by ext x; simp [and_comm]
        rw [this, card_erase_of_mem hh]
        exact ⟨mem_erase.2 ⟨fun e => hq (e ▸ hh), mem_univ _⟩, by omega⟩
    obtain ⟨qB, h2⟩ := key
    obtain ⟨u, hu, u', hu', huu⟩ := one_lt_card.1 h2
    have nq : ∀ a ∈ Φ ∩ B, ∀ b ∈ Φ ∩ B, a ≠ b → ¬ N a q := fun a ha b hb hab hn => by
      have := fn a b q (al' a ha b hb hab) hn
      exact hq (this ▸ (mem_inter.1 hb).1)
    have es : ∀ a q', (if q ∈ ({q} : Finset (Fin s)) then insert a (({q} : Finset (Fin s)).erase q) else {q})
        = {q'} → q' = a := by
      intro a q' h; simp at h; exact h.symm
    by_cases h3 : ∃ c ∈ Φ', c ≠ q ∧ c ≠ u
    · refine ⟨u, (mem_inter.1 hu).1, (mem_inter.1 hu).2, q, hq, qB, nq u hu u' hu' huu, ?_⟩
      intro _ q' h4; rw [es u q' h4]; exact h3
    · refine ⟨u', (mem_inter.1 hu').1, (mem_inter.1 hu').2, q, hq, qB, nq u' hu' u hu huu.symm, ?_⟩
      intro h5 q' h4; rw [es u' q' h4]
      push Not at h3
      obtain ⟨c, hc, hcq⟩ := exists_mem_ne (by omega : 1 < #Φ') q
      have := h3 c hc hcq
      subst this
      exact ⟨c, hc, hcq, huu⟩
  · have fin : ∀ a ∈ Φ, ∀ x q, (if x ∈ T then insert a (T.erase x) else T) = {q} → False := by
      intro a ha x q h
      split_ifs at h with h1
      · have h2 : #(insert a (T.erase x)) = 1 := by rw [h]; simp
        rw [card_insert_of_notMem (fun h3 => TΦ a (erase_subset _ _ h3) ha), card_erase_of_mem h1] at h2
        have := card_pos.2 ⟨x, h1⟩
        exact one (card_eq_one.1 (by omega))
      · exact one ⟨q, h⟩
    suffices h : ∃ a ∈ Φ, a ∈ B ∧ ∃ x, x ∉ Φ ∧ x ∈ B ∧ ¬ N a x by
      obtain ⟨a, ha, haB, x, hx, hxB, hn⟩ := h
      exact ⟨a, ha, haB, x, hx, hxB, hn, fun _ q h => (fin a ha x q h).elim⟩
    by_cases h2 : 1 < #(Φ ∩ B)
    · obtain ⟨u, hu, u', hu', huu⟩ := one_lt_card.1 h2
      have hx : ∃ x, x ∉ Φ ∧ x ∈ B := by
        rcases hB with rfl | ⟨h, rfl, he⟩
        · rw [inter_univ] at le2
          obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #Φᶜ)
          exact ⟨x, mem_compl.1 hx, mem_univ _⟩
        · have s4 : 4 ≤ s := by obtain ⟨k, hk⟩ := he; omega
          by_cases hh : h ∈ Φ
          · have : Φ ∩ univ.erase h = Φ.erase h := by ext x; simp [and_comm]
            rw [this, card_erase_of_mem hh] at le2
            obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #Φᶜ)
            exact ⟨x, mem_compl.1 hx, mem_erase.2 ⟨fun e => mem_compl.1 hx (e ▸ hh), mem_univ _⟩⟩
          · have : Φ ∩ univ.erase h = Φ := inter_eq_left.2 fun x hx =>
              mem_erase.2 ⟨fun e => hh (e ▸ hx), mem_univ _⟩
            rw [this] at le2
            obtain ⟨x, hx, hxh⟩ := exists_mem_ne (by omega : 1 < #Φᶜ) h
            exact ⟨x, mem_compl.1 hx, mem_erase.2 ⟨hxh, mem_univ _⟩⟩
      obtain ⟨x, hx, hxB⟩ := hx
      refine ⟨u, (mem_inter.1 hu).1, (mem_inter.1 hu).2, x, hx, hxB, fun hn => hx ?_⟩
      have := fn u u' x (al' u hu u' hu' huu) hn
      exact this ▸ (mem_inter.1 hu').1
    · rcases hB with rfl | ⟨h, rfl, he⟩
      · rw [inter_univ] at h2; omega
      have s4 : 4 ≤ s := by obtain ⟨k, hk⟩ := he; omega
      have hh : h ∈ Φ := by
        by_contra hh
        have : Φ ∩ univ.erase h = Φ := inter_eq_left.2 fun x hx =>
          mem_erase.2 ⟨fun e => hh (e ▸ hx), mem_univ _⟩
        rw [this] at h2; omega
      have e1 : Φ ∩ univ.erase h = Φ.erase h := by ext x; simp [and_comm]
      rw [e1, card_erase_of_mem hh] at h2
      obtain ⟨u, hu, huh⟩ := exists_mem_ne (by omega : 1 < #Φ) h
      obtain ⟨x, hx, x', hx', hxx⟩ := one_lt_card.1 (by omega : 1 < #Φᶜ)
      have inB : ∀ x ∈ Φᶜ, x ∈ univ.erase h := fun x hx =>
        mem_erase.2 ⟨fun e => mem_compl.1 hx (e ▸ hh), mem_univ _⟩
      refine ⟨u, hu, mem_erase.2 ⟨huh, mem_univ _⟩, ?_⟩
      by_cases hn : N u x
      · exact ⟨x', mem_compl.1 hx', inB x' hx', fun h => hxx (fn u x x' hn h)⟩
      · exact ⟨x, mem_compl.1 hx, inB x hx, hn⟩

end choice

/-- The involution `μ` has no fixed point on `A`, so `A` has an even number of elements. -/
lemma even_of_inv {I : Type} (A : Finset I) (μ : I → I) (h1 : ∀ x ∈ A, μ x ∈ A)
    (h2 : ∀ x ∈ A, μ (μ x) = x) (h3 : ∀ x ∈ A, μ x ≠ x) : Even #A := by
  have : ∑ x ∈ A, (1 : ZMod 2) = 0 :=
    sum_involution (fun x _ => μ x) (fun _ _ => by decide) (fun x hx _ => h3 x hx) h1 h2
  rw [sum_const, nsmul_eq_mul, mul_one] at this
  exact (ZMod.natCast_eq_zero_iff_even).1 this

section stack

variable {V : Type} [Fintype V] {Γ : SimpleGraph V} {s m : ℕ} {v : ℕ × Fin s → V}

/-- What has to hold when column `h` of the lowest clique is already used up. -/
def Hole (m i : ℕ) (B : Finset (Fin s)) (μ : ℕ × Fin s → ℕ × Fin s) : Prop :=
  B = univ ∨ ∃ h, B = univ.erase h ∧ ((∀ c ∈ B, (μ (i, c)).1 = i) → Even s) ∧
    (i + 1 < m → ∀ q ∈ B, (μ (i, q)).1 ≠ i → (∀ c ∈ B, c ≠ q → (μ (i, c)).1 = i) →
      ∃ c, c ≠ h ∧ c ≠ q ∧ μ (i + 1, c) = (i + 1, c))

theorem stack_ind (hs : 3 ≤ s) (h3 : 3 ≤ Fintype.card V)
    (cl : ∀ i, i < m → ∀ c c', c ≠ c' → Γ.Adj (v (i, c)) (v (i, c')))
    (ru : ∀ i, i + 1 < m → ∀ c, Γ.Adj (v (i, c)) (v (i + 1, c))) :
    ∀ (n i : ℕ) (B : Finset (Fin s)) (D : Finset (ℕ × Fin s)) (μ : ℕ × Fin s → ℕ × Fin s),
      i + n + 1 = m → (∀ z, z ∈ D ↔ (z.1 = i ∧ z.2 ∈ B) ∨ (i < z.1 ∧ z.1 < m)) → R Γ v D μ →
      (∀ j, i < j → j < m → 2 ≤ #{c | μ (j, c) = (j, c)}) → Hole m i B μ → Γ.IsHamiltonian := by
  intro n
  induction n with
  | zero =>
    intro i B D μ hm hD h _ hole
    have low : ∀ z ∈ D, z.1 = i := by
      intro z hz; rcases (hD z).1 hz with h1 | h1
      · exact h1.1
      · omega
    refine h.close' h3 ?_ ?_
    · rintro ⟨a, c⟩ hx ⟨b, c'⟩ hy hxy
      obtain rfl : a = i := low _ hx
      obtain rfl : b = a := low _ hy
      exact cl b (by omega) c c' fun e => hxy (by rw [e])
    · have h1 : 2 ≤ #B := by
        rcases hole with rfl | ⟨h, rfl, _⟩
        · rw [card_univ, Fintype.card_fin]; omega
        · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
      refine h1.trans (card_le_card_of_injOn (fun c => (i, c)) ?_ ?_)
      · intro c hc; exact (hD _).2 (Or.inl ⟨rfl, hc⟩)
      · intro a _ b _ e; exact (Prod.ext_iff.1 e).2
  | succ n ih =>
    intro i B D μ hm hD h two hole
    have iD := h.inv
    let C : Finset (ℕ × Fin s) := {z ∈ D | z.1 = i}
    have mC : ∀ z, z ∈ C ↔ z.1 = i ∧ z.2 ∈ B := by
      intro z; simp only [C, mem_filter, hD]; constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · omega
      · intro h1; exact ⟨Or.inl h1, h1.1⟩
    have hCD : C ⊆ D := filter_subset _ _
    have mC' : ∀ z ∈ D, z ∉ C ↔ z.1 ≠ i := by intro z hz; simp [C, hz]
    have clC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Γ.Adj (v x) (v y) := by
      rintro ⟨a, c⟩ hx ⟨b, c'⟩ hy hxy
      obtain rfl : a = i := ((mC _).1 hx).1
      obtain rfl : b = a := ((mC _).1 hy).1
      exact cl b (by omega) c c' fun e => hxy (by rw [e])
    have up : ∀ c, (i + 1, c) ∈ D := fun c => (hD _).2 (Or.inr ⟨by simp, by simp; omega⟩)
    have upC : ∀ c, (i + 1, c) ∉ C := fun c => (mC' _ (up c)).2 (by simp)
    have lo : ∀ c, (i, c) ∈ C ↔ c ∈ B := fun c => by rw [mC]; simp
    have hDC : ∀ z, z ∈ D \ C ↔ (z.1 = i + 1 ∧ z.2 ∈ (univ : Finset (Fin s))) ∨
        (i + 1 < z.1 ∧ z.1 < m) := by
      intro z
      rw [mem_sdiff, hD, mC]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 h2
        · rcases (by omega : z.1 = i + 1 ∨ i + 1 < z.1) with h3 | h3
          · exact Or.inl ⟨h3, mem_univ _⟩
          · exact Or.inr ⟨h3, h1.2⟩
      · rintro (h1 | h1)
        · exact ⟨Or.inr ⟨by omega, by omega⟩, fun h2 => by omega⟩
        · exact ⟨Or.inr ⟨by omega, h1.2⟩, fun h2 => by omega⟩
    have next : ∀ μ', R Γ v (D \ C) μ' → (∀ z : ℕ × Fin s, i + 1 < z.1 → μ z = z → μ' z = z) →
        Γ.IsHamiltonian := by
      intro μ' r k
      refine ih (i + 1) univ (D \ C) μ' (by omega) hDC r ?_ (Or.inl rfl)
      intro j h1 h2
      refine (two j (by omega) h2).trans (card_le_card ?_)
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      exact k _ h1 hc
    have notC : ∀ z : ℕ × Fin s, i + 1 < z.1 → z ∉ C := fun z hz h1 => by
      have := ((mC z).1 h1).1; omega
    have hB : B = univ ∨ ∃ h, B = univ.erase h := by
      rcases hole with h | ⟨h, e, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, e⟩
    have hΦ := two (i + 1) (by omega) (by omega)
    by_cases inn : ∀ x ∈ C, μ x ∈ C
    swap
    · push Not at inn
      obtain ⟨q, hq, oq⟩ := inn
      by_cases ev : Even #{x ∈ C | μ x ∉ C}
      · obtain ⟨μ', r, k⟩ := R.even _ le_rfl h hCD clC (by convert ev) ⟨q, hq, oq⟩
        exact next μ' (by convert r) fun z hz => k z (notC z hz)
      · have pick : ∃ c ∈ B, μ (i + 1, c) = (i + 1, c) ∧ ∃ t ∈ C, μ t ∉ C ∧ t ≠ (i, c) := by
          by_cases more : ∃ q' ∈ C, μ q' ∉ C ∧ q' ≠ q
          · obtain ⟨q', hq', oq', hne⟩ := more
            have : ∃ c ∈ B, μ (i + 1, c) = (i + 1, c) := by
              rcases hB with rfl | ⟨h, rfl⟩
              · obtain ⟨c, hc⟩ := card_pos.1 (by omega : 0 < #{c | μ (i + 1, c) = (i + 1, c)})
                exact ⟨c, mem_univ _, by simpa using hc⟩
              · obtain ⟨c, hc, hch⟩ := exists_mem_ne (by omega : 1 < #{c | μ (i + 1, c) = (i + 1, c)}) h
                exact ⟨c, by simp [hch], by simpa using hc⟩
            obtain ⟨c, hc, hc'⟩ := this
            refine ⟨c, hc, hc', ?_⟩
            by_cases e : q = (i, c)
            · exact ⟨q', hq', oq', e ▸ hne⟩
            · exact ⟨q, hq, oq, e⟩
          · push Not at more
            obtain ⟨q1, q2⟩ := q
            obtain ⟨rfl, hqB⟩ : q1 = i ∧ q2 ∈ B := (mC _).1 hq
            have : ∃ c ∈ B, c ≠ q2 ∧ μ (q1 + 1, c) = (q1 + 1, c) := by
              rcases hole with rfl | ⟨h', rfl, _, h2⟩
              · obtain ⟨c, hc, hch⟩ := exists_mem_ne (by omega : 1 < #{c | μ (q1 + 1, c) = (q1 + 1, c)}) q2
                exact ⟨c, mem_univ _, hch, by simpa using hc⟩
              · obtain ⟨c, c1, c2, c3⟩ := h2 (by omega) q2 hqB ((mC' _ (h.mem _ (hCD hq))).1 oq) (by
                  intro c hc hne
                  by_contra hcon
                  have h4 := (lo c).2 hc
                  have := more (q1, c) h4 ((mC' _ (h.mem _ (hCD h4))).2 hcon)
                  exact hne (Prod.ext_iff.1 this).2)
                exact ⟨c, by simp [c1], c2, c3⟩
            obtain ⟨c, hc, hne, hc'⟩ := this
            exact ⟨c, hc, hc', (q1, q2), hq, oq, fun e => hne (Prod.ext_iff.1 e).2.symm⟩
        obtain ⟨c, hc, hc', ht⟩ := pick
        obtain ⟨μ', r, k⟩ := h.rung hCD clC ((lo c).2 hc) (up c) (upC c) hc' (ru i (by omega) c)
          (by convert ev) ht
        exact next μ' (by convert r) fun z hz => k z (notC z hz) fun e => by rw [e] at hz; simp at hz
    -- No path leads out of the lowest clique.
    let Φ : Finset (Fin s) := {c | μ (i + 1, c) = (i + 1, c)}
    have mΦ : ∀ c, c ∈ Φ ↔ μ (i + 1, c) = (i + 1, c) := fun c => by simp [Φ]
    by_cases al : ∀ a ∈ Φ, a ∈ B → ∀ b ∈ Φ, b ∈ B → a ≠ b → μ (i, a) = (i, b)
    swap
    · push Not at al
      obtain ⟨a, ha, haB, b, hb, hbB, hab, hn⟩ := al
      rw [mΦ] at ha hb
      have r := h.pair (E := D \ C) hCD clC inn ((lo a).2 haB) ((lo b).2 hbB) (up a) (up b) (upC a) (upC b)
        ha (fun e => hab (Prod.ext_iff.1 e).2) hn (fun e => hab (Prod.ext_iff.1 e).2)
        (ru i (by omega) a) (ru i (by omega) b) (by
          intro z; rw [mem_sdiff, hb]
          exact ⟨fun h => ⟨h.1, h.2, Classical.em _⟩, fun h => ⟨h.1, h.2.1⟩⟩)
      refine next _ r fun z hz e => ?_
      have z1 : z ≠ (i + 1, a) := fun e => by rw [e] at hz; simp at hz
      have z2 : z ≠ (i + 1, b) := fun e => by rw [e] at hz; simp at hz
      simp only [hb, z1, z2, ite_false]; exact e
    let T : Finset (Fin s) := {c | (μ (i + 1, c)).1 ≠ i + 1}
    have mT : ∀ c, c ∈ T ↔ (μ (i + 1, c)).1 ≠ i + 1 := fun c => by simp [T]
    have TΦ : Disjoint T Φ := by
      rw [disjoint_left]; intro c h1 h2
      rw [mT] at h1; rw [mΦ] at h2; rw [h2] at h1; exact h1 rfl
    have par : Even (#Φᶜ + #T) := by
      have sub : T ⊆ Φᶜ := fun c hc => mem_compl.2 (disjoint_left.1 TΦ hc)
      have e : #(Φᶜ \ T) + #T = #Φᶜ := card_sdiff_add_card_eq_card sub
      have : Even #(Φᶜ \ T) := by
        have mem : ∀ c ∈ Φᶜ \ T, (i + 1, (μ (i + 1, c)).2) = μ (i + 1, c) := by
          intro c hc
          have := (mem_sdiff.1 hc).2
          rw [mT, not_not] at this
          exact Prod.ext this.symm rfl
        refine even_of_inv _ (fun c => (μ (i + 1, c)).2) ?_ ?_ ?_
        · intro c hc
          have h1 := mem c hc
          rw [mem_sdiff, mem_compl, mΦ, mT, h1, iD _ (up c)]
          refine ⟨fun e => ?_, by simp⟩
          exact (mem_compl.1 (mem_sdiff.1 hc).1) ((mΦ c).2 e.symm)
        · intro c hc
          change (μ (i + 1, (μ (i + 1, c)).2)).2 = c
          rw [mem c hc, iD _ (up c)]
        · intro c hc e
          have h1 := mem c hc
          have e' : (μ (i + 1, c)).2 = c := e
          rw [e'] at h1
          exact (mem_compl.1 (mem_sdiff.1 hc).1) ((mΦ c).2 h1.symm)
      obtain ⟨k, hk⟩ := this
      exact ⟨k + #T, by omega⟩
    have hB' : B = univ ∨ ∃ h, B = univ.erase h ∧ Even s := by
      rcases hole with h1 | ⟨h', e, h1, _⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h', e, h1 fun c hc => ((mC _).1 (inn _ ((lo c).2 hc))).1⟩
    obtain ⟨ev, ch⟩ := choose_columns hs (N := fun a b => μ (i, a) = (i, b))
      (fun a b c h1 h2 => (Prod.ext_iff.1 (h1.symm.trans h2)).2) hΦ TΦ par hB' al
    obtain ⟨a, ha, haB, x, hx, hxB, hn, good⟩ := ch {c | μ (i + 2, c) = (i + 2, c)}
    rw [mΦ] at ha
    have hax : a ≠ x := fun e => hx ((mΦ x).2 (e ▸ ha))
    have nx : μ (i + 1, x) ≠ (i + 1, x) := fun e => hx ((mΦ x).2 e)
    have na : μ (i + 1, x) ≠ (i + 1, a) := fun e => hax (by
      have := iD _ (up x); rw [e, ha] at this; exact (Prod.ext_iff.1 this).2)
    let E : Finset (ℕ × Fin s) := (D \ C).erase (i + 1, x)
    have hE : ∀ z, z ∈ E ↔ (z.1 = i + 1 ∧ z.2 ∈ univ.erase x) ∨ (i + 1 < z.1 ∧ z.1 < m) := by
      intro z
      simp only [E]
      rw [mem_erase, hDC, mem_erase]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨h2.1, fun e => h1 (Prod.ext h2.1 e), mem_univ _⟩
        · exact Or.inr h2
      · rintro (h2 | h2)
        · exact ⟨fun e => h2.2.1 (by rw [e]), Or.inl ⟨h2.1, mem_univ _⟩⟩
        · exact ⟨fun e => by rw [e] at h2; simp at h2, Or.inr h2⟩
    have r := h.pair (E := E) hCD clC inn ((lo a).2 haB) ((lo x).2 hxB) (up a) (up x) (upC a) (upC x)
      ha (fun e => hax (Prod.ext_iff.1 e).2) hn (fun e => hax (Prod.ext_iff.1 e).2)
      (ru i (by omega) a) (ru i (by omega) x) (by
        intro z; simp only [E, mem_erase, mem_sdiff]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, Or.inr h1⟩
        · rintro ⟨h1, h2, h3 | h3⟩
          · exact ⟨h3 ▸ nx, h1, h2⟩
          · exact ⟨h3, h1, h2⟩)
    set μ' : ℕ × Fin s → ℕ × Fin s := fun z => if z = (i + 1, a) then μ (i + 1, x) else
      if z = μ (i + 1, x) then (i + 1, a) else μ z with hμ'
    have keep : ∀ z : ℕ × Fin s, i + 1 < z.1 → μ z = z → μ' z = z := by
      intro z hz e
      have z1 : z ≠ (i + 1, a) := fun e => by rw [e] at hz; simp at hz
      have z2 : z ≠ μ (i + 1, x) := fun e' => by
        have : z = (i + 1, x) := by rw [← e, e', iD _ (up x)]
        rw [this] at hz; simp at hz
      simp only [hμ', z1, z2, ite_false]; exact e
    have T' : ∀ c, c ≠ x → ((μ' (i + 1, c)).1 ≠ i + 1 ↔ c ∈ if x ∈ T then insert a (T.erase x) else T) := by
      intro c hcx
      by_cases hca : c = a
      · subst hca
        have : μ' (i + 1, c) = μ (i + 1, x) := by simp [hμ']
        rw [this]
        split_ifs with h1
        · simp [(mT x).1 h1]
        · have h2 : c ∉ T := disjoint_right.1 TΦ ((mΦ c).2 ha)
          rw [mT] at h1; simp [h2]; simpa using h1
      have c1 : (i + 1, c) ≠ (i + 1, a) := fun e => hca (Prod.ext_iff.1 e).2
      by_cases c2 : (i + 1, c) = μ (i + 1, x)
      · have : μ' (i + 1, c) = (i + 1, a) := by simp only [hμ', c1, ite_false]; rw [ite_eq_left c2]
        rw [this]
        have h1 : x ∉ T := by rw [mT, ← c2]; simp
        have h2 : c ∉ T := by rw [mT, c2, iD _ (up x)]; simp
        simp [h1, h2]
      · have : μ' (i + 1, c) = μ (i + 1, c) := by simp only [hμ', c1, c2, ite_false]
        rw [this, ← mT]
        split_ifs with h1
        · simp [hca, hcx]
        · rfl
    refine ih (i + 1) (univ.erase x) E μ' (by omega) hE (by convert r) ?_ (Or.inr ⟨x, rfl, ?_, ?_⟩)
    · intro j h1 h2
      refine (two j (by omega) h2).trans (card_le_card ?_)
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      exact keep _ h1 hc
    · intro hall
      refine ev ?_
      by_contra hne
      obtain ⟨c, hc⟩ := ne_empty_iff_nonempty.1 hne
      by_cases h1 : x ∈ T
      · have := (T' a hax).2 (by simp [h1])
        exact this (hall a (by simp [hax]))
      · have hcx : c ≠ x := fun e => h1 (e ▸ hc)
        exact (T' c hcx).2 (by simpa [h1] using hc) (hall c (by simp [hcx]))
    · intro hlt q hq oq all
      have hqx : q ≠ x := (mem_erase.1 hq).1
      obtain ⟨c, c1, c2, c3⟩ := good (two (i + 2) (by omega) (by omega)) q (by
        ext c
        rw [mem_singleton]
        constructor
        · intro hc
          have hcx : c ≠ x := by
            rintro rfl
            split_ifs at hc with h1
            · rw [mem_insert] at hc
              rcases hc with hc | hc
              · exact hax hc.symm
              · simp at hc
            · exact h1 hc
          by_contra hcq
          exact (T' c hcx).2 hc (all c (by simp [hcx]) hcq)
        · rintro rfl; exact (T' c hqx).1 oq)
      exact ⟨c, c2, c3, keep _ (by simp) (by simpa using c1)⟩

end stack

end CB
