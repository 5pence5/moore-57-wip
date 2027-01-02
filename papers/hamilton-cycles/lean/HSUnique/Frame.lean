import HSUnique.Basic
/-! # A pentagon with closed pentagrams

`c` is a pentagon, and `E b` (one for each `b : B`) is a pentagram attached to it. Nothing here
depends on the degree. -/
set_option linter.unusedSectionVars false
namespace HSUnique
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

abbrev F := ZMod 5

structure Frame (G : SimpleGraph V) (B : Type*) (c : F → V) (E : B → F → V) : Prop where
  cc : ∀ i, G.Adj (c i) (c (i + 1))
  ec : ∀ b i, G.Adj (E b i) (c i)
  ee : ∀ b i, G.Adj (E b i) (E b (i + 2))
  inj0 : ∀ b b', E b 0 = E b' 0 → b = b'

theorem diff5 : ∀ i j : F, j = i ∨ j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by decide

namespace Frame
variable {B : Type*} {c : F → V} {E : B → F → V} (hG : Moore G k) (h : Frame G B c E)
include hG h

theorem cne {i j : F} (e : c i = c j) : i = j := by
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have a1 := h.cc
  have a2 : ∀ i, G.Adj (c (i + 2)) (c (i + 3)) := fun i => by
    have := h.cc (i + 2); rwa [show i + 2 + 1 = i + 3 by ring] at this
  have a3 : ∀ i, G.Adj (c (i + 3)) (c (i + 4)) := fun i => by
    have := h.cc (i + 3); rwa [show i + 3 + 1 = i + 4 by ring] at this
  have a4 : ∀ i, G.Adj (c (i + 4)) (c i) := fun i => by
    have := h.cc (i + 4)
    rwa [show i + 4 + 1 = i by rw [add_assoc, show (4 + 1 : F) = 0 by decide, add_zero]] at this
  rcases diff5 i j with r | r | r | r | r
  · exact r.symm
  · rw [r] at e; exact (G.irrefl (e ▸ h.cc i)).elim
  · rw [r] at e; exact (G.irrefl (e ▸ h.cc j)).elim
  · rw [r] at e; exact (T (e ▸ a2 i) (a3 i) (a4 i)).elim
  · rw [r] at e; exact (T (e ▸ a2 j) (a3 j) (a4 j)).elim

/-- adjacency inside the pentagon -/
theorem cadj {i j : F} (e : G.Adj (c i) (c j)) : j = i + 1 ∨ i = j + 1 := by
  rcases diff5 i j with r | r | r | r | r
  · rw [r] at e; exact (G.irrefl e).elim
  · exact .inl r
  · exact .inr r
  · rw [r] at e
    have h2 := h.cc (i + 1); rw [show i + 1 + 1 = i + 2 by ring] at h2
    exact (hG.tri (h.cc i) h2 e.symm).elim
  · rw [r] at e
    have h2 := h.cc (j + 1); rw [show j + 1 + 1 = j + 2 by ring] at h2
    exact (hG.tri (h.cc j) h2 e).elim

theorem ee' (b : B) (i : F) : G.Adj (E b (i - 2)) (E b i) := by
  have := h.ee b (i - 2); rwa [sub_add_cancel] at this

theorem e_ne_c (b : B) (i j : F) : E b i ≠ c j := by
  intro e
  have h1 := h.ec b i; rw [e] at h1
  rcases (h.cadj hG h1).symm with r | r
  · have h2 := h.ee b i
    rw [e] at h2
    have h4 := h.cc (i + 1)
    rw [show i + 1 + 1 = i + 2 by ring, ← r] at h4
    exact hG.tri h2 (h.ec b (i + 2)) h4.symm
  · have h2 := h.ee' hG b i
    rw [e] at h2
    have h4 := h.cc (i - 2)
    rw [show i - 2 + 1 = j by rw [r]; ring] at h4
    exact hG.tri h2 h4.symm (h.ec b (i - 2)).symm

/-- A petal is attached at one place only. -/
theorem ec_iff {b : B} {i j : F} (e : G.Adj (E b i) (c j)) : j = i := by
  by_contra hne
  have n : c i ≠ c j := fun e => hne (h.cne hG e).symm
  rcases diff5 i j with r | r | r | r | r
  · exact hne r
  · rw [r] at e; exact hG.tri (h.ec b i) (h.cc i) e.symm
  · rw [r] at e; exact hG.tri e (h.cc j) (by rw [← r]; exact (h.ec b i).symm)
  · have h2 := h.cc (i + 1); rw [show i + 1 + 1 = j by rw [r]; ring] at h2
    exact h.e_ne_c hG b i _ (hG.uniq n (h.ec b i) e (h.cc i).symm h2)
  · have h2 := h.cc (j + 1); rw [show j + 1 + 1 = i by rw [r]; ring] at h2
    exact h.e_ne_c hG b i _ (hG.uniq n (h.ec b i) e h2 (h.cc j).symm)

theorem e_step {b b' : B} {i : F} (e : E b i = E b' i) : E b (i + 2) = E b' (i + 2) :=
  hG.uniq (h.e_ne_c hG b i (i + 2)) (h.ee b i).symm (h.ec b _) (by rw [e]; exact (h.ee b' i).symm)
    (h.ec b' _)

theorem e_inj {b b' : B} {i j : F} (e : E b i = E b' j) : b = b' ∧ i = j := by
  have hij : j = i := h.ec_iff hG (b := b) (by rw [e]; exact h.ec b' j)
  subst hij
  refine ⟨?_, rfl⟩
  have s1 := h.e_step hG e
  have s2 := h.e_step hG s1
  have s3 := h.e_step hG s2
  have s4 := h.e_step hG s3
  have : j = 0 ∨ j + 2 = 0 ∨ j + 2 + 2 = 0 ∨ j + 2 + 2 + 2 = 0 ∨ j + 2 + 2 + 2 + 2 = 0 := by
    clear e s1 s2 s3 s4; revert j; decide
  rcases this with r | r | r | r | r
  · rw [r] at e; exact h.inj0 _ _ e
  · rw [r] at s1; exact h.inj0 _ _ s1
  · rw [r] at s2; exact h.inj0 _ _ s2
  · rw [r] at s3; exact h.inj0 _ _ s3
  · rw [r] at s4; exact h.inj0 _ _ s4

/-- Petals are adjacent only inside a pentagram. -/
theorem eadj {b b' : B} {i j : F} (e : G.Adj (E b i) (E b' j)) :
    b = b' ∧ (j = i + 2 ∨ i = j + 2) := by
  have hn : ∀ {b b' : B} {i : F}, ¬ G.Adj (E b i) (E b' (i + 1)) := fun {b b' i} e => by
    have := hG.uniq (fun e => h.e_ne_c hG b' (i + 1) i e.symm) (h.ec b i) e (h.cc i).symm
      (h.ec b' (i + 1)).symm
    exact h.e_ne_c hG _ _ _ this
  have h2 : ∀ {b b' : B} {i : F}, G.Adj (E b i) (E b' (i + 2)) → b = b' := fun {b b' i} e =>
    (h.e_inj hG (hG.uniq (h.e_ne_c hG b i (i + 2)) (h.ee b i).symm (h.ec b _) e.symm
      (h.ec b' _))).1
  rcases diff5 i j with r | r | r | r | r
  · rw [r] at e; exact (hG.tri e (h.ec b' i) (h.ec b i).symm).elim
  · rw [r] at e; exact (hn e).elim
  · rw [r] at e; exact (hn e.symm).elim
  · rw [r] at e; exact ⟨h2 e, .inl r⟩
  · rw [r] at e; exact ⟨(h2 e.symm).symm, .inr r⟩

/-- A vertex outside the pentagrams has at most one neighbour in each. -/
theorem one {x : V} (hx : ∀ b i, x ≠ E b i) {b : B} {i j : F} (h1 : G.Adj x (E b i))
    (h2 : G.Adj x (E b j)) : i = j := by
  have hi : ∀ i : F, i ≠ i + 1 := by decide
  have hn : ∀ {i}, G.Adj x (E b i) → ¬ G.Adj x (E b (i + 1)) := fun {i} h1 h2 => by
    have a1 := h.ee' hG b i
    have a2 := h.ee b (i + 1)
    rw [show i + 1 + 2 = i - 2 by rw [sub_eq_add_neg, add_assoc]; rfl] at a2
    exact hx _ _ (hG.uniq (fun e => hi i (h.e_inj hG e).2) h1 h2 a1 a2.symm)
  rcases diff5 i j with r | r | r | r | r
  · exact r.symm
  · rw [r] at h2; exact (hn h1 h2).elim
  · rw [r] at h1; exact (hn h2 h1).elim
  · rw [r] at h2; exact (hG.tri h1 (h.ee b i) h2.symm).elim
  · rw [r] at h1; exact (hG.tri h2 (h.ee b j) h1.symm).elim

/-- Adjacent vertices outside the pentagrams are attached to neighbouring places. -/
theorem step {x y : V} (hx : ∀ b i, x ≠ E b i) (hy : ∀ b i, y ≠ E b i) (hxy : G.Adj x y) {b : B} {i j : F}
    (h1 : G.Adj x (E b i)) (h2 : G.Adj y (E b j)) : j = i + 1 ∨ i = j + 1 := by
  have hn : ¬ G.Adj (E b i) (E b j) := fun e =>
    hx b j (hG.uniq (hy b i) hxy h1 h2.symm e.symm)
  rcases diff5 i j with r | r | r | r | r
  · rw [r] at h2; exact (hG.tri h1 h2.symm hxy.symm).elim
  · exact .inl r
  · exact .inr r
  · rw [r] at hn; exact (hn (h.ee b i)).elim
  · rw [r] at hn; exact (hn (h.ee b j).symm).elim

/-- If `x` is attached at the same place of two pentagrams, it is on the pentagon. -/
theorem diag {x : V} {b b' : B} {i : F} (hb : b ≠ b') (h1 : G.Adj x (E b i))
    (h2 : G.Adj x (E b' i)) : x = c i :=
  hG.uniq (fun e => hb (h.e_inj hG e).1) h1 h2 (h.ec b i).symm (h.ec b' i).symm

/-- With `k - 2` pentagrams every petal is on one of them. -/
theorem surj [Fintype B] (hB : Fintype.card B + 2 = k) (i : F) (x : V) (hx : G.Adj x (c i))
    (h1 : x ≠ c (i + 1)) (h2 : x ≠ c (i - 1)) : ∃ b, x = E b i := by
  have hm : G.Adj (c (i - 1)) (c i) := by have := h.cc (i - 1); rwa [sub_add_cancel] at this
  have hne : c (i - 1) ≠ c (i + 1) := fun e =>
    absurd (h.cne hG e) (by clear hx h1 h2 hm e; revert i; decide)
  have hc : (((G.neighborFinset (c i)).erase (c (i + 1))).erase (c (i - 1))).card + 2 = k := by
    have a1 := Finset.card_erase_add_one (s := (G.neighborFinset (c i)).erase (c (i + 1)))
      (a := c (i - 1)) (by simp [hne, hm.symm])
    have a2 := Finset.card_erase_add_one (s := G.neighborFinset (c i)) (a := c (i + 1))
      (by simpa using h.cc i)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hG.regular (c i)] at a2
    omega
  have hs : Finset.univ.image (fun b => E b i) ⊆
      ((G.neighborFinset (c i)).erase (c (i + 1))).erase (c (i - 1)) := by
    intro y hy
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
    simp [h.e_ne_c hG, (h.ec b i).symm]
  have he := Finset.eq_of_subset_of_card_le hs (by
    rw [Finset.card_image_of_injective _ (fun b b' e => (h.e_inj hG e).1), Finset.card_univ]
    omega)
  have : x ∈ Finset.univ.image (fun b => E b i) := by rw [he]; simp [h1, h2, hx.symm]
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 this
  exact ⟨b, hb.symm⟩

/-- Every vertex is on the pentagon, on a pentagram, or far. -/
theorem cases [Fintype B] (hB : Fintype.card B + 2 = k) (x : V) : (∃ i, x = c i) ∨ (∃ b i, x = E b i) ∨ ∀ i, ¬ G.Adj x (c i) := by
  by_cases h1 : ∃ i, G.Adj x (c i)
  · obtain ⟨i, hi⟩ := h1
    by_cases h2 : x = c (i + 1)
    · exact .inl ⟨_, h2⟩
    by_cases h3 : x = c (i - 1)
    · exact .inl ⟨_, h3⟩
    · obtain ⟨b, hb⟩ := h.surj hG hB i x hi h2 h3
      exact .inr (.inl ⟨b, i, hb⟩)
  · exact .inr (.inr (not_exists.1 h1))

end Frame
end HSUnique
