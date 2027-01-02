import CB.Stack

/-!
# Cutting a Hamilton cycle into pieces

`Γ'` has a Hamilton cycle. `S` is a set of vertices, each with at most one neighbour outside `S`.
Cut the cycle at its edges inside `S`. The pieces are paths whose ends are the vertices of `S`.
-/

open Finset Classical UniformPaths

namespace CB

variable {V : Type} {Γ Γ' : SimpleGraph V}

/-- Every vertex is a piece. -/
lemma R.start [Fintype V] : R Γ (id : V → V) univ id :=
  ⟨fun x => [x], by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

lemma R.build (S : Finset V) (hΓ : ∀ a b, Γ'.Adj a b → (a ∈ S ∧ b ∈ S) ∨ Γ.Adj a b)
    (one : ∀ x ∈ S, ∀ w w', w ∉ S → w' ∉ S → Γ'.Adj x w → Γ'.Adj x w' → w = w') :
    ∀ (l l' : List V) (a : V) (D : Finset V) (μ : V → V), (l' ++ a :: l).Nodup →
      (a :: l).IsChain Γ'.Adj → R Γ (id : V → V) D μ → (∀ z ∈ l, z ∈ D ∧ μ z = z) → a ∈ D → S ⊆ D →
      (∀ z ∈ D, z ∈ S ∨ z = a ∨ z ∈ l) → (a ∉ S → μ a ≠ a) →
      (∀ z ∈ S, μ z ≠ z → ∃ w, w ∉ S ∧ Γ'.Adj z w) →
      (a ∈ S → μ a ≠ a → ∃ w ∈ l', w ∉ S ∧ Γ'.Adj a w) → (∀ b, (a :: l).getLast? = some b → b ∈ S) →
      ∃ μ', R Γ (id : V → V) S μ' ∧ ∀ z ∈ S, μ' z ≠ z → ∃ w, w ∉ S ∧ Γ'.Adj z w := by
  intro l
  induction l with
  | nil =>
    intro l' a D μ _ _ h _ _ hSD hD _ h5 _ hl
    have haS : a ∈ S := hl a (by simp)
    have : D = S := by
      refine subset_antisymm (fun z hz => ?_) hSD
      rcases hD z hz with h1 | rfl | h1
      · exact h1
      · exact haS
      · simp at h1
    subst this
    exact ⟨μ, h, h5⟩
  | cons b l ih =>
    intro l' a D μ nd ch h hl ha hSD hD h4 h5 h6 hla
    have nd' : ((l' ++ [a]) ++ b :: l).Nodup := by simpa using nd
    have hb := hl b (by simp)
    rw [List.isChain_cons_cons] at ch
    have hla' : ∀ c, (b :: l).getLast? = some c → c ∈ S := by
      intro c hc; exact hla c (by rw [List.getLast?_cons_cons]; exact hc)
    have nd2 := List.nodup_append.1 nd
    have hab : b ≠ a := by
      rintro rfl; have := nd2.2.1; simp at this
    have nal : a ∉ l := by have := nd2.2.1; simp at this; tauto
    have nbl : b ∉ l := by have := nd2.2.1; simp at this; tauto
    by_cases hS : a ∈ S ∧ b ∈ S
    · refine ih (l' ++ [a]) b D μ nd' ch.2 h (fun z hz => hl z (by simp [hz])) hb.1 hSD ?_
        (fun h => absurd hS.2 h) h5 (fun _ h => absurd hb.2 h) hla'
      intro z hz
      rcases hD z hz with h1 | rfl | h1
      · exact Or.inl h1
      · exact Or.inl hS.1
      · exact Or.inr (by simpa using h1)
    have adj : Γ.Adj a b := (hΓ a b ch.1).resolve_left hS
    have hbμ : b ≠ μ a := by
      intro e; apply hab; rw [← h.inv a ha, ← e, hb.2]
    have g := h.glue ha hb.1 hab hbμ adj
    have sa : a ∈ S → μ a = a := by
      intro haS
      by_contra hne
      obtain ⟨w, hw, hwS, hw'⟩ := h6 haS hne
      have hbS : b ∉ S := fun h => hS ⟨haS, h⟩
      have := one a haS w b hwS hbS hw' ch.1
      exact nd2.2.2 w hw b (by simp) this
    have mb : gμ μ a b b = μ a := by simp [gμ, hbμ, hb.2]
    have ma : gμ μ a b (μ a) = b := by simp [gμ, hb.2]
    have mo : ∀ z, z ≠ μ a → z ≠ b → gμ μ a b z = μ z := by
      intro z h1 h2; simp [gμ, h1, h2, hb.2]
    refine ih (l' ++ [a]) b _ _ nd' ch.2 g ?_ (mem_gD.2 (Or.inr (Or.inl hb.2.symm))) ?_ ?_ ?_ ?_ ?_ hla'
    · intro z hz
      have h1 := hl z (by simp [hz])
      have z1 : z ≠ b := fun e => nbl (e ▸ hz)
      have z2 : z ≠ a := fun e => nal (e ▸ hz)
      have z3 : z ≠ μ a := by
        intro e; apply z2; rw [← h.inv a ha, ← e, h1.2]
      exact ⟨mem_gD.2 (Or.inr (Or.inr ⟨z1, z2, h1.1⟩)), by rw [mo z z3 z1]; exact h1.2⟩
    · intro z hz
      rw [mem_gD, hb.2]
      by_cases z1 : z = b
      · exact Or.inr (Or.inl z1)
      by_cases z2 : z = a
      · left; rw [z2, sa (z2 ▸ hz)]
      · exact Or.inr (Or.inr ⟨z1, z2, hSD hz⟩)
    · intro z hz
      rw [mem_gD, hb.2] at hz
      have key : z ∈ D → z ≠ a → z ∈ S ∨ z = b ∨ z ∈ l := by
        intro h1 h2
        rcases hD z h1 with h3 | h3 | h3
        · exact Or.inl h3
        · exact absurd h3 h2
        · exact Or.inr (by simpa using h3)
      rcases hz with rfl | rfl | ⟨h1, h2, h3⟩
      · by_cases h1 : μ a = a
        · left; rw [h1]; by_contra h2; exact h4 h2 h1
        · exact key (h.mem a ha) h1
      · exact Or.inr (Or.inl rfl)
      · exact key h3 h2
    · intro _; rw [mb]; exact hbμ.symm
    · intro z hz hne
      by_cases z1 : z = μ a
      · by_cases h1 : μ a = a
        · rw [h1] at z1; subst z1
          exact ⟨b, fun h => hS ⟨hz, h⟩, ch.1⟩
        · refine h5 z hz ?_
          rw [z1, h.inv a ha]; exact fun e => h1 e.symm
      by_cases z2 : z = b
      · subst z2
        exact ⟨a, fun h => hS ⟨h, hz⟩, ch.1.symm⟩
      · rw [mo z z1 z2] at hne; exact h5 z hz hne
    · intro hbS _
      exact ⟨a, by simp, fun h => hS ⟨h, hbS⟩, ch.1.symm⟩

/-- **Cutting.** -/
lemma R.cut [Fintype V] (h3 : 3 ≤ Fintype.card V) (ham : Γ'.IsHamiltonian) (S : Finset V)
    (hne : S.Nonempty) (hΓ : ∀ a b, Γ'.Adj a b → (a ∈ S ∧ b ∈ S) ∨ Γ.Adj a b)
    (one : ∀ x ∈ S, ∀ w w', w ∉ S → w' ∉ S → Γ'.Adj x w → Γ'.Adj x w' → w = w') :
    ∃ μ, R Γ (id : V → V) S μ ∧ ∀ z ∈ S, μ z ≠ z → ∃ w, w ∉ S ∧ Γ'.Adj z w := by
  obtain ⟨x, hx⟩ := hne
  have hl : ∃ (a : V) (l : List V), (a :: l).Nodup ∧ (a :: l).IsChain Γ'.Adj ∧ (∀ v, v ∈ a :: l) ∧
      a ∈ S ∧ ∀ b, (a :: l).getLast? = some b → b ∈ S := by
    have main : ∀ p : Γ'.Walk x x, p.IsHamiltonianCycle → p.snd ∈ S → ∃ (a : V) (l : List V),
        (a :: l).Nodup ∧ (a :: l).IsChain Γ'.Adj ∧ (∀ v, v ∈ a :: l) ∧
        a ∈ S ∧ ∀ b, (a :: l).getLast? = some b → b ∈ S := by
      intro p hp hy
      have hlen := hp.length_eq
      cases p with
      | nil => simp at hlen; omega
      | @cons _ y _ e q =>
        have nd : q.support.Nodup := by
          have := hp.isCycle.support_nodup; simpa using this
        have cov : ∀ v, v ∈ q.support := by
          intro v
          have := hp.mem_support v
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at this
          rcases this with rfl | h
          · exact q.end_mem_support
          · exact h
        have hy' : y ∈ S := by simpa using hy
        have e1 : q.support = y :: q.support.tail := by cases q <;> rfl
        refine ⟨y, q.support.tail, e1 ▸ nd, e1 ▸ q.isChain_adj_support, fun v => e1 ▸ cov v, hy', ?_⟩
        intro b hb
        rw [← e1, List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support] at hb
        simp at hb; exact hb ▸ hx
    obtain ⟨a, p, hp⟩ := ham (by omega)
    obtain ⟨p, hp⟩ : ∃ p : Γ'.Walk x x, p.IsHamiltonianCycle :=
      ⟨p.rotate x (hp.mem_support x), hp.rotate _⟩
    by_cases h1 : p.snd ∈ S
    · exact main p hp h1
    by_cases h2 : p.reverse.snd ∈ S
    · exact main _ hp.reverse h2
    have nn := hp.isCycle.not_nil
    have nn' := hp.reverse.isCycle.not_nil
    have := one x hx _ _ h1 h2 (p.adj_snd nn) (p.reverse.adj_snd nn')
    rw [SimpleGraph.Walk.snd_reverse] at this
    exact absurd this hp.isCycle.snd_ne_penultimate
  obtain ⟨a, l, h1, h2, h4, h5, h6⟩ := hl
  refine R.build S hΓ one l [] a univ id (by simpa using h1) h2 R.start (by simp) (mem_univ _)
    (subset_univ _) (fun z _ => Or.inr (by simpa using h4 z)) (fun h => absurd h5 h)
    (fun z _ h => absurd rfl h) (fun _ h => absurd rfl h) h6

end CB
