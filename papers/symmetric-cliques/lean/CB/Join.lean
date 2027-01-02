import CB.Trail

/-!
# The joining theorem

`G` is connected, `H` is a spanning subgraph, and the symmetries of both are transitive on the
vertices. The components of `H` have `h` vertices and `12 g ≤ h`. If every component of `H` can be
covered by paths with prescribed ends, for at most `(h / g + 1) / 2` paths, then `G` has a Hamilton
cycle.
-/

open Finset Classical Submodule UniformPaths

namespace CB

lemma sum_le_one_of_unique {α : Type*} (l : List α) (f : α → ℕ) (hf : ∀ a ∈ l, f a ≤ 1)
    (h : l.Pairwise fun a b => f a = 0 ∨ f b = 0) : (l.map f).sum ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.sum_cons]
    by_cases ha : f a = 0
    · rw [ha, zero_add]; exact ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)) h.2
    · have : (l.map f).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro x hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact (h.1 b hb).resolve_left ha
      rw [this]; exact hf a (by simp)

/-- No label is used twice by the ends of a list of edges that do not meet. -/
lemma label_once {V E X Q : Type*} (π : V → Q) (x y : E → V) (lab : V → X) (F : V → Prop) (q : Q)
    (z : X) (key : ∀ v, π v = q → F v → lab v = z) (hlab : ∀ e, lab (x e) ≠ lab (y e))
    (l : List (E × Bool)) (nd : (l.map Prod.fst).Nodup)
    (meet : ∀ d ∈ l, ∀ d' ∈ l, Meet (fun e => lab (x e)) (fun e => lab (y e)) d.1 d'.1 →
      d.1 = d'.1) :
    (l.map fun d => (if π (x d.1) = q then (if F (x d.1) then 1 else 0) else 0) +
      if π (y d.1) = q then (if F (y d.1) then 1 else 0) else 0).sum ≤ 1 := by
  have val : ∀ v, (if π v = q then (if F v then 1 else 0) else 0) ≤ if lab v = z then 1 else 0 := by
    intro v
    by_cases h1 : π v = q
    · by_cases h2 : F v
      · simp [h1, h2, key v h1 h2]
      · simp [h2]
    · simp [h1]
  refine (List.sum_le_sum fun d _ => add_le_add (val (x d.1)) (val (y d.1))).trans ?_
  refine sum_le_one_of_unique l _ ?_ ?_
  · intro d _
    have := hlab d.1
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) this
    all_goals simp
  · have h2 : l.Pairwise fun d d' => d.1 ≠ d'.1 := by
      have := nd; unfold List.Nodup at this; rwa [List.pairwise_map] at this
    refine List.Pairwise.imp_of_mem ?_ h2
    intro d d' hd hd' hne
    have h3 : ¬ Meet (fun e => lab (x e)) (fun e => lab (y e)) d.1 d'.1 :=
      fun hm => hne (meet d hd d' hd' hm)
    unfold Meet at h3
    simp only [not_or] at h3
    obtain ⟨n1, n2, n3, n4⟩ := h3
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2⟩ := hcon
    have d1 : lab (x d.1) = z ∨ lab (y d.1) = z := by
      by_contra hc; push Not at hc; exact c1 (by simp [hc.1, hc.2])
    have d2 : lab (x d'.1) = z ∨ lab (y d'.1) = z := by
      by_contra hc; push Not at hc; exact c2 (by simp [hc.1, hc.2])
    rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2
    · exact n1 (d1.trans d2.symm)
    · exact n2 (d1.trans d2.symm)
    · exact n3 (d1.trans d2.symm)
    · exact n4 (d1.trans d2.symm)

/-- **Joining.** -/
theorem join {V : Type} [Fintype V] (G H : SimpleGraph V) (hG : G.Connected) (hHG : H ≤ G)
    (trans : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y) (h g : ℕ) (hg0 : 0 < g) (big : 12 * g ≤ h)
    (hh : ∀ x, #{y | H.Reachable x y} = h)
    (paths : ∀ (q : H.ConnectedComponent) (ι : Type) [Fintype ι] [Nonempty ι]
      (s e : ι → {v // H.connectedComponentMk v = q}), Function.Injective s →
      Function.Injective e → (∀ i j, s i ≠ e j) → 2 * Fintype.card ι ≤ h / g + 1 →
      ∃ P, Covers (H.comap (Subtype.val : {v // H.connectedComponentMk v = q} → V)) s e P) :
    G.IsHamiltonian := by
  have hne : Nonempty V := hG.nonempty
  obtain ⟨a⟩ := hne
  let π : V → H.ConnectedComponent := H.connectedComponentMk
  have hπ : ∀ x y, π x = π y ↔ H.Reachable x y := fun x y => SimpleGraph.ConnectedComponent.eq
  have h3 : 3 ≤ Fintype.card V := by
    have : h ≤ Fintype.card V := by rw [← hh a]; exact card_le_univ _
    omega
  have hpiece : ∀ q : H.ConnectedComponent, #{v | π v = q} ≤ h := by
    intro q
    obtain ⟨x, rfl⟩ := q.exists_rep
    rw [← hh x]
    refine card_le_card fun y hy => ?_
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact ((hπ _ _).1 hy).symm
  have hab : ∃ b, H.Adj a b := by
    by_contra hcon
    push Not at hcon
    have : ({y | H.Reachable a y} : Finset V) ⊆ {a} := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      obtain ⟨p⟩ := hy
      cases p with
      | nil => simp
      | cons e _ => exact absurd e (hcon _)
    have := card_le_card this
    rw [hh a, card_singleton] at this; omega
  obtain ⟨b, hab⟩ := hab
  by_cases hone : ∀ x y, π x = π y
  · refine assemble π 1 one_pos (fun _ => π a) (fun _ => a) (fun _ => b) H hHG h3 ?_ ?_ ?_ ?_ rfl
      ?_ ?_
    · intro j _; exact ⟨rfl, hone _ _, hHG hab⟩
    · intro i j hi hj _; omega
    · intro i j hi hj _; omega
    · intro i j _ _; exact hab.ne
    · intro v; exact ⟨0, one_pos, hone _ _⟩
    · intro q ι _ _ s e hs he hse hcard _
      refine paths q ι s e hs he hse ?_
      have h1 : Fintype.card ι ≤ 1 := hcard.trans ((card_filter_le _ _).trans (by simp))
      have : 12 ≤ h / g := (Nat.le_div_iff_mul_le hg0).2 big
      omega
  obtain ⟨lab, lab1, lab2, lab3⟩ := labels_exist π h g hg0 hpiece
  have : Nonempty V := ⟨a⟩
  obtain ⟨l, l1, l2, l3, l4⟩ := trail (X := H.ConnectedComponent × ℕ) hG trans lab h g hh
    (fun z => by convert lab2 z) big (π a)
  have hl : l ≠ [] := by
    rintro rfl
    apply hone
    intro x y
    have h1 := l4 (π x); have h2 := l4 (π y)
    simp at h1 h2; rw [h1, h2]
  have hlab : ∀ e : Out G H, lab e.1.1 ≠ lab e.1.2 := by
    intro e he
    have := congrArg Prod.fst he
    rw [lab1, lab1] at this
    exact e.2.2 ((hπ _ _).1 this)
  refine assemble_trail π (fun e : Out G H => e.1.1) (fun e => e.1.2) lab (fun e => e.2.1) hlab H
    hHG h3 (h / g + 1) l (π a) hl l1 l2 l3 ?_ ?_ ?_
  · intro w
    rcases l4 (π w) with h' | h'
    · rw [h']
      cases l with
      | nil => exact absurd rfl hl
      | cons d l => exact ⟨d, by simp, l1.1⟩
    · exact h'
  · intro q
    refine ⟨(range (h / g + 1)).image fun j => (q, j), card_image_le.trans (by simp), ?_⟩
    intro w hw
    refine mem_image.2 ⟨(lab w).2, mem_range.2 (lab3 w), ?_⟩
    rw [← hw, ← lab1 w]
  · intro q ι _ _ s e hs he hse _ hsum
    refine paths q ι s e hs he hse ?_
    have one : ∀ j, ∑ i, (if (lab (s i)).2 = j then 1 else 0) +
        ∑ i, (if (lab (e i)).2 = j then 1 else 0) ≤ 1 := by
      intro j
      rw [hsum fun v => if (lab v).2 = j then 1 else 0]
      convert label_once π (fun e : Out G H => e.1.1) (fun e => e.1.2) lab (fun v => (lab v).2 = j) q
        (q, j) (fun v h1 h2 => by rw [← h1, ← h2, ← lab1 v]) hlab l l2 l3
    have tot := sum_le_sum fun j (_ : j ∈ range (h / g + 1)) => one j
    rw [sum_add_distrib, sum_comm, sum_comm (s := range (h / g + 1)) (t := univ)] at tot
    have e1 : ∀ v, ∑ j ∈ range (h / g + 1), (if (lab v).2 = j then 1 else 0) = 1 := fun v => by
      rw [sum_ite_eq]; simp only [mem_range, lab3 v, ite_true]
    simp only [e1, sum_const, card_univ, card_range, smul_eq_mul, mul_one] at tot
    omega

end CB
