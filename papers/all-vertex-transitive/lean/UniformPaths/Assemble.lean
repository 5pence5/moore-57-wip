import UniformPaths.Trail

/-!
# From a closed tour with disjoint connecting edges to a Hamilton cycle

The map `π` sends each vertex to its piece. The tour visits `B 0, …, B (L-1)`, leaves `B j` at
`x j` and enters `B (j+1)` at `y j`.
-/

open Finset Classical

namespace UniformPaths

variable {V Q : Type} [Fintype V] {G : SimpleGraph V}

lemma assemble (π : V → Q) (L : ℕ) (hLpos : 0 < L) (B : ℕ → Q) (x y : ℕ → V)
    (H : SimpleGraph V) (hHG : H ≤ G) (h3 : 3 ≤ Fintype.card V)
    (h1 : ∀ j, j < L → π (x j) = B j ∧ π (y j) = B (j + 1) ∧ G.Adj (x j) (y j))
    (h2 : ∀ i j, i < L → j < L → x i = x j → i = j)
    (h2' : ∀ i j, i < L → j < L → y i = y j → i = j) (h4 : ∀ i j, i < L → j < L → x i ≠ y j)
    (hBL : B L = B 0) (hcov : ∀ v, ∃ j, j < L ∧ B j = π v)
    (paths : ∀ (q : Q) (ι : Type) [Fintype ι] [Nonempty ι] (s e : ι → {v // π v = q}),
      Function.Injective s → Function.Injective e → (∀ i j, s i ≠ e j) →
      Fintype.card ι ≤ #{j ∈ range L | B j = q} →
      (∀ f : V → ℕ, ∑ i, f (s i) = ∑ j ∈ range L with B (j + 1) = q, f (y j) ∧
        ∑ i, f (e i) = ∑ j ∈ range L with B j = q, f (x j)) →
      ∃ P, Covers (H.comap (Subtype.val : {v // π v = q} → V)) s e P) : G.IsHamiltonian := by
  let pr : ℕ → ℕ := fun j => if j = 0 then L - 1 else j - 1
  have pr_lt : ∀ j, j < L → pr j < L := by intro j hj; simp only [pr]; split_ifs <;> omega
  have pr_inj : ∀ i j, i < L → j < L → pr i = pr j → i = j := by
    intro i j hi hj h; simp only [pr] at h; split_ifs at h <;> omega
  have pr_B : ∀ j, j < L → B (pr j + 1) = B j := by
    intro j hj
    simp only [pr]; split_ifs with h
    · subst h; rw [Nat.sub_add_cancel hLpos, hBL]
    · rw [Nat.sub_add_cancel (by omega)]
  have sB : ∀ j, j < L → π (y (pr j)) = B j := fun j hj => by
    rw [(h1 _ (pr_lt j hj)).2.1, pr_B j hj]
  have hq : ∀ q : Q, ∃ P : {j : Fin L // B j = q} → List {v // π v = q},
      (∃ j, j < L ∧ B j = q) → Covers (H.comap Subtype.val)
        (fun j => ⟨y (pr j.1), (sB _ j.1.2).trans j.2⟩)
        (fun j => ⟨x j.1, (h1 _ j.1.2).1.trans j.2⟩) P := by
    intro q
    by_cases hex : ∃ j, j < L ∧ B j = q
    swap
    · exact ⟨fun _ => [], fun h => absurd h hex⟩
    obtain ⟨j₀, hj₀, e₀⟩ := hex
    have : Nonempty {j : Fin L // B j = q} := ⟨⟨⟨j₀, hj₀⟩, e₀⟩⟩
    have main : ∃ P, Covers (H.comap (Subtype.val : {v // π v = q} → V))
        (fun j : {j : Fin L // B j = q} => ⟨y (pr j.1), (sB _ j.1.2).trans j.2⟩)
        (fun j => ⟨x j.1, (h1 _ j.1.2).1.trans j.2⟩) P := by
      apply paths
      · intro i j h
        have := h2' _ _ (pr_lt _ i.1.2) (pr_lt _ j.1.2) (congrArg Subtype.val h)
        exact Subtype.ext (Fin.ext (pr_inj _ _ i.1.2 j.1.2 this))
      · intro i j h
        exact Subtype.ext (Fin.ext (h2 _ _ i.1.2 j.1.2 (congrArg Subtype.val h)))
      · intro i j h
        exact h4 _ _ j.1.2 (pr_lt _ i.1.2) (congrArg Subtype.val h).symm
      · rw [← card_univ]
        refine card_le_card_of_injOn (fun j => (j.1 : ℕ)) ?_ ?_
        · intro j _
          simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
          exact ⟨j.1.2, j.2⟩
        · intro i _ j _ h; exact Subtype.ext (Fin.ext h)
      · intro f
        constructor
        · refine sum_bij (fun j _ => pr j.1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j _
            exact mem_filter.2 ⟨mem_range.2 (pr_lt _ j.1.2), (pr_B _ j.1.2).trans j.2⟩
          · intro i _ j _ h
            exact Subtype.ext (Fin.ext (pr_inj _ _ i.1.2 j.1.2 h))
          · intro k hk
            obtain ⟨h1, h2⟩ := mem_filter.1 hk
            have h1 := mem_range.1 h1
            by_cases hk1 : k + 1 = L
            · refine ⟨⟨⟨0, hLpos⟩, ?_⟩, mem_univ _, ?_⟩
              · rw [← hBL, ← hk1]; exact h2
              · simp only [pr, ite_true]; omega
            · exact ⟨⟨⟨k + 1, by omega⟩, h2⟩, mem_univ _, by simp [pr]⟩
        · refine sum_bij (fun j _ => j.1.1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j _; exact mem_filter.2 ⟨mem_range.2 j.1.2, j.2⟩
          · intro i _ j _ h; exact Subtype.ext (Fin.ext h)
          · intro k hk
            obtain ⟨h1, h2⟩ := mem_filter.1 hk
            exact ⟨⟨⟨k, mem_range.1 h1⟩, h2⟩, mem_univ _, rfl⟩
    obtain ⟨P, hP⟩ := main
    exact ⟨P, fun _ => hP⟩
  choose P hP using hq
  let PP : ℕ → List V := fun j =>
    if h : j < L then (P (B j) ⟨⟨j, h⟩, rfl⟩).map Subtype.val else []
  have hPP : ∀ j (h : j < L), PP j = (P (B j) ⟨⟨j, h⟩, rfl⟩).map Subtype.val :=
    fun j h => dite_eq_left h
  have hC := fun j (hj : j < L) => hP (B j) ⟨j, hj, rfl⟩
  have hmemP : ∀ j (h : j < L) v, v ∈ PP j → ∃ (q : Q) (e : B j = q) (n : {v // π v = q}),
      n ∈ P q ⟨⟨j, h⟩, e⟩ ∧ n.1 = v := by
    intro j h v hv
    rw [hPP j h, List.mem_map] at hv
    obtain ⟨n, hn, e⟩ := hv
    exact ⟨B j, rfl, n, hn, e⟩
  refine join (G := G) L hLpos (fun j => y (pr j)) x PP h3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [hPP j hj, List.isChain_map]
    exact ((hC j hj).chain _).imp fun a b h => hHG h
  · intro j hj
    rw [hPP j hj, List.head?_map, (hC j hj).head]; simp
  · intro j hj
    rw [hPP j hj, List.getLast?_map, (hC j hj).last]; simp
  · intro j hj
    rw [hPP j hj]
    exact ((hC j hj).nodup _).map Subtype.val_injective
  · intro i j hi hj v hv hv'
    obtain ⟨q, e, n, hn, rfl⟩ := hmemP i hi v hv
    obtain ⟨q', e', n', hn', he⟩ := hmemP j hj _ hv'
    have : q' = q := by rw [← n'.2, he, n.2]
    subst this
    have : n' = n := Subtype.ext he
    subst this
    have := (hP _ ⟨i, hi, e⟩).disj _ _ _ hn hn'
    exact congrArg (fun z => (z.1 : ℕ)) this
  · intro v
    obtain ⟨j₀, hj₀, e₀⟩ := hcov v
    obtain ⟨j, hj⟩ := (hP (π v) ⟨j₀, hj₀, e₀⟩).cover ⟨v, rfl⟩
    obtain ⟨⟨j, hjL⟩, e⟩ := j
    refine ⟨j, hjL, ?_⟩
    rw [hPP j hjL, List.mem_map]
    have gen : ∀ q (e : B j = q) (n : {v // π v = q}), n ∈ P q ⟨⟨j, hjL⟩, e⟩ →
        ∃ n' ∈ P (B j) ⟨⟨j, hjL⟩, rfl⟩, n'.1 = n.1 := by
      rintro q rfl n hn; exact ⟨n, hn, rfl⟩
    exact gen _ e _ hj
  · intro j hj
    have : pr (j + 1) = j := by simp [pr]
    rw [this]; exact (h1 j (by omega)).2.2
  · have : pr 0 = L - 1 := by simp [pr]
    rw [this]; exact (h1 _ (by omega)).2.2

/-- The same, from a closed trail of connecting edges with different labels. -/
lemma assemble_trail {E X : Type*} (π : V → Q) (x y : E → V) (lab : V → X)
    (adj : ∀ e, G.Adj (x e) (y e)) (hxy : ∀ e, lab (x e) ≠ lab (y e))
    (H : SimpleGraph V) (hHG : H ≤ G) (h3 : 3 ≤ Fintype.card V) (K : ℕ)
    (l : List (E × Bool)) (q₀ : Q) (hl : l ≠ [])
    (tr : Tr (fun e => π (x e)) (fun e => π (y e)) q₀ q₀ l) (nd : (l.map Prod.fst).Nodup)
    (meet : ∀ d ∈ l, ∀ d' ∈ l, Meet (fun e => lab (x e)) (fun e => lab (y e)) d.1 d'.1 →
      d.1 = d'.1)
    (cov : ∀ v, ∃ d ∈ l, src (fun e => π (x e)) (fun e => π (y e)) d = π v)
    (hK : ∀ q, ∃ S : Finset X, #S ≤ K ∧ ∀ v, π v = q → lab v ∈ S)
    (paths : ∀ (q : Q) (ι : Type) [Fintype ι] [Nonempty ι] (s e : ι → {v // π v = q}),
      Function.Injective s → Function.Injective e → (∀ i j, s i ≠ e j) → Fintype.card ι ≤ K →
      (∀ f : V → ℕ, ∑ i, f (s i) + ∑ i, f (e i) = (l.map fun d =>
        (if π (x d.1) = q then f (x d.1) else 0) + if π (y d.1) = q then f (y d.1) else 0).sum) →
      ∃ P, Covers (H.comap (Subtype.val : {v // π v = q} → V)) s e P) : G.IsHamiltonian := by
  set L := l.length with hL
  have hLpos : 0 < L := List.length_pos_iff.2 hl
  let d₀ := l[0]
  let d : ℕ → E × Bool := fun j => l.getD j d₀
  have hd : ∀ j (h : j < L), d j = l[j] := fun j h => by simp [d, hL ▸ h]
  have hdm : ∀ j, j < L → d j ∈ l := fun j h => by rw [hd j h]; exact List.getElem_mem _
  let sv : E × Bool → V := fun d => if d.2 then x d.1 else y d.1
  let tv : E × Bool → V := fun d => if d.2 then y d.1 else x d.1
  have hsv : ∀ d, π (sv d) = src (fun e => π (x e)) (fun e => π (y e)) d := by
    rintro ⟨e, _ | _⟩ <;> simp [sv, src]
  have htv : ∀ d, π (tv d) = tgt (fun e => π (x e)) (fun e => π (y e)) d := by
    rintro ⟨e, _ | _⟩ <;> simp [tv, tgt]
  have hnext : ∀ (l : List (E × Bool)) (a b : Q),
      Tr (fun e => π (x e)) (fun e => π (y e)) a b l → ∀ j (h : j + 1 < l.length),
      tgt (fun e => π (x e)) (fun e => π (y e)) (l[j]'(by omega)) =
        src (fun e => π (x e)) (fun e => π (y e)) l[j + 1] := by
    intro l
    induction l with
    | nil => intro a b _ j h; simp at h
    | cons c l ih =>
      intro a b ht j h
      cases j with
      | zero =>
        cases l with
        | nil => simp at h
        | cons c' l => exact ht.2.1.symm
      | succ j => exact ih _ _ ht.2 j (by simpa using h)
  have hlast : ∀ (l : List (E × Bool)) (a b : Q) (h : l ≠ []),
      Tr (fun e => π (x e)) (fun e => π (y e)) a b l →
      tgt (fun e => π (x e)) (fun e => π (y e)) (l[l.length - 1]'(by
        have := List.length_pos_iff.2 h; omega)) = b := by
    intro l
    induction l with
    | nil => intro a b h; exact absurd rfl h
    | cons c l ih =>
      intro a b _ ht
      cases l with
      | nil => exact ht.2
      | cons c' l => exact ih _ _ (by simp) ht.2
  have hfirst : src (fun e => π (x e)) (fun e => π (y e)) (d 0) = q₀ := by
    rw [hd 0 hLpos]
    cases l with
    | nil => exact absurd rfl hl
    | cons c l => exact tr.1
  let B : ℕ → Q := fun j => if j < L then src (fun e => π (x e)) (fun e => π (y e)) (d j) else q₀
  have hB : ∀ j, j < L → B j = π (sv (d j)) := fun j h => by simp only [B, h, ite_true]; rw [hsv]
  have hBs : ∀ j, j < L → B (j + 1) = π (tv (d j)) := by
    intro j h
    rw [htv]
    by_cases h' : j + 1 < L
    · simp only [B, h', ite_true]
      rw [hd _ h', hd _ h]; exact (hnext l _ _ tr j h').symm
    · simp only [B, h', ite_false]
      obtain rfl : j = L - 1 := by omega
      rw [hd _ h]; exact (hlast l _ _ hl tr).symm
  -- a step is determined by any of its labels
  have step : ∀ i j, i < L → j < L → (d i).1 = (d j).1 → i = j := by
    intro i j hi hj h
    rw [hd i hi, hd j hj] at h
    have := (List.nodup_iff_injective_getElem.1 nd)
    have h' := @this ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simpa using h)
    exact congrArg Fin.val h'
  have labs : ∀ i j, i < L → j < L → (lab (sv (d i)) = lab (sv (d j)) ∨
      lab (tv (d i)) = lab (tv (d j)) ∨ lab (sv (d i)) = lab (tv (d j))) → i = j := by
    intro i j hi hj h
    refine step i j hi hj (meet _ (hdm i hi) _ (hdm j hj) ?_)
    simp only [sv, tv] at h
    unfold Meet
    rcases h with h | h | h <;> split_ifs at h <;> simp [h]
  refine assemble π L hLpos B (fun j => sv (d j)) (fun j => tv (d j)) H hHG h3 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j hj
    refine ⟨(hB j hj).symm, (hBs j hj).symm, ?_⟩
    simp only [sv, tv]; split_ifs
    · exact adj _
    · exact (adj _).symm
  · intro i j hi hj h; exact labs i j hi hj (Or.inl (congrArg lab h))
  · intro i j hi hj h; exact labs i j hi hj (Or.inr (Or.inl (congrArg lab h)))
  · intro i j hi hj h
    have e := labs i j hi hj (Or.inr (Or.inr (congrArg lab h)))
    subst e
    have h := congrArg lab h
    simp only [sv, tv] at h
    split_ifs at h
    · exact hxy _ h
    · exact hxy _ h.symm
  · simp only [B, lt_irrefl, ite_false, hLpos, ite_true]; exact hfirst.symm
  · intro v
    obtain ⟨c, hc, e⟩ := cov v
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    refine ⟨j, hj, ?_⟩
    rw [hB j hj, hsv, hd j hj]; exact e
  · intro q ι _ _ s e hs he hse hc hf
    refine paths q ι s e hs he hse (hc.trans ?_) ?_
    swap
    · intro f
      rw [(hf f).1, (hf f).2, sum_filter, sum_filter, ← sum_add_distrib,
        ← Fin.sum_univ_fun_getElem, ← Fin.sum_univ_eq_sum_range
          (fun j => (if B (j + 1) = q then f (tv (d j)) else 0) +
            if B j = q then f (sv (d j)) else 0) L]
      refine sum_congr rfl fun j _ => ?_
      rw [hBs j j.2, hB j j.2, hd j j.2]
      simp only [sv, tv, Fin.getElem_fin]
      split_ifs <;> first | rfl | exact add_comm _ _ | simp_all
    obtain ⟨S, hS, hS'⟩ := hK q
    refine le_trans ?_ hS
    refine card_le_card_of_injOn (fun j => lab (sv (d j))) ?_ ?_
    · intro j hj
      simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hj
      exact hS' _ (by rw [← hB j hj.1]; exact hj.2)
    · intro i hi j hj h
      simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hi hj
      exact labs i j hi.1 hj.1 (Or.inl h)

end UniformPaths
