import HamExp.Connect

/-! Small combinatorial tools for the final assembly. -/
open Finset
namespace HamExp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- disjoint sets can be given separate values by one function -/
lemma exists_val {K α : Type*} [Nonempty α] (S : K → Finset V) (hS : ∀ k k', k ≠ k' → Disjoint (S k) (S k'))
    (val : K → V → α) : ∃ h : V → α, ∀ k, ∀ v ∈ S k, h v = val k v := by
  classical
  refine ⟨fun v => if hv : ∃ k, v ∈ S k then val hv.choose v else Classical.arbitrary α, ?_⟩
  intro k v hv
  have h : ∃ k, v ∈ S k := ⟨k, hv⟩
  have : h.choose = k := by
    by_contra hne
    exact Finset.disjoint_left.1 (hS _ _ hne) h.choose_spec hv
  simp only [h, dite_true, this]

/-- combine matchings between disjoint sets into one map -/
lemma combine {K : Type*} [Fintype K] (S T : K → Finset V)
    (hS : ∀ k k', k ≠ k' → Disjoint (S k) (S k')) (hT : ∀ k k', k ≠ k' → Disjoint (T k) (T k'))
    (hc : ∀ k, (S k).card = (T k).card)
    (hm : ∀ k, ∃ f : V → V, Set.InjOn f (S k) ∧ ∀ x ∈ S k, f x ∈ T k ∧ G.Adj x (f x)) :
    ∃ f : V → V, (∀ k, ∀ x ∈ S k, f x ∈ T k ∧ G.Adj x (f x)) ∧ Set.InjOn f (univ.biUnion S : Finset V) ∧
      (univ.biUnion S).image f = univ.biUnion T := by
  classical
  choose F h1 h2 using hm
  by_cases hV : Nonempty V
  swap
  · refine ⟨id, fun k x => absurd ⟨x⟩ hV, fun x => absurd ⟨x⟩ hV, ?_⟩
    ext x; exact absurd ⟨x⟩ hV
  obtain ⟨f, hf⟩ := exists_val S hS F
  have hfT : ∀ k, ∀ x ∈ S k, f x ∈ T k ∧ G.Adj x (f x) := fun k x hx => hf k x hx ▸ h2 k x hx
  have hinj : Set.InjOn f (univ.biUnion S : Finset V) := by
    intro x hx y hy hxy
    obtain ⟨k, _, hx⟩ := mem_biUnion.1 (mem_coe.1 hx)
    obtain ⟨k', _, hy⟩ := mem_biUnion.1 (mem_coe.1 hy)
    have : k = k' := by
      by_contra hne
      exact Finset.disjoint_left.1 (hT _ _ hne) (hfT k x hx).1 (hxy ▸ (hfT k' y hy).1)
    subst this
    rw [hf k x hx, hf k y hy] at hxy
    exact h1 k hx hy hxy
  refine ⟨f, hfT, hinj, ?_⟩
  refine eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨k, _, hx⟩ := mem_biUnion.1 hx
    exact mem_biUnion.2 ⟨k, mem_univ _, (hfT k x hx).1⟩
  · rw [card_image_of_injOn hinj, card_biUnion fun k _ k' _ => hS k k', card_biUnion fun k _ k' _ => hT k k']
    exact le_of_eq (sum_congr rfl fun k _ => (hc k).symm)

/-- **Filling bins.** A set coloured so that every odd colour class has at least `e` elements can be
cut into sets of prescribed sizes at most `e`, each meeting at most three consecutive colours. -/
theorem bins (Q : Finset V) (col : V → ℕ) (e F : ℕ)
    (hcol : ∀ v ∈ Q, col v ≤ 2 * F) (hfull : ∀ j < F, e ≤ (Q.filter fun v => col v = 2 * j + 1).card)
    {T : ℕ} (cap : Fin T → ℕ) (hcap : ∀ i, cap i ≤ e) (hsum : ∑ i, cap i = Q.card) :
    ∃ E : Fin T → Finset V, (∀ i, (E i).card = cap i) ∧ (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
      univ.biUnion E = Q ∧ ∀ i, ∃ a, ∀ v ∈ E i, a ≤ col v ∧ col v ≤ a + 2 := by
  classical
  -- an enumeration of `Q` with nondecreasing colour
  obtain ⟨l, hl⟩ : ∃ l : Fin Q.card ≃ Q, Monotone fun i => col (l i).1 := by
    let l0 : Fin Q.card ≃ Q := Q.equivFin.symm
    let σ := Tuple.sort fun i => col (l0 i).1
    exact ⟨σ.trans l0, Tuple.monotone_sort fun i => col (l0 i).1⟩
  let φ : (Σ i : Fin T, Fin (cap i)) ≃ Q := (finSigmaFinEquiv.trans (finCongr hsum)).trans l
  let E : Fin T → Finset V := fun i => univ.image fun k : Fin (cap i) => (φ ⟨i, k⟩).1
  have hφ : ∀ x y, (φ x).1 = (φ y).1 → x = y := fun x y h => φ.injective (Subtype.ext h)
  have pos : ∀ x, φ x = l (finCongr hsum (finSigmaFinEquiv x)) := fun _ => rfl
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro k k' h
    have := hφ _ _ h
    simpa using this
  · intro i j hij
    rw [Finset.disjoint_left]; intro v hv hv'
    obtain ⟨k, _, rfl⟩ := mem_image.1 hv
    obtain ⟨k', _, h⟩ := mem_image.1 hv'
    exact hij (congrArg Sigma.fst (hφ _ _ h)).symm
  · ext v
    simp only [mem_biUnion, mem_univ, true_and, E, mem_image]
    constructor
    · rintro ⟨i, k, rfl⟩; exact (φ _).2
    · intro hv
      obtain ⟨x, hx⟩ := φ.surjective ⟨v, hv⟩
      exact ⟨x.1, x.2, by rw [show (⟨x.1, x.2⟩ : Σ i : Fin T, Fin (cap i)) = x from rfl, hx]⟩
  · intro i
    have key : ∀ k k' : Fin (cap i), col (φ ⟨i, k'⟩).1 ≤ col (φ ⟨i, k⟩).1 + 2 := by
      intro k k'
      by_contra hcon
      push Not at hcon
      set P := finCongr hsum (finSigmaFinEquiv ⟨i, k⟩) with hP
      set P' := finCongr hsum (finSigmaFinEquiv ⟨i, k'⟩) with hP'
      rw [pos, pos, ← hP, ← hP'] at hcon
      have hk' := hcol _ (l P').2
      obtain ⟨j, hj1, hj2⟩ : ∃ j, col (l P).1 < 2 * j + 1 ∧ 2 * j + 1 < col (l P').1 :=
        ⟨(col (l P).1 + 1) / 2, by omega, by omega⟩
      have hjF : j < F := by omega
      have h1 := hfull j hjF
      have h2 : (Q.filter fun v => col v = 2 * j + 1) ⊆ (Ioo P P').image fun q => (l q).1 := by
        intro v hv
        obtain ⟨hv, hvc⟩ := mem_filter.1 hv
        refine mem_image.2 ⟨l.symm ⟨v, hv⟩, ?_, by simp⟩
        rw [mem_Ioo]
        constructor
        · by_contra h; push Not at h
          have := hl h; simp at this; omega
        · by_contra h; push Not at h
          have := hl h; simp at this; omega
      have h3 := (card_le_card h2).trans card_image_le
      rw [Fin.card_Ioo] at h3
      have e1 : P.1 = (finSigmaFinEquiv ⟨i, k⟩).1 := rfl
      have e2 : P'.1 = (finSigmaFinEquiv ⟨i, k'⟩).1 := rfl
      rw [finSigmaFinEquiv_apply] at e1 e2
      have := k.2; have := k'.2; have := hcap i
      simp only at e1 e2
      omega
    by_cases h0 : (E i).Nonempty
    · obtain ⟨v, hv, hmin⟩ := exists_min_image (E i) col h0
      refine ⟨col v, fun w hw => ⟨hmin w hw, ?_⟩⟩
      obtain ⟨k, _, rfl⟩ := mem_image.1 hv
      obtain ⟨k', _, rfl⟩ := mem_image.1 hw
      exact key k k'
    · exact ⟨0, fun w hw => absurd ⟨w, hw⟩ h0⟩

/-- balance of a path in a bipartite graph -/
lemma walk_balance (σ : V → ℤ) {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (hσ : ∀ u ∈ p.support, ∀ v ∈ p.support, G.Adj u v → σ u = - σ v) :
    2 * ∑ v ∈ p.support.toFinset, σ v = σ x + σ y := by
  induction p with
  | nil => simp [two_mul]
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have h1 := ih hp.1 (fun a ha b hb => hσ a (by simp [ha]) b (by simp [hb]))
    rw [SimpleGraph.Walk.support_cons, List.toFinset_cons, sum_insert (by simpa using hp.2)]
    have h2 := hσ u (by simp) v (by simp) h
    linarith

lemma Jn_balance {ι : Type*} {a b : ι → V} {i : ι} {s : Finset V} (h : Jn G a b i s) (σ : V → ℤ)
    (hσ : ∀ u v, (u ∈ s ∨ u = a i ∨ u = b i) → (v ∈ s ∨ v = a i ∨ v = b i) → G.Adj u v → σ u = - σ v) :
    2 * ∑ v ∈ s, σ v = - (σ (a i) + σ (b i)) := by
  obtain ⟨x, y, hax, hyb, p, hp, rfl⟩ := h
  have hx : x ∈ p.support.toFinset := by simp
  have hy : y ∈ p.support.toFinset := by simp
  rw [walk_balance σ p hp (fun u hu v hv => hσ u v (Or.inl (by simpa using hu)) (Or.inl (by simpa using hv)))]
  have h1 := hσ _ _ (Or.inr (Or.inl rfl)) (Or.inl hx) hax
  have h2 := hσ _ _ (Or.inl hy) (Or.inr (Or.inr rfl)) hyb
  linarith

/-- an even cycle from an edge and a path -/
lemma exists_cycle_index {ι : Type*} {u v : ι → V} {i : ι} {s : Finset V} (h : Jn G u v i s)
    (huv : G.Adj (v i) (u i)) (hu : u i ∉ s) (hv : v i ∉ s) {r : ℕ} (hr : s.card + 2 = 2 * r) :
    ∃ c : ℕ → V, (∀ a < 2 * r, ∀ b < 2 * r, c a = c b → a = b) ∧
      (∀ a < 2 * r, ∀ b < 2 * r, (b = a + 1 ∨ (a = 2 * r - 1 ∧ b = 0)) → G.Adj (c a) (c b)) ∧
      (∀ w, (∃ a < 2 * r, w = c a) ↔ w = u i ∨ w = v i ∨ w ∈ s) := by
  obtain ⟨x, y, hax, hyb, p, hp, rfl⟩ := h
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
  rw [← hlen] at hr
  let c : ℕ → V := fun a => if a = 0 then u i else if a = 2 * r - 1 then v i else p.getVert (a - 1)
  have c0 : c 0 = u i := by simp [c]
  have c1 : c (2 * r - 1) = v i := by simp only [c]; rw [ite_eq_right (by omega)]; simp
  have c2 : ∀ a, 0 < a → a < 2 * r - 1 → c a = p.getVert (a - 1) := by
    intro a h1 h2; simp only [c]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have c3 : ∀ a, 0 < a → a < 2 * r - 1 → c a ∈ p.support.toFinset := by
    intro a h1 h2; rw [c2 a h1 h2, List.mem_toFinset]; exact p.getVert_mem_support _
  have cases3 : ∀ a < 2 * r, a = 0 ∨ a = 2 * r - 1 ∨ (0 < a ∧ a < 2 * r - 1) := by intro a ha; omega
  refine ⟨c, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rcases cases3 a ha with rfl | rfl | ⟨h1, h2⟩ <;> rcases cases3 b hb with rfl | rfl | ⟨h3, h4⟩
    · rfl
    · rw [c0, c1] at hab; exact absurd hab huv.symm.ne
    · have := c3 b h3 h4; rw [← hab, c0] at this; exact absurd this hu
    · rw [c0, c1] at hab; exact absurd hab huv.ne
    · rfl
    · have := c3 b h3 h4; rw [← hab, c1] at this; exact absurd this hv
    · have := c3 a h1 h2; rw [hab, c0] at this; exact absurd this hu
    · have := c3 a h1 h2; rw [hab, c1] at this; exact absurd this hv
    · rw [c2 a h1 h2, c2 b h3 h4] at hab
      have := hp.getVert_injOn (by simp; omega) (by simp; omega) hab
      omega
  · intro a ha b hb hab
    rcases hab with rfl | ⟨rfl, rfl⟩
    · by_cases h0 : a = 0
      · subst h0; rw [c0, c2 _ (by omega) (by omega)]; simpa using hax
      · by_cases h1 : a + 1 = 2 * r - 1
        · rw [h1, c1, c2 a (by omega) (by omega), show a - 1 = p.length by omega,
            SimpleGraph.Walk.getVert_length]; exact hyb
        · rw [c2 a (by omega) (by omega), c2 (a+1) (by omega) (by omega),
            show a + 1 - 1 = (a - 1) + 1 by omega]
          exact p.adj_getVert_succ (by omega)
    · rw [c0, c1]; exact huv
  · intro w
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases cases3 a ha with rfl | rfl | ⟨h1, h2⟩
      · exact Or.inl c0
      · exact Or.inr (Or.inl c1)
      · exact Or.inr (Or.inr (c3 a h1 h2))
    · rintro (rfl | rfl | h)
      · exact ⟨0, by omega, c0.symm⟩
      · exact ⟨2 * r - 1, by omega, c1.symm⟩
      · rw [List.mem_toFinset, SimpleGraph.Walk.mem_support_iff_exists_getVert] at h
        obtain ⟨n, hn, hnl⟩ := h
        exact ⟨n + 1, by omega, by rw [c2 _ (by omega) (by omega)]; simp [hn]⟩

end HamExp
