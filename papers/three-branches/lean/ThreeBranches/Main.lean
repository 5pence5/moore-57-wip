/-
Three branches of a Moore graph (public paper 12).

Main results: `three_branches_iff`: a three-branch partial graph of degree `k ≥ 3` exists if and only
if `k = 3` or `k ≥ 7`. `no_branches`: for degrees 4, 5, 6 there is none with three or more branches.
-/
import ThreeBranches.Join

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Three

/-- The array on 6 symbols: three branches of the Hoffman-Singleton graph. -/
theorem has_4 : Has 4 := by
  refine ⟨Fin 24, inferInstance, Sum.elim ![.inl 3, .inl 2, .inl 1, .inl 0] fun b => .inr !b,
    ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3],
    ![.inr false, .inl 0, .inl 1, .inl 3, .inl 2, .inr true, .inr false, .inl 1,
      .inl 2, .inr true, .inl 3, .inl 0, .inl 3, .inr false, .inl 2, .inl 0,
      .inr true, .inl 1, .inr true, .inl 1, .inr false, .inl 3, .inl 0, .inl 2],
    ![.inl 0, .inr false, .inr true, .inl 2, .inl 3, .inl 1, .inl 1, .inr false,
      .inl 0, .inl 3, .inr true, .inl 2, .inl 1, .inl 2, .inr false, .inr true,
      .inl 0, .inl 3, .inl 2, .inl 0, .inl 3, .inr false, .inl 1, .inr true],
    ![.inl 1, .inl 2, .inl 3, .inr false, .inr true, .inl 0, .inl 3, .inl 0,
      .inr false, .inl 1, .inl 2, .inr true, .inr true, .inl 0, .inl 3, .inl 1,
      .inl 2, .inr false, .inl 3, .inr true, .inl 2, .inl 1, .inr false, .inl 0],
    by decide, by decide +kernel, fun b => rfl, by decide +kernel, ?_⟩
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### Graphs -/

/-- Exactly one path of length one or two between two different vertices. -/
def OnePath {V : Type} (G : SimpleGraph V) (u v : V) : Prop :=
  (G.Adj u v ∧ ∀ w, ¬(G.Adj u w ∧ G.Adj w v)) ∨ (¬G.Adj u v ∧ ∃! w, G.Adj u w ∧ G.Adj w v)

/-- The leaves are `B × S` (branch, leaf), and `ch` says which branches are chosen. Two branches, one
of them chosen, are joined by a perfect matching, chosen branches have no edges inside, and two
leaves in different chosen branches have exactly one path of length one or two. Nothing is asked of
edges that touch no chosen branch. -/
structure IsPartial {B S : Type} (ch : B → Prop) (G : SimpleGraph (B × S)) : Prop where
  inside : ∀ i, ch i → ∀ x y, ¬G.Adj (i, x) (i, y)
  matching : ∀ i j, i ≠ j → ch i ∨ ch j → ∀ x, ∃! y, G.Adj (i, x) (j, y)
  path : ∀ i j, i ≠ j → ch i → ch j → ∀ x y, OnePath G (i, x) (j, y)

/-- A partial graph of degree `k` with `t` chosen branches. -/
def HasBranches (t k : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin k × Fin (k - 1)), IsPartial (fun i : Fin k => (i : ℕ) < t) G

theorem HasBranches.mono {t u k : ℕ} (h : t ≤ u) (H : HasBranches u k) : HasBranches t k := by
  obtain ⟨G, a, b, c⟩ := H
  exact ⟨G, fun i hi => a i (by omega), fun i j hij h' => b i j hij (by omega),
    fun i j hij hi hj => c i j hij (by omega) (by omega)⟩

theorem IsPartial.transport {B S B' S' : Type} {ch : B → Prop} {G : SimpleGraph (B × S)}
    (h : IsPartial ch G) (e : B' ≃ B) (f : S' ≃ S) :
    IsPartial (fun i => ch (e i)) (G.comap (Equiv.prodCongr e f)) where
  inside := fun i hi x y => h.inside _ hi _ _
  matching := fun i j hij hc x => by
    obtain ⟨y, h1, h2⟩ := h.matching (e i) (e j) (fun t => hij (e.injective t)) hc (f x)
    refine ⟨f.symm y, by simpa using h1, fun z hz => ?_⟩
    rw [← h2 (f z) hz, Equiv.symm_apply_apply]
  path := fun i j hij hi hj x y => by
    rcases h.path (e i) (e j) (fun t => hij (e.injective t)) hi hj (f x) (f y) with
      ⟨h1, h2⟩ | ⟨h1, w, h2, h3⟩
    · exact .inl ⟨h1, fun w => h2 _⟩
    · refine .inr ⟨h1, (Equiv.prodCongr e f).symm w, ?_, fun z hz => ?_⟩
      · simp only [SimpleGraph.comap_adj]
        rw [Equiv.apply_symm_apply]; exact h2
      · rw [← h3 _ hz, Equiv.symm_apply_apply]

/-! ### From arrays to graphs -/

theorem graph_of_array (g : ℕ) (h : Has g) : HasBranches 3 (g + 3) := by
  classical
  obtain ⟨I, _, σ, c, x, y, z, cI, σi, -, σf, h⟩ := h
  let S := Fin g ⊕ Bool
  have cS : Fintype.card S = g + 2 := by simp [S]
  rw [Fintype.card_fin] at cI
  let T : Fin 3 → I → S := ![x, y, z]
  have cT : ∀ r, Function.Bijective fun i => (c i, T r i) := by
    intro r
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · fin_cases r
      exacts [h.cx, h.cy, h.cz]
    · rw [cI, Fintype.card_prod, Fintype.card_fin, cS]
  have av : ∀ r r', r < r' → ∀ i, T r' i ≠ T r i ∧ T r' i ≠ σ (T r i) := by
    intro r r' hr
    fin_cases r <;> fin_cases r' <;> first | (exact absurd hr (by decide)) | skip
    exacts [h.axy, h.axz, h.ayz]
  have ex : ∀ r r', r < r' → ∀ a b, b ≠ a → b ≠ σ a → ∃! i, T r i = a ∧ T r' i = b := by
    intro r r' hr
    have inj : Function.Injective fun i => (T r i, T r' i) := by
      fin_cases r <;> fin_cases r' <;> first | (exact absurd hr (by decide)) | skip
      exacts [h.xy, h.xz, h.yz]
    let P := {p : S × S // p.2 ≠ p.1 ∧ p.2 ≠ σ p.1}
    have cP : Fintype.card P = g * (g + 2) := by
      rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
      have : ∀ a : S, (∑ b : S, if b ≠ a ∧ b ≠ σ a then 1 else 0) = g := by
        intro a
        rw [← card_filter]
        have : (univ.filter fun b : S => b ≠ a ∧ b ≠ σ a) = (univ.erase a).erase (σ a) := by
          ext b; simp [and_comm]
        rw [this, card_erase_of_mem (by simp [σf a]), card_erase_of_mem (mem_univ _), card_univ, cS]
        omega
      simp only [this, sum_const, card_univ, cS, smul_eq_mul]; ring
    let F : I → P := fun i => ⟨(T r i, T r' i), av r r' hr i⟩
    have hF : Function.Bijective F := (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun i j hij => inj (congrArg Subtype.val hij), by rw [cI, cP]⟩
    intro a b h1 h2
    obtain ⟨i, hi, hu⟩ := hF.existsUnique ⟨(a, b), h1, h2⟩
    refine ⟨i, ?_, fun j hj => hu j ?_⟩
    · have := congrArg Subtype.val hi
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    · exact Subtype.ext (Prod.ext hj.1 hj.2)
  -- the triple that belongs to a leaf of a branch that is not chosen
  let τ : Fin g × S ≃ I := (Equiv.ofBijective _ (cT 0)).symm
  have τc : ∀ p, c (τ p) = p.1 := fun p =>
    congrArg Prod.fst ((Equiv.ofBijective _ (cT 0)).apply_symm_apply p)
  let Q : Fin 3 → Fin 3 → S → S → Prop := fun r r' a b =>
    (r = 0 ∧ r' = 2 ∧ b = σ a) ∨ (r = 2 ∧ r' = 0 ∧ a = σ b) ∨
      ((r = 1 ∧ r' ≠ 1 ∨ r' = 1 ∧ r ≠ 1) ∧ a = b)
  have Qs : ∀ r r' a b, Q r r' a b → Q r' r b a := by
    rintro r r' a b (⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨e1, e⟩)
    · exact .inr (.inl ⟨rfl, rfl, e⟩)
    · exact .inl ⟨rfl, rfl, e⟩
    · exact .inr (.inr ⟨e1.symm, e.symm⟩)
  let adj : (Fin 3 ⊕ Fin g) × S → (Fin 3 ⊕ Fin g) × S → Prop := fun u v => match u, v with
    | (.inl r, a), (.inl r', b) => Q r r' a b
    | (.inl r, a), (.inr d, l) => T r (τ (d, l)) = a
    | (.inr d, l), (.inl r, a) => T r (τ (d, l)) = a
    | (.inr _, _), (.inr _, _) => False
  have as : ∀ u v, adj u v → adj v u := by
    rintro ⟨r | d, a⟩ ⟨r' | d', b⟩ h
    · exact Qs _ _ _ _ h
    · exact h
    · exact h
    · exact h
  have Qi : ∀ r a b, ¬Q r r a b := by
    rintro r a b (⟨rfl, e, _⟩ | ⟨rfl, e, _⟩ | ⟨e | e, _⟩)
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact e.2 e.1
    · exact e.2 e.1
  let G : SimpleGraph ((Fin 3 ⊕ Fin g) × S) := ⟨adj, ⟨as⟩, ⟨by
    rintro ⟨r | d, a⟩ h
    · exact Qi _ _ _ h
    · exact h⟩⟩
  have σb : Function.Bijective σ := Finite.injective_iff_bijective.1 σi
  have Qm : ∀ r r', r ≠ r' → ∀ a, ∃! b, Q r r' a b := by
    intro r r' hr a
    have h0 := σb.existsUnique a
    fin_cases r <;> fin_cases r' <;> first | (exact absurd rfl hr) | skip
    all_goals simp [Q, eq_comm]
    simpa [eq_comm] using h0
  -- paths between two chosen branches
  have pth : ∀ r r', r < r' → ∀ a b, OnePath G (.inl r, a) (.inl r', b) := by
    intro r r' hr a b
    obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q : Fin 3, q ≠ r ∧ q ≠ r' ∧ ∀ q', q' = r ∨ q' = r' ∨ q' = q := by
      revert r r'; decide
    -- either the edge or the path through the third branch
    have key : (Q r r' a b ∧ (∀ e, ¬(Q r q a e ∧ Q q r' e b)) ∧ (b = a ∨ b = σ a)) ∨
        (¬Q r r' a b ∧ (∃! e, Q r q a e ∧ Q q r' e b) ∧ (b = a ∨ b = σ a)) ∨
        (¬Q r r' a b ∧ (∀ e, ¬(Q r q a e ∧ Q q r' e b)) ∧ b ≠ a ∧ b ≠ σ a) := by
      have n1 := σf a
      fin_cases r <;> fin_cases r' <;> first | (exact absurd hr (by decide)) | skip
      all_goals fin_cases q <;> first | (exact absurd rfl hq1) | (exact absurd rfl hq2) | skip
      all_goals
        simp only [Q]
        by_cases e1 : b = a
        · subst e1; simp [n1, n1.symm]
          try exact ⟨b, ⟨rfl, rfl⟩, fun e he => he.2⟩
        · by_cases e2 : b = σ a
          · subst e2; simp [n1, n1.symm, σi.eq_iff]
            try exact ⟨a, ⟨rfl, rfl⟩, fun e he => he.1.symm⟩
          · simp [e1, e2, Ne.symm e1, Ne.symm e2]
    have out : (b = a ∨ b = σ a) → ∀ d l, ¬(T r (τ (d, l)) = a ∧ T r' (τ (d, l)) = b) := by
      rintro h d l ⟨rfl, rfl⟩
      have := av r r' hr (τ (d, l))
      tauto
    have mid : ∀ w, adj (.inl r, a) w ∧ adj w (.inl r', b) →
        (∃ e, w = (.inl q, e) ∧ Q r q a e ∧ Q q r' e b) ∨
        (∃ d l, w = (.inr d, l) ∧ T r (τ (d, l)) = a ∧ T r' (τ (d, l)) = b) := by
      rintro ⟨q' | d, e⟩ ⟨h1, h2⟩
      · rcases hq3 q' with rfl | rfl | rfl
        · exact absurd h1 (Qi _ _ _)
        · exact absurd h2 (Qi _ _ _)
        · exact .inl ⟨e, rfl, h1, h2⟩
      · exact .inr ⟨d, e, rfl, h1, h2⟩
    rcases key with ⟨k1, k2, k3⟩ | ⟨k1, ⟨e, k2, k3⟩, k4⟩ | ⟨k1, k2, k3, k4⟩
    · refine .inl ⟨k1, fun w hw => ?_⟩
      rcases mid w hw with ⟨e, -, he⟩ | ⟨d, l, -, hl⟩
      · exact k2 e he
      · exact out k3 d l hl
    · refine .inr ⟨k1, (.inl q, e), k2, fun w hw => ?_⟩
      rcases mid w hw with ⟨e', rfl, he⟩ | ⟨d, l, -, hl⟩
      · rw [k3 e' he]
      · exact absurd hl (out k4 d l)
    · obtain ⟨i, hi, hu⟩ := ex r r' hr a b k3 k4
      obtain ⟨⟨d, l⟩, rfl⟩ := τ.surjective i
      refine .inr ⟨k1, (.inr d, l), hi, fun w hw => ?_⟩
      rcases mid w hw with ⟨e', rfl, he⟩ | ⟨d', l', rfl, hl⟩
      · exact absurd he (k2 e')
      · have := τ.injective (hu _ hl)
        simp only [Prod.mk.injEq] at this
        rw [this.1, this.2]
  have H : IsPartial (fun i : Fin 3 ⊕ Fin g => i.isLeft = true) G := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (r | d) hr a b h
      · exact Qi _ _ _ h
      · simp at hr
    · rintro (r | d) (r' | d') hij hc a
      · exact Qm r r' (fun t => hij (by rw [t])) a
      · obtain ⟨i, hi, hu⟩ := (cT r).existsUnique (d', a)
        obtain ⟨⟨d, l⟩, rfl⟩ := τ.surjective i
        simp only [Prod.mk.injEq, τc] at hi
        obtain ⟨rfl, hi⟩ := hi
        refine ⟨l, hi, fun l' hl' => ?_⟩
        have := τ.injective (hu (τ (d, l')) (Prod.ext (τc _) hl'))
        simpa using this
      · exact ⟨_, rfl, fun b hb => (show T r' (τ (d, a)) = b from hb).symm⟩
      · simp at hc
    · rintro (r | d) (r' | d') hij hc hc' a b
      · rcases lt_or_gt_of_ne (fun t => hij (by rw [t]) : r ≠ r') with h | h
        · exact pth r r' h a b
        · rcases pth r' r h b a with ⟨h1, h2⟩ | ⟨h1, w, h2, h3⟩
          · exact .inl ⟨h1.symm, fun w hw => h2 w ⟨hw.2.symm, hw.1.symm⟩⟩
          · exact .inr ⟨fun t => h1 t.symm, w, ⟨h2.2.symm, h2.1.symm⟩,
              fun w' hw' => h3 w' ⟨hw'.2.symm, hw'.1.symm⟩⟩
      · simp at hc'
      · simp at hc
      · simp at hc
  let e : Fin (g + 3) ≃ Fin 3 ⊕ Fin g := (finCongr (Nat.add_comm g 3)).trans finSumFinEquiv.symm
  let f : Fin (g + 3 - 1) ≃ S := Fintype.equivOfCardEq (by rw [cS, Fintype.card_fin]; omega)
  have h2 := H.transport e f
  have h3 : (fun i => (e i).isLeft = true) = fun i : Fin (g + 3) => (i : ℕ) < 3 := by
    funext i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    rw [Equiv.apply_symm_apply]
    rcases j with j | j
    · simp [e]
    · simp [e]
  rw [h3] at h2
  exact ⟨_, h2⟩

/-! ### No partial graph of degree 4, 5 or 6 -/

/-- What three branches give, with all leaves named by the first chosen branch. In the row of `x` the
`w`-th other branch sends `x` to `Y x w` in the second and `Z x w` in the third branch. -/
theorem rows {k : ℕ} (hk : 3 ≤ k) (h : HasBranches 3 k) :
    ∃ (σ : Fin (k - 1) → Fin (k - 1)) (Y Z : Fin (k - 1) → Fin (k - 3) → Fin (k - 1)),
      (∀ x, σ x ≠ x) ∧ Function.Injective σ ∧
      (∀ x, Function.Injective (Y x)) ∧ (∀ x, Function.Injective (Z x)) ∧
      (∀ x w, Y x w ≠ x ∧ Y x w ≠ σ x) ∧ (∀ x w, Z x w ≠ x ∧ Z x w ≠ σ x) ∧
      (∀ x w, Z x w ≠ Y x w ∧ Z x w ≠ σ (Y x w)) ∧
      (∀ x x' w w', Y x w = Y x' w' → Z x w = Z x' w' → x = x') := by
  obtain ⟨G, -, hm, hp⟩ := h
  let b0 : Fin k := ⟨0, by omega⟩
  let b1 : Fin k := ⟨1, by omega⟩
  let b2 : Fin k := ⟨2, by omega⟩
  let o : Fin (k - 3) → Fin k := fun w => ⟨w + 3, by omega⟩
  have n01 : b0 ≠ b1 := by simp [b0, b1]
  have n02 : b0 ≠ b2 := by simp [b0, b2]
  have n12 : b1 ≠ b2 := by simp [b1, b2]
  have o0 : ∀ w, b0 ≠ o w := fun w => by simp [b0, o, Fin.ext_iff]
  have o1 : ∀ w, b1 ≠ o w := fun w => by simp [b1, o, Fin.ext_iff]
  have o2 : ∀ w, b2 ≠ o w := fun w => by simp [b2, o, Fin.ext_iff]
  have oi : ∀ w w', o w = o w' → w = w' := fun w w' h => by
    simp only [o, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  have c0 : (b0 : ℕ) < 3 := by simp [b0]
  have c1 : (b1 : ℕ) < 3 := by simp [b1]
  have c2 : (b2 : ℕ) < 3 := by simp [b2]
  -- two two-step paths agree, and there is none beside an edge
  have uni : ∀ i j : Fin k, i ≠ j → (i : ℕ) < 3 → (j : ℕ) < 3 → ∀ x y w w', G.Adj (i, x) w → G.Adj w (j, y) →
      G.Adj (i, x) w' → G.Adj w' (j, y) → w = w' := by
    intro i j hij hi hj x y w w' a1 a2 a3 a4
    rcases hp i j hij hi hj x y with ⟨-, h2⟩ | ⟨-, v, -, h3⟩
    · exact absurd ⟨a1, a2⟩ (h2 w)
    · rw [h3 w ⟨a1, a2⟩, h3 w' ⟨a3, a4⟩]
  have edg : ∀ i j : Fin k, i ≠ j → (i : ℕ) < 3 → (j : ℕ) < 3 → ∀ x y w, G.Adj (i, x) (j, y) →
      G.Adj (i, x) w → G.Adj w (j, y) → False := by
    intro i j hij hi hj x y w a1 a2 a3
    rcases hp i j hij hi hj x y with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2 w ⟨a2, a3⟩
    · exact h1 a1
  have mu : ∀ i j : Fin k, i ≠ j → ((i : ℕ) < 3 ∨ (j : ℕ) < 3) → ∀ x y y', G.Adj (i, x) (j, y) →
      G.Adj (i, x) (j, y') → y = y' := fun i j hij hc x y y' h1 h2 =>
    (hm i j hij hc x).unique h1 h2
  choose f01 f01a _ using fun x => hm b0 b1 n01 (.inl c0) x
  choose f10 f10a _ using fun x => hm b1 b0 n01.symm (.inl c1) x
  choose f21 f21a _ using fun x => hm b2 b1 n12.symm (.inl c2) x
  choose f02 f02a _ using fun x => hm b0 b2 n02 (.inl c0) x
  choose L La _ using fun x w => hm b0 (o w) (o0 w) (.inl c0) x
  choose P Pa _ using fun w l => hm (o w) b1 (o1 w).symm (.inr c1) l
  choose R Ra _ using fun w l => hm (o w) b2 (o2 w).symm (.inr c2) l
  have i10 : Function.Injective f10 := fun a b h =>
    mu b0 b1 n01 (.inl c0) (f10 a) a b (f10a a).symm (by rw [h]; exact (f10a b).symm)
  have i21 : Function.Injective f21 := fun a b h =>
    mu b1 b2 n12 (.inl c1) (f21 a) a b (f21a a).symm (by rw [h]; exact (f21a b).symm)
  have i02 : Function.Injective f02 := fun a b h =>
    mu b2 b0 n02.symm (.inl c2) (f02 a) a b (f02a a).symm (by rw [h]; exact (f02a b).symm)
  have f1001 : ∀ x, f10 (f01 x) = x := fun x =>
    mu b1 b0 n01.symm (.inl c1) (f01 x) _ _ (f10a _) (f01a x).symm
  refine ⟨fun x => f10 (f21 (f02 x)), fun x w => f10 (P w (L x w)),
    fun x w => f10 (f21 (R w (L x w))), ?_, fun a b h => i02 (i21 (i10 h)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x h
    have h1 := f10a (f21 (f02 x))
    simp only at h
    rw [h] at h1
    exact edg b0 b1 n01 c0 c1 x _ _ h1.symm (f02a x) (f21a _)
  · intro x w w' h
    have h1 := i10 h
    have h2 := uni b0 b1 n01 c0 c1 x _ _ _ (La x w) (Pa w _) (La x w') (by rw [h1]; exact Pa w' _)
    exact oi _ _ (congrArg Prod.fst h2)
  · intro x w w' h
    have h1 := i21 (i10 h)
    have h2 := uni b0 b2 n02 c0 c2 x _ _ _ (La x w) (Ra w _) (La x w') (by rw [h1]; exact Ra w' _)
    exact oi _ _ (congrArg Prod.fst h2)
  · intro x w
    constructor
    · intro h
      have h1 := f10a (P w (L x w))
      simp only at h
      rw [h] at h1
      exact edg b0 b1 n01 c0 c1 x _ _ h1.symm (La x w) (Pa w _)
    · intro h
      have h1 := i10 h
      have h2 := uni b0 b1 n01 c0 c1 x _ _ _ (La x w) (Pa w _) (f02a x) (by rw [h1]; exact f21a _)
      exact o2 w (congrArg Prod.fst h2).symm
  · intro x w
    constructor
    · intro h
      have h1 := f10a (f21 (R w (L x w)))
      simp only at h
      rw [h] at h1
      have h2 := uni b0 b2 n02 c0 c2 x _ _ _ (La x w) (Ra w _) h1.symm (f21a _).symm
      exact o1 w (congrArg Prod.fst h2).symm
    · intro h
      have h1 := i21 (i10 h)
      have h2 := Ra w (L x w)
      rw [h1] at h2
      exact edg b0 b2 n02 c0 c2 x _ _ (f02a x) (La x w) h2
  · intro x w
    constructor
    · intro h
      have h1 := i10 h
      have h2 := f21a (R w (L x w))
      rw [h1] at h2
      exact edg b1 b2 n12 c1 c2 _ _ _ h2.symm (Pa w _).symm (Ra w _)
    · intro h
      have h1 := i21 (i10 h)
      have h2 := f02a (f10 (P w (L x w)))
      rw [← h1] at h2
      have h3 := uni b1 b2 n12 c1 c2 _ _ _ _ (Pa w _).symm (Ra w _) (f10a _) h2
      exact o0 w (congrArg Prod.fst h3).symm
  · intro x x' w w' h1 h2
    have h3 := i10 h1
    have h4 := i21 (i10 h2)
    have h5 := uni b1 b2 n12 c1 c2 _ _ _ _ (Pa w _).symm (Ra w _)
      (by rw [h3]; exact (Pa w' _).symm) (by rw [h4]; exact Ra w' _)
    have h6 : G.Adj (b0, x) (o w, L x w) := La x w
    rw [h5] at h6
    exact mu (o w') b0 (o0 w').symm (.inr c0) _ _ _ h6.symm (La x' w').symm

theorem not_small (k : ℕ) (h4 : 4 ≤ k) (h6 : k ≤ 6) : ¬HasBranches 3 k := by
  intro h
  obtain ⟨σ, Y, Z, s1, s2, y1, z1, y2, z2, yz, u⟩ := rows (by omega) h
  -- every symbol other than `x`, `σ x` occurs in the row of `x`
  have sur : ∀ x y, y ≠ x → y ≠ σ x → ∃ w, Y x w = y := by
    intro x y h1 h2
    have : univ.image (Y x) = (univ.erase x).erase (σ x) := by
      apply eq_of_subset_of_card_le
      · intro v hv
        obtain ⟨w, -, rfl⟩ := mem_image.1 hv
        simp [y2 x w]
      · rw [card_erase_of_mem (by simp [s1 x]), card_erase_of_mem (mem_univ _),
          card_image_of_injective _ (y1 x), card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
        omega
    have h3 : y ∈ univ.image (Y x) := by rw [this]; simp [h1, h2]
    obtain ⟨w, -, hw⟩ := mem_image.1 h3
    exact ⟨w, hw⟩
  obtain rfl | rfl | rfl : k = 4 ∨ k = 5 ∨ k = 6 := by omega
  · -- one other symbol, which would be sent to itself
    have : ∀ a b : Fin 3, b ≠ a → ∀ y z, y ≠ a → y ≠ b → z ≠ a → z ≠ b → z = y := by decide
    exact (yz 0 0).1 (this _ _ (s1 0) _ _ (y2 0 0).1 (y2 0 0).2 (z2 0 0).1 (z2 0 0).2)
  · -- two others `a`, `σ a`, and `a` can go to neither
    have : ∀ σ : Fin 4 → Fin 4, (∀ x, σ x ≠ x) → Function.Injective σ →
        ∃ x a, a ≠ x ∧ a ≠ σ x ∧ ∀ z, z ≠ x → z ≠ σ x → z = a ∨ z = σ a := by decide +kernel
    obtain ⟨x, a, h1, h2, h3⟩ := this σ s1 s2
    obtain ⟨w, rfl⟩ := sur x a h1 h2
    have := h3 _ (z2 x w).1 (z2 x w).2
    exact this.elim (yz x w).1 (yz x w).2
  · have : ∀ σ : Fin 5 → Fin 5, (∀ x, σ x ≠ x) → Function.Injective σ →
        (∃ x a c, a ≠ x ∧ a ≠ σ x ∧ σ a ≠ x ∧ σ a ≠ σ x ∧ σ (σ a) = a ∧
          ∀ z, z ≠ x → z ≠ σ x → z = a ∨ z = σ a ∨ z = c) ∨
        ∀ x, (∀ z, z ≠ x → z ≠ σ x → z = σ (σ x) ∨ z = σ (σ (σ x)) ∨ z = σ (σ (σ (σ x)))) ∧
          σ (σ (σ x)) ≠ x ∧ σ (σ (σ x)) ≠ σ x ∧ σ (σ (σ (σ x))) ≠ x ∧ σ (σ (σ (σ x))) ≠ σ x := by
      decide +kernel
    rcases this σ s1 s2 with ⟨x, a, c, h1, h2, h3, h4, h5, h6⟩ | H
    · -- `a` and `σ a` would both be sent to `c`
      obtain ⟨w, hw⟩ := sur x a h1 h2
      obtain ⟨w', hw'⟩ := sur x (σ a) h3 h4
      have e1 := h6 _ (z2 x w).1 (z2 x w).2
      have e2 := h6 _ (z2 x w').1 (z2 x w').2
      have e3 := yz x w
      have e4 := yz x w'
      rw [hw] at e3
      rw [hw', h5] at e4
      have e5 : w = w' := z1 x (by
        rw [(e1.resolve_left e3.1).resolve_left e3.2, (e2.resolve_left e4.2).resolve_left e4.1])
      rw [← e5, hw] at hw'
      exact s1 a hw'.symm
    · -- one cycle: the pairs `(σ³x, σ²x)` and `(σ⁴x, σ³x)` occur in the row of every `x`
      have D : ∀ x, ∃ w, Y x w = σ (σ (σ x)) ∧ Z x w = σ (σ x) := by
        intro x
        obtain ⟨h1, h2, h3, h4, h5⟩ := H x
        obtain ⟨w, hw⟩ := sur x _ h2 h3
        have := h1 _ (z2 x w).1 (z2 x w).2
        have e := yz x w
        rw [hw] at e
        exact ⟨w, hw, this.resolve_right (not_or.2 e)⟩
      obtain ⟨w, h6, h7⟩ := D 0
      obtain ⟨w', h8, h9⟩ := D (σ 0)
      obtain ⟨h1, h2, h3, h4, h5⟩ := H 0
      obtain ⟨v, hv⟩ := sur 0 _ h4 h5
      have e1 := h1 _ (z2 0 v).1 (z2 0 v).2
      have e2 := yz 0 v
      rw [hv] at e2
      have e3 : Z 0 v ≠ σ (σ 0) := by
        intro e
        have := z1 0 (e.trans h7.symm)
        rw [this, h6] at hv
        exact s1 _ hv.symm
      have e4 : Z 0 v = σ (σ (σ 0)) := (e1.resolve_left e3).resolve_right e2.1
      exact s1 0 (u _ _ _ _ (hv.trans h8.symm) (e4.trans h9.symm)).symm

/-- Three or more branches are impossible in degrees 4, 5 and 6. -/
theorem no_branches (t k : ℕ) (ht : 3 ≤ t) (h4 : 4 ≤ k) (h6 : k ≤ 6) : ¬HasBranches t k :=
  fun h => not_small k h4 h6 (h.mono ht)

theorem has_0 : Has 0 :=
  ⟨Empty, inferInstance, Sum.elim (fun a => a.elim0) fun b => .inr !b, Empty.elim, Empty.elim,
    Empty.elim, Empty.elim, by decide, by decide, fun _ => rfl, by decide,
    ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩⟩

/-- **A three-branch partial graph of degree `k ≥ 3` exists if and only if `k = 3` or `k ≥ 7`.** -/
theorem three_branches_iff (k : ℕ) (hk : 3 ≤ k) : HasBranches 3 k ↔ k = 3 ∨ 7 ≤ k := by
  constructor
  · intro h
    by_contra hn
    exact not_small k (by omega) (by omega) h
  · rintro (rfl | h)
    · exact graph_of_array 0 has_0
    · obtain ⟨g, rfl⟩ : ∃ g, k = g + 3 := ⟨k - 3, by omega⟩
      exact graph_of_array g (has_all has_4 g (by omega))

end Three
