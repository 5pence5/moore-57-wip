import DensePieces.Crowding
import DensePieces.HookedCycles
/-! # A dense piece on at most 16 vertices, up to 11/60 above the Moore bound -/
set_option linter.unusedSectionVars false
open Finset HookedCycles
namespace DensePieces
namespace Wheel
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

theorem card_sigma_ge {α β : Type*} (P : Finset α) (F : α → Finset β) (m : ℕ) (h : ∀ x ∈ P, m ≤ (F x).card) :
    P.card * m ≤ (P.sigma F).card := by
  rw [card_sigma, ← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ h

open Classical in
/-- A centre, five of its neighbours, and a pentagon attached to these. -/
noncomputable def Wh (G : SimpleGraph V) : Finset (V × (Fin 5 ⊕ ZMod 5 → V)) :=
  univ.filter fun x => x.2 ∈ Homs 2 5 5 G ∧ Function.Injective x.2 ∧ ∀ i, G.Adj x.1 (x.2 (.inl i))

theorem mem_Wh {x : V × (Fin 5 ⊕ ZMod 5 → V)} :
    x ∈ Wh G ↔ x.2 ∈ Homs 2 5 5 G ∧ Function.Injective x.2 ∧ ∀ i, G.Adj x.1 (x.2 (.inl i)) := by simp [Wh]

omit [Fintype V] [DecidableEq V] in
theorem inj_five {a b c d e : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e) (h5 : b ≠ c) (h6 : b ≠ d)
    (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) : Function.Injective (![a, b, c, d, e] : Fin 5 → V) := by
  have : ∀ i j : Fin 5, i < j → (![a, b, c, d, e] : Fin 5 → V) i ≠ (![a, b, c, d, e] : Fin 5 → V) j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | assumption
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact this i j h' h
  · exact this j i h' h.symm

/-- The pentagon and its five hooks, built from a tree. -/
noncomputable def build (G : SimpleGraph V) (u₀ u₁ u₂ u₃ w z : V) : Fin 5 ⊕ ZMod 5 → V :=
  Sum.elim ![w, com G z u₁, com G z u₂, com G z u₃, com G z (com G u₀ u₃)]
    (fun t : Fin 5 => (![u₀, u₁, u₂, u₃, com G u₀ u₃] : Fin 5 → V) t)

set_option maxHeartbeats 2000000 in
theorem lower (hG : Five G k) (hk : 10 ≤ k) :
    Fintype.card V * k * (k - 1) * (k - 1) * (k - 2) * (k - 10) ≤
      (Wh G).card + 5 * ((Five.lost G).card * k * k * k) := by
  classical
  let U : V → V → V → V → Fin 5 → V := fun u₀ u₁ u₂ u₃ => ![u₀, u₁, u₂, u₃, com G u₀ u₃]
  let T0 : Finset V := univ
  let T1 := T0.sigma fun x => G.neighborFinset x
  let T2 := T1.sigma fun x => (G.neighborFinset x.2).erase x.1
  let T3 := T2.sigma fun x => (G.neighborFinset x.2).erase x.1.2
  let T4 := T3.sigma fun x => ((G.neighborFinset x.1.1.1).erase x.1.1.2).erase (com G x.1.1.1 x.2)
  let T5 := T4.sigma fun x => (G.neighborFinset x.2).filter fun z =>
    ∀ i, z ≠ U x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 i ∧ ¬ G.Adj z (U x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 i)
  have c1 : Fintype.card V * k ≤ T1.card := card_sigma_ge _ _ _ fun x _ => (hG.card_nb x).ge
  have c2 : T1.card * (k - 1) ≤ T2.card := card_sigma_ge _ _ _ fun x hx => by
    simp only [T1, T0, mem_sigma, SimpleGraph.mem_neighborFinset] at hx
    exact (hG.card_nb1 hx.2.symm).ge
  have c3 : T2.card * (k - 1) ≤ T3.card := card_sigma_ge _ _ _ fun x hx => by
    simp only [T2, mem_sigma, mem_erase, SimpleGraph.mem_neighborFinset] at hx
    exact (hG.card_nb1 hx.2.2.symm).ge
  have c4 : T3.card * (k - 2) ≤ T4.card := card_sigma_ge _ _ _ fun x _ => by
    have h1 := pred_card_le_card_erase (s := G.neighborFinset x.1.1.1) (a := x.1.1.2)
    have h2 := pred_card_le_card_erase (s := (G.neighborFinset x.1.1.1).erase x.1.1.2) (a := com G x.1.1.1 x.2)
    have h3 := hG.card_nb x.1.1.1
    omega
  have g4 : ∀ x ∈ T4, G.Adj x.1.1.1.1 x.1.1.1.2 ∧ G.Adj x.1.1.1.2 x.1.1.2 ∧ x.1.1.2 ≠ x.1.1.1.1 ∧
      G.Adj x.1.1.2 x.1.2 ∧ x.1.2 ≠ x.1.1.1.2 ∧ G.Adj x.1.1.1.1 x.2 ∧ x.2 ≠ x.1.1.1.2 ∧
      x.2 ≠ com G x.1.1.1.1 x.1.2 := by
    intro x hx
    simp only [T4, T3, T2, T1, T0, mem_sigma, mem_erase, mem_univ, true_and, SimpleGraph.mem_neighborFinset] at hx
    tauto
  have c5 : T4.card * (k - 10) ≤ T5.card := card_sigma_ge _ _ _ fun x hx => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := g4 x hx
    obtain ⟨⟨⟨⟨u₀, u₁⟩, u₂⟩, u₃⟩, w⟩ := x
    simp only at a1 a2 a3 a4 a5 a6 a7 a8 ⊢
    have hne : ∀ i, U u₀ u₁ u₂ u₃ i ≠ w := by
      intro i
      fin_cases i
      · exact a6.ne
      · exact a7.symm
      · intro h; change u₂ = w at h; subst h; exact hG.tri a1 a2 a6.symm
      · intro h; change u₃ = w at h; subst h; exact a5 (hG.uniq a3.symm a6.symm a4.symm a1.symm a2)
      · exact a8.symm
    have hb : ((G.neighborFinset w).filter fun z =>
        ¬ ∀ i, z ≠ U u₀ u₁ u₂ u₃ i ∧ ¬ G.Adj z (U u₀ u₁ u₂ u₃ i)).card ≤ 10 := by
      have : ((G.neighborFinset w).filter fun z => ¬ ∀ i, z ≠ U u₀ u₁ u₂ u₃ i ∧ ¬ G.Adj z (U u₀ u₁ u₂ u₃ i)) ⊆
          (univ : Finset (Fin 5)).biUnion fun i => {U u₀ u₁ u₂ u₃ i, com G w (U u₀ u₁ u₂ u₃ i)} := by
        intro z hz
        obtain ⟨hz, h⟩ := mem_filter.1 hz
        push Not at h
        obtain ⟨i, hi⟩ := h
        refine mem_biUnion.2 ⟨i, mem_univ _, ?_⟩
        by_cases h1 : z = U u₀ u₁ u₂ u₃ i
        · simp [h1]
        · have := hG.com_eq (hne i).symm ((G.mem_neighborFinset _ _).1 hz).symm (hi h1)
          simp [this]
      refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ 2 fun i _ => card_le_two).trans (by simp))
    have h1 := card_filter_add_card_filter_not (s := G.neighborFinset w)
      (fun z => ∀ i, z ≠ U u₀ u₁ u₂ u₃ i ∧ ¬ G.Adj z (U u₀ u₁ u₂ u₃ i))
    have h2 := hG.card_nb w
    omega
  have g5 : ∀ x ∈ T5, x.1 ∈ T4 ∧ G.Adj x.1.2 x.2 ∧ ∀ i, x.2 ≠ U x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 i ∧
      ¬ G.Adj x.2 (U x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 i) := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_sigma.1 hx
    obtain ⟨h2, h3⟩ := mem_filter.1 h2
    exact ⟨h1, by simpa using h2, h3⟩
  have L : ∀ x, x ∈ Five.lost G ↔ Lost G x.1 x.2 := fun x => by simp [Five.lost]
  have exc : ∀ {p q : V}, ¬ Lost G p q → p ≠ q → ¬ G.Adj p q → G.Adj (com G p q) p ∧ G.Adj (com G p q) q := by
    intro p q h h1 h2
    refine com_spec ?_
    by_contra h3
    exact h ⟨h1, h2, h3⟩
  have ext : ∀ x y : (Σ _ : (Σ _ : (Σ _ : (Σ _ : (Σ _ : V, V), V), V), V), V), x.1.1.1.1.1 = y.1.1.1.1.1 →
      x.1.1.1.1.2 = y.1.1.1.1.2 → x.1.1.1.2 = y.1.1.1.2 → x.1.1.2 = y.1.1.2 → x.1.2 = y.1.2 → x.2 = y.2 → x = y := by
    rintro ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ ⟨⟨⟨⟨⟨a', b'⟩, c'⟩, d'⟩, e'⟩, f'⟩
    simp only
    rintro rfl rfl rfl rfl rfl rfl; rfl
  have nb : ∀ v : V, (G.neighborFinset v).card = k := hG.card_nb
  let N : V → Finset V := fun v => G.neighborFinset v
  -- targets for the five losses
  have tgt : ∀ (S : Finset (Σ _ : (Σ _ : (Σ _ : (Σ _ : (Σ _ : V, V), V), V), V), V))
      (p q r₁ r₂ r₃ b₁ b₂ b₃ : (Σ _ : (Σ _ : (Σ _ : (Σ _ : (Σ _ : V, V), V), V), V), V) → V)
      (α : V → V → V) (β γ : V → V → V → V),
      (∀ x ∈ S, Lost G (p x) (q x) ∧ G.Adj (α (p x) (q x)) (r₁ x) ∧ G.Adj (β (p x) (q x) (r₁ x)) (r₂ x) ∧
        G.Adj (γ (q x) (r₁ x) (r₂ x)) (r₃ x)) →
      (∀ x ∈ S, ∀ y ∈ S, p x = p y → q x = q y → r₁ x = r₁ y → r₂ x = r₂ y → r₃ x = r₃ y → x = y) →
      S.card ≤ (Five.lost G).card * k * k * k := by
    intro S p q r₁ r₂ r₃ _ _ _ α β γ h1 h2
    rw [← card_sigma_const (Five.lost G) (fun x => G.neighborFinset (α x.1 x.2)) k fun _ _ => nb _,
      ← card_sigma_const _ (fun x => G.neighborFinset (β x.1.1 x.1.2 x.2)) k fun _ _ => nb _,
      ← card_sigma_const _ (fun x => G.neighborFinset (γ x.1.1.2 x.1.2 x.2)) k fun _ _ => nb _]
    refine card_le_card_of_injOn (fun x => ⟨⟨⟨⟨p x, q x⟩, r₁ x⟩, r₂ x⟩, r₃ x⟩) ?_ ?_
    · intro x hx
      obtain ⟨a1, a2, a3, a4⟩ := h1 x hx
      simp [L, a1, a2, a3, a4]
    · intro x hx y hy he
      simp only [Sigma.mk.injEq, heq_eq_eq] at he
      obtain ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩ := he
      exact h2 x hx y hy h3 h4 h5 h6 h7
  let X := (Σ _ : (Σ _ : (Σ _ : (Σ _ : (Σ _ : V, V), V), V), V), V)
  let u₀ : X → V := fun x => x.1.1.1.1.1
  let u₁ : X → V := fun x => x.1.1.1.1.2
  let u₂ : X → V := fun x => x.1.1.1.2
  let u₃ : X → V := fun x => x.1.1.2
  let u₄ : X → V := fun x => com G (u₀ x) (u₃ x)
  let w : X → V := fun x => x.1.2
  let z : X → V := fun x => x.2
  have hw : ∀ x ∈ T5, ∀ y ∈ T5, z x = z y → u₀ x = u₀ y → w x = w y := by
    intro x hx y hy h1 h2
    obtain ⟨hx1, hx2, hx3⟩ := g5 x hx
    obtain ⟨hy1, hy2, hy3⟩ := g5 y hy
    obtain ⟨-, -, -, -, -, a6, -⟩ := g4 _ hx1
    obtain ⟨-, -, -, -, -, b6, -⟩ := g4 _ hy1
    exact hG.uniq (hx3 0).1 hx2 a6.symm (by change G.Adj (w y) (z x); rw [h1]; exact hy2)
      (by change G.Adj (w y) (u₀ x); rw [h2]; exact b6.symm)
  have hu1 : ∀ x ∈ T5, ∀ y ∈ T5, u₀ x = u₀ y → u₂ x = u₂ y → u₁ x = u₁ y := by
    intro x hx y hy h1 h2
    obtain ⟨a1, a2, a3, -⟩ := g4 _ (g5 x hx).1
    obtain ⟨b1, b2, b3, -⟩ := g4 _ (g5 y hy).1
    exact hG.uniq a3.symm a1.symm a2 (by change G.Adj (u₁ y) (u₀ x); rw [h1]; exact b1.symm)
      (by change G.Adj (u₁ y) (u₂ x); rw [h2]; exact b2)
  have b03 : ∀ x ∈ T5, u₀ x ≠ u₃ x ∧ ¬ G.Adj (u₀ x) (u₃ x) := by
    intro x hx
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := g4 _ (g5 x hx).1
    refine ⟨fun h => ?_, fun h => a5 (hG.uniq a3.symm h.symm a4.symm a1.symm a2)⟩
    exact hG.tri a1 a2 (by have := a4; change G.Adj (u₂ x) (u₃ x) at this; rw [← h] at this; exact this)
  let S₀ := T5.filter fun x => Lost G (u₀ x) (u₃ x)
  let S₁ := T5.filter fun x => Lost G (z x) (u₁ x)
  let S₂ := T5.filter fun x => Lost G (z x) (u₂ x)
  let S₃ := T5.filter fun x => ¬ Lost G (u₀ x) (u₃ x) ∧ Lost G (z x) (u₃ x)
  let S₄ := T5.filter fun x => ¬ Lost G (u₀ x) (u₃ x) ∧ Lost G (z x) (u₄ x)
  have l0 : S₀.card ≤ (Five.lost G).card * k * k * k := by
    refine tgt S₀ u₀ u₃ u₁ w z u₀ u₀ u₀ (fun p _ => p) (fun p _ _ => p) (fun _ _ r => r) ?_ ?_
    · intro x hx
      obtain ⟨hx, hl⟩ := mem_filter.1 hx
      obtain ⟨hx1, hx2, hx3⟩ := g5 x hx
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := g4 _ hx1
      exact ⟨hl, a1, a6, hx2⟩
    · intro x hx y hy h1 h2 h3 h4 h5
      obtain ⟨hx, -⟩ := mem_filter.1 hx
      obtain ⟨hy, -⟩ := mem_filter.1 hy
      obtain ⟨a1, a2, a3, a4, a5, -⟩ := g4 _ (g5 x hx).1
      obtain ⟨b1, b2, b3, b4, b5, -⟩ := g4 _ (g5 y hy).1
      refine ext x y h1 h3 ?_ h2 h4 h5
      exact hG.uniq a5 a4 a2.symm (by change G.Adj (u₂ y) (u₃ x); rw [h2]; exact b4)
        (by change G.Adj (u₂ y) (u₁ x); rw [h3]; exact b2.symm)
  have l1 : S₁.card ≤ (Five.lost G).card * k * k * k := by
    refine tgt S₁ z u₁ u₀ u₂ u₃ u₀ u₀ u₀ (fun _ q => q) (fun _ q _ => q) (fun _ _ r => r) ?_ ?_
    · intro x hx
      obtain ⟨hx, hl⟩ := mem_filter.1 hx
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := g4 _ (g5 x hx).1
      exact ⟨hl, a1.symm, a2, a4⟩
    · intro x hx y hy h1 h2 h3 h4 h5
      exact ext x y h3 h2 h4 h5 (hw x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 h1 h3) h1
  have l2 : S₂.card ≤ (Five.lost G).card * k * k * k := by
    refine tgt S₂ z u₂ u₃ u₁ u₀ u₀ u₀ u₀ (fun _ q => q) (fun _ q _ => q) (fun _ _ r => r) ?_ ?_
    · intro x hx
      obtain ⟨hx, hl⟩ := mem_filter.1 hx
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := g4 _ (g5 x hx).1
      exact ⟨hl, a4, a2.symm, a1.symm⟩
    · intro x hx y hy h1 h2 h3 h4 h5
      exact ext x y h5 h4 h2 h3 (hw x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 h1 h5) h1
  have l3 : S₃.card ≤ (Five.lost G).card * k * k * k := by
    refine tgt S₃ z u₃ u₂ u₁ u₀ u₀ u₀ u₀ (fun _ q => q) (fun _ _ r => r) (fun _ _ r => r) ?_ ?_
    · intro x hx
      obtain ⟨hx, -, hl⟩ := mem_filter.1 hx
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := g4 _ (g5 x hx).1
      exact ⟨hl, a4.symm, a2.symm, a1.symm⟩
    · intro x hx y hy h1 h2 h3 h4 h5
      exact ext x y h5 h4 h3 h2 (hw x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 h1 h5) h1
  have l4 : S₄.card ≤ (Five.lost G).card * k * k * k := by
    refine tgt S₄ z u₄ u₀ u₃ u₂ u₀ u₀ u₀ (fun _ q => q) (fun _ q _ => q) (fun _ _ r => r) ?_ ?_
    · intro x hx
      obtain ⟨hx, hn, hl⟩ := mem_filter.1 hx
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := g4 _ (g5 x hx).1
      have := exc hn (b03 x hx).1 (b03 x hx).2
      exact ⟨hl, this.1, this.2, a4.symm⟩
    · intro x hx y hy h1 _ h3 h4 h5
      have hx := (mem_filter.1 hx).1
      have hy := (mem_filter.1 hy).1
      exact ext x y h3 (hu1 x hx y hy h3 h5) h5 h4 (hw x hx y hy h1 h3) h1
  let Tg := T5.filter fun x => ¬ Lost G (u₀ x) (u₃ x) ∧ ¬ Lost G (z x) (u₁ x) ∧ ¬ Lost G (z x) (u₂ x) ∧
    ¬ Lost G (z x) (u₃ x) ∧ ¬ Lost G (z x) (u₄ x)
  have hsub : T5 ⊆ Tg ∪ (S₀ ∪ (S₁ ∪ (S₂ ∪ (S₃ ∪ S₄)))) := by
    intro x hx
    simp only [Tg, S₀, S₁, S₂, S₃, S₄, mem_union, mem_filter, hx, true_and]
    tauto
  have hg : Tg.card ≤ (Wh G).card := by
    refine card_le_card_of_injOn (fun x => (z x, build G (u₀ x) (u₁ x) (u₂ x) (u₃ x) (w x) (z x))) ?_ ?_
    · intro x hx
      obtain ⟨hx, n0, n1, n2, n3, n4⟩ := mem_filter.1 hx
      obtain ⟨hx1, hx2, hx3⟩ := g5 x hx
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := g4 _ hx1
      have e0 := exc n0 (b03 x hx).1 (b03 x hx).2
      have e1 := exc n1 (hx3 1).1 (hx3 1).2
      have e2 := exc n2 (hx3 2).1 (hx3 2).2
      have e3 := exc n3 (hx3 3).1 (hx3 3).2
      have e4 := exc n4 (hx3 4).1 (hx3 4).2
      have v0 := hx3 0; have v1 := hx3 1; have v2 := hx3 2; have v3 := hx3 3; have v4 := hx3 4
      change G.Adj (u₀ x) (u₁ x) at a1
      change G.Adj (u₁ x) (u₂ x) at a2
      change u₂ x ≠ u₀ x at a3
      change G.Adj (u₂ x) (u₃ x) at a4
      change u₃ x ≠ u₁ x at a5
      change G.Adj (u₀ x) (w x) at a6
      change G.Adj (w x) (z x) at hx2
      change z x ≠ u₀ x ∧ ¬ G.Adj (z x) (u₀ x) at v0
      change z x ≠ u₁ x ∧ ¬ G.Adj (z x) (u₁ x) at v1
      change z x ≠ u₂ x ∧ ¬ G.Adj (z x) (u₂ x) at v2
      change z x ≠ u₃ x ∧ ¬ G.Adj (z x) (u₃ x) at v3
      change z x ≠ com G (u₀ x) (u₃ x) ∧ ¬ G.Adj (z x) (com G (u₀ x) (u₃ x)) at v4
      change G.Adj (com G (z x) (com G (u₀ x) (u₃ x))) (z x) ∧
        G.Adj (com G (z x) (com G (u₀ x) (u₃ x))) (com G (u₀ x) (u₃ x)) at e4
      rw [mem_coe, mem_Wh]
      simp only [build]
      generalize com G (z x) (com G (u₀ x) (u₃ x)) = w4 at *
      generalize com G (u₀ x) (u₃ x) = y4 at *
      generalize com G (z x) (u₁ x) = w1 at *
      generalize com G (z x) (u₂ x) = w2 at *
      generalize com G (z x) (u₃ x) = w3 at *
      generalize u₀ x = y0 at *
      generalize u₁ x = y1 at *
      generalize u₂ x = y2 at *
      generalize u₃ x = y3 at *
      generalize w x = w0 at *
      generalize z x = c at *
      have Tr : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
      have Uq : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
      have d03 : y0 ≠ y3 := by rintro rfl; exact Tr a1 a2 a4
      have d14 : y1 ≠ y4 := by rintro rfl; exact Tr a2 a4 e0.2.symm
      have d24 : y2 ≠ y4 := by rintro rfl; exact Tr a1 a2 e0.1
      refine ⟨mem_homs.2 ?_, Function.Injective.sumElim ?_ ?_ ?_, ?_⟩
      · rintro (t | i)
        · change Fin 5 at t
          fin_cases t
          exacts [a1, a2, a4, e0.2.symm, e0.1]
        · fin_cases i
          exacts [a6, e1.2.symm, e2.2.symm, e3.2.symm, e4.2.symm]
      · have k01 : w0 ≠ w1 := by rintro rfl; exact Tr a6.symm a1 e1.2.symm
        have k12 : w1 ≠ w2 := by rintro rfl; exact Tr e1.2 a2 e2.2.symm
        have k23 : w2 ≠ w3 := by rintro rfl; exact Tr e2.2 a4 e3.2.symm
        have k34 : w3 ≠ w4 := by rintro rfl; exact Tr e3.2 e0.2.symm e4.2.symm
        have k40 : w4 ≠ w0 := by rintro rfl; exact Tr e4.2 e0.1 a6
        have k02 : w0 ≠ w2 := by rintro rfl; exact v1.2 (Uq a3 e2.2 a6.symm a2 a1.symm ▸ hx2.symm)
        have k13 : w1 ≠ w3 := by rintro rfl; exact v2.2 (Uq a5 e3.2 e1.2 a4 a2.symm ▸ e1.1.symm)
        have k24 : w2 ≠ w4 := by rintro rfl; exact v3.2 (Uq d24 e2.2 e4.2 a4.symm e0.2.symm ▸ e2.1.symm)
        have k30 : w3 ≠ w0 := by rintro rfl; exact v4.2 (Uq d03 a6.symm e3.2 e0.1 e0.2 ▸ e3.1.symm)
        have k41 : w4 ≠ w1 := by rintro rfl; exact v0.2 (Uq d14 e1.2 e4.2 a1 e0.1.symm ▸ e1.1.symm)
        exact inj_five k01 k02 k30.symm k40.symm k12 k13 k41.symm k23 k24 k34
      · have q01 := a1.ne; have q12 := a2.ne; have q23 := a4.ne; have q43 := e0.2.ne; have q40 := e0.1.ne
        exact inj_five q01 a3.symm d03 q40.symm q12 a5.symm d14 q23 d24 q43.symm
      · intro i t h
        change Fin 5 at t
        have hz : ∀ i : Fin 5, G.Adj c ((![w0, w1, w2, w3, w4] : Fin 5 → V) i) := by
          intro i; fin_cases i
          exacts [hx2.symm, e1.1.symm, e2.1.symm, e3.1.symm, e4.1.symm]
        have h1 := hz i
        rw [h] at h1
        fin_cases t
        exacts [v0.2 h1, v1.2 h1, v2.2 h1, v3.2 h1, v4.2 h1]
      · intro i; fin_cases i
        exacts [hx2.symm, e1.1.symm, e2.1.symm, e3.1.symm, e4.1.symm]
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      exact ext x y (congrFun h2 (.inr (0 : Fin 5))) (congrFun h2 (.inr (1 : Fin 5))) (congrFun h2 (.inr (2 : Fin 5)))
        (congrFun h2 (.inr (3 : Fin 5))) (congrFun h2 (.inl 0)) h1
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _)) _)) _)) _))
  calc _ ≤ T1.card * (k - 1) * (k - 1) * (k - 2) * (k - 10) := by gcongr
    _ ≤ T2.card * (k - 1) * (k - 2) * (k - 10) := by gcongr
    _ ≤ T3.card * (k - 2) * (k - 10) := by gcongr
    _ ≤ T4.card * (k - 10) := by gcongr
    _ ≤ T5.card := c5
    _ ≤ _ := by omega

/-- Two attached pentagons with the same centre and roots. -/
def F₃ (σ τ : Equiv.Perm (Fin 5)) : Fin 5 ⊕ ((ZMod 5 ⊕ Fin 5) ⊕ (ZMod 5 ⊕ Fin 5)) →
    (Unit ⊕ (Fin 5 ⊕ ZMod 5 ⊕ ZMod 5)) × (Unit ⊕ (Fin 5 ⊕ ZMod 5 ⊕ ZMod 5))
  | .inl i => (.inl (), .inr (.inl i))
  | .inr e => (.inr (F₂ 2 5 5 σ τ e).1, .inr (F₂ 2 5 5 σ τ e).2)

theorem pos_surj : ∀ t : ZMod 5, ∃ i, pos 2 5 5 i = t := by decide

/-- The centre is not on the pentagon or among the roots. -/
theorem centre_notin (hG : Five G k) {c : V} {f : Fin 5 ⊕ ZMod 5 → V} (h : (c, f) ∈ Wh G) : ∀ x, f x ≠ c := by
  obtain ⟨h1, h2, h3⟩ := mem_Wh.1 h
  have h1 := mem_homs.1 h1
  simp only at h1 h2 h3
  rintro (i | t) hx
  · exact (h3 i).ne hx.symm
  · obtain ⟨i, hi⟩ := pos_surj (t + 1)
    have h4 := h1 (.inl t)
    have h5 := h1 (.inr i)
    change G.Adj (f (.inr t)) (f (.inr (t + 1))) at h4
    change G.Adj (f (.inr (pos 2 5 5 i))) (f (.inl i)) at h5
    rw [hi] at h5
    rw [hx] at h4
    exact hG.tri h4 h5 (h3 i).symm

open Classical in
/-- Maps of two different overlapping pentagons with the same centre and roots. -/
noncomputable def TwoW (G : SimpleGraph V) (σ τ : Equiv.Perm (Fin 5)) : Finset (Unit ⊕ (Fin 5 ⊕ ZMod 5 ⊕ ZMod 5) → V) :=
  univ.filter fun f => (fun x => f (.inr x)) ∈ Two 2 5 5 G σ τ ∧ ∀ i, G.Adj (f (.inl ())) (f (.inr (.inl i)))

theorem mem_TwoW {σ τ : Equiv.Perm (Fin 5)} {f : Unit ⊕ (Fin 5 ⊕ ZMod 5 ⊕ ZMod 5) → V} : f ∈ TwoW G σ τ ↔
    (fun x => f (.inr x)) ∈ Two 2 5 5 G σ τ ∧ ∀ i, G.Adj (f (.inl ())) (f (.inr (.inl i))) := by simp [TwoW]

theorem twoW_card (hG : Five G k) (hk : 1 ≤ k) (hg : 5 ≤ G.egirth) (hn : Fintype.card V ≤ 2 * k ^ 2)
    (hcore : ∀ W : Finset V, W.card ≤ 16 → ¬ IsCore 2 G W) (σ τ : Equiv.Perm (Fin 5)) :
    (TwoW G σ τ).card ≤ 16 ^ 16 * 2 ^ 16 * k ^ 6 := by
  classical
  have hcX : Fintype.card (Unit ⊕ (Fin 5 ⊕ ZMod 5 ⊕ ZMod 5)) = 16 := by
    simp [ZMod.card]
  have h1 := hom_count (F₃ σ τ) (D := 2) (B := 2) (s := 16) (t := 6) le_rfl hk (by exact_mod_cast hg) hn
    (fun v => by
      rw [← SimpleGraph.neighborFinset_eq_filter, hG.card_nb]; omega) (by norm_num) hcore
    hcX.le (TwoW G σ τ) ?_ ?_
  · rwa [hcX] at h1
  · intro f hf
    obtain ⟨h2, h3⟩ := mem_TwoW.1 hf
    have h2 := (mem_filter.1 h2).2
    have ha := mem_homs.1 h2.1.1
    have hb := mem_homs.1 h2.2.1.1
    rintro (i | ((t | i) | (t | i)))
    exacts [h3 i, ha (.inl t), ha (.inr i), hb (.inl t), hb (.inr i)]
  · intro f hf
    obtain ⟨h2, h3⟩ := mem_TwoW.1 hf
    set g : Fin 5 ⊕ ZMod 5 ⊕ ZMod 5 → V := fun x => f (.inr x) with hgd
    obtain ⟨-, ⟨ha0, ha⟩, ⟨hb0, hb⟩, hsh, hne⟩ := mem_filter.1 h2
    have hw := weight₂ (D := 2) le_rfl (by norm_num) (by norm_num) ha hb
      (fun i => ⟨σ.symm (τ i), by simp [fstC, sndC]⟩) hsh hne
    have wa : (f (.inl ()), fstC σ g) ∈ Wh G := mem_Wh.2 ⟨ha0, ha, fun i => h3 (σ i)⟩
    have wb : (f (.inl ()), sndC τ g) ∈ Wh G := mem_Wh.2 ⟨hb0, hb, fun i => h3 (τ i)⟩
    have na := centre_notin hG wa
    have nb := centre_notin hG wb
    have e1 : (univ.image f).card ≤ (univ.image (fstC σ g) ∪ univ.image (sndC τ g)).card + 1 := by
      have : univ.image f ⊆ insert (f (.inl ())) (univ.image (fstC σ g) ∪ univ.image (sndC τ g)) := by
        intro v hv
        obtain ⟨u | i | t | t, -, rfl⟩ := mem_image.1 hv
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ (mem_image.2 ⟨.inl (σ.symm i), mem_univ _, by simp [fstC, hgd]⟩))
        · exact mem_insert_of_mem (mem_union_left _ (mem_image.2 ⟨.inr t, mem_univ _, rfl⟩))
        · exact mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨.inr t, mem_univ _, rfl⟩))
      exact (card_le_card this).trans (card_insert_le _ _)
    set N := univ.image fun i : Fin 5 => s(f (.inl ()), g (.inl i)) with hN
    have hNc : N.card = 5 := by
      rw [hN, card_image_of_injective]
      · simp
      · intro i j hij
        have h4 : g (.inl i) = g (.inl j) := by
          rcases Sym2.eq_iff.1 hij with ⟨_, h⟩ | ⟨h, h'⟩
          · exact h
          · rw [h', ← h]
        have h5 : fstC σ g (.inl (σ.symm i)) = fstC σ g (.inl (σ.symm j)) := by simpa [fstC] using h4
        exact σ.symm.injective (Sum.inl_injective (ha h5))
    have hd : Disjoint (Ed 2 5 5 (fstC σ g) ∪ Ed 2 5 5 (sndC τ g)) N := by
      rw [disjoint_right]
      intro e he he'
      obtain ⟨i, -, rfl⟩ := mem_image.1 he
      rcases mem_union.1 he' with h | h
      · obtain ⟨e, -, h⟩ := mem_image.1 h
        rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨_, h⟩ <;> exact na _ h
      · obtain ⟨e, -, h⟩ := mem_image.1 h
        rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nb _ h
    have e2 : (Ed 2 5 5 (fstC σ g) ∪ Ed 2 5 5 (sndC τ g)).card + 5 ≤
        (univ.image fun e => s(f (F₃ σ τ e).1, f (F₃ σ τ e).2)).card := by
      refine (Nat.add_le_add_left hNc.ge _).trans ?_
      rw [← card_union_of_disjoint hd]
      refine card_le_card (union_subset (union_subset ?_ ?_) ?_)
      · intro e he
        obtain ⟨t | i, -, rfl⟩ := mem_image.1 he
        exacts [mem_image.2 ⟨.inr (.inl (.inl t)), mem_univ _, rfl⟩, mem_image.2 ⟨.inr (.inl (.inr i)), mem_univ _, rfl⟩]
      · intro e he
        obtain ⟨t | i, -, rfl⟩ := mem_image.1 he
        exacts [mem_image.2 ⟨.inr (.inr (.inl t)), mem_univ _, rfl⟩, mem_image.2 ⟨.inr (.inr (.inr i)), mem_univ _, rfl⟩]
      · intro e he
        obtain ⟨i, -, rfl⟩ := mem_image.1 he
        exact mem_image.2 ⟨.inl i, mem_univ _, rfl⟩
    omega

/-- Two disjoint pentagons on the same centre and roots give a dense piece on 16 vertices. -/
theorem dense_two (hG : Five G k) {c : V} {z : Fin 5 → V} {p q : Equiv.Perm (Fin 5) × (Fin 5 ⊕ ZMod 5 → V)}
    (hp : (c, p.2) ∈ Wh G) (hq : (c, q.2) ∈ Wh G) (rp : root p = z) (rq : root q = z) (hd : ¬ Meet p q) :
    HasDense G 16 := by
  classical
  have hne2 : ∀ t : ZMod 5, t + 1 ≠ t - 1 := by decide
  have tp : ∀ i, G.Adj c (z i) := fun i => by rw [← rp]; exact (mem_Wh.1 hp).2.2 _
  have hzi : Function.Injective z := by
    rw [← rp]; intro i j h
    exact p.1.symm.injective (Sum.inl_injective ((mem_Wh.1 hp).2.1 h))
  set S := insert c (univ.image z ∪ ((univ.image fun t : ZMod 5 => p.2 (.inr t)) ∪
    univ.image fun t : ZMod 5 => q.2 (.inr t))) with hS
  have mc : c ∈ S := mem_insert_self _ _
  have mz : ∀ i, z i ∈ S := fun i => mem_insert_of_mem (mem_union_left _ (mem_image.2 ⟨i, mem_univ _, rfl⟩))
  have mp : ∀ t, p.2 (.inr t) ∈ S := fun t =>
    mem_insert_of_mem (mem_union_right _ (mem_union_left _ (mem_image.2 ⟨t, mem_univ _, rfl⟩)))
  have mq : ∀ t, q.2 (.inr t) ∈ S := fun t =>
    mem_insert_of_mem (mem_union_right _ (mem_union_right _ (mem_image.2 ⟨t, mem_univ _, rfl⟩)))
  have ring : ∀ r : Equiv.Perm (Fin 5) × (Fin 5 ⊕ ZMod 5 → V), (c, r.2) ∈ Wh G → root r = z →
      (∀ t, r.2 (.inr t) ∈ S) → ∀ t, Three G S (r.2 (.inr t)) := by
    intro r hr hz hm t
    obtain ⟨h1, h2, -⟩ := mem_Wh.1 hr
    have h1 := mem_homs.1 h1
    obtain ⟨i, hi⟩ := pos_surj t
    have a1 := h1 (.inl t)
    have a2 := h1 (.inl (t - 1))
    have a3 := h1 (.inr i)
    change G.Adj (r.2 (.inr t)) (r.2 (.inr (t + 1))) at a1
    change G.Adj (r.2 (.inr (t - 1))) (r.2 (.inr (t - 1 + 1))) at a2
    change G.Adj (r.2 (.inr (pos 2 5 5 i))) (r.2 (.inl i)) at a3
    rw [sub_add_cancel] at a2
    have a4 : ∀ u, r.2 (.inr u) ≠ r.2 (.inl i) := fun u h => absurd (h2 h) (by simp)
    rw [hi] at a3
    refine ⟨r.2 (.inr (t + 1)), r.2 (.inr (t - 1)), r.2 (.inl i), hm _, hm _, ?_, a1, a2.symm, a3, ?_, a4 _, a4 _⟩
    · rw [root_apply, hz]; exact mz _
    · exact fun h => hne2 t (Sum.inr_injective (h2 h))
  have hook : ∀ r : Equiv.Perm (Fin 5) × (Fin 5 ⊕ ZMod 5 → V), (c, r.2) ∈ Wh G → root r = z →
      ∀ i, ∃ t, G.Adj (z i) (r.2 (.inr t)) := by
    intro r hr hz i
    have h1 := (mem_homs.1 (mem_Wh.1 hr).1 (.inr (r.1.symm i))).symm
    change G.Adj (r.2 (.inl (r.1.symm i))) _ at h1
    rw [root_apply, hz, Equiv.apply_symm_apply] at h1
    exact ⟨_, h1⟩
  refine hasDense_of_three S ⟨c, mc⟩ ?_ ?_
  · refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (by simp : _ ≤ 5)) ((card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (by simp [ZMod.card] : _ ≤ 5)) (card_image_le.trans (by simp [ZMod.card] : _ ≤ 5)))))) 1)
  · intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact ⟨z 0, z 1, z 2, mz _, mz _, mz _, tp _, tp _, tp _, hzi.ne (by decide), hzi.ne (by decide), hzi.ne (by decide)⟩
    · rcases mem_union.1 hv with hv | hv
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
        obtain ⟨t, ht⟩ := hook p hp rp i
        obtain ⟨t', ht'⟩ := hook q hq rq i
        exact ⟨c, _, _, mc, mp t, mq t', (tp i).symm, ht, ht', (centre_notin hG hp _).symm, (centre_notin hG hq _).symm,
          fun h => hd ⟨t, t', h⟩⟩
      · rcases mem_union.1 hv with hv | hv <;> obtain ⟨t, -, rfl⟩ := mem_image.1 hv
        exacts [ring p hp rp mp t, ring q hq rq mq t]

theorem main (hG : Five G k) (hk : 1 ≤ k) (hg : 5 ≤ G.egirth) (hn : Fintype.card V ≤ 2 * k ^ 2)
    (hD : ¬ HasDense G 16) :
    120 * (Wh G).card ≤ 10 * (Fintype.card V * k ^ 5) + 14400 * (16 ^ 16 * 2 ^ 16 * k ^ 6) := by
  classical
  have hcore : ∀ W : Finset V, W.card ≤ 16 → ¬ IsCore 2 G W := fun W hW h => hD ⟨W, h.1, hW, h.three⟩
  let X := Equiv.Perm (Fin 5) × (V × (Fin 5 ⊕ ZMod 5 → V))
  let u : X → Equiv.Perm (Fin 5) × (Fin 5 ⊕ ZMod 5 → V) := fun p => (p.1, p.2.2)
  let key : X → V × (Fin 5 → V) := fun p => (p.2.1, root (u p))
  set Q : Finset X := (univ : Finset (Equiv.Perm (Fin 5))) ×ˢ Wh G with hQ
  have hQc : Q.card = 120 * (Wh G).card := by
    rw [hQ, card_product, card_univ, Fintype.card_perm, Fintype.card_fin]; simp [Nat.factorial]
  have hQm : ∀ p ∈ Q, (p.2.1, (u p).2) ∈ Wh G := fun p hp => (mem_product.1 hp).2
  let Cl : X → X → Prop := fun p p' => p' ∈ Q ∧ key p' = key p ∧ Meet (u p') (u p) ∧
    ¬ Ed 2 5 5 (u p').2 ⊆ Ed 2 5 5 (u p).2
  set Bad := Q.filter fun p => ∃ p', Cl p p' with hBad
  set Good := Q.filter fun p => ¬ ∃ p', Cl p p' with hGood
  have hsplit : Bad.card + Good.card = Q.card := card_filter_add_card_filter_not _
  have hBadc : Bad.card ≤ 14400 * (16 ^ 16 * 2 ^ 16 * k ^ 6) := by
    have hex : ∀ p ∈ Bad, ∃ p', Cl p p' := fun p hp => (mem_filter.1 hp).2
    choose! q hq using hex
    have e1 : ∀ p : Equiv.Perm (Fin 5) × (Fin 5 ⊕ ZMod 5 → V), ∀ b : ZMod 5 → V,
        fstC p.1 (Sum.elim (root p) (Sum.elim (fun t => p.2 (.inr t)) b)) = p.2 := by
      intro p b; funext x
      rcases x with i | t
      · simp [fstC, root]
      · rfl
    have e2 : ∀ p p' : Equiv.Perm (Fin 5) × (Fin 5 ⊕ ZMod 5 → V), ∀ b : ZMod 5 → V, root p' = root p →
        sndC p'.1 (Sum.elim (root p) (Sum.elim b (fun t => p'.2 (.inr t)))) = p'.2 := by
      intro p p' b hr; funext x
      rcases x with i | t
      · rw [← hr]; simp [sndC, root]
      · rfl
    have h1 : Bad.card ≤ ((univ : Finset (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 5))).sigma
        fun st => TwoW G st.1 st.2).card := by
      refine card_le_card_of_injOn (fun p => ⟨(p.1, (q p).1), Sum.elim (fun _ => p.2.1)
        (Sum.elim (root (u p)) (Sum.elim (fun t => (u p).2 (.inr t)) (fun t => (u (q p)).2 (.inr t))))⟩) ?_ ?_
      · intro p hp
        rw [mem_coe] at hp ⊢
        have H := hq p hp
        have h2 := H.1
        have h3 := H.2.1
        have h4 := H.2.2.1
        have h5 := H.2.2.2
        have h3' : root (u (q p)) = root (u p) := congrArg Prod.snd h3
        have hp1 := mem_Wh.1 (hQm p (mem_filter.1 hp).1)
        have hq1 := mem_Wh.1 (hQm _ h2)
        rw [mem_sigma]
        constructor
        · simp only [mem_univ]
        rw [mem_TwoW]
        refine ⟨?_, fun i => hp1.2.2 _⟩
        rw [Two, mem_filter]
        have E1 := e1 (u p) (fun t => (u (q p)).2 (.inr t))
        have E2 := e2 (u p) (u (q p)) (fun t => (u p).2 (.inr t)) h3'
        simp only [Sum.elim_inr]
        change _ ∧ ((fstC (u p).1 _ ∈ _ ∧ _) ∧ (sndC (u (q p)).1 _ ∈ _ ∧ _) ∧ _)
        refine ⟨mem_univ _, ?_⟩
        erw [E1, E2]
        exact ⟨⟨hp1.1, hp1.2.1⟩, ⟨hq1.1, hq1.2.1⟩, h4, h5⟩
      · intro p hp p' hp' heq
        simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at heq
        obtain ⟨⟨h1, -⟩, h2⟩ := heq
        have h3 : p.2.1 = p'.2.1 := congrFun h2 (.inl ())
        have h4 := congrArg (fun f => fun x => f (Sum.inr x)) h2
        simp only [Sum.elim_inr] at h4
        have h5 := e1 (u p) (fun t => (u (q p)).2 (.inr t))
        have h6 := e1 (u p') (fun t => (u (q p')).2 (.inr t))
        have h7 : (u p).1 = (u p').1 := h1
        have h8 : (u p).2 = (u p').2 := by rw [← h5, ← h6, h7]; exact congrArg _ h4
        exact Prod.ext h1 (Prod.ext h3 h8)
    refine h1.trans ?_
    rw [card_sigma]
    refine (sum_le_card_nsmul _ _ _ fun st _ => twoW_card hG hk hg hn hcore st.1 st.2).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, smul_eq_mul, show Nat.factorial 5 = 120 by decide]
  have hGoodc : Good.card ≤ 10 * (Fintype.card V * k ^ 5) := by
    by_contra hcon
    push Not at hcon
    set Ks := (univ : Finset V).sigma fun c => Fintype.piFinset fun _ : Fin 5 => G.neighborFinset c with hKs
    have hcd : Ks.card = Fintype.card V * k ^ 5 := by
      rw [hKs, card_sigma_const _ _ (k ^ 5) fun c _ => ?_, card_univ]
      rw [Fintype.card_piFinset]; simp only [hG.card_nb]; simp
    obtain ⟨z, _, hz⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := Good) (t := Ks) (f := fun p => (⟨(key p).1, (key p).2⟩ : Σ _ : V, Fin 5 → V)) (n := 10)
      (fun p hp => by
        rw [hKs, mem_sigma]
        refine ⟨mem_univ _, Fintype.mem_piFinset.2 fun i => ?_⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact (mem_Wh.1 (hQm p (mem_filter.1 hp).1)).2.2 _) (by rw [hcd, mul_comm]; exact hcon)
    set S := Good.filter fun p => (⟨(key p).1, (key p).2⟩ : Σ _ : V, Fin 5 → V) = z with hS
    have hSQ : ∀ p ∈ S, p ∈ Q ∧ p.2.1 = z.1 ∧ root (u p) = z.2 ∧ ¬ ∃ p', Cl p p' := fun p hp => by
      have h1 := mem_filter.1 hp
      refine ⟨(mem_filter.1 h1.1).1, congrArg Sigma.fst h1.2, ?_, (mem_filter.1 h1.1).2⟩
      have := h1.2
      obtain ⟨z1, z2⟩ := z
      simp only [Sigma.mk.injEq, heq_eq_eq] at this
      exact this.2
    have hui : Set.InjOn u S := by
      intro p hp q hq h
      have h1 := (hSQ p hp).2.1.trans (hSQ q hq).2.1.symm
      obtain ⟨h2, h3⟩ := Prod.mk.inj (show (p.1, p.2.2) = (q.1, q.2.2) from h)
      exact Prod.ext h2 (Prod.ext h1 h3)
    have hmk : ∀ p ∈ S, ∀ q ∈ S, key q = key p := fun p hp q hq =>
      Prod.ext ((hSQ q hq).2.1.trans (hSQ p hp).2.1.symm) ((hSQ q hq).2.2.1.trans (hSQ p hp).2.2.1.symm)
    obtain ⟨g, hg1, hg2⟩ := greedy S (fun p q => Meet (u p) (u q)) (fun a b ⟨t, t', h⟩ => ⟨t', t, h.symm⟩) 10
      (fun p hp => by
        have hinj := (mem_Wh.1 (hQm p (hSQ p hp).1)).2.1
        rw [← card_image_of_injOn (hui.mono (filter_subset _ _))]
        refine class_card (D := 2) (h := 5) (L := 5) le_rfl (by norm_num) (by norm_num) (by norm_num) (u p) hinj _ ?_ univ
          (fun _ _ _ _ => mem_univ _)
        intro q' hq'
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hq'
        rw [mem_filter] at hq
        refine ⟨(mem_Wh.1 (hQm q (hSQ q hq.1).1)).2.1, congrArg Prod.snd (hmk p hp q hq.1), ?_⟩
        by_contra h1
        obtain ⟨t, t', h2⟩ := hq.2
        exact (hSQ p hp).2.2.2 ⟨q, (hSQ q hq.1).1, hmk p hp q hq.1, ⟨t', t, h2.symm⟩, h1⟩) 1 (by simpa using hz)
    have s0 := hSQ _ (hg1 0 (by omega))
    have s1 := hSQ _ (hg1 1 le_rfl)
    have w0 := hQm _ s0.1
    have w1 := hQm _ s1.1
    rw [s0.2.1] at w0
    rw [s1.2.1] at w1
    exact hD (dense_two hG w0 w1 s0.2.2.1 s1.2.2.1 (hg2 0 (by omega) 1 le_rfl (by omega)))
  omega

end Wheel

open Wheel in
/-- **Sixteen vertices.** For every `ε < 11/60` and all large `k`, a `k`-regular graph of girth at least five on at
most `(1 + ε) k²` vertices has a nonempty set of at most 16 vertices, each with three neighbours in the set. -/
theorem dense_sixteen (ε : ℝ) (hε : ε < 11 / 60) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsRegularOfDegree k → 5 ≤ G.egirth →
    (Fintype.card V : ℝ) ≤ (1 + ε) * (k : ℝ) ^ 2 → HasDense G 16 := by
  have hδ : 0 < 110 - 600 * ε := by linarith
  set c : ℝ := 1680 + 14400 * (16 ^ 16 * 2 ^ 16) with hc
  refine ⟨⌈c / (110 - 600 * ε)⌉₊ + 11, fun k hk V _ _ _ G _ hreg hg hn => ?_⟩
  by_contra hD
  have hG := Five.of_girth hreg hg
  have hk10 : 10 ≤ k := by omega
  have hkR : (10 : ℝ) ≤ k := by exact_mod_cast hk10
  have hn2 : Fintype.card V ≤ 2 * k ^ 2 := by
    have : (Fintype.card V : ℝ) ≤ 2 * (k : ℝ) ^ 2 := hn.trans (by gcongr; linarith)
    exact_mod_cast this
  have h1 := main hG (by omega) hg hn2 hD
  have h2 := lower hG hk10
  have h3 := hG.card_lost
  have hn0 : 0 < Fintype.card V := Fintype.card_pos
  have h4 : 1 + k + k * (k - 1) ≤ Fintype.card V :=
    Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans h3) hn0
  have h1' : (120 : ℝ) * (Wh G).card ≤ 10 * ((Fintype.card V : ℝ) * (k : ℝ) ^ 5) +
      14400 * (16 ^ 16 * 2 ^ 16 * (k : ℝ) ^ 6) := by exact_mod_cast h1
  have s1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have s2 : ((k - 2 : ℕ) : ℝ) = k - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have s10 : ((k - 10 : ℕ) : ℝ) = k - 10 := by rw [Nat.cast_sub (by omega)]; simp
  have h2' : (Fintype.card V : ℝ) * k * (k - 1) * (k - 1) * (k - 2) * (k - 10) ≤
      (Wh G).card + 5 * ((Five.lost G).card * k * k * k) := by
    rw [← s1, ← s2, ← s10]; exact_mod_cast h2
  have h3' : ((Five.lost G).card : ℝ) + Fintype.card V * (1 + k + k * (k - 1)) ≤ Fintype.card V * Fintype.card V := by
    rw [← s1]; exact_mod_cast h3
  have h4' : 1 + (k : ℝ) + k * (k - 1) ≤ Fintype.card V := by rw [← s1]; exact_mod_cast h4
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn0
  generalize (Fintype.card V : ℝ) = N at *
  generalize ((Five.lost G).card : ℝ) = l at *
  generalize ((Wh G).card : ℝ) = w at *
  generalize hx : (k : ℝ) = x at *
  have a1 : l ≤ N * (ε * x ^ 2) := by
    have : l ≤ N * (N - (1 + x + x * (x - 1))) := by linarith
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hN.le)
    linarith
  have a2 : l * x * x * x ≤ N * (ε * x ^ 5) := by
    have := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ x ^ 3)
    calc _ = l * x ^ 3 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have a3 : N * (x ^ 5 - 14 * x ^ 4) ≤ N * x * (x - 1) * (x - 1) * (x - 2) * (x - 10) := by
    have : x ^ 5 - 14 * x ^ 4 ≤ x * (x - 1) * (x - 1) * (x - 2) * (x - 10) := by
      have h : 0 ≤ x * (45 * x ^ 2 - 52 * x + 20) := mul_nonneg (by linarith) (by nlinarith)
      nlinarith [h]
    calc _ ≤ N * (x * (x - 1) * (x - 1) * (x - 2) * (x - 10)) := mul_le_mul_of_nonneg_left this hN.le
      _ = _ := by ring
  have a4 : x ^ 6 ≤ N * x ^ 4 := by
    have : x ^ 2 ≤ N := by nlinarith
    calc x ^ 6 = x ^ 2 * x ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  have a5 : (N * x ^ 4) * ((110 - 600 * ε) * x) ≤ (N * x ^ 4) * c := by
    rw [hc]; nlinarith [a1, a2, a3, a4, h1', h2']
  have a6 : (110 - 600 * ε) * x ≤ c := le_of_mul_le_mul_left a5 (by positivity)
  have a7 : c / (110 - 600 * ε) < x := by
    have h9 := Nat.le_ceil (c / (110 - 600 * ε))
    have h10 : ((⌈c / (110 - 600 * ε)⌉₊ : ℕ) : ℝ) < k := by exact_mod_cast (show _ < k by omega)
    rw [← hx]; linarith
  rw [div_lt_iff₀ hδ] at a7
  linarith
end DensePieces
