import HamExp.Stage
import HamExp.Switch

/-! The fixed skeleton: gadgets, and the paths between them and to the end layers. -/
open Finset
namespace HamExp
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- names of the small parts on one side: end layers, starting edges, the two families of
reservoirs, spare parts, and groups of `M` for the inner layers -/
abbrev Role (M N1 N2 J sp T0 : ℕ) :=
  Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1) ⊕ (Fin J × Fin N2) ⊕ Fin sp ⊕ (Fin T0 × Fin M)

variable {M N1 N2 J sp T0 : ℕ}
abbrev rE (i : Fin (3*M+1)) : Role M N1 N2 J sp T0 := .inl i
abbrev rU (i : Fin (3*M+1)) : Role M N1 N2 J sp T0 := .inr (.inl i)
abbrev r1 (j : Fin J) (i : Fin N1) : Role M N1 N2 J sp T0 := .inr (.inr (.inl (j, i)))
abbrev r2 (j : Fin J) (i : Fin N2) : Role M N1 N2 J sp T0 := .inr (.inr (.inr (.inl (j, i))))

/-- both sides cut into good small parts of size `e` -/
structure Sys (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (β δ η : ℝ)
    (e M N1 N2 J sp T0 : ℕ) (P Q : Role M N1 N2 J sp T0 → Finset V) : Prop where
  hXY : Disjoint X Y
  iX : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y
  iY : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y
  hP : ∀ ρ, P ρ ⊆ X
  hQ : ∀ ρ, Q ρ ⊆ Y
  dP : ∀ ρ ρ', ρ ≠ ρ' → Disjoint (P ρ) (P ρ')
  dQ : ∀ ρ ρ', ρ ≠ ρ' → Disjoint (Q ρ) (Q ρ')
  good : ∀ ρ ρ', Good G β δ η e (P ρ) (Q ρ')
  degX : ∀ v ∈ X, ∀ ρ, |(dg G v (Q ρ) : ℝ) - β * e| ≤ β * e / 4
  degY : ∀ v ∈ Y, ∀ ρ, |(dg G v (P ρ) : ℝ) - β * e| ≤ β * e / 4
  hβ : 0 < β
  hδ0 : 0 < δ
  hδ : δ ≤ 1
  hη0 : 0 ≤ η
  hη : η ≤ δ / 64
  he : 0 < e
  hM : 0 < M
  hJ : Fintype.card V < 2 ^ J

/-- parts which hold the ends of the later paths -/
def emb3 : Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1) → Role M N1 N2 J sp T0
  | .inl i => rE i
  | .inr (.inl i) => rU i
  | .inr (.inr p) => r1 p.1 p.2

/-- the vertices joined by the paths of the second stage -/
abbrev Ωt (k : ℕ) (r : Fin k → ℕ) := (Σ i : Fin k, Fin (r i - 2)) ⊕ Fin (k-1) ⊕ (Fin k × Bool) ⊕ Bool

/-- start of a path, as a place on a gadget -/
def pa {k : ℕ} (hk : 0 < k) (r : Fin k → ℕ) : Ωt k r → Fin k × ℕ
  | .inl ⟨i, κ⟩ => (i, 2 * κ.1 + 3)
  | .inr (.inl j) => (⟨j.1, by omega⟩, 1)
  | .inr (.inr (.inl (i, true))) => (i, 2)
  | .inr (.inr (.inl (i, false))) => (i, d4 (r i))
  | .inr (.inr (.inr true)) => (⟨0, hk⟩, 0)
  | .inr (.inr (.inr false)) => (⟨k-1, by omega⟩, 1)

/-- end of a path when it is on a gadget -/
def pb {k : ℕ} (r : Fin k → ℕ) : (Σ i : Fin k, Fin (r i - 2)) ⊕ Fin (k-1) → Fin k × ℕ
  | .inl ⟨i, κ⟩ => (i, if κ.1 + 3 < r i then 2 * κ.1 + 6 else 2 * r i - 1)
  | .inr j => (⟨j.1 + 1, by omega⟩, 0)

lemma d4_cases {r : ℕ} (hr : 2 ≤ r) : (r = 2 ∧ d4 r = 3) ∨ (3 ≤ r ∧ d4 r = 4) := by
  unfold d4; split_ifs <;> omega

lemma pa_lt {k : ℕ} (hk : 0 < k) {r : Fin k → ℕ} (hr : ∀ i, 2 ≤ r i) (ω : Ωt k r) :
    (pa hk r ω).2 < 2 * r (pa hk r ω).1 := by
  rcases ω with ⟨i, κ⟩ | j | ⟨i, _ | _⟩ | _ | _ <;> simp only [pa]
  · have := κ.2; omega
  · have := hr ⟨j.1, by omega⟩; omega
  · have := d4_cases (hr i); omega
  · have := hr i; omega
  · have := hr ⟨k-1, by omega⟩; omega
  · have := hr ⟨0, hk⟩; omega

lemma pb_lt {k : ℕ} {r : Fin k → ℕ} (hr : ∀ i, 2 ≤ r i) (ω) : (pb r ω).2 < 2 * r (pb r ω).1 := by
  rcases ω with ⟨i, κ⟩ | j <;> simp only [pb]
  · have := κ.2; split_ifs <;> omega
  · have := hr ⟨j.1 + 1, by omega⟩; omega

lemma pa_inj {k : ℕ} (hk : 0 < k) {r : Fin k → ℕ} (hr : ∀ i, 2 ≤ r i) : Function.Injective (pa hk r) := by
  rintro (⟨i, κ⟩ | j | ⟨i, _ | _⟩ | _ | _) (⟨i', κ'⟩ | j' | ⟨i', _ | _⟩ | _ | _) h <;>
    simp only [pa, Prod.mk.injEq, Fin.ext_iff] at h <;> obtain ⟨h1, h2⟩ := h
  all_goals first
    | rfl
    | (exfalso; omega)
    | (have e1 := d4_cases (hr i); exfalso; omega)
    | (have e1 := d4_cases (hr i'); exfalso; omega)
    | (obtain rfl := Fin.ext h1; first | rfl | (obtain rfl := Fin.ext (show κ.1 = κ'.1 by omega); rfl))
    | (have := κ.2; have e1 := d4_cases (hr i'); have := congrArg r (Fin.ext h1); exfalso; omega)
    | (have := κ'.2; have e1 := d4_cases (hr i); have := congrArg r (Fin.ext h1); exfalso; omega)

lemma pb_inj {k : ℕ} {r : Fin k → ℕ} : Function.Injective (pb r) := by
  rintro (⟨i, κ⟩ | j) (⟨i', κ'⟩ | j') h <;> simp only [pb, Prod.mk.injEq, Fin.ext_iff] at h <;>
    obtain ⟨h1, h2⟩ := h
  · obtain rfl := Fin.ext h1
    have := κ.2; have := κ'.2
    have : κ.1 = κ'.1 := by split_ifs at h2 <;> omega
    obtain rfl := Fin.ext this; rfl
  · have := κ.2; exfalso; split_ifs at h2; omega
  · have := κ'.2; exfalso; split_ifs at h2; omega
  · congr 2; exact Fin.ext (by omega)

lemma pa_pb {k : ℕ} (hk : 0 < k) {r : Fin k → ℕ} (hr : ∀ i, 2 ≤ r i) (ω ω') : pa hk r ω ≠ pb r ω' := by
  rcases ω with ⟨i, κ⟩ | j | ⟨i, _ | _⟩ | _ | _ <;> rcases ω' with ⟨i', κ'⟩ | j' <;> intro h <;>
    simp only [pa, pb, Prod.mk.injEq, Fin.ext_iff] at h <;> obtain ⟨h1, h2⟩ := h
  all_goals first
    | omega
    | (have := κ.2; have := κ'.2; have := congrArg r (Fin.ext h1); split_ifs at h2 <;> omega)
    | (have := κ'.2; split_ifs at h2 <;> omega)
    | (have := κ'.2; have e1 := d4_cases (hr i); have := congrArg r (Fin.ext h1); split_ifs at h2 <;> omega)
    | (have e1 := d4_cases (hr i); omega)

/-- every place on a gadget is used -/
lemma place_used {k : ℕ} (hk : 0 < k) {r : Fin k → ℕ} (hr : ∀ i, 2 ≤ r i) (i : Fin k) {x : ℕ}
    (hx : x < 2 * r i) : (∃ ω, pa hk r ω = (i, x)) ∨ ∃ ω, pb r ω = (i, x) := by
  have hri := hr i
  have hd := d4_cases hri
  by_cases h0 : x = 0
  · subst h0
    by_cases hi : i.1 = 0
    · left; exact ⟨.inr (.inr (.inr true)), by simp only [pa, Prod.mk.injEq, and_true]; exact Fin.ext hi.symm⟩
    · right; exact ⟨.inr ⟨i.1 - 1, by omega⟩, by simp only [pb, Prod.mk.injEq, and_true]; exact Fin.ext (by simp; omega)⟩
  by_cases h1 : x = 1
  · subst h1; left
    by_cases hi : i.1 = k - 1
    · exact ⟨.inr (.inr (.inr false)), by simp only [pa, Prod.mk.injEq, and_true]; exact Fin.ext hi.symm⟩
    · exact ⟨.inr (.inl ⟨i.1, by omega⟩), by simp only [pa]⟩
  by_cases h2 : x = 2
  · subst h2; left; exact ⟨.inr (.inr (.inl (i, true))), rfl⟩
  by_cases h4 : x = d4 (r i)
  · subst h4; left; exact ⟨.inr (.inr (.inl (i, false))), rfl⟩
  by_cases hl : x = 2 * r i - 1
  · right
    refine ⟨.inl ⟨i, ⟨r i - 3, by omega⟩⟩, ?_⟩
    simp only [pb, Prod.mk.injEq, true_and]; rw [ite_eq_right (by omega)]; omega
  by_cases ho : x % 2 = 1
  · left
    refine ⟨.inl ⟨i, ⟨(x - 3) / 2, by omega⟩⟩, ?_⟩
    simp only [pa, Prod.mk.injEq, true_and]; omega
  · right
    refine ⟨.inl ⟨i, ⟨(x - 6) / 2, by omega⟩⟩, ?_⟩
    simp only [pb, Prod.mk.injEq, true_and]; rw [ite_eq_left (by omega)]; omega

lemma chord_used {k : ℕ} (hk : 0 < k) {r : Fin k → ℕ} (i : Fin k) {x y : ℕ} (h : chord (r i) x y) :
    ∃ q : (Σ i : Fin k, Fin (r i - 2)), pa hk r (.inl q) = (i, x) ∧ pb r (.inl q) = (i, y) := by
  rcases h with ⟨j, h1, h2, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
  · refine ⟨⟨i, ⟨j - 1, by omega⟩⟩, ?_, ?_⟩
    · simp only [pa, Prod.mk.injEq, true_and]; omega
    · simp only [pb, Prod.mk.injEq, true_and]; rw [ite_eq_left (by omega)]; omega
  · refine ⟨⟨i, ⟨r i - 3, by omega⟩⟩, ?_, ?_⟩
    · simp only [pa, Prod.mk.injEq, true_and]; omega
    · simp only [pb, Prod.mk.injEq, true_and]; rw [ite_eq_right (by omega)]

end HamExp
