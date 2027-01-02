import Countable.Example
/-! # Graphs whose last line is forced or impossible -/
set_option linter.unusedSectionVars false
namespace Countable
open Finset Classical

/-- For large `p` there is a shift `σ` so that the line `s t` of `F` cannot be `b + b' = a a' + σ` when all other lines are `b + b' = a a'`,
if the values of `a` are different. For instance, the other lines may force `b + b' = a a'` at `s t`, and then `σ = 1` will do. -/
def Forced {U : Type} (F : SimpleGraph U) (s t : U) : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p → ∃ σ : ZMod p, ∀ a b : U → ZMod p, Function.Injective a →
    (∀ u v, F.Adj u v → ¬ ((u = s ∧ v = t) ∨ (u = t ∧ v = s)) → b u + b v = a u * a v) → b s + b t ≠ a s * a t + σ

/-- The same for infinitely many primes only. This is all that is needed. -/
def ForcedOften {U : Type} (F : SimpleGraph U) (s t : U) : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ ∃ σ : ZMod p, ∀ a b : U → ZMod p, Function.Injective a →
    (∀ u v, F.Adj u v → ¬ ((u = s ∧ v = t) ∨ (u = t ∧ v = s)) → b u + b v = a u * a v) → b s + b t ≠ a s * a t + σ

theorem Forced.often {U : Type} {F : SimpleGraph U} {s t : U} (h : Forced F s t) : ForcedOften F s t := by
  obtain ⟨P, h⟩ := h
  intro N
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (P + N)
  exact ⟨p, pp, by omega, h p pp (by omega)⟩

theorem ForcedOften.lift {U W : Type} {F₀ : SimpleGraph U} {F : SimpleGraph W} {s t : U} (h : ForcedOften F₀ s t) (f : U → W) (hf : Function.Injective f)
    (ha : ∀ i j, F₀.Adj i j → F.Adj (f i) (f j)) : ForcedOften F (f s) (f t) := by
  intro N
  obtain ⟨p, pp, hp, h⟩ := h N
  refine ⟨p, pp, hp, h.imp fun σ h a b inj e => h (a ∘ f) (b ∘ f) (inj.comp hf) fun u v uv n => e _ _ (ha u v uv) ?_⟩
  simpa only [hf.eq_iff] using n

theorem forced_core {W : Type} [Fintype W] {F : SimpleGraph W} (hF : NoFour F) {s₀ t₀ : W} (st : F.Adj s₀ t₀) (fo : ForcedOften F s₀ t₀) : ¬ IsCountable F := by
  have : Nonempty W := ⟨s₀⟩
  set h := Fintype.card W
  have h0 : 0 < h := Fintype.card_pos
  have h0' : (0 : ℝ) < h := by exact_mod_cast h0
  intro cnt
  obtain ⟨δ, δ0, H⟩ := cnt ((1 / (2 * h : ℝ)) ^ h / 2) (by positivity)
  obtain ⟨p, pp, hp, fo⟩ := fo (2 * h + ⌈(h : ℝ) ^ 4 / δ ^ 2⌉₊)
  have := Fact.mk pp
  have p0 : (0 : ℝ) < p := by exact_mod_cast pp.pos
  have pδ : (h : ℝ) ^ 4 ≤ δ ^ 2 * p := by
    have : (h : ℝ) ^ 4 / δ ^ 2 ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_left _ _).trans hp)
    rw [div_le_iff₀ (by positivity)] at this; linarith
  obtain ⟨c, hc⟩ := classes (W := W) p
  obtain ⟨σ, fo⟩ := fo
  let s : W → W → ZMod p := fun u v => if (u = s₀ ∧ v = t₀) ∨ (u = t₀ ∧ v = s₀) then σ else 0
  have hs : ∀ u v, s u v = s v u := fun u v => by simp only [s]; congr 1; exact propext ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩
  have cV : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 2 := by rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  have sV : √(Fintype.card (ZMod p × ZMod p) : ℝ) = p := by rw [cV]; exact Real.sqrt_sq p0.le
  have key := H (ZMod p × ZMod p) (sheared F c s hs) (weight F c) (sheared_noFour hF c s hs) (fun l => by
      induction l with | mk x y => ?_
      simp only [weight, Sym2.lift_mk]; split_ifs <;> norm_num) (fun A B => by
      rw [sV, cV]
      have b := sheared_close F c s hs A B
      have e : ∀ X Y : ℝ, X / (p : ℝ) ^ 3 - Y / ((p : ℝ) ^ 2) ^ 2 = (X - Y / p) / (p : ℝ) ^ 3 := fun X Y => by field_simp
      rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) ^ 3), div_le_iff₀ (by positivity)]
      refine b.trans ?_
      have : √((p : ℝ) ^ 5) * (h : ℝ) ^ 2 ≤ δ * (p : ℝ) ^ 3 := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have := mul_le_mul_of_nonneg_left pδ (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 5)
        calc _ = (p : ℝ) ^ 5 * (h : ℝ) ^ 4 := by ring
          _ ≤ _ := this
          _ = _ := by ring
      linarith) (fun w => univ.filter fun x => c x.1 = w)
  have empty : ((Fintype.piFinset fun w => univ.filter fun x : ZMod p × ZMod p => c x.1 = w).filter fun φ => ∀ u v, F.Adj u v → (sheared F c s hs).Adj (φ u) (φ v)) = ∅ := by
    refine filter_eq_empty_iff.2 fun φ hφ hom => ?_
    rw [Fintype.mem_piFinset] at hφ
    have q : ∀ w, c (φ w).1 = w := fun w => (mem_filter.1 (hφ w)).2
    have a : ∀ u v, F.Adj u v → (φ u).2 + (φ v).2 = (φ u).1 * (φ v).1 + s u v := fun u v uv => by
      have := (hom u v uv).2; rwa [q, q] at this
    have l := a _ _ st
    refine fo (fun w => (φ w).1) (fun w => (φ w).2) (fun u v e => by rw [← q u, ← q v]; exact congrArg c e) (fun u v uv n => by
      rw [a u v uv]; simp only [s, ite_eq_right n, add_zero]) ?_
    have one : s s₀ t₀ = σ := by simp [s]
    rw [one] at l; exact l
  rw [empty, card_empty, Nat.cast_zero, zero_div, cV] at key
  have full : ∑ φ ∈ Fintype.piFinset (fun w => univ.filter fun x : ZMod p × ZMod p => c x.1 = w), ∏ l ∈ F.edgeFinset, weight F c (l.map φ) =
      (Fintype.piFinset (fun w => univ.filter fun x : ZMod p × ZMod p => c x.1 = w)).card := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun φ hφ => ?_
    rw [Fintype.mem_piFinset] at hφ
    rw [Nat.cast_one]
    refine prod_eq_one fun l hl => ?_
    induction l with | mk u v => ?_
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hl
    have q : ∀ w, c (φ w).1 = w := fun w => (mem_filter.1 (hφ w)).2
    simp [weight, q, hl]
  have size : ((p : ℝ) ^ 2 / (2 * h)) ^ h ≤ (Fintype.piFinset (fun w => univ.filter fun x : ZMod p × ZMod p => c x.1 = w)).card := by
    have e0 : ((p : ℝ) ^ 2 / (2 * h)) ^ h = ∏ _w : W, (p : ℝ) ^ 2 / (2 * h) := by rw [prod_const, card_univ]
    rw [Fintype.card_piFinset, Nat.cast_prod, e0]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => ?_
    have e1 : (univ.filter fun x : ZMod p × ZMod p => c x.1 = w) = (univ.filter fun a => c a = w) ×ˢ univ := by ext; simp
    rw [e1, card_product, card_univ, ZMod.card, Nat.cast_mul]
    have h1 : (p : ℝ) / (2 * h) ≤ (univ.filter fun a => c a = w).card := by
      refine le_trans ?_ (by exact_mod_cast hc w : ((p / h : ℕ) : ℝ) ≤ _)
      have h2 : p < (p / h + 1) * h := by rw [add_mul, one_mul]; have := Nat.div_add_mod p h; have := Nat.mod_lt p h0; nlinarith
      have h3 : 1 ≤ p / h := (Nat.one_le_div_iff h0).2 (by omega)
      have h4 : (p : ℝ) < ((p / h : ℕ) + 1) * h := by exact_mod_cast h2
      have h5 : (1 : ℝ) ≤ (p / h : ℕ) := by exact_mod_cast h3
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc (p : ℝ) ^ 2 / (2 * h) = p / (2 * h) * p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 p0.le
  rw [full] at key
  have q : (1 / (2 * h : ℝ)) ^ h ≤ ((Fintype.piFinset (fun w => univ.filter fun x : ZMod p × ZMod p => c x.1 = w)).card : ℝ) / ((p : ℝ) ^ 2) ^ h := by
    rw [le_div_iff₀ (by positivity), ← mul_pow]
    refine le_trans (le_of_eq ?_) size
    congr 1; ring
  have : 0 < (1 / (2 * h : ℝ)) ^ h := by positivity
  linarith

/-- **If all edges but one force the last one, a graph without 4-cycles is not countable,** and neither is any larger graph without 4-cycles. -/
theorem often_not_countable {U W : Type} [Fintype W] {F₀ : SimpleGraph U} {F : SimpleGraph W} (hF : NoFour F) (hP : F₀.IsContained F)
    {s t : U} (st : F₀.Adj s t) (fo : ForcedOften F₀ s t) : ¬ IsCountable F := by
  obtain ⟨f⟩ := hP
  have ha : ∀ i j, F₀.Adj i j → F.Adj (f i) (f j) := fun i j h => f.toHom.map_adj h
  exact forced_core hF (ha s t st) (fo.lift f f.injective ha)

theorem forced_not_countable {U W : Type} [Fintype W] {F₀ : SimpleGraph U} {F : SimpleGraph W} (hF : NoFour F) (hP : F₀.IsContained F)
    {s t : U} (st : F₀.Adj s t) (fo : Forced F₀ s t) : ¬ IsCountable F := often_not_countable hF hP st fo.often

/-- The graph with the given list of edges. -/
def ofList {n : ℕ} (l : List (Fin n × Fin n)) (h : ∀ q ∈ l, q.1 ≠ q.2) : SimpleGraph (Fin n) where
  Adj i j := (i, j) ∈ l ∨ (j, i) ∈ l
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i hi => by rcases hi with hi | hi <;> exact h _ hi rfl⟩

instance {n : ℕ} (l : List (Fin n × Fin n)) (h) : DecidableRel (ofList l h).Adj := fun i j => inferInstanceAs (Decidable ((i, j) ∈ l ∨ (j, i) ∈ l))

theorem ofList_noFour {n : ℕ} {l : List (Fin n × Fin n)} {h}
    (k : ∀ x a, (ofList l h).Adj x a → ∀ y, (ofList l h).Adj y a → x ≠ y → ∀ b, (ofList l h).Adj x b → (ofList l h).Adj y b → a = b) : NoFour (ofList l h) :=
  fun x y a b ne xa ya xb yb => k x a xa y ya ne b xb yb
/-- All lines but one force the last one. -/
theorem forced_of {U : Type} {F : SimpleGraph U} {s t : U} (h : ∀ p : ℕ, p.Prime → ∀ a b : U → ZMod p, Function.Injective a →
    (∀ u v, F.Adj u v → ¬ ((u = s ∧ v = t) ∨ (u = t ∧ v = s)) → b u + b v = a u * a v) → b s + b t = a s * a t) : Forced F s t := by
  refine ⟨0, fun p pp _ => ⟨1, fun a b inj e l => ?_⟩⟩
  have := Fact.mk pp
  rw [h p pp a b inj e] at l
  exact one_ne_zero (left_eq_add.1 l)

end Countable
