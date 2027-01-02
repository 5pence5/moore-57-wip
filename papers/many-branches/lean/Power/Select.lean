/-
Choosing vectors so that finitely many nontrivial linear equations fail.
-/
import Power.Transfer

open Finset
set_option linter.unusedSectionVars false

namespace Power

/-- The event `P` determines one coordinate from the others. -/
def Pins {W T : Type} [DecidableEq W] (P : (W → T) → Prop) : Prop :=
  ∃ w, ∀ x t t', P (Function.update x w t) → P (Function.update x w t') → t = t'

theorem Pins.card {W T : Type} [DecidableEq W] [Fintype W] [Fintype T] [DecidableEq T]
    {P : (W → T) → Prop} [DecidablePred P] (h : Pins P) :
    Fintype.card T * (univ.filter P).card ≤ Fintype.card (W → T) := by
  obtain ⟨w, h⟩ := h
  rw [← Finset.card_univ (α := T), ← Finset.card_product, ← Finset.card_univ (α := W → T)]
  refine Finset.card_le_card_of_injOn (fun p => Function.update p.2 w p.1) (by simp) ?_
  rintro ⟨t, x⟩ hx ⟨t', x'⟩ hx' e
  simp only [coe_product, coe_univ, coe_filter, Set.mem_prod, Set.mem_univ, mem_univ, true_and,
    Set.mem_ofPred_eq] at hx hx' e
  have e1 : t = t' := by simpa using congrFun e w
  have e2 : x' = Function.update x w (x' w) := by
    funext v
    by_cases hv : v = w
    · subst hv; simp
    · have := congrFun e v
      simp only [Function.update_of_ne hv] at this ⊢
      exact this.symm
  have e3 : x w = x' w := h x _ _ (by simpa using hx) (by rw [← e2]; exact hx')
  refine Prod.ext e1 ?_
  simp only
  rw [e2, ← e3, Function.update_eq_self]

theorem exists_avoid {W T A : Type} [DecidableEq W] [Fintype W] [Fintype T] [Nonempty T] [Fintype A]
    (P : A → (W → T) → Prop) (h : ∀ a, Pins (P a)) (hc : Fintype.card A < Fintype.card T) :
    ∃ x, ∀ a, ¬P a x := by
  classical
  by_contra hn
  push Not at hn
  have h1 : (univ : Finset (W → T)) ⊆ univ.biUnion fun a => univ.filter (P a) := by
    intro x _
    obtain ⟨a, ha⟩ := hn x
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]; exact ⟨a, ha⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  have h3 : Fintype.card T * Fintype.card (W → T) ≤ Fintype.card A * Fintype.card (W → T) := by
    calc _ ≤ Fintype.card T * ∑ a, (univ.filter (P a)).card := Nat.mul_le_mul_left _ h2
      _ = ∑ a, Fintype.card T * (univ.filter (P a)).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _a : A, Fintype.card (W → T) := Finset.sum_le_sum fun a _ => (h a).card
      _ = _ := by simp
  exact absurd (Nat.le_of_mul_le_mul_right h3 Fintype.card_pos) (by omega)

theorem pins_of {W K T : Type} [DecidableEq W] [Field K] [AddCommGroup T] [Module K T]
    (F : (W → T) → T) (w : W) (k : K) (hk : k ≠ 0)
    (hF : ∀ x t, F (Function.update x w t) = k • t + F (Function.update x w 0)) :
    Pins fun x => F x = 0 := by
  refine ⟨w, fun x t t' h1 h2 => ?_⟩
  simp only at h1 h2
  rw [hF x t] at h1; rw [hF x t'] at h2
  have := add_right_cancel (h1.trans h2.symm)
  exact smul_right_injective T hk this

theorem pins_false {W T : Type} [DecidableEq W] [Nonempty W] {P : (W → T) → Prop} (h : ∀ x, ¬P x) :
    Pins P := ⟨Classical.arbitrary W, fun _ _ _ h1 => absurd h1 (h _)⟩

/-! ### The six classes of a transfer -/

variable {K B T I : Type} [Field K] [CharP K 2] [AddCommGroup B] [Module K B] [AddCommGroup T]
  [Module K T]

/-- Coefficients of `h`, `a₁`, `a₂`. -/
def co (r : K) (c : Fin 2 × Fin 3) (y : K) : Fin 3 → K :=
  (![![![0, r + y, 0], ![r + y, r + y, 0], ![y, r, 0]],
    ![![r, 0, r + y], ![y, 0, r + y], ![r + y, 0, r]]] : Fin 2 → Fin 3 → Fin 3 → K) c.1 c.2

def cst (r : K) (d d' D : T) (c : Fin 2 × Fin 3) (y : K) : T :=
  (![![r • d, r • d', r • d + y • (d + d')],
    ![r • d', r • D + y • (D + d), r • d' + y • (d' + D)]] : Fin 2 → Fin 3 → T) c.1 c.2

theorem tc_eq (s : I → K) (τ : Tr B T I) (c : Fin 2 × Fin 3) (y : K) :
    τ.tc s c y = co (s τ.i + s τ.j)⁻¹ c y 0 • τ.h + co (s τ.i + s τ.j)⁻¹ c y 1 • τ.a1 +
      co (s τ.i + s τ.j)⁻¹ c y 2 • τ.a2 + cst (s τ.i + s τ.j)⁻¹ τ.d τ.d' τ.D c y := by
  obtain ⟨a, b⟩ := c
  fin_cases a <;> fin_cases b <;>
    simp [Tr.tc, Tr.sw, Sw.ctr, Sw.w, rowOf, co, cst] <;> module

/-- A single class is free, or is `d / s` or `d' / s`. -/
theorem co_zero {r : K} (hr : r ≠ 0) (c : Fin 2 × Fin 3) (y : K) (h : ∀ m, co r c y m = 0) :
    c = (0, 0) ∨ c = (0, 1) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  clear h
  obtain ⟨a, b⟩ := c
  fin_cases a <;> fin_cases b <;> simp_all [co]

theorem co_eq {r : K} (hr : r ≠ 0) (c c' : Fin 2 × Fin 3) (y y' : K) (hc : c ≠ c')
    (h : ∀ m, co r c y m = co r c' y' m) :
    (c.1 = c'.1 ∧ (c.2 = 2 ∨ c'.2 = 2) ∧ (c.2 ≠ 2 → y = 0) ∧ (c'.2 ≠ 2 → y' = 0)) ∨
      (y = r ∧ y' = r ∧ ((c = (0, 0) ∧ c' = (0, 1)) ∨ (c = (0, 1) ∧ c' = (0, 0)) ∨
        (c = (1, 0) ∧ c' = (1, 1)) ∨ (c = (1, 1) ∧ c' = (1, 0)))) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  clear h
  have z : ∀ x : K, r + x = 0 ↔ x = r := fun x => by
    rw [CharTwo.add_eq_zero]; exact eq_comm
  have z' : ∀ x : K, 0 = r + x ↔ x = r := fun x => by rw [eq_comm, z]
  have w : ∀ x : K, r = r + x ↔ x = 0 := fun x => by rw [eq_comm]; simp
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := c'
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp_all [co]

/-- A transfer before its three free vectors are chosen. -/
structure Pre (B T I : Type) where
  i : I
  j : I
  al : B
  al' : B
  be : B
  d : T
  d' : T
  D : T

def Pre.mk' (π : Pre B T I) (x : Fin 3 → T) : Tr B T I :=
  ⟨π.i, π.j, π.al, π.al', π.be, π.d, π.d', π.D, x 0, x 1, x 2⟩

def Pre.r (s : I → K) (π : Pre B T I) : K := (s π.i + s π.j)⁻¹

/-- `d / s` and `d' / s`. -/
def Pre.tok (s : I → K) (π : Pre B T I) (b : Bool) : T := π.r s • (if b then π.d' else π.d)

theorem tc_mk (s : I → K) (π : Pre B T I) (x : Fin 3 → T) (c y) :
    (π.mk' x).tc s c y = ∑ m, co (π.r s) c y m • x m + cst (π.r s) π.d π.d' π.D c y := by
  rw [tc_eq, Fin.sum_univ_three]; rfl

theorem tc_tok {s : I → K} {π : Pre B T I} (hr : π.r s ≠ 0) (c y)
    (h : ∀ m, co (π.r s) c y m = 0) (x : Fin 3 → T) :
    ∃ b, (π.mk' x).tc s c y = π.tok s b := by
  rw [tc_mk]
  simp only [h, zero_smul, Finset.sum_const_zero, zero_add]
  rcases co_zero hr c y h with rfl | rfl
  · exact ⟨false, by simp [cst, Pre.tok]⟩
  · exact ⟨true, by simp [cst, Pre.tok]⟩

variable {Θ : Type} [Fintype Θ] [DecidableEq Θ] [Fintype K] [Fintype T]

theorem upd_same (x : Θ × Fin 3 → T) (θ : Θ) (m : Fin 3) (t : T) (k : Fin 3 → K) :
    ∑ n, k n • Function.update x (θ, m) t (θ, n) =
      k m • t + ∑ n, k n • Function.update x (θ, m) 0 (θ, n) := by
  rw [← Finset.add_sum_erase _ _ (mem_univ m),
    ← Finset.add_sum_erase (a := m) univ (fun n => k n • Function.update x (θ, m) 0 (θ, n)) (mem_univ m)]
  simp only [Function.update_self, smul_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have : (θ, n) ≠ (θ, m) := fun h => (Finset.ne_of_mem_erase hn) (congrArg Prod.snd h)
  rw [Function.update_of_ne this, Function.update_of_ne this]

theorem upd_ne (x : Θ × Fin 3 → T) {θ θ' : Θ} (h : θ' ≠ θ) (m : Fin 3) (t : T) (n : Fin 3) :
    Function.update x (θ, m) t (θ', n) = x (θ', n) :=
  Function.update_of_ne (fun e => h (congrArg Prod.fst e)) _ _

theorem stageB (s : I → K) (hs : Function.Injective s) (π : Θ → Pre B T I)
    (hij : ∀ θ, (π θ).i ≠ (π θ).j)
    (b0 : ∀ θ, ∀ c d : K, c • ((π θ).be + (π θ).al) = d • ((π θ).al + (π θ).al') → c = 0)
    (b1 : ∀ θ, ∀ c d : K, c • ((π θ).be + (π θ).al') = d • ((π θ).al + (π θ).al') → c = 0)
    (m : ℕ) (z : Fin m → T)
    (ht : Function.Injective fun a : Θ × Bool => (π a.1).tok s a.2)
    (hz : ∀ a : Θ × Bool, ∀ l, (π a.1).tok s a.2 ≠ z l)
    (hc : (6 * Fintype.card Θ * Fintype.card K) ^ 2 + 6 * Fintype.card Θ * Fintype.card K * m
      < Fintype.card T) :
    ∃ x : Θ → Fin 3 → T, Good s (fun θ => (π θ).mk' (x θ)) ∧
      ∀ θ c y l, ((π θ).mk' (x θ)).tc s c y ≠ z l := by
  classical
  have hr : ∀ θ, (π θ).r s ≠ 0 := fun θ =>
    inv_ne_zero fun h => hij θ (hs (CharTwo.add_eq_zero.1 h))
  let H := (Θ × (Fin 2 × Fin 3)) × K
  let F : H → (Θ × Fin 3 → T) → T := fun a x => ((π a.1.1).mk' fun n => x (a.1.1, n)).tc s a.1.2 a.2
  let ok : H → H → Prop := fun a b => a.1 = b.1 ∨ (a.1.1 = b.1.1 ∧ a.1.2.1 = b.1.2.1 ∧
    (a.1.2.2 = 2 ∨ b.1.2.2 = 2) ∧ (a.1.2.2 ≠ 2 → a.2 = 0) ∧ (b.1.2.2 ≠ 2 → b.2 = 0))
  let P : (H × H) ⊕ (H × Fin m) → (Θ × Fin 3 → T) → Prop := fun e x =>
    Sum.elim (fun p => ¬ok p.1 p.2 ∧ F p.1 x + F p.2 x = 0) (fun p => F p.1 x + z p.2 = 0) e
  have sub : ∀ {u v : T}, u + v = 0 ↔ u = v := fun {u v} => by
    have := eq_add_iff K (x := u) (y := v) (z := 0)
    rwa [zero_add] at this
  have Fs : ∀ (a : H) (m x t), F a (Function.update x (a.1.1, m) t) =
      co ((π a.1.1).r s) a.1.2 a.2 m • t + F a (Function.update x (a.1.1, m) 0) := by
    intro a m x t
    simp only [F, tc_mk]
    rw [upd_same, add_assoc]
  have Fn : ∀ (a : H) (θ m x t), a.1.1 ≠ θ → F a (Function.update x (θ, m) t) = F a x := by
    intro a θ m x t h
    simp only [F, upd_ne x h]
  have hP : ∀ e, Pins (P e) := by
    rintro (⟨a, b⟩ | ⟨a, l⟩)
    · by_cases hok : ok a b
      · have : Nonempty (Θ × Fin 3) := ⟨(a.1.1, 0)⟩
        exact pins_false fun x h => h.1 hok
      suffices Pins fun x => F a x + F b x = 0 by
        obtain ⟨w, hw⟩ := this
        exact ⟨w, fun x t t' h1 h2 => hw x t t' h1.2 h2.2⟩
      by_cases hθ : a.1.1 = b.1.1
      · by_cases hco : ∀ m, co ((π a.1.1).r s) a.1.2 a.2 m = co ((π a.1.1).r s) b.1.2 b.2 m
        · have hne : a.1.2 ≠ b.1.2 := fun h => hok (.inl (Prod.ext hθ h))
          rcases co_eq (hr a.1.1) _ _ _ _ hne hco with h | ⟨h1, h2, h3⟩
          · exact absurd (.inr ⟨hθ, h⟩) hok
          · have : Nonempty (Θ × Fin 3) := ⟨(a.1.1, 0)⟩
            refine pins_false fun x h => ?_
            rw [sub] at h
            simp only [F, tc_mk, ← hθ] at h
            simp only [hco] at h
            have h := add_left_cancel h
            have dn : (π a.1.1).r s • (π a.1.1).d ≠ (π a.1.1).r s • (π a.1.1).d' := fun e => by
              have := @ht (a.1.1, false) (a.1.1, true) (by simpa [Pre.tok] using e)
              simp at this
            rw [h1, h2] at h
            have e1 : ∀ (r : K) (D d : T), r • D + r • (D + d) = r • d := fun r D d => by
              rw [← smul_add, ← add_assoc, dbl (K := K), zero_add]
            rcases h3 with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v] at h <;>
              simp only [cst, Matrix.cons_val_zero, Matrix.cons_val_one, e1] at h
            · exact dn h
            · exact dn h.symm
            · exact dn h.symm
            · exact dn h
        · push Not at hco
          obtain ⟨m, hm⟩ := hco
          refine pins_of _ (a.1.1, m) (co ((π a.1.1).r s) a.1.2 a.2 m + co ((π a.1.1).r s) b.1.2 b.2 m)
            (fun h => hm (CharTwo.add_eq_zero.1 h)) fun x t => ?_
          have h2 := Fs b m x t
          rw [← hθ] at h2
          rw [Fs a m x t, h2, add_smul]; abel
      · by_cases ha : ∀ m, co ((π a.1.1).r s) a.1.2 a.2 m = 0
        · by_cases hb : ∀ m, co ((π b.1.1).r s) b.1.2 b.2 m = 0
          · have : Nonempty (Θ × Fin 3) := ⟨(a.1.1, 0)⟩
            refine pins_false fun x h => ?_
            rw [sub] at h
            obtain ⟨u, hu⟩ := tc_tok (hr a.1.1) _ _ ha fun n => x (a.1.1, n)
            obtain ⟨v, hv⟩ := tc_tok (hr b.1.1) _ _ hb fun n => x (b.1.1, n)
            have h9 : (a.1.1, u) = (b.1.1, v) := ht (hu.symm.trans (h.trans hv))
            exact hθ (Prod.mk.inj h9).1
          · push Not at hb
            obtain ⟨m, hm⟩ := hb
            refine pins_of _ (b.1.1, m) _ hm fun x t => ?_
            rw [Fs b m x t, Fn a _ _ _ _ hθ, Fn a _ _ _ _ hθ]; abel
        · push Not at ha
          obtain ⟨m, hm⟩ := ha
          refine pins_of _ (a.1.1, m) _ hm fun x t => ?_
          rw [Fs a m x t, Fn b _ _ _ _ (Ne.symm hθ), Fn b _ _ _ _ (Ne.symm hθ)]; abel
    · by_cases ha : ∀ m, co ((π a.1.1).r s) a.1.2 a.2 m = 0
      · have : Nonempty (Θ × Fin 3) := ⟨(a.1.1, 0)⟩
        refine pins_false fun x h => ?_
        obtain ⟨u, hu⟩ := tc_tok (hr a.1.1) _ _ ha fun n => x (a.1.1, n)
        exact hz (a.1.1, u) l (hu.symm.trans (sub.1 h))
      · push Not at ha
        obtain ⟨m, hm⟩ := ha
        refine pins_of _ (a.1.1, m) _ hm fun x t => ?_
        rw [Fs a m x t]; abel
  have cH : Fintype.card H = 6 * Fintype.card Θ * Fintype.card K := by
    simp only [H, Fintype.card_prod, Fintype.card_fin]; ring
  obtain ⟨x, hx⟩ := exists_avoid P hP (by
    simp only [Fintype.card_sum, Fintype.card_prod (α := H), cH, Fintype.card_fin]
    rwa [← sq])
  have hx1 : ∀ a b : H, ¬ok a b → F a x ≠ F b x := fun a b h e => hx (.inl (a, b)) ⟨h, sub.2 e⟩
  refine ⟨fun θ n => x (θ, n), ⟨fun θ => ⟨?_, b0 θ, b1 θ⟩, ?_⟩, ?_⟩
  · intro c c' y y' hne e
    by_contra hcon
    exact hx1 ((θ, c), y) ((θ, c'), y') (by
      rintro (h | h)
      · exact hne (congrArg Prod.snd h)
      · exact hcon h.2) e
  · intro θ θ' c c' y y' hne e
    exact hx1 ((θ, c), y) ((θ', c'), y') (by
      rintro (h | h)
      · exact hne (congrArg Prod.fst h)
      · exact hne h.1) e
  · intro θ c y l e
    exact hx (.inr (((θ, c), y), l)) (sub.2 e)

end Power
