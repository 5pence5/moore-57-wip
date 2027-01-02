import Field3

/-!
# Over a field every configuration closes
-/

open Finset Classical Configuration Configuration.ProjectivePlane Matrix

set_option linter.unusedSectionVars false

namespace DesarguesGap

variable {P L K : Type*} [Membership P L] [ProjectivePlane P L] [Field K]
  {pt : P → Fin 3 → K} {ln : L → Fin 3 → K}

theorem not_fail (H : Coord (fun (x : P) (m : L) => x ∈ m) pt ln) {C A A' X Y : P} {l : L} :
    ¬ Fail C l A A' X Y := by
  rintro ⟨v, hX, hY, hXY, hh⟩
  have mem : ∀ {x : P} {m : L}, x ∈ m ↔ ln m ⬝ᵥ pt x = 0 := fun {x m} => H.mem x m
  obtain ⟨a, b, e⟩ := H.span C A A' (jn L C A) (jl v.AC) (jr v.AC) v.col v.AC
  -- `pt A' = a C + b A`
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at e
    exact v.AC' (H.inj _ _ _ e).symm
  have lA : ln l ⬝ᵥ pt A ≠ 0 := fun h => v.nA (mem.2 h)
  have lA' : ln l ⬝ᵥ pt A' ≠ 0 := fun h => v.nA' (mem.2 h)
  set t : K := a / (b * (ln l ⬝ᵥ pt A)) with ht
  let T : (Fin 3 → K) → Fin 3 → K := fun x => x + (t * (ln l ⬝ᵥ x)) • pt C
  have dT : ∀ z x : Fin 3 → K, z ⬝ᵥ T x = z ⬝ᵥ x + t * (ln l ⬝ᵥ x) * (z ⬝ᵥ pt C) := by
    intro z x
    simp only [T, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have Tlin : ∀ (α β : K) x y, T (α • x + β • y) = α • T x + β • T y := by
    intro α β x y
    ext i
    simp only [T, dotProduct_add, dotProduct_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    ring
  have Tfix : ∀ x, ln l ⬝ᵥ x = 0 → T x = x := by
    intro x hx
    simp only [T, hx, mul_zero, zero_smul, add_zero]
  have TA : ∀ z : Fin 3 → K, z ⬝ᵥ pt A' = b * (z ⬝ᵥ T (pt A)) := by
    intro z
    rw [dT, e, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ht]
    field_simp
    ring
  have h1 : 1 + t * (ln l ⬝ᵥ pt C) ≠ 0 := by
    intro h
    apply lA'
    rw [TA, dT]
    linear_combination (b * (ln l ⬝ᵥ pt A)) * h
  have lT : ∀ x, ln l ⬝ᵥ x ≠ 0 → ln l ⬝ᵥ T x ≠ 0 := by
    intro x hx h
    rw [dT] at h
    exact mul_ne_zero hx h1 (by linear_combination h)
  have key : ∀ X, Off C l A X → ∃ X', img C l A A' X = X' ∧ X' ∉ l ∧ ∀ z : Fin 3 → K, z ⬝ᵥ T (pt X) = 0 ↔ z ⬝ᵥ pt X' = 0 := by
    intro X hX
    have lX : ln l ⬝ᵥ pt X ≠ 0 := fun h => hX.1 (mem.2 h)
    have nT : T (pt X) ≠ 0 := by
      intro h
      have := lT _ lX
      rw [h, dotProduct_zero] at this
      exact this rfl
    obtain ⟨X', k, hk, hX'⟩ := H.surj _ nT
    have hz : ∀ z : Fin 3 → K, z ⬝ᵥ T (pt X) = 0 ↔ z ⬝ᵥ pt X' = 0 := by
      intro z
      rw [hX', dotProduct_smul, smul_eq_mul, mul_eq_zero]
      exact ⟨Or.inr, fun h => h.resolve_left hk⟩
    have hAX := hX.ax v
    have n1 : jn L A X ≠ l := nel (jl hAX) v.nA
    have w1 := ml (P := P) n1
    have w2 := mr (P := P) n1
    set w := mt P (jn L A X) l
    have hw : w ≠ A' := nep w2 v.nA'
    refine ⟨X', img_eq v hX w2 w1 (jl hw) (jr hw) ?_ ?_, fun h => lT _ lX ((hz _).2 (mem.1 h)), hz⟩
    · rw [mem, ← hz, dT, mem.1 (jr (hX.cx v)), mem.1 (jl (hX.cx v)), mul_zero, add_zero]
    · obtain ⟨α, β, e2⟩ := H.span A X w _ (jl hAX) (jr hAX) w1 hAX
      have hβ : β ≠ 0 := by
        rintro rfl
        rw [zero_smul, add_zero] at e2
        exact v.nA (H.inj _ _ _ e2 ▸ w2)
      have e3 := Tfix _ (mem.1 w2)
      rw [e2, Tlin] at e3
      have e4 : ln (jn L w A') ⬝ᵥ (α • T (pt A) + β • T (pt X)) = 0 := by rw [e3, ← e2]; exact mem.1 (jl hw)
      have e5 := mem.1 (jr (L := L) hw)
      rw [TA] at e5
      have e5 := (mul_eq_zero.1 e5).resolve_left hb
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, e5, smul_zero, zero_add, smul_eq_mul] at e4
      rw [mem, ← hz]
      exact (mul_eq_zero.1 e4).resolve_left hβ
  obtain ⟨X', i1, x1, x2⟩ := key X hX
  obtain ⟨Y', i2, y1, y2⟩ := key Y hY
  rw [i1, i2] at hh
  have hne : X ≠ Y := by rintro rfl; exact hXY (jr (hX.cx v))
  have n1 : jn L X Y ≠ l := nel (jl hne) hX.1
  have w1 := ml (P := P) n1
  have w2 := mr (P := P) n1
  set w := mt P (jn L X Y) l
  have hw : w ≠ X' := nep w2 x1
  obtain ⟨α, β, e2⟩ := H.span X Y w _ (jl hne) (jr hne) w1 hne
  have hβ : β ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at e2
    exact hX.1 (H.inj _ _ _ e2 ▸ w2)
  refine hh ⟨jn L w X', jr hw, ?_, jl hw⟩
  have e3 := Tfix _ (mem.1 w2)
  rw [e2, Tlin] at e3
  have e4 : ln (jn L w X') ⬝ᵥ (α • T (pt X) + β • T (pt Y)) = 0 := by rw [e3, ← e2]; exact mem.1 (jl hw)
  have e5 := (x2 _).2 (mem.1 (jr (L := L) hw))
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, e5, smul_zero, zero_add, smul_eq_mul] at e4
  rw [mem, ← y2]
  exact (mul_eq_zero.1 e4).resolve_left hβ

theorem not_fail_iso {P L K : Type*} [Membership P L] [ProjectivePlane P L] [Field K] [Fintype K] (e : P ≃ PK K) (f : L ≃ PK K)
    (h : ∀ (x : P) (m : L), x ∈ m ↔ IK K (e x) (f m)) {C A A' X Y : P} {l : L} : ¬ Fail C l A A' X Y := by
  have H := coord_K K
  refine not_fail (K := K) (pt := fun x => (e x).rep) (ln := fun m => (f m).rep) ⟨fun x m => (h x m).trans (H.mem _ _), fun x y k hk => e.injective (H.inj _ _ k hk), fun v hv => ?_,
    fun x w y m hx hw hy hne => H.span _ _ _ (f m) ((h x m).1 hx) ((h w m).1 hw) ((h y m).1 hy) (e.injective.ne hne)⟩
  obtain ⟨x, k, hk, hx⟩ := H.surj v hv
  exact ⟨e.symm x, k, hk, by rw [e.apply_symm_apply]; exact hx⟩

end DesarguesGap
