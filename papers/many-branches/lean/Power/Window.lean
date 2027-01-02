/-
All parts together: the array with its inside graph.
-/
import Power.Tokens

open Finset
set_option linter.unusedSectionVars false

namespace Power

variable {K T : Type} [Field K] [CharP K 2] [AddCommGroup T] [Module K T]

theorem exists_off (x y : K × K) (h : x ≠ y) : ∃ b : K × K,
    (∀ c d : K, c • (b + x) = d • (x + y) → c = 0) ∧ (∀ c d : K, c • (b + y) = d • (x + y) → c = 0) := by
  have h0 : x + y ≠ 0 := fun e => h ((add_zero_iff (K := K)).1 e)
  obtain ⟨f, hf⟩ : ∃ f : K × K, ∀ c d : K, c • f = d • (x + y) → c = 0 := by
    by_cases h1 : (x + y).1 = 0
    · have h2 : (x + y).2 ≠ 0 := fun h2 => h0 (Prod.ext h1 h2)
      refine ⟨(1, 0), fun c d e => ?_⟩
      have := congrArg Prod.fst e
      rw [Prod.smul_fst, Prod.smul_fst, h1] at this
      simpa using this
    · refine ⟨(0, 1), fun c d e => ?_⟩
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, mul_one] at e1 e2
      have : d = 0 := (mul_eq_zero.1 e1.symm).resolve_right h1
      rw [e2, this, zero_mul]
  refine ⟨f + x, fun c d e => hf c d ?_, fun c d e => hf c (c + d) ?_⟩
  · rwa [add_add_self (K := K)] at e
  · rw [add_assoc, smul_add] at e
    rw [add_smul, ← e, add_comm (c • f), ← add_assoc, dbl (K := K), zero_add]

noncomputable def off (x y : K × K) : K × K := by
  classical exact if h : x ≠ y then (exists_off x y h).choose else 0

theorem off_spec (x y : K × K) (h : x ≠ y) :
    (∀ c d : K, c • (off x y + x) = d • (x + y) → c = 0) ∧
      (∀ c d : K, c • (off x y + y) = d • (x + y) → c = 0) := by
  unfold off; rw [dite_eq_left h]; exact (exists_off x y h).choose_spec

section Main
variable {n u : ℕ} (s : Fin (u + 1) → K) (al : Fin (n + 1) ≃ K × K) (x : W n u → T)

/-- Partial sums along a chain. -/
def Rr (i j : Fin (u + 1)) (l : Fin u) (k : ℕ) : T :=
  A x i (i.succAbove l) j (k + 1) + (s i + s j) • Zs (fun l => x (.inr l)) l k

noncomputable def pre (θ : Ix n u) : Pre (K × K) T (Fin (u + 1)) where
  i := θ.1.1.1.1
  j := θ.1.1.1.2
  al := al θ.2.castSucc
  al' := al θ.2.succ
  be := off (al θ.2.castSucc) (al θ.2.succ)
  d := Rr s x θ.1.1.1.1 θ.1.1.1.2 θ.1.2 θ.2
  d' := A x θ.1.1.1.1 (θ.1.1.1.1.succAbove θ.1.2) θ.1.1.1.2 (θ.2 + 1) +
    A x θ.1.1.1.1 (θ.1.1.1.1.succAbove θ.1.2) θ.1.1.1.2 (θ.2 + 2)
  D := (s θ.1.1.1.1 + s θ.1.1.1.2) • tgt (fun l => x (.inr l)) θ.1.2 θ.2 n

theorem pre_tok (hs : Function.Injective s) (θ : Ix n u) (b : Bool) :
    (pre s al x θ).tok s b = (θ.tk b).val s x := by
  have h0 : s θ.1.1.1.1 + s θ.1.1.1.2 ≠ 0 := fun h => θ.1.1.2.ne (hs (CharTwo.add_eq_zero.1 h))
  cases b
  · simp only [Pre.tok, Pre.r, pre, Rr, Tk.val, Ix.tk, Tk.m, Bool.false_eq_true, ite_false, smul_add]
    rw [inv_smul_smul₀ h0]
  · simp [Pre.tok, Pre.r, pre, Tk.val, Ix.tk, Tk.m]

theorem Rr_succ (i j : Fin (u + 1)) (l : Fin u) (k : ℕ) (h : k < n) :
    Rr s x i j l k + (A x i (i.succAbove l) j (k + 1) + A x i (i.succAbove l) j (k + 2)) +
      (s i + s j) • tgt (fun l => x (.inr l)) l k n = Rr s x i j l (k + 1) := by
  unfold Rr
  rw [Zs_succ (K := K) _ l k h, smul_add]
  have := dbl (K := K) (A x i (i.succAbove l) j (k + 1))
  calc _ = (A x i (i.succAbove l) j (k + 1) + A x i (i.succAbove l) j (k + 1)) +
        (A x i (i.succAbove l) j (k + 1 + 1) + ((s i + s j) • Zs (fun l => x (.inr l)) l k +
          (s i + s j) • tgt (fun l => x (.inr l)) l k n)) := by
        rw [show k + 2 = k + 1 + 1 from rfl]; abel
    _ = _ := by rw [this, zero_add]

variable [Fintype T]

/-- Telescoping along one chain. -/
theorem chain (ho : n % 2 = 1) (i j : Fin (u + 1)) (l : Fin u) (f : (K × K) × T → (K × K) × T → ℤ) :
    ∑ k : Fin n, (E f (al k.castSucc) ((s i + s j) • tgt (fun l => x (.inr l)) l k n) +
        E f (al k.succ) (Rr s x i j l (k + 1)) - E f (al k.castSucc) (Rr s x i j l k) -
        E f (al k.succ) (A x i (i.succAbove l) j (k + 1) + A x i (i.succAbove l) j (k + 2))) =
      ∑ k : Fin (n + 1), E f (al k) ((s i + s j) • tgt (fun l => x (.inr l)) l k n) -
      ∑ k : Fin (n + 1), E f (al k) (A x i (i.succAbove l) j k + A x i (i.succAbove l) j (k + 1)) := by
  have h1 := Fin.sum_univ_castSucc fun k : Fin (n + 1) =>
    E f (al k) ((s i + s j) • tgt (fun l => x (.inr l)) l k n)
  have h2 := Fin.sum_univ_succ fun k : Fin (n + 1) => E f (al k) (Rr s x i j l k)
  have h3 := Fin.sum_univ_castSucc fun k : Fin (n + 1) => E f (al k) (Rr s x i j l k)
  have h4 := Fin.sum_univ_succ fun k : Fin (n + 1) =>
    E f (al k) (A x i (i.succAbove l) j k + A x i (i.succAbove l) j (k + 1))
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_succ, Fin.val_zero] at h1 h2 h3 h4
  have e1 : Rr s x i j l n = (s i + s j) • tgt (fun l => x (.inr l)) l n n := by
    unfold Rr A
    rw [G_big, G_big, Zs_last _ _ ho, add_zero, zero_add]
  have e2 : Rr s x i j l 0 = A x i (i.succAbove l) j 0 + A x i (i.succAbove l) j (0 + 1) := by
    unfold Rr A Zs
    have : ∀ p, G x p 0 = 0 := fun p => by unfold G; rw [dite_eq_right]; omega
    simp [this]
  rw [e1] at h3
  rw [e2] at h2
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e3 : ∀ k : Fin n, k.val + 2 = k.val + 1 + 1 := fun _ => rfl
  simp only [e3]
  linarith

/-- The label of the inside graph for a pair of fibres at a leaf with first part `b`. -/
def gam (p : Sym2 (Fin (u + 1))) (b : K × K) : T := G x p (al.symm b) + G x p (al.symm b + 1)

theorem tgt_sum (hu : 2 ≤ u) (k : Fin (n + 1)) (z : Fin u → T) (F : T → ℤ) :
    ∑ l, F (tgt z l k n) = ∑ l, F (z l) := by
  have : NeZero u := ⟨by omega⟩
  unfold tgt
  by_cases h : k.val = 0 ∨ k.val = n
  · simp only [h, ite_true]
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun l => rfl
  · simp only [h, ite_false]

variable [Fintype K]

theorem sum_E (f : (K × K) × T → (K × K) × T → ℤ) (F : K × K → T) :
    ∑ k : Fin (n + 1), E f (al k) (F (al k)) = ∑ v : (K × K) × T, f v (v.1, v.2 + F v.1) := by
  rw [Fintype.sum_prod_type]
  exact Fintype.sum_equiv al _ _ fun k => rfl

theorem base_sum (hs : Function.Injective s) {i j : Fin (u + 1)} (h : i ≠ j)
    (f : (K × K) × T → (K × K) × T → ℤ) :
    ∑ p, f (X s i p) (X s j p) = ∑ v, ∑ w, f v w := by
  rw [← Fintype.sum_prod_type (f := fun z : ((K × K) × T) × ((K × K) × T) => f z.1 z.2)]
  symm
  have hb : Function.Bijective fun z : ((K × K) × T) × ((K × K) × T) => rowOf s i j z.1 z.2 := by
    refine Finite.injective_iff_bijective.1 fun a b e => ?_
    have a1 := X_rowOf s hs h a.1 a.2
    have b1 := X_rowOf s hs h b.1 b.2
    have e : rowOf s i j a.1 a.2 = rowOf s i j b.1 b.2 := e
    rw [e] at a1
    exact Prod.ext (a1.1.symm.trans b1.1) (a1.2.symm.trans b1.2)
  refine Fintype.sum_bijective _ hb _ _ fun z => ?_
  rw [(X_rowOf s hs h z.1 z.2).1, (X_rowOf s hs h z.1 z.2).2]

open Classical in
/-- The array: `Y i (u, v)` is the leaf of fibre `i` in row `u` of class `v`. -/
theorem array (hs : Function.Injective s) (hn : 3 ≤ n) (ho : n % 2 = 1) (hu : 2 ≤ u)
    (hA : (Fintype.card (Ix n u) * 2 + u) ^ 2 < Fintype.card T)
    (hB : (6 * Fintype.card (Ix n u) * Fintype.card K) ^ 2 +
      6 * Fintype.card (Ix n u) * Fintype.card K * u < Fintype.card T) :
    ∃ (x : W n u → T) (Y : Fin (u + 1) → ((K × K) × T) × ((K × K) × T) → (K × K) × T),
      (Function.Injective fun l => x (.inr l)) ∧
      (∀ i v, Function.Bijective fun w => Y i (w, v)) ∧
      ∀ i j, i < j → ∀ f : (K × K) × T → (K × K) × T → ℤ,
        ∑ p, (if ∃ l, p.2 = (0, x (.inr l)) then 0 else f (Y i p) (Y j p)) +
          ∑ l, ∑ v, f v (v.1, v.2 + (gam al x s(i, i.succAbove l) v.1 + gam al x s(i.succAbove l, j) v.1)) =
        ∑ v, ∑ w, f v w := by
  obtain ⟨x, h1, h2, h3⟩ := stageA (K := K) (T := T) hs hn ho hu hA
  have ne : ∀ θ : Ix n u, al θ.2.castSucc ≠ al θ.2.succ := fun θ h => by
    have := congrArg Fin.val (al.injective h); simp at this
  have hlt : ∀ θ : Ix n u, (pre s al x θ).i < (pre s al x θ).j := fun θ => θ.1.1.2
  obtain ⟨y, hG, hz⟩ := stageB s hs (pre s al x) (fun θ => (hlt θ).ne)
    (fun θ => (off_spec _ _ (ne θ)).1) (fun θ => (off_spec _ _ (ne θ)).2) u (fun l => x (.inr l))
    (by simpa only [pre_tok s al x hs] using h1) (by simpa only [pre_tok s al x hs] using h2) hB
  let τ : Ix n u → Tr (K × K) T (Fin (u + 1)) := fun θ => (pre s al x θ).mk' (y θ)
  let S := shears s τ (fun θ => (hlt θ).ne) hG
  refine ⟨x, fun i p => X s i p + S.phi i p, h3, fun i v => S.bij s i v, fun i j hij f => ?_⟩
  have e1 := effect s τ hs hlt hG i j hij f
  have del : ∀ i (w : (K × K) × T) l, S.phi i (w, (0, x (.inr l))) = 0 := by
    intro i w l
    unfold Shears.phi
    refine Finset.sum_eq_zero fun a _ => ite_eq_right ?_
    rintro ⟨-, c, d, g, e⟩
    have e2 : x (.inr l) = (τ a.1).tc s a.2 d := congrArg (fun z => (Prod.snd z).2) e
    exact hz a.1 a.2 d l e2.symm
  -- the deleted classes
  have e2 : ∑ p : ((K × K) × T) × ((K × K) × T), f (X s i p + S.phi i p) (X s j p + S.phi j p) =
      ∑ p : ((K × K) × T) × ((K × K) × T), (if ∃ l, p.2 = (0, x (.inr l)) then 0 else f (X s i p + S.phi i p) (X s j p + S.phi j p)) +
      ∑ l, ∑ v : (K × K) × T, f v (v.1, v.2 + (s i + s j) • x (.inr l)) := by
    have a1 : ∀ p : ((K × K) × T) × ((K × K) × T), f (X s i p + S.phi i p) (X s j p + S.phi j p) =
        (if ∃ l, p.2 = (0, x (.inr l)) then 0 else f (X s i p + S.phi i p) (X s j p + S.phi j p)) +
        ∑ l, if p.2 = (0, x (.inr l)) then f (X s i p + S.phi i p) (X s j p + S.phi j p) else 0 := by
      intro p
      by_cases h : ∃ l, p.2 = (0, x (.inr l))
      · obtain ⟨l, hl⟩ := h
        rw [ite_eq_left ⟨l, hl⟩, Finset.sum_eq_single l, ite_eq_left hl, zero_add]
        · intro m _ hm
          refine ite_eq_right fun e => hm (h3 ?_)
          exact (Prod.mk.inj (e.symm.trans hl)).2
        · simp
      · rw [ite_eq_right h, Finset.sum_eq_zero, add_zero]
        intro l _; exact ite_eq_right fun e => h ⟨l, e⟩
    rw [Finset.sum_congr rfl fun p _ => a1 p, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type]
    have a2 : ∀ w : (K × K) × T, (∑ v : (K × K) × T, if v = (0, x (.inr l)) then
        f (X s i (w, v) + S.phi i (w, v)) (X s j (w, v) + S.phi j (w, v)) else 0) =
        f (w + s i • ((0 : K × K), x (.inr l))) (w + s j • ((0 : K × K), x (.inr l))) := by
      intro w
      rw [Finset.sum_ite_eq' univ, ite_eq_left (mem_univ _), del, del, add_zero, add_zero]; rfl
    rw [Finset.sum_congr rfl fun w _ => a2 w]
    refine Fintype.sum_equiv (Equiv.addRight (s i • ((0 : K × K), x (.inr l)))) _ _ fun w => ?_
    simp only [Equiv.coe_addRight]
    congr 1
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.smul_snd]
    rw [add_smul, add_assoc, ← add_assoc (s i • x _), dbl (K := K), zero_add]
  rw [e2, base_sum s hs hij.ne f] at e1
  -- the transfers
  have e3 : (∑ θ, if (τ θ).i = i ∧ (τ θ).j = j then
        E f (τ θ).al (τ θ).D + E f (τ θ).al' ((τ θ).d + (τ θ).d' + (τ θ).D)
          - E f (τ θ).al (τ θ).d - E f (τ θ).al' (τ θ).d' else 0) =
      ∑ l, (∑ k : Fin (n + 1), E f (al k) ((s i + s j) • tgt (fun l => x (.inr l)) l k n) -
      ∑ k : Fin (n + 1), E f (al k) (A x i (i.succAbove l) j k + A x i (i.succAbove l) j (k + 1))) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single (⟨(i, j), hij⟩ : {p : Fin (u + 1) × Fin (u + 1) // p.1 < p.2})]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [← chain s al x ho i j l f]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ite_eq_left ⟨rfl, rfl⟩, ← Rr_succ s x i j l k k.isLt]
      rfl
    · rintro ⟨⟨i', j'⟩, h'⟩ - hne
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k _ => ite_eq_right ?_
      rintro ⟨a, b⟩
      have a : i' = i := a
      have b : j' = j := b
      subst a b; exact hne rfl
    · simp
  rw [e3, Finset.sum_sub_distrib] at e1
  have e4 : ∑ l, ∑ k : Fin (n + 1), E f (al k) ((s i + s j) • tgt (fun l => x (.inr l)) l k n) =
      ∑ l, ∑ v : (K × K) × T, f v (v.1, v.2 + (s i + s j) • x (.inr l)) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun k _ => tgt_sum hu k (fun l => x (.inr l)) fun t => E f (al k) ((s i + s j) • t)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => sum_E al f fun _ => (s i + s j) • x (.inr l)
  have e5 : ∑ l, ∑ k : Fin (n + 1), E f (al k) (A x i (i.succAbove l) j k + A x i (i.succAbove l) j (k + 1)) =
      ∑ l, ∑ v, f v (v.1, v.2 + (gam al x s(i, i.succAbove l) v.1 + gam al x s(i.succAbove l, j) v.1)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← sum_E al f fun b => gam al x s(i, i.succAbove l) b + gam al x s(i.succAbove l, j) b]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold gam A
    rw [Equiv.symm_apply_apply, add_add_add_comm]
  rw [e4, e5] at e1
  linarith

end Main

end Power
