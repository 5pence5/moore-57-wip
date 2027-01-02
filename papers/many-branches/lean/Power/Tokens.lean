/-
The inside graph and the chains: the values `d / s`, `d' / s` are pairwise different.
-/
import Power.Select

open Finset
set_option linter.unusedSectionVars false

namespace Power

variable {K T : Type} [Field K] [CharP K 2] [AddCommGroup T] [Module K T]

section Defs
variable {n u : ℕ}

/-- The free vectors: one for each pair of fibres and each `k = 1, …, n`, and the deleted classes. -/
abbrev W (n u : ℕ) := (Sym2 (Fin (u + 1)) × Fin n) ⊕ Fin u

/-- `g^k` for a pair of fibres; zero for `k = 0`, for `k > n`, and on the diagonal. -/
def G (x : W n u → T) (p : Sym2 (Fin (u + 1))) (k : ℕ) : T :=
  if h : 1 ≤ k ∧ k ≤ n ∧ ¬p.IsDiag then x (.inl (p, ⟨k - 1, by omega⟩)) else 0

def A (x : W n u → T) (i m j : Fin (u + 1)) (k : ℕ) : T := G x s(i, m) k + G x s(m, j) k

/-- The target class of chain `l` at position `k`. -/
def tgt (z : Fin u → T) (l : Fin u) (k : ℕ) (n : ℕ) : T :=
  have : NeZero u := ⟨by rintro rfl; exact l.elim0⟩
  if k = 0 ∨ k = n then z (l + 1) else z l

/-- Partial sums of `tgt`. -/
def Zs (z : Fin u → T) (l : Fin u) (k : ℕ) : T :=
  have : NeZero u := ⟨by rintro rfl; exact l.elim0⟩
  if k = 0 then 0 else if k % 2 = 1 then z (l + 1) else z (l + 1) + z l

include K in
theorem Zs_succ (z : Fin u → T) (l : Fin u) (k : ℕ) (h : k < n) :
    Zs z l (k + 1) = Zs z l k + tgt z l k n := by
  unfold Zs tgt
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hn : k ≠ n := h.ne
    rcases Nat.mod_two_eq_zero_or_one k with h2 | h2
    · simp [hn, hk.ne', show (k + 1) % 2 = 1 by omega, h2, add_add_self (K := K)]
    · simp [hn, hk.ne', show (k + 1) % 2 = 0 by omega, h2]

theorem Zs_last (z : Fin u → T) (l : Fin u) (h1 : n % 2 = 1) : Zs z l n = tgt z l n n := by
  unfold Zs tgt
  have : n ≠ 0 := by rintro rfl; simp at h1
  simp [this, h1]

/-- A token `(i, j, l, k, b)`: `b = false` is `d / s`, `b = true` is `d' / s`. -/
structure Tk (n u : ℕ) where
  i : Fin (u + 1)
  j : Fin (u + 1)
  l : Fin u
  k : Fin n
  b : Bool
deriving DecidableEq

def Tk.m (a : Tk n u) : Fin (u + 1) := a.i.succAbove a.l

def Tk.val (s : Fin (u + 1) → K) (x : W n u → T) (a : Tk n u) : T :=
  (s a.i + s a.j)⁻¹ • (if a.b then A x a.i a.m a.j (a.k + 1) + A x a.i a.m a.j (a.k + 2)
    else A x a.i a.m a.j (a.k + 1)) + if a.b then 0 else Zs (fun l => x (.inr l)) a.l a.k

/-- Does the token contain `g^{c+1}` of the pair `p`? -/
def Tk.has (a : Tk n u) (p : Sym2 (Fin (u + 1))) (c : Fin n) : Prop :=
  ¬p.IsDiag ∧ (p = s(a.i, a.m) ∨ p = s(a.m, a.j)) ∧ (c.val = a.k ∨ (a.b = true ∧ c.val = a.k + 1))

instance (a : Tk n u) (p c) : Decidable (a.has p c) := by unfold Tk.has; infer_instance

theorem G_update (x : W n u → T) (p q : Sym2 (Fin (u + 1))) (c : Fin n) (k : ℕ) (t : T) :
    G (Function.update x (.inl (p, c)) t) q k =
      (if ¬p.IsDiag ∧ q = p ∧ k = c + 1 then t else 0) + G (Function.update x (.inl (p, c)) 0) q k := by
  unfold G
  by_cases h : 1 ≤ k ∧ k ≤ n ∧ ¬q.IsDiag
  · simp only [h, dite_true, and_self, not_false_eq_true]
    by_cases e : q = p ∧ k = c + 1
    · obtain ⟨rfl, rfl⟩ := e
      simp [h.2.2]
    · have : (Sum.inl (q, (⟨k - 1, by omega⟩ : Fin n)) : W n u) ≠ .inl (p, c) := by
        intro h'
        simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at h'
        exact e ⟨h'.1, by omega⟩
      rw [Function.update_of_ne this, Function.update_of_ne this]
      simp [e]
  · simp only [h, dite_false, add_zero]
    rw [ite_eq_right]
    rintro ⟨h1, rfl, rfl⟩
    exact h ⟨by omega, by omega, h1⟩

theorem succ_ne (i : Fin (u + 1)) (l : Fin u) : i.succAbove l ≠ i := Fin.succAbove_ne i l

theorem A_update (x : W n u → T) (i m j : Fin (u + 1)) (hij : i ≠ j) (p : Sym2 (Fin (u + 1)))
    (c : Fin n) (k : ℕ) (t : T) :
    A (Function.update x (.inl (p, c)) t) i m j k =
      (if ¬p.IsDiag ∧ (p = s(i, m) ∨ p = s(m, j)) ∧ k = c + 1 then t else 0) +
        A (Function.update x (.inl (p, c)) 0) i m j k := by
  unfold A
  rw [G_update x p s(i, m) c k t, G_update x p s(m, j) c k t, add_add_add_comm]
  congr 1
  by_cases h1 : s(i, m) = p <;> by_cases h2 : s(m, j) = p
  · exfalso
    rw [← h2] at h1
    simp only [Sym2.eq_iff] at h1
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
    · exact hij (a.trans b)
    · exact hij a
  all_goals
    have h1' : (p = s(i, m)) ↔ (s(i, m) = p) := eq_comm
    have h2' : (p = s(m, j)) ↔ (s(m, j) = p) := eq_comm
    simp [h1', h2', h1, h2]

theorem Tk.val_update (s : Fin (u + 1) → K) (x : W n u → T) (a : Tk n u) (hij : a.i ≠ a.j)
    (p : Sym2 (Fin (u + 1))) (c : Fin n) (t : T) :
    a.val s (Function.update x (.inl (p, c)) t) =
      (if a.has p c then (s a.i + s a.j)⁻¹ else 0) • t + a.val s (Function.update x (.inl (p, c)) 0) := by
  unfold Tk.val Tk.has
  have hz : ∀ t, (fun l => Function.update x (.inl (p, c)) t (.inr l)) = fun l => x (.inr l) := by
    intro t; funext l; exact Function.update_of_ne (by simp) _ _
  rw [hz, hz]
  rw [A_update x a.i a.m a.j hij p c (a.k + 1) t, A_update x a.i a.m a.j hij p c (a.k + 2) t]
  have e1 : (a.k.val + 1 = c.val + 1) ↔ c.val = a.k := by omega
  have e2 : (a.k.val + 2 = c.val + 1) ↔ c.val = a.k + 1 := by omega
  simp only [e1, e2]
  rcases (Bool.eq_false_or_eq_true a.b).symm with hb | hb
  · simp only [hb, Bool.false_eq_true, ite_false, false_and, or_false]
    split <;> simp [smul_add, add_assoc]
  · simp only [hb, ite_true, true_and, add_zero]
    by_cases h1 : ¬p.IsDiag ∧ (p = s(a.i, a.m) ∨ p = s(a.m, a.j))
    · by_cases h3 : c.val = a.k
      · simp [h1, h3, smul_add, add_assoc]
      · by_cases h4 : c.val = a.k + 1
        · simp only [h1, h4, smul_add]; simp; abel
        · simp [h1, h3, h4]
    · have q1 : ∀ P : Prop, ¬(¬p.IsDiag ∧ (p = s(a.i, a.m) ∨ p = s(a.m, a.j)) ∧ P) :=
        fun P h => h1 ⟨h.1, h.2.1⟩
      simp [q1]

/-- The pairs of fibres in a token determine the fibres. -/
theorem fib_det {i j m i' j' m' : Fin (u + 1)} (h : i < j) (h' : i' < j') (hm : m ≠ i) (hm' : m' ≠ i')
    (H : ∀ p : Sym2 (Fin (u + 1)), ¬p.IsDiag →
      ((p = s(i, m) ∨ p = s(m, j)) ↔ (p = s(i', m') ∨ p = s(m', j')))) :
    i = i' ∧ j = j' ∧ m = m' := by
  have H1 := H s(i, m) (by simpa using hm.symm)
  have H2 := H s(i', m') (by simpa using hm'.symm)
  have H3 := H s(m, j)
  have H4 := H s(m', j')
  simp only [Sym2.mk_isDiag_iff, Sym2.eq_iff, true_or, or_true, true_iff, iff_true] at H1 H2 H3 H4
  simp only [Fin.ext_iff, Fin.lt_def, ne_eq] at *
  omega

/-- Two tokens with the same free vectors are equal, or are the last two of one chain. -/
theorem tok_det {a b : Tk n u} (ha : a.i < a.j) (hb : b.i < b.j)
    (H : ∀ p c, a.has p c ↔ b.has p c) :
    a = b ∨ (a.i = b.i ∧ a.j = b.j ∧ a.l = b.l ∧ a.k = b.k ∧ a.b ≠ b.b ∧ a.k.val + 1 = n) := by
  have ma : a.m ≠ a.i := succ_ne _ _
  have mb : b.m ≠ b.i := succ_ne _ _
  have h1 : a.k = b.k ∧ (a.b ≠ b.b → a.k.val + 1 = n) := by
    have hk : ∀ c : Fin n, (c.val = a.k ∨ (a.b = true ∧ c.val = a.k + 1)) ↔
        (c.val = b.k ∨ (b.b = true ∧ c.val = b.k + 1)) := by
      intro c
      have x := H s(a.i, a.m) c
      have y := H s(b.i, b.m) c
      have d1 : ¬(s(a.i, a.m)).IsDiag := by simpa using ma.symm
      have d2 : ¬(s(b.i, b.m)).IsDiag := by simpa using mb.symm
      exact ⟨fun h => (x.1 ⟨d1, .inl rfl, h⟩).2.2, fun h => (y.2 ⟨d2, .inl rfl, h⟩).2.2⟩
    have k1 := hk a.k
    have k2 := hk b.k
    have l1 := a.k.isLt
    have l2 := b.k.isLt
    have e : a.k = b.k := by
      apply Fin.ext
      simp only [true_or, true_iff, iff_true] at k1 k2
      omega
    refine ⟨e, fun hne => ?_⟩
    by_contra hn
    have k3 := hk ⟨a.k + 1, by omega⟩
    simp only [e] at k3
    have : ¬(b.k.val + 1 = b.k.val) := by omega
    simp only [this, false_or, and_true] at k3
    exact hne (Bool.eq_iff_iff.2 k3)
  have h2 := fib_det ha hb ma mb (fun p hp => by
    have x := H p a.k
    unfold Tk.has at x
    simp only [hp, h1.1, true_or, and_true, not_false_eq_true, true_and] at x
    exact x)
  have h3 : a.l = b.l := by
    have := h2.2.2
    unfold Tk.m at this
    rw [h2.1] at this
    exact Fin.succAbove_right_injective this
  by_cases h4 : a.b = b.b
  · left
    cases a; cases b
    simp only at *
    simp [h2.1, h2.2.1, h3, h1.1, h4]
  · exact .inr ⟨h2.1, h2.2.1, h3, h1.1, h4, h1.2 h4⟩

theorem G_big (x : W n u → T) (p : Sym2 (Fin (u + 1))) : G x p (n + 1) = 0 := by
  unfold G; rw [dite_eq_right]; omega

include K in
theorem add_zero_iff {x y : T} : x + y = 0 ↔ x = y := by
  have := eq_add_iff K (x := x) (y := y) (z := 0)
  rwa [zero_add] at this

theorem ne_r {s : Fin (u + 1) → K} (hs : Function.Injective s) {i j} (h : i ≠ j) :
    (s i + s j)⁻¹ ≠ 0 := inv_ne_zero fun e => h (hs (CharTwo.add_eq_zero.1 e))

/-- Two different tokens have different values, as an equation that can be avoided. -/
theorem tok_pins {s : Fin (u + 1) → K} (hs : Function.Injective s) (hn : 3 ≤ n) (ho : n % 2 = 1)
    (hu : 2 ≤ u) {a b : Tk n u} (ha : a.i < a.j) (hb : b.i < b.j) (hab : a ≠ b) :
    Pins fun x : W n u → T => a.val s x + b.val s x = 0 := by
  by_cases H : ∀ p c, a.has p c ↔ b.has p c
  · -- same free vectors
    by_cases E : ∀ p c, a.has p c → (s a.i + s a.j)⁻¹ = (s b.i + s b.j)⁻¹
    all_goals
      rcases tok_det ha hb H with e | ⟨h1, h2, h3, h4, h5, h6⟩
      · exact absurd e hab
    · have key : ∀ a b : Tk n u, a.i = b.i → a.j = b.j → a.l = b.l → a.k = b.k → a.b = false →
          b.b = true → a.k.val + 1 = n → ∀ x : W n u → T,
          a.val s x + b.val s x = x (.inr (a.l + ⟨1, by omega⟩)) + x (.inr a.l) := by
        intro a b h1 h2 h3 h4 h5 h6 h7 x
        have hA : A x b.i b.m b.j (b.k + 2) = 0 := by
          unfold A
          rw [show b.k.val + 2 = n + 1 by rw [← h4]; omega, G_big, G_big, add_zero]
        unfold Tk.val
        have hm : a.m = b.m := by unfold Tk.m; rw [h1, h3]
        simp only [h5, h6, hA, h1, h2, hm, h4]
        simp only [Bool.false_eq_true, ite_false, ite_true, add_zero]
        rw [add_right_comm, dbl (K := K), zero_add]
        have z1 : a.k.val ≠ 0 := by omega
        have z2 : a.k.val % 2 = 0 := by omega
        rw [← h4]
        simp only [Zs, z1, z2, ite_false]
        simp only [zero_ne_one, ite_false]
        congr 3
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < u by omega)]
      have pin : ∀ l : Fin u, Pins fun x : W n u → T =>
          x (.inr (l + ⟨1, by omega⟩)) + x (.inr l) = 0 := by
        intro l
        refine pins_of _ (.inr l) (1 : K) one_ne_zero fun x t => ?_
        have : (Sum.inr (l + ⟨1, by omega⟩) : W n u) ≠ .inr l := by
          intro h
          have := congrArg Fin.val (Sum.inr.inj h)
          rw [Fin.val_add] at this
          simp only at this
          have hl := l.isLt
          by_cases q : l.val + 1 = u
          · rw [q, Nat.mod_self] at this; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        rw [Function.update_of_ne this, Function.update_of_ne this]
        simp [add_comm]
      cases hx : a.b <;> cases hy : b.b
      · exact absurd (hx.trans hy.symm) h5
      · simp only [key a b h1 h2 h3 h4 hx hy h6]; exact pin _
      · have : ∀ x : W n u → T, a.val s x + b.val s x = b.val s x + a.val s x := fun x => add_comm _ _
        simp only [this, key b a h1.symm h2.symm h3.symm h4.symm hy hx (by rw [← h4]; exact h6)]
        exact pin _
      · exact absurd (hx.trans hy.symm) h5
    · exact absurd (fun p c _ => by rw [h1, h2]) E
  · push Not at H
    obtain ⟨p, c, H⟩ := H
    refine pins_of _ (.inl (p, c)) ((if a.has p c then (s a.i + s a.j)⁻¹ else 0) +
      (if b.has p c then (s b.i + s b.j)⁻¹ else 0)) ?_ fun x t => ?_
    · rcases H with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, ite_true, ite_false, add_zero]; exact ne_r hs ha.ne
      · simp only [h1, h2, ite_true, ite_false, zero_add]; exact ne_r hs hb.ne
    · rw [Tk.val_update s x a ha.ne p c t, Tk.val_update s x b hb.ne p c t, add_smul]; abel

theorem tok_z_pins {s : Fin (u + 1) → K} (hs : Function.Injective s) {a : Tk n u} (ha : a.i < a.j)
    (l : Fin u) : Pins fun x : W n u → T => a.val s x + x (.inr l) = 0 := by
  have h : a.has s(a.i, a.m) a.k :=
    ⟨fun e => (succ_ne a.i a.l) (Sym2.mk_isDiag_iff.1 e).symm, .inl rfl, .inl rfl⟩
  refine pins_of _ (.inl (s(a.i, a.m), a.k)) (s a.i + s a.j)⁻¹ (ne_r hs ha.ne) fun x t => ?_
  rw [Tk.val_update s x a ha.ne _ _ t, ite_eq_left h]
  simp [add_assoc]

include K in
theorem z_pins {l l' : Fin u} (h : l ≠ l') : Pins fun x : W n u → T => x (.inr l) + x (.inr l') = 0 := by
  refine pins_of _ (.inr l) (1 : K) one_ne_zero fun x t => ?_
  have : (Sum.inr l' : W n u) ≠ .inr l := fun e => h (Sum.inr.inj e).symm
  simp [Function.update_of_ne this]

/-- Indices of transfers. -/
abbrev Ix (n u : ℕ) := ({p : Fin (u + 1) × Fin (u + 1) // p.1 < p.2} × Fin u) × Fin n

def Ix.tk (θ : Ix n u) (b : Bool) : Tk n u := ⟨θ.1.1.1.1, θ.1.1.1.2, θ.1.2, θ.2, b⟩

theorem stageA [Fintype T] {s : Fin (u + 1) → K} (hs : Function.Injective s) (hn : 3 ≤ n)
    (ho : n % 2 = 1) (hu : 2 ≤ u)
    (hc : (Fintype.card (Ix n u) * 2 + u) ^ 2 < Fintype.card T) :
    ∃ x : W n u → T, (Function.Injective fun a : Ix n u × Bool => (a.1.tk a.2).val s x) ∧
      (∀ a : Ix n u × Bool, ∀ l, (a.1.tk a.2).val s x ≠ x (.inr l)) ∧
      Function.Injective fun l => x (.inr l) := by
  let S := (Ix n u × Bool) ⊕ Fin u
  let F : S → (W n u → T) → T := fun e x => Sum.elim (fun a => (a.1.tk a.2).val s x) (fun l => x (.inr l)) e
  have inj : ∀ a b : Ix n u × Bool, a.1.tk a.2 = b.1.tk b.2 → a = b := by
    rintro ⟨⟨⟨⟨⟨i, j⟩, h⟩, l⟩, k⟩, b⟩ ⟨⟨⟨⟨⟨i', j'⟩, h'⟩, l'⟩, k'⟩, b'⟩ e
    simp only [Ix.tk, Tk.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    rfl
  have P : ∀ e : S × S, Pins fun x : W n u → T => e.1 ≠ e.2 ∧ F e.1 x + F e.2 x = 0 := by
    have : Nonempty (W n u) := ⟨.inr ⟨0, by omega⟩⟩
    rintro ⟨a, b⟩
    by_cases h : a = b
    · exact pins_false fun x hx => hx.1 h
    suffices Pins fun x : W n u → T => F a x + F b x = 0 by
      obtain ⟨w, hw⟩ := this
      exact ⟨w, fun x t t' h1 h2 => hw x t t' h1.2 h2.2⟩
    rcases a with a | l <;> rcases b with b | l'
    · exact tok_pins hs hn ho hu a.1.1.1.2 b.1.1.1.2 fun e => h (congrArg _ (inj _ _ e))
    · exact tok_z_pins hs a.1.1.1.2 l'
    · have := tok_z_pins (T := T) hs b.1.1.1.2 l (a := b.1.tk b.2)
      simp only [F, Sum.elim_inl, Sum.elim_inr]
      simpa only [add_comm] using this
    · exact z_pins (K := K) fun e => h (congrArg _ e)
  have : Nonempty T := ⟨0⟩
  obtain ⟨x, hx⟩ := exists_avoid _ P (by
    have c1 : Fintype.card S = Fintype.card (Ix n u) * 2 + u := by
      change Fintype.card ((Ix n u × Bool) ⊕ Fin u) = _
      rw [Fintype.card_sum, Fintype.card_prod (Ix n u) Bool, Fintype.card_bool, Fintype.card_fin]
    rw [Fintype.card_prod S S, c1, ← sq]
    exact hc)
  have I : Function.Injective fun e => F e x := fun a b h => by
    by_contra hne
    exact hx (a, b) ⟨hne, (add_zero_iff (K := K)).2 h⟩
  exact ⟨x, fun a b h => Sum.inl.inj (@I (.inl a) (.inl b) h),
    fun a l h => by have := @I (.inl a) (.inr l) h; simp at this,
    fun a b h => Sum.inr.inj (@I (.inr a) (.inr b) h)⟩

end Defs

end Power
