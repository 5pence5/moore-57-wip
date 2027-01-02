/-
Two switches make a transfer; many transfers on disjoint sets of classes make the array.
-/
import Power.Switch

open Finset
set_option linter.unusedSectionVars false

namespace Power

variable {K B T I : Type} [Field K] [CharP K 2] [AddCommGroup B] [Module K B] [AddCommGroup T]
  [Module K T]

structure Tr (B T I : Type) where
  i : I
  j : I
  al : B
  al' : B
  be : B
  d : T
  d' : T
  D : T
  h : T
  a1 : T
  a2 : T

def Tr.sw (τ : Tr B T I) : Fin 2 → Sw B T I :=
  ![⟨τ.i, τ.j, (τ.al, 0), (τ.al, τ.d), (τ.al', τ.h), (τ.al', τ.h + τ.d'), (τ.be, τ.a1)⟩,
    ⟨τ.i, τ.j, (τ.al, 0), (τ.al', τ.h + τ.d'), (τ.al', τ.D + τ.h + τ.d), (τ.al, τ.D), (τ.be, τ.a2)⟩]

/-- The `T`-part of a class met by one of the six sets of rows. -/
def Tr.tc (s : I → K) (τ : Tr B T I) (c : Fin 2 × Fin 3) (y : K) : T :=
  (((τ.sw c.1).ctr s c.2).2 + y • (τ.sw c.1).w c.2).2

theorem Tr.sw_i (τ : Tr B T I) (c : Fin 2) : (τ.sw c).i = τ.i := by fin_cases c <;> rfl
theorem Tr.sw_j (τ : Tr B T I) (c : Fin 2) : (τ.sw c).j = τ.j := by fin_cases c <;> rfl

/-- Conditions on one transfer. -/
structure Tr.Good (s : I → K) (τ : Tr B T I) : Prop where
  cls : ∀ c c' y y', c ≠ c' → τ.tc s c y = τ.tc s c' y' →
    c.1 = c'.1 ∧ (c.2 = 2 ∨ c'.2 = 2) ∧ (c.2 ≠ 2 → y = 0) ∧ (c'.2 ≠ 2 → y' = 0)
  b0 : ∀ c d : K, c • (τ.be + τ.al) = d • (τ.al + τ.al') → c = 0
  b1 : ∀ c d : K, c • (τ.be + τ.al') = d • (τ.al + τ.al') → c = 0

theorem Tr.Good.sw {s : I → K} {τ : Tr B T I} (h : τ.Good s) (c : Fin 2) : (τ.sw c).Good s where
  c0 := fun y y' e => (h.cls (c, 0) (c, 2) y y' (by simp) (congrArg Prod.snd e)).2.2.1 (by simp)
  c1 := fun y y' e => (h.cls (c, 1) (c, 2) y y' (by simp) (congrArg Prod.snd e)).2.2.1 (by simp)
  b0 := by
    intro a b e
    fin_cases c
    · exact h.b0 a b e
    · exact h.b0 a b (by rw [add_comm τ.al τ.al']; exact e)
  b1 := by
    intro a b e
    fin_cases c
    · exact h.b1 a b e
    · exact h.b1 a b (by rw [add_comm τ.al τ.al']; exact e)

variable {Θ : Type} (s : I → K) (τ : Θ → Tr B T I)

structure Good : Prop where
  one : ∀ θ, (τ θ).Good s
  two : ∀ θ θ' c c' y y', θ ≠ θ' → (τ θ).tc s c y ≠ (τ θ').tc s c' y'

theorem Good.index {s : I → K} {τ : Θ → Tr B T I} (G : Good s τ) {l m : Θ × Fin 2 × Fin 3} {x}
    (h1 : Rg K (((τ l.1).sw l.2.1).ctr s l.2.2) (((τ l.1).sw l.2.1).w l.2.2) x)
    (h2 : Rg K (((τ m.1).sw m.2.1).ctr s m.2.2) (((τ m.1).sw m.2.1).w m.2.2) x) :
    l.1 = m.1 ∧ (l.2 = m.2 ∨ (l.2.1 = m.2.1 ∧ (l.2.2 = 2 ∨ m.2.2 = 2))) := by
  obtain ⟨c, d, g, rfl⟩ := h1
  obtain ⟨c', d', g', e⟩ := h2
  have e2 : (τ l.1).tc s l.2 d = (τ m.1).tc s m.2 d' := congrArg (fun z => (Prod.snd z).2) e
  have h : l.1 = m.1 := by
    by_contra hne
    exact G.two _ _ _ _ _ _ hne e2
  refine ⟨h, ?_⟩
  by_cases hc : l.2 = m.2
  · exact .inl hc
  · rw [← h] at e2
    have := (G.one l.1).cls _ _ _ _ hc e2
    exact .inr ⟨this.1, this.2.1⟩

def shears (hij : ∀ θ, (τ θ).i ≠ (τ θ).j) (G : Good s τ) : Shears K (B × T) I (Θ × Fin 2 × Fin 3) where
  fib l := ((τ l.1).sw l.2.1).fb l.2.2
  R l := Rg K (((τ l.1).sw l.2.1).ctr s l.2.2) (((τ l.1).sw l.2.1).w l.2.2)
  w l := ((τ l.1).sw l.2.1).w l.2.2
  closed := fun l p h c d => h.closed c d
  disj := by
    intro l m p hf h1 h2
    obtain ⟨a, b | ⟨b, c⟩⟩ := G.index h1 h2
    · exact Prod.ext a b
    · refine Prod.ext a (Prod.ext b ?_)
      obtain ⟨t, u, v⟩ := l
      obtain ⟨t', u', v'⟩ := m
      simp only at a b c hf ⊢
      subst a b
      have e1 := (τ t).sw_i u
      have e2 := (τ t).sw_j u
      fin_cases v <;> fin_cases v' <;> simp_all [Sw.fb]
      all_goals exact hij t hf.symm

variable [Fintype B] [Fintype T] [Fintype Θ] [LinearOrder I]

/-- The pairs `(x, x + d)` with first part `α`. -/
def E (f : B × T → B × T → ℤ) (α : B) (d : T) : ℤ := ∑ g : T, f (α, g) (α, g + d)

theorem orb_shift (f : B × T → B × T → ℤ) (A C : B × T) (g : T) :
    orb f (A + (0, g)) (C + (0, g)) = orb f A C := by
  unfold orb
  refine Fintype.sum_equiv (Equiv.addLeft g) _ _ fun x => ?_
  simp [add_assoc]

include K in
theorem orb_E (f : B × T → B × T → ℤ) (α : B) (x y : T) : orb f (α, x) (α, y) = E f α (x + y) := by
  unfold orb E
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun g => ?_
  simp only [Prod.mk_add_mk, add_zero, Equiv.coe_addLeft]
  congr 2
  rw [show x + g + (x + y) = y + g + (x + x) by abel, dbl (K := K), add_zero]

include K in
theorem transfer_sum (t : Tr B T I) (f) :
    (∑ c : Fin 2, (orb f (t.sw c).A0 (t.sw c).B1 + orb f (t.sw c).A1 (t.sw c).B0
      - orb f (t.sw c).A0 (t.sw c).B0 - orb f (t.sw c).A1 (t.sw c).B1)) =
      E f t.al t.D + E f t.al' (t.d + t.d' + t.D) - E f t.al t.d - E f t.al' t.d' := by
  have two : ∀ x : T, x + x = 0 := dbl (K := K)
  rw [Fin.sum_univ_two]
  simp only [Tr.sw, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e1 : orb f (t.al', t.h) (t.al, t.d) = orb f (t.al', t.D + t.h + t.d) (t.al, t.D) := by
    rw [← orb_shift f _ _ (t.D + t.d)]
    congr 1 <;> simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
    · abel
    · rw [show t.d + (t.D + t.d) = t.D + (t.d + t.d) by abel, two, add_zero]
  rw [e1, orb_E (K := K), orb_E (K := K), orb_E (K := K), orb_E (K := K), zero_add, zero_add]
  rw [show t.h + (t.h + t.d') = t.d' + (t.h + t.h) by abel,
    show t.D + t.h + t.d + (t.h + t.d') = t.d + t.d' + t.D + (t.h + t.h) by abel, two, add_zero, add_zero]
  ring

/-- The effect of all transfers on the pairs covered in fibres `i < j`. -/
theorem effect (hs : Function.Injective s) (hlt : ∀ θ, (τ θ).i < (τ θ).j) (G : Good s τ)
    (i j : I) (h : i < j) (f : B × T → B × T → ℤ) :
    ∑ p, f (X s i p + (shears s τ (fun θ => (hlt θ).ne) G).phi i p)
        (X s j p + (shears s τ (fun θ => (hlt θ).ne) G).phi j p) =
      ∑ p, f (X s i p) (X s j p) + ∑ θ, if (τ θ).i = i ∧ (τ θ).j = j then
        E f (τ θ).al (τ θ).D + E f (τ θ).al' ((τ θ).d + (τ θ).d' + (τ θ).D)
          - E f (τ θ).al (τ θ).d - E f (τ θ).al' (τ θ).d' else 0 := by
  classical
  rw [(shears s τ (fun θ => (hlt θ).ne) G).total s hs i j h.ne f]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Fintype.sum_prod_type]
  have key : ∀ (c : Fin 2) (v : Fin 3), (∑ m : Θ × Fin 2 × Fin 3,
      if (shears s τ (fun θ => (hlt θ).ne) G).fib (θ, c, v) = i ∧
        (shears s τ (fun θ => (hlt θ).ne) G).fib m = j then
        ∑ p, (if (shears s τ (fun θ => (hlt θ).ne) G).R (θ, c, v) p ∧
          (shears s τ (fun θ => (hlt θ).ne) G).R m p then
          cr f (X s i p) (X s j p) ((shears s τ (fun θ => (hlt θ).ne) G).w (θ, c, v))
            ((shears s τ (fun θ => (hlt θ).ne) G).w m) else 0) else 0) =
      if (τ θ).i = i ∧ (τ θ).j = j ∧ v ≠ 2 then
        ∑ p, (if Rg K (((τ θ).sw c).ctr s v) (((τ θ).sw c).w v) p ∧
          Rg K (((τ θ).sw c).ctr s 2) (((τ θ).sw c).w 2) p then
          cr f (X s i p) (X s j p) (((τ θ).sw c).w v) (((τ θ).sw c).w 2) else 0) else 0 := by
    intro c v
    rw [Finset.sum_eq_single (θ, c, 2)]
    · have a1 : (shears s τ (fun θ => (hlt θ).ne) G).fib (θ, c, 2) = (τ θ).j := (τ θ).sw_j c
      have a2 : v ≠ 2 → (shears s τ (fun θ => (hlt θ).ne) G).fib (θ, c, v) = (τ θ).i := by
        intro hv
        have := (τ θ).sw_i c
        fin_cases v
        · exact this
        · exact this
        · exact absurd rfl hv
      by_cases hv : v = 2
      · subst hv
        rw [ite_eq_right, ite_eq_right]
        · simp
        · rintro ⟨x, y⟩; rw [x] at y; exact h.ne y
      · simp only [a1, a2 hv]
        by_cases q : (τ θ).i = i ∧ (τ θ).j = j
        · rw [ite_eq_left q, ite_eq_left ⟨q.1, q.2, hv⟩]
          refine Finset.sum_congr rfl fun p _ => ?_
          congr
        · rw [ite_eq_right q, ite_eq_right fun z => q ⟨z.1, z.2.1⟩]
    · rintro ⟨θ', c', v'⟩ - hm
      split
      · rename_i q
        refine Finset.sum_eq_zero fun p _ => ite_eq_right ?_
        rintro ⟨r1, r2⟩
        obtain ⟨a, b⟩ := G.index (l := (θ, c, v)) (m := (θ', c', v')) r1 r2
        simp only at a b
        subst a
        obtain ⟨q1, q2⟩ := q
        have e1 := (τ θ).sw_i c
        have e2 := (τ θ).sw_j c
        have hl := hlt θ
        rcases b with b | ⟨b, b'⟩
        · rw [← b] at q2; exact h.ne (q1.symm.trans q2)
        · subst b
          rcases b' with b' | b'
          · subst b'
            have q1' : (τ θ).j = i := e2.symm.trans q1
            fin_cases v'
            · have q2' : (τ θ).i = j := e1.symm.trans q2
              rw [q1', q2'] at hl; exact lt_asymm h hl
            · have q2' : (τ θ).i = j := e1.symm.trans q2
              rw [q1', q2'] at hl; exact lt_asymm h hl
            · exact h.ne (q1.symm.trans q2)
          · subst b'; exact hm rfl
      · rfl
    · simp
  by_cases q : (τ θ).i = i ∧ (τ θ).j = j
  · rw [ite_eq_left q, ← transfer_sum (K := K) (τ θ) f]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← ((G.one θ).sw c).sum hs (by rw [Tr.sw_i, Tr.sw_j]; exact (hlt θ).ne) f]
    refine (Finset.sum_congr rfl fun v _ => Eq.trans (by congr!) (key c v)).trans ?_
    rw [Fin.sum_univ_three]
    rw [ite_eq_left ⟨q.1, q.2, by decide⟩, ite_eq_left ⟨q.1, q.2, by decide⟩, ite_eq_right (by simp), add_zero]
    rw [Tr.sw_i, Tr.sw_j, q.1, q.2]
  · rw [ite_eq_right q]
    refine Finset.sum_eq_zero fun c _ => ?_
    refine (Finset.sum_congr rfl fun v _ => Eq.trans (by congr!) (key c v)).trans ?_
    exact Finset.sum_eq_zero fun v _ => ite_eq_right fun z => q ⟨z.1, z.2.1⟩

end Power
