import Mathlib

/-!
# Idempotent regular permutation codes

An `r`-IPC on a finite set `α` (Bereg–Dukes) is a family of permutations `π i j`,
`i : α`, `j : Fin r`, such that `π i j` has exactly one fixed point, namely `i`,
and two words with different labels agree in at most one place.
A strong one also has: words with the same `j` and different `i` agree nowhere.
-/

namespace PermCode

open Function

/-- A permutation from an injective map of a finite set. -/
noncomputable def mkPerm {α : Type*} [Finite α] (f : α → α) (hf : Injective f) :
    Equiv.Perm α :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

@[simp] lemma mkPerm_apply {α : Type*} [Finite α] (f : α → α) (hf : Injective f) (x : α) :
    mkPerm f hf x = f x := rfl

/-- An `r`-regular idempotent permutation code of distance `|α| - 1`. -/
structure IPC (α : Type*) (r : ℕ) where
  π : α → Fin r → Equiv.Perm α
  fix : ∀ i j x, π i j x = x ↔ x = i
  agree : ∀ i j i' j' x y, (i, j) ≠ (i', j') →
    π i j x = π i' j' x → π i j y = π i' j' y → x = y

/-- A strong code: words with the same second label and different first labels never agree. -/
structure SIPC (α : Type*) (r : ℕ) extends IPC α r where
  sep : ∀ i i' j x, i ≠ i' → π i j x ≠ π i' j x

/-- An `r`-IPC of length `k` exists. -/
def HasIPC (k r : ℕ) : Prop := Nonempty (IPC (Fin k) r)

/-- A strong `r`-IPC of length `k` exists. -/
def HasSIPC (k r : ℕ) : Prop := Nonempty (SIPC (Fin k) r)

section transport

variable {α β : Type*} {r : ℕ}

/-- Transport of a code along a bijection. -/
def IPC.map (C : IPC α r) (e : α ≃ β) : IPC β r where
  π i j := (e.symm.trans (C.π (e.symm i) j)).trans e
  fix i j x := by
    simp only [Equiv.trans_apply]
    rw [Equiv.apply_eq_iff_eq_symm_apply, C.fix, e.symm_apply_eq, Equiv.apply_symm_apply]
  agree i j i' j' x y hne hx hy := by
    simp only [Equiv.trans_apply, EmbeddingLike.apply_eq_iff_eq] at hx hy
    have hne' : (e.symm i, j) ≠ (e.symm i', j') := by
      intro h; apply hne
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨e.symm.injective h.1, h.2⟩
    exact e.symm.injective (C.agree _ _ _ _ _ _ hne' hx hy)

def SIPC.map (C : SIPC α r) (e : α ≃ β) : SIPC β r where
  toIPC := C.toIPC.map e
  sep i i' j x hii' := by
    simp only [IPC.map, Equiv.trans_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    exact C.sep _ _ _ _ (fun h => hii' (e.symm.injective h))

lemma HasIPC.of_card {k r : ℕ} (h : HasIPC k r) [Fintype α] (hα : Fintype.card α = k) :
    Nonempty (IPC α r) := by
  obtain ⟨C⟩ := h
  exact ⟨C.map (Fintype.equivFinOfCardEq hα).symm⟩

lemma HasIPC.mk [Fintype α] (C : IPC α r) : HasIPC (Fintype.card α) r :=
  ⟨C.map (Fintype.equivFin α)⟩

lemma HasSIPC.mk [Fintype α] (C : SIPC α r) : HasSIPC (Fintype.card α) r :=
  ⟨C.map (Fintype.equivFin α)⟩

lemma HasSIPC.of_card {k r : ℕ} (h : HasSIPC k r) [Fintype α] (hα : Fintype.card α = k) :
    Nonempty (SIPC α r) := by
  obtain ⟨C⟩ := h
  exact ⟨C.map (Fintype.equivFinOfCardEq hα).symm⟩

lemma HasSIPC.toHasIPC {k r : ℕ} (h : HasSIPC k r) : HasIPC k r := by
  obtain ⟨C⟩ := h; exact ⟨C.toIPC⟩

/-- Fewer words per symbol. -/
def IPC.restrict (C : IPC α r) {s : ℕ} (hs : s ≤ r) : IPC α s where
  π i j := C.π i (Fin.castLE hs j)
  fix i j x := C.fix _ _ _
  agree i j i' j' x y hne hx hy := by
    refine C.agree _ _ _ _ _ _ ?_ hx hy
    intro h; apply hne
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, Fin.castLE_injective hs h.2⟩

lemma HasIPC.mono {k r s : ℕ} (h : HasIPC k r) (hs : s ≤ r) : HasIPC k s := by
  obtain ⟨C⟩ := h; exact ⟨C.restrict hs⟩

/-- On at most one point every family of identities is a code. -/
def IPC.ofSubsingleton [Subsingleton α] (r : ℕ) : SIPC α r where
  π _ _ := 1
  fix i j x := by simp [Subsingleton.elim x i]
  agree _ _ _ _ x y _ _ _ := Subsingleton.elim x y
  sep i i' _ _ h := (h (Subsingleton.elim i i')).elim

lemma hasIPC_of_le_one {k : ℕ} (hk : k ≤ 1) (r : ℕ) : HasIPC k r := by
  have : Subsingleton (Fin k) := by
    rw [Fin.subsingleton_iff_le_one]; exact hk
  exact ⟨(IPC.ofSubsingleton (α := Fin k) r).toIPC⟩

end transport

section field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The affine code over a field: `x ↦ a (x - i) + i` with `a ≠ 0, 1`. -/
noncomputable def affineSIPC (r : ℕ) (hr : r + 2 ≤ Fintype.card F) : SIPC F r := by
  classical
  have hcard : r ≤ Fintype.card {a : F // a ≠ 0 ∧ a ≠ 1} := by
    have : Fintype.card {a : F // a ≠ 0 ∧ a ≠ 1} = Fintype.card F - 2 := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun a : F => a ≠ 0 ∧ a ≠ 1) =
          (Finset.univ.erase 0).erase 1 := by
        ext a; simp [and_comm]
      rw [this, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      · omega
      · simp
    rw [this]; omega
  let A : Fin r ↪ {a : F // a ≠ 0 ∧ a ≠ 1} :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hcard))
  have inj : ∀ (i : F) (j : Fin r), Injective fun x : F => (A j).1 * (x - i) + i := by
    intro i j x y h
    have h0 := (A j).2.1
    simp only [add_left_inj] at h
    have := mul_left_cancel₀ h0 h
    simpa using this
  exact
  { π := fun i j => mkPerm _ (inj i j)
    fix := by
      intro i j x
      simp only [mkPerm_apply]
      have h1 := (A j).2.2
      constructor
      · intro h
        have : ((A j).1 - 1) * (x - i) = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd (sub_eq_zero.mp h') h1
        · exact sub_eq_zero.mp h'
      · rintro rfl; simp
    agree := by
      intro i j i' j' x y hne hx hy
      simp only [mkPerm_apply] at hx hy
      by_cases hj : j = j'
      · subst hj
        have hi : i ≠ i' := fun h => hne (by rw [h])
        have : (1 - (A j).1) * (i - i') = 0 := by linear_combination hx
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd (sub_eq_zero.mp h').symm (A j).2.2
        · exact absurd (sub_eq_zero.mp h') hi
      · have hA : (A j).1 ≠ (A j').1 := fun h => hj (A.injective (Subtype.ext h))
        have : ((A j).1 - (A j').1) * (x - y) = 0 := by linear_combination hx - hy
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd (sub_eq_zero.mp h') hA
        · exact sub_eq_zero.mp h'
    sep := by
      intro i i' j x hi h
      simp only [mkPerm_apply] at h
      have : (1 - (A j).1) * (i - i') = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact (A j).2.2 (sub_eq_zero.mp h').symm
      · exact hi (sub_eq_zero.mp h') }

lemma hasSIPC_field (r : ℕ) (hr : r + 2 ≤ Fintype.card F) : HasSIPC (Fintype.card F) r :=
  HasSIPC.mk (affineSIPC r hr)

end field

lemma hasSIPC_prime {p : ℕ} (hp : p.Prime) (r : ℕ) (hr : r + 2 ≤ p) : HasSIPC p r := by
  haveI := Fact.mk hp
  have := hasSIPC_field (F := ZMod p) r (by rw [ZMod.card]; exact hr)
  rwa [ZMod.card] at this

section product

variable {α β : Type*} {r : ℕ}

/-- Product of strong codes. -/
def SIPC.prod (C : SIPC α r) (D : SIPC β r) : SIPC (α × β) r where
  π i j := Equiv.prodCongr (C.π i.1 j) (D.π i.2 j)
  fix i j x := by
    show (C.π i.1 j x.1, D.π i.2 j x.2) = x ↔ x = i
    rw [Prod.ext_iff, Prod.ext_iff, C.fix, D.fix]
  agree i j i' j' x y hne hx hy := by
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Prod.ext_iff] at hx hy
    by_cases hj : j = j'
    · subst hj
      exfalso
      by_cases h1 : i.1 = i'.1
      · have h2 : i.2 ≠ i'.2 := fun h2 => hne (by rw [Prod.ext h1 h2])
        exact D.sep _ _ _ _ h2 hx.2
      · exact C.sep _ _ _ _ h1 hx.1
    · have h1 : (i.1, j) ≠ (i'.1, j') := fun h => hj (Prod.ext_iff.mp h).2
      have h2 : (i.2, j) ≠ (i'.2, j') := fun h => hj (Prod.ext_iff.mp h).2
      exact Prod.ext (C.agree _ _ _ _ _ _ h1 hx.1 hy.1) (D.agree _ _ _ _ _ _ h2 hx.2 hy.2)
  sep i i' j x hne h := by
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Prod.ext_iff] at h
    by_cases h1 : i.1 = i'.1
    · have h2 : i.2 ≠ i'.2 := fun h2 => hne (Prod.ext h1 h2)
      exact D.sep _ _ _ _ h2 h.2
    · exact C.sep _ _ _ _ h1 h.1

lemma HasSIPC.mul {a b r : ℕ} (ha : HasSIPC a r) (hb : HasSIPC b r) : HasSIPC (a * b) r := by
  obtain ⟨C⟩ := ha; obtain ⟨D⟩ := hb
  have := HasSIPC.mk (C.prod D)
  simpa using this

end product

/-- MacNeish for codes: if every prime factor of `u ≠ 0` is at least `r + 2`,
there is a strong `r`-IPC of length `u`. -/
theorem hasSIPC_rough (r : ℕ) : ∀ u : ℕ, u ≠ 0 → (∀ p, p.Prime → p ∣ u → r + 2 ≤ p) →
    HasSIPC u r := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu hp
    by_cases h1 : u = 1
    · subst h1
      have : Subsingleton (Fin 1) := inferInstance
      exact ⟨IPC.ofSubsingleton r⟩
    · have hmin := Nat.minFac_prime h1
      have hdvd := Nat.minFac_dvd u
      obtain ⟨w, hw⟩ := hdvd
      have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact hu hw
      have hwlt : w < u := by
        rw [hw]
        have := hmin.two_le
        calc w = 1 * w := by ring
          _ < u.minFac * w := by
            apply Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hw0)
      have hA := hasSIPC_prime hmin r (hp _ hmin (Nat.minFac_dvd u))
      have hB := ih w hwlt hw0 (fun p pp hpw => hp p pp (by rw [hw]; exact Dvd.dvd.mul_left hpw _))
      rw [hw]; exact hA.mul hB

end PermCode
