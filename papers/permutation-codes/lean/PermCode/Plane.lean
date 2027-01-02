import PermCode.Basic

/-!
# A `(q-1)`-IPC of length `q² + 1` (Bereg–Dukes, Theorem 4.1)

`L` is a field of size `q²` and `H` an additive subgroup of size `q` such that
`s ∈ H \ {0}` and `a s ∈ H` force `a ∈ H` (a subfield). Symbols: `L` and a new point `∞`
(`none`). Each coset `k` of `H` gets a multiplier `A k ∉ H`; the affine word
`x ↦ A k x + b` has exactly one point `z` with `z` and its image in `k`; we send `z` to `∞`
and `∞` to the image of `z`. The words `x ↦ x + β` with `β ≠ 0`, fixing `∞`, are added.
-/

namespace PermCode

open Function

namespace Plane

variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] {H : AddSubgroup L}

local notation "Cl" => L ⧸ H

lemma mk_eq_iff (x y : L) : (x : Cl) = (y : Cl) ↔ x - y ∈ H := by
  rw [QuotientAddGroup.eq, ← neg_mem_iff]; simp [sub_eq_add_neg, add_comm]

lemma key (hdiv : ∀ s ∈ H, s ≠ 0 → ∀ a : L, a * s ∈ H → a ∈ H) {a : L} (ha : a ∉ H)
    {x x' : L} (h1 : x - x' ∈ H) (h2 : a * (x - x') ∈ H) : x = x' := by
  by_contra h
  exact ha (hdiv _ h1 (sub_ne_zero.mpr h) a h2)

/-- For `a ∉ H`, each coset and each shift have exactly one point `z`. -/
lemma zex (hdiv : ∀ s ∈ H, s ≠ 0 → ∀ a : L, a * s ∈ H → a ∈ H)
    (hcard : Nat.card L = Nat.card H * Nat.card H) {a : L} (ha : a ∉ H)
    (k : Cl) (b : L) : ∃! z : L, (z : Cl) = k ∧ ((a * z + b : L) : Cl) = k := by
  classical
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective k
  have hex : ∃ z : L, (z : Cl) = c ∧ ((a * z + b : L) : Cl) = c := by
    let Ψ : H × H → L := fun s => c + s.2 - a * (c + s.1)
    have hΨ : Injective Ψ := by
      rintro ⟨s1, s2⟩ ⟨s1', s2'⟩ h
      simp only [Ψ] at h
      have h1 : (s1 : L) - s1' ∈ H := H.sub_mem s1.2 s1'.2
      have h2 : a * ((s1 : L) - s1') ∈ H := by
        have : a * ((s1 : L) - s1') = s2 - s2' := by linear_combination -h
        rw [this]; exact H.sub_mem s2.2 s2'.2
      have e1 := key hdiv ha h1 h2
      have e2 : (s2 : L) = s2' := by rw [e1] at h; linear_combination h
      rw [Subtype.ext e1, Subtype.ext e2]
    have hc : Fintype.card (H × H) = Fintype.card L := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, hcard]
    obtain ⟨⟨s1, s2⟩, hs⟩ := ((Fintype.bijective_iff_injective_and_card Ψ).mpr ⟨hΨ, hc⟩).2 b
    simp only [Ψ] at hs
    refine ⟨c + s1, ?_, ?_⟩
    · rw [mk_eq_iff]; simp
    · rw [mk_eq_iff, ← hs]; simp
  obtain ⟨z, hz⟩ := hex
  refine ⟨z, hz, ?_⟩
  rintro y ⟨hy1, hy2⟩
  rw [← hz.1, mk_eq_iff] at hy1
  rw [← hz.2, mk_eq_iff] at hy2
  apply key hdiv ha hy1
  have : a * (y - z) = (a * y + b) - (a * z + b) := by ring
  rw [this]; exact hy2

variable (hdiv : ∀ s ∈ H, s ≠ 0 → ∀ a : L, a * s ∈ H → a ∈ H)
  (hcard : Nat.card L = Nat.card H * Nat.card H)

/-- The special point of the word `x ↦ a x + b` in the coset `k`. -/
noncomputable def zpt {a : L} (ha : a ∉ H) (k : Cl) (b : L) : L :=
  (zex hdiv hcard ha k b).exists.choose

lemma zpt_spec {a : L} (ha : a ∉ H) (k : Cl) (b : L) :
    ((zpt hdiv hcard ha k b : L) : Cl) = k ∧ ((a * zpt hdiv hcard ha k b + b : L) : Cl) = k :=
  (zex hdiv hcard ha k b).exists.choose_spec

/-- The extended word. -/
def extFun (a b z : L) : Option L → Option L
  | none => some (a * z + b)
  | some x => if x = z then none else some (a * x + b)

lemma extFun_inj {a : L} (ha : a ≠ 0) (b z : L) : Injective (extFun a b z) := by
  intro y y' h
  rcases y with _ | x <;> rcases y' with _ | x' <;> simp only [extFun] at h
  · rfl
  · split_ifs at h with hx' <;> simp_all [eq_comm]
  · split_ifs at h with hx <;> simp_all [eq_comm]
  · split_ifs at h with hx hx' hx' <;> simp_all


/-- The words fixing `∞`. -/
def tauFun (β : L) : Option L → Option L
  | none => none
  | some x => some (x + β)

lemma tauFun_inj (β : L) : Injective (tauFun β) := by
  intro y y' h
  rcases y with _ | x <;> rcases y' with _ | x' <;> simp_all [tauFun]

lemma ext_fix {a b z x0 : L} (ha1 : a ≠ 1) (hb : b = x0 - a * x0) (hz : z ≠ x0)
    (y : Option L) : extFun a b z y = y ↔ y = some x0 := by
  rcases y with _ | x
  · simp [extFun]
  · simp only [extFun, Option.some.injEq]
    split_ifs with hx
    · subst hx; simp [hz]
    · simp only [Option.some.injEq]
      constructor
      · intro h
        have : (a - 1) * (x - x0) = 0 := by rw [hb] at h; linear_combination h
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd (sub_eq_zero.mp h') ha1
        · exact sub_eq_zero.mp h'
      · rintro rfl; rw [hb]; ring

lemma tau_fix {β : L} (hβ : β ≠ 0) (y : Option L) : tauFun β y = y ↔ y = none := by
  rcases y with _ | x <;> simp [tauFun, hβ]

lemma ext_agree_same {a b b' z z' : L} (hbb : b ≠ b') (y1 y2 : Option L)
    (h1 : extFun a b z y1 = extFun a b' z' y1) (h2 : extFun a b z y2 = extFun a b' z' y2) :
    y1 = y2 := by
  have cls : ∀ y, extFun a b z y = extFun a b' z' y →
      (y = none ∧ a * z + b = a * z' + b') ∨ (y = some z ∧ z = z') := by
    intro y hy
    rcases y with _ | x
    · left; simpa [extFun] using hy
    · right
      simp only [extFun] at hy
      split_ifs at hy with hx hx' hx' <;> simp_all
  rcases cls y1 h1 with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases cls y2 h2 with ⟨e2, f2⟩ | ⟨e2, f2⟩
  · rw [e1, e2]
  · exfalso; rw [f2] at f1; exact hbb (by simpa using f1)
  · exfalso; rw [f1] at f2; exact hbb (by simpa using f2)
  · rw [e1, e2]

lemma ext_agree_diff {a a' b b' z z' : L} (haa : a ≠ a') (hz : z ≠ z')
    (hn : a * z + b ≠ a' * z' + b') (y1 y2 : Option L)
    (h1 : extFun a b z y1 = extFun a' b' z' y1) (h2 : extFun a b z y2 = extFun a' b' z' y2) :
    y1 = y2 := by
  have cls : ∀ y, extFun a b z y = extFun a' b' z' y →
      ∃ x, y = some x ∧ a * x + b = a' * x + b' := by
    intro y hy
    rcases y with _ | x
    · simp only [extFun, Option.some.injEq] at hy; exact absurd hy hn
    · simp only [extFun] at hy
      split_ifs at hy with hx hx' hx' <;>
        first | exact absurd (hx.symm.trans hx') hz | exact ⟨x, rfl, by simpa using hy⟩ | simp at hy
  obtain ⟨x1, rfl, e1⟩ := cls y1 h1
  obtain ⟨x2, rfl, e2⟩ := cls y2 h2
  have : (a - a') * (x1 - x2) = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) haa
  · rw [sub_eq_zero.mp h]

lemma ext_tau_agree {a b z β : L} (ha1 : a ≠ 1) (y1 y2 : Option L)
    (h1 : extFun a b z y1 = tauFun β y1) (h2 : extFun a b z y2 = tauFun β y2) : y1 = y2 := by
  have cls : ∀ y, extFun a b z y = tauFun β y → ∃ x, y = some x ∧ a * x + b = x + β := by
    intro y hy
    rcases y with _ | x
    · simp [extFun, tauFun] at hy
    · simp only [extFun, tauFun] at hy
      split_ifs at hy with hx <;> first | exact ⟨x, rfl, by simpa using hy⟩ | simp at hy
  obtain ⟨x1, rfl, e1⟩ := cls y1 h1
  obtain ⟨x2, rfl, e2⟩ := cls y2 h2
  have : (a - 1) * (x1 - x2) = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) ha1
  · rw [sub_eq_zero.mp h]

lemma tau_tau_agree {β β' : L} (hb : β ≠ β') (y1 y2 : Option L)
    (h1 : tauFun β y1 = tauFun β' y1) (h2 : tauFun β y2 = tauFun β' y2) : y1 = y2 := by
  have cls : ∀ y, tauFun β y = tauFun β' y → y = none := by
    intro y hy
    rcases y with _ | x
    · rfl
    · simp [tauFun] at hy; exact absurd hy hb
  rw [cls y1 h1, cls y2 h2]

end Plane

open Plane in
/-- **Bereg–Dukes, Theorem 4.1** (abstract form). -/
theorem plane_code {L : Type*} [Field L] [Fintype L] [DecidableEq L] (H : AddSubgroup L)
    (hone : (1 : L) ∈ H) (hdiv : ∀ s ∈ H, s ≠ 0 → ∀ a : L, a * s ∈ H → a ∈ H)
    (hcard : Nat.card L = Nat.card H * Nat.card H) (hQ : 2 ≤ Nat.card H) :
    Nonempty (IPC (Option L) (Nat.card H - 1)) := by
  classical
  set Q := Nat.card H with hQdef
  haveI : Fintype (L ⧸ H) := Fintype.ofFinite _
  have hCl : Fintype.card (L ⧸ H) = Q := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    rw [hcard, ← hQdef] at h
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.eq_of_mul_eq_mul_right (by omega) h).symm
  have hL : Fintype.card L = Q * Q := by rw [← Nat.card_eq_fintype_card, hcard]
  have hH : Fintype.card {a : L // a ∈ H} = Q := by
    rw [← Nat.card_eq_fintype_card]
  have hA : Fintype.card (L ⧸ H) ≤ Fintype.card {a : L // a ∉ H} := by
    rw [Fintype.card_subtype_compl, hH, hL, hCl]
    have : Q ≤ Q * Q - Q := by
      have : Q * 2 ≤ Q * Q := Nat.mul_le_mul_left _ hQ
      omega
    exact this
  let A : (L ⧸ H) ↪ {a : L // a ∉ H} :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hA)
  have hE : ∀ c : L ⧸ H, Fintype.card (Fin (Q - 1)) ≤ Fintype.card {k : L ⧸ H // k ≠ c} := by
    intro c
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hCl]
  let E : ∀ c : L ⧸ H, Fin (Q - 1) ↪ {k : L ⧸ H // k ≠ c} := fun c =>
    Classical.choice (Function.Embedding.nonempty_of_card_le (hE c))
  have hB : Fintype.card (Fin (Q - 1)) ≤ Fintype.card {b : L // b ≠ 0} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hL]
    have : Q ≤ Q * Q := Nat.le_mul_self Q
    omega
  let B : Fin (Q - 1) ↪ {b : L // b ≠ 0} :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hB)
  have hA0 : ∀ k, (A k).1 ≠ 0 := fun k h => (A k).2 (h ▸ H.zero_mem)
  have hA1 : ∀ k, (A k).1 ≠ 1 := fun k h => (A k).2 (h ▸ hone)
  -- the data of word `(x0, j)`
  let kk : L → Fin (Q - 1) → L ⧸ H := fun x0 j => (E (x0 : L ⧸ H) j).1
  let aa : L → Fin (Q - 1) → L := fun x0 j => (A (kk x0 j)).1
  let bb : L → Fin (Q - 1) → L := fun x0 j => x0 - aa x0 j * x0
  let zz : L → Fin (Q - 1) → L := fun x0 j => zpt hdiv hcard (A (kk x0 j)).2 (kk x0 j) (bb x0 j)
  have hzz : ∀ x0 j, ((zz x0 j : L) : L ⧸ H) = kk x0 j ∧
      ((aa x0 j * zz x0 j + bb x0 j : L) : L ⧸ H) = kk x0 j :=
    fun x0 j => zpt_spec hdiv hcard (A (kk x0 j)).2 (kk x0 j) (bb x0 j)
  let F : Option L → Fin (Q - 1) → Option L → Option L := fun i j =>
    match i with
    | none => tauFun (B j).1
    | some x0 => extFun (aa x0 j) (bb x0 j) (zz x0 j)
  have Finj : ∀ i j, Injective (F i j) := by
    intro i j
    rcases i with _ | x0
    · exact tauFun_inj _
    · exact extFun_inj (hA0 _) _ _
  have hzne : ∀ x0 j, zz x0 j ≠ x0 := by
    intro x0 j h
    have := (hzz x0 j).1
    rw [h] at this
    exact (E (x0 : L ⧸ H) j).2 this.symm
  refine ⟨{ π := fun i j => mkPerm (F i j) (Finj i j), fix := ?_, agree := ?_ }⟩
  · intro i j y
    simp only [mkPerm_apply]
    rcases i with _ | x0
    · exact tau_fix (B j).2 y
    · exact ext_fix (hA1 _) rfl (hzne x0 j) y
  · intro i j i' j' y1 y2 hne h1 h2
    simp only [mkPerm_apply] at h1 h2
    rcases i with _ | x0 <;> rcases i' with _ | x0'
    · have hjj : j ≠ j' := fun h => hne (by rw [h])
      have : (B j).1 ≠ (B j').1 := fun h => hjj (B.injective (Subtype.ext h))
      exact tau_tau_agree this y1 y2 h1 h2
    · exact ext_tau_agree (hA1 _) y1 y2 h1.symm h2.symm
    · exact ext_tau_agree (hA1 _) y1 y2 h1 h2
    · by_cases hk : kk x0 j = kk x0' j'
      · have haa : aa x0 j = aa x0' j' := by simp only [aa, hk]
        have hbb : bb x0 j ≠ bb x0' j' := by
          intro hb
          simp only [bb] at hb
          rw [haa] at hb
          have : (1 - aa x0' j') * (x0 - x0') = 0 := by linear_combination hb
          rcases mul_eq_zero.mp this with h | h
          · exact hA1 _ (sub_eq_zero.mp h).symm
          · have hx : x0 = x0' := sub_eq_zero.mp h
            subst hx
            apply hne
            have : E (x0 : L ⧸ H) j = E (x0 : L ⧸ H) j' := Subtype.ext hk
            rw [(E _).injective this]
        simp only [F] at h1 h2
        rw [haa] at h1 h2
        exact ext_agree_same hbb y1 y2 h1 h2
      · have haa : aa x0 j ≠ aa x0' j' := by
          intro h
          exact hk (A.injective (Subtype.ext h))
        have hz : zz x0 j ≠ zz x0' j' := by
          intro h
          apply hk
          rw [← (hzz x0 j).1, ← (hzz x0' j').1, h]
        have hn : aa x0 j * zz x0 j + bb x0 j ≠ aa x0' j' * zz x0' j' + bb x0' j' := by
          intro h
          apply hk
          rw [← (hzz x0 j).2, ← (hzz x0' j').2, h]
        exact ext_agree_diff haa hz hn y1 y2 h1 h2

end PermCode
