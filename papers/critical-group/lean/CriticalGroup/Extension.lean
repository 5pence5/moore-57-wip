import CriticalGroup.Pid

/-!
# An extension for operators with two eigenvalues

`B` acts on a free module `Y` with `(B - r)(B - s) = 0`, and `z` is a vector. If one functional takes
a value prime to `s` at `(B - r) z` and one takes a value prime to `r` at `(B - s) z`, then
`Y / (B Y + R z)` is an extension of `(R/s)^(g-1)` by `(R/r)^(f-1)`.
-/

open Module

namespace CriticalGroup
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {Y : Type*} [AddCommGroup Y] [Module R Y] [Module.Free R Y] [Module.Finite R Y]

/-- `B - r`. -/
def shift (B : Y →ₗ[R] Y) (r : R) : Y →ₗ[R] Y := B - r • LinearMap.id

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R Y] [Module.Finite R Y] in
theorem shift_apply (B : Y →ₗ[R] Y) (r : R) (y : Y) : shift B r y = B y - r • y := rfl

section
variable {B : Y →ₗ[R] Y} {r s : R} (hB : ∀ y, B (B y) = (r + s) • B y - (r * s) • y)
include hB

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R Y] [Module.Finite R Y] in
theorem shift_map (y : Y) : shift B r (B y) = s • shift B r y := by
  rw [shift_apply, shift_apply, hB]; module

/-- **The extension.** `f` is the rank of the `r`-eigenvectors and `g` the rank of the image of `B - r`. -/
theorem extension (hs : s ≠ 0) (z : Y) (ψ ψ' : Y →ₗ[R] R) (h1 : IsCoprime (ψ (shift B r z)) s)
    (h2 : IsCoprime (ψ' (shift B s z)) r) :
    ∃ (i : (Fin (finrank R (LinearMap.ker (shift B r)) - 1) → R ⧸ Ideal.span {r}) →ₗ[R]
        Y ⧸ (LinearMap.range B ⊔ R ∙ z))
      (q : (Y ⧸ (LinearMap.range B ⊔ R ∙ z)) →ₗ[R]
        (Fin (finrank R (LinearMap.range (shift B r)) - 1) → R ⧸ Ideal.span {s})),
      Function.Injective i ∧ Function.Surjective q ∧ Function.Exact i q := by
  let E := LinearMap.ker (shift B r)
  let W := LinearMap.range (shift B r)
  have : Module.Free R E := free_sub _
  have : Module.Free R W := free_sub _
  have Ee : ∀ y ∈ E, B y = r • y := fun y hy => sub_eq_zero.1 (LinearMap.mem_ker.1 hy)
  let te : E := ⟨shift B s z, LinearMap.mem_ker.2 (by
    rw [shift_apply B s, map_sub, shift_map hB, map_smul, sub_self])⟩
  let zw : W := ⟨shift B r z, _, rfl⟩
  obtain ⟨eE⟩ := quotient_equiv te (ψ' ∘ₗ E.subtype) h2
  obtain ⟨eW⟩ := quotient_equiv zw (ψ ∘ₗ W.subtype) h1
  let NE := LinearMap.range (r • (LinearMap.id : E →ₗ[R] E)) ⊔ R ∙ te
  let NW := LinearMap.range (s • (LinearMap.id : W →ₗ[R] W)) ⊔ R ∙ zw
  let P := LinearMap.range B ⊔ R ∙ z
  have onP : ∀ y, B y ∈ P := fun y => Submodule.mem_sup_left ⟨y, rfl⟩
  have zP : z ∈ P := Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)
  have split : ∀ y ∈ P, ∃ (y' : Y) (c : R), y = B y' + c • z := by
    intro y hy
    obtain ⟨_, ⟨y', rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    exact ⟨y', c, rfl⟩
  have h3 : NE ≤ P.comap E.subtype := by
    refine sup_le ?_ ?_
    · rintro _ ⟨e, rfl⟩
      change r • (e : Y) ∈ P
      rw [← Ee _ e.2]; exact onP _
    · rw [Submodule.span_singleton_le_iff_mem]
      exact P.sub_mem (onP _) (P.smul_mem _ zP)
  have h4 : P ≤ NW.comap (shift B r).rangeRestrict := by
    intro y hy
    obtain ⟨y', c, rfl⟩ := split y hy
    have : (shift B r).rangeRestrict (B y' + c • z) =
        s • (shift B r).rangeRestrict y' + c • zw :=
      Subtype.ext (by simp [shift_map hB, zw])
    rw [Submodule.mem_comap, this]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  let i₀ := NE.mapQ P E.subtype h3
  let q₀ := P.mapQ NW (shift B r).rangeRestrict h4
  have hi : Function.Injective i₀ := by
    rw [injective_iff_map_eq_zero]
    intro a
    obtain ⟨e, rfl⟩ := NE.mkQ_surjective a
    intro he
    have heP : (e : Y) ∈ P := by
      rwa [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at he
    obtain ⟨y, c, hy⟩ := split _ heP
    have h5 : s • shift B r y + c • shift B r z = 0 := by
      rw [← shift_map hB, ← map_smul, ← map_add, ← hy]; exact LinearMap.mem_ker.1 e.2
    have h6 : s ∣ c := by
      have h7 := congrArg ψ h5
      rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at h7
      exact h1.symm.dvd_of_dvd_mul_right ⟨-ψ (shift B r y), by linear_combination h7⟩
    obtain ⟨c, rfl⟩ := h6
    have h7 : shift B r (y + c • z) = 0 := by
      have : s • shift B r (y + c • z) = 0 := by
        rw [map_add, map_smul, smul_add, smul_smul]; exact h5
      exact (smul_eq_zero.1 this).resolve_left hs
    have h8 : e = r • (⟨_, LinearMap.mem_ker.2 h7⟩ : E) + (-c) • te := by
      apply Subtype.ext
      change (e : Y) = r • (y + c • z) + (-c) • shift B s z
      rw [← Ee _ (LinearMap.mem_ker.2 h7), hy, map_add, map_smul, shift_apply]
      module
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, h8]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hq : Function.Surjective q₀ := by
    intro a
    obtain ⟨⟨w, y, rfl⟩, rfl⟩ := NW.mkQ_surjective a
    exact ⟨P.mkQ y, rfl⟩
  have hex : Function.Exact i₀ q₀ := by
    intro a
    obtain ⟨y, rfl⟩ := P.mkQ_surjective a
    constructor
    · intro h
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at h
      obtain ⟨_, ⟨⟨_, y', rfl⟩, rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.1 h
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      have h5 : shift B r y = shift B r (B y' + c • z) := by
        rw [map_add, map_smul, shift_map hB]; exact (congrArg Subtype.val hab).symm
      refine ⟨NE.mkQ ⟨y - (B y' + c • z), LinearMap.mem_ker.2 (by rw [map_sub, h5, sub_self])⟩, ?_⟩
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      change y - (B y' + c • z) - y ∈ P
      rw [sub_sub_cancel_left]
      exact P.neg_mem (P.add_mem (onP _) (P.smul_mem _ zP))
    · rintro ⟨b, hb⟩
      obtain ⟨e, rfl⟩ := NE.mkQ_surjective b
      rw [← hb]
      have : (shift B r).rangeRestrict (e : Y) = 0 := Subtype.ext (LinearMap.mem_ker.1 e.2)
      change NW.mkQ ((shift B r).rangeRestrict (e : Y)) = 0
      rw [this, map_zero]
  refine ⟨i₀ ∘ₗ eE.symm.toLinearMap, eW.toLinearMap ∘ₗ q₀, hi.comp eE.symm.injective,
    eW.surjective.comp hq, ?_⟩
  intro a
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (hex a).1 (eW.injective (by simpa using h))
    exact ⟨eE b, by simpa using hb⟩
  · rintro ⟨b, rfl⟩
    have := (hex (i₀ (eE.symm b))).2 ⟨_, rfl⟩
    simp [this]

/-- The trace of `B` is `r f + s g`. -/
theorem trace_two : LinearMap.trace R Y B = r * finrank R (LinearMap.ker (shift B r)) +
    s * finrank R (LinearMap.range (shift B r)) := by
  let e := (shift B r).quotKerEquivRange
  have : Module.Free R (LinearMap.ker (shift B r)) := free_sub _
  have : Module.Free R (LinearMap.range (shift B r)) := free_sub _
  have : Module.Free R (Y ⧸ LinearMap.ker (shift B r)) := Module.Free.of_equiv e.symm
  have hE : ∀ x ∈ LinearMap.ker (shift B r), B x ∈ LinearMap.ker (shift B r) := fun x hx => by
    rw [LinearMap.mem_ker, shift_map hB, LinearMap.mem_ker.1 hx, smul_zero]
  rw [trace_eq_add (N := LinearMap.ker (shift B r)) B hE]
  have h2 : B.restrict hE = r • LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (sub_eq_zero.1 (LinearMap.mem_ker.1 x.2))
  have h3 : (LinearMap.ker (shift B r)).mapQ (LinearMap.ker (shift B r)) B hE = s • LinearMap.id := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨x, rfl⟩ := (LinearMap.ker (shift B r)).mkQ_surjective a
    refine (Submodule.Quotient.eq _).2 (LinearMap.mem_ker.2 ?_)
    rw [map_sub, shift_map hB, map_smul, sub_self]
  rw [h2, h3, map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_id, e.finrank_eq,
    smul_eq_mul, smul_eq_mul]

end
end CriticalGroup
