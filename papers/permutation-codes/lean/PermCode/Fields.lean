import PermCode.Plane

/-!
# The two codes from a field of order `q²`, `q = p^a`
-/

namespace PermCode

theorem hasIPC_plane {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    HasIPC (p ^ a * p ^ a + 1) (p ^ a - 1) := by
  classical
  haveI := Fact.mk hp
  let K := GaloisField p a
  let L := GaloisField p (2 * a)
  haveI : Fintype L := Fintype.ofFinite _
  have hdvd : Module.finrank (ZMod p) K ∣ Module.finrank (ZMod p) L := by
    rw [GaloisField.finrank p ha, GaloisField.finrank p (by omega)]
    exact Dvd.intro_left 2 rfl
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  let f : K →+* L := φ.toRingHom
  have finj : Function.Injective f := f.injective
  let H : AddSubgroup L := f.toAddMonoidHom.range
  have hone : (1 : L) ∈ H := ⟨1, by simp⟩
  have hdiv : ∀ s ∈ H, s ≠ 0 → ∀ c : L, c * s ∈ H → c ∈ H := by
    rintro s ⟨u, rfl⟩ hs c ⟨v, hv⟩
    refine ⟨v / u, ?_⟩
    change f v = c * f u at hv
    change f u ≠ 0 at hs
    change f (v / u) = c
    rw [map_div₀, hv]
    field_simp
  have hH : Nat.card H = p ^ a := by
    have : Nat.card H = Nat.card K := by
      exact Nat.card_congr (AddMonoidHom.ofInjective (f := f.toAddMonoidHom) finj).toEquiv.symm
    rw [this, GaloisField.card p a ha]
  have hL : Nat.card L = Nat.card H * Nat.card H := by
    rw [hH, GaloisField.card p (2 * a) (by omega), ← pow_add]; ring_nf
  have hQ : 2 ≤ Nat.card H := by
    rw [hH]
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero ha)
  obtain ⟨C⟩ := plane_code H hone hdiv hL hQ
  have := HasIPC.mk C
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card, hL, hH] at this
  exact this

theorem hasSIPC_square {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (r : ℕ)
    (hr : r + 2 ≤ p ^ a * p ^ a) : HasSIPC (p ^ a * p ^ a) r := by
  classical
  haveI := Fact.mk hp
  let L := GaloisField p (2 * a)
  haveI : Fintype L := Fintype.ofFinite _
  have hL : Fintype.card L = p ^ a * p ^ a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * a) (by omega), ← pow_add]; ring_nf
  have := hasSIPC_field (F := L) r (by rw [hL]; exact hr)
  rwa [hL] at this

end PermCode
