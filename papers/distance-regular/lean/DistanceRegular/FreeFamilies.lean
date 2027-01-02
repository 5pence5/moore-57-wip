import DistanceRegular.FreeScheme
/-! # Infinite families of distance-regular graphs without free involutions -/
namespace DistanceRegular.Free
open Finset Matrix
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A function on `{0,1,2,3}` given by its values. -/
def four {α : Type*} [Zero α] (a b c d : α) : ℕ → α
  | 0 => a | 1 => b | 2 => c | 3 => d | _ => 0

/-- The array of the collinearity graph of a generalised hexagon of order `(s, t)`. -/
abbrev hexB (s t : ℕ) : ℕ → ℕ := four (s * (t + 1)) (s * t) (s * t) 0
abbrev hexC (t : ℕ) : ℕ → ℕ := four 0 1 1 (t + 1)

/-- Coefficients of the projector (times an odd number) used for hexagons. -/
def hexQ (s t : ℤ) : ℕ → ℤ := four
  (s^4*t^2 - s^3*t^2 + s^3*t + s^2*t^2 - s^2*t + s^2 - s*t^2 + s*t + t^2)
  (-t*(s - 1)*(s^2*t + s + t)) (s^2*t^2 - s*t^2 + s*t + s + t^2) (-(s - 1)*(t - 1)*(t + 1))

def hexR (s t : ℤ) : ℕ → ℤ := fun j =>
  let q := hexQ s t; let k := s * (t + 1); let a := s - 1
  four ((t + 1) * (q 0 - k * q 2) + q 3 * a * k)
    ((t + 1) * (q 1 - a * q 2) + q 3 * (- k + a * a - s * t))
    ((t + 1) * q 2 + q 3 * (-2 * a)) (q 3) j

theorem hex_sq {s t : ℕ} (h : IsDRG G (hexB s t) (hexC t)) :
    mat G (hexQ s t) * mat G (hexQ s t) =
      (((s^2 + s*t + t^2) * (s^2*t^2 + s*t + 1) : ℕ) : ℤ) • mat G (hexQ s t) := by
  have := h.mat_mul (d := 3) rfl 4 (hexR s t) (e := (t : ℤ) + 1) (by positivity) (g := hexQ s t)
    (g' := hexQ s t) (g'' := fun i => (((s^2 + s*t + t^2) * (s^2*t^2 + s*t + 1) : ℕ) : ℤ) * hexQ s t i)
    (by intro i hi; interval_cases i <;>
          simp [sum_range_succ, op, hexR, hexQ, four] <;> ring)
    (by intro i hi; interval_cases i <;>
          simp [sum_range_succ, op, hexR, hexQ, four] <;> ring)
  rw [this]; ext x y; simp [mat]

/-- **Generalised hexagons.** A distance-regular graph with the parameters of the collinearity graph of
a generalised hexagon of order `(s, t)`, `s` odd, `s > 1`, `t > 1`: every automorphism of order two
fixes a vertex. -/
theorem hexagon {s t : ℕ} (h : IsDRG G (hexB s t) (hexC t)) (hs : Odd s) (hs1 : 1 < s) (ht : 1 < t)
    (σ : G ≃g G) (h2 : ∀ v, σ (σ v) = v) : ∃ v, σ v = v := by
  by_contra hc
  push Not at hc
  have hN : Odd (((s^2 + s*t + t^2) * (s^2*t^2 + s*t + 1) : ℕ) : ℤ) := by
    obtain ⟨u, rfl⟩ := hs
    rw [Int.odd_natCast, Nat.odd_iff]
    rcases Nat.even_or_odd' t with ⟨w, rfl | rfl⟩ <;> simp [Nat.pow_mod, Nat.add_mod, Nat.mul_mod]
  have tr := free_sum σ h2 hc hN (hex_sq h)
  have d2 : ∀ v, G.dist v (σ v) ≠ 2 := h.mid σ h2 hc (by simp [op, four])
  have hs' : (1 : ℤ) < s := by exact_mod_cast hs1
  have ht' : (1 : ℤ) < t := by exact_mod_cast ht
  have neg : ∀ v, hexQ s t (G.dist v (σ v)) < 0 := by
    intro v
    have l := h.dist_le (d := 3) rfl v (σ v)
    have l0 : G.dist v (σ v) ≠ 0 := fun e => hc v (h.conn.dist_eq_zero_iff.1 e).symm
    have l2 := d2 v
    have : G.dist v (σ v) = 1 ∨ G.dist v (σ v) = 3 := by omega
    have a1 : (0 : ℤ) < s - 1 := by linarith
    have a2 : (0 : ℤ) < t - 1 := by linarith
    have a3 : (0 : ℤ) < t := by linarith
    have a4 : (0 : ℤ) < s := by linarith
    rcases this with e | e <;> rw [e] <;> simp only [hexQ, four]
    · have : (0 : ℤ) < t * (s - 1) * (s^2*t + s + t) := by positivity
      linarith
    · have : (0 : ℤ) < (s - 1) * (t - 1) * (t + 1) := by positivity
      linarith
  have := h.conn.nonempty
  exact absurd tr (sum_neg (fun v _ => neg v) univ_nonempty).ne

/-- The array of the unitary nonisotropics graph. -/
abbrev uniB (q : ℕ) : ℕ → ℕ := four (q^2 - q) (q^2 - q - 2) (q + 1) 0
abbrev uniC (q : ℕ) : ℕ → ℕ := four 0 1 1 (q^2 - 2*q)

def uniQ (q : ℤ) : ℕ → ℤ := four ((q - 1)^3 * (q + 1)) (q + 1) (q + 1) (-(q * (q - 2)))

def uniR (q : ℤ) : ℕ → ℤ := fun j =>
  let p := uniQ q; let k := q^2 - q; let a := q^2 - 2*q - 2; let c := q^2 - 2*q
  four (c * (p 0 - k * p 2) + p 3 * a * k)
    (c * (p 1 - p 2) + p 3 * (- k + a - (k - 2)))
    (c * p 2 + p 3 * (-1 - a)) (p 3) j

theorem uni_sq {q : ℕ} (hq : 2 < q) (h : IsDRG G (uniB q) (uniC q)) :
    mat G (uniQ q) * mat G (uniQ q) =
      (((q - 1) * (q + 1) * (q^2 - q + 1) : ℕ) : ℤ) • mat G (uniQ q) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 3 := ⟨q - 3, by omega⟩
  have e1 : (r + 3)^2 - (r + 3) = r^2 + 5*r + 6 := by
    have : (r + 3)^2 = r^2 + 5*r + 6 + (r + 3) := by ring
    omega
  have e2 : (r + 3)^2 - 2*(r + 3) = r^2 + 4*r + 3 := by
    have : (r + 3)^2 = r^2 + 4*r + 3 + 2*(r + 3) := by ring
    omega
  have e3 : r^2 + 5*r + 6 - 2 = r^2 + 5*r + 4 := by omega
  have e4 : r + 3 - 1 = r + 2 := by omega
  unfold uniB uniC at h
  rw [e1, e2, e3] at h
  rw [e1, e4]
  have := h.mat_mul (d := 3) rfl 4 (uniR (r + 3)) (e := (r : ℤ)^2 + 4*r + 3) (by positivity)
    (g := uniQ (r + 3)) (g' := uniQ (r + 3))
    (g'' := fun i => (((r + 2) * (r + 3 + 1) * (r^2 + 5*r + 6 + 1) : ℕ) : ℤ) * uniQ (r + 3) i)
    (by intro i hi; interval_cases i <;>
          simp [sum_range_succ, op, uniR, uniQ, four] <;> ring)
    (by intro i hi; interval_cases i <;>
          simp [sum_range_succ, op, uniR, uniQ, four] <;> ring)
  push_cast at this ⊢
  rw [this]; ext x y; simp [mat]

/-- **Unitary parameters.** A distance-regular graph with array
`{q²-q, q²-q-2, q+1; 1, 1, q²-2q}`, `q > 2` even: every automorphism of order two fixes a vertex. -/
theorem unitary {q : ℕ} (hq : 2 < q) (he : Even q) (h : IsDRG G (uniB q) (uniC q))
    (σ : G ≃g G) (h2 : ∀ v, σ (σ v) = v) : ∃ v, σ v = v := by
  by_contra hc
  push Not at hc
  have hN : Odd (((q - 1) * (q + 1) * (q^2 - q + 1) : ℕ) : ℤ) := by
    have a : q ≤ q^2 := by nlinarith
    push_cast [Nat.cast_sub a, Nat.cast_sub (show 1 ≤ q by omega)]
    obtain ⟨u, rfl⟩ := he
    exact ⟨(8*u^4 - 4*u^3 + u - 1 : ℤ), by push_cast; ring⟩
  have tr := free_sum σ h2 hc hN (uni_sq hq h)
  have b0 : 2 ≤ q^2 - q := by
    have : q * 3 ≤ q^2 := by nlinarith
    omega
  have d1 : ∀ v, G.dist v (σ v) ≠ 1 := h.mid σ h2 hc (by
    simp only [op, four]; push_cast [b0]; norm_num)
  have d2 : ∀ v, G.dist v (σ v) ≠ 2 := h.mid σ h2 hc (by simp [op, four])
  have hq' : (2 : ℤ) < q := by exact_mod_cast hq
  have neg : ∀ v, uniQ q (G.dist v (σ v)) < 0 := by
    intro v
    have l := h.dist_le (d := 3) rfl v (σ v)
    have l0 : G.dist v (σ v) ≠ 0 := fun e => hc v (h.conn.dist_eq_zero_iff.1 e).symm
    have l1 := d1 v
    have l2 := d2 v
    have e : G.dist v (σ v) = 3 := by omega
    rw [e]; simp only [uniQ, four]
    nlinarith
  have := h.conn.nonempty
  exact absurd tr (sum_neg (fun v _ => neg v) univ_nonempty).ne

end DistanceRegular.Free
