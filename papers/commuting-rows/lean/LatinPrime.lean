import Mathlib
/-! # Three rows over the shifts of `ZMod p`

If three permutations use, at every point, three different shifts `a, b, c` between them, none of the shifts
is zero and none of the permutations is a shift, then no two of them commute. -/
namespace NearGroup
variable {p : ℕ} [Fact p.Prime]

theorem closed_all {P : ZMod p → Prop} {v : ZMod p} (hv : v ≠ 0) (hP : ∀ x, P x → P (x + v)) {x0 : ZMod p}
    (h0 : P x0) (y : ZMod p) : P y := by
  have h : ∀ n : ℕ, P (x0 + n * v) := fun n => by
    induction n with
    | zero => simpa using h0
    | succ n ih => have := hP _ ih; push_cast; convert this using 1; ring
  have := h ((y - x0) / v).val
  rw [ZMod.natCast_val, ZMod.cast_id', id, div_mul_cancel₀ _ hv] at this
  simpa using this

/-- `h` uses only the shifts `c + u`, `c`, `c - u`. -/
def Near (c u : ZMod p) (h : ZMod p → ZMod p) : Prop :=
  ∀ x, h x = x + c + u ∨ h x = x + c ∨ h x = x + c - u

def NotShift (h : ZMod p → ZMod p) : Prop := ∀ s, ∃ x, h x ≠ x + s

section Struct
variable {c u : ZMod p} {h : ZMod p → ZMod p} (hu : u ≠ 0) (hu2 : 2 * u ≠ 0)
  (inj : Function.Injective h) (hn : Near c u h) (ns : NotShift h)
include hu hu2 inj hn ns

theorem fwd {x : ZMod p} (hx : h x = x + c + u) : h (x + u) = x + c := by
  rcases hn (x + u) with h1 | h1 | h1
  · exfalso
    have all := closed_all (P := fun y => h y = y + c + u ∧ h (y + u) = y + u + c + u) hu
      (fun y hy => ⟨hy.2, by
        rcases hn (y + u + u) with h2 | h2 | h2
        · exact h2
        · exact absurd (inj (h2.trans (by rw [hy.2]; ring : y + u + u + c = h (y + u)))) (by simpa using hu)
        · have := inj (h2.trans (by rw [hy.1]; ring : y + u + u + c - u = h y))
          exact absurd (by linear_combination this) hu2⟩) (x0 := x) ⟨hx, h1⟩
    obtain ⟨y, hy⟩ := ns (c + u)
    exact hy (by rw [(all y).1]; ring)
  · exact absurd (inj (h1.trans (by rw [hx]; ring : x + u + c = h x))) (by simpa using hu)
  · rw [h1]; ring

theorem bwd {x : ZMod p} (hx : h (x + u) = x + c) : h x = x + c + u := by
  rcases hn x with h1 | h1 | h1
  · exact h1
  · exact absurd (inj (hx.trans h1.symm)) (by simpa using hu)
  · exfalso
    have all := closed_all (P := fun y => h y = y + c - u ∧ h (y + u) = y + c) (neg_ne_zero.2 hu)
      (fun y hy => by
        have e1 : y + -u + u = y := by ring
        refine ⟨?_, by rw [e1, hy.1]; ring⟩
        rcases hn (y + -u) with h2 | h2 | h2
        · have := inj (h2.trans (by rw [hy.2]; ring : y + -u + c + u = h (y + u)))
          exact absurd (by linear_combination -this) hu2
        · exact absurd (inj (h2.trans (by rw [hy.1]; ring : y + -u + c = h y))) (by simpa using hu)
        · exact h2) (x0 := x) ⟨h1, hx⟩
    obtain ⟨y, hy⟩ := ns (c - u)
    exact hy (by rw [(all y).1]; ring)
end Struct

theorem small_mul (h5 : 5 ≤ p) {u : ZMod p} (hu : u ≠ 0) (k : ℕ) (h1 : 0 < k) (h2 : k < 5) :
    (k : ZMod p) * u ≠ 0 := by
  refine mul_ne_zero (fun h => ?_) hu
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd h1 h) (by omega)

/-- The local step: where the third permutation moves up, it also does so `c` further on. -/
theorem up_step (h5 : 5 ≤ p) {c u : ZMod p} {e f g : ZMod p → ZMod p} (hu : u ≠ 0) (hu2 : 2 * u ≠ 0)
    (ie : Function.Injective e) (iff : Function.Injective f)
    (ne : Near c u e) (nf : Near c u f) (ng : Near c u g)
    (se : NotShift e) (sf : NotShift f)
    (ef : ∀ x, e x ≠ f x) (eg : ∀ x, e x ≠ g x) (fg : ∀ x, f x ≠ g x)
    (com : ∀ x, e (f x) = f (e x)) {x : ZMod p} (hW : g x = x + c + u) (hU : e x = x + c - u) :
    g (x + c) = x + c + c + u := by
  have k1 := small_mul h5 hu 1 (by norm_num) (by norm_num)
  have k2 := small_mul h5 hu 2 (by norm_num) (by norm_num)
  have k3 := small_mul h5 hu 3 (by norm_num) (by norm_num)
  have k4 := small_mul h5 hu 4 (by norm_num) (by norm_num)
  push_cast at k1 k2 k3 k4
  have fx : f x = x + c := by
    rcases nf x with h | h | h
    · exact absurd (h.trans hW.symm) (fg x)
    · exact h
    · exact absurd (hU.trans h.symm) (ef x)
  have c1 := com x
  rw [fx, hU] at c1
  have last : ∀ y, (e y = y + c ∧ f y = y + c - u) ∨ (e y = y + c - u ∧ f y = y + c) → g y = y + c + u := by
    intro y hy
    rcases ng y with h | h | h
    · exact h
    · rcases hy with hy | hy
      · exact absurd (hy.1.trans h.symm) (eg y)
      · exact absurd (hy.2.trans h.symm) (fg y)
    · rcases hy with hy | hy
      · exact absurd (hy.2.trans h.symm) (fg y)
      · exact absurd (hy.1.trans h.symm) (eg y)
  rcases ne (x + c) with h1 | h1 | h1
  · exfalso
    rcases nf (x + c - u) with h2 | h2 | h2 <;> rw [h1, h2] at c1
    · exact k1 (by linear_combination c1)
    · exact k2 (by linear_combination c1)
    · exact k3 (by linear_combination c1)
  · have h2 : f (x + c - u) = x + c - u + c + u := by rw [← c1, h1]; ring
    have h3 := fwd hu hu2 iff nf sf h2
    rw [sub_add_cancel] at h3
    exact last _ (Or.inl ⟨h1, by rw [h3]; ring⟩)
  · -- the harder case, seen from the point `x - u`
    have w1 : e (x - u) = x - u + c + u := bwd hu hu2 ie ne se (by rw [sub_add_cancel, hU]; ring)
    have cw := com (x - u)
    rcases nf (x - u) with h2 | h2 | h2
    · exact absurd (w1.trans h2.symm) (ef _)
    · have h3 : e (x + c - u) = x + c - u + c + u := bwd hu hu2 ie ne se (by rw [sub_add_cancel, h1]; ring)
      rw [h2, w1, show x - u + c = x + c - u by ring, h3, show x + c - u + u = x + c by ring] at cw
      exact last _ (Or.inr ⟨h1, by rw [← cw]; ring⟩)
    · exfalso
      rw [h2, w1, show x - u + c + u = x + c by ring] at cw
      rcases ne (x - u + c - u) with h3 | h3 | h3 <;> rcases nf (x + c) with h4 | h4 | h4 <;>
        rw [h3, h4] at cw
      · exact k2 (by linear_combination -cw)
      · exact k1 (by linear_combination -cw)
      · exact ef (x + c) (h1.trans h4.symm)
      · exact k3 (by linear_combination -cw)
      · exact k2 (by linear_combination -cw)
      · exact ef (x + c) (h1.trans h4.symm)
      · exact k4 (by linear_combination -cw)
      · exact k3 (by linear_combination -cw)
      · exact ef (x + c) (h1.trans h4.symm)

/-- Shifts in arithmetic progression. -/
theorem no_comm_ap (h5 : 5 ≤ p) {c u : ZMod p} {e f g : ZMod p → ZMod p} (hu : u ≠ 0) (hc : c ≠ 0)
    (ie : Function.Injective e) (iff : Function.Injective f) (ig : Function.Injective g)
    (ne : Near c u e) (nf : Near c u f) (ng : Near c u g)
    (se : NotShift e) (sf : NotShift f) (sg : NotShift g)
    (ef : ∀ x, e x ≠ f x) (eg : ∀ x, e x ≠ g x) (fg : ∀ x, f x ≠ g x)
    (com : ∀ x, e (f x) = f (e x)) : False := by
  have hu2 : 2 * u ≠ 0 := by exact_mod_cast small_mul h5 hu 2 (by norm_num) (by norm_num)
  by_cases hW : ∃ x, g x = x + c + u
  · obtain ⟨x, hx⟩ := hW
    have all := closed_all (P := fun y => g y = y + c + u) hc (fun y hy => by
      rcases ne y with h | h | h
      · exact absurd (h.trans hy.symm) (eg y)
      · rcases nf y with h' | h' | h'
        · exact absurd (h'.trans hy.symm) (fg y)
        · exact absurd (h.trans h'.symm) (ef y)
        · exact up_step h5 hu hu2 iff ie nf ne ng sf se (fun x => (ef x).symm) fg eg
            (fun x => (com x).symm) hy h'
      · exact up_step h5 hu hu2 ie iff ne nf ng se sf ef eg fg com hy h) hx
    obtain ⟨y, hy⟩ := sg (c + u)
    exact hy (by rw [all y]; ring)
  · push Not at hW
    obtain ⟨y, hy⟩ := sg c
    rcases ng y with h | h | h
    · exact hW y h
    · exact hy h
    · exact hW (y - u) (bwd hu hu2 ig ng sg (by rw [sub_add_cancel, h]; ring))

/-- Shifts not in arithmetic progression. -/
theorem no_comm_gen (two : (2 : ZMod p) ≠ 0) {a b c : ZMod p} {e f : ZMod p → ZMod p}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h1 : b + c ≠ 2 * a) (h2 : a + c ≠ 2 * b) (h3 : a + b ≠ 2 * c)
    (ne : ∀ x, e x = x + a ∨ e x = x + b ∨ e x = x + c) (nf : ∀ x, f x = x + a ∨ f x = x + b ∨ f x = x + c)
    (se : NotShift e) (sf : NotShift f) (ef : ∀ x, e x ≠ f x) (com : ∀ x, e (f x) = f (e x)) : False := by
  have inv : ∀ x, e (f x) - f x = e x - x ∧ f (e x) - e x = f x - x := by
    intro x
    have hx := com x
    have hne := ef x
    have key : ∀ s t s' t' : ZMod p, (s = a ∨ s = b ∨ s = c) → (t = a ∨ t = b ∨ t = c) →
        (s' = a ∨ s' = b ∨ s' = c) → (t' = a ∨ t' = b ∨ t' = c) → s ≠ t → t + s' = s + t' →
        s' = s ∧ t' = t := by
      intro s t s' t' hs ht hs' ht' hst hh
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      rcases hs' with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl <;>
      first
      | exact ⟨rfl, rfl⟩
      | exact absurd rfl hst
      | (exfalso; first
          | exact ab (by linear_combination hh)
          | exact ab (by linear_combination -hh)
          | exact ab (mul_left_cancel₀ two <| by linear_combination hh)
          | exact ab (mul_left_cancel₀ two <| by linear_combination -hh)
          | exact ac (by linear_combination hh)
          | exact ac (by linear_combination -hh)
          | exact ac (mul_left_cancel₀ two <| by linear_combination hh)
          | exact ac (mul_left_cancel₀ two <| by linear_combination -hh)
          | exact bc (by linear_combination hh)
          | exact bc (by linear_combination -hh)
          | exact bc (mul_left_cancel₀ two <| by linear_combination hh)
          | exact bc (mul_left_cancel₀ two <| by linear_combination -hh)
          | exact h1 (by linear_combination hh)
          | exact h1 (by linear_combination -hh)
          | exact h2 (by linear_combination hh)
          | exact h2 (by linear_combination -hh)
          | exact h3 (by linear_combination hh)
          | exact h3 (by linear_combination -hh))
    have val : ∀ {h : ZMod p → ZMod p}, (∀ x, h x = x + a ∨ h x = x + b ∨ h x = x + c) → ∀ x,
        h x - x = a ∨ h x - x = b ∨ h x - x = c := fun hh x => by
      rcases hh x with h | h | h <;> rw [h] <;> simp
    exact key _ _ _ _ (val ne x) (val nf x) (val ne (f x)) (val nf (e x))
      (fun h => hne (by linear_combination h)) (by linear_combination hx)
  -- a permutation whose shift is constant along its own orbit of `0` is a shift
  have orb : ∀ h : ZMod p → ZMod p, (∀ x, h x = x + a ∨ h x = x + b ∨ h x = x + c) → NotShift h →
      ∃ i : ℕ, h (h^[i] 0) - h^[i] 0 ≠ h 0 - 0 := by
    intro h hh sh
    by_contra hcon
    push Not at hcon
    set s := h 0 - 0 with hs
    have s0 : s ≠ 0 := by
      rcases hh 0 with h' | h' | h' <;> rw [hs, h'] <;> simpa
    have it : ∀ i : ℕ, h^[i] 0 = i * s := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        have := hcon i
        push_cast
        linear_combination this + ih
    obtain ⟨y, hy⟩ := sh s
    have := hcon (y / s).val
    rw [it, ZMod.natCast_val, ZMod.cast_id', id, div_mul_cancel₀ _ s0] at this
    exact hy (by linear_combination this)
  obtain ⟨i, hi⟩ := orb e ne se
  obtain ⟨j, hj⟩ := orb f nf sf
  have I1 : ∀ n x, e (f^[n] x) - f^[n] x = e x - x := fun n => by
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply', (inv _).1, ih]
  have I2 : ∀ n x, f (e^[n] x) - e^[n] x = f x - x := fun n => by
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply', (inv _).2, ih]
  have cc : ∀ i j x, e^[i] (f^[j] x) = f^[j] (e^[i] x) := fun i j x =>
    (Function.Commute.iterate_iterate (f := e) (g := f) com i j) x
  have dif : ∀ i j, e (e^[i] 0) - e^[i] 0 ≠ f (f^[j] 0) - f^[j] 0 := fun i j h => by
    have a1 := I1 j (e^[i] 0)
    have a2 := I2 i (f^[j] 0)
    rw [cc] at a2
    exact ef (f^[j] (e^[i] 0)) (by linear_combination a1 - a2 + h)
  have d1 := dif i j
  have d2 := dif i 0
  have d3 := dif 0 j
  have d4 := dif 0 0
  simp only [Function.iterate_zero, id] at d2 d3 d4
  have v1 := ne (e^[i] 0)
  have v2 := ne 0
  have v3 := nf (f^[j] 0)
  have v4 := nf 0
  generalize e^[i] 0 = y at *
  generalize f^[j] 0 = z at *
  rcases v1 with h | h | h <;> rcases v2 with h' | h' | h' <;> rcases v3 with k | k | k <;>
    rcases v4 with k' | k' | k' <;> rw [h] at hi d1 d2 <;> rw [h'] at hi d3 d4 <;>
    rw [k] at hj d1 d3 <;> rw [k'] at hj d2 d4 <;> simp at hi hj d1 d2 d3 d4

/-- **No two of the three rows commute.** -/
theorem no_comm (h5 : 5 ≤ p) {a b c : ZMod p} {e f g : ZMod p → ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ie : Function.Injective e) (iff : Function.Injective f) (ig : Function.Injective g)
    (ne : ∀ x, e x = x + a ∨ e x = x + b ∨ e x = x + c) (nf : ∀ x, f x = x + a ∨ f x = x + b ∨ f x = x + c)
    (ng : ∀ x, g x = x + a ∨ g x = x + b ∨ g x = x + c)
    (se : NotShift e) (sf : NotShift f) (sg : NotShift g)
    (ef : ∀ x, e x ≠ f x) (eg : ∀ x, e x ≠ g x) (fg : ∀ x, f x ≠ g x)
    (com : ∀ x, e (f x) = f (e x)) : False := by
  have red : ∀ a b c : ZMod p, a + b = 2 * c → ∀ h : ZMod p → ZMod p,
      (∀ x, h x = x + a ∨ h x = x + b ∨ h x = x + c) → Near c (a - c) h := by
    intro a b c hh h hx x
    rcases hx x with h1 | h1 | h1
    · left; rw [h1]; ring
    · right; right; rw [h1]; linear_combination hh
    · right; left; exact h1
  by_cases h3 : a + b = 2 * c
  · have r := red a b c h3
    exact no_comm_ap h5 (sub_ne_zero.2 ac) hc ie iff ig (r e ne) (r f nf) (r g ng) se sf sg ef eg fg com
  by_cases h2 : a + c = 2 * b
  · have r := fun (h : ZMod p → ZMod p) (hh : ∀ x, h x = x + a ∨ h x = x + b ∨ h x = x + c) => red a c b h2 h (fun x => by have := hh x; tauto)
    exact no_comm_ap h5 (sub_ne_zero.2 ab) hb ie iff ig (r e ne) (r f nf) (r g ng) se sf sg ef eg fg com
  by_cases h1 : b + c = 2 * a
  · have r := fun (h : ZMod p → ZMod p) (hh : ∀ x, h x = x + a ∨ h x = x + b ∨ h x = x + c) => red b c a h1 h (fun x => by have := hh x; tauto)
    exact no_comm_ap h5 (sub_ne_zero.2 ab.symm) ha ie iff ig (r e ne) (r f nf) (r g ng) se sf sg ef eg fg com
  exact no_comm_gen (by simpa using small_mul h5 (one_ne_zero (α := ZMod p)) 2 (by norm_num) (by norm_num))
    ab ac bc ha hb hc h1 h2 h3 ne nf se sf ef com
end NearGroup
