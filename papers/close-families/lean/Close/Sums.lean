import Close.Flow

/-!
# Sums over the vertices near one vertex, and the eigenvalue bound
-/

namespace Close

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B G : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
  {s : V → Bool} {q : ℕ}

/-- the quantity bounded below by `flow` -/
def Ph (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (h : V → ℤ) (x : V) : ℤ := q * nb G h x + n2 G q h x

/-- the sum of `h` over one of the two kinds -/
def sd (s : V → Bool) (b : Bool) (h : V → ℤ) : ℤ := ∑ w, ind (s w = b) * h w

theorem nb_add (g h : V → ℤ) (c d : ℤ) (x : V) :
    nb G (fun y => c * g y + d * h y) x = c * nb G g x + d * nb G h x := by
  simp only [nb, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring

theorem opp_eq (h : V → ℤ) (x : V) : opp s h x = sd s (!s x) h :=
  sum_congr rfl fun w _ => by cases s x <;> cases s w <;> simp [ind]

/-- as many neighbours are lost at the points as at the lines -/
theorem Quad.halves (hA : Quad A s q) (x : V) : 2 * opp s (f A B) x = ∑ w, f A B w := by
  have h1 : ∑ w, f A B w = opp s (f A B) x + ∑ w, (1 - ind (s x ≠ s w)) * f A B w := by
    rw [opp, ← sum_add_distrib]; exact sum_congr rfl fun w _ => by ring
  have h2 : ∑ w, (1 - ind (s x ≠ s w)) * f A B w = opp s (f A B) x := by
    simp only [opp, f, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    rw [l_symm w u]
    rcases l_zo (A := A) (B := B) u w with h | h
    · simp [h]
    · have := hA.side (of_l (by rw [h]; norm_num : l A B u w ≠ 0)).1
      rw [h]; cases e : s u <;> cases e' : s x <;> simp_all [ind]
  rw [h1, h2]; ring

namespace Quad

theorem nb_const (h : Quad G s q) (c : ℤ) (x : V) : nb G (fun _ => c) x = (q + 1) * c := by
  rw [nb, ← sum_mul, h.row]

/-- the sum of `Ph` over the neighbours of `x` -/
theorem ring1 (hG : Quad G s q) (h : V → ℤ) (x : V) :
    nb G (Ph G q h) x = opp s h x + q * n2 G q h x + q * (q + 1) * h x + (q - 1) * nb G h x := by
  have e : Ph G q h = fun y => 1 * (q * nb G h y + 1 * nb G (nb G h) y) + (-(q + 1)) * h y := by
    funext y; rw [Ph, n2_eq]; ring
  rw [e, nb_add, nb_add, hG.nb3, n2_eq]; ring

/-- the sum of `Ph` over the vertices at distance two from `x` -/
theorem ring2 (hG : Quad G s q) (h : V → ℤ) {T : ℤ} (hT : ∀ x, opp s h x = T) (x : V) :
    n2 G q (Ph G q h) x = (2 * q + 1) * T + q * (q - 1) * nb G h x - 2 * n2 G q h x + (q + 1) * (q - 1) * h x := by
  have e : nb G (Ph G q h) = fun y => 1 * (1 * T + q * nb G (nb G h) y) + ((q : ℤ) - 1) * nb G h y := by
    funext y; rw [hG.ring1, hT, n2_eq]; ring
  have e2 : nb G (nb G (Ph G q h)) x = (q + 1) * T + q * (2 * q * nb G h x + T) + (q - 1) * nb G (nb G h) x := by
    rw [e, nb_add, nb_add (fun _ => T), hG.nb_const, hG.nb3, hT]; ring
  rw [n2_eq, e2, Ph, n2_eq]; ring

theorem nb_sd (hG : Quad G s q) (b : Bool) (x : V) :
    nb G (fun w => ind (s w = b)) x = (q + 1) * ind (s x = !b) := by
  rw [nb, ← hG.row x, sum_mul]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : G.Adj x w
  · rw [hG.side h]; congr 1; cases s x <;> cases b <;> simp [ind]
  · simp [a_not h]

/-- The bound from the second eigenvalue `√(2q)`, without using eigenvectors. -/
theorem spectral (hG : Quad G s q) (h0 : 0 < q) (h : V → ℤ) :
    (q + 1) * ∑ x, nb G h x ^ 2 ≤ 2 * q * (q + 1) * ∑ x, h x ^ 2 + (∑ x, |h x|) ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · simp
  have sz : ∀ b, sd s b (fun _ => 1) = (q + 1) * (q ^ 2 + 1) := fun b => by
    have hx : ∃ x, s x = !b := by
      by_cases e : s x₀ = !b
      · exact ⟨x₀, e⟩
      · have : ∑ u, a G x₀ u ≠ 0 := by rw [hG.row]; positivity
        obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero this
        refine ⟨u, ?_⟩; rw [hG.side (of_a hu)]; cases h1 : s x₀ <;> cases b <;> simp_all
    obtain ⟨x, hx⟩ := hx
    rw [← hG.size x, opp_eq, hx, Bool.not_not]
  set z : V → ℤ := fun w => 2 * q * h w - nb G (nb G h) w
  have g2 : ∀ b w, ind (s w = b) ^ 2 = ind (s w = b) := fun b w => by simp only [ind]; split_ifs <;> simp
  have nb0 : ∀ b (c : ℤ), nb G (fun w => c * ind (s w = b)) = fun x => c * ((q + 1) * ind (s x = !b)) := fun b c => by
    funext x; rw [← hG.nb_sd b x, nb, nb, mul_sum]; exact sum_congr rfl fun w _ => by ring
  have h1 : ∀ b, sd s b z = -(q ^ 2 + 1) * sd s b h := fun b => by
    have : sd s b (nb G (nb G h)) = (q + 1) ^ 2 * sd s b h := by
      rw [sd, nb_sym, nb_sym]
      have e : nb G (fun w => ind (s w = b)) = fun x => ((q : ℤ) + 1) * ind (s x = !b) := funext fun x => hG.nb_sd b x
      rw [e, nb0, sd, mul_sum, Bool.not_not]; exact sum_congr rfl fun x _ => by ring
    have e : sd s b z = 2 * q * sd s b h - sd s b (nb G (nb G h)) := by
      simp only [sd, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun w _ => by simp only [z]; ring
    rw [e, this]; ring
  have h2 : ∀ b, (q ^ 2 + 1) * sd s b h ^ 2 ≤ (q + 1) * sd s b (fun w => z w ^ 2) := fun b => by
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun w => ind (s w = b)) fun w => ind (s w = b) * z w
    have e1 : ∑ w, ind (s w = b) * (ind (s w = b) * z w) = sd s b z :=
      sum_congr rfl fun w _ => by rw [← mul_assoc, ← pow_two, g2]
    have e2 : ∑ w, ind (s w = b) ^ 2 = sd s b (fun _ => 1) := sum_congr rfl fun w _ => by rw [g2, mul_one]
    have e3 : ∑ w, (ind (s w = b) * z w) ^ 2 = sd s b (fun w => z w ^ 2) :=
      sum_congr rfl fun w _ => by rw [mul_pow, g2]
    rw [e1, e2, e3, h1, sz] at cs
    have p : (0 : ℤ) < q ^ 2 + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ p
    linarith
  have two : ∀ g : V → ℤ, ∑ w, g w = sd s true g + sd s false g := fun g => by
    rw [sd, sd, ← sum_add_distrib]; exact sum_congr rfl fun w _ => by cases s w <;> simp [ind]
  have h3 : ∑ x, h x * nb G (nb G h) x = ∑ x, nb G h x ^ 2 := by
    rw [nb_sym]; exact sum_congr rfl fun x _ => by ring
  have h4 : ∑ x, nb G (nb G h) x ^ 2 = 2 * q * ∑ x, nb G h x ^ 2 + (q + 1) * (sd s true h ^ 2 + sd s false h ^ 2) := by
    have e : ∑ x, nb G (nb G h) x ^ 2 = ∑ x, nb G h x * nb G (nb G (nb G h)) x := by
      rw [nb_sym]; exact sum_congr rfl fun x _ => by ring
    have o : ∀ x, opp s h x = sd s true h * ind (s x = false) + sd s false h * ind (s x = true) := fun x => by
      rw [opp_eq]; cases s x <;> simp [ind]
    have e' : ∑ x, nb G h x * opp s h x = (q + 1) * (sd s true h ^ 2 + sd s false h ^ 2) := by
      have : ∑ x, nb G h x * opp s h x = sd s true h * ∑ x, ind (s x = false) * nb G h x
          + sd s false h * ∑ x, ind (s x = true) * nb G h x := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by rw [o]; ring
      rw [this, nb_sym, nb_sym]
      have k : ∀ b, ∑ x, nb G (fun w => ind (s w = b)) x * h x = (q + 1) * sd s (!b) h := fun b => by
        rw [sd, mul_sum]; exact sum_congr rfl fun x _ => by rw [hG.nb_sd]; ring
      rw [k, k]; simp only [Bool.not_true, Bool.not_false]; ring
    rw [e, ← e', mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [hG.nb3]; ring
  have h5 : ∑ w, z w ^ 2 = 4 * q ^ 2 * ∑ x, h x ^ 2 - 2 * q * ∑ x, nb G h x ^ 2
      + (q + 1) * (sd s true h ^ 2 + sd s false h ^ 2) := by
    have : ∑ w, z w ^ 2 = 4 * q ^ 2 * ∑ x, h x ^ 2 - 4 * q * ∑ x, h x * nb G (nb G h) x + ∑ x, nb G (nb G h) x ^ 2 := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun w _ => by simp only [z]; ring
    rw [this, h3, h4]; ring
  have h6 : (q ^ 2 + 1) * (sd s true h ^ 2 + sd s false h ^ 2) ≤ (q + 1) * ∑ w, z w ^ 2 := by
    rw [two fun w => z w ^ 2]; linarith [h2 true, h2 false]
  have h7 : sd s true h ^ 2 + sd s false h ^ 2 ≤ (∑ x, |h x|) ^ 2 := by
    have k : ∀ b, |sd s b h| ≤ sd s b fun w => |h w| := fun b =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => by rw [abs_mul]; simp only [ind]; split_ifs <;> simp)
    rw [two fun w => |h w|, ← sq_abs (sd s true h), ← sq_abs (sd s false h)]
    nlinarith [k true, k false, abs_nonneg (sd s true h), abs_nonneg (sd s false h)]
  rw [h5] at h6
  have p : (0 : ℤ) < 2 * q := by positivity
  refine le_of_mul_le_mul_left ?_ p
  nlinarith

end Quad
end Close
