import MetricDimension.ThirdRounds
import MetricDimension.LatinLower

/-! # The moving target in a cyclic group: two thirds of the order

For the addition table of the integers modulo `n`, `(2/3 + ε) n` probes a round are enough when `n` is large,
and fewer than about `2n/3` are never enough. Nothing is assumed. -/

open Finset

namespace MetricDimension.Seven

/-- A multiplier that brings up to eighteen residues near zero (Dirichlet). -/
lemma multiplier (n : ℕ) [NeZero n] (V : Finset (ZMod n)) (hV : V.card ≤ 18) {T : ℕ} (hT : 1 ≤ T) :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ T ^ 18 ∧ ∀ v ∈ V, ∃ u : ℤ, T * |(e : ℤ) * v.val - n * u| ≤ n := by
  classical
  have n0 := NeZero.pos n
  let φ : ℕ → V → Fin T := fun e v => ⟨(e * v.1.val % n) * T / n, by
    rw [Nat.div_lt_iff_lt_mul n0, mul_comm T]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ n0) hT⟩
  obtain ⟨x, hx, y, hy, xy, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (T ^ 18 + 1)) (t := (univ : Finset (V → Fin T))) (f := φ) (by
      rw [card_range, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      exact Nat.lt_succ_of_le (Nat.pow_le_pow_right hT hV)) fun _ _ => mem_univ _
  have main : ∀ x y : ℕ, x < y → y ≤ T ^ 18 → φ x = φ y →
      ∃ e : ℕ, 1 ≤ e ∧ e ≤ T ^ 18 ∧ ∀ v ∈ V, ∃ u : ℤ, T * |(e : ℤ) * v.val - n * u| ≤ n := by
    intro x y l yT h
    refine ⟨y - x, by omega, by omega, fun v hv => ⟨(y * v.val / n : ℕ) - (x * v.val / n : ℕ), ?_⟩⟩
    have hv' : (x * v.val % n) * T / n = (y * v.val % n) * T / n := congrArg Fin.val (congrFun h ⟨v, hv⟩)
    have a := Nat.div_add_mod (x * v.val) n
    have b := Nat.div_add_mod (y * v.val) n
    have c1 := Nat.div_add_mod ((x * v.val % n) * T) n
    have c2 := Nat.div_add_mod ((y * v.val % n) * T) n
    have d1 := Nat.mod_lt ((x * v.val % n) * T) n0
    have d2 := Nat.mod_lt ((y * v.val % n) * T) n0
    rw [hv'] at c1
    have e : (((y - x : ℕ) : ℤ) * v.val - n * ((y * v.val / n : ℕ) - (x * v.val / n : ℕ))) =
        (y * v.val % n : ℕ) - (x * v.val % n : ℕ) := by
      have a' : (n : ℤ) * (x * v.val / n : ℕ) + (x * v.val % n : ℕ) = x * v.val := by exact_mod_cast a
      have b' : (n : ℤ) * (y * v.val / n : ℕ) + (y * v.val % n : ℕ) = y * v.val := by exact_mod_cast b
      rw [Nat.cast_sub l.le]; linear_combination a' - b'
    rw [e, show (T : ℤ) * |((y * v.val % n : ℕ) : ℤ) - (x * v.val % n : ℕ)| =
      |((y * v.val % n : ℕ) : ℤ) * T - (x * v.val % n : ℕ) * T| by
        rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ T)]; ring]
    generalize (x * v.val % n) * T % n = m1 at *
    generalize (y * v.val % n) * T % n = m2 at *
    generalize (y * v.val % n) * T / n = m3 at *
    have c1' : (n : ℤ) * m3 + m1 = (x * v.val % n : ℕ) * T := by exact_mod_cast c1
    have c2' : (n : ℤ) * m3 + m2 = (y * v.val % n : ℕ) * T := by exact_mod_cast c2
    rw [← c1', ← c2', abs_le]
    constructor <;> omega
  have hx := mem_range.mp hx
  have hy := mem_range.mp hy
  rcases lt_or_gt_of_ne xy with l | l
  · exact main x y l (by omega) h
  · exact main y x l (by omega) h.symm

/-- How few lines the explicit cells miss. -/
lemma Par.few (p : Par) : ((7 ^ p.k : ℕ) : ℤ) * (p.n - 3 * p.D.card) ≤ p.n + 4 * (7 ^ p.k : ℕ) * (p.q * p.m) := by
  have h1 := (blk_card p.k).2
  have b1 : 1 ≤ 7 ^ p.k := Nat.pow_pos (by norm_num)
  have h2 := p.card_D
  have h3 : p.n < p.q * (p.s + 1) := Nat.lt_mul_div_succ _ p.q_pos
  have h4 : p.s ≤ 2 * p.w + 1 := by unfold Par.w; omega
  have hq : p.q = 7 ^ p.k * (2 * p.e) := rfl
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * (p.w - p.m + 1 - p.m) := ⟨_, rfl⟩
  have h5 : p.s + 1 ≤ X + 4 * p.m := by omega
  rw [← hX] at h2
  generalize (blk p.k 1).card = β at *
  generalize 7 ^ p.k = b at *
  have g1 : (b : ℤ) ≤ 3 * β + 1 := by exact_mod_cast h1
  have g2 : (p.D.card : ℤ) = β * (2 * p.e * X) := by exact_mod_cast h2
  have g3 : (p.n : ℤ) ≤ p.q * (p.s + 1) := by exact_mod_cast h3.le
  have g5 : (p.s : ℤ) + 1 ≤ X + 4 * p.m := by exact_mod_cast h5
  have gq : (p.q : ℤ) = b * (2 * p.e) := by exact_mod_cast hq
  have q0 : (0 : ℤ) ≤ p.q := by positivity
  have b0 : (1 : ℤ) ≤ b := by exact_mod_cast b1
  have k1 : (p.q : ℤ) * (p.s + 1) ≤ p.q * (X + 4 * p.m) := mul_le_mul_of_nonneg_left g5 q0
  have k2 : ((b : ℤ) - 1) * (p.q * X) ≤ 3 * β * (p.q * X) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have k3 : (b : ℤ) * p.D.card = β * (p.q * X) := by rw [g2, gq]; ring
  have k4 : ((b : ℤ) - 1) * p.n ≤ (b - 1) * (p.q * X + 4 * (p.q * p.m)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k5 : (0 : ℤ) ≤ p.q * p.m := by positivity
  nlinarith

lemma Par.size (p : Par) [NeZero p.n] : 3 * p.D.card ≤ p.n := by
  obtain ⟨U, hU, _⟩ := p.good_labels 0
  rw [← hU]; exact (card_le_univ U).trans (by rw [ZMod.card])

/-- **The last round for all sets of at most six cells.** -/
theorem final (k n : ℕ) [NeZero n] (h3 : 3 ≤ n) (Q : ℕ) (hQ : Q = 7 ^ k * (2 * (8 * (7 ^ k) ^ 2) ^ 18))
    (K : Finset (ZMod n × ZMod n)) (cK : K.card ≤ 6) :
    ∃ (P : Finset (ZMod n × ZMod n)) (D : ℕ), P.card ≤ 2 * D + 54 * (n - 3 * D) + 54 ∧ 3 * D ≤ n ∧
      7 ^ k * (n - 3 * D) ≤ 2 * n + 4 * 7 ^ k * (6 * Q ^ 2 + 2 * Q) ∧
      ∀ x ∈ cl (latinGraph (add n)) K, ∀ y ∈ cl (latinGraph (add n)) K,
        (∀ z ∈ P, (latinGraph (add n)).dist x z = (latinGraph (add n)).dist y z) → x = y := by
  classical
  have b0 : 1 ≤ 7 ^ k := Nat.pow_pos (by norm_num)
  let V := (K ×ˢ (univ : Finset (Fin 3))).image fun t => lab (add n) t.2 t.1
  have cV : V.card ≤ 18 := card_image_le.trans (by rw [card_product, card_univ, Fintype.card_fin]; omega)
  obtain ⟨e, e1, e2, he⟩ := multiplier n V cV (T := 8 * (7 ^ k) ^ 2) (by nlinarith)
  obtain ⟨b, hb⟩ : ∃ b, b = 7 ^ k := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = n / (4 * b) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = b * (2 * e) := ⟨_, rfl⟩
  have q0 : 1 ≤ q := by rw [hq, hb]; exact Nat.mul_pos b0 (by omega)
  have E1 : 4 * b * E ≤ n := by rw [hE]; exact Nat.mul_div_le _ _
  have d1 := Nat.div_add_mod E q
  have d2 := Nat.mod_lt E q0
  let p : Par := ⟨k, e, 6 * q + 2 + E / q, n, E, e1, by omega, by rw [← hb, ← hq]; exact Nat.le_add_right_of_le (by omega), by
    rw [← hb, ← hq]
    have : q * (6 * q + 2 + E / q) = 6 * q ^ 2 + 2 * q + q * (E / q) := by ring
    omega⟩
  haveI : NeZero p.n := ‹NeZero n›
  obtain ⟨P, P1, P2⟩ := p.round h3 K cK fun z hz g => by
    obtain ⟨u, hu⟩ := he (lab (add n) g z) (mem_image.mpr ⟨(z, g), mem_product.mpr ⟨hz, mem_univ _⟩, rfl⟩)
    refine ⟨(lab (add n) g z).val, 2 * u, by simp [p], ?_⟩
    have e0 : ((p.q : ℤ) * (lab (add n) g z).val - n * (p.b * (2 * u))) =
        2 * b * ((e : ℤ) * (lab (add n) g z).val - n * u) := by
      have a1 : (p.q : ℤ) = b * (2 * e) := by exact_mod_cast (show p.q = b * (2 * e) by rw [hb]; rfl)
      have a2 : (p.b : ℤ) = b := by exact_mod_cast (show p.b = b by rw [hb]; rfl)
      rw [a1, a2]; ring
    show |(p.q : ℤ) * (lab (add n) g z).val - n * (p.b * (2 * u))| ≤ (E : ℤ)
    rw [e0, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * b)]
    rw [hE]; push_cast
    rw [Int.le_ediv_iff_mul_le (by rw [hb]; positivity)]
    push_cast at hu ⊢
    have a3 : (b : ℤ) = 7 ^ k := by rw [hb]; push_cast; rfl
    rw [← a3] at hu
    linarith [hu, show 2 * (b : ℤ) * |(e : ℤ) * (lab (add n) g z).val - n * u| * (4 * b) =
      8 * b ^ 2 * |(e : ℤ) * (lab (add n) g z).val - n * u| by ring]
  refine ⟨P, p.D.card, P1, p.size, ?_, P2⟩
  have f := p.few
  have s := p.size
  have qQ : q ≤ Q := by rw [hq, hQ, hb]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e2)
  have qm : p.q * p.m ≤ 6 * Q ^ 2 + 2 * Q + E := by
    have : p.q * p.m = 6 * q ^ 2 + 2 * q + q * (E / q) := by
      show 7 ^ k * (2 * e) * (6 * q + 2 + E / q) = _
      rw [← hb, ← hq]; ring
    have := Nat.pow_le_pow_left qQ 2
    omega
  have f' : 7 ^ k * (n - 3 * p.D.card) ≤ n + 4 * 7 ^ k * (p.q * p.m) := by
    have s' : 3 * p.D.card ≤ n := s
    zify [s']
    push_cast at f
    exact f
  have := Nat.mul_le_mul_left (4 * 7 ^ k) qm
  rw [← hb] at *
  calc _ ≤ _ := f'
    _ ≤ n + 4 * b * (6 * Q ^ 2 + 2 * Q + E) := by omega
    _ = n + 4 * b * (6 * Q ^ 2 + 2 * Q) + 4 * b * E := by ring
    _ ≤ _ := by omega

end MetricDimension.Seven

namespace MetricDimension

open Seven Thirds

/-- A strategy from `m` probes, when `m` is enough for each round. -/
theorem cyclic_win (n : ℕ) [NeZero n] (hn : 300 ≤ n) {m : ℕ} (h1 : 2 * (n / 3) + 100 ≤ m)
    (h2 : ∀ K : Finset (ZMod n × ZMod n), K.card ≤ 6 → ∃ P : Finset (ZMod n × ZMod n), P.card ≤ m ∧
      ∀ x ∈ cl (latinGraph (add n)) K, ∀ y ∈ cl (latinGraph (add n)) K,
        (∀ z ∈ P, (latinGraph (add n)).dist x z = (latinGraph (add n)).dist y z) → x = y) :
    m ∈ probeNumbers (latinGraph (add n)) := by
  refine colour_win (add_latin n) (col n) (fun x => ok_col n (by omega) x) ?_ ?_ ?_ h2
  · obtain ⟨P, c, s, u⟩ := first n hn
    exact ⟨P, c.trans h1, s, fun d x hx y hy a b => u d x hx y hy a ((co_eq n).mpr b)⟩
  · intro o a b hab p _
    obtain ⟨P, c, s, u, v, w⟩ := second n (by omega) o a b hab p
    exact ⟨P, c.trans h1, s, fun x hx y hy a b => u x hx y hy a ((co_eq n).mpr b),
      fun d dO x hx y hy a b => v d dO x hx y hy ((co_eq n).mpr a) ((co_eq n).mpr b),
      fun x hx d dO a => ⟨(w x hx d dO ((co_eq n).mpr a)).1, fun e eO b => (w x hx d dO ((co_eq n).mpr a)).2 e eO ((co_eq n).mpr b)⟩⟩
  · intro W hW
    obtain ⟨P, c, s⟩ := third n (by omega) W hW
    exact ⟨P, c.trans h1, s⟩

/-- **The addition table of the integers modulo `n`.** For every `ε > 0` and all large `n`, `(2/3 + ε) n`
probes a round find the target, and no number below `(2n - 2)/3` is enough. -/
theorem cyclic {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, [NeZero n] → N ≤ n →
    ⌊(2 / 3 + ε) * n⌋₊ ∈ probeNumbers (latinGraph fun x y : ZMod n => x + y) ∧
      ∀ m ∈ probeNumbers (latinGraph fun x y : ZMod n => x + y), 2 * n ≤ 3 * m + 2 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (216 / ε) (show (1 : ℝ) < 7 by norm_num)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 7 ^ k * (2 * (8 * (7 ^ k) ^ 2) ^ 18) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((54 * (24 * (Q : ℝ) ^ 2 + 8 * Q) + 154) / (ε / 2))
  refine ⟨N + 300, fun n _ hn => ⟨?_, fun m hm => by
    have := latin_two_thirds (add_latin n) hm; rwa [ZMod.card] at this⟩⟩
  have n1 : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have big : 54 * (24 * (Q : ℝ) ^ 2 + 8 * Q) + 154 ≤ ε / 2 * n := by
    rw [div_lt_iff₀ (by positivity)] at hN; nlinarith
  have n0 : (0 : ℝ) ≤ n := by positivity
  refine cyclic_win n (by omega) (Nat.le_floor ?_) fun K cK => ?_
  · have : ((n / 3 : ℕ) : ℝ) ≤ n / 3 := Nat.cast_div_le
    push_cast
    have : (0 : ℝ) ≤ ε / 2 * n := by positivity
    have : (0 : ℝ) ≤ 54 * (24 * (Q : ℝ) ^ 2 + 8 * Q) := by positivity
    linarith
  · obtain ⟨P, D, P1, P2, P3, P4⟩ := final k n (by omega) Q hQ K cK
    refine ⟨P, Nat.le_floor ?_, P4⟩
    obtain ⟨y, hy⟩ : ∃ y, y = n - 3 * D := ⟨_, rfl⟩
    rw [← hy] at P1 P3
    have a1 : (P.card : ℝ) ≤ 2 * D + 54 * y + 54 := by exact_mod_cast P1
    have a2 : 3 * (D : ℝ) ≤ n := by exact_mod_cast P2
    have a3 : (7 : ℝ) ^ k * y ≤ 2 * n + 4 * 7 ^ k * (6 * Q ^ 2 + 2 * Q) := by exact_mod_cast P3
    have b0 : (0 : ℝ) < 7 ^ k := by positivity
    have a4 : 216 ≤ ε * (7 : ℝ) ^ k := by rw [div_lt_iff₀ hε] at hk; linarith
    have a5 : 54 * (y : ℝ) ≤ ε / 2 * n + 54 * (24 * (Q : ℝ) ^ 2 + 8 * Q) := by
      refine le_of_mul_le_mul_left ?_ b0
      have := mul_le_mul_of_nonneg_right a4 n0
      nlinarith
    linarith

end MetricDimension
