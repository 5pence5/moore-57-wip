import GenMoore.NoFree
import GenMoore.Solv

/-! # Degree 993 has no solution with a solvable vertex-transitive group -/

set_option autoImplicit false

namespace GenMoore

open Matrix Finset Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℤ} {A B : Matrix V V ℤ}
  {G : Type*} [Group G] [Finite G] [MulAction G V] [FaithfulSMul G V]

/-- Two different vertices have at most one common neighbour. -/
theorem common_unique (h : Pair k A B) {x y u v : V} (hxy : x ≠ y) (h1 : A x u = 1) (h2 : A u y = 1)
    (h3 : A x v = 1) (h4 : A v y = 1) : u = v := by
  by_contra huv
  have h5 := h.sqA x y
  rw [ite_eq_right hxy, zero_add] at h5
  have h6 : ∑ z ∈ ({u, v} : Finset V), A x z * A z y ≤ ∑ z, A x z * A z y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => by
      rcases h.zoA x z with h7 | h7 <;> rcases h.zoA z y with h8 | h8 <;> simp [h7, h8]
  rw [sum_pair huv, h1, h2, h3, h4, h5] at h6
  rcases h.zoB x y with h7 | h7 <;> omega

/-- A set of vertices closed under adjacency is empty or everything. -/
theorem connected (h : Pair k A B) (hk : 2 ≤ k) (S : V → Prop) (hS : ∀ x y, A x y = 1 → S x → S y)
    {x : V} (hx : S x) (y : V) : S y := by
  classical
  have hv : act (aeval A (Polynomial.X - C k : ℤ[X])) (fun z => if S z then (1 : ℚ) else 0) = 0 := by
    rw [act_linear, sub_eq_zero]; funext z
    rw [act_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : ∀ w, (A z w : ℚ) * (if S w then 1 else 0) = A z w * (if S z then 1 else 0) := fun w => by
      rcases h.zoA z w with h2 | h2
      · simp [h2]
      · have : S w ↔ S z := ⟨hS w z (by rw [h.symA]; exact h2), hS z w h2⟩
        simp [this]
    have h3 := congrArg (Int.cast : ℤ → ℚ) (h.rowA z)
    push_cast at h3
    rw [sum_congr rfl fun w _ => h1 w, ← sum_mul, h3]
  have := rational_const h hk hv x y
  by_contra hy
  simp [hx, hy] at this

/-- **A normal subgroup is faithful on each of its orbits.** -/
theorem faithful_orbit (h : Pair k A B) (hk : 2 ≤ k) [MulAction.IsPretransitive G V]
    (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) (N : Subgroup G) [hN : N.Normal] {n : G} (hn : n ∈ N)
    {x : V} (hx : ∀ m ∈ N, n • m • x = m • x) : n = 1 := by
  have key := connected h hk (fun x => ∀ m ∈ N, n • m • x = m • x) ?_ hx
  · refine FaithfulSMul.eq_of_smul_eq_smul (α := V) fun y => ?_
    have := key y 1 N.one_mem
    rwa [one_smul] at this ⊢
  intro v v' hvv' hv m hm
  by_contra hmv
  -- `w = m v` is fixed by `n`, and its neighbour `w' = m v'` is moved
  have hw : n • m • v = m • v := hv m hm
  have hww' : A (m • v) (m • v') = 1 := by rw [hG]; exact hvv'
  have hcard : ∀ a b : V, Nat.card (N ⊓ MulAction.stabilizer G a : Subgroup G) ≤
      Nat.card (N ⊓ MulAction.stabilizer G b : Subgroup G) := fun a b => by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G a b
    refine Nat.card_le_card_of_injective (fun t : (N ⊓ MulAction.stabilizer G a : Subgroup G) =>
      (⟨g * t * g⁻¹, hN.conj_mem _ t.2.1 g, ?_⟩ : (N ⊓ MulAction.stabilizer G (g • a) : Subgroup G))) ?_
    · have h0 : (t : G) • a = a := t.2.2
      change (g * (t : G) * g⁻¹) • g • a = g • a
      rw [mul_smul, mul_smul, inv_smul_smul, h0]
    · intro s t hst
      have := congrArg Subtype.val hst
      exact Subtype.ext (mul_left_cancel (mul_right_cancel this))
  have hnot : ¬ (N ⊓ MulAction.stabilizer G (m • v') ≤ N ⊓ MulAction.stabilizer G (m • v)) := fun hle => by
    have h1 := Subgroup.eq_of_le_of_card_ge hle (hcard _ _)
    have h2 : n ∈ N ⊓ MulAction.stabilizer G (m • v') := h1 ▸ ⟨hn, hw⟩
    exact hmv h2.2
  obtain ⟨t, ht, ht'⟩ := SetLike.not_le_iff_exists.1 hnot
  have htw' : t • m • v' = m • v' := ht.2
  have htw : t • m • v ≠ m • v := fun h0 => ht' ⟨ht.1, h0⟩
  have hu : n • t • m • v = t • m • v := by
    have := hv (t * m) (N.mul_mem ht.1 hm)
    rwa [mul_smul] at this
  have a1 : A (t • m • v) (m • v') = 1 := by
    have := hG t (m • v) (m • v'); rw [htw', hww'] at this; exact this
  have a2 : A (m • v) (n • m • v') = 1 := by
    have := hG n (m • v) (m • v'); rw [hw, hww'] at this; exact this
  have a3 : A (t • m • v) (n • m • v') = 1 := by
    have := hG n (t • m • v) (m • v'); rw [hu, a1] at this; exact this
  exact hmv (common_unique h htw a1 (by rw [h.symA]; exact hww') a3 (by rw [h.symA]; exact a2)).symm

/-- The order of a normal subgroup divides the factorial of a divisor of the number of vertices. -/
theorem normal_card (h : Pair k A B) (hk : 2 ≤ k) [MulAction.IsPretransitive G V]
    (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) (N : Subgroup G) [hN : N.Normal] (x : V) :
    ∃ s, s ∣ Fintype.card V ∧ s ∣ Nat.card N ∧ Nat.card N ∣ s.factorial ∧
      s = Nat.card (MulAction.orbit N x) := by
  refine ⟨Nat.card (MulAction.orbit N x), ?_, (by
    have h1 := MulAction.index_stabilizer N x
    rw [← Nat.card_coe_set_eq] at h1
    rw [← h1]; exact Subgroup.index_dvd_card _), ?_, rfl⟩
  · have h1 := (MulAction.IsBlock.orbit_of_normal (G := G) (N := N) x).ncard_dvd_card
      ⟨x, MulAction.mem_orbit_self x⟩
    rwa [Nat.card_eq_fintype_card] at h1
  · have h2 : Function.Injective (MulAction.toPermHom N (MulAction.orbit N x)) := by
      rw [injective_iff_map_eq_one]
      intro n hn
      refine Subtype.ext (faithful_orbit h hk hG N n.2 (x := x) fun m hm => ?_)
      have h3 := congrArg Subtype.val (Equiv.Perm.congr_fun hn ⟨(⟨m, hm⟩ : N) • x, MulAction.mem_orbit _ _⟩)
      exact h3
    have h3 := Subgroup.card_dvd_of_injective _ h2
    rwa [Nat.card_perm] at h3

theorem prime_cases {p : ℕ} (hp : p.Prime) (h : p ∣ 986050) :
    p = 2 ∨ p = 5 ∨ p = 13 ∨ p = 37 ∨ p = 41 := by
  rw [show 986050 = 2 * (5 * (5 * (13 * (37 * 41)))) by norm_num, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul,
    hp.dvd_mul, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num), Nat.prime_dvd_prime_iff_eq hp (by norm_num),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num), Nat.prime_dvd_prime_iff_eq hp (by norm_num)] at h
  tauto

/-- The possible orders of a normal subgroup of prime power order at degree 993. -/
theorem order_cases {p a s : ℕ} (hp : p.Prime) (hs : s ∣ 986050) (hs1 : s ∣ p ^ a)
    (hs2 : p ^ a ∣ s.factorial) :
    a = 0 ∨ (p = 5 ∧ a ≤ 6) ∨ ((p = 2 ∨ p = 13 ∨ p = 37 ∨ p = 41) ∧ a = 1 ∧ s = p) := by
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hs1
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · left
    rw [pow_zero, Nat.factorial_one, Nat.dvd_one] at hs2
    by_contra h0
    exact (Nat.one_lt_pow h0 hp.one_lt).ne' hs2
  right
  have hpn : p ∣ 986050 := (dvd_pow_self p hj.ne').trans hs
  have big : ∀ i, ¬ p ^ i ∣ 986050 → j < i := fun i hi => by
    by_contra h0
    exact hi ((pow_dvd_pow p (by omega)).trans hs)
  have big' : ∀ i, ¬ p ^ i ∣ (p ^ j).factorial → a < i := fun i hi => by
    by_contra h0
    exact hi ((pow_dvd_pow p (by omega)).trans hs2)
  rcases prime_cases hp hpn with rfl | rfl | rfl | rfl | rfl
  · obtain rfl : j = 1 := by have := big 2 (by norm_num); omega
    have := big' 2 (by decide +kernel)
    refine Or.inr ⟨by tauto, ?_, by norm_num⟩
    by_contra h0; obtain rfl : a = 0 := by omega
    exact absurd hs1 (by norm_num)
  · left
    have h3 := big 3 (by norm_num)
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl
    · have := big' 2 (by decide +kernel); exact ⟨rfl, by omega⟩
    · have := big' 7 (by decide +kernel); exact ⟨rfl, by omega⟩
  all_goals
    obtain rfl : j = 1 := by have := big 2 (by norm_num); omega
    have := big' 2 (by decide +kernel)
    refine Or.inr ⟨by tauto, ?_, by norm_num⟩
    by_contra h0; obtain rfl : a = 0 := by omega
    exact absurd hs1 (by norm_num)

/-- For `q = 37` and `q = 41` there is a normal subgroup of order `q`, and it moves every vertex. -/
theorem normal_q (h : Pair 993 A B) [MulAction.IsPretransitive G V] [Group.IsSolvable G]
    (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) {q : ℕ} (hq : q = 37 ∨ q = 41) :
    ∃ Q : Subgroup G, Q.Normal ∧ Nat.card Q = q ∧ ∀ g ∈ Q, ∀ x : V, g • x = x → g = 1 := by
  have hqp : q.Prime := by rcases hq with rfl | rfl <;> norm_num
  have : Fact q.Prime := ⟨hqp⟩
  have hn : Fintype.card V = 986050 := by have := h.card; norm_num at this; exact_mod_cast this
  have hV : Nonempty V := by rw [← Fintype.card_pos_iff, hn]; norm_num
  obtain ⟨x₀⟩ := hV
  have hqG : q ∣ Nat.card G := by
    have h1 := MulAction.index_stabilizer G x₀
    rw [MulAction.orbit_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card, hn] at h1
    have h2 : 986050 ∣ Nat.card G := h1 ▸ Subgroup.index_dvd_card _
    refine Dvd.dvd.trans ?_ h2
    rcases hq with rfl | rfl <;> norm_num
  obtain ⟨Q, hQn, hQp, hQ0⟩ := exists_normal_qgroup hqG fun p hp hpq P hPn hPp g hg x hx => by
    have : Fact p.Prime := ⟨hp⟩
    refine commute_of_orders P hPp (fun a b ha hb => ?_) hg hx
    obtain ⟨s, s1, s2, s3, -⟩ := normal_card h (by norm_num) hG P x₀
    rw [hn] at s1
    rw [← ha] at s2 s3
    rcases order_cases hp s1 s2 s3 with rfl | ⟨rfl, ha6⟩ | ⟨hp', rfl, -⟩
    · omega
    · rcases hq with rfl | rfl <;> interval_cases a <;> interval_cases b <;> decide
    · obtain rfl : b = 0 := by omega
      rcases hq with rfl | rfl <;> rcases hp' with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hpq | decide
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 hQp
  have ord : ∀ x : V, a = 1 ∧ Nat.card (MulAction.orbit Q x) = q := fun x => by
    obtain ⟨s, s1, s2, s3, s4⟩ := normal_card h (by norm_num) hG Q x
    rw [hn] at s1
    rw [ha] at s2 s3
    rcases order_cases hqp s1 s2 s3 with rfl | ⟨rfl, _⟩ | ⟨_, h1, h2⟩
    · exact absurd (Subgroup.card_eq_one.1 (by rw [ha, pow_zero])) hQ0
    · omega
    · exact ⟨h1, by rw [← s4, h2]⟩
  have hcard : Nat.card Q = q := by rw [ha, (ord x₀).1, pow_one]
  refine ⟨Q, hQn, hcard, fun g hg x hx => ?_⟩
  have h1 := MulAction.index_stabilizer Q x
  rw [← Nat.card_coe_set_eq, (ord x).2] at h1
  have h2 := Subgroup.card_mul_index (MulAction.stabilizer Q x)
  rw [h1, hcard] at h2
  have h3 : Nat.card (MulAction.stabilizer Q x) = 1 :=
    Nat.eq_of_mul_eq_mul_right hqp.pos (by rw [h2, one_mul])
  have h4 : (⟨g, hg⟩ : Q) ∈ MulAction.stabilizer Q x := hx
  rw [Subgroup.card_eq_one.1 h3, Subgroup.mem_bot] at h4
  exact congrArg Subtype.val h4

/-- **Degree 993 has no solution with a solvable vertex-transitive group of symmetries.** -/
theorem no_solvable (h : Pair 993 A B) [MulAction.IsPretransitive G V] [Group.IsSolvable G]
    (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) : False := by
  have hn : Fintype.card V = 986050 := by have := h.card; norm_num at this; exact_mod_cast this
  have hV : Nonempty V := by rw [← Fintype.card_pos_iff, hn]; norm_num
  obtain ⟨x₀⟩ := hV
  have hc : ∀ x, tri (graph A) x = tri (graph A) x₀ := fun x => by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
    exact tri_smul hG g x₀
  have hc' : tri (graph A) x₀ = 183 := by
    rcases same_triangles h (by norm_num) hc with ⟨_, _, h1⟩ | ⟨_, h1⟩
    · omega
    · exact h1
  have hsum : ∑ x, tri (graph A) x = Fintype.card V * 183 := by simp [hc, hc']
  obtain ⟨P, hPn, hP, hPf⟩ := normal_q h hG (q := 37) (Or.inl rfl)
  obtain ⟨Q, hQn, hQ, hQf⟩ := normal_q h hG (q := 41) (Or.inr rfl)
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  obtain ⟨⟨a, haP⟩, ha⟩ := exists_prime_orderOf_dvd_card' (G := P) 37 (by rw [hP])
  obtain ⟨⟨b, hbQ⟩, hb⟩ := exists_prime_orderOf_dvd_card' (G := Q) 41 (by rw [hQ])
  rw [Subgroup.orderOf_mk] at ha hb
  have hdis : Disjoint P Q := by
    rw [disjoint_iff]
    exact Subgroup.card_eq_one.1 (Nat.eq_one_of_dvd_coprimes (a := 37) (b := 41) (by norm_num)
      ((Subgroup.card_dvd_of_le inf_le_left).trans hP.dvd) ((Subgroup.card_dvd_of_le inf_le_right).trans hQ.dvd))
  have hab : Commute a b := Subgroup.commute_of_normal_of_disjoint P Q hPn hQn hdis a b haP hbQ
  have ho : orderOf (a * b) = 37 * 41 := by
    rw [hab.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; norm_num), ha, hb]
  have hf : Function.Injective (MulAction.toPermHom G V) := MulAction.toPerm_injective
  let σ : Equiv.Perm V := MulAction.toPermHom G V (a * b)
  have hσj : ∀ j, σ ^ j = MulAction.toPermHom G V ((a * b) ^ j) := fun j => (map_pow _ _ _).symm
  have hsemi : Semiregular σ := fun j x hx => by
    rw [hσj] at hx
    have hx' : (a * b) ^ j • x = x := hx
    have pw : ∀ i, (a * b) ^ (j * i) • x = x := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [Nat.mul_succ, pow_add, mul_smul, hx', ih]
    have h1 : a ^ (j * 41) = 1 := hPf _ (P.pow_mem haP _) x (by
      have := pw 41
      rwa [hab.mul_pow, show b ^ (j * 41) = 1 by rw [mul_comm, pow_mul, ← hb, pow_orderOf_eq_one, one_pow],
        mul_one] at this)
    have h2 : b ^ (j * 37) = 1 := hQf _ (Q.pow_mem hbQ _) x (by
      have := pw 37
      rwa [hab.mul_pow, show a ^ (j * 37) = 1 by rw [mul_comm, pow_mul, ← ha, pow_orderOf_eq_one, one_pow],
        one_mul] at this)
    have d1 := orderOf_dvd_of_pow_eq_one h1
    have d2 := orderOf_dvd_of_pow_eq_one h2
    rw [ha] at d1
    rw [hb] at d2
    have h3 : 37 * 41 ∣ j := by omega
    rw [hσj, orderOf_dvd_iff_pow_eq_one.1 (ho ▸ h3), map_one]
  exact no_free h hsum hsemi (fun x y => hG _ x y) (p := 37) (r := 41) (by tauto) (by tauto)
    (by rw [← ho]; exact orderOf_injective _ hf _)

end GenMoore

