import Close.HeavySide

/-!
# Many heavy vertices force many losses
-/

namespace Close

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B G : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj] {s : V → Bool} {q : ℕ}

theorem eg_nonneg {H : V → ℤ} (H01 : ∀ v, H v = 0 ∨ H v = 1) (p : V) : 0 ≤ eg A B H p := by
  refine mul_nonneg (by rcases H01 p with h | h <;> simp [h]) (sum_nonneg fun t _ => mul_nonneg (l_nonneg _ _) (by rcases H01 t with h | h <;> simp [h]))

theorem eg_le (hA : Quad A s q) (hB : Quad B s q) {H : V → ℤ} (H01 : ∀ v, H v = 0 ∨ H v = 1) (p : V) :
    eg A B H p ≤ (1 - H p) * f A B p := by
  refine mul_le_mul_of_nonneg_left ?_ (by rcases H01 p with h | h <;> simp [h])
  rw [← hA.f_swap hB]
  exact sum_le_sum fun t _ => by
    have := l_nonneg (A := B) (B := A) p t
    rcases H01 t with h | h <;> simp [h, this]

theorem sd_mono {g h : V → ℤ} (H : ∀ x, g x ≤ h x) (b : Bool) : sd s b g ≤ sd s b h :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (H x) (ind_nonneg _)

theorem sd_le {g : V → ℤ} (g0 : ∀ x, 0 ≤ g x) (b : Bool) : sd s b g ≤ ∑ x, g x :=
  sum_le_sum fun x _ => by
    have := g0 x
    unfold ind; split_ifs <;> simp [this]

/-- every gained incidence between an unmarked `p` and a marked `t` is one of the gains of `t` -/
theorem eg_heavy (hA : Quad A s q) (hB : Quad B s q) {H : V → ℤ} (H01 : ∀ v, H v = 0 ∨ H v = 1) (b : Bool) :
    sd s b (eg A B H) ≤ sd s (!b) (fun t => H t * f A B t) := by
  have e1 : sd s b (eg A B H) = ∑ t, ∑ p, ind (s p = b) * ((1 - H p) * (l B A p t * H t)) := by
    simp only [sd, eg, mul_sum]; exact sum_comm
  have e2 : sd s (!b) (fun t => H t * f A B t) = ∑ t, ∑ p, ind (s t = !b) * (H t * l B A t p) := by
    refine sum_congr rfl fun t _ => ?_
    beta_reduce
    rw [← hA.f_swap hB, f, mul_sum, mul_sum]
  rw [e1, e2]
  refine sum_le_sum fun t _ => sum_le_sum fun p _ => ?_
  have ls : l B A p t = l B A t p := by simp only [l, a_symm p t]
  rw [ls]
  have l0 := l_nonneg (A := B) (B := A) t p
  by_cases e : B.Adj t p
  · have h1 := hB.bip _ _ e
    by_cases e3 : s p = b
    · have e4 : s t = !b := by cases h3 : s t <;> cases h4 : s p <;> simp_all
      rcases H01 p with h | h <;> rcases H01 t with h' | h' <;> simp [ind, e3, e4, h, h', l0]
    · have : 0 ≤ ind (s t = !b) * (H t * l B A t p) :=
        mul_nonneg (ind_nonneg _) (mul_nonneg (by rcases H01 t with h | h <;> simp [h]) l0)
      simpa [ind, e3] using this
  · simp [l, a_not e]

theorem heavy_num {ε n q a1 a2 a3 a4 a5 a6 a7 μ K κ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hn : 0 < n) (hμ : 0 < μ) (hK : 0 < K) (hq : 0 < q)
    (hk : κ * q ^ 2 ≤ n)
    (h1 : a1 ≤ n * (ε / 16 * (μ * q))) (h2 : a2 ≤ n * (ε / 16 * (μ * q ^ 2))) (h3 : a3 ≤ n * (ε / 16 * (K * q)))
    (h4 : a4 ≤ n * (ε / 16 * (K * q ^ 2))) (h5 : a5 ≤ n * ((1 - ε + ε / 16) * q ^ 2)) (h6 : a6 ≤ ε / 16 * (κ * q ^ 2))
    (h7 : a7 ≤ ε / 16 * (κ * q ^ 2))
    (h : n ≤ a1 / (μ * q) + a2 / (μ * q ^ 2) + a3 / (K * q) + a4 / (K * q ^ 2) + a5 / ((1 - ε / 2) * q ^ 2) + a6 + a7) : False := by
  have e0 : 0 < 1 - ε / 2 := by linarith
  have k1 : a1 / (μ * q) ≤ n * (ε / 16) := by rw [div_le_iff₀ (by positivity)]; linarith
  have k2 : a2 / (μ * q ^ 2) ≤ n * (ε / 16) := by rw [div_le_iff₀ (by positivity)]; linarith
  have k3 : a3 / (K * q) ≤ n * (ε / 16) := by rw [div_le_iff₀ (by positivity)]; linarith
  have k4 : a4 / (K * q ^ 2) ≤ n * (ε / 16) := by rw [div_le_iff₀ (by positivity)]; linarith
  have k5 : a5 / ((1 - ε / 2) * q ^ 2) ≤ n * (1 - 7 * ε / 16) := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 - ε + ε / 16) * q ^ 2 ≤ (1 - 7 * ε / 16) * ((1 - ε / 2) * q ^ 2) := by nlinarith [mul_pos (mul_pos hε hε) (pow_pos hq 2)]
    have := mul_le_mul_of_nonneg_left this hn.le
    linarith
  have k6 := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ ε / 16)
  nlinarith [mul_pos hε hn]

theorem heavy_side {ε κ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 < κ) : ∃ δ > 0, δ ≤ 1 / 4 ∧ ∃ Q : ℝ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ} {T : ℤ} {H : V → ℤ},
    Quad A s q → Quad B s q → Q ≤ q → ∑ x, f A B x = 2 * T → (T : ℝ) ≤ 2 * q ^ 3 →
    (∀ x z, x ≠ z → s x = s z → cr A B x z + cr A B z x ≤ cr A B x x + cr A B z z) →
    (∀ v, H v = 0 ∨ H v = 1) → (∀ v, H v = 0 → (f A B v : ℝ) ≤ δ * q) → (∀ v, H v = 1 → δ * q < f A B v) →
    ∀ b, κ * q ^ 2 ≤ ((∑ x, on s b H x : ℤ) : ℝ) → (1 - ε) * (q : ℝ) ^ 3 ≤ sd s b (eg A B H) := by
  classical
  set K : ℝ := 16 * (3 + 700 / κ) / ε with hK
  have K48 : 48 ≤ K := by
    rw [hK, le_div_iff₀ hε]; have : 0 < 700 / κ := by positivity
    nlinarith
  have K0 : 0 < K := by linarith
  set μ : ℝ := ε / 100
  have μ0 : 0 < μ := by positivity
  set δ : ℝ := ε / (100 * K) with hδ
  have δ0 : 0 < δ := by positivity
  have δK : 100 * (δ * K) = ε := by rw [hδ]; field_simp
  have δ1 : δ ≤ 1 / 4 := by nlinarith
  have δ2 : δ ≤ 1 / 100 := by nlinarith
  obtain ⟨Q, hQ⟩ := num_ave hε hκ δ0 μ0 hK
  refine ⟨δ, δ0, δ1, Q, fun {V} _ _ {A B} _ _ {s q T H} hA hB hq hT hT2 stable H01 Hl Hh b hn => ?_⟩
  by_contra hE
  push Not at hE
  obtain ⟨q200, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hQ q hq
  have qn : 200 ≤ q := by exact_mod_cast q200
  have h0 : 0 < q := by omega
  have q0 : (0 : ℝ) < q := by linarith
  have H0 : ∀ v, 0 ≤ H v := fun v => by rcases H01 v with h | h <;> simp [h]
  have H1 : ∀ v, 0 ≤ 1 - H v := fun v => by rcases H01 v with h | h <;> simp [h]
  have T0 : 0 ≤ T := by have := sum_nonneg fun x (_ : x ∈ univ) => f_nonneg (A := A) (B := B) x; omega
  set L : V → ℤ := fun v => (1 - H v) * f A B v with hL
  have L0 : ∀ v, 0 ≤ L v := fun v => mul_nonneg (H1 v) (f_nonneg v)
  have Lf : ∀ v, L v ≤ f A B v := fun v => by
    have := f_nonneg (A := A) (B := B) v
    rcases H01 v with h | h <;> simp [hL, h, this]
  have E0 := eg_nonneg (A := A) (B := B) H01
  -- sizes
  have sH : ((∑ x, H x : ℤ) : ℝ) ≤ 4 * q ^ 2 / δ := by
    have h1 : δ * q * ((∑ x, H x : ℤ) : ℝ) ≤ ((∑ x, f A B x : ℤ) : ℝ) := by
      push_cast; rw [mul_sum]; refine sum_le_sum fun x _ => ?_
      have : (0 : ℝ) ≤ f A B x := by exact_mod_cast f_nonneg (A := A) (B := B) x
      rcases H01 x with h | h
      · simp [h, this]
      · rw [h]; push_cast; linarith [Hh x h]
    rw [hT] at h1; push_cast at h1
    rw [le_div_iff₀ δ0]
    refine le_of_mul_le_mul_right ?_ q0
    push_cast; linarith
  have sH2 : ((∑ x, H x ^ 2 : ℤ) : ℝ) ≤ 4 * q ^ 2 / δ := by
    rwa [show ∑ x, H x ^ 2 = ∑ x, H x from sum_congr rfl fun x _ => by rcases H01 x with h | h <;> simp [h]]
  have sL2 := hA.light_sq hB qn hT hT2 T0 H01 (fun v h => by
    have := Hl v h
    have : (4 * f A B v : ℝ) ≤ q := by nlinarith
    exact_mod_cast this)
  have sE2 : ((∑ x, eg A B H x ^ 2 : ℤ) : ℝ) ≤ 700 * q ^ 3 :=
    le_trans (by exact_mod_cast sum_le_sum fun x _ => pow_le_pow_left₀ (E0 x) (eg_le hA hB H01 x) 2) sL2
  have bH : ∀ b, (sd s b H : ℝ) ≤ 4 * q ^ 2 / δ := fun b => le_trans (by exact_mod_cast sd_le H0 b) sH
  have bL : ∀ b, (sd s b L : ℝ) ≤ 2 * q ^ 3 := fun b => le_trans (by
    have := sd_mono (s := s) Lf b
    rw [hA.opp_const h0 hT b] at this; exact_mod_cast this) hT2
  set n : ℝ := ((∑ x, on s b H x : ℤ) : ℝ) with hnn
  have n0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have a1 := hA.ave1 h0 H01 b hκ hn H0 (bH (!b)) sH2 (a := ε / 16 * μ * q) (by positivity) c3
  have a2 := hA.ave2 h0 H01 b hκ hn H0 (bH b) sH2 (a := ε / 16 * μ * q ^ 2) (by positivity) c4
  have a3 := hA.ave1 h0 H01 b hκ hn L0 (bL (!b)) sL2 (a := q) q0 c5
  have a4 := hA.ave2 h0 H01 b hκ hn L0 (bL b) sL2 (a := q ^ 2) (by positivity) c6
  have a5 := hA.ave2 h0 H01 b hκ hn E0 hE.le sE2 (a := ε / 16 * q ^ 2) (by positivity) c7
  -- middling vertices
  set m : V → ℤ := fun v => if δ * q ≤ f A B v ∧ (f A B v : ℝ) ≤ (1 - δ) * q then 1 else 0 with hm
  have m01 : ∀ v, m v = 0 ∨ m v = 1 := fun v => by simp only [hm]; split_ifs <;> simp
  have m0 : ∀ v, 0 ≤ m v := fun v => by rcases m01 v with h | h <;> simp [h]
  have a6 := hA.few_mid hB hT hT2 T0 δ0 δ1 c0 m01 (fun v h => by
    by_contra h'; simp [hm, h'] at h)
  set r : V → V → ℤ := fun z x => if 3 * δ * q ≤ cr A B x z ∧ z ≠ x then 1 else 0 with hr
  have r01 : ∀ z x, r z x = 0 ∨ r z x = 1 := fun z x => by simp only [hr]; split_ifs <;> simp
  have r0 : ∀ z x, 0 ≤ r z x := fun z x => by rcases r01 z x with h | h <;> simp [h]
  have a7 : ((∑ x, ∑ z, m z * r z x : ℤ) : ℝ) ≤ 6000 * q / δ ^ 2 / δ := by
    rw [sum_comm]; simp only [← mul_sum]
    have h1 : ∀ z, ((∑ x, r z x : ℤ) : ℝ) ≤ 1 / δ := fun z => by
      have := hA.few_share hB (β := 3 * δ) (by positivity) (by linarith) c1 z (r01 z) (fun x h => by
        by_contra h'; simp [hr, h'] at h)
      rwa [show 3 / (3 * δ) = 1 / δ by field_simp] at this
    push_cast
    calc ∑ z, (m z : ℝ) * ∑ x, (r z x : ℝ) ≤ ∑ z, (m z : ℝ) * (1 / δ) := sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast h1 z) (by exact_mod_cast m0 z)
      _ = ((∑ z, m z : ℤ) : ℝ) / δ := by push_cast; rw [← sum_mul]; ring
      _ ≤ _ := div_le_div_of_nonneg_right a6 δ0.le
  refine heavy_num hε hε1 n0 μ0 K0 q0 hn a1 a2 a3 a4 a5 (a6.trans c8) (a7.trans c9) ?_
  rw [hnn]; push_cast
  simp only [sum_div, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have e0 : 0 < 1 - ε / 2 := by linarith
  have n1 : (0 : ℝ) ≤ nb A H x := by exact_mod_cast nb_nonneg H0 x
  have n2' : (0 : ℝ) ≤ n2 A q H x := by exact_mod_cast hA.n2_nonneg H0 x
  have n3 : (0 : ℝ) ≤ nb A L x := by exact_mod_cast nb_nonneg L0 x
  have n4 : (0 : ℝ) ≤ n2 A q L x := by exact_mod_cast hA.n2_nonneg L0 x
  have n5 : (0 : ℝ) ≤ n2 A q (eg A B H) x := by exact_mod_cast hA.n2_nonneg E0 x
  have n6 : (0 : ℝ) ≤ m x := by exact_mod_cast m0 x
  have n7 : (0 : ℝ) ≤ ∑ z, (m z : ℝ) * r z x := by exact_mod_cast sum_nonneg fun z _ => mul_nonneg (m0 z) (r0 z x)
  rcases on_zo (s := s) H01 b x with h | h
  · rw [h]; push_cast; simp only [zero_mul, zero_div, zero_add]; positivity
  rw [h]; push_cast; simp only [one_mul]
  have d1 : 0 ≤ (nb A H x : ℝ) / (μ * q) := by positivity
  have d2 : 0 ≤ (n2 A q H x : ℝ) / (μ * q ^ 2) := by positivity
  have d3 : 0 ≤ (nb A L x : ℝ) / (K * q) := by positivity
  have d4 : 0 ≤ (n2 A q L x : ℝ) / (K * q ^ 2) := by positivity
  have d5 : 0 ≤ (n2 A q (eg A B H) x : ℝ) / ((1 - ε / 2) * q ^ 2) := by positivity
  by_contra hw
  push Not at hw
  have u1 : (nb A H x : ℝ) ≤ μ * q := by
    have : (nb A H x : ℝ) / (μ * q) ≤ 1 := by linarith
    rwa [div_le_one (by positivity)] at this
  have u2 : (n2 A q H x : ℝ) ≤ μ * q ^ 2 := by
    have : (n2 A q H x : ℝ) / (μ * q ^ 2) ≤ 1 := by linarith
    rwa [div_le_one (by positivity)] at this
  have u3 : (nb A L x : ℝ) ≤ K * q := by
    have : (nb A L x : ℝ) / (K * q) ≤ 1 := by linarith
    rwa [div_le_one (by positivity)] at this
  have u4 : (n2 A q L x : ℝ) ≤ K * q ^ 2 := by
    have : (n2 A q L x : ℝ) / (K * q ^ 2) ≤ 1 := by linarith
    rwa [div_le_one (by positivity)] at this
  have u5 : (n2 A q (eg A B H) x : ℝ) ≤ (1 - ε / 2) * q ^ 2 := by
    have : (n2 A q (eg A B H) x : ℝ) / ((1 - ε / 2) * q ^ 2) ≤ 1 := by linarith
    rwa [div_le_one (by positivity)] at this
  have u6 : m x = 0 := by
    rcases m01 x with h | h
    · exact h
    · rw [h] at hw; push_cast at hw; linarith
  have u7 : ∑ z, m z * r z x = 0 := by
    have h1 : 0 ≤ ∑ z, m z * r z x := sum_nonneg fun z _ => mul_nonneg (m0 z) (r0 z x)
    have h2 : ((∑ z, m z * r z x : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h3 : ∑ z, m z * r z x < 1 := by exact_mod_cast h2
    omega
  have hx1 : H x = 1 := by
    rcases H01 x with h' | h'
    · simp [on, h'] at h
    · exact h'
  have hx : (1 - δ) * q ≤ f A B x := by
    by_contra h'
    push Not at h'
    have : m x = 1 := by simp only [hm]; rw [ite_eq_left ⟨(Hh x hx1).le, h'.le⟩]
    omega
  refine hA.typical hB stable hε hε1 (by linarith) μ0 (by simp only [μ]; linarith) δ0 δK.le c2 (by
    rw [div_le_iff₀ δ0] at c0; linarith) H01 Hl hx (fun z hz _ h1 h2 => ?_) u1 u2 u3 u4 u5
  by_contra h'
  push Not at h'
  have h3 := (sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (m0 z) (r0 z x)).1 u7 z (mem_univ z)
  have h4 : m z = 1 := by simp only [hm]; rw [ite_eq_left ⟨h1, h2⟩]
  have h5 : r z x = 1 := by simp only [hr]; rw [ite_eq_left ⟨h', hz⟩]
  rw [h4, h5] at h3; omega

end Close
