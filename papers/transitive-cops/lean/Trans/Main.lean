import Trans.Structure
import Cops.Main

/-!
# The theorem

`copsWin_transitive`: assuming the structure theorem of Tessera and Tointon, `n^(1/2 + ε)` cops win on every
connected vertex-transitive graph with `n ≥ n₀(ε)` vertices.
-/

open Finset Filter
open scoped Classical

namespace Cops

/-- The graph in which two vertices are adjacent if their distance in `G` is at most `e`. -/
def powGraph {V : Type} (G : SimpleGraph V) (e : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.dist u v ≤ e
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section

variable {V : Type} {G : SimpleGraph V}

lemma step_powGraph (hG : G.Connected) (e : ℕ) (u v : V) : Step (powGraph G e) u v ↔ G.dist u v ≤ e := by
  constructor
  · rintro (rfl | h)
    · simp
    · exact h.2
  · intro h
    by_cases huv : u = v
    · exact .inl huv
    · exact .inr ⟨huv, h⟩

lemma powGraph_connected (hG : G.Connected) {e : ℕ} (he : 0 < e) : (powGraph G e).Connected :=
  hG.mono fun u v h => ⟨h.ne, by rw [SimpleGraph.dist_eq_one_iff_adj.2 h]; exact he⟩

lemma powGraph_transitive (hT : VertexTransitive G) (e : ℕ) : VertexTransitive (powGraph G e) := by
  intro x y
  obtain ⟨f, hf⟩ := hT x y
  refine ⟨⟨f.toEquiv, fun {a b} => ?_⟩, hf⟩
  change (f a ≠ f b ∧ G.dist (f a) (f b) ≤ e) ↔ (a ≠ b ∧ G.dist a b ≤ e)
  rw [dist_iso, f.injective.ne_iff]

lemma powGraph_dist (hG : G.Connected) {e : ℕ} (he : 0 < e) (i : ℕ) :
    ∀ u v, G.dist u v ≤ i * e → (powGraph G e).dist u v ≤ i := by
  induction i with
  | zero =>
    intro u v h
    rw [zero_mul, Nat.le_zero] at h
    rw [(hG.dist_eq_zero_iff).1 h]; simp
  | succ i ih =>
    intro u v h
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    have h1 := SimpleGraph.dist_le (p.take (i * e))
    have h2 := SimpleGraph.dist_le (p.drop (i * e))
    rw [SimpleGraph.Walk.take_length] at h1
    rw [SimpleGraph.Walk.drop_length] at h2
    rw [add_mul, one_mul] at h
    have h3 := ih u (p.getVert (i * e)) (by omega)
    have h4 : (powGraph G e).dist (p.getVert (i * e)) v ≤ 1 := by
      rcases (step_powGraph hG e _ v).2 (show G.dist (p.getVert (i * e)) v ≤ e by omega) with h | h
      · rw [h]; simp
      · exact (SimpleGraph.dist_eq_one_iff_adj.2 h).le
    have := (powGraph_connected hG he).dist_triangle (u := u) (v := p.getVert (i * e)) (w := v)
    omega

lemma exists_isDiam [Finite V] [Nonempty V] (G : SimpleGraph V) : ∃ Q, IsDiam G Q := by
  obtain ⟨⟨u, v⟩, h⟩ := Finite.exists_max fun p : V × V => G.dist p.1 p.2
  exact ⟨_, ⟨u, v, rfl⟩, fun a b => h (a, b)⟩

end

lemma eventually_pow_le (c a : ℝ) (ha : 0 < a) (k : ℕ) : ∀ᶠ x : ℝ in atTop, c * x ^ k ≤ Real.exp (a * x) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop (k := k) ha).def (c := 1 / (|c| + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop 0] with x hx hx0
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, one_div,
    ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hx
  have h1 : c * x ^ k ≤ |c| * x ^ k := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
  have h2 : 0 ≤ x ^ k := by positivity
  linarith

lemma eventually_le_mul (c a : ℝ) (ha : 0 < a) : ∀ᶠ x : ℝ in atTop, c ≤ a * x := by
  filter_upwards [eventually_ge_atTop (c / a)] with x hx
  rwa [div_le_iff₀' ha] at hx

lemma eventually_large {θ : ℝ} (hθ : 0 < θ) (lam J K₀ : ℕ) : ∀ᶠ ℓ : ℝ in atTop, Large θ lam J K₀ ℓ := by
  filter_upwards [eventually_ge_atTop 1, eventually_le_mul (Real.log 16) (θ ^ 4) (by positivity),
    eventually_le_mul (Real.log (32 * (80 * lam) ^ J)) (θ ^ 2) (by positivity),
    eventually_pow_le (16 * ((K₀ : ℝ) + 1)) (θ ^ 2) (by positivity) 0,
    eventually_pow_le (8 * (lam : ℝ) ^ 3 / θ ^ 2 + 2 * lam * (K₀ : ℝ) ^ 3) (θ ^ 4) (by positivity) 1]
    with x h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, by simpa using h4, by simpa using h5⟩

/-- The induction over the diameter. -/
theorem induct {V : Type} [Fintype V] {θ ℓ : ℝ} {lam J n₀ C : ℕ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 20)
    (hℓ : ℓ = Real.log (Fintype.card V)) (hl : 15 ≤ lam) (hlη : 40 / (lam : ℝ) ≤ θ ^ 4) (hJ : 0 < J)
    (hJη : 1 / (J : ℝ) ≤ θ ^ 4) (hn : Large θ lam J (2 * C.factorial) ℓ) (h16 : 16 ≤ Fintype.card V)
    (hb : 501 * ℓ ^ 2 ≤ Real.exp (θ * ℓ)) (hn₀ : (n₀ : ℝ) ≤ Real.exp (θ * ℓ))
    (h7 : 7 ≤ Real.exp (θ ^ 2 / 2 * ℓ))
    (hTT : ∀ (G : SimpleGraph V) (Q : ℕ),
      G.Connected → VertexTransitive G → IsDiam G Q → n₀ ≤ Q →
      (∀ x, ((Fintype.card V : ℝ) / #(univ.filter fun y => G.dist x y ≤ 1)) ^ θ ≤ Q) →
      ∃ (H : Subgroup (G ≃g G)) (_ : H.Normal) (B : Subgroup ((G ≃g G) ⧸ H)),
        (∀ x, ∀ h ∈ H, (G.dist x (h x) : ℝ) ≤ (Q : ℝ) ^ (1 / 2 + θ ^ 2)) ∧
        (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) ∧ B.index ≤ C) (j : ℕ) :
    ∀ (G : SimpleGraph V) (Q : ℕ), G.Connected → VertexTransitive G → IsDiam G Q →
      (Q : ℝ) ≤ Real.exp ((θ + j * (θ ^ 2 / 2)) * ℓ) →
      ∃ k : ℕ, (k : ℝ) ≤ (j + 1) * Real.exp ((1 / 2 + 4 * θ) * ℓ) ∧ CopsWin G k := by
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hℓ1 := hn.one
  have hexpℓ : Real.exp ℓ = Fintype.card V := by rw [hℓ, Real.exp_log hn0]
  -- small diameter
  have hbase : ∀ (G : SimpleGraph V) (Q : ℕ), G.Connected → IsDiam G Q → (Q : ℝ) ≤ Real.exp (θ * ℓ) →
      ∃ k : ℕ, (k : ℝ) ≤ Real.exp ((1 / 2 + 4 * θ) * ℓ) ∧ CopsWin G k := by
    intro G Q hG hQ hQle
    have hsq : √(Fintype.card V : ℝ) = Real.exp (ℓ / 2) := by rw [← hexpℓ, Real.exp_half]
    have hll0 : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ1
    have hll : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h1 : 500 * Q * √(Fintype.card V : ℝ) * Real.log (Fintype.card V) * Real.log (Real.log (Fintype.card V)) ≤
        500 * ℓ ^ 2 * (Real.exp (θ * ℓ) * Real.exp (ℓ / 2)) := by
      rw [hsq, ← hℓ]
      calc _ ≤ 500 * Real.exp (θ * ℓ) * Real.exp (ℓ / 2) * ℓ * ℓ := by gcongr
        _ = _ := by ring
    refine ⟨_, ?_, copsWin_bounded_diam hG Q ⌈500 * ℓ ^ 2 * (Real.exp (θ * ℓ) * Real.exp (ℓ / 2))⌉₊ hQ.2 h16
      (h1.trans (Nat.le_ceil _))⟩
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    have h2 : 1 ≤ ℓ ^ 2 * (Real.exp (θ * ℓ) * Real.exp (ℓ / 2)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓ1) (one_le_mul_of_one_le_of_one_le
        (Real.one_le_exp (by positivity)) (Real.one_le_exp (by positivity)))
    calc _ ≤ 501 * ℓ ^ 2 * (Real.exp (θ * ℓ) * Real.exp (ℓ / 2)) := by linarith
      _ ≤ Real.exp (θ * ℓ) * (Real.exp (θ * ℓ) * Real.exp (ℓ / 2)) := by gcongr
      _ = Real.exp (θ * ℓ + (θ * ℓ + ℓ / 2)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by have : 0 ≤ θ * ℓ := by positivity
                                     linarith)
  have hE0 := Real.exp_pos ((1 / 2 + 4 * θ) * ℓ)
  induction j with
  | zero =>
    intro G Q hG _ hQ hQle
    obtain ⟨k, h1, h2⟩ := hbase G Q hG hQ (by simpa using hQle)
    exact ⟨k, by simpa using h1, h2⟩
  | succ j ih =>
    intro G Q hG hT hQ hQle
    by_cases hsmall : (Q : ℝ) ≤ Real.exp (θ * ℓ)
    · obtain ⟨k, h1, h2⟩ := hbase G Q hG hQ hsmall
      refine ⟨k, h1.trans ?_, h2⟩
      have : (0 : ℝ) ≤ (j + 1 : ℕ) := Nat.cast_nonneg _
      nlinarith
    push Not at hsmall
    have hne := hG.nonempty
    have hQ0 : (0 : ℝ) < Q := (Real.exp_pos _).trans hsmall
    have hQ1 : (1 : ℝ) ≤ Q := (Real.one_le_exp (by positivity)).trans hsmall.le
    have hQn : 0 < Q := by exact_mod_cast hQ0
    obtain ⟨β, hβ⟩ := hT.balls
    obtain ⟨N, hN, B, c1, c2, c3⟩ := hTT G Q hG hT hQ (by exact_mod_cast hn₀.trans hsmall.le) fun x => by
      rw [hβ]
      have hb1 : (1 : ℝ) ≤ β 1 := by exact_mod_cast hβ.pos 1
      calc _ ≤ (Fintype.card V : ℝ) ^ θ :=
            Real.rpow_le_rpow (by positivity) (div_le_self hn0.le hb1) hθ.le
        _ = Real.exp (θ * ℓ) := by rw [Real.rpow_def_of_pos hn0, ← hℓ, mul_comm]
        _ ≤ _ := hsmall.le
    set L := ⌊(Q : ℝ) ^ (1 / 2 + θ ^ 2)⌋₊ with hL
    have hL0 : 0 < L := Nat.floor_pos.2 (Real.one_le_rpow hQ1 (by positivity))
    obtain ⟨W, A, K, iW, H, iC, iA, iAf, iK, iN, I, hH, ⟨S⟩, hI, hK⟩ :=
      exists_quot hG hT N B (L := L) (fun x h hh => Nat.le_floor (c1 x h hh)) c2 c3
    -- the graph with long steps
    set g := θ ^ 2 * ℓ with hg
    have hg2 : Real.exp g = Real.exp (θ ^ 2 / 2 * ℓ) * Real.exp (θ ^ 2 / 2 * ℓ) := by
      rw [← Real.exp_add, hg]; congr 1; ring
    set y := Real.exp (θ ^ 2 / 2 * ℓ) with hy
    have hy0 : 0 < y := Real.exp_pos _
    have hyy : 7 * y ≤ y * y := mul_le_mul_of_nonneg_right h7 hy0.le
    set e := ⌊Real.exp g / 3⌋₊ with he
    have he1 : (e : ℝ) ≤ Real.exp g / 3 := Nat.floor_le (by positivity)
    have he2 : Real.exp g / 6 ≤ e := by
      have := Nat.lt_floor_add_one (Real.exp g / 3)
      have h6 : 6 ≤ Real.exp g := by rw [hg2]; nlinarith
      linarith
    have he0 : 0 < e := by
      have : (0 : ℝ) < e := lt_of_lt_of_le (by positivity) he2
      exact_mod_cast this
    obtain ⟨Q', hQ'⟩ := exists_isDiam (powGraph G e)
    have hQ'1 : Q' ≤ Q / e + 1 := by
      obtain ⟨⟨u, v, huv⟩, _⟩ := hQ'
      rw [← huv]
      refine powGraph_dist hG he0 _ u v ((hQ.2 u v).trans ?_)
      have := Nat.lt_div_mul_add (a := Q) he0
      rw [add_mul, one_mul]; exact this.le
    have hQ'2 : (Q' : ℝ) ≤ Real.exp ((θ + j * (θ ^ 2 / 2)) * ℓ) := by
      have h1 : (Q' : ℝ) ≤ Q / e + 1 := by
        calc _ ≤ ((Q / e + 1 : ℕ) : ℝ) := by exact_mod_cast hQ'1
          _ ≤ _ := by push_cast; exact add_le_add Nat.cast_div_le le_rfl
      have her : (0 : ℝ) < e := by exact_mod_cast he0
      have h2 : (Q : ℝ) / e ≤ 6 * Q / (y * y) := by
        rw [div_le_div_iff₀ her (by positivity), ← hg2]
        have := mul_le_mul_of_nonneg_left he2 hQ0.le
        linarith
      have h3 : y * y ≤ Q := by
        rw [← hg2]
        refine le_trans (Real.exp_le_exp.2 ?_) hsmall.le
        rw [hg]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      have h4 : (1 : ℝ) ≤ Q / (y * y) := by rw [le_div_iff₀ (by positivity), one_mul]; exact h3
      have h5 : (Q : ℝ) / e + 1 ≤ Q / y := by
        have : 7 * (Q : ℝ) / (y * y) ≤ Q / y := by
          rw [div_le_div_iff₀ (by positivity) hy0]
          have := mul_le_mul_of_nonneg_left hyy hQ0.le
          linarith
        have e1 : 7 * (Q : ℝ) / (y * y) = 6 * Q / (y * y) + Q / (y * y) := by ring
        linarith
      refine (h1.trans h5).trans ?_
      rw [div_le_iff₀ hy0, hy, ← Real.exp_add]
      refine hQle.trans (le_of_eq ?_)
      congr 1; push_cast; ring
    obtain ⟨k, hk1, hk2⟩ := ih (powGraph G e) Q' (powGraph_connected hG he0) (powGraph_transitive hT e) hQ' hQ'2
    obtain ⟨⟨u, v, huv⟩, _⟩ := hQ
    obtain ⟨X, hX1, hX2⟩ := reduce hG hH hβ hℓ hθ hθ1 hl hlη hJ hJη hn S hI hK hL0 (u := u) (v := v)
      (by omega) (by
        rw [huv, ← Real.log_rpow hQ0]
        exact Real.log_le_log (by exact_mod_cast hL0) (Nat.floor_le (by positivity))) he0
      (by linarith) (fun a b => (step_powGraph hG e a b).1) (fun a b => (step_powGraph hG e a b).2) hk2
    refine ⟨k + X, ?_, hX2⟩
    push_cast
    linarith

/-- **Main theorem.** Assume the structure theorem of Tessera and Tointon. Then for every `ε > 0` there is an
`n₀` such that at most `n^(1/2 + ε)` cops win on every connected vertex-transitive graph with `n ≥ n₀`
vertices. -/
theorem copsWin_transitive (hTT : TesseraTointon) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected → VertexTransitive G →
      n₀ ≤ Fintype.card V →
      ∃ k : ℕ, (k : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 / 2 + ε) ∧ CopsWin G k := by
  set θ := min (1 / 20) (ε / 5) with hθd
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 20 := min_le_left _ _
  have hθ2 : 5 * θ ≤ ε := by have := min_le_right (1 / 20) (ε / 5); rw [← hθd] at this; linarith
  obtain ⟨n₁, C, hC⟩ := hTT θ hθ (θ ^ 2) (by positivity)
  obtain ⟨lam, hl1⟩ := exists_nat_ge (40 / θ ^ 4)
  have hθ4 : 0 < θ ^ 4 := by positivity
  have hθ41 : θ ^ 4 ≤ 1 := pow_le_one₀ hθ.le (by linarith)
  have hl2 : (40 : ℝ) ≤ lam := by
    refine le_trans ?_ hl1
    rw [le_div_iff₀ hθ4]; linarith
  have hl : 15 ≤ lam := by
    have : 40 ≤ lam := by exact_mod_cast hl2
    omega
  have hlη : 40 / (lam : ℝ) ≤ θ ^ 4 := by
    rw [div_le_iff₀ (by linarith)]; rwa [div_le_iff₀' hθ4] at hl1
  have hJη : 1 / (lam : ℝ) ≤ θ ^ 4 :=
    (div_le_div_of_nonneg_right (by norm_num) (by linarith)).trans hlη
  obtain ⟨j, hj⟩ := exists_nat_ge (2 / (θ ^ 2 / 2))
  have hj' : 2 ≤ j * (θ ^ 2 / 2) := by rwa [div_le_iff₀ (by positivity)] at hj
  have hev : ∀ᶠ ℓ : ℝ in atTop, Large θ lam lam (2 * C.factorial) ℓ ∧ 501 * ℓ ^ 2 ≤ Real.exp (θ * ℓ) ∧
      (n₁ : ℝ) ≤ Real.exp (θ * ℓ) ∧ 7 ≤ Real.exp (θ ^ 2 / 2 * ℓ) ∧ (j : ℝ) + 1 ≤ Real.exp (θ * ℓ) := by
    filter_upwards [eventually_large hθ lam lam (2 * C.factorial), eventually_pow_le 501 θ hθ 2,
      eventually_pow_le n₁ θ hθ 0, eventually_pow_le 7 (θ ^ 2 / 2) (by positivity) 0,
      eventually_pow_le (j + 1) θ hθ 0] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, by simpa using h3, by simpa using h4, by simpa using h5⟩
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 hev
  refine ⟨max 16 ⌈Real.exp ℓ₀⌉₊, fun V _ G hG hT hn => ?_⟩
  have h16 : 16 ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (Fintype.card V) := ⟨_, rfl⟩
  have hℓℓ : ℓ₀ ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hn0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  obtain ⟨a1, a2, a3, a4, a5⟩ := hℓ₀ ℓ hℓℓ
  have hne := hG.nonempty
  obtain ⟨Q, hQ⟩ := exists_isDiam G
  have hℓ1 := a1.one
  have hQle : (Q : ℝ) ≤ Real.exp ((θ + j * (θ ^ 2 / 2)) * ℓ) := by
    obtain ⟨β, hβ⟩ := hT.balls
    obtain ⟨⟨u, v, huv⟩, _⟩ := hQ
    have h1 := volume hG hβ (u := u) (v := v) one_pos
    rw [huv] at h1
    have h2 : Q ≤ 3 * Fintype.card V := by
      calc Q ≤ β 1 * Q := Nat.le_mul_of_pos_left _ (hβ.pos 1)
        _ ≤ _ := h1
        _ = _ := by ring
    have h3 : (Q : ℝ) ≤ 3 * Fintype.card V := by exact_mod_cast h2
    have h4 : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 3 ≤ Fintype.card V)
    have h5 : Real.exp (2 * ℓ) = Fintype.card V * Fintype.card V := by
      rw [two_mul, Real.exp_add, hℓ, Real.exp_log hn0]
    calc (Q : ℝ) ≤ Fintype.card V * Fintype.card V := h3.trans (mul_le_mul_of_nonneg_right h4 hn0.le)
      _ = Real.exp (2 * ℓ) := h5.symm
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  obtain ⟨k, hk1, hk2⟩ := induct hθ hθ1 hℓ hl hlη (by omega) hJη a1 h16 a2 a3 a4
    (fun G Q h1 h2 h3 h4 h5 => hC V G Q h1 h2 h3 h4 h5) j G Q hG hT hQ hQle
  refine ⟨k, hk1.trans ?_, hk2⟩
  rw [Real.rpow_def_of_pos hn0, ← hℓ]
  calc _ ≤ Real.exp (θ * ℓ) * Real.exp ((1 / 2 + 4 * θ) * ℓ) := mul_le_mul_of_nonneg_right a5 (Real.exp_pos _).le
    _ = Real.exp ((1 / 2 + 5 * θ) * ℓ) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith))

end Cops
