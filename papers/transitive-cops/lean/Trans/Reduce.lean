import Trans.Ladder
import Trans.Ahead

/-!
# One reduction of the diameter (Proposition 4.4 of the paper)
-/

open Finset
open scoped Classical

namespace Cops

/-- `n` is large in terms of `θ`, `lam`, `J`, `K₀`; here `ℓ = ln n`. -/
structure Large (θ : ℝ) (lam J K₀ : ℕ) (ℓ : ℝ) : Prop where
  one : 1 ≤ ℓ
  log : Real.log 16 ≤ θ ^ 4 * ℓ
  scale : Real.log (32 * (80 * lam) ^ J) ≤ θ ^ 2 * ℓ
  quot : 16 * ((K₀ : ℝ) + 1) ≤ Real.exp (θ ^ 2 * ℓ)
  count : (8 * (lam : ℝ) ^ 3 / θ ^ 2 + 2 * lam * (K₀ : ℝ) ^ 3) * ℓ ≤ Real.exp (θ ^ 4 * ℓ)

variable {V W A K : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [CommGroup A] [MulAction A W] [Fintype A] [Fintype K] [Nonempty K]

set_option maxHeartbeats 4000000 in
/-- **Proposition 4.4.** -/
theorem reduce (hG : G.Connected) (hH : H.Connected) {β : ℕ → ℕ} (hβ : Balls G β) {θ : ℝ} {lam J K₀ : ℕ} {ℓ : ℝ}
    (hℓ : ℓ = Real.log (Fintype.card V)) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 20)
    (hl : 15 ≤ lam) (hlη : 40 / (lam : ℝ) ≤ θ ^ 4) (hJ : 0 < J) (hJη : 1 / (J : ℝ) ≤ θ ^ 4)
    (hn : Large θ lam J K₀ ℓ) {L I : ℕ} (S : Quot G H A K L I) (hI : I ≤ K₀) (hK : Fintype.card K ≤ K₀)
    (hL0 : 0 < L) {u v : V} (huv : 0 < G.dist u v)
    (hL : Real.log L ≤ (1 / 2 + θ ^ 2) * Real.log (G.dist u v)) {E : SimpleGraph V} {e k : ℕ} (he : 0 < e)
    (he3 : 3 * (e : ℝ) ≤ Real.exp (θ ^ 2 * ℓ))
    (hE1 : ∀ u v, Step E u v → G.dist u v ≤ e) (hE2 : ∀ u v, G.dist u v ≤ e → Step E u v) (hw : CopsWin E k) :
    ∃ X : ℕ, (X : ℝ) ≤ Real.exp ((1 / 2 + 4 * θ) * ℓ) ∧ CopsWin G (k + X) := by
  have hne := hG.nonempty
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hn
  set n := Fintype.card V with hnd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos (α := V)
  have hexpℓ : Real.exp ℓ = n := by rw [hℓ, Real.exp_log hn0]
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hθ2' : θ ^ 2 ≤ θ / 20 := by nlinarith
  have hθ4 : θ ^ 4 ≤ θ ^ 2 / 400 := by nlinarith
  have hlr : (15 : ℝ) ≤ lam := by exact_mod_cast hl
  set q := Real.log (G.dist u v) with hq
  have hQ0 : (0 : ℝ) < G.dist u v := by exact_mod_cast huv
  have hq0 : 0 ≤ q := Real.log_nonneg (by exact_mod_cast huv)
  have hlog3 : Real.log 3 ≤ θ ^ 4 * ℓ := (Real.log_le_log (by norm_num) (by norm_num)).trans hn2
  have hlog15 : Real.log 15 ≤ θ ^ 4 * ℓ := (Real.log_le_log (by norm_num) (by norm_num)).trans hn2
  have hvol : ∀ s : ℕ, 0 < s → Real.log (β s) + q ≤ Real.log 3 + Real.log s + ℓ := by
    intro s hs
    have h1 : ((β s * G.dist u v : ℕ) : ℝ) ≤ ((3 * s * n : ℕ) : ℝ) := by exact_mod_cast volume hG hβ hs
    have h2 : (0 : ℝ) < β s := by exact_mod_cast hβ.pos s
    have h3 : (0 : ℝ) < s := by exact_mod_cast hs
    push_cast at h1
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_mul h2.ne' hQ0.ne', Real.log_mul (by positivity) hn0.ne', Real.log_mul (by norm_num) h3.ne',
      ← hℓ] at this
  have hlogβ : ∀ s, 0 ≤ Real.log (β s) := fun s => Real.log_nonneg (by exact_mod_cast hβ.pos s)
  have hqℓ : q ≤ Real.log 3 + ℓ := by
    have := hvol 1 one_pos
    rw [Nat.cast_one, Real.log_one] at this
    linarith [hlogβ 1]
  have hx0 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL0)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  set g := θ ^ 2 * ℓ with hg
  have hg0 : 0 < g := by positivity
  have h4g : θ ^ 4 * ℓ ≤ g / 400 := by rw [hg]; nlinarith
  have h4g0 : 0 ≤ θ ^ 4 * ℓ := by positivity
  have hgℓ : g ≤ ℓ / 400 := by rw [hg]; nlinarith
  have hxℓ : Real.log L ≤ ℓ := by
    have : (1 / 2 + θ ^ 2) * q ≤ (1 / 2 + 1 / 400) * (Real.log 3 + ℓ) :=
      mul_le_mul (by nlinarith) hqℓ hq0 (by norm_num)
    linarith
  -- the number of scales
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, Real.log L ≤ 2 * g * m ∧ 2 * g * m ≤ Real.log L + 2 * g := by
    refine ⟨⌈Real.log L / (2 * g)⌉₊, ?_, ?_⟩
    · have := Nat.le_ceil (Real.log L / (2 * g))
      rw [div_le_iff₀ (by positivity)] at this; linarith
    · have := (Nat.ceil_lt_add_one (div_nonneg hx0 (by positivity : 0 ≤ 2 * g))).le
      have h2 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * g)
      rw [mul_add, mul_div_cancel₀ _ (by positivity)] at h2; linarith
  have hmθ : (m : ℝ) * θ ^ 2 ≤ 1 := by
    have h1 : (m * θ ^ 2) * ℓ ≤ 1 * ℓ := by
      have : 2 * g * m = 2 * (m * θ ^ 2 * ℓ) := by rw [hg]; ring
      linarith
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hmη : m * (θ ^ 4 * ℓ) ≤ g := by
    have : m * (θ ^ 4 * ℓ) = m * θ ^ 2 * g := by rw [hg]; ring
    rw [this]; exact (mul_le_mul_of_nonneg_right hmθ hg0.le).trans (one_mul g).le
  -- the scales
  have hsc := fun i : ℕ => exists_scale hβ (lam := lam) (J := J) (by omega) hJ
    (A := Real.exp (g * (2 * i + 1))) (Real.one_le_exp (by positivity))
  choose s hs0 hs1 hs2 hs3 using hsc
  have hs2' : ∀ i : ℕ, 16 * (s i : ℝ) ≤ Real.exp (g * (2 * i + 2)) := by
    intro i
    refine (hs2 i).trans ?_
    have h1 : 32 * (80 * (lam : ℝ)) ^ J ≤ Real.exp g := (Real.log_le_iff_le_exp (by positivity)).1 hn3
    calc _ = Real.exp (g * (2 * i + 1)) * (32 * (80 * (lam : ℝ)) ^ J) := by ring
      _ ≤ Real.exp (g * (2 * i + 1)) * Real.exp g := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hsr : ∀ i, (0 : ℝ) < s i := fun i => by exact_mod_cast hs0 i
  have hlg : (lam : ℝ) ≤ Real.exp g := by
    have h1 : 32 * (80 * (lam : ℝ)) ^ J ≤ Real.exp g := (Real.log_le_iff_le_exp (by positivity)).1 hn3
    have h2 : 80 * (lam : ℝ) ≤ (80 * lam) ^ J := le_self_pow₀ (by linarith) hJ.ne'
    linarith
  have hup : ∀ i j, i < j → lam * s i ≤ s j := by
    intro i j hij
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h1 : 16 * ((lam : ℝ) * s i) ≤ 16 * s j := by
      calc _ = lam * (16 * (s i : ℝ)) := by ring
        _ ≤ Real.exp g * Real.exp (g * (2 * i + 2)) := mul_le_mul hlg (hs2' i) (by have := hsr i; positivity) (Real.exp_pos _).le
        _ = Real.exp (g * (2 * i + 3)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (g * (2 * j + 1)) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hg0.le)
        _ ≤ _ := hs1 j
    have h2 : (lam : ℝ) * s i ≤ s j := by linarith
    exact_mod_cast h2
  have hsm : ∀ i ≤ m, s i ≤ s m := fun i hi => by
    rcases hi.eq_or_lt with rfl | hi
    · exact le_rfl
    · exact (Nat.le_mul_of_pos_left _ (by omega)).trans (hup i m hi)
  have hratio : ∀ i, (s (i + 1) : ℝ) ≤ s i * Real.exp (3 * g) := by
    intro i
    have h1 := hs2' (i + 1)
    have h2 := mul_le_mul_of_nonneg_right (hs1 i) (Real.exp_pos (3 * g)).le
    rw [← Real.exp_add, show g * (2 * i + 1) + 3 * g = g * (2 * (i + 1 : ℕ) + 2) by push_cast; ring] at h2
    linarith
  have hratio' : ∀ i < m, Real.log (s (i + 1)) ≤ Real.log (s i) + 3 * θ ^ 2 * ℓ := by
    intro i _
    have := Real.log_le_log (hsr _) (hratio i)
    rw [Real.log_mul (hsr i).ne' (Real.exp_pos _).ne', Real.log_exp] at this
    rw [hg] at this; linarith
  have hgrow : ∀ i, Real.log (β (5 * (lam * (16 * s i)))) ≤ Real.log (β (s i)) + θ ^ 4 * ℓ := by
    intro i
    refine (hs3 i).trans (add_le_add le_rfl ?_)
    rw [← hnd, ← hℓ, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hJη (by linarith)
  have hlad := ladder hG hβ (m := m) (s := s) hℓ hl hlη hθ (by positivity) (fun i _ => hs0 i) (fun i _ => hgrow i)
    (fun i _ => hup i (i + 1) (by omega)) hratio'
  -- the chance of one cop
  set U := (Real.log 3 + ℓ - q) / 2 + 2 * θ * ℓ with hU
  have hU0 : 0 ≤ U := by rw [hU]; have : 0 ≤ 2 * θ * ℓ := by positivity
                         linarith
  have hs0log : Real.log (s 0) ≤ 2 * g := by
    have h1 := hs2' 0
    have h2 : (s 0 : ℝ) ≤ Real.exp (2 * g) := by
      rw [show 2 * g = g * (2 * (0 : ℕ) + 2) by push_cast; ring]; linarith [hsr 0]
    exact (Real.log_le_iff_le_exp (hsr 0)).2 h2
  have hgood : ∀ i ≤ m, Good G (lam * (16 * s i)) (16 * s i)
      (Cl G lam (fun i => 16 * s i) (Gd β lam s (θ * ℓ)) i (lam * (16 * s i))) (Real.exp (-U)) := by
    intro i hi
    obtain ⟨x, hx1, hx2⟩ := hlad i hi
    refine hx1.mono (Real.exp_le_exp.2 (neg_le_neg (hx2.trans ?_)))
    have hir : (i : ℝ) ≤ m := by exact_mod_cast hi
    have h1 := hvol (16 * s i) (by have := hs0 i; omega)
    rw [Nat.cast_mul, Real.log_mul (by norm_num) (hsr i).ne'] at h1
    have h1' : Real.log ((16 : ℕ) : ℝ) ≤ θ ^ 4 * ℓ := by exact_mod_cast hn2
    have h2 : (i : ℝ) * (θ ^ 4 * ℓ) ≤ g := (mul_le_mul_of_nonneg_right hir h4g0).trans hmη
    have h3 : (i : ℝ) * (Real.log 15 / 2) ≤ g := by
      refine le_trans ?_ h2
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h4 : Real.log (β (5 * (lam * (16 * s i)))) ≤ ℓ := by
      rw [hℓ]; exact Real.log_le_log (by exact_mod_cast hβ.pos _) (by exact_mod_cast hβ.le_card _)
    have h5 : 3 / 2 * θ * (Real.log (β (5 * (lam * (16 * s i)))) + i * (θ ^ 4 * ℓ)) ≤ 3 / 2 * θ * (ℓ + ℓ / 400) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : g ≤ θ * ℓ / 20 := by rw [hg]; nlinarith
    rw [hU]
    nlinarith
  have hp1 : Real.exp (-U) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  -- the sizes of the teams
  set N : ℕ → ℕ := fun i => ⌈((lam * (16 * s i) : ℕ) + 2 : ℝ) * ℓ * Real.exp U⌉₊ with hN
  have hNlt : ∀ i ≤ m, (Fintype.card V : ℝ) ^ (lam * (16 * s i) + 1) * (1 - Real.exp (-U)) ^ N i < 1 := by
    intro i _
    have h1 : (1 - Real.exp (-U)) ^ N i ≤ Real.exp (-(((lam * (16 * s i) : ℕ) + 2 : ℝ) * ℓ)) := by
      calc _ ≤ Real.exp (-Real.exp (-U)) ^ N i := pow_le_pow_left₀ (by linarith)
            (by have := Real.add_one_le_exp (-Real.exp (-U)); linarith) _
        _ = Real.exp (-(N i * Real.exp (-U))) := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ _ := by
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil
            (((lam * (16 * s i) : ℕ) + 2 : ℝ) * ℓ * Real.exp U)) (Real.exp_pos (-U)).le
          rw [mul_assoc _ (Real.exp U), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
          exact h2
    have h3 : (Fintype.card V : ℝ) ^ (lam * (16 * s i) + 1) = Real.exp ((((lam * (16 * s i) : ℕ) : ℝ) + 1) * ℓ) := by
      rw [← hnd, ← hexpℓ, ← Real.exp_natCast_mul]; push_cast; rfl
    rw [h3]
    calc _ ≤ Real.exp ((((lam * (16 * s i) : ℕ) : ℝ) + 1) * ℓ) * Real.exp (-(((lam * (16 * s i) : ℕ) + 2 : ℝ) * ℓ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-ℓ) := by rw [← Real.exp_add]; congr 1; ring
      _ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hNle : ∀ i, (N i : ℝ) ≤ 2 * lam * (16 * s i) * ℓ * Real.exp U := by
    intro i
    have h1 := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ ((lam * (16 * s i) : ℕ) + 2 : ℝ) * ℓ * Real.exp U)).le
    have h2 : 1 ≤ ℓ * Real.exp U := one_le_mul_of_one_le_of_one_le hn1 (Real.one_le_exp hU0)
    have h3 : (3 : ℝ) ≤ lam * (16 * s i) := by
      have : (1 : ℝ) ≤ s i := by exact_mod_cast hs0 i
      nlinarith
    refine h1.trans ?_
    push_cast
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ ℓ * Real.exp U)
    linarith
  -- the nets
  have hnet := fun i => exists_net hG hβ (16 * s i) (s i) (by omega)
  choose φ hφ1 hφ2 using hnet
  set c := ⌊Real.exp (θ * ℓ)⌋₊ with hc
  have hcle : (c : ℝ) ≤ Real.exp (θ * ℓ) := Nat.floor_le (Real.exp_pos _).le
  have hquo : ∀ {x y : ℕ} {z : ℝ}, Real.log (β x) ≤ Real.log (β y) + z → (β x : ℝ) ≤ Real.exp z * β y := by
    intro x y z h
    have hx : (0 : ℝ) < β x := by exact_mod_cast hβ.pos x
    have hy : (0 : ℝ) < β y := by exact_mod_cast hβ.pos y
    rw [← Real.exp_log hx, ← Real.exp_log hy, ← Real.exp_add, Real.exp_log hx, ← Real.log_le_iff_le_exp hx]
    linarith
  have himg : ∀ i < m, Gd β lam s (θ * ℓ) i → ∀ u,
      #((univ.filter fun y => G.dist u y ≤ lam * (16 * s (i + 1))).image (φ i)) ≤ c := by
    intro i hi hgd u
    have h1 := hφ2 i (univ.filter fun y => G.dist u y ≤ lam * (16 * s (i + 1)))
      (univ.filter fun y => G.dist u y ≤ 5 * (lam * (16 * s (i + 1)))) (fun z hz y hy => by
        simp only [mem_filter, mem_univ, true_and] at hz ⊢
        have b1 := hG.dist_triangle (u := u) (v := z) (w := y)
        have b2 := hup i (i + 1) (by omega)
        have b3 : 15 * s i ≤ lam * s i := Nat.mul_le_mul_right _ hl
        have b4 : 15 * (16 * s (i + 1)) ≤ lam * (16 * s (i + 1)) := Nat.mul_le_mul_right _ hl
        omega)
    rw [hβ] at h1
    have h2 := hquo hgd
    have h3 : (0 : ℝ) < β (s i) := by exact_mod_cast hβ.pos _
    refine Nat.le_floor (le_of_mul_le_mul_right (le_trans ?_ h2) h3)
    exact_mod_cast h1
  -- the cops who get ahead
  set b := β (s m) with hb
  set B := β (5 * (lam * (16 * s m))) with hB
  have hIs : 16 * (K₀ + 1) ≤ 16 * s m := by
    have h1 : Real.exp g ≤ Real.exp (g * (2 * m + 1)) := Real.exp_le_exp.2 (by
      have : 0 ≤ g * m := by positivity
      linarith)
    have := (hn4.trans h1).trans (hs1 m)
    exact_mod_cast this
  have hLs : 16 * L ≤ 16 * s m := by
    have h1 : 16 ≤ Real.exp g := by have : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
                                    linarith
    have h2 : (L : ℝ) ≤ Real.exp (2 * g * m) := (Real.log_le_iff_le_exp hLr).1 hm1
    have h3 : 16 * (L : ℝ) ≤ 16 * s m := by
      calc _ ≤ Real.exp g * Real.exp (2 * g * m) := mul_le_mul h1 h2 hLr.le (Real.exp_pos _).le
        _ = Real.exp (g * (2 * m + 1)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := hs1 m
    exact_mod_cast h3
  have hsmpos := hs0 m
  have hlam16 : 15 * (16 * s m) ≤ lam * (16 * s m) := Nat.mul_le_mul_right _ hl
  set F := ⌊(K₀ : ℝ) ^ 3 * Real.exp (2 * (θ ^ 4 * ℓ))⌋₊ with hF
  have hbr : (0 : ℝ) < b := by exact_mod_cast hβ.pos _
  have hFbound : ∀ F' : ℕ, F' * b ^ 2 ≤ Fintype.card K ^ 3 * B ^ 2 → F' ≤ F := by
    intro F' h
    refine Nat.le_floor (le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (b : ℝ) ^ 2))
    have h1 : (F' : ℝ) * (b : ℝ) ^ 2 ≤ (Fintype.card K : ℝ) ^ 3 * (B : ℝ) ^ 2 := by exact_mod_cast h
    have h2 : (B : ℝ) ≤ Real.exp (θ ^ 4 * ℓ) * b := hquo (hgrow m)
    have h3 : (Fintype.card K : ℝ) ≤ K₀ := by exact_mod_cast hK
    calc _ ≤ _ := h1
      _ ≤ (K₀ : ℝ) ^ 3 * (Real.exp (θ ^ 4 * ℓ) * b) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring
  have hahead : ∀ T₀, ∃ (F' T : ℕ) (P : Fin F' → Plan G), T₀ ≤ T ∧ 0 < F' ∧ F' ≤ F ∧ ∀ R, IsWalk G R →
      ∃ i, G.dist ((P i).pos T R) (R (T + lam * (16 * s m))) ≤ 16 * s m := by
    intro T₀
    obtain ⟨F', T, P, a1, a2, a3⟩ := ahead S hG hH (d := 2 * s m) (m := 6 * s m + 3 * I) (e := s m)
      (Λ := lam * (16 * s m)) (b := b) (B := B) T₀ (by omega) (by omega) (by omega) (by omega)
      (fun x => (hβ x _).ge) (fun x => by rw [hβ]; exact hβ.mono (by omega))
    refine ⟨F', T, P, a1, ?_, hFbound _ a2, fun R hR => ?_⟩
    · obtain ⟨x⟩ := hne
      obtain ⟨i, _⟩ := a3 (fun _ => x) fun _ => .inl rfl
      exact i.pos
    · obtain ⟨i, hi⟩ := a3 R hR
      exact ⟨i, by omega⟩
  have hF0 : 0 < F := by obtain ⟨_, _, _, _, a, b, _⟩ := hahead 0; omega
  have hA : ∀ T₀, ∃ (T : ℕ) (P : Fin F → Plan G), T₀ ≤ T ∧ ∀ R, IsWalk G R →
      ∃ i, G.dist ((P i).pos T R) (R (T + lam * (16 * s m))) ≤ 16 * s m := by
    intro T₀
    obtain ⟨F', T, P, a1, a2, a3, a4⟩ := hahead T₀
    refine ⟨T, fun i => if h : i.1 < F' then P ⟨i, h⟩ else P ⟨0, a2⟩, a1, fun R hR => ?_⟩
    obtain ⟨i, hi⟩ := a4 R hR
    exact ⟨⟨i, by omega⟩, by simpa using hi⟩
  have hfinal := last_stretch hG (m := m) (lam := lam) (r := fun i => 16 * s i) (N := N) (c := fun _ => c)
    (gd := Gd β lam s (θ * ℓ)) (p := fun _ => Real.exp (-U)) φ he hE1 hE2 hw hF0 hA (by omega)
    (fun i _ => by
      have h1 : Real.exp g ≤ Real.exp (g * (2 * i + 1)) := Real.exp_le_exp.2 (by
        have : 0 ≤ g * i := by positivity
        linarith)
      have := (he3.trans h1).trans (hs1 i)
      exact_mod_cast this)
    hgood (fun _ _ => hp1) hNlt (fun i _ => hφ1 i) himg
  rw [add_assoc] at hfinal
  refine ⟨_, ?_, hfinal⟩
  -- the count
  set P := Real.exp U with hP
  have hP0 : 0 < P := Real.exp_pos _
  set Y := ℓ * P * (16 * s m) with hY
  have hsmr := hsr m
  have hY0 : 0 < Y := by positivity
  have hterm : ∀ i : Fin m, (((lam * (16 * s m) / (16 * s i) + 1) * (lam * (16 * s (i + 1)) / (16 * s i) + 1) * c *
      N i : ℕ) : ℝ) ≤ 8 * (lam : ℝ) ^ 3 * Real.exp (3 * g + θ * ℓ) * Y := by
    intro i
    have hsi := hsr i
    have h1 : ((lam * (16 * s m) / (16 * s i) + 1 : ℕ) : ℝ) ≤ 2 * lam * (s m / s i) := by
      have a1 : ((lam * (16 * s m) / (16 * s i) : ℕ) : ℝ) ≤ ((lam * (16 * s m) : ℕ) : ℝ) / ((16 * s i : ℕ) : ℝ) :=
        Nat.cast_div_le
      have a2 : ((lam * (16 * s m) : ℕ) : ℝ) / ((16 * s i : ℕ) : ℝ) = lam * (s m / s i) := by
        push_cast; field_simp
      have a3 : (1 : ℝ) ≤ s m / s i := by
        rw [le_div_iff₀ hsi, one_mul]; exact_mod_cast hsm i i.2.le
      have a4 : 1 ≤ (lam : ℝ) * (s m / s i) := one_le_mul_of_one_le_of_one_le (by linarith) a3
      rw [a2] at a1
      push_cast at a1 ⊢
      linarith
    have h2 : ((lam * (16 * s (i + 1)) / (16 * s i) + 1 : ℕ) : ℝ) ≤ 2 * lam * Real.exp (3 * g) := by
      have a1 : ((lam * (16 * s (i + 1)) / (16 * s i) : ℕ) : ℝ) ≤
        ((lam * (16 * s (i + 1)) : ℕ) : ℝ) / ((16 * s i : ℕ) : ℝ) := Nat.cast_div_le
      have a2 : ((lam * (16 * s (i + 1)) : ℕ) : ℝ) / ((16 * s i : ℕ) : ℝ) = lam * (s (i + 1) / s i) := by
        push_cast; field_simp
      have a3 : (s (i + 1) : ℝ) / s i ≤ Real.exp (3 * g) := by
        rw [div_le_iff₀ hsi, mul_comm]; exact hratio i
      have a4 : 1 ≤ (lam : ℝ) * Real.exp (3 * g) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by linarith))
      have a5 := mul_le_mul_of_nonneg_left a3 (by linarith : (0 : ℝ) ≤ lam)
      rw [a2] at a1
      push_cast at a1 ⊢
      linarith
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    calc _ ≤ (2 * lam * (s m / s i : ℝ)) * (2 * lam * Real.exp (3 * g)) * Real.exp (θ * ℓ) *
          (2 * lam * (16 * s i) * ℓ * P) := by
          have := hNle i
          gcongr
      _ = _ := by rw [hY, Real.exp_add]; field_simp; ring
  have hlast : ((F * N m : ℕ) : ℝ) ≤ 2 * lam * (K₀ : ℝ) ^ 3 * Real.exp (3 * g + θ * ℓ) * Y := by
    have h1 : (F : ℝ) ≤ (K₀ : ℝ) ^ 3 * Real.exp (2 * (θ ^ 4 * ℓ)) := Nat.floor_le (by positivity)
    have h2 : Real.exp (2 * (θ ^ 4 * ℓ)) ≤ Real.exp (3 * g + θ * ℓ) := Real.exp_le_exp.2 (by
      have : 0 ≤ θ * ℓ := by positivity
      linarith)
    rw [Nat.cast_mul]
    calc _ ≤ ((K₀ : ℝ) ^ 3 * Real.exp (3 * g + θ * ℓ)) * (2 * lam * (16 * s m) * ℓ * P) := by
          have := hNle m
          have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          gcongr
      _ = _ := by rw [hY]; ring
  have hsum : ((∑ i : Fin m, (lam * (16 * s m) / (16 * s i) + 1) * (lam * (16 * s (i + 1)) / (16 * s i) + 1) * c *
      N i + F * N m : ℕ) : ℝ) ≤ (8 * (lam : ℝ) ^ 3 * m + 2 * lam * (K₀ : ℝ) ^ 3) * Real.exp (3 * g + θ * ℓ) * Y := by
    rw [Nat.cast_add, Nat.cast_sum]
    have := sum_le_sum fun i (_ : i ∈ univ) => hterm i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  refine hsum.trans ?_
  have hY2 : 16 * (s m : ℝ) ≤ Real.exp (Real.log L + 4 * g) := (hs2' m).trans (Real.exp_le_exp.2 (by linarith))
  have hcoef : (8 * (lam : ℝ) ^ 3 * m + 2 * lam * (K₀ : ℝ) ^ 3) * ℓ ≤ Real.exp (θ ^ 4 * ℓ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hn5
    have : (m : ℝ) ≤ 1 / θ ^ 2 := by rw [le_div_iff₀ hθ2]; exact hmθ
    have h2 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 8 * (lam : ℝ) ^ 3)
    rw [mul_one_div] at h2
    linarith
  calc _ = ((8 * (lam : ℝ) ^ 3 * m + 2 * lam * (K₀ : ℝ) ^ 3) * ℓ) * (Real.exp (3 * g + θ * ℓ) * P * (16 * s m)) := by
        rw [hY]; ring
    _ ≤ Real.exp (θ ^ 4 * ℓ) * (Real.exp (3 * g + θ * ℓ) * P * Real.exp (Real.log L + 4 * g)) := by gcongr
    _ = Real.exp (θ ^ 4 * ℓ + (3 * g + θ * ℓ + U + (Real.log L + 4 * g))) := by
        rw [hP, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h1 : θ ^ 2 * q ≤ θ ^ 2 * (2 * ℓ) := mul_le_mul_of_nonneg_left (by linarith) hθ2.le
        have h2 : θ ^ 2 * (2 * ℓ) = 2 * g := by rw [hg]; ring
        have h6 : g ≤ θ * ℓ / 20 := by rw [hg]; nlinarith
        rw [hU]
        linarith

end Cops
