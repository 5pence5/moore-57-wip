import MetricDimension.SignMono

/-! **Groups with a sign.** A large group of order `n` with a homomorphism onto two elements and few elements of order two:
`(3/4 + ε) n` probes in each round find a moving target in the multiplication table. Symmetric groups are an example. -/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MetricDimension

lemma cls_sign {G : Type} [Group G] [Fintype G] [DecidableEq G] {φ : G → Bool} (hφ : ∀ x y, φ (x * y) = (φ x ^^ φ y)) {g : G}
    (hg : φ g = true) : Signed (mt G) fun _ => φ := by
  refine ⟨mt_latin, fun x => ?_, fun d q => ?_⟩
  · show (φ x.1 ^^ φ x.2 ^^ φ (x.1 * x.2)) = false
    rw [hφ]; cases φ x.1 <;> cases φ x.2 <;> rfl
  · have a : ∀ q, (univ.filter fun i => φ i = q).card = (univ.filter fun i => φ i = !q).card := fun q =>
      card_bij (fun x _ => g * x) (fun x hx => mem_filter.mpr ⟨mem_univ _, by rw [hφ, hg, (mem_filter.mp hx).2]; cases q <;> rfl⟩)
        (fun _ _ _ _ e => mul_left_cancel e) fun y hy => ⟨g⁻¹ * y, mem_filter.mpr ⟨mem_univ _, by
          have : φ y = (φ g ^^ φ (g⁻¹ * y)) := by rw [← hφ]; simp
          rw [(mem_filter.mp hy).2, hg] at this
          revert this; cases φ (g⁻¹ * y) <;> cases q <;> decide⟩, by simp⟩
    have b : (univ.filter fun i => φ i = q).card + (univ.filter fun i => ¬ φ i = q).card = Fintype.card G := by
      rw [card_filter_add_card_filter_not, card_univ]
    have c : (univ.filter fun i => ¬ φ i = q) = univ.filter fun i => φ i = !q := by
      ext i; simp only [mem_filter, mem_univ, true_and]; cases φ i <;> cases q <;> decide
    rw [c, ← a] at b
    show 2 * _ = _
    omega

theorem sign_upper {ε : ℝ} (hε : 0 < ε) : ∃ τ > (0 : ℝ), ∃ n0 : ℕ, ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (φ : G → Bool),
    (∀ x y, φ (x * y) = (φ x ^^ φ y)) → (∃ g, φ g = true) → n0 ≤ Fintype.card G →
    ((univ.filter fun x : G => x⁻¹ = x).card : ℝ) ≤ τ * Fintype.card G →
    ⌊(3 / 4 + ε) * (Fintype.card G : ℝ)⌋₊ ∈ probeNumbers (latinGraph (mt G)) := by
  classical
  obtain ⟨n1, h1⟩ := last_pair hε
  obtain ⟨τ, t, n2, h2⟩ := known_round hε
  obtain ⟨τ0, t0, h3⟩ := fair_round hε 1
  obtain ⟨n3, h3⟩ := h3 τ t
  obtain ⟨n4, h4⟩ := start_round hε
  obtain ⟨τ1, t1, n5, h5⟩ := three_round hε
  obtain ⟨n6, h6⟩ := mono_round hε
  obtain ⟨n7, hn7⟩ := exists_nat_ge (6 / τ0)
  refine ⟨τ1, t1, n1 + n2 + n3 + n4 + n5 + n6 + n7, fun G _ _ _ φ hφ ⟨g, hg⟩ hn inv => ?_⟩
  have h := cls_sign hφ hg
  set m := ⌊(3 / 4 + ε) * (Fintype.card G : ℝ)⌋₊ with hm
  have le : ∀ P : Finset (G × G), (P.card : ℝ) ≤ (3 / 4 + ε) * Fintype.card G → P.card ≤ m := fun P hP => Nat.le_floor hP
  have nn : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have E2 : PairWins (mt G) m := fun k k' hk => by
    obtain ⟨P, cP, hP⟩ := h1 G (by omega) k k' hk
    refine .probe _ P (le P (cP.trans (mul_le_mul_of_nonneg_right (by linarith) nn))) fun v hv hc => ?_
    obtain ⟨u, hu, w, hw, ne⟩ := one_lt_card.mp hc
    exact absurd (hP u (mem_cls.mp hu).1 w (mem_cls.mp hw).1 fun p hp => ((mem_cls.mp hu).2 p hp).trans ((mem_cls.mp hw).2 p hp).symm) ne
  refine Ends.all (κ := fun _ => φ) (τ := τ) ⟨h, E2, fun K p hp c3 => ?_, h5 G _ h (by omega) inv m le E2, fun N cN => ?_, fun d i0 U U' k0 N => ?_, ?_⟩
  · rcases K.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · exact .probe _ ∅ (by simp) fun v hv => by simp [mem_cl] at hv
    have hs := h.zero k
    refine h6 G (fun d i => φ i ^^ p d) ⟨h.lat, fun x => ?_, fun d q => ?_⟩ (by omega) m le E2 K (fun x hx e => ?_) c3
    · have a := h.zero x
      have e := fun d => hp k hk d
      have e' : ∀ d, φ (lab (mt G) d k) = p d := e
      show (φ _ ^^ p 0 ^^ (φ _ ^^ p 1) ^^ (φ _ ^^ p 2)) = false
      rw [e', e', e'] at hs
      revert a hs
      generalize φ (lab (mt G) 0 x) = a; generalize φ (lab (mt G) 1 x) = b; generalize φ (lab (mt G) 2 x) = c
      generalize p 0 = a'; generalize p 1 = b'; generalize p 2 = c'
      revert a b c a' b' c'; decide
    · have := h.half d (q ^^ p d)
      rw [← this]; congr 2; ext i
      simp only [mem_filter, mem_univ, true_and]
      cases φ i <;> cases q <;> cases p d <;> decide
    · show (φ _ ^^ p e) = false
      rw [hp x hx e]; simp
  · obtain ⟨hX, fa⟩ := fair_loc (V := Fin 3 × G) (fun _ : Fin 3 => φ) (fun d i => (d, i)) (fun _ _ => false) (b := 1) le_rfl fun d v =>
      card_le_one.mpr fun i hi j hj => by
        have := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
        exact congrArg Prod.snd this
    obtain ⟨ω, P, H, cP, ZH, R, Ni⟩ := h3 G (mt G) _ h (by omega) _ Bool (fun _ => 1 / 2) (fun _ => by norm_num) (by simp) _ _ hX fa (fun _ _ _ => rfl) N (fun d => by
      have a : ((N d).card : ℝ) ≤ 6 := by exact_mod_cast cN d
      have b : 6 / τ0 ≤ Fintype.card G := hn7.trans (by exact_mod_cast (by omega : n7 ≤ Fintype.card G))
      rw [div_le_iff₀ t0] at b; linarith)
    exact ⟨_, P, H, le P cP, ZH, R, fun _ _ => rfl, Ni⟩
  · obtain ⟨F, P, H, cP, r⟩ := h2 G (mt G) _ h (by omega) d i0 U U' k0 N
    exact ⟨F, P, H, le P cP, r⟩
  · obtain ⟨P, H, cP, R⟩ := h4 G (mt G) _ h (by omega)
    exact ⟨P, H, le P cP, R⟩

/-! ### Symmetric groups -/

open Equiv

/-- Few permutations are their own inverse. -/
lemma perm_inv {m : ℕ} (m1 : 1 ≤ m) : (univ.filter fun x : Perm (Fin (m + 1)) => x⁻¹ = x).card ≤ 3 * m.factorial := by
  classical
  have back : ∀ x : Perm (Fin (m + 1)), x⁻¹ = x → x (x 0) = 0 := fun x hx => by nth_rw 1 [← hx]; simp
  let A := univ.filter fun x : Perm (Fin (m + 1)) => x 0 = 0
  let B := univ.filter fun x : Perm (Fin (m + 1)) => x 0 ≠ 0 ∧ x (x 0) = 0
  have sub : (univ.filter fun x : Perm (Fin (m + 1)) => x⁻¹ = x) ⊆ A ∪ B := fun x hx => by
    by_cases c : x 0 = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, c⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, c, back x (mem_filter.mp hx).2⟩)
  have cP : Fintype.card (Perm (Fin (m + 1))) = (m + 1) * m.factorial := by rw [Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]
  have cA : A.card * (m + 1) ≤ (m + 1) * m.factorial := by
    have : A.card * (m + 1) = (A ×ˢ (univ : Finset (Fin (m + 1)))).card := by rw [card_product, card_univ, Fintype.card_fin]
    rw [← cP, this, ← card_univ]
    refine card_le_card_of_injOn (fun q => swap 0 q.2 * q.1) (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
    rintro ⟨x, k⟩ hx ⟨y, l⟩ hy e
    have hx : x 0 = 0 := (mem_filter.mp (mem_product.mp (mem_coe.mp hx)).1).2
    have hy : y 0 = 0 := (mem_filter.mp (mem_product.mp (mem_coe.mp hy)).1).2
    have e : swap 0 k * x = swap 0 l * y := e
    have a := congrArg (fun z : Perm (Fin (m + 1)) => z 0) e
    simp only [Perm.mul_apply, hx, hy, swap_apply_left] at a
    subst a
    rw [mul_left_cancel e]
  have cB : B.card * m ≤ (m + 1) * m.factorial := by
    have : ∑ x ∈ B, (univ.filter fun k : Fin (m + 1) => k ≠ x 0).card = B.card * m := by
      refine sum_const_nat fun x _ => ?_
      rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; rfl
    rw [← cP, ← this, ← card_sigma, ← card_univ]
    refine card_le_card_of_injOn (fun q => swap 0 q.2 * q.1) (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
    rintro ⟨x, k⟩ hx ⟨y, l⟩ hy e
    obtain ⟨hx, hk⟩ := mem_sigma.mp (mem_coe.mp hx)
    obtain ⟨hy, hl⟩ := mem_sigma.mp (mem_coe.mp hy)
    obtain ⟨-, x1, x2⟩ := mem_filter.mp hx
    obtain ⟨-, y1, y2⟩ := mem_filter.mp hy
    have hk : k ≠ x 0 := (mem_filter.mp hk).2
    have hl : l ≠ y 0 := (mem_filter.mp hl).2
    have e : swap 0 k * x = swap 0 l * y := e
    have a := congrArg (fun z : Perm (Fin (m + 1)) => z 0) e
    simp only [Perm.mul_apply] at a
    rw [swap_apply_of_ne_of_ne x1 hk.symm, swap_apply_of_ne_of_ne y1 hl.symm] at a
    have b := congrArg (fun z : Perm (Fin (m + 1)) => z (x 0)) e
    simp only [Perm.mul_apply, x2, swap_apply_left] at b
    rw [a, y2, swap_apply_left] at b
    subst b
    rw [mul_left_cancel e]
  have a' : A.card ≤ m.factorial := by
    rw [mul_comm] at cA; exact Nat.le_of_mul_le_mul_left cA (by omega)
  have b' : B.card ≤ 2 * m.factorial := by
    refine Nat.le_of_mul_le_mul_right (cB.trans ?_) (by omega : 0 < m)
    nlinarith [Nat.factorial_pos m]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

/-- **Symmetric groups**: for `m` large, `(3/4 + ε) m!` probes find a moving target in the multiplication table of `S_m`. -/
theorem symmetric_upper {ε : ℝ} (hε : 0 < ε) : ∃ m0 : ℕ, ∀ m ≥ m0,
    ⌊(3 / 4 + ε) * (m.factorial : ℝ)⌋₊ ∈ probeNumbers (latinGraph (mt (Perm (Fin m)))) := by
  obtain ⟨τ, t, n0, h⟩ := sign_upper hε
  obtain ⟨k, hk⟩ := exists_nat_ge (3 / τ)
  refine ⟨max (max n0 k) 2, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hmn : n0 ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have hmk : k ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have c : Fintype.card (Perm (Fin (m + 1))) = (m + 1).factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  have := h (Perm (Fin (m + 1))) (fun x => decide (Perm.sign x = -1)) (fun x y => by
      rw [map_mul]
      rcases Int.units_eq_one_or (Perm.sign x) with a | a <;> rcases Int.units_eq_one_or (Perm.sign y) with b | b <;> rw [a, b] <;> decide)
    ⟨swap 0 (Fin.last m), by
      rw [Perm.sign_swap (by intro q; have := congrArg Fin.val q; simp at this; omega)]; decide⟩
    (by rw [c]; exact hmn.trans (Nat.self_le_factorial _)) (by
      rw [c, Nat.factorial_succ]
      have a : ((univ.filter fun x : Perm (Fin (m + 1)) => x⁻¹ = x).card : ℝ) ≤ 3 * m.factorial := by exact_mod_cast perm_inv (by omega)
      have b : 3 / τ ≤ ((m + 1 : ℕ) : ℝ) := hk.trans (by exact_mod_cast hmk)
      rw [div_le_iff₀ t] at b
      have := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) m.factorial)
      push_cast at this ⊢
      linarith)
  rwa [c] at this

end MetricDimension
