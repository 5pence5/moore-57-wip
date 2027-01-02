import Close.Few
import Close.Numbers2

/-!
# Two close strongly regular graphs, or two close symmetric designs, are relabellings of each other
-/

namespace Close

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B G : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
  {s : V → Bool} {c : Bool} {k lam mu m : ℤ}

namespace Few

theorem far (hA : Few A s c k lam mu) (hB : Few B s c k lam mu) (l0 : 0 ≤ lam) (m0 : 0 ≤ mu)
    (h1 : lam ≤ m) (h2 : mu ≤ m) (hm : 1 ≤ m) (hk : 80000 * m ^ 3 ≤ k) {T : ℤ} (hT : ∀ x, own s (f A B) x = T)
    (pos : ∃ x, 1 ≤ f A B x)
    (stable : ∀ x z, x ≠ z → s x = s z → cr A B x z + cr A B z x ≤ cr A B x x + cr A B z z) :
    k ^ 2 < mu * T + (7 * m + 3) * k := by
  by_contra hlt
  rw [not_lt] at hlt
  have m3 : m ≤ m ^ 3 := by nlinarith [sq_nonneg (m - 1)]
  have k0 : 0 < k := by linarith
  have hU : mu * T ≤ k ^ 2 := by nlinarith
  have hm0 : 0 ≤ m := by linarith
  set F := f A B
  have F0 : ∀ x, 0 ≤ F x := fun x => f_nonneg x
  have Fk : ∀ x, F x ≤ k := fun x => hA.f_le x
  have fl := fun x => hA.flow hB l0 m0 h1 h2 x
  have two := fun x => hA.nbnb F x
  simp only [hT] at two
  by_cases hh : ∃ x, k ≤ 8 * m * F x
  swap
  · push Not at hh
    obtain ⟨x₀, hx₀⟩ := pos
    obtain ⟨x, -, hx⟩ := exists_max_image univ F ⟨x₀, mem_univ _⟩
    have r1 : 1 ≤ F x := hx₀.trans (hx x₀ (mem_univ _))
    have h3 : nb A F x * (k - 1 - 2 * m - m * F x) ≤ nb A (nb A F) x := by
      rw [nb, nb, sum_mul]
      refine sum_le_sum fun y _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (fl y)) (a_nonneg _ _)
      refine mul_le_mul_of_nonneg_left ?_ (F0 y)
      nlinarith [hx y (mem_univ _)]
    exact absurd (num2_light hm hk r1 (hh x) (by linarith) (by linarith) (fl x) h3 (two x)) (by linarith)
  · set H : V → ℤ := fun x => ind (k ≤ 8 * m * F x)
    have H01 : ∀ x, H x = 0 ∨ H x = 1 := fun x => by simp only [H, ind]; split_ifs <;> simp
    have H0 : ∀ x, 0 ≤ H x := fun x => by rcases H01 x with h | h <;> simp [h]
    have H1 : ∀ x, H x ≤ 1 := fun x => by rcases H01 x with h | h <;> simp [h]
    have Hh : ∀ x, H x = 1 → k ≤ 8 * m * F x := fun x h => by by_contra e; simp [H, ind, e] at h
    have Hl : ∀ x, H x = 0 → 8 * m * F x < k := fun x h => by by_contra e; simp [H, ind, not_lt.1 e] at h
    have hN : ∀ x, k * (mu * own s H x) ≤ 8 * m * (mu * T) := fun x => by
      have : k * own s H x ≤ 8 * m * T := by
        rw [← hT x, own, own, mul_sum, mul_sum]
        refine sum_le_sum fun w _ => ?_
        have i0 : (0 : ℤ) ≤ ind (s x = s w) := by simp only [ind]; split_ifs <;> simp
        have : k * H w ≤ 8 * m * F w := by
          rcases H01 w with h | h <;> rw [h]
          · nlinarith [mul_nonneg hm0 (F0 w)]
          · linarith [Hh w h]
        nlinarith [mul_le_mul_of_nonneg_left this i0]
      nlinarith [mul_le_mul_of_nonneg_left this m0]
    obtain ⟨x, hx, h5⟩ : ∃ x, H x = 1 ∧ nb A H x ^ 2 ≤ k + m * nb A H x + mu * own s H x := by
      by_contra hno
      push Not at hno
      have e1 : ∑ x, H x * nb A (nb A H) x = ∑ x, nb A H x ^ 2 := by
        rw [nb_sym]; exact sum_congr rfl fun x _ => (sq _).symm
      have e2 : ∑ x, H x * nb A H x ^ 2 ≤ ∑ x, nb A H x ^ 2 :=
        sum_le_sum fun x _ => mul_le_of_le_one_left (sq_nonneg _) (H1 x)
      have e3 : ∑ x, H x * nb A (nb A H) x < ∑ x, H x * nb A H x ^ 2 := by
        obtain ⟨x₀, hx₀⟩ := hh
        have hx₁ : H x₀ = 1 := ite_eq_left hx₀
        have key : ∀ x, H x = 1 → nb A (nb A H) x < nb A H x ^ 2 := fun x h => by
          refine lt_of_le_of_lt ?_ (hno x h)
          rw [hA.nbnb, h]
          have := mul_le_mul_of_nonneg_right (show lam - mu ≤ m by linarith) (nb_nonneg (G := A) H0 x)
          linarith
        refine sum_lt_sum (fun x _ => ?_) ⟨x₀, mem_univ _, ?_⟩
        · rcases H01 x with h | h
          · simp [h]
          · rw [h, one_mul, one_mul]; exact (key x h).le
        · rw [hx₁, one_mul, one_mul]; exact key x₀ hx₁
      linarith
    have a0 := nb_nonneg (G := A) H0 x
    have g1 := num2_deg hm hk a0 (hN x) hU h5
    set L : V → ℤ := fun v => (1 - H v) * F v
    have L0 : ∀ v, 0 ≤ L v := fun v => mul_nonneg (by linarith [H1 v]) (F0 v)
    have f1 : nb A F x ≤ nb A L x + nb A H x * k := by
      simp only [nb, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      have : F y ≤ L y + H y * k := by
        simp only [L]; rcases H01 y with h | h <;> rw [h]
        · linarith
        · linarith [Fk y]
      nlinarith [mul_le_mul_of_nonneg_left this (a_nonneg (G := A) x y)]
    have h3 : 3 * k * nb A L x ≤ 4 * nb A (nb A F) x := by
      rw [nb, nb, mul_sum, mul_sum]
      refine sum_le_sum fun y _ => ?_
      have : 3 * k * L y ≤ 4 * nb A F y := by
        simp only [L]; rcases H01 y with h | h <;> rw [h]
        · have h6 : F y * (3 * k) ≤ F y * (4 * (k - 1 - 2 * m - m * F y)) :=
            mul_le_mul_of_nonneg_left (by linarith [Hl y h]) (F0 y)
          linarith [fl y]
        · linarith [nb_nonneg (G := A) F0 y]
      nlinarith [mul_le_mul_of_nonneg_left this (a_nonneg (G := A) x y)]
    rw [two] at h3
    have g2 := num2_W hm hk (nb_nonneg F0 x) g1 (F0 x) (Fk x) hU (by linarith) (by linarith) f1 h3
    set Y : Finset V := univ.filter fun y => A.Adj x y ∧ H y = 0
    have hY : ∀ y ∈ Y, A.Adj x y := fun y hy => (mem_filter.1 hy).2.1
    have sY : ∀ g : V → ℤ, ∑ y ∈ Y, g y = ∑ y, a A x y * ((1 - H y) * g y) := fun g => by
      rw [sum_filter]; refine sum_congr rfl fun y _ => ?_
      by_cases e : A.Adj x y <;> rcases H01 y with h | h <;> simp [e, h, a]
    have cY : (Y.card : ℤ) = k - nb A H x := by
      have := sY fun _ => 1
      rw [sum_const, nsmul_eq_mul, mul_one] at this
      rw [this, nb, ← hA.row x, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
    have wY : ∑ y ∈ Y, f A B y = nb A L x := sY _
    have czr : ∀ z, cz B z Y ≤ cr A B x z := fun z => by
      rw [cz, cr]
      calc _ = ∑ y ∈ Y, a A x y * a B z y := sum_congr rfl fun y hy => by rw [a_of (hY y hy), one_mul]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => mul_nonneg (a_nonneg _ _) (a_nonneg _ _)
    have hne : (univ.erase x).Nonempty := by
      obtain ⟨y, hy⟩ : ∃ y, a A x y ≠ 0 := by
        by_contra h; push Not at h
        have := hA.row x; rw [sum_eq_zero fun y _ => h y] at this; linarith
      exact ⟨y, by simpa using (of_a hy).ne'⟩
    obtain ⟨z, hz, hmax⟩ := exists_max_image (univ.erase x) (fun z => cz B z Y) hne
    have hzx : z ≠ x := (mem_erase.1 hz).1
    have M0 := cz_nonneg (B := B) z Y
    have hM : 2 * cz B z Y ≤ 2 * k - F x + m := by
      by_cases e : s x = s z
      · have k1 := stable x z (Ne.symm hzx) e
        have k2 := hA.cr_add hB h1 h2 hm0 (Ne.symm hzx)
        have k3 := hA.cr_self (B := B) x
        have k4 := cr_nonneg (A := A) (B := B) z x
        have k5 := czr z
        have k6 : F x = f A B x := rfl
        linarith
      · have : cz B z Y = 0 := sum_eq_zero fun y hy => a_not fun e' => e (by
          have e1 := hA.kind _ _ (hY y hy)
          have e2 := hB.kind _ _ e'
          rw [e1] at e2; revert e2; cases s x <;> cases s z <;> cases c <;> simp)
        rw [this]; linarith [Fk x]
    have u1 := hA.first hB l0 m0 h1 h2 hY M0 (fun z' h => hmax z' (mem_erase.2 ⟨h, mem_univ _⟩))
    have u2 := hA.second hB l0 m0 h1 h2 hY hzx
    rw [wY] at u1 u2
    exact num2_final hm hk a0 M0 (cz_nonneg x Y) g1 g2 (Hh x hx) ((czr x).trans_eq (hA.cr_self x)) hM cY u1 u2

theorem rel_few (hB : Few B s c k lam mu) {σ : Perm V} (hs : ∀ v, s (σ v) = s v) : Few (rel B σ) s c k lam mu := by
  have hc : ∀ u v, cm (rel B σ) u v = cm B (σ u) (σ v) := fun u v =>
    Equiv.sum_comp σ (fun t => a B (σ u) t * a B t (σ v))
  exact {
    kind := fun u v h => by have := hB.kind _ _ h; rwa [hs, hs] at this
    row := fun u => (Equiv.sum_comp σ (fun v => a B (σ u) v)).trans (hB.row _)
    cmn := fun u v => by
      rw [hc, hB.cmn, hs, hs]; simp only [ind, σ.injective.eq_iff]; rfl
    irr := fun u v h => by
      have := hB.irr (σ u) (σ v) (σ.injective.ne h)
      rwa [hs, hs, ← hc] at this }

/-- Exchanges of two vertices of the same kind lead from `B` to `A`. `e` is `1` or `2`. -/
theorem descend (hA : Few A s c k lam mu) (l0 : 0 ≤ lam) (m0 : 0 ≤ mu) (h1 : lam ≤ m) (h2 : mu ≤ m) (hm : 1 ≤ m)
    (hk : 80000 * m ^ 3 ≤ k) {e : ℤ} (he : 0 ≤ e)
    (hown : ∀ (B : SimpleGraph V) [DecidableRel B.Adj], Few B s c k lam mu → ∀ x, own s (f A B) x = e * lost A B) :
    ∀ (n : ℕ) (B : SimpleGraph V) [DecidableRel B.Adj], Few B s c k lam mu →
    lost A B ≤ n → mu * (e * n) + (7 * m + 3) * k ≤ k ^ 2 →
    ∃ σ : Perm V, (∀ v, s (σ v) = s v) ∧ ∀ p r, A.Adj p r ↔ B.Adj (σ p) (σ r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B _ hB hn hN
    have t2 := two_lost A B
    by_cases h0 : ∑ x, f A B x = 0
    · refine ⟨1, fun _ => rfl, fun p q => ?_⟩
      have h3 : ∀ x y, a A x y * (1 - a B x y) = 0 := fun x y => by
        have h4 := (sum_eq_zero_iff_of_nonneg fun x _ => f_nonneg (A := A) (B := B) x).1 h0 x (mem_univ x)
        exact (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (a_nonneg _ _) (by linarith [a_le (G := B) x y])).1 h4 y (mem_univ y)
      have h5 : ∀ x y, a B x y * (1 - a A x y) = 0 := fun x y => by
        have h4 := (sum_eq_zero_iff_of_nonneg fun x _ => f_nonneg (A := A) (B := B) x).1 h0 x (mem_univ x)
        rw [← hA.f_swap hB] at h4
        exact (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (a_nonneg _ _) (by linarith [a_le (G := A) x y])).1 h4 y (mem_univ y)
      have h6 := h3 p q
      have h7 := h5 p q
      simp only [a] at h6 h7
      by_cases e1 : A.Adj p q <;> by_cases e2 : B.Adj p q <;> simp_all
    · have h3 : ¬ ∀ x u, x ≠ u → s x = s u → cr A B x u + cr A B u x ≤ cr A B x x + cr A B u u := fun h => by
        have hpos : ∃ x, 1 ≤ f A B x := by
          by_contra hno
          push Not at hno
          exact h0 (sum_eq_zero fun x _ => by have := hno x; have := f_nonneg (A := A) (B := B) x; omega)
        have h4 := hA.far hB l0 m0 h1 h2 hm hk (hown B hB) hpos h
        have h6 : (lost A B : ℤ) ≤ n := by exact_mod_cast hn
        have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 he) m0
        linarith
      push Not at h3
      obtain ⟨x, u, hxu, hs, h4⟩ := h3
      have sw : ∀ v, s (swap x u v) = s v := fun v => by
        rw [swap_apply_def]; split_ifs with e1 e2
        · rw [e1, hs]
        · rw [e2, hs]
        · rfl
      have h5 := exchange (A := A) (B := B) hxu
      have h6 := two_lost A (rel B (swap x u))
      have h7 : 0 ≤ a A x u * a B x u := mul_nonneg (a_nonneg _ _) (a_nonneg _ _)
      have h8 : lost A (rel B (swap x u)) < n := by omega
      have h9 : ((n - 1 : ℕ) : ℤ) ≤ n := by omega
      obtain ⟨σ, h9, h10⟩ := ih (n - 1) (by omega) (rel B (swap x u)) (rel_few hB sw) (by omega)
        (by linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h9 he) m0])
      exact ⟨swap x u * σ, fun v => (sw _).trans (h9 v), fun p r => (h10 p r).trans Iff.rfl⟩

end Few

/-! ## Strongly regular graphs -/

theorem few_of_srg {n k l mu : ℕ} (h : G.IsSRGWith n k l mu) : Few G (fun _ => false) false k l mu := by
  have hc : ∀ u v, cm G u v = Fintype.card (G.commonNeighbors u v) := fun u v => by
    rw [← Set.toFinset_card]
    have : (G.commonNeighbors u v).toFinset = univ.filter fun t => G.Adj u t ∧ G.Adj t v := by
      ext t; simp [SimpleGraph.mem_commonNeighbors, G.adj_comm v t]
    rw [this, cm, card_filter]; push_cast
    exact sum_congr rfl fun t _ => by simp only [a]; split_ifs <;> simp_all
  have row : ∀ u, ∑ v, a G u v = k := fun u => by rw [a_sum, h.regular u]
  refine ⟨fun _ _ _ => rfl, row, fun u v => ?_, fun _ _ _ => .inl rfl⟩
  by_cases e : u = v
  · subst e
    have : cm G u u = k := by
      rw [← row u, cm]
      exact sum_congr rfl fun t _ => by rw [a_symm t u]; rcases a_zo (G := G) u t with e | e <;> simp [e]
    rw [this]; simp [ind]
  · by_cases e2 : G.Adj u v
    · rw [hc, h.of_adj u v e2, a_of e2]; simp [ind, e]
    · rw [hc, h.of_not_adj e e2, a_not e2]; simp [ind, e]

/-- **Close strongly regular graphs are isomorphic.** `A` and `B` are strongly regular on the same vertices with the
same parameters, `lam, mu ≤ m`, `k ≥ 80000 m³`, and `L` edges of `A` are missing from `B`.
If `2 mu L ≤ k² - (7m+3) k`, then `A` and `B` are isomorphic. -/
theorem close_srg {n k l mu m : ℕ} (hA : A.IsSRGWith n k l mu) (hB : B.IsSRGWith n k l mu) (h1 : l ≤ m) (h2 : mu ≤ m)
    (hm : 1 ≤ m) (hk : 80000 * m ^ 3 ≤ k) (h : 2 * mu * lost A B + (7 * m + 3) * k ≤ k ^ 2) : Nonempty (A ≃g B) := by
  obtain ⟨σ, _, h4⟩ := (few_of_srg hA).descend (m := m) (by positivity) (by positivity) (by exact_mod_cast h1)
    (by exact_mod_cast h2) (by exact_mod_cast hm) (by exact_mod_cast hk) (e := 2) (by norm_num)
    (fun B _ _ x => by rw [two_lost]; simp [own, ind]) _ B (few_of_srg hB) le_rfl
    (by have : ((2 * mu * lost A B + (7 * m + 3) * k : ℕ) : ℤ) ≤ ((k ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
        push_cast at this; linarith)
  exact ⟨⟨σ, fun {p r} => (h4 p r).symm⟩⟩

/-! ## Symmetric designs -/

/-- The incidence graph of a symmetric design: every block has `k` points, every point is in `k` blocks, two
points are in `lam` common blocks and two blocks have `lam` common points. `s` tells points from blocks. -/
structure Design (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Bool) (k lam : ℕ) : Prop where
  bip : ∀ u v, G.Adj u v → s u ≠ s v
  deg : ∀ v, G.degree v = k
  two : ∀ u v, u ≠ v → s u = s v → (univ.filter fun t => G.Adj u t ∧ G.Adj t v).card = lam

theorem few_of_design {k lam : ℕ} (h : Design G s k lam) : Few G s true k lam lam := by
  have hc : ∀ u v, cm G u v = (univ.filter fun t => G.Adj u t ∧ G.Adj t v).card := fun u v => by
    rw [cm, card_filter]; push_cast
    exact sum_congr rfl fun t _ => by simp only [a]; split_ifs <;> simp_all
  have row : ∀ u, ∑ v, a G u v = k := fun u => by rw [a_sum, h.deg u]
  have z : ∀ u v, s u ≠ s v → cm G u v = 0 := fun u v e => sum_eq_zero fun t _ => by
    by_contra h3
    have e1 := h.bip _ _ (of_a (left_ne_zero_of_mul h3))
    have e2 := h.bip _ _ (of_a (right_ne_zero_of_mul h3))
    revert e e1 e2; cases s u <;> cases s v <;> cases s t <;> simp
  refine ⟨fun u v e => ?_, row, fun u v => ?_, fun u v _ => ?_⟩
  · have := h.bip u v e; revert this; cases s u <;> cases s v <;> simp
  · by_cases e : u = v
    · subst e
      have : cm G u u = k := by
        rw [← row u, cm]
        exact sum_congr rfl fun t _ => by rw [a_symm t u]; rcases a_zo (G := G) u t with e | e <;> simp [e]
      rw [this]; simp [ind]
    · by_cases e2 : s u = s v
      · rw [hc, h.two u v e e2]; simp [ind, e, e2]
      · rw [z u v e2]; simp [ind, e, e2]
  · by_cases e : s u = s v
    · exact .inl e
    · exact .inr (z u v e)

theorem own_design {k lam : ℕ} (hA : Design A s k lam) (x : V) : own s (f A B) x = lost A B := by
  have h1 : ∑ w, f A B w = own s (f A B) x + ∑ w, (1 - ind (s x = s w)) * f A B w := by
    rw [own, ← sum_add_distrib]; exact sum_congr rfl fun w _ => by ring
  have h2 : ∑ w, (1 - ind (s x = s w)) * f A B w = own s (f A B) x := by
    simp only [own, f, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    rw [l_symm w u]
    by_cases e : l A B u w = 0
    · rw [e]; simp
    · have := hA.bip _ _ (of_l e).1
      congr 1; revert this; cases s x <;> cases s u <;> cases s w <;> simp [ind]
  have := two_lost A B
  omega

/-- **Close symmetric designs are isomorphic.** `A` and `B` are symmetric `(v,k,lam)` designs on the same points and
blocks, `lam ≤ m`, `k ≥ 80000 m³`, and `L` incidences of `A` are missing from `B`.
If `lam L ≤ k² - (7m+3) k`, then `A` and `B` are isomorphic. -/
theorem close_designs {k lam m : ℕ} (hA : Design A s k lam) (hB : Design B s k lam) (h1 : lam ≤ m)
    (hm : 1 ≤ m) (hk : 80000 * m ^ 3 ≤ k) (h : lam * lost A B + (7 * m + 3) * k ≤ k ^ 2) :
    ∃ σ : A ≃g B, ∀ v, s (σ v) = s v := by
  obtain ⟨σ, h3, h4⟩ := (few_of_design hA).descend (m := m) (by positivity) (by positivity) (by exact_mod_cast h1)
    (by exact_mod_cast h1) (by exact_mod_cast hm) (by exact_mod_cast hk) (e := 1) (by norm_num)
    (fun B _ _ x => by rw [own_design hA, one_mul]) _ B (few_of_design hB) le_rfl
    (by rw [one_mul]; exact_mod_cast h)
  exact ⟨⟨σ, fun {p r} => (h4 p r).symm⟩, h3⟩

end Close
