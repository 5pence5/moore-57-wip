import CB.Blocks

/-!
# Stacks of cliques in vertex-transitive graphs and Cayley graphs
-/

open Finset Classical UniformPaths

namespace CB

/-- **Cliques of size at least 4.** Blocks made of `m` cliques of size `s ≥ 4`, consecutive cliques
joined column by column, with at least 24 vertices in a block. -/
theorem stack_four {V Q : Type} [Fintype V] {s m : ℕ} (hs : 4 ≤ s) (G : SimpleGraph V)
    (hG : G.Connected) (π : V → Q) (lay : V → ℕ) (col : V → Fin s) (hlay : ∀ x, lay x < m)
    (inj : ∀ x y, π x = π y → lay x = lay y → col x = col y → x = y)
    (sur : ∀ x, ∀ i < m, ∀ c, ∃ y, π y = π x ∧ lay y = i ∧ col y = c)
    (clique : ∀ x y, x ≠ y → π x = π y → lay x = lay y → G.Adj x y)
    (rung : ∀ x y, π x = π y → lay y = lay x + 1 → col x = col y → G.Adj x y)
    (trans : ∀ x y, ∃ σ : G ≃g G, σ x = y ∧ ∀ u v, π (σ u) = π (σ v) ↔ π u = π v)
    (big : 24 ≤ s * m) : G.IsHamiltonian := by
  refine stack_blocks (by omega) G hG π lay col hlay inj sur clique rung trans 2 (by omega)
    (fun c => c.1 / 2) ?_ ?_
  · intro z
    refine (card_le_card_of_injOn (fun c : Fin s => c.1 % 2) (t := range 2) ?_ ?_).trans (by simp)
    · intro c _; simp; omega
    · intro c hc c' hc' e
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc hc' e
      exact Fin.ext (by omega)
  · have : #(univ.image fun c : Fin s => c.1 / 2) ≤ #(range ((s + 1) / 2)) := by
      refine card_le_card ?_
      intro z hz
      obtain ⟨c, _, rfl⟩ := mem_image.1 hz
      have := c.2
      simp only [mem_range]; omega
    rw [card_range] at this; omega

/-- **Triangles.** The same with triangles and at least 12 of them in a block. -/
theorem stack_three {V Q : Type} [Fintype V] {s m : ℕ} (hs : s = 3) (G : SimpleGraph V)
    (hG : G.Connected) (π : V → Q) (lay : V → ℕ) (col : V → Fin s) (hlay : ∀ x, lay x < m)
    (inj : ∀ x y, π x = π y → lay x = lay y → col x = col y → x = y)
    (sur : ∀ x, ∀ i < m, ∀ c, ∃ y, π y = π x ∧ lay y = i ∧ col y = c)
    (clique : ∀ x y, x ≠ y → π x = π y → lay x = lay y → G.Adj x y)
    (rung : ∀ x y, π x = π y → lay y = lay x + 1 → col x = col y → G.Adj x y)
    (trans : ∀ x y, ∃ σ : G ≃g G, σ x = y ∧ ∀ u v, π (σ u) = π (σ v) ↔ π u = π v)
    (big : 12 ≤ m) : G.IsHamiltonian := by
  subst hs
  refine stack_blocks le_rfl G hG π lay col hlay inj sur clique rung trans 3 (by omega)
    (fun _ => 0) (fun _ => (card_le_univ _).trans (by simp)) ?_
  have : #(univ.image fun _ : Fin 3 => 0) ≤ #({0} : Finset ℕ) := card_le_card (by
    intro z hz; obtain ⟨_, _, rfl⟩ := mem_image.1 hz; simp)
  rw [card_singleton] at this; omega

/-- **Cayley graphs.** The connection set contains all elements other than 1 of a subgroup `A` of order
at least 3, and an element `a` that normalises `A`. If `A` and `a` generate a subgroup `K` with at
least 24 elements (36 if `A` has order 3), a connected Cayley graph has a Hamilton cycle. -/
theorem cayley_stack {Γ : Type} [Group Γ] [Fintype Γ] (S : Set Γ) (G : SimpleGraph Γ)
    (hS : ∀ x y, G.Adj x y ↔ x⁻¹ * y ∈ S) (hG : G.Connected) (A : Subgroup Γ)
    (hA : ∀ x ∈ A, x ≠ 1 → x ∈ S) (h3 : 3 ≤ Nat.card A) (a : Γ) (ha : a ∈ S)
    (norm : ∀ x ∈ A, a * x * a⁻¹ ∈ A) (K : Subgroup Γ) (hK : K = A ⊔ Subgroup.zpowers a)
    (size : 24 ≤ Nat.card K) (size3 : Nat.card A = 3 → 36 ≤ Nat.card K) : G.IsHamiltonian := by
  have hpow : ∀ (i : ℕ), ∀ x ∈ A, a ^ i * x * (a ^ i)⁻¹ ∈ A := by
    intro i
    induction i with
    | zero => intro x hx; simpa using hx
    | succ i ih =>
      intro x hx
      have := norm _ (ih x hx)
      rw [pow_succ']; simpa [mul_assoc] using this
  -- conjugation by `a ^ i` is onto
  have hpow' : ∀ (i : ℕ), ∀ x ∈ A, (a ^ i)⁻¹ * x * a ^ i ∈ A := by
    intro i x hx
    have h1 := hpow (i * (orderOf a - 1)) x hx
    have h2 : a ^ (i * (orderOf a - 1)) = (a ^ i)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_add]
      have h0 := orderOf_pos a
      have : i * (orderOf a - 1) + i = orderOf a * i := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h0
        rw [hk]; simp; ring
      rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
    rw [h2] at h1; simpa using h1
  have hex : ∃ m, 0 < m ∧ a ^ m ∈ A := ⟨orderOf a, orderOf_pos a, by rw [pow_orderOf_eq_one]; exact A.one_mem⟩
  let m := Nat.find hex
  obtain ⟨hm, hma⟩ : 0 < m ∧ a ^ m ∈ A := Nat.find_spec hex
  have hmin : ∀ k, 0 < k → k < m → a ^ k ∉ A := fun k h1 h2 h => Nat.find_min hex h2 ⟨h1, h⟩
  have uniq : ∀ i j, i < m → j < m → ∀ x ∈ A, ∀ y ∈ A, x * a ^ i = y * a ^ j → i = j ∧ x = y := by
    have le : ∀ i j, i ≤ j → j < m → ∀ x ∈ A, ∀ y ∈ A, x * a ^ i = y * a ^ j → i = j ∧ x = y := by
      intro i j hij hj x hx y hy e
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      have h1 : a ^ k ∈ A := by
        have : a ^ k = y⁻¹ * x := by
          have h2 : x * a ^ i = y * a ^ k * a ^ i := by rw [e, mul_assoc, ← pow_add, add_comm k i]
          rw [mul_left_inj] at h2
          rw [h2]; group
        rw [this]; exact A.mul_mem (A.inv_mem hy) hx
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at e; exact ⟨rfl, e⟩
      · exact absurd h1 (hmin k hk (by omega))
    intro i j hi hj x hx y hy e
    rcases le_total i j with h | h
    · exact le i j h hj x hx y hy e
    · have := le j i h hi y hy x hx e.symm; exact ⟨this.1.symm, this.2.symm⟩
  have AK : A ≤ K := hK ▸ le_sup_left
  have aK : a ∈ K := (hK ▸ le_sup_right : Subgroup.zpowers a ≤ K) (Subgroup.mem_zpowers a)
  have red : ∀ n : ℕ, ∃ x ∈ A, ∃ i < m, a ^ n = x * a ^ i := by
    intro n
    refine ⟨(a ^ m) ^ (n / m), A.pow_mem hma _, n % m, Nat.mod_lt _ hm, ?_⟩
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have form : ∀ k ∈ K, ∃ x ∈ A, ∃ i < m, k = x * a ^ i := by
    intro k hk
    rw [hK, Subgroup.sup_eq_closure] at hk
    induction hk using Subgroup.closure_induction with
    | mem k hk =>
      rcases hk with hk | hk
      · exact ⟨k, hk, 0, hm, by simp⟩
      · obtain ⟨n, rfl⟩ := (mem_powers_iff_mem_zpowers (x := a)).2 hk
        exact red n
    | one => exact ⟨1, A.one_mem, 0, hm, by simp⟩
    | mul p q _ _ hp hq =>
      obtain ⟨x, hx, i, hi, rfl⟩ := hp
      obtain ⟨y, hy, j, hj, rfl⟩ := hq
      obtain ⟨z, hz, k, hk, e⟩ := red (i + j)
      refine ⟨x * (a ^ i * y * (a ^ i)⁻¹) * z, A.mul_mem (A.mul_mem hx (hpow i y hy)) hz, k, hk, ?_⟩
      rw [mul_assoc _ z, ← e, pow_add]; group
    | inv p _ hp =>
      obtain ⟨x, hx, i, hi, rfl⟩ := hp
      have h2 : a ^ (i * (orderOf a - 1)) = (a ^ i)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_add]
        have h0 := orderOf_pos a
        have : i * (orderOf a - 1) + i = orderOf a * i := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h0
          rw [hk]; simp; ring
        rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
      obtain ⟨z, hz, k, hk, e⟩ := red (i * (orderOf a - 1))
      refine ⟨((a ^ i)⁻¹ * x⁻¹ * a ^ i) * z, A.mul_mem (hpow' i _ (A.inv_mem hx)) hz, k, hk, ?_⟩
      rw [mul_assoc _ z, ← e, h2]; group
  -- coordinates of a vertex: coset of `K`, power of `a`, element of `A`
  let rep : Γ → Γ := fun x => ((x : Γ ⧸ K)).out
  have hrep : ∀ x, (rep x)⁻¹ * x ∈ K := fun x => by
    rw [← QuotientGroup.eq]; exact Quotient.out_eq _
  choose α hα ι hι hform using fun x => form _ (hrep x)
  have hrep' : ∀ x y : Γ, (x : Γ ⧸ K) = y → rep x = rep y := fun x y h => by simp only [rep, h]
  have hx : ∀ x, x = rep x * (α x * a ^ ι x) := fun x => by rw [← hform]; group
  have hcard : Nat.card A = Fintype.card A := Nat.card_eq_fintype_card
  let e : A ≃ Fin (Nat.card A) := (Fintype.equivFin A).trans (finCongr hcard.symm)
  have coords : ∀ g : Γ, ∀ x ∈ A, ∀ i < m, ι (rep g * (x * a ^ i)) = i ∧ α (rep g * (x * a ^ i)) = x ∧
      ((rep g * (x * a ^ i) : Γ) : Γ ⧸ K) = g := by
    intro g x hxA i hi
    have h1 : ((rep g * (x * a ^ i) : Γ) : Γ ⧸ K) = g := by
      have h2 : ((rep g : Γ) : Γ ⧸ K) = g := Quotient.out_eq _
      rw [← h2, eq_comm, QuotientGroup.eq]
      simpa using K.mul_mem (AK hxA) (K.pow_mem aK i)
    have h2 := hform (rep g * (x * a ^ i))
    rw [hrep' _ _ h1, inv_mul_cancel_left] at h2
    have := uniq _ _ hi (hι _) x hxA _ (hα _) h2
    exact ⟨this.1.symm, this.2.symm, h1⟩
  have trans : ∀ x y : Γ, ∃ σ : G ≃g G, σ x = y ∧
      ∀ u v : Γ, ((σ u : Γ) : Γ ⧸ K) = (σ v : Γ) ↔ (u : Γ ⧸ K) = v := by
    intro x y
    refine ⟨⟨Equiv.mulLeft (y * x⁻¹), fun {u v} => ?_⟩, by simp, fun u v => ?_⟩
    · rw [hS, hS]; simp [mul_assoc]
    · change ((y * x⁻¹ * u : Γ) : Γ ⧸ K) = ((y * x⁻¹ * v : Γ) : Γ ⧸ K) ↔ _
      rw [QuotientGroup.eq, QuotientGroup.eq]; simp [mul_assoc]
  have inj : ∀ x y : Γ, (x : Γ ⧸ K) = y → ι x = ι y → e ⟨α x, hα x⟩ = e ⟨α y, hα y⟩ → x = y := by
    intro x y h1 h2 h3
    have h3 : α x = α y := congrArg Subtype.val (e.injective h3)
    rw [hx x, hx y, hrep' x y h1, h2, h3]
  have sur : ∀ x : Γ, ∀ i < m, ∀ c, ∃ y : Γ, (y : Γ ⧸ K) = x ∧ ι y = i ∧ e ⟨α y, hα y⟩ = c := by
    intro x i hi c
    obtain ⟨h1, h2, h3⟩ := coords x (e.symm c).1 (e.symm c).2 i hi
    refine ⟨_, h3, h1, ?_⟩
    rw [← e.apply_symm_apply c]; congr 1; exact Subtype.ext (by simpa using h2)
  have clique : ∀ x y : Γ, x ≠ y → (x : Γ ⧸ K) = y → ι x = ι y → G.Adj x y := by
    intro x y hxy h1 h2
    rw [hS]
    refine hA _ ?_ fun h => hxy (inv_mul_eq_one.1 h)
    have : x⁻¹ * y = (a ^ ι x)⁻¹ * ((α x)⁻¹ * α y) * a ^ ι x := by
      conv_lhs => rw [hx x, hx y, hrep' x y h1, h2]
      rw [h2]; group
    rw [this]; exact hpow' _ _ (A.mul_mem (A.inv_mem (hα x)) (hα y))
  have rung : ∀ x y : Γ, (x : Γ ⧸ K) = y → ι y = ι x + 1 → e ⟨α x, hα x⟩ = e ⟨α y, hα y⟩ →
      G.Adj x y := by
    intro x y h1 h2 h3
    have h3 : α x = α y := congrArg Subtype.val (e.injective h3)
    rw [hS]
    have : x⁻¹ * y = a := by
      conv_lhs => rw [hx x, hx y, hrep' x y h1, h2, h3, pow_succ]
      group
    rw [this]; exact ha
  have tot : Nat.card K = Nat.card A * m := by
    have : Nat.card K = Nat.card (A × Fin m) := by
      refine (Nat.card_congr (Equiv.ofBijective
        (fun p : A × Fin m => (⟨p.1.1 * a ^ p.2.1, K.mul_mem (AK p.1.2) (K.pow_mem aK _)⟩ : K)) ⟨?_, ?_⟩)).symm
      · rintro ⟨x, i⟩ ⟨y, j⟩ h
        have := uniq _ _ i.2 j.2 _ x.2 _ y.2 (congrArg Subtype.val h)
        exact Prod.ext (Subtype.ext this.2) (Fin.ext this.1)
      · rintro ⟨k, hk⟩
        obtain ⟨x, hx, i, hi, e⟩ := form k hk
        exact ⟨(⟨x, hx⟩, ⟨i, hi⟩), Subtype.ext e.symm⟩
    rw [this, Nat.card_prod, Nat.card_fin]
  rw [tot] at size size3
  by_cases h4 : 4 ≤ Nat.card A
  · exact stack_four h4 G hG (fun x => (x : Γ ⧸ K)) ι (fun x => e ⟨α x, hα x⟩) hι inj sur clique rung
      trans size
  · have h5 : Nat.card A = 3 := by omega
    have h6 := size3 h5
    have h7 : 12 ≤ m := by rw [h5] at h6; omega
    exact stack_three h5 G hG (fun x => (x : Γ ⧸ K)) ι (fun x => e ⟨α x, hα x⟩) hι inj sur clique rung
      trans h7

end CB
