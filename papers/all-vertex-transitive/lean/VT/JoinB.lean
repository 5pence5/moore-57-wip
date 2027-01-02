import VT.Join

/-!
# The joining system for parts with sides of different sizes

No vertex is removed. The difference of the two levels of a set of nodes is small compared with its cut, and the
joining edges repair it.
-/

open Finset Classical

namespace VT

open UniformPaths

variable {V ι : Type} [Fintype V] [Fintype ι]

/-- The joining edges `S`. Every node has as many more ends on level 0 as it has vertices. -/
structure JoinsB (G : SimpleGraph V) (p : V → Option ι) (c : ι → V → Bool) (F : ι → SimpleGraph V)
    (K : ι × Option V → ℕ) (S : Finset (V × V)) : Prop where
  adj : ∀ e ∈ S, G.Adj e.1 e.2
  nodes : ∀ e ∈ S, nd p c (e.1, false) ≠ nd p c (e.2, true)
  match' : ∀ e ∈ S, ∀ f ∈ S, Meet Prod.fst Prod.snd e f → e = f
  conn : ∀ Y : Finset ι, Y.Nonempty → Y ≠ univ →
    ∃ e ∈ S, ¬ ((∃ i ∈ Y, p e.1 = some i) ↔ ∃ i ∈ Y, p e.2 = some i)
  circ : ∀ z : ι × Bool, #{e ∈ S | nd p c (e.1, false) = some z} + #{v | nd p c (v, true) = some z} =
    #{e ∈ S | nd p c (e.2, true) = some z} + #{v | nd p c (v, false) = some z}
  few : ∀ j, #{e ∈ S | Nb p F j e.1 ∨ Nb p F j e.2} ≤ K j

variable {G H : SimpleGraph V} {p : V → Option ι} {C : ι → V → Prop} {c : ι → V → Bool}
  {F : ι → SimpleGraph V} {r : ℕ} {w st : V → V → ℝ} {θ k g B : ℝ} {κ h : ℕ}

theorem exists_joinsB (hG : G.Connected) (hP : Parts H p C c F r) (hW : Weights G H p w st θ k g B)
    (hR : Robust H κ) (hr : h ≤ r) (hκ : h + 2 ≤ κ) (hr0 : 0 < r)
    (hp : ∀ v, p v ≠ none) [Nonempty V] (μ β : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ θ * r * h / 2) (hμ2 : μ ≤ g)
    (ε : ℝ) (hε : 6 * ε ≤ β * θ * r)
    (hD : ∀ Y, |(#{x | (x, false) ∈ XY p c Y} : ℝ) - #{x | (x, true) ∈ XY p c Y}| ≤ ε * #(Bad p C c Y))
    (hk : 0 ≤ k) (l : ℕ) (hl : 1 ≤ l) (hβ : 0 ≤ β) (hβμ : 98304 * l ≤ β * μ)
    (hβk : 8192 * l * β * k ≤ 1 / 8) (hι : Fintype.card ι ≤ Fintype.card V)
    (hn : 1000 * (Fintype.card V * Real.exp (1 - l)) ≤ 1) (K : ι × Option V → ℕ)
    (hK : ∑ j, Real.exp (65536 * l * β * k * #{v | Nb p F j v} - K j) ≤ 1 / 8) :
    ∃ S, JoinsB G p c F K S := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hv₀ := hp v₀
  obtain ⟨i₀, hi₀⟩ := Option.ne_none_iff_exists'.1 hv₀
  have : Nonempty V := ⟨v₀⟩
  have : Nonempty ι := ⟨i₀⟩
  set n := Fintype.card V with hnV
  let α : V → ι × Bool := fun u => (nd p c (u, false)).getD (i₀, false)
  let γ : V → ι × Bool := fun u => (nd p c (u, true)).getD (i₀, false)
  let π : V → ι := fun u => (p u).getD i₀
  have hα : ∀ u, p u ≠ none → nd p c (u, false) = some (α u) := by
    intro u hu; obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hu; simp [α, nd, hi]
  have hγ : ∀ u, p u ≠ none → nd p c (u, true) = some (γ u) := by
    intro u hu; obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hu; simp [γ, nd, hi]
  have hπ : ∀ u, p u ≠ none → p u = some (π u) := by
    intro u hu; obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hu; simp [π, hi]
  have hα1 : ∀ u, p u ≠ none → (α u).1 = π u := by
    intro u hu; obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hu; simp [α, π, nd, hi]
  have hγ1 : ∀ u, p u ≠ none → (γ u).1 = π u := by
    intro u hu; obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hu; simp [γ, π, nd, hi]
  have mα : ∀ u, p u ≠ none → ∀ Y, ((u, false) ∈ XY p c Y ↔ α u ∈ Y) := by
    intro u hu Y
    simp only [XY, hα u hu, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨z, h1, h2⟩ => by rwa [Option.some_injective _ h2], fun h => ⟨_, h, rfl⟩⟩
  have mγ : ∀ u, p u ≠ none → ∀ Y, ((u, true) ∈ XY p c Y ↔ γ u ∈ Y) := by
    intro u hu Y
    simp only [XY, hγ u hu, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨z, h1, h2⟩ => by rwa [Option.some_injective _ h2], fun h => ⟨_, h, rfl⟩⟩
  -- arcs
  let A := {e : V × V // 0 < w e.1 e.2 ∧ p e.1 ≠ none ∧ p e.2 ≠ none ∧ α e.1 ≠ γ e.2}
  let x : A → V := fun e => e.1.1
  let y : A → V := fun e => e.1.2
  let W : A → ℝ := fun e => w e.1.1 e.1.2
  have hadj : ∀ e : A, G.Adj (x e) (y e) := by
    intro e
    have h1 := e.2.1
    rw [hW.eq] at h1
    by_cases h2 : H.Adj e.1.1 e.1.2
    · exact hW.sub h2
    · exact hW.adj _ _ (by simp only [h2, if_false, add_zero] at h1; exact h1.ne')
  have hxy : ∀ e, x e ≠ y e := fun e => (hadj e).ne
  have Wpos : ∀ e, 0 < W e := fun e => e.2.1
  have W0 : ∀ e, 0 ≤ W e := fun e => (Wpos e).le
  have asum : ∀ (q : V × V → Prop) [DecidablePred q], ∑ e : A with q e.1, W e =
      ∑ e : V × V, if p e.1 ≠ none ∧ p e.2 ≠ none ∧ α e.1 ≠ γ e.2 ∧ q e then w e.1 e.2 else 0 := by
    intro q _
    have h := sum_subtype (univ.filter fun e : V × V =>
      0 < w e.1 e.2 ∧ p e.1 ≠ none ∧ p e.2 ≠ none ∧ α e.1 ≠ γ e.2) (p := fun e : V × V =>
      0 < w e.1 e.2 ∧ p e.1 ≠ none ∧ p e.2 ≠ none ∧ α e.1 ≠ γ e.2) (by simp) (F := inferInstance)
      (f := fun e => if q e then w e.1 e.2 else 0)
    rw [sum_filter]
    refine h.symm.trans ?_
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    have h0 := hW.w0 e.1 e.2
    by_cases h1 : 0 < w e.1 e.2
    · simp only [h1, true_and]; split_ifs <;> first | rfl | (exfalso; tauto)
    · have : w e.1 e.2 = 0 := le_antisymm (not_lt.1 h1) h0
      simp [this]
  have sx : ∀ v, ∑ e : A with x e = v, W e ≤ k := by
    intro v
    rw [asum (fun e => e.1 = v), ← hW.deg v, Fintype.sum_prod_type,
      sum_eq_single_of_mem v (mem_univ v)]
    · refine sum_le_sum fun u _ => ?_
      have := hW.w0 v u
      simp only; split_ifs <;> simp [this]
    · intro u _ hu; exact sum_eq_zero fun z _ => by simp [hu]
  have sy : ∀ v, ∑ e : A with y e = v, W e ≤ k := by
    intro v
    rw [asum (fun e => e.2 = v), ← hW.deg v, Fintype.sum_prod_type_right,
      sum_eq_single_of_mem v (mem_univ v)]
    · refine sum_le_sum fun u _ => ?_
      have := hW.w0 v u
      rw [hW.symm v u] at this ⊢
      simp only; split_ifs <;> simp [this]
    · intro u _ hu; exact sum_eq_zero fun z _ => by simp [hu]
  -- cuts
  let Out : Finset (ι × Bool) → Finset A := fun Y => {e | α (x e) ∈ Y ∧ γ (y e) ∉ Y}
  let In : Finset (ι × Bool) → Finset A := fun Y => {e | α (x e) ∉ Y ∧ γ (y e) ∈ Y}
  let ctt : Finset (ι × Bool) → ℝ := fun Y => ct p w (XY p c Y)
  have outc : ∀ Y, ∑ e ∈ Out Y, W e = cp p w (XY p c Y) := by
    intro Y
    refine (asum (fun e => α e.1 ∈ Y ∧ γ e.2 ∉ Y)).trans (sum_congr rfl fun e _ => ?_)
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩; rw [mα _ h1, mγ _ h2]; exact ⟨h1, h2, h4, h5⟩
    · rintro ⟨h1, h2, h3, h4⟩; rw [mα _ h1] at h3; rw [mγ _ h2] at h4
      exact ⟨h1, h2, fun h => h4 (h ▸ h3), h3, h4⟩
  have inc : ∀ Y, ∑ e ∈ In Y, W e = cm p w (XY p c Y) := by
    intro Y
    refine (asum (fun e => α e.1 ∉ Y ∧ γ e.2 ∈ Y)).trans (sum_congr rfl fun e _ => ?_)
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩; rw [mα _ h1, mγ _ h2]; exact ⟨h1, h2, h4, h5⟩
    · rintro ⟨h1, h2, h3, h4⟩; rw [mα _ h1] at h3; rw [mγ _ h2] at h4
      exact ⟨h1, h2, fun h => h3 (h ▸ h4), h3, h4⟩
  have cwc : ∀ Y, cw (fun e => α (x e)) (fun e => γ (y e)) W Y = ctt Y := by
    intro Y
    have h1 : cw (fun e => α (x e)) (fun e => γ (y e)) W Y = ∑ e ∈ Out Y, W e + ∑ e ∈ In Y, W e := by
      simp only [cw, Out, In, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      by_cases h1 : α (x a) ∈ Y <;> by_cases h2 : γ (y a) ∈ Y <;> simp [h1, h2]
    rw [h1, outc, inc, ← ct_eq]
  have cor := fun Y => cut_or hP hW hR hr hκ Y
  have hμ' : μ ≤ min (θ * r * h / 2) g := le_min hμ1 hμ2
  have big : ∀ Y, ctt Y ≠ 0 → μ ≤ ctt Y := fun Y hY => by
    rcases cor Y with h1 | h1
    · exact hμ'.trans h1
    · exact absurd h1.1 hY
  have zero : ∀ Y, ctt Y = 0 → ∃ Z, Closed (dbl G) Z ∧
      ∀ b : V × Bool, p b.1 ≠ none → (b ∈ XY p c Y ↔ b ∈ Z) := fun Y hY => by
    rcases cor Y with h1 | h1
    · have : ct p w (XY p c Y) = 0 := hY
      linarith
    · exact h1.2
  have ct0 : ∀ Y, 0 ≤ ctt Y := fun Y => sum_nonneg fun e _ => by
    split_ifs
    · exact hW.w0 _ _
    · exact le_rfl
  let lev : Bool → Finset (ι × Bool) → ℕ := fun j Y => #{x | (x, j) ∈ XY p c Y}
  let q : Finset (ι × Bool) → ℕ := fun Y => ((lev false Y : ℤ) - lev true Y).natAbs
  have qr : ∀ Y, (q Y : ℝ) = |(lev false Y : ℝ) - lev true Y| := fun Y => by
    simp only [q, Nat.cast_natAbs]; push_cast; rfl
  have qct : ∀ Y, (q Y : ℝ) ≤ β * (ctt Y / 3) := fun Y => by
    rw [qr]
    refine (hD Y).trans ?_
    have h1 : θ * r * #(Bad p C c Y) / 2 ≤ ctt Y := by
      have := bad_weight hP hW Y (fun _ => True) (fun _ _ _ _ => trivial) (h := #(Bad p C c Y)) (by simp)
      simpa only [ctt, ct, and_true] using this
    have h2 : (0:ℝ) ≤ #(Bad p C c Y) := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right hε h2
    have h4 := mul_le_mul_of_nonneg_left h1 hβ
    change _ ≤ β * ctt Y at h4
    nlinarith
  have hl0' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hβk1 : k * β ≤ 1 := by
    have : 0 ≤ β * k := mul_nonneg hβ hk
    nlinarith
  have dif : ∀ Y, |cp p w (XY p c Y) - cm p w (XY p c Y)| ≤ ctt Y / 3 := fun Y => by
    rw [cut_diff' hp hW Y, abs_mul, abs_of_nonneg hk]
    have h1 := qct Y
    rw [qr] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hk
    have h3 := mul_le_mul_of_nonneg_right hβk1 (by have := ct0 Y; positivity : 0 ≤ ctt Y / 3)
    calc _ ≤ k * (β * (ctt Y / 3)) := h2
      _ ≤ _ := by linarith
  have lowO : ∀ Y, ctt Y / 3 ≤ ∑ e ∈ Out Y, W e := fun Y => by
    have h1 := abs_le.1 (dif Y)
    have h2 : ctt Y = _ := ct_eq (p := p) w (XY p c Y)
    rw [outc]; linarith [h1.1]
  have uppI : ∀ Y, ∑ e ∈ In Y, W e ≤ 2 * (ctt Y / 3) := fun Y => by
    have h1 := abs_le.1 (dif Y)
    have h2 : ctt Y = _ := ct_eq (p := p) w (XY p c Y)
    rw [inc]; linarith [h1.1]
  -- every node has a vertex
  have nodeV : ∀ z : ι × Bool, ∃ b : V × Bool, p b.1 = some z.1 ∧ xor (c z.1 b.1) b.2 = z.2 := by
    rintro ⟨i, ε⟩
    obtain ⟨v, hv⟩ := hP.ne i
    obtain ⟨b, hb⟩ := card_pos.1 (hr0.trans_le (node_large hP hv ε))
    exact ⟨b, (mem_filter.1 hb).2⟩
  have four : #{Y : Finset (ι × Bool) | ctt Y = 0} ≤ 4 := by
    have : #{Y : Finset (ι × Bool) | ctt Y = 0} ≤ #(univ : Finset (Bool × Bool)) := by
      refine card_le_card_of_injOn (fun Y => (decide (α v₀ ∈ Y), decide (γ v₀ ∈ Y))) (by simp) ?_
      intro Y hY Y' hY' hYY
      obtain ⟨Z, c1, a1⟩ := zero Y (by simpa using hY)
      obtain ⟨Z', c2, a2⟩ := zero Y' (by simpa using hY')
      simp only [Prod.mk.injEq, decide_eq_decide] at hYY
      have both : ∀ j, (v₀, j) ∈ Z ↔ (v₀, j) ∈ Z' := by
        intro j; rw [← a1 (v₀, j) hv₀, ← a2 (v₀, j) hv₀]; cases j
        · rw [mα _ hv₀, mα _ hv₀]; exact hYY.1
        · rw [mγ _ hv₀, mγ _ hv₀]; exact hYY.2
      ext z
      obtain ⟨⟨u, i⟩, h1, h2⟩ := nodeV z
      have h3 : p u ≠ none := by simp only at h1; simp [h1]
      have e : ∀ Y : Finset (ι × Bool), (u, i) ∈ XY p c Y ↔ z ∈ Y := fun Y => by
        rw [mem_XY h1, h2]
      rw [← e, ← e, a1 (u, i) h3, a2 (u, i) h3]
      obtain ⟨j, hj⟩ := dbl_lift (hG.preconnected v₀ u) i
      constructor
      · intro k; exact closed_reach c2 ((both j).1 (closed_reach c1 k hj.symm)) hj
      · intro k; exact closed_reach c1 ((both j).2 (closed_reach c2 k hj.symm)) hj
    simpa using this
  -- numbers
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos (α := V)
  have sum0 := cut_sum W W0 μ hμ _ (ι × Bool) (fun a => α (x a)) (fun a => γ (y a)) rfl
    (fun Y => by rw [cwc]; exact or_iff_not_imp_left.2 (big Y)) (by simpa only [cwc] using four)
    (β / 3072) (by positivity)
  simp only [funext cwc] at sum0
  set P := Real.exp (-(β / 3072 * (μ / 4))) with hPdef
  have hp1 : P ≤ Real.exp (1 - l) := by
    rw [hPdef, Real.exp_le_exp]
    have : β / 3072 * (μ / 4) = β * μ / 12288 := by ring
    rw [this]; linarith
  have hp0 : 0 < P := Real.exp_pos _
  have hpow : (1 + P) ^ #{u : ι × Bool | ctt {u} ≠ 0} ≤ 1 + 1 / 100 := by
    have h1 : (1 + P) ^ #{u : ι × Bool | ctt {u} ≠ 0} ≤ (1 + P) ^ (2 * n) := by
      refine pow_le_pow_right₀ (by linarith) ((card_le_univ _).trans ?_)
      rw [Fintype.card_prod, Fintype.card_bool]; omega
    have h2 : (1 + P) ^ (2 * n) ≤ Real.exp ((2 * n : ℕ) * P) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp P]) _
    have h3 : ((2 * n : ℕ) : ℝ) * P ≤ 1 / 500 := by
      push_cast
      have : (n : ℝ) * P ≤ n * Real.exp (1 - l) := by gcongr
      linarith
    have h4 : Real.exp ((2 * n : ℕ) * P) ≤ Real.exp (1 / 500) := Real.exp_le_exp.2 h3
    have h5 : Real.exp (1 / 500) ≤ 1 + 1 / 100 := by
      have := Real.exp_bound' (x := 1 / 500) (by norm_num) (by norm_num) (n := 2) (by norm_num)
      refine this.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact h1.trans (h2.trans (h4.trans h5))
  let T := {Y : Finset (ι × Bool) // ctt Y ≠ 0}
  have hsum : ∑ Y : T, Real.exp (-(β * (ctt Y.1 / 3) / 1024)) ≤ 1 / 4 := by
    have e : ∑ Y : T, Real.exp (-(β * (ctt Y.1 / 3) / 1024)) =
        ∑ Y with ctt Y ≠ 0, Real.exp (-(β / 3072 * ctt Y)) := by
      rw [sum_subtype ({Y | ctt Y ≠ 0} : Finset (Finset (ι × Bool))) (p := fun Y => ctt Y ≠ 0) (by simp)]
      refine sum_congr rfl fun Y _ => ?_
      congr 1; ring
    rw [e]; refine sum0.trans ?_
    linarith
  have small : (n : ℝ) * Real.exp (1 - l) ≤ 1 / 8 := by linarith
  obtain ⟨S₁, S₂, ro, ra, rb, rc, rd⟩ := choose_random' x y hxy (Nb p F) W W0 k hk sx sy
    (fun Y : T => Out Y.1) (fun Y : T => In Y.1) (fun Y => ctt Y.1 / 3) (fun Y => lowO Y.1)
    (fun Y => uppI Y.1) l hl β hβ (fun Y => q Y.1) (fun Y => qct Y.1) hβk small K (by convert hK) (fun Y => by
      have h1 := mul_le_mul_of_nonneg_left (big Y.1 Y.2) hβ
      linarith) hsum
  -- the connecting arcs
  let S₁' : Finset A := {a ∈ S₁ | ro (x a) = 0 ∧ ro (y a) = 1}
  let S₂' : Finset A := {a ∈ S₂ | ro (x a) = 2 ∧ ro (y a) = 3}
  obtain ⟨T₁, hT₁, T₁m, T₁c⟩ := connect x y π S₁' l (fun u => by
      refine le_trans (card_le_card ?_) ((Nat.le_add_right _ _).trans (ra u))
      exact filter_subset_filter _ (filter_subset _ _)) (by
    intro Y hY hYu
    let Y' : Finset (ι × Bool) := {z | z.1 ∈ Y}
    have hYc : ctt Y' ≠ 0 := by
      intro h0
      obtain ⟨Z, c1, a1⟩ := zero Y' h0
      obtain ⟨q, hq⟩ := hY
      apply hYu
      rw [eq_univ_iff_forall]
      intro q'
      obtain ⟨⟨u, i⟩, h1, -⟩ := nodeV (q, false)
      obtain ⟨⟨u', i'⟩, h1', -⟩ := nodeV (q', false)
      simp only at h1 h1'
      obtain ⟨j, hj⟩ := dbl_lift' (hG.preconnected u u') i
      have h2 : (u, i) ∈ XY p c Y' := (mem_XY (b := (u, i)) h1).2 (by simp [Y', hq])
      have h3 := closed_reach c1 ((a1 (u, i) (by simp [h1])).1 h2) hj
      have h4 := (mem_XY (b := (u', j)) h1').1 ((a1 (u', j) (by simp [h1'])).2 h3)
      simpa [Y'] using h4
    refine (rc ⟨Y', hYc⟩).trans_le (card_le_card fun a ha => ?_)
    simp only [Out, Y', mem_filter, mem_univ, true_and] at ha
    rw [hα1 _ a.2.2.1, hγ1 _ a.2.2.2.1] at ha
    exact mem_filter.2 ⟨mem_filter.2 ⟨ha.1, ha.2.2⟩, ha.2.1⟩)
  -- balance
  let α' : V → Option (ι × Bool) := fun u => nd p c (u, false)
  let γ' : V → Option (ι × Bool) := fun u => nd p c (u, true)
  have ea : ∀ e : A, α' (x e) = some (α (x e)) := fun e => hα _ e.2.2.1
  have eg : ∀ e : A, γ' (y e) = some (γ (y e)) := fun e => hγ _ e.2.2.2.1
  let din : Option (ι × Bool) → ℕ := fun z => #{e ∈ T₁ | γ' (y e) = z} + #{v | α' v = z}
  let dout : Option (ι × Bool) → ℕ := fun z => #{e ∈ T₁ | α' (x e) = z} + #{v | γ' v = z}
  let al : V × Bool → Option (ι × Bool) := fun u => if u.2 then γ' u.1 else α' u.1
  let ga : V × Bool → Option (ι × Bool) := fun u => if u.2 then α' u.1 else γ' u.1
  have sumfib : ∀ {X : Type} (s : Finset X) (f : X → Option (ι × Bool)) (Y : Finset (Option (ι × Bool))),
      ∑ z ∈ Y, #{a ∈ s | f a = z} = #{a ∈ s | f a ∈ Y} := by
    intro X s f Y
    rw [card_eq_sum_card_fiberwise (s := {a ∈ s | f a ∈ Y}) (f := f) (t := Y)
      (fun v hv => by simp at hv; exact hv.2)]
    refine sum_congr rfl fun z hz => ?_
    rw [filter_filter]; congr 1; ext v
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1, h.2 ▸ hz, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  obtain ⟨M, hM, Mx, My, Mz⟩ := balance (fun e => (x e, false)) (fun e => (y e, false)) al ga S₂' (fun e _ => by
      simp only [al, ga, Bool.false_eq_true, if_false]; rw [ea, eg]; exact fun h => e.2.2.2.2 (Option.some_injective _ h)) l hl
    (fun u => by
      have h0 : ∀ a ∈ S₂', (x a, false) = u → a ∈ ({a ∈ S₂ | x a = u.1 ∨ y a = u.1} : Finset A) :=
        fun a h1 h2 => mem_filter.2 ⟨(mem_filter.1 h1).1, Or.inl (congrArg Prod.fst h2)⟩
      refine le_trans ?_ ((Nat.le_add_left _ _).trans (ra u.1))
      convert card_le_card (s := {a ∈ S₂' | (x a, false) = u}) fun a ha =>
        h0 a (mem_filter.1 ha).1 (mem_filter.1 ha).2)
    (fun u => by
      have h0 : ∀ a ∈ S₂', (y a, false) = u → a ∈ ({a ∈ S₂ | x a = u.1 ∨ y a = u.1} : Finset A) :=
        fun a h1 h2 => mem_filter.2 ⟨(mem_filter.1 h1).1, Or.inr (congrArg Prod.fst h2)⟩
      refine le_trans ?_ ((Nat.le_add_left _ _).trans (ra u.1))
      convert card_le_card (s := {a ∈ S₂' | (y a, false) = u}) fun a ha =>
        h0 a (mem_filter.1 ha).1 (mem_filter.1 ha).2)
    (by
      intro z
      have e : ∀ f g : V → Option (ι × Bool), #{u : V × Bool | (if u.2 then g u.1 else f u.1) = z} =
          #{v | f v = z} + #{v | g v = z} := by
        intro f g
        simp only [card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
        rw [sum_add_distrib, add_comm]
      simp only [al, ga, e]; exact add_comm _ _) din dout (by
      simp only [din, dout, sum_add_distrib, sumfib]; simp) (by
    intro Y
    simp only [din, dout, sum_add_distrib, sumfib, al, ga, Bool.false_eq_true, if_false]
    let Y₀ : Finset (ι × Bool) := {z | some z ∈ Y}
    have mY : ∀ z, some z ∈ Y ↔ z ∈ Y₀ := fun z => by simp [Y₀]
    have h1 : #{e ∈ T₁ | γ' (y e) ∈ Y} ≤ #{a ∈ S₁ | a ∈ In Y₀} + #{e ∈ T₁ | α' (x e) ∈ Y} := by
      refine (card_le_card fun e ha => ?_).trans (card_union_le _ _)
      obtain ⟨h1, h2⟩ := mem_filter.1 ha
      by_cases h3 : α' (x e) ∈ Y
      · exact mem_union_right _ (mem_filter.2 ⟨h1, h3⟩)
      · rw [ea, mY] at h3; rw [eg, mY] at h2
        exact mem_union_left _ (mem_filter.2 ⟨(mem_filter.1 (hT₁ h1)).1,
          mem_filter.2 ⟨mem_univ _, h3, h2⟩⟩)
    have h1' : #{v | α' v ∈ Y} ≤ q Y₀ + #{v | γ' v ∈ Y} := by
      have e1 : #{v | α' v ∈ Y} = lev false Y₀ := by
        simp only [lev, α']; congr 1; ext v
        simp only [mem_filter, mem_univ, true_and]
        rw [hα v (hp v), mY, mα v (hp v)]
      have e2 : #{v | γ' v ∈ Y} = lev true Y₀ := by
        simp only [lev, γ']; congr 1; ext v
        simp only [mem_filter, mem_univ, true_and]
        rw [hγ v (hp v), mY, mγ v (hp v)]
      rw [e1, e2]; simp only [q]; omega
    have h2 : l * (#{a ∈ S₁ | a ∈ In Y₀} + q Y₀) ≤
        #{e ∈ S₂' | α' (x e) ∈ Y ∧ γ' (y e) ∉ Y} := by
      by_cases hY : ctt Y₀ = 0
      · have h5 : ({a ∈ S₁ | a ∈ In Y₀} : Finset A) = ∅ := by
          rw [filter_eq_empty_iff]
          intro a _ ha
          have h3 : ∑ e ∈ In Y₀, W e = 0 := le_antisymm (by
            have := uppI Y₀; rw [hY] at this; linarith) (sum_nonneg fun e _ => W0 e)
          have := (sum_eq_zero_iff_of_nonneg fun a _ => W0 a).1 h3 a ha
          exact (Wpos a).ne' this
        have h6 : q Y₀ = 0 := by
          have := qct Y₀
          rw [hY] at this
          exact_mod_cast le_antisymm (this.trans (by simp)) (Nat.cast_nonneg _)
        rw [h5, h6]; simp
      · refine le_trans (by convert rd ⟨Y₀, hY⟩) (card_le_card (s := {a ∈ S₂ | a ∈ Out Y₀ ∧ ro (x a) = 2 ∧ ro (y a) = 3}) fun a ha => ?_)
        simp only [Out, mem_filter, mem_univ, true_and] at ha
        refine mem_filter.2 ⟨mem_filter.2 ⟨ha.1, ha.2.2⟩, ?_⟩
        rw [ea, eg, mY, mY]; exact ha.2.1
    have h3 := Nat.mul_le_mul_left l (Nat.add_le_add h1 h1')
    refine h3.trans ?_
    calc _ = l * (#{a ∈ S₁ | a ∈ In Y₀} + q Y₀) +
          l * (#{e ∈ T₁ | α' (x e) ∈ Y} + #{v | γ' v ∈ Y}) := by ring
      _ ≤ _ := (Nat.add_le_add_right h2 _).trans (le_of_eq (by congr)))
  have rT : ∀ a ∈ T₁, ro (x a) = 0 ∧ ro (y a) = 1 := fun a ha => (mem_filter.1 (hT₁ ha)).2
  have rM : ∀ a ∈ M, ro (x a) = 2 ∧ ro (y a) = 3 := fun a ha => (mem_filter.1 (hM ha)).2
  have hTM : Disjoint T₁ M := by
    rw [disjoint_left]; intro a h1 h2
    have := (rT a h1).1.symm.trans (rM a h2).1
    exact absurd this (by decide)
  let Fi := T₁ ∪ M
  have FS : ∀ e ∈ Fi, e ∈ S₁ ∪ S₂ := by
    intro e he
    rcases mem_union.1 he with he | he
    · exact mem_union_left _ (mem_filter.1 (hT₁ he)).1
    · exact mem_union_right _ (mem_filter.1 (hM he)).1
  have cntF : ∀ (P : V × V → Prop) [DecidablePred P],
      #{e ∈ Fi.map ⟨Subtype.val, Subtype.val_injective⟩ | P e} = #{a ∈ Fi | P a.1} := by
    intro P _
    rw [filter_map, card_map]; rfl
  have cntF' : ∀ (P : A → Prop) [DecidablePred P], #{a ∈ Fi | P a} = #{a ∈ T₁ | P a} + #{a ∈ M | P a} := by
    intro P _
    simp only [Fi]
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hTM)]
  have memF : ∀ e, e ∈ Fi.map ⟨Subtype.val, Subtype.val_injective⟩ → ∃ a ∈ Fi, a.1 = e := by
    intro e he; obtain ⟨a, h1, h2⟩ := mem_map.1 he; exact ⟨a, h1, h2⟩
  refine ⟨Fi.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨e, h1, rfl⟩ := memF e he; exact hadj e
  · intro e he; obtain ⟨e, h1, rfl⟩ := memF e he
    have h2 := ea e
    have h3 := eg e
    simp only [α', γ', x, y] at h2 h3
    rw [h2, h3]; exact fun h => e.2.2.2.2 (Option.some_injective _ h)
  · intro e' he' f' hf' hm
    obtain ⟨e, he, rfl⟩ := memF e' he'
    obtain ⟨f, hf, rfl⟩ := memF f' hf'
    congr 1
    change x e = x f ∨ x e = y f ∨ y e = x f ∨ y e = y f at hm
    have q1 : ∀ e ∈ T₁, ∀ f ∈ M, ¬ (x e = x f ∨ x e = y f ∨ y e = x f ∨ y e = y f) := by
      intro e he f hf h
      have h1 := rT e he
      have h2 := rM f hf
      rcases h with h | h | h | h <;> rw [h] at h1 <;> simp [h2] at h1
    rcases mem_union.1 he with he | he <;> rcases mem_union.1 hf with hf | hf
    · exact T₁m e he f hf hm
    · exact absurd hm (q1 e he f hf)
    · refine absurd ?_ (q1 f hf e he)
      rcases hm with h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inr h.symm))
    · have h1 := rM e he
      have h2 := rM f hf
      rcases hm with h | h | h | h
      · exact Mx e he f hf (Prod.ext h rfl)
      · rw [h] at h1; simp [h2] at h1
      · rw [h] at h1; simp [h2] at h1
      · exact My e he f hf (Prod.ext h rfl)
  · intro Y hY hYu
    obtain ⟨e, he, h1⟩ := T₁c Y hY hYu
    refine ⟨e.1, mem_map.2 ⟨e, mem_union_left _ he, rfl⟩, fun h2 => h1 ?_⟩
    have q : ∀ u, p u ≠ none → ((∃ i ∈ Y, p u = some i) ↔ π u ∈ Y) := by
      intro u hu
      rw [hπ u hu]
      constructor
      · rintro ⟨i, h1, h2⟩; rwa [Option.some_injective _ h2]
      · intro h; exact ⟨_, h, rfl⟩
    rwa [q _ e.2.2.1, q _ e.2.2.2.1] at h2
  · intro z
    have h1 := Mz (some z)
    simp only [din, dout, al, ga, Bool.false_eq_true, if_false] at h1
    rw [cntF (fun e => nd p c (e.1, false) = some z), cntF (fun e => nd p c (e.2, true) = some z),
      cntF', cntF']
    simp only [α', γ', x, y] at h1
    omega
  · intro j
    rw [cntF (fun e => Nb p F j e.1 ∨ Nb p F j e.2), cntF']
    refine le_trans (Nat.add_le_add (card_le_card ?_) (card_le_card ?_)) (rb j)
    · exact filter_subset_filter _ (hT₁.trans (filter_subset _ _))
    · exact filter_subset_filter _ (hM.trans (filter_subset _ _))

end VT
