import UniformPaths.Double

/-!
# Connecting edges that are balanced in every piece

In a connected graph `G` with a vertex-transitive group that preserves `H`, there are edges of `G`,
no two with a common vertex and few at each piece of `H`, that connect the pieces and form a
circulation on the nodes of the double cover.
-/

open Finset Classical

namespace UniformPaths

section arcs

variable {V : Type} [Fintype V] (s : ℕ) (O : ℕ → SimpleGraph (V × Bool))

/-- The arcs: edges of the double cover, from level `false` to level `true`. -/
abbrev Arc := {a : Fin s × V × V // (O a.1).Adj (a.2.1, false) (a.2.2, true)}

variable {s O}

lemma arc_sum (φ : Fin s → V → V → ℝ) : ∑ a : Arc s O, φ a.1.1 a.1.2.1 a.1.2.2 =
    ∑ i : Fin s, ∑ x, ∑ y, if (O i).Adj (x, false) (y, true) then φ i x y else 0 := by
  have h := sum_subtype (univ.filter fun a : Fin s × V × V =>
    (O a.1).Adj (a.2.1, false) (a.2.2, true)) (p := fun a : Fin s × V × V =>
    (O a.1).Adj (a.2.1, false) (a.2.2, true)) (by simp) (F := inferInstance) (f := fun a => φ a.1 a.2.1 a.2.2)
  rw [← h, sum_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => Fintype.sum_prod_type _

/-- Half of the edges that leave a union of nodes, counted twice by `bd`. -/
lemma bd_arcs (i : ℕ) (hlev : ∀ a b, (O i).Adj a b → a.2 ≠ b.2) (X : Finset (V × Bool)) :
    bd (O i) X ≤ 2 * #{e : V × V | (O i).Adj (e.1, false) (e.2, true) ∧
      ¬((e.1, false) ∈ X ↔ (e.2, true) ∈ X)} := by
  unfold bd
  refine card_le_mul_card_image_of_maps_to (f := fun e : (V × Bool) × V × Bool =>
    if e.1.2 = false then (e.1.1, e.2.1) else (e.2.1, e.1.1)) ?_ 2 ?_
  · rintro ⟨⟨x, i'⟩, ⟨y, j⟩⟩ h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    have := hlev _ _ h.1
    cases i' <;> cases j <;> simp at this ⊢
    · exact h
    · exact ⟨h.1.symm, fun k => h.2 k.symm⟩
  · rintro ⟨x, y⟩ -
    refine le_trans (card_le_card (t := {((x, false), (y, true)), ((y, true), (x, false))}) ?_)
      card_le_two
    rintro ⟨⟨x', i'⟩, ⟨y', j⟩⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    have := hlev _ _ h.1.1
    cases i' <;> cases j <;> simp at this h ⊢
    · exact ⟨h.2.1, h.2.2⟩
    · exact ⟨h.2.2, h.2.1⟩

end arcs

/-- **Balanced connecting edges.** -/
theorem balanced_edges {V : Type} [Fintype V] (G H : SimpleGraph V) (hG : G.Connected)
    (trans : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y) (d : ℕ) (hd : 0 < d)
    (hreg : ∀ x, #{y | H.Adj x y} = d) (h : ℕ) (hh0 : 0 < h)
    (hp : ∀ x, #{y | H.Reachable x y} = h) (l K : ℕ) (hl : 1 ≤ l)
    (hn : 1000 * (Fintype.card V * Real.exp (1 - l)) ≤ 1)
    (hbig : ∀ s, 2 ^ s ≤ 2 * Fintype.card V → 2 ^ 29 * l ^ 2 * s ≤ h ∧ 2 ^ 29 * l ^ 2 * s + l ≤ K) :
    ∃ (E : Type) (_ : Fintype E) (x y : E → V), (∀ e, G.Adj (x e) (y e)) ∧
      (∀ e f, x e = x f → e = f) ∧ (∀ e f, y e = y f → e = f) ∧ (∀ e f, x e ≠ y f) ∧
      (∀ z, #{e | (dbl H).connectedComponentMk (x e, false) = z} =
        #{e | (dbl H).connectedComponentMk (y e, true) = z}) ∧
      (∀ Y : Finset H.ConnectedComponent, Y.Nonempty → Y ≠ univ → ∃ e,
        ¬ (H.connectedComponentMk (x e) ∈ Y ↔ H.connectedComponentMk (y e) ∈ Y)) ∧
      ∀ p, #{e | H.connectedComponentMk (x e) = p ∨ H.connectedComponentMk (y e) = p} ≤ K := by
  have hne : Nonempty V := hG.nonempty
  set n := Fintype.card V with hnV
  obtain ⟨s, O, v, hs, hO, hcut⟩ := stages' (G := dbl G) (H := dbl H) (dbl_trans trans) h
    (dbl_large fun x => (hp x).ge)
  have hs' : 2 ^ s ≤ 2 * n := by
    refine hs.trans (le_of_eq ?_); rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
  obtain ⟨hb1, hb2⟩ := hbig s hs'
  let A := Arc s O
  let x : A → V := fun a => a.1.2.1
  let y : A → V := fun a => a.1.2.2
  let Z := (dbl H).ConnectedComponent
  let α : V → Z := fun u => (dbl H).connectedComponentMk (u, false)
  let β : V → Z := fun u => (dbl H).connectedComponentMk (u, true)
  let π : V → H.ConnectedComponent := H.connectedComponentMk
  have hadj : ∀ a : A, G.Adj (x a) (y a) := fun a => ((hO _ a.1.1.2).1 a.2).1
  have hxy : ∀ a : A, x a ≠ y a := fun a => (hadj a).ne
  have hne' : ∀ a : A, α (x a) ≠ β (y a) := fun a h =>
    (hO _ a.1.1.2).2.2.2 _ _ a.2 (SimpleGraph.ConnectedComponent.eq.1 h)
  have hlev : ∀ i < s, ∀ a b, (O i).Adj a b → a.2 ≠ b.2 := fun i hi a b hab => ((hO i hi).1 hab).2
  have lev := levels hd hreg
  let w : A → ℝ := fun a => 1 / v a.1.1
  have hv : ∀ i : Fin s, (0 : ℝ) < v i := fun i => by exact_mod_cast (hO i i.2).2.2.1
  have hw : ∀ a, 0 ≤ w a := fun a => by have := hv a.1.1; positivity
  have hw' : ∀ a, 0 < w a := fun a => by have := hv a.1.1; positivity
  -- degrees
  have deg1 : ∀ (i : Fin s) u, #{z | (O i).Adj (u, false) (z, true)} = v i := by
    intro i u
    rw [← (hO i i.2).2.1 (u, false)]
    refine card_bij (fun z _ => (z, true)) (fun z hz => by simpa using hz)
      (fun _ _ _ _ h => congrArg Prod.fst h) ?_
    rintro ⟨z, j⟩ hz
    have hz' := (mem_filter.1 hz).2
    have := hlev i i.2 _ _ hz'
    cases j
    · simp at this
    · exact ⟨z, by simpa using hz', rfl⟩
  have deg2 : ∀ (i : Fin s) u, #{z | (O i).Adj (z, false) (u, true)} = v i := by
    intro i u
    rw [← (hO i i.2).2.1 (u, true)]
    refine card_bij (fun z _ => (z, false)) (fun z hz => by simpa using ((mem_filter.1 hz).2).symm)
      (fun _ _ _ _ h => congrArg Prod.fst h) ?_
    rintro ⟨z, j⟩ hz
    have hz' := (mem_filter.1 hz).2
    have := hlev i i.2 _ _ hz'
    cases j
    · exact ⟨z, by simpa using hz'.symm, rfl⟩
    · simp at this
  have sumx : ∀ (P : V → Prop) [DecidablePred P], ∑ a with P (x a), w a = s * #{u | P u} := by
    intro P _
    rw [sum_filter]
    have := arc_sum (s := s) (O := O) (fun i u _ => if P u then 1 / (v i : ℝ) else 0)
    refine this.trans ?_
    have e : ∀ i : Fin s, ∑ u, ∑ z, (if (O i).Adj (u, false) (z, true) then
        (if P u then 1 / (v i : ℝ) else 0) else 0) = #{u | P u} := by
      intro i
      have : ∀ u, ∑ z, (if (O i).Adj (u, false) (z, true) then
          (if P u then 1 / (v i : ℝ) else 0) else 0) = if P u then 1 else 0 := by
        intro u
        rw [← sum_filter, sum_const, deg1, nsmul_eq_mul]
        have := (hv i).ne'
        split_ifs <;> simp [this]
      rw [sum_congr rfl fun u _ => this u]; simp
    rw [sum_congr rfl fun i _ => e i]; simp
  have sumy : ∀ (P : V → Prop) [DecidablePred P], ∑ a with P (y a), w a = s * #{u | P u} := by
    intro P _
    rw [sum_filter]
    have := arc_sum (s := s) (O := O) (fun i _ u => if P u then 1 / (v i : ℝ) else 0)
    refine this.trans ?_
    have e : ∀ i : Fin s, ∑ z, ∑ u, (if (O i).Adj (z, false) (u, true) then
        (if P u then 1 / (v i : ℝ) else 0) else 0) = #{u | P u} := by
      intro i
      rw [sum_comm]
      have : ∀ u, ∑ z, (if (O i).Adj (z, false) (u, true) then
          (if P u then 1 / (v i : ℝ) else 0) else 0) = if P u then 1 else 0 := by
        intro u
        rw [← sum_filter, sum_const, deg2, nsmul_eq_mul]
        have := (hv i).ne'
        split_ifs <;> simp [this]
      rw [sum_congr rfl fun u _ => this u]; simp
    rw [sum_congr rfl fun i _ => e i]; simp
  -- cuts
  let Out : Finset Z → Finset A := fun Y => {a | α (x a) ∈ Y ∧ β (y a) ∉ Y}
  let In : Finset Z → Finset A := fun Y => {a | β (y a) ∈ Y ∧ α (x a) ∉ Y}
  let W : Finset Z → ℝ := cw (fun a => α (x a)) (fun a => β (y a)) w
  have levY : ∀ Y : Finset Z, #{u | α u ∈ Y} = #{u | β u ∈ Y} := by
    intro Y
    have : ∀ γ : V → Z, #{v | γ v ∈ Y} = ∑ z ∈ Y, #{v | γ v = z} := by
      intro γ
      rw [card_eq_sum_card_fiberwise (f := γ) (t := Y) (fun v hv => by simpa using hv)]
      refine sum_congr rfl fun z hz => ?_
      rw [filter_filter]; congr 1; ext v
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hz, h⟩⟩
    rw [this, this]; exact sum_congr rfl fun z _ => lev z
  have inout : ∀ Y, ∑ a ∈ In Y, w a = ∑ a ∈ Out Y, w a := by
    intro Y
    have h1 := sumx (fun u => α u ∈ Y)
    have h2 := sumy (fun u => β u ∈ Y)
    have h3 := h1.trans ((congrArg (fun m : ℕ => (s : ℝ) * m) (levY Y)).trans h2.symm)
    simp only [Out, In, sum_filter] at h3 ⊢
    have e : ∀ a : A, (if β (y a) ∈ Y ∧ α (x a) ∉ Y then w a else 0) +
        (if α (x a) ∈ Y then w a else 0) = (if α (x a) ∈ Y ∧ β (y a) ∉ Y then w a else 0) +
        if β (y a) ∈ Y then w a else 0 := by
      intro a
      by_cases h1 : α (x a) ∈ Y <;> by_cases h2 : β (y a) ∈ Y <;> simp [h1, h2]
    have := sum_congr (rfl : (univ : Finset A) = univ) fun a _ => e a
    rw [sum_add_distrib, sum_add_distrib] at this
    linarith
  have W2 : ∀ Y, W Y = 2 * ∑ a ∈ Out Y, w a := by
    intro Y
    have h1 := inout Y
    have : W Y = ∑ a ∈ Out Y, w a + ∑ a ∈ In Y, w a := by
      simp only [W, cw, Out, In, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      by_cases h1 : α (x a) ∈ Y <;> by_cases h2 : β (y a) ∈ Y <;> simp [h1, h2]
    rw [this, h1]; ring
  let XX : Finset Z → Finset (V × Bool) := fun Y => {b | (dbl H).connectedComponentMk b ∈ Y}
  have XXc : ∀ Y, Closed (dbl H) (XX Y) := by
    intro Y a ha b hab
    simp only [XX, mem_filter, mem_univ, true_and] at ha ⊢
    rwa [← SimpleGraph.ConnectedComponent.eq.2 hab.reachable]
  have open' : ∀ Y, ¬ Closed (dbl G) (XX Y) → (h : ℝ) ≤ W Y := by
    intro Y hY
    obtain ⟨i, hi, hbd⟩ := hcut (XX Y) (XXc Y) hY
    have h1 := hbd.trans (bd_arcs i (hlev i hi) (XX Y))
    set N := #{e : V × V | (O i).Adj (e.1, false) (e.2, true) ∧
      ¬((e.1, false) ∈ XX Y ↔ (e.2, true) ∈ XX Y)} with hN
    have h2 : h * v i ≤ N := by nlinarith
    have hvi := hv ⟨i, hi⟩
    have h3 : (N : ℝ) / v i ≤ W Y := by
      have := arc_sum (s := s) (O := O) (fun j u z => if (α u ∈ Y ↔ β z ∈ Y) then 0 else 1 / (v j : ℝ))
      have e : W Y = _ := this
      rw [e]
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j : Fin s => ∑ u, ∑ z,
        if (O j).Adj (u, false) (z, true) then (if (α u ∈ Y ↔ β z ∈ Y) then 0 else
          1 / (v j : ℝ)) else 0) (fun j _ => sum_nonneg fun u _ => sum_nonneg fun z _ => by
            have := hv j; split_ifs <;> positivity) (mem_univ (⟨i, hi⟩ : Fin s)))
      rw [hN, card_filter, Nat.cast_sum, sum_div, Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ => sum_congr rfl fun z _ => ?_
      simp only [XX, mem_filter, mem_univ, true_and, α, β]
      by_cases k1 : (O i).Adj (u, false) (z, true) <;>
        by_cases k2 : ((dbl H).connectedComponentMk (u, false) ∈ Y ↔
          (dbl H).connectedComponentMk (z, true) ∈ Y) <;> simp [k1, k2]
    refine le_trans ?_ h3
    rw [le_div_iff₀ hvi]; exact_mod_cast h2
  have closed' : ∀ Y, Closed (dbl G) (XX Y) → W Y = 0 := by
    intro Y hY
    refine sum_eq_zero fun a _ => ?_
    have e := (hO _ a.1.1.2).1 a.2
    have : α (x a) ∈ Y ↔ β (y a) ∈ Y := by
      have k1 : ∀ b, b ∈ XX Y ↔ (dbl H).connectedComponentMk b ∈ Y := fun b => by simp [XX]
      constructor
      · intro k; exact (k1 _).1 (hY _ ((k1 _).2 k) _ e)
      · intro k; exact (k1 _).1 (hY _ ((k1 _).2 k) _ e.symm)
    rw [ite_eq_left this]
  have hκ : ∀ Y, W Y = 0 ∨ (h : ℝ) ≤ W Y := fun Y => by
    by_cases hY : Closed (dbl G) (XX Y)
    · exact Or.inl (closed' Y hY)
    · exact Or.inr (open' Y hY)
  have hh0' : (0 : ℝ) < h := by exact_mod_cast hh0
  have four : #{Y | W Y = 0} ≤ 4 := by
    obtain ⟨v₀⟩ := hne
    have : #{Y | W Y = 0} ≤ #(univ : Finset (Bool × Bool)) := by
      refine card_le_card_of_injOn (fun Y => (decide (α v₀ ∈ Y), decide (β v₀ ∈ Y))) (by simp) ?_
      intro Y hY Y' hY' hYY
      have cl : ∀ Y, W Y = 0 → Closed (dbl G) (XX Y) := fun Y h0 => by
        by_contra hc
        have := open' Y hc; rw [h0] at this; linarith
      have c1 := cl Y (by simpa using hY)
      have c2 := cl Y' (by simpa using hY')
      simp only [Prod.mk.injEq, decide_eq_decide] at hYY
      have mem : ∀ Y b, b ∈ XX Y ↔ (dbl H).connectedComponentMk b ∈ Y := fun Y b => by simp [XX]
      have both : ∀ j, (v₀, j) ∈ XX Y ↔ (v₀, j) ∈ XX Y' := by
        intro j; rw [mem, mem]; cases j
        · exact hYY.1
        · exact hYY.2
      ext z
      obtain ⟨⟨u, i⟩, rfl⟩ := z.exists_rep
      obtain ⟨j, hj⟩ := dbl_lift (hG.preconnected v₀ u) i
      change (dbl H).connectedComponentMk (u, i) ∈ Y ↔ (dbl H).connectedComponentMk (u, i) ∈ Y'
      rw [← mem, ← mem]
      constructor
      · intro k; exact closed_reach c2 ((both j).1 (closed_reach c1 k hj.symm)) hj
      · intro k; exact closed_reach c1 ((both j).2 (closed_reach c2 k hj.symm)) hj
    simpa using this
  -- numbers
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set b : ℝ := 32768 * l / h with hb
  have hb0 : 0 ≤ b := by positivity
  have hbh : b * h = 32768 * l := by rw [hb]; field_simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos (α := V)
  have sum0 := cut_sum w hw h hh0' _ Z (fun a => α (x a)) (fun a => β (y a)) rfl hκ four
    (b / 2048) (by positivity)
  set p := Real.exp (-(b / 2048 * (h / 4))) with hpdef
  have hp1 : p ≤ Real.exp (1 - l) := by
    rw [hpdef, Real.exp_le_exp]
    have : b / 2048 * (h / 4) = b * h / 8192 := by ring
    rw [this, hbh]; linarith
  have hp0 : 0 < p := Real.exp_pos _
  have hcardZ : Fintype.card Z ≤ 2 * n := by
    have := Fintype.card_le_of_surjective (dbl H).connectedComponentMk
      (fun z => z.exists_rep)
    rwa [Fintype.card_prod, Fintype.card_bool, mul_comm] at this
  have hpow : (1 + p) ^ #{u | W {u} ≠ 0} ≤ 1 + 1 / 100 := by
    have h1 : (1 + p) ^ #{u | W {u} ≠ 0} ≤ (1 + p) ^ (2 * n) :=
      pow_le_pow_right₀ (by linarith) ((card_le_univ _).trans hcardZ)
    have h2 : (1 + p) ^ (2 * n) ≤ Real.exp ((2 * n : ℕ) * p) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp p]) _
    have h3 : ((2 * n : ℕ) : ℝ) * p ≤ 1 / 500 := by
      push_cast
      have : (n : ℝ) * p ≤ n * Real.exp (1 - l) := by gcongr
      linarith
    have h4 : Real.exp ((2 * n : ℕ) * p) ≤ Real.exp (1 / 500) := Real.exp_le_exp.2 h3
    have h5 : Real.exp (1 / 500) ≤ 1 + 1 / 100 := by
      have := Real.exp_bound' (x := 1 / 500) (by norm_num) (by norm_num) (n := 2) (by norm_num)
      refine this.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact h1.trans (h2.trans (h4.trans h5))
  let T := {Y : Finset Z // W Y ≠ 0}
  let c : Finset Z → ℝ := fun Y => ∑ a ∈ Out Y, w a
  have hc2 : ∀ Y : T, (h : ℝ) / 2 ≤ c Y.1 := fun Y => by
    have h1 := (hκ Y.1).resolve_left Y.2
    rw [W2] at h1; simp only [c]; linarith
  have hsum : ∑ Y : T, Real.exp (-(b * c Y.1 / 1024)) ≤ 1 / 4 := by
    have e : ∑ Y : T, Real.exp (-(b * c Y.1 / 1024)) =
        ∑ Y with W Y ≠ 0, Real.exp (-(b / 2048 * W Y)) := by
      rw [sum_subtype ({Y | W Y ≠ 0} : Finset (Finset Z)) (p := fun Y => W Y ≠ 0) (by simp)]
      refine sum_congr rfl fun Y _ => ?_
      rw [W2]; congr 1; simp only [c]; ring
    rw [e]; refine sum0.trans ?_
    linarith
  have hKr : (2 : ℝ) ^ 29 * l ^ 2 * s + l ≤ K := by exact_mod_cast hb2
  have hbr : (2 : ℝ) ^ 29 * l ^ 2 * s ≤ h := by exact_mod_cast hb1
  have small : (n : ℝ) * Real.exp (1 - l) ≤ 1 / 8 := by linarith
  have one : ∀ u : V, (s : ℝ) * #{u' | u' = u} ≤ s := fun u => by
    have : ({u' | u' = u} : Finset V) = {u} := by ext; simp
    rw [this, card_singleton]; simp
  obtain ⟨S₁, S₂, r, ra, rb, rc, rd⟩ := choose_random x y hxy π w hw s (Nat.cast_nonneg s)
    (fun u => (sumx (fun u' => u' = u)).le.trans (one u))
    (fun u => (sumy (fun u' => u' = u)).le.trans (one u))
    (fun Y : T => Out Y.1) (fun Y : T => In Y.1) (fun Y => c Y.1) (fun _ => rfl)
    (fun Y => inout Y.1) l hl b hb0 (by
      have : 2048 * l * b * s = 2 ^ 26 * l ^ 2 * s / h := by rw [hb]; field_simp; ring
      rw [this, div_le_iff₀ hh0']; linarith) small h (fun p => by
      obtain ⟨u, rfl⟩ := p.exists_rep
      rw [← hp u]
      refine card_le_card fun z hz => ?_
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact (SimpleGraph.ConnectedComponent.eq.1 hz).symm) K (by
      have h1 : (Fintype.card H.ConnectedComponent : ℝ) ≤ n := by
        exact_mod_cast Fintype.card_le_of_surjective H.connectedComponentMk fun z => z.exists_rep
      have h2 : 16384 * l * b * s * h - K ≤ 1 - (l : ℝ) := by
        have : 16384 * l * b * s * h = 2 ^ 29 * l ^ 2 * s := by
          calc _ = 16384 * l * s * (b * h) := by ring
            _ = _ := by rw [hbh]; ring
        linarith
      refine le_trans ?_ small
      gcongr) (fun Y => by
      have h1 := hc2 Y
      have h2 : b * (h / 2) ≤ b * c Y.1 := by gcongr
      have h3 : b * (h / 2) = 16384 * l := by linarith
      linarith) hsum
  -- the connecting arcs
  let S₁' : Finset A := {a ∈ S₁ | r (x a) = 0 ∧ r (y a) = 1}
  let S₂' : Finset A := {a ∈ S₂ | r (x a) = 2 ∧ r (y a) = 3}
  have downα : ∀ u u', α u = β u' → π u = π u' := fun u u' h =>
    SimpleGraph.ConnectedComponent.eq.2 (dbl_down (SimpleGraph.ConnectedComponent.eq.1 h))
  obtain ⟨⟨v₀⟩⟩ : Nonempty (Nonempty V) := ⟨hne⟩
  have : Nonempty H.ConnectedComponent := ⟨π v₀⟩
  obtain ⟨T₁, hT₁, T₁m, T₁c⟩ := connect x y π S₁' l (fun u => by
      refine le_trans (card_le_card ?_) ((Nat.le_add_right _ _).trans (ra u))
      exact filter_subset_filter _ (filter_subset _ _)) (by
    intro Y hY hYu
    let Y' : Finset Z := {z | ∃ b : V × Bool, (dbl H).connectedComponentMk b = z ∧ π b.1 ∈ Y}
    have mY : ∀ b : V × Bool, (dbl H).connectedComponentMk b ∈ Y' ↔ π b.1 ∈ Y := by
      intro b
      simp only [Y', mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨b', h1, h2⟩
        have : π b'.1 = π b.1 := SimpleGraph.ConnectedComponent.eq.2
          (dbl_down (SimpleGraph.ConnectedComponent.eq.1 h1))
        rwa [← this]
      · intro h; exact ⟨b, rfl, h⟩
    have hW : W Y' ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := hY
      obtain ⟨u, rfl⟩ := q.exists_rep
      apply hYu
      rw [eq_univ_iff_forall]
      intro q'
      obtain ⟨u', rfl⟩ := q'.exists_rep
      have cl : Closed (dbl G) (XX Y') := by
        by_contra hc; have := open' Y' hc; rw [h0] at this; linarith
      obtain ⟨j, hj⟩ := dbl_lift' (hG.preconnected u u') false
      have := closed_reach cl (x := (u, false)) (by
        simp only [XX, mem_filter, mem_univ, true_and]; exact (mY _).2 hq) hj
      simp only [XX, mem_filter, mem_univ, true_and] at this
      exact (mY _).1 this
    refine (rc ⟨Y', hW⟩).trans_le (card_le_card fun a ha => ?_)
    simp only [Out, mem_filter, mem_univ, true_and] at ha
    exact mem_filter.2 ⟨mem_filter.2 ⟨ha.1, ha.2.2⟩, (mY _).1 ha.2.1.1, fun k =>
      ha.2.1.2 ((mY (y a, true)).2 k)⟩)
  -- balance
  obtain ⟨M, hM, Mx, My, Mz⟩ := balance x y α β S₂' (fun a _ => hne' a) l hl
    (fun u => by
      refine le_trans (card_le_card ?_) ((Nat.le_add_left _ _).trans (ra u))
      intro a ha
      obtain ⟨h1, h2⟩ := mem_filter.1 ha
      exact mem_filter.2 ⟨(mem_filter.1 h1).1, Or.inl h2⟩)
    (fun u => by
      refine le_trans (card_le_card ?_) ((Nat.le_add_left _ _).trans (ra u))
      intro a ha
      obtain ⟨h1, h2⟩ := mem_filter.1 ha
      exact mem_filter.2 ⟨(mem_filter.1 h1).1, Or.inr h2⟩)
    lev (fun z => #{a ∈ T₁ | β (y a) = z}) (fun z => #{a ∈ T₁ | α (x a) = z})
    (((card_eq_sum_card_fiberwise (f := fun a => β (y a)) (s := T₁) (t := univ) (by simp)).symm).trans
      (card_eq_sum_card_fiberwise (f := fun a => α (x a)) (s := T₁) (t := univ) (by simp))) (by
    intro Y
    have sumfib : ∀ γ : A → Z, ∑ z ∈ Y, #{a ∈ T₁ | γ a = z} = #{a ∈ T₁ | γ a ∈ Y} := by
      intro γ
      rw [card_eq_sum_card_fiberwise (s := {a ∈ T₁ | γ a ∈ Y}) (f := γ) (t := Y)
        (fun v hv => by simp at hv; exact hv.2)]
      refine sum_congr rfl fun z hz => ?_
      rw [filter_filter]; congr 1; ext v
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1, h.2 ▸ hz, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [sumfib (fun a => β (y a)), sumfib (fun a => α (x a))]
    have h1 : #{a ∈ T₁ | β (y a) ∈ Y} ≤ #{a ∈ S₁ | a ∈ In Y} + #{a ∈ T₁ | α (x a) ∈ Y} := by
      refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
      obtain ⟨h1, h2⟩ := mem_filter.1 ha
      by_cases h3 : α (x a) ∈ Y
      · exact mem_union_right _ (mem_filter.2 ⟨h1, h3⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨(mem_filter.1 (hT₁ h1)).1,
          mem_filter.2 ⟨mem_univ _, h2, h3⟩⟩)
    have h2 : l * #{a ∈ S₁ | a ∈ In Y} ≤ #{a ∈ S₂' | α (x a) ∈ Y ∧ β (y a) ∉ Y} := by
      by_cases hY : W Y = 0
      · have : ({a ∈ S₁ | a ∈ In Y} : Finset A) = ∅ := by
          rw [filter_eq_empty_iff]
          intro a _ ha
          have h3 := (inout Y).trans (show ∑ a ∈ Out Y, w a = 0 by
            have := W2 Y; rw [hY] at this; linarith)
          have := (sum_eq_zero_iff_of_nonneg fun a _ => hw a).1 h3 a ha
          exact (hw' a).ne' this
        rw [this]; simp
      · refine le_trans (by convert rd ⟨Y, hY⟩) (card_le_card (s := {a ∈ S₂ | a ∈ Out Y ∧ r (x a) = 2 ∧ r (y a) = 3}) fun a ha => ?_)
        simp only [Out, mem_filter, mem_univ, true_and] at ha
        exact mem_filter.2 ⟨mem_filter.2 ⟨ha.1, ha.2.2⟩, ha.2.1⟩
    calc _ ≤ l * (#{a ∈ S₁ | a ∈ In Y} + #{a ∈ T₁ | α (x a) ∈ Y}) := Nat.mul_le_mul_left _ h1
      _ = l * #{a ∈ S₁ | a ∈ In Y} + l * #{a ∈ T₁ | α (x a) ∈ Y} := by ring
      _ ≤ _ := Nat.add_le_add_right h2 _)
  have rT : ∀ a ∈ T₁, r (x a) = 0 ∧ r (y a) = 1 := fun a ha => (mem_filter.1 (hT₁ ha)).2
  have rM : ∀ a ∈ M, r (x a) = 2 ∧ r (y a) = 3 := fun a ha => (mem_filter.1 (hM ha)).2
  have hTM : Disjoint T₁ M := by
    rw [disjoint_left]; intro a h1 h2
    have := (rT a h1).1.symm.trans (rM a h2).1
    exact absurd this (by decide)
  let F := T₁ ∪ M
  have cntF : ∀ (P : A → Prop) [DecidablePred P], #{e : F | P e.1} = #{a ∈ F | P a} := by
    intro P _
    refine card_bij (fun e _ => e.1) (fun e he => mem_filter.2 ⟨e.2, (mem_filter.1 he).2⟩)
      (fun _ _ _ _ h => Subtype.ext h) fun a ha => ?_
    exact ⟨⟨a, (mem_filter.1 ha).1⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩, rfl⟩
  have cntF' : ∀ (P : A → Prop) [DecidablePred P], #{a ∈ F | P a} = #{a ∈ T₁ | P a} + #{a ∈ M | P a} := by
    intro P _
    simp only [F]
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hTM)]
  refine ⟨F, inferInstance, fun e => x e.1, fun e => y e.1, fun e => hadj _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hef
    simp only at hef
    refine Subtype.ext ?_
    rcases mem_union.1 he with he | he <;> rcases mem_union.1 hf with hf | hf
    · exact T₁m e he f hf (Or.inl hef)
    · have := (rT e he).1; rw [hef, (rM f hf).1] at this; exact absurd this (by decide)
    · have := (rM e he).1; rw [hef, (rT f hf).1] at this; exact absurd this (by decide)
    · exact Mx e he f hf hef
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hef
    simp only at hef
    refine Subtype.ext ?_
    rcases mem_union.1 he with he | he <;> rcases mem_union.1 hf with hf | hf
    · exact T₁m e he f hf (Or.inr (Or.inr (Or.inr hef)))
    · have := (rT e he).2; rw [hef, (rM f hf).2] at this; exact absurd this (by decide)
    · have := (rM e he).2; rw [hef, (rT f hf).2] at this; exact absurd this (by decide)
    · exact My e he f hf hef
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hef
    simp only at hef
    rcases mem_union.1 he with he | he <;> rcases mem_union.1 hf with hf | hf
    · have := (rT e he).1; rw [hef, (rT f hf).2] at this; exact absurd this (by decide)
    · have := (rT e he).1; rw [hef, (rM f hf).2] at this; exact absurd this (by decide)
    · have := (rM e he).1; rw [hef, (rT f hf).2] at this; exact absurd this (by decide)
    · have := (rM e he).1; rw [hef, (rM f hf).2] at this; exact absurd this (by decide)
  · intro z
    rw [cntF (fun a => α (x a) = z), cntF (fun a => β (y a) = z), cntF', cntF']
    have := Mz z
    omega
  · intro Y hY hYu
    obtain ⟨a, ha, h⟩ := T₁c Y hY hYu
    exact ⟨⟨a, mem_union_left _ ha⟩, h⟩
  · intro p
    refine le_trans (le_of_eq ((by convert cntF (fun a => π (x a) = p ∨ π (y a) = p) :
      _ = #{a ∈ F | π (x a) = p ∨ π (y a) = p}).trans (cntF' _))) ?_
    refine le_trans (Nat.add_le_add (card_le_card ?_) (card_le_card ?_)) (rb p)
    · exact filter_subset_filter _ (hT₁.trans (filter_subset _ _))
    · exact filter_subset_filter _ (hM.trans (filter_subset _ _))

end UniformPaths
