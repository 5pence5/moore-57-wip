import UniformPaths.Select
import UniformPaths.BipJoin

/-!
# Vertex-transitive graphs whose pieces are bipartite

This is the case that Theorem 7.1 leaves out. The only assumption is the path theorem for bipartite
expanders, `PathCoverBip a`.
-/

open Finset Classical

namespace UniformPaths

section node

variable {V : Type} [Fintype V] {H : SimpleGraph V} {c : V → Bool}

/-- A node of the double cover is a part of a piece, seen from one level. -/
lemma node_iff (hc : ∀ x y, H.Adj x y → c x ≠ c y) (u v : V) (i j : Bool) :
    (dbl H).connectedComponentMk (u, i) = (dbl H).connectedComponentMk (v, j) ↔
      H.connectedComponentMk u = H.connectedComponentMk v ∧ xor (c u) i = xor (c v) j := by
  rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
  have inv : ∀ a b : V × Bool, (dbl H).Reachable a b → xor (c a.1) a.2 = xor (c b.1) b.2 := by
    rintro a b ⟨p⟩
    induction p with
    | nil => rfl
    | cons e _ ih =>
      rw [← ih]
      have h1 := hc _ _ e.1
      have h2 := e.2
      revert h1 h2
      generalize c _ = p; generalize c _ = q
      generalize Prod.snd _ = r; generalize Prod.snd _ = s
      cases p <;> cases q <;> cases r <;> cases s <;> simp
  constructor
  · intro h; exact ⟨dbl_down h, inv _ _ h⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨j', hj⟩ := dbl_lift' h1 i
    have h3 := inv _ _ hj
    have : j' = j := by
      have h4 : xor (c v) j' = xor (c v) j := h3.symm.trans h2
      revert h4; cases c v <;> cases j' <;> cases j <;> simp
    rwa [← this]

/-- Balanced nodes give balanced parts. -/
lemma balanced_parts {E : Type} [Fintype E] (hc : ∀ x y, H.Adj x y → c x ≠ c y) (x y : E → V)
    (bal : ∀ z, #{e | (dbl H).connectedComponentMk (x e, false) = z} =
        #{e | (dbl H).connectedComponentMk (y e, true) = z}) (q : H.ConnectedComponent) :
    #{e | H.connectedComponentMk (x e) = q ∧ c (x e) = true} =
      #{e | H.connectedComponentMk (y e) = q ∧ c (y e) = false} ∧
    #{e | H.connectedComponentMk (x e) = q ∧ c (x e) = false} =
      #{e | H.connectedComponentMk (y e) = q ∧ c (y e) = true} := by
  obtain ⟨v, rfl⟩ := q.exists_rep
  change #{e | H.connectedComponentMk (x e) = H.connectedComponentMk v ∧ c (x e) = true} =
      #{e | H.connectedComponentMk (y e) = H.connectedComponentMk v ∧ c (y e) = false} ∧
    #{e | H.connectedComponentMk (x e) = H.connectedComponentMk v ∧ c (x e) = false} =
      #{e | H.connectedComponentMk (y e) = H.connectedComponentMk v ∧ c (y e) = true}
  have h1 := bal ((dbl H).connectedComponentMk (v, false))
  have h2 := bal ((dbl H).connectedComponentMk (v, true))
  simp only [node_iff hc] at h1 h2
  cases hv : c v <;> simp only [hv, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
    Bool.not_eq_true', Bool.not_eq_false'] at h1 h2
  · exact ⟨h2, h1⟩
  · exact ⟨h1, h2⟩

end node

/-- The combinatorial part. `K` bounds the number of pairs in a piece. -/
theorem bipartite_join {V : Type} [Fintype V] (G H : SimpleGraph V) (c : V → Bool)
    (hG : G.Connected) (hHG : H ≤ G) (hc : ∀ x y, H.Adj x y → c x ≠ c y)
    (trans : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y) (h3 : 3 ≤ Fintype.card V) (d : ℕ) (hd : 0 < d)
    (hreg : ∀ x, #{y | H.Adj x y} = d) (h : ℕ) (hp : ∀ x, #{y | H.Reachable x y} = h) (l K : ℕ)
    (hl : 1 ≤ l) (hn : 1000 * (Fintype.card V * Real.exp (1 - l)) ≤ 1)
    (hbig : ∀ s, 2 ^ s ≤ 2 * Fintype.card V → 2 ^ 29 * l ^ 2 * s ≤ h ∧ 2 ^ 29 * l ^ 2 * s + l ≤ K)
    (paths : ∀ (q : H.ConnectedComponent) (ι : Type) [Fintype ι] [Nonempty ι]
      (s e : ι → {v // H.connectedComponentMk v = q}), Function.Injective s →
      Function.Injective e → (∀ i j, s i ≠ e j) → Fintype.card ι ≤ K →
      #{i | c (s i).1 = true} + #{i | c (e i).1 = true} = Fintype.card ι →
      ∃ P, Covers (H.comap (Subtype.val : {v // H.connectedComponentMk v = q} → V)) s e P) :
    G.IsHamiltonian := by
  obtain ⟨v₀⟩ := hG.nonempty
  let π : V → H.ConnectedComponent := H.connectedComponentMk
  obtain ⟨v₁, hv₁⟩ : ∃ y, H.Adj v₀ y := by
    obtain ⟨y, hy⟩ := card_pos.1 (by rw [hreg v₀]; exact hd : 0 < #{y | H.Adj v₀ y})
    exact ⟨y, by simpa using hy⟩
  have ind : ∀ {ι : Type} [Fintype ι] (g : ι → V),
      ∑ i, (if c (g i) = true then 1 else 0) = #{i | c (g i) = true} := fun g => by
    rw [card_filter]
  by_cases hone : ∀ x y, π x = π y
  · refine assemble π 1 one_pos (fun _ => π v₀) (fun _ => v₀) (fun _ => v₁) H hHG h3 ?_ ?_ ?_ ?_ rfl
      ?_ ?_
    · intro j _; exact ⟨rfl, hone _ _, hHG hv₁⟩
    · intro i j hi hj _; omega
    · intro i j hi hj _; omega
    · intro i j _ _; exact hv₁.ne
    · intro v; exact ⟨0, one_pos, hone _ _⟩
    · intro q ι _ _ s e hs he hse hcard hf
      have hK1 : 1 ≤ K := by have := (hbig 0 (by simp; omega)).2; omega
      have h1 : Fintype.card ι ≤ 1 := hcard.trans ((card_filter_le _ _).trans (by simp))
      have h2 : Fintype.card ι = 1 := le_antisymm h1 Fintype.card_pos
      refine paths q ι s e hs he hse (by omega) ?_
      have k1 := hf (fun v => if c v = true then 1 else 0)
      have k2 := hf (fun _ => 1)
      rw [← ind, ← ind, k1.1, k1.2]
      have hq : π v₀ = q := by obtain ⟨w, rfl⟩ := q.exists_rep; exact hone _ _
      have := hc _ _ hv₁
      rw [h2]
      cases h0 : c v₀ <;> cases h1 : c v₁ <;> simp_all
  obtain ⟨E, _, x, y, adj, xi, yi, xy, bal, conn, few⟩ := balanced_edges G H hG trans d hd hreg h
    (by rw [← hp v₀]; exact card_pos.2 ⟨v₀, by simp⟩) hp l K hl hn hbig
  have parts := balanced_parts hc x y bal
  have splitx : ∀ q, #{e | π (x e) = q} = #{e | π (x e) = q ∧ c (x e) = true} +
      #{e | π (x e) = q ∧ c (x e) = false} := by
    intro q
    rw [← card_filter_add_card_filter_not (s := ({e | π (x e) = q} : Finset E))
      (fun e => c (x e) = true), filter_filter, filter_filter]; simp
  have splity : ∀ q, #{e | π (y e) = q} = #{e | π (y e) = q ∧ c (y e) = true} +
      #{e | π (y e) = q ∧ c (y e) = false} := by
    intro q
    rw [← card_filter_add_card_filter_not (s := ({e | π (y e) = q} : Finset E))
      (fun e => c (y e) = true), filter_filter, filter_filter]; simp
  have hxy : ∀ q, #{e | π (x e) = q} = #{e | π (y e) = q} := by
    intro q
    have := parts q; have h1 := splitx q; have h2 := splity q
    simp only [π] at h1 h2 ⊢
    omega
  have even : ∑ e ∈ (univ : Finset E), uu (fun e => π (x e)) (fun e => π (y e)) e = 0 := by
    ext q
    have e1 : ∀ z : E → V, ∑ e, (dl (π (z e)) : _ → ZMod 2) q = (#{e | π (z e) = q} : ZMod 2) := by
      intro z
      rw [card_filter]; push_cast
      refine sum_congr rfl fun e _ => ?_
      simp [dl, Pi.single_apply, eq_comm]
    simp only [uu]
    rw [sum_add_distrib, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, e1, e1, hxy]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨L, l1, l2, l3, l4⟩ := euler (p := fun e => π (x e)) (q := fun e => π (y e)) univ (π v₀)
    even (by
      intro X hX hXu
      obtain ⟨e, he⟩ := conn X ⟨_, hX⟩ hXu
      refine ⟨e, mem_univ _, ?_⟩
      by_cases h' : π (x e) ∈ X
      · exact ⟨true, by simpa [src] using h', by
          simp only [tgt, ite_true]; exact fun k => he ⟨fun _ => k, fun _ => h'⟩⟩
      · refine ⟨false, ?_, by simpa [tgt] using h'⟩
        simp only [src]
        by_contra k
        exact he ⟨fun h => absurd h h', fun h => absurd h k⟩)
  have hL : L ≠ [] := by
    rintro rfl
    apply hone
    intro u v
    have h1 := l4 (π u); have h2 := l4 (π v)
    simp at h1 h2; rw [h1, h2]
  refine assemble_trail π x y id adj (fun e => xy e e) H hHG h3 (Fintype.card V) L (π v₀) hL l1 l2
    ?_ ?_ (fun q => ⟨univ, by simp, by simp⟩) ?_
  · intro a _ b _ hab
    rcases hab with h | h | h | h
    · exact xi _ _ h
    · exact absurd h (xy _ _)
    · exact absurd h.symm (xy _ _)
    · exact yi _ _ h
  · intro w
    rcases l4 (π w) with h' | h'
    · rw [h']
      cases L with
      | nil => exact absurd rfl hL
      | cons d l => exact ⟨d, by simp, l1.1⟩
    · exact h'
  · intro q ι _ _ s e hs he hse _ hf
    have hf' : ∀ f : V → ℕ, ∑ i, f (s i) + ∑ i, f (e i) =
        ∑ a, ((if π (x a) = q then f (x a) else 0) + if π (y a) = q then f (y a) else 0) := by
      intro f
      rw [hf f, ← l3, List.sum_toFinset _ l2, List.map_map]; rfl
    have k1 := hf' (fun _ => 1)
    have k2 := hf' (fun v => if c v = true then 1 else 0)
    rw [ind, ind] at k2
    have r1 : ∑ a, ((if π (x a) = q then 1 else 0) + if π (y a) = q then 1 else 0) =
        #{e | π (x e) = q} + #{e | π (y e) = q} := by
      rw [sum_add_distrib, card_filter, card_filter]
    have r2 : ∑ a, ((if π (x a) = q then (if c (x a) = true then 1 else 0) else 0) +
        if π (y a) = q then (if c (y a) = true then 1 else 0) else 0) =
        #{e | π (x e) = q ∧ c (x e) = true} + #{e | π (y e) = q ∧ c (y e) = true} := by
      rw [sum_add_distrib, card_filter, card_filter]
      congr 1 <;> exact sum_congr rfl fun a _ => (ite_and _ _ _ _).symm
    have k1' := k1.trans r1
    have k2' := k2.trans r2
    simp only [sum_const, card_univ, smul_eq_mul, mul_one] at k1'
    have p1 := parts q
    have p2 := splitx q
    have p3 := splity q
    have p4 := few q
    have p5 : #{e | π (x e) = q} ≤ #{e | π (x e) = q ∨ π (y e) = q} :=
      card_le_card fun a ha => by simp at ha ⊢; exact Or.inl ha
    have p6 := hxy q
    simp only [π] at k1' k2' p2 p3 p5 p6
    refine paths q ι s e hs he hse (by omega) (by omega)

/-- **Bipartite pieces.** A connected graph with a vertex-transitive group of automorphisms that
preserves a spanning `d`-regular subgraph `H` has a Hamilton cycle, if `H` is bipartite, its
components are `γ`-expanders, and `d ≥ C (log n / γ) ^ (4a+3)`. -/
theorem transitive_hamiltonian_bipartite (a : ℕ) (hp : PathCoverBip a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G H : SimpleGraph V) (d : ℕ) (γ : ℝ)
      (c : V → Bool), G.Connected → H ≤ G → (∀ x y, ∃ σ ∈ Sym' G H, σ x = y) →
      (∀ x, #{y | H.Adj x y} = d) → (∀ x y, H.Adj x y → c x ≠ c y) → 0 < γ → γ ≤ 1 →
      (∀ q : H.ConnectedComponent,
        Expands (H.comap (Subtype.val : {v // H.connectedComponentMk v = q} → V)) d γ) →
      C * (Real.log (Fintype.card V) / γ) ^ (4 * a + 3) ≤ d → G.IsHamiltonian := by
  obtain ⟨C₀, hC₀, hp⟩ := balanced_cover hp
  refine ⟨C₀ * (2 ^ 35) ^ a + 2 ^ 37 * 2 ^ (4 * a), by positivity, ?_⟩
  intro V _ G H d γ c hG hHG trans hreg hc hγ hγ1 hpiece hd
  have hne : Nonempty V := hG.nonempty
  intro hcard1
  have hn2 : 2 ≤ Fintype.card V := by have := Fintype.card_pos (α := V); omega
  set n := Fintype.card V with hn
  set Λ := Real.log n with hΛ
  set X := Λ / γ with hX
  have hΛ0 : 1 / 2 ≤ Λ := by
    have h1 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have := Real.log_two_gt_d9; linarith
  have hΛX : Λ ≤ X := by rw [hX, le_div_iff₀ hγ]; nlinarith
  have hX0 : 1 / 2 ≤ X := hΛ0.trans hΛX
  have hX00 : 0 ≤ X := by linarith
  have pw : X ^ (4 * a + 3) = X ^ (4 * a) * X ^ 3 := pow_add _ _ _
  have big : 2 ^ 37 * X ^ 3 ≤ d := by
    have h1 : 1 ≤ 2 ^ (4 * a) * X ^ (4 * a) := by
      rw [← mul_pow]; exact one_le_pow₀ (by linarith)
    have h2 : 2 ^ 37 * X ^ 3 ≤ 2 ^ 37 * 2 ^ (4 * a) * X ^ (4 * a + 3) := by
      calc 2 ^ 37 * X ^ 3 = 2 ^ 37 * X ^ 3 * 1 := by ring
        _ ≤ 2 ^ 37 * X ^ 3 * (2 ^ (4 * a) * X ^ (4 * a)) := by gcongr
        _ = _ := by rw [pw]; ring
    have h3 : 0 ≤ C₀ * (2 ^ 35) ^ a * X ^ (4 * a + 3) := by positivity
    rw [add_mul] at hd; linarith
  have hd10 : (1000 : ℝ) ≤ d := by
    have : (1 / 2 : ℝ) ^ 3 ≤ X ^ 3 := by gcongr
    norm_num at this; linarith
  have hdN : 1000 ≤ d := by exact_mod_cast hd10
  obtain ⟨x₀⟩ := hne
  -- pieces
  have hHinv : Inv (Sym' G H) H := fun σ hσ => hσ.2
  set h := #{y | H.Reachable x₀ y} with hh
  have hpr : ∀ x, #{y | H.Reachable x y} = h := by
    intro x
    obtain ⟨σ, hσ, rfl⟩ := trans x₀ x
    symm
    refine card_bij (fun y _ => σ y) ?_ (fun _ _ _ _ h => σ.injective h) ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact (inv_reach hHinv hσ).2 hy
    · intro y hy
      refine ⟨σ.symm y, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      refine (inv_reach hHinv hσ).1 ?_
      rwa [Equiv.apply_symm_apply]
  have hdh : d ≤ h := by
    rw [← hreg x₀]
    refine card_le_card fun y hy => ?_
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact hy.reachable
  have hhn : h ≤ n := card_le_univ _
  have hΛ3 : 6 ≤ Λ := by
    have h1 : Real.log ((2 : ℝ) ^ 9) ≤ Real.log n :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 ^ 9 ≤ n))
    rw [Real.log_pow] at h1
    have := Real.log_two_gt_d9
    push_cast at h1; linarith
  let l := ⌈Λ⌉₊ + 8
  have hl1 : Λ + 8 ≤ (l : ℝ) := by
    simp only [l]; push_cast; linarith [Nat.le_ceil Λ]
  have hl2 : (l : ℝ) ≤ 4 * Λ := by
    simp only [l]; push_cast
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Λ by linarith); linarith
  have hnexp : 1000 * ((n : ℝ) * Real.exp (1 - l)) ≤ 1 := by
    have h1 : Real.exp (1 - l) ≤ Real.exp (-Λ) * Real.exp (-7) := by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith
    have h2 : (n : ℝ) * Real.exp (-Λ) = 1 := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [Real.exp_neg, hΛ, Real.exp_log this, mul_inv_cancel₀ this.ne']
    have h3 : Real.exp (-7) ≤ 1 / 1000 := by
      have h4 : (2.7 : ℝ) ^ 7 ≤ Real.exp 7 := by
        have : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [this]; gcongr; linarith [Real.exp_one_gt_d9]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by norm_num) h4)
    calc 1000 * ((n : ℝ) * Real.exp (1 - l)) ≤ 1000 * (n * (Real.exp (-Λ) * Real.exp (-7))) := by gcongr
      _ = 1000 * ((n * Real.exp (-Λ)) * Real.exp (-7)) := by ring
      _ ≤ 1 := by rw [h2]; linarith
  let K := ⌊2 ^ 35 * Λ ^ 3⌋₊
  have hKle : (K : ℝ) ≤ 2 ^ 35 * Λ ^ 3 := Nat.floor_le (by positivity)
  have hΛX3 : Λ ^ 3 ≤ X ^ 3 := by gcongr
  have hbig : ∀ s, 2 ^ s ≤ 2 * n → 2 ^ 29 * l ^ 2 * s ≤ h ∧ 2 ^ 29 * l ^ 2 * s + l ≤ K := by
    intro s hs
    have hs1 : (s : ℝ) ≤ 2 * Λ := by
      have h1 : Real.log ((2 : ℝ) ^ s) ≤ Real.log (2 * n) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hs)
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h1
      have h2 := Real.log_two_gt_d9
      have h3 := Real.log_two_lt_d9
      have h4 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      have h5 : (s : ℝ) * 0.69 ≤ s * Real.log 2 := by gcongr; linarith
      rw [← hΛ] at h1
      nlinarith
    have h2 : (2 : ℝ) ^ 29 * l ^ 2 * s + l ≤ 2 ^ 35 * Λ ^ 3 := by
      calc (2 : ℝ) ^ 29 * l ^ 2 * s + l ≤ 2 ^ 29 * (4 * Λ) ^ 2 * (2 * Λ) + 4 * Λ := by gcongr
        _ = 2 ^ 34 * Λ ^ 3 + 4 * Λ * 1 := by ring
        _ ≤ 2 ^ 34 * Λ ^ 3 + 4 * Λ * (Λ * Λ) := by gcongr; nlinarith
        _ ≤ _ := by nlinarith [pow_pos (show (0 : ℝ) < Λ by linarith) 3]
    have h3 : 2 ^ 29 * l ^ 2 * s + l ≤ K := Nat.le_floor (by push_cast; norm_num at h2 ⊢; exact h2)
    refine ⟨?_, h3⟩
    have h4 : (K : ℝ) ≤ h := by
      have : (d : ℝ) ≤ h := by exact_mod_cast hdh
      have : (0 : ℝ) ≤ X ^ 3 := by positivity
      linarith
    have h5 : K ≤ h := by exact_mod_cast h4
    omega
  refine bipartite_join G H c hG hHG hc trans (by omega) d (by omega) hreg h hpr l K
    (by simp only [l]; omega) hnexp hbig ?_ hcard1
  intro q ι _ _ s e hs he hse hι hbal
  have hιK : (Fintype.card ι : ℝ) ≤ 2 ^ 35 * Λ ^ 3 :=
    (by exact_mod_cast hι : (Fintype.card ι : ℝ) ≤ K).trans hKle
  have hX3 : 0 ≤ X ^ 3 := by positivity
  have hΛ30 : 0 ≤ Λ ^ 3 := by positivity
  refine hp {v // H.connectedComponentMk v = q} (H.comap Subtype.val) d γ ι s e (fun v => c v.1)
    (fun x y h => hc _ _ h) ?_ hγ hγ1 (hpiece q) hs he hse hbal ?_ ?_ ?_
  · rintro ⟨x, hx⟩
    rw [← hreg x]
    refine card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro y hy; simpa using hy
    · intro y hy
      have hy' : H.Adj x y := by simpa using hy
      refine ⟨⟨y, ?_⟩, by simpa using hy', rfl⟩
      rw [← hx]; exact SimpleGraph.ConnectedComponent.eq.2 hy'.symm.reachable
  · have : (3 : ℝ) * Fintype.card ι ≤ d := by linarith
    exact_mod_cast this
  · have h1 : Λ ^ 3 ≤ γ * X ^ 3 := by
      have : γ * X ^ 3 = Λ ^ 3 / γ ^ 2 := by rw [hX]; field_simp
      rw [this, le_div_iff₀ (by positivity)]
      have : γ ^ 2 ≤ 1 := pow_le_one₀ hγ.le hγ1
      nlinarith
    have h2 : γ * (2 ^ 37 * X ^ 3) ≤ γ * d := by gcongr
    linarith
  · have hW : 1 ≤ Fintype.card {v // H.connectedComponentMk v = q} :=
      Fintype.card_pos_iff.2 ⟨s (Classical.arbitrary ι)⟩
    have h2 : Real.log (Fintype.card {v // H.connectedComponentMk v = q}) ≤ Λ :=
      Real.log_le_log (by exact_mod_cast hW) (by exact_mod_cast Fintype.card_subtype_le _)
    have h2' : 0 ≤ Real.log (Fintype.card {v // H.connectedComponentMk v = q}) :=
      Real.log_nonneg (by exact_mod_cast hW)
    have h3 : Fintype.card ι * Real.log (Fintype.card {v // H.connectedComponentMk v = q}) / γ ≤
        2 ^ 35 * X ^ 4 := by
      calc _ ≤ (2 ^ 35 * Λ ^ 3) * Λ / γ := by gcongr
        _ = 2 ^ 35 * Λ ^ 3 * X := by rw [hX]; ring
        _ ≤ 2 ^ 35 * X ^ 3 * X := by gcongr
        _ = _ := by ring
    have h4 : 1 ≤ X ^ 3 := one_le_pow₀ (by linarith)
    calc _ ≤ C₀ * (2 ^ 35 * X ^ 4) ^ a := by gcongr
      _ = C₀ * (2 ^ 35) ^ a * (X ^ (4 * a) * 1) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ C₀ * (2 ^ 35) ^ a * (X ^ (4 * a) * X ^ 3) := by gcongr
      _ ≤ d := by
          have h5 : 0 ≤ 2 ^ 37 * 2 ^ (4 * a) * X ^ (4 * a + 3) := by positivity
          rw [add_mul] at hd; rw [← pw]; linarith

end UniformPaths
