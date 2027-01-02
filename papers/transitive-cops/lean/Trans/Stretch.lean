import Trans.Teams

/-!
# The last stretch (Section 4 of the paper), without estimates

`r 0 < r 1 < ... < r m` are the scales, and `lam * r i` is the time horizon at scale `i`. At the scales
`i` with `gd i`, reserves catch a robber who does not run almost straight between the scales `i` and `i + 1`.
-/

open Finset
open scoped Classical

namespace Cops

variable {V : Type} {G : SimpleGraph V}

/-- The walk runs almost straight at scale `i + 1`, in the window `[0, W]`. -/
def Straight (G : SimpleGraph V) (lam : ℕ) (r : ℕ → ℕ) (i W : ℕ) (R : ℕ → V) : Prop :=
  ∀ t j, j ≤ lam * r (i + 1) → t + j ≤ W → j ≤ G.dist (R t) (R (t + j)) + 3 * (lam * r i)

/-- The walks that are almost straight at the scales up to `i`. -/
def Cl (G : SimpleGraph V) (lam : ℕ) (r : ℕ → ℕ) (gd : ℕ → Prop) (i W : ℕ) (R : ℕ → V) : Prop :=
  IsWalk G R ∧ ∀ i' < i, gd i' → Straight G lam r i' W R

lemma Cl.shift {lam : ℕ} {r : ℕ → ℕ} {gd : ℕ → Prop} {i W i' W' s : ℕ} {R : ℕ → V}
    (h : Cl G lam r gd i W R) (hi : i' ≤ i) (hs : s + W' ≤ W) : Cl G lam r gd i' W' fun t => R (s + t) :=
  ⟨h.1.shift s, fun j hj hg t n hn ht => by
    have := h.2 j (by omega) hg (s + t) n hn (by omega)
    dsimp only
    rwa [← add_assoc]⟩

lemma Cl.local (lam : ℕ) (r : ℕ → ℕ) (gd : ℕ → Prop) (i W : ℕ) :
    Local (G := G) (Cl G lam r gd i W) W := fun R R' hR' he h =>
  ⟨hR', fun j hj hg t n hn ht => by
    rw [← he t (by omega), ← he (t + n) ht]; exact h.2 j hj hg t n hn ht⟩

/-- Choose between plans that agree up to time `T`, knowing the walk up to time `T`. -/
theorem roleSplit {ρ : Type*} (P : Plan G) (T : ℕ) (Q : ρ → Plan G)
    (hQ : ∀ x, ∀ t ≤ T, ∀ R, (Q x).pos t R = P.pos t R) (sel : (ℕ → Option V) → ρ) :
    ∃ P' : Plan G, ∀ t R, P'.pos t R = (Q (sel (hist T R))).pos t R := by
  refine ⟨⟨fun t R => (Q (sel (hist T R))).pos t R, fun t R R' h => ?_, fun t R => (Q _).legal t R⟩,
    fun _ _ => rfl⟩
  by_cases ht : t ≤ T
  · rw [hQ _ _ ht, hQ _ _ ht]; exact P.adapted _ _ _ h
  · rw [hist_eq.2 fun s hs => h s (by omega)]; exact (Q _).adapted _ _ _ h

/-- **The last stretch.** -/
theorem last_stretch [Fintype V] (hG : G.Connected) {E : SimpleGraph V} {e k F m lam : ℕ}
    {r N c : ℕ → ℕ} {gd : ℕ → Prop} {p : ℕ → ℝ} (φ : ℕ → V → V) (he : 0 < e)
    (h1 : ∀ u v, Step E u v → G.dist u v ≤ e) (h2 : ∀ u v, G.dist u v ≤ e → Step E u v)
    (hw : CopsWin E k) (hF : 0 < F)
    (hA : ∀ T₀, ∃ (T : ℕ) (P : Fin F → Plan G), T₀ ≤ T ∧ ∀ R, IsWalk G R →
      ∃ i, G.dist ((P i).pos T R) (R (T + lam * r m)) ≤ r m)
    (hlam : 3 ≤ lam) (hr : ∀ i ≤ m, 3 * e ≤ r i)
    (hgood : ∀ i ≤ m, Good G (lam * r i) (r i) (Cl G lam r gd i (lam * r i)) (p i))
    (hp1 : ∀ i ≤ m, p i ≤ 1)
    (hN : ∀ i ≤ m, (Fintype.card V : ℝ) ^ (lam * r i + 1) * (1 - p i) ^ N i < 1)
    (hφ : ∀ i < m, ∀ x, G.dist x (φ i x) ≤ r i)
    (hc : ∀ i < m, gd i → ∀ u, #((univ.filter fun y => G.dist u y ≤ lam * r (i + 1)).image (φ i)) ≤ c i) :
    CopsWin G (k + ∑ i : Fin m, (lam * r m / r i + 1) * (lam * r (i + 1) / r i + 1) * c i * N i + F * N m) := by
  have hne := hG.nonempty
  have hteam : ∀ i, ∀ x, ∃ P : Fin (N i) → Plan G, i ≤ m → (∀ j R, (P j).pos 0 R = x) ∧
      ∀ R, Cl G lam r gd i (lam * r i) R → G.dist x (R (lam * r i)) ≤ r i →
        ∃ j, (P j).Catches R (lam * r i) := by
    intro i x
    by_cases hi : i ≤ m
    · obtain ⟨P, h⟩ := team (hgood i hi) (hp1 i hi) (fun R hR => hR.1) (Cl.local _ _ _ _ _) (hN i hi) x
      exact ⟨P, fun _ => h⟩
    · exact ⟨fun _ => ⟨fun _ _ => x, fun _ _ _ _ => rfl, fun _ _ => .inl rfl⟩, fun h => absurd h hi⟩
  choose tm htm using hteam
  -- the possible targets of the reserves
  have hen : ∀ i u, ∃ f : Fin (c i) → V, i < m → gd i → ∀ y, G.dist u y ≤ lam * r (i + 1) →
      ∃ j, f j = φ i y := by
    intro i u
    by_cases hi : i < m ∧ gd i
    · set S := (univ.filter fun y => G.dist u y ≤ lam * r (i + 1)).image (φ i) with hS
      have hle := hc i hi.1 hi.2 u
      refine ⟨fun j => if h : j.1 < #S then (S.equivFin.symm ⟨j.1, h⟩ : V) else u, fun _ _ y hy => ?_⟩
      have hmem : φ i y ∈ S := mem_image_of_mem _ (by simpa using hy)
      have hlt := (S.equivFin ⟨_, hmem⟩).2
      have hle' : #S ≤ c i := hle
      exact ⟨⟨(S.equivFin ⟨_, hmem⟩).1, by omega⟩, by simp⟩
    · exact ⟨fun _ => u, fun h h' => absurd ⟨h, h'⟩ hi⟩
  choose en hen using hen
  let Tk := Σ i : Fin m, (Fin (lam * r m / r i + 1) × Fin (lam * r (i + 1) / r i + 1) × Fin (c i) × Fin (N i))
  set M := ∑ i : Fin m, (lam * r m / r i + 1) * (lam * r (i + 1) / r i + 1) * c i * N i with hM
  have hcard : Fintype.card Tk = M := by
    rw [hM]
    refine Fintype.card_sigma.trans ?_
    refine sum_congr rfl fun i _ => ?_
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  obtain ⟨T₁, Pr, I, hI, hPr⟩ := reserves hG he h1 h2 hw M (le_refl (k + M))
  obtain ⟨T, Pa, hT, hPa⟩ := hA T₁
  -- what a reserve with a given task does
  have htask : ∀ (i : Fin (k + M)) (τ : Option Tk), ∃ Q : Plan G,
      (∀ t ≤ T₁, ∀ R, Q.pos t R = (Pr i).pos t R) ∧
      ∀ τ', τ = some τ' → ∀ R n, G.dist ((Pr i).pos (T + τ'.2.1.1 * r τ'.1) R)
          (en τ'.1 (R (T + τ'.2.1.1 * r τ'.1)) τ'.2.2.2.1) ≤ n →
        τ'.2.1.1 * r τ'.1 + n + lam * r τ'.1 ≤ (τ'.2.1.1 + τ'.2.2.1.1) * r τ'.1 →
        ∀ t, Q.pos (T + ((τ'.2.1.1 + τ'.2.2.1.1) * r τ'.1 - lam * r τ'.1) + t) R =
          (tm τ'.1 (en τ'.1 (R (T + τ'.2.1.1 * r τ'.1)) τ'.2.2.2.1) τ'.2.2.2.2).pos t
            fun s => R (T + ((τ'.2.1.1 + τ'.2.2.1.1) * r τ'.1 - lam * r τ'.1) + s) := by
    intro i τ
    cases τ with
    | none => exact ⟨Pr i, fun _ _ _ => rfl, fun _ h => by cases h⟩
    | some τ' =>
      obtain ⟨Q₁, a1, a2⟩ := goto hG (Pr i) (T + τ'.2.1.1 * r τ'.1)
        (fun R => en τ'.1 (R (T + τ'.2.1.1 * r τ'.1)) τ'.2.2.2.1)
        (fun R R' h => by rw [h _ (by omega)])
      obtain ⟨Q₂, a3, a4⟩ := switch' Q₁ (T + ((τ'.2.1.1 + τ'.2.2.1.1) * r τ'.1 - lam * r τ'.1))
        (fun y _ => tm τ'.1 y τ'.2.2.2.2)
        (fun y _ R => (htm τ'.1 y τ'.1.2.le).1 _ R)
      refine ⟨Q₂, fun t ht R => by rw [a3 _ (by omega), a1 _ (by omega)], ?_⟩
      rintro _ ⟨⟩ R n hn hle t
      rw [a4, a2 R n hn _ (by omega)]
  choose Q hQ1 hQ2 using htask
  -- the reserves share the tasks
  have hshare : ∀ h, ∃ f : Fin (k + M) → Option Tk, ∀ τ, ∃ i ∈ I h, f i = some τ := by
    intro h
    have : Fintype.card {i // i ∈ I h} = Fintype.card Tk := by rw [Fintype.card_coe, hI, hcard]
    set g := Fintype.equivOfCardEq this
    refine ⟨fun i => if hi : i ∈ I h then some (g ⟨i, hi⟩) else none, fun τ => ?_⟩
    exact ⟨(g.symm τ).1, (g.symm τ).2, by simp⟩
  choose sh hsh using hshare
  have hres : ∀ i : Fin (k + M), ∃ P : Plan G, ∀ t R, P.pos t R = (Q i (sh (hist T₁ R) i)).pos t R :=
    fun i => roleSplit (Pr i) T₁ (Q i) (fun τ t ht R => hQ1 i τ t ht R) fun h => sh h i
  choose Pres hPres using hres
  -- the cops who are ahead
  have htok : ∀ x : Fin F × Fin (N m), ∃ P : Plan G, ∀ t R, P.pos (T + t) R =
      (tm m ((Pa x.1).pos T R) x.2).pos t fun s => R (T + s) := by
    intro x
    obtain ⟨P, _, a⟩ := switch (Pa x.1) T (fun y _ => tm m y x.2) fun y _ R => (htm m y le_rfl).1 _ R
    exact ⟨P, a⟩
  choose Ptok hPtok using htok
  have hNm : 0 < N m := by
    by_contra h0
    have := hN m le_rfl
    rw [show N m = 0 by omega, pow_zero, mul_one] at this
    have hV : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
    exact absurd this (not_lt.2 (one_le_pow₀ hV))
  have hne2 : Nonempty (Fin (k + M) ⊕ Fin F × Fin (N m)) := ⟨.inr (⟨0, hF⟩, ⟨0, hNm⟩)⟩
  refine copsWin_of_plans (ι := Fin (k + M) ⊕ Fin F × Fin (N m)) (by simp) (Sum.elim Pres Ptok)
    (T + lam * r m) fun R hR => ?_
  by_cases hst : ∀ i < m, gd i → Straight G lam r i (lam * r m) fun t => R (T + t)
  · -- straight at all scales
    obtain ⟨i, hi⟩ := hPa R hR
    obtain ⟨j, t, ht, hct⟩ := (htm m ((Pa i).pos T R) le_rfl).2 (fun s => R (T + s)) ⟨hR.shift T, hst⟩ hi
    refine ⟨.inr (i, j), T + t, by omega, ?_⟩
    change Step G ((Ptok (i, j)).pos (T + t) R) _
    rw [hPtok]; exact hct
  · -- the least scale at which the walk is not straight
    have hex : ∃ i, i < m ∧ gd i ∧ ¬ Straight G lam r i (lam * r m) fun t => R (T + t) := by
      push Not at hst
      obtain ⟨i, a, b, c⟩ := hst; exact ⟨i, a, b, c⟩
    obtain ⟨him, hgi, hns⟩ := Nat.find_spec hex
    have hmin : ∀ i' < Nat.find hex, gd i' → Straight G lam r i' (lam * r m) fun t => R (T + t) := by
      intro i' hi' hg
      by_contra h
      exact Nat.find_min hex hi' ⟨by omega, hg, h⟩
    set i := Nat.find hex
    unfold Straight at hns
    push Not at hns
    obtain ⟨t, j, hj, htj, hlt⟩ := hns
    set q := r i with hq
    have hq3 : 3 * e ≤ q := hr i him.le
    have hq0 : 0 < q := by omega
    have hL : 3 * q ≤ lam * q := Nat.mul_le_mul_right _ hlam
    -- round to multiples of `q`
    obtain ⟨α, hα1, hα2⟩ : ∃ α, t ≤ α * q ∧ α * q < t + q := by
      refine ⟨(t + q - 1) / q, ?_, ?_⟩
      · have := Nat.lt_div_mul_add (a := t + q - 1) hq0; omega
      · have := Nat.div_mul_le_self (t + q - 1) q; omega
    obtain ⟨σ, hσ1, hσ2⟩ : ∃ σ, σ * q ≤ t + j ∧ t + j < σ * q + q :=
      ⟨(t + j) / q, Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hq0⟩
    have hασ : α ≤ σ := by
      by_contra h
      have : (σ + 1) * q ≤ α * q := Nat.mul_le_mul_right _ (by omega)
      have e1 : (σ + 1) * q = σ * q + q := by ring
      omega
    obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_le hασ
    have eαβ : (α + β) * q = α * q + β * q := by ring
    have hα : α < lam * r m / q + 1 := by
      have : α ≤ lam * r m / q := (Nat.le_div_iff_mul_le hq0).2 (by omega)
      omega
    have hβ : β < lam * r (i + 1) / q + 1 := by
      have : β ≤ lam * r (i + 1) / q := (Nat.le_div_iff_mul_le hq0).2 (by omega)
      omega
    set R' : ℕ → V := fun t => R (T + t) with hR'
    have hR'w : IsWalk G R' := hR.shift T
    have hlt' : G.dist (R' t) (R' (t + j)) + 3 * (lam * q) < j := hlt
    have hd : G.dist (R' (α * q)) (R' ((α + β) * q)) ≤ G.dist (R' t) (R' (t + j)) + 2 * q := by
      have b1 := dist_walk hG hR'w t (α * q - t)
      have b2 := dist_walk hG hR'w ((α + β) * q) (t + j - (α + β) * q)
      rw [show t + (α * q - t) = α * q by omega, SimpleGraph.dist_comm] at b1
      rw [show (α + β) * q + (t + j - (α + β) * q) = t + j by omega, SimpleGraph.dist_comm] at b2
      have b3 := hG.dist_triangle (u := R' (α * q)) (v := R' t) (w := R' ((α + β) * q))
      have b4 := hG.dist_triangle (u := R' t) (v := R' (t + j)) (w := R' ((α + β) * q))
      omega
    have hd2 := dist_walk hG hR'w (α * q) (β * q)
    rw [← eαβ] at hd2
    obtain ⟨γ, hγ⟩ := hen i (R' (α * q)) him hgi (R' ((α + β) * q)) (by omega)
    have hfar := hφ i him (R' ((α + β) * q))
    obtain ⟨n, hn⟩ : ∃ n, n = (α + β) * q - lam * q - α * q := ⟨_, rfl⟩
    have hcl : Cl G lam r gd i (lam * q) fun s => R' ((α + β) * q - lam * q + s) :=
      Cl.shift (i := i) (W := lam * r m) ⟨hR'w, hmin⟩ le_rfl (by omega)
    have hteam' := (htm i (φ i (R' ((α + β) * q))) him.le).2 _ hcl (by
      rw [show (α + β) * q - lam * q + lam * q = (α + β) * q by omega, SimpleGraph.dist_comm]
      exact hfar)
    obtain ⟨y, s, hs, hct⟩ := hteam'
    have hs' : s ≤ lam * q := hs
    obtain ⟨x, hx, hxs⟩ := hsh (hist T₁ R) ⟨⟨i, him⟩, ⟨α, hα⟩, ⟨β, hβ⟩, γ, y⟩
    have hnear := hPr R hR x hx (T + α * q) (by omega)
    have hgo := hQ2 x (some ⟨⟨i, him⟩, ⟨α, hα⟩, ⟨β, hβ⟩, γ, y⟩) ⟨⟨i, him⟩, ⟨α, hα⟩, ⟨β, hβ⟩, γ, y⟩ rfl R n (by
      have b1 := hG.dist_triangle (u := (Pr x).pos (T + α * q) R) (v := R' (α * q))
        (w := φ i (R' ((α + β) * q)))
      have b2 := hG.dist_triangle (u := R' (α * q)) (v := R' ((α + β) * q)) (w := φ i (R' ((α + β) * q)))
      dsimp only
      change G.dist ((Pr x).pos (T + α * q) R) (en i (R' (α * q)) γ) ≤ n
      rw [hγ]
      change G.dist _ (R' (α * q)) ≤ _ at hnear
      omega) (by change α * q + n + lam * q ≤ (α + β) * q; omega) s
    refine ⟨.inl x, T + ((α + β) * q - lam * q) + s, by omega, ?_⟩
    change Step G ((Pres x).pos _ R) _
    rw [hPres, hxs]
    dsimp only at hgo
    change _ = (tm i (en i (R' (α * q)) γ) y).pos s _ at hgo
    rw [hγ] at hgo
    have e1 : ∀ s, R (T + ((α + β) * q - lam * q) + s) = R' ((α + β) * q - lam * q + s) := fun s => by
      rw [hR']; dsimp only; rw [add_assoc]
    change (Q x _).pos (T + ((α + β) * q - lam * q) + s) R = _ at hgo
    rw [hgo, e1]
    have e2 : (fun s => R (T + ((α + β) * q - lam * q) + s)) = fun s => R' ((α + β) * q - lam * q + s) :=
      funext e1
    change Step G ((tm i _ y).pos s fun s => R (T + ((α + β) * q - lam * q) + s)) _
    rw [e2]; exact hct

end Cops
