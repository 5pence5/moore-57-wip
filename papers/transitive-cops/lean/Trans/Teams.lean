import Trans.First
import Cops.Main

/-!
# Teams of cops, and reserves that trail the robber
-/

open Finset
open scoped Classical

namespace Cops

variable {V : Type} {G : SimpleGraph V}

/-- The robber stays or moves along edges. -/
def IsWalk (G : SimpleGraph V) (R : ℕ → V) : Prop := ∀ t, Step G (R t) (R (t + 1))

lemma IsWalk.shift {R : ℕ → V} (h : IsWalk G R) (s : ℕ) : IsWalk G fun t => R (s + t) := fun t => h (s + t)

/-- Plans that together catch every walk give a win. -/
theorem copsWin_of_plans [Nonempty V] {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ}
    (hk : Fintype.card ι ≤ k) (P : ι → Plan G) (T : ℕ)
    (h : ∀ R, IsWalk G R → ∃ i, (P i).Catches R T) : CopsWin G k := by
  obtain ⟨x⟩ := ‹Nonempty V›
  refine copsWin_of_fintype hk (fun i => (P i).pos 0 fun _ => x) fun r => ?_
  have := win_of_plans P T h T 0 (by simp) (fun _ => r) (by simp) (by simp)
  have e : (fun i => (P i).pos 0 fun _ => r) = fun i => (P i).pos 0 fun _ => x := by
    funext i; exact (P i).adapted _ _ _ (by simp)
  rwa [e] at this

/-- A win gives plans that catch every walk in bounded time. -/
theorem plans_of_win [Fintype V] {ι : Type*} {c : ι → V} {r : V} (h : Win G c r) :
    ∃ (T : ℕ) (P : ι → Plan G), (∀ i R, (P i).pos 0 R = c i) ∧
      ∀ R, IsWalk G R → R 0 = r → ∃ i, (P i).Catches R T := by
  induction h with
  | capture c r i h =>
    refine ⟨0, fun i => ⟨fun _ _ => c i, fun _ _ _ _ => rfl, fun _ _ => .inl rfl⟩, fun _ _ => rfl, ?_⟩
    intro R _ hR
    exact ⟨i, 0, le_rfl, by rw [hR]; exact h⟩
  | step c c' r hm _ ih =>
    have ih' : ∀ r', ∃ (T : ℕ) (P : ι → Plan G), (∀ i R, (P i).pos 0 R = c' i) ∧
        (Step G r r' → ∀ R, IsWalk G R → R 0 = r' → ∃ i, (P i).Catches R T) := by
      intro r'
      by_cases hr : Step G r r'
      · obtain ⟨T, P, h1, h2⟩ := ih r' hr
        exact ⟨T, P, h1, fun _ => h2⟩
      · exact ⟨0, fun i => ⟨fun _ _ => c' i, fun _ _ _ _ => rfl, fun _ _ => .inl rfl⟩, fun _ _ => rfl,
          fun h => absurd h hr⟩
    choose T P h1 h2 using ih'
    refine ⟨univ.sup T + 1, fun i => ⟨fun t R => match t with
      | 0 => c i
      | t + 1 => (P (R 1) i).pos t fun s => R (s + 1), ?_, ?_⟩, fun _ _ => rfl, ?_⟩
    · intro t R R' hR
      cases t with
      | zero => rfl
      | succ t =>
        cases t with
        | zero => dsimp only; rw [h1, h1]
        | succ t =>
          dsimp only
          rw [hR 1 (by omega)]
          exact (P _ i).adapted _ _ _ fun s hs => hR _ (by omega)
    · intro t R
      cases t with
      | zero => dsimp only; rw [h1]; exact hm i
      | succ t => exact (P (R 1) i).legal t _
    · intro R hW hR
      obtain ⟨i, t, ht, hc⟩ := h2 (R 1) (by rw [← hR]; exact hW 0) (fun s => R (s + 1))
        (fun s => hW (s + 1)) rfl
      refine ⟨i, t + 1, ?_, hc⟩
      have := le_sup (f := T) (mem_univ (R 1))
      omega

/-- The same for all starting points of the robber at once. -/
theorem plans_of_copsWin [Fintype V] {k : ℕ} (h : CopsWin G k) :
    ∃ (T : ℕ) (c : Fin k → V) (P : Fin k → Plan G), (∀ i R, (P i).pos 0 R = c i) ∧
      ∀ R, IsWalk G R → ∃ i, (P i).Catches R T := by
  obtain ⟨c, h⟩ := h
  choose T P h1 h2 using fun r => plans_of_win (h r)
  refine ⟨univ.sup T, c, fun i => ⟨fun t R => (P (R 0) i).pos t R, ?_, ?_⟩, fun i R => h1 _ _ _, ?_⟩
  · intro t R R' hR
    cases t with
    | zero => rw [h1, h1]
    | succ t => rw [hR 0 (by omega)]; exact (P _ i).adapted _ _ _ hR
  · intro t R; exact (P (R 0) i).legal t R
  · intro R hW
    obtain ⟨i, t, ht, hc⟩ := h2 (R 0) R hW rfl
    exact ⟨i, t, ht.trans (le_sup (f := T) (mem_univ (R 0))), hc⟩

/-- A team that wins on a graph `E` with longer steps gets one of its members close to the robber of `G`, where
that member stays. It can start from any vertices. -/
theorem attach [Fintype V] (hG : G.Connected) {E : SimpleGraph V} {e k : ℕ} (he : 0 < e)
    (h1 : ∀ u v, Step E u v → G.dist u v ≤ e) (h2 : ∀ u v, G.dist u v ≤ e → Step E u v)
    (hw : CopsWin E k) :
    ∃ (T : ℕ) (P : Fin k → V → Plan G) (J : (ℕ → V) → Option (Fin k)),
      (∀ i y R, (P i y).pos 0 R = y) ∧ (∀ R R', (∀ s < T, R s = R' s) → J R = J R') ∧
      ∀ R, IsWalk G R → ∃ i, J R = some i ∧ ∀ y t, T ≤ t → G.dist ((P i y).pos t R) (R t) ≤ 3 * e := by
  obtain ⟨Te, c, Q, hQ0, hQ⟩ := plans_of_copsWin hw
  set D := univ.sup fun p : V × V => G.dist p.1 p.2 with hD
  have hDle : ∀ u v, G.dist u v ≤ D := fun u v =>
    le_sup (f := fun p : V × V => G.dist p.1 p.2) (mem_univ (u, v))
  -- the robber seen every `e` steps
  set ρ : (ℕ → V) → ℕ → V := fun R s => R ((D + s + 1) * e) with hρ
  have hρs : ∀ R, IsWalk G R → ∀ s, G.dist (ρ R s) (ρ R (s + 1)) ≤ e := by
    intro R hR s
    have := dist_walk hG hR ((D + s + 1) * e) e
    rwa [show (D + s + 1) * e + e = (D + (s + 1) + 1) * e by ring] at this
  set ct : Fin k → (ℕ → V) → ℕ → Prop := fun i R j => G.dist ((Q i).pos j (ρ R)) (ρ R j) ≤ e with hct
  set q : Fin k → ℕ → (ℕ → V) → V := fun i j R =>
    if ∃ s < j, ct i R s then ρ R (j - 1) else (Q i).pos j (ρ R) with hq
  have hqd : ∀ i R, IsWalk G R → ∀ j, G.dist (q i j R) (q i (j + 1) R) ≤ e := by
    intro i R hR j
    rw [hq]; dsimp only
    by_cases a : ∃ s < j, ct i R s
    · have b : ∃ s < j + 1, ct i R s := by
        obtain ⟨s, hs, h⟩ := a; exact ⟨s, by omega, h⟩
      rw [ite_eq_left a, ite_eq_left b]
      obtain ⟨s, hs, _⟩ := a
      have := hρs R hR (j - 1)
      rwa [show j - 1 + 1 = j + 1 - 1 by omega] at this
    · rw [ite_eq_right a]
      split_ifs with b
      · obtain ⟨s, hs, h⟩ := b
        have : s = j := by
          by_contra hne
          exact a ⟨s, by omega, h⟩
        subst this
        simpa using h
      · exact h1 _ _ ((Q i).legal j _)
  have hqa : ∀ i j R R', (∀ s ≤ (D + j) * e, R s = R' s) → q i j R = q i j R' := by
    intro i j R R' h
    have e1 : ∀ s < j, ρ R s = ρ R' s := fun s hs => h _ (Nat.mul_le_mul_right _ (by omega))
    have e2 : ∀ s ≤ j, (Q i).pos s (ρ R) = (Q i).pos s (ρ R') := fun s hs =>
      (Q i).adapted _ _ _ fun u hu => e1 u (by omega)
    have e3 : (∃ s < j, ct i R s) ↔ ∃ s < j, ct i R' s := by
      refine exists_congr fun s => and_congr_right fun hs => ?_
      rw [hct]; dsimp only; rw [e1 s hs, e2 s hs.le]
    rw [hq]; dsimp only
    by_cases a : ∃ s < j, ct i R s
    · rw [ite_eq_left a, ite_eq_left (e3.1 a)]
      obtain ⟨s, hs, _⟩ := a
      exact e1 _ (by omega)
    · rw [ite_eq_right a, ite_eq_right (fun h => a (e3.2 h)), e2 j le_rfl]
  -- first walk to the starting position, then follow `q`
  set p : Fin k → V → ℕ → (ℕ → V) → V := fun i y j R =>
    if j < D then along hG y (c i) (j * e) else q i (j - D) R with hp
  have hq0 : ∀ i R, q i 0 R = c i := fun i R => by rw [hq]; simp [hQ0]
  have hal : ∀ y i, along hG y (c i) (D * e) = c i := fun y i =>
    along_end hG ((hDle _ _).trans (Nat.le_mul_of_pos_right _ he))
  have hpl : ∀ i y, ∃ P : Plan G, (∀ R, P.pos 0 R = y) ∧ ∀ R, IsWalk G R →
      ∀ j, P.pos ((D + j + 1) * e) R = q i j R := by
    intro i y
    by_cases hD0 : D = 0
    · have hy : y = c i := hG.dist_eq_zero_iff.1 (by have := hDle y (c i); omega)
      obtain ⟨P, a1, a2, a3, a4⟩ := blockPlan' hG he (q i) (fun _ _ => by rw [hq0, hq0])
        (fun j R R' h => hqa i j R R' (by rw [hD0]; simpa using h))
      refine ⟨⟨P, a1, a2⟩, fun R => by change P 0 R = y; rw [a3, hq0, hy], fun R hR j => ?_⟩
      rw [hD0, zero_add]; exact a4 R (hqd i R hR) j
    · obtain ⟨P, a1, a2, a3, a4⟩ := blockPlan' hG he (p i y)
        (fun _ _ => by rw [hp]; simp [Nat.pos_of_ne_zero hD0])
        (fun j R R' h => by
          rw [hp]; dsimp only
          split_ifs with hj
          · rfl
          · exact hqa i _ R R' (by rw [show D + (j - D) = j by omega]; exact h))
      refine ⟨⟨P, a1, a2⟩, fun R => ?_, fun R hR j => ?_⟩
      · change P 0 R = y
        rw [a3, hp]; simp [Nat.pos_of_ne_zero hD0, along_zero]
      · dsimp only
        rw [a4 R ?_ (D + j), hp]
        · simp
        · intro j
          rw [hp]; dsimp only
          by_cases h3 : j + 1 < D
          · rw [ite_eq_left h3, ite_eq_left (by omega)]
            have := dist_walk hG (along_step hG y (c i)) (j * e) e
            rwa [show j * e + e = (j + 1) * e by ring] at this
          · rw [ite_eq_right h3]
            by_cases h4 : j < D
            · rw [ite_eq_left h4, show j + 1 - D = 0 by omega, hq0]
              have := dist_walk hG (along_step hG y (c i)) (j * e) e
              rwa [show j * e + e = D * e by rw [show D = j + 1 by omega]; ring, hal] at this
            · rw [ite_eq_right h4, show j + 1 - D = (j - D) + 1 by omega]
              exact hqd i R hR _
  choose P hP0 hP using hpl
  set pr : (ℕ → V) → Fin k → Prop := fun R i => ∃ s < Te + 1, ct i R s with hpr
  refine ⟨(D + Te + 2) * e, P, fun R => if h : ∃ i, pr R i then some h.choose else none, hP0, ?_, ?_⟩
  · intro R R' h
    have e1 : ∀ s < Te + 1, ρ R s = ρ R' s := fun s hs => h _ (Nat.mul_lt_mul_of_pos_right (by omega) he)
    have : pr R = pr R' := by
      funext i
      refine propext (exists_congr fun s => and_congr_right fun hs => ?_)
      rw [hct]; dsimp only
      rw [e1 s hs, (Q i).adapted s (ρ R) (ρ R') fun u hu => e1 u (by omega)]
    simp only [this]
  · intro R hR
    have hex : ∃ i, pr R i := by
      obtain ⟨i, s, hs, hc⟩ := hQ (ρ R) fun s => h2 _ _ (hρs R hR s)
      exact ⟨i, s, by omega, h1 _ _ hc⟩
    refine ⟨hex.choose, by dsimp only; rw [dite_eq_left hex], fun y t ht => ?_⟩
    obtain ⟨s, hs, hc⟩ := hex.choose_spec
    set i := hex.choose
    -- the last multiple of `e` before `t`
    obtain ⟨j, hj1, hj2⟩ : ∃ j, Te + 1 ≤ j ∧ (D + j + 1) * e ≤ t ∧ t < (D + j + 1) * e + e := by
      have h3 : D + Te + 2 ≤ t / e := (Nat.le_div_iff_mul_le he).2 ht
      refine ⟨t / e - D - 1, by omega, ?_⟩
      rw [show D + (t / e - D - 1) + 1 = t / e by omega]
      have := Nat.div_add_mod t e
      have := Nat.mod_lt t he
      rw [mul_comm (t / e)]; omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj2.1
    have a1 := hP i y R hR j
    rw [hq] at a1; dsimp only at a1
    rw [ite_eq_left ⟨s, by omega, hc⟩] at a1
    have a2 := dist_walk hG (fun t => (P i y).legal t R) ((D + j + 1) * e) d
    rw [a1] at a2
    have a3 := dist_walk hG hR ((D + j + 1) * e) d
    have a4 := hρs R hR (j - 1)
    rw [show j - 1 + 1 = j by omega] at a4
    have a5 := hG.dist_triangle (u := (P i y).pos ((D + j + 1) * e + d) R) (v := ρ R (j - 1))
      (w := R ((D + j + 1) * e + d))
    have a6 := hG.dist_triangle (u := ρ R (j - 1)) (v := ρ R j) (w := R ((D + j + 1) * e + d))
    rw [SimpleGraph.dist_comm] at a2
    change G.dist (ρ R j) _ ≤ d at a3
    omega

/-- Follow `P`; at time `t₀`, if the walk so far is not in `K`, change to another plan. -/
theorem switchIf (P : Plan G) (t₀ : ℕ) (K : (ℕ → Option V) → Prop) (Q : V → (ℕ → Option V) → Plan G)
    (hQ : ∀ y h r, (Q y h).pos 0 r = y) :
    ∃ P' : Plan G, (∀ r, K (hist t₀ r) → ∀ t, P'.pos t r = P.pos t r) ∧ (∀ t ≤ t₀, ∀ r, P'.pos t r = P.pos t r) ∧
      ∀ r, ¬ K (hist t₀ r) → ∀ t,
        P'.pos (t₀ + t) r = (Q (P.pos t₀ r) (hist t₀ r)).pos t fun s => r (t₀ + s) := by
  obtain ⟨S, h1, h2⟩ : ∃ S : Plan G, (∀ t ≤ t₀, ∀ r, S.pos t r = P.pos t r) ∧
      ∀ t r, S.pos (t₀ + t) r = (Q (P.pos t₀ r) (hist t₀ r)).pos t fun s => r (t₀ + s) :=
    switch' P t₀ Q hQ
  refine ⟨⟨fun t r => if t ≤ t₀ ∨ K (hist t₀ r) then P.pos t r else S.pos t r, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t r r' h
    by_cases ht : t ≤ t₀
    · simp only [ht, true_or, ite_true]; exact P.adapted t r r' h
    · have e : hist t₀ r = hist t₀ r' := hist_eq.2 fun i hi => h i (by omega)
      rw [e, P.adapted t r r' h, S.adapted t r r' h]
  · intro t r
    by_cases hK : K (hist t₀ r)
    · simp only [hK, or_true, ite_true]; exact P.legal t r
    · by_cases ht : t + 1 ≤ t₀
      · simp only [ht, show t ≤ t₀ by omega, true_or, ite_true]; exact P.legal t r
      · rw [ite_eq_right (by tauto : ¬ (t + 1 ≤ t₀ ∨ K (hist t₀ r)))]
        split_ifs with h3
        · rw [← h1 t (by tauto) r]; exact S.legal t r
        · exact S.legal t r
  · intro r hK t; simp [hK]
  · intro t ht r; simp [ht]
  · intro r hK t
    dsimp only
    split_ifs with h3
    · obtain rfl : t = 0 := by have := h3.resolve_right hK; omega
      rw [hQ]; rfl
    · exact h2 t r

/-- **Reserves** (Lemma 4.1 of the paper). If `k` cops win on `E`, then of any `n ≥ k + M` cops some `M` are
within `3 e` of the robber from some time on. Who they are is known at that time. -/
theorem reserves [Fintype V] (hG : G.Connected) {E : SimpleGraph V} {e k n : ℕ} (he : 0 < e)
    (h1 : ∀ u v, Step E u v → G.dist u v ≤ e) (h2 : ∀ u v, G.dist u v ≤ e → Step E u v)
    (hw : CopsWin E k) (M : ℕ) (hM : k + M ≤ n) :
    ∃ (T : ℕ) (P : Fin n → Plan G) (I : (ℕ → Option V) → Finset (Fin n)),
      (∀ h, #(I h) = M) ∧
      ∀ R, IsWalk G R → ∀ i ∈ I (hist T R), ∀ t, T ≤ t → G.dist ((P i).pos t R) (R t) ≤ 3 * e := by
  obtain ⟨T₁, Q, J, hQ0, hJ, hQ⟩ := attach hG he h1 h2 hw
  obtain ⟨x⟩ := hG.nonempty
  induction M with
  | zero => exact ⟨0, fun _ => ⟨fun _ _ => x, fun _ _ _ _ => rfl, fun _ _ => .inl rfl⟩, fun _ => ∅,
      by simp, by simp⟩
  | succ M ih =>
    obtain ⟨T, P, I, hI, hP⟩ := ih (by omega)
    -- the free cops take the places in the team
    have hemb : ∀ h, ∃ f : Fin k ↪ Fin n, ∀ j, f j ∉ I h := by
      intro h
      have hc : Fintype.card (Fin k) ≤ Fintype.card {i // i ∈ (I h)ᶜ} := by
        rw [Fintype.card_coe, card_compl, hI, Fintype.card_fin, Fintype.card_fin]; omega
      obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
      exact ⟨g.trans (Function.Embedding.subtype _), fun j => by
        have := (g j).2
        rw [mem_compl] at this; exact this⟩
    choose f hf using hemb
    have hstay : ∀ y : V, ∃ S : Plan G, ∀ t r, S.pos t r = y := fun y =>
      ⟨⟨fun _ _ => y, fun _ _ _ _ => rfl, fun _ _ => .inl rfl⟩, fun _ _ => rfl⟩
    choose S hS using hstay
    have hnew : ∀ i, ∃ P' : Plan G, (∀ r, i ∈ I (hist T r) → ∀ t, P'.pos t r = (P i).pos t r) ∧
        ∀ r j, f (hist T r) j = i → ∀ t, P'.pos (T + t) r =
          (Q j ((P i).pos T r)).pos t fun s => r (T + s) := by
      intro i
      obtain ⟨P', a1, _, a3⟩ := switchIf (P i) T (fun h => i ∈ I h)
        (fun y h => if hj : ∃ j, f h j = i then Q hj.choose y else S y)
        (fun y h r => by
          split_ifs
          · exact hQ0 _ _ _
          · exact hS _ _ _)
      refine ⟨P', a1, fun r j hj t => ?_⟩
      rw [a3 r (by rw [← hj]; exact hf _ j)]
      have hex : ∃ j, f (hist T r) j = i := ⟨j, hj⟩
      rw [dite_eq_left hex]
      have : hex.choose = j := (f _).injective (hex.choose_spec.trans hj.symm)
      rw [this]
    choose P' hP1 hP2 using hnew
    -- read the walk back from its history
    set rd : (ℕ → Option V) → ℕ → V := fun h s => (h s).getD x with hrd
    have hrd' : ∀ R s, s < T + T₁ → rd (hist (T + T₁) R) s = R s := fun R s hs => by
      rw [hrd]; simp [hist, hs]
    set nx : (ℕ → Option V) → Finset (Fin n) := fun h =>
      match J fun s => rd h (T + s) with
      | some j => insert (f (hist T (rd h)) j) (I (hist T (rd h)))
      | none => (exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := M + 1)
          (by rw [card_univ, Fintype.card_fin]; omega)).choose with hnx
    refine ⟨T + T₁, P', nx, fun h => ?_, fun R hR i hi t ht => ?_⟩
    · rw [hnx]; dsimp only
      split
      · rw [card_insert_of_notMem (hf _ _), hI]
      · exact (exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := M + 1)
          (by rw [card_univ, Fintype.card_fin]; omega)).choose_spec.2
    · obtain ⟨j, hj1, hj2⟩ := hQ _ (hR.shift T)
      have e1 : hist T (rd (hist (T + T₁) R)) = hist T R := hist_eq.2 fun s hs => hrd' R s (by omega)
      have e2 : J (fun s => rd (hist (T + T₁) R) (T + s)) = some j := by
        rw [← hj1]; exact hJ _ _ fun s hs => hrd' R _ (by omega)
      rw [hnx] at hi; dsimp only at hi
      rw [e2, e1] at hi
      dsimp only at hi
      rcases mem_insert.1 hi with rfl | hi
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
        rw [hP2 _ R j rfl]
        exact hj2 _ d (by omega)
      · rw [hP1 i R hi]
        exact hP R hR i hi t (by omega)

/-- The class of walks that matters for a team depends on finitely many positions only. -/
def Local (C : (ℕ → V) → Prop) (W : ℕ) : Prop :=
  ∀ R R', IsWalk G R' → (∀ t ≤ W, R t = R' t) → C R → C R'

/-- Enough cops at one vertex catch every walk of the class that ends near it. -/
theorem team [Fintype V] {C : (ℕ → V) → Prop} {W r N : ℕ} {p : ℝ} (h : Good G W r C p) (hp1 : p ≤ 1)
    (hC : ∀ R, C R → IsWalk G R) (hloc : Local (G := G) C W)
    (hN : (Fintype.card V : ℝ) ^ (W + 1) * (1 - p) ^ N < 1) (x : V) :
    ∃ P : Fin N → Plan G, (∀ i R, (P i).pos 0 R = x) ∧
      ∀ R, C R → G.dist x (R W) ≤ r → ∃ i, (P i).Catches R W := by
  set S₀ : Finset (Fin (W + 1) → V) := univ.filter fun w => C (ext w) ∧ G.dist x (ext w W) ≤ r with hS₀
  have key : ∀ N, ∃ P : Fin N → Plan G, (∀ i R, (P i).pos 0 R = x) ∧
      (#(S₀.filter fun w => ∀ i, ¬ (P i).Catches (ext w) W) : ℝ) ≤ #S₀ * (1 - p) ^ N := by
    intro N
    induction N with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
    | succ N ih =>
      obtain ⟨P, h0, h1⟩ := ih
      set S := S₀.filter fun w => ∀ i, ¬ (P i).Catches (ext w) W with hS
      obtain ⟨Q, h2, h3⟩ := h x {w // w ∈ S} (fun w => ext w.1)
        (fun w => (mem_filter.1 (mem_filter.1 w.2).1).2.1)
        (fun w => (mem_filter.1 (mem_filter.1 w.2).1).2.2)
      refine ⟨Fin.cons Q P, fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact h2
        · simpa using h0 i
      · rw [Fintype.card_coe] at h3
        have e1 : (S₀.filter fun w => ∀ i : Fin (N + 1), ¬ ((Fin.cons Q P : Fin (N + 1) → Plan G) i).Catches
            (ext w) W) = S.filter fun w => ¬ Q.Catches (ext w) W := by
          ext w; simp only [hS, mem_filter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]; tauto
        have e2 : #(univ.filter fun w : {w // w ∈ S} => Q.Catches (ext w.1) W) =
            #(S.filter fun w => Q.Catches (ext w) W) := by
          rw [← card_map (Function.Embedding.subtype _)]
          congr 1
          ext w
          simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply,
            Subtype.exists, exists_and_right, exists_eq_right]
          constructor
          · rintro ⟨a, b⟩; exact ⟨a, b⟩
          · rintro ⟨a, b⟩; exact ⟨a, b⟩
        have e3 := card_filter_add_card_filter_not (s := S) (fun w => Q.Catches (ext w) W)
        have e3' : (#(S.filter fun w => Q.Catches (ext w) W) : ℝ) +
            #(S.filter fun w => ¬ Q.Catches (ext w) W) = #S := by exact_mod_cast e3
        rw [e1]
        rw [e2] at h3
        calc (#(S.filter fun w => ¬ Q.Catches (ext w) W) : ℝ) ≤ #S * (1 - p) := by linarith
          _ ≤ #S₀ * (1 - p) ^ N * (1 - p) := mul_le_mul_of_nonneg_right h1 (by linarith)
          _ = _ := by ring
  obtain ⟨P, h0, h1⟩ := key N
  refine ⟨P, h0, fun R hR hx => ?_⟩
  by_contra hno
  push Not at hno
  have hw : ∀ t ≤ W, ext (fun i : Fin (W + 1) => R i) t = R t := fun t ht => ext_restrict R ht
  have hew : IsWalk G (ext fun i : Fin (W + 1) => R i) := by
    intro t
    by_cases ht : t + 1 ≤ W
    · rw [hw t (by omega), hw _ ht]; exact hC R hR t
    · left; change R (min t W) = R (min (t + 1) W); congr 1; omega
  have hmem : (fun i : Fin (W + 1) => R i) ∈ S₀.filter fun w => ∀ i, ¬ (P i).Catches (ext w) W := by
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hloc R _ hew (fun t ht => (hw t ht).symm) hR, ?_⟩, ?_⟩
    · rw [hw W le_rfl]; exact hx
    · rintro i ⟨t, ht, hc⟩
      refine hno i ⟨t, ht, ?_⟩
      rw [hw t ht, (P i).adapted t _ R fun s hs => hw s (by omega)] at hc
      exact hc
  have h2 : (1 : ℝ) ≤ #(S₀.filter fun w => ∀ i, ¬ (P i).Catches (ext w) W) := by
    exact_mod_cast card_pos.2 ⟨_, hmem⟩
  have h3 : (#S₀ : ℝ) ≤ (Fintype.card V : ℝ) ^ (W + 1) := by
    have := card_le_univ S₀
    rw [Fintype.card_fun, Fintype.card_fin] at this
    exact_mod_cast this
  have h4 : (#S₀ : ℝ) * (1 - p) ^ N ≤ (Fintype.card V : ℝ) ^ (W + 1) * (1 - p) ^ N :=
    mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) _)
  linarith

end Cops
