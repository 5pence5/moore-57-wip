import Mathlib

/-!
# Cops and robbers: from few surviving walks to a win

The game, plans for single cops, and the theorem that a family of plans which lets fewer than
`(m+1)^T` robber walks survive wins together with `m` guards and one spare cop, on a connected
two-coloured graph in which any two different vertices of one colour have a common neighbour.
-/

open Finset
open scoped Classical

namespace Cops

variable {V : Type*} (G : SimpleGraph V)

/-- One move: stay or go along an edge. -/
def Step (a b : V) : Prop := a = b ∨ G.Adj a b

/-- The cops, who are to move, can force a capture from cop positions `c` and robber position `r`. -/
inductive Win {ι : Type*} : (ι → V) → V → Prop
  | capture (c : ι → V) (r : V) (i : ι) (h : Step G (c i) r) : Win c r
  | step (c c' : ι → V) (r : V) (hm : ∀ i, Step G (c i) (c' i))
      (h : ∀ r', Step G r r' → Win c' r') : Win c r

/-- `k` cops win: they choose positions, then the robber chooses one, then the cops move first. -/
def CopsWin (k : ℕ) : Prop := ∃ c : Fin k → V, ∀ r, Win G c r

/-- A plan for one cop: its position after `t` robber moves, given the robber's walk so far. -/
structure Plan where
  pos : ℕ → (ℕ → V) → V
  adapted : ∀ t r r', (∀ s < t, r s = r' s) → pos t r = pos t r'
  legal : ∀ t r, Step G (pos t r) (pos (t + 1) r)

variable {G}

/-- The plan catches the walk `r` at some time up to `T`. -/
def Plan.Catches (P : Plan G) (r : ℕ → V) (T : ℕ) : Prop :=
  ∃ t ≤ T, Step G (P.pos t r) (r t)

lemma Win.reindex {ι κ : Type*} (e : κ → ι) (he : Function.Surjective e) {c : ι → V} {r : V}
    (h : Win G c r) : Win G (c ∘ e) r := by
  induction h with
  | capture c r i h =>
    obtain ⟨j, rfl⟩ := he i
    exact .capture _ _ j h
  | step c c' r hm _ ih => exact .step _ (c' ∘ e) _ (fun j => hm (e j)) ih

lemma copsWin_of_fintype {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ} (hk : Fintype.card ι ≤ k)
    (c : ι → V) (h : ∀ r, Win G c r) : CopsWin G k := by
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by simpa using hk)
  exact ⟨c ∘ Function.invFun f, fun r =>
    (h r).reindex _ (Function.invFun_surjective f.injective)⟩

/-- All cops together: plans, guards, spare cop. -/
def mk {ι : Type*} {m : ℕ} (a : ι → V) (g : Fin m → V) (s : V) : ι ⊕ Fin m ⊕ Unit → V :=
  Sum.elim a (Sum.elim g fun _ => s)

/-- If the robber passes, only the spare cop moves, and it gets closer. -/
lemma loop {ι : Type*} {m : ℕ} (hG : G.Connected) (a : ι → V) (g : Fin m → V) (r : V)
    (h : ∀ s u, G.Adj r u → Win G (mk a g s) u) (s : V) : Win G (mk a g s) r := by
  induction hn : G.dist s r using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hsr : s = r
    · exact .capture _ _ (.inr (.inr ())) (.inl hsr)
    · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist s r
      cases p with
      | nil => exact absurd rfl hsr
      | @cons _ s' _ hadj q =>
        have hlt : G.dist s' r < n := by
          have := SimpleGraph.dist_le q
          simp only [SimpleGraph.Walk.length_cons] at hp
          omega
        refine .step _ (mk a g s') _ ?_ ?_
        · rintro (i | i | i)
          · exact .inl rfl
          · exact .inl rfl
          · exact .inr hadj
        · rintro r' (rfl | hr)
          · exact ih _ hlt s' rfl
          · exact h _ _ hr

lemma move {ι : Type*} {m : ℕ} (hG : G.Connected) (a a' : ι → V) (g g' : Fin m → V) (r s : V)
    (ha : ∀ i, Step G (a i) (a' i)) (hg : ∀ i, Step G (g i) (g' i))
    (h : ∀ s u, G.Adj r u → Win G (mk a' g' s) u) : Win G (mk a g s) r := by
  refine .step _ (mk a' g' s) _ ?_ ?_
  · rintro (i | i | i)
    · exact ha i
    · exact hg i
    · exact .inl rfl
  · rintro r' (rfl | hr)
    · exact loop hG a' g' _ h s
    · exact h _ _ hr

variable [Fintype V]

/-- A finite walk as an infinite sequence, constant from time `T` on. -/
def ext {T : ℕ} (w : Fin (T + 1) → V) (t : ℕ) : V := w ⟨min t T, by omega⟩

omit [Fintype V] in
lemma ext_restrict {T : ℕ} (r : ℕ → V) {t : ℕ} (ht : t ≤ T) :
    ext (fun i : Fin (T + 1) => r i) t = r t := by simp [ext, ht]

variable (G) in
/-- Robber walks of length `T` which no plan catches. -/
noncomputable def surv {ι : Type*} (P : ι → Plan G) (T : ℕ) : Finset (Fin (T + 1) → V) :=
  univ.filter fun w =>
    (∀ t < T, G.Adj (ext w t) (ext w (t + 1))) ∧ ∀ i, ¬ (P i).Catches (ext w) T

/-- `w` begins with the first `t+1` positions of `r`. -/
def Agree {T : ℕ} (t : ℕ) (r : ℕ → V) (w : Fin (T + 1) → V) : Prop :=
  ∀ s ∈ Finset.range (t + 1), ext w s = r s

/-- Survivors that begin with the first `t+1` positions of `r`. -/
noncomputable def cnt {T : ℕ} (S : Finset (Fin (T + 1) → V)) (t : ℕ) (r : ℕ → V) : ℕ :=
  #(S.filter (Agree t r))

omit [Fintype V] in
lemma exists_guard_set {T : ℕ} (S : Finset (Fin (T + 1) → V)) (t m : ℕ) (r : ℕ → V)
    (N : Finset V) : ∃ B ⊆ N, #B ≤ m ∧
      ∀ u ∈ N, u ∉ B → (m + 1) * cnt S (t + 1) (Function.update r (t + 1) u) ≤ cnt S t r := by
  set f : V → ℕ := fun u => cnt S (t + 1) (Function.update r (t + 1) u) with hf
  refine ⟨N.filter fun u => cnt S t r < (m + 1) * f u, filter_subset _ _, ?_, ?_⟩
  · by_contra hB
    push Not at hB
    set B := N.filter fun u => cnt S t r < (m + 1) * f u
    have h1 : ∑ u ∈ B, f u ≤ cnt S t r := by
      have : ∑ u ∈ B, f u = #(B.biUnion fun u =>
          S.filter (Agree (t + 1) (Function.update r (t + 1) u))) := by
        rw [card_biUnion]
        · rfl
        · intro u _ v _ huv
          rw [Function.onFun, disjoint_left]
          intro w hw hw'
          have a := (mem_filter.1 hw).2 (t + 1) (by simp)
          have b := (mem_filter.1 hw').2 (t + 1) (by simp)
          simp only [Function.update_self] at a b
          exact huv (a.symm.trans b)
      rw [this]
      refine card_le_card fun w hw => ?_
      obtain ⟨u, _, hw⟩ := mem_biUnion.1 hw
      obtain ⟨hS, hw⟩ := mem_filter.1 hw
      refine mem_filter.2 ⟨hS, fun s hs => ?_⟩
      rw [mem_range] at hs
      rw [hw s (by rw [mem_range]; omega), Function.update_of_ne (by omega)]
    have h2 : ∑ u ∈ B, (cnt S t r + 1) ≤ ∑ u ∈ B, (m + 1) * f u :=
      sum_le_sum fun u hu => (mem_filter.1 hu).2
    rw [← mul_sum, sum_const, smul_eq_mul] at h2
    nlinarith
  · intro u hu hB
    by_contra h
    exact hB (mem_filter.2 ⟨hu, by simpa [hf] using h⟩)

theorem main_win {ι : Type*} (hG : G.Connected) (col : V → Bool)
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (hcom : ∀ u v, col u = col v → u ≠ v → ∃ w, G.Adj u w ∧ G.Adj w v)
    (P : ι → Plan G) (T m : ℕ) :
    ∀ n t, t + n = T → ∀ (r : ℕ → V) (g : Fin m → V) (s : V),
      (∀ x < t, G.Adj (r x) (r (x + 1))) →
      (∀ x < t, ∀ i, ¬ Step G ((P i).pos x r) (r x)) →
      (∀ l, col (g l) ≠ col (r t)) →
      cnt (surv G P T) t r < (m + 1) ^ n →
      Win G (mk (fun i => (P i).pos t r) g s) (r t) := by
  intro n
  induction n with
  | zero =>
    intro t ht r g s hw hnc hg hc
    obtain rfl : t = T := by omega
    by_cases hcap : ∃ i, Step G ((P i).pos t r) (r t)
    · obtain ⟨i, hi⟩ := hcap
      exact .capture _ _ (.inl i) hi
    exfalso
    push Not at hcap
    rw [pow_zero, Nat.lt_one_iff, cnt, card_eq_zero, filter_eq_empty_iff] at hc
    refine hc (x := fun i : Fin (t + 1) => r i) ?_ fun s hs => ext_restrict r (by
      rw [mem_range] at hs; omega)
    refine mem_filter.2 ⟨mem_univ _, fun x hx => ?_, ?_⟩
    · rw [ext_restrict r hx.le, ext_restrict r hx]; exact hw x hx
    · rintro i ⟨x, hx, hst⟩
      rw [ext_restrict r hx, (P i).adapted x _ r fun s hs => ext_restrict r (by omega)] at hst
      rcases hx.lt_or_eq with h | rfl
      · exact hnc x h i hst
      · exact hcap i hst
  | succ n ih =>
    intro t ht r g s hw hnc hg hc
    by_cases hcap : ∃ i, Step G ((P i).pos t r) (r t)
    · obtain ⟨i, hi⟩ := hcap
      exact .capture _ _ (.inl i) hi
    by_cases hcap' : ∃ l, G.Adj (g l) (r t)
    · obtain ⟨l, hl⟩ := hcap'
      exact .capture _ _ (.inr (.inl l)) (.inr hl)
    push Not at hcap hcap'
    obtain ⟨B, hBN, hBm, hB⟩ :=
      exists_guard_set (surv G P T) t m r (univ.filter fun u => G.Adj (r t) u)
    -- new guard positions
    obtain ⟨g', hg', hcg, hguard⟩ : ∃ g' : Fin m → V, (∀ l, Step G (g l) (g' l)) ∧
        (∀ u, G.Adj (r t) u → ∀ l, col (g' l) ≠ col u) ∧ ∀ u ∈ B, ∃ l, G.Adj (g' l) u := by
      by_cases hN : ∃ u, G.Adj (r t) u
      · obtain ⟨u₀, hu₀⟩ := hN
        obtain ⟨f, hf, hfB⟩ : ∃ f : Fin m → V, (∀ l, G.Adj (r t) (f l)) ∧ ∀ u ∈ B, ∃ l, f l = u := by
          refine ⟨fun l => if h : l.1 < #B then (B.equivFin.symm ⟨l.1, h⟩ : V) else u₀, ?_, ?_⟩
          · intro l
            dsimp only
            split_ifs with h
            · exact (mem_filter.1 (hBN (B.equivFin.symm ⟨l.1, h⟩).2)).2
            · exact hu₀
          · intro u hu
            have := (B.equivFin ⟨u, hu⟩).2
            exact ⟨⟨(B.equivFin ⟨u, hu⟩).1, by omega⟩, by simp⟩
        have : ∀ l, ∃ w, G.Adj (g l) w ∧ G.Adj w (f l) := by
          intro l
          refine hcom _ _ ?_ ?_
          · have := hg l
            have := hcol _ _ (hf l)
            revert this; revert this
            cases col (g l) <;> cases col (r t) <;> cases col (f l) <;> simp
          · intro h
            exact hcap' l (h ▸ (hf l).symm)
        choose g' h1 h2 using this
        refine ⟨g', fun l => .inr (h1 l), fun u hu l => ?_, fun u hu => ?_⟩
        · have a := hcol _ _ (h2 l)
          have b := hcol _ _ (hf l)
          have c := hcol _ _ hu
          revert a b c
          cases col (g' l) <;> cases col (r t) <;> cases col (f l) <;> cases col u <;> simp
        · obtain ⟨l, rfl⟩ := hfB u hu
          exact ⟨l, h2 l⟩
      · push Not at hN
        exact ⟨g, fun l => .inl rfl, fun u hu => absurd hu (hN u), fun u hu =>
          absurd (mem_filter.1 (hBN hu)).2 (hN u)⟩
    refine move hG _ (fun i => (P i).pos (t + 1) r) g g' _ s (fun i => (P i).legal t r) hg' ?_
    intro s' u hu
    by_cases huB : u ∈ B
    · obtain ⟨l, hl⟩ := hguard u huB
      exact .capture _ _ (.inr (.inl l)) (.inr hl)
    have hup : ∀ x ≤ t, Function.update r (t + 1) u x = r x := fun x hx =>
      Function.update_of_ne (by omega) _ _
    have key := ih (t + 1) (by omega) (Function.update r (t + 1) u) g' s' ?_ ?_ ?_ ?_
    · have e : (fun i => (P i).pos (t + 1) (Function.update r (t + 1) u)) =
          fun i => (P i).pos (t + 1) r := by
        funext i
        exact (P i).adapted _ _ _ fun x hx => hup x (by omega)
      rw [e, Function.update_self] at key
      exact key
    · intro x hx
      rw [hup x (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
      · rw [hup _ h]; exact hw x h
      · rw [Function.update_self]; exact hu
    · intro x hx i
      rw [hup x (by omega), (P i).adapted x _ r fun y hy => hup y (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
      · exact hnc x h i
      · exact hcap i
    · intro l
      rw [Function.update_self]
      exact hcg u hu l
    · have h1 := hB u (mem_filter.2 ⟨mem_univ _, hu⟩) huB
      rw [pow_succ] at hc
      have : (m + 1) * cnt (surv G P T) (t + 1) (Function.update r (t + 1) u) <
          (m + 1) * (m + 1) ^ n := by rw [mul_comm (m + 1) ((m + 1) ^ n)]; omega
      exact Nat.lt_of_mul_lt_mul_left this

/-- Few surviving walks give a win. -/
theorem copsWin_of_surv {ι : Type*} [Fintype ι] (hG : G.Connected) (col : V → Bool)
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (hcom : ∀ u v, col u = col v → u ≠ v → ∃ w, G.Adj u w ∧ G.Adj w v)
    (P : ι → Plan G) (T m k : ℕ) (h : #(surv G P T) < (m + 1) ^ T)
    (hk : Fintype.card ι + m + 1 ≤ k) : CopsWin G k := by
  obtain ⟨x₀⟩ := hG.nonempty
  have start : ∀ s r, col x₀ ≠ col r →
      Win G (mk (fun i => (P i).pos 0 fun _ => x₀) (fun _ : Fin m => x₀) s) r := by
    intro s r hr
    have := main_win hG col hcol hcom P T m T 0 (by simp) (fun _ => r) (fun _ => x₀) s
      (by simp) (by simp) (fun _ => hr) (lt_of_le_of_lt (card_le_card (filter_subset _ _)) h)
    have e : (fun i => (P i).pos 0 fun _ => r) = fun i => (P i).pos 0 fun _ => x₀ := by
      funext i; exact (P i).adapted _ _ _ (by simp)
    rwa [e] at this
  refine copsWin_of_fintype (ι := ι ⊕ Fin m ⊕ Unit) (by simp; omega)
    (mk (fun i => (P i).pos 0 fun _ => x₀) (fun _ => x₀) x₀) fun r => ?_
  by_cases hr : col x₀ = col r
  · refine loop hG _ _ _ (fun s u hu => start s u ?_) _
    rw [hr]; exact hcol _ _ hu
  · exact start _ _ hr

end Cops
