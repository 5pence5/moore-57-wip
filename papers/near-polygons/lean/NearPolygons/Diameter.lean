import NearPolygons.Common

/-!
# The bipartite diameter problem
-/

open Finset Polynomial Matrix

namespace NearPolygons

/-- The bipartite Moore bound `2 (1 + (d-1) + ⋯ + (d-1)^(k-1))`. -/
def bipartiteMoore (d k : ℕ) : ℕ := 2 * ∑ i ∈ range k, (d - 1) ^ i

lemma bipartiteMoore_eq {k : ℕ} (hk : 1 ≤ k) (z : ℕ) : bipartiteMoore (z + 1) k = 2 * geo z (k - 1) := by
  unfold bipartiteMoore geo; rw [Nat.add_sub_cancel, show k - 1 + 1 = k by omega]

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma nw_sym {q : ℕ} (hreg : ∀ v, G.degree v = q + 1) (i : ℕ) (u v : V) : nw G i u v = nw G i v u := by
  rcases i with _ | _ | i
  · exact F_sym hreg 0 u v
  · exact F_sym hreg 1 u v
  · have h1 := F_sym hreg (i + 2) u v
    have h2 := F_sym hreg i u v
    change nw G (i + 2) u v = nw G (i + 2) v u
    rw [F, F] at h1; omega

lemma F_exists_pos (u v : V) : ∀ i, 1 < F G i u v → ∃ l j, l + 2 * j = i ∧ 1 ≤ l ∧ nw G l u v ≠ 0 := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => intro h; simp only [F, nw] at h; split_ifs at h <;> omega
  | one => intro h; exact ⟨1, 0, rfl, le_rfl, by simp only [F] at h; omega⟩
  | more i h1 _ =>
    intro h
    by_cases h0 : nw G (i + 2) u v = 0
    · obtain ⟨l, j, e, h2, hl⟩ := h1 (by rw [F, h0] at h; omega)
      exact ⟨l, j + 1, by omega, h2, hl⟩
    · exact ⟨i + 2, 0, rfl, by omega, h0⟩

lemma nw_two (u v w : V) (h1 : G.Adj u w) (h2 : G.Adj w v) (h3 : v ≠ u) : nb G 1 u w v = 1 := by
  simp only [nb]
  rw [sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (mem_erase.2 ⟨h3, by simpa using h2⟩) h

/-- A closed walk of length at least four that never turns back gives two walks to one vertex. -/
lemma two_ways {q : ℕ} (hreg : ∀ v, G.degree v = q + 1) (m : ℕ) (u : V) (h : nw G (m + 4) u u ≠ 0) :
    ∃ x, x ≠ u ∧ 1 ≤ nw G 2 u x ∧ 1 ≤ nw G (m + 2) u x ∧ (m = 0 → 2 ≤ nw G 2 u x) := by
  obtain ⟨w, hw, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨x, hx, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  have hw : G.Adj u w := by simpa using hw
  obtain ⟨hxu, hx⟩ := mem_erase.1 hx
  have hx : G.Adj w x := by simpa using hx
  obtain ⟨y, hy, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  obtain ⟨hyw, hy⟩ := mem_erase.1 hy
  have hy' : G.Adj x y := by simpa using hy
  have e1 := nw_two u x w hw hx hxu
  refine ⟨x, hxu, ?_, ?_, ?_⟩
  · rw [← e1]
    exact single_le_sum (f := fun w => nb G 1 u w x) (fun _ _ => Nat.zero_le _) (by simpa using hw)
  · rw [nw_sym hreg]
    exact (Nat.one_le_iff_ne_zero.2 h3).trans
      (single_le_sum (f := fun y => nb G (m + 1) x y u) (fun _ _ => Nat.zero_le _) hy)
  · rintro rfl
    obtain ⟨t, ht, h4⟩ := exists_ne_zero_of_sum_ne_zero h3
    have htu : t = u := by by_contra hne; exact h4 (by simp [nb, hne])
    subst htu
    have hyu : G.Adj t y := by
      have : G.Adj y t := by simpa using (mem_erase.1 ht).2
      exact this.symm
    have e2 := nw_two t x y hyu hy'.symm hxu
    have : ({w, y} : Finset V) ⊆ G.neighborFinset t := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · simpa using hw
      · rw [mem_singleton.1 ha]; simpa using hyu
    calc 2 = ∑ a ∈ ({w, y} : Finset V), nb G 1 t a x := by rw [sum_pair (Ne.symm hyw), e1, e2]
      _ ≤ _ := sum_le_sum_of_subset this

lemma Jc_le_F (hc : G.Connected) {k : ℕ} (hk : 1 ≤ k) (hd : ∀ u v, G.dist u v ≤ k) {c : V → Bool}
    (hcol : ∀ u v, G.Adj u v → c u ≠ c v) (u v : V) : Jc k c u v ≤ F G (k - 1) u v := by
  simp only [Jc, of_apply]
  split_ifs with h
  · have h1 := nw_pos hc u v
    have h2 := nw_colour hcol _ u v (by omega : nw G (G.dist u v) u v ≠ 0)
    have h3 : (k - 1) % 2 = G.dist u v % 2 := by
      rw [h] at h2
      have h4 : decide ((k - 1) % 2 = 1) = decide (G.dist u v % 2 = 1) := by
        revert h2
        cases c v <;> cases decide ((k - 1) % 2 = 1) <;> cases decide (G.dist u v % 2 = 1) <;> simp
      rw [decide_eq_decide] at h4; omega
    have h5 := hd u v
    have h6 := nw_le_F (G := G) u v (G.dist u v) ((k - 1 - G.dist u v) / 2)
    rw [show G.dist u v + 2 * ((k - 1 - G.dist u v) / 2) = k - 1 by omega] at h6
    exact_mod_cast h1.trans h6
  · positivity

end

/-- **The bipartite diameter problem.** Fix `k ≥ 4` and `C`. For all large `d`, a bipartite graph of
maximum degree at most `d` and diameter at most `k` which has at least (bipartite Moore bound) `- C`
vertices has exactly as many vertices as the bipartite Moore bound, and then `k` is 4 or 6. -/
theorem diameter_near {k : ℕ} (hk : 4 ≤ k) (C : ℕ) :
    ∃ d₀, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d →
      G.IsBipartite → G.Connected → (∀ v, G.degree v ≤ d) → (∀ u v, G.dist u v ≤ k) →
      bipartiteMoore d k ≤ Fintype.card V + C →
      Fintype.card V = bipartiteMoore d k ∧ (k = 4 ∨ k = 6) := by
  choose! Zf _ hZf using fun (f : ℕ) (hf : 1 ≤ f) => common hk f hf
  obtain ⟨Z₀, -, hZ₀⟩ := common_exact hk
  refine ⟨max ((range (C + 1)).sup Zf) (C + 1) + 2 + Z₀, ?_⟩
  intro V _ G _ d hd hbip hc hdeg hdist hcard
  classical
  obtain ⟨z, rfl⟩ : ∃ z, d = z + 1 := ⟨d - 1, by omega⟩
  rw [bipartiteMoore_eq (by omega)] at *
  have hz1 : (range (C + 1)).sup Zf ≤ z := by have := le_max_left ((range (C + 1)).sup Zf) (C + 1); omega
  have hz2 : C + 2 ≤ z := by have := le_max_right ((range (C + 1)).sup Zf) (C + 1); omega
  obtain ⟨col⟩ := hbip
  let c : V → Bool := fun v => decide (col v = 0)
  have hcol : ∀ u v, G.Adj u v → c u ≠ c v := by
    intro u v h
    have := col.valid h
    simp only [c, ne_eq, decide_eq_decide]; omega
  have hgeo : geo z (k - 1) = geo z (k - 2) + z ^ (k - 1) := by
    have := geo_succ z (k - 2)
    rwa [show k - 2 + 1 = k - 1 by omega] at this
  have hgeo1 : 1 ≤ geo z (k - 2) := by
    unfold geo
    exact (by simp : 1 ≤ z ^ 0).trans (single_le_sum (f := fun j => z ^ j) (fun _ _ => Nat.zero_le _) (by simp))
  have hzk : z ≤ z ^ (k - 2) := Nat.le_self_pow (by omega) z
  have hzk' : z ^ (k - 2) ≤ z ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  -- the two colour classes
  let N : Bool → ℕ := fun b => (univ.filter fun v => c v = b).card
  let p := decide ((k - 1) % 2 = 1)
  have hN : ∀ u, N (c u ^^ p) ≤ ∑ v, F G (k - 1) u v := by
    intro u
    have h1 : ∑ v, Jc k c u v = (N (c u ^^ p) : ℤ) := by
      simp only [Jc, of_apply, sum_boole, N]
      congr 2
      ext v; simp only [mem_filter, mem_univ, true_and]
      change c u = (c v ^^ p) ↔ c v = (c u ^^ p)
      cases c u <;> cases c v <;> cases p <;> simp
    have h2 := sum_le_sum fun v (_ : v ∈ univ) => Jc_le_F hc (by omega) hdist hcol u v
    rw [h1] at h2; exact_mod_cast h2
  have hNn : N true + N false = Fintype.card V := by
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => c v = true)
    simp only [Bool.not_eq_true, card_univ] at h2
    exact h2
  have hboth : ∀ b, ∃ u, c u = b := by
    obtain ⟨u⟩ := hc.nonempty
    have h1 : 1 < Fintype.card V := by omega
    obtain ⟨v, hv⟩ := Fintype.exists_ne_of_one_lt_card h1 u
    obtain ⟨w⟩ := hc.preconnected u v
    cases w with
    | nil => exact absurd rfl hv
    | @cons _ x _ hx _ =>
      intro b
      have := hcol _ _ hx
      by_cases hb : c u = b
      · exact ⟨u, hb⟩
      · exact ⟨x, by revert this hb; cases c u <;> cases c x <;> cases b <;> simp⟩
  have hNb : ∀ b, N b ≤ geo z (k - 1) := by
    intro b
    obtain ⟨u, hu⟩ := hboth (b ^^ p)
    have := (hN u).trans (sum_F_le hdeg u (k - 1))
    rw [hu] at this
    convert this using 2
    cases b <;> cases p <;> rfl
  have hreg : ∀ v, G.degree v = z + 1 := by
    intro u
    by_contra hne
    have h1 := sum_F_small hdeg u (by have := hdeg u; omega) (k - 2)
    rw [show k - 2 + 1 = k - 1 by omega] at h1
    have h2 := hN u
    have h3 := hNb (!(c u ^^ p))
    have h4 : N (c u ^^ p) + N (!(c u ^^ p)) = Fintype.card V := by
      rw [← hNn]; cases (c u ^^ p) <;> simp [add_comm]
    omega
  have hJF := fun u v => Jc_le_F hc (by omega) hdist hcol u v
  suffices hmain : Fintype.card V = 2 * geo z (k - 1) from
    ⟨hmain, hZ₀ (G := G) (z := z) (c := c) (s := -1) (by omega) (by simp) hreg hcol
      (by omega) (fun u v => by have := hJF u v; linarith) hmain⟩
  by_contra hne
  have h2n := side hreg hcol true
  have hle : Fintype.card V ≤ 2 * geo z (k - 1) := by
    have := hNb true; have := hNb false; omega
  obtain ⟨f, hf⟩ : ∃ f, Fintype.card V + 2 * f = 2 * geo z (k - 1) :=
    ⟨geo z (k - 1) - (univ.filter fun v => c v = true).card, by omega⟩
  have hf1 : 1 ≤ f := by omega
  have hfC : f ∈ range (C + 1) := mem_range.2 (by omega)
  obtain ⟨u, hu⟩ := hZf f hf1 (G := G) (z := z) (c := c) (s := -1) ((le_sup hfC).trans hz1) (by simp) hreg hcol
    (by omega) (fun u v => by have := Jc_le_F hc (by omega) hdist hcol u v; linarith)
    (by have : (Fintype.card V : ℤ) + 2 * f = 2 * geo z (k - 1) := by exact_mod_cast hf
        linarith)
  have huu := hu u
  rw [ite_eq_left rfl] at huu
  rcases Nat.mod_two_eq_zero_or_one (k - 1) with hp | hp
  · have hJ : Jc k c u u = 1 := by simp [Jc, hp]
    have h1 : 1 < F G (k - 1) u u := by rw [hJ] at huu; omega
    obtain ⟨l, j, e, hl, hnw⟩ := F_exists_pos u u _ h1
    have hl2 : l ≠ 2 := by
      rintro rfl
      obtain ⟨w, hw, h1⟩ := exists_ne_zero_of_sum_ne_zero hnw
      obtain ⟨x, hx, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
      exact h2 (by simp [nb, (mem_erase.1 hx).1])
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 4 := ⟨l - 4, by omega⟩
    obtain ⟨x, hxu, a1, a2, a3⟩ := two_ways hreg m u hnw
    have hux := hu x
    rw [ite_eq_right (Ne.symm hxu)] at hux
    have hJx : Jc k c u x ≤ 1 := by simp only [Jc, of_apply]; split_ifs <;> simp
    have h5 : 2 ≤ F G (k - 1) u x := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · have := nw_le_F (G := G) u x 2 ((k - 3) / 2)
        rw [show 2 + 2 * ((k - 3) / 2) = k - 1 by omega] at this
        exact (a3 hm).trans this
      · have mono : ∀ i j, F G i u x ≤ F G (i + 2 * j) u x := by
          intro i j
          induction j with
          | zero => simp
          | succ j ih => rw [show i + 2 * (j + 1) = (i + 2 * j) + 2 by ring, F]; omega
        have h6 := nw_le_F (G := G) u x 2 ((m - 2) / 2)
        rw [show 2 + 2 * ((m - 2) / 2) = m by omega] at h6
        have h7 := mono (m + 2) (j + 1)
        rw [show m + 2 + 2 * (j + 1) = k - 1 by omega, F] at h7
        omega
    omega
  · have hJ : Jc k c u u = 0 := by simp [Jc, hp]
    have h1 : F G (k - 1) u u ≠ 0 := by rw [hJ] at huu; omega
    obtain ⟨l, j, e, hnw⟩ := F_exists u u _ h1
    have := nw_colour hcol l u u hnw
    have hl : l % 2 = 1 := by omega
    simp [hl] at this

end NearPolygons
