import MetricDimension.ArcSums
import MetricDimension.Board
import MetricDimension.LargeCyclic

/-! Weights modulo `p` give a round. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

lemma cload_map {Q : Type} [AddCommGroup Q] [Fintype Q] [DecidableEq Q] (W : (Fin 3 → Q) →₀ ℝ) (hW : ∀ t ∈ W.support, t 0 + t 1 + t 2 = 0)
    (d : Fin 3) (r : Q) : cload W d r = (W.mapDomain fun t => t d) r := by
  have e : (W.mapDomain fun t => t d) r = ∑ t : Fin 3 → Q, if t d = r then W t else 0 := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ fun _ => by simp]
    refine sum_congr rfl fun t _ => ?_
    rw [Finsupp.single_apply]
    by_cases q : t d = r
    · simp [q]
    · simp [q, Ne.symm q]
  rw [e]
  unfold cload
  refine sum_of_injOn (tri d r) (fun a _ b _ e => by have := congrFun e (d + 1); simpa [tri, three_one d] using this) (fun _ _ => mem_coe.mpr (mem_univ _))
    (fun t _ ht => ?_) fun a _ => by rw [ite_eq_left (by simp [tri])]
  split_ifs with q
  · by_contra n
    have s := cyc_sum' (hW t (Finsupp.mem_support_iff.mpr n)) d
    exact ht ⟨t (d + 1), mem_coe.mpr (mem_univ _), by rw [← q]; exact (tri_eq (eq_neg_of_add_eq_zero_right (by rw [← add_assoc]; exact s))).symm⟩
  · rfl

/-- **Weights modulo `p` give a round.** -/
theorem hits_round {ε : ℝ} (hε : 0 < ε) (q0 : ℕ) : ∃ n0 : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (p : ℕ) [NeZero p],
    n0 ≤ Fintype.card G → p ≤ q0 → ∀ π : G →+ ZMod p, Function.Surjective π → ∀ (L S : ℤ) (P : (Fin 3 → ℤ) → Prop), Hits p L S P →
      ∀ c : Fin 3 → ZMod p, c 0 + c 1 + c 2 + S = 0 →
      Round (table G) ⌊(2 / 3 + 2 * ε) * (Fintype.card G : ℝ)⌋₊ (clas π) (fun d => {r | ∀ v : ℤ, 1 ≤ v → v ≤ L → r ≠ c d + v})
        {r | r 0 + r 1 + r 2 = 0 ∧ ∃ t, P t ∧ ∀ d, r d = c d + t d ∧ ∀ v : ℤ, 1 ≤ v → v ≤ L → r d = c d + v → t d = v} := by
  obtain ⟨n0, h⟩ := round_types hε q0
  refine ⟨n0, fun G _ _ _ p _ hn hp π hπ L S P H c hc => ?_⟩
  obtain ⟨M, f, b, ⟨w, w0, w1, w2, w3⟩, a2, a3, a4, a5, a6, a7⟩ := H
  have p0 : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have uniq : ∀ (d) (u v : ℤ), b ≤ u → u < b + p → b ≤ v → v < b + p → c d + (u : ZMod p) = c d + v → u = v := fun d u v h1 h2 h3 h4 e => by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub u v p).mp (add_left_cancel e)
    obtain ⟨k, hk⟩ := this
    have k1 : k < 1 := by by_contra q; nlinarith
    have k2 : -1 < k := by by_contra q; nlinarith
    have : k = 0 := by omega
    rw [this] at hk; linarith
  let φ : (Fin 3 → ℤ) → Fin 3 → ZMod p := fun t d => c d + t d
  let W := w.mapDomain φ
  have W0 : ∀ r, 0 ≤ W r := fun r => by
    show 0 ≤ (w.mapDomain φ) r
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    exact sum_nonneg fun t' _ => by dsimp only; rw [Finsupp.single_apply]; split_ifs <;> [exact w0 _; exact le_rfl]
  have Ws : ∀ r ∈ W.support, ∃ t ∈ w.support, φ t = r := fun r hr => by
    obtain ⟨t, h1, h2⟩ := mem_image.mp (Finsupp.mapDomain_support hr)
    exact ⟨t, h1, h2⟩
  have Wz : ∀ r ∈ W.support, r 0 + r 1 + r 2 = 0 := fun r hr => by
    obtain ⟨t, ht, rfl⟩ := Ws r hr
    obtain ⟨k, hk⟩ := (w1 t ht).1
    have : ((t 0 + t 1 + t 2 - S : ℤ) : ZMod p) = 0 := by rw [hk]; simp
    push_cast at this
    show c 0 + t 0 + (c 1 + t 1) + (c 2 + t 2) = 0
    rw [show c 0 + (t 0 : ZMod p) + (c 1 + t 1) + (c 2 + t 2) = (c 0 + c 1 + c 2 + S) + (t 0 + t 1 + t 2 - S) by ring, hc, this, add_zero]
  have ld : ∀ d r, ∀ v : ℤ, b ≤ v → v < b + p → r = c d + v → cload W d r = f d v := fun d r v h1 h2 e => by
    rw [cload_map W Wz, ← w2 d v]
    show ((w.mapDomain φ).mapDomain fun t => t d) r = _
    rw [← Finsupp.mapDomain_comp]
    have : ((fun t : Fin 3 → ZMod p => t d) ∘ φ) = (fun v : ℤ => c d + v) ∘ fun t => t d := rfl
    rw [this, Finsupp.mapDomain_comp]
    set u := w.mapDomain fun t => t d with hu
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    rw [sum_eq_single v (fun v' hv' ne => ?_) fun hv => ?_]
    · rw [Finsupp.single_apply, ite_eq_left e]
    · rw [Finsupp.single_apply]
      refine ite_eq_right fun q => ne ?_
      have := a5 d v' (by rw [← w2]; exact Finsupp.mem_support_iff.mp hv')
      exact uniq d v' v this.1 this.2 h1 h2 (q.symm.trans e)
    · rw [Finsupp.notMem_support_iff.mp hv]; simp
  have rep : ∀ d (r : ZMod p), ∃ v : ℤ, b ≤ v ∧ v < b + p ∧ r = c d + v := fun d r => by
    refine ⟨b + ((r - c d).cast - b) % p, by have := Int.emod_nonneg ((r - c d).cast - b) p0.ne'; omega, by have := Int.emod_lt_of_pos ((r - c d).cast - b) p0; omega, ?_⟩
    have : ((b + ((r - c d).cast - b) % p : ℤ) : ZMod p) = r - c d := by
      push_cast
      ring
    rw [this]; ring
  have r := h G (ZMod p) hn (by rwa [ZMod.card]) π hπ W W0 (fun d r => by
      obtain ⟨v, v1, v2, e⟩ := rep d r
      rw [ld d r v v1 v2 e]; exact a3 _ _) (by
      have : ∑ r, cload W 0 r = M := by
        rw [sum_congr rfl fun r _ => cload_map W Wz 0 r, ← w3, ← Finsupp.sum_fintype _ (fun _ x => x) fun _ => rfl,
          Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
      rw [this, ZMod.card]
      have : (0 : ℝ) < p := by exact_mod_cast p0
      push_cast at a2
      nlinarith)
  refine r.map (fun _ r => r) _ _ (fun d r hr v v1 v2 e => ?_) fun r hr => ?_
  · have hr : cload W d r < 1 := hr
    rw [ld d r v (by omega) (by omega) e, a4 d v v1 v2] at hr
    exact lt_irrefl _ hr
  · have hr : 0 < W r := hr
    have hr := Finsupp.mem_support_iff.mpr hr.ne'
    obtain ⟨t, ht, rfl⟩ := Ws r hr
    refine ⟨Wz _ hr, t, (w1 t ht).2, fun d => ⟨rfl, fun v v1 v2 e => ?_⟩⟩
    have b1 : b ≤ t d ∧ t d < b + p := by
      refine a5 d (t d) fun q => ?_
      have l := ld d (φ t d) (t d)
      have := w2 d (t d)
      rw [q, Finsupp.mapDomain, Finsupp.sum_apply] at this
      have pos : 0 < w t := lt_of_le_of_ne (w0 t) (Ne.symm (Finsupp.mem_support_iff.mp ht))
      have s := single_le_sum (s := w.support) (f := fun t' => (Finsupp.single (t' d) (w t')) (t d))
        (fun t' _ => by rw [Finsupp.single_apply]; split_ifs <;> [exact w0 _; exact le_rfl]) ht
      simp only [Finsupp.single_eq_same] at s
      have t0 : ∑ t' ∈ w.support, (Finsupp.single (t' d) (w t')) (t d) = 0 := this
      linarith
    exact uniq d (t d) v b1.1 b1.2 (by omega) (by omega) e

end MetricDimension
