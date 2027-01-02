import ExtremalCovers.Cubic.Cover
import ExtremalCovers.Cubic.Sound

/-! From a covering whose new eigenvalues are as small as possible to the rules used by the checker. -/

open Finset Polynomial SimpleGraph

namespace ExtremalCovers.Cubic

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} {P : W → V}

/-- a walk that never turns back is a path if it is short -/
lemma nb_path {g : ℕ} (hG : NoShortCycle G g) (hom : ∀ x y, H.Adj x y → G.Adj (P x) (P y)) :
    ∀ (d : ℕ) (v : V) (c y : W), G.Adj v (P c) → Nb H P d v c y → d + 1 < g →
      ∃ p : G.Walk (P c) (P y), p.IsPath ∧ p.length = d ∧ v ∉ p.support := by
  intro d
  induction d with
  | zero =>
    intro v c y hv h _
    obtain rfl : c = y := h
    exact ⟨Walk.nil, by simp, rfl, by simpa using hv.ne⟩
  | succ d ih =>
    intro v c y hv h hd
    obtain ⟨c', h1, h2, h3⟩ := h
    have h4 := hom _ _ h1
    obtain ⟨p, hp, hl, hn⟩ := ih (P c) c' y h4 h3 (by omega)
    refine ⟨Walk.cons h4 p, (Walk.cons_isPath_iff _ _).2 ⟨hp, hn⟩, by simp [hl], ?_⟩
    rw [Walk.support_cons, List.mem_cons]
    rintro (h5 | h5)
    · exact hv.ne h5
    · have a1 := hp.takeUntil h5
      have a2 : P c ∉ (p.takeUntil v h5).support := fun h => hn (p.support_takeUntil_subset_support h5 h)
      have a3 := congrArg Walk.length (p.take_spec h5)
      rw [Walk.length_append] at a3
      have := hG v (Walk.cons hv (Walk.cons h4 (p.takeUntil v h5))) (by
        rw [Walk.cons_isCycle_iff]
        refine ⟨(Walk.cons_isPath_iff _ _).2 ⟨a1, a2⟩, ?_⟩
        rw [Walk.edges_cons, List.mem_cons]
        rintro (h6 | h6)
        · rw [Sym2.eq_iff] at h6
          rcases h6 with ⟨h6, -⟩ | ⟨h6, -⟩
          · exact hv.ne h6
          · exact h2 h6.symm
        · exact a2 (Walk.snd_mem_support_of_mem_edges _ h6))
      simp only [Walk.length_cons] at this
      omega

/-- a path that does not use the edge back to `u` never turns back -/
lemma path_nb (uniq : ∀ x y y', H.Adj x y → H.Adj x y' → P y = P y' → y = y') :
    ∀ {c y : W} (p : H.Walk c y) (u : W), H.Adj u c → p.IsPath → s(u, c) ∉ p.edges → Nb H P p.length (P u) c y := by
  intro c y p
  induction p with
  | nil => intro u _ _ _; rfl
  | @cons c c' y h p ih =>
    intro u hu hp he
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.edges_cons, List.mem_cons, not_or] at he
    refine ⟨c', h, fun h1 => ?_, ih c h hp.1 (fun h2 => hp.2 (Walk.fst_mem_support_of_mem_edges _ h2))⟩
    have := uniq c c' u h hu.symm h1
    subst this
    exact he.1 Sym2.eq_swap

lemma cover_girth {g r : ℕ} (hC : IsCover G H P r) (hG : NoShortCycle G g) : NoShortCycle H g := by
  intro x c hc
  by_contra hlt
  push_neg at hlt
  cases c with
  | nil => simp at hc
  | @cons _ c _ h p =>
    rw [Walk.cons_isCycle_iff] at hc
    simp only [Walk.length_cons] at hlt
    obtain ⟨q, -, -, hq⟩ := nb_path hG hC.hom p.length (P x) c x (hC.hom _ _ h)
      (path_nb hC.uniq p x h hc.1 hc.2) (by omega)
    exact hq q.end_mem_support

lemma nb_id (d : ℕ) : ∀ (u c y : W), Nb H P d (P u) c y → Nb H id d u c y := by
  induction d with
  | zero => intro u c y h; exact h
  | succ d ih =>
    intro u c y h
    obtain ⟨c', h1, h2, h3⟩ := h
    exact ⟨c', h1, fun h4 => h2 (by rw [← h4]; rfl), ih c c' y h3⟩

/-- walks with the same start and ends in the same fibre are equal -/
lemma nb_unique {g r : ℕ} (hC : IsCover G H P r) (hG : NoShortCycle G g) : ∀ (d : ℕ) (v : V) (c y y' : W),
    G.Adj v (P c) → Nb H P d v c y → Nb H P d v c y' → P y = P y' → d + d < g → d + 1 < g → y = y' := by
  intro d
  induction d with
  | zero => intro v c y y' _ h h' _ _ _; exact (show c = y from h).symm.trans h'
  | succ d ih =>
    intro v c y y' hv h h' hy hd hd'
    obtain ⟨c1, h1, h2, h3⟩ := h
    obtain ⟨c2, k1, k2, k3⟩ := h'
    obtain ⟨p, hp, hl, hn⟩ := nb_path hG hC.hom d _ _ _ (hC.hom _ _ h1) h3 (by omega)
    obtain ⟨p', hp', hl', hn'⟩ := nb_path hG hC.hom d _ _ _ (hC.hom _ _ k1) k3 (by omega)
    have := paths_eq hG (Walk.cons (hC.hom _ _ h1) p) ((Walk.cons (hC.hom _ _ k1) p').copy rfl hy.symm)
      ((Walk.cons_isPath_iff _ _).2 ⟨hp, hn⟩) (by rw [Walk.isPath_copy]; exact (Walk.cons_isPath_iff _ _).2 ⟨hp', hn'⟩)
      (by simp only [Walk.length_cons, Walk.length_copy]; omega)
    have h5 : P c1 = P c2 := by simpa using congrArg (fun w => w.getVert 1) this
    have := hC.uniq _ _ _ h1 k1 h5
    subst this
    exact ih (P c) c1 y y' (hC.hom _ _ h1) h3 k3 hy (by omega) (by omega)

/-- number of neighbours of `u` outside a path of length `j` from `u` -/
lemma count_off {H : SimpleGraph W} [DecidableRel H.Adj] {q g j : ℕ} (hreg : H.IsRegularOfDegree (q + 1))
    (hH : NoShortCycle H g) (hj : j + 1 < g) {u v : W} (p : H.Walk u v) (hp : p.IsPath) (hl : p.length = j) :
    ∑ w ∈ H.neighborFinset u, (if w ∈ p.support then (0 : ℝ) else 1) = bb q j := by
  have hdeg : (H.neighborFinset u).card = q + 1 := hreg u
  cases p with
  | nil =>
    obtain rfl : 0 = j := hl
    have : ∀ w ∈ H.neighborFinset u, (if w ∈ (Walk.nil : H.Walk u u).support then (0 : ℝ) else 1) = 1 := by
      intro w hw
      have hw' : H.Adj u w := by simpa using hw
      simp [hw'.ne']
    rw [sum_congr rfl this]; simp [hdeg, bb]
  | @cons _ w0 _ hw0 r' =>
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨r'.length, by simpa using hl.symm⟩
    have : ∀ w ∈ H.neighborFinset u, (if w ∈ (Walk.cons hw0 r').support then (0 : ℝ) else 1)
        = 1 - if w = w0 then 1 else 0 := by
      intro w hw
      have hw' : H.Adj u w := by simpa using hw
      by_cases h : w = w0
      · subst h; simp
      · have : w ∉ (Walk.cons hw0 r').support := by
          intro hs
          have a1 := hp.takeUntil hs
          have a2 := congrArg Walk.length (Walk.take_spec (Walk.cons hw0 r') hs)
          rw [Walk.length_append] at a2
          have a3 := paths_eq hH ((Walk.cons hw0 r').takeUntil w hs) hw'.toWalk a1 (by simp [hw'.ne]) (by
            simp only [Walk.length_cons, Walk.length_nil] at *; omega)
          have a4 := congrArg Walk.length a3
          simp only [Walk.length_cons, Walk.length_nil] at a4
          have a5 := Walk.getVert_length_takeUntil hs
          rw [a4] at a5
          simp at a5; exact h a5.symm
        rw [if_neg this, if_neg h, sub_zero]
    rw [sum_congr rfl this, sum_sub_distrib, sum_ite_eq', if_pos (by simpa using hw0)]
    simp [hdeg, bb]

open Classical in
/-- the entries of `F_{j+2}(B)` count walks of length `j+2` that never turn back -/
lemma entry [DecidableRel H.Adj] {q j r : ℕ} (hC : IsCover G H P r) (hreg : H.IsRegularOfDegree (q + 1))
    (hH : NoShortCycle H (2 * j + 3)) (x y : W) :
    aeval (H.adjMatrix ℝ) (treeP (q : ℝ) (j + 2)) x y
      = ((H.neighborFinset x).filter fun w => Nb H P (j + 1) (P x) w y).card := by
  have a1 := tree_eq_NN (m := j + 1) H hreg hH (j + 1) le_rfl
  have a0 := tree_eq_NN (m := j + 1) H hreg hH j (by omega)
  rw [treeP, map_sub, map_mul, map_mul, aeval_X, aeval_C, a1, a0, ← Algebra.smul_def, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, adjMatrix_mul_apply, card_filter, Nat.cast_sum]
  have key : ∀ w ∈ H.neighborFinset x, NN H (j + 1) w y
      = (((if Nb H P (j + 1) (P x) w y then 1 else 0 : ℕ) : ℝ))
        + (if ∃ r : H.Walk x y, r.IsPath ∧ r.length = j ∧ w ∉ r.support then 1 else 0) := by
    intro w hw
    have hw' : H.Adj x w := by simpa using hw
    have fwd : Nb H P (j + 1) (P x) w y → ∃ p : H.Walk w y, p.IsPath ∧ p.length = j + 1 ∧ x ∉ p.support := fun h =>
      nb_path (P := (id : W → W)) hH (fun _ _ h => h) (j + 1) x w y hw' (nb_id _ _ _ _ h) (by omega)
    by_cases h1 : Nb H P (j + 1) (P x) w y
    · obtain ⟨p, hp, hl, hn⟩ := fwd h1
      have h2 : ¬ ∃ r : H.Walk x y, r.IsPath ∧ r.length = j ∧ w ∉ r.support := by
        rintro ⟨r, hr, hrl, hrn⟩
        have := paths_eq hH p (Walk.cons hw'.symm r) hp ((Walk.cons_isPath_iff _ _).2 ⟨hr, hrn⟩) (by
          simp only [Walk.length_cons]; omega)
        rw [this] at hn
        simp at hn
      have h3 : HasPath H (j + 1) w y := ⟨p, hp, hl⟩
      simp [NN, h1, h2, h3]
    · by_cases h2 : ∃ r : H.Walk x y, r.IsPath ∧ r.length = j ∧ w ∉ r.support
      · obtain ⟨r, hr, hrl, hrn⟩ := id h2
        have h3 : HasPath H (j + 1) w y := ⟨Walk.cons hw'.symm r, (Walk.cons_isPath_iff _ _).2 ⟨hr, hrn⟩, by simp [hrl]⟩
        rw [if_neg h1, if_pos h2]; simp [NN, h3]
      · have h3 : ¬ HasPath H (j + 1) w y := by
          rintro ⟨p, hp, hl⟩
          rcases step hH hw' (by omega) p hp hl with h | ⟨r, hr, hrl, hrn⟩
          · refine h1 ?_
            rw [← hl]
            exact path_nb hC.uniq p x hw' hp (fun h4 => h (Walk.fst_mem_support_of_mem_edges _ h4))
          · exact h2 ⟨r, hr, by omega, hrn⟩
        rw [if_neg h1, if_neg h2]; simp [NN, h3]
  rw [sum_congr rfl key, sum_add_distrib, add_sub_assoc]
  convert add_zero _
  by_cases h0 : HasPath H j x y
  · obtain ⟨r, hr, hrl⟩ := id h0
    have : ∀ w ∈ H.neighborFinset x, (if ∃ r : H.Walk x y, r.IsPath ∧ r.length = j ∧ w ∉ r.support then (1 : ℝ) else 0)
        = if w ∈ r.support then 0 else 1 := by
      intro w _
      by_cases h : w ∈ r.support
      · rw [if_pos h, if_neg]
        rintro ⟨r', hr', hrl', hn⟩
        rw [paths_eq hH r' r hr' hr (by omega)] at hn
        exact hn h
      · rw [if_neg h, if_pos ⟨r, hr, hrl, h⟩]
    rw [sum_congr rfl this, count_off hreg hH (by omega) r hr hrl]
    simp [NN, h0]
  · rw [sum_eq_zero]
    · simp [NN, h0]
    · intro w _
      rw [if_neg]
      rintro ⟨r, hr, hrl, -⟩; exact h0 ⟨r, hr, hrl⟩

/-- **From eigenvalues to path counts**, for degree 3. -/
theorem spread_of_bound [Nonempty V] [DecidableRel G.Adj] [DecidableRel H.Adj] {m r : ℕ} (hC : IsCover G H P r)
    (hr : 2 ≤ r) (hGr : G.IsRegularOfDegree 3) (hG : NoShortCycle G (2 * m - 1)) {θ : ℝ} (hθ : 0 < θ)
    (hroot : (treeP 2 m).eval θ = 0) (hb : NewBound H P θ) :
    2 ≤ m ∧ m ≤ 4 ∧ (r = 2 ∨ r = 3) ∧ Spread G H P m r := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := by
    match m with
    | 0 => simp [treeP] at hroot
    | 1 => simp [treeP] at hroot; exact absurd hroot hθ.ne'
    | j + 2 => exact ⟨j, rfl⟩
  rw [show 2 * (j + 2) - 1 = 2 * j + 3 by omega] at hG
  have hH := cover_girth hC hG
  have hHr := hC.regular hGr
  obtain ⟨h4, -, hs⟩ := spectral_step (q := 2) (m := j + 1) hC hr le_rfl hGr hG hH hθ (by exact_mod_cast hroot) hb
  have hN : ∀ x y y', P y = P y' → ((H.neighborFinset x).filter fun w => Nb H P (j + 1) (P x) w y).card
      = ((H.neighborFinset x).filter fun w => Nb H P (j + 1) (P x) w y').card := by
    intro x y y' h
    have := hs x y y' h
    rw [entry (q := 2) hC hHr hH, entry (q := 2) hC hHr hH] at this
    exact_mod_cast this
  have hU : ∀ x w y y', H.Adj x w → Nb H P (j + 1) (P x) w y → Nb H P (j + 1) (P x) w y' → P y = P y' → y = y' :=
    fun x w y y' hw h h' hy => nb_unique hC hG (j + 1) _ w y y' (hC.hom _ _ hw) h h' hy (by omega) (by omega)
  -- the sets for the different `y` in one fibre are disjoint subsets of the three neighbours
  have hT : ∀ x y, r * ((H.neighborFinset x).filter fun w => Nb H P (j + 1) (P x) w y).card ≤ 3 := by
    intro x y
    have h1 : ((univ.filter fun y' => P y' = P y).biUnion fun y' =>
        (H.neighborFinset x).filter fun w => Nb H P (j + 1) (P x) w y').card ≤ 3 := by
      rw [← hHr x, ← card_neighborFinset_eq_degree]
      refine card_le_card (biUnion_subset.2 fun y' _ => filter_subset _ _)
    rw [card_biUnion, sum_congr rfl (fun y' hy' => hN x y' y (mem_filter.1 hy').2), sum_const, hC.card,
      smul_eq_mul] at h1
    · exact h1
    · intro y1 h1 y2 h2 hne
      refine disjoint_left.2 fun w hw hw' => hne ?_
      simp only [mem_filter, mem_neighborFinset] at hw hw'
      have e1 : P y1 = P y := by simpa using h1
      have e2 : P y2 = P y := by simpa using h2
      exact hU x w y1 y2 hw.1 hw.2 hw'.2 (e1.trans e2.symm)
  have pos : ∀ x x1 y, H.Adj x x1 → Nb H P (j + 1) (P x) x1 y →
      0 < ((H.neighborFinset x).filter fun w => Nb H P (j + 1) (P x) w y).card := fun x x1 y h h' =>
    card_pos.2 ⟨x1, by simp [h, h']⟩
  have one : ∀ x y, ((H.neighborFinset x).filter fun w => Nb H P (j + 1) (P x) w y).card ≤ 1 := by
    intro x y; have := hT x y; by_contra h; push_neg at h; nlinarith
  have go : ∀ d (v : V) (c : W), ∃ y, Nb H P d v c y := by
    intro d
    induction d with
    | zero => intro v c; exact ⟨c, rfl⟩
    | succ d ih =>
      intro v c
      have h1 : 1 < (H.neighborFinset c).card := by rw [card_neighborFinset_eq_degree, hHr c]; norm_num
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h1
      rw [mem_neighborFinset] at ha hb
      by_cases hv : P a = v
      · obtain ⟨y, hy⟩ := ih (P c) b
        exact ⟨y, b, hb, fun h => hab (hC.uniq _ _ _ ha hb (hv.trans h.symm)), hy⟩
      · obtain ⟨y, hy⟩ := ih (P c) a
        exact ⟨y, a, ha, hv, hy⟩
  refine ⟨by omega, h4, ?_, ⟨hC.hom, hC.lift, hC.uniq, hC.card, hGr, by
    rwa [show 2 * (j + 2) - 1 = 2 * j + 3 by omega], ?_, ?_⟩⟩
  · obtain ⟨v⟩ := ‹Nonempty V›
    have : 0 < (univ.filter fun x => P x = v).card := by rw [hC.card]; omega
    obtain ⟨x, -⟩ := card_pos.1 this
    have : 0 < (H.neighborFinset x).card := by rw [card_neighborFinset_eq_degree, hHr x]; norm_num
    obtain ⟨x1, hx1⟩ := card_pos.1 this
    rw [mem_neighborFinset] at hx1
    obtain ⟨y, hy⟩ := go (j + 1) (P x) x1
    have h1 := pos x x1 y hx1 hy
    have h2 := hT x y
    have : r ≤ 3 := by nlinarith
    omega
  · intro x x1 y y' h1 h2 hy hne
    have h3 := pos x x1 y h1 h2
    rw [hN x y y' hy.symm] at h3
    obtain ⟨w, hw⟩ := card_pos.1 h3
    simp only [mem_filter, mem_neighborFinset] at hw
    refine ⟨w, hw.1, fun h4 => ?_, hw.2⟩
    have := hC.uniq _ _ _ hw.1 h1 h4
    subst this
    exact hne (hU x w y' y h1 hw.2 h2 hy)
  · intro x x1 x1' y h1 h1' hne h2 h2'
    have := card_le_one.1 (one x y) x1 (by simp only [mem_filter, mem_neighborFinset]; exact ⟨h1, h2⟩) x1'
      (by simp only [mem_filter, mem_neighborFinset]; exact ⟨h1', h2'⟩)
    exact hne this

end ExtremalCovers.Cubic
