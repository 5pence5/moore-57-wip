import Mathlib

/-! Joining many pairs of vertices by disjoint short paths through an expanding set. -/
open Finset
namespace HamExp
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- number of neighbours of `x` in `S` -/
def dg (x : V) (S : Finset V) : ℕ := (S.filter (G.Adj x)).card

lemma dg_mono {x : V} {S T : Finset V} (h : S ⊆ T) : dg G x S ≤ dg G x T :=
  card_le_card (filter_subset_filter _ h)

lemma dg_union_le (x : V) (S T : Finset V) : dg G x (S ∪ T) ≤ dg G x S + dg G x T := by
  rw [dg, filter_union]; exact card_union_le _ _

/-- double counting of edges between two sets -/
lemma sum_dg_comm (S T : Finset V) : ∑ x ∈ S, dg G x T = ∑ y ∈ T, dg G y S := by
  simp only [dg, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [G.adj_comm]

/-- `n`-step ball around `x` inside `K` -/
def ball (K : Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | n+1 => ball K x n ∪ K.filter (fun y => ∃ z ∈ ball K x n, G.Adj z y)

lemma ball_sub {K : Finset V} {x : V} (hx : x ∈ K) (n : ℕ) : ball G K x n ⊆ K := by
  induction n with
  | zero => simpa [ball] using hx
  | succ n ih => exact union_subset ih (filter_subset _ _)

lemma ball_walk {K : Finset V} {x : V} (hx : x ∈ K) (n : ℕ) :
    ∀ y ∈ ball G K x n, ∃ p : G.Walk x y, p.length ≤ n ∧ ∀ v ∈ p.support, v ∈ K := by
  induction n with
  | zero => intro y hy; simp only [ball, mem_singleton] at hy; subst hy
            exact ⟨.nil, by simp, by simpa using hx⟩
  | succ n ih =>
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · obtain ⟨p, h1, h2⟩ := ih y hy; exact ⟨p, by omega, h2⟩
    · obtain ⟨hyK, z, hz, hzy⟩ := mem_filter.1 hy
      obtain ⟨p, h1, h2⟩ := ih z hz
      refine ⟨p.concat hzy, by rw [SimpleGraph.Walk.length_concat]; omega, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.support_concat] at hv
      simp only [List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact h2 v hv
      · exact hyK

/-- balls grow until they fill half of an expanding set -/
lemma ball_grow {K : Finset V} {θ : ℝ} (hθ : 0 ≤ θ)
    (hK : ∀ S ⊆ K, 2 * S.card ≤ K.card →
      θ * S.card ≤ ((K \ S).filter (fun y => ∃ z ∈ S, G.Adj z y)).card)
    {x : V} (hx : x ∈ K) (n : ℕ) :
    (1 + θ) ^ n ≤ (ball G K x n).card ∨ K.card < 2 * (ball G K x n).card := by
  induction n with
  | zero => left; simp [ball]
  | succ n ih =>
    have hm : (ball G K x n).card ≤ (ball G K x (n+1)).card := card_le_card subset_union_left
    rcases ih with ih | ih
    · by_cases h : 2 * (ball G K x n).card ≤ K.card
      · left
        have h1 := hK _ (ball_sub G hx n) h
        have h2 : (ball G K x (n+1)).card = (ball G K x n).card
            + ((K \ ball G K x n).filter (fun y => ∃ z ∈ ball G K x n, G.Adj z y)).card := by
          rw [← card_union_of_disjoint]
          · congr 1; ext y; simp only [ball, mem_union, mem_filter, mem_sdiff]; tauto
          · rw [Finset.disjoint_left]; intro y hy hy'
            exact (mem_sdiff.1 (mem_filter.1 hy').1).2 hy
        rw [h2, pow_succ]; push_cast; nlinarith
      · right; omega
    · right; omega

/-- **Core step.** After deleting a set `U` from an expanding set `R`, one of the pairs can still
be joined. -/
theorem join_one {R U : Finset V} (hU : U ⊆ R) {κ Δ d τ : ℝ} (hκ : 0 < κ) (hΔ : 0 < Δ)
    (hexp : ∀ S ⊆ R, 4 * S.card ≤ 3 * R.card → κ * S.card ≤ ∑ x ∈ S, (dg G x (R \ S) : ℝ))
    (hdeg : ∀ v ∈ R, (dg G v R : ℝ) ≤ Δ)
    {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (a b : ι → V)
    (ha : ∀ i ∈ I, d ≤ dg G (a i) R) (hb : ∀ i ∈ I, d ≤ dg G (b i) R)
    (ht : ∀ v ∈ R, ((I.filter fun i => G.Adj v (a i)).card : ℝ)
      + (I.filter fun i => G.Adj v (b i)).card ≤ τ) (hτ : 0 ≤ τ)
    (hs1 : (1 + 2 * Δ / κ) * U.card ≤ R.card / 8)
    (hs2 : τ * ((1 + 2 * Δ / κ) * U.card) < d * I.card)
    (n : ℕ) (hn : (R.card : ℝ) < 2 * (1 + κ / (2 * Δ)) ^ n) :
    ∃ i ∈ I, ∃ x y, G.Adj (a i) x ∧ G.Adj y (b i) ∧ ∃ p : G.Walk x y, p.length ≤ 2 * n ∧
      ∀ v ∈ p.support, v ∈ R \ U := by
  classical
  -- the largest badly expanding set
  let bad : Finset (Finset V) := (R \ U).powerset.filter fun S =>
    4 * S.card ≤ 3 * R.card ∧ ∑ x ∈ S, (dg G x ((R \ U) \ S) : ℝ) ≤ κ / 2 * S.card
  have hbad : bad.Nonempty := ⟨∅, by simp [bad]⟩
  obtain ⟨W, hW, hWmax⟩ := exists_max_image bad card hbad
  obtain ⟨hWR, hW1, hW2⟩ := by simpa only [bad, mem_filter, mem_powerset] using hW
  have hWR' : W ⊆ R := hWR.trans sdiff_subset
  have hWc : κ / 2 * W.card ≤ Δ * U.card := by
    have h1 := hexp W hWR' hW1
    have h2 : ∑ x ∈ W, (dg G x (R \ W) : ℝ)
        ≤ ∑ x ∈ W, (dg G x ((R \ U) \ W) : ℝ) + ∑ x ∈ W, (dg G x U : ℝ) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have : R \ W ⊆ ((R \ U) \ W) ∪ U := by
        intro y hy; simp only [mem_union, mem_sdiff] at hy ⊢; tauto
      exact_mod_cast (dg_mono G this).trans (dg_union_le G x _ _)
    have h3 : ∑ x ∈ W, (dg G x U : ℝ) ≤ Δ * U.card := by
      have : ∑ x ∈ W, (dg G x U : ℝ) = ∑ y ∈ U, (dg G y W : ℝ) := by exact_mod_cast sum_dg_comm G W U
      rw [this]
      calc _ ≤ ∑ _y ∈ U, Δ := sum_le_sum fun y hy =>
            le_trans (by exact_mod_cast dg_mono G hWR') (hdeg y (hU hy))
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    linarith
  have hWc' : (U.card : ℝ) + W.card ≤ (1 + 2 * Δ / κ) * U.card := by
    have : (W.card : ℝ) ≤ 2 * Δ / κ * U.card := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; linarith
    linarith
  set K := (R \ U) \ W with hKdef
  have hKR : K ⊆ R := sdiff_subset.trans sdiff_subset
  have hKc : K.card + W.card + U.card = R.card := by
    have h1 : K.card + W.card = (R \ U).card := card_sdiff_add_card_eq_card hWR
    have h2 := card_sdiff_add_card_eq_card hU
    omega
  have hθ : 0 ≤ κ / (2 * Δ) := by positivity
  have hKexp : ∀ S ⊆ K, 2 * S.card ≤ K.card →
      κ / (2 * Δ) * S.card ≤ ((K \ S).filter (fun y => ∃ z ∈ S, G.Adj z y)).card := by
    intro S hS hSc
    by_cases hS0 : S = ∅
    · simp [hS0]
    have hdis : Disjoint W S := (disjoint_of_subset_left hS sdiff_disjoint).symm
    have hc : (W ∪ S).card = W.card + S.card := card_union_of_disjoint hdis
    have hnb : ¬ (W ∪ S) ∈ bad := by
      intro h
      have := hWmax _ h
      have := card_pos.2 (ne_empty_iff_nonempty.1 hS0)
      omega
    have hsub : W ∪ S ⊆ R \ U := union_subset hWR (hS.trans sdiff_subset)
    have hsz : 4 * (W ∪ S).card ≤ 3 * R.card := by
      have h1 : (W.card : ℝ) ≤ R.card / 8 := by
        have : (0:ℝ) ≤ U.card := by positivity
        linarith
      have h2 : 8 * W.card ≤ R.card := by
        have : (8 * W.card : ℝ) ≤ R.card := by linarith
        exact_mod_cast this
      omega
    have hgt : κ / 2 * (W ∪ S).card < ∑ x ∈ W ∪ S, (dg G x ((R \ U) \ (W ∪ S)) : ℝ) := by
      by_contra hcon
      exact hnb (by simp only [bad, mem_filter, mem_powerset]; exact ⟨hsub, hsz, not_lt.1 hcon⟩)
    rw [sum_union hdis, hc] at hgt
    have hKS : (R \ U) \ (W ∪ S) = K \ S := by
      ext y; simp only [hKdef, mem_sdiff, mem_union]; tauto
    have h1 : ∑ x ∈ W, (dg G x ((R \ U) \ (W ∪ S)) : ℝ) ≤ κ / 2 * W.card := by
      refine le_trans (sum_le_sum fun x _ => ?_) hW2
      exact_mod_cast dg_mono G (sdiff_subset_sdiff subset_rfl subset_union_left)
    have h2 : κ / 2 * S.card ≤ ∑ x ∈ S, (dg G x (K \ S) : ℝ) := by
      rw [hKS] at hgt h1; push_cast at hgt; linarith
    have h3 : ∑ x ∈ S, (dg G x (K \ S) : ℝ)
        ≤ Δ * ((K \ S).filter (fun y => ∃ z ∈ S, G.Adj z y)).card := by
      have e1 : ∑ x ∈ S, (dg G x (K \ S) : ℝ) = ∑ y ∈ K \ S, (dg G y S : ℝ) := by
        exact_mod_cast sum_dg_comm G S (K \ S)
      have e2 : ∑ y ∈ K \ S, (dg G y S : ℝ)
          = ∑ y ∈ (K \ S).filter (fun y => ∃ z ∈ S, G.Adj z y), (dg G y S : ℝ) := by
        symm
        refine sum_subset (filter_subset _ _) fun y hy hy' => ?_
        have : dg G y S = 0 := by
          rw [dg, card_eq_zero, filter_eq_empty_iff]
          intro z hz hyz
          exact hy' (mem_filter.2 ⟨hy, z, hz, hyz.symm⟩)
        exact_mod_cast this
      rw [e1, e2]
      calc _ ≤ ∑ _y ∈ (K \ S).filter (fun y => ∃ z ∈ S, G.Adj z y), Δ :=
            sum_le_sum fun y hy => le_trans (by exact_mod_cast dg_mono G (hS.trans hKR))
              (hdeg y (hKR (sdiff_subset (mem_filter.1 hy).1)))
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  -- some pair has both ends next to `K`
  have hpair : ∃ i ∈ I, (∃ x ∈ K, G.Adj (a i) x) ∧ (∃ y ∈ K, G.Adj (b i) y) := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ i ∈ I, d ≤ dg G (a i) (U ∪ W) + dg G (b i) (U ∪ W) := by
      intro i hi
      have key : ∀ z, (∀ x ∈ K, ¬ G.Adj z x) → (dg G z R : ℝ) ≤ dg G z (U ∪ W) := by
        intro z hz
        have : R.filter (G.Adj z) ⊆ (U ∪ W).filter (G.Adj z) := by
          intro y hy
          obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
          refine mem_filter.2 ⟨?_, hy2⟩
          by_contra h
          refine hz y ?_ hy2
          simp only [hKdef, mem_sdiff, mem_union] at h ⊢; tauto
        exact_mod_cast card_le_card this
      have p1 : (0:ℝ) ≤ dg G (a i) (U ∪ W) := by positivity
      have p2 : (0:ℝ) ≤ dg G (b i) (U ∪ W) := by positivity
      by_cases h : ∃ x ∈ K, G.Adj (a i) x
      · obtain ⟨x, hx, hax⟩ := h
        have := key (b i) (hcon i hi ⟨x, hx, hax⟩)
        have := hb i hi; linarith
      · push Not at h
        have := key (a i) h
        have := ha i hi; linarith
    have h2 : d * I.card ≤ ∑ v ∈ U ∪ W, (((I.filter fun i => G.Adj v (a i)).card : ℝ)
        + (I.filter fun i => G.Adj v (b i)).card) := by
      calc d * I.card = ∑ _i ∈ I, d := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ I, ((dg G (a i) (U ∪ W) : ℝ) + dg G (b i) (U ∪ W)) := sum_le_sum h1
        _ = _ := by
          rw [sum_add_distrib, sum_add_distrib]
          have : ∀ c : ι → V, ∑ i ∈ I, (dg G (c i) (U ∪ W) : ℝ)
              = ∑ v ∈ U ∪ W, ((I.filter fun i => G.Adj v (c i)).card : ℝ) := by
            intro c
            simp only [dg, card_filter]; push_cast
            rw [sum_comm]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [G.adj_comm]
          rw [this, this]
    have h3 : ∑ v ∈ U ∪ W, (((I.filter fun i => G.Adj v (a i)).card : ℝ)
        + (I.filter fun i => G.Adj v (b i)).card) ≤ τ * (U.card + W.card) := by
      calc _ ≤ ∑ _v ∈ U ∪ W, τ := sum_le_sum fun v hv => ht v (union_subset hU hWR' hv)
        _ = τ * (U ∪ W).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := by gcongr; exact_mod_cast card_union_le U W
    have h4 := mul_le_mul_of_nonneg_left hWc' hτ
    linarith
  obtain ⟨i, hi, ⟨x, hx, hax⟩, ⟨y, hy, hby⟩⟩ := hpair
  have hbig : ∀ x ∈ K, K.card < 2 * (ball G K x n).card := by
    intro x hx
    rcases ball_grow G hθ hKexp hx n with h | h
    · have h1 : (K.card : ℝ) ≤ R.card := by exact_mod_cast card_le_card hKR
      have : (K.card : ℝ) < 2 * (ball G K x n).card := by linarith
      exact_mod_cast this
    · exact h
  have hmeet : ∃ z, z ∈ ball G K x n ∧ z ∈ ball G K y n := by
    by_contra hcon
    push Not at hcon
    have h1 : Disjoint (ball G K x n) (ball G K y n) := Finset.disjoint_left.2 hcon
    have h2 := card_le_card (union_subset (ball_sub G hx n) (ball_sub G hy n))
    rw [card_union_of_disjoint h1] at h2
    have := hbig x hx; have := hbig y hy
    omega
  obtain ⟨z, hz1, hz2⟩ := hmeet
  obtain ⟨p, hp1, hp2⟩ := ball_walk G hx n z hz1
  obtain ⟨q, hq1, hq2⟩ := ball_walk G hy n z hz2
  refine ⟨i, hi, x, y, hax, hby.symm, p.append q.reverse, ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega
  · intro v hv
    have hKU : ∀ v ∈ K, v ∈ R \ U := fun v hv => sdiff_subset hv
    simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hv
    rcases hv with hv | hv
    · exact hKU _ (hp2 _ hv)
    · exact hKU _ (hq2 _ hv)

/-- pair `i` is joined by a path whose set of inner vertices is exactly `s`, and not empty -/
def Jn {ι : Type*} (a b : ι → V) (i : ι) (s : Finset V) : Prop :=
  ∃ x y, G.Adj (a i) x ∧ G.Adj y (b i) ∧ ∃ p : G.Walk x y, p.IsPath ∧ p.support.toFinset = s

/-- **One round.** Half of the pairs can be joined through disjoint sets. -/
theorem join_half {R : Finset V} {κ Δ d τ : ℝ} (hκ : 0 < κ) (hΔ : 0 < Δ)
    (hexp : ∀ S ⊆ R, 4 * S.card ≤ 3 * R.card → κ * S.card ≤ ∑ x ∈ S, (dg G x (R \ S) : ℝ))
    (hdeg : ∀ v ∈ R, (dg G v R : ℝ) ≤ Δ)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (a b : ι → V)
    (ha : ∀ i ∈ I, d ≤ dg G (a i) R) (hb : ∀ i ∈ I, d ≤ dg G (b i) R)
    (ht : ∀ v ∈ R, ((I.filter fun i => G.Adj v (a i)).card : ℝ)
      + (I.filter fun i => G.Adj v (b i)).card ≤ τ) (hτ : 0 ≤ τ) (n : ℕ)
    (hs1 : (1 + 2 * Δ / κ) * ((2 * n + 3) * I.card) ≤ R.card / 8)
    (hs2 : τ * ((1 + 2 * Δ / κ) * (2 * n + 3)) < d)
    (hn : (R.card : ℝ) < 2 * (1 + κ / (2 * Δ)) ^ n) (m : ℕ) (hm : 2 * m ≤ I.card + 1) :
    ∃ I' ⊆ I, I'.card = m ∧ ∃ s : ι → Finset V, (∀ i ∈ I', s i ⊆ R ∧ (s i).card ≤ 2 * n + 3 ∧
      Jn G a b i (s i)) ∧ ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (s i) (s j) := by
  induction m with
  | zero => exact ⟨∅, by simp, rfl, fun _ => ∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨I', hI', hc, s, h1, h2⟩ := ih (by omega)
    set U := I'.biUnion s with hUdef
    have hU : U ⊆ R := biUnion_subset.2 fun i hi => (h1 i hi).1
    have hUc : U.card ≤ m * (2 * n + 3) := by
      rw [← hc]; exact card_biUnion_le_card_mul _ _ _ fun i hi => (h1 i hi).2.1
    have hrem : (I \ I').card + m = I.card := by rw [← hc]; exact card_sdiff_add_card_eq_card hI'
    have hrem' : m + 1 ≤ (I \ I').card := by omega
    have hsub : I \ I' ⊆ I := sdiff_subset
    have hl : (0:ℝ) < 1 + 2 * Δ / κ := by positivity
    have hUr : (U.card : ℝ) ≤ m * (2 * n + 3) := by exact_mod_cast hUc
    have hmI : (m:ℝ) ≤ I.card := by exact_mod_cast (by omega : m ≤ I.card)
    have hmr : (m:ℝ) + 1 ≤ (I \ I').card := by exact_mod_cast hrem'
    have hd : 0 < d := lt_of_le_of_lt (by positivity) hs2
    obtain ⟨i, hi, x, y, hax, hyb, p, hp1, hp2⟩ := join_one G hU hκ hΔ hexp hdeg (I \ I')
      (card_pos.1 (by omega)) a b (fun i hi => ha i (hsub hi)) (fun i hi => hb i (hsub hi))
      (fun v hv => by
        refine le_trans ?_ (ht v hv)
        gcongr) hτ
      (by
        refine le_trans ?_ hs1
        gcongr
        calc (U.card : ℝ) ≤ m * (2 * n + 3) := hUr
          _ ≤ I.card * (2 * n + 3) := by gcongr
          _ = _ := by ring)
      (by
        calc τ * ((1 + 2 * Δ / κ) * U.card) ≤ τ * ((1 + 2 * Δ / κ) * (m * (2 * n + 3))) := by gcongr
          _ = (τ * ((1 + 2 * Δ / κ) * (2 * n + 3))) * m := by ring
          _ ≤ d * m := by gcongr
          _ < d * (I \ I').card := by nlinarith) n hn
    obtain ⟨hiI, hiI'⟩ := mem_sdiff.1 hi
    have hbp : ∀ v ∈ p.bypass.support.toFinset, v ∈ R \ U := fun v hv =>
      hp2 v (p.support_bypass_subset_support (List.mem_toFinset.1 hv))
    refine ⟨insert i I', insert_subset hiI hI', by rw [card_insert_of_notMem hiI', hc],
      Function.update s i p.bypass.support.toFinset, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · rw [Function.update_self]
        refine ⟨fun v hv => (mem_sdiff.1 (hbp v hv)).1, ?_, x, y, hax, hyb, p.bypass,
          p.bypass_isPath, rfl⟩
        refine (List.toFinset_card_le _).trans ?_
        rw [SimpleGraph.Walk.length_support]
        have := p.length_bypass_le_length; omega
      · have : j ≠ i := fun h => hiI' (h ▸ hj)
        rw [Function.update_of_ne this]; exact h1 j hj
    · have key : ∀ j ∈ I', Disjoint p.bypass.support.toFinset (s j) := by
        intro j hj
        rw [Finset.disjoint_left]; intro v hv hv'
        exact (mem_sdiff.1 (hbp v hv)).2 (mem_biUnion.2 ⟨j, hj, hv'⟩)
      intro j hj j' hj' hne
      rcases mem_insert.1 hj with rfl | gj <;> rcases mem_insert.1 hj' with rfl | gj'
      · exact absurd rfl hne
      · rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]; exact key j' gj'
      · rw [Function.update_self, Function.update_of_ne hne]; exact (key j gj).symm
      · have e1 : j ≠ i := fun h => hiI' (h ▸ gj)
        have e2 : j' ≠ i := fun h => hiI' (h ▸ gj')
        rw [Function.update_of_ne e1, Function.update_of_ne e2]; exact h2 j gj j' gj' hne

/-- **All rounds.** With `J` disjoint expanding sets, fewer than `2 ^ J` pairs can be joined by
disjoint paths. -/
theorem join_all {κ Δ d τ : ℝ} (hκ : 0 < κ) (hΔ : 0 < Δ) (n k : ℕ)
    {ι : Type*} [DecidableEq ι] (a b : ι → V) (hτ : 0 ≤ τ)
    (hs2 : τ * ((1 + 2 * Δ / κ) * (2 * n + 3)) < d) (J : ℕ) :
    ∀ (R : Fin J → Finset V) (_ : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (_ : ∀ j, ∀ S ⊆ R j, 4 * S.card ≤ 3 * (R j).card →
      κ * S.card ≤ ∑ x ∈ S, (dg G x (R j \ S) : ℝ))
    (_ : ∀ j, ∀ v ∈ R j, (dg G v (R j) : ℝ) ≤ Δ)
    (_ : ∀ j, (1 + 2 * Δ / κ) * ((2 * n + 3) * k) ≤ (R j).card / 8)
    (_ : ∀ j, ((R j).card : ℝ) < 2 * (1 + κ / (2 * Δ)) ^ n)
    (I : Finset ι) (_ : I.card < 2 ^ J) (_ : I.card ≤ k)
    (_ : ∀ j, ∀ i ∈ I, d ≤ dg G (a i) (R j)) (_ : ∀ j, ∀ i ∈ I, d ≤ dg G (b i) (R j))
    (_ : ∀ j, ∀ v ∈ R j, ((I.filter fun i => G.Adj v (a i)).card : ℝ)
      + (I.filter fun i => G.Adj v (b i)).card ≤ τ),
    ∃ s : ι → Finset V, (∀ i ∈ I, s i ⊆ univ.biUnion R ∧ (s i).card ≤ 2 * n + 3 ∧
      Jn G a b i (s i)) ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (s i) (s j) := by
  induction J with
  | zero =>
    intro R _ _ _ _ _ I hI _ _ _ _
    have : I = ∅ := card_eq_zero.1 (by simpa using hI)
    subst this; exact ⟨fun _ => ∅, by simp, by simp⟩
  | succ J ih =>
    intro R hdis hexp hdeg hsz hn I hI hIk ha hb ht
    have hl : (0:ℝ) < 1 + 2 * Δ / κ := by positivity
    have hIk' : (I.card : ℝ) ≤ k := by exact_mod_cast hIk
    obtain ⟨I', hI', hc, s, h1, h2⟩ := join_half G hκ hΔ (hexp 0) (hdeg 0) I a b (ha 0) (hb 0)
      (ht 0) hτ n (le_trans (by gcongr) (hsz 0)) hs2 (hn 0) ((I.card + 1) / 2) (by omega)
    have hrem : (I \ I').card + I'.card = I.card := card_sdiff_add_card_eq_card hI'
    have hsub : I \ I' ⊆ I := sdiff_subset
    have hsucc : ∀ i j : Fin J, i ≠ j → i.succ ≠ j.succ := fun i j h h' => h (Fin.succ_injective _ h')
    obtain ⟨s', h3, h4⟩ := ih (fun j => R j.succ) (fun i j h => hdis _ _ (hsucc i j h))
      (fun j => hexp _) (fun j => hdeg _) (fun j => hsz _) (fun j => hn _) (I \ I')
      (by rw [pow_succ] at hI; omega) (by omega)
      (fun j i hi => ha _ i (hsub hi)) (fun j i hi => hb _ i (hsub hi))
      (fun j v hv => by
        refine le_trans ?_ (ht _ v hv)
        gcongr)
    have hcross : ∀ i ∈ I', ∀ j ∈ I \ I', Disjoint (s i) (s' j) := by
      intro i hi j hj
      rw [Finset.disjoint_left]; intro v hv hv'
      obtain ⟨q, _, hq⟩ := mem_biUnion.1 ((h3 j hj).1 hv')
      exact Finset.disjoint_left.1 (hdis 0 q.succ (Fin.succ_ne_zero q).symm) ((h1 i hi).1 hv) hq
    refine ⟨fun i => if i ∈ I' then s i else s' i, ?_, ?_⟩
    · intro i hi
      by_cases h : i ∈ I'
      · simp only [h, ite_true]
        refine ⟨(h1 i h).1.trans (subset_biUnion_of_mem R (mem_univ 0)), (h1 i h).2⟩
      · simp only [h, ite_false]
        have hi' : i ∈ I \ I' := mem_sdiff.2 ⟨hi, h⟩
        refine ⟨(h3 i hi').1.trans ?_, (h3 i hi').2⟩
        refine biUnion_subset.2 fun j _ => subset_biUnion_of_mem R (mem_univ j.succ)
    · intro i hi j hj hne
      by_cases h : i ∈ I' <;> by_cases h' : j ∈ I' <;> simp only [h, h', ite_true, ite_false]
      · exact h2 i h j h' hne
      · exact hcross i h j (mem_sdiff.2 ⟨hj, h'⟩)
      · exact (hcross j h' i (mem_sdiff.2 ⟨hi, h⟩)).symm
      · exact h4 i (mem_sdiff.2 ⟨hi, h⟩) j (mem_sdiff.2 ⟨hj, h'⟩) hne

end HamExp
