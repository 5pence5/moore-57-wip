import VT.Pick
import VT.Gap
import VT.Disp

/-!
# The copies with their exact weights

`f i u v = 1 / (k * c u v)`, where `c u v` is the number of copies that contain the edge, and `x i v` is the
sum of `f i` at `v`. The sums over the copies are exactly 1, and the two sides of a copy have the same total.
-/

open Finset Classical

namespace VT

open UniformPaths

variable {V : Type} [Fintype V] {G H : SimpleGraph V}

structure Sys (H : SimpleGraph V) {ι : Type} [Fintype ι] (k : ℕ) (P M : ι → Finset V) (F : ι → SimpleGraph V)
    (f : ι → V → V → ℝ) (x : ι → V → ℝ) (m : ι → ℝ) (x0 x1 f0 f1 ν : ℝ) : Prop where
  disj : ∀ i, Disjoint (P i) (M i)
  sides : ∀ i u v, (F i).Adj u v → (u ∈ P i ∧ v ∈ M i) ∨ (u ∈ M i ∧ v ∈ P i)
  cop : Copies H (fun i v => v ∈ P i ∪ M i) (fun i v => decide (v ∈ P i)) F
  reg : ∀ u, #{v | H.Adj u v} = k
  fs : ∀ i u v, f i u v = f i v u
  fz : ∀ i u v, ¬ (F i).Adj u v → f i u v = 0
  flo : ∀ i u v, (F i).Adj u v → f0 ≤ f i u v
  fhi : ∀ i u v, f i u v ≤ f1
  hx : ∀ i u, x i u = ∑ v, f i u v
  xlo : ∀ i, ∀ v ∈ P i ∪ M i, x0 ≤ x i v
  xhi : ∀ i v, x i v ≤ x1
  one : ∀ v, ∑ i, x i v = 1
  mP : ∀ i, ∑ v ∈ P i, x i v = m i
  mM : ∀ i, ∑ v ∈ M i, x i v = m i
  gap : ∀ i, Nm (fun u v => f i u v / (x i u * x i v) - 1 / m i) (P i) (M i) (x i) (x i) ν

variable {P M : Finset V}

/-- Expansion of the template, counted with ordered edges. -/
lemma tp_exp {d k : ℕ} {L : ℝ} (hT : Template G H P M d k L) {B : Finset V} (hB : B ⊆ P ∪ M)
    (h2 : 2 * #B ≤ #(P ∪ M)) : (d : ℝ) / (64 * L) * #B ≤
      #{e : V × V | (tp H P M).Adj e.1 e.2 ∧ e.1 ∈ B ∧ e.2 ∉ B} := by
  have h := hT.exp B hB h2
  rw [div_mul_eq_mul_div]
  refine h.trans ?_
  norm_cast
  let A1 : Finset (V × V) := {e ∈ (P ∩ B) ×ˢ (M \ B) | H.Adj e.1 e.2}
  let A2 : Finset (V × V) := {e ∈ (P \ B) ×ˢ (M ∩ B) | H.Adj e.1 e.2}
  have e2 : eb H (P \ B) (M ∩ B) = #(A2.image Prod.swap) := (card_image_of_injective _ Prod.swap_injective).symm
  rw [show eb H (P ∩ B) (M \ B) = #A1 from rfl, e2, ← card_union_of_disjoint]
  · refine card_le_card fun e he => mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 he with h3 | h3
    · obtain ⟨h4, h5⟩ := mem_filter.1 h3
      obtain ⟨h6, h7⟩ := mem_product.1 h4
      have h6 := mem_inter.1 h6; have h7 := mem_sdiff.1 h7
      exact ⟨tp_adj.2 ⟨h5, Or.inl ⟨h6.1, h7.1⟩⟩, h6.2, h7.2⟩
    · obtain ⟨e', h8, rfl⟩ := mem_image.1 h3
      obtain ⟨h4, h5⟩ := mem_filter.1 h8
      obtain ⟨h6, h7⟩ := mem_product.1 h4
      have h6 := mem_sdiff.1 h6; have h7 := mem_inter.1 h7
      exact ⟨tp_adj.2 ⟨h5.symm, Or.inr ⟨h7.1, h6.1⟩⟩, h7.2, h6.2⟩
  · rw [Finset.disjoint_left]
    intro e h3 h4
    obtain ⟨e', h8, rfl⟩ := mem_image.1 h4
    have a := (mem_inter.1 (mem_product.1 (mem_filter.1 h3).1).1).1
    have b := (mem_inter.1 (mem_product.1 (mem_filter.1 h8).1).2).1
    exact Finset.disjoint_left.1 hT.disj a b

/-- The set `P` in the copy `g`. -/
noncomputable def pl (g : Equiv.Perm V) (P : Finset V) : Finset V := {v | g v ∈ P}

@[simp] lemma mem_pl {g : Equiv.Perm V} {v : V} : v ∈ pl g P ↔ g v ∈ P := by simp [pl]

lemma card_pl (g : Equiv.Perm V) (P : Finset V) : #(pl g P) = #P :=
  card_bij (fun v _ => g v) (fun v hv => mem_pl.1 hv) (fun _ _ _ _ h => g.injective h)
    fun v hv => ⟨g.symm v, by simpa using hv, by simp⟩

lemma copy_exp {d k : ℕ} {L : ℝ} (hT : Template G H P M d k L) (g : Equiv.Perm V) {B : Finset V}
    (hB : B ⊆ pl g P ∪ pl g M) (h2 : 2 * #B ≤ #(pl g P ∪ pl g M)) : (d : ℝ) / (64 * L) * #B ≤
      #{e : V × V | ((tp H P M).comap g).Adj e.1 e.2 ∧ e.1 ∈ B ∧ e.2 ∉ B} := by
  have mB : ∀ v, g v ∈ B.image g ↔ v ∈ B := fun v => by
    rw [mem_image]; exact ⟨fun ⟨a, h1, h3⟩ => g.injective h3 ▸ h1, fun h => ⟨v, h, rfl⟩⟩
  have cB : #(B.image g) = #B := card_image_of_injective _ g.injective
  have cU : #(pl g P ∪ pl g M) = #(P ∪ M) := by
    rw [← card_pl g (P ∪ M)]; congr 1; ext v; simp
  have := tp_exp hT (B := B.image g) (fun v hv => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
    have := hB ha; simpa using this) (by rw [cB, ← cU]; exact h2)
  rw [cB] at this
  refine this.trans (Nat.cast_le.2 (card_le_card_of_injOn (fun e => (g.symm e.1, g.symm e.2)) (fun e he => ?_)
    fun e _ e' _ h => ?_))
  · obtain ⟨-, h1, h3, h4⟩ := mem_filter.1 he
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩)
    · simpa using h1
    · rw [← mB]; simpa using h3
    · rw [← mB]; simpa using h4
  · exact Prod.ext (g.symm.injective (congrArg Prod.fst h)) (g.symm.injective (congrArg Prod.snd h))

/-- Expansion gives connectivity. -/
lemma conn_of_exp {F : SimpleGraph V} {U : Finset V} {e0 : ℝ} (he : 0 < e0) (hU : ∀ x y, F.Adj x y → x ∈ U)
    (exp : ∀ B ⊆ U, 2 * #B ≤ #U → e0 * #B ≤ #{e : V × V | F.Adj e.1 e.2 ∧ e.1 ∈ B ∧ e.2 ∉ B}) {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) : F.Reachable x y := by
  by_contra hxy
  let B : Finset V := {z ∈ U | F.Reachable x z}
  have mB : ∀ z, z ∈ B ↔ z ∈ U ∧ F.Reachable x z := fun z => mem_filter
  have key : ∀ B' ⊆ U, (∀ a b, F.Adj a b → a ∈ B' → b ∈ B') → 2 * #B' ≤ #U → B' = ∅ := by
    intro B' h1 h2 h3
    have h4 := exp B' h1 h3
    rw [filter_eq_empty_iff.2 (fun e _ h => h.2.2 (h2 _ _ h.1 h.2.1)), card_empty, Nat.cast_zero] at h4
    have : (#B' : ℝ) = 0 := le_antisymm (nonpos_of_mul_nonpos_right h4 he) (Nat.cast_nonneg _)
    exact card_eq_zero.1 (by exact_mod_cast this)
  have c1 : ∀ a b, F.Adj a b → a ∈ B → b ∈ B := fun a b hab ha =>
    (mB b).2 ⟨hU b a hab.symm, ((mB a).1 ha).2.trans hab.reachable⟩
  have bU : B ⊆ U := filter_subset _ _
  have xB : x ∈ B := (mB x).2 ⟨hx, .refl _⟩
  have yB : y ∈ U \ B := mem_sdiff.2 ⟨hy, fun h => hxy ((mB y).1 h).2⟩
  by_cases h : 2 * #B ≤ #U
  · rw [key B bU c1 h] at xB; simp at xB
  · have := card_sdiff_of_subset bU
    have := card_le_card bU
    rw [key (U \ B) sdiff_subset (fun a b hab ha => mem_sdiff.2 ⟨hU b a hab.symm, fun hb =>
      (mem_sdiff.1 ha).2 (c1 b a hab.symm hb)⟩) (by omega)] at yB
    simp at yB

theorem setup {d k : ℕ} {L A : ℝ} (hT : Template G H P M d k L) (hd : 0 < d) (hkd : k ≤ d) (hL : 1 ≤ L)
    (hA : 1 ≤ A) {N : ℕ} {g : Fin N → Equiv.Perm V}
    (hg : ∀ i, g i ∈ Sym' G G)
    (hc : ∀ x y, H.Adj x y → A ≤ #{i | (tp H P M).Adj (g i x) (g i y)} ∧
        (#{i | (tp H P M).Adj (g i x) (g i y)} : ℝ) ≤ 96 * A) :
    ∃ f x m, Sys H k (fun i => pl (g i) P) (fun i => pl (g i) M) (fun i => (tp H P M).comap (g i)) f x m
      (1 / (1536 * A)) (1 / A) (1 / (96 * A * k)) (1 / (A * k)) (1 - 1 / (2 ^ 22 * L ^ 2)) := by
  have A0 : 0 < A := by linarith
  have L0 : 0 < L := by linarith
  have dr : (0:ℝ) < d := by exact_mod_cast hd
  let F : Fin N → SimpleGraph V := fun i => (tp H P M).comap (g i)
  have aF : ∀ i u v, (F i).Adj u v ↔ (tp H P M).Adj (g i u) (g i v) := fun _ _ _ => Iff.rfl
  have FH : ∀ i u v, (F i).Adj u v → H.Adj u v := fun i u v h => (hT.inv _ (hg i) _ _).1 ((aF i u v).1 h).1
  let C : V → V → ℝ := fun u v => #{i | (F i).Adj u v}
  have Cs : ∀ u v, C u v = C v u := fun u v => by simp only [C, SimpleGraph.adj_comm]
  let f : Fin N → V → V → ℝ := fun i u v => if (F i).Adj u v then 1 / (k * C u v) else 0
  let x : Fin N → V → ℝ := fun i u => ∑ v, f i u v
  have sides : ∀ i u v, (F i).Adj u v → (u ∈ pl (g i) P ∧ v ∈ pl (g i) M) ∨ (u ∈ pl (g i) M ∧ v ∈ pl (g i) P) := by
    intro i u v h
    simpa using ((aF i u v).1 h).2
  have disj : ∀ i, Disjoint (pl (g i) P) (pl (g i) M) := fun i => by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact Finset.disjoint_left.1 hT.disj (mem_pl.1 h1) (mem_pl.1 h2)
  have deg : ∀ i, ∀ v ∈ pl (g i) P ∪ pl (g i) M, (d:ℝ) / 16 ≤ #{y | (F i).Adj v y} := by
    intro i v hv
    have tr : ∀ S : Finset V, (∀ z ∈ S, H.Adj (g i v) z → (tp H P M).Adj (g i v) z) →
        #{z ∈ S | H.Adj (g i v) z} ≤ #{y | (F i).Adj v y} := by
      intro S hS
      refine card_le_card_of_injOn (g i).symm (fun z hz => ?_) (g i).symm.injective.injOn
      obtain ⟨h1, h2⟩ := mem_filter.1 hz
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (aF _ _ _).2 (by simpa using hS z h1 h2)⟩)
    rcases mem_union.1 hv with h | h
    · have h := mem_pl.1 h
      exact (hT.degP _ h).trans (Nat.cast_le.2 (tr M fun z hz hz' => tp_adj.2 ⟨hz', Or.inl ⟨h, hz⟩⟩))
    · have h := mem_pl.1 h
      exact (hT.degM _ h).trans (Nat.cast_le.2 (tr P fun z hz hz' => tp_adj.2 ⟨hz', Or.inr ⟨h, hz⟩⟩))
  have degF : ∀ i v, #{y | (F i).Adj v y} ≤ k := fun i v => by
    rw [← hT.reg v]; exact card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, FH i v y (mem_filter.1 hy).2⟩
  obtain ⟨z0, hz0⟩ := hT.ne
  have k0 : 0 < k := by
    have h1 : (0:ℝ) < #{y | H.Adj z0 y} := by
      rcases mem_union.1 hz0 with h | h
      · refine lt_of_lt_of_le (by positivity) ((hT.degP _ h).trans (Nat.cast_le.2 (card_le_card fun y hy => ?_)))
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩
      · refine lt_of_lt_of_le (by positivity) ((hT.degM _ h).trans (Nat.cast_le.2 (card_le_card fun y hy => ?_)))
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩
    rw [hT.reg] at h1; exact_mod_cast h1
  have kr : (0:ℝ) < k := by exact_mod_cast k0
  have flo : ∀ i u v, (F i).Adj u v → 1 / (96 * A * k) ≤ f i u v := by
    intro i u v h
    simp only [f, h, if_true]
    have h1 := hc u v (FH i u v h)
    have h2 : 0 < C u v := A0.trans_le h1.1
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1.2 kr.le
  have fhi : ∀ i u v, f i u v ≤ 1 / (A * k) := by
    intro i u v
    simp only [f]; split_ifs with h
    · have h1 := hc u v (FH i u v h)
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1.1 kr.le
    · positivity
  have fz : ∀ i u v, ¬ (F i).Adj u v → f i u v = 0 := fun i u v h => by simp only [f, h, if_false]
  have fs : ∀ i u v, f i u v = f i v u := fun i u v => by simp only [f, (F i).adj_comm u v, Cs u v]
  have xs : ∀ i u, x i u = ∑ v with (F i).Adj u v, f i u v := by
    intro i u; simp only [x]
    exact (sum_subset (subset_univ _) fun v _ hv => fz i u v fun h => hv (mem_filter.2 ⟨mem_univ _, h⟩)).symm
  have xlo : ∀ i, ∀ v ∈ pl (g i) P ∪ pl (g i) M, 1 / (1536 * A) ≤ x i v := by
    intro i v hv
    rw [xs]
    refine le_trans ?_ (sum_le_sum fun y hy => flo i v y (mem_filter.1 hy).2)
    rw [sum_const, nsmul_eq_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (deg i v hv) (by positivity))
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (k:ℝ) ≤ d := by exact_mod_cast hkd
    nlinarith
  have xhi : ∀ i v, x i v ≤ 1 / A := by
    intro i v
    rw [xs]
    refine (sum_le_sum fun y _ => fhi i v y).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (degF i v)) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have one : ∀ v, ∑ i, x i v = 1 := by
    intro v
    simp only [x]; rw [sum_comm]
    have : ∀ y, ∑ i, f i v y = if H.Adj v y then 1 / (k:ℝ) else 0 := by
      intro y
      simp only [f]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      split_ifs with h
      · have : (0:ℝ) < C v y := A0.trans_le (hc v y h).1
        change C v y * _ = _
        field_simp
      · rw [filter_eq_empty_iff.2 fun i _ h' => h (FH i v y h')]; simp
    simp only [this]
    rw [← sum_filter, sum_const, hT.reg, nsmul_eq_mul]; field_simp
  have U : ∀ i u v, (F i).Adj u v → u ∈ pl (g i) P ∪ pl (g i) M := fun i u v h =>
    (sides i u v h).elim (fun h => mem_union_left _ h.1) fun h => mem_union_right _ h.1
  let m : Fin N → ℝ := fun i => ∑ v ∈ pl (g i) P, x i v
  have part : ∀ i (P' M' : Finset V), (∀ u v, (F i).Adj u v → u ∈ P' → v ∈ M') → ∀ u ∈ P', x i u = ∑ v ∈ M', f i u v := by
    intro i P' M' h u hu
    exact (sum_subset (subset_univ _) fun v _ hv => fz i u v fun h' => hv (h u v h' hu)).symm
  have PM : ∀ i u v, (F i).Adj u v → u ∈ pl (g i) P → v ∈ pl (g i) M := fun i u v h hu =>
    (sides i u v h).elim (fun h => h.2) fun h => (Finset.disjoint_left.1 (disj i) hu h.1).elim
  have MP : ∀ i u v, (F i).Adj u v → u ∈ pl (g i) M → v ∈ pl (g i) P := fun i u v h hu =>
    (sides i u v h).elim (fun h => (Finset.disjoint_left.1 (disj i) h.1 hu).elim) fun h => h.2
  have mM : ∀ i, ∑ v ∈ pl (g i) M, x i v = m i := by
    intro i
    simp only [m]
    rw [sum_congr rfl (part i _ _ (MP i)), sum_comm, sum_congr rfl (part i _ _ (PM i))]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => fs i v u
  have uu : ∀ i, (pl (g i) P ∪ pl (g i) M).Nonempty := fun i =>
    ⟨(g i).symm z0, by rcases mem_union.1 hz0 with h | h <;> simp [h]⟩
  have m0 : ∀ i, 0 < m i := by
    intro i
    obtain ⟨v, hv⟩ := uu i
    have xp : ∀ v, 0 ≤ x i v := fun v => sum_nonneg fun y _ => by simp only [f]; split_ifs <;> positivity
    have h1 : 0 < x i v := lt_of_lt_of_le (by positivity) (xlo i v hv)
    rcases mem_union.1 hv with h | h
    · exact h1.trans_le (single_le_sum (f := x i) (fun v _ => xp v) h)
    · rw [← mM]; exact h1.trans_le (single_le_sum (f := x i) (fun v _ => xp v) h)
  have e0p : 0 < (d:ℝ) / (64 * L) := by positivity
  refine ⟨f, x, m, disj, sides, ?_, hT.reg, fs, fz, flo, fhi, fun _ _ => rfl, xlo, xhi, one, fun _ => rfl, mM, fun i => ?_⟩
  · refine ⟨uu, fun v => ?_, FH, fun i u v h => ⟨U i u v h, U i v u h.symm⟩, fun i u v h => ?_,
      fun i u v hu hv => conn_of_exp e0p (U i) (fun B hB h2 => copy_exp hT (g i) hB h2) hu hv, fun u v h => ?_⟩
    · by_contra h; push Not at h
      have : ∑ i, x i v = 0 := sum_eq_zero fun i _ => sum_eq_zero fun y _ => fz i v y fun h' => h i (U i v y h')
      rw [one] at this; norm_num at this
    · have h1 : ∀ v, v ∈ pl (g i) M → v ∉ pl (g i) P := fun v h h' => Finset.disjoint_left.1 (disj i) h' h
      rcases sides i u v h with h2 | h2
      · simp only [h2.1, h1 v h2.2]; simp
      · simp only [h2.2, h1 u h2.1]; simp
    · have h1 := (hc u v h).1
      have h2 : 0 < #{i | (tp H P M).Adj (g i u) (g i v)} := by
        have : (0:ℝ) < #{i | (tp H P M).Adj (g i u) (g i v)} := A0.trans_le h1
        exact_mod_cast this
      obtain ⟨i, hi⟩ := card_pos.1 h2
      exact ⟨i, (mem_filter.1 hi).2⟩
  · have e1 : ((d:ℝ) / (64 * L)) ^ 2 * (1 / (96 * A * k)) / (8 * k * (1 / A)) = (d / k) ^ 2 / (3145728 * L ^ 2) := by
      field_simp; norm_num
    have l1 : 1 ≤ ((d:ℝ) / k) ^ 2 := by
      have : 1 ≤ (d:ℝ) / k := by rw [one_le_div kr]; exact_mod_cast hkd
      nlinarith
    have l2 : (d:ℝ) / k ≤ 16 := by
      obtain ⟨v, hv⟩ := uu i
      have h1 := (deg i v hv).trans (Nat.cast_le.2 (degF i v))
      rw [div_le_iff₀ kr]; linarith
    have l3 : ((d:ℝ) / k) ^ 2 ≤ 256 := by
      have : (0:ℝ) ≤ (d:ℝ) / k := by positivity
      nlinarith
    have L1 : 1 ≤ L ^ 2 := by nlinarith
    have g1 : 1 / (2 ^ 22 * L ^ 2) ≤ ((d:ℝ) / k) ^ 2 / (3145728 * L ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have g2 : ((d:ℝ) / k) ^ 2 / (3145728 * L ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have xp : ∀ v, 0 ≤ x i v := fun v => sum_nonneg fun y _ => by simp only [f]; split_ifs <;> positivity
    refine (gap (F := F i) (disj i) (uu i) (sides i) k0 (degF i) e0p.le (fun B hB h2 => copy_exp hT (g i) hB h2)
      (fs i) (fz i) (by positivity) (flo i) (fun _ => rfl) (x1 := 1 / A) (by positivity) (xhi i) (m0 i) rfl (mM i)
      (ν := 1 - ((d:ℝ) / k) ^ 2 / (3145728 * L ^ 2)) (by rw [← e1]) (by linarith)).mono xp (by linarith) (by linarith)

end VT
