import UniformPaths.Transitive

/-!
# Rank gained by joining the pieces, edge orbit by edge orbit

`H` has pieces of size `h`, `G` is connected and the group is transitive on vertices. Give every
vertex a vector `φ x`, constant on pieces. If every edge of `G` whose difference is outside the
subspace `U` has an end in `B`, then all differences together add at most
`2 |B| (1/h - 1/n)` to the dimension of `U`. The bounds for the single orbits telescope.
-/

open Finset Classical Submodule UniformPaths

namespace CB

variable {V : Type*} [Fintype V] {𝕜 W : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W]

/-- Differences along `K`. -/
def dif (𝕜 : Type*) {W : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W] (K : SimpleGraph V) (φ : V → W) :
    Submodule 𝕜 W :=
  span 𝕜 {w | ∃ x y, K.Reachable x y ∧ w = φ x - φ y}

lemma dif_mem {K : SimpleGraph V} {φ : V → W} {x y : V} (h : K.Reachable x y) :
    φ x - φ y ∈ dif 𝕜 K φ := subset_span ⟨x, y, h, rfl⟩

/-- Vertices of the same component of `K` with the same vector modulo `U`. -/
noncomputable def cell (𝕜 : Type*) {W : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W]
    (K : SimpleGraph V) (φ : V → W) (U : Submodule 𝕜 W) (x : V) : Finset V :=
  {y | K.Reachable x y ∧ φ x - φ y ∈ U}

variable {K O : SimpleGraph V} {φ : V → W} {U : Submodule 𝕜 W}

lemma mem_cell {x y : V} : y ∈ cell 𝕜 K φ U x ↔ K.Reachable x y ∧ φ x - φ y ∈ U := by simp [cell]

lemma self_mem_cell (x : V) : x ∈ cell 𝕜 K φ U x := mem_cell.2 ⟨.rfl, by simp⟩

lemma cell_eq {x y : V} (h : y ∈ cell 𝕜 K φ U x) : cell 𝕜 K φ U y = cell 𝕜 K φ U x := by
  obtain ⟨h1, h2⟩ := mem_cell.1 h
  ext z
  rw [mem_cell, mem_cell]
  refine and_congr ⟨h1.trans, h1.symm.trans⟩ ?_
  have e : φ x - φ z = (φ x - φ y) + (φ y - φ z) := by abel
  rw [e]; exact (Submodule.add_mem_iff_right _ h2).symm

lemma cell_eq_iff {x y : V} : cell 𝕜 K φ U y = cell 𝕜 K φ U x ↔ y ∈ cell 𝕜 K φ U x :=
  ⟨fun h => h ▸ self_mem_cell y, cell_eq⟩

lemma card_cells (K : SimpleGraph V) {b : ℕ} (hb : ∀ x, #{y | K.Reachable x y} = b) :
    Fintype.card K.ConnectedComponent * b = Fintype.card V := by
  rw [← card_univ (α := V), card_eq_sum_card_fiberwise (f := K.connectedComponentMk) (t := univ)
    fun _ _ => mem_coe.2 (mem_univ _), sum_congr rfl fun c _ => ?_, sum_const, smul_eq_mul, card_univ]
  obtain ⟨x, rfl⟩ := c.exists_rep
  rw [← hb x]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and]
  exact SimpleGraph.ConnectedComponent.eq.trans ⟨fun h => h.symm, fun h => h.symm⟩

/-- The gain is at most the number of cells minus the number of components. -/
lemma gain_le_cells [FiniteDimensional 𝕜 W] (K : SimpleGraph V) (φ : V → W) (U : Submodule 𝕜 W) :
    Module.finrank 𝕜 (U ⊔ dif 𝕜 K φ : Submodule 𝕜 W) + Fintype.card K.ConnectedComponent ≤
      Module.finrank 𝕜 U + #(univ.image (cell 𝕜 K φ U)) := by
  let rt : K.ConnectedComponent → V := fun c => c.out
  have hrt : ∀ x, K.Reachable x (rt (K.connectedComponentMk x)) := fun x =>
    (SimpleGraph.ConnectedComponent.exact (K.connectedComponentMk x).out_eq).symm
  let A : Finset (Finset V) := univ.image fun c => cell 𝕜 K φ U (rt c)
  let cells := univ.image (cell 𝕜 K φ U)
  have hA : #A = Fintype.card K.ConnectedComponent := by
    rw [card_image_of_injective, card_univ]
    intro c c' h
    have h1 := (mem_cell.1 (cell_eq_iff.1 h)).1
    have h2 := SimpleGraph.ConnectedComponent.sound h1
    have e : ∀ c : K.ConnectedComponent, K.connectedComponentMk (rt c) = c := fun c => c.out_eq
    rw [e, e] at h2; exact h2.symm
  have hAc : A ⊆ cells := by
    intro X hX
    obtain ⟨c, -, rfl⟩ := mem_image.1 hX
    exact mem_image_of_mem _ (mem_univ _)
  have hex : ∀ X : Finset V, ∃ w : W, ∀ x, cell 𝕜 K φ U x = X →
      φ x - φ (rt (K.connectedComponentMk x)) - w ∈ U := by
    intro X
    by_cases h : ∃ x, cell 𝕜 K φ U x = X
    · obtain ⟨x, hx⟩ := h
      refine ⟨φ x - φ (rt (K.connectedComponentMk x)), fun y hy => ?_⟩
      have h1 := mem_cell.1 (cell_eq_iff.1 (hy.trans hx.symm))
      rw [← SimpleGraph.ConnectedComponent.sound h1.1]
      have := U.neg_mem h1.2
      have e : φ y - φ (rt (K.connectedComponentMk x)) - (φ x - φ (rt (K.connectedComponentMk x))) =
        -(φ x - φ y) := by abel
      rwa [e]
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h⟩
  choose w hw using hex
  let S := span 𝕜 (((cells \ A).image w : Finset W) : Set W)
  have one : ∀ x, φ x - φ (rt (K.connectedComponentMk x)) ∈ U ⊔ S := by
    intro x
    by_cases h : cell 𝕜 K φ U x ∈ A
    · obtain ⟨c, -, hc⟩ := mem_image.1 h
      have h1 := mem_cell.1 (cell_eq_iff.1 hc)
      have h2 := SimpleGraph.ConnectedComponent.sound h1.1
      have e : K.connectedComponentMk (rt c) = c := c.out_eq
      rw [h2, e]
      exact Submodule.mem_sup_left h1.2
    · have h1 : w (cell 𝕜 K φ U x) ∈ S := subset_span (by
        exact_mod_cast mem_image_of_mem w (mem_sdiff.2 ⟨mem_image_of_mem _ (mem_univ x), h⟩))
      have := add_mem (Submodule.mem_sup_left (T := S) (hw _ x rfl)) (Submodule.mem_sup_right (S := U) h1)
      simpa using this
  have hle : U ⊔ dif 𝕜 K φ ≤ U ⊔ S := by
    refine sup_le le_sup_left ?_
    rw [dif, span_le]
    rintro _ ⟨x, y, h, rfl⟩
    have := sub_mem (one x) (one y)
    rw [SimpleGraph.ConnectedComponent.sound h] at this
    simpa using this
  have h1 : Module.finrank 𝕜 (U ⊔ dif 𝕜 K φ : Submodule 𝕜 W) ≤
      Module.finrank 𝕜 U + #(cells \ A) :=
    calc _ ≤ Module.finrank 𝕜 (U ⊔ S : Submodule 𝕜 W) := Submodule.finrank_mono hle
      _ ≤ Module.finrank 𝕜 U + Module.finrank 𝕜 S :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ _ := Nat.add_le_add_left ((finrank_span_finset_le_card _).trans card_image_le) _
  have h2 := card_sdiff_add_card_eq_card hAc
  change _ ≤ _ + #cells
  omega

lemma gain_succ [Nonempty V] [FiniteDimensional 𝕜 W] (K : SimpleGraph V) (φ : V → W)
    (U : Submodule 𝕜 W) : Module.finrank 𝕜 (U ⊔ dif 𝕜 K φ : Submodule 𝕜 W) + 1 ≤
      Module.finrank 𝕜 U + #(univ.image (cell 𝕜 K φ U)) := by
  have g1 := gain_le_cells (𝕜 := 𝕜) K φ U
  have g2 : 0 < Fintype.card K.ConnectedComponent :=
    Fintype.card_pos_iff.2 ⟨K.connectedComponentMk (Classical.arbitrary V)⟩
  omega

/-- Ordered edges with an end in `B`. -/
lemma touch_card {v : ℕ} (hv : ∀ x, #{y | O.Adj x y} = v) (B : Finset V) :
    #{e : V × V | O.Adj e.1 e.2 ∧ (e.1 ∈ B ∨ e.2 ∈ B)} ≤ 2 * (#B * v) := by
  have := bad_card (O := fun _ => O) (lab := (id : V → V)) 0 v 1 hv (fun z => by
    refine card_le_one.2 fun x hx y hy => ?_
    simp only [mem_filter, mem_univ, true_and, id] at hx hy; rw [hx, hy]) B
  simpa using this

/-- **One orbit.** `b` and `b'` are the sizes of the components before and after. -/
theorem orbit_step {S : Set (Equiv.Perm V)} (hK : Inv S K) (hO : Inv S O)
    (edge : ∀ x y x' y', O.Adj x y → O.Adj x' y' →
      ∃ σ ∈ S, (σ x = x' ∧ σ y = y') ∨ (σ x = y' ∧ σ y = x'))
    [FiniteDimensional 𝕜 W] {v b b' : ℕ} (hv : ∀ x, #{y | O.Adj x y} = v) (hb0 : 0 < b) (hv0 : 0 < v)
    (hb : ∀ X, Closed K X → X.Nonempty → b ≤ #X)
    (hb' : ∀ x, #{y | (K ⊔ O).Reachable x y} = b')
    (hU : ∀ x y, K.Reachable x y → φ x - φ y ∈ U) (B : Finset V)
    (hB : ∀ x y, O.Adj x y → φ x - φ y ∉ U → x ∈ B ∨ y ∈ B) :
    (Module.finrank 𝕜 (U ⊔ dif 𝕜 (K ⊔ O) φ : Submodule 𝕜 W) : ℝ) ≤ Module.finrank 𝕜 U +
      2 * #B * (1 / b - 1 / b') := by
  set K' := K ⊔ O with hK'
  let cells : Finset (Finset V) := univ.image (cell 𝕜 K' φ U)
  have sub : ∀ x, cell 𝕜 K' φ U x ⊆ ({y | K'.Reachable x y} : Finset V) := fun x y hy => by
    simpa using (mem_cell.1 hy).1
  have clK : ∀ x, Closed K (cell 𝕜 K' φ U x) := by
    intro x y hy z hyz
    obtain ⟨h1, h2⟩ := mem_cell.1 hy
    refine mem_cell.2 ⟨h1.trans (SimpleGraph.Adj.reachable (Or.inl hyz)), ?_⟩
    have := add_mem h2 (hU y z hyz.reachable)
    simpa using this
  by_cases hne : Nonempty V
  swap
  · have h0 := gain_le_cells (𝕜 := 𝕜) K' φ U
    have : B = ∅ := by ext x; exact absurd ⟨x⟩ hne
    have c0 : #(univ.image (cell 𝕜 K' φ U)) = 0 := by
      rw [card_eq_zero]; ext X; simp; exact fun x => absurd ⟨x⟩ hne
    rw [this]; simp only [card_empty, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact_mod_cast (by omega : _ ≤ _)
  obtain ⟨x₀⟩ := hne
  have hbb' : b ≤ b' := by
    rw [← hb' x₀]
    exact (hb _ (clK x₀) ⟨x₀, self_mem_cell x₀⟩).trans (card_le_card (sub x₀))
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hbR' : (0 : ℝ) < b' := by exact_mod_cast hb0.trans_le hbb'
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv0
  have hδ : (0 : ℝ) ≤ 1 / b - 1 / b' := sub_nonneg.2
    (one_div_le_one_div_of_le hbR (by exact_mod_cast hbb'))
  have each : ∀ X ∈ cells, (1 : ℝ) - #X / b' ≤ bd O X / (2 * v) * (1 / b - 1 / b') := by
    intro X hX
    obtain ⟨x, -, rfl⟩ := mem_image.1 hX
    have h1 := hb _ (clK x) ⟨x, self_mem_cell x⟩
    by_cases hc : Closed O (cell 𝕜 K' φ U x)
    · have : cell 𝕜 K' φ U x = ({y | K'.Reachable x y} : Finset V) := by
        refine Subset.antisymm (sub x) fun y hy => ?_
        refine closed_reach (K := K') ?_ (self_mem_cell x) (by simpa using hy)
        exact fun u hu w huw => huw.elim (clK x u hu w) (hc u hu w)
      rw [this, hb' x, div_self hbR'.ne', sub_self]
      positivity
    · have h2 := cut_large hK hO edge v b hv hb (clK x) hc
      have h3 : (2 * b * v : ℝ) ≤ bd O (cell 𝕜 K' φ U x) := by exact_mod_cast h2
      have h4 : (b : ℝ) ≤ bd O (cell 𝕜 K' φ U x) / (2 * v) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc (1 : ℝ) - #(cell 𝕜 K' φ U x) / b' ≤ 1 - b / b' := by gcongr
        _ = b * (1 / b - 1 / b') := by field_simp
        _ ≤ _ := by gcongr
  have tot : ∑ X ∈ cells, #X = Fintype.card V := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := cell 𝕜 K' φ U) (t := cells)
      fun x _ => mem_coe.2 (mem_image_of_mem _ (mem_univ x))]
    refine sum_congr rfl fun X hX => ?_
    obtain ⟨x, -, rfl⟩ := mem_image.1 hX
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact cell_eq_iff.symm
  have bdsum : ∑ X ∈ cells, bd O X ≤ 4 * (#B * v) := by
    have : ∑ X ∈ cells, bd O X ≤
        ∑ e : V × V, if O.Adj e.1 e.2 ∧ (e.1 ∈ B ∨ e.2 ∈ B) then 2 else 0 := by
      simp only [bd_sum]
      rw [sum_comm]
      refine sum_le_sum fun e _ => ?_
      by_cases hadj : O.Adj e.1 e.2
      swap
      · simp [hadj]
      rw [← card_filter]
      have hs : ({X ∈ cells | O.Adj e.1 e.2 ∧ ¬(e.1 ∈ X ↔ e.2 ∈ X)} : Finset (Finset V)) ⊆
          {cell 𝕜 K' φ U e.1, cell 𝕜 K' φ U e.2} := by
        intro X hX
        obtain ⟨h1, -, h2⟩ := mem_filter.1 hX
        obtain ⟨x, -, rfl⟩ := mem_image.1 h1
        have : e.1 ∈ cell 𝕜 K' φ U x ∨ e.2 ∈ cell 𝕜 K' φ U x := by tauto
        rcases this with h | h <;> rw [← cell_eq h] <;> simp
      by_cases hbad : e.1 ∈ B ∨ e.2 ∈ B
      · simpa [hadj, hbad] using (card_le_card hs).trans card_le_two
      · rw [card_eq_zero.2]
        · exact Nat.zero_le _
        rw [filter_eq_empty_iff]
        rintro X hX ⟨-, h2⟩
        obtain ⟨x, -, rfl⟩ := mem_image.1 hX
        have h3 : φ e.1 - φ e.2 ∈ U := by
          by_contra h; exact hbad (hB _ _ hadj h)
        have h4 : e.2 ∈ cell 𝕜 K' φ U e.1 :=
          mem_cell.2 ⟨SimpleGraph.Adj.reachable (Or.inr hadj), h3⟩
        have h5 := cell_eq h4
        apply h2
        rw [← cell_eq_iff, ← cell_eq_iff, h5]
    refine this.trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    have := touch_card hv B
    omega
  obtain ⟨c, g1, g2⟩ : ∃ c : ℕ, Module.finrank 𝕜 (U ⊔ dif 𝕜 K' φ : Submodule 𝕜 W) + c ≤
      Module.finrank 𝕜 U + #cells ∧ c * b' = Fintype.card V :=
    ⟨_, gain_le_cells K' φ U, card_cells K' (b := b') (fun x => by convert hb' x)⟩
  have g1' : (Module.finrank 𝕜 (U ⊔ dif 𝕜 K' φ : Submodule 𝕜 W) : ℝ) + c ≤
      Module.finrank 𝕜 U + #cells := by exact_mod_cast g1
  have g2' : (c : ℝ) * b' = Fintype.card V := by exact_mod_cast g2
  have g3 : ∑ X ∈ cells, ((1 : ℝ) - #X / b') = #cells - c := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div, ← Nat.cast_sum, tot, ← g2',
      mul_div_cancel_right₀ _ hbR'.ne']
  have g4 := sum_le_sum each
  rw [g3, ← sum_mul, ← sum_div, ← Nat.cast_sum] at g4
  have g5 : ((∑ X ∈ cells, bd O X : ℕ) : ℝ) / (2 * v) ≤ 2 * #B := by
    rw [div_le_iff₀ (by positivity)]
    have : ((∑ X ∈ cells, bd O X : ℕ) : ℝ) ≤ 4 * (#B * v) := by exact_mod_cast bdsum
    linarith
  have g6 := mul_le_mul_of_nonneg_right g5 hδ
  linarith

/-- All components of an invariant graph have the same size. -/
lemma comp_card {S : Set (Equiv.Perm V)} (hK : Inv S K) (trans : ∀ x y, ∃ σ ∈ S, σ x = y) (x y : V) :
    #{z | K.Reachable x z} = #{z | K.Reachable y z} := by
  obtain ⟨σ, hσ, rfl⟩ := trans x y
  refine card_bij (fun z _ => σ z) ?_ (fun _ _ _ _ h => σ.injective h) ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact (inv_reach hK hσ).2 hz
  · intro z hz
    refine ⟨σ.symm z, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    refine (inv_reach hK hσ).1 ?_
    rwa [Equiv.apply_symm_apply]

/-- **All orbits together.** -/
theorem rank_gain [Nonempty V] [FiniteDimensional 𝕜 W] {G H : SimpleGraph V} (hG : G.Connected)
    (trans : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y) (φ : V → W) (B : Finset V) (m : ℕ) :
    ∀ (K : SimpleGraph V) (b : ℕ) (U : Submodule 𝕜 W), Inv (Sym' G H) K →
      (∀ x, #{y | K.Reachable x y} = b) → Fintype.card V ≤ b + m →
      (∀ x y, K.Reachable x y → φ x - φ y ∈ U) →
      (∀ x y, G.Adj x y → φ x - φ y ∉ U → x ∈ B ∨ y ∈ B) →
      (Module.finrank 𝕜 (U ⊔ dif 𝕜 G φ : Submodule 𝕜 W) : ℝ) ≤ Module.finrank 𝕜 U +
        2 * #B * (1 / b - 1 / Fintype.card V) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro K b U hK hb hm hU hB
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hb0 : 0 < b := by rw [← hb x₀]; exact card_pos.2 ⟨x₀, by simp⟩
  have hbX : ∀ X, Closed K X → X.Nonempty → b ≤ #X := by
    rintro X hX ⟨x, hx⟩
    rw [← hb x]
    exact card_le_card fun y hy => closed_reach hX hx (by simpa using hy)
  by_cases hc : ∀ x y, G.Adj x y → K.Reachable x y
  · have all : ∀ x y, K.Reachable x y := by
      intro x y
      obtain ⟨p⟩ := hG.preconnected x y
      induction p with
      | nil => exact .rfl
      | cons e _ ih => exact (hc _ _ e).trans ih
    have hbn : b = Fintype.card V := by rw [← hb x₀, ← card_univ]; congr 1; ext y; simp [all]
    have : U ⊔ dif 𝕜 G φ = U := by
      rw [sup_eq_left, dif, span_le]
      rintro _ ⟨x, y, -, rfl⟩
      exact hU x y (all x y)
    rw [this, hbn]; simp
  push Not at hc
  obtain ⟨a, c, hac, hnr⟩ := hc
  set N := orbG G H a c hac.ne with hN
  have hNinv : Inv (Sym' G H) N := orbG_inv _
  have hNab : N.Adj a c := ⟨Equiv.refl V, ⟨by simp, by simp⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hNG : N ≤ G := by
    rintro x y ⟨σ, hσ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hσ.1 _ _).2 hac
    · exact ((hσ.1 _ _).2 hac).symm
  have hdeg : ∀ x, #{y | N.Adj x y} = #{y | N.Adj a y} := by
    intro x
    obtain ⟨σ, hσ, rfl⟩ := trans a x
    symm
    refine card_bij (fun y _ => σ y) ?_ (fun _ _ _ _ h => σ.injective h) ?_
    · intro y hy; simpa [hNinv σ hσ] using hy
    · intro y hy
      refine ⟨σ.symm y, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      rw [← hNinv σ hσ]; simpa using hy
  have hpos : 0 < #{y | N.Adj a y} := card_pos.2 ⟨c, by simpa using hNab⟩
  have hKN : Inv (Sym' G H) (K ⊔ N) := by
    intro σ hσ x y
    rw [SimpleGraph.sup_adj, SimpleGraph.sup_adj, hK σ hσ, hNinv σ hσ]
  set b' := #{y | (K ⊔ N).Reachable a y} with hb'
  have hb'' : ∀ x, #{y | (K ⊔ N).Reachable x y} = b' := fun x => by
    convert comp_card hKN trans x a
  have hlt : b < b' := by
    rw [← hb a]
    refine card_lt_card ⟨fun y hy => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact hy.mono le_sup_left
    · have h1 : c ∈ ({y | (K ⊔ N).Reachable a y} : Finset V) := by
        simp only [mem_filter, mem_univ, true_and]
        exact SimpleGraph.Adj.reachable (Or.inr hNab)
      exact hnr (by simpa using h h1)
  have hb'n : b' ≤ Fintype.card V := card_le_univ _
  have s1 := orbit_step (𝕜 := 𝕜) hK hNinv (orbG_edge _) hdeg hb0 hpos hbX hb'' hU B
    fun x y h => hB x y (hNG h)
  have s2 := ih (m - 1) (by omega) (K ⊔ N) b' (U ⊔ dif 𝕜 (K ⊔ N) φ) hKN (fun x => by convert hb'' x) (by omega)
    (fun x y h => Submodule.mem_sup_right (dif_mem h))
    fun x y h h' => hB x y h fun h'' => h' (Submodule.mem_sup_left h'')
  have s3 : Module.finrank 𝕜 (U ⊔ dif 𝕜 G φ : Submodule 𝕜 W) ≤
      Module.finrank 𝕜 (U ⊔ dif 𝕜 (K ⊔ N) φ ⊔ dif 𝕜 G φ : Submodule 𝕜 W) :=
    Submodule.finrank_mono (sup_le_sup_right le_sup_left _)
  have s3' : (Module.finrank 𝕜 (U ⊔ dif 𝕜 G φ : Submodule 𝕜 W) : ℝ) ≤
      Module.finrank 𝕜 (U ⊔ dif 𝕜 (K ⊔ N) φ ⊔ dif 𝕜 G φ : Submodule 𝕜 W) := by exact_mod_cast s3
  have e : 2 * (#B : ℝ) * (1 / b - 1 / Fintype.card V) =
    2 * #B * (1 / b - 1 / b') + 2 * #B * (1 / b' - 1 / Fintype.card V) := by ring
  linarith

end CB
