import CB.Basis
import CB.Rank

/-!
# A closed trail through all pieces, and the joining theorem

`H` is an invariant subgraph with components of size `h`, and each vertex has a label shared by at
most `g` vertices. If `12 g ≤ h`, there is a closed trail through all components of `H`, along edges
of `G` no two of which share a label. No power of `log n` is lost.
-/

open Finset Classical Submodule UniformPaths

namespace CB

variable {V X : Type*} [Fintype V] {G H : SimpleGraph V}

/-- The edges between different components of `H`, with a direction. -/
abbrev Out (G H : SimpleGraph V) := {e : V × V // G.Adj e.1 e.2 ∧ ¬ H.Reachable e.1 e.2}

/-- **The closed trail.** -/
theorem trail [Nonempty V] (hG : G.Connected) (trans : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y)
    (lab : V → X) (h g : ℕ) (hh : ∀ x, #{y | H.Reachable x y} = h)
    (hg : ∀ z, #{x | lab x = z} ≤ g) (big : 12 * g ≤ h) (q₀ : H.ConnectedComponent) :
    ∃ l : List (Out G H × Bool),
      Tr (fun e => H.connectedComponentMk e.1.1) (fun e => H.connectedComponentMk e.1.2) q₀ q₀ l ∧
      (l.map Prod.fst).Nodup ∧
      (∀ d ∈ l, ∀ d' ∈ l, Meet (fun e : Out G H => lab e.1.1) (fun e => lab e.1.2) d.1 d'.1 →
        d.1 = d'.1) ∧
      ∀ c, c = q₀ ∨ ∃ d ∈ l, src (fun e => H.connectedComponentMk e.1.1)
        (fun e => H.connectedComponentMk e.1.2) d = c := by
  let π : V → H.ConnectedComponent := H.connectedComponentMk
  have hπ : ∀ x y, π x = π y ↔ H.Reachable x y := fun x y => SimpleGraph.ConnectedComponent.eq
  let p : Out G H → H.ConnectedComponent := fun e => π e.1.1
  let q : Out G H → H.ConnectedComponent := fun e => π e.1.2
  have hdd : ∀ (i : Bool) (x y : V), (dd i (π x) - dd i (π y) : _ → ZMod 2) =
      dd i (π x) + dd i (π y) := fun i x y => by
    ext z; exact CharTwo.sub_eq_add _ _
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hh0 : 0 < h := by rw [← hh x₀]; exact card_pos.2 ⟨x₀, by simp⟩
  have hn : h ≤ Fintype.card V := by rw [← hh x₀]; exact card_le_univ _
  obtain ⟨F, hF, hspan⟩ := exists_basis3 (K := ZMod 2) (v := vv p q)
    (a := fun d : Out G H × Bool => lab d.1.1.1) (b := fun d => lab d.1.1.2) (by
    intro I Z hI ⟨e₀, he₀⟩ hZ
    by_contra hcon
    have hcon : ∀ e, vv p q e ∉ span (ZMod 2) (vv p q '' (I : Set _)) →
        lab e.1.1.1 ∈ Z ∨ lab e.1.1.2 ∈ Z := by
      intro e he
      by_contra h'
      push Not at h'
      exact hcon ⟨e, he, h'.1, h'.2⟩
    set U := span (ZMod 2) (vv p q '' (I : Set (Out G H × Bool))) with hU
    have hUr : Module.finrank (ZMod 2) U = #I := by
      have := finrank_span_eq_card (R := ZMod 2) (b := fun x : I => vv p q x) hI
      rw [Fintype.card_coe] at this
      rw [← this, hU, Set.image_eq_range]; rfl
    let B : Finset V := {x | lab x ∈ Z}
    have hBc : #B ≤ #Z * g := by
      refine (card_le_mul_card_image_of_maps_to (f := lab) (t := Z) (fun x hx => by
        simpa [B] using hx) g fun z _ => ?_).trans (by rw [mul_comm])
      refine (card_le_card ?_).trans (hg z)
      intro x hx; simp only [mem_filter] at hx ⊢; exact ⟨mem_univ _, hx.2⟩
    have hB : ∀ (i : Bool) x y, G.Adj x y → dd i (π x) - dd i (π y) ∉ U → x ∈ B ∨ y ∈ B := by
      intro i x y hxy hU'
      have hr : ¬ H.Reachable x y := by
        intro hr
        rw [(hπ x y).2 hr, sub_self] at hU'
        exact hU' U.zero_mem
      have := hcon (⟨(x, y), hxy, hr⟩, i) (by rw [vv_eq]; rw [hdd] at hU'; exact hU')
      simpa [B] using this
    have gain : ∀ (i : Bool) (U' : Submodule (ZMod 2) (H.ConnectedComponent × Bool → ZMod 2)),
        U ≤ U' → (Module.finrank (ZMod 2) (U' ⊔ dif (ZMod 2) G (fun x => dd i (π x)) :
          Submodule _ _) : ℝ) ≤ Module.finrank (ZMod 2) U' +
            2 * #B * (1 / h - 1 / Fintype.card V) := by
      intro i U' hU'
      refine rank_gain (𝕜 := ZMod 2) hG trans (fun x => dd i (π x)) B (Fintype.card V) H h U'
        (fun σ hσ => hσ.2) (fun x => by convert hh x) (by omega) ?_ ?_
      · intro x y hxy
        simp only [(hπ x y).2 hxy, sub_self]; exact U'.zero_mem
      · exact fun x y h1 h2 => hB i x y h1 fun h3 => h2 (hU' h3)
    set U₁ := U ⊔ dif (ZMod 2) G (fun x => dd false (π x)) with hU₁
    set U₂ := U₁ ⊔ dif (ZMod 2) G (fun x => dd true (π x)) with hU₂
    have g1 := gain false U le_rfl
    have g2 := gain true U₁ le_sup_left
    have hle : span (ZMod 2) (Set.range (vv p q)) ≤ U₂ := by
      rw [span_le]
      rintro _ ⟨⟨⟨⟨x, y⟩, hxy, hr⟩, i⟩, rfl⟩
      rw [vv_eq]
      change dd i (π x) + dd i (π y) ∈ U₂
      rw [← hdd]
      have := dif_mem (𝕜 := ZMod 2) (φ := fun x => (dd i (π x) : _ → ZMod 2))
        (SimpleGraph.Adj.reachable hxy)
      cases i
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right this)
      · exact Submodule.mem_sup_right this
    have hfin : Module.finrank (ZMod 2) (span (ZMod 2) (Set.range (vv p q))) ≤
        Module.finrank (ZMod 2) U₂ := Submodule.finrank_mono hle
    have hlt : Module.finrank (ZMod 2) U <
        Module.finrank (ZMod 2) (span (ZMod 2) (Set.range (vv p q))) := by
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
        (span_mono (Set.image_subset_range _ _)) fun e => ?_)
      exact he₀ (e ▸ subset_span ⟨e₀, rfl⟩)
    rw [hUr] at hlt
    set r := Module.finrank (ZMod 2) (span (ZMod 2) (Set.range (vv p q))) with hr
    obtain ⟨D, hD⟩ : ∃ D, r = #I + D := ⟨r - #I, by omega⟩
    have hD0 : 0 < D := by omega
    have hZ' : #Z ≤ 3 * D := by rw [hD] at hZ; omega
    have hBD : #B * 4 ≤ D * h := by
      calc #B * 4 ≤ (3 * D * g) * 4 := by gcongr; exact hBc.trans (Nat.mul_le_mul_right _ hZ')
        _ = D * (12 * g) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ big
    have hBD' : (#B : ℝ) * 4 ≤ D * h := by exact_mod_cast hBD
    have hfin' : (r : ℝ) ≤ Module.finrank (ZMod 2) U₂ := by exact_mod_cast hfin
    have hD' : (r : ℝ) = #I + D := by exact_mod_cast hD
    have hUr' : (Module.finrank (ZMod 2) U : ℝ) = #I := by exact_mod_cast hUr
    have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
    have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hh0.trans_le hn
    have key : (D : ℝ) ≤ 4 * #B * (1 / h - 1 / Fintype.card V) := by linarith
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD0
    have hδ : (0 : ℝ) ≤ 1 / h - 1 / Fintype.card V := sub_nonneg.2
      (one_div_le_one_div_of_le hhR (by exact_mod_cast hn))
    have : 4 * (#B : ℝ) * (1 / h - 1 / Fintype.card V) ≤ D - D * h / Fintype.card V := by
      calc _ ≤ (D * h) * (1 / h - 1 / (Fintype.card V : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hδ; linarith
        _ = _ := by field_simp
    have : 0 < D * h / (Fintype.card V : ℝ) := by positivity
    linarith)
  obtain ⟨T, t1, t2, t3⟩ := even_of_basis (a := fun e : Out G H => lab e.1.1)
    (b := fun e => lab e.1.2) F hF hspan
  obtain ⟨l, l1, l2, l3, l4⟩ := closed_trail T q₀ t2 (fun Y hY hYu => by
    apply t3 Y
    by_contra hcon
    push Not at hcon
    apply hYu
    rw [eq_univ_iff_forall]
    have step : ∀ x y, G.Adj x y → π x ∈ Y → π y ∈ Y := by
      intro x y hxy hx
      by_cases hr : H.Reachable x y
      · rwa [← (hπ x y).2 hr]
      · exact hcon ⟨(x, y), hxy, hr⟩ true hx
    obtain ⟨x, rfl⟩ := q₀.exists_rep
    intro c
    obtain ⟨y, rfl⟩ := c.exists_rep
    obtain ⟨w⟩ := hG.preconnected x y
    have : ∀ (x y : V) (w : G.Walk x y), π x ∈ Y → π y ∈ Y := by
      intro x y w
      induction w with
      | nil => exact id
      | cons e _ ih => exact fun hx => ih (step _ _ e hx)
    exact this x y w hY)
  exact ⟨l, l1, l2, fun d hd d' hd' hm => t1 _ (l3 d hd) _ (l3 d' hd') hm, l4⟩

end CB
