import UniformPaths.Join
import UniformPaths.Examples
import UniformPaths.Bounds

/-!
# Cayley graphs with one rich normal part

Let `N` be a normal subgroup of `Γ` and let `H` be a graph on `N` that is a good expander and far
from bipartite. If a graph on `Γ` contains a copy of `H` on every coset `g N`, and joins `g` to
`g s` for all `s` in a generating set, then it has a Hamilton cycle when the degree of `H` is at
least a power of `log |Γ|`. Nothing else is needed of the generating set.

The path theorem for expanders is a hypothesis, `PathCover a`.
-/

open Finset Classical

namespace UniformPaths

/-- At least `γ d |S|` edges leave every set `S` of at most two thirds of the vertices. -/
def Expands {W : Type*} [Fintype W] (H : SimpleGraph W) (d : ℕ) (γ : ℝ) : Prop :=
  ∀ S : Finset W, 3 * #S ≤ 2 * Fintype.card W →
    γ * d * #S ≤ edgeSum H (fun x y => if x ∈ S ∧ y ∉ S then 1 else 0)

/-- Every division into two sets leaves a share `ε` of the edges inside the two sets. -/
def FarFromBipartite {W : Type*} [Fintype W] (H : SimpleGraph W) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Finset W, ε * (Fintype.card W * d) ≤
    edgeSum H (fun x y => if (x ∈ S ↔ y ∈ S) then 1 else 0)

section share

variable {W ι : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {c : W → W → ι}
  {k D : ℕ} {r : ℝ}

lemma expands_of_share (hc : Coherent H c) (hr : Share H c r) (hr1 : 1 ≤ r) (hH : H.Connected)
    (hk : H.IsRegularOfDegree k) (hk0 : 0 < k) (hD : ∀ x y, H.dist x y ≤ D) (hD1 : 1 ≤ D) :
    Expands H k (1 / (3 * (r * D))) := by
  intro T hT
  have hn := hH.nonempty
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have h1 := expansion hc hr hr0 hH hk hk0 hD T
  set X := edgeSum H (fun x y => if x ∈ T ∧ y ∉ T then (1 : ℝ) else 0)
  have h2 : (Fintype.card W : ℝ) ≤ 3 * #Tᶜ := by
    have := card_add_card_compl T
    exact_mod_cast (by omega : Fintype.card W ≤ 3 * #Tᶜ)
  have hnpos : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have h3 : (k : ℝ) * #T * Fintype.card W ≤ (3 * (r * D) * X) * Fintype.card W := by
    calc (k : ℝ) * #T * Fintype.card W ≤ k * #T * (3 * #Tᶜ) := by gcongr
      _ = 3 * (k * #T * #Tᶜ) := by ring
      _ ≤ 3 * (r * D * Fintype.card W * X) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = _ := by ring
  have h4 := le_of_mul_le_mul_right h3 hnpos
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

lemma far_of_share (hc : Coherent H c) (hr : Share H c r) (hr1 : 1 ≤ r) (hH : H.Connected)
    (hk : H.IsRegularOfDegree k) (hk0 : 0 < k) (hD : ∀ x y, H.dist x y ≤ D)
    (hb : ¬ H.IsBipartite) : FarFromBipartite H k (1 / (r * (2 * D + 1))) := by
  intro T
  have h1 := far_from_bipartite hc hr (zero_le_one.trans hr1) hH hk hk0 hD hb T
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end share

/-- **Assumption** (Bradač and Janzer, arXiv 2605.15043, a special case of Theorem 6.5). In a
regular expander far from bipartite, a few given pairs of vertices, all distinct, can be joined by
disjoint paths that together contain every vertex, if the degree is large enough. -/
def PathCover (a : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (d : ℕ)
    (γ ε : ℝ) (ι : Type) [Fintype ι] [Nonempty ι] (s e : ι → W), H.IsRegularOfDegree d →
    0 < γ → γ ≤ 1 → 0 < ε → ε ≤ 1 → Expands H d γ → FarFromBipartite H d ε →
    Function.Injective s → Function.Injective e → (∀ i j, s i ≠ e j) →
    C * (Fintype.card ι * Real.log (Fintype.card W) / (γ * ε)) ^ a ≤ d →
    ∃ P : ι → List W, Covers H s e P

section group

variable {Γ : Type} [Group Γ] [Fintype Γ] (N : Subgroup Γ)

/-- A few elements of `S` outside `N` generate the whole group together with `N`. -/
lemma few_generators (S : Set Γ) (hS : Subgroup.closure S = ⊤) :
    ∃ T : Finset Γ, (∀ s ∈ T, s ∈ S ∧ s ∉ N) ∧ N ⊔ Subgroup.closure (T : Set Γ) = ⊤ ∧
      2 ^ #T ≤ Fintype.card Γ := by
  have key : ∀ m, ∃ T : Finset Γ, (∀ s ∈ T, s ∈ S ∧ s ∉ N) ∧
      2 ^ #T ≤ Nat.card (N ⊔ Subgroup.closure (T : Set Γ) : Subgroup Γ) ∧
      (N ⊔ Subgroup.closure (T : Set Γ) = ⊤ ∨ m ≤ #T) := by
    intro m
    induction m with
    | zero => exact ⟨∅, by simp, by simp [Nat.one_le_iff_ne_zero], Or.inr (Nat.zero_le _)⟩
    | succ m ih =>
      obtain ⟨T, h1, h2, h3⟩ := ih
      by_cases ht : N ⊔ Subgroup.closure (T : Set Γ) = ⊤
      · exact ⟨T, h1, h2, Or.inl ht⟩
      obtain ⟨s, hs, hsK⟩ : ∃ s ∈ S, s ∉ N ⊔ Subgroup.closure (T : Set Γ) := by
        by_contra hcon
        push Not at hcon
        exact ht (top_le_iff.1 (hS ▸ (Subgroup.closure_le _).2 hcon))
      have hsT : s ∉ T := fun h =>
        hsK (Subgroup.mem_sup_right (Subgroup.subset_closure (by exact_mod_cast h)))
      set K := N ⊔ Subgroup.closure (T : Set Γ) with hK
      set K' := N ⊔ Subgroup.closure ((insert s T : Finset Γ) : Set Γ) with hK'
      have hle : K ≤ K' := sup_le_sup_left (Subgroup.closure_mono (by simp)) _
      have hsK' : s ∈ K' := Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
      have hlt : K < K' := lt_of_le_of_ne hle fun h => hsK (h ▸ hsK')
      refine ⟨insert s T, ?_, ?_, Or.inr ?_⟩
      · intro u hu
        rcases mem_insert.1 hu with rfl | hu
        · exact ⟨hs, fun h => hsK (Subgroup.mem_sup_left h)⟩
        · exact h1 u hu
      · obtain ⟨q, hq⟩ := Subgroup.card_dvd_of_le hle
        have hlt' : Nat.card K < Nat.card K' := by
          refine lt_of_le_of_ne (Subgroup.card_le_of_le hle) fun h => ?_
          exact hlt.ne (Subgroup.eq_of_le_of_card_ge hle h.ge)
        have hq2 : 2 ≤ q := by
          by_contra hq1
          push Not at hq1
          interval_cases q <;> omega
        rw [card_insert_of_notMem hsT, pow_succ, hq]
        exact Nat.mul_le_mul h2 hq2
      · rw [card_insert_of_notMem hsT]
        rcases h3 with h3 | h3
        · exact absurd h3 ht
        · omega
  obtain ⟨T, h1, h2, h3⟩ := key (Fintype.card Γ)
  have h4 : 2 ^ #T ≤ Fintype.card Γ := by
    refine h2.trans ?_
    rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_le_card_group _
  refine ⟨T, h1, ?_, h4⟩
  rcases h3 with h3 | h3
  · exact h3
  · have := (Nat.lt_two_pow_self (n := #T)); omega

/-- The steps between cosets. -/
def stepRel [N.Normal] (T : Finset Γ) (u v : Γ ⧸ N) : Prop :=
  ∃ s ∈ T, v = u * (s : Γ ⧸ N) ∨ u = v * (s : Γ ⧸ N)

lemma stepRel_conn [N.Normal] (T : Finset Γ) (hT : N ⊔ Subgroup.closure (T : Set Γ) = ⊤)
    (X : Finset (Γ ⧸ N)) (q₀ : Γ ⧸ N) (h0 : q₀ ∈ X) (hX : X ≠ univ) :
    ∃ u ∈ X, ∃ v, v ∉ X ∧ stepRel N T u v := by
  by_contra hcon
  push Not at hcon
  let K : Subgroup Γ :=
    { carrier := {g | ∀ u ∈ X, u * (g : Γ ⧸ N) ∈ X}
      one_mem' := by intro u hu; simpa using hu
      mul_mem' := by
        intro g h hg hh u hu
        have := hh _ (hg u hu)
        rwa [mul_assoc, ← QuotientGroup.mk_mul] at this
      inv_mem' := by
        intro g hg u hu
        have hsurj : X.image (fun u => u * (g : Γ ⧸ N)) = X :=
          eq_of_subset_of_card_le (image_subset_iff.2 hg)
            (by rw [card_image_of_injective _ (mul_left_injective _)])
        rw [← hsurj, mem_image] at hu
        obtain ⟨w, hw, rfl⟩ := hu
        simpa using hw }
  have hK : N ⊔ Subgroup.closure (T : Set Γ) ≤ K := by
    refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
    · intro g hg u hu
      rw [(QuotientGroup.eq_one_iff g).2 hg, mul_one]; exact hu
    · intro s hs u hu
      by_contra h
      exact hcon u hu _ h ⟨s, by exact_mod_cast hs, Or.inl rfl⟩
  apply hX
  rw [eq_univ_iff_forall]
  intro q
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (s := N) (q₀⁻¹ * q)
  have : g ∈ K := hK (hT ▸ Subgroup.mem_top g)
  have := this q₀ h0
  rw [hg] at this
  simpa using this

lemma stepRel_card [N.Normal] (T : Finset Γ) (u : Γ ⧸ N) :
    #{v | stepRel N T u v} ≤ 2 * #T := by
  have : ({v | stepRel N T u v} : Finset (Γ ⧸ N)) ⊆
      T.image (fun s : Γ => u * (s : Γ ⧸ N)) ∪ T.image (fun s : Γ => u * (s : Γ ⧸ N)⁻¹) := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    obtain ⟨s, hs, rfl | rfl⟩ := hv
    · exact mem_union_left _ (mem_image_of_mem _ hs)
    · exact mem_union_right _ (mem_image.2 ⟨s, hs, by simp⟩)
  calc _ ≤ _ := card_le_card this
    _ ≤ _ := card_union_le _ _
    _ ≤ #T + #T := add_le_add card_image_le card_image_le
    _ = _ := by ring

lemma count_range {Q : Type*} (f : ℕ → Q) (q : Q) (n : ℕ) :
    #{j ∈ range n | f j = q} = ((List.range n).map f).count q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, ← ih, range_add_one, filter_insert]
    by_cases h : f n = q
    · simp [h]
    · simp [h]

/-- The part of the argument without analysis. -/
lemma normal_join [N.Normal] (G : SimpleGraph Γ) (H : SimpleGraph N) (S : Set Γ)
    (hS : ∀ g, ∀ s ∈ S, s ≠ 1 → G.Adj g (g * s)) (hgen : Subgroup.closure S = ⊤)
    (hH : ∀ (g : Γ) (m n : N), H.Adj m n → G.Adj (g * m) (g * n)) (hedge : ∃ m n, H.Adj m n)
    (h3 : 3 ≤ Fintype.card N)
    (big : ∀ t : ℕ, 2 ^ t ≤ Fintype.card Γ → 4 * (1 + 2 * t) < Fintype.card N)
    (paths : ∀ (ι : Type) [Fintype ι] [Nonempty ι] (s e : ι → N), Function.Injective s →
      Function.Injective e → (∀ i j, s i ≠ e j) →
      (∃ t : ℕ, 2 ^ t ≤ Fintype.card Γ ∧ Fintype.card ι ≤ 1 + 2 * t) →
      ∃ P : ι → List N, Covers H s e P) : G.IsHamiltonian := by
  have h3' : 3 ≤ Fintype.card Γ := h3.trans (Fintype.card_subtype_le _)
  obtain ⟨T, hT1, hT2, hT3⟩ := few_generators N S hgen
  let q₀ : Γ ⧸ N := 1
  obtain ⟨W, ch, hh, hl, hmem, hcount⟩ := tour (stepRel N T)
    (fun u v ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩) q₀ (fun X h0 hX => stepRel_conn N T hT2 X q₀ h0 hX)
  let B : ℕ → Γ ⧸ N := fun j => W.getD j q₀
  have hWB : (List.range W.length).map B = W := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [B, h2]
  have hne : W ≠ [] := by rintro rfl; simp at hh
  obtain ⟨L, hL⟩ : ∃ L, W.length = L + 1 :=
    ⟨W.length - 1, by have := List.length_pos_iff.2 hne; omega⟩
  have hc : ∀ q, #{j ∈ range (L + 1) | B j = q} ≤ 1 + 2 * #T := by
    intro q
    have e1 : #{j ∈ range (L + 1) | B j = q} = ((List.range (L + 1)).map B).count q := by
      convert count_range B q (L + 1)
    have e2 : W.count q ≤ 1 + #{v | stepRel N T q v} := by convert hcount q
    rw [e1, ← hL, hWB]
    exact e2.trans (by have := stepRel_card N T q; omega)
  have hB0 : B 0 = q₀ := by
    have : W.head hne = q₀ := by rw [List.head?_eq_some_head hne] at hh; simpa using hh
    simp only [B, List.getD_eq_getElem?_getD]
    rw [← List.head?_eq_getElem?, hh]; rfl
  have hBL : B L = q₀ := by
    simp only [B, List.getD_eq_getElem?_getD]
    rw [List.getLast?_eq_getElem?, hL] at hl
    simp only [Nat.add_sub_cancel] at hl
    rw [hl]; rfl
  have hstep : ∀ j, j < L → stepRel N T (B j) (B (j + 1)) := by
    intro j hj
    rw [List.isChain_iff_getElem] at ch
    have := ch j (by omega)
    simpa [B, hL, hj, Nat.lt_succ_of_lt hj] using this
  have hcov : ∀ q, ∃ j, j < L + 1 ∧ B j = q := by
    intro q
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem (hmem q)
    exact ⟨j, by omega, by simp [B, hj, e]⟩
  let o : Γ ⧸ N → Γ := fun q => q.out
  have ho : ∀ q, (o q : Γ ⧸ N) = q := fun q => QuotientGroup.out_eq' q
  have hon : ∀ q (n : N), ((o q * n : Γ) : Γ ⧸ N) = q := by
    intro q n
    rw [QuotientGroup.mk_mul, ho, (QuotientGroup.eq_one_iff (n : Γ)).2 n.2, mul_one]
  have hback : ∀ (q : Γ ⧸ N) (v : Γ), (v : Γ ⧸ N) = q → (o q)⁻¹ * v ∈ N := by
    intro q v hv
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ho, hv]; simp
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · -- one piece
    obtain ⟨m, n, hmn⟩ := hedge
    obtain ⟨P, hP⟩ := paths Unit (fun _ => m) (fun _ => n) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => hmn.ne) ⟨0, by rw [pow_zero]; omega, by simp⟩
    have hall : ∀ v : Γ, (v : Γ ⧸ N) = q₀ := by
      intro v
      obtain ⟨j, hj, e⟩ := hcov v
      obtain rfl : j = 0 := by omega
      rw [← e, hB0]
    have hinj : Function.Injective (fun n : N => o q₀ * (n : Γ)) := fun a b h =>
      Subtype.ext (mul_left_cancel h)
    refine ham_of_list ((P ()).map fun n : N => o q₀ * (n : Γ)) ?_ ((hP.nodup ()).map hinj) ?_
      (a := o q₀ * m) (b := o q₀ * n) ?_ ?_ (hH _ _ _ hmn.symm) h3'
    · rw [List.isChain_map]
      exact (hP.chain ()).imp fun a b h => hH _ _ _ h
    · intro v
      obtain ⟨⟨⟩, hi⟩ := hP.cover ⟨(o q₀)⁻¹ * v, hback _ _ (hall v)⟩
      exact List.mem_map.2 ⟨_, hi, by simp⟩
    · rw [List.head?_map, hP.head]; rfl
    · rw [List.getLast?_map, hP.last]; rfl
  -- connectors
  have fam : ∀ j, ∃ f g : N → Γ, j < L → Function.Injective f ∧ Function.Injective g ∧
      (∀ n, (f n : Γ ⧸ N) = B j) ∧ (∀ n, (g n : Γ ⧸ N) = B (j + 1)) ∧ ∀ n, G.Adj (f n) (g n) := by
    intro j
    by_cases hj : j < L
    swap
    · exact ⟨fun n => n, fun n => n, fun h => absurd h hj⟩
    obtain ⟨s, hs, e | e⟩ := hstep j hj
    · have hs1 : s ≠ 1 := fun h => (hT1 s hs).2 (h ▸ N.one_mem)
      refine ⟨fun n => o (B j) * n, fun n => o (B j) * n * s, fun _ =>
        ⟨fun a b h => Subtype.ext (mul_left_cancel h),
         fun a b h => Subtype.ext (mul_left_cancel (mul_right_cancel h)), hon _, fun n => ?_,
         fun n => hS _ s (hT1 s hs).1 hs1⟩⟩
      rw [QuotientGroup.mk_mul, hon, e]
    · have hs1 : s ≠ 1 := fun h => (hT1 s hs).2 (h ▸ N.one_mem)
      refine ⟨fun n => o (B (j + 1)) * n * s, fun n => o (B (j + 1)) * n, fun _ =>
        ⟨fun a b h => Subtype.ext (mul_left_cancel (mul_right_cancel h)),
         fun a b h => Subtype.ext (mul_left_cancel h), fun n => ?_, hon _,
         fun n => (hS _ s (hT1 s hs).1 hs1).symm⟩⟩
      rw [QuotientGroup.mk_mul, hon, e]
  choose f g hfg using fam
  obtain ⟨x, y, h1, h2, h2', h4⟩ := connectors (G := G) (fun v : Γ => (v : Γ ⧸ N)) B L
    (1 + 2 * #T) (fun q => by convert hc q) f g (fun j hj => (hfg j hj).1) (fun j hj => (hfg j hj).2.1)
    (fun j hj => (hfg j hj).2.2.1) (fun j hj => (hfg j hj).2.2.2.1)
    (fun j hj => (hfg j hj).2.2.2.2) (big _ hT3)
  -- the vertex where the tour enters at step `j`
  let pr : ℕ → ℕ := fun j => if j = 0 then L - 1 else j - 1
  have pr_lt : ∀ j, j < L → pr j < L := by intro j hj; simp only [pr]; split_ifs <;> omega
  have pr_inj : ∀ i j, i < L → j < L → pr i = pr j → i = j := by
    intro i j hi hj h; simp only [pr] at h; split_ifs at h <;> omega
  have pr_B : ∀ j, j < L → B (pr j + 1) = B j := by
    intro j hj
    simp only [pr]; split_ifs with h
    · subst h; rw [Nat.sub_add_cancel hLpos, hBL, hB0]
    · rw [Nat.sub_add_cancel (by omega)]
  have sB : ∀ j, j < L → ((y (pr j) : Γ) : Γ ⧸ N) = B j := fun j hj => by
    rw [(h1 _ (pr_lt j hj)).2.1, pr_B j hj]
  have hq : ∀ q : Γ ⧸ N, ∃ P : {j : Fin L // B j = q} → List N,
      Covers H (fun j => ⟨(o q)⁻¹ * y (pr j.1), hback _ _ ((sB _ j.1.2).trans j.2)⟩)
        (fun j => ⟨(o q)⁻¹ * x j.1, hback _ _ ((h1 _ j.1.2).1.trans j.2)⟩) P := by
    intro q
    have : Nonempty {j : Fin L // B j = q} := by
      obtain ⟨j, hj, e⟩ := hcov q
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact ⟨⟨⟨j, hj⟩, e⟩⟩
      · exact ⟨⟨⟨0, hLpos⟩, by rw [← e, hBL]; exact hB0⟩⟩
    refine paths _ _ _ ?_ ?_ ?_ ⟨#T, hT3, ?_⟩
    · intro i j h
      have := mul_left_cancel (congrArg Subtype.val h)
      exact Subtype.ext (Fin.ext (pr_inj _ _ i.1.2 j.1.2
        (h2' _ _ (pr_lt _ i.1.2) (pr_lt _ j.1.2) this)))
    · intro i j h
      have := mul_left_cancel (congrArg Subtype.val h)
      exact Subtype.ext (Fin.ext (h2 _ _ i.1.2 j.1.2 this))
    · intro i j h
      have := mul_left_cancel (congrArg Subtype.val h)
      exact h4 _ _ j.1.2 (pr_lt _ i.1.2) this.symm
    · refine le_trans ?_ (hc q)
      rw [← card_univ]
      refine card_le_card_of_injOn (fun j => (j.1 : ℕ)) ?_ ?_
      · intro j _
        simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
        exact ⟨by have := j.1.2; omega, j.2⟩
      · intro i _ j _ h; exact Subtype.ext (Fin.ext h)
  choose P hP using hq
  let PP : ℕ → List Γ := fun j =>
    if h : j < L then (P (B j) ⟨⟨j, h⟩, rfl⟩).map fun n : N => o (B j) * (n : Γ) else []
  have hPP : ∀ j (h : j < L), PP j =
      (P (B j) ⟨⟨j, h⟩, rfl⟩).map fun n : N => o (B j) * (n : Γ) := fun j h => dite_eq_left h
  have hmemP : ∀ j (h : j < L) v, v ∈ PP j → ∃ (q : Γ ⧸ N) (e : B j = q) (n : N),
      n ∈ P q ⟨⟨j, h⟩, e⟩ ∧ o q * n = v := by
    intro j h v hv
    rw [hPP j h, List.mem_map] at hv
    obtain ⟨n, hn, e⟩ := hv
    exact ⟨B j, rfl, n, hn, e⟩
  refine join (G := G) L hLpos (fun j => y (pr j)) x PP h3' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [hPP j hj, List.isChain_map]
    exact ((hP _).chain _).imp fun a b h => hH _ _ _ h
  · intro j hj
    rw [hPP j hj, List.head?_map, (hP _).head]; simp
  · intro j hj
    rw [hPP j hj, List.getLast?_map, (hP _).last]; simp
  · intro j hj
    rw [hPP j hj]
    exact ((hP _).nodup _).map fun a b h => Subtype.ext (mul_left_cancel h)
  · intro i j hi hj v hv hv'
    obtain ⟨q, e, n, hn, rfl⟩ := hmemP i hi v hv
    obtain ⟨q', e', n', hn', he⟩ := hmemP j hj _ hv'
    have : q' = q := by rw [← hon q' n', he, hon]
    subst this
    have : n' = n := Subtype.ext (mul_left_cancel he)
    subst this
    have := (hP _).disj _ _ _ hn hn'
    exact congrArg (fun z => (z.1 : ℕ)) this
  · intro v
    obtain ⟨j, hj⟩ := (hP (v : Γ ⧸ N)).cover ⟨(o v)⁻¹ * v, hback _ _ rfl⟩
    obtain ⟨⟨j, hjL⟩, e⟩ := j
    refine ⟨j, hjL, ?_⟩
    rw [hPP j hjL, List.mem_map]
    have gen : ∀ q (e : B j = q) (n : N), n ∈ P q ⟨⟨j, hjL⟩, e⟩ →
        ∃ n' ∈ P (B j) ⟨⟨j, hjL⟩, rfl⟩, o (B j) * (n' : Γ) = o q * n := by
      rintro q rfl n hn; exact ⟨n, hn, rfl⟩
    obtain ⟨n', hn', e'⟩ := gen _ e _ hj
    exact ⟨n', hn', by rw [e']; simp⟩
  · intro j hj
    have : pr (j + 1) = j := by simp [pr]
    rw [this]; exact (h1 j (by omega)).2.2
  · have : pr 0 = L - 1 := by simp [pr]
    rw [this]; exact (h1 _ (by omega)).2.2

end group

end UniformPaths
