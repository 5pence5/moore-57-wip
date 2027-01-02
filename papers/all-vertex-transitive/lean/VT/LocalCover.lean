import VT.Local

/-!
# Many spread pairs in one part

A nearly regular part with reserved slices: pairs of ends, with few ends near every vertex, are joined by disjoint
paths that together contain the whole part. All pairs but one are joined by short paths through the slices.
-/

open Finset Classical

namespace VT

open HamExp HamJoin

variable {V : Type} [Fintype V] {Γ : SimpleGraph V} {β a δ η ε : ℝ} {X Y : Finset V}

lemma isP_of_walk {u v : V} (p : Γ.Walk u v) (hp : p.IsPath) : IsP Γ u v p.support where
  chain := p.isChain_adj_support
  head := by rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
  last := by rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
  nodup := hp.support_nodup

lemma isP_reverse {u v : V} {l : List V} (h : IsP Γ u v l) : IsP Γ v u l.reverse where
  chain := by
    rw [List.isChain_reverse]; exact h.chain.imp fun _ _ h => SimpleGraph.Adj.symm h
  head := by rw [List.head?_reverse]; exact h.last
  last := by rw [List.getLast?_reverse]; exact h.head
  nodup := List.nodup_reverse.2 h.nodup

lemma isP_snoc {u v w : V} {l : List V} (h : IsP Γ u v l) (hw : w ∉ l) (hvw : Γ.Adj v w) :
    IsP Γ u w (l ++ [w]) where
  chain := by
    refine h.chain.append (List.isChain_singleton _) fun x hx y hy => ?_
    rw [h.last] at hx
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx; subst hy; exact hvw
  head := by rw [List.head?_append, h.head]; rfl
  last := by simp
  nodup := by
    rw [List.nodup_append]
    exact ⟨h.nodup, List.nodup_singleton _, fun x hx y hy hxy => by
      simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hw hx⟩

/-- **The last path.** Its ends may lie on the same side. -/
theorem Nr.final (h : Nr Γ β a δ η X Y) (hXY : Disjoint X Y) (hβ : 0 < β) (ha : 0 < a) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1) (hη : η ≤ δ / 2 ^ 14) (h1 : 2 ^ 17 ≤ δ * a) {A : Finset V}
    (hA : ∀ v, v ∈ X ∨ v ∈ Y → (dg Γ v A : ℝ) ≤ δ / 2 ^ 15 * a) (hAX : β * #(X ∩ A) ≤ δ / 2 ^ 15 * a)
    {p D : ℕ} (hp : 8 * (Fintype.card V + 1) ^ 2 < 4 ^ p) (hD : 2 / δ ≤ D)
    (hbig : 4 * 10 ^ 34 * (p:ℝ) ^ 8 * (D:ℝ) ^ 12 ≤ a) {x0 e0 : V} (hx0 : x0 ∈ X \ A) (hxe : x0 ≠ e0)
    (he0 : e0 ∈ X \ A ∨ e0 ∈ Y \ A) (hc : #(X \ A) = #(Y \ A) + if e0 ∈ X then 1 else 0) :
    ∃ l, IsP Γ x0 e0 l ∧ ∀ v, v ∈ l ↔ v ∈ X \ A ∨ v ∈ Y \ A := by
  have hδa : δ * a ≤ a := by nlinarith
  have h1' : 131072 ≤ δ * a := by norm_num at h1; exact h1
  by_cases heX : e0 ∈ X
  swap
  · have heY : e0 ∈ Y \ A := he0.resolve_left fun h => heX (mem_sdiff.1 h).1
    simp only [heX, if_false, add_zero] at hc
    exact h.path hXY hβ ha hδ0 hδ hη (ε := δ / 2 ^ 15) (by
      apply div_le_div_of_nonneg_left hδ0.le (by norm_num) (by norm_num)) (by linarith) hA hAX hp hD hbig hx0 heY hc
  · have heY : e0 ∉ Y := fun h2 => disjoint_left.1 hXY heX h2
    have heA : e0 ∉ A := by rcases he0 with h2 | h2 <;> exact (mem_sdiff.1 h2).2
    simp only [heX, if_true] at hc
    have hβ2 : β ≤ 2 := by
      have cY := abs_le.1 h.cY
      have k1 := (abs_le.1 (h.dX x0 (mem_sdiff.1 hx0).1)).1
      have k2 : (dg Γ x0 Y : ℝ) ≤ #Y := Nat.cast_le.2 (card_filter_le _ _)
      have : η * a ≤ δ / 2 ^ 14 * a := by gcongr
      have k3 : a / 2 < #Y := by linarith
      nlinarith
    obtain ⟨b, hb, hbe⟩ : ∃ b ∈ Y \ A, Γ.Adj e0 b := by
      have k1 := (abs_le.1 (h.dX e0 heX)).1
      have k2 := hA e0 (Or.inl heX)
      have : η * a ≤ δ / 2 ^ 14 * a := by gcongr
      have k3 : (dg Γ e0 Y : ℝ) ≤ dg Γ e0 (Y \ A) + dg Γ e0 A := by
        have := (dg_mono Γ (x := e0) (show Y ⊆ Y \ A ∪ A by
          intro v hv; simp only [mem_union, mem_sdiff]; tauto)).trans (dg_union_le Γ e0 _ _)
        exact_mod_cast this
      have k4 : (0:ℝ) < dg Γ e0 (Y \ A) := by linarith
      obtain ⟨b, hb⟩ := card_pos.1 (by exact_mod_cast k4 : 0 < dg Γ e0 (Y \ A))
      exact ⟨b, (mem_filter.1 hb).1, (mem_filter.1 hb).2⟩
    have e1 : X \ insert e0 A = (X \ A).erase e0 := by
      ext v; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    have e2 : Y \ insert e0 A = Y \ A := by
      ext v; simp only [mem_sdiff, mem_insert]
      constructor
      · tauto
      · rintro ⟨h2, h3⟩; exact ⟨h2, fun h4 => h4.elim (fun h5 => heY (h5 ▸ h2)) h3⟩
    have e3 : δ / 2 ^ 14 * a = δ / 2 ^ 15 * a + δ * a / 32768 := by ring
    obtain ⟨l, hl, hlm⟩ := h.path hXY hβ ha hδ0 hδ hη (ε := δ / 2 ^ 14) le_rfl (by linarith) (A := insert e0 A)
      (fun v hv => by
        have k1 : dg Γ v (insert e0 A) ≤ dg Γ v A + 1 := by
          unfold dg; rw [filter_insert]; split_ifs
          · exact card_insert_le _ _
          · omega
        have k1' : (dg Γ v (insert e0 A) : ℝ) ≤ dg Γ v A + 1 := by exact_mod_cast k1
        have := hA v hv
        linarith)
      (by
        have k1 : #(X ∩ insert e0 A) ≤ #(X ∩ A) + 1 := by
          refine (card_le_card (t := insert e0 (X ∩ A)) ?_).trans (card_insert_le _ _)
          intro v; simp only [mem_inter, mem_insert]; tauto
        have k1' : (#(X ∩ insert e0 A) : ℝ) ≤ #(X ∩ A) + 1 := by exact_mod_cast k1
        have := mul_le_mul_of_nonneg_left k1' hβ.le
        linarith) hp hD hbig (x0 := x0) (y0 := b) (by rw [e1]; exact mem_erase.2 ⟨hxe, hx0⟩)
      (by rw [e2]; exact hb) (by
        rw [e1, e2, card_erase_of_mem (mem_sdiff.2 ⟨heX, heA⟩)]; omega)
    rw [e1, e2] at hlm
    refine ⟨l ++ [e0], isP_snoc hl ?_ hbe.symm, fun v => ?_⟩
    · rw [hlm]; rintro (h2 | h2)
      · exact (mem_erase.1 h2).1 rfl
      · exact heY (mem_sdiff.1 h2).1
    · rw [List.mem_append, hlm, List.mem_singleton, mem_erase]
      by_cases hv : v = e0
      · subst hv; simp [heX, heA]
      · simp [hv]

/-- The sign of a side. -/
def sz (b : Bool) : ℤ := if b then 1 else -1

lemma sz_ne {b b' : Bool} (h : b ≠ b') : sz b = - sz b' := by
  revert h; cases b <;> cases b' <;> simp [sz]

theorem local_cover {c : V → Bool} (hbip : ∀ x y, Γ.Adj x y → c x ≠ c y) (hcX : ∀ v ∈ X, c v = true)
    (hcY : ∀ v ∈ Y, c v = false) (h : Nr Γ β a δ η X Y) (hβ : 0 < β) (ha : 0 < a) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1) (hη0 : 0 ≤ η) (hη : η ≤ δ / 2 ^ 14) (h1 : 2 ^ 17 ≤ δ * a) {J : ℕ} (RX RY : Fin J → Finset V)
    (sX : ∀ j, RX j ⊆ X) (sY : ∀ j, RY j ⊆ Y) (dX : ∀ i j, i ≠ j → Disjoint (RX i) (RX j))
    (dY : ∀ i j, i ≠ j → Disjoint (RY i) (RY j)) {ρ : ℝ} (hρ : 0 < ρ) (hJρ : J * ρ ≤ δ / 2 ^ 17)
    (hR : ∀ j, Nr Γ β (ρ * a) δ η (RX j) (RY j))
    (gX : ∀ v ∈ X, ∀ j, ρ * a / 2 ≤ dg Γ v (RY j) ∧ dg Γ v (RY j) ≤ 2 * (ρ * a))
    (gY : ∀ v ∈ Y, ∀ j, ρ * a / 2 ≤ dg Γ v (RX j) ∧ dg Γ v (RX j) ≤ 2 * (ρ * a))
    {ι : Type} [Fintype ι] [Nonempty ι] {s e : ι → V} (hs : Function.Injective s) (he : Function.Injective e)
    (hse : ∀ i j, s i ≠ e j) (ms : ∀ i, s i ∈ X ∪ Y) (me : ∀ i, e i ∈ X ∪ Y) {K : ℝ}
    (hK : ∀ v ∈ X ∪ Y, (#{i | Γ.Adj v (s i)} : ℝ) + #{i | Γ.Adj v (e i)} ≤ K)
    (col : ∑ i, (sz (c (s i)) + sz (c (e i))) = 2 * ((#X : ℤ) - #Y)) {n : ℕ}
    (hn : (Fintype.card V : ℝ) < 2 * (1 + δ / 64) ^ n) (hJ : Fintype.card V < 2 ^ J)
    (hKa : 4000 * (2 * n + 3) * K ≤ δ * (ρ * a)) {p D : ℕ} (hp : 8 * (Fintype.card V + 1) ^ 2 < 4 ^ p)
    (hD : 2 / δ ≤ D) (hbig : 4 * 10 ^ 34 * (p:ℝ) ^ 8 * (D:ℝ) ^ 12 ≤ a) :
    ∃ P : ι → List V, (∀ i, IsP Γ (s i) (e i) (P i)) ∧ (∀ i j v, v ∈ P i → v ∈ P j → i = j) ∧
      ∀ v, v ∈ X ∪ Y ↔ ∃ i, v ∈ P i := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro v h2 h3; have := hcX v h2; rw [hcY v h3] at this; simp at this
  have iX : ∀ x ∈ X, ∀ y ∈ X, ¬ Γ.Adj x y := fun x hx y hy h2 => hbip x y h2 ((hcX x hx).trans (hcX y hy).symm)
  have iY : ∀ x ∈ Y, ∀ y ∈ Y, ¬ Γ.Adj x y := fun x hx y hy h2 => hbip x y h2 ((hcY x hx).trans (hcY y hy).symm)
  have hJ0 : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · subst h0; have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨s i0⟩; simp at hJ; omega
    · exact h0
  have hJ1 : (1:ℝ) ≤ J := by exact_mod_cast hJ0
  set r := ρ * a with hr
  have r0 : 0 < r := by positivity
  have K0 : 0 ≤ K := le_trans (by positivity) (hK _ (ms i0))
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hKr : 12000 * K ≤ δ * r := by nlinarith
  have hδr : δ * r ≤ r := by nlinarith
  have hJr : J * r ≤ δ / 2 ^ 17 * a := by rw [hr, ← mul_assoc]; gcongr
  have hra : r ≤ δ / 2 ^ 17 * a := le_trans (by nlinarith) hJr
  have hηa : η * a ≤ δ / 2 ^ 14 * a := by gcongr
  have hδa : δ * a ≤ a := by nlinarith
  have cX := abs_le.1 h.cX
  have cY := abs_le.1 h.cY
  set k := Fintype.card ι with hk
  -- neighbours on the two sides
  have dgU : ∀ (A B : Finset V) (v : V), (∀ y ∈ A, ¬ Γ.Adj v y) → dg Γ v (A ∪ B) = dg Γ v B := by
    intro A B v h2
    unfold dg; rw [filter_union, filter_eq_empty_iff.2 h2, empty_union]
  -- the ends
  let E : Finset V := univ.image s ∪ univ.image e
  have sE : ∀ i, s i ∈ E := fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have eE : ∀ i, e i ∈ E := fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have dE : ∀ v ∈ X ∪ Y, (dg Γ v E : ℝ) ≤ K := by
    intro v hv
    refine le_trans ?_ (hK v hv)
    have k1 := dg_union_le Γ v (univ.image s) (univ.image e)
    have k2 : ∀ f : ι → V, dg Γ v (univ.image f) ≤ #{i | Γ.Adj v (f i)} := by
      intro f; unfold dg; rw [filter_image]; exact card_image_le
    exact_mod_cast k1.trans (add_le_add (k2 s) (k2 e))
  have cE : (#E : ℝ) ≤ 2 * k := by
    have h3 : #E ≤ _ := (card_union_le (univ.image s) (univ.image e)).trans (add_le_add card_image_le card_image_le)
    rw [card_univ] at h3
    have h2 : #E ≤ 2 * k := by omega
    exact_mod_cast h2
  have bk : β * k ≤ 3 * K := by
    have k1 : ∑ v ∈ X ∪ Y, ((#{i | Γ.Adj v (s i)} : ℝ) + #{i | Γ.Adj v (e i)}) ≤ #(X ∪ Y) * K := by
      rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ hK
    have k2 : ∀ f : ι → V, (∀ i, f i ∈ X ∪ Y) → k * (a / 2) ≤ ∑ v ∈ X ∪ Y, (#{i | Γ.Adj v (f i)} : ℝ) := by
      intro f hf
      have k3 : ∑ v ∈ X ∪ Y, (#{i | Γ.Adj v (f i)} : ℝ) = ∑ i, (dg Γ (f i) (X ∪ Y) : ℝ) := by
        simp only [dg, card_filter]; push_cast
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by simp only [Γ.adj_comm]
      rw [k3, hk, ← card_univ, ← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun i _ => ?_
      rcases mem_union.1 (hf i) with h2 | h2
      · rw [dgU X Y _ (iX _ h2)]; have := abs_le.1 (h.dX _ h2); linarith
      · rw [union_comm, dgU Y X _ (iY _ h2)]; have := abs_le.1 (h.dY _ h2); linarith
    have k4 := k2 s ms
    have k5 := k2 e me
    rw [sum_add_distrib] at k1
    have k6 : (#(X ∪ Y) : ℝ) = #X + #Y := by rw [card_union_of_disjoint hXY]; push_cast; rfl
    rw [k6] at k1
    have k7 : k * a ≤ (#X + #Y) * K := by linarith
    have k8 : β * k * a ≤ 3 * K * a := by
      have := mul_le_mul_of_nonneg_left k7 hβ.le
      have k9 : (β * #X + β * #Y) * K ≤ 3 * a * K := mul_le_mul_of_nonneg_right (by linarith) K0
      nlinarith
    exact le_of_mul_le_mul_right k8 ha
  -- the slices
  let R : Fin J → Finset V := fun j => (RX j ∪ RY j) \ E
  have Rsub : ∀ j, R j ⊆ X ∪ Y := fun j => sdiff_subset.trans (union_subset_union (sX j) (sY j))
  have dRR : ∀ j, Disjoint (RX j) (RY j) := fun j => hXY.mono (sX j) (sY j)
  have slices : ∀ v ∈ X ∪ Y, ∀ j, r / 2 ≤ dg Γ v (RX j ∪ RY j) ∧ dg Γ v (RX j ∪ RY j) ≤ 2 * r := by
    intro v hv j
    rcases mem_union.1 hv with h2 | h2
    · rw [dgU _ _ v fun y hy => iX v h2 y (sX j hy)]; exact gX v h2 j
    · rw [union_comm, dgU _ _ v fun y hy => iY v h2 y (sY j hy)]; exact gY v h2 j
  have drop : ∀ v ∈ X ∪ Y, ∀ A : Finset V, (dg Γ v A : ℝ) ≤ dg Γ v (A \ E) + K := by
    intro v hv A
    have := (dg_mono Γ (x := v) (show A ⊆ A \ E ∪ E by
      intro v hv; simp only [mem_union, mem_sdiff]; tauto)).trans (dg_union_le Γ v _ _)
    have h3 : (dg Γ v A : ℝ) ≤ dg Γ v (A \ E) + dg Γ v E := by exact_mod_cast this
    linarith [dE v hv]
  have join := join_all Γ (κ := δ * r / 16) (Δ := 2 * r) (d := r / 4) (τ := K) (by positivity) (by positivity)
    n k s e K0 (by
      have e1 : 1 + 2 * (2 * r) / (δ * r / 16) ≤ 65 / δ := by
        rw [show 2 * (2 * r) / (δ * r / 16) = 64 / δ by field_simp; norm_num]
        have : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
        have e2 : 65 / δ = 64 / δ + 1 / δ := by ring
        linarith
      calc _ ≤ K * (65 / δ * (2 * n + 3)) := by gcongr
        _ = 65 / 4000 * (4000 * (2 * n + 3) * K) / δ := by field_simp
        _ ≤ 65 / 4000 * (δ * r) / δ := by gcongr
        _ = 65 / 4000 * r := by field_simp
        _ < r / 4 := by linarith) J R (fun i j hij => by
      rw [Finset.disjoint_left]; intro v h2 h3
      rcases mem_union.1 (mem_sdiff.1 h2).1 with h4 | h4 <;> rcases mem_union.1 (mem_sdiff.1 h3).1 with h5 | h5
      · exact disjoint_left.1 (dX i j hij) h4 h5
      · exact disjoint_left.1 hXY (sX i h4) (sY j h5)
      · exact disjoint_left.1 hXY (sX j h5) (sY i h4)
      · exact disjoint_left.1 (dY i j hij) h4 h5) (fun j S hS hS4 => by
      have hS' : S ⊆ RX j ∪ RY j := hS.trans sdiff_subset
      have k1 := (hR j).expand (dRR j) hβ r0 hδ0 hδ hη0 hη (fun x hx y hy => iX x (sX j hx) y (sX j hy))
        (fun x hx y hy => iY x (sY j hx) y (sY j hy)) hS' (hS4.trans (Nat.mul_le_mul_left _ (card_le_card sdiff_subset)))
      have k2 : ∑ x ∈ S, (dg Γ x ((RX j ∪ RY j) \ S) : ℝ) ≤ ∑ x ∈ S, ((dg Γ x (R j \ S) : ℝ) + K) := by
        refine sum_le_sum fun x hx => ?_
        refine (drop x (Rsub j (hS hx)) _).trans (le_of_eq ?_)
        congr 3
        ext v; simp only [R, mem_sdiff]; tauto
      rw [sum_add_distrib, sum_const, nsmul_eq_mul] at k2
      have k3 : (#S : ℝ) * K ≤ #S * (δ * r / 16) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith) (fun j v hv => by
      refine le_trans ?_ (slices v (Rsub j hv) j).2
      exact_mod_cast dg_mono Γ sdiff_subset) (fun j => by
      have cx := abs_le.1 (hR j).cX
      have cy := abs_le.1 (hR j).cY
      have hηr : η * r ≤ δ / 2 ^ 14 * r := by gcongr
      have hc : (#(RX j) : ℝ) + #(RY j) ≤ #(R j) + 2 * k := by
        have k1 := card_le_card (show RX j ∪ RY j ⊆ R j ∪ E by
          intro v hv; simp only [R, mem_union, mem_sdiff] at hv ⊢; tauto)
        rw [card_union_of_disjoint (dRR j)] at k1
        have k2 := k1.trans (card_union_le _ _)
        have k3 : (#(RX j) : ℝ) + #(RY j) ≤ #(R j) + #E := by exact_mod_cast k2
        linarith
      have e1 : 1 + 2 * (2 * r) / (δ * r / 16) ≤ 65 / δ := by
        rw [show 2 * (2 * r) / (δ * r / 16) = 64 / δ by field_simp; norm_num]
        have : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
        have e2 : 65 / δ = 64 / δ + 1 / δ := by ring
        linarith
      refine le_of_mul_le_mul_left ?_ hβ
      have k1 := mul_le_mul_of_nonneg_left hc hβ.le
      calc β * ((1 + 2 * (2 * r) / (δ * r / 16)) * ((2 * n + 3) * k)) ≤ β * (65 / δ * ((2 * n + 3) * k)) := by gcongr
        _ = 65 / δ * (2 * n + 3) * (β * k) := by ring
        _ ≤ 65 / δ * (2 * n + 3) * (3 * K) := by gcongr
        _ = 195 / 4000 * (4000 * (2 * n + 3) * K) / δ := by field_simp; ring
        _ ≤ 195 / 4000 * (δ * r) / δ := by gcongr
        _ = 195 / 4000 * r := by field_simp
        _ ≤ β * ((#(R j) : ℝ) / 8) := by
            have : β * ((#(RX j) : ℝ) + #(RY j)) = β * #(RX j) + β * #(RY j) := by ring
            rw [this] at k1
            have e3 : β * ((#(R j) : ℝ) + 2 * k) = β * #(R j) + 2 * (β * k) := by ring
            rw [e3] at k1
            linarith) (fun j => by
      rw [show δ * r / 16 / (2 * (2 * r)) = δ / 64 by field_simp; norm_num]
      exact lt_of_le_of_lt (Nat.cast_le.2 (card_le_univ _)) hn) (univ.erase i0) (by
      have k1 : k ≤ Fintype.card V := Fintype.card_le_of_injective s hs
      have := card_le_univ (univ.erase i0 : Finset ι); omega) (card_le_univ _)
    (fun j i _ => by have := drop _ (ms i) (RX j ∪ RY j); have := slices _ (ms i) j; linarith)
    (fun j i _ => by have := drop _ (me i) (RX j ∪ RY j); have := slices _ (me i) j; linarith)
    (fun j v hv => by
      refine le_trans ?_ (hK v (Rsub j hv))
      gcongr <;> exact subset_univ _)
  obtain ⟨t, ht1, ht2⟩ := join
  have mI : ∀ i, i ∈ univ.erase i0 ↔ i ≠ i0 := by simp
  have tR : ∀ i, i ≠ i0 → ∀ v ∈ t i, ∃ j, v ∈ R j := fun i hi v hv => by
    have := (ht1 i ((mI i).2 hi)).1 hv; simpa using this
  have tE : ∀ i, i ≠ i0 → ∀ v ∈ t i, v ∉ E := fun i hi v hv => by
    obtain ⟨j, hj⟩ := tR i hi v hv; exact (mem_sdiff.1 hj).2
  have tXY : ∀ i, i ≠ i0 → ∀ v ∈ t i, v ∈ X ∪ Y := fun i hi v hv => by
    obtain ⟨j, hj⟩ := tR i hi v hv; exact Rsub j hj
  -- the short paths
  have short : ∀ i, ∃ l : List V, i ≠ i0 → IsP Γ (s i) (e i) l ∧ ∀ v, v ∈ l ↔ v = s i ∨ v = e i ∨ v ∈ t i := by
    intro i
    by_cases hi : i = i0
    · exact ⟨[], fun h2 => absurd hi h2⟩
    obtain ⟨x, y, hx, hy, q, hq, hqs⟩ := (ht1 i ((mI i).2 hi)).2.2
    have mq : ∀ v, v ∈ q.support ↔ v ∈ t i := fun v => by rw [← hqs, List.mem_toFinset]
    have n1 : s i ∉ q.support := fun h2 => tE i hi _ ((mq _).1 h2) (sE i)
    have n2 : e i ∉ q.support := fun h2 => tE i hi _ ((mq _).1 h2) (eE i)
    refine ⟨((q.concat hy).cons hx).support, fun _ => ⟨isP_of_walk _ ?_, fun v => ?_⟩⟩
    · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.support_concat]
      refine ⟨(SimpleGraph.Walk.concat_isPath_iff _).2 ⟨hq, n2⟩, ?_⟩
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨n1, hse i i⟩
    · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat]
      simp only [List.mem_cons, List.mem_append, List.mem_singleton, mq]
      tauto
  choose P hP using short
  have Pd : ∀ i, i ≠ i0 → ∀ j, j ≠ i0 → ∀ v, v ∈ P i → v ∈ P j → i = j := by
    intro i hi j hj v h2 h3
    rw [(hP i hi).2] at h2
    rw [(hP j hj).2] at h3
    rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
    · exact hs (h2.symm.trans h3)
    · exact absurd (h2.symm.trans h3) (hse i j)
    · exact absurd (h2 ▸ sE i) (tE j hj v h3)
    · exact absurd (h3.symm.trans h2) (hse j i)
    · exact he (h2.symm.trans h3)
    · exact absurd (h2 ▸ eE i) (tE j hj v h3)
    · exact absurd (h3 ▸ sE j) (tE i hi v h2)
    · exact absurd (h3 ▸ eE j) (tE i hi v h2)
    · by_contra hne
      exact disjoint_left.1 (ht2 i ((mI i).2 hi) j ((mI j).2 hj) hne) h2 h3
  let A : Finset V := (univ.erase i0).biUnion fun i => (P i).toFinset
  have mA : ∀ v, v ∈ A ↔ ∃ i, i ≠ i0 ∧ v ∈ P i := by simp [A]
  have Asub : A ⊆ (univ.biUnion fun j => RX j ∪ RY j) ∪ E := by
    intro v hv
    obtain ⟨i, hi, h2⟩ := (mA v).1 hv
    rcases ((hP i hi).2 v).1 h2 with h2 | h2 | h2
    · exact mem_union_right _ (h2 ▸ sE i)
    · exact mem_union_right _ (h2 ▸ eE i)
    · obtain ⟨j, hj⟩ := tR i hi v h2
      exact mem_union_left _ (mem_biUnion.2 ⟨j, mem_univ _, (mem_sdiff.1 hj).1⟩)
  have AXY : A ⊆ X ∪ Y := by
    intro v hv
    obtain ⟨i, hi, h2⟩ := (mA v).1 hv
    rcases ((hP i hi).2 v).1 h2 with h2 | h2 | h2
    · exact h2 ▸ ms i
    · exact h2 ▸ me i
    · exact tXY i hi v h2
  have sA : s i0 ∉ A := by
    rw [mA]; rintro ⟨i, hi, h2⟩
    rcases ((hP i hi).2 _).1 h2 with h2 | h2 | h2
    · exact hi (hs h2.symm)
    · exact hse _ _ h2
    · exact tE i hi _ h2 (sE i0)
  have eA : e i0 ∉ A := by
    rw [mA]; rintro ⟨i, hi, h2⟩
    rcases ((hP i hi).2 _).1 h2 with h2 | h2 | h2
    · exact hse _ _ h2.symm
    · exact hi (he h2.symm)
    · exact tE i hi _ h2 (eE i0)
  have small : 6 * K + 3 * (J * r) ≤ δ / 2 ^ 15 * a := by
    have : δ / 2 ^ 15 * a = 4 * (δ / 2 ^ 17 * a) := by ring
    linarith
  have hA : ∀ v, v ∈ X ∨ v ∈ Y → (dg Γ v A : ℝ) ≤ δ / 2 ^ 15 * a := by
    intro v hv
    have hv := mem_union.2 hv
    have k1 : dg Γ v A ≤ ∑ j, dg Γ v (RX j ∪ RY j) + dg Γ v E := by
      refine (dg_mono Γ Asub).trans ((dg_union_le Γ v _ _).trans (Nat.add_le_add_right ?_ _))
      unfold dg; rw [filter_biUnion]; exact card_biUnion_le
    have k2 : (dg Γ v A : ℝ) ≤ ∑ j, (dg Γ v (RX j ∪ RY j) : ℝ) + dg Γ v E := by exact_mod_cast k1
    have k3 : ∑ j, (dg Γ v (RX j ∪ RY j) : ℝ) ≤ J * (2 * r) := by
      refine (sum_le_sum fun j _ => (slices v hv j).2).trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := dE v hv
    have : 0 ≤ J * r := by positivity
    linarith
  have size : ∀ (Z : Finset V) (RZ : Fin J → Finset V), (∀ j, β * #(RZ j) ≤ 2 * r) →
      (∀ v ∈ Z, ∀ j, v ∈ RX j ∪ RY j → v ∈ RZ j) → β * #(Z ∩ A) ≤ δ / 2 ^ 15 * a := by
    intro Z RZ h2 h3
    have k1 : #(Z ∩ A) ≤ ∑ j, #(RZ j) + #E := by
      refine (card_le_card (t := univ.biUnion RZ ∪ E) fun v hv => ?_).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _))
      obtain ⟨h4, h5⟩ := mem_inter.1 hv
      rcases mem_union.1 (Asub h5) with h6 | h6
      · obtain ⟨j, _, hj⟩ := mem_biUnion.1 h6
        exact mem_union_left _ (mem_biUnion.2 ⟨j, mem_univ _, h3 v h4 j hj⟩)
      · exact mem_union_right _ h6
    have k2 : (#(Z ∩ A) : ℝ) ≤ ∑ j, (#(RZ j) : ℝ) + 2 * k := by
      have : (#(Z ∩ A) : ℝ) ≤ ∑ j, (#(RZ j) : ℝ) + #E := by exact_mod_cast k1
      linarith
    have k3 : ∑ j, β * (#(RZ j) : ℝ) ≤ J * (2 * r) := by
      refine (sum_le_sum fun j _ => h2 j).trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have k4 := mul_le_mul_of_nonneg_left k2 hβ.le
    rw [mul_add, mul_sum] at k4
    have : 0 ≤ J * r := by positivity
    linarith
  have hηr : η * r ≤ δ / 2 ^ 14 * r := by gcongr
  have hAX : β * #(X ∩ A) ≤ δ / 2 ^ 15 * a := size X RX (fun j => by
      have := abs_le.1 (hR j).cX; linarith) fun v hv j h2 => (mem_union.1 h2).resolve_right fun h3 =>
        disjoint_left.1 hXY hv (sY j h3)
  have hAY : β * #(Y ∩ A) ≤ δ / 2 ^ 15 * a := size Y RY (fun j => by
      have := abs_le.1 (hR j).cY; linarith) fun v hv j h2 => (mem_union.1 h2).resolve_left fun h3 =>
        disjoint_left.1 hXY (sX j h3) hv
  -- balance
  have bal : 2 * ((#(X \ A) : ℤ) - #(Y \ A)) = sz (c (s i0)) + sz (c (e i0)) := by
    let σ : V → ℤ := fun v => sz (c v)
    have k1 : ∀ i, i ≠ i0 → 2 * ∑ v ∈ (P i).toFinset, σ v = σ (s i) + σ (e i) := by
      intro i hi
      have k2 := Jn_balance (ht1 i ((mI i).2 hi)).2.2 σ fun u v _ _ h2 => sz_ne (hbip u v h2)
      have k3 : (P i).toFinset = insert (s i) (insert (e i) (t i)) := by
        ext v; rw [List.mem_toFinset, (hP i hi).2]; simp
      rw [k3, sum_insert, sum_insert]
      · linarith
      · exact fun h2 => tE i hi _ h2 (eE i)
      · simp only [mem_insert, not_or]; exact ⟨hse i i, fun h2 => tE i hi _ h2 (sE i)⟩
    have k2 : 2 * ∑ v ∈ A, σ v = ∑ i ∈ univ.erase i0, (σ (s i) + σ (e i)) := by
      rw [sum_biUnion, mul_sum]
      · exact sum_congr rfl fun i hi => k1 i ((mI i).1 hi)
      · intro i hi j hj hij
        refine Finset.disjoint_left.2 fun v h2 h3 => hij (Pd i ((mI i).1 hi) j ((mI j).1 hj) v
          (List.mem_toFinset.1 h2) (List.mem_toFinset.1 h3))
    have k3 : ∑ v ∈ A, σ v = #(X ∩ A) - #(Y ∩ A) := by
      have k4 : A = (X ∩ A) ∪ (Y ∩ A) := by rw [← union_inter_distrib_right]; exact (inter_eq_right.2 AXY).symm
      nth_rewrite 1 [k4]
      rw [sum_union (hXY.mono inter_subset_left inter_subset_left),
        sum_congr rfl (fun v hv => show σ v = 1 by simp [σ, hcX v (mem_inter.1 hv).1, sz]),
        sum_congr (s₁ := Y ∩ A) rfl (fun v hv => show σ v = -1 by simp [σ, hcY v (mem_inter.1 hv).1, sz])]
      simp; ring
    have k5 := add_sum_erase univ (fun i => σ (s i) + σ (e i)) (mem_univ i0)
    have k6 : (#(X \ A) : ℤ) + #(X ∩ A) = #X := by exact_mod_cast card_sdiff_add_card_inter X A
    have k7 : (#(Y \ A) : ℤ) + #(Y ∩ A) = #Y := by exact_mod_cast card_sdiff_add_card_inter Y A
    change ∑ i, (σ (s i) + σ (e i)) = _ at col
    change _ = σ (s i0) + σ (e i0)
    linarith
  obtain ⟨L, hL, hLm⟩ : ∃ L, IsP Γ (s i0) (e i0) L ∧ ∀ v, v ∈ L ↔ v ∈ X \ A ∨ v ∈ Y \ A := by
    have he0 := mem_union.1 (me i0)
    rcases mem_union.1 (ms i0) with h2 | h2
    · refine h.final hXY hβ ha hδ0 hδ hη h1 hA hAX hp hD hbig (mem_sdiff.2 ⟨h2, sA⟩) (hse _ _)
        (he0.imp (fun h3 => mem_sdiff.2 ⟨h3, eA⟩) fun h3 => mem_sdiff.2 ⟨h3, eA⟩) ?_
      rw [hcX _ h2] at bal
      split_ifs with h3
      · rw [hcX _ h3] at bal; simp only [sz, if_true] at bal; omega
      · rw [hcY _ (he0.resolve_left h3)] at bal; simp [sz] at bal; omega
    · obtain ⟨L, k1, k2⟩ := h.symm.final hXY.symm hβ ha hδ0 hδ hη h1 (fun v hv => hA v hv.symm) hAY hp hD hbig
        (mem_sdiff.2 ⟨h2, sA⟩) (hse i0 i0)
        (he0.symm.imp (fun h3 => mem_sdiff.2 ⟨h3, eA⟩) fun h3 => mem_sdiff.2 ⟨h3, eA⟩) (by
          rw [hcY _ h2] at bal
          split_ifs with h3
          · rw [hcY _ h3] at bal; simp [sz] at bal; omega
          · rw [hcX _ (he0.resolve_right h3)] at bal; simp [sz] at bal; omega)
      exact ⟨L, k1, fun v => (k2 v).trans or_comm⟩
  refine ⟨Function.update P i0 L, fun i => ?_, fun i j v h2 h3 => ?_, fun v => ?_⟩
  · by_cases hi : i = i0
    · subst hi; rw [Function.update_self]; exact hL
    · rw [Function.update_of_ne hi]; exact (hP i hi).1
  · by_cases hi : i = i0 <;> by_cases hj : j = i0
    · rw [hi, hj]
    · subst hi; rw [Function.update_self] at h2; rw [Function.update_of_ne hj] at h3
      have : v ∈ A := (mA v).2 ⟨j, hj, h3⟩
      rcases (hLm v).1 h2 with h4 | h4 <;> exact absurd this (mem_sdiff.1 h4).2
    · subst hj; rw [Function.update_self] at h3; rw [Function.update_of_ne hi] at h2
      have : v ∈ A := (mA v).2 ⟨i, hi, h2⟩
      rcases (hLm v).1 h3 with h4 | h4 <;> exact absurd this (mem_sdiff.1 h4).2
    · rw [Function.update_of_ne hi] at h2; rw [Function.update_of_ne hj] at h3; exact Pd i hi j hj v h2 h3
  · constructor
    · intro hv
      by_cases h2 : v ∈ A
      · obtain ⟨i, hi, h3⟩ := (mA v).1 h2; exact ⟨i, by rw [Function.update_of_ne hi]; exact h3⟩
      · refine ⟨i0, ?_⟩; rw [Function.update_self, hLm]
        exact (mem_union.1 hv).imp (fun h3 => mem_sdiff.2 ⟨h3, h2⟩) fun h3 => mem_sdiff.2 ⟨h3, h2⟩
    · rintro ⟨i, h2⟩
      by_cases hi : i = i0
      · subst hi; rw [Function.update_self, hLm] at h2
        exact mem_union.2 (h2.imp (fun h3 => (mem_sdiff.1 h3).1) fun h3 => (mem_sdiff.1 h3).1)
      · rw [Function.update_of_ne hi] at h2; exact AXY ((mA v).2 ⟨i, hi, h2⟩)

end VT
