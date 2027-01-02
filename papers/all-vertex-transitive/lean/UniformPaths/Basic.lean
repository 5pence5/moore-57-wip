import Mathlib

/-!
# Coherent colourings of pairs, and averages over colour classes

A *coherent colouring* for a graph is a colouring of the ordered pairs of vertices in which the
number of `z` with `(x, z)` of colour `a` and `(z, y)` of colour `b` depends only on the colour of
`(x, y)`. Distance-regular graphs (colour = distance) have one, and so does every graph (colour =
orbit of the automorphism group). `Share G c r` says that every class of edges holds at least a
`1/r` share of all edges. For distance-regular and edge-transitive graphs `r = 1`.
-/

open Finset Classical

namespace UniformPaths

variable {V ι : Type*} [Fintype V]

/-- Distances and two-step counts determined by the colour. -/
structure Coherent (G : SimpleGraph V) (c : V → V → ι) : Prop where
  dist_eq : ∀ {x y x' y'}, c x y = c x' y' → G.dist x y = G.dist x' y'
  diag : ∀ {x y u}, c x y = c u u → x = y
  symm : ∀ {x y x' y'}, c x y = c x' y' → c y x = c y' x'
  num : ∀ {x y x' y'}, c x y = c x' y' → ∀ a b,
    #{z | c x z = a ∧ c z y = b} = #{z | c x' z = a ∧ c z y' = b}

/-- The average of `φ` over a finite set. -/
noncomputable def av {α : Type*} (s : Finset α) (φ : α → ℝ) : ℝ := (∑ a ∈ s, φ a) / #s

lemma av_add {α : Type*} (s : Finset α) (φ ψ : α → ℝ) :
    av s (fun a => φ a + ψ a) = av s φ + av s ψ := by simp [av, sum_add_distrib, add_div]

lemma av_mul {α : Type*} (s : Finset α) (r : ℝ) (φ : α → ℝ) :
    av s (fun a => r * φ a) = r * av s φ := by simp [av, ← mul_sum, mul_div_assoc]

lemma av_mono {α : Type*} {s : Finset α} {φ ψ : α → ℝ} (h : ∀ a ∈ s, φ a ≤ ψ a) :
    av s φ ≤ av s ψ := div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma av_nonneg {α : Type*} {s : Finset α} {φ : α → ℝ} (h : ∀ a ∈ s, 0 ≤ φ a) : 0 ≤ av s φ :=
  div_nonneg (sum_nonneg h) (by positivity)

lemma sum_eq_av {α : Type*} (s : Finset α) (φ : α → ℝ) : ∑ a ∈ s, φ a = #s * av s φ := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp
  · have : (#s : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    unfold av; field_simp

/-- A map with fibres of equal size keeps averages. -/
lemma av_fiber {α β : Type*} {s : Finset β} {t : Finset α} (π : β → α)
    (hm : ∀ b ∈ s, π b ∈ t) (hs : s.Nonempty)
    (hp : ∀ a ∈ t, ∀ a' ∈ t, #{b ∈ s | π b = a} = #{b ∈ s | π b = a'}) (φ : α → ℝ) :
    av s (fun b => φ (π b)) = av t φ := by
  obtain ⟨b₀, hb₀⟩ := hs
  set p := #{b ∈ s | π b = π b₀}
  have hpp : ∀ a ∈ t, #{b ∈ s | π b = a} = p := fun a ha => hp a ha _ (hm _ hb₀)
  have hp0 : (p : ℝ) ≠ 0 := by
    have : 0 < p := card_pos.2 ⟨b₀, by simp [hb₀]⟩
    exact_mod_cast this.ne'
  have h1 : ∑ b ∈ s, φ (π b) = p * ∑ a ∈ t, φ a := by
    rw [← sum_fiberwise_of_maps_to hm, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_congr rfl (g := fun _ => φ a) (by intro b hb; rw [(mem_filter.1 hb).2]), sum_const,
      hpp a ha, nsmul_eq_mul]
  have h2 : (#s : ℝ) = p * #t := by
    rw [card_eq_sum_card_fiberwise hm, sum_congr rfl hpp, sum_const, smul_eq_mul]
    push_cast; ring
  unfold av
  rw [h1, h2, mul_div_mul_left _ _ hp0]

/-- If every class of `f` has average at most `M`, so does the whole set. -/
lemma sum_le_of_classes {α κ : Type*} [Fintype α] (f : α → κ) (φ : α → ℝ) (M : ℝ)
    (h : ∀ a, av {b | f b = f a} φ ≤ M) : ∑ a, φ a ≤ Fintype.card α * M := by
  have hm : ∀ a ∈ (univ : Finset α), f a ∈ univ.image f := fun a _ => mem_image_of_mem _ (mem_univ _)
  rw [← sum_fiberwise_of_maps_to hm]
  have : (Fintype.card α : ℝ) = ∑ k ∈ univ.image f, (#{b | f b = k} : ℝ) := by
    rw [← card_univ, card_eq_sum_card_fiberwise hm]; push_cast; rfl
  rw [this, sum_mul]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨a, -, rfl⟩ := mem_image.1 hk
  rw [sum_eq_av]
  exact mul_le_mul_of_nonneg_left (h a) (by positivity)

/-- The pairs of a given colour. -/
noncomputable def cls (c : V → V → ι) (h : ι) : Finset (V × V) := {p | c p.1 p.2 = h}

/-- The ordered edges. -/
noncomputable def darts (G : SimpleGraph V) : Finset (V × V) := {p | G.Adj p.1 p.2}

/-- Triples `(x, z, y)` coloured like a given one. -/
noncomputable def tri (c : V → V → ι) (x z y : V) : Finset (V × V × V) :=
  {t | c t.1 t.2.1 = c x z ∧ c t.2.1 t.2.2 = c z y ∧ c t.1 t.2.2 = c x y}

variable {G : SimpleGraph V} {c : V → V → ι}

lemma Coherent.symm_iff (hc : Coherent G c) {x y x' y' : V} :
    c x y = c x' y' ↔ c y x = c y' x' := ⟨hc.symm, hc.symm⟩

lemma tri_nonempty (x z y : V) : (tri c x z y).Nonempty := ⟨(x, z, y), by simp [tri]⟩

lemma av_tri_xy (hc : Coherent G c) (x z y : V) (φ : V × V → ℝ) :
    av (tri c x z y) (fun t => φ (t.1, t.2.2)) = av (cls c (c x y)) φ := by
  refine av_fiber (fun t : V × V × V => (t.1, t.2.2)) ?_ (tri_nonempty x z y) ?_ φ
  · intro t ht; simp only [tri, mem_filter, mem_univ, true_and] at ht; simp [cls, ht.2.2]
  · have key : ∀ q ∈ cls c (c x y), #{t ∈ tri c x z y | (t.1, t.2.2) = q}
        = #{w | c q.1 w = c x z ∧ c w q.2 = c z y} := by
      rintro ⟨u, v⟩ hq
      simp only [cls, mem_filter, mem_univ, true_and] at hq
      refine (card_bij (fun w _ => (u, w, v)) ?_ ?_ ?_).symm
      · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw; simp [tri, hw, hq]
      · intro a _ b _ h; simpa using h
      · rintro ⟨a, w, b⟩ ht
        simp only [tri, mem_filter, mem_univ, true_and, Prod.mk.injEq] at ht
        obtain ⟨⟨h1, h2, -⟩, rfl, rfl⟩ := ht
        exact ⟨w, by simp [h1, h2], rfl⟩
    intro q hq q' hq'
    have k1 := key q hq
    have k2 := key q' hq'
    simp only [cls, mem_filter, mem_univ, true_and] at hq hq'
    convert k1.trans ((hc.num (hq.trans hq'.symm) _ _).trans k2.symm)

lemma av_tri_xz (hc : Coherent G c) (x z y : V) (φ : V × V → ℝ) :
    av (tri c x z y) (fun t => φ (t.1, t.2.1)) = av (cls c (c x z)) φ := by
  refine av_fiber (fun t : V × V × V => (t.1, t.2.1)) ?_ (tri_nonempty x z y) ?_ φ
  · intro t ht; simp only [tri, mem_filter, mem_univ, true_and] at ht; simp [cls, ht.1]
  · have key : ∀ q ∈ cls c (c x z), #{t ∈ tri c x z y | (t.1, t.2.1) = q}
        = #{w | c q.1 w = c x y ∧ c w q.2 = c y z} := by
      rintro ⟨u, v⟩ hq
      simp only [cls, mem_filter, mem_univ, true_and] at hq
      refine (card_bij (fun w _ => (u, v, w)) ?_ ?_ ?_).symm
      · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw
        simp [tri, hw.1, hq, hc.symm hw.2]
      · intro a _ b _ h; simpa using h
      · rintro ⟨a, b, w⟩ ht
        simp only [tri, mem_filter, mem_univ, true_and, Prod.mk.injEq] at ht
        obtain ⟨⟨-, h2, h3⟩, rfl, rfl⟩ := ht
        exact ⟨w, by simp [h3, hc.symm h2], rfl⟩
    intro q hq q' hq'
    have k1 := key q hq
    have k2 := key q' hq'
    simp only [cls, mem_filter, mem_univ, true_and] at hq hq'
    convert k1.trans ((hc.num (hq.trans hq'.symm) _ _).trans k2.symm)

lemma av_tri_zy (hc : Coherent G c) (x z y : V) (φ : V × V → ℝ) :
    av (tri c x z y) (fun t => φ (t.2.1, t.2.2)) = av (cls c (c z y)) φ := by
  refine av_fiber (fun t : V × V × V => (t.2.1, t.2.2)) ?_ (tri_nonempty x z y) ?_ φ
  · intro t ht; simp only [tri, mem_filter, mem_univ, true_and] at ht; simp [cls, ht.2.1]
  · have key : ∀ q ∈ cls c (c z y), #{t ∈ tri c x z y | (t.2.1, t.2.2) = q}
        = #{w | c q.1 w = c z x ∧ c w q.2 = c x y} := by
      rintro ⟨u, v⟩ hq
      simp only [cls, mem_filter, mem_univ, true_and] at hq
      refine (card_bij (fun w _ => (w, u, v)) ?_ ?_ ?_).symm
      · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw
        simp [tri, hw.2, hq, hc.symm hw.1]
      · intro a _ b _ h; simpa using h
      · rintro ⟨w, a, b⟩ ht
        simp only [tri, mem_filter, mem_univ, true_and, Prod.mk.injEq] at ht
        obtain ⟨⟨h1, -, h3⟩, rfl, rfl⟩ := ht
        exact ⟨w, by simp [h3, hc.symm h1], rfl⟩
    intro q hq q' hq'
    have k1 := key q hq
    have k2 := key q' hq'
    simp only [cls, mem_filter, mem_univ, true_and] at hq hq'
    convert k1.trans ((hc.num (hq.trans hq'.symm) _ _).trans k2.symm)

/-- Averaging a function of the first vertex. -/
lemma av_cls_fst (hc : Coherent G c) (x y : V) (ψ : V → ℝ) :
    av (cls c (c x y)) (fun p => ψ p.1) = av {u | c u u = c x x} ψ := by
  have hd : ∀ u v, c u v = c x y → c u u = c x x := by
    intro u v h
    have h2 : 0 < #{z | c x z = c x x ∧ c z y = c x y} := card_pos.2 ⟨x, by simp⟩
    rw [← hc.num h (c x x) (c x y)] at h2
    obtain ⟨z, hz⟩ := card_pos.1 h2
    simp only [mem_filter, mem_univ, true_and] at hz
    have h0 := hc.diag hz.1
    rw [← hz.1, ← h0]
  refine av_fiber (fun p : V × V => p.1) ?_ ⟨(x, y), by simp [cls]⟩ ?_ ψ
  · intro p hp; simp only [cls, mem_filter, mem_univ, true_and] at hp; simp [hd _ _ hp]
  · have key : ∀ u : V, #{p ∈ cls c (c x y) | p.1 = u} = #{w | c u w = c x y ∧ c w u = c y x} := by
      intro u
      refine (card_bij (fun w _ => (u, w)) ?_ ?_ ?_).symm
      · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw; simp [cls, hw.1]
      · intro a _ b _ h; simpa using h
      · rintro ⟨a, w⟩ ht
        simp only [cls, mem_filter, mem_univ, true_and] at ht
        obtain ⟨h1, rfl⟩ := ht
        exact ⟨w, by simp [h1, hc.symm h1], rfl⟩
    intro u hu u' hu'
    simp only [mem_filter, mem_univ, true_and] at hu hu'
    have k1 := key u
    have k2 := key u'
    convert k1.trans ((hc.num (hu.trans hu'.symm) _ _).trans k2.symm)

/-- Every class of edges, taken in both directions, holds at least a `1/r` share of the edges. -/
def Share (G : SimpleGraph V) (c : V → V → ι) (r : ℝ) : Prop :=
  ∀ u v, G.Adj u v → (#(darts G) : ℝ) ≤ r * #(cls c (c u v) ∪ cls c (c v u))

lemma Coherent.adj (hc : Coherent G c) {a b u v : V} (h : c a b = c u v) (huv : G.Adj u v) :
    G.Adj a b := by
  rw [← SimpleGraph.dist_eq_one_iff_adj] at huv ⊢
  rw [hc.dist_eq h, huv]

/-- The average over one class of edges is at most `r` times the average over all edges. -/
lemma av_edge_le (hc : Coherent G c) {r : ℝ} (hr : Share G c r) {u v : V} (huv : G.Adj u v)
    {φ : V × V → ℝ} (hφ : ∀ p, φ p.swap = φ p) (h0 : ∀ p, 0 ≤ φ p) :
    av (cls c (c u v)) φ ≤ r * av (darts G) φ := by
  have hsw : (cls c (c v u)) = (cls c (c u v)).map (Equiv.prodComm V V).toEmbedding := by
    ext ⟨a, b⟩
    simp only [cls, mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap]
    exact hc.symm_iff
  have hsum : ∑ p ∈ cls c (c v u), φ p = ∑ p ∈ cls c (c u v), φ p := by
    rw [hsw, sum_map]; exact sum_congr rfl fun p _ => hφ p
  have hcard : #(cls c (c v u)) = #(cls c (c u v)) := by rw [hsw, card_map]
  have h1 : av (cls c (c u v)) φ = av (cls c (c u v) ∪ cls c (c v u)) φ := by
    by_cases h : c u v = c v u
    · rw [← h, union_self]
    · have hdis : Disjoint (cls c (c u v)) (cls c (c v u)) := by
        rw [disjoint_left]; intro p hp hq
        simp only [cls, mem_filter, mem_univ, true_and] at hp hq
        exact h (hp.symm.trans hq)
      unfold av
      rw [sum_union hdis, card_union_of_disjoint hdis, hsum, hcard]
      push_cast
      rw [← two_mul, ← two_mul, mul_div_mul_left _ _ two_ne_zero]
  rw [h1]
  set U := cls c (c u v) ∪ cls c (c v u)
  have hsub : U ⊆ darts G := by
    intro p hp
    simp only [U, cls, darts, mem_filter, mem_univ, true_and, mem_union] at hp ⊢
    exact hp.elim (fun h => hc.adj h huv) fun h => hc.adj h huv.symm
  have hU : (0 : ℝ) < #U := by exact_mod_cast card_pos.2 ⟨(u, v), by simp [U, cls]⟩
  have hd : (0 : ℝ) < #(darts G) := by exact_mod_cast card_pos.2 ⟨(u, v), by simpa [darts]⟩
  have hs : ∑ p ∈ U, φ p ≤ ∑ p ∈ darts G, φ p := sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => h0 p
  have hS : 0 ≤ ∑ p ∈ darts G, φ p := sum_nonneg fun p _ => h0 p
  unfold av
  rw [← mul_div_assoc, div_le_div_iff₀ hU hd]
  calc (∑ p ∈ U, φ p) * #(darts G) ≤ (∑ p ∈ darts G, φ p) * (r * #U) :=
        mul_le_mul hs (hr u v huv) hd.le hS
    _ = r * (∑ p ∈ darts G, φ p) * #U := by ring

end UniformPaths
