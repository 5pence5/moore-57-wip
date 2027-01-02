/-
Two disjoint 400-sets of this kind cannot occur
(working paper 68, `../../second-graph.tex`).

`Pol G C E`: the vertices of `C` are the points and those of `E` the lines of a generalised quadrangle
with a plane for every point. If this also holds with the roles exchanged, eight points of one
plane form an oval whose tangents all pass through one point, which parity forbids.
-/
import SpaceSets.Main

open Finset CocliqueOverlap

namespace SpaceSets

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {C E : Finset V} {Ds Es : Finset (Finset V)}

theorem dg_all {S T : Finset V} {x : V} {n : ℤ} (hST : S ⊆ T) (h1 : dg G S x = n) (h2 : dg G T x = n)
    {y : V} (hy : y ∈ T) (ha : G.Adj x y) : y ∈ S := by
  have e : G.neighborFinset x ∩ S = G.neighborFinset x ∩ T := by
    apply eq_of_subset_of_card_le (inter_subset_inter_left hST)
    unfold dg at h1 h2
    exact_mod_cast (h2.trans h1.symm).le
  have : y ∈ G.neighborFinset x ∩ T := by simp [ha, hy]
  rw [← e] at this
  exact (mem_inter.1 this).2

variable (hG : G.IsSRGWith 3250 57 0 1)
include hG

theorem uc {a b g g' : V} (hab : a ≠ b) (h1 : G.Adj g a) (h2 : G.Adj g b) (h3 : G.Adj g' a)
    (h4 : G.Adj g' b) : g = g' := by
  have h := co_le hG univ hab
  rw [co, dg] at h
  have h' : #(G.neighborFinset a ∩ (G.neighborFinset b ∩ univ)) ≤ 1 := by exact_mod_cast h
  exact card_le_one.1 h' g (by simp [h1.symm, h2.symm]) g' (by simp [h3.symm, h4.symm])

theorem common {a b : V} (hab : a ≠ b) (h : ¬ G.Adj a b) : ∃ g, G.Adj g a ∧ G.Adj g b := by
  have h1 := hG.of_not_adj hab h
  rw [Fintype.card_eq_one_iff] at h1
  obtain ⟨⟨g, hg⟩, -⟩ := h1
  rw [SimpleGraph.mem_commonNeighbors] at hg
  exact ⟨g, hg.1.symm, hg.2.symm⟩

theorem eight (hC : G.IsIndepSet C) (hc : #C = 400) {x : V} (hx : x ∉ C) : dg G C x = 8 :=
  outside hG 7 8 (by norm_num) (by norm_num) (by norm_num) hC (by rw [hc]; norm_num) hx

/-- A line of a plane has all its points there. -/
theorem IsPlane.sub {P L : Finset V} (h : IsPlane G P L) (hC : G.IsIndepSet C) (hc : #C = 400)
    (hP : P ⊆ C) {l y : V} (hl : l ∈ L) (hlC : l ∉ C) (hy : y ∈ C) (ha : G.Adj l y) : y ∈ P :=
  dg_all hP (h.points l hl) (eight hG hC hc hlC) hy ha

omit hG in
structure Pol (G : SimpleGraph V) [DecidableRel G.Adj] (C E : Finset V) : Prop where
  indC : G.IsIndepSet C
  cardC : #C = 400
  indE : G.IsIndepSet E
  cardE : #E = 400
  disj : Disjoint C E
  plane : ∀ x ∈ C, ∃ D : Finset V, x ∉ D ∧ IsPlane G (C \ D) (D \ C) ∧
    (∀ l ∈ E, l ∈ D ↔ G.Adj l x) ∧
    (∀ y ∈ C, y ≠ x → (y ∉ D ↔ ∃ l ∈ E, G.Adj l x ∧ G.Adj l y)) ∧
    (∀ l ∈ E, ¬ G.Adj l x → ∀ y ∈ C, ∀ z ∈ C, y ∉ D → z ∉ D → G.Adj l y → G.Adj l z → y = z) ∧
    (∀ l ∈ E, ¬ G.Adj l x → ∃ y ∈ C, y ∉ D ∧ G.Adj l y)

omit hG in
/-- Eight points of a plane of order 7, no three on a line and no two on a line through `x`. -/
theorem no_oval (hG : G.IsSRGWith 3250 57 0 1) {P L O : Finset V} (h : IsPlane G P L) (hO : O ⊆ P)
    (h8 : #O = 8) {x : V} (hx : x ∈ P) (hxO : x ∉ O) (h2 : ∀ g ∈ L, dg G O g ≤ 2)
    (h1 : ∀ g ∈ L, G.Adj g x → dg G O g ≤ 1) : False := by
  have hco : ∀ y ∈ P, ∀ z ∈ P, y ≠ z → co G L y z = 1 := fun y hy z hz hyz => by
    obtain ⟨l, hl, hu⟩ := h.one_line hG hy hz hyz
    rw [co, dg, Nat.cast_eq_one, card_eq_one]
    refine ⟨l, ?_⟩
    ext w
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_singleton]
    exact ⟨fun hw => hu w ⟨hw.2.2, hw.1.symm, hw.2.1.symm⟩,
      fun e => e ▸ ⟨hl.2.1.symm, hl.2.2.symm, hl.1⟩⟩
  have hs : ∀ y, ∑ z ∈ O, co G L y z = ∑ g ∈ G.neighborFinset y ∩ L, dg G O g := fun y => by
    rw [sum_co, inter_comm, ← filter_mem_eq_inter, sum_filter]
    exact sum_congr rfl fun g _ => by simp [G.adj_comm]
  have hn : ∀ y ∈ P, #(G.neighborFinset y ∩ L) = 8 := fun y hy => by
    have := h.lines y hy; unfold dg at this; exact_mod_cast this
  have out : ∀ y ∈ P, y ∉ O → ∑ g ∈ G.neighborFinset y ∩ L, dg G O g = 8 := fun y hy hyO => by
    rw [← hs, sum_congr rfl fun z hz => hco y hy z (hO hz) (by rintro rfl; exact hyO hz), sum_const, h8]
    norm_num
  have inn : ∀ y ∈ O, ∑ g ∈ G.neighborFinset y ∩ L, dg G O g = 15 := fun y hy => by
    rw [← hs, ← add_sum_erase _ _ hy, co_self, h.lines y (hO hy),
      sum_congr rfl fun z hz => hco y (hO hy) z (hO (mem_of_mem_erase hz)) (ne_of_mem_erase hz).symm,
      sum_const, card_erase_of_mem hy, h8]
    norm_num
  have mem : ∀ {y g}, g ∈ G.neighborFinset y ∩ L ↔ G.Adj g y ∧ g ∈ L := fun {y g} => by
    simp [G.adj_comm]
  -- each line through `x` has exactly one
  have x1 : ∀ g ∈ G.neighborFinset x ∩ L, dg G O g = 1 := by
    refine (sum_eq_sum_iff_of_le fun g hg => h1 g (mem.1 hg).2 (mem.1 hg).1).1 ?_
    rw [out x hx hxO, sum_const, hn x hx]; norm_num
  -- a point `y` on such a line
  obtain ⟨n, hn'⟩ : (G.neighborFinset x ∩ L).Nonempty := card_pos.1 (by rw [hn x hx]; norm_num)
  have hnL := mem.1 hn'
  obtain ⟨y, hyn, hyx⟩ : ∃ y ∈ G.neighborFinset n ∩ (P \ O), y ≠ x := by
    have a1 := h.points n hnL.2
    have a2 := x1 n hn'
    have a3 : dg G P n = dg G (P \ O) n + dg G O n := by
      rw [← dg_union sdiff_disjoint, sdiff_union_of_subset hO]
    have a4 : dg G (P \ O) n = 7 := by linarith
    have a5 : 1 < #(G.neighborFinset n ∩ (P \ O)) := by unfold dg at a4; omega
    exact exists_mem_ne a5 x
  have hy := mem_inter.1 hyn
  rw [SimpleGraph.mem_neighborFinset, mem_sdiff] at hy
  have hnb : n ∈ G.neighborFinset y ∩ L := mem.2 ⟨hy.1, hnL.2⟩
  -- a second line through `y` with exactly one
  obtain ⟨g, hg, hg1⟩ : ∃ g ∈ (G.neighborFinset y ∩ L).erase n, dg G O g = 1 := by
    by_contra hno
    push Not at hno
    have e := out y hy.2.1 hy.2.2
    rw [← add_sum_erase _ _ hnb, x1 n hn'] at e
    have : ∀ g ∈ (G.neighborFinset y ∩ L).erase n, (2 : ℤ) ∣ dg G O g := fun g hg => by
      have b1 := h2 g (mem.1 (mem_of_mem_erase hg)).2
      have b2 := dg_nonneg (G := G) O g
      have b3 := hno g hg
      omega
    have := dvd_sum this
    omega
  have hgb := mem.1 (mem_of_mem_erase hg)
  have hgn := ne_of_mem_erase hg
  have hgx : ¬ G.Adj g x := fun ha => hgn (uc hG hyx hgb.1 ha hy.1 hnL.1)
  obtain ⟨c, hc⟩ : (G.neighborFinset g ∩ O).Nonempty := card_pos.1 (by unfold dg at hg1; omega)
  have hc := mem_inter.1 hc
  rw [SimpleGraph.mem_neighborFinset] at hc
  have hcx : c ≠ x := by rintro rfl; exact hxO hc.2
  obtain ⟨e, he, -⟩ := h.one_line hG (hO hc.2) hx hcx
  have he1 := x1 e (mem.2 ⟨he.2.2, he.1⟩)
  have heg : e ≠ g := by rintro rfl; exact hgx he.2.2
  have hi := inn c hc.2
  rw [← add_sum_erase _ _ (mem.2 ⟨hc.1, hgb.2⟩ : g ∈ G.neighborFinset c ∩ L), hg1,
    ← add_sum_erase _ _ (mem_erase.2 ⟨heg, mem.2 ⟨he.2.1, he.1⟩⟩), he1] at hi
  have hb : ∑ g ∈ ((G.neighborFinset c ∩ L).erase g).erase e, dg G O g ≤
      ∑ g ∈ ((G.neighborFinset c ∩ L).erase g).erase e, 2 :=
    sum_le_sum fun g hg => h2 g (mem.1 (mem_of_mem_erase (mem_of_mem_erase hg))).2
  rw [sum_const, card_erase_of_mem (mem_erase.2 ⟨heg, mem.2 ⟨he.2.1, he.1⟩⟩),
    card_erase_of_mem (mem.2 ⟨hc.1, hgb.2⟩), hn c (hO hc.2)] at hb
  norm_num at hb
  linarith

/-- The structure of step 5 cannot hold for both sets. -/
theorem Pol.false (h : Pol G C E) (k : Pol G E C) : False := by
  have nCE : ∀ {x}, x ∈ C → x ∉ E := fun hx hE => disjoint_left.1 h.disj hx hE
  have nEC : ∀ {x}, x ∈ E → x ∉ C := fun hx hC => disjoint_left.1 h.disj hC hx
  obtain ⟨l1, hl1⟩ : E.Nonempty := card_pos.1 (by rw [h.cardE]; norm_num)
  obtain ⟨F, hl1F, hF, -, hF2, -, -⟩ := k.plane l1 hl1
  obtain ⟨l2, hl2, hl2F⟩ : ∃ l2 ∈ E, l2 ∈ F := by
    by_contra hno
    push Not at hno
    have := hF.cardP
    rw [sdiff_eq_self_of_disjoint (disjoint_left.2 hno), h.cardE] at this
    norm_num at this
  have h12 : l2 ≠ l1 := by
    rintro rfl; exact hl1F hl2F
  have hcol := (hF2 l2 hl2 h12).not.1 (not_not.2 hl2F)
  obtain ⟨t, ht1, ht2⟩ := common hG h12.symm fun ha =>
    h.indE (mem_coe.2 hl1) (mem_coe.2 hl2) h12.symm ha
  have htC : t ∉ C := fun hC => hcol ⟨t, hC, ht1, ht2⟩
  have htE : t ∉ E := fun hE => h.indE (mem_coe.2 hE) (mem_coe.2 hl1) ht1.ne ht1
  set L := G.neighborFinset t ∩ E with hL
  have hLm : ∀ {l}, l ∈ L ↔ G.Adj t l ∧ l ∈ E := by simp [hL]
  have hL8 : #L = 8 := by
    have := eight hG h.indE h.cardE htE; unfold dg at this; exact_mod_cast this
  -- two of these lines have no common point
  have F0 : ∀ {l l' c}, l ∈ L → l' ∈ L → l ≠ l' → c ∈ C → G.Adj c l → G.Adj c l' → False :=
    fun hl hl' hne hc h1 h2 => htC (uc hG hne (hLm.1 hl).1 (hLm.1 hl').1 h1 h2 ▸ hc)
  -- a line that meets two of them meets all
  have F1 : ∀ {n l l' c c'}, n ∈ E → l ∈ L → l' ∈ L → l ≠ l' → c ∈ C → c' ∈ C → G.Adj c n →
      G.Adj c l → G.Adj c' n → G.Adj c' l' → ∀ l'' ∈ L, ∃ c ∈ C, G.Adj c n ∧ G.Adj c l'' := by
    intro n l l' c c' hn hl hl' hne hc hc' h1 h2 h3 h4 l'' hl''
    have n1 : l ≠ n := by rintro rfl; exact F0 hl hl' hne hc' h3 h4
    have n2 : l' ≠ n := by rintro rfl; exact F0 hl hl' hne hc h2 h1
    have n3 : l'' ≠ n := by
      rintro rfl
      exact F0 hl'' hl n1.symm hc h1 h2
    obtain ⟨F, -, p1, -, p2, -, -⟩ := k.plane n hn
    have q1 : l ∈ E \ F := mem_sdiff.2 ⟨(hLm.1 hl).2, (p2 l (hLm.1 hl).2 n1).2 ⟨c, hc, h1, h2⟩⟩
    have q2 : l' ∈ E \ F := mem_sdiff.2 ⟨(hLm.1 hl').2, (p2 l' (hLm.1 hl').2 n2).2 ⟨c', hc', h3, h4⟩⟩
    obtain ⟨g, hg, -⟩ := p1.one_line hG q1 q2 hne
    have : g = t := uc hG hne hg.2.1 hg.2.2 (hLm.1 hl).1 (hLm.1 hl').1
    have q3 := IsPlane.sub hG p1 h.indE h.cardE sdiff_subset (this ▸ hg.1) htE (hLm.1 hl'').2
      (hLm.1 hl'').1
    exact (p2 l'' (hLm.1 hl'').2 n3).1 (mem_sdiff.1 q3).2
  -- a point on none of them
  obtain ⟨x, hx, hxL⟩ : ∃ x ∈ C, ∀ l ∈ L, ¬ G.Adj x l := by
    by_contra hno
    push Not at hno
    have h1 : ∑ x ∈ C, 1 ≤ ∑ x ∈ C, dg G L x := sum_le_sum fun x hx => by
      obtain ⟨l, hl, ha⟩ := hno x hx
      have : 0 < #(G.neighborFinset x ∩ L) := card_pos.2 ⟨l, by simp [ha, hl]⟩
      unfold dg; omega
    rw [sum_dg_comm, sum_congr (s₁ := L) rfl fun l hl => eight hG h.indC h.cardC (nEC (hLm.1 hl).2),
      sum_const, sum_const, hL8, h.cardC] at h1
    norm_num at h1
  -- a line that meets two of them misses `x`
  have F2 : ∀ {n l l' c c'}, n ∈ E → l ∈ L → l' ∈ L → l ≠ l' → c ∈ C → c' ∈ C → G.Adj c n →
      G.Adj c l → G.Adj c' n → G.Adj c' l' → ¬ G.Adj n x := by
    intro n l l' c c' hn hl hl' hne hc hc' h1 h2 h3 h4 hax
    choose! f hf using F1 hn hl hl' hne hc hc' h1 h2 h3 h4
    have inj : Set.InjOn f L := fun a ha b hb e => by
      by_contra hab
      exact F0 ha hb hab (hf a ha).1 (hf a ha).2.2 (e ▸ (hf b hb).2.2)
    have hi : L.image f = G.neighborFinset n ∩ C := by
      apply eq_of_subset_of_card_le
      · intro c hc
        obtain ⟨l, hl, rfl⟩ := mem_image.1 hc
        simp [(hf l hl).2.1.symm, (hf l hl).1]
      · rw [card_image_of_injOn inj, hL8]
        have := eight hG h.indC h.cardC (nEC hn); unfold dg at this; omega
    have : x ∈ L.image f := by rw [hi]; simp [hax, hx]
    obtain ⟨l, hl, rfl⟩ := mem_image.1 this
    exact hxL l hl (hf l hl).2.2
  obtain ⟨D, hxD, d1, d2, d3, d4, d5⟩ := h.plane x hx
  choose! f hf using fun l (hl : l ∈ L) => d5 l (hLm.1 hl).2 fun ha => hxL l hl ha.symm
  have inj : Set.InjOn f L := fun a ha b hb e => by
    by_contra hab
    exact F0 ha hb hab (hf a ha).1 (hf a ha).2.2.symm (e ▸ (hf b hb).2.2.symm)
  have fx : ∀ l ∈ L, f l ≠ x := fun l hl e => hxL l hl (e ▸ (hf l hl).2.2.symm)
  -- at most one on a line through `x`
  have A : ∀ g ∈ D \ C, G.Adj g x → ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → G.Adj g (f l) → G.Adj g (f l') →
      False := by
    intro g _ hgx l hl l' hl' hne h1 h2
    obtain ⟨e, he, e1, e2⟩ := (d3 _ (hf l hl).1 (fx l hl)).1 (hf l hl).2.1
    have : e = g := uc hG (fx l hl) e2 e1 h1 hgx
    subst this
    exact F2 he hl hl' hne (hf l hl).1 (hf l' hl').1 h1.symm (hf l hl).2.2.symm h2.symm
      (hf l' hl').2.2.symm hgx
  have B : ∀ g ∈ D \ C, ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c → G.Adj g (f a) →
      G.Adj g (f b) → G.Adj g (f c) → False := by
    intro g hg a ha b hb c hc hab hac hbc ga gb gc
    have ab : ∀ {l l'}, l ∈ L → l' ∈ L → l ≠ l' → ¬ G.Adj l' (f l) := fun hl hl' hne ha' =>
      F0 hl hl' hne (hf _ hl).1 (hf _ hl).2.2.symm ha'.symm
    obtain ⟨Da, -, -, -, a3, -, a5⟩ := h.plane (f a) (hf a ha).1
    obtain ⟨b', hb', hb'D, bb'⟩ := a5 b (hLm.1 hb).2 (ab ha hb hab)
    have hb'a : b' ≠ f a := by rintro rfl; exact ab ha hb hab bb'
    obtain ⟨n, hn, na, nb⟩ := (a3 b' hb' hb'a).1 hb'D
    obtain ⟨c', hc', nc, cc⟩ := F1 hn ha hb hab (hf a ha).1 hb' na.symm (hf a ha).2.2.symm nb.symm
      bb'.symm c hc
    obtain ⟨D', b0, b1, -, b3, b4, -⟩ := h.plane b' hb'
    have inD : ∀ y ∈ C, ∀ l ∈ E, G.Adj l b' → G.Adj l y → y ∉ D' := fun y hy l hl h1 h2 => by
      by_cases e : y = b'
      · rwa [e]
      · exact (b3 y hy e).2 ⟨l, hl, h1, h2⟩
    have pa : f a ∈ C \ D' := mem_sdiff.2 ⟨(hf a ha).1, inD _ (hf a ha).1 n hn nb na⟩
    have pb : f b ∈ C \ D' := mem_sdiff.2 ⟨(hf b hb).1, inD _ (hf b hb).1 b (hLm.1 hb).2 bb' (hf b hb).2.2⟩
    obtain ⟨g', hg', -⟩ := b1.one_line hG pa pb fun e => hab (inj ha hb e)
    have : g' = g := uc hG (fun e => hab (inj ha hb e)) hg'.2.1 hg'.2.2 ga gb
    subst this
    have pc := IsPlane.sub hG b1 h.indC h.cardC sdiff_subset hg'.1 (mem_sdiff.1 hg).2 (hf c hc).1 gc
    have hcb : ¬ G.Adj c b' := fun ha' => F0 hb hc hbc hb' bb'.symm ha'.symm
    have ec : f c = c' := b4 c (hLm.1 hc).2 hcb _ (hf c hc).1 _ hc' (mem_sdiff.1 pc).2
      (inD _ hc' n hn nb nc.symm) (hf c hc).2.2 cc.symm
    have : g' = n := uc hG (fun e => hac (inj ha hc e)) ga gc na (ec ▸ nc.symm)
    subst this
    exact F2 hn ha hb hab (hf a ha).1 hb' na.symm (hf a ha).2.2.symm nb.symm bb'.symm
      ((d2 g' hn).1 (mem_sdiff.1 hg).1)
  have hOm : ∀ {g o}, o ∈ G.neighborFinset g ∩ L.image f ↔ ∃ l ∈ L, G.Adj g (f l) ∧ f l = o := by
    intro g o
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_image]
    exact ⟨fun ⟨h1, l, hl, e⟩ => ⟨l, hl, e ▸ h1, e⟩, fun ⟨l, hl, h1, e⟩ => ⟨e ▸ h1, l, hl, e⟩⟩
  refine no_oval hG d1 (O := L.image f) ?_ (by rw [card_image_of_injOn inj, hL8])
    (mem_sdiff.2 ⟨hx, hxD⟩) ?_ ?_ ?_
  · intro o ho
    obtain ⟨l, hl, rfl⟩ := mem_image.1 ho
    exact mem_sdiff.2 ⟨(hf l hl).1, (hf l hl).2.1⟩
  · intro ho
    obtain ⟨l, hl, e⟩ := mem_image.1 ho
    exact fx l hl e
  · intro g hg
    by_contra hlt
    have : 2 < #(G.neighborFinset g ∩ L.image f) := by unfold dg at hlt; omega
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 this
    obtain ⟨a', ha', ga, rfl⟩ := hOm.1 ha
    obtain ⟨b', hb', gb, rfl⟩ := hOm.1 hb
    obtain ⟨c', hc', gc, rfl⟩ := hOm.1 hc
    exact B g hg a' ha' b' hb' c' hc' (fun e => hab (by rw [e])) (fun e => hac (by rw [e]))
      (fun e => hbc (by rw [e])) ga gb gc
  · intro g hg hgx
    by_contra hlt
    have : 1 < #(G.neighborFinset g ∩ L.image f) := by unfold dg at hlt; omega
    obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.1 this
    obtain ⟨a', ha', ga, rfl⟩ := hOm.1 ha
    obtain ⟨b', hb', gb, rfl⟩ := hOm.1 hb
    exact A g hg hgx a' ha' b' hb' (fun e => hab (by rw [e])) ga gb

section two
variable (h : Space G C Ds) (k : Space G E Es) (hd : Disjoint E C)
include h k hd

/-- The eight lines of `E` in a plane of `C` are the eight lines of `E` at one of its points. -/
theorem apex {D : Finset V} (hD : D ∈ Ds) : ∃ c ∈ C \ D, ∀ l ∈ E, l ∈ D ↔ G.Adj l c := by
  have nEC : ∀ {x}, x ∈ E → x ∉ C := fun hx hC => disjoint_left.1 hd hx hC
  have hne : E ≠ C := by
    rintro rfl
    have := disjoint_self.1 hd
    have h1 := k.card
    rw [this] at h1; simp at h1
  have h0 : E ∩ C = ∅ := disjoint_iff_inter_eq_empty.1 hd
  have hb := form hG h k.ind k.card hne hD
  rw [h0] at hb
  simp only [empty_sdiff, card_empty] at hb
  have hp := plane_of_overlap hG h.ind (h.indD D hD) h.card (h.cardD D hD) (h.meet D hD)
  set T := E ∩ (D \ C) with hT
  have hT8 : #T = 8 := by omega
  have hDE : D ∩ E = T := by
    ext x; simp only [hT, mem_inter, mem_sdiff]
    exact ⟨fun hx => ⟨hx.2, hx.1, nEC hx.2⟩, fun hx => ⟨hx.2.1, hx.1⟩⟩
  have hDne : D ≠ E := by rintro rfl; have e := congrArg card hDE; rw [inter_self, k.card, hT8] at e; omega
  obtain ⟨a, b, ha, hb', hab⟩ := one_lt_card_iff.1 (by omega : 1 < #T)
  have hTE : T ⊆ E := inter_subset_left
  have hTL : T ⊆ D \ C := inter_subset_right
  obtain ⟨c, hc, -⟩ := hp.symm.one_line hG (hTL ha) (hTL hb') hab
  have hcC := (mem_sdiff.1 hc.1).1
  have hcE : c ∉ E := fun hE => nEC hE hcC
  -- a plane of `E` meets `T` in one or eight
  have one8 : ∀ F ∈ Es, 1 ≤ #(T \ F) ∧ (#(T \ F) ≠ 1 → T \ F = T) := fun F hF => by
    have := form hG k (h.indD D hD) (h.cardD D hD) hDne hF
    rw [hDE, hT8] at this
    have hle : #(T \ F) ≤ 8 := hT8 ▸ card_le_card sdiff_subset
    exact ⟨by omega, fun hn => eq_of_subset_of_card_le sdiff_subset (by omega)⟩
  set N := G.neighborFinset c ∩ E with hN
  have hN8 : #N = 8 := by
    have := eight hG k.ind k.card hcE; unfold dg at this; exact_mod_cast this
  -- the eight planes through `a` and `b`
  have key : ∀ F ∈ Es, a ∉ F → b ∉ F → T ∪ N ⊆ E \ F := fun F hF haF hbF => by
    have q := plane_of_overlap hG k.ind (k.indD F hF) k.card (k.cardD F hF) (k.meet F hF)
    have e : T \ F = T := (one8 F hF).2 fun h1 => hab <|
      card_le_one.1 h1.le a (mem_sdiff.2 ⟨ha, haF⟩) b (mem_sdiff.2 ⟨hb', hbF⟩)
    obtain ⟨g, hg, -⟩ := q.one_line hG (mem_sdiff.2 ⟨hTE ha, haF⟩) (mem_sdiff.2 ⟨hTE hb', hbF⟩) hab
    have : g = c := uc hG hab hg.2.1 hg.2.2 hc.2.1 hc.2.2
    subst this
    refine union_subset ?_ fun y hy => ?_
    · rw [← e]; exact sdiff_subset_sdiff hTE subset_rfl
    · rw [hN, mem_inter, SimpleGraph.mem_neighborFinset] at hy
      exact IsPlane.sub hG q k.ind k.card sdiff_subset hg.1 hcE hy.2 hy.1
  have h8 := k.two a (hTE ha) b (hTE hb') hab
  obtain ⟨F, F', hF, hF', hFF⟩ := one_lt_card_iff.1 (by rw [h8]; norm_num :
    1 < #{D ∈ Es | a ∉ D ∧ b ∉ D})
  rw [mem_filter] at hF hF'
  have hU : #(T ∪ N) ≤ 8 := by
    have h1 := (third_294 hG k.ind (k.indD F hF.1) k.card (k.cardD F hF.1) (k.meet F hF.1)
      (k.indD F' hF'.1) (k.cardD F' hF'.1) (by
        rintro rfl; exact hF'.2.1 (hTE ha)) hFF.symm).2
    have h2 := card_le_card (subset_inter (key F hF.1 hF.2.1 hF.2.2) (key F' hF'.1 hF'.2.1 hF'.2.2))
    have h3 := card_sdiff_add_card_inter (E \ F) F'
    have h4 := card_sdiff_add_card_inter (E ∩ F) F'
    have h5 := card_sdiff_add_card_inter (E \ F') F
    have h6 := card_sdiff_add_card_inter E F'
    have h7 := card_sdiff_add_card_inter E F
    have m1 := k.meet F hF.1
    have m2 := k.meet F' hF'.1
    have e1 : (E ∩ F) ∩ F' = F' ∩ (E ∩ F) := inter_comm _ _
    have e2 : (E \ F) \ F' = E \ F ∩ (E \ F') := by ext; simp; tauto
    have e3 : (E \ F') ∩ F = (E ∩ F) \ F' := by ext; simp; tauto
    have e4 : (E \ F') \ F = (E \ F) \ F' := by ext; simp; tauto
    rw [e1] at h4; rw [e3, e4] at h5
    rw [← e2] at h2
    have := k.card
    omega
  have e1 : T = T ∪ N := eq_of_subset_of_card_le subset_union_left (by omega)
  have e2 : N = T ∪ N := eq_of_subset_of_card_le subset_union_right (by omega)
  refine ⟨c, hc.1, fun l hl => ?_⟩
  have e3 : l ∈ T ↔ l ∈ N := by rw [e1.trans e2.symm]
  rw [hT, hN] at e3
  simp only [mem_inter, mem_sdiff, SimpleGraph.mem_neighborFinset, hl, nEC hl] at e3
  rw [G.adj_comm]; tauto

theorem pol_of_space : Pol G C E := by
  have nEC : ∀ {x}, x ∈ E → x ∉ C := fun hx hC => disjoint_left.1 hd hx hC
  have hpl := fun D (hD : D ∈ Ds) =>
    plane_of_overlap hG h.ind (h.indD D hD) h.card (h.cardD D hD) (h.meet D hD)
  have : Nonempty V := Fintype.card_pos_iff.1 (by rw [hG.card]; norm_num)
  choose! p hp1 hp2 using fun D (hD : D ∈ Ds) => apex hG h k hd hD
  -- different planes have different points
  have inj : Set.InjOn p Ds := fun D hD D' hD' e => by
    by_contra hne
    have q1 := hp2 D hD
    have q2 := hp2 D' hD'
    rw [e] at q1
    have hcE : p D' ∉ E := fun hE => nEC hE (mem_sdiff.1 (hp1 D' hD')).1
    have h8 := eight hG k.ind k.card hcE
    obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.1 (by unfold dg at h8; omega :
      1 < #(G.neighborFinset (p D') ∩ E))
    simp only [mem_inter, SimpleGraph.mem_neighborFinset] at ha hb
    have a1 := (q1 a ha.2).2 ha.1.symm
    have a2 := (q2 a ha.2).2 ha.1.symm
    have b1 := (q1 b hb.2).2 hb.1.symm
    have b2 := (q2 b hb.2).2 hb.1.symm
    have hDC : D ≠ C := by
      rintro rfl; have := h.meet D hD; rw [inter_self, h.card] at this; omega
    have f := form hG h (h.indD D hD) (h.cardD D hD) hDC hD'
    have f1 := h.meet D hD
    rw [inter_comm] at f1
    have f2 : 2 ≤ #(D ∩ (D' \ C)) := by
      have : 1 < #(D ∩ (D' \ C)) := one_lt_card_iff.2 ⟨a, b, by simp [a1, a2, nEC ha.2],
        by simp [b1, b2, nEC hb.2], hab⟩
      omega
    have t := (third_294 hG h.ind (h.indD D' hD') h.card (h.cardD D' hD') (h.meet D' hD')
      (h.indD D hD) (h.cardD D hD) hDC hne).2
    have f3 := card_sdiff_add_card_inter (D ∩ C) D'
    rw [inter_assoc] at f3
    omega
  have sur : ∀ x ∈ C, ∃ D ∈ Ds, p D = x := fun x hx => by
    have : Ds.image p = C := eq_of_subset_of_card_le
      (image_subset_iff.2 fun D hD => (mem_sdiff.1 (hp1 D hD)).1)
      (by rw [card_image_of_injOn inj, h.card, h.planes])
    rw [← this] at hx
    exact mem_image.1 hx
  refine ⟨h.ind, h.card, k.ind, k.card, hd.symm, fun x hx => ?_⟩
  obtain ⟨D, hD, rfl⟩ := sur x hx
  have hq := hpl D hD
  have hxP := hp1 D hD
  have one : ∀ l ∈ E, ¬ G.Adj l (p D) → dg G (C \ D) l = 1 := fun l hl hn => by
    have : l ∉ C ∪ D := by
      rw [mem_union, not_or]; exact ⟨nEC hl, fun h' => hn ((hp2 D hD l hl).1 h')⟩
    have := (outside_diff hG 7 8 (by norm_num) (by norm_num) h.ind (h.indD D hD)
      (by rw [h.card]; norm_num) (by rw [h.cardD D hD]; norm_num) (by norm_num) (by norm_num)
      (by rw [h.meet D hD]; norm_num) this).1
    linarith
  refine ⟨D, (mem_sdiff.1 hxP).2, hq, hp2 D hD, fun y hy hyx => ⟨fun hyD => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨g, hg, -⟩ := hq.one_line hG hxP (mem_sdiff.2 ⟨hy, hyD⟩) hyx.symm
    refine ⟨g, ?_, hg.2⟩
    -- all eight lines of the plane at its point are in `E`
    have hcE : p D ∉ E := fun hE => nEC hE (mem_sdiff.1 hxP).1
    have h8 := eight hG k.ind k.card hcE
    have e : dg G (E ∩ (D \ C)) (p D) = 8 := by
      rw [← h8]; unfold dg; congr 2
      ext l
      simp only [mem_inter, mem_sdiff, SimpleGraph.mem_neighborFinset]
      exact ⟨fun z => ⟨z.1, z.2.1⟩, fun z => ⟨z.1, z.2, (hp2 D hD l z.2).2 z.1.symm, nEC z.2⟩⟩
    exact (mem_inter.1 (dg_all inter_subset_right e (hq.lines _ hxP) hg.1 hg.2.1.symm)).1
  · rintro ⟨l, hl, h1, h2⟩
    exact (mem_sdiff.1 (IsPlane.sub hG hq h.ind h.card sdiff_subset
      (mem_sdiff.2 ⟨(hp2 D hD l hl).2 h1, nEC hl⟩) (nEC hl) hy h2)).2
  · intro l hl hn y hy z hz hyD hzD h1 h2
    have := one l hl hn
    unfold dg at this
    exact card_le_one.1 (by omega : #(G.neighborFinset l ∩ (C \ D)) ≤ 1) y (by simp [h1, hy, hyD]) z
      (by simp [h2, hz, hzD])
  · intro l hl hn
    have := one l hl hn
    obtain ⟨y, hy⟩ : (G.neighborFinset l ∩ (C \ D)).Nonempty := card_pos.1 (by unfold dg at this; omega)
    simp only [mem_inter, mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
    exact ⟨y, hy.2.1, hy.2.2, hy.1⟩

end two

/-- **A Moore graph of degree 57 has at most one 400-set of this kind.** -/
theorem space_unique (h : Space G C Ds) (k : Space G E Es) : E = C := by
  by_contra hne
  have hd := disjoint_of_space hG h k hne
  exact (pol_of_space hG h k hd).false hG (pol_of_space hG k h hd.symm)

end SpaceSets
