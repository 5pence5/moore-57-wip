import Trans.Block

/-!
# Getting ahead of the robber

`H` is a quotient of `G` with fibres of diameter at most `L`, and an abelian group `A` acts on `H` with
few orbits. Then a bounded number of cops can arrange that, at a time fixed in advance, one of them is
close to the place where the robber will be `Λ` steps later. The robber is not restricted.
-/

open Finset
open scoped Classical

namespace Cops

variable {V W A K : Type*} {G : SimpleGraph V} {H : SimpleGraph W} [CommGroup A] [MulAction A W]

/-- The quotient map and the action. -/
structure Quot (G : SimpleGraph V) (H : SimpleGraph W) (A K : Type*) [CommGroup A] [MulAction A W]
    (L I : ℕ) where
  π : V → W
  adj : ∀ x y, G.Adj x y → Step H (π x) (π y)
  lift : ∀ x w, H.Adj (π x) w → ∃ y, G.Adj x y ∧ π y = w
  fibre : ∀ x y, π x = π y → G.dist x y ≤ L
  act : ∀ (a : A) u v, H.Adj u v → H.Adj (a • u) (a • v)
  o : K → W
  orbit : ∀ u, ∃ (a : A) (k : K), a • o k = u
  near : ∀ k k', H.dist (o k) (o k') ≤ I
  onto : ∀ k, ∃ x, π x = o k

namespace Quot

variable {L I : ℕ} (S : Quot G H A K L I)
include S

lemma dist_smul (hH : H.Connected) (a : A) (u v : W) : H.dist (a • u) (a • v) = H.dist u v := by
  have h : ∀ (a : A) u v, H.dist (a • u) (a • v) ≤ H.dist u v := by
    intro a u v
    obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist u v
    let f : H →g H := ⟨fun u => a • u, fun h => S.act a _ _ h⟩
    have := SimpleGraph.dist_le (p.map f)
    rw [SimpleGraph.Walk.length_map, hp] at this
    exact this
  refine (h a u v).antisymm ?_
  have := h a⁻¹ (a • u) (a • v)
  simpa using this

/-- All vertices are moved about equally far. -/
lemma disp (hH : H.Connected) (a : A) (u v : W) :
    H.dist v (a • v) ≤ H.dist u (a • u) + 2 * I := by
  obtain ⟨c, k, rfl⟩ := S.orbit u
  obtain ⟨c', k', rfl⟩ := S.orbit v
  rw [smul_comm a c, smul_comm a c', S.dist_smul hH, S.dist_smul hH]
  have h1 := hH.dist_triangle (u := S.o k') (v := S.o k) (w := a • S.o k')
  have h2 := hH.dist_triangle (u := S.o k) (v := a • S.o k) (w := a • S.o k')
  rw [S.dist_smul hH] at h2
  have := S.near k k'
  have := S.near k' k
  omega

/-- The distance by which `a` moves the base vertex. -/
noncomputable def nm (k₀ : K) (a : A) : ℕ := H.dist (S.o k₀) (a • S.o k₀)

lemma nm_mul (hH : H.Connected) (k₀ : K) (a b : A) : S.nm k₀ (a * b) ≤ S.nm k₀ a + S.nm k₀ b := by
  have := hH.dist_triangle (u := S.o k₀) (v := a • S.o k₀) (w := (a * b) • S.o k₀)
  rw [mul_smul, S.dist_smul hH] at this
  simpa [nm, mul_smul] using this

lemma nm_div (hH : H.Connected) (k₀ : K) (a b : A) :
    H.dist (a • S.o k₀) (b • S.o k₀) = S.nm k₀ (a⁻¹ * b) := by
  rw [nm, ← S.dist_smul hH a (S.o k₀), smul_smul, mul_inv_cancel_left]

lemma nm_inv (hH : H.Connected) (k₀ : K) (a b : A) : S.nm k₀ (a⁻¹ * b) = S.nm k₀ (b⁻¹ * a) := by
  rw [← S.nm_div hH, ← S.nm_div hH, SimpleGraph.dist_comm]

/-- Every element is a product of `U` elements that move the base vertex only a little. -/
lemma split [Fintype W] (hH : H.Connected) (k₀ : K) {d : ℕ} (hd : 0 < d) : ∃ U, ∀ w : A, ∃ ζ : ℕ → A,
    ∏ i ∈ range U, ζ i = w ∧ ∀ i < U, S.nm k₀ (ζ i) ≤ d + 2 * I := by
  refine ⟨univ.sup (fun v => H.dist (S.o k₀) v) + 1, fun w => ?_⟩
  set U := univ.sup (fun v => H.dist (S.o k₀) v) + 1 with hU
  have hw : H.dist (S.o k₀) (w • S.o k₀) ≤ U * d := by
    have h1 := le_sup (f := fun v => H.dist (S.o k₀) v) (mem_univ (w • S.o k₀))
    have h2 : U * 1 ≤ U * d := Nat.mul_le_mul_left _ hd
    omega
  set v : ℕ → W := fun i => along hH (S.o k₀) (w • S.o k₀) (i * d) with hv
  have hvd : ∀ i, H.dist (v i) (v (i + 1)) ≤ d := by
    intro i
    have := dist_walk hH (along_step hH (S.o k₀) (w • S.o k₀)) (i * d) d
    rwa [show i * d + d = (i + 1) * d by ring] at this
  have hc : ∀ i, ∃ c : A, H.dist (v i) (c • S.o k₀) ≤ I ∧ (i = 0 → c = 1) ∧ (i = U → c = w) := by
    intro i
    by_cases h0 : i = 0
    · subst h0
      refine ⟨1, ?_, fun _ => rfl, fun h => by omega⟩
      simp [hv, along_zero]
    by_cases h1 : i = U
    · subst h1
      refine ⟨w, ?_, fun h => absurd h h0, fun _ => rfl⟩
      rw [hv]; dsimp only; rw [along_end hH hw]; simp
    · obtain ⟨c, k, hk⟩ := S.orbit (v i)
      refine ⟨c, ?_, fun h => absurd h h0, fun h => absurd h h1⟩
      rw [← hk, S.dist_smul hH]; exact S.near _ _
  choose c hc1 hc2 hc3 using hc
  refine ⟨fun i => c (i + 1) / c i, ?_, fun i _ => ?_⟩
  · rw [prod_range_div, hc2 0 rfl, hc3 U rfl, div_one]
  · dsimp only
    rw [div_eq_inv_mul, ← S.nm_div hH]
    have h1 := hH.dist_triangle (u := c i • S.o k₀) (v := v i) (w := c (i + 1) • S.o k₀)
    have h2 := hH.dist_triangle (u := v i) (v := v (i + 1)) (w := c (i + 1) • S.o k₀)
    have h3 := hc1 i
    rw [SimpleGraph.dist_comm] at h3
    have := hc1 (i + 1)
    have := hvd i
    omega

/-- A finite net, with the property used to bound its size. -/
lemma net [Fintype A] (hH : H.Connected) (k₀ : K) (R d : ℕ) : ∃ Z : Finset A,
    (∀ z ∈ Z, S.nm k₀ z ≤ R) ∧ (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → d < S.nm k₀ (z⁻¹ * z')) ∧
      ∀ a, S.nm k₀ a ≤ R → ∃ z ∈ Z, S.nm k₀ (z⁻¹ * a) ≤ d := by
  set F := (univ : Finset (Finset A)).filter fun Z => (∀ z ∈ Z, S.nm k₀ z ≤ R) ∧
    ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → d < S.nm k₀ (z⁻¹ * z') with hF
  obtain ⟨Z, hZ, hmax⟩ := exists_max_image F card ⟨∅, by simp [hF]⟩
  obtain ⟨h1, h2⟩ := (mem_filter.1 hZ).2
  refine ⟨Z, h1, h2, fun a ha => ?_⟩
  by_contra hno
  push Not at hno
  have haZ : a ∉ Z := fun h => by
    have := hno a h
    simp [nm] at this
  have := hmax (insert a Z) (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
  · rw [card_insert_of_notMem haZ] at this; omega
  · intro z hz
    rcases mem_insert.1 hz with rfl | hz
    exacts [ha, h1 z hz]
  · intro z hz z' hz' hne
    rcases mem_insert.1 hz with rfl | hz <;> rcases mem_insert.1 hz' with rfl | hz'
    · exact absurd rfl hne
    · rw [S.nm_inv hH]; exact hno z' (by assumption)
    · exact hno z (by assumption)
    · exact h2 z hz z' hz' hne

lemma dist_π (hG : G.Connected) (hH : H.Connected) (x y : V) : H.dist (S.π x) (S.π y) ≤ G.dist x y := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    have := hH.dist_triangle (u := S.π a) (v := S.π b) (w := S.π c)
    have := (S.adj _ _ h).dist_le
    rw [SimpleGraph.Walk.length_cons]; omega

lemma lift_dist (hG : G.Connected) (hH : H.Connected) (x : V) (w : W) :
    ∃ y, S.π y = w ∧ G.dist x y ≤ H.dist (S.π x) w := by
  obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist (S.π x) w
  rw [← hp]
  clear hp
  generalize hu : S.π x = u at p
  induction p generalizing x with
  | nil => exact ⟨x, hu, by simp⟩
  | @cons a b c h q ih =>
    subst hu
    obtain ⟨y, h1, h2⟩ := S.lift _ _ h
    obtain ⟨z, h3, h4⟩ := ih y h2
    refine ⟨z, h3, ?_⟩
    have := hG.dist_triangle (u := x) (v := y) (w := z)
    have := SimpleGraph.dist_eq_one_iff_adj.2 h1
    rw [SimpleGraph.Walk.length_cons]; omega

lemma dist_le (hG : G.Connected) (hH : H.Connected) (x y : V) :
    G.dist x y ≤ H.dist (S.π x) (S.π y) + L := by
  obtain ⟨z, h1, h2⟩ := S.lift_dist hG hH x (S.π y)
  have := hG.dist_triangle (u := x) (v := z) (w := y)
  have := S.fibre z y h1
  omega

/-- The size of a net, in terms of balls of `G`. -/
lemma card_net [Fintype V] (hG : G.Connected) (hH : H.Connected) (k₀ : K) {R d e b B : ℕ}
    (he : 2 * e ≤ d) (hb : ∀ x, b ≤ #(univ.filter fun y => G.dist x y ≤ e))
    (hB : ∀ x, #(univ.filter fun y => G.dist x y ≤ R + e) ≤ B) (Z : Finset A)
    (h1 : ∀ z ∈ Z, S.nm k₀ z ≤ R) (h2 : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → d < S.nm k₀ (z⁻¹ * z')) :
    #Z * b ≤ B := by
  obtain ⟨x, hx⟩ := S.onto k₀
  choose y hy1 hy2 using fun z : A => S.lift_dist hG hH x (z • S.o k₀)
  refine le_trans ?_ (hB x)
  have hdis : (Z : Set A).PairwiseDisjoint fun z => univ.filter fun v => G.dist (y z) v ≤ e := by
    intro z hz z' hz' hne
    rw [Function.onFun, disjoint_left]
    intro v hv hv'
    have a1 := (mem_filter.1 hv).2
    have a2 := (mem_filter.1 hv').2
    have a3 := hG.dist_triangle (u := y z) (v := v) (w := y z')
    have a4 := S.dist_π hG hH (y z) (y z')
    rw [hy1, hy1, S.nm_div hH] at a4
    have a5 := h2 z hz z' hz' hne
    rw [SimpleGraph.dist_comm (u := v)] at a3
    omega
  calc #Z * b ≤ ∑ z ∈ Z, #(univ.filter fun v => G.dist (y z) v ≤ e) := by
        rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun z _ => hb _
    _ = #(Z.biUnion fun z => univ.filter fun v => G.dist (y z) v ≤ e) := (card_biUnion hdis).symm
    _ ≤ _ := by
        refine card_le_card fun v hv => ?_
        obtain ⟨z, hz, hv⟩ := mem_biUnion.1 hv
        have a1 := (mem_filter.1 hv).2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have a2 := hG.dist_triangle (u := x) (v := y z) (w := v)
        have a3 := hy2 z
        rw [hx] at a3
        have := h1 z hz
        unfold nm at this
        omega

end Quot

/-- **Getting ahead** (Lemma 3.2 of the paper). Given `T₀`, with `F` cops, where `F b² ≤ |K|³ B²`, at a fixed
time `T ≥ T₀` some cop is within `d + 3 I + L` of the place where the robber will be at time `T + Λ`. Here `b` and `B`
are bounds for the sizes of small and of large balls. -/
theorem ahead [Fintype V] [Fintype W] [Fintype A] [Fintype K] [Nonempty K] {L I : ℕ}
    (S : Quot G H A K L I) (hG : G.Connected) (hH : H.Connected) {d m e Λ b B : ℕ}
    (T₀ : ℕ) (hd : 0 < d) (hdI : 2 * I ≤ d) (hm : 3 * d + 3 * I ≤ m) (he : 2 * e ≤ d)
    (hb : ∀ x, b ≤ #(univ.filter fun y => G.dist x y ≤ e))
    (hB : ∀ x, #(univ.filter fun y => G.dist x y ≤ Λ + m + 3 * I + e) ≤ B) :
    ∃ (F T : ℕ) (P : Fin F → Plan G), T₀ ≤ T ∧ F * b ^ 2 ≤ Fintype.card K ^ 3 * B ^ 2 ∧
      ∀ r : ℕ → V, (∀ t, Step G (r t) (r (t + 1))) →
        ∃ i, G.dist ((P i).pos T r) (r (T + Λ)) ≤ d + 3 * I + L := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  choose g kk hgk using S.orbit
  choose xo hxo using S.onto
  obtain ⟨U, hU⟩ := S.split hH k₀ hd
  choose ζ hζ1 hζ2 using hU
  obtain ⟨X, hX1, hX2, hX3⟩ := S.net hH k₀ (m + 3 * I) d
  obtain ⟨Z, hZ1, hZ2, hZ3⟩ := S.net hH k₀ (Λ + m + 3 * I) d
  have cX : #X * b ≤ B := S.card_net hG hH k₀ he hb
    (fun x => (card_le_card fun y hy => by
      simp only [mem_filter, mem_univ, true_and] at hy ⊢; omega).trans (hB x)) X hX1 hX2
  have cZ : #Z * b ≤ B := S.card_net hG hH k₀ he hb hB Z hZ1 hZ2
  have hnx : ∀ a, ∃ ξ, S.nm k₀ a ≤ m + 3 * I → ξ ∈ X ∧ S.nm k₀ (ξ⁻¹ * a) ≤ d := by
    intro a
    by_cases h : S.nm k₀ a ≤ m + 3 * I
    · obtain ⟨ξ, h1, h2⟩ := hX3 a h; exact ⟨ξ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose nx hnx using hnx
  -- the robber at the block ends, and the type of a block
  set u : (ℕ → V) → ℕ → W := fun r j => S.π (r (j * m)) with hu
  set ty : (ℕ → V) → ℕ → K × K × A := fun r j =>
    (kk (u r j), kk (u r (j + 1)), nx (g (u r (j + 1)) * (g (u r j))⁻¹)) with hty
  set cn : (K × K × A) → (ℕ → V) → ℕ → ℕ := fun τ r j =>
    min U #((range j).filter fun i => ty r i = τ) with hcn
  -- the offset
  set of : (K × K × A) → A → (ℕ → V) → ℕ → A := fun τ z r j =>
    (g (u r 0))⁻¹ * ((τ.2.2)⁻¹ ^ (cn τ r j) *
      ∏ i ∈ range (cn τ r j), ζ (z * g (u r 0) * τ.2.2 ^ U) i) with hof
  set p : K → (K × K × A) → A → ℕ → (ℕ → V) → W := fun k τ z j r =>
    if j = 0 then S.o k else of τ z r j • u r j with hp
  have hm0 : 0 < m := by omega
  have hu' : ∀ j r r', (∀ s ≤ j * m, r s = r' s) → ∀ i ≤ j, u r i = u r' i := by
    intro j r r' h i hi
    rw [hu]; dsimp only; rw [h _ (Nat.mul_le_mul_right _ hi)]
  have hplan : ∀ k τ z, ∃ P : Plan G, ∀ r,
      (∀ j, H.dist (p k τ z j r) (p k τ z (j + 1) r) ≤ m) →
        ∀ j, S.π (P.pos ((j + 1) * m) r) = p k τ z j r := by
    intro k τ z
    obtain ⟨q, h1, h2, h3, h4⟩ := blockPlan' hH hm0 (p k τ z) (fun _ _ => by simp [hp])
      (fun j r r' h => by
        have a := hu' j r r' h
        have a0 := a 0 (by omega)
        have hc : cn τ r j = cn τ r' j := by
          rw [hcn]; dsimp only
          congr 2
          refine filter_congr fun i hi => ?_
          rw [mem_range] at hi
          rw [hty]; dsimp only
          rw [a i (by omega), a (i + 1) (by omega)]
        rw [hp]; dsimp only
        rw [hof]; dsimp only
        rw [hc, a0, a j le_rfl])
    -- the cop starts over the base vertex of orbit `k` and waits there
    have hz : ∀ r, q 0 r = q 0 (fun _ => xo k) := fun r => by rw [h3, h3]; simp [hp]
    obtain ⟨y, hy, _⟩ := S.lift_dist hG hH (xo k) (q 0 fun _ => xo k)
    obtain ⟨P, b1, b2, _, b4⟩ := liftPlan (G := G) S.π S.lift q h1 h2 y (fun r => by rw [hz, hy])
    exact ⟨⟨P, b1, b2⟩, fun r hr j => by rw [b4]; exact h4 r hr j⟩
  choose P hP using hplan
  set Ty : Finset (K × K × A) := univ ×ˢ univ ×ˢ X with hTy
  set J := #Ty * U + T₀ with hJ
  set Ix : Finset (K × (K × K × A) × A) := univ ×ˢ Ty ×ˢ Z with hIx
  refine ⟨#Ix, (J + 1) * m, fun i => P (Ix.equivFin.symm i).1.1 (Ix.equivFin.symm i).1.2.1
    (Ix.equivFin.symm i).1.2.2, ?_, ?_, fun r hr => ?_⟩
  · have : (J + 1) * 1 ≤ (J + 1) * m := Nat.mul_le_mul_left _ hm0
    omega
  · have : #Ix = Fintype.card K ^ 3 * (#X * #Z) := by
      simp only [hIx, hTy, card_product, card_univ]; ring
    rw [this]
    calc _ = Fintype.card K ^ 3 * ((#X * b) * (#Z * b)) := by ring
      _ ≤ Fintype.card K ^ 3 * (B * B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul cX cZ)
      _ = _ := by ring
  have hπd : ∀ s n, H.dist (S.π (r s)) (S.π (r (s + n))) ≤ n := fun s n =>
    (S.dist_π hG hH _ _).trans (dist_walk hG hr s n)
  have hud : ∀ j, H.dist (u r j) (u r (j + 1)) ≤ m := by
    intro j
    have := hπd (j * m) m
    rwa [show j * m + m = (j + 1) * m by ring] at this
  have hoff : ∀ w k, H.dist w (g w • S.o k) ≤ I := by
    intro w k
    calc H.dist w (g w • S.o k) = H.dist (g w • S.o (kk w)) (g w • S.o k) := by rw [hgk]
      _ = H.dist (S.o (kk w)) (S.o k) := S.dist_smul hH _ _ _
      _ ≤ I := S.near _ _
  -- displacement between two vertices, read in the group
  have hgd : ∀ v w, S.nm k₀ (g w * (g v)⁻¹) ≤ H.dist v w + 3 * I := by
    intro v w
    have h1 := S.disp hH (g w * (g v)⁻¹) v (S.o k₀)
    have h2 : (g w * (g v)⁻¹) • v = g w • S.o (kk v) := by
      conv_lhs => rw [← hgk v]
      rw [smul_smul, hgk v]; simp
    have h3 := hoff w (kk v)
    have h4 := hH.dist_triangle (u := v) (v := w) (w := g w • S.o (kk v))
    rw [h2] at h1
    unfold Quot.nm
    omega
  have hnx' : ∀ j, (ty r j).2.2 ∈ X ∧
      S.nm k₀ ((ty r j).2.2⁻¹ * (g (u r (j + 1)) * (g (u r j))⁻¹)) ≤ d := by
    intro j
    exact hnx _ ((hgd _ _).trans (by have := hud j; omega))
  -- some type occurs `U` times
  obtain ⟨τ, hτ, hcount⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := range J) (t := Ty)
    (f := ty r) (n := U) (fun j _ => by simp [hTy, (hnx' j).1])
    ⟨ty r 0, by simp [hTy, (hnx' 0).1]⟩ (by rw [card_range]; omega)
  -- the place of the robber at the end
  set v := S.π (r ((J + 1) * m + Λ)) with hv
  obtain ⟨z, hz, hzd⟩ := hZ3 (g v * (g (u r J))⁻¹) (by
    have h1 := hgd (u r J) v
    have h2 := hπd (J * m) (m + Λ)
    rw [show J * m + (m + Λ) = (J + 1) * m + Λ by ring] at h2
    change H.dist (u r J) v ≤ _ at h2
    omega)
  have hmem : (kk (u r 0), τ, z) ∈ Ix := by simp [hIx, hτ, hz]
  refine ⟨Ix.equivFin ⟨_, hmem⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  have hp0 : ∀ j, p (kk (u r 0)) τ z j r = of τ z r j • u r j := by
    intro j
    rw [hp]; dsimp only
    split_ifs with h
    · subst h
      rw [hof]; dsimp only
      have : cn τ r 0 = 0 := by simp [hcn]
      rw [this]
      conv_rhs => rw [← hgk (u r 0)]
      rw [smul_smul, hgk (u r 0)]; simp
    · rfl
  have hstep : ∀ j, H.dist (p (kk (u r 0)) τ z j r) (p (kk (u r 0)) τ z (j + 1) r) ≤ m := by
    intro j
    rw [hp0, hp0]
    have hcs : #((range (j + 1)).filter fun i => ty r i = τ) =
        #((range j).filter fun i => ty r i = τ) + if ty r j = τ then 1 else 0 := by
      rw [range_add_one, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]
      · rfl
    by_cases hc : cn τ r (j + 1) = cn τ r j
    · have : of τ z r (j + 1) = of τ z r j := by rw [hof]; dsimp only; rw [hc]
      rw [this, S.dist_smul hH]; exact hud j
    · have hT : ty r j = τ := by
        by_contra h
        rw [ite_eq_right h] at hcs
        exact hc (by rw [hcn]; dsimp only; rw [hcs]; rfl)
      rw [ite_eq_left hT] at hcs
      have hc1 : cn τ r (j + 1) = cn τ r j + 1 ∧ cn τ r j < U := by
        rw [hcn] at hc ⊢; dsimp only at hc ⊢; rw [hcs] at hc ⊢; omega
      set c := cn τ r j
      set y := ζ (z * g (u r 0) * τ.2.2 ^ U) c with hy
      have hof1 : of τ z r (j + 1) = of τ z r j * (τ.2.2⁻¹ * y) := by
        rw [hof]; dsimp only
        rw [hc1.1, prod_range_succ, pow_succ]
        rw [mul_mul_mul_comm, ← mul_assoc]
      have hy2 : S.nm k₀ y ≤ d + 2 * I := hζ2 _ _ hc1.2
      have hη := (hnx' j).2
      rw [hT] at hη
      set η := τ.2.2⁻¹ * (g (u r (j + 1)) * (g (u r j))⁻¹) with hηd
      have hrew : of τ z r (j + 1) • u r (j + 1) =
          of τ z r j • (y * η) • g (u r j) • S.o (kk (u r (j + 1))) := by
        rw [hof1]
        conv_lhs => rw [← hgk (u r (j + 1))]
        rw [smul_smul, smul_smul, smul_smul, hηd]
        congr 1
        simp only [mul_assoc, inv_mul_cancel, mul_one]
        rw [mul_left_comm y]
      rw [hrew, S.dist_smul hH]
      have t1 := hH.dist_triangle (u := u r j) (v := (y * η) • u r j)
        (w := (y * η) • g (u r j) • S.o (kk (u r (j + 1))))
      rw [S.dist_smul hH] at t1
      have t2 : H.dist (u r j) (g (u r j) • S.o (kk (u r (j + 1)))) ≤ I := hoff _ _
      have t3 := S.disp hH (y * η) (S.o k₀) (u r j)
      have t4 := S.nm_mul hH k₀ y η
      unfold Quot.nm at t4 hy2 hη
      omega
  have hfin := hP (kk (u r 0)) τ z r hstep J
  rw [hp0] at hfin
  have hofz : of τ z r J = z := by
    have : cn τ r J = U := by rw [hcn]; dsimp only; exact min_eq_left hcount
    rw [hof]; dsimp only
    rw [this, hζ1, inv_pow]
    rw [mul_comm (z * g (u r 0)), inv_mul_cancel_left, mul_comm z, inv_mul_cancel_left]
  rw [hofz] at hfin
  refine (S.dist_le hG hH _ _).trans ?_
  rw [hfin, ← hv]
  set w := g v * (g (u r J))⁻¹ with hw
  have h1 : H.dist (w • u r J) v ≤ I := by
    have h2 : w • u r J = g v • S.o (kk (u r J)) := by
      conv_lhs => rw [← hgk (u r J)]
      rw [smul_smul, hw]; simp
    rw [h2, SimpleGraph.dist_comm]; exact hoff _ _
  have h2 := S.disp hH (z⁻¹ * w) (S.o k₀) (u r J)
  have h3 : H.dist (z • u r J) (w • u r J) = H.dist (u r J) ((z⁻¹ * w) • u r J) := by
    rw [← S.dist_smul hH z (u r J), smul_smul, mul_inv_cancel_left]
  have h4 := hH.dist_triangle (u := z • u r J) (v := w • u r J) (w := v)
  unfold Quot.nm at hzd
  omega

end Cops
