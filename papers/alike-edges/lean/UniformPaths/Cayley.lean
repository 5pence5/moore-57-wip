import UniformPaths.Normal

/-!
# Cayley graphs whose connection set contains a large conjugacy class of a normal simple subgroup

Besides `PathCover a`, one more published theorem is a hypothesis: `ClassWidth c`, which follows
from the theorem of Liebeck and Shalev (2001) on conjugacy classes of simple groups.
-/

open Finset Classical

namespace UniformPaths

/-- **A rich normal part is enough.** -/
theorem normal_hamiltonian {a : ℕ} (h : PathCover a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Γ : Type) [Group Γ] [Fintype Γ] (N : Subgroup Γ) [N.Normal]
      (G : SimpleGraph Γ) (H : SimpleGraph N) (S : Set Γ) (d : ℕ) (γ ε : ℝ),
      (∀ g, ∀ s ∈ S, s ≠ 1 → G.Adj g (g * s)) → Subgroup.closure S = ⊤ →
      (∀ (g : Γ) (m n : N), H.Adj m n → G.Adj (g * m) (g * n)) →
      H.IsRegularOfDegree d → 0 < γ → γ ≤ 1 → 0 < ε → ε ≤ 1 → Expands H d γ →
      FarFromBipartite H d ε → 2 ≤ Fintype.card Γ →
      C * (Real.log (Fintype.card Γ) ^ 2 / (γ * ε)) ^ (a + 1) ≤ d → G.IsHamiltonian := by
  obtain ⟨C, hC, hp⟩ := h
  refine ⟨3 * 5 ^ a * C + 40 * 3 ^ a, by positivity, ?_⟩
  intro Γ _ _ N _ G H S d γ ε hS hgen hH hd hγ hγ1 hε hε1 hex hfar hcard hle
  set l := Real.log (Fintype.card Γ) with hl
  have hl2 : (2 : ℝ) / 3 ≤ l := by
    have h1 : Real.log 2 ≤ l := Real.log_le_log (by norm_num) (by exact_mod_cast hcard)
    have := Real.log_two_gt_d9; linarith
  have hl0 : 0 < l := by linarith
  have hge : 0 < γ * ε := by positivity
  have hge1 : γ * ε ≤ 1 := by nlinarith
  set z := l ^ 2 / (γ * ε) with hz
  have hz1 : l ^ 2 ≤ z := by rw [hz, le_div_iff₀ hge]; nlinarith [sq_nonneg l]
  have hz3 : 1 ≤ 3 * z := by nlinarith
  have hz0 : 0 < z := by linarith
  have hza : 1 ≤ 3 ^ a * z ^ a := by rw [← mul_pow]; exact one_le_pow₀ hz3
  have b1 : 5 ^ a * C * z ^ a ≤ d := by
    refine le_trans ?_ hle
    have e : (3 * 5 ^ a * C + 40 * 3 ^ a) * z ^ (a + 1)
        = 5 ^ a * C * z ^ a * (3 * z) + 40 * (3 ^ a * z ^ a) * z := by rw [pow_succ]; ring
    rw [e]
    have h1 : 5 ^ a * C * z ^ a * 1 ≤ 5 ^ a * C * z ^ a * (3 * z) := by gcongr
    have h2 : 0 ≤ 40 * (3 ^ a * z ^ a) * z := by positivity
    linarith
  have b2 : 40 * z ≤ d := by
    refine le_trans ?_ hle
    have e : (3 * 5 ^ a * C + 40 * 3 ^ a) * z ^ (a + 1)
        = 5 ^ a * C * z ^ a * (3 * z) + 40 * z * (3 ^ a * z ^ a) := by rw [pow_succ]; ring
    rw [e]
    have h1 : 40 * z * 1 ≤ 40 * z * (3 ^ a * z ^ a) := by gcongr
    have h2 : 0 ≤ 5 ^ a * C * z ^ a * (3 * z) := by positivity
    linarith
  have b3 : 20 * l ≤ d := by
    have : l ≤ 2 * z := by nlinarith
    linarith
  have hdN : d + 1 ≤ Fintype.card N := by
    rw [← hd 1]; exact H.degree_lt_card_verts 1
  have hd12 : 13 ≤ d := by
    have : (13 : ℝ) < d + 1 := by linarith
    have : 13 < d + 1 := by exact_mod_cast this
    omega
  have tl : ∀ t : ℕ, 2 ^ t ≤ Fintype.card Γ → (1 : ℝ) + 2 * t ≤ 5 * l := by
    intro t ht
    have h1 : Real.log ((2 : ℝ) ^ t) ≤ l :=
      Real.log_le_log (by positivity) (by exact_mod_cast ht)
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_gt_d9
    have h3 : (t : ℝ) * (2 / 3) ≤ t * Real.log 2 := by gcongr; linarith
    linarith
  refine normal_join N G H S hS hgen hH ?_ (by omega) ?_ ?_
  · obtain ⟨n, hn⟩ := (H.degree_pos_iff_exists_adj 1).1 (by rw [hd 1]; omega)
    exact ⟨1, n, hn⟩
  · intro t ht
    have h1 := tl t ht
    have : (4 * (1 + 2 * t) : ℝ) < Fintype.card N := by
      have : (d : ℝ) + 1 ≤ Fintype.card N := by exact_mod_cast hdN
      linarith
    exact_mod_cast this
  · intro ι _ _ s e hs he hse ht
    obtain ⟨t, ht1, ht2⟩ := ht
    refine hp N H d γ ε ι s e hd hγ hγ1 hε hε1 hex hfar hs he hse (le_trans ?_ b1)
    have h1 : (Fintype.card ι : ℝ) ≤ 5 * l :=
      le_trans (by exact_mod_cast ht2) (tl t ht1)
    have hN1 : 1 ≤ Fintype.card N := by omega
    have h2 : Real.log (Fintype.card N) ≤ l :=
      Real.log_le_log (by exact_mod_cast hN1) (by exact_mod_cast Fintype.card_subtype_le _)
    have h3 : 0 ≤ Real.log (Fintype.card N) := Real.log_natCast_nonneg _
    have h4 : Fintype.card ι * Real.log (Fintype.card N) / (γ * ε) ≤ 5 * z := by
      rw [hz, mul_div_assoc', div_le_div_iff_of_pos_right hge]
      calc _ ≤ 5 * l * l := by gcongr
        _ = _ := by ring
    calc C * (Fintype.card ι * Real.log (Fintype.card N) / (γ * ε)) ^ a ≤ C * (5 * z) ^ a := by
          gcongr
      _ = _ := by rw [mul_pow]; ring

section class_graph

variable {N : Type} [Group N]

/-- The Cayley graph of a set `S`: `g` is joined to `g s` and `g s⁻¹` for `s ∈ S`. -/
def cay (S : Set N) : SimpleGraph N where
  Adj g h := g ≠ h ∧ (g⁻¹ * h ∈ S ∨ h⁻¹ * g ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The conjugacy class of `x`. -/
def cls1 (x : N) : Set N := {y | ∃ g, y = g * x * g⁻¹}

/-- Left multiplication by `u` after conjugation by `g` is an automorphism. -/
def move (x u g : N) : cay (cls1 x) ≃g cay (cls1 x) where
  toFun z := u * (g * z * g⁻¹)
  invFun z := g⁻¹ * (u⁻¹ * z) * g
  left_inv z := by group
  right_inv z := by group
  map_rel_iff' := by
    intro z w
    have key : ∀ z w : N, (u * (g * z * g⁻¹))⁻¹ * (u * (g * w * g⁻¹)) ∈ cls1 x ↔
        z⁻¹ * w ∈ cls1 x := by
      intro z w
      have e : (u * (g * z * g⁻¹))⁻¹ * (u * (g * w * g⁻¹)) = g * (z⁻¹ * w) * g⁻¹ := by group
      rw [e]
      constructor
      · rintro ⟨h, hh⟩
        refine ⟨g⁻¹ * h, ?_⟩
        have : z⁻¹ * w = g⁻¹ * (g * (z⁻¹ * w) * g⁻¹) * g := by group
        rw [this, hh]; group
      · rintro ⟨h, hh⟩; exact ⟨g * h, by rw [hh]; group⟩
    simp only [cay, Equiv.coe_fn_mk, key]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (by rw [h]), h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (by simpa using h), h2⟩

lemma class_edge {x u v : N} (h : (cay (cls1 x)).Adj u v) :
    ∃ g : cay (cls1 x) ≃g cay (cls1 x), (g 1 = u ∧ g x = v) ∨ (g 1 = v ∧ g x = u) := by
  obtain ⟨-, ⟨g, hg⟩ | ⟨g, hg⟩⟩ := h
  · refine ⟨move x u g, Or.inl ⟨?_, ?_⟩⟩
    · show u * (g * 1 * g⁻¹) = u; group
    · show u * (g * x * g⁻¹) = v; rw [← hg]; group
  · refine ⟨move x v g, Or.inr ⟨?_, ?_⟩⟩
    · show v * (g * 1 * g⁻¹) = v; group
    · show v * (g * x * g⁻¹) = u; rw [← hg]; group

lemma class_edgeTransitive (x : N) : EdgeTransitive (cay (cls1 x)) := by
  intro u v w z h1 h2
  obtain ⟨g, hg⟩ := class_edge h1
  obtain ⟨k, hk⟩ := class_edge h2
  refine ⟨g.symm.trans k, ?_⟩
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

variable [Fintype N]

lemma class_regular (x : N) [DecidableRel (cay (cls1 x)).Adj] :
    (cay (cls1 x)).IsRegularOfDegree ((cay (cls1 x)).degree 1) := by
  intro u
  have h := (move x u 1).degree_eq 1
  have e : move x u 1 1 = u := by show u * (1 * 1 * 1⁻¹) = u; group
  rw [e] at h; exact h

lemma class_le_degree {x : N} (hx : x ≠ 1) [DecidableRel (cay (cls1 x)).Adj] :
    #{y | y ∈ cls1 x} ≤ (cay (cls1 x)).degree 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_le_card fun y hy => ?_
  rw [SimpleGraph.mem_neighborFinset]
  have hy' : y ∈ cls1 x := by simpa using hy
  refine ⟨?_, Or.inl (by simpa using hy')⟩
  rintro rfl
  obtain ⟨g, hg⟩ := hy'
  apply hx
  have : x = g⁻¹ * (g * x * g⁻¹) * g := by group
  rw [this, ← hg]; group

omit [Fintype N] in
lemma walk_of_list {x : N} (hx : x ≠ 1) (l : List N) (hl : ∀ z ∈ l, z ∈ cls1 x) (u : N) :
    ∃ p : (cay (cls1 x)).Walk u (u * l.prod), p.length = l.length := by
  induction l generalizing u with
  | nil => exact ⟨SimpleGraph.Walk.nil.copy rfl (by simp), by rw [SimpleGraph.Walk.length_copy]; rfl⟩
  | cons z l ih =>
    obtain ⟨p, hp⟩ := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) (u * z)
    have hz := hl z List.mem_cons_self
    have hz1 : z ≠ 1 := by
      rintro rfl
      obtain ⟨g, hg⟩ := hz
      apply hx
      have : x = g⁻¹ * (g * x * g⁻¹) * g := by group
      rw [this, ← hg]; group
    have ha : (cay (cls1 x)).Adj u (u * z) := ⟨by simpa using hz1, Or.inl (by simpa using hz)⟩
    refine ⟨(SimpleGraph.Walk.cons ha p).copy rfl (by rw [List.prod_cons, mul_assoc]), ?_⟩
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons, hp, List.length_cons]

omit [Fintype N] in
/-- The Cayley graph of a class of a non-abelian simple group is not bipartite. -/
lemma class_not_bipartite [IsSimpleGroup N] (hab : ∃ g h : N, g * h ≠ h * g) {x : N} (hx : x ≠ 1)
    (gen : ∀ y : N, ∃ l : List N, (∀ z ∈ l, z ∈ cls1 x) ∧ l.prod = y) :
    ¬ (cay (cls1 x)).IsBipartite := by
  rintro ⟨col⟩
  let b : N → Bool := fun u => decide (col u = 0)
  have hb : ∀ u v, (cay (cls1 x)).Adj u v → b v = !b u := by
    intro u v h
    have := col.valid h
    simp only [b]
    generalize col u = p at this ⊢
    generalize col v = q at this ⊢
    revert p q; decide
  have hcls : ∀ z ∈ cls1 x, ∀ u, b (u * z) = !b u := by
    intro z hz u
    obtain ⟨p, hp⟩ := walk_of_list hx [z] (by simpa using hz) u
    have := p.adj_of_length_eq_one (by simpa using hp)
    exact hb _ _ (by simpa using this)
  -- each element keeps all colours or changes all colours
  have par : ∀ y : N, (∀ u, b (u * y) = b u) ∨ (∀ u, b (u * y) = !b u) := by
    intro y
    obtain ⟨l, hl, rfl⟩ := gen y
    induction l with
    | nil => left; intro u; simp
    | cons z l ih =>
      have hz := hcls z (hl z List.mem_cons_self)
      rcases ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) with h | h
      · right; intro u; rw [List.prod_cons, ← mul_assoc, h, hz]
      · left; intro u; rw [List.prod_cons, ← mul_assoc, h, hz, Bool.not_not]
  let K : Subgroup N :=
    { carrier := {y | ∀ u, b (u * y) = b u}
      one_mem' := by intro u; simp
      mul_mem' := by intro y z hy hz u; rw [← mul_assoc, hz, hy]
      inv_mem' := by intro y hy u; have := hy (u * y⁻¹); simpa using this.symm }
  have hKn : K.Normal := ⟨by
    intro y hy g u
    rw [← mul_assoc, ← mul_assoc]
    rcases par g⁻¹ with h | h
    · rw [h, hy]
      have := h (u * g); simpa using this.symm
    · rw [h, hy]
      have := h (u * g); simpa using this.symm⟩
  have hxK : x ∉ K := by
    intro h
    have h1 : b (1 * x) = b 1 := h 1
    have h2 : b (1 * x) = !b 1 := hcls x ⟨1, by group⟩ 1
    rw [h1] at h2; cases hh : b 1 <;> simp [hh] at h2
  rcases hKn.eq_bot_or_eq_top with hK | hK
  · -- two elements outside `K` have product in `K`
    have h2 : ∀ g h : N, g ≠ 1 → h ≠ 1 → g * h = 1 := by
      intro g h hg hh
      have out : ∀ y : N, y ≠ 1 → ∀ u, b (u * y) = !b u := by
        intro y hy
        refine (par y).resolve_left fun hyK => hy ?_
        have : y ∈ K := hyK
        rwa [hK, Subgroup.mem_bot] at this
      have : g * h ∈ K := by
        intro u; rw [← mul_assoc, out h hh, out g hg, Bool.not_not]
      rwa [hK, Subgroup.mem_bot] at this
    obtain ⟨g, h, hne⟩ := hab
    have hg : g ≠ 1 := by rintro rfl; simp at hne
    have hh : h ≠ 1 := by rintro rfl; simp at hne
    exact hne ((h2 g h hg hh).trans (h2 h g hh hg).symm)
  · exact hxK (hK ▸ Subgroup.mem_top x)

end class_graph

/-- **Assumption** (from Liebeck and Shalev, Annals of Mathematics 154, 2001). In a non-abelian
finite simple group `N`, every element is a product of at most `c log |N|` members of any given
conjugacy class other than `{1}`. -/
def ClassWidth (c : ℝ) : Prop :=
  ∀ (N : Type) [Group N] [Fintype N] [IsSimpleGroup N], (∃ g h : N, g * h ≠ h * g) →
    ∀ x : N, x ≠ 1 → ∀ y : N, ∃ l : List N, (∀ z ∈ l, z ∈ cls1 x) ∧ l.prod = y ∧
      (l.length : ℝ) ≤ c * Real.log (Fintype.card N)

/-- **Cayley graphs with a large conjugacy class of a normal simple subgroup.** Let `N` be a
non-abelian simple normal subgroup of `Γ`, and let `S` generate `Γ` and contain the conjugacy class
of `x ≠ 1` in `N`. If the class has at least `K (log |Γ|) ^ m` members, the Cayley graph of `S` has
a Hamilton cycle. Nothing is assumed about the rest of `S`. -/
theorem cayley_hamiltonian {a : ℕ} (h : PathCover a) {c : ℝ} (hw : ClassWidth c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Γ : Type) [Group Γ] [Fintype Γ] (N : Subgroup Γ) [N.Normal]
      [IsSimpleGroup N] (S : Set Γ) (x : N), (∃ g h : N, g * h ≠ h * g) → x ≠ 1 →
      (∀ y : N, y ∈ cls1 x → (y : Γ) ∈ S) → Subgroup.closure S = ⊤ →
      K * Real.log (Fintype.card Γ) ^ (4 * (a + 1)) ≤ #{y : N | y ∈ cls1 x} →
      (cay S).IsHamiltonian := by
  obtain ⟨C, hC, H⟩ := normal_hamiltonian h
  refine ⟨C * (9 * (|c| + 2) ^ 2) ^ (a + 1), by positivity, ?_⟩
  intro Γ _ _ N _ _ S x hab hx hxS hgen hle
  set A := cay (cls1 x) with hA
  have hcN : 2 ≤ Fintype.card N := by
    have : Nontrivial N := ⟨x, 1, hx⟩
    exact Fintype.one_lt_card
  have hcΓ : 2 ≤ Fintype.card Γ := hcN.trans (Fintype.card_subtype_le _)
  set l := Real.log (Fintype.card Γ) with hl
  have hl2 : (2 : ℝ) / 3 ≤ l := by
    have h1 : Real.log 2 ≤ l := Real.log_le_log (by norm_num) (by exact_mod_cast hcΓ)
    have := Real.log_two_gt_d9; linarith
  have hlN : Real.log (Fintype.card N) ≤ l :=
    Real.log_le_log (by positivity) (by exact_mod_cast Fintype.card_subtype_le _)
  have hlN0 : 0 ≤ Real.log (Fintype.card N) := Real.log_natCast_nonneg _
  have gen := hw N hab x hx
  -- diameter
  set D : ℕ := ⌊|c| * l⌋₊ + 1 with hDdef
  have hconn : A.Connected := by
    refine (SimpleGraph.connected_iff _).2 ⟨fun u v => ?_, ⟨1⟩⟩
    obtain ⟨L, h1, h2, -⟩ := gen (u⁻¹ * v)
    obtain ⟨p, -⟩ := walk_of_list hx L h1 u
    exact ⟨p.copy rfl (by rw [h2]; group)⟩
  have hdist : ∀ u v, A.dist u v ≤ D := by
    intro u v
    obtain ⟨L, h1, h2, h3⟩ := gen (u⁻¹ * v)
    obtain ⟨p, hp⟩ := walk_of_list hx L h1 u
    have h4 : A.dist u v ≤ L.length := by
      rw [← hp]
      have := SimpleGraph.dist_le (p.copy rfl (show u * L.prod = v by rw [h2]; group))
      simpa using this
    have h5 : (L.length : ℝ) ≤ |c| * l := by
      refine h3.trans ((mul_le_mul_of_nonneg_right (le_abs_self c) hlN0).trans ?_)
      gcongr
    have := Nat.le_floor h5
    omega
  have hreg := class_regular x
  have hdeg := class_le_degree hx
  set d := A.degree 1 with hd
  have hcls : 0 < #{y : N | y ∈ cls1 x} :=
    card_pos.2 ⟨x, by simp only [mem_filter, mem_univ, true_and]; exact ⟨1, by group⟩⟩
  have hd0 : 0 < d := hcls.trans_le hdeg
  have hnb : ¬ A.IsBipartite := class_not_bipartite hab hx fun y => by
    obtain ⟨L, h1, h2, -⟩ := gen y; exact ⟨L, h1, h2⟩
  have hsh := (class_edgeTransitive x).share
  have hDpos : (1 : ℝ) ≤ D := by rw [hDdef]; push_cast; linarith [(Nat.cast_nonneg ⌊|c| * l⌋₊ : (0 : ℝ) ≤ _)]
  have hnpos : (0 : ℝ) < Fintype.card N := by positivity
  have hex : Expands A d (1 / (3 * D)) := by
    have := expands_of_share (orb_coherent A) hsh le_rfl hconn hreg hd0 hdist (by omega)
    simpa using this
  have hfar : FarFromBipartite A d (1 / (2 * D + 1)) := by
    have := far_of_share (orb_coherent A) hsh le_rfl hconn hreg hd0 hdist hnb
    simpa using this
  have hDl : (D : ℝ) ≤ (|c| + 2) * l := by
    have h1 : (⌊|c| * l⌋₊ : ℝ) ≤ |c| * l := Nat.floor_le (by positivity)
    rw [hDdef]; push_cast; nlinarith
  refine H Γ N (cay S) A S d (1 / (3 * D)) (1 / (2 * D + 1)) ?_ hgen ?_ hreg (by positivity) ?_
    (by positivity) ?_ hex hfar hcΓ (le_trans ?_ (hle.trans (by exact_mod_cast hdeg)))
  · intro g s hs hs1
    exact ⟨by simpa using hs1, Or.inl (by simpa using hs)⟩
  · rintro g m n ⟨h1, h2⟩
    refine ⟨fun e => h1 (Subtype.ext (mul_left_cancel e)), h2.imp (fun h => ?_) (fun h => ?_)⟩
    · have := hxS _ h
      have e : (g * (m : Γ))⁻¹ * (g * n) = ((m⁻¹ * n : N) : Γ) := by push_cast; group
      rw [e]; exact this
    · have := hxS _ h
      have e : (g * (n : Γ))⁻¹ * (g * m) = ((n⁻¹ * m : N) : Γ) := by push_cast; group
      rw [e]; exact this
  · rw [div_le_one (by positivity)]; linarith
  · rw [div_le_one (by positivity)]; linarith
  · have e1 : l ^ 2 / (1 / (3 * (D : ℝ)) * (1 / (2 * D + 1))) = l ^ 2 * (3 * D * (2 * D + 1)) := by
      field_simp
    have e2 : l ^ 2 * (3 * D * (2 * D + 1)) ≤ 9 * (|c| + 2) ^ 2 * l ^ 4 := by
      have h1 : 3 * (D : ℝ) * (2 * D + 1) ≤ 9 * D ^ 2 := by nlinarith
      calc l ^ 2 * (3 * D * (2 * D + 1)) ≤ l ^ 2 * (9 * ((|c| + 2) * l) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
            gcongr
        _ = _ := by ring
    rw [e1, mul_assoc C, pow_mul l 4 (a + 1), ← mul_pow]
    gcongr

end UniformPaths
