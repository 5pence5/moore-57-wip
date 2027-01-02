/-
**No degree-57 Moore graph has a 400-set of space type, or there are two degree-57 Moore graphs.**
(working paper 68, `../../second-graph.tex`.)
-/
import SpaceSets.Exchange
import SpaceSets.Polarity
import OrderTwo.Involution

open Finset CocliqueOverlap

namespace SpaceSets

variable {V : Type*} [Fintype V] [DecidableEq V] {G G' : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableRel G'.Adj] {C : Finset V} {Ds : Finset (Finset V)}

/-- `f` permutes the lines and keeps adjacency. -/
def Keeps (G : SimpleGraph V) (C : Finset V) (f : V → V) : Prop :=
  (∀ l ∉ C, f l ∉ C) ∧ ∀ l ∉ C, ∀ m ∉ C, (G.Adj (f l) (f m) ↔ G.Adj l m)

/-- Points go to planes and planes to points. -/
def Dual (G : SimpleGraph V) (C : Finset V) (Ds : Finset (Finset V)) (f : V → V) : Prop :=
  Keeps G C f ∧ (∀ x ∈ C, ∃ D ∈ Ds, ∀ l ∉ C, (G.Adj l x ↔ f l ∈ D)) ∧
    ∀ D ∈ Ds, ∃ x ∈ C, ∀ l ∉ C, (l ∈ D ↔ G.Adj (f l) x)

/-- Points go to points and planes to planes. -/
def Auto (G : SimpleGraph V) (C : Finset V) (Ds : Finset (Finset V)) (f : V → V) : Prop :=
  Keeps G C f ∧ (∀ x ∈ C, ∃ y ∈ C, ∀ l ∉ C, (G.Adj l x ↔ G.Adj (f l) y)) ∧
    ∀ D ∈ Ds, ∃ D' ∈ Ds, ∀ l ∉ C, (l ∈ D ↔ f l ∈ D')

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Keeps.comp {f g : V → V} (hf : Keeps G C f) (hg : Keeps G C g) : Keeps G C (f ∘ g) :=
  ⟨fun l hl => hf.1 _ (hg.1 l hl), fun l hl m hm =>
    (hf.2 _ (hg.1 l hl) _ (hg.1 m hm)).trans (hg.2 l hl m hm)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Dual.comp {f g : V → V} (hf : Dual G C Ds f) (hg : Dual G C Ds g) : Auto G C Ds (f ∘ g) := by
  refine ⟨hf.1.comp hg.1, fun x hx => ?_, fun D hD => ?_⟩
  · obtain ⟨D, hD, h1⟩ := hg.2.1 x hx
    obtain ⟨y, hy, h2⟩ := hf.2.2 D hD
    exact ⟨y, hy, fun l hl => (h1 l hl).trans (h2 _ (hg.1.1 l hl))⟩
  · obtain ⟨x, hx, h1⟩ := hg.2.2 D hD
    obtain ⟨D', hD', h2⟩ := hf.2.1 x hx
    exact ⟨D', hD', fun l hl => (h1 l hl).trans (h2 _ (hg.1.1 l hl))⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Auto.comp {f g : V → V} (hf : Auto G C Ds f) (hg : Dual G C Ds g) : Dual G C Ds (f ∘ g) := by
  refine ⟨hf.1.comp hg.1, fun x hx => ?_, fun D hD => ?_⟩
  · obtain ⟨D, hD, h1⟩ := hg.2.1 x hx
    obtain ⟨y, hy, h2⟩ := hf.2.2 D hD
    exact ⟨y, hy, fun l hl => (h1 l hl).trans (h2 _ (hg.1.1 l hl))⟩
  · obtain ⟨x, hx, h1⟩ := hg.2.2 D hD
    obtain ⟨y, hy, h2⟩ := hf.2.1 x hx
    exact ⟨y, hy, fun l hl => (h1 l hl).trans (h2 _ (hg.1.1 l hl))⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Dual.pow {σ : Equiv.Perm V} (h : Dual G C Ds σ) (n : ℕ) :
    Auto G C Ds ⇑(σ ^ (2 * n)) ∧ Dual G C Ds ⇑(σ ^ (2 * n + 1)) := by
  have step : ∀ n, Auto G C Ds ⇑(σ ^ (2 * n)) → Dual G C Ds ⇑(σ ^ (2 * n + 1)) := fun n hn => by
    rw [pow_succ, Equiv.Perm.coe_mul]; exact hn.comp h
  induction n with
  | zero =>
    have : Auto G C Ds ⇑(σ ^ (2 * 0)) := ⟨⟨fun _ hl => hl, fun _ _ _ _ => Iff.rfl⟩,
      fun x hx => ⟨x, hx, fun _ _ => Iff.rfl⟩, fun D hD => ⟨D, hD, fun _ _ => Iff.rfl⟩⟩
    exact ⟨this, step 0 this⟩
  | succ n ih =>
    have : Auto G C Ds ⇑(σ ^ (2 * (n + 1))) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ, Equiv.Perm.coe_mul]
      exact ih.2.comp h
    exact ⟨this, step _ this⟩

variable (hG : G.IsSRGWith 3250 57 0 1)
include hG

theorem moore : OrderTwo.Moore G 57 :=
  ⟨hG.regular, fun h1 h2 h3 => no_triangle hG h1 h3 h2.symm, fun h1 h2 => common hG h1 h2,
    fun h h1 h2 h3 h4 => uc hG h h1 h2 h3 h4⟩

/-- A symmetry of order two would be one of the whole graph, and there is none. -/
theorem Auto.trivial (hC : G.IsIndepSet C) {ρ : V → V} (h : Auto G C Ds ρ) (h2 : ∀ v, ρ (ρ v) = v) :
    ∀ l ∉ C, ρ l = l := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by rw [hG.card]; norm_num)
  choose! y hy hl using h.2.1
  let θ : V → V := fun v => if v ∈ C then y v else ρ v
  have t1 : ∀ {v}, v ∈ C → θ v = y v := fun hv => by simp [θ, hv]
  have t2 : ∀ {v}, v ∉ C → θ v = ρ v := fun hv => by simp [θ, hv]
  have hθ : Function.Involutive θ := fun v => by
    by_cases hv : v ∈ C
    · rw [t1 hv, t1 (hy v hv)]
      refine (star_inj hG hC hv fun l hlC ha => ?_).symm
      have a1 := (hl v hv l hlC).1 ha
      have a2 := (hl _ (hy v hv) _ (h.1.1 l hlC)).1 a1
      rwa [h2] at a2
    · rw [t2 hv, t2 (h.1.1 v hv), h2]
  have hmap : ∀ a b, G.Adj (θ a) (θ b) ↔ G.Adj a b := fun a b => by
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
    · rw [t1 ha, t1 hb]
      exact iff_of_false (fun h' => hC (mem_coe.2 (hy a ha)) (mem_coe.2 (hy b hb)) h'.ne h')
        (fun h' => hC (mem_coe.2 ha) (mem_coe.2 hb) h'.ne h')
    · rw [t1 ha, t2 hb, G.adj_comm, ← hl a ha b hb, G.adj_comm]
    · rw [t2 ha, t1 hb, ← hl b hb a ha]
    · rw [t2 ha, t2 hb, h.1.2 a ha b hb]
  intro l hlC
  have := OrderTwo.no_involution G (moore hG) ⟨hθ.toPerm, fun {a b} => hmap a b⟩ hθ l
  rw [← t2 hlC]; exact this

/-- **No exchange of points and planes preserves the graph on the lines.** -/
theorem no_dual (h : Space G C Ds) {ψ : Equiv.Perm V} (hψ : ∀ v, ψ v ∉ C ↔ v ∉ C)
    (hd : Dual G C Ds ψ) : False := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by rw [hG.card]; norm_num)
  let σ : Equiv.Perm V := Equiv.Perm.ofSubtype (ψ.subtypePerm (p := fun v => v ∉ C) hψ)
  have s1 : ∀ l ∉ C, σ l = ψ l := fun l hl =>
    Equiv.Perm.ofSubtype_apply_of_mem (p := fun v => v ∉ C) _ hl
  have s2 : ∀ x ∈ C, σ x = x := fun x hx =>
    Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun v => v ∉ C) _ (not_not.2 hx)
  have hσ : Dual G C Ds σ := by
    refine ⟨⟨fun l hl => by rw [s1 l hl]; exact hd.1.1 l hl, fun l hl m hm => by
      rw [s1 l hl, s1 m hm]; exact hd.1.2 l hl m hm⟩, fun x hx => ?_, fun D hD => ?_⟩
    · obtain ⟨D, hD, h1⟩ := hd.2.1 x hx
      exact ⟨D, hD, fun l hl => by rw [s1 l hl]; exact h1 l hl⟩
    · obtain ⟨x, hx, h1⟩ := hd.2.2 D hD
      exact ⟨x, hx, fun l hl => by rw [s1 l hl]; exact h1 l hl⟩
  have fixC : ∀ n : ℕ, ∀ x ∈ C, (σ ^ n) x = x := fun n x hx => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, s2 x hx, ih]
  obtain ⟨a, m, ⟨k, hk⟩, hn⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos σ).ne'
  rcases a with _ | _ | a
  rotate_left 2
  · -- a symmetry of order two
    have e : σ ^ (2 * (2 ^ a * m)) = 1 := by
      ext v
      by_cases hv : v ∈ C
      · exact fixC _ v hv
      · refine Auto.trivial hG h.ind (hσ.pow (2 ^ a * m)).1 (fun v => ?_) v hv
        rw [← Equiv.Perm.mul_apply, ← pow_add, show 2 * (2 ^ a * m) + 2 * (2 ^ a * m) = orderOf σ by
          rw [hn]; ring, pow_orderOf_eq_one]; rfl
    have := Nat.le_of_dvd (by rw [hk]; positivity) (orderOf_dvd_of_pow_eq_one e)
    rw [hn] at this
    have p : 0 < 2 ^ a * m := by rw [hk]; positivity
    have : 2 ^ (a + 1 + 1) * m = 4 * (2 ^ a * m) := by ring
    omega
  all_goals
    have h1 : Dual G C Ds ⇑(σ ^ m) := by rw [hk]; exact (hσ.pow k).2
    have h2 : ∀ v, (σ ^ m) ((σ ^ m) v) = v := fun v => by
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have : orderOf σ ∣ m + m := by rw [hn]; exact (by first | exact ⟨1, by ring1⟩ | exact ⟨2, by ring1⟩)
      rw [orderOf_dvd_iff_pow_eq_one.1 this]; rfl
    choose! pl q1 q2 using h1.2.1
    exact Polarity.false ⟨h, h2, h1.1.1, h1.1.2, q1, q2⟩ hG

/-- **The exchanged graph is not isomorphic to the first one.** -/
theorem Exch.not_iso {β : V → Finset V} (h : Exch G G' C Ds β) : IsEmpty (G ≃g G') := by
  refine ⟨fun ψ => ?_⟩
  have hG' := h.srg hG
  have hs := h.space hG
  have hC : C.image ψ = C := space_unique hG' hs (h.sp.map ψ)
  have hi : Function.Injective ψ := ψ.injective
  have hv : ∀ v, ψ v ∈ C ↔ v ∈ C := fun v => by
    nth_rw 1 [← hC]; exact hi.mem_finset_image
  refine no_dual hG h.sp (ψ := ψ.toEquiv) (fun v => (hv v).not) ⟨⟨fun l hl => (hv l).not.2 hl, ?_⟩, ?_, ?_⟩
  · intro l hl m hm
    exact (h.same _ ((hv l).not.2 hl) _ ((hv m).not.2 hm)).symm.trans ψ.map_rel_iff
  · intro x hx
    exact ⟨β (ψ x), h.mem _ ((hv x).2 hx), fun l hl =>
      ψ.map_rel_iff.symm.trans (h.new _ ((hv x).2 hx) _ ((hv l).not.2 hl))⟩
  · intro D hD
    have hk := h.sp.map ψ
    rw [hC] at hk
    have hD' : D.image ψ ∈ Ds.image fun D => D.image ψ := mem_image_of_mem _ hD
    have := hs.all hG' (hk.indD _ hD') (hk.cardD _ hD') (by rw [inter_comm]; exact hk.meet _ hD')
    obtain ⟨p, hp, e⟩ := mem_image.1 this
    refine ⟨p, hp, fun l hl => ?_⟩
    rw [← hi.mem_finset_image, ← e, Exch.mem_old, G.adj_comm]
    have := (hv l).not.2 hl
    constructor
    · rintro (h' | h')
      · exact absurd h'.1 this
      · exact h'
    · exact Or.inr

/-- **Two graphs.** A Moore graph of degree 57 with a 400-set of space type is not the only one. -/
theorem two_graphs (h : Space G C Ds) : ∃ G' : SimpleGraph V, ∃ _ : DecidableRel G'.Adj,
    G'.IsSRGWith 3250 57 0 1 ∧ IsEmpty (G ≃g G') := by
  classical
  let e : C ≃ Ds := Finset.equivOfCardEq (h.card.trans h.planes.symm)
  let β : V → Finset V := fun x => if hx : x ∈ C then (e ⟨x, hx⟩ : Finset V) else ∅
  have hβ : ∀ {x} (hx : x ∈ C), β x = e ⟨x, hx⟩ := fun hx => by simp [β, hx]
  let G' : SimpleGraph V :=
    { Adj := fun a b => (a ∉ C ∧ b ∉ C ∧ G.Adj a b) ∨ (a ∈ C ∧ b ∉ C ∧ b ∈ β a) ∨
        (a ∉ C ∧ b ∈ C ∧ a ∈ β b)
      symm := ⟨fun a b => by
        rintro (⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩)
        · exact Or.inl ⟨a2, a1, a3.symm⟩
        · exact Or.inr (Or.inr ⟨a2, a1, a3⟩)
        · exact Or.inr (Or.inl ⟨a2, a1, a3⟩)⟩
      loopless := ⟨fun a => by
        rintro (⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩)
        · exact a3.ne rfl
        · exact a2 a1
        · exact a1 a2⟩ }
  have hE : Exch G G' C Ds β := by
    refine ⟨h, fun x hx => by rw [hβ hx]; exact (e _).2, fun x hx y hy hxy => ?_, fun l hl m hm => ?_,
      fun x hx l hl => ?_, fun x hx y hy => ?_⟩
    · rw [hβ hx, hβ hy] at hxy
      exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
    · simp [G', hl, hm]
    · simp [G', hl, hx]
    · simp [G', hx, hy]
  exact ⟨G', inferInstance, hE.srg hG, hE.not_iso hG⟩

end SpaceSets
