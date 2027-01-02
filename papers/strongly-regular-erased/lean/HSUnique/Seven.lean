import HSUnique.Frame
import HSUnique.Graph
/-! # Coordinates at degree 7

Degree 7 is used twice: there are `k - 2 = 5` pentagrams, as many as places on the pentagon, and a far
vertex has `k - 5 = 2` far neighbours. -/
set_option linter.unusedSectionVars false
namespace HSUnique
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- `x` is not adjacent to the pentagon `c`. -/
abbrev Fr (G : SimpleGraph V) (c : F → V) (x : V) : Prop := ∀ i, ¬ G.Adj x (c i)

namespace Frame

section anyk
variable {B : Type*} {c : F → V} {E : B → F → V} (hG : Moore G k) (h : Frame G B c E)
include hG h

theorem fr_ne {x : V} (hx : Fr G c x) : ∀ i, x ≠ c i := by
  rintro i rfl; exact hx _ (h.cc i)

theorem fr_ne_e {x : V} (hx : Fr G c x) : ∀ b i, x ≠ E b i := by
  rintro b i rfl; exact hx _ (h.ec b i)

/-- A far vertex has `k - 5` far neighbours. -/
theorem far_nbrs {x : V} (hx : Fr G c x) :
    (Finset.univ.filter fun y => G.Adj x y ∧ Fr G c y).card + 5 = k := by
  have hs : ∀ i, G.Adj (hG.cn x (c i)) x ∧ G.Adj (hG.cn x (c i)) (c i) := fun i =>
    hG.cn_spec (h.fr_ne hG hx i) (hx i)
  have e : (Finset.univ.filter fun y => G.Adj x y ∧ ¬ Fr G c y) =
      Finset.univ.image fun i => hG.cn x (c i) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_forall, not_not]
    constructor
    · rintro ⟨h1, i, h2⟩; exact ⟨i, hG.cn_eq (h.fr_ne hG hx i) h1.symm h2⟩
    · rintro ⟨i, rfl⟩; exact ⟨(hs i).1.symm, i, (hs i).2⟩
  have inj : Function.Injective fun i => hG.cn x (c i) := by
    intro i j e
    simp only at e
    have h1 := (hs i).2
    have h2 := (hs j).2
    rw [← e] at h2
    by_contra hne
    have n : c i ≠ c j := fun e => hne (h.cne hG e)
    have key : ∃ l, G.Adj (c l) (c i) ∧ G.Adj (c l) (c j) ∨ G.Adj (c i) (c j) := by
      rcases diff5 i j with r | r | r | r | r
      · exact (hne r.symm).elim
      · exact ⟨i, .inr (r ▸ h.cc i)⟩
      · exact ⟨i, .inr (r ▸ (h.cc j).symm)⟩
      · refine ⟨i + 1, .inl ⟨(h.cc i).symm, ?_⟩⟩
        have := h.cc (i + 1); rwa [show i + 1 + 1 = j by rw [r]; ring] at this
      · refine ⟨j + 1, .inl ⟨?_, (h.cc j).symm⟩⟩
        have := h.cc (j + 1); rwa [show j + 1 + 1 = i by rw [r]; ring] at this
    obtain ⟨l, ⟨l1, l2⟩ | l1⟩ := key
    · have := hG.uniq n h1 h2 l1 l2
      have h3 := (hs i).1
      rw [this] at h3; exact hx l h3.symm
    · exact hG.tri h1 l1 h2.symm
  have c5 : (Finset.univ.filter fun y => G.Adj x y ∧ ¬ Fr G c y).card = 5 := by
    rw [e, Finset.card_image_of_injective _ inj]; rfl
  have s1 := Finset.card_filter_add_card_filter_not (s := G.neighborFinset x) (fun y => Fr G c y)
  rw [SimpleGraph.card_neighborFinset_eq_degree, hG.regular x] at s1
  have f1 : (G.neighborFinset x).filter (fun y => Fr G c y) =
      Finset.univ.filter fun y => G.Adj x y ∧ Fr G c y := by ext y; simp
  have f2 : (G.neighborFinset x).filter (fun y => ¬ Fr G c y) =
      Finset.univ.filter fun y => G.Adj x y ∧ ¬ Fr G c y := by ext y; simp
  rw [f1, f2] at s1
  omega

/-- With `k - 2` pentagrams, the five petals of a far vertex lie on five different ones. -/
theorem petals_apart [Fintype B] (hB : Fintype.card B + 2 = k) {x : V} (hx : Fr G c x) :
    ∃ g : F → B, Function.Injective g ∧ ∀ i, G.Adj x (E (g i) i) := by
  have : ∀ i, ∃ b, G.Adj x (E b i) := by
    intro i
    obtain ⟨h1, h2⟩ := hG.cn_spec (h.fr_ne hG hx i) (hx i)
    obtain ⟨b, hb⟩ := h.surj hG hB i _ h2
      (by intro e; rw [e] at h1; exact hx _ h1.symm) (by intro e; rw [e] at h1; exact hx _ h1.symm)
    exact ⟨b, hb ▸ h1.symm⟩
  choose g hg using this
  exact ⟨g, fun i j e => h.one hG (h.fr_ne_e hG hx) (hg i) (by rw [e]; exact hg j), hg⟩
end anyk

section seven
variable {c : F → V} {E : F → F → V} (hG : Moore G 7) (h : Frame G F c E)
include hG h

/-- A far vertex has one neighbour in every pentagram: five petals, at most one in each of the five. -/
theorem att {x : V} (hx : Fr G c x) (b : F) : ∃ i, G.Adj x (E b i) := by
  obtain ⟨g, inj, hg⟩ := h.petals_apart hG (by simp [ZMod.card]) hx
  obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.1 inj b
  exact ⟨i, hi ▸ hg i⟩

theorem two {x : V} (hx : Fr G c x) : ∃ y z, y ≠ z ∧ (G.Adj x y ∧ Fr G c y) ∧ (G.Adj x z ∧ Fr G c z) := by
  have := h.far_nbrs hG hx
  obtain ⟨y, z, hne, e⟩ := Finset.card_eq_two.1 (show (Finset.univ.filter fun y => G.Adj x y ∧ Fr G c y).card = 2 by omega)
  refine ⟨y, z, hne, ?_, ?_⟩
  · have : y ∈ (Finset.univ.filter fun y => G.Adj x y ∧ Fr G c y) := by rw [e]; simp
    simpa using this
  · have : z ∈ (Finset.univ.filter fun y => G.Adj x y ∧ Fr G c y) := by rw [e]; simp
    simpa using this

/-- Two far neighbours of `x` are attached on different sides. -/
theorem sides {x y z : V} (hx : Fr G c x) (hy : Fr G c y) (hz : Fr G c z) (ne : y ≠ z)
    (xy : G.Adj x y) (xz : G.Adj x z) {b i j : F} (h1 : G.Adj x (E b i)) (h2 : G.Adj y (E b j)) :
    (j = i + 1 ∧ G.Adj z (E b (i - 1))) ∨ (j = i - 1 ∧ G.Adj z (E b (i + 1))) := by
  obtain ⟨m, hm⟩ := h.att hG hz b
  have hjm : j ≠ m := by
    rintro rfl
    exact ne (hG.uniq (h.fr_ne_e hG hx b j) xy.symm h2 xz.symm hm)
  have s1 := h.step hG (h.fr_ne_e hG hx) (h.fr_ne_e hG hy) xy h1 h2
  have s2 := h.step hG (h.fr_ne_e hG hx) (h.fr_ne_e hG hz) xz h1 hm
  rcases s1 with r | r <;> rcases s2 with r' | r'
  · exact (hjm (by rw [r, r'])).elim
  · left; exact ⟨r, by rwa [show i - 1 = m by rw [r']; ring]⟩
  · right; exact ⟨by rw [r]; ring, by rwa [← r']⟩
  · exact (hjm (add_right_cancel (r.symm.trans r'))).elim

/-- Going along far vertices, the places on two pentagrams do not move in opposite directions. If they
did, they would meet, and the vertex where they meet lies on the pentagon. -/
theorem same_way {x y : V} (hx : Fr G c x) (hy : Fr G c y) (xy : G.Adj x y) {b b' i j : F}
    (hb : b ≠ b') (h1 : G.Adj x (E b i)) (h2 : G.Adj y (E b (i + 1))) (h3 : G.Adj x (E b' j))
    (h4 : G.Adj y (E b' (j - 1))) : False := by
  have key : ∀ t : ℕ, ∃ x y, Fr G c x ∧ Fr G c y ∧ G.Adj x y ∧ G.Adj x (E b (i + t)) ∧
      G.Adj y (E b (i + t + 1)) ∧ G.Adj x (E b' (j - t)) ∧ G.Adj y (E b' (j - t - 1)) := by
    intro t
    induction t with
    | zero => exact ⟨x, y, hx, hy, xy, by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    | succ t ih =>
      obtain ⟨x, y, hx, hy, xy, h1, h2, h3, h4⟩ := ih
      obtain ⟨z, zx, yz, hz⟩ : ∃ z, x ≠ z ∧ G.Adj y z ∧ Fr G c z := by
        obtain ⟨u, v, ne, hu, hv⟩ := h.two hG hy
        by_cases e : x = u
        · exact ⟨v, e ▸ ne, hv⟩
        · exact ⟨u, e, hu⟩
      have q1 : G.Adj z (E b (i + t + 1 + 1)) := by
        rcases h.sides hG hy hx hz zx xy.symm yz h2 h1 with ⟨r, -⟩ | ⟨-, r⟩
        · exact absurd r (by generalize i + (t : F) = s; revert s; decide)
        · exact r
      have q2 : G.Adj z (E b' (j - t - 1 - 1)) := by
        rcases h.sides hG hy hx hz zx xy.symm yz h4 h3 with ⟨-, r⟩ | ⟨r, -⟩
        · exact r
        · exact absurd r (by generalize j - (t : F) = s; revert s; decide)
      refine ⟨y, z, hy, hz, yz, ?_, ?_, ?_, ?_⟩ <;> push_cast
      · rwa [← add_assoc]
      · rwa [← add_assoc]
      · rwa [← sub_sub]
      · rwa [← sub_sub]
  have ht : ∀ i j : F, ∃ t : Fin 5, i + ((t : ℕ) : F) = j - ((t : ℕ) : F) := by decide
  obtain ⟨t, ht⟩ := ht i j
  obtain ⟨x, y, hx, -, -, h1, -, h3, -⟩ := key t
  rw [← ht] at h3
  exact h.fr_ne hG hx _ (h.diag hG hb h1 h3)

/-- Every far vertex has a neighbour attached one place further on every pentagram. -/
theorem next {x : V} (hx : Fr G c x) :
    ∃ y, Fr G c y ∧ G.Adj x y ∧ ∀ b i, G.Adj x (E b i) → G.Adj y (E b (i + 1)) := by
  obtain ⟨i, hi⟩ := h.att hG hx 0
  obtain ⟨y, hy, xy, h1⟩ : ∃ y, Fr G c y ∧ G.Adj x y ∧ G.Adj y (E 0 (i + 1)) := by
    obtain ⟨u, v, ne, ⟨xu, hu⟩, xv, hv⟩ := h.two hG hx
    obtain ⟨m, hm⟩ := h.att hG hu 0
    rcases h.sides hG hx hu hv ne xu xv hi hm with ⟨r, -⟩ | ⟨-, r⟩
    · exact ⟨u, hu, xu, r ▸ hm⟩
    · exact ⟨v, hv, xv, r⟩
  refine ⟨y, hy, xy, fun b j hj => ?_⟩
  by_cases hb : (0 : F) = b
  · subst hb; rw [h.one hG (h.fr_ne_e hG hx) hj hi]; exact h1
  · obtain ⟨m, hm⟩ := h.att hG hy b
    rcases h.step hG (h.fr_ne_e hG hx) (h.fr_ne_e hG hy) xy hj hm with r | r
    · exact r ▸ hm
    · exact (h.same_way hG hx hy xy hb hi h1 hj (by rwa [show j - 1 = m by rw [r]; ring])).elim

/-- The vertex with places `i` on pentagram 0 and `i + a` on pentagram 1. -/
noncomputable def P (_ : Frame G F c E) (a i : F) : V := hG.cn (E 0 i) (E 1 (i + a))

theorem P_spec (a i : F) : G.Adj (h.P hG a i) (E 0 i) ∧ G.Adj (h.P hG a i) (E 1 (i + a)) :=
  hG.cn_spec (fun e => absurd (h.e_inj hG e).1 (by decide))
    (fun e => absurd (h.eadj hG e).1 (by decide))

theorem P_eq {x : V} {a i : F} (h1 : G.Adj x (E 0 i)) (h2 : G.Adj x (E 1 (i + a))) :
    h.P hG a i = x :=
  hG.cn_eq (fun e => absurd (h.e_inj hG e).1 (by decide)) h1 h2

theorem P_ne (a i : F) : ∀ b j, h.P hG a i ≠ E b j := by
  intro b j e
  obtain ⟨h1, h2⟩ := h.P_spec hG a i
  rw [e] at h1 h2
  exact absurd ((h.eadj hG h1).1.symm.trans (h.eadj hG h2).1) (by decide)

theorem P_zero (i : F) : h.P hG 0 i = c i :=
  h.P_eq hG (h.ec 0 i).symm (by rw [add_zero]; exact (h.ec 1 i).symm)

theorem P_far {a i : F} (ha : a ≠ 0) : Fr G c (h.P hG a i) := by
  rcases h.cases hG (by simp [ZMod.card]) (h.P hG a i) with ⟨j, e⟩ | ⟨b, j, e⟩ | e
  · obtain ⟨h1, h2⟩ := h.P_spec hG a i
    rw [e] at h1 h2
    have e1 := h.ec_iff hG h1.symm
    have e2 := h.ec_iff hG h2.symm
    exact (ha (by simpa using e2.symm.trans e1)).elim
  · exact (h.P_ne hG _ _ _ _ e).elim
  · exact e

theorem P_next (a i : F) : G.Adj (h.P hG a i) (h.P hG a (i + 1)) ∧
    ∀ b j, G.Adj (h.P hG a i) (E b j) → G.Adj (h.P hG a (i + 1)) (E b (j + 1)) := by
  by_cases ha : a = 0
  · subst ha
    rw [P_zero, P_zero]
    refine ⟨h.cc i, fun b j e => ?_⟩
    rw [h.ec_iff hG e.symm]; exact (h.ec b _).symm
  · obtain ⟨y, hy, xy, hn⟩ := h.next hG (h.P_far hG (i := i) ha)
    obtain ⟨h1, h2⟩ := h.P_spec hG a i
    have : h.P hG a (i + 1) = y := h.P_eq hG (hn _ _ h1) (by
      have := hn _ _ h2; rwa [show i + a + 1 = i + 1 + a by ring] at this)
    rw [this]; exact ⟨xy, hn⟩

theorem ex_t (b a : F) : ∃ t, ∀ i, G.Adj (h.P hG a i) (E b (i + t)) := by
  have h0 : ∃ t, G.Adj (h.P hG a 0) (E b t) := by
    by_cases ha : a = 0
    · subst ha; rw [P_zero]; exact ⟨0, (h.ec b 0).symm⟩
    · exact h.att hG (h.P_far hG ha) b
  obtain ⟨t, ht⟩ := h0
  have : ∀ n : ℕ, G.Adj (h.P hG a n) (E b (n + t)) := by
    intro n
    induction n with
    | zero => simpa using ht
    | succ n ih =>
      have := (h.P_next hG a n).2 b _ ih
      push_cast
      rwa [show (n : F) + 1 + t = n + t + 1 by ring]
  refine ⟨t, fun i => ?_⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective i
  exact this n

end seven
end Frame

/-- The only normalised order-5 table: if `0, x₁, …, x₄` and `0, x₁-1, …, x₄-4` are both lists of
different elements of `ZMod 5`, then `xₐ = a x₁`. -/
theorem table : ∀ x1 x2 x3 x4 : F, [0, x1, x2, x3, x4].Nodup →
    [0, x1 - 1, x2 - 2, x3 - 3, x4 - 4].Nodup → x2 = x1 * 2 ∧ x3 = x1 * 3 ∧ x4 = x1 * 4 := by
  decide +kernel

namespace Frame
variable {c : F → V} {E : F → F → V} (hG : Moore G 7) (h : Frame G F c E)
include hG h

/-- A frame gives coordinates, and the graph is the Hoffman–Singleton graph. -/
theorem iso : Nonempty (HS ≃g G) := by
  choose t ht using h.ex_t hG
  have t0 : ∀ a, t 0 a = 0 := fun a => by
    simpa using h.one hG (h.P_ne hG a 0) (ht 0 a 0) (h.P_spec hG a 0).1
  have t1 : ∀ a, t 1 a = a := fun a => by
    simpa using h.one hG (h.P_ne hG a 0) (ht 1 a 0) (h.P_spec hG a 0).2
  have tz : ∀ b, t b 0 = 0 := fun b => by
    have := ht b 0 0
    rw [P_zero] at this
    simpa using (h.ec_iff hG this.symm).symm
  have i1 : ∀ b, b ≠ 0 → Function.Injective (t b) := by
    intro b hb a a' e
    have e1 : h.P hG a 0 = h.P hG a' 0 := hG.uniq (fun e => hb (h.e_inj hG e).1)
      (ht b a 0) (h.P_spec hG a 0).1 (by rw [e]; exact ht b a' 0) (h.P_spec hG a' 0).1
    have e2 := (h.P_spec hG a 0).2
    rw [e1] at e2
    exact add_left_cancel (h.one hG (h.P_ne hG a' 0) e2 (h.P_spec hG a' 0).2)
  have i2 : ∀ b, b ≠ 1 → Function.Injective (fun a => t b a - a) := by
    intro b hb a a' e
    simp only at e
    have u1 := ht b a (-a)
    have u2 := ht b a' (-a')
    have v1 := (h.P_spec hG a (-a)).2
    have v2 := (h.P_spec hG a' (-a')).2
    rw [neg_add_cancel] at v1 v2
    rw [neg_add_eq_sub] at u1 u2
    have e1 := hG.uniq (fun e => hb (h.e_inj hG e).1) u1 v1 (by rw [e]; exact u2) v2
    have e2 := (h.P_spec hG a (-a)).1
    rw [e1] at e2
    exact neg_injective (h.one hG (h.P_ne hG a' (-a')) e2 (h.P_spec hG a' (-a')).1)
  have lin : ∀ b a, t b a = t b 1 * a := by
    intro b
    by_cases hb0 : b = 0
    · subst hb0; intro a; rw [t0, t0, zero_mul]
    by_cases hb1 : b = 1
    · subst hb1; intro a; rw [t1, t1, one_mul]
    have l : ([0, 1, 2, 3, 4] : List F).Nodup := by decide
    have l1 := l.map (i1 b hb0)
    have l2 := l.map (i2 b hb1)
    simp only [List.map_cons, List.map_nil, tz, sub_zero] at l1 l2
    obtain ⟨r2, r3, r4⟩ := table _ _ _ _ l1 l2
    have all : ∀ a : F, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide
    intro a
    rcases all a with rfl | rfl | rfl | rfl | rfl
    exacts [by rw [tz, mul_zero], by rw [mul_one], r2, r3, r4]
  have li : Function.Injective fun b => t b 1 := by
    intro b b' e
    by_contra hb
    simp only at e
    have u1 := ht b 1 0
    have u2 := ht b' 1 0
    rw [← e] at u2
    have := h.diag hG hb u1 u2
    have w := h.P_far hG (a := 1) (i := 0) (by decide)
    exact h.fr_ne hG w _ this
  let l : F ≃ F := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 li)
  have hl : ∀ m, t (l.symm m) 1 = m := fun m => l.apply_symm_apply m
  let f : W → V := fun x => match x with
    | (false, a, i) => h.P hG a i
    | (true, m, i) => E (l.symm m) i
  have hom : ∀ x y, HS.Adj x y → G.Adj (f x) (f y) := by
    rintro ⟨_ | _, a, i⟩ ⟨_ | _, a', i'⟩ e
    · obtain ⟨rfl, rfl | rfl⟩ := (e : a = a' ∧ (i' = i + 1 ∨ i = i' + 1))
      exacts [(h.P_next hG a i).1, (h.P_next hG a i').1.symm]
    · have e : i' = i + a' * a := e
      have := ht (l.symm a') a i
      rw [lin, hl, ← e] at this; exact this
    · have e : i = i' + a * a' := e
      have := ht (l.symm a) a' i'
      rw [lin, hl, ← e] at this; exact this.symm
    · obtain ⟨rfl, rfl | rfl⟩ := (e : a = a' ∧ (i' = i + 2 ∨ i = i' + 2))
      exacts [h.ee _ i, (h.ee _ i').symm]
  have inj : Function.Injective f := by
    rintro ⟨_ | _, a, i⟩ ⟨_ | _, a', i'⟩ e
    · have e : h.P hG a i = h.P hG a' i' := e
      obtain ⟨u1, u2⟩ := h.P_spec hG a i
      obtain ⟨v1, v2⟩ := h.P_spec hG a' i'
      rw [e] at u1 u2
      have r1 := h.one hG (h.P_ne hG a' i') u1 v1
      have r2 := h.one hG (h.P_ne hG a' i') u2 v2
      subst r1
      rw [add_left_cancel r2]
    · exact (h.P_ne hG _ _ _ _ e).elim
    · exact (h.P_ne hG _ _ _ _ e.symm).elim
    · obtain ⟨r1, r2⟩ := h.e_inj hG e
      rw [l.symm.injective r1, r2]
  have sur : Function.Surjective f := by
    intro v
    rcases h.cases hG (by simp [ZMod.card]) v with ⟨j, e⟩ | ⟨b, j, e⟩ | e
    · exact ⟨(false, 0, j), by rw [e]; exact h.P_zero hG j⟩
    · exact ⟨(true, l b, j), by rw [e]; show E (l.symm (l b)) j = _; rw [l.symm_apply_apply]⟩
    · obtain ⟨i, hi⟩ := h.att hG e 0
      obtain ⟨j, hj⟩ := h.att hG e 1
      exact ⟨(false, j - i, i), h.P_eq hG hi (by rwa [add_sub_cancel])⟩
  refine ⟨⟨Equiv.ofBijective f ⟨inj, sur⟩, ?_⟩⟩
  intro x y
  refine ⟨fun e => ?_, hom x y⟩
  have e : G.Adj (f x) (f y) := e
  by_contra hn
  obtain ⟨w, h1, h2⟩ := hs_moore.ex (p := x) (q := y) (by rintro rfl; exact G.irrefl e) hn
  exact hG.tri (hom _ _ h1) e (hom _ _ h2).symm

end Frame
end HSUnique
