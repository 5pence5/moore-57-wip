import VT.JoinB

/-!
# Vertices whose copies are on different sides

`Copies H C c F`: bipartite connected subgraphs `F i` of `H` that cover its edges and vertices. A set `Y` of
nodes disputes a vertex of the double cover if one of its copies lies in a node of `Y` and another does not.
-/

open Finset Classical

namespace VT

open UniformPaths

variable {V ι : Type} [Fintype V] [Fintype ι]

structure Copies (H : SimpleGraph V) (C : ι → V → Prop) (c : ι → V → Bool) (F : ι → SimpleGraph V) :
    Prop where
  ne : ∀ i, ∃ v, C i v
  ex : ∀ v, ∃ i, C i v
  le : ∀ i x y, (F i).Adj x y → H.Adj x y
  ends : ∀ i x y, (F i).Adj x y → C i x ∧ C i y
  sides : ∀ i x y, (F i).Adj x y → c i x ≠ c i y
  conn : ∀ i x y, C i x → C i y → (F i).Reachable x y
  cover : ∀ x y, H.Adj x y → ∃ i, (F i).Adj x y

variable {H : SimpleGraph V} {C : ι → V → Prop} {c : ι → V → Bool} {F : ι → SimpleGraph V}
  {p : V → Option ι} {r : ℕ}

lemma Copies.parts (hC : Copies H C c F) (mem : ∀ v i, p v = some i → C i v)
    (nb : ∀ i v, C i v → r ≤ #{y | p y = some i ∧ (F i).Adj v y}) : Parts H p C c F r :=
  ⟨hC.ne, mem, hC.le, hC.ends, hC.sides, hC.conn, hC.cover, nb⟩

/-- The node of a vertex of the double cover in copy `i`. -/
def nod (c : ι → V → Bool) (i : ι) (b : V × Bool) : ι × Bool := (i, xor (c i b.1) b.2)

noncomputable def disp (C : ι → V → Prop) (c : ι → V → Bool) (Y : Finset (ι × Bool)) : Finset (V × Bool) :=
  {b | ∃ i i', C i b.1 ∧ C i' b.1 ∧ nod c i b ∈ Y ∧ nod c i' b ∉ Y}

lemma mem_disp {Y : Finset (ι × Bool)} {b : V × Bool} : b ∈ disp C c Y ↔
    ∃ i i', C i b.1 ∧ C i' b.1 ∧ nod c i b ∈ Y ∧ nod c i' b ∉ Y :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma bad_eq (hp : ∀ v, p v ≠ none) (mem : ∀ v i, p v = some i → C i v) (Y : Finset (ι × Bool)) :
    Bad p C c Y = disp C c Y := by
  ext b
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hp b.1)
  rw [mem_disp]
  simp only [Bad, mem_filter, mem_univ, true_and, nod, mem_XY hj]
  constructor
  · rintro ⟨-, i, h1, h2⟩
    by_cases h3 : (j, xor (c j b.1) b.2) ∈ Y
    · exact ⟨j, i, mem _ _ hj, h1, h3, fun h4 => h2 ⟨fun _ => h4, fun _ => h3⟩⟩
    · exact ⟨i, j, h1, mem _ _ hj, by_contra fun h4 => h2 ⟨fun h => absurd h h3, fun h => absurd h h4⟩, h3⟩
  · rintro ⟨i, i', h1, h2, h3, h4⟩
    refine ⟨hp _, ?_⟩
    by_cases h5 : (j, xor (c j b.1) b.2) ∈ Y
    · exact ⟨i', h2, fun h => h4 (h.1 h5)⟩
    · exact ⟨i, h1, fun h => h5 (h.2 h3)⟩

/-- Two vertices in the same node of copy `i` are in the same component. -/
lemma Copies.lift (hC : Copies H C c F) {i : ι} {a b : V × Bool} (ha : C i a.1) (hb : C i b.1)
    (h : nod c i a = nod c i b) : (dbl H).Reachable a b := by
  have hP : Parts H (fun _ => none) C c F 0 := hC.parts (by simp) (by simp)
  exact lift_conn hP ha hb (congrArg Prod.snd h)

/-- The component of a node. -/
noncomputable def Copies.cmp (hC : Copies H C c F) (z : ι × Bool) : (dbl H).ConnectedComponent :=
  (dbl H).connectedComponentMk ((hC.ne z.1).choose, xor (c z.1 (hC.ne z.1).choose) z.2)

lemma Copies.cmp_nod (hC : Copies H C c F) {i : ι} {b : V × Bool} (hb : C i b.1) :
    hC.cmp (nod c i b) = (dbl H).connectedComponentMk b := by
  refine SimpleGraph.ConnectedComponent.sound (hC.lift (i := i) (hC.ne i).choose_spec hb ?_)
  simp [nod]

/-- The nodes in the component `q`. -/
noncomputable def Copies.nds (hC : Copies H C c F) (q : (dbl H).ConnectedComponent) : Finset (ι × Bool) :=
  {z | hC.cmp z = q}

lemma nod_surj (i : ι) (v : V) (ε : Bool) : ∃ j, nod c i (v, j) = (i, ε) := ⟨xor (c i v) ε, by simp [nod]⟩

/-- **Few disputes mean none.** -/
theorem Copies.disp_min (hC : Copies H C c F) {κ : ℕ} (hR : Robust H κ) (hκ : 0 < κ)
    (size : ∀ i, κ ≤ #{v | C i v}) {q : (dbl H).ConnectedComponent} {Y : Finset (ι × Bool)}
    (hY : Y ⊆ hC.nds q) (h0 : Y ≠ ∅) (h1 : Y ≠ hC.nds q) : κ ≤ #(disp C c Y) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 h0
  obtain ⟨z', hz', hzY⟩ : ∃ z' ∈ hC.nds q, z' ∉ Y := by
    by_contra h; push Not at h; exact h1 (hY.antisymm h)
  have pick : ∀ z : ι × Bool, ∃ b, C z.1 b.1 ∧ nod c z.1 b = z ∧ b ∉ disp C c Y := by
    intro z
    have k1 : #(disp C c Y) < #(({v | C z.1 v} : Finset V).image fun v => (v, xor (c z.1 v) z.2)) := by
      rw [card_image_of_injective _ fun _ _ h => congrArg Prod.fst h]; exact hlt.trans_le (size _)
    obtain ⟨b, hb, hb'⟩ := exists_mem_notMem_of_card_lt_card k1
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
    exact ⟨_, (mem_filter.1 hv).2, by simp [nod], hb'⟩
  obtain ⟨b, b1, b2, b3⟩ := pick z
  obtain ⟨b', b1', b2', b3'⟩ := pick z'
  have reach : (dbl H).Reachable b b' := by
    refine SimpleGraph.ConnectedComponent.exact ?_
    rw [← hC.cmp_nod b1, ← hC.cmp_nod b1', b2, b2', (mem_filter.1 (hY hz)).2, (mem_filter.1 hz').2]
  have all : ∀ {b : V × Bool} {i i' : ι}, b ∉ disp C c Y → C i b.1 → C i' b.1 → nod c i b ∈ Y → nod c i' b ∈ Y := by
    intro b i i' k1 k2 k3 k4
    by_contra k5; exact k1 (mem_filter.2 ⟨mem_univ _, i, i', k2, k3, k4, k5⟩)
  have key := hR (disp C c Y) b b' reach b3 b3' (lt_of_le_of_lt (card_le_card (filter_subset _ _)) hlt)
    {d | d ∉ disp C c Y ∧ ∀ i, C i d.1 → nod c i d ∈ Y}
    (mem_filter.2 ⟨mem_univ _, b3, fun i hi => all b3 b1 hi (by rw [b2]; exact hz)⟩) (by
      intro x hx y hy hxy
      obtain ⟨-, x1, x2⟩ := mem_filter.1 hx
      obtain ⟨i, hi⟩ := hC.cover _ _ hxy.1
      have he := hC.ends _ _ _ hi
      have hs := hC.sides _ _ _ hi
      have e : nod c i x = nod c i y := by
        have h2 := hxy.2
        simp only [nod, Prod.mk.injEq, true_and]
        revert hs h2
        cases c i x.1 <;> cases c i y.1 <;> cases x.2 <;> cases y.2 <;> simp
      exact mem_filter.2 ⟨mem_univ _, hy, fun i' hi' => all hy he.2 hi' (e ▸ x2 i he.1)⟩)
  exact hzY (b2' ▸ (mem_filter.1 key).2.2 _ b1')

/-- The sets of nodes inside one component, without the two trivial ones. -/
def Copies.Ix (hC : Copies H C c F) : Type :=
  {x : (dbl H).ConnectedComponent × Finset (ι × Bool) // x.2 ⊆ hC.nds x.1 ∧ x.2 ≠ ∅ ∧ x.2 ≠ hC.nds x.1}

noncomputable instance (hC : Copies H C c F) : Fintype hC.Ix := by unfold Copies.Ix; infer_instance

/-- **Sum over all cuts.** -/
theorem Copies.disp_sum (hC : Copies H C c F) {κ : ℕ} (hR : Robust H κ) (hκ : 0 < κ)
    (size : ∀ i, κ ≤ #{v | C i v}) {m : ℕ} (hm : 0 < m) (few : ∀ v, #{i | C i v} ≤ m)
    (hι : Fintype.card ι ≤ Fintype.card V) {t : ℝ} (ht : 0 ≤ t)
    (hP : 2048 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-(t * (κ / m ^ 2 / 4))) ≤ 1) :
    ∑ x : hC.Ix, Real.exp (-(t * #(disp C c x.1.2))) ≤ 1 / 16 := by
  set P := Real.exp (-(t * (κ / m ^ 2 / 4))) with hPd
  have P0 : 0 < P := Real.exp_pos _
  set n := Fintype.card V with hn
  have mr : (0:ℝ) < m := by exact_mod_cast hm
  -- one component
  have one : ∀ q, ∑ Y ∈ (univ : Finset (Finset (ι × Bool))) with Y ⊆ hC.nds q ∧ Y ≠ ∅ ∧ Y ≠ hC.nds q,
      Real.exp (-(t * #(disp C c Y))) ≤ 32 * n * P := by
    intro q
    let Q := {z : ι × Bool // hC.cmp z = q}
    let E := {e : (V × Bool) × ι × ι // C e.2.1 e.1.1 ∧ C e.2.2 e.1.1 ∧ (dbl H).connectedComponentMk e.1 = q}
    let f : E → Q := fun e => ⟨nod c e.1.2.1 e.1.1, (hC.cmp_nod e.2.1).trans e.2.2.2⟩
    let g : E → Q := fun e => ⟨nod c e.1.2.2 e.1.1, (hC.cmp_nod e.2.2.1).trans e.2.2.2⟩
    let w : E → ℝ := fun _ => 1 / m ^ 2
    let im : Finset Q → Finset (ι × Bool) := fun Y => Y.map ⟨Subtype.val, Subtype.val_injective⟩
    have mim : ∀ Y (z : Q), z.1 ∈ im Y ↔ z ∈ Y := by
      intro Y z; simp only [im, mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨a, h1, h2⟩ => Subtype.ext h2 ▸ h1, fun h => ⟨z, h, rfl⟩⟩
    have imsub : ∀ Y, im Y ⊆ hC.nds q := by
      intro Y z hz; obtain ⟨a, _, rfl⟩ := mem_map.1 hz; exact mem_filter.2 ⟨mem_univ _, a.2⟩
    have iminj : Function.Injective im := fun Y Y' h => Finset.ext fun z => by rw [← mim, ← mim, h]
    have up : ∀ Y, cw f g w Y ≤ #(disp C c (im Y)) := by
      intro Y
      let S : Finset E := {e | ¬ (f e ∈ Y ↔ g e ∈ Y)}
      have e1 : cw f g w Y = #S * (1 / m ^ 2) := by
        rw [← nsmul_eq_mul, ← sum_const]; unfold cw; rw [sum_filter]
        refine sum_congr rfl fun e _ => ?_
        by_cases h : (f e ∈ Y ↔ g e ∈ Y)
        · rw [if_pos h, if_neg (not_not.2 h)]
        · rw [if_neg h, if_pos h]
      rw [e1, mul_one_div, div_le_iff₀ (by positivity)]
      have e2 : #S ≤ m ^ 2 * #(disp C c (im Y)) := by
        refine card_le_mul_card_image_of_maps_to (f := fun e : E => e.1.1) (fun e he => ?_) _ fun b hb => ?_
        · have he := (mem_filter.1 he).2
          rw [← mim Y (f e), ← mim Y (g e)] at he
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          by_cases h1 : (f e).1 ∈ im Y
          · exact ⟨_, _, e.2.1, e.2.2.1, h1, fun h2 => he ⟨fun _ => h2, fun _ => h1⟩⟩
          · exact ⟨_, _, e.2.2.1, e.2.1, by_contra fun h2 => he ⟨fun h => absurd h h1, fun h => absurd h h2⟩, h1⟩
        · calc _ ≤ #(({i | C i b.1} : Finset ι) ×ˢ ({i | C i b.1} : Finset ι)) := by
                refine card_le_card_of_injOn (fun e : E => e.1.2) (fun e he => ?_) fun e he e' he' h => ?_
                · have h1 : e.1.1 = b := (mem_filter.1 he).2
                  have h2 := e.2.1
                  have h3 := e.2.2.1
                  rw [h1] at h2 h3
                  simp [h2, h3]
                · exact Subtype.ext (Prod.ext (((mem_filter.1 he).2).trans (mem_filter.1 he').2.symm) h)
            _ ≤ m ^ 2 := by rw [card_product, sq]; exact Nat.mul_le_mul (few _) (few _)
      have : (#S : ℝ) ≤ m ^ 2 * #(disp C c (im Y)) := by exact_mod_cast e2
      linarith
    have low : ∀ Y, (#(disp C c (im Y)) : ℝ) / m ^ 2 ≤ cw f g w Y := by
      intro Y
      let S : Finset E := {e | ¬ (f e ∈ Y ↔ g e ∈ Y)}
      have e1 : cw f g w Y = #S * (1 / m ^ 2) := by
        rw [← nsmul_eq_mul, ← sum_const]; unfold cw; rw [sum_filter]
        refine sum_congr rfl fun e _ => ?_
        by_cases h : (f e ∈ Y ↔ g e ∈ Y)
        · rw [if_pos h, if_neg (not_not.2 h)]
        · rw [if_neg h, if_pos h]
      rw [e1, mul_one_div]
      gcongr
      refine card_le_card_of_surjOn (fun e : E => e.1.1) fun b hb => ?_
      obtain ⟨-, i, i', h1, h2, h3, h4⟩ := mem_filter.1 hb
      have hq : (dbl H).connectedComponentMk b = q := by
        rw [← hC.cmp_nod h1]; exact (mem_filter.1 (imsub Y h3)).2
      let e : E := ⟨(b, i, i'), h1, h2, hq⟩
      refine ⟨e, ?_, rfl⟩
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [← mim Y (f e), ← mim Y (g e)]
      exact fun h => h4 (h.1 h3)
    have κm : (0:ℝ) < κ / m ^ 2 := by have : (0:ℝ) < κ := by exact_mod_cast hκ
                                      positivity
    have dich : ∀ Y, im Y = ∅ ∨ im Y = hC.nds q ∨ (κ:ℝ) / m ^ 2 ≤ cw f g w Y := by
      intro Y
      by_cases h1 : im Y = ∅
      · exact Or.inl h1
      by_cases h2 : im Y = hC.nds q
      · exact Or.inr (Or.inl h2)
      refine Or.inr (Or.inr (le_trans ?_ (low Y)))
      have := hC.disp_min hR hκ size (imsub Y) h1 h2
      gcongr
    have zero : ∀ Y, im Y = ∅ ∨ im Y = hC.nds q → cw f g w Y = 0 := by
      intro Y h1
      have : disp C c (im Y) = ∅ := by
        refine filter_eq_empty_iff.2 fun b _ => ?_
        rintro ⟨i, i', k1, k2, k3, k4⟩
        rcases h1 with h1 | h1
        · rw [h1] at k3; simp at k3
        · rw [h1] at k3 k4
          refine k4 (mem_filter.2 ⟨mem_univ _, ?_⟩)
          rw [hC.cmp_nod k2, ← hC.cmp_nod k1]; exact (mem_filter.1 k3).2
      have h2 := up Y
      rw [this] at h2
      exact le_antisymm (by simpa using h2) (sum_nonneg fun _ _ => by positivity)
    have cs := cut_sum w (fun _ => by positivity) (κ / m ^ 2) κm _ Q f g rfl
      (fun Y => by
        rcases dich Y with h | h | h
        · exact Or.inl (zero Y (Or.inl h))
        · exact Or.inl (zero Y (Or.inr h))
        · exact Or.inr h) (by
        refine le_trans (card_le_card_of_injOn im (t := {∅, hC.nds q}) (fun Y hY => ?_) iminj.injOn)
          (card_le_two.trans (by norm_num))
        have h0 : cw f g w Y = 0 := by simpa using hY
        rcases dich Y with h | h | h
        · simp [h]
        · simp [h]
        · rw [h0] at h; linarith) t ht
    have t1 : ∑ Y ∈ (univ : Finset (Finset (ι × Bool))) with Y ⊆ hC.nds q ∧ Y ≠ ∅ ∧ Y ≠ hC.nds q,
        Real.exp (-(t * #(disp C c Y))) ≤ ∑ Y with cw f g w Y ≠ 0, Real.exp (-(t * cw f g w Y)) := by
      have sub : ({Y | Y ⊆ hC.nds q ∧ Y ≠ ∅ ∧ Y ≠ hC.nds q} : Finset (Finset (ι × Bool))) ⊆
          ({Y | cw f g w Y ≠ 0} : Finset (Finset Q)).image im := by
        intro Y hY
        obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hY
        have e : im (univ.filter fun z : Q => z.1 ∈ Y) = Y := by
          ext z; simp only [im, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨a, h4, h5⟩ => h5 ▸ h4, fun h4 => ⟨⟨z, (mem_filter.1 (h1 h4)).2⟩, h4, rfl⟩⟩
        refine mem_image.2 ⟨_, mem_filter.2 ⟨mem_univ _, ?_⟩, e⟩
        rcases dich (univ.filter fun z : Q => z.1 ∈ Y) with h | h | h
        · exact absurd (e.symm.trans h) h2
        · exact absurd (e.symm.trans h) h3
        · exact (κm.trans_le h).ne'
      refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (Real.exp_pos _).le).trans ?_
      rw [sum_image iminj.injOn]
      refine sum_le_sum fun Y _ => Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (up Y) ht
      linarith
    refine t1.trans (cs.trans ?_)
    have h1 : (1 + P) ^ #{x | cw f g w {x} ≠ 0} ≤ (1 + P) ^ (2 * n) := by
      refine pow_le_pow_right₀ (by linarith) ((card_le_univ _).trans ?_)
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_prod, Fintype.card_bool]; omega
    have h2 : (1 + P) ^ (2 * n) ≤ Real.exp ((2 * n : ℕ) * P) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp P]) _
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have h3 : ((2 * n : ℕ) : ℝ) * P ≤ 1 := by
      push_cast
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h]; simp
      · have : (1:ℝ) ≤ n := by exact_mod_cast h
        nlinarith [mul_nonneg n0 P0.le]
    have h4 : Real.exp ((2 * n : ℕ) * P) ≤ 1 + 2 * ((2 * n : ℕ) * P) := by
      have x0 : 0 ≤ ((2 * n : ℕ) : ℝ) * P := by positivity
      have := Real.exp_bound' x0 h3 (n := 2) (by norm_num)
      refine this.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
      norm_num at h3 x0
      nlinarith
    have h5 : Real.exp (-(t * (κ / m ^ 2 / 4))) = P := rfl
    rw [h5]
    push_cast at h4 h2
    linarith
  have e1 : ∑ x : hC.Ix, Real.exp (-(t * #(disp C c x.1.2))) =
      ∑ q, ∑ Y ∈ (univ : Finset (Finset (ι × Bool))) with Y ⊆ hC.nds q ∧ Y ≠ ∅ ∧ Y ≠ hC.nds q,
        Real.exp (-(t * #(disp C c Y))) := by
    have := sum_subtype (univ.filter fun x : (dbl H).ConnectedComponent × Finset (ι × Bool) =>
      x.2 ⊆ hC.nds x.1 ∧ x.2 ≠ ∅ ∧ x.2 ≠ hC.nds x.1) (p := fun x => x.2 ⊆ hC.nds x.1 ∧ x.2 ≠ ∅ ∧ x.2 ≠ hC.nds x.1)
      (by simp) (fun x => Real.exp (-(t * #(disp C c x.2)))) (F := inferInstance)
    refine Eq.trans ?_ (this.symm.trans ?_)
    · refine sum_congr ?_ fun _ _ => rfl
      exact Finset.ext fun a => ⟨fun _ => @mem_univ _ _ a, fun _ => @mem_univ _ _ a⟩
    · rw [sum_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun q _ => by rw [sum_filter]
  rw [e1]
  refine (sum_le_sum fun q _ => one q).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  have h1 : (Fintype.card (dbl H).ConnectedComponent : ℝ) ≤ 2 * n := by
    have h2 : Fintype.card (dbl H).ConnectedComponent ≤ Fintype.card (V × Bool) :=
      Fintype.card_le_of_surjective _ Quot.mk_surjective
    rw [Fintype.card_prod, Fintype.card_bool] at h2
    have h3 : Fintype.card (dbl H).ConnectedComponent ≤ 2 * n := by omega
    exact_mod_cast h3
  calc _ ≤ 2 * (n:ℝ) * (32 * n * P) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2048 * (n:ℝ) ^ 2 * P) / 32 := by ring
    _ ≤ _ := by linarith

/-- The difference of the levels at `v`, if `v` goes to part `i`. -/
noncomputable def lv (c : ι → V → Bool) (Y : Finset (ι × Bool)) (v : V) (i : ι) : ℝ :=
  (if nod c i (v, false) ∈ Y then 1 else 0) - if nod c i (v, true) ∈ Y then 1 else 0

lemma lv_sub {Y : Finset (ι × Bool)} {v : V} {i i' : ι} (hi : C i v) (hi' : C i' v) :
    |lv c Y v i - lv c Y v i'| ≤ 2 * (if (v, false) ∈ disp C c Y ∨ (v, true) ∈ disp C c Y then 1 else 0) := by
  by_cases h : (v, false) ∈ disp C c Y ∨ (v, true) ∈ disp C c Y
  · rw [if_pos h]; unfold lv; split_ifs <;> norm_num
  · rw [if_neg h]; push Not at h
    have e : ∀ j, (v, j) ∉ disp C c Y → (nod c i (v, j) ∈ Y ↔ nod c i' (v, j) ∈ Y) := by
      intro j hj
      simp only [disp, mem_filter, mem_univ, true_and, not_exists] at hj
      constructor
      · intro k; by_contra k'; exact hj i i' ⟨hi, hi', k, k'⟩
      · intro k; by_contra k'; exact hj i' i ⟨hi', hi, k, k'⟩
    unfold lv; simp only [e _ h.1, e _ h.2]; simp

lemma disp_sq (Y : Finset (ι × Bool)) :
    ∑ v, (if (v, false) ∈ disp C c Y ∨ (v, true) ∈ disp C c Y then (1:ℝ) else 0) ^ 2 ≤ #(disp C c Y) := by
  have e : ∀ v, (if (v, false) ∈ disp C c Y ∨ (v, true) ∈ disp C c Y then (1:ℝ) else 0) ^ 2 =
      if (v, false) ∈ disp C c Y ∨ (v, true) ∈ disp C c Y then (1:ℝ) else 0 := fun v => by split_ifs <;> norm_num
  simp only [e, sum_boole]
  gcongr
  refine le_trans (card_le_card fun v hv => ?_) (card_image_le (s := disp C c Y) (f := Prod.fst))
  rcases (mem_filter.1 hv).2 with h | h <;> exact mem_image.2 ⟨_, h, rfl⟩

/-- **From one component to all.** -/
theorem Copies.levels (hC : Copies H C c F) {ℓ : V → ι} (mem : ∀ v, C (ℓ v) v) {ε : ℝ}
    (x : V → ι → ℝ) (x0 : ∀ v i, ¬ C i v → x v i = 0) (x1 : ∀ v, ∑ i, x v i = 1)
    (xb : ∀ Y, ∑ v, ∑ i, x v i * lv c Y v i = 0)
    (h : ∀ a : hC.Ix, |∑ v, lv c a.1.2 v (ℓ v)| ≤ ε * #(disp C c a.1.2)) (Y : Finset (ι × Bool)) :
    |∑ v, lv c Y v (ℓ v)| ≤ ε * #(disp C c Y) := by
  let Yq : (dbl H).ConnectedComponent → Finset (ι × Bool) := fun q => {z ∈ Y | hC.cmp z = q}
  have e1 : ∀ v i, lv c Y v i = ∑ q, lv c (Yq q) v i := by
    intro v i
    have : ∀ z, (if z ∈ Y then (1:ℝ) else 0) = ∑ q, if z ∈ Yq q then 1 else 0 := by
      intro z
      simp only [Yq, mem_filter, ite_and]
      split_ifs <;> simp
    unfold lv; rw [this, this, ← sum_sub_distrib]
  have e2 : (#(disp C c Y) : ℝ) = ∑ q, (#(disp C c (Yq q)) : ℝ) := by
    have : disp C c Y = univ.biUnion fun q => disp C c (Yq q) := by
      ext b
      simp only [mem_biUnion, mem_univ, true_and, disp, mem_filter, Yq]
      constructor
      · rintro ⟨i, i', h1, h2, h3, h4⟩
        exact ⟨_, i, i', h1, h2, ⟨h3, rfl⟩, fun k => h4 k.1⟩
      · rintro ⟨q, i, i', h1, h2, ⟨h3, h5⟩, h4⟩
        refine ⟨i, i', h1, h2, h3, fun k => h4 ⟨k, ?_⟩⟩
        rw [hC.cmp_nod h2, ← hC.cmp_nod h1]; exact h5
    rw [this, card_biUnion]
    · push_cast; rfl
    · intro q _ q' _ hq
      refine Finset.disjoint_left.2 ?_; intro b hb hb'
      obtain ⟨-, i, _, h1, _, h3, _⟩ := mem_filter.1 hb
      obtain ⟨-, i', _, h1', _, h3', _⟩ := mem_filter.1 hb'
      apply hq
      rw [← (mem_filter.1 h3).2, ← (mem_filter.1 h3').2, hC.cmp_nod h1, hC.cmp_nod h1']
  simp only [e1]
  rw [sum_comm, e2, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  have sub : Yq q ⊆ hC.nds q := fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2⟩
  by_cases h1 : Yq q = ∅
  · simp [h1, lv, disp]
  by_cases h2 : Yq q = hC.nds q
  · have c0 : ∀ v i, C i v → lv c (Yq q) v i = lv c (Yq q) v (ℓ v) := by
      intro v i hi
      have : ∀ j, (nod c i (v, j) ∈ Yq q ↔ nod c (ℓ v) (v, j) ∈ Yq q) := by
        intro j
        rw [h2]; simp only [Copies.nds, mem_filter, mem_univ, true_and]
        rw [hC.cmp_nod (b := (v, j)) hi, hC.cmp_nod (b := (v, j)) (mem v)]
      unfold lv; simp only [this]
    have e3 := xb (Yq q)
    have e4 : ∀ v, ∑ i, x v i * lv c (Yq q) v i = lv c (Yq q) v (ℓ v) := by
      intro v
      rw [← one_mul (lv c (Yq q) v (ℓ v)), ← x1 v, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : C i v
      · rw [c0 v i hi]
      · rw [x0 v i hi]; ring
    simp only [e4] at e3
    have e5 : disp C c (Yq q) = ∅ := by
      refine filter_eq_empty_iff.2 fun b _ => ?_
      rintro ⟨i, i', k1, k2, k3, k4⟩
      rw [h2] at k3 k4
      refine k4 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [hC.cmp_nod k2, ← hC.cmp_nod k1]; exact (mem_filter.1 k3).2
    rw [e3, e5]; simp
  · exact h ⟨(q, Yq q), sub, h1, h2⟩

end VT
