import SumGraphs.Odd
/-! # Exactly which graphs are in every large sum graph

A finite graph `F` is in the sum graph of every large set in every abelian group of odd order, if and only if for every odd `g ≥ 3` its vertices can be given different
vectors over `ℤ/g` such that the vectors of neighbours add up to a unit vector. -/
set_option linter.unusedSectionVars false
namespace SumGraphs
open Finset

/-- The vertices of `F` are different vectors over `ℤ/g`, and the vectors of two neighbours add up to a unit vector. -/
def Fits {V : Type*} (g : ℕ) (F : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (c : V → Fin m → ZMod g), Function.Injective c ∧ ∀ u v, F.Adj u v → ∃ i, c u + c v = Pi.single i 1

/-- `F` is in the sum graph of every set of at least `d` elements in an abelian group of odd order. -/
def ForcedFrom {V : Type*} (d : ℕ) (F : SimpleGraph V) : Prop :=
  ∀ (Γ : Type) [AddCommGroup Γ] [Fintype Γ], Odd (Fintype.card Γ) → ∀ S : Finset Γ, d ≤ S.card →
    ∃ φ : V → Γ, Function.Injective φ ∧ ∀ u v, F.Adj u v → (sumGraph S).Adj (φ u) (φ v)

/-! ## Forced graphs fit -/

theorem fits_of_forced {V : Type*} {F : SimpleGraph V} {d g : ℕ} (h : ForcedFrom d F) (odd : Odd g) (g3 : 3 ≤ g) : Fits g F := by
  classical
  have : NeZero g := ⟨by omega⟩
  have : Fact (1 < g) := ⟨by omega⟩
  let e : Fin d → Fin d → ZMod g := fun i => Pi.single i 1
  have ei : Function.Injective e := fun i j q => by
    by_contra n
    have := congrFun q i
    simp [e, Pi.single_eq_of_ne n] at this
  obtain ⟨φ, inj, adj⟩ := h (Fin d → ZMod g) (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact odd.pow) (univ.image e)
    (by rw [card_image_of_injective _ ei, card_univ, Fintype.card_fin])
  refine ⟨d, φ, inj, fun u v a => ?_⟩
  obtain ⟨i, _, q⟩ := mem_image.1 (adj u v a).2
  exact ⟨i, q.symm⟩

/-! ## Choosing elements one after another -/

section
variable {Γ : Type*} [AddCommGroup Γ]

/-- A set `H` with more elements than `D` contains a choice for which no nonzero combination in `D` vanishes, if the nonzero coefficients act injectively on `H`. -/
theorem choice (H : Finset Γ) : ∀ (m : ℕ) (D : Finset (Fin m → ℤ)), (∀ w ∈ D, ∀ i, w i ≠ 0 → Set.InjOn (fun x => w i • x) (H : Set Γ)) →
    D.card < H.card → ∃ h : Fin m → Γ, (∀ i, h i ∈ H) ∧ ∀ w ∈ D, w ≠ 0 → comb w h ≠ 0 := by
  classical
  intro m
  induction m with
  | zero => exact fun D _ _ => ⟨Fin.elim0, fun i => i.elim0, fun w _ n => (n (funext fun i => i.elim0)).elim⟩
  | succ m ih =>
    intro D hD lt
    obtain ⟨h, hh, h3⟩ := ih (D.image Fin.init) (fun w hw i => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
      exact hD v hv i.castSucc) (card_image_le.trans_lt lt)
    let bad := H.filter fun g => ∃ w ∈ D, w (Fin.last m) ≠ 0 ∧ comb (Fin.init w) h + w (Fin.last m) • g = 0
    have b : bad.card ≤ D.card := by
      have : ∀ g ∈ bad, ∃ w ∈ D, w (Fin.last m) ≠ 0 ∧ comb (Fin.init w) h + w (Fin.last m) • g = 0 := fun g hg => (mem_filter.1 hg).2
      choose! f f1 f2 f3 using this
      refine card_le_card_of_injOn f f1 fun g hg g' hg' e => ?_
      have a := f3 g hg
      have a' := f3 g' hg'
      rw [← e] at a'
      exact hD _ (f1 g hg) _ (f2 g hg) (mem_filter.1 hg).1 (mem_filter.1 hg').1 (add_left_cancel (a.trans a'.symm))
    obtain ⟨g, gH, gb⟩ := exists_mem_notMem_of_card_lt_card (b.trans_lt lt)
    refine ⟨Fin.snoc (α := fun _ => Γ) h g, fun i => ?_, fun w hw n => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using gH
      · simpa using hh i
    · have e : comb w (Fin.snoc (α := fun _ => Γ) h g) = comb (Fin.init w) h + w (Fin.last m) • g := by
        simp [comb, Fin.sum_univ_castSucc, Fin.init]
      rw [e]
      by_cases l : w (Fin.last m) = 0
      · rw [l, zero_smul, add_zero]
        refine h3 _ (mem_image_of_mem _ hw) fun z => n (funext fun i => ?_)
        refine Fin.lastCases l (fun i => ?_) i
        exact congrFun z i
      · exact fun z => gb (mem_filter.2 ⟨gH, w, hw, l, z⟩)

theorem comb_add {m : ℕ} (w w' : Fin m → ℤ) (h : Fin m → Γ) : comb (w + w') h = comb w h + comb w' h := by simp [comb, add_smul, sum_add_distrib]
theorem comb_sub {m : ℕ} (w w' : Fin m → ℤ) (h : Fin m → Γ) : comb (w - w') h = comb w h - comb w' h := by simp [comb, sub_smul, sum_sub_distrib]

/-- Different integer vectors give different points, for a good choice from `H`. -/
theorem choice_injective {V : Type*} [Fintype V] {m : ℕ} (c : V → Fin m → ℤ) (inj : Function.Injective c) (H : Finset Γ)
    (act : ∀ u v i, c u i ≠ c v i → Set.InjOn (fun x => (c u i - c v i) • x) (H : Set Γ)) (lt : Fintype.card V ^ 2 < H.card) :
    ∃ h : Fin m → Γ, (∀ i, h i ∈ H) ∧ Function.Injective fun u => comb (c u) h := by
  classical
  obtain ⟨h, h1, h2⟩ := choice H m (univ.image fun q : V × V => c q.1 - c q.2) (by
    intro w hw i n
    obtain ⟨q, _, rfl⟩ := mem_image.1 hw
    exact act _ _ _ (sub_ne_zero.1 n)) ((card_image_le.trans (by rw [card_univ, Fintype.card_prod, sq])).trans_lt lt)
  refine ⟨h, h1, fun u v e => ?_⟩
  by_contra n
  refine h2 (c u - c v) (mem_image.2 ⟨(u, v), mem_univ _, rfl⟩) (sub_ne_zero.2 (inj.ne n)) ?_
  rw [comb_sub]; exact sub_eq_zero.2 e

/-- A large set has a large subset on which `j • x` is injective or constant. -/
theorem split_one [DecidableEq Γ] (f : Γ → Γ) (S : Finset Γ) (N : ℕ) (h : N * N ≤ S.card) :
    ∃ T ⊆ S, N ≤ T.card ∧ (Set.InjOn f (T : Set Γ) ∨ ∀ x ∈ T, ∀ y ∈ T, f x = f y) := by
  by_cases q : N ≤ (S.image f).card
  · obtain ⟨T, T1, T2, T3⟩ := exists_subset_injOn_image_eq_of_surjOn (f := f) S (S.image f) (fun y hy => by simpa using hy)
    refine ⟨T, T1, ?_, Or.inl T2⟩
    rw [← T3, card_image_of_injOn T2] at q; exact q
  · by_contra c
    push Not at c
    have : ∀ y ∈ S.image f, (S.filter fun x => f x = y).card ≤ N := fun y _ => by
      by_contra z
      obtain ⟨_, x, hx, y', hy', n⟩ := c _ (filter_subset _ _) (not_le.1 z).le
      exact n (((mem_filter.1 hx).2).trans ((mem_filter.1 hy').2).symm)
    have a := card_le_mul_card_image S N this
    have : N * (S.image f).card < N * N := Nat.mul_lt_mul_of_pos_left (not_le.1 q) (by omega)
    omega

theorem split (J N : ℕ) : ∃ d, ∀ (Γ : Type) [AddCommGroup Γ] (S : Finset Γ), d ≤ S.card →
    ∃ T ⊆ S, N ≤ T.card ∧ ∀ j, 1 ≤ j → j ≤ J → (Set.InjOn (fun x => j • x) (T : Set Γ) ∨ ∀ x ∈ T, ∀ y ∈ T, j • x = j • y) := by
  classical
  induction J generalizing N with
  | zero => exact ⟨N, fun Γ _ S h => ⟨S, Subset.rfl, h, fun j a b => by omega⟩⟩
  | succ J ih =>
    obtain ⟨d, hd⟩ := ih (N * N)
    refine ⟨d, fun Γ _ S h => ?_⟩
    obtain ⟨T, T1, T2, T3⟩ := hd Γ S h
    obtain ⟨U, U1, U2, U3⟩ := split_one (fun x => (J + 1) • x) T N T2
    refine ⟨U, U1.trans T1, U2, fun j a b => ?_⟩
    rcases b.eq_or_lt with rfl | b
    · exact U3
    · rcases T3 j a (by omega) with q | q
      · exact Or.inl (q.mono (by exact_mod_cast U1))
      · exact Or.inr fun x hx y hy => q x (U1 hx) y (U1 hy)

theorem injOn_int {H : Set Γ} {a : ℤ} (h : Set.InjOn (fun x => a.natAbs • x) H) : Set.InjOn (fun x => a • x) H := by
  intro x hx y hy e
  refine h hx hy ?_
  change a • x = a • y at e
  change a.natAbs • x = a.natAbs • y
  rcases Int.natAbs_eq a with q | q
  · rw [q, natCast_zsmul, natCast_zsmul] at e; exact e
  · rw [q, neg_smul, neg_smul, natCast_zsmul, natCast_zsmul, neg_inj] at e; exact e
end

/-! ## Graphs that fit are forced -/

/-- The form over the half-integers, with all entries doubled. -/
def FitsInt {V : Type*} (F : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (c : V → Fin m → ℤ), Function.Injective c ∧ ∀ u v, F.Adj u v → ∃ i, c u + c v = Pi.single i 2

theorem forced_of_fits {V : Type*} [Fintype V] {F : SimpleGraph V} (h0 : FitsInt F) (h : ∀ g, Odd g → 3 ≤ g → Fits g F) : ∃ d, ForcedFrom d F := by
  classical
  obtain ⟨m, c, inj, edge⟩ := h0
  let J := ∑ u, ∑ v, ∑ i, (c u i - c v i).natAbs
  have hJ : ∀ u v i, (c u i - c v i).natAbs ≤ J := fun u v i =>
    (single_le_sum (f := fun i => (c u i - c v i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      ((single_le_sum (f := fun v => ∑ i, (c u i - c v i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans
        (single_le_sum (f := fun u => ∑ v, ∑ i, (c u i - c v i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ u)))
  obtain ⟨d, hd⟩ := split J (Fintype.card V ^ 2 + 2)
  refine ⟨d, fun Γ _ _ odd S hS => ?_⟩
  obtain ⟨T, TS, T2, T3⟩ := hd Γ S hS
  have dbl := double_bijective odd
  by_cases all : ∃ j, 1 ≤ j ∧ j ≤ J ∧ ∀ x ∈ T, ∀ y ∈ T, j • x = j • y
  · -- multiplication by some `j` is constant; take the smallest
    have hg := Nat.find_spec all
    have hmin := fun j (q : j < Nat.find all) => Nat.find_min all q
    set g := Nat.find all
    obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.1 (show 1 < T.card by omega)
    have g1 : g ≠ 1 := fun e => xy (by have := hg.2.2 x hx y hy; rwa [e, one_smul, one_smul] at this)
    have godd : Odd g := by
      by_contra n
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 n
      refine hmin k (by omega) ⟨by omega, by omega, fun x hx y hy => dbl.1 ?_⟩
      change k • x + k • x = k • y + k • y
      rw [← add_smul, ← add_smul, ← hk]; exact hg.2.2 x hx y hy
    have g3 : 3 ≤ g := by obtain ⟨k, hk⟩ := godd; omega
    have : NeZero g := ⟨by omega⟩
    obtain ⟨m, c, inj, edge⟩ := h g godd g3
    let H := T.image fun y => y - x
    have Hc : H.card = T.card := card_image_of_injective _ sub_left_injective
    have tor : ∀ t ∈ H, g • t = 0 := fun t ht => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 ht
      rw [smul_sub, hg.2.2 y hy x hx, sub_self]
    let c' : V → Fin m → ℤ := fun u i => (c u i).val
    obtain ⟨t, t1, t2⟩ := choice_injective c' (fun u v e => inj (funext fun i => ZMod.val_injective g (Int.ofNat_inj.1 (congrFun e i)))) H (fun u v i n => by
      have l1 := ZMod.val_lt (c u i)
      have l2 := ZMod.val_lt (c v i)
      have b1 : 1 ≤ (c' u i - c' v i).natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (sub_ne_zero.2 n))
      have b2 : (c' u i - c' v i).natAbs < g := by simp only [c']; omega
      refine injOn_int fun a ha b hb e => ?_
      obtain ⟨a, ha', rfl⟩ := mem_image.1 (mem_coe.1 ha)
      obtain ⟨b, hb', rfl⟩ := mem_image.1 (mem_coe.1 hb)
      simp only [smul_sub] at e
      rcases T3 _ b1 (b2.le.trans hg.2.1) with q | q
      · rw [q ha' hb' (sub_left_injective e)]
      · exact (hmin _ b2 ⟨b1, b2.le.trans hg.2.1, q⟩).elim) (by omega)
    obtain ⟨z, hz⟩ := dbl.2 x
    refine ⟨fun u => z + comb (c' u) t, fun u v e => t2 (add_left_cancel e), fun u v a => ⟨fun e => a.ne (t2 (add_left_cancel e)), ?_⟩⟩
    obtain ⟨i, hi⟩ := edge u v a
    have s : comb (c' u) t + comb (c' v) t = t i := by
      rw [← comb_add, comb]
      have : ∀ j, (c' u + c' v) j • t j = if j = i then t i else 0 := fun j => by
        have e := congrFun hi j
        have k : ((c' u + c' v) j : ZMod g) = ((if j = i then 1 else 0 : ℤ) : ZMod g) := by
          rw [Pi.add_apply] at e
          simp only [c', Pi.add_apply, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
          rw [e]; by_cases ji : j = i
          · subst ji; simp
          · simp [ji]
        obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 k.symm
        rw [show (c' u + c' v) j = (if j = i then 1 else 0 : ℤ) + k * g by rw [mul_comm]; omega, add_smul, mul_smul, natCast_zsmul, tor _ (t1 j), smul_zero, add_zero]
        by_cases ji : j = i
        · subst ji; simp
        · simp [ji]
      rw [sum_congr rfl fun j _ => this j]; simp
    obtain ⟨y, hy, e⟩ := mem_image.1 (t1 i)
    have : z + comb (c' u) t + (z + comb (c' v) t) = y := by
      rw [add_add_add_comm, s, ← e]
      change z + z = x at hz
      rw [hz]; abel
    rw [this]; exact TS hy
  · -- multiplication by every `j` is injective
    push Not at all
    choose half hh using dbl.2
    have hi : Function.Injective half := fun a b e => by rw [← hh a, ← hh b, e]
    obtain ⟨t, t1, t2⟩ := choice_injective c inj (T.image half) (fun u v i n => by
      have b1 : 1 ≤ (c u i - c v i).natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (sub_ne_zero.2 n))
      refine injOn_int fun a ha b hb e => ?_
      obtain ⟨a, ha', rfl⟩ := mem_image.1 (mem_coe.1 ha)
      obtain ⟨b, hb', rfl⟩ := mem_image.1 (mem_coe.1 hb)
      rcases T3 _ b1 (hJ u v i) with q | q
      · congr 1
        refine q ha' hb' ?_
        change (c u i - c v i).natAbs • a = (c u i - c v i).natAbs • b
        rw [← hh a, ← hh b]
        change _ • (half a + half a) = _ • (half b + half b)
        rw [smul_add, smul_add]; exact congrArg₂ (· + ·) e e
      · obtain ⟨x, hx, y, hy, n⟩ := all _ b1 (hJ u v i)
        exact (n (q x hx y hy)).elim) (by rw [card_image_of_injective _ hi]; omega)
    refine ⟨fun u => comb (c u) t, t2, fun u v a => ⟨t2.ne a.ne, ?_⟩⟩
    obtain ⟨i, e⟩ := edge u v a
    rw [← comb_add, e, comb, sum_eq_single i (fun j _ n => by rw [Pi.single_eq_of_ne n, zero_smul]) (fun n => (n (mem_univ _)).elim), Pi.single_eq_same, two_smul]
    obtain ⟨y, hy, q⟩ := mem_image.1 (t1 i)
    rw [← q]
    have := hh y
    change half y + half y = y at this
    rw [this]; exact TS hy

/-! ## From one large `g` to the half-integers -/

theorem walk_value {V : Type*} {F : SimpleGraph V} {g m : ℕ} {c : V → Fin m → ZMod g} (edge : ∀ u v, F.Adj u v → ∃ i, c u + c v = Pi.single i 1)
    {u v : V} (w : F.Walk u v) (i : Fin m) : ∃ k : ℤ, |k| ≤ w.length ∧ c v i = (-1) ^ w.length * c u i + k := by
  induction w with
  | nil => exact ⟨0, by simp, by simp⟩
  | @cons a b v h w ih =>
    obtain ⟨k, k1, k2⟩ := ih
    obtain ⟨j, hj⟩ := edge a b h
    have e := congrFun hj i
    rw [Pi.add_apply] at e
    let δ : ℤ := if i = j then 1 else 0
    have hδ : (Pi.single j 1 : Fin m → ZMod g) i = (δ : ZMod g) := by
      by_cases ij : i = j
      · subst ij; simp [δ]
      · simp [δ, ij]
    rw [hδ] at e
    have dl : |δ| ≤ 1 := by simp only [δ]; split_ifs <;> simp
    refine ⟨(-1) ^ w.length * δ + k, ?_, ?_⟩
    · have := abs_add_le ((-1) ^ w.length * δ) k
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at this
      rw [SimpleGraph.Walk.length_cons]; push_cast; linarith
    · rw [k2, SimpleGraph.Walk.length_cons, pow_succ]; push_cast; linear_combination (-1) ^ w.length * e

/-- There is a walk of even length (`p = true`) or odd length (`p = false`). -/
def Joined {V : Type*} (F : SimpleGraph V) (u v : V) (p : Bool) : Prop := ∃ w : F.Walk u v, decide (Even w.length) = p

theorem Joined.step {V : Type*} {F : SimpleGraph V} {r u v : V} {p : Bool} (h : Joined F r u p) (a : F.Adj u v) : Joined F r v (!p) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w.concat a, ?_⟩
  rw [SimpleGraph.Walk.length_concat]
  cases p <;> simp_all [Nat.even_add_one]

theorem short_walks {V : Type*} [Fintype V] (F : SimpleGraph V) :
    ∃ B : ℕ, ∀ u v p, Joined F u v p → ∃ w : F.Walk u v, decide (Even w.length) = p ∧ w.length ≤ B := by
  classical
  let f : V × V × Bool → ℕ := fun q => if h : Joined F q.1 q.2.1 q.2.2 then h.choose.length else 0
  refine ⟨∑ q, f q, fun u v p h => ⟨h.choose, h.choose_spec, ?_⟩⟩
  have := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ (u, v, p))
  simpa only [f, dite_eq_left h] using this

theorem fitsInt_of_fits {V : Type*} [Fintype V] (F : SimpleGraph V) : ∃ g₀ : ℕ, ∀ g, Odd g → g₀ ≤ g → Fits g F → FitsInt F := by
  classical
  obtain ⟨B, hB⟩ := short_walks F
  refine ⟨8 * B + 10, fun g odd big ⟨m, c, inj, edge⟩ => ?_⟩
  let r : V → V := fun u => (F.connectedComponentMk u).out
  have hr : ∀ u, ∃ p, Joined F (r u) u p := fun u => by
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (Quot.out_eq (F.connectedComponentMk u))
    exact ⟨_, w, rfl⟩
  have radj : ∀ u v, F.Adj u v → r u = r v := fun u v a => by
    simp only [r]; rw [SimpleGraph.ConnectedComponent.sound a.reachable]
  let mixed : V → Prop := fun q => ∃ x, Joined F q x true ∧ Joined F q x false
  let σ : V → ℤ := fun v => if mixed (r v) then 0 else if Joined F (r v) v true then 1 else -1
  have σ1 : ∀ v, |σ v| ≤ 1 := fun v => by simp only [σ]; split_ifs <;> simp
  have σadj : ∀ u v, F.Adj u v → σ u + σ v = 0 := by
    intro u v a
    simp only [σ, ← radj u v a]
    by_cases mx : mixed (r u)
    · simp [mx]
    simp only [mx, ite_false]
    by_cases pu : Joined F (r u) u true
    · have pv := pu.step a
      have : ¬ Joined F (r u) v true := fun q => mx ⟨v, q, pv⟩
      simp [pu, this]
    · obtain ⟨p, hp⟩ := hr u
      cases p with
      | true => exact (pu hp).elim
      | false =>
        have : Joined F (r u) v true := hp.step a
        simp [pu, this]
  let b : V → Fin m ⊕ V → ZMod g := fun v => Sum.elim (fun i => c v i - σ v * c (r v) i) fun q => if q = r v then (σ v : ZMod g) else 0
  have bi : Function.Injective b := by
    intro u v e
    have e1 : ∀ i, c u i - σ u * c (r u) i = c v i - σ v * c (r v) i := fun i => congrFun e (Sum.inl i)
    have e2 : ∀ q, (if q = r u then (σ u : ZMod g) else 0) = if q = r v then (σ v : ZMod g) else 0 := fun q => congrFun e (Sum.inr q)
    refine inj (funext fun i => ?_)
    have h1 := e1 i
    by_cases q : r u = r v
    · have h2 := e2 (r u)
      rw [ite_eq_left rfl, ite_eq_left q] at h2
      rw [h2, q] at h1; exact sub_left_injective h1
    · have h2 := e2 (r u)
      have h3 := e2 (r v)
      rw [ite_eq_left rfl, ite_eq_right q] at h2
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm q)] at h3
      rw [h2, ← h3] at h1; simpa using h1
  have small : ∀ v i, ∃ k : ℤ, |k| ≤ 4 * B + 2 ∧ 2 * b v i = k := by
    intro v i
    rcases i with i | q
    · change ∃ k : ℤ, _ ∧ 2 * (c v i - σ v * c (r v) i) = k
      have val : ∀ x p, Joined F (r v) x p → ∃ k : ℤ, |k| ≤ B ∧ c x i = (if p then 1 else -1) * c (r v) i + k := by
        intro x p h
        obtain ⟨w, w1, w2⟩ := hB _ _ _ h
        obtain ⟨k, k1, k2⟩ := walk_value edge w i
        refine ⟨k, k1.trans (by exact_mod_cast w2), ?_⟩
        rw [k2]
        cases p with
        | true => rw [(of_decide_eq_true w1).neg_one_pow]; simp
        | false => rw [(Nat.not_even_iff_odd.1 (of_decide_eq_false w1)).neg_one_pow]; simp
      by_cases mx : mixed (r v)
      · obtain ⟨x, x1, x2⟩ := mx
        obtain ⟨k1, a1, h1⟩ := val x _ x1
        obtain ⟨k2, a2, h2⟩ := val x _ x2
        obtain ⟨p, hp⟩ := hr v
        obtain ⟨k, a, h⟩ := val v _ hp
        have s0 : σ v = 0 := by simp only [σ]; rw [ite_eq_left ⟨x, x1, x2⟩]
        rw [abs_le] at a1 a2 a
        rw [s0]
        cases p with
        | true =>
          refine ⟨k2 - k1 + 2 * k, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
          simp at h1 h2 h
          rw [h]; push_cast; linear_combination h2 - h1
        | false =>
          refine ⟨k1 - k2 + 2 * k, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
          simp at h1 h2 h
          rw [h]; push_cast; linear_combination h1 - h2
      · by_cases pv : Joined F (r v) v true
        · obtain ⟨k, a, h⟩ := val v _ pv
          have s0 : σ v = 1 := by simp only [σ]; rw [ite_eq_right mx, ite_eq_left pv]
          rw [abs_le] at a
          refine ⟨2 * k, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
          simp at h
          rw [s0, h]; push_cast; ring
        · obtain ⟨p, hp⟩ := hr v
          cases p with
          | true => exact (pv hp).elim
          | false =>
            obtain ⟨k, a, h⟩ := val v _ hp
            have s0 : σ v = -1 := by simp only [σ]; rw [ite_eq_right mx, ite_eq_right pv]
            rw [abs_le] at a
            refine ⟨2 * k, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
            simp at h
            rw [s0, h]; push_cast; ring
    · change ∃ k : ℤ, _ ∧ 2 * (if q = r v then (σ v : ZMod g) else 0) = k
      have := abs_le.1 (σ1 v)
      by_cases h : q = r v
      · exact ⟨2 * σ v, abs_le.2 ⟨by linarith, by linarith⟩, by rw [ite_eq_left h]; push_cast; ring⟩
      · exact ⟨0, by rw [abs_zero]; positivity, by rw [ite_eq_right h]; simp⟩
  choose K K1 K2 using small
  have half : ∀ x y : ZMod g, 2 * x = 2 * y → x = y := fun x y e => by
    have : IsUnit ((2 : ℕ) : ZMod g) := (ZMod.isUnit_iff_coprime 2 g).2 (Nat.coprime_two_left.2 odd)
    exact this.mul_left_cancel (by exact_mod_cast e)
  let ε := (Fintype.equivFin (Fin m ⊕ V)).symm
  refine ⟨_, fun v i => K v (ε i), fun u v e => bi (funext fun i => half _ _ ?_), fun u v a => ?_⟩
  · rw [K2, K2]
    have := congrFun e (ε.symm i)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]
  · obtain ⟨j, hj⟩ := edge u v a
    refine ⟨ε.symm (Sum.inl j), funext fun i => ?_⟩
    let δ : ℤ := if ε i = Sum.inl j then 1 else 0
    have t : (Pi.single (ε.symm (Sum.inl j)) 2 : _ → ℤ) i = 2 * δ := by
      by_cases h : ε i = Sum.inl j
      · have : i = ε.symm (Sum.inl j) := by rw [← h]; simp
        rw [← this, Pi.single_eq_same]; simp [δ, h]
      · have : i ≠ ε.symm (Sum.inl j) := fun q => h (by rw [q]; simp)
        rw [Pi.single_eq_of_ne this]; simp [δ, h]
    rw [t, Pi.add_apply]
    have sum : b u (ε i) + b v (ε i) = (δ : ZMod g) := by
      have s := σadj u v a
      have s' : (σ u : ZMod g) + σ v = 0 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod g) s
      simp only [δ]
      generalize ε i = x
      rcases x with x | x
      · have := congrFun hj x
        rw [Pi.add_apply] at this
        change c u x - σ u * c (r u) x + (c v x - σ v * c (r v) x) = _
        rw [← radj u v a]
        have q : c u x - σ u * c (r u) x + (c v x - σ v * c (r u) x) = (c u x + c v x) := by linear_combination -(c (r u) x) * s'
        rw [q, this]
        by_cases h : x = j
        · subst h; simp
        · simp [h]
      · change (if x = r u then (σ u : ZMod g) else 0) + (if x = r v then (σ v : ZMod g) else 0) = _
        rw [← radj u v a]
        split_ifs <;> simp_all
    have z : ((K u (ε i) + K v (ε i) - 2 * δ : ℤ) : ZMod g) = 0 := by
      push_cast; rw [← K2, ← K2]; linear_combination 2 * sum
    have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 z
    have a1 := abs_le.1 (K1 u (ε i))
    have a2 := abs_le.1 (K1 v (ε i))
    have a3 : 0 ≤ δ ∧ δ ≤ 1 := by simp only [δ]; split_ifs <;> simp
    have big' : (8 * B + 10 : ℤ) ≤ g := by exact_mod_cast big
    have := Int.eq_zero_of_abs_lt_dvd dv (abs_lt.2 ⟨by linarith, by linarith⟩)
    linarith

/-- **Theorem.** A finite graph `F` is in the sum graph of every large enough set in every abelian group of odd order, if and only if it fits over `ℤ/g` for every odd `g ≥ 3`. -/
theorem forced_iff {V : Type*} [Fintype V] (F : SimpleGraph V) : (∃ d, ForcedFrom d F) ↔ ∀ g, Odd g → 3 ≤ g → Fits g F := by
  refine ⟨fun ⟨d, h⟩ g odd g3 => fits_of_forced h odd g3, fun h => ?_⟩
  obtain ⟨g₀, hg⟩ := fitsInt_of_fits F
  exact forced_of_fits (hg (2 * g₀ + 3) ⟨g₀ + 1, by ring⟩ (by omega) (h _ ⟨g₀ + 1, by ring⟩ (by omega))) h
end SumGraphs
