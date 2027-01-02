import SumGraphs.Basic
/-! # Graphs that every large sum graph contains

Let `F` be a finite graph. Give each vertex `u` an integer vector `c u` with `m` entries so that on every edge `c u + c v` is twice a unit vector.
Let `S` be a large set in an abelian group of odd order. Then the sum graph of `S` contains `F`, if the nonzero entries of all differences `c u - c v` are
prime to the order of the group. The vertex `u` goes to the combination of half-elements of `S` with coefficients `c u`.
The odd graphs are the case where all entries are `±1`. -/
set_option linter.unusedSectionVars false
namespace SumGraphs
open Finset

variable {Γ : Type*} [AddCommGroup Γ]

/-- The combination with coefficients `w`. -/
def comb {m : ℕ} (w : Fin m → ℤ) (h : Fin m → Γ) : Γ := ∑ i, w i • h i

variable [Fintype Γ] [DecidableEq Γ]

theorem zsmul_inj {a : ℤ} (ha : a.natAbs.Coprime (Fintype.card Γ)) {x y : Γ} (h : a • x = a • y) : x = y := by
  have e : a • (x - y) = 0 := by rw [smul_sub, h, sub_self]
  have e1 : a.natAbs • (x - y) = 0 := by
    rcases Int.natAbs_eq a with q | q
    · rw [q, natCast_zsmul] at e; exact e
    · rw [q, neg_smul, natCast_zsmul, neg_eq_zero] at e; exact e
  have e2 := addOrderOf_dvd_of_nsmul_eq_zero e1
  have e3 : addOrderOf (x - y) ∣ Fintype.card Γ := addOrderOf_dvd_card
  have := Nat.eq_one_of_dvd_coprimes ha e2 e3
  exact sub_eq_zero.1 (AddMonoid.addOrderOf_eq_one_iff.1 this)

/-- Few choices from `H` make one of the combinations in `D` vanish. -/
theorem generic (H : Finset Γ) : ∀ (m : ℕ) (D : Finset (Fin m → ℤ)), (∀ w ∈ D, ∀ i, w i ≠ 0 → (w i).natAbs.Coprime (Fintype.card Γ)) →
    (H.card - D.card) ^ m ≤ ((Fintype.piFinset fun _ : Fin m => H).filter fun h => ∀ w ∈ D, w ≠ 0 → comb w h ≠ 0).card := by
  intro m
  induction m with
  | zero =>
    intro D _
    rw [pow_zero, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
    refine ⟨Fin.elim0, ?_⟩
    simp only [mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => i.elim0, fun w _ n => (n (funext fun i => i.elim0)).elim⟩
  | succ m ih =>
    intro D hD
    let D' : Finset (Fin m → ℤ) := D.image Fin.init
    have hD' : ∀ w ∈ D', ∀ i, w i ≠ 0 → (w i).natAbs.Coprime (Fintype.card Γ) := by
      intro w hw i
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
      exact hD v hv i.castSucc
    let good := (Fintype.piFinset fun _ : Fin m => H).filter fun h => ∀ w ∈ D', w ≠ 0 → comb w h ≠ 0
    let next : (Fin m → Γ) → Finset Γ := fun h => H.filter fun g => ∀ w ∈ D, w (Fin.last m) ≠ 0 → comb (Fin.init w) h + w (Fin.last m) • g ≠ 0
    have hn : ∀ h, H.card - D.card ≤ (next h).card := by
      intro h
      let bad := H.filter fun g => ∃ w ∈ D, w (Fin.last m) ≠ 0 ∧ comb (Fin.init w) h + w (Fin.last m) • g = 0
      have b : bad.card ≤ D.card := by
        have : ∀ g ∈ bad, ∃ w ∈ D, w (Fin.last m) ≠ 0 ∧ comb (Fin.init w) h + w (Fin.last m) • g = 0 := fun g hg => (mem_filter.1 hg).2
        choose! f f1 f2 f3 using this
        refine card_le_card_of_injOn f f1 fun g hg g' hg' e => ?_
        have a := f3 g hg
        have a' := f3 g' hg'
        rw [← e] at a'
        exact zsmul_inj (hD _ (f1 g hg) _ (f2 g hg)) (add_left_cancel (a.trans a'.symm))
      have s : H ⊆ next h ∪ bad := by
        intro g hg
        by_cases q : ∃ w ∈ D, w (Fin.last m) ≠ 0 ∧ comb (Fin.init w) h + w (Fin.last m) • g = 0
        · exact mem_union_right _ (mem_filter.2 ⟨hg, q⟩)
        · push Not at q
          exact mem_union_left _ (mem_filter.2 ⟨hg, q⟩)
      have := (card_le_card s).trans (card_union_le _ _)
      omega
    have c : (H.card - D.card) ^ (m + 1) ≤ (good.sigma next).card := by
      rw [card_sigma, pow_succ]
      calc _ ≤ good.card * (H.card - D.card) := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.sub_le_sub_left card_image_le _) _).trans (ih D' hD'))
        _ = ∑ _h ∈ good, (H.card - D.card) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun h _ => hn h
    refine c.trans (card_le_card_of_injOn (fun q => Fin.snoc (α := fun _ => Γ) q.1 q.2) (fun q hq => ?_) fun q _ q' _ e => ?_)
    · obtain ⟨h1, h2⟩ := mem_sigma.1 hq
      obtain ⟨h1, h3⟩ := mem_filter.1 h1
      obtain ⟨h2, h4⟩ := mem_filter.1 h2
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, fun w hw n => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using h2
        · simpa using Fintype.mem_piFinset.1 h1 i
      · have e : comb w (Fin.snoc (α := fun _ => Γ) q.1 q.2) = comb (Fin.init w) q.1 + w (Fin.last m) • q.2 := by
          simp [comb, Fin.sum_univ_castSucc, Fin.init]
        rw [e]
        by_cases l : w (Fin.last m) = 0
        · rw [l, zero_smul, add_zero]
          refine h3 _ (mem_image_of_mem _ hw) fun z => n (funext fun i => ?_)
          refine Fin.lastCases l (fun i => ?_) i
          exact congrFun z i
        · exact h4 w hw l
    · obtain ⟨a, b⟩ := q
      obtain ⟨a', b'⟩ := q'
      have e1 := Fin.snoc_injective2 (α := fun _ : Fin (m + 1) => Γ) e
      rw [Sigma.mk.injEq]
      exact ⟨e1.1, heq_of_eq e1.2⟩

open Classical in
/-- **Theorem.** Let `c` give every vertex of `F` an integer vector with `c u + c v = 2 eᵢ` on every edge, such that every `i` occurs. In an abelian group of odd
order, let the nonzero entries of the differences `c u - c v` be prime to the order. Then the sum graph of any `d` elements has at least
`(d - f²) ^ m` labelled copies of `F`, where `F` has `f` vertices. -/
theorem forced {V : Type*} [Fintype V] (F : SimpleGraph V) {m : ℕ} (c : V → Fin m → ℤ) (edge : ∀ u v, F.Adj u v → ∃ i, c u + c v = Pi.single i 2)
    (used : ∀ i, ∃ u v, c u + c v = Pi.single i 2) (inj : Function.Injective c) (odd : Odd (Fintype.card Γ))
    (cop : ∀ u v i, c u i ≠ c v i → (c u i - c v i).natAbs.Coprime (Fintype.card Γ)) (S : Finset Γ) :
    (S.card - Fintype.card V ^ 2) ^ m ≤ (univ.filter fun φ : V → Γ => Function.Injective φ ∧ ∀ u v, F.Adj u v → (sumGraph S).Adj (φ u) (φ v)).card := by
  let H : Finset Γ := univ.filter fun x => x + x ∈ S
  have hH : H.card = S.card := by
    refine card_bij (fun x _ => x + x) (fun x hx => (mem_filter.1 hx).2) (fun x _ y _ e => (double_bijective odd).1 e) fun y hy => ?_
    obtain ⟨x, rfl⟩ := (double_bijective odd).2 y
    exact ⟨x, mem_filter.2 ⟨mem_univ _, hy⟩, rfl⟩
  let D : Finset (Fin m → ℤ) := univ.image fun q : V × V => c q.1 - c q.2
  have hD : D.card ≤ Fintype.card V ^ 2 := card_image_le.trans (by rw [card_univ, Fintype.card_prod, sq])
  have g := generic H m D (by
    intro w hw i n
    obtain ⟨q, _, rfl⟩ := mem_image.1 hw
    exact cop _ _ _ (sub_ne_zero.1 n))
  rw [hH] at g
  refine ((Nat.pow_le_pow_left (Nat.sub_le_sub_left hD _) _).trans g).trans ?_
  have add : ∀ (h : Fin m → Γ) u v i, c u + c v = Pi.single i 2 → comb (c u) h + comb (c v) h = h i + h i := by
    intro h u v i e
    have : comb (c u) h + comb (c v) h = comb (c u + c v) h := by simp [comb, add_smul, sum_add_distrib]
    rw [this, e, comb, sum_eq_single i (fun j _ n => by rw [Pi.single_eq_of_ne n, zero_smul]) (fun n => (n (mem_univ _)).elim), Pi.single_eq_same, two_smul]
  refine card_le_card_of_injOn (fun h u => comb (c u) h) (fun h hh => ?_) fun h _ h' _ e => funext fun i => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hh
    have I : Function.Injective fun u => comb (c u) h := by
      intro u v e
      by_contra n
      refine h2 (c u - c v) (mem_image.2 ⟨(u, v), mem_univ _, rfl⟩) (sub_ne_zero.2 (inj.ne n)) ?_
      have : comb (c u - c v) h = comb (c u) h - comb (c v) h := by simp [comb, sub_smul, sum_sub_distrib]
      rw [this]; exact sub_eq_zero.2 e
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, I, fun u v a => ⟨I.ne a.ne, ?_⟩⟩)
    obtain ⟨i, hi⟩ := edge u v a
    rw [add h u v i hi]
    exact (mem_filter.1 (Fintype.mem_piFinset.1 h1 i)).2
  · obtain ⟨u, v, q⟩ := used i
    apply (double_bijective odd).1
    change h i + h i = h' i + h' i
    rw [← add h u v i q, ← add h' u v i q]
    exact congrArg₂ (· + ·) (congrFun e u) (congrFun e v)

/-- The odd graph: the `r`-subsets of a set of `2 r + 1` elements, joined if they are disjoint. -/
def oddGraph (r : ℕ) : SimpleGraph {A : Finset (Fin (2 * r + 1)) // A.card = r} where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- **Odd graphs.** In an abelian group of odd order the sum graph of any `d` elements has at least `(d - f²) ^ (2 r + 1)` labelled copies of the odd graph on
`r`-subsets, where `f` is the number of `r`-subsets. -/
theorem odd_graphs (r : ℕ) (odd : Odd (Fintype.card Γ)) (S : Finset Γ) :
    (S.card - (2 * r + 1).choose r ^ 2) ^ (2 * r + 1) ≤ (univ.filter fun φ : {A : Finset (Fin (2 * r + 1)) // A.card = r} → Γ =>
      Function.Injective φ ∧ ∀ A B, (oddGraph r).Adj A B → (sumGraph S).Adj (φ A) (φ B)).card := by
  have f : Fintype.card {A : Finset (Fin (2 * r + 1)) // A.card = r} = (2 * r + 1).choose r := by rw [Fintype.card_finset_len, Fintype.card_fin]
  let c : {A : Finset (Fin (2 * r + 1)) // A.card = r} → Fin (2 * r + 1) → ℤ := fun A i => if i ∈ A.1 then -1 else 1
  have dis : ∀ (A B : {A : Finset (Fin (2 * r + 1)) // A.card = r}) i, Disjoint A.1 B.1 → i ∉ A.1 → i ∉ B.1 → c A + c B = Pi.single i 2 := by
    intro A B i d ia ib
    have u : insert i (A.1 ∪ B.1) = univ := by
      rw [← card_eq_iff_eq_univ, card_insert_of_notMem (by simp [ia, ib]), card_union_of_disjoint d, A.2, B.2, Fintype.card_fin]; ring
    funext j
    by_cases ji : j = i
    · subst ji; simp [c, ia, ib]
    · have : j ∈ insert i (A.1 ∪ B.1) := u ▸ mem_univ j
      simp only [mem_insert, ji, false_or, mem_union] at this
      rw [Pi.single_eq_of_ne ji]
      rcases this with h | h
      · simp [c, h, disjoint_left.1 d h]
      · simp [c, h, disjoint_right.1 d h]
  have := forced (Γ := Γ) (oddGraph r) c (fun A B h => ?_) (fun i => ?_) (fun A B h => ?_) odd (fun A B i _ => ?_) S
  · rw [f] at this; convert this
  · have : ((A.1 ∪ B.1)ᶜ).Nonempty := by
      rw [← card_pos, card_compl, card_union_of_disjoint h.2, A.2, B.2, Fintype.card_fin]; omega
    obtain ⟨i, hi⟩ := this
    simp only [mem_compl, mem_union, not_or] at hi
    exact ⟨i, dis A B i h.2 hi.1 hi.2⟩
  · obtain ⟨A, hA, cA⟩ := exists_subset_card_eq (s := (univ.erase i : Finset (Fin (2 * r + 1)))) (n := r) (by simp; omega)
    have cB : ((univ.erase i) \ A).card = r := by rw [card_sdiff_of_subset hA, cA]; simp; omega
    exact ⟨⟨A, cA⟩, ⟨_, cB⟩, dis _ _ i disjoint_sdiff (fun h => by simpa using hA h) (by simp)⟩
  · refine Subtype.ext (Finset.ext fun i => ?_)
    have := congrFun h i
    by_cases a : i ∈ A.1 <;> by_cases b : i ∈ B.1 <;> simp [c, a, b] at this ⊢
  · by_cases a : i ∈ A.1 <;> by_cases b : i ∈ B.1 <;> simp_all [c, Nat.coprime_two_left]
end SumGraphs
