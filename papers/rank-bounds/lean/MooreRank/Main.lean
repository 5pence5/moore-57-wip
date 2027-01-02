import MooreRank.Dual
/-! # The rank of `A - I` over the field with three elements -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset
universe u'
variable {V : Type u'} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

theorem gram_sum_right {ι : Type*} (s : Finset ι) (X : Matrix V V K3) (Y : ι → Matrix V V K3)
    (φ : ι → K3) : gram G X (∑ i ∈ s, φ i • Y i) = ∑ i ∈ s, φ i * gram G X (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gram]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, gram_add_right, ih]
    congr 1
    simp only [gram, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

/-- edges, each written once -/
abbrev Ed (G : SimpleGraph V) (o : V → ℕ) := {x : V × V // G.Adj x.1 x.2 ∧ o x.1 < o x.2}

def edge {o : V → ℕ} (x : Ed G o) : Matrix V V K3 := wedge (u x.1.1) (u x.1.2)

theorem edge_apply {o : V → ℕ} (x : Ed G o) (p q : V) : edge x p q =
    (if p = x.1.1 then 1 else 0) * (if q = x.1.2 then 1 else 0) -
      (if p = x.1.2 then 1 else 0) * (if q = x.1.1 then 1 else 0) := by
  simp only [edge, wedge_apply, u_apply]

theorem edge_apply' {o : V → ℕ} (x : Ed G o) (p q : V) : edge x p q =
    (if p = x.1.1 ∧ q = x.1.2 then 1 else 0) - if p = x.1.2 ∧ q = x.1.1 then 1 else 0 := by
  rw [edge_apply, ite_zero_mul_ite_zero, ite_zero_mul_ite_zero, one_mul]

theorem edge_off {o : V → ℕ} (x : Ed G o) (p q : V) (h : ¬ G.Adj p q) : edge x p q = 0 := by
  have h1 : ¬ (p = x.1.1 ∧ q = x.1.2) := by rintro ⟨rfl, rfl⟩; exact h x.2.1
  have h2 : ¬ (p = x.1.2 ∧ q = x.1.1) := by rintro ⟨rfl, rfl⟩; exact h x.2.1.symm
  rw [edge_apply', ite_eq_right h1, ite_eq_right h2, sub_zero]

theorem gram_edge_left {o : V → ℕ} (x : Ed G o) {Y : Matrix V V K3} (hY : Yᵀ = -Y) :
    gram G (edge x) Y = -(N G * Y * N G) x.1.1 x.1.2 := by
  have h1 : (N G * Y * N G)ᵀ = -(N G * Y * N G) := by
    simp only [transpose_mul, hY, N_T]; simp [Matrix.mul_assoc]
  have h2 : (N G * Y * N G) x.1.2 x.1.1 = -(N G * Y * N G) x.1.1 x.1.2 :=
    congrFun (congrFun h1 x.1.1) x.1.2
  rw [gram]
  simp only [edge_apply, sub_mul, sum_sub_distrib]
  simp only [ite_mul, mul_ite, mul_one, mul_zero, one_mul, zero_mul]
  simp [h2]
  generalize (N G * Y * N G) x.1.1 x.1.2 = z; revert z; decide

theorem edge_rank (hG : Moore G k) [Nonempty V] (hk : (k : K3) = 0) (o : V → ℕ) :
    Fintype.card (Ed G o) ≤
      (of fun x y : Ed G o => gram G (edge x) (edge y)).rank + Fintype.card V := by
  let X : (Ed G o → K3) → Matrix V V K3 := fun φ => ∑ x, φ x • edge x
  let D : Matrix V (Ed G o) K3 := of fun p x => ∑ q, edge x p q
  have hX : ∀ φ p q, X φ p q = ∑ x, φ x * edge x p q := fun φ p q => by
    simp [X, Matrix.sum_apply]
  have hD : ∀ φ p, (D *ᵥ φ) p = ∑ q, X φ p q := fun φ p => by
    simp only [hX]; rw [sum_comm]
    simp only [D, mulVec, dotProduct, of_apply, sum_mul]
    exact sum_congr rfl fun x _ => sum_congr rfl fun q _ => by ring
  have hker : LinearMap.ker D.mulVecLin ≤
      LinearMap.range (of fun x y : Ed G o => gram G (edge x) (edge y)).mulVecLin := by
    intro φ hφ
    refine ⟨φ, ?_⟩
    ext x
    have hφ' : ∀ p, ∑ q, X φ p q = 0 := fun p => by
      rw [← hD]; exact congrFun hφ p
    have hT : (X φ)ᵀ = -X φ := by
      ext p q; rw [transpose_apply, Matrix.neg_apply, hX, hX, ← sum_neg_distrib]
      refine sum_congr rfl fun y _ => ?_
      have : edge y q p = - edge y p q := congrFun (congrFun (wedge_T _ _) p) q
      rw [this]; ring
    have h1 : gram G (edge x) (X φ) = X φ x.1.1 x.1.2 := by
      rw [gram_edge_left x hT, flow hG hk hT (fun p q h => by
        rw [hX]; exact sum_eq_zero fun y _ => by rw [edge_off y p q h, mul_zero]) hφ' x.2.1, neg_neg]
    have h2 : X φ x.1.1 x.1.2 = φ x := by
      rw [hX, sum_eq_single x]
      · have := x.2.1.ne
        simp [edge_apply, this]
      · rintro ⟨⟨p, q⟩, h3⟩ _ hne
        obtain ⟨⟨p', q'⟩, h4⟩ := x
        have a1 : ¬ (p' = p ∧ q' = q) := by rintro ⟨rfl, rfl⟩; exact hne rfl
        have a2 : ¬ (p' = q ∧ q' = p) := by
          rintro ⟨rfl, rfl⟩; exact absurd h3.2 (not_lt.2 h4.2.le)
        rw [edge_apply', ite_eq_right a1, ite_eq_right a2, sub_zero, mul_zero]
      · simp
    rw [← h2, ← h1, gram_sum_right]
    simp only [mulVecLin_apply, mulVec, dotProduct, of_apply]
    exact sum_congr rfl fun y _ => mul_comm _ _
  have h1 := Submodule.finrank_mono hker
  have h2 := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  rw [finrank_range_mulVecLin] at h1 h2
  have h3 := rank_le_card_height D
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

/-- A matrix with columns supported on `s` and row sums zero. -/
theorem rank_zero_sum {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n F)
    (s : Finset n) (h : ∀ p y, y ∉ s → X p y = 0) (h0 : ∀ p, ∑ y, X p y = 0) :
    X.rank ≤ s.card - 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y0, hy⟩
  · have : X = 0 := by ext p y; exact h p y (by simp)
    simp [this]
  have hX : X = X.submatrix id (fun y : {y // y ∈ s.erase y0} => (y : n)) *
      of fun (y : {y // y ∈ s.erase y0}) (z : n) => (if z = (y : n) then (1 : F) else 0) -
        if z = y0 then 1 else 0 := by
    ext p z
    simp only [Matrix.mul_apply, submatrix_apply, id, of_apply]
    rw [← sum_subtype (s.erase y0) (fun _ => Iff.rfl)
      (fun y => X p y * ((if z = y then (1 : F) else 0) - if z = y0 then 1 else 0))]
    have h1 : ∑ y ∈ s.erase y0, X p y = - X p y0 := by
      have h2 : ∑ y ∈ s, X p y = 0 := by
        rw [← h0 p]; exact sum_subset (subset_univ _) fun y _ hy => h p y hy
      rw [← add_sum_erase s _ hy] at h2
      linear_combination h2
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq]
    by_cases hz : z = y0
    · subst hz; simp [h1]
    · by_cases hz' : z ∈ s
      · simp [hz, hz']
      · simp [hz, hz', h p z hz']
  rw [hX]
  refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
  rw [Fintype.card_coe, card_erase_of_mem hy]

/-- the vector at `p`, moved into the space of the root -/
def omg (G : SimpleGraph V) [DecidableRel G.Adj] (v p : V) : V → K3 :=
  u p + a G v * fun q => b G p q + b G p v

section
variable (hG : Moore G k) [Nonempty V] (hk : (k : K3) = 0)
include hG hk

theorem omg_van (v p : V) : Van G v (omg G v p) := by
  intro j hj
  rw [omg, mulVec_add, N_u, Pi.add_apply]
  have h1 : (N G *ᵥ (a G v * fun q => b G p q + b G p v)) j =
      ∑ q, (a G v q * b G p q + a G v q * b G p v) - (b G p j + b G p v) := by
    have : (b G p j + b G p v) = ∑ q, if q = j then b G p j + b G p v else 0 := by simp
    rw [this, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [Pi.mul_apply]
    by_cases hq : q = j
    · subst hq; rw [N_self]; simp [a, hj.symm]
    · by_cases h : G.Adj q v
      · rw [N_far (Ne.symm hq) fun h' => hG.tri hj h' h]; simp [a, h, hq]
      · simp [a, h, hq]
  have h2 : ∑ q, a G v q * b G p q = b G p v := a_dot_b hG hk v p
  have h3 : ∑ q, a G v q * b G p v = 0 := by
    rw [← sum_mul]
    have := one_dot_a hG hk v
    simp only [dotProduct, Pi.one_apply, one_mul] at this
    rw [this, zero_mul]
  rw [h1, sum_add_distrib, h2, h3]; ring

theorem omg_gram (v p q : V) : omg G v p ⬝ᵥ (N G *ᵥ omg G v q) = (N G *ᵥ omg G v q) p := by
  conv_lhs => rw [omg]
  rw [add_dotProduct, u_dot, add_eq_left]
  refine sum_eq_zero fun i _ => ?_
  by_cases h : G.Adj i v
  · rw [omg_van hG hk v q i h.symm, mul_zero]
  · simp [a, h]

theorem card_nbr (v : V) : (univ.filter fun q => G.Adj v q).card = k := by
  have h := hG.regular v
  rwa [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at h

theorem omg_rank (v : V) : (N G).rank ≤
    (of fun p q => omg G v p ⬝ᵥ (N G *ᵥ omg G v q)).rank + k := by
  let R : Matrix V V K3 := of fun q p => a G v q * (b G p q + b G p v)
  have h1 : (of fun p q => omg G v p ⬝ᵥ (N G *ᵥ omg G v q)) = N G + N G * R := by
    ext p q
    rw [of_apply, omg_gram hG hk, omg, mulVec_add, N_u]; rfl
  have h2 : R.rank ≤ k := by
    rw [← card_nbr hG hk v]
    refine rank_le_card_of_support_subset R _ fun q hq => ?_
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    by_contra h
    apply hq
    ext p; simp [R, a, G.adj_comm q v, h]
  have h3 := rank_sub_le' (N G) (-(N G * R))
  rw [sub_neg_eq_add, rank_neg'] at h3
  rw [h1]
  exact h3.trans (Nat.add_le_add_left ((rank_mul_le_right _ _).trans h2) _)

theorem blk_rank {v : V} {ι : Type*} [Fintype ι] (ω : ι → V → K3) (hω : ∀ p, Van G v (ω p))
    {i m : V} (hm : G.Adj v m) :
    (of fun p q => e G (a G i * (N G *ᵥ ω q)) (a G m * (N G *ᵥ ω p))).rank ≤ k - 2 := by
  let X : Matrix ι V K3 := of fun p y => a G m y * (N G *ᵥ ω p) y
  have h1 : (of fun p q => e G (a G i * (N G *ᵥ ω q)) (a G m * (N G *ᵥ ω p))) =
      X * of fun y q => (A G *ᵥ (a G i * (N G *ᵥ ω q))) y := by
    ext p q
    rw [of_apply, e_symm]; rfl
  rw [h1]
  refine (rank_mul_le_left _ _).trans ((rank_zero_sum X
    ((univ.filter fun q => G.Adj m q).erase v) ?_ ?_).trans ?_)
  · intro p y hy
    simp only [mem_erase, mem_filter, mem_univ, true_and, not_and] at hy
    by_cases hv : y = v
    · subst hv; simp [X, (hω p).root hG hk]
    · simp [X, a, G.adj_comm y m, hy hv]
  · intro p
    have := a_dot_N hG hk m (ω p)
    rw [hω p m hm] at this
    exact this
  · rw [card_erase_of_mem (by simp [hm.symm]), card_nbr hG hk]; omega

/-- **All the information together.** Here `d` is the rank of `N`, `w` the dimension of the space
at a root and `h` the rank of the mixed products. -/
theorem summary (h3 : 3 ≤ k) : ∃ w h : ℕ, (N G).rank ≤ w + k ∧
    k * w ^ 2 ≤ (h + w) * (w + (k - 1) * (k - 2)) ∧
    Fintype.card V * k + 4 * (k - 3) + 2 * h ≤
      (N G).rank * ((N G).rank - 1) + 2 * Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have : Nonempty V := ⟨v⟩
  -- two neighbours and a leaf
  obtain ⟨c, hc⟩ : ∃ c, G.Adj v c := by
    have := card_nbr hG hk v
    obtain ⟨c, hc⟩ := card_pos.1 (by rw [this]; omega : 0 < (univ.filter fun q => G.Adj v q).card)
    exact ⟨c, by simpa using hc⟩
  obtain ⟨i, hi, hic⟩ : ∃ i, G.Adj v i ∧ i ≠ c := by
    have := card_nbr hG hk v
    obtain ⟨i, hi, h⟩ := exists_mem_ne (by rw [this]; omega) c
    exact ⟨i, by simpa using hi, h⟩
  obtain ⟨t, ht⟩ : ∃ t, Leaf G v i t := by
    have := card_nbr hG hk i
    obtain ⟨t, h, h'⟩ := exists_mem_ne (by rw [this]; omega) v
    exact ⟨t, hi, by simpa using h, h'⟩
  let T := {j // G.Adj v j ∧ j ≠ c ∧ j ≠ i}
  have hT : Fintype.card T = k - 2 := by
    have h1 : (univ.filter fun j => G.Adj v j ∧ j ≠ c ∧ j ≠ i) =
        ((univ.filter fun j => G.Adj v j).erase c).erase i := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_erase]; tauto
    rw [Fintype.card_subtype, h1, card_erase_of_mem, card_erase_of_mem, card_nbr hG hk]
    · omega
    · simp [hc]
    · simp [hi, hic]
  have hq : ∀ j : T, ∃ q s, Leaf G v c s ∧ G.Adj q j ∧ G.Adj q t ∧ G.Adj s q := by
    rintro ⟨j, hj, hjc, hji⟩
    have f := ht.far hG hj hji
    obtain ⟨q, h1, h2⟩ := hG.ex f.1.symm (fun h => f.2 h.symm)
    have hqv : q ≠ v := by rintro rfl; exact ht.far_root hG h2.symm
    have hcq : c ≠ q := by rintro rfl; exact hG.tri hc h1 hj.symm
    have hcq' : ¬ G.Adj c q := fun h => hqv (hG.uniq hjc h1 h.symm hj hc)
    obtain ⟨s, h3, h4⟩ := hG.ex hcq hcq'
    refine ⟨q, s, ⟨hc, h3.symm, ?_⟩, h1, h2, h4⟩
    rintro rfl; exact hG.tri hj h1.symm h4.symm
  choose q s hs hqj hqt hsq using hq
  have hst : ∀ j, s j ≠ t ∧ ¬ G.Adj (s j) t := fun j => by
    constructor
    · intro h
      exact (ht.far hG hc hic.symm).2 (h ▸ (hs j).hs.symm)
    · intro h; exact hG.tri (hsq j) (hqt j) h.symm
  have hpair : ∀ j j' : T, gram G (E G (u c) (u j)) (E G (om v c (s j')) (om v i t)) =
      (if j = j' then 1 else 0) - 1 := fun j j' => by
    rw [pair_dual hG hk (hs j') ht j.2.1 hic.symm j.2.2.1 j.2.2.2 (hst j').1 (hst j').2]
    congr 1
    rw [sum_eq_single (q j')]
    · have h1 : G.Adj (q j') j ↔ j = j' := by
        constructor
        · intro h
          by_contra hne
          have : q j' = v := hG.uniq (fun h' => hne (Subtype.ext h')) h (hqj j') j.2.1 j'.2.1
          exact ht.far_root hG (this ▸ hqt j').symm
        · rintro rfl; exact hqj _
      simp [a, h1, hqt j', (hsq j').symm]
    · intro x _ hx
      by_cases h1 : G.Adj x (s j')
      · by_cases h2 : G.Adj x t
        · exact absurd (hG.uniq (hst j').1 h1 h2 (hsq j').symm (hqt j')) hx
        · simp [a, h2]
      · simp [a, h1]
    · simp
  -- the matrices
  let Nb := {x // G.Adj v x}
  have hNb : Fintype.card Nb = k := by rw [Fintype.card_subtype, card_nbr hG hk]
  let ω := omg G v
  have hω : ∀ p, Van G v (ω p) := omg_van hG hk v
  let o : V → ℕ := fun x => (Fintype.equivFin V x : ℕ)
  have ho : Function.Injective o := fun x y h => (Fintype.equivFin V).injective (Fin.ext h)
  let H : Matrix (Nb × V) (Nb × V) K3 :=
    of fun x y => gram G (E G (u x.1) (ω x.2)) (E G (u y.1) (ω y.2))
  let P : Matrix T T K3 := of fun j j' => gram G (E G (u c) (u j)) (E G (om v c (s j')) (om v i t))
  let Γ : Matrix V V K3 := of fun p q => ω p ⬝ᵥ (N G *ᵥ ω q)
  let 𝓔 : Matrix (Ed G o) (Ed G o) K3 := of fun x y => gram G (edge x) (edge y)
  refine ⟨Γ.rank, H.rank, omg_rank hG hk v, ?_, ?_⟩
  · -- the block rank inequality
    let K : Matrix (Nb × V) (Nb × V) K3 := H + Γ.submatrix Prod.snd Prod.snd
    have hK1 : ∀ i, blk K i i = Γ := fun i => by
      ext p q
      change gram G (E G (u i) (ω p)) (E G (u i) (ω q)) + Γ p q = Γ p q
      rw [mixed_self hG hk (hω p) (hω q) i.2, zero_add]
    have hK2 : ∀ i m, i ≠ m → (blk K i m).rank ≤ k - 2 := fun i m him => by
      have : blk K i m = of fun p q => e G (a G i * (N G *ᵥ ω q)) (a G m * (N G *ᵥ ω p)) := by
        ext p q
        change gram G (E G (u i) (ω p)) (E G (u m) (ω q)) + ω p ⬝ᵥ (N G *ᵥ ω q) = _
        rw [mixed_ne hG hk (hω p) (hω q) i.2 m.2 fun h => him (Subtype.ext h), of_apply]; ring
      rw [this]; exact blk_rank hG hk ω hω m.2
    have good : Good.{u'} K3 (H.rank + Γ.rank) (Γ.rank + (k - 1) * (k - 2)) Γ.rank k := by
      refine ⟨Nb, V, V, inferInstance, inferInstance, inferInstance, K, ?_, hNb, ?_, ?_⟩
      · exact (rank_add_le' _ _).trans (Nat.add_le_add_left (rank_submatrix_le _ _ _) _)
      · intro i; rw [hK1]
      · intro i
        rw [← add_sum_erase _ _ (mem_univ i), hK1]
        refine Nat.add_le_add_left ((sum_le_card_nsmul _ _ (k - 2) fun m hm =>
          hK2 i m (ne_of_mem_erase hm).symm).trans ?_) _
        rw [card_erase_of_mem (mem_univ i), card_univ, hNb, smul_eq_mul]
    exact good.bound
  · -- all products together
    let L : Ed G o ⊕ (T ⊕ (T ⊕ (Nb × V))) → Matrix V V K3 :=
      Sum.elim edge (Sum.elim (fun j => E G (u c) (u j)) (Sum.elim
        (fun j => E G (om v c (s j)) (om v i t)) fun x => E G (u x.1) (ω x.2)))
    let R : Ed G o ⊕ (T ⊕ (T ⊕ (Nb × V))) → Matrix V V K3 :=
      Sum.elim edge (Sum.elim (fun j => E G (om v c (s j)) (om v i t)) (Sum.elim
        (fun j => E G (u c) (u j)) fun x => E G (u x.1) (ω x.2)))
    have hL : ∀ x, (L x)ᵀ = -L x := by
      rintro (x | x | x | x)
      · exact wedge_T _ _
      all_goals exact E_T _ _
    have hR : ∀ x, (R x)ᵀ = -R x := by
      rintro (x | x | x | x)
      · exact wedge_T _ _
      all_goals exact E_T _ _
    have h1 := gram_rank (G := G) L R hL hR
    let C : Matrix (T ⊕ (Nb × V)) T K3 := of fun x y => gram G (L (.inr (.inr x))) (R (.inr (.inl y)))
    let Y : Matrix (Nb × V) T K3 := of fun x y => gram G (E G (u x.1) (ω x.2)) (E G (u c) (u y))
    let Z : Matrix T (Nb × V) K3 :=
      of fun x y => gram G (E G (om v c (s x)) (om v i t)) (E G (u y.1) (ω y.2))
    have h2 : (of fun x y => gram G (L x) (R y)) =
        fromBlocks 𝓔 0 0 (fromBlocks P 0 C (fromBlocks Pᵀ Z 0 H)) := by
      ext (x | x | x | x) (y | y | y | y)
      · rfl
      · exact gram_edge hG hk (edge_off x) _ _
      · exact gram_edge hG hk (edge_off x) _ _
      · exact gram_edge hG hk (edge_off x) _ _
      · exact (gram_symm _ _).trans (gram_edge hG hk (edge_off y) _ _)
      · rfl
      · exact pair_pair hG hk hc x.2.1 y.2.1 x.2.2.1.symm y.2.2.1.symm
      · exact pair_mixed hG hk (hω _) hc x.2.1 y.1.2
      · exact (gram_symm _ _).trans (gram_edge hG hk (edge_off y) _ _)
      · rfl
      · exact gram_symm _ _
      · rfl
      · exact (gram_symm _ _).trans (gram_edge hG hk (edge_off y) _ _)
      · rfl
      · exact (gram_symm _ _).trans (pair_mixed hG hk (hω _) hc y.2.1 x.1.2)
      · rfl
    have h4 := rank_lower 𝓔 0 (fromBlocks P 0 C (fromBlocks Pᵀ Z 0 H))
    have h5 := rank_lower P C (fromBlocks Pᵀ Z 0 H)
    have h6 : P.rank + H.rank ≤ (fromBlocks Pᵀ Z 0 H).rank := by
      have := rank_lower P Zᵀ Hᵀ
      rw [rank_transpose, ← rank_transpose (fromBlocks P 0 Zᵀ Hᵀ), fromBlocks_transpose] at this
      simpa using this
    have h7 : k - 3 ≤ P.rank := by
      have e1 : (1 : Matrix T T K3) = P + vecMulVec (fun _ => 1) (fun _ => 1) := by
        ext j j'; simp [P, hpair, Matrix.one_apply, vecMulVec_apply]
      have e2 := rank_add_le' P (vecMulVec (fun _ => 1) (fun _ => 1))
      rw [← e1, rank_one, hT] at e2
      have e3 := rank_vecMulVec_le (fun _ : T => (1 : K3)) (fun _ : T => (1 : K3))
      omega
    have h8 := edge_rank hG hk o
    have h9 : 2 * Fintype.card (Ed G o) = Fintype.card V * k := by
      rw [two_card_lt G.Adj (fun _ _ h => h.symm) (fun a => G.irrefl) o ho]
      rw [card_filter, Fintype.sum_prod_type]
      simp only [← card_filter, card_nbr hG hk]
      rw [sum_const, card_univ, smul_eq_mul]
    rw [h2] at h1
    change _ ≤ 𝓔.rank + _ at h8
    omega

end
end MooreRank
