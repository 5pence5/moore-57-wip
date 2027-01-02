import General.Sharp

/-!
# At most `n + 1` missing lines can be restored, in one way

`n² + n + 1` points and a family of sets of `n + 1` points, any two with exactly one common point.
If at most `n + 1` lines are missing from `n² + n + 1`, the family extends to all lines of a
projective plane, in exactly one way. This is the lemma "Restoring lines" in J. Davies, Completing
rectangle-free arrays to projective planes, 2026. The proof follows his.
-/

namespace General
open Finset Classical
set_option linter.unusedSectionVars false

variable {P : Type*} [Fintype P] {n : ℕ}

/-- sets of `n + 1` points, any two with exactly one common point -/
structure Fam (F : Finset (Finset P)) (n : ℕ) : Prop where
  size : ∀ L ∈ F, #L = n + 1
  meet : ∀ L ∈ F, ∀ K ∈ F, L ≠ K → #(L ∩ K) = 1

noncomputable def ldeg (F : Finset (Finset P)) (x : P) : ℕ := #{L ∈ F | x ∈ L}

lemma Fam.one {F : Finset (Finset P)} (h : Fam F n) {L K : Finset P} (hL : L ∈ F) (hK : K ∈ F)
    (hne : L ≠ K) {x y : P} (h1 : x ∈ L) (h2 : x ∈ K) (h3 : y ∈ L) (h4 : y ∈ K) : x = y :=
  card_le_one.1 (h.meet L hL K hK hne).le x (mem_inter.2 ⟨h1, h2⟩) y (mem_inter.2 ⟨h3, h4⟩)

/-- the points joined to `x` -/
noncomputable def cov (F : Finset (Finset P)) (x : P) : Finset P :=
  {L ∈ F | x ∈ L}.biUnion fun L => L.erase x

lemma Fam.card_cov {F : Finset (Finset P)} (h : Fam F n) (x : P) : #(cov F x) = ldeg F x * n := by
  unfold cov ldeg
  rw [card_biUnion, sum_const_nat]
  · intro L hL
    have hL := mem_filter.1 hL
    rw [card_erase_of_mem hL.2, h.size L hL.1]; rfl
  · intro L hL K hK hne
    have hL := mem_filter.1 hL
    have hK := mem_filter.1 hK
    change Disjoint (L.erase x) (K.erase x)
    rw [disjoint_left]
    intro y h1 h2
    exact (mem_erase.1 h1).1 (h.one hL.1 hK.1 hne (mem_erase.1 h1).2 (mem_erase.1 h2).2 hL.2 hK.2)

lemma cov_sub (F : Finset (Finset P)) (x : P) : cov F x ⊆ univ.erase x := by
  intro y hy
  obtain ⟨L, -, h2⟩ := mem_biUnion.1 hy
  exact mem_erase.2 ⟨(mem_erase.1 h2).1, mem_univ _⟩

lemma Fam.ldeg_le {F : Finset (Finset P)} (h : Fam F n) (hn : 1 ≤ n)
    (hP : Fintype.card P = n ^ 2 + n + 1) (x : P) : ldeg F x ≤ n + 1 := by
  have := card_le_card (cov_sub F x)
  rw [h.card_cov, card_erase_of_mem (mem_univ _), card_univ, hP] at this
  have e : (n + 1) * n = n ^ 2 + n + 1 - 1 := by rw [Nat.add_sub_cancel]; ring
  rw [← e] at this
  exact Nat.le_of_mul_le_mul_right this hn

lemma Fam.sum_ldeg {F : Finset (Finset P)} (h : Fam F n) : ∑ x, ldeg F x = #F * (n + 1) := by
  unfold ldeg
  simp_rw [card_filter]
  rw [sum_comm, sum_const_nat]
  intro L hL; rw [← h.size L hL]; simp

lemma Fam.sum_sq {F : Finset (Finset P)} (h : Fam F n) :
    ∑ x, (ldeg F x : ℤ) * ldeg F x = #F * (#F + n) := by
  have h1 : ∀ x, (ldeg F x : ℤ) * ldeg F x = ∑ L ∈ F, ∑ K ∈ F, if x ∈ L ∩ K then 1 else 0 := by
    intro x
    unfold ldeg
    rw [card_filter]; push_cast
    rw [sum_mul_sum]
    refine sum_congr rfl fun L _ => sum_congr rfl fun K _ => ?_
    by_cases a : x ∈ L <;> by_cases b : x ∈ K <;> simp [a, b]
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ L ∈ F, ∑ x, ∑ K ∈ F, (if x ∈ L ∩ K then (1 : ℤ) else 0) = #F + n := by
    intro L hL
    rw [sum_comm]
    have h3 : ∀ K ∈ F, ∑ x, (if x ∈ L ∩ K then (1 : ℤ) else 0) = 1 + if L = K then (n : ℤ) else 0 := by
      intro K hK
      rw [sum_boole]
      have : ({x | x ∈ L ∩ K} : Finset P) = L ∩ K := by ext; simp
      rw [this]
      by_cases e : L = K
      · rw [← e, inter_self, h.size L hL]; simp; ring
      · rw [h.meet L hL K hK e]; simp [e]
    rw [sum_congr rfl h3, sum_add_distrib]; simp [hL]
  rw [sum_congr rfl h2]; simp

/-- a point with exactly one missing line -/
lemma Fam.exists_ordinary {F : Finset (Finset P)} (h : Fam F n) (hn : 1 ≤ n)
    (hP : Fintype.card P = n ^ 2 + n + 1) {r : ℕ} (hr : #F + (r + 1) = n ^ 2 + n + 1)
    (hr' : r + 1 ≤ n + 1) : ∃ x, ldeg F x = n := by
  by_contra c
  push Not at c
  have h1 : ∀ x, 0 ≤ ((n : ℤ) + 1 - ldeg F x) * (n - 1 - ldeg F x) := by
    intro x
    have a := h.ldeg_le hn hP x
    rcases eq_or_lt_of_le a with e | e
    · have : (ldeg F x : ℤ) = n + 1 := by exact_mod_cast e
      rw [this]; simp
    · have : ldeg F x + 1 ≤ n := by have := c x; lia
      have : (ldeg F x : ℤ) + 1 ≤ n := by exact_mod_cast this
      exact mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ ∑ x, ((n : ℤ) + 1 - ldeg F x) * (n - 1 - ldeg F x) := sum_nonneg fun x _ => h1 x
  have h3 : ∑ x, ((n : ℤ) + 1 - ldeg F x) * (n - 1 - ldeg F x)
      = (n ^ 2 + n + 1) * ((n + 1) * (n - 1)) - 2 * n * (#F * (n + 1)) + #F * (#F + n) := by
    have e : ∀ x, ((n : ℤ) + 1 - ldeg F x) * (n - 1 - ldeg F x)
        = (n + 1) * (n - 1) - 2 * n * ldeg F x + ldeg F x * ldeg F x := fun x => by ring
    simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, h.sum_sq]
    have := h.sum_ldeg
    have : ∑ x, (ldeg F x : ℤ) = #F * (n + 1) := by exact_mod_cast this
    rw [this]; simp [hP]; ring
  have h4 : (#F : ℤ) = n ^ 2 + n + 1 - (r + 1) := by
    have : ((#F + (r + 1) : ℕ) : ℤ) = ((n ^ 2 + n + 1 : ℕ) : ℤ) := by rw [hr]
    push_cast at this; linarith
  rw [h3, h4] at h2
  have h5 : (r : ℤ) ≤ n := by exact_mod_cast (by lia : r ≤ n)
  have h6 : (0 : ℤ) ≤ r := by positivity
  nlinarith

/-- the only possible new line at an ordinary point -/
noncomputable def new (F : Finset (Finset P)) (x : P) : Finset P := univ \ cov F x

lemma mem_new {F : Finset (Finset P)} {x y : P} :
    y ∈ new F x ↔ ∀ L ∈ F, x ∈ L → y ∈ L → y = x := by
  simp only [new, cov, mem_sdiff, mem_univ, true_and, mem_biUnion, mem_filter, mem_erase, not_exists,
    not_and]
  constructor
  · intro h L a b c; by_contra d; exact h L ⟨a, b⟩ d c
  · intro h L a b c; exact b (h L a.1 a.2 c)

lemma Fam.add {F : Finset (Finset P)} (h : Fam F n) (hn : 1 ≤ n)
    (hP : Fintype.card P = n ^ 2 + n + 1) {x : P} (hx : ldeg F x = n) :
    Fam (insert (new F x) F) n ∧ new F x ∉ F := by
  have hs : #(new F x) = n + 1 := by
    rw [new, card_sdiff_of_subset (subset_univ _), card_univ, hP, h.card_cov, hx, pow_two]; lia
  have hxn : x ∈ new F x := mem_new.2 fun _ _ _ _ => rfl
  have hnot : new F x ∉ F := by
    intro hF
    obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by rw [hs]; lia : 1 < #(new F x)) x
    exact hyx (mem_new.1 hy _ hF hxn hy)
  have hm : ∀ L ∈ F, #(new F x ∩ L) = 1 := by
    intro L hL
    by_cases hxL : x ∈ L
    · rw [card_eq_one]
      refine ⟨x, ?_⟩
      ext y; simp only [mem_inter, mem_singleton]
      exact ⟨fun a => mem_new.1 a.1 L hL hxL a.2, fun e => by rw [e]; exact ⟨hxn, hxL⟩⟩
    · have h1 : #(L ∩ cov F x) = n := by
        have e : L ∩ cov F x = {K ∈ F | x ∈ K}.biUnion fun K => L ∩ K := by
          ext y
          simp only [cov, mem_inter, mem_biUnion, mem_filter, mem_erase]
          constructor
          · rintro ⟨a, K, b, c⟩; exact ⟨K, b, a, c.2⟩
          · rintro ⟨K, b, a, c⟩; exact ⟨a, K, b, fun e => hxL (e ▸ a), c⟩
        rw [e, card_biUnion, sum_const_nat (m := 1)]
        · rw [mul_one]; exact hx
        · intro K hK
          have hK := mem_filter.1 hK
          exact h.meet L hL K hK.1 fun e => hxL (e ▸ hK.2)
        · intro K hK K' hK' hne
          have hK := mem_filter.1 hK
          have hK' := mem_filter.1 hK'
          change Disjoint (L ∩ K) (L ∩ K')
          rw [disjoint_left]
          intro y a b
          exact hxL ((h.one hK.1 hK'.1 hne (mem_inter.1 a).2 (mem_inter.1 b).2 hK.2 hK'.2) ▸
            (mem_inter.1 a).1)
      have h2 := card_inter_add_card_sdiff L (cov F x)
      have h3 : new F x ∩ L = L \ cov F x := by
        ext y; simp only [new, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      rw [h3]; rw [h1, h.size L hL] at h2; lia
  refine ⟨⟨?_, ?_⟩, hnot⟩
  · intro L hL
    rcases mem_insert.1 hL with e | e
    · rw [e, hs]
    · exact h.size L e
  · intro L hL K hK hne
    rcases mem_insert.1 hL with e | e <;> rcases mem_insert.1 hK with e' | e'
    · exact absurd (e.trans e'.symm) hne
    · rw [e]; exact hm K e'
    · rw [e', inter_comm]; exact hm L e
    · exact h.meet L e K e' hne

/-- every completion contains the new line -/
lemma Fam.forced {F G : Finset (Finset P)} (h : Fam F n) (hn : 1 ≤ n)
    (hP : Fintype.card P = n ^ 2 + n + 1) {x : P} (hx : ldeg F x = n) (hG : Fam G n) (hFG : F ⊆ G)
    (hc : #G = n ^ 2 + n + 1) : new F x ∈ G := by
  have h1 : ldeg G x = n + 1 := by
    have a := hG.sum_ldeg
    have b : ∑ x : P, (n + 1) = #G * (n + 1) := by rw [hc]; simp [hP]
    exact (sum_eq_sum_iff_of_le fun y _ => hG.ldeg_le hn hP y).1 (a.trans b.symm) x (mem_univ _)
  have h2 : ({L ∈ F | x ∈ L} : Finset (Finset P)) ⊂ {L ∈ G | x ∈ L} := by
    refine ssubset_of_subset_of_ne (filter_subset_filter _ hFG) fun e => ?_
    have := congrArg card e
    unfold ldeg at hx h1
    rw [hx, h1] at this; lia
  obtain ⟨S, hS, hS'⟩ := exists_of_ssubset h2
  obtain ⟨a, b⟩ := mem_filter.1 hS
  have h3 : S ⊆ new F x := fun y hy => mem_new.2 fun L hL hxL hyL =>
    hG.one (hFG hL) a (fun e => hS' (mem_filter.2 ⟨e ▸ hL, b⟩)) hyL hy hxL b
  have h4 := (h.add hn hP hx).1.size _ (mem_insert_self _ _)
  rw [← eq_of_subset_of_card_le h3 (by rw [h4, hG.size S a])]; exact a

/-- **Restoring lines.** -/
theorem restore (hn : 1 ≤ n) (hP : Fintype.card P = n ^ 2 + n + 1) :
    ∀ (r : ℕ) (F : Finset (Finset P)), Fam F n → #F + r = n ^ 2 + n + 1 → r ≤ n + 1 →
      ∃! G, F ⊆ G ∧ Fam G n ∧ #G = n ^ 2 + n + 1 := by
  intro r
  induction r with
  | zero =>
    intro F h h1 _
    exact ⟨F, ⟨Subset.rfl, h, by lia⟩, fun G ⟨a, _, b⟩ => (eq_of_subset_of_card_le a (by lia)).symm⟩
  | succ r ih =>
    intro F h h1 h2
    obtain ⟨x, hx⟩ := h.exists_ordinary hn hP h1 h2
    obtain ⟨a, b⟩ := h.add hn hP hx
    obtain ⟨G, ⟨g1, g2, g3⟩, g4⟩ := ih _ a (by rw [card_insert_of_notMem b]; lia) (by lia)
    refine ⟨G, ⟨(subset_insert _ _).trans g1, g2, g3⟩, fun G' ⟨k1, k2, k3⟩ => g4 G' ⟨?_, k2, k3⟩⟩
    exact insert_subset (h.forced hn hP hx k2 k1 k3) k1

/-- a full family is a projective plane: any two points are on exactly one line -/
theorem Fam.joined {G : Finset (Finset P)} (h : Fam G n) (hn : 1 ≤ n)
    (hP : Fintype.card P = n ^ 2 + n + 1) (hc : #G = n ^ 2 + n + 1) {x y : P} (hxy : x ≠ y) :
    ∃! L, L ∈ G ∧ x ∈ L ∧ y ∈ L := by
  have h1 : ldeg G x = n + 1 := by
    have a := h.sum_ldeg
    have b : ∑ x : P, (n + 1) = #G * (n + 1) := by rw [hc]; simp [hP]
    exact (sum_eq_sum_iff_of_le fun y _ => h.ldeg_le hn hP y).1 (a.trans b.symm) x (mem_univ _)
  have h2 : cov G x = univ.erase x := eq_of_subset_of_card_le (cov_sub G x) (by
    rw [h.card_cov, h1, card_erase_of_mem (mem_univ _), card_univ, hP, Nat.add_sub_cancel, pow_two]
    exact le_of_eq (by ring))
  have h3 : y ∈ cov G x := by rw [h2]; simp [hxy.symm]
  obtain ⟨L, hL, hy⟩ := mem_biUnion.1 h3
  have hL := mem_filter.1 hL
  refine ⟨L, ⟨hL.1, hL.2, (mem_erase.1 hy).2⟩, fun K ⟨a, b, c⟩ => ?_⟩
  by_contra hne
  exact hxy (h.one a hL.1 hne b hL.2 c (mem_erase.1 hy).2)

/-- **Repair without conditions.** In a structure of order `n`, let a set `L0` of at most `n + 1`
lines contain at least one line of every wrong pair of lines. Then a projective plane on the same
points has all lines outside `L0`. -/
theorem repair_lines {Λ : Type*} [Fintype Λ] {I : P → Λ → Prop} (h : Reg I n) (hn : 1 ≤ n)
    (L0 : Finset Λ) (h0 : #L0 ≤ n + 1)
    (hL : ∀ β ∉ L0, ∀ γ ∉ L0, β ≠ γ → #{x | I x β ∧ I x γ} = 1) :
    ∃ I' : P → Λ → Prop, IsPlane I' n ∧ ∀ β ∉ L0, ∀ x, I' x β ↔ I x β := by
  let f : Λ → Finset P := fun β => {x | I x β}
  have hf : ∀ β γ, f β ∩ f γ = ({x | I x β ∧ I x γ} : Finset P) := fun β γ => by
    ext x; simp [f]
  have inj : ∀ β ∉ L0, ∀ γ ∉ L0, f β = f γ → β = γ := by
    intro β hβ γ hγ e
    by_contra c
    have a := hL β hβ γ hγ c
    rw [← hf, e, inter_self] at a
    have := h.rL γ
    change #(f γ) = _ at this
    lia
  let F := L0ᶜ.image f
  have hF : Fam F n := by
    constructor
    · intro L hL'
      obtain ⟨β, -, rfl⟩ := mem_image.1 hL'
      exact h.rL β
    · intro L hL' K hK hne
      obtain ⟨β, hβ, rfl⟩ := mem_image.1 hL'
      obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hK
      rw [hf]; exact hL β (mem_compl.1 hβ) γ (mem_compl.1 hγ) fun e => hne (by rw [e])
  have cF : #F + #L0 = n ^ 2 + n + 1 := by
    rw [card_image_of_injOn, card_compl, h.cL]
    · have := card_le_univ L0; rw [h.cL] at this; lia
    · intro β hβ γ hγ e
      exact inj β (mem_compl.1 hβ) γ (mem_compl.1 hγ) e
  obtain ⟨G, ⟨g1, g2, g3⟩, -⟩ := restore hn h.cP _ F hF cF h0
  have cG : #L0 = #(G \ F) := by rw [card_sdiff_of_subset g1, g3]; lia
  let e := equivOfCardEq cG
  let k : Λ → Finset P := fun β => if hβ : β ∈ L0 then (e ⟨β, hβ⟩ : Finset P) else f β
  have k1 : ∀ β, k β ∈ G := by
    intro β
    by_cases hβ : β ∈ L0
    · simp only [k, hβ, dite_true]; exact (mem_sdiff.1 (e ⟨β, hβ⟩).2).1
    · simp only [k, hβ, dite_false]; exact g1 (mem_image_of_mem f (mem_compl.2 hβ))
  have k2 : Function.Injective k := by
    intro β γ hk
    by_cases hβ : β ∈ L0 <;> by_cases hγ : γ ∈ L0 <;> simp only [k, hβ, hγ, dite_true, dite_false] at hk
    · have := e.injective (Subtype.ext hk)
      exact congrArg Subtype.val this
    · exact absurd (hk ▸ mem_image_of_mem f (mem_compl.2 hγ)) (mem_sdiff.1 (e ⟨β, hβ⟩).2).2
    · exact absurd (hk ▸ mem_image_of_mem f (mem_compl.2 hβ)) (mem_sdiff.1 (e ⟨γ, hγ⟩).2).2
    · exact inj β hβ γ hγ hk
  have k3 : univ.image k = G := eq_of_subset_of_card_le
    (fun L hL => by obtain ⟨β, -, rfl⟩ := mem_image.1 hL; exact k1 β)
    (by rw [card_image_of_injective _ k2, card_univ, h.cL, g3])
  have k4 : ∀ x, #{β | x ∈ k β} = ldeg G x := by
    intro x
    unfold ldeg
    rw [← k3, filter_image, card_image_of_injective _ k2]
  have dG : ∀ x, ldeg G x = n + 1 := by
    intro x
    have a := g2.sum_ldeg
    have b : ∑ x : P, (n + 1) = #G * (n + 1) := by rw [g3]; simp [h.cP]
    exact (sum_eq_sum_iff_of_le fun y _ => g2.ldeg_le hn h.cP y).1 (a.trans b.symm) x (mem_univ _)
  have k5 : ∀ β, ({x | x ∈ k β} : Finset P) = k β := fun β => by ext; simp
  refine ⟨fun x β => x ∈ k β, ⟨⟨h.cP, h.cL, fun x => by
      have := (k4 x).trans (dG x); convert this, fun β => by
      have := (congrArg card (k5 β)).trans (g2.size _ (k1 β)); convert this⟩, fun x y hxy => ?_, fun β γ hne => ?_⟩, fun β hβ x => ?_⟩
  · obtain ⟨L, ⟨a1, a2, a3⟩, a4⟩ := g2.joined hn h.cP g3 hxy
    obtain ⟨β, -, rfl⟩ := mem_image.1 (k3.symm ▸ a1)
    rw [card_eq_one]
    refine ⟨β, ?_⟩
    ext γ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun c => k2 (a4 _ ⟨k1 γ, c⟩), fun e => by rw [e]; exact ⟨a2, a3⟩⟩
  · have := g2.meet _ (k1 β) _ (k1 γ) fun e => hne (k2 e)
    rw [← this]; congr 1; ext x; simp
  · simp only [k, hβ, dite_false, f, mem_filter, mem_univ, true_and]

end General
