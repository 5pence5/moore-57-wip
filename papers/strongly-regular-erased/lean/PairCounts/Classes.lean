import PairCounts.Graphs

/-!
# The structure behind the main estimate

`dichotomy` is the part of the proof of `two_mul_le` that does not count points. It is used for
graphs, where the points inside `S` have to be counted as well.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PairCounts

open Finset
open scoped Classical

variable {X ι κ : Type*} [Fintype X] [Fintype ι] [Fintype κ]
variable {N : ι → Finset X} {N' : κ → Finset X}

/-- Every point of `N a` is on all sets of `P`, or has weight at least two, where the sets in `P`
have weight `0`, those in `Q` weight `2` and all others weight `1`. -/
def Heavy (N : ι → Finset X) (a : ι) (P Q : Finset ι) : Prop :=
  ∀ x ∈ N a, P ⊆ T N x ∨ 2 ≤ #(T N x \ P) + #(T N x ∩ Q)

/-- Either some set has few neighbours, or there are two classes of sets that change together. -/
theorem dichotomy [Nonempty ι] (h : SamePairs N N') (hno : ∀ i j, N i ≠ N' j) :
    (∃ a, ∃ Z : Finset ι, a ∉ Z ∧ #Z ≤ 3 ∧ ∀ x ∈ N a, 2 ≤ #((T N x).erase a) + #(T N x ∩ Z)) ∨
    ∃ (P Q : Finset ι) (P' Q' : Finset κ) (y : X), Disjoint P Q ∧ Disjoint P' Q' ∧ #P' = #P ∧
      #Q' = #Q ∧ P ⊆ T N y ∧ Q' ⊆ T N' y ∧ (∃ a ∈ P, ∃ c ∈ P, c ≠ a ∧ Heavy N a P Q) ∧
      ∃ b ∈ Q', ∃ c ∈ Q', c ≠ b ∧ Heavy N' b Q' P' := by
  by_cases hl : ∃ a, #(nb N a) ≤ 3
  · obtain ⟨a, ha⟩ := hl
    refine .inl ⟨a, nb N a, by simp [nb], ha, fun x hx => ?_⟩
    have hax : a ∈ T N x := mem_T.2 hx
    rw [card_erase_of_mem hax]
    have h2 : #(T N x) ≠ 1 := fun h3 => by
      obtain ⟨i, j, h4⟩ := common_of_one h h3; exact hno i j h4
    have h3 : 0 < #(T N x) := card_pos.2 ⟨a, hax⟩
    by_cases h4 : #(T N x) = 2
    · obtain ⟨b, hb, hba⟩ : ∃ b ∈ T N x, b ≠ a := exists_mem_ne (by omega) a
      have h5 : T N x = {a, b} := by
        symm; apply eq_of_subset_of_card_le
        · intro z hz; rcases mem_insert.1 hz with rfl | hz
          · exact hax
          · rw [mem_singleton.1 hz]; exact hb
        · rw [h4, card_pair (Ne.symm hba)]
      have h6 : 0 < #(T N x ∩ nb N a) := card_pos.2 ⟨b, mem_inter.2 ⟨hb, by
        simp only [nb, mem_filter, mem_univ, true_and]; exact ⟨hba, x, h5⟩⟩⟩
      omega
    · omega
  right
  push Not at hl
  choose f hf using fun a => exists_partner h (hl a)
  -- neighbours outside a given small set
  have other : ∀ a (t : Finset ι), #t ≤ 3 → ∃ b ∉ t, b ≠ a ∧ ∃ x, T N x = {a, b} := fun a t ht => by
    obtain ⟨b, hb, hbt⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt ht (hl a))
    exact ⟨b, hbt, by simpa [nb] using hb⟩
  have inj : ∀ a b, a ≠ b → f a ≠ f b := fun a b hab he => by
    obtain ⟨c, hc, hca, x, hx⟩ := other a {a, b} (card_le_two.trans (by norm_num))
    obtain ⟨d, hd, hdb, y, hy⟩ := other b {a, b, c} card_le_three
    have h1 := hf a x (by rw [hx]; simp) (by rw [hx, card_pair hca.symm])
    have h2 := hf b y (by rw [hy]; simp) (by rw [hy, card_pair hdb.symm])
    have h3 : 0 < #(T N' x ∩ T N' y) := card_pos.2 ⟨f a, mem_inter.2 ⟨h1, he ▸ h2⟩⟩
    rw [← h x y, card_pos, hx, hy] at h3
    obtain ⟨z, hz⟩ := h3
    simp only [mem_inter, mem_insert, mem_singleton, not_or] at hz hc hd
    rcases hz with ⟨rfl | rfl, h4 | h4⟩
    · exact hab h4
    · exact hd.1 h4.symm
    · exact hc.2 h4
    · exact hd.2.2 h4.symm
  -- the change at `a`
  let s : ι → X → ℤ := fun a x => (if a ∈ T N x then 1 else 0) - if f a ∈ T N' x then 1 else 0
  have edge : ∀ {a b x}, b ≠ a → T N x = {a, b} → s b = - s a := by
    intro a b x hba hx
    have hx' : T N' x = {f a, f b} := by
      symm; apply eq_of_subset_of_card_le
      · intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact hf a x (by rw [hx]; simp) (by rw [hx, card_pair hba.symm])
        · rw [mem_singleton.1 hz]; exact hf b x (by rw [hx]; simp) (by rw [hx, card_pair hba.symm])
      · rw [← h.card, hx, card_pair hba.symm, card_pair (inj a b hba.symm)]
    funext y
    have h1 : (#(T N x ∩ T N y) : ℤ) = #(T N' x ∩ T N' y) := by exact_mod_cast h x y
    rw [hx, hx', card_pair_inter _ hba.symm, card_pair_inter _ (inj a b hba.symm)] at h1
    simp only [s, Pi.neg_apply]; linarith
  have move : ∀ a, ∃ y, s a y ≠ 0 := fun a => by
    by_contra hc; push Not at hc
    refine hno a (f a) ?_
    ext y; have := hc y; simp only [s, mem_T] at this
    by_cases h1 : y ∈ N a <;> by_cases h2 : y ∈ N' (f a) <;> simp_all
  have three : ∀ a y, s a y = 0 ∨ s a y = 1 ∨ s a y = -1 := fun a y => by
    simp only [s]; split_ifs <;> simp
  have one_iff : ∀ {a y}, s a y = 1 → a ∈ T N y ∧ f a ∉ T N' y := fun {a y} h1 => by
    simp only [s] at h1; split_ifs at h1 with h2 h3 <;> simp_all
  have neg_iff : ∀ {a y}, s a y = -1 → a ∉ T N y ∧ f a ∈ T N' y := fun {a y} h1 => by
    simp only [s] at h1; split_ifs at h1 with h2 h3 <;> simp_all
  have zero_iff : ∀ {a y}, s a y = 0 → a ∈ T N y → f a ∈ T N' y := fun {a y} h1 h2 => by
    simp only [s] at h1; split_ifs at h1 with h3 <;> simp_all
  have zero_iff' : ∀ {a y}, s a y = 0 → f a ∈ T N' y → a ∈ T N y := fun {a y} h1 h2 => by
    simp only [s] at h1; split_ifs at h1 with h3 <;> simp_all
  -- a class and the opposite class
  let P : ι → Finset ι := fun a => {j | s j = s a}
  have opp : ∀ {a b}, s b = - s a → P b = ({j | s j = - s a} : Finset ι) := fun {a b} e => by
    simp only [P, e]
  have hne : ∀ a, s a ≠ - s a := fun a h1 => by
    obtain ⟨y, hy⟩ := move a
    exact hy (by have := congrFun h1 y; simp only [Pi.neg_apply] at this; omega)
  have disj : ∀ {a b}, s b = - s a → Disjoint (P a) (P b) := fun {a b} e => by
    rw [disjoint_left]; intro z hz hz'
    simp only [P, mem_filter, mem_univ, true_and] at hz hz'
    exact hne a (by rw [← e, ← hz', hz])
  have imcard : ∀ K : Finset ι, #(K.image f) = #K := fun K => card_image_of_injective _ fun u v huv => by
    by_contra hc; exact inj u v hc huv
  have two : ∀ a, ∃ c ∈ P a, c ≠ a := fun a => by
    obtain ⟨b, -, hba, x₀, hx₀⟩ := other a ∅ (by simp)
    obtain ⟨a₂, ha₂, ha₂b, x₁, hx₁⟩ := other b {a} (by simp)
    exact ⟨a₂, by simp only [P, mem_filter, mem_univ, true_and]; rw [edge ha₂b hx₁, edge hba hx₀, neg_neg],
      fun h1 => ha₂ (by simp [h1])⟩
  -- points where `a` does not change
  have quiet : ∀ {a b}, s b = - s a → ∀ x, a ∈ T N x → s a x = 0 →
      2 ≤ #(T N x \ P a) + #(T N x ∩ P b) := by
    intro a b hb x hax hx
    obtain ⟨y, hy⟩ := move a
    by_contra hlt; push Not at hlt
    have hsd := card_sdiff_add_card_inter (T N x) (P a)
    have hQ : #(T N x ∩ P b) ≤ #(T N x \ P a) := card_le_card fun z hz => by
      rw [mem_inter] at hz; exact mem_sdiff.2 ⟨hz.1, fun h1 => disjoint_left.1 (disj hb) h1 hz.2⟩
    have noQ : ∀ j ∈ T N x, s j ≠ - s a := fun j hj h1 => by
      have : 0 < #(T N x ∩ P b) := card_pos.2 ⟨j, mem_inter.2 ⟨hj, by
        simp only [P, mem_filter, mem_univ, true_and]; rw [h1, hb]⟩⟩
      omega
    let K : Finset ι := T N x ∩ P a
    have hKm : ∀ {j}, j ∈ K → j ∈ T N x ∧ s j = s a := fun {j} hj => by
      simpa [K, P] using hj
    have h1 : #(T N x) ≠ 1 := fun h3 => by
      obtain ⟨i, j, h4⟩ := common_of_one h h3; exact hno i j h4
    have h2 : #(T N x) ≠ 2 := fun h3 => by
      obtain ⟨b, hb, hba⟩ : ∃ b ∈ T N x, b ≠ a := exists_mem_ne (by omega) a
      have h5 : T N x = {a, b} := by
        symm; apply eq_of_subset_of_card_le
        · intro z hz; rcases mem_insert.1 hz with rfl | hz
          · exact hax
          · rw [mem_singleton.1 hz]; exact hb
        · rw [h3, card_pair (Ne.symm hba)]
      exact noQ b hb (edge hba h5)
    have h3 : 0 < #(T N x) := card_pos.2 ⟨a, hax⟩
    have hKc : #K = #(T N x ∩ P a) := rfl
    have hK2 : 2 ≤ #K := by omega
    have himg := imcard K
    have hsub : K.image f ⊆ T N' x := by
      intro z hz; obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
      exact zero_iff (by rw [(hKm hj).2]; exact hx) (hKm hj).1
    have hc := h.card x
    have hxy := h x y
    rcases three a y with h4 | h4 | h4
    · exact hy h4
    · have h5 : K ⊆ T N x ∩ T N y := fun j hj =>
        mem_inter.2 ⟨(hKm hj).1, (one_iff (by rw [(hKm hj).2]; exact h4)).1⟩
      have h6 : T N' x ∩ T N' y ⊆ T N' x \ K.image f := fun z hz => by
        rw [mem_inter] at hz
        refine mem_sdiff.2 ⟨hz.1, fun h7 => ?_⟩
        obtain ⟨j, hj, rfl⟩ := mem_image.1 h7
        exact (one_iff (by rw [(hKm hj).2]; exact h4)).2 hz.2
      have h7 := card_le_card h5
      have h8 := card_le_card h6
      rw [card_sdiff_of_subset hsub] at h8
      omega
    · have h5 : K.image f ⊆ T N' x ∩ T N' y := fun z hz => by
        refine mem_inter.2 ⟨hsub hz, ?_⟩
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
        exact (neg_iff (by rw [(hKm hj).2]; exact h4)).2
      have h6 : T N x ∩ T N y ⊆ T N x \ K := fun j hj => by
        rw [mem_inter] at hj
        refine mem_sdiff.2 ⟨hj.1, fun h7 => ?_⟩
        exact (neg_iff (by rw [(hKm h7).2]; exact h4)).1 hj.2
      have h7 := card_le_card h5
      have h8 := card_le_card h6
      have h9 : #(T N x \ K) + #K = #(T N x) := card_sdiff_add_card_eq_card inter_subset_left
      omega
  have mP : ∀ {a j}, j ∈ P a ↔ s j = s a := fun {a j} => by simp [P]
  have heavy : ∀ {a b}, s b = - s a → Heavy N a (P a) (P b) := fun {a b} hb x hx => by
    rcases three a x with h1 | h1 | h1
    · exact .inr (quiet hb x (mem_T.2 hx) h1)
    · exact .inl fun j hj => (one_iff (by rw [mP.1 hj]; exact h1)).1
    · exact absurd (mem_T.2 hx) (neg_iff h1).1
  have heavy' : ∀ {a b}, s b = - s a → Heavy N' (f a) ((P a).image f) ((P b).image f) := by
    intro a b hb x hx
    rcases three a x with h1 | h1 | h1
    · right
      have h0 := quiet hb x (zero_iff' h1 (mem_T.2 hx)) h1
      have im : ∀ c, (s c x = 0) → #(T N' x ∩ (P c).image f) = #(T N x ∩ P c) := fun c hc => by
        rw [← imcard (T N x ∩ P c)]; congr 1; ext z
        simp only [mem_inter, mem_image]
        constructor
        · rintro ⟨h2, j, hj, rfl⟩
          exact ⟨j, ⟨zero_iff' (by rw [mP.1 hj]; exact hc) h2, hj⟩, rfl⟩
        · rintro ⟨j, ⟨h2, hj⟩, rfl⟩
          exact ⟨zero_iff (by rw [mP.1 hj]; exact hc) h2, j, hj, rfl⟩
      have e1 := im a h1
      have e2 := im b (by rw [hb, Pi.neg_apply, h1, neg_zero])
      have e3 := card_sdiff_add_card_inter (T N x) (P a)
      have e4 := card_sdiff_add_card_inter (T N' x) ((P a).image f)
      have := h.card x
      omega
    · exact absurd (mem_T.2 hx) (one_iff h1).2
    · left; intro z hz; obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
      exact (neg_iff (by rw [mP.1 hj]; exact h1)).2
  -- choose the side on which `a` gains
  have fin : ∀ a b y, s b = - s a → s a y = 1 → ∃ (P Q : Finset ι) (P' Q' : Finset κ) (y : X),
      Disjoint P Q ∧ Disjoint P' Q' ∧ #P' = #P ∧
      #Q' = #Q ∧ P ⊆ T N y ∧ Q' ⊆ T N' y ∧ (∃ a ∈ P, ∃ c ∈ P, c ≠ a ∧ Heavy N a P Q) ∧
      ∃ b ∈ Q', ∃ c ∈ Q', c ≠ b ∧ Heavy N' b Q' P' := by
    intro a b y hb hy
    have hb' : s a = - s b := by rw [hb, neg_neg]
    obtain ⟨c, hc, hca⟩ := two a
    obtain ⟨d, hd, hdb⟩ := two b
    refine ⟨P a, P b, (P a).image f, (P b).image f, y, disj hb, ?_, imcard _, imcard _,
      fun j hj => (one_iff (by rw [mP.1 hj]; exact hy)).1, fun z hz => ?_,
      ⟨a, mP.2 rfl, c, hc, hca, heavy hb⟩, f b, mem_image_of_mem _ (mP.2 rfl), f d,
      mem_image_of_mem _ hd, inj d b hdb, heavy' hb'⟩
    · rw [disjoint_left]; intro z hz hz'
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
      obtain ⟨j, hj, e⟩ := mem_image.1 hz'
      have : j = i := by by_contra hc; exact inj j i hc e
      exact disjoint_left.1 (disj hb) hi (this ▸ hj)
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
      exact (neg_iff (by rw [mP.1 hj, hb, Pi.neg_apply, hy])).2
  obtain ⟨a⟩ := ‹Nonempty ι›
  obtain ⟨b, -, hba, x, hx⟩ := other a ∅ (by simp)
  have hb : s b = - s a := edge hba hx
  obtain ⟨y, hy⟩ := move a
  rcases three a y with h1 | h1 | h1
  · exact absurd h1 hy
  · exact fin a b y hb h1
  · exact fin b a y (by rw [hb, neg_neg]) (by rw [hb, Pi.neg_apply, h1]; rfl)

end PairCounts
