import DiameterTwo.Flags
/-! Counting partial flags, and the relations of Lemma 5.1 for even and for odd `D`. -/
open Module Finset
open scoped Classical
namespace Flags

variable {K U : Type} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- Ranks `1 ≤ j < t` with the parity of `ε`. -/
noncomputable def S (ε t : ℕ) : Finset ℕ := (Ico 1 t).filter fun j => j % 2 = ε % 2

theorem mem_S {ε t j : ℕ} : j ∈ S ε t ↔ (1 ≤ j ∧ j < t) ∧ j % 2 = ε % 2 := by
  unfold S; rw [mem_filter, mem_Ico]

theorem card_S (i : ℕ) : (S 1 (2 * i + 1)).card = i ∧ (S 0 (2 * i + 1)).card = i := by
  induction i with
  | zero => simp [S]
  | succ i ih =>
    have e : Ico 1 (2 * (i + 1) + 1) = insert (2 * i + 2) (insert (2 * i + 1) (Ico 1 (2 * i + 1))) := by
      ext j; simp only [mem_insert, mem_Ico]; omega
    unfold S at *
    rw [e, filter_insert, filter_insert, filter_insert, filter_insert, if_neg (by omega), if_pos (by omega),
      if_pos (by omega), if_neg (by omega), card_insert_of_notMem (by simp),
      card_insert_of_notMem (by simp), ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem card_S' (i : ℕ) : (S 1 (2 * i + 2)).card = i + 1 ∧ (S 0 (2 * i + 2)).card = i := by
  have e : Ico 1 (2 * i + 2) = insert (2 * i + 1) (Ico 1 (2 * i + 1)) := by
    ext j; simp only [mem_insert, mem_Ico]; omega
  have h := card_S i
  unfold S at *
  rw [e, filter_insert, filter_insert, if_pos (by omega), if_neg (by omega),
    card_insert_of_notMem (by simp), h.1, h.2]
  exact ⟨rfl, rfl⟩

variable [Fintype K] [Fintype U]

theorem card_sub (W : Submodule K U) : Fintype.card W = Fintype.card K ^ finrank K W :=
  Module.card_eq_pow_finrank

/-- At most `q + 1` subspaces lie strictly between `A` and `B` when `dim B = dim A + 2`. -/
theorem card_between (A B : Submodule K U) (a : ℕ) (hA : finrank K A = a) (hB : finrank K B = a + 2) :
    Fintype.card {W : Submodule K U // A ≤ W ∧ W ≤ B ∧ finrank K W = a + 1} ≤ Fintype.card K + 1 := by
  set q := Fintype.card K
  have q1 : 1 < q := Fintype.one_lt_card
  let T := {W : Submodule K U // A ≤ W ∧ W ≤ B ∧ finrank K W = a + 1}
  by_cases ne : Nonempty T
  swap
  · rw [not_nonempty_iff] at ne; rw [Fintype.card_eq_zero]; omega
  obtain ⟨W0⟩ := ne
  have AB : A ≤ B := W0.2.1.trans W0.2.2.1
  let f : Submodule K U → Finset U := fun W => univ.filter (· ∈ W)
  have cf : ∀ W, (f W).card = q ^ finrank K W := fun W => by
    rw [← card_sub, Fintype.card_subtype]
  have mono : ∀ {X Y : Submodule K U}, X ≤ Y → f X ⊆ f Y := fun h => monotone_filter_right _ (fun _ _ hx => h hx)
  have disj : ∀ X ∈ (univ : Finset T), ∀ Y ∈ (univ : Finset T), X ≠ Y →
      Disjoint (f X.1 \ f A) (f Y.1 \ f A) := by
    intro X _ Y _ hXY
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [f, mem_sdiff, mem_filter, mem_univ, true_and] at h1 h2
    apply hXY
    have lt : A < X.1 ⊓ Y.1 := lt_of_le_of_ne (le_inf X.2.1 Y.2.1) (fun h => h1.2 (h ▸ ⟨h1.1, h2.1⟩))
    have := Submodule.finrank_lt_finrank_of_lt lt
    have e1 : X.1 ⊓ Y.1 = X.1 := Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [X.2.2.2]; omega)
    have e2 : X.1 ⊓ Y.1 = Y.1 := Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [Y.2.2.2]; omega)
    exact Subtype.ext (e1.symm.trans e2)
  have un : (univ : Finset T).biUnion (fun X => f X.1 \ f A) ⊆ f B \ f A := by
    intro v hv
    obtain ⟨X, -, hX⟩ := mem_biUnion.1 hv
    rw [mem_sdiff] at hX ⊢
    exact ⟨mono X.2.2.1 hX.1, hX.2⟩
  have c := card_le_card un
  rw [card_biUnion disj, sum_const_nat (m := q ^ (a + 1) - q ^ a) (fun X _ => by
    rw [card_sdiff_of_subset (mono X.2.1), cf, cf, X.2.2.2, hA]), card_sdiff_of_subset (mono AB), cf, cf, hA, hB,
    card_univ] at c
  have p : 0 < q ^ a := by positivity
  have e1 : q ^ (a + 1) - q ^ a = q ^ a * (q - 1) := by rw [pow_succ, Nat.mul_sub, mul_one]
  have e2 : q ^ (a + 2) - q ^ a = (q + 1) * (q ^ a * (q - 1)) := by
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add; ring
  rw [e1, e2] at c
  exact Nat.le_of_mul_le_mul_right c (Nat.mul_pos p (by omega))

/-- Parts of the parity of `ε`. -/
abbrev Part (K U : Type) [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U] (ε : ℕ) :=
  {F : ℕ → Submodule K U // IsPart ε F}

theorem part_ext {ε : ℕ} {F G : ℕ → Submodule K U} (hF : IsPart ε F) (hG : IsPart ε G)
    (h : ∀ j ∈ S ε (finrank K U), F j = G j) : F = G := by
  funext j
  by_cases hj : j % 2 = ε % 2 ∧ j ≤ finrank K U
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [Submodule.finrank_eq_zero.1 (hF.rank 0 hj.1 hj.2), Submodule.finrank_eq_zero.1 (hG.rank 0 hj.1 hj.2)]
    · by_cases e : j = finrank K U
      · rw [Submodule.eq_top_of_finrank_eq ((hF.rank j hj.1 hj.2).trans e),
          Submodule.eq_top_of_finrank_eq ((hG.rank j hj.1 hj.2).trans e)]
      · exact h j (mem_S.2 ⟨⟨h0, by omega⟩, hj.1⟩)
  · rw [hF.rest j hj, hG.rest j hj]

instance (ε : ℕ) : Finite (Part K U ε) :=
  Finite.of_injective (fun F : Part K U ε => fun j : S ε (finrank K U) => F.1 j)
    (fun F G h => Subtype.ext (part_ext F.2 G.2 fun j hj => congrFun h ⟨j, hj⟩))

noncomputable instance (ε : ℕ) : Fintype (Part K U ε) := Fintype.ofFinite _

theorem card_compat {ε : ℕ} {E : ℕ → Submodule K U} (hE : IsPart ε E) :
    Fintype.card {O : Part K U (ε + 1) // Compat E O.1} ≤
      (Fintype.card K + 1) ^ (S (ε + 1) (finrank K U)).card := by
  have mem : ∀ j : S (ε + 1) (finrank K U), 1 ≤ j.1 ∧ j.1 < finrank K U ∧ j.1 % 2 = (ε + 1) % 2 := fun j => by
    have := mem_S.1 j.2; exact ⟨this.1.1, this.1.2, this.2⟩
  let T : S (ε + 1) (finrank K U) → Type := fun j =>
    {W : Submodule K U // E (j - 1) ≤ W ∧ W ≤ E (j + 1) ∧ finrank K W = (j - 1) + 1}
  let f : {O : Part K U (ε + 1) // Compat E O.1} → ∀ j, T j := fun O j => ⟨O.1.1 j, by
    obtain ⟨a, b, c⟩ := mem j
    have h1 := (O.2 (j.1 - 1) (by omega)).1
    rw [Nat.sub_add_cancel a] at h1
    exact ⟨h1, (O.2 j.1 (by omega)).2, by rw [O.1.2.rank j.1 c b.le]; omega⟩⟩
  have inj : Function.Injective f := fun O O' h => Subtype.ext (Subtype.ext
    (part_ext O.1.2 O'.1.2 fun j hj => congrArg Subtype.val (congrFun h ⟨j, hj⟩)))
  refine (Fintype.card_le_of_injective f inj).trans ?_
  rw [Fintype.card_pi]
  refine (prod_le_prod (g := fun _ => Fintype.card K + 1) fun j _ => ?_).trans (by simp)
  obtain ⟨a, b, c⟩ := mem j
  exact card_between _ _ (j - 1) (hE.rank _ (by omega) (by omega)) (by
    rw [hE.rank _ (by omega) (by omega)]; omega)

/-- Many parts: `q ^ (0 + 1 + ... + (t - 1)) ≤ #parts * (q + 1) ^ (number of missing ranks)`. -/
theorem card_part (ε : ℕ) : Fintype.card K ^ (∑ i : Fin (finrank K U), (finrank K U - 1 - i.1)) ≤
    Fintype.card (Part K U ε) * (Fintype.card K + 1) ^ (S (ε + 1) (finrank K U)).card := by
  set q := Fintype.card K with hq
  set t := finrank K U with ht
  have q1 : 1 < q := Fintype.one_lt_card
  let P := Σ E : Part K U ε, {O : Part K U (ε + 1) // Compat E.1 O.1}
  let full : P → ℕ → Submodule K U := fun p j => p.1.1 j ⊔ p.2.1.1 j
  have full_rank : ∀ p j, j ≤ t → finrank K (full p j) = j := by
    intro p j hj
    by_cases h : j % 2 = ε % 2
    · have e : full p j = p.1.1 j := by simp only [full]; rw [p.2.1.2.rest j (by omega), sup_bot_eq]
      rw [e]; exact p.1.2.rank j h hj
    · have e : full p j = p.2.1.1 j := by simp only [full]; rw [p.1.2.rest j (by omega), bot_sup_eq]
      rw [e]; exact p.2.1.2.rank j (by omega) hj
  have full_le : ∀ p j, j + 1 ≤ t → full p j ≤ full p (j + 1) := fun p j hj =>
    sup_le ((p.2.2 j hj).1.trans le_sup_right) ((p.2.2 j hj).2.trans le_sup_left)
  let B := {s : Fin t → U // LinearIndependent K s}
  let sp : (Fin t → U) → ℕ → Submodule K U := fun s j => Submodule.span K (s '' {i | i.1 < j})
  have sp_rank : ∀ s : B, ∀ j ≤ t, finrank K (sp s.1 j) = j := by
    intro s j hj
    have e : s.1 '' {i | i.1 < j} = Set.range (s.1 ∘ Fin.castLE hj) := by
      ext v; constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨_, i.2, rfl⟩
    have e' : sp s.1 j = Submodule.span K (Set.range (s.1 ∘ Fin.castLE hj)) := by simp only [sp]; rw [e]
    rw [e', finrank_span_eq_card (s.2.comp _ (Fin.castLE_injective hj)), Fintype.card_fin]
  have sp_mono : ∀ s i j, i ≤ j → sp s i ≤ sp s j := fun s i j h =>
    Submodule.span_mono (Set.image_mono fun k (hk : k.1 < i) => lt_of_lt_of_le hk h)
  let pt : B → ℕ → ℕ → Submodule K U := fun s δ j => if j % 2 = δ % 2 ∧ j ≤ t then sp s.1 j else ⊥
  have pt_part : ∀ s δ, IsPart δ (pt s δ) := fun s δ => ⟨fun j h1 h2 => by
      have e : pt s δ j = sp s.1 j := by simp only [pt]; rw [if_pos ⟨h1, h2⟩]
      rw [e]; exact sp_rank s j h2, fun j h1 h2 => by
      simp only [pt]; rw [if_pos ⟨h1, by omega⟩, if_pos ⟨by omega, h2⟩]; exact sp_mono _ _ _ (by omega),
      fun j h => by simp only [pt]; rw [if_neg h]⟩
  have pt_co : ∀ s, Compat (pt s ε) (pt s (ε + 1)) := by
    intro s j hj
    simp only [pt]
    constructor
    · by_cases h : j % 2 = ε % 2
      · rw [if_pos ⟨h, by omega⟩, if_pos ⟨by omega, hj⟩]; exact sp_mono _ _ _ (by omega)
      · rw [if_neg (by omega)]; exact bot_le
    · by_cases h : j % 2 = ε % 2
      · rw [if_neg (by omega)]; exact bot_le
      · rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, hj⟩]; exact sp_mono _ _ _ (by omega)
  let π : B → P := fun s => ⟨⟨pt s ε, pt_part s ε⟩, ⟨⟨pt s (ε + 1), pt_part s _⟩, pt_co s⟩⟩
  have full_π : ∀ s j, j ≤ t → full (π s) j = sp s.1 j := by
    intro s j hj
    simp only [full, π, pt]
    by_cases h : j % 2 = ε % 2
    · rw [if_pos ⟨h, hj⟩, if_neg (by omega), sup_bot_eq]
    · rw [if_neg (by omega), if_pos ⟨by omega, hj⟩, bot_sup_eq]
  let Q := Σ p : P, ∀ i : Fin t, {v : U // v ∈ full p (i + 1) ∧ v ∉ full p i}
  let g : B → Q := fun s => ⟨π s, fun i => ⟨s.1 i, by
    rw [full_π s _ (by omega), full_π s _ (by omega)]
    refine ⟨Submodule.subset_span ⟨i, Nat.lt_succ_self _, rfl⟩, ?_⟩
    exact s.2.notMem_span_image (fun h : i.1 < i.1 => lt_irrefl _ h)⟩⟩
  have inj : Function.Injective g := by
    intro s s' h
    have h2 : ∀ x : Q, ∀ x' : Q, x = x' → ∀ i, (x.2 i).1 = (x'.2 i).1 := by rintro x _ rfl i; rfl
    exact Subtype.ext (funext fun i => h2 _ _ h i)
  have c := Fintype.card_le_of_injective g inj
  have cQ : Fintype.card Q = Fintype.card P * ∏ i : Fin t, (q ^ (i.1 + 1) - q ^ i.1) := by
    rw [Fintype.card_sigma, sum_const_nat (m := ∏ i : Fin t, (q ^ (i.1 + 1) - q ^ i.1)), card_univ]
    intro p _
    rw [Fintype.card_pi]
    refine prod_congr rfl fun i _ => ?_
    have cf : ∀ W : Submodule K U, (univ.filter (· ∈ W)).card = q ^ finrank K W := fun W => by
      rw [← card_sub, Fintype.card_subtype]
    rw [Fintype.card_subtype, filter_and_not, card_sdiff_of_subset
      (monotone_filter_right _ fun _ _ hx => full_le p i (by omega) hx), cf, cf,
      full_rank p _ (by omega), full_rank p _ (by omega)]
  have cP : Fintype.card P ≤ Fintype.card (Part K U ε) * (q + 1) ^ (S (ε + 1) t).card := by
    rw [Fintype.card_sigma]
    exact (sum_le_card_nsmul _ _ _ fun E _ => card_compat E.2).trans (by rw [card_univ, smul_eq_mul])
  have cB : Fintype.card B = ∏ i : Fin t, (q ^ t - q ^ i.1) := by
    rw [← Nat.card_eq_fintype_card]; exact card_linearIndependent le_rfl
  rw [cB, cQ] at c
  have low : (∏ i : Fin t, q ^ (t - 1 - i.1)) * ∏ i : Fin t, (q ^ (i.1 + 1) - q ^ i.1) ≤
      ∏ i : Fin t, (q ^ t - q ^ i.1) := by
    rw [← prod_mul_distrib]
    refine prod_le_prod fun i _ => ?_
    have := i.2
    rw [Nat.mul_sub, ← pow_add, ← pow_add, show t - 1 - i.1 + (i.1 + 1) = t by omega]
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_right (by omega) (by omega)) _
  have pos : 0 < ∏ i : Fin t, (q ^ (i.1 + 1) - q ^ i.1) :=
    prod_pos fun i _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right q1 (Nat.lt_succ_self _))
  rw [← prod_pow_eq_pow_sum]
  exact (Nat.le_of_mul_le_mul_right (low.trans c) pos).trans cP

end Flags
