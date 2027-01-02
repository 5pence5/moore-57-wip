import Geo
import Vect2
import Lines
import Field3

/-!
# Most lines go to lines
-/

open Finset Classical Configuration Configuration.ProjectivePlane

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

universe u

variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
  {Q : Type u} [AddCommGroup Q] [Fintype Q]

/-- the number of pairs whose sum is not respected -/
lemma card_Bd {l : L} {O : Af (P := P) l} {φ : Af (P := P) l → Q} {U : Finset (Af (P := P) l)} (hφ : φ O = 0) (hO : O ∈ U)
    {N : Finset (Af (P := P) l × Af (P := P) l)}
    (hN : ∀ a b c, a ∈ U → b ∈ U → (a, b) ∉ N → RR l O.1 a.1 b.1 c.1 → c ∈ U ∧ φ c = φ a + φ b) :
    ∑ D, #{p ∈ Bd l O φ U | Sd l D O p.1} ≤
      (order P L + 1) * #Uᶜ + (2 * (#Uᶜ * order P L ^ 2) + (#N + (order P L + 1) * order P L ^ 2)) := by
  set n := order P L with hn
  have cA : Fintype.card (Af (P := P) l) = n ^ 2 := card_Af l
  rw [← card_sigma]
  set Z := (univ : Finset (Di (P := P) l)).sigma fun D => {p ∈ Bd l O φ U | Sd l D O p.1} with hZ
  have mZ : ∀ {t}, t ∈ Z → t.2 ∈ Bd l O φ U ∧ Sd l t.1 O t.2.1 := fun {t} h => mem_filter.1 (mem_sigma.1 h).2
  rw [← card_filter_add_card_filter_not (s := Z) (fun t => O = t.2.1)]
  refine Nat.add_le_add ?_ ?_
  · rw [hn, ← card_Di (P := P) l, ← card_univ, ← card_product]
    refine card_le_card_of_injOn (fun t => (t.1, t.2.2)) (fun t ht => ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 ht
      refine mem_coe.2 (mem_product.2 ⟨mem_univ _, mem_compl.2 fun h3 => ?_⟩)
      refine (mem_filter.1 (mZ h1).1).2 ⟨h2 ▸ hO, h3, ?_, ?_⟩
      · rw [← h2, sm_O]; exact h3
      · rw [← h2, sm_O, hφ, zero_add]
    · rintro ⟨D, x, y⟩ ht ⟨D', x', y'⟩ ht' e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have h1 := (mem_filter.1 ht).2
      have h2 := (mem_filter.1 ht').2
      simp only at h1 h2
      rw [← h1, ← h2]
  · let T₁ : Finset (Af (P := P) l × Af (P := P) l) := Uᶜ ×ˢ univ
    let T₂ : Finset (Af (P := P) l × Af (P := P) l) := univ ×ˢ Uᶜ
    let T₃ : Finset (Af (P := P) l × Af (P := P) l) := {p | O = p.1 ∨ dr l O.1 p.1.1 = dr l O.1 p.2.1}
    have t1 : #T₁ = #Uᶜ * n ^ 2 := by rw [card_product, card_univ, cA]
    have t2 : #T₂ = #Uᶜ * n ^ 2 := by rw [card_product, card_univ, cA, mul_comm]
    have t3 : #T₃ ≤ (n + 1) * n ^ 2 := by
      refine (card_le_mul_card_image_of_maps_to (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _) (n + 1) fun p _ => ?_).trans ?_
      · refine (card_le_card_of_injOn Prod.fst (fun t ht => ?_) ?_).trans (card_dir O.2 (dr l O.1 p.1))
        · obtain ⟨h1, h2⟩ := mem_filter.1 ht
          refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
          rcases (mem_filter.1 h1).2 with h | h
          · exact Or.inl (congrArg Subtype.val h)
          · exact Or.inr (h2 ▸ h)
        · intro a ha b hb e
          exact Prod.ext e ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
      · rw [card_univ, cA]
    have h1 : #{t ∈ Z | ¬ O = t.2.1} ≤ #((T₁ ∪ T₂) ∪ (N ∪ T₃)) := by
      refine card_le_card_of_injOn (fun t => t.2) (fun t ht => ?_) ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 ht
        by_contra hh
        simp only [mem_coe, mem_union, not_or] at hh
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hh
        have a1 : t.2.1 ∈ U := by by_contra h; exact a1 (mem_product.2 ⟨mem_compl.2 h, mem_univ _⟩)
        have a2 : t.2.2 ∈ U := by by_contra h; exact a2 (mem_product.2 ⟨mem_univ _, mem_compl.2 h⟩)
        have a4 : ¬ (O = t.2.1 ∨ dr l O.1 t.2.1.1 = dr l O.1 t.2.2.1) := fun h => a4 (mem_filter.2 ⟨mem_univ _, h⟩)
        push Not at a4
        have h3 : RR l O.1 t.2.1.1 t.2.2.1 (sm l O t.2.1 t.2.2).1 := by
          by_cases hy : O = t.2.2
          · have : RR l O.1 t.2.1.1 t.2.2.1 t.2.1.1 := Or.inr (Or.inl ⟨(congrArg Subtype.val hy).symm, rfl⟩)
            rw [sm_eq (z := t.2.1) this]; exact this
          · exact Or.inr (Or.inr (sm_pg a4.1 hy a4.2))
        have h4 := hN _ _ _ a1 a2 a3 h3
        exact (mem_filter.1 (mZ h1).1).2 ⟨a1, a2, h4.1, h4.2⟩
      · rintro ⟨D, p⟩ ht ⟨D', p'⟩ ht' e
        obtain rfl : p = p' := e
        have h1 := mZ (mem_filter.1 ht).1
        have h2 := mZ (mem_filter.1 ht').1
        have h3 : ¬ O = p.1 := (mem_filter.1 ht).2
        obtain rfl : D = D' := Subtype.ext ((h1.2.dr h3).symm.trans (h2.2.dr h3))
        rfl
    have h2 := card_union_le (T₁ ∪ T₂) (N ∪ T₃)
    have h3 := card_union_le T₁ T₂
    have h4 := card_union_le N T₃
    omega

variable {K : Type u} [Field K] [Fintype K] [Module K Q]

/-- the direction of a line -/
def dd (l : L) (D₀ : Di (P := P) l) (m : L) : Di (P := P) l := if h : m ≠ l then ⟨mt P m l, mr h⟩ else D₀

lemma Sd_dd {l : L} {D₀ : Di (P := P) l} {m : L} (h : m ≠ l) {x y : Af (P := P) l} (hx : x.1 ∈ m) (hy : y.1 ∈ m) :
    Sd l (dd l D₀ m) x y := by
  refine ⟨m, ?_, hx, hy⟩
  rw [dd, dite_eq_left h]; exact ml h

/-- bad pairs on a line -/
def bp (l : L) (D₀ : Di (P := P) l) (φ : Af (P := P) l → Q) (U : Finset (Af (P := P) l)) (K : Type u) [Field K] [Module K Q]
    (v : Di (P := P) l → Q) (m : L) : Finset (Af (P := P) l × Af (P := P) l) :=
  {p | (p.1.1 ∈ m ∧ p.2.1 ∈ m) ∧ ¬ (p.1 ∈ U ∧ p.2 ∈ U ∧ ∃ k : K, φ p.2 = φ p.1 + k • v (dd l D₀ m))}

lemma mem_bp {l : L} {D₀ : Di (P := P) l} {φ : Af (P := P) l → Q} {U : Finset (Af (P := P) l)}
    {v : Di (P := P) l → Q} {m : L} {p : Af (P := P) l × Af (P := P) l} : p ∈ bp l D₀ φ U K v m ↔
      (p.1.1 ∈ m ∧ p.2.1 ∈ m) ∧ ¬ (p.1 ∈ U ∧ p.2 ∈ U ∧ ∃ k : K, φ p.2 = φ p.1 + k • v (dd l D₀ m)) := by
  simp only [bp, mem_filter, mem_univ, true_and]

lemma card_Af_on {l m : L} (h : m ≠ l) : #{x : Af (P := P) l | x.1 ∈ m} = order P L := by
  rw [← card_off (P := P) h]
  refine card_bij (fun y _ => y.1) (fun y hy => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2, y.2⟩)
    (fun _ _ _ _ e => Subtype.ext e) fun y hy => ?_
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
  exact ⟨⟨y, h2⟩, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩

lemma card_bp_sum {l : L} {O : Af (P := P) l} {D₀ : Di (P := P) l} {φ : Af (P := P) l → Q} {U : Finset (Af (P := P) l)}
    (hU : Set.InjOn φ U) {v : Di (P := P) l → Q} :
    ∑ m ∈ univ.erase l, #(bp l D₀ φ U K v m) ≤ (order P L + 1) * order P L ^ 2 + (#Uᶜ * (order P L + 1) +
      (#{c | ¬ (c ∈ U ∧ ∀ D, Sd l D O c → ∃ k : K, φ c = k • v D)} * order P L ^ 2 + #(Bd l O φ U))) := by
  set n := order P L with hn
  have cA : Fintype.card (Af (P := P) l) = n ^ 2 := card_Af l
  have Hp := pl_of P L
  set X : Finset (Af (P := P) l) := {c | ¬ (c ∈ U ∧ ∀ D, Sd l D O c → ∃ k : K, φ c = k • v D)} with hX
  rw [← card_sigma]
  set Z := (univ.erase l).sigma fun m => bp l D₀ φ U K v m with hZ
  have mZ : ∀ {t}, t ∈ Z → t.1 ≠ l ∧ (t.2.1.1 ∈ t.1 ∧ t.2.2.1 ∈ t.1) ∧
      ¬ (t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ ∃ k : K, φ t.2.2 = φ t.2.1 + k • v (dd l D₀ t.1)) := fun {t} h =>
    ⟨(mem_erase.1 (mem_sigma.1 h).1).1, mem_bp.1 (mem_sigma.1 h).2⟩
  rw [← card_filter_add_card_filter_not (s := Z) (fun t => O.1 ∈ t.1),
    ← card_filter_add_card_filter_not (s := {t ∈ Z | ¬ O.1 ∈ t.1}) (fun t => t.2.1 = t.2.2)]
  refine Nat.add_le_add ?_ (Nat.add_le_add ?_ ?_)
  · have h1 : #(({m : L | O.1 ∈ m} : Finset L).sigma fun m =>
        ({x : Af (P := P) l | x.1 ∈ m} : Finset _) ×ˢ ({x : Af (P := P) l | x.1 ∈ m} : Finset _)) = (n + 1) * n ^ 2 := by
      rw [card_sigma, sum_congr rfl (g := fun _ => n ^ 2), sum_const, smul_eq_mul]
      · congr 1; convert Hp.th O.1
      · intro m hm
        rw [card_product, card_Af_on (nel (mem_filter.1 hm).2 O.2), sq]
    rw [← h1]
    refine card_le_card fun t ht => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    have h3 := (mZ h1).2.1
    exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, h2⟩, mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h3.1⟩, mem_filter.2 ⟨mem_univ _, h3.2⟩⟩⟩
  · have h1 : #((Uᶜ).sigma fun x => ({m : L | x.1 ∈ m} : Finset L)) = #Uᶜ * (n + 1) := by
      rw [card_sigma, sum_congr rfl (g := fun _ => n + 1), sum_const, smul_eq_mul]
      intro x _; convert Hp.th x.1
    rw [← h1]
    refine card_le_card_of_injOn (fun t => ⟨t.2.1, t.1⟩) (fun t ht => ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 ht
      have h3 := mZ (mem_filter.1 h1).1
      refine mem_coe.2 (mem_sigma.2 ⟨mem_compl.2 fun h => h3.2.2 ⟨h, h2 ▸ h, 0, ?_⟩, mem_filter.2 ⟨mem_univ _, h3.2.1.1⟩⟩)
      rw [h2, zero_smul, add_zero]
    · rintro ⟨m, x, y⟩ ht ⟨m', x', y'⟩ ht' e
      obtain ⟨rfl, e2⟩ := Sigma.mk.inj e
      obtain rfl := eq_of_heq e2
      have h1 := (mem_filter.1 ht).2
      have h2 := (mem_filter.1 ht').2
      simp only at h1 h2
      rw [← h1, ← h2]
  · have H := affine (O := O) hU
    have hex : ∀ t ∈ ({t ∈ ({t ∈ Z | ¬ O.1 ∈ t.1} : Finset _) | ¬ t.2.1 = t.2.2} : Finset _), ∃ c,
        Sd l (dd l D₀ t.1) O c ∧ sm l O c t.2.1 = t.2.2 := by
      intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨h1, h3⟩ := mem_filter.1 h1
      have h4 := mZ h1
      refine H.ex (Sd_dd h4.1 h4.2.1.1 h4.2.1.2) fun h5 => h3 ?_
      obtain ⟨m, a1, a2, a3⟩ := h5
      have h6 : (dd l D₀ t.1).1 ∈ t.1 := by rw [dd, dite_eq_left h4.1]; exact ml h4.1
      rw [← leq (nep (dd l D₀ t.1).2 t.2.1.2) a1 a3 h6 h4.2.1.1]; exact a2
    have : Nonempty (Af (P := P) l) := ⟨O⟩
    choose! f hf using hex
    have h1 : #((X ×ˢ (univ : Finset (Af (P := P) l))) ∪ Bd l O φ U) ≤ #X * n ^ 2 + #(Bd l O φ U) := by
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      rw [card_product, card_univ, cA]
    refine le_trans (card_le_card_of_injOn (fun t => (f t, t.2.1)) (fun t ht => ?_) ?_) h1
    · have h2 := hf t ht
      have h3 := mZ (mem_filter.1 (mem_filter.1 ht).1).1
      by_contra hh
      simp only [mem_coe, mem_union, not_or] at hh
      obtain ⟨a1, a2⟩ := hh
      have a1 : f t ∈ U ∧ ∀ D, Sd l D O (f t) → ∃ k : K, φ (f t) = k • v D := by
        by_contra h; exact a1 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, mem_univ _⟩)
      obtain ⟨b1, b2, b3, b4⟩ := H.ok _ _ a2
      obtain ⟨k, hk⟩ := a1.2 _ h2.1
      rw [h2.2] at b3 b4
      exact h3.2.2 ⟨b2, b3, k, by rw [b4, hk, add_comm]⟩
    · intro t ht t' ht' e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have h2 := (hf t ht).2
      have h2' := (hf t' ht').2
      have hne := (mem_filter.1 ht).2
      have h3 := mZ (mem_filter.1 (mem_filter.1 ht).1).1
      have h3' := mZ (mem_filter.1 (mem_filter.1 ht').1).1
      have e3 : t.2.2 = t'.2.2 := by rw [← h2, ← h2', e1, e2]
      have e4 : t.1 = t'.1 := leq (fun e => hne (Subtype.ext e)) h3.2.1.1 h3.2.1.2 (e2 ▸ h3'.2.1.1) (e3 ▸ h3'.2.1.2)
      exact Sigma.ext e4 (heq_of_eq (Prod.ext e2 e3))

/-- the matching of the points -/
def MP (l : L) (φ : Af (P := P) l → Q) (U : Finset (Af (P := P) l)) (em : Q → PK K) (x : P) (q : PK K) : Prop :=
  ∃ h : x ∉ l, (⟨x, h⟩ : Af (P := P) l) ∈ U ∧ q = em (φ ⟨x, h⟩)

lemma MP_pm {l : L} {φ : Af (P := P) l → Q} {U : Finset (Af (P := P) l)} (hU : Set.InjOn φ U) {em : Q → PK K}
    (he : Function.Injective em) : PM (MP l φ U em) where
  r := by rintro x q q' ⟨h, -, rfl⟩ ⟨h', -, rfl⟩; rfl
  l := by
    rintro x x' q ⟨h, h1, rfl⟩ ⟨h', h1', e⟩
    exact congrArg Subtype.val (hU h1 h1' (he e))

/-- most points of most lines go to one line -/
lemma exists_ex {l : L} {D₀ : Di (P := P) l} {φ : Af (P := P) l → Q} {U : Finset (Af (P := P) l)}
    {v : Di (P := P) l → Q} {em : Q → PK K}
    (hv : ∀ D, v D ≠ 0) (hem : ∀ v : Q, v ≠ 0 → ∀ q, ∃ m, ∀ k : K, IK K (em (q + k • v)) m) :
    ∃ ex : L → PK K, order P L * ∑ m, #(ms (fun (x : P) (m : L) => x ∈ m) (IK K) (MP l φ U em) m (ex m)) ≤
      order P L * (order P L ^ 2 + 2 * order P L + 1) + ∑ m ∈ univ.erase l, #(bp l D₀ φ U K v m) := by
  set n := order P L with hn
  have n2 : 2 ≤ n := one_lt_order P L
  have Hp := pl_of P L
  have hex : ∀ m, ∃ m', m ≠ l → n * #(ms (fun (x : P) (m : L) => x ∈ m) (IK K) (MP l φ U em) m m') ≤
      n + #(bp l D₀ φ U K v m) := by
    intro m
    by_cases hm : m ≠ l
    swap
    · exact ⟨(hem _ (hv D₀) 0).choose, fun h => absurd h hm⟩
    set Y : Finset (Af (P := P) l) := {x | x.1 ∈ m} with hY
    have cY : #Y = n := card_Af_on hm
    obtain ⟨x, hx, h1⟩ := ex_avg (s := Y) (by rw [← card_pos]; omega)
      (fun x => #{y ∈ Y | (x, y) ∈ bp l D₀ φ U K v m}) (B := #(bp l D₀ φ U K v m)) (by
        rw [← card_sigma]
        refine card_le_card_of_injOn (fun t => (t.1, t.2)) (fun t ht => (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).2) ?_
        rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl)
    obtain ⟨m', hm'⟩ := hem _ (hv (dd l D₀ m)) (φ x)
    refine ⟨m', fun _ => ?_⟩
    have h2 : ms (fun (x : P) (m : L) => x ∈ m) (IK K) (MP l φ U em) m m' ⊆
        {mt P m l} ∪ ({y ∈ Y | (x, y) ∈ bp l D₀ φ U K v m} : Finset _).image Subtype.val := by
      intro y hy
      obtain ⟨-, h3, h4⟩ := mem_filter.1 hy
      by_cases h5 : y ∈ l
      · exact mem_union_left _ (mem_singleton.2 (meq hm h3 h5).symm)
      · refine mem_union_right _ (mem_image.2 ⟨⟨y, h5⟩, ?_, rfl⟩)
        have h6 : (⟨y, h5⟩ : Af (P := P) l) ∈ Y := mem_filter.2 ⟨mem_univ _, h3⟩
        refine mem_filter.2 ⟨h6, mem_bp.2 ⟨⟨(mem_filter.1 hx).2, h3⟩, ?_⟩⟩
        rintro ⟨-, h7, k, h8⟩
        refine h4 ⟨_, ⟨h5, h7, rfl⟩, ?_⟩
        simp only at h8
        rw [h8]; exact hm' k
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    rw [card_singleton] at h3
    have h4 := h3.trans (Nat.add_le_add_left card_image_le 1)
    have h5 := Nat.mul_le_mul_left n h4
    rw [mul_add, mul_one] at h5
    refine h5.trans (Nat.add_le_add_left ?_ _)
    rw [mul_comm, ← cY]; exact h1
  choose ex hex using hex
  refine ⟨ex, ?_⟩
  have h0 : #(ms (fun (x : P) (m : L) => x ∈ m) (IK K) (MP l φ U em) l (ex l)) ≤ n + 1 := by
    have e : #({x : P | x ∈ l} : Finset P) = n + 1 := card_on l
    rw [← e]
    exact card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2.1⟩
  rw [← add_sum_erase _ _ (mem_univ l), mul_add, mul_sum]
  have h1 := sum_le_sum (s := univ.erase l) fun m hm => hex m (mem_erase.1 hm).1
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, card_lines P L, ← hn] at h1
  have h2 := Nat.mul_le_mul_left n h0
  have e : n * (n ^ 2 + 2 * n + 1) = n * (n + 1) + (n ^ 2 + n + 1 - 1) * n := by
    rw [Nat.add_sub_cancel]; ring
  rw [e]
  omega

end

end DesarguesGap
