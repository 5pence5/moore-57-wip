import PerfectGap.Line

/-!
# Steps 2 and 3, and the main theorem
-/

open Finset

set_option linter.unusedSectionVars false

namespace PerfectGap

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ### Step 2: doubling is a permutation of `D` -/

lemma pairs_same_double (D : Finset G) :
    #{p ∈ D ×ˢ D | p.1 ≠ p.2 ∧ p.1 + p.1 = p.2 + p.2} ≤ 2 * defect D := by
  have h1 : #{p ∈ D ×ˢ D | p.1 ≠ p.2 ∧ p.1 + p.1 = p.2 + p.2} ≤
      ∑ g with 1 ≤ err D g, rep D g := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 - p.2)
      (s := {p ∈ D ×ˢ D | p.1 ≠ p.2 ∧ p.1 + p.1 = p.2 + p.2}) (t := {g | 1 ≤ err D g}) (by
        intro p hp
        simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        refine one_le_err D (p := p) (q := (p.2, p.1)) ⟨h1, h2⟩ ⟨h2, h1⟩
          (fun e => h3 (congrArg Prod.fst e)) ?_ h3
        rw [sub_eq_sub_iff_add_eq_add, h4])
    rw [this]
    refine Finset.sum_le_sum fun g _ => Finset.card_le_card fun p hp => ?_
    simp only [mem_filter] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  refine h1.trans ?_
  have h2 : ∑ g with 1 ≤ err D g, rep D g ≤ ∑ g with 1 ≤ err D g, 2 * (err D g).natAbs := by
    refine Finset.sum_le_sum fun g hg => ?_
    have h := (mem_filter.mp hg).2
    have h0 : g ≠ 0 := by rintro rfl; simp [err] at h
    have : err D g = (rep D g : ℤ) - 1 := by simp [err, h0]
    omega
  refine h2.trans ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

lemma card_sub_image_double (D : Finset G) :
    #D ≤ #(D.image fun a => a + a) + 2 * defect D := by
  classical
  have hc : ∀ y ∈ D.image (fun a => a + a), ∃ a ∈ D, a + a = y := fun y hy => mem_image.mp hy
  choose! c hc1 hc2 using hc
  have h1 : #{a ∈ D | c (a + a) ≠ a} ≤ 2 * defect D := by
    refine le_trans ?_ (pairs_same_double D)
    refine Finset.card_le_card_of_injOn (fun a => (a, c (a + a))) ?_ (fun a _ b _ h => congrArg Prod.fst h)
    intro a ha
    have ha' := mem_filter.mp (by simpa using ha : a ∈ ({a ∈ D | c (a + a) ≠ a} : Finset G))
    have hm : a + a ∈ D.image (fun a => a + a) := mem_image_of_mem _ ha'.1
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq]
    exact ⟨⟨ha'.1, hc1 _ hm⟩, fun e => ha'.2 e.symm, (hc2 _ hm).symm⟩
  have h2 : #{a ∈ D | c (a + a) = a} ≤ #(D.image fun a => a + a) := by
    refine Finset.card_le_card_of_injOn (fun a => a + a) ?_ ?_
    · intro a ha
      have ha' := mem_filter.mp (by simpa using ha : a ∈ ({a ∈ D | c (a + a) = a} : Finset G))
      exact mem_coe.mpr (mem_image_of_mem _ ha'.1)
    · intro a ha b hb h
      have ha' := mem_filter.mp (by simpa using ha : a ∈ ({a ∈ D | c (a + a) = a} : Finset G))
      have hb' := mem_filter.mp (by simpa using hb : b ∈ ({a ∈ D | c (a + a) = a} : Finset G))
      simp only at h
      rw [← ha'.2, ← hb'.2, h]
  have := Finset.card_filter_add_card_filter_not (s := D) (fun a => c (a + a) = a)
  simp only [ne_eq] at h1
  omega

theorem double_injOn (D : Finset G) {n : ℕ} (hk : #D = n + 1)
    (h : 8 * (defect D + 1) ^ 2 ≤ n + 1) (hD : ∀ a ∈ D, a + a ∈ D) :
    Set.InjOn (fun a : G => a + a) D := by
  intro a ha b hb hab
  by_contra hne
  simp only at hab
  -- the defect is positive
  have he : 1 ≤ defect D := by
    have h1 := one_le_err D (p := (a, b)) (q := (b, a)) ⟨ha, hb⟩ ⟨hb, ha⟩
      (fun e => hne (congrArg Prod.fst e)) (by rw [sub_eq_sub_iff_add_eq_add]; exact hab) hne
    have h2 := (card_pos_le D)
    have h3 : 0 < #{g | 1 ≤ err D g} := Finset.card_pos.mpr ⟨a - b, by simpa using h1⟩
    omega
  let φ : G →+ G := AddMonoidHom.mk' (fun x => x + x) (fun x y => by abel)
  let H : Finset G := univ.image φ
  -- at most half of the group is a double
  have hH : 2 * #H ≤ Fintype.card G := by
    have h1 : Fintype.card G = ∑ y ∈ H, #{x | φ x = y} := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_image φ univ
    rw [h1, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    have hne' : x ≠ x + (a - b) := fun e => hne (sub_eq_zero.mp (by simpa using e.symm))
    rw [← Finset.card_pair hne']
    refine Finset.card_le_card fun z hz => ?_
    simp only [mem_insert, mem_singleton] at hz
    simp only [mem_filter, mem_univ, true_and]
    rcases hz with rfl | rfl
    · rfl
    · have : φ (a - b) = 0 := by rw [map_sub, sub_eq_zero]; exact hab
      rw [map_add, this, add_zero]
  have hx : #(D \ H) ≤ 2 * defect D := by
    have h1 := card_sub_image_double D
    have h2 : D.image (fun a => a + a) ⊆ D ∩ H := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_inter.mpr ⟨hD x hx, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩
    have h3 := Finset.card_le_card h2
    have h4 := Finset.card_sdiff_add_card_inter D H
    omega
  -- count the elements outside `H`
  have hout : #(univ \ H) ≤ 2 * (#D * #(D \ H)) + defect D := by
    have h1 : #(univ \ H) ≤ ∑ g ∈ univ \ H, (rep D g + (err D g).natAbs) := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun g hg => ?_
      have h0 : g ≠ 0 := by
        rintro rfl
        exact (mem_sdiff.mp hg).2 (mem_image.mpr ⟨0, mem_univ _, map_zero φ⟩)
      have : err D g = (rep D g : ℤ) - 1 := by simp [err, h0]
      omega
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ g ∈ univ \ H, (err D g).natAbs ≤ defect D :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h3 : ∑ g ∈ univ \ H, rep D g ≤ #((D \ H) ×ˢ D ∪ D ×ˢ (D \ H)) := by
      have h4 := Finset.card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 - p.2)
        (s := {p ∈ D ×ˢ D | p.1 - p.2 ∈ univ \ H}) (t := univ \ H) (by
          intro p hp
          simpa using (mem_filter.mp (mem_coe.mp hp)).2)
      have h5 : ∑ g ∈ univ \ H, rep D g = #{p ∈ D ×ˢ D | p.1 - p.2 ∈ univ \ H} := by
        rw [h4]
        refine Finset.sum_congr rfl fun g hg => ?_
        unfold rep
        congr 1
        ext p
        simp only [mem_filter]
        constructor
        · rintro ⟨h, rfl⟩; exact ⟨⟨h, hg⟩, rfl⟩
        · rintro ⟨⟨h, _⟩, e⟩; exact ⟨h, e⟩
      rw [h5]
      refine Finset.card_le_card fun p hp => ?_
      simp only [mem_filter, mem_product, mem_sdiff, mem_univ, true_and] at hp
      simp only [mem_union, mem_product, mem_sdiff]
      by_cases h6 : p.1 ∈ H
      · by_cases h7 : p.2 ∈ H
        · exfalso
          obtain ⟨x, _, hx⟩ := mem_image.mp h6
          obtain ⟨y, _, hy⟩ := mem_image.mp h7
          exact hp.2 (mem_image.mpr ⟨x - y, mem_univ _, by rw [map_sub, hx, hy]⟩)
        · exact Or.inr ⟨hp.1.1, hp.1.2, h7⟩
      · exact Or.inl ⟨⟨hp.1.1, h6⟩, hp.1.2⟩
    have h4 := Finset.card_union_le ((D \ H) ×ˢ D) (D ×ˢ (D \ H))
    rw [Finset.card_product, Finset.card_product] at h4
    nlinarith
  have hcomp : #(univ \ H) + #H = Fintype.card G := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H), Finset.card_univ]
  have hv := card_group D hk
  have h4 : ∑ g, err D g ≤ defect D := by
    rw [← abs_sum]; exact Finset.sum_le_sum fun g _ => le_abs_self _
  have h5 : Fintype.card G ≤ 2 * (2 * (#D * (2 * defect D)) + defect D) := by
    have := Nat.mul_le_mul_left #D hx
    omega
  rw [hk] at h5
  have h6 : (Fintype.card G : ℤ) ≤ 2 * (2 * ((n + 1) * (2 * defect D)) + defect D) := by
    exact_mod_cast h5
  have h' : 8 * ((defect D : ℤ) + 1) ^ 2 ≤ n + 1 := by exact_mod_cast h
  have he' : (1 : ℤ) ≤ defect D := by exact_mod_cast he
  generalize (defect D : ℤ) = e at *
  have h7 : ((n : ℤ) + 1) * (n + 1) ≤ (n + 1) * (8 * e + 1) + 3 * e := by nlinarith
  have h8 : (8 * e + 9 : ℤ) ≤ n + 1 := by nlinarith
  nlinarith

/-! ### Step 3: arithmetic modulo 4 -/

/-- `err`, with the value `n` at zero. -/
def τ (D : Finset G) (n : ℕ) (g : G) : ℤ := err D g + if g = 0 then (n : ℤ) else 0

lemma sum_diff' (D : Finset G) {n : ℕ} (hk : #D = n + 1) (f : G → ℤ) :
    ∑ a ∈ D, ∑ b ∈ D, f (a - b) = ∑ m, τ D n m * f m + ∑ g, f g := by
  rw [sum_diff D hk]
  simp only [τ, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ,
    ite_true]
  ring

/-- The identity modulo 4 that drives the proof. -/
lemma mod_four (D : Finset G) {n : ℕ} (hk : #D = n + 1)
    (hD : D.image (fun a => a + a) = D) (hinj : Set.InjOn (fun a : G => a + a) D) :
    ∃ c : ℤ, ∀ g : G, (4 : ℤ) ∣ c + τ D n g + ∑ m, τ D n m * τ D n (g - m)
      - ∑ m, τ D n m * (ind D (m - g) + ind D (g - m)) := by
  obtain ⟨P, hP⟩ := exists_pairs D
  have hdbl : ∀ f : G → ℤ, ∑ a ∈ D, f (a + a) = ∑ a ∈ D, f a := fun f => by
    conv_rhs => rw [← hD]
    rw [Finset.sum_image hinj]
  refine ⟨∑ m, τ D n m + Fintype.card G * 0 + (∑ a ∈ D, ∑ b ∈ D, 1) - 2 * (n + 1) + 1, fun g => ?_⟩
  let φ : G → ℤ := fun x => if x = g then 1 else 0
  have hφ : ∀ x, ∑ y, φ (x + y) = 1 := fun x => by
    rw [sum_add_left φ x]; simp [φ]
  -- two symmetric double sums
  have key : ∑ a ∈ D, ∑ b ∈ D, ∑ c ∈ D, ∑ d ∈ D, φ (a + b - (c + d))
      - ∑ a ∈ D, ∑ b ∈ D, ∑ c ∈ D, φ (a + b - c)
      - ∑ a ∈ D, ∑ c ∈ D, ∑ d ∈ D, φ (a - (c + d))
      + ∑ a ∈ D, ∑ c ∈ D, φ (a - c)
      = 4 * ∑ p ∈ P, ∑ q ∈ P, φ (p.1 + p.2 - (q.1 + q.2)) := by
    have i1 : ∀ x : G, ∑ c ∈ D, ∑ d ∈ D, φ (x - (c + d)) =
        ∑ c ∈ D, φ (x - c) + 2 * ∑ q ∈ P, φ (x - (q.1 + q.2)) := fun x => by
      rw [hP (fun c d => φ (x - (c + d))) (fun c d => by rw [add_comm]), hdbl (fun y => φ (x - y))]
    have i2 := hP (fun a b => ∑ c ∈ D, ∑ d ∈ D, φ (a + b - (c + d)) - ∑ c ∈ D, φ (a + b - c))
      (fun a b => by simp only [add_comm a b])
    simp only [Finset.sum_sub_distrib] at i2
    rw [hdbl (fun y => ∑ c ∈ D, ∑ d ∈ D, φ (y - (c + d))), hdbl (fun y => ∑ c ∈ D, φ (y - c))] at i2
    have i3 : ∑ p ∈ P, ∑ c ∈ D, ∑ d ∈ D, φ (p.1 + p.2 - (c + d)) - ∑ p ∈ P, ∑ c ∈ D, φ (p.1 + p.2 - c)
        = 2 * ∑ p ∈ P, ∑ q ∈ P, φ (p.1 + p.2 - (q.1 + q.2)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [i1]; ring
    rw [i3] at i2
    linarith
  have e1 : ∑ a ∈ D, ∑ b ∈ D, ∑ c ∈ D, ∑ d ∈ D, φ (a + b - (c + d)) =
      ∑ m, τ D n m * τ D n (g - m) + ∑ m, τ D n m + ∑ a ∈ D, ∑ b ∈ D, (1 : ℤ) := by
    have s1 : ∀ a c : G, ∑ b ∈ D, ∑ d ∈ D, φ (a + b - (c + d)) =
        ∑ m, τ D n m * φ (a - c + m) + 1 := fun a c => by
      rw [← hφ (a - c), ← sum_diff' D hk (fun y => φ (a - c + y))]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
      congr 1; abel
    have s2 : ∑ a ∈ D, ∑ b ∈ D, ∑ c ∈ D, ∑ d ∈ D, φ (a + b - (c + d)) =
        ∑ a ∈ D, ∑ c ∈ D, (∑ m, τ D n m * φ (a - c + m) + 1) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => s1 a c
    rw [s2]
    simp only [Finset.sum_add_distrib]
    congr 1
    rw [sum_diff' D hk (fun y => ∑ m, τ D n m * φ (y + m))]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      rw [Finset.sum_eq_single (g - m)]
      · simp [φ]
      · intro b _ hb
        have : m + b ≠ g := fun h => hb (by rw [← h]; abel)
        simp [φ, this]
      · simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum]
      simp only [add_comm _ m]
      rw [hφ, mul_one]
  have e2 : ∑ a ∈ D, ∑ b ∈ D, ∑ c ∈ D, φ (a + b - c) =
      ∑ m, τ D n m * ind D (g - m) + (n + 1) := by
    have : ∀ a ∈ D, ∑ b ∈ D, ∑ c ∈ D, φ (a + b - c) = ∑ m, τ D n m * φ (a + m) + 1 := fun a _ => by
      rw [← hφ a, ← sum_diff' D hk (fun y => φ (a + y))]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
      congr 1; abel
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      simp [φ, ind, ← eq_sub_iff_add_eq]
    · simp [hk]
  have e3 : ∑ a ∈ D, ∑ c ∈ D, ∑ d ∈ D, φ (a - (c + d)) =
      ∑ m, τ D n m * ind D (m - g) + (n + 1) := by
    have : ∀ d ∈ D, ∑ a ∈ D, ∑ c ∈ D, φ (a - (c + d)) = ∑ m, τ D n m * φ (-d + m) + 1 :=
      fun d _ => by
        rw [← hφ (-d), ← sum_diff' D hk (fun y => φ (-d + y))]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
        congr 1; abel
    have sw : ∑ a ∈ D, ∑ c ∈ D, ∑ d ∈ D, φ (a - (c + d)) =
        ∑ d ∈ D, ∑ a ∈ D, ∑ c ∈ D, φ (a - (c + d)) := by
      rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
    rw [sw, Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have : ∀ d, (-d + m = g ↔ d = m - g) := fun d => by
        constructor
        · rintro rfl; abel
        · rintro rfl; abel
      simp [φ, ind, this]
    · simp [hk]
  have e4 : ∑ a ∈ D, ∑ c ∈ D, φ (a - c) = τ D n g + 1 := by
    rw [sum_diff' D hk]; simp [φ]
  rw [e1, e2, e3, e4] at key
  refine ⟨∑ p ∈ P, ∑ q ∈ P, φ (p.1 + p.2 - (q.1 + q.2)), ?_⟩
  rw [← key]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

lemma rep_le (D : Finset G) {h : G} (h0 : h ≠ 0) : rep D h ≤ defect D + 1 := by
  have h1 : (err D h).natAbs ≤ defect D :=
    Finset.single_le_sum (f := fun g => (err D g).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ h)
  have : err D h = (rep D h : ℤ) - 1 := by simp [err, h0]
  omega

/-- **Step 3.**  If doubling permutes `D` and few differences fail, then `4 ∣ τ`. -/
theorem four_dvd_tau (D : Finset G) {n : ℕ} (hk : #D = n + 1)
    (h : 8 * (defect D + 1) ^ 2 ≤ n + 1)
    (hD : D.image (fun a => a + a) = D) (hinj : Set.InjOn (fun a : G => a + a) D) (m : G) :
    (4 : ℤ) ∣ τ D n m := by
  obtain ⟨c, hc⟩ := mod_four D hk hD hinj
  set e := defect D with he
  let U : Finset G := insert 0 ({g | err D g ≠ 0} : Finset G)
  have hU : #U ≤ e + 1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    rw [he, defect, Finset.card_eq_sum_ones]
    calc ∑ g with err D g ≠ 0, 1 ≤ ∑ g with err D g ≠ 0, (err D g).natAbs :=
          Finset.sum_le_sum fun g hg => by have := (mem_filter.mp hg).2; omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hτ : ∀ g, g ∉ U → τ D n g = 0 := fun g hg => by
    simp only [U, mem_insert, mem_filter, mem_univ, true_and, not_or, not_not] at hg
    simp [τ, hg.1, hg.2]
  let S : Finset G := (U ×ˢ U).image fun p => p.1 + p.2
  have hS : #S ≤ (e + 1) ^ 2 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, sq]; exact Nat.mul_le_mul hU hU
  have hUS : ∀ g, g ∉ S → g ∉ U := fun g hg h' =>
    hg (mem_image.mpr ⟨(g, 0), mem_product.mpr ⟨h', mem_insert_self _ _⟩, add_zero g⟩)
  have hconv : ∀ g, g ∉ S → ∑ m, τ D n m * τ D n (g - m) = 0 := fun g hg => by
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : m ∈ U
    · by_cases h2 : g - m ∈ U
      · exact absurd (mem_image.mpr ⟨(m, g - m), mem_product.mpr ⟨h1, h2⟩, by simp⟩) hg
      · rw [hτ _ h2, mul_zero]
    · rw [hτ _ h1, zero_mul]
  -- an element where everything vanishes
  have hc0 : (4 : ℤ) ∣ c := by
    let B : Finset G := S ∪ ((U ×ˢ D).image (fun p => p.1 - p.2) ∪ (U ×ˢ D).image (fun p => p.1 + p.2))
    have hB : #B ≤ (e + 1) ^ 2 + ((e + 1) * (n + 1) + (e + 1) * (n + 1)) := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add hS
        ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))) <;>
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, hk]; exact Nat.mul_le_mul_right _ hU
    have hlt : #B < #(univ : Finset G) := by
      refine hB.trans_lt ?_
      rw [Finset.card_univ]
      have hv := card_group D hk
      have h4 : ∑ g, err D g ≤ e := by
        rw [he, ← abs_sum]; exact Finset.sum_le_sum fun g _ => le_abs_self _
      have h' : 8 * ((e : ℤ) + 1) ^ 2 ≤ n + 1 := by exact_mod_cast h
      have h6 : ((e : ℤ) + 1) ^ 2 + ((e + 1) * (n + 1) + (e + 1) * (n + 1)) < Fintype.card G := by
        have h7 : (0 : ℤ) ≤ e := by positivity
        have h8 : (8 * e + 8 : ℤ) ≤ n + 1 := by nlinarith
        nlinarith
      exact_mod_cast h6
    obtain ⟨g, -, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [B, mem_union, not_or] at hg
    obtain ⟨g1, g2, g3⟩ := hg
    have h1 := hc g
    have h2 : ∑ m, τ D n m * (ind D (m - g) + ind D (g - m)) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : m ∈ U
      · have a1 : m - g ∉ D := fun hd => g2 (mem_image.mpr ⟨(m, m - g), mem_product.mpr ⟨hm, hd⟩, by simp⟩)
        have a2 : g - m ∉ D := fun hd => g3 (mem_image.mpr ⟨(m, g - m), mem_product.mpr ⟨hm, hd⟩, by simp⟩)
        simp [ind, a1, a2]
      · rw [hτ _ hm, zero_mul]
    rw [hconv g g1, h2, hτ g (hUS g g1)] at h1
    simpa using h1
  by_contra hm
  have hmU : m ∈ U := by
    by_contra h1; rw [hτ m h1] at hm; exact hm (dvd_zero _)
  -- a point `d` of `D` for which `d + m` sees only the term of `m`
  let B1 : Finset G := (U.erase m).biUnion fun u => {d ∈ D | d + (m - u) ∈ D}
  let B2 : Finset G := U.biUnion fun u => {d ∈ D | u - m - d ∈ D}
  let B3 : Finset G := S.image (· - m)
  have hB1 : #B1 ≤ (e + 1) * (e + 1) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ u ∈ U.erase m, #{d ∈ D | d + (m - u) ∈ D} ≤ ∑ u ∈ U.erase m, (e + 1) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have h1 := rep_sum D (m - u)
          have h2 : ∑ b ∈ D, ind D (b + (m - u)) = (#{d ∈ D | d + (m - u) ∈ D} : ℤ) := by
            simp only [ind]; rw [Finset.sum_boole]
          rw [h2] at h1
          have h3 : rep D (m - u) = #{d ∈ D | d + (m - u) ∈ D} := by exact_mod_cast h1
          rw [← h3]
          exact rep_le D (sub_ne_zero.mpr (Finset.ne_of_mem_erase hu).symm)
      _ = #(U.erase m) * (e + 1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans hU)
  have hB2 : #B2 ≤ (e + 1) * (e + 2) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ u ∈ U, #{d ∈ D | u - m - d ∈ D} ≤ ∑ u ∈ U, (e + 2) :=
          Finset.sum_le_sum fun u _ => card_sum_le D (u - m)
      _ = #U * (e + 2) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hU
  have hB3 : #B3 ≤ (e + 1) ^ 2 := Finset.card_image_le.trans hS
  obtain ⟨d, hd, hdB⟩ : ∃ d ∈ D, d ∉ B1 ∪ (B2 ∪ B3) := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    have h1 := Finset.card_union_le B1 (B2 ∪ B3)
    have h2 := Finset.card_union_le B2 B3
    rw [hk]
    nlinarith
  simp only [mem_union, not_or] at hdB
  obtain ⟨b1, b2, b3⟩ := hdB
  have hgS : d + m ∉ S := fun h' => b3 (mem_image.mpr ⟨d + m, h', by simp⟩)
  have h1 := hc (d + m)
  have h2 : ∑ u, τ D n u * (ind D (u - (d + m)) + ind D (d + m - u)) = τ D n m := by
    rw [Finset.sum_eq_single m]
    · have a1 : m - (d + m) ∉ D := fun h' => b2 (mem_biUnion.mpr ⟨m, hmU, mem_filter.mpr ⟨hd, by
        have : m - m - d = m - (d + m) := by abel
        rwa [this]⟩⟩)
      have a2 : d + m - m ∈ D := by simpa using hd
      simp only [ind, a1, a2, ite_true, ite_false]; ring
    · intro u _ hu
      by_cases huU : u ∈ U
      · have a1 : u - (d + m) ∉ D := fun h' => b2 (mem_biUnion.mpr ⟨u, huU, mem_filter.mpr ⟨hd, by
          have : u - m - d = u - (d + m) := by abel
          rwa [this]⟩⟩)
        have a2 : d + m - u ∉ D := fun h' => b1 (mem_biUnion.mpr
          ⟨u, mem_erase.mpr ⟨hu, huU⟩, mem_filter.mpr ⟨hd, by rwa [← add_sub_assoc]⟩⟩)
        simp [ind, a1, a2]
      · rw [hτ _ huU, zero_mul]
    · simp
  rw [hconv _ hgS, h2, hτ _ (hUS _ hgS)] at h1
  apply hm
  have h3 := (dvd_sub hc0 h1)
  have : c - (c + 0 + 0 - τ D n m) = τ D n m := by ring
  rwa [this] at h3

/-! ### Main theorem -/

lemma rep_translate (D : Finset G) (x g : G) : rep (D.image (· - x)) g = rep D g := by
  unfold rep
  symm
  refine Finset.card_bij (fun p _ => (p.1 - x, p.2 - x)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨mem_image_of_mem _ hp.1.1, mem_image_of_mem _ hp.1.2⟩, by rw [← hp.2]; abel⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq, sub_left_inj] at h
    exact Prod.ext h.1 h.2
  · intro p hp
    simp only [mem_filter, mem_product, mem_image] at hp
    obtain ⟨⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩, h3⟩ := hp
    refine ⟨(a, b), ?_, Prod.ext h1 h2⟩
    simp only [mem_filter, mem_product]
    exact ⟨⟨ha, hb⟩, by rw [← h3, ← h1, ← h2]; abel⟩

/-- **Main theorem.**  Let `n` be even and let `D` be any `n + 1` elements of a finite abelian
group.  If `8 (defect + 1)² ≤ n + 1`, then `4 ∣ n` and every nonzero element is a difference of
`D` in a number of ways that is `1` modulo `4`; in particular no difference is missing. -/
theorem main (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n)
    (h : 8 * (defect D + 1) ^ 2 ≤ n + 1) :
    4 ∣ n ∧ ∀ g ≠ 0, rep D g % 4 = 1 := by
  obtain ⟨x, hx⟩ := exists_translate D hk hn h
  have herr : ∀ g, err (D.image (· - x)) g = err D g := fun g => by simp [err, rep_translate]
  have hdef : defect (D.image (· - x)) = defect D := by simp [defect, herr]
  have hk' : #(D.image (· - x)) = n + 1 := by
    rw [Finset.card_image_of_injective _ (sub_left_injective), hk]
  have hdbl : ∀ a ∈ D.image (· - x), a + a ∈ D.image (· - x) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨b + b - x, hx b hb, by abel⟩
  have hinj := double_injOn _ hk' (by rw [hdef]; exact h) hdbl
  have himg : (D.image (· - x)).image (fun a => a + a) = D.image (· - x) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      exact hdbl a ha
    · rw [Finset.card_image_of_injOn hinj]
  have h4 := four_dvd_tau _ hk' (by rw [hdef]; exact h) himg hinj
  refine ⟨?_, fun g hg => ?_⟩
  · have := h4 0
    simp [τ, err] at this
    exact_mod_cast this
  · have := h4 g
    simp only [τ, hg, ite_false, add_zero, err, rep_translate] at this
    omega

/-- If some nonzero element is not a difference, or is a difference in exactly 2, 3 or 4 ways,
then the rule fails at least about `sqrt (n / 8)` times. -/
theorem gap (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n) {g : G} (hg : g ≠ 0)
    (h1 : rep D g % 4 ≠ 1) : n + 1 < 8 * (defect D + 1) ^ 2 := by
  by_contra h
  exact h1 ((main D hk hn (not_lt.mp h)).2 g hg)

/-- For `n ≡ 2` modulo 4 the rule always fails often. -/
theorem always_fails (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : n % 4 = 2) :
    n + 1 < 8 * (defect D + 1) ^ 2 := by
  by_contra h
  have := (main D hk (Nat.even_iff.mpr (by omega)) (not_lt.mp h)).1
  omega

/-- **Sidon sets / modular Golomb rulers.**  If all nonzero differences of `n + 1` elements are
distinct, `n` even, then the group has exactly `n² + n + 1` elements (and `D` is a perfect
difference set) or the group is larger by at least about `sqrt (n / 8)`. -/
theorem sidon_gap (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n)
    (hS : ∀ g ≠ 0, rep D g ≤ 1) :
    (Fintype.card G = n ^ 2 + n + 1 ∧ ∀ g ≠ 0, rep D g = 1) ∨
      (n ^ 2 + n + 1 ≤ Fintype.card G ∧
        n + 1 < 8 * (Fintype.card G - (n ^ 2 + n + 1) + 1) ^ 2) := by
  have hv := card_group D hk
  have hs : ∑ g, err D g = -(defect D : ℤ) := by
    rw [← abs_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [abs_of_nonpos, neg_neg]
    unfold err
    split_ifs with h
    · exact le_rfl
    · have := hS g h; omega
  rw [hs] at hv
  have hv' : Fintype.card G = n ^ 2 + n + 1 + defect D := by
    have : (Fintype.card G : ℤ) = n ^ 2 + n + 1 + defect D := by linarith
    exact_mod_cast this
  by_cases h0 : ∀ g ≠ 0, rep D g = 1
  · left
    refine ⟨?_, h0⟩
    have : defect D = 0 := by
      refine Finset.sum_eq_zero fun g _ => ?_
      by_cases hg : g = 0
      · simp [err, hg]
      · simp [err, hg, h0 g hg]
    omega
  · right
    push Not at h0
    obtain ⟨g, hg, h1⟩ := h0
    have h2 := gap D hk hn hg (by have := hS g hg; omega)
    refine ⟨by omega, ?_⟩
    have : Fintype.card G - (n ^ 2 + n + 1) = defect D := by omega
    rwa [this]

/-- **Groups of the right order.**  If `|G| = n² + n + 1` with `n` even, then `n + 1` elements
form a perfect difference set or miss `m` differences with `n + 1 < 8 (2m + 1)²`. -/
theorem right_order_gap (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n)
    (hG : Fintype.card G = n ^ 2 + n + 1) :
    (∀ g ≠ 0, rep D g = 1) ∨ n + 1 < 8 * (2 * #{g | rep D g = 0} + 1) ^ 2 := by
  have hv := card_group D hk
  rw [hG] at hv
  have hs : ∑ g, err D g = 0 := by push_cast at hv; linarith
  have hd : defect D = 2 * #{g | rep D g = 0} := by
    have h1 : (defect D : ℤ) = 2 * #{g | rep D g = 0} := by
      rw [← abs_sum, ← sub_zero (∑ g, |err D g|), ← hs, ← Finset.sum_sub_distrib,
        Finset.card_filter]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      unfold err
      by_cases hg : g = 0
      · subst hg; simp [rep_zero, hk]
      · simp only [hg, ite_false]
        by_cases h0 : rep D g = 0
        · simp [h0]
        · have : (0 : ℤ) ≤ (rep D g : ℤ) - 1 := by omega
          simp [h0, abs_of_nonneg this]
    exact_mod_cast h1
  rw [← hd]
  by_cases hm : ∃ g, g ≠ 0 ∧ rep D g = 0
  · obtain ⟨g, hg, h0⟩ := hm
    exact Or.inr (gap D hk hn hg (by omega))
  · left
    push Not at hm
    have : ∀ g ∈ univ, 0 ≤ err D g := fun g _ => by
      unfold err; split_ifs with h
      · exact le_rfl
      · have := hm g h; omega
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg this).mp hs
    intro g hg
    have := h0 g (mem_univ g)
    simp only [err, hg, ite_false] at this
    omega

end PerfectGap
