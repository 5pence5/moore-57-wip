import OrderTwo.Coprime
/-! # Which groups: the last step, from two known theorems

`OddOrderTheorem` (Feit and Thompson) and `SolvableSplit` (the solvable case of the theorem of
Gruenberg and Kegel) are used as named hypotheses. They are not proved here. -/
namespace OrderTwo.Prime
open Finset
open scoped Pointwise
set_option linter.unusedSectionVars false

universe u

/-- `G = N H` is a Frobenius group with kernel `N` and complement `H`. -/
structure IsFrobenius {G : Type u} [Group G] (N H : Subgroup G) : Prop where
  normal : N.Normal
  kernel : N ≠ ⊥
  compl : H ≠ ⊥
  split : N.IsComplement' H
  free : ∀ h ∈ H, h ≠ 1 → ∀ x ∈ N, h * x = x * h → x = 1

/-- `G = A B C` is a 2-Frobenius group: `A` and `A B` are normal, `C` normalises `B`, and `A B` and
`B C` are Frobenius groups with kernels `A` and `B`. -/
structure IsTwoFrobenius {G : Type u} [Group G] (A B C : Subgroup G) : Prop where
  normalA : A.Normal
  normalAB : (A ⊔ B).Normal
  neA : A ≠ ⊥
  neB : B ≠ ⊥
  neC : C ≠ ⊥
  disj : Disjoint A B
  split : (A ⊔ B).IsComplement' C
  norm : ∀ c ∈ C, ∀ b ∈ B, c * b * c⁻¹ ∈ B
  freeA : ∀ b ∈ B, b ≠ 1 → ∀ x ∈ A, b * x = x * b → x = 1
  freeB : ∀ c ∈ C, c ≠ 1 → ∀ b ∈ B, c * b = b * c → b = 1

/-- all primes dividing `n` lie in `π` -/
def PrimesIn (π : Set ℕ) (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ∈ π

/-- Feit and Thompson: finite groups of odd order are solvable. -/
def OddOrderTheorem : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G

/-- The solvable case of the theorem of Gruenberg and Kegel. Let `G` be finite and solvable, and let
the primes dividing `|G|` be split into two nonempty sets `π`, `πᶜ` so that no element has order
divisible by primes from both. Then, after exchanging `π` and `πᶜ` if necessary, `G` is a Frobenius
group whose kernel has its primes in `π` and complement in `πᶜ`, or a 2-Frobenius group `A B C` with
the primes of `|A|`, `|C|` in `π` and those of `|B|` in `πᶜ`. -/
def SolvableSplit : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], Group.IsSolvable G → ∀ π : Set ℕ,
    (∀ g : G, PrimesIn π (orderOf g) ∨ PrimesIn πᶜ (orderOf g)) →
    (∃ p ∈ π, p.Prime ∧ p ∣ Nat.card G) → (∃ p ∈ πᶜ, p.Prime ∧ p ∣ Nat.card G) →
    ∃ ρ : Set ℕ, (ρ = π ∨ ρ = πᶜ) ∧
      ((∃ N H : Subgroup G, IsFrobenius N H ∧ PrimesIn ρ (Nat.card N) ∧ PrimesIn ρᶜ (Nat.card H)) ∨
        ∃ A B C : Subgroup G, IsTwoFrobenius A B C ∧ PrimesIn ρ (Nat.card A) ∧
          PrimesIn ρᶜ (Nat.card B) ∧ PrimesIn ρ (Nat.card C))

section count
variable {K : Type u} [Group K] [Fintype K]

/-- An element of `L` outside the normal subgroup `N` has order divisible by a prime dividing
`|L| / |N|`. -/
theorem exists_prime_of_notMem {N L : Subgroup K} [N.Normal] {q : ℕ} (hNL : N ≤ L)
    (hq : Nat.card L = Nat.card N * q) {g : K} (hL : g ∈ L) (hN : g ∉ N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ orderOf g ∧ p ∣ q := by
  let x : K ⧸ N := QuotientGroup.mk g
  have hx : orderOf x ≠ 1 := fun h => hN ((QuotientGroup.eq_one_iff g).1 (orderOf_eq_one_iff.1 h))
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx
  refine ⟨p, hp, hpx.trans (orderOf_map_dvd (QuotientGroup.mk' N) g), hpx.trans ?_⟩
  have h1 : x ∈ L.map (QuotientGroup.mk' N) := ⟨g, hL, rfl⟩
  have h2 : orderOf x ∣ Nat.card (L.map (QuotientGroup.mk' N)) := Subgroup.orderOf_dvd_natCard _ h1
  have h3 : Nat.card (L.map (QuotientGroup.mk' N)) * Nat.card N = Nat.card L := by
    have h4 := Subgroup.card_mul_index (N.subgroupOf L)
    have h5 : (N.subgroupOf L).index = Nat.card (L.map (QuotientGroup.mk' N)) := by
      rw [← MonoidHom.domRestrict_range, ← Subgroup.index_ker]
      congr 1
      ext y
      simp [Subgroup.mem_subgroupOf]
    rw [h5, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNL).toEquiv] at h4
    rw [mul_comm]; exact h4
  have h6 : Nat.card (L.map (QuotientGroup.mk' N)) = q := by
    have : 0 < Nat.card N := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left this (by rw [← hq, ← h3, mul_comm])
  rwa [h6] at h2

theorem PrimesIn.of_mem {π : Set ℕ} {N : Subgroup K} (h : PrimesIn π (Nat.card N)) {g : K}
    (hg : g ∈ N) : PrimesIn π (orderOf g) := fun p hp hd =>
  h p hp (hd.trans (Subgroup.orderOf_dvd_natCard N hg))

theorem PrimesIn.not_compl {π : Set ℕ} {g : K} (hg : g ≠ 1) (h : PrimesIn π (orderOf g)) :
    ¬ PrimesIn πᶜ (orderOf g) := fun h' => by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd fun e => hg (orderOf_eq_one_iff.1 e)
  exact h' p hp hd (h p hp hd)

open Classical in
/-- number of nonidentity elements whose order has all its primes in `π` -/
noncomputable def cnt (K : Type u) [Group K] [Fintype K] (π : Set ℕ) : ℕ :=
  #{g : K | g ≠ 1 ∧ PrimesIn π (orderOf g)}

/-- In the Frobenius case the elements of the kernel are those of the first kind. -/
theorem cnt_frobenius {ρ : Set ℕ} {N H : Subgroup K} (h : IsFrobenius N H)
    (hN : PrimesIn ρ (Nat.card N)) (hH : PrimesIn ρᶜ (Nat.card H)) :
    cnt K ρ + 1 = Nat.card N := by
  classical
  have := h.normal
  have e : univ.filter (fun g : K => g ∈ N) =
      insert 1 (univ.filter fun g : K => g ≠ 1 ∧ PrimesIn ρ (orderOf g)) := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro hg
      by_cases h1 : g = 1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, hN.of_mem hg⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact N.one_mem
      · by_contra hg
        obtain ⟨p, hp, hd, hq⟩ := exists_prime_of_notMem (L := ⊤) (q := Nat.card H) le_top
          (by rw [Subgroup.card_top]; exact h.split.card_mul_card.symm) (Subgroup.mem_top g) hg
        exact hH p hp hq (h2 p hp hd)
  rw [cnt, ← card_insert_of_notMem (a := (1 : K)) (by simp), ← e, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- In the 2-Frobenius case the elements of the second kind are those of `A B` outside `A`. -/
theorem cnt_twoFrobenius {ρ : Set ℕ} (hρ : ∀ g : K, PrimesIn ρ (orderOf g) ∨ PrimesIn ρᶜ (orderOf g))
    {A B C : Subgroup K} (h : IsTwoFrobenius A B C)
    (hA : PrimesIn ρ (Nat.card A)) (hB : PrimesIn ρᶜ (Nat.card B)) (hC : PrimesIn ρ (Nat.card C)) :
    cnt K ρᶜ + Nat.card A = Nat.card A * Nat.card B := by
  classical
  have := h.normalA
  have := h.normalAB
  have hAB : Nat.card (A ⊔ B : Subgroup K) = Nat.card A * Nat.card B := by
    have h1 : ((A ⊔ B : Subgroup K) : Set K) = (A : Set K) * (B : Set K) := Subgroup.normal_mul A B
    have h2 : Nat.card ((A : Set K) * (B : Set K) : Set K) = Nat.card A * Nat.card B := by
      rw [← Nat.card_prod]
      exact (Nat.card_congr (Equiv.ofBijective
        (fun q : A × B => (⟨q.1 * q.2, Set.mul_mem_mul q.1.2 q.2.2⟩ : ((A : Set K) * (B : Set K) : Set K)))
        ⟨fun q q' e => Subgroup.mul_injective_of_disjoint h.disj (congrArg Subtype.val e), by
          rintro ⟨_, a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩)).symm
    rw [← h2, ← h1]; rfl
  have e : univ.filter (fun g : K => g ∈ A ⊔ B) =
      (univ.filter fun g : K => g ≠ 1 ∧ PrimesIn ρᶜ (orderOf g)) ∪ univ.filter fun g : K => g ∈ A := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro hg
      by_cases h1 : g ∈ A
      · exact Or.inr h1
      · obtain ⟨p, hp, hd, hq⟩ := exists_prime_of_notMem le_sup_left hAB hg h1
        refine Or.inl ⟨fun e => h1 (e ▸ A.one_mem), (hρ g).resolve_left fun h2 => ?_⟩
        exact hB p hp hq (h2 p hp hd)
    · rintro (⟨h1, h2⟩ | h1)
      · by_contra hg
        obtain ⟨p, hp, hd, hq⟩ := exists_prime_of_notMem (L := ⊤) (q := Nat.card C) le_top
          (by rw [Subgroup.card_top]; exact h.split.card_mul_card.symm) (Subgroup.mem_top g) hg
        exact h2 p hp hd (hC p hp hq)
      · exact (le_sup_left : A ≤ A ⊔ B) h1
  have hd : Disjoint (univ.filter fun g : K => g ≠ 1 ∧ PrimesIn ρᶜ (orderOf g))
      (univ.filter fun g : K => g ∈ A) := by
    rw [Finset.disjoint_left]
    intro g hg hg'
    simp only [mem_filter, mem_univ, true_and] at hg hg'
    exact (hA.of_mem hg').not_compl hg.1 hg.2
  have c := congrArg Finset.card e
  rw [card_union_of_disjoint hd] at c
  have c1 : #(univ.filter fun g : K => g ∈ A ⊔ B) = Nat.card (A ⊔ B : Subgroup K) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have c2 : #(univ.filter fun g : K => g ∈ A) = Nat.card A := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [cnt, ← hAB, ← c1, c, c2]

end count

/-- Both kinds of primes occur. -/
theorem exists_kind {n k m : ℕ} {r t : ℤ} (hpar : (n : ℤ) * m = (k - t) * (k - r))
    (hpr : r * t = (m : ℤ) - k) (hc : ∀ p : ℕ, p.Prime → p ∣ n → ¬ (p : ℤ) ∣ r - t)
    (hm : 0 < m) (hmk : m < k) (hn : k + 1 < n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ℤ) ∣ k - t := by
  by_contra hno
  push Not at hno
  have hcop : IsCoprime (n : ℤ) (k - t) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    have h1 := Int.natCast_dvd_natCast.2 hd
    exact hno p hp (Int.natCast_dvd_natCast.1 (h1.trans (Int.gcd_dvd_left _ _)))
      (h1.trans (Int.gcd_dvd_right _ _))
  obtain ⟨j, hj⟩ := hcop.dvd_of_dvd_mul_left (Dvd.intro _ hpar)
  have hn0 : (0 : ℤ) < n := by omega
  have hmj : (m : ℤ) = (k - t) * j := by
    apply mul_left_cancel₀ hn0.ne'
    rw [hpar, hj]; ring
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hmk' : (m : ℤ) < k := by exact_mod_cast hmk
  have hn' : (k : ℤ) + 1 < n := by exact_mod_cast hn
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have h1 : (0 : ℤ) < k - t := by linarith
    have hj0 : 0 < j := by
      by_contra h
      push Not at h
      nlinarith
    nlinarith
  · subst ht; simp at hpr; omega
  · have hr : r < 0 := by
      by_contra h
      push Not at h
      nlinarith
    have hj0 : 0 < j := by
      by_contra h
      push Not at h
      nlinarith
    have h2 : r ≤ -2 := by nlinarith
    have h3 : 2 * t ≤ k - m := by nlinarith
    have h4 : (k : ℤ) - t ≤ (k - t) * j := le_mul_of_one_le_right (by linarith) hj0
    linarith

open Classical in
/-- **The group is a Frobenius or a 2-Frobenius group, and the multiplicities are read off from it.**
Let `D` be a regular partial difference set in `K`, `0 < m < k`, `k + 1 < |K|`, with integer
eigenvalues `r`, `t` of multiplicities `f`, `f'`, and let no prime divisor of `|K|` divide `r - t`.
Assuming the two known theorems named in the hypotheses, `K` is a Frobenius group and one
multiplicity is `|N| - 1` for its kernel `N`, or `K` is a 2-Frobenius group `A B C` and one
multiplicity is `|A| (|B| - 1)`. -/
theorem group_type (FT : OddOrderTheorem.{u}) (GK : SolvableSplit.{u}) {K : Type u} [Group K]
    [Fintype K] {D : Finset K} {k l m : ℕ} (hD : IsPDS D k l m) {r t : ℤ}
    (hs : r + t = (l : ℤ) - m) (hpr : r * t = (m : ℤ) - k) (hrt : r ≠ t)
    (hc : ∀ p : ℕ, p.Prime → p ∣ Fintype.card K → ¬ (p : ℤ) ∣ r - t)
    (hm : 0 < m) (hmk : m < k) (hn : k + 1 < Fintype.card K) {f f' : ℕ}
    (hf : f + f' + 1 = Fintype.card K) (hf' : (k : ℤ) + f * r + f' * t = 0) :
    (∃ N H : Subgroup K, IsFrobenius N H ∧ (f + 1 = Nat.card N ∨ f' + 1 = Nat.card N)) ∨
    ∃ A B C : Subgroup K, IsTwoFrobenius A B C ∧
      (f + Nat.card A = Nat.card A * Nat.card B ∨ f' + Nat.card A = Nat.card A * Nat.card B) := by
  have hpar := srg_param hD.srg Fintype.card_pos hs hpr
  have hodd := coprime_odd hD hs hc hm hmk hn
  let π : Set ℕ := {p | (p : ℤ) ∣ k - r}
  have kr : ∀ g : K, Kind k r g ↔ PrimesIn π (orderOf g) := fun g => Iff.rfl
  have kt : ∀ g : K, Kind k t g ↔ PrimesIn πᶜ (orderOf g) := fun g => by
    refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hd => ?_
    have hpn := hd.trans (orderOf_dvd_card (x := g))
    have h1 := hc p hp hpn
    have h2 : (p : ℤ) ∣ (k - t) * (k - r) := by
      rw [← hpar]; exact (Int.natCast_dvd_natCast.2 hpn).mul_right _
    change _ ↔ ¬ (p : ℤ) ∣ k - r
    constructor
    · intro h3 h4
      have := dvd_sub h3 h4
      exact h1 (by rwa [show (k : ℤ) - t - (k - r) = r - t by ring] at this)
    · exact ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h2).resolve_right
  have hsplit : ∀ g : K, PrimesIn π (orderOf g) ∨ PrimesIn πᶜ (orderOf g) := fun g => by
    by_cases hg : g = 1
    · subst hg
      left; intro p hp hd
      rw [orderOf_one] at hd
      exact absurd (Nat.dvd_one.1 hd) hp.one_lt.ne'
    · rcases no_mixed hD hs hpr hrt hc hg with h | h
      · exact Or.inl h.1
      · exact Or.inr ((kt g).1 h.1)
  have hn1 : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
  have e1 : ∃ p ∈ π, p.Prime ∧ p ∣ Nat.card K := by
    obtain ⟨p, hp, h1, h2⟩ := exists_kind (r := t) (t := r) (by rw [hpar]; ring) (by rw [← hpr]; ring)
      (fun p hp hd h => hc p hp hd (by rw [← neg_sub, dvd_neg]; exact h)) hm hmk hn
    exact ⟨p, h2, hp, hn1 ▸ h1⟩
  have e2 : ∃ p ∈ πᶜ, p.Prime ∧ p ∣ Nat.card K := by
    obtain ⟨p, hp, h1, h2⟩ := exists_kind hpar hpr hc hm hmk hn
    refine ⟨p, fun h3 => hc p hp h1 ?_, hp, hn1 ▸ h1⟩
    have := dvd_sub h2 h3
    rwa [show (k : ℤ) - t - (k - r) = r - t by ring] at this
  obtain ⟨m1, m2⟩ := multiplicities hD hs hpr hrt hc
  have c1 : #{g : K | g ≠ 1 ∧ Kind k r g} = cnt K π := by
    unfold cnt; congr 1
  have c2 : #{g : K | g ≠ 1 ∧ Kind k t g} = cnt K πᶜ := by
    unfold cnt; congr 1; ext g; simp only [mem_filter, kt]
  rw [c1, c2] at m1 m2
  have hfc : f = cnt K π ∧ f' = cnt K πᶜ := by
    have h1 : (f : ℤ) + f' = cnt K π + cnt K πᶜ := by exact_mod_cast (by omega : f + f' = _)
    have h2 : ((f : ℤ) - cnt K π) * (r - t) = 0 := by linear_combination hf' - m2 - t * h1
    have h3 := (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hrt)
    omega
  obtain ⟨ρ, hρ, h⟩ := GK K (FT K (hn1 ▸ hodd)) π hsplit e1 e2
  have hρs : ∀ g : K, PrimesIn ρ (orderOf g) ∨ PrimesIn ρᶜ (orderOf g) := by
    rcases hρ with rfl | rfl
    · exact hsplit
    · intro g; rw [compl_compl]; exact (hsplit g).symm
  rcases h with ⟨N, H, h1, h2, h3⟩ | ⟨A, B, C, h1, h2, h3, h4⟩
  · refine Or.inl ⟨N, H, h1, ?_⟩
    have := cnt_frobenius h1 h2 h3
    rcases hρ with rfl | rfl
    · left; rw [hfc.1, this]
    · right; rw [hfc.2, this]
  · refine Or.inr ⟨A, B, C, h1, ?_⟩
    have := cnt_twoFrobenius hρs h1 h2 h3 h4
    rcases hρ with rfl | rfl
    · right; rw [hfc.2, this]
    · left; rw [compl_compl] at this; rw [hfc.1, this]

end OrderTwo.Prime
