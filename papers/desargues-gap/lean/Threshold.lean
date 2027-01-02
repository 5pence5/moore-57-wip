import NearIso
import Closed
import DesarguesGap

/-!
# The exact order of the gap in Desargues' theorem
-/

open Finset Classical Configuration Configuration.ProjectivePlane

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

universe u

section
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

lemma card_meet_le {m k : L} (h : m ≠ k) : #{x : P | x ∈ m ∧ x ∈ k} ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  have ha := (mem_filter.1 ha).2
  have hb := (mem_filter.1 hb).2
  exact peq h ha.1 ha.2 hb.1 hb.2

/-- many auxiliary points -/
lemma card_aux (hn : 100 ≤ order P L) {l : L} {p p' q q' r r' : P} (h : Prism l p p' q q' r r') :
    order P L ^ 3 ≤ 2 * #{t : P × P | Aux l p p' q q' r r' t.1 t.2} := by
  set n := order P L with hn'
  let S : Finset P := {C | C ∉ l ∧ C ∉ jn L p p' ∧ C ∉ jn L p q ∧ C ∉ jn L p r ∧ C ∉ jn L q r ∧ C ∉ jn L q q' ∧ C ∉ jn L r r'}
  have cS : n ^ 2 + n + 1 ≤ #S + 7 * (n + 1) := by
    have h1 : (univ : Finset P) ⊆ S ∪ (({l, jn L p p', jn L p q, jn L p r, jn L q r, jn L q q', jn L r r'} : Finset L).biUnion
        fun m => ({x | x ∈ m} : Finset P)) := by
      intro C _
      by_contra hh
      simp only [mem_union, mem_biUnion, mem_insert, mem_singleton, mem_filter, mem_univ, true_and, not_or, not_exists,
        not_and] at hh
      obtain ⟨h1, h2⟩ := hh
      exact h1 (mem_filter.2 ⟨mem_univ _, h2 _ (by simp), h2 _ (by simp), h2 _ (by simp), h2 _ (by simp), h2 _ (by simp),
        h2 _ (by simp), h2 _ (by simp)⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_univ, card_points P L] at h2
    refine h2.trans (Nat.add_le_add_left ?_ _)
    refine (card_biUnion_le_card_mul _ _ (n + 1) fun m _ => (card_on m).le).trans (Nat.mul_le_mul_right _ ?_)
    exact (card_insert_le _ _).trans (Nat.succ_le_succ card_le_six)
  have np : ∀ {q q' : P}, p ≠ q → p' ≠ q' → q ∉ jn L p p' → dr l p q = dr l p' q' → p ∉ jn L p' q' := by
    intro q q' a1 a2 a3 a4 a5
    have b1 := dr_jn h.lp' a2
    have b2 := dr_l h.lp a1
    have b3 : jn L p' q' = jn L p q := leq (nep b2 h.lp) (a4 ▸ b1) a5 (dr_jn h.lp a1) (jl a1)
    have b4 : jn L p p' = jn L p q := jeq h.pp (jl a1) (b3 ▸ jl a2)
    exact a3 (b4 ▸ jr a1)
  have n1 := np h.pq h.pq' h.g1 h.e1
  have n2 := np h.pr h.pr' h.g2 h.e2
  have each : ∀ C ∈ S, n - 4 ≤ #{x | Aux l p p' q q' r r' C x} := by
    intro C hC
    obtain ⟨-, a1, a2, a3, a4, a5, a6, a7⟩ := mem_filter.1 hC
    have hCp : C ≠ p := by rintro rfl; exact a2 (jl h.pp)
    have h1 : ({x | x ∈ jn L C p} : Finset P) ⊆ ({x | Aux l p p' q q' r r' C x} : Finset P) ∪ ({C, p} ∪
        (({x | x ∈ jn L C p ∧ x ∈ l} : Finset P) ∪ (({x | x ∈ jn L C p ∧ x ∈ jn L p' q'} : Finset P) ∪
          ({x | x ∈ jn L C p ∧ x ∈ jn L p' r'} : Finset P)))) := by
      intro x hx
      have hx := (mem_filter.1 hx).2
      by_contra hh
      simp only [mem_union, mem_insert, mem_singleton, mem_filter, mem_univ, true_and, not_or, hx] at hh
      obtain ⟨b1, ⟨b2, b3⟩, b4, b5, b6⟩ := hh
      exact b1 ⟨a1, a2, a3, a4, a5, a6, a7, hx, b4, b2, b3, b5, b6⟩
    have h2 := card_le_card h1
    have e := card_on (P := P) (jn L C p)
    rw [e] at h2
    have u1 := card_union_le ({x | Aux l p p' q q' r r' C x} : Finset P) ({C, p} ∪
        (({x | x ∈ jn L C p ∧ x ∈ l} : Finset P) ∪ (({x | x ∈ jn L C p ∧ x ∈ jn L p' q'} : Finset P) ∪
          ({x | x ∈ jn L C p ∧ x ∈ jn L p' r'} : Finset P))))
    have u2 := card_union_le ({C, p} : Finset P)
        (({x | x ∈ jn L C p ∧ x ∈ l} : Finset P) ∪ (({x | x ∈ jn L C p ∧ x ∈ jn L p' q'} : Finset P) ∪
          ({x | x ∈ jn L C p ∧ x ∈ jn L p' r'} : Finset P)))
    have u3 := card_union_le ({x | x ∈ jn L C p ∧ x ∈ l} : Finset P) (({x | x ∈ jn L C p ∧ x ∈ jn L p' q'} : Finset P) ∪
          ({x | x ∈ jn L C p ∧ x ∈ jn L p' r'} : Finset P))
    have u4 := card_union_le ({x | x ∈ jn L C p ∧ x ∈ jn L p' q'} : Finset P) ({x | x ∈ jn L C p ∧ x ∈ jn L p' r'} : Finset P)
    have v1 : #({C, p} : Finset P) ≤ 2 := card_le_two
    have v2 := card_meet_le (P := P) (nel (jl hCp) a1 : jn L C p ≠ l)
    have v3 := card_meet_le (P := P) (nel (jr hCp) n1 : jn L C p ≠ jn L p' q')
    have v4 := card_meet_le (P := P) (nel (jr hCp) n2 : jn L C p ≠ jn L p' r')
    omega
  have h1 : #S * (n - 4) ≤ #{t : P × P | Aux l p p' q q' r r' t.1 t.2} := by
    rw [← smul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ each).trans ?_
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun t => (t.1, t.2)) (fun t ht => ?_) ?_
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).2⟩)
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl
  have h2 : 9 * n ^ 2 ≤ 10 * #S := by
    have : 100 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
    omega
  have h3 : 9 * n ≤ 10 * (n - 4) := by omega
  have h4 := Nat.mul_le_mul h2 h3
  have e1 : 9 * n ^ 2 * (9 * n) = 81 * n ^ 3 := by ring
  have e2 : 10 * #S * (10 * (n - 4)) = 100 * (#S * (n - 4)) := by ring
  omega

/-- few failures give few bad prisms -/
lemma sum_BP (hn : 100 ≤ order P L) : order P L * ∑ l : L, #(BP (P := P) l) ≤ 16 * #(FS P L) := by
  set n := order P L with hn'
  have h1 : ∑ l : L, ∑ t ∈ BP (P := P) l, #{x : P × P | Aux l t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 x.1 x.2} ≤
      #(BA P L) := by
    rw [sum_congr rfl fun l _ => (card_sigma (BP (P := P) l) _).symm, ← card_sigma]
    refine card_le_card_of_injOn (fun t => (t.1, t.2.1, t.2.2)) (fun t ht => ?_) ?_
    · obtain ⟨-, h2⟩ := mem_sigma.1 (mem_coe.1 ht)
      obtain ⟨h2, h3⟩ := mem_sigma.1 h2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h2, (mem_filter.1 h3).2⟩)
    · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e; rfl
  have h2 : ∑ l : L, #(BP (P := P) l) * n ^ 3 ≤ ∑ l : L, ∑ t ∈ BP (P := P) l,
      2 * #{x : P × P | Aux l t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 x.1 x.2} := by
    refine sum_le_sum fun l _ => ?_
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun t ht => card_aux hn (mem_filter.1 ht).2.1
  simp_rw [← mul_sum] at h2
  rw [← sum_mul] at h2
  have h3 := card_BA_le (P := P) (L := L)
  have h4 : Fintype.card P ≤ 2 * n ^ 2 := by
    rw [card_points P L, ← hn']
    have : 100 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
    omega
  have h5 := Nat.mul_le_mul_left #(FS P L) h4
  refine Nat.le_of_mul_le_mul_right (c := n ^ 2) ?_ (by positivity)
  calc _ = (∑ l : L, #(BP (P := P) l)) * n ^ 3 := by ring
    _ ≤ _ := h2
    _ ≤ 2 * (4 * (#(FS P L) * (2 * n ^ 2))) := by omega
    _ = _ := by ring
end

variable {P : Type u} {L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

/-- **The best axis, centre and point.** -/
lemma choose_axis (hn : 100 ≤ order P L) : ∃ (l : L) (O A₀ : Af (P := P) l), O ≠ A₀ ∧
    order P L ^ 5 * (#{t ∈ BP (P := P) l | t.1 = O.1} + #{t ∈ BP (P := P) l | t.2.2.1 = O.1}) ≤ 33 * #(FS P L) ∧
    order P L ^ 6 * #{t : P × P × P | Fail O.1 l A₀.1 t.1 t.2.1 t.2.2} ≤ 66 * #(FS P L) := by
  set n := order P L with hn'
  let Φ : Finset (Σ l : L, Af (P := P) l) := univ
  have cΦ : n ^ 4 ≤ #Φ := by
    have : #Φ = Fintype.card L * n ^ 2 := by
      rw [card_univ, Fintype.card_sigma, sum_congr rfl fun l _ => card_Af l, sum_const, smul_eq_mul, card_univ]
    rw [this, card_lines P L, ← hn']
    calc n ^ 4 = n ^ 2 * n ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  let c₁ : (Σ l : L, Af (P := P) l) → ℕ := fun x => #{t ∈ BP (P := P) x.1 | t.1 = x.2.1}
  let c₂ : (Σ l : L, Af (P := P) l) → ℕ := fun x => #{t ∈ BP (P := P) x.1 | t.2.2.1 = x.2.1}
  let ff : (Σ l : L, Af (P := P) l) → ℕ := fun x => #{t : P × P × P × P | Fail x.2.1 x.1 t.1 t.2.1 t.2.2.1 t.2.2.2}
  have s1 : ∑ x ∈ Φ, c₁ x ≤ ∑ l : L, #(BP (P := P) l) := by
    rw [← card_sigma, ← card_sigma]
    refine card_le_card_of_injOn (fun t => ⟨t.1.1, t.2⟩) (fun t ht => ?_) ?_
    · exact mem_coe.2 (mem_sigma.2 ⟨mem_univ _, (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).1⟩)
    · rintro ⟨⟨l, O⟩, t⟩ ht ⟨⟨l', O'⟩, t'⟩ ht' e
      have h1 := (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).2
      have h2 := (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht')).2).2
      obtain ⟨rfl, e2⟩ := Sigma.mk.inj e
      obtain rfl := eq_of_heq e2
      obtain rfl : O = O' := Subtype.ext (h1.symm.trans h2)
      rfl
  have s2 : ∑ x ∈ Φ, c₂ x ≤ ∑ l : L, #(BP (P := P) l) := by
    rw [← card_sigma, ← card_sigma]
    refine card_le_card_of_injOn (fun t => ⟨t.1.1, t.2⟩) (fun t ht => ?_) ?_
    · exact mem_coe.2 (mem_sigma.2 ⟨mem_univ _, (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).1⟩)
    · rintro ⟨⟨l, O⟩, t⟩ ht ⟨⟨l', O'⟩, t'⟩ ht' e
      have h1 := (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).2
      have h2 := (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht')).2).2
      obtain ⟨rfl, e2⟩ := Sigma.mk.inj e
      obtain rfl := eq_of_heq e2
      obtain rfl : O = O' := Subtype.ext (h1.symm.trans h2)
      rfl
  have s3 : ∑ x ∈ Φ, ff x ≤ #(FS P L) := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun t => ((t.1.2.1, t.1.1), t.2)) (fun t ht => ?_) ?_
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).2⟩)
    · rintro ⟨⟨l, O⟩, t⟩ ht ⟨⟨l', O'⟩, t'⟩ ht' e
      obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e1
      simp only at e1 e2
      subst e2
      obtain rfl : O = O' := Subtype.ext e1
      rfl
  have s0 := sum_BP (P := P) hn
  rw [← hn'] at s0
  obtain ⟨⟨l, O⟩, -, h1⟩ := ex_avg (s := Φ) (by rw [← card_pos]; exact lt_of_lt_of_le (by positivity) cΦ)
    (fun x => n * (c₁ x + c₂ x) + ff x) (B := 33 * #(FS P L)) (by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib]
      have := Nat.mul_le_mul_left n (Nat.add_le_add s1 s2)
      rw [mul_add n (∑ l : L, #(BP (P := P) l))] at this
      omega)
  have h2 := (Nat.mul_le_mul_left (n * (c₁ ⟨l, O⟩ + c₂ ⟨l, O⟩) + ff ⟨l, O⟩) cΦ).trans h1
  have cA : Fintype.card (Af (P := P) l) = n ^ 2 := card_Af l
  have n2 : 100 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
  have cE : #(univ.erase O) = n ^ 2 - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, cA]
  obtain ⟨A₀, hA, h3⟩ := ex_avg (s := univ.erase O) (by rw [← card_pos, cE]; omega)
    (fun A₀ : Af (P := P) l => #{t : P × P × P | Fail O.1 l A₀.1 t.1 t.2.1 t.2.2}) (B := ff ⟨l, O⟩) (by
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun t => (t.1.1, t.2)) (fun t ht => ?_) ?_
      · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).2⟩)
      · rintro ⟨A, t⟩ _ ⟨A', t'⟩ _ e
        obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        obtain rfl : A = A' := Subtype.ext e1
        rfl)
  refine ⟨l, O, A₀, (mem_erase.1 hA).1.symm, ?_, ?_⟩
  · refine le_trans ?_ h2
    calc _ = n * (c₁ ⟨l, O⟩ + c₂ ⟨l, O⟩) * n ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · rw [cE] at h3
    set g := #{t : P × P × P | Fail O.1 l A₀.1 t.1 t.2.1 t.2.2}
    have h4 : n ^ 2 * g ≤ 2 * ff ⟨l, O⟩ := by
      calc _ ≤ (2 * (n ^ 2 - 1)) * g := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (g * (n ^ 2 - 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h3
    calc n ^ 6 * g = n ^ 4 * (n ^ 2 * g) := by ring
      _ ≤ n ^ 4 * (2 * ff ⟨l, O⟩) := Nat.mul_le_mul_left _ h4
      _ = 2 * (ff ⟨l, O⟩ * n ^ 4) := by ring
      _ ≤ 2 * (33 * #(FS P L)) := Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_right _ (by omega)) h2)
      _ = _ := by ring

/-- **A plane of large order in which few configurations fail is the plane over a field.** -/
theorem plane_over_field (hn : 10 ^ 33 ≤ order P L) (hh : 10 ^ 35 * #(FS P L) ^ 2 ≤ order P L ^ 21) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (e : P ≃ PK K) (f : L ≃ PK K),
      ∀ (x : P) (m : L), x ∈ m ↔ IK K (e x) (f m) := by
  set n := order P L with hn'
  obtain ⟨l, O, A₀, hA, h1, h2⟩ := choose_axis (P := P) (L := L) (by omega)
  rw [← hn'] at h1 h2
  set F := #(FS P L) with hF
  set q := 66 * F / n ^ 9 with hq
  have p9 : 0 < n ^ 9 := by positivity
  have q1 : 66 * F ≤ n ^ 9 * (q + 1) := by
    have := Nat.lt_div_mul_add (a := 66 * F) p9
    rw [← hq] at this
    have e : n ^ 9 * (q + 1) = q * n ^ 9 + n ^ 9 := by ring
    omega
  have q2 : q * n ^ 9 ≤ 66 * F := Nat.div_mul_le_self _ _
  have hW := card_WW O.2
  exact near_iso hA (w := 7 * n + q) (by
      refine hW.trans ?_
      rw [← hn']
      have h3 : #{t ∈ BP (P := P) l | t.1 = O.1} + #{t ∈ BP (P := P) l | t.2.2.1 = O.1} ≤ n ^ 4 * (q + 1) := by
        refine Nat.le_of_mul_le_mul_left (c := n ^ 5) ?_ (by positivity)
        calc _ ≤ _ := h1
          _ ≤ n ^ 9 * (q + 1) := by omega
          _ = _ := by ring
      have e1 : 5 * ((n + 1) * n ^ 4) = 5 * (n * n ^ 4) + 5 * n ^ 4 := by ring
      have e2 : (7 * n + q) * n ^ 4 = 7 * (n * n ^ 4) + n ^ 4 * q := by ring
      have e3 : n ^ 4 * (q + 1) = n ^ 4 * q + n ^ 4 := by ring
      have e4 : 6 * n ^ 4 ≤ n * n ^ 4 := Nat.mul_le_mul_right _ (by omega)
      omega) (by
      rw [← hn']
      refine Nat.le_of_mul_le_mul_left (c := n ^ 6) ?_ (by positivity)
      calc _ ≤ _ := h2
        _ ≤ _ := q1
        _ = n ^ 6 * ((q + 1) * n ^ 3) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) (by
      rw [← hn']; exact le_trans (by omega : n ≤ 7 * n) (Nat.le_add_right _ _)) (by
      rw [← hn']
      have h3 : 10 ^ 31 * (2 * q ^ 2) ≤ n ^ 3 := by
        refine Nat.le_of_mul_le_mul_left (c := n ^ 18) ?_ (by positivity)
        have h4 := Nat.pow_le_pow_left q2 2
        have e1 : (q * n ^ 9) ^ 2 = n ^ 18 * q ^ 2 := by ring
        have e2 : (66 * F) ^ 2 = 4356 * F ^ 2 := by ring
        have e3 : n ^ 18 * (10 ^ 31 * (2 * q ^ 2)) = 2 * 10 ^ 31 * (n ^ 18 * q ^ 2) := by ring
        have e4 : n ^ 18 * n ^ 3 = n ^ 21 := by ring
        rw [e3, e4]; omega
      have h4 : 10 ^ 33 * n ^ 2 ≤ n ^ 3 := by
        calc _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
          _ = _ := by ring
      have h5 : (7 * n + q) ^ 2 ≤ 98 * n ^ 2 + 2 * q ^ 2 := by
        zify
        nlinarith [sq_nonneg ((7 * n : ℤ) - q)]
      omega)

/-- **The gap has order `1 / √n`.** In a plane of large order `n` in which some Desargues configuration fails to
close, more than `n ^ (21/2) / 10 ^ 18` of the about `n ^ 11` configurations fail. -/
theorem threshold_large (hn : 10 ^ 33 ≤ order P L) (h : ∃ (C : P) (l : L) (A A' X Y : P), Fail C l A A' X Y) :
    order P L ^ 21 < 10 ^ 35 * #(FS P L) ^ 2 := by
  by_contra hh
  obtain ⟨K, iK, fK, e, f, hef⟩ := plane_over_field hn (not_lt.1 hh)
  obtain ⟨C, l', A, A', X, Y, hf⟩ := h
  exact not_fail_iso e f hef hf

/-- **The gap in Desargues' theorem, for every order.** In a finite projective plane of order `n` either every
Desargues configuration with centre off the axis closes, or the number `F` of those that fail satisfies
`n ^ 21 ≤ 10 ^ 105 * F ^ 2`: their share of the about `n ^ 11` configurations is at least a constant divided by `√n`. -/
theorem desargues_threshold (h : ∃ (C : P) (l : L) (A A' X Y : P), Fail C l A A' X Y) :
    order P L ^ 21 ≤ 10 ^ 105 *
      #{t : (P × L) × P × P × P × P | Fail t.1.1 t.1.2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2} ^ 2 := by
  change _ ≤ 10 ^ 105 * #(FS P L) ^ 2
  by_cases hn : 10 ^ 33 ≤ order P L
  · refine (threshold_large hn h).le.trans (Nat.mul_le_mul_right _ ?_)
    exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  · have h1 := desargues_gap h
    change _ ≤ 8 * #(FS P L) at h1
    have n2 : 2 ≤ order P L := one_lt_order P L
    set n := order P L with hn'
    set F := #(FS P L)
    have h2 : n ^ 9 ≤ 512 * F := by
      have a1 : n ^ 6 ≤ 64 * (n - 1) ^ 6 := by
        calc n ^ 6 ≤ (2 * (n - 1)) ^ 6 := Nat.pow_le_pow_left (by omega) 6
          _ = _ := by ring
      calc n ^ 9 = n ^ 2 * n ^ 6 * n := by ring
        _ ≤ n ^ 2 * (64 * (n - 1) ^ 6) * (n + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ a1) (by omega)
        _ = 64 * (n ^ 2 * (n - 1) ^ 6 * (n + 1)) := by ring
        _ ≤ _ := by omega
    have h3 := Nat.pow_le_pow_left h2 2
    have h4 : n ^ 3 ≤ (10 ^ 33) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc n ^ 21 = n ^ 3 * (n ^ 9) ^ 2 := by ring
      _ ≤ (10 ^ 33) ^ 3 * (512 * F) ^ 2 := Nat.mul_le_mul h4 h3
      _ = ((10 ^ 33) ^ 3 * 512 ^ 2) * F ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

end

end DesarguesGap
