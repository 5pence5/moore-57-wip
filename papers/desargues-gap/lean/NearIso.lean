import Embed
import Close

/-!
# A plane with few failures at one axis is the plane over a field
-/

open Finset Classical Configuration Configuration.ProjectivePlane

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

universe u

lemma card_pairs {α β : Type*} [Fintype α] [Fintype β] {M : α → β → Prop} (hM : PM M) :
    #(UU M) + #({p : α × β | M p.1 p.2} : Finset _) = Fintype.card α := by
  have h1 : #(({p : α × β | M p.1 p.2} : Finset (α × β)).image Prod.fst) = #({p : α × β | M p.1 p.2} : Finset _) :=
    card_image_of_injOn fun p hp q hq e =>
      Prod.ext e (hM.r (mem_filter.1 hp).2 (e ▸ (mem_filter.1 hq).2))
  have h2 : UU M = (({p : α × β | M p.1 p.2} : Finset (α × β)).image Prod.fst)ᶜ := by
    ext x
    rw [mem_UU, mem_compl, mem_image]
    constructor
    · rintro h ⟨p, hp, rfl⟩; exact h _ (mem_filter.1 hp).2
    · intro h q hq; exact h ⟨(x, q), mem_filter.2 ⟨mem_univ _, hq⟩, rfl⟩
  rw [h2, ← h1, add_comm]; exact card_add_card_compl _

lemma card_UU_flip {α β : Type*} [Fintype α] [Fintype β] {M : α → β → Prop} (hM : PM M) :
    #(UU (flip M)) + Fintype.card α = Fintype.card β + #(UU M) := by
  have h1 := card_pairs hM
  have h2 := card_pairs hM.flip
  have h3 : #({p : β × α | flip M p.1 p.2} : Finset _) = #({p : α × β | M p.1 p.2} : Finset _) :=
    card_bij (fun p _ => (p.2, p.1)) (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩)
      (fun p _ q _ e => by obtain ⟨a, b⟩ := Prod.mk.inj e; exact Prod.ext b a)
      fun p hp => ⟨(p.2, p.1), mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩, rfl⟩
  omega

variable {P : Type u} {L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

set_option maxHeartbeats 1000000 in
/-- **Few failures at one axis and centre: the plane is the plane over a field.** -/
theorem near_iso {l : L} {O A₀ : Af (P := P) l} (hA : O ≠ A₀) {w : ℕ}
    (hW : NearProjective.WW (fun x y z : Af (P := P) l => RR l O.1 x.1 y.1 z.1) ≤ w * order P L ^ 4)
    (hf : #{t : P × P × P | Fail O.1 l A₀.1 t.1 t.2.1 t.2.2} ≤ w * order P L ^ 3)
    (hnw : order P L ≤ w) (hw : 10 ^ 30 * w ^ 2 ≤ order P L ^ 3) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (e : P ≃ PK K) (f : L ≃ PK K),
      ∀ (x : P) (m : L), x ∈ m ↔ IK K (e x) (f m) := by
  set n := order P L with hn
  have n2 : 2 ≤ n := one_lt_order P L
  have hw2 : 10 ^ 30 * w ≤ n ^ 2 := by
    refine Nat.le_of_mul_le_mul_right (c := n) ?_ (by omega)
    calc 10 ^ 30 * w * n ≤ 10 ^ 30 * w * w := Nat.mul_le_mul_left _ hnw
      _ = 10 ^ 30 * w ^ 2 := by ring
      _ ≤ _ := hw
      _ = _ := by ring
  have hnb : 10 ^ 30 ≤ n := by
    refine Nat.le_of_mul_le_mul_right (c := n) ?_ (by omega)
    calc 10 ^ 30 * n ≤ 10 ^ 30 * w := Nat.mul_le_mul_left _ hnw
      _ ≤ _ := hw2
      _ = _ := by ring
  have cA : Fintype.card (Af (P := P) l) = n ^ 2 := card_Af l
  obtain ⟨Q, iQ, fQ, φ, U, hU, hO, hφ, cU, ⟨k, ck, ck'⟩, N, cN, hN⟩ := NearProjective.partial_group (padd O.2) (by
    rw [cA]
    calc _ ≤ 100000 * (w * n ^ 4) := Nat.mul_le_mul_left _ hW
      _ = 100000 * w * n ^ 4 := by ring
      _ ≤ n ^ 2 * n ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring)
  rw [cA] at cU ck ck' cN
  have p4 : 0 < n ^ 4 := by positivity
  have p2 : 0 < n ^ 2 := by positivity
  have cU : #Uᶜ ≤ 400 * w := by
    refine Nat.le_of_mul_le_mul_left (c := n ^ 4) ?_ p4
    calc _ = (n ^ 2) ^ 2 * #Uᶜ := by ring
      _ ≤ _ := by convert cU
      _ ≤ 400 * (w * n ^ 4) := Nat.mul_le_mul_left _ hW
      _ = _ := by ring
  have ck' : k ≤ 5 * w := by
    refine Nat.le_of_mul_le_mul_left (c := n ^ 4) ?_ p4
    calc _ = (n ^ 2) ^ 2 * k := by ring
      _ ≤ _ := ck'
      _ ≤ 5 * (w * n ^ 4) := Nat.mul_le_mul_left _ hW
      _ = _ := by ring
  have cN : #N ≤ 402 * (w * n ^ 2) := by
    refine Nat.le_of_mul_le_mul_left (c := n ^ 2) ?_ p2
    calc _ ≤ _ := cN
      _ ≤ 402 * (w * n ^ 4) := Nat.mul_le_mul_left _ hW
      _ = _ := by ring
  have H := affine (O := O) hU
  have e1 : n ^ 2 * n ≤ n ^ 2 * w := Nat.mul_le_mul_left _ hnw
  have e1' : n ^ 2 ≤ n ^ 2 * n := Nat.le_mul_of_pos_right _ (by omega)
  have e1'' : n + 1 ≤ n ^ 2 := by nlinarith
  have hB : ∑ D, #{p ∈ Bd l O φ U | Sd l D O p.1} ≤ 1604 * w * n ^ 2 := by
    refine (card_Bd hφ hO hN).trans ?_
    rw [← hn]
    have h1 : (n + 1) * #Uᶜ ≤ n ^ 2 * (400 * w) := Nat.mul_le_mul e1'' cU
    have h2 : #Uᶜ * n ^ 2 ≤ 400 * w * n ^ 2 := Nat.mul_le_mul_right _ cU
    have h3 : (n + 1) * n ^ 2 = n ^ 2 * n + n ^ 2 := by ring
    have h4 : n ^ 2 * (400 * w) = 400 * (n ^ 2 * w) := by ring
    have h5 : 400 * w * n ^ 2 = 400 * (n ^ 2 * w) := by ring
    have h6 : 402 * (w * n ^ 2) = 402 * (n ^ 2 * w) := by ring
    have h7 : 1604 * w * n ^ 2 = 1604 * (n ^ 2 * w) := by ring
    omega
  have hA' : O.1 ≠ A₀.1 := fun e => hA (Subtype.ext e)
  let D₀ : Di (P := P) l := ⟨_, dr_l O.2 hA'⟩
  have T := scaling (D := D₀) hA (Sd.of_dr hA rfl) (w := 1604 * w) hf (by
    rw [← hn]
    have h1 : n * n ^ 3 ≤ w * n ^ 3 := Nat.mul_le_mul_right _ hnw
    have h2 : n * n ^ 3 = n ^ 4 := by ring
    have h3 : 1604 * w * n ^ 3 = 1604 * (w * n ^ 3) := by ring
    omega)
  obtain ⟨K, iK, fK, mK, v, s2, s3, s4, hv, cX⟩ := exists_space H T hφ hO (by rw [← hn]; omega) (by rw [← hn]; omega) hB (by rw [← hn]; omega)
  have hBd := card_BadS H T hB
  rw [← hn] at s3 s4 hBd
  have hV : n * (Fintype.card K - n) ≤ 1604 * w := by
    rw [Nat.mul_sub]
    have : n * n = n ^ 2 := by ring
    omega
  set s := Fintype.card K with hs
  have hs1 : 100 * s ≤ 101 * n := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ (by omega)
    have h1 : n * (100 * s) = 100 * (n * s) := by ring
    have h2 : n * (101 * n) = 101 * n ^ 2 := by ring
    omega
  have hs2 : 100 * n ≤ 101 * s := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ (by omega)
    have h1 : n * (101 * s) = 101 * (n * s) := by ring
    have h2 : n * (100 * n) = 100 * n ^ 2 := by ring
    omega
  obtain ⟨em, he, hem⟩ := exists_em (K := K) (Q := Q) s2
  obtain ⟨ex, hex⟩ := exists_ex (D₀ := D₀) (φ := φ) (U := U) hv hem
  have hM := MP_pm hU he
  have hbp := card_bp_sum (K := K) (O := O) (D₀ := D₀) hU (v := v)
  rw [← hn] at hex hbp
  have hBB : ∑ m, #(ms (fun (x : P) (m : L) => x ∈ m) (IK K) (MP l φ U em) m (ex m)) ≤ 24100000 * (w * n) := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ (by omega)
    refine hex.trans ((Nat.add_le_add_left (hbp.trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.mul_le_mul_right (n ^ 2) (show _ ≤ 15000 * (1604 * w) by convert cX)) _) _) _)) _).trans ?_)
    have h1 : #Uᶜ * (n + 1) ≤ 400 * w * n ^ 2 := Nat.mul_le_mul cU e1''
    have h3 : (n + 1) * n ^ 2 = n ^ 2 * n + n ^ 2 := by ring
    have h5 : 400 * w * n ^ 2 = 400 * (n ^ 2 * w) := by ring
    have h6 : 15000 * (1604 * w) * n ^ 2 = 24060000 * (n ^ 2 * w) := by ring
    have h7 : 1604 * w * n ^ 2 = 1604 * (n ^ 2 * w) := by ring
    have h8 : n * (n ^ 2 + 2 * n + 1) = n ^ 2 * n + 2 * n ^ 2 + n := by ring
    have h9 : n * (24100000 * (w * n)) = 24100000 * (n ^ 2 * w) := by ring
    omega
  have Hp := pl_of P L
  rw [← hn] at Hp
  have Hk := pl_K K
  rw [← hs] at Hk
  obtain ⟨N', pN, uN, t1, t2, t3, t4⟩ := match_lines Hp Hk hM (by omega) (by omega) ex hBB
  have hV2 : (n ^ 2 + n + 1) * (s - n) ≤ 3208 * (w * n) := by
    calc _ ≤ (2 * n ^ 2) * (s - n) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * n * (n * (s - n)) := by ring
      _ ≤ 2 * n * (1604 * w) := Nat.mul_le_mul_left _ hV
      _ = _ := by ring
  have u1 : #(UU (MP l φ U em)) ≤ 402 * w := by
    have h1 : UU (MP l φ U em) ⊆ ({x : P | x ∈ l} : Finset P) ∪ (Uᶜ).image Subtype.val := by
      intro x hx
      rw [mem_UU] at hx
      by_cases h : x ∈ l
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · refine mem_union_right _ (mem_image.2 ⟨⟨x, h⟩, mem_compl.2 fun h' => hx _ ⟨h, h', rfl⟩, rfl⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : #({x : P | x ∈ l} : Finset P) = n + 1 := card_on l
    have h4 : #((Uᶜ).image Subtype.val) ≤ #Uᶜ := card_image_le
    omega
  have hVs : s - n ≤ 1604 * w := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hV
  have cPK : Fintype.card (PK K) ≤ Fintype.card P + 3300 * w := by
    rw [Hp.cP, Hk.cP, sq s, ← s2]; omega
  have cLK : Fintype.card (PK K) ≤ Fintype.card L + 3300 * w := by
    rw [Hp.cL, ← Hp.cP]; exact cPK
  have u2 := card_UU_flip hM
  have u3 : #(UU N') ≤ 72300000 * w := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ (by omega)
    calc _ ≤ (n + 1) * #(UU N') := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := uN
      _ = _ := by ring
  have u4 := card_UU_flip pN
  set d := n / 22 with hd
  have d1 : n ≤ 23 * d := by omega
  have d2 : 22 * d ≤ n := by omega
  have hw3 : 10 ^ 30 * (w * n) ≤ n ^ 3 := by
    calc _ = 10 ^ 30 * w * n := by ring
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_right _ hw2
      _ = _ := by ring
  have d3 : n ^ 3 ≤ 12167 * (d * d * d) := by
    calc n ^ 3 ≤ (23 * d) ^ 3 := Nat.pow_le_pow_left d1 3
      _ = _ := by ring
  obtain ⟨M₂, N₂, hI⟩ := trim (d := d) (S₀ := 144700000 * (w * n)) (u := 72310000 * w) Hp Hk (by omega) (by omega) (by omega)
    (by omega) hM pN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨K, iK, fK, iso_of_inv Hp Hk (coord_K K) hs.symm (k := Nat.sqrt (4 * d)) ?_ hI⟩
  have q1 := Nat.sqrt_le (4 * d)
  have q2 := Nat.lt_succ_sqrt (4 * d)
  set r := Nat.sqrt (4 * d) with hr
  have q3 : 400 ≤ r := by
    rw [hr, Nat.le_sqrt]; omega
  have q4 : 2 * d ≤ r * r := by
    have : Nat.succ r * Nat.succ r = r * r + 2 * r + 1 := by rw [Nat.succ_eq_add_one]; ring
    have : 400 * r ≤ r * r := Nat.mul_le_mul_right _ q3
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, q3, q1, ?_⟩
  have g1 : 4 * (103 * (144700000 * (w * n)) + 8 * (d * (72310000 * w))) ≤ 10 ^ 11 * (w * n) := by
    have h1 : d * (72310000 * w) = 72310000 * (w * d) := by ring
    have h2 : 22 * (w * d) ≤ w * n := by
      calc _ = w * (22 * d) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ d2
    rw [h1]; omega
  refine g1.trans ?_
  rw [← Nat.pow_le_pow_iff_left (n := 2) (by norm_num)]
  have g2 : 10 ^ 8 * (10 ^ 11 * (w * n)) ^ 2 ≤ n ^ 5 := by
    calc _ = 10 ^ 30 * w ^ 2 * n ^ 2 := by ring
      _ ≤ n ^ 3 * n ^ 2 := Nat.mul_le_mul_right _ hw
      _ = _ := by ring
  have g3 : n ^ 5 ≤ 6436343 * d ^ 5 := by
    calc n ^ 5 ≤ (23 * d) ^ 5 := Nat.pow_le_pow_left d1 5
      _ = _ := by ring
  have g4 : 2 * d ^ 5 ≤ (d * d * r) ^ 2 := by
    calc _ = d ^ 4 * (2 * d) := by ring
      _ ≤ d ^ 4 * (r * r) := Nat.mul_le_mul_left _ q4
      _ = _ := by ring
  omega

end

end DesarguesGap
