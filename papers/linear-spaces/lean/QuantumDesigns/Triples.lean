import QuantumDesigns.Basic

/-! Triple systems: if every point lies on more than `(v - 2) / 3` blocks, all entries commute. -/

open Finset

variable {A : Type*} [CStarAlgebra A]

/-- Every block has exactly three points. -/
def Triples {P L : Type*} (I : P → L → Prop) : Prop :=
  ∀ B, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ p, I p B ↔ p = a ∨ p = b ∨ p = c

def Coll {P L : Type*} (I : P → L → Prop) (p q : P) : Prop := ∃ B, I p B ∧ I q B

namespace QSys

variable {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
  {I : P → L → Prop} {I' : P' → L' → Prop} (Q : QSys I I' A)

theorem third {I : P → L → Prop} (h3 : Triples I) {p q B} (hpq : p ≠ q) (hp : I p B) (hq : I q B) :
    ∃ r, r ≠ p ∧ r ≠ q ∧ I r B ∧ ∀ s, I s B → s = p ∨ s = q ∨ s = r := by
  obtain ⟨a, b, c, hab, hac, hbc, h⟩ := h3 B
  rcases (h p).1 hp with rfl | rfl | rfl <;> rcases (h q).1 hq with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | exact ⟨c, hac.symm, hbc.symm, (h c).2 (by simp), fun s hs => by have := (h s).1 hs; tauto⟩
    | exact ⟨c, hbc.symm, hac.symm, (h c).2 (by simp), fun s hs => by have := (h s).1 hs; tauto⟩
    | exact ⟨b, hab.symm, hbc, (h b).2 (by simp), fun s hs => by have := (h s).1 hs; tauto⟩
    | exact ⟨b, hbc, hab.symm, (h b).2 (by simp), fun s hs => by have := (h s).1 hs; tauto⟩
    | exact ⟨a, hab, hac, (h a).2 (by simp), fun s hs => by have := (h s).1 hs; tauto⟩
    | exact ⟨a, hac, hab, (h a).2 (by simp), fun s hs => by have := (h s).1 hs; tauto⟩

/-- On a block of three points the entries of two points commute: a magic unitary with three
rows is commutative. -/
theorem coll_comm (hI' : Linear I') (h3 : Triples I) (h3' : Triples I') {p q B}
    (hp : I p B) (hq : I q B) (x y : P') :
    Q.pt.u p x * Q.pt.u q y = Q.pt.u q y * Q.pt.u p x := by
  classical
  by_cases hpq : p = q
  · subst hpq
    by_cases hxy : x = y
    · rw [hxy]
    · rw [Q.pt.row_orth p hxy, Q.pt.row_orth p (Ne.symm hxy)]
  by_cases hxy : x = y
  · subst hxy; rw [Q.pt.col_orth x hpq, Q.pt.col_orth x (Ne.symm hpq)]
  by_cases hC : ∃ C, I' x C ∧ I' y C
  swap
  · push Not at hC
    rw [Q.no_block hp hq (fun C h => hC C h.1 h.2), Q.no_block hq hp (fun C h => hC C h.2 h.1)]
  obtain ⟨C, hx, hy⟩ := hC
  obtain ⟨r, hrp, hrq, hr, hB⟩ := third h3 hpq hp hq
  obtain ⟨z, hzx, hzy, hz, hC⟩ := third h3' hxy hx hy
  set e := Q.bl.u B C with he
  have ee : e * e = e := Q.bl.idem _ _
  have cm : ∀ {s t}, I s B → I' t C → Q.pt.u s t * e = e * Q.pt.u s t :=
    fun hs ht => Q.flag_comm hI' hs ht
  -- row and column sums under `e`
  have rowe : ∀ s, I s B → e * Q.pt.u s x + e * Q.pt.u s y + e * Q.pt.u s z = e := by
    intro s hs
    have h := congrArg (e * ·) (Q.pt.row s)
    simp only [Finset.mul_sum, mul_one] at h
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y, z} : Finset P')),
      Finset.sum_insert (by simp [hxy, hzx.symm]), Finset.sum_insert (by simp [hzy.symm]),
      Finset.sum_singleton] at h
    · rw [add_assoc]; exact h
    · intro t _ ht
      have : ¬ I' t C := fun h => ht (by have := hC t h; simpa using this)
      exact Q.compat' (by simp [hs, this])
  have cole : ∀ t, I' t C → e * Q.pt.u p t + e * Q.pt.u q t + e * Q.pt.u r t = e := by
    intro t ht
    have h := congrArg (e * ·) (Q.pt.col t)
    simp only [Finset.mul_sum, mul_one] at h
    rw [← Finset.sum_subset (Finset.subset_univ ({p, q, r} : Finset P)),
      Finset.sum_insert (by simp [hpq, hrp.symm]), Finset.sum_insert (by simp [hrq.symm]),
      Finset.sum_singleton] at h
    · rw [add_assoc]; exact h
    · intro s _ hs
      have : ¬ I s B := fun h => hs (by have := hB s h; simpa using this)
      exact Q.compat' (by simp [ht, this])
  -- products under `e`
  have lhs : Q.pt.u p x * Q.pt.u q y = e * (Q.pt.u p x * Q.pt.u q y) := by
    rw [Q.insert_block hI' hxy hp hq hx hy, cm hp hx, mul_assoc]
    rw [← mul_assoc e e, ee]
  -- `u p x * u q y * u p z = 0`, by expanding the column of `z`
  have comm_e : ∀ {s t}, I s B → I' t C → ∀ b, Q.pt.u s t * (e * b) = e * (Q.pt.u s t * b) := by
    intro s t hs ht b; rw [← mul_assoc, cm hs ht, mul_assoc]
  have hpz : e * (Q.pt.u p x * Q.pt.u q y) = e * (Q.pt.u p x * Q.pt.u r z) := by
    -- e u_px (u_qx+u_qy+u_qz) = e u_px ; e u_px (u_pz+u_qz+u_rz) = e u_px
    have h1 := congrArg (Q.pt.u p x * ·) (rowe q hq)
    have h2 := congrArg (Q.pt.u p x * ·) (cole z hz)
    simp only [mul_add, comm_e hp hx, Q.pt.col_orth x hpq, mul_zero, zero_add] at h1
    simp only [mul_add, comm_e hp hx, Q.pt.row_orth p hzx.symm, mul_zero, zero_add] at h2
    have h3 := h1.trans h2.symm
    rw [add_comm] at h3
    exact add_left_cancel h3
  have hzero : Q.pt.u p x * Q.pt.u q y * Q.pt.u p z = 0 := by
    rw [lhs, hpz, mul_assoc, mul_assoc, Q.pt.col_orth z hrp, mul_zero, mul_zero]
  apply comm_of_triple (Q.pt.star_u _ _) (Q.pt.star_u _ _)
  calc Q.pt.u p x * Q.pt.u q y = Q.pt.u p x * Q.pt.u q y * ∑ t, Q.pt.u p t := by
        rw [Q.pt.row, mul_one]
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_eq_single x]
      · intro t _ ht
        by_cases htC : I' t C
        · rcases hC t htC with rfl | rfl | rfl
          · exact absurd rfl ht
          · rw [mul_assoc, Q.pt.col_orth _ (Ne.symm hpq), mul_zero]
          · exact hzero
        · rw [Q.insert_block hI' hxy hp hq hx hy, mul_assoc (Q.pt.u p x), ← cm hq hy, mul_assoc,
            mul_assoc, Q.compat' (by simp [hp, htC]), mul_zero, mul_zero]
      · simp

/-- If `p, c, d` is a block and the entries of `c` and `d` commute with `a`, so do those of `p`. -/
theorem comm_step (h3 : Triples I) (h3' : Triples I') (hI' : Linear I') {p c d B} (hpc : p ≠ c)
    (hpd : p ≠ d) (hcd : c ≠ d) (hp : I p B) (hc : I c B) (hd : I d B) (x : P') (a : A)
    (h1 : ∀ y, Q.pt.u c y * a = a * Q.pt.u c y) (h2 : ∀ y, Q.pt.u d y * a = a * Q.pt.u d y) :
    Q.pt.u p x * a = a * Q.pt.u p x := by
  classical
  have key : Q.pt.u p x = ∑ y, ∑ z, if Q.pt.u p x * (Q.pt.u c y * Q.pt.u d z) = 0 then 0 else
      Q.pt.u c y * Q.pt.u d z := by
    have e0 : Q.pt.u p x = ∑ y, ∑ z, Q.pt.u p x * (Q.pt.u c y * Q.pt.u d z) := by
      simp_rw [← Finset.mul_sum, Q.pt.row, mul_one, Q.pt.row, mul_one]
    conv_lhs => rw [e0]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    split_ifs with h
    · exact h
    -- x, y, z is a block
    have hxy : x ≠ y := by
      rintro rfl; exact h (by rw [← mul_assoc, Q.pt.col_orth x hpc, zero_mul])
    have hyz : y ≠ z := by
      rintro rfl; exact h (by rw [Q.pt.col_orth y hcd, mul_zero])
    have hC : ∃ C, I' y C ∧ I' z C := by
      by_contra hC; push Not at hC
      exact h (by rw [Q.no_block hc hd (fun C h => hC C h.1 h.2), mul_zero])
    obtain ⟨C, hy, hz⟩ := hC
    have hcom : Q.pt.u p x * Q.pt.u c y = Q.pt.u c y * Q.pt.u p x :=
      Q.coll_comm hI' h3 h3' hp hc x y
    have hcyz := Q.insert_block hI' hyz hc hd hy hz
    have hx : I' x C := by
      by_contra hx
      apply h
      rw [← mul_assoc, hcom, mul_assoc, Q.coll_comm hI' h3 h3' hp hd x z, ← mul_assoc, hcyz]
      rw [mul_assoc, ← Q.coll_comm hI' h3 h3' hp hd x z, ← mul_assoc, mul_assoc (Q.pt.u c y),
        Q.compat' (by simp [hp, hx]), mul_zero, zero_mul]
    have hxz : x ≠ z := by
      rintro rfl
      exact h (by rw [← mul_assoc, hcom, mul_assoc, Q.pt.col_orth x hpd, mul_zero])
    obtain ⟨w, hwy, hwz, hw, hCw⟩ := third h3' hyz hy hz
    have hwx : w = x := by rcases hCw x hx with h | h | h <;> [exact absurd h hxy; exact absurd h hxz; exact h.symm]
    subst hwx
    -- multiply by the row of p
    have : Q.pt.u c y * Q.pt.u d z = ∑ t, Q.pt.u p t * (Q.pt.u c y * Q.pt.u d z) := by
      rw [← Finset.sum_mul, Q.pt.row, one_mul]
    refine Eq.symm (this.trans (Finset.sum_eq_single w ?_ (by simp)))
    · intro t _ ht
      have hct : Q.pt.u p t * Q.pt.u c y = Q.pt.u c y * Q.pt.u p t :=
        Q.coll_comm hI' h3 h3' hp hc t y
      by_cases htC : I' t C
      · rcases hCw t htC with rfl | rfl | rfl
        · rw [← mul_assoc, Q.pt.col_orth _ hpc, zero_mul]
        · rw [← mul_assoc, hct, mul_assoc, Q.pt.col_orth _ hpd, mul_zero]
        · exact absurd rfl ht
      · rw [hcyz, ← mul_assoc, ← mul_assoc, hct, mul_assoc (Q.pt.u c y),
          Q.compat _ _ _ _ (by simp [hp, htC]), mul_zero, zero_mul]
  have hk : ∀ y z, (if Q.pt.u p x * (Q.pt.u c y * Q.pt.u d z) = 0 then 0 else
      Q.pt.u c y * Q.pt.u d z) * a = a * (if Q.pt.u p x * (Q.pt.u c y * Q.pt.u d z) = 0 then 0 else
      Q.pt.u c y * Q.pt.u d z) := by
    intro y z
    split_ifs
    · simp
    · rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  rw [key, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => hk y z

end QSys

namespace QSys

variable {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
  {I : P → L → Prop} {I' : P' → L' → Prop} (Q : QSys I I' A)

/-- All entries commute if every two points are joined, or one of them lies on a block whose
other two points are joined to the other. -/
theorem all_comm (hI' : Linear I') (h3 : Triples I) (h3' : Triples I')
    (h : ∀ p q, p ≠ q → Coll I p q ∨ ∃ c d B, p ≠ c ∧ p ≠ d ∧ c ≠ d ∧ I p B ∧ I c B ∧ I d B ∧
      Coll I c q ∧ Coll I d q) (p x q y) :
    Q.pt.u p x * Q.pt.u q y = Q.pt.u q y * Q.pt.u p x := by
  by_cases hpq : p = q
  · subst hpq
    by_cases hxy : x = y
    · rw [hxy]
    · rw [Q.pt.row_orth p hxy, Q.pt.row_orth p (Ne.symm hxy)]
  rcases h p q hpq with ⟨B, hp, hq⟩ | ⟨c, d, B, h1, h2, h12, hp, hc, hd, ⟨D, hD⟩, ⟨E, hE⟩⟩
  · exact Q.coll_comm hI' h3 h3' hp hq x y
  · exact Q.comm_step h3 h3' hI' h1 h2 h12 hp hc hd x _
      (fun z => Q.coll_comm hI' h3 h3' hD.1 hD.2 z y)
      (fun z => Q.coll_comm hI' h3 h3' hE.1 hE.2 z y)

end QSys

/-- The counting step: degrees above `(v - 2) / 3` give the hypothesis of `all_comm`. -/
theorem close_of_degree {P L : Type*} [Fintype P] [Fintype L] {I : P → L → Prop}
    [∀ p, DecidablePred (I p)] (hI : Linear I) (h3 : Triples I)
    (hd : ∀ p, Fintype.card P < 3 * #{B | I p B} + 2) (p q : P) (hpq : p ≠ q) :
    Coll I p q ∨ ∃ c d B, p ≠ c ∧ p ≠ d ∧ c ≠ d ∧ I p B ∧ I c B ∧ I d B ∧
      Coll I c q ∧ Coll I d q := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hn, hcon⟩ := hcon
  -- for each block on `q` its two other points
  have two : ∀ q B, ∃ s : P × P, I q B → s.1 ≠ q ∧ s.2 ≠ q ∧ s.1 ≠ s.2 ∧ I s.1 B ∧ I s.2 B := by
    intro q B
    by_cases hq : I q B
    · obtain ⟨a, b, c, hab, hac, hbc, h⟩ := h3 B
      rcases (h q).1 hq with rfl | rfl | rfl
      · exact ⟨(b, c), fun _ => ⟨hab.symm, hac.symm, hbc, (h b).2 (by simp), (h c).2 (by simp)⟩⟩
      · exact ⟨(a, c), fun _ => ⟨hab, hbc.symm, hac, (h a).2 (by simp), (h c).2 (by simp)⟩⟩
      · exact ⟨(a, b), fun _ => ⟨hac, hbc, hab, (h a).2 (by simp), (h b).2 (by simp)⟩⟩
    · exact ⟨(q, q), fun h => absurd h hq⟩
  choose s hs using two
  -- on each block through `p` a point not joined to `q`
  have bad : ∀ B, ∃ t, I p B → t ≠ p ∧ I t B ∧ ¬ Coll I t q := by
    intro B
    by_cases hp : I p B
    · have h := hs p B hp
      by_cases h1 : Coll I (s p B).1 q
      · refine ⟨(s p B).2, fun _ => ⟨h.2.1, h.2.2.2.2, ?_⟩⟩
        exact hcon _ _ B h.1.symm h.2.1.symm h.2.2.1 hp h.2.2.2.1 h.2.2.2.2 h1
      · exact ⟨(s p B).1, fun _ => ⟨h.1, h.2.2.2.1, h1⟩⟩
    · exact ⟨p, fun h => absurd h hp⟩
  choose t ht using bad
  let Bp : Finset L := {B | I p B}
  let Bq : Finset L := {B | I q B}
  let X := Bp.image t
  let Y := Bq.image (fun B => (s q B).1)
  let Z := Bq.image (fun B => (s q B).2)
  have cX : #X = #Bp := by
    apply Finset.card_image_of_injOn
    intro B hB C hC h
    have hB' : I p B := by simpa [Bp] using hB
    have hC' : I p C := by simpa [Bp] using hC
    have h1 := ht B hB'
    have h2 := ht C hC'
    have h : t B = t C := h
    exact hI p (t B) B C h1.1.symm hB' h1.2.1 hC' (h ▸ h2.2.1)
  have cY : #Y = #Bq := by
    apply Finset.card_image_of_injOn
    intro B hB C hC h
    have hB' : I q B := by simpa [Bq] using hB
    have hC' : I q C := by simpa [Bq] using hC
    have h1 := hs q B hB'
    have h2 := hs q C hC'
    have h : (s q B).1 = (s q C).1 := h
    exact hI q (s q B).1 B C h1.1.symm hB' h1.2.2.2.1 hC' (h ▸ h2.2.2.2.1)
  have cZ : #Z = #Bq := by
    apply Finset.card_image_of_injOn
    intro B hB C hC h
    have hB' : I q B := by simpa [Bq] using hB
    have hC' : I q C := by simpa [Bq] using hC
    have h1 := hs q B hB'
    have h2 := hs q C hC'
    have h : (s q B).2 = (s q C).2 := h
    exact hI q (s q B).2 B C h1.2.1.symm hB' h1.2.2.2.2 hC' (h ▸ h2.2.2.2.2)
  have memY : ∀ a ∈ Y, a ≠ q ∧ Coll I a q := by
    intro a ha
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 ha
    have hB' : I q B := by simpa [Bq] using hB
    have h1 := hs q B hB'
    exact ⟨h1.1, B, h1.2.2.2.1, hB'⟩
  have memZ : ∀ a ∈ Z, a ≠ q ∧ Coll I a q := by
    intro a ha
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 ha
    have hB' : I q B := by simpa [Bq] using hB
    have h1 := hs q B hB'
    exact ⟨h1.2.1, B, h1.2.2.2.2, hB'⟩
  have memX : ∀ a ∈ X, a ≠ p ∧ ¬ Coll I a q := by
    intro a ha
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 ha
    have hB' : I p B := by simpa [Bp] using hB
    exact ⟨(ht B hB').1, (ht B hB').2.2⟩
  have hq1 : 0 < #Bq ∨ #Bq = 0 := by omega
  have hqX : #Bq ≠ 0 → q ∉ X := by
    intro h0 hq
    obtain ⟨B, hB⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
    have hB' : I q B := by simpa [Bq] using hB
    exact (memX q hq).2 ⟨B, hB', hB'⟩
  have dYZ : Disjoint Y Z := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨C, hC, h⟩ := Finset.mem_image.1 hb
    have hB' : I q B := by simpa [Bq] using hB
    have hC' : I q C := by simpa [Bq] using hC
    have h1 := hs q B hB'
    have h2 := hs q C hC'
    have h : (s q C).2 = (s q B).1 := h
    have : B = C := hI q (s q B).1 B C h1.1.symm hB' h1.2.2.2.1 hC' (h ▸ h2.2.2.2.2)
    subst this
    exact h1.2.2.1 h.symm
  have dX : Disjoint X (Y ∪ Z) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_union.1 hb with h | h
    · exact (memX a ha).2 (memY a h).2
    · exact (memX a ha).2 (memZ a h).2
  have hpq' : p ∉ Y ∪ Z := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨B, h1, h2⟩ := (memY p h).2; exact hn ⟨B, h1, h2⟩
    · obtain ⟨B, h1, h2⟩ := (memZ p h).2; exact hn ⟨B, h1, h2⟩
  have hqq : q ∉ Y ∪ Z := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact (memY q h).1 rfl
    · exact (memZ q h).1 rfl
  have hX2 : #(X ∪ (Y ∪ Z)) = #Bp + 2 * #Bq := by
    rw [Finset.card_union_of_disjoint dX, Finset.card_union_of_disjoint dYZ, cX, cY, cZ]; ring
  have hp1 := hd p
  have hq1 := hd q
  have hv : 1 < Fintype.card P := Fintype.one_lt_card_iff.2 ⟨p, q, hpq⟩
  have h0 : #Bq ≠ 0 := by
    intro h0
    have : #({B | I q B} : Finset L) = 0 := h0
    omega
  have hins : #(insert p (insert q (X ∪ (Y ∪ Z)))) = #Bp + 2 * #Bq + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hX2]
    · rw [Finset.mem_union]; exact fun h => h.elim (hqX h0) hqq
    · rw [Finset.mem_insert, Finset.mem_union]
      rintro (h | h | h)
      · exact hpq h
      · exact (memX p h).1 rfl
      · exact hpq' h
  have hle := Finset.card_le_univ (insert p (insert q (X ∪ (Y ∪ Z))))
  rw [hins] at hle
  have e1 : #({B | I p B} : Finset L) = #Bp := rfl
  have e2 : #({B | I q B} : Finset L) = #Bq := rfl
  rw [e1] at hp1; rw [e2] at hq1
  omega

theorem Triples.two {P L : Type*} {I : P → L → Prop} (h : Triples I) (B : L) :
    ∃ a b, a ≠ b ∧ I a B ∧ I b B := by
  obtain ⟨a, b, c, hab, -, -, h⟩ := h B
  exact ⟨a, b, hab, (h a).2 (by simp), (h b).2 (by simp)⟩

/-- **No quantum symmetry, and quantum isomorphic implies isomorphic**, for triple systems in
which every point lies on more than `(v - 2) / 3` blocks. -/
theorem triples_rigid {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
    {I : P → L → Prop} {I' : P' → L' → Prop} [∀ p, DecidablePred (I p)]
    (hI : Linear I) (h3 : Triples I) (hI' : Linear I') (h3' : Triples I')
    (hd : ∀ p, Fintype.card P < 3 * #{B | I p B} + 2) (Q : QSys I I' A) :
    (∀ p x q y, Q.pt.u p x * Q.pt.u q y = Q.pt.u q y * Q.pt.u p x) ∧
      (Nontrivial A → QSys.SysIso I I') := by
  have h := Q.all_comm hI' h3 h3' (close_of_degree hI h3 hd)
  exact ⟨h, fun _ => Q.iso_of_comm hI' h h3.two⟩
