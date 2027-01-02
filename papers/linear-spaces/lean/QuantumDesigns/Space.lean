import QuantumDesigns.Good
import QuantumDesigns.RowsT

/-! Linear spaces: all entries of a quantum isomorphism commute. -/

open Finset

variable {A : Type*} [CStarAlgebra A]

namespace QSys

variable {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
  {I : P → L → Prop} {I' : P' → L' → Prop} (Q : QSys I I' A)

theorem insert_pt (hI' : Linear I') {c B D y C E} (h1 : I c B) (h2 : I c D) (hCE : C ≠ E)
    (h3 : I' y C) (h4 : I' y E) :
    Q.bl.u B C * Q.bl.u D E = Q.bl.u B C * Q.pt.u c y * Q.bl.u D E := by
  classical
  calc _ = Q.bl.u B C * (∑ x, Q.pt.u c x) * Q.bl.u D E := by rw [Q.pt.row, mul_one]
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single y]
      · intro x _ hx
        by_cases x1 : I' x C
        · have : ¬ I' x E := fun x2 => hCE (hI' x y C E hx x1 h3 x2 h4)
          rw [mul_assoc, Q.compat _ _ _ _ (by simp [h2, this]), mul_zero]
        · rw [Q.compat' (by simp [h1, x1]), zero_mul]
      · simp

theorem meet_right {B D C E} (h : Q.bl.u B C * Q.bl.u D E ≠ 0) (m : Mt I B D) : Mt I' C E := by
  obtain ⟨c, h1, h2⟩ := m
  by_contra hn
  apply h
  calc _ = Q.bl.u B C * (∑ x, Q.pt.u c x) * Q.bl.u D E := by rw [Q.pt.row, mul_one]
    _ = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases x1 : I' x C
      · rw [mul_assoc, Q.compat _ _ _ _ (by simp [h2]; exact fun x2 => hn ⟨x, x1, x2⟩), mul_zero]
      · rw [Q.compat' (by simp [h1, x1]), zero_mul]

theorem meet_left {B D C E} (h : Q.bl.u B C * Q.bl.u D E ≠ 0) (m : Mt I' C E) : Mt I B D := by
  obtain ⟨x, h1, h2⟩ := m
  by_contra hn
  apply h
  calc _ = Q.bl.u B C * (∑ c, Q.pt.u c x) * Q.bl.u D E := by rw [Q.pt.col, mul_one]
    _ = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases x1 : I c B
      · rw [mul_assoc, Q.compat _ _ _ _ (by simp [h2]; exact fun x2 => hn ⟨c, x1, x2⟩), mul_zero]
      · rw [Q.compat' (by simp [h1, x1]), zero_mul]

/-- Move a point past the block that joins it to the next point. -/
theorem past (hI' : Linear I') {a c i z B C} (hiz : i ≠ z) (ha : I a B) (hc : I c B)
    (hi : I' i C) (hz : I' z C) :
    Q.pt.u a i * Q.pt.u c z = Q.pt.u a i * Q.pt.u c z * Q.bl.u B C := by
  rw [Q.insert_block hI' hiz ha hc hi hz, mul_assoc, ← Q.flag_comm hI' hc hz]
  simp only [mul_assoc]
  rw [Q.bl.idem]

theorem pass (hI' : Linear I') {c z B' E B2 D a x} (hc : I c B') (hz : I' z E) (hzD : ¬ I' z D)
    (ha : I a B') (ha2 : I a B2) (hx : I' x E) (hx2 : I' x D) :
    Q.bl.u B2 D * Q.pt.u c z * Q.bl.u B' E = Q.pt.u a x * (Q.bl.u B2 D * Q.pt.u c z) := by
  have hne : D ≠ E := by rintro rfl; exact hzD hz
  have hxz : x ≠ z := by rintro rfl; exact hzD hx2
  calc _ = Q.bl.u B2 D * Q.bl.u B' E * Q.pt.u c z := by
        rw [mul_assoc, Q.flag_comm hI' hc hz, mul_assoc]
    _ = Q.bl.u B2 D * (Q.pt.u a x * Q.bl.u B' E * Q.pt.u c z) := by
        rw [Q.insert_pt hI' ha2 ha hne hx2 hx]; simp only [mul_assoc]
    _ = _ := by
        rw [← Q.insert_block hI' hxz ha hc hx hz, ← mul_assoc, ← Q.flag_comm hI' ha2 hx2, mul_assoc]

/-- **The key step.** If `a` can go to `i`, then `b` to `j`, then `a` to `l`, then `i, j, l` are on
one line, and every line that meets `zi` and `zj` meets `zl`. -/
theorem good_of_ne (S : LinSpace I) (S' : LinSpace I') {a b : P} (hab : a ≠ b) {i j l : P'}
    (hil : i ≠ l) (h : Q.pt.u a i * Q.pt.u b j * Q.pt.u a l ≠ 0) :
    i ≠ j ∧ j ≠ l ∧ ∃ C, I' i C ∧ I' j C ∧ I' l C ∧ Good I' C i j l := by
  have hij : i ≠ j := by rintro rfl; exact h (by rw [Q.pt.col_orth _ hab, zero_mul])
  have hjl : j ≠ l := by rintro rfl; exact h (by rw [mul_assoc, Q.pt.col_orth _ hab.symm, mul_zero])
  refine ⟨hij, hjl, ?_⟩
  obtain ⟨B, haB, hbB⟩ := S.join a b hab
  obtain ⟨C, hi, hj⟩ := S'.join i j hij
  have hl : I' l C := by
    by_contra hl
    apply h
    rw [Q.insert_block S'.lin hij haB hbB hi hj, mul_assoc (Q.pt.u a i), ← Q.flag_comm S'.lin hbB hj,
      mul_assoc, mul_assoc, Q.compat' (by simp [haB, hl]), mul_zero, mul_zero]
  refine ⟨C, hi, hj, hl, ?_⟩
  intro z hz L1 L2 L3 z1 i1 z2 j2 z3 l3 D zD ⟨x1, x1D, x1L⟩ ⟨x2, x2D, x2L⟩
  have iz : i ≠ z := by rintro rfl; exact hz hi
  have jz : j ≠ z := by rintro rfl; exact hz hj
  have lz : l ≠ z := by rintro rfl; exact hz hl
  obtain ⟨c, hc⟩ : ∃ c, Q.pt.u a i * Q.pt.u b j * Q.pt.u a l * Q.pt.u c z ≠ 0 := by
    by_contra hn
    push Not at hn
    apply h
    rw [← mul_one (Q.pt.u a i * Q.pt.u b j * Q.pt.u a l), ← Q.pt.col z, Finset.mul_sum]
    exact Finset.sum_eq_zero fun c _ => hn c
  have hca : a ≠ c := by
    rintro rfl; exact hc (by rw [mul_assoc, Q.pt.row_orth _ lz, mul_zero])
  have hcb : b ≠ c := by
    rintro rfl
    apply hc
    have e := Q.insert_block S'.lin hjl hbB haB hj hl
    rw [mul_assoc (Q.pt.u a i), e, mul_assoc (Q.pt.u b j), ← Q.flag_comm S'.lin haB hl]
    simp only [mul_assoc]
    rw [Q.compat' (by simp [hbB, hz])]; simp
  obtain ⟨B1, a1, c1⟩ := S.join a c hca
  obtain ⟨B0, b0, c0⟩ := S.join b c hcb
  have hV : Q.pt.u c z * Q.bl.u B1 L1 * Q.bl.u B0 L2 * Q.bl.u B1 L3 ≠ 0 := by
    intro h0
    apply hc
    have q1 := Q.pass S'.lin c1 z1 hz a1 haB i1 hi
    have q2 := Q.pass S'.lin c0 z2 hz b0 hbB j2 hj
    have q3 := Q.pass S'.lin c1 z3 hz a1 haB l3 hl
    calc _ = Q.pt.u a i * (Q.pt.u b j * Q.pt.u a l) * Q.pt.u c z := by simp only [mul_assoc]
      _ = Q.pt.u a i * (Q.pt.u b j * (Q.pt.u a l * (Q.bl.u B C * Q.pt.u c z))) := by
          rw [Q.past S'.lin hjl hbB haB hj hl]; simp only [mul_assoc]
      _ = Q.bl.u B C * (Q.pt.u c z * Q.bl.u B1 L1 * Q.bl.u B0 L2 * Q.bl.u B1 L3) := by
          symm
          calc _ = Q.bl.u B C * Q.pt.u c z * Q.bl.u B1 L1 * Q.bl.u B0 L2 * Q.bl.u B1 L3 := by
                simp only [mul_assoc]
            _ = Q.pt.u a i * (Q.bl.u B C * Q.pt.u c z * Q.bl.u B0 L2) * Q.bl.u B1 L3 := by
                rw [q1]; simp only [mul_assoc]
            _ = Q.pt.u a i * (Q.pt.u b j * (Q.bl.u B C * Q.pt.u c z * Q.bl.u B1 L3)) := by
                rw [q2]; simp only [mul_assoc]
            _ = _ := by rw [q3]
      _ = 0 := by rw [h0, mul_zero]
  obtain ⟨B2, hB2⟩ : ∃ B2, Q.bl.u B2 D *
      (Q.pt.u c z * Q.bl.u B1 L1 * Q.bl.u B0 L2 * Q.bl.u B1 L3) ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hV
    rw [← one_mul (Q.pt.u c z * Q.bl.u B1 L1 * Q.bl.u B0 L2 * Q.bl.u B1 L3), ← Q.bl.col D,
      Finset.sum_mul]
    exact Finset.sum_eq_zero fun c _ => hn c
  have cB : ∀ {B' E}, I c B' → I' z E → Q.bl.u B2 D * Q.pt.u c z * Q.bl.u B' E ≠ 0 →
      Q.bl.u B2 D * Q.bl.u B' E ≠ 0 := by
    intro B' E h1 h2 h3 h0
    exact h3 (by rw [mul_assoc, Q.flag_comm S'.lin h1 h2, ← mul_assoc, h0, zero_mul])
  have n1 : Q.bl.u B2 D * Q.pt.u c z * Q.bl.u B1 L1 ≠ 0 := fun h0 => hB2 (by
    simp only [← mul_assoc]; rw [h0]; simp)
  obtain ⟨a2, a21, a22⟩ := Q.meet_left (cB c1 z1 n1) ⟨x1, x1D, x1L⟩
  have p1 := Q.pass S'.lin c1 z1 zD a22 a21 x1L x1D
  have n2 : Q.bl.u B2 D * Q.pt.u c z * Q.bl.u B0 L2 ≠ 0 := fun h0 => hB2 (by
    simp only [← mul_assoc]; rw [p1, mul_assoc (Q.pt.u a2 x1), h0]; simp)
  obtain ⟨b2, b21, b22⟩ := Q.meet_left (cB c0 z2 n2) ⟨x2, x2D, x2L⟩
  have p2 := Q.pass S'.lin c0 z2 zD b22 b21 x2L x2D
  have n3 : Q.bl.u B2 D * Q.pt.u c z * Q.bl.u B1 L3 ≠ 0 := fun h0 => hB2 (by
    simp only [← mul_assoc]
    rw [p1, mul_assoc (Q.pt.u a2 x1), p2, mul_assoc, mul_assoc, h0]; simp)
  exact Q.meet_right (cB c1 z3 n3) ⟨a2, a21, a22⟩

end QSys
