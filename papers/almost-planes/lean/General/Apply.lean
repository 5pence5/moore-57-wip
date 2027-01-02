import General.Repair
import General.Srg

/-!
# The repair theorem for strongly regular graphs and for symmetric designs
-/

namespace General
open Finset Classical Matrix
set_option linter.unusedSectionVars false

lemma zero_one' {ι : Type*} (s : Finset ι) (f : ι → ℤ) (h : ∑ i ∈ s, f i * f i = ∑ i ∈ s, f i) :
    ∀ i ∈ s, f i = 0 ∨ f i = 1 := by
  have h1 : ∀ i ∈ s, 0 ≤ f i * f i - f i := fun i _ => by
    rcases le_or_gt (f i) 0 with h | h <;> nlinarith
  have h2 : ∑ i ∈ s, (f i * f i - f i) = 0 := by rw [sum_sub_distrib, h, sub_self]
  intro i hi
  have := (sum_eq_zero_iff_of_nonneg h1).1 h2 i hi
  have h3 : f i * (f i - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- the all-one matrix -/
def J1 (X Y : Type*) : Matrix X Y ℤ := of fun _ _ => 1

section graph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k l m : ℕ}

/-- **Repair for strongly regular graphs.** Let `Q` meet every pair at which the rule fails. Let
every `h ∈ Q` have a neighbour `π h` outside `Q` with no other neighbour in `Q`, and let the rule
hold for the pair `h`, `π h`. Then a strongly regular graph with these parameters exists on the same
vertices, with the same edges except inside `Q`. -/
theorem srg_repair (hr : G.IsRegularOfDegree k)
    (hp : (k : ℤ) * (k - l - 1) = (Fintype.card V - k - 1) * m) (Q : Finset V)
    (hQ : ∀ x ∉ Q, ∀ y ∉ Q, x ≠ y → #{z | G.Adj x z ∧ G.Adj y z} = if G.Adj x y then l else m)
    (π : V → V) (h1 : ∀ h ∈ Q, π h ∉ Q) (h2 : ∀ h ∈ Q, G.Adj (π h) h)
    (h3 : ∀ h ∈ Q, ∀ h' ∈ Q, G.Adj (π h) h' → h' = h)
    (h4 : ∀ h ∈ Q, #{z | G.Adj (π h) z ∧ G.Adj h z} = l) :
    ∃ H : SimpleGraph V, (∀ x, #{y | H.Adj x y} = k) ∧
      (∀ x y, x ≠ y → #{z | H.Adj x z ∧ H.Adj y z} = if H.Adj x y then l else m) ∧
      ∀ x y, x ∉ Q ∨ y ∉ Q → (H.Adj x y ↔ G.Adj x y) := by
  let A : Matrix V V ℤ := of fun x y => adj G x y
  let D : Matrix V V ℤ := of fun _ _ => (m : ℤ)
  let L : Matrix V V ℤ := of fun x y => if x ∈ Q ∧ y = π x then 1 else 0
  have hA : Aᵀ = A := by ext x y; exact adj_symm y x
  have hD : Dᵀ = D := rfl
  have hM : ∀ x y, (A * A - ((l : ℤ) - m) • A - ((k : ℤ) - m) • 1 - D) x y = Err G k l m x y := by
    intro x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul,
      A, D, of_apply, Err]
    split_ifs <;> ring
  have hMJ : ∀ x, ∑ y, (A * A - ((l : ℤ) - m) • A - ((k : ℤ) - m) • 1 - D) x y = 0 := by
    intro x; simp_rw [hM]; exact Err_row hr hp x
  have hAD : A * D = D * A := by
    have e : ∀ y, ∑ x, adj G x y = k := fun y => by
      rw [← deg hr y]; exact sum_congr rfl fun x _ => adj_symm _ _
    ext x y
    simp only [Matrix.mul_apply, A, D, of_apply, ← sum_mul, ← mul_sum, deg hr, e]; ring
  have hMD : (A * A - ((l : ℤ) - m) • A - ((k : ℤ) - m) • 1 - D) * D = 0 := by
    ext x y
    rw [Matrix.mul_apply]
    have : ∀ z, D z y = m := fun z => rfl
    simp_rw [this, ← sum_mul, hMJ]; simp
  have hLr : ∀ x ∈ Q, ∀ (X : Matrix V V ℤ) y, (L * X) x y = X (π x) y := by
    intro x hx X y; simp [L, Matrix.mul_apply, hx]
  have hL0 : ∀ x ∉ Q, ∀ (X : Matrix V V ℤ) y, (L * X) x y = 0 := by
    intro x hx X y; simp [L, Matrix.mul_apply, hx]
  obtain ⟨N, n1, n2, n3, n4, -⟩ := repair A D L ((l : ℤ) - m) ((k : ℤ) - m) Q hA hD hAD hMD
    (fun x hx y hy => by
      rw [hM]
      by_cases e : x = y
      · rw [e, Err_self hr]
      · rw [Err_ne e, hQ x hx y hy e, sub_self])
    (fun x y h => by
      simp only [L, of_apply]; rw [ite_eq_right]
      rintro ⟨a, b⟩
      rcases h with h | h
      · exact h a
      · exact h1 x a (b ▸ h))
    (fun x hx y hy => by
      rw [hLr x hx]; simp only [A, of_apply, adj]
      by_cases e : x = y
      · rw [ite_eq_left e, ite_eq_left (e ▸ h2 x hx)]
      · rw [ite_eq_right e, ite_eq_right fun c => e (h3 x hx y hy c).symm])
  have hrow : ∀ x, ∑ y, N x y = k := by
    intro x
    rw [n3]; simp only [Matrix.sub_apply, sum_sub_distrib]
    have e1 : ∑ y, A x y = k := deg hr x
    rw [e1]
    by_cases hx : x ∈ Q
    · simp_rw [hLr x hx, hMJ]; simp
    · simp_rw [hL0 x hx]; simp
  have hdiag : ∀ x, N x x = 0 := by
    intro x
    rw [n3, Matrix.sub_apply]
    have e1 : A x x = 0 := adj_self x
    rw [e1]
    by_cases hx : x ∈ Q
    · have e2 : π x ≠ x := fun e => h1 x hx (e.symm ▸ hx)
      rw [hLr x hx, hM, Err_ne e2, h4 x hx, ite_eq_left (h2 x hx)]; simp
    · rw [hL0 x hx]; simp
  have hs : ∀ x y, N x y = N y x := fun x y => congrFun (congrFun n1 y) x
  have hN : ∀ x y, ∑ z, N x z * N z y = ((l : ℤ) - m) * N x y
      + (if x = y then (k : ℤ) - m else 0) + m := by
    intro x y
    have := congrFun (congrFun n2 x) y
    rw [Matrix.mul_apply] at this
    rw [this]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, D, of_apply]
    split_ifs <;> ring
  have h01 : ∀ x y, N x y = 0 ∨ N x y = 1 := by
    intro x y
    refine zero_one' univ (fun y => N x y) ?_ y (mem_univ _)
    have := hN x x
    rw [hdiag] at this
    have e : ∑ y, N x y * N x y = ∑ y, N x y * N y x :=
      sum_congr rfl fun y _ => congrArg (N x y * ·) (hs x y)
    rw [hrow, e, this]; simp
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph V, ∀ x y, H.Adj x y ↔ N x y = 1 :=
    ⟨{ Adj := fun x y => N x y = 1
       symm := ⟨fun x y h => by rw [hs]; exact h⟩
       loopless := ⟨fun x h => by rw [hdiag] at h; norm_num at h⟩ }, fun _ _ => Iff.rfl⟩
  have ha : ∀ x y, N x y = adj H x y := by
    intro x y; unfold adj
    rcases h01 x y with h | h <;> simp [hH, h]
  refine ⟨H, fun x => ?_, fun x y hxy => ?_, fun x y h => ?_⟩
  · have := hrow x
    simp_rw [ha, adj] at this
    rw [sum_boole] at this; exact_mod_cast this
  · have := hN x y
    simp_rw [ha] at this
    rw [adj_common, ite_eq_right hxy] at this
    unfold adj at this
    split_ifs at this ⊢ <;> lia
  · rw [hH, n4 x y h]; simp [A, adj]
end graph

section design
variable {P Λ : Type*} [Fintype P] [Fintype Λ] {I : P → Λ → Prop} {k l : ℕ}

noncomputable def inc (I : P → Λ → Prop) : Matrix P Λ ℤ := of fun x β => if I x β then 1 else 0

lemma inc_mul (x y : P) : (inc I * (inc I)ᵀ) x y = #{β | I x β ∧ I y β} := by
  rw [Matrix.mul_apply]
  have : ∀ β, inc I x β * (inc I)ᵀ β y = if I x β ∧ I y β then 1 else 0 := by
    intro β; simp only [inc, of_apply, transpose_apply]; split_ifs <;> simp_all
  simp_rw [this]; simp
lemma inc_mul' (β γ : Λ) : ((inc I)ᵀ * inc I) β γ = #{x | I x β ∧ I x γ} := by
  rw [Matrix.mul_apply]
  have : ∀ x, (inc I)ᵀ β x * inc I x γ = if I x β ∧ I x γ then 1 else 0 := by
    intro β; simp only [inc, of_apply, transpose_apply]; split_ifs <;> simp_all
  simp_rw [this]; simp

lemma entry {X : Type*} (e r : ℤ) (x y : X) :
    (e • (1 : Matrix X X ℤ) + r • J1 X X) x y = (if x = y then e else 0) + r := by
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, J1, of_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **Repair for symmetric designs**, in particular for projective planes (`l = 1`). Every line has
`k` points and every point `k` lines. Let the sets `P0` of points and `Λ0` of lines meet every pair
of points, and every pair of lines, at which the rule "exactly `l` in common" fails. Let every point
of `P0` have a line outside `Λ0` with no other point of `P0`, and every line of `Λ0` a point outside
`P0` on no other line of `Λ0`. Then a symmetric design exists on the same points and lines, with the
same incidences except between `P0` and `Λ0`. -/
theorem design_repair (rP : ∀ x, #{β | I x β} = k) (rL : ∀ β, #{x | I x β} = k)
    (cP : (k : ℤ) * (k - 1) = l * (Fintype.card P - 1))
    (cL : (k : ℤ) * (k - 1) = l * (Fintype.card Λ - 1)) (P0 : Finset P) (Λ0 : Finset Λ)
    (hP : ∀ x ∉ P0, ∀ y ∉ P0, x ≠ y → #{β | I x β ∧ I y β} = l)
    (hL : ∀ β ∉ Λ0, ∀ γ ∉ Λ0, β ≠ γ → #{x | I x β ∧ I x γ} = l)
    (f : P → Λ) (f1 : ∀ x ∈ P0, f x ∉ Λ0 ∧ I x (f x) ∧ ∀ y ∈ P0, I y (f x) → y = x)
    (g : Λ → P) (g1 : ∀ β ∈ Λ0, g β ∉ P0 ∧ I (g β) β ∧ ∀ γ ∈ Λ0, I (g β) γ → γ = β) :
    ∃ I' : P → Λ → Prop, (∀ x, #{β | I' x β} = k) ∧ (∀ β, #{x | I' x β} = k) ∧
      (∀ x y, x ≠ y → #{β | I' x β ∧ I' y β} = l) ∧
      (∀ β γ, β ≠ γ → #{x | I' x β ∧ I' x γ} = l) ∧
      ∀ x β, x ∉ P0 ∨ β ∉ Λ0 → (I' x β ↔ I x β) := by
  let B := inc I
  let A : Matrix (P ⊕ Λ) (P ⊕ Λ) ℤ := fromBlocks 0 B Bᵀ 0
  let D : Matrix (P ⊕ Λ) (P ⊕ Λ) ℤ := (l : ℤ) • fromBlocks (J1 P P) 0 0 (J1 Λ Λ)
  let L1 : Matrix P Λ ℤ := of fun x β => if x ∈ P0 ∧ β = f x then 1 else 0
  let L2 : Matrix Λ P ℤ := of fun β x => if β ∈ Λ0 ∧ x = g β then 1 else 0
  let L : Matrix (P ⊕ Λ) (P ⊕ Λ) ℤ := fromBlocks 0 L1 L2 0
  let Q : Finset (P ⊕ Λ) := P0.disjSum Λ0
  let M1 : Matrix P P ℤ := B * Bᵀ - ((k : ℤ) - l) • 1 - (l : ℤ) • J1 P P
  let M2 : Matrix Λ Λ ℤ := Bᵀ * B - ((k : ℤ) - l) • 1 - (l : ℤ) • J1 Λ Λ
  have sP : ∀ x, ∑ β, B x β = k := fun x => by
    simp only [B, inc, of_apply]; rw [sum_boole, rP]
  have sL : ∀ β, ∑ x, B x β = k := fun β => by
    simp only [B, inc, of_apply]; rw [sum_boole, rL]
  have hM : A * A - (0 : ℤ) • A - ((k : ℤ) - l) • 1 - D = fromBlocks M1 0 0 M2 := by
    rw [zero_smul, sub_zero]
    simp only [A, D, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg,
      fromBlocks_neg, fromBlocks_add, M1, M2]
    congr 1 <;> simp
  have r1 : ∀ x, ∑ y, M1 x y = 0 := by
    intro x
    simp only [M1, Matrix.sub_apply, sum_sub_distrib, Matrix.mul_apply, transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, J1, of_apply, smul_eq_mul]
    rw [sum_comm]; simp_rw [← mul_sum, sL, ← sum_mul, sP]
    simp; linear_combination cP
  have r2 : ∀ x, ∑ y, M2 x y = 0 := by
    intro x
    simp only [M2, Matrix.sub_apply, sum_sub_distrib, Matrix.mul_apply, transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, J1, of_apply, smul_eq_mul]
    rw [sum_comm]; simp_rw [← mul_sum, sP, ← sum_mul, sL]
    simp; linear_combination cL
  have m1 : ∀ x y, x ≠ y → M1 x y = #{β | I x β ∧ I y β} - (l : ℤ) := by
    intro x y h
    simp only [M1, Matrix.sub_apply, B, inc_mul]; simp [h, J1]
  have m2 : ∀ x y, x ≠ y → M2 x y = #{z | I z x ∧ I z y} - (l : ℤ) := by
    intro x y h
    simp only [M2, Matrix.sub_apply, B, inc_mul']; simp [h, J1]
  have m1' : ∀ x, M1 x x = 0 := by
    intro x
    simp only [M1, Matrix.sub_apply, B, inc_mul]; simp [J1, rP]
  have m2' : ∀ x, M2 x x = 0 := by
    intro x
    simp only [M2, Matrix.sub_apply, B, inc_mul']; simp [J1, rL]
  have l1 : ∀ x ∈ P0, ∀ {Y : Type _} (X : Matrix Λ Y ℤ) y, (L1 * X) x y = X (f x) y := by
    intro x hx Y X y; simp [L1, Matrix.mul_apply, hx]
  have l1b : ∀ x ∈ P0, ∀ y, (L1 * M2) x y = M2 (f x) y := by
    intro x hx y; simp [L1, Matrix.mul_apply, hx]
  have l1' : ∀ x ∉ P0, ∀ y, (L1 * M2) x y = 0 := by
    intro x hx y; simp [L1, Matrix.mul_apply, hx]
  have l2 : ∀ x ∈ Λ0, ∀ {Y : Type _} (X : Matrix P Y ℤ) y, (L2 * X) x y = X (g x) y := by
    intro x hx Y X y; simp [L2, Matrix.mul_apply, hx]
  obtain ⟨N, n1, n2, n3, n4, -⟩ := repair A D L 0 ((k : ℤ) - l) Q
    (by simp [A, fromBlocks_transpose])
    (by
      have a : (J1 P P)ᵀ = J1 P P := rfl
      have b : (J1 Λ Λ)ᵀ = J1 Λ Λ := rfl
      simp only [D, transpose_smul, fromBlocks_transpose, a, b, transpose_zero])
    (by
      have e1 : B * J1 Λ Λ = J1 P P * B := by
        ext x y; simp [Matrix.mul_apply, J1, sP, sL]
      have e2 : Bᵀ * J1 P P = J1 Λ Λ * Bᵀ := by
        ext x y; simp [Matrix.mul_apply, J1, sP, sL]
      simp only [A, D, mul_smul_comm, smul_mul_assoc, fromBlocks_multiply, e1, e2]
      simp)
    (by
      rw [hM]
      have e1 : M1 * J1 P P = 0 := by ext x y; simp [Matrix.mul_apply, J1, r1]
      have e2 : M2 * J1 Λ Λ = 0 := by ext x y; simp [Matrix.mul_apply, J1, r2]
      simp only [D, mul_smul_comm, fromBlocks_multiply, e1, e2]; simp)
    (by
      rw [hM]
      rintro (x | x) hx (y | y) hy
      · simp only [Q, inl_mem_disjSum] at hx hy
        rw [fromBlocks_apply₁₁]
        by_cases e : x = y
        · rw [e, m1']
        · rw [m1 x y e, hP x hx y hy e, sub_self]
      · rfl
      · rfl
      · simp only [Q, inr_mem_disjSum] at hx hy
        rw [fromBlocks_apply₂₂]
        by_cases e : x = y
        · rw [e, m2']
        · rw [m2 x y e, hL x hx y hy e, sub_self])
    (by
      rintro (x | x) (y | y) h
      · rfl
      · simp only [Q, inl_mem_disjSum, inr_mem_disjSum] at h
        simp only [L, fromBlocks_apply₁₂, L1, of_apply]
        rw [ite_eq_right]; rintro ⟨a, b⟩
        exact h.elim (fun h => h a) fun h => (f1 x a).1 (b ▸ h)
      · simp only [Q, inl_mem_disjSum, inr_mem_disjSum] at h
        simp only [L, fromBlocks_apply₂₁, L2, of_apply]
        rw [ite_eq_right]; rintro ⟨a, b⟩
        exact h.elim (fun h => h a) fun h => (g1 x a).1 (b ▸ h)
      · rfl)
    (by
      have e : L * A = fromBlocks (L1 * Bᵀ) 0 0 (L2 * B) := by
        simp [L, A, fromBlocks_multiply]
      rw [e]
      rintro (x | x) hx (y | y) hy
      · simp only [Q, inl_mem_disjSum] at hx hy
        rw [fromBlocks_apply₁₁, l1 x hx]
        simp only [B, inc, transpose_apply, of_apply, Sum.inl.injEq]
        by_cases c : x = y
        · rw [ite_eq_left c, ite_eq_left (c ▸ (f1 x hx).2.1)]
        · rw [ite_eq_right c, ite_eq_right fun h => c ((f1 x hx).2.2 y hy h).symm]
      · simp
      · simp
      · simp only [Q, inr_mem_disjSum] at hx hy
        rw [fromBlocks_apply₂₂, l2 x hx]
        simp only [B, inc, of_apply, Sum.inr.injEq]
        by_cases c : x = y
        · rw [ite_eq_left c, ite_eq_left (c ▸ (g1 x hx).2.1)]
        · rw [ite_eq_right c, ite_eq_right fun h => c ((g1 x hx).2.2 y hy h).symm])
  let C : Matrix P Λ ℤ := B - L1 * M2
  let C' : Matrix Λ P ℤ := Bᵀ - L2 * M1
  have hN : N = fromBlocks 0 C C' 0 := by
    rw [n3, hM]
    simp only [A, L, fromBlocks_multiply, C, C', sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp
  have hC' : C' = Cᵀ := by
    rw [hN, fromBlocks_transpose] at n1
    exact ((fromBlocks_inj.1 n1).2.2.1).symm
  rw [hN, hC'] at n2
  have hD : (0 : ℤ) • fromBlocks (0 : Matrix P P ℤ) C Cᵀ (0 : Matrix Λ Λ ℤ) + ((k : ℤ) - l) • 1 + D
      = fromBlocks (((k : ℤ) - l) • 1 + (l : ℤ) • J1 P P) 0 0
        (((k : ℤ) - l) • 1 + (l : ℤ) • J1 Λ Λ) := by
    simp only [D, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add, zero_smul, zero_add,
      smul_zero]
  rw [hD, fromBlocks_multiply] at n2
  obtain ⟨d1, -, -, d2⟩ := fromBlocks_inj.1 n2
  simp only [Matrix.mul_zero, zero_add, add_zero] at d1 d2
  have hrow : ∀ x, ∑ β, C x β = k := by
    intro x
    simp only [C, Matrix.sub_apply, sum_sub_distrib, sP]
    by_cases hx : x ∈ P0
    · simp_rw [l1b x hx, r2]; simp
    · simp_rw [l1' x hx]; simp
  have hsq : ∀ x, ∑ β, C x β * C x β = k := by
    intro x
    have := congrFun (congrFun d1 x) x
    rw [Matrix.mul_apply, entry, ite_eq_left rfl, sub_add_cancel] at this
    exact this
  have h01 : ∀ x β, C x β = 0 ∨ C x β = 1 := fun x β =>
    zero_one' univ (fun β => C x β) ((hsq x).trans (hrow x).symm) β (mem_univ _)
  obtain ⟨I', hI'⟩ : ∃ I' : P → Λ → Prop, ∀ x β, I' x β ↔ C x β = 1 := ⟨_, fun _ _ => Iff.rfl⟩
  have hI : inc I' = C := by
    ext x β; simp only [inc, of_apply, hI']
    rcases h01 x β with h | h <;> simp [h]
  rw [← hI] at d1 d2 hrow
  refine ⟨I', fun x => ?_, fun β => ?_, fun x y h => ?_, fun β γ h => ?_, fun x β h => ?_⟩
  · have := hrow x
    have e : ∑ β, inc I' x β = #{β | I' x β} := by simp only [inc, of_apply]; exact sum_boole _ _
    rw [e] at this; exact_mod_cast this
  · have := congrFun (congrFun d2 β) β
    rw [inc_mul', entry, ite_eq_left rfl, sub_add_cancel] at this
    simp only [and_self] at this; exact_mod_cast this
  · have := congrFun (congrFun d1 x) y
    rw [inc_mul, entry, ite_eq_right h, zero_add] at this; exact_mod_cast this
  · have := congrFun (congrFun d2 β) γ
    rw [inc_mul', entry, ite_eq_right h, zero_add] at this; exact_mod_cast this
  · have := n4 (Sum.inl x) (Sum.inr β) (by simpa [Q] using h)
    rw [hN] at this
    simp only [fromBlocks_apply₁₂, A] at this
    simp only [hI', this, B, inc, of_apply]; simp
end design
end General
