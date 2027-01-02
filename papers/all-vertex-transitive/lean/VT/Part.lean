import VT.Allot
import VT.Thin
import VT.LocalCover

/-! # The graph inside one part is nearly regular and has a gap -/

open Finset Classical

namespace VT

open UniformPaths HamExp

variable {V ι : Type} [Fintype V] [Fintype ι] {H : SimpleGraph V} {k J : ℕ} {P M : ι → Finset V}
  {F : ι → SimpleGraph V} {f : ι → V → V → ℝ} {x : ι → V → ℝ} {m : ι → ℝ} {x0 x1 f0 f1 ν : ℝ}

lemma rel {Z W E η : ℝ} (hZ : 0 ≤ Z) (hW : 0 ≤ W) (h : |√Z - √W| ≤ E) (hE : E ≤ η * √W) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    |Z - W| ≤ 3 * η * W := by
  have a := Real.sq_sqrt hZ; have b := Real.sq_sqrt hW
  have c := Real.sqrt_nonneg Z; have d := Real.sqrt_nonneg W
  have h2 := abs_le.1 (h.trans hE)
  set z := √Z; set w := √W
  rw [← a, ← b, show z ^ 2 - w ^ 2 = (z - w) * (z + w) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ z + w)]
  have h3 : z + w ≤ 3 * w := by nlinarith
  calc _ ≤ η * w * (3 * w) := mul_le_mul (h.trans hE) h3 (by positivity) (by positivity)
    _ = _ := by ring

lemma nm_bl {M : V → V → ℝ} {P Q : Finset V} {q : V → Prop} {ν : ℝ}
    (h : Nm M P Q (fun v => if q v then 1 else 0) (fun v => if q v then 1 else 0) ν) (hν : 0 ≤ ν) :
    Bl M {v ∈ P | q v} {v ∈ Q | q v} ν := by
  intro f g
  have h1 := h.bil (fun v => by split_ifs <;> norm_num) hν f g
  have e : ∑ u ∈ P, ∑ v ∈ Q, (if q u then (1:ℝ) else 0) * (if q v then 1 else 0) * M u v * f u * g v =
      ∑ u ∈ P with q u, ∑ v ∈ Q with q v, f u * M u v * g v := by
    rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    split_ifs
    · rw [sum_filter]; exact sum_congr rfl fun v _ => by split_ifs <;> ring
    · simp
  rw [e] at h1
  simpa only [sum_filter, ite_mul, one_mul, zero_mul] using h1

/-- The vertices of `A` with label in `a`. -/
noncomputable def XL (A : Finset V) (a : ι × Option (Fin J)) (ℓ : V → ι × Option (Fin J)) : Finset V :=
  {v ∈ A | Sel a (ℓ v)}

lemma XL_sub (A : Finset V) (i : ι) (o : Option (Fin J)) (ℓ : V → ι × Option (Fin J)) :
    XL A (i, o) ℓ ⊆ XL A (i, none) ℓ := fun v hv => by
  obtain ⟨h1, h2⟩ := mem_filter.1 hv
  exact mem_filter.2 ⟨h1, h2.1, Or.inl rfl⟩

theorem part_graph (hS : Sys H k P M F f x m x0 x1 f0 f1 ν) {α ρ δ : ℝ} (hx0 : 0 < x0) (hf0 : 0 < f0) (hx1 : 0 < x1)
    (hα : 0 < α) (h1 : α * f1 ≤ x0 ^ 2) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hν : ν = 1 - 4 * δ) {p R : ℕ} (hp : p ≠ 0) {E : ℝ} (hE : E = R * √(8 * p) + 1) (n1 : E ≤ δ / 2 ^ 16 * √(ρ * α))
    (n2 : √(8 * p * (2 * x1 ^ 2 / f0)) + 1 ≤ δ / 2 ^ 16 * (ρ * α))
    (num : 2 * (((J + 1) * (J + 1) : ℕ) : ℝ) * ((Fintype.card V : ℝ) / 4 ^ p) +
      2 * (((J + 1) * (J + 1) : ℕ) : ℝ) * Fintype.card V * (2 * Real.exp (-(4 * p))) < 1)
    {ℓ : V → ι × Option (Fin J)} (i : ι)
    (g1 : ∀ o : Option (Fin J), Nm (fun u v => wt α f x i u v - α / m i) (P i) (M i)
        (fun v => if Sel (i, o) (ℓ v) then 1 else 0) (fun v => if Sel (i, o) (ℓ v) then 1 else 0)
        ((1 + δ) * (ss ρ o * (α * ν)) + R * (4 * √(2 * p) * (2 * √(ss ρ o * α) + R * √(8 * p)))))
    (g2 : ∀ o : Option (Fin J), ∀ u ∈ P i ∪ M i,
        |√(∑ v, (if Sel (i, o) (ℓ v) then 1 else 0) * wt α f x i u v) - √(ss ρ o * α)| ≤ E)
    (g3 : ∀ o : Option (Fin J), |√(#{v ∈ P i | Sel (i, o) (ℓ v)} : ℝ) - √(ss ρ o * m i)| ≤ E)
    (g4 : ∀ o : Option (Fin J), |√(#{v ∈ M i | Sel (i, o) (ℓ v)} : ℝ) - √(ss ρ o * m i)| ≤ E) :
    ∃ Γ : SimpleGraph V, Γ ≤ F i ∧
      (∀ o, Nr Γ (α / m i) (ss ρ o * α) δ (δ / 2 ^ 14) (XL (P i) (i, o) ℓ) (XL (M i) (i, o) ℓ)) ∧
      (∀ o, ∀ v ∈ XL (P i) (i, none) ℓ, |(dg Γ v (XL (M i) (i, o) ℓ) : ℝ) - ss ρ o * α| ≤ δ / 2 ^ 14 * (ss ρ o * α)) ∧
      ∀ o, ∀ v ∈ XL (M i) (i, none) ℓ, |(dg Γ v (XL (P i) (i, o) ℓ) : ℝ) - ss ρ o * α| ≤ δ / 2 ^ 14 * (ss ρ o * α) := by
  set η := δ / 2 ^ 16 with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have ss0 : ∀ o : Option (Fin J), 0 < ss ρ o := by rintro (_ | j) <;> simp [ss, hρ]
  have ssρ : ∀ o : Option (Fin J), ρ ≤ ss ρ o := by rintro (_ | j) <;> simp [ss, hρ1]
  have ss1 : ∀ o : Option (Fin J), ss ρ o ≤ 1 := by rintro (_ | j) <;> simp [ss, hρ1]
  have mα := hS.mbig hx0 hf0 hα.le h1 i
  have m0 : 0 < m i := hα.trans_le mα
  have W := fun u v => hS.w01 hx0 hf0 hα.le h1 (i := i) (u := u) (v := v)
  have W0 : ∀ u v, ¬ (F i).Adj u v → wt α f x i u v = 0 := fun u v h => by unfold wt; rw [hS.fz i u v h]; simp
  have Es : ∀ o : Option (Fin J), E ≤ η * √(ss ρ o * α) := fun o => n1.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (ssρ o) hα.le)) η0.le)
  have Em : ∀ o : Option (Fin J), E ≤ η * √(ss ρ o * m i) := fun o => (Es o).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left mα (ss0 o).le)) η0.le)
  have PM : ∀ u v, (F i).Adj u v → u ∈ P i → v ∈ M i := fun u v h hu =>
    (hS.sides i u v h).elim (fun h => h.2) fun h => (Finset.disjoint_left.1 (hS.disj i) hu h.1).elim
  have MP : ∀ u v, (F i).Adj u v → u ∈ M i → v ∈ P i := fun u v h hu =>
    (hS.sides i u v h).elim (fun h => (Finset.disjoint_left.1 (hS.disj i) h.1 hu).elim) fun h => h.2
  -- weighted degrees
  have wd : ∀ (A : Finset V) (o : Option (Fin J)) (u : V), u ∈ P i ∪ M i → (∀ v, (F i).Adj u v → v ∈ A) →
      |∑ v ∈ XL A (i, o) ℓ, wt α f x i u v - ss ρ o * α| ≤ 3 * η * (ss ρ o * α) := by
    intro A o u hu hA
    have e : ∑ v, (if Sel (i, o) (ℓ v) then 1 else 0) * wt α f x i u v = ∑ v ∈ XL A (i, o) ℓ, wt α f x i u v := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      refine (sum_subset (fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩) fun v hv hv' => ?_).symm
      exact W0 u v fun h => hv' (mem_filter.2 ⟨hA v h, (mem_filter.1 hv).2⟩)
    have h2 := g2 o u hu
    rw [e] at h2
    exact rel (sum_nonneg fun v _ => (W u v).1) (mul_pos (ss0 o) hα).le h2 (Es o) η0.le η1
  have cnt : ∀ (A : Finset V) (o : Option (Fin J)) (u : V), u ∈ P i ∪ M i → (∀ v, (F i).Adj u v → v ∈ A) →
      (#{v ∈ XL A (i, o) ℓ | wt α f x i u v ≠ 0} : ℝ) ≤ 2 * x1 ^ 2 / f0 := by
    intro A o u hu hA
    have h2 := (abs_le.1 (wd A none u hu hA)).2
    simp only [ss, one_mul] at h2
    have h3 : ∑ v ∈ XL A (i, none) ℓ, wt α f x i u v ≤ 2 * α := by
      have : 3 * η ≤ 1 := by rw [hη]; linarith
      nlinarith
    have h4 : (#{v ∈ XL A (i, o) ℓ | wt α f x i u v ≠ 0} : ℝ) * (α * (f0 / x1 ^ 2)) ≤ 2 * α := by
      refine le_trans ?_ h3
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset_of_nonneg
        ((filter_subset _ _).trans (XL_sub A i o ℓ)) fun v _ _ => (W u v).1)
      have hv := (mem_filter.1 hv).2
      have hF : (F i).Adj u v := by by_contra h; exact hv (W0 u v h)
      have a1 := hS.xpos hx0 (hS.cop.ends i u v hF).1
      have a2 := hS.xpos hx0 (hS.cop.ends i u v hF).2
      unfold wt
      refine mul_le_mul_of_nonneg_left ?_ hα.le
      refine div_le_div₀ (hS.fnn hf0 i u v) (hS.flo i u v hF) (mul_pos a1 a2) ?_
      rw [sq]; exact mul_le_mul (hS.xhi i u) (hS.xhi i v) a2.le hx1.le
    rw [le_div_iff₀ hf0]
    have : (#{v ∈ XL A (i, o) ℓ | wt α f x i u v ≠ 0} : ℝ) * (α * (f0 / x1 ^ 2)) =
      (#{v ∈ XL A (i, o) ℓ | wt α f x i u v ≠ 0} : ℝ) * f0 * (α / x1 ^ 2) := by ring
    rw [this, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h4
    nlinarith
  have uX : ∀ {o} {u}, u ∈ XL (P i) (i, o) ℓ → u ∈ P i := fun h => (mem_filter.1 h).1
  have uY : ∀ {o} {u}, u ∈ XL (M i) (i, o) ℓ → u ∈ M i := fun h => (mem_filter.1 h).1
  obtain ⟨b, b1, b2⟩ := thin (J := Option (Fin J) × Option (Fin J)) (fun a => XL (P i) (i, a.1) ℓ)
    (fun a => XL (M i) (i, a.2) ℓ) (fun a => disjoint_of_subset_left (filter_subset _ _)
      (disjoint_of_subset_right (filter_subset _ _) (hS.disj i))) (D := fun _ => 2 * x1 ^ 2 / f0)
    (fun _ => by positivity) hp (by
      have : Fintype.card (Option (Fin J) × Option (Fin J)) = (J + 1) * (J + 1) := by simp
      rw [this]; exact num) (wt α f x i) (fun u v => (W u v).1) (fun u v => (W u v).2)
    (fun a u hu => cnt (M i) a.2 u (mem_union_left _ (uX hu)) fun v h => PM u v h (uX hu))
    (fun a v hv => by
      have := cnt (P i) a.1 v (mem_union_right _ (uY hv)) fun u h => MP v u h (uY hv)
      simpa only [hS.wsym i v] using this)
  set T := √(8 * p * (2 * x1 ^ 2 / f0)) + 1 with hT
  have bF : ∀ u v, b u v → (F i).Adj u v := fun u v h => by by_contra h2; exact b1 u v h (W0 u v h2)
  let X := XL (P i) (i, none) ℓ
  let Y := XL (M i) (i, none) ℓ
  obtain ⟨Γ, aΓ⟩ : ∃ Γ : SimpleGraph V, ∀ u v, Γ.Adj u v ↔ (u ∈ X ∧ v ∈ Y ∧ b u v) ∨ (v ∈ X ∧ u ∈ Y ∧ b v u) := ⟨
    { Adj := fun u v => (u ∈ X ∧ v ∈ Y ∧ b u v) ∨ (v ∈ X ∧ u ∈ Y ∧ b v u)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => h.elim (fun h => (bF _ _ h.2.2).ne rfl) fun h => (bF _ _ h.2.2).ne rfl⟩ }, fun _ _ => Iff.rfl⟩
  have ΓXY : ∀ u ∈ X, ∀ v ∈ Y, (Γ.Adj u v ↔ b u v) := by
    intro u hu v hv
    rw [aΓ]
    refine ⟨fun h => h.elim (fun h => h.2.2) fun h => ?_, fun h => Or.inl ⟨hu, hv, h⟩⟩
    exact (Finset.disjoint_left.1 (hS.disj i) (uX hu) (uY h.2.1)).elim
  have sX : ∀ o, XL (P i) (i, o) ℓ ⊆ X := fun o => XL_sub _ _ _ _
  have sY : ∀ o, XL (M i) (i, o) ℓ ⊆ Y := fun o => XL_sub _ _ _ _
  have hTs : ∀ o : Option (Fin J), T ≤ η * (ss ρ o * α) := fun o => n2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (ssρ o) hα.le) η0.le)
  have four : δ / 2 ^ 14 = 4 * η := by rw [hη]; ring
  have D1 : ∀ o, ∀ v ∈ X, |(dg Γ v (XL (M i) (i, o) ℓ) : ℝ) - ss ρ o * α| ≤ δ / 2 ^ 14 * (ss ρ o * α) := by
    intro o v hv
    have a1 := (b2 (none, o)).2.1 v hv
    have a2 := wd (M i) o v (mem_union_left _ (uX hv)) fun u h => PM v u h (uX hv)
    have e : dg Γ v (XL (M i) (i, o) ℓ) = #{u ∈ XL (M i) (i, o) ℓ | b v u} := by
      unfold dg; congr 1; exact filter_congr fun u hu => ΓXY v hv u (sY o hu)
    rw [e, four]
    have := abs_sub_le (#{u ∈ XL (M i) (i, o) ℓ | b v u} : ℝ) (∑ u ∈ XL (M i) (i, o) ℓ, wt α f x i v u) (ss ρ o * α)
    have := hTs o
    dsimp only at a1
    linarith
  have D2 : ∀ o, ∀ v ∈ Y, |(dg Γ v (XL (P i) (i, o) ℓ) : ℝ) - ss ρ o * α| ≤ δ / 2 ^ 14 * (ss ρ o * α) := by
    intro o v hv
    have a1 := (b2 (o, none)).2.2 v hv
    have a2 := wd (P i) o v (mem_union_right _ (uY hv)) fun u h => MP v u h (uY hv)
    simp only [hS.wsym i v] at a2
    have e : dg Γ v (XL (P i) (i, o) ℓ) = #{u ∈ XL (P i) (i, o) ℓ | b u v} := by
      unfold dg; congr 1
      exact filter_congr fun u hu => Γ.adj_comm _ _ |>.trans (ΓXY u (sX o hu) v hv)
    rw [e, four]
    have := abs_sub_le (#{u ∈ XL (P i) (i, o) ℓ | b u v} : ℝ) (∑ u ∈ XL (P i) (i, o) ℓ, wt α f x i u v) (ss ρ o * α)
    have := hTs o
    dsimp only at a1
    linarith
  have size : ∀ (A : Finset V) (o : Option (Fin J)), |√(#{v ∈ A | Sel (i, o) (ℓ v)} : ℝ) - √(ss ρ o * m i)| ≤ E →
      |α / m i * #(XL A (i, o) ℓ) - ss ρ o * α| ≤ δ / 2 ^ 14 * (ss ρ o * α) := by
    intro A o h
    have h2 := rel (Nat.cast_nonneg _) (mul_pos (ss0 o) m0).le h (Em o) η0.le η1
    have e : α / m i * (#(XL A (i, o) ℓ) : ℝ) - ss ρ o * α =
        α / m i * ((#{v ∈ A | Sel (i, o) (ℓ v)} : ℝ) - ss ρ o * m i) := by
      unfold XL; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity), four]
    calc _ ≤ α / m i * (3 * η * (ss ρ o * m i)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 3 * η * (ss ρ o * α) := by field_simp
      _ ≤ _ := by have := mul_pos η0 (mul_pos (ss0 o) hα); linarith
  refine ⟨Γ, fun u v h => ((aΓ u v).1 h).elim (fun h => bF _ _ h.2.2) fun h => (bF _ _ h.2.2).symm, fun o =>
    ⟨?_, fun v hv => D1 o v (sX o hv), fun v hv => D2 o v (sY o hv), size _ o (g3 o), size _ o (g4 o)⟩, D1, D2⟩
  set s := ss ρ o * α with hs
  have s0 : 0 < s := mul_pos (ss0 o) hα
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have R0 : (0:ℝ) ≤ R := Nat.cast_nonneg _
  have ν0 : 0 ≤ ν := by rw [hν]; linarith
  set νo := (1 + δ) * (ss ρ o * (α * ν)) + R * (4 * √(2 * p) * (2 * √s + R * √(8 * p)))
  have νo0 : 0 ≤ νo := by have := ss0 o; positivity
  have B1 := nm_bl (g1 o) νo0
  have B2 := (b2 (o, o)).1
  have B3 := B2.add B1 (L := fun u v => (if b u v then 1 else 0) - α / m i) fun u v => by ring
  have bound : T + νo ≤ (1 - δ) * s := by
    have e8 : 2 * √(2 * (p:ℝ)) = √(8 * p) := by
      rw [show 8 * (p:ℝ) = 2 ^ 2 * (2 * p) by ring, Real.sqrt_mul (by norm_num) (2 * (p:ℝ)),
        Real.sqrt_sq (by norm_num)]
    have sq := Real.mul_self_sqrt s0.le
    have q0 := Real.sqrt_nonneg s
    have t1 : R * √(8 * (p:ℝ)) ≤ η * √s := by have := Es o; rw [hE] at this; linarith
    have t0 : 0 ≤ R * √(8 * (p:ℝ)) := by positivity
    have t2 : R * (4 * √(2 * p) * (2 * √s + R * √(8 * p))) ≤ 6 * η * s := by
      have : R * (4 * √(2 * p) * (2 * √s + R * √(8 * p))) = 2 * (R * √(8 * p)) * (2 * √s + R * √(8 * p)) := by
        rw [← e8]; ring
      rw [this]
      calc _ ≤ 2 * (η * √s) * (2 * √s + 1 * √s) := by
            refine mul_le_mul (by linarith) (add_le_add le_rfl (t1.trans (mul_le_mul_of_nonneg_right η1 q0)))
              (by positivity) (by positivity)
        _ = 6 * η * (√s * √s) := by ring
        _ = _ := by rw [sq]
    have t3 := hTs o
    have t4 : (1 + δ) * (ss ρ o * (α * ν)) = (1 + δ) * (1 - 4 * δ) * s := by rw [hν, hs]; ring
    have t5 : 7 * η ≤ δ := by rw [hη]; linarith
    have t6 := mul_le_mul_of_nonneg_right t5 s0.le
    have t7 : 0 ≤ δ * δ * s := by positivity
    simp only [νo]; rw [t4]
    nlinarith
  intro f' g'
  have e : ∑ u ∈ XL (P i) (i, o) ℓ, ∑ v ∈ XL (M i) (i, o) ℓ, f' u * (ad Γ u v - α / m i) * g' v =
      ∑ u ∈ XL (P i) (i, o) ℓ, ∑ v ∈ XL (M i) (i, o) ℓ, f' u * ((if b u v then 1 else 0) - α / m i) * g' v := by
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    unfold ad; simp only [ΓXY u (sX o hu) v (sY o hv)]
  rw [e]
  exact (B3 f' g').trans (mul_le_mul_of_nonneg_right bound (by positivity))

end VT
