/-
Windows as arrays, and the base windows of size `q ^ e`.
-/
import Every.Tokens

open Finset
set_option linter.unusedSectionVars false

namespace Every

/-- An exact window: leaves `V` in each of the chosen branches `I`, matchings `g` between chosen
branches, and rows `R` (the other leaves), divided into classes `C` (the other branches). -/
structure Win (I V C R : Type) [LinearOrder I] where
  g : I → I → V → V
  gg : ∀ i j x, g j i (g i j x) = x
  Y : I → R → V
  cl : R → C
  one : ∀ i c x, ∃! r, cl r = c ∧ Y i r = x
  cov : ∀ i j, i < j → ∀ x y, ∃! a : R ⊕ {m : I // m ≠ i},
    Sum.elim (fun r => Y i r = x ∧ Y j r = y)
      (fun m => if m.1 = j then g i j x = y else g m.1 j (g i m.1 x) = y) a

section Sums
variable {p : ℕ} [Fact p.Prime] {K T : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]
  [AddCommGroup T] [Module K T] [Fintype T]
local notation "κ" => algebraMap (ZMod p) K

/-- All pairs `(v, v + d)` with `v` in the coset `(x, y)`. -/
noncomputable def EE (φ : K →ₗ[ZMod p] ZMod p) (f : (K × K) × T → (K × K) × T → ℤ) (x y : ZMod p) (d : T) : ℤ :=
  orb (pr φ) f ((κ x, κ y), 0) ((κ x, κ y), d)

theorem phi_k {φ : K →ₗ[ZMod p] ZMod p} (h1 : φ 1 = 1) (x : ZMod p) : φ (κ x) = x := by
  have := phi_mul φ 1 x
  rwa [one_mul, h1, mul_one] at this

theorem sum_EE {φ : K →ₗ[ZMod p] ZMod p} (h1 : φ 1 = 1) (f : (K × K) × T → (K × K) × T → ℤ)
    (d : ZMod p → ZMod p → T) :
    ∑ x, ∑ y, EE φ f x y (d x y) = ∑ v : (K × K) × T, f v (v + (0, d (φ v.1.1) (φ v.1.2))) := by
  classical
  unfold EE orb
  have : ∀ x y, (∑ g : (K × K) × T, if pr φ g = 0 then f (((κ x, κ y), 0) + g) (((κ x, κ y), d x y) + g) else 0)
      = ∑ v : (K × K) × T, if φ v.1.1 = x then (if φ v.1.2 = y then f v (v + (0, d x y)) else 0) else 0 := by
    intro x y
    refine Fintype.sum_equiv (Equiv.addLeft ((κ x, κ y), 0)) _ _ fun g => ?_
    have e : ((κ x, κ y), d x y) + g = ((κ x, κ y), (0 : T)) + g + (0, d x y) := by
      ext <;> simp [add_comm]
    rw [e]
    simp only [Equiv.coe_addLeft, pr, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
      Prod.fst_add, Prod.snd_add, map_add, phi_k h1, add_eq_left]
    split_ifs <;> first | rfl | tauto
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    (show _ = _ by convert this x y)).trans ?_
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

/-- The effect of one transfer. -/
theorem transfer (φ : K →ₗ[ZMod p] ZMod p) {I : Type} (τ : Par p T I) (F : T × T × T)
    (f : (K × K) × T → (K × K) × T → ℤ) :
    ∑ e, ∑ c, (orb (pr φ) f ((ex K τ F e).A c) ((ex K τ F e).B c + (ex K τ F e).w) -
      orb (pr φ) f ((ex K τ F e).A c) ((ex K τ F e).B c)) =
    ∑ c, (orb (pr φ) f (vec τ.σ (κ τ.x) (κ c) 0) (vec τ.σ (κ τ.x) (κ c) (τ.d c + τ.η)) -
      orb (pr φ) f (vec τ.σ (κ τ.x) (κ c) 0) (vec τ.σ (κ τ.x) (κ c) (τ.d c))) := by
  rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have sh : ∀ (x y x' y' : K) (t t' g : T), orb (pr φ) f (vec τ.σ x y (t + g)) (vec τ.σ x' y' (t' + g)) =
      orb (pr φ) f (vec τ.σ x y t) (vec τ.σ x' y' t') := by
    intro x y x' y' t t' g
    have := orb_shift (pr φ) f (vec τ.σ x y t) (vec τ.σ x' y' t') ((0, 0), g) (by simp [pr])
    rw [← this]
    congr 1 <;> cases τ.σ <;> simp [vec]
  have a1 := sh (κ τ.x) (κ c) (κ τ.x) (κ c) 0 (τ.d c) (κ c • F.1 - τ.d c)
  have a2 := sh (κ τ.x) (κ c) (κ τ.x) (κ c) 0 (τ.d c + τ.η) (κ c • (F.1 - τ.η) - F.1 - τ.d c)
  have a3 := sh (κ τ.x) (κ c) (κ τ.x) (κ c + 1) (κ c • (F.1 - τ.η) - F.1 - τ.d c)
    (κ c • (F.1 - τ.η)) (κ c • τ.η + F.1)
  simp only [ex, vec_add]
  rw [← a1, ← a2]
  have b1 : (0 : T) + (κ c • F.1 - τ.d c) = κ c • F.1 - τ.d c := zero_add _
  have b2 : τ.d c + (κ c • F.1 - τ.d c) = κ c • F.1 := by abel
  have b3 : (0 : T) + (κ c • (F.1 - τ.η) - F.1 - τ.d c) = κ c • (F.1 - τ.η) - F.1 - τ.d c := zero_add _
  have b4 : τ.d c + τ.η + (κ c • (F.1 - τ.η) - F.1 - τ.d c) = κ c • (F.1 - τ.η) + (τ.η - F.1) := by abel
  have b5 : κ c • (F.1 - τ.η) - F.1 - τ.d c + (κ c • τ.η + F.1) = κ c • F.1 - τ.d c := by
    rw [smul_sub]; abel
  have b6 : κ c • (F.1 - τ.η) + (κ c • τ.η + F.1) = κ c • F.1 + F.1 := by rw [smul_sub]; abel
  rw [b5, b6] at a3
  rw [b1, b2, b3, b4, ← a3, add_zero]
  rw [show κ c + 1 + -1 = κ c by ring]
  ring

end Sums

section Base
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]
  {u : ℕ} [NeZero u] {s : Fin (u + 1) → K}
local notation "κ" => algebraMap (ZMod p) K

theorem sum_rows (hs : Function.Injective s) {i j : Fin (u + 1)} (hij : i ≠ j) {V : Type}
    [AddCommGroup V] [Module K V] [Fintype V] (f : V → V → ℤ) :
    ∑ q : V × V, f (X s i q) (X s j q) = ∑ x, ∑ y, f x y := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_bijective (fun q => (X s i q, X s j q)) ?_ _ _ fun _ => rfl
  refine Finite.surjective_iff_bijective.1 fun ⟨x, y⟩ => ⟨rowOf s i j x y, ?_⟩
  have := X_rowOf s hs hij x y
  simp [this.1, this.2]

theorem rot_bij (x : ZMod p) : Function.Bijective (rot x : Fin u → Fin u) :=
  (Equiv.addRight (Fin.ofNat u x.val)).bijective

theorem sumR {A B : Type} [Fintype A] [Fintype B] (F : A × B → ℤ) : ∑ q, F q = ∑ b, ∑ a, F (a, b) :=
  Fintype.sum_prod_type_right F

open Classical in
/-- Everything together: the sum over all rows outside the deleted classes, plus the inside pairs,
is the sum over all pairs. -/
theorem base_sum (hs : Function.Injective s) (ta : K) (hp : p ≤ u)
    (ht : ∀ a b : ZMod p, κ a ≠ κ b + ta) (φ : K →ₗ[ZMod p] ZMod p) (h1 : φ 1 = 1)
    (hc : Fintype.card K * (p + 1) * (Fintype.card (Th p u) * (2 * (p + 1))) < Fintype.card (T6 K)) :
    ∃ Y : Fin (u + 1) → ((K × K) × T6 K) × ((K × K) × T6 K) → (K × K) × T6 K,
      (∀ i v, Function.Bijective fun w => Y i (w, v)) ∧
      ∀ i j, i < j → ∀ f : (K × K) × T6 K → (K × K) × T6 K → ℤ,
        ∑ q : ((K × K) × T6 K) × ((K × K) × T6 K),
          (if (∃ l, q.2 = (0, zz s ta l)) then 0 else f (Y i q) (Y j q)) +
        ∑ l : Fin u, ∑ v, f v (v + (0, GG s i j l (φ v.1.1) + HH s i j l (φ v.1.2))) = ∑ x, ∑ y, f x y := by
  classical
  have hne : ∀ θ : Th p u, (par s ta θ).i ≠ (par s ta θ).j := fun θ => by
    rw [par_i, par_j]; exact ne_of_lt θ.1.2
  obtain ⟨x, hx⟩ := choose_all s (par s ta) hs hne (fun θ θ' c c' h => par_tk ta hs hp ht θ θ' c c' h) hc
  let E : Th p u × Bool → Ex ((K × K) × T6 K) (Fin (u + 1)) (ZMod p) := fun ξ =>
    ex K (par s ta ξ.1) (x ξ.1) ξ.2
  have Ei : ∀ ξ, (E ξ).i = ξ.1.1.1.1 := fun ξ => by
    rw [← par_i ta]; simp only [E]; cases ξ.2 <;> rfl
  have Ej : ∀ ξ, (E ξ).j = ξ.1.1.1.2 := fun ξ => by
    rw [← par_j ta]; simp only [E]; cases ξ.2 <;> rfl
  have G : Good s (pr φ) E := by
    refine ⟨fun ξ => ex_ok s _ _ φ hs (hne _) (fun c c' h => ?_) _, fun ξ => ?_, hx⟩
    · exact (par_tk ta hs hp ht ξ.1 ξ.1 c c' (by rw [h])).2
    · rw [Ei, Ej]; exact ξ.1.1.2
  let H := shears G
  refine ⟨fun i q => X s i q + H.phi i q, fun i v => H.bij s i v, fun i j hij f => ?_⟩
  have h0 := effect hs G i j hij f
  have un : ∀ i l w, H.phi i (w, (0, zz s ta l)) = 0 := by
    intro i l w
    unfold Shears.phi
    refine Finset.sum_eq_zero fun ξ _ => ite_eq_right ?_
    rintro ⟨-, a, b, -, h⟩
    have h : ((0 : K × K), zz s ta l) = (E ξ.1).cl s ξ.2 b := h
    obtain ⟨c, -, hc⟩ := zero_class s (par s ta ξ.1.1) (x ξ.1.1) hs (hne _) ξ.1.2 ξ.2 b
      (show ((E ξ.1).cl s ξ.2 b).1 = 0 by rw [← h])
    exact par_zz ta hs ξ.1.1 c l (by rw [← hc]; exact congrArg Prod.snd h)
  have Zi : Function.Injective fun l : Fin u => ((0 : K × K), zz s ta l) := by
    intro l l' h
    have := congrFun (Prod.mk.inj h).2 4
    simp [zz] at this
    exact Fin.castSucc_injective _ (hs this)
  -- the deleted classes
  have del : ∑ q : ((K × K) × T6 K) × ((K × K) × T6 K), f (X s i q + H.phi i q) (X s j q + H.phi j q) =
      ∑ q : ((K × K) × T6 K) × ((K × K) × T6 K),
          (if (∃ l, q.2 = (0, zz s ta l)) then 0 else f (X s i q + H.phi i q) (X s j q + H.phi j q)) +
      ∑ l : Fin u, ∑ v, f v (v + (0, (s j - s i) • zz s ta l)) := by
    rw [sumR (A := (K × K) × T6 K) (B := (K × K) × T6 K), sumR (A := (K × K) × T6 K) (B := (K × K) × T6 K),
      ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    have : ∀ v : (K × K) × T6 K, (∑ w, f (X s i (w, v) + H.phi i (w, v)) (X s j (w, v) + H.phi j (w, v))) -
        (∑ w, if (∃ l, v = (0, zz s ta l)) then 0 else
          f (X s i (w, v) + H.phi i (w, v)) (X s j (w, v) + H.phi j (w, v))) =
        ∑ l, if v = (0, zz s ta l) then
          ∑ w, f (X s i (w, v)) (X s j (w, v)) else 0 := by
      intro v
      by_cases hv : ∃ l, v = (0, zz s ta l)
      · obtain ⟨l, rfl⟩ := hv
        rw [Finset.sum_eq_single l (fun m _ hm => ite_eq_right fun h => hm (Zi h).symm) (by simp)]
        simp [un]
      · have : ∀ l, v ≠ (0, zz s ta l) := fun l h => hv ⟨l, h⟩
        simp [this]
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_ite_eq' univ (((0 : K × K), zz s ta l))
      (fun v => ∑ w, f (X s i (w, v)) (X s j (w, v)))]
    simp only [mem_univ, ite_true]
    refine Fintype.sum_equiv (Equiv.addRight (s i • ((0 : K × K), zz s ta l))) _ _ fun w => ?_
    congr 1
    simp only [X, Equiv.coe_addRight, add_assoc]
    congr 1
    ext <;> simp [sub_mul]
  -- the transfers
  have tr : (∑ ξ, if (E ξ).i = i ∧ (E ξ).j = j then
        ∑ c, (orb (pr φ) f ((E ξ).A c) ((E ξ).B c + (E ξ).w) - orb (pr φ) f ((E ξ).A c) ((E ξ).B c)) else 0) =
      ∑ l : Fin u, ∑ v, f v (v + (0, (s j - s i) • zz s ta l)) -
      ∑ l : Fin u, ∑ v, f v (v + (0, GG s i j l (φ v.1.1) + HH s i j l (φ v.1.2))) := by
    rw [Fintype.sum_prod_type]
    have a1 : ∀ θ : Th p u, (∑ e, if (E (θ, e)).i = i ∧ (E (θ, e)).j = j then
        ∑ c, (orb (pr φ) f ((E (θ, e)).A c) ((E (θ, e)).B c + (E (θ, e)).w) -
          orb (pr φ) f ((E (θ, e)).A c) ((E (θ, e)).B c)) else 0) =
        if θ.1 = ⟨(i, j), hij⟩ then ∑ c, (orb (pr φ) f (vec (par s ta θ).σ (κ (par s ta θ).x) (κ c) 0)
            (vec (par s ta θ).σ (κ (par s ta θ).x) (κ c) ((par s ta θ).d c + (par s ta θ).η)) -
          orb (pr φ) f (vec (par s ta θ).σ (κ (par s ta θ).x) (κ c) 0)
            (vec (par s ta θ).σ (κ (par s ta θ).x) (κ c) ((par s ta θ).d c))) else 0 := by
      intro θ
      have hθ : ∀ e, ((E (θ, e)).i = i ∧ (E (θ, e)).j = j) ↔ θ.1 = ⟨(i, j), hij⟩ := fun e => by
        rw [Ei, Ej, Subtype.ext_iff, Prod.ext_iff]
      simp only [hθ]
      split
      · exact transfer φ (par s ta θ) (x θ) f
      · simp
    rw [Finset.sum_congr rfl fun θ _ => a1 θ, Fintype.sum_prod_type,
      Finset.sum_eq_single ⟨(i, j), hij⟩ (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
    rw [Fintype.sum_prod_type]
    have a2 : ∀ l : Fin u, (∑ q : Bool × ZMod p, ∑ c,
        (orb (pr φ) f (vec (par s ta (⟨(i, j), hij⟩, l, q)).σ (κ (par s ta (⟨(i, j), hij⟩, l, q)).x) (κ c) 0)
            (vec (par s ta (⟨(i, j), hij⟩, l, q)).σ (κ (par s ta (⟨(i, j), hij⟩, l, q)).x) (κ c)
              ((par s ta (⟨(i, j), hij⟩, l, q)).d c + (par s ta (⟨(i, j), hij⟩, l, q)).η)) -
          orb (pr φ) f (vec (par s ta (⟨(i, j), hij⟩, l, q)).σ (κ (par s ta (⟨(i, j), hij⟩, l, q)).x) (κ c) 0)
            (vec (par s ta (⟨(i, j), hij⟩, l, q)).σ (κ (par s ta (⟨(i, j), hij⟩, l, q)).x) (κ c)
              ((par s ta (⟨(i, j), hij⟩, l, q)).d c)))) =
        ∑ a, ∑ b, EE φ f a b (WW s ta i j l a) - ∑ a, ∑ b, EE φ f a b (GG s i j l a + HH s i j l b) := by
      intro l
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [par, Bool.false_eq_true, ite_true, ite_false, vec]
      have b1 : ∀ a b : ZMod p, GG s i j l a + HH s i j l b + (WW s ta i j l a - GG s i j l a) =
        HH s i j l b + WW s ta i j l a := fun a b => by abel
      have b2 : ∀ a b : ZMod p, HH s i j l b + WW s ta i j l a + -HH s i j l b = WW s ta i j l a := fun a b => by abel
      simp only [b1, b2]
      rw [Finset.sum_comm]
      simp only [EE, Finset.sum_sub_distrib]
      ring
    rw [Finset.sum_congr rfl fun l _ => a2 l, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_congr rfl fun l _ => sum_EE h1 f fun a _ => WW s ta i j l a, Finset.sum_comm,
        Finset.sum_comm (s := univ (α := Fin u))]
      refine Finset.sum_congr rfl fun v _ => ?_
      exact Function.Bijective.sum_comp (rot_bij (φ v.1.1)) fun l => f v (v + (0, (s j - s i) • zz s ta l))
    · exact Finset.sum_congr rfl fun l _ => sum_EE h1 f fun a b => GG s i j l a + HH s i j l b
  have h2 := sum_rows hs hij.ne f
  have h0' : ∑ q : ((K × K) × T6 K) × ((K × K) × T6 K), f (X s i q + H.phi i q) (X s j q + H.phi j q) = _ := h0
  rw [del, tr, h2] at h0'
  linarith

end Base

end Every
