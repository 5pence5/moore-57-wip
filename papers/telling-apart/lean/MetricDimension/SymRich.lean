import MetricDimension.GroupMixing

/-! **Symmetric groups have no small spaces of functions**: a nonzero space of functions on `S_m`, closed under right translations and
orthogonal to the functions of the sign, has dimension at least `m / 4`. There are `2 ^ (m / 4)` commuting even permutations of order
two; on a smaller space two of them act in the same way, so the alternating group acts trivially. -/

open Finset Module Equiv

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MetricDimension

section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

lemma rt_mul (a b : G) (f : Fn G) : rt (a * b) f = rt a (rt b f) := by ext g; simp [mul_assoc]
lemma rt_one (f : Fn G) : rt (1 : G) f = f := by ext g; simp

lemma rt_adj (a : G) (f h : Fn G) : inner ℝ (rt a f) h = inner ℝ f (rt a⁻¹ h) := by
  rw [ip, ip]
  refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun g => ?_
  simp

/-- Commuting elements of order two, more than `2 ^ dim W` of them: two of them act in the same way on `W`. -/
lemma same_action {k : ℕ} (e : (Fin k → Bool) → G) (sq : ∀ b, e b * e b = 1) (cm : ∀ b b', e b * e b' = e b' * e b)
    (W : Submodule ℝ (Fn G)) (hW : ∀ h, ∀ f ∈ W, rt h f ∈ W) (d : finrank ℝ W < k) :
    ∃ b b', b ≠ b' ∧ ∀ f ∈ W, rt (e b) f = rt (e b') f := by
  classical
  let R : (Fin k → Bool) → W →ₗ[ℝ] W := fun b => (rt (e b)).restrict (hW (e b))
  have Rv : ∀ b (x : W), ((R b x : W) : Fn G) = rt (e b) x := fun _ _ => rfl
  have R2 : ∀ b x, R b (R b x) = x := fun b x => Subtype.ext (by rw [Rv, Rv, ← rt_mul, sq, rt_one])
  have Rs : ∀ b, (R b).IsSymmetric := fun b x y => by
    show inner ℝ (rt (e b) (x : Fn G)) (y : Fn G) = inner ℝ (x : Fn G) (rt (e b) (y : Fn G))
    rw [rt_adj, inv_eq_of_mul_eq_one_left (sq b)]
  have Rc : Pairwise (Function.onFun Commute R) := fun b b' _ => by
    refine LinearMap.ext fun x => Subtype.ext ?_
    show rt (e b) (rt (e b') (x : Fn G)) = rt (e b') (rt (e b) (x : Fn G))
    rw [← rt_mul, ← rt_mul, cm]
  let V : ((Fin k → Bool) → ℝ) → Submodule ℝ W := fun α => ⨅ j, Module.End.eigenspace (R j) (α j)
  have ind : iSupIndep V := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces Rs).independent
  have top : ⨆ α, V α = ⊤ := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute Rs Rc
  haveI : Fintype {α // V α ≠ ⊥} := ind.fintypeNeBotOfFiniteDimensional
  have cs := ind.subtype_ne_bot_le_finrank
  have sg : ∀ α, V α ≠ ⊥ → ∀ b, α b = 1 ∨ α b = -1 := fun α hα b => by
    obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα
    have h1 : R b x = α b • x := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx b)
    have h2 := R2 b x
    rw [h1, map_smul, h1, smul_smul] at h2
    have : (α b * α b - 1) • x = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    have := (smul_eq_zero.mp this).resolve_right x0
    exact mul_self_eq_one_iff.mp (by linarith)
  let σ : (Fin k → Bool) → ({α // V α ≠ ⊥} → Bool) := fun b α => decide (α.1 b = 1)
  obtain ⟨b, b', ne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt σ (by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by norm_num) (cs.trans_lt d))
  refine ⟨b, b', ne, fun f hf => ?_⟩
  have le : ⨆ α, V α ≤ LinearMap.ker (R b - R b') := iSup_le fun α x hx => by
    by_cases c : V α = ⊥
    · rw [c, Submodule.mem_bot] at hx; rw [hx]; exact Submodule.zero_mem _
    have h1 : ∀ b, R b x = α b • x := fun b => Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx b)
    have q := congrFun h ⟨α, c⟩
    simp only [σ, decide_eq_decide] at q
    have : α b = α b' := by
      rcases sg α c b with r | r <;> rcases sg α c b' with r' | r'
      · rw [r, r']
      · exact absurd (q.mp r) (by rw [r']; norm_num)
      · exact absurd (q.mpr r') (by rw [r]; norm_num)
      · rw [r, r']
    rw [LinearMap.mem_ker, LinearMap.sub_apply, h1, h1, this, sub_self]
  rw [top] at le
  have := le (Submodule.mem_top (x := (⟨f, hf⟩ : W)))
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
  exact congrArg Subtype.val this

end

/-- The sign, as a class. -/
def sgc {m : ℕ} (x : Perm (Fin m)) : Bool := decide (Perm.sign x = -1)

lemma sgc_mul {m : ℕ} (x y : Perm (Fin m)) : sgc (x * y) = (sgc x ^^ sgc y) := by
  unfold sgc; rw [map_mul]
  rcases Int.units_eq_one_or (Perm.sign x) with a | a <;> rcases Int.units_eq_one_or (Perm.sign y) with b | b <;> rw [a, b] <;> decide

theorem sym_rich {m : ℕ} (hm : 5 ≤ m) : Rich (sgc (m := m)) (m / 4) := by
  classical
  intro W W0 Wz hW
  by_contra lt
  push Not at lt
  set k := m / 4 with hk
  -- the permutations
  let em : Fin k × Fin 4 ↪ Fin m := ⟨fun x => ⟨4 * x.1 + x.2, by have := x.1.2; have := x.2.2; omega⟩, fun x y e => by
    have e : 4 * (x.1 : ℕ) + x.2 = 4 * y.1 + y.2 := congrArg Fin.val e
    have := x.2.2; have := y.2.2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  let c : Perm (Fin 4) := ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩
  have c4 : c * c * (c * c) = 1 := by decide
  have c2 : c * c ≠ 1 := by decide
  let pr : (Fin k → Perm (Fin 4)) → Perm (Fin k × Fin 4) := fun s => Equiv.prodShear (Equiv.refl _) s
  have pm : ∀ s t, pr s * pr t = pr (s * t) := fun s t => by ext x <;> rfl
  let ψ := Perm.viaEmbeddingHom em
  let y : (Fin k → Bool) → Perm (Fin m) := fun b => ψ (pr fun i => if b i then c else 1)
  let e : (Fin k → Bool) → Perm (Fin m) := fun b => y b * y b
  have ee : ∀ b, e b = ψ (pr fun i => if b i then c * c else 1) := fun b => by
    simp only [e, y]; rw [← map_mul, pm]; congr 2; funext i
    simp only [Pi.mul_apply]; split_ifs <;> simp
  have e1 : ∀ b b', e b * e b' = ψ (pr fun i => if b i ^^ b' i then c * c else 1) := fun b b' => by
    rw [ee, ee, ← map_mul, pm]; congr 2; funext i
    simp only [Pi.mul_apply]; cases b i <;> cases b' i <;> simp [c4]
  obtain ⟨b, b', ne, h⟩ := same_action e (fun b => by
      rw [e1]; have : (fun i => if b i ^^ b i then c * c else 1) = (1 : Fin k → Perm (Fin 4)) := by funext i; simp
      rw [this]; have : pr 1 = 1 := by ext x <;> rfl
      rw [this, map_one]) (fun b b' => by
      rw [e1, e1]; congr 2; funext i; rw [Bool.xor_comm]) W hW lt
  -- the permutations that act trivially
  let N : Subgroup (Perm (Fin m)) := {
    carrier := {h | ∀ f ∈ W, rt h f = f}
    mul_mem' := fun {a b} ha hb f hf => by rw [rt_mul, hb f hf, ha f hf]
    one_mem' := fun f _ => rt_one f
    inv_mem' := fun {a} ha f hf => by
      have := ha (rt a⁻¹ f) (hW _ f hf)
      rwa [← rt_mul, mul_inv_cancel, rt_one, eq_comm] at this }
  haveI : N.Normal := ⟨fun h hh g f hf => by
    show rt (g * h * g⁻¹) f = f
    rw [rt_mul, rt_mul, hh _ (hW _ f hf), ← rt_mul, mul_inv_cancel, rt_one]⟩
  have even : ∀ b, e b ∈ alternatingGroup (Fin m) := fun b => by
    rw [Perm.mem_alternatingGroup, map_mul]; exact Int.units_mul_self _
  have inN : (e b)⁻¹ * e b' ∈ N := fun f hf => by
    rw [rt_mul, ← h f hf, ← rt_mul, inv_mul_cancel, rt_one]
  have nt : (e b)⁻¹ * e b' ≠ 1 := fun q => ne (by
    have q : e b = e b' := by rwa [inv_mul_eq_one] at q
    rw [ee, ee] at q
    have q := Perm.viaEmbeddingHom_injective em q
    funext i
    have q := fun r => congrArg (fun z : Perm (Fin k × Fin 4) => (z (i, r)).2) q
    have q : ∀ r, (if b i then c * c else 1) r = (if b' i then c * c else 1) r := q
    have q := Equiv.ext q
    cases r : b i <;> cases r' : b' i <;> simp only [r, r', if_true, Bool.false_eq_true, if_false] at q
    · rfl
    · exact absurd q.symm c2
    · exact absurd q c2
    · rfl)
  have all : N.subgroupOf (alternatingGroup (Fin m)) = ⊤ := by
    refine (alternatingGroup.normal_subgroup_eq_bot_or_eq_top (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hm)).resolve_left fun q => nt ?_
    have : (⟨(e b)⁻¹ * e b', mul_mem (inv_mem (even b)) (even b')⟩ : alternatingGroup (Fin m)) ∈ N.subgroupOf (alternatingGroup (Fin m)) :=
      Subgroup.mem_subgroupOf.mpr inN
    rw [q, Subgroup.mem_bot] at this
    exact congrArg Subtype.val this
  refine W0 (Submodule.eq_bot_iff _ |>.mpr fun f hf => ?_)
  ext g
  have z := Wz hf (sgc g)
  have cst : ∀ g', sgc g' = sgc g → f g' = f g := fun g' hg => by
    have ev : g⁻¹ * g' ∈ alternatingGroup (Fin m) := by
      rw [Perm.mem_alternatingGroup, map_mul, map_inv]
      unfold sgc at hg
      rw [decide_eq_decide] at hg
      rcases Int.units_eq_one_or (Perm.sign g) with a | a <;> rcases Int.units_eq_one_or (Perm.sign g') with b | b
      · rw [a, b]; rfl
      · exact absurd (hg.mp b) (by rw [a]; decide)
      · exact absurd (hg.mpr a) (by rw [b]; decide)
      · rw [a, b]; rfl
    have : (⟨_, ev⟩ : alternatingGroup (Fin m)) ∈ N.subgroupOf (alternatingGroup (Fin m)) := by rw [all]; trivial
    have := congrArg (fun z : Fn (Perm (Fin m)) => z g) (Subgroup.mem_subgroupOf.mp this f hf)
    simpa using this
  have : ∀ g', (if sgc g' = sgc g then f g' else 0) = if sgc g' = sgc g then f g else 0 := fun g' => by
    split_ifs with r
    · exact cst g' r
    · rfl
  rw [sum_congr rfl fun g' _ => this g', ← sum_filter, sum_const, nsmul_eq_mul] at z
  refine (mul_eq_zero.mp z).resolve_left ?_
  have : 0 < (univ.filter fun g' => sgc g' = sgc g).card := card_pos.mpr ⟨g, by simp⟩
  exact_mod_cast this.ne'

end MetricDimension
