/-
The two exchanges of a transfer, written with coordinates, and the choice of their free vectors
one transfer at a time.
-/
import Every.Exchange

open Finset
set_option linter.unusedSectionVars false

namespace Every

variable {p : ℕ} [Fact p.Prime] {K T I Θ : Type} [Field K] [Algebra (ZMod p) K]
  [AddCommGroup T] [Module K T]

local notation "κ" => algebraMap (ZMod p) K

/-- A vector with coordinate `x` across the line, `y` along the line, and `t` in `T`. -/
def vec (σ : Bool) (x y : K) (t : T) : (K × K) × T := (if σ then (y, x) else (x, y), t)

theorem vec_inj {σ : Bool} {x y x' y' : K} {t t' : T} (h : vec σ x y t = vec σ x' y' t') :
    x = x' ∧ y = y' ∧ t = t' := by
  cases σ <;> simp [vec] at h <;> tauto

theorem vec_add (σ : Bool) (x y x' y' : K) (t t' : T) :
    vec σ x y t + vec σ x' y' t' = vec σ (x + x') (y + y') (t + t') := by cases σ <;> simp [vec]
theorem vec_sub (σ : Bool) (x y x' y' : K) (t t' : T) :
    vec σ x y t - vec σ x' y' t' = vec σ (x - x') (y - y') (t - t') := by cases σ <;> simp [vec]
theorem vec_smul (σ : Bool) (k x y : K) (t : T) :
    k • vec σ x y t = vec σ (k * x) (k * y) (k • t) := by cases σ <;> simp [vec]

/-- The projection to `F_p × F_p`. -/
def pr (φ : K →ₗ[ZMod p] ZMod p) : (K × K) × T →+ ZMod p × ZMod p where
  toFun v := (φ v.1.1, φ v.1.2)
  map_zero' := by simp
  map_add' := by simp

theorem phi_mul (φ : K →ₗ[ZMod p] ZMod p) (k : K) (c : ZMod p) : φ (k * κ c) = c * φ k := by
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- The data of a transfer: branches, direction and position of the line, tokens `d`, shift `η`. -/
structure Par (p : ℕ) (T I : Type) where
  i : I
  j : I
  σ : Bool
  x : ZMod p
  d : ZMod p → T
  η : T

variable (K) in
/-- The two exchanges of a transfer with free vectors `h`, `a`, `b`. -/
def ex (τ : Par p T I) (f : T × T × T) :
    Bool → Ex ((K × K) × T) I (ZMod p)
  | false => ⟨τ.i, τ.j, vec τ.σ (κ τ.x - 1) 0 f.2.1,
      fun c => vec τ.σ (κ τ.x) (κ c) (κ c • f.1 - τ.d c),
      fun c => vec τ.σ (κ τ.x) (κ c) (κ c • f.1), vec τ.σ 0 1 f.1, Equiv.addRight 1, 0⟩
  | true => ⟨τ.i, τ.j, vec τ.σ (κ τ.x - 1) 0 f.2.2,
      fun c => vec τ.σ (κ τ.x) (κ c) (κ c • (f.1 - τ.η) - f.1 - τ.d c),
      fun c => vec τ.σ (κ τ.x) (κ c + 1) (κ c • (f.1 - τ.η)), vec τ.σ 0 (-1) (τ.η - f.1),
      Equiv.addRight (-1), 0⟩

def Par.r (s : I → K) (τ : Par p T I) : K := (s τ.i - s τ.j)⁻¹

variable (s : I → K) (τ : Par p T I) (f : T × T × T)

theorem cl_fn (y : K) : (ex K τ f false).cl s none y =
    vec τ.σ (-τ.r s) y (τ.r s • f.2.1 + y • f.1) := by
  simp only [Ex.cl, Ex.ctr, Ex.vc, ex, rowOf, vec_sub, vec_smul, vec_add, Par.r, map_zero, zero_smul]
  congr 1 <;> first | ring | simp

theorem cl_fs (c : ZMod p) (y : K) : (ex K τ f false).cl s (some c) y =
    vec τ.σ (y - τ.r s) ((y - τ.r s) * κ c)
      ((τ.r s - y) • f.2.1 + ((y - τ.r s) * κ c) • f.1 - y • τ.d c) := by
  simp only [Ex.cl, Ex.ctr, Ex.vc, ex, rowOf, vec_sub, vec_smul, vec_add, Par.r]
  congr 1
  · ring
  · ring
  · simp only [smul_sub, smul_smul, sub_smul, sub_mul]; abel

theorem cl_tn (y : K) : (ex K τ f true).cl s none y =
    vec τ.σ (-τ.r s) (-τ.r s - y) (τ.r s • f.2.2 + y • (τ.η - f.1)) := by
  simp only [Ex.cl, Ex.ctr, Ex.vc, ex, rowOf, vec_sub, vec_smul, vec_add, Par.r, map_zero, zero_smul]
  congr 1 <;> first | ring | simp

theorem cl_ts (c : ZMod p) (y : K) : (ex K τ f true).cl s (some c) y =
    vec τ.σ (y - τ.r s) ((y - τ.r s) * κ c - τ.r s)
      ((τ.r s - y) • f.2.2 + ((y - τ.r s) * κ c) • (f.1 - τ.η) - y • f.1 - y • τ.d c) := by
  simp only [Ex.cl, Ex.ctr, Ex.vc, ex, rowOf, vec_sub, vec_smul, vec_add, Par.r]
  congr 1
  · ring
  · ring
  · simp only [smul_sub, smul_smul, sub_smul, sub_mul]; abel

/-- A shear meets each element of `K × K` at most once. -/
theorem cl_once (e : Bool) (o : Option (ZMod p)) {y y' : K}
    (h : ((ex K τ f e).cl s o y).1 = ((ex K τ f e).cl s o y').1) : y = y' := by
  cases e <;> rcases o with _ | c <;>
    simp only [cl_fn, cl_fs, cl_tn, cl_ts, vec] at h <;> cases hσ : τ.σ <;> simp [hσ] at h <;>
    first | exact h | exact h.1 | exact h.2

theorem r_ne {s : I → K} (hs : Function.Injective s) {τ : Par p T I} (h : τ.i ≠ τ.j) : τ.r s ≠ 0 :=
  inv_ne_zero fun e => h (hs (sub_eq_zero.1 e))

theorem kinj {c c' : ZMod p} (h : κ c = κ c') : c = c' := (algebraMap (ZMod p) K).injective h

/-- A single exchange always works. -/
theorem ex_ok (φ : K →ₗ[ZMod p] ZMod p) (hs : Function.Injective s) (hij : τ.i ≠ τ.j)
    (hd : Function.Injective τ.d) (e : Bool) : (ex K τ f e).Ok s (pr φ) := by
  have r0 := r_ne hs hij
  have hx : ∀ (k k' u : K) (c : ZMod p) (t t' : T), (u = 1 ∨ u = -1) →
      pr φ (k • vec τ.σ 1 (κ c) t) = pr φ (k' • vec τ.σ 0 u t') → pr φ (k' • vec τ.σ 0 u t') = 0 := by
    intro k k' u c t t' hu h
    rw [← h]
    have hk : φ k = 0 := by
      cases hσ : τ.σ <;> simp [hσ, pr, vec] at h
      · exact h.1
      · exact h.2
    cases hσ : τ.σ <;> simp [pr, vec, phi_mul, hk]
  cases e
  · refine ⟨fun c => ?_, fun c => ⟨κ c, ?_⟩, fun c k k' h => ?_, fun c y y' h => ?_, fun c c' y y' h => ?_⟩
    · simp only [ex, vec_add, Equiv.coe_addRight, map_add, map_one, add_smul, one_smul, add_zero]
    · simp [ex, vec_add, vec_smul]
    · have e1 : (ex K τ f false).A c - (ex K τ f false).a = vec τ.σ 1 (κ c) (κ c • f.1 - τ.d c - f.2.1) := by
        simp only [ex, vec_sub]; congr 1 <;> ring
      rw [e1] at h
      exact hx _ _ _ _ _ _ (.inl rfl) h
    · rw [cl_fs, cl_fn] at h
      have : y = 0 := by linear_combination (vec_inj h).1
      rw [this, zero_smul]
    · rw [cl_fs, cl_fs] at h
      obtain ⟨h1, h2, h3⟩ := vec_inj h
      have hy : y = y' := by linear_combination h1
      subst hy
      by_cases h0 : y - τ.r s = 0
      · have h4 : τ.r s - y = 0 := by linear_combination -h0
        have h5 : y ≠ 0 := by intro h; rw [h] at h4; simp [r0] at h4
        simp only [h0, h4, zero_mul, zero_smul, zero_add, zero_sub, neg_inj] at h3
        exact hd (smul_right_injective T h5 h3)
      · exact kinj (mul_left_cancel₀ h0 h2)
  · refine ⟨fun c => ?_, fun c => ⟨-κ c, ?_⟩, fun c k k' h => ?_, fun c y y' h => ?_, fun c c' y y' h => ?_⟩
    · simp only [ex, vec_add, Equiv.coe_addRight, map_add, map_neg, map_one]
      congr 1
      · ring
      · ring
      · simp only [add_smul, neg_smul, one_smul, smul_sub]; abel
    · simp only [ex, vec_add, vec_smul, map_zero, zero_smul]
      congr 1
      · ring
      · ring
      · simp only [neg_smul, smul_sub]; abel
    · have e1 : (ex K τ f true).A c - (ex K τ f true).a =
          vec τ.σ 1 (κ c) (κ c • (f.1 - τ.η) - f.1 - τ.d c - f.2.2) := by
        simp only [ex, vec_sub]; congr 1 <;> ring
      rw [e1] at h
      exact hx _ _ _ _ _ _ (.inr rfl) h
    · rw [cl_ts, cl_tn] at h
      have : y = 0 := by linear_combination (vec_inj h).1
      rw [this, zero_smul]
    · rw [cl_ts, cl_ts] at h
      obtain ⟨h1, h2, h3⟩ := vec_inj h
      have hy : y = y' := by linear_combination h1
      subst hy
      by_cases h0 : y - τ.r s = 0
      · have h4 : τ.r s - y = 0 := by linear_combination -h0
        have h5 : y ≠ 0 := by intro h; rw [h] at h4; simp [r0] at h4
        simp only [h0, h4, zero_mul, zero_smul, zero_add, zero_sub, sub_right_inj] at h3
        exact hd (smul_right_injective T h5 h3)
      · exact kinj (mul_left_cancel₀ h0 (sub_left_injective h2))

/-- The classes with `K × K`-part zero are the token classes. -/
theorem zero_class (hs : Function.Injective s) (hij : τ.i ≠ τ.j) (e : Bool) (o) (y : K)
    (h : ((ex K τ f e).cl s o y).1 = 0) :
    ∃ c, o = some c ∧ ((ex K τ f e).cl s o y).2 = -(τ.r s • τ.d c) := by
  have r0 := r_ne hs hij
  have hv : ∀ (x y : K) (t : T), (vec τ.σ x y t).1 = 0 → x = 0 ∧ y = 0 := by
    intro x y t h; cases hσ : τ.σ <;> simp [hσ, vec] at h <;> tauto
  cases e <;> rcases o with _ | c
  · rw [cl_fn] at h; exact absurd (hv _ _ _ h).1 (neg_ne_zero.2 r0)
  · rw [cl_fs] at h ⊢
    have h1 : y = τ.r s := sub_eq_zero.1 (hv _ _ _ h).1
    exact ⟨c, rfl, by simp [vec, h1]⟩
  · rw [cl_tn] at h; exact absurd (hv _ _ _ h).1 (neg_ne_zero.2 r0)
  · rw [cl_ts] at h
    obtain ⟨h1, h2⟩ := hv _ _ _ h
    rw [h1] at h2; simp [r0] at h2

/-! ### The choice -/

theorem avoid {A O : Type} [Fintype A] [Fintype O] [Fintype T] (C : O → K → (K × K) × T)
    (hC : ∀ o y y', (C o y).1 = (C o y').1 → y = y') (D : A → T → (K × K) × T)
    (h1 : ∀ a t t', (D a t).1 = (D a t').1) (h2 : ∀ a t t', (D a t).2 = (D a t').2 → t = t')
    (hc : Fintype.card A * Fintype.card O < Fintype.card T) : ∃ t, ∀ a o y, D a t ≠ C o y := by
  classical
  by_contra hn
  push Not at hn
  choose a o y h using hn
  have : Function.Injective fun t => (a t, o t) := by
    intro t t' e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have h3 := h t
    have h4 := h t'
    rw [← e1, ← e2] at h4
    have h5 : y t = y t' := hC (o t) _ _ (by rw [← h3, ← h4]; exact h1 _ _ _)
    exact h2 (a t) _ _ (by rw [h3, h4, h5])
  have := Fintype.card_le_of_injective _ this
  rw [Fintype.card_prod] at this
  omega

/-- No common class. -/
def Far (E E' : Ex ((K × K) × T) I (ZMod p)) : Prop := ∀ o o' (y y' : K), E.cl s o y ≠ E'.cl s o' y'

variable [Fintype Θ] [Fintype K] [Fintype T]

theorem extend (π : Θ → Par p T I) (hs : Function.Injective s) (hij : ∀ θ, (π θ).i ≠ (π θ).j)
    (tk : ∀ θ θ' c c', (π θ).r s • (π θ).d c = (π θ').r s • (π θ').d c' → θ = θ' ∧ c = c')
    (hc : Fintype.card K * (p + 1) * (Fintype.card Θ * (2 * (p + 1))) < Fintype.card T)
    (x : Θ → T × T × T) (θ : Θ) : ∃ f : T × T × T, Far s (ex K (π θ) f false) (ex K (π θ) f true) ∧
      ∀ θ', θ' ≠ θ → ∀ e e', Far s (ex K (π θ) f e) (ex K (π θ') (x θ') e') := by
  classical
  let O := Θ × Bool × Option (ZMod p)
  have cO : Fintype.card O = Fintype.card Θ * (2 * (p + 1)) := by simp [O, ZMod.card]
  have cK : p ≤ Fintype.card K * (p + 1) :=
    (Nat.le_succ p).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  let C : O → K → (K × K) × T := fun o y => (ex K (π o.1) (x o.1) o.2.1).cl s o.2.2 y
  have hC : ∀ o y y', (C o y).1 = (C o y').1 → y = y' := fun o y y' h => cl_once s _ _ _ _ h
  have r0 := r_ne hs (hij θ)
  obtain ⟨h, hh⟩ := avoid (A := ZMod p) C hC
    (fun c t => vec (π θ).σ 0 (-(π θ).r s) (-((π θ).r s • t) - (π θ).r s • (π θ).d c))
    (fun _ _ _ => rfl) (fun c t t' h => by
      simp only [vec, sub_left_inj, neg_inj] at h; exact smul_right_injective T r0 h)
    (by rw [cO, ZMod.card]; exact (Nat.mul_le_mul_right _ cK).trans_lt hc)
  let A := {q : K × Option (ZMod p) // q.2 ≠ none → q.1 ≠ (π θ).r s}
  have cA : Fintype.card A ≤ Fintype.card K * (p + 1) := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp [ZMod.card]
  have step : ∀ (e : Bool) (F : T → T × T × T) (C : O → K → (K × K) × T)
      (_ : ∀ o y y', (C o y).1 = (C o y').1 → y = y')
      (_ : ∀ t, (F t).1 = h ∧ (if e then (F t).2.2 else (F t).2.1) = t),
      ∃ t, ∀ (q : A) o y, (ex K (π θ) (F t) e).cl s q.1.2 q.1.1 ≠ C o y := by
    intro e F C hC hF
    refine avoid (A := A) C hC (fun q t => (ex K (π θ) (F t) e).cl s q.1.2 q.1.1) ?_ ?_
      ((Nat.mul_le_mul_right _ cA).trans_lt (cO ▸ hc))
    · rintro ⟨⟨y, o⟩, hq⟩ t t'
      cases e <;> rcases o with _ | c <;> simp only [cl_fn, cl_fs, cl_tn, cl_ts, vec]
    · rintro ⟨⟨y, o⟩, hq⟩ t t' e1
      have hy : o ≠ none → (π θ).r s - y ≠ 0 := fun h h' => hq h (sub_eq_zero.1 h').symm
      cases e <;> rcases o with _ | c <;>
        simp only [cl_fn, cl_fs, cl_tn, cl_ts, vec, (hF _).1, add_left_inj, sub_left_inj] at e1
      · have := smul_right_injective T r0 e1
        have a1 := (hF t).2; have a2 := (hF t').2; simp at a1 a2; rw [← a1, ← a2, this]
      · have := smul_right_injective T (hy (by simp)) e1
        have a1 := (hF t).2; have a2 := (hF t').2; simp at a1 a2; rw [← a1, ← a2, this]
      · have := smul_right_injective T r0 e1
        have a1 := (hF t).2; have a2 := (hF t').2; simp at a1 a2; rw [← a1, ← a2, this]
      · have := smul_right_injective T (hy (by simp)) e1
        have a1 := (hF t).2; have a2 := (hF t').2; simp at a1 a2; rw [← a1, ← a2, this]
  obtain ⟨a, ha⟩ := step false (fun t => (h, t, 0)) C hC (fun t => by simp)
  let C' : O → K → (K × K) × T := fun o y =>
    if o.1 = θ then (ex K (π θ) (h, a, 0) false).cl s o.2.2 y else C o y
  have hC' : ∀ o y y', (C' o y).1 = (C' o y').1 → y = y' := by
    intro o y y' h
    by_cases ho : o.1 = θ
    · simp only [C', ho, ite_true] at h; exact cl_once s _ _ _ _ h
    · simp only [C', ho, ite_false] at h; exact hC _ _ _ h
  obtain ⟨b, hb⟩ := step true (fun t => (h, a, t)) C' hC' (fun t => by simp)
  have f0 : ∀ o y, (ex K (π θ) (h, a, b) false).cl s o y = (ex K (π θ) (h, a, 0) false).cl s o y :=
    fun _ _ => rfl
  have last : ∀ c, (ex K (π θ) (h, a, b) true).cl s (some c) ((π θ).r s) =
      vec (π θ).σ 0 (-(π θ).r s) (-((π θ).r s • h) - (π θ).r s • (π θ).d c) := by
    intro c; rw [cl_ts]; simp
  refine ⟨(h, a, b), ?_, ?_⟩
  · intro o o' y y' e
    by_cases hq : o' ≠ none → y' ≠ (π θ).r s
    · refine hb ⟨(y', o'), hq⟩ (θ, false, o) y ?_
      simp only [C', ite_true]; exact e.symm
    · push Not at hq
      obtain ⟨h1, rfl⟩ := hq
      obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.1 h1
      rw [last] at e
      rcases o with _ | c'
      · rw [cl_fn] at e; exact r0 (neg_eq_zero.1 (vec_inj e).1)
      · rw [cl_fs] at e
        obtain ⟨e1, e2, -⟩ := vec_inj e
        rw [e1, zero_mul] at e2; exact r0 (neg_eq_zero.1 e2.symm)
  · intro θ' hθ e e' o o' y y' he
    by_cases hq : o ≠ none → y ≠ (π θ).r s
    · cases e
      · exact ha ⟨(y, o), hq⟩ (θ', e', o') y' he
      · refine hb ⟨(y, o), hq⟩ (θ', e', o') y' ?_
        simp only [C', hθ, ite_false]; exact he
    · push Not at hq
      obtain ⟨h1, rfl⟩ := hq
      obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.1 h1
      cases e
      · have h2 : ((ex K (π θ') (x θ') e').cl s o' y').1 = 0 := by
          rw [← he, cl_fs]; cases hσ : (π θ).σ <;> simp [vec]
        obtain ⟨c', -, h4⟩ := zero_class s _ _ hs (hij θ') e' o' y' h2
        rw [← he, cl_fs] at h4
        simp only [vec, sub_self, zero_mul, zero_smul, zero_add, zero_sub, neg_inj] at h4
        exact hθ (tk _ _ _ _ h4).1.symm
      · rw [last] at he
        exact hh c (θ', e', o') y' he

theorem choose_all (π : Θ → Par p T I) (hs : Function.Injective s) (hij : ∀ θ, (π θ).i ≠ (π θ).j)
    (tk : ∀ θ θ' c c', (π θ).r s • (π θ).d c = (π θ').r s • (π θ').d c' → θ = θ' ∧ c = c')
    (hc : Fintype.card K * (p + 1) * (Fintype.card Θ * (2 * (p + 1))) < Fintype.card T) :
    ∃ x : Θ → T × T × T, ∀ (ξ ξ' : Θ × Bool) o o' (y y' : K),
      (ex K (π ξ.1) (x ξ.1) ξ.2).cl s o y = (ex K (π ξ'.1) (x ξ'.1) ξ'.2).cl s o' y' → ξ = ξ' := by
  classical
  have main : ∀ S : Finset Θ, ∃ x : Θ → T × T × T, ∀ θ ∈ S,
      Far s (ex K (π θ) (x θ) false) (ex K (π θ) (x θ) true) ∧
      ∀ θ' ∈ S, θ' ≠ θ → ∀ e e', Far s (ex K (π θ) (x θ) e) (ex K (π θ') (x θ') e') := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert θ S hθ ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨f, h1, h2⟩ := extend s π hs hij tk hc x θ
      have u : ∀ θ' ∈ S, Function.update x θ f θ' = x θ' := fun θ' h =>
        Function.update_of_ne (fun e : θ' = θ => hθ (e ▸ h)) _ _
      refine ⟨Function.update x θ f, fun θ₁ m₁ => ?_⟩
      rcases Finset.mem_insert.1 m₁ with rfl | m₁
      · refine ⟨by simpa using h1, fun θ₂ m₂ ne e e' => ?_⟩
        rcases Finset.mem_insert.1 m₂ with rfl | m₂
        · exact absurd rfl ne
        · rw [u _ m₂, Function.update_self]; exact h2 θ₂ ne e e'
      · rw [u _ m₁]
        refine ⟨(hx _ m₁).1, fun θ₂ m₂ ne e e' => ?_⟩
        rcases Finset.mem_insert.1 m₂ with rfl | m₂
        · rw [Function.update_self]
          exact fun o o' y y' he => h2 θ₁ ne.symm e' e o' o y' y he.symm
        · rw [u _ m₂]; exact (hx _ m₁).2 θ₂ m₂ ne e e'
  obtain ⟨x, hx⟩ := main univ
  refine ⟨x, ?_⟩
  rintro ⟨θ, e⟩ ⟨θ', e'⟩ o o' y y' h
  by_cases ht : θ' = θ
  · subst ht
    cases e <;> cases e'
    · rfl
    · exact absurd h ((hx θ' (mem_univ _)).1 o o' y y')
    · exact absurd h.symm ((hx θ' (mem_univ _)).1 o' o y' y)
    · rfl
  · exact absurd h ((hx θ (mem_univ _)).2 θ' (mem_univ _) ht e e' o o' y y')

end Every
