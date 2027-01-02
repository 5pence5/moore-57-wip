import Polygonal.Trig

/-! # The graph of frames -/
set_option linter.unusedSectionVars false
namespace Polygonal
open Finset
variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module R V]
variable {q : R}

@[simp] lemma step_self (e : ι → V) (i : ι) : step q e i i = - e i := by simp [step]
lemma step_ne (e : ι → V) {i j : ι} (h : j ≠ i) : step q e i j = e j + q • e i := by simp [step, h]

@[simp] lemma step_step (e : ι → V) (i : ι) : step q (step q e i) i = e := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [step_ne _ h, step_ne _ h, step_self]; simp

lemma step_comp (e : ι → V) (s : Equiv.Perm ι) (i : ι) :
    step q (e ∘ s) i = step q e (s i) ∘ s := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [step_ne _ h, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      step_ne _ (fun h' => h (s.injective h'))]

lemma step_li [Fintype ι] {e : ι → V} (he : LinearIndependent R e) (i : ι) :
    LinearIndependent R (step q e i) := by
  rw [Fintype.linearIndependent_iff] at he ⊢
  intro c hc
  have h1 : ∑ j, (if j = i then - c i + q * ∑ k ∈ univ.erase i, c k else c j) • e j = 0 := by
    rw [← hc, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
    rw [step_self, ite_eq_left rfl]
    have a1 : ∑ x ∈ univ.erase i, (if x = i then - c i + q * ∑ k ∈ univ.erase i, c k else c x) • e x
        = ∑ x ∈ univ.erase i, c x • e x :=
      sum_congr rfl fun x hx => by rw [ite_eq_right (ne_of_mem_erase hx)]
    have a2 : ∑ x ∈ univ.erase i, c x • step q e i x
        = ∑ x ∈ univ.erase i, c x • e x + (q * ∑ k ∈ univ.erase i, c k) • e i := by
      rw [mul_sum, sum_smul, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      rw [step_ne _ (ne_of_mem_erase hx), smul_add, smul_smul, mul_comm]
    rw [a1, a2, add_smul]
    simp only [neg_smul, smul_neg]; abel
  have h2 := he _ h1
  have h3 : ∀ j, j ≠ i → c j = 0 := fun j hj => by simpa [hj] using h2 j
  intro j
  by_cases hj : j = i
  · subst hj
    have := h2 j
    rw [ite_eq_left rfl, sum_eq_zero (fun k hk => h3 k (ne_of_mem_erase hk))] at this
    simpa using this
  · exact h3 j hj

lemma fr_li [Fintype ι] {e : ι → V} (he : LinearIndependent R e) (w : ℕ → ι) (n : ℕ) :
    LinearIndependent R (fr q e w n) := by
  induction n with
  | zero => exact he
  | succ n ih => exact step_li ih _

lemma fr_dp_map {B V' : Type*} [CommRing B] [AddCommGroup V'] [Module B V'] (σ : R →+* B)
    (f : V →ₛₗ[σ] V') (e : ι → V) (w : ℕ → ι) (n : ℕ) :
    (∀ j, f (fr q e w n j) = fr (σ q) (fun i => f (e i)) w n j) ∧
      f (dp q e w n) = dp (σ q) (fun i => f (e i)) w n := by
  induction n with
  | zero => simp [fr, dp]
  | succ n ih =>
    refine ⟨fun j => ?_, by simp only [dp, map_add, ih.1, ih.2]⟩
    simp only [fr]
    by_cases h : j = w n
    · subst h; simp [ih.1]
    · rw [step_ne _ h, step_ne _ h, map_add, LinearMap.map_smulₛₗ, ih.1, ih.1]

lemma dp_congr (e : ι → V) {w w' : ℕ → ι} {n : ℕ} (h : ∀ k < n, w k = w' k) :
    fr q e w n = fr q e w' n ∧ dp q e w n = dp q e w' n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun k hk => h k (by omega)
    simp only [fr, dp, h1, h2, h n (by omega), and_self]

/-- coefficients of the displacement -/
def cf (q : R) (w : ℕ → ι) (n : ℕ) (j : ι) : R := dp q (fun i => if i = j then (1 : R) else 0) w n

lemma dp_eq_sum [Fintype ι] (e : ι → V) (w : ℕ → ι) (n : ℕ) :
    dp q e w n = ∑ j, cf q w n j • e j := by
  have h1 := (fr_dp_map (q := q) (RingHom.id R) (Fintype.linearCombination R e)
    (fun i => Pi.single i (1 : R)) w n).2
  have h2 : (fun i => Fintype.linearCombination R e (Pi.single i (1 : R))) = e := by
    funext i; simp [Fintype.linearCombination_apply_single]
  rw [h2, Fintype.linearCombination_apply] at h1
  rw [RingHom.id_apply] at h1
  rw [← h1]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  have h3 := (fr_dp_map (q := q) (RingHom.id R) (LinearMap.proj (R := R) (φ := fun _ : ι => R) j)
    (fun i => Pi.single i (1 : R)) w n).2
  rw [RingHom.id_apply] at h3
  rw [LinearMap.proj_apply] at h3
  rw [h3]; unfold cf
  congr 1; funext i; simp [Pi.single_apply, eq_comm]

lemma cf_map {B : Type*} [CommRing B] (σ : R →+* B) (w : ℕ → ι) (n : ℕ) (j : ι) :
    σ (cf q w n j) = cf (σ q) w n j := by
  have := (fr_dp_map (q := q) σ σ.toSemilinearMap (fun i => if i = j then (1 : R) else 0) w n).2
  change σ _ = dp (σ q) (fun i => σ _) w n at this
  rw [cf, this, cf]
  congr 1; funext i; split_ifs <;> simp

/-- difference of two coefficients -/
lemma cf_sub (w : ℕ → ι) (n : ℕ) (a b : ι) :
    dp q (fun i => (if i = a then (1 : R) else 0) - if i = b then 1 else 0) w n
      = cf q w n a - cf q w n b := by
  let pr (k : ι) : (ι → R) →ₗ[R] R := LinearMap.proj (φ := fun _ : ι => R) k
  let f : (ι → R) →ₗ[R] R := pr a - pr b
  have h (g : (ι → R) →ₗ[R] R) := (fr_dp_map (q := q) (RingHom.id R) g
    (fun i => fun j => if i = j then (1 : R) else 0) w n).2
  have h1 := h f
  have h2 := h (pr a)
  have h3 := h (pr b)
  simp only [RingHom.id_apply, f, pr, LinearMap.sub_apply, LinearMap.proj_apply] at h1 h2 h3
  rw [← h1, h2, h3]; rfl

/-! ### The graph -/

/-- A vertex: a position and an unordered frame. -/
def Vtx (R ι : Type*) [CommRing R] : Type _ :=
  {p : (ι → R) × Set (ι → R) // ∃ e : ι → (ι → R), LinearIndependent R e ∧ Set.range e = p.2}

def mk (x : ι → R) (e : ι → (ι → R)) (he : LinearIndependent R e) : Vtx R ι :=
  ⟨(x, Set.range e), e, he, rfl⟩

lemma exists_mk (v : Vtx R ι) : ∃ x e he, v = mk x e he := by
  obtain ⟨⟨x, S⟩, e, he, h⟩ := v
  exact ⟨x, e, he, Subtype.ext (Prod.ext rfl h.symm)⟩

lemma mk_eq {x x' : ι → R} {e e' : ι → (ι → R)} {he he'} (h : mk x e he = mk x' e' he') : x = x' :=
  congrArg (fun v : Vtx R ι => v.1.1) h

lemma mk_congr {x x' : ι → R} {e e' : ι → (ι → R)} {he he'} (h : x = x')
    (h' : Set.range e = Set.range e') : mk x e he = mk x' e' he' :=
  Subtype.ext (Prod.ext h h')

lemma range_perm [Nontrivial R] {e e' : ι → (ι → R)} (he : LinearIndependent R e)
    (he' : LinearIndependent R e') (h : Set.range e = Set.range e') :
    ∃ s : Equiv.Perm ι, e' = e ∘ s := by
  have h1 : ∀ i, ∃ j, e j = e' i := fun i => by
    have : e' i ∈ Set.range e := h ▸ ⟨i, rfl⟩
    exact this
  choose s hs using h1
  have inj : Function.Injective s := fun a b hab => he'.injective (by rw [← hs, ← hs, hab])
  have surj : Function.Surjective s := fun j => by
    have : e j ∈ Set.range e' := h ▸ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := this
    exact ⟨i, he.injective (by rw [hs, hi])⟩
  exact ⟨Equiv.ofBijective s ⟨inj, surj⟩, funext fun i => (hs i).symm⟩

variable [Fintype ι] [Nontrivial R]

/-- The graph: move along an edge vector and reflect the others. -/
def G (q : R) (ι : Type*) [DecidableEq ι] [Fintype ι] : SimpleGraph (Vtx R ι) where
  Adj v v' := ∃ x e he i, v = mk x e he ∧ v' = mk (x - e i) (step q e i) (step_li he i)
  symm := ⟨by
    rintro _ _ ⟨x, e, he, i, rfl, rfl⟩
    exact ⟨_, _, step_li he i, i, rfl, mk_congr (by simp) (by simp)⟩⟩
  loopless := ⟨by
    rintro _ ⟨x, e, he, i, h1, h2⟩
    rw [h1] at h2
    have := mk_eq h2
    exact he.ne_zero i (sub_eq_self.1 this.symm)⟩

lemma adj_iff {x : ι → R} {e : ι → (ι → R)} {he} {v : Vtx R ι} :
    (G q ι).Adj (mk x e he) v ↔ ∃ i, v = mk (x - e i) (step q e i) (step_li he i) := by
  constructor
  · rintro ⟨x', e', he', i, h1, rfl⟩
    have h2 := mk_eq h1
    subst h2
    obtain ⟨s, rfl⟩ := range_perm he he' (congrArg (fun v : Vtx R ι => v.1.2) h1)
    refine ⟨s i, mk_congr rfl ?_⟩
    rw [step_comp]; exact s.surjective.range_comp _
  · rintro ⟨i, rfl⟩; exact ⟨x, e, he, i, rfl, rfl⟩

/-- vertex after `n` moves along `w` -/
def pt (q : R) (x : ι → R) (e : ι → (ι → R)) (he : LinearIndependent R e) (w : ℕ → ι) (n : ℕ) :
    Vtx R ι := mk (x - dp q e w n) (fr q e w n) (fr_li he w n)

lemma pt_zero (x : ι → R) (e : ι → (ι → R)) (he) (w : ℕ → ι) : pt q x e he w 0 = mk x e he :=
  mk_congr (by simp [dp]) rfl

lemma pt_succ (x : ι → R) (e : ι → (ι → R)) (he) (w : ℕ → ι) (n : ℕ) :
    pt q x e he w (n + 1) = mk (x - dp q e w n - fr q e w n (w n)) (step q (fr q e w n) (w n))
      (step_li (fr_li he w n) _) := mk_congr (by simp [dp, sub_sub]) rfl

lemma pt_adj (x : ι → R) (e : ι → (ι → R)) (he) (w : ℕ → ι) (n : ℕ) :
    (G q ι).Adj (pt q x e he w n) (pt q x e he w (n + 1)) :=
  adj_iff.2 ⟨w n, pt_succ ..⟩

lemma pt_congr (x : ι → R) (e : ι → (ι → R)) (he) {w w' : ℕ → ι} {n : ℕ}
    (h : ∀ k < n, w k = w' k) : pt q x e he w n = pt q x e he w' n := by
  obtain ⟨h1, h2⟩ := dp_congr (q := q) e h
  exact mk_congr (by rw [h2]) (by rw [h1])

lemma pt_ne (x : ι → R) (e : ι → (ι → R)) (he) (w : ℕ → ι) (n : ℕ)
    (h : pt q x e he w n ≠ pt q x e he w (n + 2)) : w n ≠ w (n + 1) := by
  intro h'
  apply h
  rw [show n + 2 = (n + 1) + 1 from rfl]
  refine mk_congr ?_ ?_
  · simp [dp, fr, ← h', ]
  · simp [fr, ← h']

/-- every walk is given by a word -/
lemma exists_word (c : ℕ → Vtx R ι) (hc : ∀ n, (G q ι).Adj (c n) (c (n + 1)))
    (x : ι → R) (e : ι → (ι → R)) (he) (h0 : c 0 = mk x e he) :
    ∃ w : ℕ → ι, ∀ n, c n = pt q x e he w n := by
  have hs : ∀ n (p : (ι → R) × (ι → (ι → R))), (∃ h, c n = mk p.1 p.2 h) →
      ∃ i, ∃ h, c (n + 1) = mk (p.1 - p.2 i) (step q p.2 i) h := by
    rintro n p ⟨h, hp⟩
    have := hc n
    rw [hp] at this
    obtain ⟨i, hi⟩ := adj_iff.1 this
    exact ⟨i, _, hi⟩
  have : Nonempty ι := ⟨(hs 0 (x, e) ⟨he, h0⟩).choose⟩
  choose! f hf using hs
  let S : ℕ → (ι → R) × (ι → (ι → R)) := fun n =>
    Nat.rec (x, e) (fun n p => (p.1 - p.2 (f n p), step q p.2 (f n p))) n
  have hS : ∀ n, ∃ h, c n = mk (S n).1 (S n).2 h := by
    intro n
    induction n with
    | zero => exact ⟨he, h0⟩
    | succ n ih => exact hf n _ ih
  refine ⟨fun n => f n (S n), fun n => ?_⟩
  have key : ∀ n, S n = (x - dp q e (fun n => f n (S n)) n, fr q e (fun n => f n (S n)) n) := by
    intro n
    induction n with
    | zero => simp [S, dp, fr]
    | succ n ih =>
      have : S (n + 1) = ((S n).1 - (S n).2 (f n (S n)), step q (S n).2 (f n (S n))) := rfl
      rw [this]
      simp only [dp, fr]
      have a := congrArg Prod.fst ih
      have b := congrArg Prod.snd ih
      dsimp only at a b
      rw [← b, ← sub_sub, ← a]
  obtain ⟨h, h'⟩ := hS n
  rw [h']
  have k := key n
  exact mk_congr (by rw [k]) (by rw [k])

/-- **Degree.** -/
theorem degree_eq [Finite R] [(G q ι).LocallyFinite] : (G q ι).IsRegularOfDegree (Fintype.card ι) := by
  intro v
  obtain ⟨x, e, he, rfl⟩ := exists_mk v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun i _ => mk (x - e i) (step q e i) (step_li he i))
  · intro i _; rw [SimpleGraph.mem_neighborFinset]; exact adj_iff.2 ⟨i, rfl⟩
  · intro i _ j _ h; exact he.injective (by simpa using mk_eq h)
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    obtain ⟨i, hi⟩ := adj_iff.1 hv
    exact ⟨i, mem_univ _, hi.symm⟩
end Polygonal
