import ExtremalCovers.Cubic.Named
import ExtremalCovers.Cubic.Bridge

/-! A finite test that proves that a named covering is a covering with the smallest possible new eigenvalues. -/

open Finset Polynomial SimpleGraph

namespace ExtremalCovers.Cubic

/-- ends of the walks of length `d` from `c` that never turn back, the first step avoiding the fibre of `v` -/
def ends (T : List (List ℕ)) (p : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, c => [c]
  | d + 1, v, c => ((T.getD c []).filter fun c' => p c' != v).flatMap fun c' => ends T p d (p c) c'

def tabB (n : ℕ) (f : ℕ → ℕ → Bool) (T : List (List ℕ)) : Bool :=
  (List.range n).all fun i => (T.getD i []).all (· < n) && (List.range n).all fun j =>
    (i != j && (f i j || f j i)) == (T.getD i []).contains j

def goodB (X : Item) (S T : List (List ℕ)) : Bool :=
  let p := fun k => X.P.getD k 0 % X.n
  tabB X.n X.g S && tabB X.N X.h T &&
  (List.range X.n).all (fun v => (S.getD v []).all fun u => (List.range (2 * X.m - 2)).all fun d =>
    !(ends S id d v u).contains v) &&
  (List.range X.N).all fun x =>
    let E := (T.getD x []).flatMap fun w => ends T p (X.m - 1) (p x) w
    decide E.Nodup && E.all fun y => (List.range X.N).all fun y' => p y' != p y || E.contains y'

def Raw (X : Item) : Prop :=
  (∀ x y, X.cover.Adj x y → X.base.Adj (X.proj x) (X.proj y)) ∧
  (∀ x v, X.base.Adj (X.proj x) v → ∃ y, X.proj y = v ∧ X.cover.Adj x y) ∧
  (∀ x y, X.cover.Adj x y → ∀ y', X.cover.Adj x y' → X.proj y = X.proj y' → y = y') ∧
  (∀ v, (Finset.univ.filter fun x => X.proj x = v).card = X.r) ∧
  (∀ v, (Finset.univ.filter fun w => X.base.Adj v w).card = 3) ∧
  (∀ i : Fin X.n, 0 < i.1 → ∃ j, j < i ∧ X.base.Adj j i) ∧ 2 ≤ X.m ∧ X.m ≤ 4

/-- the bound at each level, squared -/
def bound2 (m : ℕ) : ℝ := if m = 2 then 3 else if m = 3 then 5 else 6

variable {n N : ℕ}

lemma tab_iff {f : ℕ → ℕ → Bool} {T : List (List ℕ)} (h : tabB n f T = true) (i j : Fin n) :
    (ofB n f).Adj i j ↔ (j : ℕ) ∈ T.getD i [] := by
  simp only [tabB, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.and_eq_true] at h
  have := (h i i.2).2 j j.2
  rw [← List.contains_iff_mem, ← this]
  simp [ofB, Fin.ext_iff]

lemma ends_of_nb {V : Type*} [Fintype V] [DecidableEq V] {f : ℕ → ℕ → Bool} {T : List (List ℕ)} (h : tabB N f T = true)
    {P : Fin N → V} {p : ℕ → ℕ} {τ : V → ℕ} (hτ : Function.Injective τ) (hp : ∀ x : Fin N, p x = τ (P x)) :
    ∀ (d : ℕ) (v : V) (c y : Fin N), Nb (ofB N f) P d v c y → (y : ℕ) ∈ ends T p d (τ v) c := by
  intro d
  induction d with
  | zero => intro v c y h'; obtain rfl : c = y := h'; simp [ends]
  | succ d ih =>
    intro v c y h'
    obtain ⟨c', h1, h2, h3⟩ := h'
    simp only [ends, List.mem_flatMap, List.mem_filter, bne_iff_ne]
    refine ⟨c', ⟨(tab_iff h _ _).1 h1, ?_⟩, ?_⟩
    · rw [hp]; exact fun h4 => h2 (hτ h4)
    · rw [hp]; exact ih _ _ _ h3

lemma nb_of_ends {V : Type*} [Fintype V] [DecidableEq V] {f : ℕ → ℕ → Bool} {T : List (List ℕ)} (h : tabB N f T = true)
    {P : Fin N → V} {p : ℕ → ℕ} {τ : V → ℕ} (hp : ∀ x : Fin N, p x = τ (P x)) :
    ∀ (d : ℕ) (v : V) (c : Fin N) (y : ℕ), y ∈ ends T p d (τ v) c → ∃ y' : Fin N, (y' : ℕ) = y ∧ Nb (ofB N f) P d v c y' := by
  intro d
  induction d with
  | zero => intro v c y h'; simp only [ends, List.mem_singleton] at h'; exact ⟨c, h'.symm, rfl⟩
  | succ d ih =>
    intro v c y h'
    simp only [ends, List.mem_flatMap, List.mem_filter, bne_iff_ne] at h'
    obtain ⟨c', ⟨h1, h2⟩, h3⟩ := h'
    have h4 : c' < N := by
      have h0 := h
      simp only [tabB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h0
      exact (h0 c c.2).1 c' h1
    rw [hp] at h3
    obtain ⟨y', e1, e2⟩ := ih (P c) ⟨c', h4⟩ y h3
    have h5 := hp ⟨c', h4⟩
    simp only at h5
    exact ⟨y', e1, ⟨c', h4⟩, (tab_iff h _ _).2 h1, fun h6 => h2 (by rw [h5, h6]), e2⟩

open Classical in
theorem good_sound (X : Item) {S T : List (List ℕ)} (h : goodB X S T = true) (hr : Raw X) :
    IsCover X.base X.cover X.proj X.r ∧ X.base.IsRegularOfDegree 3 ∧ X.base.Connected ∧
      NoShortCycle X.base (2 * X.m - 1) ∧ NewBound X.cover X.proj (Real.sqrt (bound2 X.m)) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hr
  simp only [goodB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hS, hT⟩, hg⟩, hE⟩ := h
  have hC : IsCover X.base X.cover X.proj X.r := ⟨r1, r2, fun x y y' h h' => r3 x y h y' h', r4⟩
  have hreg : X.base.IsRegularOfDegree 3 := by
    intro v
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    convert r5 v
  have hG : NoShortCycle X.base (2 * X.m - 1) := by
    intro x c hc
    by_contra hlt
    push_neg at hlt
    cases c with
    | nil => simp at hc
    | @cons _ c _ h p =>
      rw [Walk.cons_isCycle_iff] at hc
      simp only [Walk.length_cons] at hlt
      have h1 := path_nb (P := (id : Fin X.n → Fin X.n)) (fun _ _ _ _ _ h => h) p x h hc.1 hc.2
      have h2 := ends_of_nb (p := id) (τ := Fin.val) hS Fin.val_injective (fun _ => rfl) _ _ _ _ h1
      simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hg
      have := hg x x.2 c ((tab_iff hS _ _).1 h) p.length (by omega)
      rw [← List.contains_iff_mem] at h2
      simp only [id] at h2 this
      rw [h2] at this; simp at this
  have hconn : X.base.Connected := by
    have h0 : ∀ k (hk : k < X.n), X.base.Reachable ⟨0, X.pos⟩ ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rcases Nat.eq_zero_or_pos k with rfl | h
        · exact Reachable.refl _
        · obtain ⟨j, h1, h2⟩ := r6 ⟨k, hk⟩ h
          exact (ih j h1 j.2).trans h2.reachable
    haveI : Nonempty (Fin X.n) := ⟨⟨0, X.pos⟩⟩
    exact ⟨fun a b => (h0 a a.2).symm.trans (h0 b b.2)⟩
  refine ⟨hC, hreg, hconn, hG, ?_⟩
  have hH := cover_girth hC hG
  have hHr := hC.regular hreg
  obtain ⟨j, hj⟩ : ∃ j, X.m = j + 2 := ⟨X.m - 2, by omega⟩
  rw [hj, show 2 * (j + 2) - 1 = 2 * j + 3 by omega] at hH
  set p : ℕ → ℕ := fun k => X.P.getD k 0 % X.n with hp
  have hpv : ∀ x : Fin X.N, p x = (X.proj x).1 := fun _ => rfl
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne,
    List.contains_iff_mem] at hE
  -- entries of the matrix are 0 or 1, and constant on each fibre
  have ent : ∀ x y y', X.proj y = X.proj y' →
      aeval (X.cover.adjMatrix ℝ) (treeP (2 : ℕ) (j + 2)) x y = aeval (X.cover.adjMatrix ℝ) (treeP (2 : ℕ) (j + 2)) x y' := by
    have all : ∀ x y, ((X.cover.neighborFinset x).filter fun w => Nb X.cover X.proj (j + 1) (X.proj x) w y).card ≤ 1 := by
      intro x y
      rw [card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_neighborFinset] at ha hb
      by_contra hab
      have h1 := (List.nodup_flatMap.1 (hE x x.2).1).2
      rw [hj] at h1
      have ma := (tab_iff hT _ _).1 ha.1
      have mb := (tab_iff hT _ _).1 hb.1
      have ea := ends_of_nb (p := p) (τ := Fin.val) hT Fin.val_injective hpv _ _ _ _ ha.2
      have eb := ends_of_nb (p := p) (τ := Fin.val) hT Fin.val_injective hpv _ _ _ _ hb.2
      haveI : Std.Symm (fun a b => List.Disjoint (ends T p (j + 2 - 1) (X.proj x) a) (ends T p (j + 2 - 1) (X.proj x) b)) := ⟨fun _ _ h => h.symm⟩
      have := List.Pairwise.forall h1 ma mb (fun h => hab (Fin.ext h))
      exact this ea eb
    have mem : ∀ x y y', X.proj y = X.proj y' →
        0 < ((X.cover.neighborFinset x).filter fun w => Nb X.cover X.proj (j + 1) (X.proj x) w y).card →
        0 < ((X.cover.neighborFinset x).filter fun w => Nb X.cover X.proj (j + 1) (X.proj x) w y').card := by
      intro x y y' hy h
      obtain ⟨w, hw⟩ := card_pos.1 h
      simp only [mem_filter, mem_neighborFinset] at hw
      have h1 := ends_of_nb (p := p) (τ := Fin.val) hT Fin.val_injective hpv _ _ _ _ hw.2
      have h2 := (hE x x.2).2 y (List.mem_flatMap.2 ⟨w, (tab_iff hT _ _).1 hw.1, by
        rw [hj]; exact h1⟩) y' y'.2
      rcases h2 with h2 | h2
      · exact absurd (congrArg Fin.val hy.symm) h2
      · obtain ⟨w', hw', h3⟩ := List.mem_flatMap.1 h2
        have h4 : w' < X.N := by
          have h0 := hT
          simp only [tabB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h0
          exact (h0 x x.2).1 w' hw'
        rw [hj] at h3
        obtain ⟨y2, e1, e2⟩ := nb_of_ends (P := X.proj) (p := p) (τ := Fin.val) hT hpv (j + 1) (X.proj x) ⟨w', h4⟩ y' h3
        obtain rfl : y2 = y' := Fin.ext e1
        refine card_pos.2 ⟨⟨w', h4⟩, ?_⟩
        simp only [mem_filter, mem_neighborFinset]
        exact ⟨(tab_iff hT _ _).2 hw', e2⟩
    intro x y y' hy
    rw [entry hC hHr hH, entry hC hHr hH]
    have a1 := all x y
    have a2 := all x y'
    have b1 := mem x y y' hy
    have b2 := mem x y' y hy.symm
    congr 1
    omega
  intro l f hf hsum hev
  set F : Matrix (Fin X.N) Unit ℝ := Matrix.of fun x _ => f x with hF
  have hB : X.cover.adjMatrix ℝ * F
      = F * Matrix.diagonal fun _ => l := by
    ext x u
    have e := Matrix.mul_diagonal (fun _ : Unit => l) F x u
    refine Eq.trans ?_ e.symm
    change _ = f x * l
    rw [adjMatrix_mul_apply, neighborFinset_eq_filter, mul_comm, ← hev x]
    rfl
  have h1 := intertwine hB (treeP (2 : ℕ) (j + 2))
  have dg : aeval (Matrix.diagonal fun _ : Unit => l) (treeP (2 : ℕ) (j + 2))
      = Matrix.diagonal fun _ : Unit => (treeP (2 : ℕ) (j + 2)).eval l := by
    have := aeval_algHom_apply (Matrix.diagonalAlgHom ℝ (n := Unit) (α := ℝ)) (fun _ => l) (treeP (2 : ℕ) (j + 2))
    simp only [Matrix.diagonalAlgHom_apply] at this
    rw [this]; congr 1; ext i; simp [aeval_def, aeval_pi_apply]
  have hz : (treeP (2 : ℕ) (j + 2)).eval l = 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hf
    have h2 := congrFun (congrFun h1 x) ()
    have e := Matrix.mul_diagonal (fun _ : Unit => (treeP (2 : ℕ) (j + 2)).eval l) F x ()
    rw [dg] at h2
    replace h2 := h2.trans e
    rw [Matrix.mul_apply] at h2
    simp only [hF, Matrix.of_apply] at h2
    have h3 : ∑ y, aeval (X.cover.adjMatrix ℝ) (treeP (2 : ℕ) (j + 2)) x y * f y = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := X.proj) (by simp)]
      refine sum_eq_zero fun v _ => ?_
      by_cases hv : ∃ y0, X.proj y0 = v
      · obtain ⟨y0, rfl⟩ := hv
        rw [sum_congr rfl fun y hy => by rw [ent x y y0 (mem_filter.1 hy).2], ← mul_sum, hsum, mul_zero]
      · rw [sum_eq_zero]
        intro y hy; exact absurd ⟨y, (mem_filter.1 hy).2⟩ hv
    rw [h3] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left hx
  apply Real.abs_le_sqrt
  have h3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rw [hj]
  rcases h3 with rfl | rfl | rfl
  · simp [treeP, bb] at hz
    simp only [bound2]; norm_num; linarith
  · simp [treeP, bb] at hz
    have : l * (l ^ 2 - 5) = 0 := by linarith
    simp only [bound2]; norm_num
    rcases mul_eq_zero.1 this with h | h
    · rw [h]; norm_num
    · linarith
  · simp [treeP, bb] at hz
    have : (l ^ 2 - 1) * (l ^ 2 - 6) = 0 := by linarith
    simp only [bound2]; norm_num
    rcases mul_eq_zero.1 this with h | h <;> linarith

end ExtremalCovers.Cubic
