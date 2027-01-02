import UniformPaths.Normal

/-! From expansion, and from being far from bipartite, to an eigenvalue gap. -/
open Finset Classical
namespace HamJoin
open UniformPaths
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma edgeSum_mono {φ ψ : V → V → ℝ} (h : ∀ x y, G.Adj x y → φ x y ≤ ψ x y) : edgeSum G φ ≤ edgeSum G ψ := by
  unfold edgeSum
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split_ifs with hxy
  · exact h x y hxy
  · exact le_rfl

lemma edgeSum_congr {φ ψ : V → V → ℝ} (h : ∀ x y, G.Adj x y → φ x y = ψ x y) : edgeSum G φ = edgeSum G ψ :=
  le_antisymm (edgeSum_mono fun x y hxy => (h x y hxy).le) (edgeSum_mono fun x y hxy => (h x y hxy).ge)

lemma add_mul_abs {p q m : ℝ} (hm : 0 ≤ m) (h : 0 ≤ p * q) : |p + m * q| = |p| + m * |q| := by
  rw [← abs_of_nonneg hm, ← abs_mul, abs_of_nonneg hm]
  refine (abs_add_eq_add_abs_iff _ _).2 ?_
  rcases mul_nonneg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, mul_nonneg hm h2⟩
  · exact Or.inr ⟨h1, mul_nonpos_of_nonneg_of_nonpos hm h2⟩

/-- **Level sets.** An inequality for functions with values `-1, 0, 1` passes to all functions. -/
theorem layers_le {K τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (N : ℕ) : ∀ F : V → ℝ, #{x | F x ≠ 0} ≤ N →
    (∀ φ : V → ℝ, (∀ x, φ x = 0 ∨ φ x = 1 ∨ φ x = -1) → (∀ x, F x = 0 → φ x = 0) →
      (∀ x, 0 ≤ φ x * F x) → K * ∑ x, |φ x| ≤ edgeSum G fun x y => |φ x + τ * φ y|) →
    K * ∑ x, |F x| ≤ edgeSum G fun x y => |F x + τ * F y| := by
  induction N with
  | zero =>
    intro F hF _
    have h0 : ∀ x, F x = 0 := by
      intro x; by_contra hx
      have : 0 < #{x | F x ≠ 0} := card_pos.2 ⟨x, by simp [hx]⟩
      omega
    simp [h0, edgeSum]
  | succ N ih =>
    intro F hF h
    by_cases hne : ∃ x, F x ≠ 0
    swap
    · push Not at hne; simp [hne, edgeSum]
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨x1, h1, hmin⟩ := exists_min_image ({x | F x ≠ 0} : Finset V) (fun x => |F x|) ⟨x0, by simp [hx0]⟩
    simp only [mem_filter, mem_univ, true_and] at h1 hmin
    set m := |F x1| with hm
    have hm0 : 0 < m := abs_pos.2 h1
    let φ : V → ℝ := fun x => if 0 < F x then 1 else if F x < 0 then -1 else 0
    let F' : V → ℝ := fun x => F x - m * φ x
    have cases3 : ∀ x, (F x = 0 ∧ φ x = 0) ∨ (m ≤ F x ∧ φ x = 1) ∨ (F x ≤ -m ∧ φ x = -1) := by
      intro x
      rcases lt_trichotomy (F x) 0 with hx | hx | hx
      · right; right
        have := hmin x hx.ne; rw [abs_of_neg hx] at this
        exact ⟨by linarith, by simp [φ, hx, hx.not_gt]⟩
      · left; exact ⟨hx, by simp [φ, hx]⟩
      · right; left
        have := hmin x hx.ne'; rw [abs_of_pos hx] at this
        exact ⟨this, by simp [φ, hx]⟩
    have hφ := h φ
      (fun x => by rcases cases3 x with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h])
      (fun x hx => by simp [φ, hx])
      (fun x => by
        rcases cases3 x with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ <;> rw [h]
        · simp
        · linarith
        · linarith)
    have hF' := ih F' (by
        have : ({x | F' x ≠ 0} : Finset V) ⊆ ({x | F x ≠ 0} : Finset V).erase x1 := by
          intro x hx
          simp only [mem_filter, mem_univ, true_and, mem_erase] at hx ⊢
          refine ⟨?_, ?_⟩
          · rintro rfl
            apply hx
            rcases cases3 x with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
            · exact absurd h2 h1
            · have : m = F x := by rw [hm]; exact abs_of_pos (by linarith)
              simp only [F', h3]; linarith
            · have : m = -F x := by rw [hm]; exact abs_of_neg (by linarith)
              simp only [F', h3]; linarith
          · intro h0; apply hx; simp [F', φ, h0]
        have h2 := card_le_card this
        rw [card_erase_of_mem (by simp [h1])] at h2
        omega)
      (fun ψ hψ h0 hs => h ψ hψ (fun x hx => h0 x (by simp [F', φ, hx])) fun x => by
        have := hs x
        rcases cases3 x with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [h2, mul_zero]
        · rcases hψ x with h4 | h4 | h4 <;> rw [h4] <;> simp only [F', h3, h4] at this <;> first | linarith | skip
          rcases eq_or_lt_of_le h2 with h5 | h5
          · have := h0 x (by simp only [F', h3]; linarith); rw [this] at h4; norm_num at h4
          · linarith
        · rcases hψ x with h4 | h4 | h4 <;> rw [h4] <;> simp only [F', h3, h4] at this <;> first | linarith | skip
          rcases eq_or_lt_of_le h2 with h5 | h5
          · have := h0 x (by simp only [F', h3]; linarith); rw [this] at h4; norm_num at h4
          · linarith)
    have e1 : ∑ x, |F x| = ∑ x, |F' x| + m * ∑ x, |φ x| := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rcases cases3 x with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> simp only [F', h3]
      · simp
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith : 0 ≤ F x - m * 1)]; norm_num
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith : F x - m * -1 ≤ 0)]; norm_num
    have e2 : edgeSum G (fun x y => |F x + τ * F y|) =
        edgeSum G (fun x y => |F' x + τ * F' y|) + m * edgeSum G (fun x y => |φ x + τ * φ y|) := by
      rw [← edgeSum_mul, ← edgeSum_add]
      refine edgeSum_congr fun x y _ => ?_
      have hpq : 0 ≤ (F' x + τ * F' y) * (φ x + τ * φ y) := by
        rcases hτ with rfl | rfl <;>
        rcases cases3 x with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
        rcases cases3 y with ⟨k2, k3⟩ | ⟨k2, k3⟩ | ⟨k2, k3⟩ <;> simp only [F', h3, k3] <;> linarith
      rw [← add_mul_abs hm0.le hpq]
      congr 1; simp only [F']; ring
    rw [e1, e2, mul_add]
    have := mul_le_mul_of_nonneg_left hφ hm0.le
    linarith

variable {d : ℕ} {γ ε : ℝ}

lemma edgeSum_cs (a b : V → V → ℝ) :
    edgeSum G (fun x y => |a x y| * |b x y|) ≤
      √(edgeSum G fun x y => a x y ^ 2) * √(edgeSum G fun x y => b x y ^ 2) := by
  rw [← sum_darts, ← sum_darts, ← sum_darts]
  have := Real.sum_mul_le_sqrt_mul_sqrt (darts G) (fun p => |a p.1 p.2|) (fun p => |b p.1 p.2|)
  simpa only [sq_abs] using this

section
variable [DecidableRel G.Adj] (hk : ∀ x, G.degree x ≤ d)
include hk

lemma fst_le {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) : edgeSum G (fun x _ => f x) ≤ d * ∑ x, f x := by
  unfold edgeSum; rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have e : (∑ y, if G.Adj x y then f x else 0) = (#{y | G.Adj x y} : ℝ) * f x := by
    simp [Finset.sum_ite]
  refine le_trans (le_of_eq (by convert e)) (mul_le_mul_of_nonneg_right ?_ (hf x))
  refine le_trans (le_of_eq ?_) (Nat.cast_le.2 (hk x))
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 2; ext y; simp

lemma sq_le (s : ℝ) (hs : s * s = 1) (f : V → ℝ) :
    edgeSum G (fun x y => (f x + s * f y) ^ 2) ≤ 2 * (d * ∑ x, f x ^ 2) + 2 * s * quad G f := by
  have : (fun x y => (f x + s * f y) ^ 2) =
      fun x y => (f x ^ 2 + f y ^ 2) + (2 * s) * (f x * f y) := by
    funext x y; linear_combination (f y) ^ 2 * hs
  rw [this, edgeSum_add, edgeSum_add, edgeSum_mul, edgeSum_comm (fun x _ => f x ^ 2)]
  have h := fst_le hk (f := fun x => f x ^ 2) fun x => sq_nonneg _
  have e : edgeSum G (fun x y => f x * f y) = quad G f := by unfold quad edgeSum; rfl
  rw [e]; linarith

/-- a bound on first powers gives a bound on squares -/
lemma square_up {τ K : ℝ} (hτ : τ = 1 ∨ τ = -1) (hK : 0 ≤ K) {f : V → ℝ} {F : V → ℝ}
    (hF : ∀ x, |F x| = f x ^ 2) (hFf : ∀ x y, |F x + τ * F y| ≤ |f x + τ * f y| * |(|f x| + |f y|)|)
    (h : K * d * ∑ x, |F x| ≤ edgeSum G fun x y => |F x + τ * F y|) :
    K ^ 2 * (d * ∑ x, f x ^ 2) ≤ 4 * edgeSum G fun x y => (f x + τ * f y) ^ 2 := by
  set S := (d:ℝ) * ∑ x, f x ^ 2 with hS
  set E := edgeSum G fun x y => (f x + τ * f y) ^ 2 with hE
  have hS0 : 0 ≤ S := by positivity
  have hE0 : 0 ≤ E := by
    unfold E edgeSum
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs <;> positivity
  have h1 := (edgeSum_mono fun x y _ => hFf x y).trans
    (edgeSum_cs (G := G) (fun x y => f x + τ * f y) fun x y => |f x| + |f y|)
  have h2 : edgeSum G (fun x y => (|f x| + |f y|) ^ 2) ≤ 4 * S := by
    have h3 : edgeSum G (fun x y => (|f x| + |f y|) ^ 2) ≤ edgeSum G (fun x y => 2 * (f x ^ 2 + f y ^ 2)) := by
      refine edgeSum_mono fun x y _ => ?_
      have := sq_abs (f x); have := sq_abs (f y)
      nlinarith [sq_nonneg (|f x| - |f y|)]
    refine h3.trans ?_
    rw [edgeSum_mul, edgeSum_add, edgeSum_comm (fun x _ => f x ^ 2)]
    have := fst_le hk (f := fun x => f x ^ 2) fun x => sq_nonneg _
    linarith
  have h3 : K * S ≤ √E * √(4 * S) := by
    have e : ∑ x, |F x| = ∑ x, f x ^ 2 := sum_congr rfl fun x _ => hF x
    rw [e, mul_assoc] at h
    exact h.trans (h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)))
  have h4 : (K * S) ^ 2 ≤ E * (4 * S) := by
    have := pow_le_pow_left₀ (mul_nonneg hK hS0) h3 2
    rwa [mul_pow (√E), Real.sq_sqrt hE0, Real.sq_sqrt (by positivity)] at this
  rcases eq_or_lt_of_le hS0 with h5 | h5
  · rw [← h5]; simpa using hE0
  · have : K ^ 2 * S * S ≤ 4 * E * S := by nlinarith
    exact le_of_mul_le_mul_right this h5

/-- expansion, for functions which vanish on a third of the vertices -/
lemma pos_part (hγ : 0 ≤ γ) (hE : Expands G d γ) {f : V → ℝ}
    (hs : 3 * #{x | f x ≠ 0} ≤ 2 * Fintype.card V) :
    γ ^ 2 * (d * ∑ x, f x ^ 2) ≤ edgeSum G fun x y => (f x + (-1) * f y) ^ 2 := by
  have h := square_up (G := G) hk (τ := -1) (K := 2 * γ) (Or.inr rfl) (by linarith) (f := f) (F := fun x => f x ^ 2)
    (fun x => abs_of_nonneg (sq_nonneg _))
    (fun x y => by
      have e : f x ^ 2 + -1 * f y ^ 2 = (f x + -1 * f y) * (f x + f y) := by ring
      rw [e, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (by positivity : 0 ≤ |f x| + |f y|)]; exact abs_add_le _ _)
    (by
      refine layers_le (Or.inr rfl) _ _ le_rfl fun φ h1 h2 h3 => ?_
      let S : Finset V := {x | φ x ≠ 0}
      have h01 : ∀ x, φ x = if x ∈ S then 1 else 0 := by
        intro x
        rcases h1 x with h | h | h
        · simp [S, h]
        · simp [S, h]
        · have h4 := h3 x
          rw [h] at h4
          have h5 : f x ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
          have := h2 x h5; rw [this] at h; norm_num at h
      have hS : 3 * #S ≤ 2 * Fintype.card V := by
        refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun x hx => ?_)) hs
        simp only [S, mem_filter, mem_univ, true_and] at hx ⊢
        intro h0; exact hx (h2 x (by rw [h0]; norm_num))
      have e1 : ∑ x, |φ x| = #S := by
        rw [card_eq_sum_ones]; push_cast
        rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ S)]
        have : ∑ x with x ∉ S, |φ x| = 0 := sum_eq_zero fun x hx => by rw [h01, ite_eq_right (mem_filter.1 hx).2, abs_zero]
        rw [this, add_zero, filter_mem_eq_inter, univ_inter]
        exact sum_congr rfl fun x hx => by rw [h01, ite_eq_left hx, abs_one]
      have e2 : edgeSum G (fun x y => |φ x + -1 * φ y|) =
          2 * edgeSum G (fun x y => if x ∈ S ∧ y ∉ S then 1 else 0) := by
        have h5 := edgeSum_comm (G := G) (fun x y => if x ∈ S ∧ y ∉ S then (1:ℝ) else 0)
        have : 2 * edgeSum G (fun x y => if x ∈ S ∧ y ∉ S then (1:ℝ) else 0) =
            edgeSum G (fun x y => if x ∈ S ∧ y ∉ S then (1:ℝ) else 0) +
            edgeSum G (fun x y => if y ∈ S ∧ x ∉ S then (1:ℝ) else 0) := by rw [h5]; ring
        rw [this, ← edgeSum_add]
        refine edgeSum_congr fun x y _ => ?_
        rw [h01 x, h01 y]
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]
      rw [e1, e2]
      have := hE S hS
      linarith)
  nlinarith

/-- a level which cuts off at most two thirds on each side -/
lemma exists_level [Nonempty V] (f : V → ℝ) :
    ∃ c, 3 * #{x | c < f x} ≤ 2 * Fintype.card V ∧ 3 * #{x | f x < c} ≤ 2 * Fintype.card V := by
  let A : Finset V := {x | 3 * #{y | f x < f y} ≤ 2 * Fintype.card V}
  have hA : A.Nonempty := by
    obtain ⟨x, _, hx⟩ := exists_max_image univ f univ_nonempty
    refine ⟨x, ?_⟩
    have : ({y | f x < f y} : Finset V) = ∅ := filter_eq_empty_iff.2 fun y _ => not_lt.2 (hx y (mem_univ _))
    simp [A, this]
  obtain ⟨x, hxA, hx⟩ := exists_min_image A f hA
  refine ⟨f x, (mem_filter.1 hxA).2, ?_⟩
  by_cases hB : ({y | f y < f x} : Finset V).Nonempty
  · obtain ⟨y, hy, hmax⟩ := exists_max_image _ f hB
    have hy1 := (mem_filter.1 hy).2
    have hyA : y ∉ A := fun h => absurd (hx y h) (not_le.2 hy1)
    have h2 : 2 * Fintype.card V < 3 * #{z | f y < f z} := by
      by_contra hc; exact hyA (mem_filter.2 ⟨mem_univ _, by omega⟩)
    have hd : Disjoint ({z | f y < f z} : Finset V) ({z | f z < f x} : Finset V) := by
      rw [Finset.disjoint_left]; intro z hz hz'
      exact absurd (hmax z hz') (not_le.2 (mem_filter.1 hz).2)
    have h3 := card_le_univ (({z | f y < f z} : Finset V) ∪ ({z | f z < f x} : Finset V))
    rw [card_union_of_disjoint hd] at h3
    omega
  · rw [not_nonempty_iff_eq_empty] at hB; rw [hB]; simp

theorem upper_gap [Nonempty V] (hγ : 0 ≤ γ) (hE : Expands G d γ) {f : V → ℝ} (hf : ∑ x, f x = 0) :
    quad G f ≤ (1 - γ ^ 2 / 2) * d * ∑ x, f x ^ 2 := by
  obtain ⟨c, h1, h2⟩ := exists_level (G := G) hk f
  let g : V → ℝ := fun x => max (f x - c) 0
  let g' : V → ℝ := fun x => max (c - f x) 0
  have a1 := pos_part hk hγ hE (f := g) (by
    convert h1 using 4 with x; simp [g, max_eq_right_iff])
  have a2 := pos_part hk hγ hE (f := g') (by
    convert h2 using 4 with x; simp [g', max_eq_right_iff])
  have sq : ∀ x, g x ^ 2 + g' x ^ 2 = (f x - c) ^ 2 := by
    intro x; simp only [g, g']
    rcases le_total (f x) c with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have e1 : ∑ x, f x ^ 2 ≤ ∑ x, g x ^ 2 + ∑ x, g' x ^ 2 := by
    rw [← sum_add_distrib]
    simp only [sq]
    have : ∑ x, (f x - c) ^ 2 = ∑ x, f x ^ 2 + (- 2 * c * ∑ x, f x + ∑ x : V, c ^ 2) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [this, hf]; have : 0 ≤ ∑ x : V, c ^ 2 := by positivity
    linarith
  have e2 : edgeSum G (fun x y => (g x + -1 * g y) ^ 2) + edgeSum G (fun x y => (g' x + -1 * g' y) ^ 2) ≤
      edgeSum G (fun x y => (f x + -1 * f y) ^ 2) := by
    rw [← edgeSum_add]
    refine edgeSum_mono fun x y _ => ?_
    simp only [g, g']
    rcases le_total (f x) c with h | h <;> rcases le_total (f y) c with h' | h'
    · rw [max_eq_right (by linarith), max_eq_right (by linarith : f y - c ≤ 0), max_eq_left (by linarith), max_eq_left (by linarith : 0 ≤ c - f y)]
      nlinarith
    · rw [max_eq_right (by linarith), max_eq_left (by linarith : 0 ≤ f y - c), max_eq_left (by linarith), max_eq_right (by linarith : c - f y ≤ 0)]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
    · rw [max_eq_left (by linarith), max_eq_right (by linarith : f y - c ≤ 0), max_eq_right (by linarith), max_eq_left (by linarith : 0 ≤ c - f y)]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
    · rw [max_eq_left (by linarith), max_eq_left (by linarith : 0 ≤ f y - c), max_eq_right (by linarith), max_eq_right (by linarith : c - f y ≤ 0)]
      nlinarith
  have e3 := sq_le hk (-1) (by norm_num) f
  have e4 : γ ^ 2 * (d * ∑ x, f x ^ 2) ≤ γ ^ 2 * (d * (∑ x, g x ^ 2 + ∑ x, g' x ^ 2)) := by gcongr
  nlinarith

/-- the two signs together -/
lemma signed_level [Nonempty V] (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hE : Expands G d γ)
    (hB : FarFromBipartite G d ε) {φ : V → ℝ} (h1 : ∀ x, φ x = 0 ∨ φ x = 1 ∨ φ x = -1) :
    2 / 3 * (ε * γ) * d * ∑ x, |φ x| ≤ edgeSum G fun x y => |φ x + 1 * φ y| := by
  let S : Finset V := {x | φ x ≠ 0}
  have mS : ∀ x, x ∈ S ↔ φ x ≠ 0 := by simp [S]
  have eS : ∑ x, |φ x| = #S := by
    rw [card_eq_sum_ones]; push_cast
    rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ S)]
    have : ∑ x with x ∉ S, |φ x| = 0 := sum_eq_zero fun x hx => by
      have := (mem_filter.1 hx).2; rw [mS, not_not] at this; rw [this, abs_zero]
    rw [this, add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun x hx => ?_
    rcases h1 x with h | h | h
    · exact absurd h ((mS x).1 hx)
    · simp [h]
    · simp [h]
  set A := edgeSum G fun x y => |φ x + 1 * φ y| with hA
  have hd0 : (0:ℝ) ≤ d := by positivity
  have cut : ∀ T : Finset V, (T = S ∨ T = Sᶜ) →
      2 * edgeSum G (fun x y => if x ∈ T ∧ y ∉ T then (1:ℝ) else 0) ≤ A := by
    intro T hT
    have h5 := edgeSum_comm (G := G) (fun x y => if x ∈ T ∧ y ∉ T then (1:ℝ) else 0)
    have : 2 * edgeSum G (fun x y => if x ∈ T ∧ y ∉ T then (1:ℝ) else 0) =
        edgeSum G (fun x y => if x ∈ T ∧ y ∉ T then (1:ℝ) else 0) +
        edgeSum G (fun x y => if y ∈ T ∧ x ∉ T then (1:ℝ) else 0) := by rw [h5]; ring
    rw [this, ← edgeSum_add]
    refine edgeSum_mono fun x y _ => ?_
    have hT' : ∀ x, (x ∈ T ↔ φ x ≠ 0) ∨ ∀ x, (x ∈ T ↔ φ x = 0) := by
      intro x; rcases hT with rfl | rfl
      · exact Or.inl (mS x)
      · right; intro x; rw [mem_compl, mS, not_not]
    rcases hT with rfl | rfl <;> simp only [mem_compl, mS, not_not]
    all_goals
      rcases h1 x with h | h | h <;> rcases h1 y with h' | h' | h' <;> simp [h, h']
  rw [eS]
  have hεγ : ε * γ ≤ γ := by nlinarith
  by_cases hs : 3 * #S ≤ 2 * Fintype.card V
  · have h2 := hE S hs
    have h3 := cut S (Or.inl rfl)
    have : 2 / 3 * (ε * γ) * d * #S ≤ 2 * (γ * d * #S) := by
      have : ε * γ * (d * #S) ≤ γ * (d * #S) := mul_le_mul_of_nonneg_right hεγ (by positivity)
      have : 0 ≤ γ * (d * #S) := by positivity
      nlinarith
    linarith
  · have hc := card_add_card_compl S
    have h2 := hE Sᶜ (by omega)
    have h3 := cut Sᶜ (Or.inr rfl)
    have h4 := hB {x | φ x = 1}
    have h5 : edgeSum G (fun x y => if (x ∈ ({x | φ x = 1} : Finset V) ↔ y ∈ ({x | φ x = 1} : Finset V)) then (1:ℝ) else 0)
        ≤ A + edgeSum G (fun x _ => if x ∈ Sᶜ then (1:ℝ) else 0) := by
      rw [← edgeSum_add]
      refine edgeSum_mono fun x y _ => ?_
      simp only [mem_filter, mem_univ, true_and, mem_compl, mS, not_not]
      rcases h1 x with h | h | h <;> rcases h1 y with h' | h' | h' <;> norm_num [h, h']
    replace h5 := h5.trans (add_le_add le_rfl (fst_le hk fun x => by split_ifs <;> norm_num))
    have e6 : ∑ x, (if x ∈ Sᶜ then (1:ℝ) else 0) = #Sᶜ := by rw [sum_boole, filter_mem_eq_inter, univ_inter]
    rw [e6] at h5
    have h7 : ε * (Fintype.card V * d) ≤ A + d * #Sᶜ := h4.trans h5
    have h8 : γ * (d * #Sᶜ) ≤ A / 2 := by linarith
    have hA0 : 0 ≤ A := le_trans (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hγ.le hd0) (by positivity)))
      (le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2)) h3)
    have h9 : γ * (ε * (Fintype.card V * d)) ≤ 3 / 2 * A := by
      have := mul_le_mul_of_nonneg_left h7 hγ.le
      nlinarith
    have h10 : (#S : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
    have h11 : 2 / 3 * (ε * γ) * d * #S ≤ 2 / 3 * (ε * γ) * d * Fintype.card V := by gcongr
    nlinarith

theorem lower_gap [Nonempty V] (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hE : Expands G d γ)
    (hB : FarFromBipartite G d ε) (f : V → ℝ) :
    -quad G f ≤ (1 - (ε * γ) ^ 2 / 18) * d * ∑ x, f x ^ 2 := by
  have h := square_up (G := G) hk (τ := 1) (K := 2 / 3 * (ε * γ)) (Or.inl rfl) (by positivity) (f := f)
    (F := fun x => f x * |f x|)
    (fun x => by rw [abs_mul, abs_abs, ← sq, sq_abs])
    (fun x y => by
      rw [abs_of_nonneg (by positivity : 0 ≤ |f x| + |f y|)]
      rcases le_total 0 (f x) with h | h <;> rcases le_total 0 (f y) with h' | h'
      · rw [abs_of_nonneg h, abs_of_nonneg h', abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
        nlinarith [mul_nonneg h h']
      · rw [abs_of_nonneg h, abs_of_nonpos h']
        have : f x * f x + 1 * (f y * -f y) = (f x + 1 * f y) * (f x + -f y) := by ring
        rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ f x + -f y)]
      · rw [abs_of_nonpos h, abs_of_nonneg h']
        have : f x * -f x + 1 * (f y * f y) = (f x + 1 * f y) * (-f x + f y) := by ring
        rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ -f x + f y)]
      · rw [abs_of_nonpos h, abs_of_nonpos h', abs_of_nonpos (by nlinarith), abs_of_nonpos (by linarith)]
        nlinarith [mul_nonneg_of_nonpos_of_nonpos h h'])
    (layers_le (Or.inl rfl) _ _ le_rfl fun φ h1 _ _ => signed_level hk hγ hγ1 hε hε1 hE hB h1)
  have e3 := sq_le hk 1 (by norm_num) f
  nlinarith

theorem gap [Nonempty V] (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hE : Expands G d γ)
    (hB : FarFromBipartite G d ε) {f : V → ℝ} (hf : ∑ x, f x = 0) :
    |quad G f| ≤ (1 - (ε * γ) ^ 2 / 18) * d * ∑ x, f x ^ 2 := by
  rw [abs_le]
  have h1 := lower_gap hk hγ hγ1 hε hε1 hE hB f
  have h2 := upper_gap hk hγ.le hE hf
  refine ⟨by linarith, h2.trans ?_⟩
  have : (ε * γ) ^ 2 ≤ γ ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2; nlinarith
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg γ]) (by positivity)

end
end HamJoin
