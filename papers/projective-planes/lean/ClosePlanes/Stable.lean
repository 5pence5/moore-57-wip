import ClosePlanes.Basic

/-!
# Stable labellings: what happens around a point that loses many lines
-/

namespace ClosePlanes

open Finset

section

open Classical

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {A B : P → L → Prop}

/-- No exchange of two point labels brings the planes closer. -/
def StableP (A B : P → L → Prop) : Prop :=
  ∀ p q, p ≠ q → common A B p q + common A B q p ≤ common A B p p + common A B q q

/-- No exchange of two point labels or of two line labels brings the planes closer. -/
def Stable (A B : P → L → Prop) : Prop := StableP A B ∧ StableP (dual A) (dual B)

theorem Stable.dual (h : Stable A B) : Stable (dual A) (dual B) := ⟨h.2, h.1⟩

theorem common_le (hA : IsPlane n A) (hB : IsPlane n B) {p q : P} (hpq : p ≠ q) :
    common A B p q ≤ 1 + lost A B q := by
  rw [← lost_symm hA hB q, common, lost, ← card_filter_add_card_filter_not
    (s := univ.filter fun l => A p l ∧ B q l) (A q), filter_filter, filter_filter]
  refine add_le_add (card_le_one.2 fun l hl m hm => ?_) (card_le_card fun l hl => ?_)
  · have hl := (mem_filter.1 hl).2; have hm := (mem_filter.1 hm).2
    exact hA.line_eq hpq hl.1.1 hl.2 hm.1.1 hm.2
  · have hl := (mem_filter.1 hl).2; exact mem_filter.2 ⟨mem_univ _, hl.1.2, hl.2⟩

/-- In a stable labelling no cluster is large. -/
theorem cluster (hA : IsPlane n A) (hB : IsPlane n B) (hs : StableP A B) {x q : P} (hq : q ≠ x) :
    2 * common A B x q + lost A B x ≤ 2 * n + 3 := by
  have h1 := hs x q hq.symm
  have h2 := common_le hA hB hq.symm
  have h3 := common_add_lost (B := B) hA x
  have h4 := common_add_lost (B := B) hA q
  omega

/-- **What a set of lines through `x` must lose.** -/
theorem cost_bound (hA : IsPlane n A) (hB : IsPlane n B) (hn : 1 ≤ n) (hs : StableP A B) {x : P}
    {S : Finset L} (hS : S ⊆ nb A x) :
    ∃ c t : ℕ, c + lost A B x ≤ n + 1 ∧ c ≤ S.card ∧ 2 * t + lost A B x ≤ 2 * n + 3 ∧ t ≤ S.card ∧
      S.card * (S.card - 1) ≤ (∑ l ∈ S, lost (dual A) (dual B) l) * t + c * (c - 1) ∧
      t * (S.card - t) ≤ ∑ l ∈ S, lost (dual A) (dual B) l + c := by
  have hle : ∀ q, ClosePlanes.t B S q ≤ common A B x q := fun q => by
    refine card_le_card fun l hl => ?_
    rw [mem_filter] at hl ⊢
    exact ⟨mem_univ _, mem_nb.1 (hS hl.1), hl.2⟩
  have hc := cost hA hB (x := x) (S := S) fun l hl => mem_nb.1 (hS hl)
  have hne : (univ.erase x).Nonempty := by
    obtain ⟨l, hl⟩ := card_pos.1 (by rw [hA.card_nb]; omega : 0 < (nb A x).card)
    obtain ⟨q, hq, hqx⟩ := exists_mem_ne (s := nb (dual A) l) (by rw [hA.dual.card_nb]; omega) x
    exact ⟨q, mem_erase.2 ⟨hqx, mem_univ _⟩⟩
  obtain ⟨q, hq, hmax⟩ := exists_max_image (univ.erase x) (ClosePlanes.t B S) hne
  have hq' := ne_of_mem_erase hq
  refine ⟨ClosePlanes.t B S x, ClosePlanes.t B S q, ?_, card_filter_le _ _, ?_, card_filter_le _ _, ?_, ?_⟩
  · have := common_add_lost (B := B) hA x; have := hle x; omega
  · have := cluster hA hB hs hq'; have := hle q; omega
  · rw [← pairs hB S, ← sum_erase_add _ _ (mem_univ x)]
    refine Nat.add_le_add_right ?_ _
    refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
    rw [sum_mul]
    exact sum_le_sum fun p hp => by rw [mul_comm]; exact Nat.mul_le_mul_left _ (hmax p hp)
  · exact (through hB S hq').trans (Nat.add_le_add_right hc _)

/-- the sum of the losses next to `l` -/
noncomputable def near (A B : P → L → Prop) (l : L) : ℕ := ∑ p ∈ nb (dual A) l, lost A B p

theorem near_flow (hA : IsPlane n A) (hB : IsPlane n B) (l : L) :
    lost (dual A) (dual B) l * (n + 1 - lost (dual A) (dual B) l) ≤ near A B l :=
  flow hA.dual hB.dual l

theorem near_cost (hA : IsPlane n A) (hB : IsPlane n B) (hn : 1 ≤ n) (hs : Stable A B) (l : L) :
    ∃ c t : ℕ, c + lost (dual A) (dual B) l ≤ n + 1 ∧ 2 * t + lost (dual A) (dual B) l ≤ 2 * n + 3 ∧
      t ≤ n + 1 ∧ (n + 1) * n ≤ near A B l * t + c * (c - 1) ∧ t * (n + 1 - t) ≤ near A B l + c := by
  obtain ⟨c, t, h1, -, h2, h3, h4, h5⟩ := cost_bound hA.dual hB.dual hn hs.2 (x := l) (S := nb (dual A) l) subset_rfl
  rw [hA.dual.card_nb] at h3 h4 h5
  exact ⟨c, t, h1, h2, h3, h4, h5⟩

/-- A line that loses a point has losses of at least `n` next to it. -/
theorem near_ge (hA : IsPlane n A) (hB : IsPlane n B) (hn : 1 ≤ n) (hs : Stable A B) {l : L}
    (hl : 1 ≤ lost (dual A) (dual B) l) : n ≤ near A B l := by
  have h1 := near_flow hA hB l
  have h2 := lost_le (B := dual B) hA.dual l
  obtain ⟨c, t, h3, h4, h5, h6, h7⟩ := near_cost hA hB hn hs l
  generalize lost (dual A) (dual B) l = f at *
  generalize near A B l = N at *
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2
  rw [show n + 1 - f = d by omega] at h1
  by_contra hN
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · have hc : c = 0 := by omega
    subst hc
    have : N * t ≤ n * t := Nat.mul_le_mul_right _ (by omega)
    have : (n + 1) * n ≤ n * t := by omega
    have : n + 1 ≤ t := Nat.le_of_mul_le_mul_left (by linarith) hn
    omega
  · have : n ≤ f * d := by nlinarith
    omega

/-- **The split.** Lines through `x` that lose many points, and the others, both bound the distance. -/
theorem split (hA : IsPlane n A) (hB : IsPlane n B) (hn : 1 ≤ n) (hs : Stable A B) (x : P) :
    ∑ l ∈ (nb A x).filter (fun l => ¬ 2 * lost (dual A) (dual B) l ≤ n), (near A B l - n) ≤ dist A B ∧
    n * (∑ l ∈ (nb A x).filter (fun l => 2 * lost (dual A) (dual B) l ≤ n), lost (dual A) (dual B) l) ≤
      2 * dist A B + n * ((nb A x).filter (fun l => 2 * lost (dual A) (dual B) l ≤ n)).card := by
  have h1 : ∑ l ∈ nb A x, near A B l = dist A B + n * lost A B x := two_steps hA _ x
  have h2 : n * lost A B x ≤ ∑ l ∈ nb A x, if 1 ≤ lost (dual A) (dual B) l then n else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_right _ (card_le_card fun l hl => ?_)
    have hl := (mem_filter.1 hl).2
    exact mem_filter.2 ⟨mem_nb.2 hl.1, card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hl⟩⟩⟩
  have h3 : ∑ l ∈ nb A x, (near A B l - if 1 ≤ lost (dual A) (dual B) l then n else 0) ≤ dist A B := by
    have : ∑ l ∈ nb A x, (near A B l - if 1 ≤ lost (dual A) (dual B) l then n else 0) +
        ∑ l ∈ nb A x, (if 1 ≤ lost (dual A) (dual B) l then n else 0) = ∑ l ∈ nb A x, near A B l := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      split_ifs with h
      · have := near_ge hA hB hn hs h; omega
      · omega
    omega
  rw [← sum_filter_add_sum_filter_not (nb A x) (fun l => 2 * lost (dual A) (dual B) l ≤ n)] at h3
  constructor
  · refine le_trans (sum_le_sum fun l _ => ?_) ((Nat.le_add_left _ _).trans h3)
    split_ifs <;> omega
  · have h4 := (Nat.le_add_right _ _).trans h3
    refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h4) _)
    rw [mul_sum, mul_sum, mul_comm n (card _), ← smul_eq_mul (card _), ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun l hl => ?_
    have hl := (mem_filter.1 hl).2
    have h5 := near_flow hA hB l
    generalize lost (dual A) (dual B) l = f at *
    generalize near A B l = N at *
    split_ifs with h
    · obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨d, hd⟩ : ∃ d, n = (1 + g) + d := ⟨n - (1 + g), by omega⟩
      rw [show n + 1 - (1 + g) = d + 1 by omega] at h5
      have h6 : g * d + n ≤ N := by nlinarith
      have h7 : g * d ≤ N - n := by omega
      have h8 : n * g ≤ 2 * (g * d) := by nlinarith
      nlinarith
    · have : f = 0 := by omega
      subst this; simp

end

end ClosePlanes
