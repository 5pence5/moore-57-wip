import One.Basic

/-!
# How many vertices can be restored one at a time

In every Moore graph of degree 57 some 262 vertices can be erased and restored one at a time, each
singled out by a neighbour that has no other erased neighbour left.
-/

namespace One

open Finset Kept
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ}

/-- The erased vertices (those outside `S`) come back one at a time: some kept `u` has `x` as its only
erased neighbour, and the same holds again once `x` is back. -/
inductive Zip (G : SimpleGraph V) : Finset V → Prop
  | all : Zip G univ
  | step {S : Finset V} {u x : V} : u ∈ S → out G S u = {x} → Zip G (insert x S) → Zip G S

theorem Zip.rebuilds [Nonempty V] (hG : Moore G k) {S : Finset V} (h : Zip G S) : Rebuilds G k S := by
  induction h with
  | all => exact rebuilds_univ hG
  | step hu hx _ ih => exact ih.zip hG hu hx

/-- kept vertices all of whose neighbours are kept -/
noncomputable def inner (G : SimpleGraph V) (S : Finset V) : Finset V := {v ∈ S | out G S v = ∅}

/-- one more vertex can be erased, at the cost of at most `1 + (m - 1) / k` inner vertices -/
theorem step (hG : Moore G k) (hk : 0 < k) {S : Finset V} (h : Zip G S) (hi : 0 < #(inner G S)) :
    ∃ S', Zip G S' ∧ #S' + 1 = #S ∧
      #(inner G S) ≤ #(inner G S') + 1 + (#(inner G S) - 1) / k := by
  obtain ⟨u, hu⟩ := card_pos.1 hi
  set U := inner G S with hU
  have hu' := mem_filter.1 hu
  let N : Finset V := {q | G.Adj u q}
  have hN : #N = k := hG.deg u
  let P : V → Finset V := fun q => {v ∈ U.erase u | v = q ∨ G.Adj q v}
  have dis : ∑ q ∈ N, #(P q) ≤ #U - 1 := by
    rw [← card_erase_of_mem hu, ← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun q _ => filter_subset _ _)
    · intro q hq q' hq' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv hv'
      simp only [N, mem_coe, mem_filter, mem_univ, true_and] at hq hq'
      simp only [P, mem_filter, mem_erase] at hv hv'
      rcases hv.2 with rfl | a <;> rcases hv'.2 with e | b
      · exact hne e
      · exact hG.tri u q' v hq' b hq
      · subst e; exact hG.tri u q v hq a hq'
      · exact (hG.quad u v q q' hq a hq' b).elim (fun e => hv.1.1 e.symm) hne
  obtain ⟨q, hq, hq'⟩ : ∃ q ∈ N, k * #(P q) ≤ #U - 1 := by
    by_contra n; push Not at n
    have hne : N.Nonempty := card_pos.1 (by omega)
    have := sum_lt_sum_of_nonempty hne n
    rw [sum_const, hN, ← mul_sum, smul_eq_mul] at this
    exact absurd (Nat.lt_of_mul_lt_mul_left this) (by omega)
  have huq : G.Adj u q := by simpa [N] using hq
  have hqS : q ∈ S := by
    by_contra c
    have : q ∈ out G S u := mem_out.2 ⟨huq, c⟩
    rw [hu'.2] at this; simp at this
  refine ⟨S.erase q, .step (u := u) (x := q) (mem_erase.2 ⟨huq.ne, hu'.1⟩) ?_ (by rwa [insert_erase hqS]),
    card_erase_add_one hqS, ?_⟩
  · ext v
    rw [mem_out, mem_singleton, mem_erase]
    constructor
    · rintro ⟨a, b⟩
      by_contra c
      have : v ∈ out G S u := mem_out.2 ⟨a, fun d => b ⟨c, d⟩⟩
      rw [hu'.2] at this; simp at this
    · rintro rfl; exact ⟨huq, fun c => c.1 rfl⟩
  · have s : U ⊆ inner G (S.erase q) ∪ insert u (P q) := by
      intro v hv
      have hv' := mem_filter.1 hv
      by_cases e : v = u
      · simp [e]
      by_cases a : v = q ∨ G.Adj q v
      · exact mem_union_right _ (mem_insert_of_mem (mem_filter.2 ⟨mem_erase.2 ⟨e, hv⟩, a⟩))
      · push Not at a
        refine mem_union_left _ (mem_filter.2 ⟨mem_erase.2 ⟨a.1, hv'.1⟩, ?_⟩)
        ext w
        rw [mem_out, mem_erase]
        refine iff_of_false ?_ (by simp)
        rintro ⟨b, c⟩
        by_cases d : w = q
        · exact a.2 (d ▸ b.symm)
        · have : w ∈ out G S v := mem_out.2 ⟨b, fun x => c ⟨d, x⟩⟩
          rw [hv'.2] at this; simp at this
    have c1 := (card_le_card s).trans (card_union_le _ _)
    have c2 := card_insert_le u (P q)
    have c3 : #(P q) ≤ (#U - 1) / k := (Nat.le_div_iff_mul_le hk).2 (by rw [mul_comm]; exact hq')
    omega

/-- inner vertices guaranteed after `m` steps -/
def left (k n : ℕ) : ℕ → ℕ
  | 0 => n
  | m + 1 => left k n m - 1 - (left k n m - 1) / k

theorem many (hG : Moore G k) (hk : 2 ≤ k) (m : ℕ) (hm : ∀ i < m, 0 < left k (Fintype.card V) i) :
    ∃ S, Zip G S ∧ #S + m = Fintype.card V ∧ left k (Fintype.card V) m ≤ #(inner G S) := by
  induction m with
  | zero =>
    refine ⟨univ, .all, by simp, ?_⟩
    have : inner G (univ : Finset V) = univ := by ext; simp [inner, out]
    rw [this, card_univ]; rfl
  | succ m ih =>
    obtain ⟨S, h1, h2, h3⟩ := ih fun i hi => hm i (by omega)
    have h4 := hm m (by omega)
    obtain ⟨S', s1, s2, s3⟩ := step hG (by omega) h1 (h4.trans_le h3)
    refine ⟨S', s1, by omega, ?_⟩
    have mono : ∀ a b, 0 < a → a ≤ b → a + (b - 1) / k ≤ b + (a - 1) / k := by
      intro a b ha hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have : (a - 1 + d) / k ≤ (a - 1) / k + d := by
        rw [← Nat.add_mul_div_right _ _ (by omega : 0 < k)]
        exact Nat.div_le_div_right (by nlinarith)
      rw [show a + d - 1 = a - 1 + d by omega]
      omega
    have h5 := mono _ _ h4 h3
    change left k (Fintype.card V) m - 1 - (left k (Fintype.card V) m - 1) / k ≤ _
    generalize (left k (Fintype.card V) m - 1) / k = A at *
    generalize (#(inner G S) - 1) / k = B at *
    omega

/-- A Moore graph of degree `k` has `k^2 + 1` vertices. -/
theorem card_moore [Nonempty V] (hG : Moore G k) : Fintype.card V = k ^ 2 + 1 := by
  obtain ⟨r⟩ := ‹Nonempty V›
  let N : Finset V := {q | G.Adj r q}
  have hN : #N = k := hG.deg r
  let L : V → Finset V := fun q => ({v | G.Adj q v} : Finset V).erase r
  have hL : ∀ q ∈ N, #(L q) = k - 1 := fun q hq => by
    rw [card_erase_of_mem (by simpa [N] using (mem_filter.1 hq).2.symm), hG.deg]
  have e : (univ : Finset V) = insert r (N ∪ N.biUnion L) := by
    ext v
    simp only [mem_univ, true_iff, mem_insert, mem_union, mem_biUnion]
    by_cases h : v = r
    · exact .inl h
    by_cases a : G.Adj r v
    · exact .inr (.inl (by simpa [N] using a))
    · obtain ⟨w, w1, w2⟩ := hG.diam r v (Ne.symm h) a
      exact .inr (.inr ⟨w, by simpa [N] using w1, by simp [L, h, w2]⟩)
  have d1 : Disjoint N (N.biUnion L) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨w, w1, w2⟩ := mem_biUnion.1 hv'
    simp only [N, L, mem_filter, mem_univ, true_and, mem_erase] at hv w1 w2
    exact hG.tri r w v w1 w2.2 hv
  have d2 : #(N.biUnion L) = k * (k - 1) := by
    rw [card_biUnion, sum_congr rfl hL, sum_const, hN, smul_eq_mul]
    intro q hq q' hq' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    simp only [N, L, mem_coe, mem_filter, mem_univ, true_and, mem_erase] at hq hq' hv hv'
    exact (hG.quad r v q q' hq hv.2 hq' hv'.2).elim (fun e => hv.1 e.symm) hne
  rw [← card_univ, e, card_insert_of_notMem, card_union_of_disjoint d1, hN, d2]
  · rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  · simp [N, L]

/-- **262 vertices.** Every Moore graph of degree 57 has 2,988 vertices from which the other 262 come
back one at a time. -/
theorem zip57 [Nonempty V] (hG : Moore G 57) : ∃ S, Zip G S ∧ #S = 2988 := by
  have c := card_moore hG
  obtain ⟨S, h1, h2, -⟩ := many hG (by norm_num) 262 (by rw [c]; decide +kernel)
  exact ⟨S, h1, by omega⟩

/-- Fewer erased vertices are easier: put some of them back first. -/
theorem Zip.more {S : Finset V} (h : Zip G S) (n : ℕ) (h1 : #S ≤ n) (h2 : n ≤ Fintype.card V) :
    ∃ T, Zip G T ∧ #T = n := by
  induction h with
  | all => exact ⟨univ, .all, by rw [card_univ] at *; omega⟩
  | @step S u x hu hx h ih =>
    rcases h1.eq_or_lt with e | e
    · exact ⟨S, .step hu hx h, e⟩
    · exact ih ((card_insert_le _ _).trans e)

/-- Some 249 vertices of every Moore graph of degree 57 can be erased, and the
induced graph on the other 3,001 determines the graph. -/
theorem zip249 [Nonempty V] (hG : Moore G 57) : ∃ S : Finset V, #S = 3001 ∧ Zip G S ∧ Rebuilds G 57 S := by
  obtain ⟨S, h1, h2⟩ := zip57 hG
  obtain ⟨T, t1, t2⟩ := h1.more 3001 (by omega) (by rw [card_moore hG]; norm_num)
  exact ⟨T, t2, t1, t1.rebuilds hG⟩

end One
