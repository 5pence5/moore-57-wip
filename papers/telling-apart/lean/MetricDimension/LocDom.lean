import MetricDimension.Moore

/-! The smallest locating-dominating set of a Moore graph of degree 57 has 112 vertices. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The vertices outside `S` have different, nonempty sets of neighbours in `S`. -/
def LocDom (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  (∀ u ∉ S, (code G S u).Nonempty) ∧ ∀ u ∉ S, ∀ v ∉ S, code G S u = code G S v → u = v

lemma mem_code {S : Finset V} {v s : V} : s ∈ code G S v ↔ s ∈ S ∧ G.Adj v s := by simp [code]

lemma LocDom.mono {S T : Finset V} (h : LocDom G S) (hST : S ⊆ T) : LocDom G T := by
  refine ⟨fun u hu => ?_, fun u hu v hv he => ?_⟩
  · obtain ⟨s, hs⟩ := h.1 u fun hh => hu (hST hh)
    exact ⟨s, mem_code.mpr ⟨hST (mem_code.mp hs).1, (mem_code.mp hs).2⟩⟩
  · refine h.2 u (fun hh => hu (hST hh)) v (fun hh => hv (hST hh)) ?_
    ext s
    have := congrArg (s ∈ ·) he
    simp only [mem_code, eq_iff_iff] at this ⊢
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, (this.mp ⟨hST a, b⟩).2⟩
    · rintro ⟨a, b⟩; exact ⟨a, (this.mpr ⟨hST a, b⟩).2⟩

lemma deg_card {k : ℕ} (h : IsMoore G k) (v : V) : (G.neighborFinset v).card = k := by
  rw [G.card_neighborFinset_eq_degree]; exact h.regular v

/-- Two nonadjacent vertices cannot see almost all of `S`. -/
lemma far {k : ℕ} (h : IsMoore G k) {S : Finset V} (hS : LocDom G S) {a b : V} (hab : a ≠ b)
    (hn : ¬ G.Adj a b) : k ≤ (S.filter fun s => ¬ G.Adj a s ∧ ¬ G.Adj b s).card + 3 := by
  obtain ⟨w, aw, bw⟩ := h.diamTwo a b hab hn
  set R := S.filter fun s => ¬ G.Adj a s ∧ ¬ G.Adj b s with hR
  let N := ((G.neighborFinset w).erase a).erase b
  have hN : ∀ u, u ∈ N ↔ u ≠ b ∧ u ≠ a ∧ G.Adj w u := fun u => by simp [N]
  have cN : N.card = k - 1 - 1 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, deg_card h]
    · simpa using aw.symm
    · simp [bw.symm, hab.symm]
  let Bad := N.filter fun u => ∃ r ∈ R, u = r ∨ G.Adj u r
  have h1 : (N \ Bad).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu v hv => ?_
    have aux : ∀ u ∈ N \ Bad, u ∉ S ∧ code G S u = {w} := by
      intro u hu
      simp only [mem_sdiff, Bad, mem_filter, not_and, not_exists, not_or] at hu
      obtain ⟨uN, hu⟩ := hu
      have hu := hu uN
      obtain ⟨ub, ua, wu⟩ := (hN u).mp uN
      have uS : u ∉ S := fun hh => (hu u (by
        rw [hR, mem_filter]
        exact ⟨hh, fun e => h.tri aw e wu, fun e => h.tri bw e wu⟩)).1 rfl
      refine ⟨uS, Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hS.1 u uS, fun s hs => ?_⟩⟩
      obtain ⟨sS, us⟩ := mem_code.mp hs
      by_contra hsw
      by_cases e1 : G.Adj a s
      · exact hsw (h.uniq (Ne.symm ua) e1 us aw wu.symm)
      by_cases e2 : G.Adj b s
      · exact hsw (h.uniq (Ne.symm ub) e2 us bw wu.symm)
      exact (hu s (by rw [hR, mem_filter]; exact ⟨sS, e1, e2⟩)).2 us
    obtain ⟨uS, cu⟩ := aux u hu
    obtain ⟨vS, cv⟩ := aux v hv
    exact hS.2 u uS v vS (cu.trans cv.symm)
  have h2 : Bad.card ≤ R.card := by
    have : ∀ u ∈ Bad, ∃ r ∈ R, u = r ∨ G.Adj u r := fun u hu => (mem_filter.mp hu).2
    choose! f f1 f2 using this
    refine Finset.card_le_card_of_injOn f (fun u hu => f1 u hu) fun u hu v hv he => ?_
    have wu := ((hN u).mp (mem_filter.mp hu).1).2.2
    have wv := ((hN v).mp (mem_filter.mp hv).1).2.2
    have hw : w ≠ f u := fun e => by
      have := f1 u hu
      rw [← e, hR, mem_filter] at this
      exact this.2.1 aw
    rcases f2 u hu with e1 | e1 <;> rcases f2 v hv with e2 | e2
    · rw [e1, e2, he]
    · rw [← he, ← e1] at e2; exact (h.tri wu wv e2.symm).elim
    · rw [he, ← e2] at e1; exact (h.tri wu wv e1).elim
    · exact h.uniq hw wu e1.symm wv (he ▸ e2.symm)
  have h3 : (N \ Bad).card + Bad.card = N.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  omega

/-- The members of `S` that are neither neighbours of `a` other than `b`, nor of `b` other than `a`. -/
def rest (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (a b : V) : Finset V :=
  S \ ((G.neighborFinset a).erase b ∪ (G.neighborFinset b).erase a)

lemma rest_comm (S : Finset V) (a b : V) : rest G S a b = rest G S b a := by
  simp [rest, Finset.union_comm]

lemma mem_rest {S : Finset V} {a b s : V} (hs : s ∈ S) (h1 : s ≠ b → ¬ G.Adj a s)
    (h2 : s ≠ a → ¬ G.Adj b s) : s ∈ rest G S a b := by
  simp only [rest, mem_sdiff, mem_union, mem_erase, SimpleGraph.mem_neighborFinset]
  exact ⟨hs, fun hh => hh.elim (fun e => h1 e.1 e.2) fun e => h2 e.1 e.2⟩

/-- If two neighbours of `b` are missing, each present neighbour of `a` needs help from the rest. -/
lemma two_missing {k : ℕ} (h : IsMoore G k) {S : Finset V} (hS : LocDom G S) {a b : V}
    (hab : G.Adj a b) {m : V × V} (hm : m.1 ≠ m.2)
    (h1 : G.Adj b m.1 ∧ m.1 ≠ a ∧ m.1 ∉ S) (h2 : G.Adj b m.2 ∧ m.2 ≠ a ∧ m.2 ∉ S) :
    ((G.neighborFinset a).erase b ∩ S).card ≤ 2 * (rest G S a b).card := by
  set R := rest G S a b with hR
  let j : Bool → V := fun t => if t then m.1 else m.2
  have hj : ∀ t, G.Adj b (j t) ∧ j t ≠ a ∧ j t ∉ S := fun t => by cases t <;> simp [j, h1, h2]
  have main : ∀ i ∈ (G.neighborFinset a).erase b ∩ S, ∃ q : V × Bool, q.1 ∈ R ∧
      ∃ x, x ≠ a ∧ G.Adj x i ∧ G.Adj x (j q.2) ∧ (x = q.1 ∨ G.Adj x q.1) := by
    intro i hi
    simp only [mem_inter, mem_erase, SimpleGraph.mem_neighborFinset] at hi
    obtain ⟨⟨ib, ai⟩, iS⟩ := hi
    have cell : ∀ t, ∃ x, G.Adj x i ∧ G.Adj x (j t) := fun t => by
      obtain ⟨bj, ja, jS⟩ := hj t
      have ne : i ≠ j t := fun e => jS (e ▸ iS)
      have nad : ¬ G.Adj i (j t) := fun e => ib (h.uniq (Ne.symm ja) ai e.symm hab bj.symm)
      obtain ⟨x, x1, x2⟩ := h.diamTwo i (j t) ne nad
      exact ⟨x, x1.symm, x2.symm⟩
    choose x xi xj using cell
    have xa : ∀ t, x t ≠ a := fun t e => h.tri hab (e ▸ xj t) (hj t).1
    have xb : ∀ t, x t ≠ b := fun t e => h.tri hab ai (e ▸ xi t)
    by_contra hcon
    push Not at hcon
    have no : ∀ t, ∀ r ∈ R, x t ≠ r ∧ ¬ G.Adj (x t) r := fun t r hr =>
      hcon (r, t) hr (x t) (xa t) (xi t) (xj t)
    have nax : ∀ t, ¬ G.Adj a (x t) := fun t e => h.tri e ai (xi t)
    have nbx : ∀ t, ¬ G.Adj b (x t) := fun t e => h.tri e (hj t).1 (xj t)
    have xS : ∀ t, x t ∉ S := fun t hh =>
      (no t _ (mem_rest hh (fun _ => nax t) fun _ => nbx t)).1 rfl
    have cx : ∀ t, code G S (x t) = {i} := fun t => by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_code.mpr ⟨iS, xi t⟩, fun s hs => ?_⟩
      obtain ⟨sS, xs⟩ := mem_code.mp hs
      by_contra hsi
      refine (no t s (mem_rest sS (fun _ e => hsi ?_) fun _ e => (hj t).2.2 ?_)).2 xs
      · exact h.uniq (Ne.symm (xa t)) e xs ai (xi t)
      · exact h.uniq (Ne.symm (xb t)) (hj t).1 (xj t) e xs ▸ sS
    have e := hS.2 _ (xS true) _ (xS false) ((cx true).trans (cx false).symm)
    have e2 := xj false
    rw [← e] at e2
    exact hm (h.uniq (xb true) (xj true) (hj true).1 e2 (hj false).1)
  choose! f f1 x x1 x2 x3 x4 using main
  have : ((G.neighborFinset a).erase b ∩ S).card ≤ (R ×ˢ (univ : Finset Bool)).card := by
    refine Finset.card_le_card_of_injOn f (fun i hi => by simpa using f1 i hi) fun i hi i' hi' he => ?_
    have e1 := x3 i hi
    have e2 := x3 i' hi'
    have r1 := x4 i hi
    have r2 := x4 i' hi'
    rw [← he] at e2 r2
    have hjr : j (f i).2 ≠ (f i).1 := fun e => by
      have := f1 i hi
      rw [← e] at this
      exact (hj _).2.2 (mem_sdiff.mp this).1
    have hx : x i = x i' := by
      rcases r1 with r1 | r1 <;> rcases r2 with r2 | r2
      · rw [r1, r2]
      · rw [← r1] at r2; exact (h.tri r2 e2 e1).elim
      · rw [← r2] at r1; exact (h.tri r1 e1 e2).elim
      · exact h.uniq hjr e1.symm r1.symm e2.symm r2.symm
    have a1 : G.Adj a i := by
      have := mem_coe.mp hi; simp only [mem_inter, mem_erase, SimpleGraph.mem_neighborFinset] at this
      exact this.1.2
    have a2 : G.Adj a i' := by
      have := mem_coe.mp hi'; simp only [mem_inter, mem_erase, SimpleGraph.mem_neighborFinset] at this
      exact this.1.2
    exact h.uniq (Ne.symm (x1 i hi)) a1 (x2 i hi) a2 (hx ▸ x2 i' hi')
  simpa [Finset.card_product, mul_comm] using this

/-- Two adjacent vertices cannot see almost all of `S`. -/
lemma near {k : ℕ} (h : IsMoore G k) {S : Finset V} (hS : LocDom G S) (hc : S.card + 3 = 2 * k)
    {a b : V} (hab : G.Adj a b) : k ≤ 3 * (rest G S a b).card := by
  set R := rest G S a b with hR
  let A := (G.neighborFinset a).erase b
  let B := (G.neighborFinset b).erase a
  have hA : ∀ v, v ∈ A ↔ v ≠ b ∧ G.Adj a v := fun v => by simp [A]
  have hB : ∀ v, v ∈ B ↔ v ≠ a ∧ G.Adj b v := fun v => by simp [B]
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun v h1 h2 =>
    h.tri hab ((hA v).mp h1).2 ((hB v).mp h2).2
  have cA : A.card = k - 1 := by rw [Finset.card_erase_of_mem (by simpa using hab), deg_card h]
  have cB : B.card = k - 1 := by rw [Finset.card_erase_of_mem (by simpa using hab.symm), deg_card h]
  have sA : (A ∩ S).card + (A \ S).card = A.card := Finset.card_inter_add_card_sdiff A S
  have sB : (B ∩ S).card + (B \ S).card = B.card := Finset.card_inter_add_card_sdiff B S
  have sS : R.card + ((A ∩ S).card + (B ∩ S).card) = S.card := by
    rw [← Finset.card_union_of_disjoint (hdis.mono Finset.inter_subset_left Finset.inter_subset_left),
      ← Finset.union_inter_distrib_right, Finset.inter_comm, add_comm]
    exact Finset.card_inter_add_card_sdiff S (A ∪ B)
  by_cases pB : 1 < (B \ S).card
  · obtain ⟨j1, h1, j2, h2, hne⟩ := Finset.one_lt_card.mp pB
    rw [mem_sdiff, hB] at h1 h2
    have := two_missing h hS hab (m := (j1, j2)) hne ⟨h1.1.2, h1.1.1, h1.2⟩ ⟨h2.1.2, h2.1.1, h2.2⟩
    change (A ∩ S).card ≤ 2 * R.card at this
    omega
  by_cases pA : 1 < (A \ S).card
  · obtain ⟨j1, h1, j2, h2, hne⟩ := Finset.one_lt_card.mp pA
    rw [mem_sdiff, hA] at h1 h2
    have := two_missing h hS hab.symm (m := (j1, j2)) hne ⟨h1.1.2, h1.1.1, h1.2⟩ ⟨h2.1.2, h2.1.1, h2.2⟩
    rw [rest_comm] at this
    change (B ∩ S).card ≤ 2 * R.card at this
    omega
  -- at most one vertex is missing on each side, so the rest has at most one member
  exfalso
  have k1 : 1 ≤ k := by
    rw [← deg_card h a]; exact card_pos.mpr ⟨b, by simpa using hab⟩
  have hsub : ∀ {c d : V}, G.Adj c d → ∀ i, i ≠ d → G.Adj c i → i ∉ S → code G S i ⊆ rest G S c d := by
    intro c d hcd i id ci _ s hs
    obtain ⟨sS, is⟩ := mem_code.mp hs
    exact mem_rest sS (fun _ e => h.tri ci e is)
      fun sc e => sc (h.uniq id is e ci.symm hcd.symm)
  have hcode : ∀ i ∈ (A \ S) ∪ (B \ S), i ∉ S ∧ code G S i = R := by
    intro i hi
    have hsb : i ∉ S ∧ code G S i ⊆ R := by
      rw [mem_union, mem_sdiff, mem_sdiff, hA, hB] at hi
      rcases hi with ⟨⟨e1, e2⟩, e3⟩ | ⟨⟨e1, e2⟩, e3⟩
      · exact ⟨e3, hsub hab i e1 e2 e3⟩
      · exact ⟨e3, by rw [hR, rest_comm]; exact hsub hab.symm i e1 e2 e3⟩
    refine ⟨hsb.1, Finset.eq_of_subset_of_card_le hsb.2 ?_⟩
    have := card_pos.mpr (hS.1 i hsb.1)
    omega
  have hone : ((A \ S) ∪ (B \ S)).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    hS.2 i (hcode i hi).1 j (hcode j hj).1 ((hcode i hi).2.trans (hcode j hj).2.symm)
  rw [Finset.card_union_of_disjoint (hdis.mono Finset.sdiff_subset Finset.sdiff_subset)] at hone
  have hex : ((A \ S) ∪ (B \ S)).Nonempty := by
    rw [← card_pos, Finset.card_union_of_disjoint (hdis.mono Finset.sdiff_subset Finset.sdiff_subset)]
    omega
  obtain ⟨i, hi⟩ := hex
  have := card_pos.mpr (hS.1 i (hcode i hi).1)
  rw [(hcode i hi).2] at this
  omega

/-- Step 1: two different vertices see at most 94 members of `S` in total. -/
lemma pair_le (h : IsMoore G 57) {S : Finset V} (hS : LocDom G S) (hc : S.card = 111) {a b : V}
    (hab : a ≠ b) : cnt G S a + cnt G S b ≤ 94 := by
  have un := Finset.card_union_add_card_inter (code G S a) (code G S b)
  by_cases e : G.Adj a b
  · have r := near h hS (by omega) e
    have hsub : rest G S a b ⊆ (S \ (code G S a ∪ code G S b)) ∪ {a, b} := by
      intro s hs
      simp only [rest, mem_sdiff, mem_union, mem_erase, SimpleGraph.mem_neighborFinset, mem_code,
        mem_insert, mem_singleton] at hs ⊢
      tauto
    have c1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have c2 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
    have c3 := Finset.card_sdiff_add_card_eq_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) :
        code G S a ∪ code G S b ⊆ S)
    have c4 : (code G S a ∩ code G S b).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs
      rw [mem_inter, mem_code, mem_code] at hs
      exact h.tri e hs.1.2 hs.2.2
    unfold cnt
    omega
  · have r := far h hS hab e
    have hsub : (S.filter fun s => ¬ G.Adj a s ∧ ¬ G.Adj b s) ⊆ S \ (code G S a ∪ code G S b) := by
      intro s hs
      simp only [mem_sdiff, mem_union, mem_code, mem_filter] at hs ⊢
      tauto
    have c1 := Finset.card_le_card hsub
    have c3 := Finset.card_sdiff_add_card_eq_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) :
        code G S a ∪ code G S b ⊆ S)
    have c4 : (code G S a ∩ code G S b).card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht => by
      rw [mem_inter, mem_code, mem_code] at hs ht
      exact h.uniq hab hs.1.2 hs.2.2 ht.1.2 ht.2.2
    unfold cnt
    omega

/-- Stars share at most one vertex, so their sizes have a bounded sum. -/
lemma stars {k : ℕ} (h : IsMoore G k) (S U : Finset V) :
    2 * ∑ u ∈ U, cnt G S u + U.card ≤ 2 * S.card + U.card * U.card := by
  have key : 2 * ∑ u ∈ U, cnt G S u + U.card ≤ 2 * (U.biUnion (code G S)).card + U.card * U.card := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert a U ha ih =>
      rw [Finset.sum_insert ha, Finset.biUnion_insert, Finset.card_insert_of_notMem ha]
      have un := Finset.card_union_add_card_inter (code G S a) (U.biUnion (code G S))
      have hin : (code G S a ∩ U.biUnion (code G S)).card ≤ U.card := by
        rw [Finset.inter_biUnion]
        refine Finset.card_biUnion_le.trans ?_
        calc _ ≤ ∑ u ∈ U, 1 := Finset.sum_le_sum fun u hu =>
              Finset.card_le_one.mpr fun s hs t ht => by
                rw [mem_inter, mem_code, mem_code] at hs ht
                exact h.uniq (fun e : a = u => ha (by rw [e]; exact hu)) hs.1.2 hs.2.2 ht.1.2 ht.2.2
          _ = U.card := by simp
      have e1 : cnt G S a = (code G S a).card := rfl
      nlinarith
  have : (U.biUnion (code G S)).card ≤ S.card :=
    Finset.card_le_card (Finset.biUnion_subset.mpr fun u _ => Finset.filter_subset _ _)
  omega

/-- Twice the excess of a vertex that sees `c` members of `S`, after removing ten times its length. -/
def gain (c : ℕ) : ℤ := max (((c : ℤ) - 2) * (c - 19)) (c * (c - 20))

lemma gain_chord {c m M α β : ℤ} (h1 : m ≤ c) (h2 : c ≤ M)
    (a1 : (m - 2) * (m - 19) ≤ α * m + β) (a2 : m * (m - 20) ≤ α * m + β)
    (b1 : (M - 2) * (M - 19) ≤ α * M + β) (b2 : M * (M - 20) ≤ α * M + β) (hα : m < M) :
    max ((c - 2) * (c - 19)) (c * (c - 20)) ≤ α * c + β := by
  refine max_le ?_ ?_
  · by_contra hh
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
      mul_le_mul_of_nonneg_left a1 (sub_nonneg.mpr h2), mul_le_mul_of_nonneg_left b1 (sub_nonneg.mpr h1)]
  · by_contra hh
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
      mul_le_mul_of_nonneg_left a2 (sub_nonneg.mpr h2), mul_le_mul_of_nonneg_left b2 (sub_nonneg.mpr h1)]

/-- Chord on `[20, 57]`. -/
lemma gain_a {c : ℕ} (h1 : 20 ≤ c) (h2 : c ≤ 57) : gain c ≤ 57 * c - 1122 :=
  gain_chord (m := 20) (M := 57) (α := 57) (β := -1122) (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Chord on `[20, 37]`. -/
lemma gain_b {c : ℕ} (h1 : 20 ≤ c) (h2 : c ≤ 37) : gain c ≤ 36 * c - 702 :=
  gain_chord (m := 20) (M := 37) (α := 36) (β := -702) (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Chord on `[38, 56]`. -/
lemma gain_c {c : ℕ} (h1 : 38 ≤ c) (h2 : c ≤ 56) : gain c ≤ 74 * c - 2128 :=
  gain_chord (m := 38) (M := 56) (α := 74) (β := -2128) (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma gain_two {x y : ℕ} (hx : 20 ≤ x) (hy : 20 ≤ y) (hx' : x ≤ 57) (hy' : y ≤ 57)
    (hxy : x + y ≤ 94) : gain x + gain y ≤ 2800 := by
  rcases Nat.lt_or_ge 37 x with a | a <;> rcases Nat.lt_or_ge 37 y with b | b
  · have := gain_c a (by omega); have := gain_c b (by omega); omega
  · have := gain_a hx hx'; have := gain_b hy b; omega
  · have := gain_b hx a; have := gain_a hy hy'; omega
  · have := gain_b hx a; have := gain_b hy b; omega

lemma gain_three {x y z : ℕ} (hx : 20 ≤ x) (hy : 20 ≤ y) (hz : 20 ≤ z) (hx' : x ≤ 57)
    (hy' : y ≤ 57) (hz' : z ≤ 57) (hxy : x + y ≤ 94) (hxz : x + z ≤ 94) (hyz : y + z ≤ 94)
    (h : x + y + z ≤ 114) : gain x + gain y + gain z ≤ 2800 := by
  rcases Nat.lt_or_ge 37 x with a | a <;> rcases Nat.lt_or_ge 37 y with b | b <;>
    rcases Nat.lt_or_ge 37 z with c | c
  · have := gain_c a (by omega); have := gain_c b (by omega); have := gain_c c (by omega); omega
  · have := gain_c a (by omega); have := gain_c b (by omega); have := gain_b hz c; omega
  · have := gain_c a (by omega); have := gain_b hy b; have := gain_c c (by omega); omega
  · have := gain_a hx hx'; have := gain_b hy b; have := gain_b hz c; omega
  · have := gain_b hx a; have := gain_c b (by omega); have := gain_c c (by omega); omega
  · have := gain_b hx a; have := gain_a hy hy'; have := gain_b hz c; omega
  · have := gain_b hx a; have := gain_b hy b; have := gain_a hz hz'; omega
  · have := gain_b hx a; have := gain_b hy b; have := gain_b hz c; omega

/-- Step 2, upper side: few vertices see many members of `S`. -/
lemma gain_sum_le (h : IsMoore G 57) {S : Finset V} (hS : LocDom G S) (hc : S.card = 111) :
    ∑ v ∈ univ.filter (fun v => 20 ≤ cnt G S v), gain (cnt G S v) ≤ 2800 := by
  set T := univ.filter fun v => 20 ≤ cnt G S v with hT
  have lo : ∀ v ∈ T, 20 ≤ cnt G S v := fun v hv => (mem_filter.mp hv).2
  have hi : ∀ v, cnt G S v ≤ 57 := fun v => (cnt_le_degree S v).trans (h.regular v).le
  have cT : T.card ≤ 6 := by
    by_contra hh
    obtain ⟨U, hU, cU⟩ := Finset.exists_subset_card_eq (show 7 ≤ T.card by omega)
    have s1 := stars h S U
    have s2 : U.card * 20 ≤ ∑ u ∈ U, cnt G S u := by
      rw [← smul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ fun u hu => lo u (hU hu)
    rw [cU, hc] at s1
    rw [cU] at s2
    omega
  have s1 := stars h S T
  rw [hc] at s1
  have many : ∑ v ∈ T, gain (cnt G S v) ≤ 57 * ((∑ v ∈ T, cnt G S v : ℕ) : ℤ) - 1122 * T.card := by
    push_cast
    rw [Finset.mul_sum, mul_comm (1122 : ℤ), ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun v hv => gain_a (lo v hv) (hi v)
  have small : T.card = 2 ∨ T.card = 3 ∨ T.card ≠ 2 ∧ T.card ≠ 3 := by omega
  rcases small with c2 | c3 | ⟨c2, c3⟩
  · obtain ⟨x, y, hxy, e⟩ := Finset.card_eq_two.mp c2
    rw [e] at lo ⊢
    rw [Finset.sum_pair hxy]
    exact gain_two (lo x (by simp)) (lo y (by simp)) (hi x) (hi y) (pair_le h hS hc hxy)
  · obtain ⟨x, y, z, hxy, hxz, hyz, e⟩ := Finset.card_eq_three.mp c3
    rw [c3, e, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at s1
    rw [e] at lo ⊢
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, ← add_assoc]
    exact gain_three (lo x (by simp)) (lo y (by simp)) (lo z (by simp)) (hi x) (hi y) (hi z)
      (pair_le h hS hc hxy) (pair_le h hS hc hxz) (pair_le h hS hc hyz) (by omega)
  · by_cases c1 : T.card = 1
    · obtain ⟨x, e⟩ := Finset.card_eq_one.mp c1
      rw [e] at lo ⊢
      rw [Finset.sum_singleton]
      have := gain_a (lo x (by simp)) (hi x)
      have := hi x
      omega
    by_cases c0 : T.card = 0
    · rw [Finset.card_eq_zero.mp c0]; simp
    generalize hm : T.card = m at *
    interval_cases m <;> omega

/-- Step 2, lower side: the two totals force a large gain. -/
lemma gain_sum_ge (h : IsMoore G 57) {S : Finset V} (hS : LocDom G S) (hc : S.card = 111) :
    2954 ≤ ∑ v ∈ univ.filter (fun v => 20 ≤ cnt G S v), gain (cnt G S v) := by
  have a1 := sum_cnt_le (fun v => (h.regular v).le) S
  have a2 := sum_pairs_ge h.diamTwo S
  have a4 : (((univ \ S).filter fun v => cnt G S v = 1).card : ℤ) ≤ S.card := by
    exact_mod_cast card_one_le S hS.2
  have split : ∀ f : V → ℤ, ∑ v, f v = ∑ v ∈ univ \ S, f v + ∑ v ∈ S, f v := fun f =>
    (Finset.sum_sdiff (Finset.subset_univ S)).symm
  have hcard : ((univ \ S).card : ℤ) = 3139 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, h.card, hc] at this
    have : (univ \ S).card = 3139 := by omega
    exact_mod_cast this
  let pos : V → ℤ := fun v => if 20 ≤ cnt G S v then gain (cnt G S v) else 0
  have hpos : ∑ v ∈ univ.filter (fun v => 20 ≤ cnt G S v), gain (cnt G S v) = ∑ v, pos v := by
    rw [Finset.sum_filter]
  have small : ∀ v, ¬ 20 ≤ cnt G S v → (cnt G S v : ℤ) ≤ 19 := fun v hv => by
    have : cnt G S v ≤ 19 := by omega
    exact_mod_cast this
  have ins : ∑ v ∈ S, ((cnt G S v : ℤ) * (cnt G S v - 1) + cnt G S v - 20 * cnt G S v)
      ≤ ∑ v ∈ S, pos v := by
    refine Finset.sum_le_sum fun v _ => ?_
    have h0 : (0 : ℤ) ≤ cnt G S v := by positivity
    by_cases hv : 20 ≤ cnt G S v
    · simp only [pos, hv, ite_true]
      exact le_trans (by ring_nf; rfl) (le_max_right _ _)
    · simp only [pos, hv, ite_false]
      nlinarith [small v hv]
  have outs : ∑ v ∈ univ \ S, ((cnt G S v : ℤ) * (cnt G S v - 1) - 20 * cnt G S v + 38)
      ≤ ∑ v ∈ univ \ S, (pos v + 18 * if cnt G S v = 1 then 1 else 0) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have hne : 1 ≤ cnt G S v := card_pos.mpr (hS.1 v (mem_sdiff.mp hv).2)
    by_cases h1 : cnt G S v = 1
    · simp [pos, h1]
    have h2 : (2 : ℤ) ≤ cnt G S v := by exact_mod_cast (by omega : 2 ≤ cnt G S v)
    by_cases hv : 20 ≤ cnt G S v
    · simp only [pos, hv, h1, ite_true, ite_false]
      exact le_trans (by ring_nf; rfl) (add_le_add (le_max_left _ _) le_rfl)
    · simp only [pos, hv, h1, ite_false]
      nlinarith [small v hv]
  have e1 : (((univ \ S).filter fun v => cnt G S v = 1).card : ℤ)
      = ∑ v ∈ univ \ S, if cnt G S v = 1 then 1 else 0 := by simp
  have e2 : ((univ \ S).card : ℤ) = ∑ v ∈ univ \ S, 1 := by simp
  rw [hpos, split]
  rw [split] at a1 a2
  rw [hc] at a1 a2 a4
  rw [e1] at a4
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at ins outs
  rw [hcard] at outs
  push_cast at a1 a2 a4
  linarith

/-- **Theorem.** The smallest locating-dominating set of a Moore graph of degree 57 has exactly
112 vertices. -/
theorem locating_dominating_57 (h : IsMoore G 57) :
    IsLeast {s | ∃ S : Finset V, S.card = s ∧ LocDom G S} 112 := by
  constructor
  · obtain ⟨a, b, y, hab, hby, hya⟩ := h.edge (by norm_num)
    obtain ⟨c1, res⟩ := edgeSet_resolves (by norm_num) h hab hby hya
    have yS : y ∉ edgeSet G a b y := by
      simp only [edgeSet, mem_union, mem_erase, SimpleGraph.mem_neighborFinset, not_or]
      exact ⟨fun e => h.tri hab e.2 hby, fun e => e.1 rfl⟩
    have sub : edgeSet G a b y ⊆ insert y (edgeSet G a b y) := Finset.subset_insert _ _
    have mem : ∀ s, (s ≠ b ∧ G.Adj a s) ∨ (s ≠ a ∧ G.Adj b s) → s ∈ insert y (edgeSet G a b y) := by
      intro s hs
      simp only [edgeSet, mem_insert, mem_union, mem_erase, SimpleGraph.mem_neighborFinset]
      tauto
    refine ⟨insert y (edgeSet G a b y), by rw [Finset.card_insert_of_notMem yS, c1], ?_, ?_⟩
    · intro u hu
      obtain ⟨z, hz, hzb⟩ := Finset.exists_mem_ne
        (by rw [deg_card h]; norm_num : 1 < (G.neighborFinset a).card) b
      have haz : G.Adj a z := by simpa using hz
      by_cases ua : u = a
      · exact ⟨z, mem_code.mpr ⟨mem z (.inl ⟨hzb, haz⟩), ua ▸ haz⟩⟩
      by_cases ub : u = b
      · exact ⟨y, mem_code.mpr ⟨mem y (.inr ⟨hya, hby⟩), ub ▸ hby⟩⟩
      obtain ⟨i, i1, i2⟩ := h.diamTwo u a ua fun e => hu (mem u (.inl ⟨ub, e.symm⟩))
      have ib : i ≠ b := fun e => hu (mem u (.inr ⟨ua, (e ▸ i1).symm⟩))
      exact ⟨i, mem_code.mpr ⟨mem i (.inl ⟨ib, i2⟩), i1⟩⟩
    · intro u hu v hv he
      refine code_inj h.diamTwo (fun p q hpq => res p q fun s hs => hpq s (sub hs)) hu hv he
  · rintro s ⟨S, rfl, hS⟩
    by_contra hlt
    obtain ⟨T, hST, _, cT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
      (show S.card ≤ 111 by omega) (by rw [Finset.card_univ, h.card]; norm_num)
    have hT := hS.mono hST
    have := gain_sum_ge h hT cT
    have := gain_sum_le h hT cT
    omega

end MetricDimension
