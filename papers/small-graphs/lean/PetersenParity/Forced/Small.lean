import PetersenParity.Forced.Core
/-! # All small patterns at once

`small`: if the search ends only in listed states, and each listed state is a known pattern, the exception `X`, or has a part in
which every point has three neighbours, then every pattern of the allowed size occurs. -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Forced
open PetersenParity Finset
universe u v

theorem Occ.trans {U V W : Type*} {K : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W} (h1 : Occ G K) (h2 : Occ K H) : Occ G H := by
  obtain ⟨f⟩ := h1; obtain ⟨g⟩ := h2; exact ⟨g.trans f⟩

theorem _root_.PetersenParity.Girth5.part {U W : Type*} {H : SimpleGraph W} {K : SimpleGraph U} (g : Girth5 H) (f : K ↪g H) : Girth5 K :=
  ⟨fun a b c => g.tri (f.map_adj_iff.2 a) (f.map_adj_iff.2 b) (f.map_adj_iff.2 c),
   fun n a b c d => f.injective (g.uniq (f.injective.ne n) (f.map_adj_iff.2 a) (f.map_adj_iff.2 b) (f.map_adj_iff.2 c) (f.map_adj_iff.2 d))⟩

theorem TwoDeg.part {U W : Type*} {H : SimpleGraph W} {K : SimpleGraph U} (t : TwoDeg H) (f : K ↪g H) : TwoDeg K := by
  intro S hS
  obtain ⟨v, hv, h⟩ := t (S.map f.toEmbedding) (hS.map)
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hv
  refine ⟨x, hx, fun N hN hN' => ?_⟩
  rw [← card_map f.toEmbedding]
  refine h _ (map_subset_map.2 hN) fun w hw => ?_
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hw
  exact f.map_adj_iff.2 (hN' y hy)

open Classical in
/-- Any `s` points span at most `s + 5` lines. -/
def Sparse {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ S : Finset W, ∑ v ∈ S, (S.filter fun w => H.Adj v w).card ≤ 2 * (S.card + 5)

theorem Sparse.part {U W : Type*} {H : SimpleGraph W} {K : SimpleGraph U} (t : Sparse H) (f : K ↪g H) : Sparse K := by
  classical
  intro S
  have h := t (S.map f.toEmbedding)
  rw [card_map, sum_map] at h
  refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) h
  rw [filter_map, card_map]
  congr 1
  ext w
  simp only [mem_filter, Function.comp]
  exact and_congr_right fun _ => f.map_adj_iff.symm

/-- All pairs that are not joined. -/
def compl (n T : ℕ) : ℕ := (List.range n).foldl (fun N i => (List.range n).foldl (fun N j =>
  if i == j || adj T i j || adj T j i then N else N ||| 1 <<< (64 * i + j)) N) 0

/-- The places `p` of `(n, A)` carry an induced copy of `(t, T)`. -/
def copy (n A : ℕ) (p : List ℕ) (t T : ℕ) : Bool := wf n A (compl n A) && shows t T A (compl n A) n p

theorem copy_sound {U : Type*} {K : SimpleGraph U} (g : Girth5 K) {n A t T : ℕ} {p : List ℕ} (h : Occ K (pat n A))
    (c : copy n A p t T = true) : Occ K (pat t T) := by
  rw [copy, Bool.and_eq_true] at c
  obtain ⟨φ, hφ⟩ := drawn c.1 h
  exact shows_sound g hφ c.2

/-- Every point of the set `M` has three neighbours in `M`. -/
def high (m A M : ℕ) : Bool := decide (m ≤ 16) && wf m A 0 && anyB (fun _ => true) 1 M && decide (M < 2 ^ m) &&
  (List.range m).all fun i => !tb M i || Nat.ble 3 (cnt 16 (Nat.land (rw' A i) M))

theorem high_sound {U : Type*} {K : SimpleGraph U} {m A M : ℕ} (h : Occ K (pat m A)) (c : high m A M = true) : ¬ TwoDeg K := by
  classical
  simp only [high, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at c
  obtain ⟨⟨⟨⟨hm, c1⟩, c2⟩, c3⟩, c4⟩ := c
  obtain ⟨φ, hφ⟩ := drawn c1 h
  have lt : ∀ i, tb M i = true → i < m := fun i hi => by
    by_contra q
    rw [tb_eq, Nat.testBit_lt_two_pow (lt_of_lt_of_le c3 (Nat.pow_le_pow_right (by decide) (by omega)))] at hi
    exact Bool.noConfusion hi
  intro t
  obtain ⟨i0, h0, -⟩ := anyB_spec c2
  obtain ⟨v, hv, h'⟩ := t (((range m).filter fun i => tb M i = true).image φ) ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨by simpa using lt _ h0, h0⟩)⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
  obtain ⟨hi, hi'⟩ := mem_filter.1 hi
  have hi : i < m := by simpa using hi
  have h3 := (c4 i hi).resolve_left (by rw [hi']; decide)
  have h3 : 3 ≤ cnt 16 (Nat.land (rw' A i) M) := Nat.le_of_ble_eq_true h3
  rw [cnt_eq ((range m).filter fun j => tb (Nat.land (rw' A i) M) j = true) (fun j => by
    rw [mem_filter, mem_range]; exact ⟨fun q => ⟨lt _ (tb_land.1 q).2, q⟩, fun q => q.2⟩)] at h3
  have := h' (((range m).filter fun j => tb (Nat.land (rw' A i) M) j = true).image φ) (image_subset_image fun j hj => by
    rw [mem_filter] at hj ⊢; exact ⟨hj.1, (tb_land.1 hj.2).2⟩) (fun w hw => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
      have := tb_rw.1 (tb_land.1 (mem_filter.1 hj).2).1
      exact (hφ.adj _ _ this.1 this.2).2.2)
  rw [card_image_of_injOn fun a ha b hb e => hφ.inj a (by simpa using (mem_filter.1 ha).1) b (by simpa using (mem_filter.1 hb).1) e] at this
  omega

/-- A certificate for one listed state `(m, A)`: a copy of the exception, a part with three neighbours everywhere, or a pattern
from the list `R`. -/
def okLeaf (R : List (ℕ × ℕ)) (X : ℕ × ℕ) (e : ℕ × ℕ × ℕ × List ℕ) : Bool := match e.2.2.1 with
  | 0 => copy e.1 e.2.1 e.2.2.2 X.1 X.2
  | 1 => high e.1 e.2.1 (e.2.2.2.headD 0)
  | j + 2 => match R[j]? with
    | some r => copy r.1 r.2 e.2.2.2 e.1 e.2.1
    | none => false

variable {V : Type v} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

theorem okLeaf_sound (hG : Moore G k) {U : Type*} {H : SimpleGraph U} (g : Girth5 H) (t : TwoDeg H) {R : List (ℕ × ℕ)} {X : ℕ × ℕ}
    (hX : ¬ Occ H (pat X.1 X.2)) (hR : ∀ r ∈ R, Occ G (pat r.1 r.2)) {e : ℕ × ℕ × ℕ × List ℕ} (he : okLeaf R X e = true)
    (h : Occ H (pat e.1 e.2.1)) : Occ G (pat e.1 e.2.1) := by
  obtain ⟨m, A, j, p⟩ := e
  rcases j with _ | _ | j
  · exact absurd (copy_sound g h he) hX
  · exact absurd t (high_sound h he)
  · dsimp only [okLeaf] at he h ⊢
    cases hr : R[j]? with
    | none => rw [hr] at he; exact Bool.noConfusion he
    | some r => rw [hr] at he; exact copy_sound hG.girth5 (hR r (List.mem_of_getElem? hr)) he

theorem small (hG : Moore G k) [Nonempty V] (hk : 57 ≤ k) {R : List (ℕ × ℕ)} {X : ℕ × ℕ} (hR : ∀ r ∈ R, Occ G (pat r.1 r.2))
    {D : List (ℕ × ℕ × ℕ × List ℕ)} {L : List (ℕ × ℕ)} (hL : D.map (fun e => (e.1, e.2.1)) = L) (hD : ∀ e ∈ D, okLeaf R X e = true)
    {nmax f f' K : ℕ} {b : Bool} (hK : 0 < K) (hrun : Run L nmax 10 b f f' K) (hn : nmax ≤ 16) (n : ℕ) :
    ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj], Fintype.card W = n → n ≤ nmax →
      Girth5 H → TwoDeg H → ¬ Occ H (pat X.1 X.2) → (b = true → Sparse H) → Occ G H := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W _ _ H _ hW hn' g t hX hs
  by_cases hne : Nonempty W
  · have hsub : ∀ S : Finset W, S.Nonempty → Occ G (H.induce ((S : Set W)ᶜ)) := by
      intro S hS
      have f : H.induce ((S : Set W)ᶜ) ↪g H := SimpleGraph.Embedding.induce _
      have lt : Fintype.card ↥((S : Set W)ᶜ) < n := by
        rw [← hW]
        obtain ⟨x, hx⟩ := hS
        exact Fintype.card_subtype_lt (x := x) (by simpa using hx)
      exact ih _ lt _ _ rfl (by omega) (g.part f) (t.part f) (fun h => hX (Occ.trans ⟨f⟩ h)) fun hb => (hs hb).part f
    have hsum : b = true → (∀ w, 2 ≤ H.degree w) → ∑ w, (H.degree w - 2) ≤ 10 := by
      intro hb hd
      have h1 : ∑ v, ((univ : Finset W).filter fun w => H.Adj v w).card ≤ 2 * ((univ : Finset W).card + 5) := by
        convert hs hb univ
      have h2 : ∑ v, ((univ : Finset W).filter fun w => H.Adj v w).card = ∑ v, ((H.degree v - 2) + 2) :=
        sum_congr rfl fun v _ => by
          rw [Nat.sub_add_cancel (hd v), ← H.card_neighborFinset_eq_degree]; congr 1; ext w; simp
      rw [h2, sum_add_distrib, sum_const, smul_eq_mul] at h1
      omega
    rcases core hG g t hK hrun hn (by omega) hk hsum hsub with h | ⟨p, hp, ⟨i⟩⟩
    · exact h
    · rw [← hL] at hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      exact Occ.trans (okLeaf_sound hG g t hX hR (hD e he) ⟨i.toEmbedding⟩) ⟨i.symm.toEmbedding⟩
  · rw [not_nonempty_iff] at hne
    exact ⟨⟨⟨fun w => hne.elim w, fun w => hne.elim w⟩, fun {w} => hne.elim w⟩⟩

/-! ### Three neighbours everywhere -/

/-- The search from a point with three neighbours. -/
def par3 (L : List (ℕ × ℕ)) : Par := ⟨fun m A => mem m A L, fun _ _ _ _ => false, 3, 11, 0, false⟩

/-- A graph on at most 11 points in which every point has three neighbours contains a listed graph. -/
theorem three_sound {L : List (ℕ × ℕ)} {f : ℕ} (hrun : go (par3 L) f 1 0 0 0 = true) {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (g : Girth5 H) (hd : ∀ w, 3 ≤ H.degree w) (hW : Fintype.card W ≤ 11) :
    ∃ p ∈ L, Occ H (pat p.1 p.2) := by
  have hl : ∀ s t, H.Adj s t → End H s t → End H t s → False := by
    rintro s t - ⟨a, ha⟩ -
    have : H.neighborFinset s ⊆ {t, a} := fun w hw => by
      rw [mem_insert, mem_singleton]
      by_contra c
      push Not at c
      have h1 := (ha w (by simpa using hw) c.1).resolve_left c.2
      have h2 := hd w
      unfold Two at h1; omega
    have h1 := (card_le_card this).trans card_le_two
    rw [H.card_neighborFinset_eq_degree] at h1
    have := hd s; omega
  have o := Classical.arbitrary W
  have a0 : ∀ i j, adj 0 i j = true → False := fun i j q => by simp [adj] at q
  have z : ∀ i, tb 0 i = false := fun i => by rw [tb_eq]; exact Nat.zero_testBit i
  have h0 : Part H o (fun _ => o) 1 0 0 0 := ⟨⟨by decide, fun i hi j hj _ => by omega, fun i j _ _ q => (a0 _ _ q).elim,
    fun i j _ q => (a0 _ _ q).elim⟩, rfl, fun i _ q => by rw [z] at q; exact Bool.noConfusion q,
    fun i q => by rw [z] at q; exact Bool.noConfusion q, fun i _ => z i, fun C _ ho _ _ => ho⟩
  exact go_sound (par3 L) (H := H) ⟨g, (by decide : 2 ≤ 3), hd, hW, hl, fun h => Bool.noConfusion h⟩ (by decide : 11 ≤ 16)
    (fun m P A S φ h hP hm => ⟨_, mem_spec hm, h.occ hP⟩) (fun _ _ _ _ _ _ h => Bool.noConfusion h) f _ _ _ _ _ h0 hrun

/-- Without the patterns of the list, every set has a point with at most two neighbours in it. -/
theorem twoDeg_of {L : List (ℕ × ℕ)} {f : ℕ} (hrun : go (par3 L) f 1 0 0 0 = true) {W : Type*} {H : SimpleGraph W} (g : Girth5 H)
    (hL : ∀ p ∈ L, ¬ Occ H (pat p.1 p.2))
    (h : ∀ S : Finset W, (∀ v ∈ S, ∃ N ⊆ S, (∀ w ∈ N, H.Adj v w) ∧ 3 ≤ N.card) → S.card ≤ 11) : TwoDeg H := by
  classical
  intro S hS
  by_contra c
  push Not at c
  have c : ∀ v ∈ S, ∃ N ⊆ S, (∀ w ∈ N, H.Adj v w) ∧ 3 ≤ N.card := fun v hv => by
    obtain ⟨N, h1, h2, h3⟩ := c v hv; exact ⟨N, h1, h2, h3⟩
  have : Nonempty ↥(S : Set W) := hS.to_subtype
  have f : H.induce (S : Set W) ↪g H := SimpleGraph.Embedding.induce _
  have key : ∀ v, 3 ≤ (H.induce (S : Set W)).degree v := by
    intro v
    obtain ⟨N, h1, h2, h3⟩ := c v v.2
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine h3.trans (card_le_card_of_surjOn (fun w : ↥(S : Set W) => (w : W)) fun w hw => ?_)
    exact ⟨⟨w, h1 hw⟩, by simpa using h2 w hw, rfl⟩
  obtain ⟨p, hp, h'⟩ := three_sound hrun (g.part f) key (by
    have := h S c
    rwa [← Fintype.card_coe] at this)
  exact hL p hp (Occ.trans ⟨f⟩ h')

/-- In a sparse graph such a set has at most ten points. -/
theorem Sparse.le {W : Type*} {H : SimpleGraph W} (hs : Sparse H) (S : Finset W)
    (h : ∀ v ∈ S, ∃ N ⊆ S, (∀ w ∈ N, H.Adj v w) ∧ 3 ≤ N.card) : S.card ≤ 11 := by
  classical
  have h1 := hs S
  have h2 : ∑ _v ∈ S, 3 ≤ ∑ v ∈ S, (S.filter fun w => H.Adj v w).card := sum_le_sum fun v hv => by
    obtain ⟨N, a, b, c⟩ := h v hv
    exact c.trans (card_le_card fun w hw => mem_filter.2 ⟨a hw, b w hw⟩)
  rw [sum_const, smul_eq_mul] at h2
  have h3 : ∑ v ∈ S, (S.filter fun w => H.Adj v w).card ≤ 2 * (S.card + 5) := by convert h1
  omega
end PetersenParity.Forced
