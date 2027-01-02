import Mathlib

/-! # Small dense pieces in graphs of any girth close to the Moore bound -/

open Finset

namespace HookedCycles

variable {V : Type*}

/-- `f 0, f 1, …, f n` is a walk that never turns straight back. -/
def NB (G : SimpleGraph V) (f : ℕ → V) (n : ℕ) : Prop :=
  (∀ i < n, G.Adj (f i) (f (i + 1))) ∧ ∀ i, i + 2 ≤ n → f i ≠ f (i + 2)

lemma exists_walk {H : SimpleGraph V} : ∀ (n : ℕ) (f : ℕ → V),
    (∀ i < n, H.Adj (f i) (f (i + 1))) →
    ∃ p : H.Walk (f 0) (f n), p.length = n ∧ ∀ i ≤ n, p.getVert i = f i
  | 0, f, _ => ⟨.nil, rfl, fun i hi => by
      obtain rfl : i = 0 := by omega
      simp⟩
  | n + 1, f, h => by
    obtain ⟨p, hp, hv⟩ := exists_walk n (fun i => f (i + 1)) (fun i hi => h (i + 1) (by omega))
    refine ⟨.cons (h 0 (by omega)) p, by simp [hp], fun i hi => ?_⟩
    rcases i with _ | i
    · simp
    · simpa using hv i (by omega)

lemma acyclic_of_few {G : SimpleGraph V} {D : ℕ} (hg : ((2 * D + 1 : ℕ) : ℕ∞) ≤ G.egirth)
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, e ∈ G.edgeSet) (hc : E.card ≤ 2 * D) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).IsAcyclic := by
  intro a w hw
  have hle : SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) ≤ G := by
    intro x y hxy
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    exact hE _ hxy.1
  have h1 := (hw.mapLe hle).egirth_le_length
  have h2 : w.length ≤ E.card := by
    classical
    rw [← w.length_edges, ← List.toFinset_card_of_nodup hw.edges_nodup]
    refine card_le_card fun e he => ?_
    have := w.edges_subset_edgeSet (List.mem_toFinset.1 he)
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    exact this.1
  have h3 := hg.trans h1
  rw [SimpleGraph.Walk.length_map] at h3
  have := ENat.natCast_le_natCast.1 h3
  omega

lemma isPath_of_nb {H : SimpleGraph V} (hH : H.IsAcyclic) {u v : V} (p : H.Walk u v)
    (h : ∀ i, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2)) : p.IsPath := by
  rw [hH.isPath_iff_isChain]
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have h1 := ih (fun i hi => by simpa using h (i + 1) (by simp; omega))
    rw [SimpleGraph.Walk.edges_cons]
    cases p with
    | nil => simp
    | @cons b d c hbd p =>
      rw [SimpleGraph.Walk.edges_cons] at h1 ⊢
      refine List.isChain_cons_cons.2 ⟨?_, h1⟩
      have h2 : a ≠ d := by simpa using h 0 (by simp)
      intro h3
      rcases Sym2.eq_iff.1 h3 with ⟨h4, _⟩ | ⟨h4, _⟩
      · exact hab.ne h4
      · exact h2 h4

lemma nb_injOn {G : SimpleGraph V} {D n : ℕ} (hg : ((2 * D + 1 : ℕ) : ℕ∞) ≤ G.egirth)
    {f : ℕ → V} (hf : NB G f n) (hn : n ≤ 2 * D) :
    ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j := by
  classical
  have hac := acyclic_of_few hg ((range n).image fun i => s(f i, f (i + 1)))
    (by simp only [mem_image, mem_range]; rintro _ ⟨i, hi, rfl⟩; exact hf.1 i hi)
    (card_image_le.trans (by simpa using hn))
  obtain ⟨p, hp, hv⟩ := exists_walk (H := SimpleGraph.fromEdgeSet
      (((range n).image fun i => s(f i, f (i + 1)) : Finset (Sym2 V)) : Set (Sym2 V))) n f
      (fun i hi => by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨mem_coe.2 (mem_image.2 ⟨i, mem_range.2 hi, rfl⟩), (hf.1 i hi).ne⟩)
  have hP := isPath_of_nb hac p (fun i hi => by
    rw [hv i (by omega), hv (i + 2) (by omega)]; exact hf.2 i (by omega))
  intro i hi j hj hij
  refine hP.getVert_injOn (by simpa [hp]) (by simpa [hp]) ?_
  rw [hv i hi, hv j hj, hij]

lemma nb_unique {G : SimpleGraph V} {D n : ℕ} (hg : ((2 * D + 1 : ℕ) : ℕ∞) ≤ G.egirth)
    {f g : ℕ → V} (hf : NB G f n) (hg' : NB G g n) (hn : n ≤ D) (h0 : f 0 = g 0)
    (h1 : f n = g n) : ∀ i ≤ n, f i = g i := by
  classical
  have hac := acyclic_of_few hg (((range n).image fun i => s(f i, f (i + 1))) ∪
      ((range n).image fun i => s(g i, g (i + 1))))
    (by
      simp only [mem_union, mem_image, mem_range]
      rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      exacts [hf.1 i hi, hg'.1 i hi])
    ((card_union_le _ _).trans (by
      have h1 := card_image_le (s := range n) (f := fun i => s(f i, f (i + 1)))
      have h2 := card_image_le (s := range n) (f := fun i => s(g i, g (i + 1)))
      rw [card_range] at h1 h2; omega))
  obtain ⟨p, hp, hv⟩ := exists_walk (H := (SimpleGraph.fromEdgeSet
      ((((range n).image fun i => s(f i, f (i + 1))) ∪
      ((range n).image fun i => s(g i, g (i + 1))) : Finset (Sym2 V)) : Set (Sym2 V)))) n f (fun i hi => by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨mem_coe.2 (mem_union_left _ (mem_image.2 ⟨i, mem_range.2 hi, rfl⟩)), (hf.1 i hi).ne⟩)
  obtain ⟨q, hq, hw⟩ := exists_walk (H := (SimpleGraph.fromEdgeSet
      ((((range n).image fun i => s(f i, f (i + 1))) ∪
      ((range n).image fun i => s(g i, g (i + 1))) : Finset (Sym2 V)) : Set (Sym2 V)))) n g (fun i hi => by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨mem_coe.2 (mem_union_right _ (mem_image.2 ⟨i, mem_range.2 hi, rfl⟩)), (hg'.1 i hi).ne⟩)
  have hP := isPath_of_nb hac p (fun i hi => by
    rw [hv i (by omega), hv (i + 2) (by omega)]; exact hf.2 i (by omega))
  have hQ := isPath_of_nb hac q (fun i hi => by
    rw [hw i (by omega), hw (i + 2) (by omega)]; exact hg'.2 i (by omega))
  have hQ' : (q.copy h0.symm h1.symm).IsPath := by simpa using hQ
  have := congrArg Subtype.val ((hac.subsingleton_path _ _).elim ⟨p, hP⟩ ⟨_, hQ'⟩)
  intro i hi
  rw [← hv i hi, ← hw i hi]
  have h3 := congrArg (fun r => SimpleGraph.Walk.getVert r i) this
  simpa using h3

/-- `U` is a `D`-core of `G`: every vertex of `U` has at least two neighbours in `U`, and there
is no path `q 0, …, q D` in `U` all of whose inner vertices have no other neighbours in `U`.
For `D = 2` this says that every vertex of `U` has at least three neighbours in `U`. -/
def IsCore (D : ℕ) (G : SimpleGraph V) (U : Finset V) : Prop :=
  U.Nonempty ∧ (∀ u ∈ U, ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ G.Adj u a ∧ G.Adj u b) ∧
  ¬ ∃ q : ℕ → V, NB G q D ∧ (∀ i ≤ D, q i ∈ U) ∧
    ∀ i, 0 < i → i < D → ∀ w ∈ U, G.Adj (q i) w → w = q (i - 1) ∨ w = q (i + 1)

variable {Y : Type*}

lemma IsCore.map [DecidableEq V] {D : ℕ} (hD : 2 ≤ D) {H : SimpleGraph Y} {G : SimpleGraph V}
    {U : Finset Y} {f : Y → V} (hi : Set.InjOn f U)
    (hf : ∀ a ∈ U, ∀ b ∈ U, H.Adj a b → G.Adj (f a) (f b)) (h : IsCore D H U) :
    IsCore D G (U.image f) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0.image f, ?_, ?_⟩
  · simp only [forall_mem_image]
    intro u hu
    obtain ⟨a, ha, b, hb, hab, h3, h4⟩ := h1 u hu
    exact ⟨_, mem_image_of_mem f ha, _, mem_image_of_mem f hb, fun h => hab (hi ha hb h),
      hf _ hu _ ha h3, hf _ hu _ hb h4⟩
  · rintro ⟨q, hq, hU, hn⟩
    have hy : ∀ i, ∃ y, i ≤ D → y ∈ U ∧ f y = q i := by
      intro i
      by_cases hiD : i ≤ D
      · obtain ⟨y, h3, h4⟩ := mem_image.1 (hU i hiD)
        exact ⟨y, fun _ => ⟨h3, h4⟩⟩
      · exact ⟨h0.choose, fun h => absurd h hiD⟩
    choose g hg using hy
    have key : ∀ i, 0 < i → i < D → H.Adj (g i) (g (i - 1)) ∧ H.Adj (g i) (g (i + 1)) := by
      intro i h3 h4
      obtain ⟨hgi, hfi⟩ := hg i h4.le
      obtain ⟨hgp, hfp⟩ := hg (i - 1) (by omega)
      obtain ⟨hgs, hfs⟩ := hg (i + 1) (by omega)
      obtain ⟨a, ha, b, hb, hab, h5, h6⟩ := h1 _ hgi
      have h7 := hn i h3 h4 _ (mem_image_of_mem f ha) (hfi ▸ hf _ hgi _ ha h5)
      have h8 := hn i h3 h4 _ (mem_image_of_mem f hb) (hfi ▸ hf _ hgi _ hb h6)
      rw [← hfp, ← hfs] at h7 h8
      rcases h7 with h7 | h7 <;> rcases h8 with h8 | h8
      · exact absurd (hi ha hb (h7.trans h8.symm)) hab
      · rw [hi ha hgp h7] at h5; rw [hi hb hgs h8] at h6; exact ⟨h5, h6⟩
      · rw [hi ha hgs h7] at h5; rw [hi hb hgp h8] at h6; exact ⟨h6, h5⟩
      · exact absurd (hi ha hb (h7.trans h8.symm)) hab
    refine h2 ⟨g, ⟨fun i hiD => ?_, fun i hiD h3 => ?_⟩, fun i hiD => (hg i hiD).1, ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | h3
      · exact (key 1 (by omega) (by omega)).1.symm
      · exact (key i h3 hiD).2
    · apply hq.2 i hiD
      rw [← (hg i (by omega)).2, ← (hg (i + 2) hiD).2, h3]
    · intro i h3 h4 w hw h5
      have h6 := hn i h3 h4 _ (mem_image_of_mem f hw)
        ((hg i h4.le).2 ▸ hf _ (hg i h4.le).1 _ hw h5)
      rw [← (hg (i - 1) (by omega)).2, ← (hg (i + 1) (by omega)).2] at h6
      exact h6.imp (hi hw (hg (i - 1) (by omega)).1) (hi hw (hg (i + 1) (by omega)).1)

/-! ### Counting copies of a graph with no core -/

section Count

variable [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]

open Classical in
/-- Copies of `H[U]` in `G`, as functions that are constant outside `U`. -/
noncomputable def Emb (H : SimpleGraph Y) (G : SimpleGraph V) (v₀ : V) (U : Finset Y) :
    Finset (Y → V) :=
  univ.filter fun f => Set.InjOn f U ∧ (∀ a ∈ U, ∀ b ∈ U, H.Adj a b → G.Adj (f a) (f b)) ∧
    ∀ a, a ∉ U → f a = v₀

open Classical in
/-- Number of edges of `H` inside `U`. -/
noncomputable def eU (H : SimpleGraph Y) (U : Finset Y) : ℕ :=
  (univ.filter fun e : Sym2 Y => e ∈ H.edgeSet ∧ ∀ v ∈ e, v ∈ U).card

def res (v₀ : V) (U : Finset Y) (f : Y → V) : Y → V := fun y => if y ∈ U then f y else v₀

lemma mem_emb {H : SimpleGraph Y} {G : SimpleGraph V} {v₀ : V} {U : Finset Y} {f : Y → V} :
    f ∈ Emb H G v₀ U ↔ Set.InjOn f U ∧ (∀ a ∈ U, ∀ b ∈ U, H.Adj a b → G.Adj (f a) (f b)) ∧
    ∀ a, a ∉ U → f a = v₀ := by
  simp [Emb]

lemma res_mem {H : SimpleGraph Y} {G : SimpleGraph V} {v₀ : V} {U U' : Finset Y} (hU : U' ⊆ U)
    {f : Y → V} (hf : f ∈ Emb H G v₀ U) : res v₀ U' f ∈ Emb H G v₀ U' := by
  rw [mem_emb] at hf ⊢
  have h : ∀ a ∈ U', res v₀ U' f a = f a := fun a ha => ite_eq_left ha
  refine ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_, fun a ha => ite_eq_right ha⟩
  · rw [h a ha, h b hb] at hab; exact hf.1 (hU ha) (hU hb) hab
  · rw [h a ha, h b hb]; exact hf.2.1 a (hU ha) b (hU hb) hab

lemma eU_le {H : SimpleGraph Y} {U U' : Finset Y} (T : Finset (Sym2 Y))
    (h : ∀ a ∈ U, ∀ b ∈ U, H.Adj a b → a ∉ U' → s(a, b) ∈ T) : eU H U ≤ eU H U' + T.card := by
  classical
  rw [eU, eU]
  refine (card_le_card (t := _ ∪ T) fun e he => ?_).trans (card_union_le _ _)
  induction e using Sym2.ind with
  | _ a b =>
  simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_edgeSet, Sym2.mem_iff,
    forall_eq_or_imp, forall_eq, mem_union] at he ⊢
  by_cases ha : a ∈ U'
  · by_cases hb : b ∈ U'
    · exact .inl ⟨he.1, ha, hb⟩
    · right; rw [Sym2.eq_swap]; exact h b he.2.2 a he.2.1 he.1.symm hb
  · exact .inr (h a he.2.1 b he.2.2 he.1 ha)

lemma emb_card {H : SimpleGraph Y} {G : SimpleGraph V} [DecidableRel G.Adj] {D B k s : ℕ} (hD : 2 ≤ D) (hk : 1 ≤ k)
    (hg : ((2 * D + 1 : ℕ) : ℕ∞) ≤ G.egirth) (hn : Fintype.card V ≤ B * k ^ D)
    (hdeg : ∀ v : V, (univ.filter (fun w => G.Adj v w)).card ≤ B * k) (v₀ : V)
    (hcore : ∀ W : Finset V, W.card ≤ s → ¬ IsCore D G W) :
    ∀ (m : ℕ) (U : Finset Y), U.card = m → m ≤ s →
      (Emb H G v₀ U).card * k ^ ((D - 1) * eU H U) ≤ B ^ m * k ^ (D * m) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro U hUm hms
  rcases (Emb H G v₀ U).eq_empty_or_nonempty with h0 | ⟨f, hf⟩
  · simp [h0]
  have step : ∀ (U' : Finset Y) (T : Finset (Sym2 Y)) (x r : ℕ), U' ⊆ U → U'.card + r = m →
      0 < r → (∀ a ∈ U, ∀ b ∈ U, H.Adj a b → a ∉ U' → s(a, b) ∈ T) →
      (∀ g ∈ Emb H G v₀ U', ((Emb H G v₀ U).filter fun f => res v₀ U' f = g).card ≤ x) →
      x * k ^ ((D - 1) * T.card) ≤ B ^ r * k ^ (D * r) →
      (Emb H G v₀ U).card * k ^ ((D - 1) * eU H U) ≤ B ^ m * k ^ (D * m) := by
    intro U' T x r h1 h2 h3 h4 h5 h6
    have h7 := ih U'.card (by omega) U' rfl (by omega)
    have h8 := card_le_mul_card_image_of_maps_to (fun f hf => res_mem h1 hf) x h5
    have h9 := eU_le T h4
    calc (Emb H G v₀ U).card * k ^ ((D - 1) * eU H U)
        ≤ (x * (Emb H G v₀ U').card) * k ^ ((D - 1) * (eU H U' + T.card)) := by gcongr
      _ = (x * k ^ ((D - 1) * T.card)) * ((Emb H G v₀ U').card * k ^ ((D - 1) * eU H U')) := by
          rw [Nat.mul_add, pow_add]; ring
      _ ≤ (B ^ r * k ^ (D * r)) * (B ^ U'.card * k ^ (D * U'.card)) := Nat.mul_le_mul h6 h7
      _ = _ := by rw [← h2, Nat.mul_add, pow_add, pow_add]; ring
  have hf' := mem_emb.1 hf
  have hnc : ¬ IsCore D H U := fun h =>
    hcore _ (card_image_le.trans (hUm.trans_le hms)) (h.map hD hf'.1 hf'.2.1)
  rcases U.eq_empty_or_nonempty with rfl | hne
  · obtain rfl : m = 0 := by simpa using hUm.symm
    have h1 : (Emb H G v₀ ∅).card ≤ 1 := card_le_one.2 fun a ha b hb => by
      funext y; rw [(mem_emb.1 ha).2.2 y (by simp), (mem_emb.1 hb).2.2 y (by simp)]
    have h2 : eU H ∅ = 0 := by
      rw [eU, card_eq_zero, filter_eq_empty_iff]
      intro e _ he
      induction e using Sym2.ind with
      | _ a b => simpa using he.2 a (by simp)
    simpa [h2] using h1
  have heq : ∀ {U' : Finset Y} {f₁ f₂ : Y → V}, res v₀ U' f₁ = res v₀ U' f₂ →
      ∀ y ∈ U', f₁ y = f₂ y := fun h y hy => by simpa [res, hy] using congrFun h y
  by_cases hlow : ∀ u ∈ U, ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ H.Adj u a ∧ H.Adj u b
  · -- a path of inner vertices
    have hq : ∃ q : ℕ → Y, NB H q D ∧ (∀ i ≤ D, q i ∈ U) ∧
        ∀ i, 0 < i → i < D → ∀ w ∈ U, H.Adj (q i) w → w = q (i - 1) ∨ w = q (i + 1) := by
      by_contra h; exact hnc ⟨hne, hlow, h⟩
    obtain ⟨q, hq, hqU, hqn⟩ := hq
    have hNB : ∀ f ∈ Emb H G v₀ U, NB G (fun i => f (q i)) D := fun f hf => by
      have hf := mem_emb.1 hf
      exact ⟨fun i hi => hf.2.1 _ (hqU i hi.le) _ (hqU _ hi) (hq.1 i hi),
        fun i hi h => hq.2 i hi (hf.1 (hqU i (by omega)) (hqU _ hi) h)⟩
    have hqi : ∀ i ≤ D, ∀ j ≤ D, q i = q j → i = j := fun i hi j hj h =>
      nb_injOn hg (hNB f hf) (by omega) i hi j hj (congrArg f h)
    set P := (Ioo 0 D).image q with hP
    have hPc : P.card = D - 1 := by
      rw [hP, card_image_of_injOn]
      · simp
      · intro i hi j hj h
        simp only [coe_Ioo, Set.mem_Ioo] at hi hj
        exact hqi i hi.2.le j hj.2.le h
    have hPU : P ⊆ U := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      exact hqU i (mem_Ioo.1 hi).2.le
    have hend : ∀ i, i = 0 ∨ i = D → q i ∈ U \ P := by
      intro i hi
      have hiD : i ≤ D := by omega
      refine mem_sdiff.2 ⟨hqU i hiD, fun h => ?_⟩
      obtain ⟨j, hj, hji⟩ := mem_image.1 h
      rw [mem_Ioo] at hj
      have := hqi j hj.2.le i hiD hji
      omega
    refine step (U \ P) ((range D).image fun i => s(q i, q (i + 1))) 1 (D - 1) sdiff_subset
      (by have := card_sdiff_add_card_eq_card hPU; omega) (by omega) ?_ ?_ ?_
    · intro a ha b hb hab haP
      have : a ∈ P := by by_contra h; exact haP (mem_sdiff.2 ⟨ha, h⟩)
      obtain ⟨i, hi, rfl⟩ := mem_image.1 this
      rw [mem_Ioo] at hi
      rw [mem_image]
      rcases hqn i hi.1 hi.2 b hb hab with rfl | rfl
      · refine ⟨i - 1, mem_range.2 (by omega), ?_⟩
        rw [Nat.sub_add_cancel hi.1, Sym2.eq_swap]
      · exact ⟨i, mem_range.2 hi.2, rfl⟩
    · intro g _
      refine card_le_one.2 fun f₁ h1 f₂ h2 => ?_
      rw [mem_filter] at h1 h2
      have h3 := heq (h1.2.trans h2.2.symm)
      have h4 := nb_unique hg (hNB f₁ h1.1) (hNB f₂ h2.1) le_rfl (h3 _ (hend 0 (.inl rfl)))
        (h3 _ (hend D (.inr rfl)))
      funext y
      by_cases hy : y ∈ U
      · by_cases hyP : y ∈ P
        · obtain ⟨i, hi, rfl⟩ := mem_image.1 hyP
          exact h4 i (mem_Ioo.1 hi).2.le
        · exact h3 y (mem_sdiff.2 ⟨hy, hyP⟩)
      · rw [(mem_emb.1 h1.1).2.2 y hy, (mem_emb.1 h2.1).2.2 y hy]
    · have hc : ((range D).image fun i => s(q i, q (i + 1))).card ≤ D :=
        card_image_le.trans (by simp)
      have hB : 1 ≤ B := by
        by_contra h
        obtain rfl : B = 0 := by omega
        have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v₀⟩
        omega
      calc 1 * k ^ ((D - 1) * ((range D).image fun i => s(q i, q (i + 1))).card)
          ≤ 1 * k ^ (D * (D - 1)) := by
            rw [Nat.mul_comm D]; gcongr
        _ ≤ _ := by gcongr; exact Nat.one_le_pow _ _ hB
  · push Not at hlow
    obtain ⟨u, hu, hlow⟩ := hlow
    have hext : ∀ f₁ ∈ Emb H G v₀ U, ∀ f₂ ∈ Emb H G v₀ U,
        res v₀ (U.erase u) f₁ = res v₀ (U.erase u) f₂ → f₁ u = f₂ u → f₁ = f₂ := by
      intro f₁ h1 f₂ h2 h h'
      funext y
      by_cases hy : y ∈ U
      · by_cases hyu : y = u
        · rw [hyu, h']
        · exact heq h y (mem_erase.2 ⟨hyu, hy⟩)
      · rw [(mem_emb.1 h1).2.2 y hy, (mem_emb.1 h2).2.2 y hy]
    have hc : (U.erase u).card + 1 = m := by rw [card_erase_add_one hu, hUm]
    by_cases ha : ∃ a ∈ U, H.Adj u a
    · obtain ⟨a, haU, hua⟩ := ha
      refine step (U.erase u) {s(u, a)} (B * k) 1 (erase_subset _ _) hc one_pos ?_ ?_ ?_
      · intro x hx b hb hxb hxu
        have hxu : x = u := by by_contra h; exact hxu (mem_erase.2 ⟨h, hx⟩)
        subst hxu
        by_cases hab : a = b
        · simp [hab]
        · exact absurd hxb (hlow a haU b hb hab hua)
      · intro g hg
        refine le_trans (card_le_card_of_injOn (fun f => f u) ?_ ?_) (hdeg (g a))
        · intro f hf
          rw [mem_coe, mem_filter] at hf
          have h1 : g a = f a := by
            rw [← hf.2]; exact ite_eq_left (mem_erase.2 ⟨hua.ne', haU⟩)
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, h1]
          exact (mem_emb.1 hf.1).2.1 _ haU _ hu hua.symm
        · intro f₁ h1 f₂ h2 h
          rw [mem_coe, mem_filter] at h1 h2
          exact hext _ h1.1 _ h2.1 (h1.2.trans h2.2.symm) h
      · rw [card_singleton, mul_one, pow_one, mul_one, mul_assoc, ← pow_succ',
          Nat.sub_add_cancel (by omega)]
    · refine step (U.erase u) ∅ (Fintype.card V) 1 (erase_subset _ _) hc one_pos ?_ ?_ ?_
      · intro x hx b hb hxb hxu
        have hxu : x = u := by by_contra h; exact hxu (mem_erase.2 ⟨h, hx⟩)
        subst hxu
        exact absurd ⟨b, hb, hxb⟩ ha
      · intro g hg
        rw [← card_univ]
        refine card_le_card_of_injOn (fun f => f u) (fun _ _ => by simp) ?_
        intro f₁ h1 f₂ h2 h
        rw [mem_coe, mem_filter] at h1 h2
        exact hext _ h1.1 _ h2.1 (h1.2.trans h2.2.symm) h
      · simpa using hn

/-- Maps of a pattern `F` (a list of edges on `X`) whose images all have low weight are few. -/
lemma hom_count {X ε : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype ε]
    (F : ε → X × X) {G : SimpleGraph V} [DecidableRel G.Adj] {D B k s t : ℕ} (hD : 2 ≤ D)
    (hk : 1 ≤ k) (hg : ((2 * D + 1 : ℕ) : ℕ∞) ≤ G.egirth) (hn : Fintype.card V ≤ B * k ^ D)
    (hdeg : ∀ v : V, (univ.filter (fun w => G.Adj v w)).card ≤ B * k) (hB : 1 ≤ B)
    (hcore : ∀ W : Finset V, W.card ≤ s → ¬ IsCore D G W) (hX : Fintype.card X ≤ s)
    (W : Finset (X → V)) (hW : ∀ f ∈ W, ∀ e, G.Adj (f (F e).1) (f (F e).2))
    (hw : ∀ f ∈ W, D * (univ.image f).card ≤
      (D - 1) * (univ.image fun e => s(f (F e).1, f (F e).2)).card + t) :
    W.card ≤ Fintype.card X ^ Fintype.card X * B ^ Fintype.card X * k ^ t := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | ⟨f₀, -⟩
  · simp
  have v₀ : V := f₀ (Classical.arbitrary X)
  let rf : (X → V) → X → X := fun f x => Function.invFun f (f x)
  have hrf : ∀ (f : X → V) (x : X), f (rf f x) = f x := fun f x => Function.invFun_eq ⟨x, rfl⟩
  have h1 : W.card ≤ (B ^ Fintype.card X * k ^ t) * (W.image rf).card := by
    refine card_le_mul_card_image _ _ fun r hr => ?_
    obtain ⟨f₁, hf₁, rfl⟩ := mem_image.1 hr
    set r := rf f₁ with hrdef
    set U := univ.image r with hU
    set H : SimpleGraph X := SimpleGraph.fromEdgeSet
      (((univ.image fun e => s(r (F e).1, r (F e).2)) : Finset (Sym2 X)) : Set (Sym2 X)) with hH
    have hfr : ∀ f ∈ W.filter (fun f => rf f = r), ∀ x, f (r x) = f x := by
      intro f hf x
      rw [← (mem_filter.1 hf).2]; exact hrf f x
    have hinj : ∀ f ∈ W.filter (fun f => rf f = r), Set.InjOn f U := by
      intro f hf a ha b hb hab
      simp only [hU, coe_image, coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      rw [hfr f hf, hfr f hf] at hab
      rw [← (mem_filter.1 hf).2]
      change Function.invFun f (f x) = Function.invFun f (f y)
      rw [hab]
    have h2 : (W.filter (fun f => rf f = r)).card ≤ (Emb H G v₀ U).card := by
      refine card_le_card_of_injOn (res v₀ U) ?_ ?_
      · intro f hf
        rw [mem_coe] at hf ⊢
        have h3 : ∀ a ∈ U, res v₀ U f a = f a := fun a ha => ite_eq_left ha
        refine mem_emb.2 ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_,
          fun a ha => ite_eq_right ha⟩
        · rw [h3 a ha, h3 b hb] at hab; exact hinj f hf ha hb hab
        · rw [h3 a ha, h3 b hb]
          rw [hH, SimpleGraph.fromEdgeSet_adj, mem_coe, mem_image] at hab
          obtain ⟨⟨e, _, he⟩, _⟩ := hab
          have h4 := hW f (mem_filter.1 hf).1 e
          rcases Sym2.eq_iff.1 he with ⟨h5, h6⟩ | ⟨h5, h6⟩
          · rw [← h5, ← h6, hfr f hf, hfr f hf]; exact h4
          · rw [← h5, ← h6, hfr f hf, hfr f hf]; exact h4.symm
      · intro f hf g hg' h
        rw [mem_coe] at hf hg'
        funext x
        have hx : r x ∈ U := mem_image_of_mem _ (mem_univ x)
        have h3 := congrFun h (r x)
        simp only [res, hx, ite_true] at h3
        rwa [hfr f hf, hfr g hg'] at h3
    have hf₁' : f₁ ∈ W.filter (fun f => rf f = r) := mem_filter.2 ⟨hf₁, rfl⟩
    have hUc : U.card = (univ.image f₁).card := by
      have : univ.image f₁ = U.image f₁ := by
        rw [hU, image_image]; exact image_congr fun x _ => (hfr f₁ hf₁' x).symm
      rw [this, card_image_of_injOn (hinj f₁ hf₁')]
    have hUX : U.card ≤ Fintype.card X := card_le_univ _
    have hE : (univ.image fun e => s(f₁ (F e).1, f₁ (F e).2)).card ≤ eU H U := by
      have : (univ.image fun e => s(f₁ (F e).1, f₁ (F e).2)) ⊆
          (univ.filter fun e : Sym2 X => e ∈ H.edgeSet ∧ ∀ v ∈ e, v ∈ U).image (Sym2.map f₁) := by
        intro e he
        obtain ⟨e, -, rfl⟩ := mem_image.1 he
        refine mem_image.2 ⟨s(r (F e).1, r (F e).2), ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_edgeSet, Sym2.mem_iff,
            forall_eq_or_imp, forall_eq]
          refine ⟨?_, mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
          rw [hH, SimpleGraph.fromEdgeSet_adj]
          refine ⟨mem_coe.2 (mem_image.2 ⟨e, mem_univ _, rfl⟩), fun h => ?_⟩
          have := congrArg f₁ h
          rw [hfr f₁ hf₁', hfr f₁ hf₁'] at this
          exact (hW f₁ hf₁ e).ne this
        · rw [Sym2.map_mk]; simp only [hfr f₁ hf₁']
      refine (card_le_card this).trans (card_image_le.trans (le_of_eq ?_))
      rw [eU]
      congr!
    have h5 := emb_card (H := H) hD hk hg hn hdeg v₀ hcore _ U rfl (hUX.trans hX)
    have h6 : D * U.card ≤ (D - 1) * eU H U + t := by
      rw [hUc]; exact (hw f₁ hf₁).trans (by gcongr)
    refine h2.trans (Nat.le_of_mul_le_mul_right (c := k ^ ((D - 1) * eU H U)) ?_ (pow_pos hk _))
    calc _ ≤ B ^ U.card * k ^ (D * U.card) := h5
      _ ≤ B ^ Fintype.card X * k ^ ((D - 1) * eU H U + t) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have h3 : (W.image rf).card ≤ Fintype.card X ^ Fintype.card X := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_fun]
  calc _ ≤ _ := h1
    _ ≤ (B ^ Fintype.card X * k ^ t) * Fintype.card X ^ Fintype.card X := by gcongr
    _ = _ := by ring

end Count

/-! ### Closed sequences: vertices against edges -/

section Closed

variable [DecidableEq V]

lemma closed_seq (x : ℕ → V) (L : ℕ) (hL : 0 < L) (hx : x L = x 0) :
    ((range L).image x).card ≤ ((range L).image fun i => s(x i, x (i + 1))).card + 1 ∧
    (((range L).image x).card = ((range L).image fun i => s(x i, x (i + 1))).card + 1 →
      2 * ((range L).image fun i => s(x i, x (i + 1))).card ≤ L) := by
  classical
  set Vs := (range L).image x with hVs
  set Es := (range L).image fun i => s(x i, x (i + 1)) with hEs
  have h0 : x 0 ∈ Vs := mem_image_of_mem x (mem_range.2 hL)
  have hex : ∀ w, ∃ i, w ∈ Vs → i < L ∧ x i = w ∧ ∀ j < i, x j ≠ w := by
    intro w
    by_cases hw : w ∈ Vs
    · obtain ⟨i, hi, hiw⟩ := mem_image.1 hw
      have hE : ∃ i, x i = w := ⟨i, hiw⟩
      exact ⟨Nat.find hE, fun _ => ⟨(Nat.find_min' hE hiw).trans_lt (mem_range.1 hi),
        Nat.find_spec hE, fun j hj => Nat.find_min hE hj⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose fi hfi using hex
  have hpos : ∀ w ∈ Vs.erase (x 0), 0 < fi w := by
    intro w hw
    rw [mem_erase] at hw
    by_contra h
    have h1 := (hfi w hw.2).2.1
    rw [show fi w = 0 by omega] at h1
    exact hw.1 h1.symm
  have hle : ∀ w ∈ Vs, ∀ j, x j = w → fi w ≤ j := fun w hw j hj => by
    by_contra h; exact (hfi w hw).2.2 j (by omega) hj
  let par : V → V := fun w => x (fi w - 1)
  have hedge : ∀ w ∈ Vs.erase (x 0), s(par w, w) ∈ Es := by
    intro w hw
    have h1 := hpos w hw
    have h2 := hfi w (mem_of_mem_erase hw)
    refine mem_image.2 ⟨fi w - 1, mem_range.2 (by omega), ?_⟩
    rw [Nat.sub_add_cancel h1, h2.2.1]
  have hinj : Set.InjOn (fun w => s(par w, w)) (Vs.erase (x 0)) := by
    intro w hw w' hw' h
    rw [mem_coe] at hw hw'
    rcases Sym2.eq_iff.1 h with ⟨_, h1⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have h3 := hle w' (mem_of_mem_erase hw') _ h1
      have h4 := hle w (mem_of_mem_erase hw) _ h2.symm
      have := hpos w hw
      have := hpos w' hw'
      omega
  have hsub : (Vs.erase (x 0)).image (fun w => s(par w, w)) ⊆ Es := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := mem_image.1 he
    exact hedge w hw
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj] at hc
  have hc' := card_erase_add_one h0
  refine ⟨by omega, fun heq => ?_⟩
  have hall := eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj]; omega)
  -- every non-root vertex is left for the last time towards its parent
  have up : ∀ (m : ℕ) (w : V), w ∈ Vs.erase (x 0) → L - fi w = m →
      ∃ j < L, x j = w ∧ x (j + 1) = par w ∧ ∀ i < L, x i = w → i ≤ j := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro w hw hm
    have hw1 := hfi w (mem_of_mem_erase hw)
    have hne : ((range L).filter fun i => x i = w).Nonempty :=
      ⟨fi w, mem_filter.2 ⟨mem_range.2 hw1.1, hw1.2.1⟩⟩
    obtain ⟨j, hj, hmax⟩ := exists_max_image _ id hne
    rw [mem_filter, mem_range] at hj
    have hmax' : ∀ i < L, x i = w → i ≤ j := fun i h1 h2 =>
      hmax i (mem_filter.2 ⟨mem_range.2 h1, h2⟩)
    refine ⟨j, hj.1, hj.2, ?_, hmax'⟩
    have h1 : s(x j, x (j + 1)) ∈ Es := mem_image.2 ⟨j, mem_range.2 hj.1, rfl⟩
    rw [← hall] at h1
    obtain ⟨c, hc1, hc2⟩ := mem_image.1 h1
    rw [hj.2] at hc2
    rcases Sym2.eq_iff.1 hc2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exfalso
      have hc3 := hfi c (mem_of_mem_erase hc1)
      have h4 := hle w (mem_of_mem_erase hw) _ h2
      have h5 := hpos c hc1
      obtain ⟨j', h6, h7, h8, h9⟩ := ih (L - fi c) (by omega) c hc1 rfl
      have h10 : j + 1 ≠ L := by
        intro h; rw [h, hx] at h3; exact (mem_erase.1 hc1).1 h3
      have h11 := h9 (j + 1) (by omega) h3.symm
      have h12 : j' + 1 ≠ L := by
        intro h; rw [h, hx, h2] at h8; exact (mem_erase.1 hw).1 h8.symm
      have := hmax' (j' + 1) (by omega) (h8.trans h2)
      omega
    · subst h3; exact h2.symm
  choose! up hup1 hup2 hup3 _ using fun w hw => up _ w hw rfl
  have h2 : (Vs.erase (x 0) ×ˢ (univ : Finset Bool)).card ≤ (range L).card := by
    refine card_le_card_of_injOn (fun p => bif p.2 then up p.1 else fi p.1 - 1) ?_ ?_
    · rintro ⟨w, b⟩ hp
      have hw : w ∈ Vs.erase (x 0) := (mem_product.1 (mem_coe.1 hp)).1
      have := (hfi w (mem_of_mem_erase hw)).1
      cases b
      · simp only [Bool.cond_false, coe_range, Set.mem_Iio]; omega
      · simpa using hup1 w hw
    · have mixed : ∀ w ∈ Vs.erase (x 0), ∀ w' ∈ Vs.erase (x 0), up w = fi w' - 1 → False := by
        intro w hw w' hw' h
        have h1 := hpos w hw
        have h2 := hpos w' hw'
        have h3 : par w' = w := by change x (fi w' - 1) = w; rw [← h]; exact hup2 w hw
        have h4 : par w = w' := by
          rw [← hup3 w hw, h, Nat.sub_add_cancel h2]
          exact (hfi w' (mem_of_mem_erase hw')).2.1
        have h5 := hle w (mem_of_mem_erase hw) _ h3
        have h6 := hle w' (mem_of_mem_erase hw') _ h4
        omega
      rintro ⟨w, b⟩ hp ⟨w', b'⟩ hp' h
      have hw : w ∈ Vs.erase (x 0) := (mem_product.1 (mem_coe.1 hp)).1
      have hw' : w' ∈ Vs.erase (x 0) := (mem_product.1 (mem_coe.1 hp')).1
      cases b <;> cases b' <;> simp only [Bool.cond_false, Bool.cond_true] at h
      · have h1 := hpos w hw
        have h2 := hpos w' hw'
        have h3 : fi w = fi w' := by omega
        rw [← (hfi w (mem_of_mem_erase hw)).2.1, ← (hfi w' (mem_of_mem_erase hw')).2.1, h3]
      · exact (mixed w' hw' w hw h.symm).elim
      · exact (mixed w hw w' hw' h).elim
      · rw [← hup2 w hw, ← hup2 w' hw', h]
  rw [card_product, card_range] at h2
  simp only [card_univ, Fintype.card_bool] at h2
  omega

end Closed

/-! ### Hooked cycles -/

section Hooked

/-- Position of the `i`-th hook on a cycle of length `L`. -/
def pos (D h L : ℕ) (i : Fin h) : ZMod L := ((i.1 * (D - 1) : ℕ) : ZMod L)

/-- The edges of a cycle with `h` hooks. Hook ends are `inl i`, cycle positions are `inr t`. -/
def F₁ (D h L : ℕ) : ZMod L ⊕ Fin h → (Fin h ⊕ ZMod L) × (Fin h ⊕ ZMod L)
  | .inl t => (.inr t, .inr (t + 1))
  | .inr i => (.inr (pos D h L i), .inl i)

variable [DecidableEq V]

lemma image_range {α : Type*} [DecidableEq α] {L : ℕ} [NeZero L] (g : ZMod L → α) :
    (range L).image (fun i : ℕ => g (i : ZMod L)) = univ.image g := by
  ext a
  simp only [mem_image, mem_range, mem_univ, true_and]
  constructor
  · rintro ⟨i, _, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨t.val, t.val_lt, by rw [ZMod.natCast_zmod_val]⟩

lemma arith₁ {r h L vc ec a b : ℕ} (hL : L = h * r) (h1 : vc ≤ ec + 1)
    (h2 : vc = ec + 1 → 2 * ec ≤ L) (hD : 2 * (r + 1) + 2 ≤ L) (hab : a ≤ b) (hb : b ≤ h)
    (hec : ec ≤ L) (hne : vc + a ≠ L + h) :
    (r + 1) * (vc + a) + 1 ≤ r * (ec + b) + (L + h) := by
  have h3 : r * a ≤ r * b := Nat.mul_le_mul_left r hab
  have h4 : (r + 1) * (vc + a) = r * vc + vc + r * a + a := by ring
  have h5 : r * (ec + b) = r * ec + r * b := by ring
  rw [h4, h5]
  rcases Nat.lt_trichotomy vc ec with h6 | h6 | h6
  · have h7 : r * (vc + 1) ≤ r * ec := Nat.mul_le_mul_left r h6
    have h8 : r * (vc + 1) = r * vc + r := by ring
    omega
  · subst h6
    by_cases h9 : a = b
    · omega
    · omega
  · have h7 : vc = ec + 1 := by omega
    have h8 := h2 h7
    have h9 : r * vc = r * ec + r := by rw [h7]; ring
    omega

lemma weight₁ {D h L : ℕ} [NeZero L] (hD : 2 ≤ D) (hL : L = h * (D - 1))
    (hL2 : 2 * D + 2 ≤ L) (f : Fin h ⊕ ZMod L → V) (hni : ¬ Function.Injective f) :
    D * (univ.image f).card ≤
      (D - 1) * (univ.image fun e => s(f (F₁ D h L e).1, f (F₁ D h L e).2)).card + (D * h - 1) := by
  classical
  set Vs := univ.image fun t : ZMod L => f (.inr t) with hVs
  set Es := univ.image fun t : ZMod L => s(f (.inr t), f (.inr (t + 1))) with hEs
  set E := univ.image fun e => s(f (F₁ D h L e).1, f (F₁ D h L e).2) with hE
  have hcl := closed_seq (fun i => f (.inr (i : ZMod L))) L (by omega) (by simp)
  have e1 : (range L).image (fun i : ℕ => f (.inr (i : ZMod L))) = Vs :=
    image_range fun t : ZMod L => f (.inr t)
  have e2 : (range L).image (fun i : ℕ => s(f (.inr (i : ZMod L)), f (.inr ((i + 1 : ℕ) : ZMod L))))
      = Es := by
    rw [hEs, ← image_range (L := L) fun t : ZMod L => s(f (.inr t), f (.inr (t + 1)))]
    simp
  rw [e1, e2] at hcl
  set Zn := (univ.image fun i : Fin h => f (.inl i)) \ Vs with hZn
  have him : univ.image f = Vs ∪ Zn := by
    rw [hZn, union_sdiff_self_eq_union]
    ext v
    simp only [mem_image, mem_univ, true_and, mem_union, Sum.exists, hVs]
    tauto
  have hv : (univ.image f).card = Vs.card + Zn.card := by
    rw [him, card_union_of_disjoint disjoint_sdiff]
  have : Nonempty (Fin h) := ⟨⟨0, by
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · simp at hL; omega
    · exact h0⟩⟩
  have hzi : ∀ w ∈ Zn, ∃ j, f (.inl j) = w := by
    intro w hw
    obtain ⟨j, _, hj⟩ := mem_image.1 (mem_sdiff.1 hw).1
    exact ⟨j, hj⟩
  choose! J hJ using hzi
  have hVm : ∀ t, f (.inr t) ∈ Vs := fun t => mem_image.2 ⟨t, mem_univ _, rfl⟩
  have hZV : ∀ w ∈ Zn, w ∉ Vs := fun w hw => (mem_sdiff.1 hw).2
  set N := Zn.image fun w => s(f (.inr (pos D h L (J w))), w) with hN
  have hN1 : N ⊆ E := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := mem_image.1 he
    refine mem_image.2 ⟨.inr (J w), mem_univ _, ?_⟩
    change s(f (.inr (pos D h L (J w))), f (.inl (J w))) = _
    rw [hJ w hw]
  have hN2 : Disjoint Es N := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨t, _, rfl⟩ := mem_image.1 he
    obtain ⟨w, hw, hwt⟩ := mem_image.1 he'
    apply hZV w hw
    rcases Sym2.eq_iff.1 hwt with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> exact hVm _
  have hN3 : N.card = Zn.card := by
    refine card_image_of_injOn fun w hw w' hw' h => ?_
    rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd (h1 ▸ hVm _) (hZV w' hw')
  have hEs1 : Es ⊆ E := by
    intro e he
    obtain ⟨t, _, rfl⟩ := mem_image.1 he
    exact mem_image.2 ⟨.inl t, mem_univ _, rfl⟩
  have hE1 : Es.card + Zn.card ≤ E.card := by
    rw [← hN3, ← card_union_of_disjoint hN2]
    exact card_le_card (union_subset hEs1 hN1)
  have hE2 : E.card ≤ Es.card + h := by
    have : E ⊆ Es ∪ univ.image fun i : Fin h => s(f (.inr (pos D h L i)), f (.inl i)) := by
      intro e he
      obtain ⟨t | i, _, rfl⟩ := mem_image.1 he
      · exact mem_union_left _ (mem_image.2 ⟨t, mem_univ _, rfl⟩)
      · exact mem_union_right _ (mem_image.2 ⟨i, mem_univ _, rfl⟩)
    refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
    have := card_image_le (s := univ) (f := fun i : Fin h => s(f (.inr (pos D h L i)), f (.inl i)))
    rw [card_univ, Fintype.card_fin] at this
    omega
  have hE3 : Es.card ≤ L := by
    refine card_image_le.trans ?_
    rw [card_univ, ZMod.card]
  have hne : Vs.card + Zn.card ≠ L + h := by
    intro h1
    apply hni
    rw [← hv] at h1
    have h2 : (univ.image f).card = (univ : Finset (Fin h ⊕ ZMod L)).card := by
      rw [h1, card_univ, Fintype.card_sum, Fintype.card_fin, ZMod.card, add_comm]
    have := card_image_iff.1 h2
    rwa [coe_univ, Set.injOn_univ] at this
  have hfin := arith₁ (r := D - 1) hL hcl.1 hcl.2 (by omega)
    (show Zn.card ≤ E.card - Es.card by omega) (by omega) hE3 hne
  rw [Nat.sub_add_cancel (by omega), show Es.card + (E.card - Es.card) = E.card by omega] at hfin
  have hDh : D * h = L + h := by
    obtain ⟨r, rfl⟩ : ∃ r, D = r + 1 := ⟨D - 1, by omega⟩
    rw [hL]; simp; ring
  rw [hv, hDh]
  omega

/-- Number of closed walks: `tr A^{2m} ≥ k^{2m}`. -/
lemma closed_walks [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : ∀ v, k ≤ G.degree v) (m : ℕ) :
    k ^ (2 * m) ≤ ∑ u, (G.adjMatrix ℕ ^ (2 * m)) u u := by
  set A := G.adjMatrix ℕ with hA
  have hsym : ∀ n, (A ^ n).transpose = A ^ n := by
    intro n; rw [Matrix.transpose_pow, hA, SimpleGraph.transpose_adjMatrix]
  have hrow : ∀ n u, k ^ n ≤ ∑ v, (A ^ n) u v := by
    intro n
    induction n with
    | zero => intro u; simp [Matrix.one_apply]
    | succ n ih =>
      intro u
      have h1 : ∀ v, (A ^ (n + 1)) u v = ∑ j, A u j * (A ^ n) j v := fun v => by
        rw [pow_succ', Matrix.mul_apply]
      simp only [h1]
      rw [sum_comm]
      simp only [← mul_sum]
      calc k ^ (n + 1) = k * k ^ n := pow_succ' _ _
        _ ≤ (∑ j, A u j) * k ^ n := by
            gcongr
            have : ∑ j, A u j = G.degree u := by
              simp [hA, SimpleGraph.adjMatrix_apply, SimpleGraph.card_neighborFinset_eq_degree,
                ← SimpleGraph.neighborFinset_eq_filter]
            rw [this]; exact hk u
        _ = ∑ j, A u j * k ^ n := sum_mul _ _ _
        _ ≤ _ := sum_le_sum fun j _ => Nat.mul_le_mul_left _ (ih j)
  have htr : ∑ u, (A ^ (2 * m)) u u = ∑ p : V × V, (A ^ m) p.1 p.2 ^ 2 := by
    rw [Fintype.sum_prod_type, two_mul, pow_add]
    refine sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun v _ => ?_
    have : (A ^ m) v u = (A ^ m) u v := congrFun (congrFun (hsym m) u) v
    rw [this, sq]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (V × V)))
    (f := fun p => (A ^ m) p.1 p.2)
  have hsum : Fintype.card V * k ^ m ≤ ∑ p : V × V, (A ^ m) p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    calc _ = ∑ _u : V, k ^ m := by simp
      _ ≤ _ := sum_le_sum fun u _ => hrow m u
  rw [htr]
  have hV : 0 < Fintype.card V := Fintype.card_pos
  rw [card_univ, Fintype.card_prod] at hcs
  have h1 := (Nat.pow_le_pow_left hsum 2).trans hcs
  refine Nat.le_of_mul_le_mul_left (c := Fintype.card V * Fintype.card V) ?_ (Nat.mul_pos hV hV)
  calc _ = (Fintype.card V * k ^ m) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm m 2]; ring
    _ ≤ _ := h1

variable [Fintype V]

open Classical in
noncomputable def Homs (D h L : ℕ) [NeZero L] (G : SimpleGraph V) :
    Finset (Fin h ⊕ ZMod L → V) :=
  univ.filter fun f => ∀ e, G.Adj (f (F₁ D h L e).1) (f (F₁ D h L e).2)

omit [DecidableEq V] in
lemma mem_homs {D h L : ℕ} [NeZero L] {G : SimpleGraph V} {f : Fin h ⊕ ZMod L → V} :
    f ∈ Homs D h L G ↔ ∀ e, G.Adj (f (F₁ D h L e).1) (f (F₁ D h L e).2) := by
  simp [Homs]

/-- Hooked closed walks that start in `S`, from closed walks that start in `S`. -/
lemma homs_lower_on (G : SimpleGraph V) [DecidableRel G.Adj] {D h L k : ℕ} [NeZero L]
    (hk : ∀ v, k ≤ G.degree v) (S : Finset V) (h1 : k ^ L ≤ ∑ u ∈ S, (G.adjMatrix ℕ ^ L) u u) :
    k ^ (L + h) ≤ ((Homs D h L G).filter fun f => f (.inr 0) ∈ S).card := by
  classical
  set T := univ.filter fun x : ZMod L → V => x 0 ∈ S ∧ ∀ t, G.Adj (x t) (x (t + 1)) with hT
  have hTc : k ^ L ≤ T.card := by
    refine h1.trans ?_
    have h2 : ∀ u, (G.adjMatrix ℕ ^ L) u u = (G.finsetWalkLength L u u).card := by
      intro u
      have := G.adjMatrix_pow_apply_eq_card_walk (α := ℕ) L u u
      rw [this]
      simp
    simp only [h2]
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun p t => p.2.getVert t.val) ?_ ?_
    · rintro ⟨u, p⟩ hp
      rw [mem_coe, mem_sigma] at hp
      have huS := hp.1
      have hp : p.length = L := by
        simpa [SimpleGraph.mem_finsetWalkLength_iff] using hp.2
      rw [mem_coe, hT, mem_filter]
      refine ⟨mem_univ _, by simpa using huS, fun t => ?_⟩
      have h3 := p.adj_getVert_succ (i := t.val) (by rw [hp]; exact t.val_lt)
      change G.Adj (p.getVert t.val) (p.getVert (t + 1).val)
      by_cases h4 : t.val + 1 < L
      · have h5 : t + 1 = ((t.val + 1 : ℕ) : ZMod L) := by simp
        rwa [h5, ZMod.val_natCast, Nat.mod_eq_of_lt h4]
      · have h5 : t.val + 1 = L := by have := t.val_lt; omega
        have h6 : t + 1 = 0 := by
          rw [← ZMod.natCast_zmod_val t, ← Nat.cast_add_one, h5, ZMod.natCast_self]
        rw [h6, ZMod.val_zero, SimpleGraph.Walk.getVert_zero]
        rw [h5] at h3
        have h7 : p.getVert L = u := by rw [← hp, SimpleGraph.Walk.getVert_length]
        rwa [h7] at h3
    · rintro ⟨u, p⟩ hp ⟨v, q⟩ hq h
      have hp : p.length = L := by
        simpa [SimpleGraph.mem_finsetWalkLength_iff] using (mem_sigma.1 (mem_coe.1 hp)).2
      have hq : q.length = L := by
        simpa [SimpleGraph.mem_finsetWalkLength_iff] using (mem_sigma.1 (mem_coe.1 hq)).2
      have h1 : ∀ i < L, p.getVert i = q.getVert i := by
        intro i hi
        have := congrFun h (i : ZMod L)
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi] using this
      have h2 : u = v := by simpa using h1 0 (NeZero.pos L)
      subst h2
      congr 1
      refine SimpleGraph.Walk.ext_getVert fun i => ?_
      rcases lt_or_ge i L with h3 | h3
      · exact h1 i h3
      · rw [p.getVert_of_length_le (by omega), q.getVert_of_length_le (by omega)]
  have hS : (T.sigma fun x => Fintype.piFinset fun i : Fin h =>
      G.neighborFinset (x (pos D h L i))).card ≤
      ((Homs D h L G).filter fun f => f (.inr 0) ∈ S).card := by
    refine card_le_card_of_injOn (fun p => Sum.elim p.2 p.1) ?_ ?_
    · rintro ⟨x, z⟩ hp
      rw [mem_coe, mem_sigma, hT, mem_filter, Fintype.mem_piFinset] at hp
      rw [mem_coe, mem_filter, mem_homs]
      refine ⟨?_, hp.1.2.1⟩
      rintro (t | i)
      · exact hp.1.2.2 t
      · exact (G.mem_neighborFinset _ _).1 (hp.2 i)
    · rintro ⟨x, z⟩ _ ⟨x', z'⟩ _ h
      have h1 : x = x' := funext fun t => congrFun h (.inr t)
      have h2 : z = z' := funext fun i => congrFun h (.inl i)
      subst h1; subst h2; rfl
  refine le_trans ?_ hS
  rw [card_sigma, pow_add]
  calc k ^ L * k ^ h ≤ T.card * k ^ h := by gcongr
    _ = ∑ _x ∈ T, k ^ h := by simp
    _ ≤ _ := sum_le_sum fun x _ => by
      rw [Fintype.card_piFinset]
      calc k ^ h = ∏ _i : Fin h, k := by simp
        _ ≤ _ := prod_le_prod fun i _ => by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hk _

lemma homs_lower [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {D h L k : ℕ} [NeZero L]
    (hk : ∀ v, k ≤ G.degree v) (hL : Even L) : k ^ (L + h) ≤ (Homs D h L G).card := by
  obtain ⟨m, hm⟩ := hL
  have h1 := closed_walks G hk m
  rw [← two_mul] at hm
  rw [← hm] at h1
  simpa using homs_lower_on G (D := D) (h := h) hk univ h1

/-! ### Two hooked cycles that overlap -/

omit [DecidableEq V] [Fintype V] in
lemma hook_near {D h L : ℕ} [NeZero L] (hD : 2 ≤ D) (hL : L = h * (D - 1)) (t : ZMod L) :
    ∃ a < D - 1, ∃ i, pos D h L i = t - (a : ℕ) := by
  have h1 := t.val_lt
  have h2 : 0 < D - 1 := by omega
  refine ⟨t.val % (D - 1), Nat.mod_lt _ h2, ⟨t.val / (D - 1), ?_⟩, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul h2, ← hL]; exact h1
  · rw [pos, eq_sub_iff_add_eq, ← Nat.cast_add]
    change ((t.val / (D - 1) * (D - 1) + t.val % (D - 1) : ℕ) : ZMod L) = t
    rw [Nat.div_add_mod', ZMod.natCast_zmod_val]

lemma arc_count {D h L : ℕ} [NeZero L] (hD : 2 ≤ D) (hL : L = h * (D - 1))
    (T : Finset (ZMod L)) (h0 : T.Nonempty) (h1 : T ≠ univ) :
    T.card + 1 ≤ (D - 1) * ((univ.filter fun t => t ∉ T ∧ t + 1 ∈ T).card +
      (univ.filter fun i : Fin h => pos D h L i ∈ T).card) := by
  classical
  set En := univ.filter fun t => t ∉ T ∧ t + 1 ∈ T with hEn
  set Hk := univ.filter fun i : Fin h => pos D h L i ∈ T with hHk
  -- an entry point
  have hent : ∃ t, t ∉ T ∧ t + 1 ∈ T := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu⟩ : ∃ u, u ∉ T := by
      by_contra h; push Not at h; exact h1 (eq_univ_iff_forall.2 h)
    have h2 : ∀ n : ℕ, u + n ∉ T := by
      intro n
      induction n with
      | zero => simpa using hu
      | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact hcon _ ih
    obtain ⟨t, ht⟩ := h0
    apply h2 (t - u).val
    rw [ZMod.natCast_zmod_val]; simpa using ht
  obtain ⟨t₀, ht₀, ht₁⟩ := hent
  obtain ⟨a₀, ha₀, i₀, hi₀⟩ := hook_near hD hL (t₀ + 1 + ((D - 2 : ℕ) : ZMod L))
  have hi₀' : pos D h L i₀ = t₀ + 1 + ((D - 2 - a₀ : ℕ) : ZMod L) := by
    have h2 := Nat.cast_sub (R := ZMod L) (show a₀ ≤ D - 2 by omega)
    rw [hi₀, h2]; ring
  have key : ∀ t ∈ T, ∃ a < D - 1, (∃ i, pos D h L i = t - (a : ℕ) ∧ t - (a : ℕ) ∈ T) ∨
      (t - (a : ℕ) ∈ T ∧ t - (a : ℕ) - 1 ∉ T ∧ ∀ i, pos D h L i ≠ t) := by
    intro t ht
    by_cases hh : ∃ i, pos D h L i = t
    · obtain ⟨i, hi⟩ := hh
      exact ⟨0, by omega, .inl ⟨i, by simpa using hi, by simpa using ht⟩⟩
    obtain ⟨a, ha, i, hi⟩ := hook_near hD hL t
    by_cases h3 : ∀ b ≤ a, t - (b : ℕ) ∈ T
    · exact ⟨a, ha, .inl ⟨i, hi, h3 a le_rfl⟩⟩
    · push Not at h3
      have h4 : ∃ b : ℕ, t - (b : ℕ) ∉ T := ⟨_, h3.choose_spec.2⟩
      have h5 := Nat.find_spec h4
      have h6 : Nat.find h4 ≤ a := (Nat.find_min' h4 h3.choose_spec.2).trans h3.choose_spec.1
      have h7 : Nat.find h4 ≠ 0 := by intro h; rw [h] at h5; simp at h5; exact h5 ht
      have h8 := Nat.find_min h4 (m := Nat.find h4 - 1) (by omega)
      refine ⟨Nat.find h4 - 1, by omega, .inr ⟨not_not.1 h8, ?_, fun i hi => hh ⟨i, hi⟩⟩⟩
      have h9 : t - ((Nat.find h4 - 1 : ℕ) : ZMod L) - 1 = t - ((Nat.find h4 : ℕ) : ZMod L) := by
        rw [Nat.cast_sub (by omega)]; ring
      rw [h9]; exact h5
  have key' : ∀ t, ∃ p : (ZMod L ⊕ Fin h) × ℕ, t ∈ T →
      p ∈ ((En.disjSum Hk) ×ˢ range (D - 1)).erase (.inl t₀, D - 2 - a₀) ∧
      t = Sum.elim (fun e => e + 1) (pos D h L) p.1 + (p.2 : ℕ) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨a, ha, ⟨i, hi, hiT⟩ | ⟨h3, h4, h5⟩⟩ := key t ht
      · refine ⟨(.inr i, a), fun _ => ⟨?_, by simp [hi]⟩⟩
        simp [hHk, hi, hiT, ha]
      · refine ⟨(.inl (t - a - 1), a), fun _ => ⟨?_, by simp⟩⟩
        simp only [mem_erase, ne_eq, Prod.mk.injEq, Sum.inl.injEq, not_and, mem_product,
          inl_mem_disjSum, hEn, mem_filter, mem_univ, true_and, mem_range, sub_add_cancel]
        refine ⟨fun h6 h7 => h5 i₀ ?_, ⟨h4, h3⟩, ha⟩
        rw [hi₀', ← h6, ← h7]; ring
    · exact ⟨(.inl 0, 0), fun h => absurd h ht⟩
  choose φ hφ using key'
  have h2 : T.card ≤ (((En.disjSum Hk) ×ˢ range (D - 1)).erase (.inl t₀, D - 2 - a₀)).card := by
    refine card_le_card_of_injOn φ (fun t ht => (hφ t ht).1) fun t ht t' ht' h => ?_
    rw [(hφ t ht).2, (hφ t' ht').2, h]
  have h3 : (.inl t₀, D - 2 - a₀) ∈ (En.disjSum Hk) ×ˢ range (D - 1) := by
    simp only [mem_product, inl_mem_disjSum, hEn, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨⟨ht₀, ht₁⟩, by omega⟩
  have h4 := card_erase_add_one h3
  rw [card_product, card_disjSum, card_range] at h4
  rw [mul_comm (D - 1)]
  omega

/-- The edge set of a hooked cycle. -/
def Ed (D h L : ℕ) [NeZero L] (a : Fin h ⊕ ZMod L → V) : Finset (Sym2 V) :=
  univ.image fun e => s(a (F₁ D h L e).1, a (F₁ D h L e).2)

omit [DecidableEq V] [Fintype V] in
lemma edge_inj {D h L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : Fin h ⊕ ZMod L → V}
    (ha : Function.Injective a) :
    Function.Injective fun e => s(a (F₁ D h L e).1, a (F₁ D h L e).2) := by
  have h2 : (2 : ZMod L) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 L).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  rintro (t | i) (t' | i') h <;> rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact congrArg _ (Sum.inr_injective (ha h3))
  · have h5 := Sum.inr_injective (ha h3)
    have h6 := Sum.inr_injective (ha h4)
    exfalso; apply h2
    have : t' + 1 + 1 = t' := by rw [← h5]; exact h6
    calc (2 : ZMod L) = t' + 1 + 1 - t' := by ring
      _ = 0 := by rw [this, sub_self]
  · exact absurd (ha h4) (by simp [F₁])
  · exact absurd (ha h3) (by simp [F₁])
  · exact absurd (ha h4) (by simp [F₁])
  · exact absurd (ha h4) (by simp [F₁])
  · exact congrArg _ (Sum.inl_injective (ha h4))
  · exact absurd (ha h3) (by simp [F₁])

omit [Fintype V] in
lemma weight₂ {D h L : ℕ} [NeZero L] (hD : 2 ≤ D) (hL : L = h * (D - 1)) (hL3 : 3 ≤ L)
    {a b : Fin h ⊕ ZMod L → V} (ha : Function.Injective a) (hb : Function.Injective b)
    (hz : ∀ i, ∃ j, b (.inl i) = a (.inl j)) (hsh : ∃ t t', b (.inr t) = a (.inr t'))
    (hne : ¬ Ed D h L b ⊆ Ed D h L a) :
    D * (univ.image a ∪ univ.image b).card ≤
      (D - 1) * (Ed D h L a ∪ Ed D h L b).card + (D * h - 1) := by
  classical
  have hcX : Fintype.card (Fin h ⊕ ZMod L) = L + h := by
    rw [Fintype.card_sum, Fintype.card_fin, ZMod.card, add_comm]
  have hcE : Fintype.card (ZMod L ⊕ Fin h) = L + h := by
    rw [Fintype.card_sum, Fintype.card_fin, ZMod.card]
  have hDh : D * h = L + h := by
    obtain ⟨r, rfl⟩ : ∃ r, D = r + 1 := ⟨D - 1, by omega⟩
    rw [hL]; simp; ring
  have hA : (univ.image a).card = L + h := by rw [card_image_of_injective _ ha, card_univ, hcX]
  have hEA : (Ed D h L a).card = L + h := by
    rw [Ed, card_image_of_injective _ (edge_inj hL3 ha), card_univ, hcE]
  set T := univ.filter fun t : ZMod L => b (.inr t) ∉ univ.image a with hT
  have hV : (univ.image a ∪ univ.image b).card ≤ L + h + T.card := by
    have : univ.image a ∪ univ.image b ⊆ univ.image a ∪ T.image fun t => b (.inr t) := by
      refine union_subset subset_union_left fun v hv => ?_
      obtain ⟨i | t, _, rfl⟩ := mem_image.1 hv
      · obtain ⟨j, hj⟩ := hz i
        exact mem_union_left _ (hj ▸ mem_image_of_mem a (mem_univ _))
      · by_cases h1 : b (.inr t) ∈ univ.image a
        · exact mem_union_left _ h1
        · exact mem_union_right _ (mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩)
    refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
    rw [hA]
    exact Nat.add_le_add_left card_image_le _
  rcases T.eq_empty_or_nonempty with hT0 | hT0
  · rw [hT0, card_empty, add_zero] at hV
    obtain ⟨e, he, he'⟩ := not_subset.1 hne
    have h1 : L + h + 1 ≤ (Ed D h L a ∪ Ed D h L b).card := by
      rw [← hEA, ← card_insert_of_notMem he']
      exact card_le_card (insert_subset (mem_union_right _ he) subset_union_left)
    obtain ⟨r, rfl⟩ : ∃ r, D = r + 1 := ⟨D - 1, by omega⟩
    rw [hDh]
    simp only [Nat.add_sub_cancel]
    have h2 := Nat.mul_le_mul_left (r + 1) hV
    have h3 := Nat.mul_le_mul_left r h1
    have h4 : (r + 1) * (L + h) = r * (L + h) + (L + h) := by ring
    have h5 : r * (L + h + 1) = r * (L + h) + r := by ring
    omega
  · have hT1 : T ≠ univ := by
      obtain ⟨t, t', h1⟩ := hsh
      intro h2
      have h3 : t ∈ T := h2 ▸ mem_univ t
      exact (mem_filter.1 h3).2 (h1 ▸ mem_image_of_mem a (mem_univ _))
    have hac := arc_count hD hL T hT0 hT1
    set En := univ.filter fun t => t ∉ T ∧ t + 1 ∈ T with hEn
    set Hk := univ.filter fun i : Fin h => pos D h L i ∈ T with hHk
    have hdis : Disjoint T En := by
      rw [disjoint_left]; intro t h1 h2; exact (mem_filter.1 h2).2.1 h1
    set I := (T ∪ En).disjSum Hk with hI
    have hIc : I.card = T.card + En.card + Hk.card := by
      rw [hI, card_disjSum, card_union_of_disjoint hdis]
    set N := I.image fun e => s(b (F₁ D h L e).1, b (F₁ D h L e).2) with hN
    have hNc : N.card = I.card := card_image_of_injective _ (edge_inj hL3 hb)
    have hAv : ∀ e ∈ Ed D h L a, ∀ v ∈ e, v ∈ univ.image a := by
      intro e he v hv
      obtain ⟨e, _, rfl⟩ := mem_image.1 he
      rcases Sym2.mem_iff.1 hv with rfl | rfl <;> exact mem_image_of_mem a (mem_univ _)
    have hTn : ∀ t ∈ T, b (.inr t) ∉ univ.image a := fun t ht => (mem_filter.1 ht).2
    have hdN : Disjoint (Ed D h L a) N := by
      rw [disjoint_right]
      intro e he he'
      obtain ⟨t | i, hi, rfl⟩ := mem_image.1 he
      · rw [hI, inl_mem_disjSum, mem_union] at hi
        rcases hi with hi | hi
        · exact hTn t hi (hAv _ he' _ (Sym2.mem_mk_left _ _))
        · exact hTn _ (mem_filter.1 hi).2.2 (hAv _ he' _ (Sym2.mem_mk_right _ _))
      · rw [hI, inr_mem_disjSum] at hi
        exact hTn _ (mem_filter.1 hi).2 (hAv _ he' _ (Sym2.mem_mk_left _ _))
    have h1 : L + h + (T.card + En.card + Hk.card) ≤ (Ed D h L a ∪ Ed D h L b).card := by
      rw [← hIc, ← hNc, ← hEA, ← card_union_of_disjoint hdN]
      refine card_le_card (union_subset_union_right ?_)
      exact image_subset_image (subset_univ _)
    obtain ⟨r, rfl⟩ : ∃ r, D = r + 1 := ⟨D - 1, by omega⟩
    rw [hDh]
    simp only [Nat.add_sub_cancel] at hac ⊢
    have h2 := Nat.mul_le_mul_left (r + 1) hV
    have h3 := Nat.mul_le_mul_left r h1
    have h4 : (r + 1) * (L + h + T.card) = r * (L + h) + r * T.card + T.card + (L + h) := by ring
    have h5 : r * (L + h + (T.card + En.card + Hk.card)) =
      r * (L + h) + r * T.card + r * (En.card + Hk.card) := by ring
    omega

/-! ### Hooked cycles with the same edges -/

omit [DecidableEq V] [Fintype V] in
lemma pos_inj {D h L : ℕ} [NeZero L] (hD : 2 ≤ D) (hL : L = h * (D - 1)) :
    Function.Injective (pos D h L) := by
  intro i j hij
  have hlt : ∀ i : Fin h, i.1 * (D - 1) < L := fun i => by
    rw [hL]; exact Nat.mul_lt_mul_of_pos_right i.2 (by omega)
  have h1 := congrArg ZMod.val hij
  rw [pos, pos, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt i),
    Nat.mod_eq_of_lt (hlt j)] at h1
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) h1)

omit [Fintype V] in
/-- If the edges of `b` lie in `a`, then `b` is `a` turned to a hook, in one of two directions. -/
lemma turn {D h L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (hh : 0 < h)
    {a b : Fin h ⊕ ZMod L → V} (ha : Function.Injective a) (hb : Function.Injective b)
    (hz : ∀ i, ∃ j, b (.inl i) = a (.inl j)) (hz' : ∀ i, ∃ j, a (.inl i) = b (.inl j))
    (hsub : Ed D h L b ⊆ Ed D h L a) :
    (∀ j, ∃ i, b (.inr (pos D h L j)) = a (.inr (pos D h L i)) ∧ b (.inl j) = a (.inl i)) ∧
    ∃ i, ∃ s : Bool, ∀ n : ℕ,
      b (.inr (n : ZMod L)) = a (.inr (pos D h L i + (bif s then (n : ZMod L) else -n))) := by
  have hno : ∀ t i, b (.inr t) ≠ a (.inl i) := by
    intro t i h1
    obtain ⟨j, hj⟩ := hz' i
    exact absurd (hb (h1.trans hj)) (by simp)
  have hhook : ∀ j, ∃ i, b (.inr (pos D h L j)) = a (.inr (pos D h L i)) ∧
      b (.inl j) = a (.inl i) := by
    intro j
    obtain ⟨j', hj'⟩ := hz j
    have h1 := hsub (mem_image_of_mem _ (mem_univ (.inr j)))
    obtain ⟨t | i, _, h2⟩ := mem_image.1 h1
    · exfalso
      rcases Sym2.eq_iff.1 h2 with ⟨_, h3⟩ | ⟨h3, _⟩ <;>
      exact absurd (ha (h3.trans hj')) (by simp [F₁])
    · rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨i, h3.symm, h4.symm⟩
      · exact absurd h4.symm (hno _ _)
  have hcyc : ∀ t u, b (.inr t) = a (.inr u) →
      b (.inr (t + 1)) = a (.inr (u + 1)) ∨ b (.inr (t + 1)) = a (.inr (u - 1)) := by
    intro t u htu
    have h1 := hsub (mem_image_of_mem _ (mem_univ (.inl t)))
    obtain ⟨v | i, _, h2⟩ := mem_image.1 h1
    · rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have h5 : v = u := Sum.inr_injective (ha (h3.trans htu))
        subst h5; exact .inl h4.symm
      · have h5 : v + 1 = u := Sum.inr_injective (ha (h4.trans htu))
        right; rw [← h5, add_sub_cancel_right]; exact h3.symm
    · rcases Sym2.eq_iff.1 h2 with ⟨_, h4⟩ | ⟨_, h4⟩ <;> exact absurd h4.symm (hno _ _)
  refine ⟨hhook, ?_⟩
  have h2 : (2 : ZMod L) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 L).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  have hnb : ∀ n : ℕ, b (.inr ((n + 2 : ℕ) : ZMod L)) ≠ b (.inr (n : ZMod L)) := by
    intro n h3
    have h4 := Sum.inr_injective (hb h3)
    apply h2
    push_cast at h4
    simpa using h4
  obtain ⟨i, hi, _⟩ := hhook ⟨0, hh⟩
  have hp0 : pos D h L ⟨0, hh⟩ = 0 := by simp [pos]
  rw [hp0] at hi
  refine ⟨i, ?_⟩
  rcases hcyc 0 _ hi with h3 | h3
  · refine ⟨true, fun n => ?_⟩
    have : b (.inr (n : ZMod L)) = a (.inr (pos D h L i + n)) ∧
        b (.inr ((n + 1 : ℕ) : ZMod L)) = a (.inr (pos D h L i + (n + 1 : ℕ))) := by
      induction n with
      | zero => exact ⟨by simpa using hi, by simpa using h3⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have h5 := hcyc _ _ ih.2
        have h6 : ((n + 1 + 1 : ℕ) : ZMod L) = ((n + 1 : ℕ) : ZMod L) + 1 := by push_cast; ring
        rcases h5 with h5 | h5
        · rw [h6, h5]; congr 2; ring
        · exfalso; apply hnb n
          rw [show n + 2 = n + 1 + 1 by ring, h6, h5, ih.1]; congr 2; push_cast; ring
    simpa using this.1
  · refine ⟨false, fun n => ?_⟩
    have : b (.inr (n : ZMod L)) = a (.inr (pos D h L i - n)) ∧
        b (.inr ((n + 1 : ℕ) : ZMod L)) = a (.inr (pos D h L i - (n + 1 : ℕ))) := by
      induction n with
      | zero => exact ⟨by simpa using hi, by simpa using h3⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have h5 := hcyc _ _ ih.2
        have h6 : ((n + 1 + 1 : ℕ) : ZMod L) = ((n + 1 : ℕ) : ZMod L) + 1 := by push_cast; ring
        rcases h5 with h5 | h5
        · exfalso; apply hnb n
          rw [show n + 2 = n + 1 + 1 by ring, h6, h5, ih.1]; congr 2; push_cast; ring
        · rw [h6, h5]; congr 2; ring
    simpa [sub_eq_add_neg] using this.1

/-- The ordered root set of a hooked cycle with a labelling. -/
def root {h L : ℕ} (p : Equiv.Perm (Fin h) × (Fin h ⊕ ZMod L → V)) : Fin h → V :=
  fun i => p.2 (.inl (p.1.symm i))

omit [DecidableEq V] [Fintype V] in
lemma root_apply {h L : ℕ} (p : Equiv.Perm (Fin h) × (Fin h ⊕ ZMod L → V)) (i : Fin h) :
    p.2 (.inl i) = root p (p.1 i) := by simp [root]

omit [Fintype V] in
lemma class_card {D h L : ℕ} [NeZero L] (hD : 2 ≤ D) (hL : L = h * (D - 1)) (hL3 : 3 ≤ L)
    (hh : 0 < h) (p : Equiv.Perm (Fin h) × (Fin h ⊕ ZMod L → V)) (hp : Function.Injective p.2)
    (S : Finset (Equiv.Perm (Fin h) × (Fin h ⊕ ZMod L → V)))
    (hS : ∀ q ∈ S, Function.Injective q.2 ∧ root q = root p ∧ Ed D h L q.2 ⊆ Ed D h L p.2)
    (T : Finset (Fin h)) (hT : ∀ q ∈ S, ∀ i, q.2 (.inr 0) = p.2 (.inr (pos D h L i)) → i ∈ T) :
    S.card ≤ 2 * T.card := by
  have hz : ∀ q ∈ S, (∀ i, ∃ j, q.2 (.inl i) = p.2 (.inl j)) ∧
      ∀ i, ∃ j, p.2 (.inl i) = q.2 (.inl j) := by
    intro q hq
    have h1 := (hS q hq).2.1
    constructor
    · intro i; exact ⟨p.1.symm (q.1 i), by rw [root_apply, root_apply, h1]; simp⟩
    · intro i; exact ⟨q.1.symm (p.1 i), by rw [root_apply, root_apply, h1]; simp⟩
  have ht := fun q (hq : q ∈ S) =>
    turn (D := D) hL3 hh hp (hS q hq).1 (hz q hq).1 (hz q hq).2 (hS q hq).2.2
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  choose! fi fs hf using fun q (hq : q ∈ S) => (ht q hq).2
  have hroot : Function.Injective (root p) := by
    intro i j hij; exact p.1.symm.injective (Sum.inl_injective (hp hij))
  have h1 : S.card ≤ (T ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn (fun q => (fi q, fs q)) (fun q hq => ?_) ?_
    · rw [mem_coe] at hq
      refine mem_coe.2 (mem_product.2 ⟨hT q hq _ ?_, mem_univ _⟩)
      have h2 := hf q hq 0
      simpa using h2
    intro q hq q' hq' h
    rw [mem_coe] at hq hq'
    simp only [Prod.mk.injEq] at h
    have h2 : ∀ t : ZMod L, q.2 (.inr t) = q'.2 (.inr t) := by
      intro t
      rw [← ZMod.natCast_zmod_val t, hf q hq, hf q' hq', h.1, h.2]
    have h3 : ∀ j, q.2 (.inl j) = q'.2 (.inl j) := by
      intro j
      obtain ⟨i, h4, h5⟩ := (ht q hq).1 j
      obtain ⟨i', h6, h7⟩ := (ht q' hq').1 j
      have h8 : i = i' := pos_inj hD hL (Sum.inr_injective (hp (by rw [← h4, ← h6, h2])))
      rw [h5, h7, h8]
    have h4 : q.2 = q'.2 := funext fun x => by rcases x with j | t; exacts [h3 j, h2 t]
    have h5 : q.1 = q'.1 := Equiv.ext fun i => by
      apply hroot
      rw [← (hS q hq).2.1, ← root_apply, h3 i, root_apply, (hS q' hq').2.1, (hS q hq).2.1]
    exact Prod.ext h5 h4
  rw [card_product, card_univ, Fintype.card_bool] at h1
  omega

omit [DecidableEq V] [Fintype V] in
lemma greedy {α : Type*} [DecidableEq α] (S : Finset α) (R : α → α → Prop) [DecidableRel R]
    (hR : ∀ a b, R a b → R b a) (c : ℕ) (hc : ∀ p ∈ S, (S.filter (R p)).card ≤ c) :
    ∀ n, c * n < S.card → ∃ g : ℕ → α, (∀ i ≤ n, g i ∈ S) ∧
      ∀ i ≤ n, ∀ j ≤ n, i ≠ j → ¬ R (g i) (g j) := by
  intro n
  induction n with
  | zero =>
    intro h
    obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < S.card)
    exact ⟨fun _ => p, fun _ _ => hp, fun i hi j hj hij => absurd (by omega) hij⟩
  | succ n ih =>
    intro h
    obtain ⟨g, h1, h2⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_left c n.le_succ) h)
    have h3 : ((range (n + 1)).biUnion fun i => S.filter (R (g i))).card < S.card := by
      refine lt_of_le_of_lt (card_biUnion_le_card_mul _ _ c fun i hi => ?_) ?_
      · exact hc _ (h1 i (by rw [mem_range] at hi; omega))
      · rw [card_range, mul_comm]; exact h
    obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card h3
    have h4 : ∀ i ≤ n, ¬ R (g i) x := fun i hi hr =>
      hx' (mem_biUnion.2 ⟨i, mem_range.2 (by omega), mem_filter.2 ⟨hx, hr⟩⟩)
    refine ⟨fun i => if i ≤ n then g i else x, fun i _ => ?_, fun i hi j hj hij => ?_⟩
    · by_cases hin : i ≤ n
      · simpa [hin] using h1 i hin
      · simpa [hin] using hx
    · by_cases hin : i ≤ n <;> by_cases hjn : j ≤ n <;> simp only [hin, hjn, ite_true, ite_false]
      · exact h2 i hin j hjn hij
      · exact h4 i hin
      · exact fun hr => h4 j hjn (hR _ _ hr)
      · omega

/-! ### Disjoint hooked cycles on one root set form a core -/

omit [Fintype V] in
lemma union_core {G : SimpleGraph V} {D h L n : ℕ} [NeZero L] (hD : 2 ≤ D)
    (hL : L = h * (D - 1)) (hL3 : 3 ≤ L) (hh : 0 < h) (hn : 1 ≤ n) (hn2 : D = 2 → 2 ≤ n)
    (g : ℕ → Equiv.Perm (Fin h) × (Fin h ⊕ ZMod L → V)) (z : Fin h → V)
    (hz : ∀ c ≤ n, root (g c) = z) (hi : ∀ c ≤ n, Function.Injective (g c).2)
    (hhom : ∀ c ≤ n, ∀ e, G.Adj ((g c).2 (F₁ D h L e).1) ((g c).2 (F₁ D h L e).2))
    (hdis : ∀ c ≤ n, ∀ d ≤ n, c ≠ d → ∀ t t', (g c).2 (.inr t) ≠ (g d).2 (.inr t')) :
    ∃ U : Finset V, U.card ≤ h + (n + 1) * L ∧ IsCore D G U := by
  classical
  set U := univ.image z ∪ (range (n + 1)).biUnion fun c =>
    univ.image fun t : ZMod L => (g c).2 (.inr t) with hU
  have hzU : ∀ i, z i ∈ U := fun i => mem_union_left _ (mem_image_of_mem z (mem_univ i))
  have haU : ∀ c ≤ n, ∀ t, (g c).2 (.inr t) ∈ U := fun c hc t =>
    mem_union_right _ (mem_biUnion.2 ⟨c, mem_range.2 (by omega), mem_image.2 ⟨t, mem_univ _, rfl⟩⟩)
  have h2 : (2 : ZMod L) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 L).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  have hne : ∀ c ≤ n, ∀ t : ZMod L, (g c).2 (.inr (t + 1)) ≠ (g c).2 (.inr (t - 1)) := by
    intro c hc t h1
    have h3 := Sum.inr_injective (hi c hc h1)
    apply h2
    calc (2 : ZMod L) = (t + 1) - (t - 1) := by ring
      _ = 0 := by rw [h3, sub_self]
  have hfor : ∀ c ≤ n, ∀ t : ZMod L, G.Adj ((g c).2 (.inr t)) ((g c).2 (.inr (t + 1))) :=
    fun c hc t => hhom c hc (.inl t)
  have hbac : ∀ c ≤ n, ∀ t : ZMod L, G.Adj ((g c).2 (.inr t)) ((g c).2 (.inr (t - 1))) := by
    intro c hc t
    have := (hfor c hc (t - 1)).symm
    rwa [sub_add_cancel] at this
  have hhk : ∀ c ≤ n, ∀ i, G.Adj ((g c).2 (.inr (pos D h L i))) (z ((g c).1 i)) := by
    intro c hc i
    have := hhom c hc (.inr i)
    change G.Adj _ ((g c).2 (.inl i)) at this
    rwa [root_apply, hz c hc] at this
  have hzn : ∀ c ≤ n, ∀ i, ∃ j, G.Adj (z i) ((g c).2 (.inr (pos D h L j))) := by
    intro c hc i
    refine ⟨(g c).1.symm i, ?_⟩
    have := (hhk c hc ((g c).1.symm i)).symm
    rwa [Equiv.apply_symm_apply] at this
  have hza : ∀ c ≤ n, ∀ t i, (g c).2 (.inr t) ≠ z i := by
    intro c hc t i h1
    rw [← hz c hc] at h1
    exact absurd (hi c hc h1) (by simp)
  have hcase : ∀ v ∈ U, (∃ i, v = z i) ∨ ∃ c ≤ n, ∃ t, v = (g c).2 (.inr t) := by
    intro v hv
    rcases mem_union.1 hv with h1 | h1
    · obtain ⟨i, _, rfl⟩ := mem_image.1 h1; exact .inl ⟨i, rfl⟩
    · obtain ⟨c, hc, h1⟩ := mem_biUnion.1 h1
      obtain ⟨t, _, rfl⟩ := mem_image.1 h1
      exact .inr ⟨c, by rw [mem_range] at hc; omega, t, rfl⟩
  refine ⟨U, ?_, ⟨z ⟨0, hh⟩, hzU _⟩, ?_, ?_⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact card_image_le.trans (by simp)
    · refine (card_biUnion_le_card_mul _ _ L fun c _ => ?_).trans (by simp)
      exact card_image_le.trans (by rw [card_univ, ZMod.card])
  · intro v hv
    rcases hcase v hv with ⟨i, rfl⟩ | ⟨c, hc, t, rfl⟩
    · obtain ⟨j, hj⟩ := hzn 0 (by omega) i
      obtain ⟨j', hj'⟩ := hzn 1 hn i
      exact ⟨_, haU 0 (by omega) _, _, haU 1 hn _, hdis 0 (by omega) 1 hn (by omega) _ _, hj, hj'⟩
    · exact ⟨_, haU c hc _, _, haU c hc _, hne c hc t, hfor c hc t, hbac c hc t⟩
  · rintro ⟨q, hq, hqU, hqn⟩
    have hthree : ∀ i, 0 < i → i < D → ∀ x ∈ U, ∀ y ∈ U, ∀ w ∈ U, x ≠ y → x ≠ w → y ≠ w →
        G.Adj (q i) x → G.Adj (q i) y → G.Adj (q i) w → False := by
      intro i h3 h4 x hx y hy w hw hxy hxw hyw h5 h6 h7
      have h8 := hqn i h3 h4 x hx h5
      have h9 := hqn i h3 h4 y hy h6
      have h10 := hqn i h3 h4 w hw h7
      rcases h8 with h8 | h8 <;> rcases h9 with h9 | h9 <;> rcases h10 with h10 | h10 <;>
        first
        | exact hxy (h8.trans h9.symm)
        | exact hxw (h8.trans h10.symm)
        | exact hyw (h9.trans h10.symm)
    have hnohook : ∀ i, 0 < i → i < D → ∀ c ≤ n, ∀ j, q i ≠ (g c).2 (.inr (pos D h L j)) := by
      intro i h3 h4 c hc j h5
      refine hthree i h3 h4 _ (haU c hc (pos D h L j + 1)) _ (haU c hc (pos D h L j - 1)) _
        (hzU ((g c).1 j)) (hne c hc _) (hza c hc _ _) (hza c hc _ _) ?_ ?_ ?_ <;> rw [h5]
      exacts [hfor c hc _, hbac c hc _, hhk c hc _]
    rcases hcase _ (hqU 1 (by omega)) with ⟨i, h1⟩ | ⟨c, hc, t, h1⟩
    · obtain ⟨j, hj⟩ := hzn 0 (by omega) i
      obtain ⟨j', hj'⟩ := hzn 1 hn i
      have hd := hdis 0 (by omega) 1 hn (by omega) (pos D h L j) (pos D h L j')
      by_cases hD2 : D = 2
      · obtain ⟨j'', hj''⟩ := hzn 2 (hn2 hD2) i
        exact hthree 1 one_pos (by omega) _ (haU 0 (by omega) _) _ (haU 1 hn _) _
          (haU 2 (hn2 hD2) _) hd (hdis 0 (by omega) 2 (hn2 hD2) (by omega) _ _)
          (hdis 1 hn 2 (hn2 hD2) (by omega) _ _) (h1 ▸ hj) (h1 ▸ hj') (h1 ▸ hj'')
      · have h3 := hqn 1 one_pos (by omega) _ (haU 0 (by omega) _) (h1 ▸ hj)
        have h4 := hqn 1 one_pos (by omega) _ (haU 1 hn _) (h1 ▸ hj')
        rcases h3 with h3 | h3
        · rcases h4 with h4 | h4
          · exact hd (h3.trans h4.symm)
          · exact hnohook 2 (by omega) (by omega) 1 hn j' h4.symm
        · exact hnohook 2 (by omega) (by omega) 0 (by omega) j h3.symm
    · have hdir : ∃ s : ZMod L, (s = 1 ∨ s = -1) ∧ q 2 = (g c).2 (.inr (t + s)) := by
        have h3 := hqn 1 one_pos (by omega) _ (haU c hc _) (h1 ▸ hfor c hc t)
        have h4 := hqn 1 one_pos (by omega) _ (haU c hc _) (h1 ▸ hbac c hc t)
        rcases h3 with h3 | h3
        · rcases h4 with h4 | h4
          · exact absurd (h3.trans h4.symm) (hne c hc t)
          · exact ⟨-1, .inr rfl, by rw [← sub_eq_add_neg]; exact h4.symm⟩
        · exact ⟨1, .inl rfl, h3.symm⟩
      obtain ⟨s, hs, hq2⟩ := hdir
      have hwalk : ∀ j : ℕ, j + 1 < D → q (j + 1) = (g c).2 (.inr (t + j * s)) ∧
          q (j + 2) = (g c).2 (.inr (t + (j + 1 : ℕ) * s)) := by
        intro j
        induction j with
        | zero => intro _; exact ⟨by simpa using h1, by simpa using hq2⟩
        | succ j ih =>
          intro hj
          obtain ⟨h3, h4⟩ := ih (by omega)
          refine ⟨h4, ?_⟩
          have h5 : G.Adj (q (j + 2)) ((g c).2 (.inr (t + (j + 1 + 1 : ℕ) * s))) := by
            rw [h4]
            rcases hs with rfl | rfl
            · convert hfor c hc _ using 3; push_cast; ring
            · convert hbac c hc _ using 3; push_cast; ring
          rcases hqn (j + 2) (by omega) (by omega) _ (haU c hc _) h5 with h6 | h6
          · exfalso
            rw [show j + 2 - 1 = j + 1 by omega, h3] at h6
            have h7 := Sum.inr_injective (hi c hc h6)
            apply h2
            have h8 : (2 : ZMod L) * s = 0 := by
              calc (2 : ZMod L) * s = (t + (j + 1 + 1 : ℕ) * s) - (t + j * s) := by push_cast; ring
                _ = 0 := by rw [h7, sub_self]
            rcases hs with rfl | rfl <;> simpa using h8
          · exact h6.symm
      rcases hs with rfl | rfl
      · obtain ⟨a, ha, j, hj⟩ := hook_near hD hL (t + ((D - 2 : ℕ) : ZMod L))
        refine hnohook (D - 2 - a + 1) (by omega) (by omega) c hc j ?_
        rw [(hwalk (D - 2 - a) (by omega)).1, hj,
          Nat.cast_sub (R := ZMod L) (show a ≤ D - 2 by omega)]
        exact congrArg (fun u => (g c).2 (Sum.inr u)) (by ring)
      · obtain ⟨a, ha, j, hj⟩ := hook_near hD hL t
        refine hnohook (a + 1) (by omega) (by omega) c hc j ?_
        rw [(hwalk a (by omega)).1, hj]
        exact congrArg (fun u => (g c).2 (Sum.inr u)) (by ring)

/-! ### Counting pairs of hooked cycles on the same root set -/

/-- Edges of two hooked cycles on the same `h` roots, labelled by `σ` and `τ`. -/
def F₂ (D h L : ℕ) (σ τ : Equiv.Perm (Fin h)) : (ZMod L ⊕ Fin h) ⊕ (ZMod L ⊕ Fin h) →
    (Fin h ⊕ ZMod L ⊕ ZMod L) × (Fin h ⊕ ZMod L ⊕ ZMod L)
  | .inl (.inl t) => (.inr (.inl t), .inr (.inl (t + 1)))
  | .inl (.inr i) => (.inr (.inl (pos D h L i)), .inl (σ i))
  | .inr (.inl t) => (.inr (.inr t), .inr (.inr (t + 1)))
  | .inr (.inr i) => (.inr (.inr (pos D h L i)), .inl (τ i))

def fstC {h L : ℕ} (σ : Equiv.Perm (Fin h)) (f : Fin h ⊕ ZMod L ⊕ ZMod L → V) :
    Fin h ⊕ ZMod L → V := Sum.elim (fun i => f (.inl (σ i))) fun t => f (.inr (.inl t))

def sndC {h L : ℕ} (τ : Equiv.Perm (Fin h)) (f : Fin h ⊕ ZMod L ⊕ ZMod L → V) :
    Fin h ⊕ ZMod L → V := Sum.elim (fun i => f (.inl (τ i))) fun t => f (.inr (.inr t))

/-- The two cycles share a vertex. -/
def Meet {h L : ℕ} (p q : Equiv.Perm (Fin h) × (Fin h ⊕ ZMod L → V)) : Prop :=
  ∃ t t', p.2 (.inr t) = q.2 (.inr t')

open Classical in
/-- Maps of two different overlapping hooked cycles. -/
noncomputable def Two (D h L : ℕ) [NeZero L] (G : SimpleGraph V) (σ τ : Equiv.Perm (Fin h)) :
    Finset (Fin h ⊕ ZMod L ⊕ ZMod L → V) :=
  univ.filter fun f => (fstC σ f ∈ Homs D h L G ∧ Function.Injective (fstC σ f)) ∧
    (sndC τ f ∈ Homs D h L G ∧ Function.Injective (sndC τ f)) ∧
    (∃ t t', sndC τ f (.inr t) = fstC σ f (.inr t')) ∧
    ¬ Ed D h L (sndC τ f) ⊆ Ed D h L (fstC σ f)

lemma two_card {G : SimpleGraph V} [DecidableRel G.Adj] {D h L B k s : ℕ} [NeZero L]
    (hD : 2 ≤ D) (hL : L = h * (D - 1)) (hL3 : 3 ≤ L)
    (hk : 1 ≤ k) (hg : ((2 * D + 1 : ℕ) : ℕ∞) ≤ G.egirth) (hn : Fintype.card V ≤ B * k ^ D)
    (hdeg : ∀ v : V, (univ.filter (fun w => G.Adj v w)).card ≤ B * k) (hB : 1 ≤ B)
    (hcore : ∀ W : Finset V, W.card ≤ s → ¬ IsCore D G W) (hs : h + 2 * L ≤ s)
    (σ τ : Equiv.Perm (Fin h)) :
    (Two D h L G σ τ).card ≤
      (h + 2 * L) ^ (h + 2 * L) * B ^ (h + 2 * L) * k ^ (D * h - 1) := by
  classical
  have hcX : Fintype.card (Fin h ⊕ ZMod L ⊕ ZMod L) = h + 2 * L := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, ZMod.card]; ring
  have : Nonempty (Fin h ⊕ ZMod L ⊕ ZMod L) := ⟨.inr (.inl 0)⟩
  have h1 := hom_count (F₂ D h L σ τ) (t := D * h - 1) hD hk hg hn hdeg hB hcore
    (by rw [hcX]; exact hs) (Two D h L G σ τ) ?_ ?_
  · rwa [hcX] at h1
  · intro f hf
    rw [Two, mem_filter] at hf
    have ha := mem_homs.1 hf.2.1.1
    have hb := mem_homs.1 hf.2.2.1.1
    rintro ((t | i) | (t | i))
    exacts [ha (.inl t), ha (.inr i), hb (.inl t), hb (.inr i)]
  · intro f hf
    rw [Two, mem_filter] at hf
    obtain ⟨-, ⟨-, ha⟩, ⟨-, hb⟩, hsh, hne⟩ := hf
    have hw := weight₂ hD hL hL3 ha hb
      (fun i => ⟨σ.symm (τ i), by simp [fstC, sndC]⟩) hsh hne
    have e1 : univ.image (fstC σ f) ∪ univ.image (sndC τ f) = univ.image f := by
      ext v
      simp only [mem_union, mem_image, mem_univ, true_and, Sum.exists, fstC, sndC,
        Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ((⟨i, h⟩ | ⟨t, h⟩) | (⟨i, h⟩ | ⟨t, h⟩))
        exacts [.inl ⟨_, h⟩, .inr (.inl ⟨_, h⟩), .inl ⟨_, h⟩, .inr (.inr ⟨_, h⟩)]
      · rintro (⟨i, h⟩ | ⟨t, h⟩ | ⟨t, h⟩)
        · exact .inl (.inl ⟨σ.symm i, by simpa using h⟩)
        · exact .inl (.inr ⟨t, h⟩)
        · exact .inr (.inr ⟨t, h⟩)
    have e2 : Ed D h L (fstC σ f) ∪ Ed D h L (sndC τ f) =
        univ.image fun e => s(f (F₂ D h L σ τ e).1, f (F₂ D h L σ τ e).2) := by
      ext e
      simp only [mem_union, mem_image, mem_univ, true_and, Sum.exists, Ed, F₁, F₂, fstC, sndC,
        Sum.elim_inl, Sum.elim_inr]
    rw [e1, e2] at hw
    exact hw

/-- The main inequality when there is no small core. Only cycles with property `St` are used, with labellings
in `P`. `T` contains the hooks at which another such cycle can start, and `R` all root tuples. -/
lemma main_gen [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {D h L B k n : ℕ}
    [NeZero L] (hD : 2 ≤ D) (hL : L = h * (D - 1)) (hL2 : 2 * D + 2 ≤ L)
    (hn1 : 1 ≤ n) (hn2 : D = 2 → 2 ≤ n)
    (hk : 1 ≤ k) (hg : ((2 * D + 1 : ℕ) : ℕ∞) ≤ G.egirth) (hn : Fintype.card V ≤ B * k ^ D)
    (hdeg : ∀ v, G.degree v ≤ B * k) (hB : 1 ≤ B)
    (hcore : ∀ W : Finset V, W.card ≤ h + (n + 1) * L → ¬ IsCore D G W)
    (St : (Fin h ⊕ ZMod L → V) → Prop) [DecidablePred St] (P : Finset (Equiv.Perm (Fin h)))
    (T : Finset (Fin h)) (R : Finset (Fin h → V))
    (hSt : k ^ (L + h) ≤ ((Homs D h L G).filter St).card)
    (hT : ∀ f ∈ Homs D h L G, ∀ g ∈ Homs D h L G, St f → St g →
      ∀ i, g (.inr 0) = f (.inr (pos D h L i)) → i ∈ T)
    (hR : ∀ σ ∈ P, ∀ f ∈ Homs D h L G, St f → root (σ, f) ∈ R) :
    P.card * k ^ (D * h) ≤ 2 * T.card * n * R.card +
      (P.card * ((h + L) ^ (h + L) * B ^ (h + L)) + h.factorial * h.factorial *
        ((h + 2 * L) ^ (h + 2 * L) * B ^ (h + 2 * L))) * k ^ (D * h - 1) := by
  classical
  have hh : 0 < h := by
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · simp at hL; omega
    · exact h0
  have hL3 : 3 ≤ L := by omega
  have hDh : D * h = L + h := by
    obtain ⟨r, rfl⟩ : ∃ r, D = r + 1 := ⟨D - 1, by omega⟩
    rw [hL]; simp; ring
  have hsz : h + 2 * L ≤ h + (n + 1) * L := by
    have := Nat.mul_le_mul_right L (show 2 ≤ n + 1 by omega); omega
  have hdeg' : ∀ v : V, (univ.filter (fun w => G.Adj v w)).card ≤ B * k := fun v => by
    have := hdeg v
    rwa [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter] at this
  set Inj := ((Homs D h L G).filter St).filter Function.Injective with hInj
  have hI : k ^ (D * h) ≤ Inj.card +
      (h + L) ^ (h + L) * B ^ (h + L) * k ^ (D * h - 1) := by
    have h1 := hSt
    have h2 : Inj.card + (((Homs D h L G).filter St).filter fun f => ¬ Function.Injective f).card =
        ((Homs D h L G).filter St).card := by
      rw [hInj]; convert card_filter_add_card_filter_not (s := (Homs D h L G).filter St) Function.Injective
    have hcX : Fintype.card (Fin h ⊕ ZMod L) = h + L := by
      rw [Fintype.card_sum, Fintype.card_fin, ZMod.card]
    have : Nonempty (Fin h ⊕ ZMod L) := ⟨.inr 0⟩
    have h3 := hom_count (F₁ D h L) (t := D * h - 1) hD hk hg hn hdeg' hB hcore
      (by rw [hcX]; omega) (((Homs D h L G).filter St).filter fun f => ¬ Function.Injective f)
      (fun f hf => mem_homs.1 (mem_filter.1 (mem_filter.1 hf).1).1)
      (fun f hf => weight₁ hD hL hL2 f (mem_filter.1 hf).2)
    rw [hcX] at h3
    rw [hDh] at h3 ⊢
    omega
  set Q := P ×ˢ Inj with hQ
  have hQc : Q.card = P.card * Inj.card := by
    rw [hQ, card_product]
  have hQm : ∀ p ∈ Q, p.2 ∈ Homs D h L G ∧ Function.Injective p.2 := fun p hp =>
    have h1 := mem_filter.1 (mem_product.1 hp).2
    ⟨(mem_filter.1 h1.1).1, h1.2⟩
  have hQs : ∀ p ∈ Q, St p.2 := fun p hp =>
    (mem_filter.1 (mem_filter.1 (mem_product.1 hp).2).1).2
  let Cl := fun p p' : Equiv.Perm (Fin h) × (Fin h ⊕ ZMod L → V) =>
    p' ∈ Q ∧ root p' = root p ∧ Meet p' p ∧ ¬ Ed D h L p'.2 ⊆ Ed D h L p.2
  set Bad := Q.filter fun p => ∃ p', Cl p p' with hBad
  set Good := Q.filter fun p => ¬ ∃ p', Cl p p' with hGood
  have hsplit : Bad.card + Good.card = Q.card := card_filter_add_card_filter_not _
  have hBadc : Bad.card ≤ h.factorial * h.factorial *
      ((h + 2 * L) ^ (h + 2 * L) * B ^ (h + 2 * L) * k ^ (D * h - 1)) := by
    have hex : ∀ p ∈ Bad, ∃ p', Cl p p' := fun p hp => (mem_filter.1 hp).2
    choose! q hq using hex
    have e1 : ∀ p : Equiv.Perm (Fin h) × (Fin h ⊕ ZMod L → V), ∀ b : ZMod L → V,
        fstC p.1 (Sum.elim (root p) (Sum.elim (fun t => p.2 (.inr t)) b)) = p.2 := by
      intro p b
      funext x
      rcases x with i | t
      · simp [fstC, root]
      · rfl
    have e2 : ∀ p p' : Equiv.Perm (Fin h) × (Fin h ⊕ ZMod L → V), ∀ b : ZMod L → V,
        root p' = root p →
        sndC p'.1 (Sum.elim (root p) (Sum.elim b (fun t => p'.2 (.inr t)))) = p'.2 := by
      intro p p' b hr
      funext x
      rcases x with i | t
      · rw [← hr]; simp [sndC, root]
      · rfl
    have h1 : Bad.card ≤ ((univ : Finset (Equiv.Perm (Fin h) × Equiv.Perm (Fin h))).sigma
        fun st => Two D h L G st.1 st.2).card := by
      refine card_le_card_of_injOn (fun p => ⟨(p.1, (q p).1),
        Sum.elim (root p) (Sum.elim (fun t => p.2 (.inr t)) (fun t => (q p).2 (.inr t)))⟩) ?_ ?_
      · intro p hp
        rw [mem_coe] at hp ⊢
        obtain ⟨h2, h3, h4, h5⟩ := hq p hp
        rw [mem_sigma]
        refine ⟨mem_univ _, ?_⟩
        rw [Two, mem_filter]
        simp only [e1, e2 p (q p) _ h3]
        exact ⟨mem_univ _, hQm p (mem_filter.1 hp).1, hQm _ h2, h4, h5⟩
      · intro p hp p' hp' heq
        simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at heq
        have h2 := e1 p (fun t => (q p).2 (.inr t))
        have h3 := e1 p' (fun t => (q p').2 (.inr t))
        rw [heq.2, heq.1.1, h3] at h2
        exact Prod.ext heq.1.1 h2.symm
    refine h1.trans ?_
    rw [card_sigma]
    refine (sum_le_card_nsmul _ _ _ fun st _ =>
      two_card hD hL hL3 hk hg hn hdeg' hB hcore hsz st.1 st.2).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  have hGoodc : Good.card ≤ 2 * T.card * n * R.card := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z, _, hz⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := Good) (t := R) (f := root) (n := 2 * T.card * n)
      (fun p hp => by
        have h1 := (mem_filter.1 hp).1
        exact hR p.1 (mem_product.1 h1).1 p.2 (hQm p h1).1 (hQs p h1)) (by rw [mul_comm]; exact hcon)
    set S := Good.filter fun p => root p = z with hS
    have hSQ : ∀ p ∈ S, p ∈ Q ∧ root p = z ∧ ¬ ∃ p', Cl p p' := fun p hp => by
      have h1 := mem_filter.1 hp
      exact ⟨(mem_filter.1 h1.1).1, h1.2, (mem_filter.1 h1.1).2⟩
    obtain ⟨g, hg1, hg2⟩ := greedy S Meet (fun a b ⟨t, t', h⟩ => ⟨t', t, h.symm⟩) (2 * T.card)
      (fun p hp => by
        refine class_card hD hL hL3 hh p (hQm p (hSQ p hp).1).2 _ (fun q hq => ?_) T
          fun q hq => hT _ (hQm p (hSQ p hp).1).1 _ (hQm q (hSQ q (mem_filter.1 hq).1).1).1
            (hQs p (hSQ p hp).1) (hQs q (hSQ q (mem_filter.1 hq).1).1)
        rw [mem_filter] at hq
        obtain ⟨hq1, hq2, hq3⟩ := hSQ q hq.1
        refine ⟨(hQm q hq1).2, hq2.trans (hSQ p hp).2.1.symm, ?_⟩
        by_contra h1
        obtain ⟨t, t', h2⟩ := hq.2
        exact (hSQ p hp).2.2 ⟨q, hq1, hq2.trans (hSQ p hp).2.1.symm, ⟨t', t, h2.symm⟩, h1⟩)
      n hz
    obtain ⟨U, hU1, hU2⟩ := union_core (G := G) hD hL hL3 hh hn1 hn2 g z
      (fun c hc => (hSQ _ (hg1 c hc)).2.1) (fun c hc => (hQm _ (hSQ _ (hg1 c hc)).1).2)
      (fun c hc => mem_homs.1 (hQm _ (hSQ _ (hg1 c hc)).1).1)
      (fun c hc d hd hcd t t' h => hg2 c hc d hd hcd ⟨t, t', h⟩)
    exact hcore U hU1 hU2
  have h1 := Nat.mul_le_mul_left P.card hI
  rw [Nat.mul_add, ← hQc, ← hsplit] at h1
  calc _ ≤ _ := h1
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add hBadc hGoodc) _
    _ = _ := by ring

/-- The main inequality, with all hooked cycles. -/
lemma main_ineq [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {D h L B k n : ℕ}
    [NeZero L] (hD : 2 ≤ D) (hL : L = h * (D - 1)) (hL2 : 2 * D + 2 ≤ L) (hev : Even L)
    (hn1 : 1 ≤ n) (hn2 : D = 2 → 2 ≤ n)
    (hk : 1 ≤ k) (hg : ((2 * D + 1 : ℕ) : ℕ∞) ≤ G.egirth) (hn : Fintype.card V ≤ B * k ^ D)
    (hlow : ∀ v, k ≤ G.degree v) (hdeg : ∀ v, G.degree v ≤ B * k) (hB : 1 ≤ B)
    (hcore : ∀ W : Finset V, W.card ≤ h + (n + 1) * L → ¬ IsCore D G W) :
    h.factorial * k ^ (D * h) ≤ 2 * h * n * Fintype.card V ^ h +
      (h.factorial * ((h + L) ^ (h + L) * B ^ (h + L)) + h.factorial * h.factorial *
        ((h + 2 * L) ^ (h + 2 * L) * B ^ (h + 2 * L))) * k ^ (D * h - 1) := by
  have h1 := main_gen hD hL hL2 hn1 hn2 hk hg hn hdeg hB hcore (fun _ => True) univ univ univ
    (by simpa using homs_lower G (D := D) (h := h) hlow hev) (fun _ _ _ _ _ _ _ _ => mem_univ _)
    (fun _ _ _ _ _ => mem_univ _)
  simpa only [card_univ, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun] using h1

end Hooked

/-- **Small dense pieces for every girth.** Let `D ≥ 2`, and let `m ≥ 2` with `m ≥ 3` if `D = 2`.
Let `h` be such that `h (D - 1)` is even and more than `2 D`, and let
`2 (m - 1) C ^ h < (h - 1)!`. Then for all large `k`, every graph of girth at least `2 D + 1`
with at most `C k ^ D` vertices and all degrees between `k` and `K k` has a `D`-core on at most
`h + m h (D - 1)` vertices. -/
theorem exists_small_core (D h m K : ℕ) (C : ℝ) (hD : 2 ≤ D) (hm : 2 ≤ m) (hm3 : D = 2 → 3 ≤ m)
    (hev : Even (h * (D - 1))) (hL : 2 * D < h * (D - 1))
    (hC : 2 * ((m : ℝ) - 1) * C ^ h < ((h - 1).factorial : ℝ)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (V : Type*) [Fintype V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj], ((2 * D + 1 : ℕ) : ℕ∞) ≤ G.egirth →
      (Fintype.card V : ℝ) ≤ C * (k : ℝ) ^ D → (∀ v, k ≤ G.degree v) →
      (∀ v, G.degree v ≤ K * k) →
      ∃ U : Finset V, U.card ≤ h + m * (h * (D - 1)) ∧ IsCore D G U := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · simp at hL
    · omega⟩
  set h := h' + 1 with hh
  set L := h * (D - 1) with hLd
  have : NeZero L := ⟨by omega⟩
  set B := max (max K ⌈C⌉₊) 1 with hBd
  set c := h.factorial * ((h + L) ^ (h + L) * B ^ (h + L)) + h.factorial * h.factorial *
        ((h + 2 * L) ^ (h + 2 * L) * B ^ (h + 2 * L)) with hc
  have hδ : 0 < (h.factorial : ℝ) - 2 * h * n * C ^ h := by
    have h1 : (h.factorial : ℝ) = h * (h'.factorial : ℝ) := by
      rw [hh, Nat.factorial_succ]; push_cast; ring
    have h2 : (0 : ℝ) < h := by rw [hh]; positivity
    have h3 : 2 * (n : ℝ) * C ^ h < h'.factorial := by
      have h4 : h - 1 = h' := by omega
      rw [h4] at hC
      simpa using hC
    have h4 := mul_lt_mul_of_pos_left h3 h2
    rw [h1]; linarith
  set δ := (h.factorial : ℝ) - 2 * h * n * C ^ h with hδd
  refine ⟨⌈(c : ℝ) / δ⌉₊ + 1, fun k hk V _ _ G _ hg hn hlow hdeg => ?_⟩
  by_contra hcon
  push Not at hcon
  have hk1 : 1 ≤ k := by omega
  have hCB : C ≤ B := (Nat.le_ceil C).trans (by
    exact_mod_cast (le_max_right K ⌈C⌉₊).trans (le_max_left _ _))
  have hnB : Fintype.card V ≤ B * k ^ D := by
    have : (Fintype.card V : ℝ) ≤ B * (k : ℝ) ^ D := hn.trans (by gcongr)
    exact_mod_cast this
  have hmain := main_ineq (G := G) (B := B) (n := n) hD hLd (by
      obtain ⟨r, hr⟩ := hev; omega) hev (by omega) (fun h2 => by have := hm3 h2; omega)
    hk1 hg hnB hlow
    (fun v => (hdeg v).trans (Nat.mul_le_mul_right _
      ((le_max_left K ⌈C⌉₊).trans (le_max_left _ _))))
    (le_max_right _ _) hcon
  rw [← hc] at hmain
  have hmain' : (h.factorial : ℝ) * (k : ℝ) ^ (D * h) ≤
      2 * h * n * (Fintype.card V : ℝ) ^ h + c * (k : ℝ) ^ (D * h - 1) := by exact_mod_cast hmain
  have hp : (k : ℝ) ^ (D * h) = k * (k : ℝ) ^ (D * h - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))]
  have hV : (Fintype.card V : ℝ) ^ h ≤ C ^ h * (k : ℝ) ^ (D * h) := by
    rw [pow_mul, ← mul_pow]; gcongr
  have hkpos : (0 : ℝ) < (k : ℝ) ^ (D * h - 1) := by positivity
  have h5 : 2 * h * n * (Fintype.card V : ℝ) ^ h ≤ 2 * h * n * (C ^ h * (k : ℝ) ^ (D * h)) := by
    gcongr
  have h6 : (δ * k) * (k : ℝ) ^ (D * h - 1) ≤ c * (k : ℝ) ^ (D * h - 1) := by
    have : (δ * k) * (k : ℝ) ^ (D * h - 1) = δ * (k : ℝ) ^ (D * h) := by rw [hp]; ring
    rw [this, hδd]; nlinarith
  have h7 : δ * k ≤ c := le_of_mul_le_mul_right h6 hkpos
  have h8 : (c : ℝ) / δ < k := by
    have h9 := Nat.le_ceil ((c : ℝ) / δ)
    have h10 : ((⌈(c : ℝ) / δ⌉₊ : ℕ) : ℝ) < k := by exact_mod_cast (show _ < k by omega)
    linarith
  rw [div_lt_iff₀ hδ] at h8
  linarith

/-- For `D = 2` a core is a set whose vertices all have at least three neighbours in it. -/
lemma IsCore.three {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V}
    (h : IsCore 2 G U) : ∀ u ∈ U, 3 ≤ (U.filter fun w => G.Adj u w).card := by
  classical
  intro u hu
  obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := h.2.1 u hu
  by_contra hlt
  have h3 : ∀ w ∈ U, G.Adj u w → w = a ∨ w = b := by
    intro w hw h4
    by_contra h5
    push Not at h5
    apply hlt
    rw [← card_eq_three.2 ⟨w, a, b, h5.1, h5.2, hab, rfl⟩]
    refine card_le_card fun x hx => ?_
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp_all
  refine h.2.2 ⟨fun i => if i = 0 then a else if i = 1 then u else b, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i hi; interval_cases i <;> simp [h1.symm, h2]
  · intro i hi; obtain rfl : i = 0 := by omega
    simpa using hab
  · intro i hi; interval_cases i <;> simp [ha, hb, hu]
  · intro i hi hi'; obtain rfl : i = 1 := by omega
    simpa using h3

/-- Girth at least 5, at most `1.76 k²` vertices: at most 24 vertices, each with three
neighbours in the set. -/
theorem girth_five (K : ℕ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (V : Type*) [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj], 5 ≤ G.egirth →
      (Fintype.card V : ℝ) ≤ 1.76 * (k : ℝ) ^ 2 → (∀ v, k ≤ G.degree v) →
      (∀ v, G.degree v ≤ K * k) →
      ∃ U : Finset V, U.Nonempty ∧ U.card ≤ 24 ∧
        ∀ u ∈ U, 3 ≤ (U.filter fun w => G.Adj u w).card := by
  obtain ⟨k₀, h⟩ := exists_small_core 2 6 3 K 1.76 le_rfl (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by norm_num [Nat.factorial])
  refine ⟨k₀, fun k hk V _ _ G _ h1 h2 h3 h4 => ?_⟩
  obtain ⟨U, h5, h6⟩ := h k hk V G (by exact_mod_cast h1) h2 h3 h4
  exact ⟨U, h6.1, h5, h6.three⟩

/-- Girth at least 7, at most `1.31 k³` vertices: a 3-core on at most 20 vertices. -/
theorem girth_seven (K : ℕ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (V : Type*) [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj], 7 ≤ G.egirth →
      (Fintype.card V : ℝ) ≤ 1.31 * (k : ℝ) ^ 3 → (∀ v, k ≤ G.degree v) →
      (∀ v, G.degree v ≤ K * k) → ∃ U : Finset V, U.card ≤ 20 ∧ IsCore 3 G U := by
  obtain ⟨k₀, h⟩ := exists_small_core 3 4 2 K 1.31 (by norm_num) le_rfl (by norm_num)
    (by decide) (by norm_num) (by norm_num [Nat.factorial])
  exact ⟨k₀, fun k hk V _ _ G _ h1 h2 h3 h4 => h k hk V G (by exact_mod_cast h1) h2 h3 h4⟩

end HookedCycles
