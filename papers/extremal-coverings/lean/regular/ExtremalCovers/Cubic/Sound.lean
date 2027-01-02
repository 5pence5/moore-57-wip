import ExtremalCovers.Cubic.Checker
import ExtremalCovers.Graph

/-! The checker is sound. -/

open SimpleGraph

namespace ExtremalCovers.Cubic

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- walks of length `d` from `c` to `y` that never turn back; the first step avoids the fibre of `v` -/
def Nb (H : SimpleGraph W) (P : W → V) : ℕ → V → W → W → Prop
  | 0, _, c, y => c = y
  | d + 1, v, c, y => ∃ c', H.Adj c c' ∧ P c' ≠ v ∧ Nb H P d (P c) c' y

/-- an `r`-sheeted covering `P : H → G` of a cubic graph without cycles shorter than `2m-1`,
with walks of length `m` spread evenly over the sheets -/
structure Spread (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) (P : W → V) (m r : ℕ) : Prop where
  hom : ∀ x y, H.Adj x y → G.Adj (P x) (P y)
  lift : ∀ x v, G.Adj (P x) v → ∃ y, P y = v ∧ H.Adj x y
  uniq : ∀ x y y', H.Adj x y → H.Adj x y' → P y = P y' → y = y'
  card : ∀ v, (Finset.univ.filter fun x => P x = v).card = r
  deg : G.IsRegularOfDegree 3
  girth : NoShortCycle G (2 * m - 1)
  ex : ∀ x x1 y y', H.Adj x x1 → Nb H P (m - 1) (P x) x1 y → P y' = P y → y' ≠ y → Nb H P m (P x1) x y'
  un : ∀ x x1 x1' y, H.Adj x x1 → H.Adj x x1' → x1 ≠ x1' → Nb H P (m - 1) (P x) x1 y →
    Nb H P (m - 1) (P x) x1' y → False

variable {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} {P : W → V} {m r : ℕ}

/-- `e` realises the state `s` inside the covering -/
structure Real (H : SimpleGraph W) (P : W → V) (r : ℕ) (s : St) (e : ℕ → ℕ → W) : Prop where
  fib : ∀ a < s.length, ∀ i < r, P (e a i) = P (e a 0)
  inj : ∀ a < s.length, ∀ i < r, ∀ j < r, e a i = e a j → i = j
  injP : ∀ a < s.length, ∀ b < s.length, P (e a 0) = P (e b 0) → a = b
  adj : ∀ a < s.length, ∀ b p, (b, p) ∈ ports s a → ∀ i < r, H.Adj (e a i) (e b (app p i))

lemma adjB_iff {s : St} {a b : ℕ} : adjB s a b = true ↔ ∃ p, (b, p) ∈ ports s a := by
  simp [adjB]

structure Wf (r : ℕ) (s : St) : Prop where
  len : ∀ a < s.length, (ports s a).length ≤ 3
  nd : ∀ a < s.length, ((ports s a).map Prod.fst).Nodup
  lt : ∀ a < s.length, ∀ b p, (b, p) ∈ ports s a → b < s.length
  ne : ∀ a < s.length, ∀ b p, (b, p) ∈ ports s a → b ≠ a
  pm : ∀ a < s.length, ∀ b p, (b, p) ∈ ports s a → p ∈ perms r
  sy : ∀ a < s.length, ∀ b p, (b, p) ∈ ports s a → adjB s b a = true

lemma wf_of {s : St} (h : wf r s = true) : Wf r s := by
  simp only [wf, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    List.contains_iff_mem, Prod.forall] at h
  exact ⟨fun a ha => (h a ha).1.1, fun a ha => (h a ha).1.2, fun a ha b p hp => ((h a ha).2 b p hp).1.1.1,
    fun a ha b p hp => ((h a ha).2 b p hp).1.1.2, fun a ha b p hp => ((h a ha).2 b p hp).1.2,
    fun a ha b p hp => ((h a ha).2 b p hp).2⟩

lemma perms_spec (hr : r = 2 ∨ r = 3) {p : List ℕ} (hp : p ∈ perms r) :
    p.length = r ∧ (∀ i < r, app p i < r) ∧ (∀ i < r, ∀ j < r, app p i = app p j → i = j) ∧
      (∀ i < r, app (invp p) i < r ∧ app p (app (invp p) i) = i) := by
  rcases hr with rfl | rfl
  · simp only [perms, if_true, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · simp only [perms, show ¬ (3 = 2) by norm_num, if_false, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma mem_perms (hr : r = 2 ∨ r = 3) (f : ℕ → ℕ) (h1 : ∀ i < r, f i < r)
    (h2 : ∀ i < r, ∀ j < r, f i = f j → i = j) : ∃ p ∈ perms r, ∀ i < r, app p i = f i := by
  rcases hr with rfl | rfl
  · have a0 := h1 0 (by norm_num); have a1 := h1 1 (by norm_num)
    have b := h2 0 (by norm_num) 1 (by norm_num)
    generalize hx : f 0 = x at *
    generalize hy : f 1 = y at *
    interval_cases x <;> interval_cases y <;> first | (exfalso; revert b; decide) | skip
    · exact ⟨[0, 1], by decide, fun i hi => by interval_cases i <;> simp [app, hx, hy]⟩
    · exact ⟨[1, 0], by decide, fun i hi => by interval_cases i <;> simp [app, hx, hy]⟩
  · have a0 := h1 0 (by norm_num); have a1 := h1 1 (by norm_num); have a2 := h1 2 (by norm_num)
    have b := h2 0 (by norm_num) 1 (by norm_num)
    have c := h2 0 (by norm_num) 2 (by norm_num)
    have d := h2 1 (by norm_num) 2 (by norm_num)
    generalize hx : f 0 = x at *
    generalize hy : f 1 = y at *
    generalize hz : f 2 = z at *
    refine ⟨[x, y, z], ?_, fun i hi => by interval_cases i <;> simp [app, hx, hy, hz]⟩
    interval_cases x <;> interval_cases y <;> interval_cases z <;>
      first | decide | (exfalso; revert b; decide) | (exfalso; revert c; decide) | (exfalso; revert d; decide)

/-- each vertex of a known fibre is a known sheet -/
lemma sheet (hS : Spread G H P m r) {s : St} {e : ℕ → ℕ → W} (hR : Real H P r s e) {a : ℕ} (ha : a < s.length)
    {w : W} (hw : P w = P (e a 0)) : ∃ i < r, w = e a i := by
  have h1 : (Finset.range r).image (e a) ⊆ Finset.univ.filter fun x => P x = P (e a 0) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    simp [hR.fib a ha i (Finset.mem_range.1 hi)]
  have h2 : ((Finset.range r).image (e a)).card = r := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact hR.inj a ha i (by simpa using hi) j (by simpa using hj) h
  have h3 := Finset.eq_of_subset_of_card_le h1 (by rw [h2, hS.card])
  have h4 : w ∈ (Finset.range r).image (e a) := by rw [h3]; simp [hw]
  obtain ⟨i, hi, h⟩ := Finset.mem_image.1 h4
  exact ⟨i, Finset.mem_range.1 hi, h.symm⟩

lemma adj0 (hS : Spread G H P m r) (hr : 0 < r) {s : St} {e : ℕ → ℕ → W} (hR : Real H P r s e)
    (hw : Wf r s) (hr' : r = 2 ∨ r = 3) {a b : ℕ} (ha : a < s.length) (h : adjB s a b = true) :
    G.Adj (P (e a 0)) (P (e b 0)) := by
  obtain ⟨p, hp⟩ := adjB_iff.1 h
  have h1 := hS.hom _ _ (hR.adj a ha b p hp 0 hr)
  rwa [hR.fib b (hw.lt a ha b p hp) _ ((perms_spec hr' (hw.pm a ha b p hp)).2.1 0 hr)] at h1

/-- a neighbour of a known vertex is known through a port, or the vertex has a free port -/
lemma nbr_cases (hS : Spread G H P m r) (hr' : r = 2 ∨ r = 3) {s : St} {e : ℕ → ℕ → W} (hR : Real H P r s e)
    (hw : Wf r s) {a : ℕ} (ha : a < s.length) {v : V} (hv : G.Adj (P (e a 0)) v) :
    (∃ b p, (b, p) ∈ ports s a ∧ v = P (e b 0)) ∨
      ((∀ b, adjB s a b = true → v ≠ P (e b 0)) ∧ (ports s a).length < 3) := by
  have hr : 0 < r := by omega
  by_cases h : ∃ b p, (b, p) ∈ ports s a ∧ v = P (e b 0)
  · exact Or.inl h
  · right
    push_neg at h
    refine ⟨fun b hb => by obtain ⟨p, hp⟩ := adjB_iff.1 hb; exact h b p hp, ?_⟩
    by_contra h3
    have h3 : (ports s a).length = 3 := le_antisymm (hw.len a ha) (by omega)
    set T := ((ports s a).map Prod.fst).toFinset.image fun b => P (e b 0) with hT
    have c1 : T.card = 3 := by
      rw [hT, Finset.card_image_of_injOn, List.toFinset_card_of_nodup (hw.nd a ha), List.length_map, h3]
      intro b hb b' hb' hbb
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, Prod.exists, exists_and_right, exists_eq_right] at hb hb'
      obtain ⟨p, hp⟩ := hb; obtain ⟨p', hp'⟩ := hb'
      exact hR.injP _ (hw.lt a ha _ _ hp) _ (hw.lt a ha _ _ hp') hbb
    have c2 : insert v T ⊆ G.neighborFinset (P (e a 0)) := by
      intro x hx
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hv
      · simp only [hT, Finset.mem_image, List.mem_toFinset, List.mem_map, Prod.exists, exists_and_right, exists_eq_right] at hx
        obtain ⟨b, ⟨p, hp⟩, rfl⟩ := hx
        exact adj0 hS hr hR hw hr' ha (adjB_iff.2 ⟨p, hp⟩)
    have c3 : v ∉ T := by
      intro hx
      simp only [hT, Finset.mem_image, List.mem_toFinset, List.mem_map, Prod.exists, exists_and_right, exists_eq_right] at hx
      obtain ⟨b, ⟨p, hp⟩, hb⟩ := hx
      exact h b p hp hb.symm
    have c4 := Finset.card_le_card c2
    rw [Finset.card_insert_of_notMem c3, c1] at c4
    have := hS.deg (P (e a 0))
    rw [← card_neighborFinset_eq_degree] at this
    omega

lemma ports_addE {s : St} {a b : ℕ} (hab : a ≠ b) (ha : a < s.length) (hb : b < s.length) (p : List ℕ) (c : ℕ) :
    ports (addE s a b p) c = if c = b then ports s b ++ [(a, invp p)] else
      if c = a then ports s a ++ [(b, p)] else ports s c := by
  unfold addE ports
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h1 : c = b
  · subst h1; simp [hb]
  · by_cases h2 : c = a
    · subst h2; simp [h1, Ne.symm h1, ha]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

lemma length_addE (s : St) (a b : ℕ) (p : List ℕ) : (addE s a b p).length = s.length := by simp [addE]
lemma length_addN (r : ℕ) (s : St) (a : ℕ) : (addN r s a).length = s.length + 1 := by simp [addN]

lemma ports_addN {s : St} {a : ℕ} (ha : a < s.length) (c : ℕ) :
    ports (addN r s a) c = if c = s.length then [(a, idp r)] else
      if c = a then ports s a ++ [(s.length, idp r)] else ports s c := by
  unfold addN ports
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : c = s.length
  · subst h1; simp
  · by_cases h2 : c = a
    · subst h2; simp [h1, ha, List.getElem?_append]
    · by_cases h3 : c < s.length
      · simp [h1, h2, h3, List.getElem?_append, Ne.symm h2]
      · have : s.length < c := by omega
        simp [h1, h2, List.getElem?_append, h3, List.getElem?_eq_none (show s.length ≤ c by omega)]
        rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- adding an edge between two known vertices -/
lemma real_addE (hS : Spread G H P m r) (hr : r = 2 ∨ r = 3) {s : St} {e : ℕ → ℕ → W} (hR : Real H P r s e)
    {a y : ℕ} (hay : a ≠ y) (ha : a < s.length) (hy : y < s.length)
    (hv : G.Adj (P (e a 0)) (P (e y 0))) : ∃ p ∈ perms r, Real H P r (addE s a y p) e := by
  have key : ∀ i < r, ∃ j < r, H.Adj (e a i) (e y j) := by
    intro i hi
    rw [← hR.fib a ha i hi] at hv
    obtain ⟨w, hw, hw'⟩ := hS.lift _ _ hv
    obtain ⟨j, hj, rfl⟩ := sheet hS hR hy hw
    exact ⟨j, hj, hw'⟩
  choose! f hf using key
  obtain ⟨p, hp, hpf⟩ := mem_perms hr f (fun i hi => (hf i hi).1) (by
    intro i hi j hj hij
    have h1 := (hf i hi).2; have h2 := (hf j hj).2
    rw [hij] at h1
    exact hR.inj a ha i hi j hj (hS.uniq _ _ _ h1.symm h2.symm (by rw [hR.fib a ha i hi, hR.fib a ha j hj])))
  have sp := perms_spec hr hp
  refine ⟨p, hp, ⟨by simpa [length_addE] using hR.fib, by simpa [length_addE] using hR.inj,
    by simpa [length_addE] using hR.injP, ?_⟩⟩
  intro c hc b q hq i hi
  rw [length_addE] at hc
  rw [ports_addE hay ha hy] at hq
  split_ifs at hq with h1 h2
  · subst h1
    rcases List.mem_append.1 hq with hq | hq
    · exact hR.adj _ hc b q hq i hi
    · simp only [List.mem_singleton, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      obtain ⟨s1, s2⟩ := sp.2.2.2 i hi
      have := (hf _ s1).2
      rw [← hpf _ s1, s2] at this
      exact this.symm
  · subst h2
    rcases List.mem_append.1 hq with hq | hq
    · exact hR.adj _ hc b q hq i hi
    · simp only [List.mem_singleton, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      rw [hpf i hi]; exact (hf i hi).2
  · exact hR.adj _ hc b q hq i hi

lemma app_idp {i : ℕ} (hi : i < r) : app (idp r) i = i := by simp [app, idp, hi]

/-- adding a new vertex -/
lemma real_addN (hS : Spread G H P m r) (hr : 0 < r) {s : St} {e : ℕ → ℕ → W} (hR : Real H P r s e) (hw : Wf r s)
    {a : ℕ} (ha : a < s.length) {v : V} (hv : G.Adj (P (e a 0)) v) (hn : ∀ b < s.length, v ≠ P (e b 0)) :
    ∃ e', Real H P r (addN r s a) e' ∧ (∀ b < s.length, e' b = e b) ∧
      ∀ i < r, H.Adj (e a i) (e' s.length i) ∧ P (e' s.length i) = v := by
  have key : ∀ i < r, ∃ w, P w = v ∧ H.Adj (e a i) w := by
    intro i hi
    rw [← hR.fib a ha i hi] at hv
    exact hS.lift _ _ hv
  haveI : Nonempty W := ⟨e a 0⟩
  choose! f hf using key
  set e' := Function.update e s.length f with he'
  have e1 : e' s.length = f := by simp [he']
  have e2 : ∀ b < s.length, e' b = e b := fun b hb => by simp [he', hb.ne]
  refine ⟨e', ⟨?_, ?_, ?_, ?_⟩, e2, fun i hi => by rw [e1]; exact ⟨(hf i hi).2, (hf i hi).1⟩⟩
  · intro c hc i hi
    rw [length_addN] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | rfl
    · rw [e2 c h]; exact hR.fib c h i hi
    · rw [e1, (hf i hi).1, (hf 0 hr).1]
  · intro c hc i hi j hj hij
    rw [length_addN] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | rfl
    · rw [e2 c h] at hij; exact hR.inj c h i hi j hj hij
    · rw [e1] at hij
      have h1 := (hf i hi).2; have h2 := (hf j hj).2
      rw [hij] at h1
      exact hR.inj a ha i hi j hj (hS.uniq _ _ _ h1.symm h2.symm (by rw [hR.fib a ha i hi, hR.fib a ha j hj]))
  · intro c hc d hd hcd
    rw [length_addN] at hc hd
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h' | rfl
    · rw [e2 c h, e2 d h'] at hcd; exact hR.injP c h d h' hcd
    · rw [e2 c h, e1, (hf 0 hr).1] at hcd; exact absurd hcd.symm (hn c h)
    · rw [e2 d h', e1, (hf 0 hr).1] at hcd; exact absurd hcd (hn d h')
    · rfl
  · intro c hc b q hq i hi
    rw [length_addN] at hc
    rw [ports_addN ha] at hq
    split_ifs at hq with h1 h2
    · subst h1
      simp only [List.mem_singleton, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      rw [e1, e2 _ ha, app_idp hi]; exact (hf i hi).2.symm
    · subst h2
      rcases List.mem_append.1 hq with hq | hq
      · rw [e2 _ ha, e2 b (hw.lt _ ha b q hq)]; exact hR.adj _ ha b q hq i hi
      · simp only [List.mem_singleton, Prod.mk.injEq] at hq
        obtain ⟨rfl, rfl⟩ := hq
        rw [e1, e2 _ ha, app_idp hi]; exact (hf i hi).2
    · have hc' : c < s.length := by omega
      rw [e2 c hc', e2 b (hw.lt c hc' b q hq)]; exact hR.adj c hc' b q hq i hi

/-- a chain of distinct known vertices is a path -/
lemma chain_path (hS : Spread G H P m r) (hr' : r = 2 ∨ r = 3) {s : St} {e : ℕ → ℕ → W} (hR : Real H P r s e)
    (hw : Wf r s) : ∀ (l : List ℕ) (a z : ℕ), chain s a l = true → (∀ x ∈ a :: l, x < s.length) → (a :: l).Nodup →
      l.getLastD a = z →
      ∃ p : G.Walk (P (e a 0)) (P (e z 0)), p.IsPath ∧ p.length = l.length ∧
        p.support = (a :: l).map fun x => P (e x 0) := by
  intro l
  induction l with
  | nil => intro a z _ _ _ h; obtain rfl : a = z := h; exact ⟨Walk.nil, by simp, rfl, rfl⟩
  | cons b l ih =>
    intro a z hc hlt hnd hz
    simp only [chain, Bool.and_eq_true] at hc
    rw [List.getLastD_cons] at hz
    obtain ⟨p, hp, hl, hs⟩ := ih b z hc.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) (List.nodup_cons.1 hnd).2 hz
    have hadj := adj0 hS (by omega) hR hw hr' (hlt a (by simp)) hc.1
    refine ⟨Walk.cons hadj p, ?_, by simp [hl], by simp [hs]⟩
    rw [Walk.cons_isPath_iff]
    refine ⟨hp, ?_⟩
    rw [hs, List.mem_map]
    rintro ⟨x, hx, hxa⟩
    have := hR.injP x (hlt x (List.mem_cons_of_mem _ hx)) a (hlt a (by simp)) hxa
    subst this
    exact (List.nodup_cons.1 hnd).1 hx

lemma near_false (hS : Spread G H P m r) (hr' : r = 2 ∨ r = 3) {s : St} {e : ℕ → ℕ → W} (hR : Real H P r s e)
    (hw : Wf r s) {a y : ℕ} {p : List ℕ} (h : nearB m s a y p = true) (hadj : G.Adj (P (e a 0)) (P (e y 0))) :
    False := by
  cases p with
  | nil => simp [nearB] at h
  | cons x l =>
    simp only [nearB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    rw [List.getLastD_cons] at h4
    obtain ⟨p, hp, hl, -⟩ := chain_path hS hr' hR hw l x y h1 h3 h2 h4
    have := paths_eq hS.girth p hadj.toWalk hp (by simp [hadj.ne]) (by
      simp only [Walk.length_cons, Walk.length_nil]; omega)
    have := congrArg Walk.length this
    simp only [Walk.length_cons, Walk.length_nil] at this
    omega

lemma port_of_find {s : St} {a b : ℕ} {t : ℕ × List ℕ}
    (h : (ports s a).find? (fun e => e.1 == b) = some t) : (b, t.2) ∈ ports s a := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [beq_iff_eq] at h2
  rw [← h2]; exact h1

lemma follow_nb (hr : r = 2 ∨ r = 3) {s : St} {e : ℕ → ℕ → W} (hR : Real H P r s e)
    (hw : Wf r s) : ∀ (l : List ℕ) (pr a h : ℕ) (t : ℕ × ℕ), pr < s.length → a < s.length → h < r →
      follow s pr a h l = some t → t.1 < s.length ∧ t.2 < r ∧ Nb H P l.length (P (e pr 0)) (e a h) (e t.1 t.2) := by
  intro l
  induction l with
  | nil => intro pr a h t _ ha hh hf; simp only [follow, Option.some.injEq] at hf; subst hf; exact ⟨ha, hh, rfl⟩
  | cons b l ih =>
    intro pr a h t hp ha hh hf
    simp only [follow] at hf
    split_ifs at hf with h1
    split at hf
    · simp at hf
    · rename_i u hu
      have hm := port_of_find hu
      have hb := hw.lt a ha _ _ hm
      have hk := (perms_spec hr (hw.pm a ha _ _ hm)).2.1 h hh
      obtain ⟨t1, t2, t3⟩ := ih a b _ t ha hb hk hf
      refine ⟨t1, t2, e b (app u.2 h), hR.adj a ha _ _ hm h hh, ?_, ?_⟩
      · rw [hR.fib b hb _ hk]; intro h2; exact h1 (hR.injP _ hb _ hp h2)
      · rw [hR.fib a ha h hh]; exact t3

lemma follow_first (hr : r = 2 ∨ r = 3) {s : St} {e : ℕ → ℕ → W} (hR : Real H P r s e)
    (hw : Wf r s) {l : List ℕ} {x b h : ℕ} {t : ℕ × ℕ} (hx : x < s.length) (hh : h < r)
    (hf : follow s s.length x h (b :: l) = some t) : b < s.length ∧ t.1 < s.length ∧ t.2 < r ∧
      ∃ k < r, H.Adj (e x h) (e b k) ∧ Nb H P l.length (P (e x 0)) (e b k) (e t.1 t.2) := by
  simp only [follow] at hf
  split_ifs at hf with h1
  split at hf
  · simp at hf
  · rename_i u hu
    have hm := port_of_find hu
    have hb := hw.lt x hx _ _ hm
    have hk := (perms_spec hr (hw.pm x hx _ _ hm)).2.1 h hh
    obtain ⟨t1, t2, t3⟩ := follow_nb hr hR hw l x b _ t hx hb hk hf
    exact ⟨hb, t1, t2, _, hk, hR.adj x hx _ _ hm h hh, t3⟩

lemma two_false (hS : Spread G H P m r) (hr : r = 2 ∨ r = 3) {s : St} {e : ℕ → ℕ → W} (hR : Real H P r s e)
    (hw : Wf r s) {h : ℕ} {p q : List ℕ} (hc : twoB m r s h p q = true) : False := by
  unfold twoB at hc
  split at hc
  · rename_i x a l x' b l'
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨rfl, hab⟩, hx⟩, hh⟩, l1⟩, l2⟩, hc⟩ := hc
    split at hc
    · rename_i t t' ht ht'
      obtain rfl : t = t' := by simpa using hc
      obtain ⟨a1, -, -, k, hk, a2, a3⟩ := follow_first hr hR hw hx hh ht
      obtain ⟨b1, -, -, k', hk', b2, b3⟩ := follow_first hr hR hw hx hh ht'
      have e1 : l.length = m - 1 := by omega
      have e2 : l'.length = m - 1 := by omega
      rw [e1, ← hR.fib x hx h hh] at a3
      rw [e2, ← hR.fib x hx h hh] at b3
      refine hS.un _ _ _ _ a2 b2 (fun h3 => hab ?_) a3 b3
      have := congrArg P h3
      rw [hR.fib a a1 k hk, hR.fib b b1 k' hk'] at this
      exact hR.injP _ a1 _ b1 this
    · simp at hc
  · simp at hc

lemma go_real (hr : r = 2 ∨ r = 3) {k s : St} {e : ℕ → ℕ → W} (hR : Real H P r s e)
    {σ : List ℕ} {g : List (List ℕ)} (hc : goB r k s σ g = true) : ∃ e', Real H P r k e' := by
  simp only [goB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.contains_iff_mem, List.any_eq_true, Prod.exists, Prod.forall] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  have lt : ∀ a < k.length, app σ a < s.length := by
    intro a ha
    rw [← h1] at ha
    have : app σ a = σ[a] := by simp [app, ha]
    rw [this]; exact h3 _ (List.getElem_mem ha)
  have pg := fun a ha => perms_spec hr (h4 a ha).1
  refine ⟨fun a i => e (app σ a) (app (g.getD a []) i), ?_, ?_, ?_, ?_⟩
  · intro a ha i hi
    show P (e _ _) = P (e _ _)
    rw [hR.fib _ (lt a ha) _ ((pg a ha).2.1 i hi), hR.fib _ (lt a ha) _ ((pg a ha).2.1 0 (by omega))]
  · intro a ha i hi j hj hij
    exact (pg a ha).2.2.1 i hi j hj (hR.inj _ (lt a ha) _ ((pg a ha).2.1 i hi) _ ((pg a ha).2.1 j hj) hij)
  · intro a ha b hb hab
    change P (e _ _) = P (e _ _) at hab
    rw [hR.fib _ (lt a ha) _ ((pg a ha).2.1 0 (by omega)), hR.fib _ (lt b hb) _ ((pg b hb).2.1 0 (by omega))] at hab
    have := hR.injP _ (lt a ha) _ (lt b hb) hab
    rw [← h1] at ha hb
    simp only [app, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
      Option.getD_some] at this
    exact (List.Nodup.getElem_inj_iff h2).1 this
  · intro a ha b p hp i hi
    obtain ⟨b', q, hq, rfl, h5⟩ := (h4 a ha).2 b p hp
    have := hR.adj _ (lt a ha) _ _ hq _ ((pg a ha).2.1 i hi)
    rwa [h5 i hi] at this

lemma zipAll_mem {α β : Type} {f : α → β → Bool} : ∀ {l : List α} {l' : List β}, zipAll f l l' = true →
    ∀ x ∈ l, ∃ y, f x y = true
  | [], _, _, x, hx => by simp at hx
  | a :: l, [], h, x, hx => by simp [zipAll] at h
  | a :: l, b :: l', h, x, hx => by
    simp only [zipAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, h.1⟩
    · exact zipAll_mem h.2 x hx

/-- an unknown neighbour among the known vertices is in the list of candidates -/
lemma mem_olds (hS : Spread G H P m r) (hr : r = 2 ∨ r = 3) {s : St} {e : ℕ → ℕ → W} (hR : Real H P r s e)
    (hw : Wf r s) {a y : ℕ} (ha : a < s.length) (hy : y < s.length) (hadj : G.Adj (P (e a 0)) (P (e y 0)))
    (hn : ∀ b, adjB s a b = true → P (e y 0) ≠ P (e b 0)) : y ∈ olds s a := by
  have h1 : adjB s a y = false := by
    by_contra h; exact hn y (by simpa using h) rfl
  simp only [olds, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    Bool.not_eq_true']
  refine ⟨hy, ⟨?_, ?_⟩, h1⟩
  · rintro rfl; exact hadj.ne rfl
  · rcases nbr_cases hS hr hR hw hy hadj.symm with ⟨b, p, hp, h2⟩ | h
    · have := hR.injP _ ha _ (hw.lt y hy _ _ hp) h2
      subst this
      rw [hw.sy y hy _ _ hp] at h1; simp at h1
    · exact h.2

/-- a pending walk -/
def Pend (H : SimpleGraph W) (P : W → V) (r : ℕ) (s : St) (e : ℕ → ℕ → W) (d pr a sh z j : ℕ) : Prop :=
  (d = 0 ∧ a = z ∧ sh = j) ∨ (pr < s.length ∧ a < s.length ∧ z < s.length ∧ sh < r ∧ j < r ∧
    Nb H P d (P (e pr 0)) (e a sh) (e z j))

theorem chk_sound (hS : Spread G H P m r) (hr : r = 2 ∨ r = 3) (hm : 1 ≤ m) {Goal : Prop} {K : List St} {F : St → Bool}
    (hK : ∀ t ∈ K, ∀ e, Real H P r t e → Goal)
    (hF : ∀ s e, F s = true → Wf r s → Real H P r s e → Goal) :
    ∀ (f : ℕ) (s : St) (d pr a sh z j : ℕ) (c : Cert) (e : ℕ → ℕ → W), Real H P r s e →
      Pend H P r s e d pr a sh z j → chk m r K F f s d pr a sh z j c = true → Goal := by
  have r0 : 0 < r := by omega
  intro f
  induction f with
  | zero => intro s d pr a sh z j c e _ _ h; simp [chk] at h
  | succ f ih =>
    intro s d pr a sh z j c e hR hp h
    cases c with
    | stop =>
      simp only [chk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
      obtain ⟨rfl, h⟩ := h
      exfalso
      rcases hp with ⟨-, h1, h2⟩ | ⟨-, ha, hz, hs, hj, hn⟩
      · simp [h1, h2] at h
      · have hn : e a sh = e z j := hn
        have h1 : a = z := hR.injP _ ha _ hz (by rw [← hR.fib a ha sh hs, hn, hR.fib z hz j hj])
        subst h1
        have := hR.inj a ha _ hs _ hj hn
        simp [this] at h
    | near p => simp [chk] at h
    | split l => simp [chk] at h
    | fin k =>
      simp only [chk, Bool.and_eq_true] at h
      exact hF s e h.2 (wf_of h.1) hR
    | two h' p q =>
      simp only [chk, Bool.and_eq_true] at h
      exact (two_false hS hr hR (wf_of h.1) h.2).elim
    | go k σ g =>
      simp only [chk] at h
      split at h
      · rename_i t ht
        obtain ⟨e', he'⟩ := go_real hr hR h
        exact hK t (List.mem_of_getElem? ht) e' he'
      · simp at h
    | walk p j' c' =>
      simp only [chk] at h
      split at h
      · rename_i x b l
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨hw, hl⟩, hx⟩, hj'⟩, h⟩ := h
        have hw := wf_of hw
        split at h
        · rename_i t ht
          simp only [Bool.and_eq_true, bne_iff_ne] at h
          obtain ⟨b1, t1, t2, k, hk, a2, a3⟩ := follow_first hr hR hw hx r0 ht
          refine ih s m b x 0 t.1 j' c' e hR (Or.inr ⟨b1, hx, t1, r0, hj', ?_⟩) h.2
          rw [show l.length = m - 1 by omega] at a3
          have := hS.ex _ _ _ (e t.1 j') a2 a3 (by rw [hR.fib _ t1 _ hj', hR.fib _ t1 _ t2])
            (fun h3 => h.1 (hR.inj _ t1 _ hj' _ t2 h3).symm)
          rwa [hR.fib b b1 k hk] at this
        · simp at h
      · simp at h
    | step A B C =>
      simp only [chk, Bool.and_eq_true, bne_iff_ne] at h
      obtain ⟨⟨⟨hd, hw⟩, hA⟩, hB⟩ := h
      have hw := wf_of hw
      rcases hp with ⟨h1, -⟩ | ⟨hpr, ha, hz, hs, hj, hn⟩
      · exact absurd h1 hd
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hA hB
      obtain ⟨c', hc1, hc2, hc3⟩ := hn
      have hadj : G.Adj (P (e a 0)) (P c') := by rw [← hR.fib a ha sh hs]; exact hS.hom _ _ hc1
      rw [hR.fib a ha sh hs] at hc3
      rcases nbr_cases hS hr hR hw ha hadj with ⟨b, p, hp, hb⟩ | ⟨hfr, hlen⟩
      · have b1 := hw.lt a ha _ _ hp
        have k1 := (perms_spec hr (hw.pm a ha _ _ hp)).2.1 sh hs
        have hc : c' = e b (app p sh) := hS.uniq _ _ _ hc1 (hR.adj a ha _ _ hp sh hs) (by rw [hb, hR.fib b b1 _ k1])
        have hbp : b ≠ pr := by rintro rfl; exact hc2 hb
        obtain ⟨c'', hc''⟩ := zipAll_mem hA (b, p) (by simp [hp, hbp])
        rw [hc] at hc3
        exact ih s d a b _ z j c'' e hR (Or.inr ⟨ha, b1, hz, k1, hj, hc3⟩) hc''
      · have hlen' : ((ports s a).length == 3) = false := by simp; omega
        rw [hlen', Bool.false_or, Bool.and_eq_true] at hB
        obtain ⟨hB, hC⟩ := hB
        by_cases hy : ∃ y < s.length, P c' = P (e y 0)
        · obtain ⟨y, hy, hyc⟩ := hy
          rw [hyc] at hadj
          obtain ⟨cb, hcb⟩ := zipAll_mem hB y (mem_olds hS hr hR hw ha hy hadj (by rwa [hyc] at hfr))
          split at hcb
          · exact (near_false hS hr hR hw hcb hadj).elim
          · obtain ⟨p, hpp, hR'⟩ := real_addE hS hr hR (by rintro rfl; exact hadj.ne rfl) ha hy hadj
            obtain ⟨c'', hc''⟩ := zipAll_mem hcb p hpp
            have k1 := (perms_spec hr hpp).2.1 sh hs
            have hay : a ≠ y := by rintro rfl; exact hadj.ne rfl
            have hc : c' = e y (app p sh) := by
              refine hS.uniq _ _ _ hc1 (hR'.adj a (by rwa [length_addE]) y p ?_ sh hs) (by rw [hyc, hR.fib y hy _ k1])
              rw [ports_addE hay ha hy, if_neg hay, if_pos rfl]; simp
            rw [hc] at hc3
            exact ih _ d a y _ z j c'' e hR' (Or.inr (by rw [length_addE]; exact ⟨ha, hy, hz, k1, hj, hc3⟩)) hc''
          · simp at hcb
        · push_neg at hy
          obtain ⟨e', hR', h1, h2⟩ := real_addN hS r0 hR hw ha hadj hy
          have hc : c' = e' s.length sh := hS.uniq _ _ _ hc1 (h2 sh hs).1 (h2 sh hs).2.symm
          refine ih _ d a s.length sh z j C e' hR' (Or.inr ?_) hC
          rw [length_addN, h1 a ha, h1 z hz, ← hc]
          exact ⟨by omega, by omega, by omega, hs, hj, hc3⟩
    | grow a' B C =>
      simp only [chk, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hw, ha⟩, h3⟩, hB⟩, hC⟩ := h
      have hw := wf_of hw
      obtain ⟨v, hv, hfr⟩ : ∃ v, G.Adj (P (e a' 0)) v ∧ ∀ b, adjB s a' b = true → v ≠ P (e b 0) := by
        by_contra hcon
        push_neg at hcon
        have h4 : G.neighborFinset (P (e a' 0)) ⊆ ((ports s a').map fun q => P (e q.1 0)).toFinset := by
          intro v hv
          rw [mem_neighborFinset] at hv
          obtain ⟨b, hb, rfl⟩ := hcon v hv
          obtain ⟨p, hp⟩ := adjB_iff.1 hb
          simp only [List.mem_toFinset, List.mem_map, Prod.exists]
          exact ⟨b, p, hp, rfl⟩
        have h5 := (Finset.card_le_card h4).trans (List.toFinset_card_le _)
        rw [List.length_map, card_neighborFinset_eq_degree, hS.deg] at h5
        have := hw.len a' ha
        omega
      by_cases hy : ∃ y < s.length, v = P (e y 0)
      · obtain ⟨y, hy, rfl⟩ := hy
        obtain ⟨cb, hcb⟩ := zipAll_mem hB y (mem_olds hS hr hR hw ha hy hv hfr)
        split at hcb
        · exact (near_false hS hr hR hw hcb hv).elim
        · simp at hcb
      · push_neg at hy
        obtain ⟨e', hR', -, -⟩ := real_addN hS r0 hR hw ha hv hy
        exact ih _ 0 0 0 0 0 0 C e' hR' (Or.inl ⟨rfl, rfl, rfl⟩) hC

theorem chkAll_sound (hS : Spread G H P m r) (hr : r = 2 ∨ r = 3) (hm : 1 ≤ m) {Goal : Prop} {F : St → Bool}
    (hF : ∀ s e, F s = true → Wf r s → Real H P r s e → Goal) :
    ∀ (L : List (St × Cert)) (K : List St), (∀ t ∈ K, ∀ e, Real H P r t e → Goal) → chkAll m r F K L = true →
      ∀ t ∈ L, ∀ e, Real H P r t.1 e → Goal := by
  intro L
  induction L with
  | nil => intro K _ _ t ht; simp at ht
  | cons x L ih =>
    obtain ⟨s, c⟩ := x
    intro K hK h
    simp only [chkAll, Bool.and_eq_true] at h
    have h1 : ∀ e, Real H P r s e → Goal := fun e he =>
      chk_sound hS hr hm hK hF 60 s 0 0 0 0 0 0 c e he (Or.inl ⟨rfl, rfl, rfl⟩) h.1
    have h2 := ih (K ++ [s]) (by
      intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact hK t ht
      · rw [List.mem_singleton.1 ht]; exact h1) h.2
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h1
    · exact h2 t ht

/-- one vertex and its fibre realise the starting state -/
lemma real_start (hS : Spread G H P m r) (r0 : 0 < r) (v : V) : ∃ e, Real H P r [[]] e := by
  classical
  have h := hS.card v
  · let eq := (Finset.univ.filter fun x => P x = v).equivFinOfCardEq h
    refine ⟨fun _ i => if hi : i < r then (eq.symm ⟨i, hi⟩).1 else (eq.symm ⟨0, r0⟩).1, ?_, ?_, ?_, ?_⟩
    · intro a _ i hi
      have h1 := (Finset.mem_filter.1 (eq.symm ⟨i, hi⟩).2).2
      have h2 := (Finset.mem_filter.1 (eq.symm ⟨0, r0⟩).2).2
      simp only [hi, r0, dif_pos]; rw [h1, h2]
    · intro a _ i hi j hj hij
      simp only [hi, hj, dif_pos] at hij
      have := eq.symm.injective (Subtype.ext hij)
      simpa using this
    · intro a ha b hb _; simp at ha hb; omega
    · intro a ha b p hp; simp at ha; subst ha; simp [ports] at hp

end ExtremalCovers.Cubic
