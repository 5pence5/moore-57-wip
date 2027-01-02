import Digraph.Game

/-! Three games with everything spelled out. -/

namespace Chase
open Finset

/-- A strongly connected directed graph: a walk along arcs leads from any vertex to any other. -/
def StronglyConnected {V : Type} (D : V → V → Prop) : Prop := ∀ a b, Relation.ReflTransGen D a b

section
variable {V : Type} {M : V → V → Prop}

lemma Steps.single {a b : V} (h : M a b) : Steps M 1 a b := ⟨b, h, rfl⟩

lemma steps_of_rtg {a b : V} (h : Relation.ReflTransGen M a b) : ∃ e, Steps M e a b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ h ih => obtain ⟨e, he⟩ := ih; exact ⟨e + 1, he.add e (Steps.single h)⟩

/-- A common length for all pairs. -/
lemma common_length [Finite V] {p : ℕ} (hp : 0 < p) (Q : V → V → Prop)
    (h : ∀ a b, Q a b → ∃ e, ∀ m, Steps M (p * (e + m)) a b) :
    ∃ d, 0 < d ∧ p ∣ d ∧ ∀ a b, Q a b → Steps M d a b := by
  have := Fintype.ofFinite V
  classical
  choose! e he using h
  refine ⟨p * (univ.sup (fun q : V × V => e q.1 q.2) + 1), by positivity, dvd_mul_right _ _,
    fun a b hab => ?_⟩
  have h1 : e a b ≤ univ.sup fun q : V × V => e q.1 q.2 :=
    le_sup (f := fun q : V × V => e q.1 q.2) (mem_univ (a, b))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (h1.trans (Nat.le_succ _))
  rw [Nat.succ_eq_add_one] at hm
  rw [hm]; exact he a b hab m

/-- One class: no periodicity. -/
lemma copsWin_one [Fintype V] [Nonempty V] (h : ∀ a b, ∃ e, ∀ m, Steps M (e + m) a b)
    {I : Type} [Fintype I] (hI : √(Fintype.card V) * Real.log (Fintype.card V) +
      544 * (1 + Real.log (Fintype.card V)) ^ 2 + 1 ≤ Fintype.card I) : CopsWin M I := by
  obtain ⟨d, hd, hpd, hr⟩ := common_length (M := M) one_pos (fun _ _ => True)
    (fun a b _ => by simpa using h a b)
  refine copsWin_periodic (p := 1) (col := fun _ => 0) (fun _ _ _ => Subsingleton.elim _ _) hd hpd
    (fun a b _ => hr a b trivial) ?_
  have : ∀ i : ZMod 1, Nat.card {v : V // (0 : ZMod 1) = i} = Fintype.card V := fun i => by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)
  simp only [this, sum_const, card_univ, ZMod.card, one_smul]
  exact hI
end

/-- **One-way streets.** On every strongly connected directed graph with `n` vertices, where cops
and robber follow the arcs and may stay put, `√n ln n + 544 (1 + ln n)² + 1` cops win. -/
theorem digraph_copsWin {V : Type} [Fintype V] [Nonempty V] (D : V → V → Prop)
    (hD : StronglyConnected D) {I : Type} [Fintype I]
    (hI : √(Fintype.card V) * Real.log (Fintype.card V) +
      544 * (1 + Real.log (Fintype.card V)) ^ 2 + 1 ≤ Fintype.card I) :
    CopsWin (fun a b => a = b ∨ D a b) I := by
  refine copsWin_one (fun a b => ?_) hI
  obtain ⟨e, he⟩ := steps_of_rtg (M := fun a b => a = b ∨ D a b) (a := a) (b := b)
    (by
      have h := hD a b
      induction h with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail (Or.inr h))
  refine ⟨e, fun m => he.add e ?_⟩
  induction m with
  | zero => rfl
  | succ m ih => exact ⟨b, Or.inl rfl, ih⟩

section Graph
variable {V : Type} (G : SimpleGraph V)

lemma steps_of_walk {a b : V} (w : G.Walk a b) : Steps G.Adj w.length a b := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact ⟨_, h, ih⟩

variable {G}

lemma steps_back {a b : V} (h : G.Adj b a) : ∀ m, Steps G.Adj (2 * m) b b
  | 0 => rfl
  | m + 1 => ⟨a, h, b, h.symm, steps_back h m⟩

lemma exists_nbr [Nontrivial V] (hG : G.Connected) (b : V) : ∃ a, G.Adj b a := by
  exact hG.preconnected.exists_adj_of_nontrivial b

/-- **Nobody may stay put, graph not bipartite.** -/
theorem active_copsWin [Fintype V] (hG : G.Connected) (hb : ¬ G.IsBipartite) {I : Type} [Fintype I]
    (hI : √(Fintype.card V) * Real.log (Fintype.card V) +
      544 * (1 + Real.log (Fintype.card V)) ^ 2 + 1 ≤ Fintype.card I) : CopsWin G.Adj I := by
  have := hG.nonempty
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length] at hb
  push Not at hb
  obtain ⟨u, q, hq⟩ := hb
  have : Nontrivial V := by
    cases q with
    | nil => simp at hq
    | cons h _ => exact ⟨⟨_, _, h.ne⟩⟩
  refine copsWin_one (fun a b => ?_) hI
  obtain ⟨a', ha'⟩ := exists_nbr hG b
  obtain ⟨r⟩ := hG.preconnected a u
  obtain ⟨r'⟩ := hG.preconnected u b
  refine ⟨r.length + q.length + r'.length, fun m => ?_⟩
  have h0 : Steps G.Adj (r.length + r'.length) a b := (steps_of_walk G r).add _ (steps_of_walk G r')
  have h1 : Steps G.Adj (r.length + (q.length + r'.length)) a b :=
    (steps_of_walk G r).add _ ((steps_of_walk G q).add _ (steps_of_walk G r'))
  obtain ⟨k, hk⟩ := hq
  rcases Nat.even_or_odd' m with ⟨l, rfl | rfl⟩
  · rw [add_assoc r.length]; exact h1.add _ (steps_back ha' l)
  · rw [show r.length + q.length + r'.length + (2 * l + 1) =
      (r.length + r'.length) + 2 * (k + l + 1) by omega]
    exact h0.add _ (steps_back ha' _)

/-- **Nobody may stay put, graph bipartite.** -/
theorem active_bipartite_copsWin [Fintype V] [Nontrivial V] (hG : G.Connected)
    (C : G.Coloring (ZMod 2)) {I : Type} [Fintype I]
    (hI : √2 * √(Fintype.card V) * Real.log (Fintype.card V) +
      1088 * (1 + Real.log (Fintype.card V)) ^ 2 + 2 ≤ Fintype.card I) : CopsWin G.Adj I := by
  have hstep : ∀ a b, G.Adj a b → C b = C a + 1 := fun a b h => by
    have := C.valid h
    generalize C a = x at *; generalize C b = y at *
    revert x y; decide
  have hwalk : ∀ {a b} (w : G.Walk a b), C b = C a + (w.length : ZMod 2) := fun w => by
    induction w with
    | nil => simp
    | cons h _ ih => rw [ih, hstep _ _ h, SimpleGraph.Walk.length_cons]; push_cast; ring
  obtain ⟨d, hd, hpd, hr⟩ := common_length (M := G.Adj) two_pos (fun a b => C a = C b)
    (fun a b hab => by
      obtain ⟨w⟩ := hG.preconnected a b
      obtain ⟨a', ha'⟩ := exists_nbr hG b
      have h2 : ((w.length : ℕ) : ZMod 2) = 0 := by
        have := hwalk w; rw [hab] at this; exact (add_eq_left.1 this.symm)
      obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h2
      refine ⟨k, fun m => ?_⟩
      rw [mul_add, ← hk]; exact (steps_of_walk G w).add _ (steps_back ha' m))
  refine copsWin_periodic (p := 2) (col := C) hstep hd hpd hr (le_trans ?_ hI)
  have hsum : (Nat.card {v // C v = 0} : ℝ) + Nat.card {v // C v = 1} = Fintype.card V := by
    classical
    have h1 := Fintype.sum_equiv (Equiv.sigmaFiberEquiv C) (fun _ => 1) (fun _ => 1) (fun _ => rfl)
    have h2 : Nat.card (Σ y : ZMod 2, {v // C v = y}) = Nat.card V := Nat.card_congr (Equiv.sigmaFiberEquiv C)
    rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := V)] at h2
    have h3 : ∑ i : ZMod 2, Nat.card {v // C v = i} = Nat.card {v // C v = 0} + Nat.card {v // C v = 1} :=
      Fin.sum_univ_two _
    exact_mod_cast h3.symm.trans h2
  set x : ℝ := (Nat.card {v // C v = 0} : ℝ)
  set y : ℝ := (Nat.card {v // C v = 1} : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hl := Real.log_nonneg hn
  have hlog : ∀ z : ℝ, 0 ≤ z → z ≤ Fintype.card V → √z * Real.log z ≤ √z * Real.log (Fintype.card V) :=
    fun z h0 h1 => by
      rcases h0.eq_or_lt with rfl | h0
      · simp
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 h1) (Real.sqrt_nonneg _)
  have hs : √x + √y ≤ √2 * √(Fintype.card V) := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, sq_nonneg (√x - √y)]
  refine le_of_eq_of_le (Fin.sum_univ_two _) ?_
  have h1 := hlog x hx (by linarith)
  have h2 := hlog y hy (by linarith)
  have h3 := mul_le_mul_of_nonneg_right hs hl
  change √x * Real.log x + _ + 1 + (√y * Real.log y + _ + 1) ≤ _
  nlinarith

end Graph
end Chase
