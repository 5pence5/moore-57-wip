import Groups.Rules

/-! # Cops and robbers on hypergraphs: the bound `O(√(n/k))` fails for large `k`

`p` is a prime. There are `p` kernels of `s` vertices each. A leaf `(i, j, a)` with `i < j` has the two ends `i` and `j` and a
label `a`, everything modulo `p`. Two leaves with a common end `j`, other ends `l ≠ m` and labels `a + a' = l m` form a
hyperedge with the kernel `j`. So all hyperedges have `s + 2` vertices. -/

namespace Chase
open Finset

namespace Hyper
set_option linter.unusedSectionVars false
variable (p s : ℕ)

abbrev Leaf : Type := {t : ZMod p × ZMod p × ZMod p // t.1.val < t.2.1.val}
abbrev Vert : Type := (ZMod p × Fin s) ⊕ Leaf p

variable {p s}

/-- The ends of the leaf `y` are `j` and `l`. -/
def Ends (y : Leaf p) (j l : ZMod p) : Prop := (y.1.1 = j ∧ y.1.2.1 = l) ∨ (y.1.1 = l ∧ y.1.2.1 = j)

def lab (y : Leaf p) : ZMod p := y.1.2.2

variable [hp : Fact p.Prime]

def edge (s : ℕ) (j : ZMod p) (y y' : Leaf p) : Finset (Vert p s) :=
  (univ.image fun x : Fin s => (Sum.inl (j, x) : Vert p s)) ∪ {Sum.inr y, Sum.inr y'}

variable (p s) in
def Hy : Set (Finset (Vert p s)) :=
  {e | ∃ j l m y y', Ends y j l ∧ Ends y' j m ∧ l ≠ m ∧ lab y + lab y' = l * m ∧ e = edge s j y y'}

lemma Ends.symm {y : Leaf p} {j l : ZMod p} (h : Ends y j l) : Ends y l j := Or.symm h

lemma Ends.ne {y : Leaf p} {j l : ZMod p} (h : Ends y j l) : j ≠ l := by
  have := y.2
  rintro rfl
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at this <;> exact lt_irrefl _ this

lemma Ends.other {y : Leaf p} {j l m : ZMod p} (h : Ends y j l) (h' : Ends y j m) : l = m := by
  have := h.ne; have := h'.ne
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all

lemma Ends.mem {y : Leaf p} {j l w m : ZMod p} (h : Ends y j l) (h' : Ends y w m) : w = j ∨ w = l := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all

lemma ends_self (y : Leaf p) : Ends y y.1.1 y.1.2.1 := Or.inl ⟨rfl, rfl⟩

lemma Ends.eq {y z : Leaf p} {j l : ZMod p} (h : Ends y j l) (h' : Ends z j l) (ha : lab y = lab z) : y = z := by
  have h1 := y.2; have h2 := z.2
  apply Subtype.ext
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h' with ⟨c, d⟩ | ⟨c, d⟩
  · exact Prod.ext (a.trans c.symm) (Prod.ext (b.trans d.symm) ha)
  · rw [a, b] at h1; rw [c, d] at h2; omega
  · rw [a, b] at h1; rw [c, d] at h2; omega
  · exact Prod.ext (a.trans c.symm) (Prod.ext (b.trans d.symm) ha)

lemma exists_leaf {j l : ZMod p} (h : j ≠ l) (a : ZMod p) : ∃ y : Leaf p, Ends y j l ∧ lab y = a := by
  have h' : j.val ≠ l.val := fun e => h (ZMod.val_injective p e)
  rcases lt_or_gt_of_ne h' with h1 | h1
  · exact ⟨⟨(j, l, a), h1⟩, Or.inl ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨⟨(l, j, a), h1⟩, Or.inr ⟨rfl, rfl⟩, rfl⟩

@[simp] lemma inl_mem {j w : ZMod p} {x : Fin s} {y y' : Leaf p} :
    (Sum.inl (w, x) : Vert p s) ∈ edge s j y y' ↔ w = j := by
  simp [edge, eq_comm]

@[simp] lemma inr_mem {j : ZMod p} {z y y' : Leaf p} :
    (Sum.inr z : Vert p s) ∈ edge s j y y' ↔ z = y ∨ z = y' := by
  simp [edge]

/-- All hyperedges have `s + 2` vertices. -/
lemma uniform {e : Finset (Vert p s)} (he : e ∈ Hy p s) : #e = s + 2 := by
  obtain ⟨j, l, m, y, y', h1, h2, hlm, -, rfl⟩ := he
  have hne : y ≠ y' := by rintro rfl; exact hlm (h1.other h2)
  rw [edge, card_union_of_disjoint, card_image_of_injective, card_univ, Fintype.card_fin, card_pair]
  · simpa using hne
  · intro a b h; simpa using h
  · rw [disjoint_left]; rintro v hv; obtain ⟨x, -, rfl⟩ := mem_image.1 hv; simp

/-- The cop at `v` touches the kernel `j`. -/
def Touch (v : Vert p s) (j : ZMod p) : Prop := match v with
  | Sum.inl w => w.1 = j
  | Sum.inr z => ∃ m, Ends z j m

/-- Only a cop who touches the kernel `j` can go into it. -/
lemma touch_of_move {v : Vert p s} {j : ZMod p} {x : Fin s} (h : HMove (Hy p s) v (Sum.inl (j, x))) : Touch v j := by
  rcases h with rfl | ⟨e, ⟨i, l, m, y, y', h1, h2, -, -, rfl⟩, hv, hx⟩
  · rfl
  · obtain rfl := inl_mem.1 hx
    rcases v with ⟨w, x'⟩ | z
    · exact inl_mem.1 hv
    · rcases inr_mem.1 hv with rfl | rfl
      exacts [⟨_, h1⟩, ⟨_, h2⟩]

/-- Who is near the leaf `y'` with ends `j` and `l`. -/
lemma near_leaf {v : Vert p s} {y' : Leaf p} {j l : ZMod p} (hy : Ends y' j l) (h : HMove (Hy p s) v (Sum.inr y')) :
    Touch v l ∨ (∃ x, v = Sum.inl (j, x)) ∨
      ∃ z m, v = Sum.inr z ∧ Ends z j m ∧ lab z + lab y' = m * l := by
  rcases h with rfl | ⟨e, ⟨i, l₁, m₁, y₁, y₂, h1, h2, -, ha, rfl⟩, hv, hx⟩
  · exact Or.inl ⟨j, hy.symm⟩
  · have hi : i = j ∨ i = l := by
      rcases inr_mem.1 hx with rfl | rfl
      exacts [hy.mem h1, hy.mem h2]
    rcases v with ⟨w, x'⟩ | z
    · obtain rfl := inl_mem.1 hv
      rcases hi with rfl | rfl
      · exact Or.inr (Or.inl ⟨x', rfl⟩)
      · exact Or.inl rfl
    · rcases hi with rfl | rfl
      · rcases inr_mem.1 hv with rfl | rfl <;> rcases inr_mem.1 hx with rfl | rfl
        · exact Or.inl ⟨i, hy.symm⟩
        · obtain rfl := hy.other h2
          exact Or.inr (Or.inr ⟨z, l₁, rfl, h1, ha⟩)
        · obtain rfl := hy.other h1
          exact Or.inr (Or.inr ⟨z, m₁, rfl, h2, by rw [add_comm, ha, mul_comm]⟩)
        · exact Or.inl ⟨i, hy.symm⟩
      · refine Or.inl ?_
        rcases inr_mem.1 hv with rfl | rfl
        exacts [⟨_, h1⟩, ⟨_, h2⟩]

/-- One cop spoils at most two of the robber's next kernels. -/
lemma spoil (v : Vert p s) {y : Leaf p} {i j : ZMod p} (hy : Ends y j i) (h1 : v ≠ Sum.inr y)
    (h2 : ∀ x, v ≠ Sum.inl (j, x)) : ∃ B : Finset (ZMod p), #B ≤ 2 ∧ ∀ l, l ∉ B → l ≠ j →
      ∀ y', Ends y' j l → lab y + lab y' = i * l → ¬ Touch v l ∧ ¬ HMove (Hy p s) v (Sum.inr y') := by
  classical
  rcases v with ⟨w, x⟩ | z
  · refine ⟨{w}, by simp, fun l hl _ y' hy' _ => ?_⟩
    have ht : ¬ Touch (Sum.inl (w, x) : Vert p s) l := fun h => hl (by simp [show w = l from h])
    refine ⟨ht, fun h => ?_⟩
    rcases near_leaf hy' h with h | ⟨x', h⟩ | ⟨z, m, h, -⟩
    · exact ht h
    · exact h2 x' h
    · simp at h
  · by_cases hj : ∃ m, Ends z j m
    · obtain ⟨m, hm⟩ := hj
      refine ⟨{m, (lab z - lab y) / (m - i)}, card_le_two, fun l hl hlj y' hy' ha => ?_⟩
      simp only [mem_insert, mem_singleton, not_or] at hl
      have ht : ¬ Touch (Sum.inr z : Vert p s) l := fun ⟨q, hq⟩ => by
        rcases hm.mem hq with h | h
        exacts [hlj h, hl.1 h]
      refine ⟨ht, fun h => ?_⟩
      rcases near_leaf hy' h with h | ⟨x', h⟩ | ⟨z', m', h, h3, h4⟩
      · exact ht h
      · exact h2 x' h
      · obtain rfl : z = z' := by simpa using h
        obtain rfl := hm.other h3
        have h5 : l * (m - i) = lab z - lab y := by linear_combination ha - h4
        by_cases hmi : m = i
        · subst hmi
          have : lab z = lab y := by rw [sub_self, mul_zero] at h5; exact (sub_eq_zero.1 h5.symm)
          exact h1 (by rw [hm.eq hy this])
        · exact hl.2 ((eq_div_iff (sub_ne_zero.2 hmi)).2 h5)
    · refine ⟨{z.1.1, z.1.2.1}, card_le_two, fun l hl _ y' hy' _ => ?_⟩
      simp only [mem_insert, mem_singleton, not_or] at hl
      have ht : ¬ Touch (Sum.inr z : Vert p s) l := fun ⟨q, hq⟩ => by
        rcases (ends_self z).mem hq with h | h
        exacts [hl.1 h, hl.2 h]
      refine ⟨ht, fun h => ?_⟩
      rcases near_leaf hy' h with h | ⟨x', h⟩ | ⟨z', m', h, h3, -⟩
      · exact ht h
      · exact h2 x' h
      · obtain rfl : z = z' := by simpa using h
        exact hj ⟨m', h3⟩

/-- The robber is at a leaf, nobody is near him, and nobody touches one of its two kernels. -/
def Safe {I : Type} (c : I → Vert p s) (x : Vert p s) : Prop :=
  ∃ y i j, x = Sum.inr y ∧ Ends y j i ∧ (∀ k, ¬ HMove (Hy p s) (c k) x) ∧ ∀ k, ¬ Touch (c k) j

lemma avoid {I : Type} [Fintype I] (hI : 2 * Fintype.card I + 2 < p) (B : I → Finset (ZMod p)) (hB : ∀ k, #(B k) ≤ 2)
    (i j : ZMod p) : ∃ l, l ≠ i ∧ l ≠ j ∧ ∀ k, l ∉ B k := by
  classical
  have h : #(univ.biUnion B ∪ {i, j}) < #(univ : Finset (ZMod p)) := by
    rw [card_univ, ZMod.card]
    have h1 := card_union_le (univ.biUnion B) {i, j}
    have h2 : #(univ.biUnion B) ≤ Fintype.card I * 2 := by
      simpa using card_biUnion_le_card_mul univ B 2 fun k _ => hB k
    have h3 : #({i, j} : Finset (ZMod p)) ≤ 2 := card_le_two
    omega
  obtain ⟨l, -, hl⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton, not_or, not_exists] at hl
  exact ⟨l, hl.2.1, hl.2.2, hl.1⟩

lemma not_win {I : Type} [Fintype I] (hI : 2 * Fintype.card I + 2 < p) :
    ∀ (t : ℕ) (c : I → Vert p s) (x : Vert p s), Safe c x → ¬ Win (HMove (Hy p s)) t c x
  | 0, c, x, ⟨y, i, j, _, _, hn, _⟩ => fun ⟨k, hk⟩ => hn k (Or.inl hk)
  | t + 1, c, x, ⟨y, i, j, hx, hy, hn, ht⟩ => by
    rintro (⟨k, hk⟩ | ⟨c', hc, ⟨k, hk⟩ | hw⟩)
    · exact hn k (Or.inl hk)
    · exact hn k (hk ▸ hc k)
    · have h1 : ∀ k, c' k ≠ Sum.inr y := fun k hk => hn k (by rw [hx, ← hk]; exact hc k)
      have h2 : ∀ k x, c' k ≠ Sum.inl (j, x) := fun k x hk => ht k (touch_of_move (x := x) (hk ▸ hc k))
      choose B hB hs using fun k => spoil (c' k) hy (h1 k) (h2 k)
      obtain ⟨l, hli, hlj, hl⟩ := avoid hI B hB i j
      obtain ⟨y', hy', ha⟩ := exists_leaf hlj.symm (i * l - lab y)
      have ha' : lab y + lab y' = i * l := by rw [ha]; ring
      refine not_win hI t c' (Sum.inr y') ⟨y', j, l, rfl, hy'.symm, fun k => ?_, fun k => ?_⟩ (hw _ ?_)
      · exact (hs k l (hl k) hlj y' hy' ha').2
      · exact (hs k l (hl k) hlj y' hy' ha').1
      · rw [hx]
        exact Or.inr ⟨_, ⟨j, i, l, y, y', hy, hy', hli.symm, ha', rfl⟩, by simp, by simp⟩

/-- **The robber escapes** from fewer than `(p - 2) / 2` cops. -/
theorem robber {I : Type} [Fintype I] (hI : 2 * Fintype.card I + 2 < p) : ¬ CopsWin (HMove (Hy p s)) I := by
  classical
  rintro ⟨c, hc⟩
  have ex : ∀ k, ∃ B : Finset (ZMod p), #B ≤ 2 ∧ ∀ l, l ∉ B → ¬ Touch (c k) l := fun k => by
    rcases c k with ⟨w, x⟩ | z
    · exact ⟨{w}, by simp, fun l hl h => hl (by simp [show w = l from h])⟩
    · refine ⟨{z.1.1, z.1.2.1}, card_le_two, fun l hl ⟨q, hq⟩ => hl ?_⟩
      simpa using (ends_self z).mem hq
  choose B hB hs using ex
  obtain ⟨j, -, -, hj⟩ := avoid hI B hB 0 0
  obtain ⟨l, hlj, -, hl⟩ := avoid hI B hB j j
  obtain ⟨y, hy, -⟩ := exists_leaf hlj.symm 0
  obtain ⟨t, ht⟩ := hc (Sum.inr y)
  refine not_win hI t c _ ⟨y, j, l, rfl, hy.symm, fun k h => ?_, fun k => hs k l (hl k)⟩ ht
  rcases near_leaf hy h with h | ⟨x, h⟩ | ⟨z, m, h, h3, -⟩
  · exact hs k l (hl k) h
  · exact hs k j (hj k) (by rw [h]; rfl)
  · exact hs k j (hj k) (by rw [h]; exact ⟨m, h3⟩)

/-- The hypergraph is connected. -/
theorem connected (hs : 0 < s) (h3 : 3 ≤ p) (a b : Vert p s) : Relation.ReflTransGen (HMove (Hy p s)) a b := by
  have hsym : ∀ u v : Vert p s, HMove (Hy p s) u v → HMove (Hy p s) v u := by
    rintro u v (rfl | ⟨e, he, h1, h2⟩)
    exacts [Or.inl rfl, Or.inr ⟨e, he, h2, h1⟩]
  have third : ∀ i j : ZMod p, ∃ l, l ≠ i ∧ l ≠ j := fun i j => by
    obtain ⟨l, h1, h2, -⟩ := avoid (I := Empty) (by simp; omega) (fun _ => ∅) (by simp) i j
    exact ⟨l, h1, h2⟩
  -- a leaf lies in a common hyperedge with each of its kernels
  have leafEdge : ∀ (y : Leaf p) j l, Ends y j l → ∃ e ∈ Hy p s, Sum.inr y ∈ e ∧ ∀ x, Sum.inl (j, x) ∈ e := by
    intro y j l hy
    obtain ⟨m, hmj, hml⟩ := third j l
    obtain ⟨y', hy', ha⟩ := exists_leaf hmj.symm (l * m - lab y)
    exact ⟨_, ⟨j, l, m, y, y', hy, hy', hml.symm, by rw [ha]; ring, rfl⟩, by simp, by simp⟩
  -- two leaves with a common end
  have leaves : ∀ (y z : Leaf p) j l m, Ends y j l → Ends z j m →
      Relation.ReflTransGen (HMove (Hy p s)) (Sum.inr y : Vert p s) (Sum.inr z) := by
    intro y z j l m hy hz
    obtain ⟨e, he, h1, h2⟩ := leafEdge y j l hy
    obtain ⟨e', he', h1', h2'⟩ := leafEdge z j m hz
    have s1 : HMove (Hy p s) (Sum.inr y) (Sum.inl (j, ⟨0, hs⟩)) := Or.inr ⟨e, he, h1, h2 _⟩
    have s2 : HMove (Hy p s) (Sum.inl (j, ⟨0, hs⟩)) (Sum.inr z) := Or.inr ⟨e', he', h2' _, h1'⟩
    exact (Relation.ReflTransGen.single s1).tail s2
  have all : ∀ y z : Leaf p, Relation.ReflTransGen (HMove (Hy p s)) (Sum.inr y : Vert p s) (Sum.inr z) := by
    intro y z
    by_cases h : y.1.1 = z.1.1
    · exact leaves y z _ _ _ (ends_self y) (h ▸ ends_self z)
    · obtain ⟨w, hw, -⟩ := exists_leaf h 0
      exact (leaves y w _ _ _ (ends_self y) hw).trans (leaves w z _ _ _ hw.symm (ends_self z))
  have toLeaf : ∀ v : Vert p s, ∃ y : Leaf p, HMove (Hy p s) v (Sum.inr y) := by
    rintro (⟨j, x⟩ | y)
    · obtain ⟨l, hl, -⟩ := third j j
      obtain ⟨y, hy, -⟩ := exists_leaf hl.symm 0
      obtain ⟨e, he, h1, h2⟩ := leafEdge y j l hy
      exact ⟨y, Or.inr ⟨e, he, h2 x, h1⟩⟩
    · exact ⟨y, Or.inl rfl⟩
  obtain ⟨y, hy⟩ := toLeaf a
  obtain ⟨z, hz⟩ := toLeaf b
  exact ((Relation.ReflTransGen.single hy).trans (all y z)).tail (hsym _ _ hz)

lemma card_vert : Fintype.card (Vert p s) ≤ p * s + p ^ 3 := by
  rw [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  have : Fintype.card (Leaf p) ≤ p * (p * p) := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_prod, ZMod.card, le_refl]
  have e : p * (p * p) = p ^ 3 := by ring
  omega

end Hyper

/-- **`O(√(n/k))` is false.** For every constant `C` there are connected `k`-uniform hypergraphs, with `k` as large as we like,
on which more than `C √(n/k)` cops are needed: no team of at most `C √(n/k)` cops wins. -/
theorem hypergraph_conjecture_false (C : ℝ) (k₀ : ℕ) : ∃ (k : ℕ) (V : Type) (_ : Fintype V) (H : Set (Finset V)),
    k₀ ≤ k ∧ (∀ e ∈ H, #e = k) ∧ (∀ a b, Relation.ReflTransGen (HMove H) a b) ∧
    ∀ (I : Type) (_ : Fintype I), (Fintype.card I : ℝ) ≤ C * √(Fintype.card V / k) → ¬ CopsWin (HMove H) I := by
  obtain ⟨N, hN⟩ := exists_nat_ge (32 * C ^ 2)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (N + k₀ + 10)
  have : Fact p.Prime := ⟨hprime⟩
  have hp10 : 10 ≤ p := by omega
  have hpp : 0 < p ^ 2 := by positivity
  refine ⟨p ^ 2 + 2, Hyper.Vert p (p ^ 2), inferInstance, Hyper.Hy p (p ^ 2), by nlinarith,
    fun e he => Hyper.uniform he, Hyper.connected hpp (by omega), fun I _ hI => Hyper.robber ?_⟩
  have h1 : (Fintype.card (Hyper.Vert p (p ^ 2)) : ℝ) ≤ 2 * p ^ 3 := by
    have := Hyper.card_vert (p := p) (s := p ^ 2)
    have e : p * p ^ 2 + p ^ 3 = 2 * p ^ 3 := by ring
    rw [e] at this
    exact_mod_cast this
  have hp0 : (10 : ℝ) ≤ p := by exact_mod_cast hp10
  have h2 : (Fintype.card (Hyper.Vert p (p ^ 2)) : ℝ) / ((p ^ 2 + 2 : ℕ) : ℝ) ≤ 2 * p := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hCp : 32 * C ^ 2 + 10 ≤ p := by
    have : ((N + k₀ + 10 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp
    push_cast at this
    have := Nat.cast_nonneg (α := ℝ) k₀
    linarith
  have h3 : (Fintype.card I : ℝ) ≤ p / 4 := by
    refine hI.trans ((le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity)))
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc C ^ 2 * _ ≤ C ^ 2 * (2 * p) := mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
      _ ≤ (p / 4) ^ 2 := by nlinarith [sq_nonneg C]
  have h4 : (2 * Fintype.card I + 2 : ℝ) < p := by linarith
  exact_mod_cast h4

end Chase
