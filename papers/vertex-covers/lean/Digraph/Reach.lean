import Digraph.Final

/-! # Cops who win from a distance

The cops win when one of them is *near* the robber, for any relation `K`. If the positions can be split into `N` classes
such that any two positions of one class are near, about `√N ln N` cops win. -/

namespace Chase
open Finset

section Near
variable {V I : Type} (M K : V → V → Prop)

/-- The cops move first and win within `t` turns: some cop is near the robber at some time. -/
def WinK : ℕ → (I → V) → V → Prop
  | 0, c, x => ∃ i, K (c i) x
  | t + 1, c, x => (∃ i, K (c i) x) ∨ ∃ c' : I → V, (∀ i, M (c i) (c' i)) ∧
      ((∃ i, K (c' i) x) ∨ ∀ y, M x y → WinK t c' y)

/-- The cops choose starting vertices, then the robber chooses one, and some cop gets near him. -/
def CopsNear (I : Type) : Prop := ∃ c : I → V, ∀ x, ∃ t, WinK M K t c x

end Near

/-- With equality for `K` this is the usual game. -/
lemma winK_eq {V I : Type} (M : V → V → Prop) : ∀ (t : ℕ) (c : I → V) (x : V), WinK M Eq t c x ↔ Win M t c x
  | 0, _, _ => Iff.rfl
  | t + 1, c, x => by simp only [WinK, Win, winK_eq M t]

section Classes
variable {V κ : Type} (M : V → V → Prop) (f : V → κ)

/-- Positions: the class at the very end, a vertex before that. -/
def Lb (V κ : Type) : ℕ → Type
  | 0 => κ
  | _ + 1 => V

instance [Fintype V] [Fintype κ] : ∀ m, Fintype (Lb V κ m)
  | 0 => inferInstanceAs (Fintype κ)
  | _ + 1 => inferInstanceAs (Fintype V)

instance [Nonempty V] [Nonempty κ] : ∀ m, Nonempty (Lb V κ m)
  | 0 => inferInstanceAs (Nonempty κ)
  | _ + 1 => inferInstanceAs (Nonempty V)

/-- Moves. In the last round everybody names the class. -/
def Lm : ∀ m, Lb V κ (m + 1) → Lb V κ m → Prop
  | 0, x, y => f x = y
  | _ + 1, x, y => M x y

variable {M f}

lemma last_lb : ∀ (m : ℕ) (x z : V), Steps M m x z → Last (Lm M f) (m + 1) x (f z)
  | 0, x, z, h => by obtain rfl : x = z := h; exact ⟨f x, rfl, rfl⟩
  | m + 1, x, z, ⟨y, hy, h⟩ => ⟨y, hy, last_lb m y z h⟩

lemma walk_lb (m : ℕ) : ∀ (e : ℕ) (a : Lb V κ (m + 1 + e)) (b : Lb V κ (m + 1)) (a' b' : V), HEq a a' → HEq b b' →
    Steps M e a' b' → Walk (Lm M f) (m + 1) e a b
  | 0, a, b, a', b', ha, hb, h => by
    obtain rfl : a' = b' := h
    exact eq_of_heq (ha.trans hb.symm)
  | e + 1, a, b, a', b', ha, hb, ⟨z, hz, h⟩ => by
    obtain rfl : a = a' := eq_of_heq ha
    have e1 : Lb V κ (m + 1 + e) = V := by rw [show m + 1 + e = (m + e) + 1 by omega]; rfl
    refine ⟨cast e1.symm z, ?_, walk_lb m e _ b z b' (cast_heq _ _) hb h⟩
    have key : ∀ (n q : ℕ) (hq : n = q + 1) (a : Lb V κ (n + 1)) (e1 : Lb V κ n = V) (a' : V), HEq a a' → M a' z →
        Lm M f n a (cast e1.symm z) := by
      rintro n q rfl a e1 a' ha h
      obtain rfl : a = a' := eq_of_heq ha
      exact h
    exact key (m + 1 + e) (m + e) (by omega) a e1 a HEq.rfl hz

lemma near_of_win {K : V → V → Prop} (hK : ∀ a b, f a = f b → K a b) {I : Type} : ∀ (m : ℕ) (c : I → V) (x : V),
    WinE (Lm M f) (m + 1) c x → (∃ i, K (c i) x) ∨ ∀ y, M x y → WinK M K m c y
  | 0, c, x, h => by
    obtain ⟨c', h1, i, h2⟩ := h (f x) rfl
    exact Or.inl ⟨i, hK _ _ ((h1 i).trans h2)⟩
  | m + 1, c, x, h => by
    refine Or.inr fun y hy => ?_
    obtain ⟨c', h1, h2⟩ := h y hy
    exact Or.inr ⟨c', h1, near_of_win hK m c' y h2⟩

/-- The engine, for positions split into classes: from any places, the cops can force one of them into the robber's class
after a number of rounds that is known in advance. -/
theorem winE_classes [Fintype V] [Nonempty V] [Fintype κ] (hf : Function.Surjective f) {d : ℕ} (hd : 0 < d)
    (hreach : ∀ a b, Steps M d a b) {I : Type} [Fintype I] (N : ℕ) (hN : Fintype.card V ≤ N)
    (hI : √(Fintype.card κ) * Real.log (Fintype.card κ) + 544 * (1 + Real.log N) ^ 2 ≤ Fintype.card I) :
    ∃ m : ℕ, (m : ℝ) + 1 ≤ (d + 1) * (34 * Real.log N + 2) ∧ ∀ (c : I → V) (x : V), WinE (Lm M f) (m + 1) c x := by
  classical
  have : Nonempty κ := Nonempty.map f ‹_›
  have hout : ∀ a, ∃ b, M a b := fun a => by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    obtain ⟨z, h, _⟩ := hreach a a
    exact ⟨z, h⟩
  have hmore : ∀ e a b, Steps M (d + e) a b := fun e => by
    induction e with
    | zero => exact hreach
    | succ e ih =>
      intro a b
      obtain ⟨z, hz⟩ := hout a
      exact ⟨z, hz, ih z b⟩
  have hT : ∀ h, T (d + 1) h = (d + 1) * (h + 1) := fun h => by
    induction h with
    | zero => simp [T]
    | succ h ih => rw [T, ih]; ring
  have hTpos : ∀ h, ∃ m, T (d + 1) h = d + m + 1 := fun h =>
    ⟨(d + 1) * h, by rw [hT]; ring⟩
  set h := ⌊34 * Real.log N⌋₊ + 1 with hh
  obtain ⟨m, hm⟩ := hTpos h
  have hL : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  refine ⟨d + m, ?_, fun c x => ?_⟩
  · have h1 : ((d + m : ℕ) : ℝ) + 1 = (d + 1) * (h + 1) := by
      have := hm.symm.trans (hT h)
      exact_mod_cast this
    rw [h1]
    have h2 : (h : ℝ) ≤ 34 * Real.log N + 1 := by
      rw [hh]; push_cast; have := Nat.floor_le (show 0 ≤ 34 * Real.log N by positivity); linarith
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e1 : Lb V κ (T (d + 1) h) = V := by rw [hm]; rfl
  choose o ho using hout
  have key := winE_of_card (V := Lb V κ) (E := Lm M f) (d + 1) ?_ ?_ ?_ N ?_ (I := I) hI
    (fun i => cast e1.symm (c i)) (cast e1.symm x)
  · have gen : ∀ n (_ : n = d + m + 1) (e1 : Lb V κ n = V), WinE (Lm M f) n (fun i : I => cast e1.symm (c i))
        (cast e1.symm x) → WinE (Lm M f) (d + m + 1) c x := by
      rintro n rfl e1 h; exact h
    exact gen _ hm e1 key
  · rintro (_ | m) b
    · exact ⟨f b, rfl⟩
    · exact ⟨o b, ho b⟩
  · intro h x j
    obtain ⟨m, hm⟩ := hTpos h
    have gen : ∀ n (_ : n = d + m + 1) (x : Lb V κ n) (j : κ), Last (Lm M f) n x j := by
      rintro n rfl x j
      obtain ⟨z, rfl⟩ := hf j
      exact last_lb _ _ _ (hmore m x z)
    exact gen _ hm x j
  · intro h a b
    obtain ⟨m, hm⟩ := hTpos h
    have gen : ∀ n (_ : n = d + m + 1) (a : Lb V κ (n + (d + 1))) (b : Lb V κ n), Walk (Lm M f) n (d + 1) a b := by
      rintro n rfl a b
      have e2 : Lb V κ (d + m + 1 + (d + 1)) = V := by
        rw [show d + m + 1 + (d + 1) = (d + m + (d + 1)) + 1 by omega]; rfl
      exact walk_lb (d + m) (d + 1) a b (cast e2 a) b (cast_heq _ _).symm HEq.rfl (hmore 1 _ _)
    exact gen _ hm a b
  · rintro (_ | m)
    · exact (Fintype.card_le_of_surjective f hf).trans hN
    · exact hN

/-- **Getting near.** If the positions fall into `|κ|` classes, two positions of one class always being near,
then `√|κ| ln |κ| + 544 (1 + ln n)²` cops get near the robber. -/
theorem copsNear_of_classes [Fintype V] [Nonempty V] [Fintype κ] (hf : Function.Surjective f) {K : V → V → Prop}
    (hK : ∀ a b, f a = f b → K a b) {d : ℕ} (hd : 0 < d) (hreach : ∀ a b, Steps M d a b) {I : Type} [Fintype I]
    (hI : √(Fintype.card κ) * Real.log (Fintype.card κ) + 544 * (1 + Real.log (Fintype.card V)) ^ 2 ≤
      Fintype.card I) : CopsNear M K I := by
  obtain ⟨m, -, h⟩ := winE_classes hf hd hreach _ le_rfl hI
  let v₀ : V := Classical.arbitrary V
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨z, hz, _⟩ := hreach v₀ v₀
  exact ⟨fun _ => v₀, fun x => ⟨m + 1, Or.inr ⟨fun _ => z, fun _ => hz, near_of_win hK m _ x (h _ x)⟩⟩⟩

end Classes

section Graph
variable {V : Type} {G : SimpleGraph V}

/-- A set of at most `n/(r+1) + 1` vertices with every vertex within distance `r`. -/
lemma centres [Fintype V] (hG : G.Connected) (r : ℕ) : ∃ S : Finset V,
    (S.card : ℝ) ≤ Fintype.card V / (r + 1) + 1 ∧ ∀ v, ∃ s ∈ S, G.dist s v ≤ r := by
  classical
  have := hG.nonempty
  let o : V := Classical.arbitrary V
  have up : ∀ (e : ℕ) (v : V), e ≤ G.dist o v → ∃ w, G.dist o w = G.dist o v - e ∧ G.dist w v ≤ e := by
    intro e v he
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist o v
    refine ⟨p.getVert (G.dist o v - e), ?_, ?_⟩
    · have h1 := SimpleGraph.dist_le (p.take (G.dist o v - e))
      have h2 := SimpleGraph.dist_le (p.drop (G.dist o v - e))
      have h3 := hG.dist_triangle (u := o) (v := p.getVert (G.dist o v - e)) (w := v)
      rw [SimpleGraph.Walk.take_length] at h1
      rw [SimpleGraph.Walk.drop_length] at h2
      omega
    · have h2 := SimpleGraph.dist_le (p.drop (G.dist o v - e))
      rw [SimpleGraph.Walk.drop_length] at h2
      omega
  obtain ⟨j, hjr, hj⟩ : ∃ j ∈ range (r + 1),
      ((univ.filter fun v => G.dist o v % (r + 1) = j).card : ℝ) ≤ Fintype.card V / (r + 1) := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.sum_lt_sum_of_nonempty (s := range (r + 1)) ⟨0, by simp⟩ hcon
    have h2 := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := range (r + 1))
      (f := fun v => G.dist o v % (r + 1)) (fun v _ => by simpa using Nat.mod_lt _ (Nat.succ_pos r))
    rw [card_univ] at h2
    have h3 : (Fintype.card V : ℝ) = ∑ j ∈ range (r + 1), ((univ.filter fun v => G.dist o v % (r + 1) = j).card : ℝ) := by
      exact_mod_cast h2
    rw [← h3] at h1
    simp only [sum_const, card_range, nsmul_eq_mul] at h1
    push_cast at h1
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    exact lt_irrefl _ h1
  refine ⟨insert o (univ.filter fun v => G.dist o v % (r + 1) = j), ?_, fun v => ?_⟩
  · have := card_insert_le o (univ.filter fun v => G.dist o v % (r + 1) = j)
    have h2 : ((insert o (univ.filter fun v => G.dist o v % (r + 1) = j)).card : ℝ) ≤
      (univ.filter fun v => G.dist o v % (r + 1) = j).card + 1 := by exact_mod_cast this
    linarith
  · rcases le_or_gt (G.dist o v) r with h | h
    · exact ⟨o, mem_insert_self _ _, h⟩
    · rw [mem_range] at hjr
      obtain ⟨t, ht⟩ : ∃ t, t = (G.dist o v + (r + 1) - j) / (r + 1) := ⟨_, rfl⟩
      have h1 := Nat.div_add_mod (G.dist o v + (r + 1) - j) (r + 1)
      have h2 := Nat.mod_lt (G.dist o v + (r + 1) - j) (Nat.succ_pos r)
      rw [← ht] at h1
      obtain ⟨w, hw, hwv⟩ := up ((G.dist o v + (r + 1) - j) % (r + 1)) v (by grind)
      refine ⟨w, mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩), by grind⟩
      obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; grind)
      rw [mul_add, mul_one] at h1
      have h3 : G.dist o w = (r + 1) * t + j := by grind
      rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hjr]

/-- The class of a vertex is a centre within distance `r`. -/
lemma classes [Fintype V] (hG : G.Connected) (k : ℕ) : ∃ (κ : Type) (_ : Fintype κ) (f : V → κ),
    Function.Surjective f ∧ (Fintype.card κ : ℝ) ≤ Fintype.card V / ((k / 2 : ℕ) + 1) + 1 ∧
      ∀ a b, f a = f b → G.dist a b ≤ k := by
  classical
  obtain ⟨S, hS, h⟩ := centres hG (k / 2)
  choose s hs hd using h
  refine ⟨Set.range s, inferInstance, fun v => ⟨s v, v, rfl⟩, fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩, ?_, fun a b e => ?_⟩
  · refine le_trans ?_ hS
    have : Fintype.card (Set.range s) ≤ S.card := by
      rw [← Set.toFinset_card]
      exact card_le_card fun x hx => by
        obtain ⟨v, rfl⟩ := Set.mem_toFinset.1 hx
        exact hs v
    exact_mod_cast this
  · have e' : s a = s b := congrArg Subtype.val e
    have h1 := hd a
    have h2 := hd b
    rw [← e'] at h2
    have := hG.dist_triangle (u := a) (v := s a) (w := b)
    have h3 := G.dist_comm (u := a) (v := s a)
    omega

lemma steps_lazy {a b : V} (w : G.Walk a b) : ∀ n, w.length ≤ n → Steps (fun a b => a = b ∨ G.Adj a b) n a b := by
  induction w with
  | nil =>
    intro n _
    induction n with
    | zero => rfl
    | succ n ih => exact ⟨_, Or.inl rfl, ih (Nat.zero_le _)⟩
  | cons h p ih =>
    intro n hn
    rw [SimpleGraph.Walk.length_cons] at hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact ⟨_, Or.inr h, ih n (by omega)⟩

/-- **Cops and robbers from a distance.** On every connected graph with `n` vertices, if `N = n/(⌊k/2⌋+1) + 1`, then
`√N ln N + 544 (1 + ln n)²` cops can bring one of them within distance `k` of the robber. -/
theorem distance_copsWin [Fintype V] (hG : G.Connected) (k : ℕ) {I : Type} [Fintype I]
    (hI : √(Fintype.card V / ((k / 2 : ℕ) + 1) + 1) * Real.log (Fintype.card V / ((k / 2 : ℕ) + 1) + 1) +
      544 * (1 + Real.log (Fintype.card V)) ^ 2 ≤ Fintype.card I) :
    CopsNear (fun a b => a = b ∨ G.Adj a b) (fun a b => G.dist a b ≤ k) I := by
  classical
  have := hG.nonempty
  obtain ⟨κ, _, f, hf, hc, hK⟩ := classes hG k
  have hκ : Nonempty κ := Nonempty.map f ‹_›
  have h1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  refine copsNear_of_classes hf hK (d := Fintype.card V) Fintype.card_pos (fun a b => ?_) (le_trans ?_ hI)
  · obtain ⟨p, hp⟩ := hG.exists_isPath a b
    exact steps_lazy p _ hp.length_lt.le
  · gcongr

end Graph
end Chase
