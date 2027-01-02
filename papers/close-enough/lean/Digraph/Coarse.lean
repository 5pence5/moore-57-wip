import Digraph.Reach

/-! # Capture from a distance, with the logarithm of `n/k` only

Time is cut into blocks of about `k/8` rounds and the graph into small pieces. The cops play the game of the pieces.
In each block a real cop falls behind his imagined place by at most the size of two pieces; the number of
blocks is known in advance, so the pieces can be taken small enough for the total delay to stay below `k/8`. -/

namespace Chase
open Finset

variable {V : Type} {G : SimpleGraph V}

/-- Moves along edges, or staying put. -/
abbrev Lz (G : SimpleGraph V) : V → V → Prop := fun a b => a = b ∨ G.Adj a b

lemma dist_lz {a b : V} (h : Lz G a b) : G.dist a b ≤ 1 := by
  rcases h with rfl | h
  · simp
  · exact (SimpleGraph.dist_eq_one_iff_adj.2 h).le

lemma toward (hG : G.Connected) (a q : V) : ∃ b, Lz G a b ∧ G.dist b q ≤ G.dist a q - 1 := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a q
  cases p with
  | nil => exact ⟨a, Or.inl rfl, by simp⟩
  | cons h p =>
    refine ⟨_, Or.inr h, ?_⟩
    have := SimpleGraph.dist_le p
    rw [SimpleGraph.Walk.length_cons] at hp
    omega

/-- One block: in `t` rounds every cop comes `t` closer to his aim, the robber goes at most `t` far. -/
lemma block (hG : G.Connected) {K : V → V → Prop} {I : Type} (q : I → V) (u : ℕ) : ∀ (t : ℕ) (c : I → V) (x : V),
    (∀ c' x', (∀ i, G.dist (c' i) (q i) ≤ G.dist (c i) (q i) - t) → G.dist x x' ≤ t → WinK (Lz G) K u c' x') →
    WinK (Lz G) K (u + t) c x
  | 0, c, x, h => h c x (fun i => by simp) (by simp)
  | t + 1, c, x, h => by
    choose b hb hb' using fun i => toward hG (c i) (q i)
    refine Or.inr ⟨b, hb, Or.inr fun y hy => block hG q u t b y fun c' x' h1 h2 => h c' x' (fun i => ?_) ?_⟩
    · have := h1 i
      have := hb' i
      omega
    · have := hG.dist_triangle (u := x) (v := y) (w := x')
      have := dist_lz hy
      omega

section Pieces
variable {P κ : Type} (v : P → V) (f : V → P) (g : P → κ) (ρ s : ℕ)

/-- Moves from piece to piece in one block. -/
def Pm (G : SimpleGraph V) : P → P → Prop := fun p q => G.dist (v p) (v q) ≤ s + 2 * ρ

variable {v f g ρ s}

lemma real_of_pieces (hG : G.Connected) (hf : ∀ x, G.dist (v (f x)) x ≤ ρ) {r k : ℕ}
    (hg : ∀ p q, g p = g q → G.dist (v p) (v q) ≤ r) {I : Type} : ∀ (m l : ℕ) (p : I → P) (c : I → V) (z x : V),
    l + 2 * ρ * m + r + ρ + s ≤ k → WinE (Lm (Pm v ρ s G) g) (m + 1) p (f z) → (∀ i, G.dist (c i) (v (p i)) ≤ l) →
    G.dist z x ≤ s → WinK (Lz G) (fun a b => G.dist a b ≤ k) (m * s) c x
  | 0, l, p, c, z, x, hk, h, hc, hz => by
    obtain ⟨p', h1, i, h2⟩ := h (g (f z)) rfl
    rw [Nat.zero_mul]
    refine ⟨i, ?_⟩
    have a1 := hg _ _ ((h1 i).trans h2)
    have a2 := hc i
    have a3 := hf z
    have b1 := hG.dist_triangle (u := c i) (v := v (p i)) (w := x)
    have b2 := hG.dist_triangle (u := v (p i)) (v := v (f z)) (w := x)
    have b3 := hG.dist_triangle (u := v (f z)) (v := z) (w := x)
    change G.dist (c i) x ≤ k
    omega
  | m + 1, l, p, c, z, x, hk, h, hc, hz => by
    have hfx : Pm v ρ s G (f z) (f x) := by
      have b1 := hG.dist_triangle (u := v (f z)) (v := z) (w := v (f x))
      have b2 := hG.dist_triangle (u := z) (v := x) (w := v (f x))
      have a1 := hf z
      have a2 := hf x
      rw [G.dist_comm] at a2
      change G.dist _ _ ≤ _
      omega
    obtain ⟨p', h1, h2⟩ := h (f x) hfx
    rw [Nat.succ_mul]
    refine block hG (fun i => v (p' i)) _ s c x fun c' x' h3 h4 => ?_
    refine real_of_pieces hG hf hg m (l + 2 * ρ) p' c' x x' ?_ h2 (fun i => ?_) h4
    · have : 2 * ρ * (m + 1) = 2 * ρ * m + 2 * ρ := by ring
      omega
    · have b1 := hG.dist_triangle (u := c i) (v := v (p i)) (w := v (p' i))
      have a1 := hc i
      have a2 : G.dist (v (p i)) (v (p' i)) ≤ s + 2 * ρ := h1 i
      have a3 := h3 i
      omega

lemma pieces_reach (hG : G.Connected) (hf : ∀ x, G.dist (v (f x)) x ≤ ρ) : ∀ (e : ℕ) (p q : P),
    G.dist (v p) (v q) ≤ e * s → Steps (Pm v ρ s G) (e + 1) p q := by
  have main : ∀ (e : ℕ) (p q : P) (x : V), G.dist (v p) x ≤ ρ → G.dist x (v q) ≤ e * s →
      Steps (Pm v ρ s G) (e + 1) p q := by
    intro e
    induction e with
    | zero =>
      intro p q x h1 h2
      refine ⟨q, ?_, rfl⟩
      have := hG.dist_triangle (u := v p) (v := x) (w := v q)
      change G.dist _ _ ≤ _
      omega
    | succ e ih =>
      intro p q x h1 h2
      obtain ⟨y, hy1, hy2⟩ : ∃ y, G.dist x y ≤ s ∧ G.dist y (v q) ≤ e * s := by
        obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist x (v q)
        refine ⟨w.getVert s, ?_, ?_⟩
        · refine (SimpleGraph.dist_le (w.take s)).trans ?_
          rw [SimpleGraph.Walk.take_length]; omega
        · refine (SimpleGraph.dist_le (w.drop s)).trans ?_
          rw [SimpleGraph.Walk.drop_length]
          rw [Nat.succ_mul] at h2
          omega
      refine ⟨f y, ?_, ih (f y) q y (hf y) hy2⟩
      have b1 := hG.dist_triangle (u := v p) (v := x) (w := v (f y))
      have b2 := hG.dist_triangle (u := x) (v := y) (w := v (f y))
      have a2 := hf y
      rw [G.dist_comm] at a2
      change G.dist _ _ ≤ _
      omega
  exact fun e p q h => main e p q (v p) (by simp) h

end Pieces

/-- Classes of diameter at most `2r`. -/
lemma classes_two [Fintype V] (hG : G.Connected) (r : ℕ) : ∃ S : Finset V, ∃ s : V → S,
    (S.card : ℝ) ≤ Fintype.card V / (r + 1) + 1 ∧ ∀ v, G.dist (s v : V) v ≤ r := by
  obtain ⟨S, hS, h⟩ := centres hG r
  choose s hs hd using h
  exact ⟨S, fun v => ⟨s v, hs v⟩, hS, hd⟩

/-- **The bound with the logarithm of `Q = ⌈n/(k+1)⌉` only.** -/
theorem coarse_copsWin [Fintype V] (hG : G.Connected) {k Q : ℕ} (hk : 8 ≤ k) (hQ1 : 1 ≤ Q)
    (hQ : Fintype.card V ≤ Q * (k + 1)) {I : Type} [Fintype I]
    (hI : √(Fintype.card V / ((k / 4 : ℕ) + 1) + 1) * Real.log (Fintype.card V / ((k / 4 : ℕ) + 1) + 1) +
      544 * (1 + Real.log ((200 * Q) ^ 3 : ℕ)) ^ 2 ≤ Fintype.card I) :
    CopsNear (Lz G) (fun a b => G.dist a b ≤ k) I := by
  classical
  have := hG.nonempty
  set n := Fintype.card V with hn
  set W := 387638 * Q ^ 2 with hW
  have hWpos : 0 < W := by positivity
  set ρ := k / (16 * W) with hρ
  set s := k / 8 with hs
  obtain ⟨S, f, hS, hf⟩ := classes_two hG ρ
  obtain ⟨S', f', hS', hf'⟩ := classes_two hG (k / 4)
  have hnP : Nonempty S := ⟨f (Classical.arbitrary V)⟩
  let g : S → Set.range (fun p : S => f' p) := fun p => ⟨f' p, p, rfl⟩
  have hgs : Function.Surjective g := fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩
  have hg : ∀ p q : S, g p = g q → G.dist (p : V) q ≤ 2 * (k / 4) := fun p q e => by
    have e' : f' p = f' q := congrArg Subtype.val e
    have h1 := hf' p
    have h2 := hf' q
    rw [← e'] at h2
    have h3 := G.dist_comm (u := (p : V)) (v := f' p)
    have := hG.dist_triangle (u := (p : V)) (v := f' p) (w := q)
    omega
  have hs1 : 1 ≤ s := by omega
  have hns : n ≤ (n / s + 1) * s := by
    have := Nat.div_add_mod n s
    have := Nat.mod_lt n hs1
    nlinarith
  have hdiv : n / s ≤ 16 * Q := by
    refine Nat.div_le_of_le_mul ?_
    have : k + 1 ≤ 16 * s := by omega
    calc n ≤ Q * (k + 1) := hQ
      _ ≤ Q * (16 * s) := by gcongr
      _ = s * (16 * Q) := by ring
  have hreach : ∀ p q : S, Steps (Pm (Subtype.val : S → V) ρ s G) (n / s + 2) p q := fun p q => by
    refine pieces_reach (f := f) hG hf (n / s + 1) p q (le_trans ?_ hns)
    obtain ⟨w, hw⟩ := hG.exists_isPath (p : V) q
    exact (SimpleGraph.dist_le w).trans hw.length_lt.le
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hcard : Fintype.card S ≤ (200 * Q) ^ 3 := by
    rw [Fintype.card_coe]
    have h1 : k + 1 ≤ 16 * W * (ρ + 1) := Nat.lt_mul_div_succ k (by positivity)
    have h2 : (n : ℝ) / (ρ + 1) ≤ 16 * W * Q := by
      rw [div_le_iff₀ (by positivity)]
      have : n ≤ 16 * W * Q * (ρ + 1) := by
        calc n ≤ Q * (k + 1) := hQ
          _ ≤ Q * (16 * W * (ρ + 1)) := by gcongr
          _ = _ := by ring
      exact_mod_cast this
    have h3 : S.card ≤ 16 * W * Q + 1 := by
      have := hS.trans (add_le_add_left h2 1)
      exact_mod_cast this
    have : 1 ≤ Q ^ 3 := Nat.one_le_pow _ _ hQ1
    calc S.card ≤ 16 * W * Q + 1 := h3
      _ = 6202208 * Q ^ 3 + 1 := by rw [hW]; ring
      _ ≤ (200 * Q) ^ 3 := by rw [mul_pow]; omega
  have hκ : (Fintype.card (Set.range (fun p : S => f' p)) : ℝ) ≤ n / ((k / 4 : ℕ) + 1) + 1 := by
    refine le_trans ?_ hS'
    have := Fintype.card_subtype_le (fun x => x ∈ Set.range (fun p : S => f' p))
    rw [Fintype.card_coe] at this
    exact_mod_cast this
  have hκ1 : (1 : ℝ) ≤ Fintype.card (Set.range (fun p : S => f' p)) := by
    have : Nonempty (Set.range (fun p : S => f' p)) := ⟨g (Classical.arbitrary _)⟩
    exact_mod_cast Fintype.card_pos
  obtain ⟨m, hm, h⟩ := winE_classes (M := Pm (Subtype.val : S → V) ρ s G) (f := g) hgs (d := n / s + 2) (Nat.succ_pos _)
    hreach (I := I) _ hcard (le_trans (by gcongr) hI)
  have hmW : m ≤ W := by
    have hl : Real.log ((200 * Q) ^ 3 : ℕ) ≤ 600 * Q := by
      push_cast
      rw [Real.log_pow]
      have := Real.log_le_self (show (0 : ℝ) ≤ 200 * Q by positivity)
      push_cast
      linarith
    have hl0 : 0 ≤ Real.log ((200 * Q) ^ 3 : ℕ) := Real.log_natCast_nonneg _
    have hd : ((n / s + 2 : ℕ) : ℝ) + 1 ≤ 19 * Q := by
      have : n / s + 2 + 1 ≤ 19 * Q := by omega
      exact_mod_cast this
    have h1 : (m : ℝ) ≤ W := by
      calc (m : ℝ) ≤ m + 1 := by linarith
        _ ≤ _ := hm
        _ ≤ (19 * Q) * (34 * (600 * Q) + 2 * Q) := by gcongr; linarith
        _ = W := by rw [hW]; push_cast; ring
    exact_mod_cast h1
  have hρW : 16 * (ρ * W) ≤ k := by
    have := Nat.div_mul_le_self k (16 * W)
    calc 16 * (ρ * W) = k / (16 * W) * (16 * W) := by rw [hρ]; ring
      _ ≤ k := this
  have hρm : ρ * m ≤ ρ * W := Nat.mul_le_mul_left _ hmW
  have hρ1 : ρ ≤ ρ * W := Nat.le_mul_of_pos_right _ hWpos
  let p₀ : S := Classical.arbitrary S
  refine ⟨fun _ => p₀, fun x => ⟨m * s, ?_⟩⟩
  refine real_of_pieces (v := (Subtype.val : S → V)) (f := f) (g := g) (ρ := ρ) (r := 2 * (k / 4)) hG hf hg
    m 0 (fun _ => p₀) _ x x ?_ (h _ _) (fun i => by simp) (by simp)
  have : 2 * ρ * m = 2 * (ρ * m) := by ring
  omega

/-- Standing cops: one within distance `k` of every vertex. -/
lemma standing [Fintype V] (hG : G.Connected) (k : ℕ) {I : Type} [Fintype I]
    (hI : (Fintype.card V : ℝ) / (k + 1) + 1 ≤ Fintype.card I) :
    CopsNear (Lz G) (fun a b => G.dist a b ≤ k) I := by
  classical
  have := hG.nonempty
  obtain ⟨S, f, hS, hf⟩ := classes_two hG k
  have hc : Fintype.card S ≤ Fintype.card I := by
    rw [Fintype.card_coe]; exact_mod_cast hS.trans hI
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have : Nonempty S := ⟨f (Classical.arbitrary V)⟩
  refine ⟨fun i => (Function.invFun e i : S), fun x => ⟨0, e (f x), ?_⟩⟩
  change G.dist ((Function.invFun e (e (f x)) : S) : V) x ≤ k
  rw [Function.leftInverse_invFun e.injective]
  exact hf x

/-- **The conjecture of Bonato, Chiniforooshan and Prałat up to one logarithm.** For every connected graph with `n`
vertices and every `k < n`, `1000 √(n/(k+1)) (1 + ln (n/(k+1)))` cops can come within distance `k` of the robber. -/
theorem distance_conjecture_log [Fintype V] (hG : G.Connected) {k : ℕ} (hk : k < Fintype.card V) {I : Type} [Fintype I]
    (hI : 1000 * √((Fintype.card V : ℝ) / (k + 1)) * (1 + Real.log ((Fintype.card V : ℝ) / (k + 1))) ≤
      Fintype.card I) : CopsNear (Lz G) (fun a b => G.dist a b ≤ k) I := by
  set n := Fintype.card V with hn
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = n / (k + 1) := ⟨_, rfl⟩
  rw [← hY] at hI
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  have hnY : (n : ℝ) = Y * (k + 1) := by rw [hY]; field_simp
  have hY1 : 1 ≤ Y := by
    rw [hY, le_div_iff₀ hk0, one_mul]; exact_mod_cast hk
  have hl : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hq0 : 1 ≤ √Y := Real.one_le_sqrt.2 hY1
  have hqq : √Y * √Y = Y := Real.mul_self_sqrt (by linarith)
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + Real.log Y := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = √Y := ⟨_, rfl⟩
  rw [← hL, ← hq] at hI
  rw [← hq] at hq0 hqq
  have hL1 : 1 ≤ L := by linarith
  have l2 := Real.log_two_lt_d9
  have l20 := Real.log_pos one_lt_two
  have hlog : ∀ (a : ℕ) (K : ℝ), 1 ≤ K → K ≤ 2 ^ a * Y → Real.log K ≤ a * Real.log 2 + Real.log Y := fun a K h1 h => by
    have := Real.log_le_log (by linarith) h
    rwa [Real.log_mul (by positivity) (by linarith), Real.log_pow] at this
  have hfirst : ∀ K : ℝ, 1 ≤ K → K ≤ 5 * Y → √K * Real.log K ≤ 9 * (q * L) := fun K h1 h => by
    have a1 : √K ≤ 3 * q := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have a2 := hlog 3 K h1 (by linarith)
    push_cast at a2
    have a3 : Real.log K ≤ 3 * L := by linarith
    calc √K * Real.log K ≤ (3 * q) * (3 * L) := mul_le_mul a1 a3 (Real.log_nonneg h1) (by positivity)
      _ = _ := by ring
  rcases le_or_gt q (300 * L) with hc | hc
  · refine standing hG k (le_trans ?_ hI)
    rw [← hn, ← hY]
    nlinarith
  have hLL : L ^ 2 ≤ q * L / 300 := by nlinarith
  rcases lt_or_ge k 8 with h8 | h8
  · refine distance_copsWin hG k (le_trans ?_ hI)
    rw [← hn]
    have hk8 : (k : ℝ) + 1 ≤ 8 := by exact_mod_cast h8
    have b1 : (n : ℝ) / ((k / 2 : ℕ) + 1) ≤ 2 * Y := by
      rw [div_le_iff₀ (by positivity), hnY]
      have : (k : ℝ) + 1 ≤ 2 * ((k / 2 : ℕ) + 1) := by
        have : k + 1 ≤ 2 * (k / 2 + 1) := by omega
        exact_mod_cast this
      nlinarith
    have b2 := hfirst ((n : ℝ) / ((k / 2 : ℕ) + 1) + 1) (by have : (0:ℝ) ≤ n / ((k / 2 : ℕ) + 1) := by positivity
                                                            linarith) (by linarith)
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have b3 := hlog 3 n n1 (by rw [hnY]; nlinarith)
    push_cast at b3
    have b5 := Real.log_nonneg n1
    have b4 : (1 + Real.log n) ^ 2 ≤ (4 * L) ^ 2 := by gcongr; linarith
    have : 0 ≤ q * L := by positivity
    nlinarith
  · have hQ1 : 1 ≤ ⌈Y⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
    have hQY : (⌈Y⌉₊ : ℝ) ≤ 2 * Y := by have := Nat.ceil_lt_add_one (show 0 ≤ Y by linarith); linarith
    refine coarse_copsWin hG h8 hQ1 ?_ (le_trans ?_ hI)
    · have : (n : ℝ) ≤ ⌈Y⌉₊ * (k + 1) := by rw [hnY]; gcongr; exact Nat.le_ceil Y
      exact_mod_cast this
    rw [← hn]
    have b1 : (n : ℝ) / ((k / 4 : ℕ) + 1) ≤ 4 * Y := by
      rw [div_le_iff₀ (by positivity), hnY]
      have : (k : ℝ) + 1 ≤ 4 * ((k / 4 : ℕ) + 1) := by
        have : k + 1 ≤ 4 * (k / 4 + 1) := by omega
        exact_mod_cast this
      nlinarith
    have b2 := hfirst ((n : ℝ) / ((k / 4 : ℕ) + 1) + 1) (by have : (0:ℝ) ≤ n / ((k / 4 : ℕ) + 1) := by positivity
                                                            linarith) (by linarith)
    have hQr : (1 : ℝ) ≤ ⌈Y⌉₊ := by exact_mod_cast hQ1
    have b3 := hlog 9 (200 * ⌈Y⌉₊) (by linarith) (by norm_num; linarith)
    have b4 : Real.log ((200 * ⌈Y⌉₊) ^ 3 : ℕ) = 3 * Real.log (200 * ⌈Y⌉₊) := by
      push_cast; rw [Real.log_pow]; push_cast; ring
    have b5 : 0 ≤ Real.log (200 * (⌈Y⌉₊ : ℝ)) := Real.log_nonneg (by linarith)
    rw [b4]
    push_cast at b3
    have b6 : (1 + 3 * Real.log (200 * (⌈Y⌉₊ : ℝ))) ^ 2 ≤ (20 * L) ^ 2 := by gcongr; linarith
    have : 0 ≤ q * L := by positivity
    nlinarith

end Chase
