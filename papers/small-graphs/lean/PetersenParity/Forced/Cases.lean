import PetersenParity.Forced.Apart
/-! # Checked case analyses

A graph on the points `0, ..., n-1` is stored in one number: bit `64 i + j` says that `i` and `j` are joined.
`check` runs through a case analysis, a tree with three kinds of steps, which shows that a Moore graph containing a
given picture also contains the target pattern as an induced subgraph. -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Forced
open PetersenParity

/-- `i` is joined to `j`. -/
def adj (A i j : ℕ) : Bool := Nat.testBit A (64 * i + j)
/-- Join `i` and `j`. -/
def addE (A i j : ℕ) : ℕ := (A ||| 1 <<< (64 * i + j)) ||| 1 <<< (64 * j + i)
/-- The neighbours of `i`, as bits. -/
def row (A i : ℕ) : ℕ := (A >>> (64 * i)) % 2 ^ 64
/-- Equal, joined, or at distance two or three. -/
def near (A n x y : ℕ) : Bool :=
  x == y || adj A x y || (row A x &&& row A y) != 0 || (List.range n).any fun w => adj A x w && (row A w &&& row A y) != 0

theorem bit_inj {i j i' j' : ℕ} (hj : j < 64) (hj' : j' < 64) (h : 64 * i + j = 64 * i' + j') : i = i' ∧ j = j' := by
  omega

theorem adj_addE {A x y i j : ℕ} (hx : x < 64) (hy : y < 64) (hj : j < 64) :
    adj (addE A x y) i j = true ↔ adj A i j = true ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  have h1 : ∀ a b : ℕ, Nat.testBit (1 <<< a) b = true ↔ a = b := fun a b => by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp
  simp only [adj, addE, Nat.testBit_or, Bool.or_eq_true, h1, or_assoc]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · obtain ⟨a, b⟩ := bit_inj hy hj h; exact Or.inr (Or.inl ⟨a.symm, b.symm⟩)
    · obtain ⟨a, b⟩ := bit_inj hx hj h; exact Or.inr (Or.inr ⟨a.symm, b.symm⟩)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [*]

theorem testBit_row {A i j : ℕ} : Nat.testBit (row A i) j = true ↔ j < 64 ∧ adj A i j = true := by
  rw [row, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]; rfl

theorem row_and {A x y : ℕ} (h : (row A x &&& row A y) ≠ 0) : ∃ w < 64, adj A x w = true ∧ adj A y w = true := by
  obtain ⟨w, hw⟩ := Nat.exists_testBit_of_ne_zero h
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_row, testBit_row] at hw
  exact ⟨w, hw.1.1, hw.1.2, hw.2.2⟩

/-- `φ` draws the numbered graph `A` in `K`: numbers below `n` go to different points, and lines to lines. -/
structure Draws {U : Type*} (K : SimpleGraph U) (φ : ℕ → U) (n A : ℕ) : Prop where
  le : n ≤ 64
  inj : ∀ i < n, ∀ j < n, φ i = φ j → i = j
  sym : ∀ i j, i < 64 → j < 64 → Forced.adj A i j = true → Forced.adj A j i = true
  adj : ∀ i j, j < 64 → Forced.adj A i j = true → i < n ∧ j < n ∧ K.Adj (φ i) (φ j)

theorem Draws.near {U : Type*} {K : SimpleGraph U} (hK : Girth5 K) {φ : ℕ → U} {n A x y : ℕ} (h : Draws K φ n A)
    (hy : y < n) (h1 : near A n x y = true) (h2 : Forced.adj A x y = false) : ¬ K.Adj (φ x) (φ y) := by
  intro e
  have T := @Girth5.tri _ _ hK
  simp only [Forced.near, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    bne_iff_ne] at h1
  have le := h.le
  rcases h1 with ((rfl | h1) | h1) | ⟨w, hw, a, h1⟩
  · exact K.irrefl e
  · rw [h2] at h1; exact absurd h1 (by decide)
  · obtain ⟨w, hw, a, b⟩ := row_and h1
    exact T e (h.adj _ _ hw b).2.2 (h.adj _ _ hw a).2.2.symm
  · obtain ⟨v, hv, b, c⟩ := row_and h1
    have b' := h.adj _ _ hv b
    have n1 : φ x ≠ φ v := fun q => by
      have := h.inj _ (h.adj _ _ (by omega) a).1 _ b'.2.1 q
      subst this; rw [h.sym _ _ (by omega) hv c] at h2; exact absurd h2 (by decide)
    have n2 : w = y := h.inj _ hw _ hy (hK.uniq n1 (h.adj _ _ (by omega) a).2.2.symm b'.2.2 e.symm (h.adj _ _ hv c).2.2)
    subst n2; rw [a] at h2; exact absurd h2 (by decide)

theorem Draws.addE {U : Type*} {K : SimpleGraph U} {φ : ℕ → U} {n A x y : ℕ} (h : Draws K φ n A)
    (hx : x < n) (hy : y < n) (e : K.Adj (φ x) (φ y)) : Draws K φ n (addE A x y) := by
  have le := h.le
  refine ⟨le, h.inj, fun i j hi hj h' => ?_, fun i j hj h' => ?_⟩
  · rw [adj_addE (by omega) (by omega) hi]
    rw [adj_addE (by omega) (by omega) hj] at h'
    rcases h' with h' | h' | h'
    · exact Or.inl (h.sym _ _ hi hj h')
    · exact Or.inr (Or.inr ⟨h'.2, h'.1⟩)
    · exact Or.inr (Or.inl ⟨h'.2, h'.1⟩)
  · rw [adj_addE (by omega) (by omega) hj] at h'
    rcases h' with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.adj _ _ hj h'
    · exact ⟨hx, hy, e⟩
    · exact ⟨hy, hx, e.symm⟩

/-- A new point with a free number. -/
theorem Draws.push {U : Type*} {K : SimpleGraph U} {φ : ℕ → U} {n A : ℕ} (h : Draws K φ n A) (hn : n < 64) {z : U}
    (hz : ∀ i < n, φ i ≠ z) : Draws K (fun i => if i = n then z else φ i) (n + 1) A := by
  refine ⟨hn, fun i hi j hj e => ?_, h.sym, fun i j hj h' => ?_⟩
  · by_cases h1 : i = n <;> by_cases h2 : j = n <;> simp only [h1, h2, ite_true, ite_false] at e ⊢
    · exact absurd e.symm (hz j (by omega))
    · exact absurd e (hz i (by omega))
    · exact h.inj i (by omega) j (by omega) e
  · obtain ⟨a, b, c⟩ := h.adj i j hj h'
    have hi : i ≠ n := by omega
    have hj : j ≠ n := by omega
    refine ⟨by omega, by omega, ?_⟩
    rwa [ite_eq_right hi, ite_eq_right hj]

/-- The pattern stored in `T`. -/
def pat (n T : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (adj T i j = true ∨ adj T j i = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n T : ℕ) : DecidableRel (pat n T).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (adj T i j = true ∨ adj T j i = true)))

/-- Case analysis: the target is visible; split on whether `x`, `y` are joined; draw the common neighbour of `x`, `y`. -/
inductive Tree where
  | close (m : List ℕ)
  | split (x y : ℕ) (c d : Tree)
  | new (x y : ℕ) (c : Tree)

/-- Known not to be joined: recorded in `N`, or at distance two or three. -/
def non (A N n x y : ℕ) : Bool := adj N x y || (!adj A x y && near A n x y)

/-- The places `m` carry an induced copy of `T`. -/
def shows (t T A N n : ℕ) (m : List ℕ) : Bool :=
  (List.range t).all fun i => decide (m.getD i 0 < n) && (List.range i).all fun j =>
    m.getD i 0 != m.getD j 0 && (if adj T i j || adj T j i then adj A (m.getD i 0) (m.getD j 0) else non A N n (m.getD i 0) (m.getD j 0))

def check (t T : ℕ) : Tree → ℕ → ℕ → ℕ → Bool
  | .close m, n, A, N => shows t T A N n m
  | .split x y c d, n, A, N => decide (x < n) && decide (y < n) && check t T c n (addE A x y) N && check t T d n A (addE N x y)
  | .new x y c, n, A, N => decide (x < n) && decide (y < n) && decide (n < 64) && x != y && non A N n x y &&
      (List.range n).all (fun z => non A N n z x || non A N n z y) && check t T c (n + 1) (addE (addE A n x) n y) N

/-- `φ` draws `A`, and pairs in `N` are not joined. -/
structure Drawn {U : Type*} (K : SimpleGraph U) (φ : ℕ → U) (n A N : ℕ) : Prop extends Draws K φ n A where
  no : ∀ i j, j < 64 → Forced.adj N i j = true → i < n ∧ j < n ∧ ¬ K.Adj (φ i) (φ j)

theorem Drawn.non {U : Type*} {K : SimpleGraph U} (hK : Girth5 K) {φ : ℕ → U} {n A N x y : ℕ} (h : Drawn K φ n A N)
    (hy : y < n) (h1 : non A N n x y = true) : ¬ K.Adj (φ x) (φ y) := by
  have := h.le
  simp only [Forced.non, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
  rcases h1 with h1 | ⟨h1, h2⟩
  · exact (h.no _ _ (by omega) h1).2.2
  · exact h.toDraws.near hK hy h2 h1

theorem shows_sound {U : Type*} {K : SimpleGraph U} (hK : Girth5 K) {φ : ℕ → U} {n A N t T : ℕ} (h : Drawn K φ n A N)
    {m : List ℕ} (h1 : shows t T A N n m = true) : Occ K (pat t T) := by
  have le := h.le
  simp only [shows, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h1
  let f : Fin t → ℕ := fun i => m.getD i 0
  have hf : ∀ i, f i < n := fun i => (h1 i i.2).1
  have key : ∀ i j : Fin t, j < i → f i ≠ f j ∧ (K.Adj (φ (f i)) (φ (f j)) ↔ (pat t T).Adj i j) := by
    intro i j hij
    obtain ⟨a, b⟩ := (h1 i i.2).2 j hij
    refine ⟨a, ?_⟩
    have ne : i ≠ j := ne_of_gt hij
    by_cases hT : adj T i j = true ∨ adj T j i = true
    · rw [ite_eq_left (by simpa using hT)] at b
      exact ⟨fun _ => ⟨ne, hT⟩, fun _ => (h.adj _ _ (lt_of_lt_of_le (hf j) le) b).2.2⟩
    · rw [ite_eq_right (by simpa using hT)] at b
      exact ⟨fun e => absurd e (h.non hK (hf j) b), fun e => absurd e.2 hT⟩
  refine ⟨⟨⟨fun i => φ (f i), fun i j e => ?_⟩, fun {i j} => ?_⟩⟩
  · have e := h.inj _ (hf i) _ (hf j) e
    rcases lt_trichotomy i j with q | q | q
    · exact absurd e.symm (key j i q).1
    · exact q
    · exact absurd e (key i j q).1
  · change K.Adj (φ (f i)) (φ (f j)) ↔ _
    rcases lt_trichotomy i j with q | q | q
    · rw [K.adj_comm, (key j i q).2, SimpleGraph.adj_comm]
    · subst q; simp
    · exact (key i j q).2

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- A checked case analysis is right. -/
theorem check_sound (hG : Moore G k) {t T : ℕ} (c : Tree) : ∀ {n A N : ℕ} {φ : ℕ → V}, Drawn G φ n A N →
    check t T c n A N = true → Occ G (pat t T) := by
  have hK := hG.girth5
  induction c with
  | close m => intro n A N φ h hc; exact shows_sound hK h hc
  | split x y c d hc hd =>
    intro n A N φ h h1
    have le := h.le
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨hx, hy⟩, h1⟩, h2⟩ := h1
    by_cases e : G.Adj (φ x) (φ y)
    · exact hc ⟨h.toDraws.addE hx hy e, h.no⟩ h1
    · refine hd ⟨h.toDraws, fun i j hj h' => ?_⟩ h2
      rw [adj_addE (by omega) (by omega) hj] at h'
      rcases h' with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.no _ _ hj h'
      · exact ⟨hx, hy, e⟩
      · exact ⟨hy, hx, fun q => e q.symm⟩
  | new x y c hc =>
    intro n A N φ h h1
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h1
    obtain ⟨⟨⟨⟨⟨⟨hx, hy⟩, hn⟩, ne⟩, h1⟩, h2⟩, h3⟩ := h1
    obtain ⟨z, zx, zy⟩ := hG.ex (fun e => ne (h.inj _ hx _ hy e)) (h.non hK hy h1)
    have hz : ∀ i < n, φ i ≠ z := by
      rintro i hi rfl
      rcases h2 i hi with q | q
      · exact h.non hK hx q zx
      · exact h.non hK hy q zy
    have hx' : x ≠ n := by omega
    have hy' : y ≠ n := by omega
    have h4 := ((h.toDraws.push hn hz).addE (x := n) (y := x) (by omega) (by omega) (by simpa [hx'] using zx)).addE
      (x := n) (y := y) (by omega) (by omega) (by simpa [hy'] using zy)
    refine hc ⟨h4, fun i j hj h' => ?_⟩ h3
    obtain ⟨a, b, c⟩ := h.no i j hj h'
    have hi : i ≠ n := by omega
    have hj : j ≠ n := by omega
    refine ⟨by omega, by omega, ?_⟩
    rwa [ite_eq_right hi, ite_eq_right hj]

/-- `T` is symmetric, without loops, on the points below `n`, and no pair in `N` is joined in `T`. -/
def wf (n T N : ℕ) : Bool := decide (0 < n) && decide (n ≤ 64) && decide (T < 2 ^ (64 * n)) && decide (N < 2 ^ (64 * n)) &&
  (List.range n).all fun i => (List.range 64).all fun j =>
  (!adj T i j || (adj T j i && decide (j < n) && i != j)) && (!adj N i j || (!adj T i j && !adj T j i && decide (j < n)))

theorem adj_lt {n A i j : ℕ} (h : A < 2 ^ (64 * n)) (h' : adj A i j = true) : i < n := by
  by_contra hi
  have : 2 ^ (64 * n) ≤ 2 ^ (64 * i + j) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [adj, Nat.testBit_lt_two_pow (lt_of_lt_of_le h this)] at h'
  exact absurd h' (by decide)

/-- A pattern that occurs can be drawn. -/
theorem drawn {U : Type*} {K : SimpleGraph U} {n T N : ℕ} (h1 : wf n T N = true) (h : Occ K (pat n T)) :
    ∃ φ, Drawn K φ n T N := by
  obtain ⟨f⟩ := h
  simp only [wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', bne_iff_ne] at h1
  obtain ⟨⟨⟨⟨h0, hn⟩, hT⟩, hN⟩, h1⟩ := h1
  have a1 : ∀ i j, j < 64 → adj T i j = true → (adj T j i = true ∧ j < n) ∧ i ≠ j := fun i j hj h => by
    rcases (h1 i (adj_lt hT h) j hj).1 with q | q
    · rw [q] at h; exact absurd h (by decide)
    · exact q
  have a2 : ∀ i j, j < 64 → adj N i j = true → (adj T i j = false ∧ adj T j i = false) ∧ j < n := fun i j hj h => by
    rcases (h1 i (adj_lt hN h) j hj).2 with q | q
    · rw [q] at h; exact absurd h (by decide)
    · exact q
  let φ : ℕ → U := fun i => if h : i < n then f ⟨i, h⟩ else f ⟨0, h0⟩
  have φe : ∀ i (h : i < n), φ i = f ⟨i, h⟩ := fun i h => dite_eq_left h
  refine ⟨φ, ⟨⟨hn, fun i hi j hj e => ?_, fun i j _ hj h => (a1 i j hj h).1.1, fun i j hj h => ?_⟩, fun i j hj h => ?_⟩⟩
  · rw [φe i hi, φe j hj] at e; exact congrArg Fin.val (f.injective e)
  · have hi := adj_lt hT h
    obtain ⟨⟨_, b⟩, c⟩ := a1 i j hj h
    refine ⟨hi, b, ?_⟩
    rw [φe i hi, φe j b, f.map_adj_iff]; exact ⟨fun q => c (congrArg Fin.val q), Or.inl h⟩
  · have hi := adj_lt hN h
    obtain ⟨⟨a, b⟩, c⟩ := a2 i j hj h
    refine ⟨hi, c, ?_⟩
    rw [φe i hi, φe j c, f.map_adj_iff]; rintro ⟨-, q | q⟩
    · rw [a] at q; exact absurd q (by decide)
    · rw [b] at q; exact absurd q (by decide)

/-- If the pattern `T` occurs and the case analysis `c` is right, then the pattern `T'` occurs. -/
theorem derive (hG : Moore G k) {n T t T' : ℕ} (N : ℕ) (c : Tree) (h1 : wf n T N = true) (h2 : check t T' c n T N = true)
    (h : Occ G (pat n T)) : Occ G (pat t T') := by
  obtain ⟨φ, hφ⟩ := drawn h1 h
  exact check_sound hG c hφ h2
end PetersenParity.Forced
