import MetricDimension.LatinLower

/-! The addition table of `(ZMod 3)^k`, of order `n = 3^k`. Its localization number is at most
`2 n / 3 + 2`. -/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace MetricDimension
namespace Ternary

section General
variable {V : Type*} [AddCommGroup V]

/-- The three coordinates of a cell of the addition table. Their sum is zero. -/
def crd (X : V × V) : Fin 3 → V := ![X.1, X.2, -(X.1 + X.2)]

lemma crd_sum (X : V × V) : crd X 0 + crd X 1 + crd X 2 = 0 := by simp [crd]

lemma crd_lab (X p : V × V) (i : Fin 3) :
    lab (fun x y : V => x + y) i X = lab (fun x y : V => x + y) i p ↔ crd X i = crd p i := by
  fin_cases i <;> simp [lab, crd, -neg_add_rev]

lemma crd_ext {X Y : V × V} (h : ∀ i, crd X i = crd Y i) : X = Y :=
  Prod.ext (h 0) (h 1)

/-- `X` is the cell `p` or shares a line with it. -/
def near (p X : V × V) : Prop := ∃ i, crd X i = crd p i

lemma isLatin : IsLatin (fun x y : V => x + y) :=
  ⟨fun r => (Equiv.addLeft r).bijective, fun c => (Equiv.addRight c).bijective⟩

end General

section Table
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- The graph of the addition table. -/
abbrev tab (V : Type*) [AddCommGroup V] [Fintype V] [DecidableEq V] : SimpleGraph (V × V) :=
  latinGraph fun x y : V => x + y

lemma near_iff {p X : V × V} : near p X ↔ X = p ∨ (tab V).Adj X p := by
  rw [latin_adj]
  constructor
  · rintro ⟨i, hi⟩
    by_cases e : X = p
    · exact .inl e
    · exact .inr ⟨e, i, (crd_lab X p i).mpr hi⟩
  · rintro (rfl | ⟨_, i, hi⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨i, (crd_lab X p i).mp hi⟩

lemma dist_val (p X : V × V) [Decidable (near p X)] :
    (tab V).dist X p = if X = p then 0 else if near p X then 1 else 2 := by
  split_ifs with a b
  · rw [a, SimpleGraph.dist_self]
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr ((near_iff.mp b).resolve_left a)
  · exact dist_eq_two isLatin.diamTwo a fun h => b (near_iff.mpr (.inr h))

lemma same {p X Y : V × V} (h : (tab V).dist X p = (tab V).dist Y p) :
    (X = p ↔ Y = p) ∧ (near p X ↔ near p Y) := by
  classical
  rw [dist_val, dist_val] at h
  have n : ∀ Z : V × V, Z = p → near p Z := fun Z e => near_iff.mpr (.inl e)
  have := n X; have := n Y
  split_ifs at h <;> simp_all

lemma cl_crd {A : Finset (V × V)} {X : V × V} (h : X ∈ cl (tab V) A) :
    ∃ a ∈ A, ∃ i, crd X i = crd a i := by
  obtain ⟨a, ha, q⟩ := mem_cl.mp h
  exact ⟨a, ha, near_iff.mpr q⟩

end Table

/-! ### The last round -/

/-- The group: `(ZMod 3)^(k+2)`, with two coordinates named. -/
abbrev G3 (k : ℕ) := ZMod 3 × ZMod 3 × (Fin k → ZMod 3)

/-- A position read as a number modulo three. -/
def z3 (i : Fin 3) : ZMod 3 := i

/-- An odd function that is zero only at zero. -/
lemma exists_odd (k : ℕ) : ∃ s : (Fin k → ZMod 3) → ZMod 3, (∀ w, s (-w) = -s w) ∧ ∀ w, s w = 0 → w = 0 := by
  induction k with
  | zero => exact ⟨fun _ => 0, fun _ => by simp, fun w _ => Subsingleton.elim _ _⟩
  | succ k ih =>
    obtain ⟨s, s1, s2⟩ := ih
    refine ⟨fun w => if w 0 = 0 then s (fun i => w i.succ) else w 0, fun w => ?_, fun w h => ?_⟩
    · by_cases q : w 0 = 0
      · have := s1 fun i => w i.succ
        simp only [Pi.neg_apply, q, neg_zero, ite_true]; exact this
      · simp [q]
    · by_cases q : w 0 = 0
      · simp only [q, ite_true] at h
        have := s2 _ h
        funext i
        refine Fin.cases q (fun i => congrFun this i) i
      · simp [q] at h

/-- Eight probes for the cells of the table of order nine. -/
def small : List ((ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3)) :=
  [((0,1),(0,1)), ((1,1),(1,2)), ((0,2),(0,0)), ((2,1),(2,0)), ((2,1),(2,1)), ((2,2),(1,1)),
    ((0,1),(0,0)), ((0,0),(1,0))]

instance (X p : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3)) : Decidable (near p X) := by
  unfold near; infer_instance

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
lemma small_cells : ∀ X Y : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3),
    (∃ i, (crd X i).1 = 0) → (∃ i, (crd Y i).1 = 0) →
    (∀ p ∈ small, (X = p ↔ Y = p) ∧ (near p X ↔ near p Y)) → X = Y := by
  decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
lemma small_lines : ∀ (i j : Fin 3) (a b : ZMod 3),
    (∀ p ∈ small, (crd p i = (0, a) ↔ crd p j = (0, b))) → i = j ∧ a = b := by
  decide +kernel

/-- Put a cell of the small table into the large one. -/
def emb (k : ℕ) (x : ZMod 3 × ZMod 3) : G3 k := (x.1, x.2, 0)

variable {k : ℕ}

/-- The two kinds of probes of the last round. -/
def big (s : (Fin k → ZMod 3) → ZMod 3) (c : ZMod 3) (q : ZMod 3 × (Fin k → ZMod 3)) : G3 k × G3 k :=
  ((c * s q.2, q.1, q.2), ((c + 1) * s q.2, q.1, q.2))

lemma three (x : ZMod 3) : x + x + x = 0 := by revert x; decide
lemma threeW (w : Fin k → ZMod 3) : w + w + w = 0 := funext fun i => three (w i)
lemma neg_two (x : ZMod 3) : -(x + x) = x := by revert x; decide
lemma neg_twoW (w : Fin k → ZMod 3) : -(w + w) = w := funext fun i => neg_two (w i)

lemma crd_big (s : (Fin k → ZMod 3) → ZMod 3) (c : ZMod 3) (q : ZMod 3 × (Fin k → ZMod 3)) (i : Fin 3) :
    crd (big s c q) i = ((c + z3 i) * s q.2, q.1, q.2) := by
  have : ∀ x y : ZMod 3, -(x * y + (x + 1) * y) = (x + 2) * y := by decide
  fin_cases i
  · simp [crd, big, z3]; exact .inl (add_zero c).symm
  · simp [crd, big, z3]; exact .inl rfl
  · simp only [crd, big]
    exact Prod.ext (this _ _) (Prod.ext (neg_two _) (neg_twoW _))

lemma crd_emb (X : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3)) (i : Fin 3) :
    crd (emb k X.1, emb k X.2) i = emb k (crd X i) := by
  fin_cases i <;> simp [crd, emb]

/-- A finite puzzle: what the two kinds of probes tell about a cell on a known line. -/
lemma puzzle {K : Type*} {σ : K → K} (h1 : ∀ x, σ x ≠ x) (h2 : ∀ x, σ (σ x) = x)
    {a b c t t' : ZMod 3} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) {x x' : K}
    (e1 : ∀ q, (x = q ∧ t = a ∨ σ x = q ∧ t = b) ↔ (x' = q ∧ t' = a ∨ σ x' = q ∧ t' = b))
    (e2 : ∀ q, (x = q ∧ t = b ∨ σ x = q ∧ t = c) ↔ (x' = q ∧ t' = b ∨ σ x' = q ∧ t' = c)) :
    t = t' ∧ x = x' := by
  have all : ∀ a b c t : ZMod 3, a ≠ b → b ≠ c → a ≠ c → t = a ∨ t = b ∨ t = c := by decide
  have i1 := h1 x; have i2 := h1 x'; have i3 := h2 x; have i4 := h2 x'
  have f1 := e1 x; have f2 := e1 (σ x); have f3 := e1 x'; have f4 := e1 (σ x')
  have g1 := e2 x; have g2 := e2 (σ x); have g3 := e2 x'; have g4 := e2 (σ x')
  clear e1 e2
  rcases all a b c t ab bc ac with rfl | rfl | rfl <;>
    rcases all _ _ _ t' ab bc ac with rfl | rfl | rfl <;>
    simp_all [ab.symm, bc.symm, ac.symm, i1.symm, i2.symm] <;> grind

/-- A cell with one coordinate on the special lines. -/
lemma other (X : G3 k × G3 k) (i : Fin 3) {a : ZMod 3} (h : crd X i = (0, a, 0)) :
    crd X (i + 2) = (-(crd X (i + 1)).1, -a - (crd X (i + 1)).2.1, -(crd X (i + 1)).2.2) := by
  have s := crd_sum X
  have s' : crd X i + crd X (i + 1) + crd X (i + 2) = 0 := by
    fin_cases i
    · exact s
    · rw [← s]; change crd X 1 + crd X 2 + crd X 0 = _; abel
    · rw [← s]; change crd X 2 + crd X 0 + crd X 1 = _; abel
  have : crd X (i + 2) = -crd X i - crd X (i + 1) := by rw [← sub_eq_zero, ← s']; abel
  rw [this, h]
  exact Prod.ext (by simp) (Prod.ext rfl (by simp))

lemma near_big (s : (Fin k → ZMod 3) → ZMod 3) (s1 : ∀ w, s (-w) = -s w) (X : G3 k × G3 k) (i : Fin 3)
    {a : ZMod 3} (h : crd X i = (0, a, 0)) (c : ZMod 3) (q : ZMod 3 × (Fin k → ZMod 3)) (q0 : q.2 ≠ 0) :
    near (big s c q) X ↔
      ((crd X (i + 1)).2 = q ∧ (crd X (i + 1)).1 = (c + z3 (i + 1)) * s (crd X (i + 1)).2.2 ∨
       (-a - (crd X (i + 1)).2.1, -(crd X (i + 1)).2.2) = q ∧
        (crd X (i + 1)).1 = (c + z3 (i + 2)) * s (crd X (i + 1)).2.2) := by
  have o := other X i h
  have ex : near (big s c q) X ↔ crd X i = crd (big s c q) i ∨ crd X (i + 1) = crd (big s c q) (i + 1) ∨
      crd X (i + 2) = crd (big s c q) (i + 2) := by
    constructor
    · rintro ⟨j, hj⟩
      have : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
      rcases this i j with rfl | rfl | rfl <;> simp [hj]
    · rintro (h | h | h) <;> exact ⟨_, h⟩
  rw [ex, o, h, crd_big, crd_big, crd_big]
  obtain ⟨f, b, w⟩ := crd X (i + 1)
  obtain ⟨b', w'⟩ := q
  simp only [Prod.mk.injEq] at *
  have n : ∀ x y z : ZMod 3, -x = y * -z ↔ x = y * z := by decide
  constructor
  · rintro (⟨_, _, e⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩)
    · exact (q0 e.symm).elim
    · exact .inl ⟨⟨e2, e3⟩, by rw [e1, e3]⟩
    · refine .inr ⟨⟨e2, e3⟩, ?_⟩
      rw [← e3, s1] at e1; exact (n _ _ _).mp e1
  · rintro (⟨⟨e2, e3⟩, e1⟩ | ⟨⟨e2, e3⟩, e1⟩)
    · exact .inr (.inl ⟨by rw [← e3]; exact e1, e2, e3⟩)
    · refine .inr (.inr ⟨?_, e2, e3⟩)
      rw [← e3, s1]; exact (n _ _ _).mpr e1

/-- Labels of the lines outside the small table. -/
abbrev Key (k : ℕ) := {q : ZMod 3 × (Fin k → ZMod 3) // q.2 ≠ 0}

/-- The label of the other line through a cell. -/
def turn (a : ZMod 3) (q : Key k) : Key k := ⟨(-a - q.1.1, -q.1.2), neg_ne_zero.mpr q.2⟩

/-- **The last round.** -/
lemma last (k : ℕ) : ∃ S : Finset (G3 k × G3 k), S.card ≤ 2 * 3 ^ (k + 1) + 2 ∧
    ∀ X Y : G3 k × G3 k, (∃ i a, crd X i = (0, a, 0)) → (∃ i a, crd Y i = (0, a, 0)) →
      (∀ p ∈ S, (X = p ↔ Y = p) ∧ (near p X ↔ near p Y)) → X = Y := by
  classical
  obtain ⟨s, s1, s2⟩ := exists_odd k
  let Q : Finset (ZMod 3 × (Fin k → ZMod 3)) := univ ×ˢ (univ.erase 0)
  have cQ : Q.card = 3 * (3 ^ k - 1) := by simp [Q, ZMod.card]
  let E : Finset (G3 k × G3 k) := (small.map fun X => (emb k X.1, emb k X.2)).toFinset
  have cE : E.card ≤ 8 := (List.toFinset_card_le _).trans (by simp [small])
  refine ⟨E ∪ (Q.image (big s 0) ∪ Q.image (big s 1)), ?_, ?_⟩
  · have := card_union_le E (Q.image (big s 0) ∪ Q.image (big s 1))
    have := card_union_le (Q.image (big s 0)) (Q.image (big s 1))
    have := card_image_le (s := Q) (f := big s 0)
    have := card_image_le (s := Q) (f := big s 1)
    have := Nat.one_le_pow k 3 (by norm_num)
    rw [pow_succ]
    omega
  rintro X Y ⟨i, a, hi⟩ ⟨j, b, hj⟩ H
  have HE : ∀ p ∈ small, (X = (emb k p.1, emb k p.2) ↔ Y = (emb k p.1, emb k p.2)) ∧
      (near (emb k p.1, emb k p.2) X ↔ near (emb k p.1, emb k p.2) Y) := fun p hp =>
    H _ (mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
  have HB : ∀ c : ZMod 3, c = 0 ∨ c = 1 → ∀ q : ZMod 3 × (Fin k → ZMod 3), q.2 ≠ 0 →
      (near (big s c q) X ↔ near (big s c q) Y) := fun c hc q hq => by
    refine (H _ (mem_union_right _ ?_)).2
    have : q ∈ Q := by simp [Q, hq]
    rcases hc with rfl | rfl
    · exact mem_union_left _ (mem_image_of_mem _ this)
    · exact mem_union_right _ (mem_image_of_mem _ this)
  -- a cell outside the small table sees some probe of the two kinds
  have see : ∀ (Z : G3 k × G3 k) (i : Fin 3) (a : ZMod 3), crd Z i = (0, a, 0) → (crd Z (i + 1)).2.2 ≠ 0 →
      ∃ c : ZMod 3, (c = 0 ∨ c = 1) ∧ ∃ q : ZMod 3 × (Fin k → ZMod 3), q.2 ≠ 0 ∧ near (big s c q) Z := by
    intro Z i a h w0
    have t0 : s (crd Z (i + 1)).2.2 ≠ 0 := fun e => w0 (s2 _ e)
    have key : ∀ (i : Fin 3) (f t : ZMod 3), t ≠ 0 → f = (0 + z3 (i + 1)) * t ∨
        f = (0 + z3 (i + 2)) * t ∨ f = (1 + z3 (i + 2)) * t := by decide
    rcases key i (crd Z (i + 1)).1 _ t0 with e | e | e
    · exact ⟨0, .inl rfl, (crd Z (i + 1)).2, w0, (near_big s s1 Z i h 0 _ w0).mpr (.inl ⟨rfl, e⟩)⟩
    · exact ⟨0, .inl rfl, (-a - (crd Z (i + 1)).2.1, -(crd Z (i + 1)).2.2), neg_ne_zero.mpr w0,
        (near_big s s1 Z i h 0 _ (neg_ne_zero.mpr w0)).mpr (.inr ⟨rfl, e⟩)⟩
    · exact ⟨1, .inr rfl, (-a - (crd Z (i + 1)).2.1, -(crd Z (i + 1)).2.2), neg_ne_zero.mpr w0,
        (near_big s s1 Z i h 1 _ (neg_ne_zero.mpr w0)).mpr (.inr ⟨rfl, e⟩)⟩
  -- and a cell of the small table sees none
  have tri : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
  have zero : ∀ (Z : G3 k × G3 k) (i : Fin 3) (a : ZMod 3), crd Z i = (0, a, 0) → (crd Z (i + 1)).2.2 = 0 →
      ∀ j, (crd Z j).2.2 = 0 := by
    intro Z i a h w0 j
    rcases tri i j with rfl | rfl | rfl
    · rw [h]
    · exact w0
    · rw [other Z i h, w0]; simp
  have blind : ∀ (Z : G3 k × G3 k), (∀ j, (crd Z j).2.2 = 0) → ∀ c q, q.2 ≠ 0 → ¬ near (big s c q) Z := by
    rintro Z h c q q0 ⟨j, hj⟩
    rw [crd_big] at hj
    exact q0 (by rw [← h j, hj])
  by_cases wX : (crd X (i + 1)).2.2 = 0
  · have zX := zero X i a hi wX
    have wY : (crd Y (j + 1)).2.2 = 0 := by
      by_contra w
      obtain ⟨c, hc, q, q0, hq⟩ := see Y j b hj w
      exact blind X zX c q q0 ((HB c hc q q0).mpr hq)
    have zY := zero Y j b hj wY
    -- both cells come from the small table
    have pull : ∀ Z : G3 k × G3 k, (∀ j, (crd Z j).2.2 = 0) →
        ∃ z : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3), Z = (emb k z.1, emb k z.2) := fun Z h =>
      ⟨((Z.1.1, Z.1.2.1), (Z.2.1, Z.2.2.1)),
        Prod.ext (Prod.ext rfl (Prod.ext rfl (h 0))) (Prod.ext rfl (Prod.ext rfl (h 1)))⟩
    obtain ⟨x, rfl⟩ := pull X zX
    obtain ⟨y, rfl⟩ := pull Y zY
    have inj : Function.Injective (emb k) := fun u v e => by
      simp only [emb, Prod.mk.injEq] at e; exact Prod.ext e.1 e.2.1
    have inj2 : ∀ u v : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3),
        (emb k u.1, emb k u.2) = (emb k v.1, emb k v.2) ↔ u = v := fun u v =>
      ⟨fun e => Prod.ext (inj (Prod.mk.inj e).1) (inj (Prod.mk.inj e).2), fun e => by rw [e]⟩
    have nn : ∀ u v : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3),
        near (emb k u.1, emb k u.2) (emb k v.1, emb k v.2) ↔ near u v := fun u v => by
      simp only [near, crd_emb, inj.eq_iff]
    have := small_cells x y ⟨i, by rw [crd_emb] at hi; exact congrArg Prod.fst hi⟩
      ⟨j, by rw [crd_emb] at hj; exact congrArg Prod.fst hj⟩ fun p hp => by
        have := HE p hp
        rwa [inj2, inj2, nn, nn] at this
    rw [this]
  · have wY : (crd Y (j + 1)).2.2 ≠ 0 := fun w => by
      obtain ⟨c, hc, q, q0, hq⟩ := see X i a hi wX
      exact blind Y (zero Y j b hj w) c q q0 ((HB c hc q q0).mp hq)
    -- the small probes tell the line
    have line : ∀ (Z : G3 k × G3 k) (i : Fin 3) (a : ZMod 3), crd Z i = (0, a, 0) →
        (crd Z (i + 1)).2.2 ≠ 0 → ∀ p : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3),
        near (emb k p.1, emb k p.2) Z ↔ crd p i = (0, a) := by
      intro Z i a h w p
      constructor
      · rintro ⟨j, hj⟩
        rw [crd_emb] at hj
        rcases tri i j with rfl | rfl | rfl
        · rw [h] at hj
          simp only [emb, Prod.mk.injEq] at hj
          exact Prod.ext hj.1.symm hj.2.1.symm
        · exact (w (by rw [hj]; rfl)).elim
        · rw [other Z i h] at hj
          exact (w (neg_eq_zero.mp (congrArg (fun x => x.2.2) hj))).elim
      · intro e
        exact ⟨i, by rw [crd_emb, e, h]; rfl⟩
    obtain ⟨rfl, rfl⟩ := small_lines i j a b fun p hp => by
      rw [← line X i a hi wX p, ← line Y j b hj wY p]; exact (HE p hp).2
    -- the other probes tell the place on it
    have tX : s (crd X (i + 1)).2.2 ≠ 0 := fun e => wX (s2 _ e)
    have tY : s (crd Y (i + 1)).2.2 ≠ 0 := fun e => wY (s2 _ e)
    have mv : ∀ f c t : ZMod 3, t ≠ 0 → (f = c * t ↔ f * t = c) := by decide
    have c12 : ∀ i : Fin 3, (1 : ZMod 3) + z3 (i + 1) = 0 + z3 (i + 2) := by
      decide
    have df : ∀ i : Fin 3, (0 : ZMod 3) + z3 (i + 1) ≠ 0 + z3 (i + 2) ∧
        (0 : ZMod 3) + z3 (i + 2) ≠ 1 + z3 (i + 2) ∧
        (0 : ZMod 3) + z3 (i + 1) ≠ 1 + z3 (i + 2) := by decide
    have key : ∀ c : ZMod 3, c = 0 ∨ c = 1 → ∀ q : Key k, _ ↔ _ := fun c hc q =>
      (near_big s s1 X i hi c q.1 q.2).symm.trans ((HB c hc q.1 q.2).trans (near_big s s1 Y i hj c q.1 q.2))
    obtain ⟨e1, e2⟩ := puzzle (K := Key k) (σ := turn a)
      (fun q e => by
        have : -q.1.2 = q.1.2 := congrArg (fun z : Key k => z.1.2) e
        refine q.2 (funext fun l => ?_)
        have h3 : ∀ x : ZMod 3, -x = x → x = 0 := by decide
        exact h3 _ (congrFun this l))
      (fun q => Subtype.ext (Prod.ext (by simp [turn]) (by simp [turn])))
      (df i).1 (df i).2.1 (df i).2.2
      (x := ⟨(crd X (i + 1)).2, wX⟩) (x' := ⟨(crd Y (i + 1)).2, wY⟩)
      (t := (crd X (i + 1)).1 * s (crd X (i + 1)).2.2) (t' := (crd Y (i + 1)).1 * s (crd Y (i + 1)).2.2)
      (fun q => by
        have := key 0 (.inl rfl) q
        rw [mv _ _ _ tX, mv _ _ _ tX, mv _ _ _ tY, mv _ _ _ tY] at this
        simpa only [Subtype.ext_iff, turn] using this)
      (fun q => by
        have := key 1 (.inr rfl) q
        rw [mv _ _ _ tX, mv _ _ _ tX, mv _ _ _ tY, mv _ _ _ tY, c12] at this
        simpa only [Subtype.ext_iff, turn] using this)
    have e3 : (crd X (i + 1)).2 = (crd Y (i + 1)).2 := congrArg Subtype.val e2
    have e4 : (crd X (i + 1)).1 = (crd Y (i + 1)).1 := by
      rw [e3] at e1; exact mul_right_cancel₀ tY e1
    have e5 : crd X (i + 1) = crd Y (i + 1) := Prod.ext e4 e3
    refine crd_ext fun j => ?_
    rcases tri i j with rfl | rfl | rfl
    · rw [hi, hj]
    · exact e5
    · rw [other X i hi, other Y i hj, e5]

end Ternary
end MetricDimension
