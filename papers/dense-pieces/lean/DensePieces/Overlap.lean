import DensePieces.OddCount
/-! # How many vertices a Petersen graph and a copy of `U` can share

Let `f` and `g` be induced copies of `H₁` and `H₂` in a graph without triangles and 4-cycles. If a vertex `z` of `H₁` is
not in the common part, two common vertices that have `z` as their common neighbour have no common neighbour in `H₂`. A
short search, done by the Lean kernel, shows that this leaves at most 7 common vertices for the Petersen graph and `U`,
and at most 12 for two different copies of `U`. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option Elab.async false
namespace DensePieces
namespace Overlap
open FiveGraphs OddRow

/-- A finite graph on `0, …, n-1` as rows of bits: neighbours, vertices that are not adjacent, and those at distance at
least three. -/
structure Rows where
  n : ℕ
  B : List ℕ
  C : List ℕ
  F : List ℕ

/-- Where `v` may go when `u` is at `x` and the vertices of `D` are missing. -/
def sel (A R : Rows) (D u v x : ℕ) : ℕ :=
  if (A.B.getD u 0).testBit v then R.B.getD x 0
  else if (A.B.getD u 0 &&& A.B.getD v 0 &&& D) = 0 then R.C.getD x 0 else R.F.getD x 0

/-- `true` if the vertices in the list cannot all be placed. -/
def srch (A R : Rows) (D : ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | v :: t, acc =>
    let c := acc.foldl (fun c p => c &&& sel A R D p.1 v p.2) (2 ^ R.n - 1)
    (List.range R.n).all fun w => !c.testBit w || srch A R D t ((v, w) :: acc)

theorem testBit_foldl (h : ℕ × ℕ → ℕ) (w : ℕ) : ∀ (l : List (ℕ × ℕ)) (c : ℕ), c.testBit w = true →
    (∀ p ∈ l, (h p).testBit w = true) → (l.foldl (fun c p => c &&& h p) c).testBit w = true
  | [], c, hc, _ => hc
  | p :: l, c, hc, hl => by
    rw [List.foldl_cons]
    refine testBit_foldl h w l _ ?_ fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [Nat.testBit_and, hc, hl p List.mem_cons_self]; rfl

/-- If the search succeeds there is no placement. -/
theorem srch_sound {A R : Rows} {D : ℕ} {σ : ℕ → ℕ} : ∀ (t : List ℕ) (acc : List (ℕ × ℕ)), srch A R D t acc = true →
    (∀ p ∈ acc, σ p.1 = p.2) → (∀ v ∈ t, σ v < R.n) → t.Nodup → (∀ v ∈ t, ∀ p ∈ acc, p.1 ≠ v) →
    (∀ p ∈ acc, ∀ v ∈ t, (sel A R D p.1 v (σ p.1)).testBit (σ v) = true) →
    (∀ u ∈ t, ∀ v ∈ t, u ≠ v → (sel A R D u v (σ u)).testBit (σ v) = true) → False
  | [], acc, h, _, _, _, _, _, _ => by simp [srch] at h
  | v :: t, acc, h, h1, h2, h3, h4, h5, h6 => by
    rw [srch] at h
    have hv := h2 v List.mem_cons_self
    have h7 := List.all_eq_true.1 h (σ v) (List.mem_range.2 hv)
    rw [testBit_foldl (fun p => sel A R D p.1 v p.2) (σ v) acc _ (by rw [Nat.testBit_two_pow_sub_one]; simpa using hv)
      (fun p hp => by have := h5 p hp v List.mem_cons_self; rwa [h1 p hp] at this)] at h7
    have h8 : srch A R D t ((v, σ v) :: acc) = true := by simpa using h7
    have h9 := List.nodup_cons.1 h3
    refine srch_sound t _ h8 ?_ (fun w hw => h2 w (List.mem_cons_of_mem _ hw)) h9.2 ?_ ?_
      (fun u hu w hw => h6 u (List.mem_cons_of_mem _ hu) w (List.mem_cons_of_mem _ hw))
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      exacts [rfl, h1 p hp]
    · intro w hw p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · rintro rfl; exact h9.1 hw
      · exact h4 w (List.mem_cons_of_mem _ hw) p hp
    · intro p hp w hw
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h6 v List.mem_cons_self w (List.mem_cons_of_mem _ hw) (by rintro rfl; exact h9.1 hw)
      · exact h5 p hp w (List.mem_cons_of_mem _ hw)

/-- The rows describe the graph `H`. -/
structure Fits {n : ℕ} (A : Rows) (H : SimpleGraph (Fin n)) : Prop where
  n_eq : A.n = n
  adj : ∀ i j : Fin n, (A.B.getD i.1 0).testBit j.1 = true ↔ H.Adj i j
  non : ∀ i j : Fin n, i ≠ j → ¬ H.Adj i j → (A.C.getD i.1 0).testBit j.1 = true
  far : ∀ i j : Fin n, i ≠ j → ¬ H.Adj i j → (∀ m, ¬ (H.Adj i m ∧ H.Adj j m)) → (A.F.getD i.1 0).testBit j.1 = true
  low : ∀ i : Fin n, ∀ m, (A.B.getD i.1 0).testBit m = true → m < n

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- **The bridge.** If the vertices of `H₁` other than `i, j` cannot be placed in `H₂`, then no two induced copies have
exactly these vertices in common. -/
theorem no_common (hG : Five G k) {n m : ℕ} {H₁ : SimpleGraph (Fin n)} {H₂ : SimpleGraph (Fin m)} {A R : Rows}
    (hA : Fits A H₁) (hR : Fits R H₂) (f : H₁ ↪g G) (g : H₂ ↪g G) (i j : Fin n) (D : ℕ)
    (hD : ∀ z, D.testBit z = true → z = i.1 ∨ z = j.1)
    {t : List ℕ} (ht : t.Nodup) (ht' : ∀ v ∈ t, v < n ∧ (v ≠ i.1 ∨ D = 0) ∧ (v ≠ j.1 ∨ D = 0)) (hs : srch A R D t [] = true)
    (hi : D ≠ 0 → f i ∉ Set.range g ∧ f j ∉ Set.range g)
    (h : ∀ v : Fin n, (v ≠ i ∨ D = 0) → (v ≠ j ∨ D = 0) → f v ∈ Set.range g) : False := by
  classical
  let σ : ℕ → ℕ := fun v => if hv : ∃ h : v < n, f ⟨v, h⟩ ∈ Set.range g then (hv.2.choose : Fin m).1 else 0
  have hσ : ∀ v ∈ t, ∃ (a : v < n) (x : Fin m), σ v = x.1 ∧ g x = f ⟨v, a⟩ := by
    intro v hv
    have hv := ht' v hv
    have h1 : ∃ a : v < n, f ⟨v, a⟩ ∈ Set.range g := ⟨hv.1, h _ (hv.2.1.imp_left fun a e => a (congrArg Fin.val e)) (hv.2.2.imp_left fun a e => a (congrArg Fin.val e))⟩
    refine ⟨hv.1, h1.2.choose, ?_, h1.2.choose_spec⟩
    simp only [σ]; rw [dite_eq_left h1]
  refine srch_sound (σ := σ) _ _ hs (by simp) ?_ ht (by simp) (by simp) ?_
  · intro v hv
    obtain ⟨-, x, h1, -⟩ := hσ v hv
    rw [h1, hR.n_eq]; exact x.2
  · intro u hu v hv uv
    obtain ⟨au, x, h1, h2⟩ := hσ u hu
    obtain ⟨av, y, h3, h4⟩ := hσ v hv
    have uv' : (⟨u, au⟩ : Fin n) ≠ ⟨v, av⟩ := fun e => uv (congrArg Fin.val e)
    have xy : x ≠ y := by rintro rfl; exact uv' (f.injective (h2.symm.trans h4))
    have tr : H₂.Adj x y ↔ H₁.Adj ⟨u, au⟩ ⟨v, av⟩ := by
      rw [← g.map_rel_iff, ← f.map_rel_iff]; exact iff_of_eq (by rw [h2, h4])
    rw [h1, h3, sel]
    by_cases c1 : (A.B.getD u 0).testBit v = true
    · rw [ite_eq_left c1]
      exact (hR.adj x y).2 (tr.2 ((hA.adj ⟨u, au⟩ ⟨v, av⟩).1 c1))
    · rw [ite_eq_right c1]
      have c2 : ¬ H₁.Adj ⟨u, au⟩ ⟨v, av⟩ := fun e => c1 ((hA.adj ⟨u, au⟩ ⟨v, av⟩).2 e)
      have c3 : ¬ H₂.Adj x y := fun e => c2 (tr.1 e)
      by_cases c4 : (A.B.getD u 0 &&& A.B.getD v 0 &&& D) = 0
      · rw [ite_eq_left c4]; exact hR.non x y xy c3
      · rw [ite_eq_right c4]
        refine hR.far x y xy c3 ?_
        rintro w ⟨w1, w2⟩
        obtain ⟨z, hz⟩ := Nat.exists_testBit_of_ne_zero c4
        rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hz
        obtain ⟨⟨z1, z2⟩, z3⟩ := hz
        have zn : z < n := hA.low ⟨u, au⟩ z z1
        have e1 := (hA.adj ⟨u, au⟩ ⟨z, zn⟩).1 z1
        have e2 := (hA.adj ⟨v, av⟩ ⟨z, zn⟩).1 z2
        have e3 : f ⟨z, zn⟩ = g w := by
          refine hG.uniq (p := f ⟨u, au⟩) (q := f ⟨v, av⟩) (fun e => uv' (f.injective e)) (f.map_rel_iff.2 e1.symm) (f.map_rel_iff.2 e2.symm) ?_ ?_
          · rw [← h2]; exact g.map_rel_iff.2 w1.symm
          · rw [← h4]; exact g.map_rel_iff.2 w2.symm
        have D0 : D ≠ 0 := by rintro rfl; simp at z3
        rcases hD z z3 with e | e
        · exact (hi D0).1 ⟨w, by rw [← e3]; exact congrArg f (Fin.ext e)⟩
        · exact (hi D0).2 ⟨w, by rw [← e3]; exact congrArg f (Fin.ext e)⟩

/-- The rows of `FiveGraphs.petersen`. -/
def pR : Rows := ⟨10, [50, 69, 138, 276, 521, 385, 770, 548, 104, 208], [972, 952, 881, 739, 486, 606, 189, 347, 663, 303], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
theorem pR_fits : Fits pR FiveGraphs.petersen where
  n_eq := rfl
  adj := by decide +kernel
  non := by decide +kernel
  far := by decide +kernel
  low := by
    intro i m h
    by_contra hm
    have h1 : pR.B.getD i.1 0 < 2 ^ m := lt_of_lt_of_le ((by decide +kernel : ∀ i : Fin 10, pR.B.getD i.1 0 < 2 ^ 10) i) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1] at h; exact absurd h (by decide)

/-- The rows of `OddRow.U`. -/
def uR : Rows := ⟨15, [1058, 2117, 4234, 8468, 16904, 385, 770, 548, 104, 208, 12289, 24578, 17412, 3080, 6160], [31708, 30648, 28529, 24291, 15847, 32350, 31933, 32091, 32407, 32047, 19454, 6141, 11259, 21495, 10223], [16920, 16, 0, 1, 1059, 30736, 29696, 27648, 23552, 15361, 976, 928, 864, 736, 481]⟩
theorem uR_fits : Fits uR OddRow.U where
  n_eq := rfl
  adj := by decide +kernel
  non := by decide +kernel
  far := by decide +kernel
  low := by
    intro i m h
    by_contra hm
    have h1 : uR.B.getD i.1 0 < 2 ^ m := lt_of_lt_of_le ((by decide +kernel : ∀ i : Fin 15, uR.B.getD i.1 0 < 2 ^ 15) i) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1] at h; exact absurd h (by decide)

/-- The rows of `OddRow.U₁`. -/
def uR₁ : Rows := ⟨15, [1058, 2117, 4234, 8468, 16904, 385, 770, 548, 104, 1232, 12801, 24578, 17412, 3080, 6160], [31708, 30648, 28529, 24291, 15847, 32350, 31933, 32091, 32407, 31023, 18942, 6141, 11259, 21495, 10223], [16408, 16, 0, 1, 35, 30736, 28672, 26624, 23552, 2048, 256, 928, 352, 224, 481]⟩
theorem uR₁_fits : Fits uR₁ OddRow.U₁ where
  n_eq := rfl
  adj := by decide +kernel
  non := by decide +kernel
  far := by decide +kernel
  low := by
    intro i m h
    by_contra hm
    have h1 : uR₁.B.getD i.1 0 < 2 ^ m := lt_of_lt_of_le ((by decide +kernel : ∀ i : Fin 15, uR₁.B.getD i.1 0 < 2 ^ 15) i) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1] at h; exact absurd h (by decide)

/-- The rows of `OddRow.U₂`. -/
def uR₂ : Rows := ⟨15, [1058, 2117, 4234, 8468, 16904, 16769, 770, 548, 104, 1232, 12801, 24578, 17412, 3080, 6192], [31708, 30648, 28529, 24291, 15847, 15966, 31933, 32091, 32407, 31023, 18942, 6141, 11259, 21495, 10191], [24, 16, 0, 1, 3, 8192, 28672, 10240, 7168, 2048, 256, 896, 320, 224, 64]⟩
theorem uR₂_fits : Fits uR₂ OddRow.U₂ where
  n_eq := rfl
  adj := by decide +kernel
  non := by decide +kernel
  far := by decide +kernel
  low := by
    intro i m h
    by_contra hm
    have h1 : uR₂.B.getD i.1 0 < 2 ^ m := lt_of_lt_of_le ((by decide +kernel : ∀ i : Fin 15, uR₂.B.getD i.1 0 < 2 ^ 15) i) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1] at h; exact absurd h (by decide)

/-- An entry `(i, j, t)`: with `i` and `j` missing, place the others in the order `t`. -/
def good (A R : Rows) (e : ℕ × ℕ × List ℕ) : Bool :=
  decide (e.2.2.Nodup ∧ ∀ v ∈ e.2.2, v < A.n ∧ v ≠ e.1 ∧ v ≠ e.2.1) && srch A R (2 ^ e.1 ||| 2 ^ e.2.1) e.2.2 []

/-- Every pair `i ≤ j` has an entry. -/
def covers (n : ℕ) (T : List (ℕ × ℕ × List ℕ)) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => decide (j < i) || T.any fun e => e.1 == i && e.2.1 == j

/-- **If the table is good, two copies never miss just one or two vertices.** -/
theorem miss_three (hG : Five G k) {n m : ℕ} {H₁ : SimpleGraph (Fin n)} {H₂ : SimpleGraph (Fin m)} {A R : Rows}
    (hA : Fits A H₁) (hR : Fits R H₂) {T : List (ℕ × ℕ × List ℕ)} (h1 : T.all (good A R) = true) (h2 : covers n T = true)
    (f : H₁ ↪g G) (g : H₂ ↪g G) :
    (Finset.univ.image f ∩ Finset.univ.image g).card + 3 ≤ n ∨ Finset.univ.image f ⊆ Finset.univ.image g := by
  classical
  set M : Finset (Fin n) := Finset.univ.filter fun i => f i ∉ Finset.univ.image g with hM
  have mM : ∀ i, i ∈ M ↔ f i ∉ Set.range g := by intro i; simp [hM]
  have cM : (Finset.univ.image f ∩ Finset.univ.image g).card + M.card = n := by
    have e : Finset.univ.image f ∩ Finset.univ.image g = (Finset.univ.filter fun i => f i ∈ Finset.univ.image g).image f := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, h, rfl⟩
      · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, rfl⟩, h⟩
    rw [e, Finset.card_image_of_injective _ f.injective, hM, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have two : ∀ i j : Fin n, i.1 ≤ j.1 → M = {i, j} → False := by
    intro i j ij e
    have c1 := List.all_eq_true.1 (List.all_eq_true.1 h2 i.1 (List.mem_range.2 i.2)) j.1 (List.mem_range.2 j.2)
    rw [Bool.or_eq_true, decide_eq_true_eq] at c1
    obtain ⟨⟨a, b, t⟩, hT, hab⟩ := List.any_eq_true.1 (c1.resolve_left (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    have g1 := List.all_eq_true.1 h1 _ hT
    rw [good, Bool.and_eq_true, decide_eq_true_eq] at g1
    obtain ⟨⟨g2, g3⟩, g4⟩ := g1
    refine no_common hG hA hR f g i j _ ?_ g2 (fun v hv => ?_) g4 (fun _ => ⟨(mM i).1 (by simp [e]), (mM j).1 (by simp [e])⟩) ?_
    · intro z hz
      rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow] at hz
      simp at hz; omega
    · obtain ⟨g5, g6, g7⟩ := g3 v hv
      exact ⟨hA.n_eq ▸ g5, .inl g6, .inl g7⟩
    · have D0 : 2 ^ i.1 ||| 2 ^ j.1 ≠ 0 := by
        intro h0
        have h3 := congrArg (fun x => x.testBit i.1) h0
        simp [Nat.testBit_or, Nat.testBit_two_pow] at h3
      intro v hv hv'
      by_contra h3
      have h4 := (mM v).2 h3
      rw [e] at h4
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with h4 | h4
      exacts [hv.resolve_right D0 h4, hv'.resolve_right D0 h4]
  rcases lt_or_ge 2 M.card with h | h
  · left; omega
  right
  have c : M.card = 0 := by
    by_contra h0
    have : M.card = 1 ∨ M.card = 2 := by omega
    rcases this with h3 | h3
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h3
      exact two i i le_rfl (by rw [hi]; simp)
    · obtain ⟨i, j, -, hij⟩ := Finset.card_eq_two.1 h3
      rcases le_total i.1 j.1 with h4 | h4
      · exact two i j h4 hij
      · exact two j i h4 (by rw [hij, Finset.pair_comm])
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  by_contra h3
  have : i ∈ M := by simp only [hM, Finset.mem_filter, Finset.mem_univ, true_and]; exact h3
  rw [Finset.card_eq_zero.1 c] at this
  simp at this

/-- The same when no vertex is missing. -/
theorem not_inside (hG : Five G k) {n m : ℕ} {H₁ : SimpleGraph (Fin n)} {H₂ : SimpleGraph (Fin m)} {A R : Rows}
    (hA : Fits A H₁) (hR : Fits R H₂) (i : Fin n) {t : List ℕ} (ht : t.Nodup) (ht' : ∀ v ∈ t, v < n) (hs : srch A R 0 t [] = true)
    (f : H₁ ↪g G) (g : H₂ ↪g G) : ¬ Finset.univ.image f ⊆ Finset.univ.image g := by
  intro h
  refine no_common hG hA hR f g i i 0 (by simp) ht (fun v hv => ⟨ht' v hv, .inr rfl, .inr rfl⟩) hs (by simp) fun v _ _ => ?_
  obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem f (Finset.mem_univ v)))
  exact ⟨w, hw⟩

def tabP : List (ℕ × ℕ × List ℕ) := [(0, 0, [1, 5, 4, 3, 2, 8, 6, 9, 7]), (1, 1, [6, 2, 0, 5, 7, 8, 9, 4, 3]), (2, 2, [7, 1, 3, 4, 9, 0, 6, 5, 8]), (3, 3, [4, 2, 8, 6, 9, 1, 0, 5, 7]), (4, 4, [3, 0, 9, 7, 2, 1, 5, 8, 6]), (5, 5, [0, 7, 8, 1, 2, 3, 6, 4, 9]), (6, 6, [1, 8, 9, 0, 4, 3, 5, 7, 2]), (7, 7, [2, 9, 5, 6, 1, 0, 4, 3, 8]), (8, 8, [5, 6, 3, 4, 9, 7, 0, 2, 1]), (9, 9, [7, 4, 6, 8, 5, 0, 1, 3, 2]), (0, 1, [2, 3, 8, 6, 4, 5, 7, 9]), (0, 2, [7, 3, 1, 4, 5, 8, 6, 9]), (0, 3, [2, 1, 4, 8, 5, 6, 7, 9]), (0, 4, [9, 6, 8, 3, 1, 2, 5, 7]), (0, 5, [1, 2, 3, 4, 7, 9, 8, 6]), (0, 6, [5, 4, 1, 9, 8, 3, 2, 7]), (0, 7, [2, 9, 5, 1, 4, 6, 8, 3]), (0, 8, [6, 1, 5, 3, 4, 2, 9, 7]), (0, 9, [1, 6, 4, 5, 7, 8, 2, 3]), (1, 2, [3, 4, 9, 7, 0, 5, 8, 6]), (1, 3, [4, 8, 2, 6, 0, 9, 5, 7]), (1, 4, [0, 6, 2, 9, 3, 7, 5, 8]), (1, 5, [6, 8, 0, 2, 7, 3, 4, 9]), (1, 6, [0, 4, 3, 2, 9, 8, 7, 5]), (1, 7, [9, 6, 2, 5, 0, 8, 4, 3]), (1, 8, [5, 0, 6, 2, 3, 4, 9, 7]), (1, 9, [2, 0, 6, 4, 7, 5, 8, 3]), (2, 3, [4, 9, 6, 8, 7, 1, 5, 0]), (2, 4, [9, 0, 3, 1, 7, 5, 8, 6]), (2, 5, [1, 3, 7, 8, 0, 6, 4, 9]), (2, 6, [9, 8, 1, 3, 7, 4, 5, 0]), (2, 7, [3, 8, 6, 1, 9, 5, 4, 0]), (2, 8, [5, 7, 3, 6, 1, 9, 0, 4]), (2, 9, [7, 3, 1, 6, 4, 0, 8, 5]), (3, 4, [8, 6, 1, 2, 0, 9, 7, 5]), (3, 5, [8, 0, 7, 2, 4, 1, 9, 6]), (3, 6, [4, 2, 8, 1, 9, 7, 0, 5]), (3, 7, [4, 9, 2, 8, 5, 0, 1, 6]), (3, 8, [2, 1, 0, 4, 5, 6, 9, 7]), (3, 9, [6, 7, 4, 2, 8, 1, 5, 0]), (4, 5, [7, 8, 0, 3, 9, 2, 1, 6]), (4, 6, [8, 1, 9, 0, 3, 2, 7, 5]), (4, 7, [2, 5, 9, 0, 3, 8, 6, 1]), (4, 8, [6, 5, 3, 0, 9, 7, 1, 2]), (4, 9, [0, 5, 8, 3, 6, 7, 2, 1]), (5, 6, [7, 8, 0, 1, 9, 4, 2, 3]), (5, 7, [9, 4, 3, 2, 8, 6, 0, 1]), (5, 8, [3, 2, 1, 6, 7, 9, 0, 4]), (5, 9, [8, 0, 7, 4, 6, 3, 2, 1]), (6, 7, [5, 8, 9, 1, 2, 3, 0, 4]), (6, 8, [9, 4, 0, 1, 3, 5, 7, 2]), (6, 9, [8, 3, 2, 1, 4, 7, 0, 5]), (7, 8, [9, 2, 5, 6, 3, 1, 4, 0]), (7, 9, [2, 1, 0, 5, 6, 4, 8, 3]), (8, 9, [5, 3, 6, 7, 4, 2, 0, 1])]
theorem tabP_good : tabP.all (good pR uR) = true := by decide +kernel
theorem tabP_covers : covers 10 tabP = true := by decide +kernel
theorem allP : srch pR uR 0 [5, 7, 8, 3, 2, 0, 4, 9, 1, 6] [] = true := by decide +kernel
def tabP₁ : List (ℕ × ℕ × List ℕ) := [(0, 0, [4, 1, 5, 6, 9, 8, 7, 2, 3]), (1, 1, [6, 2, 0, 3, 4, 8, 5, 9, 7]), (2, 2, [7, 3, 1, 5, 0, 4, 9, 8, 6]), (3, 3, [4, 2, 8, 9, 6, 1, 7, 5, 0]), (4, 4, [0, 3, 9, 7, 5, 2, 8, 6, 1]), (5, 5, [8, 7, 0, 2, 3, 1, 4, 9, 6]), (6, 6, [9, 1, 8, 2, 3, 7, 5, 4, 0]), (7, 7, [5, 2, 9, 4, 0, 3, 8, 1, 6]), (8, 8, [3, 5, 6, 1, 2, 7, 9, 0, 4]), (9, 9, [4, 7, 6, 5, 0, 1, 8, 2, 3]), (0, 1, [6, 9, 7, 2, 5, 4, 8, 3]), (0, 2, [1, 5, 4, 7, 3, 8, 9, 6]), (0, 3, [4, 8, 5, 1, 2, 6, 7, 9]), (0, 4, [5, 7, 2, 1, 3, 9, 6, 8]), (0, 5, [7, 9, 6, 8, 4, 1, 3, 2]), (0, 6, [1, 9, 4, 5, 8, 3, 2, 7]), (0, 7, [5, 2, 9, 1, 4, 3, 8, 6]), (0, 8, [6, 3, 5, 1, 4, 2, 7, 9]), (0, 9, [4, 7, 6, 5, 1, 8, 2, 3]), (1, 2, [6, 8, 5, 0, 3, 7, 4, 9]), (1, 3, [4, 8, 2, 6, 0, 9, 7, 5]), (1, 4, [0, 2, 3, 6, 9, 7, 5, 8]), (1, 5, [8, 7, 0, 6, 2, 3, 4, 9]), (1, 6, [2, 0, 4, 3, 8, 5, 7, 9]), (1, 7, [6, 0, 2, 5, 9, 8, 3, 4]), (1, 8, [5, 6, 3, 2, 0, 4, 7, 9]), (1, 9, [2, 0, 6, 4, 7, 3, 8, 5]), (2, 3, [4, 8, 6, 9, 7, 1, 5, 0]), (2, 4, [0, 9, 3, 7, 1, 5, 8, 6]), (2, 5, [0, 7, 1, 8, 3, 4, 9, 6]), (2, 6, [8, 9, 1, 7, 3, 5, 0, 4]), (2, 7, [3, 8, 6, 1, 5, 9, 4, 0]), (2, 8, [7, 1, 3, 6, 5, 0, 9, 4]), (2, 9, [1, 3, 7, 4, 6, 8, 0, 5]), (3, 4, [9, 7, 5, 0, 2, 8, 1, 6]), (3, 5, [8, 7, 0, 4, 2, 9, 1, 6]), (3, 6, [9, 1, 8, 4, 2, 7, 5, 0]), (3, 7, [2, 4, 8, 9, 5, 0, 1, 6]), (3, 8, [6, 1, 0, 5, 2, 7, 4, 9]), (3, 9, [8, 2, 4, 6, 7, 5, 0, 1]), (4, 5, [8, 7, 0, 9, 3, 6, 2, 1]), (4, 6, [9, 8, 3, 1, 0, 2, 7, 5]), (4, 7, [9, 5, 2, 0, 3, 1, 8, 6]), (4, 8, [9, 0, 3, 5, 6, 1, 2, 7]), (4, 9, [0, 3, 1, 2, 6, 7, 8, 5]), (5, 6, [9, 8, 1, 7, 0, 2, 4, 3]), (5, 7, [9, 2, 6, 1, 8, 3, 4, 0]), (5, 8, [6, 1, 2, 3, 0, 7, 9, 4]), (5, 9, [8, 7, 6, 4, 0, 3, 1, 2]), (6, 7, [2, 5, 9, 8, 1, 0, 3, 4]), (6, 8, [5, 0, 4, 3, 9, 1, 2, 7]), (6, 9, [1, 0, 5, 8, 4, 7, 2, 3]), (7, 8, [6, 5, 9, 2, 3, 1, 0, 4]), (7, 9, [2, 3, 8, 5, 4, 0, 6, 1]), (8, 9, [4, 7, 6, 5, 3, 0, 2, 1])]
theorem tabP₁_good : tabP₁.all (good pR uR₁) = true := by decide +kernel
theorem tabP₁_covers : covers 10 tabP₁ = true := by decide +kernel
theorem allP₁ : srch pR uR₁ 0 [5, 0, 8, 6, 1, 2, 3, 7, 9, 4] [] = true := by decide +kernel
def tabP₂ : List (ℕ × ℕ × List ℕ) := [(0, 0, [1, 4, 5, 6, 8, 3, 2, 9, 7]), (1, 1, [6, 2, 0, 4, 3, 8, 9, 5, 7]), (2, 2, [3, 1, 7, 6, 9, 8, 4, 5, 0]), (3, 3, [8, 4, 2, 0, 5, 7, 9, 1, 6]), (4, 4, [9, 3, 0, 1, 2, 6, 7, 8, 5]), (5, 5, [8, 7, 0, 4, 3, 9, 6, 1, 2]), (6, 6, [9, 8, 1, 0, 4, 5, 3, 7, 2]), (7, 7, [9, 2, 5, 4, 3, 8, 0, 6, 1]), (8, 8, [5, 6, 3, 2, 1, 0, 4, 9, 7]), (9, 9, [6, 7, 4, 3, 8, 5, 2, 1, 0]), (0, 1, [2, 6, 9, 7, 5, 8, 4, 3]), (0, 2, [1, 7, 3, 4, 5, 8, 6, 9]), (0, 3, [8, 2, 4, 5, 1, 6, 9, 7]), (0, 4, [3, 9, 6, 8, 5, 7, 2, 1]), (0, 5, [7, 8, 9, 6, 2, 1, 3, 4]), (0, 6, [9, 8, 1, 4, 5, 7, 3, 2]), (0, 7, [9, 2, 5, 1, 4, 3, 6, 8]), (0, 8, [1, 4, 5, 3, 6, 9, 2, 7]), (0, 9, [6, 7, 4, 1, 5, 2, 3, 8]), (1, 2, [0, 6, 4, 9, 5, 7, 8, 3]), (1, 3, [8, 4, 2, 0, 6, 9, 5, 7]), (1, 4, [2, 6, 0, 9, 3, 8, 7, 5]), (1, 5, [0, 7, 8, 2, 6, 3, 9, 4]), (1, 6, [8, 9, 7, 5, 0, 4, 3, 2]), (1, 7, [6, 2, 0, 9, 5, 8, 3, 4]), (1, 8, [2, 0, 6, 5, 3, 7, 9, 4]), (1, 9, [4, 6, 0, 7, 2, 5, 3, 8]), (2, 3, [4, 8, 0, 5, 7, 9, 6, 1]), (2, 4, [0, 3, 9, 1, 7, 6, 5, 8]), (2, 5, [8, 0, 7, 1, 3, 6, 4, 9]), (2, 6, [7, 3, 1, 8, 9, 5, 4, 0]), (2, 7, [5, 9, 0, 4, 3, 8, 6, 1]), (2, 8, [3, 5, 6, 7, 1, 9, 4, 0]), (2, 9, [4, 6, 7, 3, 1, 0, 5, 8]), (3, 4, [0, 9, 6, 1, 2, 7, 5, 8]), (3, 5, [2, 8, 4, 0, 7, 9, 6, 1]), (3, 6, [8, 9, 1, 2, 4, 0, 7, 5]), (3, 7, [2, 9, 4, 8, 6, 5, 0, 1]), (3, 8, [4, 2, 9, 7, 6, 1, 5, 0]), (3, 9, [8, 2, 4, 6, 7, 5, 0, 1]), (4, 5, [8, 7, 0, 9, 3, 6, 2, 1]), (4, 6, [9, 0, 3, 1, 8, 5, 7, 2]), (4, 7, [5, 2, 9, 3, 0, 1, 6, 8]), (4, 8, [3, 6, 5, 9, 0, 7, 1, 2]), (4, 9, [3, 0, 1, 2, 6, 8, 5, 7]), (5, 6, [9, 1, 8, 7, 0, 2, 3, 4]), (5, 7, [0, 8, 4, 3, 9, 6, 1, 2]), (5, 8, [7, 2, 0, 1, 9, 6, 4, 3]), (5, 9, [0, 8, 7, 6, 4, 1, 2, 3]), (6, 7, [9, 2, 5, 8, 1, 3, 4, 0]), (6, 8, [5, 3, 0, 4, 9, 7, 1, 2]), (6, 9, [8, 1, 3, 2, 4, 7, 0, 5]), (7, 8, [6, 3, 5, 2, 9, 1, 0, 4]), (7, 9, [6, 4, 3, 8, 5, 0, 1, 2]), (8, 9, [6, 4, 3, 5, 7, 2, 0, 1])]
theorem tabP₂_good : tabP₂.all (good pR uR₂) = true := by decide +kernel
theorem tabP₂_covers : covers 10 tabP₂ = true := by decide +kernel
theorem allP₂ : srch pR uR₂ 0 [3, 2, 8, 1, 6, 7, 9, 4, 0, 5] [] = true := by decide +kernel
def tabU : List (ℕ × ℕ × List ℕ) := [(0, 0, [10, 1, 5, 12, 2, 7, 8, 6, 9, 3, 13, 4, 11, 14]), (1, 1, [6, 2, 0, 11, 5, 8, 3, 13, 10, 7, 12, 9, 14, 4]), (2, 2, [7, 12, 3, 1, 4, 14, 9, 6, 8, 11, 13, 5, 10, 0]), (3, 3, [13, 4, 2, 8, 1, 11, 14, 6, 12, 10, 9, 0, 5, 7]), (4, 4, [9, 6, 8, 3, 14, 1, 11, 13, 2, 7, 5, 12, 10, 0]), (5, 5, [7, 8, 0, 10, 13, 3, 2, 12, 1, 11, 14, 4, 6, 9]), (6, 6, [9, 4, 1, 8, 3, 2, 7, 5, 0, 12, 10, 14, 13, 11]), (7, 7, [5, 9, 2, 6, 8, 1, 0, 3, 4, 13, 11, 14, 10, 12]), (8, 8, [3, 6, 5, 13, 7, 2, 1, 9, 11, 4, 14, 0, 10, 12]), (9, 9, [7, 6, 4, 1, 2, 3, 8, 5, 0, 13, 11, 10, 14, 12]), (10, 10, [13, 0, 12, 11, 14, 1, 2, 3, 4, 9, 6, 7, 5, 8]), (11, 11, [13, 1, 14, 6, 4, 3, 8, 9, 2, 7, 12, 5, 0, 10]), (12, 12, [14, 2, 10, 13, 3, 11, 4, 1, 0, 6, 9, 7, 5, 8]), (13, 13, [11, 10, 3, 1, 0, 2, 12, 14, 4, 6, 9, 7, 8, 5]), (14, 14, [4, 9, 12, 11, 2, 3, 13, 10, 7, 1, 0, 5, 6, 8]), (0, 1, [2, 3, 13, 11, 6, 8, 9, 7, 4, 5, 14, 10, 12]), (0, 2, [12, 1, 3, 7, 10, 5, 13, 8, 6, 11, 14, 4, 9]), (0, 3, [10, 1, 5, 11, 13, 2, 8, 7, 4, 14, 12, 6, 9]), (0, 4, [10, 1, 5, 2, 12, 7, 13, 11, 3, 14, 9, 6, 8]), (0, 5, [8, 6, 9, 7, 4, 3, 2, 1, 11, 13, 14, 12, 10]), (0, 6, [9, 8, 1, 5, 7, 2, 3, 4, 10, 12, 14, 13, 11]), (0, 7, [10, 1, 5, 2, 12, 9, 6, 8, 3, 4, 14, 11, 13]), (0, 8, [5, 3, 6, 1, 2, 7, 9, 4, 10, 13, 12, 14, 11]), (0, 9, [7, 4, 6, 8, 3, 2, 5, 1, 10, 12, 13, 11, 14]), (0, 10, [12, 14, 11, 13, 1, 2, 3, 4, 8, 6, 9, 7, 5]), (0, 11, [10, 5, 1, 13, 14, 12, 2, 7, 3, 8, 6, 9, 4]), (0, 12, [5, 10, 1, 2, 7, 14, 11, 13, 3, 8, 4, 9, 6]), (0, 13, [10, 3, 11, 1, 2, 12, 14, 4, 5, 7, 9, 6, 8]), (0, 14, [1, 5, 10, 11, 13, 12, 2, 3, 4, 8, 7, 9, 6]), (1, 2, [11, 0, 6, 13, 10, 8, 5, 3, 7, 12, 9, 14, 4]), (1, 3, [6, 11, 2, 0, 8, 13, 4, 14, 9, 7, 5, 10, 12]), (1, 4, [0, 11, 6, 2, 14, 12, 10, 9, 3, 13, 7, 5, 8]), (1, 5, [0, 11, 6, 2, 7, 8, 3, 13, 9, 10, 12, 14, 4]), (1, 6, [0, 10, 13, 11, 2, 12, 3, 14, 4, 8, 5, 7, 9]), (1, 7, [11, 6, 0, 2, 9, 5, 8, 3, 13, 4, 14, 10, 12]), (1, 8, [11, 6, 2, 0, 5, 3, 13, 10, 12, 7, 9, 4, 14]), (1, 9, [0, 2, 6, 11, 7, 5, 8, 3, 4, 14, 12, 10, 13]), (1, 10, [13, 12, 0, 2, 11, 14, 6, 3, 4, 9, 7, 8, 5]), (1, 11, [6, 8, 3, 2, 0, 5, 7, 9, 4, 10, 12, 14, 13]), (1, 12, [0, 11, 6, 2, 10, 14, 13, 3, 8, 4, 5, 7, 9]), (1, 13, [0, 2, 6, 11, 3, 10, 8, 5, 12, 7, 14, 4, 9]), (1, 14, [0, 6, 2, 11, 12, 10, 13, 3, 4, 9, 7, 8, 5]), (2, 3, [12, 7, 1, 5, 0, 10, 14, 11, 13, 4, 8, 6, 9]), (2, 4, [9, 14, 3, 12, 7, 1, 6, 8, 11, 5, 0, 13, 10]), (2, 5, [3, 1, 12, 7, 8, 0, 6, 9, 4, 10, 13, 14, 11]), (2, 6, [8, 9, 1, 7, 3, 12, 4, 5, 14, 11, 0, 13, 10]), (2, 7, [12, 1, 3, 4, 14, 11, 13, 10, 0, 6, 8, 9, 5]), (2, 8, [5, 3, 6, 1, 7, 9, 12, 0, 10, 4, 13, 11, 14]), (2, 9, [3, 1, 7, 12, 6, 4, 8, 5, 14, 11, 0, 10, 13]), (2, 10, [7, 1, 3, 12, 13, 0, 11, 14, 5, 4, 9, 8, 6]), (2, 11, [7, 12, 3, 1, 14, 13, 4, 9, 10, 6, 8, 5, 0]), (2, 12, [7, 3, 1, 9, 6, 4, 8, 5, 0, 14, 11, 13, 10]), (2, 13, [3, 7, 12, 1, 10, 11, 0, 5, 8, 6, 9, 14, 4]), (2, 14, [12, 7, 1, 3, 4, 11, 13, 9, 6, 8, 5, 10, 0]), (3, 4, [13, 2, 8, 11, 1, 6, 9, 14, 12, 7, 5, 0, 10]), (3, 5, [0, 8, 7, 2, 1, 6, 9, 4, 13, 11, 10, 12, 14]), (3, 6, [4, 9, 8, 2, 1, 13, 7, 11, 14, 12, 5, 0, 10]), (3, 7, [5, 9, 2, 8, 4, 13, 6, 1, 0, 10, 12, 11, 14]), (3, 8, [13, 4, 2, 9, 7, 11, 14, 1, 12, 6, 10, 0, 5]), (3, 9, [13, 4, 2, 8, 6, 7, 1, 5, 11, 14, 12, 10, 0]), (3, 10, [13, 4, 8, 2, 12, 14, 11, 1, 0, 5, 7, 9, 6]), (3, 11, [13, 8, 4, 2, 1, 14, 12, 6, 10, 0, 5, 9, 7]), (3, 12, [8, 13, 2, 4, 10, 14, 11, 1, 6, 0, 5, 9, 7]), (3, 13, [8, 5, 7, 2, 4, 9, 6, 1, 0, 14, 12, 10, 11]), (3, 14, [13, 4, 8, 2, 12, 11, 10, 1, 0, 5, 6, 7, 9]), (4, 5, [3, 14, 9, 12, 2, 7, 8, 6, 1, 0, 10, 11, 13]), (4, 6, [8, 1, 9, 3, 2, 7, 5, 0, 14, 12, 10, 11, 13]), (4, 7, [9, 5, 2, 3, 8, 6, 1, 0, 14, 11, 13, 12, 10]), (4, 8, [9, 6, 3, 5, 7, 2, 1, 0, 14, 11, 13, 10, 12]), (4, 9, [14, 12, 2, 3, 7, 1, 11, 13, 6, 8, 5, 0, 10]), (4, 10, [13, 0, 12, 14, 11, 1, 3, 2, 9, 7, 6, 5, 8]), (4, 11, [13, 1, 14, 3, 2, 12, 10, 0, 9, 6, 8, 5, 7]), (4, 12, [14, 10, 2, 3, 13, 11, 1, 0, 9, 7, 5, 8, 6]), (4, 13, [9, 3, 14, 11, 10, 12, 2, 7, 1, 0, 5, 6, 8]), (4, 14, [12, 10, 13, 11, 3, 2, 1, 0, 8, 6, 5, 7, 9]), (5, 6, [0, 7, 8, 1, 9, 2, 3, 4, 11, 14, 13, 12, 10]), (5, 7, [8, 6, 1, 0, 9, 2, 3, 4, 11, 14, 12, 10, 13]), (5, 8, [3, 2, 1, 6, 0, 7, 9, 4, 14, 11, 12, 10, 13]), (5, 9, [7, 0, 8, 6, 1, 2, 3, 4, 12, 10, 14, 13, 11]), (5, 10, [0, 7, 8, 3, 2, 1, 6, 12, 13, 11, 9, 14, 4]), (5, 11, [13, 14, 1, 0, 10, 12, 2, 3, 4, 7, 8, 9, 6]), (5, 12, [10, 2, 14, 3, 4, 13, 11, 1, 0, 8, 7, 6, 9]), (5, 13, [7, 0, 8, 2, 1, 6, 9, 3, 10, 11, 4, 12, 14]), (5, 14, [4, 11, 12, 3, 2, 1, 13, 10, 0, 7, 8, 6, 9]), (6, 7, [9, 8, 1, 2, 5, 3, 4, 0, 10, 12, 14, 13, 11]), (6, 8, [1, 2, 7, 9, 3, 5, 4, 0, 11, 13, 10, 12, 14]), (6, 9, [1, 0, 5, 8, 7, 2, 3, 4, 13, 10, 11, 14, 12]), (6, 10, [12, 13, 0, 14, 11, 1, 2, 3, 4, 8, 9, 5, 7]), (6, 11, [9, 1, 8, 5, 7, 0, 2, 3, 4, 13, 14, 12, 10]), (6, 12, [8, 1, 9, 0, 5, 7, 2, 3, 4, 14, 10, 11, 13]), (6, 13, [1, 8, 9, 7, 5, 2, 3, 0, 11, 10, 4, 12, 14]), (6, 14, [12, 11, 4, 1, 2, 3, 13, 10, 0, 9, 8, 5, 7]), (7, 8, [9, 6, 5, 2, 3, 4, 1, 0, 13, 11, 14, 12, 10]), (7, 9, [6, 8, 3, 4, 5, 2, 1, 0, 10, 12, 13, 11, 14]), (7, 10, [2, 9, 5, 6, 8, 1, 0, 3, 4, 13, 12, 14, 11]), (7, 11, [13, 14, 1, 12, 2, 10, 3, 4, 0, 5, 9, 8, 6]), (7, 12, [2, 5, 9, 0, 1, 6, 8, 3, 4, 10, 14, 13, 11]), (7, 13, [2, 9, 5, 0, 1, 6, 8, 3, 4, 10, 11, 12, 14]), (7, 14, [9, 5, 2, 8, 3, 4, 6, 1, 0, 11, 12, 10, 13]), (8, 9, [4, 7, 6, 5, 3, 2, 1, 0, 12, 14, 11, 13, 10]), (8, 10, [13, 12, 0, 2, 1, 3, 11, 14, 4, 5, 6, 9, 7]), (8, 11, [13, 1, 14, 6, 3, 4, 2, 9, 12, 7, 5, 0, 10]), (8, 12, [5, 3, 6, 13, 9, 7, 4, 2, 1, 10, 0, 14, 11]), (8, 13, [6, 5, 3, 9, 4, 7, 2, 1, 0, 10, 11, 12, 14]), (8, 14, [12, 11, 4, 9, 6, 1, 2, 3, 7, 5, 0, 13, 10]), (9, 10, [13, 0, 12, 3, 2, 1, 11, 14, 4, 7, 6, 5, 8]), (9, 11, [6, 4, 7, 8, 3, 2, 5, 1, 0, 14, 13, 10, 12]), (9, 12, [4, 6, 7, 8, 5, 3, 2, 1, 0, 10, 14, 11, 13]), (9, 13, [3, 10, 11, 14, 12, 2, 1, 0, 4, 6, 7, 8, 5]), (9, 14, [6, 7, 4, 3, 2, 1, 8, 5, 0, 12, 11, 13, 10]), (10, 11, [1, 0, 13, 14, 12, 2, 3, 4, 7, 5, 9, 8, 6]), (10, 12, [14, 11, 1, 2, 0, 13, 3, 4, 9, 6, 8, 5, 7]), (10, 13, [0, 1, 2, 12, 3, 11, 14, 4, 6, 8, 9, 5, 7]), (10, 14, [13, 11, 12, 4, 3, 2, 1, 0, 8, 5, 6, 9, 7]), (11, 12, [14, 1, 13, 10, 2, 0, 3, 4, 6, 9, 7, 5, 8]), (11, 13, [1, 2, 12, 14, 10, 0, 3, 4, 5, 8, 7, 6, 9]), (11, 14, [13, 10, 0, 1, 12, 2, 3, 4, 6, 8, 9, 7, 5]), (12, 13, [14, 2, 10, 3, 11, 1, 4, 0, 7, 9, 6, 8, 5]), (12, 14, [11, 13, 3, 4, 2, 1, 10, 0, 5, 8, 6, 7, 9]), (13, 14, [11, 12, 4, 3, 10, 2, 1, 0, 8, 6, 9, 7, 5])]
theorem tabU_good : tabU.all (good uR uR) = true := by decide +kernel
theorem tabU_covers : covers 15 tabU = true := by decide +kernel
end Overlap

open Overlap in
/-- **A Petersen graph and an induced `U` share at most 7 vertices.** -/
theorem petersen_U_overlap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hgirth : 5 ≤ G.egirth) (f : FiveGraphs.petersen ↪g G) (g : OddRow.U ↪g G) :
    (Finset.univ.image f ∩ Finset.univ.image g).card ≤ 7 := by
  have hG := Five.of_girth hreg hgirth
  have h := (miss_three hG pR_fits uR_fits tabP_good tabP_covers f g).resolve_right
    (not_inside hG pR_fits uR_fits 0 (by decide) (by decide) allP f g)
  omega

open Overlap in
/-- **The same for `U` with one further edge.** -/
theorem petersen_U₁_overlap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hgirth : 5 ≤ G.egirth) (f : FiveGraphs.petersen ↪g G) (g : OddRow.U₁ ↪g G) :
    (Finset.univ.image f ∩ Finset.univ.image g).card ≤ 7 := by
  have hG := Five.of_girth hreg hgirth
  have h := (miss_three hG pR_fits uR₁_fits tabP₁_good tabP₁_covers f g).resolve_right
    (not_inside hG pR_fits uR₁_fits 0 (by decide) (by decide) allP₁ f g)
  omega

open Overlap in
/-- **The same for `U` with two further edges.** -/
theorem petersen_U₂_overlap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hgirth : 5 ≤ G.egirth) (f : FiveGraphs.petersen ↪g G) (g : OddRow.U₂ ↪g G) :
    (Finset.univ.image f ∩ Finset.univ.image g).card ≤ 7 := by
  have hG := Five.of_girth hreg hgirth
  have h := (miss_three hG pR_fits uR₂_fits tabP₂_good tabP₂_covers f g).resolve_right
    (not_inside hG pR_fits uR₂_fits 0 (by decide) (by decide) allP₂ f g)
  omega

open Overlap in
/-- **Two induced copies of `U` share at most 12 vertices, or have the same 15 vertices.** -/
theorem U_overlap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hgirth : 5 ≤ G.egirth) (f g : OddRow.U ↪g G) :
    (Finset.univ.image f ∩ Finset.univ.image g).card ≤ 12 ∨ Finset.univ.image f = Finset.univ.image g := by
  have hG := Five.of_girth hreg hgirth
  rcases miss_three hG uR_fits uR_fits tabU_good tabU_covers f g with h | h
  · left; omega
  · right
    refine Finset.eq_of_subset_of_card_le h ?_
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_image_of_injective _ g.injective]
end DensePieces
