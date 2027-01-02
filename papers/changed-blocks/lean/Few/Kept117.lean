import Few.Kept129
import Few.Miss47
import Few.Cert117

/-!
# 47 kept branches: 117 common neighbourhoods are enough

Among the changed traces take one, `b`, that meets the most common traces. The certificate of `Cert117`
shows that it meets at most 86. The eigenvalue bound then leaves at most 116 common traces.
-/

namespace Kept

open Finset One
open Form hiding sqs offs ins enum mem_enum
open scoped Classical

/-! ### Lists of counts -/

theorem dot_range (f : Lin) (g : ℕ → ℤ) (m k : ℕ) (h : f.length ≤ m) :
    dot f ((List.range' k m).map g) = ∑ i ∈ range m, f.getD i 0 * g (k + i) := by
  induction m generalizing f k with
  | zero => simp
  | succ m ih =>
    cases f with
    | nil => simp
    | cons a f =>
      rw [List.range'_succ, List.map_cons, dot_cons, ih f (k + 1) (by simpa using h), sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
      rw [add_comm]; congr 1
      exact sum_congr rfl fun i _ => by rw [show k + 1 + i = k + (i + 1) by ring]

/-- The value of a list of eleven numbers at a class. -/
def at' (f : Lin) (a : ℕ) : ℤ := f.getD a 0

theorem at_had (f g : Lin) (a : ℕ) : at' (had f g) a = at' f a * at' g a := by
  unfold at'
  induction f generalizing g a with
  | nil => simp [had]
  | cons x f ih =>
    cases g with
    | nil => simp [had]
    | cons y g => cases a with
      | zero => simp [had]
      | succ a => simpa [had] using ih g a

theorem len_had (f g : Lin) : (had f g).length ≤ f.length := by
  induction f generalizing g with
  | nil => simp [had]
  | cons x f ih => cases g with
    | nil => simp [had]
    | cons y g => simpa [had] using ih g

theorem mev_msum (l : List Mat) (y : Lin) : mev (msum l) y y = (l.map fun M => mev M y y).sum := by
  induction l with
  | nil => simp [msum]
  | cons M l ih => simp [msum, mev_add, ih]

theorem sqs_eq (v : Lin) (l : List Lin) : sqs v l = (l.map fun f => dot f v * dot f v).sum := by
  induction l with
  | nil => rfl
  | cons f l ih => simp [sqs, ih]

theorem mem_enum (l : List ℕ) (k s : ℕ) (v : List ℕ) (h : v.length = l.length) (hk : v.sum = k)
    (hs : (List.zipWith (· * ·) v l).sum = s) : v.map (fun n : ℕ => (n : ℤ)) ∈ One.enum l k s := by
  induction l generalizing k s v with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 h
    simp at hk hs; simp [One.enum, ← hk, ← hs]
  | cons a l ih =>
    match v, h with
    | n :: v, h =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.sum_cons, List.zipWith_cons_cons] at hk hs
      simp only [One.enum, List.mem_flatMap, List.mem_range, List.map_cons]
      refine ⟨n, by omega, ?_⟩
      rw [if_pos (by omega)]
      exact List.mem_map.2 ⟨_, ih (k - n) (s - n * a) v h (by omega) (by omega), rfl⟩

/-- What the certificate uses. `o` is the size of a trace and `cl` its class. -/
structure Pat47 (X L : Type*) [Fintype X] [Fintype L] where
  I : X → L → Prop
  b : Finset L
  o : X → ℕ
  cl : X → ℕ
  o_eq : ∀ x, o x = #{p ∈ b | I x p}
  cl_lt : ∀ x, cl x < 11
  o_cl : ∀ x, (o x : ℤ) = at' sz (cl x)
  size : ∀ x, #{p | I x p} = 47
  cardX : Fintype.card X = 560
  cardb : #b = 47
  cardL : Fintype.card L = 2632
  thr : ∀ p, #{x | I x p} = 10
  inb : ∀ p ∈ b, ∑ x with I x p, o x = 56
  offb : ∀ p ∉ b, ∑ x with I x p, o x ≤ 9
  com : ∀ p, #{x | I x p ∧ 9 ≤ cl x} ≤ 4 ∨ #{x | I x p ∧ 9 ≤ cl x} = 10
  miss : ∑ p ∈ bᶜ, (9 - ((∑ x with I x p, o x : ℕ) : ℤ)) * (8 - ((∑ x with I x p, o x : ℕ) : ℤ)) ≤ 4916
  spec : ∀ z : X → ℤ, 448 * ∑ p, (∑ x with I x p, z x) ^ 2 ≤ 25200 * ∑ x, z x ^ 2 + 331 * (∑ x, z x) ^ 2
  many : 87 ≤ #{x | cl x = 10}
  ratio : 331 * #{x | cl x = 9} ≤ 117 * #{x | cl x = 10}

namespace Pat47

variable {X L : Type*} [Fintype X] [Fintype L] (S : Pat47 X L)

/-- How many traces of each class are in a set. -/
noncomputable def cnt (s : Finset X) : Lin := (List.range' 0 11).map fun a => (#{x ∈ s | S.cl x = a} : ℤ)

theorem sum_at (s : Finset X) (f : Lin) (hf : f.length ≤ 11) : ∑ x ∈ s, at' f (S.cl x) = dot f (S.cnt s) := by
  rw [cnt, dot_range f _ 11 0 hf, ← sum_fiberwise_of_maps_to (g := S.cl) (t := range 11)
    (fun x _ => mem_range.2 (S.cl_lt x))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2] : ∀ x ∈ {x ∈ s | S.cl x = a}, at' f (S.cl x) = at' f a)]
  simp [at', mul_comm]

noncomputable def pr (p : L) : Lin := S.cnt {x | S.I x p}
noncomputable def xs : Lin := S.cnt univ

theorem sum_in (z : X → ℤ) : ∑ p ∈ S.b, ∑ x with S.I x p, z x = ∑ x, (S.o x : ℤ) * z x := by
  simp_rw [sum_filter]; rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, ← S.o_eq, nsmul_eq_mul]

theorem sum_all (z : X → ℤ) : ∑ p, ∑ x with S.I x p, z x = ∑ x, 47 * z x := by
  simp_rw [sum_filter]; rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, S.size, nsmul_eq_mul]; norm_num

theorem sum_off (z : X → ℤ) : ∑ p ∈ S.bᶜ, ∑ x with S.I x p, z x = ∑ x, (47 - (S.o x : ℤ)) * z x := by
  have h := sum_compl_add_sum S.b fun p => ∑ x with S.I x p, z x
  rw [S.sum_all, S.sum_in] at h
  simp_rw [sub_mul, sum_sub_distrib]; linarith

theorem dot_sz (p : L) : dot sz (S.pr p) = ((∑ x with S.I x p, S.o x : ℕ) : ℤ) := by
  rw [pr, ← S.sum_at _ sz (by decide)]; push_cast
  exact sum_congr rfl fun x _ => (S.o_cl x).symm

theorem sub47_at (x : X) : (47 - (S.o x : ℤ)) = at' sub47 (S.cl x) := by
  rw [S.o_cl]; have := S.cl_lt x
  interval_cases S.cl x <;> rfl

theorem off_A : ∑ p ∈ S.bᶜ, dot A (S.pr p) = dot (had sub47 A) S.xs := by
  have h := S.sum_off fun x => at' A (S.cl x)
  simp_rw [S.sub47_at, ← at_had] at h
  rw [S.sum_at _ _ ((len_had _ _).trans (by decide))] at h
  rw [← xs] at h
  rw [← h]; exact sum_congr rfl fun p _ => (S.sum_at _ A (by decide)).symm

theorem in_B : ∑ p ∈ S.b, dot B (S.pr p) = dot (had sz B) S.xs := by
  have h := S.sum_in fun x => at' B (S.cl x)
  simp_rw [S.o_cl, ← at_had] at h
  rw [S.sum_at _ _ ((len_had _ _).trans (by decide))] at h
  rw [← xs] at h
  rw [← h]; exact sum_congr rfl fun p _ => (S.sum_at _ B (by decide)).symm

theorem spec_f (f : Lin) (hf : f.length ≤ 11) : 448 * ∑ p, dot f (S.pr p) * dot f (S.pr p) ≤
    25200 * dot (had f f) S.xs + 331 * (dot f S.xs * dot f S.xs) := by
  have h := S.spec fun x => at' f (S.cl x)
  simp_rw [sq, ← at_had] at h
  rw [S.sum_at _ _ hf, S.sum_at _ _ ((len_had _ _).trans hf)] at h
  simp_rw [S.sum_at _ _ hf] at h
  exact h

theorem spec_l (l : List Lin) (hl : ∀ f ∈ l, f.length ≤ 11) : 448 * ∑ p, sqs (S.pr p) l ≤
    (l.map fun f => 25200 * dot (had f f) S.xs + 331 * (dot f S.xs * dot f S.xs)).sum := by
  induction l with
  | nil => simp [sqs]
  | cons f l ih =>
    have h1 := S.spec_f f (hl f (by simp))
    have h2 := ih fun f hf => hl f (by simp [hf])
    simp only [sqs, sum_add_distrib, List.map_cons, List.sum_cons]; linarith

/-- The counts at a leaf as natural numbers. -/
noncomputable def nn (p : L) (a : ℕ) : ℕ := #{x | S.I x p ∧ S.cl x = a}

theorem pr_eq (p : L) : S.pr p = [(S.nn p 0 : ℤ), S.nn p 1, S.nn p 2, S.nn p 3, S.nn p 4, S.nn p 5, S.nn p 6, S.nn p 7,
    S.nn p 8, S.nn p 9, S.nn p 10] := by
  simp only [pr, cnt, filter_filter, nn]; rfl

theorem nn_sum (p : L) : S.nn p 0 + S.nn p 1 + S.nn p 2 + S.nn p 3 + S.nn p 4 + S.nn p 5 + S.nn p 6 + S.nn p 7 +
    S.nn p 8 + S.nn p 9 + S.nn p 10 = 10 := by
  have h := S.sum_at {x | S.I x p} [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide)
  rw [← pr, pr_eq, sum_congr rfl (g := fun _ => (1 : ℤ)) fun x _ => by
    have := S.cl_lt x; interval_cases S.cl x <;> rfl, sum_const, S.thr] at h
  simp only [dot_cons, dot_nil_left, nsmul_eq_mul, mul_one, one_mul] at h
  push_cast at h; omega

theorem nn_sz (p : L) : S.nn p 1 + 2 * S.nn p 2 + 3 * S.nn p 3 + 4 * S.nn p 4 + 5 * S.nn p 5 + 6 * S.nn p 6 +
    7 * S.nn p 7 + 8 * S.nn p 8 + S.nn p 10 = ∑ x with S.I x p, S.o x := by
  have h := S.dot_sz p
  rw [pr_eq] at h
  simp only [sz, dot_cons, dot_nil_left] at h
  zify; push_cast at h; linarith

theorem nn_com (p : L) : S.nn p 9 + S.nn p 10 = #{x | S.I x p ∧ 9 ≤ S.cl x} := by
  rw [nn, nn, ← card_union_of_disjoint (disjoint_filter.2 fun x _ h1 h2 => by omega), ← filter_or]
  congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
  have := S.cl_lt x
  constructor
  · rintro (h | h) <;> exact ⟨h.1, by omega⟩
  · rintro ⟨h1, h2⟩
    rcases (by omega : S.cl x = 9 ∨ S.cl x = 10) with h | h
    · exact .inl ⟨h1, h⟩
    · exact .inr ⟨h1, h⟩

theorem leaf_off (p : L) (hp : p ∉ S.b) :
    -448 * sqs (S.pr p) fs + dot A (S.pr p) + a0 - mu * ((9 - dot sz (S.pr p)) * (8 - dot sz (S.pr p))) ≤ 0 := by
  have hm : S.pr p ∈ offs := by
    unfold offs
    refine List.mem_flatMap.2 ⟨∑ x with S.I x p, S.o x, List.mem_range.2 (by have := S.offb p hp; omega), ?_⟩
    have := mem_enum [0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 1] 10 (∑ x with S.I x p, S.o x) [S.nn p 0, S.nn p 1, S.nn p 2,
      S.nn p 3, S.nn p 4, S.nn p 5, S.nn p 6, S.nn p 7, S.nn p 8, S.nn p 9, S.nn p 10] rfl
      (by have := S.nn_sum p; simp only [List.sum_cons, List.sum_nil]; omega)
      (by have := S.nn_sz p; simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil]; omega)
    rw [pr_eq]; exact this
  have h := List.all_eq_true.1 offs_ok _ hm
  simp only [offOk, Bool.or_eq_true, decide_eq_true_eq] at h
  refine h.resolve_left ?_
  have h1 := S.com p
  rw [← S.nn_com] at h1
  rw [pr_eq]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  omega

theorem leaf_in (p : L) (hp : p ∈ S.b) : -448 * sqs (S.pr p) fs + dot B (S.pr p) + b0 ≤ 0 := by
  have pos : ∀ x, S.I x p → 1 ≤ S.o x := fun x hx => by
    rw [S.o_eq]; exact card_pos.2 ⟨p, by simp [hp, hx]⟩
  have z : ∀ a, at' sz a = 0 → S.nn p a = 0 := fun a ha => by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ hx => ?_)
    have h1 := pos x hx.1
    have h2 := S.o_cl x
    rw [hx.2, ha] at h2; omega
  have z0 := z 0 rfl
  have z9 := z 9 rfl
  have h10 := S.nn_sum p
  have h56 := S.nn_sz p
  rw [S.inb p hp] at h56
  have hm : [(S.nn p 1 : ℤ), S.nn p 2, S.nn p 3, S.nn p 4, S.nn p 5, S.nn p 6, S.nn p 7, S.nn p 8, S.nn p 10] ∈ ins :=
    mem_enum [1, 2, 3, 4, 5, 6, 7, 8, 1] 10 56 [S.nn p 1, S.nn p 2, S.nn p 3, S.nn p 4, S.nn p 5, S.nn p 6, S.nn p 7,
      S.nn p 8, S.nn p 10] rfl (by simp only [List.sum_cons, List.sum_nil]; omega)
      (by simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil]; omega)
  have h := List.all_eq_true.1 ins_ok _ hm
  simp only [inOk, full, decide_eq_true_eq] at h
  rw [pr_eq, z0, z9]; exact_mod_cast h

/-- The vector `1, x₀, …, x₁₀`. -/
noncomputable def y : Lin := 1 :: S.xs

theorem dot_y (f : Lin) : dot (0 :: f) S.y = dot f S.xs := by simp [y]
theorem one_y : dot [1] S.y = 1 := by simp [y]

noncomputable def c (a : ℕ) : ℤ := #{x | S.cl x = a}

theorem xs_eq : S.xs = [S.c 0, S.c 1, S.c 2, S.c 3, S.c 4, S.c 5, S.c 6, S.c 7, S.c 8, S.c 9, S.c 10] := rfl

theorem c_nonneg (a : ℕ) : 0 ≤ S.c a := by simp [c]

theorem F_ok : ∀ f ∈ F, 0 ≤ dot f S.y := by
  have h := S.c_nonneg
  have h1 : (87 : ℤ) ≤ S.c 10 := by have := S.many; simp only [c]; exact_mod_cast this
  have h2 : 331 * S.c 9 ≤ 117 * S.c 10 := by have := S.ratio; simp only [c]; exact_mod_cast this
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6; have := h 7
  have := h 8; have := h 9
  simp only [F, List.forall_mem_cons, y, xs_eq, dot_cons, dot_nil_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> linarith

theorem getF (i : ℕ) : 0 ≤ dot (F.getD i []) S.y := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : F[i]? with _ | a
  · simp
  · exact S.F_ok a (List.mem_of_getElem? hi)

theorem E1_ok : dot E1 S.y = 0 := by
  have h := S.sum_at univ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide)
  rw [← xs, sum_congr rfl (g := fun _ => (1 : ℤ)) fun x _ => by
    have := S.cl_lt x; interval_cases S.cl x <;> rfl, sum_const, card_univ, S.cardX] at h
  simp only [E1, y, dot_cons]; simp only [xs_eq, dot_cons, dot_nil_left] at h ⊢; norm_num at h ⊢; linarith

theorem E2_ok : dot E2 S.y = 0 := by
  have h := S.sum_in fun _ => 1
  simp only [sum_const, S.thr, S.cardb, mul_one] at h
  rw [sum_congr rfl fun x _ => S.o_cl x, S.sum_at _ sz (by decide), ← xs] at h
  simp only [E2, y, dot_cons]; simp only [sz, xs_eq, dot_cons, dot_nil_left] at h ⊢; norm_num at h ⊢; linarith

theorem E3_ok : dot E3 S.y = 0 := by
  have h := S.sum_in fun x => (S.o x : ℤ)
  rw [sum_congr rfl (g := fun _ => (56 : ℤ)) fun p hp => by exact_mod_cast S.inb p hp, sum_const, S.cardb,
    sum_congr rfl (g := fun x => at' (had sz sz) (S.cl x)) fun x _ => by rw [at_had, ← S.o_cl],
    S.sum_at _ _ (by decide), ← xs] at h
  simp only [E3, y, dot_cons]; simp only [had, sz, xs_eq, dot_cons, dot_nil_left] at h ⊢; norm_num at h ⊢; linarith

theorem box : Box S.xs (List.replicate 11 560) := by
  have h1 : ∀ a, S.c a ≤ 560 := fun a => by
    have := card_le_univ (s := ({x | S.cl x = a} : Finset X))
    rw [S.cardX] at this; simp only [c]; exact_mod_cast this
  rw [xs_eq]
  repeat refine Box.cons (S.c_nonneg _) (h1 _) ?_
  exact Box.nil

include S in
/-- **There is no such pattern.** -/
theorem absurd : False := by
  have neg : mev T S.y S.y < 0 := (le_ub T S.box T_head).trans_lt T_neg
  have h1 := S.spec_l fs (by decide)
  have h2 := sum_le_sum fun p (hp : p ∈ S.bᶜ) => S.leaf_off p (mem_compl.1 hp)
  have h3 := sum_le_sum fun p (hp : p ∈ S.b) => S.leaf_in p hp
  have hbc : #S.bᶜ = 2585 := by rw [card_compl, S.cardL, S.cardb]
  have h4 := S.miss
  simp_rw [← S.dot_sz] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 mu_nonneg
  have h6 := sum_compl_add_sum S.b fun p => sqs (S.pr p) fs
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const_zero, hbc, S.cardb, S.off_A, S.in_B,
    nsmul_eq_mul] at h2 h3
  have n1 : 0 ≤ (N.map fun t => 2 * (t.2.2 * dot (F.getD t.1 []) S.y * dot (F.getD t.2.1 []) S.y)).sum := by
    refine List.sum_nonneg fun a ha => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (N_nonneg t ht) (S.getF _)) (S.getF _))
  have n2 : 0 ≤ (G.map fun g => 2 * (1 * dot g S.y * dot g S.y)).sum := by
    refine List.sum_nonneg fun a ha => ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 ha
    have := mul_self_nonneg (dot t S.y)
    linarith
  have n3 : (fs.map fun f => 2 * (25200 * dot (had f f) S.xs * 1) + 2 * (331 * dot f S.xs * dot f S.xs)).sum =
      2 * (fs.map fun f => 25200 * dot (had f f) S.xs + 331 * (dot f S.xs * dot f S.xs)).sum := by
    rw [← List.sum_map_mul_left]; congr 1
    exact List.map_congr_left fun f _ => by ring
  simp only [One.T, mev_add, mev_sy, mev_msum, List.map_map, Function.comp_def, S.dot_y, S.one_y, S.E1_ok, S.E2_ok,
    S.E3_ok] at neg
  rw [n3] at neg
  push_cast at h2 h3
  linarith

end Pat47

namespace Sys

variable {L X E X' E' : Type*} [Fintype L] [Fintype X] [Fintype E] [Fintype X'] [Fintype E']
  {J N : L → L → Prop}

/-- The eigenvalue bound without the branches. -/
theorem spec448 (S : Sys L X E J N 47) (T : S.Tight) (hE : Fintype.card E = 10)
    (hL : Fintype.card L = 2632) (z : X → ℤ) :
    448 * ∑ p, (∑ x with S.I x p, z x) ^ 2 ≤ 25200 * ∑ x, z x ^ 2 + 331 * (∑ x, z x) ^ 2 := by
  have h1 := S.spec47 T hE hL z
  have h2 : ∑ e, ∑ x with S.br x = e, z x = ∑ x, z x := by
    simp_rw [sum_filter]; rw [sum_comm]; simp
  have h3 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset E)) (f := fun e => ∑ x with S.br x = e, z x)
  rw [h2, card_univ, hE] at h3
  push_cast at h3
  linarith

/-- The number of common traces of `S'` that meet the trace `b` of `S`. -/
noncomputable def hits (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (b : X) : ℕ :=
  #{x | ¬ S.New S' x ∧ #{p ∈ S.tr b | S'.I x p} = 1}

theorem common_le (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) {b : X} (hb : S'.New S b) {x : X'}
    (hx : ¬ S.New S' x) : #{p ∈ S.tr b | S'.I x p} ≤ 1 := by
  simp only [New, not_forall, not_not] at hx
  obtain ⟨y, hy⟩ := hx
  have e : ({q ∈ S.tr b | S'.I x q} : Finset L) = S.tr b ∩ S.tr y := by rw [hy]; ext q; simp
  rw [e]
  exact S.meet_one (by rintro rfl; exact hb x hy.symm)

/-- Changed and common traces meet `b` in `470` pairs (trace, leaf) together. -/
theorem chg_hits (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (hE' : Fintype.card E' = 10) {b : X}
    (hb : S'.New S b) : ∑ p ∈ S.tr b, S.chg S' p + S.hits S' b = 470 := by
  have h1 : ∀ p, S.chg S' p + #{x | S'.I x p ∧ ¬ S.New S' x} = 10 := fun p => by
    have := card_filter_add_card_filter_not (s := ({x | S'.I x p} : Finset X')) (fun x => S.New S' x)
    rw [filter_filter, filter_filter, S'.through, hE'] at this
    exact this
  have h2 : ∑ p ∈ S.tr b, #{x | S'.I x p ∧ ¬ S.New S' x} = S.hits S' b := by
    have h3 := swap ({x | ¬ S.New S' x} : Finset X') (S.tr b) fun x p => S'.I x p
    simp_rw [filter_filter, and_comm (a := ¬ S.New S' _)] at h3
    rw [← h3, hits, ← filter_filter, card_filter]
    refine sum_congr rfl fun x hx => ?_
    have := S.common_le S' hb (mem_filter.1 hx).2
    split_ifs <;> omega
  have h3 := sum_congr (rfl : S.tr b = S.tr b) fun p _ => h1 p
  rw [sum_add_distrib, h2, sum_const, S.card_tr] at h3
  simpa using h3

/-- A trace of size 9 leaves room for only 74 common ones. -/
theorem nine_le (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (hE' : Fintype.card E' = 10) {b : X}
    (hb : S'.New S b) {x0 : X'} (h9 : 9 ≤ #(S.tr b ∩ S'.tr x0)) : S.hits S' b ≤ 74 := by
  have h0 := S.chg_hits S' hE' hb
  have hs : ∀ x, #(S.tr b ∩ S'.tr x) ≤ 9 := fun x => by have := S.overlap S' (hb x); omega
  have h1 := Few.sum_low (inter_subset_left : S.tr b ∩ S'.tr x0 ⊆ S.tr b) (S.chg S') 6 9 (fun p hp => by
      have h2 := S.sizes46 S' hb (p := p) (by simpa using (mem_inter.1 hp).1)
      have h3 : ∑ x with S'.I x p ∧ S.New S' x, (#(S.tr b ∩ S'.tr x) - 1) ≤ S.chg S' p * 8 := by
        simpa [chg] using sum_le_card_nsmul _ _ 8 fun x _ => (by have := hs x; omega : #(S.tr b ∩ S'.tr x) - 1 ≤ 8)
      omega) fun q hq => by
        simp only [mem_sdiff, mem_inter, mem_tr, not_and] at hq
        exact h9.trans (S.off_le S' hb hq.1 (hq.2 hq.1))
  have := hs x0
  rw [S.card_tr, (by omega : #(S.tr b ∩ S'.tr x0) = 9)] at h1
  omega

/-- The pattern at a changed trace with no trace of size 9. -/
noncomputable def pat47 (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (T : S.Tight) (T' : S'.Tight)
    (hE : Fintype.card E = 10) (hE' : Fintype.card E' = 10) (hL : Fintype.card L = 2632) (b : X)
    (hb : S'.New S b) (h8 : ∀ x, #(S.tr b ∩ S'.tr x) ≤ 8) (h87 : 87 ≤ S.hits S' b)
    (hr : 331 * #{x | ¬ S.New S' x} ≤ 448 * S.hits S' b) : Pat47 X' L :=
  have e : ∀ x, ({p ∈ S.tr b | S'.I x p} : Finset L) = S.tr b ∩ S'.tr x := fun x => by ext q; simp
  have o8 : ∀ x, #{p ∈ S.tr b | S'.I x p} ≤ 8 := fun x => e x ▸ h8 x
  have c9 : ∀ x, 9 ≤ (if S.New S' x then #{p ∈ S.tr b | S'.I x p} else 9 + #{p ∈ S.tr b | S'.I x p}) ↔
      ¬ S.New S' x := fun x => by
    have := o8 x
    split_ifs with h <;> simp [h] <;> omega
  have c10 : #{x | (if S.New S' x then #{p ∈ S.tr b | S'.I x p} else 9 + #{p ∈ S.tr b | S'.I x p}) = 10} =
      S.hits S' b := by
    rw [hits]; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
    have := o8 x
    split_ifs with h <;> simp [h] <;> omega
  { I := S'.I
    b := S.tr b
    o := fun x => #{p ∈ S.tr b | S'.I x p}
    cl := fun x => if S.New S' x then #{p ∈ S.tr b | S'.I x p} else 9 + #{p ∈ S.tr b | S'.I x p}
    o_eq := fun _ => rfl
    cl_lt := fun x => by
      have := o8 x
      split_ifs with h
      · omega
      · have := S.common_le S' hb h; omega
    o_cl := fun x => by
      have h1 := o8 x
      split_ifs with h
      · interval_cases #{p ∈ S.tr b | S'.I x p} <;> rfl
      · have h2 := S.common_le S' hb h
        interval_cases #{p ∈ S.tr b | S'.I x p} <;> rfl
    size := S'.size
    cardX := S'.card_erased hE' hL
    cardb := S.card_tr b
    cardL := hL
    thr := fun p => by rw [S'.through, hE']
    inb := fun p hp => by
      have := S'.sum_meet_in hp fun q hq h => (S.joined p q).2 ⟨h.symm, b, by simpa using hp, by simpa using hq⟩
      rw [hE', S.card_tr] at this; omega
    offb := fun p hp => by
      rw [S'.sum_meet_off hp]
      have h := S.joined_le (b := b) (p := p) (by simpa using hp) {S.br b}
        (fun y q h1 h2 h3 => S.same_br (by simpa using hp) (mem_singleton.1 h2) h1 h3)
        {q ∈ S.tr b | J p q} (fun q hq => by simpa using hq)
      rw [card_singleton] at h; omega
    com := fun p => by
      simp_rw [c9]
      have h1 := card_filter_add_card_filter_not (s := ({x | S'.I x p} : Finset X')) (fun x => S.New S' x)
      rw [filter_filter, filter_filter, S'.through, hE'] at h1
      have h2 := S.six S' hE hE' p
      omega
    miss := by
      refine le_trans (le_of_eq ?_) (S.miss47 T hE hL b)
      exact sum_congr rfl fun p hp => by rw [S'.sum_meet_off (mem_compl.1 hp)]
    spec := S'.spec448 T' hE' hL
    many := by rw [c10]; exact h87
    ratio := by
      rw [c10]
      have h1 : #{x | (if S.New S' x then #{p ∈ S.tr b | S'.I x p} else 9 + #{p ∈ S.tr b | S'.I x p}) = 9} +
          S.hits S' b = #{x | ¬ S.New S' x} := by
        rw [← c10, ← card_union_of_disjoint (disjoint_filter.2 fun x _ h1 h2 => by omega), ← filter_or]
        congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
        have h1 := o8 x
        split_ifs with h
        · simp [h]; omega
        · have := S.common_le S' hb h
          simp only [h, not_false_iff, iff_true]; omega
      omega }

theorem sum_chg (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) :
    ∑ p, S.chg S' p = 47 * #{x | S.New S' x} := by
  have h2 := swap ({x | S.New S' x} : Finset X') (univ : Finset L) fun x p => S'.I x p
  simp_rw [S'.size, filter_filter, sum_const, smul_eq_mul] at h2
  simp only [chg]
  simp_rw [and_comm (a := S'.I _ _)]
  exact h2.symm.trans (mul_comm _ _)

theorem new_same (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (h : Fintype.card E = Fintype.card E') :
    #{x | S.New S' x} = #{x | S'.New S x} := by
  have h1 := S.sum_chg S'
  rw [sum_congr rfl fun p _ => S.chg_symm S' h p, S'.sum_chg S] at h1
  omega

/-- **A second completion changes at least 444 of the 560 traces.** -/
theorem changed444 (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (T : S.Tight) (T' : S'.Tight)
    (hE : Fintype.card E = 10) (hE' : Fintype.card E' = 10) (hL : Fintype.card L = 2632) :
    #{x | S'.New S x} = 0 ∨ 444 ≤ #{x | S'.New S x} := by
  by_contra! hcon
  obtain ⟨h0, h1⟩ := hcon
  have hpos : 0 < #{x | S'.New S x} := Nat.pos_of_ne_zero h0
  obtain ⟨b, hb, hmax⟩ := exists_max_image ({x | S'.New S x} : Finset X) (S.hits S') (card_pos.1 hpos)
  have hb := (mem_filter.1 hb).2
  have hh := S.chg_hits S' hE' hb
  have h2 := S.sq_ge S' (hE.trans hE'.symm) (470 - S.hits S' b) fun b' hb' => by
    have := S.chg_hits S' hE' hb'
    have := hmax b' (by simpa using hb')
    omega
  have h3 := S.spec448 T hE hL fun x => if S'.New S x then 1 else 0
  have z2 : ∑ x, (if S'.New S x then (1 : ℤ) else 0) ^ 2 = #{x | S'.New S x} := by simp
  have z3 : ∀ p, ∑ x with S.I x p, (if S'.New S x then (1 : ℤ) else 0) = (S'.chg S p : ℤ) := fun p => by
    simp only [chg]; rw [sum_boole, filter_filter]
  rw [z2] at h3
  simp_rw [z3, sum_boole] at h3
  have hX := S'.card_erased hE' hL
  have h4 := card_filter_add_card_filter_not (s := (univ : Finset X')) (fun x => S.New S' x)
  rw [card_univ, hX, S.new_same S' (hE.trans hE'.symm)] at h4
  have h5 : 331 * #{x | ¬ S.New S' x} ≤ 448 * S.hits S' b := by
    have h6 : S.hits S' b ≤ 470 := by omega
    zify [h6] at h2 h4 hpos ⊢
    have h7 : 448 * (470 - (S.hits S' b : ℤ)) ≤ 25200 + 331 * #{x | S'.New S x} := by
      refine le_of_mul_le_mul_right ?_ hpos
      nlinarith
    linarith
  have h87 : 87 ≤ S.hits S' b := by omega
  refine (S.pat47 S' T T' hE hE' hL b hb (fun x => ?_) h87 h5).absurd
  by_contra h
  have := S.nine_le S' hE' hb (x0 := x) (by omega)
  omega

/-- 117 common traces, on whatever branches, are enough. -/
theorem all117 (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (T : S.Tight) (T' : S'.Tight)
    (hE : Fintype.card E = 10) (hE' : Fintype.card E' = 10) (hL : Fintype.card L = 2632) (C : Finset X)
    (hC : 117 ≤ #C) (h : ∀ x ∈ C, ∃ y, S'.tr y = S.tr x) :
    (∀ x, ∃ y, S'.tr y = S.tr x) ∧ ∀ y, ∃ x, S.tr x = S'.tr y := by
  have hX := S.card_erased hE hL
  have h1 : #{x | S'.New S x} + #C ≤ Fintype.card X := by
    rw [← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy⟩ := h x hx'
      exact (mem_filter.1 hx).2 y hy
  have h3 := (S.changed444 S' T T' hE hE' hL).resolve_right (by omega)
  refine S.all239 S' hE hE' hL univ (by rw [card_univ, hX]; norm_num) fun x _ => ?_
  by_contra hno
  have : x ∈ ({x | S'.New S x} : Finset X) := mem_filter.2 ⟨mem_univ _, fun y e => hno ⟨y, e⟩⟩
  rw [card_eq_zero.1 h3] at this
  exact absurd this (notMem_empty x)

end Sys

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
  {r : V} {r' : V'} {E : Finset V} {E' : Finset V'}

/-- **117 neighbourhoods anywhere.** Erase ten branches. If 117 of the 560 erased leaves keep their
neighbourhood, on whatever branches, the isomorphism of the kept parts extends. -/
theorem extends_117 (hG : Moore G 57) (hG' : Moore G' 57) (hE : ∀ e ∈ E, G.Adj r e)
    (hE' : ∀ e ∈ E', G'.Adj r' e) (h : #E = 10) (h' : #E' = 10)
    (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v})
    (H : 117 ≤ #{x : Lost G r E | ∃ y : Lost G' r' E', Same φ x.1 y.1}) :
    ∃ ψ : G ≃g G', ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 := by
  obtain ⟨c, hc⟩ := card_pos.1 (by omega : 0 < #E)
  have hr := root_root hG hG' hE hE' ⟨c, hc⟩ (card_pos.1 (by omega)) (by omega) φ
  obtain ⟨S, S', T, T', b1, b2, m⟩ := pair hG hG' hE hE' (t := 47) (by omega) (by omega) φ hr
  have hL : Fintype.card (Leaf G r E) = 2632 := by rw [card_leaf hG hE, h]
  have cE : Fintype.card E = 10 := by simpa using h
  have cE' : Fintype.card E' = 10 := by simpa using h'
  obtain ⟨h4, _⟩ := S.all117 S' T T' cE cE' hL _ H fun x hx => by
    obtain ⟨y, hy⟩ := (mem_filter.1 hx).2
    exact ⟨y, (m _ _).2 hy⟩
  refine extends_239 hG hG' hE hE' h h' φ ?_
  have : ({x : Lost G r E | ∃ y : Lost G' r' E', Same φ x.1 y.1} : Finset _) = univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, iff_true]
    obtain ⟨y, hy⟩ := h4 x
    exact ⟨y, (m _ _).1 hy⟩
  rw [this, card_univ, S.card_erased cE hL]; norm_num

end Kept
