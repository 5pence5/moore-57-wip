import MetricDimension.SevenRound
import MetricDimension.Colour

/-! The three colours for a cyclic group, and a probe set that reaches all but a bounded number of the lines
outside any pattern of colours. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension.Thirds

/-- The colour of a coordinate `v < n`. -/
def cf (n v : ℕ) : Fin 4 :=
  if v = 0 then (if n % 3 = 0 then 2 else 3) else if v ≤ n / 3 then 0 else if v ≤ 2 * (n / 3) + n % 3 / 2 then 1 else 2

def kap (n : ℕ) : ℕ := if n % 3 = 0 then 1 else 0

variable (n : ℕ) [NeZero n]

/-- From labels to coordinates and back. The coordinates of a cell have sum `kap n`. -/
def gg (d : Fin 3) (v : ZMod n) : ZMod n := if d = 2 then (kap n : ZMod n) - v else v

lemma gg_gg (d : Fin 3) (v : ZMod n) : gg n d (gg n d v) = v := by
  unfold gg; split_ifs <;> ring

/-- The coordinate of a cell in direction `d`. -/
def co (d : Fin 3) (x : ZMod n × ZMod n) : ZMod n := gg n d (lab (Seven.add n) d x)

/-- The colour of a line. -/
def col (d : Fin 3) (i : ZMod n) : Fin 4 := cf n (gg n d i).val

lemma co_sum (x : ZMod n × ZMod n) : co n 0 x + co n 1 x + co n 2 x = kap n := by
  show x.1 + x.2 + ((kap n : ZMod n) - (x.1 + x.2)) = _; ring

lemma co_eq {d : Fin 3} {x y : ZMod n × ZMod n} : co n d x = co n d y ↔ lab (Seven.add n) d x = lab (Seven.add n) d y :=
  ⟨fun h => by have := congrArg (gg n d) h; simpa only [co, gg_gg] using this, fun h => by unfold co; rw [h]⟩

lemma lab_co {d : Fin 3} {x : ZMod n × ZMod n} {i : ZMod n} : lab (Seven.add n) d x = i ↔ co n d x = gg n d i :=
  ⟨fun h => by unfold co; rw [h], fun h => by have := congrArg (gg n d) h; simpa only [co, gg_gg] using this⟩

/-- A cell with given coordinates. -/
lemma cell (a b c : ZMod n) (h : a + b + c = kap n) : ∃ x, co n 0 x = a ∧ co n 1 x = b ∧ co n 2 x = c :=
  ⟨(a, b), rfl, rfl, by show (kap n : ZMod n) - (a + b) = c; rw [← h]; ring⟩

lemma val_sum (hn : 2 ≤ n) (x : ZMod n × ZMod n) : ∃ t, t ≤ 2 ∧
    (co n 0 x).val + (co n 1 x).val + (co n 2 x).val = kap n + n * t := by
  have h0 := ZMod.val_lt (co n 0 x)
  have h1 := ZMod.val_lt (co n 1 x)
  have h2 := ZMod.val_lt (co n 2 x)
  have h : (((co n 0 x).val + (co n 1 x).val + (co n 2 x).val : ℕ) : ZMod n) = (kap n : ℕ) := by
    push_cast [ZMod.natCast_zmod_val]; exact co_sum n x
  have h' := (ZMod.natCast_eq_natCast_iff' _ _ n).mp h
  have k1 : kap n ≤ 1 := by unfold kap; split_ifs <;> omega
  rw [Nat.mod_eq_of_lt (show kap n < n by omega)] at h'
  set S := (co n 0 x).val + (co n 1 x).val + (co n 2 x).val
  have e := Nat.div_add_mod S n
  refine ⟨S / n, ?_, by omega⟩
  by_contra q; push Not at q
  have : n * 3 ≤ n * (S / n) := Nat.mul_le_mul_left _ q
  omega

lemma ok_col (hn : 2 ≤ n) (x : ZMod n × ZMod n) : okType fun d => col n d (lab (Seven.add n) d x) := by
  have e : (fun d => col n d (lab (Seven.add n) d x)) =
      ![cf n (co n 0 x).val, cf n (co n 1 x).val, cf n (co n 2 x).val] := by
    funext d; fin_cases d <;> rfl
  rw [e]
  obtain ⟨t, ht, h⟩ := val_sum n hn x
  have h0 := ZMod.val_lt (co n 0 x)
  have h1 := ZMod.val_lt (co n 1 x)
  have h2 := ZMod.val_lt (co n 2 x)
  generalize (co n 0 x).val = u at *
  generalize (co n 1 x).val = v at *
  generalize (co n 2 x).val = w at *
  have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have eq := Nat.div_add_mod n 3
  have rng : ∀ a, a < n → ((a = 0 ∧ cf n a = if n % 3 = 0 then 2 else 3) ∨ (1 ≤ a ∧ a ≤ n / 3 ∧ cf n a = 0) ∨
      (n / 3 + 1 ≤ a ∧ a ≤ 2 * (n / 3) + n % 3 / 2 ∧ cf n a = 1) ∨ (1 ≤ a ∧ 2 * (n / 3) + n % 3 / 2 < a ∧ cf n a = 2)) := by
    intro a _
    unfold cf
    by_cases a0 : a = 0
    · left; simp [a0]
    · by_cases a1 : a ≤ n / 3
      · right; left; simp [a0, a1]; omega
      · by_cases a2 : a ≤ 2 * (n / 3) + n % 3 / 2
        · right; right; left; simp [a0, a1, a2]; omega
        · right; right; right; simp [a0, a1, a2]; omega
  unfold kap at h
  rcases hr with r | r | r <;> rw [r] at eq h <;> simp only [r] at rng <;>
    rcases ht with rfl | rfl | rfl <;>
    rcases rng u h0 with a | a | a | a <;> rcases rng v h1 with b | b | b | b <;> rcases rng w h2 with c | c | c | c <;>
    first
    | (exfalso; simp at h; omega)
    | (simp only [a.2, b.2, c.2, a.2.2, b.2.2, c.2.2]; decide)
    | (obtain ⟨_, a⟩ := a; obtain ⟨_, b⟩ := b; obtain ⟨_, c⟩ := c; simp_all <;> decide)

/-- A cell with given coordinates, as a function of the direction. -/
lemma cell' (w : Fin 3 → ZMod n) (h : w 0 + w 1 + w 2 = kap n) : ∃ x, ∀ d, co n d x = w d := by
  obtain ⟨x, a, b, c⟩ := cell n _ _ _ h
  exact ⟨x, fun d => by fin_cases d <;> assumption⟩

/-- A cell with given coordinates in three different directions. -/
lemma cell3 {d e f : Fin 3} (ed : e ≠ d) (fd : f ≠ d) (ef : e ≠ f) (a b c : ZMod n) (h : a + b + c = kap n) :
    ∃ x, co n d x = a ∧ co n e x = b ∧ co n f x = c := by
  obtain ⟨x, hx⟩ := cell' n (fun g => if g = d then a else if g = e then b else c) (by
    fin_cases d <;> fin_cases e <;> fin_cases f <;> first | exact absurd rfl ed | exact absurd rfl fd | exact absurd rfl ef | skip
    all_goals (simp; rw [← h]; try ring))
  exact ⟨x, by rw [hx]; simp, by rw [hx]; simp [ed], by rw [hx]; simp [fd, ef.symm]⟩

/-- The lines with a colour other than `W d` that a set of cells misses, by coordinate. -/
def miss (W : Fin 3 → Fin 4) (M : Finset (ZMod n × ZMod n)) (d : Fin 3) : Finset (ZMod n) :=
  univ.filter fun v => cf n v.val ≠ W d ∧ ∀ x ∈ M, co n d x ≠ v

/-- Where the interval of the colours other than `c` begins. -/
def st (c : Fin 4) : ℤ :=
  if c = 0 then n / 3 + 1 else if c = 1 then 2 * (n / 3) + n % 3 / 2 + 1 else 1

/-- The middle coordinate of the small perfect family. -/
def mid (p t : ℤ) : ℤ := if t ≤ p then t + p else t - p - 1

/-- The coordinates of the cells of the matching, counted from the beginnings of the three intervals. -/
def FF (q r p e : ℤ) (d : Fin 3) (t : ℤ) : ℤ :=
  if t ≤ 2 * p then ![t + e, mid p t, 3 * p - t - mid p t] d
  else ![2 * q - 3 - (t - 2 * p - 1), 2 * q - 3 - mid (q - p - 3) (t - 2 * p - 1),
    2 * q - (3 - e - r) - (3 * (q - p - 3) - (t - 2 * p - 1) - mid (q - p - 3) (t - 2 * p - 1))] d

def NN (q p : ℤ) : ℤ := if p ≤ q - 3 then 2 * p + 1 + (2 * (q - p - 3) + 1) else 2 * p + 1

lemma FF_range {q r p e : ℤ} (hr : 0 ≤ r) (hr' : r ≤ 2) (hp : 0 ≤ p) (hp' : p ≤ q) (he : 0 ≤ e) (he' : e ≤ 2) (d : Fin 3)
    {t : ℤ} (h0 : 0 ≤ t) (h1 : t < NN q p) : -2 ≤ FF q r p e d t ∧ FF q r p e d t ≤ 2 * q + 4 := by
  unfold NN at h1
  unfold FF mid
  fin_cases d <;> simp <;> split_ifs at * <;> (try simp) <;> omega

lemma FF_inj {q r p e : ℤ} (hr : 0 ≤ r) (hr' : r ≤ 2) (hp : 0 ≤ p) (hp' : p ≤ q) (he : 0 ≤ e) (he' : e ≤ 2) (d : Fin 3)
    {t t' : ℤ} (h0 : 0 ≤ t) (h1 : t < NN q p) (h0' : 0 ≤ t') (h1' : t' < NN q p)
    (h : FF q r p e d t = FF q r p e d t') : t = t' := by
  unfold NN at h1 h1'
  unfold FF mid at h
  fin_cases d <;> simp at h <;> split_ifs at * <;> (try simp at h) <;> omega

lemma FF_sum {q r p e : ℤ} (t : ℤ) : FF q r p e 0 t + FF q r p e 1 t + FF q r p e 2 t = 3 * p + e ∨
    FF q r p e 0 t + FF q r p e 1 t + FF q r p e 2 t = 3 * p + e + (3 * q + r) := by
  unfold FF
  split_ifs
  · left; simp; ring
  · right; simp; ring

lemma cast_inj {x y : ℤ} (h : (x : ZMod n) = y) (h1 : x - y < n) (h2 : y - x < n) : x = y := by
  have : ((x - y : ℤ) : ZMod n) = 0 := by push_cast; rw [h, sub_self]
  obtain ⟨κ, hκ⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  have n0 : (0 : ℤ) < n := by have := NeZero.pos n; exact_mod_cast this
  have : κ = 0 := by
    have a : κ < 1 := by by_contra q; push Not at q; nlinarith
    have b : -1 < κ := by by_contra q; push Not at q; nlinarith
    omega
  subst this; omega

/-- **The matching.** At most `2q+1` cells, no two on a line, miss at most eleven lines in each direction
outside a pattern of colours. -/
theorem matching (hn : 30 ≤ n) (W : Fin 3 → Fin 4) (hW : ∀ d, W d ≠ 3) :
    ∃ M : Finset (ZMod n × ZMod n), M.card ≤ 2 * (n / 3) + 1 ∧
      (∀ d, ∀ x ∈ M, ∀ y ∈ M, co n d x = co n d y → x = y) ∧ ∀ d, (miss n W M d).card ≤ 11 := by
  classical
  set q : ℤ := (n : ℤ) / 3 with hq
  set r : ℤ := (n : ℤ) % 3 with hr
  have nq : (n : ℤ) = 3 * q + r := by omega
  set s : ℤ := ((kap n : ℤ) - (st n (W 0) + st n (W 1) + st n (W 2))) % n with hs
  have n0 : (0 : ℤ) < n := by omega
  have s0 : 0 ≤ s := Int.emod_nonneg _ n0.ne'
  have s1 : s < n := Int.emod_lt_of_pos _ n0
  have sz : ((s : ℤ) : ZMod n) = (kap n : ZMod n) - (st n (W 0) + st n (W 1) + st n (W 2)) := by
    rw [hs, ZMod.intCast_mod]; push_cast; rfl
  set p := s / 3
  set e := s % 3
  have cx : ∀ t, ∃ x, ∀ d, co n d x = ((st n (W d) + FF q r p e d t : ℤ) : ZMod n) := fun t => cell' n _ (by
    have key : ((FF q r p e 0 t + FF q r p e 1 t + FF q r p e 2 t : ℤ) : ZMod n) = (s : ℤ) := by
      rcases FF_sum (q := q) (r := r) (p := p) (e := e) t with h | h
      · rw [h]; congr 1; omega
      · rw [h, show 3 * p + e + (3 * q + r) = s + (n : ℤ) by omega]; push_cast; simp
    rw [sz] at key
    push_cast at key ⊢
    linear_combination key)
  choose x hx using cx
  let T := Finset.Ico (0 : ℤ) (NN q p)
  have cT : 2 * q - 4 ≤ (T.card : ℤ) ∧ (T.card : ℤ) ≤ 2 * q + 1 := by
    have : (T.card : ℤ) = NN q p := by
      simp only [T, Int.card_Ico, sub_zero]; apply Int.toNat_of_nonneg; unfold NN; split_ifs <;> omega
    rw [this]; unfold NN; split_ifs <;> omega
  have r0 : 0 ≤ r := by omega
  have r1 : r ≤ 2 := by omega
  have inj : ∀ d, ∀ t ∈ T, ∀ t' ∈ T, co n d (x t) = co n d (x t') → t = t' := fun d t ht t' ht' h => by
    obtain ⟨a, b⟩ := mem_Ico.mp ht
    obtain ⟨a', b'⟩ := mem_Ico.mp ht'
    have u := FF_range (q := q) (r := r) (p := p) (e := e) r0 r1 (by omega) (by omega) (by omega) (by omega) d a b
    have u' := FF_range (q := q) (r := r) (p := p) (e := e) r0 r1 (by omega) (by omega) (by omega) (by omega) d a' b'
    rw [hx, hx] at h
    have := cast_inj n h (by omega) (by omega)
    exact FF_inj (q := q) (r := r) (p := p) (e := e) r0 r1 (by omega) (by omega) (by omega) (by omega) d a b a' b' (by omega)
  refine ⟨T.image x, ?_, ?_, fun d => ?_⟩
  · have := card_image_le (s := T) (f := x); omega
  · rintro d _ hu _ hv h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    obtain ⟨t', ht', rfl⟩ := mem_image.mp hv
    rw [inj d t ht t' ht' h]
  · let Win := (Finset.Icc (-2 : ℤ) (2 * q + 4)).image fun j => ((st n (W d) + j : ℤ) : ZMod n)
    have cW : (Win.card : ℤ) ≤ 2 * q + 7 := by
      have := card_image_le (s := Finset.Icc (-2 : ℤ) (2 * q + 4)) (f := fun j => ((st n (W d) + j : ℤ) : ZMod n))
      rw [Int.card_Icc] at this
      have : (Win.card : ℤ) ≤ ((2 * q + 4 + 1 - -2).toNat : ℤ) := by exact_mod_cast this
      rw [Int.toNat_of_nonneg (by omega)] at this; omega
    have sub : miss n W (T.image x) d ∪ T.image (fun t => co n d (x t)) ⊆ Win := by
      refine union_subset (fun v hv => ?_) fun v hv => ?_
      · have h := (mem_filter.mp hv).2.1
        have vl := ZMod.val_lt v
        have : ∃ j : ℤ, -2 ≤ j ∧ j ≤ 2 * q + 4 ∧ ((v.val : ℤ) = st n (W d) + j ∨ (v.val : ℤ) + n = st n (W d) + j) := by
          have h3 := hW d
          generalize W d = c at *
          generalize v.val = u at *
          have : (c = 0 ∨ c = 1) ∨ c = 2 := (by decide : ∀ c : Fin 4, c ≠ 3 → (c = 0 ∨ c = 1) ∨ c = 2) c h3
          unfold cf at h
          rcases this with (rfl | rfl) | rfl <;> simp only [st] <;> simp at h ⊢
          · by_cases u0 : u = 0
            · exact ⟨u + n - (n / 3 + 1), by omega, by omega, by omega⟩
            · exact ⟨u - (n / 3 + 1), by split_ifs at h <;> first | omega | simp_all, by omega, by omega⟩
          · by_cases u0 : u ≤ n / 3
            · exact ⟨u + n - (2 * (n / 3) + n % 3 / 2 + 1), by omega, by omega, by omega⟩
            · exact ⟨u - (2 * (n / 3) + n % 3 / 2 + 1), by split_ifs at h <;> first | omega | simp_all, by omega, by omega⟩
          · exact ⟨u - 1, by omega, by split_ifs at h <;> first | omega | simp_all, by omega⟩
        obtain ⟨j, j1, j2, hj⟩ := this
        refine mem_image.mpr ⟨j, mem_Icc.mpr ⟨j1, j2⟩, ?_⟩
        rcases hj with hj | hj
        · show ((st n (W d) + j : ℤ) : ZMod n) = v
          rw [← hj]; simp
        · show ((st n (W d) + j : ℤ) : ZMod n) = v
          rw [← hj]; push_cast; simp
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
        obtain ⟨a, b⟩ := mem_Ico.mp ht
        have u := FF_range (q := q) (r := r) (p := p) (e := e) r0 r1 (by omega) (by omega) (by omega) (by omega) d a b
        exact mem_image.mpr ⟨_, mem_Icc.mpr u, (hx t d).symm⟩
    have dis : Disjoint (miss n W (T.image x) d) (T.image (fun t => co n d (x t))) :=
      disjoint_left.mpr fun v hv hv' => by
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hv'
        exact (mem_filter.mp hv).2.2 _ (mem_image_of_mem x ht) rfl
    have c1 := card_le_card sub
    rw [card_union_of_disjoint dis, card_image_of_injOn (fun a ha b hb h => inj d a ha b hb h)] at c1
    omega

end MetricDimension.Thirds
