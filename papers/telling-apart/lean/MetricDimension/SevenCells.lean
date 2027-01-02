import MetricDimension.Seven

/-! The cells of the explicit probe set: no two of them are on a line, and the colours of their lines. -/

open Finset

namespace MetricDimension.Seven

/-- The parameters: `7 ^ k` blocks, multiplier `2 e`, margin `m`, order `n`. -/
structure Par where
  k : ℕ
  e : ℕ
  m : ℕ
  n : ℕ
  E : ℕ
  he : 1 ≤ e
  hn : 1 ≤ n
  hm : 6 * (7 ^ k * (2 * e)) + 1 ≤ m
  hE : 6 * (7 ^ k * (2 * e)) ^ 2 + E ≤ (7 ^ k * (2 * e)) * m

namespace Par

variable (p : Par)

def b : ℕ := 7 ^ p.k
def q : ℕ := p.b * (2 * p.e)
def s : ℕ := p.n / p.q
def r : ℕ := p.n % p.q
def w : ℕ := p.s / 2

lemma q_pos : 1 ≤ p.q := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by have := p.he; omega)
lemma b_pos : 1 ≤ p.b := Nat.pow_pos (by norm_num)
lemma n_eq : p.q * p.s + p.r = p.n := Nat.div_add_mod _ _
lemma r_lt : p.r < p.q := Nat.mod_lt _ p.q_pos
lemma b_le : 2 * p.b ≤ p.q := by have := p.he; unfold q; nlinarith [p.b_pos]
lemma w_le : 2 * p.w ≤ p.s := by unfold w; omega
lemma m_ge : 6 * p.q + 1 ≤ p.m := p.hm
lemma E_le : 6 * p.q ^ 2 + p.E ≤ p.q * p.m := p.hE

/-- `v` is well inside the short interval with index `a`. -/
def In (v a : ℤ) : Prop := 2 * |p.q * v - p.n * a| + 2 * p.E < p.n

lemma in_of {a t : ℤ} (ha : |a| ≤ 4 * p.q) (ht : |t| ≤ p.w - p.m + p.q) : p.In (a * p.s + t) a := by
  have n1 : (p.q : ℤ) * p.s + p.r = p.n := by exact_mod_cast p.n_eq
  have e1 : (p.q : ℤ) * (a * p.s + t) - p.n * a = p.q * t - p.r * a := by rw [← n1]; ring
  have q1 : (1 : ℤ) ≤ p.q := by exact_mod_cast p.q_pos
  have r1 : (p.r : ℤ) ≤ p.q := by exact_mod_cast p.r_lt.le
  have r0 : (0 : ℤ) ≤ p.r := by positivity
  have w1 : 2 * (p.w : ℤ) ≤ p.s := by exact_mod_cast p.w_le
  have E1 : 6 * (p.q : ℤ) ^ 2 + p.E ≤ p.q * p.m := by exact_mod_cast p.E_le
  have h1 : |(p.q : ℤ) * t| ≤ p.q * (p.w - p.m + p.q) := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℤ) ≤ p.q)]; exact mul_le_mul_of_nonneg_left ht (by linarith)
  have h2 : |(p.r : ℤ) * a| ≤ p.q * (4 * p.q) := by
    rw [abs_mul, abs_of_nonneg r0]; exact mul_le_mul r1 ha (abs_nonneg _) (by linarith)
  have h3 := abs_sub ((p.q : ℤ) * t) (p.r * a)
  unfold In
  rw [e1]
  have h4 : (p.q : ℤ) * (2 * p.w) ≤ p.q * p.s := mul_le_mul_of_nonneg_left w1 (by linarith)
  nlinarith

/-- Two such intervals that contain the same residue have the same index. -/
lemma in_unique {v v' a a' κ : ℤ} (h : p.In v a) (h' : p.In v' a') (e : v - v' = p.n * κ) : a - a' = p.q * κ := by
  have n0 : (0 : ℤ) < p.n := by exact_mod_cast p.hn
  have h1 : |(p.n : ℤ) * (a - a' - p.q * κ)| < p.n := by
    have : (p.n : ℤ) * (a - a' - p.q * κ) = (p.q * v' - p.n * a') - (p.q * v - p.n * a) := by
      have : (p.q : ℤ) * v - p.q * v' = p.q * (p.n * κ) := by rw [← e]; ring
      linarith [this, show (p.n : ℤ) * (a - a' - p.q * κ) = p.n * a - p.n * a' - p.q * (p.n * κ) by ring]
    rw [this]
    have := abs_sub ((p.q : ℤ) * v' - p.n * a') (p.q * v - p.n * a)
    unfold In at h h'
    have : (0 : ℤ) ≤ p.E := by positivity
    linarith
  have := Int.eq_zero_of_abs_lt_dvd (dvd_mul_right (p.n : ℤ) _) h1
  rcases mul_eq_zero.mp this with g | g
  · omega
  · linarith

/-- The parameters of a cell. -/
abbrev Ix := ℕ × ℕ × Bool × ℕ

def D : Finset Ix := blk p.k 1 ×ˢ range (2 * p.e) ×ˢ univ ×ˢ Icc p.m (p.w - p.m)

def one (h : Bool) : ℤ := if h then 1 else 0
def eps (c : ℕ) : ℤ := if c < p.e then 0 else 1 + p.r
def ax (i : Ix) : ℤ := i.1 + p.b * i.2.1
def ay (i : Ix) : ℤ := 2 * i.1 + p.b * (i.2.1 + one i.2.2.1)
def tx (i : Ix) : ℤ := if i.2.2.1 then i.2.2.2 else -i.2.2.2
def ty (i : Ix) : ℤ := (if i.2.2.1 then (i.2.2.2 : ℤ) - p.w else p.w - i.2.2.2) + p.eps i.2.1
def X (i : Ix) : ℤ := p.ax i * p.s + tx i
def Y (i : Ix) : ℤ := p.ay i * p.s + p.ty i

lemma mem_D {i : Ix} : i ∈ p.D ↔ (i.1 < p.b ∧ lead p.k i.1 = 1) ∧ i.2.1 < 2 * p.e ∧ p.m ≤ i.2.2.2 ∧ i.2.2.2 ≤ p.w - p.m := by
  simp [D, blk, b]

lemma eps_bd (c : ℕ) : 0 ≤ p.eps c ∧ p.eps c ≤ p.q := by
  have := p.r_lt; have := p.q_pos
  unfold eps; split_ifs <;> constructor <;> omega

lemma bounds {i : Ix} (hi : i ∈ p.D) : 0 ≤ p.ax i ∧ p.ax i < p.q ∧ 0 ≤ p.ay i ∧ p.ay i ≤ 2 * p.q ∧
    p.ax i + p.ay i ≤ 3 * p.q := by
  obtain ⟨⟨h1, _⟩, h2, _⟩ := p.mem_D.mp hi
  have q1 : (p.q : ℤ) = p.b * (2 * p.e) := by unfold q; push_cast; ring
  have h1' : (i.1 : ℤ) + 1 ≤ p.b := by exact_mod_cast h1
  have h2' : (i.2.1 : ℤ) + 1 ≤ 2 * p.e := by exact_mod_cast h2
  have b1 : (1 : ℤ) ≤ p.b := by exact_mod_cast p.b_pos
  have b2 : 2 * (p.b : ℤ) ≤ p.q := by exact_mod_cast p.b_le
  have o : 0 ≤ one i.2.2.1 ∧ one i.2.2.1 ≤ 1 := by unfold one; split_ifs <;> norm_num
  have m1 : (p.b : ℤ) * (i.2.1 + 1) ≤ p.q := by rw [q1]; exact mul_le_mul_of_nonneg_left h2' (by linarith)
  have m2 : (0 : ℤ) ≤ p.b * i.2.1 := by positivity
  have m3 : 0 ≤ (p.b : ℤ) * one i.2.2.1 ∧ (p.b : ℤ) * one i.2.2.1 ≤ p.b :=
    ⟨mul_nonneg (by linarith) o.1, by nlinarith⟩
  unfold ax ay
  refine ⟨by positivity, by linarith, by linarith, by linarith, by linarith⟩

lemma tb {i : Ix} (hi : i ∈ p.D) : |tx i| ≤ p.w - p.m + p.q ∧ |p.ty i| ≤ p.w - p.m + p.q ∧
    |tx i + p.ty i| ≤ p.w - p.m + p.q := by
  obtain ⟨_, _, h1, h2⟩ := p.mem_D.mp hi
  have := p.eps_bd i.2.1; have := p.m_ge; have := p.q_pos
  unfold tx ty
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> split_ifs <;> constructor <;> omega

lemma inX {i : Ix} (hi : i ∈ p.D) : p.In (p.X i) (p.ax i) := by
  have := p.bounds hi
  exact p.in_of (by rw [abs_le]; constructor <;> linarith) (p.tb hi).1

lemma inY {i : Ix} (hi : i ∈ p.D) : p.In (p.Y i) (p.ay i) := by
  have := p.bounds hi
  exact p.in_of (by rw [abs_le]; constructor <;> linarith) (p.tb hi).2.1

lemma inS {i : Ix} (hi : i ∈ p.D) : p.In (p.X i + p.Y i) (p.ax i + p.ay i) := by
  have := p.bounds hi
  have e : p.X i + p.Y i = (p.ax i + p.ay i) * p.s + (tx i + p.ty i) := by unfold X Y; ring
  rw [e]
  exact p.in_of (by rw [abs_le]; constructor <;> linarith) (p.tb hi).2.2

lemma off {a a' t t' κ : ℤ} (h1 : a - a' = p.q * κ) (h2 : a * p.s + t - (a' * p.s + t') = p.n * κ) :
    t - t' = p.r * κ := by
  have n1 : (p.q : ℤ) * p.s + p.r = p.n := by exact_mod_cast p.n_eq
  rw [← n1] at h2
  linear_combination h2 - p.s * h1

lemma block {i i' : ℕ} {u κ : ℤ} (hi : i < p.b) (hi' : i' < p.b) {g : ℤ} (cg : IsCoprime g ((7 : ℤ) ^ p.k))
    (h : g * (i - i') + p.b * u = p.q * κ) : i = i' := by
  refine eq_of_dvd hi hi' (cg.symm.dvd_of_dvd_mul_left ⟨2 * p.e * κ - u, ?_⟩)
  have : (p.q : ℤ) = p.b * (2 * p.e) := by unfold q; push_cast; ring
  have b7 : ((7 : ℤ) ^ p.k) = p.b := by unfold b; push_cast; rfl
  rw [b7, mul_sub]; rw [this] at h; linarith

lemma cancel {u κ : ℤ} (h : (p.b : ℤ) * u = p.q * κ) : u = 2 * p.e * κ := by
  have : (p.q : ℤ) = p.b * (2 * p.e) := by unfold q; push_cast; ring
  have b1 : (p.b : ℤ) ≠ 0 := by have := p.b_pos; omega
  rw [this, mul_assoc] at h
  exact mul_left_cancel₀ b1 h

lemma small {u κ : ℤ} {c : ℕ} (hc : 1 ≤ c) (h : u = c * κ) (hu : |u| < 2 * c) : κ = -1 ∨ κ = 0 ∨ κ = 1 := by
  rw [h, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ c)] at hu
  have : |κ| < 2 := by
    by_contra q; push Not at q
    have : (c : ℤ) * 2 ≤ c * |κ| := mul_le_mul_of_nonneg_left q (by positivity)
    linarith
  rw [abs_lt] at this; omega

lemma injX {i i' : Ix} (hi : i ∈ p.D) (hi' : i' ∈ p.D) {κ : ℤ} (h : p.X i - p.X i' = p.n * κ) : i = i' := by
  have h1 := p.in_unique (p.inX hi) (p.inX hi') h
  have b1 := p.bounds hi
  have b2 := p.bounds hi'
  have q1 := p.q_pos
  have h2 := p.off h1 h
  have κ0 : κ = 0 := by
    rcases small (c := p.q) q1 h1 (by rw [abs_lt]; constructor <;> linarith) with k | k | k
    · subst k; linarith
    · exact k
    · subst k; linarith
  subst κ0
  obtain ⟨⟨j1, _⟩, c1, m1, m1'⟩ := p.mem_D.mp hi
  obtain ⟨⟨j2, _⟩, c2, m2, m2'⟩ := p.mem_D.mp hi'
  obtain ⟨j, c, g, τ⟩ := i
  obtain ⟨j', c', g', τ'⟩ := i'
  simp only [ax, tx] at *
  have := p.block (g := 1) (u := (c : ℤ) - c') (κ := 0) j1 j2 isCoprime_one_left (by linarith)
  subst this
  have := p.cancel (u := (c : ℤ) - c') (κ := 0) (by linarith)
  have := p.m_ge
  have cc : c = c' := by omega
  subst cc
  cases g <;> cases g' <;> simp at h2 ⊢ <;> omega

lemma injY {i i' : Ix} (hi : i ∈ p.D) (hi' : i' ∈ p.D) {κ : ℤ} (h : p.Y i - p.Y i' = p.n * κ) : i = i' := by
  have h1 := p.in_unique (p.inY hi) (p.inY hi') h
  have h2 := p.off h1 h
  have e1 := p.he; have := p.m_ge; have := p.r_lt
  obtain ⟨⟨j1, _⟩, c1, m1, m1'⟩ := p.mem_D.mp hi
  obtain ⟨⟨j2, _⟩, c2, m2, m2'⟩ := p.mem_D.mp hi'
  have z1 := p.eps_bd i.2.1
  have z2 := p.eps_bd i'.2.1
  obtain ⟨j, c, g, τ⟩ := i
  obtain ⟨j', c', g', τ'⟩ := i'
  simp only [ay, ty] at *
  have := p.block (g := 2) (u := (c : ℤ) + one g - (c' + one g')) (κ := κ) j1 j2 (cop _).1 (by linarith)
  subst this
  have h3 := p.cancel (u := (c : ℤ) + one g - (c' + one g')) (κ := κ) (by linarith)
  have hκ := small (c := 2 * p.e) (by omega) (by push_cast; exact h3)
    (by rw [abs_lt]; unfold one; constructor <;> split_ifs <;> push_cast <;> omega)
  have gg : g = g' := by
    cases g <;> cases g' <;> simp [one] at * <;> rcases hκ with k | k | k <;> subst k <;> omega
  subst gg
  have κ0 : κ = 0 := by rcases hκ with k | k | k <;> subst k <;> omega
  subst κ0
  have cc : c = c' := by omega
  subst cc
  cases g <;> simp at h2 ⊢ <;> omega

lemma injS {i i' : Ix} (hi : i ∈ p.D) (hi' : i' ∈ p.D) {κ : ℤ}
    (h : p.X i + p.Y i - (p.X i' + p.Y i') = p.n * κ) : i = i' := by
  have h1 := p.in_unique (p.inS hi) (p.inS hi') h
  have h2 := p.off (t := tx i + p.ty i) (t' := tx i' + p.ty i') h1 (by rw [← h]; unfold X Y; ring)
  have e1 := p.he
  obtain ⟨⟨j1, _⟩, c1, m1, m1'⟩ := p.mem_D.mp hi
  obtain ⟨⟨j2, _⟩, c2, m2, m2'⟩ := p.mem_D.mp hi'
  obtain ⟨j, c, g, τ⟩ := i
  obtain ⟨j', c', g', τ'⟩ := i'
  simp only [ax, ay, tx, ty] at *
  have := p.block (g := 3) (u := 2 * (c : ℤ) + one g - (2 * c' + one g')) (κ := κ) j1 j2 (cop _).2 (by linarith)
  subst this
  have h3 := p.cancel (u := 2 * (c : ℤ) + one g - (2 * c' + one g')) (κ := κ) (by linarith)
  have h4 : 2 * (c : ℤ) + one g - (2 * c' + one g') = 2 * (p.e * κ) := by rw [h3]; ring
  have gg : g = g' := by cases g <;> cases g' <;> simp [one] at * <;> omega
  subst gg
  have h5 : (c : ℤ) - c' = p.e * κ := by linarith
  have hκ := small (c := p.e) e1 h5 (by rw [abs_lt]; constructor <;> omega)
  have κ0 : κ = 0 := by
    unfold eps at h2
    rcases hκ with k | k | k
    · subst k
      have a1 : c < p.e := by omega
      have a2 : ¬ c' < p.e := by omega
      rw [if_pos a1, if_neg a2] at h2
      cases g <;> simp at h2 <;> omega
    · exact k
    · subst k
      have a1 : ¬ c < p.e := by omega
      have a2 : c' < p.e := by omega
      rw [if_neg a1, if_pos a2] at h2
      cases g <;> simp at h2 <;> omega
  subst κ0
  have cc : c = c' := by omega
  subst cc
  cases g <;> simp at h2 ⊢ <;> omega

lemma card_D : p.D.card = (blk p.k 1).card * (2 * p.e * (2 * (p.w - p.m + 1 - p.m))) := by
  simp [D, card_product]

/-- The residue `v` has a representative in a block of colour `c`. -/
def Has (v : ZMod p.n) (c : Fin 4) : Prop := ∃ x a : ℤ, (x : ZMod p.n) = v ∧ p.In x a ∧ lead p.k a = c

lemma has_neg {v : ZMod p.n} {c : Fin 4} (h : p.Has v c) : p.Has (-v) c := by
  obtain ⟨x, a, h1, h2, h3⟩ := h
  refine ⟨-x, -a, by push_cast; rw [h1], ?_, by rw [lead_neg, h3]⟩
  unfold In at *
  rw [show (p.q : ℤ) * -x - p.n * -a = -(p.q * x - p.n * a) by ring, abs_neg]; exact h2

/-- If two residues and a residue near a multiple of the block pattern have sum zero, the first two have the
same colour. -/
lemma has_eq {v v' z : ZMod p.n} {c c' : Fin 4} (h : p.Has v c) (h' : p.Has v' c')
    (hz : ∃ y u : ℤ, (y : ZMod p.n) = z ∧ |p.q * y - p.n * (p.b * u)| ≤ p.E) (e : v + v' + z = 0) : c = c' := by
  obtain ⟨x, a, h1, h2, rfl⟩ := h
  obtain ⟨x', a', h1', h2', rfl⟩ := h'
  obtain ⟨y, u, y1, y2⟩ := hz
  have n0 : (0 : ℤ) < p.n := by exact_mod_cast p.hn
  have : ((x + x' + y : ℤ) : ZMod p.n) = 0 := by push_cast; rw [h1, h1', y1, e]
  obtain ⟨κ, hκ⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  have h3 : |(p.n : ℤ) * (a + a' + p.b * u - p.q * κ)| < p.n := by
    have e1 : (p.n : ℤ) * (a + a' + p.b * u - p.q * κ) =
        -((p.q * x - p.n * a) + (p.q * x' - p.n * a') + (p.q * y - p.n * (p.b * u))) := by
      linear_combination (p.q : ℤ) * hκ
    rw [e1, abs_neg]
    have := abs_add_three ((p.q : ℤ) * x - p.n * a) (p.q * x' - p.n * a') (p.q * y - p.n * (p.b * u))
    unfold In at h2 h2'
    linarith
  have h4 := Int.eq_zero_of_abs_lt_dvd (dvd_mul_right (p.n : ℤ) _) h3
  have h5 : a + a' + p.b * u - p.q * κ = 0 := (mul_eq_zero.mp h4).resolve_left n0.ne'
  have b7 : (p.b : ℤ) = 7 ^ p.k := by unfold b; push_cast; rfl
  have q1 : (p.q : ℤ) = p.b * (2 * p.e) := by unfold q; push_cast; ring
  have : a = -(a' + 7 ^ p.k * (u - 2 * p.e * κ)) := by rw [← b7]; rw [q1] at h5; linarith
  rw [this, lead_neg, lead_add]

lemma hasX {i : Ix} (hi : i ∈ p.D) : p.Has (p.X i) 1 :=
  ⟨_, _, rfl, p.inX hi, by
    have b7 : (p.b : ℤ) = 7 ^ p.k := by unfold b; push_cast; rfl
    unfold ax; rw [b7, lead_add]; exact (p.mem_D.mp hi).1.2⟩

lemma hasY {i : Ix} (hi : i ∈ p.D) : p.Has (p.Y i) 2 :=
  ⟨_, _, rfl, p.inY hi, by
    have b7 : (p.b : ℤ) = 7 ^ p.k := by unfold b; push_cast; rfl
    unfold ay; rw [b7, lead_add, lead_two, (p.mem_D.mp hi).1.2]; rfl⟩

lemma hasS {i : Ix} (hi : i ∈ p.D) : p.Has (p.X i + p.Y i : ℤ) 3 :=
  ⟨_, _, rfl, p.inS hi, by
    have b7 : (p.b : ℤ) = 7 ^ p.k := by unfold b; push_cast; rfl
    have : p.ax i + p.ay i = 3 * i.1 + 7 ^ p.k * (2 * i.2.1 + one i.2.2.1) := by unfold ax ay; rw [← b7]; ring
    rw [this, lead_add, lead_three, (p.mem_D.mp hi).1.2]; rfl⟩

end Par

end MetricDimension.Seven
