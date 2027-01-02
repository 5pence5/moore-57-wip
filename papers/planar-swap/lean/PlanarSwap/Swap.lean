import PlanarSwap.Basic

/-!
# The swap from planar patterns
-/

namespace PlanarSwap

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- `[P]` -/
abbrev iv (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

/-- Crossing of adjacent strands (Lemma 2.1 of the paper). -/
theorem crossing (h : Short G) (p q p' q' : V) :
    a G p q * (iv (p = p') * iv (q = q')) = iv (p = p') * (a G p q * a G p q')
      + iv (q = q') * (a G p q * a G q p') - a G p q * a G q p' * a G p' q' * a G q' p := by
  by_cases h1 : p = p' <;> by_cases h2 : q = q'
  · subst h1 h2; rw [a_symm q p]; rcases a_zo (G := G) p q with h | h <;> simp [h]
  · subst h1; rw [a_symm q p, a_symm q' p]
    rcases a_zo (G := G) p q with h | h <;> rcases a_zo (G := G) p q' with h' | h' <;> simp [h, h', h2]
  · subst h2; rw [a_symm p' q]
    have e := a_symm (G := G) q p
    rcases a_zo (G := G) p q with h | h <;> rcases a_zo (G := G) q p' with h' | h' <;>
      simp [h, h', h1, e]
  · by_cases e1 : G.Adj p q
    · by_cases e2 : G.Adj q p'
      · by_cases e3 : G.Adj p' q'
        · have e4 : ¬ G.Adj q' p := fun e4 => by
            rcases h.quad p p' q q' e1 e2 e4.symm e3.symm with h | h
            exacts [h1 h, h2 h]
          simp [h1, h2, a_not e4]
        · simp [h1, h2, a_not e3]
      · simp [h1, h2, a_not e2]
    · simp [h1, h2, a_not e1]

theorem col {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (F : ι → ℤ) :
    ∑ j, iv (i = j) * F j = F i := by simp [iv, ite_mul]

/-! ### The closed walk `f₁ b₁ f₂ b₂` -/

/-- `f₁ ~ x`, `b₁ ~ y`, `f₂ ~ z`, `b₂ ~ w` and `f₁ b₁ f₂ b₂` is a closed walk. -/
def Ring (G : SimpleGraph V) [DecidableRel G.Adj] (x y z w : V) : ℤ :=
  ∑ f₁, ∑ f₂, ∑ b₁, ∑ b₂, a G f₁ x * a G b₁ y * a G f₂ z * a G b₂ w *
    (a G f₁ b₁ * a G b₁ f₂ * a G f₂ b₂ * a G b₂ f₁)

/-- number of common neighbours -/
def cn (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℤ := ∑ t, a G u t * a G t v

theorem ring_split (h : Short G) (x y z w : V) :
    Ring G x y z w = ∑ f, a G f x * a G f z * (cn G f y * cn G f w)
      + ∑ b, a G b y * a G b w * (cn G b x * cn G b z)
      - ∑ f, a G f x * a G f z * ∑ b, a G f b * (a G b y * a G b w) := by
  have key : ∀ f₁ b₁ f₂ b₂, a G f₁ b₁ * a G b₁ f₂ * a G f₂ b₂ * a G b₂ f₁ =
      iv (f₁ = f₂) * (a G f₁ b₁ * a G f₁ b₂) + iv (b₁ = b₂) * (a G f₁ b₁ * a G b₁ f₂)
        - a G f₁ b₁ * (iv (f₁ = f₂) * iv (b₁ = b₂)) := fun f₁ b₁ f₂ b₂ => by
    have := crossing h f₁ b₁ f₂ b₂; linarith
  have e : Ring G x y z w =
      ∑ f₁, ∑ f₂, iv (f₁ = f₂) * ∑ b₁, ∑ b₂, a G f₁ x * a G f₂ z * ((a G f₁ b₁ * a G b₁ y) * (a G f₁ b₂ * a G b₂ w))
      + ∑ f₁, ∑ f₂, ∑ b₁, ∑ b₂, iv (b₁ = b₂) * (a G b₁ y * a G b₂ w * ((a G b₁ f₁ * a G f₁ x) * (a G b₁ f₂ * a G f₂ z)))
      - ∑ f₁, ∑ f₂, iv (f₁ = f₂) * ∑ b₁, ∑ b₂, iv (b₁ = b₂) * (a G f₁ x * a G f₂ z * (a G f₁ b₁ * (a G b₁ y * a G b₂ w))) := by
    simp only [Ring, key, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun f₁ _ => sum_congr rfl fun _ _ => sum_congr rfl fun b₁ _ =>
      sum_congr rfl fun _ _ => by rw [a_symm b₁ f₁]; ring
  rw [e]
  simp only [col]
  congr 1
  · congr 1
    · refine sum_congr rfl fun f _ => ?_
      rw [cn, cn, sum_mul_sum]; simp only [mul_sum]
    · rw [sum_congr rfl fun f₁ _ => sum_comm, sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [cn, cn, sum_mul_sum]; simp only [mul_sum]
  · refine sum_congr rfl fun f _ => ?_
    simp only [mul_sum]

/-- The value of the closed walk when `x, y, z, w` have a common neighbour `m`. -/
theorem ring_star (h : Moore G k) {m x y z w : V} (hx : G.Adj m x) (hy : G.Adj m y)
    (hz : G.Adj m z) (hw : G.Adj m w) :
    Ring G x y z w = (k - 1) * (iv (x ≠ w) * (iv (x = z) * iv (y ≠ x) + iv (y = w) * iv (z ≠ w)
      - iv (x = z) * iv (y = w))) := by
  have nn : ∀ {u v}, G.Adj m u → G.Adj m v → ¬ G.Adj u v := fun hu hv e => h.tri _ _ _ hu e hv
  have hc : ∀ u v, cn G u v = 1 - a G u v + if u = v then (k : ℤ) - 1 else 0 := h.sq
  -- a neighbour `f ≠ m` of `x` has exactly one common neighbour with each other neighbour of `m`
  have one : ∀ {f x y}, G.Adj m x → G.Adj m y → G.Adj f x → f ≠ m → cn G f y = iv (y ≠ x) :=
    fun {f x y} hx hy hf hm => by
      rw [hc]
      by_cases e : y = x
      · subst e; rw [a_of hf, if_neg hf.ne]; simp
      · have h1 : ¬ G.Adj f y := fun h1 => (h.quad m f x y hx hf.symm hy h1.symm).elim
          (fun h2 => hm h2.symm) (fun h2 => e h2.symm)
        have h2 : f ≠ y := fun h2 => nn hx hy (h2 ▸ hf.symm)
        rw [a_not h1, if_neg h2]; simp [e]
  have zero : ∀ {y}, G.Adj m y → cn G m y = 0 := fun hy => by
    rw [hc, a_of hy, if_neg hy.ne]; simp
  have cnt : ∀ {x}, G.Adj m x → ∑ f, (a G f x - iv (m = f)) = (k : ℤ) - 1 := fun {x} _ => by
    rw [sum_sub_distrib, sum_congr rfl fun f _ => a_symm f x, h.row]
    simp [iv]
  have gen : ∀ {x z y w}, G.Adj m x → G.Adj m z → G.Adj m y → G.Adj m w →
      ∑ f, a G f x * a G f z * (cn G f y * cn G f w) =
        (k - 1) * (iv (x = z) * (iv (y ≠ x) * iv (w ≠ x))) := fun {x z y w} hx hz hy hw => by
    rw [← cnt hx, sum_mul]
    refine sum_congr rfl fun f _ => ?_
    by_cases hm : m = f
    · subst hm; rw [zero hy, a_of hx]; simp
    · by_cases hf : G.Adj f x
      · by_cases hxz : x = z
        · subst hxz
          rw [one hx hy hf (Ne.symm hm), one hx hw hf (Ne.symm hm), a_of hf]; simp [hm]
        · have : ¬ G.Adj f z := fun h1 => (h.quad m f x z hx hf.symm hz h1.symm).elim hm hxz
          rw [a_not this]; simp [hxz]
      · rw [a_not hf]; simp [hm]
  rw [ring_split h.toShort, gen hx hz hy hw, gen hy hw hx hz]
  have last : ∑ f, a G f x * a G f z * ∑ b, a G f b * (a G b y * a G b w) =
      (k - 1) * (iv (x = z) * iv (y = w) * iv (x ≠ w)) := by
    rw [← cnt hx, sum_mul]
    refine sum_congr rfl fun f _ => ?_
    by_cases hm : m = f
    · subst hm
      rw [sum_eq_zero fun b _ => ?_]
      · simp [iv, a_of hx]
      · by_cases h1 : G.Adj m b
        · rw [a_not (nn h1 hy)]; ring
        · rw [a_not h1]; ring
    · by_cases hf : G.Adj f x
      · by_cases hxz : x = z
        · subst hxz
          by_cases hyw : y = w
          · subst hyw
            have : ∑ b, a G f b * (a G b y * a G b y) = cn G f y :=
              sum_congr rfl fun b _ => by rcases a_zo (G := G) b y with h | h <;> simp [h]
            rw [this, one hx hy hf (Ne.symm hm), a_of hf]; simp [iv, hm, eq_comm]
          · rw [sum_eq_zero fun b _ => ?_]
            · simp [iv, hyw]
            · by_cases h1 : G.Adj b y
              · by_cases h2 : G.Adj b w
                · have e : b = m := (h.quad b m y w h1 hy.symm h2 hw.symm).resolve_right hyw
                  subst e
                  rw [a_not (fun h3 => h.tri _ _ _ h3 hx hf)]; ring
                · rw [a_not h2]; ring
              · rw [a_not h1]; ring
        · have : ¬ G.Adj f z := fun h1 => (h.quad m f x z hx hf.symm hz h1.symm).elim hm hxz
          rw [a_not this]; simp [iv, hxz]
      · rw [a_not hf]; simp [iv, hm]
  rw [last]
  by_cases e3 : x = w
  · subst e3
    by_cases e1 : x = z <;> by_cases e2 : y = x <;> simp [iv, e1, e2]
    exact fun h1 h2 => absurd h2.symm h1
  · by_cases e1 : x = z
    · subst e1
      by_cases e2 : y = w
      · subst e2; simp [iv, e3, Ne.symm e3]
      · simp [iv, e2, e3, Ne.symm e3]
    · by_cases e2 : y = w
      · subst e2; simp [iv, e1, e3, Ne.symm e3]
      · simp [iv, e1, e2]

/-! ### The patterns -/

/-- a vertex joined to all four -/
def star (G : SimpleGraph V) [DecidableRel G.Adj] (x y z w : V) : ℤ :=
  ∑ m, a G m x * a G m y * a G m z * a G m w

/-- two vertices, one joined to `x, y, z` and one joined to `x, z, w` -/
def two (G : SimpleGraph V) [DecidableRel G.Adj] (x y z w : V) : ℤ :=
  ∑ m, ∑ n, (a G m x * a G m y * a G m z) * (a G n x * a G n z * a G n w)

/-- `m₁ ~ x, y`, `m₂ ~ y, z`, `m₃ ~ z, w` and the closed walk on `x, y, z, w` -/
def big₁ (G : SimpleGraph V) [DecidableRel G.Adj] (x y z w : V) : ℤ :=
  ∑ m₁, ∑ m₂, ∑ m₃, a G m₁ x * (a G m₁ y * a G m₂ y) * (a G m₂ z * a G m₃ z) * a G m₃ w * Ring G x y z w

/-- as `big₁`, with the closed walk moved from `z` to a new vertex `z₁ ~ m₂, m₃` -/
def big₂ (G : SimpleGraph V) [DecidableRel G.Adj] (x y z w : V) : ℤ :=
  ∑ m₁, ∑ m₂, ∑ m₃, ∑ z₁, a G m₁ x * (a G m₁ y * a G m₂ y) *
    (a G m₂ z * a G m₃ z * a G m₂ z₁ * a G m₃ z₁) * a G m₃ w * Ring G x y z₁ w

/-- as `big₁`, with the closed walk moved from `y` to a new vertex `y₁ ~ m₁, m₂` -/
def big₃ (G : SimpleGraph V) [DecidableRel G.Adj] (x y z w : V) : ℤ :=
  ∑ m₁, ∑ m₂, ∑ m₃, ∑ y₁, a G m₁ x * (a G m₁ y * a G m₂ y * a G m₁ y₁ * a G m₂ y₁) *
    (a G m₂ z * a G m₃ z) * a G m₃ w * Ring G x y₁ z w

/-- both moves -/
def big₄ (G : SimpleGraph V) [DecidableRel G.Adj] (x y z w : V) : ℤ :=
  ∑ m₁, ∑ m₂, ∑ m₃, ∑ y₁, ∑ z₁, a G m₁ x * (a G m₁ y * a G m₂ y * a G m₁ y₁ * a G m₂ y₁) *
    (a G m₂ z * a G m₃ z * a G m₂ z₁ * a G m₃ z₁) * a G m₃ w * Ring G x y₁ z₁ w

/-- Two vertices with two common neighbours `y ≠ y'` are equal. -/
theorem merge (h : Short G) (m n y y' : V) :
    a G m y * a G n y * a G m y' * a G n y' - iv (y = y') * (a G m y * a G n y) =
      iv (m = n) * (a G m y * (iv (y ≠ y') * a G m y')) := by
  by_cases h1 : G.Adj m y
  · by_cases h2 : G.Adj n y
    · by_cases e : y = y'
      · subst e; simp [iv, a_of h1, a_of h2]
      · by_cases h3 : G.Adj m y'
        · by_cases h4 : G.Adj n y'
          · have : m = n := (h.quad m n y y' h1 h2.symm h3 h4.symm).resolve_right e
            subst this; simp [iv, e, a_of h1, a_of h3]
          · have : m ≠ n := fun e => h4 (e ▸ h3)
            simp [iv, e, this, a_not h4]
        · simp [iv, e, a_not h3]
    · have : m ≠ n := fun e => h2 (e ▸ h1)
      simp [iv, this, a_not h2]
  · simp [iv, a_not h1]

theorem bigs (h : Short G) (x y z w : V) :
    big₁ G x y z w - big₂ G x y z w - big₃ G x y z w + big₄ G x y z w =
      ∑ m, a G m x * a G m y * a G m z * a G m w *
        ∑ y₁, ∑ z₁, (iv (y ≠ y₁) * a G m y₁) * (iv (z ≠ z₁) * a G m z₁) * Ring G x y₁ z₁ w := by
  have e1 : big₁ G x y z w = ∑ m₁, ∑ m₂, ∑ m₃, ∑ y₁, ∑ z₁, a G m₁ x *
      (iv (y = y₁) * (a G m₁ y * a G m₂ y)) * (iv (z = z₁) * (a G m₂ z * a G m₃ z)) * a G m₃ w *
        Ring G x y₁ z₁ w := by
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    simp [iv, ite_mul, mul_ite, sum_ite_eq]
  have e2 : big₂ G x y z w = ∑ m₁, ∑ m₂, ∑ m₃, ∑ y₁, ∑ z₁, a G m₁ x *
      (iv (y = y₁) * (a G m₁ y * a G m₂ y)) * (a G m₂ z * a G m₃ z * a G m₂ z₁ * a G m₃ z₁) * a G m₃ w *
        Ring G x y₁ z₁ w := by
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    simp [iv, ite_mul, mul_ite, sum_ite_eq]
  have e3 : big₃ G x y z w = ∑ m₁, ∑ m₂, ∑ m₃, ∑ y₁, ∑ z₁, a G m₁ x *
      (a G m₁ y * a G m₂ y * a G m₁ y₁ * a G m₂ y₁) * (iv (z = z₁) * (a G m₂ z * a G m₃ z)) * a G m₃ w *
        Ring G x y₁ z₁ w := by
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    simp [iv, ite_mul, mul_ite, sum_ite_eq]
  have e : big₁ G x y z w - big₂ G x y z w - big₃ G x y z w + big₄ G x y z w =
      ∑ m₁, ∑ m₂, ∑ m₃, ∑ y₁, ∑ z₁, a G m₁ x *
        (iv (m₁ = m₂) * (a G m₁ y * (iv (y ≠ y₁) * a G m₁ y₁))) *
        (iv (m₂ = m₃) * (a G m₂ z * (iv (z ≠ z₁) * a G m₂ z₁))) * a G m₃ w * Ring G x y₁ z₁ w := by
    rw [e1, e2, e3, big₄]
    simp only [← merge h, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  refine sum_congr rfl fun m _ => ?_
  have e' : ∀ m₂ m₃, ∑ y₁, ∑ z₁, a G m x *
        (iv (m = m₂) * (a G m y * (iv (y ≠ y₁) * a G m y₁))) *
        (iv (m₂ = m₃) * (a G m₂ z * (iv (z ≠ z₁) * a G m₂ z₁))) * a G m₃ w * Ring G x y₁ z₁ w =
      iv (m = m₂) * (iv (m₂ = m₃) * ∑ y₁, ∑ z₁, a G m x * (a G m y * (iv (y ≠ y₁) * a G m y₁)) *
        (a G m₂ z * (iv (z ≠ z₁) * a G m₂ z₁)) * a G m₃ w * Ring G x y₁ z₁ w) := fun m₂ m₃ => by
    simp only [mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [e']
  simp only [← mul_sum, col]
  simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The four big patterns, summed on a star. -/
theorem bigs_star (h : Moore G k) {m x y z w : V} (hx : G.Adj m x) (hy : G.Adj m y)
    (hz : G.Adj m z) (hw : G.Adj m w) :
    ∑ y₁, ∑ z₁, (iv (y ≠ y₁) * a G m y₁) * (iv (z ≠ z₁) * a G m z₁) * Ring G x y₁ z₁ w =
      (k - 1) * (iv (x ≠ w) * (iv (z ≠ x) * (k - 1 - iv (y ≠ x)) + iv (y ≠ w) * (k - 1 - iv (z ≠ w))
        - iv (z ≠ x) * iv (y ≠ w))) := by
  have tot : ∀ {y}, G.Adj m y → ∑ u, iv (y ≠ u) * a G m u = (k : ℤ) - 1 := fun {y} hy => by
    have : ∀ u, iv (y ≠ u) * a G m u = a G m u - iv (y = u) * a G m u := fun u => by
      by_cases e : y = u <;> simp [iv, e]
    rw [sum_congr rfl fun u _ => this u, sum_sub_distrib, h.row, col, a_of hy]
  have e : ∀ y₁ z₁, (iv (y ≠ y₁) * a G m y₁) * (iv (z ≠ z₁) * a G m z₁) * Ring G x y₁ z₁ w =
      (k - 1) * iv (x ≠ w) * (
        iv (x = z₁) * ((iv (z ≠ z₁) * a G m z₁) * (iv (y ≠ y₁) * a G m y₁ - iv (x = y₁) * (iv (y ≠ y₁) * a G m y₁)))
        + iv (w = y₁) * ((iv (y ≠ y₁) * a G m y₁) * (iv (z ≠ z₁) * a G m z₁ - iv (w = z₁) * (iv (z ≠ z₁) * a G m z₁)))
        - iv (x = z₁) * (iv (w = y₁) * ((iv (y ≠ y₁) * a G m y₁) * (iv (z ≠ z₁) * a G m z₁)))) := fun y₁ z₁ => by
    by_cases h1 : G.Adj m y₁
    · by_cases h2 : G.Adj m z₁
      · rw [ring_star h hx h1 h2 hw]
        have f : ∀ u v : V, iv (u ≠ v) = 1 - iv (v = u) := fun u v => by
          by_cases e : u = v
          · simp [iv, e]
          · simp [iv, e, Ne.symm e]
        have g : ∀ u v : V, iv (u = v) = iv (v = u) := fun u v => by simp [iv, eq_comm]
        rw [f y₁ x, f z₁ w, g y₁ w]; ring
      · simp [a_not h2]
    · simp [a_not h1]
  simp only [e, ← mul_sum, sum_add_distrib, sum_sub_distrib, col, tot hy, tot hz]
  rw [a_of hx, a_of hw]
  ring

/-- The twelve small patterns that come from a common neighbour, and the four equal points. -/
def small (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℤ) (x y z w : V) : ℤ :=
  star G x y z w + iv (x = y) * star G x y z w + iv (z = w) * star G x y z w
    - iv (x = y ∧ y = z) * cn G x w - iv (y = z ∧ z = w) * cn G x y
    - (2 * k - 5) * (iv (x = w) * star G x y z w)
    + (k - 4) * (iv (x = y ∧ y = w) * cn G x z) + (k - 4) * (iv (x = z ∧ z = w) * cn G x y)
    + (k - 3) * (two G x y z w - iv (x = z) * (cn G x y * cn G x w))
    + (k - 3) * (two G y z w x - iv (y = w) * (cn G x y * cn G y z))
    + (2 * k + 1) * iv (x = y ∧ y = z ∧ z = w)

theorem two_sub (h : Short G) (x y z w : V) :
    two G x y z w - iv (x = z) * (cn G x y * cn G x w) = iv (x ≠ z) * star G x y z w := by
  by_cases e : x = z
  · subst e
    have : two G x y x w = cn G x y * cn G x w := by
      rw [cn, cn, sum_mul_sum]
      refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
      rw [a_symm x m, a_symm x n, a_symm m y, a_symm n w, a_symm y m, a_symm w n]
      rcases a_zo (G := G) m x with h | h <;> rcases a_zo (G := G) n x with h' | h' <;> simp [h, h']
    rw [this]; simp [iv]
  · have : two G x y z w = ∑ m, ∑ n, iv (m = n) * (a G m x * a G m y * a G m z * a G n w) := by
      refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
      by_cases h1 : G.Adj m x
      · by_cases h2 : G.Adj m z
        · by_cases h3 : G.Adj n x
          · by_cases h4 : G.Adj n z
            · have : m = n := (h.quad m n x z h1 h3.symm h2 h4.symm).resolve_right e
              subst this; simp [iv, a_of h1, a_of h2]
            · have : m ≠ n := fun e => h4 (e ▸ h2)
              simp [iv, this, a_not h4]
          · have : m ≠ n := fun e => h3 (e ▸ h1)
            simp [iv, this, a_not h3]
        · simp [a_not h2]
      · simp [a_not h1]
    rw [this]; simp only [col]; simp [iv, e, star]

omit [Fintype V] in
theorem bracket (k : ℤ) (x y z w : V) (e0 : ¬ (x = z ∧ y = w)) :
    1 + iv (x = y) + iv (z = w) - iv (x = y ∧ y = z) - iv (y = z ∧ z = w)
        - (2 * k - 5) * iv (x = w) + (k - 4) * iv (x = y ∧ y = w) + (k - 4) * iv (x = z ∧ z = w)
        + (k - 3) * iv (x ≠ z) + (k - 3) * iv (y ≠ w) = iv (x ≠ w) * (iv (z ≠ x) * (k - 1 - iv (y ≠ x))
        + iv (y ≠ w) * (k - 1 - iv (z ≠ w)) - iv (z ≠ x) * iv (y ≠ w)) := by
  by_cases e3 : x = w
  · subst e3
    by_cases e1 : x = z
    · subst e1
      have e2 : y ≠ x := fun h => e0 ⟨rfl, h⟩
      simp [iv, e2, e2.symm]; ring
    · by_cases e2 : y = x
      · subst e2; simp [iv, e1, Ne.symm e1]; ring
      · simp [iv, e1, e2, Ne.symm e1, Ne.symm e2]; ring
  · by_cases e1 : x = z
    · subst e1
      have e2 : y ≠ w := fun h => e0 ⟨rfl, h⟩
      by_cases e4 : x = y
      · subst e4; simp [iv, e3]; ring
      · simp [iv, e2, e3, e4]; ring
    · by_cases e2 : y = w
      · subst e2
        by_cases e4 : z = y
        · subst e4; simp [iv, e1, Ne.symm e1]; ring
        · simp [iv, e1, e3, e4, Ne.symm e1, Ne.symm e3, Ne.symm e4]; ring
      · by_cases e4 : x = y
        · subst e4
          by_cases e5 : z = w
          · subst e5; simp [iv, e1, Ne.symm e1]; ring
          · simp [iv, e1, e2, e5, Ne.symm e1]; ring
        · by_cases e5 : z = w
          · subst e5; simp [iv, e1, e2, e4, Ne.symm e1, Ne.symm e4]; ring
          · simp [iv, e1, e2, e3, e4, e5, Ne.symm e1, Ne.symm e4]; ring

/-- **The swap from 20 planar patterns**, in any Moore graph of diameter two and degree `k`. -/
theorem swap_formula (h : Moore G k) (x y z w : V) :
    (k - 1) * (iv (x = z) * iv (y = w)) =
      (k - 1) * (iv (x = z) * (a G x y * a G x w) + iv (y = w) * (a G x y * a G y z)
        - a G x y * a G y z * a G z w * a G w x + small G k x y z w)
      - (big₁ G x y z w - big₂ G x y z w - big₃ G x y z w + big₄ G x y z w) := by
  have hb : big₁ G x y z w - big₂ G x y z w - big₃ G x y z w + big₄ G x y z w =
      star G x y z w * ((k - 1) * (iv (x ≠ w) * (iv (z ≠ x) * (k - 1 - iv (y ≠ x))
        + iv (y ≠ w) * (k - 1 - iv (z ≠ w)) - iv (z ≠ x) * iv (y ≠ w)))) := by
    rw [bigs h.toShort, star, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    by_cases hx : G.Adj m x
    · by_cases hy : G.Adj m y
      · by_cases hz : G.Adj m z
        · by_cases hw : G.Adj m w
          · rw [bigs_star h hx hy hz hw]
          · simp [a_not hw]
        · simp [a_not hz]
      · simp [a_not hy]
    · simp [a_not hx]
  have h1 := crossing h.toShort x y z w
  have h2 := two_sub h.toShort x y z w
  have h3 : two G y z w x - iv (y = w) * (cn G x y * cn G y z) = iv (y ≠ w) * star G x y z w := by
    have e1 : star G y z w x = star G x y z w := sum_congr rfl fun _ _ => by ring
    have e2 : cn G y x = cn G x y := sum_congr rfl fun t _ => by rw [a_symm y t, a_symm t x]; ring
    rw [← e1, ← two_sub h.toShort y z w x, e2]; ring
  have sq : ∀ m u : V, a G m u * a G m u = a G m u := fun m u => by
    rcases a_zo (G := G) m u with h | h <;> simp [h]
  have sc : ∀ u v, cn G u v = ∑ m, a G m u * a G m v := fun u v =>
    sum_congr rfl fun m _ => by rw [a_symm u m]
  have s1 : iv (x = y ∧ y = z) * cn G x w = iv (x = y ∧ y = z) * star G x y z w := by
    by_cases e : x = y ∧ y = z
    · obtain ⟨rfl, rfl⟩ := e; simp [sc, star, sq]
    · simp [iv, e]
  have s2 : iv (y = z ∧ z = w) * cn G x y = iv (y = z ∧ z = w) * star G x y z w := by
    by_cases e : y = z ∧ z = w
    · obtain ⟨rfl, rfl⟩ := e; simp [sc, star, mul_assoc, sq]
    · simp [iv, e]
  have s3 : iv (x = y ∧ y = w) * cn G x z = iv (x = y ∧ y = w) * star G x y z w := by
    by_cases e : x = y ∧ y = w
    · obtain ⟨rfl, rfl⟩ := e
      simp only [sc, star, sq]
      congr 1; exact sum_congr rfl fun m _ => by rw [mul_right_comm, sq]
    · simp [iv, e]
  have s4 : iv (x = z ∧ z = w) * cn G x y = iv (x = z ∧ z = w) * star G x y z w := by
    by_cases e : x = z ∧ z = w
    · obtain ⟨rfl, rfl⟩ := e
      simp only [sc, star]
      congr 1; exact sum_congr rfl fun m _ => by
        rcases a_zo (G := G) m x with h | h <;> simp [h]
    · simp [iv, e]
  have s5 : iv (x = z) * iv (y = w) * star G x y z w =
      iv (x = z) * iv (y = w) * (1 - a G x y + iv (x = y) * (k - 1)) := by
    by_cases e1 : x = z
    · subst e1
      by_cases e2 : y = w
      · subst e2
        have : star G x y x y = cn G x y := by
          rw [sc]; exact sum_congr rfl fun m _ => by
            rcases a_zo (G := G) m x with h | h <;> rcases a_zo (G := G) m y with h' | h' <;> simp [h, h']
        rw [this, cn, h.sq]; simp [iv]
      · simp [iv, e2]
    · simp [iv, e1]
  rw [hb, small, h2, h3, s1, s2, s3, s4]
  by_cases e0 : x = z ∧ y = w
  · obtain ⟨rfl, rfl⟩ := e0
    by_cases e : x = y
    · subst e
      simp only [iv, a_self, and_self, if_true, ne_eq, not_true_eq_false, if_false] at s5 ⊢
      linear_combination 2 * ((k : ℤ) - 1) * s5
    · simp only [iv, e, Ne.symm e, a_symm y x, and_self, if_true, ne_eq, not_true_eq_false, not_false_eq_true,
        if_false, false_and, and_false] at h1 s5 ⊢
      linear_combination ((k : ℤ) - 1) * (h1 - s5)
  · have h0 : iv (x = z) * iv (y = w) = 0 := by
      by_cases e : x = z
      · have : y ≠ w := fun e' => e0 ⟨e, e'⟩
        simp [iv, this]
      · simp [iv, e]
    rw [h0, mul_zero] at h1
    have all : iv (x = y ∧ y = z ∧ z = w) = 0 := if_neg fun e => e0 ⟨e.1.trans e.2.1, e.2.1.trans e.2.2⟩
    rw [h0, all]
    have br := bracket (k : ℤ) x y z w e0
    linear_combination ((k : ℤ) - 1) * h1 - ((k : ℤ) - 1) * star G x y z w * br

/-! ### The formula of the paper, in any graph without triangles or 4-cycles -/

/-- The three planar terms of a crossing, with their signs. -/
def cross (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 3) (p q p' q' : V) : ℤ :=
  match c with
  | 0 => iv (p = p') * (a G p q * a G p q')
  | 1 => iv (q = q') * (a G p q * a G q p')
  | 2 => -(a G p q * a G q p' * a G p' q' * a G q' p)

theorem cross_sum (h : Short G) (p q p' q' : V) :
    ∑ c, cross G c p q p' q' = iv (p = p') * (iv (q = q') * a G p q) := by
  rw [Fin.sum_univ_three]; simp only [cross]; linarith [crossing h p q p' q']

/-- The signed pattern of Theorem 3.1 for the choices `c₁, c₂, c₃` at the three crossings. -/
def pat (G : SimpleGraph V) [DecidableRel G.Adj] (c₁ c₂ c₃ : Fin 3) (x y z w : V) : ℤ :=
  ∑ m₁, ∑ b₁, ∑ f₁, ∑ m₂, ∑ y₁, ∑ m₃, ∑ z₁, ∑ b₂, ∑ f₂,
    cross G c₁ m₁ y m₂ y₁ * cross G c₂ m₂ z m₃ z₁ * cross G c₃ f₁ b₁ f₂ b₂ *
      (a G m₁ x * a G m₃ w * a G b₁ y₁ * a G b₂ w * a G f₁ x * a G f₂ z₁)

/-- number of pentagons `x m y b f` -/
def pent (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℤ :=
  ∑ m, ∑ b, ∑ f, iv (x ≠ y ∧ b ≠ m ∧ f ≠ m ∧ b ≠ x ∧ f ≠ y) *
    (a G x m * a G m y * a G y b * a G b f * a G f x)

omit [DecidableEq V] in
theorem comm9 (F : Fin 3 → V → V → V → V → V → V → V → V → V → ℤ) :
    ∑ c, ∑ v₁, ∑ v₂, ∑ v₃, ∑ v₄, ∑ v₅, ∑ v₆, ∑ v₇, ∑ v₈, ∑ v₉, F c v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ =
      ∑ v₁, ∑ v₂, ∑ v₃, ∑ v₄, ∑ v₅, ∑ v₆, ∑ v₇, ∑ v₈, ∑ v₉, ∑ c, F c v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ := by
  iterate 8 (rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_)
  exact sum_comm

theorem pat_sum (h : Short G) (x y z w : V) :
    ∑ c₁, ∑ c₂, ∑ c₃, pat G c₁ c₂ c₃ x y z w = ∑ m, ∑ b, ∑ f,
      (a G m x * a G m y * a G m z * a G m w) * (a G b y * a G b w) * (a G f x * a G f b * a G f z) := by
  have e : ∑ c₁, ∑ c₂, ∑ c₃, pat G c₁ c₂ c₃ x y z w =
      ∑ m₁, ∑ b₁, ∑ f₁, ∑ m₂, ∑ y₁, ∑ m₃, ∑ z₁, ∑ b₂, ∑ f₂,
        (∑ c₁, cross G c₁ m₁ y m₂ y₁) * (∑ c₂, cross G c₂ m₂ z m₃ z₁) * (∑ c₃, cross G c₃ f₁ b₁ f₂ b₂) *
      (a G m₁ x * a G m₃ w * a G b₁ y₁ * a G b₂ w * a G f₁ x * a G f₂ z₁) := by
    unfold pat
    rw [sum_congr rfl fun c₁ _ => (sum_congr rfl fun c₂ _ => comm9 _).trans (comm9 _), comm9]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
        simp only [Fin.sum_univ_three]; ring
  rw [e]
  simp only [cross_sum h]
  refine sum_congr rfl fun m _ => sum_congr rfl fun b _ => sum_congr rfl fun f _ => ?_
  have r : ∀ m₂ y₁ m₃ z₁ b₂ f₂, iv (m = m₂) * (iv (y = y₁) * a G m y) * (iv (m₂ = m₃) * (iv (z = z₁) * a G m₂ z)) *
      (iv (f = f₂) * (iv (b = b₂) * a G f b)) *
      (a G m x * a G m₃ w * a G b y₁ * a G b₂ w * a G f x * a G f₂ z₁) =
      iv (m = m₂) * (iv (y = y₁) * (iv (m₂ = m₃) * (iv (z = z₁) * (iv (b = b₂) * (iv (f = f₂) *
        (a G m y * a G m₂ z * a G f b * (a G m x * a G m₃ w * a G b y₁ * a G b₂ w * a G f x * a G f₂ z₁))))))) :=
    fun _ _ _ _ _ _ => by ring
  simp only [r, ← mul_sum, col]
  ring

/-- **Theorem 3.1**: the 27 signed planar patterns count pentagons on the swap. -/
theorem pentagon_formula (h : Short G) (x y z w : V) :
    ∑ c₁, ∑ c₂, ∑ c₃, pat G c₁ c₂ c₃ x y z w = iv (x = z) * iv (y = w) * pent G x y := by
  rw [pat_sum h]
  simp only [pent, mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun b _ => sum_congr rfl fun f _ => ?_
  by_cases all : G.Adj m x ∧ G.Adj m y ∧ G.Adj b y ∧ G.Adj f x ∧ G.Adj f b
  · obtain ⟨mx, my, bY, fx, fb⟩ := all
    have t := h.tri
    have bm : b ≠ m := fun e => t _ _ _ fx mx.symm (e ▸ fb)
    have fm : f ≠ m := fun e => t _ _ _ fb bY (e ▸ my)
    have xy : x ≠ y := fun e => t _ _ _ fb bY (e ▸ fx)
    have bx : b ≠ x := fun e => t _ _ _ mx (e ▸ bY) my
    have fy : f ≠ y := fun e => t _ _ _ my (e ▸ fx) mx
    rw [a_symm x m, a_symm y b, a_symm b f, a_of mx, a_of my, a_of bY, a_of fx, a_of fb]
    by_cases o : G.Adj m z ∧ G.Adj m w ∧ G.Adj b w ∧ G.Adj f z
    · obtain ⟨mz, mw, bw, fz⟩ := o
      have e1 : x = z := (h.quad x z m f mx.symm mz fx.symm fz).resolve_right (Ne.symm fm)
      have e2 : y = w := (h.quad y w m b my.symm mw bY.symm bw).resolve_right (Ne.symm bm)
      subst e1 e2
      simp [iv, a_of mx, a_of my, a_of bY, a_of fx, xy, bm, fm, bx, fy]
    · have : ¬ (x = z ∧ y = w) := by rintro ⟨rfl, rfl⟩; exact o ⟨mx, my, bY, fx⟩
      have l : a G m z * a G m w * a G b w * a G f z = 0 := by
        by_contra hne
        refine o ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hh <;> simp [a_not hh] at hne
      have l' : iv (x = z) * iv (y = w) = 0 := by
        by_cases e : x = z
        · have : y ≠ w := fun e' => this ⟨e, e'⟩
          simp [iv, this]
        · simp [iv, e]
      rw [l']; linear_combination l
  · have l : a G m x * a G m y * a G b y * a G f x * a G f b = 0 := by
      by_contra hne
      refine all ⟨?_, ?_, ?_, ?_, ?_⟩ <;> by_contra hh <;> simp [a_not hh] at hne
    rw [a_symm x m, a_symm y b, a_symm b f]
    linear_combination (a G m z * a G m w * a G b w * a G f z -
      iv (x = z) * iv (y = w) * iv (x ≠ y ∧ b ≠ m ∧ f ≠ m ∧ b ≠ x ∧ f ≠ y)) * l

/-- In a Moore graph every pair at distance two gives `k - 1` pentagons. -/
theorem pent_moore (h : Moore G k) {x y : V} (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    pent G x y = (k : ℤ) - 1 := by
  obtain ⟨m, h1, h2⟩ := h.diam x y hxy hn
  have inner : ∀ b, ∑ f, iv (x ≠ y ∧ b ≠ m ∧ f ≠ m ∧ b ≠ x ∧ f ≠ y) *
      (a G x m * a G m y * a G y b * a G b f * a G f x) = a G y b - iv (m = b) := fun b => by
    by_cases hb : G.Adj y b
    · by_cases e : m = b
      · subst e; simp [iv, a_of hb]
      · have bx : b ≠ x := fun e => hn (e ▸ hb).symm
        have bn : ¬ G.Adj b x := fun h3 => (h.quad x y m b h1 h2 h3.symm hb.symm).elim hxy e
        have : ∑ f, a G b f * a G f x = 1 := by rw [h.sq, a_not bn, if_neg bx]; ring
        have one : a G y b - iv (m = b) = 1 := by simp [iv, e, a_of hb]
        rw [one, ← this]
        refine sum_congr rfl fun f _ => ?_
        by_cases h3 : G.Adj b f
        · by_cases h4 : G.Adj f x
          · have fm : f ≠ m := fun e => h.tri _ _ _ hb h3 (e ▸ h2.symm)
            have fy : f ≠ y := fun e => hn (e ▸ h4).symm
            simp [iv, hxy, Ne.symm e, bx, fm, fy, a_of h1, a_of h2, a_of hb]
          · simp [a_not h4]
        · simp [a_not h3]
    · have : m ≠ b := fun e => hb (e ▸ h2.symm)
      simp [a_not hb, iv, this]
  rw [pent, sum_eq_single m]
  · simp only [inner, sum_sub_distrib, h.row]; simp [iv]
  · intro n _ hnm
    refine sum_eq_zero fun b _ => sum_eq_zero fun f _ => ?_
    by_cases h3 : G.Adj x n
    · by_cases h4 : G.Adj n y
      · exact absurd ((h.quad x y n m h3 h4 h1 h2).resolve_left hxy) hnm
      · simp [a_not h4]
    · simp [a_not h3]
  · simp

end PlanarSwap
