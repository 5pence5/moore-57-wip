/-
The examples with 22 and 23 branches at degree 57 (paper 2), each excluded by one pair of leaves.

Both are translation patterns over the group `C₂³ × C₇` of order 56: the leaf `h` of the branch `q` is
joined to the leaf `h + U q r` of the branch `r`. The search for a transversal through the chosen pair is
run by the kernel; the certificate only names the branch to use at each step.
-/
import PotentialSubgraphs.Basic

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

namespace Potential

section Translation

variable {t : ℕ} {A : Type} [AddCommGroup A]

/-- translation pattern -/
def trans (U : Fin t → Fin t → A) (h : ∀ q r, U r q = -U q r) : SimpleGraph (Fin t × A) where
  Adj u v := u.1 ≠ v.1 ∧ v.2 = u.2 + U u.1 v.1
  symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, by rw [h2, h u.1 v.1]; simp⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- `d` is the difference of two leaves in the branches `q`, `r` with a path of length one or two -/
def Near (U : Fin t → Fin t → A) (q r : Fin t) (d : A) : Prop :=
  d = U q r ∨ ∃ s, s ≠ q ∧ s ≠ r ∧ d = U q s + U s r

/-- A translation pattern is a potential subgraph when, for any two branches, the differences
`U q r` and `U q s + U s r` are all different. -/
theorem trans_potential (U : Fin t → Fin t → A) (h : ∀ q r, U r q = -U q r)
    (h1 : ∀ q r, q ≠ r → ∀ s, s ≠ q → s ≠ r → U q s + U s r ≠ U q r)
    (h2 : ∀ q r, q ≠ r → ∀ s, s ≠ q → s ≠ r → ∀ s', s' ≠ q → s' ≠ r →
      U q s + U s r = U q s' + U s' r → s = s') : IsPotential (trans U h) where
  inside b x y h := h.1 rfl
  matching b c hbc x := ⟨x + U b c, ⟨hbc, rfl⟩, fun y hy => hy.2⟩
  tri := by
    rintro ⟨q, x⟩ ⟨s, y⟩ ⟨r, z⟩ ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    dsimp only at *
    refine h1 q r c1 s (Ne.symm a1) b1 ?_
    apply add_left_cancel (a := x)
    rw [← c2, b2, a2, add_assoc]
  quad := by
    rintro ⟨q, x⟩ ⟨r, y⟩ ⟨s, z⟩ ⟨s', z'⟩ hne ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ ⟨d1, d2⟩
    dsimp only at *
    have e1 : y = x + (U q s + U s r) := by
      have : x + U q s = y + U r s := a2.symm.trans b2
      rw [h r s, ← add_assoc, this]; abel
    have e2 : y = x + (U q s' + U s' r) := by
      have : x + U q s' = y + U r s' := c2.symm.trans d2
      rw [h r s', ← add_assoc, this]; abel
    have hqr : q ≠ r := by
      rintro rfl
      apply hne
      rw [h q s] at e1
      simp at e1
      rw [e1]
    obtain rfl := h2 q r hqr s (Ne.symm a1) (Ne.symm b1) s' (Ne.symm c1) (Ne.symm d1)
      (add_left_cancel (e1.symm.trans e2))
    rw [a2, c2]

theorem trans_far {U : Fin t → Fin t → A} {h : ∀ q r, U r q = -U q r} {q r : Fin t} (hqr : q ≠ r)
    {x y : A} : (¬(trans U h).Adj (q, x) (r, y) ∧
      ∀ w, ¬((trans U h).Adj (q, x) w ∧ (trans U h).Adj (r, y) w)) ↔ ¬Near U q r (y - x) := by
  constructor
  · rintro ⟨h1, h2⟩ (h3 | ⟨s, s1, s2, h3⟩)
    · exact h1 ⟨hqr, by dsimp only; rw [← h3]; abel⟩
    · refine h2 (s, x + U q s) ⟨⟨s1.symm, rfl⟩, ⟨s2.symm, ?_⟩⟩
      dsimp only
      rw [h s r, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_assoc, ← h3]; abel
  · intro h1
    refine ⟨fun h2 => h1 (.inl ?_), ?_⟩
    · have := h2.2; dsimp only at this; rw [this]; abel
    · rintro ⟨s, z⟩ ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
      dsimp only at *
      refine h1 (.inr ⟨s, a1.symm, b1.symm, ?_⟩)
      have : x + U q s = y + U r s := a2.symm.trans b2
      rw [h r s, ← sub_eq_add_neg, eq_sub_iff_add_eq, sub_add_eq_add_sub, ← this]; abel

end Translation

/-! ### The group and its codes -/

abbrev A := (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 7

/-- the element with code `b + 8 c` -/
def dec (n : ℕ) : A := (((n % 8 % 2 : ℕ), (n % 8 / 2 % 2 : ℕ), (n % 8 / 4 : ℕ)), (n / 8 : ℕ))

def add (k h : ℕ) : ℕ := Nat.xor (k % 8) (h % 8) + 8 * ((k / 8 + h / 8) % 7)

def dif (k h : ℕ) : ℕ := Nat.xor (k % 8) (h % 8) + 8 * ((k / 8 + 7 - h / 8) % 7)

theorem dec_surj : ∀ a : A, ∃ n : Fin 56, dec n = a := by decide +kernel

theorem dec_inj : ∀ a b : Fin 56, dec a = dec b → a = b := by decide +kernel

theorem dec_add : ∀ a b : Fin 56, dec (add a b) = dec a + dec b ∧ add a b < 56 := by decide +kernel

theorem dec_dif : ∀ a b : Fin 56, dec (dif a b) = dec a - dec b ∧ dif a b < 56 := by decide +kernel

/-- entry of the table of translations -/
def ent (t u q r : ℕ) : ℕ := u / 2 ^ (6 * (t * q + r)) % 64

/-- entry of the table of middle branches -/
def mid (t s q r d : ℕ) : ℕ := s / 2 ^ (5 * (56 * (t * q + r) + d)) % 32

def U (t u : ℕ) (q r : Fin t) : A := dec (ent t u q r)

/-- The two tables fit: the translations are antisymmetric, and the middle branch can be read off from
the difference. -/
structure Valid (t u s : ℕ) : Prop where
  diag : ∀ q : Fin t, ent t u q q = 0
  lt : ∀ q r : Fin t, ent t u q r < 56
  anti : ∀ q r : Fin t, add (ent t u q r) (ent t u r q) = 0
  mid : ∀ q r : Fin t, q ≠ r → ∀ m : Fin t, m ≠ r →
    mid t s q r (add (ent t u q m) (ent t u m r)) = m

section
variable {t u s : ℕ}

theorem U_neg (h : Valid t u s) (q r : Fin t) : U t u r q = -U t u q r := by
  have h1 := (dec_add ⟨_, h.lt q r⟩ ⟨_, h.lt r q⟩).1
  dsimp only at h1
  rw [h.anti q r] at h1
  exact eq_neg_of_add_eq_zero_right (h1.symm.trans (by decide))

theorem U_self (h : Valid t u s) (q : Fin t) : U t u q q = 0 := by
  rw [U, h.diag]; decide

theorem U_mid (h : Valid t u s) {q r m m' : Fin t} (hqr : q ≠ r) (hm : m ≠ r) (hm' : m' ≠ r)
    (e : U t u q m + U t u m r = U t u q m' + U t u m' r) : m = m' := by
  have h1 := dec_add ⟨_, h.lt q m⟩ ⟨_, h.lt m r⟩
  have h2 := dec_add ⟨_, h.lt q m'⟩ ⟨_, h.lt m' r⟩
  have h3 := dec_inj ⟨_, h1.2⟩ ⟨_, h2.2⟩ (h1.1.trans (e.trans h2.1.symm))
  have h4 := h.mid q r hqr m hm
  have h5 := h.mid q r hqr m' hm'
  simp only [Fin.mk.injEq] at h3
  rw [h3, h5] at h4
  exact (Fin.ext h4).symm

theorem valid_potential (h : Valid t u s) : IsPotential (trans (U t u) (U_neg h)) :=
  trans_potential _ _
    (fun q r hqr m h1 h2 e => h1 (U_mid h hqr h2 hqr (by rw [e, U_self h, zero_add])))
    (fun q r hqr m _ h2 m' _ h4 e => U_mid h hqr h2 h4 e)

theorem far_of (h : Valid t u s) (q r : Fin t) (hqr : q ≠ r) (x y : ℕ) (hx : x < 56) (hy : y < 56)
    (hd : ∀ m : Fin t, m ≠ r → add (ent t u q m) (ent t u m r) ≠ dif y x) :
    ¬(trans (U t u) (U_neg h)).Adj (q, dec x) (r, dec y) ∧
      ∀ w, ¬((trans (U t u) (U_neg h)).Adj (q, dec x) w ∧
        (trans (U t u) (U_neg h)).Adj (r, dec y) w) := by
  rw [trans_far hqr]
  have h1 := dec_dif ⟨y, hy⟩ ⟨x, hx⟩
  have key : ∀ m : Fin t, m ≠ r → dec y - dec x ≠ U t u q m + U t u m r := fun m hm e => by
    have h2 := dec_add ⟨_, h.lt q m⟩ ⟨_, h.lt m r⟩
    have h3 := dec_inj ⟨_, h2.2⟩ ⟨_, h1.2⟩ (h2.1.trans (e.symm.trans h1.1.symm))
    exact hd m hm (congrArg Fin.val h3)
  rintro (e | ⟨m, -, hm, e⟩)
  · exact key q hqr (by rw [e, U_self h, zero_add])
  · exact key m hm e

/-! ### The search -/

/-- every difference marked in `D` comes from a path of length one or two -/
def Marks (t u s D : ℕ) : Prop := ∀ q r : Fin t, ∀ d : Fin 56,
  D.testBit (56 * (t * q + r) + d) = true → q ≠ r ∧ mid t s q r d < t ∧ mid t s q r d ≠ r ∧
    add (ent t u q (mid t s q r d)) (ent t u (mid t s q r d) r) = d

/-- bits `0, 56, 112, …, 56 * 23` -/
def rep : ℕ := (2 ^ 1344 - 1) / (2 ^ 56 - 1)

/-- move the marked bits up by `a` or down by `b` -/
def step (a M b M' x : ℕ) : ℕ := Nat.lor (Nat.land (x <<< a) (rep * M)) (Nat.land (x >>> b) (rep * M'))

/-- in every block of 56 bits, translate by `h` -/
def sig (h i : ℕ) : ℕ := 56 * (i / 56) + dif (i % 56) h

def Good (g a M b M' : ℕ) : Prop := rep * M < 2 ^ 1344 ∧ rep * M' < 2 ^ 1344 ∧ ∀ i : Fin 1344,
  ((rep * M).testBit i = true → a ≤ i ∧ i - a = sig g i) ∧
  ((rep * M').testBit i = true → i + b = sig g i)

theorem step_bit {g a M b M' : ℕ} (h : Good g a M b M') (x i : ℕ)
    (hi : (step a M b M' x).testBit i = true) : x.testBit (sig g i) = true := by
  have hi' : (((x <<< a) &&& (rep * M)) ||| ((x >>> b) &&& (rep * M'))).testBit i = true := hi
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.or_eq_true, Bool.and_eq_true] at hi'
  have lt : ∀ N, N < 2 ^ 1344 → N.testBit i = true → i < 1344 := fun N hN h1 => by
    by_contra h2
    rw [Nat.testBit_lt_two_pow (hN.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 h2)))] at h1
    exact Bool.false_ne_true h1
  rcases hi' with ⟨⟨h1, h2⟩, h3⟩ | ⟨h2, h3⟩
  · rw [← ((h.2.2 ⟨i, lt _ h.1 h3⟩).1 h3).2]; exact h2
  · rw [← (h.2.2 ⟨i, lt _ h.2.1 h3⟩).2 h3, add_comm]; exact h2

theorem good1 : Good 1 1 0xAAAAAAAAAAAAAA 1 0x55555555555555 := by unfold Good; decide +kernel
theorem good2 : Good 2 2 0xCCCCCCCCCCCCCC 2 0x33333333333333 := by unfold Good; decide +kernel
theorem good4 : Good 4 4 0xF0F0F0F0F0F0F0 4 0x0F0F0F0F0F0F0F := by unfold Good; decide +kernel
theorem good8 : ∀ c : Fin 7, Good (8 * c) (8 * c) (2 ^ 56 - 2 ^ (8 * c.1)) (56 - 8 * c)
    (2 ^ (8 * c.1) - 1) := by unfold Good; decide +kernel

/-- translate every block by `h` -/
def tr (h x : ℕ) : ℕ :=
  step (8 * (h / 8)) (2 ^ 56 - 2 ^ (8 * (h / 8))) (56 - 8 * (h / 8)) (2 ^ (8 * (h / 8)) - 1)
    (bif h.testBit 2 then step 4 0xF0F0F0F0F0F0F0 4 0x0F0F0F0F0F0F0F (tr2 h x) else tr2 h x)
where
  tr2 (h x : ℕ) : ℕ :=
    bif h.testBit 1 then step 2 0xCCCCCCCCCCCCCC 2 0x33333333333333 (tr1 h x) else tr1 h x
  tr1 (h x : ℕ) : ℕ := bif h.testBit 0 then step 1 0xAAAAAAAAAAAAAA 1 0x55555555555555 x else x

theorem sig_comp : ∀ k h : Fin 56, dif k (8 * (h / 8)) < 56 ∧
    (fun k => bif h.1.testBit 0 then dif k 1 else k) ((fun k => bif h.1.testBit 1 then dif k 2 else k)
      ((fun k => bif h.1.testBit 2 then dif k 4 else k) (dif k (8 * (h / 8))))) = dif k h := by
  decide +kernel

theorem dif_lt : ∀ k h : Fin 56, dif k h < 56 := by decide +kernel

theorem tr_bit (x r : ℕ) (h k : Fin 56) (hi : (tr h x).testBit (56 * r + k) = true) :
    x.testBit (56 * r + dif k h) = true := by
  have sg : ∀ g k : ℕ, k < 56 → sig g (56 * r + k) = 56 * r + dif k g := fun g k hk => by
    rw [sig, show (56 * r + k) / 56 = r by omega, show (56 * r + k) % 56 = k by omega]
  have hc : h.1 / 8 < 7 := by omega
  have h1 := step_bit (good8 ⟨_, hc⟩) _ _ hi
  rw [sg _ _ k.2] at h1
  obtain ⟨hlt, hcomp⟩ := sig_comp k h
  rw [← hcomp]
  generalize dif k (8 * (h.1 / 8)) = k1 at h1 hlt ⊢
  dsimp only
  have h2 : (tr.tr2 h x).testBit (56 * r + bif h.1.testBit 2 then dif k1 4 else k1) = true := by
    cases hb : h.1.testBit 2 <;> rw [hb] at h1
    · exact h1
    · have := step_bit good4 _ _ h1
      rwa [sg 4 k1 hlt] at this
  have hlt2 : (bif h.1.testBit 2 then dif k1 4 else k1) < 56 := by
    cases h.1.testBit 2
    exacts [hlt, dif_lt ⟨k1, hlt⟩ 4]
  generalize (bif h.1.testBit 2 then dif k1 4 else k1) = k2 at h2 hlt2 ⊢
  have h3 : (tr.tr1 h x).testBit (56 * r + bif h.1.testBit 1 then dif k2 2 else k2) = true := by
    rw [tr.tr2] at h2
    cases hb : h.1.testBit 1 <;> rw [hb] at h2
    · exact h2
    · have := step_bit good2 _ _ h2
      rwa [sg 2 k2 hlt2] at this
  have hlt3 : (bif h.1.testBit 1 then dif k2 2 else k2) < 56 := by
    cases h.1.testBit 1
    exacts [hlt2, dif_lt ⟨k2, hlt2⟩ 2]
  generalize (bif h.1.testBit 1 then dif k2 2 else k2) = k3 at h3 hlt3 ⊢
  rw [tr.tr1] at h3
  cases hb : h.1.testBit 0 <;> rw [hb] at h3
  · exact h3
  · have := step_bit good1 _ _ h3
    rwa [sg 1 k3 hlt3] at this

/-- the part of `D` for the branch `q` -/
def row (t D q : ℕ) : ℕ := D >>> (56 * (t * q)) % 2 ^ (56 * t)

/-- `f x`, with `x` evaluated first -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.casesOn x (f 0) (fun n => f (n + 1))

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

/-- Depth-first search for a transversal. The bit `56 r + k` of `Z` says that the leaf `k` of the branch
`r` is no longer possible. The certificate `c` lists in base 32 the branch to use at each step.
The answer is the unused part of the certificate, when no transversal was found. -/
def run (t D : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | n + 1, Z, c =>
    if c % 32 < t then
      force (Z >>> (56 * (c % 32)) % 2 ^ 56) fun F =>
      force (row t D (c % 32)) fun R =>
      (List.range 56).foldl (fun o k => o.bind fun c' =>
        if F.testBit k then some c' else
          force (Nat.lor Z (tr k R)) fun Z' => force c' fun c' => run t D n Z' c') (some (c / 32))
    else none

theorem foldl_some {α : Type} (g : ℕ → α → Option α) (l : List ℕ) (o : Option α) (a : α)
    (h : l.foldl (fun o k => o.bind (g k)) o = some a) :
    (∃ b, o = some b) ∧ ∀ k ∈ l, ∃ b b', g k b = some b' := by
  induction l generalizing o with
  | nil => exact ⟨⟨a, h⟩, by simp⟩
  | cons k l ih =>
    obtain ⟨⟨b, hb⟩, h2⟩ := ih _ h
    obtain ⟨b', rfl, h3⟩ := Option.bind_eq_some_iff.1 hb
    exact ⟨⟨b', rfl⟩, List.forall_mem_cons.2 ⟨⟨_, _, h3⟩, h2⟩⟩

/-- the bits of `Z` are leaves that are not in `T` -/
def Out (T : Fin t → A) (Z : ℕ) : Prop :=
  ∀ (r : Fin t) (k : Fin 56), Z.testBit (56 * r + k) = true → T r ≠ dec k

theorem Out.or {T : Fin t → A} {Z Z' : ℕ} (h : Out T Z) (h' : Out T Z') : Out T (Nat.lor Z Z') := by
  intro r k hk
  have hk' : (Z ||| Z').testBit (56 * r + k) = true := hk
  rw [Nat.testBit_or, Bool.or_eq_true] at hk'
  exact hk'.elim (h r k) (h' r k)

theorem out_row (h : Valid t u s) {D : ℕ} (hD : Marks t u s D) {T : Fin t → A}
    (hT : Transversal (trans (U t u) (U_neg h)) T) (q : Fin t) (x : Fin 56) (hx : T q = dec x) :
    Out T (tr x (row t D q)) := by
  intro r k hk hr
  have h1 := tr_bit _ _ _ _ hk
  have h3 := dec_dif k x
  have hlt : 56 * r.1 + dif k x < 56 * t := by have := r.2; have := h3.2; omega
  rw [row, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, ← add_assoc, ← mul_add,
    Bool.and_eq_true] at h1
  obtain ⟨hne, hm1, hm2, e⟩ := hD q r ⟨_, h3.2⟩ h1.2
  obtain ⟨m, hm'⟩ : ∃ m : Fin t, m.1 = mid t s q r (dif k x) := ⟨⟨_, hm1⟩, rfl⟩
  dsimp only at hm2 e
  rw [← hm'] at hm2 e
  have hm : m ≠ r := fun e' => hm2 (by rw [e'])
  have h4 := (trans_far (h := U_neg h) hne).1 (hT q r hne)
  apply h4
  have h5 := (dec_add ⟨_, h.lt q m⟩ ⟨_, h.lt m r⟩).1
  dsimp only at h5
  rw [e, h3.1, ← hr, ← hx] at h5
  have h6 : T r - T q = U t u q m + U t u m r := h5
  rw [h6]
  by_cases hmi : m = q
  · left; rw [hmi, U_self h, zero_add]
  · right; exact ⟨m, hmi, hm, rfl⟩

theorem run_sound (h : Valid t u s) {D : ℕ} (hD : Marks t u s D) {T : Fin t → A}
    (hT : Transversal (trans (U t u) (U_neg h)) T) (n : ℕ) :
    ∀ Z c : ℕ, Out T Z → ¬∃ c', run t D n Z c = some c' := by
  induction n with
  | zero => rintro Z c - ⟨c', h1⟩; simp [run] at h1
  | succ n ih =>
    rintro Z c hZ ⟨c', h1⟩
    rw [run] at h1
    split_ifs at h1 with hr
    simp only [force_eq] at h1
    obtain ⟨k, hk⟩ := dec_surj (T ⟨_, hr⟩)
    obtain ⟨-, h3⟩ := foldl_some _ _ _ _ h1
    obtain ⟨b, b', hb⟩ := h3 k (List.mem_range.2 k.2)
    have h2 : ¬(Z >>> (56 * (c % 32)) % 2 ^ 56).testBit k = true := fun h2 => by
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true] at h2
      exact hZ ⟨_, hr⟩ k h2.2 hk.symm
    rw [ite_eq_right h2] at hb
    exact ih _ _ (hZ.or (out_row h hD hT ⟨_, hr⟩ k hk.symm)) ⟨_, hb⟩

theorem pair_of_search (h : Valid t u s) {D : ℕ} (hD : Marks t u s D) {q r : Fin t} (hqr : q ≠ r)
    {x y n c : ℕ} (hx : x < 56) (hy : y < 56)
    (hd : ∀ m : Fin t, m ≠ r → add (ent t u q m) (ent t u m r) ≠ dif y x)
    (hs : (run t D n (Nat.lor (tr x (row t D q)) (tr y (row t D r))) c).isSome = true) :
    (¬(trans (U t u) (U_neg h)).Adj (q, dec x) (r, dec y) ∧
      ∀ w, ¬((trans (U t u) (U_neg h)).Adj (q, dec x) w ∧
        (trans (U t u) (U_neg h)).Adj (r, dec y) w)) ∧
    ¬∃ T, Transversal (trans (U t u) (U_neg h)) T ∧ T q = dec x ∧ T r = dec y := by
  refine ⟨far_of h q r hqr x y hx hy hd, ?_⟩
  rintro ⟨T, hT, h1, h2⟩
  have o1 : Out T (tr x (row t D q)) := out_row h hD hT q ⟨x, hx⟩ h1
  have o2 : Out T (tr y (row t D r)) := out_row h hD hT r ⟨y, hy⟩ h2
  have o := o1.or o2
  generalize Nat.lor (tr x (row t D q)) (tr y (row t D r)) = Z at hs o
  exact run_sound h hD hT n Z c o (Option.isSome_iff_exists.1 hs)

end

end Potential
