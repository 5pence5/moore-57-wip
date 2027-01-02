import Planes.Count

/-!
# A checked certificate that a count depends only on the order

`Blind E` says that the number of choices that satisfy the pattern `E` is a polynomial in the order of the plane,
divided by a power of the number of points. So it is the same in any two planes of the same order (`Blind.eq`). A certificate is a search tree of patterns. Each pattern has a rule that reduces it to patterns with fewer
pairs, which must also be in the tree. `Tree.sound` says that every pattern in a tree that passes the check is blind.
-/

open Configuration Function
open scoped Classical

namespace Planes
universe u

/-- The count is a polynomial in the order, up to a power of the number of points. -/
def Blind (E : Pattern) : Prop :=
  ∃ (k : ℕ) (p : Polynomial ℤ), ∀ (P L : Type u) [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L],
    (Fintype.card P : ℤ) ^ k * count P L E = p.eval (ProjectivePlane.order P L : ℤ)

/-- The number of points as a polynomial in the order. -/
noncomputable def ptsPoly : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.X + 1

theorem eval_ptsPoly (P L : Type u) [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L] :
    ptsPoly.eval (ProjectivePlane.order P L : ℤ) = Fintype.card P := by
  rw [card_P (P := P) (L := L)]; simp [ptsPoly]

theorem card_eq (P L : Type u) [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L] :
    (Fintype.card L : ℤ) = Fintype.card P := by
  rw [card_P (P := P) (L := L), card_L (P := P) (L := L)]

def swap (E : Pattern) : Pattern := E.map fun e => (e.2, e.1)

theorem mem_swap {E : Pattern} {i j : ℕ} : (i, j) ∈ swap E ↔ (j, i) ∈ E := by
  simp [swap]

theorem count_swap (P L : Type u) [Membership P L] [Fintype P] [Fintype L] (E : Pattern) :
    count (Dual L) (Dual P) (swap E) = count P L E := by
  unfold count cnt
  symm
  refine Fintype.sum_equiv (Equiv.prodComm (Fin 16 → P) (Fin 16 → L) : Asg P L ≃ Asg (Dual L) (Dual P)) _ _ fun s => ?_
  have h : Sat (P := Dual L) (L := Dual P) (swap E) (Equiv.prodComm (Fin 16 → P) (Fin 16 → L) s) ↔ Sat E s :=
    ⟨fun h i j hij => h j i (mem_swap.2 hij), fun h i j hij => h j i (mem_swap.1 hij)⟩
  by_cases h' : Sat E s
  · rw [ite_eq_left h', ite_eq_left (h.2 h')]
  · rw [ite_eq_right h', ite_eq_right fun h'' => h' (h.1 h'')]

theorem Blind.of_swap {E : Pattern} (h : Blind.{u} (swap E)) : Blind.{u} E := by
  obtain ⟨k, p, h⟩ := h
  refine ⟨k, p, fun P L _ _ _ _ => ?_⟩
  have := h (Dual L) (Dual P)
  rw [count_swap, ProjectivePlane.Dual.order] at this
  rw [← this, ← card_eq P L]; rfl

theorem count_relabel (P L : Type u) [Membership P L] [Fintype P] [Fintype L] {E E' : Pattern}
    {f g : Fin 16 → Fin 16} (hf : Bijective f) (hg : Bijective g)
    (h : ∀ i j : Fin 16, ((i : ℕ), (j : ℕ)) ∈ E ↔ ((f i : ℕ), (g j : ℕ)) ∈ E') :
    count P L E = count P L E' := by
  unfold count cnt
  let F : Asg P L ≃ Asg P L := ((Equiv.ofBijective f hf).arrowCongr (Equiv.refl P)).symm.prodCongr
    ((Equiv.ofBijective g hg).arrowCongr (Equiv.refl L)).symm
  have hF : ∀ s, F s = (s.1 ∘ f, s.2 ∘ g) := fun s => rfl
  rw [← F.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h' : Sat E (F s) ↔ Sat E' s := by
    rw [hF]
    constructor
    · intro hs i j hij
      obtain ⟨i, rfl⟩ := hf.2 i
      obtain ⟨j, rfl⟩ := hg.2 j
      exact hs i j ((h i j).2 hij)
    · exact fun hs i j hij => hs _ _ ((h i j).1 hij)
  simp only [h']

theorem Blind.nil : Blind.{u} [] := by
  refine ⟨0, ptsPoly ^ 32, fun P L _ _ _ _ => ?_⟩
  have h : count P L [] = (Fintype.card P : ℤ) ^ 16 * (Fintype.card L : ℤ) ^ 16 := by
    unfold count cnt
    simp [Sat]
  rw [h, Polynomial.eval_pow, eval_ptsPoly, card_eq P L]; ring

theorem card_P_ne (P L : Type u) [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L] :
    (Fintype.card P : ℤ) ≠ 0 := by
  rw [card_P (P := P) (L := L)]; positivity

theorem card_L_ne (P L : Type u) [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L] :
    (Fintype.card L : ℤ) ≠ 0 := by
  rw [card_L (P := P) (L := L)]; positivity

section
variable {P L P' L' : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
    [Membership P' L'] [ProjectivePlane P' L'] [Fintype P'] [Fintype L']

theorem card_P_eq (ho : ProjectivePlane.order P L = ProjectivePlane.order P' L') :
    (Fintype.card P : ℤ) = Fintype.card P' := by
  rw [card_P (P := P) (L := L), card_P (P := P') (L := L'), ho]

theorem card_L_eq (ho : ProjectivePlane.order P L = ProjectivePlane.order P' L') :
    (Fintype.card L : ℤ) = Fintype.card L' := by
  rw [card_L (P := P) (L := L), card_L (P := P') (L := L'), ho]
end

/-- The count is the same in all planes of one order. -/
theorem Blind.eq {E : Pattern} (h : Blind.{u} E) (P L P' L' : Type u) [Membership P L] [ProjectivePlane P L]
    [Fintype P] [Fintype L] [Membership P' L'] [ProjectivePlane P' L'] [Fintype P'] [Fintype L']
    (ho : ProjectivePlane.order P L = ProjectivePlane.order P' L') : count P L E = count P' L' E := by
  obtain ⟨k, p, h⟩ := h
  have e := h P L
  rw [ho, ← h P' L', ← card_P_eq ho] at e
  exact mul_left_cancel₀ (pow_ne_zero k (card_P_ne P L)) e

theorem Blind.l1 {E : Pattern} {v a : Fin 16} (h1 : ((a : ℕ), (v : ℕ)) ∈ E)
    (h2 : ∀ i : Fin 16, ((i : ℕ), (v : ℕ)) ∈ E → i = a) (hb : Blind.{u} (delL v E)) : Blind.{u} E := by
  obtain ⟨k, p, hb⟩ := hb
  refine ⟨k + 1, (Polynomial.X + 1) * p, fun P L _ _ _ _ => ?_⟩
  have e := count_l1 (P := P) (L := L) h1 h2
  rw [card_eq P L] at e
  rw [Polynomial.eval_mul, ← hb P L]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  linear_combination (Fintype.card P : ℤ) ^ k * e

theorem Blind.l2 {E : Pattern} {v a b : Fin 16} (hab : a ≠ b) (h1 : ((a : ℕ), (v : ℕ)) ∈ E)
    (h1' : ((b : ℕ), (v : ℕ)) ∈ E) (h2 : ∀ i : Fin 16, ((i : ℕ), (v : ℕ)) ∈ E → i = a ∨ i = b)
    (hb : Blind.{u} (delL v E)) (hb' : Blind.{u} (mergeP a b (delL v E))) : Blind.{u} E := by
  obtain ⟨k, p, hb⟩ := hb
  obtain ⟨k', p', hb'⟩ := hb'
  refine ⟨k + k' + 2, ptsPoly * ptsPoly ^ k' * p + Polynomial.X * ptsPoly ^ k * p', fun P L _ _ _ _ => ?_⟩
  have e := count_l2 (P := P) (L := L) hab h1 h1' h2
  rw [card_eq P L] at e
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, eval_ptsPoly, ← hb P L, ← hb' P L]
  linear_combination (Fintype.card P : ℤ) ^ (k + k') * e

theorem Blind.c4 {E : Pattern} {x y l m : Fin 16} (hxy : x ≠ y) (hlm : l ≠ m)
    (h1 : ((x : ℕ), (l : ℕ)) ∈ E) (h2 : ((x : ℕ), (m : ℕ)) ∈ E) (h3 : ((y : ℕ), (l : ℕ)) ∈ E)
    (h4 : ((y : ℕ), (m : ℕ)) ∈ E) (hb1 : Blind.{u} (mergeP x y E)) (hb2 : Blind.{u} (mergeL l m E))
    (hb3 : Blind.{u} (mergeL l m (mergeP x y E))) : Blind.{u} E := by
  obtain ⟨k1, p1, hb1⟩ := hb1
  obtain ⟨k2, p2, hb2⟩ := hb2
  obtain ⟨k3, p3, hb3⟩ := hb3
  refine ⟨k1 + k2 + k3 + 2, ptsPoly * ptsPoly ^ (k2 + k3) * p1 + ptsPoly * ptsPoly ^ (k1 + k3) * p2 - ptsPoly ^ (k1 + k2) * p3,
    fun P L _ _ _ _ => ?_⟩
  have e := count_c4 (P := P) (L := L) hxy hlm h1 h2 h3 h4
  rw [card_eq P L] at e
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, eval_ptsPoly, ← hb1 P L, ← hb2 P L, ← hb3 P L]
  linear_combination (Fintype.card P : ℤ) ^ (k1 + k2 + k3) * e

/-! ### Bit masks -/

def maskL : List ℕ → ℕ
  | [] => 0
  | c :: l => Nat.lor (maskL l) (Nat.shiftLeft 1 c)

theorem testBit_maskL {l : List ℕ} {k : ℕ} : (maskL l).testBit k = true ↔ k ∈ l := by
  induction l with
  | nil => simp [maskL]
  | cons c l ih =>
    have : maskL (c :: l) = maskL l ||| (1 <<< c) := rfl
    rw [this, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow, List.mem_cons]
    simp only [decide_eq_true_eq]
    exact ⟨fun h => h.symm.imp_left Eq.symm, fun h => (h.imp_left Eq.symm).symm⟩

/-- The `i`-th hexadecimal digit. -/
def nib (p i : ℕ) : ℕ := Nat.mod (Nat.shiftRight p (Nat.mul 4 i)) 16

theorem nib_lt (p i : ℕ) : nib p i < 16 := Nat.mod_lt _ (by norm_num)

def nibF (p : ℕ) (i : Fin 16) : Fin 16 := ⟨nib p i, nib_lt p i⟩

def digits : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- The sixteen digits are all different. -/
def okPerm (p : ℕ) : Bool := Nat.beq (maskL (digits.map (nib p))) 65535

theorem okPerm_bijective {p : ℕ} (h : okPerm p = true) : Bijective (nibF p) := by
  refine Finite.surjective_iff_bijective.1 fun k => ?_
  have h1 : maskL (digits.map (nib p)) = 65535 := Nat.eq_of_beq_eq_true h
  have h2 : (65535 : ℕ).testBit k = true := by revert k; decide
  rw [← h1, testBit_maskL, List.mem_map] at h2
  obtain ⟨i, hi, hk⟩ := h2
  have hi' : i < 16 := by
    simp only [digits, List.mem_cons, List.not_mem_nil, or_false] at hi; omega
  exact ⟨⟨i, hi'⟩, Fin.ext hk⟩

def code (i j : ℕ) : ℕ := Nat.add (Nat.mul 16 i) j

theorem code_inj {i j i' j' : ℕ} (hj : j < 16) (hj' : j' < 16) (h : code i j = code i' j') : i = i' ∧ j = j' := by
  have : 16 * i + j = 16 * i' + j' := h
  omega

def mask (E : Pattern) : ℕ := maskL (E.map fun e => code e.1 e.2)

def small (E : Pattern) : Bool := E.all fun e => Nat.blt e.1 16 && Nat.blt e.2 16

theorem small_iff {E : Pattern} : small E = true ↔ ∀ e ∈ E, e.1 < 16 ∧ e.2 < 16 := by
  simp only [small, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq]

/-! ### Certificates -/

/-- A reference to a pattern in the tree, with the relabelling of points and lines, after an exchange of points
and lines if `flip` is true. -/
structure Ref where
  key : ℕ
  f : ℕ
  g : ℕ
  flip : Bool

inductive Rule
  | nil
  | l1 (v a : ℕ) (c : Ref)
  | l2 (v a b : ℕ) (c d : Ref)
  | c4 (x y l m : ℕ) (c d e : Ref)

inductive Tree
  | leaf
  | node (l : Tree) (key rank edges : ℕ) (flip : Bool) (rule : Rule) (r : Tree)

/-- The rank of the pattern with a given mask, or 1000 if it is not in the tree. -/
def Tree.rankOf (k : ℕ) : Tree → ℕ
  | .leaf => 1000
  | .node l key rank _ _ _ r =>
    match Nat.beq k key with
    | true => rank
    | false => match Nat.ble k key with
      | true => l.rankOf k
      | false => r.rankOf k

def unpack : ℕ → ℕ → Pattern
  | 0, _ => []
  | n + 1, e => (Nat.div (Nat.mod e 256) 16, Nat.mod e 16) :: unpack n (Nat.div e 256)

def flipIf (b : Bool) (E : Pattern) : Pattern := match b with
  | true => swap E
  | false => E

def has (E : Pattern) (i j : ℕ) : Bool := E.any fun e => Nat.beq e.1 i && Nat.beq e.2 j

theorem has_iff {E : Pattern} {i j : ℕ} : has E i j = true ↔ (i, j) ∈ E := by
  simp only [has, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq]
  constructor
  · rintro ⟨⟨a, b⟩, h, h1, h2⟩
    have h1 : a = i := h1
    have h2 : b = j := h2
    subst h1 h2; exact h
  · exact fun h => ⟨_, h, rfl, rfl⟩

/-- The pattern `E` is, up to relabelling, the pattern in the tree that `c` refers to, which has smaller rank. -/
def okRef (t : Tree) (rank : ℕ) (E : Pattern) (c : Ref) : Bool :=
  small (flipIf c.flip E) && okPerm c.f && okPerm c.g &&
    Nat.beq (mask ((flipIf c.flip E).map fun e => (nib c.f e.1, nib c.g e.2))) c.key &&
    Nat.blt (t.rankOf c.key) rank

def okRule (t : Tree) (rank : ℕ) (E : Pattern) : Rule → Bool
  | .nil => E.isEmpty
  | .l1 v a c => Nat.blt v 16 && Nat.blt a 16 && has E a v &&
      (E.all fun e => !(Nat.beq e.2 v) || Nat.beq e.1 a) && okRef t rank (delL v E) c
  | .l2 v a b c d => Nat.blt v 16 && Nat.blt a 16 && Nat.blt b 16 && !(Nat.beq a b) && has E a v && has E b v &&
      (E.all fun e => !(Nat.beq e.2 v) || (Nat.beq e.1 a || Nat.beq e.1 b)) &&
      okRef t rank (delL v E) c && okRef t rank (mergeP a b (delL v E)) d
  | .c4 x y l m c d e => Nat.blt x 16 && Nat.blt y 16 && Nat.blt l 16 && Nat.blt m 16 && !(Nat.beq x y) &&
      !(Nat.beq l m) && has E x l && has E x m && has E y l && has E y m &&
      okRef t rank (mergeP x y E) c && okRef t rank (mergeL l m E) d && okRef t rank (mergeL l m (mergeP x y E)) e

def okNode (t : Tree) (key rank edges : ℕ) (flip : Bool) (rule : Rule) : Bool :=
  Nat.beq (mask (unpack rank edges)) key && small (unpack rank edges) && Nat.blt rank 1000 &&
    okRule t rank (flipIf flip (unpack rank edges)) rule

/-- All nodes of a part of the tree `t` pass the check. -/
def okAll (t : Tree) : Tree → Bool
  | .leaf => true
  | .node l key rank edges flip rule r => okNode t key rank edges flip rule && okAll t l && okAll t r

theorem okAll_mk {t l r : Tree} {key rank edges : ℕ} {flip : Bool} {rule : Rule}
    (h : okNode t key rank edges flip rule = true) (hl : okAll t l = true) (hr : okAll t r = true) :
    okAll t (.node l key rank edges flip rule r) = true := by
  simp only [okAll, h, hl, hr, Bool.and_self]

/-- The pattern `E` belongs to the tree with a given key and rank. -/
def Tree.Has (key rank : ℕ) (E : Pattern) : Tree → Prop
  | .leaf => False
  | .node l key' rank' edges _ _ r => (key' = key ∧ rank' = rank ∧ unpack rank' edges = E) ∨ l.Has key rank E ∨
      r.Has key rank E

theorem rankOf_has {k : ℕ} : ∀ {t : Tree}, t.rankOf k < 1000 → ∃ E, t.Has k (t.rankOf k) E
  | .leaf, h => absurd h (lt_irrefl _)
  | .node l key rank edges _ _ r, h => by
    unfold Tree.rankOf at h ⊢
    cases h1 : Nat.beq k key with
    | true => exact ⟨_, Or.inl ⟨(Nat.eq_of_beq_eq_true h1).symm, rfl, rfl⟩⟩
    | false =>
      simp only [h1] at h
      cases h2 : Nat.ble k key with
      | true => simp only [h2] at h; obtain ⟨E, hE⟩ := rankOf_has h; exact ⟨E, Or.inr (Or.inl hE)⟩
      | false => simp only [h2] at h; obtain ⟨E, hE⟩ := rankOf_has h; exact ⟨E, Or.inr (Or.inr hE)⟩

theorem okAll_node {t : Tree} {key rank : ℕ} {E : Pattern} : ∀ {t' : Tree}, okAll t t' = true → t'.Has key rank E →
    ∃ flip rule, mask E = key ∧ small E = true ∧ rank < 1000 ∧ okRule t rank (flipIf flip E) rule = true
  | .leaf, _, h => h.elim
  | .node l key' rank' edges flip rule r, h, h' => by
    simp only [okAll, Bool.and_eq_true] at h
    rcases h' with ⟨rfl, rfl, rfl⟩ | h' | h'
    · obtain ⟨⟨h, -⟩, -⟩ := h
      simp only [okNode, Bool.and_eq_true, Nat.blt_eq] at h
      exact ⟨flip, rule, Nat.eq_of_beq_eq_true h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    · exact okAll_node h.1.2 h'
    · exact okAll_node h.2 h'

theorem Blind.of_flipIf {b : Bool} {E : Pattern} (h : Blind.{u} (flipIf b E)) : Blind.{u} E := by
  cases b
  · exact h
  · exact h.of_swap

theorem Blind.relabel {E E' : Pattern} {f g : ℕ} (hE : small E = true) (hE' : small E' = true)
    (hf : okPerm f = true) (hg : okPerm g = true)
    (h : mask (E.map fun e => (nib f e.1, nib g e.2)) = mask E') (hb : Blind.{u} E') : Blind.{u} E := by
  have hf' := okPerm_bijective hf
  have hg' := okPerm_bijective hg
  have key : ∀ i j : Fin 16, ((i : ℕ), (j : ℕ)) ∈ E ↔ ((nibF f i : ℕ), (nibF g j : ℕ)) ∈ E' := by
    intro i j
    have h1 : code (nibF f i) (nibF g j) ∈ E'.map (fun e => code e.1 e.2) ↔
        code (nibF f i) (nibF g j) ∈ (E.map fun e => (nib f e.1, nib g e.2)).map (fun e => code e.1 e.2) := by
      rw [← testBit_maskL, ← testBit_maskL]
      change (mask E').testBit _ = true ↔ (mask _).testBit _ = true
      rw [h]
    constructor
    · intro hij
      obtain ⟨⟨a, b⟩, hab, hc⟩ := List.mem_map.1 (h1.2 (List.mem_map_of_mem (List.mem_map_of_mem hij)))
      obtain ⟨rfl, rfl⟩ := code_inj (small_iff.1 hE' _ hab).2 (nibF g j).2 hc
      exact hab
    · intro hij
      obtain ⟨e', he', hc⟩ := List.mem_map.1 (h1.1 (List.mem_map_of_mem (f := fun e : ℕ × ℕ => code e.1 e.2) hij))
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 he'
      obtain ⟨ha, hb⟩ := code_inj (nib_lt _ _) (nibF g j).2 hc
      obtain ⟨ha', hb'⟩ := small_iff.1 hE _ hab
      have e1 := hf'.1 (a₁ := ⟨a, ha'⟩) (a₂ := i) (Fin.ext ha)
      have e2 := hg'.1 (a₁ := ⟨b, hb'⟩) (a₂ := j) (Fin.ext hb)
      subst e1 e2; exact hab
  obtain ⟨k, p, hb⟩ := hb
  refine ⟨k, p, fun P L _ _ _ _ => ?_⟩
  rw [count_relabel P L hf' hg' key]
  exact hb P L

/-- Every pattern in a tree that passes the check is blind. -/
theorem Tree.sound {t : Tree} (ht : okAll t t = true) :
    ∀ (rank key : ℕ) (E : Pattern), t.Has key rank E → Blind.{u} E := by
  intro rank
  induction rank using Nat.strong_induction_on with
  | _ rank ih =>
  intro key E hE
  obtain ⟨flip, rule, -, -, hr, h⟩ := okAll_node ht hE
  have ref : ∀ {C : Pattern} {c : Ref}, okRef t rank C c = true → Blind.{u} C := by
    intro C c hc
    simp only [okRef, Bool.and_eq_true, Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    obtain ⟨E', hE'⟩ := rankOf_has (h5.trans hr)
    obtain ⟨-, -, h6, h7, -⟩ := okAll_node ht hE'
    exact Blind.of_flipIf (Blind.relabel h1 h7 h2 h3 ((Nat.eq_of_beq_eq_true h4).trans h6.symm) (ih _ h5 _ _ hE'))
  apply Blind.of_flipIf (b := flip)
  generalize flipIf flip E = F at h
  have bne : ∀ {a b : ℕ}, (!(Nat.beq a b)) = true → a ≠ b := by
    rintro a b h rfl; simp at h
  cases rule with
  | nil =>
    have : F = [] := List.isEmpty_iff.1 h
    rw [this]; exact Blind.nil
  | l1 v a c =>
    simp only [okRule, Bool.and_eq_true, Nat.blt_eq, has_iff, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hv, ha⟩, h1⟩, h2⟩, h3⟩ := h
    refine Blind.l1 (v := ⟨v, hv⟩) (a := ⟨a, ha⟩) h1 (fun i hi => Fin.ext ?_) (ref h3)
    simpa using h2 _ hi
  | l2 v a b c d =>
    simp only [okRule, Bool.and_eq_true, Nat.blt_eq, has_iff, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv, ha⟩, hb⟩, hab⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine Blind.l2 (v := ⟨v, hv⟩) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (fun h => bne hab (congrArg Fin.val h)) h1 h2
      (fun i hi => ?_) (ref h4) (ref h5)
    have := h3 _ hi
    simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.beq_eq] at this
    exact this.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  | c4 x y l m c d e =>
    simp only [okRule, Bool.and_eq_true, Nat.blt_eq, has_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hl⟩, hm⟩, hxy⟩, hlm⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    exact Blind.c4 (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (l := ⟨l, hl⟩) (m := ⟨m, hm⟩)
      (fun h => bne hxy (congrArg Fin.val h)) (fun h => bne hlm (congrArg Fin.val h)) h1 h2 h3 h4
      (ref h5) (ref h6) (ref h7)

/-- A pattern that occurs in a checked tree up to relabelling is blind. -/
theorem Blind.of_tree {t : Tree} (ht : okAll t t = true) {E : Pattern} (c : Ref) (h : okRef t 1000 E c = true) :
    Blind.{u} E := by
  simp only [okRef, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨E', hE'⟩ := rankOf_has h5
  obtain ⟨-, -, h6, h7, -⟩ := okAll_node ht hE'
  exact Blind.of_flipIf (Blind.relabel h1 h7 h2 h3 ((Nat.eq_of_beq_eq_true h4).trans h6.symm) (Tree.sound ht _ _ _ hE'))

end Planes
