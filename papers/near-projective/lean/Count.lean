import Assoc
import PartialGroup

/-!
# Counting the exceptions, and the partial addition at a well-chosen point
-/

open Finset

universe u

namespace NearProjective
namespace LS

variable {X : Type u} [Fintype X] [DecidableEq X] {q : ℕ} (S : LS X q)

open Classical in
/-- the failing Veblen tests -/
noncomputable def TF : Finset (X × X × X × X × X) :=
  {t | S.Tst t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2}

/-- size of `Gen B i` -/
def bs (q : ℕ) : ℕ → ℕ
  | 0 => 6
  | i + 1 => bs q i ^ 2 * (q + 1)

omit [Fintype X] in
lemma card_Gen {B : Finset X} (hB : #B ≤ 6) (i : ℕ) : #(S.Gen B i) ≤ bs q i := by
  induction i with
  | zero => exact hB
  | succ i ih =>
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (q + 1) fun p _ =>
      S.card_ln_le _ _).trans ?_)
    rw [card_product, smul_eq_mul, bs, pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ih ih)

/-- the constant that bounds seven points reached from six -/
def KK7 (q : ℕ) : ℕ := bs q 5 ^ 7

open Classical in
/-- exceptional seven-tuples -/
noncomputable def QE : Finset (X × X × X × X × X × X × X) :=
  {t | (∃ u w z, S.C7 {u, w, z} t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      t.2.2.2.2.2.2) ∨
    ∃ p a b c d y, S.Tst p a b c d ∧ S.C7 {p, a, b, c, d, y} t.1 t.2.1 t.2.2.1 t.2.2.2.1
      t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2}

open Classical in
/-- exceptional lines: `o` and two points reached from a failing test -/
noncomputable def LE : Finset (X × X × X) :=
  {t | ∃ p a b c d, S.Tst p a b c d ∧ t.1 ∈ S.Gen {p, a, b, c, d, p} 1 ∧
    t.2.1 ∈ S.Gen {p, a, b, c, d, p} 1 ∧ t.2.2 ∈ S.Gen {p, a, b, c, d, p} 1}

/-- the box -/
noncomputable def box (G : Finset X) : Finset (X × X × X × X × X × X × X) :=
  G ×ˢ G ×ˢ G ×ˢ G ×ˢ G ×ˢ G ×ˢ G

omit [Fintype X] [DecidableEq X] in
lemma card_box (G : Finset X) : #(box G) = #G ^ 7 := by
  simp only [box, card_product]; ring

lemma card_QE : #S.QE ≤ KK7 q * (Fintype.card X ^ 3 + #S.TF * Fintype.card X) := by
  classical
  let F1 : X × X × X → Finset (X × X × X × X × X × X × X) := fun t =>
    box (S.Gen {t.1, t.2.1, t.2.2} 5)
  let F2 : (X × X × X × X × X) × X → Finset (X × X × X × X × X × X × X) := fun t =>
    box (S.Gen {t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2, t.2} 5)
  have hs : S.QE ⊆ univ.biUnion F1 ∪ (S.TF ×ˢ univ).biUnion F2 := by
    intro t ht
    rcases (mem_filter.1 ht).2 with ⟨u, w, z, h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨p, a, b, c, d, y, hT, h1, h2, h3, h4, h5, h6, h7⟩
    · refine mem_union_left _ (mem_biUnion.2 ⟨(u, w, z), mem_univ _, ?_⟩)
      simp only [F1, box, mem_product]
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · refine mem_union_right _ (mem_biUnion.2 ⟨((p, a, b, c, d), y),
        mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hT⟩, mem_univ _⟩, ?_⟩)
      simp only [F2, box, mem_product]
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have b1 : ∀ t ∈ (univ : Finset (X × X × X)), #(F1 t) ≤ KK7 q := fun t _ => by
    rw [card_box]
    exact Nat.pow_le_pow_left (S.card_Gen (card_le_three.trans (by norm_num)) 5) 7
  have b2 : ∀ t ∈ S.TF ×ˢ (univ : Finset X), #(F2 t) ≤ KK7 q := fun t _ => by
    rw [card_box]
    exact Nat.pow_le_pow_left (S.card_Gen card_le_six 5) 7
  have h1 := card_le_card hs
  have h2 := card_union_le (univ.biUnion F1) ((S.TF ×ˢ univ).biUnion F2)
  have h3 := card_biUnion_le.trans (sum_le_card_nsmul _ _ _ b1)
  have h4 := card_biUnion_le.trans (sum_le_card_nsmul _ _ _ b2)
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, smul_eq_mul] at h3
  rw [card_product, card_univ, smul_eq_mul] at h4
  calc _ ≤ _ := h1.trans (h2.trans (add_le_add h3 h4))
    _ = _ := by ring

lemma bs_pos (q i : ℕ) : 1 ≤ bs q i := by
  induction i with
  | zero => simp [bs]
  | succ i ih => exact Nat.mul_pos (pow_pos ih 2) (Nat.succ_pos q)

lemma bs_mono (q i : ℕ) : bs q i ≤ bs q (i + 1) := by
  have := bs_pos q i
  rw [bs]; nlinarith [Nat.mul_le_mul (Nat.mul_le_mul this (le_refl (bs q i))) (Nat.succ_pos q)]

lemma bs_le (q : ℕ) {i : ℕ} (h : i ≤ 5) : bs q i ≤ bs q 5 :=
  (monotone_nat_of_le_succ (bs_mono q)) h

lemma card_LE : #S.LE ≤ KK7 q * #S.TF := by
  classical
  let F : X × X × X × X × X → Finset (X × X × X) := fun t =>
    let G := S.Gen {t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, t.1} 1
    G ×ˢ G ×ˢ G
  have hs : S.LE ⊆ S.TF.biUnion F := by
    intro t ht
    obtain ⟨p, a, b, c, d, hT, h1, h2, h3⟩ := (mem_filter.1 ht).2
    refine mem_biUnion.2 ⟨(p, a, b, c, d), mem_filter.2 ⟨mem_univ _, hT⟩, ?_⟩
    simp only [F, mem_product]; exact ⟨h1, h2, h3⟩
  have b : ∀ t ∈ S.TF, #(F t) ≤ KK7 q := fun t _ => by
    simp only [F, card_product]
    have h1 := (S.card_Gen (B := {t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, t.1}) card_le_six 1).trans
      (bs_le q (by norm_num))
    calc _ ≤ bs q 5 * (bs q 5 * bs q 5) := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1)
      _ = bs q 5 ^ 3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (bs_pos q 5) (by norm_num)
  have := (card_le_card hs).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ b))
  rwa [smul_eq_mul, mul_comm] at this

/-- a good centre `o` -/
lemma exists_centre [Nonempty X] : ∃ o : X,
    #{t ∈ S.QE | t.1 = o} + Fintype.card X * #{t ∈ S.LE | t.1 = o} ≤
      2 * KK7 q * (Fintype.card X ^ 2 + #S.TF) := by
  classical
  set v := Fintype.card X with hv
  have hv0 : 0 < v := Fintype.card_pos
  by_contra hc; push Not at hc
  have h1 := sum_lt_sum_of_nonempty (s := (univ : Finset X)) univ_nonempty fun o _ => hc o
  have e1 : ∑ o : X, #{t ∈ S.QE | t.1 = o} = #S.QE :=
    (card_eq_sum_card_fiberwise (fun t _ => mem_coe.2 (mem_univ _))).symm
  have e2 : ∑ o : X, #{t ∈ S.LE | t.1 = o} = #S.LE :=
    (card_eq_sum_card_fiberwise (fun t _ => mem_coe.2 (mem_univ _))).symm
  rw [sum_add_distrib, ← mul_sum univ _ v, e1, e2, sum_const, card_univ, smul_eq_mul, ← hv] at h1
  have h2 := S.card_QE
  have h3 := Nat.mul_le_mul_left v S.card_LE
  rw [← hv] at h2
  nlinarith [Nat.zero_le (KK7 q * v ^ 3)]

/-! ### The partial addition -/

variable (o : X)

/-- elements over points -/
abbrev E := {a : X × X // S.El o a}

/-- the partial addition, with `none` as zero -/
def RR : Option (S.E o) → Option (S.E o) → Option (S.E o) → Prop
  | none, b, c => b = c
  | some a, none, c => c = some a
  | some a, some b, some c => S.Rg o a b c
  | some _, some _, none => False

omit [Fintype X] in
lemma RR_padd : PAdd (S.RR o) none where
  zero b := rfl
  func := by
    rintro (_ | a) b c c' h h'
    · exact (show b = c from h).symm.trans h'
    rcases b with _ | b
    · exact (show c = some a from h).trans (show c' = some a from h').symm
    rcases c with _ | c
    · exact h.elim
    rcases c' with _ | c'
    · exact h'.elim
    exact congrArg some (Subtype.ext (Rg.func a.2 b.2 h h'))
  canc := by
    rintro (_ | a) b b' c h h'
    · exact (show b = c from h).trans (show b' = c from h').symm
    have key : ∀ d : S.E o, ¬ S.RR o (some a) (some d) (some a) := fun d hd =>
      (Rg.ne a.2 d.2 a.2 hd).1 rfl
    rcases b with _ | b <;> rcases b' with _ | b'
    · rfl
    · have e : c = some a := h
      subst e; exact (key _ h').elim
    · have e : c = some a := h'
      subst e; exact (key _ h).elim
    rcases c with _ | c
    · exact h.elim
    exact congrArg some (Subtype.ext (Rg.canc a.2 b.2 c.2 b'.2 h h'))
  comm := by
    rintro (_ | a) (_ | b) c h
    · exact h
    · exact (show some b = c from h).symm
    · exact (show c = some a from h).symm
    · rcases c with _ | c
      · exact h.elim
      · exact Rg.comm a.2 h

noncomputable instance : Fintype (S.E o) := Fintype.ofFinite _

lemma WW_le : WW (S.RR o) ≤ 3 * Fintype.card (Option (S.E o)) ^ 2 + #{t ∈ S.QE | t.1 = o} := by
  classical
  set m := Fintype.card (Option (S.E o)) with hm
  let L := Option (S.E o)
  let Z1 : Finset (L × L × L) := {none} ×ˢ univ ×ˢ univ
  let Z2 : Finset (L × L × L) := univ ×ˢ {none} ×ˢ univ
  let Z3 : Finset (L × L × L) := univ ×ˢ univ ×ˢ {none}
  let Z4 : Finset (L × L × L) := {t | ∃ a b c : S.E o, t = (some a, some b, some c) ∧
    ((o, a.1.1, a.1.2, b.1.1, b.1.2, c.1.1, c.1.2) : X × X × X × X × X × X × X) ∈ S.QE}
  have hs : ({t : L × L × L | ¬ Ok (S.RR o) t.1 t.2.1 t.2.2} : Finset _) ⊆
      Z1 ∪ Z2 ∪ Z3 ∪ Z4 := by
    rintro ⟨a, b, c⟩ ht
    have ht' : ¬ Ok (S.RR o) a b c := (mem_filter.1 ht).2
    rcases a with _ | a
    · simp [Z1]
    rcases b with _ | b
    · simp [Z2]
    rcases c with _ | c
    · simp [Z3]
    refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, a, b, c, rfl, ?_⟩)
    by_contra hq
    simp only [QE, mem_filter, mem_univ, true_and, not_or] at hq
    obtain ⟨hP, hT⟩ := hq
    push Not at hP hT
    obtain ⟨s, t, r, ⟨hs, ht, hr⟩, h1, h2, h3, h4⟩ := assoc (S := S) (o := o) a.2 b.2 c.2 hP hT
    exact ht' ⟨some ⟨s, hs⟩, some ⟨t, ht⟩, some ⟨r, hr⟩, h1, h2, h3, h4⟩
  have c1 : #Z1 = m * m := by simp [Z1, L, hm]
  have c2 : #Z2 = m * m := by simp [Z2, L, hm]
  have c3 : #Z3 = m * m := by simp [Z3, L, hm]
  have c4 : #Z4 ≤ #{t ∈ S.QE | t.1 = o} := by
    let g : L × L × L → X × X × X × X × X × X × X := fun t =>
      match t with
      | (some a, some b, some c) => (o, a.1.1, a.1.2, b.1.1, b.1.2, c.1.1, c.1.2)
      | _ => (o, o, o, o, o, o, o)
    refine card_le_card_of_injOn g ?_ ?_
    · intro t ht
      obtain ⟨a, b, c, rfl, h⟩ := (mem_filter.1 ht).2
      exact mem_filter.2 ⟨h, rfl⟩
    · intro t ht t' ht' h
      obtain ⟨a, b, c, rfl, -⟩ := (mem_filter.1 ht).2
      obtain ⟨a', b', c', rfl, -⟩ := (mem_filter.1 ht').2
      simp only [g, Prod.mk.injEq, true_and] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      rw [show a = a' from Subtype.ext (Prod.ext h1 h2), show b = b' from
        Subtype.ext (Prod.ext h3 h4), show c = c' from Subtype.ext (Prod.ext h5 h6)]
  have h0 : WW (S.RR o) = #({t : L × L × L | ¬ Ok (S.RR o) t.1 t.2.1 t.2.2} : Finset _) := by
    unfold WW; congr
  have h1 := card_le_card hs
  have h2 := card_union_le (Z1 ∪ Z2 ∪ Z3) Z4
  have h3 := card_union_le (Z1 ∪ Z2) Z3
  have h4 := card_union_le Z1 Z2
  rw [h0, pow_two]
  omega

variable {o}

open Classical in
lemma card_fib (hq : 2 ≤ q) {x : X} (hx : x ≠ o) :
    #{a : S.E o | a.1.1 = x} = q - 1 := by
  have h1 : #{a : S.E o | a.1.1 = x} = #(((S.ln o x).erase o).erase x) := by
    refine card_bij (fun a _ => a.1.2) ?_ ?_ ?_
    · intro a ha
      have := (mem_filter.1 ha).2; subst this
      exact mem_erase.2 ⟨a.2.2.2.1.symm, mem_erase.2 ⟨a.2.2.1, a.2.2.2.2⟩⟩
    · intro a ha b hb h
      exact Subtype.ext (Prod.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) h)
    · intro y hy
      obtain ⟨h1, h2⟩ := mem_erase.1 hy
      obtain ⟨h2, h3⟩ := mem_erase.1 h2
      exact ⟨⟨(x, y), hx, h2, h1.symm, h3⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩
  rw [h1, card_erase_of_mem (mem_erase.2 ⟨hx, S.right _ _⟩), card_erase_of_mem (S.left _ _),
    S.card_ln hx.symm]
  omega

lemma card_L (hq : 2 ≤ q) :
    Fintype.card (Option (S.E o)) = (q - 1) * (Fintype.card X - 1) + 1 := by
  classical
  rw [Fintype.card_option]
  congr 1
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun a : S.E o => a.1.1)
    (t := univ.erase o) (fun a _ => by simpa using a.2.1)]
  rw [sum_congr rfl fun x hx => S.card_fib hq (mem_erase.1 hx).1, sum_const,
    card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul, mul_comm]

end LS
end NearProjective
