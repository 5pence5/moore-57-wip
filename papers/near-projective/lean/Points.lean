import Count
import SpreadField

/-!
# From the group to points and lines in it
-/

open Finset Pointwise

universe u

namespace NearProjective
namespace LS

variable {X : Type u} [Fintype X] [DecidableEq X] {q : ℕ} (S : LS X q) {o : X}
variable {Q : Type u} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]

/-- the map from the partial addition to the group, and its exceptions -/
structure Map (S : LS X q) (o : X) (φ : Option (S.E o) → Q) (U : Finset (Option (S.E o)))
    (N : Finset (Option (S.E o) × Option (S.E o))) : Prop where
  two : 2 ≤ q
  inj : Set.InjOn φ U
  mem : none ∈ U
  zero : φ none = 0
  add : ∀ a b c, a ∈ U → b ∈ U → (a, b) ∉ N → S.RR o a b c → c ∈ U ∧ φ c = φ a + φ b

variable {S} {φ : Option (S.E o) → Q} {U : Finset (Option (S.E o))}
  {N : Finset (Option (S.E o) × Option (S.E o))}

/-- all elements over `x` are in `U` -/
def Yp (U : Finset (Option (S.E o))) (x : X) : Prop :=
  x ≠ o ∧ ∀ a : S.E o, a.1.1 = x → some a ∈ U

open Classical in
/-- the subset of the group over a point -/
noncomputable def AA (φ : Option (S.E o) → Q) (U : Finset (Option (S.E o)))
    (y : {x // Yp U x}) : Finset Q :=
  insert 0 (({a : S.E o | a.1.1 = y.1} : Finset _).image fun a => φ (some a))

open Classical in
/-- the points of the line of `x` and `y` -/
noncomputable def lset (U : Finset (Option (S.E o))) (x y : X) : Finset {x // Yp U x} :=
  {z | z.1 ∈ S.ln x y}

omit [Fintype X] in
lemma g1 {B : Finset X} {u w y : X} (h : y ∈ S.ln u w) (hu : u ∈ S.Gen B 0)
    (hw : w ∈ S.Gen B 0) : y ∈ S.Gen B 1 := gm (le_of_eq (by simp)) (LS.g h hu hw)

lemma not_LE {x y p a b c d : X} (hL : (o, x, y) ∉ S.LE) (hT : S.Tst p a b c d)
    (h0 : o ∈ S.Gen {p, a, b, c, d, p} 1) (h1 : x ∈ S.Gen {p, a, b, c, d, p} 1)
    (h2 : y ∈ S.Gen {p, a, b, c, d, p} 1) : False := by
  classical
  apply hL
  unfold LE
  rw [mem_filter]
  exact ⟨mem_univ _, p, a, b, c, d, hT, h0, h1, h2⟩

/-- a line without exceptions -/
def LG (U : Finset (Option (S.E o))) (N : Finset (Option (S.E o) × Option (S.E o)))
    (x y : X) : Prop :=
  x ≠ o ∧ y ∉ S.ln o x ∧ (∀ z ∈ S.ln x y, Yp U z) ∧ (o, x, y) ∉ S.LE ∧
    ∀ a b : S.E o, a.1.1 ∈ S.ln x y → b.1.1 ∈ S.ln x y → a.1.1 ≠ b.1.1 → (some a, some b) ∉ N

variable (M : Map S o φ U N)

omit [Fintype Q] in
lemma mem_AA {y : {x // Yp U x}} {g : Q} :
    g ∈ AA φ U y ↔ g = 0 ∨ ∃ a : S.E o, a.1.1 = y.1 ∧ φ (some a) = g := by
  simp [AA]

include M

omit [Fintype Q] [DecidableEq Q] in
lemma Map.ne_zero {a : S.E o} (ha : some a ∈ U) : φ (some a) ≠ 0 := fun h => by
  have := M.inj ha M.mem (h.trans M.zero.symm)
  simp at this

omit [Fintype Q] in
lemma Map.pts : Pts (AA φ U) q where
  zero y := mem_insert_self _ _
  two := M.two
  card y := by
    classical
    have h1 := S.card_fib M.two y.2.1
    have h2 : (0 : Q) ∉ ({a : S.E o | a.1.1 = y.1} : Finset _).image fun a => φ (some a) := by
      intro h
      obtain ⟨a, ha, h⟩ := mem_image.1 h
      exact M.ne_zero (y.2.2 a (mem_filter.1 ha).2) h
    unfold AA
    rw [card_insert_of_notMem (by convert h2), card_image_of_injOn]
    · have := M.two
      have h3 : #{a : S.E o | a.1.1 = y.1} = q - 1 := by convert h1
      omega
    · intro a ha b hb h
      exact Option.some.inj (M.inj (y.2.2 a (mem_filter.1 ha).2) (y.2.2 b (mem_filter.1 hb).2) h)
  disj := by
    intro x y g hx hy h0
    obtain ⟨a, ha, h1⟩ := (mem_AA.1 hx).resolve_left h0
    obtain ⟨b, hb, h2⟩ := (mem_AA.1 hy).resolve_left h0
    have := Option.some.inj (M.inj (x.2.2 a ha) (y.2.2 b hb) (h1.trans h2.symm))
    subst this
    exact Subtype.ext (ha.symm.trans hb)

omit [Fintype Q] in
lemma Map.ln {x y : X} (h : LG U N x y) : Ln (AA φ U) q (lset U x y) := by
  classical
  obtain ⟨hx, hy, hU, hL, hN⟩ := h
  have hxy : x ≠ y := by rintro rfl; exact hy (S.right _ _)
  have no : o ∉ S.ln x y := nc_o hx hy
  constructor
  · rw [← S.card_ln hxy]
    refine card_bij (fun z _ => z.1) (fun z hz => (mem_filter.1 hz).2)
      (fun _ _ _ _ h => Subtype.ext h) fun z hz => ⟨⟨z, hU z hz⟩, mem_filter.2 ⟨mem_univ _, hz⟩, rfl⟩
  intro s hs t ht hst g hg
  have hs' := (mem_filter.1 hs).2
  have ht' := (mem_filter.1 ht).2
  have hst' : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
  have hl : S.ln x y = S.ln s.1 t.1 := S.ln_eq hst' hs' ht'
  have P := M.pts
  obtain ⟨r, hr, hg⟩ := mem_biUnion.1 hg
  have hr' := (mem_filter.1 hr).2
  rcases mem_AA.1 hg with rfl | ⟨c, hc, hcg⟩
  · exact mem_add.2 ⟨0, P.zero s, 0, P.zero t, by rw [add_zero]⟩
  by_cases h1 : r = s
  · subst h1; exact mem_add.2 ⟨g, hg, 0, P.zero t, by rw [add_zero]⟩
  by_cases h2 : r = t
  · subst h2; exact mem_add.2 ⟨0, P.zero s, g, hg, by rw [zero_add]⟩
  have hc1 : c.1.1 ∈ S.ln s.1 t.1 := by rw [← hl, hc]; exact hr'
  have hn : t.1 ∉ S.ln o s.1 := fun h => by
    have e := S.two hst' (S.right o s.1) h hs' ht'
    exact no (e ▸ S.left _ _)
  have T : ∀ s' t' : X, x ∈ S.ln s' t' → y ∈ S.ln s' t' → ¬ S.Tst c.1.1 c.1.2 o t' s' := by
    intro s' t' h1 h2 hT
    obtain ⟨-, -, O, T0, S0, -⟩ := i6 (S := S) c.1.1 c.1.2 o t' s' c.1.1
    exact not_LE hL hT (gm (Nat.zero_le 1) O) (g1 h1 S0 T0) (g1 h2 S0 T0)
  obtain ⟨a, b, e1, e2, ha, hb, hR⟩ := sum_surj (S := S) s.2.1 hn c.2 hc1
    (fun h => h1 (Subtype.ext (hc.symm.trans h))) (fun h => h2 (Subtype.ext (hc.symm.trans h)))
    (T _ _ (hl ▸ S.left x y) (hl ▸ S.right x y))
    (T _ _ (by rw [S.comm, ← hl]; exact S.left x y) (by rw [S.comm, ← hl]; exact S.right x y))
  have hUa : some (⟨a, ha⟩ : S.E o) ∈ U := s.2.2 _ e1
  have hUb : some (⟨b, hb⟩ : S.E o) ∈ U := t.2.2 _ e2
  have h3 := M.add (some ⟨a, ha⟩) (some ⟨b, hb⟩) (some c) hUa hUb
    (hN ⟨a, ha⟩ ⟨b, hb⟩ (by rw [e1]; exact hs') (by rw [e2]; exact ht') (by
      change a.1 ≠ b.1
      rw [e1, e2]; exact hst')) hR
  exact mem_add.2 ⟨_, mem_AA.2 (Or.inr ⟨⟨a, ha⟩, e1, rfl⟩), _,
    mem_AA.2 (Or.inr ⟨⟨b, hb⟩, e2, rfl⟩), by rw [← h3.2, hcg]⟩

omit [Fintype Q] in
lemma Map.eg {a b : S.E o} (h : LG U N a.1.1 b.1.1) :
    Eg (AA φ U) q (φ (some a)) (φ (some b)) := by
  have hl := M.ln h
  obtain ⟨hx, hy, hU, hL, hN⟩ := h
  have ya := hU _ (S.left _ _)
  have yb := hU _ (S.right _ _)
  have hne : a.1.1 ≠ b.1.1 := fun e => hy (e ▸ S.right _ _)
  refine ⟨⟨_, ya⟩, mem_AA.2 (Or.inr ⟨a, rfl, rfl⟩), M.ne_zero (ya.2 a rfl), _, ⟨_, yb⟩, hl, ?_, ?_,
    fun e => hne (congrArg Subtype.val e), mem_AA.2 (Or.inr ⟨b, rfl, rfl⟩), M.ne_zero (yb.2 b rfl)⟩
  · simp [lset, S.left]
  · simp [lset, S.right]

open Classical in
omit [AddCommGroup Q] [Fintype Q] [DecidableEq Q] M in
/-- pairs whose line meets a small set -/
lemma card_meet (W : Finset X) : #{p : X × X | ∃ r ∈ W, r ∈ S.ln p.1 p.2} ≤
    #W * (Fintype.card X * (q + 2)) := by
  set v := Fintype.card X with hv
  let F : X → Finset (X × X) := fun r =>
    (univ.biUnion fun x => {x} ×ˢ S.ln x r) ∪ {r} ×ˢ univ
  have hs : ({p : X × X | ∃ r ∈ W, r ∈ S.ln p.1 p.2} : Finset _) ⊆ W.biUnion F := by
    intro p hp
    obtain ⟨r, hr, h⟩ := (mem_filter.1 hp).2
    refine mem_biUnion.2 ⟨r, hr, ?_⟩
    by_cases e : r = p.1
    · exact mem_union_right _ (mem_product.2 ⟨mem_singleton.2 e.symm, mem_univ _⟩)
    · exact mem_union_left _ (mem_biUnion.2 ⟨p.1, mem_univ _, mem_product.2
        ⟨mem_singleton_self _, S.sw h e⟩⟩)
  refine (card_le_card hs).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun r _ => ?_))
  refine (card_union_le _ _).trans ?_
  have h1 : #(univ.biUnion fun x => {x} ×ˢ S.ln x r) ≤ v * (q + 1) := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (q + 1) fun x _ => ?_).trans ?_)
    · rw [card_product, card_singleton, one_mul]; exact S.card_ln_le _ _
    · rw [card_univ, smul_eq_mul]
  have h2 : #({r} ×ˢ (univ : Finset X)) = v := by
    rw [card_product, card_singleton, one_mul, card_univ]
  rw [h2]; linarith

open Classical in
omit [AddCommGroup Q] [Fintype Q] [DecidableEq Q] M in
/-- points with an element outside `U`, together with `o` -/
lemma card_not_Yp : #{x : X | ¬ Yp U x} ≤ #Uᶜ + 1 := by
  have hs : ({x : X | ¬ Yp U x} : Finset X) ⊆
      insert o (Uᶜ.image fun a => match a with | none => o | some a => a.1.1) := by
    intro x hx
    have h := (mem_filter.1 hx).2
    simp only [Yp, not_and_or, not_not] at h
    rcases h with h | h
    · exact mem_insert.2 (Or.inl h)
    · push Not at h
      obtain ⟨a, ha, h⟩ := h
      exact mem_insert_of_mem (mem_image.2 ⟨some a, mem_compl.2 h, ha⟩)
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

open Classical in
omit [AddCommGroup Q] [Fintype Q] [DecidableEq Q] M in
lemma card_not_LG : #{p : X × X | ¬ LG U N p.1 p.2} ≤
    (#Uᶜ + 1) * (Fintype.card X * (q + 2)) + #{t ∈ S.LE | t.1 = o} + (q + 1) ^ 2 * #N +
      Fintype.card X := by
  let W : Finset X := {x | ¬ Yp U x}
  let B1 : Finset (X × X) := {p | ∃ r ∈ W, r ∈ S.ln p.1 p.2}
  let B2 : Finset (X × X) := {p | (o, p.1, p.2) ∈ S.LE}
  let F : Option (S.E o) × Option (S.E o) → Finset (X × X) := fun t =>
    match t with
    | (some a, some b) => S.ln a.1.1 b.1.1 ×ˢ S.ln a.1.1 b.1.1
    | _ => ∅
  have oW : o ∈ W := mem_filter.2 ⟨mem_univ _, fun h => h.1 rfl⟩
  have hs : ({p : X × X | ¬ LG U N p.1 p.2} : Finset _) ⊆ B1 ∪ B2 ∪ N.biUnion F ∪
      univ.image (fun x => (x, x)) := by
    intro p hp
    have h := (mem_filter.1 hp).2
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    have c1' : ∀ r ∈ S.ln p.1 p.2, r ∉ W := fun r h1 h2 =>
      c1 (mem_filter.2 ⟨mem_univ _, r, h2, h1⟩)
    have hx : p.1 ≠ o := fun e => c1' _ (S.left _ _) (e ▸ oW)
    refine h ⟨hx, fun h' => ?_, fun z hz => ?_, fun h' => c2 (mem_filter.2 ⟨mem_univ _, h'⟩),
      fun a b ha hb hab hN => ?_⟩
    · by_cases e : p.2 = p.1
      · exact c4 (mem_image.2 ⟨p.1, mem_univ _, Prod.ext rfl e.symm⟩)
      · exact c1' o (S.c3 (Ne.symm e) (S.right o p.1) h' (S.left o p.1)) oW
    · by_contra h'; exact c1' z hz (mem_filter.2 ⟨mem_univ _, h'⟩)
    · exact c3 (mem_biUnion.2 ⟨_, hN, mem_product.2 ⟨S.c3 hab ha hb (S.left _ _),
        S.c3 hab ha hb (S.right _ _)⟩⟩)
  have h1 := card_le_card hs
  have h0 := card_union_le (B1 ∪ B2 ∪ N.biUnion F) (univ.image (fun x : X => (x, x)))
  have h9 : #(univ.image (fun x : X => (x, x))) ≤ Fintype.card X := card_image_le
  have h2 := card_union_le (B1 ∪ B2) (N.biUnion F)
  have h3 := card_union_le B1 B2
  have h4 : #B1 ≤ _ := card_meet (S := S) W
  have h5 : #W ≤ #Uᶜ + 1 := card_not_Yp
  have h6 := Nat.mul_le_mul_right (Fintype.card X * (q + 2)) h5
  have h7 : #B2 ≤ #{t ∈ S.LE | t.1 = o} :=
    card_le_card_of_injOn (fun p => (o, p.1, p.2)) (fun p hp =>
      mem_filter.2 ⟨(mem_filter.1 hp).2, rfl⟩) (fun p _ r _ h => by simpa [Prod.ext_iff] using h)
  have h8 : #(N.biUnion F) ≤ #N * (q + 1) ^ 2 := by
    refine card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun t _ => ?_)
    obtain ⟨_ | a, _ | b⟩ := t <;> simp only [F, card_empty, Nat.zero_le]
    rw [card_product, pow_two]; exact Nat.mul_le_mul (S.card_ln_le _ _) (S.card_ln_le _ _)
  rw [mul_comm (#N)] at h8
  omega

end LS
end NearProjective
