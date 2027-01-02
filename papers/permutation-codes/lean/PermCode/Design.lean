import PermCode.Join

/-!
# The design of Bereg–Dukes Lemma 3.3, for a prime `t`

Points: `m` full groups of size `t` and one group cut down to `u` points
(`u ≤ t`, `m + 1 ≤ t`). Blocks: the lines `y = a g + b` over `ZMod t`, and the groups.
Every block has size `m`, `m + 1`, `t` or `u`.
-/

namespace PermCode

open Finset Function

namespace Design

variable (m t u : ℕ) [Fact t.Prime]

abbrev Pt := {p : Fin (m + 1) × ZMod t // p.1.val < m ∨ p.2.val < u}

/-- The group label as a field element. -/
def cg (g : Fin (m + 1)) : ZMod t := (g.val : ZMod t)

variable {m t u}

lemma cg_inj (hmt : m + 1 ≤ t) : Injective (cg m t) := by
  intro g g' h
  unfold cg at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact Fin.ext h

variable (m t u)

def line (a b : ZMod t) : Finset (Pt m t u) :=
  univ.filter fun p => p.1.2 = a * cg m t p.1.1 + b

def fib (g : Fin (m + 1)) : Finset (Pt m t u) := univ.filter fun p => p.1.1 = g

def blocks : Finset (Finset (Pt m t u)) :=
  (univ.image fun ab : ZMod t × ZMod t => line m t u ab.1 ab.2) ∪ univ.image (fib m t u)

variable {m t u}

lemma mem_blocks (B : Finset (Pt m t u)) :
    B ∈ blocks m t u ↔ (∃ a b, B = line m t u a b) ∨ ∃ g, B = fib m t u g := by
  simp only [blocks, mem_union, mem_image, mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨a, b, h⟩ | ⟨g, h⟩)
    · exact Or.inl ⟨a, b, h.symm⟩
    · exact Or.inr ⟨g, h.symm⟩
  · rintro (⟨a, b, h⟩ | ⟨g, h⟩)
    · exact Or.inl ⟨a, b, h.symm⟩
    · exact Or.inr ⟨g, h.symm⟩

lemma isPBD (hmt : m + 1 ≤ t) : IsPBD (blocks m t u) := by
  intro x y hxy
  have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  by_cases hg : x.1.1 = y.1.1
  · refine ⟨fib m t u x.1.1, ⟨(mem_blocks _).mpr (Or.inr ⟨_, rfl⟩), by simp [fib],
      by simp [fib, hg]⟩, ?_⟩
    rintro B ⟨hB, hx, hy⟩
    rcases (mem_blocks B).mp hB with ⟨a, b, rfl⟩ | ⟨g', rfl⟩
    · exfalso
      simp only [line, mem_filter, mem_univ, true_and] at hx hy
      apply hxy'
      refine Prod.ext (by simpa using hg) ?_
      rw [hx, hy, hg]
    · simp only [fib, mem_filter, mem_univ, true_and] at hx
      rw [hx]
  · have hc : cg m t x.1.1 - cg m t y.1.1 ≠ 0 :=
      sub_ne_zero.mpr (fun h => hg (cg_inj hmt h))
    set a := (x.1.2 - y.1.2) / (cg m t x.1.1 - cg m t y.1.1)
    set b := x.1.2 - a * cg m t x.1.1
    have hxa : x.1.2 = a * cg m t x.1.1 + b := by simp [b]
    have hya : y.1.2 = a * cg m t y.1.1 + b := by
      simp only [a, b]; field_simp; ring
    clear_value a b
    refine ⟨line m t u a b, ⟨(mem_blocks _).mpr (Or.inl ⟨a, b, rfl⟩), by simp [line, hxa],
      by simp [line, hya]⟩, ?_⟩
    rintro B ⟨hB, hx, hy⟩
    rcases (mem_blocks B).mp hB with ⟨a', b', rfl⟩ | ⟨g', rfl⟩
    · simp only [line, mem_filter, mem_univ, true_and] at hx hy
      have h1 : (a' - a) * (cg m t x.1.1 - cg m t y.1.1) = 0 := by
        linear_combination (hxa - hya) - (hx - hy)
      have ha : a' = a := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hc)
      have hb : b' = b := by rw [ha] at hx; linear_combination hxa - hx
      rw [ha, hb]
    · exfalso
      simp only [fib, mem_filter, mem_univ, true_and] at hx hy
      exact hg (hx.trans hy.symm)

lemma card_fib_lt (hmt : m + 1 ≤ t) (g : Fin (m + 1)) (hg : g.val < m) :
    (fib m t u g).card = t := by
  have : fib m t u g = univ.image (fun z : ZMod t => (⟨(g, z), Or.inl hg⟩ : Pt m t u)) := by
    ext p
    simp only [fib, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h; exact ⟨p.1.2, by ext <;> simp [h]⟩
    · rintro ⟨z, rfl⟩; rfl
  rw [this, card_image_of_injective, card_univ, ZMod.card]
  intro z z' h
  simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and] at h
  exact h

lemma card_lt_val (hut : u ≤ t) :
    (univ.filter fun z : ZMod t => z.val < u).card = u := by
  have ht : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  refine Eq.trans ?_ (card_range u)
  apply card_nbij' (fun z : ZMod t => z.val) (fun k : ℕ => (k : ZMod t))
  · intro z hz; simpa using hz
  · intro k hk
    simp only [coe_range, Set.mem_Iio] at hk
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    rw [ZMod.val_cast_of_lt (by omega)]; exact hk
  · intro z _; simp [ZMod.natCast_zmod_val]
  · intro k hk
    simp only [coe_range, Set.mem_Iio] at hk
    simp [ZMod.val_cast_of_lt (show k < t by omega)]

lemma card_fib_last (hut : u ≤ t) : (fib m t u (Fin.last m)).card = u := by
  refine Eq.trans ?_ (card_lt_val (t := t) hut)
  have key : ∀ p : Pt m t u, p.1.1 = Fin.last m → p.1.2.val < u := by
    intro p hp
    rcases p.2 with h | h
    · rw [hp] at h; simp at h
    · exact h
  refine card_bij' (fun p _ => p.1.2)
    (fun z hz => (⟨(Fin.last m, z), Or.inr (by simpa using hz)⟩ : Pt m t u))
    ?hi ?hj ?li ?ri
  case hi =>
    intro p hp
    simp only [fib, mem_filter, mem_univ, true_and] at hp
    simpa using key p hp
  case hj => intro z hz; simp [fib]
  case li =>
    intro p hp
    simp only [fib, mem_filter, mem_univ, true_and] at hp
    ext <;> simp [hp]
  case ri => intro z hz; rfl

lemma card_line (hmt : m + 1 ≤ t) (a b : ZMod t) :
    (line m t u a b).card = m ∨ (line m t u a b).card = m + 1 := by
  classical
  set P : Fin (m + 1) → Prop := fun g => g.val < m ∨ (a * cg m t g + b).val < u
  have hc : (line m t u a b).card = (univ.filter P).card := by
    refine card_bij' (fun p _ => p.1.1)
      (fun g hg => (⟨(g, a * cg m t g + b), by simpa using hg⟩ : Pt m t u)) ?hi ?hj ?li ?ri
    case hi =>
      intro p hp
      simp only [line, mem_filter, mem_univ, true_and] at hp
      simp only [mem_filter, mem_univ, true_and, P]
      have := p.2
      rw [hp] at this; exact this
    case hj => intro g hg; simp [line]
    case li =>
      intro p hp
      simp only [line, mem_filter, mem_univ, true_and] at hp
      ext <;> simp [hp]
    case ri => intro g hg; rfl
  have h1 : (univ.filter fun g : Fin (m + 1) => g.val < m).card = m := by
    have := Fin.card_filter_val_lt (n := m + 1) (m := m)
    simpa using this
  have h2 : (univ.filter fun g : Fin (m + 1) => g.val < m) ⊆ univ.filter P := by
    intro g; simp only [mem_filter, mem_univ, true_and, P]; exact Or.inl
  have h3 := card_le_card h2
  have h4 : (univ.filter P).card ≤ m + 1 := by
    calc (univ.filter P).card ≤ (univ : Finset (Fin (m + 1))).card := card_le_card (filter_subset _ _)
      _ = m + 1 := by simp
  rw [hc]; omega

lemma card_pt (hmt : m + 1 ≤ t) (hut : u ≤ t) : Fintype.card (Pt m t u) = m * t + u := by
  classical
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun p : Pt m t u => p.1.1)
    (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
  have hf : ∀ g, (univ.filter fun p : Pt m t u => p.1.1 = g) = fib m t u g := fun g => rfl
  simp only [hf]
  rw [Fin.sum_univ_castSucc, card_fib_last hut]
  have : ∀ k : Fin m, (fib m t u (Fin.castSucc k)).card = t :=
    fun k => card_fib_lt hmt _ (by simp)
  simp only [this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end Design

/-- **Bereg–Dukes Lemma 3.3 with Theorem 3.1**, for a prime `t`: codes of lengths
`m`, `m + 1`, `t`, `u` give a code of length `m t + u`. -/
theorem design_join {m t u r : ℕ} (ht : t.Prime) (hmt : m + 1 ≤ t) (hut : u ≤ t)
    (h1 : HasIPC m r) (h2 : HasIPC (m + 1) r) (h3 : HasIPC t r) (h4 : HasIPC u r) :
    HasIPC (m * t + u) r := by
  haveI := Fact.mk ht
  rw [← Design.card_pt (u := u) hmt hut]
  apply join_of_sizes _ (Design.isPBD hmt)
  intro B hB
  rcases (Design.mem_blocks B).mp hB with ⟨a, b, rfl⟩ | ⟨g, rfl⟩
  · rcases Design.card_line (u := u) hmt a b with h | h <;> rw [h]
    · exact h1
    · exact h2
  · by_cases hg : g.val < m
    · rw [Design.card_fib_lt hmt g hg]; exact h3
    · have : g = Fin.last m := Fin.ext (by have := g.2; simp; omega)
      rw [this, Design.card_fib_last hut]; exact h4

end PermCode
