import Few.Spectral

/-!
# 47 kept branches: 129 common neighbourhoods are enough

`sum375`: the changed traces of the other completion meet a changed trace at least 375 times, counted
with the leaves. Put into the eigenvalue bound `spec47` this gives `changed432`.
-/

namespace Kept.Sys

open Finset
open scoped Classical

variable {L X E X' E' : Type*} [Fintype L] [Fintype X] [Fintype E] [Fintype X'] [Fintype E']
  {J N : L → L → Prop}

/-- Changed traces of `S'` on a leaf. -/
noncomputable def chg (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (p : L) : ℕ := #{x | S'.I x p ∧ S.New S' x}

/-- The sizes minus one of the changed traces through a leaf of `b` add up to at least 46. -/
theorem sizes46 (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) {b : X} {p : L} (hb : S'.New S b)
    (hp : S.I b p) : 46 ≤ ∑ x with S'.I x p ∧ S.New S' x, (#(S.tr b ∩ S'.tr x) - 1) := by
  have h := S'.sum_meet_in (A := S.tr b) (by simpa using hp) fun q hq h =>
    (S.joined p q).2 ⟨h.symm, b, hp, by simpa using hq⟩
  rw [S.card_tr] at h
  have h1 : ∑ x with S'.I x p, #{q ∈ S.tr b | S'.I x q} ≤
      ∑ x with S'.I x p, (1 + if S.New S' x then #(S.tr b ∩ S'.tr x) - 1 else 0) := by
    refine sum_le_sum fun x _ => ?_
    have e : ({q ∈ S.tr b | S'.I x q} : Finset L) = S.tr b ∩ S'.tr x := by ext q; simp
    rw [e]
    split_ifs with hx
    · omega
    · simp only [New, not_forall, not_not] at hx
      obtain ⟨y, hy⟩ := hx
      rw [← hy]
      have := S.meet_one (b := b) (y := y) (by rintro rfl; exact hb x hy.symm)
      omega
  rw [sum_add_distrib, ← sum_filter, filter_filter, sum_const, smul_eq_mul, mul_one, S'.through] at h1
  omega

/-- A leaf of `b` off a trace `x` is on at least `|b ∩ x|` changed traces. -/
theorem off_le (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) {b : X} {q : L} (hb : S'.New S b)
    (hq : S.I b q) {x : X'} (hx : ¬ S'.I x q) : #(S.tr b ∩ S'.tr x) ≤ S.chg S' q := by
  have ex : ∀ y ∈ S.tr b ∩ S'.tr x, ∃ z, S'.I z q ∧ S'.I z y := fun y hy => by
    simp only [mem_inter, mem_tr] at hy
    obtain ⟨_, z, h1, h2⟩ := (S'.joined q y).1 ((S.joined q y).2 ⟨by rintro rfl; exact hx hy.2, b, hq, hy.1⟩)
    exact ⟨z, h1, h2⟩
  obtain ⟨y0, hy0⟩ | h0 := (S.tr b ∩ S'.tr x).eq_empty_or_nonempty.symm
  swap
  · rw [h0]; simp
  have : Nonempty X' := ⟨x⟩
  have ex' : ∀ y, ∃ z, y ∈ S.tr b ∩ S'.tr x → S'.I z q ∧ S'.I z y := fun y => by
    by_cases h : y ∈ S.tr b ∩ S'.tr x
    · obtain ⟨z, hz⟩ := ex y h; exact ⟨z, fun _ => hz⟩
    · exact ⟨x, fun h1 => absurd h1 h⟩
  choose g g0 using ex'
  have g1 := fun y hy => (g0 y hy).1
  have g2 := fun y hy => (g0 y hy).2
  refine card_le_card_of_injOn g (fun y hy => ?_) fun y hy y' hy' h => ?_
  · have hy0 := mem_inter.1 hy
    simp only [mem_tr] at hy0
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, g1 y hy, fun w hw => ?_⟩)
    have hwb : w = b := S.lin w b q y (by rintro rfl; exact hx hy0.2)
      (by rw [← mem_tr, hw]; simpa using g1 y hy) (by rw [← mem_tr, hw]; simpa using g2 y hy) hq hy0.1
    exact hb (g y) (by rw [← hw, hwb])
  · have hy0 := mem_inter.1 (mem_coe.1 hy)
    have hy1 := mem_inter.1 (mem_coe.1 hy')
    simp only [mem_tr] at hy0 hy1
    by_contra hne
    have := S'.lin (g y) x y y' hne (g2 y hy) (by rw [h]; exact g2 y' hy') hy0.2 hy1.2
    exact hx (this ▸ g1 y hy)

/-- **At least 375 meetings.** -/
theorem sum375 (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (hE' : Fintype.card E' = 10) {b : X}
    (hb : S'.New S b) : 375 ≤ ∑ p ∈ S.tr b, S.chg S' p := by
  have hD := S.card_tr b
  have t10 : ∀ p, S.chg S' p ≤ 10 := fun p => by
    refine (card_le_card (t := ({x | S'.I x p} : Finset X')) fun x hx => ?_).trans (by rw [S'.through, hE'])
    simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.1
  have s9 : ∀ x, #(S.tr b ∩ S'.tr x) ≤ 9 := fun x => by have := S.overlap S' (hb x); omega
  obtain ⟨p0, hp0⟩ : (S.tr b).Nonempty := card_pos.1 (by omega)
  obtain ⟨x1, -⟩ := card_pos.1 (by rw [S'.through p0, hE']; norm_num : 0 < #{x | S'.I x p0})
  obtain ⟨x0, -, hmax⟩ := exists_max_image univ (fun x => #(S.tr b ∩ S'.tr x)) ⟨x1, mem_univ _⟩
  generalize hc : #(S.tr b ∩ S'.tr x0) = c at hmax
  have hc9 : c ≤ 9 := hc ▸ s9 x0
  have low : ∀ p ∈ S.tr b, 46 ≤ S.chg S' p * (c - 1) := fun p hp =>
    (S.sizes46 S' hb (by simpa using hp)).trans (by
      simpa [chg] using sum_le_card_nsmul _ _ (c - 1) fun x _ => Nat.sub_le_sub_right (hmax x (mem_univ x)) 1)
  have hL : S.tr b ∩ S'.tr x0 ⊆ S.tr b := inter_subset_left
  have off : ∀ q ∈ S.tr b \ (S.tr b ∩ S'.tr x0), c ≤ S.chg S' q := fun q hq => by
    simp only [mem_sdiff, mem_inter, mem_tr, not_and] at hq
    exact hc ▸ S.off_le S' hb hq.1 (hq.2 hq.1)
  have all : ∀ u, (∀ p ∈ S.tr b, u ≤ S.chg S' p) → 47 * u ≤ ∑ p ∈ S.tr b, S.chg S' p := fun u hu => by
    simpa [hD] using card_nsmul_le_sum _ _ _ hu
  have hc6 : 6 ≤ c := by
    by_contra h
    have := low p0 hp0
    have : S.chg S' p0 * (c - 1) ≤ 10 * 4 := Nat.mul_le_mul (t10 p0) (by omega)
    omega
  have hcc : c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 := by omega
  rcases hcc with rfl | rfl | rfl | rfl
  · have := all 8 fun p hp => by have := low p hp; omega
    omega
  · have := all 8 fun p hp => by have := low p hp; omega
    omega
  · -- at most one leaf has only seven changed traces
    have two : ∀ p ∈ S.tr b, S.chg S' p < 8 → ∀ q ∈ S.tr b, S.chg S' q < 8 → p = q := by
      intro p hp hp7 q hq hq7
      by_contra hne
      have h1 : 1 < #{x | (S'.I x p ∧ S.New S' x) ∧ #(S.tr b ∩ S'.tr x) = 8} := by
        by_contra h2
        have h3 : ∑ x with S'.I x p ∧ S.New S' x, (#(S.tr b ∩ S'.tr x) - 1) ≤
            ∑ x with S'.I x p ∧ S.New S' x, (6 + if #(S.tr b ∩ S'.tr x) = 8 then 1 else 0) :=
          sum_le_sum fun x _ => by
            have := hmax x (mem_univ x)
            split_ifs <;> omega
        rw [sum_add_distrib, sum_boole, filter_filter, sum_const, smul_eq_mul] at h3
        have h4 := S.sizes46 S' hb (by simpa using hp)
        simp only [chg] at hp7
        simp only [Nat.cast_id] at h3
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h1
      simp only [mem_filter, mem_univ, true_and] at hx hy
      have on : ∀ x, #(S.tr b ∩ S'.tr x) = 8 → S'.I x q := fun x h => by
        by_contra h5
        have := S.off_le S' hb (by simpa using hq) h5
        omega
      exact hxy (S'.lin x y p q hne hx.1.1 (on x hx.2) hy.1.1 (on y hy.2))
    have h1 : ∑ p ∈ S.tr b, 8 ≤ ∑ p ∈ S.tr b, (S.chg S' p + if S.chg S' p < 8 then 1 else 0) :=
      sum_le_sum fun p hp => by
        have := low p hp
        split_ifs <;> omega
    rw [sum_add_distrib, sum_boole, sum_const, hD] at h1
    have h2 : #{p ∈ S.tr b | S.chg S' p < 8} ≤ 1 := card_le_one.2 fun p hp q hq => by
      rw [mem_filter] at hp hq
      exact two p hp.1 hp.2 q hq.1 hq.2
    simp only [Nat.cast_id, smul_eq_mul] at h1
    omega
  · have := Few.sum_low hL (S.chg S') 6 9 (fun p hp => by have := low p (hL hp); omega) off
    rw [hc, hD] at this; omega

/-- The changed traces on a leaf are equally many in both completions. -/
theorem chg_symm (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (h : Fintype.card E = Fintype.card E') (p : L) :
    S.chg S' p = S'.chg S p := by
  have i1 : ∀ i ∈ (univ : Finset X), ∀ j ∈ (univ : Finset X), S.tr i = S.tr j → i = j :=
    fun i _ j _ h => S.tr_inj (by norm_num) h
  have i2 : ∀ i ∈ (univ : Finset X'), ∀ j ∈ (univ : Finset X'), (∃ k ∈ (univ : Finset X), S.tr k = S'.tr i) →
      S'.tr i = S'.tr j → i = j := fun i _ j _ _ h => S'.tr_inj (by norm_num) h
  have := Few.count_new S.tr S'.tr univ univ i1 i2 (fun A => p ∈ A) (by
    simp only [mem_tr]; rw [S.through, S'.through, h])
  have e1 : ∀ x, (x ∈ Few.new S.tr S'.tr univ univ ∧ p ∈ S.tr x) ↔ (S.I x p ∧ S'.New S x) := fun x => by
    rw [Few.mem_new, mem_tr]
    exact ⟨fun h => ⟨h.2, fun y => h.1.2 y (mem_univ _)⟩, fun h => ⟨⟨mem_univ _, fun y _ => h.2 y⟩, h.1⟩⟩
  have e2 : ∀ x, (x ∈ Few.new S'.tr S.tr univ univ ∧ p ∈ S'.tr x) ↔ (S'.I x p ∧ S.New S' x) := fun x => by
    rw [Few.mem_new, mem_tr]
    exact ⟨fun h => ⟨h.2, fun y => h.1.2 y (mem_univ _)⟩, fun h => ⟨⟨mem_univ _, fun y _ => h.2 y⟩, h.1⟩⟩
  unfold chg
  refine Eq.trans ?_ (this.symm.trans ?_)
  · congr 1; ext x; rw [mem_filter, mem_filter, e2]; simp
  · congr 1; ext x; rw [mem_filter, mem_filter, e1]; simp

/-- From a lower bound for the meetings with each changed trace to the squares. -/
theorem sq_ge (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (h : Fintype.card E = Fintype.card E') (c : ℕ)
    (hc : ∀ b, S'.New S b → c ≤ ∑ p ∈ S.tr b, S.chg S' p) :
    c * #{b | S'.New S b} ≤ ∑ p, S'.chg S p ^ 2 := by
  have h1 : ∑ b with S'.New S b, ∑ p ∈ S.tr b, S.chg S' p = ∑ p, S'.chg S p ^ 2 := by
    have : ∀ b, ∑ p ∈ S.tr b, S.chg S' p = ∑ p, if S.I b p then S.chg S' p else 0 := fun b => by
      rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
      ext p; simp
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_filter, sum_const, filter_filter, smul_eq_mul, S.chg_symm S' h p, sq]
    congr 1
    simp only [chg]
    congr 1
    ext b; simp [and_comm]
  rw [← h1, mul_comm]
  simpa using card_nsmul_le_sum ({b | S'.New S b} : Finset X) _ c fun b hb => hc b (mem_filter.1 hb).2

/-- **A second completion changes at least 432 of the 560 traces.** -/
theorem changed432 (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (T : S.Tight) (hE : Fintype.card E = 10)
    (hE' : Fintype.card E' = 10) (hL : Fintype.card L = 2632) :
    #{x | S'.New S x} = 0 ∨ 432 ≤ #{x | S'.New S x} := by
  rcases Nat.eq_zero_or_pos (#{x | S'.New S x}) with h | h
  · exact .inl h
  right
  let z : X → ℤ := fun x => if S'.New S x then 1 else 0
  have h1 := S.spec47 T hE hL z
  have z1 : ∑ x, z x = #{x | S'.New S x} := by simp [z]
  have z2 : ∑ x, z x ^ 2 = #{x | S'.New S x} := by simp [z]
  have z3 : ∀ p, ∑ x with S.I x p, z x = (S'.chg S p : ℤ) := fun p => by
    simp only [z, chg]; rw [sum_boole, filter_filter]
  have z5 : 375 * (#{x | S'.New S x} : ℤ) ≤ ∑ p, (∑ x with S.I x p, z x) ^ 2 := by
    simp_rw [z3]
    exact_mod_cast S.sq_ge S' (hE.trans hE'.symm) 375 fun b hb => S.sum375 S' hE' hb
  have z6 : (∑ x, z x) ^ 2 ≤ 10 * ∑ e, (∑ x with S.br x = e, z x) ^ 2 := by
    have h2 : ∑ e, ∑ x with S.br x = e, z x = ∑ x, z x := by
      simp_rw [sum_filter]; rw [sum_comm]; simp
    have h3 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset E)) (f := fun e => ∑ x with S.br x = e, z x)
    rw [h2, card_univ, hE] at h3; exact_mod_cast h3
  rw [z2] at h1
  rw [z1] at h1 z6
  have h3 : (1 : ℤ) ≤ #{x | S'.New S x} := by exact_mod_cast h
  have : (432 : ℤ) ≤ #{x | S'.New S x} := by nlinarith
  exact_mod_cast this

/-- 129 common traces, on whatever branches, are enough. -/
theorem all129 (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (T : S.Tight) (hE : Fintype.card E = 10)
    (hE' : Fintype.card E' = 10) (hL : Fintype.card L = 2632) (C : Finset X) (hC : 129 ≤ #C)
    (h : ∀ x ∈ C, ∃ y, S'.tr y = S.tr x) : (∀ x, ∃ y, S'.tr y = S.tr x) ∧ ∀ y, ∃ x, S.tr x = S'.tr y := by
  have hX := S.card_erased hE hL
  have h1 : #{x | S'.New S x} + #C ≤ Fintype.card X := by
    rw [← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy⟩ := h x hx'
      exact (mem_filter.1 hx).2 y hy
  have h3 := (S.changed432 S' T hE hE' hL).resolve_right (by omega)
  refine S.all239 S' hE hE' hL univ (by rw [card_univ, hX]; norm_num) fun x _ => ?_
  by_contra hno
  have : x ∈ ({x | S'.New S x} : Finset X) := mem_filter.2 ⟨mem_univ _, fun y e => hno ⟨y, e⟩⟩
  rw [card_eq_zero.1 h3] at this
  exact absurd this (notMem_empty x)

end Kept.Sys

namespace Kept

open Finset
open scoped Classical

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
  {r : V} {r' : V'} {E : Finset V} {E' : Finset V'} {k : ℕ}

/-- **129 neighbourhoods anywhere.** Erase ten branches. If 129 of the 560 erased leaves keep their
neighbourhood, on whatever branches, the isomorphism of the kept parts extends. -/
theorem extends_129 (hG : Moore G 57) (hG' : Moore G' 57) (hE : ∀ e ∈ E, G.Adj r e)
    (hE' : ∀ e ∈ E', G'.Adj r' e) (h : #E = 10) (h' : #E' = 10)
    (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v})
    (H : 129 ≤ #{x : Lost G r E | ∃ y : Lost G' r' E', Same φ x.1 y.1}) :
    ∃ ψ : G ≃g G', ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 := by
  obtain ⟨c, hc⟩ := card_pos.1 (by omega : 0 < #E)
  have hr := root_root hG hG' hE hE' ⟨c, hc⟩ (card_pos.1 (by omega)) (by omega) φ
  obtain ⟨S, S', T, _, b1, b2, m⟩ := pair hG hG' hE hE' (t := 47) (by omega) (by omega) φ hr
  have hL : Fintype.card (Leaf G r E) = 2632 := by rw [card_leaf hG hE, h]
  have cE : Fintype.card E = 10 := by simpa using h
  have cE' : Fintype.card E' = 10 := by simpa using h'
  obtain ⟨h4, h5⟩ := S.all129 S' T cE cE' hL _ H fun x hx => by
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
