import VT.JoinB
import VT.LocalCover
import UniformPaths.BipJoin
import UniformPaths.Assemble

/-! # From joining edges and path covers of the parts to a Hamilton cycle -/

open Finset Classical

namespace VT

open UniformPaths HamJoin

variable {V ι : Type} [Fintype V] [Fintype ι] {G H : SimpleGraph V} {p : V → Option ι} {c : ι → V → Bool}
  {F : ι → SimpleGraph V} {K : ι × Option V → ℕ} {S : Finset (V × V)} {π : V → ι}

lemma card_bool {α : Type*} (s : Finset α) (q : α → Bool) :
    #s = #{a ∈ s | q a = true} + #{a ∈ s | q a = false} := by
  rw [← card_filter_add_card_filter_not (s := s) (fun a => q a = true)]; simp

theorem glue (hHG : H ≤ G) (FH : ∀ i, F i ≤ H) (hp : ∀ v, p v = some (π v)) (hj : JoinsB G p c F K S)
    (h3 : 3 ≤ Fintype.card V) (two : ∃ u v, π u ≠ π v)
    (loc : ∀ (i : ι) (κ : Type) [Fintype κ] [Nonempty κ] (s e : κ → V), Function.Injective s → Function.Injective e →
      (∀ j j', s j ≠ e j') → (∀ j, π (s j) = i) → (∀ j, π (e j) = i) →
      (∀ v, π v = i → #{j | (F i).Adj v (s j)} + #{j | (F i).Adj v (e j)} ≤ 2 * K (i, some v)) →
      (∑ j, (sz (c i (s j)) + sz (c i (e j))) =
        2 * ((#{v | π v = i ∧ c i v = true} : ℤ) - #{v | π v = i ∧ c i v = false})) →
      ∃ P : κ → List V, (∀ j, IsP (F i) (s j) (e j) (P j)) ∧ (∀ j j' v, v ∈ P j → v ∈ P j' → j = j') ∧
        ∀ v, π v = i ↔ ∃ j, v ∈ P j) : G.IsHamiltonian := by
  obtain ⟨u₀, v₀, huv⟩ := two
  have nd1 : ∀ v ε, nd p c (v, ε) = some (π v, xor (c (π v) v) ε) := fun v ε => by simp [nd, hp]
  have ndz : ∀ v ε (z : ι × Bool), nd p c (v, ε) = some z ↔ π v = z.1 ∧ c z.1 v = xor z.2 ε := by
    rintro v ε ⟨i, t⟩
    rw [nd1, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨rfl, h⟩; rw [h]; simp
  -- ends of each kind in a part
  let a1 : ι → Bool → ℕ := fun i t => #{e ∈ S | π e.1 = i ∧ c i e.1 = t}
  let a2 : ι → Bool → ℕ := fun i t => #{e ∈ S | π e.2 = i ∧ c i e.2 = t}
  let X : ι → Bool → ℕ := fun i t => #{v | π v = i ∧ c i v = t}
  have circ : ∀ i t, a1 i t + X i (!t) = a2 i (!t) + X i t := by
    intro i t
    have := hj.circ (i, t)
    simp only [ndz, Bool.xor_false, Bool.xor_true] at this
    exact this
  have s1 : ∀ i, #{e ∈ S | π e.1 = i} = a1 i true + a1 i false := by
    intro i; rw [card_bool _ fun e => c i e.1, filter_filter, filter_filter]
  have s2 : ∀ i, #{e ∈ S | π e.2 = i} = a2 i true + a2 i false := by
    intro i; rw [card_bool _ fun e => c i e.2, filter_filter, filter_filter]
  have s12 : ∀ i, #{e ∈ S | π e.1 = i} = #{e ∈ S | π e.2 = i} := by
    intro i
    have h1 := circ i true; have h2 := circ i false
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    rw [s1, s2]; omega
  let E := {e // e ∈ S}
  let x : E → V := fun e => e.1.1
  let y : E → V := fun e => e.1.2
  have adj : ∀ e : E, G.Adj (x e) (y e) := fun e => hj.adj e.1 e.2
  have toE : ∀ q : V × V → Prop, #{e : E | q e.1} = #{e ∈ S | q e} := by
    intro q
    refine card_bij (fun e _ => e.1) (fun e he => mem_filter.2 ⟨e.2, (mem_filter.1 he).2⟩)
      (fun _ _ _ _ h => Subtype.ext h) fun e he => ⟨⟨e, (mem_filter.1 he).1⟩, mem_filter.2 ⟨mem_univ _,
        (mem_filter.1 he).2⟩, rfl⟩
  have even : ∑ e ∈ (univ : Finset E), uu (fun e => π (x e)) (fun e => π (y e)) e = 0 := by
    ext q
    have e1 : ∀ z : E → V, ∑ e, (dl (π (z e)) : _ → ZMod 2) q = (#{e | π (z e) = q} : ZMod 2) := by
      intro z
      rw [card_filter]; push_cast
      refine sum_congr rfl fun e _ => ?_
      simp [dl, Pi.single_apply, eq_comm]
    simp only [uu]
    rw [sum_add_distrib, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, e1, e1]
    have h1 := toE fun e => π e.1 = q
    have h2 := toE fun e => π e.2 = q
    rw [show #{e | π (x e) = q} = #{e | π (y e) = q} from h1.trans ((s12 q).trans h2.symm)]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨L, l1, l2, l3, l4⟩ := euler (p := fun e => π (x e)) (q := fun e => π (y e)) univ (π v₀)
    even (by
      intro Y hX hXu
      obtain ⟨e, heS, he⟩ := hj.conn Y ⟨_, hX⟩ hXu
      simp only [hp, Option.some.injEq, exists_eq_right'] at he
      refine ⟨⟨e, heS⟩, mem_univ _, ?_⟩
      by_cases h' : π e.1 ∈ Y
      · exact ⟨true, by simpa [src] using h', by
          simp only [tgt, ite_true]; exact fun k => he ⟨fun _ => k, fun _ => h'⟩⟩
      · refine ⟨false, ?_, by simpa [tgt] using h'⟩
        simp only [src]
        by_contra k
        exact he ⟨fun h => absurd h h', fun h => absurd h k⟩)
  have hL : L ≠ [] := by
    rintro rfl
    have h1 := l4 (π u₀)
    simp at h1; exact huv h1
  refine assemble_trail π x y id adj (fun e => (adj e).ne) H hHG h3 (Fintype.card V) L (π v₀) hL l1 l2
    ?_ ?_ (fun q => ⟨univ, by simp, by simp⟩) ?_
  · intro a _ b _ hab
    exact Subtype.ext (hj.match' _ a.1.2 _ b.1.2 hab)
  · intro w
    rcases l4 (π w) with h' | h'
    · rw [h']
      cases L with
      | nil => exact absurd rfl hL
      | cons d l => exact ⟨d, by simp, l1.1⟩
    · exact h'
  · intro i κ _ _ s e hs he hse _ hf
    have hf' : ∀ f : V → ℕ, ∑ j, f (s j) + ∑ j, f (e j) =
        ∑ a ∈ S, ((if π a.1 = i then f a.1 else 0) + if π a.2 = i then f a.2 else 0) := by
      intro f
      rw [hf f, ← sum_coe_sort S]
      have := List.sum_toFinset (fun a : E => (if π a.1.1 = i then f a.1.1 else 0) +
        if π a.1.2 = i then f a.1.2 else 0) l2
      rw [List.map_map] at this
      refine Eq.trans this.symm (sum_congr ?_ fun _ _ => rfl)
      convert l3
    have ind : ∀ (q : V → Prop), #{j | q (s j)} + #{j | q (e j)} =
        #{a ∈ S | π a.1 = i ∧ q a.1} + #{a ∈ S | π a.2 = i ∧ q a.2} := by
      intro q
      have := hf' fun v => if q v then 1 else 0
      rw [sum_add_distrib] at this
      simp only [← ite_and] at this
      simpa only [card_filter] using this
    obtain ⟨P, P1, P2, P3⟩ := loc i κ (fun j => (s j).1) (fun j => (e j).1)
      (fun _ _ h => hs (Subtype.ext h)) (fun _ _ h => he (Subtype.ext h)) (fun j j' h => hse j j' (Subtype.ext h))
      (fun j => (s j).2) (fun j => (e j).2) (fun v _ => by
        rw [ind fun w => (F i).Adj v w, two_mul]
        have hk := hj.few (i, some v)
        refine add_le_add (le_trans (card_le_card fun a ha => ?_) hk) (le_trans (card_le_card fun a ha => ?_) hk)
        · obtain ⟨h1, h2, h4⟩ := mem_filter.1 ha
          refine mem_filter.2 ⟨h1, Or.inl ⟨by rw [hp, h2], fun w hw => ?_⟩⟩
          obtain rfl := Option.some.inj hw; exact h4
        · obtain ⟨h1, h2, h4⟩ := mem_filter.1 ha
          refine mem_filter.2 ⟨h1, Or.inr ⟨by rw [hp, h2], fun w hw => ?_⟩⟩
          obtain rfl := Option.some.inj hw; exact h4) (by
        have szs : ∀ z : κ → V, ∑ j, sz (c i (z j)) = (#{j | c i (z j) = true} : ℤ) - #{j | c i (z j) = false} := by
          intro z
          rw [card_filter, card_filter]; push_cast
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by cases c i (z j) <;> simp [sz]
        rw [sum_add_distrib, szs, szs]
        have h1 : #{j | c i (s j) = true} + #{j | c i (e j) = true} = a1 i true + a2 i true := by
          convert ind fun v => c i v = true
        have h2 : #{j | c i (s j) = false} + #{j | c i (e j) = false} = a1 i false + a2 i false := by
          convert ind fun v => c i v = false
        have h4 := circ i true; have h5 := circ i false
        simp only [Bool.not_true, Bool.not_false] at h4 h5
        change _ = 2 * ((X i true : ℤ) - X i false)
        zify at h1 h2 h4 h5
        linarith)
    have hmem : ∀ j, ∀ v ∈ P j, π v = i := fun j v hv => (P3 v).2 ⟨j, hv⟩
    let Q : κ → List {v // π v = i} := fun j => (P j).pmap (fun v h => ⟨v, h⟩) (hmem j)
    have Qm : ∀ j, (Q j).map Subtype.val = P j := fun j => by simp [Q, List.map_pmap]
    have Qi : ∀ j (v : {v // π v = i}), v ∈ Q j ↔ v.1 ∈ P j := by
      intro j v; rw [← Qm j, List.mem_map]
      exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨w, h1, h2⟩ => Subtype.ext h2 ▸ h1⟩
    refine ⟨Q, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j j' v h h' => ?_, fun v => ?_⟩
    · have := (P1 j).chain
      rw [← Qm j, List.isChain_map] at this
      exact this.imp fun a b h => FH i h
    · have := (P1 j).head
      rw [← Qm j, List.head?_map, Option.map_eq_some_iff] at this
      obtain ⟨w, h1, h2⟩ := this
      rw [h1, Subtype.ext h2]
    · have := (P1 j).last
      rw [← Qm j, List.getLast?_map, Option.map_eq_some_iff] at this
      obtain ⟨w, h1, h2⟩ := this
      rw [h1, Subtype.ext h2]
    · have := (P1 j).nodup
      rw [← Qm j] at this
      exact List.Nodup.of_map _ this
    · exact P2 j j' v.1 ((Qi _ _).1 h) ((Qi _ _).1 h')
    · obtain ⟨j, hj⟩ := (P3 v.1).1 v.2
      exact ⟨j, (Qi _ _).2 hj⟩

end VT
