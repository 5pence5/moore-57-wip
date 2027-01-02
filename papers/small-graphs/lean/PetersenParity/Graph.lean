import Mathlib
/-! # Moore graphs, transports and their signs -/
set_option linter.unusedSectionVars false
namespace PetersenParity
open Equiv Equiv.Perm

/-- The Petersen graph: an outer five-cycle, an inner pentagram and five spokes. -/
def petersen : SimpleGraph (ZMod 5 × Bool) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
    (x.2 = false ∧ y.2 = false ∧ (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1)) ∨
    (x.2 = true ∧ y.2 = true ∧ (y.1 = x.1 + 2 ∨ x.1 = y.1 + 2))
  symm := ⟨by rintro ⟨a, b⟩ ⟨c, d⟩ h; revert a b c d; decide⟩
  loopless := ⟨by rintro ⟨a, b⟩ h; revert a b; decide⟩

instance : DecidableRel petersen.Adj := fun x y => by unfold petersen; infer_instance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Moore graph of diameter two and degree `k`, in the working form of the paper: `k`-regular,
adjacent vertices have no common neighbour, distinct nonadjacent vertices have exactly one. -/
structure Moore (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop where
  regular : G.IsRegularOfDegree k
  tri : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False
  ex : ∀ {p q}, p ≠ q → ¬ G.Adj p q → ∃ w, G.Adj w p ∧ G.Adj w q
  uniq : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w'

/-- Every six-cycle lies in a Petersen subgraph. -/
def SixCyclesInPetersen (G : SimpleGraph V) : Prop :=
  ∀ c : Fin 6 → V, Function.Injective c → (∀ i, G.Adj (c i) (c (i + 1))) →
    ∃ f : petersen →g G, Function.Injective f ∧ ∀ i, c i ∈ Set.range f

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

abbrev Nb (G : SimpleGraph V) (v : V) := {x // G.Adj v x}

/-- `p` and `q` are at distance two. -/
abbrev Far (G : SimpleGraph V) (p q : V) : Prop := p ≠ q ∧ ¬ G.Adj p q

theorem Far.symm {p q : V} (h : Far G p q) : Far G q p := ⟨h.1.symm, fun e => h.2 e.symm⟩

namespace Moore
variable (hG : Moore G k)
include hG

theorem far {p q w : V} (h : p ≠ q) (h1 : G.Adj w p) (h2 : G.Adj w q) : Far G p q :=
  ⟨h, fun e => hG.tri h1 e h2.symm⟩

open Classical in
/-- common neighbour -/
noncomputable def cn (p q : V) : V :=
  if h : Far G p q then (hG.ex h.1 h.2).choose else p

theorem cn_spec {p q : V} (h : Far G p q) : G.Adj (hG.cn p q) p ∧ G.Adj (hG.cn p q) q := by
  rw [cn, dite_eq_left h]; exact (hG.ex h.1 h.2).choose_spec

theorem cn_eq {p q w : V} (h : p ≠ q) (h1 : G.Adj w p) (h2 : G.Adj w q) : hG.cn p q = w :=
  have h' := hG.cn_spec (hG.far h h1 h2)
  hG.uniq h h'.1 h'.2 h1 h2

/-- the value of the transport to `q` -/
noncomputable def tr (q x : V) : V := if G.Adj x q then x else hG.cn x q

theorem tr_self {q x : V} (h : G.Adj x q) : hG.tr q x = x := ite_eq_left h

theorem tr_eq {q x y : V} (hxq : x ≠ q) (h1 : G.Adj y x) (h2 : G.Adj y q) : hG.tr q x = y := by
  rw [tr, ite_eq_right (hG.far hxq h1 h2).2, hG.cn_eq hxq h1 h2]

theorem tr_mem {p q x : V} (h : Far G p q) (hx : G.Adj p x) : G.Adj q (hG.tr q x) := by
  unfold tr; split_ifs with h'
  · exact h'.symm
  · exact (hG.cn_spec ⟨by rintro rfl; exact h.2 hx, h'⟩).2.symm

theorem tr_tr {p q x : V} (h : Far G p q) (hx : G.Adj p x) : hG.tr p (hG.tr q x) = x := by
  by_cases h' : G.Adj x q
  · rw [tr_self hG h', tr_self hG hx.symm]
  · have hxq : x ≠ q := by rintro rfl; exact h.2 hx
    have hc := hG.cn_spec ⟨hxq, h'⟩
    have : hG.tr q x = hG.cn x q := ite_eq_right h'
    rw [this]
    refine hG.tr_eq ?_ hc.1.symm hx.symm
    intro e; rw [e] at hc; exact h.2 hc.2

/-- the transport `β_{pq}` -/
noncomputable def β (p q : V) (h : Far G p q) : Nb G p ≃ Nb G q where
  toFun x := ⟨hG.tr q x, hG.tr_mem h x.2⟩
  invFun x := ⟨hG.tr p x, hG.tr_mem h.symm x.2⟩
  left_inv x := Subtype.ext (hG.tr_tr h x.2)
  right_inv x := Subtype.ext (hG.tr_tr h.symm x.2)

theorem β_symm {p q : V} (h : Far G p q) : (hG.β p q h).symm = hG.β q p h.symm := rfl

theorem exists_frame (v : V) : Nonempty (Fin k ≃ Nb G v) :=
  ⟨(Fintype.equivFinOfCardEq (by
    have := hG.regular v
    rw [← G.card_neighborSet_eq_degree v] at this
    exact this)).symm⟩

/-- an order of every neighbourhood, fixed once and for all -/
noncomputable def fr (v : V) : Fin k ≃ Nb G v := (hG.exists_frame v).some

/-- sign of a bijection between neighbourhoods -/
noncomputable def sg {p q : V} (f : Nb G p ≃ Nb G q) : ℤˣ :=
  sign (((hG.fr p).trans f).trans (hG.fr q).symm)

theorem sg_trans {p q r : V} (f : Nb G p ≃ Nb G q) (g : Nb G q ≃ Nb G r) :
    hG.sg (f.trans g) = hG.sg f * hG.sg g := by
  rw [sg, sg, sg, mul_comm, ← Perm.sign_mul]
  congr 1; ext1 x; simp

theorem sg_perm {p : V} (f : Perm (Nb G p)) : hG.sg f = sign f := sign_trans_trans_symm' f _
where
  sign_trans_trans_symm' {α β : Type _} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : Perm β) (e : α ≃ β) : sign ((e.trans f).trans e.symm) = sign f :=
    sign_trans_trans_symm f e

theorem sg_symm {p q : V} (f : Nb G p ≃ Nb G q) : hG.sg f.symm = hG.sg f := by
  have h := hG.sg_trans f f.symm
  rw [Equiv.self_trans_symm] at h
  have h1 : hG.sg (Equiv.refl (Nb G p)) = 1 := by
    have := hG.sg_perm (1 : Perm (Nb G p)); rwa [Perm.sign_one] at this
  rw [h1] at h
  rw [← Int.units_inv_eq_self (hG.sg f)]
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

/-- `s(p,q)`, the sign of the transport -/
noncomputable def s (p q : V) : ℤˣ := if h : Far G p q then hG.sg (hG.β p q h) else 1

theorem s_far {p q : V} (h : Far G p q) : hG.s p q = hG.sg (hG.β p q h) := dite_eq_left h

theorem s_symm (p q : V) : hG.s p q = hG.s q p := by
  by_cases h : Far G p q
  · rw [s_far hG h, s_far hG h.symm, ← β_symm, sg_symm]
  · rw [s, s, dite_eq_right h, dite_eq_right (fun h' => h h'.symm)]

/-- `g_w(p)`, over the neighbours `x ≠ p` of `w` -/
noncomputable def g (w p : V) : ℤˣ := ∏ x with G.Adj w x ∧ x ≠ p, hG.s p x

noncomputable def q (v : V) : ℤˣ := ∏ z with Far G v z, hG.s v z

end Moore

/-- The return map of every claw with centre `r` containing `a` is an involution: if it carries
`u` to `u'` (along `v` and `z`), then it carries `u'` (along `v'` and `z'`) back to `u`.
At degree 57 this says that the edge `ra` is saturated. -/
def InvolutiveAt (G : SimpleGraph V) (r a : V) : Prop :=
  ∀ b c u v z u' v' z', G.Adj r a → G.Adj r b → G.Adj r c → a ≠ b → a ≠ c → b ≠ c →
    G.Adj a u → G.Adj b v → G.Adj c z → G.Adj a u' → G.Adj b v' → G.Adj c z' →
    u ≠ r → G.Adj u v → G.Adj v z → G.Adj z u' → G.Adj u' v' → G.Adj v' z' → G.Adj z' u

/-- Every return map is an involution. -/
def Involutional (G : SimpleGraph V) : Prop := ∀ r a, InvolutiveAt G r a

/-- The conclusion of `petersen_six`, as a decidable property. -/
def SixEnd (c0 c1 c2 c3 c4 c5 : ZMod 5 × Bool) : Prop :=
  ∃ p, (petersen.Adj p c0 ∧ petersen.Adj p c3) ∧ ∃ q, (petersen.Adj q c1 ∧ petersen.Adj q c4) ∧
    ∃ r, (petersen.Adj r c2 ∧ petersen.Adj r c5) ∧
      ∃ w, petersen.Adj w p ∧ petersen.Adj w q ∧ petersen.Adj w r

instance (c0 c1 c2 c3 c4 c5) : Decidable (SixEnd c0 c1 c2 c3 c4 c5) := by
  unfold SixEnd; infer_instance

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
/-- In the Petersen graph the three common neighbours of opposite vertices of a six-cycle have
a common neighbour. -/
theorem petersen_six : ∀ c0 c1, petersen.Adj c0 c1 → ∀ c2, petersen.Adj c1 c2 → c2 ≠ c0 →
    ∀ c3, petersen.Adj c2 c3 → c3 ≠ c1 → ∀ c4, petersen.Adj c3 c4 → c4 ≠ c2 →
    ∀ c5, petersen.Adj c4 c5 → petersen.Adj c5 c0 → c5 ≠ c3 → SixEnd c0 c1 c2 c3 c4 c5 := by
  decide +kernel

theorem petersen_diam : ∀ x y, x ≠ y → ¬ petersen.Adj x y →
    ∃ w, petersen.Adj w x ∧ petersen.Adj w y := by decide +kernel

/-- A Petersen subgraph of a Moore graph is induced. -/
theorem Moore.petersen_induced (hG : Moore G k) (f : petersen →g G)
    {x y} (h : G.Adj (f x) (f y)) : petersen.Adj x y := by
  by_contra h'
  obtain ⟨w, h1, h2⟩ := petersen_diam x y (by rintro rfl; exact G.irrefl h) h'
  exact hG.tri (f.map_adj h1) h (f.map_adj h2).symm

/-- Proposition 2.4, (2) ⇒ (1): if every six-cycle lies in a Petersen subgraph, then every return
map is an involution. -/
theorem SixCyclesInPetersen.involutional (hG : Moore G k) (h : SixCyclesInPetersen G) :
    Involutional G := by
  intro r a b c u v z u' v' z' ra rb rc ab ac bc au bv cz au' bv' cz' ur uv vz zu' u'v' v'z'
  have hc : Function.Injective ![r, b, v', u', z, c] := by
    have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
    have S := @SimpleGraph.Adj.symm _ G
    have I := @SimpleGraph.irrefl _ G
    have h1 : r ≠ b ∧ r ≠ v' ∧ r ≠ u' ∧ r ≠ z ∧ r ≠ c ∧ b ≠ v' ∧ b ≠ u' ∧ b ≠ z ∧ b ≠ c ∧
        v' ≠ u' ∧ v' ≠ z ∧ v' ≠ c ∧ u' ≠ z ∧ u' ≠ c ∧ z ≠ c := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intro e <;> subst e <;> grind
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h1
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hadj : ∀ i, G.Adj ((![r, b, v', u', z, c] : Fin 6 → V) i)
      ((![r, b, v', u', z, c] : Fin 6 → V) (i + 1)) := by
    intro i
    fin_cases i
    · exact rb
    · exact bv'
    · exact u'v'.symm
    · exact zu'.symm
    · exact cz.symm
    · exact rc.symm
  obtain ⟨f, _, hf⟩ := h _ hc hadj
  choose d hd using hf
  have hdn : ∀ i j, i ≠ j → d i ≠ d j := fun i j hij e => hij (hc (by rw [← hd, ← hd, e]))
  have hda : ∀ i, petersen.Adj (d i) (d (i + 1)) := fun i =>
    hG.petersen_induced f (by rw [hd, hd]; exact hadj i)
  obtain ⟨p, ⟨p0, p3⟩, q, ⟨q1, q4⟩, t, ⟨t2, t5⟩, w, wp, wq, wt⟩ :=
    petersen_six (d 0) (d 1) (hda 0) (d 2) (hda 1) (hdn _ _ (by decide)) (d 3) (hda 2)
      (hdn _ _ (by decide)) (d 4) (hda 3) (hdn _ _ (by decide)) (d 5) (hda 4) (hda 5)
      (hdn _ _ (by decide))
  have p0 := f.map_adj p0
  have p3 := f.map_adj p3
  have q1 := f.map_adj q1
  have q4 := f.map_adj q4
  have t2 := f.map_adj t2
  have t5 := f.map_adj t5
  have wp := f.map_adj wp
  have wq := f.map_adj wq
  have wt := f.map_adj wt
  rw [hd] at p0 p3 q1 q4 t2 t5
  have e1 : f p = a := hG.uniq (hc.ne (show (0 : Fin 6) ≠ 3 by decide)) p0 p3 ra.symm au'
  have e2 : f q = v := hG.uniq (hc.ne (show (1 : Fin 6) ≠ 4 by decide)) q1 q4 bv.symm vz
  have e3 : f t = z' := hG.uniq (hc.ne (show (2 : Fin 6) ≠ 5 by decide)) t2 t5 v'z'.symm cz'.symm
  rw [e1] at wp; rw [e2] at wq; rw [e3] at wt
  have hav : a ≠ v := by rintro rfl; exact hG.tri ra bv.symm rb.symm
  have : f w = u := hG.uniq hav wp wq au.symm uv
  rw [← this]; exact wt.symm

end PetersenParity
