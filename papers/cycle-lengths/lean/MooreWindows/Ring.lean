import MooreWindows.LaneCycle
import MooreWindows.ShortLaps

/-!
# Every cyclic order of the 57 branches gives a Hamilton cycle

Fix a root and any cyclic order of its 57 neighbours. The matchings between
consecutive branches form at most 56 cycles, so the lane theorem applies.
The edges between leaves that are used all belong to these matchings, and one
of them can be prescribed to be avoided.
-/
namespace MooreWindows.Short
open Finset Laps
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V) (r : V)

namespace Ring

/-- The branch after j in the cyclic order e. -/
def after (e : Equiv.Perm Branch) (j : Branch) : Branch := e (e.symm j + 1)

theorem after_e (e : Equiv.Perm Branch) (p : Branch) : after e (e p) = e (p+1) := by simp [after]

theorem after_inj (e : Equiv.Perm Branch) : Function.Injective (after e) := by
  intro i j h
  exact e.symm.injective (add_right_cancel (e.injective h))

theorem after_ne (e : Equiv.Perm Branch) (j : Branch) : j ≠ after e j := by
  obtain ⟨p,rfl⟩ := e.surjective j
  rw [after_e]
  intro h
  exact absurd (e.injective h) (by clear h; revert p; decide)

theorem after_two (e : Equiv.Perm Branch) (j : Branch) : j ≠ after e (after e j) := by
  obtain ⟨p,rfl⟩ := e.surjective j
  rw [after_e,after_e]
  intro h
  exact absurd (e.injective h) (by clear h; revert p; decide)

/-- Turn the order so that position s comes first. -/
def turn (e : Equiv.Perm Branch) (s : Fin 57) : Equiv.Perm Branch := (Equiv.addRight s).trans e

theorem turn_apply (e : Equiv.Perm Branch) (s p : Fin 57) : turn e s p = e (p+s) := rfl

theorem after_turn (e : Equiv.Perm Branch) (s : Fin 57) : after (turn e s) = after e := by
  funext j
  obtain ⟨p,rfl⟩ := (turn e s).surjective j
  rw [after_e,turn_apply,turn_apply,after_e,add_right_comm]

/-- The leaf following x along the consecutive matchings. -/
def adv (e : Equiv.Perm Branch) (x : Label) : Label := move (G.fibres r) x (after e x.1)

variable (e : Equiv.Perm Branch)

theorem adv_fst (x : Label) : (adv G r e x).1 = after e x.1 := branch _ _ _

theorem adv_adj (x : Label) : G.leaf r (adv G r e x) ∈ G.N (G.leaf r x) :=
  step (G.fibres r) (after_ne e x.1)

theorem adv_inj : Function.Injective (adv G r e) := by
  intro x y h
  have hb : x.1 = y.1 := after_inj e (by rw [← adv_fst G r,← adv_fst G r,h])
  have hx := matchAt (G.fibres r) ((G.fibres r).symm (adv_adj G r e x))
  have hy := matchAt (G.fibres r) ((G.fibres r).symm (adv_adj G r e y))
  rw [← hx,← hy,h,hb]

def f (v : V) : V := G.leaf r (adv G r e (Function.invFun (G.leaf r) v))

theorem f_leaf (x : Label) : f G r e (G.leaf r x) = G.leaf r (adv G r e x) := by
  unfold f
  rw [Function.leftInverse_invFun (G.leaf_injective r) x]

@[irreducible] def leaves : Finset V := univ.filter fun v => v ≠ r ∧ v ∉ G.N r

theorem mem_leaves {v : V} : v ∈ leaves G r ↔ ∃ x, G.leaf r x = v := by
  rw [leaves,mem_filter,G.leaf_image r]; simp only [mem_univ,true_and]

theorem system : ∃ L, System G (leaves G r) (f G r e) L := by
  apply decompose
  · intro t ht
    obtain ⟨a,rfl⟩ := (mem_leaves G r).mp ht
    rw [f_leaf]; exact (mem_leaves G r).mpr ⟨_,rfl⟩
  · intro t ht
    obtain ⟨a,rfl⟩ := (mem_leaves G r).mp ht
    rw [f_leaf]; exact adv_adj G r e a
  · intro u hu v hv he
    obtain ⟨a,rfl⟩ := (mem_leaves G r).mp hu
    obtain ⟨b,rfl⟩ := (mem_leaves G r).mp hv
    rw [f_leaf,f_leaf] at he
    rw [adv_inj G r e (G.leaf_injective r he)]
  · intro t ht he
    obtain ⟨a,rfl⟩ := (mem_leaves G r).mp ht
    rw [f_leaf,f_leaf] at he
    have h := congrArg Prod.fst (G.leaf_injective r he)
    rw [adv_fst,adv_fst] at h
    exact after_two e a.1 h

/-- Position i, read modulo 57. -/
def pos (i : ℕ) : Fin 57 := ⟨i % 57,Nat.mod_lt _ (by omega)⟩

theorem pos_succ (i : ℕ) : pos (i+1) = pos i + 1 := by
  apply Fin.ext
  rw [Fin.val_add]
  change (i+1) % 57 = (i % 57 + 1) % 57
  omega

theorem pos_val (p : Fin 57) : pos p.val = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)

theorem pos_inj {i j : ℕ} (hi : i < 57) (hj : j < 57) (h : pos i = pos j) : i = j := by
  have := congrArg Fin.val h
  change i % 57 = j % 57 at this
  omega

theorem cyclic {P : Fin 57 → Prop} (h : ∃ p, P p) (hs : ∀ p, P p → P (p+1)) : ∀ p, P p := by
  obtain ⟨p,hp⟩ := h
  have all (k : ℕ) : P (p + pos k) := by
    induction k with
    | zero => rw [show pos 0 = 0 from rfl,add_zero]; exact hp
    | succ k ih => rw [pos_succ,← add_assoc]; exact hs _ ih
  intro q
  have := all (q - p).val
  rwa [pos_val,add_sub_cancel] at this

variable {G r e} {L : List (Cycle G)} {C : Cycle G}

theorem isLeaf (sys : System G (leaves G r) (f G r e) L) (hc : C ∈ L) {v : V} (hv : v ∈ C.S) :
    ∃ x, G.leaf r x = v :=
  (mem_leaves G r).mp (sys.support ▸ in_cover.mpr ⟨C,hc,hv⟩)

/-- Every cycle visits every branch. -/
theorem visits (sys : System G (leaves G r) (f G r e) L) (hc : C ∈ L) (p : Fin 57) :
    (level G r (e p) C.S).Nonempty := by
  refine cyclic (P := fun p => (level G r (e p) C.S).Nonempty) ?_ ?_ p
  · obtain ⟨t,ht⟩ := card_pos.mp (show 0 < #C.S by have := C.length; omega)
    obtain ⟨⟨i,b⟩,rfl⟩ := isLeaf sys hc ht
    exact ⟨e.symm i,b,at_level.mpr (by rwa [e.apply_symm_apply])⟩
  · rintro p ⟨b,hb⟩
    have h := C.closed _ (at_level.mp hb)
    rw [sys.edges C hc _ (at_level.mp hb),f_leaf] at h
    have hi : (adv G r e (e p,b)).1 = e (p+1) := by rw [adv_fst,after_e]
    exact ⟨(adv G r e (e p,b)).2,at_level.mpr (by rwa [← hi,Prod.mk.eta])⟩

theorem length_le (sys : System G (leaves G r) (f G r e) L) : L.length ≤ 56 := by
  have h := sum_level (G := G) (L := L) r (e 0) sys.sep
  have one : (L.map fun _ => 1).sum ≤ (L.map fun C => #(level G r (e 0) C.S)).sum :=
    List.sum_le_sum (fun C hC => card_pos.mpr (visits sys hC 0))
  have top : #(level G r (e 0) (cover L)) ≤ 56 :=
    (card_le_univ _).trans (Fintype.card_fin _).le
  simp at one
  omega

/-- Layer i of the lane. -/
@[irreducible] def layer (G : Moore V) (r : V) (e : Equiv.Perm Branch) (i : ℕ) : Finset V :=
  univ.image fun a : Fin 56 => G.leaf r (e (pos i),a)

theorem mem_layer {i : ℕ} {v : V} : v ∈ layer G r e i ↔ ∃ a, G.leaf r (e (pos i),a) = v := by
  rw [layer,mem_image]; simp only [mem_univ,true_and]

variable (e)

theorem lane {Q : V → V → Prop} {u₀ : V} (symm : ∀ u v, Q u v → Q v u)
    (root : ∀ i, Q r (G.centre r i))
    (use : ∀ x : Label, (x.1 = e 56 → G.leaf r x ≠ u₀) → Q (G.centre r x.1) (G.leaf r x)) :
    Lane G Q r 57 (fun i => G.centre r (e (pos i))) (layer G r e) (f G r e) u₀ where
  symm := symm
  root i _ := G.centre_mem r _
  useRoot i _ := root _
  inj i hi j hj h := pos_inj hi hj (e.injective (G.centre_injective r h))
  adj i _ x hx := by
    obtain ⟨a,rfl⟩ := mem_layer.mp hx
    exact (G.leaf_mem r _).2
  use i hi x hx h := by
    obtain ⟨a,rfl⟩ := mem_layer.mp hx
    refine use (e (pos i),a) fun he => h ?_
    have := pos_inj hi (show 56 < 57 by omega) (by exact e.injective he)
    omega
  big i _ := by
    rw [layer,card_image_of_injective _
      (fun a b h => congrArg Prod.snd (G.leaf_injective r h)),card_univ,Fintype.card_fin]
    omega
  map i _ x hx := by
    obtain ⟨a,rfl⟩ := mem_layer.mp hx
    rw [f_leaf,mem_layer]
    have hi : (adv G r e (e (pos i),a)).1 = e (pos (i+1)) := by
      rw [adv_fst,after_e,pos_succ]
    exact ⟨(adv G r e (e (pos i),a)).2,by rw [← hi]⟩
  finj i _ x hx y hy h := by
    obtain ⟨a,rfl⟩ := mem_layer.mp hx
    obtain ⟨b,rfl⟩ := mem_layer.mp hy
    rw [f_leaf,f_leaf] at h
    rw [adv_inj G r e (G.leaf_injective r h)]
  dis i hi j hj x hx hy := by
    obtain ⟨a,rfl⟩ := mem_layer.mp hx
    obtain ⟨b,h⟩ := mem_layer.mp hy
    exact (pos_inj hj hi (e.injective (congrArg Prod.fst (G.leaf_injective r h)))).symm
  noRoot i _ h := by
    obtain ⟨a,h⟩ := mem_layer.mp h
    exact (G.leaf_mem r _).1 h
  noCentre i _ j _ h := by
    obtain ⟨a,h⟩ := mem_layer.mp h
    exact G.leaf_not_centre r _ (h ▸ G.centre_mem r _)

/-- The Hamilton cycle of a cyclic order. Either one prescribed matching edge
at the first branch is avoided, or the last centre avoids one prescribed leaf. -/
theorem hamilton {Q : V → V → Prop} {u₀ : V} (symm : ∀ u v, Q u v → Q v u)
    (root : ∀ i, Q r (G.centre r i))
    (use : ∀ x : Label, (x.1 = e 56 → G.leaf r x ≠ u₀) → Q (G.centre r x.1) (G.leaf r x))
    (x₁ : Label) (h₁ : x₁.1 = e 0)
    (edge : (u₀ = r ∧ ∀ x, x ≠ x₁ → Q (G.leaf r x) (G.leaf r (adv G r e x))) ∨
      ∀ x, Q (G.leaf r x) (G.leaf r (adv G r e x))) :
    ∃ D : Cycle G, D.S = univ ∧ ∀ u v, D.uses u v → Q u v := by
  classical
  have W := lane e symm root use
  obtain ⟨L,sys⟩ := system G r e
  have inCover (x : Label) : ∃ C ∈ L, G.leaf r x ∈ C.S :=
    in_cover.mp (sys.support ▸ (mem_leaves G r).mpr ⟨x,rfl⟩)
  -- the first cycle and the possibly forbidden edge in it
  obtain ⟨C,hC,y,hy1,hyC,hu,hedge⟩ : ∃ C ∈ L, ∃ y : Label, y.1 = e 0 ∧ G.leaf r y ∈ C.S ∧
      (∀ D ∈ L, u₀ ∈ D.S → u₀ ∈ C.S) ∧
      ∀ x, x ≠ y → Q (G.leaf r x) (G.leaf r (adv G r e x)) := by
    rcases edge with ⟨rfl,h⟩|h
    · obtain ⟨C,hC,hx⟩ := inCover x₁
      refine ⟨C,hC,x₁,h₁,hx,?_,h⟩
      intro D hD hr
      obtain ⟨x,hx⟩ := isLeaf sys hD hr
      exact ((G.leaf_mem u₀ x).1 hx).elim
    · by_cases hm : ∃ D ∈ L, u₀ ∈ D.S
      · obtain ⟨C,hC,hx⟩ := hm
        obtain ⟨a,ha⟩ := visits sys hC 0
        exact ⟨C,hC,(e 0,a),rfl,at_level.mp ha,fun _ _ _ => hx,fun x _ => h x⟩
      · obtain ⟨C,hC,hx⟩ := inCover x₁
        exact ⟨C,hC,x₁,h₁,hx,fun D hD h => (hm ⟨D,hD,h⟩).elim,fun x _ => h x⟩
  have perm := List.perm_cons_erase hC
  have mem (D : Cycle G) : D ∈ C::L.erase C ↔ D ∈ L := perm.symm.mem_iff
  have sep : (C::L.erase C).Pairwise (fun C D => Disjoint C.S D.S) :=
    (perm.pairwise_iff (fun h => h.symm)).mp sys.sep
  have len := perm.length_eq
  have le := length_le sys
  rw [List.length_cons] at len
  have next (D : Cycle G) (hD : D ∈ L) (x : V) (hx : x ∈ D.S) := sys.edges D hD x hx
  have good (D : Cycle G) (hD : D ∈ L) (u v : V) (h : D.uses u v)
      (hn : ¬ P2 (G.leaf r y) (f G r e (G.leaf r y)) u v) : Q u v := by
    have go (u v : V) (h1 : u ∈ D.S) (h2 : D.next u = v)
        (hn : ¬ (u = G.leaf r y ∧ v = f G r e (G.leaf r y))) : Q u v := by
      obtain ⟨x,rfl⟩ := isLeaf sys hD h1
      rw [next D hD _ h1] at h2
      subst h2
      rw [f_leaf]
      exact hedge x (fun e => hn (by rw [e]; exact ⟨rfl,rfl⟩))
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact go u v h1 h2 (fun h => hn (.inl h))
    · exact symm _ _ (go v u h1 h2 (fun h => hn (.inr h.symm)))
  have yl : G.leaf r y ∈ layer G r e 0 :=
    mem_layer.mpr ⟨y.2,by rw [show e (pos 0) = y.1 from hy1.symm]⟩
  have disC (D : Cycle G) (hD : D ∈ L.erase C) : Disjoint C.S D.S :=
    (List.pairwise_cons.mp sep).1 D hD
  obtain ⟨D,hD,mD⟩ := W.cycle (by omega) (C := C) (T := L.erase C) (by omega) sep
    (by
      intro D hD
      rw [mem] at hD
      refine ⟨fun i _ _ x _ h => .inl ⟨h,next D hD x h⟩,?_,?_,?_⟩
      · intro i _ _
        obtain ⟨a,ha⟩ := visits sys hD (pos i)
        exact ⟨_,mem_layer.mpr ⟨a,rfl⟩,at_level.mp ha⟩
      · intro h
        obtain ⟨x,hx⟩ := isLeaf sys hD h
        exact (G.leaf_mem r x).1 hx
      · intro i _ _ h
        obtain ⟨x,hx⟩ := isLeaf sys hD h
        exact G.leaf_not_centre r x (hx ▸ G.centre_mem r _))
    (fun D hD i _ x _ h => next D ((mem D).mp hD) x h)
    (by
      intro i _ x hx
      obtain ⟨a,rfl⟩ := mem_layer.mp hx
      obtain ⟨D,hD,h⟩ := inCover (e (pos i),a)
      exact ⟨D,(mem D).mpr hD,h⟩)
    yl hyC (good C hC)
    (by
      intro D hD u v h
      refine good D (List.mem_of_mem_erase hD) u v h ?_
      have hu := D.uses_mem h
      rintro (⟨h1,_⟩|⟨_,h1⟩)
      · exact disjoint_left.mp (disC D hD) hyC (h1 ▸ hu.1)
      · exact disjoint_left.mp (disC D hD) hyC (h1 ▸ hu.2))
    (fun D hD h => disjoint_left.mp (disC D hD) (hu D (List.mem_of_mem_erase hD) h) h)
  refine ⟨D,eq_univ_of_forall fun v => (mD v).mpr ?_,hD⟩
  by_cases h1 : v = r
  · exact .inl h1
  by_cases h2 : v ∈ G.N r
  · obtain ⟨i,rfl⟩ := G.centre_image r h2
    exact .inr (.inl ⟨(e.symm i).val,(e.symm i).isLt,by rw [pos_val,e.apply_symm_apply]⟩)
  · obtain ⟨x,rfl⟩ := (G.leaf_image r).mpr ⟨h1,h2⟩
    obtain ⟨E,hE,h⟩ := inCover x
    exact .inr (.inr ⟨E,(mem E).mpr hE,h⟩)

end Ring
end
end MooreWindows.Short
