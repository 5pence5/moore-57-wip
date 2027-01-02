import MooreWindows.ShortSlots

/-!
# Recovering a branch order from retained matching edges

Three subsets of a branch of 56 leaves, each of size at least 38,
have a common leaf. An incoming and outgoing matching from one order
already use both neighbours of that leaf in the cycle. Any other order
represented this often must therefore go forwards or backwards on the
same branch cycle. With an origin fixed these two possibilities give
the original list or its reversal.
-/
namespace MooreWindows.Short.Route
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}
  {R Q : Route G r univ} {C D : Cycle G}

def Rich (R : Route G r univ) (C : Cycle G) : Prop :=
  ∀ i, 38 ≤ #(R.present [C] i)

private theorem overlap {A B E : Finset (Fin 56)}
    (ha : 38 ≤ #A) (hb : 38 ≤ #B) (he : 38 ≤ #E) :
    ∃ x ∈ A, x ∈ B ∧ x ∈ E := by
  have h := card_union_add_card_inter A B
  have k := card_union_add_card_inter (A ∩ B) E
  have b : #(A ∪ B) ≤ 56 := (card_le_univ _).trans (Fintype.card_fin _).le
  have e : #(A ∩ B ∪ E) ≤ 56 := (card_le_univ _).trans (Fintype.card_fin _).le
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(A ∩ B ∩ E) by omega)
  obtain ⟨hab,hE⟩ := mem_inter.mp hx
  exact ⟨x,(mem_inter.mp hab).1,(mem_inter.mp hab).2,hE⟩

private theorem two {x y z w : V} (hy : C.uses x y) (hz : C.uses x z)
    (hw : C.uses x w) (hne : y ≠ z) : w = y ∨ w = z := by
  rcases hy with ⟨_,hy⟩|⟨a,hy⟩ <;> rcases hz with ⟨_,hz⟩|⟨b,hz⟩
  · exact (hne (hy.symm.trans hz)).elim
  · rcases hw with ⟨_,hw⟩|⟨c,hw⟩
    · exact .inl (hw.symm.trans hy)
    · exact .inr (C.inj c b (hw.trans hz.symm))
  · rcases hw with ⟨_,hw⟩|⟨c,hw⟩
    · exact .inr (hw.symm.trans hz)
    · exact .inl (C.inj c a (hw.trans hy.symm))
  · exact (hne (C.inj a b (hy.trans hz.symm))).elim

private theorem retained {i : Branch} {a : Fin 56} (h : a ∈ R.present [C] i) :
    C.uses (G.leaf r (i,a)) (G.leaf r (R.advance (i,a))) := by
  obtain ⟨D,hd,e⟩ := R.mem_present.mp h
  rwa [List.mem_singleton.mp hd] at e

private theorem localOrder (hc : R.Rich C) (hd : Q.Rich D)
    (eq : ∀ x y, C.uses x y ↔ D.uses x y) (i : Branch) :
    Q.σ (R.σ i) = i ∨ Q.σ (R.σ i) = R.σ (R.σ i) := by
  let g := fun b : Fin 56 => (R.advance (i,b)).2
  have ginj : Function.Injective g := by
    intro a b e
    have he : R.advance (i,a) = R.advance (i,b) :=
      Prod.ext ((R.fst (i,a)).trans (R.fst (i,b)).symm) e
    exact congrArg Prod.snd (R.advance_inj (mem_univ _) (mem_univ _) he)
  have h : 38 ≤ #((R.present [C] i).image g) := by
    rw [card_image_of_injective _ ginj]; exact hc i
  obtain ⟨x,hx,ha,hb⟩ := overlap h (hc (R.σ i)) (hd (R.σ i))
  obtain ⟨b,hb',hbx⟩ := mem_image.mp hx
  have he : R.advance (i,b) = (R.σ i,x) := Prod.ext (R.fst _) hbx
  have hin := retained hb'
  rw [he] at hin
  have hne : G.leaf r (i,b) ≠ G.leaf r (R.advance (R.σ i,x)) := by
    intro u
    exact R.apart (mem_univ i) ((congrArg Prod.fst (G.leaf_injective r u)).trans (R.fst _))
  rcases two (Cycle.flip hin) (retained ha) ((eq _ _).mpr (retained hb)) hne with u|u
  · exact .inl ((Q.fst (R.σ i,x)).symm.trans (congrArg Prod.fst (G.leaf_injective r u)))
  · exact .inr ((Q.fst (R.σ i,x)).symm.trans
      ((congrArg Prod.fst (G.leaf_injective r u)).trans (R.fst _)))


private theorem snoc {f : Branch → Branch} {b i z : Branch} {l : List Branch}
    (h : Runs f b i l) (hb : f b = z) : Runs f z i (l ++ [b]) := by
  induction l generalizing i with
  | nil => exact ⟨h,hb⟩
  | cons j l ih =>
    rw [Runs] at h
    exact ⟨h.1,ih h.2⟩

private theorem backwards {f g : Branch → Branch} {b i : Branch} {l : List Branch}
    (h : Runs f b i l) (inv : ∀ j, g (f j) = j) : Runs g i b l.reverse := by
  induction l generalizing i with
  | nil => exact (congrArg g (show f i = b from h)).symm.trans (inv i)
  | cons j l ih =>
    rw [Runs] at h
    rw [List.reverse_cons]
    exact snoc (ih h.2) ((congrArg g h.1).symm.trans (inv i))

private theorem determined {f : Branch → Branch} {b i : Branch} {l m : List Branch}
    (h : Runs f b i l) (k : Runs f b i m) (len : l.length = m.length) : l = m := by
  induction l generalizing i m with
  | nil => simpa using len.symm
  | cons j l ih =>
    cases m with
    | nil => simp at len
    | cons t m =>
      rw [Runs] at h k
      have e := h.1.symm.trans k.1
      subst t
      exact congrArg (List.cons j) (ih h.2 k.2 (Nat.succ.inj len))

private theorem length56 (R : Route G r univ) : R.l.length = 56 := by
  have h := List.toFinset_card_of_nodup R.order
  rw [R.full,card_univ,Fintype.card_fin,List.length_cons] at h
  omega

/-- The undirected edge set of a rich cycle determines a full route
up to reversing the list after its specified initial branch. -/
theorem recover (hc : R.Rich C) (hd : Q.Rich D)
    (eq : ∀ x y, C.uses x y ↔ D.uses x y) (start : R.i = Q.i) :
    R.l = Q.l ∨ R.l = Q.l.reverse := by
  have localEq := localOrder hc hd eq
  have len := (length56 R).trans (length56 Q).symm
  have run := Q.run
  rw [← start] at run
  by_cases h : ∃ i, Q.σ i = R.σ i
  · obtain ⟨i,hi⟩ := h
    have all : ∀ j ∈ univ, Q.σ j = R.σ j := by
      apply R.orbit (fun j => Q.σ j = R.σ j) ⟨i,mem_univ _,hi⟩
      intro j _ he
      apply (localEq j).resolve_left
      intro back
      rw [← he] at back
      exact Q.apart (mem_univ j) back.symm
    exact .inl (determined (R.run.congr (fun j _ => (all j (mem_univ _)).symm)) run len)
  · have inv (i) : Q.σ (R.σ i) = i :=
      (localEq i).resolve_right (fun he => h ⟨_,he⟩)
    have rev : R.l.reverse = Q.l := determined (backwards R.run inv) run
      (by rw [List.length_reverse,len])
    exact .inr (by rw [← rev,List.reverse_reverse])

end MooreWindows.Short.Route
