import MooreWindows.ShortArc
import Mathlib.GroupTheory.Perm.List

/-!
# Cycles as lists

Cut a cycle at an edge to get a list of its vertices, and close a list
up to get a cycle. Both directions record exactly which edges are used.
-/
namespace MooreWindows.Short
open Finset

/-- Consecutive entries of a list, in order. -/
def St {V : Type} : List V → V → V → Prop
  | a::b::l, x, y => (x = a ∧ y = b) ∨ St (b::l) x y
  | _, _, _ => False

/-- Consecutive entries in either order. -/
def Ed {V : Type} (l : List V) (x y : V) : Prop := St l x y ∨ St l y x

section lists
variable {V : Type} {A B l : List V} {x y a b : V}

theorem Ed.symm (h : Ed l x y) : Ed l y x := Or.symm h

@[simp] theorem St_nil : St ([] : List V) x y ↔ False := Iff.rfl
@[simp] theorem St_one : St [a] x y ↔ False := Iff.rfl
@[simp] theorem St_two : St (a::b::l) x y ↔ (x = a ∧ y = b) ∨ St (b::l) x y := Iff.rfl

theorem St_cons : St (a::l) x y ↔ (x = a ∧ l.head? = some y) ∨ St l x y := by
  cases l with
  | nil => simp
  | cons b l => simp [eq_comm]

theorem St_append : St (A ++ B) x y ↔
    St A x y ∨ St B x y ∨ (A.getLast? = some x ∧ B.head? = some y) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.cons_append,St_cons,St_cons,ih]
    cases A with
    | nil => simp [eq_comm]; tauto
    | cons b A => simp [List.getLast?_cons_cons]; tauto

theorem St_reverse : St l.reverse x y ↔ St l y x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons,St_append,ih,St_cons (a := a) (l := l)]
    simp only [St_one,false_or,List.getLast?_reverse,List.head?_cons,Option.some.injEq]
    rw [or_comm,and_comm,eq_comm (a := a)]

theorem Ed_reverse : Ed l.reverse x y ↔ Ed l x y := by
  rw [Ed,Ed,St_reverse,St_reverse]; exact or_comm

theorem Ed_append : Ed (A ++ B) x y ↔ Ed A x y ∨ Ed B x y ∨
    (A.getLast? = some x ∧ B.head? = some y) ∨ (A.getLast? = some y ∧ B.head? = some x) := by
  rw [Ed,Ed,Ed,St_append,St_append]; tauto

theorem Ed_cons : Ed (a::l) x y ↔ Ed l x y ∨
    (x = a ∧ l.head? = some y) ∨ (y = a ∧ l.head? = some x) := by
  rw [Ed,Ed,St_cons,St_cons]; tauto

@[simp] theorem Ed_nil : Ed ([] : List V) x y ↔ False := by simp [Ed]
@[simp] theorem Ed_one : Ed [a] x y ↔ False := by simp [Ed]

theorem St_mem (h : St l x y) : x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => exact h.elim
  | cons a l ih =>
    rcases St_cons.mp h with ⟨rfl,h'⟩|h
    · exact ⟨by simp,List.mem_cons_of_mem _ (List.mem_of_mem_head? (Option.mem_def.mpr h'))⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

theorem Ed_mem (h : Ed l x y) : x ∈ l ∧ y ∈ l :=
  h.elim St_mem (fun h => (St_mem h).symm)

theorem St_index : St l x y ↔ ∃ i, ∃ h : i+1 < l.length, l[i] = x ∧ l[i+1] = y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [St_cons,ih]
    constructor
    · rintro (⟨rfl,h⟩|⟨i,h,hx,hy⟩)
      · cases l with
        | nil => simp at h
        | cons b l => exact ⟨0,by simp,rfl,by simpa using h⟩
      · exact ⟨i+1,by simpa using h,by simpa using hx,by simpa using hy⟩
    · rintro ⟨i,h,hx,hy⟩
      cases i with
      | zero =>
        left
        refine ⟨by simpa using hx.symm,?_⟩
        cases l with
        | nil => simp at h
        | cons b l => simpa using hy
      | succ i => exact .inr ⟨i,by simpa using h,by simpa using hx,by simpa using hy⟩

/-- An entry other than the last one is followed by another. -/
theorem St_exists (hx : x ∈ l) (hl : l.getLast? ≠ some x) : ∃ y, St l x y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    cases l with
    | nil => simp_all
    | cons b l =>
      by_cases h : x = a
      · exact ⟨b,.inl ⟨h,rfl⟩⟩
      · obtain ⟨y,hy⟩ := ih ((List.mem_cons.mp hx).resolve_left h)
          (by rwa [List.getLast?_cons_cons] at hl)
        exact ⟨y,.inr hy⟩

/-- Split a list at two consecutive entries. -/
theorem St_split (h : St l x y) : ∃ A B, l = A ++ x::y::B := by
  induction l with
  | nil => exact h.elim
  | cons a l ih =>
    rcases St_cons.mp h with ⟨rfl,h⟩|h
    · cases l with
      | nil => simp at h
      | cons b l => exact ⟨[],l,by simp_all⟩
    · obtain ⟨A,B,rfl⟩ := ih h
      exact ⟨a::A,B,rfl⟩

end lists

variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

/-- Close a list of distinct vertices, each adjacent to the next one,
whose ends are adjacent. -/
theorem Cycle.ofList (l : List V) (a b : V) (hn : l.Nodup) (h3 : 3 ≤ l.length)
    (ha : l.head? = some a) (hb : l.getLast? = some b)
    (hs : ∀ x y, St l x y → y ∈ G.N x) (hc : a ∈ G.N b) :
    ∃ C : Cycle G, C.S = l.toFinset ∧ ∀ x y, C.uses x y ↔
      Ed l x y ∨ (x = b ∧ y = a) ∨ (x = a ∧ y = b) := by
  have n0 : 0 < l.length := by omega
  have h0 : l[0] = a := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem n0] at ha; exact Option.some.inj ha
  have hl : l[l.length-1]'(by omega) = b := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at hb
    exact Option.some.inj hb
  obtain ⟨f,inner,wrap⟩ : ∃ f : V → V,
      (∀ (i : ℕ) (h : i+1 < l.length), f l[i] = l[i+1]) ∧ f b = a := by
    refine ⟨l.formPerm,fun i h => ?_,?_⟩
    · rw [List.formPerm_apply_getElem _ hn]; simp [Nat.mod_eq_of_lt h]
    · rw [← hl,List.formPerm_apply_getElem _ hn]
      simp [show l.length-1+1 = l.length by omega,h0]
  have dir (x y : V) : (x ∈ l ∧ f x = y) ↔ St l x y ∨ (x = b ∧ y = a) := by
    constructor
    · rintro ⟨hx,rfl⟩
      obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases h' : i+1 < l.length
      · rw [inner i h']; exact .inl (St_index.mpr ⟨i,h',rfl,rfl⟩)
      · right
        have : i = l.length-1 := by omega
        subst this
        exact ⟨hl,by rw [hl,wrap]⟩
    · rintro (h|⟨rfl,rfl⟩)
      · obtain ⟨i,hi,rfl,rfl⟩ := St_index.mp h
        exact ⟨List.getElem_mem _,inner i (by assumption)⟩
      · exact ⟨List.mem_of_mem_getLast? hb,wrap⟩
  have closed : ∀ x ∈ l.toFinset, f x ∈ l.toFinset := fun x hx => by
    rw [List.mem_toFinset] at *
    rcases (dir x _).mp ⟨hx,rfl⟩ with h|⟨_,h⟩
    · exact (St_mem h).2
    · rw [h]; exact List.mem_of_mem_head? ha
  have edge : ∀ x ∈ l.toFinset, f x ∈ G.N x := fun x hx => by
    rw [List.mem_toFinset] at hx
    rcases (dir x _).mp ⟨hx,rfl⟩ with h|⟨h,h'⟩
    · exact hs _ _ h
    · rw [h',h]; exact hc
  have orbit : ∀ P : V → Prop, (∃ x ∈ l.toFinset, P x) →
      (∀ x ∈ l.toFinset, P x → P (f x)) → ∀ x ∈ l.toFinset, P x := by
    rintro P ⟨x,hx,px⟩ step y hy
    rw [List.mem_toFinset] at hx hy
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
    have up (k : ℕ) (hk : k < l.length) (pk : P l[k]) :
        ∀ m (hm : k+m < l.length), P l[k+m] := by
      intro m
      induction m with
      | zero => exact fun _ => pk
      | succ m ih =>
        intro hm
        have h := step _ (List.mem_toFinset.mpr (List.getElem_mem _)) (ih (by omega))
        rwa [inner _ (by omega)] at h
    have pl : P b := by
      have h := up i hi px (l.length-1-i) (by omega)
      simp only [show i+(l.length-1-i) = l.length-1 by omega] at h
      rwa [hl] at h
    have p0 : P l[0] := by
      have h := step _ (List.mem_toFinset.mpr (List.mem_of_mem_getLast? hb)) pl
      rw [h0]; rwa [wrap] at h
    have h := up 0 n0 p0 j (by omega)
    simpa using h
  refine ⟨⟨l.toFinset,f,by rwa [List.toFinset_card_of_nodup hn],closed,edge,orbit⟩,
    rfl,fun x y => ?_⟩
  have e1 := dir x y
  have e2 := dir y x
  change (x ∈ l.toFinset ∧ f x = y) ∨ (y ∈ l.toFinset ∧ f y = x) ↔ _
  rw [List.mem_toFinset,List.mem_toFinset,e1,e2,Ed]
  tauto

namespace Cycle
variable (C : Cycle G)

/-- List the vertices in order, ending at x. -/
theorem line {x : V} (hx : x ∈ C.S) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = C.S ∧ l.head? = some (C.next x) ∧
      l.getLast? = some x ∧ ∀ a b, St l a b ↔ (a ∈ C.S ∧ a ≠ x ∧ C.next a = b) := by
  have hn : 3 ≤ #C.S := C.length
  let v := fun i : ℕ => C.next^[i] (C.next x)
  have succ (i : ℕ) : v (i+1) = C.next (v i) := Function.iterate_succ_apply' _ _ _
  have inside (i : ℕ) : v i ∈ C.S := by
    induction i with
    | zero => exact C.closed x hx
    | succ i ih => rw [succ]; exact C.closed _ ih
  have distinct' {i j : ℕ} (hij : i < j) (hj : j < #C.S) : v i ≠ v j := by
    intro he
    let T := (range j).image v
    have m : v 0 ∈ T := mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
    have sub : C.S ⊆ T := by
      refine C.orbit (fun t => t ∈ T) ⟨_,inside 0,m⟩ ?_
      intro t _ ht
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
      rw [← succ]
      have := mem_range.mp hk
      by_cases h : k+1 = j
      · exact mem_image.mpr ⟨i,mem_range.mpr hij,by rwa [h]⟩
      exact mem_image.mpr ⟨k+1,mem_range.mpr (by omega),rfl⟩
    have hh := (card_le_card sub).trans card_image_le
    rw [card_range] at hh
    omega
  have inj' : Set.InjOn v ↑(range #C.S) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (distinct' lt (mem_range.mp hj) he).elim
    · exact eq
    · exact (distinct' gt (mem_range.mp hi) he.symm).elim
  have equal : (range #C.S).image v = C.S := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => inside i))
    rw [card_image_iff.mpr inj',card_range]
  have lastx : v (#C.S-1) = x := by
    have hm : x ∈ (range #C.S).image v := by rwa [equal]
    obtain ⟨i,hi,he⟩ := mem_image.mp hm
    have hi := mem_range.mp hi
    by_cases h : i = #C.S-1
    · rw [← h]; exact he
    · have : v (i+1) = v 0 := by rw [succ,he]; rfl
      exact (distinct' (i := 0) (j := i+1) (by omega) (by omega) this.symm).elim
  let l := (List.range #C.S).map v
  have len : l.length = #C.S := by simp [l]
  have get (i : ℕ) (h : i < l.length) : l[i] = v i := by simp [l]
  refine ⟨l,?_,?_,?_,?_,?_⟩
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj he
    exact inj' (by simpa using hi) (by simpa using hj) he
  · rw [← equal]; ext; simp [l]
  · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),get]; rfl
  · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),get,len,lastx]
  · intro a b
    rw [St_index]
    constructor
    · rintro ⟨i,h,rfl,rfl⟩
      rw [get,get]
      refine ⟨inside i,?_,(succ i).symm⟩
      rw [← lastx]
      exact distinct' (by omega) (by omega)
    · rintro ⟨ha,hne,rfl⟩
      rw [← equal] at ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have hi := mem_range.mp hi
      have : i ≠ #C.S-1 := fun h => hne (by rw [h,lastx])
      exact ⟨i,by omega,get _ _,by rw [get,succ]⟩

/-- Cut any edge in use. The list runs from y to x. -/
theorem openAt {x y : V} (h : C.uses x y) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = C.S ∧ l.head? = some y ∧ l.getLast? = some x ∧
      (∀ a b, St l a b → b ∈ G.N a) ∧
      (∀ a b, C.uses a b ↔ Ed l a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∧
      ¬ Ed l x y := by
  have main {x y : V} (hx : x ∈ C.S) (e : C.next x = y) :
      ∃ l : List V, l.Nodup ∧ l.toFinset = C.S ∧ l.head? = some y ∧ l.getLast? = some x ∧
        (∀ a b, St l a b → b ∈ G.N a) ∧
        (∀ a b, C.uses a b ↔ Ed l a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∧
        ¬ Ed l x y := by
    subst e
    obtain ⟨l,h1,h2,h3,h4,h5⟩ := C.line hx
    refine ⟨l,h1,h2,h3,h4,?_,?_,?_⟩
    · intro a b h
      obtain ⟨ha,_,rfl⟩ := (h5 a b).mp h
      exact C.edge a ha
    · intro a b
      rw [Ed,h5,h5,uses]
      by_cases ha : a = x <;> by_cases hb : b = x
      · subst ha; subst hb
        have e := G.edge_ne (C.edge _ hx)
        simp [hx,e,e.symm]
      · subst ha; simp [hx,hb]; grind
      · subst hb; simp [hx,ha]; grind
      · simp [ha,hb]
    · rw [Ed,h5,h5]
      rintro (h|h)
      · exact h.2.1 rfl
      · exact C.distinct hx h.2.2.symm
  rcases h with ⟨hx,e⟩|⟨hy,e⟩
  · exact main hx e
  · obtain ⟨l,h1,h2,h3,h4,h5,h6,h7⟩ := main hy e
    refine ⟨l.reverse,by simpa using h1,by simpa using h2,by simpa using h4,
      by simpa using h3,?_,?_,?_⟩
    · intro a b h
      exact G.symm (h5 _ _ (St_reverse.mp h))
    · intro a b
      rw [h6,Ed_reverse]; tauto
    · rw [Ed_reverse]; exact fun h => h7 h.symm

theorem uses_mem {x y : V} (h : C.uses x y) : x ∈ C.S ∧ y ∈ C.S := by
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact ⟨h,C.closed _ h⟩
  · exact ⟨C.closed _ h,h⟩

theorem uses_adj {x y : V} (h : C.uses x y) : y ∈ G.N x := by
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact C.edge _ h
  · exact G.symm (C.edge _ h)

end Cycle
end MooreWindows.Short
