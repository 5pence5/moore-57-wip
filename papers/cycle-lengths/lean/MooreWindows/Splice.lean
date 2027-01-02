import MooreWindows.OpenList

/-!
# Two centres join or enlarge cycles

As in the pair construction, but with the exact edges of the result.
-/
namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

/-- x and y are a and b in some order. -/
def P2 {V : Type} (a b x y : V) : Prop := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem P2.symm {V : Type} {a b x y : V} (h : P2 a b x y) : P2 a b y x := by
  unfold P2 at *; tauto

omit [Fintype V] [DecidableEq V] in
private theorem headOf {l : List V} {a : V} (h : l.head? = some a) : a ∈ l :=
  List.mem_of_mem_head? (Option.mem_def.mpr h)
omit [Fintype V] [DecidableEq V] in
private theorem lastOf {l : List V} {a : V} (h : l.getLast? = some a) : a ∈ l :=
  List.mem_of_mem_getLast? (Option.mem_def.mpr h)

/-- Join a list from x₁ to y₁ and a list from y₂ to x₂ by two centres. -/
private theorem twoLists (A B : List V) {x₁ y₁ x₂ y₂ a b : V}
    (hA : A.head? = some x₁) (hA' : A.getLast? = some y₁)
    (hB : B.head? = some y₂) (hB' : B.getLast? = some x₂)
    (nA : A.Nodup) (nB : B.Nodup) (dis : ∀ x ∈ A, x ∉ B) (hab : a ≠ b)
    (ha : a ∉ A ∧ a ∉ B) (hb : b ∉ A ∧ b ∉ B)
    (sA : ∀ x y, St A x y → y ∈ G.N x) (sB : ∀ x y, St B x y → y ∈ G.N x)
    (e₁ : x₁ ∈ G.N a) (e₂ : x₂ ∈ G.N a) (e₃ : y₁ ∈ G.N b) (e₄ : y₂ ∈ G.N b) :
    ∃ F : Cycle G, F.S = insert a (insert b (A.toFinset ∪ B.toFinset)) ∧
      ∀ u v, F.uses u v ↔ Ed A u v ∨ Ed B u v ∨
        P2 a x₁ u v ∨ P2 a x₂ u v ∨ P2 b y₁ u v ∨ P2 b y₂ u v := by
  have nA' : A ≠ [] := fun h => by simp [h] at hA
  have nB' : B ≠ [] := fun h => by simp [h] at hB
  obtain ⟨F,hF,hu⟩ := Cycle.ofList (G := G) (a::(A ++ b::B)) a x₂
    (by
      rw [List.nodup_cons,List.nodup_append,List.nodup_cons]
      refine ⟨by simp [ha,hab],nA,⟨hb.2,nB⟩,?_⟩
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact fun h => hb.1 (h ▸ hx)
      · exact fun h => dis x hx (h ▸ hy))
    (by
      have h1 := List.length_pos_iff.mpr nA'
      simp; omega)
    rfl
    (by
      rw [List.getLast?_cons_of_ne_nil (by simp),List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_cons_of_ne_nil nB',hB'])
    (by
      intro x y h
      rw [St_cons,St_append,St_cons,List.head?_append_of_ne_nil _ nA',hA,hA',hB] at h
      simp only [Option.some.injEq,List.head?_cons] at h
      rcases h with ⟨rfl,rfl⟩|h|(⟨rfl,rfl⟩|h)|⟨rfl,rfl⟩
      · exact e₁
      · exact sA _ _ h
      · exact e₄
      · exact sB _ _ h
      · exact G.symm e₃)
    (G.symm e₂)
  refine ⟨F,?_,?_⟩
  · rw [hF]; ext x; simp only [List.toFinset_cons,List.toFinset_append,mem_insert,mem_union]; tauto
  · intro u v
    rw [hu,Ed_cons,Ed_append,Ed_cons,List.head?_append_of_ne_nil _ nA',hA,hA',hB]
    simp only [Option.some.injEq,List.head?_cons,P2]
    constructor <;> intro h
    · rcases h with ((h|(h|⟨h,h'⟩|⟨h,h'⟩)|⟨h,h'⟩|⟨h,h'⟩)|⟨h,h'⟩|⟨h,h'⟩)|⟨h,h'⟩|⟨h,h'⟩ <;>
        simp_all
    · rcases h with h|h|(⟨h,h'⟩|⟨h,h'⟩)|(⟨h,h'⟩|⟨h,h'⟩)|(⟨h,h'⟩|⟨h,h'⟩)|⟨h,h'⟩|⟨h,h'⟩ <;>
        simp_all

namespace Cycle

/-- Merge two cycles and two centres into one cycle. -/
theorem merge (C D : Cycle G) (hd : Disjoint C.S D.S) {x₁ y₁ x₂ y₂ a b : V}
    (h₁ : C.uses x₁ y₁) (h₂ : D.uses x₂ y₂) (hab : a ≠ b)
    (ha : a ∉ C.S ∧ a ∉ D.S) (hb : b ∉ C.S ∧ b ∉ D.S)
    (e₁ : x₁ ∈ G.N a) (e₂ : x₂ ∈ G.N a) (e₃ : y₁ ∈ G.N b) (e₄ : y₂ ∈ G.N b) :
    ∃ F : Cycle G, F.S = insert a (insert b (C.S ∪ D.S)) ∧
      ∀ u v, F.uses u v ↔ (C.uses u v ∧ ¬ P2 x₁ y₁ u v) ∨ (D.uses u v ∧ ¬ P2 x₂ y₂ u v) ∨
        P2 a x₁ u v ∨ P2 a x₂ u v ∨ P2 b y₁ u v ∨ P2 b y₂ u v := by
  obtain ⟨A,a1,a2,a3,a4,a5,a6,a7⟩ := C.openAt (Cycle.flip h₁)
  obtain ⟨B,b1,b2,b3,b4,b5,b6,b7⟩ := D.openAt h₂
  have mA (x) : x ∈ A ↔ x ∈ C.S := by rw [← a2,List.mem_toFinset]
  have mB (x) : x ∈ B ↔ x ∈ D.S := by rw [← b2,List.mem_toFinset]
  obtain ⟨F,hF,hu⟩ := twoLists A B a3 a4 b3 b4 a1 b1
    (fun x hx hy => disjoint_left.mp hd ((mA x).mp hx) ((mB x).mp hy)) hab
    (by rwa [mA,mB]) (by rwa [mA,mB]) a5 b5 e₁ e₂ e₃ e₄
  refine ⟨F,by rw [hF,a2,b2],fun u v => ?_⟩
  have k1 : (C.uses u v ∧ ¬ P2 x₁ y₁ u v) ↔ Ed A u v := by
    rw [a6]
    constructor
    · rintro ⟨h|h|h,hn⟩
      · exact h
      · exact (hn (.inr h)).elim
      · exact (hn (.inl h)).elim
    · intro h
      refine ⟨.inl h,?_⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact a7 h.symm
      · exact a7 h
  have k2 : (D.uses u v ∧ ¬ P2 x₂ y₂ u v) ↔ Ed B u v := by
    rw [b6]
    constructor
    · rintro ⟨h|h|h,hn⟩
      · exact h
      · exact (hn (.inl h)).elim
      · exact (hn (.inr h)).elim
    · intro h
      refine ⟨.inl h,?_⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact b7 h
      · exact b7 h.symm
  rw [hu,k1,k2]

private theorem twoCuts (C : Cycle G) {x₁ x₂ : V} (h₁ : x₁ ∈ C.S) (h₂ : x₂ ∈ C.S)
    (P Q : V → V → Prop) (q : ∀ x y, (P x y ∨ Q x y) ↔
      (x ∈ C.S ∧ C.next x = y ∧ x ≠ x₁ ∧ x ≠ x₂)) (u v : V) :
    ((P u v ∨ P v u) ∨ (Q u v ∨ Q v u)) ↔
      (C.uses u v ∧ ¬ P2 x₁ (C.next x₁) u v ∧ ¬ P2 x₂ (C.next x₂) u v) := by
  have q1 := q u v
  have q2 := q v u
  have d1 := C.distinct h₁
  have d2 := C.distinct h₂
  clear q
  rw [uses]
  constructor
  · intro h0
    have h : (P u v ∨ Q u v) ∨ (P v u ∨ Q v u) := by
      rcases h0 with (h|h)|(h|h)
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inr h)
    rw [q1,q2] at h
    clear q1 q2 h0
    unfold P2
    rcases h with ⟨h,rfl,n1,n2⟩|⟨h,rfl,n1,n2⟩
    · refine ⟨.inl ⟨h,rfl⟩,?_,?_⟩
      · rintro (⟨e,_⟩|⟨e,e'⟩)
        · exact n1 e
        · rw [e] at e'; exact d1 e'.symm
      · rintro (⟨e,_⟩|⟨e,e'⟩)
        · exact n2 e
        · rw [e] at e'; exact d2 e'.symm
    · refine ⟨.inr ⟨h,rfl⟩,?_,?_⟩
      · rintro (⟨e',e⟩|⟨_,e⟩)
        · rw [e] at e'; exact d1 e'.symm
        · exact n1 e
      · rintro (⟨e',e⟩|⟨_,e⟩)
        · rw [e] at e'; exact d2 e'.symm
        · exact n2 e
  · rintro ⟨h|h,h1,h2⟩
    · have := q1.mpr ⟨h.1,h.2,fun e => h1 (.inl ⟨e,by rw [← h.2,e]⟩),
        fun e => h2 (.inl ⟨e,by rw [← h.2,e]⟩)⟩
      exact this.elim (fun h => .inl (.inl h)) (fun h => .inr (.inl h))
    · have := q2.mpr ⟨h.1,h.2,fun e => h1 (.inr ⟨by rw [← h.2,e],e⟩),
        fun e => h2 (.inr ⟨by rw [← h.2,e],e⟩)⟩
      exact this.elim (fun h => .inl (.inr h)) (fun h => .inr (.inr h))

/-- Add two centres to one cycle, at two edges traversed the same way. -/
theorem insertSame (C : Cycle G) {x₁ x₂ a b : V} (h₁ : x₁ ∈ C.S) (h₂ : x₂ ∈ C.S)
    (ne : x₁ ≠ x₂) (hab : a ≠ b) (ha : a ∉ C.S) (hb : b ∉ C.S)
    (e₁ : x₁ ∈ G.N a) (e₂ : x₂ ∈ G.N a) (e₃ : C.next x₁ ∈ G.N b) (e₄ : C.next x₂ ∈ G.N b) :
    ∃ F : Cycle G, F.S = insert a (insert b C.S) ∧
      ∀ u v, F.uses u v ↔ (C.uses u v ∧ ¬ P2 x₁ (C.next x₁) u v ∧ ¬ P2 x₂ (C.next x₂) u v) ∨
        P2 a x₁ u v ∨ P2 a x₂ u v ∨ P2 b (C.next x₁) u v ∨ P2 b (C.next x₂) u v := by
  obtain ⟨l,l1,l2,l3,l4,l5⟩ := C.line h₁
  have s := (l5 x₂ (C.next x₂)).mpr ⟨h₂,ne.symm,rfl⟩
  obtain ⟨A,B,rfl⟩ := St_split s
  have full : A ++ x₂::C.next x₂::B = (A ++ [x₂]) ++ (C.next x₂::B) := by simp
  rw [full] at l1 l2 l3 l4 l5
  have nd := List.nodup_append.mp l1
  have m (x) : x ∈ C.S ↔ x ∈ A ++ [x₂] ∨ x ∈ C.next x₂::B := by
    rw [← l2,List.mem_toFinset,List.mem_append]
  have hd : (A ++ [x₂]).head? = some (C.next x₁) := by
    rwa [List.head?_append_of_ne_nil _ (by simp)] at l3
  have hl : (C.next x₂::B).getLast? = some x₁ := by
    rwa [List.getLast?_append_of_ne_nil _ (by simp)] at l4
  have step (x y) (h : St (A ++ [x₂]) x y ∨ St (C.next x₂::B) x y) : y ∈ G.N x := by
    obtain ⟨hx,_,rfl⟩ := (l5 x y).mp (St_append.mpr (h.elim .inl (fun h => .inr (.inl h))))
    exact C.edge x hx
  rw [m] at ha hb
  push Not at ha hb
  obtain ⟨F,hF,hu⟩ := twoLists (A ++ [x₂]).reverse (C.next x₂::B) (x₁ := x₂) (y₁ := C.next x₁)
    (x₂ := x₁) (y₂ := C.next x₂) (a := a) (b := b)
    (by simp) (by rw [List.getLast?_reverse]; exact hd) rfl hl (List.nodup_reverse.mpr nd.1) nd.2.1
    (fun x hx hy => nd.2.2 x (List.mem_reverse.mp hx) x hy rfl) hab
    ⟨fun h => ha.1 (List.mem_reverse.mp h),ha.2⟩ ⟨fun h => hb.1 (List.mem_reverse.mp h),hb.2⟩
    (fun x y h => G.symm (step _ _ (.inl (St_reverse.mp h)))) (fun x y h => step _ _ (.inr h))
    e₂ e₁ e₃ e₄
  refine ⟨F,?_,fun u v => ?_⟩
  · rw [hF]; ext x; simp only [mem_insert,mem_union,List.mem_toFinset,List.mem_reverse,m]
  have q (x y) : (St (A ++ [x₂]) x y ∨ St (C.next x₂::B) x y) ↔
      (x ∈ C.S ∧ C.next x = y ∧ x ≠ x₁ ∧ x ≠ x₂) := by
    have h := l5 x y
    rw [St_append] at h
    have last : (A ++ [x₂]).getLast? = some x₂ := by simp
    have no1 : ∀ y, ¬ St (A ++ [x₂]) x₂ y := by
      intro y h
      obtain ⟨P,Q,e⟩ := St_split h
      have n := nd.1
      have hh : (A ++ [x₂]).getLast? = (y::Q).getLast? := by
        rw [e,List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_cons_cons]
      rw [last] at hh
      rw [e,List.nodup_append,List.nodup_cons] at n
      exact n.2.1.1 (lastOf hh.symm)
    have no2 : ∀ y, ¬ St (C.next x₂::B) x₂ y := fun y h =>
      nd.2.2 x₂ (by simp) x₂ (St_mem h).1 rfl
    constructor
    · intro hh
      obtain ⟨p1,p2,p3⟩ := h.mp (hh.elim .inl (fun h => .inr (.inl h)))
      refine ⟨p1,p3,p2,?_⟩
      rintro rfl
      exact hh.elim (no1 _) (no2 _)
    · rintro ⟨p1,p2,p3,p4⟩
      rcases h.mpr ⟨p1,p3,p2⟩ with h|h|h
      · exact .inl h
      · exact .inr h
      · rw [last] at h
        exact (p4 (Option.some.inj h.1).symm).elim
  have key : (Ed (A ++ [x₂]).reverse u v ∨ Ed (C.next x₂::B) u v) ↔
      (C.uses u v ∧ ¬ P2 x₁ (C.next x₁) u v ∧ ¬ P2 x₂ (C.next x₂) u v) := by
    rw [Ed_reverse]
    exact twoCuts C h₁ h₂ _ _ q u v
  rw [hu,← or_assoc,key,or_left_comm (a := P2 a x₂ u v)]

/-- Three edges of one matching in use on a cycle are enough to add
two centres. Two of the three run the same way. -/
theorem insertPair (C : Cycle G) (T : Finset V) (g : V → V) (hT : 3 ≤ #T)
    (inj : Set.InjOn g ↑T) {a b : V} (hab : a ≠ b) (ha : a ∉ C.S) (hb : b ∉ C.S)
    (use : ∀ x ∈ T, C.uses x (g x)) (ea : ∀ x ∈ T, x ∈ G.N a) (eb : ∀ x ∈ T, g x ∈ G.N b) :
    ∃ x₁ ∈ T, ∃ x₂ ∈ T, ∃ F : Cycle G, F.S = insert a (insert b C.S) ∧
      ∀ u v, F.uses u v ↔ (C.uses u v ∧ ¬ P2 x₁ (g x₁) u v ∧ ¬ P2 x₂ (g x₂) u v) ∨
        P2 a x₁ u v ∨ P2 a x₂ u v ∨ P2 b (g x₁) u v ∨ P2 b (g x₂) u v := by
  let R := fun x => x ∈ C.S ∧ C.next x = g x
  have hcount := card_filter_add_card_filter_not (s := T) R
  by_cases h : 1 < #(T.filter R)
  · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
    obtain ⟨tx,mx,ex⟩ := mem_filter.mp hx
    obtain ⟨ty,my,ey⟩ := mem_filter.mp hy
    obtain ⟨F,hF,hu⟩ := C.insertSame mx my ne hab ha hb (ea x tx) (ea y ty)
      (by rw [ex]; exact eb x tx) (by rw [ey]; exact eb y ty)
    exact ⟨x,tx,y,ty,F,hF,by simpa only [ex,ey] using hu⟩
  · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < #(T.filter fun x => ¬ R x) by omega)
    obtain ⟨tx,nx⟩ := mem_filter.mp hx
    obtain ⟨ty,ny⟩ := mem_filter.mp hy
    obtain ⟨mx,ex⟩ := (use x tx).resolve_left nx
    obtain ⟨my,ey⟩ := (use y ty).resolve_left ny
    obtain ⟨F,hF,hu⟩ := C.insertSame mx my (fun h => ne (inj tx ty h)) hab.symm hb ha
      (eb x tx) (eb y ty) (by rw [ex]; exact ea x tx) (by rw [ey]; exact ea y ty)
    refine ⟨x,tx,y,ty,F,by rw [hF,insert_comm],fun u v => ?_⟩
    rw [hu,ex,ey]
    have s (p q : V) : P2 p q u v ↔ P2 q p u v := or_comm
    rw [s (g x) x,s (g y) y]
    generalize P2 b (g x) u v = p1
    generalize P2 b (g y) u v = p2
    generalize P2 a x u v = p3
    generalize P2 a y u v = p4
    generalize (C.uses u v ∧ _) = p5
    tauto

end Cycle
end MooreWindows.Short
