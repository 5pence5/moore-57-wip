import MooreWindows.Splice

/-!
# From a few cycles to one cycle

Consecutive sets of leaves X 0, ..., X (m-1), each joined to its own
centre c i, and all centres joined to r. A map f moves each set to the next
along edges. Given fewer than m disjoint cycles that follow f, one cycle covers
them together with r and all the centres. The relation Q records the edges that
may be used, so the result also says which edges the long cycle avoids.
-/
namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

structure Lane (G : Moore V) (Q : V → V → Prop) (r : V) (m : ℕ) (c : ℕ → V)
    (X : ℕ → Finset V) (f : V → V) (u₀ : V) : Prop where
  symm : ∀ u v, Q u v → Q v u
  root : ∀ i < m, c i ∈ G.N r
  useRoot : ∀ i < m, Q r (c i)
  inj : ∀ i < m, ∀ j < m, c i = c j → i = j
  adj : ∀ i < m, ∀ x ∈ X i, x ∈ G.N (c i)
  use : ∀ i < m, ∀ x ∈ X i, (i + 1 = m → x ≠ u₀) → Q (c i) x
  big : ∀ i, i + 1 < m → 4 ≤ #(X i)
  map : ∀ i, i + 1 < m → ∀ x ∈ X i, f x ∈ X (i+1)
  finj : ∀ i, i + 1 < m → Set.InjOn f ↑(X i)
  dis : ∀ i < m, ∀ j < m, ∀ x ∈ X i, x ∈ X j → i = j
  noRoot : ∀ i < m, r ∉ X i
  noCentre : ∀ i < m, ∀ j < m, c j ∉ X i

/-- A cycle that follows f from layer j on. -/
structure Follows (G : Moore V) (r : V) (m : ℕ) (c : ℕ → V) (X : ℕ → Finset V) (f : V → V)
    (j : ℕ) (C : Cycle G) : Prop where
  uses : ∀ i, j ≤ i → i + 1 < m → ∀ x ∈ X i, x ∈ C.S → C.uses x (f x)
  meet : ∀ i, j ≤ i → i + 1 < m → ∃ x ∈ X i, x ∈ C.S
  noRoot : r ∉ C.S
  noCentre : ∀ i, j ≤ i → i < m → c i ∉ C.S

theorem Follows.mono {r m c X f j k} {C : Cycle G} (h : Follows G r m c X f j C) (hk : j ≤ k) :
    Follows G r m c X f k C :=
  ⟨fun i hi => h.uses i (hk.trans hi),fun i hi => h.meet i (hk.trans hi),h.noRoot,
    fun i hi => h.noCentre i (hk.trans hi)⟩

/-- A path from r to the centre c j, using allowed edges. -/
structure Path (G : Moore V) (Q : V → V → Prop) (r : V) (m : ℕ) (c : ℕ → V)
    (X : ℕ → Finset V) (f : V → V) (j : ℕ) (l : List V) : Prop where
  nodup : l.Nodup
  head : l.head? = some r
  last : l.getLast? = some (c j)
  adj : ∀ x y, St l x y → y ∈ G.N x
  good : ∀ x y, St l x y → Q x y
  later : ∀ i, j < i → i < m → c i ∉ l
  kept : ∀ i, j ≤ i → i + 1 < m → ∀ x ∈ X i, x ∈ l → Ed l x (f x)

namespace Lane
variable {Q : V → V → Prop} {r u₀ : V} {m : ℕ} {c : ℕ → V} {X : ℕ → Finset V} {f : V → V}
variable (W : Lane G Q r m c X f u₀)
include W

/-- Different layers never share the edge from x to f x. -/
theorem otherEdge {i k : ℕ} (hi : i + 1 < m) (hk : k + 1 < m) (ne : i ≠ k) {x y : V}
    (hx : x ∈ X i) (hy : y ∈ X k) : ¬ P2 x (f x) y (f y) := by
  rintro (⟨e,_⟩|⟨e,e'⟩)
  · exact ne (W.dis i (by omega) k (by omega) x hx (e ▸ hy))
  · have h1 := W.dis (i+1) hi k (by omega) _ (W.map i hi x hx) (e ▸ hy)
    have h2 := W.dis (k+1) hk i (by omega) _ (W.map k hk y hy) (e' ▸ hx)
    omega

theorem start {j : ℕ} (hj : j < m) : Path G Q r m c X f j [r,c j] where
  nodup := by
    have := G.edge_ne (W.root j hj)
    simpa using this
  head := rfl
  last := rfl
  adj := by
    intro x y h
    rw [St_two] at h
    simp only [St_one,or_false] at h
    rw [h.1,h.2]; exact W.root j hj
  good := by
    intro x y h
    rw [St_two] at h
    simp only [St_one,or_false] at h
    rw [h.1,h.2]; exact W.useRoot j hj
  later := by
    intro i h1 h2 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · exact G.edge_ne (W.root i h2) h.symm
    · exact absurd (W.inj i h2 j hj h) (by omega)
  kept := by
    intro i h1 h2 x hx h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact (W.noRoot i (by omega) hx).elim
    · exact (W.noCentre i (by omega) j hj hx).elim

/-- Extend the path through one more cycle to the next centre. -/
theorem step {j : ℕ} {l : List V} (P : Path G Q r m c X f j l) (hj : j + 1 < m)
    {C : Cycle G} (hC : Follows G r m c X f j C) (sep : ∀ x ∈ l, x ∉ C.S)
    {x : V} (hx : x ∈ X j) (hxC : x ∈ C.S) (good : ∀ u v, C.uses u v → ¬ P2 x (f x) u v → Q u v)
    (hu : j + 2 = m → f x ≠ u₀) :
    ∃ l', Path G Q r m c X f (j+1) l' ∧ ∀ v, v ∈ l' ↔ v ∈ l ∨ v = c (j+1) ∨ v ∈ C.S := by
  have hfx := W.map j hj x hx
  obtain ⟨A,a1,a2,a3,a4,a5,a6,a7⟩ := C.openAt (Cycle.flip (hC.uses j le_rfl hj x hx hxC))
  have mA (v) : v ∈ A ↔ v ∈ C.S := by rw [← a2,List.mem_toFinset]
  have nA : A ≠ [] := fun h => by simp [h] at a3
  have nl : l ≠ [] := fun h => by have := P.head; simp [h] at this
  have cA : c (j+1) ∉ A := by rw [mA]; exact hC.noCentre _ (by omega) hj
  have cl := P.later (j+1) (by omega) hj
  have q1 : Q (c j) x := W.use j (by omega) x hx (by omega)
  have q2 : Q (c (j+1)) (f x) := W.use (j+1) hj _ hfx (fun h => hu (by omega))
  have goodA (u v) (h : Ed A u v) : Q u v := by
    refine good u v ((a6 u v).mpr (.inl h)) ?_
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact a7 h.symm
    · exact a7 h
  have cases (u v) : St (l ++ (A ++ [c (j+1)])) u v ↔
      St l u v ∨ (St A u v ∨ (u = f x ∧ v = c (j+1))) ∨ (u = c j ∧ v = x) := by
    rw [St_append,St_append,List.head?_append_of_ne_nil _ nA,P.last,a3,a4]
    simp only [St_one,Option.some.injEq,List.head?_cons,false_or]
    simp only [eq_comm]
  refine ⟨l ++ (A ++ [c (j+1)]),⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [List.nodup_append,List.nodup_append]
    refine ⟨P.nodup,⟨a1,by simp,?_⟩,?_⟩
    · rintro a ha b hb rfl
      rw [List.mem_singleton] at hb
      exact cA (hb ▸ ha)
    · rintro a ha b hb rfl
      rcases List.mem_append.mp hb with h|h
      · exact sep a ha ((mA a).mp h)
      · rw [List.mem_singleton] at h
        exact cl (h ▸ ha)
  · rw [List.head?_append_of_ne_nil _ nl,P.head]
  · rw [List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  · intro u v h
    rcases (cases u v).mp h with h|(h|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
    · exact P.adj u v h
    · exact a5 u v h
    · exact G.symm (W.adj (j+1) hj _ hfx)
    · exact W.adj j (by omega) _ hx
  · intro u v h
    rcases (cases u v).mp h with h|(h|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
    · exact P.good u v h
    · exact goodA u v (.inl h)
    · exact W.symm _ _ q2
    · exact q1
  · intro i h1 h2 h
    rw [List.mem_append,List.mem_append,mA,List.mem_singleton] at h
    rcases h with h|h|h
    · exact P.later i (by omega) h2 h
    · exact hC.noCentre i (by omega) h2 h
    · exact absurd (W.inj i h2 (j+1) hj h) (by omega)
  · intro i h1 h2 y hy h
    rw [List.mem_append,List.mem_append,mA,List.mem_singleton] at h
    rcases h with h|h|h
    · exact (P.kept i (by omega) h2 y hy h).imp (fun h => (cases _ _).mpr (.inl h))
        (fun h => (cases _ _).mpr (.inl h))
    · have := (a6 y (f y)).mp (hC.uses i (by omega) h2 y hy h)
      have no := W.otherEdge hj h2 (show j ≠ i by omega) hx hy
      have : Ed A y (f y) := by
        rcases this with h|h|h
        · exact h
        · exact (no (.inr h)).elim
        · exact (no (.inl h)).elim
      exact this.imp (fun h => (cases _ _).mpr (.inr (.inl (.inl h))))
        (fun h => (cases _ _).mpr (.inr (.inl (.inl h))))
    · exact (W.noCentre i (by omega) (j+1) hj (h ▸ hy)).elim
  · intro v
    rw [List.mem_append,List.mem_append,mA,List.mem_singleton]
    tauto

/-- Extend the path through a list of cycles. -/
theorem chain (T : List (Cycle G)) : ∀ (j : ℕ) (l : List V), Path G Q r m c X f j l →
    j + T.length < m → T.Pairwise (fun C D => Disjoint C.S D.S) →
    (∀ C ∈ T, Follows G r m c X f j C) → (∀ C ∈ T, ∀ x ∈ l, x ∉ C.S) →
    (∀ C ∈ T, ∀ u v, C.uses u v → Q u v) → (∀ C ∈ T, u₀ ∉ C.S) →
    ∃ l', Path G Q r m c X f (j + T.length) l' ∧ ∀ v, v ∈ l' ↔ v ∈ l ∨
      (∃ i, j < i ∧ i ≤ j + T.length ∧ v = c i) ∨ ∃ C ∈ T, v ∈ C.S := by
  induction T with
  | nil =>
    intro j l P _ _ _ _ _ _
    refine ⟨l,P,fun v => ⟨.inl,?_⟩⟩
    rintro (h|⟨i,h1,h2,_⟩|⟨C,h,_⟩)
    · exact h
    · simp at h2; omega
    · simp at h
  | cons C T ih =>
    intro j l P hj sep fol out good no
    rw [List.length_cons] at hj
    rw [List.pairwise_cons] at sep
    have fC := fol C (by simp)
    obtain ⟨x,hx,hxC⟩ := fC.meet j le_rfl (by omega)
    have fxC := (C.uses_mem (fC.uses j le_rfl (by omega) x hx hxC)).2
    obtain ⟨l₁,P₁,m₁⟩ := W.step P (by omega) fC (out C (by simp)) hx hxC
      (fun u v h _ => good C (by simp) u v h) (fun _ h => no C (by simp) (h ▸ fxC))
    obtain ⟨l₂,P₂,m₂⟩ := ih (j+1) l₁ P₁ (by omega) sep.2
      (fun D hD => (fol D (by simp [hD])).mono (by omega))
      (by
        intro D hD v hv hvD
        rcases (m₁ v).mp hv with h|h|h
        · exact out D (by simp [hD]) v h hvD
        · exact (fol D (by simp [hD])).noCentre (j+1) (by omega) (by omega) (h ▸ hvD)
        · exact disjoint_left.mp (sep.1 D hD) h hvD)
      (fun D hD => good D (by simp [hD])) (fun D hD => no D (by simp [hD]))
    have e : j + 1 + T.length = j + (C::T).length := by simp; omega
    rw [e] at P₂ m₂
    refine ⟨l₂,P₂,fun v => ?_⟩
    rw [m₂,m₁]
    constructor
    · rintro ((h|h|h)|⟨i,h1,h2,h⟩|⟨D,hD,h⟩)
      · exact .inl h
      · exact .inr (.inl ⟨j+1,by omega,by simp,h⟩)
      · exact .inr (.inr ⟨C,by simp,h⟩)
      · exact .inr (.inl ⟨i,by omega,h2,h⟩)
      · exact .inr (.inr ⟨D,by simp [hD],h⟩)
    · rintro (h|⟨i,h1,h2,h⟩|⟨D,hD,h⟩)
      · exact .inl (.inl h)
      · by_cases hi : i = j+1
        · exact .inl (.inr (.inl (hi ▸ h)))
        · exact .inr (.inl ⟨i,by omega,h2,h⟩)
      · rcases List.mem_cons.mp hD with rfl|hD
        · exact .inl (.inr (.inr h))
        · exact .inr (.inr ⟨D,hD,h⟩)

/-- What a cycle must satisfy before centres j, ..., m-1 are added. -/
structure Ready (G : Moore V) (Q : V → V → Prop) (m : ℕ) (c : ℕ → V) (X : ℕ → Finset V)
    (f : V → V) (j : ℕ) (C : Cycle G) : Prop where
  good : ∀ u v, C.uses u v → Q u v
  later : ∀ i, j ≤ i → i < m → c i ∉ C.S
  kept : ∀ i, j ≤ i → i + 1 < m → ∀ x ∈ X i, C.uses x (f x)

/-- Close a path into a cycle. -/
theorem close {j : ℕ} {l : List V} (P : Path G Q r m c X f j l) (hj : j < m)
    (h3 : 3 ≤ l.length) (full : ∀ i, j < i → i + 1 < m → ∀ x ∈ X i, x ∈ l) :
    ∃ C : Cycle G, Ready G Q m c X f (j+1) C ∧ ∀ v, v ∈ C.S ↔ v ∈ l := by
  obtain ⟨C,hC,hu⟩ := Cycle.ofList l r (c j) P.nodup h3 P.head P.last P.adj (G.symm (W.root j hj))
  have mem (v) : v ∈ C.S ↔ v ∈ l := by rw [hC,List.mem_toFinset]
  refine ⟨C,⟨?_,?_,?_⟩,mem⟩
  · intro u v h
    rcases (hu u v).mp h with (h|h)|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact P.good u v h
    · exact W.symm _ _ (P.good v u h)
    · exact W.symm _ _ (W.useRoot j hj)
    · exact W.useRoot j hj
  · intro i h1 h2
    rw [mem]; exact P.later i (by omega) h2
  · intro i h1 h2 x hx
    exact (hu _ _).mpr (.inl (P.kept i (by omega) h2 x hx (full i (by omega) h2 x hx)))

/-- Add the remaining centres two at a time. -/
theorem pairs (n : ℕ) : ∀ (j : ℕ) (C : Cycle G), j + 2*n = m → Ready G Q m c X f j C →
    ∃ D : Cycle G, (∀ u v, D.uses u v → Q u v) ∧
      ∀ v, v ∈ D.S ↔ v ∈ C.S ∨ ∃ i, j ≤ i ∧ i < m ∧ v = c i := by
  induction n with
  | zero =>
    intro j C hj R
    refine ⟨C,R.good,fun v => ⟨.inl,?_⟩⟩
    rintro (h|⟨i,h1,h2,_⟩)
    · exact h
    · omega
  | succ n ih =>
    intro j C hj R
    have j1 : j + 1 < m := by omega
    have size : 3 ≤ #((X j).filter fun x => f x ≠ u₀) := by
      have h := card_filter_add_card_filter_not (s := X j) (fun x => f x ≠ u₀)
      have one : #((X j).filter fun x => ¬ f x ≠ u₀) ≤ 1 := by
        rw [card_le_one]
        intro a ha b hb
        rw [mem_filter,not_not] at ha hb
        exact W.finj j j1 ha.1 hb.1 (ha.2.trans hb.2.symm)
      have := W.big j j1
      omega
    obtain ⟨x,hx,y,hy,F,hF,hu⟩ := C.insertPair _ f size
      (fun a ha b hb => W.finj j j1 (mem_filter.mp ha).1 (mem_filter.mp hb).1)
      (fun e => absurd (W.inj j (by omega) (j+1) j1 e) (by omega))
      (R.later j le_rfl (by omega)) (R.later (j+1) (by omega) j1)
      (fun x hx => R.kept j le_rfl j1 x (mem_filter.mp hx).1)
      (fun x hx => W.adj j (by omega) x (mem_filter.mp hx).1)
      (fun x hx => W.adj (j+1) j1 _ (W.map j j1 x (mem_filter.mp hx).1))
    rw [mem_filter] at hx hy
    have a1 (z) (hz : z ∈ X j) : Q (c j) z := W.use j (by omega) z hz (by omega)
    have a2 (z) (hz : z ∈ X j) (n : f z ≠ u₀) : Q (c (j+1)) (f z) :=
      W.use (j+1) j1 _ (W.map j j1 z hz) (fun _ => n)
    have both {a b u v : V} (h : Q a b) (h' : P2 a b u v) : Q u v := by
      rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · exact W.symm _ _ h
    have R' : Ready G Q m c X f (j+2) F := by
      refine ⟨?_,?_,?_⟩
      · intro u v h
        rcases (hu u v).mp h with h|h|h|h|h
        · exact R.good u v h.1
        · exact both (a1 x hx.1) h
        · exact both (a1 y hy.1) h
        · exact both (a2 x hx.1 hx.2) h
        · exact both (a2 y hy.1 hy.2) h
      · intro i h1 h2 h
        rw [hF,mem_insert,mem_insert] at h
        rcases h with h|h|h
        · exact absurd (W.inj i h2 j (by omega) h) (by omega)
        · exact absurd (W.inj i h2 (j+1) j1 h) (by omega)
        · exact R.later i (by omega) h2 h
      · intro i h1 h2 z hz
        exact (hu _ _).mpr (.inl ⟨R.kept i (by omega) h2 z hz,
          W.otherEdge j1 h2 (by omega) hx.1 hz,W.otherEdge j1 h2 (by omega) hy.1 hz⟩)
    obtain ⟨D,hD,mD⟩ := ih (j+2) F (by omega) R'
    refine ⟨D,hD,fun v => ?_⟩
    rw [mD,hF,mem_insert,mem_insert]
    constructor
    · rintro ((h|h|h)|⟨i,h1,h2,h⟩)
      · exact .inr ⟨j,le_rfl,by omega,h⟩
      · exact .inr ⟨j+1,by omega,j1,h⟩
      · exact .inl h
      · exact .inr ⟨i,by omega,h2,h⟩
    · rintro (h|⟨i,h1,h2,h⟩)
      · exact .inl (.inr (.inr h))
      · by_cases e : i = j
        · exact .inl (.inl (e ▸ h))
        by_cases e : i = j+1
        · exact .inl (.inr (.inl (e ▸ h)))
        exact .inr ⟨i,by omega,h2,h⟩

end Lane
end MooreWindows.Short
