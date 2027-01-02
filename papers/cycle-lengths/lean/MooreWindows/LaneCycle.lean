import MooreWindows.Lane

/-!
# One cycle through a lane

The path and pair steps give the cycle when the number of remaining centres
is even. Otherwise two of the given cycles are first merged, or, when
there is only one, it is cut into four pieces and joined through five centres.
-/
namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

omit [Fintype V] [DecidableEq V] in
/-- In a list without repeats the successor is literally next. -/
theorem St_next {l A B : List V} {x y : V} (hl : l = A ++ x::B) (hn : l.Nodup) (h : St l x y) :
    ∃ B', B = y::B' := by
  subst hl
  have hA : x ∉ A := fun h => (List.nodup_append.mp hn).2.2 x h x (by simp) rfl
  have hB : x ∉ B := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  rw [St_append,St_cons] at h
  rcases h with h|(⟨_,h⟩|h)|⟨h,_⟩
  · exact (hA (St_mem h).1).elim
  · cases B with
    | nil => simp at h
    | cons b B => exact ⟨B,by simpa using h⟩
  · exact (hB (St_mem h).1).elim
  · exact (hA (List.mem_of_mem_getLast? (Option.mem_def.mpr h))).elim

omit [Fintype V] [DecidableEq V] in
private theorem oldOrder {P D : List V} {y a0 a1 a2 z b0 b1 b2 : V} (h1 : P.head? = some a2)
    (h2 : P.getLast? = some z) (u v : V) :
    St ([y,a0,a1] ++ (P ++ ([b0,b1] ++ b2::D))) u v ↔
      (St [y,a0,a1] u v ∨ St P u v ∨ St [b0,b1] u v ∨ St (b2::D) u v) ∨
      (u = a1 ∧ v = a2) ∨ (u = z ∧ v = b0) ∨ (u = b1 ∧ v = b2) := by
  have n : P ≠ [] := fun h => by simp [h] at h1
  rw [St_append,St_append,St_append,List.head?_append_of_ne_nil _ n,h1,h2]
  simp only [List.getLast?_cons_cons,
    List.getLast?_singleton,Option.some.injEq,List.head?_cons,List.cons_append]
  simp only [eq_comm]
  generalize St P u v = s1
  generalize St (b2::D) u v = s2
  generalize St [y,a0,a1] u v = s3
  generalize St [b0,b1] u v = s4
  constructor
  · rintro (h|(h|(h|h|h)|h)|h) <;> simp [h]
  · rintro ((h|h|h|h)|h|h|h) <;> simp [h]

omit [Fintype V] [DecidableEq V] in
private theorem newOrder {P D : List V} {y a0 a1 a2 z b0 b1 b2 x₀ r c0 c1 c2 c3 c4 : V}
    (h1 : P.head? = some a2) (h2 : P.getLast? = some z) (h3 : (b2::D).getLast? = some x₀)
    (u v : V) :
    St (r::c0::((b2::D).reverse ++ c4::(P ++ c1::([y,a0,a1] ++ c3::([b1,b0] ++ [c2]))))) u v ↔
      (St [y,a0,a1] u v ∨ St P u v ∨ St [b0,b1] v u ∨ St (b2::D) v u) ∨
      (u = r ∧ v = c0) ∨ (u = c0 ∧ v = x₀) ∨ (u = b2 ∧ v = c4) ∨ (u = c4 ∧ v = a2) ∨
      (u = z ∧ v = c1) ∨ (u = c1 ∧ v = y) ∨ (u = a1 ∧ v = c3) ∨ (u = c3 ∧ v = b1) ∨
      (u = b0 ∧ v = c2) := by
  have n : P ≠ [] := fun h => by simp [h] at h1
  have n1 : (b2::D).reverse ≠ [] := by simp
  have e1 : (b2::D).reverse.head? = some x₀ := by rw [List.head?_reverse,h3]
  have e2 : (b2::D).reverse.getLast? = some b2 := by rw [List.getLast?_reverse]; rfl
  rw [St_cons (a := r),St_cons (a := c0),St_append,St_cons (a := c4),St_append,St_cons (a := c1),
    St_append,St_cons (a := c3),St_append,
    St_reverse,e2,List.head?_append_of_ne_nil _ n1,e1,List.head?_append_of_ne_nil _ n,h1,h2]
  have e : St [b1,b0] u v ↔ St [b0,b1] v u := by simp [and_comm]
  rw [e]
  generalize St P u v = s1
  generalize St (b2::D) v u = s2
  generalize St [y,a0,a1] u v = s3
  generalize St [b0,b1] v u = s4
  simp only [St_one,List.getLast?_cons_cons,
    List.getLast?_singleton,Option.some.injEq,List.head?_cons,List.cons_append,false_or]
  simp only [eq_comm]
  constructor
  · rintro (h|h|h|(h|h|(h|h|(h|h|h)|h)|h)|h) <;> simp [h]
  · rintro ((h|h|h|h)|h|h|h|h|h|h|h|h|h) <;> simp [h]

namespace Lane
variable {Q : V → V → Prop} {r u₀ : V} {m : ℕ} {c : ℕ → V} {X : ℕ → Finset V} {f : V → V}
variable (W : Lane G Q r m c X f u₀)
include W

/-- Continue a path through more cycles, close it, and add the remaining pairs. -/
theorem finish {T : List (Cycle G)} {j n : ℕ} {l : List V} (P : Path G Q r m c X f j l)
    (h3 : 3 ≤ l.length) (hn : j + T.length + 1 + 2*n = m)
    (sep : T.Pairwise (fun C D => Disjoint C.S D.S))
    (fol : ∀ C ∈ T, Follows G r m c X f j C) (out : ∀ C ∈ T, ∀ x ∈ l, x ∉ C.S)
    (good : ∀ C ∈ T, ∀ u v, C.uses u v → Q u v) (no : ∀ C ∈ T, u₀ ∉ C.S)
    (full : ∀ i, j < i → i + 1 < m → ∀ x ∈ X i, x ∈ l ∨ ∃ C ∈ T, x ∈ C.S) :
    ∃ D : Cycle G, (∀ u v, D.uses u v → Q u v) ∧ ∀ v, v ∈ D.S ↔ v ∈ l ∨
      (∃ i, j < i ∧ i < m ∧ v = c i) ∨ ∃ C ∈ T, v ∈ C.S := by
  obtain ⟨l',P',m'⟩ := W.chain T j l P (by omega) sep fol out good no
  have sub : l ⊆ l' := fun v hv => (m' v).mpr (.inl hv)
  obtain ⟨C,hC,mC⟩ := W.close P' (by omega)
    (h3.trans (P.nodup.subperm sub).length_le)
    (fun i h1 h2 x hx => (m' x).mpr ((full i (by omega) h2 x hx).imp id .inr))
  obtain ⟨D,hD,mD⟩ := W.pairs n _ C hn hC
  refine ⟨D,hD,fun v => ?_⟩
  rw [mD,mC,m']
  constructor
  · rintro ((h|⟨i,h1,h2,h⟩|h)|⟨i,h1,h2,h⟩)
    · exact .inl h
    · exact .inr (.inl ⟨i,h1,by omega,h⟩)
    · exact .inr (.inr h)
    · exact .inr (.inl ⟨i,by omega,h2,h⟩)
  · rintro (h|⟨i,h1,h2,h⟩|h)
    · exact .inl (.inl h)
    · by_cases hi : i ≤ j + T.length
      · exact .inl (.inr (.inl ⟨i,h1,hi,h⟩))
      · exact .inr ⟨i,by omega,h2,h⟩
    · exact .inl (.inr (.inr h))

/-- One cycle, cut into four pieces and joined through r and five centres. -/
theorem five (hm : 7 ≤ m) {C : Cycle G} (F : Follows G r m c X f 0 C)
    (next : ∀ i, i + 1 < m → ∀ x ∈ X i, C.next x = f x)
    (full : ∀ i, i + 1 < m → ∀ x ∈ X i, x ∈ C.S) {x₀ : V} (hx : x₀ ∈ X 0)
    (good : ∀ u v, C.uses u v → ¬ P2 x₀ (f x₀) u v → Q u v) :
    ∃ D : Cycle G, Ready G Q m c X f 5 D ∧
      ∀ v, v ∈ D.S ↔ v ∈ C.S ∨ v = r ∨ ∃ i < 5, v = c i := by
  have hx0 := full 0 (by omega) _ hx
  obtain ⟨l,l1,l2,l3,l4,l5⟩ := C.line hx0
  have ml (v) : v ∈ l ↔ v ∈ C.S := by rw [← l2,List.mem_toFinset]
  have apart (i j : ℕ) (hi : i < m) (hj : j < m) (ne : i ≠ j) {x y : V} (h1 : x ∈ X i)
      (h2 : y ∈ X j) : x ≠ y := fun e => ne (W.dis i hi j hj x h1 (e ▸ h2))
  have st (i : ℕ) (hi : i + 1 < m) (h0 : 0 < i) (x : V) (hx' : x ∈ X i) : St l x (f x) :=
    (l5 _ _).mpr ⟨full i hi x hx',apart i 0 (by omega) (by omega) (by omega) hx' hx,next i hi x hx'⟩
  have y1 : f x₀ ∈ X 1 := W.map 0 (by omega) x₀ hx
  have p0 : f (f x₀) ∈ X 2 := W.map 1 (by omega) _ y1
  have p1 : f (f (f x₀)) ∈ X 3 := W.map 2 (by omega) _ p0
  have p2 : f (f (f (f x₀))) ∈ X 4 := W.map 3 (by omega) _ p1
  rw [next 0 (by omega) _ hx] at l3
  obtain ⟨l₁,rfl⟩ : ∃ l₁, l = f x₀::l₁ := by
    cases l with
    | nil => simp at l3
    | cons a l => exact ⟨l,by simpa using l3⟩
  generalize ey : f x₀ = y at *
  obtain ⟨l₂,rfl⟩ := St_next (A := []) rfl l1 (st 1 (by omega) (by omega) y y1)
  obtain ⟨l₃,rfl⟩ := St_next (A := [y]) rfl l1 (st 2 (by omega) (by omega) _ p0)
  obtain ⟨l₄,rfl⟩ := St_next (A := [y,f y]) rfl l1 (st 3 (by omega) (by omega) _ p1)
  obtain ⟨z,z1,zy⟩ : ∃ z ∈ X 1, z ≠ y := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #((X 1).erase y) by
      rw [card_erase_of_mem y1]; have := W.big 1 (by omega); omega)
    exact ⟨z,mem_of_mem_erase hz,ne_of_mem_erase hz⟩
  have q0 : f z ∈ X 2 := W.map 1 (by omega) _ z1
  have q1 : f (f z) ∈ X 3 := W.map 2 (by omega) _ q0
  have q2 : f (f (f z)) ∈ X 4 := W.map 3 (by omega) _ q1
  generalize e0 : f y = a0 at *
  generalize e1 : f a0 = a1 at *
  generalize e2 : f a1 = a2 at *
  have zl : z ∈ a2::l₄ := by
    have h := (ml z).mpr (full 1 (by omega) z z1)
    rw [List.mem_cons,List.mem_cons,List.mem_cons] at h
    rcases h with h|h|h|h
    · exact (zy h).elim
    · exact (apart 1 2 (by omega) (by omega) (by omega) z1 p0 h).elim
    · exact (apart 1 3 (by omega) (by omega) (by omega) z1 p1 h).elim
    · exact h
  obtain ⟨A,B,hAB⟩ := List.append_of_mem zl
  obtain ⟨B,rfl⟩ := St_next (A := y::a0::a1::A) (B := B) (by simp [hAB]) l1
    (st 1 (by omega) (by omega) z z1)
  obtain ⟨B,rfl⟩ := St_next (A := y::a0::a1::(A ++ [z])) (B := B) (by simp [hAB]) l1
    (st 2 (by omega) (by omega) _ q0)
  obtain ⟨B,rfl⟩ := St_next (A := y::a0::a1::(A ++ [z,f z])) (B := B) (by simp [hAB]) l1
    (st 3 (by omega) (by omega) _ q1)
  generalize f0 : f z = b0 at *
  generalize f1 : f b0 = b1 at *
  generalize f2 : f b1 = b2 at *
  have hA : (A ++ [z]).head? = some a2 := by
    cases A with
    | nil => simp at hAB ⊢; exact hAB.1.symm
    | cons a A => simp at hAB ⊢; exact hAB.1.symm
  rw [hAB] at l1 l4 l5 ml st
  have hB : (b2::B).getLast? = some x₀ := by
    have e : y::a0::a1::(A ++ z::b0::b1::b2::B) = (y::a0::a1::(A ++ [z,b0,b1])) ++ b2::B := by simp
    rw [e,List.getLast?_append_of_ne_nil _ (by simp)] at l4
    exact l4
  have whole (u v) : St (y::a0::a1::(A ++ z::b0::b1::b2::B)) u v ↔
      (St [y,a0,a1] u v ∨ St (A ++ [z]) u v ∨ St [b0,b1] u v ∨ St (b2::B) u v) ∨
      (u = a1 ∧ v = a2) ∨ (u = z ∧ v = b0) ∨ (u = b1 ∧ v = b2) := by
    have e : y::a0::a1::(A ++ z::b0::b1::b2::B) =
      [y,a0,a1] ++ ((A ++ [z]) ++ ([b0,b1] ++ b2::B)) := by simp
    rw [e]
    exact oldOrder hA (by simp) u v
  have goodL (u v) (h : St (y::a0::a1::(A ++ z::b0::b1::b2::B)) u v) : Q u v := by
    obtain ⟨h1,h2,h3⟩ := (l5 u v).mp h
    refine good u v (.inl ⟨h1,h3⟩) ?_
    rintro (⟨e,_⟩|⟨e,e'⟩)
    · exact h2 e
    · rw [e,e',next 1 (by omega) y y1,e0] at h3
      exact apart 2 0 (by omega) (by omega) (by omega) p0 hx h3
  have adjL (u v) (h : St (y::a0::a1::(A ++ z::b0::b1::b2::B)) u v) : v ∈ G.N u := by
    obtain ⟨h1,h2,h3⟩ := (l5 u v).mp h
    exact h3 ▸ C.edge u h1
  have use (i : ℕ) (hi : i < 5) {x : V} (h : x ∈ X i) : Q (c i) x :=
    W.use i (by omega) x h (by omega)
  have adj (i : ℕ) (hi : i < 5) {x : V} (h : x ∈ X i) : x ∈ G.N (c i) := W.adj i (by omega) x h
  let big := r::c 0::((b2::B).reverse ++ c 4::((A ++ [z]) ++ c 1::([y,a0,a1] ++ c 3::([b1,b0] ++ [c 2]))))
  have perm : big.Perm (r::c 0::c 1::c 2::c 3::c 4::y::a0::a1::(A ++ z::b0::b1::b2::B)) := by
    rw [List.perm_iff_count]
    intro v
    simp only [big,List.count_cons,List.count_append,List.count_reverse,List.count_nil]
    omega
  have cne (i j : ℕ) (hi : i < 5) (hj : j < 5) (ne : i ≠ j) : c i ≠ c j :=
    fun h => ne (W.inj i (by omega) j (by omega) h)
  have rne (i : ℕ) (hi : i < 5) : r ≠ c i := G.edge_ne (W.root i (by omega))
  have cn (i : ℕ) (hi : i < 5) : c i ∉ y::a0::a1::(A ++ z::b0::b1::b2::B) := by
    rw [ml]; exact F.noCentre i (by omega) (by omega)
  have rn : r ∉ y::a0::a1::(A ++ z::b0::b1::b2::B) := by rw [ml]; exact F.noRoot
  have nd : big.Nodup := by
    rw [perm.nodup_iff]
    generalize y::a0::a1::(A ++ z::b0::b1::b2::B) = L at *
    simp only [List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨rne 0 (by omega),rne 1 (by omega),rne 2 (by omega),rne 3 (by omega),rne 4 (by omega),rn⟩,
      ⟨cne 0 1 (by omega) (by omega) (by omega),cne 0 2 (by omega) (by omega) (by omega),
        cne 0 3 (by omega) (by omega) (by omega),cne 0 4 (by omega) (by omega) (by omega),cn 0 (by omega)⟩,
      ⟨cne 1 2 (by omega) (by omega) (by omega),cne 1 3 (by omega) (by omega) (by omega),
        cne 1 4 (by omega) (by omega) (by omega),cn 1 (by omega)⟩,
      ⟨cne 2 3 (by omega) (by omega) (by omega),cne 2 4 (by omega) (by omega) (by omega),cn 2 (by omega)⟩,
      ⟨cne 3 4 (by omega) (by omega) (by omega),cn 3 (by omega)⟩,cn 4 (by omega),l1⟩
  have bigSt (u v) : St big u v ↔
      (St [y,a0,a1] u v ∨ St (A ++ [z]) u v ∨ St [b0,b1] v u ∨ St (b2::B) v u) ∨
      (u = r ∧ v = c 0) ∨ (u = c 0 ∧ v = x₀) ∨ (u = b2 ∧ v = c 4) ∨ (u = c 4 ∧ v = a2) ∨
      (u = z ∧ v = c 1) ∨ (u = c 1 ∧ v = y) ∨ (u = a1 ∧ v = c 3) ∨ (u = c 3 ∧ v = b1) ∨
      (u = b0 ∧ v = c 2) := by
    exact newOrder hA (by simp) hB u v
  have bigGood (u v) (h : St big u v) : v ∈ G.N u ∧ Q u v := by
    rcases (bigSt u v).mp h with (h|h|h|h)|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have := (whole _ _).mpr (.inl (.inl h)); exact ⟨adjL _ _ this,goodL _ _ this⟩
    · have := (whole _ _).mpr (.inl (.inr (.inl h))); exact ⟨adjL _ _ this,goodL _ _ this⟩
    · have := (whole _ _).mpr (.inl (.inr (.inr (.inl h))))
      exact ⟨G.symm (adjL _ _ this),W.symm _ _ (goodL _ _ this)⟩
    · have := (whole _ _).mpr (.inl (.inr (.inr (.inr h))))
      exact ⟨G.symm (adjL _ _ this),W.symm _ _ (goodL _ _ this)⟩
    · exact ⟨W.root 0 (by omega),W.useRoot 0 (by omega)⟩
    · exact ⟨adj 0 (by omega) hx,use 0 (by omega) hx⟩
    · exact ⟨G.symm (adj 4 (by omega) q2),W.symm _ _ (use 4 (by omega) q2)⟩
    · exact ⟨adj 4 (by omega) p2,use 4 (by omega) p2⟩
    · exact ⟨G.symm (adj 1 (by omega) z1),W.symm _ _ (use 1 (by omega) z1)⟩
    · exact ⟨adj 1 (by omega) y1,use 1 (by omega) y1⟩
    · exact ⟨G.symm (adj 3 (by omega) p1),W.symm _ _ (use 3 (by omega) p1)⟩
    · exact ⟨adj 3 (by omega) q1,use 3 (by omega) q1⟩
    · exact ⟨G.symm (adj 2 (by omega) q0),W.symm _ _ (use 2 (by omega) q0)⟩
  obtain ⟨D,hD,hu⟩ := Cycle.ofList big r (c 2) nd (by simp [big]; omega) rfl
    (by
      have e : big = (r::c 0::((b2::B).reverse ++ c 4::((A ++ [z]) ++ c 1::([y,a0,a1] ++ c 3::[b1,b0]))))
        ++ [c 2] := by simp [big]
      rw [e,List.getLast?_append_of_ne_nil _ (by simp)]; rfl)
    (fun u v h => (bigGood u v h).1) (G.symm (W.root 2 (by omega)))
  have mD (v) : v ∈ D.S ↔ v ∈ C.S ∨ v = r ∨ ∃ i < 5, v = c i := by
    rw [hD,List.mem_toFinset,perm.mem_iff,← ml]
    generalize y::a0::a1::(A ++ z::b0::b1::b2::B) = L
    simp only [List.mem_cons]
    constructor
    · rintro (h|h|h|h|h|h|h)
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨0,by omega,h⟩)
      · exact .inr (.inr ⟨1,by omega,h⟩)
      · exact .inr (.inr ⟨2,by omega,h⟩)
      · exact .inr (.inr ⟨3,by omega,h⟩)
      · exact .inr (.inr ⟨4,by omega,h⟩)
      · exact .inl h
    · rintro (h|h|⟨i,hi,h⟩)
      · simp [h]
      · simp [h]
      · interval_cases i <;> simp [h]
  refine ⟨D,⟨?_,?_,?_⟩,mD⟩
  · intro u v h
    rcases (hu u v).mp h with (h|h)|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (bigGood u v h).2
    · exact W.symm _ _ (bigGood v u h).2
    · exact W.symm _ _ (W.useRoot 2 (by omega))
    · exact W.useRoot 2 (by omega)
  · intro i h1 h2 h
    rcases (mD _).mp h with h|h|⟨k,hk,h⟩
    · exact F.noCentre i (by omega) h2 h
    · exact G.edge_ne (W.root i h2) h.symm
    · exact absurd (W.inj i h2 k (by omega) h) (by omega)
  · intro i h1 h2 x hx'
    refine (hu _ _).mpr (.inl ?_)
    have far (k : ℕ) (hk : k < 5) {w : V} (hw : w ∈ X k) : x ≠ w :=
      apart i k (by omega) (by omega) (by omega) hx' hw
    rcases (whole _ _).mp (st i h2 (by omega) x hx') with (h|h|h|h)|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
    · exact .inl ((bigSt _ _).mpr (.inl (.inl h)))
    · exact .inl ((bigSt _ _).mpr (.inl (.inr (.inl h))))
    · exact .inr ((bigSt _ _).mpr (.inl (.inr (.inr (.inl h)))))
    · exact .inr ((bigSt _ _).mpr (.inl (.inr (.inr (.inr h)))))
    · exact (far 3 (by omega) p1 h).elim
    · exact (far 1 (by omega) z1 h).elim
    · exact (far 3 (by omega) q1 h).elim

/-- Fewer than m cycles following f, with r and the m centres, are covered by
one cycle whose edges are all allowed. The first cycle may contain one
forbidden edge, from X 0 to X 1. -/
theorem cycle (hm : 7 ≤ m) {C : Cycle G} {T : List (Cycle G)} (len : T.length + 2 ≤ m)
    (sep : (C::T).Pairwise (fun C D => Disjoint C.S D.S))
    (fol : ∀ D ∈ C::T, Follows G r m c X f 0 D)
    (next : ∀ D ∈ C::T, ∀ i, i + 1 < m → ∀ x ∈ X i, x ∈ D.S → D.next x = f x)
    (full : ∀ i, i + 1 < m → ∀ x ∈ X i, ∃ D ∈ C::T, x ∈ D.S)
    {x₁ : V} (hx : x₁ ∈ X 0) (hxC : x₁ ∈ C.S)
    (good₁ : ∀ u v, C.uses u v → ¬ P2 x₁ (f x₁) u v → Q u v)
    (good : ∀ D ∈ T, ∀ u v, D.uses u v → Q u v) (no : ∀ D ∈ T, u₀ ∉ D.S) :
    ∃ D : Cycle G, (∀ u v, D.uses u v → Q u v) ∧
      ∀ v, v ∈ D.S ↔ v = r ∨ (∃ i < m, v = c i) ∨ ∃ D ∈ C::T, v ∈ D.S := by
  have fC := fol C (by simp)
  have out (j : ℕ) (hj : j < m) {D : Cycle G} (fD : Follows G r m c X f j D) :
      ∀ x ∈ [r,c j], x ∉ D.S := by
    intro x hx
    rw [List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact fD.noRoot
    · exact fD.noCentre j le_rfl hj
  have long {D : Cycle G} {l : List V} (h : ∀ v ∈ D.S, v ∈ l) : 3 ≤ l.length :=
    D.length.trans ((card_le_card (fun v hv => List.mem_toFinset.mpr (h v hv))).trans
      (List.toFinset_card_le l))
  rcases Nat.even_or_odd' (m - T.length - 2) with ⟨n,h|h⟩
  · obtain ⟨l,P,ml⟩ := W.step (W.start (j := 0) (by omega)) (by omega) fC (out 0 (by omega) fC)
      hx hxC good₁ (by omega)
    obtain ⟨D,hD,mD⟩ := W.finish (T := T) (n := n) P
      (long fun v hv => (ml v).mpr (.inr (.inr hv))) (by omega) (List.pairwise_cons.mp sep).2
      (fun D hD => (fol D (by simp [hD])).mono (by omega))
      (by
        intro D hD v hv hvD
        have fD := fol D (by simp [hD])
        rcases (ml v).mp hv with h|h|h
        · exact out 0 (by omega) fD v h hvD
        · exact fD.noCentre 1 (by omega) (by omega) (h ▸ hvD)
        · exact disjoint_left.mp ((List.pairwise_cons.mp sep).1 D hD) h hvD)
      good no
      (by
        intro i _ h2 x hx
        obtain ⟨D,hD,h⟩ := full i h2 x hx
        rcases List.mem_cons.mp hD with rfl|hD
        · exact .inl ((ml x).mpr (.inr (.inr h)))
        · exact .inr ⟨D,hD,h⟩)
    refine ⟨D,hD,fun v => ?_⟩
    rw [mD,ml,List.mem_cons,List.mem_singleton]
    constructor
    · rintro (((h|h)|h|h)|⟨i,_,h2,h⟩|⟨E,hE,h⟩)
      · exact .inl h
      · exact .inr (.inl ⟨0,by omega,h⟩)
      · exact .inr (.inl ⟨1,by omega,h⟩)
      · exact .inr (.inr ⟨C,by simp,h⟩)
      · exact .inr (.inl ⟨i,h2,h⟩)
      · exact .inr (.inr ⟨E,by simp [hE],h⟩)
    · rintro (h|⟨i,h2,h⟩|⟨E,hE,h⟩)
      · exact .inl (.inl (.inl h))
      · by_cases i0 : i = 0
        · exact .inl (.inl (.inr (i0 ▸ h)))
        by_cases i1 : i = 1
        · exact .inl (.inr (.inl (by rw [h,i1])))
        exact .inr (.inl ⟨i,by omega,h2,h⟩)
      · rcases List.mem_cons.mp hE with rfl|hE
        · exact .inl (.inr (.inr h))
        · exact .inr (.inr ⟨E,hE,h⟩)
  cases T with
  | nil =>
    have fullC (i : ℕ) (hi : i + 1 < m) (x : V) (hx : x ∈ X i) : x ∈ C.S := by
      obtain ⟨D,hD,h⟩ := full i hi x hx
      rw [List.mem_singleton] at hD
      exact hD ▸ h
    obtain ⟨E,hE,mE⟩ := W.five hm fC (fun i hi x hx => next C (by simp) i hi x hx (fullC i hi x hx))
      fullC hx good₁
    obtain ⟨D,hD,mD⟩ := W.pairs (n-1) 5 E (by simp at h; omega) hE
    refine ⟨D,hD,fun v => ?_⟩
    rw [mD,mE]
    simp only [List.mem_singleton,exists_eq_left]
    constructor
    · rintro ((h|h|⟨i,h1,h⟩)|⟨i,_,h2,h⟩)
      · exact .inr (.inr h)
      · exact .inl h
      · exact .inr (.inl ⟨i,by omega,h⟩)
      · exact .inr (.inl ⟨i,h2,h⟩)
    · rintro (h|⟨i,h2,h⟩|h)
      · exact .inl (.inr (.inl h))
      · by_cases hi : i < 5
        · exact .inl (.inr (.inr ⟨i,hi,h⟩))
        · exact .inr ⟨i,by omega,h2,h⟩
      · exact .inl (.inl h)
  | cons C' T =>
    rw [List.length_cons] at len h
    have fC' := fol C' (by simp)
    obtain ⟨x₂,hx₂,hxC'⟩ := fC'.meet 0 le_rfl (by omega)
    have sC := List.pairwise_cons.mp sep
    have sC' := List.pairwise_cons.mp sC.2
    have y1 := W.map 0 (by omega) x₁ hx
    have y2 := W.map 0 (by omega) x₂ hx₂
    obtain ⟨M,hM,hu⟩ := C.merge C' (sC.1 C' (by simp))
      (fC.uses 0 le_rfl (by omega) x₁ hx hxC) (fC'.uses 0 le_rfl (by omega) x₂ hx₂ hxC')
      (fun e => absurd (W.inj 0 (by omega) 1 (by omega) e) (by omega))
      ⟨fC.noCentre 0 le_rfl (by omega),fC'.noCentre 0 le_rfl (by omega)⟩
      ⟨fC.noCentre 1 (by omega) (by omega),fC'.noCentre 1 (by omega) (by omega)⟩
      (W.adj 0 (by omega) _ hx) (W.adj 0 (by omega) _ hx₂)
      (W.adj 1 (by omega) _ y1) (W.adj 1 (by omega) _ y2)
    have mM (v) : v ∈ M.S ↔ v = c 0 ∨ v = c 1 ∨ v ∈ C.S ∨ v ∈ C'.S := by
      rw [hM,mem_insert,mem_insert,mem_union]
    have both {a b u v : V} (h : Q a b) (h' : P2 a b u v) : Q u v := by
      rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · exact W.symm _ _ h
    have goodM (u v) (h : M.uses u v) : Q u v := by
      rcases (hu u v).mp h with h|h|h|h|h|h
      · exact good₁ u v h.1 h.2
      · exact good C' (by simp) u v h.1
      · exact both (W.use 0 (by omega) _ hx (by omega)) h
      · exact both (W.use 0 (by omega) _ hx₂ (by omega)) h
      · exact both (W.use 1 (by omega) _ y1 (by omega)) h
      · exact both (W.use 1 (by omega) _ y2 (by omega)) h
    have fM : Follows G r m c X f 2 M := by
      refine ⟨?_,?_,?_,?_⟩
      · intro i h1 h2 x hx' h
        rcases (mM x).mp h with h|h|h|h
        · exact (W.noCentre i (by omega) 0 (by omega) (h ▸ hx')).elim
        · exact (W.noCentre i (by omega) 1 (by omega) (h ▸ hx')).elim
        · exact (hu _ _).mpr (.inl ⟨fC.uses i (by omega) h2 x hx' h,
            W.otherEdge (by omega) h2 (by omega) hx hx'⟩)
        · exact (hu _ _).mpr (.inr (.inl ⟨fC'.uses i (by omega) h2 x hx' h,
            W.otherEdge (by omega) h2 (by omega) hx₂ hx'⟩))
      · intro i h1 h2
        obtain ⟨x,hx,h⟩ := fC.meet i (by omega) h2
        exact ⟨x,hx,(mM x).mpr (.inr (.inr (.inl h)))⟩
      · intro h
        rcases (mM _).mp h with h|h|h|h
        · exact G.edge_ne (W.root 0 (by omega)) h
        · exact G.edge_ne (W.root 1 (by omega)) h
        · exact fC.noRoot h
        · exact fC'.noRoot h
      · intro i h1 h2 h
        rcases (mM _).mp h with h|h|h|h
        · exact absurd (W.inj i h2 0 (by omega) h) (by omega)
        · exact absurd (W.inj i h2 1 (by omega) h) (by omega)
        · exact fC.noCentre i (by omega) h2 h
        · exact fC'.noCentre i (by omega) h2 h
    obtain ⟨x₃,hx₃,hxM⟩ := fM.meet 2 le_rfl (by omega)
    obtain ⟨l,P,ml⟩ := W.step (W.start (j := 2) (by omega)) (by omega) fM (out 2 (by omega) fM)
      hx₃ hxM (fun u v h _ => goodM u v h) (by omega)
    obtain ⟨D,hD,mD⟩ := W.finish (T := T) (n := n-0) P
      (long fun v hv => (ml v).mpr (.inr (.inr hv))) (by omega) sC'.2
      (fun D hD => (fol D (by simp [hD])).mono (by omega))
      (by
        intro D hD v hv hvD
        have fD := fol D (by simp [hD])
        rcases (ml v).mp hv with h|h|h
        · exact out 2 (by omega) (fD.mono (by omega)) v h hvD
        · exact fD.noCentre 3 (by omega) (by omega) (h ▸ hvD)
        · rcases (mM v).mp h with h|h|h|h
          · exact fD.noCentre 0 (by omega) (by omega) (h ▸ hvD)
          · exact fD.noCentre 1 (by omega) (by omega) (h ▸ hvD)
          · exact disjoint_left.mp (sC.1 D (by simp [hD])) h hvD
          · exact disjoint_left.mp (sC'.1 D hD) h hvD)
      (fun D hD => good D (by simp [hD])) (fun D hD => no D (by simp [hD]))
      (by
        intro i _ h2 x hx
        obtain ⟨D,hD,h⟩ := full i h2 x hx
        rcases List.mem_cons.mp hD with rfl|hD
        · exact .inl ((ml x).mpr (.inr (.inr ((mM x).mpr (.inr (.inr (.inl h)))))))
        rcases List.mem_cons.mp hD with rfl|hD
        · exact .inl ((ml x).mpr (.inr (.inr ((mM x).mpr (.inr (.inr (.inr h)))))))
        · exact .inr ⟨D,hD,h⟩)
    refine ⟨D,hD,fun v => ?_⟩
    rw [mD,ml,mM,List.mem_cons,List.mem_singleton]
    constructor
    · rintro (((h|h)|h|h|h|h|h)|⟨i,_,h2,h⟩|⟨E,hE,h⟩)
      · exact .inl h
      · exact .inr (.inl ⟨2,by omega,h⟩)
      · exact .inr (.inl ⟨3,by omega,h⟩)
      · exact .inr (.inl ⟨0,by omega,h⟩)
      · exact .inr (.inl ⟨1,by omega,h⟩)
      · exact .inr (.inr ⟨C,by simp,h⟩)
      · exact .inr (.inr ⟨C',by simp,h⟩)
      · exact .inr (.inl ⟨i,h2,h⟩)
      · exact .inr (.inr ⟨E,by simp [hE],h⟩)
    · rintro (h|⟨i,h2,h⟩|⟨E,hE,h⟩)
      · exact .inl (.inl (.inl h))
      · by_cases hi : i < 4
        · interval_cases i <;> simp [h]
        · exact .inr (.inl ⟨i,by omega,h2,h⟩)
      · rcases List.mem_cons.mp hE with rfl|hE
        · simp [h]
        rcases List.mem_cons.mp hE with rfl|hE
        · simp [h]
        · exact .inr (.inr ⟨E,hE,h⟩)

end Lane
end MooreWindows.Short
