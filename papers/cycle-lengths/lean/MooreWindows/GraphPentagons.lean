import MooreWindows.Incidence

/-!
# Matched leaves and the four-position design

An ordered pentagon is a cyclic 5-tuple on distinct fibres. For an
unoriented pentagon keep the least position first, and choose the
direction in which the second position is smaller than the last.
For counting through a fixed four-set it is more convenient to root at
the omitted position and use both directions.
-/

namespace MooreWindows
open Finset
open scoped Classical
noncomputable section

abbrev Leaf (I : Type) := I × Fin 56
abbrev Tour (I : Type) := Fin 5 → Leaf I

/-- The leaf graph at a root. A pair in distinct positions is joined
directly or by a unique two-step route. -/
structure Fibres (I : Type) where
  adj : Leaf I → Leaf I → Prop
  symm : ∀ {x y}, adj x y → adj y x
  diff : ∀ {x y}, adj x y → x.1 ≠ y.1
  matching : ∀ x j, x.1 ≠ j → ∃! y, y.1 = j ∧ adj x y
  clean : ∀ {x y z}, adj x y → adj x z → ¬ adj y z
  close : ∀ {x y}, x.1 ≠ y.1 → ¬ adj x y → ∃! z, adj x z ∧ adj y z

namespace Fibres
variable {I : Type} [LinearOrder I] [Fintype I] (G : Fibres I)

def valid (c : Tour I) : Prop :=
  Function.Injective (fun i => (c i).1) ∧ ∀ i, G.adj (c i) (c (i+1))

def support (c : Tour I) : Finset I := univ.image (fun i => (c i).1)

omit [Fintype I] in
theorem onSupport (c : Tour I) (i : Fin 5) : (c i).1 ∈ support c :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

omit [Fintype I] in
theorem supportSize {c : Tour I} (hc : G.valid c) : #(support c) = 5 := by
  rw [support,card_image_of_injective _ hc.1,card_univ,Fintype.card_fin]

def atMin (R : Finset I) (x : I) := ∀ y ∈ R, x ≤ y

def forward (c : Tour I) := (c 1).1 < (c 4).1

def pentagons : Family I (Tour I) where
  items := univ.filter (fun c => G.valid c ∧ atMin (support c) (c 0).1 ∧ forward c)
  supp := support
  size := fun _ h => G.supportSize (mem_filter.mp h).2.1

def directed (Q : Finset I → Prop) : Finset (Tour I) :=
  univ.filter (fun c => G.valid c ∧ Q (support c))

def anchored (Q : Finset I → Prop) (P : Finset I → I → Prop) : Finset (Tour I) :=
  (G.directed Q).filter (fun c => P (support c) (c 0).1)

private def shift (a : Fin 5) (c : Tour I) : Tour I := fun i => c (a + i)
private def flip (c : Tour I) : Tour I := fun i => c (-i)

omit [LinearOrder I] [Fintype I] in
private theorem shift_valid (a : Fin 5) (c : Tour I) (h : G.valid c) :
    G.valid (shift a c) := by
  refine ⟨fun i j hij => add_left_cancel (h.1 hij), fun i => ?_⟩
  simpa only [shift,add_assoc] using h.2 (a+i)

omit [LinearOrder I] [Fintype I] in
private theorem flip_valid (c : Tour I) (h : G.valid c) : G.valid (flip c) := by
  refine ⟨fun i j hij => neg_injective (h.1 hij), fun i => ?_⟩
  have e : -(i+1) + 1 = -i := by revert i; decide
  simpa only [flip,e] using G.symm (h.2 (-(i+1)))

omit [Fintype I] in
private theorem shift_support (a : Fin 5) (c : Tour I) : support (shift a c) = support c := by
  have h := image_univ_equiv (Equiv.addLeft a)
  exact (image_image (s := univ) (f := ⇑(Equiv.addLeft a)) (g := fun i => (c i).1)).symm.trans
    (by rw [h]; rfl)

omit [Fintype I] in
private theorem flip_support (c : Tour I) : support (flip c) = support c := by
  have h := image_univ_equiv (Equiv.neg (Fin 5))
  exact (image_image (s := univ) (f := ⇑(Equiv.neg (Fin 5))) (g := fun i => (c i).1)).symm.trans
    (by rw [h]; rfl)

/-- Rerooting an oriented cycle at any uniquely specified position
retains one fifth of the directed tours. -/
theorem anchor_count (Q : Finset I → Prop) (P : Finset I → I → Prop)
    (hu : ∀ c ∈ G.directed Q, ∃! x, x ∈ support c ∧ P (support c) x) :
    #(G.directed Q) = 5 * #(G.anchored Q P) := by
  let B := fun i : Fin 5 => (G.directed Q).filter (fun c => P (support c) (c i).1)
  have equal (i : Fin 5) : #(B i) = #(G.anchored Q P) := by
    apply card_nbij' (shift i) (shift (-i))
    · intro c hc
      obtain ⟨hd,hp⟩ := mem_filter.mp hc
      obtain ⟨hv,hq⟩ := (mem_filter.mp hd).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,G.shift_valid _ _ hv,?_⟩,?_⟩
      · rwa [shift_support]
      · rw [shift_support]
        simpa only [shift,add_zero]
    · intro c hc
      obtain ⟨hd,hp⟩ := mem_filter.mp hc
      obtain ⟨hv,hq⟩ := (mem_filter.mp hd).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,G.shift_valid _ _ hv,?_⟩,?_⟩
      · rwa [shift_support]
      · rw [shift_support]
        simpa only [shift,neg_add_cancel]
    · intro c _
      funext j
      simp [shift]
    · intro c _
      funext j
      simp [shift]
  have unique (c : Tour I) (hc : c ∈ G.directed Q) :
      ∑ i : Fin 5, (if P (support c) (c i).1 then 1 else 0) = (1:ℕ) := by
    obtain ⟨x,⟨hx,hp⟩,hu'⟩ := hu c hc
    obtain ⟨j,_,hj⟩ := mem_image.mp hx
    rw [sum_eq_single_of_mem j (mem_univ j),hj,ite_eq_left hp]
    intro k _ hkj
    apply ite_eq_right
    intro hk
    exact hkj ((mem_filter.mp hc).2.1.1
      ((hu' _ ⟨onSupport c k,hk⟩).trans hj.symm))
  have hsum : ∑ i, #(B i) = #(G.directed Q) := by
    simp only [B,card_filter]
    rw [sum_comm, sum_const_nat (m := 1) unique, Nat.mul_one]
  simpa only [equal,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using hsum.symm

theorem minimum_count (Q : Finset I → Prop) :
    #(G.directed Q) = 5 * #(G.anchored Q atMin) := by
  apply G.anchor_count
  intro c _
  have hn : (support c).Nonempty := ⟨_,onSupport c 0⟩
  refine ⟨(support c).min' hn,⟨min'_mem _ hn,fun _ hy => min'_le _ _ hy⟩,?_⟩
  intro x hx
  exact le_antisymm (hx.2 _ (min'_mem _ hn)) (min'_le _ _ hx.1)

theorem forget_direction (Q : Finset I → Prop) :
    #(G.anchored Q atMin) = 2 * #(G.pentagons.items.filter (fun c => Q (support c))) := by
  let M := G.anchored Q atMin
  have turn : ∀ c ∈ M, flip c ∈ M ∧ (forward (flip c) ↔ ¬forward c) := by
    intro c hc
    obtain ⟨hd,hp⟩ := mem_filter.mp hc
    obtain ⟨hv,hq⟩ := (mem_filter.mp hd).2
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,G.flip_valid _ hv,?_⟩,?_⟩,?_⟩
    · rwa [flip_support]
    · rw [flip_support]
      exact hp
    · change (c 4).1 < (c 1).1 ↔ ¬(c 1).1 < (c 4).1
      have hn : (c 1).1 ≠ (c 4).1 := hv.1.ne (by decide)
      exact ⟨fun h => not_lt.mpr h.le, fun h => lt_of_le_of_ne (not_lt.mp h) hn.symm⟩
  have hf : #(M.filter forward) = #(M.filter (fun c => ¬forward c)) := by
    apply card_nbij' flip flip
    · intro c hc
      obtain ⟨h,k⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨(turn c h).1,fun l => (turn c h).2.mp l k⟩
    · intro c hc
      obtain ⟨h,k⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨(turn c h).1,(turn c h).2.mpr k⟩
    · intro c _; funext i; simp [flip]
    · intro c _; funext i; simp [flip]
  have he : G.pentagons.items.filter (fun c => Q (support c)) = M.filter forward := by
    ext c
    simp only [pentagons,M,anchored,directed,mem_filter]
    tauto
  rw [he, two_mul, hf]
  have h := card_filter_add_card_filter_not (s := M) forward
  rw [hf] at h
  exact h.symm


/-- Rooted tours whose other four positions are exactly A. -/
def paths (A : Finset I) := G.anchored (A ⊆ ·) (fun _ i => i ∉ A)


theorem mem_dir {c : Tour I} {Q : Finset I → Prop} :
    c ∈ G.directed Q ↔ G.valid c ∧ Q (support c) := by
  simp [directed]

theorem mem_paths {A : Finset I} {c : Tour I} :
    c ∈ G.paths A ↔ G.valid c ∧ A ⊆ support c ∧ (c 0).1 ∉ A := by
  simp [paths,anchored,mem_dir,and_assoc]

theorem path_count (A : Finset I) (ha : #A = 4) :
    #(G.directed (A ⊆ ·)) = 5 * #(G.paths A) := by
  apply G.anchor_count
  intro c hc
  obtain ⟨hv,hs⟩ := G.mem_dir.mp hc
  obtain ⟨j,hj⟩ := card_eq_one.mp (show #(support c \ A) = 1 by
    rw [card_sdiff_of_subset hs,G.supportSize hv,ha])
  simp only [← mem_sdiff,hj,mem_singleton]
  exact ⟨j,rfl,fun _ h => h⟩

theorem path_positions {A : Finset I} (ha : #A = 4) {c : Tour I} (hc : c ∈ G.paths A)
    (i : Fin 4) : (c i.succ).1 ∈ A := by
  obtain ⟨hv,hs,h0⟩ := G.mem_paths.mp hc
  have he : A = (support c).erase (c 0).1 := by
    apply eq_of_subset_of_card_le (subset_erase.mpr ⟨hs,h0⟩)
    rw [card_erase_of_mem (onSupport c 0),G.supportSize hv,ha]
  rw [he]
  exact mem_erase.mpr ⟨hv.1.ne i.succ_ne_zero,onSupport c _⟩

def positions {A : Finset I} (ha : #A = 4) (c : ↥(G.paths A)) : Fin 4 ≃ ↥A :=
  Equiv.ofBijective (fun i => ⟨(c.val i.succ).1, G.path_positions ha c.property i⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun i j hij => ?_,by rw [Fintype.card_fin,Fintype.card_coe,ha]⟩
    have hv := (G.mem_paths.mp c.property).1
    exact Fin.succ_inj.mp (hv.1 (congrArg Subtype.val hij)))

def encode {A : Finset I} (ha : #A = 4) (c : ↥(G.paths A)) : (Fin 4 ≃ ↥A) × Fin 56 :=
  (G.positions ha c,(c.val 1).2)

omit [Fintype I] [LinearOrder I] in
theorem along {x y z : Leaf I} (h : G.adj x y) (h' : G.adj x z) (e : y.1 = z.1) :
    y = z := (G.matching x _ (G.diff h')).unique ⟨e,h⟩ ⟨rfl,h'⟩

omit [Fintype I] [LinearOrder I] in
theorem only {x y z z' : Leaf I} (d : x.1 ≠ y.1)
    (hx : G.adj x z) (hy : G.adj y z) (hx' : G.adj x z') (hy' : G.adj y z') :
    z = z' :=
  (G.close d (G.clean (G.symm hx) (G.symm hy))).unique ⟨hx,hy⟩ ⟨hx',hy'⟩

theorem encode_injective {A : Finset I} (ha : #A = 4) :
    Function.Injective (G.encode ha) := by
  rintro ⟨c,hc⟩ ⟨d,hd⟩ h
  have hv := (G.mem_paths.mp hc).1
  have hw := (G.mem_paths.mp hd).1
  have hp (i : Fin 4) : (c i.succ).1 = (d i.succ).1 :=
    congrArg (fun z => (z.1 i).val) h
  have h1 : c 1 = d 1 := Prod.ext (hp 0) (congrArg (fun z : (Fin 4 ≃ ↥A) × Fin 56 => z.2) h)
  have h2 : c 2 = d 2 := G.along (hv.2 1) (h1.symm ▸ hw.2 1) (hp 1)
  have h3 : c 3 = d 3 := G.along (hv.2 2) (h2.symm ▸ hw.2 2) (hp 2)
  have h4 : c 4 = d 4 := G.along (hv.2 3) (h3.symm ▸ hw.2 3) (hp 3)
  have h0 : c 0 = d 0 := G.only (hv.1.ne (show (1:Fin 5) ≠ 4 by decide))
    (G.symm (hv.2 0)) (hv.2 4) (h1.symm ▸ G.symm (hw.2 0)) (h4.symm ▸ hw.2 4)
  apply Subtype.ext
  change c = d
  funext i
  fin_cases i <;> assumption

omit [Fintype I] [LinearOrder I] in
theorem close_path {x y z w : Leaf I} (h1 : G.adj x y) (h2 : G.adj y z) (h3 : G.adj z w)
    (hxz : x.1 ≠ z.1) (hxw : x.1 ≠ w.1) (hyw : y.1 ≠ w.1) :
    ∃ u, G.adj x u ∧ G.adj w u ∧ u.1 ≠ y.1 ∧ u.1 ≠ z.1 := by
  have no : ¬ G.adj x w := by
    intro h
    exact hyw (congrArg Prod.fst (G.only hxz h1 (G.symm h2) h h3))
  obtain ⟨u,⟨hx,hw⟩,_⟩ := G.close hxw no
  refine ⟨u,hx,hw,?_,?_⟩
  · intro h
    have e := G.along hx h1 h
    exact G.clean (G.symm h2) h3 (e ▸ G.symm hw)
  · intro h
    have e := G.along hw (G.symm h3) h
    exact G.clean (G.symm h1) h2 (e ▸ hx)

private def seq5 (u x y z w : Leaf I) : Tour I
  | 0 => u
  | 1 => x
  | 2 => y
  | 3 => z
  | _ => w

theorem encode_surjective {A : Finset I} (ha : #A = 4) :
    Function.Surjective (G.encode ha) := by
  rintro ⟨p,l⟩
  let f : Fin 4 → I := fun i => (p i).val
  have inj : Function.Injective f := fun _ _ h => p.injective (Subtype.ext h)
  let x : Leaf I := (f 0,l)
  obtain ⟨y,⟨ey,h1⟩,_⟩ := G.matching x (f 1) (inj.ne (by decide : (0:Fin 4) ≠ 1))
  obtain ⟨z,⟨ez,h2⟩,_⟩ := G.matching y (f 2) (by rw [ey]; exact inj.ne (by decide))
  obtain ⟨w,⟨ew,h3⟩,_⟩ := G.matching z (f 3) (by rw [ez]; exact inj.ne (by decide))
  have ex : x.1 = f 0 := rfl
  obtain ⟨u,hx,hw,huy,huz⟩ := G.close_path h1 h2 h3
    (by rw [ex,ez]; exact inj.ne (by decide)) (by rw [ex,ew]; exact inj.ne (by decide))
    (by rw [ey,ew]; exact inj.ne (by decide))
  let c := seq5 u x y z w
  have eq (i : Fin 4) : (c i.succ).1 = f i := by fin_cases i <;> assumption
  have hout : u.1 ∉ A := by
    intro hu
    obtain ⟨i,hi⟩ := p.surjective ⟨u.1,hu⟩
    have hh : u.1 = (c i.succ).1 := (congrArg Subtype.val hi).symm.trans (eq i).symm
    fin_cases i
    · exact G.diff hx hh.symm
    · exact huy hh
    · exact huz hh
    · exact G.diff hw hh.symm
  have hall : A ⊆ support c := by
    intro a aA
    obtain ⟨i,hi⟩ := p.surjective ⟨a,aA⟩
    exact mem_image.mpr ⟨i.succ,mem_univ _,(eq i).trans (congrArg Subtype.val hi)⟩
  have hv : G.valid c := by
    have hinj : Function.Injective (fun i => (c i).1) := by
      have hc : #(support c) = 5 := by
        have hs := card_le_card (insert_subset (show u.1 ∈ support c from onSupport c 0) hall)
        rw [card_insert_of_notMem hout,ha] at hs
        exact le_antisymm ((card_image_le).trans (by simp)) hs
      exact fun i j h => (card_image_iff.mp (show #(support c) = #(univ : Finset (Fin 5)) by
        rw [hc]; simp)) (mem_univ i) (mem_univ j) h
    refine ⟨hinj,fun i => ?_⟩
    fin_cases i
    · exact G.symm hx
    · exact h1
    · exact h2
    · exact h3
    · exact hw
  have hc : c ∈ G.paths A := G.mem_paths.mpr ⟨hv,hall,hout⟩
  refine ⟨⟨c,hc⟩,Prod.ext ?_ rfl⟩
  exact Equiv.ext (fun i => Subtype.ext (eq i))

theorem through_four (A : Finset I) (ha : #A = 4) : #(G.paths A) = 1344 := by
  let e := Equiv.ofBijective _ (show Function.Bijective (G.encode ha) from
    ⟨G.encode_injective ha,G.encode_surjective ha⟩)
  have p := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans ha)).symm
  rw [card_eq_of_equiv_fintype e,Fintype.card_prod,Fintype.card_equiv p,
    Fintype.card_fin,Fintype.card_fin]
  decide

theorem directed_count (Q : Finset I → Prop) [DecidablePred Q] :
    #(G.directed Q) = 10 * #(G.pentagons.items.filter (fun c => Q (support c))) := by
  rw [G.minimum_count, G.forget_direction, ← mul_assoc]
  congr 2
  ext c
  simp only [mem_filter]

/-- Four-position identity, including the multiplicity from both path directions. -/
theorem design : G.pentagons.Design := by
  intro A ha
  rw [sum_boole]
  have h := G.path_count A ha
  rw [G.through_four A ha, G.directed_count] at h
  change ((G.pentagons.items.filter (fun c => A ⊆ support c)).card : ℤ) = 672
  omega

end Fibres
end
end MooreWindows
