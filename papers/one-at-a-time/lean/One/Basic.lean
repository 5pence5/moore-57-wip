import Kept.Graph

/-!
# Restoring erased vertices one at a time

`S` is the set of vertices that are kept. `Rebuilds G k S` says that the graph on `S` determines the
whole Moore graph: any copy of it inside a Moore graph `H` of the same degree extends to an
isomorphism of `G` onto `H`. A kept vertex `u` with exactly one erased neighbour `x` brings `x` back
(`zip`). A kept vertex with `j` erased neighbours brings all of them back when the sets of kept
neighbours are large enough to be told apart (`split`).
-/

namespace One

open Finset Kept
open scoped Classical

universe u
variable {V W : Type u} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

/-- `f` copies the graph on `S` into `H`. -/
structure Copy (G : SimpleGraph V) (H : SimpleGraph W) (S : Finset V) (f : V → W) : Prop where
  inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y
  adj : ∀ x ∈ S, ∀ y ∈ S, (G.Adj x y ↔ H.Adj (f x) (f y))

/-- The graph on `S` determines the Moore graph. -/
def Rebuilds (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop :=
  ∀ (W : Type u) [Fintype W] (H : SimpleGraph W), Moore H k → ∀ f : V → W, Copy G H S f →
    ∃ ψ : G ≃g H, ∀ x ∈ S, ψ x = f x

/-- neighbours outside `S` -/
noncomputable def out (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V := {x | G.Adj v x ∧ x ∉ S}

theorem mem_out {S : Finset V} {v x : V} : x ∈ out G S v ↔ G.Adj v x ∧ x ∉ S := by simp [out]

theorem card_out (hG : Moore G k) (S : Finset V) (v : V) : #(out G S v) + #{x ∈ S | G.Adj v x} = k := by
  rw [← hG.deg v, ← card_filter_add_card_filter_not (s := {x | G.Adj v x}) (· ∉ S)]
  congr 2
  · ext; simp [out]
  · ext; simp [and_comm]

/-- a copied vertex has as many neighbours outside the copy -/
theorem Copy.card_out {S : Finset V} {f : V → W} (h : Copy G H S f) (hG : Moore G k) (hH : Moore H k)
    {v : V} (hv : v ∈ S) : #(out H (S.image f) (f v)) = #(out G S v) := by
  have e1 := One.card_out hG S v
  have e2 := One.card_out hH (S.image f) (f v)
  have : #{x ∈ S.image f | H.Adj (f v) x} = #{x ∈ S | G.Adj v x} := by
    rw [filter_image, card_image_of_injOn]
    · congr 1; ext x; simp only [mem_filter]
      exact ⟨fun h1 => ⟨h1.1, (h.adj v hv x h1.1).2 h1.2⟩, fun h1 => ⟨h1.1, (h.adj v hv x h1.1).1 h1.2⟩⟩
    · intro x hx y hy e
      exact h.inj x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 e
  omega

/-- two kept vertices that share an erased neighbour still do in the copy -/
theorem Copy.share {S : Finset V} {f : V → W} (h : Copy G H S f) (hG : Moore G k) (hH : Moore H k)
    {v w x : V} (hv : v ∈ S) (hw : w ∈ S) (hvw : v ≠ w) (hx : x ∉ S) (h1 : G.Adj v x) (h2 : G.Adj w x) :
    ∃ y ∈ out H (S.image f) (f v), H.Adj (f w) y := by
  have n1 : ¬ H.Adj (f v) (f w) := fun c => hG.tri v x w h1 h2.symm ((h.adj v hv w hw).2 c)
  obtain ⟨y, y1, y2⟩ := hH.diam _ _ (fun e => hvw (h.inj v hv w hw e)) n1
  refine ⟨y, mem_out.2 ⟨y1, fun hy => ?_⟩, y2.symm⟩
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
  have := hG.quad v w x z h1 h2.symm ((h.adj v hv z hz).2 y1) ((h.adj z hz w hw).2 y2)
  exact this.elim hvw fun e => hx (e ▸ hz)

theorem Copy.share' {S : Finset V} {f : V → W} (h : Copy G H S f) (hG : Moore G k) (hH : Moore H k)
    {v w : V} {y : W} (hv : v ∈ S) (hw : w ∈ S) (hvw : v ≠ w) (hy : y ∉ S.image f) (h1 : H.Adj (f v) y)
    (h2 : H.Adj (f w) y) : ∃ x ∈ out G S v, G.Adj w x := by
  have n1 : ¬ G.Adj v w := fun c => hH.tri _ y _ h1 h2.symm ((h.adj v hv w hw).1 c)
  obtain ⟨x, x1, x2⟩ := hG.diam _ _ hvw n1
  refine ⟨x, mem_out.2 ⟨x1, fun hx => ?_⟩, x2.symm⟩
  have := hH.quad _ _ y (f x) h1 h2.symm ((h.adj v hv x hx).1 x1) ((h.adj x hx w hw).1 x2)
  exact this.elim (fun e => hvw (h.inj v hv w hw e)) fun e => hy (e ▸ mem_image_of_mem f hx)

theorem rebuilds_univ [Nonempty V] (hG : Moore G k) : Rebuilds G k (univ : Finset V) := by
  intro W _ H hH f h
  obtain ⟨u⟩ := ‹Nonempty V›
  have cl : ∀ v y, H.Adj (f v) y → ∃ w, f w = y := by
    intro v y hy
    by_contra n
    have c := h.card_out hG hH (mem_univ v)
    have e : out G univ v = ∅ := by ext; simp [out]
    rw [e, card_empty, card_eq_zero] at c
    have : y ∈ out H (univ.image f) (f v) := mem_out.2 ⟨hy, fun c => n (by simpa using c)⟩
    rw [c] at this; simp at this
  have sur : Function.Surjective f := by
    intro y
    by_cases e : f u = y
    · exact ⟨u, e⟩
    by_cases a : H.Adj (f u) y
    · exact cl u y a
    · obtain ⟨z, z1, z2⟩ := hH.diam _ _ e a
      obtain ⟨w, rfl⟩ := cl u z z1
      exact cl w y z2
  exact ⟨⟨Equiv.ofBijective f ⟨fun x y e => h.inj x (mem_univ _) y (mem_univ _) e, sur⟩,
    fun {x y} => (h.adj x (mem_univ _) y (mem_univ _)).symm⟩, fun _ _ => rfl⟩

/-- Adding the erased neighbours `J` of `u`, matched by `σ`, to a copy. -/
theorem Copy.extend {S : Finset V} {f : V → W} (h : Copy G H S f) (hG : Moore G k) (hH : Moore H k)
    {u : V} (hu : u ∈ S) (σ : V → W) (σm : ∀ x ∈ out G S u, σ x ∈ out H (S.image f) (f u))
    (σi : ∀ x ∈ out G S u, ∀ y ∈ out G S u, σ x = σ y → x = y)
    (σa : ∀ x ∈ out G S u, ∀ w ∈ S, w ≠ u → (G.Adj w x ↔ H.Adj (f w) (σ x))) :
    Copy G H (S ∪ out G S u) fun v => if v ∈ S then f v else σ v := by
  have A : ∀ x ∈ out G S u, ∀ w ∈ S, (G.Adj w x ↔ H.Adj (f w) (σ x)) := by
    intro x hx w hw
    by_cases e : w = u
    · subst e; exact iff_of_true (mem_out.1 hx).1 (mem_out.1 (σm x hx)).1
    · exact σa x hx w hw e
  have D : ∀ x ∈ out G S u, ∀ w ∈ S, f w ≠ σ x := fun x hx w hw e =>
    (mem_out.1 (σm x hx)).2 (e ▸ mem_image_of_mem f hw)
  constructor
  · intro x hx y hy e
    by_cases x1 : x ∈ S <;> by_cases y1 : y ∈ S <;> simp only [x1, y1, ite_true, ite_false] at e
    · exact h.inj x x1 y y1 e
    · exact (D y ((mem_union.1 hy).resolve_left y1) x x1 e).elim
    · exact (D x ((mem_union.1 hx).resolve_left x1) y y1 e.symm).elim
    · exact σi x ((mem_union.1 hx).resolve_left x1) y ((mem_union.1 hy).resolve_left y1) e
  · intro x hx y hy
    by_cases x1 : x ∈ S <;> by_cases y1 : y ∈ S <;> simp only [x1, y1, ite_true, ite_false]
    · exact h.adj x x1 y y1
    · exact A y ((mem_union.1 hy).resolve_left y1) x x1
    · rw [G.adj_comm, H.adj_comm]; exact A x ((mem_union.1 hx).resolve_left x1) y y1
    · have hx' := (mem_union.1 hx).resolve_left x1
      have hy' := (mem_union.1 hy).resolve_left y1
      exact iff_of_false (hG.tri x u y (mem_out.1 hx').1.symm (mem_out.1 hy').1)
        (hH.tri _ (f u) _ (mem_out.1 (σm x hx')).1.symm (mem_out.1 (σm y hy')).1)

theorem Rebuilds.of_extend (hG : Moore G k) {S : Finset V} {u : V} (hu : u ∈ S)
    (hr : Rebuilds G k (S ∪ out G S u))
    (key : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W), Moore H k → ∀ f : V → W, Copy G H S f →
      ∃ σ : V → W, (∀ x ∈ out G S u, σ x ∈ out H (S.image f) (f u)) ∧
        (∀ x ∈ out G S u, ∀ y ∈ out G S u, σ x = σ y → x = y) ∧
        ∀ x ∈ out G S u, ∀ w ∈ S, w ≠ u → (G.Adj w x ↔ H.Adj (f w) (σ x))) : Rebuilds G k S := by
  intro W _ H hH f h
  obtain ⟨σ, s1, s2, s3⟩ := key W H hH f h
  obtain ⟨ψ, hψ⟩ := hr W H hH _ (h.extend hG hH hu σ s1 s2 s3)
  exact ⟨ψ, fun x hx => by rw [hψ x (mem_union_left _ hx), ite_eq_left hx]⟩

/-- **One erased vertex comes back.** If `x` is the only erased neighbour of the kept vertex `u`,
it is enough that the graph with `x` put back determines everything. -/
theorem Rebuilds.zip (hG : Moore G k) {S : Finset V} {u x : V} (hu : u ∈ S) (hx : out G S u = {x})
    (hr : Rebuilds G k (insert x S)) : Rebuilds G k S := by
  refine .of_extend hG hu (by rwa [hx, union_comm, ← insert_eq]) fun W _ H hH f h => ?_
  have c := h.card_out hG hH hu
  rw [hx, card_singleton, card_eq_one] at c
  obtain ⟨y, hy⟩ := c
  have hxo : x ∈ out G S u := by simp [hx]
  have hyo : y ∈ out H (S.image f) (f u) := by simp [hy]
  refine ⟨fun _ => y, fun _ _ => hyo, fun a ha b hb _ => ?_, fun z hz w hw hwu => ?_⟩
  · rw [hx, mem_singleton] at ha hb; rw [ha, hb]
  · rw [hx, mem_singleton] at hz; subst hz
    constructor
    · intro c
      obtain ⟨y', h1, h2⟩ := h.share hG hH hu hw (Ne.symm hwu) (mem_out.1 hxo).2 (mem_out.1 hxo).1 c
      rw [hy, mem_singleton] at h1; exact h1 ▸ h2
    · intro c
      obtain ⟨y', h1, h2⟩ := h.share' hG hH hu hw (Ne.symm hwu) (mem_out.1 hyo).2 (mem_out.1 hyo).1 c
      rw [hx, mem_singleton] at h1; exact h1 ▸ h2

/-- **Several erased vertices come back together.** Let `c` bound the number of further erased
neighbours of each kept vertex that shares an erased neighbour with `u`. If each erased neighbour
of `u` has more than `c` times as many kept neighbours (besides `u`) as `u` has erased ones,
then the kept graph shows which kept vertices belong to the same erased neighbour of `u`. -/
theorem Rebuilds.split (hG : Moore G k) {S : Finset V} {u : V} (c : ℕ) (hu : u ∈ S)
    (h1 : ∀ x ∈ out G S u, ∀ w ∈ S, w ≠ u → G.Adj w x → #(out G S w) ≤ c + 1)
    (h2 : ∀ x ∈ out G S u, #(out G S u) * c < #{w ∈ S | w ≠ u ∧ G.Adj w x})
    (hr : Rebuilds G k (S ∪ out G S u)) : Rebuilds G k S := by
  refine .of_extend hG hu hr fun W _ H hH f h => ?_
  haveI : Nonempty W := ⟨f u⟩
  set J := out G S u with hJ
  set J' := out H (S.image f) (f u) with hJ'
  have hc : #J' = #J := h.card_out hG hH hu
  let A : V → Finset V := fun x => {w ∈ S | w ≠ u ∧ G.Adj w x}
  let B : W → Finset V := fun y => {w ∈ S | w ≠ u ∧ H.Adj (f w) y}
  have mA : ∀ x w, w ∈ A x ↔ w ∈ S ∧ w ≠ u ∧ G.Adj w x := fun x w => by simp [A]
  have mB : ∀ y w, w ∈ B y ↔ w ∈ S ∧ w ≠ u ∧ H.Adj (f w) y := fun y w => by simp [B]
  have uniq : ∀ x ∈ J, ∀ x' ∈ J, ∀ w ∈ A x, w ∈ A x' → x = x' := by
    intro x hx x' hx' w hw hw'
    rw [mA] at hw hw'
    exact (hG.quad u w x x' (mem_out.1 hx).1 hw.2.2.symm (mem_out.1 hx').1 hw'.2.2.symm).resolve_left
      (Ne.symm hw.2.1)
  have toB : ∀ x ∈ J, ∀ w ∈ A x, ∃ y ∈ J', w ∈ B y := by
    intro x hx w hw
    rw [mA] at hw
    obtain ⟨y, y1, y2⟩ := h.share hG hH hu hw.1 (Ne.symm hw.2.1) (mem_out.1 hx).2 (mem_out.1 hx).1 hw.2.2
    exact ⟨y, y1, (mB _ _).2 ⟨hw.1, hw.2.1, y2⟩⟩
  have toA : ∀ y ∈ J', ∀ w ∈ B y, ∃ x ∈ J, w ∈ A x := by
    intro y hy w hw
    rw [mB] at hw
    obtain ⟨x, y1, y2⟩ := h.share' hG hH hu hw.1 (Ne.symm hw.2.1) (mem_out.1 hy).2 (mem_out.1 hy).1 hw.2.2
    exact ⟨x, y1, (mA _ _).2 ⟨hw.1, hw.2.1, y2⟩⟩
  -- each `A x` shares more than `c` elements with some `B y`
  have pig : ∀ x ∈ J, ∃ y ∈ J', c < #(A x ∩ B y) := by
    intro x hx
    by_contra n; push Not at n
    have : #(A x) ≤ ∑ y ∈ J', #(A x ∩ B y) := by
      refine (card_le_card fun w hw => ?_).trans card_biUnion_le
      obtain ⟨y, hy, hw'⟩ := toB x hx w hw
      exact mem_biUnion.2 ⟨y, hy, mem_inter.2 ⟨hw, hw'⟩⟩
    have t := sum_le_card_nsmul J' _ c n
    rw [hc, smul_eq_mul] at t
    have := h2 x hx
    simp only [A] at *
    omega
  have sub : ∀ x ∈ J, ∀ y ∈ J', c < #(A x ∩ B y) → B y ⊆ A x := by
    intro x hx y hy hxy b hb
    by_contra hbA
    obtain ⟨z, hz, hbz⟩ := toA y hy b hb
    have b1 := (mB _ _).1 hb
    have b2 := (mA _ _).1 hbz
    have hzb : z ∈ out G S b := mem_out.2 ⟨b2.2.2, (mem_out.1 hz).2⟩
    have hzx : z ≠ x := by rintro rfl; exact hbA hbz
    have ex : ∀ a ∈ A x ∩ B y, ∃ t ∈ (out G S b).erase z, G.Adj a t := by
      intro a ha
      obtain ⟨a1, a2⟩ := mem_inter.1 ha
      have a3 := (mB _ _).1 a2
      have hab : b ≠ a := by rintro rfl; exact hbA a1
      obtain ⟨t, t1, t2⟩ := h.share' hG hH b1.1 a3.1 hab (mem_out.1 hy).2 b1.2.2 a3.2.2
      refine ⟨t, mem_erase.2 ⟨?_, t1⟩, t2⟩
      rintro rfl
      exact hzx (uniq t hz x hx a ((mA _ _).2 ⟨a3.1, a3.2.1, t2⟩) a1)
    choose! t t1 t2 using ex
    have inj : #(A x ∩ B y) ≤ #((out G S b).erase z) := by
      refine card_le_card_of_injOn t t1 fun a ha a' ha' e => ?_
      have p1 := (mA _ _).1 (mem_inter.1 ha).1
      have p2 := (mA _ _).1 (mem_inter.1 ha').1
      refine (hG.quad a a' (t a) x (t2 a ha) ?_ p1.2.2 p2.2.2.symm).resolve_right ?_
      · rw [e]; exact (t2 a' ha').symm
      · intro e'
        have := (mem_out.1 (mem_erase.1 (t1 a ha)).2)
        exact hbA ((mA _ _).2 ⟨b1.1, b1.2.1, e' ▸ this.1⟩)
    rw [card_erase_of_mem hzb] at inj
    have := h1 z hz b b1.1 b1.2.1 b2.2.2
    omega
  choose! σ s1 s2 using pig
  have s3 : ∀ x ∈ J, B (σ x) ⊆ A x := fun x hx => sub x hx _ (s1 x hx) (s2 x hx)
  have s4 : ∀ x ∈ J, ∀ y ∈ J, σ x = σ y → x = y := by
    intro x hx y hy e
    have : 0 < #(A x ∩ B (σ x)) := (Nat.zero_le _).trans_lt (s2 x hx)
    obtain ⟨w, hw⟩ := card_pos.1 this
    exact uniq x hx y hy w (mem_inter.1 hw).1 (s3 y hy (e ▸ (mem_inter.1 hw).2))
  refine ⟨σ, s1, s4, fun x hx w hw hwu => ⟨fun a => ?_, fun a => ((mA _ _).1 (s3 x hx ((mB _ _).2 ⟨hw, hwu, a⟩))).2.2⟩⟩
  have hwA := (mA x w).2 ⟨hw, hwu, a⟩
  obtain ⟨y, hy, hwB⟩ := toB x hx w hwA
  obtain ⟨x', hx', rfl⟩ := surj_on_of_inj_on_of_card_le (s := J) (t := J') (fun a _ => σ a) s1
    (fun a b ha hb e => s4 a ha b hb e) hc.le y hy
  rw [uniq x hx x' hx' w hwA (s3 x' hx' hwB)]
  exact ((mB _ _).1 hwB).2.2

end One
