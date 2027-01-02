import PetersenParity.Graph
/-! # Taking a pattern apart

`H` is a finite graph without triangles and four-cycles and `G` is a Moore graph of degree `k`.
Two rules show that `H` is an induced subgraph of `G` once a smaller graph is. -/
set_option linter.unusedSectionVars false
namespace PetersenParity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}

/-- `H` is an induced subgraph of `G`. -/
def Occ (G : SimpleGraph V) {W : Type*} (H : SimpleGraph W) : Prop := Nonempty (H ↪g G)

/-- No triangles and no four-cycles. -/
structure Girth5 {W : Type*} (H : SimpleGraph W) : Prop where
  tri : ∀ {x y z}, H.Adj x y → H.Adj y z → H.Adj z x → False
  uniq : ∀ {p q w w'}, p ≠ q → H.Adj w p → H.Adj w q → H.Adj w' p → H.Adj w' q → w = w'

/-- Distance two or three. -/
def Near (H : SimpleGraph W) (x y : W) : Prop :=
  (∃ w, H.Adj w x ∧ H.Adj w y) ∨ ∃ p q, H.Adj x p ∧ H.Adj p q ∧ H.Adj q y ∧ x ≠ q ∧ p ≠ y

theorem Moore.girth5 (hG : Moore G k) : Girth5 G := ⟨hG.tri, hG.uniq⟩

/-- A map that preserves edges is injective and induced if it is so on pairs that are not near. -/
theorem Girth5.occ {V : Type*} {G : SimpleGraph V} (hG : Girth5 G) (f : W → V)
    (hE : ∀ x y, H.Adj x y → G.Adj (f x) (f y)) (hf : Function.Injective f)
    (hX : ∀ x y, x ≠ y → ¬ H.Adj x y → Near H x y ∨ ¬ G.Adj (f x) (f y)) : Occ G H := by
  refine ⟨⟨⟨f, hf⟩, ?_⟩⟩
  intro x y
  refine ⟨fun hxy => ?_, hE x y⟩
  by_contra hn
  have hxy : G.Adj (f x) (f y) := hxy
  rcases hX x y (by rintro rfl; exact G.irrefl hxy) hn with (⟨w, h1, h2⟩ | ⟨p, q, h1, h2, h3, h4, h5⟩) | h
  · exact hG.tri (hE _ _ h1) hxy (hE _ _ h2).symm
  · exact h5 (hf (hG.uniq (hf.ne h4) (hE _ _ h1).symm (hE _ _ h2) hxy.symm (hE _ _ h3).symm))
  · exact h hxy

namespace Moore
variable (hG : Moore G k)
include hG

/-- **First rule.** A point `v` with two neighbours `x`, `y` and within distance three of every point can be put back. -/
theorem put_back (hH : Girth5 H) {v x y : W} (xy : x ≠ y) (hx : H.Adj v x) (hy : H.Adj v y)
    (h2 : ∀ w, H.Adj v w → w = x ∨ w = y) (hn : ∀ w, w ≠ v → ¬ H.Adj v w → Near H v w)
    (h : Occ G (H.induce ({v}ᶜ : Set W))) : Occ G H := by
  obtain ⟨f⟩ := h
  have hxv : x ∈ ({v}ᶜ : Set W) := hx.ne'
  have hyv : y ∈ ({v}ᶜ : Set W) := hy.ne'
  have fa : ∀ a b (ha : a ∈ ({v}ᶜ : Set W)) (hb : b ∈ ({v}ᶜ : Set W)), G.Adj (f ⟨a, ha⟩) (f ⟨b, hb⟩) ↔ H.Adj a b :=
    fun a b ha hb => f.map_adj_iff
  have hne : f ⟨x, hxv⟩ ≠ f ⟨y, hyv⟩ := fun e => xy (congrArg Subtype.val (f.injective e))
  obtain ⟨z, z1, z2⟩ := hG.ex hne (fun e => hH.tri hx ((fa _ _ _ _).1 e) hy.symm)
  let F : W → V := fun w => if h : w = v then z else f ⟨w, h⟩
  have Fv : F v = z := dite_eq_left rfl
  have Fw : ∀ w (h : w ≠ v), F w = f ⟨w, h⟩ := fun w h => dite_eq_right h
  have hE : ∀ a b, H.Adj a b → G.Adj (F a) (F b) := by
    have key : ∀ b, H.Adj v b → G.Adj (F v) (F b) := by
      intro b hb
      rw [Fv, Fw b hb.ne']
      rcases h2 b hb with rfl | rfl
      · exact z1
      · exact z2
    intro a b hab
    by_cases ha : a = v
    · subst ha; exact key b hab
    by_cases hb : b = v
    · subst hb; exact (key a hab.symm).symm
    rw [Fw a ha, Fw b hb]; exact (fa _ _ _ _).2 hab
  have hz : ∀ w (h : w ≠ v), z ≠ f ⟨w, h⟩ := by
    rintro w h rfl
    exact h (hH.uniq xy ((fa _ _ _ _).1 z1) ((fa _ _ _ _).1 z2) hx hy)
  refine hG.girth5.occ F hE ?_ ?_
  · intro a b hab
    by_cases ha : a = v
    · by_cases hb : b = v
      · rw [ha, hb]
      · rw [ha, Fv, Fw b hb] at hab; exact absurd hab (hz b hb)
    · by_cases hb : b = v
      · rw [hb, Fv, Fw a ha] at hab; exact absurd hab.symm (hz a ha)
      · rw [Fw a ha, Fw b hb] at hab; exact congrArg Subtype.val (f.injective hab)
  · intro a b hab hn'
    by_cases ha : a = v
    · subst ha; exact Or.inl (hn b hab.symm hn')
    by_cases hb : b = v
    · subst hb
      refine Or.inl ?_
      rcases hn a hab (fun e => hn' e.symm) with ⟨w, h1, h2⟩ | ⟨p, q, h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨w, h2, h1⟩
      · exact Or.inr ⟨q, p, h3.symm, h2.symm, h1.symm, h5.symm, h4.symm⟩
    · refine Or.inr ?_
      rw [Fw a ha, Fw b hb]; exact fun e => hn' ((fa _ _ _ _).1 e)

/-- `p` is in `R` or has a neighbour in `R` besides `y`. -/
def Hit (G : SimpleGraph V) (R : Finset V) (y p : V) : Prop := p ∈ R ∨ ∃ r ∈ R, r ≠ y ∧ G.Adj p r

open Classical in
/-- Among distinct neighbours of `y`, fewer than `|R|` are hit. -/
theorem card_hit {ι : Type*} (R : Finset V) (Z : Finset ι) (g : ι → V) {y : V} (hy : y ∈ R) (hg : Set.InjOn g Z)
    (ha : ∀ z ∈ Z, G.Adj (g z) y) : (Z.filter fun z => Hit G R y (g z)).card ≤ R.card - 1 := by
  rw [← Finset.card_erase_of_mem hy]
  have key : ∀ z ∈ Z.filter (fun z => Hit G R y (g z)), ∃ r ∈ R.erase y, g z = r ∨ G.Adj (g z) r := by
    intro z hz
    obtain ⟨hz, h | ⟨r, h1, h2, h3⟩⟩ := Finset.mem_filter.1 hz
    · exact ⟨g z, Finset.mem_erase.2 ⟨(ha z hz).ne, h⟩, Or.inl rfl⟩
    · exact ⟨r, Finset.mem_erase.2 ⟨h2, h1⟩, Or.inr h3⟩
  have : Nonempty V := ⟨y⟩
  choose! ρ h1 h2 using key
  refine Finset.card_le_card_of_injOn ρ (fun z hz => h1 z hz) ?_
  intro z hz z' hz' e
  have hzZ := (Finset.mem_filter.1 hz).1
  have hzZ' := (Finset.mem_filter.1 hz').1
  have a := h2 z hz
  have a' := h2 z' hz'
  rw [← e] at a'
  have n : ρ z ≠ y := (Finset.mem_erase.1 (h1 z hz)).1
  refine hg hzZ hzZ' ?_
  rcases a with a | a <;> rcases a' with a' | a'
  · rw [a, a']
  · exact (hG.tri (a ▸ ha z hzZ) (ha z' hzZ').symm a').elim
  · exact (hG.tri (a' ▸ ha z' hzZ') (ha z hzZ).symm a).elim
  · exact hG.uniq n a (ha z hzZ) a' (ha z' hzZ')

omit hG in
theorem hit_of {R : Finset V} {y p r : V} (h : ¬ Hit G R y p) (hr : r ∈ R) (h' : G.Adj p r) : r = y := by
  by_contra e; exact h (Or.inr ⟨r, hr, e, h'⟩)

omit hG in
theorem nmem_of {R : Finset V} {y p : V} (h : ¬ Hit G R y p) : p ∉ R := fun e => h (Or.inl e)

/-- From points `g z` near `y` that miss `R`, pass to their common neighbours with `y'`. -/
theorem chain {ι : Type*} {R : Finset V} {Z : Set ι} {g : ι → V} {y y' : V} (_hy : y ∈ R) (hy' : y' ∈ R) (ne : y' ≠ y)
    (hn : ¬ G.Adj y y') (hg : Set.InjOn g Z) (ha : ∀ z ∈ Z, G.Adj (g z) y) (hh : ∀ z ∈ Z, ¬ Hit G R y (g z)) :
    Set.InjOn (fun z => hG.cn (g z) y') Z ∧
      ∀ z ∈ Z, G.Adj (hG.cn (g z) y') (g z) ∧ G.Adj (hG.cn (g z) y') y' := by
  have h1 : ∀ z ∈ Z, G.Adj (hG.cn (g z) y') (g z) ∧ G.Adj (hG.cn (g z) y') y' := fun z hz =>
    hG.cn_spec ⟨fun e => nmem_of (hh z hz) (e ▸ hy'), fun e => ne (hit_of (hh z hz) hy' e)⟩
  refine ⟨fun z hz z' hz' e => hg hz hz' ?_, h1⟩
  have a := h1 z hz
  have b := h1 z' hz'
  have e : hG.cn (g z) y' = hG.cn (g z') y' := e
  rw [← e] at b
  exact hG.uniq (p := y) (q := hG.cn (g z) y') (fun h => hn (h ▸ a.2)) (ha z hz) a.1.symm (ha z' hz') b.1.symm

/-- **Second rule.** `S` is a set of points of `H` around an edge `st`: each point of `S` is `s`, `t` or a neighbour of one
of them, and has exactly one neighbour `c x` outside `S`. If `H` without `S` occurs and
`|S| (|H| - |S| - 1) < k`, then `H` occurs. -/
theorem attach (hH : Girth5 H) (S : Finset W) (c : W → W) {s t : W} (hs : s ∈ S) (ht : t ∈ S) (st : H.Adj s t)
    (hS : ∀ x ∈ S, x = s ∨ x = t ∨ H.Adj x s ∨ H.Adj x t)
    (hc : ∀ x ∈ S, H.Adj x (c x) ∧ c x ∉ S) (hc' : ∀ x ∈ S, ∀ w, w ∉ S → H.Adj x w → w = c x)
    (hk : S.card * (Fintype.card W - S.card - 1) < k)
    (h : Occ G (H.induce ((S : Set W)ᶜ))) : Occ G H := by
  classical
  obtain ⟨f⟩ := h
  have hS' : ∀ {x}, x ∉ S → x ∈ ((S : Set W)ᶜ) := fun hx => by simpa using hx
  let f' : W → V := fun w => if h : w ∉ S then f ⟨w, hS' h⟩ else f ⟨c s, hS' (hc s hs).2⟩
  have f'e : ∀ w (h : w ∉ S), f' w = f ⟨w, hS' h⟩ := fun w h => dite_eq_left h
  have fa : ∀ a b, a ∉ S → b ∉ S → (G.Adj (f' a) (f' b) ↔ H.Adj a b) := fun a b ha hb => by
    rw [f'e a ha, f'e b hb]; exact f.map_adj_iff
  have fi : ∀ a b, a ∉ S → b ∉ S → f' a = f' b → a = b := fun a b ha hb e => by
    rw [f'e a ha, f'e b hb] at e; exact congrArg Subtype.val (f.injective e)
  let R : Finset V := (Sᶜ).image f'
  have fR : ∀ a, a ∉ S → f' a ∈ R := fun a ha => Finset.mem_image_of_mem _ (by simpa using ha)
  have cR : ∀ x ∈ S, f' (c x) ∈ R := fun x hx => fR _ (hc x hx).2
  have hR : R.card ≤ Fintype.card W - S.card := by
    rw [← Finset.card_compl]; exact Finset.card_image_le
  -- structure of `S`
  have T := @Girth5.tri _ _ hH
  have U := @Girth5.uniq _ _ hH
  have cne : ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → c x ≠ c y ∧ ¬ H.Adj (c x) (c y) := by
    intro x hx y hy xy
    have n1 : c x ≠ y := fun e => (hc x hx).2 (e ▸ hy)
    have n2 : c y ≠ x := fun e => (hc y hy).2 (e ▸ hx)
    refine ⟨fun e => T xy (e ▸ (hc y hy).1) (hc x hx).1.symm, fun e => ?_⟩
    exact n1 (U n2.symm (hc x hx).1.symm e xy.symm (hc y hy).1)
  -- the candidates
  let b : W → V := fun x => f' (c x)
  let gt : V → V := fun z => hG.cn z (b t)
  let g : W → V → V := fun x z => if x = s then z else if x = t then gt z else
    if H.Adj x s then hG.cn z (b x) else hG.cn (gt z) (b x)
  have tns : t ≠ s := st.ne'
  have gs : ∀ z, g s z = z := fun z => by simp [g]
  have gtt : ∀ z, g t z = gt z := fun z => by simp [g, tns]
  have gxs : ∀ x, H.Adj x s → x ≠ t → ∀ z, g x z = hG.cn z (b x) := fun x h h' z => by
    simp [g, h.ne, h', h]
  have gxt : ∀ x, H.Adj x t → x ≠ s → ∀ z, g x z = hG.cn (gt z) (b x) := fun x h h' z => by
    have : ¬ H.Adj x s := fun e => T e st h.symm
    simp [g, h.ne, h', this]
  let Z0 : Finset V := G.neighborFinset (b s)
  have hZ0 : Z0.card = k := by rw [G.card_neighborFinset_eq_degree]; exact hG.regular _
  have mZ0 : ∀ z, z ∈ Z0 ↔ G.Adj z (b s) := fun z => by rw [G.mem_neighborFinset, G.adj_comm]
  let Z1 : Finset V := Z0.filter fun z => ¬ Hit G R (b s) z
  let Z2 : Finset V := Z1.filter fun z => ¬ Hit G R (b t) (gt z)
  let D : W → Finset V := fun x => if x = s then Z0 else if x = t ∨ H.Adj x s then Z1 else Z2
  have bb : ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → b y ≠ b x ∧ ¬ G.Adj (b x) (b y) := fun x hx y hy xy =>
    ⟨fun e => (cne x hx y hy xy).1 (fi _ _ (hc y hy).2 (hc x hx).2 e).symm,
      fun e => (cne x hx y hy xy).2 ((fa _ _ (hc x hx).2 (hc y hy).2).1 e)⟩
  have m1 : ∀ z ∈ Z1, G.Adj z (b s) ∧ ¬ Hit G R (b s) z := fun z hz => by
    have := Finset.mem_filter.1 hz; exact ⟨(mZ0 z).1 this.1, this.2⟩
  have c1 : ∀ x ∈ S, H.Adj x s → Set.InjOn (fun z => hG.cn z (b x)) (Z1 : Set V) ∧
      ∀ z ∈ (Z1 : Set V), G.Adj (hG.cn z (b x)) z ∧ G.Adj (hG.cn z (b x)) (b x) := fun x hx xs =>
    hG.chain (g := fun z => z) (cR s hs) (cR x hx) (bb s hs x hx xs.symm).1 (bb s hs x hx xs.symm).2
      (fun _ _ _ _ e => e) (fun z hz => (m1 z hz).1) (fun z hz => (m1 z hz).2)
  have ct := c1 t ht st.symm
  have m2 : ∀ z ∈ Z2, z ∈ Z1 ∧ ¬ Hit G R (b t) (gt z) := fun z hz => Finset.mem_filter.1 hz
  have c2 : ∀ x ∈ S, H.Adj x t → Set.InjOn (fun z => hG.cn (gt z) (b x)) (Z2 : Set V) ∧
      ∀ z ∈ (Z2 : Set V), G.Adj (hG.cn (gt z) (b x)) (gt z) ∧ G.Adj (hG.cn (gt z) (b x)) (b x) := fun x hx xt =>
    hG.chain (g := gt) (cR t ht) (cR x hx) (bb t ht x hx xt.symm).1 (bb t ht x hx xt.symm).2
      (ct.1.mono fun z hz => (m2 z hz).1) (fun z hz => (ct.2 z (m2 z hz).1).2) (fun z hz => (m2 z hz).2)
  have hD : ∀ x ∈ S, Set.InjOn (g x) (D x : Set V) ∧ ∀ z ∈ D x, G.Adj (g x z) (b x) := by
    intro x hx
    by_cases h1 : x = s
    · subst h1
      have : g x = id := funext gs
      refine ⟨by rw [this]; exact Set.injOn_id _, fun z hz => ?_⟩
      rw [gs]; simpa [D, mZ0] using hz
    by_cases h2 : x = t
    · subst h2
      have e : g x = gt := funext gtt
      have e' : D x = Z1 := by simp [D, h1]
      rw [e, e']; exact ⟨ct.1, fun z hz => (ct.2 z hz).2⟩
    by_cases h3 : H.Adj x s
    · have e : g x = fun z => hG.cn z (b x) := funext (gxs x h3 h2)
      have e' : D x = Z1 := by simp [D, h1, h3]
      rw [e, e']; exact ⟨(c1 x hx h3).1, fun z hz => ((c1 x hx h3).2 z hz).2⟩
    · have h4 : H.Adj x t := by rcases hS x hx with h | h | h | h <;> [exact absurd h h1; exact absurd h h2; exact absurd h h3; exact h]
      have e : g x = fun z => hG.cn (gt z) (b x) := funext (gxt x h4 h1)
      have e' : D x = Z2 := by simp [D, h1, h2, h3]
      rw [e, e']; exact ⟨(c2 x hx h4).1, fun z hz => ((c2 x hx h4).2 z hz).2⟩
  let B : Finset V := S.biUnion fun x => (D x).filter fun z => Hit G R (b x) (g x z)
  have hB : B.card < Z0.card := by
    refine lt_of_le_of_lt (Finset.card_biUnion_le_card_mul _ _ (Fintype.card W - S.card - 1) fun x hx => ?_) (hZ0 ▸ hk)
    refine (hG.card_hit R (D x) (g x) (cR x hx) (hD x hx).1 (hD x hx).2).trans ?_
    omega
  obtain ⟨z, hz0, hzB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  have good : ∀ x ∈ S, z ∈ D x → ¬ Hit G R (b x) (g x z) := fun x hx h h' =>
    hzB (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨h, h'⟩⟩)
  have z1 : z ∈ Z1 := Finset.mem_filter.2 ⟨hz0, by
    have := good s hs (by simpa [D] using hz0); rwa [gs] at this⟩
  have z2 : z ∈ Z2 := Finset.mem_filter.2 ⟨z1, by
    have := good t ht (by simpa [D, tns] using z1); rwa [gtt] at this⟩
  have zD : ∀ x, z ∈ D x := fun x => by
    by_cases h1 : x = s
    · simpa [D, h1] using hz0
    by_cases h2 : x = t ∨ H.Adj x s
    · simpa [D, h1, h2] using z1
    · simpa [D, h1, h2] using z2
  let F : W → V := fun x => if x ∈ S then g x z else f' x
  have FS : ∀ x, x ∈ S → F x = g x z := fun x h => ite_eq_left h
  have Ff : ∀ x, x ∉ S → F x = f' x := fun x h => ite_eq_right h
  have Fb : ∀ x ∈ S, G.Adj (F x) (b x) := fun x hx => by rw [FS x hx]; exact (hD x hx).2 z (zD x)
  have Fg : ∀ x ∈ S, ¬ Hit G R (b x) (F x) := fun x hx => by rw [FS x hx]; exact good x hx (zD x)
  have Fst : G.Adj (F s) (F t) := by
    rw [FS s hs, FS t ht, gs, gtt]; exact (ct.2 z z1).1.symm
  have Fs : ∀ x ∈ S, H.Adj x s → G.Adj (F x) (F s) := fun x hx h => by
    by_cases h2 : x = t
    · rw [h2]; exact Fst.symm
    rw [FS s hs, FS x hx, gs, gxs x h h2]; exact ((c1 x hx h).2 z z1).1
  have Ft : ∀ x ∈ S, H.Adj x t → G.Adj (F x) (F t) := fun x hx h => by
    by_cases h2 : x = s
    · rw [h2]; exact Fst
    rw [FS t ht, FS x hx, gtt, gxt x h h2]; exact ((c2 x hx h).2 z z2).1
  have FSS : ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → G.Adj (F x) (F y) := by
    have key : ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → H.Adj x s → H.Adj y t → G.Adj (F x) (F y) := by
      intro x hx y hy xy h h'
      by_cases e : x = t
      · rw [e] at xy ⊢; exact (Ft y hy xy.symm).symm
      · by_cases hsy : s = y
        · subst hsy; exact Fs x hx xy
        exact absurd (U (p := s) (q := y) hsy h xy st.symm h'.symm) e
    intro x hx y hy xy
    rcases hS x hx with h | h | h | h
    · rw [h] at xy ⊢; exact (Fs y hy xy.symm).symm
    · rw [h] at xy ⊢; exact (Ft y hy xy.symm).symm
    · rcases hS y hy with h' | h' | h' | h'
      · rw [h'] at xy ⊢; exact Fs x hx xy
      · rw [h'] at xy ⊢; exact Ft x hx xy
      · exact (T xy h' h.symm).elim
      · exact key x hx y hy xy h h'
    · rcases hS y hy with h' | h' | h' | h'
      · rw [h'] at xy ⊢; exact Fs x hx xy
      · rw [h'] at xy ⊢; exact Ft x hx xy
      · exact (key y hy x hx xy.symm h' h).symm
      · exact (T xy h' h.symm).elim
  have FSf : ∀ x ∈ S, ∀ w, w ∉ S → (H.Adj x w → G.Adj (F x) (F w)) := fun x hx w hw h => by
    rw [Ff w hw, hc' x hx w hw h]; exact Fb x hx
  have hE : ∀ x y, H.Adj x y → G.Adj (F x) (F y) := by
    intro x y xy
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact FSS x hx y hy xy
    · exact FSf x hx y hy xy
    · exact (FSf y hy x hx xy.symm).symm
    · rw [Ff x hx, Ff y hy]; exact (fa x y hx hy).2 xy
  -- points of `S` are at distance at most three
  have near : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ H.Adj x y → Near H x y := by
    intro x hx y hy ne nxy
    rcases hS x hx with rfl | rfl | h | h <;> rcases hS y hy with rfl | rfl | h' | h'
    · exact absurd rfl ne
    · exact absurd st nxy
    · exact absurd h'.symm nxy
    · exact Or.inl ⟨t, st.symm, h'.symm⟩
    · exact absurd st.symm nxy
    · exact absurd rfl ne
    · exact Or.inl ⟨s, st, h'.symm⟩
    · exact absurd h'.symm nxy
    · exact absurd h nxy
    · exact Or.inl ⟨s, h.symm, st⟩
    · exact Or.inl ⟨s, h.symm, h'.symm⟩
    · by_cases e1 : x = t
      · subst e1; exact absurd h'.symm nxy
      by_cases e2 : y = s
      · subst e2; exact absurd h nxy
      exact Or.inr ⟨s, t, h, st, h'.symm, e1, fun e => e2 e.symm⟩
    · exact Or.inl ⟨t, h.symm, st.symm⟩
    · exact absurd h nxy
    · by_cases e1 : x = s
      · subst e1; exact absurd h'.symm nxy
      by_cases e2 : y = t
      · subst e2; exact absurd h nxy
      exact Or.inr ⟨t, s, h, st.symm, h'.symm, e1, fun e => e2 e.symm⟩
    · exact Or.inl ⟨t, h.symm, h'.symm⟩
  have inj : ∀ x ∈ S, ∀ y ∈ S, F x = F y → x = y := by
    intro x hx y hy e
    by_contra ne
    have cc : c x = c y := by
      have := hit_of (Fg x hx) (cR y hy) (e ▸ Fb y hy)
      exact (fi _ _ (hc y hy).2 (hc x hx).2 this).symm
    have a1 := (hc x hx).1
    have a2 := (hc y hy).1
    rw [← cc] at a2
    have N : ¬ H.Adj x y := fun xy => T xy a2 a1.symm
    have C : ∀ u ∈ S, H.Adj x u → H.Adj y u → False := fun u hu e1 e2 =>
      (hc x hx).2 (U ne e1.symm e2.symm a1.symm a2.symm ▸ hu)
    rcases hS x hx with h | h | h | h <;> rcases hS y hy with h' | h' | h' | h'
    · exact ne (h.trans h'.symm)
    · exact N (h ▸ h' ▸ st)
    · exact N (h ▸ h'.symm)
    · exact C t ht (h ▸ st) h'
    · exact N (h ▸ h' ▸ st.symm)
    · exact ne (h.trans h'.symm)
    · exact C s hs (h ▸ st.symm) h'
    · exact N (h ▸ h'.symm)
    · exact N (h' ▸ h)
    · exact C s hs h (h' ▸ st.symm)
    · exact C s hs h h'
    · exact hG.tri (Fs x hx h) Fst (e ▸ (Ft y hy h').symm)
    · exact C t ht h (h' ▸ st)
    · exact N (h' ▸ h)
    · exact hG.tri (Ft x hx h) Fst.symm (e ▸ (Fs y hy h').symm)
    · exact C t ht h h'
  refine hG.girth5.occ F hE ?_ ?_
  · intro x y e
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact inj x hx y hy e
    · exact absurd (fR y hy) (by rw [← Ff y hy, ← e]; exact nmem_of (Fg x hx))
    · exact absurd (fR x hx) (by rw [← Ff x hx, e]; exact nmem_of (Fg y hy))
    · rw [Ff x hx, Ff y hy] at e; exact fi x y hx hy e
  · intro x y ne nxy
    have key : ∀ x ∈ S, ∀ w, w ∉ S → ¬ H.Adj x w → ¬ G.Adj (F x) (F w) := fun x hx w hw h h' => by
      rw [Ff w hw] at h'
      have := fi _ _ hw (hc x hx).2 (hit_of (Fg x hx) (fR w hw) h')
      exact h (this ▸ (hc x hx).1)
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact Or.inl (near x hx y hy ne nxy)
    · exact Or.inr (key x hx y hy nxy)
    · exact Or.inr fun e => key y hy x hx (fun e => nxy e.symm) e.symm
    · rw [Ff x hx, Ff y hy]; exact Or.inr fun e => nxy ((fa x y hx hy).1 e)
end Moore
end PetersenParity
