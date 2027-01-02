import Plane

/-!
# Translations from Desargues configurations

`l` is the line at infinity. `dr l x y` is the direction of the line `x y`. A prism consists of
two triangles `p q r` and `p' q' r'` with `p p'`, `q q'`, `r r'` parallel, `p q` parallel to `p' q'` and
`p r` parallel to `p' r'`. Then `q r` is parallel to `q' r'` if four configurations close.
-/

open Finset Classical Configuration Configuration.ProjectivePlane

namespace DesarguesGap

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- the direction of a line `x y` -/
noncomputable def dr (l : L) (x y : P) : P := mt P (jn L x y) l

section
variable {l : L} {x y z w w' : P}

lemma dr_l (hx : x ∉ l) (h : x ≠ y) : dr l x y ∈ l := mr (nel (jl h) hx)
lemma dr_jn (hx : x ∉ l) (h : x ≠ y) : dr l x y ∈ jn L x y := ml (nel (jl h) hx)
lemma jn_comm' (h : x ≠ y) : jn L x y = jn L y x := jeq h (jr h.symm) (jl h.symm)
lemma dr_comm (h : x ≠ y) : dr l x y = dr l y x := by rw [dr, dr, jn_comm' h]

/-- a line through `x` and `y` and a point of `l` gives the direction -/
lemma dr_eq {m : L} (hx : x ∉ l) (h : x ≠ y) (h1 : x ∈ m) (h2 : y ∈ m) (hw : w ∈ l) (h3 : w ∈ m) :
    dr l x y = w := by
  rw [dr, jeq h h1 h2]; exact meq (nel h1 hx) h3 hw

lemma dr_mem {m : L} (hx : x ∉ l) (h : x ≠ y) (h1 : x ∈ m) (h2 : y ∈ m) : dr l x y ∈ m := by
  rw [← jeq (L := L) h h1 h2]; exact dr_jn hx h

/-- the third point of a line with a given direction -/
lemma mem_of_dr {m : L} (hx : x ∉ l) (h : x ≠ y) (h1 : x ∈ m) (h3 : dr l x y ∈ m) : y ∈ m := by
  have h4 := dr_jn hx h
  have h5 : dr l x y ≠ x := nep (dr_l hx h) hx
  rw [← leq h5 h4 (jl h) h3 h1]; exact jr h

/-- a closed configuration with axis `l` -/
lemma closed_dr {C A A' X Y X' Y' : P} (v : Val C l A A') (hX : Off C l A X) (hY : Off C l A Y)
    (hXY : Y ∉ jn L C X) (hX' : X' ∈ jn L C X) (hY' : Y' ∈ jn L C Y) (lX : X' ∉ l)
    (dX : dr l A X = dr l A' X') (dY : dr l A Y = dr l A' Y')
    (aX : A' ≠ X') (aY : A' ≠ Y') (nX : X' ≠ Y') (h : ¬ Fail C l A A' X Y) : dr l X Y = dr l X' Y' := by
  have hAX := hX.ax v
  have hAY := hY.ax v
  have i1 : img C l A A' X = X' := img_eq v hX (dr_l v.nA hAX) (dr_jn v.nA hAX)
    (dX ▸ dr_jn v.nA' aX) (jl aX) hX' (jr aX)
  have i2 : img C l A A' Y = Y' := img_eq v hY (dr_l v.nA hAY) (dr_jn v.nA hAY)
    (dY ▸ dr_jn v.nA' aY) (jl aY) hY' (jr aY)
  have hne : X ≠ Y := by
    rintro rfl; exact hXY (jr (hX.cx v))
  have h2 : ∃ m : L, img C l A A' X ∈ m ∧ img C l A A' Y ∈ m ∧ mt P (jn L X Y) l ∈ m := by
    by_contra hh; exact h ⟨v, hX, hY, hXY, hh⟩
  obtain ⟨m, h3, h4, h5⟩ := h2
  rw [i1] at h3; rw [i2] at h4
  exact (dr_eq lX nX h3 h4 (dr_l hX.1 hne) h5).symm
end

/-- two triangles with parallel sides and parallel joins, in general position -/
structure Prism (l : L) (p p' q q' r r' : P) : Prop where
  lp : p ∉ l
  lp' : p' ∉ l
  lq : q ∉ l
  lq' : q' ∉ l
  lr : r ∉ l
  lr' : r' ∉ l
  pp : p ≠ p'
  qq : q ≠ q'
  rr : r ≠ r'
  pq : p ≠ q
  pq' : p' ≠ q'
  pr : p ≠ r
  pr' : p' ≠ r'
  qr : q ≠ r
  qr' : q' ≠ r'
  d1 : dr l q q' = dr l p p'
  d2 : dr l r r' = dr l p p'
  e1 : dr l p q = dr l p' q'
  e2 : dr l p r = dr l p' r'
  g1 : q ∉ jn L p p'
  g2 : r ∉ jn L p p'

/-- the auxiliary points -/
structure Aux (l : L) (p p' q q' r r' C p₂ : P) : Prop where
  lC : C ∉ l
  c1 : C ∉ jn L p p'
  c2 : C ∉ jn L p q
  c3 : C ∉ jn L p r
  c4 : C ∉ jn L q r
  c5 : C ∉ jn L q q'
  c6 : C ∉ jn L r r'
  m : p₂ ∈ jn L C p
  l2 : p₂ ∉ l
  nC : p₂ ≠ C
  np : p₂ ≠ p
  n1 : p₂ ∉ jn L p' q'
  n2 : p₂ ∉ jn L p' r'

variable {l : L} {p p' q q' r r' C p₂ : P}

lemma Prism.swap (h : Prism l p p' q q' r r') : Prism l p p' r r' q q' :=
  ⟨h.lp, h.lp', h.lr, h.lr', h.lq, h.lq', h.pp, h.rr, h.qq, h.pr, h.pr', h.pq, h.pq', h.qr.symm, h.qr'.symm,
    h.d2, h.d1, h.e2, h.e1, h.g2, h.g1⟩
lemma Aux.swap (hP : Prism l p p' q q' r r') (h : Aux l p p' q q' r r' C p₂) : Aux l p p' r r' q q' C p₂ :=
  ⟨h.lC, h.c1, h.c3, h.c2, jn_comm' (L := L) hP.qr ▸ h.c4, h.c6, h.c5, h.m, h.l2, h.nC, h.np, h.n2, h.n1⟩

/-- the axis of the second configuration -/
noncomputable def ax (l : L) (p p' C : P) : L := jn L (dr l p p') C
/-- the centre of the last configuration -/
noncomputable def cc (l : L) (p p' C p₂ : P) : P := mt P (jn L p₂ p') (ax l p p' C)

/-- one half: the configuration on `p`, `q` -/
lemma half (hP : Prism l p p' q q' r r') (hA : Aux l p p' q q' r r' C p₂) :
    Val C l p p₂ ∧ Off C l p q ∧
      (img C l p p₂ q ∈ jn L C q ∧ img C l p p₂ q ∉ l ∧ p₂ ≠ img C l p p₂ q ∧
        dr l p q = dr l p₂ (img C l p p₂ q) ∧ img C l p p₂ q ∉ jn L p₂ p') ∧
      (cc l p p' C p₂ ∈ jn L p₂ p' ∧ cc l p p' C p₂ ∈ ax l p p' C ∧ cc l p p' C p₂ ∉ l ∧ p₂ ≠ p' ∧
        cc l p p' C p₂ ≠ p₂ ∧ cc l p p' C p₂ ≠ p') ∧
      (¬ Fail (dr l p q) (ax l p p' C) p q p₂ p' →
        ∃ m : L, img C l p p₂ q ∈ m ∧ q' ∈ m ∧ cc l p p' C p₂ ∈ m) := by
  have hCp : C ≠ p := by rintro rfl; exact hA.c1 (jl hP.pp)
  have hCq : C ≠ q := by rintro rfl; exact hA.c2 (jr hP.pq)
  have v : Val C l p p₂ := ⟨hA.lC, hP.lp, hA.l2, hCp, hA.nC.symm, hA.m⟩
  have hqo : q ∉ jn L C p := fun h => hA.c2 (by rw [jeq (L := L) hP.pq (jr hCp) h]; exact jl hCp)
  have hq : Off C l p q := ⟨hP.lq, hqo⟩
  obtain ⟨w, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, -⟩ := img_spec v hq
  set q₂ := img C l p p₂ q with hq₂
  have ew : dr l p q = w := dr_eq hP.lp hP.pq (jl hP.pq) (jr hP.pq) a1 a2
  have n1 : p₂ ≠ q₂ := nep hA.m a11
  have e2 : dr l p₂ q₂ = w := dr_eq hA.l2 n1 a4 a8 a1 a3
  have dl := dr_l hP.lp hP.pp
  have dj := dr_jn hP.lp hP.pp
  have hdC : dr l p p' ≠ C := nep dl hA.lC
  have p2p : p₂ ∉ jn L p p' := fun h => hA.np (peq (nel (jl hCp) hA.c1) hA.m h (jr hCp) (jl hP.pp))
  have hpp : p₂ ≠ p' := by rintro rfl; exact p2p (jr hP.pp)
  have b1 : jn L p₂ p' ≠ ax l p p' C := by
    intro e
    refine p2p ?_
    have : jn L p₂ p' = jn L p p' := leq (nep dl hP.lp') (e ▸ jl hdC) (jr hpp) dj (jr hP.pp)
    exact this ▸ jl hpp
  have c1 : cc l p p' C p₂ ∈ jn L p₂ p' := ml b1
  have c2 : cc l p p' C p₂ ∈ ax l p p' C := mr b1
  have axl : ax l p p' C ≠ l := nel (jr hdC) hA.lC
  have c3 : cc l p p' C p₂ ∉ l := by
    intro h
    have : cc l p p' C p₂ = dr l p p' := peq axl c2 h (jl hdC) dl
    rw [this] at c1
    refine p2p ?_
    have : jn L p₂ p' = jn L p p' := leq (nep dl hP.lp') c1 (jr hpp) dj (jr hP.pp)
    exact this ▸ jl hpp
  have axp : ∀ z, z ∈ jn L p p' → z ∉ l → z ∉ ax l p p' C := by
    intro z h1 h2 h3
    have : ax l p p' C = jn L p p' := leq (nep dl h2) (jl hdC) h3 dj h1
    exact hA.c1 (this ▸ jr hdC)
  have p2a : p₂ ∉ ax l p p' C := by
    intro h
    have : ax l p p' C = jn L C p := leq hA.nC h (jr hdC) hA.m (jl hCp)
    exact axp p (jl hP.pp) hP.lp (this ▸ jr hCp)
  refine ⟨v, hq, ⟨a9, a10, n1, ew.trans e2.symm, ?_⟩, ⟨c1, c2, c3, hpp, nep c2 p2a, nep c2 (axp p' (jr hP.pp) hP.lp')⟩, ?_⟩
  · intro h
    have e3 : jn L p₂ p' = m := leq n1 (jl hpp) h a4 a8
    have : w ∈ jn L p' q' := by rw [← ew, hP.e1]; exact dr_jn hP.lp' hP.pq'
    have e4 : jn L p₂ p' = jn L p' q' := leq (nep a1 hP.lp') (e3 ▸ a3) (jr hpp) this (jl hP.pq')
    exact hA.n1 (e4 ▸ jl hpp)
  · intro hF
    have wd : w ≠ dr l p p' := by
      intro e
      refine hP.g1 (mem_of_dr hP.lp hP.pq (jl hP.pp) ?_)
      rw [ew, e]; exact dj
    have wa : w ∉ ax l p p' C := fun h => wd (peq axl h a1 (jl hdC) dl)
    have wp : w ≠ p := nep a1 hP.lp
    have jwp : jn L w p = jn L p q := jeq wp (ew ▸ dr_jn hP.lp hP.pq) (jl hP.pq)
    have dq : dr l p p' ∈ jn L q q' := hP.d1 ▸ dr_jn hP.lq hP.qq
    have qa : q ∉ ax l p p' C := by
      intro h
      have : ax l p p' C = jn L q q' := leq (nep dl hP.lq) (jl hdC) h dq (jl hP.qq)
      exact hA.c5 (this ▸ jr hdC)
    have wq' : w ∈ jn L p' q' := by rw [← ew, hP.e1]; exact dr_jn hP.lp' hP.pq'
    have v2 : Val w (ax l p p' C) p q :=
      ⟨wa, axp p (jl hP.pp) hP.lp, qa, wp, nep a1 hP.lq, jwp ▸ jr hP.pq⟩
    have o1 : Off w (ax l p p' C) p p₂ := by
      refine ⟨p2a, fun h => ?_⟩
      rw [jwp] at h
      have : jn L C p = jn L p q := leq hA.np hA.m (jr hCp) h (jl hP.pq)
      exact hA.c2 (this ▸ jl hCp)
    have p'q : p' ∉ jn L p q := by
      intro h
      have : jn L p p' = jn L p q := jeq hP.pp (jl hP.pq) h
      exact hP.g1 (this ▸ jr hP.pq)
    have o2 : Off w (ax l p p' C) p p' := ⟨axp p' (jr hP.pp) hP.lp', by rw [jwp]; exact p'q⟩
    have wp2 : w ≠ p₂ := nep a1 hA.l2
    have o3 : p' ∉ jn L w p₂ := by
      intro h
      have : jn L w p₂ = jn L p' q' := leq (nep a1 hP.lp') (jl wp2) h wq' (jl hP.pq')
      exact hA.n1 (this ▸ jr wp2)
    have i1 : img w (ax l p p' C) p q p₂ = q₂ := by
      refine img_eq v2 o1 (w := C) (m := jn L C q) (jr hdC) ?_ (jl hCq) (jr hCq) ?_ a9
      · have : jn L p p₂ = jn L C p := jeq hA.np.symm (jr hCp) hA.m
        rw [this]; exact jl hCp
      · have : jn L w p₂ = m := jeq wp2 a3 a4
        rw [this]; exact a8
    have i2 : img w (ax l p p' C) p q p' = q' := by
      refine img_eq v2 o2 (w := dr l p p') (m := jn L q q') (jl hdC) dj dq (jl hP.qq) ?_ (jr hP.qq)
      have : jn L w p' = jn L p' q' := jeq (nep a1 hP.lp') wq' (jl hP.pq')
      rw [this]; exact jr hP.pq'
    have : ∃ m : L, img w (ax l p p' C) p q p₂ ∈ m ∧ img w (ax l p p' C) p q p' ∈ m ∧
        mt P (jn L p₂ p') (ax l p p' C) ∈ m := by
      by_contra hh
      rw [ew] at hF
      exact hF ⟨v2, o1, o2, o3, hh⟩
    rw [i1, i2] at this
    exact this

/-- **The prism closes if four configurations close.** -/
theorem prism (hP : Prism l p p' q q' r r') (hA : Aux l p p' q q' r r' C p₂)
    (f1 : ¬ Fail C l p p₂ q r) (f2 : ¬ Fail (dr l p q) (ax l p p' C) p q p₂ p')
    (f3 : ¬ Fail (dr l p r) (ax l p p' C) p r p₂ p')
    (f4 : ¬ Fail (cc l p p' C p₂) l p₂ p' (img C l p p₂ q) (img C l p p₂ r)) :
    dr l q r = dr l q' r' := by
  obtain ⟨v, hq, ⟨q1, q2, q3, q4, q5⟩, ⟨c1, c2, c3, hpp, c4, c5⟩, h2⟩ := half hP hA
  obtain ⟨-, hr, ⟨r1, r2, r3, r4, r5⟩, -, h3⟩ := half hP.swap (hA.swap hP)
  obtain ⟨m, m1, m2, m3⟩ := h2 f2
  obtain ⟨k, k1, k2, k3⟩ := h3 f3
  set q₂ := img C l p p₂ q
  set r₂ := img C l p p₂ r
  set C' := cc l p p' C p₂
  have hCq := hq.cx v
  have hCr := hr.cx v
  have hrq : r ∉ jn L C q := by
    intro h
    have : jn L q r = jn L C q := jeq hP.qr (jr hCq) h
    exact hA.c4 (this ▸ jl hCq)
  have hne : q₂ ≠ r₂ := by
    intro e
    have h1 : C ≠ q₂ := by
      intro e'
      have := img_off v hq
      exact this.2 (show q₂ ∈ jn L C p from e' ▸ jl v.AC)
    have : jn L C q = jn L C r := leq h1 (jl hCq) q1 (jl hCr) (e ▸ r1)
    exact hrq (this ▸ jr hCr)
  have g1 := closed_dr v hq hr hrq q1 r1 q2 q4 r4 q3 r3 hne f1
  have hC'q : C' ≠ q₂ := nep c1 q5
  have hC'r : C' ≠ r₂ := nep c1 r5
  have jm : jn L C' q₂ = m := jeq hC'q m3 m1
  have jk : jn L C' r₂ = k := jeq hC'r k3 k1
  have hj : jn L C' p₂ = jn L p₂ p' := jeq c4 c1 (jl hpp)
  rw [g1]
  by_cases hs : r₂ ∈ jn L C' q₂
  · rw [jm] at hs
    have : k = m := leq hC'r k3 k1 m3 hs
    subst this
    exact dr_eq q2 hne m1 hs (dr_l hP.lq' hP.qr') (dr_mem hP.lq' hP.qr' m2 k2)
  · refine closed_dr (A := p₂) (A' := p') ⟨c3, hA.l2, hP.lp', c4, c5, hj ▸ jr hpp⟩ ⟨q2, hj ▸ q5⟩ ⟨r2, hj ▸ r5⟩ hs
      (jm ▸ m2) (jk ▸ k2) hP.lq' (q4.symm.trans hP.e1) (r4.symm.trans hP.e2) hP.pq' hP.pr' hP.qr' f4

end DesarguesGap
