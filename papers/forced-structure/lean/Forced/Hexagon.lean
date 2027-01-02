import Mathlib

/-!
# Generalised hexagons

`hexagon_eq`: two generalised hexagons of order `(s, t)`, `s ≥ 2`, on the same points are equal if
at every point at most `m` lines of the second are missing from the first, where `3 m + 1 ≤ t`.
-/

namespace Forced

open Finset
open scoped Classical

variable {P : Type*}

/-- `p` and `q` lie on a common line (every point is joined to itself). -/
def J (L : Finset (Finset P)) (p q : P) : Prop := ∃ n ∈ L, p ∈ n ∧ q ∈ n

/-- `p` and `q` have distance at most two in the collinearity graph. -/
def D2 (L : Finset (Finset P)) (p q : P) : Prop := ∃ v, J L p v ∧ J L v q

/-- A generalised hexagon of order `(s, t)`, given by its lines as sets of points: no two lines meet
twice, there are no triangles, quadrangles or pentagons, and from every point one reaches every line
in at most two further lines. -/
structure GH (L : Finset (Finset P)) (s t : ℕ) : Prop where
  size : ∀ l ∈ L, #l = s + 1
  deg : ∀ p, #{l ∈ L | p ∈ l} = t + 1
  one : ∀ l ∈ L, ∀ n ∈ L, ∀ p q, p ≠ q → p ∈ l → q ∈ l → p ∈ n → q ∈ n → l = n
  tri : ∀ l ∈ L, ∀ p q r, q ∈ l → r ∈ l → q ≠ r → J L p q → J L p r → p ∈ l
  quad : ∀ x y z z', J L x z → J L z y → J L x z' → J L z' y → ¬ J L x y → z = z'
  pent : ∀ l ∈ L, ∀ p q r, q ∈ l → r ∈ l → q ≠ r → D2 L p q → D2 L p r → ∃ w ∈ l, J L p w
  near : ∀ p, ∀ l ∈ L, ∃ w ∈ l, D2 L p w

variable {L L' : Finset (Finset P)} {s t m : ℕ}

theorem J.symm {p q : P} (h : J L p q) : J L q p := by
  obtain ⟨n, hn, a, b⟩ := h; exact ⟨n, hn, b, a⟩

theorem D2.symm {p q : P} (h : D2 L p q) : D2 L q p := by
  obtain ⟨v, a, b⟩ := h; exact ⟨v, b.symm, a.symm⟩

/-- If `u` and `y` are opposite, the first line on a path from `u` to a line on `y` determines it. -/
theorem GH.key (h : GH L s t) {u y v v' w w' : P} {b c c' : Finset P} (hopp : ¬ D2 L u y)
    (hb : b ∈ L) (hc : c ∈ L) (hc' : c' ∈ L) (hub : u ∈ b) (hyc : y ∈ c) (hyc' : y ∈ c')
    (hv : v ∈ b) (hv' : v' ∈ b) (hw : w ∈ c) (hw' : w' ∈ c') (hvw : J L v w) (hvw' : J L v' w') :
    c = c' ∧ w = w' := by
  have hJ : ∀ e ∈ b, ¬ J L y e := fun e he hj => hopp ⟨e, ⟨b, hb, hub, he⟩, hj.symm⟩
  have yw : J L y w := ⟨c, hc, hyc, hw⟩
  have yw' : J L y w' := ⟨c', hc', hyc', hw'⟩
  have e1 : v = v' := by
    by_contra hne
    obtain ⟨e, he, hj⟩ := h.pent b hb y v v' hv hv' hne ⟨w, yw, hvw.symm⟩ ⟨w', yw', hvw'.symm⟩
    exact hJ e he hj
  subst e1
  have e2 : w = w' := h.quad y v w w' yw hvw.symm yw' hvw'.symm (hJ v hv)
  subst e2
  refine ⟨h.one c hc c' hc' y w ?_ hyc hw hyc' hw', rfl⟩
  rintro rfl
  exact hJ v hv hvw.symm

/-- In `L` there is no path of lines other than `l` that replaces `x - y`. -/
theorem GH.no_path (h : GH L s t) {x y u v w : P} {l a c b d : Finset P} (hxy : x ≠ y)
    (hl : l ∈ L) (ha : a ∈ L) (hc : c ∈ L) (hb : b ∈ L) (hd : d ∈ L)
    (hal : a ≠ l) (hcl : c ≠ l) (hdl : d ≠ l) (hxl : x ∈ l) (hyl : y ∈ l)
    (hxa : x ∈ a) (hua : u ∈ a) (hux : u ≠ x) (hyc : y ∈ c) (hwc : w ∈ c)
    (hub : u ∈ b) (hvb : v ∈ b) (hvd : v ∈ d) (hwd : w ∈ d) : False := by
  have xy : J L x y := ⟨l, hl, hxl, hyl⟩
  have ux : J L u x := ⟨a, ha, hua, hxa⟩
  have uv : J L u v := ⟨b, hb, hub, hvb⟩
  have vw : J L v w := ⟨d, hd, hvd, hwd⟩
  have huy : ¬ J L u y := fun hj =>
    hal (h.one a ha l hl x y hxy hxa (h.tri a ha y x u hxa hua hux.symm xy.symm hj.symm) hxl hyl)
  by_cases hwy : w = y
  · subst hwy
    have : x = v := h.quad u w x v ux xy uv vw huy
    subst this
    exact hdl (h.one d hd l hl x w hxy hvd hwd hxl hyl)
  · obtain ⟨e, he, hj⟩ := h.pent c hc u w y hwc hyc hwy ⟨v, uv, vw⟩ ⟨x, ux, xy⟩
    have : x = e := h.quad u y x e ux xy hj ⟨c, hc, he, hyc⟩ huy
    subst this
    exact hcl (h.one c hc l hl x y hxy he hyc hxl hyl)

/-- Points other than `x` on the lines of `A`. -/
noncomputable def star (A : Finset (Finset P)) (x : P) : Finset P := A.biUnion fun a => a.erase x

theorem mem_star {A : Finset (Finset P)} {x u : P} : u ∈ star A x ↔ ∃ a ∈ A, u ≠ x ∧ u ∈ a := by
  simp [star]

theorem GH.card_star (h : GH L s t) {A : Finset (Finset P)} {x : P} {n : ℕ}
    (hA : ∀ a ∈ A, a ∈ L ∧ x ∈ a) (p : P → Prop) [DecidablePred p] (hp : ∀ a ∈ A, #{u ∈ a.erase x | p u} = n) :
    #{u ∈ star A x | p u} = #A * n := by
  rw [star, filter_biUnion, card_biUnion]
  · rw [sum_congr rfl hp]; simp
  · intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro u hu hu'
    simp only [mem_filter, mem_erase] at hu hu'
    exact hab (h.one a (hA a ha).1 b (hA b hb).1 x u hu.1.1.symm (hA a ha).2 hu.1.2 (hA b hb).2 hu'.1.2)

/-- The count behind the theorem. -/
theorem count (h : GH L s t) (h' : GH L' s t) (hm : ∀ p, #{l ∈ L' \ L | p ∈ l} ≤ m) {x y : P}
    (hxy : x ≠ y) {l : Finset P} (hl : l ∈ L) (hl' : l ∉ L') (hxl : x ∈ l) (hyl : y ∈ l)
    (U W : Finset P) (C : Finset (Finset P)) (Q : Finset (P × Finset P)) (hQ : Q ⊆ U ×ˢ C)
    (hU : ∀ u ∈ U, ¬ D2 L' u y ∧ u ≠ x ∧ ∃ a ∈ L, a ∈ L' ∧ x ∈ a ∧ u ∈ a)
    (hC : ∀ c ∈ C, c ∈ L ∧ c ∈ L' ∧ y ∈ c) (hW : ∀ w ∈ W, ¬ D2 L' w x)
    (hQW : ∀ q ∈ Q, ∀ w ∈ q.2, D2 L' q.1 w → w ∈ W) : #Q ≤ #U * m + #W * m := by
  have ex : ∀ q ∈ Q, ∃ r : (Finset P × P) × (Finset P × P), r.1.1 ∈ L' ∧ q.1 ∈ r.1.1 ∧ r.1.2 ∈ r.1.1 ∧
      r.2.1 ∈ L' ∧ r.1.2 ∈ r.2.1 ∧ r.2.2 ∈ r.2.1 ∧ r.2.2 ∈ q.2 := by
    intro q hq
    have hq' := mem_product.1 (hQ hq)
    obtain ⟨w, hw, v, ⟨b, hb, h1, h2⟩, ⟨d, hd, h3, h4⟩⟩ := h'.near q.1 q.2 (hC _ hq'.2).2.1
    exact ⟨((b, v), (d, w)), hb, h1, h2, hd, h3, h4, hw⟩
  have : Nonempty P := ⟨x⟩
  choose! r hr using ex
  have cov : Q ⊆ {q ∈ Q | (r q).1.1 ∉ L} ∪ {q ∈ Q | (r q).2.1 ∉ L} := by
    intro q hq
    obtain ⟨hb, h1, h2, hd, h3, h4, hw⟩ := hr q hq
    have hq' := mem_product.1 (hQ hq)
    obtain ⟨-, hux, a, haL, haL', hxa, hua⟩ := hU _ hq'.1
    obtain ⟨hcL, hcL', hyc⟩ := hC _ hq'.2
    rw [mem_union, mem_filter, mem_filter]
    by_contra hc
    have hbL : (r q).1.1 ∈ L := by by_contra h0; exact hc (.inl ⟨hq, h0⟩)
    have hdL : (r q).2.1 ∈ L := by by_contra h0; exact hc (.inr ⟨hq, h0⟩)
    exact h.no_path hxy hl haL hcL hbL hdL (fun e => hl' (e ▸ haL')) (fun e => hl' (e ▸ hcL'))
      (fun e => hl' (e ▸ hd)) hxl hyl hxa hua hux hyc hw h1 h2 h3 h4
  refine (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · rw [mul_comm]
    refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := U) (fun q hq =>
      (mem_product.1 (hQ (mem_filter.1 hq).1)).1) m fun u hu => ?_
    refine (card_le_card_of_injOn (fun q => (r q).1.1) (t := {l ∈ L' \ L | u ∈ l}) ?_ ?_).trans (hm u)
    · intro q hq
      simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hq
      obtain ⟨hb, h1, -⟩ := hr q hq.1.1
      simp only [coe_filter, Set.mem_ofPred_eq, mem_sdiff]
      exact ⟨⟨hb, hq.1.2⟩, hq.2 ▸ h1⟩
    · intro q hq q' hq' e
      simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hq hq' e
      obtain ⟨hb, h1, h2, hd, h3, h4, hw⟩ := hr q hq.1.1
      obtain ⟨hb', h1', h2', hd', h3', h4', hw'⟩ := hr q' hq'.1.1
      have c1 := hC _ (mem_product.1 (hQ hq.1.1)).2
      have c2 := hC _ (mem_product.1 (hQ hq'.1.1)).2
      refine Prod.ext (hq.2.trans hq'.2.symm) ?_
      exact (h'.key (hU u hu).1 hb c1.2.1 c2.2.1 (hq.2 ▸ h1) c1.2.2 c2.2.2 h2 (e ▸ h2') hw hw'
        ⟨_, hd, h3, h4⟩ ⟨_, hd', h3', h4'⟩).1
  · rw [mul_comm]
    refine card_le_mul_card_image_of_maps_to (f := fun q => (r q).2.2) (t := W) (fun q hq => ?_) m
      fun w hwW => ?_
    · have hq := (mem_filter.1 hq).1
      obtain ⟨hb, h1, h2, hd, h3, h4, hw⟩ := hr q hq
      exact hQW q hq _ hw ⟨_, ⟨_, hb, h1, h2⟩, ⟨_, hd, h3, h4⟩⟩
    refine (card_le_card_of_injOn (fun q => (r q).2.1) (t := {l ∈ L' \ L | w ∈ l}) ?_ ?_).trans (hm w)
    · intro q hq
      simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hq
      obtain ⟨hb, h1, h2, hd, h3, h4, hw⟩ := hr q hq.1.1
      simp only [coe_filter, Set.mem_ofPred_eq, mem_sdiff]
      exact ⟨⟨hd, hq.1.2⟩, hq.2 ▸ h4⟩
    · intro q hq q' hq' e
      simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hq hq' e
      obtain ⟨hb, h1, h2, hd, h3, h4, hw⟩ := hr q hq.1.1
      obtain ⟨hb', h1', h2', hd', h3', h4', hw'⟩ := hr q' hq'.1.1
      have p1 := mem_product.1 (hQ hq.1.1)
      have p2 := mem_product.1 (hQ hq'.1.1)
      have c1 := hC _ p1.2
      have c2 := hC _ p2.2
      obtain ⟨ho, -, a, -, haL', hxa, hua⟩ := hU _ p1.1
      obtain ⟨-, -, a', -, haL2', hxa', hua'⟩ := hU _ p2.1
      have hk := h'.key (hW w hwW) hd haL' haL2' (hq.2 ▸ h4) hxa hxa' h3 (e ▸ h3') hua hua'
        ⟨_, hb, h2, h1⟩ ⟨_, hb', h2', h1'⟩
      refine Prod.ext hk.2 ?_
      have hwy : w ≠ y := by
        intro hwy
        refine ho ⟨_, ⟨_, hb, h1, h2⟩, ⟨_, hd, h3, ?_⟩⟩
        rw [← hwy, ← hq.2]; exact h4
      exact h'.one _ c1.2.1 _ c2.2.1 w y hwy (hq.2 ▸ hw) c1.2.2 (hq'.2 ▸ hw') c2.2.2

theorem GH.far (h : GH L s t) {x y z u : P} {a a0 : Finset P} (hxy : ¬ J L x y) (ha0 : a0 ∈ L)
    (hxa0 : x ∈ a0) (hz : z ∈ a0) (hzy : J L z y) (ha : a ∈ L) (hxa : x ∈ a) (hne : a ≠ a0)
    (hua : u ∈ a) (hux : u ≠ x) : ¬ D2 L u y := by
  intro hd
  have xz : J L x z := ⟨a0, ha0, hxa0, hz⟩
  obtain ⟨e, he, hj⟩ := h.pent a ha y u x hua hxa hux hd.symm ⟨z, hzy.symm, xz.symm⟩
  have : z = e := h.quad x y z e xz hzy ⟨a, ha, hxa, he⟩ hj.symm hxy
  subst this
  refine hne (h.one a ha a0 ha0 x z ?_ hxa he hxa0 hz)
  rintro rfl; exact hxy hzy

/-- On a line through `x`, all but one of the other points are opposite `y`, if `x` is. -/
theorem GH.card_opp (h : GH L s t) {x y : P} (hxy : ¬ D2 L x y) {a : Finset P} (ha : a ∈ L)
    (hxa : x ∈ a) : #{u ∈ a.erase x | ¬ D2 L u y} = s - 1 := by
  obtain ⟨e, he, hd⟩ := h.near y a ha
  have hex : e ≠ x := by rintro rfl; exact hxy hd.symm
  have : {u ∈ a.erase x | ¬ D2 L u y} = (a.erase x).erase e := by
    ext u
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by rintro rfl; exact h3 hd.symm, h1, h2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h2, h3⟩, fun h4 => ?_⟩
      obtain ⟨w, hw, hj⟩ := h.pent a ha y u e h3 he h1 h4.symm hd
      exact hxy ⟨w, ⟨a, ha, hxa, hw⟩, hj.symm⟩
  rw [this, card_erase_of_mem (by simp [hex, he]), card_erase_of_mem hxa, h.size a ha]
  omega

theorem GH.joined (h : GH L s t) (h' : GH L' s t) (hm : ∀ p, #{l ∈ L' \ L | p ∈ l} ≤ m)
    (hs : 2 ≤ s) (hmt : 3 * m + 1 ≤ t) {x y : P} (hxy : x ≠ y) (hj : J L x y) : J L' x y := by
  by_contra hn
  obtain ⟨l, hl, hxl, hyl⟩ := hj
  have hl' : l ∉ L' := fun h0 => hn ⟨l, h0, hxl, hyl⟩
  let A : P → Finset (Finset P) := fun p => {a ∈ L' | p ∈ a ∧ a ∈ L}
  have hA : ∀ p, ∀ a ∈ A p, a ∈ L ∧ a ∈ L' ∧ p ∈ a := fun p a ha => by
    simp only [A, mem_filter] at ha; tauto
  have cA : ∀ p, 2 * m + 2 ≤ #(A p) := fun p => by
    have h1 := h'.deg p
    rw [← card_filter_add_card_filter_not (s := {l ∈ L' | p ∈ l}) (fun a => a ∈ L),
      filter_filter, filter_filter] at h1
    have h2 : {a ∈ L' | p ∈ a ∧ a ∉ L} = {l ∈ L' \ L | p ∈ l} := by
      ext a; simp only [mem_filter, mem_sdiff]; tauto
    have := hm p
    rw [h2] at h1
    change #(A p) + _ = _ at h1
    omega
  by_cases hd : D2 L' x y
  · -- distance two
    obtain ⟨z, hxz, hzy⟩ := hd
    obtain ⟨a0, ha0, hxa0, hza0⟩ := id hxz
    obtain ⟨b0, hb0, hzb0, hyb0⟩ := id hzy
    have fx : ∀ u ∈ star ((A x).erase a0) x, ¬ D2 L' u y := fun u hu => by
      obtain ⟨a, ha, hux, hua⟩ := mem_star.1 hu
      have ha' := hA x a (mem_of_mem_erase ha)
      exact h'.far hn ha0 hxa0 hza0 hzy ha'.2.1 ha'.2.2 (ne_of_mem_erase ha) hua hux
    have fy : ∀ u ∈ star ((A y).erase b0) y, ¬ D2 L' u x := fun u hu => by
      obtain ⟨a, ha, hux, hua⟩ := mem_star.1 hu
      have ha' := hA y a (mem_of_mem_erase ha)
      exact h'.far (fun h => hn h.symm) hb0 hyb0 hzb0 hxz.symm ha'.2.1 ha'.2.2 (ne_of_mem_erase ha)
        hua hux
    have c := count h h' hm hxy hl hl' hxl hyl (star ((A x).erase a0) x) (star ((A y).erase b0) y)
      ((A y).erase b0) _ Subset.rfl
      (fun u hu => ⟨fx u hu, by
        obtain ⟨a, ha, hux, hua⟩ := mem_star.1 hu
        have ha' := hA x a (mem_of_mem_erase ha)
        exact ⟨hux, a, ha'.1, ha'.2.1, ha'.2.2, hua⟩⟩)
      (fun c hc => hA y c (mem_of_mem_erase hc)) fy
      (fun q hq w hw hdw => by
        have hq := mem_product.1 hq
        exact mem_star.2 ⟨q.2, hq.2, fun e => fx _ hq.1 (e ▸ hdw), hw⟩)
    have cs : ∀ p b, #(star ((A p).erase b) p) = #((A p).erase b) * s := fun p b => by
      have := h'.card_star (A := (A p).erase b) (x := p) (n := s)
        (fun a ha => (hA p a (mem_of_mem_erase ha)).2) (fun _ => True) (fun a ha => by
          have ha' := hA p a (mem_of_mem_erase ha)
          simp [card_erase_of_mem ha'.2.2, h'.size a ha'.2.1])
      simpa using this
    have e1 := pred_card_le_card_erase (s := A x) (a := a0)
    have e2 := pred_card_le_card_erase (s := A y) (a := b0)
    have := cA x
    have := cA y
    rw [card_product, cs, cs] at c
    generalize #((A x).erase a0) = p at *
    generalize #((A y).erase b0) = r at *
    have hp : 2 * m + 1 ≤ p := by omega
    have hr : 2 * m + 1 ≤ r := by omega
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hp
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
    have : (2 * m + 1 + p) * m + (2 * m + 1 + r) * m < (2 * m + 1 + p) * (2 * m + 1 + r) := by
      nlinarith [Nat.zero_le (p * r), Nat.zero_le (m * p), Nat.zero_le (m * r)]
    have := Nat.mul_lt_mul_of_pos_left this (show 0 < s by omega)
    nlinarith
  · -- opposite points
    let U := {u ∈ star (A x) x | ¬ D2 L' u y}
    let W := {w ∈ star (A y) y | ¬ D2 L' w x}
    let Q := {q ∈ U ×ˢ A y | ∀ w ∈ q.2, D2 L' q.1 w → ¬ D2 L' w x}
    have cU : #U = #(A x) * (s - 1) := h'.card_star (fun a ha => (hA x a ha).2) (fun u => ¬ D2 L' u y)
      fun a ha => h'.card_opp hd (hA x a ha).2.1 (hA x a ha).2.2
    have cW : #W = #(A y) * (s - 1) := h'.card_star (fun a ha => (hA y a ha).2) (fun w => ¬ D2 L' w x)
      fun a ha => h'.card_opp (fun h => hd h.symm) (hA y a ha).2.1 (hA y a ha).2.2
    have hU : ∀ u ∈ U, ¬ D2 L' u y ∧ u ≠ x ∧ ∃ a ∈ L, a ∈ L' ∧ x ∈ a ∧ u ∈ a := fun u hu => by
      have hu := mem_filter.1 hu
      obtain ⟨a, ha, hux, hua⟩ := mem_star.1 hu.1
      have ha' := hA x a ha
      exact ⟨hu.2, hux, a, ha'.1, ha'.2.1, ha'.2.2, hua⟩
    have c := count h h' hm hxy hl hl' hxl hyl U W (A y) Q (filter_subset _ _) hU (hA y)
      (fun w hw => (mem_filter.1 hw).2) (fun q hq w hw hdw => by
        have hq := mem_filter.1 hq
        have hq1 := mem_product.1 hq.1
        exact mem_filter.2 ⟨mem_star.2 ⟨q.2, hq1.2, fun e => (hU _ hq1.1).1 (e ▸ hdw), hw⟩,
          hq.2 w hw hdw⟩)
    have c2 : #{q ∈ U ×ˢ A y | ¬ ∀ w ∈ q.2, D2 L' q.1 w → ¬ D2 L' w x} ≤ #U := by
      refine card_le_card_of_injOn Prod.fst (fun q hq =>
        (mem_product.1 (mem_filter.1 hq).1).1) ?_
      intro q hq q' hq' e
      simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at hq hq'
      obtain ⟨⟨h1, h2⟩, h3⟩ := hq
      obtain ⟨⟨h1', h2'⟩, h3'⟩ := hq'
      push Not at h3 h3'
      obtain ⟨w, hw, hd1, hd2⟩ := h3
      obtain ⟨w', hw', hd1', hd2'⟩ := h3'
      obtain ⟨-, hux, a, -, haL', hxa, hua⟩ := hU _ h1
      rw [← e] at hd1'
      obtain ⟨g, hg, hj⟩ := h'.pent a haL' w q.1 x hua hxa hux hd1.symm hd2
      obtain ⟨g', hg', hj'⟩ := h'.pent a haL' w' q.1 x hua hxa hux hd1'.symm hd2'
      have b1 := hA y _ h2
      have b2 := hA y _ h2'
      exact Prod.ext e (h'.key hd haL' b1.2.1 b2.2.1 hxa b1.2.2 b2.2.2 hg hg' hw hw' hj.symm hj'.symm).1
    have c3 := card_filter_add_card_filter_not (s := U ×ˢ A y)
      (fun q => ∀ w ∈ q.2, D2 L' q.1 w → ¬ D2 L' w x)
    rw [card_product] at c3
    change #Q + _ = _ at c3
    have hp := cA x
    have hr := cA y
    rw [cU] at c c2 c3
    rw [cW] at c
    generalize #(A x) = p at *
    generalize #(A y) = r at *
    obtain ⟨n, hn1⟩ : ∃ n, s - 1 = n + 1 := ⟨s - 2, by omega⟩
    rw [hn1] at c c2 c3
    have c4 : p * (n + 1) * r ≤ p * (n + 1) * m + r * (n + 1) * m + p * (n + 1) := by omega
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hp
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
    have : (2 * m + 2 + p) * m + (2 * m + 2 + r) * m + (2 * m + 2 + p) <
        (2 * m + 2 + p) * (2 * m + 2 + r) := by
      nlinarith [Nat.zero_le (p * r), Nat.zero_le (m * p), Nat.zero_le (m * r)]
    have := Nat.mul_lt_mul_of_pos_left this (show 0 < n + 1 by omega)
    nlinarith

theorem GH.sub (h : GH L s t) (h' : GH L' s t) (hm : ∀ p, #{l ∈ L' \ L | p ∈ l} ≤ m)
    (hs : 2 ≤ s) (hmt : 3 * m + 1 ≤ t) : L ⊆ L' := by
  intro l hl
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < #l by rw [h.size l hl]; omega)
  obtain ⟨n, hn, hxn, hyn⟩ := h.joined h' hm hs hmt hxy ⟨l, hl, hx, hy⟩
  have : l ⊆ n := by
    intro z hz
    by_cases hzx : z = x
    · exact hzx ▸ hxn
    by_cases hzy : z = y
    · exact hzy ▸ hyn
    exact h'.tri n hn z x y hxn hyn hxy (h.joined h' hm hs hmt hzx ⟨l, hl, hz, hx⟩)
      (h.joined h' hm hs hmt hzy ⟨l, hl, hz, hy⟩)
  rw [eq_of_subset_of_card_le this (by rw [h.size l hl, h'.size n hn])]
  exact hn

/-- **Two generalised hexagons of order `(s, t)`, `s ≥ 2`, on the same points are equal if at each
point at most `(t - 1) / 3` lines of the second are missing from the first.** -/
theorem hexagon_eq (h : GH L s t) (h' : GH L' s t) (hs : 2 ≤ s)
    (hm : ∀ p, 3 * #{l ∈ L' \ L | p ∈ l} + 1 ≤ t) : L = L' := by
  by_cases hne : ∃ p : P, True
  swap
  · have e : ∀ K : Finset (Finset P), GH K s t → K = ∅ := fun K hK => by
      refine eq_empty_of_forall_notMem fun l hl => ?_
      obtain ⟨p, -⟩ := card_pos.1 (show 0 < #l by rw [hK.size l hl]; omega)
      exact hne ⟨p, trivial⟩
    rw [e L h, e L' h']
  obtain ⟨p0, -⟩ := hne
  have ht := hm p0
  have a := h.sub h' (m := (t - 1) / 3) (fun p => by have := hm p; omega) hs (by omega)
  refine eq_of_subset_of_card_le a ?_
  by_contra hc
  obtain ⟨l, hl', hl⟩ := exists_mem_notMem_of_card_lt_card (not_le.1 hc)
  obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #l by rw [h'.size l hl']; omega)
  have h1 : {l ∈ L | x ∈ l} ⊂ {l ∈ L' | x ∈ l} :=
    Finset.ssubset_iff_subset_ne.2 ⟨filter_subset_filter _ a, fun e => hl (by
      have : l ∈ ({l ∈ L' | x ∈ l} : Finset _) := by simp [hl', hx]
      rw [← e] at this; exact (mem_filter.1 this).1)⟩
  have := card_lt_card h1
  rw [h.deg, h'.deg] at this
  omega

end Forced
