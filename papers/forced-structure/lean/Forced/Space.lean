import Forced.Extremal

/-!
# Extremal families are projective spaces

Let `T` and `T'` be two families without a common block, of blocks of size `m (m - 1) + 1`, at most
`m` at each point, two blocks of one family sharing at most one point, that join the same pairs.
Read a block of `T` as a *point* and an element of the ground set as a *line*. Then every line has
`m` points, two points of a component lie on one line, each component has
`q³ + q² + q + 1` points for `q = m - 1`, and the axiom of Veblen and Young holds (`veblen`). So for
`m ≥ 3` each component is a projective space of dimension three. For `m = 2`, `pasch` gives the
configuration explicitly.
-/

namespace Forced

open Finset

variable {α : Type*} [DecidableEq α]

/-- The extremal situation. -/
structure Ext (T T' : Finset (Finset α)) (m : ℕ) : Prop where
  two : 2 ≤ m
  disj : Disjoint T T'
  size : ∀ b ∈ T, #b = m * (m - 1) + 1
  size' : ∀ b ∈ T', #b = m * (m - 1) + 1
  deg : ∀ x, #{b ∈ T | x ∈ b} ≤ m
  deg' : ∀ x, #{b ∈ T' | x ∈ b} ≤ m
  lin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → #(a ∩ b) ≤ 1
  lin' : ∀ a ∈ T', ∀ b ∈ T', a ≠ b → #(a ∩ b) ≤ 1
  join : ∀ x y, (∃ b ∈ T, x ∈ b ∧ y ∈ b) ↔ ∃ b ∈ T', x ∈ b ∧ y ∈ b

variable {T T' : Finset (Finset α)} {m : ℕ}

theorem Ext.symm (h : Ext T T' m) : Ext T' T m :=
  ⟨h.two, h.disj.symm, h.size', h.size, h.deg', h.deg, h.lin', h.lin, fun x y => (h.join x y).symm⟩

theorem Ext.not_sub (h : Ext T T' m) {a b : Finset α} (ha : a ∈ T) (hb : b ∈ T') : ¬ b ⊆ a := fun hs => by
  have : b = a := eq_of_subset_of_card_le hs (by rw [h.size a ha, h.size' b hb])
  exact disjoint_left.1 h.disj ha (this ▸ hb)

theorem Ext.uniq (h : Ext T T' m) {a b : Finset α} (ha : a ∈ T) (hb : b ∈ T) {x y : α} (hxy : x ≠ y)
    (h1 : x ∈ a) (h2 : y ∈ a) (h3 : x ∈ b) (h4 : y ∈ b) : a = b := by
  by_contra hne
  exact hxy (card_le_one.1 (h.lin a ha b hb hne) x (mem_inter.2 ⟨h1, h3⟩) y (mem_inter.2 ⟨h2, h4⟩))

/-- A plane `K` and a point `a` that have a line in common have exactly `m` in common. -/
theorem Ext.trace (h : Ext T T' m) {a K : Finset α} (ha : a ∈ T) (hK : K ∈ T') {x : α} (hx : x ∈ K)
    (hxa : x ∈ a) : #(K ∩ a) = m :=
  trace_eq (fun b : Finset α => b) T K m (fun x _ => h.deg x) h.lin
    (fun x hx y hy => (h.join x y).2 ⟨K, hK, hx, hy⟩) (fun _ hb => h.not_sub hb hK) (h.size' K hK) ha
    hx hxa

/-- Two points in a plane `K` are joined by a line of `K`. -/
theorem Ext.meet_in (h : Ext T T' m) {a b K : Finset α} (ha : a ∈ T) (hb : b ∈ T) (hK : K ∈ T')
    {x y : α} (hx : x ∈ K) (hxa : x ∈ a) (hy : y ∈ K) (hyb : y ∈ b) : ∃ u ∈ K, u ∈ a ∧ u ∈ b := by
  by_cases hxb : x ∈ b
  · exact ⟨x, hx, hxa, hxb⟩
  have : ∀ v ∈ K ∩ b, ∃ c ∈ T, x ∈ c ∧ v ∈ c := fun v hv =>
    (h.join x v).2 ⟨K, hK, hx, (mem_inter.1 hv).1⟩
  choose! f hf using this
  have hinj : Set.InjOn f (K ∩ b : Finset α) := by
    intro v hv w hw e
    by_contra hne
    have p := hf v hv
    have q := hf w hw
    rw [← e] at q
    exact hxb (h.uniq p.1 hb hne p.2.2 q.2.2 (mem_inter.1 hv).2 (mem_inter.1 hw).2 ▸ p.2.1)
  have himg : (K ∩ b).image f = {c ∈ T | x ∈ c} := by
    refine eq_of_subset_of_card_le (fun c hc => ?_) ?_
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hc
      have := hf v hv; simp [this.1, this.2.1]
    · rw [card_image_of_injOn hinj, h.trace hb hK hy hyb]; exact h.deg x
  have : a ∈ (K ∩ b).image f := by rw [himg]; simp [ha, hxa]
  obtain ⟨v, hv, rfl⟩ := mem_image.1 this
  exact ⟨v, (mem_inter.1 hv).1, (hf v hv).2.2, (mem_inter.1 hv).2⟩

/-- "Two points are joined" is transitive, so in a component any two points are joined. -/
theorem Ext.trans (h : Ext T T' m) {a b c : Finset α} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : (a ∩ b).Nonempty) (hbc : (b ∩ c).Nonempty) : (a ∩ c).Nonempty := by
  obtain ⟨x, hx⟩ := hab
  obtain ⟨y, hy⟩ := hbc
  rw [mem_inter] at hx hy
  obtain ⟨K, hK, hxK, hyK⟩ := (h.join x y).1 ⟨b, hb, hx.2, hy.1⟩
  obtain ⟨u, -, h1, h2⟩ := h.meet_in ha hc hK hxK hx.1 hyK hy.2
  exact ⟨u, mem_inter.2 ⟨h1, h2⟩⟩

/-- Two lines of a plane have a common point. -/
theorem Ext.lines_meet (h : Ext T T' m) {K : Finset α} (hK : K ∈ T') {u v : α} (hu : u ∈ K)
    (hv : v ∈ K) : ∃ a ∈ T, u ∈ a ∧ v ∈ a := (h.join u v).2 ⟨K, hK, hu, hv⟩

/-- **The axiom of Veblen and Young.** Let `x ≠ y` be lines on a point `c`. If a line `u` meets `x`
in `d` and `y` in `e`, both different from `c`, and `v` is another such line, then `u` and `v` have a
common point. All four lines lie in one plane. -/
theorem Ext.veblen (h : Ext T T' m) {c d e d' e' : Finset α} (hc : c ∈ T) (hd : d ∈ T) (he : e ∈ T)
    (hd' : d' ∈ T) (he' : e' ∈ T) {x y u v : α} (hxc : x ∈ c) (hyc : y ∈ c)
    (hxd : x ∈ d) (hud : u ∈ d) (hye : y ∈ e) (hue : u ∈ e) (hde : d ≠ e)
    (hxd' : x ∈ d') (hvd' : v ∈ d') (hye' : y ∈ e') (hve' : v ∈ e') (hde' : d' ≠ e') :
    (∃ K ∈ T', x ∈ K ∧ y ∈ K ∧ u ∈ K ∧ v ∈ K) ∧ ∃ a ∈ T, u ∈ a ∧ v ∈ a := by
  obtain ⟨K, hK, hxK, hyK⟩ := (h.join x y).1 ⟨c, hc, hxc, hyc⟩
  have key : ∀ {d e : Finset α} {u : α}, d ∈ T → e ∈ T → x ∈ d → u ∈ d → y ∈ e → u ∈ e → d ≠ e →
      u ∈ K := by
    intro d e u hd he hxd hud hye hue hde
    obtain ⟨w, hw, h1, h2⟩ := h.meet_in hd he hK hxK hxd hyK hye
    by_cases huw : u = w
    · exact huw ▸ hw
    · exact absurd (h.uniq hd he huw hud h1 hue h2) hde
  have hu := key hd he hxd hud hye hue hde
  have hv := key hd' he' hxd' hvd' hye' hve' hde'
  exact ⟨⟨K, hK, hxK, hyK, hu, hv⟩, h.lines_meet hK hu hv⟩

/-- Every line has exactly `m` points. -/
theorem Ext.line_card (h : Ext T T' m) {a : Finset α} (ha : a ∈ T) {x : α} (hx : x ∈ a) :
    #{b ∈ T | x ∈ b} = m := by
  obtain ⟨K, hK, hxK, -⟩ := (h.join x x).1 ⟨a, ha, hx, hx⟩
  refine le_antisymm (h.deg x) ?_
  by_contra hlt
  have h2 := h.two
  have cov : K.erase x ⊆ {j ∈ T | x ∈ j}.biUnion fun j => (K ∩ j).erase x := by
    intro y hy
    obtain ⟨j, hj, h1, h2⟩ := (h.join x y).2 ⟨K, hK, hxK, mem_of_mem_erase hy⟩
    exact mem_biUnion.2 ⟨j, by simp [hj, h1], by simp_all⟩
  have e := (card_le_card cov).trans (card_biUnion_le_card_mul _ _ (m - 1) fun j hj => by
    have hj := mem_filter.1 hj
    rw [card_erase_of_mem (mem_inter.2 ⟨hxK, hj.2⟩), h.trace hj.1 hK hxK hj.2])
  rw [card_erase_of_mem hxK, h.size' K hK, Nat.add_sub_cancel] at e
  have := Nat.le_of_mul_le_mul_right e (show 0 < m - 1 by omega)
  omega

/-- Each component has `q³ + q² + q + 1` points, `q = m - 1`. -/
theorem Ext.component_card (h : Ext T T' m) {a : Finset α} (ha : a ∈ T) :
    #{b ∈ T | (a ∩ b).Nonempty} = (m - 1) ^ 3 + (m - 1) ^ 2 + (m - 1) + 1 := by
  have h2 := h.two
  have hane : a.Nonempty := card_pos.1 (by rw [h.size a ha]; omega)
  have hmem : a ∈ ({b ∈ T | (a ∩ b).Nonempty} : Finset _) := by simp [ha, hane]
  have : {b ∈ T | (a ∩ b).Nonempty}.erase a = a.biUnion fun x => {b ∈ T | x ∈ b}.erase a := by
    ext b
    simp only [mem_erase, mem_filter, mem_biUnion]
    constructor
    · rintro ⟨h1, h2, x, hx⟩
      exact ⟨x, (mem_inter.1 hx).1, h1, h2, (mem_inter.1 hx).2⟩
    · rintro ⟨x, hx, h1, h2, h3⟩
      exact ⟨h1, h2, x, mem_inter.2 ⟨hx, h3⟩⟩
  have c : #({b ∈ T | (a ∩ b).Nonempty}.erase a) = #a * (m - 1) := by
    rw [this, card_biUnion]
    · refine (sum_const_nat fun x hx => ?_)
      rw [card_erase_of_mem (by simp [ha, hx]), h.line_card ha hx]
    · intro x hx y hy hxy
      rw [Function.onFun, disjoint_left]
      intro b hb hb'
      simp only [mem_erase, mem_filter] at hb hb'
      exact hb.1 (h.uniq hb.2.1 ha hxy hb.2.2 hb'.2.2 hx hy)
  rw [card_erase_of_mem hmem, h.size a ha] at c
  have hpos := card_pos.2 ⟨a, hmem⟩
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have : (q + 1) * q + 1 = q ^ 2 + q + 1 := by ring
  have e : ((q + 1) * q + 1) * q = q ^ 3 + q ^ 2 + q := by ring
  omega

/-- **Triple systems.** For `m = 2` the exchange is a Pasch switch. -/
theorem Ext.pasch (h : Ext T T' 2) {b : Finset α} (hb : b ∈ T) :
    ∃ x y z u v w, b = {x, y, z} ∧ {x, u, v} ∈ T ∧ {y, u, w} ∈ T ∧ {z, v, w} ∈ T ∧
      {x, y, u} ∈ T' ∧ {x, z, v} ∈ T' ∧ {y, z, w} ∈ T' ∧ {u, v, w} ∈ T' := by
  have hs : ∀ b ∈ T, #b = 3 := fun b hb => h.size b hb
  have hs' : ∀ b ∈ T', #b = 3 := fun b hb => h.size' b hb
  -- the other block on a point
  have oth : ∀ x ∈ b, ∃ c ∈ T, c ≠ b ∧ x ∈ c := fun x hx => by
    obtain ⟨c, hc, hne⟩ := exists_mem_ne (show 1 < #{b ∈ T | x ∈ b} by rw [h.line_card hb hx]; omega) b
    exact ⟨c, (mem_filter.1 hc).1, hne, (mem_filter.1 hc).2⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, hbe⟩ := card_eq_three.1 (hs b hb)
  have hx : x ∈ b := by simp [hbe]
  have hy : y ∈ b := by simp [hbe]
  have hz : z ∈ b := by simp [hbe]
  obtain ⟨c, hc, hcb, hxc⟩ := oth x hx
  obtain ⟨d, hd, hdb, hyd⟩ := oth y hy
  obtain ⟨e, he, heb, hze⟩ := oth z hz
  have no : ∀ {c}, c ∈ T → c ≠ b → ∀ {p q}, p ∈ b → q ∈ b → p ≠ q → p ∈ c → q ∉ c :=
    fun hc hcb p q hp hq hpq h1 h2 => hcb (h.uniq hc hb hpq h1 h2 hp hq)
  have ne : ∀ {c d}, c ∈ T → c ≠ b → ∀ {p q}, p ∈ b → q ∈ b → p ≠ q → p ∈ c → q ∈ d → c ≠ d :=
    fun hc hcb p q hp hq hpq h1 h2 e => no hc hcb hp hq hpq h1 (e ▸ h2)
  -- the plane on two points of `b` contains the common point of the two other blocks
  have pl : ∀ {p q c d}, p ∈ b → q ∈ b → p ≠ q → c ∈ T → c ≠ b → d ∈ T → d ≠ b → p ∈ c → q ∈ d →
      ∃ u, u ∈ c ∧ u ∈ d ∧ u ≠ p ∧ u ≠ q ∧ {p, q, u} ∈ T' := by
    intro p q c d hp hq hpq hc hcb hd hdb hpc hqd
    obtain ⟨K, hK, hpK, hqK⟩ := (h.join p q).1 ⟨b, hb, hp, hq⟩
    obtain ⟨u, huK, huc, hud⟩ := h.meet_in hc hd hK hpK hpc hqK hqd
    have h1 : u ≠ p := fun e => no hd hdb hq hp hpq.symm hqd (e ▸ hud)
    have h2 : u ≠ q := fun e => no hc hcb hp hq hpq hpc (e ▸ huc)
    refine ⟨u, huc, hud, h1, h2, ?_⟩
    have : ({p, q, u} : Finset α) = K := eq_of_subset_of_card_le
      (by intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption)
      (by rw [hs' K hK, card_eq_three.2 ⟨p, q, u, hpq, h1.symm, h2.symm, rfl⟩])
    rw [this]; exact hK
  obtain ⟨u, huc, hud, hux, huy, hU⟩ := pl hx hy hxy hc hcb hd hdb hxc hyd
  obtain ⟨v, hvc, hve, hvx, hvz, hV⟩ := pl hx hz hxz hc hcb he heb hxc hze
  obtain ⟨w, hwd, hwe, hwy, hwz, hW⟩ := pl hy hz hyz hd hdb he heb hyd hze
  have cd := ne hc hcb hx hy hxy hxc hyd
  have ce := ne hc hcb hx hz hxz hxc hze
  have de := ne hd hdb hy hz hyz hyd hze
  -- a point on three of the blocks `b, c, d, e` is impossible
  have three : ∀ p, ¬ (p ∈ c ∧ p ∈ d ∧ p ∈ e) := fun p ⟨h1, h2, h3⟩ => by
    have : ({c, d, e} : Finset (Finset α)) ⊆ {b ∈ T | p ∈ b} := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [*]
    have := (card_le_card this).trans (h.deg p)
    rw [card_eq_three.2 ⟨c, d, e, cd, ce, de, rfl⟩] at this
    omega
  have huv : u ≠ v := fun e => three u ⟨huc, hud, e ▸ hve⟩
  have huw : u ≠ w := fun e => three u ⟨huc, hud, e ▸ hwe⟩
  have hvw : v ≠ w := fun e => three v ⟨hvc, e ▸ hwd, hve⟩
  have tri : ∀ {c p q r}, c ∈ T → p ∈ c → q ∈ c → r ∈ c → p ≠ q → p ≠ r → q ≠ r → {p, q, r} ∈ T := by
    intro c p q r hc hp hq hr h1 h2 h3
    have : ({p, q, r} : Finset α) = c := eq_of_subset_of_card_le
      (by intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption)
      (by rw [hs c hc, card_eq_three.2 ⟨p, q, r, h1, h2, h3, rfl⟩])
    rw [this]; exact hc
  refine ⟨x, y, z, u, v, w, hbe, tri hc hxc huc hvc hux.symm hvx.symm huv,
    tri hd hyd hud hwd huy.symm hwy.symm huw, tri he hze hve hwe hvz.symm hwz.symm hvw, hU, hV, hW, ?_⟩
  obtain ⟨K, hK, huK, hvK⟩ := (h.join u v).1 ⟨c, hc, huc, hvc⟩
  obtain ⟨t, htK, htd, hte⟩ := h.meet_in hd he hK huK hud hvK hve
  have : t = w := by
    by_contra hne
    exact de (h.uniq hd he hne htd hwd hte hwe)
  subst this
  have : ({u, v, t} : Finset α) = K := eq_of_subset_of_card_le
    (by intro s hs; simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> assumption)
    (by rw [hs' K hK, card_eq_three.2 ⟨u, v, t, huv, huw, hvw, rfl⟩])
  rw [this]; exact hK

end Forced
