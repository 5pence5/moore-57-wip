import NearProjective

/-!
# Near-projective Steiner triple systems: Conjecture 14.1 of Malachevsky

Everything is stated for a Steiner triple system given by its blocks.
-/

open Finset

namespace NearProjective

/-- A Steiner triple system: three-point blocks, each pair of points in exactly one. -/
structure STS (X : Type*) [DecidableEq X] where
  blocks : Finset (Finset X)
  card_three : ∀ b ∈ blocks, #b = 3
  unique : ∀ x y, x ≠ y → ∃! b, b ∈ blocks ∧ x ∈ b ∧ y ∈ b

namespace STS

variable {X : Type*} [Fintype X] [DecidableEq X] (S : STS X)

/-- A Fano subsystem: seven points that contain the third point of any two of them. -/
def IsFano (F : Finset X) : Prop :=
  #F = 7 ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∃ z ∈ F, {x, y, z} ∈ S.blocks

/-- Independent triples: three points that are not a block. -/
def indep : Finset (Finset X) := {t ∈ powersetCard 3 univ | t ∉ S.blocks}

open Classical in
/-- Independent triples that lie in a Fano subsystem. -/
noncomputable def fanoTriples : Finset (Finset X) := {t ∈ S.indep | ∃ F, S.IsFano F ∧ t ⊆ F}

/-- The share of independent triples that lie in a Fano subsystem. -/
noncomputable def rhoP : ℚ := #S.fanoTriples / #S.indep

/-- The pair `p` has its third point in `U`, and `φ` respects the block. -/
def Respected {n : ℕ} (U : Finset X) (φ : X → Fin n → ZMod 2) (p : Finset X) : Prop :=
  ∃ x y, p = {x, y} ∧ ∃ z ∈ U, {x, y, z} ∈ S.blocks ∧ φ z = φ x + φ y

open Classical in
/-- The number of pairs in `U` that are not respected. -/
noncomputable def badPairs {n : ℕ} (U : Finset X) (φ : X → Fin n → ZMod 2) : ℕ :=
  #{p ∈ powersetCard 2 U | ¬ S.Respected U φ p}

/-- Partial-core distance to the projective system on the nonzero vectors of `F_2^n`, for the
comparison `φ` on `U`. -/
noncomputable def Dpc {n : ℕ} (U : Finset X) (φ : X → Fin n → ZMod 2) : ℚ :=
  let N : ℚ := max (Fintype.card X : ℚ) (2 ^ n - 1)
  ((#Uᶜ : ℚ) + #{w : Fin n → ZMod 2 | w ≠ 0 ∧ w ∉ U.image φ}) / N +
    2 * S.badPairs U φ / (N * (N - 1))

/-! ### The Steiner loop -/

lemma exists_third {x y : X} (h : x ≠ y) : ∃ z, {x, y, z} ∈ S.blocks := by
  obtain ⟨b, ⟨hb, hx, hy⟩, -⟩ := S.unique x y h
  have h3 := S.card_three b hb
  have : #((b.erase x).erase y) = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨h.symm, hy⟩), card_erase_of_mem hx, h3]
  obtain ⟨z, hz⟩ := card_eq_one.1 this
  refine ⟨z, ?_⟩
  have : b = {x, y, z} := by
    rw [← insert_erase hx, ← insert_erase (mem_erase.2 ⟨h.symm, hy⟩ : y ∈ b.erase x), hz]
  rwa [← this]

omit [Fintype X] in
lemma ne_of_block {x y z : X} (h : {x, y, z} ∈ S.blocks) : x ≠ y ∧ x ≠ z ∧ y ≠ z :=
  card_eq_three_iff_ne.1 (S.card_three _ h)
where
  card_eq_three_iff_ne {x y z : X} : #({x, y, z} : Finset X) = 3 ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
      · rw [insert_eq_of_mem (mem_insert_self _ _)] at h
        have := card_le_two (a := x) (b := z); omega
      · rw [insert_eq_of_mem (by simp)] at h
        have := card_le_two (a := y) (b := x); omega
      · rw [pair_eq_singleton] at h
        have := card_le_two (a := x) (b := y); omega
    · rintro ⟨a, b, c⟩; exact card_eq_three.2 ⟨x, y, z, a, b, c, rfl⟩

omit [Fintype X] in
lemma third_unique {x y z w : X} (h : {x, y, z} ∈ S.blocks) (h' : {x, y, w} ∈ S.blocks) :
    z = w := by
  obtain ⟨a, b, c⟩ := S.ne_of_block h
  have := (S.unique x y a).unique ⟨h, by simp, by simp⟩ ⟨h', by simp, by simp⟩
  have hz : z ∈ ({x, y, w} : Finset X) := by rw [← this]; simp
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact absurd rfl b
  · exact absurd rfl c
  · rfl

open Classical in
/-- The product of the Steiner loop; `none` is the identity. -/
noncomputable def op : Option X → Option X → Option X
  | none, b => b
  | some x, none => some x
  | some x, some y => if h : x = y then none else some (S.exists_third h).choose

lemma op_some {x y z : X} (h : {x, y, z} ∈ S.blocks) : S.op (some x) (some y) = some z := by
  have hxy := (S.ne_of_block h).1
  simp only [op, dif_neg hxy, Option.some.injEq]
  exact S.third_unique (S.exists_third hxy).choose_spec h

lemma op_self (x : Option X) : S.op x x = none := by cases x <;> simp [op]

lemma loop : IsSteinerLoop S.op none where
  one x := by simp [op]
  comm x y := by
    cases x with
    | none => cases y <;> simp [op]
    | some x =>
      cases y with
      | none => simp [op]
      | some y =>
        by_cases h : x = y
        · rw [h]
        · obtain ⟨z, hz⟩ := S.exists_third h
          rw [S.op_some hz, S.op_some (z := z) (by rwa [insert_comm])]
  inv x y := by
    cases x with
    | none => simp [op]
    | some x =>
      cases y with
      | none => simp [op]
      | some y =>
        by_cases h : x = y
        · rw [h, op_self]; simp [op]
        · obtain ⟨z, hz⟩ := S.exists_third h
          rw [S.op_some hz, S.op_some (z := y) (by rwa [pair_comm])]

end STS

/-- In a Steiner loop, three elements inside a closed set of eight associate. -/
lemma assoc_of_eight {L : Type*} [DecidableEq L] {op : L → L → L} {e : L}
    (h : IsSteinerLoop op e) (F : Finset L) (hF : #F = 8) (he : e ∈ F)
    (hc : ∀ x ∈ F, ∀ y ∈ F, op x y ∈ F) {x y z : L} (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F)
    (x0 : x ≠ e) (y0 : y ≠ e) (z0 : z ≠ e) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hi : op x y ≠ z) : op (op x y) z = op x (op y z) := by
  have inj : ∀ {a b c : L}, op a b = op a c → b = c := fun {a b c} H => by
    rw [← h.inv a b, H, h.inv]
  have sq : ∀ a, op a a = e := fun a => by
    have := h.inv a e; rwa [h.comm a e, h.one] at this
  have r1 : ∀ a, op a e = a := fun a => by rw [h.comm, h.one]
  have mv : ∀ {a b c : L}, op a b = c → op a c = b := fun {a b c} H => by rw [← H, h.inv]
  have cm := h.comm
  -- the seven known elements
  have a1 : op x y ≠ e := fun H => xy (by rw [← r1 x, ← H, h.inv])
  have a2 : op y z ≠ e := fun H => yz (by rw [← r1 y, ← H, h.inv])
  have a3 : op x z ≠ e := fun H => xz (by rw [← r1 x, ← H, h.inv])
  have b1 : op x y ≠ x := fun H => y0 (inj (H.trans (r1 x).symm))
  have b2 : op x y ≠ y := fun H => x0 (inj (((cm y x).trans H).trans (r1 y).symm))
  have b3 : op y z ≠ y := fun H => z0 (inj (H.trans (r1 y).symm))
  have b4 : op y z ≠ z := fun H => y0 (inj (((cm z y).trans H).trans (r1 z).symm))
  have b5 : op x z ≠ x := fun H => z0 (inj (H.trans (r1 x).symm))
  have b6 : op x z ≠ z := fun H => x0 (inj (((cm z x).trans H).trans (r1 z).symm))
  have b7 : op y z ≠ x := fun H => hi (by rw [cm]; exact mv H)
  have b8 : op x z ≠ y := fun H => hi (mv H)
  have c1 : op x y ≠ op y z := fun H => xz (inj ((cm y x).trans H))
  have c2 : op x y ≠ op x z := fun H => yz (inj H)
  have c3 : op y z ≠ op x z := fun H => xy (inj (((cm z y).trans H).trans (cm x z))).symm
  let K : Finset L := {e, x, y, z, op x y, op y z, op x z}
  have hK : #K = 7 := by
    simp only [K]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals simp only [mem_insert, mem_singleton, not_or]
    · exact c3
    · exact ⟨c1, c2⟩
    · exact ⟨hi.symm, b4.symm, b6.symm⟩
    · exact ⟨yz, b2.symm, b3.symm, b8.symm⟩
    · exact ⟨xy, xz, b1.symm, b7.symm, b5.symm⟩
    · exact ⟨x0.symm, y0.symm, z0.symm, a1.symm, a2.symm, a3.symm⟩
  have hKF : K ⊆ F := by
    intro w hw
    simp only [K, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [he, hx, hy, hz, hc _ hx _ hy, hc _ hy _ hz, hc _ hx _ hz]
  have h1 : #(F \ K) = 1 := by rw [card_sdiff_of_subset hKF]; omega
  refine card_le_one.1 h1.le _ (mem_sdiff.2 ⟨hc _ (hc _ hx _ hy) _ hz, ?_⟩) _
    (mem_sdiff.2 ⟨hc _ hx _ (hc _ hy _ hz), ?_⟩)
  · simp only [K, mem_insert, mem_singleton, not_or]
    refine ⟨fun H => hi ?_, fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_,
      fun H => ?_⟩
    · have := mv H; rwa [r1] at this
    · have := mv H; rw [cm, h.inv] at this; exact yz this
    · have := mv H; rw [cm, cm x y, h.inv] at this; exact xz this
    · rw [cm] at H; exact a1 (inj (H.trans (r1 z).symm))
    · exact z0 (inj (H.trans (r1 _).symm))
    · rw [cm, cm y z] at H; exact b2 (inj H)
    · rw [cm, cm x z] at H; exact b1 (inj H)
  · simp only [K, mem_insert, mem_singleton, not_or]
    refine ⟨fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_,
      fun H => ?_⟩
    · have := mv H; rw [r1] at this; exact b7 this.symm
    · exact a2 (inj (H.trans (r1 x).symm))
    · exact c1 (mv H)
    · exact c3 (mv H).symm
    · exact b3 (inj H)
    · rw [cm] at H; exact x0 (inj (H.trans (r1 _).symm))
    · exact b4 (inj H)

namespace STS
variable {X : Type*} [Fintype X] [DecidableEq X] (S : STS X)

lemma assoc_of_fano {F : Finset X} (hF : S.IsFano F) {x y z : X} (hx : x ∈ F) (hy : y ∈ F)
    (hz : z ∈ F) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (hb : {x, y, z} ∉ S.blocks) :
    S.op (S.op (some x) (some y)) (some z) = S.op (some x) (S.op (some y) (some z)) := by
  have hm : ∀ {w}, w ∈ F → some w ∈ insertNone F := fun hw => by simpa using hw
  refine assoc_of_eight S.loop (insertNone F) (by rw [card_insertNone, hF.1]) (by simp) ?_
    (hm hx) (hm hy) (hm hz) (by simp) (by simp) (by simp) (by simpa using xy) (by simpa using xz)
    (by simpa using yz) ?_
  · rintro (_ | a) ha (_ | b) hb
    · simp [op]
    · simpa [op] using hb
    · simpa [op] using ha
    · by_cases hab : a = b
      · rw [hab, op_self]; simp
      · obtain ⟨c, hc, hB⟩ := hF.2 a (by simpa using ha) b (by simpa using hb) hab
        rw [S.op_some hB]; exact hm hc
  · obtain ⟨w, hw⟩ := S.exists_third xy
    rw [S.op_some hw]; rintro H
    exact hb (Option.some.inj H ▸ hw)

lemma T_le : T S.op ≤ 6 * #(S.indep \ S.fanoTriples) := by
  classical
  let W : Finset (X × X × X) := {t | ({t.1, t.2.1, t.2.2} : Finset X) ∈ S.indep \ S.fanoTriples}
  have h1 : T S.op ≤ #W := by
    refine card_le_card_of_surjOn
      (fun t : X × X × X => ((some t.1, some t.2.1, some t.2.2) : Option X × Option X × Option X)) ?_
    rintro ⟨p, q, r⟩ ht
    have ht' : S.op (S.op p q) r ≠ S.op p (S.op q r) := by simpa using ht
    have o1 := S.loop.one
    have o2 : ∀ a, S.op a none = a := fun a => by rw [S.loop.comm, o1]
    cases p with
    | none => exact absurd (by rw [o1, o1]) ht'
    | some x =>
    cases q with
    | none => exact absurd (by rw [o1, o2]) ht'
    | some y =>
    cases r with
    | none => exact absurd (by rw [o2, o2]) ht'
    | some z =>
    have xy : x ≠ y := by
      rintro rfl; exact ht' (by rw [S.loop.inv, op_self, o1])
    have yz : y ≠ z := by
      rintro rfl
      exact ht' (by rw [S.loop.comm (S.op _ _), S.loop.comm (some x), S.loop.inv, op_self, o2])
    have xz : x ≠ z := by
      rintro rfl
      exact ht' (by rw [S.loop.comm (S.op _ _), S.loop.comm (some y)])
    have hb : {x, y, z} ∉ S.blocks := fun hb => by
      apply ht'
      have hb' : {y, z, x} ∈ S.blocks := by
        have : ({y, z, x} : Finset X) = {x, y, z} := by ext; simp; tauto
        rwa [this]
      rw [S.op_some hb, S.op_some hb', op_self, op_self]
    refine ⟨(x, y, z), ?_, rfl⟩
    simp only [W, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_sdiff]
    refine ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,
      card_eq_three.2 ⟨x, y, z, xy, xz, yz, rfl⟩⟩, hb⟩, fun hf => ?_⟩
    obtain ⟨-, F, hF, hs⟩ := mem_filter.1 hf
    exact ht' (S.assoc_of_fano hF (hs (by simp)) (hs (by simp)) (hs (by simp)) xy xz yz hb)
  refine h1.trans ?_
  refine card_le_mul_card_image_of_maps_to (f := fun t : X × X × X => ({t.1, t.2.1, t.2.2} : Finset X))
    (fun t ht => (mem_filter.1 ht).2) 6 ?_
  intro s hs
  have h3 := (mem_powersetCard.1 (mem_filter.1 (mem_sdiff.1 hs).1).1).2
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := card_eq_three.1 h3
  refine (card_le_card (t := {(u, v, w), (u, w, v), (v, u, w), (v, w, u), (w, u, v), (w, v, u)})
    ?_).trans card_le_six
  rintro ⟨x, y, z⟩ ht
  have hE : ({x, y, z} : Finset X) = {u, v, w} := (mem_filter.1 ht).2
  obtain ⟨xy, xz, yz⟩ := ne_of_block.card_eq_three_iff_ne.1 (hE ▸ h3)
  have hx : x ∈ ({u, v, w} : Finset X) := hE ▸ (by simp)
  have hy : y ∈ ({u, v, w} : Finset X) := hE ▸ (by simp)
  have hz : z ∈ ({u, v, w} : Finset X) := hE ▸ (by simp)
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hx hy hz ⊢
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> simp_all

lemma indep_le : 6 * #S.indep + 2 * (Fintype.card X * (Fintype.card X - 1)) ≤
    Fintype.card X * (Fintype.card X - 1) * (Fintype.card X - 1) := by
  classical
  set v := Fintype.card X with hv
  have h1 : #S.indep + #S.blocks = v.choose 3 := by
    rw [hv, ← card_univ, ← card_powersetCard,
      ← card_filter_add_card_filter_not (s := powersetCard 3 (univ : Finset X)) (· ∉ S.blocks)]
    congr 2
    ext b; simp only [mem_filter, mem_powersetCard, subset_univ, true_and, not_not]
    exact ⟨fun h => ⟨S.card_three b h, h⟩, fun h => h.2⟩
  have h2 : v * (v - 1) ≤ 6 * #S.blocks := by
    have : #(univ : Finset X).offDiag = v * (v - 1) := by
      rw [offDiag_card, card_univ, ← hv, Nat.mul_sub_one]
    rw [← this]
    have hc : ∀ p : X × X, p.1 ≠ p.2 → ∃ b ∈ S.blocks, p.1 ∈ b ∧ p.2 ∈ b := fun p hp => by
      obtain ⟨b, hb, -⟩ := S.unique _ _ hp; exact ⟨b, hb⟩
    choose! g hg using hc
    refine card_le_mul_card_image_of_maps_to (f := g)
      (fun p hp => (hg p (mem_offDiag.1 hp).2.2).1) 6 ?_
    intro b hb
    have : #b.offDiag = 6 := by rw [offDiag_card, S.card_three b hb]
    rw [← this]
    refine card_le_card fun p hp => ?_
    obtain ⟨hp1, rfl⟩ := mem_filter.1 hp
    have hne := (mem_offDiag.1 hp1).2.2
    exact mem_offDiag.2 ⟨(hg p hne).2.1, (hg p hne).2.2, hne⟩
  have h3 : v * (v - 1) * (v - 2) = 6 * v.choose 3 := by
    have := Nat.descFactorial_eq_factorial_mul_choose v 3
    rw [show Nat.factorial 3 = 6 from rfl] at this
    rw [← this]; simp [Nat.descFactorial]; ring
  rcases Nat.lt_or_ge v 2 with hv2 | hv2
  · have : v.choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have : #S.indep = 0 := by omega
    rw [this]; interval_cases v <;> simp
  · clear_value v
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 2 := ⟨v - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show w + 2 - 1 = w + 1 by omega] at *
    nlinarith

end STS

/-- an elementary abelian 2-group is a space of vectors -/
lemma vectors {Q : Type*} [Group Q] [Fintype Q] (h : ∀ g : Q, g * g = 1) :
    ∃ (n : ℕ) (E : Q ≃ (Fin n → ZMod 2)), ∀ a b, E (a * b) = E a + E b := by
  let _ : CommGroup Q := { ‹Group Q› with
    mul_comm := fun a b => by
      have h1 : ∀ g : Q, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_left (h g)
      rw [← h1 (a * b), mul_inv_rev, h1, h1] }
  let _ : Module (ZMod 2) (Additive Q) := AddCommGroup.zmodModule (n := 2) (fun x => by
    rw [two_nsmul]; exact h x.toMul)
  let b := Module.finBasis (ZMod 2) (Additive Q)
  exact ⟨_, Additive.ofMul.trans b.equivFun.toEquiv, fun x y => b.equivFun.map_add _ _⟩

namespace STS
variable {X : Type*} [Fintype X] [DecidableEq X] (S : STS X)

/-- **Conjecture 14.1 of Malachevsky (2026)**, with `C = 297` and `ε₀ = 1/576`, and for every
number of points. -/
theorem conjecture (hρ : 576 * (1 - S.rhoP) ≤ 1) :
    ∃ (n : ℕ) (U : Finset X) (φ : X → Fin n → ZMod 2),
      Set.InjOn φ U ∧ (∀ x ∈ U, φ x ≠ 0) ∧ S.Dpc U φ ≤ 297 * (1 - S.rhoP) := by
  classical
  have hsub : S.fanoTriples ⊆ S.indep := filter_subset _ _
  set v := Fintype.card X with hv
  have hm : Fintype.card (Option X) = v + 1 := Fintype.card_option
  have hN0 : 0 < #S.indep := by
    by_contra h0
    have : #S.indep = 0 := by omega
    rw [rhoP, this] at hρ; norm_num at hρ
  have hNq : (0 : ℚ) < #S.indep := by exact_mod_cast hN0
  have hil := S.indep_le
  rw [← hv] at hil
  have hv4 : 4 ≤ v := by
    by_contra h; push Not at h; interval_cases v <;> omega
  have hδ : (1 - S.rhoP) * #S.indep = #(S.indep \ S.fanoTriples) := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), rhoP]; field_simp
  set δ := 1 - S.rhoP with hδd
  have hδ0 : 0 ≤ δ := by
    by_contra h; push Not at h
    have : (0 : ℚ) ≤ #(S.indep \ S.fanoTriples) := Nat.cast_nonneg _
    nlinarith
  have hvq : (4 : ℚ) ≤ v := by exact_mod_cast hv4
  have hT : (T S.op : ℚ) ≤ δ * (v * (v - 1) * (v - 3)) := by
    have h1 : (T S.op : ℚ) ≤ 6 * #(S.indep \ S.fanoTriples) := by exact_mod_cast S.T_le
    have h2 : (6 : ℚ) * #S.indep ≤ v * (v - 1) * (v - 3) := by
      have : (6 * #S.indep + 2 * (v * (v - 1)) : ℚ) ≤ v * (v - 1) * (v - 1) := by
        have := hil
        zify [show 1 ≤ v by omega] at this
        exact_mod_cast this
      linarith
    rw [← hδ] at h1
    nlinarith
  have hb : 6 * #(Bad S.loop) ≤ Fintype.card (Option X) := by
    have h1 := bad_count S.loop
    rw [hm] at h1 ⊢
    have h1q : ((v : ℚ) + 1) ^ 2 * #(Bad S.loop) ≤ 96 * T S.op := by exact_mod_cast h1
    have h2 : (v : ℚ) * (v - 1) * (v - 3) ≤ (v + 1) ^ 3 := by nlinarith [sq_nonneg (v : ℚ)]
    have h3 : 576 * (T S.op : ℚ) ≤ (v + 1) ^ 3 := by
      have p0 : (0 : ℚ) ≤ v * (v - 1) * (v - 3) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have p1 := mul_le_mul_of_nonneg_right hρ p0
      linarith
    have h4 : ((v : ℚ) + 1) ^ 2 * (6 * #(Bad S.loop)) ≤ (v + 1) ^ 2 * (v + 1) := by nlinarith
    have h5 := le_of_mul_le_mul_left h4 (by positivity)
    exact_mod_cast h5
  obtain ⟨Q, _, _, ψ, -, -, hsq, hψ, h1, -, ⟨k, h3, h4⟩, h5, hone⟩ := few_bad S.loop hb
  obtain ⟨n, E, hE⟩ := vectors hsq
  have hE1 : E 1 = 0 := by have := hE 1 1; rw [mul_one] at this; simpa using this
  rw [hm] at h1 h3 h4 h5
  have hge := good_e S.loop
  let φ : X → Fin n → ZMod 2 := fun x =>
    if h : Good S.loop (some x) then E (ψ ⟨some x, h⟩) else 0
  have hφ : ∀ x (h : Good S.loop (some x)), φ x = E (ψ ⟨some x, h⟩) := fun x h => dif_pos h
  let U : Finset X := {x | Good S.loop (some x)}
  have hU : ∀ x, x ∈ U ↔ Good S.loop (some x) := fun x => by simp [U]
  have inj : Set.InjOn φ U := by
    intro x hx y hy hxy
    rw [hφ x ((hU x).1 hx), hφ y ((hU y).1 hy)] at hxy
    exact Option.some.inj (congrArg Subtype.val (hψ (E.injective hxy)))
  have hne : ∀ x ∈ U, φ x ≠ 0 := by
    intro x hx h0
    rw [hφ x ((hU x).1 hx), ← hE1, ← hone hge] at h0
    exact absurd (congrArg Subtype.val (hψ (E.injective h0))) (by simp)
  refine ⟨n, U, φ, inj, hne, ?_⟩
  -- sizes
  have c1 : #Uᶜ = #(Bad S.loop) := by
    refine card_bij (fun x _ => some x) ?_ (fun a _ b _ h => Option.some.inj h) ?_
    · intro x hx
      exact mem_filter.2 ⟨mem_univ _, fun h => (mem_compl.1 hx) ((hU x).2 h)⟩
    · rintro (_ | x) hx
      · exact absurd hge (mem_filter.1 hx).2
      · exact ⟨x, mem_compl.2 fun h => (mem_filter.1 hx).2 ((hU x).1 h), rfl⟩
  have c2 : #U + #Uᶜ = v := card_add_card_compl U
  have c3 : #{w : Fin n → ZMod 2 | w ≠ 0 ∧ w ∉ U.image φ} + (#U + 1) = Fintype.card Q := by
    have e1 : ({w : Fin n → ZMod 2 | w ≠ 0 ∧ w ∉ U.image φ} : Finset _) =
        (insert 0 (U.image φ))ᶜ := by ext w; simp [not_or]
    have e2 : #(insert 0 (U.image φ)) = #U + 1 := by
      rw [card_insert_of_notMem, card_image_of_injOn inj]
      intro h; obtain ⟨x, hx, h⟩ := mem_image.1 h; exact hne x hx h
    rw [e1, ← e2, add_comm, card_add_card_compl, Fintype.card_congr E]
  -- pairs
  have c4 : 2 * S.badPairs U φ ≤ Nat.card {p : {x // Good S.loop x} × {x // Good S.loop x} //
        ¬ ∃ hg : Good S.loop (S.op p.1 p.2), ψ ⟨_, hg⟩ = ψ p.1 * ψ p.2} := by
    let O : Finset (X × X) := {p | (p.1 ∈ U ∧ p.2 ∈ U) ∧ p.1 ≠ p.2 ∧ ¬ S.Respected U φ {p.1, p.2}}
    have o1 : 2 * S.badPairs U φ ≤ #O := by
      refine mul_card_image_le_card_of_maps_to (f := fun p : X × X => ({p.1, p.2} : Finset X)) ?_ 2 ?_
      · intro p hp
        obtain ⟨-, ⟨a, b⟩, c, d⟩ := mem_filter.1 hp
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, card_pair c⟩, d⟩
        intro w hw; rcases mem_insert.1 hw with rfl | hw
        · exact a
        · rw [mem_singleton.1 hw]; exact b
      · intro b hb
        obtain ⟨b1, b2⟩ := mem_filter.1 hb
        obtain ⟨b3, b4⟩ := mem_powersetCard.1 b1
        obtain ⟨x, y, xy, rfl⟩ := card_eq_two.1 b4
        have hx : x ∈ U := b3 (by simp)
        have hy : y ∈ U := b3 (by simp)
        rw [← card_pair (show ((x, y) : X × X) ≠ (y, x) by simp [xy])]
        refine card_le_card ?_
        intro p hp
        rcases mem_insert.1 hp with rfl | hp
        · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ⟨hx, hy⟩, xy, b2⟩, rfl⟩
        · rw [mem_singleton.1 hp]
          exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ⟨hy, hx⟩, xy.symm, by
            rwa [pair_comm]⟩, pair_comm _ _⟩
    refine o1.trans ?_
    rw [← Fintype.card_coe O, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun p : O =>
      ⟨(⟨some p.1.1, (hU _).1 (mem_filter.1 p.2).2.1.1⟩,
        ⟨some p.1.2, (hU _).1 (mem_filter.1 p.2).2.1.2⟩), ?_⟩) ?_
    · rintro ⟨hg, hh⟩
      obtain ⟨-, ⟨a, b⟩, c, d⟩ := mem_filter.1 p.2
      obtain ⟨z, hz⟩ := S.exists_third c
      have hop := S.op_some hz
      have hg' : Good S.loop (some z) := hop ▸ hg
      refine d ⟨_, _, rfl, z, (hU z).2 hg', hz, ?_⟩
      rw [hφ z hg', hφ _ ((hU _).1 a), hφ _ ((hU _).1 b), ← hE]
      refine congrArg E (Eq.trans ?_ hh)
      exact congrArg ψ (Subtype.ext hop.symm)
    · intro p q hpq
      simp only [Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at hpq
      exact Subtype.ext (Prod.ext hpq.1 hpq.2)
  -- arithmetic
  set K := Nat.card {p : {x // Good S.loop x} × {x // Good S.loop x} //
        ¬ ∃ hg : Good S.loop (S.op p.1 p.2), ψ ⟨_, hg⟩ = ψ p.1 * ψ p.2}
  set A := #{w : Fin n → ZMod 2 | w ≠ 0 ∧ w ∉ U.image φ}
  have a1 : (v + 1) ^ 2 * (#Uᶜ + A) ≤ 199 * T S.op := by
    have : #Uᶜ + A ≤ 2 * #(Bad S.loop) + k := by omega
    calc _ ≤ (v + 1) ^ 2 * (2 * #(Bad S.loop) + k) := Nat.mul_le_mul_left _ this
      _ ≤ _ := by linarith
  have a2 : (v + 1) * (2 * S.badPairs U φ) ≤ 98 * T S.op := (Nat.mul_le_mul_left _ c4).trans h5
  have a1q : ((v : ℚ) + 1) ^ 2 * (#Uᶜ + A) ≤ 199 * T S.op := by exact_mod_cast a1
  have a2q : ((v : ℚ) + 1) * (2 * S.badPairs U φ) ≤ 98 * T S.op := by exact_mod_cast a2
  have hvN : (v : ℚ) ≤ max (v : ℚ) (2 ^ n - 1) := le_max_left _ _
  unfold Dpc
  simp only [← hv]
  set N : ℚ := max (v : ℚ) (2 ^ n - 1)
  have p1 : ((#Uᶜ : ℚ) + A) / N ≤ 199 * δ := by
    have q1 : (v : ℚ) * (v - 1) * (v - 3) ≤ (v + 1) ^ 2 * v := by nlinarith
    have q2 : ((v : ℚ) + 1) ^ 2 * (#Uᶜ + A) ≤ (v + 1) ^ 2 * (199 * δ * v) := by
      nlinarith [mul_le_mul_of_nonneg_left q1 hδ0]
    have q3 := le_of_mul_le_mul_left q2 (by positivity)
    rw [div_le_iff₀ (by linarith)]
    exact q3.trans (mul_le_mul_of_nonneg_left hvN (by positivity))
  have p2 : 2 * (S.badPairs U φ : ℚ) / (N * (N - 1)) ≤ 98 * δ := by
    have q1 : (v : ℚ) * (v - 1) * (v - 3) ≤ (v + 1) * (v * (v - 1)) := by nlinarith
    have q2 : ((v : ℚ) + 1) * (2 * S.badPairs U φ) ≤ (v + 1) * (98 * δ * (v * (v - 1))) := by
      nlinarith [mul_le_mul_of_nonneg_left q1 hδ0]
    have q3 := le_of_mul_le_mul_left q2 (by positivity)
    have q4 : (v : ℚ) * (v - 1) ≤ N * (N - 1) := by nlinarith
    rw [div_le_iff₀ (by nlinarith)]
    exact q3.trans (mul_le_mul_of_nonneg_left q4 (by positivity))
  linarith

end STS
end NearProjective
