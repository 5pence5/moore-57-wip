import Plane

/-!
# Homologies

If no configuration with given `C`, `l`, `A`, `A'` fails, then a collineation with centre `C` and
axis `l` takes `A` to `A'`.
-/

set_option linter.unusedSectionVars false

open Finset Classical Configuration Configuration.ProjectivePlane

namespace DesarguesGap

variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

lemma exists_two (m : L) (p : P) : ∃ q, q ∈ m ∧ q ≠ p := by
  by_contra hc
  push Not at hc
  have h1 := card_on (P := P) m
  have h2 : #{q : P | q ∈ m} ≤ 1 := card_le_one.2 fun a ha b hb => by
    rw [hc a (by simpa using ha), hc b (by simpa using hb)]
  have := one_lt_order P L
  omega

/-- some point is off both lines, on a given line that is different from them -/
lemma exists_off {m l c : L} (h : m ≠ l) (h' : m ≠ c) : ∃ p, p ∈ m ∧ p ∉ l ∧ p ∉ c := by
  have h1 := card_off2 (P := P) h h' (ml h) (mr h)
  have := one_lt_order P L
  have h2 : 0 < #{p : P | p ∈ m ∧ p ∉ l ∧ p ∉ c} := by rw [h1]; split_ifs <;> omega
  obtain ⟨p, hp⟩ := card_pos.1 h2
  exact ⟨p, by simpa using hp⟩

variable (L) in
/-- points of a line go to points of a line -/
def Col (φ : Equiv.Perm P) : Prop := ∀ m : L, ∃ m' : L, ∀ p ∈ m, φ p ∈ m'

lemma Col.iff {φ : Equiv.Perm P} (h : Col L φ) (m : L) : ∃ m' : L, ∀ p, p ∈ m ↔ φ p ∈ m' := by
  obtain ⟨m', hm⟩ := h m
  refine ⟨m', fun p => ⟨hm p, fun hp => ?_⟩⟩
  have h1 : ({p : P | p ∈ m} : Finset P).map φ.toEmbedding = ({p : P | p ∈ m'} : Finset P) := by
    refine eq_of_subset_of_card_le (fun q hq => ?_) ?_
    · obtain ⟨r, hr, rfl⟩ := mem_map.1 hq
      exact mem_filter.2 ⟨mem_univ _, hm r (mem_filter.1 hr).2⟩
    · rw [card_map, card_on, card_on]
  have h2 : φ p ∈ ({p : P | p ∈ m} : Finset P).map φ.toEmbedding := by
    rw [h1]; exact mem_filter.2 ⟨mem_univ _, hp⟩
  obtain ⟨r, hr, e⟩ := mem_map.1 h2
  exact φ.injective e ▸ (mem_filter.1 hr).2

lemma Col.mul {φ ψ : Equiv.Perm P} (h : Col L φ) (h' : Col L ψ) : Col L (φ * ψ) := fun m => by
  obtain ⟨m1, h1⟩ := h' m
  obtain ⟨m2, h2⟩ := h m1
  exact ⟨m2, fun p hp => h2 _ (h1 p hp)⟩

lemma Col.inv {φ : Equiv.Perm P} (h : Col L φ) : Col L φ⁻¹ := fun m => by
  obtain ⟨p, hp, -⟩ := exists_two m (Classical.choice (ne_P P L))
  obtain ⟨q, hq, hpq⟩ := exists_two m p
  have hne : φ⁻¹ p ≠ φ⁻¹ q := fun e => hpq (φ⁻¹.injective e).symm
  obtain ⟨k, hk⟩ := h.iff (jn L (φ⁻¹ p) (φ⁻¹ q))
  have e1 : p ∈ k := by simpa using (hk _).1 (jl hne)
  have e2 : q ∈ k := by simpa using (hk _).1 (jr hne)
  have : k = m := leq hpq.symm e1 e2 hp hq
  subst this
  exact ⟨_, fun r hr => (hk _).2 (by simpa using hr)⟩

/-- `φ` is a collineation with centre `C` and axis `l` -/
structure Hm (C : P) (l : L) (φ : Equiv.Perm P) : Prop where
  col : Col L φ
  ax : ∀ p ∈ l, φ p = p
  ce : ∀ m : L, C ∈ m → ∀ p ∈ m, φ p ∈ m

section
variable {C : P} {l : L} {A A' X Y : P} {φ ψ : Equiv.Perm P}

lemma Hm.ce' (h : Hm C l φ) {m : L} (hm : C ∈ m) (p : P) : p ∈ m ↔ φ p ∈ m := by
  obtain ⟨m', h1⟩ := h.col.iff m
  obtain ⟨p1, hp, -⟩ := exists_two m C
  obtain ⟨q1, hq, hpq⟩ := exists_two m p1
  have : m' = m := leq (fun e => hpq (φ.injective e).symm) ((h1 _).1 hp) ((h1 _).1 hq)
    (h.ce m hm _ hp) (h.ce m hm _ hq)
  rw [← this]; rw [← h1 p, this]

lemma Hm.ax' (h : Hm C l φ) (p : P) : p ∈ l ↔ φ p ∈ l :=
  ⟨fun hp => by rw [h.ax p hp]; exact hp, fun hp => by
    have := h.ax _ hp
    rwa [φ.injective this] at hp⟩

lemma Hm.cen (h : Hm C l φ) (hC : C ∉ l) : φ C = C := by
  obtain ⟨p, hp, -⟩ := exists_two l C
  obtain ⟨q, hq, hpq⟩ := exists_two l p
  have n1 : C ≠ p := (nep hp hC).symm
  have n2 : C ≠ q := (nep hq hC).symm
  have n3 : jn L C p ≠ jn L C q := fun e =>
    hC (leq hpq hq hp (jr n2) (e ▸ jr n1) ▸ jl n2)
  exact peq n3 (h.ce _ (jl n1) _ (jl n1)) (h.ce _ (jl n2) _ (jl n2)) (jl n1) (jl n2)

lemma Hm.mul (h : Hm C l φ) (h' : Hm C l ψ) : Hm C l (φ * ψ) :=
  ⟨h.col.mul h'.col, fun p hp => by
    rw [Equiv.Perm.mul_apply, h'.ax p hp, h.ax p hp], fun m hm p hp =>
    h.ce m hm _ (h'.ce m hm p hp)⟩

lemma Hm.inv (h : Hm C l φ) : Hm C l φ⁻¹ :=
  ⟨h.col.inv, fun p hp => by rw [Equiv.Perm.inv_eq_iff_eq, h.ax p hp], fun m hm p hp =>
    (h.ce' hm _).2 (by simpa using hp)⟩

lemma Hm.val (h : Hm C l φ) (hC : C ∉ l) (hA : A ∉ l) (hCA : C ≠ A) : Val C l A (φ A) :=
  ⟨hC, hA, fun hc => hA ((h.ax' A).2 hc), hCA, fun e => hCA (φ.injective ((h.cen hC).trans e)),
    h.ce _ (jl hCA) _ (jr hCA)⟩

/-- a homology is given by the formula -/
lemma Hm.eq_img (h : Hm C l φ) (v : Val C l A A') (hA : φ A = A') (hX : Off C l A X) :
    img C l A A' X = φ X := by
  have hAX := hX.ax v
  have n1 : jn L A X ≠ l := nel (jl hAX) v.nA
  obtain ⟨m, hm⟩ := h.col (jn L A X)
  refine img_eq v hX (m := m) (mr n1) (ml n1) ?_ (hA ▸ hm _ (jl hAX)) ?_ (hm _ (jr hAX))
  · have := hm _ (ml n1)
    rwa [h.ax _ (mr n1)] at this
  · exact h.ce _ (jl (hX.cx v)) _ (jr (hX.cx v))

lemma exists_Off (v : Val C l A A') : ∃ B, Off C l A B := by
  have n1 : l ≠ jn L C A := (nel (jl v.AC) v.nC).symm
  obtain ⟨w, hw, hw'⟩ := exists_two l (mt P l (jn L C A))
  have h1 : w ∉ jn L C A := fun h => hw' (meq n1 hw h).symm
  have h2 : w ≠ A := nep hw v.nA
  obtain ⟨B, -, h3, h4⟩ := exists_off (P := P) (nel (jr h2) v.nA) (nel (jl h2) h1)
  exact ⟨B, h3, h4⟩

lemma Off.val (v : Val C l A A') (h : Off C l A X) : Val C l X (img C l A A' X) := by
  have h' := img_off v h
  exact ⟨v.nC, h.1, h'.1, h.cx v, h'.cx v, by rw [← img_line v h]; exact jr (h'.cx v)⟩

lemma off_swap (v : Val C l A A') (h : Off C l A X) {p : P} (hp : p ∈ jn L C A) (hC : C ≠ p)
    (hl : p ∉ l) : Off C l X p := by
  refine ⟨hl, fun hc => h.2 ?_⟩
  have : jn L C X = jn L C A := leq hC (jl (h.cx v)) hc (jl v.AC) hp
  rw [← this]; exact jr (h.cx v)

/-- two homologies that agree at one point are equal -/
lemma Hm.ext (h : Hm C l φ) (h' : Hm C l ψ) (hC : C ∉ l) (hA : A ∉ l) (hCA : C ≠ A)
    (e : φ A = ψ A) : φ = ψ := by
  have v := h.val hC hA hCA
  have key : ∀ X, Off C l A X → φ X = ψ X := fun X hX =>
    (h.eq_img v rfl hX).symm.trans (h'.eq_img v e.symm hX)
  obtain ⟨B, hB⟩ := exists_Off v
  ext p
  by_cases h1 : p ∈ l
  · rw [h.ax p h1, h'.ax p h1]
  by_cases h2 : C = p
  · rw [← h2, h.cen hC, h'.cen hC]
  by_cases h3 : p ∈ jn L C A
  · have v2 := h.val hC hB.1 (hB.cx v)
    have h4 := off_swap v hB h3 h2 h1
    exact (h.eq_img v2 rfl h4).symm.trans (h'.eq_img v2 (key B hB).symm h4)
  · exact key p ⟨h1, h3⟩

/-- with a homology, every configuration closes -/
lemma Hm.not_fail (h : Hm C l φ) (hA : φ A = A') : ¬ Fail C l A A' X Y := by
  rintro ⟨v, hX, hY, h1, h2⟩
  have hXY : X ≠ Y := fun e => h1 (e ▸ jr (hX.cx v))
  have n1 : jn L X Y ≠ l := nel (jl hXY) hX.1
  obtain ⟨m, hm⟩ := h.col (jn L X Y)
  refine h2 ⟨m, ?_, ?_, ?_⟩
  · rw [h.eq_img v hA hX]; exact hm _ (jl hXY)
  · rw [h.eq_img v hA hY]; exact hm _ (jr hXY)
  · have := hm _ (ml n1)
    rwa [h.ax _ (mr n1)] at this

/-- **From closing configurations to a homology.** -/
theorem exists_homology (v : Val C l A A') (hF : ∀ X Y, ¬ Fail C l A A' X Y) :
    ∃ φ, Hm C l φ ∧ φ A = A' := by
  obtain ⟨B, hB⟩ := exists_Off v
  set B' := img C l A A' B with hB'
  have v2 : Val C l B B' := hB.val v
  set c := jn L C A with hc
  -- lines through images
  have close : ∀ {X Y : P}, Off C l A X → Off C l A Y → ∀ {w : P} {m : L}, w ∈ l → w ∈ m → X ∈ m →
      Y ∈ m → C ∉ m → img C l A A' Y ∈ jn L w (img C l A A' X) := by
    intro X Y hX hY w m hw hm hXm hYm hCm
    have hwX : w ≠ img C l A A' X := nep hw (img_off v hX).1
    by_cases e : X = Y
    · rw [← e]; exact jr hwX
    have h1 : Y ∉ jn L C X := fun h => hCm (leq e (jr (hX.cx v)) h hXm hYm ▸ jl (hX.cx v))
    have h2 := hF X Y
    have h3 : ∃ m : L, img C l A A' X ∈ m ∧ img C l A A' Y ∈ m ∧ mt P (jn L X Y) l ∈ m := by
      by_contra h; exact h2 ⟨v, hX, hY, h1, h⟩
    obtain ⟨k, k1, k2, k3⟩ := h3
    have e2 : mt P (jn L X Y) l = w := by
      rw [jeq e hXm hYm]; exact meq (nel hXm hX.1) hm hw
    rw [e2] at k3
    rw [jeq hwX k3 k1]; exact k2
  -- and back
  have back : ∀ {X r : P}, Off C l A X → Off C l A r → ∀ {w : P} {m : L}, w ∈ l → w ∈ m → X ∈ m →
      C ∉ m → r ∈ jn L w (img C l A A' X) → img C l A' A r ∈ m := by
    intro X r hX hr w m hw hm hXm hCm hrm
    have hX' := img_off v hX
    have hwX : w ≠ img C l A A' X := nep hw hX'.1
    have hwX1 : w ≠ X := nep hw hX.1
    set Z := img C l A' A r with hZ
    have hZo : Off C l A Z := (img_off v.symm (hr.symm v)).symm v.symm
    have hZr : img C l A A' Z = r := img_inv v.symm (hr.symm v)
    by_cases e : X = Z
    · rw [← e]; exact hXm
    have hrX : img C l A A' X ≠ r := fun h => e (img_inj v hX hZo (h.trans hZr.symm))
    have h1 : Z ∉ jn L C X := by
      intro h
      have e1 : jn L C Z = jn L C X := jeq (hZo.cx v) (jl (hX.cx v)) h
      have e2 : r ∈ jn L C X := by
        rw [← e1, ← img_line v hZo, hZr]; exact jr (hr.cx v)
      have e3 : img C l A A' X ∈ jn L C X := by
        rw [← img_line v hX]; exact jr (hX'.cx v)
      have e4 : jn L C X = jn L w (img C l A A' X) := leq hrX e3 e2 (jr hwX) hrm
      have e5 : jn L C X = m := leq hwX1 (e4 ▸ jl hwX) (jr (hX.cx v)) hm hXm
      exact hCm (e5 ▸ jl (hX.cx v))
    have h2 := hF X Z
    have h3 : ∃ m : L, img C l A A' X ∈ m ∧ img C l A A' Z ∈ m ∧ mt P (jn L X Z) l ∈ m := by
      by_contra h; exact h2 ⟨v, hX, hZo, h1, h⟩
    obtain ⟨k, k1, k2, k3⟩ := h3
    rw [hZr] at k2
    have e1 : k = jn L w (img C l A A' X) := leq hrX k1 k2 (jr hwX) hrm
    have n1 : jn L X Z ≠ l := nel (jl e) hX.1
    have e2 : mt P (jn L X Z) l = w :=
      peq (nel k1 hX'.1) k3 (mr n1) (e1 ▸ jl hwX) hw
    have e3 : jn L X Z = m := leq hwX1 (e2 ▸ ml n1) (jl e) hm hXm
    rw [← e3]; exact jr e
  let f : P → P := fun p => if p ∈ l then p else if C = p then C else
    if p ∈ c then img C l B B' p else img C l A A' p
  have f1 : ∀ p ∈ l, f p = p := fun p h => ite_eq_left h
  have f2 : f C = C := by simp [f, v.nC]
  have f3 : ∀ p, p ∉ l → C ≠ p → p ∈ c → f p = img C l B B' p := fun p h1 h2 h3 => by
    simp only [f]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  have f4 : ∀ p, Off C l A p → f p = img C l A A' p := fun p h => by
    simp only [f]; rw [ite_eq_right h.1, ite_eq_right (h.cx v), ite_eq_right h.2]
  have f5 : ∀ p, p ∉ l → C ≠ p → f p ∉ l ∧ C ≠ f p ∧ f p ∈ jn L C p := by
    intro p h1 h2
    by_cases h3 : p ∈ c
    · have h4 := off_swap v hB h3 h2 h1
      rw [f3 p h1 h2 h3]
      have h5 := img_off v2 h4
      exact ⟨h5.1, h5.cx v2, by rw [← img_line v2 h4]; exact jr (h5.cx v2)⟩
    · have h4 : Off C l A p := ⟨h1, h3⟩
      rw [f4 p h4]
      have h5 := img_off v h4
      exact ⟨h5.1, h5.cx v, by rw [← img_line v h4]; exact jr (h5.cx v)⟩
  have finj : Function.Injective f := by
    intro p q e
    by_cases h1 : p ∈ l
    · by_cases h2 : q ∈ l
      · rwa [f1 p h1, f1 q h2] at e
      · exfalso
        by_cases h3 : C = q
        · rw [f1 p h1, ← h3, f2] at e; exact v.nC (e ▸ h1)
        · rw [f1 p h1] at e; exact (f5 q h2 h3).1 (e ▸ h1)
    by_cases h2 : q ∈ l
    · exfalso
      by_cases h3 : C = p
      · rw [f1 q h2, ← h3, f2] at e; exact v.nC (e ▸ h2)
      · rw [f1 q h2] at e; exact (f5 p h1 h3).1 (e ▸ h2)
    by_cases h3 : C = p
    · by_cases h4 : C = q
      · exact h3.symm.trans h4
      · rw [← h3, f2] at e; exact absurd e (f5 q h2 h4).2.1
    by_cases h4 : C = q
    · rw [← h4, f2] at e; exact absurd e.symm (f5 p h1 h3).2.1
    obtain ⟨-, a2, a3⟩ := f5 p h1 h3
    obtain ⟨-, b2, b3⟩ := f5 q h2 h4
    have e1 : jn L C p = jn L C q := leq a2 (jl h3) a3 (jl h4) (e ▸ b3)
    by_cases h5 : p ∈ c
    · have e2 : c = jn L C p := leq h3 (jl v.AC) h5 (jl h3) (jr h3)
      have h6 : q ∈ c := by rw [e2, e1]; exact jr h4
      rw [f3 p h1 h3 h5, f3 q h2 h4 h6] at e
      exact img_inj v2 (off_swap v hB h5 h3 h1) (off_swap v hB h6 h4 h2) e
    · have h6 : q ∉ c := fun h6 => by
        have e2 : c = jn L C q := leq h4 (jl v.AC) h6 (jl h4) (jr h4)
        exact h5 (by rw [e2, ← e1]; exact jr h3)
      rw [f4 p ⟨h1, h5⟩, f4 q ⟨h2, h6⟩] at e
      exact img_inj v ⟨h1, h5⟩ ⟨h2, h6⟩ e
  let φ : Equiv.Perm P := Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj)
  have hφ : ∀ p, φ p = f p := fun p => rfl
  have hce : ∀ m : L, C ∈ m → ∀ p ∈ m, f p ∈ m := by
    intro m hm p hp
    by_cases h1 : p ∈ l
    · rw [f1 p h1]; exact hp
    by_cases h2 : C = p
    · rw [← h2, f2]; exact hm
    · have := (f5 p h1 h2).2.2
      rwa [jeq h2 hm hp] at this
  refine ⟨φ, ⟨fun m => ?_, fun p hp => f1 p hp, hce⟩, ?_⟩
  · by_cases hm : C ∈ m
    · exact ⟨m, hce m hm⟩
    by_cases hml : m = l
    · exact ⟨l, fun p hp => by rw [hφ, f1 p (hml ▸ hp)]; exact hml ▸ hp⟩
    have hmc : m ≠ c := fun e => hm (e ▸ jl v.AC)
    obtain ⟨X, hX1, hX2, hX3⟩ := exists_off (P := P) hml hmc
    have hX : Off C l A X := ⟨hX2, hX3⟩
    have hX' := img_off v hX
    set w := mt P m l with hw
    have w1 : w ∈ m := ml hml
    have w2 : w ∈ l := mr hml
    have hwX : w ≠ img C l A A' X := nep w2 hX'.1
    refine ⟨jn L w (img C l A A' X), fun p hp => ?_⟩
    rw [hφ]
    by_cases h1 : p ∈ l
    · rw [f1 p h1, ← meq hml hp h1]; exact jl hwX
    have h2 : C ≠ p := (nep hp hm).symm
    by_cases h3 : p ∈ c
    swap
    · rw [f4 p ⟨h1, h3⟩]; exact close hX ⟨h1, h3⟩ w2 w1 hX1 hp hm
    have h4 := off_swap v hB h3 h2 h1
    have hpB : p ≠ B := fun e => hB.2 (e ▸ h3)
    have hCm1 : C ∉ jn L p B := fun h => hB.2 (by
      have : jn L p B = c := leq h2 h (jl hpB) (jl v.AC) h3
      rw [← hc, ← this]; exact jr hpB)
    have n1 : jn L p B ≠ l := nel (jl hpB) h1
    set w' := mt P (jn L p B) l with hw'
    have w3 : w' ∈ jn L p B := ml n1
    have w4 : w' ∈ l := mr n1
    have hBo := img_off v hB
    have hwB : w' ≠ B' := nep w4 hBo.1
    have i1 : f p ∈ jn L w' B' := by
      rw [f3 p h1 h2 h3]
      obtain ⟨u, k, a1, a2, a3, a4, -, -, -, a8, -⟩ := img_spec v2 h4
      have e1 : u = w' := by
        refine peq (nel (jr hpB) hB.1) ?_ a1 w3 w4
        rw [jeq hpB (jr (h4.ax v2)) (jl (h4.ax v2))]; exact a2
      rw [jeq hwB (e1 ▸ a3) a4]; exact a8
    have i2 : f p ∈ c := hce c (jl v.AC) p h3
    by_cases hmm : m = jn L p B
    · have e1 : w = w' := by rw [hw, hw', hmm]
      have hBm : B ∈ m := hmm ▸ jr hpB
      have e2 := close hX hB w2 w1 hX1 hBm hm
      have e3 : jn L w' B' = jn L w (img C l A A' X) := jeq hwB (e1 ▸ jl hwX) e2
      rw [← e3]; exact i1
    · have hww : w ≠ w' := fun e => hmm (leq (nep w2 h1) w1 hp (e ▸ w3) (jl hpB))
      have n2 : jn L w (img C l A A' X) ≠ l := nel (jr hwX) hX'.1
      have n3 : jn L w' B' ≠ l := nel (jr hwB) hBo.1
      have n4 : jn L w (img C l A A' X) ≠ jn L w' B' := fun e =>
        n2 (leq hww (jl hwX) (e ▸ jl hwB) w2 w4)
      set r := mt P (jn L w (img C l A A' X)) (jn L w' B') with hr
      have r1 : r ∈ jn L w (img C l A A' X) := ml n4
      have r2 : r ∈ jn L w' B' := mr n4
      have r3 : r ∉ l := fun h => hww ((peq n2 (jl hwX) w2 r1 h).trans (peq n3 r2 h (jl hwB) w4))
      have r4 : r ∈ c := by
        by_contra h
        have hro : Off C l A r := ⟨r3, h⟩
        have b1 := back hX hro w2 w1 hX1 hm r1
        have b2 := back hB hro w4 w3 (jr hpB) hCm1 r2
        have b3 := peq hmm b1 b2 hp (jl hpB)
        exact ((img_off v.symm (hro.symm v)).symm v.symm).2 (b3 ▸ h3)
      have n5 : jn L w' B' ≠ c := nel (jr hwB) hBo.2
      rw [peq n5 i1 i2 r2 r4]; exact r1
  · have h1 := off_swap v hB (jr v.AC) v.AC v.nA
    rw [hφ, f3 A v.nA v.AC (jr v.AC)]
    obtain ⟨u, k, a1, a2, a3, a4, -, -, -, a8, -⟩ := img_spec v hB
    refine img_eq v2 h1 a1 ?_ a3 a8 v.col a4
    rw [jeq (h1.ax v2) (jr (hB.ax v)) (jl (hB.ax v))]; exact a2

end

end DesarguesGap
