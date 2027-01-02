import PrismCount
import PartialGroup

/-!
# The addition of points

`x + y` is the fourth corner of the parallelogram on `O`, `x`, `y`. Prisms show that it is nearly always
associative.
-/

open Finset Classical Configuration Configuration.ProjectivePlane

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- points off `l` -/
abbrev Af (l : L) : Type _ := {x : P // x ∉ l}

/-- `x + y = z` for points in general position -/
structure Pg (l : L) (O x y z : P) : Prop where
  xO : O ≠ x
  yO : O ≠ y
  xz : x ≠ z
  yz : y ≠ z
  ne : dr l O x ≠ dr l O y
  e1 : dr l O x = dr l y z
  e2 : dr l O y = dr l x z

/-- the addition -/
def RR (l : L) (O : P) (x y z : P) : Prop := (x = O ∧ z = y) ∨ (y = O ∧ z = x) ∨ Pg l O x y z

section
variable {l : L} {O x y z z' : P}

lemma Pg.comm (h : Pg l O x y z) : Pg l O y x z := ⟨h.yO, h.xO, h.yz, h.xz, h.ne.symm, h.e2, h.e1⟩

lemma Pg.zO (h : Pg l O x y z) : O ≠ z := by
  rintro rfl
  exact h.ne (h.e1.trans (dr_comm h.yO.symm))

/-- `z` from `x` and `y` -/
lemma Pg.eq (hO : O ∉ l) (hx : x ∉ l) (hy : y ∉ l) (h : Pg l O x y z) :
    z = mt P (jn L (dr l O x) y) (jn L (dr l O y) x) := by
  have a1 := dr_l hO h.xO
  have a2 := dr_l hO h.yO
  have b1 : z ∈ jn L (dr l O x) y := mem_of_dr hy h.yz (jr (nep a1 hy)) (by rw [← h.e1]; exact jl (nep a1 hy))
  have b2 : z ∈ jn L (dr l O y) x := mem_of_dr hx h.xz (jr (nep a2 hx)) (by rw [← h.e2]; exact jl (nep a2 hx))
  refine (meq (fun e => h.ne ?_) b1 b2).symm
  have : dr l O y ∈ jn L (dr l O x) y := e ▸ jl (nep a2 hx)
  exact peq (nel (jr (nep a1 hy)) hy) (jl (nep a1 hy)) a1 this a2

/-- a sum exists in general position -/
lemma Pg.exists (hO : O ∉ l) (hx : x ∉ l) (hy : y ∉ l) (xO : O ≠ x) (yO : O ≠ y)
    (hne : dr l O x ≠ dr l O y) : ∃ z, z ∉ l ∧ Pg l O x y z := by
  have a1 := dr_l hO xO
  have a2 := dr_l hO yO
  have c1 := nep a1 hy
  have c2 := nep a2 hx
  have n1 : jn L (dr l O x) y ≠ jn L (dr l O y) x := by
    intro e
    have : dr l O y ∈ jn L (dr l O x) y := e ▸ jl c2
    exact hne (peq (nel (jr c1) hy) (jl c1) a1 this a2)
  set z := mt P (jn L (dr l O x) y) (jn L (dr l O y) x) with hz
  have z1 : z ∈ jn L (dr l O x) y := ml n1
  have z2 : z ∈ jn L (dr l O y) x := mr n1
  have zl : z ∉ l := by
    intro h
    exact hne ((peq (nel (jr c1) hy) (jl c1) a1 z1 h).trans (peq (nel (jr c2) hx) (jl c2) a2 z2 h).symm)
  have hxz : x ≠ z := by
    intro e
    have h1 : jn L (dr l O x) y = jn L O x := leq (nep a1 hx) (jl c1) (e ▸ z1) (dr_jn hO xO) (jr xO)
    exact hne (dr_eq hO yO (jl xO) (h1 ▸ jr c1) a1 (dr_jn hO xO)).symm
  have hyz : y ≠ z := by
    intro e
    have h1 : jn L (dr l O y) x = jn L O y := leq (nep a2 hy) (jl c2) (e ▸ z2) (dr_jn hO yO) (jr yO)
    exact hne (dr_eq hO xO (jl yO) (h1 ▸ jr c2) a2 (dr_jn hO yO))
  exact ⟨z, zl, xO, yO, hxz, hyz, hne, (dr_eq hy hyz (jr c1) z1 a1 (jl c1)).symm,
    (dr_eq hx hxz (jr c2) z2 a2 (jl c2)).symm⟩

lemma not_mem_of_dr {a b c : P} (ha : a ∉ l) (hab : a ≠ b) (hac : a ≠ c)
    (h : dr l a b ≠ dr l a c) : c ∉ jn L a b := fun hc =>
  h (dr_eq ha hac (jl hab) hc (dr_l ha hab) (dr_jn ha hab)).symm

/-- different directions: the points are different -/
lemma ne_of_dr {a b c : P} (h : dr l a b ≠ dr l a c) : b ≠ c := fun e => h (by rw [e])

/-- **Associativity from two prisms.** -/
lemma assoc_pg (hO : O ∉ l) {a b c s t r : P} (ha : a ∉ l) (hb : b ∉ l) (hc : c ∉ l) (hs : s ∉ l)
    (ht : t ∉ l) (hr : r ∉ l) (h1 : Pg l O a b s) (h2 : Pg l O b c t) (h3 : Pg l O s c r)
    (hac : dr l O a ≠ dr l O c) (hOt : O ≠ t) (hat : dr l O a ≠ dr l O t) :
    Prism l O c b t s r ∧ (dr l b s = dr l t r → Prism l b s O a t r ∧
      (dr l O t = dr l a r → Pg l O a t r)) := by
  have sO := h1.zO
  have g1 : b ∉ jn L O c := not_mem_of_dr hO h2.yO h2.xO h2.ne.symm
  have g2 : s ∉ jn L O c := not_mem_of_dr hO h2.yO sO h3.ne.symm
  have tr : t ≠ r := by
    rintro rfl
    have e1 : dr l b t = dr l O c := h2.e2.symm
    have e2 : dr l s t = dr l O c := h3.e2.symm
    have : s ∈ jn L b t := mem_of_dr ht h3.xz.symm (jr h2.xz) (by
      rw [dr_comm h3.xz.symm, e2, ← e1]; exact dr_jn hb h2.xz)
    have : dr l b s = dr l O c := (dr_eq hb h1.yz (jl h2.xz) this (dr_l hb h2.xz) (dr_jn hb h2.xz)).trans e1
    exact hac (h1.e1.trans this)
  have p1 : Prism l O c b t s r :=
    ⟨hO, hc, hb, ht, hs, hr, h2.yO, h2.xz, h3.xz, h2.xO, h2.yz, sO, h3.yz, h1.yz, tr, h2.e2.symm,
      h3.e2.symm, h2.e1, h3.e1, g1, g2⟩
  refine ⟨p1, fun k1 => ?_⟩
  have ar : a ≠ r := by
    rintro rfl
    have e1 : dr l s a = dr l O c := h3.e2.symm
    have e2 : dr l a s = dr l O b := h1.e2.symm
    rw [dr_comm h1.xz, e1] at e2
    exact h2.ne e2.symm
  have g3 : O ∉ jn L b s := by
    intro h
    have : dr l b s = dr l b O := (dr_eq hb h1.yO.symm (jl h1.yz) h (dr_l hb h1.yz) (dr_jn hb h1.yz)).symm
    exact h1.ne (h1.e1.trans (this.trans (dr_comm h1.yO.symm)))
  have g4 : t ∉ jn L b s := by
    intro h
    have : dr l b t = dr l b s := dr_eq hb h2.xz (jl h1.yz) h (dr_l hb h1.yz) (dr_jn hb h1.yz)
    exact hac (h1.e1.trans (this.symm.trans h2.e2.symm))
  have p2 : Prism l b s O a t r :=
    ⟨hb, hs, hO, ha, ht, hr, h1.yz, h1.xO, tr, h1.yO.symm, h1.xz.symm, h2.xz, h3.xz, hOt, ar, h1.e1,
      k1.symm, by rw [dr_comm h1.yO.symm, h1.e2, dr_comm h1.xz], h2.e2.symm.trans h3.e2, g3, g4⟩
  exact ⟨p2, fun k2 => ⟨h1.xO, hOt, ar, tr, hat, h1.e1.trans k1, k2⟩⟩
end

lemma padd {l : L} {O : P} (hO : O ∉ l) :
    NearProjective.PAdd (fun x y z : Af (P := P) l => RR l O x.1 y.1 z.1) ⟨O, hO⟩ where
  zero := fun b => Or.inl ⟨rfl, rfl⟩
  func := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ h1 h2
    refine Subtype.ext ?_
    simp only [RR] at h1 h2 ⊢
    rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | h3 <;> rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩ | h5
    · rw [h4, h6]
    · rw [h4, h6, h3, h5]
    · exact absurd h3.symm h5.xO
    · rw [h4, h6, h3, h5]
    · rw [h4, h6]
    · exact absurd h3.symm h5.yO
    · exact absurd h5.symm h3.xO
    · exact absurd h5.symm h3.yO
    · rw [h3.eq hO ha hb, h5.eq hO ha hb]
  canc := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨b', hb'⟩ ⟨c, hc⟩ h1 h2
    refine Subtype.ext ?_
    simp only [RR] at h1 h2 ⊢
    rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | h3 <;> rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩ | h5
    · rw [← h4, h6]
    · rw [← h4, h6, h3, h5]
    · exact absurd h3.symm h5.xO
    · rw [h3, ← h6, h4, h5]
    · rw [h3, h5]
    · exact absurd h4.symm h5.xz
    · exact absurd h5.symm h3.xO
    · exact absurd h6.symm h3.xz
    · -- both on the line through `O` with the direction of `a c` and through `c`
      have a1 := dr_l hO h3.xO
      have a2 := dr_l ha h3.xz
      have c1 := nep a1 hc
      have c2 := nep a2 hO
      have key : ∀ b, b ∉ l → Pg l O a b c → b = mt P (jn L (dr l O a) c) (jn L (dr l a c) O) := by
        intro b hb h
        have b1 : b ∈ jn L (dr l O a) c := mem_of_dr hc h.yz.symm (jr c1) (by
          rw [dr_comm h.yz.symm, ← h.e1]; exact jl c1)
        have b2 : b ∈ jn L (dr l a c) O := mem_of_dr hO h.yO (jr c2) (by rw [h.e2]; exact jl c2)
        refine (meq (fun e => h.ne ?_) b1 b2).symm
        have : dr l a c ∈ jn L (dr l O a) c := e ▸ jl c2
        rw [h.e2]
        exact peq (nel (jr c1) hc) (jl c1) a1 this a2
      rw [key b hb h3, key b' hb' h5]
  comm := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ h
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.comm)

variable [Fintype P] [Fintype L]

lemma card_Af (l : L) : Fintype.card (Af (P := P) l) = order P L ^ 2 := by
  rw [Fintype.card_subtype]
  have h1 : ({p : P | p ∉ l} : Finset P) = ({p : P | p ∈ l} : Finset P)ᶜ := by ext p; simp
  have h2 := card_on (P := P) l
  rw [h1, card_compl, h2, card_points P L]; omega

/-- few points see `O` in a given direction -/
lemma card_dir {l : L} {O : P} (hO : O ∉ l) (w : P) :
    #{x : Af (P := P) l | O = x.1 ∨ dr l O x.1 = w} ≤ order P L + 1 := by
  by_cases h : ∃ x : P, x ∉ l ∧ O ≠ x ∧ dr l O x = w
  · obtain ⟨x, hx, hne, rfl⟩ := h
    rw [← card_on (P := P) (jn L O x)]
    refine card_le_card_of_injOn Subtype.val (fun y hy => ?_) Subtype.val_injective.injOn
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    by_cases h1 : O = y.1
    · exact h1 ▸ jl hne
    · refine mem_of_dr hO h1 (jl hne) ?_
      rw [(mem_filter.1 hy).2.resolve_left h1]; exact dr_jn hO hne
  · refine le_trans (card_le_card (t := {⟨O, hO⟩}) fun x hx => ?_) (by simp)
    rw [mem_singleton]
    rcases (mem_filter.1 hx).2 with h1 | h1
    · exact Subtype.ext h1.symm
    · by_contra hne
      exact h ⟨x.1, x.2, fun e => hne (Subtype.ext e.symm), h1⟩

/-- **The addition is nearly always associative.** -/
theorem card_WW {l : L} {O : P} (hO : O ∉ l) :
    NearProjective.WW (fun x y z : Af (P := P) l => RR l O x.1 y.1 z.1) ≤
      #{t ∈ BP (P := P) l | t.1 = O} + #{t ∈ BP (P := P) l | t.2.2.1 = O} +
        5 * ((order P L + 1) * order P L ^ 4) := by
  set n := order P L with hn
  let A := Af (P := P) l
  have cA : Fintype.card A = n ^ 2 := card_Af l
  let O' : A := ⟨O, hO⟩
  -- the sum as a function
  let ad : A → A → A := fun x y => if h : ∃ z : A, Pg l O x.1 y.1 z.1 then h.choose else O'
  have had : ∀ x y : A, O ≠ x.1 → O ≠ y.1 → dr l O x.1 ≠ dr l O y.1 → Pg l O x.1 y.1 (ad x y).1 := by
    intro x y h1 h2 h3
    obtain ⟨z, hz, h4⟩ := Pg.exists hO x.2 y.2 h1 h2 h3
    have hex : ∃ z : A, Pg l O x.1 y.1 z.1 := ⟨⟨z, hz⟩, h4⟩
    have : ad x y = hex.choose := dite_eq_left hex
    rw [this]; exact hex.choose_spec
  let D : A → A → Prop := fun x y => O = x.1 ∨ dr l O x.1 = dr l O y.1
  have cD : ∀ y : A, #{x | D x y} ≤ n + 1 := fun y => card_dir hO _
  let T₁ : Finset (A × A × A) := {t | D t.1 t.2.1}
  let T₂ : Finset (A × A × A) := {t | D t.2.1 t.2.2}
  let T₃ : Finset (A × A × A) := {t | D t.2.2 t.1}
  let T₄ : Finset (A × A × A) := {t | D t.2.2 (ad t.1 t.2.1)}
  let T₅ : Finset (A × A × A) := {t | D t.1 (ad t.2.1 t.2.2)}
  let Z₁ : Finset (A × A × A) := {t | (O, t.2.2.1, t.2.1.1, (ad t.2.1 t.2.2).1, (ad t.1 t.2.1).1,
    (ad (ad t.1 t.2.1) t.2.2).1) ∈ BP (P := P) l}
  let Z₂ : Finset (A × A × A) := {t | (t.2.1.1, (ad t.1 t.2.1).1, O, t.1.1, (ad t.2.1 t.2.2).1,
    (ad (ad t.1 t.2.1) t.2.2).1) ∈ BP (P := P) l}
  have cT : ∀ (T : Finset (A × A × A)) (f : A × A × A → A) (g : A × A × A → A × A),
      (∀ p, #{t ∈ T | g t = p} ≤ n + 1) → #T ≤ (n + 1) * n ^ 4 := by
    intro T f g h
    refine (card_le_mul_card_image_of_maps_to (f := g) (t := univ) (fun _ _ => mem_univ _) (n + 1)
      fun p _ => h p).trans ?_
    rw [card_univ, Fintype.card_prod, cA]; exact le_of_eq (by ring)
  have t1 : #T₁ ≤ (n + 1) * n ^ 4 := cT T₁ (fun t => t.1) (fun t => t.2) fun p => by
    refine (card_le_card_of_injOn (fun t => t.1) (fun t ht => ?_) ?_).trans (cD p.1)
    · obtain ⟨h1, rfl⟩ := mem_filter.1 ht
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 h1).2⟩)
    · intro a ha b hb e
      exact Prod.ext e ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  have t2 : #T₂ ≤ (n + 1) * n ^ 4 := cT T₂ (fun t => t.1) (fun t => (t.1, t.2.2)) fun p => by
    refine (card_le_card_of_injOn (fun t => t.2.1) (fun t ht => ?_) ?_).trans (cD p.2)
    · obtain ⟨h1, rfl⟩ := mem_filter.1 ht
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 h1).2⟩)
    · intro a ha b hb e
      have := Prod.mk.inj ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
      exact Prod.ext this.1 (Prod.ext e this.2)
  have last : ∀ (T : Finset (A × A × A)) (f : A × A → A), (∀ t ∈ T, D t.2.2 (f (t.1, t.2.1))) →
      #T ≤ (n + 1) * n ^ 4 := fun T f hT => cT T (fun t => t.1) (fun t => (t.1, t.2.1)) fun p => by
    refine (card_le_card_of_injOn (fun t => t.2.2) (fun t ht => ?_) ?_).trans (cD (f p))
    · obtain ⟨h1, rfl⟩ := mem_filter.1 ht
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, hT t h1⟩)
    · intro a ha b hb e
      have := Prod.mk.inj ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
      exact Prod.ext this.1 (Prod.ext this.2 e)
  have t3 : #T₃ ≤ (n + 1) * n ^ 4 := last T₃ (fun p => p.1) fun t ht => (mem_filter.1 ht).2
  have t4 : #T₄ ≤ (n + 1) * n ^ 4 := last T₄ (fun p => ad p.1 p.2) fun t ht => (mem_filter.1 ht).2
  have t5 : #T₅ ≤ (n + 1) * n ^ 4 := cT T₅ (fun t => t.1) (fun t => t.2) fun p => by
    refine (card_le_card_of_injOn (fun t => t.1) (fun t ht => ?_) ?_).trans (cD (ad p.1 p.2))
    · obtain ⟨h1, rfl⟩ := mem_filter.1 ht
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 h1).2⟩)
    · intro a ha b hb e
      exact Prod.ext e ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  -- recover `a` from `b` and `a + b`
  have z1 : #(Z₁ \ T₁) ≤ #{t ∈ BP (P := P) l | t.1 = O} := by
    refine card_le_card_of_injOn (fun t => (O, t.2.2.1, t.2.1.1, (ad t.2.1 t.2.2).1, (ad t.1 t.2.1).1,
      (ad (ad t.1 t.2.1) t.2.2).1)) (fun t ht => ?_) ?_
    · exact mem_coe.2 (mem_filter.2 ⟨(mem_filter.1 (mem_sdiff.1 ht).1).2, rfl⟩)
    · rintro ⟨a, b, c⟩ h1 ⟨a', b', c'⟩ h2 e
      obtain ⟨h1, n1⟩ := mem_sdiff.1 (mem_coe.1 h1)
      obtain ⟨h2, n2⟩ := mem_sdiff.1 (mem_coe.1 h2)
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨e1, e2, -, e4, -⟩ := e
      obtain rfl : c = c' := Subtype.ext e1
      obtain rfl : b = b' := Subtype.ext e2
      have n1 : ¬ D a b := fun h => n1 (mem_filter.2 ⟨mem_univ _, h⟩)
      have n2 : ¬ D a' b := fun h => n2 (mem_filter.2 ⟨mem_univ _, h⟩)
      have hb := (mem_filter.1 (mem_filter.1 h1).2).2.1.pq
      simp only [D, not_or] at n1 n2
      have k1 := had a b n1.1 hb n1.2
      have k2 := had a' b n2.1 hb n2.2
      have : a = a' := (padd hO).canc (Or.inr (Or.inr k1.comm)) (Or.inr (Or.inr (e4 ▸ k2.comm)))
      rw [this]
  have z2 : #(Z₂ \ (T₂ ∪ T₃)) ≤ #{t ∈ BP (P := P) l | t.2.2.1 = O} := by
    refine card_le_card_of_injOn (fun t => (t.2.1.1, (ad t.1 t.2.1).1, O, t.1.1, (ad t.2.1 t.2.2).1,
      (ad (ad t.1 t.2.1) t.2.2).1)) (fun t ht => ?_) ?_
    · exact mem_coe.2 (mem_filter.2 ⟨(mem_filter.1 (mem_sdiff.1 ht).1).2, rfl⟩)
    · rintro ⟨a, b, c⟩ h1 ⟨a', b', c'⟩ h2 e
      obtain ⟨h1, n1⟩ := mem_sdiff.1 (mem_coe.1 h1)
      obtain ⟨h2, n2⟩ := mem_sdiff.1 (mem_coe.1 h2)
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨e1, -, e3, e4, -⟩ := e
      obtain rfl : b = b' := Subtype.ext e1
      obtain rfl : a = a' := Subtype.ext e3
      have n1' : ¬ D c a := fun h => n1 (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))
      have n2' : ¬ D c' a := fun h => n2 (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))
      have n1 : ¬ D b c := fun h => n1 (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩))
      have n2 : ¬ D b c' := fun h => n2 (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩))
      simp only [D, not_or] at n1 n2 n1' n2'
      have k1 := had b c n1.1 n1'.1 n1.2
      have k2 := had b c' n2.1 n2'.1 n2.2
      have : c = c' := (padd hO).canc (Or.inr (Or.inr k1)) (Or.inr (Or.inr (e4 ▸ k2)))
      rw [this]
  have cover : ({t : A × A × A | ¬ NearProjective.Ok (fun x y z : A => RR l O x.1 y.1 z.1) t.1 t.2.1 t.2.2} : Finset _) ⊆
      ((T₁ ∪ T₂) ∪ (T₃ ∪ (T₄ ∪ T₅))) ∪ ((Z₁ \ T₁) ∪ (Z₂ \ (T₂ ∪ T₃))) := by
    rintro ⟨a, b, c⟩ ht
    by_contra hh
    simp only [mem_union, mem_sdiff, not_or, not_and, not_not] at hh
    obtain ⟨⟨⟨n1, n2⟩, n3, n4, n5⟩, m1, m2⟩ := hh
    have m1 : (a, b, c) ∉ Z₁ := fun h => n1 (m1 h)
    have m2 : (a, b, c) ∉ Z₂ := fun h => n3 (m2 h n2)
    simp only [T₁, T₂, T₃, T₄, T₅, D, mem_filter, mem_univ, true_and, not_or] at n1 n2 n3 n4 n5
    have h1 := had a b n1.1 n2.1 n1.2
    have h2 := had b c n2.1 n3.1 n2.2
    have h3 := had (ad a b) c h1.zO n3.1 (Ne.symm n4.2)
    obtain ⟨p1, k1⟩ := assoc_pg hO a.2 b.2 c.2 (ad a b).2 (ad b c).2 (ad (ad a b) c).2 h1 h2 h3
      (Ne.symm n3.2) h2.zO n5.2
    have e1 : dr l b.1 (ad a b).1 = dr l (ad b c).1 (ad (ad a b) c).1 := by
      by_contra hne
      exact m1 (mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, p1, hne⟩⟩)
    obtain ⟨p2, k2⟩ := k1 e1
    have e2 : dr l O (ad b c).1 = dr l a.1 (ad (ad a b) c).1 := by
      by_contra hne
      exact m2 (mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, p2, hne⟩⟩)
    exact (mem_filter.1 ht).2 ⟨ad a b, ad b c, ad (ad a b) c, Or.inr (Or.inr h1), Or.inr (Or.inr h3),
      Or.inr (Or.inr h2), Or.inr (Or.inr (k2 e2))⟩
  have u0 := card_le_card cover
  have u1 := card_union_le ((T₁ ∪ T₂) ∪ (T₃ ∪ (T₄ ∪ T₅))) ((Z₁ \ T₁) ∪ (Z₂ \ (T₂ ∪ T₃)))
  have u2 := card_union_le (T₁ ∪ T₂) (T₃ ∪ (T₄ ∪ T₅))
  have u3 := card_union_le T₁ T₂
  have u4 := card_union_le T₃ (T₄ ∪ T₅)
  have u5 := card_union_le T₄ T₅
  have u6 := card_union_le (Z₁ \ T₁) (Z₂ \ (T₂ ∪ T₃))
  have u7 : NearProjective.WW (fun x y z : A => RR l O x.1 y.1 z.1) =
    #{t : A × A × A | ¬ NearProjective.Ok (fun x y z : A => RR l O x.1 y.1 z.1) t.1 t.2.1 t.2.2} := rfl
  rw [u7]
  omega

end

end DesarguesGap
