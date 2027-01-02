import Mathlib

/-!
# Kept branches determine the erased ones: the combinatorial core

`L` is the set of kept leaves. A completion adds a set `X` of erased leaves, in branches `E`.
`I x p` means that the erased leaf `x` is joined to the kept leaf `p`. `M` is adjacency of erased leaves.
`J p q` and `N p q` depend only on the kept graph: `J` says that the common neighbour of `p` and `q` has
been erased, and `N` is adjacency.
-/

namespace Kept

open Finset
open scoped Classical

/-- A completion of the kept graph, seen from the kept leaves. -/
structure Sys (L X E : Type*) [Fintype L] [Fintype X] [Fintype E] (J N : L → L → Prop) (t : ℕ) where
  I : X → L → Prop
  M : X → X → Prop
  br : X → E
  size : ∀ x, #{p | I x p} = t
  cover : ∀ p e, ∃ x, br x = e ∧ I x p
  cover_unique : ∀ p x y, br x = br y → I x p → I y p → x = y
  joined : ∀ p q, J p q ↔ p ≠ q ∧ ∃ x, I x p ∧ I x q
  lin : ∀ x y p q, p ≠ q → I x p → I x q → I y p → I y q → x = y
  symm : ∀ x y, M x y → M y x
  ne_br : ∀ x y, M x y → br x ≠ br y
  mate : ∀ x e, br x ≠ e → ∃ y, br y = e ∧ M x y
  mate_unique : ∀ x y z, M x y → M x z → br y = br z → y = z
  disj : ∀ x y p, M x y → I x p → ¬ I y p
  diam : ∀ x y, br x ≠ br y → ¬ M x y → (∃ p, I x p ∧ I y p) ∨ ∃ z, M x z ∧ M y z
  reach : ∀ x p, ¬ I x p → ((∃ q, I x q ∧ N q p) ↔ ¬ ∃ y, M x y ∧ I y p)

variable {L X E X' E' : Type*} [Fintype L] [Fintype X] [Fintype E] [Fintype X'] [Fintype E']
  {J N : L → L → Prop} {t : ℕ}

/-- No short cycles among erased leaves. -/
structure Sys.Tight (S : Sys L X E J N t) : Prop where
  tri : ∀ x y z, S.M x y → S.M x z → ¬ S.M y z
  sqr : ∀ x y z w, x ≠ y → S.M x z → S.M y z → S.M x w → S.M y w → z = w
  mix : ∀ x y p z, x ≠ y → S.I x p → S.I y p → S.M x z → ¬ S.M y z

namespace Sys

/-- The trace of an erased leaf. -/
noncomputable def tr (S : Sys L X E J N t) (x : X) : Finset L := {p | S.I x p}

@[simp] theorem mem_tr (S : Sys L X E J N t) {x : X} {p : L} : p ∈ S.tr x ↔ S.I x p := by simp [tr]

theorem card_tr (S : Sys L X E J N t) (x : X) : #(S.tr x) = t := S.size x

theorem tr_inj (S : Sys L X E J N t) (ht : 2 ≤ t) {x y : X} (h : S.tr x = S.tr y) : x = y := by
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (show 1 < #(S.tr x) by rw [S.card_tr]; omega)
  have hp' := hp; have hq' := hq
  rw [h] at hp' hq'
  simp only [mem_tr] at hp hq hp' hq'
  exact S.lin x y p q hpq hp hq hp' hq'

/-- A kept leaf `p` off the trace of `b` is joined to few points of it. Each joined point uses a
different erased neighbour of `p`, and the branches in `D` cannot be used. -/
theorem joined_le (S : Sys L X E J N t) {b : X} {p : L} (hp : ¬ S.I b p) (D : Finset E)
    (hD : ∀ x q, S.I x p → S.br x ∈ D → S.I b q → ¬ S.I x q) (A : Finset L)
    (hA : ∀ q ∈ A, S.I b q ∧ J p q) : #A + #D ≤ Fintype.card E := by
  have : Nonempty X := ⟨b⟩
  have h1 : ∀ q ∈ A, ∃ x, S.I x p ∧ S.I x q := fun q hq => ((S.joined p q).1 (hA q hq).2).2
  choose! x hx1 hx2 using h1
  have hinj : Set.InjOn (fun q => S.br (x q)) A := by
    intro q hq q' hq' e
    by_contra hne
    have h2 := S.cover_unique p _ _ e (hx1 q hq) (hx1 q' hq')
    have h3 := hx2 q' hq'
    rw [← h2] at h3
    exact hp (S.lin (x q) b q q' hne (hx2 q hq) h3 (hA q hq).1 (hA q' hq').1 ▸ hx1 q hq)
  have hsub : A.image (fun q => S.br (x q)) ⊆ univ \ D := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    exact mem_sdiff.2 ⟨mem_univ _, fun h => hD _ q (hx1 q hq) h (hA q hq).1 (hx2 q hq)⟩
  have h2 := card_le_card hsub
  rw [card_image_of_injOn hinj] at h2
  have h3 := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ] at h3
  omega

/-- Two erased leaves in one branch have disjoint traces. -/
theorem same_br (S : Sys L X E J N t) {x b : X} {p q : L} (hb : ¬ S.I b p) (h : S.br x = S.br b)
    (hx : S.I x p) (hq : S.I b q) : ¬ S.I x q := fun h1 => hb (S.cover_unique q x b h h1 hq ▸ hx)

/-- **Overlaps.** A trace of one completion which is no trace of the other meets each trace of the
other in at most `m - 1` points, where `m` is the number of erased branches. -/
theorem overlap (S : Sys L X E J N t) (S' : Sys L X' E' J N t) {b : X} {x : X'}
    (hn : S'.tr x ≠ S.tr b) : #(S.tr b ∩ S'.tr x) + 1 ≤ Fintype.card E' := by
  obtain ⟨w, hw1, hw2⟩ : ∃ w ∈ S.tr b, w ∉ S'.tr x := by
    by_contra h
    push Not at h
    exact hn (eq_of_subset_of_card_le (fun w hw => h w hw) (by rw [card_tr, card_tr])).symm
  rw [mem_tr] at hw1 hw2
  have := S'.joined_le hw2 {S'.br x} (fun y q h1 h2 h3 => S'.same_br hw2 (mem_singleton.1 h2) h1 h3)
    (S.tr b ∩ S'.tr x) (fun q hq => by
      simp only [mem_inter, mem_tr] at hq
      exact ⟨hq.2, (S.joined w q).2 ⟨by rintro rfl; exact hw2 hq.2, b, hw1, hq.1⟩⟩)
  simpa using this

theorem card_through (S : Sys L X E J N t) (p : L) : #{x | S.I x p} ≤ Fintype.card E := by
  rw [← card_univ]
  refine card_le_card_of_injOn S.br (fun _ _ => mem_univ _) ?_
  intro x hx y hy e
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
  exact S.cover_unique p x y e hx hy

/-- **Equality.** With `t ≥ (m-1)²` every overlap is 0 or exactly `m - 1`. -/
theorem overlap_eq (S : Sys L X E J N t) (S' : Sys L X' E' J N t) {b : X}
    (ht : (Fintype.card E' - 1) ^ 2 ≤ t) (ht' : Fintype.card E' < t)
    (hn : ∀ x, S'.tr x ≠ S.tr b) {x : X'} {v : L} (hv : S.I b v) (hx : S'.I x v) :
    3 ≤ Fintype.card E' ∧ #(S.tr b ∩ S'.tr x) + 1 = Fintype.card E' := by
  have ho := fun x => S.overlap S' (hn x)
  have hvm : ∀ y, S'.I y v → v ∈ S.tr b ∩ S'.tr y := fun y hy => by simp [hv, hy]
  have hpos : ∀ y, S'.I y v → 0 < #(S.tr b ∩ S'.tr y) := fun y hy => card_pos.2 ⟨v, hvm y hy⟩
  obtain ⟨n, hn2⟩ : ∃ n, Fintype.card E' = n + 2 :=
    ⟨Fintype.card E' - 2, by have := hpos x hx; have := ho x; omega⟩
  have hsub : (S.tr b).erase v ⊆ ({y | S'.I y v} : Finset X').biUnion
      fun y => (S.tr b ∩ S'.tr y).erase v := by
    intro w hw
    obtain ⟨hwv, hw⟩ := mem_erase.1 hw
    obtain ⟨_, y, h1, h2⟩ := (S'.joined v w).1 ((S.joined v w).2 ⟨hwv.symm, b, hv, by simpa using hw⟩)
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_erase, mem_inter]
    exact ⟨y, h1, hwv, hw, by simpa using h2⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  rw [card_erase_of_mem (by simpa using hv), card_tr] at h1
  have hxF : x ∈ ({y | S'.I y v} : Finset X') := by simpa using hx
  have hF := S'.card_through v
  rw [← add_sum_erase _ _ hxF] at h1
  have h2 : ∑ y ∈ ({y | S'.I y v} : Finset X').erase x, #((S.tr b ∩ S'.tr y).erase v)
      ≤ (n + 1) * n := by
    refine (sum_le_card_nsmul _ _ n fun y hy => ?_).trans ?_
    · rw [card_erase_of_mem (hvm y (by simpa using (mem_erase.1 hy).2))]
      have := ho y; omega
    · rw [smul_eq_mul, card_erase_of_mem hxF]
      exact Nat.mul_le_mul_right _ (by omega)
  rw [card_erase_of_mem (hvm x hx)] at h1
  have h3 := ho x
  have h4 := hpos x hx
  rw [hn2] at ht ht' h3 ⊢
  rw [show n + 2 - 1 = n + 1 by omega] at ht
  constructor
  · by_contra h5
    have : n = 0 := by omega
    subst this; omega
  · by_contra h5
    have h6 : t ≤ n + (n + 1) * n := by omega
    nlinarith

/-- **Step 1.** With `m` erased branches and `t ≥ (m-1)²` kept ones, both completions have the same
traces. -/
theorem exists_tr (S : Sys L X E J N t) (S' : Sys L X' E' J N t)
    (hc : Fintype.card E = Fintype.card E') (ht : (Fintype.card E' - 1) ^ 2 ≤ t)
    (ht' : Fintype.card E' < t) (b : X) : ∃ x, S'.tr x = S.tr b := by
  by_contra hn
  push Not at hn
  have key := fun {x : X'} {v : L} => S.overlap_eq S' (x := x) (v := v) ht ht' hn
  obtain ⟨v, hv⟩ : (S.tr b).Nonempty := card_pos.1 (by rw [card_tr]; omega)
  rw [mem_tr] at hv
  have hE : 3 ≤ Fintype.card E' := by
    have hpos : 0 < Fintype.card E' := by
      rw [← hc]; exact Fintype.card_pos_iff.2 ⟨S.br b⟩
    obtain ⟨e⟩ := Fintype.card_pos_iff.1 hpos
    obtain ⟨x, _, hx⟩ := S'.cover v e
    exact (key hv hx).1
  -- an erased neighbour `y` of `b`, and a third branch
  obtain ⟨e, he⟩ : ∃ e, e ∉ ({S.br b} : Finset E) := by
    by_contra h; push Not at h
    have := card_le_card (fun e _ => h e : (univ : Finset E) ⊆ _)
    rw [card_univ, card_singleton] at this; omega
  obtain ⟨y, hy, hby⟩ := S.mate b e (by simpa [eq_comm] using he)
  obtain ⟨β, hβ⟩ : ∃ β, β ∉ ({S.br b, S.br y} : Finset E) := by
    by_contra h; push Not at h
    have := card_le_card (fun e _ => h e : (univ : Finset E) ⊆ _)
    have h2 := card_le_two (a := S.br b) (b := S.br y)
    rw [card_univ] at this; omega
  simp only [mem_insert, mem_singleton, not_or] at hβ
  choose z hz1 hz2 using fun q => S.cover q β
  -- some leaf of that branch meets the traces of both `b` and `y`
  have hex : ∃ q, S.I b q ∧ ∃ p, S.I y p ∧ S.I (z q) p := by
    by_contra h
    push Not at h
    have : Nonempty X := ⟨b⟩
    have h1 : ∀ q, S.I b q → ¬ S.M y (z q) → ∃ u, S.M y u ∧ S.M (z q) u := fun q hq h2 =>
      (S.diam y (z q) (by rw [hz1]; exact fun e => hβ.2 e.symm) h2).resolve_left
        fun ⟨p, hp1, hp2⟩ => h q hq p hp1 hp2
    choose! u hu1 hu2 using h1
    have hzi : ∀ q q', S.I b q → S.I b q' → z q = z q' → q = q' := by
      intro q q' h2 h3 e
      by_contra hne
      have := S.lin b (z q) q q' hne h2 h3 (hz2 q) (e ▸ hz2 q')
      exact hβ.1 (by rw [this, hz1])
    have hle : #(S.tr b) ≤ #(univ.erase (S.br y)) := by
      refine card_le_card_of_injOn (fun q => if S.M y (z q) then β else S.br (u q)) ?_ ?_
      · intro q hq
        have hq : S.I b q := by simpa using hq
        simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
        split_ifs with h2
        · exact hβ.2
        · exact (S.ne_br _ _ (hu1 q hq h2)).symm
      · intro q hq q' hq' e
        have hq : S.I b q := by simpa using hq
        have hq' : S.I b q' := by simpa using hq'
        refine hzi q q' hq hq' ?_
        have hbr : S.br (z q) = S.br (z q') := by rw [hz1, hz1]
        simp only at e
        split_ifs at e with h2 h3 h3
        · exact S.mate_unique y _ _ h2 h3 hbr
        · exact absurd (e.symm.trans (hz1 q').symm) (S.ne_br _ _ (hu2 q' hq' h3)).symm
        · exact absurd (e.trans (hz1 q).symm) (S.ne_br _ _ (hu2 q hq h2)).symm
        · have h4 := S.mate_unique y _ _ (hu1 q hq h2) (hu1 q' hq' h3) e
          exact S.mate_unique (u q) _ _ (S.symm _ _ (hu2 q hq h2))
            (h4 ▸ S.symm _ _ (hu2 q' hq' h3)) hbr
    rw [card_tr, card_erase_of_mem (mem_univ _), card_univ] at hle
    omega
  obtain ⟨q, hq, p, hp, hp'⟩ := hex
  have hpb : ¬ S.I b p := S.disj y b p (S.symm _ _ hby) hp
  have hpq : p ≠ q := by rintro rfl; exact hpb hq
  obtain ⟨_, x, hx1, hx2⟩ := (S'.joined p q).1 ((S.joined p q).2 ⟨hpq, z q, hp', hz2 q⟩)
  have h1 := (key hq hx2).2
  have h2 := S.joined_le hpb {S.br b, S.br y} (fun w r h3 h4 h5 => by
      rcases mem_insert.1 h4 with h6 | h6
      · exact S.same_br hpb h6 h3 h5
      · have := S.cover_unique p w y (mem_singleton.1 h6) h3 hp
        subst this; exact S.disj b w r hby h5)
    (S.tr b ∩ S'.tr x) (fun r hr => by
      simp only [mem_inter, mem_tr] at hr
      exact ⟨hr.1, (S'.joined p r).2 ⟨by rintro rfl; exact hpb hr.1, x, hx1, hr.2⟩⟩)
  rw [card_pair (S.ne_br _ _ hby)] at h2
  omega

/-- **Step 2.** Equal traces force equal adjacency of erased leaves. -/
theorem M_imp (S : Sys L X E J N t) (S' : Sys L X' E' J N t) (ht : Fintype.card E' < t) {f : X → X'}
    (hf : ∀ x, S'.tr (f x) = S.tr x) {x y : X} (h : S.M x y) : S'.M (f x) (f y) := by
  have hI : ∀ x p, S'.I (f x) p ↔ S.I x p := fun x p => by rw [← mem_tr, hf, mem_tr]
  by_contra hn
  have : Nonempty X' := ⟨f x⟩
  have h1 : ∀ p, S.I y p → ∃ w, S'.M (f x) w ∧ S'.I w p := by
    intro p hp
    have hxp : ¬ S.I x p := S.disj y x p (S.symm _ _ h) hp
    by_contra h2
    obtain ⟨q, h3, h4⟩ := (S'.reach (f x) p (by rwa [hI])).2 h2
    exact (S.reach x p hxp).1 ⟨q, (hI x q).1 h3, h4⟩ ⟨y, h, hp⟩
  choose! w hw1 hw2 using h1
  have h2 : #(S.tr y) ≤ #(univ : Finset E') := by
    refine card_le_card_of_injOn (fun p => S'.br (w p)) (fun _ _ => mem_univ _) ?_
    intro p hp q hq e
    have hp : S.I y p := by simpa using hp
    have hq : S.I y q := by simpa using hq
    by_contra hne
    have h3 := S'.mate_unique _ _ _ (hw1 p hp) (hw1 q hq) e
    have h4 := S'.lin (w p) (f y) p q hne (hw2 p hp) (h3 ▸ hw2 q hq) ((hI y p).2 hp) ((hI y q).2 hq)
    exact hn (h4 ▸ hw1 p hp)
  rw [card_tr, card_univ] at h2
  omega

/-- **Step 3.** Erased leaves in one branch stay in one branch. -/
theorem br_imp (S : Sys L X E J N t) (S' : Sys L X' E' J N t) {f : X → X'} (hi : Function.Surjective f)
    (hI : ∀ x p, S'.I (f x) p ↔ S.I x p) (hM : ∀ x y, S'.M (f x) (f y) ↔ S.M x y) {x y : X}
    (h : S.br x = S.br y) : S'.br (f x) = S'.br (f y) := by
  by_contra hn
  have hxy : x ≠ y := by rintro rfl; exact hn rfl
  rcases S'.diam _ _ hn (fun h1 => S.ne_br x y ((hM x y).1 h1) h) with ⟨p, h1, h2⟩ | ⟨z, h1, h2⟩
  · exact hxy (S.cover_unique p x y h ((hI x p).1 h1) ((hI y p).1 h2))
  · obtain ⟨z, rfl⟩ := hi z
    exact hxy (S.mate_unique z x y (S.symm _ _ ((hM x z).1 h1)) (S.symm _ _ ((hM y z).1 h2)) h)

/-- **The erased part is determined** as soon as the traces are. -/
theorem unique_of [Nonempty L] (S : Sys L X E J N t) (S' : Sys L X' E' J N t)
    (hc : Fintype.card E = Fintype.card E') (ht' : Fintype.card E < t)
    (h1 : ∀ b, ∃ x, S'.tr x = S.tr b) (h1' : ∀ b, ∃ x, S.tr x = S'.tr b) :
    ∃ (ψ : X ≃ X') (ε : E ≃ E'), (∀ x p, S'.I (ψ x) p ↔ S.I x p) ∧
      (∀ x y, S'.M (ψ x) (ψ y) ↔ S.M x y) ∧ ∀ x, S'.br (ψ x) = ε (S.br x) := by
  choose f hf using h1
  choose g hg using h1'
  rcases Nat.lt_or_ge t 2 with h2 | h2
  · have hE : Fintype.card E = 0 := by omega
    have : IsEmpty E := Fintype.card_eq_zero_iff.1 hE
    have : IsEmpty E' := Fintype.card_eq_zero_iff.1 (hc ▸ hE)
    have : IsEmpty X := ⟨fun x => isEmptyElim (S.br x)⟩
    have : IsEmpty X' := ⟨fun x => isEmptyElim (S'.br x)⟩
    exact ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  have gf : ∀ x, g (f x) = x := fun x => S.tr_inj h2 (by rw [hg, hf])
  have fg : ∀ x, f (g x) = x := fun x => S'.tr_inj h2 (by rw [hf, hg])
  have hI : ∀ x p, S'.I (f x) p ↔ S.I x p := fun x p => by rw [← mem_tr, hf, mem_tr]
  have hI' : ∀ x p, S.I (g x) p ↔ S'.I x p := fun x p => by rw [← mem_tr, hg, mem_tr]
  have hM : ∀ x y, S'.M (f x) (f y) ↔ S.M x y := fun x y =>
    ⟨fun h => by simpa [gf] using S'.M_imp S ht' hg h, S.M_imp S' (hc ▸ ht') hf⟩
  have hM' : ∀ x y, S.M (g x) (g y) ↔ S'.M x y := fun x y => by rw [← hM, fg, fg]
  obtain ⟨p⟩ := ‹Nonempty L›
  choose r hr _ using S.cover p
  choose r' hr' _ using S'.cover p
  have b1 := fun {x y} => S.br_imp S' (x := x) (y := y) (fun x => ⟨g x, fg x⟩) hI hM
  have b2 := fun {x y} => S'.br_imp S (x := x) (y := y) (fun x => ⟨f x, gf x⟩) hI' hM'
  refine ⟨⟨f, g, gf, fg⟩, ⟨fun e => S'.br (f (r e)), fun e => S.br (g (r' e)), fun e => ?_, fun e => ?_⟩,
    hI, hM, fun x => ?_⟩
  · have := b2 (x := r' (S'.br (f (r e)))) (y := f (r e)) (hr' _)
    simp only; rw [this, gf, hr]
  · have := b1 (x := r (S.br (g (r' e)))) (y := g (r' e)) (hr _)
    simp only; rw [this, fg, hr']
  · exact (b1 (hr _)).symm

/-- **The erased part is determined.** -/
theorem unique [Nonempty L] (S : Sys L X E J N t) (S' : Sys L X' E' J N t)
    (hc : Fintype.card E = Fintype.card E') (ht : (Fintype.card E - 1) ^ 2 ≤ t)
    (ht' : Fintype.card E < t) :
    ∃ (ψ : X ≃ X') (ε : E ≃ E'), (∀ x p, S'.I (ψ x) p ↔ S.I x p) ∧
      (∀ x y, S'.M (ψ x) (ψ y) ↔ S.M x y) ∧ ∀ x, S'.br (ψ x) = ε (S.br x) :=
  S.unique_of S' hc ht' (S.exists_tr S' hc (hc ▸ ht) (hc ▸ ht')) (S'.exists_tr S hc.symm ht ht')

end Sys
end Kept
