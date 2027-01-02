import PetersenParity.Main
import PetersenParity.Latin
/-! # The pentagon identity in every Moore graph of odd degree (Theorem 7.1) -/
set_option linter.unusedSectionVars false
namespace PetersenParity
open Equiv Equiv.Perm
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
namespace Moore
variable (hG : Moore G k)
include hG

/-- a list of a neighbourhood with two prescribed places -/
theorem exists_list {p x0 x1 : V} (h0 : G.Adj p x0) (h1 : G.Adj p x1) (hx : x0 ≠ x1) {j0 j1 : Fin k}
    (hj : j0 ≠ j1) : ∃ e : Fin k ≃ Nb G p, (e j0).1 = x0 ∧ (e j1).1 = x1 := by
  let f := hG.fr p
  let a := f.symm ⟨x0, h0⟩
  let b := f.symm ⟨x1, h1⟩
  have hab : a ≠ b := fun h => hx (congrArg Subtype.val (f.symm.injective h))
  have hc : a ≠ swap j0 a j1 := by
    intro h
    have := congrArg (swap j0 a) h
    rw [swap_apply_right, swap_apply_self] at this
    exact hj this
  refine ⟨((swap j0 a).trans (swap (swap j0 a j1) b)).trans f, ?_, ?_⟩
  · simp only [Equiv.trans_apply, swap_apply_left, swap_apply_of_ne_of_ne hc hab]
    simp [a]
  · simp only [Equiv.trans_apply, swap_apply_left]
    simp [b]

/-- sign of a list against the fixed one -/
noncomputable def κ {p : V} (e : Fin k ≃ Nb G p) : ℤˣ := sign (e.trans (hG.fr p).symm)

theorem sign_list {p q : V} (e : Fin k ≃ Nb G p) (e' : Fin k ≃ Nb G q) (f : Nb G p ≃ Nb G q) :
    sign ((e.trans f).trans e'.symm) = hG.κ e * hG.κ e' * hG.sg f := by
  have h : (e.trans f).trans e'.symm = ((e.trans (hG.fr p).symm).trans
      (((hG.fr p).trans f).trans (hG.fr q).symm)).trans (e'.trans (hG.fr q).symm).symm := by
    ext1 x; simp
  rw [h, sign_trans, sign_trans, sign_symm, κ, κ, sg]; ac_rfl

theorem prod_list {p : V} (e : Fin k ≃ Nb G p) (P : Fin k → Prop) [DecidablePred P]
    (Q : V → Prop) [DecidablePred Q] (h : ∀ j, P j ↔ Q (e j).1) (F : V → ℤˣ) :
    ∏ j with P j, F (e j).1 = ∏ x with G.Adj p x ∧ Q x, F x := by
  refine Finset.prod_bij (fun j _ => (e j).1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj; simpa using ⟨(e j).2, (h j).1 (by simpa using hj)⟩
  · intro i _ j _ hij; exact e.injective (Subtype.ext hij)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨j, hj⟩ := e.surjective ⟨x, hx.1⟩
    exact ⟨j, by simpa [h, hj] using hx.2, by rw [hj]⟩

/-- `∏ s(q,x)` over the neighbours `x` of `p` other than `w` -/
noncomputable def t (q p w : V) : ℤˣ := ∏ x with G.Adj p x ∧ x ≠ w, hG.s q x

theorem s_mul {a b c : V} (h : Far G a b) (h' : Far G b c) :
    hG.sg ((hG.β a b h).trans (hG.β b c h')) = hG.s a b * hG.s b c := by
  rw [sg_trans, s_far hG h, s_far hG h']

open Classical in
/-- **An identity for two unjoined vertices.** For `p`, `q` with common neighbour `w`. -/
theorem chord {n : ℕ} (hk : k = 2 * n + 1) {w p q : V} (hp : G.Adj w p) (hq : G.Adj w q)
    (hpq : p ≠ q) :
    hG.t q p w * hG.g p w * (hG.t p q w * hG.g q w) * (hG.s p q * (hG.g w p * hG.g w q)) =
      (-1) ^ (2 * n).choose 2 := by
  have fpq := hG.far hpq hp hq
  have hn : 1 < k := by
    have h1 : 1 < (G.neighborFinset w).card := Finset.one_lt_card.2
      ⟨p, by simpa using hp, q, by simpa using hq, hpq⟩
    rwa [G.card_neighborFinset_eq_degree, hG.regular w] at h1
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, hn⟩
  have hj : j0 ≠ j1 := by simp [j0, j1]
  obtain ⟨eP, hP0⟩ : ∃ e : Fin k ≃ Nb G p, (e j0).1 = w :=
    ⟨(swap j0 ((hG.fr p).symm ⟨w, hp.symm⟩)).trans (hG.fr p), by simp⟩
  obtain ⟨eQ, hQ0⟩ : ∃ e : Fin k ≃ Nb G q, (e j0).1 = w :=
    ⟨(swap j0 ((hG.fr q).symm ⟨w, hq.symm⟩)).trans (hG.fr q), by simp⟩
  obtain ⟨eW, hW0, hW1⟩ := hG.exists_list hp hq hpq hj
  let eW' : Fin k ≃ Nb G w := (swap j0 j1).trans eW
  have ne0 : ∀ {v : V} (e : Fin k ≃ Nb G v), (e j0).1 = w → ∀ j, j ≠ j0 ↔ (e j).1 ≠ w := by
    intro v e he j
    rw [← he, not_iff_not]
    exact ⟨fun h => by rw [h], fun h => e.injective (Subtype.ext h)⟩
  have farX : ∀ j, j ≠ j0 → Far G q (eP j).1 ∧ Far G (eP j).1 w := by
    intro j h
    have hx := (eP j).2
    have hxw := (ne0 eP hP0 j).1 h
    refine ⟨⟨fun e => fpq.2 (e ▸ hx), fun e => hxw (hG.uniq hpq hx.symm e.symm hp hq)⟩,
      hG.far hxw hx hp.symm⟩
  have farY : ∀ j, j ≠ j0 → Far G p (eQ j).1 ∧ Far G (eQ j).1 w := by
    intro j h
    have hx := (eQ j).2
    have hxw := (ne0 eQ hQ0 j).1 h
    refine ⟨⟨fun e => fpq.2 (e ▸ hx).symm, fun e => hxw (hG.uniq hpq e.symm hx.symm hp hq)⟩,
      hG.far hxw hx hq.symm⟩
  have farL : ∀ j, j ≠ j0 → j ≠ j1 → Far G p (eW j).1 ∧ Far G (eW j).1 q := by
    intro j h h'
    refine ⟨hG.far ?_ hp (eW j).2, hG.far ?_ (eW j).2 hq⟩
    · intro e; exact h (eW.injective (Subtype.ext (by rw [hW0, e])))
    · intro e; exact h' (eW.injective (Subtype.ext (by rw [hW1, e])))
  let R : Fin k → Perm (Fin k) := fun x => if h : x ≠ j0 then
    (eQ.trans ((hG.β q _ (farX x h).1).trans (hG.β _ w (farX x h).2))).trans eW.symm else 1
  let C : Fin k → Perm (Fin k) := fun y => if h : y ≠ j0 then
    (eP.trans ((hG.β p _ (farY y h).1).trans (hG.β _ w (farY y h).2))).trans eW'.symm else 1
  let S : Fin k → Perm (Fin k) := fun c => if h : c ≠ j0 ∧ c ≠ j1 then
    (eP.trans ((hG.β p _ (farL c h.1 h.2).1).trans (hG.β _ q (farL c h.1 h.2).2))).trans eQ.symm
    else (eP.trans (hG.β p q fpq)).trans eQ.symm
  have rR : ∀ x y c, x ≠ j0 → hG.tr w (hG.tr (eP x).1 (eQ y).1) = (eW c).1 → R x y = c := by
    intro x y c hx h
    simp only [R, dite_eq_left hx, Equiv.trans_apply]
    rw [Equiv.symm_apply_eq]; exact Subtype.ext h
  have rC : ∀ x y c, y ≠ j0 → hG.tr w (hG.tr (eQ y).1 (eP x).1) = (eW' c).1 → C y x = c := by
    intro x y c hx h
    simp only [C, dite_eq_left hx, Equiv.trans_apply]
    rw [Equiv.symm_apply_eq]; exact Subtype.ext h
  have rS : ∀ x y c, c ≠ j0 → c ≠ j1 → hG.tr q (hG.tr (eW c).1 (eP x).1) = (eQ y).1 →
      S c x = y := by
    intro x y c h0 h1 h
    simp only [S, dite_eq_left (And.intro h0 h1), Equiv.trans_apply]
    rw [Equiv.symm_apply_eq]; exact Subtype.ext h
  have rS1 : ∀ x y, hG.tr q (eP x).1 = (eQ y).1 → S j1 x = y := by
    intro x y h
    simp only [S, ne_eq, not_true_eq_false, and_false, dite_false, Equiv.trans_apply]
    rw [Equiv.symm_apply_eq]; exact Subtype.ext h
  have eW'0 : (eW' j0).1 = q := by simp [eW', hW1]
  have eW'1 : (eW' j1).1 = p := by simp [eW', hW0]
  have eW'2 : ∀ c, c ≠ j0 → c ≠ j1 → eW' c = eW c := by
    intro c h h'; simp [eW', swap_apply_of_ne_of_ne h h']
  -- the fixed point `w`
  have fR : ∀ x, x ≠ j0 → R x j0 = j0 := by
    intro x hx
    refine rR _ _ _ hx ?_
    rw [hQ0, hW0, hG.tr_eq (farX x hx).2.1.symm hp.symm (eP x).2, hG.tr_self hp.symm]
  have fC : ∀ y, y ≠ j0 → C y j0 = j0 := by
    intro y hy
    refine rC _ _ _ hy ?_
    rw [hP0, eW'0, hG.tr_eq (farY y hy).2.1.symm hq.symm (eQ y).2, hG.tr_self hq.symm]
  have fS : ∀ c, c ≠ j0 → S c j0 = j0 := by
    intro c hc
    by_cases h1 : c = j1
    · subst h1; refine rS1 _ _ ?_; rw [hP0, hQ0, hG.tr_self hq]
    · refine rS _ _ _ hc h1 ?_
      rw [hP0, hQ0, hG.tr_self (eW c).2, hG.tr_self hq]
  -- the Latin square
  have main : ∀ x y, x ≠ j0 → y ≠ j0 → ∃ c, R x y = c ∧ C y x = c ∧ S c x = y := by
    intro x y hx hy
    have X := (eP x).2; have Y := (eQ y).2
    have fX := farX x hx; have fY := farY y hy
    by_cases hxy : G.Adj (eP x).1 (eQ y).1
    · refine ⟨j1, rR _ _ _ hx ?_, rC _ _ _ hy ?_, rS1 _ _ ?_⟩
      · rw [hG.tr_self hxy.symm, hW1, hG.tr_eq fY.2.1 Y hq.symm]
      · rw [hG.tr_self hxy, eW'1, hG.tr_eq fX.2.1 X hp.symm]
      · exact hG.tr_eq fX.1.1.symm hxy.symm Y.symm
    · have hne : (eP x).1 ≠ (eQ y).1 := fun e => fX.1.2 (e ▸ Y)
      have hu := hG.cn_spec ⟨hne, hxy⟩
      set u := hG.cn (eP x).1 (eQ y).1
      have huw : ¬ G.Adj u w := by
        intro e
        have h1 : u = p := hG.uniq fX.2.1 hu.1 e X hp.symm
        rw [h1] at hu; exact fY.1.2 hu.2
      have huw' : u ≠ w := by intro e; rw [e] at hu; exact fX.2.2 hu.1.symm
      have hl := hG.cn_spec ⟨huw', huw⟩
      obtain ⟨c, hc⟩ := eW.surjective ⟨hG.cn u w, hl.2.symm⟩
      have hc' : (eW c).1 = hG.cn u w := by rw [hc]
      have tl : hG.tr w u = (eW c).1 := by rw [hc']; exact hG.tr_eq huw' hl.1 hl.2
      have r1 : R x y = c := rR _ _ _ hx (by rw [hG.tr_eq hne.symm hu.2 hu.1, tl])
      have c0 : c ≠ j0 := by
        rintro rfl; exact hy ((R x).injective (r1.trans (fR x hx).symm))
      have c1 : c ≠ j1 := by
        rintro rfl
        have : C y x = j0 := rC _ _ _ hy (by rw [hG.tr_eq hne hu.1 hu.2, tl, hW1, eW'0])
        exact hx ((C y).injective (this.trans (fC y hy).symm))
      refine ⟨c, r1, rC _ _ _ hy ?_, rS _ _ _ c0 c1 ?_⟩
      · rw [hG.tr_eq hne hu.1 hu.2, tl, eW'2 c c0 c1]
      · have h1 : (eP x).1 ≠ (eW c).1 := by
          intro e; exact fX.2.2 (by rw [e]; exact (eW c).2.symm)
        rw [hG.tr_eq h1 hu.1 (by rw [hc']; exact hl.1.symm), hG.tr_eq ?_ hu.2.symm Y.symm]
        intro e; rw [e] at hu; exact fX.1.2 hu.1
  have key := latin_parity_on (fun j => j ≠ j0) R C S
    (fun x hx y hy => by rw [not_not.1 hy, fR x hx]) (fun x hx y hy => by rw [not_not.1 hy, fC x hx])
    (fun x hx y hy => by rw [not_not.1 hy, fS x hx])
    (fun x y hx hy => by obtain ⟨c, h1, h2, _⟩ := main x y hx hy; rw [h1, h2])
    (fun x y hx hy => by obtain ⟨c, h1, _, h3⟩ := main x y hx hy; rw [h1, h3])
  have hcard : (Finset.univ.filter fun j : Fin k => j ≠ j0).card = 2 * n := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]; omega
  have sq1 : ∀ x : ℤˣ, x ^ (2 * n) = 1 := fun x => by rw [pow_mul, Int.units_sq, one_pow]
  have pR : ∏ x with x ≠ j0, sign (R x) = hG.t q p w * hG.g p w := by
    rw [Finset.prod_congr rfl (g := fun x => (hG.κ eQ * hG.κ eW) *
      (hG.s q (eP x).1 * hG.s w (eP x).1))]
    · rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, sq1, one_mul,
        hG.prod_list eP _ (fun x => x ≠ w) (ne0 eP hP0) (fun x => hG.s q x * hG.s w x),
        Finset.prod_mul_distrib]; rfl
    · intro x hx
      have hx : x ≠ j0 := by simpa using hx
      simp only [R, dite_eq_left hx]
      rw [sign_list, s_mul, hG.s_symm w]
  have pC : ∏ x with x ≠ j0, sign (C x) = hG.t p q w * hG.g q w := by
    rw [Finset.prod_congr rfl (g := fun x => (hG.κ eP * hG.κ eW') *
      (hG.s p (eQ x).1 * hG.s w (eQ x).1))]
    · rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, sq1, one_mul,
        hG.prod_list eQ _ (fun x => x ≠ w) (ne0 eQ hQ0) (fun x => hG.s p x * hG.s w x),
        Finset.prod_mul_distrib]; rfl
    · intro x hx
      have hx : x ≠ j0 := by simpa using hx
      simp only [C, dite_eq_left hx]
      rw [sign_list, s_mul, hG.s_symm w]
  have ne1 : ∀ j, j ≠ j0 ↔ (eW j).1 ≠ p := by
    intro j; rw [← hW0, not_iff_not]
    exact ⟨fun h => by rw [h], fun h => eW.injective (Subtype.ext h)⟩
  have ne2 : ∀ j, j ≠ j1 ↔ (eW j).1 ≠ q := by
    intro j; rw [← hW1, not_iff_not]
    exact ⟨fun h => by rw [h], fun h => eW.injective (Subtype.ext h)⟩
  have pS : ∏ x with x ≠ j0, sign (S x) = hG.s p q * (hG.g w p * hG.g w q) := by
    rw [Finset.prod_congr rfl (g := fun x => (hG.κ eP * hG.κ eQ) *
      (hG.s p (eW x).1 * (if x = j1 then 1 else hG.s (eW x).1 q)))]
    · rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, sq1, one_mul, Finset.prod_mul_distrib,
        hG.prod_list eW _ (fun x => x ≠ p) ne1 (fun x => hG.s p x)]
      have h1 : (∏ x with x ≠ j0, if x = j1 then 1 else hG.s (eW x).1 q) =
          ∏ x with x ≠ j0 ∧ x ≠ j1, hG.s q (eW x).1 := by
        rw [← Finset.filter_filter, Finset.prod_filter (fun x => x ≠ j1)]
        refine Finset.prod_congr rfl fun x _ => ?_
        by_cases h : x = j1 <;> simp [h, hG.s_symm q]
      have h2 : hG.g w q = hG.s p q * ∏ x with G.Adj w x ∧ x ≠ p ∧ x ≠ q, hG.s q x := by
        rw [g, ← Finset.mul_prod_erase _ _ (show p ∈ _ by simpa using ⟨hp, hpq⟩), hG.s_symm q p]
        congr 2
        ext x; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [h1, hG.prod_list eW _ (fun x => x ≠ p ∧ x ≠ q) (fun j => and_congr (ne1 j) (ne2 j))
        (fun x => hG.s q x), h2]
      change hG.g w p * _ = _
      rw [mul_left_comm (hG.g w p), ← mul_assoc, Int.units_mul_self, one_mul]
    · intro x hx
      have hx : x ≠ j0 := by simpa using hx
      by_cases h1 : x = j1
      · subst h1
        simp only [S, ne_eq, not_true_eq_false, and_false, dite_false, ite_true, mul_one]
        rw [sign_list, hW1, hG.s_far fpq]
      · simp only [S, dite_eq_left (And.intro hx h1), ite_eq_right h1]
        rw [sign_list, s_mul]
  rw [pR, pC, pS, hcard] at key
  exact key

/-- **Identity (7.1)**, the Latin square of order `k - 2` on a pentagon `i a a' j r`. -/
theorem star {i a a' j r : V} (ia : G.Adj i a) (aa' : G.Adj a a') (a'j : G.Adj a' j)
    (jr : G.Adj j r) (ri : G.Adj r i) (har : a ≠ r) (hij : i ≠ j) (ha'i : a' ≠ i) (ha'r : a' ≠ r) :
    (∏ q with G.Adj a q ∧ (q ≠ i ∧ q ≠ a'), (hG.s i q * hG.s q j)) *
    (∏ b with G.Adj i b ∧ (b ≠ r ∧ b ≠ a), (hG.s a b * hG.s b j)) *
    (∏ y with G.Adj j y ∧ (y ≠ r ∧ y ≠ a'), (hG.s a y * hG.s y i)) =
      (-1) ^ (k - 2).choose 2 := by
  have fij := hG.far hij ri jr.symm
  have haj : a ≠ j := by rintro rfl; exact hG.tri ia jr ri
  have fja := hG.far haj.symm a'j aa'.symm
  have far_ : Far G a r := hG.far har ia ri.symm
  have hn : 1 < k := by
    have h1 : 1 < (G.neighborFinset i).card := Finset.one_lt_card.2
      ⟨a, by simpa using ia, r, by simpa using ri.symm, har⟩
    rwa [G.card_neighborFinset_eq_degree, hG.regular i] at h1
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, hn⟩
  have hj : j0 ≠ j1 := by simp [j0, j1]
  obtain ⟨eI, hI0, hI1⟩ := hG.exists_list ri.symm ia har.symm hj
  let eJ : Fin k ≃ Nb G j := eI.trans (hG.β i j fij)
  let eA : Fin k ≃ Nb G a := eJ.trans (hG.β j a fja)
  have vJ : ∀ x, (eJ x).1 = hG.tr j (eI x).1 := fun _ => rfl
  have vA : ∀ x, (eA x).1 = hG.tr a (eJ x).1 := fun _ => rfl
  have hJ0 : (eJ j0).1 = r := by rw [vJ, hI0, hG.tr_self jr.symm]
  have hJ1 : (eJ j1).1 = a' := by rw [vJ, hI1, hG.tr_eq haj aa'.symm a'j]
  have hA0 : (eA j0).1 = i := by rw [vA, hJ0, hG.tr_eq har.symm ri.symm ia]
  have hA1 : (eA j1).1 = a' := by rw [vA, hJ1, hG.tr_self aa'.symm]
  have ne : ∀ {v : V} (e : Fin k ≃ Nb G v) {c : Fin k} {x : V}, (e c).1 = x →
      ∀ j, j ≠ c ↔ (e j).1 ≠ x := by
    intro v e c x he j
    rw [← he, not_iff_not]
    exact ⟨fun h => by rw [h], fun h => e.injective (Subtype.ext h)⟩
  let P : Fin k → Prop := fun x => x ≠ j0 ∧ x ≠ j1
  -- adjacency of `z` and `z'`, and of `q_z` and `z'`
  have adjJ : ∀ x, P x → G.Adj (eI x).1 (eJ x).1 := by
    intro x hx
    have h1 := (ne eI hI0 x).1 hx.1
    exact (hG.tr_step ri jr.symm hij (eI x).2 h1).1.symm
  have adjA : ∀ x, P x → G.Adj (eA x).1 (eJ x).1 := by
    intro x hx
    have h1 := (ne eJ hJ1 x).1 hx.2
    exact (hG.tr_step a'j aa'.symm haj.symm (eJ x).2 h1).1
  have farQ : ∀ x, P x → Far G i (eA x).1 ∧ Far G (eA x).1 j := by
    intro x hx
    have h0 := (ne eA hA0 x).1 hx.1
    have h1 := (ne eA hA1 x).1 hx.2
    exact ⟨hG.far h0.symm ia.symm (eA x).2,
      ⟨fun e => fja.2 (e ▸ (eA x).2).symm, fun e => h1 (hG.uniq haj (eA x).2.symm e aa'.symm a'j)⟩⟩
  have farB : ∀ x, P x → Far G a (eI x).1 ∧ Far G (eI x).1 j := by
    intro x hx
    have h0 := (ne eI hI0 x).1 hx.1
    have h1 := (ne eI hI1 x).1 hx.2
    exact ⟨hG.far h1.symm ia (eI x).2,
      ⟨fun e => fij.2 (e ▸ (eI x).2), fun e => h0 (hG.uniq hij (eI x).2.symm e ri jr.symm)⟩⟩
  have farC : ∀ x, P x → Far G a (eJ x).1 ∧ Far G (eJ x).1 i := by
    intro x hx
    have h0 := (ne eJ hJ0 x).1 hx.1
    have h1 := (ne eJ hJ1 x).1 hx.2
    refine ⟨⟨fun e => fja.2 (e ▸ (eJ x).2), fun e => h1 (hG.uniq haj e.symm (eJ x).2.symm aa'.symm a'j)⟩,
      ⟨fun e => fij.2 (e ▸ (eJ x).2).symm, fun e => h0 (hG.uniq hij e (eJ x).2.symm ri jr.symm)⟩⟩
  classical
  let R : Fin k → Perm (Fin k) := fun x => if h : P x then
    (eI.trans ((hG.β i _ (farQ x h).1).trans (hG.β _ j (farQ x h).2))).trans eJ.symm else 1
  let C : Fin k → Perm (Fin k) := fun x => if h : P x then
    (eA.trans ((hG.β a _ (farB x h).1).trans (hG.β _ j (farB x h).2))).trans eJ.symm else 1
  let F : Fin k → Perm (Fin k) := fun x => if h : P x then
    (eA.trans ((hG.β a _ (farC x h).1).trans (hG.β _ i (farC x h).2))).trans eI.symm else 1
  -- the three-cycle `j0 ↦ j1 ↦ c ↦ j0`
  let T : Fin k → Perm (Fin k) := fun c => (swap j0 j1).trans (swap j0 c)
  let S : Fin k → Perm (Fin k) := fun c => (F c).trans (T c)
  have rR : ∀ x y c, P x → hG.tr j (hG.tr (eA x).1 (eI y).1) = (eJ c).1 → R x y = c := by
    intro x y c hx h
    simp only [R, dite_eq_left hx, Equiv.trans_apply]
    rw [Equiv.symm_apply_eq]; exact Subtype.ext h
  have rC : ∀ x y c, P x → hG.tr j (hG.tr (eI x).1 (eA y).1) = (eJ c).1 → C x y = c := by
    intro x y c hx h
    simp only [C, dite_eq_left hx, Equiv.trans_apply]
    rw [Equiv.symm_apply_eq]; exact Subtype.ext h
  have rF : ∀ x y c, P x → hG.tr i (hG.tr (eJ x).1 (eA y).1) = (eI c).1 → F x y = c := by
    intro x y c hx h
    simp only [F, dite_eq_left hx, Equiv.trans_apply]
    rw [Equiv.symm_apply_eq]; exact Subtype.ext h
  have T1 : ∀ c, P c → T c c = j0 := by
    intro c hc; simp [T, swap_apply_of_ne_of_ne hc.1 hc.2]
  have T2 : ∀ c, P c → T c j0 = j1 := by
    intro c hc; simp [T, swap_apply_of_ne_of_ne hj.symm hc.2.symm]
  have T3 : ∀ c, P c → T c j1 = c := by intro c hc; simp [T]
  have T4 : ∀ c y, P c → P y → y ≠ c → T c y = y := by
    intro c y _ hy h; simp [T, swap_apply_of_ne_of_ne hy.1 hy.2, swap_apply_of_ne_of_ne hy.1 h]
  have R0 : ∀ x, P x → R x j0 = j0 := by
    intro x hx
    refine rR _ _ _ hx ?_
    have hq := farQ x hx
    have hqr : (eA x).1 ≠ r := fun e => far_.2 (by rw [← e]; exact (eA x).2)
    have hqr' : ¬ G.Adj r (eA x).1 := fun e => (ne eA hA0 x).1 hx.1
      (hG.uniq far_.1 (eA x).2.symm e.symm ia ri.symm)
    have hc := hG.cn_spec ⟨hqr.symm, hqr'⟩
    rw [hI0, hJ0, hG.tr_eq hqr.symm hc.1 hc.2, hG.tr_eq ?_ hc.1.symm jr.symm]
    intro e; rw [e] at hc; exact hq.2.2 hc.2.symm
  have R1 : ∀ x, P x → R x j1 = j1 := by
    intro x hx
    refine rR _ _ _ hx ?_
    rw [hI1, hJ1, hG.tr_self (eA x).2, hG.tr_eq haj aa'.symm a'j]
  have C0 : ∀ x, P x → C x j0 = j0 := by
    intro x hx
    refine rC _ _ _ hx ?_
    rw [hA0, hJ0, hG.tr_self (eI x).2, hG.tr_eq hij ri jr.symm]
  have C1 : ∀ x, P x → C x j1 = j1 := by
    intro x hx
    refine rC _ _ _ hx ?_
    have hb := farB x hx
    have h1 : a' ≠ (eI x).1 := fun e => hb.1.2 (e ▸ aa')
    have h2 : ¬ G.Adj a' (eI x).1 := fun e => ha'i (hG.uniq hb.1.1 aa'.symm e ia (eI x).2)
    have hc := hG.cn_spec ⟨h1, h2⟩
    rw [hA1, hJ1, hG.tr_eq h1 hc.1 hc.2, hG.tr_eq ?_ hc.1.symm a'j]
    intro e; rw [e] at hc; exact hb.2.2 hc.2.symm
  have F0 : ∀ x, P x → F x j0 = x := by
    intro x hx
    refine rF _ _ _ hx ?_
    have h := adjJ x hx
    rw [hA0, hG.tr_eq (farC x hx).2.1.symm (eI x).2.symm h, hG.tr_self (eI x).2.symm]
  have F1 : ∀ x, P x → F x j1 = j0 := by
    intro x hx
    refine rF _ _ _ hx ?_
    have h1 := (ne eJ hJ1 x).1 hx.2
    rw [hA1, hI0, hG.tr_eq h1.symm a'j.symm (eJ x).2, hG.tr_eq hij.symm jr.symm ri]
  have Fx : ∀ x, P x → F x x = j1 := by
    intro x hx
    refine rF _ _ _ hx ?_
    have hq := farQ x hx
    rw [hG.tr_self (adjA x hx), hI1, hG.tr_eq hq.1.1.symm (eA x).2 ia.symm]
  have S0 : ∀ x, P x → S x j0 = j0 := fun x hx => by
    show T x (F x j0) = j0; rw [F0 x hx, T1 x hx]
  have S1 : ∀ x, P x → S x j1 = j1 := fun x hx => by
    show T x (F x j1) = j1; rw [F1 x hx, T2 x hx]
  have fixes : ∀ (f : Fin k → Perm (Fin k)), (∀ x, P x → f x j0 = j0) → (∀ x, P x → f x j1 = j1) →
      ∀ x, P x → ∀ y, ¬ P y → f x y = y := by
    intro f h0 h1 x hx y hy
    by_cases h : y = j0
    · rw [h, h0 x hx]
    · have : y = j1 := by by_contra h'; exact hy ⟨h, h'⟩
      rw [this, h1 x hx]
  have main : ∀ x y, P x → P y → ∃ c, R x y = c ∧ C y x = c ∧ S c x = y := by
    intro z b hz hb
    have hq := farQ z hz
    have hB := farB b hb
    by_cases hzb : z = b
    · subst hzb
      have h1 := adjJ z hz
      have h2 := adjA z hz
      have hne : (eI z).1 ≠ (eA z).1 := fun e => hB.1.2 (by rw [e]; exact (eA z).2)
      refine ⟨z, rR _ _ _ hz ?_, rC _ _ _ hz ?_, ?_⟩
      · rw [hG.tr_eq hne h1.symm h2.symm, hG.tr_self (eJ z).2.symm]
      · rw [hG.tr_eq hne.symm h2.symm h1.symm, hG.tr_self (eJ z).2.symm]
      · show T z (F z z) = z; rw [Fx z hz, T3 z hz]
    · -- `u` is the common neighbour of `q_z` and `b`
      have hne : (eI b).1 ≠ (eA z).1 := fun e => hB.1.2 (by rw [e]; exact (eA z).2)
      have hnadj : ¬ G.Adj (eI b).1 (eA z).1 := fun e =>
        (ne eI hI1 b).1 hb.2 (hG.uniq hq.1.1 (eI b).2.symm e ia.symm (eA z).2)
      have hu := hG.cn_spec ⟨hne, hnadj⟩
      set u := hG.cn (eI b).1 (eA z).1
      have uj : u ≠ j := by intro e; rw [e] at hu; exact hB.2.2 hu.1.symm
      have uj' : ¬ G.Adj u j := by
        intro e
        have e1 : u = (eJ z).1 := hG.uniq hq.2.1 hu.2 e (adjA z hz).symm (eJ z).2.symm
        have e2 : u = (eJ b).1 := hG.uniq hB.2.1 hu.1 e (adjJ b hb).symm (eJ b).2.symm
        exact hzb (eJ.injective (Subtype.ext (e1.symm.trans e2)))
      have hl := hG.cn_spec ⟨uj, uj'⟩
      obtain ⟨c, hc⟩ := eJ.surjective ⟨hG.cn u j, hl.2.symm⟩
      have hc' : (eJ c).1 = hG.cn u j := by rw [hc]
      have tl : hG.tr j u = (eJ c).1 := by rw [hc']; exact hG.tr_eq uj hl.1 hl.2
      have r1 : R z b = c := rR _ _ _ hz (by rw [hG.tr_eq hne hu.1 hu.2, tl])
      have hcP : P c := by
        constructor
        · rintro rfl; exact hb.1 ((R z).injective (r1.trans (R0 z hz).symm))
        · rintro rfl; exact hb.2 ((R z).injective (r1.trans (R1 z hz).symm))
      have cu : G.Adj (eJ c).1 u := by rw [hc']; exact hl.1
      have hbc : b ≠ c := by
        rintro rfl; exact hG.tri (adjJ b hb) cu hu.1
      have hF : F c z = b := by
        refine rF _ _ _ hcP ?_
        have h1 : (eA z).1 ≠ (eJ c).1 := fun e => (farC c hcP).1.2 (by rw [← e]; exact (eA z).2)
        have h2 : u ≠ i := by intro e; rw [e] at hu; exact hq.1.2 hu.2
        rw [hG.tr_eq h1 hu.2 cu.symm, hG.tr_eq h2 hu.1.symm (eI b).2.symm]
      refine ⟨c, r1, rC _ _ _ hb (by rw [hG.tr_eq hne.symm hu.2 hu.1, tl]), ?_⟩
      show T c (F c z) = b
      rw [hF, T4 c b hcP hb hbc]
  have key := latin_parity_on P R C S (fixes R R0 R1) (fixes C C0 C1) (fixes S S0 S1)
    (fun x y hx hy => by obtain ⟨c, h1, h2, _⟩ := main x y hx hy; rw [h1, h2])
    (fun x y hx hy => by obtain ⟨c, h1, _, h3⟩ := main x y hx hy; rw [h1, h3])
  have hcard : (Finset.univ.filter P).card = k - 2 := by
    have : Finset.univ.filter P = (Finset.univ.erase j0).erase j1 := by
      ext x; simp [P, and_comm]
    rw [this, Finset.card_erase_of_mem (by simp [hj.symm]), Finset.card_erase_of_mem (by simp),
      Finset.card_univ, Fintype.card_fin]; omega
  have sT : ∀ c, P c → sign (T c) = 1 := by
    intro c hc
    simp only [T]; rw [sign_trans, sign_swap hj, sign_swap hc.1.symm]; rfl
  have pR : ∏ x with P x, sign (R x) = (hG.κ eI * hG.κ eJ) ^ (k - 2) *
      ∏ q with G.Adj a q ∧ (q ≠ i ∧ q ≠ a'), (hG.s i q * hG.s q j) := by
    rw [← hG.prod_list eA P (fun x => x ≠ i ∧ x ≠ a') (fun j => and_congr (ne eA hA0 j) (ne eA hA1 j))
      (fun q => hG.s i q * hG.s q j), ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hx : P x := by simpa using hx
    simp only [R, dite_eq_left hx]; rw [sign_list, s_mul]
  have pC : ∏ x with P x, sign (C x) = (hG.κ eA * hG.κ eJ) ^ (k - 2) *
      ∏ b with G.Adj i b ∧ (b ≠ r ∧ b ≠ a), (hG.s a b * hG.s b j) := by
    rw [← hG.prod_list eI P (fun x => x ≠ r ∧ x ≠ a) (fun j => and_congr (ne eI hI0 j) (ne eI hI1 j))
      (fun b => hG.s a b * hG.s b j), ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hx : P x := by simpa using hx
    simp only [C, dite_eq_left hx]; rw [sign_list, s_mul]
  have pS : ∏ x with P x, sign (S x) = (hG.κ eA * hG.κ eI) ^ (k - 2) *
      ∏ y with G.Adj j y ∧ (y ≠ r ∧ y ≠ a'), (hG.s a y * hG.s y i) := by
    rw [← hG.prod_list eJ P (fun x => x ≠ r ∧ x ≠ a') (fun j => and_congr (ne eJ hJ0 j) (ne eJ hJ1 j))
      (fun y => hG.s a y * hG.s y i), ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hx : P x := by simpa using hx
    simp only [S, F, dite_eq_left hx]; rw [sign_trans, sT x hx, one_mul, sign_list, s_mul]
  rw [pR, pC, pS, hcard] at key
  rw [← key]
  have hκ : (hG.κ eI * hG.κ eJ) ^ (k - 2) * (hG.κ eA * hG.κ eJ) ^ (k - 2) *
      (hG.κ eA * hG.κ eI) ^ (k - 2) = 1 := by
    rw [← mul_pow, ← mul_pow]
    have : hG.κ eI * hG.κ eJ * (hG.κ eA * hG.κ eJ) * (hG.κ eA * hG.κ eI) =
        (hG.κ eI * hG.κ eI) * (hG.κ eJ * hG.κ eJ) * (hG.κ eA * hG.κ eA) := by ac_rfl
    rw [this, Int.units_mul_self, Int.units_mul_self, Int.units_mul_self]; simp
  symm
  rw [show ∀ x y z A B D : ℤˣ, x * A * (y * B) * (z * D) = (x * y * z) * (A * B * D) from
    fun x y z A B D => by ac_rfl, hκ, one_mul]

/-- `c(u,v) = g_u(v) g_v(u)`. -/
noncomputable def c (u v : V) : ℤˣ := hG.g u v * hG.g v u

theorem c_symm (u v : V) : hG.c u v = hG.c v u := mul_comm _ _

theorem prod_pull {p : V} (F : V → ℤˣ) {w z : V} (hz : G.Adj p z) (hzw : z ≠ w) :
    ∏ x with G.Adj p x ∧ x ≠ w, F x = F z * ∏ x with G.Adj p x ∧ (x ≠ w ∧ x ≠ z), F x := by
  rw [← Finset.mul_prod_erase _ _ (show z ∈ _ by simpa using ⟨hz, hzw⟩)]
  congr 2
  ext x; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

/-- **Theorem 7.1.** In every Moore graph of odd degree `k = 2n+1`, the product of `c` over the
edges of a pentagon is `-ε`, where `ε = (-1)^n`. No claw is assumed to have an involutive
return map. -/
theorem pentagon {n : ℕ} (hk : k = 2 * n + 1) {i a a' j r : V} (ia : G.Adj i a) (aa' : G.Adj a a')
    (a'j : G.Adj a' j) (jr : G.Adj j r) (ri : G.Adj r i) (har : a ≠ r) (hij : i ≠ j)
    (ha'i : a' ≠ i) (ha'r : a' ≠ r) :
    hG.c i a * hG.c a a' * hG.c a' j * hG.c j r * hG.c r i = -(-1) ^ n := by
  have haj : a ≠ j := by rintro rfl; exact hG.tri ia jr ri
  have hS := hG.star ia aa' a'j jr ri har hij ha'i ha'r
  have h1 := hG.chord hk aa'.symm a'j haj
  have h2 := hG.chord hk ri jr.symm hij
  have hn : 0 < n := by
    have h1 : 1 < (G.neighborFinset i).card := Finset.one_lt_card.2
      ⟨a, by simpa using ia, r, by simpa using ri.symm, har⟩
    rw [G.card_neighborFinset_eq_degree, hG.regular i] at h1; omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsign : ((-1 : ℤˣ)) ^ (k - 2).choose 2 = -(-1) ^ (m + 1) := by
    have : (k - 2).choose 2 = m * (2 * m + 1) := by
      rw [show k - 2 = 2 * m + 1 by omega, Nat.choose_two_right]
      rw [show (2 * m + 1) * (2 * m + 1 - 1) = 2 * (m * (2 * m + 1)) by
        rw [Nat.add_sub_cancel]; ring, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [this, pow_mul, pow_succ, mul_comm 2 m, pow_mul, Int.units_sq, one_mul, pow_succ]; simp
  rw [hsign] at hS
  -- expand every product at its special neighbours
  have t1 : hG.t j a a' = hG.s i j * ∏ q with G.Adj a q ∧ (q ≠ i ∧ q ≠ a'), hG.s q j := by
    rw [t, hG.prod_pull _ ia.symm ha'i.symm, hG.s_symm j i]
    congr 1
    refine Finset.prod_congr ?_ fun x _ => hG.s_symm _ _
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have t2 : hG.t a j a' = hG.s a r * ∏ y with G.Adj j y ∧ (y ≠ r ∧ y ≠ a'), hG.s a y := by
    rw [t, hG.prod_pull _ jr ha'r.symm]
    congr 1
    refine Finset.prod_congr ?_ fun x _ => rfl
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have t3 : hG.t j i r = hG.s a j * ∏ b with G.Adj i b ∧ (b ≠ r ∧ b ≠ a), hG.s b j := by
    rw [t, hG.prod_pull _ ia har, hG.s_symm j a]
    exact congrArg _ (Finset.prod_congr rfl fun x _ => hG.s_symm _ _)
  have t4 : hG.t i j r = hG.s i a' * ∏ y with G.Adj j y ∧ (y ≠ r ∧ y ≠ a'), hG.s y i := by
    rw [t, hG.prod_pull _ a'j.symm ha'r]
    exact congrArg _ (Finset.prod_congr rfl fun x _ => hG.s_symm _ _)
  have g1 : hG.g i a = hG.s a r * ∏ b with G.Adj i b ∧ (b ≠ r ∧ b ≠ a), hG.s a b := by
    rw [g, hG.prod_pull _ ri.symm har.symm]
    congr 1
    refine Finset.prod_congr ?_ fun x _ => rfl
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have g2 : hG.g a i = hG.s i a' * ∏ q with G.Adj a q ∧ (q ≠ i ∧ q ≠ a'), hG.s i q := by
    rw [g, hG.prod_pull _ aa' ha'i]
  simp only [Finset.prod_mul_distrib] at hS
  rw [t1, t2] at h1
  rw [t3, t4] at h2
  simp only [c]
  rw [g1, g2, ← hS]
  generalize (∏ q with G.Adj a q ∧ (q ≠ i ∧ q ≠ a'), hG.s i q) = A1 at *
  generalize (∏ q with G.Adj a q ∧ (q ≠ i ∧ q ≠ a'), hG.s q j) = A2 at *
  generalize (∏ b with G.Adj i b ∧ (b ≠ r ∧ b ≠ a), hG.s a b) = B1 at *
  generalize (∏ b with G.Adj i b ∧ (b ≠ r ∧ b ≠ a), hG.s b j) = B2 at *
  generalize (∏ y with G.Adj j y ∧ (y ≠ r ∧ y ≠ a'), hG.s a y) = D1 at *
  generalize (∏ y with G.Adj j y ∧ (y ≠ r ∧ y ≠ a'), hG.s y i) = D2 at *
  have h12 := h1.trans h2.symm
  clear h1 h2 hS t1 t2 t3 t4 g1 g2
  generalize hG.s i j = x1 at *
  generalize hG.s a j = x2 at *
  generalize hG.s a r = x3 at *
  generalize hG.s i a' = x4 at *
  generalize hG.g a a' = y1 at *
  generalize hG.g a' a = y2 at *
  generalize hG.g a' j = y3 at *
  generalize hG.g j a' = y4 at *
  generalize hG.g j r = y5 at *
  generalize hG.g r j = y6 at *
  generalize hG.g r i = y7 at *
  generalize hG.g i r = y8 at *
  -- the identity is now about signs only
  have inv : ∀ x y : ℤˣ, x = y ↔ x * y = 1 := by decide
  rw [inv] at h12 ⊢
  rw [← h12]
  have sq1 : ∀ x : ℤˣ, x * x = 1 := Int.units_mul_self
  have sq2 : ∀ x y : ℤˣ, x * (x * y) = y := fun x y => by rw [← mul_assoc, sq1, one_mul]
  simp only [mul_comm, mul_left_comm, mul_assoc, sq1, sq2, one_mul, mul_one]

end Moore
end PetersenParity
