import Full
import Rigid

/-!
# A plane that is close to a plane over a field is isomorphic to it
-/

open Finset Classical

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

variable {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
variable {I : P → L → Prop} {I' : P' → L' → Prop} {M : P → P' → Prop} {N : L → L' → Prop}
variable {n s : ℕ}

lemma UU_empty {α β : Type*} [Fintype α] {M : α → β → Prop} (h : UU M = ∅) (x : α) : ∃ q, M x q := by
  by_contra hh; push Not at hh
  exact notMem_empty x (h ▸ mem_UU.2 hh)

/-- for a full matching the changes at a line are counted by `tau` -/
lemma DD_full (hU : UU M = ∅) (m : L) (m' : L') :
    #(DD (flip I) (flip I') M m m') ≤ #{p : P × P' | M p.1 p.2 ∧ I p.1 m ∧ ¬ I' p.2 m'} := by
  refine card_le_card_of_surjOn Prod.fst fun x hx => ?_
  obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
  obtain ⟨q, hq⟩ := UU_empty hU x
  exact ⟨(x, q), mem_coe.2 (mem_filter.2 ⟨mem_univ _, hq, h1, fun h3 => h2 ⟨q, hq, h3⟩⟩), rfl⟩

lemma small_change {d k S : ℕ} (hI : Pl I n) (hI' : Pl I' s) (hp : Par n s d k S)
    (h : Inv I I' M N (4 * d) S) (h1 : UU M = ∅) (h4 : UU (flip N) = ∅)
    {x : P} {q : P'} (hxq : M x q) : 572 * #(DD I' I (flip N) q x) ≤ k := by
  have hk1 := hp.k1
  have hk2 := hp.k2
  have hn2 := hp.n2
  have hs1 := hp.s1
  have hn1 := hp.n1
  have hd0 : 40000 ≤ d := by nlinarith
  set E : Finset (L' × L) := {e : L' × L | (flip N) e.1 e.2 ∧ (flip I') e.1 q ∧ (flip I) e.2 x} with hE
  have a1 : 3 * (4 * d) * #(DD I' I (flip N) q x) ≤
      ∑ e ∈ E, #(DD (flip I) (flip I') M e.2 e.1) :=
    (Nat.mul_le_mul_left _ (DD_full (I := flip I') (I' := flip I) h4 q x)).trans
      (tau hI'.dual hI.dual h.swap.dual (by omega) (m := q) (m' := x) hxq)
  have a2 : ∀ e ∈ E, 3 * (4 * d) * #(DD (flip I) (flip I') M e.2 e.1) ≤
      ∑ p ∈ ({p : P × P' | M p.1 p.2 ∧ I p.1 e.2 ∧ I' p.2 e.1} : Finset _), #(DD I' I (flip N) p.2 p.1) :=
    fun e he => (Nat.mul_le_mul_left _ (DD_full h1 e.2 e.1)).trans
      (tau hI hI' h (by omega) (mem_filter.1 he).2.1)
  have cE : #E ≤ n + 1 := by
    rw [← hI.th x]
    refine card_le_card_of_injOn Prod.snd (fun e he => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2.2.2⟩)) ?_
    intro a ha b hb e
    exact Prod.ext (h.l.pM.r (mem_filter.1 (mem_coe.1 ha)).2.1 (e ▸ (mem_filter.1 (mem_coe.1 hb)).2.1)) e
  have a3 : ∑ e ∈ E, ∑ p ∈ ({p : P × P' | M p.1 p.2 ∧ I p.1 e.2 ∧ I' p.2 e.1} : Finset _),
      #(DD I' I (flip N) p.2 p.1) ≤ (n + 1) * #(DD I' I (flip N) q x) + S := by
    have b1 : ∀ e ∈ E, ∑ p ∈ ({p : P × P' | M p.1 p.2 ∧ I p.1 e.2 ∧ I' p.2 e.1} : Finset _),
        #(DD I' I (flip N) p.2 p.1) ≤ #(DD I' I (flip N) q x) +
        ∑ p ∈ ({p : P × P' | M p.1 p.2 ∧ I p.1 e.2 ∧ I' p.2 e.1} : Finset _).erase (x, q),
          #(DD I' I (flip N) p.2 p.1) := by
      intro e _
      by_cases hm : (x, q) ∈ ({p : P × P' | M p.1 p.2 ∧ I p.1 e.2 ∧ I' p.2 e.1} : Finset _)
      · rw [← add_sum_erase _ _ hm]
      · rw [erase_eq_of_notMem hm]; exact Nat.le_add_left _ _
    refine (sum_le_sum b1).trans ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ cE) ?_
    refine le_trans ?_ ((Nat.le_add_right _ _).trans h.p.s2)
    rw [SS]
    simp_rw [← card_sigma]
    refine card_le_card_of_injOn (fun t => ⟨(t.2.1.2, t.2.1.1), t.2.2⟩) ?_ ?_
    · rintro ⟨e, p, l⟩ ht
      obtain ⟨-, h3⟩ := mem_sigma.1 (mem_coe.1 ht)
      obtain ⟨h3, h4⟩ := mem_sigma.1 h3
      exact mem_coe.2 (mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_erase.1 h3).2).2.1⟩, h4⟩)
    · rintro ⟨e, p, l⟩ ht ⟨e', p', l'⟩ ht' he
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at he
      obtain ⟨⟨h5, h6⟩, h7⟩ := he
      obtain rfl : p = p' := Prod.ext h6 h5
      subst h7
      obtain ⟨h3, h4⟩ := mem_sigma.1 (mem_coe.1 ht)
      obtain ⟨h3', h4'⟩ := mem_sigma.1 (mem_coe.1 ht')
      have a1 := (mem_filter.1 h3).2
      have a2 := (mem_filter.1 h3').2
      obtain ⟨hne, a3⟩ := mem_erase.1 (mem_sigma.1 h4).1
      have a3 := (mem_filter.1 a3).2
      have a4 := (mem_filter.1 (mem_erase.1 (mem_sigma.1 h4').1).2).2
      have hne : x ≠ p.1 := fun e => hne (Prod.ext e.symm (h.p.pM.r a3.1 (e ▸ hxq)))
      have e1 : e.2 = e'.2 := (hI.uq a1.2.2 a3.2.1 a2.2.2 a4.2.1).resolve_left hne
      have : e = e' := Prod.ext (h.l.pM.r a1.1 (e1 ▸ a2.1)) e1
      subst this; rfl
  have a4 := sum_le_sum a2
  rw [← mul_sum] at a4
  have a5 := a4.trans a3
  set D := #(DD I' I (flip N) q x)
  have a6 := Nat.mul_le_mul_left (3 * (4 * d)) a1
  have hS := hp.hS
  have a7 : 144 * (d * d) * D ≤ (n + 1) * D + S := by
    calc _ = 3 * (4 * d) * (3 * (4 * d) * D) := by ring
      _ ≤ _ := a6.trans a5
  have a8 : (n + 1) * D ≤ d * d * D := Nat.mul_le_mul_right _ (by nlinarith)
  have a9 : (d * d) * (572 * D) ≤ (d * d) * k := by nlinarith
  exact Nat.le_of_mul_le_mul_left a9 (by positivity)

/-- transport a plane -/
lemma Pl.comap {P₂ L₂ : Type*} [Fintype P₂] [Fintype L₂] (h : Pl I n) (e : P₂ ≃ P) (f : L₂ ≃ L) :
    Pl (fun x m => I (e x) (f m)) n where
  jn := fun x y hxy => by
    obtain ⟨m, h1, h2⟩ := h.jn (e x) (e y) (fun hh => hxy (e.injective hh))
    exact ⟨f.symm m, by simpa using h1, by simpa using h2⟩
  mt := fun x y hxy => by
    obtain ⟨m, h1, h2⟩ := h.mt (f x) (f y) (fun hh => hxy (f.injective hh))
    exact ⟨e.symm m, by simpa using h1, by simpa using h2⟩
  uq := fun a b c d => (h.uq a b c d).imp (fun hh => e.injective hh) (fun hh => f.injective hh)
  on := fun m => by
    rw [← h.on (f m)]
    exact card_bij (fun x _ => e x) (fun x hx => by simpa using hx) (fun _ _ _ _ hh => e.injective hh)
      (fun y hy => ⟨e.symm y, by simpa using hy, by simp⟩)
  th := fun x => by
    rw [← h.th (e x)]
    exact card_bij (fun x _ => f x) (fun x hx => by simpa using hx) (fun _ _ _ _ hh => f.injective hh)
      (fun y hy => ⟨f.symm y, by simpa using hy, by simp⟩)
  cP := (Fintype.card_congr e).trans h.cP
  cL := (Fintype.card_congr f).trans h.cL
  two := h.two

lemma PM.equiv {α β : Type*} [Fintype α] [Fintype β] {M : α → β → Prop} (h : PM M) (h1 : UU M = ∅)
    (h2 : UU (_root_.flip M) = ∅) : ∃ e : α ≃ β, ∀ x, M x (e x) := by
  choose f hf using UU_empty h1
  choose g hg using UU_empty h2
  exact ⟨⟨f, g, fun x => h.l (hg (f x)) (hf x), fun q => h.r (hf (g q)) (hg q)⟩, hf⟩

variable {K : Type*} [Field K] [Fintype K] {pt : P' → Fin 3 → K} {ln : L' → Fin 3 → K}

/-- **A plane with a good partial matching to a plane over a field is isomorphic to it.** -/
theorem iso_of_inv {d k S : ℕ} (hI : Pl I n) (hI' : Pl I' s) (H : Coord I' pt ln)
    (hK : Fintype.card K = s) (hp : Par n s d k S) (h : Inv I I' M N (4 * d) S) :
    ∃ (e : P ≃ P') (f : L ≃ L'), ∀ x m, I x m ↔ I' (e x) (f m) := by
  obtain ⟨M', N', h, h1, h2, h3, h4⟩ := full hI hI' hp _ M N h le_rfl
  obtain ⟨e, he⟩ := h.p.pM.equiv h1 h2
  obtain ⟨f, hf⟩ := h.l.pM.equiv h3 h4
  have hns : n = s := by
    have := Fintype.card_congr e
    rw [hI.cP, hI'.cP] at this
    rcases lt_trichotomy n s with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  subst hns
  let J : P' → L' → Prop := fun q m' => I (e.symm q) (f.symm m')
  have hJ : Pl J n := hI.comap e.symm f.symm
  have hk1 := hp.k1
  have hk2 := hp.k2
  have hn1 := hp.n1
  have b1 : ∀ q, #(GG I' J q) ≤ k / 572 := by
    intro q
    have hh := small_change hI' hI hp.swap h.swap h2 h3 (x := q) (q := e.symm q)
      (show M' (e.symm q) q by simpa using he (e.symm q))
    have : #(GG I' J q) ≤ #(DD I I' N' (e.symm q) q) := by
      refine card_le_card_of_injOn f.symm (fun m' hm' => ?_) f.symm.injective.injOn
      obtain ⟨c1, c2⟩ := mem_GG.1 (mem_coe.1 hm')
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, c1, fun ⟨l, c3, c4⟩ => c2 ?_⟩)
      have : l = m' := h.l.pM.r c3 (by simpa using hf (f.symm m'))
      exact this ▸ c4
    have hh : 572 * #(DD I I' N' (e.symm q) q) ≤ k := hh
    omega
  have b2 : ∀ m', #(OO I' J m') ≤ k / 572 := by
    intro m'
    have hh := small_change hI.dual hI'.dual hp h.dual h3 h2 (x := f.symm m') (q := m')
      (by simpa using hf (f.symm m'))
    have : #(OO I' J m') ≤ #(DD (flip I') (flip I) (flip M') m' (f.symm m')) := by
      refine card_le_card fun q hq => ?_
      obtain ⟨c1, c2⟩ := mem_OO.1 hq
      refine mem_filter.2 ⟨mem_univ _, c1, fun ⟨l, c3, c4⟩ => c2 ?_⟩
      have : l = e.symm q := h.p.pM.l c3 (by simpa using he (e.symm q))
      subst this; exact c4
    omega
  have b3 := rigid (R := k / 572) hI' hJ H hK b1 b2 (by
    have c1 : 572 * (k / 572) ≤ k := Nat.mul_div_le _ _
    set r := k / 572
    have c2 : 572 * 572 * (r * r) ≤ k * k := by nlinarith
    have c3 : 400 * k ≤ k * k := Nat.mul_le_mul_right _ hk1
    nlinarith)
  refine ⟨e, f, fun x m => ?_⟩
  have b4 : ∀ q m', I' q m' → J q m' := by
    intro q m' hq
    by_contra hh
    exact notMem_empty q (b3 m' ▸ mem_OO.2 ⟨hq, hh⟩)
  have b5 : ∀ q m', J q m' → I' q m' := by
    intro q m' hq
    by_contra hh
    have h5 : #(OO J I' m') = 0 := by rw [← card_OO_swap hI' hJ, b3 m', card_empty]
    exact notMem_empty q (card_eq_zero.1 h5 ▸ mem_OO.2 ⟨hq, hh⟩)
  have h6 : J (e x) (f m) ↔ I x m := by simp [J]
  rw [← h6]
  exact ⟨b5 _ _, b4 _ _⟩

end

end DesarguesGap
