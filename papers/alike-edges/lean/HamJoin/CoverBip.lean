import HamJoin.Cover
import UniformPaths.BipJoin

/-! The path theorem for bipartite graphs with equal sides: `PathCoverBip 24`. -/
open Finset Classical
namespace HamJoin
open UniformPaths HamExp
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- colours alternate along a path -/
lemma alternate {c : V → Bool} (hc : ∀ x y, G.Adj x y → c x ≠ c y) {z : V} : ∀ (l : List V) (a : V),
    l.IsChain G.Adj → l.head? = some a → l.getLast? = some z →
    l.countP (fun v => c v = c z) = l.countP (fun v => c v ≠ c z) + if c a = c z then 1 else 0
  | [], _, _, h, _ => by simp at h
  | [x], a, _, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
    subst h1; subst h2; simp
  | x :: y :: l, a, h, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rw [List.isChain_cons_cons] at h
    have ih := alternate hc (y :: l) y h.2 rfl (by rwa [List.getLast?_cons_cons] at h2)
    rw [List.countP_cons, List.countP_cons (l := y :: l), ih]
    have hxy := hc x y h.1
    by_cases hx : c x = c z
    · have hy : c y ≠ c z := fun h => hxy (hx.trans h.symm)
      simp [hx, hy]
    · have hy : c y = c z := by
        revert hx hxy; cases c x <;> cases c y <;> cases c z <;> simp
      simp [hx, hy]; try omega

lemma alternate' {c : V → Bool} (hc : ∀ x y, G.Adj x y → c x ≠ c y) {a b : V} {l : List V}
    (h : IsP G a b l) (ha : c a = true) (hb : c b = false) :
    #{v ∈ l.toFinset | c v = true} = #{v ∈ l.toFinset | c v = false} := by
  have h1 := alternate hc l a h.chain h.head h.last
  rw [ha, hb] at h1
  have e : ∀ i, #{v ∈ l.toFinset | c v = i} = l.countP (fun v => c v = i) := by
    intro i
    have : ({v ∈ l.toFinset | c v = i} : Finset V) = (l.filter fun v => c v = i).toFinset := by
      ext v; simp
    rw [this, List.toFinset_card_of_nodup (h.nodup.filter _), List.countP_eq_length_filter]
  rw [e, e, h1]
  simp

lemma err {S : Finset V} {f r : V → ℝ} {q A B ν : ℝ} (hq : 0 ≤ q) (hA : ∑ x ∈ S, f x ^ 2 ≤ A)
    (hB : #S * ν ^ 2 ≤ B) (hr : ∀ x ∈ S, |r x| ≤ q) : |ν * ∑ x ∈ S, f x * r x| ≤ q * (√A * √B) := by
  have A0 : 0 ≤ A := le_trans (sum_nonneg fun _ _ => sq_nonneg _) hA
  have B0 : 0 ≤ B := le_trans (by positivity) hB
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt A0, Real.sq_sqrt B0]
  have h1 := sum_mul_sq_le_sq_mul_sq S f r
  have h2 : ∑ x ∈ S, r x ^ 2 ≤ #S * q ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hr x hx) 2
  calc ν ^ 2 * (∑ x ∈ S, f x * r x) ^ 2 ≤ ν ^ 2 * (A * (#S * q ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (sq_nonneg _)
        exact mul_le_mul hA h2 (sum_nonneg fun _ _ => sq_nonneg _) A0
    _ = q ^ 2 * A * (#S * ν ^ 2) := by ring
    _ ≤ q ^ 2 * A * B := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring

/-- the two sides -/
def sd (c : V → Bool) (i : Bool) : Finset V := {x | c x = i}

lemma m_sd {c : V → Bool} {i : Bool} {x : V} : x ∈ sd c i ↔ c x = i := by simp [sd]

lemma dg_sd {c : V → Bool} (hc : ∀ x y, G.Adj x y → c x ≠ c y) {i : Bool} {x : V} (hx : x ∈ sd c i) :
    dg G x (sd c !i) = G.degree x := by
  rw [← G.card_neighborFinset_eq_degree]
  unfold dg; congr 1; ext y
  rw [mem_filter, m_sd, G.mem_neighborFinset]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 := hc x y h; rw [m_sd.1 hx] at h1
  cases i <;> cases hy : c y <;> simp_all

/-- the bound for functions with sum zero on each side -/
lemma bip_zero {c : V → Bool} (hc : ∀ x y, G.Adj x y → c x ≠ c y) [Nonempty V] {γ : ℝ}
    (hdeg : ∀ x, G.degree x ≤ d) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hE : Expands G d γ) {f g : V → ℝ}
    (hf : ∑ x ∈ sd c true, f x = 0) (hg : ∑ x ∈ sd c false, g x = 0) :
    |∑ x ∈ sd c true, ∑ y ∈ sd c false, f x * ad G x y * g y| ≤
      (1 - γ ^ 2 / 2) * d * (√(∑ x ∈ sd c true, f x ^ 2) * √(∑ x ∈ sd c false, g x ^ 2)) := by
  have K0 : 0 ≤ (1 - γ ^ 2 / 2) * d := mul_nonneg (by nlinarith) (by positivity)
  have dis : Disjoint (sd c true) (sd c false) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (m_sd.1 h1).symm.trans (m_sd.1 h2); simp at this
  have hU : ∀ k : V → ℝ, ∑ x, k x = ∑ x ∈ sd c true, k x + ∑ x ∈ sd c false, k x := by
    intro k; rw [← sum_union dis]; congr 1; ext v
    simp only [mem_univ, mem_union, m_sd, true_iff]; cases c v <;> simp
  have one : ∀ s : ℝ, 2 * s * ∑ x ∈ sd c true, ∑ y ∈ sd c false, f x * ad G x y * g y ≤
      (1 - γ ^ 2 / 2) * d * (s ^ 2 * ∑ x ∈ sd c true, f x ^ 2 + ∑ x ∈ sd c false, g x ^ 2) := by
    intro s
    let F : V → ℝ := fun x => if c x = true then s * f x else g x
    have FT : ∀ x ∈ sd c true, F x = s * f x := fun x hx => by simp [F, m_sd.1 hx]
    have FF : ∀ x ∈ sd c false, F x = g x := fun x hx => by simp [F, m_sd.1 hx]
    have h1 := upper_gap (G := G) hdeg hγ hE (f := F) (by
      rw [hU, sum_congr rfl FT, sum_congr rfl FF, ← mul_sum, hf, hg]; simp)
    have e1 : ∑ x, F x ^ 2 = s ^ 2 * ∑ x ∈ sd c true, f x ^ 2 + ∑ x ∈ sd c false, g x ^ 2 := by
      rw [hU, mul_sum]
      congr 1
      · exact sum_congr rfl fun x hx => by rw [FT x hx]; ring
      · exact sum_congr rfl fun x hx => by rw [FF x hx]
    have e0 : ∀ i, ∑ x ∈ sd c i, ∑ y ∈ sd c i, (if G.Adj x y then F x * F y else 0) = 0 := fun i =>
      sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right
        fun h => hc x y h ((m_sd.1 hx).trans (m_sd.1 hy).symm)
    have e2 : ∑ x ∈ sd c true, ∑ y ∈ sd c false, (if G.Adj x y then F x * F y else 0) =
        s * ∑ x ∈ sd c true, ∑ y ∈ sd c false, f x * ad G x y * g y := by
      simp only [mul_sum]
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      rw [FT x hx, FF y hy]; unfold ad; split_ifs <;> ring
    have e3 : ∑ x ∈ sd c false, ∑ y ∈ sd c true, (if G.Adj x y then F x * F y else 0) =
        s * ∑ x ∈ sd c true, ∑ y ∈ sd c false, f x * ad G x y * g y := by
      rw [← e2, sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [G.adj_comm y x, mul_comm]
    have e4 : quad G F = 2 * s * ∑ x ∈ sd c true, ∑ y ∈ sd c false, f x * ad G x y * g y := by
      unfold quad
      rw [hU]; simp only [hU fun y => (if G.Adj _ y then F _ * F y else 0), sum_add_distrib]
      rw [e0, e0, e2, e3]; ring
    rw [e1, e4] at h1; exact h1
  refine abs_le_of_quad (by positivity) (by positivity) K0 fun s => ?_
  rw [abs_le]
  have h1 := one s; have h2 := one (-s)
  rw [neg_sq] at h2
  constructor <;> linarith

/-- the bound for all functions -/
lemma bip_bil {c : V → Bool} (hc : ∀ x y, G.Adj x y → c x ≠ c y) [Nonempty V] {γ q β : ℝ}
    (hdeg : ∀ x, G.degree x ≤ d ∧ (d:ℝ) ≤ G.degree x + q) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hE : Expands G d γ)
    {M : ℝ} (hM : 0 < M) (cT : (#(sd c true) : ℝ) = M) (cF : (#(sd c false) : ℝ) = M) (hβ : β * M = d)
    (f g : V → ℝ) :
    |∑ x ∈ sd c true, ∑ y ∈ sd c false, f x * (ad G x y - β) * g y| ≤
      ((1 - γ ^ 2 / 2) * d + 2 * q) * (√(∑ x ∈ sd c true, f x ^ 2) * √(∑ x ∈ sd c false, g x ^ 2)) := by
  set S := sd c true with hS
  set T := sd c false with hT
  set μ := (∑ x ∈ S, f x) / M with hμ
  set ν := (∑ x ∈ T, g x) / M with hν
  have q0 : 0 ≤ q := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have h1 : ((G.degree v : ℕ) : ℝ) ≤ d := by exact_mod_cast (hdeg v).1
    linarith [(hdeg v).2]
  have K0 : 0 ≤ (1 - γ ^ 2 / 2) * d := mul_nonneg (by nlinarith) (by positivity)
  have zf : ∑ x ∈ S, (f x - μ) = 0 := mean_zero _ hM cT f
  have zg : ∑ x ∈ T, (g x - ν) = 0 := mean_zero _ hM cF g
  have sf : ∑ x ∈ S, (f x - μ) ^ 2 ≤ ∑ x ∈ S, f x ^ 2 := mean_sq _ hM cT f
  have sg : ∑ x ∈ T, (g x - ν) ^ 2 ≤ ∑ x ∈ T, g x ^ 2 := mean_sq _ hM cF g
  have mean2 : ∀ (S : Finset V) (f : V → ℝ), (#S : ℝ) = M → #S * ((∑ x ∈ S, f x) / M) ^ 2 ≤ ∑ x ∈ S, f x ^ 2 := by
    intro S f hS
    have h1 := sq_sum_le_card_mul_sum_sq (s := S) (f := f)
    rw [hS] at h1 ⊢
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have rT : ∀ x ∈ S, ∑ y ∈ T, (ad G x y - β) = G.degree x - d := fun x hx => by
    rw [sum_sub_distrib, sum_ad, sum_const, nsmul_eq_mul, cF, mul_comm M, hβ]
    have : dg G x T = G.degree x := dg_sd hc (i := true) hx
    rw [this]
  have rS : ∀ y ∈ T, ∑ x ∈ S, (ad G x y - β) = G.degree y - d := fun y hy => by
    rw [sum_sub_distrib, sum_congr rfl fun x _ => ad_comm x y, sum_ad, sum_const, nsmul_eq_mul, cT,
      mul_comm M, hβ]
    have : dg G y S = G.degree y := dg_sd hc (i := false) hy
    rw [this]
  have hr : ∀ x, |((G.degree x : ℕ) : ℝ) - d| ≤ q := fun x => by
    have h1 : ((G.degree x : ℕ) : ℝ) ≤ d := by exact_mod_cast (hdeg x).1
    rw [abs_le]; constructor <;> linarith [(hdeg x).2]
  have split : ∑ x ∈ S, ∑ y ∈ T, f x * (ad G x y - β) * g y =
      ∑ x ∈ S, ∑ y ∈ T, (f x - μ) * ad G x y * (g y - ν) +
      ν * ∑ x ∈ S, (f x - μ) * (G.degree x - d) + μ * ∑ y ∈ T, g y * (G.degree y - d) := by
    have a1 : ν * ∑ x ∈ S, (f x - μ) * (G.degree x - d) =
        ∑ x ∈ S, ∑ y ∈ T, (f x - μ) * (ad G x y - β) * ν := by
      rw [mul_sum]; refine sum_congr rfl fun x hx => ?_
      rw [← rT x hx, mul_sum, mul_sum]; exact sum_congr rfl fun y _ => by ring
    have a2 : μ * ∑ y ∈ T, g y * (G.degree y - d) = ∑ x ∈ S, ∑ y ∈ T, μ * (ad G x y - β) * g y := by
      rw [sum_comm, mul_sum]; refine sum_congr rfl fun y hy => ?_
      rw [← rS y hy, mul_sum, mul_sum]; exact sum_congr rfl fun x _ => by ring
    have a3 : ∑ x ∈ S, ∑ y ∈ T, (f x - μ) * ad G x y * (g y - ν) =
        ∑ x ∈ S, ∑ y ∈ T, (f x - μ) * (ad G x y - β) * (g y - ν) := by
      have : ∑ x ∈ S, ∑ y ∈ T, (f x - μ) * β * (g y - ν) = 0 := by
        refine sum_eq_zero fun x _ => ?_
        rw [← mul_sum, zg, mul_zero]
      rw [← sub_eq_zero, ← this, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
    rw [a1, a2, a3, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  have b1 : |∑ x ∈ S, ∑ y ∈ T, (f x - μ) * ad G x y * (g y - ν)| ≤
      (1 - γ ^ 2 / 2) * d * (√(∑ x ∈ S, f x ^ 2) * √(∑ x ∈ T, g x ^ 2)) := by
    refine (bip_zero hc (fun x => (hdeg x).1) hγ hγ1 hE zf zg).trans (mul_le_mul_of_nonneg_left ?_ K0)
    exact mul_le_mul (Real.sqrt_le_sqrt sf) (Real.sqrt_le_sqrt sg) (by positivity) (by positivity)
  have b2 := err (S := S) (f := fun x => f x - μ) (r := fun x => G.degree x - d) (ν := ν) (B := ∑ x ∈ T, g x ^ 2) q0 sf
    (by rw [cT, ← cF]; exact mean2 T g cF) fun x _ => hr x
  have b3 := err (S := T) (f := g) (r := fun x => G.degree x - d) (ν := μ) (B := ∑ x ∈ S, f x ^ 2) q0 le_rfl
    (by rw [cF, ← cT]; exact mean2 S f cT) fun x _ => hr x
  rw [mul_comm (√(∑ x ∈ T, g x ^ 2))] at b3
  rw [split]
  refine (abs_add_three _ _ _).trans ?_
  linarith

theorem coverBip_core {γ : ℝ} {ι : Type} [Fintype ι] [Nonempty ι] {s e : ι → V} {c : V → Bool}
    (hc : ∀ x y, G.Adj x y → c x ≠ c y) (hcc : #(sd c true) = #(sd c false))
    (hdeg : ∀ x, G.degree x ≤ d ∧ d ≤ G.degree x + Fintype.card ι) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hE : Expands G d γ) (hs : Function.Injective s) (he : Function.Injective e)
    (hsc : ∀ i, c (s i) = true) (hec : ∀ i, c (e i) = false)
    (h : CC * (Fintype.card ι * Real.log (Fintype.card V) / γ) ^ 24 ≤ d) :
    ∃ P : ι → List V, Covers G s e P := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have : Nonempty V := ⟨s i0⟩
  have hse : ∀ i j, s i ≠ e j := fun i j hh => by
    have := hsc i; rw [hh, hec j] at this; simp at this
  have hN : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.2 ⟨_, _, hse i0 i0⟩
  have hq : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i0⟩
  obtain ⟨n, p, D, hn, hp1, hp, hD, hbig, hp2, hsz⟩ := sizes hN hq hγ hγ1 h
  set δ := γ ^ 2 / 18 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδγ : δ ≤ γ := by rw [hδ]; nlinarith
  have hδ1 : δ < 1 := by rw [hδ]; nlinarith
  have hd00 : (0:ℝ) ≤ d := by positivity
  set w := Fintype.card ι * (2 * n + 5) with hw
  have hqw : Fintype.card ι ≤ w := by rw [hw]; nlinarith
  have hw1 : 5 ≤ w := by rw [hw]; nlinarith
  have hw1r : (5:ℝ) ≤ w := by exact_mod_cast hw1
  have hqwr : (Fintype.card ι : ℝ) ≤ w := by exact_mod_cast hqw
  have hdd : 10 ^ 7 * (w:ℝ) ≤ d := hsz.trans (by nlinarith)
  have hddn : 10 ^ 7 * w ≤ d := by exact_mod_cast hdd
  have hd0 : 0 < d := by omega
  have dgU : ∀ x, dg G x univ = G.degree x := fun x => by
    rw [← G.card_neighborFinset_eq_degree]
    unfold dg; congr 1; ext y; simp
  obtain ⟨P, h1, h2, h3, h4⟩ := short_paths (G := G) (s := s) (e := e) (n := n) hd0 hγ hγ1
    (fun v => by rw [dgU]; have := hdeg v; omega) hE hs he hse
    (by have : δ * d ≤ γ * d := mul_le_mul_of_nonneg_right hδγ hd00
        linarith) hn (univ.erase i0)
  have mI : ∀ i, i ∈ univ.erase i0 ↔ i ≠ i0 := by simp
  simp only [mI] at h1 h2 h3 h4
  let R : Finset V := (univ.erase i0).biUnion fun i => (P i).toFinset
  have mR : ∀ v, v ∈ R ↔ ∃ i, i ≠ i0 ∧ v ∈ P i := by simp [R]
  have hRc : #R ≤ w :=
    ((card_biUnion_le_card_mul _ _ _ fun j hj => (List.toFinset_card_le _).trans (h1 j ((mI j).1 hj)).2).trans
      (Nat.mul_le_mul_right _ (card_le_univ _))).trans (Nat.mul_le_mul_left _ (by omega))
  have hRcr : (#R : ℝ) ≤ w := by exact_mod_cast hRc
  have sR : s i0 ∉ R := fun hh => by obtain ⟨i, hi, hv⟩ := (mR _).1 hh; exact hi (h3 i hi _ hv)
  have eR : e i0 ∉ R := fun hh => by obtain ⟨i, hi, hv⟩ := (mR _).1 hh; exact hi (h4 i hi _ hv)
  have hRb : #{v ∈ R | c v = true} = #{v ∈ R | c v = false} := by
    have k : ∀ b, #{v ∈ R | c v = b} = ∑ i ∈ univ.erase i0, #{v ∈ (P i).toFinset | c v = b} := by
      intro b
      change #(((univ.erase i0).biUnion fun i => (P i).toFinset).filter fun v => c v = b) = _
      rw [filter_biUnion, card_biUnion]
      intro i hi j hj hij
      refine Finset.disjoint_left.2 ?_; intro v hv hv'
      exact hij (h2 i ((mI i).1 hi) j ((mI j).1 hj) v (List.mem_toFinset.1 (mem_filter.1 hv).1)
        (List.mem_toFinset.1 (mem_filter.1 hv').1))
    rw [k, k]
    exact sum_congr rfl fun i hi => alternate' hc (h1 i ((mI i).1 hi)).1 (hsc i) (hec i)
  have cX : ∀ b, #(sd c b \ R) = #(sd c b) - #{v ∈ R | c v = b} := by
    intro b
    have : sd c b \ R = sd c b \ {v ∈ R | c v = b} := by
      ext v; simp only [mem_sdiff, m_sd, mem_filter]; tauto
    rw [this, card_sdiff_of_subset]
    intro v hv; exact m_sd.2 (mem_filter.1 hv).2
  have hx0 : s i0 ∈ sd c true \ R := mem_sdiff.2 ⟨m_sd.2 (hsc _), sR⟩
  have hy0 : e i0 ∈ sd c false \ R := mem_sdiff.2 ⟨m_sd.2 (hec _), eR⟩
  obtain ⟨m, hm⟩ : ∃ m, #(sd c true \ R) = m + 1 := ⟨#(sd c true \ R) - 1, by
    have := card_pos.2 ⟨_, hx0⟩; omega⟩
  have hm' : #(sd c false \ R) = m + 1 := by rw [← hm, cX, cX, hcc, hRb]
  -- sizes
  set M := #(sd c true) with hM
  have hMm : M ≤ m + 1 + w := by
    have k1 := cX true; rw [hm] at k1
    have k2 : #{v ∈ R | c v = true} ≤ #R := card_filter_le _ _
    omega
  have hmM : m + 1 ≤ M := by rw [← hm]; exact card_le_card sdiff_subset
  have hdM : d ≤ 2 * M := by
    have k1 : dg G (s i0) (sd c !true) ≤ #(sd c false) := card_filter_le _ _
    rw [dg_sd hc (i := true) (m_sd.2 (hsc i0)), ← hcc] at k1
    have := (hdeg (s i0)).2
    omega
  have hMmr : (M:ℝ) ≤ m + 1 + w := by exact_mod_cast hMm
  have hmMr : (m:ℝ) + 1 ≤ M := by exact_mod_cast hmM
  have hdMr : (d:ℝ) ≤ 2 * M := by exact_mod_cast hdM
  have hd0r : (0:ℝ) < d := by exact_mod_cast hd0
  have hM0 : (0:ℝ) < M := by linarith
  set β : ℝ := d / M with hβ
  have hβM : β * M = d := by rw [hβ]; field_simp
  have hβ0 : 0 < β := div_pos hd0r hM0
  have hβ2 : β ≤ 2 := by rw [hβ, div_le_iff₀ hM0]; exact hdMr
  have u1 : β * m ≤ d := by rw [← hβM]; exact mul_le_mul_of_nonneg_left (by linarith) hβ0.le
  have u2 : d - 2 * (w + 1) ≤ β * m := by
    have k1 : β * M ≤ β * (m + 1 + w) := mul_le_mul_of_nonneg_left hMmr hβ0.le
    have k2 : β * (w + 1) ≤ 2 * (w + 1) := mul_le_mul_of_nonneg_right hβ2 (by positivity)
    rw [hβM] at k1; linarith
  have degs : ∀ b, ∀ x ∈ sd c b \ R, β * m * (1 - δ / 2 / 1024) + 1 ≤ dg G x (sd c (!b) \ R) ∧
      dg G x (sd c (!b) \ R) ≤ β * m * (1 + δ / 2 / 1024) := by
    intro b x hx
    have k1 := dg_sd hc (mem_sdiff.1 hx).1
    have k2 := dg_mono G (x := x) (sdiff_subset : sd c (!b) \ R ⊆ sd c !b)
    have k3 := dg_union_le G x (sd c (!b) \ R) R
    have k4 := dg_mono G (x := x) (show sd c (!b) ⊆ sd c (!b) \ R ∪ R by
      intro v hv; simp only [mem_union, mem_sdiff]; tauto)
    have k5 : dg G x R ≤ #R := card_filter_le _ _
    have k6 := hdeg x
    have k7 : d ≤ dg G x (sd c (!b) \ R) + 2 * w := by omega
    have k8 : dg G x (sd c (!b) \ R) ≤ d := by omega
    have k7' : (d:ℝ) ≤ dg G x (sd c (!b) \ R) + 2 * w := by exact_mod_cast k7
    have k8' : (dg G x (sd c (!b) \ R) : ℝ) ≤ d := by exact_mod_cast k8
    constructor
    · have : β * m * (1 - δ / 2 / 1024) ≤ d * (1 - δ / 2 / 1024) :=
        mul_le_mul_of_nonneg_right u1 (by linarith)
      linarith
    · have : (d - 2 * (w + 1)) * (1 + δ / 2 / 1024) ≤ β * m * (1 + δ / 2 / 1024) :=
        mul_le_mul_of_nonneg_right u2 (by linarith)
      have : 2 * ((w:ℝ) + 1) * (1 + δ / 2 / 1024) ≤ 2 * (w + 1) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
  obtain ⟨l, l1, l2, l3, l4, l5⟩ := ham_path (G := G) (X := sd c true \ R) (Y := sd c false \ R)
    (β := β) (γ := δ / 2) hm hm' (by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (m_sd.1 (mem_sdiff.1 h1).1).symm.trans (m_sd.1 (mem_sdiff.1 h2).1); simp at this)
    hβ0 (by linarith) (by linarith) (fun f g => by
      have k := bip_bil (G := G) hc (q := Fintype.card ι) (β := β) (M := M)
        (fun x => ⟨(hdeg x).1, by exact_mod_cast (hdeg x).2⟩) hγ.le hγ1 hE hM0 rfl (by rw [← hcc]) hβM
        (fun x => if x ∈ R then 0 else f x) (fun x => if x ∈ R then 0 else g x)
      have z : ∀ (S : Finset V) (F F' : V → ℝ), (∀ x, x ∈ R → F x = 0) → (∀ x, x ∉ R → F x = F' x) →
          ∑ x ∈ S, F x = ∑ x ∈ S \ R, F' x := by
        intro S F F' a1 a2
        rw [← sum_subset (sdiff_subset : S \ R ⊆ S) fun x hx hx' => a1 x (by
          by_contra hh; exact hx' (mem_sdiff.2 ⟨hx, hh⟩))]
        exact sum_congr rfl fun x hx => a2 x (mem_sdiff.1 hx).2
      rw [z (sd c true) (fun x => (if x ∈ R then 0 else f x) ^ 2) (fun x => f x ^ 2)
          (fun x hx => by simp [hx]) (fun x hx => by simp [hx]),
        z (sd c false) (fun x => (if x ∈ R then 0 else g x) ^ 2) (fun x => g x ^ 2)
          (fun x hx => by simp [hx]) (fun x hx => by simp [hx]),
        z (sd c true) (fun x => ∑ y ∈ sd c false, (if x ∈ R then 0 else f x) * (ad G x y - β) *
            (if y ∈ R then 0 else g y)) (fun x => ∑ y ∈ sd c false \ R, f x * (ad G x y - β) * g y)
          (fun x hx => by simp [hx])
          (fun x hx => z _ _ _ (fun y hy => by simp [hy]) (fun y hy => by simp [hx, hy]))] at k
      refine k.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have k2 : (1 - δ / 2) * (d - 2 * (w + 1)) ≤ (1 - δ / 2) * (β * m) :=
        mul_le_mul_of_nonneg_left u2 (by linarith)
      have k3 : 0 ≤ δ / 2 * (2 * ((w:ℝ) + 1)) := by positivity
      have k4 : γ ^ 2 / 2 * d = 9 * (δ * d) := by rw [hδ]; ring
      linarith)
    (degs true) (degs false) hp hD (hbig.trans (by linarith)) hx0 hy0
  refine finish (i0 := i0) (L := l) (fun i hi => (h1 i hi).1) h2 ⟨l1, l2, l3, l4⟩ fun v => ?_
  have e1 : (∀ i, i ≠ i0 → v ∉ P i) ↔ v ∉ R := by rw [mR]; push Not; rfl
  rw [e1, l5, mem_sdiff, mem_sdiff, m_sd, m_sd]
  cases c v <;> simp

/-- **The path theorem, two equal sides.** -/
theorem pathCoverBip : PathCoverBip 24 := by
  refine ⟨CC, CC_pos, ?_⟩
  intro W _ H _ d γ ι _ _ s e c hc hcc hdeg hγ hγ1 hE hs he hsc hec h
  refine coverBip_core hc ?_ (fun v => by convert hdeg v) hγ hγ1 hE hs he hsc hec h
  unfold sd; convert hcc

end HamJoin
