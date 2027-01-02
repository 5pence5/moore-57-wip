import HamJoin.Short
import HamJoin.HamPath
import HamJoin.HalfSplit

/-! The path theorem for general graphs: `PathCover 24`. -/
open Finset Classical
namespace HamJoin
open UniformPaths HamExp
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- the constant -/
noncomputable def CC : ℝ := 10 ^ 47 * 18 ^ 12 * 2 ^ 24

lemma CC_pos : 0 < CC := by unfold CC; positivity

lemma exp_half {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp (t / 2) ≤ 1 + t := by
  have h2 := Real.one_sub_le_exp_neg (t / 2)
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (t / 2)
  have h5 : Real.exp (t / 2) * (1 - t / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 h4.le).trans h3.le
  have h6 : 1 ≤ (1 + t) * (1 - t / 2) := by nlinarith
  have h7 : 0 < 1 - t / 2 := by linarith
  exact le_of_mul_le_mul_right (h5.trans h6) h7

/-- all the sizes -/
lemma sizes {N q d : ℕ} {θ : ℝ} (hN : 2 ≤ N) (hq : 1 ≤ q) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (h : CC * (q * Real.log N / θ) ^ 24 ≤ d) :
    ∃ n p D : ℕ, (N : ℝ) < 2 * (1 + θ / 6) ^ n ∧ 1 ≤ p ∧ 8 * (N + 1) ^ 2 < 4 ^ p ∧
      1 / (θ ^ 2 / 18 / 2) ≤ D ∧ 2 * 10 ^ 34 * (p:ℝ) ^ 8 * (D:ℝ) ^ 12 ≤ d / 4 ∧
      10 ^ 30 * (p:ℝ) ^ 2 ≤ (θ ^ 2 / 18) ^ 4 * d ∧
      10 ^ 7 * ((q * (2 * n + 5) : ℕ) : ℝ) ≤ θ ^ 2 / 18 * d := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  set L := Real.log N with hL
  have hL1 : 1 ≤ 2 * L := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hN2
    linarith
  have hL0 : 0 < L := by linarith
  have hi : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ0]; linarith
  set u := 1 / θ with hu
  have hu0 : 0 < u := by positivity
  set T := q * L / θ with hT
  have eT : T = q * L * u := by rw [hT, hu]; ring
  have hLu : 0 < L * u := by positivity
  have t1 : L * u ≤ T := by rw [eT, mul_assoc]; exact le_mul_of_one_le_left hLu.le hqr
  have t2 : u ≤ 2 * T := by nlinarith
  have t4 : 1 ≤ 2 * T := hi.trans t2
  have t3 : (q:ℝ) ≤ 2 * T := by
    have : (q:ℝ) * 1 ≤ q * (2 * L * u) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    rw [eT]; linarith
  have hT0 : 0 < T := by linarith
  have hδ0 : 0 < θ ^ 2 / 18 := by positivity
  have hδ1 : θ ^ 2 / 18 < 1 := by nlinarith
  obtain ⟨p, D, hp1, hp, hD, hbig, hp2⟩ := nums (n := N + 1) (d := d) (by omega) hδ0 hδ1 (by
    refine le_trans ?_ h
    have l1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * L := by
      have : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N:ℝ) ^ 2) :=
        Real.log_le_log (by positivity) (by push_cast; nlinarith)
      rwa [Real.log_pow] at this
    have l0 : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have e1 : 1 / (θ ^ 2 / 18) = 18 * u ^ 2 := by rw [hu]; field_simp
    have l2 : Real.log ((N + 1 : ℕ) : ℝ) ^ 8 ≤ 2 ^ 24 * L ^ 24 := by
      calc _ ≤ (2 * L) ^ 8 := pow_le_pow_left₀ l0 l1 8
        _ ≤ (2 * L) ^ 24 := pow_le_pow_right₀ hL1 (by norm_num)
        _ = _ := by ring
    rw [e1]
    calc 10 ^ 47 * (18 * u ^ 2) ^ 12 * Real.log ((N + 1 : ℕ) : ℝ) ^ 8
        ≤ 10 ^ 47 * (18 * u ^ 2) ^ 12 * (2 ^ 24 * L ^ 24) := by gcongr
      _ = CC * (L * u) ^ 24 := by unfold CC; ring
      _ ≤ CC * T ^ 24 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLu.le t1 24) CC_pos.le)
  refine ⟨⌈12 * L * u⌉₊, p, D, ?_, hp1, hp, hD, hbig, hp2, ?_⟩
  · have h1 : (N:ℝ) ≤ (1 + θ / 6) ^ ⌈12 * L * u⌉₊ := by
      calc (N:ℝ) = Real.exp L := (Real.exp_log hN0).symm
        _ ≤ Real.exp (⌈12 * L * u⌉₊ * (θ / 6 / 2)) := by
            refine Real.exp_le_exp.2 ?_
            have h1 := Nat.le_ceil (12 * L * u)
            have h2 : 12 * L * u * (θ / 6 / 2) = L := by rw [hu]; field_simp; norm_num
            have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ θ / 6 / 2)
            linarith
        _ = Real.exp (θ / 6 / 2) ^ ⌈12 * L * u⌉₊ := by rw [Real.exp_natCast_mul]
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (exp_half (by positivity) (by linarith)) _
    linarith
  · have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 12 * L * u)).le
    have h2 : ((q * (2 * ⌈12 * L * u⌉₊ + 5) : ℕ) : ℝ) ≤ 38 * T := by
      push_cast
      calc (q:ℝ) * (2 * ⌈12 * L * u⌉₊ + 5) ≤ q * (2 * (12 * L * u + 1) + 5) := by gcongr
        _ = 24 * T + 7 * q := by rw [eT]; ring
        _ ≤ _ := by linarith
    have h3 : T ^ 3 * 1 ≤ T ^ 3 * (2 * T) ^ 21 := by
      gcongr; exact one_le_pow₀ t4
    have h4 : 10 ^ 7 * (38 * T) * (18 * (2 * T) ^ 2) ≤ CC * T ^ 24 := by
      calc _ = 10 ^ 7 * 38 * 18 * 4 * (T ^ 3 * 1) := by ring
        _ ≤ 10 ^ 7 * 38 * 18 * 4 * (T ^ 3 * (2 * T) ^ 21) := by gcongr
        _ = (10 ^ 7 * 38 * 18 * 4 * 2 ^ 21) * T ^ 24 := by ring
        _ ≤ _ := by gcongr; unfold CC; norm_num
    have h5 : 10 ^ 7 * (38 * T) * (18 * u ^ 2) ≤ d := by
      refine le_trans ?_ (h4.trans h); gcongr
    have h6 := mul_le_mul_of_nonneg_left h5 hδ0.le
    have h7 : θ ^ 2 / 18 * (10 ^ 7 * (38 * T) * (18 * u ^ 2)) = 10 ^ 7 * (38 * T) := by
      rw [hu]; field_simp
    rw [h7] at h6
    linarith

/-- the last path completes the family -/
lemma finish {ι : Type} {s e : ι → V} {P : ι → List V} {i0 : ι} {L : List V}
    (h1 : ∀ i, i ≠ i0 → IsP G (s i) (e i) (P i))
    (h2 : ∀ i, i ≠ i0 → ∀ j, j ≠ i0 → ∀ v, v ∈ P i → v ∈ P j → i = j)
    (hL : IsP G (s i0) (e i0) L) (hL2 : ∀ v, v ∈ L ↔ ∀ i, i ≠ i0 → v ∉ P i) :
    ∃ P : ι → List V, Covers G s e P := by
  have a0 : Function.update P i0 L i0 = L := Function.update_self _ _ _
  have a1 : ∀ i, i ≠ i0 → Function.update P i0 L i = P i := fun i hi => Function.update_of_ne hi _ _
  have hP : ∀ i, IsP G (s i) (e i) (Function.update P i0 L i) := by
    intro i
    by_cases hi : i = i0
    · subst hi; rw [a0]; exact hL
    · rw [a1 i hi]; exact h1 i hi
  refine ⟨Function.update P i0 L, fun i => (hP i).chain, fun i => (hP i).head, fun i => (hP i).last,
    fun i => (hP i).nodup, fun i j v => ?_, fun v => ?_⟩
  · by_cases hi : i = i0 <;> by_cases hj : j = i0
    · intros; rw [hi, hj]
    · rw [hi, a0, a1 j hj]; exact fun h h' => absurd h' ((hL2 v).1 h j hj)
    · rw [hj, a0, a1 i hi]; exact fun h h' => absurd h ((hL2 v).1 h' i hi)
    · rw [a1 i hi, a1 j hj]; exact h2 i hi j hj v
  · by_cases h : ∃ i, i ≠ i0 ∧ v ∈ P i
    · obtain ⟨i, hi, hv⟩ := h; exact ⟨i, by rw [a1 i hi]; exact hv⟩
    · push Not at h; exact ⟨i0, by rw [a0]; exact (hL2 v).2 h⟩

lemma dg_pos {x : V} {S : Finset V} (h : (0:ℝ) < dg G x S) : ∃ y ∈ S, G.Adj x y := by
  obtain ⟨y, hy⟩ := card_pos.1 (by exact_mod_cast h : 0 < dg G x S)
  exact ⟨y, (mem_filter.1 hy).1, (mem_filter.1 hy).2⟩

theorem cover_core {γ ε : ℝ} {ι : Type} [Fintype ι] [Nonempty ι] {s e : ι → V}
    (hG : ∀ v, G.degree v = d) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hE : Expands G d γ) (hB : FarFromBipartite G d ε) (hs : Function.Injective s)
    (he : Function.Injective e) (hse : ∀ i j, s i ≠ e j)
    (h : CC * (Fintype.card ι * Real.log (Fintype.card V) / (γ * ε)) ^ 24 ≤ d) :
    ∃ P : ι → List V, Covers G s e P := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have : Nonempty V := ⟨s i0⟩
  have hN : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.2 ⟨_, _, hse i0 i0⟩
  have hq : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i0⟩
  have hθ0 : 0 < γ * ε := by positivity
  have hθγ : γ * ε ≤ γ := by nlinarith
  obtain ⟨n, p, D, hn, hp1, hp, hD, hbig, hp2, hsz⟩ := sizes hN hq hθ0 (hθγ.trans hγ1) h
  set δ := (γ * ε) ^ 2 / 18 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδγ : δ ≤ γ := by rw [hδ]; nlinarith
  have hδ1 : δ < 1 := by rw [hδ]; nlinarith
  have hd00 : (0:ℝ) ≤ d := by positivity
  set w := Fintype.card ι * (2 * n + 5) with hw
  have hw1 : 5 ≤ w := by rw [hw]; nlinarith
  have hw1r : (5:ℝ) ≤ w := by exact_mod_cast hw1
  have hdd : 10 ^ 7 * (w:ℝ) ≤ d := hsz.trans (by nlinarith)
  have hd0 : 0 < d := by
    have : (0:ℝ) < d := by linarith
    exact_mod_cast this
  have dgU : ∀ x, dg G x univ = d := fun x => by
    rw [← hG x, ← G.card_neighborFinset_eq_degree]
    unfold dg; congr 1; ext y; simp
  obtain ⟨P, h1, h2, h3, h4⟩ := short_paths (G := G) (s := s) (e := e) (n := n) hd0 hγ hγ1
    (fun v => by rw [dgU]; omega) hE hs he hse
    (by have : δ * d ≤ γ * d := mul_le_mul_of_nonneg_right hδγ hd00
        linarith)
    (hn.trans_le (by gcongr)) (univ.erase i0)
  have mI : ∀ i, i ∈ univ.erase i0 ↔ i ≠ i0 := by simp
  simp only [mI] at h1 h2 h3 h4
  let R : Finset V := (univ.erase i0).biUnion fun i => (P i).toFinset
  have mR : ∀ v, v ∈ R ↔ ∃ i, i ≠ i0 ∧ v ∈ P i := by simp [R]
  have hRc : #R ≤ Fintype.card ι * (2 * n + 3) :=
    (card_biUnion_le_card_mul _ _ _ fun j hj => (List.toFinset_card_le _).trans (h1 j ((mI j).1 hj)).2).trans
      (Nat.mul_le_mul_right _ (card_le_univ _))
  have sR : s i0 ∉ R := fun hh => by obtain ⟨i, hi, hv⟩ := (mR _).1 hh; exact hi (h3 i hi _ hv)
  have eR : e i0 ∉ R := fun hh => by obtain ⟨i, hi, hv⟩ := (mR _).1 hh; exact hi (h4 i hi _ hv)
  set a := s i0 with ha
  set b := e i0 with hb
  have hab : a ≠ b := hse i0 i0
  let Z0 : Finset V := insert a (insert b R)
  have hZ0 : #Z0 ≤ w := by
    have k1 := card_insert_le a (insert b R)
    have k2 := card_insert_le b R
    have k3 : w = Fintype.card ι * (2 * n + 3) + 2 * Fintype.card ι := by rw [hw]; ring
    change #(insert a (insert b R)) ≤ _
    omega
  obtain ⟨Z, n', b', t, hb', hZ, hat, htR, hZn, hZc⟩ : ∃ (Z : Finset V) (n' : ℕ) (b' : V) (t : List V),
      IsP G b' b (b' :: t) ∧ (∀ v, v ∈ Z ↔ v ∈ R ∨ v = a ∨ v ∈ b' :: t) ∧ a ∉ b' :: t ∧
      (∀ v ∈ b' :: t, v ∉ R) ∧ #(univ \ Z) = 2 * n' ∧ #Z ≤ w + 1 := by
    rcases Nat.even_or_odd' #(univ \ Z0) with ⟨k, hk | hk⟩
    · refine ⟨Z0, k, b, [], ⟨by simp, rfl, rfl, by simp⟩, fun v => ?_, by simpa using hab,
        by simpa using eR, hk, by omega⟩
      simp only [Z0, mem_insert, List.mem_singleton]; tauto
    · obtain ⟨b', hb1, hb2⟩ : ∃ b' ∈ univ \ Z0, G.Adj b b' := by
        apply dg_pos
        have k1 := dg_union_le G b (univ \ Z0) Z0
        have k2 : univ \ Z0 ∪ Z0 = (univ : Finset V) := by simp
        have k3 : dg G b Z0 ≤ #Z0 := card_filter_le _ _
        rw [k2, dgU] at k1
        have k4 : 10 ^ 7 * w ≤ d := by exact_mod_cast hdd
        exact_mod_cast (by omega : 0 < dg G b (univ \ Z0))
      have hbZ : b' ∉ Z0 := (mem_sdiff.1 hb1).2
      have hn1 : b' ≠ a ∧ b' ≠ b ∧ b' ∉ R := by simpa [Z0] using hbZ
      refine ⟨insert b' Z0, k, b', [b], ⟨by simp [hb2.symm], rfl, rfl, by simp [hn1.2.1]⟩, fun v => ?_,
        by simp [hn1.1.symm, hab], by simp [hn1.2.2, eR], ?_, (card_insert_le _ _).trans (by omega)⟩
      · simp only [Z0, mem_insert, List.mem_cons, List.not_mem_nil, or_false]; tauto
      · rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hbZ]
        rw [card_sdiff_of_subset (subset_univ _)] at hk
        omega
  have hZcr : (#Z : ℝ) ≤ w + 1 := by exact_mod_cast hZc
  obtain ⟨X, Y, m, β, hX, hY, hXY, hun, hβ, hbil, dX, dY, hβm⟩ := half_split (G := G) (d := d) (δ := δ) hN
    hG hδ0 hδ1 (fun f hf => by
      have := gap (G := G) (fun x => (hG x).le) hγ hγ1 hε hε1 hE hB hf
      have e1 : 1 - (ε * γ) ^ 2 / 18 = 1 - δ := by rw [hδ]; ring
      rw [e1] at this; exact this) hp1
    (lt_of_le_of_lt (by gcongr; omega) hp) hp2 hZn (by linarith)
  have pos : ∀ r : ℝ, β * m * (1 - δ / 2 / 1024) + 1 ≤ r → 0 < r := fun r hr => by
    have : 0 ≤ β * m * (1 - δ / 2 / 1024) := mul_nonneg (by positivity) (by linarith)
    linarith
  obtain ⟨x0, hx0, hax⟩ := dg_pos (pos _ (dY a).1)
  obtain ⟨y0, hy0, hby⟩ := dg_pos (pos _ (dX b').1)
  obtain ⟨l, l1, l2, l3, l4, l5⟩ := ham_path hX hY hXY hβ (by linarith : 0 < δ / 2) (by linarith) hbil
    (fun x _ => dX x) (fun x _ => dY x) hp hD (hbig.trans hβm) hx0 hy0
  have l6 : ∀ v, v ∈ l ↔ v ∉ Z := fun v => by rw [l5, ← mem_union, hun]; simp
  have aZ : a ∈ Z := (hZ a).2 (Or.inr (Or.inl rfl))
  have hc2 : (l ++ b' :: t).IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨l1, hb'.chain, fun u hu v hv => ?_⟩
    rw [l3] at hu; cases hu; cases hv; exact hby.symm
  refine finish (i0 := i0) (L := a :: (l ++ b' :: t)) (fun i hi => (h1 i hi).1) h2 ⟨?_, rfl, ?_, ?_⟩ fun v => ?_
  · rw [List.isChain_cons]
    refine ⟨fun v hv => ?_, hc2⟩
    rw [List.head?_append, l2] at hv; cases hv; exact hax
  · have : (b' :: t).getLast? = some b := hb'.last
    rw [← List.cons_append, List.getLast?_append, this]; rfl
  · rw [List.nodup_cons, List.nodup_append]
    refine ⟨fun hh => ?_, l4, hb'.nodup, fun u hu v hv huv => ?_⟩
    · rcases List.mem_append.1 hh with hh | hh
      · exact (l6 a).1 hh aZ
      · exact hat hh
    · subst huv; exact (l6 u).1 hu ((hZ u).2 (Or.inr (Or.inr hv)))
  · have e1 : (∀ i, i ≠ i0 → v ∉ P i) ↔ v ∉ R := by rw [mR]; push Not; rfl
    rw [e1, List.mem_cons, List.mem_append, l6, hZ]
    constructor
    · rintro (rfl | hh | hh)
      · exact sR
      · tauto
      · exact htR v hh
    · tauto

/-- **The path theorem.** -/
theorem pathCover : PathCover 24 := by
  refine ⟨CC, CC_pos, ?_⟩
  intro W _ H _ d γ ε ι _ _ s e hG hγ hγ1 hε hε1 hE hB hs he hse h
  exact cover_core (fun v => by convert hG v) hγ hγ1 hε hε1 hE hB hs he hse h

end HamJoin
