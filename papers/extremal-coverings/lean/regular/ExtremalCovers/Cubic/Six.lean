import ExtremalCovers.Cubic.Match
import ExtremalCovers.Cubic.Good

/-! **Theorem 4.** The coverings of connected cubic graphs with the smallest possible new eigenvalues
are exactly six. -/

open Finset Polynomial SimpleGraph

namespace ExtremalCovers.Cubic

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} {P : W → V}

lemma app_inj {t : List ℕ} (ht : t.Nodup) {i j : ℕ} (hi : i < t.length) (hj : j < t.length) (h : app t i = app t j) :
    i = j := by
  simp only [app, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at h
  exact (List.Nodup.getElem_inj_iff ht).1 h

/-- a completed state that matches a named covering identifies the covering -/
theorem match_sound {m r : ℕ} (hS : Spread G H P m r) (hr : r = 2 ∨ r = 3) (hconn : G.Connected) {s : St}
    {e : ℕ → ℕ → W} (hR : Real H P r s e) (hw : Wf r s) (X : Item) (hXr : X.r = r) {t : List ℕ} {u : List (ℕ × ℕ)}
    (h : matchB X s t u = true) :
    ∃ (φ : X.base ≃g G) (ψ : X.cover ≃g H), ∀ k, P (ψ k) = φ (X.proj k) := by
  simp only [matchB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  have r0 : 0 < r := by omega
  have ht : ∀ k < X.n, app t k < s.length := by
    intro k hk
    rw [← h3] at hk
    have : app t k = t[k] := by simp [app, hk]
    rw [this, h1]; exact h7 _ (List.getElem_mem hk)
  have hu : ∀ k < X.N, (u.getD k (0, 0)).1 < s.length ∧ (u.getD k (0, 0)).2 < r := by
    intro k hk
    rw [← h4] at hk
    have : u.getD k (0, 0) = u[k] := by simp [hk]
    rw [this, h1, ← hXr]; exact h8 _ (List.getElem_mem hk)
  -- every vertex is known
  have all : ∀ v, ∃ a < s.length, v = P (e a 0) := by
    have n0 : 0 < s.length := by rw [h1]; exact X.pos
    have step : ∀ {a b : V} (p : G.Walk a b), (∃ i < s.length, a = P (e i 0)) → ∃ i < s.length, b = P (e i 0) := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hab p ih =>
        rintro ⟨i, hi, rfl⟩
        refine ih ?_
        rcases nbr_cases hS hr hR hw hi hab with ⟨c, q, hq, hc⟩ | ⟨-, hlt⟩
        · exact ⟨c, hw.lt i hi _ _ hq, hc⟩
        · rw [h2 i (by omega)] at hlt; omega
    intro v
    obtain ⟨p⟩ := hconn.preconnected (P (e 0 0)) v
    exact step p ⟨0, n0, rfl⟩
  have adjG : ∀ a < s.length, ∀ b < s.length, (G.Adj (P (e a 0)) (P (e b 0)) ↔ adjB s a b = true) := by
    intro a ha b hb
    refine ⟨fun h => ?_, adj0 hS r0 hR hw hr ha⟩
    rcases nbr_cases hS hr hR hw ha h with ⟨c, q, hq, hc⟩ | ⟨-, hlt⟩
    · rw [hR.injP b hb c (hw.lt a ha _ _ hq) hc]; exact adjB_iff.2 ⟨q, hq⟩
    · rw [h2 a (by omega)] at hlt; omega
  have adjH : ∀ a < s.length, ∀ i < r, ∀ b < s.length, ∀ j < r,
      (H.Adj (e a i) (e b j) ↔ ∃ q, (b, q) ∈ ports s a ∧ app q i = j) := by
    intro a ha i hi b hb j hj
    constructor
    · intro h
      have := hS.hom _ _ h
      rw [hR.fib a ha i hi, hR.fib b hb j hj, adjG a ha b hb] at this
      obtain ⟨q, hq⟩ := adjB_iff.1 this
      have hk := (perms_spec hr (hw.pm a ha _ _ hq)).2.1 i hi
      refine ⟨q, hq, hR.inj b hb _ hk _ hj ?_⟩
      exact hS.uniq _ _ _ (hR.adj a ha _ _ hq i hi) h (by rw [hR.fib b hb _ hk, hR.fib b hb j hj])
    · rintro ⟨q, hq, rfl⟩; exact hR.adj a ha _ _ hq i hi
  have idx : ∀ {α : Type} [Inhabited α] (l : List α) (d : α) (x : α), x ∈ l → ∃ k < l.length, l.getD k d = x := by
    intro α _ l d x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact ⟨k, hk, by simp [hk]⟩
  let φ0 : Fin X.n → V := fun k => P (e (app t k) 0)
  let ψ0 : Fin X.N → W := fun k => e (u.getD k (0, 0)).1 (u.getD k (0, 0)).2
  have bφ : Function.Bijective φ0 := by
    constructor
    · intro k l hkl
      have := hR.injP _ (ht k k.2) _ (ht l l.2) hkl
      exact Fin.ext (app_inj h5 (by rw [h3]; exact k.2) (by rw [h3]; exact l.2) this)
    · intro v
      obtain ⟨a, ha, rfl⟩ := all v
      obtain ⟨k, hk, hk'⟩ := idx t 0 a (h9 a (by omega)).1
      exact ⟨⟨k, by omega⟩, by show P (e (t.getD k 0) 0) = _; rw [hk']⟩
  have bψ : Function.Bijective ψ0 := by
    constructor
    · intro k l hkl
      have hk := hu k k.2
      have hl := hu l l.2
      have e1 : (u.getD k (0, 0)).1 = (u.getD l (0, 0)).1 := by
        have := congrArg P hkl
        change P (e _ _) = P (e _ _) at this
        rw [hR.fib _ hk.1 _ hk.2, hR.fib _ hl.1 _ hl.2] at this
        exact hR.injP _ hk.1 _ hl.1 this
      have e2 : (u.getD k (0, 0)).2 = (u.getD l (0, 0)).2 := by
        change e _ _ = e _ _ at hkl
        rw [e1] at hkl
        exact hR.inj _ hl.1 _ hk.2 _ hl.2 hkl
      have e3 := Prod.ext e1 e2
      have k1 : (k : ℕ) < u.length := by rw [h4]; exact k.2
      have l1 : (l : ℕ) < u.length := by rw [h4]; exact l.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k1, List.getElem?_eq_getElem l1,
        Option.getD_some] at e3
      exact Fin.ext ((List.Nodup.getElem_inj_iff h6).1 e3)
    · intro w
      obtain ⟨a, ha, hw'⟩ := all (P w)
      obtain ⟨i, hi, rfl⟩ := sheet hS hR ha hw'
      obtain ⟨k, hk, hk'⟩ := idx u (0, 0) (a, i) ((h9 a (by omega)).2 i (by omega))
      exact ⟨⟨k, by omega⟩, by show e (u.getD k (0, 0)).1 (u.getD k (0, 0)).2 = _; rw [hk']⟩
  have a2 : ∀ {n : ℕ} (f : ℕ → ℕ → Bool) (i j : Fin n), (ofB n f).Adj i j ↔ adj2 f i j = true := by
    intro n f i j; simp [ofB, adj2, Fin.ext_iff]
  refine ⟨⟨Equiv.ofBijective φ0 bφ, ?_⟩, ⟨Equiv.ofBijective ψ0 bψ, ?_⟩, ?_⟩
  · intro k l
    rw [a2, h10 k k.2 l l.2]
    exact adjG _ (ht k k.2) _ (ht l l.2)
  · intro k l
    rw [a2, (h11 k k.2).2 l l.2]
    refine (adjH _ (hu k k.2).1 _ (hu k k.2).2 _ (hu l l.2).1 _ (hu l l.2).2).trans ?_
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists]
    constructor
    · rintro ⟨q, hq, h⟩; exact ⟨_, q, hq, rfl, h⟩
    · rintro ⟨b, q, hq, rfl, h⟩; exact ⟨q, hq, h⟩
  · intro k
    show P (e _ _) = P (e (app t (X.P.getD k 0 % X.n)) 0)
    rw [Nat.mod_eq_of_lt (h11 k k.2).1.1, (h11 k k.2).1.2, hR.fib _ (hu k k.2).1 _ (hu k k.2).2]

/-- `H → G` is, up to isomorphism, the named covering `X` -/
def IsNamed (G : SimpleGraph V) (H : SimpleGraph W) (P : W → V) (X : Item) : Prop :=
  ∃ (φ : X.base ≃g G) (ψ : X.cover ≃g H), ∀ k, P (ψ k) = φ (X.proj k)

/-- **Theorem 4, completeness.** Let `G` be a connected cubic graph without cycles shorter than `2m - 1`,
`H → G` a covering with `r ≥ 2` sheets, and `θ > 0` a root of `F_m`. If all new eigenvalues lie in `[-θ, θ]`,
then the covering is one of the six named ones. -/
theorem six_complete [DecidableRel H.Adj] {m r : ℕ} (hC : IsCover G H P r) (hr : 2 ≤ r)
    (hconn : G.Connected) (hGr : G.IsRegularOfDegree 3) (hG : NoShortCycle G (2 * m - 1)) {θ : ℝ} (hθ : 0 < θ)
    (hroot : (treeP 2 m).eval θ = 0) (hb : NewBound H P θ) :
    ∃ X ∈ six, X.m = m ∧ X.r = r ∧ IsNamed G H P X := by
  haveI := hconn.nonempty
  obtain ⟨h1, h2, h3, hS⟩ := spread_of_bound hC hr hGr hG hθ hroot hb
  obtain ⟨e, he⟩ := real_start hS (by omega) (Classical.arbitrary V)
  have use : ∀ (F : St → Bool) (L : List (St × Cert)), chkAll m r F [] L = true → ([[]] : St) ∈ L.map Prod.fst →
      (∀ s e, F s = true → Wf r s → Real H P r s e → ∃ X ∈ six, X.m = m ∧ X.r = r ∧ IsNamed G H P X) →
      ∃ X ∈ six, X.m = m ∧ X.r = r ∧ IsNamed G H P X := by
    intro F L hL hmem hF
    obtain ⟨x, hx, hx'⟩ := List.mem_map.1 hmem
    exact chkAll_sound hS h3 (by omega) hF L [] (by simp) hL x hx e (by rw [hx']; exact he)
  have hm : m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm with rfl | rfl | rfl <;> rcases h3 with rfl | rfl
  · refine use _ _ ok2_2 (by decide +kernel) fun s e hF hw hR => ?_
    obtain rfl : s = _ := by simpa [F2_2] using hF
    exact ⟨Q3_mobiusKantor, by simp [six], rfl, rfl, match_sound hS (by omega) hconn hR hw _ rfl match_Q3_mobiusKantor⟩
  · refine use _ _ ok2_3 (by decide +kernel) fun s e hF hw hR => ?_
    obtain rfl : s = _ := by simpa [F2_3] using hF
    exact ⟨K33_pappus, by simp [six], rfl, rfl, match_sound hS (by omega) hconn hR hw _ rfl match_K33_pappus⟩
  · refine use _ _ ok3_2 (by decide +kernel) fun s e hF hw hR => ?_
    simp only [F3_2, Bool.or_eq_true, beq_iff_eq] at hF
    rcases hF with rfl | rfl
    · first
        | exact ⟨petersen_dodecahedron, by simp [six], rfl, rfl, match_sound hS (by omega) hconn hR hw _ rfl match_petersen_dodecahedron⟩
        | exact ⟨desargues_f40, by simp [six], rfl, rfl, match_sound hS (by omega) hconn hR hw _ rfl match_desargues_f40⟩
    · first
        | exact ⟨petersen_dodecahedron, by simp [six], rfl, rfl, match_sound hS (by omega) hconn hR hw _ rfl match_petersen_dodecahedron⟩
        | exact ⟨desargues_f40, by simp [six], rfl, rfl, match_sound hS (by omega) hconn hR hw _ rfl match_desargues_f40⟩
  · refine use _ _ ok3_3 (by decide +kernel) fun s e hF hw hR => ?_
    simp [F3_3] at hF
  · refine use _ _ ok4_2 (by decide +kernel) fun s e hF hw hR => ?_
    obtain rfl : s = _ := by simpa [F4_2] using hF
    exact ⟨f40_f80, by simp [six], rfl, rfl, match_sound hS (by omega) hconn hR hw _ rfl match_f40_f80⟩
  · refine use _ _ ok4_3 (by decide +kernel) fun s e hF hw hR => ?_
    obtain rfl : s = _ := by simpa [F4_3] using hF
    exact ⟨tutte_foster, by simp [six], rfl, rfl, match_sound hS (by omega) hconn hR hw _ rfl match_tutte_foster⟩

/-- **Theorem 4, existence.** Each of the six has the property, with `θ = √3, √5, √6` at level `2, 3, 4`. -/
theorem six_exist : ∀ X ∈ six,
    IsCover X.base X.cover X.proj X.r ∧ X.base.IsRegularOfDegree 3 ∧ X.base.Connected ∧
      NoShortCycle X.base (2 * X.m - 1) ∧ NewBound X.cover X.proj (Real.sqrt (bound2 X.m)) := by
  intro X hX
  simp only [six, List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_sound _ good_Q3_mobiusKantor raw_Q3_mobiusKantor
  · exact good_sound _ good_K33_pappus raw_K33_pappus
  · exact good_sound _ good_petersen_dodecahedron raw_petersen_dodecahedron
  · exact good_sound _ good_desargues_f40 raw_desargues_f40
  · exact good_sound _ good_f40_f80 raw_f40_f80
  · exact good_sound _ good_tutte_foster raw_tutte_foster

/-- the numbers `√3, √5, √6` are roots of the tree polynomials -/
theorem bound_root {m : ℕ} (h : m = 2 ∨ m = 3 ∨ m = 4) :
    0 < Real.sqrt (bound2 m) ∧ (treeP 2 m).eval (Real.sqrt (bound2 m)) = 0 := by
  rcases h with rfl | rfl | rfl
  · have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    simp only [bound2]; norm_num [treeP, bb]
  · have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    simp only [bound2]; norm_num [treeP, bb]
    ring
  · have := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
    simp only [bound2]; norm_num [treeP, bb]
    linarith

#print axioms six_complete
#print axioms six_exist

end ExtremalCovers.Cubic
