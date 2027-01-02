import Digraph.Vectors

/-!
# A team of cops, some of them active

`WinE m c x`: with `m` rounds left, cops at `c` and the robber at `x`, the cops can make sure that one of
them stands on the robber's position at the end. In each round the robber moves first.
-/

open Finset

namespace Chase

variable {V : ℕ → Type} [∀ m, Fintype (V m)] {E : ∀ m, V (m + 1) → V m → Prop} {I : Type}

variable (E) in
/-- The cops can force a meeting at the end of the last round. -/
def WinE : ∀ m, (I → V m) → V m → Prop
  | 0, c, x => ∃ i, c i = x
  | m + 1, c, x => ∀ y, E m x y → ∃ c' : I → V m, (∀ i, E m (c i) (c' i)) ∧ WinE m c' y

variable (E) in
/-- There is a legal walk of `e` rounds from `a` to `b`, arriving with `m` rounds left. -/
def Walk (m : ℕ) : ∀ e, V (m + e) → V m → Prop
  | 0, a, b => a = b
  | e + 1, a, b => ∃ z, E (m + e) a z ∧ Walk m e z b

open Classical in
variable (E) in
/-- The sum that the active cops keep from growing. -/
noncomputable def Phi (m : ℕ) (x : V m) (A : Finset I) (g : I → V 0 → ℝ) (C : V 0 → ℝ) : ℝ :=
  ∑ j, if Last E m x j then Real.exp (C j) * ∏ i ∈ A, (1 - g i j) else 0

open Classical in
/-- Replies of the active cops to one move of the robber. -/
lemma response {m : ℕ} {x : V (m + 1)} {y : V m} (hxy : E m x y) (A : Finset I)
    (hout : ∀ b : V (m + 1), ∃ z, E m b z)
    (c : I → V (m + 1)) (g : I → V 0 → ℝ) (C : V 0 → ℝ) (hg : ∀ i ∈ A, g i ∈ H E (m + 1) x (c i)) :
    ∃ (c' : I → V m) (g' : I → V 0 → ℝ), (∀ i ∈ A, E m (c i) (c' i)) ∧
      (∀ i ∈ A, g' i ∈ H E m y (c' i)) ∧ Phi E m y A g' C ≤ Phi E (m + 1) x A g C := by
  have key : ∀ S ⊆ A, ∃ (c' : I → V m) (g' : I → V 0 → ℝ), (∀ i ∈ S, E m (c i) (c' i)) ∧
      (∀ i ∈ S, g' i ∈ H E m y (c' i)) ∧ (∀ i ∉ S, g' i = g i) ∧
      Phi E m y A g' C ≤ Phi E m y A g C := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      choose z _ using hout
      exact ⟨fun i => z (c i), g, by simp, by simp, fun _ _ => rfl, le_rfl⟩
    | insert i S hi ih =>
      intro hS
      obtain ⟨c', g', h1, h2, h3, h4⟩ := ih fun k hk => hS (mem_insert_of_mem hk)
      have hiA : i ∈ A := hS (mem_insert_self _ _)
      have hgi := hg i hiA
      set w : V 0 → ℝ := fun j => if Last E m y j then
        Real.exp (C j) * ∏ k ∈ A.erase i, (1 - g' k j) else 0 with hw
      have hbox : ∀ k ∈ A, ∀ j, 0 ≤ g' k j ∧ g' k j ≤ 1 := by
        intro k hk j
        by_cases hkS : k ∈ S
        · exact H_box (h2 k hkS) j
        · rw [h3 k hkS]; exact H_box (hg k hk) j
      have hw0 : ∀ j, 0 ≤ w j := by
        intro j
        simp only [hw]
        split_ifs
        · exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun k hk => by
            have := hbox k (mem_of_mem_erase hk) j; linarith)
        · exact le_rfl
      -- the best reply
      obtain ⟨z, hz, f, hf, hwf⟩ : ∃ z, E m (c i) z ∧ ∃ f ∈ H E m y z, dot w (g i) ≤ dot w f := by
        by_contra hno
        push Not at hno
        have hbest : ∀ z : V m, ∃ f ∈ H E m y z, ∀ f' ∈ H E m y z, dot w f' ≤ dot w f := fun z => by
          obtain ⟨f, hf, h⟩ := (H_compact m y z).exists_isMaxOn ⟨0, H_zero m y z⟩
            (dot_cont w).continuousOn
          exact ⟨f, hf, fun f' hf' => h hf'⟩
        choose F hF hmax using hbest
        have hpos : 0 < dot w (g i) := by
          obtain ⟨z, hz⟩ := hout (c i)
          have := hno z hz 0 (H_zero m y z)
          rwa [dot_zero'] at this
        set Z : Finset (V m) := univ.filter fun z => E m (c i) z
        have hZ : Z.Nonempty := by
          obtain ⟨z, hz⟩ := hout (c i)
          exact ⟨z, by simp [Z, hz]⟩
        obtain ⟨z, hz, hzmax⟩ := exists_max_image Z (fun z => dot w (F z)) hZ
        have hz' : E m (c i) z := by simpa [Z] using hz
        have hlt := hno z hz' _ (hF z)
        have := hgi.2 y hxy w hw0 (fun j hj => by simp [hw, hj])
          ((dot w (g i) + max 0 (dot w (F z))) / 2)
          (by have := le_max_left 0 (dot w (F z)); linarith) (fun z' hz' f' hf' => by
            have a := hmax z' f' hf'
            have b := hzmax z' (by simp [Z, hz'])
            have c := le_max_right 0 (dot w (F z))
            have d : max 0 (dot w (F z)) ≤ dot w (g i) := max_le hpos.le hlt.le
            linarith)
        have d : max 0 (dot w (F z)) < dot w (g i) := max_lt hpos hlt
        linarith
      have split : ∀ q : V 0 → ℝ, Phi E m y A (Function.update g' i q) C = ∑ j, w j - dot w q := by
        intro q
        rw [Phi, dot, ← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        simp only [hw]
        split_ifs
        · rw [← mul_prod_erase A _ hiA, Function.update_self]
          have : ∏ k ∈ A.erase i, (1 - Function.update g' i q k j) = ∏ k ∈ A.erase i, (1 - g' k j) :=
            prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
          rw [this]; ring
        · simp
      refine ⟨Function.update c' i z, Function.update g' i f, ?_, ?_, ?_, ?_⟩
      · intro k hk
        rcases eq_or_ne k i with rfl | hne
        · simpa using hz
        · rw [Function.update_of_ne hne]; exact h1 k ((mem_insert.1 hk).resolve_left hne)
      · intro k hk
        rcases eq_or_ne k i with rfl | hne
        · simpa using hf
        · rw [Function.update_of_ne hne, Function.update_of_ne hne]
          exact h2 k ((mem_insert.1 hk).resolve_left hne)
      · intro k hk
        rw [mem_insert, not_or] at hk
        rw [Function.update_of_ne hk.1]; exact h3 k hk.2
      · have e : Phi E m y A g' C = ∑ j, w j - dot w (g i) := by
          rw [← split (g i)]
          congr 1
          rw [← h3 i hi, Function.update_eq_self]
        rw [split f]
        linarith
  obtain ⟨c', g', h1, h2, _, h4⟩ := key A subset_rfl
  refine ⟨c', g', h1, h2, h4.trans (sum_le_sum fun j _ => ?_)⟩
  by_cases hj : Last E m y j
  · rw [if_pos hj, if_pos (show Last E (m + 1) x j from ⟨y, hxy, hj⟩)]
  · rw [if_neg hj]
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun k hk => by
        have := H_box (hg k hk) j; linarith)
    · exact le_rfl

open Classical in
/-- The active cops win if every last position has been given enough. -/
lemma pursue (hout : ∀ m, ∀ b : V (m + 1), ∃ z, E m b z) (A : Finset I) (C : V 0 → ℝ) :
    ∀ (m : ℕ) (x : V m) (c : I → V m) (g : I → V 0 → ℝ), (∀ i ∈ A, g i ∈ H E m x (c i)) →
      (∀ j, Phi E m x A g C < Real.exp (C j)) → WinE E m c x := by
  intro m
  induction m with
  | zero =>
    intro x c g hg h
    by_contra hno
    have hno : ∀ i, c i ≠ x := fun i hi => hno ⟨i, hi⟩
    have := h x
    have e : Phi E 0 x A g C = Real.exp (C x) := by
      rw [Phi, sum_eq_single x]
      · rw [if_pos (show Last E 0 x x from rfl), prod_eq_one, mul_one]
        intro i hi
        rw [(hg i hi).2 (hno i).symm, sub_zero]
      · intro j _ hj
        exact if_neg fun h : x = j => hj h.symm
      · simp
    linarith
  | succ m ih =>
    intro x c g hg h y hy
    obtain ⟨c', g', h1, h2, h3⟩ := response hy A (hout m) c g C hg
    choose z hz using hout m
    refine ⟨fun i => if i ∈ A then c' i else z (c i), fun i => ?_, ih y _ g' ?_ fun j => h3.trans_lt (h j)⟩
    · dsimp only
      split_ifs with hi
      · exact h1 i hi
      · exact hz _
    · intro i hi
      simpa [hi] using h2 i hi

open Classical in
/-- While the active cops reply, all others walk to chosen places. -/
lemma phase (hout : ∀ m, ∀ b : V (m + 1), ∃ z, E m b z) (A : Finset I) (C : V 0 → ℝ) (m : ℕ)
    (τ : I → V m) : ∀ (e : ℕ) (x : V (m + e)) (c : I → V (m + e)) (g : I → V 0 → ℝ),
      (∀ i ∈ A, g i ∈ H E (m + e) x (c i)) → (∀ i ∉ A, Walk E m e (c i) (τ i)) →
      (∀ x' c' g', (∀ i ∈ A, g' i ∈ H E m x' (c' i)) → (∀ i ∉ A, c' i = τ i) →
        Phi E m x' A g' C ≤ Phi E (m + e) x A g C → WinE E m c' x') → WinE E (m + e) c x := by
  intro e
  induction e with
  | zero => exact fun x c g hg hw h => h x c g hg hw le_rfl
  | succ e ih =>
    intro x c g hg hw h y hy
    obtain ⟨c', g', h1, h2, h3⟩ := response hy A (hout (m + e)) c g C hg
    have hz : ∀ i, ∃ z, i ∉ A → E (m + e) (c i) z ∧ Walk E m e z (τ i) := fun i => by
      by_cases hi : i ∈ A
      · exact ⟨c' i, fun h => absurd hi h⟩
      · obtain ⟨z, hz⟩ := hw i hi; exact ⟨z, fun _ => hz⟩
    choose z hz using hz
    refine ⟨fun i => if i ∈ A then c' i else z i, fun i => ?_, ih y _ g' ?_ ?_ ?_⟩
    · dsimp only
      split_ifs with hi
      · exact h1 i hi
      · exact (hz i hi).1
    · intro i hi; simpa [hi] using h2 i hi
    · intro i hi; simpa [hi] using (hz i hi).2
    · exact fun x' c'' g'' a b d => h x' c'' g'' a b (d.trans h3)

end Chase
