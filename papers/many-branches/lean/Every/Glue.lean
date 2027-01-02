/-
Joining windows: Lemma 2 of the note. Every block of a transversal design carries a piece, which is a
small transversal design or a window, with or without one extra point on each group.
-/
import Every.Graph

open Finset
set_option linter.unusedSectionVars false

namespace Every

/-- In any two distinct columns every ordered pair of symbols occurs in exactly one row. -/
def IsOA {R S : Type*} {k : ℕ} (A : R → Fin k → S) : Prop :=
  ∀ i j, i ≠ j → Function.Bijective fun r => (A r i, A r j)

/-- An orthogonal array (a transversal design with `k` groups of size `n`). -/
def HasOA (k n : ℕ) : Prop := ∃ (R : Type) (A : R → Fin k → Fin n), IsOA A

/-- `x` may be used in a piece: the extra point `none` only if the piece is `big`. -/
def Val (big : Prop) (x : Option (Fin m)) : Prop := x = none → big

structure Piece (t m : ℕ) (fl big : Prop) (R : Type) where
  Y : Fin t → R → Option (Fin m)
  cl : R → Option (Fin m)
  g : Fin t → Fin t → Option (Fin m) → Option (Fin m)
  one : ∀ i c x, Val big x → Val big c → ¬(x = none ∧ c = none) →
    (fl → ∀ d, c = some d → d.val + t < m + 1) → ∃! r, cl r = c ∧ Y i r = x
  spec : fl → ∀ r d, cl r = some d → d.val + t < m + 1
  vY : ∀ i r, Val big (Y i r)
  vc : ∀ r, Val big (cl r)
  nYc : ∀ i r, ¬(Y i r = none ∧ cl r = none)
  nYY : ∀ i j, i ≠ j → ∀ r, ¬(Y i r = none ∧ Y j r = none)
  vg : fl → ∀ i j x, Val big x → Val big (g i j x)
  gg : fl → ∀ i j x, Val big x → g j i (g i j x) = x
  ng : fl → ∀ i j, i < j → ∀ k, k ≠ i →
    ¬(if k = j then g i j none = none else g k j (g i k none) = none) ∨ ¬big
  cov : ∀ i j, i < j → ∀ x y, Val big x → Val big y → ¬(x = none ∧ y = none) →
    ∃! a : R ⊕ {k : Fin t // k ≠ i}, Sum.elim (fun r => Y i r = x ∧ Y j r = y)
      (fun k => fl ∧ if k.1 = j then g i j x = y else g k.1 j (g i k.1 x) = y) a

section Glue
variable {t m M w : ℕ} [NeZero m] {Bl : Type} (A : Bl → Fin (t + 2) → Fin M)

/-- The points of the joined window. -/
abbrev Pt (M m w : ℕ) := (Fin M × Fin m) ⊕ {e : Fin M // e.val < w}

abbrev big (w : ℕ) (b : Bl) : Prop := (A b (Fin.last _)).val < w

open Classical in
/-- The point of column `j` in block `b`. -/
noncomputable def place (w : ℕ) (b : Bl) (j : Fin (t + 1)) : Option (Fin m) → Pt M m w
  | some v => .inl (A b j.castSucc, v)
  | none => if h : big A w b then .inr ⟨_, h⟩ else .inl (A b j.castSucc, 0)

variable {A}

theorem place_none {b : Bl} (h : big A w b) (j : Fin (t + 1)) :
    place (m := m) A w b j none = .inr ⟨_, h⟩ := by simp [place, h]

theorem place_eq_inl {b : Bl} {j : Fin (t + 1)} {x : Option (Fin m)} (hx : Val (big A w b) x) {a v}
    (h : place A w b j x = .inl (a, v)) : A b j.castSucc = a ∧ x = some v := by
  rcases x with _ | x
  · rw [place_none (hx rfl)] at h; simp at h
  · simp [place] at h; simp [h.1, h.2]

theorem place_eq_inr {b : Bl} {j : Fin (t + 1)} {x : Option (Fin m)} (hx : Val (big A w b) x) {e}
    (h : place A w b j x = .inr e) : A b (Fin.last _) = e.1 ∧ x = none := by
  rcases x with _ | x
  · rw [place_none (hx rfl)] at h
    exact ⟨congrArg Subtype.val (Sum.inr.inj h), rfl⟩
  · simp [place] at h

/-- Two points of different columns, not both extra, lie in exactly one block. -/
theorem two (hA : IsOA A) {j k : Fin (t + 1)} (hjk : j ≠ k) (v v' : Pt M m w)
    (hn : ¬(v.isRight ∧ v'.isRight)) :
    ∃ b x x', (Val (big A w b) x ∧ Val (big A w b) x' ∧ ¬(x = none ∧ x' = none) ∧
      place A w b j x = v ∧ place A w b k x' = v') ∧
      ∀ b₂ x₂ x₂', Val (big A w b₂) x₂ → Val (big A w b₂) x₂' → place A w b₂ j x₂ = v →
        place A w b₂ k x₂' = v' → b₂ = b ∧ x₂ = x ∧ x₂' = x' := by
  have un : ∀ {c c' : Fin (t + 2)}, c ≠ c' → ∀ {b b'}, A b c = A b' c → A b c' = A b' c' → b = b' :=
    fun h b b' h1 h2 => (hA _ _ h).1 (Prod.ext h1 h2)
  have jk : j.castSucc ≠ k.castSucc := fun h => hjk (Fin.castSucc_injective _ h)
  rcases v with ⟨a, p⟩ | e <;> rcases v' with ⟨a', p'⟩ | e'
  · obtain ⟨b, hb⟩ := (hA _ _ jk).2 (a, a')
    obtain ⟨h1, h2⟩ := Prod.mk.inj hb
    refine ⟨b, some p, some p', ⟨by simp [Val], by simp [Val], by simp, by simp [place, h1], by simp [place, h2]⟩, ?_⟩
    intro b₂ x₂ x₂' v1 v2 h3 h4
    obtain ⟨h5, h6⟩ := place_eq_inl v1 h3
    obtain ⟨h7, h8⟩ := place_eq_inl v2 h4
    exact ⟨un jk (h5.trans h1.symm) (h7.trans h2.symm), h6, h8⟩
  · obtain ⟨b, hb⟩ := (hA _ _ (Fin.castSucc_lt_last j).ne).2 (a, e'.1)
    obtain ⟨h1, h2⟩ := Prod.mk.inj hb
    have hB : big A w b := by rw [big, h2]; exact e'.2
    refine ⟨b, some p, none, ⟨by simp [Val], fun _ => hB, by simp, by simp [place, h1], ?_⟩, ?_⟩
    · rw [place_none hB]; exact congrArg _ (Subtype.ext h2)
    intro b₂ x₂ x₂' v1 v2 h3 h4
    obtain ⟨h5, h6⟩ := place_eq_inl v1 h3
    obtain ⟨h7, h8⟩ := place_eq_inr v2 h4
    exact ⟨un (Fin.castSucc_lt_last j).ne (h5.trans h1.symm) (h7.trans h2.symm), h6, h8⟩
  · obtain ⟨b, hb⟩ := (hA _ _ (Fin.castSucc_lt_last k).ne).2 (a', e.1)
    obtain ⟨h1, h2⟩ := Prod.mk.inj hb
    have hB : big A w b := by rw [big, h2]; exact e.2
    refine ⟨b, none, some p', ⟨fun _ => hB, by simp [Val], by simp, ?_, by simp [place, h1]⟩, ?_⟩
    · rw [place_none hB]; exact congrArg _ (Subtype.ext h2)
    intro b₂ x₂ x₂' v1 v2 h3 h4
    obtain ⟨h5, h6⟩ := place_eq_inr v1 h3
    obtain ⟨h7, h8⟩ := place_eq_inl v2 h4
    exact ⟨un (Fin.castSucc_lt_last k).ne (h7.trans h1.symm) (h5.trans h2.symm), h6, h8⟩
  · simp at hn

/-- Blocks through a fixed point of the class group: each leaf lies in one. -/
theorem through (hA : IsOA A) (y : Fin M) (i : Fin t) (v : Pt M m w) :
    ∃ b x, (A b (Fin.last t).castSucc = y ∧ Val (big A w b) x ∧ place A w b i.castSucc x = v) ∧
      ∀ b₂ x₂, A b₂ (Fin.last t).castSucc = y → Val (big A w b₂) x₂ → place A w b₂ i.castSucc x₂ = v →
        b₂ = b ∧ x₂ = x := by
  obtain ⟨b, x, x', ⟨h1, h2, h3, h4, h5⟩, h6⟩ := two (m := m) (w := w) hA (Fin.castSucc_lt_last i).ne v (.inl (y, 0))
    (by simp)
  refine ⟨b, x, ⟨(place_eq_inl h2 h5).1, h1, h4⟩, fun b₂ x₂ h7 h8 h9 => ?_⟩
  obtain ⟨h10, h11, -⟩ := h6 b₂ x₂ (some 0) h8 (by simp [Val]) h9 (by simp [place, h7])
  exact ⟨h10, h11⟩

theorem card_low {m t : ℕ} (h0 : 0 < t) (_ : t ≤ m + 1) :
    Fintype.card {d : Fin m // d.val + t < m + 1} = m + 1 - t := by
  rw [← Fintype.card_fin_lt_of_le (show m + 1 - t ≤ m by omega)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun d => by omega)

theorem glue (hA : IsOA A) (y : Fin M) (hw : w ≤ M) (ht : t ≤ m + 1) (ht0 : 0 < t)
    (P : ∀ b, ∃ R, Nonempty (Piece t m (A b (Fin.last t).castSucc = y) (big A w b) R))
    (hW : HasOA (t + 1) w) : HasWin t (M * m + w) := by
  classical
  choose Rw P using P
  let P := fun b => (P b).some
  obtain ⟨Rd, D, hD⟩ := hW
  let V := Pt M m w
  let C := {c : V // ∀ d, c = .inl (y, d) → d.val + t < m + 1}
  let R := (Σ b, Rw b) ⊕ Rd
  let eW : Fin w → V := fun e => .inr ⟨⟨e.1, e.2.trans_le hw⟩, e.2⟩
  have eWi : Function.Injective eW := fun e e' h => by
    have := congrArg (fun q : {e : Fin M // e.val < w} => q.1.val) (Sum.inr.inj h)
    exact Fin.ext this
  have eWs : ∀ e, ∃ e', eW e' = .inr e := fun e => ⟨⟨e.1.1, e.2⟩, rfl⟩
  have clP : ∀ b r d, place (m := m) A w b (Fin.last t) ((P b).cl r) = .inl (y, d) → d.val + t < m + 1 := by
    intro b r d h
    obtain ⟨h1, h2⟩ := place_eq_inl ((P b).vc r) h
    exact (P b).spec h1 r d h2
  let Y : Fin t → R → V := fun i => Sum.elim (fun q => place A w q.1 i.castSucc ((P q.1).Y i q.2))
    (fun q => eW (D q i.castSucc))
  let cl : R → C := Sum.elim (fun q => ⟨place A w q.1 (Fin.last t) ((P q.1).cl q.2), clP q.1 q.2⟩)
    (fun q => ⟨eW (D q (Fin.last t)), by simp [eW]⟩)
  choose tb tx th tu using through (m := m) (w := w) hA y
  let g : Fin t → Fin t → V → V := fun i j v =>
    place A w (tb i v) j.castSucc ((P (tb i v)).g i j (tx i v))
  have gp : ∀ i j b x, A b (Fin.last t).castSucc = y → Val (big A w b) x →
      g i j (place A w b i.castSucc x) = place A w b j.castSucc ((P b).g i j x) := by
    intro i j b x h1 h2
    obtain ⟨h3, h4⟩ := tu i _ b x h1 h2 rfl
    simp only [g]; rw [← h3, ← h4]
  have rr : ∀ {b : Bl} {j k : Fin (t + 1)} {x x' : Option (Fin m)}, Val (big A w b) x → Val (big A w b) x' →
      ¬(x = none ∧ x' = none) → ¬((place A w b j x).isRight ∧ (place A w b k x').isRight) := by
    intro b j k x x' h1 h2 h3 h4
    obtain ⟨e, he⟩ := Sum.isRight_iff.1 h4.1
    obtain ⟨e', he'⟩ := Sum.isRight_iff.1 h4.2
    exact h3 ⟨(place_eq_inr h1 he).2, (place_eq_inr h2 he').2⟩
  refine ⟨V, C, R, inferInstance, inferInstance, ?_, ?_, ⟨⟨g, ?_, Y, cl, ?_, ?_⟩⟩⟩
  · simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin_lt_of_le hw]
  · have h1 : Fintype.card {c : V // ¬∀ d, c = .inl (y, d) → d.val + t < m + 1} = m - (m + 1 - t) := by
      have h2 := Fintype.card_subtype_compl fun d : Fin m => d.val + t < m + 1
      rw [Fintype.card_fin, card_low ht0 ht] at h2
      rw [← h2]
      refine (Fintype.card_of_bijective (f := fun d : {d : Fin m // ¬(d.val + t < m + 1)} =>
        (⟨.inl (y, d.1), fun h => d.2 (h _ rfl)⟩ : {c : V // ¬∀ d, c = .inl (y, d) → d.val + t < m + 1})) ⟨?_, ?_⟩).symm
      · intro a b h
        exact Subtype.ext (Prod.mk.inj (Sum.inl.inj (congrArg Subtype.val h))).2
      · rintro ⟨c, hc⟩
        push Not at hc
        obtain ⟨d, rfl, hd⟩ := hc
        exact ⟨⟨d, by omega⟩, rfl⟩
    have h3 := Fintype.card_subtype_compl fun c : V => ∀ d, c = .inl (y, d) → d.val + t < m + 1
    have h4 := Fintype.card_subtype_le fun c : V => ∀ d, c = .inl (y, d) → d.val + t < m + 1
    have h5 : Fintype.card V = M * m + w := by
      simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin_lt_of_le hw]
    have h6 : m ≤ M * m := Nat.le_mul_of_pos_left m (Fin.pos y)
    have h7 : Fintype.card {c : V // ¬∀ d, c = .inl (y, d) → d.val + t < m + 1} =
        Fintype.card V - Fintype.card {c : V // ∀ d, c = .inl (y, d) → d.val + t < m + 1} := by
      convert h3
    rw [h1, h5] at h7
    rw [h5] at h4
    change Fintype.card {c : V // ∀ d, c = .inl (y, d) → d.val + t < m + 1} + t = _
    omega
  · intro i j x
    obtain ⟨h1, h2, h3⟩ := th i x
    conv_lhs => rw [← h3]
    rw [gp i j _ _ h1 h2, gp j i _ _ h1 ((P _).vg h1 i j _ h2), (P _).gg h1 i j _ h2, h3]
  · intro i c x
    by_cases hn : x.isRight ∧ c.1.isRight
    · obtain ⟨e, rfl⟩ := Sum.isRight_iff.1 hn.1
      obtain ⟨e', he'⟩ := Sum.isRight_iff.1 hn.2
      obtain ⟨f, hf⟩ := eWs e
      obtain ⟨f', hf'⟩ := eWs e'
      obtain ⟨q, hq⟩ := (hD i.castSucc (Fin.last t) (Fin.castSucc_lt_last i).ne).2 (f, f')
      obtain ⟨q1, q2⟩ := Prod.mk.inj hq
      refine ⟨.inr q, ⟨Subtype.ext ?_, ?_⟩, ?_⟩
      · simp only [cl, Sum.elim_inr, q2, hf', he']
      · simp only [Y, Sum.elim_inr, q1, hf]
      · rintro (⟨b, r⟩ | q') ⟨h1, h2⟩
        · have h1 := congrArg Subtype.val h1
          simp only [cl, Y, Sum.elim_inl] at h1 h2
          exact absurd ⟨by rw [h2]; rfl, by rw [h1]; exact hn.2⟩
            (rr (j := i.castSucc) (k := Fin.last t) ((P b).vY i r) ((P b).vc r) ((P b).nYc i r))
        · have h1 := congrArg Subtype.val h1
          simp only [cl, Y, Sum.elim_inr] at h1 h2
          congr 1
          refine (hD i.castSucc (Fin.last t) (Fin.castSucc_lt_last i).ne).1 (Prod.ext ?_ ?_)
          · exact eWi (by simp only; rw [h2, q1, hf])
          · exact eWi (by simp only; rw [h1, q2, hf', he'])
    · obtain ⟨b, z, z', ⟨h1, h2, h3, h4, h5⟩, h6⟩ := two hA (Fin.castSucc_lt_last i).ne x c.1 hn
      obtain ⟨r, ⟨r1, r2⟩, r3⟩ := (P b).one i z' z h1 h2 h3 (by
        intro hb d hd
        subst hd
        exact c.2 d (by rw [← h5, ← hb]; rfl))
      refine ⟨.inl ⟨b, r⟩, ⟨Subtype.ext ?_, ?_⟩, ?_⟩
      · simp only [cl, Sum.elim_inl, r1, h5]
      · simp only [Y, Sum.elim_inl, r2, h4]
      · rintro (⟨b', r'⟩ | q') ⟨h7, h8⟩
        · have h7 := congrArg Subtype.val h7
          simp only [cl, Y, Sum.elim_inl] at h7 h8
          obtain ⟨rfl, h9, h10⟩ := h6 b' _ _ ((P b').vY i r') ((P b').vc r') h8 h7
          rw [r3 r' ⟨h10, h9⟩]
        · have h7 := congrArg Subtype.val h7
          simp only [cl, Y, Sum.elim_inr] at h7 h8
          exact absurd ⟨by rw [← h8]; rfl, by rw [← h7]; rfl⟩ hn
  · intro i j hij x v
    have ij : i.castSucc ≠ j.castSucc := fun h => hij.ne (Fin.castSucc_injective _ h)
    -- an inside path stays in one block
    have ins : ∀ k : {k : Fin t // k ≠ i}, (if k.1 = j then g i j x = v else g k.1 j (g i k.1 x) = v) →
        ∃ b z z', A b (Fin.last t).castSucc = y ∧ Val (big A w b) z ∧ Val (big A w b) z' ∧
          ¬(z = none ∧ z' = none) ∧ place A w b i.castSucc z = x ∧ place A w b j.castSucc z' = v ∧
          (if k.1 = j then (P b).g i j z = z' else (P b).g k.1 j ((P b).g i k.1 z) = z') := by
      intro k hk
      obtain ⟨h1, h2, h3⟩ := th i x
      by_cases hkj : k.1 = j
      · simp only [hkj, ite_true] at hk ⊢
        refine ⟨tb i x, tx i x, _, h1, h2, (P _).vg h1 i j _ h2, ?_, h3, hk, rfl⟩
        rintro ⟨n1, n2⟩
        rcases (P (tb i x)).ng h1 i j hij k.1 k.2 with n | n
        · rw [n1] at n2; exact n (by rw [ite_eq_left hkj]; exact n2)
        · exact n (h2 n1)
      · simp only [hkj, ite_false] at hk ⊢
        have h4 := (P _).vg h1 i k.1 _ h2
        rw [← h3, gp i k.1 _ _ h1 h2, gp k.1 j _ _ h1 h4] at hk
        refine ⟨tb i x, tx i x, _, h1, h2, (P _).vg h1 k.1 j _ h4, ?_, h3, hk, rfl⟩
        rintro ⟨n1, n2⟩
        rcases (P (tb i x)).ng h1 i j hij k.1 k.2 with n | n
        · rw [n1] at n2; exact n (by rw [ite_eq_right hkj]; exact n2)
        · exact n (h2 n1)
    by_cases hn : x.isRight ∧ v.isRight
    · obtain ⟨e, rfl⟩ := Sum.isRight_iff.1 hn.1
      obtain ⟨e', rfl⟩ := Sum.isRight_iff.1 hn.2
      obtain ⟨f, hf⟩ := eWs e
      obtain ⟨f', hf'⟩ := eWs e'
      obtain ⟨q, hq⟩ := (hD i.castSucc j.castSucc ij).2 (f, f')
      obtain ⟨q1, q2⟩ := Prod.mk.inj hq
      refine ⟨.inl (.inr q), ⟨?_, ?_⟩, ?_⟩
      · simp only [Y, Sum.elim_inr, q1, hf]
      · simp only [Y, Sum.elim_inr, q2, hf']
      · rintro ((⟨b, r⟩ | q') | k) hb
        · obtain ⟨h1, h2⟩ := hb
          simp only [Y, Sum.elim_inl] at h1 h2
          exact absurd ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
            (rr (j := i.castSucc) (k := j.castSucc) ((P b).vY i r) ((P b).vY j r) ((P b).nYY i j hij.ne r))
        · obtain ⟨h1, h2⟩ := hb
          simp only [Y, Sum.elim_inr] at h1 h2
          congr 2
          refine (hD i.castSucc j.castSucc ij).1 (Prod.ext ?_ ?_)
          · exact eWi (by simp only; rw [h1, q1, hf])
          · exact eWi (by simp only; rw [h2, q2, hf'])
        · obtain ⟨b, z, z', -, v1, v2, n, p1, p2, -⟩ := ins k hb
          exact absurd ⟨by rw [p1]; rfl, by rw [p2]; rfl⟩ (rr (j := i.castSucc) (k := j.castSucc) v1 v2 n)
    · obtain ⟨b, z, z', ⟨h1, h2, h3, h4, h5⟩, h6⟩ := two hA ij x v hn
      obtain ⟨a, ha, hu⟩ := (P b).cov i j hij z z' h1 h2 h3
      refine ⟨match a with | .inl r => .inl (.inl ⟨b, r⟩) | .inr k => .inr k, ?_, ?_⟩
      · rcases a with r | k
        · obtain ⟨r1, r2⟩ := ha
          exact ⟨by simp only [Y, Sum.elim_inl, r1, h4], by simp only [Y, Sum.elim_inl, r2, h5]⟩
        · obtain ⟨hy, hk⟩ := ha
          simp only [Sum.elim_inr]
          split at hk
          · next hkj =>
            rw [ite_eq_left hkj, ← h4, gp i j _ _ hy h1, hk, h5]
          · next hkj =>
            rw [ite_eq_right hkj, ← h4, gp i k.1 _ _ hy h1, gp k.1 j _ _ hy ((P b).vg hy i k.1 _ h1), hk, h5]
      · rintro ((⟨b', r'⟩ | q') | k) hb
        · obtain ⟨h7, h8⟩ := hb
          simp only [Y, Sum.elim_inl] at h7 h8
          obtain ⟨rfl, h9, h10⟩ := h6 b' _ _ ((P b').vY i r') ((P b').vY j r') h7 h8
          have e := hu (.inl r') ⟨h9, h10⟩
          subst e; rfl
        · obtain ⟨h7, h8⟩ := hb
          simp only [Y, Sum.elim_inr] at h7 h8
          exact absurd ⟨by rw [← h7]; rfl, by rw [← h8]; rfl⟩ hn
        · obtain ⟨b', x1, x2, hy, v1, v2, n, p1, p2, p3⟩ := ins k hb
          obtain ⟨rfl, rfl, rfl⟩ := h6 b' _ _ v1 v2 p1 p2
          have e := hu (.inr k) ⟨hy, p3⟩
          subst e; rfl

end Glue

end Every
