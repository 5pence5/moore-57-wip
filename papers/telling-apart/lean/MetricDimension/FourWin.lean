import MetricDimension.FourTable

/-! Elementary abelian 2-groups: the table of states wins, by induction on the number of levels. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

lemma e4_shift : ∀ x a b : E4, x + a = b ↔ x = b + a := by decide
lemma e4_full : ∀ a b c : E4, a ≠ b → a ≠ c → b ≠ c → ∃ f, ∀ x, (x ≠ a ∧ x ≠ b ∧ x ≠ c) ↔ x = f := by decide
lemma e4_third : ∀ a b c p q r : E4, a + b + c = 0 → p + q + r = 0 → c + r = (a + p) + (b + q) := by decide +kernel

def e1 : E4 := (1 : Fin 4)
lemma e4_ne : (0 : E4) ≠ e1 := by decide

/-- One more level. -/
def Rest.next (T : Rest) : Rest where
  R := E4 × T.R
  grp := inferInstance
  fin := inferInstance
  dec := inferInstance
  rot := Rot.four.prod T.rot
  small A := ∃ a b A', a ≠ b ∧ T.small A' ∧ ∀ x : E4 × T.R, x ∈ A ↔ x.1 = a ∨ (x.1 = b ∧ x.2 ∈ A')
  some := by
    obtain ⟨A, hA⟩ := T.some
    exact ⟨univ.filter fun x => x.1 = 0 ∨ (x.1 = e1 ∧ x.2 ∈ A), 0, e1, A, e4_ne, hA, fun x => by simp⟩
  shift := by
    rintro A ⟨a, b, A', ab, sA, hA⟩ ⟨α, r⟩
    obtain ⟨A'', s, h⟩ := T.shift A' sA r
    refine ⟨univ.filter fun x => x + (α, r) ∈ A, ⟨a + α, b + α, A'', fun e => ab (add_right_cancel e), s, fun x => ?_⟩, fun x => by simp⟩
    rw [mem_filter, hA, h]
    show _ ∧ (x.1 + α = a ∨ (x.1 + α = b ∧ x.2 + r ∈ A')) ↔ _
    rw [e4_shift, e4_shift]; simp
  trans := by
    intro A hA o
    choose a b A' ab sA mA using hA
    obtain ⟨i, h1, h2, h3⟩ := t_cover o _ _ _ _ (ab (o + 1)) (ab (o + 2))
    obtain ⟨B, V, tr, -, sV, dV, cB⟩ := T.move h1.move A' sA o
    refine ⟨B, _, tr, fun d => ?_, fun d hd => ?_, cB⟩
    · have M := h1.move.dif d
      obtain ⟨f, hf⟩ := e4_full _ _ _ (fun e => absurd (M 0 1 e) (by decide)) (fun e => absurd (M 0 2 e) (by decide))
        (fun e => absurd (M 1 2 e) (by decide))
      refine ⟨f, h1.move.t 2 d, V d, fun e => ?_, sV d, fun x => ?_⟩
      · exact ((hf f).mpr rfl).2.2 e
      · rw [mem_filter, ← hf]
        by_cases q : x.1 = h1.move.t 2 d
        · have q0 : x.1 ≠ h1.move.t 0 d := fun e => absurd (M 0 2 (e.symm.trans q)) (by decide)
          have q1 : x.1 ≠ h1.move.t 1 d := fun e => absurd (M 1 2 (e.symm.trans q)) (by decide)
          simp [q, q ▸ q0, q ▸ q1]
        · simp [q]
    · have ap : apart (cv i) d (a d) (b d) := by
        rcases three_cov o d with e | e | e
        · exact absurd e hd
        · rw [e]; exact h2
        · rw [e]; exact h3
      have gen : ∀ x a b t0 t1 t2 : E4, (((a = t0 ∨ a = t1) ∧ (b = t0 ∨ b = t1 ∨ b = t2))) → t0 ≠ t2 → t1 ≠ t2 → x ≠ t0 → x ≠ t1 →
          (x = a ∨ x = b) → x = b ∧ x = t2 := by
        rintro x a b t0 t1 t2 ⟨h, k⟩ _ _ n0 n1 (e | e)
        · rcases h with h | h
          · exact absurd (e.trans h) n0
          · exact absurd (e.trans h) n1
        · rcases k with k | k | k
          · exact absurd (e.trans k) n0
          · exact absurd (e.trans k) n1
          · exact ⟨e, e.trans k⟩
      have M := h1.move.dif d
      refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨_, n0, n1, n2⟩ := mem_filter.mp hx
      have hx' := (mA d x).mp hx'
      have ap' : (a d = dig (cv i) 0 d ∨ a d = dig (cv i) 1 d) ∧ (b d = dig (cv i) 0 d ∨ b d = dig (cv i) 1 d ∨ b d = dig (cv i) 2 d) := by
        simpa [apart, or_assoc] using ap
      obtain ⟨k1, k2⟩ := gen x.1 _ _ _ _ _ ap' (fun e => absurd (M 0 2 e) (by decide)) (fun e => absurd (M 1 2 e) (by decide)) n0 n1
        (hx'.imp id fun z => z.1)
      have i1 := n2 k2
      have i2 : x.2 ∈ A' d := by
        rcases hx' with z | z
        · exact absurd (z.symm.trans k1) (ab d)
        · exact z.2
      exact disjoint_left.mp (dV d hd) i1 i2

/-- No level. -/
def Rest.nil : Rest where
  R := PUnit
  grp := inferInstance
  fin := inferInstance
  dec := inferInstance
  rot := Rot.unit
  small A := A = ∅
  some := ⟨∅, rfl⟩
  shift A hA a := ⟨∅, rfl, by simp [hA]⟩
  trans A hA o := ⟨{fun _ => 0}, fun _ => ∅, ⟨by simp, by simp, fun d r _ => ⟨_, mem_singleton_self _, rfl⟩⟩, by simp, by simp, by simp⟩

def levels : ℕ → Rest
  | 0 => .nil
  | n + 1 => (levels n).next

lemma card_levels (n : ℕ) : Fintype.card (levels n).R = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : Fintype.card (levels (n + 1)).R = Fintype.card (E4 × (levels n).R) := rfl
    rw [this, Fintype.card_prod, ih, pow_succ, mul_comm]; rfl

section
variable {P Y : Type} [AddCommGroup P] [Fintype P] [DecidableEq P] [AddCommGroup Y] [Fintype Y] [DecidableEq Y]

/-- Lines outside a coset of `Y` are left out so that a cell with one line in the coset has another
line that is hit. Inside, the given set is used. -/
lemma outside (ρ : Rot P) (τ : Rot Y) {B : Finset (Fin 3 → Y)} {W : Fin 3 → Finset Y} (tr : Trans B W) (c : Fin 3 → P)
    (hc : c 0 + c 1 + c 2 = 0) (o : Fin 3 → Y) (ho : o 0 + o 1 + o 2 = 0) (cB : 3 * B.card ≤ 2 * Fintype.card Y + 1) :
    ∃ (B' : Finset (Fin 3 → P × Y)) (V : Fin 3 → Finset (P × Y)), Trans B' V ∧ 3 * B'.card ≤ 2 * Fintype.card (P × Y) + 1 ∧
      (∀ d, ∀ q ∈ V d, (q.1 ≠ c d ∧ ρ.key (q.1 - c d) = ⟨d.val, by omega⟩) ∨ (q.1 = c d ∧ q.2 + o d ∈ W d)) ∧
      ∀ t ∈ B', (∀ d, (t d).1 ≠ c d) ∨ ∃ s ∈ B, ∀ d, (t d).1 = c d ∧ (t d).2 + o d = s d := by
  let X := (univ.filter fun x => ρ.key x ≠ 3 ∧ ρ.key x ≠ 0) ×ˢ (univ : Finset Y)
  let f : P × Y → Fin 3 → P × Y := fun u d => (c d + ρ.r d u.1, τ.r d u.2)
  let g : (Fin 3 → Y) → Fin 3 → P × Y := fun s d => (c d, s d + o d)
  have nz : ∀ u ∈ X, u.1 ≠ 0 := fun u hu e => (mem_filter.mp (mem_product.mp hu).1).2.1 ((ρ.key_zero _).mpr e)
  have fo : ∀ u ∈ X, ∀ d, (f u d).1 ≠ c d := fun u hu d e => nz u hu ((ρ.r_zero d).mp (by simpa [f] using e))
  have back : ∀ y : Y, ∀ d, y + o d + o d = y := fun y d => by rw [add_assoc, τ.two, add_zero]
  refine ⟨X.image f ∪ B.image g, fun d => univ.filter fun q => (q.1 ≠ c d ∧ ρ.key (q.1 - c d) = ⟨d.val, by omega⟩) ∨ (q.1 = c d ∧ q.2 + o d ∈ W d),
    ⟨fun t ht => ?_, fun d t ht t' ht' e => ?_, fun d q hq => ?_⟩, ?_, fun d q hq => (mem_filter.mp hq).2, fun t ht => ?_⟩
  · rcases mem_union.mp ht with h | h
    · obtain ⟨u, _, rfl⟩ := mem_image.mp h
      refine Prod.ext ?_ (τ.r_sum u.2)
      show (c 0 + ρ.r 0 u.1) + (c 1 + ρ.r 1 u.1) + (c 2 + ρ.r 2 u.1) = 0
      calc _ = (c 0 + c 1 + c 2) + (ρ.r 0 u.1 + ρ.r 1 u.1 + ρ.r 2 u.1) := by abel
        _ = 0 := by rw [hc, ρ.r_sum, add_zero]
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp h
      refine Prod.ext hc ?_
      show (s 0 + o 0) + (s 1 + o 1) + (s 2 + o 2) = 0
      calc _ = (s 0 + s 1 + s 2) + (o 0 + o 1 + o 2) := by abel
        _ = 0 := by rw [ho, tr.sum s hs, add_zero]
  · rcases mem_union.mp ht with h | h <;> rcases mem_union.mp ht' with h' | h' <;> obtain ⟨u, hu, rfl⟩ := mem_image.mp h <;>
      obtain ⟨u', hu', rfl⟩ := mem_image.mp h'
    · have e1 : u.1 = u'.1 := ρ.r_inj d (add_left_cancel (congrArg Prod.fst e))
      have e2 : u.2 = u'.2 := τ.r_inj d (congrArg Prod.snd e)
      rw [Prod.ext e1 e2]
    · exact absurd (congrArg Prod.fst e) (fo u hu d)
    · exact absurd (congrArg Prod.fst e).symm (fo u' hu' d)
    · rw [tr.inj d u hu u' hu' (add_right_cancel (congrArg Prod.snd e))]
  · have hq : ¬ ((q.1 ≠ c d ∧ ρ.key (q.1 - c d) = ⟨d.val, by omega⟩) ∨ (q.1 = c d ∧ q.2 + o d ∈ W d)) := fun h =>
      hq (mem_filter.mpr ⟨mem_univ _, h⟩)
    by_cases k : q.1 = c d
    · obtain ⟨s, hs, e⟩ := tr.cov d (q.2 + o d) fun h => hq (.inr ⟨k, h⟩)
      refine ⟨g s, mem_union_right _ (mem_image_of_mem _ hs), Prod.ext k.symm ?_⟩
      show s d + o d = q.2
      rw [e, back]
    · obtain ⟨x, hx⟩ := ρ.r_surj d (q.1 - c d)
      obtain ⟨y, hy⟩ := τ.r_surj d q.2
      have x0 : x ≠ 0 := fun h => k (sub_eq_zero.mp (by rw [← hx, (ρ.r_zero d).mpr h]))
      refine ⟨f (x, y), mem_union_left _ (mem_image_of_mem _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun h => x0 ((ρ.key_zero x).mp h),
        ρ.key_r d x0 fun h => hq (.inl ⟨k, by rw [← hx]; exact h⟩)⟩, mem_univ _⟩)), Prod.ext ?_ hy⟩
      show c d + ρ.r d x = q.1
      rw [hx]; abel
  · have a1 : (X.image f ∪ B.image g).card ≤ X.card + B.card := (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    have a2 := ρ.card_keys
    have a3 : X.card = (univ.filter fun x => ρ.key x ≠ 3 ∧ ρ.key x ≠ 0).card * Fintype.card Y := by rw [card_product, card_univ]
    rw [Fintype.card_prod]
    have a4 : 3 * X.card + 2 * Fintype.card Y = 2 * (Fintype.card P * Fintype.card Y) := by rw [a3, ← mul_assoc, ← mul_assoc, ← a2]; ring
    omega
  · rcases mem_union.mp ht with h | h
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h; exact .inl (fo u hu)
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp h; exact .inr ⟨s, hs, fun d => ⟨rfl, back _ _⟩⟩

end

lemma cyc_sum {A : Type} [AddCommGroup A] {f : Fin 3 → A} (h : f 0 + f 1 + f 2 = 0) (d : Fin 3) : f d + f (d + 1) + f (d + 2) = 0 := by
  rw [← h]; fin_cases d
  · rfl
  · show f 1 + f 2 + f 0 = _; abel
  · show f 2 + f 0 + f 1 = _; abel

section
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Rounds from partial transversals in quotients of order `q0`. -/
def Rnd (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (m q0 : ℕ) : Prop :=
  ∀ (Q : Type) [AddCommGroup Q] [Fintype Q] [DecidableEq Q] (π : G →+ Q), Function.Surjective π → Fintype.card Q = q0 →
    ∀ (B : Finset (Fin 3 → Q)) (V : Fin 3 → Finset Q), Trans B V → 3 * B.card ≤ 2 * q0 + 1 →
      Round (table G) m (clas π) (fun d => {r | r ∈ V d}) B

/-- The target is on a known line, or another line of it is in a nested set. -/
def Entry (T : Rest) {P : Type} [AddCommGroup P] (π : G →+ P × T.R) (c : Fin 3 → P) (Y : Finset (G × G)) : Prop :=
  ∃ (d : Fin 3) (i : G) (A : Finset T.R), T.small A ∧ (clas π d i).1 = c d ∧ ∀ x ∈ Y, lab (table G) d x = i ∨
    ((clas π (d + 1) (lab (table G) (d + 1) x)).1 = c (d + 1) ∧ (clas π (d + 1) (lab (table G) (d + 1) x)).2 ∈ A) ∨
    ((clas π (d + 2) (lab (table G) (d + 2) x)).1 = c (d + 2) ∧ (clas π (d + 2) (lab (table G) (d + 2) x)).2 + (clas π d i).2 ∈ A)

def Lvl (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (m q0 : ℕ) (T : Rest) : Prop :=
  ∀ (P : Type) [AddCommGroup P] [Fintype P] [DecidableEq P] (_ : Rot P) (π : G →+ P × T.R), Function.Surjective π →
    Fintype.card (P × T.R) = q0 → ∀ c : Fin 3 → P, c 0 + c 1 + c 2 = 0 → ∀ Y, Entry T π c Y → Win (latinGraph (table G)) m Y

/-- If one line is in the coset and the other two are not hit, these are in the coset too. -/
lemma both {P Y : Type} [AddCommGroup P] [AddCommGroup Y] (ρ : Rot P) {c : Fin 3 → P} (hc : c 0 + c 1 + c 2 = 0) {q : Fin 3 → P × Y}
    (hq : q 0 + q 1 + q 2 = 0) {W : Fin 3 → Finset Y} {o : Fin 3 → Y} (d : Fin 3) (h : (q d).1 = c d)
    (hU : ∀ e, e ≠ d → ((q e).1 ≠ c e ∧ ρ.key ((q e).1 - c e) = ⟨e.val, by omega⟩) ∨ ((q e).1 = c e ∧ (q e).2 + o e ∈ W e)) :
    ∀ e, e ≠ d → (q e).1 = c e ∧ (q e).2 + o e ∈ W e := by
  have s := congrArg Prod.fst (cyc_sum hq d)
  have s : (q d).1 + (q (d + 1)).1 + (q (d + 2)).1 = 0 := s
  have t := cyc_sum hc d
  have z : (q (d + 1)).1 - c (d + 1) = (q (d + 2)).1 - c (d + 2) := by
    rw [← ρ.neg ((q (d + 2)).1 - c (d + 2)), h] at *
    have : ((q (d + 1)).1 - c (d + 1)) + ((q (d + 2)).1 - c (d + 2)) = 0 := by
      calc _ = (c d + (q (d + 1)).1 + (q (d + 2)).1) - (c d + c (d + 1) + c (d + 2)) := by abel
        _ = 0 := by rw [s, t, sub_zero]
    exact eq_neg_of_add_eq_zero_left this
  have h1 := hU _ (three_one d)
  have h2 := hU _ (three_two d)
  have ne : ((d + 1 : Fin 3) : ℕ) ≠ ((d + 2 : Fin 3) : ℕ) := by clear * -; revert d; decide
  rcases h1 with a | a <;> rcases h2 with b | b
  · have := a.2.symm.trans ((congrArg ρ.key z).trans b.2)
    exact absurd (congrArg Fin.val this) ne
  · exact absurd (sub_eq_zero.mp (by rw [z, sub_eq_zero]; exact b.1)) a.1
  · exact absurd (sub_eq_zero.mp (by rw [← z, sub_eq_zero]; exact a.1)) b.1
  · intro e ed
    rcases three_cov d e with rfl | rfl | rfl
    · exact absurd rfl ed
    · exact a
    · exact b

lemma clas_zero {Q : Type} [AddCommGroup Q] (π : G →+ Q) (x : G × G) :
    clas π 0 (lab (table G) 0 x) + clas π 1 (lab (table G) 1 x) + clas π 2 (lab (table G) 2 x) = 0 := by
  have := clas_sum π x 0
  have e : clas π 1 (lab (table G) 1 x) + clas π 2 (lab (table G) 2 x) = -clas π 0 (lab (table G) 0 x) := this
  rw [add_assoc, e, add_neg_cancel]

/-- The last level: only the line is known. -/
theorem lvl_nil {m q0 : ℕ} (H : Rnd G m q0)
    (six : ∀ K : Finset (G × G), K.card ≤ 6 → Win (latinGraph (table G)) m (cl (latinGraph (table G)) K)) : Lvl G m q0 .nil := by
  intro P _ _ _ ρ π hπ cQ c hc Y ⟨d, i, A, sA, hi, hY⟩
  have sA : A = ∅ := sA
  have hY : ∀ x ∈ Y, lab (table G) d x = i := fun x hx => by
    rcases hY x hx with h | h | h
    · exact h
    · rw [sA] at h; exact absurd h.2 (notMem_empty _)
    · rw [sA] at h; exact absurd h.2 (notMem_empty _)
  have tr : Trans (R := PUnit) {fun _ => 0} fun _ => ∅ := ⟨by simp, by simp, fun d r _ => ⟨_, mem_singleton_self _, rfl⟩⟩
  obtain ⟨B, V, tr', cB, hV, -⟩ := outside ρ Rot.unit tr c hc (fun _ => 0) (by simp) (by simp)
  have R := H _ π hπ cQ B V tr' (by rw [← cQ]; exact cB)
  have no : ∀ x ∈ Y, (∀ e, e ≠ d → clas π e (lab (table G) e x) ∈ V e) → False := fun x hx h => by
    have := both ρ hc (q := fun e => clas π e (lab (table G) e x)) (clas_zero π x) d (by show (clas π d _).1 = _; rw [hY x hx]; exact hi)
      (fun e ed => hV e _ (h e ed)) (d + 1) (three_one d)
    exact absurd this.2 (notMem_empty _)
  refine round_win table_latin R six Y (fun e => if e = d then {i} else ∅) (fun e => by beta_reduce; split_ifs <;> simp)
    (fun Z ZY a => win_empty fun x hx => no x (ZY hx) fun e _ => (a x hx e).1)
    (fun Z ZY e j a => win_empty fun x hx => ?_) fun Z ZY p _ a => win_empty fun x hx => ?_
  · by_cases ed : e = d
    · subst ed; exact no x (ZY hx) fun f fe => ((a x hx).2 f fe).1
    · have := ((a x hx).2 d (Ne.symm ed)).2
      simp [hY x (ZY hx)] at this
  · obtain ⟨e, a1, a2, a3⟩ := a x hx
    by_cases ed : e = d
    · subst ed; rw [← a1, hY x (ZY hx)] at a2; simp at a2
    · have := (a3 d (Ne.symm ed)).2
      simp [hY x (ZY hx)] at this

end

end MetricDimension
