import MetricDimension.FourWin

/-! From one level to the next: every state of the table wins. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

lemma e4_move : ∀ a b c : E4, a + b = c ↔ b = a + c := by decide
lemma e4_swap : ∀ a b : E4, a + (a + b) = b := by decide

section
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {P : Type} [AddCommGroup P]

/-- The set `Y` of places fits state `k`. -/
def Fit (T : Rest) (π : G →+ P × (E4 × T.R)) (c : Fin 3 → P) (o : Fin 3 → E4) (k : ℕ) (Y : Finset (G × G)) : Prop :=
  ∃ (l : Fin 3 → Finset G) (A : Fin 3 → E4 → Finset T.R), (∀ d, (l d).card ≤ 1) ∧
    (∀ d, ∀ i ∈ l d, (clas π d i).1 = c d ∧ nm k d ((clas π d i).2.1 + o d)) ∧ (∀ d r, T.small (A d r)) ∧
    ∀ x ∈ Y, ∃ d, lab (table G) d x ∈ l d ∨ ((clas π d (lab (table G) d x)).1 = c d ∧
      (kn k d ((clas π d (lab (table G) d x)).2.1 + o d) = 2 ∨ kn k d ((clas π d (lab (table G) d x)).2.1 + o d) = 1 ∧
        (clas π d (lab (table G) d x)).2.2 ∈ A d ((clas π d (lab (table G) d x)).2.1 + o d)))

/-- The change of the group of classes. -/
def push {T : Rest} (π : G →+ P × (E4 × T.R)) : G →+ (P × E4) × T.R :=
  (AddEquiv.prodAssoc.symm : P × (E4 × T.R) ≃+ (P × E4) × T.R).toAddMonoidHom.comp π

theorem states {m q0 : ℕ} (H : Rnd G m q0)
    (six : ∀ K : Finset (G × G), K.card ≤ 6 → Win (latinGraph (table G)) m (cl (latinGraph (table G)) K)) (T : Rest)
    (IH : Lvl G m q0 T) [Fintype P] [DecidableEq P] (ρ : Rot P) (π : G →+ P × (E4 × T.R)) (hπ : Function.Surjective π)
    (cQ : Fintype.card (P × (E4 × T.R)) = q0) (c : Fin 3 → P) (hc : c 0 + c 1 + c 2 = 0) (o : Fin 3 → E4) (ho : o 0 + o 1 + o 2 = 0)
    (k : ℕ) : k < 66 → ∀ Y, (k = 65 ∧ (∀ p : P, p = 0)) ∨ (k < 65 ∧ Fit T π c o k Y) → Win (latinGraph (table G)) m Y := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk Y hY
  -- what is known, in one form for all states
  obtain ⟨l, A, l1, l2, sA, kY⟩ : ∃ (l : Fin 3 → Finset G) (A : Fin 3 → E4 → Finset T.R), (∀ d, (l d).card ≤ 1) ∧
      (∀ d, ∀ i ∈ l d, (clas π d i).1 = c d ∧ nm k d ((clas π d i).2.1 + o d)) ∧ (∀ d r, T.small (A d r)) ∧
      ((k = 65 ∧ ∀ p : P, p = 0) ∨ (k < 65 ∧ ∀ x ∈ Y, ∃ d, lab (table G) d x ∈ l d ∨ ((clas π d (lab (table G) d x)).1 = c d ∧
      (kn k d ((clas π d (lab (table G) d x)).2.1 + o d) = 2 ∨ kn k d ((clas π d (lab (table G) d x)).2.1 + o d) = 1 ∧
        (clas π d (lab (table G) d x)).2.2 ∈ A d ((clas π d (lab (table G) d x)).2.1 + o d))))) := by
    rcases hY with h | ⟨h, l, A, h1, h2, h3, h4⟩
    · obtain ⟨A, hA⟩ := T.some
      exact ⟨fun _ => ∅, fun _ _ => A, by simp, by simp, fun _ _ => hA, .inl h⟩
    · exact ⟨l, A, h1, h2, h3, .inr ⟨h, h4⟩⟩
  let D : Fin 3 → P × (E4 × T.R) → E4 := fun d q => q.2.1 + o d
  let q : G × G → Fin 3 → P × (E4 × T.R) := fun x d => clas π d (lab (table G) d x)
  have hM := t_move ⟨k, hk⟩
  have hM : IsMove (sM.getD k 0) := hM
  obtain ⟨o', ho'⟩ : ∃ o', k < 65 → kn k o' (ty k 2 o') = 0 := by
    by_cases h : k < 65
    · obtain ⟨o', h'⟩ := t_free ⟨k, h⟩; exact ⟨o', fun _ => h'⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  obtain ⟨B0, V0, tr0, tB0, sV, dV, cB0⟩ := T.move hM.move (fun d => A d (ty k 2 d)) (fun d => sA d _) o'
  obtain ⟨B, V, tr, cB, hV, hB⟩ := outside ρ (Rot.four.prod T.rot) tr0 c hc (fun d => (o d, 0)) (Prod.ext ho (by simp)) cB0
  have R := H _ π hπ cQ B V tr (by rw [← cQ]; exact cB)
  have q0' : ∀ x, q x 0 + q x 1 + q x 2 = 0 := fun x => clas_zero π x
  have mW : ∀ d (y : P × (E4 × T.R)), y.2 + ((o d, 0) : E4 × T.R) ∈ (univ.filter fun x : E4 × T.R => x.1 ≠ hM.move.t 0 d ∧ x.1 ≠ hM.move.t 1 d ∧
      (x.1 = hM.move.t 2 d → x.2 ∈ V0 d)) → fr k d (D d y) ∧ (D d y = ty k 2 d → y.2.2 ∈ V0 d) := fun d y h => by
    obtain ⟨-, h0, h1, h2⟩ := mem_filter.mp h
    have h2 : D d y = ty k 2 d → y.2.2 + 0 ∈ V0 d := h2
    refine ⟨?_, fun e => by simpa using h2 e⟩
    have h0 : D d y ≠ ty k 0 d := h0
    have h1 : D d y ≠ ty k 1 d := h1
    simp [fr, h0, h1]
  -- a target with two lines that are not hit
  have view : ∀ x d, (q x d).1 = c d → (∀ e, e ≠ d → q x e ∈ V e) → ∀ e, e ≠ d → (q x e).1 = c e ∧ fr k e (D e (q x e)) ∧
      (D e (q x e) = ty k 2 e → (q x e).2.2 ∈ V0 e) := fun x d h hU e ed => by
    obtain ⟨a, b⟩ := both ρ hc (q0' x) d h (fun e ed => hV e _ (hU e ed)) e ed
    exact ⟨a, mW e _ b⟩
  have dsum : ∀ x d, D (d + 2) (q x (d + 2)) = D d (q x d) + D (d + 1) (q x (d + 1)) := fun x d => by
    have a := congrArg (fun z => z.2.1) (cyc_sum (q0' x) d)
    have a : (q x d).2.1 + (q x (d + 1)).2.1 + (q x (d + 2)).2.1 = 0 := a
    exact e4_third _ _ _ _ _ _ a (cyc_sum ho d)
  have rsum : ∀ x d, (q x (d + 2)).2.2 + (q x d).2.2 = (q x (d + 1)).2.2 := fun x d => by
    have a := congrArg (fun z => z.2.2) (cyc_sum (q0' x) d)
    have a : (q x d).2.2 + (q x (d + 1)).2.2 + (q x (d + 2)).2.2 = 0 := a
    have : (q x (d + 2)).2.2 + (q x d).2.2 = -(q x (d + 1)).2.2 := eq_neg_of_add_eq_zero_left (by rw [← a]; abel)
    rw [this, T.rot.neg]
  -- a line that is known is hit
  have hit : k < 65 → ∀ x d, (q x d).1 = c d → (kn k d (D d (q x d)) = 2 ∨ kn k d (D d (q x d)) = 1 ∧ (q x d).2.2 ∈ A d (D d (q x d))) →
      q x d ∉ V d := fun h x d h1 h2 h3 => by
    rcases hV d _ h3 with a | a
    · exact a.1 h1
    obtain ⟨a1, a2⟩ := mW d _ a.2
    obtain ⟨b1, b2⟩ := t_legal ⟨k, h⟩ d (D d (q x d)) (by rcases h2 with h2 | h2 <;> [rw [h2]; rw [h2.1]] <;> decide)
    have b1 : (fr k d (D d (q x d)) && decide (D d (q x d) ≠ ty k 2 d)) = false := b1
    have e : D d (q x d) = ty k 2 d := by rw [a1] at b1; simpa using b1
    have b3 : kn k d (D d (q x d)) = 1 := b2 e
    have b4 := (h2.resolve_left (by rw [b3]; decide)).2
    rw [e] at b4 b3
    have : d ≠ o' := fun z => by rw [z, ho' h] at b3; exact absurd b3 (by decide)
    exact disjoint_left.mp (dV d this) (a2 e) b4
  -- the line that is hit is the known line
  have known : ∀ x ∈ Y, ∀ d, (∀ e, e ≠ d → q x e ∈ V e ∧ lab (table G) e x ∉ l e) → (q x d).1 = c d ∧
      (k = 65 ∨ kn k d (D d (q x d)) ≠ 0 ∨ lab (table G) d x ∈ l d) := fun x hx d hU => by
    rcases kY with ⟨h, p0⟩ | ⟨h, kY⟩
    · exact ⟨(p0 _).trans (p0 _).symm, .inl h⟩
    · obtain ⟨e, h1⟩ := kY x hx
      by_cases ed : e = d
      · subst ed
        rcases h1 with h1 | ⟨h1, h2⟩
        · exact ⟨(l2 _ _ h1).1, .inr (.inr h1)⟩
        · refine ⟨h1, .inr (.inl ?_)⟩
          show kn k e (D e (q x e)) ≠ 0
          have h2 : kn k e (D e (q x e)) = 2 ∨ kn k e (D e (q x e)) = 1 ∧ _ := h2
          rcases h2 with h2 | h2 <;> [rw [h2]; rw [h2.1]] <;> decide
      · rcases h1 with h1 | ⟨h1, h2⟩
        · exact absurd h1 (hU e ed).2
        · exact absurd (hU e ed).1 (hit h x e h1 h2)
  -- the nested sets after the round
  have nest : ∀ (d : Fin 3) (r : T.R) (b : E4), ∃ A' : Finset T.R, T.small A' ∧ ∀ x a, (q x d).1 = c d → (∀ e, e ≠ d → q x e ∈ V e) →
      D d (q x d) = a → D (d + 1) (q x (d + 1)) = b → (q x d).2.2 = r → fl k d a b = false → (q x (d + 1)).2.2 ∈ A' := fun d r b => by
    by_cases h : b = ty k 2 (d + 1)
    · exact ⟨V0 (d + 1), sV _, fun x a h1 h2 _ h4 _ _ => (view x d h1 h2 _ (three_one d)).2.2 (h4.trans h)⟩
    · obtain ⟨A', s, hA'⟩ := T.shift _ (sV (d + 2)) r
      refine ⟨A', s, fun x a h1 h2 h3 h4 h5 h6 => (hA' _).mpr ?_⟩
      have v1 := (view x d h1 h2 _ (three_one d)).2.1
      have v2 := (view x d h1 h2 _ (three_two d)).2
      rw [dsum x d, h3, h4] at v2
      rw [h4] at v1
      have : (q x (d + 1)).2.2 + r = (q x (d + 2)).2.2 := by
        rw [← rsum x d, h5, add_assoc, T.rot.two, add_zero]
      rw [this]
      refine v2.2 ?_
      have h6 : ((fr k (d + 1) b && decide (b ≠ ty k 2 (d + 1))) && (fr k (d + 2) (a + b) && decide (a + b ≠ ty k 2 (d + 2)))) = false := h6
      rw [v1, v2.1] at h6
      simpa [h] using h6
  choose N' sN hN using nest
  have cn : ∀ x ∈ Y, ∀ d, (∀ e, e ≠ d → q x e ∈ V e ∧ lab (table G) e x ∉ l e) → ∀ t : Bool,
      (t = false → lab (table G) d x ∉ l d) → cnd k t d (D d (q x d)) (D (d + 1) (q x (d + 1))) = true := fun x hx d hU t ht => by
    obtain ⟨a, b⟩ := known x hx d hU
    have v1 := (view x d a (fun e ed => (hU e ed).1) _ (three_one d)).2.1
    have v2 := (view x d a (fun e ed => (hU e ed).1) _ (three_two d)).2.1
    rw [dsum x d] at v2
    unfold cnd
    rw [v1, v2]
    rcases b with b | b | b
    · simp [b]
    · simp [b]
    · have : t = true := by by_contra z; exact ht (by simpa using z) b
      have n := (l2 _ _ b).2
      have n : nm k d (D d (q x d)) = true := n
      simp [this, n]
  -- the end of the level
  have finish : ∀ Z : Finset (G × G), ∀ d i, (clas π d i).1 = c d → ∀ b, (∀ x ∈ Z, lab (table G) d x = i ∧ (∀ e, e ≠ d → q x e ∈ V e) ∧
      D (d + 1) (q x (d + 1)) = b ∧ fl k d (D d (clas π d i)) b = false) → Win (latinGraph (table G)) m (cl (latinGraph (table G)) Z) := fun Z d i hi b hZ => by
    let a := D d (clas π d i)
    let g : Fin 3 → E4 := fun e => if e = d then a else if e = d + 1 then b else a + b
    have gs : g 0 + g 1 + g 2 = 0 := by
      have : ∀ (a b : E4) (d : Fin 3), (if (0 : Fin 3) = d then a else if 0 = d + 1 then b else a + b) + (if (1 : Fin 3) = d then a else if 1 = d + 1 then b else a + b) +
        (if (2 : Fin 3) = d then a else if 2 = d + 1 then b else a + b) = 0 := by decide
      exact this a b d
    refine IH (P × E4) (ρ.prod Rot.four) (push π) ((AddEquiv.prodAssoc.symm : P × (E4 × T.R) ≃+ (P × E4) × T.R).surjective.comp hπ)
      (by rw [← cQ]; exact (Fintype.card_congr (Equiv.prodAssoc _ _ _))) (fun e => (c e, g e + o e)) (Prod.ext hc ?_) _
      ⟨d, i, N' d (clas π d i).2.2 b, sN _ _ _, Prod.ext hi ?_, fun x hx => ?_⟩
    · show (g 0 + o 0) + (g 1 + o 1) + (g 2 + o 2) = 0
      calc _ = (g 0 + g 1 + g 2) + (o 0 + o 1 + o 2) := by abel
        _ = 0 := by rw [gs, ho, add_zero]
    · show (clas π d i).2.1 = g d + o d
      simp only [g, if_pos]; exact ((e4_shift _ _ _).mp rfl)
    · obtain ⟨z, hz, e, he⟩ := cl_line hx
      obtain ⟨z1, z2, z3, z4⟩ := hZ z hz
      have qd : q z d = clas π d i := by show clas π d (lab (table G) d z) = _; rw [z1]
      have h1 : (q z d).1 = c d := by rw [qd]; exact hi
      have n := hN d (clas π d i).2.2 b z _ h1 z2 rfl z3 (by rw [qd]) (by rw [qd]; exact z4)
      rcases three_cov d e with rfl | rfl | rfl
      · exact .inl (he.trans z1)
      · refine .inr (.inl ?_)
        rw [he]
        refine ⟨Prod.ext (view z d h1 z2 _ (three_one d)).1 ?_, n⟩
        show (q z (d + 1)).2.1 = g (d + 1) + o (d + 1)
        simp only [g, if_neg (three_one d), if_pos]
        exact (e4_shift _ _ _).mp z3
      · refine .inr (.inr ?_)
        rw [he]
        refine ⟨Prod.ext (view z d h1 z2 _ (three_two d)).1 ?_, ?_⟩
        · show (q z (d + 2)).2.1 = g (d + 2) + o (d + 2)
          have : d + 2 ≠ d + 1 := by clear * -; revert d; decide
          simp only [g, if_neg (three_two d), if_neg this]
          refine (e4_shift _ _ _).mp ?_
          have := dsum z d
          rw [z3, qd] at this; exact this
        · show (q z (d + 2)).2.2 + (clas π d i).2.2 ∈ _
          rw [← qd, rsum z d, qd]; exact n
  have inj3 : ∀ a b : E4, a + b = b → a = 0 := by decide
  refine round_win table_latin R six Y l l1 (fun Z ZY a => ?_) (fun Z ZY d i a => ?_) fun Z ZY p pB a => ?_
  · -- no line is hit
    rcases kY with ⟨h, p0⟩ | ⟨h, kY⟩
    swap
    · refine win_empty fun x hx => ?_
      obtain ⟨d, h1 | ⟨h1, h2⟩⟩ := kY x (ZY hx)
      · exact (a x hx d).2 h1
      · exact hit h x d h1 h2 (a x hx d).1
    · subst h
      obtain ⟨n1, n2⟩ := t_zero
      refine ih _ n1 (by omega) _ (.inr ⟨n1, fun _ => ∅, fun d _ => V0 d, by simp, by simp, fun d _ => sV d, fun x hx => ?_⟩)
      obtain ⟨z, hz, d, he⟩ := cl_line hx
      have v : ∀ e, fr 65 e (D e (q z e)) ∧ (D e (q z e) = ty 65 2 e → (q z e).2.2 ∈ V0 e) := fun e => by
        rcases hV e _ (a z hz e).1 with b | b
        · exact absurd ((p0 _).trans (p0 _).symm) b.1
        · exact mW e _ b.2
      have v2 := (v 2).1
      have s2 : D 2 (q z 2) = D 0 (q z 0) + D 1 (q z 1) := dsum z 0
      rw [s2] at v2
      have t := n2 _ _ (v 0).1 (v 1).1 v2 d
      have e : (![D 0 (q z 0), D 1 (q z 1), D 0 (q z 0) + D 1 (q z 1)] : Fin 3 → E4) d = D d (q z d) := by
        fin_cases d
        · rfl
        · rfl
        · exact s2.symm
      rw [e] at t
      refine ⟨d, .inr ?_⟩
      rw [he]
      exact ⟨(p0 _).trans (p0 _).symm, t.imp id fun t => ⟨t.1, (v d).2 t.2⟩⟩
  · -- a heavy line
    by_cases em : Z.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp em]
      exact win_empty fun x hx => absurd hx (notMem_empty x)
    obtain ⟨z0, hz0⟩ := em
    have qd : ∀ z ∈ Z, q z d = clas π d i := fun z hz => by show clas π d (lab (table G) d z) = _; rw [(a z hz).1]
    have hi : (clas π d i).1 = c d := by rw [← qd z0 hz0]; exact (known z0 (ZY hz0) d (a z0 hz0).2).1
    have cz : ∀ z ∈ Z, cnd k true d (D d (clas π d i)) (D (d + 1) (q z (d + 1))) := fun z hz => by
      have := cn z (ZY hz) d (a z hz).2 true (by simp)
      rwa [qd z hz] at this
    rcases t_heavy ⟨k, hk⟩ d (D d (clas π d i)) with ⟨-, t⟩ | ⟨n1, t⟩
    · refine finish Z d i hi (D (d + 1) (q z0 (d + 1))) fun x hx => ⟨(a x hx).1, fun e ed => ((a x hx).2 e ed).1, ?_, ?_⟩
      · exact (t _ _ (cz x hx) (cz z0 hz0)).1
      · exact (t _ _ (cz z0 hz0) (cz z0 hz0)).2
    · have n1 : nx k (4 * d.val + Fin.val (n := 4) (D d (clas π d i))) < k := n1
      set j := nx k (4 * d.val + Fin.val (n := 4) (D d (clas π d i)))
      choose Sh sSh hSh using fun b => T.shift _ (sN d (clas π d i).2.2 b) (clas π d i).2.2
      refine ih j n1 (by omega) _ (.inr ⟨by omega, fun e => if e = d then {i} else ∅,
        fun e r => if e = d + 1 then N' d (clas π d i).2.2 r else Sh (D d (clas π d i) + r), fun e => by dsimp only; split_ifs <;> simp,
        fun e i' hi' => ?_, fun e r => by dsimp only; split_ifs <;> [exact sN _ _ _; exact sSh _], fun x hx => ?_⟩)
      · dsimp only at hi'
        split_ifs at hi' with ed
        · rw [mem_singleton.mp hi', ed]; exact ⟨hi, (t _ (cz z0 hz0)).1⟩
        · exact absurd hi' (notMem_empty _)
      · obtain ⟨z, hz, e, he⟩ := cl_line hx
        have hU : ∀ e, e ≠ d → q z e ∈ V e := fun e ed => ((a z hz).2 e ed).1
        have h1 : (q z d).1 = c d := by rw [qd z hz]; exact hi
        obtain ⟨-, t1, t2⟩ := t _ (cz z hz)
        have n : fl k d (D d (clas π d i)) (D (d + 1) (q z (d + 1))) = false → (q z (d + 1)).2.2 ∈ N' d (clas π d i).2.2 (D (d + 1) (q z (d + 1))) :=
          fun f => hN d (clas π d i).2.2 _ z _ h1 hU rfl rfl (by rw [qd z hz]) (by rw [qd z hz]; exact f)
        rcases three_cov d e with rfl | rfl | rfl
        · refine ⟨e, .inl ?_⟩
          dsimp only
          rw [if_pos rfl, mem_singleton, he]; exact (a z hz).1
        · refine ⟨d + 1, .inr ?_⟩
          rw [he]
          refine ⟨(view z d h1 hU _ (three_one d)).1, t1.imp id fun t1 => ⟨t1.1, ?_⟩⟩
          dsimp only
          rw [if_pos rfl]; exact n t1.2
        · refine ⟨d + 2, .inr ?_⟩
          rw [he]
          have s2 := dsum z d
          rw [qd z hz] at s2
          refine ⟨(view z d h1 hU _ (three_two d)).1, ?_⟩
          show kn j (d + 2) (D (d + 2) (q z (d + 2))) = 2 ∨ kn j (d + 2) (D (d + 2) (q z (d + 2))) = 1 ∧ (q z (d + 2)).2.2 ∈
            (if d + 2 = d + 1 then N' d (clas π d i).2.2 (D (d + 2) (q z (d + 2))) else Sh (D d (clas π d i) + D (d + 2) (q z (d + 2))))
          rw [s2]
          refine t2.imp id fun t2 => ⟨t2.1, ?_⟩
          have ne : d + 2 ≠ d + 1 := by clear * -; revert d; decide
          rw [if_neg ne, hSh, e4_swap]
          have := rsum z d
          rw [qd z hz] at this
          rw [this]; exact n t2.2
  · -- a line with one probe
    let τ : Fin 3 → P × (E4 × T.R) := fun e => clas π e (lab (table G) e p)
    have hU : ∀ z ∈ Z, ∃ d, lab (table G) d z = lab (table G) d p ∧ lab (table G) d z ∉ l d ∧ q z d = τ d ∧
        (∀ e, e ≠ d → q z e ∈ V e ∧ lab (table G) e z ∉ l e) := fun z hz => by
      obtain ⟨d, a1, a2, a3⟩ := a z hz
      exact ⟨d, a1, by rw [a1]; exact a2, by show clas π d (lab (table G) d z) = _; rw [a1], a3⟩
    rcases hB τ pB with b | ⟨s, hs, b⟩
    · refine win_empty fun x hx => ?_
      obtain ⟨d, -, -, a3, a4⟩ := hU x hx
      exact b d (by rw [← a3]; exact (known x (ZY hx) d a4).1)
    obtain ⟨i, hi⟩ := tB0 s hs
    have dt : ∀ d, D d (τ d) = ty k i d := fun d => by
      have := congrArg Prod.fst (b d).2
      have this : D d (τ d) = (s d).1 := this
      rw [this]; exact hi d
    have cz : ∀ z ∈ Z, ∃ d, lab (table G) d z = lab (table G) d p ∧ q z d = τ d ∧ (∀ e, e ≠ d → q z e ∈ V e) ∧
        cnd k false d (ty k i d) (D (d + 1) (q z (d + 1))) := fun z hz => by
      obtain ⟨d, a1, a2, a3, a4⟩ := hU z hz
      have := cn z (ZY hz) d a4 false fun _ => a2
      rw [a3, dt] at this
      exact ⟨d, a1, a3, fun e ed => (a4 e ed).1, this⟩
    by_cases em : Z.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp em]
      exact win_empty fun x hx => absurd hx (notMem_empty x)
    obtain ⟨z0, hz0⟩ := em
    rcases t_light ⟨k, hk⟩ i with ⟨-, t⟩ | ⟨n1, t⟩
    · obtain ⟨d, y1, y2, y3, y4⟩ := cz z0 hz0
      refine finish Z d (lab (table G) d p) (b d).1 (D (d + 1) (q z0 (d + 1))) fun x hx => ?_
      obtain ⟨d', x1, x2, x3, x4⟩ := cz x hx
      obtain ⟨rfl, e2, e3⟩ := t _ _ _ _ x4 y4
      refine ⟨x1, x3, e2, ?_⟩
      have := (t _ _ _ _ y4 y4).2.2
      rw [← dt] at this; exact this
    · have n1 : nx k (12 + i.val) < k := n1
      set j := nx k (12 + i.val)
      choose Sh sSh hSh using fun d b => T.shift _ (sN d (τ d).2.2 b) (τ d).2.2
      have e1 : ∀ d : Fin 3, d + 1 + 2 = d := by decide
      have e2 : ∀ d : Fin 3, d + 2 + 1 = d := by decide
      have e3 : ∀ d : Fin 3, d + 2 + 2 = d + 1 := by decide
      refine ih j n1 (by omega) _ (.inr ⟨by omega, fun e => if nm j e (ty k i e) then {lab (table G) e p} else ∅,
        fun e r => if cnd k false (e + 2) (ty k i (e + 2)) r then N' (e + 2) (τ (e + 2)).2.2 r else Sh (e + 1) (ty k i (e + 1) + r),
        fun e => by dsimp only; split_ifs <;> simp, fun e i' hi' => ?_,
        fun e r => by dsimp only; split_ifs <;> [exact sN _ _ _; exact sSh _ _], fun x hx => ?_⟩)
      · dsimp only at hi'
        split_ifs at hi' with ed
        · rw [mem_singleton.mp hi']
          refine ⟨(b e).1, ?_⟩
          show nm j e (D e (τ e)) = true
          rw [dt]; exact ed
        · exact absurd hi' (notMem_empty _)
      · obtain ⟨z, hz, e, he⟩ := cl_line hx
        obtain ⟨d, z1, z2, z3, z4⟩ := cz z hz
        have h1 : (q z d).1 = c d := by rw [z2]; exact (b d).1
        obtain ⟨t0, t1, t2⟩ := t _ _ z4
        have n : fl k d (ty k i d) (D (d + 1) (q z (d + 1))) = false → (q z (d + 1)).2.2 ∈ N' d (τ d).2.2 (D (d + 1) (q z (d + 1))) :=
          fun f => hN d (τ d).2.2 _ z _ h1 z3 rfl rfl (by rw [z2]) (by rw [z2, dt]; exact f)
        rcases three_cov d e with rfl | rfl | rfl
        · refine ⟨e, .inl ?_⟩
          have t0 : nm j e (ty k i e) = true := t0
          dsimp only
          rw [if_pos t0, mem_singleton, he]; exact z1
        · refine ⟨d + 1, .inr ?_⟩
          rw [he]
          refine ⟨(view z d h1 z3 _ (three_one d)).1, t1.imp id fun t1 => ⟨t1.1, ?_⟩⟩
          show _ ∈ (if cnd k false (d + 1 + 2) (ty k i (d + 1 + 2)) (D (d + 1) (q z (d + 1))) then _ else _)
          rw [e1, if_pos z4]; exact n t1.2.1
        · refine ⟨d + 2, .inr ?_⟩
          rw [he]
          have s2 := dsum z d
          rw [z2, dt] at s2
          refine ⟨(view z d h1 z3 _ (three_two d)).1, ?_⟩
          show kn j (d + 2) (D (d + 2) (q z (d + 2))) = 2 ∨ kn j (d + 2) (D (d + 2) (q z (d + 2))) = 1 ∧ (q z (d + 2)).2.2 ∈
            (if cnd k false (d + 2 + 2) (ty k i (d + 2 + 2)) (D (d + 2) (q z (d + 2))) then _ else
              Sh (d + 2 + 1) (ty k i (d + 2 + 1) + D (d + 2) (q z (d + 2))))
          rw [s2]
          refine t2.imp id fun t2 => ⟨t2.1, ?_⟩
          have ng : ¬ cnd k false (d + 2 + 2) (ty k i (d + 2 + 2)) (ty k i d + D (d + 1) (q z (d + 1))) := fun h => by
            rw [e3] at h; exact t2.2.2 _ h rfl
          rw [if_neg ng, e2, hSh, e4_swap]
          have := rsum z d
          rw [z2] at this
          rw [this]; exact n t2.2.1

end

end MetricDimension
