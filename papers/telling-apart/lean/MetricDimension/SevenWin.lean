import MetricDimension.SevenTable

/-! The strategy for a quotient of order 7. -/

open Finset

namespace MetricDimension

section
variable {I : Type} [Fintype I] [DecidableEq I] {L : I → I → I} {M : ℕ}

/-- More knowledge is better. -/
lemma WinK.mono {C : Type} {c : Fin 3 → I → C} {s s' : Know C} (h : WinK L M c s') (hK : ∀ d r, s.K d r → s'.K d r)
    (hN : ∀ d r, s.N d r → s'.N d r) : WinK L M c s := fun Y ⟨l, l1, l2, hY⟩ =>
  h Y ⟨l, l1, fun d i hi => hN _ _ (l2 d i hi), fun x hx => (hY x hx).imp fun d k => k.imp (hK _ _) id⟩

variable {q : Fin 3 → I → ZMod 7}

namespace Seven

/-- The state with number `c`. -/
def stt (c : ℕ) : Know (ZMod 7) := ⟨fun d r => kn c d r, fun d r => nm c d r⟩

set_option maxRecDepth 100000 in
lemma t_un : ∀ i : Fin 64, ∀ d : Fin 3, ∀ j : Fin 3, un i d (((ent i (6 + d.val) + 2 : ℕ) : ZMod 7) - ((j.val : ℕ) : ZMod 7)) := by decide +kernel

lemma hits_seven (s : ℕ) (h : 2 ≤ s % 7) : ∃ (S : ℤ) (P : _), Hits 7 4 S P ∧ (7 : ℤ) ∣ s + 6 + S := by
  have h1 := hits_one_odd 2 0 (by omega)
  have h2 := hits_one_odd 2 1 (by omega)
  have h3 := hits_one_even 2 1 (by omega) (by omega)
  norm_num at h1 h2 h3
  have h4 := h1.reflect
  have h5 := h2.reflect
  norm_num at h4 h5
  have : s % 7 = 2 ∨ s % 7 = 3 ∨ s % 7 = 4 ∨ s % 7 = 5 ∨ s % 7 = 6 := by omega
  rcases this with h | h | h | h | h
  · exact ⟨_, _, h2, by omega⟩
  · exact ⟨_, _, h4, by omega⟩
  · exact ⟨_, _, h3, by omega⟩
  · exact ⟨_, _, h1, by omega⟩
  · exact ⟨_, _, h5, by omega⟩

lemma TK_1 {p : ℕ} {d : Fin 3} {x a r : ZMod p} {n : ℤ} (h : ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ r = a + i) : TK d x a n (d + 1) r := by
  rw [TK, at3_1]; exact h
lemma TK_2 {p : ℕ} {d : Fin 3} {x a r : ZMod p} {n : ℤ} (h : ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ r = -x - a - i) : TK d x a n (d + 2) r := by
  rw [TK, at3_2]; exact h
lemma TN_0 {p : ℕ} {d : Fin 3} {x r : ZMod p} (h : r = x) : TN d x d r := by rw [TN, at3_0]; exact h

lemma zz (a : ZMod 7) : a = a + ((0 : ℤ) : ZMod 7) ∧ a + 1 = a + ((1 : ℤ) : ZMod 7) ∧ a = a - ((0 : ℤ) : ZMod 7) ∧ a - 1 = a - ((1 : ℤ) : ZMod 7) := by simp

lemma cnd_of {i : ℕ} {n : Bool} {d : Fin 3} {r y z : Fin 7} (hz : z = -r - y) (a : un i (d + 1) y) (b : un i (d + 2) z)
    (h : (n = true ∧ nm (147 + i) d r) ∨ kn (147 + i) d r ∨ kn (147 + i) (d + 1) y ∨ kn (147 + i) (d + 2) z) : cnd i n d r y := by
  subst hz
  unfold cnd
  rw [a, b]
  rcases h with ⟨h, k⟩ | k | k | k
  · rw [h, k]; rfl
  all_goals rw [k]; simp

lemma good_of {o : ℕ} {d : Fin 3} {r y z : Fin 7} (hz : z = -r - y) (h : good o d r y) : nm o d r ∧ kn o (d + 1) y ∧ kn o (d + 2) z := by
  subst hz
  unfold good at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma zero_of (i : Fin 64) {a b z : Fin 7} (hz : z = -a - b) (h0 : un i 0 a) (h1 : un i 1 b) (h2 : un i 2 z)
    (h : kn (147 + i) 0 a ∨ kn (147 + i) 1 b ∨ kn (147 + i) 2 z) : kn (nx i 0) 0 a ∧ kn (nx i 0) 1 b ∧ kn (nx i 0) 2 z := by
  subst hz
  have := t_zero i a b h0 h1 h2 (by rcases h with k | k | k <;> rw [k] <;> simp)
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

attribute [local irreducible] kn nm un nx ent rS rX

lemma light_of (i : Fin 64) {a b r y : Fin 7} {d : Fin 3} (hr : ![a, b, -a - b] d = r) (h : cnd i false d r y) :
    good (nx i (22 + 7 * a.val + b.val)) d r y := by subst hr; exact t_light i a b d y h

theorem win_code (g : Game L M q 4) : ∀ c, c < 211 → WinK L M q (stt c) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro hc
  by_cases sh : c < 147
  · have e : 49 * (c / 49) + 7 * (c / 7 % 7) + c % 7 = c := by omega
    let d : Fin 3 := ⟨c / 49, by omega⟩
    let x : Fin 7 := ⟨c / 7 % 7, by omega⟩
    let a : Fin 7 := ⟨c % 7, by omega⟩
    have t := fun f r => t_short d f x a r
    have e : 49 * d.val + 7 * x.val + a.val = c := e
    rw [e] at t
    refine (tk_win_one (p := 7) (m := 2) rfl le_rfl g d x a).mono (fun f r k => mkK_K.mpr ?_) fun f r k => mkK_N.mpr ?_
    · rcases (t f r).1 k with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
      · exact TK_1 ⟨0, le_rfl, by norm_num, h.trans (zz a).1⟩
      · exact TK_1 ⟨1, by norm_num, by norm_num, h.trans (zz a).2.1⟩
      · exact TK_2 ⟨0, le_rfl, by norm_num, h.trans (zz (-x - a)).2.2.1⟩
      · exact TK_2 ⟨1, by norm_num, by norm_num, h.trans (zz (-x - a)).2.2.2⟩
    · obtain ⟨rfl, h⟩ := (t f r).2 k
      exact TN_0 h
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 64, c = 147 + i := ⟨⟨c - 147, by omega⟩, by simp; omega⟩
    have nxt : ∀ a : ℕ, a < 71 → WinK L M q (stt (nx i a)) := fun a ha => by have h1 : nx i a < 147 + i := t_lt i ⟨a, ha⟩; exact ih _ h1 (by omega)
    obtain ⟨S, P, hh, hS⟩ := hits_seven _ (t_sum i)
    let cc : Fin 3 → ZMod 7 := fun d => ((ent i (6 + d.val) + 2 : ℕ) : ZMod 7)
    have hcc : cc 0 + cc 1 + cc 2 + S = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hS
      show ((ent i (6 + 0) + 2 : ℕ) : ZMod 7) + ((ent i (6 + 1) + 2 : ℕ) : ZMod 7) + ((ent i (6 + 2) + 2 : ℕ) : ZMod 7) + S = 0
      push_cast at *; linear_combination this
    have U : ∀ {d} {r : ZMod 7}, r ∈ {r : ZMod 7 | ∀ v : ℤ, 1 ≤ v → v ≤ 4 → r ≠ cc d + v} → un i d r := fun {d r} h => by
      obtain ⟨j, j0, j1, rfl⟩ := unhit (p := 7) (m := 2) (by norm_num) (by norm_num) h
      have := t_un i d ⟨j.toNat, by omega⟩
      have e : ((j.toNat : ℕ) : ZMod 7) = (j : ZMod 7) := by
        have : ((j.toNat : ℕ) : ℤ) = j := by omega
        exact_mod_cast congrArg (Int.cast : ℤ → ZMod 7) this
      rw [e] at this; exact this
    have third : ∀ {t : Fin 3 → ZMod 7}, t 0 + t 1 + t 2 = 0 → ∀ d, t (d + 2) = -t d - t (d + 1) := fun {t} h d => by
      have := (sum3 t d).symm.trans h; linear_combination this
    have rest : ∀ {s' : Know (ZMod 7)} {t : Fin 3 → ZMod 7} {d}, s'.K (d + 1) (t (d + 1)) → s'.K (d + 2) (t (d + 2)) → ∀ e, e ≠ d → s'.K e (t e) := fun {s' t d} a b e ed => by
      rcases three_cov d e with rfl | rfl | rfl
      · exact absurd rfl ed
      · exact a
      · exact b
    have key : ∀ {t : Fin 3 → ZMod 7} {d n}, t 0 + t 1 + t 2 = 0 →
        (∀ e, e ≠ d → t e ∈ {r : ZMod 7 | ∀ v : ℤ, 1 ≤ v → v ≤ 4 → r ≠ cc e + v}) →
        ((n = true ∧ (stt (147 + i)).N d (t d)) ∨ ∃ e, (stt (147 + i)).K e (t e)) → cnd i n d (t d) (t (d + 1)) := fun {t d n} s u h =>
      cnd_of (third s d) (U (u _ (n10 d))) (U (u _ (n20 d))) (by
        rcases h with h | ⟨f, k⟩
        · exact .inl h
        · rcases three_cov d f with rfl | rfl | rfl
          · exact .inr (.inl k)
          · exact .inr (.inr (.inl k))
          · exact .inr (.inr (.inr k)))
    have fin : ∀ {t : Fin 3 → ZMod 7} {d o}, t 0 + t 1 + t 2 = 0 → good o d (t d) (t (d + 1)) → (stt o).N d (t d) ∧ ∀ e, e ≠ d → (stt o).K e (t e) := fun {t d o} s h => by
      obtain ⟨a, b, c⟩ := good_of (third s d) h
      exact ⟨a, rest b c⟩
    refine WinK.step g.latin (g.round S P hh cc hcc) g.six (ok := fun t => t 0 + t 1 + t 2 = 0) g.sum _
      ⟨_, nxt 0 (by norm_num), fun t s u ⟨f, k⟩ => ?_⟩ (fun d r => ⟨_, nxt (1 + 7 * d.val + ZMod.val r) ?_, fun t s td u h => ?_⟩) fun r ⟨r0, _⟩ =>
        ⟨_, nxt (22 + 7 * ZMod.val (r 0) + ZMod.val (r 1)) ?_, fun d t s td u h => ?_⟩
    · obtain ⟨a, b, c⟩ := zero_of i (third s 0) (U (u 0)) (U (u 1)) (U (u 2)) (by
        fin_cases f
        · exact .inl k
        · exact .inr (.inl k)
        · exact .inr (.inr k))
      intro d
      fin_cases d
      · exact a
      · exact b
      · exact c
    · have := ZMod.val_lt r; omega
    · have c := key (n := true) s u (h.imp (fun h => ⟨rfl, by rw [td]; exact h⟩) id)
      have c := t_heavy i d _ _ c
      have f := fin s c
      subst td; exact f
    · have := ZMod.val_lt (r 0); have := ZMod.val_lt (r 1); omega
    · have c := key (n := false) s u (.inr h)
      have e : (![(r 0 : Fin 7), (r 1 : Fin 7), (-(r 0 : Fin 7) - (r 1 : Fin 7) : Fin 7)] d : Fin 7) = t d := by
        rw [td]
        fin_cases d
        · rfl
        · rfl
        · exact (third r0 0).symm
      have f := fin s (light_of i e c)
      rw [td] at f; exact f

end Seven

/-- **The strategy for a quotient of order 7.** -/
theorem win_seven (g : Game L M q 4) : WinK L M q (mkK (fun _ _ => True) fun _ _ => False) :=
  (Seven.win_code g 210 (by norm_num)).mono (fun d r _ => Seven.t_last d r) fun _ _ h => absurd (mkK_N.mp h) id

end

end MetricDimension
