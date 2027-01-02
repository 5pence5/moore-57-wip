import Close.Main

/-!
# Two close generalised quadrangles are relabellings of each other
-/

namespace Close

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `B` relabelled: `p ~ r` when `σ p ~ σ r` in `B`. -/
abbrev rel (B : SimpleGraph V) (σ : Perm V) : SimpleGraph V := B.comap σ

/-- number of incidences of `A` missing from `B` -/
def lost (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] : ℕ :=
  (A.edgeFinset \ B.edgeFinset).card

variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ}

theorem two_lost (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] :
    2 * (lost A B : ℤ) = ∑ x, f A B x := by
  have h := (A \ B).sum_degrees_eq_twice_card_edges
  have h1 : lost A B = (A \ B).edgeFinset.card := by rw [lost, ← SimpleGraph.edgeFinset_sdiff]
  rw [h1]
  have h2 : ∀ x, f A B x = (A \ B).degree x := fun x => by
    rw [← a_sum, f]
    exact sum_congr rfl fun y _ => by
      simp only [l, a, SimpleGraph.sdiff_adj]
      by_cases h1 : A.Adj x y <;> by_cases h2 : B.Adj x y <;> simp [h1, h2]
  simp only [h2]
  rw [Subsingleton.elim (A \ B).fintypeEdgeSet (A.fintypeEdgeSetSdiff B)] at h
  exact_mod_cast h.symm

theorem rel_quad (hB : Quad B s q) {σ : Perm V} (hs : ∀ v, s (σ v) = s v) : Quad (rel B σ) s q where
  bip u v h := by have := hB.bip _ _ h; rwa [hs, hs] at this
  deg v := by
    rw [← hB.deg (σ v)]
    exact_mod_cast (a_sum (G := rel B σ) v).symm.trans ((Equiv.sum_comp σ (fun u => a B (σ v) u)).trans
      (a_sum (G := B) (σ v)))
  quad u v p r h1 h2 h3 h4 := (hB.quad _ _ _ _ h1 h2 h3 h4).imp (fun h => σ.injective h) fun h => σ.injective h
  path x w h1 h2 := by
    obtain ⟨y, p, h3, h4, h5⟩ := hB.path (σ x) (σ w) (by rwa [hs, hs]) h2
    exact ⟨σ.symm y, σ.symm p, by simpa using h3, by simpa using h4, by simpa using h5⟩
  uniq x w y p y' p' h0 h1 h2 h3 h4 h5 h6 :=
    (hB.uniq _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6).imp (fun h => σ.injective h) fun h => σ.injective h

/-- The effect of exchanging two labels. -/
theorem exchange {x u : V} (hxu : x ≠ u) :
    ∑ p, f A B p - ∑ p, f A (rel B (swap x u)) p =
      2 * (cr A B x u + cr A B u x - cr A B x x - cr A B u u) + 4 * (a A x u * a B x u) := by
  have sw : ∀ (h : V → ℤ) p, h (swap x u p) = h p + (ind (x = p) - ind (u = p)) * (h u - h x) := fun h p => by
    by_cases e1 : x = p
    · subst e1; simp [ind, Ne.symm hxu]
    · by_cases e2 : u = p
      · subst e2; simp [ind, e1]
      · rw [swap_apply_of_ne_of_ne (Ne.symm e1) (Ne.symm e2)]; simp [ind, e1, e2]
  have key : ∀ p q, a (rel B (swap x u)) p q = a B p q + (ind (x = p) * (a B u q - a B x q)
      - ind (u = p) * (a B u q - a B x q)) + (ind (x = q) * (a B u p - a B x p) - ind (u = q) * (a B u p - a B x p))
      - 2 * a B x u * (ind (x = p) * ind (x = q) - ind (x = p) * ind (u = q) - ind (u = p) * ind (x = q)
        + ind (u = p) * ind (u = q)) := fun p q => by
    have h0 : a (rel B (swap x u)) p q = a B (swap x u p) (swap x u q) := rfl
    rw [h0, sw (fun t => a B (swap x u p) t) q, sw (fun t => a B t q) p, sw (fun t => a B t u) p,
      sw (fun t => a B t x) p, a_self, a_self, a_symm u x, a_symm p u, a_symm p x]
    ring
  have h1 : ∑ p, f A B p - ∑ p, f A (rel B (swap x u)) p =
      ∑ p, ∑ q, a A p q * (a (rel B (swap x u)) p q - a B p q) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [f, f, ← sum_sub_distrib]; exact sum_congr rfl fun q _ => by rw [l, l]; ring
  have row : ∀ s t, ∑ p, ∑ q, ind (s = p) * (a A p q * a B t q) = cr A B s t := fun s t => by
    simp only [← mul_sum]; simp [ind, ite_mul, cr]
  have col : ∀ s t, ∑ p, ∑ q, ind (s = q) * (a A p q * a B t p) = cr A B s t := fun s t => by
    rw [sum_comm, ← row]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [a_symm q p]
  have pt : ∀ s t, ∑ p, ∑ q, ind (s = p) * (ind (t = q) * a A p q) = a A s t := fun s t => by
    simp only [← mul_sum]; simp [ind, ite_mul]
  have h2 : ∑ p, ∑ q, a A p q * (a (rel B (swap x u)) p q - a B p q) =
      (∑ p, ∑ q, ind (x = p) * (a A p q * a B u q) - ∑ p, ∑ q, ind (x = p) * (a A p q * a B x q)
        - ∑ p, ∑ q, ind (u = p) * (a A p q * a B u q) + ∑ p, ∑ q, ind (u = p) * (a A p q * a B x q)) +
      (∑ p, ∑ q, ind (x = q) * (a A p q * a B u p) - ∑ p, ∑ q, ind (x = q) * (a A p q * a B x p)
        - ∑ p, ∑ q, ind (u = q) * (a A p q * a B u p) + ∑ p, ∑ q, ind (u = q) * (a A p q * a B x p))
      - 2 * a B x u * (∑ p, ∑ q, ind (x = p) * (ind (x = q) * a A p q) - ∑ p, ∑ q, ind (x = p) * (ind (u = q) * a A p q)
        - ∑ p, ∑ q, ind (u = p) * (ind (x = q) * a A p q) + ∑ p, ∑ q, ind (u = p) * (ind (u = q) * a A p q)) := by
    simp only [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [key]; ring
  rw [h1, h2]
  simp only [row, col, pt, a_self, a_symm u x]; ring

/-- Exchanges of two points, or of two lines, lead from `B` to `A`. -/
theorem descend (hA : Quad A s q) (hq : 100000 ≤ q) : ∀ (n : ℕ) (B : SimpleGraph V) [DecidableRel B.Adj], Quad B s q →
    lost A B ≤ n → 150 * n < q ^ 3 →
    ∃ σ : Perm V, (∀ v, s (σ v) = s v) ∧ ∀ p r, A.Adj p r ↔ B.Adj (σ p) (σ r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B _ hB hn hN
    have h2 := two_lost A B
    by_cases h0 : ∑ x, f A B x = 0
    · refine ⟨1, fun _ => rfl, fun p q => ?_⟩
      have h3 : ∀ x y, a A x y * (1 - a B x y) = 0 := fun x y => by
        have h4 := (sum_eq_zero_iff_of_nonneg fun x _ => f_nonneg (A := A) (B := B) x).1 h0 x (mem_univ x)
        exact (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (a_nonneg _ _) (by linarith [a_le (G := B) x y])).1 h4 y (mem_univ y)
      have h5 : ∀ x y, a B x y * (1 - a A x y) = 0 := fun x y => by
        have h4 := (sum_eq_zero_iff_of_nonneg fun x _ => f_nonneg (A := A) (B := B) x).1 h0 x (mem_univ x)
        rw [← hA.f_swap hB] at h4
        exact (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (a_nonneg _ _) (by linarith [a_le (G := A) x y])).1 h4 y (mem_univ y)
      have h6 := h3 p q
      have h7 := h5 p q
      simp only [a] at h6 h7
      by_cases e1 : A.Adj p q <;> by_cases e2 : B.Adj p q <;> simp_all
    · have hpos : 0 < ∑ x, f A B x := lt_of_le_of_ne (sum_nonneg fun x _ => f_nonneg x) (Ne.symm h0)
      have h3 : ¬ ∀ x u, x ≠ u → s x = s u → cr A B x u + cr A B u x ≤ cr A B x x + cr A B u u := fun h => by
        have h4 := hA.far hB hq (T := lost A B) (fun x => by have := hA.halves (B := B) x; omega) h2.symm (by omega) h
        have h5 : (150 * n : ℤ) < q ^ 3 := by exact_mod_cast hN
        have h6 : (lost A B : ℤ) ≤ n := by exact_mod_cast hn
        linarith
      push Not at h3
      obtain ⟨x, u, hxu, hs, h4⟩ := h3
      have sw : ∀ v, s (swap x u v) = s v := fun v => by
        rw [swap_apply_def]; split_ifs with e1 e2
        · rw [e1, hs]
        · rw [e2, hs]
        · rfl
      have h5 := exchange (A := A) (B := B) hxu
      have h6 := two_lost A (rel B (swap x u))
      have h7 : 0 ≤ a A x u * a B x u := mul_nonneg (a_nonneg _ _) (a_nonneg _ _)
      have h8 : lost A (rel B (swap x u)) < n := by omega
      obtain ⟨σ, h9, h10⟩ := ih (n - 1) (by omega) (rel B (swap x u)) (rel_quad hB sw) (by omega) (by omega)
      exact ⟨swap x u * σ, fun v => (sw _).trans (h9 v), fun p r => (h10 p r).trans Iff.rfl⟩

/-- **Close quadrangles are isomorphic.** `A` and `B` are generalised quadrangles of order `(q,q)` with the
same points and the same lines. If fewer than `q³/150` incidences of `A` are missing from `B`, then `B`
is `A` with the points and the lines relabelled. -/
theorem close_quadrangles (hA : Quad A s q) (hB : Quad B s q) (hq : 100000 ≤ q) (h : 150 * lost A B < q ^ 3) :
    ∃ σ : A ≃g B, ∀ v, s (σ v) = s v := by
  obtain ⟨σ, h1, h2⟩ := descend hA hq _ B hB le_rfl h
  exact ⟨⟨σ, fun {p r} => (h2 p r).symm⟩, h1⟩

end Close
