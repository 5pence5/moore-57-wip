import Rigidity.Heavy

/-!
# Two close Moore graphs of degree 57 are relabellings of each other
-/

namespace Rigidity

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `B` relabelled: `p ~ q` when `σ p ~ σ q` in `B`. -/
abbrev rel (B : SimpleGraph V) (σ : Perm V) : SimpleGraph V := B.comap σ

/-- number of edges of `A` missing from `B` -/
def lost (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] : ℕ :=
  (A.edgeFinset \ B.edgeFinset).card

variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {k : ℕ}

theorem two_lost (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] :
    2 * (lost A B : ℤ) = ∑ x, f A B x := by
  have h := (A \ B).sum_degrees_eq_twice_card_edges
  have h1 : lost A B = (A \ B).edgeFinset.card := by rw [lost, ← SimpleGraph.edgeFinset_sdiff]
  rw [h1]
  have h2 : ∀ x, f A B x = (A \ B).degree x := fun x => by
    rw [← a_sum, f]
    exact sum_congr rfl fun y _ => by
      simp only [a, SimpleGraph.sdiff_adj]
      by_cases h1 : A.Adj x y <;> by_cases h2 : B.Adj x y <;> simp [h1, h2]
  simp only [h2]
  rw [Subsingleton.elim (A \ B).fintypeEdgeSet (A.fintypeEdgeSetSdiff B)] at h
  exact_mod_cast h.symm

theorem rel_moore (hB : Moore B k) (σ : Perm V) : Moore (rel B σ) k where
  tri u v w h1 h2 h3 := hB.tri _ _ _ h1 h2 h3
  quad u v p q h1 h2 h3 h4 := (hB.quad _ _ _ _ h1 h2 h3 h4).imp (fun h => σ.injective h) fun h => σ.injective h
  deg v := by
    rw [← hB.deg (σ v)]
    exact_mod_cast (a_sum (G := rel B σ) v).symm.trans ((Equiv.sum_comp σ (fun u => a B (σ v) u)).trans
      (a_sum (G := B) (σ v)))
  diam u v h1 h2 := by
    obtain ⟨w, h3, h4⟩ := hB.diam (σ u) (σ v) (fun h => h1 (σ.injective h)) h2
    exact ⟨σ.symm w, by simpa using h3, by simpa using h4⟩

/-- The effect of exchanging two labels. -/
theorem exchange (hA : Moore A k) (hB : Moore B k) {x u : V} (hxu : x ≠ u) :
    ∑ p, f A B p - ∑ p, f A (rel B (swap x u)) p =
      2 * (c A B x u + c A B u x - c A B x x - c A B u u) + 4 * (a A x u * a B x u) := by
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
    rw [f, f, ← sum_sub_distrib]; exact sum_congr rfl fun q _ => by ring
  have row : ∀ s t, ∑ p, ∑ q, ind (s = p) * (a A p q * a B t q) = c A B s t := fun s t => by
    simp only [← mul_sum]; simp [ind, ite_mul, c]
  have col : ∀ s t, ∑ p, ∑ q, ind (s = q) * (a A p q * a B t p) = c A B s t := fun s t => by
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

/-- A permutation moving `m` vertices breaks at least `m (49 - m/65)` edges. -/
theorem moved (hA : Moore A 57) (σ : Perm V) :
    2 * (σ.supportFinset.card : ℤ) * (3185 - σ.supportFinset.card) ≤ 65 * ∑ x, f A (rel A σ) x := by
  set M := σ.supportFinset
  set h : V → ℤ := fun y => ind (y ∈ M)
  have hs : ∑ y, h y = M.card := by simp [h, ind]
  have hq : ∑ y, h y ^ 2 = M.card := by
    rw [← hs]; exact sum_congr rfl fun y _ => by by_cases e : y ∈ M <;> simp [h, ind, e]
  have sp := spectral hA h
  rw [hs, hq] at sp
  -- broken pairs leaving a moved vertex for a fixed one
  have out : ∀ x, h x * (56 - nb A h x) ≤ h x * ∑ w, (1 - h w) * (a A x w * (1 - a (rel A σ) x w)) := fun x => by
    by_cases hx : x ∈ M
    · have hne : σ x ≠ x := Perm.mem_support.1 hx
      refine mul_le_mul_of_nonneg_left ?_ (by simp [h, ind, hx])
      have h1 := hA.sq x (σ x)
      rw [if_neg (Ne.symm hne), add_zero] at h1
      have h2 : (57 : ℤ) - nb A h x - ∑ t, a A x t * a A t (σ x) ≤
          ∑ w, (1 - h w) * (a A x w * (1 - a (rel A σ) x w)) := by
        have := hA.row x
        push_cast at this
        rw [← this, nb, ← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_le_sum fun w _ => ?_
        by_cases hw : w ∈ M
        · have : h w = 1 := if_pos hw
          rw [this]; nlinarith [mul_nonneg (a_nonneg (G := A) x w) (a_nonneg (G := A) w (σ x))]
        · have h3 : h w = 0 := if_neg hw
          have h4 : a (rel A σ) x w = a A w (σ x) := by
            have : σ w = w := Perm.notMem_support.1 hw
            rw [a_symm w]; change a A (σ x) (σ w) = _; rw [this]
          rw [h3, h4]; linarith
      have := a_nonneg (G := A) x (σ x)
      linarith
    · simp [h, ind, hx]
  have tot : 2 * ∑ x, h x * ∑ w, (1 - h w) * (a A x w * (1 - a (rel A σ) x w)) ≤ ∑ x, f A (rel A σ) x := by
    have sym : ∑ x, h x * ∑ w, (1 - h w) * (a A x w * (1 - a (rel A σ) x w)) =
        ∑ x, ∑ w, h w * (1 - h x) * (a A x w * (1 - a (rel A σ) x w)) := by
      rw [sum_comm]; simp only [mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun w _ => by rw [a_symm x w, a_symm (G := rel A σ) x w]; ring
    rw [two_mul]; nth_rw 2 [sym]
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib, f]
    refine sum_le_sum fun w _ => ?_
    have h0 : 0 ≤ a A x w * (1 - a (rel A σ) x w) :=
      mul_nonneg (a_nonneg _ _) (by linarith [a_le (G := rel A σ) x w])
    by_cases h1 : x ∈ M <;> by_cases h2 : w ∈ M <;> simp [h, ind, h1, h2, h0]
  have h3 : ∑ x, h x * (56 - nb A h x) = 56 * M.card - ∑ x, h x * nb A h x := by
    rw [← hs, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  have h4 := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) => out x
  rw [h3] at h4
  nlinarith

/-- Exchanges that save at least two edges lead from `B` to `A`. -/
theorem descend (hA : Moore A 57) : ∀ (n : ℕ) (B : SimpleGraph V) [DecidableRel B.Adj], Moore B 57 →
    lost A B ≤ n → n ≤ 1592 → ∃ σ : Perm V, σ.supportFinset.card ≤ n ∧ ∀ p q, A.Adj p q ↔ B.Adj (σ p) (σ q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B _ hB hn hN
    have h2 := two_lost A B
    by_cases h0 : ∑ x, f A B x = 0
    · refine ⟨1, by simp, fun p q => ?_⟩
      have h3 : ∀ x y, a A x y * (1 - a B x y) = 0 := fun x y => by
        have h4 := (sum_eq_zero_iff_of_nonneg fun x _ => f_nonneg (A := A) (B := B) x).1 h0 x (mem_univ x)
        exact (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (a_nonneg _ _) (by linarith [a_le (G := B) x y])).1 h4 y (mem_univ y)
      have h5 : ∀ x y, a B x y * (1 - a A x y) = 0 := fun x y => by
        have h4 := (sum_eq_zero_iff_of_nonneg fun x _ => f_nonneg (A := A) (B := B) x).1 h0 x (mem_univ x)
        rw [← f_swap hA hB] at h4
        exact (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (a_nonneg _ _) (by linarith [a_le (G := A) x y])).1 h4 y (mem_univ y)
      have h6 := h3 p q
      have h7 := h5 p q
      simp only [a] at h6 h7
      by_cases e1 : A.Adj p q <;> by_cases e2 : B.Adj p q <;> simp_all
    · have hpos : 0 < ∑ x, f A B x := lt_of_le_of_ne (sum_nonneg fun x _ => f_nonneg x) (Ne.symm h0)
      have hlt : ¬ 3185 ≤ ∑ x, f A B x := by omega
      have h3 : ¬ ∀ x u, x ≠ u → c A B x u + c A B u x ≤ c A B x x + c A B u u + 1 :=
        fun h => hlt (large hA hB hpos h)
      push Not at h3
      obtain ⟨x, u, hxu, h4⟩ := h3
      have h5 := exchange hA hB hxu
      have h6 := two_lost A (rel B (swap x u))
      have h7 : 0 ≤ a A x u * a B x u := mul_nonneg (a_nonneg _ _) (a_nonneg _ _)
      have h8 : lost A (rel B (swap x u)) + 2 ≤ n := by omega
      obtain ⟨σ, h9, h10⟩ := ih (n - 2) (by omega) (rel B (swap x u)) (rel_moore hB _) (by omega) (by omega)
      refine ⟨swap x u * σ, ?_, fun p q => (h10 p q).trans Iff.rfl⟩
      have h11 := card_le_card (Perm.support_mul_le (swap x u) σ)
      have h12 := card_union_le (swap x u).supportFinset σ.supportFinset
      rw [Perm.card_support_swap hxu] at h12
      have : ((swap x u).supportFinset ⊔ σ.supportFinset).card = ((swap x u).supportFinset ∪ σ.supportFinset).card := rfl
      omega

theorem lost_eq (hA : Moore A k) {σ : Perm V} (h : ∀ p q, A.Adj p q ↔ B.Adj (σ p) (σ q)) :
    ∑ x, f A B x = ∑ x, f A (rel A σ⁻¹) x := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have : a B x y = a (rel A σ⁻¹) x y := by
    simp only [a]; congr 1
    change B.Adj x y = A.Adj (σ⁻¹ x) (σ⁻¹ y)
    rw [h]; simp
  rw [this]

theorem aut_trivial (hA : Moore A 57) {σ : Perm V} (h : ∀ p q, A.Adj p q ↔ A.Adj (σ p) (σ q))
    (hm : σ.supportFinset.card < 3185) : σ = 1 := by
  have h1 := moved hA σ
  have h2 : ∑ x, f A (rel A σ) x = 0 := sum_eq_zero fun x _ => sum_eq_zero fun y _ => by
    have : a (rel A σ) x y = a A x y := by
      simp only [a]; congr 1; exact propext (h x y).symm
    rw [this]; rcases a_zo (G := A) x y with h | h <;> simp [h]
  rw [h2] at h1
  rw [← Perm.card_support_eq_zero]
  by_contra h3
  have h4 : (1 : ℤ) ≤ σ.supportFinset.card := by omega
  have h5 : (σ.supportFinset.card : ℤ) < 3185 := by exact_mod_cast hm
  nlinarith

/-- **Rigidity.** If at most 1,592 edges of `A` are missing from `B`, then `B` is `A` with at most 32
vertices relabelled, in exactly one way. -/
theorem rigidity (hA : Moore A 57) (hB : Moore B 57) (h : lost A B ≤ 1592) :
    ∃! σ : Perm V, σ.supportFinset.card ≤ 32 ∧ ∀ p q, A.Adj p q ↔ B.Adj (σ p) (σ q) := by
  obtain ⟨σ, h1, h2⟩ := descend hA _ B hB h le_rfl
  have h3 := moved hA σ⁻¹
  rw [← lost_eq hA h2, ← two_lost, Perm.support_inv] at h3
  have h4 : σ.supportFinset.card ≤ 32 := by
    by_contra hh
    have h5 : (33 : ℤ) ≤ σ.supportFinset.card := by omega
    have h6 : (σ.supportFinset.card : ℤ) ≤ 1592 := by exact_mod_cast h1
    have h7 : (lost A B : ℤ) ≤ 1592 := by exact_mod_cast h
    nlinarith
  refine ⟨σ, ⟨h4, h2⟩, fun τ ⟨h5, h6⟩ => ?_⟩
  have h7 : σ⁻¹ * τ = 1 := aut_trivial hA (fun p q => by rw [h6 p q, h2]; simp) (by
    have h8 := card_le_card (Perm.support_mul_le σ⁻¹ τ)
    have h9 := card_union_le σ⁻¹.supportFinset τ.supportFinset
    rw [Perm.support_inv] at h8 h9
    have : (σ.supportFinset ⊔ τ.supportFinset).card = (σ.supportFinset ∪ τ.supportFinset).card := rfl
    omega)
  exact (inv_mul_eq_one.1 h7).symm

theorem isomorphic (hA : Moore A 57) (hB : Moore B 57) (h : lost A B ≤ 1592) : Nonempty (A ≃g B) := by
  obtain ⟨σ, ⟨_, h⟩, _⟩ := rigidity hA hB h
  exact ⟨⟨σ, fun {p q} => (h p q).symm⟩⟩

/-- Exchanging two vertices of a Moore graph of degree 57 changes exactly 112 edges each way. -/
theorem lost_swap (hA : Moore A 57) {x u : V} (hxu : x ≠ u) : lost A (rel A (swap x u)) = 112 := by
  have h1 := exchange hA hA hxu
  have h2 := two_lost A (rel A (swap x u))
  have h3 : ∑ p, f A A p = 0 := sum_eq_zero fun x _ => sum_eq_zero fun y _ => by
    rcases a_zo (G := A) x y with h | h <;> simp [h]
  have h4 : ∀ s, c A A s s = 57 := fun s => by
    rw [c, ← show ((57 : ℕ) : ℤ) = 57 from rfl, ← hA.row s]
    exact sum_congr rfl fun y _ => by rcases a_zo (G := A) s y with h | h <;> simp [h]
  have h5 : ∀ s t, s ≠ t → c A A s t = 1 - a A s t := fun s t hst => by
    have := hA.sq s t
    rw [if_neg hst, add_zero] at this
    rw [← this]; exact sum_congr rfl fun y _ => by rw [a_symm t y]
  rw [h3, h4, h4, h5 x u hxu, h5 u x (Ne.symm hxu), a_symm u x] at h1
  rcases a_zo (G := A) x u with h | h <;> rw [h] at h1 <;> omega

/-- Two different Moore graphs of degree 57 on the same vertices differ in at least 112 edges each way,
with equality only for an exchange of two vertices. -/
theorem gap (hA : Moore A 57) (hB : Moore B 57) (hne : A ≠ B) :
    112 ≤ lost A B ∧ (lost A B = 112 → ∃ x u, x ≠ u ∧ B = rel A (swap x u)) := by
  by_cases h : lost A B ≤ 112
  · obtain ⟨σ, ⟨h1, h2⟩, _⟩ := rigidity hA hB (by omega)
    have h3 := moved hA σ⁻¹
    rw [← lost_eq hA h2, ← two_lost, Perm.support_inv] at h3
    have h0 : σ ≠ 1 := fun e => hne (by ext p q; rw [h2, e]; rfl)
    have h4 : 2 ≤ σ.supportFinset.card := Perm.two_le_card_support_of_ne_one h0
    have h5 : σ.supportFinset.card = 2 := by
      by_contra hh
      have h5 : (3 : ℤ) ≤ σ.supportFinset.card := by omega
      have h6 : (σ.supportFinset.card : ℤ) ≤ 32 := by exact_mod_cast h1
      have h7 : (lost A B : ℤ) ≤ 112 := by exact_mod_cast h
      nlinarith
    obtain ⟨x, u, hxu, rfl⟩ := Perm.card_support_eq_two.1 h5
    have e : B = rel A (swap x u) := by
      ext p q; change _ ↔ A.Adj (swap x u p) (swap x u q); rw [h2]; simp
    have h8 : lost A B = 112 := by
      have h9 := lost_swap hA hxu
      have h10 := two_lost A (rel A (swap x u))
      have h11 := two_lost A B
      rw [lost_eq hA h2, swap_inv, ← h10, h9] at h11
      omega
    exact ⟨h8.ge, fun _ => ⟨x, u, hxu, e⟩⟩
  · exact ⟨by omega, fun h' => absurd h'.le h⟩

/-- A permutation that breaks at most 1,592 edges is an automorphism followed by a permutation moving
at most 32 vertices, in exactly one way. -/
theorem near_automorphism (hA : Moore A 57) (σ : Perm V) (h : lost A (rel A σ) ≤ 1592) :
    ∃! π : Perm V, π.supportFinset.card ≤ 32 ∧ ∀ p q, A.Adj p q ↔ A.Adj ((σ * π) p) ((σ * π) q) :=
  rigidity hA (rel_moore hA σ) h

end Rigidity
