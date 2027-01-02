import HamiltonSRG.OneFan
import HamiltonSRG.Main

/-! # Strongly regular graphs with `μ = 1` and triangles have Hamilton cycles -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {v k l : ℕ}

/-- No graph has `l = 1` here, and `l = 2` leaves only degree 21. -/
theorem one_arith (hs : G.IsSRGWith v k l 1) {t : ℕ} (ht : 2 ≤ t) (hk : (l + 1) * t = k)
    (hl : 1 ≤ l) (v0 : 0 < v) : 3 ≤ l ∨ l = 2 ∧ t = 7 := by
  by_contra hc
  have p := IsSRGWith.param_eq G hs v0
  have k2 : k ≥ (l + 1) * 2 := by rw [← hk]; exact Nat.mul_le_mul_left _ ht
  have e1 : (l + 1) * (t - 1) + (l + 1) = k := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [← hk]; simp; ring
  obtain ⟨j, hj⟩ : ∃ j, k = j + (l + 1) := ⟨k - (l + 1), by omega⟩
  rw [show k - l - 1 = j by omega, mul_one] at p
  have j2 : 2 ≤ j := by omega
  have p2 : k * 2 ≤ k * j := Nat.mul_le_mul_left _ j2
  obtain ⟨r, m, f, r1, m1, h1, h2, h3⟩ := eigen hs (by omega) (by omega)
  have hv : v - 1 = k * (j + 1) := by rw [mul_add, mul_one]; omega
  rw [hv] at h3
  have l12 : l = 1 ∨ l = 2 := by omega
  rcases l12 with rfl | rfl
  · obtain rfl : m = r := by omega
    have d1 : m ∣ k := by
      have : m ∣ (m + m) * f + k := h3 ▸ Dvd.intro _ rfl
      exact (Nat.dvd_add_right ⟨2 * f, by ring⟩).1 this
    have d2 : m ∣ 1 := by
      rw [h1] at d1
      exact (Nat.dvd_add_left ⟨m, rfl⟩).1 d1
    obtain rfl := Nat.dvd_one.1 d2
    omega
  · obtain rfl : r = m + 1 := by omega
    have hjz : (j : ℤ) = m * m + m - 2 := by
      have : (k : ℤ) = 1 + (m + 1) * m := by exact_mod_cast h1
      have : (k : ℤ) = j + 3 := by exact_mod_cast hj
      linarith
    have hkz : (k : ℤ) = m * m + m + 1 := by
      have : (k : ℤ) = 1 + (m + 1) * m := by exact_mod_cast h1
      linarith
    have h3z : ((m : ℤ) + 1 + m) * f + k = m * (k * (j + 1)) := by exact_mod_cast h3
    rw [hjz, hkz] at h3z
    have d : (2 * (m : ℤ) + 1) ∣ 9 := by
      refine ⟨16 * m ^ 4 + 24 * m ^ 3 + 4 * m ^ 2 - 18 * m - 23 - 32 * f, ?_⟩
      linear_combination 32 * h3z
    have d' : (2 * m + 1) ∣ 9 := by exact_mod_cast d
    have m4 : m ≤ 4 := by have := Nat.le_of_dvd (by norm_num) d'; omega
    interval_cases m <;> omega

/-- The fan at a root `r`. `col c` colours the neighbours of `c` by cliques, and `a` lists the
neighbours of `r` so that consecutive ones are in different cliques. -/
theorem exists_fan (hs : G.IsSRGWith v k l 1) (hl : 2 ≤ l) {t : ℕ} (ht : 2 ≤ t)
    (hk : (l + 1) * t = k) (r : V) :
    ∃ F : Fan G (t - 1) k, #(F.L 0) ≤ (l + 1) * (t - 1) ∧
      ∃ Ls, F.State 0 (fun x => ∃ j < k, x ∈ F.L j) Ls := by
  classical
  have : Nonempty V := ⟨r⟩
  choose τ f hτ flt fadj fcard using nb_colour hs
  have hτ' : ∀ c, τ c = t := fun c => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos l) ((hτ c).trans hk.symm)
  simp only [hτ'] at flt fcard
  have k0 : 0 < k := by rw [← hk]; positivity
  have mN : ∀ c x, x ∈ G.neighborFinset c ↔ G.Adj c x := fun c x => G.mem_neighborFinset c x
  obtain ⟨a, ha, ainj, asurj⟩ := arrange (G.neighborFinset r) (f r) (l + 1) t
    (fun x hx => flt r x ((mN _ _).1 hx)) (fcard r)
  rw [hk] at ha ainj asurj
  let A : ℕ → V := fun i => a (i % k)
  have hA : ∀ i, G.Adj r (A i) := fun i => (mN _ _).1 (ha _ (Nat.mod_lt _ k0)).1
  have Aeq : ∀ i j, A i = A j → i % k = j % k := fun i j e =>
    ainj _ (Nat.mod_lt _ k0) _ (Nat.mod_lt _ k0) e
  have Asucc : ∀ i j, A i = A j → A (i + 1) = A (j + 1) := fun i j e => by
    have := Nat.ModEq.add_right 1 (Aeq i j e)
    simp only [A]; rw [this]
  have Af : ∀ i, f r (A i) = i % t := fun i => by
    rw [(ha _ (Nat.mod_lt _ k0)).2, Nat.mod_mod_of_dvd _ ⟨l + 1, by rw [← hk, mul_comm]⟩]
  have cons : ∀ i, f r (A i) ≠ f r (A (i + 1)) := fun i e => by
    rw [Af, Af] at e
    have : t ∣ 1 := (Nat.modEq_iff_dvd' (by omega) |>.1 e).trans (by simp)
    have := Nat.le_of_dvd one_pos this
    omega
  have Ane : ∀ i, A i ≠ A (i + 1) := fun i e => cons i (by rw [← e])
  have Ana : ∀ i, ¬ G.Adj (A i) (A (i + 1)) := fun i e =>
    cons i ((fadj r _ _ (hA _) (hA _) (Ane i)).2 e)
  let L : ℕ → Finset V := fun i => univ.filter (Leaf G r (A i))
  have hL : ∀ i x, x ∈ L i ↔ Leaf G r (A i) x := fun i x => by simp [L]
  have Ldis : ∀ i j x, x ∈ L i → x ∈ L j → A i = A j := by
    intro i j x hx hy
    rw [hL] at hx hy
    exact one_uniq hs (Ne.symm hx.2.1) hx.2.2 (hA i).symm hx.1 (hA j).symm hy.1
  have sp := fun i {x} hx => mate_spec hs (hA i) (hA (i + 1)) (Ane i) (x := x) ((hL i x).1 hx)
  have lf := fun i {x} hx => mate_leaf hs (hA i) (hA (i + 1)) (Ane i) (Ana i) (x := x) ((hL i x).1 hx)
  -- colours on a branch, leaving out the colour of the root
  have adr : ∀ i, G.Adj (A i) r := fun i => (hA i).symm
  have fr : ∀ i x, x ∈ L i → f (A i) x ≠ f (A i) r := by
    intro i x hx e
    rw [hL] at hx
    exact hx.2.2 ((fadj (A i) x r hx.1 (adr i) hx.2.1).1 e).symm
  let cl : ℕ → V → ℕ := fun i x => if f (A i) x = t - 1 then f (A i) r else f (A i) x
  have cllt : ∀ i x, x ∈ L i → cl i x < t - 1 := by
    intro i x hx
    have h1 := fr i x hx
    have h2 := flt (A i) r (adr i)
    have h3 := flt (A i) x ((hL i x).1 hx).1
    simp only [cl]; split_ifs <;> omega
  have cleq : ∀ i x y, x ∈ L i → y ∈ L i → (cl i x = cl i y ↔ f (A i) x = f (A i) y) := by
    intro i x y hx hy
    have h1 := fr i x hx
    have h2 := fr i y hy
    simp only [cl]; split_ifs <;> omega
  have clad : ∀ i x y, x ∈ L i → y ∈ L i → x ≠ y → (cl i x = cl i y ↔ G.Adj x y) := by
    intro i x y hx hy ne
    rw [cleq i x y hx hy, fadj (A i) x y ((hL i x).1 hx).1 ((hL i y).1 hy).1 ne]
  let F : Fan G (t - 1) k :=
    { r := r
      a := A
      L := L
      m := fun i x => mate G (A (i + 1)) x
      cl := cl
      ra := fun i _ => hA i
      al := fun i _ x hx => ((hL i x).1 hx).1
      mL := fun i _ x hx => (hL _ _).2 (lf i hx)
      adj := fun i _ x hx => (sp i hx).1.symm
      clT := fun i _ x hx => cllt i x hx
      clique := fun i _ x hx y hy ne e => (clad i x y hx hy ne).1 e
      simple := by
        intro i _ x hx y hy ne e e'
        have xy := (clad i x y hx hy ne).1 e
        have h := mate_simple hs (hA i) (hA (i + 1)) (Ane i) (Ana i) ((hL i x).1 hx)
          ((hL i y).1 hy) xy
        by_cases mm : mate G (A (i + 1)) x = mate G (A (i + 1)) y
        · have a := mate_mate hs (hA i) (hA (i + 1)) (Ane i) (Ana i) ((hL i x).1 hx)
          have b := mate_mate hs (hA i) (hA (i + 1)) (Ane i) (Ana i) ((hL i y).1 hy)
          rw [mm, b] at a; exact ne a.symm
        · exact h ((clad (i + 1) _ _ ((hL _ _).2 (lf i hx)) ((hL _ _).2 (lf i hy)) mm).1 e')
      big := by
        intro i _
        obtain ⟨c, hc, cr⟩ : ∃ c < t, c ≠ f (A i) r := by
          by_cases h : f (A i) r = 0
          · exact ⟨1, by omega, by omega⟩
          · exact ⟨0, by omega, by omega⟩
        have h3 := fcard (A i) c hc
        have inL : ∀ x ∈ ({y ∈ G.neighborFinset (A i) | f (A i) y = c} : Finset V),
            x ∈ L i ∧ f (A i) x = c := by
          intro x hx
          obtain ⟨h1, h2⟩ := mem_filter.1 hx
          have h1 := (mN _ _).1 h1
          refine ⟨(hL i x).2 ⟨h1, ?_, ?_⟩, h2⟩
          · rintro rfl; exact cr h2.symm
          · intro e
            exact cr (h2.symm.trans ((fadj (A i) x r h1 (adr i) e.ne').2 e.symm))
        obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := two_lt_card_iff.1 (by rw [h3]; omega)
        obtain ⟨hx, ex⟩ := inL x hx
        obtain ⟨hy, ey⟩ := inL y hy
        obtain ⟨hz, ez⟩ := inL z hz
        exact ⟨x, hx, y, hy, z, hz, xy, xz, yz, (cleq i x y hx hy).2 (ex.trans ey.symm),
          (cleq i x z hx hz).2 (ex.trans ez.symm)⟩
      a_inj := fun i hi j hj e => by
        have := Aeq i j e
        rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
      disj := fun i hi j hj x hx hy => by
        have := Aeq i j (Ldis i j x hx hy)
        rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
      rL := fun i _ h => ((hL i r).1 h).2.1 rfl
      aL := fun i _ j _ h => ((hL j _).1 h).2.2 (hA i)
      all := by
        have sur : ∀ x, G.Adj r x → ∃ i < k, x = A i := by
          intro x hx
          obtain ⟨i, hi, e⟩ := asurj x ((mN _ _).2 hx)
          exact ⟨i, hi, by simp only [A]; rw [Nat.mod_eq_of_lt hi, e]⟩
        intro x
        by_cases h1 : x = r
        · exact Or.inl h1
        by_cases h2 : G.Adj r x
        · exact Or.inr (Or.inl (sur x h2))
        · obtain ⟨w, hw, wx⟩ := one_ex hs (Ne.symm h1) h2
          obtain ⟨i, hi, rfl⟩ := sur w hw.symm
          exact Or.inr (Or.inr ⟨i, hi, (hL i x).2 ⟨wx, h1, h2⟩⟩) }
  refine ⟨F, ?_, ?_⟩
  · -- size of a branch
    let N := G.neighborFinset (A 0)
    let R : Finset V := {y ∈ N | f (A 0) y = f (A 0) r}
    have hR : #R = l + 1 := fcard _ _ (flt _ _ (adr 0))
    have hN : #N = k := by rw [G.card_neighborFinset_eq_degree, hs.regular.degree_eq]
    have sub : L 0 ⊆ N \ R := by
      intro x hx
      refine mem_sdiff.2 ⟨(mN _ _).2 ((hL 0 x).1 hx).1, fun h => fr 0 x hx (mem_filter.1 h).2⟩
    have := card_le_card sub
    rw [card_sdiff_of_subset (filter_subset _ _), hR, hN] at this
    have e : (l + 1) * (t - 1) + (l + 1) = k := by
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [← hk]; simp; ring
    change #(L 0) ≤ _
    omega
  · let φ : V → V := fun x => if h : ∃ i, x ∈ L i then mate G (A (h.choose + 1)) x else x
    have hφ : ∀ i x, x ∈ L i → φ x = mate G (A (i + 1)) x := by
      intro i x hx
      have h : ∃ i, x ∈ L i := ⟨i, hx⟩
      simp only [φ]
      rw [dite_eq_left h, Asucc _ _ (Ldis _ _ x h.choose_spec hx)]
    have hφ' : ∀ x, (¬ ∃ i, x ∈ L i) → φ x = x := fun x h => by simp only [φ]; rw [dite_eq_right h]
    have φL : ∀ i x, x ∈ L i → φ x ∈ L (i + 1) := fun i x hx => by
      rw [hφ i x hx]; exact (hL _ _).2 (lf i hx)
    have inj : Function.Injective φ := by
      intro x y e
      by_cases hx : ∃ i, x ∈ L i <;> by_cases hy : ∃ i, y ∈ L i
      · obtain ⟨i, hx⟩ := hx
        obtain ⟨j, hy⟩ := hy
        have h1 := φL i x hx
        have h2 := φL j y hy
        rw [e] at h1
        have h3 := Aeq _ _ (Ldis _ _ _ h1 h2)
        have h4 : A i = A j := by
          have : i % k = j % k := Nat.ModEq.add_right_cancel' 1 h3
          simp only [A]; rw [this]
        have hy' : y ∈ L i := by rw [hL] at hy ⊢; rwa [h4]
        rw [hφ i x hx, hφ i y hy'] at e
        rw [← mate_mate hs (hA i) (hA (i + 1)) (Ane i) (Ana i) ((hL i x).1 hx),
          ← mate_mate hs (hA i) (hA (i + 1)) (Ane i) (Ana i) ((hL i y).1 hy'), e]
      · obtain ⟨i, hx⟩ := hx
        rw [hφ' y hy] at e
        exact absurd ⟨i + 1, e ▸ φL i x hx⟩ hy
      · obtain ⟨i, hy⟩ := hy
        rw [hφ' x hx] at e
        exact absurd ⟨i + 1, e ▸ φL i y hy⟩ hx
      · rwa [hφ' x hx, hφ' y hy] at e
    let π : Equiv.Perm V := Equiv.ofBijective φ (Finite.injective_iff_bijective.1 inj)
    have πφ : ∀ x, π x = φ x := fun x => rfl
    have supp : ∀ x, x ∈ π.supportFinset ↔ ∃ i, x ∈ L i := by
      intro x
      rw [Equiv.Perm.mem_supportFinset_iff, πφ]
      constructor
      · intro h; by_contra c; exact h (hφ' x c)
      · rintro ⟨i, hx⟩ e
        have := (sp i hx).1.ne
        rw [← hφ i x hx] at this; exact this e
    have low : ∀ x, (∃ i, x ∈ L i) → ∃ i < k, x ∈ L i := by
      rintro x ⟨i, hx⟩
      refine ⟨i % k, Nat.mod_lt _ k0, ?_⟩
      have : A (i % k) = A i := by simp only [A]; rw [Nat.mod_mod]
      rw [hL] at hx ⊢; rwa [this]
    obtain ⟨Ls, h1, h2, h3, h4, h5⟩ := exists_lists (G := G) π (by
      intro y hy
      obtain ⟨i, hi⟩ := (supp y).1 hy
      rw [πφ, hφ i y hi]; exact (sp i hi).1.symm)
    refine ⟨Ls, h1, fun x => ?_, h3, ?_, ?_⟩
    · rw [h2, supp]
      exact ⟨low x, fun ⟨i, _, h⟩ => ⟨i, h⟩⟩
    · intro j _ _ x hx
      obtain ⟨o, ho, n⟩ := h4 x ((supp x).2 ⟨j, hx⟩)
      rw [πφ, hφ j x hx] at n
      exact ⟨o, ho, n⟩
    · intro j _ _ o ho
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (h3 o ho).1
      obtain ⟨i, hi, hxi⟩ := low x ((supp x).1 ((h2 x).1 (List.mem_flatten.2 ⟨o, ho, hx⟩)))
      have pw : ∀ n, (π ^ n) x ∈ L (i + n) := by
        intro n
        induction n with
        | zero => simpa using hxi
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, πφ]; exact φL _ _ ih
      refine ⟨(π ^ (j + k - i)) x, ?_, h5 o ho x hx _⟩
      have := pw (j + k - i)
      rw [show i + (j + k - i) = j + k by omega] at this
      have e : A (j + k) = A j := by simp only [A]; rw [Nat.add_mod_right]
      change _ ∈ L _ at this
      change _ ∈ L j
      rw [hL] at this ⊢; rwa [e] at this

/-- **`μ = 1` with triangles.** -/
theorem isHamiltonian_one (hs : G.IsSRGWith v k l 1) (hl : 1 ≤ l) (hv : 3 ≤ v) :
    G.IsHamiltonian := by
  by_cases h : ∃ x z, x ≠ z ∧ ¬ G.Adj x z
  swap
  · push Not at h
    refine isHamiltonian_of_three_le (v := v) (k := k) (l := l) (μ := 3)
      ⟨hs.card, hs.regular, hs.of_adj, fun x z ne na => absurd (h x z ne) na⟩ le_rfl hv
  obtain ⟨x, z, ne, na⟩ := h
  obtain ⟨w, wx, wz⟩ := one_ex hs ne na
  obtain ⟨t, f, hk, flt, fadj, -⟩ := nb_colour hs w
  have ht : 2 ≤ t := by
    have h1 := flt x wx
    have h2 := flt z wz
    have h3 := mt (fadj x z wx wz ne).1 na
    omega
  have ar := one_arith hs ht hk hl (by omega)
  obtain ⟨F, hF, Ls, hS⟩ := exists_fan hs (by omega) ht hk x
  have k2 : 2 ≤ k := by nlinarith
  have len := (hS.length_le k2).trans hF
  refine hS.isHamiltonian k2 (by omega) (by rw [hs.card]; exact hv) ?_
  obtain ⟨T, rfl⟩ : ∃ T, t = T + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at len ⊢
  have e : k = l * T + T + l + 1 := by rw [← hk]; ring
  have e2 : (l + 1) * T = l * T + T := by ring
  rw [e2] at len
  unfold Fan.Fits
  have lT : 2 * T ≤ l * T := Nat.mul_le_mul_right _ (by omega)
  rcases ar with h3 | ⟨rfl, h7⟩
  · have lT : 3 * T ≤ l * T := Nat.mul_le_mul_right _ h3
    omega
  · obtain rfl : T = 6 := by omega
    omega

end HamSRG
#print axioms HamSRG.isHamiltonian_one
