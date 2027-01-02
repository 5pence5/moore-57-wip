import HamiltonSRG.TwoSharp
import HamiltonSRG.TwoMain
import HamiltonSRG.TwoFinal

/-! # μ = 2, part 9: on 352 vertices everything is tight -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {v k l : ℕ}

namespace Setup
variable (m : Setup G k)

/-- the cycle and `H` are disjoint -/
theorem L_HF (hs : G.IsSRGWith v k l 2) (HF : Finset V) (hHF : ∀ y, y ∈ HF ↔ m.H y) :
    m.L + #HF ≤ v := by
  classical
  let Cy := (range m.L).image m.c
  have inj : Set.InjOn m.c (range m.L : Set ℕ) := fun i hi j hj e =>
    m.lng.inj i j (by simpa using hi) (by simpa using hj) e
  have d : Disjoint Cy HF := disjoint_left.2 fun y hy hy' => by
    obtain ⟨t, _, e⟩ := mem_image.1 hy
    exact m.o.off y ((hHF y).1 hy') t e
  have := card_le_univ (Cy ∪ HF)
  rw [card_union_of_disjoint d, card_image_of_injOn inj, card_range, hs.card] at this
  exact this

theorem N_add_E : #{t ∈ range m.L | m.N t} + #{t ∈ range m.L | ¬ m.N t} = m.L := by
  have := card_filter_add_card_filter_not (s := range m.L) (fun t => m.N t)
  rw [card_range] at this; exact this

theorem loss_even (hk : k = 26) (t : ℕ) : m.loss 1 t % 2 = 0 := by
  subst hk
  unfold loss cap
  split_ifs <;> omega

/-- **Tightness on 352 vertices.** No position loses anything, the cycle misses only `h`,
there are 39 restarts, and at least 112 positions are empty. -/
theorem tight (hs : G.IsSRGWith 352 26 0 2) (m : Setup G 26)
    (hZ : #{t ∈ range m.L | m.IsZ1 t} ≤ 39) :
    (∀ t < m.L, m.loss 1 t = 0) ∧ m.L = 351 ∧ #{t ∈ range m.L | m.IsZ1 t} = 39 ∧
      112 ≤ #{t ∈ range m.L | ¬ m.N t} := by
  classical
  let HF := univ.filter m.H
  have hHF : ∀ y, y ∈ HF ↔ m.H y := fun y => by simp [HF]
  have T1 := m.total_sharp hs (fun g => ((W26 g : ℤ) : ℝ)) 424 468 36 1 le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => m.tri0 hs rfl)
    (fun B ne lt => by
      have := weight_352 B ne lt
      rw [S_cast]; exact_mod_cast this) HF hHF
  rw [S_cast, S_W26] at T1
  have T2 := m.total_sharp hs (fun g => ((min ((g : ℤ) - 9) 0 : ℤ) : ℝ)) 9 8 1 1 le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => m.tri0 hs rfl)
    (fun B ne lt => by
      have := weight_nine B ne lt
      rw [S_cast (f := fun g => min ((g : ℤ) - 9) 0)]
      have h' : S 26 (fun g => min ((g : ℤ) - 9) 0) B + 2 * 9 * #B ≤
          2 * (8 + 1 * ((sp B ne : ℤ) + 1)) := by linarith
      exact_mod_cast h') HF hHF
  rw [S_cast (f := fun g => min ((g : ℤ) - 9) 0), S_nine] at T2
  have L0 : ∀ t ∈ range m.L, 0 ≤ m.loss 1 t := fun t ht =>
    m.loss_nonneg 1 le_rfl (by norm_num) (fun _ => m.tri0 hs rfl) (mem_range.1 ht)
  have Ls : 0 ≤ ∑ t ∈ range m.L, m.loss 1 t := sum_nonneg L0
  have H1 := m.HF_pos hs HF hHF
  have LH := m.L_HF hs HF hHF
  have NE := m.N_add_E
  set Z := #{t ∈ range m.L | m.IsZ1 t}
  set E := #{t ∈ range m.L | ¬ m.N t}
  set Nn := #{t ∈ range m.L | m.N t}
  set sl := ∑ t ∈ range m.L, m.loss 1 t
  have sr : (sl : ℝ) = ∑ t ∈ range m.L, (m.loss 1 t : ℝ) := by simp [sl]
  rw [← sr] at T1 T2
  push_cast at T1 T2
  have ZR : (Z : ℝ) ≤ 39 := by exact_mod_cast hZ
  have H1R : (1 : ℝ) ≤ #HF := by exact_mod_cast H1
  have LHR : (m.L : ℝ) + #HF ≤ 352 := by exact_mod_cast LH
  have NER : (Nn : ℝ) + E = m.L := by exact_mod_cast NE
  have LsR : (0 : ℝ) ≤ sl := by exact_mod_cast Ls
  have key : 36 * (sl : ℝ) + 88 * (352 - m.L - #HF) + 936 * (#HF - 1) + 936 * (39 - Z) ≤ 52 := by
    linarith
  have s1 : sl ≤ 1 := by
    have : (sl : ℝ) < 2 := by nlinarith
    have : sl < 2 := by exact_mod_cast this
    omega
  have hf : #HF = 1 := by
    have : (#HF : ℝ) < 2 := by nlinarith
    have : #HF < 2 := by exact_mod_cast this
    omega
  have hz : Z = 39 := by
    have : (38 : ℝ) < Z := by nlinarith
    have : 38 < Z := by exact_mod_cast this
    omega
  have hL : m.L = 351 := by
    have : (350 : ℝ) < m.L := by
      rw [show (#HF : ℝ) = 1 by exact_mod_cast hf] at key; nlinarith
    have : 350 < m.L := by exact_mod_cast this
    rw [hf] at LH; omega
  have zero : ∀ t < m.L, m.loss 1 t = 0 := by
    intro t ht
    have le := single_le_sum L0 (mem_range.2 ht)
    have := L0 t (mem_range.2 ht)
    have ev := m.loss_even rfl t
    omega
  refine ⟨zero, hL, hz, ?_⟩
  have : (111 : ℝ) < E := by
    rw [show (#HF : ℝ) = 1 by exact_mod_cast hf, show (Z : ℝ) = 39 by exact_mod_cast hz,
      show (m.L : ℝ) = 351 by exact_mod_cast hL] at T2
    rw [show (m.L : ℝ) = 351 by exact_mod_cast hL] at NER
    linarith
  have : 111 < E := by exact_mod_cast this
  omega

end Setup
end HamSRG
