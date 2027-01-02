import HamiltonSRG.TwoArc

/-! # μ = 2, part 14: the graph on 352 vertices (Proposition 7.5) -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Setup
variable (m : Setup G 26)

/-- the restarts -/
def Zs : Finset ℕ := {t ∈ range m.L | m.IsZ1 t}
/-- the ends of blocks of two -/
def En : Finset ℕ := {u ∈ range m.L | ¬ m.N u ∧ ¬ m.N (pv m.L u) ∧ m.N (nx m.L u)}
/-- the starts of blocks of two -/
def St : Finset ℕ := {t ∈ range m.L | ¬ m.N t ∧ ¬ m.IsS t ∧ m.N (pv m.L t) ∧ ¬ m.N (nx m.L t)}

theorem S_not_pv {t : ℕ} (ht : t < m.L) (h : ¬ m.N (pv m.L t)) : ¬ m.IsS t :=
  fun s => h (m.S_nbrs ht s).1

theorem S_not_nx {t : ℕ} (ht : t < m.L) (h : ¬ m.N (nx m.L t)) : ¬ m.IsS t :=
  fun s => h (m.S_nbrs ht s).2

variable (zero : ∀ t < m.L, m.loss 1 t = 0)
include zero

theorem z1_lo {t : ℕ} (ht : t < m.L) (z : m.IsZ1 t) : m.lo (pv m.L t) = 0 :=
  ((m.zs (zero t ht) z.1 z.2.1).1 z.2.2.1).1

/-- what an end of a block of two looks like -/
theorem en_facts {u : ℕ} (hu : u ∈ m.En) : u < m.L ∧ ¬ m.N u ∧ ¬ m.IsS u ∧ m.N (nx m.L u) ∧
    pv m.L u < m.L ∧ m.N (pv m.L (pv m.L u)) ∧ m.lo (pv m.L (pv m.L u)) = 0 ∧
    m.arc (pv m.L u) = m.arc u ∧ ¬ m.N (pv m.L u) := by
  obtain ⟨hu, n0, n1, n2⟩ := mem_filter.1 hu
  have hu := mem_range.1 hu
  have b := pv_lt _ m.Lpos u
  have nu : nx m.L (pv m.L u) = u := nx_pv _ hu
  have nSb : ¬ m.IsS (pv m.L u) := m.S_not_nx b (by rw [nu]; exact n0)
  have Z := m.zs (zero _ b) n1 nSb
  have N2 : m.N (pv m.L (pv m.L u)) := by
    by_contra h; have := Z.2 h; rw [nu] at this; exact n0 this
  refine ⟨hu, n0, m.S_not_pv hu n1, n2, b, N2, (Z.1 N2).1, ?_, n1⟩
  have r := m.rk_nx nSb
  rw [nu] at r
  exact (m.rk_zero).1 (by rw [r, m.rk_arc])

/-- starts of blocks of two are at most as many as ends -/
theorem St_le : #m.St ≤ #m.En := by
  refine card_le_card_of_injOn (nx m.L) (fun t ht => ?_) (fun t ht t' ht' e => ?_)
  · obtain ⟨ht, n0, nS, n1, n2⟩ := mem_filter.1 ht
    have ht := mem_range.1 ht
    have b := nx_lt _ m.Lpos t
    have pn : pv m.L (nx m.L t) = t := pv_nx ht
    have nSb : ¬ m.IsS (nx m.L t) := m.S_not_pv b (by rw [pn]; exact n0)
    have Z := m.zs (zero _ b) n2 nSb
    rw [pn] at Z
    show nx m.L t ∈ m.En
    rw [En, mem_filter, mem_range]
    exact ⟨b, n2, by rw [pn]; exact n0, Z.2 n0⟩
  · have a := mem_range.1 (mem_filter.1 ht).1
    have a' := mem_range.1 (mem_filter.1 ht').1
    rw [← pv_nx a, ← pv_nx a']; exact congrArg _ e

/-- at least 24 blocks of two -/
theorem En_ge (E : 112 ≤ #{t ∈ range m.L | ¬ m.N t}) (hZ : #m.Zs = 39) : 24 ≤ #m.En := by
  have sub : ({t ∈ range m.L | ¬ m.N t} : Finset ℕ) ⊆
      {t ∈ range m.L | m.IsS t} ∪ m.Zs ∪ m.St ∪ m.En := by
    intro t ht
    obtain ⟨ht, n0⟩ := mem_filter.1 ht
    have ht' := mem_range.1 ht
    simp only [mem_union, Zs, St, En, mem_filter]
    by_cases s : m.IsS t
    · tauto
    by_cases z : m.IsZ1 t
    · tauto
    have Z := m.zs (zero t ht') n0 s
    by_cases p : m.N (pv m.L t)
    · have : ¬ m.N (nx m.L t) := fun h => z ((Z.1 p).2 h)
      tauto
    · have := Z.2 p
      tauto
  have c := card_le_card sub
  have c1 := card_union_le ({t ∈ range m.L | m.IsS t} ∪ m.Zs ∪ m.St) m.En
  have c2 := card_union_le ({t ∈ range m.L | m.IsS t} ∪ m.Zs) m.St
  have c3 := card_union_le {t ∈ range m.L | m.IsS t} m.Zs
  have := m.IsS_card
  have := m.St_le zero
  omega

/-- In each arc, the vertices before the restarts and before the blocks of two, and `a i`,
are distinct neighbours of `s i`. -/
theorem arc_count (hs : G.IsSRGWith 352 26 0 2) (i : Fin 26) :
    #(m.Zs.filter (m.arc · = i)) + #(m.En.filter (m.arc · = i)) + 1 ≤ 26 := by
  set Zi := m.Zs.filter (m.arc · = i)
  set Pi := m.En.filter (m.arc · = i)
  have L3 := m.three
  let P1 := Zi.image (pv m.L)
  let P2 := Pi.image (fun u => pv m.L (pv m.L u))
  let P3 : Finset ℕ := {pv m.L (m.pos i)}
  have zi : ∀ t ∈ Zi, t < m.L ∧ m.IsZ1 t ∧ m.arc t = i := fun t ht => by
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    exact ⟨mem_range.1 h3, h4, h2⟩
  have pi : ∀ u ∈ Pi, u ∈ m.En ∧ m.arc u = i := fun u hu => mem_filter.1 hu
  have lt : ∀ x ∈ P1 ∪ P2 ∪ P3, x < m.L := by
    intro x hx
    simp only [P1, P2, P3, mem_union, mem_image, mem_singleton] at hx
    rcases hx with (⟨t, -, rfl⟩ | ⟨u, -, rfl⟩) | rfl <;> exact pv_lt _ m.Lpos _
  have nb : ∀ x ∈ P1 ∪ P2 ∪ P3, m.c x ∈ G.neighborFinset (m.s i) := by
    intro x hx
    rw [mem_neighborFinset]
    simp only [P1, P2, P3, mem_union, mem_image, mem_singleton] at hx
    rcases hx with (⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩) | rfl
    · obtain ⟨a, z, e⟩ := zi t ht
      rw [← e]; exact m.adj_arc a z.2.2.1 (m.z1_lo zero a z)
    · obtain ⟨hE, e⟩ := pi u hu
      obtain ⟨-, -, -, -, b, N2, l0, ar, -⟩ := m.en_facts zero hE
      rw [← e, ← ar]; exact m.adj_arc b N2 l0
    · rw [m.c_pv]; exact (m.as i).symm
  have inj : Set.InjOn m.c ((P1 ∪ P2 ∪ P3 : Finset ℕ) : Set ℕ) := fun x hx y hy e =>
    m.lng.inj x y (lt x hx) (lt y hy) e
  have c := card_le_card_of_injOn m.c (fun x hx => nb x hx) inj
  rw [card_neighborFinset_eq_degree, hs.regular] at c
  have i1 : Set.InjOn (pv m.L) (Zi : Set ℕ) := fun t ht t' ht' e =>
    pv_inj (zi t ht).1 (zi t' ht').1 e
  have i2 : Set.InjOn (fun u => pv m.L (pv m.L u)) (Pi : Set ℕ) := fun u hu u' hu' e => by
    have a := (m.en_facts zero (pi u hu).1); have a' := (m.en_facts zero (pi u' hu').1)
    exact pv_inj a.1 a'.1 (pv_inj a.2.2.2.2.1 a'.2.2.2.2.1 e)
  have d12 : Disjoint P1 P2 := disjoint_left.2 fun x h1 h2 => by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 h1
    obtain ⟨u, hu, e⟩ := mem_image.1 h2
    obtain ⟨a, z, -⟩ := zi t ht
    have f := m.en_facts zero (pi u hu).1
    have : pv m.L u = t := pv_inj f.2.2.2.2.1 a e
    have := z.2.2.2.1
    rw [← ‹pv m.L u = t›, nx_pv _ f.1] at this
    exact f.2.1 this
  have d3 : Disjoint (P1 ∪ P2) P3 := disjoint_left.2 fun x h1 h3 => by
    rw [mem_singleton] at h3; subst h3
    rcases mem_union.1 h1 with h | h
    · obtain ⟨t, ht, e⟩ := mem_image.1 h
      obtain ⟨a, z, -⟩ := zi t ht
      have : t = m.pos i := pv_inj a (m.lt i) e
      exact z.2.1 ⟨i, by rw [this]; rfl⟩
    · obtain ⟨u, hu, e⟩ := mem_image.1 h
      have f := m.en_facts zero (pi u hu).1
      have : pv m.L u = m.pos i := pv_inj f.2.2.2.2.1 (m.lt i) e
      have := (m.S_nbrs f.2.2.2.2.1 ⟨i, by rw [this]; rfl⟩).2
      rw [nx_pv _ f.1] at this
      exact f.2.1 this
  rw [card_union_of_disjoint d3, card_union_of_disjoint d12, card_image_of_injOn i1,
    card_image_of_injOn i2, card_singleton] at c
  exact c

/-- The end of a block of two has exactly six neighbours among the restarts, all in its arc. -/
theorem six_nb (hs : G.IsSRGWith 352 26 0 2) (hZ : #m.Zs = 39) {u : ℕ} (hu : u ∈ m.En) :
    #((m.Zs.filter (m.arc · = m.arc u)).filter (fun t => G.Adj (m.c t) (m.c u))) = 6 := by
  obtain ⟨cX, ind⟩ := m.XS_spec
  have f := m.en_facts zero hu
  obtain ⟨hu', n0, nS, n2, b, -, -, -, n1⟩ := f
  have zsd : m.Zs = {t ∈ range m.L | m.IsZ1 t} := rfl
  have notin : m.c u ∉ m.XS := by
    unfold XS
    rw [mem_insert, mem_union, not_or, not_or]
    refine ⟨fun e => m.o.off _ m.hH u e, fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, -, e⟩ := mem_image.1 h; exact nS ⟨j, e.symm⟩
    · obtain ⟨t, ht, e⟩ := mem_image.1 h
      obtain ⟨ht, z⟩ := mem_filter.1 ht
      have := m.lng.inj t u (mem_range.1 ht) hu' e
      subst this; exact n1 z.2.2.1
  have h6 := hoffman_eq hs m.XS ind 6 (by rw [cX, ← zsd, hZ]; norm_num) notin
  rw [← h6]
  symm
  have eq : ({x ∈ m.XS | G.Adj x (m.c u)} : Finset V) =
      ((m.Zs.filter (m.arc · = m.arc u)).filter (fun t => G.Adj (m.c t) (m.c u))).image m.c := by
    ext x
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hx, a⟩
      unfold XS at hx
      rw [mem_insert, mem_union] at hx
      rcases hx with rfl | hx | hx
      · exfalso
        obtain ⟨j, e⟩ := m.full u a
        rw [m.lng.eq_iff] at e
        have e1 : m.c (u + 1) = m.s j := by
          rw [← m.csucc j, m.lng.eq_iff, Nat.add_mod, e, ← Nat.add_mod]
        exact m.nS_of_N n2 ⟨j, by rw [m.c_nx]; exact e1⟩
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hx; exact absurd (m.N_of_adj a) n0
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
        have ht' := ht
        obtain ⟨ht, z⟩ := mem_filter.1 ht
        have ht := mem_range.1 ht
        exact ⟨t, ⟨⟨ht', (m.arc_pair ht hu' z (m.z1_lo zero ht z) ⟨n0, nS, n2⟩ a).symm⟩, a⟩, rfl⟩
    · rintro ⟨t, ⟨⟨ht, -⟩, a⟩, rfl⟩
      refine ⟨?_, a⟩
      unfold XS
      exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ ht))
  rw [eq, card_image_of_injOn]
  intro t ht t' ht' e
  have a := mem_range.1 (mem_filter.1 (mem_filter.1 (mem_filter.1 ht).1).1).1
  have a' := mem_range.1 (mem_filter.1 (mem_filter.1 (mem_filter.1 ht').1).1).1
  exact m.lng.inj t t' a a' e

omit zero in
theorem common_le (hs : G.IsSRGWith 352 26 0 2) {x z : V} (ne : x ≠ z) :
    #({y | G.Adj x y ∧ G.Adj z y} : Finset V) ≤ 2 := by
  have e := common_card hs x z
  rw [if_neg ne] at e
  rw [card_filter]
  have : ((∑ y, if G.Adj x y ∧ G.Adj z y then 1 else 0 : ℕ) : ℝ) ≤ 2 := by
    rw [e]; split_ifs <;> norm_num
  exact_mod_cast this

/-- **Cauchy–Schwarz in one arc.** -/
theorem arc_cs (hs : G.IsSRGWith 352 26 0 2) (hZ : #m.Zs = 39) (i : Fin 26) :
    18 * #(m.En.filter (m.arc · = i)) ≤
      #(m.Zs.filter (m.arc · = i)) * (#(m.En.filter (m.arc · = i)) + 2) := by
  set Zi := m.Zs.filter (m.arc · = i)
  set Pi := m.En.filter (m.arc · = i)
  have ltZ : ∀ t ∈ Zi, t < m.L := fun t ht => mem_range.1 (mem_filter.1 (mem_filter.1 ht).1).1
  have ltP : ∀ u ∈ Pi, u < m.L := fun u hu => mem_range.1 (mem_filter.1 (mem_filter.1 hu).1).1
  refine cs_arc Zi (fun t => #(Pi.filter (fun u => G.Adj (m.c t) (m.c u)))) #Pi ?_ ?_
  · simp only [card_filter]
    rw [sum_comm]
    have : ∀ u ∈ Pi, (∑ t ∈ Zi, if G.Adj (m.c t) (m.c u) then 1 else 0) = 6 := by
      intro u hu
      have e : Zi = m.Zs.filter (m.arc · = m.arc u) := by rw [(mem_filter.1 hu).2]
      rw [← card_filter, e]
      exact m.six_nb zero hs hZ (mem_filter.1 hu).1
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]
  · have pt : ∀ t ∈ Zi, #(Pi.filter (fun u => G.Adj (m.c t) (m.c u))) *
        (#(Pi.filter (fun u => G.Adj (m.c t) (m.c u))) - 1) =
        ∑ p ∈ Pi.offDiag, if G.Adj (m.c t) (m.c p.1) ∧ G.Adj (m.c t) (m.c p.2) then 1 else 0 := by
      intro t _
      rw [Nat.mul_sub_one, ← offDiag_card, ← card_filter]
      congr 1
      ext p
      simp only [mem_offDiag, mem_filter]
      tauto
    rw [sum_congr rfl pt, sum_comm]
    have bd : ∀ p ∈ Pi.offDiag,
        (∑ t ∈ Zi, if G.Adj (m.c t) (m.c p.1) ∧ G.Adj (m.c t) (m.c p.2) then 1 else 0) ≤ 2 := by
      intro p hp
      obtain ⟨h1, h2, ne⟩ := mem_offDiag.1 hp
      have ne' : m.c p.1 ≠ m.c p.2 := fun e => ne (m.lng.inj _ _ (ltP _ h1) (ltP _ h2) e)
      rw [← card_filter]
      refine le_trans ?_ (common_le hs ne')
      refine card_le_card_of_injOn m.c (fun t ht => ?_) (fun t ht t' ht' e =>
        m.lng.inj t t' (ltZ t (mem_filter.1 ht).1) (ltZ t' (mem_filter.1 ht').1) e)
      obtain ⟨-, a, b⟩ := mem_filter.1 ht
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨a.symm, b.symm⟩
    refine (sum_le_sum bd).trans ?_
    rw [sum_const, smul_eq_mul, offDiag_card, Nat.mul_sub_one]
    have : #Pi ≤ #Pi * #Pi := Nat.le_mul_self _
    rw [Nat.sub_mul]
    apply le_of_eq; ring_nf

end Setup

/-- **Proposition 7.5.** On 352 vertices no set-up with at most 39 restarts exists. -/
theorem no352 (hs : G.IsSRGWith 352 26 0 2) (m : Setup G 26)
    (hZ : #{t ∈ range m.L | m.IsZ1 t} ≤ 39) : False := by
  obtain ⟨zero, -, hz, E⟩ := m.tight hs hZ
  have hZ' : #m.Zs = 39 := hz
  refine count_352 (fun i => #(m.En.filter (m.arc · = i))) (fun i => #(m.Zs.filter (m.arc · = i)))
    (fun i => by have := m.arc_count zero hs i; omega) (m.arc_cs zero hs hZ') ?_ ?_
  · rw [← card_eq_sum_card_fiberwise (fun x _ => mem_univ (m.arc x))]
    exact m.En_ge zero E hZ'
  · rw [← card_eq_sum_card_fiberwise (fun x _ => mem_univ (m.arc x)), hZ']

/-- **Theorem.** A strongly regular graph with `μ = 2` and at least three vertices has a
Hamilton cycle. -/
theorem isHamiltonian_two {v k l : ℕ} (hs : G.IsSRGWith v k l 2) (hv : 3 ≤ v) :
    G.IsHamiltonian :=
  isHamiltonian_two_of hs hv fun e1 e2 e3 m hZ => by
    subst e1 e2 e3
    exact no352 hs m hZ

end HamSRG

#print axioms HamSRG.isHamiltonian_two
