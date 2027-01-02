import HSUnique.Basic
/-! # Pentagons joined to a given pentagon by one edge -/
set_option linter.unusedSectionVars false
namespace HSUnique
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
namespace Moore
variable (hG : Moore G k)
include hG

/-- A far vertex has one neighbour at each vertex of the pentagon. They are different and not far. -/
theorem petal {c0 c1 c2 c3 c4 f : V} (hc : Pent G c0 c1 c2 c3 c4) (hf : Far G c0 c1 c2 c3 c4 f) :
    G.Adj (hG.cn f c1) f ∧ G.Adj (hG.cn f c1) c1 := by
  apply hG.cn_spec
  · rintro rfl; exact hf.1 hc.h01.symm
  · exact hf.2.1

/-- The four petals of `f` other than `p`. -/
theorem petals {c0 c1 c2 c3 c4 p f : V} (hc : Pent G c0 c1 c2 c3 c4)
    (hp : G.Adj p c0) (hf : Far G c0 c1 c2 c3 c4 f) (pf : G.Adj p f) :
    ({x | G.Adj f x ∧ x ≠ p ∧ ¬ Far G c0 c1 c2 c3 c4 x} : Finset V) =
      {hG.cn f c1, hG.cn f c2, hG.cn f c3, hG.cn f c4} ∧
    hG.cn f c1 ≠ hG.cn f c2 ∧ hG.cn f c1 ≠ hG.cn f c3 ∧ hG.cn f c1 ≠ hG.cn f c4 ∧
    hG.cn f c2 ≠ hG.cn f c3 ∧ hG.cn f c2 ≠ hG.cn f c4 ∧ hG.cn f c3 ≠ hG.cn f c4 := by
  obtain ⟨a1, b1⟩ := hG.petal hc hf
  obtain ⟨a2, b2⟩ := hG.petal hc.rot (far_rot.2 hf)
  obtain ⟨a3, b3⟩ := hG.petal hc.rot.rot (far_rot.2 (far_rot.2 hf))
  obtain ⟨a4, b4⟩ := hG.petal hc.rot.rot.rot (far_rot.2 (far_rot.2 (far_rot.2 hf)))
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' :=
    hG.uniq
  have S := @SimpleGraph.Adj.symm _ G
  obtain ⟨h01, h12, h23, h34, h40⟩ := hc
  have ne : ∀ {i}, ¬ G.Adj f i → ∀ {c}, G.Adj c i → f ≠ c := by
    rintro i h c h' rfl; exact h h'
  have n1 := ne hf.1 (S h01)
  have n2 := ne hf.2.1 (S h12)
  have n3 := ne hf.2.2.1 (S h23)
  have n4 := ne hf.2.2.2.1 (S h34)
  have hpf : ∀ x, G.Adj f x → G.Adj x c0 → x = p := fun x h h' =>
    U (ne hf.2.1 h01) (S h) h' pf hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    unfold Far
    constructor
    · rintro ⟨h1, h2, h3⟩
      have : G.Adj x c1 ∨ G.Adj x c2 ∨ G.Adj x c3 ∨ G.Adj x c4 := by
        have := hpf x h1; tauto
      rcases this with h | h | h | h
      · exact .inl (U n1 (S h1) h a1 b1)
      · exact .inr (.inl (U n2 (S h1) h a2 b2))
      · exact .inr (.inr (.inl (U n3 (S h1) h a3 b3)))
      · exact .inr (.inr (.inr (U n4 (S h1) h a4 b4)))
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨S a1, ?_, by tauto⟩
        intro e; rw [e] at b1; exact T b1 (S h01) (S hp)
      · refine ⟨S a2, ?_, by tauto⟩
        intro e; rw [e] at b2
        have : p = c1 := U (by rintro rfl; exact T h23 h34 h40) hp b2 (S h01) h12
        exact hf.2.1 (this ▸ S pf)
      · refine ⟨S a3, ?_, by tauto⟩
        intro e; rw [e] at b3
        have : p = c4 := U (by rintro rfl; exact T h01 h12 h23) hp b3 h40 (S h34)
        exact hf.2.2.2.2 (this ▸ S pf)
      · refine ⟨S a4, ?_, by tauto⟩
        intro e; rw [e] at b4; exact T b4 h40 (S hp)
  · intro e; rw [← e] at b2; exact T b1 h12 (S b2)
  · intro e; rw [← e] at b3
    have := U (by rintro rfl; exact T h34 h40 h01) b1 b3 (S h12) h23
    exact hf.2.2.1 (this ▸ S a1)
  · intro e; rw [← e] at b4
    have := U (by rintro rfl; exact T h12 h23 h34) b1 b4 h01 (S h40)
    exact hf.1 (this ▸ S a1)
  · intro e; rw [← e] at b3; exact T b2 h23 (S b3)
  · intro e; rw [← e] at b4
    have := U (by rintro rfl; exact T h40 h01 h12) b2 b4 (S h23) h34
    exact hf.2.2.2.1 (this ▸ S a2)
  · intro e; rw [← e] at b4; exact T b3 h34 (S b4)

/-- **Pair identity.** Let `f ≠ f'` be far neighbours of `p`. Carry the neighbours of `f` to those of
`f'`. The number of far neighbours going to far neighbours is `k - 9` plus the number of petals going
to petals. Valid for every degree. -/
theorem pair {c0 c1 c2 c3 c4 p f f' : V} (hc : Pent G c0 c1 c2 c3 c4) (hp : G.Adj p c0)
    (hf : Far G c0 c1 c2 c3 c4 f) (hf' : Far G c0 c1 c2 c3 c4 f')
    (pf : G.Adj p f) (pf' : G.Adj p f') (hne : f ≠ f') :
    Finset.card {x | (G.Adj f x ∧ x ≠ p) ∧ Far G c0 c1 c2 c3 c4 x ∧
      Far G c0 c1 c2 c3 c4 (hG.cn x f')} + 9 =
    k + Finset.card {x | (G.Adj f x ∧ x ≠ p) ∧ ¬ Far G c0 c1 c2 c3 c4 x ∧
      ¬ Far G c0 c1 c2 c3 c4 (hG.cn x f')} := by
  have key : ∀ {f}, Far G c0 c1 c2 c3 c4 f → G.Adj p f →
      Finset.card {x | (G.Adj f x ∧ x ≠ p) ∧ ¬ Far G c0 c1 c2 c3 c4 x} = 4 := by
    intro f hf pf
    obtain ⟨h, h1, h2, h3, h4, h5, h6⟩ := hG.petals hc hp hf pf
    simp only [and_assoc]
    rw [h, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h6] <;>
      simp_all
  have hX : Finset.card {x | G.Adj f x ∧ x ≠ p} + 1 = k := by
    have h1 : ({x | G.Adj f x ∧ x ≠ p} : Finset V) = (G.neighborFinset f).erase p := by
      ext x; simp [and_comm]
    rw [h1, Finset.card_erase_add_one (by simpa using pf.symm), SimpleGraph.card_neighborFinset_eq_degree, hG.regular f]
  have hcn : ∀ {f f' x}, f ≠ f' → G.Adj p f → G.Adj p f' → G.Adj f x → x ≠ p →
      (G.Adj f' (hG.cn x f') ∧ hG.cn x f' ≠ p) ∧ hG.cn (hG.cn x f') f = x := by
    intro f f' x hne pf pf' fx xp
    have n1 : x ≠ f' := by rintro rfl; exact hG.tri pf fx pf'.symm
    have n2 : ¬ G.Adj x f' := fun h => xp (hG.uniq hne fx.symm h pf pf')
    obtain ⟨h1, h2⟩ := hG.cn_spec n1 n2
    have n3 : hG.cn x f' ≠ p := by intro e; rw [e] at h1; exact hG.tri h1 fx.symm pf.symm
    refine ⟨⟨h2.symm, n3⟩, hG.cn_eq ?_ h1.symm fx.symm⟩
    intro e; rw [e] at h2; exact hG.tri pf h2 pf'.symm
  have hB' : Finset.card {x | (G.Adj f x ∧ x ≠ p) ∧ ¬ Far G c0 c1 c2 c3 c4 (hG.cn x f')} = 4 := by
    rw [← key hf' pf']
    refine Finset.card_bij' (fun x _ => hG.cn x f') (fun x _ => hG.cn x f) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨(hcn hne pf pf' hx.1.1 hx.1.2).1, hx.2⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have := hcn hne.symm pf' pf hx.1.1 hx.1.2
      exact ⟨this.1, by rw [this.2]; exact hx.2⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact (hcn hne pf pf' hx.1.1 hx.1.2).2
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact (hcn hne.symm pf' pf hx.1.1 hx.1.2).2
  have hB := key hf pf
  have s1 := Finset.card_filter_add_card_filter_not (s := ({x | G.Adj f x ∧ x ≠ p} : Finset V))
    (fun x => Far G c0 c1 c2 c3 c4 x)
  have s2 := Finset.card_filter_add_card_filter_not
    (s := ({x | (G.Adj f x ∧ x ≠ p) ∧ Far G c0 c1 c2 c3 c4 x} : Finset V))
    (fun x => Far G c0 c1 c2 c3 c4 (hG.cn x f'))
  have s3 := Finset.card_filter_add_card_filter_not
    (s := ({x | (G.Adj f x ∧ x ≠ p) ∧ ¬ Far G c0 c1 c2 c3 c4 (hG.cn x f')} : Finset V))
    (fun x => Far G c0 c1 c2 c3 c4 x)
  simp only [Finset.filter_filter] at s1 s2 s3
  have e1 : Finset.card {x | ((G.Adj f x ∧ x ≠ p) ∧ ¬ Far G c0 c1 c2 c3 c4 (hG.cn x f')) ∧
        Far G c0 c1 c2 c3 c4 x} =
      Finset.card {x | ((G.Adj f x ∧ x ≠ p) ∧ Far G c0 c1 c2 c3 c4 x) ∧
        ¬ Far G c0 c1 c2 c3 c4 (hG.cn x f')} := by
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have e2 : Finset.card {x | ((G.Adj f x ∧ x ≠ p) ∧ ¬ Far G c0 c1 c2 c3 c4 (hG.cn x f')) ∧
        ¬ Far G c0 c1 c2 c3 c4 x} =
      Finset.card {x | (G.Adj f x ∧ x ≠ p) ∧ ¬ Far G c0 c1 c2 c3 c4 x ∧
        ¬ Far G c0 c1 c2 c3 c4 (hG.cn x f')} := by
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have e3 : Finset.card {x | ((G.Adj f x ∧ x ≠ p) ∧ Far G c0 c1 c2 c3 c4 x) ∧
        Far G c0 c1 c2 c3 c4 (hG.cn x f')} =
      Finset.card {x | (G.Adj f x ∧ x ≠ p) ∧ Far G c0 c1 c2 c3 c4 x ∧
        Far G c0 c1 c2 c3 c4 (hG.cn x f')} := by
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  omega

end Moore
end HSUnique
