import HSUnique.Count
/-! # Petals carried to petals -/
set_option linter.unusedSectionVars false
namespace HSUnique
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
theorem ite_or (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] (h : P ↔ Q ∨ R)
    (h' : ¬ (Q ∧ R)) : (if P then 1 else 0) = (if Q then 1 else 0) + (if R then 1 else 0) := by
  by_cases Q <;> by_cases R <;> simp_all

namespace Moore
variable (hG : Moore G k)
include hG

/-- Vertices at adjacent places of a pentagon are not adjacent. -/
theorem nadj {a b x y : V} (hab : G.Adj a b) (hx : G.Adj x a) (hy : G.Adj y b) (h1 : x ≠ b)
    (h2 : y ≠ a) : ¬ G.Adj x y := fun h =>
  h1 (hG.uniq h2.symm hx h hab.symm hy.symm)

/-- The far neighbours of `p`. -/
def S (_ : Moore G k) (c0 c1 c2 c3 c4 p : V) : Finset V := {f | G.Adj p f ∧ Far G c0 c1 c2 c3 c4 f}

theorem mem_S {c0 c1 c2 c3 c4 p f : V} :
    f ∈ hG.S c0 c1 c2 c3 c4 p ↔ G.Adj p f ∧ Far G c0 c1 c2 c3 c4 f := by simp [S]

set_option maxHeartbeats 1000000 in
/-- The petals of `f` carried to petals of `f'`, sorted by place on the pentagon. -/
theorem bb {c0 c1 c2 c3 c4 p f f' : V} (hc : Pent G c0 c1 c2 c3 c4) (hp : G.Adj p c0)
    (hf : Far G c0 c1 c2 c3 c4 f) (hf' : Far G c0 c1 c2 c3 c4 f')
    (pf : G.Adj p f) (pf' : G.Adj p f') (hne : f ≠ f') :
    Finset.card {x | (G.Adj f x ∧ x ≠ p) ∧ ¬ Far G c0 c1 c2 c3 c4 x ∧
      ¬ Far G c0 c1 c2 c3 c4 (hG.cn x f')} =
    (((if G.Adj (hG.cn f c1) (hG.cn f' c3) then 1 else 0) +
      (if G.Adj (hG.cn f c3) (hG.cn f' c1) then 1 else 0)) +
     ((if G.Adj (hG.cn f c4) (hG.cn f' c2) then 1 else 0) +
      (if G.Adj (hG.cn f c2) (hG.cn f' c4) then 1 else 0))) +
     ((if G.Adj (hG.cn f c1) (hG.cn f' c4) then 1 else 0) +
      (if G.Adj (hG.cn f c4) (hG.cn f' c1) then 1 else 0)) := by
  obtain ⟨hset, d12, d13, d14, d23, d24, d34⟩ := hG.petals hc hp hf pf
  have hset' := (hG.petals hc hp hf' pf').1
  have e : ({x | (G.Adj f x ∧ x ≠ p) ∧ ¬ Far G c0 c1 c2 c3 c4 x ∧
      ¬ Far G c0 c1 c2 c3 c4 (hG.cn x f')} : Finset V) =
      ({x | G.Adj f x ∧ x ≠ p ∧ ¬ Far G c0 c1 c2 c3 c4 x} : Finset V).filter
        (fun x => ¬ Far G c0 c1 c2 c3 c4 (hG.cn x f')) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [e, hset, Finset.card_filter, Finset.sum_insert (by simp [d12, d13, d14]),
    Finset.sum_insert (by simp [d23, d24]), Finset.sum_insert (by simp [d34]), Finset.sum_singleton]
  obtain ⟨a1, b1⟩ := hG.petal hc hf
  obtain ⟨a2, b2⟩ := hG.petal hc.rot (far_rot.2 hf)
  obtain ⟨a3, b3⟩ := hG.petal hc.rot.rot (far_rot.2 (far_rot.2 hf))
  obtain ⟨a4, b4⟩ := hG.petal hc.rot.rot.rot (far_rot.2 (far_rot.2 (far_rot.2 hf)))
  obtain ⟨a1', b1'⟩ := hG.petal hc hf'
  obtain ⟨a2', b2'⟩ := hG.petal hc.rot (far_rot.2 hf')
  obtain ⟨a3', b3'⟩ := hG.petal hc.rot.rot (far_rot.2 (far_rot.2 hf'))
  obtain ⟨a4', b4'⟩ := hG.petal hc.rot.rot.rot (far_rot.2 (far_rot.2 (far_rot.2 hf')))
  have mem : ∀ x, x ∈ ({hG.cn f c1, hG.cn f c2, hG.cn f c3, hG.cn f c4} : Finset V) →
      G.Adj f x ∧ x ≠ p := by
    intro x hx; rw [← hset] at hx; simp only [Finset.mem_filter] at hx; exact ⟨hx.2.1, hx.2.2.1⟩
  have mem' : ∀ y, y ∈ ({hG.cn f' c1, hG.cn f' c2, hG.cn f' c3, hG.cn f' c4} : Finset V) ↔
      G.Adj f' y ∧ y ≠ p ∧ ¬ Far G c0 c1 c2 c3 c4 y := by
    intro y; rw [← hset']; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have L : ∀ x, G.Adj f x → x ≠ p → (¬ Far G c0 c1 c2 c3 c4 (hG.cn x f') ↔
      G.Adj x (hG.cn f' c1) ∨ G.Adj x (hG.cn f' c2) ∨ G.Adj x (hG.cn f' c3) ∨
        G.Adj x (hG.cn f' c4)) := by
    intro x fx xp
    have n1 : x ≠ f' := by rintro rfl; exact hG.tri pf fx pf'.symm
    have n2 : ¬ G.Adj x f' := fun h => xp (hG.uniq hne fx.symm h pf pf')
    obtain ⟨h1, h2⟩ := hG.cn_spec n1 n2
    have n3 : hG.cn x f' ≠ p := by intro e; rw [e] at h1; exact hG.tri h1 fx.symm pf.symm
    have : (¬ Far G c0 c1 c2 c3 c4 (hG.cn x f')) ↔
        hG.cn x f' ∈ ({hG.cn f' c1, hG.cn f' c2, hG.cn f' c3, hG.cn f' c4} : Finset V) := by
      rw [mem']; exact ⟨fun h => ⟨h2.symm, n3, h⟩, fun h => h.2.2⟩
    rw [this]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have q : ∀ y, G.Adj y f' → (hG.cn x f' = y ↔ G.Adj x y) := fun y hy =>
      ⟨fun e => e ▸ h1.symm, fun h => hG.cn_eq n1 h.symm hy⟩
    rw [q _ a1', q _ a2', q _ a3', q _ a4']
  have U2 : ∀ x, G.Adj f x → x ≠ p → ∀ y y', G.Adj y f' → G.Adj y' f' → G.Adj x y → G.Adj x y' →
      y = y' := by
    intro x fx xp y y' h h' g g'
    exact hG.uniq (by rintro rfl; exact hG.tri pf fx pf'.symm) g.symm h g'.symm h'
  obtain ⟨-, d12', d13', d14', d23', d24', d34'⟩ := hG.petals hc hp hf' pf'
  obtain ⟨f1, p1⟩ := mem (hG.cn f c1) (by simp)
  obtain ⟨f2, p2⟩ := mem (hG.cn f c2) (by simp)
  obtain ⟨f3, p3⟩ := mem (hG.cn f c3) (by simp)
  obtain ⟨f4, p4⟩ := mem (hG.cn f c4) (by simp)
  have ne : ∀ {f}, Far G c0 c1 c2 c3 c4 f → ∀ x, G.Adj x f →
      x ≠ c0 ∧ x ≠ c1 ∧ x ≠ c2 ∧ x ≠ c3 ∧ x ≠ c4 := by
    intro f hf x hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
    exacts [hf.1 hx.symm, hf.2.1 hx.symm, hf.2.2.1 hx.symm, hf.2.2.2.1 hx.symm, hf.2.2.2.2 hx.symm]
  have n1 := ne hf _ a1
  have n2 := ne hf _ a2
  have n3 := ne hf _ a3
  have n4 := ne hf _ a4
  have n1' := ne hf' _ a1'
  have n2' := ne hf' _ a2'
  have n3' := ne hf' _ a3'
  have n4' := ne hf' _ a4'
  have t11 : ¬ G.Adj (hG.cn f c1) (hG.cn f' c1) := fun h => hG.tri b1.symm h b1'
  have t22 : ¬ G.Adj (hG.cn f c2) (hG.cn f' c2) := fun h => hG.tri b2.symm h b2'
  have t33 : ¬ G.Adj (hG.cn f c3) (hG.cn f' c3) := fun h => hG.tri b3.symm h b3'
  have t44 : ¬ G.Adj (hG.cn f c4) (hG.cn f' c4) := fun h => hG.tri b4.symm h b4'
  have t12 := hG.nadj hc.h12 b1 b2' n1.2.2.1 n2'.2.1
  have t21 := hG.nadj hc.h12.symm b2 b1' n2.2.1 n1'.2.2.1
  have t23 := hG.nadj hc.h23 b2 b3' n2.2.2.2.1 n3'.2.2.1
  have t32 := hG.nadj hc.h23.symm b3 b2' n3.2.2.1 n2'.2.2.2.1
  have t34 := hG.nadj hc.h34 b3 b4' n3.2.2.2.2 n4'.2.2.2.1
  have t43 := hG.nadj hc.h34.symm b4 b3' n4.2.2.2.1 n3'.2.2.2.2
  have v1 : ¬ (G.Adj (hG.cn f c1) (hG.cn f' c3) ∧ G.Adj (hG.cn f c1) (hG.cn f' c4)) :=
    fun h => d34' (U2 _ f1 p1 _ _ a3' a4' h.1 h.2)
  have v4 : ¬ (G.Adj (hG.cn f c4) (hG.cn f' c1) ∧ G.Adj (hG.cn f c4) (hG.cn f' c2)) :=
    fun h => d12' (U2 _ f4 p4 _ _ a1' a2' h.1 h.2)
  have w1 := ite_or (¬ Far G c0 c1 c2 c3 c4 (hG.cn (hG.cn f c1) f')) _ _
    (by rw [L _ f1 p1]; tauto) v1
  have w4 := ite_or (¬ Far G c0 c1 c2 c3 c4 (hG.cn (hG.cn f c4) f')) _ _
    (by rw [L _ f4 p4]; tauto) v4
  have w2 : (if ¬ Far G c0 c1 c2 c3 c4 (hG.cn (hG.cn f c2) f') then 1 else 0) =
      (if G.Adj (hG.cn f c2) (hG.cn f' c4) then 1 else 0) :=
    if_congr (by rw [L _ f2 p2]; tauto) rfl rfl
  have w3 : (if ¬ Far G c0 c1 c2 c3 c4 (hG.cn (hG.cn f c3) f') then 1 else 0) =
      (if G.Adj (hG.cn f c3) (hG.cn f' c1) then 1 else 0) :=
    if_congr (by rw [L _ f3 p3]; tauto) rfl rfl
  rw [w1, w2, w3, w4]; omega

end Moore
end HSUnique
