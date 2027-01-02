import HamExp.Helpers

/-! Strands through the layers, as one partial map. -/
open Finset
namespace HamExp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- layers on one side: three end layers, and `t b` inner layers in bundle `b` -/
abbrev Nd (t : Fin 3 → ℕ) := Fin 3 ⊕ (Σ b : Fin 3, Fin (t b))

def bun {t : Fin 3 → ℕ} : Nd t → Fin 3
  | .inl b => b
  | .inr q => q.1

/-- the layer on side `Y` which follows a layer on side `X` -/
def nxt {t : Fin 3 → ℕ} : Nd t → Nd t
  | .inl b => if h : 0 < t b then .inr ⟨b, ⟨0, h⟩⟩ else .inl b
  | .inr ⟨b, i⟩ => if h : i.1 + 1 < t b then .inr ⟨b, ⟨i.1 + 1, h⟩⟩ else .inl b

def rX {t : Fin 3 → ℕ} : Nd t → ℕ
  | .inl _ => 0
  | .inr q => 2 * q.2.1 + 2
def rY {t : Fin 3 → ℕ} : Nd t → ℕ
  | .inl b => 2 * t b + 1
  | .inr q => 2 * q.2.1 + 1

lemma nxt_bun {t : Fin 3 → ℕ} (q : Nd t) : bun (nxt q) = bun q := by
  rcases q with b | ⟨b, i⟩ <;> simp only [nxt] <;> split_ifs <;> rfl

lemma nxt_rank {t : Fin 3 → ℕ} (q : Nd t) : rY (nxt q) = rX q + 1 := by
  rcases q with b | ⟨b, i⟩ <;> simp only [nxt] <;> split_ifs with h <;> simp only [rX, rY]
  all_goals omega

lemma rX_inj {t : Fin 3 → ℕ} {q q' : Nd t} (h1 : bun q = bun q') (h2 : rX q = rX q') : q = q' := by
  rcases q with b | ⟨b, i⟩ <;> rcases q' with b' | ⟨b', i'⟩ <;> simp only [bun, rX] at h1 h2
  · rw [h1]
  · omega
  · omega
  · subst h1; congr 2; exact Fin.ext (by omega)

lemma nxt_inj {t : Fin 3 → ℕ} : Function.Injective (nxt (t := t)) := by
  intro q q' h
  refine rX_inj ?_ ?_
  · rw [← nxt_bun q, ← nxt_bun q', h]
  · have := nxt_rank q; have := nxt_rank q'; rw [h] at *; omega

lemma nxt_surj {t : Fin 3 → ℕ} : Function.Surjective (nxt (t := t)) := Finite.surjective_of_injective nxt_inj

theorem strands {t : Fin 3 → ℕ} (SX SY : Nd t → Finset V) (Z : Finset V) {x0 y0 : V}
    (dX : ∀ q q', q ≠ q' → Disjoint (SX q) (SX q')) (dY : ∀ q q', q ≠ q' → Disjoint (SY q) (SY q'))
    (dXY : ∀ q q', Disjoint (SX q) (SY q'))
    (hx0 : ∀ q, x0 ∉ SX q ∧ x0 ∉ SY q) (hy0 : ∀ q, y0 ∉ SX q ∧ y0 ∉ SY q) (hxy : x0 ≠ y0)
    (hsp : (G.Adj x0 y0 ∧ Z = ∅) ∨ ∃ z, Z = {z} ∧ G.Adj x0 z ∧ G.Adj z y0)
    (hZ : ∀ z ∈ Z, ∀ q, z ∉ SX q ∧ z ∉ SY q)
    (hc : ∀ q q', bun q = bun q' → (SX q).card = (SY q').card)
    (hm1 : ∀ q q', bun q = bun q' → ∃ f : V → V, Set.InjOn f (SX q) ∧ ∀ x ∈ SX q, f x ∈ SY q' ∧ G.Adj x (f x))
    (hm2 : ∀ q q', bun q = bun q' → ∃ f : V → V, Set.InjOn f (SY q) ∧ ∀ x ∈ SY q, f x ∈ SX q' ∧ G.Adj x (f x)) :
    ∃ (f : V → V) (D : Finset V) (h : V → ℕ), (∀ x ∈ D, G.Adj x (f x)) ∧ Set.InjOn f D ∧
      (∀ x ∈ D, h (f x) = h x + 1) ∧
      (∀ v, v ∈ D ↔ (∃ q, v ∈ SX q) ∨ (∃ q, v ∈ SY (.inr q)) ∨ v = x0 ∨ v ∈ Z) ∧
      (∀ v, v ∈ D.image f ↔ (∃ q, v ∈ SY q) ∨ (∃ q, v ∈ SX (.inr q)) ∨ v = y0 ∨ v ∈ Z) := by
  classical
  -- the extra strand
  obtain ⟨K3, _, S3, T3, h3, a1, a2, a3, a4, a5, a6, a7⟩ : ∃ (K3 : Type) (_ : Fintype K3)
      (S3 T3 : K3 → Finset V) (h3 : V → ℕ),
      (∀ k k', k ≠ k' → Disjoint (S3 k) (S3 k')) ∧ (∀ k k', k ≠ k' → Disjoint (T3 k) (T3 k')) ∧
      (∀ k, (S3 k).card = (T3 k).card) ∧
      (∀ k, ∃ f : V → V, Set.InjOn f (S3 k) ∧ ∀ x ∈ S3 k, f x ∈ T3 k ∧ G.Adj x (f x)) ∧
      (∀ k, ∀ x ∈ S3 k, ∀ y ∈ T3 k, h3 y = h3 x + 1) ∧
      (∀ v, (∃ k, v ∈ S3 k) ↔ v = x0 ∨ v ∈ Z) ∧ (∀ v, (∃ k, v ∈ T3 k) ↔ v = y0 ∨ v ∈ Z) := by
    rcases hsp with ⟨h, rfl⟩ | ⟨z, rfl, h1, h2⟩
    · refine ⟨Unit, inferInstance, fun _ => {x0}, fun _ => {y0}, fun v => if v = x0 then 0 else 1,
        fun k k' h => absurd rfl h, fun k k' h => absurd rfl h, fun _ => by simp,
        fun _ => ⟨fun _ => y0, by simp, by simpa using h⟩, ?_, by simp, by simp⟩
      intro _ x hx y hy
      simp only [mem_singleton] at hx hy; subst hx hy; simp [hxy.symm]
    · have hzx : z ≠ x0 := h1.ne'
      have hzy : z ≠ y0 := h2.ne
      refine ⟨Bool, inferInstance, fun b => if b then {x0} else {z}, fun b => if b then {z} else {y0},
        fun v => if v = x0 then 0 else if v = z then 1 else 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k k' h; cases k <;> cases k' <;> simp_all [eq_comm]
      · intro k k' h; cases k <;> cases k' <;> simp_all [eq_comm]
      · intro k; cases k <;> simp
      · intro k; cases k
        · exact ⟨fun _ => y0, by simp, by simpa using h2⟩
        · exact ⟨fun _ => z, by simp, by simpa using h1⟩
      · intro k x hx y hy
        cases k <;> simp at hx hy <;> subst hx hy
        · simp [hzx, hxy.symm, hzy.symm]
        · simp [hzx]
      · intro v; simp [Bool.exists_bool, or_comm]
      · intro v; simp [Bool.exists_bool]
  have h3X : ∀ k q, Disjoint (S3 k) (SX q) ∧ Disjoint (S3 k) (SY q) := by
    intro k q
    constructor <;> rw [Finset.disjoint_left] <;> intro v hv hv' <;>
      rcases (a6 v).1 ⟨k, hv⟩ with rfl | h
    · exact (hx0 q).1 hv'
    · exact (hZ v h q).1 hv'
    · exact (hx0 q).2 hv'
    · exact (hZ v h q).2 hv'
  have h3Y : ∀ k q, Disjoint (T3 k) (SX q) ∧ Disjoint (T3 k) (SY q) := by
    intro k q
    constructor <;> rw [Finset.disjoint_left] <;> intro v hv hv' <;>
      rcases (a7 v).1 ⟨k, hv⟩ with rfl | h
    · exact (hy0 q).1 hv'
    · exact (hZ v h q).1 hv'
    · exact (hy0 q).2 hv'
    · exact (hZ v h q).2 hv'
  let K := Nd t ⊕ ((Σ b : Fin 3, Fin (t b)) ⊕ K3)
  let S : K → Finset V := Sum.elim SX (Sum.elim (fun q => SY (.inr q)) S3)
  let T : K → Finset V := Sum.elim (fun q => SY (nxt q)) (Sum.elim (fun q => SX (.inr q)) T3)
  have hS : ∀ k k', k ≠ k' → Disjoint (S k) (S k') := by
    rintro (q | q | k) (q' | q' | k') h
    · exact dX q q' (fun h' => h (by rw [h']))
    · exact dXY _ _
    · exact (h3X k' q).1.symm
    · exact (dXY _ _).symm
    · exact dY _ _ (fun h' => h (by rw [Sum.inr_injective h']))
    · exact (h3X k' _).2.symm
    · exact (h3X k q').1
    · exact (h3X k _).2
    · exact a1 k k' (fun h' => h (by rw [h']))
  have hT : ∀ k k', k ≠ k' → Disjoint (T k) (T k') := by
    rintro (q | q | k) (q' | q' | k') h
    · exact dY _ _ (fun h' => h (by rw [nxt_inj h']))
    · exact (dXY _ _).symm
    · exact (h3Y k' _).2.symm
    · exact dXY _ _
    · exact dX _ _ (fun h' => h (by rw [Sum.inr_injective h']))
    · exact (h3Y k' _).1.symm
    · exact (h3Y k _).2
    · exact (h3Y k _).1
    · exact a2 k k' (fun h' => h (by rw [h']))
  obtain ⟨f, f1, f2, f3⟩ := combine (G := G) S T hS hT
    (by
      rintro (q | q | k)
      · exact hc q _ (nxt_bun q).symm
      · exact (hc (.inr q) (.inr q) rfl).symm
      · exact a3 k)
    (by
      rintro (q | q | k)
      · exact hm1 q _ (nxt_bun q).symm
      · exact hm2 (.inr q) (.inr q) rfl
      · exact a4 k)
  obtain ⟨h, hh⟩ := exists_val (K := Nd t ⊕ (Nd t ⊕ Unit))
    (Sum.elim SX (Sum.elim SY fun _ => insert x0 (insert y0 Z)))
    (by
      have b1 : ∀ q, Disjoint (SX q) (insert x0 (insert y0 Z)) := by
        intro q; rw [Finset.disjoint_right]; intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · exact (hx0 q).1
        rcases mem_insert.1 hv with rfl | hv
        · exact (hy0 q).1
        · exact (hZ v hv q).1
      have b2 : ∀ q, Disjoint (SY q) (insert x0 (insert y0 Z)) := by
        intro q; rw [Finset.disjoint_right]; intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · exact (hx0 q).2
        rcases mem_insert.1 hv with rfl | hv
        · exact (hy0 q).2
        · exact (hZ v hv q).2
      rintro (q | q | k) (q' | q' | k') h
      · exact dX q q' (fun h' => h (by rw [h']))
      · exact dXY _ _
      · exact b1 q
      · exact (dXY _ _).symm
      · exact dY _ _ (fun h' => h (by rw [h']))
      · exact b2 q
      · exact (b1 q').symm
      · exact (b2 q').symm
      · exact absurd rfl h)
    (Sum.elim (fun q _ => rX q) (Sum.elim (fun q _ => rY q) fun _ v => h3 v))
  have hX : ∀ q, ∀ v ∈ SX q, h v = rX q := fun q => hh (.inl q)
  have hY : ∀ q, ∀ v ∈ SY q, h v = rY q := fun q => hh (.inr (.inl q))
  have h3' : ∀ v, (v = x0 ∨ v ∈ Z) ∨ (v = y0 ∨ v ∈ Z) → h v = h3 v := by
    intro v hv
    refine hh (.inr (.inr ())) v ?_
    simp only [Sum.elim_inr, mem_insert]; tauto
  refine ⟨f, univ.biUnion S, h, ?_, f2, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, _, hx⟩ := mem_biUnion.1 hx
    exact (f1 k x hx).2
  · intro x hx
    obtain ⟨k, _, hx⟩ := mem_biUnion.1 hx
    have hfx := (f1 k x hx).1
    rcases k with q | q | k
    · rw [hX q x hx, hY _ _ hfx, nxt_rank]
    · rw [hY _ x hx, hX _ _ hfx]; simp only [rX, rY]
    · rw [h3' x (Or.inl ((a6 x).1 ⟨k, hx⟩)), h3' _ (Or.inr ((a7 _).1 ⟨k, hfx⟩))]
      exact a5 k x hx _ hfx
  · intro v
    rw [← a6 v]
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨q | q | k, h⟩
      · exact Or.inl ⟨q, h⟩
      · exact Or.inr (Or.inl ⟨q, h⟩)
      · exact Or.inr (Or.inr ⟨k, h⟩)
    · rintro (⟨q, h⟩ | ⟨q, h⟩ | ⟨k, h⟩)
      · exact ⟨.inl q, h⟩
      · exact ⟨.inr (.inl q), h⟩
      · exact ⟨.inr (.inr k), h⟩
  · intro v
    rw [f3, ← a7 v]
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨q | q | k, h⟩
      · exact Or.inl ⟨_, h⟩
      · exact Or.inr (Or.inl ⟨q, h⟩)
      · exact Or.inr (Or.inr ⟨k, h⟩)
    · rintro (⟨q, h⟩ | ⟨q, h⟩ | ⟨k, h⟩)
      · obtain ⟨q', rfl⟩ := nxt_surj q
        exact ⟨.inl q', h⟩
      · exact ⟨.inr (.inl q), h⟩
      · exact ⟨.inr (.inr k), h⟩

end HamExp
