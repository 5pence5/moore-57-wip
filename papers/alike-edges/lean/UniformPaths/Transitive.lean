import UniformPaths.Assemble
import UniformPaths.Orbits
import UniformPaths.Normal

/-!
# Vertex-transitive graphs with one rich class of edges

Let a group of automorphisms of the connected graph `G` be transitive on the vertices and preserve
the spanning `d`-regular subgraph `H`. If the components of `H` are good expanders, far from
bipartite, and `d` is at least a power of `log n`, then `G` has a Hamilton cycle.

The path theorem for expanders is a hypothesis, `PathCover a`. Nothing else is assumed.
-/

open Finset Classical Submodule

namespace UniformPaths

section count

variable {V Q X : Type*} [Fintype V] [Fintype Q] (π : V → Q) (lab : V → X) (s : ℕ)
  (O : ℕ → SimpleGraph V)

/-- The available edges, with their orbit and a direction. -/
abbrev Dart' := {e : Fin s × V × V // (O e.1).Adj e.2.1 e.2.2}

noncomputable def dd (i : Bool) (c : Q) : Q × Bool → ZMod 2 := fun x => if x.2 = i then dl c x.1 else 0

omit [Fintype Q] in
lemma vv_eq {E : Type*} (p q : E → Q) (d : E × Bool) :
    vv p q d = dd d.2 (p d.1) + dd d.2 (q d.1) := by
  ext x; simp only [vv, dd, uu, Pi.add_apply]; split_ifs <;> simp

omit [Fintype Q] in
lemma dd_two (i : Bool) (c : Q) : dd i c + dd i c = 0 := by
  ext x; exact CharTwo.add_self_eq_zero _

/-- The pieces that cannot be told from `c` in copy `i`. -/
noncomputable def qcl (U : Submodule (ZMod 2) (Q × Bool → ZMod 2)) (i : Bool) (c : Q) : Finset Q :=
  {c' | dd i c + dd i c' ∈ U}

variable {U : Submodule (ZMod 2) (Q × Bool → ZMod 2)}

lemma mem_qcl {i : Bool} {c c' : Q} : c' ∈ qcl U i c ↔ dd i c + dd i c' ∈ U := by simp [qcl]

lemma self_mem_qcl (i : Bool) (c : Q) : c ∈ qcl U i c := by
  rw [mem_qcl, dd_two]; exact zero_mem _

lemma qcl_eq {i : Bool} {c c' : Q} (h : c' ∈ qcl U i c) : qcl U i c' = qcl U i c := by
  rw [mem_qcl] at h
  ext x
  rw [mem_qcl, mem_qcl]
  have e1 : dd i c + dd i x = (dd i c + dd i c') + (dd i c' + dd i x) := by
    calc _ = dd i c + dd i x + (dd i c' + dd i c') := by rw [dd_two, add_zero]
      _ = _ := by abel
  constructor
  · intro h'; rw [e1]; exact add_mem h h'
  · intro h'
    rw [e1] at h'; exact (Submodule.add_mem_iff_right _ h).1 h'

/-- The classes that are not everything. -/
noncomputable def classes (U : Submodule (ZMod 2) (Q × Bool → ZMod 2)) : Finset (Bool × Finset Q) :=
  {z | z.2 ≠ univ ∧ ∃ c, z.2 = qcl U z.1 c}

lemma rank_le {E : Type*} (p q : E → Q) [Nonempty Q] :
    Module.finrank (ZMod 2) (span (ZMod 2) (Set.range (vv p q))) ≤
      Module.finrank (ZMod 2) U + #(classes U) := by
  let q₀ : Q := Classical.arbitrary Q
  let rep : Finset Q → Q := fun Y => if h : Y.Nonempty then h.choose else q₀
  have hrep : ∀ Y : Finset Q, Y.Nonempty → rep Y ∈ Y := fun Y h => by
    simp only [rep, h, dite_true]; exact h.choose_spec
  let w : Bool × Finset Q → (Q × Bool → ZMod 2) := fun z => dd z.1 (rep z.2) + dd z.1 q₀
  let S := span (ZMod 2) (((classes U).image w : Finset _) : Set (Q × Bool → ZMod 2))
  have one : ∀ i c, dd i c + dd i q₀ ∈ U ⊔ S := by
    intro i c
    by_cases h : qcl U i c = univ
    · exact Submodule.mem_sup_left (mem_qcl.1 (h ▸ mem_univ q₀))
    · have h1 := mem_qcl.1 (hrep _ ⟨c, self_mem_qcl (U := U) i c⟩)
      have h2 : w (i, qcl U i c) ∈ S := subset_span (by
        exact_mod_cast mem_image_of_mem w (by simp only [classes, mem_filter, mem_univ, true_and]
                                              exact ⟨h, c, rfl⟩))
      have h3 := add_mem (Submodule.mem_sup_left (T := S) h1) (Submodule.mem_sup_right (S := U) h2)
      have e : dd i c + dd i (rep (qcl U i c)) + w (i, qcl U i c) = dd i c + dd i q₀ := by
        simp only [w]
        calc _ = dd i c + dd i q₀ + (dd i (rep (qcl U i c)) + dd i (rep (qcl U i c))) := by abel
          _ = _ := by rw [dd_two, add_zero]
      rwa [e] at h3
  have hle : span (ZMod 2) (Set.range (vv p q)) ≤ U ⊔ S := by
    rw [span_le]
    rintro _ ⟨d, rfl⟩
    have := add_mem (one d.2 (p d.1)) (one d.2 (q d.1))
    rw [vv_eq]
    have e : dd d.2 (p d.1) + dd d.2 q₀ + (dd d.2 (q d.1) + dd d.2 q₀) =
        dd d.2 (p d.1) + dd d.2 (q d.1) := by
      calc _ = dd d.2 (p d.1) + dd d.2 (q d.1) + (dd d.2 q₀ + dd d.2 q₀) := by abel
        _ = _ := by rw [dd_two, add_zero]
    rwa [e] at this
  calc _ ≤ Module.finrank (ZMod 2) (U ⊔ S : Submodule _ _) := Submodule.finrank_mono hle
    _ ≤ Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) S :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ _ := Nat.add_le_add_left ((finrank_span_finset_le_card _).trans card_image_le) _

variable {π lab s O}

/-- The edges with a label in `Z`. -/
lemma bad_card (k v g : ℕ) (hv : ∀ x, #{y | (O k).Adj x y} = v) (hg : ∀ z, #{x | lab x = z} ≤ g)
    (Z : Finset X) :
    #{e : V × V | (O k).Adj e.1 e.2 ∧ (lab e.1 ∈ Z ∨ lab e.2 ∈ Z)} ≤ 2 * (#Z * g * v) := by
  have h1 : #{e : V × V | (O k).Adj e.1 e.2 ∧ lab e.1 ∈ Z} ≤ #Z * g * v := by
    have c1 : #{x | lab x ∈ Z} ≤ #Z * g := by
      refine (card_le_mul_card_image_of_maps_to (f := lab) (t := Z) (fun x hx => by simpa using hx)
        g fun z _ => ?_).trans (by rw [mul_comm])
      refine (card_le_card ?_).trans (hg z)
      intro x hx; simp only [mem_filter] at hx ⊢; exact ⟨mem_univ _, hx.2⟩
    refine (card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := {x | lab x ∈ Z})
      (fun e he => by simp only [mem_filter, mem_univ, true_and] at he ⊢; exact he.2) v
      fun x _ => ?_).trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ c1)
    rw [← hv x]
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h ⊢
      obtain ⟨⟨h, -⟩, rfl⟩ := h; exact h
    · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h h' e
      rw [h.2, h'.2, e]
  have h2 : #{e : V × V | (O k).Adj e.1 e.2 ∧ lab e.2 ∈ Z} ≤ #Z * g * v := by
    refine le_trans ?_ h1
    refine card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
    rintro ⟨a, b⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.swap] at h ⊢
    exact ⟨h.1.symm, h.2⟩
  calc _ ≤ #(({e : V × V | (O k).Adj e.1 e.2 ∧ lab e.1 ∈ Z} : Finset (V × V)) ∪
        ({e : V × V | (O k).Adj e.1 e.2 ∧ lab e.2 ∈ Z} : Finset (V × V))) := by
        refine card_le_card fun e he => ?_
        simp only [mem_filter, mem_univ, true_and, mem_union] at he ⊢; tauto
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by omega

/-- **The closed trail.** -/
theorem trail_of_cuts [Nonempty Q] (v : ℕ → ℕ) (h g : ℕ)
    (reg : ∀ i < s, (∀ x, #{y | (O i).Adj x y} = v i) ∧ 1 ≤ v i)
    (cuts : ∀ Y : Finset Q, Y.Nonempty → Y ≠ univ →
      ∃ i < s, 2 * h * v i ≤ bd (O i) ({x | π x ∈ Y} : Finset V))
    (hg : ∀ z, #{x | lab x = z} ≤ g) (big : 16 * s * g < h) (q₀ : Q) :
    ∃ l : List (Dart' s O × Bool),
      Tr (fun e => π e.1.2.1) (fun e => π e.1.2.2) q₀ q₀ l ∧ (l.map Prod.fst).Nodup ∧
      (∀ d ∈ l, ∀ d' ∈ l, Meet (fun e : Dart' s O => lab e.1.2.1) (fun e => lab e.1.2.2) d.1 d'.1 →
        d.1 = d'.1) ∧
      ∀ c, c = q₀ ∨ ∃ d ∈ l, src (fun e => π e.1.2.1) (fun e => π e.1.2.2) d = c := by
  let p : Dart' s O → Q := fun e => π e.1.2.1
  let q : Dart' s O → Q := fun e => π e.1.2.2
  obtain ⟨F, hF, hspan⟩ := exists_basis (K := ZMod 2) (v := vv p q)
    (a := fun d : Dart' s O × Bool => lab d.1.1.2.1) (b := fun d => lab d.1.1.2.2) (by
    intro I Z hI ⟨e₀, he₀⟩ hZ
    by_contra hcon
    have hcon : ∀ e, vv p q e ∉ span (ZMod 2) (vv p q '' (I : Set _)) →
        lab e.1.1.2.1 ∈ Z ∨ lab e.1.1.2.2 ∈ Z := by
      intro e he
      by_contra h'
      push Not at h'
      exact hcon ⟨e, he, h'.1, h'.2⟩
    set U := span (ZMod 2) (vv p q '' (I : Set (Dart' s O × Bool))) with hU
    have hUr : Module.finrank (ZMod 2) U = #I := by
      have := finrank_span_eq_card (R := ZMod 2) (b := fun x : I => vv p q x) hI
      rw [Fintype.card_coe] at this
      rw [← this, hU, Set.image_eq_range]; rfl
    have hr := rank_le (U := U) p q
    rw [hUr] at hr
    have hpos : 0 < #(classes U) := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      rw [h0, ← hUr, add_zero] at hr
      have : U = span (ZMod 2) (Set.range (vv p q)) :=
        Submodule.eq_of_le_of_finrank_le (span_mono (Set.image_subset_range _ _)) hr
      exact he₀ (this ▸ subset_span ⟨e₀, rfl⟩)
    -- each class chooses an orbit
    have ch : ∀ z : Bool × Finset Q, ∃ i, z ∈ classes U → i < s ∧
        2 * h * v i ≤ bd (O i) ({x | π x ∈ z.2} : Finset V) := by
      intro z
      by_cases hz : z ∈ classes U
      · have hz' := hz
        simp only [classes, mem_filter, mem_univ, true_and] at hz'
        obtain ⟨h1, c, h2⟩ := hz'
        obtain ⟨i, hi⟩ := cuts z.2 (h2 ▸ ⟨c, self_mem_qcl _ _⟩) h1
        exact ⟨i, fun _ => hi⟩
      · exact ⟨0, fun h => absurd h hz⟩
    choose κ hκ using ch
    have each : ∀ k < s, h * #{z ∈ classes U | κ z = k} ≤ 4 * (#Z * g) := by
      intro k hk
      obtain ⟨hv, hv1⟩ := reg k hk
      set D := ({z ∈ classes U | κ z = k} : Finset (Bool × Finset Q)) with hD
      have s1 : 2 * h * v k * #D ≤ ∑ z ∈ D, bd (O k) ({x | π x ∈ z.2} : Finset V) := by
        rw [mul_comm, ← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun z hz => ?_
        obtain ⟨h1, h2⟩ := mem_filter.1 hz
        have := (hκ z h1).2; rwa [h2] at this
      have s2 : ∑ z ∈ D, bd (O k) ({x | π x ∈ z.2} : Finset V) ≤
          ∑ e : V × V, if (O k).Adj e.1 e.2 ∧ (lab e.1 ∈ Z ∨ lab e.2 ∈ Z) then 4 else 0 := by
        simp only [bd_sum]
        rw [sum_comm]
        refine sum_le_sum fun e _ => ?_
        simp only [mem_filter, mem_univ, true_and]
        by_cases hadj : (O k).Adj e.1 e.2
        swap
        · simp [hadj]
        have four : ∑ z ∈ D, (if (O k).Adj e.1 e.2 ∧ ¬(π e.1 ∈ z.2 ↔ π e.2 ∈ z.2) then 1 else 0)
            ≤ 4 := by
          rw [← card_filter]
          have : ({z ∈ D | (O k).Adj e.1 e.2 ∧ ¬(π e.1 ∈ z.2 ↔ π e.2 ∈ z.2)} :
              Finset (Bool × Finset Q)) ⊆ {(false, qcl U false (π e.1)), (true, qcl U true (π e.1)),
                (false, qcl U false (π e.2)), (true, qcl U true (π e.2))} := by
            rintro ⟨i, Y⟩ hz
            simp only [hD, classes, mem_filter, mem_univ, true_and] at hz
            obtain ⟨⟨⟨-, c, rfl⟩, -⟩, -, hx⟩ := hz
            have : π e.1 ∈ qcl U i c ∨ π e.2 ∈ qcl U i c := by tauto
            rcases this with h' | h' <;> rw [← qcl_eq h'] <;> cases i <;> simp
          exact (card_le_card this).trans card_le_four
        by_cases hbad : lab e.1 ∈ Z ∨ lab e.2 ∈ Z
        · simpa [hadj, hbad] using four
        · have : ∀ z ∈ D, ¬ ((O k).Adj e.1 e.2 ∧ ¬(π e.1 ∈ z.2 ↔ π e.2 ∈ z.2)) := by
            rintro ⟨i, Y⟩ hz ⟨-, hx⟩
            simp only [hD, classes, mem_filter, mem_univ, true_and] at hz
            obtain ⟨⟨-, c, rfl⟩, -⟩ := hz
            have hne : dd i (π e.1) + dd i (π e.2) ∉ U := by
              intro h'
              have h1 := mem_qcl.2 h'
              have h2 := qcl_eq h1
              apply hx
              constructor
              · intro h3; rw [← qcl_eq h3]; exact h1
              · intro h3; rw [← qcl_eq h3, h2]; exact self_mem_qcl _ _
            refine hbad (hcon (⟨(⟨k, hk⟩, e.1, e.2), hadj⟩, i) ?_)
            rw [vv_eq]; exact hne
          rw [sum_eq_zero fun z hz => ite_eq_right (this z hz)]; exact Nat.zero_le _
      have s3 : (∑ e : V × V, if (O k).Adj e.1 e.2 ∧ (lab e.1 ∈ Z ∨ lab e.2 ∈ Z) then 4 else 0) ≤
          4 * (2 * (#Z * g * v k)) := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left _ (bad_card k (v k) g hv hg Z)
      have s4 := s1.trans (s2.trans s3)
      have : (h * #D) * (2 * v k) ≤ (4 * (#Z * g)) * (2 * v k) := by nlinarith
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have tot : #(classes U) = ∑ k ∈ range s, #{z ∈ classes U | κ z = k} :=
      card_eq_sum_card_fiberwise fun z hz => by
        have := (hκ z hz).1; simpa using this
    have all : h * #(classes U) ≤ s * (4 * (#Z * g)) := by
      rw [tot, mul_sum]
      refine (sum_le_sum fun k hk => each k (mem_range.1 hk)).trans ?_
      rw [sum_const, card_range, smul_eq_mul]
    have hZ' : #Z ≤ 4 * #(classes U) := hZ.trans (by omega)
    have : h * #(classes U) ≤ (16 * s * g) * #(classes U) := by
      refine all.trans ?_
      calc s * (4 * (#Z * g)) ≤ s * (4 * (4 * #(classes U) * g)) := by gcongr
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_right this hpos
    omega)
  obtain ⟨T, t1, t2, t3⟩ := even_of_basis (a := fun e : Dart' s O => lab e.1.2.1)
    (b := fun e => lab e.1.2.2) F hF hspan
  obtain ⟨l, l1, l2, l3, l4⟩ := closed_trail T q₀ t2 (fun Y hY hYu => by
    apply t3 Y
    obtain ⟨i, hi, hc⟩ := cuts Y ⟨q₀, hY⟩ hYu
    have hpos : 0 < bd (O i) ({x | π x ∈ Y} : Finset V) := by
      have := (reg i hi).2
      have : 0 < 2 * h * v i := by have : 0 < h := by omega
                                   positivity
      omega
    obtain ⟨⟨x, y⟩, he⟩ := card_pos.1 hpos
    simp only [mem_filter, mem_univ, true_and] at he
    by_cases hx : π x ∈ Y
    · exact ⟨⟨(⟨i, hi⟩, x, y), he.1⟩, true, hx, fun h => he.2 ⟨fun _ => h, fun _ => hx⟩⟩
    · refine ⟨⟨(⟨i, hi⟩, x, y), he.1⟩, false, ?_, hx⟩
      by_contra h'
      exact he.2 ⟨fun h => absurd h hx, fun h => absurd h h'⟩)
  exact ⟨l, l1, l2, fun d hd d' hd' hm => t1 _ (l3 d hd) _ (l3 d' hd') hm, l4⟩

end count

/-- Labels: each piece of size `h` is cut into groups of size at most `g`. -/
lemma labels_exist {V Q : Type*} [Fintype V] (π : V → Q) (h g : ℕ) (hg : 0 < g)
    (hh : ∀ q, #{v | π v = q} ≤ h) :
    ∃ lab : V → Q × ℕ, (∀ v, (lab v).1 = π v) ∧ (∀ z, #{v | lab v = z} ≤ g) ∧
      ∀ v, (lab v).2 < h / g + 1 := by
  have hq : ∀ q, ∃ f : V → ℕ, (∀ v, π v = q → f v < h) ∧
      ∀ v w, π v = q → π w = q → f v = f w → v = w := by
    intro q
    let e := ({v | π v = q} : Finset V).equivFin
    refine ⟨fun v => if hv : v ∈ ({v | π v = q} : Finset V) then (e ⟨v, hv⟩ : ℕ) else 0, ?_, ?_⟩
    · intro v hv
      have hv' : v ∈ ({v | π v = q} : Finset V) := by simpa using hv
      simp only [hv', dite_true]
      exact (e _).2.trans_le (hh q)
    · intro v w hv hw hvw
      have hv' : v ∈ ({v | π v = q} : Finset V) := by simpa using hv
      have hw' : w ∈ ({v | π v = q} : Finset V) := by simpa using hw
      simp only [hv', hw', dite_true] at hvw
      exact congrArg Subtype.val (e.injective (Fin.ext hvw))
  choose f hf1 hf2 using hq
  refine ⟨fun v => (π v, f (π v) v / g), fun _ => rfl, ?_, fun v => ?_⟩
  · rintro ⟨q, j⟩
    calc _ ≤ #(Finset.Ico (j * g) (j * g + g)) := by
          refine card_le_card_of_injOn (fun v => f q v) ?_ ?_
          · intro v hv
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq] at hv
            obtain ⟨rfl, rfl⟩ := hv
            simp only [coe_Ico, Set.mem_Ico]
            have h1 := Nat.div_add_mod (f (π v) v) g
            have h2 := Nat.mod_lt (f (π v) v) hg
            rw [mul_comm] at h1
            omega
          · intro v hv w hw hvw
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq] at hv hw
            exact hf2 q v w hv.1 hw.1 hvw
      _ = g := by simp
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right (hf1 _ v rfl).le)

/-- **Theorem 7.1, without analysis.** `c` bounds the number of paths needed in a piece. -/
theorem transitive_join {V : Type} [Fintype V] (G H : SimpleGraph V) (hG : G.Connected)
    (hHG : H ≤ G) (trans : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y) (h3 : 3 ≤ Fintype.card V)
    (edge : ∃ x y, H.Adj x y) (c : ℕ) (hc : ∀ t, 2 ^ t ≤ Fintype.card V → 32 * t + 3 ≤ c)
    (hsize : ∀ q : H.ConnectedComponent, c ≤ #{v | H.connectedComponentMk v = q})
    (paths : ∀ (q : H.ConnectedComponent) (ι : Type) [Fintype ι] [Nonempty ι]
      (s e : ι → {v // H.connectedComponentMk v = q}), Function.Injective s →
      Function.Injective e → (∀ i j, s i ≠ e j) → Fintype.card ι ≤ c →
      ∃ P, Covers (H.comap (Subtype.val : {v // H.connectedComponentMk v = q} → V)) s e P) :
    G.IsHamiltonian := by
  have hne : Nonempty V := hG.nonempty
  obtain ⟨a, b, hab⟩ := edge
  let π : V → H.ConnectedComponent := H.connectedComponentMk
  have hπ : ∀ x y, π x = π y ↔ H.Reachable x y := fun x y => SimpleGraph.ConnectedComponent.eq
  set h := #{v | π v = π a} with hh
  have hHinv : Inv (Sym' G H) H := fun σ hσ => hσ.2
  have hpiece : ∀ q : H.ConnectedComponent, #{v | π v = q} = h := by
    intro q
    obtain ⟨x, rfl⟩ := q.exists_rep
    obtain ⟨σ, hσ, hx⟩ := trans a x
    symm
    refine card_bij (fun y _ => σ y) ?_ (fun _ _ _ _ h => σ.injective h) ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      have := (inv_reach hHinv hσ).2 ((hπ _ _).1 hy)
      rw [hx] at this; exact (hπ _ _).2 this
    · intro y hy
      refine ⟨σ.symm y, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      refine (hπ _ _).2 ((inv_reach hHinv hσ).1 ?_)
      rw [hx, Equiv.apply_symm_apply]; exact (hπ _ _).1 hy
  have hhX : ∀ X, Closed H X → X.Nonempty → h ≤ #X := by
    rintro X hX ⟨x, hx⟩
    rw [← hpiece (π x)]
    refine card_le_card fun y hy => ?_
    simp only [mem_filter, mem_univ, true_and] at hy
    exact closed_reach hX hx ((hπ _ _).1 hy).symm
  by_cases hone : ∀ x y, π x = π y
  · -- one piece
    refine assemble π 1 one_pos (fun _ => π a) (fun _ => a) (fun _ => b) H hHG h3 ?_ ?_ ?_ ?_ rfl
      ?_ ?_
    · intro j _; exact ⟨rfl, hone _ _, hHG hab⟩
    · intro i j hi hj _; omega
    · intro i j hi hj _; omega
    · intro i j _ _; exact hab.ne
    · intro v; exact ⟨0, one_pos, hone _ _⟩
    · intro q ι _ _ s e hs he hse hcard _
      refine paths q ι s e hs he hse (hcard.trans ((card_filter_le _ _).trans ?_))
      have := hc 0 (by rw [pow_zero]; omega)
      rw [card_range]; omega
  obtain ⟨s, O, v, hs, hO, hcut⟩ := stages hG trans h hhX
  have hcs := hc s hs
  have hhc : c ≤ h := hsize (π a)
  set M := 16 * s + 1 with hM
  set g := h / M with hg
  have hMpos : 0 < M := by omega
  have hg1 : 0 < g := Nat.div_pos (by omega) hMpos
  have hgM : g * M ≤ h := Nat.div_mul_le_self _ _
  have hgM' : h < (g + 1) * M := by
    have := Nat.lt_div_mul_add hMpos (a := h); rw [← hg] at this; rw [add_mul]; omega
  have hK : h / g + 1 ≤ 32 * s + 3 := by
    have : h / g < 2 * M + 1 := by
      rw [Nat.div_lt_iff_lt_mul hg1]
      have : (g + 1) * M ≤ 2 * g * M := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    omega
  obtain ⟨lab, lab1, lab2, lab3⟩ := labels_exist π h g hg1 (fun q => (hpiece q).le)
  obtain ⟨l, l1, l2, l3, l4⟩ := trail_of_cuts (π := π) (lab := lab) (s := s) (O := O) v h g
    (fun i hi => ⟨(hO i hi).2.1, (hO i hi).2.2.1⟩) (by
      intro Y hY hYu
      refine hcut _ ?_ ?_ ?_
      · intro x hx y hxy
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        rwa [← (hπ x y).2 hxy.reachable]
      · obtain ⟨q, hq⟩ := hY
        obtain ⟨x, rfl⟩ := q.exists_rep
        exact ⟨x, mem_filter.2 ⟨mem_univ _, hq⟩⟩
      · intro hu
        apply hYu
        rw [eq_univ_iff_forall] at hu ⊢
        intro q
        obtain ⟨x, rfl⟩ := q.exists_rep
        exact (mem_filter.1 (hu x)).2) (fun z => by convert lab2 z) (by
      have : 16 * s * g + g ≤ h := by calc _ = g * M := by rw [hM]; ring
                                        _ ≤ h := hgM
      omega) (π a)
  have hl : l ≠ [] := by
    rintro rfl
    apply hone
    intro x y
    have h1 := l4 (π x); have h2 := l4 (π y)
    simp at h1 h2; rw [h1, h2]
  refine assemble_trail π (fun e : Dart' s O => e.1.2.1) (fun e => e.1.2.2) lab ?_ ?_ H hHG h3
    (h / g + 1) l (π a) hl l1 l2 l3 ?_ ?_ ?_
  · intro e; exact (hO _ e.1.1.2).1 e.2
  · intro e he
    have := congrArg Prod.fst he
    rw [lab1, lab1] at this
    exact (hO _ e.1.1.2).2.2.2 _ _ e.2 ((hπ _ _).1 this)
  · intro w
    rcases l4 (π w) with h' | h'
    · rw [h']
      cases l with
      | nil => exact absurd rfl hl
      | cons d l => exact ⟨d, by simp, l1.1⟩
    · exact h'
  · intro q
    refine ⟨(range (h / g + 1)).image fun j => (q, j), card_image_le.trans (by simp), ?_⟩
    intro w hw
    refine mem_image.2 ⟨(lab w).2, mem_range.2 (lab3 w), ?_⟩
    rw [← hw, ← lab1 w]
  · intro q ι _ _ s' e hs' he hse hcard _
    exact paths q ι s' e hs' he hse (by omega)

/-- **Theorem 7.1.** A connected graph with a vertex-transitive group of automorphisms that preserves
a spanning `d`-regular subgraph `H` has a Hamilton cycle, if the components of `H` are
`γ`-expanders, `ε`-far from bipartite, and `d ≥ C (log n / (γ ε)) ^ (2a+1)`. -/
theorem transitive_hamiltonian (a : ℕ) (hp : PathCover a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G H : SimpleGraph V) (d : ℕ) (γ ε : ℝ),
      G.Connected → H ≤ G → (∀ x y, ∃ σ ∈ Sym' G H, σ x = y) → (∀ x, #{y | H.Adj x y} = d) →
      0 < γ → γ ≤ 1 → 0 < ε → ε ≤ 1 →
      (∀ q : H.ConnectedComponent,
        Expands (H.comap (Subtype.val : {v // H.connectedComponentMk v = q} → V)) d γ ∧
        FarFromBipartite (H.comap (Subtype.val : {v // H.connectedComponentMk v = q} → V)) d ε) →
      C * (Real.log (Fintype.card V) / (γ * ε)) ^ (2 * a + 1) ≤ d → G.IsHamiltonian := by
  obtain ⟨C₀, hC₀, hp⟩ := hp
  refine ⟨2 * C₀ * 50 ^ a + 50 * 2 ^ (2 * a + 1), by positivity, ?_⟩
  intro V _ G H d γ ε hG hHG trans hreg hγ hγ1 hε hε1 hpiece hd
  have hne : Nonempty V := hG.nonempty
  intro hcard1
  have hn2 : 2 ≤ Fintype.card V := by have := Fintype.card_pos (α := V); omega
  set n := Fintype.card V with hn
  set X := Real.log n / (γ * ε) with hX
  have hγε : 0 < γ * ε := mul_pos hγ hε
  have hγε1 : γ * ε ≤ 1 := mul_le_one₀ hγ1 hε.le hε1
  have hlog : 1 / 2 ≤ Real.log n := by
    have h1 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have := Real.log_two_gt_d9; linarith
  have hlogX : Real.log n ≤ X := by
    rw [hX, le_div_iff₀ hγε]; nlinarith
  have hXh : 1 / 2 ≤ X := hlog.trans hlogX
  have hX0 : 0 < X := by linarith
  have hpow : 1 ≤ 2 ^ (2 * a + 1) * X ^ (2 * a + 1) := by
    rw [← mul_pow]; exact one_le_pow₀ (by linarith)
  have hpowX : X ≤ 2 ^ (2 * a + 1) * X ^ (2 * a + 1) := by
    have h1 : 1 ≤ (2 * X) ^ (2 * a) := one_le_pow₀ (by linarith)
    calc X ≤ (2 * X) ^ (2 * a) * (2 * X) := by nlinarith
      _ = _ := by rw [← pow_succ, mul_pow]
  have hC0X : 0 ≤ 2 * C₀ * 50 ^ a * X ^ (2 * a + 1) := by positivity
  have hd' : 2 * C₀ * 50 ^ a * X ^ (2 * a + 1) + 50 * (2 ^ (2 * a + 1) * X ^ (2 * a + 1)) ≤ d := by
    calc _ = (2 * C₀ * 50 ^ a + 50 * 2 ^ (2 * a + 1)) * X ^ (2 * a + 1) := by ring
      _ ≤ _ := hd
  have hd50 : (50 : ℝ) ≤ d := by linarith
  have hdlog : 50 * Real.log n ≤ d := by linarith
  have hdN : 50 ≤ d := by exact_mod_cast hd50
  obtain ⟨x₀⟩ := hne
  obtain ⟨y₀, hy₀⟩ : ∃ y, H.Adj x₀ y := by
    have : 0 < #{y | H.Adj x₀ y} := by rw [hreg]; omega
    obtain ⟨y, hy⟩ := card_pos.1 this
    exact ⟨y, by simpa using hy⟩
  have hsize : ∀ q : H.ConnectedComponent, d < #{v | H.connectedComponentMk v = q} := by
    intro q
    obtain ⟨x, rfl⟩ := q.exists_rep
    rw [← hreg x]
    refine card_lt_card ⟨fun y hy => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact SimpleGraph.ConnectedComponent.eq.2 hy.symm.reachable
    · have := h (mem_filter.2 ⟨mem_univ x, rfl⟩)
      simp at this
  have hdn : d < n := (hsize (H.connectedComponentMk x₀)).trans_le (card_le_univ _)
  have hlog2 : ∀ t : ℕ, 2 ^ t ≤ n → (t : ℝ) ≤ 3 / 2 * Real.log n := by
    intro t ht
    have h1 : Real.log ((2 : ℝ) ^ t) ≤ Real.log n :=
      Real.log_le_log (by positivity) (by exact_mod_cast ht)
    rw [Real.log_pow] at h1
    have := Real.log_two_gt_d9
    have h2 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  have hlog1 : 3 ≤ Real.log n := by
    have h1 : Real.log ((2 : ℝ) ^ 5) ≤ Real.log n :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 ^ 5 ≤ n))
    rw [Real.log_pow] at h1
    have := Real.log_two_gt_d9
    push_cast at h1; linarith
  let c := ⌊50 * Real.log n⌋₊
  have hc : ∀ t, 2 ^ t ≤ n → 32 * t + 3 ≤ c := by
    intro t ht
    refine Nat.le_floor ?_
    have := hlog2 t ht
    push_cast; linarith
  have hcd : c ≤ d := by
    have : (c : ℝ) ≤ d := (Nat.floor_le (by linarith)).trans hdlog
    exact_mod_cast this
  refine transitive_join G H hG hHG trans (by omega) ⟨x₀, y₀, hy₀⟩ c hc
    (fun q => hcd.trans (hsize q).le) ?_ hcard1
  intro q ι _ _ s e hs he hse hι
  refine hp {v // H.connectedComponentMk v = q} _ d γ ε ι s e ?_ hγ hγ1 hε hε1 (hpiece q).1
    (hpiece q).2 hs he hse ?_
  · rintro ⟨x, hx⟩
    rw [← hreg x, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro y hy; simpa using hy
    · intro y hy
      have hy' : H.Adj x y := by simpa using hy
      refine ⟨⟨y, ?_⟩, by simpa using hy', rfl⟩
      rw [← hx]; exact SimpleGraph.ConnectedComponent.eq.2 hy'.symm.reachable
  · have h1 : (Fintype.card ι : ℝ) ≤ 50 * Real.log n :=
      (by exact_mod_cast hι : (Fintype.card ι : ℝ) ≤ c).trans (Nat.floor_le (by linarith))
    have hW : 1 ≤ Fintype.card {v // H.connectedComponentMk v = q} :=
      Fintype.card_pos_iff.2 ⟨s (Classical.arbitrary ι)⟩
    have h2 : Real.log (Fintype.card {v // H.connectedComponentMk v = q}) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast hW) (by exact_mod_cast Fintype.card_subtype_le _)
    have h2' : 0 ≤ Real.log (Fintype.card {v // H.connectedComponentMk v = q}) :=
      Real.log_nonneg (by exact_mod_cast hW)
    have h3 : Fintype.card ι * Real.log (Fintype.card {v // H.connectedComponentMk v = q}) /
        (γ * ε) ≤ 50 * X ^ 2 := by
      calc _ ≤ (50 * Real.log n) * Real.log n / (γ * ε) := by gcongr
        _ = 50 * Real.log n * X := by rw [hX]; ring
        _ ≤ 50 * X * X := by gcongr
        _ = _ := by ring
    calc _ ≤ C₀ * (50 * X ^ 2) ^ a := by gcongr
      _ = C₀ * 50 ^ a * X ^ (2 * a) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ C₀ * 50 ^ a * (X ^ (2 * a) * (2 * X)) := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) (by linarith)
      _ = 2 * C₀ * 50 ^ a * X ^ (2 * a + 1) := by rw [pow_succ]; ring
      _ ≤ d := by
          have : 0 ≤ 50 * (2 ^ (2 * a + 1) * X ^ (2 * a + 1)) := by positivity
          linarith

end UniformPaths
