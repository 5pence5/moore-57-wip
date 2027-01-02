import UniformPaths.Match
import UniformPaths.Join

/-!
# A closed trail through all pieces

Edges `e : E` join the pieces `p e` and `q e`. From two disjoint connected sets of edges we get a
closed trail that visits every piece and uses every edge at most once.
-/

open Finset Classical Submodule

namespace UniformPaths

section trail

variable {P E : Type*} (p q : E → P)

/-- Ends of an edge with a direction. -/
def src (d : E × Bool) : P := if d.2 then p d.1 else q d.1
def tgt (d : E × Bool) : P := if d.2 then q d.1 else p d.1

/-- A list of steps from `a` to `b`. -/
def Tr (a b : P) : List (E × Bool) → Prop
  | [] => a = b
  | d :: l => src p q d = a ∧ Tr (tgt p q d) b l

noncomputable def dl (x : P) : P → ZMod 2 := Pi.single x 1

noncomputable def uu (e : E) : P → ZMod 2 := dl (p e) + dl (q e)

variable {p q}

lemma two_dl (w : P → ZMod 2) : w + w = 0 := by
  ext x; exact CharTwo.add_self_eq_zero _

lemma uu_dart (d : E × Bool) : uu p q d.1 = dl (src p q d) + dl (tgt p q d) := by
  unfold uu src tgt; rcases d with ⟨e, _ | _⟩ <;> simp [add_comm]

lemma Tr.append {a b c : P} {l l' : List (E × Bool)} (h : Tr p q a b l) (h' : Tr p q b c l') :
    Tr p q a c (l ++ l') := by
  induction l generalizing a with
  | nil => cases h; exact h'
  | cons d l ih => exact ⟨h.1, ih h.2⟩

lemma Tr.sum {a b : P} {l : List (E × Bool)} (h : Tr p q a b l) :
    (l.map fun d => uu p q d.1).sum = dl a + dl b := by
  induction l generalizing a with
  | nil => cases h; simp [two_dl]
  | cons d l ih =>
    rw [List.map_cons, List.sum_cons, ih h.2, uu_dart, h.1]
    have := two_dl (dl (tgt p q d))
    calc _ = dl a + dl b + (dl (tgt p q d) + dl (tgt p q d)) := by abel
      _ = _ := by rw [this, add_zero]

/-- Every visited piece splits the list. -/
lemma Tr.split {a b c : P} {l : List (E × Bool)} (h : Tr p q a b l)
    (hc : c = b ∨ ∃ d ∈ l, src p q d = c) :
    ∃ A B, l = A ++ B ∧ Tr p q a c A ∧ Tr p q c b B := by
  induction l generalizing a with
  | nil =>
    cases h
    rcases hc with rfl | ⟨d, hd, -⟩
    · exact ⟨[], [], rfl, rfl, rfl⟩
    · simp at hd
  | cons d l ih =>
    by_cases hca : a = c
    · subst hca; exact ⟨[], d :: l, rfl, rfl, h⟩
    · obtain ⟨A, B, rfl, h1, h2⟩ := ih h.2 (by
        rcases hc with h3 | ⟨d', hd', h3⟩
        · exact Or.inl h3
        · rcases List.mem_cons.1 hd' with rfl | hd'
          · exact absurd (h.1.symm.trans h3) hca
          · exact Or.inr ⟨d', hd', h3⟩)
      exact ⟨d :: A, B, rfl, ⟨h.1, h1⟩, h2⟩

lemma Tr.tgt_mem {a b : P} {l : List (E × Bool)} (h : Tr p q a b l) :
    ∀ d ∈ l, tgt p q d = b ∨ ∃ d' ∈ l, src p q d' = tgt p q d := by
  induction l generalizing a with
  | nil => simp
  | cons d l ih =>
    intro d' hd'
    rcases List.mem_cons.1 hd' with rfl | hd'
    · cases l with
      | nil => exact Or.inl h.2
      | cons d'' l => exact Or.inr ⟨d'', by simp, h.2.1⟩
    · exact (ih h.2 d' hd').imp id fun ⟨x, hx, e⟩ => ⟨x, List.mem_cons_of_mem _ hx, e⟩

/-- A set of edges whose only odd pieces are `a` and `b` contains a trail from `a` to `b`. -/
lemma trail_exists (n : ℕ) : ∀ (T : Finset E) (a b : P), #T = n →
    ∑ e ∈ T, uu p q e = dl a + dl b →
    ∃ l, Tr p q a b l ∧ (l.map Prod.fst).Nodup ∧ ∀ d ∈ l, d.1 ∈ T := by
  induction n with
  | zero =>
    intro T a b hT hs
    rw [card_eq_zero] at hT; subst hT
    refine ⟨[], ?_, by simp, by simp⟩
    by_contra hab
    have hab : a ≠ b := hab
    have := congrFun hs a
    simp [dl, hab] at this
  | succ n ih =>
    intro T a b hT hs
    by_cases hab : a = b
    · exact ⟨[], hab, by simp, by simp⟩
    obtain ⟨e, he, hea⟩ : ∃ e ∈ T, uu p q e a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have := congrFun hs a
      rw [Finset.sum_apply, sum_eq_zero hcon] at this
      simp [dl, hab] at this
    obtain ⟨i, hi⟩ : ∃ i, src p q (e, i) = a := by
      by_contra hcon
      push Not at hcon
      have h1 := hcon true; have h2 := hcon false
      simp only [src, ite_true] at h1
      simp only [src, Bool.false_eq_true, ite_false] at h2
      exact hea (by simp [uu, dl, h1.symm, h2.symm])
    have h1 : ∑ x ∈ T.erase e, uu p q x = dl (tgt p q (e, i)) + dl b := by
      have h2 := add_sum_erase T (uu p q) he
      rw [hs, uu_dart (e, i), hi] at h2
      have h3 := congrArg (fun w => dl a + dl (tgt p q (e, i)) + w) h2
      beta_reduce at h3
      rw [← add_assoc, two_dl, zero_add] at h3
      rw [h3]
      calc _ = (dl a + dl a) + (dl (tgt p q (e, i)) + dl b) := by abel
        _ = _ := by rw [two_dl, zero_add]
    obtain ⟨l, k1, k2, k3⟩ := ih (T.erase e) _ b (by rw [card_erase_of_mem he]; omega) h1
    refine ⟨(e, i) :: l, ⟨hi, k1⟩, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, k2⟩
      obtain ⟨d, hd, e'⟩ := List.mem_map.1 h
      have e' : d.1 = e := e'
      exact notMem_erase e T (e' ▸ k3 d hd)
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact he
      · exact mem_of_mem_erase (k3 d hd)

/-- A connected set of edges, even at every piece, has a closed trail through all pieces. -/
theorem closed_trail [Fintype P] (T : Finset E) (q₀ : P)
    (even : ∑ e ∈ T, uu p q e = 0)
    (conn : ∀ X : Finset P, q₀ ∈ X → X ≠ univ → ∃ e ∈ T, ∃ i, src p q (e, i) ∈ X ∧
      tgt p q (e, i) ∉ X) :
    ∃ l, Tr p q q₀ q₀ l ∧ (l.map Prod.fst).Nodup ∧ (∀ d ∈ l, d.1 ∈ T) ∧
      ∀ c, c = q₀ ∨ ∃ d ∈ l, src p q d = c := by
  suffices key : ∀ n, ∀ l, Tr p q q₀ q₀ l → (l.map Prod.fst).Nodup → (∀ d ∈ l, d.1 ∈ T) →
      Fintype.card P ≤ n + #(insert q₀ (l.map (src p q)).toFinset) →
      ∃ l, Tr p q q₀ q₀ l ∧ (l.map Prod.fst).Nodup ∧ (∀ d ∈ l, d.1 ∈ T) ∧
      ∀ c, c = q₀ ∨ ∃ d ∈ l, src p q d = c from
    key (Fintype.card P) [] rfl (by simp) (by simp) (by omega)
  intro n
  induction n with
  | zero =>
    intro l h1 h2 h3 h4
    refine ⟨l, h1, h2, h3, fun c => ?_⟩
    have : insert q₀ (l.map (src p q)).toFinset = univ := by
      rw [← card_eq_iff_eq_univ]
      exact le_antisymm (card_le_univ _) (by omega)
    have := mem_univ c
    rw [← ‹insert q₀ _ = univ›] at this
    simpa using this
  | succ n ih =>
    intro l h1 h2 h3 h4
    set X := insert q₀ (l.map (src p q)).toFinset with hX
    have hXm : ∀ c, c ∈ X ↔ c = q₀ ∨ ∃ d ∈ l, src p q d = c := by intro c; simp [hX]
    by_cases hXu : X = univ
    · exact ⟨l, h1, h2, h3, fun c => (hXm c).1 (hXu ▸ mem_univ c)⟩
    obtain ⟨e, he, i, hs, ht⟩ := conn X (by simp [hX]) hXu
    set a := src p q (e, i) with ha
    set b := tgt p q (e, i) with hb
    set T₁ := T \ (l.map Prod.fst).toFinset with hT₁
    have hel : ∀ d ∈ l, d.1 ≠ e := by
      rintro ⟨e', j⟩ hd rfl
      have k1 : src p q (e', j) ∈ X := (hXm _).2 (Or.inr ⟨_, hd, rfl⟩)
      have k2 : tgt p q (e', j) ∈ X := (hXm _).2 (h1.tgt_mem _ hd)
      apply ht
      rcases i with _ | _ <;> rcases j with _ | _ <;> simp_all [src, tgt]
    have heT₁ : e ∈ T₁ := by
      rw [hT₁, mem_sdiff]; refine ⟨he, fun h => ?_⟩
      obtain ⟨d, hd, e'⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      exact hel d hd e'
    have s1 : ∑ x ∈ T₁, uu p q x = 0 := by
      have k1 : ∑ x ∈ (l.map Prod.fst).toFinset, uu p q x = 0 := by
        rw [List.sum_toFinset _ h2, List.map_map]
        have := h1.sum
        rw [two_dl] at this; exact this
      have k2 : (l.map Prod.fst).toFinset ⊆ T := by
        intro x hx
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
        exact h3 d hd
      have := sum_sdiff k2 (f := uu p q)
      rwa [k1, even, add_zero] at this
    have s2 : ∑ x ∈ T₁.erase e, uu p q x = dl b + dl a := by
      have k := add_sum_erase T₁ (uu p q) heT₁
      rw [s1, uu_dart (e, i), ← ha, ← hb] at k
      have h3 := congrArg (fun w => dl b + dl a + w) k
      simp only [add_zero] at h3
      rw [← h3]
      calc _ = (dl a + dl a) + (dl b + dl b) + ∑ x ∈ T₁.erase e, uu p q x := by
            rw [two_dl, two_dl]; simp
        _ = _ := by abel
    obtain ⟨l', k1, k2, k3⟩ := trail_exists _ _ b a rfl s2
    obtain ⟨A, B, rfl, j1, j2⟩ := h1.split ((hXm a).1 hs)
    have hl' : ∀ d ∈ l', d.1 ∈ T ∧ d.1 ∉ ((A ++ B).map Prod.fst) ∧ d.1 ≠ e := by
      intro d hd
      have := k3 d hd
      rw [mem_erase, hT₁, mem_sdiff, List.mem_toFinset] at this
      exact ⟨this.2.1, this.2.2, this.1⟩
    have hperm : (A ++ ((e, i) :: l') ++ B).Perm (((e, i) :: l') ++ (A ++ B)) := by
      rw [List.append_assoc]
      exact (List.perm_append_comm_assoc _ _ _)
    refine ih (A ++ ((e, i) :: l') ++ B)
      ((j1.append (show Tr p q a a ((e, i) :: l') from ⟨rfl, k1⟩)).append j2) ?_ ?_ ?_
    · rw [(hperm.map Prod.fst).nodup_iff, List.map_append, List.nodup_append, List.map_cons,
        List.nodup_cons]
      refine ⟨⟨fun h => ?_, k2⟩, h2, ?_⟩
      · obtain ⟨d, hd, e'⟩ := List.mem_map.1 h
        exact (hl' d hd).2.2 e'
      · intro x hx y hy hxy
        subst hxy
        rcases List.mem_cons.1 hx with rfl | hx
        · obtain ⟨d, hd, e'⟩ := List.mem_map.1 hy
          exact hel d hd e'
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
          exact (hl' d hd).2.1 hy
    · intro d hd
      rcases List.mem_append.1 (hperm.mem_iff.1 hd) with hd | hd
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact he
        · exact (hl' d hd).1
      · exact h3 d hd
    · have hb' : b ∈ insert q₀ ((A ++ ((e, i) :: l') ++ B).map (src p q)).toFinset := by
        have : b = a ∨ ∃ d ∈ l', src p q d = b := by
          cases l' with
          | nil => exact Or.inl k1
          | cons d l' => exact Or.inr ⟨d, by simp, k1.1⟩
        rcases this with h | ⟨d, hd, h⟩
        · exact absurd (h ▸ hs) ht
        · refine mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨d, ?_, h⟩))
          simp [hd]
      have hsub : insert b X ⊆ insert q₀ ((A ++ ((e, i) :: l') ++ B).map (src p q)).toFinset := by
        refine insert_subset hb' (insert_subset_insert _ fun x hx => ?_)
        rw [List.mem_toFinset, List.mem_map] at hx ⊢
        obtain ⟨d, hd, h⟩ := hx
        exact ⟨d, hperm.mem_iff.2 (List.mem_append_right _ hd), h⟩
      have := card_le_card hsub
      rw [card_insert_of_notMem ht] at this
      omega

end trail

section base

variable {P E X : Type*} [Fintype P] (p q : E → P) (a b : E → X)

/-- Two copies of the edges, with vectors in two separate spaces. -/
noncomputable def vv (d : E × Bool) : P × Bool → ZMod 2 :=
  fun x => if x.2 = d.2 then uu p q d.1 x.1 else 0

variable {p q a b}

/-- A basis for two copies without common labels gives a connected even set of edges. -/
lemma even_of_basis (F : Finset (E × Bool))
    (hF : Good (ZMod 2) (vv p q) (fun d => a d.1) (fun d => b d.1) F)
    (span_all : ∀ d, vv p q d ∈ span (ZMod 2) (vv p q '' (F : Set (E × Bool)))) :
    ∃ T : Finset E, (∀ e ∈ T, ∀ f ∈ T, Meet a b e f → e = f) ∧ ∑ e ∈ T, uu p q e = 0 ∧
      ∀ Y : Finset P, (∃ e i, src p q (e, i) ∈ Y ∧ tgt p q (e, i) ∉ Y) →
        ∃ e ∈ T, ∃ i, src p q (e, i) ∈ Y ∧ tgt p q (e, i) ∉ Y := by
  set F₁ : Finset E := (F.filter fun d => d.2 = false).image Prod.fst with hF₁
  set F₂ : Finset E := (F.filter fun d => d.2 = true).image Prod.fst with hF₂
  have m₁ : ∀ e, e ∈ F₁ ↔ (e, false) ∈ F := by intro e; simp [hF₁]
  have m₂ : ∀ e, e ∈ F₂ ↔ (e, true) ∈ F := by intro e; simp [hF₂]
  have meet : ∀ e f i j, (e, i) ∈ F → (f, j) ∈ F → Meet a b e f → e = f ∧ i = j := by
    intro e f i j h1 h2 h
    have := hF.2 _ h1 _ h2 h
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  -- the second copy spans
  let pr : (P × Bool → ZMod 2) →ₗ[ZMod 2] (P → ZMod 2) :=
    { toFun := fun w x => w (x, true), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h2 : ∀ e, uu p q e ∈ span (ZMod 2) (uu p q '' (F₂ : Set E)) := by
    intro e
    have h := Submodule.mem_map_of_mem (f := pr) (span_all (e, true))
    rw [Submodule.map_span] at h
    have e1 : pr (vv p q (e, true)) = uu p q e := by ext x; simp [pr, vv]
    rw [e1] at h
    refine (span_le.2 ?_) h
    rintro _ ⟨_, ⟨⟨f, i⟩, hf, rfl⟩, rfl⟩
    rcases i with _ | _
    · have : pr (vv p q (f, false)) = 0 := by ext x; simp [pr, vv]
      rw [this]; exact zero_mem _
    · have : pr (vv p q (f, true)) = uu p q f := by ext x; simp [pr, vv]
      rw [this]; exact subset_span ⟨f, (m₂ f).2 hf, rfl⟩
  obtain ⟨J, hJ, hJs⟩ : ∃ J ⊆ F₂, ∑ e ∈ J, uu p q e = ∑ e ∈ F₁, uu p q e := by
    have h := Submodule.sum_mem _ (t := F₁) (f := uu p q) fun e _ => h2 e
    rw [Submodule.mem_span_image_finset_iff_exists_fun'] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨F₂.filter fun e => c e ≠ 0, filter_subset _ _, ?_⟩
    rw [← hc, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases this (c e) with h | h <;> simp [h]
  have hdis : Disjoint F₁ J := by
    rw [disjoint_left]
    intro e h1 h3
    have := (meet e e _ _ ((m₁ e).1 h1) ((m₂ e).1 (hJ h3)) (Or.inl rfl)).2
    simp at this
  refine ⟨F₁ ∪ J, ?_, ?_, ?_⟩
  · intro e he f hf h
    have : ∀ e ∈ F₁ ∪ J, ∃ i, (e, i) ∈ F := by
      intro e he
      rcases mem_union.1 he with he | he
      · exact ⟨_, (m₁ e).1 he⟩
      · exact ⟨_, (m₂ e).1 (hJ he)⟩
    obtain ⟨i, hi⟩ := this e he
    obtain ⟨j, hj⟩ := this f hf
    exact (meet e f i j hi hj h).1
  · rw [sum_union hdis, hJs]; exact two_dl _
  · rintro Y ⟨e, i, hs, ht⟩
    by_contra hcon
    push Not at hcon
    let φ : (P × Bool → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w => ∑ x ∈ Y, w (x, false)
        map_add' := fun _ _ => by simp [sum_add_distrib]
        map_smul' := fun _ _ => by simp [mul_sum] }
    have val : ∀ d : E × Bool, ∑ x ∈ Y, uu p q d.1 x =
        (if src p q d ∈ Y then 1 else 0) + if tgt p q d ∈ Y then 1 else 0 := by
      intro d
      rw [uu_dart d]
      simp [dl, sum_add_distrib, Pi.single_apply]
    have h0 : ∀ w ∈ span (ZMod 2) (vv p q '' (F : Set (E × Bool))), φ w = 0 := by
      intro w hw
      induction hw using span_induction with
      | mem w hw =>
        obtain ⟨⟨f, j⟩, hf, rfl⟩ := hw
        rcases j with _ | _
        · have : φ (vv p q (f, false)) = ∑ x ∈ Y, uu p q (f, true).1 x := by simp [φ, vv]
          rw [this, val]
          have hf' : f ∈ F₁ ∪ J := mem_union_left _ ((m₁ f).2 hf)
          have c1 := hcon f hf' true
          have c2 := hcon f hf' false
          have t1 : src p q (f, false) = tgt p q (f, true) := rfl
          have t2 : tgt p q (f, false) = src p q (f, true) := rfl
          rw [t1, t2] at c2
          by_cases k1 : src p q (f, true) ∈ Y
          · simp [k1, c1 k1]; decide
          · by_cases k2 : tgt p q (f, true) ∈ Y
            · exact absurd (c2 k2) k1
            · simp [k1, k2]
        · simp [φ, vv]
      | zero => exact map_zero φ
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [map_smul, hx, smul_zero]
    have h1 := h0 _ (span_all (e, false))
    have : φ (vv p q (e, false)) = ∑ x ∈ Y, uu p q (e, i).1 x := by simp [φ, vv]
    rw [this, val] at h1
    simp [hs, ht] at h1

end base

end UniformPaths
