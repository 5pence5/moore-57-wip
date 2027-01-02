import PairCounts.One

/-!
# Which erased sets can be restored

`restore_thin`: an erased set of any size can be restored in only one way when its outside neighbours
see few of its vertices, apart from a part small enough for `restore_all`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PairCounts

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {A B : SimpleGraph V} {S : Finset V} {k l m M D t d n : ℕ}

theorem SRG.both_le (hA : SRG A k l m) (hl : l ≤ M) (hm : m ≤ M) {x y : V} (h : x ≠ y) :
    #{u | A.Adj u x ∧ A.Adj u y} ≤ M := by
  by_cases h1 : A.Adj x y
  · rw [hA.adj _ _ h1]; exact hl
  · rw [hA.non _ _ h h1]; exact hm

/-- Walks `y - i - x - j` with `i` erased and `x` not. -/
noncomputable def walks (G : SimpleGraph V) (S : Finset V) (y j : V) : Finset (V × V) :=
  {p | p.1 ∈ S ∧ G.Adj y p.1 ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 j}

/-- A trace with many points in `A` lies inside a trace in `B`. -/
theorem trace_sub (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S)
    (ht : ∀ x ∉ S, #{i ∈ S | B.Adj x i} ≤ t) (hd : ∀ y ∉ S, ∀ j ∈ S, ¬ B.Adj y j → #(walks B S y j) ≤ d)
    (hn : t * (d - 1) + 1 < n) {a : V} (ha : a ∈ S) (hna : n ≤ #(out A S a)) :
    ∃ j ∈ S, out A S a ⊆ out B S j := by
  have key : ∀ x ∈ out A S a, ∀ y ∈ out A S a, ∃ j ∈ S, x ∈ out B S j ∧ y ∈ out B S j := by
    intro x hx y hy
    rw [mem_out] at hx hy
    have := pairs hA hB h hx.1 hy.1
    have h1 : 0 < #{u ∈ S | A.Adj u x ∧ A.Adj u y} := card_pos.2 ⟨a, by simp [ha, hx.2, hy.2]⟩
    rw [this] at h1
    obtain ⟨j, hj⟩ := card_pos.1 h1
    rw [mem_filter] at hj
    exact ⟨j, hj.1, mem_out.2 ⟨hx.1, hj.2.1⟩, mem_out.2 ⟨hy.1, hj.2.2⟩⟩
  obtain ⟨x, hx⟩ : (out A S a).Nonempty := card_pos.1 (by omega)
  have hxS := (mem_out.1 hx).1
  obtain ⟨j, hj, hj2⟩ : ∃ j ∈ ({i ∈ S | B.Adj x i} : Finset V), d ≤ #((out A S a).erase x ∩ out B S j) := by
    by_contra hc; push Not at hc
    have sub : (out A S a).erase x ⊆ ({i ∈ S | B.Adj x i} : Finset V).biUnion
        fun j => (out A S a).erase x ∩ out B S j := fun y hy => by
      obtain ⟨j, hj, h1, h2⟩ := key x hx y (mem_of_mem_erase hy)
      exact mem_biUnion.2 ⟨j, mem_filter.2 ⟨hj, (mem_out.1 h1).2.symm⟩, mem_inter.2 ⟨hy, h2⟩⟩
    have h1 := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ (d - 1) fun j hj => by
      have := hc j hj; omega)
    rw [card_erase_of_mem hx] at h1
    have := Nat.mul_le_mul_right (d - 1) (ht x hxS)
    omega
  rw [mem_filter] at hj
  refine ⟨j, hj.1, fun y hy => ?_⟩
  by_contra hy'
  have hyS := (mem_out.1 hy).1
  have h1 := hd y hyS j hj.1 fun e => hy' (mem_out.2 ⟨hyS, e.symm⟩)
  have h2 : #(out A S a ∩ out B S j) ≤ #(walks B S y j) := by
    have : ∀ z ∈ out A S a ∩ out B S j, ∃ i, (i, z) ∈ walks B S y j := fun z hz => by
      rw [mem_inter] at hz
      obtain ⟨i, hi, h3, h4⟩ := key z hz.1 y hy
      refine ⟨i, ?_⟩
      simp only [walks, mem_filter, mem_univ, true_and]
      exact ⟨hi, (mem_out.1 h4).2.symm, (mem_out.1 h3).1, (mem_out.1 h3).2, (mem_out.1 hz.2).2.symm⟩
    choose! f hf using this
    exact card_le_card_of_injOn (fun z => (f z, z)) hf fun z _ z' _ e => (Prod.mk.inj e).2
  have h3 : #((out A S a).erase x ∩ out B S j) + 1 ≤ #(out A S a ∩ out B S j) := by
    have hx2 := mem_inter.2 ⟨hx, mem_out.2 ⟨hxS, hj.2.symm⟩⟩
    have e : (out A S a).erase x ∩ out B S j = (out A S a ∩ out B S j).erase x := by
      ext; simp only [mem_inter, mem_erase]; tauto
    rw [e, card_erase_of_mem hx2]
    have := card_pos.2 ⟨x, hx2⟩
    omega
  omega

/-- The number of erased neighbours. -/
theorem deg_split (hA : SRG A k l m) (a : V) : #{u ∈ S | A.Adj u a} + #(out A S a) = k := by
  rw [← hA.deg a, split S fun u => A.Adj u a]
  congr 2; ext u; simp [A.adj_comm]

/-- Edges between erased vertices with equal large traces. -/
theorem edge_big (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S) (hl : l ≤ M) (hm : m ≤ M)
    (hn : M * (k - n) < n) {a b : V} (ha : a ∈ S) (hb : b ∈ S) (ea : out A S a = out B S a)
    (eb : out A S b = out B S b) (na : n ≤ #(out A S a)) (nb : n ≤ #(out A S b)) (hab : A.Adj a b) :
    B.Adj a b := by
  by_contra hn'
  have sub : out A S b ⊆ ({u ∈ S | B.Adj u a} : Finset V).biUnion fun i => {z | B.Adj z b ∧ B.Adj z i} := by
    intro y hy
    have hy' := eb ▸ hy
    rw [mem_out] at hy hy'
    have hay : a ≠ y := fun e => hy.1 (e ▸ ha)
    have hadj : A.Adj a y ↔ B.Adj a y := by
      have := congrArg (y ∈ ·) ea; simpa [hy.1] using this
    have hout : ∀ u ∉ S, (A.Adj u a ↔ B.Adj u a) := fun u hu => by
      have := congrArg (u ∈ ·) ea; simpa [hu, A.adj_comm, B.adj_comm] using this
    have e1 : #{u | A.Adj u a ∧ A.Adj u y} = #{u | B.Adj u a ∧ B.Adj u y} := by
      by_cases h3 : A.Adj a y
      · rw [hA.adj _ _ h3, hB.adj _ _ (hadj.1 h3)]
      · rw [hA.non _ _ hay h3, hB.non _ _ hay fun h4 => h3 (hadj.2 h4)]
    have e2 : ({u ∈ Sᶜ | A.Adj u a ∧ A.Adj u y} : Finset V) = {u ∈ Sᶜ | B.Adj u a ∧ B.Adj u y} :=
      filter_congr fun u hu => by rw [h u y (mem_compl.1 hu) hy.1, hout u (mem_compl.1 hu)]
    rw [split S fun u => A.Adj u a ∧ A.Adj u y, split S fun u => B.Adj u a ∧ B.Adj u y, e2] at e1
    have h5 : 0 < #{u ∈ S | A.Adj u a ∧ A.Adj u y} := card_pos.2 ⟨b, by simp [hb, hab.symm, hy.2]⟩
    obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #{u ∈ S | B.Adj u a ∧ B.Adj u y})
    rw [mem_filter] at hi
    exact mem_biUnion.2 ⟨i, mem_filter.2 ⟨hi.1, hi.2.1⟩, by simp [hy'.2.symm, hi.2.2.symm]⟩
  have h1 := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ M fun i hi =>
    hB.both_le hl hm fun e => hn' (e ▸ (mem_filter.1 hi).2).symm)
  have h2 := deg_split (S := S) hB a
  rw [← ea] at h2
  have := Nat.mul_le_mul_right M (show #{u ∈ S | B.Adj u a} ≤ k - n by omega)
  rw [mul_comm] at hn
  omega

/-- **Which erased sets can be restored.** Two strongly regular graphs with the same parameters agree
outside `S`. Let `M ≥ max (l, m)`. Suppose, in both graphs,

* every vertex outside `S` has at most `t` neighbours in `S`;
* if `y ∉ S` and `j ∈ S` are not adjacent there are at most `d` walks `y - i - x - j` with `i ∈ S`,
  `x ∉ S` (always true for `d = M t`).

Let `n > t (d - 1) + 1`, `n > M`, `n > M (k - n)`. If the erased vertices with fewer than `n`
neighbours outside `S` are few enough for `restore_all`, then `S` is restored in only one way. -/
theorem restore_thin (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S) (hl : l ≤ M)
    (hm : m ≤ M) (htA : ∀ x ∉ S, #{i ∈ S | A.Adj x i} ≤ t) (htB : ∀ x ∉ S, #{i ∈ S | B.Adj x i} ≤ t)
    (hdA : ∀ y ∉ S, ∀ j ∈ S, ¬ A.Adj y j → #(walks A S y j) ≤ d)
    (hdB : ∀ y ∉ S, ∀ j ∈ S, ¬ B.Adj y j → #(walks B S y j) ≤ d)
    (hn : t * (d - 1) + 1 < n) (hnM : M < n) (hnk : M * (k - n) < n)
    (hD2 : D ≤ 2) (hD : l + 2 ≤ M + D ∨ (l = 0 ∧ m = 1 ∧ M = 1 ∧ D = 0))
    (hT : 2 * (M * (#{a ∈ S | #(out A S a) < n} + 2)) +
      (2 - D) * min (2 * l) (#{a ∈ S | #(out A S a) < n} - 2) +
      2 * (D * (#{a ∈ S | #(out A S a) < n} - 1)) < 4 * k) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) := by
  have two : ∀ {G : SimpleGraph V}, SRG G k l m → ∀ {a b : V}, n ≤ #(out G S a) →
      out G S a ⊆ out G S b → a = b := fun hG a b h1 h2 => by
    by_contra hne
    have h3 : out _ S a ⊆ _ := subset_inter Subset.rfl h2
    have h4 := (card_le_card h3).trans ((card_le_card (t := ({u | _ ∧ _} : Finset V)) fun u hu => by
      rw [mem_inter, mem_out, mem_out] at hu
      exact mem_filter.2 ⟨mem_univ _, hu.1.2.symm, hu.2.2.symm⟩).trans (hG.both_le hl hm hne))
    omega
  have h' : Agree B A S := fun u v hu hv => (h u v hu hv).symm
  have ex : ∀ a : {a // a ∈ S ∧ n ≤ #(out A S a)}, ∃ j : S, out B S j = out A S a := by
    rintro ⟨a, ha, hna⟩
    obtain ⟨j, hj, hs⟩ := trace_sub hA hB h htB hdB hn ha hna
    obtain ⟨c, hc, hs'⟩ := trace_sub hB hA h' htA hdA hn hj (hna.trans (card_le_card hs))
    have := two hA hna (hs.trans hs')
    exact ⟨⟨j, hj⟩, Subset.antisymm (this ▸ hs') hs⟩
  choose f hf using ex
  let p : S → Prop := fun a => n ≤ #(out A S a)
  let g : {a : S // p a} → S := fun a => f ⟨a.1, a.1.2, a.2⟩
  have gi : Function.Injective g := fun a b e => by
    have h1 := hf ⟨a.1, a.1.2, a.2⟩
    have h2 := hf ⟨b.1, b.1.2, b.2⟩
    change f _ = f _ at e
    rw [e, h2] at h1
    exact Subtype.ext (Subtype.ext (two hA a.2 h1.ge))
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm S, ∀ a : {a : S // p a}, τ a = g a := by
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (fun a : {a : S // p a} => a.1) g
      Subtype.val_injective gi
    exact ⟨τ, hτ⟩
  let σ : Equiv.Perm V := Equiv.Perm.ofSubtype τ
  have fixed : ∀ u ∉ S, σ u = u := fun u hu => Equiv.Perm.ofSubtype_apply_of_not_mem τ hu
  have inS : ∀ u (hu : u ∈ S), σ u = τ ⟨u, hu⟩ := fun u hu => Equiv.Perm.ofSubtype_apply_of_mem τ hu
  have hC := hB.comap σ
  have ag : Agree A (B.comap σ) S := fun u v hu hv => by
    rw [SimpleGraph.comap_adj, fixed u hu, fixed v hv]; exact h u v hu hv
  have tr : ∀ a ∈ S, n ≤ #(out A S a) → out A S a = out (B.comap σ) S a := fun a ha hna => by
    have h1 := hf ⟨a, ha, hna⟩
    have h2 := hτ ⟨⟨a, ha⟩, hna⟩
    change τ ⟨a, ha⟩ = f ⟨a, ha, hna⟩ at h2
    rw [← h1, ← h2]
    ext x; simp only [mem_out, SimpleGraph.comap_adj, inS a ha]
    refine and_congr_right fun hx => by rw [fixed x hx]
  have agT : Agree A (B.comap σ) {a ∈ S | #(out A S a) < n} := by
    have big : ∀ u, u ∉ ({a ∈ S | #(out A S a) < n} : Finset V) → u ∈ S → n ≤ #(out A S u) :=
      fun u h1 h2 => by rw [mem_filter] at h1; by_contra h3; exact h1 ⟨h2, by omega⟩
    have mix : ∀ u v, u ∈ S → n ≤ #(out A S u) → v ∉ S → (A.Adj u v ↔ (B.comap σ).Adj u v) :=
      fun u v hu h1 hv => by
        have := congrArg (v ∈ ·) (tr u hu h1); simpa only [mem_out, hv, not_false_eq_true, true_and, eq_iff_iff] using this
    intro u v hu hv
    by_cases h1 : u ∈ S <;> by_cases h2 : v ∈ S
    · have nu := big u hu h1; have nv := big v hv h2
      have eu := tr u h1 nu; have ev := tr v h2 nv
      exact ⟨edge_big hA hC ag hl hm hnk h1 h2 eu ev nu nv, edge_big hC hA
        (fun u v hu hv => (ag u v hu hv).symm) hl hm hnk h1 h2 eu.symm ev.symm (eu ▸ nu) (ev ▸ nv)⟩
    · exact mix u v h1 (big u hu h1) h2
    · rw [A.adj_comm, (B.comap σ).adj_comm]; exact mix v u h2 (big v hv h2) h1
    · exact ag u v h1 h2
  obtain ⟨ρ, r1, r2⟩ := restore_all hA hC agT hl hm hD2 hD hT
  refine ⟨ρ.trans σ, fun u hu => ?_, fun u v => r2 u v⟩
  rw [Equiv.trans_apply, r1 u fun h1 => hu (mem_filter.1 h1).1, fixed u hu]

/-- The walk condition always holds with `d = M t`. -/
theorem walks_le (hA : SRG A k l m) (hl : l ≤ M) (hm : m ≤ M) (ht : ∀ x ∉ S, #{i ∈ S | A.Adj x i} ≤ t)
    {y j : V} (hy : y ∉ S) (h : ¬ A.Adj y j) : #(walks A S y j) ≤ M * t := by
  have sub : walks A S y j ⊆ ({i ∈ S | A.Adj y i} : Finset V).biUnion fun i =>
      ({x | A.Adj x i ∧ A.Adj x j} : Finset V).image fun x => (i, x) := by
    rintro ⟨i, x⟩ hp
    simp only [walks, mem_filter, mem_univ, true_and] at hp
    exact mem_biUnion.2 ⟨i, by simp [hp.1, hp.2.1], mem_image.2 ⟨x, by simp [hp.2.2.2.1.symm, hp.2.2.2.2], rfl⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ M fun i hi => card_image_le.trans
    (hA.both_le hl hm fun e => h (by subst e; exact (mem_filter.1 hi).2))).trans ?_)
  rw [mul_comm]; exact Nat.mul_le_mul_left _ (ht y hy)

/-- **Thin sets.** No condition on the size of `S`: every vertex outside `S` has at most `t` neighbours
in `S`, and every vertex of `S` has at least `n` outside, where `n > t (M t - 1) + 1` and
`n > M (k - n)`. -/
theorem restore_all_big (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S) (hl : l ≤ M)
    (hm : m ≤ M) (ht : ∀ x ∉ S, #{i ∈ S | A.Adj x i} ≤ t) (hS : ∀ a ∈ S, n ≤ #(out A S a))
    (hn : t * (M * t - 1) + 1 < n) (hnM : M < n) (hnk : M * (k - n) < n)
    (hk : M < k) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) := by
  have htB : ∀ x ∉ S, #{i ∈ S | B.Adj x i} ≤ t := fun x hx => by
    have e1 := split S fun u => A.Adj u x
    have e2 := split S fun u => B.Adj u x
    rw [hA.deg] at e1; rw [hB.deg] at e2
    have e3 : ({u ∈ Sᶜ | A.Adj u x} : Finset V) = {u ∈ Sᶜ | B.Adj u x} :=
      filter_congr fun u hu => h u x (mem_compl.1 hu) hx
    have := ht x hx
    simp only [A.adj_comm x, B.adj_comm x] at this ⊢
    rw [e3] at e1; omega
  have e : ({a ∈ S | #(out A S a) < n} : Finset V) = ∅ :=
    filter_eq_empty_iff.2 fun a ha => by have := hS a ha; omega
  refine restore_thin hA hB h hl hm ht htB (fun y hy j _ hj => walks_le hA hl hm ht hy hj)
    (fun y hy j _ hj => walks_le hB hl hm htB hy hj) hn hnM hnk
    (D := 2) le_rfl (.inl (by omega)) ?_
  rw [e]; simp; omega

/-- **Sparse sets, of any size.** If every vertex has at most `t` neighbours in `S`, where
`M t^2 + 1 < k`, then `S` is restored in only one way. -/
theorem restore_sparse (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S) (hl : l ≤ M)
    (hm : m ≤ M) (hM : 1 ≤ M) (ht2 : 2 ≤ t) (ht : ∀ x, #{i ∈ S | A.Adj x i} ≤ t)
    (hk : M * t ^ 2 + 1 < k) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) := by
  have e1 : 2 * (M * t) ≤ M * t ^ 2 := by
    calc 2 * (M * t) = M * t * 2 := by ring
      _ ≤ M * t * t := Nat.mul_le_mul_left _ ht2
      _ = _ := by ring
  have e2 : 2 * M ≤ M * t := by rw [mul_comm]; exact Nat.mul_le_mul_left _ ht2
  have e3 : t ≤ M * t := Nat.le_mul_of_pos_left _ hM
  have e4 : t * (M * t - 1) + t = M * t ^ 2 := by
    have : M * t = (M * t - 1) + 1 := by omega
    calc _ = t * ((M * t - 1) + 1) := by ring
      _ = _ := by rw [← this]; ring
  refine restore_all_big hA hB h hl hm (fun x _ => ht x) (n := k - t) (fun a ha => ?_) (by omega)
    (by omega) ?_ (by omega)
  · have h2 := deg_split (S := S) hA a
    have h3 := ht a
    simp only [A.adj_comm a] at h3; omega
  · rw [show k - (k - t) = t by omega]; omega

/-- At degree 57: every set that has at most seven neighbours of each vertex. -/
theorem restore_57_sparse (hA : SRG A 57 0 1) (hB : SRG B 57 0 1) (h : Agree A B S)
    (ht : ∀ x, #{i ∈ S | A.Adj x i} ≤ 7) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) :=
  restore_sparse hA hB h (M := 1) (by norm_num) le_rfl le_rfl (by norm_num) ht (by norm_num)

end PairCounts
