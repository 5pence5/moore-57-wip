import Forced.Trace

/-!
# Erased vertices that are spread out

`restore`: erase a set `S` of vertices of a strongly regular graph (or of a graph in which two
nonadjacent vertices have `μ` or no common neighbours, with `m < μ`). If every vertex has at most
`m` neighbours in `S` and `M (m (m - 1) + 1) + m < k`, `M = max (λ, μ)`, there is only one way back.
-/

namespace Forced

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {A B : SimpleGraph V} {S : Finset V} {k l μ m M : ℕ}

/-- `k`-regular; adjacent vertices have `l` common neighbours; nonadjacent ones have `μ`, or, if
`m < μ`, possibly none. -/
structure Reg (G : SimpleGraph V) (k l μ m : ℕ) : Prop where
  deg : ∀ x, #{u | G.Adj u x} = k
  adj : ∀ x y, G.Adj x y → #{u | G.Adj u x ∧ G.Adj u y} = l
  non : ∀ x y, x ≠ y → ¬ G.Adj x y → #{u | G.Adj u x ∧ G.Adj u y} = μ ∨
    (#{u | G.Adj u x ∧ G.Adj u y} = 0 ∧ m < μ)

/-- Neighbours outside `S`. -/
noncomputable def out (G : SimpleGraph V) (S : Finset V) (a : V) : Finset V := {x | x ∉ S ∧ G.Adj x a}

/-- Neighbours in `S`. -/
noncomputable def ins (G : SimpleGraph V) (S : Finset V) (a : V) : Finset V := {x ∈ S | G.Adj x a}

theorem split (p : V → Prop) [DecidablePred p] : #{u | p u} = #{u ∈ S | p u} + #{u | u ∉ S ∧ p u} := by
  rw [← card_filter_add_card_filter_not (s := {u | p u}) (fun u => u ∈ S)]
  congr 2 <;> ext u <;> simp [and_comm]

theorem Reg.ins_add_out (hA : Reg A k l μ m) (a : V) : #(ins A S a) + #(out A S a) = k := by
  rw [← hA.deg a, split (S := S)]; rfl

theorem Reg.both_le (hA : Reg A k l μ m) (hl : l ≤ M) (hμ : μ ≤ M) {x y : V} (h : x ≠ y) :
    #{u | A.Adj u x ∧ A.Adj u y} ≤ M := by
  by_cases h1 : A.Adj x y
  · rw [hA.adj _ _ h1]; exact hl
  · rcases hA.non _ _ h h1 with h2 | h2 <;> omega

/-- The number of common neighbours in `S` is seen from outside. -/
theorem inner_eq (hA : Reg A k l μ m) (hB : Reg B k l μ m) {x y : V} (hxy : x ≠ y)
    (h1 : A.Adj x y ↔ B.Adj x y) (hx : ∀ u ∉ S, (A.Adj u x ↔ B.Adj u x))
    (hy : ∀ u ∉ S, (A.Adj u y ↔ B.Adj u y)) (mA : #(ins A S x) ≤ m) (mB : #(ins B S x) ≤ m) :
    #{u ∈ S | A.Adj u x ∧ A.Adj u y} = #{u ∈ S | B.Adj u x ∧ B.Adj u y} := by
  have e : #{u | u ∉ S ∧ A.Adj u x ∧ A.Adj u y} = #{u | u ∉ S ∧ B.Adj u x ∧ B.Adj u y} := by
    congr 1; ext u; simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun hu => and_congr (hx u hu) (hy u hu)
  have a1 := split (S := S) (fun u => A.Adj u x ∧ A.Adj u y)
  have b1 := split (S := S) (fun u => B.Adj u x ∧ B.Adj u y)
  have a2 : #{u ∈ S | A.Adj u x ∧ A.Adj u y} ≤ #(ins A S x) :=
    card_le_card fun u hu => by simp only [ins, mem_filter] at *; tauto
  have b2 : #{u ∈ S | B.Adj u x ∧ B.Adj u y} ≤ #(ins B S x) :=
    card_le_card fun u hu => by simp only [ins, mem_filter] at *; tauto
  by_cases h : A.Adj x y
  · have a3 := hA.adj _ _ h
    have b3 := hB.adj _ _ (h1.1 h)
    omega
  · have a3 := hA.non _ _ hxy h
    have b3 := hB.non _ _ hxy (fun h' => h (h1.2 h'))
    omega

/-- With equal traces, an edge inside `S` of one graph is an edge of the other. -/
theorem inside (hA : Reg A k l μ m) (hB : Reg B k l μ m) (hl : l ≤ M) (hμ : μ ≤ M)
    (h : ∀ u v, u ∉ S → (A.Adj u v ↔ B.Adj u v)) (mA : ∀ x, #(ins A S x) ≤ m)
    (mB : ∀ x, #(ins B S x) ≤ m) (hk : M * m + m < k) {s t : V} (hs : s ∈ S) (ht : t ∈ S)
    (hst : A.Adj s t) : B.Adj s t := by
  by_contra hn
  have cov : out B S s ⊆ (ins B S t).biUnion fun e =>
      if e = s then ∅ else ({u | B.Adj u s ∧ B.Adj u e} : Finset V) := by
    intro y hy
    simp only [out, mem_filter, mem_univ, true_and] at hy
    have hyt : y ≠ t := fun h => hy.1 (h ▸ ht)
    have e := inner_eq hA hB hyt (h y t hy.1)
      (fun u hu => h u y hu) (fun u hu => h u t hu) (mA y) (mB y)
    have pos : 0 < #{u ∈ S | A.Adj u y ∧ A.Adj u t} :=
      card_pos.2 ⟨s, by simp [hs, hst, ((h y s hy.1).2 hy.2).symm]⟩
    rw [e] at pos
    obtain ⟨z, hz⟩ := card_pos.1 pos
    rw [mem_filter] at hz
    have hzs : z ≠ s := by rintro rfl; exact hn hz.2.2
    refine mem_biUnion.2 ⟨z, by simp [ins, hz.1, hz.2.2], ?_⟩
    simp [hzs, hy.2, hz.2.1.symm]
  have h1 := card_le_card cov
  have h2 : #((ins B S t).biUnion fun e =>
      if e = s then ∅ else ({u | B.Adj u s ∧ B.Adj u e} : Finset V)) ≤ #(ins B S t) * M := by
    refine card_biUnion_le_card_mul _ _ _ fun e _ => ?_
    by_cases hes : e = s
    · simp [hes]
    · rw [if_neg hes]; exact hB.both_le hl hμ (Ne.symm hes)
  have h3 := hB.ins_add_out (S := S) s
  have h4 := mB s
  have h5 : #(ins B S t) * M ≤ m * M := Nat.mul_le_mul_right _ (mB t)
  rw [mul_comm m M] at h5
  omega

theorem Reg.comap (hB : Reg B k l μ m) (s : Equiv.Perm V) : Reg (B.comap s) k l μ m := by
  have key : ∀ (p : V → Prop) [DecidablePred p], #{u | p (s u)} = #{u | p u} := fun p _ => by
    rw [← card_map s.toEmbedding]; congr 1; ext z; simp only [mem_map, mem_filter, mem_univ, true_and]
    exact ⟨by rintro ⟨u, h, rfl⟩; exact h, fun h => ⟨s.symm z, by simpa using h, by simp⟩⟩
  constructor
  · intro x; exact (key fun u => B.Adj u (s x)).trans (hB.deg _)
  · intro x y h; exact (key fun u => B.Adj u (s x) ∧ B.Adj u (s y)).trans (hB.adj _ _ h)
  · intro x y h h1
    have := hB.non (s x) (s y) (s.injective.ne h) h1
    have e := key fun u => B.Adj u (s x) ∧ B.Adj u (s y)
    exact this.imp (fun h => e.trans h) (fun h => ⟨e.trans h.1, h.2⟩)

/-- **Spread-out erased sets are restored in only one way.** -/
theorem restore (hA : Reg A k l μ m) (hB : Reg B k l μ m) (hl : l ≤ M) (hμ : μ ≤ M)
    (h : ∀ u v, u ∉ S → v ∉ S → (A.Adj u v ↔ B.Adj u v)) (mA : ∀ x, #(ins A S x) ≤ m)
    (hk : M * (m * (m - 1) + 1) + m < k) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) := by
  have outo : ∀ x ∉ S, out A S x = out B S x := fun x hx => by
    ext u; simp only [out, mem_filter, mem_univ, true_and]
    exact and_congr_right fun hu => h u x hu hx
  have mB : ∀ x ∉ S, #(ins B S x) ≤ m := fun x hx => by
    have a := hA.ins_add_out (S := S) x
    have b := hB.ins_add_out (S := S) x
    have c := mA x
    rw [outo x hx] at a; omega
  have hMm : M * m ≤ M * (m * (m - 1) + 1) := Nat.mul_le_mul_left _ (by
    rcases m with _ | _ | n
    · simp
    · simp
    · simp only [Nat.add_sub_cancel]; nlinarith)
  have big : ∀ a, M * (m * (m - 1) + 1) < #(out A S a) := fun a => by
    have := hA.ins_add_out (S := S) a
    have := mA a
    omega
  have hMb : ∀ a, M < #(out A S a) := fun a =>
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) (big a)
  have incl : ∀ G : SimpleGraph V, Reg G k l μ m → ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      #(out G S i ∩ out G S j) ≤ M := fun G hG i _ j _ hij =>
    (card_le_card fun x hx => by
      simp only [out, mem_inter, mem_filter, mem_univ, true_and] at *; tauto).trans
      (hG.both_le hl hμ hij)
  have mult : ∀ G : SimpleGraph V, ∀ x ∈ Sᶜ, #{i ∈ S | x ∈ out G S i} ≤ #(ins G S x) :=
    fun G x hx => card_le_card fun i hi => by
      simp only [out, ins, mem_filter, mem_univ, true_and] at *; exact ⟨hi.1, hi.2.2.symm⟩
  have ex : ∀ a : {a // a ∈ S}, ∃ b : {a // a ∈ S}, out B S b = out A S a := by
    rintro ⟨a, ha⟩
    have := same_blocks (fun i => out A S i) (fun i => out B S i) S S Sᶜ m M
      (fun i _ x hx => by simp only [out, mem_filter] at hx; simp [hx.2.1])
      (fun i _ x hx => by simp only [out, mem_filter] at hx; simp [hx.2.1])
      (fun x hx => (mult A x hx).trans (mA x))
      (fun x hx => (mult B x hx).trans (mB x (by simpa using hx)))
      (incl A hA) (incl B hB) ?_ ha (big a)
    · obtain ⟨j, hj, e⟩ := this; exact ⟨⟨j, hj⟩, e⟩
    · intro x hx y hy
      have hx : x ∉ S := by simpa using hx
      have hy : y ∉ S := by simpa using hy
      have conv : ∀ G : SimpleGraph V, (∃ i ∈ S, x ∈ out G S i ∧ y ∈ out G S i) ↔
          0 < #{u ∈ S | G.Adj u x ∧ G.Adj u y} := fun G => by
        rw [card_pos]
        constructor
        · rintro ⟨i, hi, h1, h2⟩
          simp only [out, mem_filter, mem_univ, true_and] at h1 h2
          exact ⟨i, by simp [hi, h1.2.symm, h2.2.symm]⟩
        · rintro ⟨i, hi⟩
          rw [mem_filter] at hi
          exact ⟨i, hi.1, by simp [out, hx, hi.2.1.symm], by simp [out, hy, hi.2.2.symm]⟩
      rw [conv, conv]
      by_cases hxy : x = y
      · subst hxy
        have a := hA.ins_add_out (S := S) x
        have b := hB.ins_add_out (S := S) x
        rw [outo x hx] at a
        simp only [and_self]
        change 0 < #(ins A S x) ↔ 0 < #(ins B S x)
        omega
      · rw [inner_eq hA hB hxy (h x y hx hy) (fun u hu => h u x hu hx) (fun u hu => h u y hu hy)
          (mA x) (mB x hx)]
  choose f hf using ex
  have finj : Function.Injective f := fun a b hab => by
    by_contra hne
    have e : out A S a = out A S b := by rw [← hf a, ← hf b, hab]
    have := incl A hA a a.2 b b.2 (fun h => hne (Subtype.ext h))
    rw [← e, inter_self] at this
    exact absurd (hMb a) (by omega)
  let σ : Equiv.Perm V := Equiv.Perm.ofSubtype (Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj))
  have σo : ∀ u ∉ S, σ u = u := fun u hu => Equiv.Perm.ofSubtype_apply_of_not_mem _ hu
  have σi : ∀ u (hu : u ∈ S), σ u = f ⟨u, hu⟩ := fun u hu => Equiv.Perm.ofSubtype_apply_of_mem _ hu
  have hB' := hB.comap σ
  have agree : ∀ u v, u ∉ S → (A.Adj u v ↔ (B.comap σ).Adj u v) := fun u v hu => by
    rw [SimpleGraph.comap_adj, σo u hu]
    by_cases hv : v ∈ S
    · rw [σi v hv]
      have := Finset.ext_iff.1 (hf ⟨v, hv⟩) u
      simp only [out, mem_filter, mem_univ, true_and, hu, not_false_eq_true] at this
      exact this.symm
    · rw [σo v hv]; exact h u v hu hv
  have mB' : ∀ x, #(ins (B.comap σ) S x) ≤ m := fun x => by
    have a := hA.ins_add_out (S := S) x
    have b := hB'.ins_add_out (S := S) x
    have e : out A S x = out (B.comap σ) S x := by
      ext u; simp only [out, mem_filter, mem_univ, true_and]
      exact and_congr_right fun hu => agree u x hu
    have c := mA x
    rw [e] at a; omega
  refine ⟨σ, σo, fun u v => ?_⟩
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · exact ⟨inside hA hB' hl hμ agree mA mB' (by omega) hu hv,
        inside hB' hA hl hμ (fun u v hu => (agree u v hu).symm) mB' mA (by omega) hu hv⟩
    · rw [A.adj_comm, B.adj_comm]; exact agree v u hv
  · exact agree u v hu

end Forced
