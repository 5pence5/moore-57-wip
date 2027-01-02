import Few.Count
import Forced.Graphs

/-!
# Erased vertices

`restore_few`: erase a set `S` of vertices of a strongly regular graph. A bound on the number of erased
vertices and one on the number of erased neighbours of a kept vertex together give only one way back.
-/

namespace Few

open Finset Forced
open scoped Classical

variable {V : Type*} [Fintype V] {A B : SimpleGraph V} {S : Finset V} {k l μ m M : ℕ}

/-- With equal traces, an edge inside `S` of one graph is an edge of the other. -/
theorem inside' {d : ℕ} (hA : Reg A k l μ m) (hB : Reg B k l μ m) (hl : l ≤ M) (hμ : μ ≤ M)
    (h : ∀ u v, u ∉ S → (A.Adj u v ↔ B.Adj u v)) (mA : ∀ x ∉ S, #(ins A S x) ≤ m)
    (mB : ∀ x ∉ S, #(ins B S x) ≤ m) (dB : ∀ x ∈ S, #(ins B S x) ≤ d) (hk : d * M + d < k)
    {s t : V} (hs : s ∈ S) (ht : t ∈ S) (hst : A.Adj s t) : B.Adj s t := by
  by_contra hn
  have cov : out B S s ⊆ (ins B S t).biUnion fun e =>
      if e = s then ∅ else ({u | B.Adj u s ∧ B.Adj u e} : Finset V) := by
    intro y hy
    simp only [out, mem_filter, mem_univ, true_and] at hy
    have hyt : y ≠ t := fun h => hy.1 (h ▸ ht)
    have e := inner_eq hA hB hyt (h y t hy.1)
      (fun u hu => h u y hu) (fun u hu => h u t hu) (mA y hy.1) (mB y hy.1)
    have pos : 0 < #{u ∈ S | A.Adj u y ∧ A.Adj u t} :=
      card_pos.2 ⟨s, by simp [hs, hst, ((h y s hy.1).2 hy.2).symm]⟩
    rw [e] at pos
    obtain ⟨z, hz⟩ := card_pos.1 pos
    rw [mem_filter] at hz
    have hzs : z ≠ s := by rintro rfl; exact hn hz.2.2
    refine mem_biUnion.2 ⟨z, by simp [ins, hz.1, hz.2.2], ?_⟩
    simp [hzs, hy.2, hz.2.1.symm]
  have h2 := (card_le_card cov).trans (card_biUnion_le_card_mul _ _ M fun e _ => by
    by_cases hes : e = s
    · simp [hes]
    · rw [if_neg hes]; exact hB.both_le hl hμ (Ne.symm hes))
  have h3 := hB.ins_add_out (S := S) s
  have h4 := dB s hs
  have h5 : #(ins B S t) * M ≤ d * M := Nat.mul_le_mul_right _ (dB t ht)
  omega

/-- General form, with any count `f` that the arithmetic supplies. -/
theorem restore_of {n d f : ℕ} (hA : Reg A k l μ m) (hB : Reg B k l μ m) (hl : l ≤ M) (hμ : μ ≤ M)
    (hM0 : 1 ≤ M) (hn : M < n)
    (h : ∀ u v, u ∉ S → v ∉ S → (A.Adj u v ↔ B.Adj u v)) (mA : ∀ x ∉ S, #(ins A S x) ≤ m)
    (dA : ∀ x ∈ S, #(ins A S x) ≤ d) (hd : n + d ≤ k) (hk : d * M + d < k) (hS : #S ≤ f)
    (hf : ∀ (D L : Finset V) (t : V → ℕ), L ⊆ D → L.Nonempty → #L < #D → n ≤ #D → (∀ z ∈ D, t z ≤ m) →
      (∀ z ∈ D, #D - 1 ≤ t z * (#L - 1)) → (∀ z ∈ D \ L, #L ≤ t z * M) → #D + M * f ≤ ∑ z ∈ D, t z) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) := by
  have outo : ∀ x ∉ S, out A S x = out B S x := fun x hx => by
    ext u; simp only [out, mem_filter, mem_univ, true_and]
    exact and_congr_right fun hu => h u x hu hx
  have mE : ∀ x ∉ S, #(ins A S x) = #(ins B S x) := fun x hx => by
    have a := hA.ins_add_out (S := S) x
    have b := hB.ins_add_out (S := S) x
    rw [outo x hx] at a; omega
  have mB : ∀ x ∉ S, #(ins B S x) ≤ m := fun x hx => mE x hx ▸ mA x hx
  have big : ∀ a ∈ S, n ≤ #(out A S a) := fun a ha => by
    have := hA.ins_add_out (S := S) a
    have := dA a ha
    omega
  have incl : ∀ G : SimpleGraph V, Reg G k l μ m → ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      #(out G S i ∩ out G S j) ≤ M := fun G hG i _ j _ hij =>
    (card_le_card fun x hx => by
      simp only [out, mem_inter, mem_filter, mem_univ, true_and] at *; tauto).trans
      (hG.both_le hl hμ hij)
  have conv : ∀ G : SimpleGraph V, ∀ x ∉ S, ∀ y ∉ S,
      #{i ∈ S | x ∈ out G S i ∧ y ∈ out G S i} = #{u ∈ S | G.Adj u x ∧ G.Adj u y} := fun G x hx y hy => by
    congr 1; ext i; simp only [out, mem_filter, mem_univ, true_and, hx, hy, not_false_eq_true]
    rw [G.adj_comm x, G.adj_comm y]
  have none : ∀ G : SimpleGraph V, ∀ x y, (x ∈ S ∨ y ∈ S) →
      #{i ∈ S | x ∈ out G S i ∧ y ∈ out G S i} = 0 := fun G x y hxy => by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i _ h
    simp only [out, mem_filter, mem_univ, true_and] at h
    tauto
  have hcount : ∀ x y, #{i ∈ S | x ∈ out A S i ∧ y ∈ out A S i} =
      #{i ∈ S | x ∈ out B S i ∧ y ∈ out B S i} := fun x y => by
    by_cases hx : x ∈ S
    · rw [none A x y (.inl hx), none B x y (.inl hx)]
    by_cases hy : y ∈ S
    · rw [none A x y (.inr hy), none B x y (.inr hy)]
    rw [conv A x hx y hy, conv B x hx y hy]
    by_cases hxy : x = y
    · subst hxy; simp only [and_self]; exact mE x hx
    · exact inner_eq hA hB hxy (h x y hx hy) (fun u hu => h u x hu hx) (fun u hu => h u y hu hy)
        (mA x hx) (mB x hx)
  have hdeg : ∀ x, deg (fun i => out A S i) (new (fun i => out A S i) (fun i => out B S i) S S) x ≤ m :=
    fun x => by
    by_cases hx : x ∈ S
    · have : deg (fun i => out A S i) (new (fun i => out A S i) (fun i => out B S i) S S) x = 0 := by
        rw [deg, card_eq_zero, filter_eq_empty_iff]
        intro i _ h; simp only [out, mem_filter] at h; exact h.2.1 hx
      omega
    · refine (card_le_card fun i hi => ?_).trans (mA x hx)
      obtain ⟨h1, h2⟩ := mem_filter.1 hi
      simp only [out, mem_filter, mem_univ, true_and] at h2
      exact mem_filter.2 ⟨new_sub _ _ _ _ h1, h2.2.symm⟩
  have gen := general (fun i => out A S i) (fun i => out B S i) S S (f := f) hn big (incl A hA) (incl B hB)
    hcount hdeg (fun D L t _ => hf D L t) hM0
  have hnew : new (fun i => out A S i) (fun i => out B S i) S S = ∅ := by
    have a : #(new (fun i => out A S i) (fun i => out B S i) S S) ≤ #S := card_le_card (new_sub _ _ _ _)
    have b : #(new (fun i => out B S i) (fun i => out A S i) S S) ≤ #S := card_le_card (new_sub _ _ _ _)
    rcases gen with h | h | h
    · exact h
    · omega
    · omega
  have ex : ∀ a : {a // a ∈ S}, ∃ b : {a // a ∈ S}, out B S b = out A S a := by
    rintro ⟨a, ha⟩
    by_contra hno
    have : a ∈ new (fun i => out A S i) (fun i => out B S i) S S :=
      mem_new.2 ⟨ha, fun j hj e => hno ⟨⟨j, hj⟩, e⟩⟩
    rw [hnew] at this; exact absurd this (notMem_empty a)
  choose f hf using ex
  have finj : Function.Injective f := fun a b hab => by
    by_contra hne
    have e : out A S a = out A S b := by rw [← hf a, ← hf b, hab]
    have := incl A hA a a.2 b b.2 (fun h => hne (Subtype.ext h))
    rw [← e, inter_self] at this
    exact absurd (big a a.2) (by omega)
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
  have mE' : ∀ x, #(ins (B.comap σ) S x) = #(ins A S x) := fun x => by
    have a := hA.ins_add_out (S := S) x
    have b := hB'.ins_add_out (S := S) x
    have e : out A S x = out (B.comap σ) S x := by
      ext u; simp only [out, mem_filter, mem_univ, true_and]
      exact and_congr_right fun hu => agree u x hu
    rw [e] at a; omega
  refine ⟨σ, σo, fun u v => ?_⟩
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · exact ⟨inside' hA hB' hl hμ agree mA (fun x hx => mE' x ▸ mA x hx) (fun x hx => mE' x ▸ dA x hx) hk hu hv,
        inside' hB' hA hl hμ (fun u v hu => (agree u v hu).symm) (fun x hx => mE' x ▸ mA x hx) mA dA hk hu hv⟩
    · rw [A.adj_comm, B.adj_comm]; exact agree v u hv
  · exact agree u v hu

/-- **Few erased vertices, none of them crowded.** -/
theorem restore_few {q d : ℕ} (hq : 3 ≤ q) (hA : Reg A k l μ (q ^ 2)) (hB : Reg B k l μ (q ^ 2)) (hl : l ≤ M)
    (hμ : μ ≤ M) (hM0 : 1 ≤ M) (h : ∀ u v, u ∉ S → v ∉ S → (A.Adj u v ↔ B.Adj u v))
    (mA : ∀ x ∉ S, #(ins A S x) ≤ q ^ 2) (dA : ∀ x ∈ S, #(ins A S x) ≤ d)
    (hd : M * (q ^ 2 + q + 1) + d ≤ k) (hd' : d < q ^ 2 + q + 1) (hS : #S < (q + 1) * (q ^ 2 + 1)) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) := by
  have e : (q + 1) * (q ^ 2 + 1) = q ^ 3 + q ^ 2 + q + 1 := by ring
  refine restore_of (f := q ^ 3 + q ^ 2 + q) hA hB hl hμ hM0 (by nlinarith) h mA dA hd ?_ (by omega)
    fun D L t h1 h2 h3 h4 h5 h6 h7 => arith h1 h2 h3 t hq hM0 h4 h5 h6 h7
  have : d * M < (q ^ 2 + q + 1) * M := Nat.mul_lt_mul_of_pos_right hd' hM0
  rw [mul_comm] at this; rw [mul_comm M] at hd; rw [mul_comm] at this; omega

/-- **Independent sets of a Moore graph of degree 57.** Erase fewer than 400 pairwise unlinked vertices. If no
kept vertex has more than 49 erased neighbours, there is only one way back. -/
theorem moore57_independent (hA : Reg A 57 0 1 49) (hB : Reg B 57 0 1 49)
    (h : ∀ u v, u ∉ S → v ∉ S → (A.Adj u v ↔ B.Adj u v)) (hi : ∀ x ∈ S, ∀ y ∈ S, ¬ A.Adj x y)
    (mA : ∀ x ∉ S, #(ins A S x) ≤ 49) (hS : #S < 400) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) :=
  restore_few (q := 7) (d := 0) (M := 1) (by norm_num) hA hB (by norm_num) le_rfl le_rfl h mA
    (fun x hx => by
      rw [Nat.le_zero, card_eq_zero]
      exact filter_eq_empty_iff.2 fun y hy => hi y hy x hx) (by norm_num) (by norm_num) hS

/-- **Any 258 vertices of a Moore graph of degree 57**, if kept vertices have at most 36 and erased ones at
most 14 erased neighbours. -/
theorem moore57_any (hA : Reg A 57 0 1 36) (hB : Reg B 57 0 1 36)
    (h : ∀ u v, u ∉ S → v ∉ S → (A.Adj u v ↔ B.Adj u v)) (mA : ∀ x ∉ S, #(ins A S x) ≤ 36)
    (dA : ∀ x ∈ S, #(ins A S x) ≤ 14) (hS : #S ≤ 258) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) :=
  restore_few (q := 6) (d := 14) (M := 1) (by norm_num) hA hB (by norm_num) le_rfl le_rfl h mA dA
    (by norm_num) (by norm_num) (by omega)

end Few
