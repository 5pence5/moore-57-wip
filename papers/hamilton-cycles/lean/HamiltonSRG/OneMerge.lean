import HamiltonSRG.OneRing

/-! # Joining the leaf cycles of a fan

A fan is a root, `k` centres and `k` sets of leaves with matchings between consecutive ones. The
leaves of a branch are split into `T` cliques, each with at least three leaves. We start from some
cycles through all leaves and go through the matchings in order, each time putting one more centre on
the cycles and joining cycles wherever that is possible. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

structure Fan (G : SimpleGraph V) (T k : ℕ) where
  r : V
  a : ℕ → V
  L : ℕ → Finset V
  m : ℕ → V → V
  cl : ℕ → V → ℕ
  ra : ∀ j < k, G.Adj r (a j)
  al : ∀ j < k, ∀ x ∈ L j, G.Adj (a j) x
  mL : ∀ j, j + 1 < k → ∀ x ∈ L j, m j x ∈ L (j + 1)
  adj : ∀ j, j + 1 < k → ∀ x ∈ L j, G.Adj x (m j x)
  clT : ∀ j < k, ∀ x ∈ L j, cl j x < T
  clique : ∀ j < k, ∀ x ∈ L j, ∀ y ∈ L j, x ≠ y → cl j x = cl j y → G.Adj x y
  simple : ∀ j, j + 1 < k → ∀ x ∈ L j, ∀ y ∈ L j, x ≠ y → cl j x = cl j y →
    cl (j + 1) (m j x) ≠ cl (j + 1) (m j y)
  big : ∀ j < k, ∃ x ∈ L j, ∃ y ∈ L j, ∃ z ∈ L j, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    cl j x = cl j y ∧ cl j x = cl j z
  a_inj : ∀ i < k, ∀ j < k, a i = a j → i = j
  disj : ∀ i < k, ∀ j < k, ∀ x, x ∈ L i → x ∈ L j → i = j
  rL : ∀ j < k, r ∉ L j
  aL : ∀ i < k, ∀ j < k, a i ∉ L j
  all : ∀ x, x = r ∨ (∃ j < k, x = a j) ∨ ∃ j < k, x ∈ L j

namespace Fan
variable {T k : ℕ} (F : Fan G T k)

/-- Disjoint closed lists through exactly the vertices in `U`, in which the matchings from number
`s` on are still whole. -/
structure State (s : ℕ) (U : V → Prop) (Ls : List (List V)) : Prop where
  nd : Ls.flatten.Nodup
  mem : ∀ x, x ∈ Ls.flatten ↔ U x
  ring : ∀ l ∈ Ls, Ring G l
  ln : ∀ j, s ≤ j → j + 1 < k → ∀ x ∈ F.L j, ∃ l ∈ Ls, Nx l x (F.m j x)
  ex : ∀ j, s ≤ j → j + 1 < k → ∀ l ∈ Ls, ∃ x ∈ F.L j, x ∈ l

variable {F} {s : ℕ} {U U' : V → Prop} {Ls : List (List V)}

theorem State.perm {Ms : List (List V)} (h : F.State s U Ls) (p : Ls.Perm Ms) : F.State s U Ms where
  nd := (p.flatten.nodup_iff).1 h.nd
  mem x := (p.flatten.mem_iff).symm.trans (h.mem x)
  ring l hl := h.ring l (p.mem_iff.2 hl)
  ln j a b x hx := by obtain ⟨l, hl, n⟩ := h.ln j a b x hx; exact ⟨l, p.mem_iff.1 hl, n⟩
  ex j a b l hl := h.ex j a b l (p.mem_iff.2 hl)

/-- Replace the lists `old` by one list `l` which also runs through the new vertices `cs`. -/
theorem State.step {old rest : List (List V)} {l cs : List V} {s' : ℕ}
    (h : F.State s U (old ++ rest)) (ne : old ≠ []) (ss : s ≤ s') (pl : l.Perm (old.flatten ++ cs))
    (rl : Ring G l) (cn : cs.Nodup) (cU : ∀ x ∈ cs, ¬ U x) (hU : ∀ x, U' x ↔ U x ∨ x ∈ cs)
    (keep : ∀ j, s' ≤ j → j + 1 < k → ∀ x ∈ F.L j, ∀ o ∈ old, Nx o x (F.m j x) → Nx l x (F.m j x)) :
    F.State s' U' (l :: rest) := by
  have pf : (l :: rest).flatten.Perm ((old ++ rest).flatten ++ cs) := by
    simp only [List.flatten_cons, List.flatten_append, List.append_assoc]
    exact (pl.append_right _).trans (by
      rw [List.append_assoc]; exact (List.perm_append_comm).append_left _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pf.nodup_iff, List.nodup_append']
    exact ⟨h.nd, cn, fun x hx hc => cU x hc ((h.mem x).1 hx)⟩
  · intro x
    rw [pf.mem_iff, List.mem_append, h.mem, hU]
  · intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact rl
    · exact h.ring m (List.mem_append_right _ hm)
  · intro j a b x hx
    obtain ⟨o, ho, n⟩ := h.ln j (ss.trans a) b x hx
    rcases List.mem_append.1 ho with ho | ho
    · exact ⟨l, List.mem_cons_self, keep j a b x hx o ho n⟩
    · exact ⟨o, List.mem_cons_of_mem _ ho, n⟩
  · intro j a b m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨x, hx, hxo⟩ := h.ex j (ss.trans a) b o (List.mem_append_left _ ho)
      exact ⟨x, hx, pl.mem_iff.2 (List.mem_append_left _ (List.mem_flatten.2 ⟨o, ho, hxo⟩))⟩
    · exact h.ex j (ss.trans a) b m (List.mem_append_right _ hm)

/-- A later matching edge is not an edge of matching `i`. -/
theorem later {i j : ℕ} (ij : i < j) (hj : j + 1 < k) {x z : V} (hx : x ∈ F.L i) (hz : z ∈ F.L j) :
    ¬ (z = x ∧ F.m j z = F.m i x) ∧ ¬ (z = F.m i x ∧ F.m j z = x) := by
  constructor
  · rintro ⟨rfl, _⟩
    have := F.disj _ (by omega) _ (by omega) _ hx hz; omega
  · rintro ⟨_, h⟩
    have := F.mL j hj z hz
    rw [h] at this
    have := F.disj _ (by omega) _ (by omega) _ hx this; omega

/-- Cut a closed list at an edge of matching `i`. -/
theorem cut {i : ℕ} {o : List V} (hi : i + 1 < k) (ro : Ring G o) {x : V} (hx : x ∈ F.L i)
    (n : Nx o x (F.m i x)) : ∃ p, p.Perm o ∧ Pth G p (F.m i x) x ∧
      ∀ j, i < j → j + 1 < k → ∀ z ∈ F.L j, Nx o z (F.m j z) → In p z (F.m j z) := by
  obtain ⟨p, a, b, c⟩ := ro.cut n
  refine ⟨p, a, b, fun j ij hj z hz nz => ?_⟩
  have := F.later ij hj hx hz
  rcases c _ _ nz with h | h | h
  · exact absurd h this.1
  · exact absurd h this.2
  · exact h

section moves
variable {rest : List (List V)} {o₁ o₂ o₃ o₄ : List V} {x₁ x₂ x₃ x₄ : V}

/-- The root and the first two centres go into an edge of the first matching. -/
theorem State.root (h : F.State 0 U (o₁ :: rest)) (hk : 1 < k) (h1 : x₁ ∈ F.L 0)
    (n1 : Nx o₁ x₁ (F.m 0 x₁)) (c0 : ¬ U (F.a 0)) (c1 : ¬ U (F.a 1)) (cr : ¬ U F.r) :
    ∃ l, F.State 1 (fun x => U x ∨ x ∈ [F.a 0, F.r, F.a 1]) (l :: rest) := by
  obtain ⟨p, pp, pt, pk⟩ := F.cut hk (h.ring o₁ (by simp)) h1 n1
  refine ⟨p ++ [F.a 0] ++ [F.r] ++ [F.a 1], ?_⟩
  refine State.step (old := [o₁]) h (by simp) (by omega) (cs := [F.a 0, F.r, F.a 1]) ?_ ?_ ?_ ?_
    (fun _ => Iff.rfl) ?_
  · simpa using pp.append_right [F.a 0, F.r, F.a 1]
  · refine Pth.ring (a := F.m 0 x₁) (b := F.a 1) ?_ (F.al 1 hk _ (F.mL 0 hk _ h1))
    exact ((pt.append (F.al 0 (by omega) _ h1).symm (Pth.single _)).append
      (F.ra 0 (by omega)).symm (Pth.single _)).append (F.ra 1 hk) (Pth.single _)
  · have a := (F.ra 0 (by omega)).ne
    have b := (F.ra 1 hk).ne
    have c : F.a 0 ≠ F.a 1 := fun e => by have := F.a_inj 0 (by omega) 1 hk e; omega
    simp [a.symm, b, c]
  · simp [c0, c1, cr]
  · intro j hj hjk z hz o ho n
    obtain rfl := List.mem_singleton.1 ho
    exact (((pk j (by omega) hjk z hz n).left _).left _ |>.left _).nx

/-- Two cycles meeting one clique are joined, using one centre. -/
theorem State.join2 (h : F.State s U (o₁ :: o₂ :: rest)) (hk : s + 1 < k)
    (h1 : x₁ ∈ F.L s) (h2 : x₂ ∈ F.L s) (ne : x₁ ≠ x₂) (e : F.cl s x₁ = F.cl s x₂)
    (n1 : Nx o₁ x₁ (F.m s x₁)) (n2 : Nx o₂ x₂ (F.m s x₂)) (c : ¬ U (F.a (s + 1))) :
    ∃ l, F.State (s + 1) (fun x => U x ∨ x ∈ [F.a (s + 1)]) (l :: rest) := by
  obtain ⟨p, pp, pt, pk⟩ := F.cut hk (h.ring o₁ (by simp)) h1 n1
  obtain ⟨q, qp, qt, qk⟩ := F.cut hk (h.ring o₂ (by simp)) h2 n2
  refine ⟨p ++ q.reverse ++ [F.a (s + 1)], ?_⟩
  refine State.step (old := [o₁, o₂]) h (by simp) (by omega) (cs := [F.a (s + 1)]) ?_ ?_ (by simp)
    (by simpa using c) (fun _ => Iff.rfl) ?_
  · simpa using (pp.append ((List.reverse_perm q).trans qp)).append_right [F.a (s + 1)]
  · refine Pth.ring (a := F.m s x₁) (b := F.a (s + 1)) ?_ (F.al _ hk _ (F.mL s hk _ h1))
    exact (pt.append (F.clique s (by omega) _ h1 _ h2 ne e) qt.reverse).append
      (F.al _ hk _ (F.mL s hk _ h2)).symm (Pth.single _)
  · intro j hj hjk z hz o ho n
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact (((pk j (by omega) hjk z hz n).left _).left _).nx
    · exact (((qk j (by omega) hjk z hz n).reverse.right _).left _).nx

/-- Any two cycles are joined, using two centres. -/
theorem State.join2' (h : F.State s U (o₁ :: o₂ :: rest)) (hk : s + 2 < k)
    (h1 : x₁ ∈ F.L (s + 1)) (h2 : x₂ ∈ F.L (s + 1))
    (n1 : Nx o₁ x₁ (F.m (s + 1) x₁)) (n2 : Nx o₂ x₂ (F.m (s + 1) x₂))
    (c : ¬ U (F.a (s + 1))) (c' : ¬ U (F.a (s + 2))) :
    ∃ l, F.State (s + 2) (fun x => U x ∨ x ∈ [F.a (s + 1), F.a (s + 2)]) (l :: rest) := by
  obtain ⟨p, pp, pt, pk⟩ := F.cut hk (h.ring o₁ (by simp)) h1 n1
  obtain ⟨q, qp, qt, qk⟩ := F.cut hk (h.ring o₂ (by simp)) h2 n2
  refine ⟨p ++ [F.a (s + 1)] ++ q.reverse ++ [F.a (s + 2)], ?_⟩
  refine State.step (old := [o₁, o₂]) h (by simp) (by omega) (cs := [F.a (s + 1), F.a (s + 2)])
    ?_ ?_ ?_ (by simp [c, c']) (fun _ => Iff.rfl) ?_
  · rw [List.perm_iff_count]; intro z
    have a := pp.count_eq z; have b := qp.count_eq z
    simp only [List.count_append, List.count_reverse, List.flatten_cons, List.flatten_nil,
      List.count_cons, List.count_nil, a, b]; omega
  · refine Pth.ring (a := F.m (s + 1) x₁) (b := F.a (s + 2)) ?_ (F.al _ hk _ (F.mL _ hk _ h1))
    exact ((pt.append (F.al _ (by omega) _ h1).symm (Pth.single _)).append
      (F.al _ (by omega) _ h2) qt.reverse).append
      (F.al _ hk _ (F.mL _ hk _ h2)).symm (Pth.single _)
  · have : F.a (s + 1) ≠ F.a (s + 2) := fun e => by
      have := F.a_inj _ (by omega) _ hk e; omega
    simp [this]
  · intro j hj hjk z hz o ho n
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact (((pk j (by omega) hjk z hz n).left _).left _ |>.left _).nx
    · exact (((qk j (by omega) hjk z hz n).reverse.right _).left _).nx

/-- Four cycles are joined, using one centre. -/
theorem State.join4 (h : F.State s U (o₃ :: o₁ :: o₂ :: o₄ :: rest)) (hk : s + 1 < k)
    (h1 : x₁ ∈ F.L s) (h2 : x₂ ∈ F.L s) (h3 : x₃ ∈ F.L s) (h4 : x₄ ∈ F.L s)
    (n31 : x₃ ≠ x₁) (n12 : F.m s x₁ ≠ F.m s x₂) (n24 : x₂ ≠ x₄)
    (e31 : F.cl s x₃ = F.cl s x₁) (e12 : F.cl (s + 1) (F.m s x₁) = F.cl (s + 1) (F.m s x₂))
    (e24 : F.cl s x₂ = F.cl s x₄)
    (n1 : Nx o₁ x₁ (F.m s x₁)) (n2 : Nx o₂ x₂ (F.m s x₂))
    (n3 : Nx o₃ x₃ (F.m s x₃)) (n4 : Nx o₄ x₄ (F.m s x₄)) (c : ¬ U (F.a (s + 1))) :
    ∃ l, F.State (s + 1) (fun x => U x ∨ x ∈ [F.a (s + 1)]) (l :: rest) := by
  obtain ⟨p1, pp1, pt1, pk1⟩ := F.cut hk (h.ring o₁ (by simp)) h1 n1
  obtain ⟨p2, pp2, pt2, pk2⟩ := F.cut hk (h.ring o₂ (by simp)) h2 n2
  obtain ⟨p3, pp3, pt3, pk3⟩ := F.cut hk (h.ring o₃ (by simp)) h3 n3
  obtain ⟨p4, pp4, pt4, pk4⟩ := F.cut hk (h.ring o₄ (by simp)) h4 n4
  refine ⟨p3 ++ p1.reverse ++ p2 ++ p4.reverse ++ [F.a (s + 1)], ?_⟩
  refine State.step (old := [o₃, o₁, o₂, o₄]) h (by simp) (by omega) (cs := [F.a (s + 1)])
    ?_ ?_ (by simp) (by simpa using c) (fun _ => Iff.rfl) ?_
  · rw [List.perm_iff_count]; intro z
    have a := pp1.count_eq z; have b := pp2.count_eq z
    have a' := pp3.count_eq z; have b' := pp4.count_eq z
    simp only [List.count_append, List.count_reverse, List.flatten_cons, List.flatten_nil,
      List.count_nil, a, b, a', b']; omega
  · refine Pth.ring (a := F.m s x₃) (b := F.a (s + 1)) ?_ (F.al _ hk _ (F.mL s hk _ h3))
    exact (((pt3.append (F.clique s (by omega) _ h3 _ h1 n31 e31) pt1.reverse).append
      (F.clique _ hk _ (F.mL s hk _ h1) _ (F.mL s hk _ h2) n12 e12) pt2).append
      (F.clique s (by omega) _ h2 _ h4 n24 e24) pt4.reverse).append
      (F.al _ hk _ (F.mL s hk _ h4)).symm (Pth.single _)
  · intro j hj hjk z hz o ho n
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact ((((pk3 j (by omega) hjk z hz n).left _).left _).left _ |>.left _).nx
    · exact ((((pk1 j (by omega) hjk z hz n).reverse.right _).left _).left _ |>.left _).nx
    · exact (((pk2 j (by omega) hjk z hz n).right _).left _ |>.left _).nx
    · exact (((pk4 j (by omega) hjk z hz n).reverse.right _).left _).nx

/-- One more centre is put on a single cycle. -/
theorem State.insert1 (h : F.State s U [o₁]) (hk : s + 1 < k) (c : ¬ U (F.a (s + 1))) :
    ∃ l, F.State (s + 1) (fun x => U x ∨ x ∈ [F.a (s + 1)]) [l] := by
  have key : ∀ o, F.State s U [o] → ∀ x ∈ F.L s, ∀ y ∈ F.L s, x ≠ y → F.cl s x = F.cl s y →
      Lk o x (F.m s x) → Lk o y (F.m s y) →
      ∃ l, F.State (s + 1) (fun x => U x ∨ x ∈ [F.a (s + 1)]) [l] := by
    intro o h x hx y hy ne e lx ly
    obtain ⟨p, q, pq, pt, qt, kp⟩ := (h.ring o (by simp)).cut₂ (by simpa using h.nd) ne lx ly
    refine ⟨p ++ q.reverse ++ [F.a (s + 1)], ?_⟩
    refine State.step (old := [o]) (rest := []) h (by simp) (by omega) (cs := [F.a (s + 1)]) ?_ ?_
      (by simp) (by simpa using c) (fun _ => Iff.rfl) ?_
    · simpa using (((List.reverse_perm q).append_left p).trans pq).append_right [F.a (s + 1)]
    · refine Pth.ring (a := F.m s x) (b := F.a (s + 1)) ?_ (F.al _ hk _ (F.mL s hk _ hx))
      exact (pt.append (F.clique s (by omega) _ hy _ hx ne.symm e.symm) qt.reverse).append
        (F.al _ hk _ (F.mL s hk _ hy)).symm (Pth.single _)
    · intro j hj hjk z hz o ho n
      obtain rfl := List.mem_singleton.1 ho
      have l1 := F.later (by omega : s < j) hjk hx hz
      have l2 := F.later (by omega : s < j) hjk hy hz
      rcases kp _ _ n with h | h | h | h | h | h
      · exact absurd h l1.1
      · exact absurd h l1.2
      · exact absurd h l2.1
      · exact absurd h l2.2
      · exact ((h.left _).left _).nx
      · exact ((h.reverse.right _).left _).nx
  have rv : F.State s U [o₁.reverse] :=
    { nd := by simpa using h.nd
      mem := fun x => by simpa using h.mem x
      ring := by
        intro l hl
        obtain rfl := List.mem_singleton.1 hl
        have r := h.ring o₁ (by simp)
        exact ⟨by simpa using r.1, fun x y k => (r.2 y x (by simpa using lk_reverse k)).symm⟩
      ln := by
        intro j a b x hx
        obtain ⟨l, hl, n⟩ := h.ln j a b x hx
        obtain rfl := List.mem_singleton.1 hl
        exact ⟨_, List.mem_singleton_self _, nx_reverse n⟩
      ex := by
        intro j a b l hl
        obtain rfl := List.mem_singleton.1 hl
        obtain ⟨x, hx, n⟩ := h.ex j a b o₁ (by simp)
        exact ⟨x, hx, by simpa using n⟩ }
  obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz, e1, e2⟩ := F.big s (by omega)
  have ln : ∀ x ∈ F.L s, Nx o₁ x (F.m s x) := by
    intro x hx
    obtain ⟨l, hl, n⟩ := h.ln s le_rfl hk x hx
    obtain rfl := List.mem_singleton.1 hl
    exact n
  have e3 := e1.symm.trans e2
  rcases ln x hx with a | a <;> rcases ln y hy with b | b <;> rcases ln z hz with c | c
  · exact key _ h x hx y hy xy e1 a b
  · exact key _ h x hx y hy xy e1 a b
  · exact key _ h x hx z hz xz e2 a c
  · exact key _ rv y hy z hz yz e3 (lk_reverse b) (lk_reverse c)
  · exact key _ h y hy z hz yz e3 b c
  · exact key _ rv x hx z hz xz e2 (lk_reverse a) (lk_reverse c)
  · exact key _ rv x hx y hy xy e1 (lk_reverse a) (lk_reverse b)
  · exact key _ rv x hx y hy xy e1 (lk_reverse a) (lk_reverse b)

end moves

end Fan
end HamSRG
