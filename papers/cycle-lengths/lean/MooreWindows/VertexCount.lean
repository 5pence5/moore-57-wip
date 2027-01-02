import MooreWindows.VertexDeletion

/-!
# How many Hamilton cycles survive the deletion of s vertices

For s at most 26 at least (55-s)!/18 remain, and for s at most 18 at least
2(55-s)!/5. The detour through the deleted vertices uses at most s+2 branches. A fixed
part of the orders of the other branches have few enough returns, and each of
these gives a Hamilton cycle. The cycle determines the order up to direction.
-/
namespace MooreWindows.Short
open Finset Laps
open MooreWindows.Short.Ring
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V} {S : Finset V}

namespace Detour
variable (D : Detour G r S) {l : List Branch}

open Classical in
/-- Most orders have at most 58 - 2 #J returns when J is small: a random order has
at most 2.64 returns on average. -/
theorem many_orders {c d t : ℕ} (hJ : #D.J ≤ 28) (ht : t + 2 * #D.J ≤ 59)
    (hc : 100 * (c * t) + 264 * d ≤ 100 * (d * t)) (t0 : 0 < t) :
    c * Nat.factorial (56 - #D.J) ≤ d * #((orders (D.Jᶜ.erase D.q)).filter fun l => #(D.returns l) ≤ 58 - 2 * #D.J) := by
  let R := D.Jᶜ.erase D.q
  have cR : #R = 56 - #D.J := by
    rw [card_erase_of_mem (mem_compl.mpr D.qJ),card_compl,Fintype.card_fin]; omega
  have hh := sum_le_sum (s := (univ : Finset (Fin 56)))
    (fun b _ => cap28 G r R (by omega) (D.q,D.exit b) (D.p,b) (notMem_erase _ _)
      (fun h => (mem_compl.mp (mem_of_mem_erase h)) D.pJ))
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have same : ∀ l, (#(D.returns l) : ℚ) = ∑ b : Fin 56,
      ind ((G.fibres r).adj (walk (G.fibres r) (D.q,D.exit b) l) (D.p,b)) := by
    intro l
    rw [ind_card]
    unfold returns
    congr!
  simp_rw [← same] at hh
  let good := (orders R).filter fun l => #(D.returns l) ≤ 58 - 2 * #D.J
  let bad := (orders R).filter fun l => ¬ #(D.returns l) ≤ 58 - 2 * #D.J
  have split : #good + #bad = #(orders R) := card_filter_add_card_filter_not _
  have h1 : (t:ℚ) * #bad ≤ ∑ l ∈ orders R, (#(D.returns l) : ℚ) := by
    have a : ∑ l ∈ bad, (t:ℚ) ≤ ∑ l ∈ bad, (#(D.returns l) : ℚ) := by
      refine sum_le_sum fun l hl => ?_
      have := (mem_filter.mp hl).2
      exact_mod_cast (show t ≤ #(D.returns l) by omega)
    rw [sum_const,nsmul_eq_mul,mul_comm] at a
    exact a.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
  rw [← cR,← order_size R,← split]
  have h2 : ((#good + #bad : ℕ) : ℚ) = #(orders R) := by rw [split]
  push_cast at h2
  have h3 : (c:ℚ) * #(orders R) ≤ d * #good := by
    have t1 : (0:ℚ) < t := by exact_mod_cast t0
    have hc' : 100 * ((c:ℚ) * t) + 264 * d ≤ 100 * (d * t) := by exact_mod_cast hc
    have n0 : (0:ℚ) ≤ #(orders R) := by positivity
    have d0 : (0:ℚ) ≤ d := by positivity
    have few : (t:ℚ) * #bad ≤ 264/100 * #(orders R) := by
      norm_num at hh
      linarith
    have g : (#good:ℚ) = #(orders R) - #bad := by linarith
    have a1 := mul_le_mul_of_nonneg_left few d0
    have a2 := mul_le_mul_of_nonneg_right hc' n0
    refine le_of_mul_le_mul_left ?_ t1
    rw [g]
    linarith
  rw [split]
  exact_mod_cast h3

end Detour

/-- Two branches are joined by some edge of a cycle between leaves. -/
def Joined (G : Moore V) (r : V) (U : V → V → Prop) (i j : Branch) : Prop :=
  ∃ a b, U (G.leaf r (i,a)) (G.leaf r (j,b))

namespace Detour
variable {D : Detour G r S} {l : List Branch}

/-- The cycle joins two branches outside the detour exactly when they are consecutive. -/
theorem joined_iff (R : D.Rest l) {C : Cycle G} (hC : C.S = Sᶜ)
    (st : ∀ u v, C.uses u v → Step R u v) {i j : Branch} (hi : i ∉ D.J) (hj : j ∉ D.J) :
    Joined G r C.uses i j ↔ R.σ i = j ∨ R.σ j = i := by
  have li := G.leaf_injective r
  have notA (x : Label) : ¬ (G.leaf r x = r ∨ G.leaf r x ∈ G.N r) := fun h =>
    h.elim (G.leaf_mem r x).1 (G.leaf_not_centre r x)
  have fst {x y : Label} (hx : x.1 ∉ D.J) (h : D.whole R (G.leaf r x) = G.leaf r y) :
      R.σ x.1 = y.1 := by
    rw [D.whole_out R hx] at h
    rw [← li h,Laps.branch]
  constructor
  · rintro ⟨a,b,h⟩
    rcases st _ _ h with (h|h|h|h)|h|h
    · exact (notA _ (.inl h)).elim
    · exact (notA _ (.inr h)).elim
    · exact (notA _ (.inl h)).elim
    · exact (notA _ (.inr h)).elim
    · exact .inl (fst hi h)
    · exact .inr (fst hj h)
  · suffices key : ∀ i j, i ∉ D.J → j ∉ D.J → R.σ i = j → Joined G r C.uses i j by
      rintro (h|h)
      · exact key i j hi hj h
      · obtain ⟨a,b,h⟩ := key j i hj hi h
        exact ⟨b,a,Cycle.flip h⟩
    intro i j hi hj hij
    have cl := D.clean i (.inl hi)
    have mem (a) : G.leaf r (i,a) ∈ C.S := by
      rw [hC,mem_compl]
      intro h
      have := (mem_gone G r S).mpr h
      rw [cl.1] at this
      exact notMem_empty _ this
    have mc : G.centre r i ∈ C.S := by rw [hC,mem_compl]; exact cl.2
    have inj {u v : V} (hu : u ∈ C.S) (hv : v ∈ C.S) (h : C.next u = C.next v) : u = v := C.inj hu hv h
    -- a leaf that is not next to its centre on the cycle
    obtain ⟨p,pS,hp⟩ := mem_image.mp (C.image_next ▸ mc)
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #((univ : Finset (Fin 56)) \
        (univ.filter fun a => G.leaf r (i,a) = p ∨ G.leaf r (i,a) = C.next (G.centre r i))) by
      have small : #(univ.filter fun a : Fin 56 =>
          G.leaf r (i,a) = p ∨ G.leaf r (i,a) = C.next (G.centre r i)) ≤ 2 := by
        refine (card_le_card_of_injOn (t := {p,C.next (G.centre r i)})
          (fun a => G.leaf r (i,a)) ?_ ?_).trans card_le_two
        · intro a ha
          simpa using (mem_filter.mp ha).2
        · intro a _ b _ h
          exact congrArg Prod.snd (li h)
      have := card_sdiff_add_card_eq_card (subset_univ
        (univ.filter fun a : Fin 56 => G.leaf r (i,a) = p ∨ G.leaf r (i,a) = C.next (G.centre r i)))
      rw [card_univ,Fintype.card_fin] at this
      omega)
    have hn : ¬ (G.leaf r (i,a) = p ∨ G.leaf r (i,a) = C.next (G.centre r i)) :=
      fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    let w := G.leaf r (i,a)
    have far {v : V} (h : C.uses w v) : D.whole R w = v ∨ D.whole R v = w := by
      have adj := C.uses_adj h
      rcases st _ _ h with (h'|h'|h'|h')|h'
      · exact (notA _ (.inl h')).elim
      · exact (notA _ (.inr h')).elim
      · subst h'
        exact (G.leaf_not_centre _ (i,a) (G.symm adj)).elim
      · obtain ⟨k,rfl⟩ := G.centre_image r h'
        have hk : i = k := G.leaf_position r (x := (i,a)) (G.symm adj)
        subst hk
        rcases h with ⟨h1,h⟩|⟨_,h⟩
        · exact (hn (.inl (inj h1 pS (h.trans hp.symm)))).elim
        · exact (hn (.inr h.symm)).elim
      · exact h'
    obtain ⟨q,qS,hq⟩ := mem_image.mp (C.image_next ▸ mem a)
    have u1 : C.uses w (C.next w) := .inl ⟨mem a,rfl⟩
    have u2 : C.uses w q := .inr ⟨qS,hq⟩
    have found {v : V} (h : C.uses w v) (e : D.whole R w = v) : Joined G r C.uses i j := by
      rw [D.whole_out R (x := (i,a)) hi] at e
      refine ⟨a,(move (G.fibres r) (i,a) (R.σ i)).2,?_⟩
      have : ((j,(move (G.fibres r) (i,a) (R.σ i)).2) : Label) = move (G.fibres r) (i,a) (R.σ i) :=
        Prod.ext (by rw [Laps.branch]; exact hij.symm) rfl
      rw [this,e]
      exact h
    rcases far u1 with h1|h1
    · exact found u1 h1
    rcases far u2 with h2|h2
    · exact found u2 h2
    exfalso
    have tot {v : V} (hv : D.whole R v = w) (vS : v ∈ C.S) (hh : C.uses w v) : v ∈ D.total := by
      by_cases vr : v = r
      · subst vr
        exact (G.leaf_not_centre _ (i,a) (G.symm (C.uses_adj hh))).elim
      by_cases vc : v ∈ G.N r
      · obtain ⟨k,rfl⟩ := G.centre_image r vc
        have hk : i = k := G.leaf_position r (x := (i,a)) (G.symm (C.uses_adj hh))
        subst hk
        rcases hh with ⟨h1,h⟩|⟨_,h⟩
        · exact (hn (.inl (inj h1 pS (h.trans hp.symm)))).elim
        · exact (hn (.inr h.symm)).elim
      obtain ⟨x,rfl⟩ := (G.leaf_image r).mpr ⟨vr,vc⟩
      by_cases hx : x.1 ∈ D.J
      · rw [hC,mem_compl] at vS
        exact D.mem_total.mpr (.inl ((mem_region G r S D.p).mpr ⟨vS,.inl ⟨x,hx,rfl⟩⟩))
      · exact D.out_total hx
    have e := D.whole_inj R (tot h1 (C.closed _ (mem a)) u1) (tot h2 qS u2) (h1.trans h2.symm)
    exact C.distinct qS (by rw [hq]; exact e.symm)

/-- The first branch and the joined pairs determine the order. -/
theorem order_determined {D' : Detour G r S} {l' : List Branch} (hJ : D'.J = D.J) (hp : D'.p = D.p)
    (R : D.Rest l) (R' : D'.Rest l') {U : V → V → Prop}
    (h : ∀ i j, i ∉ D.J → j ∉ D.J → (Joined G r U i j ↔ R.σ i = j ∨ R.σ j = i))
    (h' : ∀ i j, i ∉ D.J → j ∉ D.J → (Joined G r U i j ↔ R'.σ i = j ∨ R'.σ j = i))
    (hq : D'.q = D.q) (hl : l ∈ orders (D.Jᶜ.erase D.q)) (hl' : l' ∈ orders (D.Jᶜ.erase D.q)) :
    l' = l := by
  have mm : R'.m = R.m := by
    have := R.size; have := R'.size; rw [hJ] at this; omega
  have out' (i) (hi : i + 1 < R.m) : R'.b i ∉ D.J := hJ ▸ R'.out i (by omega)
  have same (n) : n + 1 < R.m → ∀ i ≤ n, R'.b i = R.b i := by
    induction n with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := by omega
      rw [R'.first,R.first,hq]
    | succ n ih =>
      intro hn i hi
      by_cases hi' : i ≤ n
      · exact ih (by omega) i hi'
      obtain rfl : i = n+1 := by omega
      have e := ih (by omega) n le_rfl
      have j := (h' (R'.b n) (R'.b (n+1)) (out' _ (by omega)) (out' _ hn)).mpr
        (.inl (R'.next n (by omega)))
      rw [e,h _ _ (R.out _ (by omega)) (out' _ hn)] at j
      rcases j with j|j
      · rw [← j,R.next n (by omega)]
      · obtain ⟨k,hk,hb⟩ := R.onto _ (out' _ hn)
        rw [← hb,R.next k hk] at j
        by_cases k2 : k + 1 < R.m
        · have kn := R.inj _ k2 _ (by omega) j
          have back := ih (by omega) k (by omega)
          rw [hb] at back
          have := R'.inj _ (by omega) _ (by omega) back
          omega
        · omega
  have sig : ∀ j ∈ D.q::l, R'.σ j = R.σ j := by
    intro j hj
    have jJ : j ∉ D.J := by
      rcases List.mem_cons.mp hj with rfl|hj
      · exact D.qJ
      · exact mem_compl.mp (mem_of_mem_erase ((order_mem hl).mp hj))
    obtain ⟨i,hi,rfl⟩ := R.onto j jJ
    have e := same i hi i le_rfl
    have n' := R'.next i (by omega)
    rw [e] at n'
    rw [n',R.next i hi]
    by_cases i2 : i + 1 + 1 < R.m
    · exact same (i+1) i2 _ le_rfl
    · have a : i + 1 = R.m - 1 := by omega
      rw [a,R.last,← mm,R'.last,hp]
  have run := R.run
  have run' := R'.run
  rw [hp,hq] at run'
  have mem1 : ∀ j ∈ l, j ∉ D.J := fun j hj => mem_compl.mp (mem_of_mem_erase ((order_mem hl).mp hj))
  have mem2 : ∀ j ∈ l', j ∉ D.J := fun j hj => mem_compl.mp (mem_of_mem_erase ((order_mem hl').mp hj))
  have sig' : ∀ j, j ∉ D.J → R'.σ j = R.σ j := by
    intro j hj
    apply sig
    by_cases e : j = D.q
    · simp [e]
    · exact List.mem_cons_of_mem _ ((order_mem hl).mpr (mem_erase.mpr ⟨e,mem_compl.mpr hj⟩))
  have pJ := D.pJ
  clear sig same h h' out' hl hl'
  have gen : ∀ (l l' : List Branch) (i : Branch), i ∉ D.J → (∀ j ∈ l, j ∉ D.J) → (∀ j ∈ l', j ∉ D.J) →
      Runs R.σ D.p i l → Runs R'.σ D.p i l' → l' = l := by
    intro l
    induction l with
    | nil =>
      intro l' i hi _ h2 a b
      cases l' with
      | nil => rfl
      | cons j l' =>
        rw [Runs] at b
        have a : R.σ i = D.p := a
        rw [sig' i hi,a] at b
        exact (h2 j (by simp) (b.1 ▸ pJ)).elim
    | cons k l ih =>
      intro l' i hi h1 h2 a b
      rw [Runs] at a
      cases l' with
      | nil =>
        have b : R'.σ i = D.p := b
        rw [sig' i hi,a.1] at b
        exact (h1 k (by simp) (b ▸ pJ)).elim
      | cons j l' =>
        rw [Runs] at b
        have e : j = k := by rw [← b.1,sig' i hi,a.1]
        subst e
        rw [ih l' j (h1 j (by simp)) (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
          (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) a.2 b.2]
  exact gen l l' D.q D.qJ mem1 mem2 run run'

/-- The first branch of any order with the same joined pairs is one of the two ends. -/
theorem first_end {D' : Detour G r S} {l' : List Branch} (hJ : D'.J = D.J)
    (R : D.Rest l) (R' : D'.Rest l') {U : V → V → Prop}
    (h : ∀ i j, i ∉ D.J → j ∉ D.J → (Joined G r U i j ↔ R.σ i = j ∨ R.σ j = i))
    (h' : ∀ i j, i ∉ D.J → j ∉ D.J → (Joined G r U i j ↔ R'.σ i = j ∨ R'.σ j = i)) :
    D'.q = D.q ∨ D'.q = R.b (R.m-2) := by
  have qJ : D'.q ∉ D.J := hJ ▸ D'.qJ
  obtain ⟨i,hi,hb⟩ := R.onto _ qJ
  by_cases i0 : i = 0
  · left; rw [← hb,i0,R.first]
  by_cases i1 : i + 1 + 1 < R.m
  · exfalso
    -- two joined branches, but the first branch of an order has only one
    have only (j) (hj : j ∉ D.J) (hh : Joined G r U D'.q j) : R'.σ D'.q = j := by
      rcases (h' _ _ qJ hj).mp hh with e|e
      · exact e
      · obtain ⟨k,hk,e'⟩ := R'.onto j (hJ ▸ hj)
        rw [← e',R'.next k hk,← R'.first] at e
        have := R'.inj _ hk _ (by omega) e
        omega
    have a := only (R.b (i+1)) (R.out _ i1) ((h _ _ qJ (R.out _ i1)).mpr
      (.inl (by rw [← hb]; exact R.next i hi)))
    have b := only (R.b (i-1)) (R.out _ (by omega)) ((h _ _ qJ (R.out _ (by omega))).mpr
      (.inr (by rw [← hb,R.next (i-1) (by omega)]; congr 1; omega)))
    have := R.inj _ hi _ (by omega) (a.symm.trans b)
    omega
  · right; rw [← hb]; congr 1; omega

end Detour

/-- The common count: a part c/d of all orders gives Hamilton cycles, each at most twice. -/
theorem count_orders (G : Moore V) (S : Finset V) (hS : #S ≤ 26) {c d : ℕ}
    (hc : 100 * (c * (55 - 2 * #S)) + 264 * d ≤ 100 * (d * (55 - 2 * #S))) :
    ∃ H : Finset (V → V → Prop), (∀ U ∈ H, ∃ C : Cycle G, C.S = Sᶜ ∧ U = C.uses) ∧
      c * Nat.factorial (55 - #S) ≤ 2 * d * #H := by
  classical
  obtain ⟨r,hr,good⟩ := G.exists_root S hS
  obtain ⟨p,J,pJ,E,size,hp,rest⟩ := exists_detour (G := G) (r := r) hS
    (fun j h => (gone_le j).trans ((good _ (G.centre_mem r j)).1 h))
    (fun j h => (gone_le j).trans ((good _ (G.centre_mem r j)).2 h))
  have zero {j} (h : load G r S j = 0) : gone G r S j = ∅ ∧ G.centre r j ∉ S := by
    unfold load at h
    split at h
    · omega
    · exact ⟨card_eq_zero.mp (by omega),by assumption⟩
  have exD (q : Branch) (qJ : q ∉ J) : ∃ D : Detour G r S, D.p = p ∧ D.J = J ∧ D.q = q := by
    obtain ⟨Φ,s,inj,_⟩ := E q qJ
    obtain ⟨g,path⟩ := s.path
    exact ⟨⟨p,J,Φ,g,q,pJ,qJ,s.branch,path,inj,
      fun j h => zero (h.elim (rest j) (fun e => e ▸ hp))⟩,rfl,rfl,rfl⟩
  have cJ : #Jᶜ = 57 - #J := by rw [card_compl,Fintype.card_fin]
  obtain ⟨q₀,hq₀⟩ := card_pos.mp (show 0 < #Jᶜ by omega)
  have : Nonempty (Detour G r S) := ⟨(exD q₀ (mem_compl.mp hq₀)).choose⟩
  choose! D Dp DJ Dq using exD
  let F : Branch → Finset (List Branch) := fun q =>
    (orders (Jᶜ.erase q)).filter fun l => #((D q).returns l) ≤ 58 - 2 * #J
  have hF (q) (hq : q ∈ Jᶜ) : c * Nat.factorial (56 - #J) ≤ d * #(F q) := by
    have q' := mem_compl.mp hq
    have := (D q).many_orders (t := 55 - 2 * #S) (by rw [DJ q q']; omega) (by rw [DJ q q']; omega) hc (by omega)
    rw [DJ q q',Dq q q'] at this
    exact this
  have ex (z : Σ _ : Branch, List Branch) (hz : z ∈ Jᶜ.sigma F) : ∃ C : Cycle G, C.S = Sᶜ ∧
      ∃ R : (D z.1).Rest z.2, ∀ u v, C.uses u v → Detour.Step R u v := by
    obtain ⟨h1,h2⟩ := mem_sigma.mp hz
    have q' := mem_compl.mp h1
    obtain ⟨hl,few⟩ := mem_filter.mp h2
    have hl : z.2 ∈ orders ((D z.1).Jᶜ.erase (D z.1).q) := by rw [DJ _ q',Dq _ q']; exact hl
    obtain ⟨R⟩ := (D z.1).exists_rest hl (by rw [DJ _ q']; omega)
    obtain ⟨C,hC,st⟩ := Detour.hamilton_order hr hl (by rw [DJ _ q']; exact few)
      (by rw [DJ _ q']; omega) R
    exact ⟨C,hC,R,st⟩
  have : Nonempty (Cycle G) := by
    obtain ⟨C,_⟩ := hamilton_delete_vertices G S hS
    exact ⟨C⟩
  choose! C hC R st using ex
  refine ⟨(Jᶜ.sigma F).image fun z => (C z).uses,?_,?_⟩
  · intro U hU
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hU
    exact ⟨C z,hC z hz,rfl⟩
  have mult := card_le_mul_card_image (s := Jᶜ.sigma F) (f := fun z => (C z).uses) (n := 2) (by
    intro U hU
    obtain ⟨z,hz,hzU⟩ := mem_image.mp hU
    have zJ := mem_compl.mp (mem_sigma.mp hz).1
    have join (w) (hw : w ∈ (Jᶜ.sigma F).filter fun z => (C z).uses = U) :
        ∃ Q : (D w.1).Rest w.2, ∀ i j, i ∉ J → j ∉ J →
          (Joined G r U i j ↔ Q.σ i = j ∨ Q.σ j = i) := by
      obtain ⟨hw,e⟩ := mem_filter.mp hw
      have wJ := mem_compl.mp (mem_sigma.mp hw).1
      refine ⟨R w hw,fun i j hi hj => ?_⟩
      rw [← e]
      exact Detour.joined_iff _ (hC w hw) (st w hw) (by rwa [DJ _ wJ]) (by rwa [DJ _ wJ])
    obtain ⟨Q,hQ⟩ := join z (mem_filter.mpr ⟨hz,hzU⟩)
    refine (card_le_card_of_injOn (t := {z.1,Q.b (Q.m-2)}) Sigma.fst ?_ ?_).trans card_le_two
    · intro w hw
      obtain ⟨Q',hQ'⟩ := join w hw
      have wJ := mem_compl.mp (mem_sigma.mp (mem_filter.mp hw).1).1
      have := Detour.first_end (D := D z.1) (D' := D w.1) (by rw [DJ _ wJ,DJ _ zJ]) Q Q'
        (by rw [DJ _ zJ]; exact hQ) (by rw [DJ _ zJ]; exact hQ')
      rw [Dq _ wJ,Dq _ zJ] at this
      simpa using this
    · rintro ⟨q,l⟩ hw ⟨q',l'⟩ hw' e
      simp only at e
      subst e
      obtain ⟨A,hA⟩ := join _ hw
      obtain ⟨B,hB⟩ := join _ hw'
      obtain ⟨h1,h2⟩ := mem_sigma.mp (mem_filter.mp hw).1
      obtain ⟨_,h3⟩ := mem_sigma.mp (mem_filter.mp hw').1
      have qJ := mem_compl.mp h1
      have := Detour.order_determined (D := D q) (D' := D q) rfl rfl A B
        (by rw [DJ _ qJ]; exact hA) (by rw [DJ _ qJ]; exact hB) rfl
        (by rw [DJ _ qJ,Dq _ qJ]; exact (mem_filter.mp h2).1)
        (by rw [DJ _ qJ,Dq _ qJ]; exact (mem_filter.mp h3).1)
      exact congrArg (Sigma.mk q) this.symm)
  rw [card_sigma] at mult
  have low := card_nsmul_le_sum Jᶜ (fun q => d * #(F q)) _ hF
  rw [← mul_sum,smul_eq_mul,cJ] at low
  have f : (57 - #J) * Nat.factorial (56 - #J) = Nat.factorial (57 - #J) := by
    rw [show 57 - #J = (56 - #J) + 1 by omega,Nat.factorial_succ]
  have g : Nat.factorial (55 - #S) ≤ Nat.factorial (57 - #J) := Nat.factorial_le (by omega)
  have l1 : c * Nat.factorial (57 - #J) ≤ d * ∑ q ∈ Jᶜ, #(F q) := by
    rw [← f]
    exact (le_of_eq (by ring)).trans low
  calc c * Nat.factorial (55 - #S) ≤ c * Nat.factorial (57 - #J) := Nat.mul_le_mul_left _ g
    _ ≤ d * ∑ q ∈ Jᶜ, #(F q) := l1
    _ ≤ d * (2 * #((Jᶜ.sigma F).image fun z => (C z).uses)) := Nat.mul_le_mul_left _ mult
    _ = _ := by ring

/-- After any s ≤ 26 deleted vertices at least (55-s)!/18 Hamilton cycles remain. -/
theorem count_vertices (G : Moore V) (S : Finset V) (hS : #S ≤ 26) :
    ∃ H : Finset (V → V → Prop), (∀ U ∈ H, ∃ C : Cycle G, C.S = Sᶜ ∧ U = C.uses) ∧
      Nat.factorial (55 - #S) ≤ 18 * #H := by
  obtain ⟨H,h1,h2⟩ := count_orders G S hS (c := 1) (d := 9) (by omega)
  exact ⟨H,h1,by omega⟩

/-- After any s ≤ 18 deleted vertices at least 2(55-s)!/5 Hamilton cycles remain. -/
theorem count_few_vertices (G : Moore V) (S : Finset V) (hS : #S ≤ 18) :
    ∃ H : Finset (V → V → Prop), (∀ U ∈ H, ∃ C : Cycle G, C.S = Sᶜ ∧ U = C.uses) ∧
      2 * Nat.factorial (55 - #S) ≤ 5 * #H := by
  obtain ⟨H,h1,h2⟩ := count_orders G S (by omega) (c := 4) (d := 5) (by omega)
  exact ⟨H,h1,by omega⟩

end
end MooreWindows.Short
