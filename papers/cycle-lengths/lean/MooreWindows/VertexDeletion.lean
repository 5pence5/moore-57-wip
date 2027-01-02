import MooreWindows.Circuit

/-!
# Any 18 vertices can be deleted

Some order of the ordinary branches gives at most 35 disjoint cycles, by the
return estimate for a random order. At least 38 consecutive
branches are then available to join them into a single cycle.
-/
namespace MooreWindows.Short
open Finset Laps
open MooreWindows.Short.Ring
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V} {S : Finset V}

namespace Detour
variable (D : Detour G r S) {l : List Branch}

/-- Every leaf of the first branch is led to a definite leaf of branch q. -/
theorem exists_exit (b : Fin 56) : ∃ a, ∀ A : Finset V,
    (∀ v ∈ A, v ∈ D.T → v ∉ D.ends → D.g v ∈ A) →
    (∀ x ∈ D.Φ, G.leaf r x ∈ A → G.leaf r (D.q,see G r D.q x) ∈ A) →
    G.leaf r (D.p,b) ∈ A → G.leaf r (D.q,a) ∈ A := by
  classical
  let Good : V → Prop := fun v => ∃ a, ∀ A : Finset V,
    (∀ v ∈ A, v ∈ D.T → v ∉ D.ends → D.g v ∈ A) →
    (∀ x ∈ D.Φ, G.leaf r x ∈ A → G.leaf r (D.q,see G r D.q x) ∈ A) →
    v ∈ A → G.leaf r (D.q,a) ∈ A
  have h := D.path.acyclic (D.T.filter fun v => ¬ Good v) (filter_subset _ _) (by
    intro v hv
    obtain ⟨vT,hg⟩ := mem_filter.mp hv
    have he : v ∉ D.ends := by
      intro he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      exact hg ⟨_,fun A _ h2 hv => h2 x hx hv⟩
    refine ⟨he,mem_filter.mpr ⟨(D.path.step v vT he).1,?_⟩⟩
    rintro ⟨a,ha⟩
    exact hg ⟨a,fun A h1 h2 hv => ha A h1 h2 (h1 v hv vT he)⟩)
  by_contra hn
  have : G.leaf r (D.p,b) ∈ D.T.filter fun v => ¬ Good v := mem_filter.mpr ⟨D.p_mem b,hn⟩
  rw [h] at this
  exact notMem_empty _ this

def exit (b : Fin 56) : Fin 56 := (D.exists_exit b).choose

open Classical in
/-- Leaves of the last branch whose lap closes after one round. -/
def returns (l : List Branch) : Finset (Fin 56) :=
  univ.filter fun b => (G.fibres r).adj (walk (G.fibres r) (D.q,D.exit b) l) (D.p,b)

open Classical in
theorem mem_returns {l : List Branch} {b : Fin 56} : b ∈ D.returns l ↔
    (G.fibres r).adj (walk (G.fibres r) (D.q,D.exit b) l) (D.p,b) := by
  unfold returns
  rw [mem_filter]
  simp only [mem_univ,true_and]

theorem cap35 : Cap (G.fibres r) 35 (268/1000) := by
  apply recurrence (G.fibres r) (j := 17) (k := 18) (by decide) (by decide)
    (trivialCap _ _) (trivialCap _ _) <;> norm_num

theorem exists_order (hJ : #D.J ≤ 21) :
    ∃ l ∈ orders (D.Jᶜ.erase D.q), #(D.returns l) ≤ 15 := by
  let R := D.Jᶜ.erase D.q
  have hR : 35 ≤ #R := by
    rw [card_erase_of_mem (mem_compl.mpr D.qJ),card_compl,Fintype.card_fin]; omega
  have hh := sum_le_sum (s := (univ : Finset (Fin 56)))
    (fun b _ => cap35 (G := G) (r := r) R hR (D.q,D.exit b) (D.p,b) (notMem_erase _ _)
      (fun h => (mem_compl.mp (mem_of_mem_erase h)) D.pJ))
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  by_contra! hn
  have h2 := sum_le_sum (s := orders R) (f := fun _ => (16:ℚ))
    (g := fun l => (#(D.returns l) : ℚ)) (fun l hl => by exact_mod_cast hn l hl)
  have same : ∀ l, (#(D.returns l) : ℚ) = ∑ b : Fin 56,
      ind ((G.fibres r).adj (walk (G.fibres r) (D.q,D.exit b) l) (D.p,b)) := by
    intro l
    classical
    rw [ind_card]
    unfold returns
    congr!
  simp_rw [same] at h2
  rw [sum_const,nsmul_eq_mul] at h2
  have h0 : 0 < ((orders R).card : ℚ) := by
    rw [order_size]; exact_mod_cast Nat.factorial_pos _
  norm_num at hh
  linarith

variable {D} {R : D.Rest l} {L : List (Cycle G)} {C : Cycle G}

theorem stay (sys : System G D.total (D.whole R) L) (hC : C ∈ L) {v : V} (hv : v ∈ C.S) :
    D.whole R v ∈ C.S := by
  rw [← sys.edges C hC v hv]; exact C.closed v hv

theorem sub_total (sys : System G D.total (D.whole R) L) (hC : C ∈ L) : C.S ⊆ D.total :=
  fun v hv => by rw [← sys.support]; exact in_cover.mpr ⟨C,hC,hv⟩

theorem visit (sys : System G D.total (D.whole R) L) (hC : C ∈ L) {i : ℕ} (hi : i < R.m) :
    ∃ a, G.leaf r (R.b i,a) ∈ C.S :=
  D.meets R (sub_total sys hC) (card_pos.mp (by have := C.length; omega))
    (fun _ hv => stay sys hC hv) i hi

/-- Follow the ordinary branches to the last one. -/
theorem follow (sys : System G D.total (D.whole R) L) (hC : C ∈ L) :
    ∀ (k : List Branch) (x : Label), x.1 ∉ D.J → G.leaf r x ∈ C.S → Runs R.σ D.p x.1 k →
      (∀ j ∈ k, j ∉ D.J) →
      ∃ b, G.leaf r (D.p,b) ∈ C.S ∧ (G.fibres r).adj (walk (G.fibres r) x k) (D.p,b) := by
  intro k
  induction k with
  | nil =>
    intro x hx hm run _
    have run : R.σ x.1 = D.p := run
    have h := stay sys hC hm
    rw [D.whole_out R hx,run] at h
    have e : ((D.p,(move (G.fibres r) x D.p).2) : Label) = move (G.fibres r) x D.p :=
      Prod.ext (Laps.branch (G.fibres r) x D.p).symm rfl
    refine ⟨_,by rw [e]; exact h,?_⟩
    rw [e]
    exact step (G.fibres r) (run ▸ (D.σ_cases R hx).2.2)
  | cons j k ih =>
    intro x hx hm run out
    rw [Runs] at run
    have h := stay sys hC hm
    rw [D.whole_out R hx,run.1] at h
    have b := Laps.branch (G.fibres r) x j
    exact ih (move (G.fibres r) x j) (by rw [b]; exact out j (by simp)) h (by rw [b]; exact run.2)
      (fun i hi => out i (List.mem_cons_of_mem _ hi))

theorem number (sys : System G D.total (D.whole R) L) (hl : l ∈ orders (D.Jᶜ.erase D.q))
    {t : ℕ} (few : #(D.returns l) ≤ t) : 2 * L.length ≤ 56 + t := by
  let A : Finset (Fin 56) := (D.returns l).image D.exit
  have inA : ∀ C ∈ L, #(level G r D.q C.S) = 1 → level G r D.q C.S ⊆ A := by
    intro C hC one a ha
    have hm := at_level.mp ha
    obtain ⟨b,hb,adj⟩ := follow sys hC l (D.q,a) D.qJ hm R.run (by
      intro j hj
      have := (order_mem hl).mp hj
      exact mem_compl.mp (mem_of_mem_erase this))
    have he : G.leaf r (D.q,D.exit b) ∈ C.S := by
      refine (D.exists_exit b).choose_spec C.S ?_ ?_ hb
      · intro v hv vT ve
        have := stay sys hC hv
        rwa [D.whole_in R vT ve] at this
      · intro x hx hv
        have := stay sys hC hv
        rwa [D.whole_end R hx] at this
    have eq : D.exit b = a := card_le_one.mp one.le _ (at_level.mpr he) _ ha
    refine mem_image.mpr ⟨b,?_,eq⟩
    rw [D.mem_returns,eq]
    exact adj
  have h1 := ones_le r D.q A sys.sep inA
  have h2 : #(level G r D.q (cover L) ∩ A) ≤ t :=
    (card_le_card inter_subset_right).trans (card_image_le.trans few)
  have h3 := sum_level (G := G) (L := L) r D.q sys.sep
  have h4 : #(level G r D.q (cover L)) ≤ 56 := (card_le_univ _).trans (Fintype.card_fin _).le
  have pos : ∀ n ∈ L.map (fun C => #(level G r D.q C.S)), 1 ≤ n := by
    intro n hn
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hn
    obtain ⟨a,ha⟩ := visit sys hC (i := 0) (by have := R.three; omega)
    rw [R.first] at ha
    exact card_pos.mpr ⟨a,at_level.mpr ha⟩
  have gen (xs : List ℕ) (h : ∀ n ∈ xs, 1 ≤ n) : 2 * xs.length ≤ xs.sum + xs.count 1 := by
    induction xs with
    | nil => simp
    | cons n xs ih =>
      have := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
      have hn := h n (by simp)
      rw [List.length_cons,List.sum_cons,List.count_cons]
      by_cases e : n = 1
      · subst e; simp; omega
      · have : (n == 1) = false := by simpa using e
        rw [this]; simp; omega
  have := gen _ pos
  rw [List.length_map] at this
  omega

/-- An edge that touches r or a centre, or is a step of the circuit. -/
def Step (R : D.Rest l) (u v : V) : Prop :=
  (u = r ∨ u ∈ G.N r ∨ v = r ∨ v ∈ G.N r) ∨ D.whole R u = v ∨ D.whole R v = u

theorem Step.symm {u v : V} (h : Step R u v) : Step R v u := by
  rcases h with (h|h|h|h)|h|h
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inr (.inr h)
  · exact .inr (.inl h)

/-- The cycle through all remaining vertices, for any order of the other branches
with few returns. Away from r and the centres it runs along the circuit. -/
theorem hamilton_order (hr : r ∉ S) (hl : l ∈ orders (D.Jᶜ.erase D.q))
    (few : #(D.returns l) ≤ 58 - 2 * #D.J) (hJ' : #D.J ≤ 29) (R : D.Rest l) :
    ∃ C : Cycle G, C.S = Sᶜ ∧ ∀ u v, C.uses u v → Step R u v := by
  classical
  obtain ⟨L,sys⟩ := D.cycles R
  have len := number sys hl few
  have along (C : Cycle G) (hC : C ∈ L) (u v : V) (h : C.uses u v) : Step R u v := by
    rcases h with ⟨hu,h⟩|⟨hv,h⟩
    · exact .inr (.inl ((sys.edges C hC u hu).symm.trans h))
    · exact .inr (.inr ((sys.edges C hC v hv).symm.trans h))
  have size := R.size
  have li := G.leaf_injective r
  let X : ℕ → Finset V := fun i => (block (R.b i) univ).image (G.leaf r)
  have memX {i : ℕ} {v : V} : v ∈ X i ↔ ∃ a, G.leaf r (R.b i,a) = v := by
    constructor
    · intro h
      obtain ⟨⟨j,a⟩,hx,rfl⟩ := mem_image.mp h
      obtain ⟨e,_⟩ := mem_block.mp hx
      simp only at e
      subst e
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact mem_image_of_mem _ (mem_block.mpr ⟨rfl,mem_univ _⟩)
  have W : Lane G (Step R) r R.m (fun i => G.centre r (R.b i)) X (D.whole R) r :=
    { symm := fun _ _ h => h.symm
      root := fun i _ => G.centre_mem r _
      useRoot := fun _ _ => .inl (.inl rfl)
      inj := fun i hi j hj h => R.inj i hi j hj (G.centre_injective r h)
      adj := by
        intro i _ x hx
        obtain ⟨a,rfl⟩ := memX.mp hx
        exact (G.leaf_mem r _).2
      use := fun _ _ _ _ _ => .inl (.inr (.inl (G.centre_mem r _)))
      big := by
        intro i _
        rw [card_image_of_injective _ li]
        unfold block
        rw [card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).2),card_univ,Fintype.card_fin]
        omega
      map := by
        intro i hi x hx
        obtain ⟨a,rfl⟩ := memX.mp hx
        rw [D.whole_out R (R.out i hi)]
        exact memX.mpr ⟨(move (G.fibres r) (R.b i,a) (R.σ (R.b i))).2,
          congrArg (G.leaf r) (Prod.ext (by rw [Laps.branch,R.next i hi]) rfl)⟩
      finj := by
        intro i hi x hx y hy h
        obtain ⟨a,rfl⟩ := memX.mp hx
        obtain ⟨b,rfl⟩ := memX.mp hy
        exact D.whole_inj R (D.out_total (R.out i hi)) (D.out_total (R.out i hi)) h
      dis := by
        intro i hi j hj x hx hy
        obtain ⟨a,rfl⟩ := memX.mp hx
        obtain ⟨b,h⟩ := memX.mp hy
        exact (R.inj j hj i hi (Prod.ext_iff.mp (li h)).1).symm
      noRoot := by
        intro i _ h
        obtain ⟨a,h⟩ := memX.mp h
        exact (G.leaf_mem r _).1 h
      noCentre := by
        intro i _ j _ h
        obtain ⟨a,h⟩ := memX.mp h
        exact G.leaf_not_centre r _ (h ▸ G.centre_mem r _) }
  have inX {i : ℕ} (hi : i + 1 < R.m) {x : V} (hx : x ∈ X i) : ∃ C ∈ L, x ∈ C.S := by
    obtain ⟨a,rfl⟩ := memX.mp hx
    exact in_cover.mp (by rw [sys.support]; exact D.out_total (R.out i hi))
  have fol (C : Cycle G) (hC : C ∈ L) :
      Follows G r R.m (fun i => G.centre r (R.b i)) X (D.whole R) 0 C := by
    refine ⟨fun i _ _ x _ h => .inl ⟨h,sys.edges C hC x h⟩,?_,?_,?_⟩
    · intro i _ hi
      obtain ⟨a,ha⟩ := visit sys hC (i := i) (by omega)
      exact ⟨_,memX.mpr ⟨a,rfl⟩,ha⟩
    · intro h
      rcases D.mem_total.mp (sub_total sys hC h) with h|⟨x,_,h⟩
      · obtain ⟨_,⟨x,_,h⟩|⟨j,_,_,h⟩⟩ := (mem_region G r S D.p).mp h
        · exact (G.leaf_mem r x).1 h
        · exact G.edge_ne (G.centre_mem r j) h.symm
      · exact (G.leaf_mem r x).1 h
    · intro i _ hi h
      rcases D.mem_total.mp (sub_total sys hC h) with h|⟨x,_,h⟩
      · obtain ⟨_,⟨x,_,h⟩|⟨j,hj,ne,h⟩⟩ := (mem_region G r S D.p).mp h
        · exact G.leaf_not_centre r x (h ▸ G.centre_mem r _)
        · have e := G.centre_injective r h
          by_cases h' : i + 1 < R.m
          · exact R.out i h' (e ▸ hj)
          · have : i = R.m - 1 := by omega
            rw [this,R.last] at e
            exact ne e
      · exact G.leaf_not_centre r x (h ▸ G.centre_mem r _)
  obtain ⟨b,hb⟩ : ∃ b, G.leaf r (R.b 0,b) = G.leaf r (D.q,0) := ⟨0,by rw [R.first]⟩
  have x0 : G.leaf r (D.q,0) ∈ X 0 := memX.mpr ⟨b,hb⟩
  obtain ⟨C,hC,hxC⟩ := inX (i := 0) (by omega) x0
  have perm := List.perm_cons_erase hC
  have mem (E : Cycle G) : E ∈ C::L.erase C ↔ E ∈ L := perm.symm.mem_iff
  have le := perm.length_eq
  rw [List.length_cons] at le
  obtain ⟨E,aE,mE⟩ := W.cycle (by omega) (C := C) (T := L.erase C) (by omega)
    ((perm.pairwise_iff (fun h => h.symm)).mp sys.sep)
    (fun E hE => fol E ((mem E).mp hE))
    (fun E hE i _ x _ h => sys.edges E ((mem E).mp hE) x h)
    (by
      intro i hi x hx
      obtain ⟨E,hE,h⟩ := inX hi hx
      exact ⟨E,(mem E).mpr hE,h⟩)
    x0 hxC (fun u v h _ => along C hC u v h)
    (fun D hD u v h => along D (List.mem_of_mem_erase hD) u v h)
    (by
      intro E hE h
      exact (fol E (List.mem_of_mem_erase hE)).noRoot h)
  refine ⟨E,?_,aE⟩
  have clean (j) (h : j ∉ D.J ∨ j = D.p) := D.clean j h
  ext v
  rw [mE,mem_compl]
  constructor
  · rintro (rfl|⟨i,hi,rfl⟩|⟨F,hF,hv⟩)
    · exact hr
    · refine (clean _ ?_).2
      by_cases h' : i + 1 < R.m
      · exact .inl (R.out i h')
      · right
        rw [← R.last]; congr 1; omega
    · rcases D.mem_total.mp (sub_total sys ((mem F).mp hF) hv) with h|⟨⟨j,a⟩,hx,rfl⟩
      · exact ((mem_region G r S D.p).mp h).1
      · intro h
        have := (mem_gone G r S).mpr h
        rw [(clean j (.inl hx)).1] at this
        exact notMem_empty _ this
  · intro hv
    have covered (h : v ∈ D.total) : ∃ F ∈ C::L.erase C, v ∈ F.S := by
      obtain ⟨F,hF,h⟩ := in_cover.mp (by rw [sys.support]; exact h)
      exact ⟨F,(mem F).mpr hF,h⟩
    by_cases h1 : v = r
    · exact .inl h1
    by_cases h2 : v ∈ G.N r
    · obtain ⟨j,rfl⟩ := G.centre_image r h2
      by_cases hj : j ∈ D.J
      · by_cases jp : j = D.p
        · exact .inr (.inl ⟨R.m-1,by omega,by rw [R.last,jp]⟩)
        · exact .inr (.inr (covered (D.mem_total.mpr (.inl
            ((mem_region G r S D.p).mpr ⟨hv,.inr ⟨j,hj,jp,rfl⟩⟩)))))
      · obtain ⟨i,hi,rfl⟩ := R.onto j hj
        exact .inr (.inl ⟨i,by omega,rfl⟩)
    · obtain ⟨x,rfl⟩ := (G.leaf_image r).mpr ⟨h1,h2⟩
      refine .inr (.inr (covered ?_))
      by_cases hj : x.1 ∈ D.J
      · exact D.mem_total.mpr (.inl ((mem_region G r S D.p).mpr ⟨hv,.inl ⟨x,hj,rfl⟩⟩))
      · exact D.out_total hj

/-- The cycle through all remaining vertices. -/
theorem hamilton (hr : r ∉ S) (hJ : #D.J ≤ 21) : ∃ C : Cycle G, C.S = Sᶜ := by
  obtain ⟨l,hl,few⟩ := D.exists_order hJ
  obtain ⟨R⟩ := D.exists_rest hl (by omega)
  obtain ⟨C,hC,_⟩ := hamilton_order hr hl (few.trans (by omega)) (by omega) R
  exact ⟨C,hC⟩

end Detour

/-- A Moore graph of degree 57 has a Hamilton cycle after any 18 vertices are deleted. -/
theorem hamilton_delete_vertices (G : Moore V) (S : Finset V) (hS : #S ≤ 18) :
    ∃ C : Cycle G, C.S = Sᶜ := by
  obtain ⟨r,hr,good⟩ := G.exists_root S hS
  obtain ⟨p,J,pJ,E,size,hp,rest⟩ := exists_detour (G := G) (r := r) hS
    (fun j h => (gone_le j).trans ((good _ (G.centre_mem r j)).1 h))
    (fun j h => (gone_le j).trans ((good _ (G.centre_mem r j)).2 h))
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < #Jᶜ by rw [card_compl,Fintype.card_fin]; omega)
  have qJ := mem_compl.mp hq
  obtain ⟨Φ,s,inj,_⟩ := E q qJ
  obtain ⟨g,path⟩ := s.path
  have zero {j} (h : load G r S j = 0) : gone G r S j = ∅ ∧ G.centre r j ∉ S := by
    unfold load at h
    split at h
    · omega
    · exact ⟨card_eq_zero.mp (by omega),by assumption⟩
  let D : Detour G r S := ⟨p,J,Φ,g,q,pJ,qJ,s.branch,path,inj,
    fun j h => zero (h.elim (rest j) (fun e => e ▸ hp))⟩
  exact D.hamilton hr (show #J ≤ 21 by omega)

end
end MooreWindows.Short
