import MooreWindows.SurgeryArc
import MooreWindows.ShortFibres

/-!
# Adding exactly two or three vertices

The spare-branch argument can use the new cycle's own successor. There
is no need to keep track of removed edges or even to prescribe a factor.
The spare centre has at most two used leaves and we may forbid the root
as well. Avoid the centre's neighbours and the neighbours of those three
blocked vertices. A run of three consecutive unspoiled vertices suffices.
-/

namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

namespace Moore
variable (G : Moore V)

def branch (r a : V) := insert a ((G.N a).erase r)

theorem branches {r a b : V} (ha : a ∈ G.N r) (hb : b ∈ G.N r) (hne : a ≠ b) :
    Disjoint (G.branch r a) (G.branch r b) := by
  apply disjoint_left.mpr
  intro x hx hy
  rcases mem_insert.mp hx with rfl|hx
  · rcases mem_insert.mp hy with e|h
    · exact hne e
    · exact G.apart (G.symm hb) (G.symm ha) (mem_of_mem_erase h)
  rcases mem_insert.mp hy with rfl|hy
  · exact G.apart (G.symm ha) (G.symm hb) (mem_of_mem_erase hx)
  exact (mem_erase.mp hx).1
    (G.unique hne (mem_of_mem_erase hx) (mem_of_mem_erase hy) (G.symm ha) (G.symm hb))

theorem between {x a : V} (hne : x ≠ a) (hx : x ∉ G.N a) :
    ∃ y ∈ G.N a, y ∈ G.N x := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(G.N a ∩ G.N x) by rw [G.one hne.symm hx]; decide)
  exact ⟨y,mem_inter.mp hy⟩

end Moore

namespace Cycle
variable (C : Cycle G)

theorem three_clean (B : Finset V) (hb : 3 * #B < #C.S) :
    ∃ x ∈ C.S, x ∉ B ∧ C.next x ∉ B ∧ C.next (C.next x) ∉ B := by
  let w := fun t => if t ∈ B then (1:ℤ) else 0
  by_contra! hn
  have covers : ∀ x ∈ C.S, 1 ≤ w x + w (C.next x) + w (C.next (C.next x)) := by
    intro x hx
    have h := hn x hx
    unfold w
    split_ifs <;> first | decide | tauto
  have hi := sum_le_sum covers
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,
    C.shift (fun x => w (C.next x)), C.shift w] at hi
  have he : ∑ x ∈ C.S, w x = ((C.S ∩ B).card : ℤ) := by
    simp only [w,sum_boole,filter_mem_eq_inter]
  have := card_le_card (inter_subset_right (s₁ := C.S) (s₂ := B))
  omega

def Spare (r a : V) := a ∉ C.S ∧ #((G.N a).erase r ∩ C.S) ≤ 2

/-- Find three successive vertices with unused neighbours in the
specified branch. The middle vertex is outside this branch too. -/
theorem clean (r a : V) (hs : C.Spare r a) (hl : 685 ≤ #C.S) :
    ∃ x ∈ C.S, ∃ y ∈ (G.N a).erase r, ∃ u ∈ (G.N a).erase r, ∃ v ∈ (G.N a).erase r,
      y ∉ C.S ∧ u ∉ C.S ∧ v ∉ C.S ∧ y ∈ G.N x ∧ u ∈ G.N (C.next x) ∧
      v ∈ G.N (C.next (C.next x)) ∧ y ≠ u ∧ y ≠ v := by
  let B := insert r ((G.N a).erase r ∩ C.S)
  let bad := G.N a ∪ B.biUnion G.N
  have hb : #B ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ hs.2)
  have hl' : 3*#bad < #C.S := by
    have hu := card_biUnion_le (s := B) (t := G.N)
    simp only [G.reg,sum_const,smul_eq_mul] at hu
    have he : #bad ≤ #(G.N a) + #(B.biUnion G.N) := card_union_le _ _
    rw [G.reg] at he
    omega
  obtain ⟨x,hx,h₀,h₁,h₂⟩ := C.three_clean bad hl'
  have pick (t : V) (ht : t ∈ C.S) (h : t ∉ bad) :
      ∃ y ∈ (G.N a).erase r, y ∉ C.S ∧ y ∈ G.N t := by
    obtain ⟨y,hy,e⟩ := G.between (show t ≠ a from fun h' => hs.1 (h' ▸ ht))
      (fun k => h (mem_union_left _ k))
    have hnb : y ∉ B := fun k => h (mem_union_right _
      (mem_biUnion.mpr ⟨y,k,G.symm e⟩))
    have hya := mem_erase.mpr ⟨show y ≠ r from fun k => hnb (mem_insert.mpr (.inl k)),hy⟩
    exact ⟨y,hya,fun k => hnb (mem_insert_of_mem (mem_inter.mpr ⟨hya,k⟩)),e⟩
  obtain ⟨y,hy,hy',ey⟩ := pick x hx h₀
  obtain ⟨u,hu,hu',eu⟩ := pick _ (C.closed _ hx) h₁
  obtain ⟨v,hv,hv',ev⟩ := pick _ (C.closed _ (C.closed _ hx)) h₂
  refine ⟨x,hx,y,hy,u,hu,v,hv,hy',hu',hv',ey,eu,ev,?_,?_⟩
  · rintro rfl
    exact G.apart ey eu (C.edge _ hx)
  · rintro rfl
    have eq := G.unique (C.distinct hx) ey ev (C.edge _ hx) (G.symm (C.edge _ (C.closed _ hx)))
    exact hy' (eq.symm ▸ C.closed _ hx)


/-- Paper 9, extra-vertex lemma. All new vertices lie in the requested
branch, even if the cycle already used two leaves there. -/
theorem extra (r a : V) (hs : C.Spare r a) (hl : 685 ≤ #C.S) {d : ℕ}
    (hd : d = 2 ∨ d = 3) :
    ∃ D : Cycle G, D.S ⊆ C.S ∪ G.branch r a ∧ #D.S = #C.S + d := by
  obtain ⟨x,hx,y,hy,u,hu,v,hv,hy',hu',hv',ey,eu,ev,dyu,dyv⟩ := C.clean r a hs hl
  have ha := hs.1
  let A := C.cut x hx
  have m : 2 ≤ #A.S := by change 2 ≤ #C.S; omega
  have reserve {z : V} (hz : z ∈ (G.N a).erase r) :
      insert y (insert z (insert a C.S)) ⊆ C.S ∪ G.branch r a := by
    apply insert_subset (mem_union_right _ (mem_insert_of_mem hy))
    apply insert_subset (mem_union_right _ (mem_insert_of_mem hz))
    exact insert_subset (mem_union_right _ (mem_insert_self _ _)) subset_union_left
  rcases hd with rfl|rfl
  · obtain ⟨D,hD,hsize,_⟩ := (A.tail m).triple (fun h => ha (mem_of_mem_erase h))
      (fun h => hy' (mem_of_mem_erase h)) (fun h => hv' (mem_of_mem_erase h))
      dyv ey (mem_of_mem_erase hy) (mem_of_mem_erase hv) ev
    refine ⟨D,?_,?_⟩
    · rw [hD]
      exact (insert_subset_insert _ (insert_subset_insert _ (insert_subset_insert _
        (erase_subset _ _)))).trans (reserve hv)
    · have hcard : #(A.tail m).S + 1 = #C.S := card_erase_add_one (C.closed _ hx)
      omega
  · obtain ⟨D,hD,hsize,_⟩ := A.triple ha hy' hu' dyu ey
      (mem_of_mem_erase hy) (mem_of_mem_erase hu) eu
    exact ⟨D,by rw [hD]; exact reserve hu,hsize⟩

theorem spare_of_subset {D : Cycle G} {r a b : V}
    (ha : a ∈ G.N r) (hb : b ∈ G.N r) (hne : a ≠ b)
    (h : C.Spare r b) (hs : D.S ⊆ C.S ∪ G.branch r a) : D.Spare r b := by
  have hd := G.branches ha hb hne
  have old : ∀ t ∈ D.S, t ∈ G.branch r b → t ∈ C.S :=
    fun _ ht hb' => (mem_union.mp (hs ht)).resolve_right (disjoint_right.mp hd hb')
  refine ⟨fun h' => h.1 (old b h' (mem_insert_self _ _)), le_trans (card_le_card ?_) h.2⟩
  intro t ht
  obtain ⟨ht',hm⟩ := mem_inter.mp ht
  exact mem_inter.mpr ⟨ht',old t hm (mem_insert_of_mem ht')⟩

/-- Multiple spare branches can be spent in any prescribed order.
A two-vertex debt from an earlier short link can appear in this list. -/
theorem extras (r : V) (hl : 685 ≤ #C.S) (L : List (V × ℕ))
    (hs : ∀ z ∈ L, z.1 ∈ G.N r ∧ C.Spare r z.1 ∧ (z.2 = 2 ∨ z.2 = 3))
    (hd : L.Pairwise (fun x y => x.1 ≠ y.1)) :
    ∃ D : Cycle G, #D.S = #C.S + (L.map Prod.snd).sum := by
  induction L generalizing C with
  | nil => exact ⟨C,by simp⟩
  | cons z zs ih =>
    obtain ⟨ha,hc,hi⟩ := hs z (by simp)
    obtain ⟨D,hsD,hlD⟩ := C.extra r z.1 hc hl hi
    obtain ⟨hp,hds⟩ := List.pairwise_cons.mp hd
    have next : ∀ w ∈ zs, w.1 ∈ G.N r ∧ D.Spare r w.1 ∧ (w.2 = 2 ∨ w.2 = 3) := by
      intro w hw
      obtain ⟨hb,hw',hi'⟩ := hs w (List.mem_cons_of_mem _ hw)
      exact ⟨hb,C.spare_of_subset ha hb (hp w hw) hw' hsD,hi'⟩
    obtain ⟨E,he⟩ := ih D (by omega) next hds
    exact ⟨E,by simp only [List.map_cons,List.sum_cons]; omega⟩

end Cycle
end MooreWindows.Short
