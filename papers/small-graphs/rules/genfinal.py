LEAN='../lean/'  # run from this folder
import json,re
conn=json.load(open('conn.json'));P=LEAN+'PetersenParity/Forced/'
exec(open('gencert.py').read().split('out=[]')[0].replace("sys.exit","")) # names, der, nm
pos8,pos1=pos[8],pos[1]
hyp='(hG : Moore G k) (hI : ¬ Involutional G)'
S=f'''import PetersenParity.Forced.All12
import PetersenParity.Count
/-! # The patterns from which all others follow (certificates filled in by code/genfinal.py) -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Forced
open PetersenParity Finset
universe u v
variable {{V : Type v}} [Fintype V] [DecidableEq V] {{G : SimpleGraph V}} [DecidableRel G.Adj] {{k : ℕ}}

theorem occ_of_map {{W : Type*}} {{H : SimpleGraph W}} (h : Nonempty (H ↪g G)) {{n T : ℕ}} (f : Fin n → W)
    (hf : (∀ i j, f i = f j → i = j) ∧ ∀ i j, H.Adj (f i) (f j) ↔ (pat n T).Adj i j) : Occ G (pat n T) := by
  obtain ⟨g⟩ := h
  exact ⟨(⟨⟨f, fun i j e => hf.1 i j e⟩, fun {{i j}} => hf.2 i j⟩ : pat n T ↪g H).trans g⟩

theorem occ_P {hyp} : Occ G (pat 10 T_P) :=
  occ_of_map (hG.exists_petersenMinus hI) {conn['P']} (by decide +kernel)
'''
for s in ('F1','F2','F3','F4','F5'):
    nme,p=conn[s]
    S+=f"theorem occ_{s} (h : Occurs G {nme}) : Occ G (pat 12 T_{s}) := occ_of_map h (![{', '.join(map(str,p))}] : Fin 12 → Fin 12) (by decide +kernel)\n"
# long cycle
nmz=['r','a','b','c']+[f'w{i}' for i in range(9)]
E=[(0,1),(0,2),(0,3)]+[(1+i%3,4+i) for i in range(9)]+[(4+i,5+i) for i in range(8)]
es={}
def eh(x,y): return es[(x,y)] if (x,y) in es else es[(y,x)]+'.symm'
for i,(x,y) in enumerate(E[:3]):es[(x,y)]='r'+'abc'[i]
for i in range(9):es[(1+i%3,4+i)]=f'e{i}'
for i in range(8):es[(4+i,5+i)]=f'p{i}'
br='abc'
S+='''
/-- A return map with a cycle of length at least four gives the pattern `L1`. -/
theorem occ_L1 (hG : Moore G k) (hI : ¬ Involutional G) : Occ G (pat 13 T_L1) := by
  have h := hG.long_cycle hI
  unfold ShortCycles at h
  push Not at h
  obtain ⟨r, a, b, c, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, ra, rb, rc, ab, bc, ac, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
    z0, z1, z2, z3, z4, z5, z6, z7, z8, -, p0, p1, p2, p3, p4, p5, p6, p7, p8, d3, d6, d9⟩ := h
  have T := @hG.tri
  have U := @hG.uniq
'''
ne={}
def have(x,y,t):
    global S
    ne[(x,y)]=f'n{x}_{y}';S+=f'  have n{x}_{y} : {nmz[x]} ≠ {nmz[y]} := {t}\n'
for i in (1,2,3):have(0,i,eh(0,i)+'.ne')
have(1,2,'ab');have(1,3,'ac');have(2,3,'bc')
for i in range(9):have(0,4+i,f'z{i}.symm')
bb={(1,2):'ab',(1,3):'ac',(2,3):'bc'}
# branch point x vs w_i
for i in range(9):
    for x in (1,2,3):
        b=1+i%3
        if b==x: have(x,4+i,f'e{i}.ne')
        else: have(x,4+i,f'by rintro rfl; exact T r{br[b-1]} e{i} r{br[x-1]}.symm')
# same branch first, in order
have(4,7,'fun e => d3 e.symm');have(4,10,'fun e => d6 e.symm')
def back(i,j): # w_i != w_j from w_{i-1} != w_{j-1}
    b=(i-1)%3+1
    # w_{i-1}, w_{j-1} adjacent to branch b and to w_i = w_j
    have(4+i,4+j,f'by\n    intro e; rw [← e] at p{j-1}\n    exact n{4+i-1}_{4+j-1} (U (p := {br[b-1]}) (q := w{i}) n{b}_{4+i} e{i-1}.symm p{i-1} e{j-1}.symm p{j-1})')
for i,j in [(1,4),(2,5),(3,6),(4,7),(5,8),(1,7),(2,8)]:back(i,j)
for i in range(9):
    for j in range(i+1,9):
        if i%3!=j%3:
            bi,bj=br[i%3],br[j%3];x,y=1+i%3,1+j%3
            nn=f'n{min(x,y)}_{max(x,y)}'+('.symm' if x>y else '')
            have(4+i,4+j,f'by\n    intro e; rw [← e] at e{j}\n    exact z{i} (U {nn} e{i}.symm e{j}.symm r{bi} r{bj})')
S+='''  have far : ¬ G.Adj w0 w8 := fun e => d9 (U (p := a) (q := w8) n1_12 e9.symm p8.symm e0.symm e)
'''
S+=f"  let f : Fin 13 → V := ![{', '.join(nmz)}]\n"
lw=num([sum(1<<y if x==i else 1<<x for x,y in E if i in(x,y)) for i in range(13)])
S+=f'''  have h : Occ G (pat 13 {lw}) := by
    refine hG.girth5.occ f (fun x y h => ?_) (fun x y h => ?_) (fun x y h h' => ?_)
    · have : ∀ x y : Fin 13, (pat 13 {lw}).Adj x y → (x, y) ∈ edges ∨ (y, x) ∈ edges := by decide +kernel
      have key : ∀ e ∈ edges, G.Adj (f e.1) (f e.2) := by
        simp only [edges, List.forall_mem_cons]
        exact ⟨{', '.join(eh(x,y) for x,y in E)}, fun _ h => absurd h List.not_mem_nil⟩
      rcases this x y h with h | h
      · exact key _ h
      · exact (key _ h).symm
    · by_contra c
      have key : ∀ x y : Fin 13, x < y → f x ≠ f y := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> first | (exact absurd hxy (by decide)) | assumption
      rcases lt_or_gt_of_ne c with q | q
      · exact key x y q h
      · exact key y x q h.symm
    · have : ∀ x y : Fin 13, x ≠ y → ¬ (pat 13 {lw}).Adj x y → (x = 4 ∧ y = 12) ∨ (x = 12 ∧ y = 4) ∨ Near (pat 13 {lw}) x y := by
        unfold Near; decide +kernel
      rcases this x y h h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      · exact Or.inr far
      · exact Or.inr fun e => far e.symm
      · exact Or.inl h
  exact occ_of_map h (![{', '.join(map(str,conn['L1']))}] : Fin 13 → Fin 13) (by decide +kernel)
'''
S=S.replace('/-- A return map with',"/-- The lines of `L1`. -/\ndef edges : List (Fin 13 × Fin 13) := ["+', '.join(f'({x}, {y})' for x,y in E)+']\n\n/-- A return map with')
S+=f'''
/-- What is used about `G`: it is a Moore graph of degree at least 57 with the patterns from the earlier files. -/
structure Base (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop where
  moore : Moore G k
  deg : 57 ≤ k
  ne : Nonempty V
  inv : ¬ Involutional G
  f2 : Occurs G F2_0A ∧ Occurs G F2_04

variable (B : Base G k)
include B
theorem Base.r12 : ∀ r ∈ R_12, Occ G (pat r.1 r.2) := by
  have hG := B.moore
  obtain ⟨h7, h5, h17⟩ := hG.occurs_F1 B.inv
  simp only [R_12, List.forall_mem_cons]
  exact ⟨occ_P hG B.inv, {', '.join('occ_'+nm[s]+' '+{'F1_07':'h7','F1_05':'h5','F1_17':'h17','F2_0A':'B.f2.1','F2_04':'B.f2.2'}[conn[nm[s]][0]] for s in seeds[1:])}, fun _ h => absurd h List.not_mem_nil⟩

omit B in
theorem no_X {{W : Type*}} [Fintype W] {{H : SimpleGraph W}} (h : Fintype.card W ≤ 12) : ¬ Occ H (pat 13 T_X) := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_fin] at this; omega

/-- All patterns on at most 12 points. -/
theorem Base.small12 {{W : Type u}} [Fintype W] {{H : SimpleGraph W}} (h : Fintype.card W ≤ 12) (g : Girth5 H) (t : TwoDeg H) :
    Occ G H := by
  classical
  have := B.ne
  exact small B.moore B.deg B.r12 L_12_eq D_12_ok (by decide) run12 (by decide) _ W H rfl h g t (no_X h) fun h => Bool.noConfusion h

omit B in
theorem twoDeg_R2 : TwoDeg (pat 13 T_R2) := by
  have key : ∀ v : Fin 13, (univ.filter fun w => w ≤ v ∧ (pat 13 T_R2).Adj v w).card ≤ 2 := by decide +kernel
  intro S hS
  refine ⟨S.max' hS, S.max'_mem hS, fun N hN h => le_trans (card_le_card (t := univ.filter fun w => w ≤ S.max' hS ∧
    (pat 13 T_R2).Adj (S.max' hS) w) fun w hw => ?_) (key (S.max' hS))⟩
  exact mem_filter.2 ⟨mem_univ _, S.le_max' _ (hN hw), h w hw⟩

omit B in
theorem girth5_R2 : Girth5 (pat 13 T_R2) := by
  have h1 : ∀ x y z, (pat 13 T_R2).Adj x y → (pat 13 T_R2).Adj y z → (pat 13 T_R2).Adj z x → False := by decide +kernel
  have h2 : ∀ p q, p ≠ q → ∀ w, (pat 13 T_R2).Adj w p → (pat 13 T_R2).Adj w q → ∀ w', (pat 13 T_R2).Adj w' p →
      (pat 13 T_R2).Adj w' q → w = w' := by decide +kernel
  exact ⟨fun a b c => h1 _ _ _ a b c, fun n a b c d => h2 _ _ n _ a b _ c d⟩

theorem Base.occ_R : Occ G (pat 13 T_R) := by
  classical
  have h1 : End (pat 13 T_R2) {pos8} {pos1} := by unfold End Two; decide +kernel
  have h2 : End (pat 13 T_R2) {pos1} {pos8} := by unfold End Two; decide +kernel
  refine copy_sound B.moore.girth5 (attach_line B.moore girth5_R2 (by decide +kernel) ?_ (fun S hS => ?_)
    (s := {pos8}) (t := {pos1}) (by decide +kernel) h1 h2) R_R2
  · have := B.deg
    rw [Fintype.card_fin]; omega
  · have f : (pat 13 T_R2).induce ((S : Set (Fin 13))ᶜ) ↪g pat 13 T_R2 := SimpleGraph.Embedding.induce _
    refine B.small12 ?_ (girth5_R2.part f) (twoDeg_R2.part f)
    obtain ⟨x, hx⟩ := hS
    have := Fintype.card_subtype_lt (p := fun y => y ∈ ((S : Set (Fin 13))ᶜ)) (x := x) (by simpa using hx)
    rw [Fintype.card_fin] at this
    exact Nat.le_of_lt_succ this
'''
for t,s,c in der:
    src=nm[s]
    h={'L1':'(occ_L1 B.moore B.inv)','R':'B.occ_R'}.get(src) or (f'B.occ_{src}' if src[0] in 'QLYR' else f"(B.r12 (_, T_{src}) (by simp [R_12]))")
    S+=f'theorem Base.occ_{nm[t]} : Occ G (pat {len(G[t])} T_{nm[t]}) := derive B.moore _ _ check_{nm[t]}.1 check_{nm[t]}.2 {h}\n'
S+='end PetersenParity.Forced\n'
open(P+'Seeds.lean','w').write(S)
Rl=[L1]+[d[0] for d in der]
i3=conn['L3']
F=f'''import PetersenParity.Forced.Seeds
import PetersenParity.Forced.All13
import PetersenParity.Forced.All16
/-! # Small patterns in every Moore graph of degree 57

`G` is a 57-regular graph on 3,250 points with girth at least five and `H` is a finite graph with girth at least five.
`H` occurs in `G` if it is an induced subgraph of `G`. -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Forced
open PetersenParity Finset
universe u v
variable {{V : Type v}} [Fintype V] [DecidableEq V] {{G : SimpleGraph V}} [DecidableRel G.Adj] {{k : ℕ}}

theorem _root_.PetersenParity.Girth5.of_egirth {{W : Type*}} {{H : SimpleGraph W}} (h : 5 ≤ H.egirth) : Girth5 H := by
  constructor
  · intro x y z xy yz zx
    have hc : (SimpleGraph.Walk.cons xy (.cons yz (.cons zx .nil))).IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      have := xy.ne; have := yz.ne; have := zx.ne
      simp_all [eq_comm]
    have := h.trans hc.egirth_le_length
    simp at this; exact absurd this (by decide)
  · intro p q w w' hpq h1 h2 h3 h4
    by_contra hw
    have hc : (SimpleGraph.Walk.cons h1 (.cons h3.symm (.cons h4 (.cons h2.symm .nil)))).IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne
      simp_all [eq_comm]
    have := h.trans hc.egirth_le_length
    simp at this; exact absurd this (by decide)

theorem Base.of_57 (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1) (hgirth : 5 ≤ G.egirth) : Base G 57 := by
  have hG := Moore.of_girth hreg hcard hgirth
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  exact ⟨hG, le_rfl, this, fun hI => absurd (hG.mod_four hI (by decide) (by decide)) (by decide), hG.occurs_F2 (by decide)⟩

theorem Base.r16 (B : Base G k) : ∀ r ∈ R_16, Occ G (pat r.1 r.2) := by
  have h := B.r12
  simp only [R_12, R_16, List.forall_mem_cons] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, B.occ_Y, fun _ h => absurd h List.not_mem_nil⟩

theorem Base.r13 (B : Base G k) : ∀ r ∈ R_13, Occ G (pat r.1 r.2) := by
  have h := B.r12
  simp only [R_12, R_13, List.forall_mem_cons] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, occ_L1 B.moore B.inv, {', '.join('B.occ_'+nm[s] for s in Rl[1:])},
    fun _ h => absurd h List.not_mem_nil⟩

/-! ### The Petersen graph -/
def L3 : List (ℕ × ℕ) := [{', '.join(f'({m}, {a})' for m,a,_ in i3)}]
theorem run3 : go (par3 L3) 30 1 0 0 0 = true := by decide +kernel

/-- No part of `H` is a Petersen graph. -/
def NoPetersen {{W : Type*}} (H : SimpleGraph W) : Prop := ∀ f : petersen →g H, ¬ Function.Injective f

theorem no_L3 {{W : Type*}} {{H : SimpleGraph W}} (h : NoPetersen H) : ∀ p ∈ L3, ¬ Occ H (pat p.1 p.2) := by
  have key : ∀ {{T : ℕ}} (p : ZMod 5 × Bool → Fin 10), ((∀ x y, p x = p y → x = y) ∧ ∀ x y, petersen.Adj x y → (pat 10 T).Adj (p x) (p y)) →
      ¬ Occ H (pat 10 T) := fun p hp ⟨f⟩ =>
    h ⟨fun x => f (p x), fun {{x y}} e => f.map_adj_iff.2 (hp.2 x y e)⟩ fun x y e => hp.1 x y (f.injective e)
  simp only [L3, List.forall_mem_cons]
  exact ⟨{', '.join(f"key (fun x => (![{', '.join(map(str,p))}] : Fin 10 → Fin 10) ⟨x.1.val + (if x.2 then 5 else 0), by have := ZMod.val_lt x.1; split <;> omega⟩) (by decide +kernel)" for _,_,p in i3)},
    fun _ h => absurd h List.not_mem_nil⟩

/-- Ten points that carry a Petersen graph span at least 15 lines. -/
theorem noPetersen_of_four {{W : Type*}} [DecidableEq W] {{H : SimpleGraph W}} [DecidableRel H.Adj]
    (hs : ∀ S : Finset W, (H.induce (S : Set W)).edgeFinset.card ≤ S.card + 4) : NoPetersen H := by
  intro f hf
  let S : Finset W := univ.image f
  have hS : S.card = 10 := by rw [card_image_of_injective _ hf]; decide
  let g : ZMod 5 × Bool → ↥(S : Set W) := fun x => ⟨f x, mem_image_of_mem _ (mem_univ _)⟩
  have hg : Function.Injective g := fun x y e => hf (congrArg Subtype.val e)
  have h15 : petersen.edgeFinset.card = 15 := by decide +kernel
  have h := card_le_card_of_injOn (s := petersen.edgeFinset) (t := (H.induce (S : Set W)).edgeFinset) (Sym2.map g)
    (fun e he => ?_) (Sym2.map.injective hg).injOn
  · have := hs S; omega
  · induction e using Sym2.ind with
    | _ x y =>
      rw [mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rw [Sym2.map_mk, mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact f.map_adj he

/-! ### The theorems -/
section
variable (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1) (hgirth : 5 ≤ G.egirth)
variable {{W : Type u}} [Fintype W] (H : SimpleGraph W) (hH : 5 ≤ H.egirth)
include hreg hcard hgirth hH

/-- **Theorem A.** Every graph of girth at least five on at most 12 points, in which every nonempty set of points has a
member with at most two neighbours in the set, is an induced subgraph of `G`. -/
theorem patterns_12 (hW : Fintype.card W ≤ 12) (t : TwoDeg H) : Nonempty (H ↪g G) :=
  (Base.of_57 hreg hcard hgirth).small12 hW (.of_egirth hH) t

/-- **Theorem B.** Every graph of girth at least five on at most 11 points that contains no Petersen graph is an induced subgraph
of `G`. -/
theorem patterns_11 (hW : Fintype.card W ≤ 11) (hP : NoPetersen H) : Nonempty (H ↪g G) :=
  patterns_12 hreg hcard hgirth H hH (by omega)
    (twoDeg_of run3 (.of_egirth hH) (no_L3 hP) fun S _ => (card_le_univ S).trans hW)

/-- The one pattern on 13 points that stays open. -/
def openPattern : SimpleGraph (Fin 13) := pat 13 T_X

/-- **Theorem C.** The same for 13 points, with one possible exception. -/
theorem patterns_13 (hW : Fintype.card W ≤ 13) (t : TwoDeg H) (hX : ¬ Nonempty (openPattern ≃g H)) : Nonempty (H ↪g G) := by
  classical
  have B := Base.of_57 hreg hcard hgirth
  have := B.ne
  refine small B.moore B.deg B.r13 L_13_eq D_13_ok (by decide) run13 (by decide) _ W H rfl hW (.of_egirth hH) t ?_
    fun h => Bool.noConfusion h
  rintro ⟨f⟩
  have h1 : Fintype.card (Fin 13) = Fintype.card W :=
    le_antisymm (Fintype.card_le_of_injective f f.injective) (by rw [Fintype.card_fin]; exact hW)
  exact hX ⟨⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, h1⟩), f.map_adj_iff⟩⟩

open Classical in
/-- **Theorem D.** Let `H` have girth at least five and at most 16 points. If `H` contains no Petersen graph and any `s` points of
`H` span at most `s + 5` lines, then `H` is an induced subgraph of `G`. -/
theorem patterns_16 (hW : Fintype.card W ≤ 16) (hP : NoPetersen H)
    (hs : ∀ S : Finset W, (H.induce (S : Set W)).edgeFinset.card ≤ S.card + 5) : Nonempty (H ↪g G) := by
  have B := Base.of_57 hreg hcard hgirth
  have := B.ne
  have sp : Sparse H := by
    intro S
    have h1 := (H.induce (S : Set W)).sum_degrees_eq_twice_card_edges
    have h2 : ∑ v ∈ S, (S.filter fun w => H.Adj v w).card = ∑ v : ↥(S : Set W), (H.induce (S : Set W)).degree v := by
      rw [← sum_coe_sort S]
      refine sum_congr rfl fun v _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      symm
      refine card_bij (fun w _ => (w : W)) (fun w hw => ?_) (fun w _ w' _ e => Subtype.ext e) fun w hw => ?_
      · exact mem_filter.2 ⟨w.2, by simpa using hw⟩
      · obtain ⟨a, b⟩ := mem_filter.1 hw
        exact ⟨⟨w, a⟩, by simpa using b, rfl⟩
    have h3 := hs S
    have h4 : ∑ v ∈ S, (S.filter fun w => H.Adj v w).card ≤ 2 * (S.card + 5) := by
      rw [h2, h1]; omega
    convert h4
  have t : TwoDeg H := twoDeg_of run3 (.of_egirth hH) (no_L3 hP) sp.le
  refine small B.moore B.deg B.r16 L_16_eq D_16_ok (by decide) run16 (by decide) _ W H rfl hW (.of_egirth hH) t ?_ fun _ => sp
  -- the open pattern has 13 points and 19 lines
  rintro ⟨f⟩
  have h := sp.part f univ
  have h' : ∑ v, ((univ : Finset (Fin 13)).filter fun w => (pat 13 T_X).Adj v w).card ≤ 2 * (13 + 5) := by
    convert h
    simp
  exact absurd h' (by decide +kernel)

open Classical in
/-- **Theorem E.** If any `s` points of `H` span at most `s + 4` lines, no condition on the Petersen graph is needed. -/
theorem patterns_16_four (hW : Fintype.card W ≤ 16)
    (hs : ∀ S : Finset W, (H.induce (S : Set W)).edgeFinset.card ≤ S.card + 4) : Nonempty (H ↪g G) :=
  patterns_16 hreg hcard hgirth H hH hW (noPetersen_of_four hs) fun S => (hs S).trans (by omega)
end
end PetersenParity.Forced
'''

open(P+'Final.lean','w').write(F)
