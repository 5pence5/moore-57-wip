import MooreWindows.ShortTurn
import MooreWindows.HamiltonPairs

/-!
# Finishing the switched cycles

The switch for 3249 uses the centre at position 1. The Hamilton switch
uses positions 0, 1 and 2 and also the root. Starting immediately after
the used positions leaves exactly 28 or 27 disjoint pairs, respectively.
-/
namespace MooreWindows.Short.Route
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}
    (R : Route G r univ)

def extras (x : Branch) (ham : Bool) (U : Finset V) :=
  if ham then insert (G.centre r x) (insert (G.centre r (R.σ x))
    (insert (G.centre r (R.σ (R.σ x))) (insert r U)))
  else insert (G.centre r (R.σ x)) U

set_option maxRecDepth 4096 in
theorem finishTurnAvoid (x : Branch) (ham : Bool) (M : List (Cycle G)) (hs : Separate M)
    (hl : 0 < M.length) (hh : M.length ≤ 28)
    (hcov : cover M = R.extras x ham (chosen G r univ))
    (hm : ∀ C ∈ M, R.carries x C.S C) (large : ∀ i, 55 ≤ #(R.present M i)) :
    ∃ D : Cycle G, #D.S = (if ham then 3250 else 3249) ∧
      (ham = false → r ∉ D.S) ∧ (ham = true → ∀ i, 54 ≤ #(R.present [D] i)) := by
  have all : chosen G r univ ⊆ cover M := by
    rw [hcov]
    intro v hv
    cases ham <;> simp [extras,hv]
  have full (i : Branch) (h0 : i ≠ x) (h1 : i ≠ R.σ x) : R.present M i = univ := by
    apply eq_univ_of_forall
    intro a
    have hp : G.leaf r (i,a) ∈ chosen G r univ := by rw [chosen_leaf]; simp
    obtain ⟨C,hc,ha⟩ := in_cover.mp (all hp)
    exact R.mem_present.mpr ⟨C,hc,(hm C hc i h0 h1).2 _ (at_level.mpr ha)⟩
  have offer (j : ℕ) (lo : 2 ≤ j) (hi : j < 57) : R.offers M (R.σ^[j] x) := by
    let i := R.σ^[j] x
    have h0 : i ≠ x := fun h => show False by
      have := R.orbit_inj x j 0 hi (by decide) h
      omega
    have h1 : i ≠ R.σ x := fun h => show False by
      have := R.orbit_inj x j 1 hi (by decide) h
      omega
    constructor
    · have h := full i h0 h1
      change 3 ≤ #(R.present M i)
      rw [h,card_univ,Fintype.card_fin]; decide
    · intro C hc
      obtain ⟨⟨a,ha⟩,he⟩ := hm C hc i h0 h1
      exact ⟨a,he _ ha⟩
  have inj := G.centre_injective r
  have cent (i : Branch) : G.centre r i ∉ chosen G r univ := free i
  cases ham
  · change cover M = insert (G.centre r (R.σ x)) (chosen G r univ) at hcov
    have ho (k : ℕ) (h : k < 28) : R.offers M (R.σ^[2*k] (R.σ^[2] x)) := by
      rw [← Function.iterate_add_apply]
      exact offer _ (by omega) (by omega)
    have hf (k : ℕ) (h : k < 2*28) : G.centre r (R.σ^[k] (R.σ^[2] x)) ∉ cover M := by
      have hn : R.σ^[k] (R.σ^[2] x) ≠ R.σ x := by
        intro he
        have := R.orbit_inj (R.σ x) (k+1) 0 (by omega) (by decide) he
        omega
      simp only [hcov,mem_insert,not_or]
      exact ⟨inj.ne hn,cent _⟩
    obtain ⟨D,hd,sub⟩ := R.paired (mem_univ (R.σ^[2] x)) (q := 28) (by simp [Branch])
      hs hl (by omega) ho hf
    have hr : r ∉ cover M := by
      rw [hcov]
      intro hr
      rcases mem_insert.mp hr with h|h
      · exact G.edge_ne (G.centre_mem r _) h
      obtain ⟨a,_,he⟩ := (chosen_mem (G := G) (r := r) (S := univ) (x := r)).mp h
      exact (G.leaf_mem r a).1 he
    have freeD : r ∉ D.S := by
      intro h
      obtain ⟨i,_,hi⟩ := (sub r h).resolve_left hr
      exact G.edge_ne (G.centre_mem r i) hi.symm
    refine ⟨D,?_,fun _ => freeD,by simp⟩
    rw [hd,hcov,card_insert_of_notMem (cent _),chosen_size,card_univ,Fintype.card_fin]
    rfl
  · change cover M = insert (G.centre r x) (insert (G.centre r (R.σ x))
      (insert (G.centre r (R.σ (R.σ x))) (insert r (chosen G r univ)))) at hcov
    have root : r ∉ chosen G r univ := by
      intro hr
      obtain ⟨a,_,he⟩ := (chosen_mem (G := G) (r := r) (S := univ) (x := r)).mp hr
      exact (G.leaf_mem r a).1 he
    have cr (i) := (G.edge_ne (G.centre_mem r i)).symm
    have ho (k : ℕ) (h : k < 27) : R.offers M (R.σ^[2*k] (R.σ^[3] x)) := by
      rw [← Function.iterate_add_apply]
      exact offer _ (by omega) (by omega)
    have hf (k : ℕ) (h : k < 2*27) : G.centre r (R.σ^[k] (R.σ^[3] x)) ∉ cover M := by
      rw [← Function.iterate_add_apply]
      have hn (j : ℕ) (hj : j < 3) : R.σ^[k+3] x ≠ R.σ^[j] x := by
        intro he
        have := R.orbit_inj x (k+3) j (by omega) (by omega) he
        omega
      have h0 : R.σ^[k+3] x ≠ x := hn 0 (by decide)
      have h1 : R.σ^[k+3] x ≠ R.σ x := hn 1 (by decide)
      have h2 : R.σ^[k+3] x ≠ R.σ (R.σ x) := hn 2 (by decide)
      simp only [hcov,mem_insert,not_or]
      exact ⟨inj.ne h0,inj.ne h1,inj.ne h2,cr _,cent _⟩
    obtain ⟨D,hd,loss,other⟩ := R.pairedMany (mem_univ (R.σ^[3] x)) (q := 27) (by simp [Branch])
      hs hl hh ho hf
    have many (i : Branch) : 54 ≤ #(R.present [D] i) := by
      by_cases h : i = x ∨ i = R.σ x
      · have safe (k : ℕ) (hk : k < 27) : i ≠ R.σ^[2*k] (R.σ^[3] x) := by
          rw [← Function.iterate_add_apply]
          rcases h with e|e
          · rw [e]
            exact R.different (mem_univ x) (j := 0) (k := 2*k+3) (by simp [Branch])
              (by rw [card_univ,Fintype.card_fin]; omega) (by omega)
          · rw [e]
            exact R.different (mem_univ x) (j := 1) (k := 2*k+3) (by simp [Branch])
              (by rw [card_univ,Fintype.card_fin]; omega) (by omega)
        exact le_trans (by decide : 54 ≤ 55) ((large i).trans (other i safe))
      · have h' := loss i
        rw [full i (fun hi => h (.inl hi)) (fun hi => h (.inr hi)),card_univ,Fintype.card_fin] at h'
        omega
    refine ⟨D,?_,by simp,fun _ => many⟩
    rw [hd,hcov,card_insert_of_notMem
      (by simp [inj.ne (R.diff (mem_univ x)),inj.ne (R.apart (mem_univ x)),cr,cent]),
      card_insert_of_notMem (by simp [inj.ne (R.diff (mem_univ (R.σ x))),cr,cent]),
      card_insert_of_notMem (by simp [cr,cent]),card_insert_of_notMem root,chosen_size,
      card_univ,Fintype.card_fin]
    rfl

end
end MooreWindows.Short.Route
