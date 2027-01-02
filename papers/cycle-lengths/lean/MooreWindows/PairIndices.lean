import MooreWindows.ShortRoute

/-!
# Disjoint consecutive centre pairs avoiding a gap

A repeated iterate before the length of a route would trap the complete
orbit in a smaller set. For the full route we choose the third omitted
position on the side making each residual run even.
-/
namespace MooreWindows.Short.Route
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}
    {S : Finset Branch}

private theorem shortRepeat (R : Route G r S) {x : Branch} (hx : x ∈ S)
    {i j : ℕ} (hij : i < j) (he : R.σ^[i] x = R.σ^[j] x) : #S ≤ j := by
  let f := fun k : ℕ => R.σ^[k] x
  have sub : S ⊆ (range j).image f := by
    refine R.orbit (fun a => a ∈ (range j).image f)
      ⟨x,hx,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩ ?_
    intro a _ ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    have hkj := mem_range.mp hk
    have hs : f (k+1) = R.σ (f k) := Function.iterate_succ_apply' _ _ _
    by_cases h : k+1 < j
    · exact mem_image.mpr ⟨k+1,mem_range.mpr h,hs⟩
    · have hj : k+1 = j := by omega
      rw [hj] at hs
      exact mem_image.mpr ⟨i,mem_range.mpr hij,he.trans hs⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_range j).le)

theorem orbit_injOn (R : Route G r S) {x : Branch} (hx : x ∈ S)
    (i j : ℕ) (hi : i < #S) (hj : j < #S) (he : R.σ^[i] x = R.σ^[j] x) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((Nat.not_le.mpr hj) (R.shortRepeat hx h he))
  · exact h
  · exact False.elim ((Nat.not_le.mpr hi) (R.shortRepeat hx h he.symm))

theorem orbit_inj (R : Route G r univ) (x : Branch) (i j : ℕ) (hi : i < 57) (hj : j < 57)
    (he : R.σ^[i] x = R.σ^[j] x) : i = j :=
  R.orbit_injOn (mem_univ x) i j (by simpa [Branch] using hi) (by simpa [Branch] using hj) he


/-- The 28 pairs after position zero start at offsets 1, 3, …, 55.
Skip precisely the pair containing offset d+1, indexed by d/2. -/
def pairStart (d k : ℕ) := if k < d/2 then 2*k+1 else 2*k+3

def partner (d : ℕ) := if d % 2 = 1 then d else d+2

private theorem bounded {d k : ℕ} (hk : k < 27) :
    1 ≤ pairStart d k ∧ pairStart d k + 1 < 57 := by
  unfold pairStart
  split <;> omega

private theorem away {d k : ℕ} :
    pairStart d k ≠ d+1 ∧ pairStart d k + 1 ≠ d+1 ∧
    pairStart d k ≠ partner d ∧ pairStart d k + 1 ≠ partner d := by
  unfold pairStart partner
  split_ifs <;> omega

theorem pairIndices (R : Route G r univ) (x : Branch) (d : ℕ)
    (lo : 1 ≤ d) (hi : d ≤ 54) :
    let y := R.σ^[d+1] x
    x ≠ y ∧ ∃ z, (R.σ z = y ∨ R.σ y = z) ∧ z ≠ x ∧ z ≠ y ∧
      ∃ P : Finset Branch, #P = 27 ∧ (∀ a ∈ P, R.σ a ∉ P) ∧
        (∀ a ∈ P, a ∉ ({x,y,z} : Finset Branch) ∧ R.σ a ∉ ({x,y,z} : Finset Branch)) := by
  let f := fun i : ℕ => R.σ^[i] x
  have hs (i) : f (i+1) = R.σ (f i) := Function.iterate_succ_apply' _ _ _
  have hn {i j : ℕ} (ha : i < 57) (hb : j < 57) (ne : i ≠ j) : f i ≠ f j :=
    fun he => ne (R.orbit_inj x i j ha hb he)
  have hp : 0 < partner d ∧ partner d < 57 ∧ partner d ≠ d+1 := by
    unfold partner
    split <;> omega
  have ht : R.σ (f (partner d)) = f (d+1) ∨ R.σ (f (d+1)) = f (partner d) := by
    unfold partner
    split
    · exact .inl (hs d).symm
    · exact .inr (hs (d+1)).symm
  let g := fun k => f (pairStart d k)
  let P := (range 27).image g
  refine ⟨hn (i := 0) (j := d+1) (by decide) (by omega) (by omega),
    f (partner d),ht,hn hp.2.1 (j := 0) (by decide) (by omega),
    hn hp.2.1 (j := d+1) (by omega) hp.2.2,P,?_,?_,?_⟩
  · unfold P
    rw [card_image_of_injOn,card_range]
    intro a ha b hb he
    have h1 := bounded (d := d) (mem_range.mp ha)
    have h2 := bounded (d := d) (mem_range.mp hb)
    have hh := R.orbit_inj x (pairStart d a) (pairStart d b) (by omega) (by omega) he
    unfold pairStart at hh
    split_ifs at hh <;> omega
  · intro a ha hb
    obtain ⟨i,hi',e⟩ := mem_image.mp ha
    obtain ⟨j,hj,e'⟩ := mem_image.mp hb
    have h1 := bounded (d := d) (mem_range.mp hi')
    have h2 := bounded (d := d) (mem_range.mp hj)
    have h3 : f (pairStart d j) = f (pairStart d i + 1) := by
      rw [hs]
      exact e'.trans (congrArg R.σ e.symm)
    have hh := R.orbit_inj x (pairStart d j) (pairStart d i + 1) (by omega) (by omega) h3
    unfold pairStart at hh
    split_ifs at hh <;> omega
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    have h1 := bounded (d := d) (mem_range.mp hk)
    have h2 := away (d := d) (k := k)
    have out (t : ℕ) (hlo : 1 ≤ t) (hhi : t < 57)
        (h₁ : t ≠ d+1) (h₂ : t ≠ partner d) :
        f t ∉ ({x,f (d+1),f (partner d)} : Finset Branch) := by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨hn hhi (j := 0) (by decide) (by omega),
        hn hhi (by omega) h₁,hn hhi hp.2.1 h₂⟩
    refine ⟨out (pairStart d k) h1.1 (by omega) h2.1 h2.2.2.1,?_⟩
    unfold g
    rw [← hs]
    exact out _ (by omega) h1.2 h2.2.1 h2.2.2.2

end MooreWindows.Short.Route
