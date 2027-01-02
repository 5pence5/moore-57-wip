import MooreWindows.ShortFibres
import MooreWindows.ShortSystem
import MooreWindows.Walk
import MooreWindows.LengthsPlan

/-! # From an order with few one-lap returns to a cyclic branch order -/
namespace MooreWindows.Short
open Finset Laps
noncomputable section
abbrev Branch := Fin 57
abbrev Label := Leaf Branch

def Runs (f : Branch → Branch) (last : Branch) : Branch → List Branch → Prop
  | i, [] => f i = last
  | i, j::l => f i = j ∧ Runs f last j l

namespace Runs
variable {f g : Branch → Branch} {b i : Branch} {l : List Branch}

theorem congr (h : Runs f b i l) (he : ∀ x ∈ i::l, f x = g x) : Runs g b i l := by
  induction l generalizing i with
  | nil => rw [Runs,← he _ (by simp)]; exact h
  | cons j l ih =>
    rw [Runs] at h ⊢
    exact ⟨(he _ (by simp)).symm.trans h.1,ih h.2 (fun x hx => he _ (List.mem_cons_of_mem _ hx))⟩

theorem exists_map (b : Branch) (h : (i::l).Nodup) : ∃ f, Runs f b i l := by
  induction l generalizing i with
  | nil => exact ⟨fun _ => b,rfl⟩
  | cons j l ih =>
    obtain ⟨ho,hl⟩ := List.nodup_cons.mp h
    obtain ⟨f,hf⟩ := ih hl
    refine ⟨fun t => if t = i then j else f t,?_⟩
    rw [Runs]
    refine ⟨by simp,?_⟩
    apply hf.congr
    intro x hx
    have hne : x ≠ i := fun eq => ho (eq ▸ hx)
    simp [hne]

theorem maps (h : Runs f b i l) {x} (hx : x ∈ i::l) : f x ∈ b::l := by
  induction l generalizing i with
  | nil => rw [List.mem_singleton.mp hx]; exact List.mem_singleton.mpr h
  | cons j l ih =>
    rw [Runs] at h
    rcases List.mem_cons.mp hx with rfl|hm
    · simp [h.1]
    rcases List.mem_cons.mp (ih h.2 hm) with he|ho
    · simp [he]
    · simp [ho]

theorem along (h : Runs f b i l) (P : Branch → Prop)
    (hs : ∀ x ∈ i::l, P x → P (f x)) :
    (P i → ∀ x ∈ i::l, P x) ∧ ((∃ x ∈ i::l, P x) → P b) := by
  induction l generalizing i with
  | nil =>
    have hi := hs i (by simp)
    rw [show f i = b from h] at hi
    simpa using hi
  | cons j l ih =>
    rw [Runs] at h
    obtain ⟨ha,hb⟩ := ih h.2 (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    have hij := hs i (by simp)
    rw [h.1] at hij
    constructor
    · intro pi x hx
      rcases List.mem_cons.mp hx with rfl|hm
      · exact pi
      exact ha (hij pi) x hm
    · rintro ⟨x,hx,px⟩
      apply hb
      rcases List.mem_cons.mp hx with rfl|hm
      · exact ⟨j,by simp,hij px⟩
      exact ⟨x,hm,px⟩

end Runs

variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}

structure Route (G : Moore V) (r : V) (S : Finset Branch) where
  i : Branch
  l : List Branch
  order : (i::l).Nodup
  full : (i::l).toFinset = S
  size : 54 ≤ #S
  σ : Branch → Branch
  run : Runs σ i i l
  few : singles (G.fibres r) i l ≤ 3

namespace Route
variable {S : Finset Branch} (R : Route G r S)

theorem exists_route (G : Moore V) (r : V) (h : 54 ≤ #S) : Nonempty (Route G r S) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #S by omega)
  obtain ⟨l,hl,hfew⟩ := Laps.few (G.fibres r) (R := S.erase i)
    (by rw [card_erase_of_mem hi]; omega) (notMem_erase _ _)
  obtain ⟨hn,he⟩ := mem_orders.mp hl
  have hd : (i::l).Nodup := List.nodup_cons.mpr
    ⟨by rw [← List.mem_toFinset,he]; simp,hn⟩
  obtain ⟨f,hf⟩ := Runs.exists_map i hd
  exact ⟨⟨i,l,hd,by rw [List.toFinset_cons,he,insert_erase hi],h,f,hf,hfew⟩⟩

theorem mem {x : Branch} : x ∈ R.i::R.l ↔ x ∈ S := by rw [← List.mem_toFinset,R.full]

theorem start : R.i ∈ S := R.mem.mp (by simp)

theorem next {x : Branch} (hx : x ∈ S) : R.σ x ∈ S := R.mem.mp (R.run.maps (R.mem.mpr hx))

theorem orbit (P : Branch → Prop) (hp : ∃ x ∈ S, P x) (hs : ∀ x ∈ S, P x → P (R.σ x)) :
    ∀ x ∈ S, P x := by
  obtain ⟨a,ha,pa⟩ := hp
  have h := R.run.along P (fun x hx => hs _ (R.mem.mp hx))
  exact fun x hx => h.1 (h.2 ⟨a,R.mem.mpr ha,pa⟩) x (R.mem.mpr hx)

theorem inj : Set.InjOn R.σ ↑S := by
  have he : S.image R.σ = S := by
    apply Subset.antisymm (image_subset_iff.mpr (fun _ h => R.next h))
    exact R.orbit (fun x => x ∈ S.image R.σ) ⟨_, R.next R.start, mem_image_of_mem _ R.start⟩
      (fun _ hx _ => mem_image_of_mem _ hx)
  exact card_image_iff.mp (congrArg card he)

theorem apart {x : Branch} (hx : x ∈ S) : x ≠ R.σ (R.σ x) := by
  intro h
  have sub : S ⊆ {x,R.σ x} := by
    refine R.orbit (fun y => y ∈ ({x,R.σ x} : Finset Branch)) ⟨x,hx,by simp⟩ ?_
    intro y _ hy
    rcases mem_insert.mp hy with rfl|hy
    · simp
    rw [mem_singleton.mp hy,← h]; simp
  have hle := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton] at hle
  have := R.size
  omega

theorem diff {x : Branch} (hx : x ∈ S) : x ≠ R.σ x :=
  fun h => R.apart hx (h.trans (congrArg R.σ h))

end Route
end
end MooreWindows.Short
