import HamExp.Switch

/-! All switches together: a Hamilton cycle. -/
open Finset
namespace HamExp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- a connected graph in which every vertex has two neighbours is a cycle -/
theorem ham_of_two_regular [Nonempty V] {F G : SimpleGraph V} (hFG : F ≤ G) (hF : F.Preconnected)
    (h2 : ∀ v, (F.neighborSet v).ncard = 2) : G.IsHamiltonian := by
  classical
  intro _
  obtain ⟨v⟩ := ‹Nonempty V›
  have hc : F.IsCycles := fun w _ => h2 w
  obtain ⟨p, hp, hpv⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := F.connectedComponentMk v) (v := v) rfl
    (Set.nonempty_of_ncard_ne_zero (by rw [h2]; decide))
  have hall : ∀ w, w ∈ p.support := by
    intro w
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hpv]
    exact SimpleGraph.ConnectedComponent.sound (hF w v)
  have hH : p.IsHamiltonianCycle := by
    rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
    refine ⟨hp, fun a => ?_⟩
    refine List.count_eq_one_of_mem hp.support_nodup ?_
    have := hall a
    rw [← SimpleGraph.Walk.cons_tail_support, List.mem_cons] at this
    rcases this with rfl | h
    · exact SimpleGraph.Walk.end_mem_tail_support (by exact hp.not_nil)
    · exact h
  exact (show F.IsHamiltonian from fun _ => ⟨v, p, hH⟩).mono hFG ‹_›

/-- the chosen matching of a gadget -/
def MM (c : ℕ → V) (r : ℕ) (b : Bool) : SimpleGraph V := if b then M1 c r else M0 c r

/-- partner of index `a` -/
def pt (r : ℕ) (b : Bool) (a : ℕ) : ℕ :=
  if b then (if a = 0 then 2*r-1 else if a = 2*r-1 then 0 else if a % 2 = 1 then a+1 else a-1)
  else (if a % 2 = 0 then a+1 else a-1)

lemma MM_nbr {c : ℕ → V} {r : ℕ} (hr : 2 ≤ r) (hc : ∀ i < 2*r, ∀ j < 2*r, c i = c j → i = j)
    (b : Bool) {a : ℕ} (ha : a < 2*r) (y : V) :
    (MM c r b).Adj (c a) y ↔ y = c (pt r b a) := by
  have inj : ∀ {i j}, i < 2*r → j < 2*r → c i = c j → i = j := fun hi hj h => hc _ hi _ hj h
  cases b
  · simp only [MM, M0, SimpleGraph.fromRel_adj, pt, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨hne, ⟨j, hj, h1, rfl⟩ | ⟨j, hj, rfl, h1⟩⟩
      · have := inj ha (by omega) h1; subst this
        rw [ite_eq_left (by omega)]
      · have := inj ha (by omega) h1; subst this
        rw [ite_eq_right (by omega)]; rfl
    · rintro rfl
      split_ifs with h
      · refine ⟨fun h' => ?_, Or.inl ⟨a/2, by omega, by congr 1; omega, by congr 1; omega⟩⟩
        have := inj ha (by omega) h'; omega
      · refine ⟨fun h' => ?_, Or.inr ⟨a/2, by omega, by congr 1; omega, by congr 1; omega⟩⟩
        have := inj ha (by omega) h'; omega
  · simp only [MM, M1, SimpleGraph.fromRel_adj, pt, ite_true]
    constructor
    · rintro ⟨hne, (⟨j, hj, h1, rfl⟩ | ⟨h1, rfl⟩) | (⟨j, hj, rfl, h1⟩ | ⟨rfl, h1⟩)⟩
      · have := inj ha (by omega) h1; subst this
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · have := inj ha (by omega) h1; subst this
        rw [ite_eq_right (by omega), ite_eq_left rfl]
      · have := inj ha (by omega) h1; subst this
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      · have := inj ha (by omega) h1; subst this
        rw [ite_eq_left rfl]
    · rintro rfl
      split_ifs with h1 h2 h3
      · subst h1
        refine ⟨fun h' => ?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        have := inj ha (by omega) h'; omega
      · subst h2
        refine ⟨fun h' => ?_, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
        have := inj ha (by omega) h'; omega
      · refine ⟨fun h' => ?_, Or.inl (Or.inl ⟨a/2, by omega, by congr 1; omega, by congr 1; omega⟩)⟩
        have := inj ha (by omega) h'; omega
      · refine ⟨fun h' => ?_, Or.inr (Or.inl ⟨a/2-1, by omega, by congr 1; omega, by congr 1; omega⟩)⟩
        have := inj ha (by omega) h'; omega

lemma MM_mem {c : ℕ → V} {r : ℕ} (hr : 2 ≤ r) {b : Bool} {x y : V} (h : (MM c r b).Adj x y) :
    ∃ i < 2*r, x = c i := by
  cases b
  · simp only [MM, M0, SimpleGraph.fromRel_adj, Bool.false_eq_true, ite_false] at h
    rcases h.2 with ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    all_goals exact ⟨_, by omega, rfl⟩
  · simp only [MM, M1, SimpleGraph.fromRel_adj, ite_true] at h
    rcases h.2 with (⟨j, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨j, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    all_goals exact ⟨_, by omega, rfl⟩

lemma pt_lt {r : ℕ} (hr : 2 ≤ r) (b : Bool) {a : ℕ} (ha : a < 2*r) : pt r b a < 2*r := by
  unfold pt; split_ifs <;> omega

section
variable {g : ℕ} {E0 : SimpleGraph V} {c : Fin g → ℕ → V} {r : Fin g → ℕ}

/-- `E0` with a choice of matching on the gadgets in `s` -/
def HH (E0 : SimpleGraph V) (c : Fin g → ℕ → V) (r : Fin g → ℕ) (s : Finset (Fin g))
    (b : Fin g → Bool) : SimpleGraph V := E0 ⊔ ⨆ j ∈ s, MM (c j) (r j) (b j)

lemma HH_adj {s : Finset (Fin g)} {b : Fin g → Bool} {x y : V} :
    (HH E0 c r s b).Adj x y ↔ E0.Adj x y ∨ ∃ j ∈ s, (MM (c j) (r j) (b j)).Adj x y := by
  simp [HH]

variable (hr : ∀ i, 2 ≤ r i)
  (hinj : ∀ i j a b, a < 2 * r i → b < 2 * r j → c i a = c j b → i = j ∧ a = b)
  (hd1 : ∀ i, ∀ a < 2 * r i, (E0.neighborSet (c i a)).ncard = 1)
  (hd2 : ∀ v, (∀ i, ∀ a < 2 * r i, v ≠ c i a) → (E0.neighborSet v).ncard = 2)
  (hno : ∀ i, ∀ a < 2 * r i, ∀ b < 2 * r i, ¬ E0.Adj (c i a) (c i b))
include hr hinj hd1 hd2 hno

lemma HH_deg (s : Finset (Fin g)) (b : Fin g → Bool) (v : V) :
    ((HH E0 c r s b).neighborSet v).ncard
      = if ∃ i, i ∉ s ∧ ∃ a < 2 * r i, v = c i a then 1 else 2 := by
  have hc : ∀ i, ∀ x < 2 * r i, ∀ y < 2 * r i, c i x = c i y → x = y :=
    fun i x hx y hy h => (hinj i i x y hx hy h).2
  by_cases hv : ∃ i, ∃ a < 2 * r i, v = c i a
  · obtain ⟨i, a, ha, rfl⟩ := hv
    by_cases hi : i ∈ s
    · rw [ite_eq_right (by
        rintro ⟨j, hj, a', ha', h⟩
        exact hj ((hinj i j a a' ha ha' h).1 ▸ hi))]
      have : (HH E0 c r s b).neighborSet (c i a)
          = insert (c i (pt (r i) (b i) a)) (E0.neighborSet (c i a)) := by
        ext y
        rw [SimpleGraph.mem_neighborSet, HH_adj, Set.mem_insert_iff, SimpleGraph.mem_neighborSet, or_comm]
        refine or_congr ⟨?_, ?_⟩ Iff.rfl
        · rintro ⟨j, hj, h⟩
          obtain ⟨a', ha', h'⟩ := MM_mem (hr j) h
          obtain ⟨rfl, rfl⟩ := hinj i j a a' ha ha' h'
          exact (MM_nbr (hr i) (hc i) _ ha _).1 h
        · rintro rfl; exact ⟨i, hi, (MM_nbr (hr i) (hc i) _ ha _).2 rfl⟩
      rw [this, Set.ncard_insert_of_notMem (hno i a ha _ (pt_lt (hr i) _ ha)) (Set.toFinite _), hd1 i a ha]
    · rw [ite_eq_left ⟨i, hi, a, ha, rfl⟩, ← hd1 i a ha]
      congr 1
      ext y
      rw [SimpleGraph.mem_neighborSet, HH_adj, SimpleGraph.mem_neighborSet, or_iff_left]
      rintro ⟨j, hj, h⟩
      obtain ⟨a', ha', h'⟩ := MM_mem (hr j) h
      exact hi ((hinj i j a a' ha ha' h').1 ▸ hj)
  · rw [ite_eq_right (by rintro ⟨i, _, h⟩; exact hv ⟨i, h⟩), ← hd2 v (fun i a ha h => hv ⟨i, a, ha, h⟩)]
    congr 1
    ext y
    rw [SimpleGraph.mem_neighborSet, HH_adj, SimpleGraph.mem_neighborSet, or_iff_left]
    rintro ⟨j, hj, h⟩
    obtain ⟨a', ha', h'⟩ := MM_mem (hr j) h
    exact hv ⟨j, a', ha', h'⟩

variable (hch : ∀ i x y, chord (r i) x y → E0.Reachable (c i x) (c i y))
include hch

lemma exists_choice (k : ℕ) (hk : k ≤ g) : ∃ b : Fin g → Bool, ∀ i : Fin g, i.1 < k →
    ∀ x < 2 * r i, ∀ y < 2 * r i, (HH E0 c r univ b).Reachable (c i x) (c i y) := by
  classical
  induction k with
  | zero => exact ⟨fun _ => false, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih (by omega)
    let i : Fin g := ⟨k, hk⟩
    have hc : ∀ x < 2 * r i, ∀ y < 2 * r i, c i x = c i y → x = y :=
      fun x hx y hy h => (hinj i i x y hx hy h).2
    set H := HH E0 c r (univ.erase i) b with hH
    have hle : E0 ≤ H := le_sup_left
    have split : ∀ b' : Fin g → Bool, (∀ j ≠ i, b' j = b j) →
        HH E0 c r univ b' = H ⊔ MM (c i) (r i) (b' i) := by
      intro b' hb'
      ext x y
      rw [SimpleGraph.sup_adj, HH_adj, hH, HH_adj]
      constructor
      · rintro (h | ⟨j, _, h⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hj : j = i
          · subst hj; exact Or.inr h
          · rw [hb' j hj] at h; exact Or.inl (Or.inr ⟨j, mem_erase.2 ⟨hj, mem_univ _⟩, h⟩)
      · rintro ((h | ⟨j, hj, h⟩) | h)
        · exact Or.inl h
        · rw [← hb' j (mem_erase.1 hj).1] at h; exact Or.inr ⟨j, mem_univ _, h⟩
        · exact Or.inr ⟨i, mem_univ _, h⟩
    obtain ⟨b', h1, h2⟩ := switch (hr i) hc (fun x y h => (hch i x y h).mono hle) (by
      intro v
      have h1 := HH_deg hr hinj hd1 hd2 hno (univ.erase i) b v
      rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.neighborFinset_def,
        SimpleGraph.card_neighborFinset_eq_degree] at h1
      rw [h1]
      have h2 : (∃ j, j ∉ univ.erase i ∧ ∃ a < 2 * r j, v = c j a) ↔ ∃ a < 2 * r i, v = c i a := by
        constructor
        · rintro ⟨j, hj, h⟩
          have : j = i := by simpa using hj
          subst this; exact h
        · intro h; exact ⟨i, by simp, h⟩
      simp only [h2]
      split_ifs with h3
      · simp [h3]
      · simp only [h3, iff_false]; decide)
    refine ⟨Function.update b i b', ?_⟩
    have e1 : HH E0 c r univ (Function.update b i b') = H ⊔ MM (c i) (r i) b' := by
      rw [split _ (fun j hj => Function.update_of_ne hj _ _), Function.update_self]
    have keep : ∀ u v, (HH E0 c r univ b).Reachable u v →
        (HH E0 c r univ (Function.update b i b')).Reachable u v := by
      intro u v h
      rw [split b (fun _ _ => rfl)] at h
      rw [e1]
      by_cases hbb : b i = b'
      · rwa [hbb] at h
      · refine h2 u v ?_
        have : b i = !b' := by revert hbb; cases b i <;> cases b' <;> simp
        rw [this] at h
        revert h; cases b' <;> simp [MM]
    intro j hj x hx y hy
    by_cases hji : j.1 = k
    · have : j = i := Fin.ext hji
      subst this; rw [e1]; exact h1 x hx y hy
    · exact keep _ _ (hb j (by omega) x hx y hy)

/-- **The router.** -/
theorem router {G : SimpleGraph V} (hE : E0 ≤ G) (hg : 0 < g)
    (hG : ∀ i, ∀ a < 2 * r i, ∀ b < 2 * r i, (b = a + 1 ∨ (a = 2 * r i - 1 ∧ b = 0)) → G.Adj (c i a) (c i b))
    (hlink : ∀ i j : Fin g, j.1 = i.1 + 1 → ∃ a < 2 * r i, ∃ b < 2 * r j, E0.Reachable (c i a) (c j b))
    (hreach : ∀ v, ∃ i, ∃ a < 2 * r i, E0.Reachable v (c i a)) : G.IsHamiltonian := by
  classical
  obtain ⟨b, hb⟩ := exists_choice hr hinj hd1 hd2 hno hch g le_rfl
  have hle : E0 ≤ HH E0 c r univ b := le_sup_left
  have : Nonempty V := ⟨c ⟨0, hg⟩ 0⟩
  refine ham_of_two_regular (F := HH E0 c r univ b) ?_ ?_ ?_
  · refine sup_le hE (iSup₂_le fun j _ => ?_)
    intro x y h
    obtain ⟨a, ha, rfl⟩ := MM_mem (hr j) h
    have hc : ∀ x < 2 * r j, ∀ y < 2 * r j, c j x = c j y → x = y :=
      fun x hx y hy h => (hinj j j x y hx hy h).2
    rw [MM_nbr (hr j) hc _ ha] at h
    subst h
    have hp := pt_lt (hr j) (b j) ha
    have h2 := hr j
    have : (pt (r j) (b j) a = a + 1 ∨ (a = 2 * r j - 1 ∧ pt (r j) (b j) a = 0)) ∨
        (a = pt (r j) (b j) a + 1 ∨ (pt (r j) (b j) a = 2 * r j - 1 ∧ a = 0)) := by
      unfold pt; split_ifs <;> omega
    rcases this with h | h
    · exact hG j a ha _ hp h
    · exact (hG j _ hp a ha h).symm
  · have h0 : ∀ n (hn : n < g), ∀ x < 2 * r ⟨n, hn⟩,
        (HH E0 c r univ b).Reachable (c ⟨0, hg⟩ 0) (c ⟨n, hn⟩ x) := by
      intro n
      induction n with
      | zero => intro hn x hx; exact hb _ hn 0 (by have := hr ⟨0, hg⟩; omega) x hx
      | succ n ih =>
        intro hn x hx
        obtain ⟨a, ha, a', ha', h⟩ := hlink ⟨n, by omega⟩ ⟨n+1, hn⟩ rfl
        exact ((ih (by omega) a ha).trans (h.mono hle)).trans (hb _ hn a' ha' x hx)
    intro u v
    obtain ⟨i, a, ha, h1⟩ := hreach u
    obtain ⟨j, a', ha', h2⟩ := hreach v
    exact ((h1.mono hle).trans (h0 i.1 i.2 a ha).symm).trans ((h0 j.1 j.2 a' ha').trans (h2.mono hle).symm)
  · intro v
    rw [HH_deg hr hinj hd1 hd2 hno, ite_eq_right (by rintro ⟨i, hi, _⟩; exact hi (mem_univ _))]
end

end HamExp
