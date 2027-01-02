import HamiltonSRG.OneMerge

/-! # The order in which the cycles are joined -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- If at least `2T` things are coloured twice with `T` colours, no two having both colours equal,
then four of them are linked in a row. -/
theorem four {α : Type*} [DecidableEq α] (S : Finset α) (T : ℕ) (f g : α → ℕ) (T1 : 1 ≤ T)
    (hf : ∀ x ∈ S, f x < T) (hg : ∀ x ∈ S, g x < T)
    (hS : 2 * T ≤ #S) : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a ≠ b ∧ b ≠ c ∧ c ≠ d ∧
      f a = f b ∧ g b = g c ∧ f c = f d := by
  classical
  let P := S.filter fun x => ∃ y ∈ S, y ≠ x ∧ f y = f x
  let Q := S.filter fun x => ¬ ∃ y ∈ S, y ≠ x ∧ f y = f x
  have pq : #P + #Q = #S := card_filter_add_card_filter_not _
  have inj : Set.InjOn f Q := by
    intro x hx y hy e
    by_contra ne
    exact (mem_filter.1 hx).2 ⟨y, (mem_filter.1 hy).1, Ne.symm ne, e.symm⟩
  have hQ : #Q ≤ T := by
    rw [← card_image_of_injOn inj]
    calc _ ≤ #(range T) := card_le_card (by
          intro z hz; obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
          exact mem_range.2 (hf x (mem_filter.1 hx).1))
      _ = T := card_range T
  have hP : T < #P := by
    by_contra hc
    have hQT : #Q = T := by omega
    have im : Q.image f = range T := eq_of_subset_of_card_le (by
      intro z hz; obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact mem_range.2 (hf x (mem_filter.1 hx).1)) (by
        rw [card_image_of_injOn inj, hQT, card_range])
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #P)
    obtain ⟨hxS, y, hy, ne, e⟩ := mem_filter.1 hx
    have : f x ∈ Q.image f := by rw [im]; exact mem_range.2 (hf x hxS)
    obtain ⟨z, hz, ez⟩ := mem_image.1 this
    obtain ⟨hzS, hz⟩ := mem_filter.1 hz
    by_cases h : x = z
    · subst h; exact hz ⟨y, hy, ne, e⟩
    · exact hz ⟨x, hxS, h, ez.symm⟩
  obtain ⟨b, hb, c, hc, bc, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := P) (t := range T)
    (f := g) (by rwa [card_range]) (fun x hx => by
      simpa using hg x (mem_filter.1 hx).1)
  obtain ⟨hb, a, ha, ab, e1⟩ := mem_filter.1 hb
  obtain ⟨hc, d, hd, dc, e2⟩ := mem_filter.1 hc
  exact ⟨a, ha, b, hb, c, hc, d, hd, ab, bc, dc.symm, e1, e, e2.symm⟩

namespace Fan
variable {T k : ℕ} (F : Fan G T k)

/-- The vertices on the cycles once `s` matchings are done. -/
def Used (s : ℕ) (x : V) : Prop := x = F.r ∨ (∃ j ≤ s, x = F.a j) ∨ ∃ j < k, x ∈ F.L j

variable {F} {s : ℕ} {U U' : V → Prop} {Ls : List (List V)}

theorem not_used {t : ℕ} (st : s < t) (hk : t < k) : ¬ F.Used s (F.a t) := by
  rintro (h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩)
  · exact (F.ra t hk).ne h.symm
  · have := F.a_inj _ hk _ (by omega) h; omega
  · exact F.aL _ hk _ hj h

theorem used_succ (x : V) : F.Used (s + 1) x ↔ F.Used s x ∨ x ∈ [F.a (s + 1)] := by
  simp only [Used, List.mem_singleton]
  constructor
  · rintro (h | ⟨j, hj, h⟩ | h)
    · tauto
    · rcases Nat.lt_or_ge j (s + 1) with a | a
      · exact Or.inl (Or.inr (Or.inl ⟨j, by omega, h⟩))
      · obtain rfl : j = s + 1 := by omega
        exact Or.inr h
    · exact Or.inl (Or.inr (Or.inr h))
  · rintro ((h | ⟨j, hj, h⟩ | h) | h)
    · tauto
    · exact Or.inr (Or.inl ⟨j, by omega, h⟩)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨s + 1, le_rfl, h⟩)

theorem State.congr (h : F.State s U Ls) (e : ∀ x, U' x ↔ U x) : F.State s U' Ls :=
  { h with mem := fun x => (h.mem x).trans (e x).symm }

theorem State.nodup (h : F.State s U Ls) : Ls.Nodup := by
  have := (List.nodup_flatten.1 h.nd).2
  refine this.imp_of_mem ?_
  intro a b ha hb d e
  subst e
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (h.ring a ha).1
  exact d hx hx

theorem State.same (h : F.State s U Ls) {a b : List V} (ha : a ∈ Ls) (hb : b ∈ Ls) {x : V}
    (xa : x ∈ a) (xb : x ∈ b) : a = b := by
  by_contra ne
  have : Std.Symm (List.Disjoint (α := V)) := ⟨fun _ _ h => h.symm⟩
  exact List.Pairwise.forall (List.nodup_flatten.1 h.nd).2 ha hb ne xa xb

theorem State.edge (h : F.State s U Ls) {j : ℕ} (sj : s ≤ j) (hk : j + 1 < k) :
    ∀ l ∈ Ls, ∃ x ∈ F.L j, Nx l x (F.m j x) := by
  intro l hl
  obtain ⟨x, hx, xl⟩ := h.ex j sj hk l hl
  obtain ⟨l', hl', n⟩ := h.ln j sj hk x hx
  obtain rfl := h.same hl hl' xl n.mem
  exact ⟨x, hx, n⟩

/-- Are `m` more matchings enough for `c` cycles? -/
def Fits (T m c : ℕ) : Prop := (c ≤ T ∧ 2 * c ≤ m + 2) ∨ (T < c ∧ c < 2 * T ∧ c + T ≤ m + 2) ∨
  (2 * T ≤ c ∧ 7 * T + c ≤ 3 * m + 6)

theorem run (T1 : 1 ≤ T) : ∀ m s Ls, s + 1 + m = k → F.State s (F.Used s) Ls → Ls ≠ [] →
    Fits T m Ls.length → ∃ l, F.State (k - 1) (F.Used (k - 1)) [l] := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro s Ls hs h ne fit
  have pos := List.length_pos_iff.2 ne
  have nd := h.nodup
  rcases Nat.lt_or_ge 1 Ls.length with c2 | c1
  swap
  · -- one cycle
    obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 (by omega : Ls.length = 1)
    rcases m with _ | m
    · obtain rfl : s = k - 1 := by omega
      exact ⟨l, h⟩
    · obtain ⟨l', h'⟩ := h.insert1 (by omega) (F.not_used (by omega) (by omega))
      refine ih m (by omega) (s + 1) [l'] (by omega) (h'.congr used_succ) (by simp) ?_
      simp only [Fits, List.length_cons, List.length_nil] at fit ⊢
      omega
  have cS : #Ls.toFinset = Ls.length := List.toFinset_card_of_nodup nd
  by_cases hT : Ls.length ≤ T
  · -- few cycles: join any two
    have m2 : 2 ≤ m := by simp only [Fits] at fit; omega
    rcases Ls with _ | ⟨o₁, _ | ⟨o₂, rest⟩⟩
    · simp at c2
    · simp at c2
    obtain ⟨x, hx, nx⟩ := h.edge (j := s + 1) (by omega) (by omega) o₁ (by simp)
    obtain ⟨y, hy, ny⟩ := h.edge (j := s + 1) (by omega) (by omega) o₂ (by simp)
    obtain ⟨l, h'⟩ := h.join2' (by omega) hx hy nx ny (F.not_used (by omega) (by omega))
      (F.not_used (by omega) (by omega))
    refine ih (m - 2) (by omega) (s + 2) _ (by omega) (h'.congr fun x => ?_) (by simp) ?_
    · rw [used_succ, used_succ]; simp [or_assoc]
    · simp only [Fits, List.length_cons] at fit hT ⊢
      omega
  have sk : s + 1 < k := by simp only [Fits] at fit; omega
  have : Nonempty V := ⟨F.r⟩
  choose! e he ne' using h.edge le_rfl sk
  have einj : ∀ a ∈ Ls, ∀ b ∈ Ls, e a = e b → a = b := by
    intro a ha b hb ab
    exact h.same ha hb (ne' a ha).mem (ab ▸ (ne' b hb).mem)
  by_cases h2T : Ls.length < 2 * T
  · -- two of them meet one clique
    obtain ⟨a, ha, b, hb, ab, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := Ls.toFinset)
      (t := range T) (f := fun l => F.cl s (e l)) (by rw [card_range]; omega)
      (fun l hl => by simpa using F.clT s (by omega) _ (he l (List.mem_toFinset.1 hl)))
    rw [List.mem_toFinset] at ha hb
    have p1 := List.perm_cons_erase ha
    have hb' : b ∈ Ls.erase a := (List.mem_erase_of_ne ab.symm).2 hb
    have p := p1.trans ((List.perm_cons_erase hb').cons a)
    obtain ⟨l, h'⟩ := (h.perm p).join2 sk (he a ha) (he b hb) (fun e => ab (einj a ha b hb e)) eq
      (ne' a ha) (ne' b hb) (F.not_used (by omega) (by omega))
    refine ih (m - 1) (by omega) (s + 1) _ (by omega) (h'.congr used_succ) (by simp) ?_
    have := p.length_eq
    simp only [Fits, List.length_cons] at fit this ⊢
    omega
  · obtain ⟨c, hc, a, ha, b, hb, d, hd, ca, ab, bd, e1, e2, e3⟩ := four Ls.toFinset T
      (fun l => F.cl s (e l)) (fun l => F.cl (s + 1) (F.m s (e l))) T1
      (fun l hl => F.clT s (by omega) _ (he l (List.mem_toFinset.1 hl)))
      (fun l hl => F.clT _ sk _ (F.mL s sk _ (he l (List.mem_toFinset.1 hl)))) (by omega)
    rw [List.mem_toFinset] at ha hb hc hd
    have sim : F.cl s (e a) ≠ F.cl s (e b) := fun q =>
      F.simple s sk _ (he a ha) _ (he b hb) (fun e => ab (einj a ha b hb e)) q e2
    have cb : c ≠ b := by rintro rfl; exact sim e1.symm
    have cd : c ≠ d := by rintro rfl; exact sim (e1.symm.trans e3.symm)
    have ad : a ≠ d := by rintro rfl; exact sim e3.symm
    have p1 := List.perm_cons_erase hc
    have ha' : a ∈ Ls.erase c := (List.mem_erase_of_ne ca.symm).2 ha
    have hb' : b ∈ (Ls.erase c).erase a :=
      (List.mem_erase_of_ne ab.symm).2 ((List.mem_erase_of_ne cb.symm).2 hb)
    have hd' : d ∈ ((Ls.erase c).erase a).erase b := (List.mem_erase_of_ne bd.symm).2
      ((List.mem_erase_of_ne ad.symm).2 ((List.mem_erase_of_ne cd.symm).2 hd))
    have p := p1.trans (((List.perm_cons_erase ha').trans (((List.perm_cons_erase hb').trans
      ((List.perm_cons_erase hd').cons b)).cons a)).cons c)
    obtain ⟨l, h'⟩ := (h.perm p).join4 sk (he a ha) (he b hb) (he c hc) (he d hd)
      (fun e => ca (einj c hc a ha e)) (fun q => by
        have n1 := (ne' a ha).symm.mem
        have n2 := (ne' b hb).symm.mem
        exact ab (h.same ha hb n1 (q ▸ n2)))
      (fun e => bd (einj b hb d hd e)) e1 e2 e3
      (ne' a ha) (ne' b hb) (ne' c hc) (ne' d hd) (F.not_used (by omega) (by omega))
    refine ih (m - 1) (by simp only [Fits] at fit; omega) (s + 1) _
      (by simp only [Fits] at fit; omega) (h'.congr used_succ) (by simp) ?_
    have := p.length_eq
    simp only [Fits, List.length_cons] at fit this ⊢
    omega

/-- A fan whose leaves are covered by few enough cycles has a Hamilton cycle. -/
theorem State.isHamiltonian [Fintype V] (h : F.State 0 (fun x => ∃ j < k, x ∈ F.L j) Ls)
    (hk : 2 ≤ k) (T1 : 1 ≤ T) (h3 : 3 ≤ Fintype.card V) (fit : Fits T (k - 2) Ls.length) :
    G.IsHamiltonian := by
  obtain ⟨z, hz, -⟩ := F.big 0 (by omega)
  have zm := (h.mem z).2 ⟨0, by omega, hz⟩
  rcases Ls with _ | ⟨o, rest⟩
  · simp at zm
  obtain ⟨x, hx, n⟩ := h.edge (j := 0) le_rfl (by omega) o (by simp)
  obtain ⟨l, h'⟩ := h.root (by omega) hx n (fun ⟨j, hj, h⟩ => F.aL 0 (by omega) j hj h)
    (fun ⟨j, hj, h⟩ => F.aL 1 (by omega) j hj h) (fun ⟨j, hj, h⟩ => F.rL j hj h)
  obtain ⟨l, h⟩ := run (F := F) T1 (k - 2) 1 _ (by omega) (h'.congr fun x => by
    constructor
    · rintro (h | ⟨j, hj, h⟩ | h)
      · simp [h]
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · simp [h]
        · simp [h]
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr (Or.inr h)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h
        · exact Or.inr (Or.inl ⟨0, by omega, h⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨1, le_rfl, h⟩)) (by simp) (by simpa using fit)
  refine (h.ring l (by simp)).isHamiltonian (by simpa using h.nd) (fun x => ?_) h3
  have := (h.mem x).2 (by
    rcases F.all x with h | ⟨j, hj, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j, by omega, h⟩)
    · exact Or.inr (Or.inr h))
  simpa using this

/-- Every cycle meets the first branch. -/
theorem State.length_le (h : F.State 0 U Ls) (hk : 2 ≤ k) : Ls.length ≤ #(F.L 0) := by
  have : Nonempty V := ⟨F.r⟩
  choose! e he ne' using h.edge (j := 0) le_rfl (by omega)
  rw [← List.toFinset_card_of_nodup h.nodup]
  refine card_le_card_of_injOn e (fun l hl => he l (List.mem_toFinset.1 hl)) ?_
  intro a ha b hb ab
  have ha := List.mem_toFinset.1 ha
  have hb := List.mem_toFinset.1 hb
  exact h.same ha hb (ne' a ha).mem (ab ▸ (ne' b hb).mem)

end Fan
end HamSRG
