import PetersenParity.Forced.Reduce
/-! # From the search to patterns

`core`: a pattern whose smaller parts all occur, and in which every set of points has a member with at most two neighbours in
the set, occurs itself unless it is one of the complete states that the search lists. -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Forced
open PetersenParity Finset

/-- Is `(m, A)` in the list? -/
def mem (m A : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  List.rec false (fun p _ ih => cd (Nat.beq p.2 A) (Nat.beq p.1 m) ih) L
/-- The points `v` and `w` are within distance three for all `w < m`, and `v` has two neighbours. -/
def center (m A v : ℕ) : Bool := force (rw' A v) fun r => cd (Nat.beq (cnt 16 r) 2)
  (force (sp A r) fun q => force (sp A q) fun p => Nat.beq (Nat.lor (bit v) (Nat.lor r (Nat.lor q p))) (Nat.sub (bit m) 1)) false
/-- The test for complete states: the first rule applies, or the state is in the list `L`. -/
def done (L : List (ℕ × ℕ)) (m A : ℕ) : Bool :=
  cd (Nat.ble 10 m) (cd (anyB (center m A) 16 (Nat.sub (bit m) 1)) true (mem m A L)) false

theorem mem_spec {m A : ℕ} {L : List (ℕ × ℕ)} (h : mem m A L = true) : (m, A) ∈ L := by
  induction L with
  | nil => exact Bool.noConfusion h
  | cons p L ih =>
    have e : mem m A (p :: L) = cd (Nat.beq p.2 A) (Nat.beq p.1 m) (mem m A L) := rfl
    rw [e] at h
    rcases cond_split h with ⟨h1, h2⟩ | ⟨-, h⟩
    · have a := Nat.eq_of_beq_eq_true h1
      have b := Nat.eq_of_beq_eq_true h2
      rw [← a, ← b]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- The search with a last stretch of `f'` steps, done only for the states with remainder `i`. -/
def piece (T : Par) (f' K i : ℕ) : Par := { T with
  tab := fun m P A S => cd (Nat.beq (Nat.mod (Nat.mod A 1000003) K) i) (go T f' m P A S) true }

theorem subs_all {ι : Type*} {A u : ℕ} {k : ι → ℕ → Bool} {k' : ℕ → Bool} (h : ∀ B, (∀ i, k i B = true) → k' B = true) (n : ℕ) :
    ∀ B C, (∀ i, subs A u (k i) n B C = true) → subs A u k' n B C = true := by
  induction n with
  | zero => intro B _ h1; exact h B h1
  | succ n ih =>
    intro B C h1
    have e : ∀ k, subs A u k (n + 1) B C = cd (tb C n) (cd (subs A u k n B C) (force (force (rw' A n) (subs2 A C)) fun C' =>
      force (addE B u n) fun B' => subs A u k n B' C') false) (subs A u k n B C) := fun _ => rfl
    simp only [e, force_eq] at h1 ⊢
    cases hc : tb C n
    · simp only [hc, cd_false] at h1 ⊢; exact ih _ _ h1
    · simp only [hc, cd_true] at h1 ⊢
      rw [ih _ _ fun i => (cond_and (h1 i)).1]
      exact ih _ _ fun i => (cond_and (h1 i)).2

theorem cond_all {ι : Type*} {p : Bool} {a b : ι → Bool} {a' b' : Bool} (ha : (∀ i, a i = true) → a' = true)
    (hb : (∀ i, b i = true) → b' = true) (h : ∀ i, cd p (a i) (b i) = true) : cd p a' b' = true := by
  cases p
  · exact hb h
  · exact ha h

/-- Searches that differ only in the last test can be joined. -/
theorem go_all {ι : Type*} [Nonempty ι] (T : Par) (t : ι → ℕ → ℕ → ℕ → ℕ → Bool) (t' : ℕ → ℕ → ℕ → ℕ → Bool)
    (h : ∀ m P A S, (∀ i, t i m P A S = true) → t' m P A S = true) (f : ℕ) :
    ∀ m P A S, (∀ i, go { T with tab := t i } f m P A S = true) → go { T with tab := t' } f m P A S = true := by
  induction f with
  | zero => exact h
  | succ f ih =>
    intro m P A S h1
    have i0 := Classical.arbitrary ι
    have e : ∀ t, go { T with tab := t } (f + 1) m P A S = cd (Nat.beq (Nat.succ P) (bit m)) (T.leaf m A)
      (force (cd T.b (sumN (low T.d P A S) m) 0) (go0 { T with tab := t } (go { T with tab := t } f) m P A S)) := fun _ => rfl
    simp only [e, force_eq, go0, go1] at h1 ⊢
    refine cond_all (fun h => h i0) (fun h1 => ?_) h1
    refine cond_all (fun h => h i0) (fun h1 => ?_) h1
    refine cond_all (fun h1 => ?_) (fun h => h i0) h1
    refine cond_all (fun h => h i0) (fun h1 => ?_) h1
    refine subs_all (fun B h1 => ?_) _ _ _ h1
    simp only [go2, force_eq] at h1 ⊢
    refine allN_iff.2 fun j hj => ?_
    have h1 := fun i => allN_iff.1 (h1 i) j hj
    simp only [go3, go4, go5, force_eq] at h1 ⊢
    refine cond_all (fun h => h i0) (fun h1 => ?_) h1
    refine cond_all (fun h => h i0) (fun h1 => ?_) h1
    refine cond_all (fun h => h i0) (fun h1 => ?_) h1
    exact ih _ _ _ _ h1

/-- The pieces together make the whole search. -/
theorem go_pieces (T : Par) (f f' K : ℕ) (hK : 0 < K) {m P A S : ℕ} (h : ∀ i < K, go (piece T f' K i) f m P A S = true) :
    go { T with tab := go T f' } f m P A S = true := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  refine go_all (ι := Fin K) T _ _ (fun m P A S h => ?_) f m P A S fun i => h i i.2
  have h1 := h ⟨A % 1000003 % K, Nat.mod_lt _ hK⟩
  have h2 : Nat.beq (Nat.mod (Nat.mod A 1000003) K) (A % 1000003 % K) = true := Nat.beq_refl _
  rw [h2] at h1; exact h1

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Every nonempty set of points has a member with at most two neighbours in the set. -/
def TwoDeg {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ S : Finset W, S.Nonempty → ∃ v ∈ S, ∀ N ⊆ S, (∀ w ∈ N, H.Adj v w) → N.card ≤ 2

/-- Closed under passing to neighbours. -/
def Closed (H : SimpleGraph W) (C : Finset W) : Prop := ∀ a ∈ C, ∀ b, H.Adj a b → b ∈ C

variable {o : W} {φ : ℕ → W} {m P A S : ℕ}

theorem Part.closed (h : Part H o φ m P A S) (hP : ∀ i < m, tb P i = true) : Closed H ((range m).image φ) := by
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
  obtain ⟨j, hj, -, rfl⟩ := h.full i (by simpa using hi) (hP i (by simpa using hi)) b hb
  exact mem_image_of_mem _ (by simpa using hj)

theorem Part.adj_iff (h : Part H o φ m P A S) (hP : ∀ i < m, tb P i = true) (i j : Fin m) :
    H.Adj (φ i) (φ j) ↔ (pat m A).Adj i j := by
  have le := h.le
  constructor
  · intro e
    refine ⟨fun q => H.irrefl (q ▸ e), Or.inl ?_⟩
    obtain ⟨j', hj', a, q⟩ := h.full i i.2 (hP i i.2) _ e
    rw [h.inj j' hj' j j.2 q] at a; exact a
  · rintro ⟨-, e | e⟩
    · exact (h.adj _ _ (by omega) e).2.2
    · exact (h.adj _ _ (by omega) e).2.2.symm

/-- A complete state occurs. -/
theorem Part.occ (h : Part H o φ m P A S) (hP : ∀ i < m, tb P i = true) : Occ H (pat m A) :=
  ⟨⟨⟨fun i => φ i, fun i j e => Fin.ext (h.inj i i.2 j j.2 e)⟩, fun {i j} => h.adj_iff hP i j⟩⟩

/-- A complete state is a drawing of its component. -/
theorem Part.iso (h : Part H o φ m P A S) (hP : ∀ i < m, tb P i = true) (hu : (range m).image φ = univ) :
    Nonempty (pat m A ≃g H) := by
  have inj : Function.Injective fun i : Fin m => φ i := fun i j e => Fin.ext (h.inj i i.2 j j.2 e)
  have sur : Function.Surjective fun i : Fin m => φ i := fun w => by
    have : w ∈ (range m).image φ := by rw [hu]; exact mem_univ _
    obtain ⟨i, hi, rfl⟩ := mem_image.1 this
    exact ⟨⟨i, by simpa using hi⟩, rfl⟩
  exact ⟨⟨Equiv.ofBijective _ ⟨inj, sur⟩, fun {i j} => h.adj_iff hP i j⟩⟩

/-- The first rule at a complete state. -/
theorem Part.center (hG : Moore G k) (g : Girth5 H) (h : Part H o φ m P A S) (hP : ∀ i < m, tb P i = true)
    (hu : (range m).image φ = univ) (hs : ∀ S : Finset W, S.Nonempty → Occ G (H.induce ((S : Set W)ᶜ))) {v : ℕ} (hv : v < m)
    (hc : center m A v = true) : Occ G H := by
  have le := h.le
  rw [Forced.center, force_eq] at hc
  obtain ⟨h1, h2⟩ := cond_and hc
  simp only [force_eq] at h2
  have h1 : cnt 16 (rw' A v) = 2 := Nat.eq_of_beq_eq_true h1
  have h2 : Nat.lor (bit v) (Nat.lor (rw' A v) (Nat.lor (sp A (rw' A v)) (sp A (sp A (rw' A v))))) = Nat.sub (bit m) 1 :=
    Nat.eq_of_beq_eq_true h2
  rw [Part.cnt_eq h.toDraws] at h1
  have h1 : ((range m).filter fun j => tb (rw' A v) j = true).card = 2 := by omega
  obtain ⟨x, y, xy, e⟩ := card_eq_two.1 h1
  have hx : x ∈ (range m).filter fun j => tb (rw' A v) j = true := by rw [e]; simp
  have hy : y ∈ (range m).filter fun j => tb (rw' A v) j = true := by rw [e]; simp
  have edge : ∀ {i j}, tb (rw' A i) j = true → i < m ∧ j < m ∧ H.Adj (φ i) (φ j) := fun q => h.adj _ _ (tb_rw.1 q).1 (tb_rw.1 q).2
  have x1 := edge (mem_filter.1 hx).2
  have y1 := edge (mem_filter.1 hy).2
  have := hs {φ v} (singleton_nonempty _)
  rw [coe_singleton] at this
  refine hG.put_back g (x := φ x) (y := φ y) (fun q => xy (h.inj _ x1.2.1 _ y1.2.1 q)) x1.2.2 y1.2.2 (fun w hw => ?_)
    (fun w hw hw' => ?_) this
  · obtain ⟨j, hj, a, rfl⟩ := h.full v hv (hP v hv) w hw
    have : j ∈ (range m).filter fun j => tb (rw' A v) j = true := mem_filter.2 ⟨by simpa using hj, tb_rw.2 ⟨by omega, a⟩⟩
    rw [e, mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have : w ∈ (range m).image φ := by rw [hu]; exact mem_univ _
    obtain ⟨j, hj, rfl⟩ := mem_image.1 this
    have hj : j < m := by simpa using hj
    have big : tb (Nat.sub (bit m) 1) j = true := by
      rw [tb_eq, bit_eq, show Nat.sub (2 ^ m) 1 = 2 ^ m - 1 from rfl, Nat.testBit_two_pow_sub_one]; simpa using hj
    rw [← h2, tb_lor, tb_lor, tb_lor, tb_bit] at big
    rcases big with q | q | q | q
    · exact absurd (congrArg φ q.symm) hw
    · exact absurd (edge q).2.2 hw'
    · obtain ⟨i, a, b⟩ := tb_sp q
      exact Or.inl ⟨_, (edge a).2.2.symm, (edge b).2.2⟩
    · obtain ⟨i, a, b⟩ := tb_sp q
      obtain ⟨i', a', b'⟩ := tb_sp a
      refine Or.inr ⟨_, _, (edge a').2.2, (edge b').2.2, (edge b).2.2, fun e => hw' ?_, fun e => hw' ?_⟩
      · rw [e]; exact (edge b).2.2
      · rw [← e]; exact (edge a').2.2

/-- The first state: a point with two neighbours. -/
def A0 : ℕ := addE (addE 0 0 1) 0 2

theorem root (h2 : H.degree o = 2) : ∃ φ, Part H o φ 3 1 A0 1 := by
  rw [← H.card_neighborFinset_eq_degree] at h2
  obtain ⟨x, y, xy, e⟩ := card_eq_two.1 h2
  have h : ∀ w, H.Adj o w ↔ w = x ∨ w = y := fun w => by rw [← H.mem_neighborFinset, e]; simp
  have hx := (h x).2 (Or.inl rfl)
  have hy := (h y).2 (Or.inr rfl)
  have a0 : ∀ i j, adj 0 i j = true → False := fun i j q => by simp [adj] at q
  let φ : ℕ → W := fun i => if i = 0 then o else if i = 1 then x else y
  have d0 : Draws H φ 3 0 := by
    refine ⟨by decide, fun i hi j hj e => ?_, fun i j _ _ q => (a0 _ _ q).elim, fun i j _ q => (a0 _ _ q).elim⟩
    have c1 : o ≠ x := hx.ne
    have c2 : o ≠ y := hy.ne
    interval_cases i <;> interval_cases j <;> simp_all [φ]
  have d1 : Draws H φ 3 A0 := (d0.addE (x := 0) (y := 1) (by decide) (by decide) hx).addE (x := 0) (y := 2) (by decide) (by decide) hy
  have t1 : ∀ i, tb 1 i = true → i = 0 := fun i q => (tb_bit (a := 0).1 q).symm
  have two : Two H o := by rw [Two, ← H.card_neighborFinset_eq_degree]; exact h2
  refine ⟨φ, d1, rfl, fun i hi q w hw => ?_, fun i q => ?_, fun i hi => ?_, fun C hC ho i hi => ?_⟩
  · rw [t1 i q] at hw ⊢
    rcases (h w).1 hw with rfl | rfl
    · exact ⟨1, by decide, by decide, rfl⟩
    · exact ⟨2, by decide, by decide, rfl⟩
  · rw [t1 i q]; exact ⟨by decide, two⟩
  · rw [← Bool.not_eq_true]; intro q; have := t1 i q; omega
  · interval_cases i
    · exact ho
    · exact hC o ho x hx
    · exact hC o ho y hy

/-- The search parameters with the list `L` of complete states that stay. -/
def par (L : List (ℕ × ℕ)) (nmax ex : ℕ) (b : Bool) : Par := ⟨done L, fun _ _ _ _ => false, 2, nmax, ex, b⟩

/-- The whole search, cut into `K` pieces after `f` steps. -/
def Run (L : List (ℕ × ℕ)) (nmax ex : ℕ) (b : Bool) (f f' K : ℕ) : Prop := ∀ i < K, go (piece (par L nmax ex b) f' K i) f 3 1 A0 1 = true

theorem core (hG : Moore G k) [Nonempty V] [Nonempty W] (g : Girth5 H) (t : TwoDeg H) {L : List (ℕ × ℕ)} {nmax ex f f' K : ℕ} {b : Bool}
    (hK : 0 < K) (hrun : Run L nmax ex b f f' K) (hn : nmax ≤ 16) (hW : Fintype.card W ≤ nmax) (hk : 57 ≤ k)
    (sum : b = true → (∀ w, 2 ≤ H.degree w) → ∑ w, (H.degree w - 2) ≤ ex)
    (hs : ∀ S : Finset W, S.Nonempty → Occ G (H.induce ((S : Set W)ᶜ))) :
    Occ G H ∨ ∃ p ∈ L, Nonempty (pat p.1 p.2 ≃g H) := by
  have hk2 : (Fintype.card W - 1) ^ 2 < 4 * k := by
    have : (Fintype.card W - 1) ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  rcases occ_or_stiff hG g hk2 (by omega) hs with h | ⟨hd, hl⟩
  · exact Or.inl h
  have stiff : Stiff H 2 nmax ex b := ⟨g, le_rfl, hd, hW, hl, fun hb => sum hb hd⟩
  -- the component of a point with two neighbours
  have comp : ∀ o, H.degree o = 2 → ∃ C : Finset W, o ∈ C ∧ Closed H C ∧ (∀ D : Finset W, Closed H D → o ∈ D → C ⊆ D) ∧
      10 ≤ C.card ∧ (C = univ → Occ G H ∨ ∃ p ∈ L, Nonempty (pat p.1 p.2 ≃g H)) := by
    intro o ho
    obtain ⟨φ, h0⟩ := root ho
    have hleaf : ∀ m P A S φ, Part H o φ m P A S → (∀ i < m, tb P i = true) → done L m A = true →
        ∃ C : Finset W, o ∈ C ∧ Closed H C ∧ (∀ D : Finset W, Closed H D → o ∈ D → C ⊆ D) ∧
      10 ≤ C.card ∧ (C = univ → Occ G H ∨ ∃ p ∈ L, Nonempty (pat p.1 p.2 ≃g H)) := by
      intro m P A S φ h hP hd
      obtain ⟨h1, h2⟩ := cond_and hd
      have h1 : 10 ≤ m := Nat.le_of_ble_eq_true h1
      refine ⟨(range m).image φ, mem_image.2 ⟨0, by simp; omega, h.zero⟩, h.closed hP, fun D hD hoD => ?_, ?_, fun hu => ?_⟩
      · intro w hw
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hw
        exact h.reach (D : Set W) (fun a ha b hb => hD a ha b hb) hoD i (by simpa using hi)
      · rw [card_image_of_injOn, card_range]
        · exact h1
        · exact fun i hi j hj e => h.inj i (by simpa using hi) j (by simpa using hj) e
      · rcases cond_split h2 with ⟨h3, -⟩ | ⟨-, h3⟩
        · obtain ⟨v, hv, hc⟩ := anyB_spec h3
          refine Or.inl (h.center hG g hP hu hs ?_ hc)
          rw [tb_eq, bit_eq, show Nat.sub (2 ^ m) 1 = 2 ^ m - 1 from rfl, Nat.testBit_two_pow_sub_one] at hv
          simpa using hv
        · exact Or.inr ⟨_, mem_spec h3, h.iso hP hu⟩
    refine go_sound { par L nmax ex b with tab := go (par L nmax ex b) f' } stiff hn hleaf (fun m P A S φ h h' => ?_) f _ _ _ _ _ h0
      (go_pieces _ f f' K hK hrun)
    exact go_sound (par L nmax ex b) stiff hn hleaf (fun m P A S φ _ h => Bool.noConfusion h) f' _ _ _ _ _ h h'
  -- a closed set has a point with two neighbours
  have two : ∀ D : Finset W, D.Nonempty → Closed H D → ∃ o ∈ D, H.degree o = 2 := by
    intro D hD hc
    obtain ⟨v, hv, h⟩ := t D hD
    have := h (H.neighborFinset v) (fun w hw => hc v hv w (by simpa using hw)) fun w hw => by simpa using hw
    rw [H.card_neighborFinset_eq_degree] at this
    exact ⟨v, hv, le_antisymm this (hd v)⟩
  obtain ⟨o, -, ho⟩ := two univ univ_nonempty fun _ _ _ _ => mem_univ _
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := comp o ho
  by_cases hC : C = univ
  · exact c5 hC
  exfalso
  have hD : Closed H Cᶜ := fun a ha b hb => by
    rw [mem_compl] at ha ⊢; exact fun q => ha (c2 b q a hb.symm)
  obtain ⟨o', ho', h2⟩ := two Cᶜ (by rw [← ne_empty_iff_nonempty]; intro q; exact hC (by simpa using q)) hD
  obtain ⟨C', -, -, c3', c4', -⟩ := comp o' h2
  have h3 := card_le_card (c3' _ hD ho')
  have h4 := card_add_card_compl C
  omega
end PetersenParity.Forced
