import CB.Join

/-!
# Gluing path pieces

The vertices of a graph are divided into paths, the *pieces*. `D` is the set of ends, `μ x` is the
other end of the piece that starts at `x` (`μ x = x` for a piece with one vertex), and `p x` is the
piece, read from `x`. An edge between ends of different pieces glues them.
-/

open Finset Classical UniformPaths

namespace CB

variable {I V : Type} (Γ : SimpleGraph V) (v : I → V)

structure St (D : Finset I) (μ : I → I) (p : I → List V) : Prop where
  mem : ∀ x ∈ D, μ x ∈ D
  inv : ∀ x ∈ D, μ (μ x) = x
  ch : ∀ x ∈ D, (p x).IsChain Γ.Adj
  hd : ∀ x ∈ D, (p x).head? = some (v x)
  la : ∀ x ∈ D, (p x).getLast? = some (v (μ x))
  nd : ∀ x ∈ D, (p x).Nodup
  rev : ∀ x ∈ D, p (μ x) = (p x).reverse
  dj : ∀ x ∈ D, ∀ y ∈ D, ∀ w, w ∈ p x → w ∈ p y → y = x ∨ y = μ x
  cv : ∀ w, ∃ x ∈ D, w ∈ p x

def R (D : Finset I) (μ : I → I) : Prop := ∃ p, St Γ v D μ p

variable {Γ v}

lemma R.mem {D : Finset I} {μ : I → I} (h : R Γ v D μ) : ∀ x ∈ D, μ x ∈ D := h.choose_spec.mem
lemma R.inv {D : Finset I} {μ : I → I} (h : R Γ v D μ) : ∀ x ∈ D, μ (μ x) = x := h.choose_spec.inv

lemma R.congr {D : Finset I} {μ μ' : I → I} (h : R Γ v D μ) (e : ∀ x ∈ D, μ' x = μ x) :
    R Γ v D μ' := by
  obtain ⟨p, h⟩ := h
  refine ⟨p, fun x hx => ?_, fun x hx => ?_, h.ch, h.hd, fun x hx => ?_, h.nd, fun x hx => ?_,
    fun x hx => ?_, h.cv⟩
  · rw [e x hx]; exact h.mem x hx
  · rw [e x hx, e _ (h.mem x hx)]; exact h.inv x hx
  · rw [e x hx]; exact h.la x hx
  · rw [e x hx]; exact h.rev x hx
  · rw [e x hx]; exact h.dj x hx

noncomputable def gD (D : Finset I) (μ : I → I) (x y : I) : Finset I :=
  insert (μ x) (insert (μ y) ((D.erase x).erase y))
noncomputable def gμ (μ : I → I) (x y : I) : I → I :=
  fun z => if z = μ x then μ y else if z = μ y then μ x else μ z

lemma mem_gD {D : Finset I} {μ : I → I} {x y z : I} :
    z ∈ gD D μ x y ↔ z = μ x ∨ z = μ y ∨ z ≠ y ∧ z ≠ x ∧ z ∈ D := by simp [gD]

/-- **Gluing.** -/
lemma R.glue {D : Finset I} {μ : I → I} (h : R Γ v D μ) {x y : I} (hx : x ∈ D) (hy : y ∈ D)
    (h1 : y ≠ x) (h2 : y ≠ μ x) (a : Γ.Adj (v x) (v y)) : R Γ v (gD D μ x y) (gμ μ x y) := by
  obtain ⟨p, h⟩ := h
  have n1 : μ y ≠ μ x := fun e => h1 (by rw [← h.inv y hy, e, h.inv x hx])
  have n2 : μ y ≠ x := fun e => h2 (by rw [← e, h.inv y hy])
  have hx' := h.mem x hx; have hy' := h.mem y hy
  let P := p (μ x) ++ p y
  let p' : I → List V := fun z => if z = μ x then P else if z = μ y then P.reverse else p z
  have px : p' (μ x) = P := by simp [p']
  have py : p' (μ y) = P.reverse := by simp [p', n1]
  have mx : gμ μ x y (μ x) = μ y := by simp [gμ]
  have my : gμ μ x y (μ y) = μ x := by simp [gμ, n1]
  have ho : ∀ z ∈ D, z ≠ x → z ≠ y → z ≠ μ x → z ≠ μ y →
      p' z = p z ∧ gμ μ x y z = μ z ∧ μ z ≠ x ∧ μ z ≠ y ∧ μ z ≠ μ x ∧ μ z ≠ μ y := by
    intro z hz a1 a2 a3 a4
    refine ⟨by simp [p', a3, a4], by simp [gμ, a3, a4], ?_, ?_, ?_, ?_⟩ <;> intro e
    · exact a3 (by rw [← e, h.inv z hz])
    · exact a4 (by rw [← e, h.inv z hz])
    · exact a1 (by rw [← h.inv z hz, e, h.inv x hx])
    · exact a2 (by rw [← h.inv z hz, e, h.inv y hy])
  have cases : ∀ z, z ∈ gD D μ x y → z = μ x ∨ z = μ y ∨
      (z ∈ D ∧ z ≠ x ∧ z ≠ y ∧ z ≠ μ x ∧ z ≠ μ y) := by
    intro z hz; rw [mem_gD] at hz; tauto
  have chP : P.IsChain Γ.Adj := by
    refine List.isChain_append.2 ⟨h.ch _ hx', h.ch _ hy, ?_⟩
    intro b hb c hc
    rw [h.la _ hx', h.inv x hx] at hb; rw [h.hd _ hy] at hc
    simp only [Option.mem_def, Option.some.injEq] at hb hc
    rw [← hb, ← hc]; exact a
  have hdP : P.head? = some (v (μ x)) := by
    simp only [P]; rw [List.head?_append, h.hd _ hx']; rfl
  have laP : P.getLast? = some (v (μ y)) := by
    simp only [P]; rw [List.getLast?_append, h.la _ hy]; rfl
  have ndP : P.Nodup := by
    refine List.nodup_append.2 ⟨h.nd _ hx', h.nd _ hy, ?_⟩
    rintro b hb c hc rfl
    rcases h.dj _ hx' _ hy b hb hc with e | e
    · exact h2 e
    · rw [h.inv x hx] at e; exact h1 e
  have memP : ∀ w, w ∈ P ↔ w ∈ p x ∨ w ∈ p y := by
    intro w; simp only [P, List.mem_append]; rw [h.rev x hx, List.mem_reverse]
  have out : ∀ z ∈ D, z ≠ x → z ≠ y → z ≠ μ x → z ≠ μ y → ∀ w, w ∈ p z → w ∉ P := by
    intro z hz a1 a2 a3 a4 w hw hP
    rcases (memP w).1 hP with h' | h'
    · rcases h.dj _ hx _ hz w h' hw with e | e
      · exact a1 e
      · exact a3 e
    · rcases h.dj _ hy _ hz w h' hw with e | e
      · exact a2 e
      · exact a4 e
  have rp : ∀ q : List V, q.reverse.IsChain Γ.Adj ↔ q.IsChain Γ.Adj := by
    intro q; rw [List.isChain_reverse]
    constructor <;> exact fun h => h.imp fun _ _ h => h.symm
  refine ⟨p', fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz z' hz' w hw hw' => ?_, fun w => ?_⟩
  · rcases cases z hz with rfl | rfl | ⟨k, a1, a2, a3, a4⟩
    · rw [mx]; simp [mem_gD]
    · rw [my]; simp [mem_gD]
    · obtain ⟨-, e, b1, b2, -, -⟩ := ho z k a1 a2 a3 a4
      rw [e, mem_gD]; exact Or.inr (Or.inr ⟨b2, b1, h.mem z k⟩)
  · rcases cases z hz with rfl | rfl | ⟨k, a1, a2, a3, a4⟩
    · rw [mx, my]
    · rw [my, mx]
    · obtain ⟨-, e, b1, b2, b3, b4⟩ := ho z k a1 a2 a3 a4
      rw [e, (ho _ (h.mem z k) b1 b2 b3 b4).2.1, h.inv z k]
  · rcases cases z hz with rfl | rfl | ⟨k, a1, a2, a3, a4⟩
    · rw [px]; exact chP
    · rw [py, rp]; exact chP
    · rw [(ho z k a1 a2 a3 a4).1]; exact h.ch z k
  · rcases cases z hz with rfl | rfl | ⟨k, a1, a2, a3, a4⟩
    · rw [px]; exact hdP
    · rw [py, List.head?_reverse]; exact laP
    · rw [(ho z k a1 a2 a3 a4).1]; exact h.hd z k
  · rcases cases z hz with rfl | rfl | ⟨k, a1, a2, a3, a4⟩
    · rw [px, mx]; exact laP
    · rw [py, my, List.getLast?_reverse]; exact hdP
    · rw [(ho z k a1 a2 a3 a4).1, (ho z k a1 a2 a3 a4).2.1]; exact h.la z k
  · rcases cases z hz with rfl | rfl | ⟨k, a1, a2, a3, a4⟩
    · rw [px]; exact ndP
    · rw [py]; exact List.nodup_reverse.2 ndP
    · rw [(ho z k a1 a2 a3 a4).1]; exact h.nd z k
  · rcases cases z hz with rfl | rfl | ⟨k, a1, a2, a3, a4⟩
    · rw [mx, px, py]
    · rw [my, px, py, List.reverse_reverse]
    · obtain ⟨e', e, b1, b2, b3, b4⟩ := ho z k a1 a2 a3 a4
      rw [e, e', (ho _ (h.mem z k) b1 b2 b3 b4).1]; exact h.rev z k
  · rcases cases z hz with rfl | rfl | ⟨k, a1, a2, a3, a4⟩
    · rw [mx]; rw [px] at hw
      rcases cases z' hz' with rfl | rfl | ⟨k', a1', a2', a3', a4'⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [(ho z' k' a1' a2' a3' a4').1] at hw'
        exact absurd hw (out z' k' a1' a2' a3' a4' w hw')
    · rw [my]; rw [py, List.mem_reverse] at hw
      rcases cases z' hz' with rfl | rfl | ⟨k', a1', a2', a3', a4'⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
      · rw [(ho z' k' a1' a2' a3' a4').1] at hw'
        exact absurd hw (out z' k' a1' a2' a3' a4' w hw')
    · obtain ⟨e', e, -⟩ := ho z k a1 a2 a3 a4
      rw [e'] at hw; rw [e]
      rcases cases z' hz' with rfl | rfl | ⟨k', a1', a2', a3', a4'⟩
      · rw [px] at hw'; exact absurd hw' (out z k a1 a2 a3 a4 w hw)
      · rw [py, List.mem_reverse] at hw'; exact absurd hw' (out z k a1 a2 a3 a4 w hw)
      · rw [(ho z' k' a1' a2' a3' a4').1] at hw'
        exact h.dj z k z' k' w hw hw'
  · by_cases hw : w ∈ P
    · exact ⟨μ x, by simp [mem_gD], by rw [px]; exact hw⟩
    · obtain ⟨z, hz, hz'⟩ := h.cv w
      have nn : w ∉ p x ∧ w ∉ p y := by rw [memP] at hw; tauto
      have a1 : z ≠ x := by rintro rfl; exact nn.1 hz'
      have a2 : z ≠ y := by rintro rfl; exact nn.2 hz'
      have a3 : z ≠ μ x := by
        rintro rfl; rw [h.rev x hx, List.mem_reverse] at hz'; exact nn.1 hz'
      have a4 : z ≠ μ y := by
        rintro rfl; rw [h.rev y hy, List.mem_reverse] at hz'; exact nn.2 hz'
      exact ⟨z, mem_gD.2 (Or.inr (Or.inr ⟨a2, a1, hz⟩)), by rw [(ho z hz a1 a2 a3 a4).1]; exact hz'⟩

/-- One piece whose ends are adjacent. -/
lemma R.finish [Fintype V] {D : Finset I} {μ : I → I} (h : R Γ v D μ) (h3 : 3 ≤ Fintype.card V)
    {x : I} (hx : x ∈ D) (one : ∀ y ∈ D, y = x ∨ y = μ x) (a : Γ.Adj (v (μ x)) (v x)) :
    Γ.IsHamiltonian := by
  obtain ⟨p, h⟩ := h
  refine ham_of_list (p x) (h.ch x hx) (h.nd x hx) ?_ (h.hd x hx) (h.la x hx) ?_ h3
  · intro w
    obtain ⟨y, hy, hw⟩ := h.cv w
    rcases one y hy with rfl | rfl
    · exact hw
    · rwa [h.rev x hx, List.mem_reverse] at hw
  · first | exact a | exact a.symm

/-- All ends are pairwise adjacent: close up. -/
lemma R.close [Fintype V] (h3 : 3 ≤ Fintype.card V) : ∀ (n : ℕ) {D : Finset I} {μ : I → I},
    #D ≤ n → R Γ v D μ → (∀ x ∈ D, ∀ y ∈ D, x ≠ y → Γ.Adj (v x) (v y)) →
    ∀ x ∈ D, μ x ≠ x → Γ.IsHamiltonian := by
  intro n
  induction n with
  | zero => intro D μ h0 _ _ x hx; simp at h0; simp [h0] at hx
  | succ n ih =>
    intro D μ hn h cl x hx hne
    by_cases one : ∀ y ∈ D, y = x ∨ y = μ x
    · exact h.finish h3 hx one (cl _ (h.mem x hx) _ hx hne)
    push Not at one
    obtain ⟨y, hy, h1, h2⟩ := one
    have hs : gD D μ x y ⊆ D.erase x := by
      intro z hz
      rw [mem_gD] at hz
      have n2 : μ y ≠ x := fun e => h2 (by rw [← e, h.inv y hy])
      rcases hz with rfl | rfl | ⟨_, h4, h5⟩
      · exact mem_erase.2 ⟨hne, h.mem x hx⟩
      · exact mem_erase.2 ⟨n2, h.mem y hy⟩
      · exact mem_erase.2 ⟨h4, h5⟩
    refine ih ?_ (h.glue hx hy h1 h2 (cl x hx y hy h1.symm)) ?_ (μ x) (by simp [mem_gD]) ?_
    · have := card_le_card hs
      rw [card_erase_of_mem hx] at this; omega
    · intro a ha b hb
      exact cl a (erase_subset _ _ (hs ha)) b (erase_subset _ _ (hs hb))
    · have : gμ μ x y (μ x) = μ y := by simp [gμ]
      rw [this]
      exact fun e => h1 (by rw [← h.inv y hy, e, h.inv x hx])

lemma R.close' [Fintype V] (h3 : 3 ≤ Fintype.card V) {D : Finset I} {μ : I → I}
    (h : R Γ v D μ) (cl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Γ.Adj (v x) (v y)) (two : 2 ≤ #D) :
    Γ.IsHamiltonian := by
  by_cases hs : ∃ x ∈ D, μ x ≠ x
  · obtain ⟨x, hx, hne⟩ := hs; exact h.close h3 _ le_rfl cl x hx hne
  push Not at hs
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 two
  have e1 := hs x hx; have e2 := hs y hy
  have hs : gD D μ x y ⊆ D := by
    intro z hz; rw [mem_gD] at hz
    rcases hz with rfl | rfl | ⟨_, h4, h5⟩
    exacts [h.mem x hx, h.mem y hy, h5]
  refine (h.glue hx hy hxy.symm (by rw [e1]; exact hxy.symm) (cl x hx y hy hxy)).close h3 _ le_rfl
    (fun a ha b hb => cl a (hs ha) b (hs hb)) (μ x) (by simp [mem_gD]) ?_
  have : gμ μ x y (μ x) = μ y := by simp [gμ]
  rw [this, e1, e2]; exact hxy.symm

/-- A set `C` of pairwise adjacent ends, from which exactly two pieces lead out: absorb `C`. -/
lemma R.two : ∀ (n : ℕ) {D C : Finset I} {μ : I → I}, #C ≤ n → R Γ v D μ → C ⊆ D →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → Γ.Adj (v x) (v y)) → ∀ a ∈ C, ∀ b ∈ C, a ≠ b → μ a ∉ C → μ b ∉ C →
    (∀ x ∈ C, x ≠ a → x ≠ b → μ x ∈ C) → R Γ v (D \ C) (gμ μ a b) := by
  intro n
  induction n with
  | zero => intro D C μ h0 _ _ _ a ha; simp at h0; simp [h0] at ha
  | succ n ih =>
    intro D C μ hn h hCD cl a ha b hb hab oa ob inn
    have iD := h.inv
    have haD := hCD ha; have hbD := hCD hb
    by_cases one : ∀ c ∈ C, c = a ∨ c = b
    · have h2 : b ≠ μ a := fun e => oa (e ▸ hb)
      have := h.glue haD hbD hab.symm h2 (cl a ha b hb hab)
      have e : gD D μ a b = D \ C := by
        ext z
        rw [mem_gD, mem_sdiff]
        constructor
        · rintro (rfl | rfl | ⟨h3, h4, h5⟩)
          · exact ⟨h.mem a haD, oa⟩
          · exact ⟨h.mem b hbD, ob⟩
          · exact ⟨h5, fun hz => by rcases one z hz with e | e <;> contradiction⟩
        · rintro ⟨h3, h4⟩
          exact Or.inr (Or.inr ⟨fun e => h4 (e ▸ hb), fun e => h4 (e ▸ ha), h3⟩)
      rwa [e] at this
    push Not at one
    obtain ⟨c, hc, hca, hcb⟩ := one
    have hd := inn c hc hca hcb
    have hcD := hCD hc
    have c2 : c ≠ μ a := fun e => oa (e ▸ hc)
    have g := h.glue haD hcD hca c2 (cl a ha c hc hca.symm)
    have da : μ c ≠ a := fun e => c2 (by rw [← e, iD c hcD])
    have db : μ c ≠ b := fun e => ob (by rw [← e, iD c hcD]; exact hc)
    have dμ : μ c ≠ μ a := fun e => hca (by rw [← iD c hcD, e, iD a haD])
    have hsub : insert (μ c) ((C.erase a).erase c) ⊆ C.erase a := by
      intro z hz
      rw [mem_insert] at hz
      rcases hz with rfl | hz
      · exact mem_erase.2 ⟨da, hd⟩
      · exact erase_subset _ _ hz
    have μb : μ b ≠ μ a := fun e => hab (by rw [← iD a haD, ← e, iD b hbD])
    have m1 : gμ μ a c (μ c) = μ a := by simp [gμ, dμ]
    have m2 : gμ μ a c b = μ b := by
      have : b ≠ μ a := fun e => oa (e ▸ hb)
      simp [gμ, this, db.symm]
    have := ih (C := insert (μ c) ((C.erase a).erase c)) ?_ g ?_ ?_ (μ c) (by simp) b
      (by simp [hb, hab.symm, hcb.symm]) db ?_ ?_ ?_
    · have e : gD D μ a c \ insert (μ c) ((C.erase a).erase c) = D \ C := by
        ext z
        simp only [mem_sdiff, mem_gD, mem_insert, mem_erase, not_or, not_and]
        constructor
        · rintro ⟨h3 | h3 | ⟨h3, h4, h5⟩, h6, h7⟩
          · rw [h3]; exact ⟨h.mem a haD, oa⟩
          · exact absurd h3 h6
          · exact ⟨h5, h7 h3 h4⟩
        · rintro ⟨h3, h4⟩
          exact ⟨Or.inr (Or.inr ⟨fun e => h4 (e ▸ hc), fun e => h4 (e ▸ ha), h3⟩),
            fun e => h4 (e ▸ hd), fun _ _ => h4⟩
      rw [e] at this
      refine this.congr fun z hz => ?_
      have hzC := (mem_sdiff.1 hz).2
      have zc : z ≠ μ c := fun e => hzC (e ▸ hd)
      change gμ μ a b z = if z = gμ μ a c (μ c) then gμ μ a c b else
        if z = gμ μ a c b then gμ μ a c (μ c) else gμ μ a c z
      rw [m1, m2]
      by_cases z1 : z = μ a
      · simp [gμ, z1]
      · by_cases z2 : z = μ b
        · simp [gμ, z2, μb]
        · simp [gμ, z1, z2, zc]
    · have := card_le_card hsub
      rw [card_erase_of_mem ha] at this; omega
    · intro z hz
      rw [mem_gD]
      simp only [mem_insert, mem_erase] at hz
      rcases hz with rfl | ⟨h3, h4, h5⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h3, h4, hCD h5⟩)
    · intro x hx y hy
      exact cl x (erase_subset _ _ (hsub hx)) y (erase_subset _ _ (hsub hy))
    · rw [m1]; intro h3; exact oa (erase_subset _ _ (hsub h3))
    · rw [m2]; intro h3; exact ob (erase_subset _ _ (hsub h3))
    · intro x hx h3 h4
      simp only [mem_insert, mem_erase] at hx
      rcases hx with rfl | ⟨h5, h6, h7⟩
      · exact absurd rfl h3
      have hxa : x ≠ μ a := fun e => oa (e ▸ h7)
      have : gμ μ a c x = μ x := by simp [gμ, hxa, h3]
      rw [this]
      simp only [mem_insert, mem_erase]
      refine Or.inr ⟨fun e => h3 (by rw [← e, iD x (hCD h7)]), fun e => hxa (by rw [← e, iD x (hCD h7)]),
        inn x h7 h6 h4⟩

/-- The same when an even positive number of pieces lead out. Pieces with one vertex outside `C` are
not touched. -/
lemma R.even : ∀ (n : ℕ) {D C : Finset I} {μ : I → I}, #C ≤ n → R Γ v D μ → C ⊆ D →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → Γ.Adj (v x) (v y)) → Even #{x ∈ C | μ x ∉ C} →
    (∃ x ∈ C, μ x ∉ C) → ∃ μ', R Γ v (D \ C) μ' ∧ ∀ z, z ∉ C → μ z = z → μ' z = z := by
  intro n
  induction n with
  | zero => intro D C μ h0 _ _ _ _ ⟨a, ha, _⟩; simp at h0; simp [h0] at ha
  | succ n ih =>
    intro D C μ hn h hCD cl ev ⟨a, ha, oa⟩
    have iD := h.inv
    have haD := hCD ha
    have hT : a ∈ ({x ∈ C | μ x ∉ C} : Finset I) := by simp [ha, oa]
    have h2 : 2 ≤ #{x ∈ C | μ x ∉ C} := by
      have := card_pos.2 ⟨a, hT⟩
      obtain ⟨k, hk⟩ := ev; omega
    obtain ⟨b, hb, hba⟩ := exists_mem_ne (by omega : 1 < #{x ∈ C | μ x ∉ C}) a
    obtain ⟨hb, ob⟩ := mem_filter.1 hb
    have hbD := hCD hb
    have single : ∀ z, z ∉ C → μ z = z → z ≠ μ a ∧ z ≠ μ b := by
      intro z hz e
      exact ⟨fun e' => hz (by rw [← e, e', iD a haD]; exact ha),
        fun e' => hz (by rw [← e, e', iD b hbD]; exact hb)⟩
    by_cases more : ∃ c ∈ C, μ c ∉ C ∧ c ≠ a ∧ c ≠ b
    swap
    · push Not at more
      refine ⟨_, h.two _ le_rfl hCD cl a ha b hb hba.symm oa ob ?_, fun z hz e => ?_⟩
      · intro x hx h3 h4; by_contra h5; exact h4 (more x hx h5 h3)
      · simp [gμ, single z hz e, e]
    obtain ⟨c, hc, oc, hca, hcb⟩ := more
    have hbμ : b ≠ μ a := fun e => oa (e ▸ hb)
    have g := h.glue haD hbD hba hbμ (cl a ha b hb hba.symm)
    have same : ∀ x ∈ C, gμ μ a b x = μ x := by
      intro x hx
      have h3 : x ≠ μ a := fun e => oa (e ▸ hx)
      have h4 : x ≠ μ b := fun e => ob (e ▸ hx)
      simp [gμ, h3, h4]
    have back : ∀ x ∈ C, x ≠ a → x ≠ b → (μ x ∈ (C.erase a).erase b ↔ μ x ∈ C) := by
      intro x hx h3 h4
      simp only [mem_erase]
      refine ⟨fun h => h.2.2, fun h5 => ⟨fun e => ob ?_, fun e => oa ?_, h5⟩⟩
      · rw [← e, iD x (hCD hx)]; exact hx
      · rw [← e, iD x (hCD hx)]; exact hx
    have hT' : ({x ∈ (C.erase a).erase b | gμ μ a b x ∉ (C.erase a).erase b} : Finset I) =
        (({x ∈ C | μ x ∉ C} : Finset I).erase a).erase b := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨h3, h4⟩
        have h3' := h3
        simp only [mem_erase] at h3
        rw [same x h3.2.2, back x h3.2.2 h3.2.1 h3.1] at h4
        simp [h3, h4]
      · intro h3
        simp only [mem_erase, mem_filter] at h3
        rw [same x h3.2.2.1, back x h3.2.2.1 h3.2.1 h3.1]
        simp [h3]
    have hcard : #((C.erase a).erase b) ≤ n := by
      have : #((C.erase a).erase b) < #C :=
        (card_le_card (erase_subset _ _)).trans_lt (card_erase_lt_of_mem ha)
      omega
    have key := ih (C := (C.erase a).erase b) hcard g ?_ ?_ ?_ ?_
    · obtain ⟨μ', r, s⟩ := key
      refine ⟨μ', ?_, fun z hz e => s z (fun h => hz (by simp only [mem_erase] at h; exact h.2.2)) ?_⟩
      · have e : gD D μ a b \ (C.erase a).erase b = D \ C := by
          ext z
          simp only [mem_sdiff, mem_gD, mem_erase, not_and]
          constructor
          · rintro ⟨rfl | rfl | ⟨h3, h4, h5⟩, h6⟩
            · exact ⟨h.mem a haD, oa⟩
            · exact ⟨h.mem b hbD, ob⟩
            · exact ⟨h5, h6 h3 h4⟩
          · rintro ⟨h3, h4⟩
            exact ⟨Or.inr (Or.inr ⟨fun e => h4 (e ▸ hb), fun e => h4 (e ▸ ha), h3⟩), fun _ _ => h4⟩
        rwa [e] at r
      · simp [gμ, single z hz e, e]
    · intro z hz
      simp only [mem_erase] at hz
      exact mem_gD.2 (Or.inr (Or.inr ⟨hz.1, hz.2.1, hCD hz.2.2⟩))
    · intro x hx y hy
      simp only [mem_erase] at hx hy
      exact cl x hx.2.2 y hy.2.2
    · rw [hT', card_erase_of_mem (by simp [hb, ob, hba]), card_erase_of_mem hT]
      obtain ⟨k, hk⟩ := ev
      exact ⟨k - 1, by omega⟩
    · have hc' : c ∈ ({x ∈ (C.erase a).erase b | gμ μ a b x ∉ (C.erase a).erase b} : Finset I) := by
        rw [hT']; simp [hc, oc, hca, hcb]
      obtain ⟨h3, h4⟩ := mem_filter.1 hc'
      exact ⟨c, h3, h4⟩

end CB
