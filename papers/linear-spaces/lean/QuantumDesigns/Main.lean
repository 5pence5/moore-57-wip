import QuantumDesigns.Triples
import QuantumDesigns.Groups
import QuantumDesigns.Graph

/-! The theorems for Steiner triple systems, Latin squares and their graphs. -/

open Finset

variable {A : Type*} [CStarAlgebra A]

section cross

variable {P L : Type*} [Fintype P] [Fintype L] {I : P → L → Prop}

open Classical in
/-- Blocks on `q` that meet `c` correspond to the points of `c` joined to `q`. -/
theorem cross_eq (hI : Linear I) {B c : L} {p q : P} (hBc : B ≠ c) (hB : I p B) (hc : I p c)
    (hq : I q B) (hqp : q ≠ p) :
    #{c' | c' ≠ B ∧ I q c' ∧ Meets I c c'} = #{s | I s c ∧ s ≠ p ∧ Coll I s q} := by
  have hqc : ¬ I q c := fun h => hBc (hI p q B c hqp.symm hB hq hc h)
  symm
  have h : ∀ s, s ∈ ({s | I s c ∧ s ≠ p ∧ Coll I s q} : Finset P) → ∃ B', I s B' ∧ I q B' := by
    intro s hs; exact (by simpa using hs : I s c ∧ s ≠ p ∧ Coll I s q).2.2
  choose f hf using h
  refine Finset.card_bij f ?_ ?_ ?_
  · intro s hs
    have h1 : I s c ∧ s ≠ p ∧ Coll I s q := by simpa using hs
    have h2 := hf s hs
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨?_, h2.2, ?_, s, h1.1, h2.1⟩
    · intro e
      exact hBc (hI s p B c h1.2.1 (e ▸ h2.1) hB h1.1 hc)
    · intro e; exact hqc (e ▸ h2.2)
  · intro s hs t ht e
    have h1 : I s c ∧ s ≠ p ∧ Coll I s q := by simpa using hs
    have h1' : I t c ∧ t ≠ p ∧ Coll I t q := by simpa using ht
    by_contra hst
    have h2 := hf s hs
    have h2' := hf t ht
    have := hI s t (f s hs) c hst h2.1 (e ▸ h2'.1) h1.1 h1'.1
    exact hqc (this ▸ h2.2)
  · intro c' hc'
    obtain ⟨h1, h2, h3, s, h4, h5⟩ : c' ≠ B ∧ I q c' ∧ Meets I c c' := by simpa using hc'
    have hsp : s ≠ p := by
      rintro rfl; exact h1 (hI q s c' B hqp h2 h5 hq hB)
    have hs : s ∈ ({s | I s c ∧ s ≠ p ∧ Coll I s q} : Finset P) := by
      simp only [mem_filter, mem_univ, true_and]; exact ⟨h4, hsp, c', h5, h2⟩
    refine ⟨s, hs, ?_⟩
    have h6 := hf s hs
    have hsq : s ≠ q := by rintro rfl; exact hqc h4
    exact hI s q _ _ hsq h6.1 h6.2 h5 h2

end cross

/-- A Steiner triple system: blocks of three points, any two points on exactly one block. -/
structure Steiner {P L : Type*} (I : P → L → Prop) : Prop where
  lin : Linear I
  three : Triples I
  join : ∀ p q, p ≠ q → Coll I p q

/-- **Steiner triple systems**: no quantum symmetry, and quantum isomorphic implies isomorphic. -/
theorem steiner_rigid {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
    {I : P → L → Prop} {I' : P' → L' → Prop} (S : Steiner I) (S' : Steiner I') (Q : QSys I I' A) :
    (∀ p x q y, Q.pt.u p x * Q.pt.u q y = Q.pt.u q y * Q.pt.u p x) ∧
      (Nontrivial A → QSys.SysIso I I') := by
  have h := Q.all_comm S'.lin S.three S'.three fun p q hpq => .inl (S.join p q hpq)
  exact ⟨h, fun _ => Q.iso_of_comm S'.lin h S.three.two⟩

open Classical in
theorem Triples.card {P L : Type*} [Fintype P] {I : P → L → Prop} (h : Triples I) (B : L) :
    #{p | I p B} = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, h⟩ := h B
  have : ({p | I p B} : Finset P) = {a, b, c} := by ext p; simp [h]
  rw [this]; exact Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩

open Classical in
theorem Steiner.regular {P L : Type*} [Fintype P] [Fintype L] {I : P → L → Prop} {r : ℕ}
    (S : Steiner I) (hr : ∀ p, #{B | I p B} = r) : Regular I 3 r 2 where
  lin := S.lin
  size := S.three.card
  deg := hr
  cross := by
    intro B c p q hBc hB hc hq hqp
    have hqc : ¬ I q c := fun h => hBc (S.lin p q B c hqp.symm hB hq hc h)
    rw [cross_eq S.lin hBc hB hc hq hqp]
    have : ({s | I s c ∧ s ≠ p ∧ Coll I s q} : Finset P) = ({s | I s c} : Finset P).erase p := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, S.join s q (by rintro rfl; exact hqc h.2)⟩⟩
    rw [this, Finset.card_erase_of_mem (by simpa using hc), S.three.card]

open Classical in
/-- **Block graphs of Steiner triple systems** with at least ten blocks on each point, that is,
at least 21 points: quantum isomorphic graphs come from isomorphic systems. -/
theorem steiner_graphs {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
    {I : P → L → Prop} {I' : P' → L' → Prop} {r : ℕ} (S : Steiner I) (S' : Steiner I')
    (hr : ∀ p, #{B | I p B} = r) (hr' : ∀ p, #{B | I' p B} = r) (h10 : 10 ≤ r)
    [Nontrivial A] (Q : QGraph I I' A) : QSys.SysIso I I' := by
  obtain ⟨Q'⟩ := Q.exists_qsys (S.regular hr) (S'.regular hr') (by omega) (by omega)
  exact (steiner_rigid S S' Q').2 inferInstance

open Classical in
theorem TransDesign.regular {P L G : Type*} [Fintype P] [Fintype L] [Fintype G]
    {I : P → L → Prop} {γ : P → G} {r : ℕ} (T : TransDesign I γ) (hr : ∀ p, #{B | I p B} = r) :
    Regular I (Fintype.card G) r (Fintype.card G - 2) where
  lin := T.lin
  size := by
    intro B
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun p _ => γ p) (by simp) ?_ ?_
    · intro p hp q hq h
      exact T.one B p q (by simpa using hp) (by simpa using hq) h
    · intro j _
      obtain ⟨p, h1, h2⟩ := T.meet B j
      exact ⟨p, by simpa using h2, h1⟩
  deg := hr
  cross := by
    intro B c p q hBc hB hc hq hqp
    have hqc : ¬ I q c := fun h => hBc (T.lin p q B c hqp.symm hB hq hc h)
    have hpq : γ q ≠ γ p := fun h => hqp (T.one B q p hq hB h)
    rw [cross_eq T.lin hBc hB hc hq hqp]
    have : Fintype.card G - 2 = #((univ.erase (γ p)).erase (γ q)) := by
      rw [Finset.card_erase_of_mem (by simp [hpq]), Finset.card_erase_of_mem (by simp),
        Finset.card_univ]; omega
    rw [this]
    refine Finset.card_bij (fun p _ => γ p) ?_ ?_ ?_
    · intro s hs
      obtain ⟨h1, h2, D, h3, h4⟩ : I s c ∧ s ≠ p ∧ Coll I s q := by simpa using hs
      simp only [mem_erase, mem_univ, and_true]
      refine ⟨fun e => hqc ?_, fun e => h2 (T.one c s p h1 hc e)⟩
      have : s = q := T.one D s q h3 h4 e
      exact this ▸ h1
    · intro s hs t ht h
      have h1 : I s c ∧ s ≠ p ∧ Coll I s q := by simpa using hs
      have h2 : I t c ∧ t ≠ p ∧ Coll I t q := by simpa using ht
      exact T.one c s t h1.1 h2.1 h
    · intro j hj
      simp only [mem_erase, mem_univ, and_true] at hj
      obtain ⟨s, rfl, hs⟩ := T.meet c j
      refine ⟨s, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hs, fun e => hj.2 (by rw [e]), T.join s q hj.1⟩

open Classical in
/-- **Graphs of sets of mutually orthogonal Latin squares** of order `n`, with `k` groups and
`2 (k - 1) (k - 2) < n - 1`. -/
theorem trans_graphs {P L P' L' G G' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
    [Fintype G] [Fintype G'] {I : P → L → Prop} {I' : P' → L' → Prop} {γ : P → G} {γ' : P' → G'}
    {n : ℕ} (T : TransDesign I γ) (T' : TransDesign I' γ')
    (hn : ∀ p, #{B | I p B} = n) (hn' : ∀ p, #{B | I' p B} = n)
    (hG : Fintype.card G = Fintype.card G')
    (hk : 2 * ((Fintype.card G - 1) * (Fintype.card G - 2)) < n - 1)
    [Nontrivial A] (Q : QGraph I I' A) : QSys.SysIso I I' := by
  have R := T.regular hn
  have R' := T'.regular hn'
  rw [← hG] at R'
  have h3 : 3 ≤ Fintype.card G := by
    obtain ⟨i⟩ := T.ne
    obtain ⟨j, k, h1, h2, h3⟩ := T.three i
    have : #({i, j, k} : Finset G) = 3 := Finset.card_eq_three.2 ⟨i, j, k, h1.symm, h2.symm, h3, rfl⟩
    rw [← this]; exact Finset.card_le_univ _
  have hn3 : 3 ≤ n := by
    have : 1 * 1 ≤ (Fintype.card G - 1) * (Fintype.card G - 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨Q'⟩ := Q.exists_qsys R R' hk hn3
  exact (trans_rigid T T' Q').2 inferInstance

/-! ### Latin squares written out -/

/-- A Latin square: each row and each column is a bijection. -/
structure Latin {S : Type*} (f : S → S → S) : Prop where
  row : ∀ a, Function.Bijective (f a)
  col : ∀ b, Function.Bijective fun a => f a b

/-- The lines of a Latin square: row, column or symbol `s` (first entry 0, 1, 2), and the cells
on it. -/
def latInc {S : Type*} (f : S → S → S) (p : Fin 3 × S) (c : S × S) : Prop :=
  ![c.1, c.2, f c.1 c.2] p.1 = p.2

theorem Latin.trans {S : Type*} [Nontrivial S] {f : S → S → S} (h : Latin f) :
    TransDesign (latInc f) (Prod.fst : Fin 3 × S → Fin 3) where
  ne := ⟨0⟩
  lin := by
    have aux : ∀ c d : S × S, ∀ i j : Fin 3, i ≠ j →
        ![c.1, c.2, f c.1 c.2] i = ![d.1, d.2, f d.1 d.2] i →
        ![c.1, c.2, f c.1 c.2] j = ![d.1, d.2, f d.1 d.2] j → c = d := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · intro h1 h2; exact ⟨h1, h2⟩
      · rintro rfl h2; exact ⟨rfl, (h.row a).1 h2⟩
      · intro h1 h2; exact ⟨h2, h1⟩
      · rintro rfl h2; exact ⟨(h.col b).1 h2, rfl⟩
      · rintro h2 rfl; exact ⟨rfl, (h.row a).1 h2⟩
      · rintro h2 rfl; exact ⟨(h.col b).1 h2, rfl⟩
    rintro ⟨i, s⟩ ⟨j, t⟩ c d hpq h1 h2 h3 h4
    have hij : i ≠ j := by
      rintro rfl; exact hpq (by simp only [latInc] at h1 h2; rw [← h1, ← h2])
    exact aux c d i j hij (h1.trans h3.symm) (h2.trans h4.symm)
  meet := fun c j => ⟨(j, ![c.1, c.2, f c.1 c.2] j), rfl, rfl⟩
  one := by
    rintro c ⟨i, s⟩ ⟨j, t⟩ h1 h2 h3
    have : i = j := h3
    subst this
    simp only [latInc] at h1 h2
    rw [← h1, ← h2]
  join := by
    rintro ⟨i, s⟩ ⟨j, t⟩ hij
    have r : ∀ a z, ∃ b, f a b = z := fun a z => (h.row a).2 z
    have c : ∀ b z, ∃ a, f a b = z := fun b z => (h.col b).2 z
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact ⟨(s, t), rfl, rfl⟩
    · obtain ⟨b, hb⟩ := r s t; exact ⟨(s, b), rfl, hb⟩
    · exact ⟨(t, s), rfl, rfl⟩
    · obtain ⟨b, hb⟩ := c s t; exact ⟨(b, s), rfl, hb⟩
    · obtain ⟨b, hb⟩ := r t s; exact ⟨(t, b), hb, rfl⟩
    · obtain ⟨b, hb⟩ := c t s; exact ⟨(b, t), hb, rfl⟩
  two := by
    rintro ⟨i, s⟩
    obtain ⟨x, y, hxy⟩ := exists_pair_ne S
    fin_cases i
    · exact ⟨(s, x), (s, y), by simp [hxy], rfl, rfl⟩
    · exact ⟨(x, s), (y, s), by simp [hxy], rfl, rfl⟩
    · obtain ⟨b, hb⟩ := (h.row x).2 s
      obtain ⟨b', hb'⟩ := (h.row y).2 s
      exact ⟨(x, b), (y, b'), by simp [hxy], hb, hb'⟩
  three := by decide

/-- **Latin squares**: a quantum isomorphism of their incidence systems has commuting entries,
and then the squares are paratopic (the systems are isomorphic). -/
theorem latin_rigid {S : Type*} [Fintype S] [Nontrivial S] {f g : S → S → S} (hf : Latin f)
    (hg : Latin g) (Q : QSys (latInc f) (latInc g) A) :
    (∀ p x q y, Q.pt.u p x * Q.pt.u q y = Q.pt.u q y * Q.pt.u p x) ∧
      (Nontrivial A → QSys.SysIso (latInc f) (latInc g)) :=
  trans_rigid hf.trans hg.trans Q

open Classical in
theorem Latin.deg {S : Type*} [Fintype S] {f : S → S → S} (h : Latin f) (p : Fin 3 × S) :
    #{c | latInc f p c} = Fintype.card S := by
  obtain ⟨i, s⟩ := p
  rw [← Finset.card_univ]
  symm
  fin_cases i
  · refine Finset.card_bij (fun b _ => (s, b)) (fun _ _ => mem_filter.2 ⟨mem_univ _, by simp [latInc]⟩) (by simp) ?_
    rintro ⟨a, b⟩ hc
    have : a = s := by simpa [latInc] using (mem_filter.1 hc).2
    exact ⟨b, by simp, by rw [this]⟩
  · refine Finset.card_bij (fun a _ => (a, s)) (fun _ _ => mem_filter.2 ⟨mem_univ _, by simp [latInc]⟩) (by simp) ?_
    rintro ⟨a, b⟩ hc
    have : b = s := by simpa [latInc] using (mem_filter.1 hc).2
    exact ⟨a, by simp, by rw [this]⟩
  · choose t ht using fun a => (h.row a).2 s
    refine Finset.card_bij (fun a _ => (a, t a)) (fun _ _ => mem_filter.2 ⟨mem_univ _, by simp [latInc, ht]⟩) (by simp) ?_
    rintro ⟨a, b⟩ hc
    have : f a b = s := by simpa [latInc] using (mem_filter.1 hc).2
    exact ⟨a, by simp, by rw [(h.row a).1 ((ht a).trans this.symm)]⟩

/-- **Latin square graphs** of order at least 6: two cells are adjacent if they share a row, a
column or a symbol. Quantum isomorphic graphs come from paratopic squares. -/
theorem latin_graphs {S : Type*} [Fintype S] {f g : S → S → S} (hf : Latin f) (hg : Latin g)
    (h6 : 6 ≤ Fintype.card S) [Nontrivial A] (Q : QGraph (latInc f) (latInc g) A) :
    QSys.SysIso (latInc f) (latInc g) := by
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  exact trans_graphs hf.trans hg.trans hf.deg hg.deg rfl (by simp; omega) Q
