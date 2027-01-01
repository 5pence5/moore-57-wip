import PetersenParity.Grid
/-! # Theorem 1.1: an involutional Moore graph of odd degree `k ≥ 3` has `k ≡ 3 (mod 4)` -/
set_option linter.unusedSectionVars false
namespace PetersenParity
open Equiv Equiv.Perm
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
namespace Moore
variable (hG : Moore G k)
include hG

/-- one step of a transport along a claw with centre `w` -/
theorem tr_step {w i p x : V} (hi : G.Adj w i) (hp : G.Adj w p) (hip : i ≠ p) (hx : G.Adj i x)
    (hxw : x ≠ w) : G.Adj (hG.tr p x) x ∧ G.Adj p (hG.tr p x) ∧ hG.tr p x ≠ w := by
  have h1 : ¬ G.Adj x p := fun h => hxw (hG.uniq hip hx.symm h hi hp)
  have h2 : x ≠ p := by rintro rfl; exact hG.tri hi hx hp.symm
  have h3 := hG.cn_spec ⟨h2, h1⟩
  have h4 : hG.tr p x = hG.cn x p := ite_eq_right h1
  rw [h4]
  refine ⟨h3.1, h3.2.symm, fun e => ?_⟩
  rw [e] at h3; exact hG.tri hi hx h3.1.symm

/-- The sign of the return map of a claw. -/
theorem claw_sign (hI : Involutional G) {n : ℕ} (hk : k = 2 * n + 1) {w i p q : V}
    (hi : G.Adj w i) (hp : G.Adj w p) (hq : G.Adj w q) (hip : i ≠ p) (hiq : i ≠ q) (hpq : p ≠ q) :
    hG.s i p * hG.s p q * hG.s q i = (-1) ^ n := by
  have f1 := hG.far hip hi hp
  have f2 := hG.far hpq hp hq
  have f3 := hG.far hiq.symm hq hi
  rw [hG.s_far f1, hG.s_far f2, hG.s_far f3, ← sg_trans, ← sg_trans]
  let π : Perm (Nb G i) := ((hG.β i p f1).trans (hG.β p q f2)).trans (hG.β q i f3)
  have hπ : ∀ x, (π x).1 = hG.tr i (hG.tr q (hG.tr p x.1)) := fun x => rfl
  have hw : π ⟨w, hi.symm⟩ = ⟨w, hi.symm⟩ := by
    apply Subtype.ext
    rw [hπ]; simp only [hG.tr_self hp, hG.tr_self hq, hG.tr_self hi]
  have hstep : ∀ x : Nb G i, x.1 ≠ w → ∃ v z, G.Adj x.1 v ∧ G.Adj v z ∧ G.Adj z (π x).1 ∧
      G.Adj p v ∧ G.Adj q z ∧ (π x).1 ≠ w := by
    intro x hx
    obtain ⟨a1, a2, a3⟩ := hG.tr_step hi hp hip x.2 hx
    obtain ⟨b1, b2, b3⟩ := hG.tr_step hp hq hpq a2 a3
    obtain ⟨c1, c2, c3⟩ := hG.tr_step hq hi hiq.symm b2 b3
    exact ⟨_, _, a1.symm, b1.symm, c1.symm, a2, b2, c3⟩
  have h2 : π ^ 2 = 1 := by
    ext1 x
    rw [sq, Perm.mul_apply, Perm.one_apply]
    by_cases hx : x.1 = w
    · have : x = ⟨w, hi.symm⟩ := Subtype.ext hx
      rw [this, hw, hw]
    · obtain ⟨v, z, a1, a2, a3, a4, a5, a6⟩ := hstep x hx
      obtain ⟨v', z', b1, b2, b3, b4, b5, _⟩ := hstep (π x) a6
      have h := hI w i p q x.1 v z (π x).1 v' z' hi hp hq hip hiq hpq x.2 a4 a5 (π x).2 b4 b5 hx
        a1 a2 a3 b1 b2
      apply Subtype.ext
      have hz : z' ≠ i := by rintro rfl; exact f3.2 b5
      exact hG.uniq hz b3.symm (π (π x)).2.symm h.symm x.2.symm
  have hfix : Fintype.card (Function.fixedPoints π) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨⟨w, hi.symm⟩, hw⟩, ?_⟩
    rintro ⟨x, hx⟩
    apply Subtype.ext; apply Subtype.ext
    by_contra hxw
    obtain ⟨v, z, a1, a2, a3, _⟩ := hstep x hxw
    rw [show π x = x from hx] at a3
    exact hG.tri a1 a2 a3
  have hcard : Fintype.card (Nb G i) = k := by
    have := Fintype.card_congr (hG.fr i); simpa using this.symm
  show hG.sg π = _
  rw [sg_perm, sign_of_pow_two_eq_one h2, hfix, hcard, hk]
  congr 1; omega

/-- **Lemma 3.1.** `s(p,q) = ε g_w(p) g_w(q)`. -/
theorem factor (hI : Involutional G) {n : ℕ} (hk : k = 2 * n + 1) {w p q : V}
    (hp : G.Adj w p) (hq : G.Adj w q) (hpq : p ≠ q) :
    hG.s p q = (-1) ^ n * hG.g w p * hG.g w q := by
  -- compare `g_w(p)` and `g_w(q)` term by term
  have h : hG.g w p * hG.g w q = (-1) ^ n * hG.s p q := by
    have e1 : ∀ a b, G.Adj w a → G.Adj w b → a ≠ b →
        hG.g w a = hG.s a b * ∏ x with G.Adj w x ∧ x ≠ a ∧ x ≠ b, hG.s a x := by
      intro a b _ hb hab
      rw [g, ← Finset.mul_prod_erase _ _ (show b ∈ _ by simpa using ⟨hb, hab.symm⟩)]
      congr 2
      ext x; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [e1 p q hp hq hpq, e1 q p hq hp hpq.symm, hG.s_symm q p]
    have e2 : (Finset.univ.filter fun x => G.Adj w x ∧ x ≠ q ∧ x ≠ p) =
        Finset.univ.filter fun x => G.Adj w x ∧ x ≠ p ∧ x ≠ q := by ext; simp; tauto
    rw [e2, mul_mul_mul_comm, Int.units_mul_self, one_mul, ← Finset.prod_mul_distrib]
    have e3 : ∀ x ∈ Finset.univ.filter (fun x => G.Adj w x ∧ x ≠ p ∧ x ≠ q),
        hG.s p x * hG.s q x = (-1) ^ n * hG.s p q := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have := hG.claw_sign hI hk hp hq hx.1 hpq hx.2.1.symm hx.2.2.symm
      rw [← this, hG.s_symm x p]
      calc _ = (hG.s p q * hG.s p q) * (hG.s p x * hG.s q x) := by
            rw [Int.units_mul_self, one_mul]
        _ = _ := by ac_rfl
    rw [Finset.prod_congr rfl e3, Finset.prod_const]
    have hc : (Finset.univ.filter fun x => G.Adj w x ∧ x ≠ p ∧ x ≠ q).card = 2 * (n - 1) + 1 := by
      have h1 : (Finset.univ.filter fun x => G.Adj w x ∧ x ≠ p ∧ x ≠ q) =
          ((G.neighborFinset w).erase p).erase q := by ext x; simp; tauto
      have hq' : q ∈ (G.neighborFinset w).erase p := by simpa using ⟨hpq.symm, hq⟩
      have h2 := Finset.card_erase_of_mem hq'
      have h3 := Finset.card_erase_of_mem (show p ∈ G.neighborFinset w by simpa using hp)
      have h4 := Finset.card_pos.2 ⟨q, hq'⟩
      rw [G.card_neighborFinset_eq_degree, hG.regular w, hk] at h3
      rw [h1, h2]; omega
    rw [hc, pow_succ, pow_mul, Int.units_sq, one_pow, one_mul]
  rw [mul_assoc, h, ← mul_assoc, Int.units_mul_self, one_mul]

/-- **Lemma 3.2.** The transports around the pentagram of a pentagon `r a u v b` have sign
product `-1`, because they compose to the transposition `(a b)`. -/
theorem pentagram (hI : Involutional G) {r a u v b : V} (ra : G.Adj r a) (au : G.Adj a u)
    (uv : G.Adj u v) (vb : G.Adj v b) (br : G.Adj b r) (hab : a ≠ b) (hur : u ≠ r) (hvr : v ≠ r) :
    hG.s r u * hG.s u b * hG.s b a * hG.s a v * hG.s v r = -1 := by
  have hub : u ≠ b := by rintro rfl; exact hG.tri ra au br
  have hav : a ≠ v := by rintro rfl; exact hG.tri ra vb br
  have f1 := hG.far hur.symm ra.symm au
  have f2 := hG.far hub uv.symm vb
  have f3 := hG.far hab.symm br.symm ra
  have f4 := hG.far hav au.symm uv
  have f5 := hG.far hvr vb.symm br
  rw [hG.s_far f1, hG.s_far f2, hG.s_far f3, hG.s_far f4, hG.s_far f5, ← sg_trans, ← sg_trans,
    ← sg_trans, ← sg_trans]
  set π : Perm (Nb G r) := (((((hG.β r u f1).trans (hG.β u b f2)).trans (hG.β b a f3)).trans
    (hG.β a v f4)).trans (hG.β v r f5)) with hπd
  have hπ : ∀ x, (π x).1 = hG.tr r (hG.tr v (hG.tr a (hG.tr b (hG.tr u x.1)))) := fun x => rfl
  have hs : π = Equiv.swap ⟨a, ra⟩ ⟨b, br.symm⟩ := by
    ext1 x
    apply Subtype.ext
    by_cases hxa : x = ⟨a, ra⟩
    · subst hxa
      rw [swap_apply_left, hπ]
      simp only [hG.tr_self au]
      rw [hG.tr_eq hab ra br.symm, hG.tr_self ra,
        hG.tr_eq hvr.symm br vb.symm, hG.tr_self br]
    · by_cases hxb : x = ⟨b, br.symm⟩
      · subst hxb
        rw [swap_apply_right, hπ]
        simp only
        rw [hG.tr_eq hub.symm vb uv.symm, hG.tr_self vb, hG.tr_eq hav.symm uv au.symm,
          hG.tr_self uv, hG.tr_eq hur au ra.symm]
      · rw [swap_apply_of_ne_of_ne hxa hxb, hπ]
        obtain ⟨x, rx⟩ := x
        have hxa : x ≠ a := fun e => hxa (Subtype.ext e)
        have hxb : x ≠ b := fun e => hxb (Subtype.ext e)
        simp only
        -- the six-cycle through `uv` and the claw `(r; a, b, x)`
        obtain ⟨z1, z2, z3⟩ := hG.tr_step br.symm rx hxb.symm vb.symm hvr
        obtain ⟨y1, y2, y3⟩ := hG.tr_step rx ra hxa z2 z3
        obtain ⟨w1, w2, w3⟩ := hG.tr_step ra br.symm hab y2 y3
        obtain ⟨t1, t2, _⟩ := hG.tr_step br.symm rx hxb.symm w2 w3
        set z := hG.tr x v
        set u' := hG.tr a z
        set v' := hG.tr b u'
        set z' := hG.tr x v'
        have hzu := hI r a b x u v z u' v' z' ra br.symm rx hab hxa.symm hxb.symm au vb.symm z2 y2
          w2 t2 hur uv z1.symm y1.symm w1.symm t1.symm
        have n1 : x ≠ u := by rintro rfl; exact hG.tri ra au rx.symm
        have n2 : z' ≠ b := by rintro e; rw [e] at t2; exact hG.tri rx t2 br
        have n3 : v' ≠ a := by rintro e; rw [e] at w2; exact hG.tri ra w2.symm br
        have n4 : u' ≠ v := by rintro e; rw [e] at y2; exact hG.tri ra y2 (by
          exact absurd (hG.uniq hur.symm ra.symm au (by exact ra.symm) au) (fun _ => by
            exact (hG.tri au uv y2.symm).elim))
        have n5 : z ≠ r := z3
        rw [hG.tr_eq n1 t2.symm hzu, hG.tr_eq n2 t1.symm w2.symm, hG.tr_eq n3 w1.symm y2.symm,
          hG.tr_eq n4 y1.symm z1, hG.tr_eq n5 z2 rx.symm]
  rw [sg_perm, hs, sign_swap (by intro e; exact hab (congrArg Subtype.val e))]

/-- A Moore graph of degree at least three contains a pentagon. -/
theorem exists_pentagon [Nonempty V] (h3 : 3 ≤ k) : ∃ r a u v b, G.Adj r a ∧ G.Adj a u ∧
    G.Adj u v ∧ G.Adj v b ∧ G.Adj b r ∧ a ≠ b ∧ u ≠ r ∧ v ≠ r := by
  obtain ⟨r⟩ := ‹Nonempty V›
  have hd : ∀ w, 1 < (G.neighborFinset w).card := fun w => by
    rw [G.card_neighborFinset_eq_degree, hG.regular w]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (hd r)
  obtain ⟨u, hu, hur⟩ := Finset.exists_mem_ne (hd a) r
  rw [G.mem_neighborFinset] at ha hb hu
  have hub : Far G u b := by
    constructor
    · rintro rfl; exact hG.tri ha hu hb.symm
    · intro e; exact hur (hG.uniq hab hu.symm e ha hb)
  have hv := hG.cn_spec hub
  exact ⟨r, a, u, hG.cn u b, b, ha, hu, hv.1.symm, hv.2, hb.symm, hab, hur, fun e =>
    hG.tri ha hu (by rw [← e]; exact hv.1.symm)⟩

/-- **Theorem 1.1**, for graphs whose return maps are involutions. Only one pentagon is used. -/
theorem mod_four [Nonempty V] (hI : Involutional G) (hk : Odd k) (h3 : 3 ≤ k) : k % 4 = 3 := by
  obtain ⟨n, hn⟩ := hk
  obtain ⟨r, a, u, v, b, ra, au, uv, vb, br, hab, hur, hvr⟩ := hG.exists_pentagon h3
  have hub : u ≠ b := by rintro rfl; exact hG.tri ra au br
  have hav : a ≠ v := by rintro rfl; exact hG.tri ra vb br
  have h := hG.pentagram hI ra au uv vb br hab hur hvr
  rw [hG.factor hI hn ra.symm au hur.symm, hG.factor hI hn uv.symm vb hub,
    hG.factor hI hn br.symm ra hab.symm, hG.factor hI hn au.symm uv hav,
    hG.factor hI hn vb.symm br hvr] at h
  have h1 := hG.shared hn (hI _ _) ra
  have h2 := hG.shared hn (hI _ _) au
  have h3' := hG.shared hn (hI _ _) uv
  have h4 := hG.shared hn (hI _ _) vb
  have h5 := hG.shared hn (hI _ _) br
  have hε : ((-1 : ℤˣ) ^ n) = -1 := by
    refine Eq.trans ?_ h
    have sq1 : ∀ x : ℤˣ, x * x = 1 := Int.units_mul_self
    calc ((-1 : ℤˣ) ^ n) = ((-1) ^ n * (-1) ^ n) * ((-1) ^ n * (-1) ^ n) * (-1) ^ n *
          ((hG.q r * hG.q r) * (hG.q a * hG.q a) * (hG.q u * hG.q u) * (hG.q v * hG.q v) *
          (hG.q b * hG.q b)) := by simp only [sq1, one_mul, mul_one]
      _ = ((-1) ^ n * (-1) ^ n) * ((-1) ^ n * (-1) ^ n) * (-1) ^ n *
          ((hG.q r * hG.q a) * (hG.q a * hG.q u) * (hG.q u * hG.q v) * (hG.q v * hG.q b) *
          (hG.q b * hG.q r)) := by ac_rfl
      _ = _ := by rw [← h1, ← h2, ← h3', ← h4, ← h5]; ac_rfl
  have hodd : Odd n := by
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow] at hε; exact absurd hε (by decide)
    · exact h
  obtain ⟨m, hm⟩ := hodd
  omega

end Moore

/-! ## The usual definition of a Moore graph -/

/-- A `k`-regular graph on `k² + 1` vertices with girth at least five is a Moore graph in the
working form. -/
theorem Moore.of_girth (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = k ^ 2 + 1)
    (hgirth : 5 ≤ G.egirth) : Moore G k := by
  have tri : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := by
    intro x y z xy yz zx
    have hc : (SimpleGraph.Walk.cons xy (.cons yz (.cons zx .nil))).IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      have := xy.ne; have := yz.ne; have := zx.ne
      simp_all [eq_comm]
    have := hgirth.trans hc.egirth_le_length
    simp at this; exact absurd this (by decide)
  have uniq : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := by
    intro p q w w' hpq h1 h2 h3 h4
    by_contra hw
    have hc : (SimpleGraph.Walk.cons h1 (.cons h3.symm (.cons h4 (.cons h2.symm .nil)))).IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne
      simp_all [eq_comm]
    have := hgirth.trans hc.egirth_le_length
    simp at this; exact absurd this (by decide)
  refine ⟨hreg, tri, ?_, uniq⟩
  intro p q hpq hadj
  let S := (G.neighborFinset p).sigma (fun w => (G.neighborFinset w).erase p)
  have hS : S.card = k * (k - 1) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => k - 1)]
    · rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg p, smul_eq_mul]
    · intro w hw
      rw [Finset.card_erase_of_mem (by simpa using (G.mem_neighborFinset _ _ |>.1 hw).symm),
        G.card_neighborFinset_eq_degree, hreg w]
  let T := Finset.univ \ insert p (G.neighborFinset p)
  have hT : T.card = k * (k - 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree, hreg p]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; rw [Nat.sub_eq_iff_eq_add] <;> nlinarith
  have hmap : ∀ t ∈ S, t.2 ∈ T := by
    rintro ⟨w, x⟩ h
    simp only [S, Finset.mem_sigma, Finset.mem_erase, G.mem_neighborFinset] at h
    simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      G.mem_neighborFinset, not_or]
    exact ⟨h.2.1, fun e => tri h.1 h.2.2 e.symm⟩
  have hinj : Set.InjOn (fun t : (_ : V) × V => t.2) S := by
    rintro ⟨w, x⟩ h ⟨w', x'⟩ h' (rfl : x = x')
    simp only [S, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_erase,
      G.mem_neighborFinset] at h h'
    obtain rfl := uniq h.2.1.symm h.1.symm h.2.2 h'.1.symm h'.2.2
    rfl
  have hsurj := Finset.surjOn_of_injOn_of_card_le _ hmap hinj (by rw [hS, hT])
  have hq : q ∈ T := by simp [T, hpq.symm, hadj]
  obtain ⟨⟨w, x⟩, hx, rfl⟩ := hsurj hq
  simp only [S, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_erase,
      G.mem_neighborFinset] at hx
  exact ⟨w, hx.1.symm, hx.2.2⟩

/-- **Theorem 1.1.** Let `G` be a `k`-regular graph on `k² + 1` vertices with girth at least five,
`k ≥ 3` odd. If every six-cycle lies in a Petersen subgraph, then `k ≡ 3 (mod 4)`. -/
theorem theorem_1_1 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = k ^ 2 + 1) (hgirth : 5 ≤ G.egirth)
    (hodd : Odd k) (h3 : 3 ≤ k) (h : SixCyclesInPetersen G) : k % 4 = 3 := by
  have hG := Moore.of_girth hreg hcard hgirth
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  exact hG.mod_four (h.involutional hG) hodd h3

/-- The Petersen graph without one edge. -/
def petersenMinus : SimpleGraph (ZMod 5 × Bool) :=
  petersen.deleteEdges {s((0, false), (1, false))}

instance : DecidableRel petersenMinus.Adj := fun x y =>
  decidable_of_iff (petersen.Adj x y ∧ s(x, y) ≠ s((0, false), (1, false))) (by
    simp [petersenMinus, SimpleGraph.deleteEdges_adj])

theorem petersenMinus_far : ∀ x y, x ≠ y → ¬ petersenMinus.Adj x y →
    s(x, y) = s((0, false), (1, false)) ∨
    (∃ w, petersenMinus.Adj w x ∧ petersenMinus.Adj w y) ∨
    (∃ p q, petersenMinus.Adj x p ∧ petersenMinus.Adj p q ∧ petersenMinus.Adj q y ∧
      x ≠ q ∧ p ≠ y) := by decide +kernel

/-- Proposition 2.4, (3) ⇒ (1). -/
theorem Moore.exists_petersenMinus (hG : Moore G k) (h : ¬ Involutional G) :
    Nonempty (petersenMinus ↪g G) := by
  unfold Involutional InvolutiveAt at h
  push Not at h
  obtain ⟨r, a, b, c, u, v, z, u', v', z', ra, rb, rc, ab, ac, bc, au, bv, cz, au', bv', cz', ur,
    uv, vz, zu', u'v', v'z', hne⟩ := h
  let f : ZMod 5 × Bool → V := fun x =>
    (if x.2 then ![v, v', z, b, u'] else ![u, z', c, r, a]) x.1
  have hadj : ∀ x y, petersenMinus.Adj x y → G.Adj (f x) (f y) := by
    rintro ⟨i, e⟩ ⟨j, e'⟩ hij
    have S := @SimpleGraph.Adj.symm _ G
    fin_cases i <;> fin_cases j <;> cases e <;> cases e' <;>
      first
      | exact absurd hij (by decide)
      | (simp [f]; first | assumption | (apply SimpleGraph.Adj.symm; assumption))
  have hinj : Function.Injective f := by
    have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
    have Q : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' :=
      hG.uniq
    have S := @SimpleGraph.Adj.symm _ G
    have I := @SimpleGraph.irrefl _ G
    have h1 : [v, v', z, b, u', u, z', c, r, a].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        intro e <;> subst e <;> grind
    let idx : ZMod 5 × Bool → Fin 10 := fun x =>
      (if x.2 then ![0, 1, 2, 3, 4] else ![5, 6, 7, 8, 9]) x.1
    have hidx : Function.Injective idx := by decide
    have hf : ∀ x, f x = [v, v', z, b, u', u, z', c, r, a].get (idx x) := by
      rintro ⟨i, e⟩
      fin_cases i <;> cases e <;> rfl
    intro x y hxy
    rw [hf, hf] at hxy
    exact hidx (List.nodup_iff_injective_get.1 h1 hxy)
  refine ⟨⟨⟨f, hinj⟩, ?_⟩⟩
  intro x y
  refine ⟨fun hxy => ?_, hadj x y⟩
  by_contra hn
  change G.Adj (f x) (f y) at hxy
  rcases petersenMinus_far x y (by rintro rfl; exact G.irrefl hxy) hn with h | ⟨w, h1, h2⟩ |
    ⟨p, q, h1, h2, h3, h4, h5⟩
  · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne hxy.symm
    · exact hne hxy
  · exact hG.tri (hadj _ _ h1) hxy (hadj _ _ h2).symm
  · exact h5 (hinj (hG.uniq (hinj.ne h4) (hadj _ _ h1).symm (hadj _ _ h2) hxy.symm (hadj _ _ h3).symm))

/-- **Corollary 1.2.** A Moore graph of degree 57 contains a six-cycle that lies in no Petersen
subgraph, and contains the Petersen graph minus an edge as an induced subgraph. -/
theorem corollary_1_2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1) (hgirth : 5 ≤ G.egirth) :
    ¬ SixCyclesInPetersen G ∧ Nonempty (petersenMinus ↪g G) := by
  have hG := Moore.of_girth hreg hcard hgirth
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hI : ¬ Involutional G := fun hI =>
    absurd (hG.mod_four hI (by decide) (by decide)) (by decide)
  exact ⟨fun h => hI (h.involutional hG), hG.exists_petersenMinus hI⟩

end PetersenParity
