import MooreWindows.TwoWalks
import MooreWindows.Spread
import MooreWindows.Strands

/-!
# A lap seldom closes after one round

Follow at least 28 branches in a random order from a leaf s. The chance to end next to a
given leaf w is at most 0.0471. Walk 14 steps from s and the other steps backwards
from w. Both ends are spread out, because two such walks rarely meet, and
two spread-out families have about 1/56 of all possible edges between them.
-/
namespace MooreWindows.Short
open Finset Laps
open MooreWindows.Short.Ring
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V) (r : V)

/-- The leaves of several branches. -/
def leaves (S : Finset Branch) : Finset V := (S ×ˢ (univ : Finset (Fin 56))).image (G.leaf r)

theorem mem_leaves {S : Finset Branch} {x : Label} : G.leaf r x ∈ leaves G r S ↔ x.1 ∈ S := by
  unfold leaves
  rw [mem_image]
  constructor
  · rintro ⟨y,hy,e⟩
    rw [← G.leaf_injective r e]
    exact (mem_product.mp hy).1
  · intro h; exact ⟨x,mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩

theorem card_leaves (S : Finset Branch) : #(leaves G r S) = 56 * #S := by
  unfold leaves
  rw [card_image_of_injective _ (G.leaf_injective r),card_product,card_univ,Fintype.card_fin,mul_comm]

/-- A leaf has one neighbour in each other branch. -/
theorem d_leaves {S : Finset Branch} {x : Label} (hx : x.1 ∉ S) : G.d (leaves G r S) (G.leaf r x) = #S := by
  unfold Moore.d
  have e : G.N (G.leaf r x) ∩ leaves G r S = S.image fun i => G.leaf r (move (G.fibres r) x i) := by
    ext v
    rw [mem_inter,mem_image]
    constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h2
      exact ⟨y.1,(mem_product.mp hy).1,congrArg _ (matchAt (G.fibres r) h1)⟩
    · rintro ⟨i,hi,rfl⟩
      refine ⟨Laps.step (G.fibres r) (fun h => hx (h ▸ hi)),(mem_leaves G r).mpr ?_⟩
      rwa [Laps.branch]
  rw [e,card_image_of_injective]
  intro i j h
  have := congrArg Prod.fst (G.leaf_injective r h)
  rwa [Laps.branch,Laps.branch] at this

private theorem ends_in {S : Finset Branch} (hS : 0 < #S) (s : Label) {l : List Branch} (hl : l ∈ orders S) :
    (walk (G.fibres r) s l).1 ∈ S := by
  have h : l ≠ [] := by rintro rfl; have := order_length hl; simp at this; omega
  rw [last_pos (G.fibres r) s l h]
  exact (order_mem hl).mp (List.getLast_mem h)

private theorem complement (R : Finset Branch) {j : ℕ} (hj : j ≤ #R) (f : Finset Branch → ℚ) :
    ∑ S ∈ R.powersetCard j, f (R \ S) = ∑ S ∈ R.powersetCard (#R - j), f S := by
  refine sum_bij' (fun S _ => R \ S) (fun S _ => R \ S) ?_ ?_ ?_ ?_ ?_
  · intro S h
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset h1,h2]⟩
  · intro S h
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset h1,h2]; omega⟩
  · intro S h; exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · intro S h; exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · intros; rfl

theorem cap28 : Cap (G.fibres r) 28 (471/10000) := by
  classical
  intro R hR s w hs hw
  obtain ⟨b,hb⟩ : ∃ b, #R = 14 + b := ⟨#R-14,by omega⟩
  have b14 : 14 ≤ b := by omega
  have b0 : (14:ℚ) ≤ b := by exact_mod_cast b14
  let N : ℚ := (Nat.factorial 14 : ℚ)
  let M : ℚ := (b.factorial : ℚ)
  have N0 : 0 < N := by positivity
  have M0 : 0 < M := by positivity
  rw [cutSum R (show 14 ≤ #R by omega)]
  have term : ∀ S ∈ R.powersetCard 14, ∑ l ∈ orders S, ∑ k ∈ orders (R \ S),
      ind ((G.fibres r).adj (walk (G.fibres r) s (l ++ k.reverse)) w) ≤
      N * M * (1/56 - 15/4 * (1/784 + 1/(56*b))) +
        15/4 * (M / N * meet (G.fibres r) s S + N / M * meet (G.fibres r) w (R \ S)) := by
    intro S hS
    obtain ⟨SR,cS⟩ := mem_powersetCard.mp hS
    have cT : #(R \ S) = b := by rw [card_sdiff_of_subset SR,cS,hb]; omega
    have dis : Disjoint (leaves G r S) (leaves G r (R \ S)) := by
      rw [disjoint_left]
      intro v h1 h2
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
      exact (mem_sdiff.mp ((mem_leaves G r).mp h2)).2 (mem_product.mp hx).1
    have h := G.pairs (orders S) (fun l => G.leaf r (walk (G.fibres r) s l)) (orders (R \ S))
      (fun l => G.leaf r (walk (G.fibres r) w l)) (P := leaves G r S) (Q := leaves G r (R \ S))
      (p := 14) (q := b) (by omega) (by omega) (by rw [card_leaves,cS]) (by rw [card_leaves,cT]) dis
      (fun l hl => (mem_leaves G r).mpr (ends_in G r (by omega) s hl))
      (fun l hl => (mem_leaves G r).mpr (ends_in G r (by omega) w hl))
      (by
        intro v hv
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
        rw [d_leaves G r (mem_sdiff.mp (mem_product.mp hx).1).2,cS])
      (by
        intro v hv
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
        rw [d_leaves G r (fun h => (mem_sdiff.mp h).2 (mem_product.mp hx).1),cT])
      (by rw [order_size]; exact Nat.factorial_pos _) (by rw [order_size]; exact Nat.factorial_pos _)
    have same (a b : Label) : ind (G.leaf r a = G.leaf r b) = ind (a = b) := by
      by_cases h : a = b
      · simp [ind,h]
      · simp [ind,h,(G.leaf_injective r).ne h]
    simp_rw [same] at h
    rw [order_size,order_size,cS,cT] at h
    have left : ∑ l ∈ orders S, ∑ k ∈ orders (R \ S),
        ind ((G.fibres r).adj (walk (G.fibres r) s (l ++ k.reverse)) w) =
        ∑ l ∈ orders S, ∑ k ∈ orders (R \ S),
          ind (G.leaf r (walk (G.fibres r) w k) ∈ G.N (G.leaf r (walk (G.fibres r) s l))) := by
      refine sum_congr rfl fun l hl => sum_congr rfl fun k hk => ?_
      have lS := ends_in G r (by omega) s hl
      have iff := backwards (G.fibres r) (walk (G.fibres r) s l) w k (mem_orders.mp hk).1
        (fun h => (mem_sdiff.mp ((order_mem hk).mp h)).2 lS)
        (fun h => hw (mem_sdiff.mp ((order_mem hk).mp h)).1)
      rw [concat,iff]
      rfl
    rw [left]
    refine h.trans (le_of_eq ?_)
    change N * M * (1/56 + 15/4 * (meet (G.fibres r) s S / N^2 - 1/(56*((14:ℕ):ℚ)) +
      (meet (G.fibres r) w (R \ S) / M^2 - 1/(56*b)))) = _
    push_cast
    field_simp
    ring
  refine (sum_le_sum term).trans ?_
  rw [sum_add_distrib,sum_const,card_powersetCard,nsmul_eq_mul,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,
    complement R (show 14 ≤ #R by omega) (fun S => meet (G.fibres r) w S)]
  have r1 : Rare (G.fibres r) s R 14 _ := rare hs hR (le_refl 14) (by omega)
  have r2 : Rare (G.fibres r) w R (#R-14) _ := rare hw hR (by omega) (by omega)
  have eb : #R - 14 = b := by omega
  unfold Rare at r1 r2
  rw [eb] at r2 ⊢
  have ch : (#R).choose b = (#R).choose 14 := by rw [hb]; exact (Nat.choose_symm_add).symm
  rw [ch] at r2
  have total : ((orders R).card : ℚ) = (#R).choose 14 * (N * M) := by
    rw [order_size]
    have := Nat.choose_mul_factorial_mul_factorial (show 14 ≤ #R by omega)
    rw [eb] at this
    rw [← this]; push_cast; ring
  rw [total]
  let C : ℚ := (#R).choose 14
  have C0 : 0 ≤ C := by positivity
  have h1 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ M / N by positivity)
  have h2 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ N / M by positivity)
  have e1 : M / N * (181/2500/((14:ℕ):ℚ) * (((#R).choose 14 : ℚ) * (Nat.factorial 14 : ℚ)^2)) =
      181/35000 * (C * (N * M)) := by
    change M / N * (181/2500/((14:ℕ):ℚ) * (C * N^2)) = _
    push_cast; field_simp; ring
  have e2 : N / M * (181/2500/(b:ℚ) * (((#R).choose 14 : ℚ) * (b.factorial : ℚ)^2)) =
      181/2500/b * (C * (N * M)) := by
    change N / M * (181/2500/(b:ℚ) * (C * M^2)) = _
    field_simp
  rw [e1] at h1
  rw [e2] at h2
  have inv : 1/(b:ℚ) ≤ 1/14 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have P0 : 0 ≤ C * (N * M) := by positivity
  have fin : C * (N * M * (1/56 - 15/4 * (1/784 + 1/(56*b)))) +
      15/4 * (181/35000 * (C * (N * M)) + 181/2500/b * (C * (N * M))) ≤ 471/10000 * (C * (N * M)) := by
    have e : C * (N * M * (1/56 - 15/4 * (1/784 + 1/(56*b)))) +
      15/4 * (181/35000 * (C * (N * M)) + 181/2500/b * (C * (N * M))) =
      (1/56 - 15/4 * (1/784 - 181/35000) + 15/4 * (181/2500 - 1/56) * (1/b)) * (C * (N * M)) := by
      field_simp; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ P0
    linarith
  linarith

end
end MooreWindows.Short
