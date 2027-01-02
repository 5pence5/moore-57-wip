import MetricDimension.Nested

/-! The strategy for elementary abelian 2-groups, as a table of 66 states. A state says for each direction and
each of four classes if the target can have a line there: no (`0`), in a nested set (`1`), or anywhere (`2`),
and gives the class of a named line in each direction (`7`: no named line). The last state is the start. -/

open Finset

namespace MetricDimension

def sK : List ℕ := [2099200, 2097280, 2176, 8224, 263170, 1052674, 4210690, 65794, 262660, 1049104, 4194880, 66049, 132100, 135184, 147520, 131329, 8392708, 394752, 1184256, 4342272, 592128, 1579008, 4737024, 2171136, 2368512, 6316032, 8487168, 8684544, 9474048, 393222, 1179666, 4325442, 589833, 1572888, 4718664, 2162721, 2359332, 6291552, 8454273, 8650884, 9437328, 1542, 4626, 16962, 2313, 6168, 18504, 8481, 9252, 24672, 33153, 33924, 37008, 4195396, 82180, 4260112, 4199488, 65860, 65872, 332052, 332052, 5260353, 5260353, 6310017, 8421378, 0]
def sN : List ℕ := [507, 463, 191, 63, 79, 151, 223, 7, 121, 186, 251, 56, 457, 466, 475, 448, 465, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 7, 184, 456, 122, 207, 159, 216, 139, 65, 18, 511, 216, 511]
def sM : List ℕ := [64936, 222957, 187604, 22440, 22440, 113472, 234452, 62568, 22242, 167313, 222912, 63636, 70646, 235392, 160444, 82914, 167313, 85194, 167109, 247941, 1782, 167313, 248273, 1773, 84153, 248266, 3501, 85229, 164854, 70332, 140244, 209556, 1977, 140997, 210821, 3501, 72138, 210856, 2553, 70646, 141052, 23784, 44244, 62568, 2553, 43860, 64913, 1977, 22242, 63673, 2526, 22268, 44269, 211796, 1977, 1977, 209556, 2553, 2526, 235392, 235392, 211796, 64936, 43516, 72188, 246417]
def sX : List ℕ := [66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66666666666666666666666666666666, 66046666666666666666666666666666, 66056666666666666666666666666666, 66066666666666666666666666666666, 66076666666666666666666666666666, 66056666666666666666666666666666, 66066666666666666666666666666666, 66076666666666666666666666666666, 66046666666666666666666666666666, 66066666666666666666666666666666, 66076666666666666666666666666666, 66046666666666666666666666666666, 66056666666666666666666666666666, 66086666666666666666666666666666, 66096666666666666666666666666666, 66106666666666666666666666666666, 66116666666666666666666666666666, 66096666666666666666666666666666, 66106666666666666666666666666666, 66116666666666666666666666666666, 66086666666666666666666666666666, 66106666666666666666666666666666, 66116666666666666666666666666666, 66086666666666666666666666666666, 66096666666666666666666666666666, 66126666666666666666666666666666, 66136666666666666666666666666666, 66146666666666666666666666666666, 66156666666666666666666666666666, 66136666666666666666666666666666, 66146666666666666666666666666666, 66156666666666666666666666666666, 66126666666666666666666666666666, 66146666666666666666666666666666, 66156666666666666666666666666666, 66126666666666666666666666666666, 66136666666666666666666666666666, 66106666666666036666666666666666, 66076666660266666666666666666666, 66076666666666666666016666666666, 66106666666666666666666666666666, 66076666666666666666666666666666, 66076666666666666666666666666666, 66165653666666666666666666666666, 66165653660266666666016600666666, 66105855666666666666666666666666, 66145754666666666666666666666666, 66666059666666666666666666666666, 66666659666666666666666666666666, 63646261660266666666016600666666]

/-- What is known about the lines in class `r` in direction `d`. -/
def kn (k : ℕ) (d : Fin 3) (r : E4) : ℕ := sK.getD k 0 / 4 ^ (4 * d.val + Fin.val (n := 4) r) % 4
/-- The class of the named line. -/
def nm (k : ℕ) (d : Fin 3) (r : E4) : Bool := sN.getD k 0 / 8 ^ d.val % 8 == Fin.val (n := 4) r
/-- The types of probes. -/
def ty (k : ℕ) : Fin 3 → Fin 3 → E4 := dig (sM.getD k 0)
/-- The next state after answer `a`; `66` if the round was good. -/
def nx (k a : ℕ) : ℕ := sX.getD k 0 / 100 ^ a % 100

/-- Lines that can stay without probe. -/
def fr (k : ℕ) (d : Fin 3) (r : E4) : Bool := r ≠ ty k 0 d && r ≠ ty k 1 d
/-- Lines without probe. -/
def fu (k : ℕ) (d : Fin 3) (r : E4) : Bool := fr k d r && r ≠ ty k 2 d
/-- A target with one line that is hit, in direction `d` and class `a`. -/
def cnd (k : ℕ) (n : Bool) (d : Fin 3) (a b : E4) : Bool :=
  fr k (d + 1) b && fr k (d + 2) (a + b) && (k == 65 || kn k d a != 0 || n && nm k d a)
def fl (k : ℕ) (d : Fin 3) (a b : E4) : Bool := fu k (d + 1) b && fu k (d + 2) (a + b)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

theorem t_move : ∀ k : Fin 66, IsMove (sM.getD k 0) := by decide +kernel

theorem t_legal : ∀ k : Fin 65, (∀ d r, kn k d r ≠ 0 → fu k d r = false ∧ (r = ty k 2 d → kn k d r = 1)) := by decide +kernel

theorem t_free : ∀ k : Fin 65, ∃ o, kn k o (ty k 2 o) = 0 := by decide +kernel

theorem t_zero : nx 65 15 < 65 ∧ ∀ a b, fr 65 0 a → fr 65 1 b → fr 65 2 (a + b) → ∀ d : Fin 3,
    kn (nx 65 15) d (![a, b, a + b] d) = 2 ∨ kn (nx 65 15) d (![a, b, a + b] d) = 1 ∧ ![a, b, a + b] d = ty 65 2 d := by
  decide +kernel

/-- After an answer on a heavy line. -/
theorem t_heavy : ∀ k : Fin 66, ∀ d : Fin 3, ∀ a : E4,
    (nx k (4 * d.val + Fin.val (n := 4) a) = 66 ∧ ∀ b b', cnd k true d a b → cnd k true d a b' → b = b' ∧ fl k d a b = false) ∨
    (nx k (4 * d.val + Fin.val (n := 4) a) < k ∧ ∀ b, cnd k true d a b → nm (nx k (4 * d.val + Fin.val (n := 4) a)) d a ∧
      (kn (nx k (4 * d.val + Fin.val (n := 4) a)) (d + 1) b = 2 ∨
        kn (nx k (4 * d.val + Fin.val (n := 4) a)) (d + 1) b = 1 ∧ fl k d a b = false) ∧
      (kn (nx k (4 * d.val + Fin.val (n := 4) a)) (d + 2) (a + b) = 2 ∨
        kn (nx k (4 * d.val + Fin.val (n := 4) a)) (d + 2) (a + b) = 1 ∧ fl k d a b = false)) := by
  decide +kernel

/-- After an answer on a line with one probe. -/
theorem t_light : ∀ k : Fin 66, ∀ i : Fin 3,
    (nx k (12 + i.val) = 66 ∧ ∀ d b d' b', cnd k false d (ty k i d) b → cnd k false d' (ty k i d') b' →
      d = d' ∧ b = b' ∧ fl k d (ty k i d) b = false) ∨
    (nx k (12 + i.val) < k ∧ ∀ d b, cnd k false d (ty k i d) b → nm (nx k (12 + i.val)) d (ty k i d) ∧
      (kn (nx k (12 + i.val)) (d + 1) b = 2 ∨ kn (nx k (12 + i.val)) (d + 1) b = 1 ∧ fl k d (ty k i d) b = false ∧
        ∀ b', cnd k false (d + 2) (ty k i (d + 2)) b' → ty k i (d + 2) + b' ≠ b) ∧
      (kn (nx k (12 + i.val)) (d + 2) (ty k i d + b) = 2 ∨ kn (nx k (12 + i.val)) (d + 2) (ty k i d + b) = 1 ∧
        fl k d (ty k i d) b = false ∧ ∀ b', cnd k false (d + 1) (ty k i (d + 1)) b' → b' ≠ ty k i d + b)) := by
  decide +kernel

/-- The states with which a level begins. -/
theorem t_entry : ∀ d : Fin 3, ∀ a b : E4, a ≠ b → ∃ k : Fin 65, nm k d 0 ∧ kn k (d + 1) a = 2 ∧ kn k (d + 2) a = 2 ∧
    kn k (d + 1) b = 1 ∧ kn k (d + 2) b = 1 := by decide +kernel

def cv (i : ℕ) : ℕ := [126528, 43860, 247522, 164854, 163392, 211796, 22242, 70646, 161664, 73128, 247493, 44269, 235968, 141052, 64913, 82605].getD i 0

/-- The full class is neither `a` nor `b`, and the third type has not class `a`. -/
def apart (c : ℕ) (d : Fin 3) (a b : E4) : Bool :=
  (a = dig c 0 d || a = dig c 1 d) && (b = dig c 0 d || b = dig c 1 d || b = dig c 2 d)

theorem t_cover : ∀ o : Fin 3, ∀ a b a' b' : E4, a ≠ b → a' ≠ b' → ∃ i : Fin 16,
    IsMove (cv i) ∧ apart (cv i) (o + 1) a b ∧ apart (cv i) (o + 2) a' b' := by decide +kernel

end MetricDimension
