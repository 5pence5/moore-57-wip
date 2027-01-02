import Mathlib

/-!
# The arithmetic of the counting test

Every inequality here is a polynomial which, after moving to variables that start at zero, has only
nonnegative coefficients. Here `n` is the number of fibres, `R + 1` their size, `c` the number of
parts, `s` the size of the cut.
-/

set_option maxHeartbeats 1000000

namespace MatchingsDRG.Numeric

/-- From the size of the parts. -/
def polyA (R n c : ℤ) : ℤ :=
  R * ((c - R) * n + c - 4) * (c - R - 1) * n - (n + c - 4) * (n - 2) * (c * (c - 1))

/-- From the inner degrees. -/
def polyU (R n c : ℤ) : ℤ := R * (c - 1) * n - R * c - c * c + 6 * c - 4

def polyB (R n c : ℤ) : ℤ :=
  polyU R n c * (polyU R n c - R * (n + c - 4)) - R * (n + c - 4) * (n - 2) * (c * (c - 1))

lemma polyA_pos_aux (p q r : ℕ) (R n c : ℤ) (hR : R = 3 + r) (hc : c = 2 * R + 3 + q)
    (hn : R * n = 2 * c - 4 + p) : 0 < polyA R n c := by
  have h1 : R ^ 2 * polyA R n c = R * ((c - R) * (R * n) + R * (c - 4)) * (c - R - 1) * (R * n)
      - ((R * n) + R * (c - 4)) * ((R * n) - 2 * R) * c * (c - 1) := by unfold polyA; ring
  have h2 : R ^ 2 * polyA R n c = p^2*q^2*r + 2*p^2*q^2 + 2*p^2*q*r^2 + 13*p^2*q*r + 16*p^2*q + p^2*r^3 + 10*p^2*r^2 + 29*p^2*r + 18*p^2 + 3*p*q^3*r + 5*p*q^3 + 11*p*q^2*r^2 + 64*p*q^2*r + 69*p*q^2 + 11*p*q*r^3 + 112*p*q*r^2 + 332*p*q*r + 241*p*q + 2*p*r^4 + 31*p*r^3 + 159*p*r^2 + 287*p*r + 81*p + 2*q^4*r + 2*q^4 + 12*q^3*r^2 + 62*q^3*r + 50*q^3 + 26*q^2*r^3 + 246*q^2*r^2 + 688*q^2*r + 484*q^2 + 24*q*r^4 + 336*q*r^3 + 1672*q*r^2 + 3402*q*r + 2218*q + 8*r^5 + 152*r^4 + 1118*r^3 + 3950*r^2 + 6614*r + 4086 := by
    rw [h1, hn, hc, hR]; ring
  have h3 : 0 < R ^ 2 * polyA R n c := by rw [h2]; positivity
  have h4 : (0:ℤ) < R ^ 2 := by rw [hR]; positivity
  exact pos_of_mul_pos_right h3 h4.le

lemma polyB_pos_big (p q r : ℕ) (R n c : ℤ) (hc : c = 16 + r) (hR : 2 * R = c - 2 + q)
    (hn : n = R + 2 + p) : 0 < polyB R n c := by
  have h2 : 16 * polyB R n c = 4*p^2*q^2*r^2 + 116*p^2*q^2*r + 840*p^2*q^2 + 8*p^2*q*r^3 + 336*p^2*q*r^2 + 4680*p^2*q*r + 21600*p^2*q + 4*p^2*r^4 + 220*p^2*r^3 + 4512*p^2*r^2 + 40864*p^2*r + 137760*p^2 + 4*p*q^3*r^2 + 116*p*q^3*r + 840*p*q^3 + 12*p*q^2*r^3 + 512*p*q^2*r^2 + 7256*p*q^2*r + 34144*p*q^2 + 12*p*q*r^4 + 652*p*q*r^3 + 13224*p*q*r^2 + 118640*p*q*r + 397184*p*q + 4*p*r^5 + 256*p*r^4 + 6472*p*r^3 + 80576*p*r^2 + 492160*p*r + 1173312*p + q^4*r^2 + 29*q^4*r + 210*q^4 + 4*q^3*r^3 + 172*q^3*r^2 + 2458*q^3*r + 11672*q^3 + 6*q^2*r^4 + 330*q^2*r^3 + 6786*q^2*r^2 + 61844*q^2*r + 210800*q^2 + 4*q*r^5 + 260*q*r^4 + 6694*q*r^3 + 85216*q*r^2 + 535480*q*r + 1325856*q + r^6 + 73*r^5 + 2172*r^4 + 33412*r^3 + 275896*r^2 + 1124064*r + 1636128 := by
    have hc' : c = 2 * R + 2 - q := by linarith
    have hr : (r : ℤ) = 2 * R + 2 - q - 16 := by linarith
    rw [hr, hn, hc']; unfold polyB polyU; ring
  have h3 : 0 < 16 * polyB R n c := by rw [h2]; positivity
  linarith

lemma polyB_pos_4 (p r : ℕ) : 0 < polyB (7 + r) (7 + r + 2 + p) 4 := by
  have : polyB (7 + r) (7 + r + 2 + p) 4 = 6*p^2*r^2 + 72*p^2*r + 210*p^2 + 12*p*r^3 + 232*p*r^2 + 1480*p*r + 3108*p + 6*r^4 + 160*r^3 + 1592*r^2 + 7008*r + 11538 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_5 (p r : ℕ) : 0 < polyB (7 + r) (7 + r + 2 + p) 5 := by
  have : polyB (7 + r) (7 + r + 2 + p) 5 = 12*p^2*r^2 + 148*p^2*r + 448*p^2 + 24*p*r^3 + 473*p*r^2 + 3041*p*r + 6342*p + 12*r^4 + 325*r^3 + 3244*r^2 + 14108*r + 22464 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_6 (p r : ℕ) : 0 < polyB (7 + r) (7 + r + 2 + p) 6 := by
  have : polyB (7 + r) (7 + r + 2 + p) 6 = 20*p^2*r^2 + 250*p^2*r + 770*p^2 + 40*p*r^3 + 796*p*r^2 + 5108*p*r + 10472*p + 20*r^4 + 546*r^3 + 5430*r^2 + 23182*r + 35478 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_7 (p r : ℕ) : 0 < polyB (7 + r) (7 + r + 2 + p) 7 := by
  have : polyB (7 + r) (7 + r + 2 + p) 7 = 30*p^2*r^2 + 378*p^2*r + 1176*p^2 + 60*p*r^3 + 1201*p*r^2 + 7663*p*r + 15372*p + 30*r^4 + 823*r^3 + 8132*r^2 + 33972*r + 49716 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_8 (p r : ℕ) : 0 < polyB (7 + r) (7 + r + 2 + p) 8 := by
  have : polyB (7 + r) (7 + r + 2 + p) 8 = 42*p^2*r^2 + 532*p^2*r + 1666*p^2 + 84*p*r^3 + 1688*p*r^2 + 10688*p*r + 20916*p + 42*r^4 + 1156*r^3 + 11332*r^2 + 46220*r + 64338 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_9 (p r : ℕ) : 0 < polyB (7 + r) (7 + r + 2 + p) 9 := by
  have : polyB (7 + r) (7 + r + 2 + p) 9 = 56*p^2*r^2 + 712*p^2*r + 2240*p^2 + 112*p*r^3 + 2257*p*r^2 + 14165*p*r + 26978*p + 56*r^4 + 1545*r^3 + 15012*r^2 + 59668*r + 78528 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_10 (p r : ℕ) : 0 < polyB (7 + r) (7 + r + 2 + p) 10 := by
  have : polyB (7 + r) (7 + r + 2 + p) 10 = 72*p^2*r^2 + 918*p^2*r + 2898*p^2 + 144*p*r^3 + 2908*p*r^2 + 18076*p*r + 33432*p + 72*r^4 + 1990*r^3 + 19154*r^2 + 74058*r + 91494 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_11 (p r : ℕ) : 0 < polyB (7 + r) (7 + r + 2 + p) 11 := by
  have : polyB (7 + r) (7 + r + 2 + p) 11 = 90*p^2*r^2 + 1150*p^2*r + 3640*p^2 + 180*p*r^3 + 3641*p*r^2 + 22403*p*r + 40152*p + 90*r^4 + 2491*r^3 + 23740*r^2 + 89132*r + 102468 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_12 (p r : ℕ) : 0 < polyB (7 + r) (7 + r + 2 + p) 12 := by
  have : polyB (7 + r) (7 + r + 2 + p) 12 = 110*p^2*r^2 + 1408*p^2*r + 4466*p^2 + 220*p*r^3 + 4456*p*r^2 + 27128*p*r + 47012*p + 110*r^4 + 3048*r^3 + 28752*r^2 + 104632*r + 110706 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_13 (p r : ℕ) : 0 < polyB (7 + r) (7 + r + 2 + p) 13 := by
  have : polyB (7 + r) (7 + r + 2 + p) 13 = 132*p^2*r^2 + 1692*p^2*r + 5376*p^2 + 264*p*r^3 + 5353*p*r^2 + 32233*p*r + 53886*p + 132*r^4 + 3661*r^3 + 34172*r^2 + 120300*r + 115488 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_14 (p r : ℕ) : 0 < polyB (7 + r) (7 + r + 2 + p) 14 := by
  have : polyB (7 + r) (7 + r + 2 + p) 14 = 156*p^2*r^2 + 2002*p^2*r + 6370*p^2 + 312*p*r^3 + 6332*p*r^2 + 37700*p*r + 60648*p + 156*r^4 + 4330*r^3 + 39982*r^2 + 135878*r + 116118 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_15 (p r : ℕ) : 0 < polyB (7 + r) (7 + r + 2 + p) 15 := by
  have : polyB (7 + r) (7 + r + 2 + p) 15 = 182*p^2*r^2 + 2338*p^2*r + 7448*p^2 + 364*p*r^3 + 7393*p*r^2 + 43511*p*r + 67172*p + 182*r^4 + 5055*r^3 + 46164*r^2 + 151108*r + 111924 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_2_4 (p : ℕ) : 0 < polyB 2 (2 + p) 4 := by
  have : polyB 2 (2 + p) 4 = 8*p + 32 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_2_5 (p : ℕ) : 0 < polyB 2 (11 + p) 5 := by
  have : polyB 2 (11 + p) 5 = 8*p^2 + 74*p + 25 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_2_6 (p : ℕ) : 0 < polyB 2 (15 + p) 6 := by
  have : polyB 2 (15 + p) 6 = 20*p^2 + 272*p + 140 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_2_7 (p : ℕ) : 0 < polyB 2 (18 + p) 7 := by
  have : polyB 2 (18 + p) 7 = 36*p^2 + 590*p + 235 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_3_4 (p : ℕ) : 0 < polyB 3 (2 + p) 4 := by
  have : polyB 3 (2 + p) 4 = 18*p^2 + 24*p + 40 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_3_5 (p : ℕ) : 0 < polyB 3 (4 + p) 5 := by
  have : polyB 3 (4 + p) 5 = 48*p^2 + 114*p + 46 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_3_6 (p : ℕ) : 0 < polyB 3 (6 + p) 6 := by
  have : polyB 3 (6 + p) 6 = 90*p^2 + 396*p + 112 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_3_7 (p : ℕ) : 0 < polyB 3 (8 + p) 7 := by
  have : polyB 3 (8 + p) 7 = 144*p^2 + 960*p + 532 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_3_8 (p : ℕ) : 0 < polyB 3 (9 + p) 8 := by
  have : polyB 3 (9 + p) 8 = 210*p^2 + 1476*p + 82 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_4_4 (p : ℕ) : 0 < polyB 4 (2 + p) 4 := by
  have : polyB 4 (2 + p) 4 = 48*p^2 + 48*p + 48 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_4_5 (p : ℕ) : 0 < polyB 4 (3 + p) 5 := by
  have : polyB 4 (3 + p) 5 = 112*p^2 + 156*p + 57 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_4_6 (p : ℕ) : 0 < polyB 4 (4 + p) 6 := by
  have : polyB 4 (4 + p) 6 = 200*p^2 + 432*p + 16 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_4_7 (p : ℕ) : 0 < polyB 4 (6 + p) 7 := by
  have : polyB 4 (6 + p) 7 = 312*p^2 + 1572*p + 1197 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_4_8 (p : ℕ) : 0 < polyB 4 (7 + p) 8 := by
  have : polyB 4 (7 + p) 8 = 448*p^2 + 2672*p + 2080 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_4_9 (p : ℕ) : 0 < polyB 4 (8 + p) 9 := by
  have : polyB 4 (8 + p) 9 = 608*p^2 + 4204*p + 3429 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_4_10 (p : ℕ) : 0 < polyB 4 (9 + p) 10 := by
  have : polyB 4 (9 + p) 10 = 792*p^2 + 6240*p + 5400 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_5_4 (p : ℕ) : 0 < polyB 5 (2 + p) 4 := by
  have : polyB 5 (2 + p) 4 = 90*p^2 + 80*p + 56 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_5_5 (p : ℕ) : 0 < polyB 5 (3 + p) 5 := by
  have : polyB 5 (3 + p) 5 = 200*p^2 + 360*p + 176 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_5_6 (p : ℕ) : 0 < polyB 5 (4 + p) 6 := by
  have : polyB 5 (4 + p) 6 = 350*p^2 + 1020*p + 576 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_5_7 (p : ℕ) : 0 < polyB 5 (5 + p) 7 := by
  have : polyB 5 (5 + p) 7 = 540*p^2 + 2210*p + 1616 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_5_8 (p : ℕ) : 0 < polyB 5 (5 + p) 8 := by
  have : polyB 5 (5 + p) 8 = 770*p^2 + 2540*p + 490 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_5_9 (p : ℕ) : 0 < polyB 5 (6 + p) 9 := by
  have : polyB 5 (6 + p) 9 = 1040*p^2 + 4700*p + 2036 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_5_10 (p : ℕ) : 0 < polyB 5 (7 + p) 10 := by
  have : polyB 5 (7 + p) 10 = 1350*p^2 + 7760*p + 5226 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_5_11 (p : ℕ) : 0 < polyB 5 (7 + p) 11 := by
  have : polyB 5 (7 + p) 11 = 1700*p^2 + 8470*p + 676 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_5_12 (p : ℕ) : 0 < polyB 5 (8 + p) 12 := by
  have : polyB 5 (8 + p) 12 = 2090*p^2 + 13000*p + 4736 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_6_4 (p : ℕ) : 0 < polyB 6 (2 + p) 4 := by
  have : polyB 6 (2 + p) 4 = 144*p^2 + 120*p + 64 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_6_5 (p : ℕ) : 0 < polyB 6 (2 + p) 5 := by
  have : polyB 6 (2 + p) 5 = 312*p^2 + 6*p + 19 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_6_6 (p : ℕ) : 0 < polyB 6 (3 + p) 6 := by
  have : polyB 6 (3 + p) 6 = 540*p^2 + 720*p + 100 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_6_7 (p : ℕ) : 0 < polyB 6 (4 + p) 7 := by
  have : polyB 6 (4 + p) 7 = 828*p^2 + 2226*p + 931 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_6_8 (p : ℕ) : 0 < polyB 6 (5 + p) 8 := by
  have : polyB 6 (5 + p) 8 = 1176*p^2 + 4776*p + 3424 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_6_9 (p : ℕ) : 0 < polyB 6 (5 + p) 9 := by
  have : polyB 6 (5 + p) 9 = 1584*p^2 + 5454*p + 1765 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_6_10 (p : ℕ) : 0 < polyB 6 (6 + p) 10 := by
  have : polyB 6 (6 + p) 10 = 2052*p^2 + 9912*p + 6640 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_6_11 (p : ℕ) : 0 < polyB 6 (6 + p) 11 := by
  have : polyB 6 (6 + p) 11 = 2580*p^2 + 10890*p + 2575 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_6_12 (p : ℕ) : 0 < polyB 6 (7 + p) 12 := by
  have : polyB 6 (7 + p) 12 = 3168*p^2 + 17784*p + 10936 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_6_13 (p : ℕ) : 0 < polyB 6 (7 + p) 13 := by
  have : polyB 6 (7 + p) 13 = 3816*p^2 + 19110*p + 2905 := by unfold polyB polyU; ring
  rw [this]; positivity

lemma polyB_pos_6_14 (p : ℕ) : 0 < polyB 6 (8 + p) 14 := by
  have : polyB 6 (8 + p) 14 = 4524*p^2 + 28968*p + 16048 := by unfold polyB polyU; ring
  rw [this]; positivity

end MatchingsDRG.Numeric