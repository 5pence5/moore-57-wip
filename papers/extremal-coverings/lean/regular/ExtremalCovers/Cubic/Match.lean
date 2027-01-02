import ExtremalCovers.Cubic.Named
import ExtremalCovers.Cubic.D2_2
import ExtremalCovers.Cubic.D2_3
import ExtremalCovers.Cubic.D3_2
import ExtremalCovers.Cubic.D3_3
import ExtremalCovers.Cubic.D4_2
import ExtremalCovers.Cubic.D4_3

/-! The final states of the searches are the named coverings. -/

set_option maxRecDepth 100000

namespace ExtremalCovers.Cubic

def adj2 (f : ℕ → ℕ → Bool) (i j : ℕ) : Bool := i != j && (f i j || f j i)

/-- `t` and `u` translate the named covering `X` into the state `s` -/
def matchB (X : Item) (s : St) (t : List ℕ) (u : List (ℕ × ℕ)) : Bool :=
  s.length == X.n && (List.range X.n).all (fun a => (ports s a).length == 3) && t.length == X.n && u.length == X.N &&
  decide t.Nodup && decide u.Nodup && t.all (· < X.n) && u.all (fun x => decide (x.1 < X.n) && decide (x.2 < X.r)) &&
  (List.range X.n).all (fun a => t.contains a && (List.range X.r).all fun i => u.contains (a, i)) &&
  (List.range X.n).all (fun k => (List.range X.n).all fun l => adj2 X.g k l == adjB s (app t k) (app t l)) &&
  (List.range X.N).all (fun k => decide (X.P.getD k 0 < X.n) && app t (X.P.getD k 0) == (u.getD k (0, 0)).1 &&
    (List.range X.N).all fun l => adj2 X.h k l ==
      (ports s (u.getD k (0, 0)).1).any fun e => e.1 == (u.getD l (0, 0)).1 && app e.2 (u.getD k (0, 0)).2 == (u.getD l (0, 0)).2)

theorem match_Q3_mobiusKantor : matchB Q3_mobiusKantor s2_2_1 [0, 1, 4, 2, 6, 7, 5, 3]
  [(0, 1), (1, 1), (5, 1), (7, 0), (4, 0), (2, 1), (6, 1), (3, 0), (0, 0), (1, 0), (5, 0), (7, 1), (4, 1), (2, 0), (6, 0), (3, 1)] = true := by decide +kernel

theorem match_K33_pappus : matchB K33_pappus s2_3_3 [0, 1, 4, 2, 5, 3]
  [(0, 1), (1, 1), (5, 1), (2, 0), (4, 2), (3, 1), (5, 0), (2, 2), (4, 1), (3, 0), (0, 0), (1, 0), (4, 0), (3, 2), (0, 2), (1, 2), (5, 2), (2, 1)] = true := by decide +kernel

theorem match_petersen_dodecahedron : matchB petersen_dodecahedron s3_2_0 [0, 1, 4, 7, 2, 3, 5, 8, 9, 6]
  [(4, 0), (1, 0), (5, 0), (9, 1), (3, 1), (8, 1), (6, 0), (2, 0), (0, 0), (3, 0), (8, 0), (6, 1), (5, 1), (9, 0), (7, 0), (4, 1), (1, 1), (0, 1), (2, 1), (7, 1)] = true := by decide +kernel

theorem match_desargues_f40 : matchB desargues_f40 s3_2_7 [0, 1, 5, 13, 9, 3, 8, 14, 18, 15, 7, 11, 16, 19, 17, 12, 4, 10, 6, 2]
  [(4, 0), (1, 0), (0, 0), (2, 0), (6, 0), (14, 0), (18, 0), (15, 1), (7, 1), (11, 0), (5, 0), (13, 0), (9, 1), (3, 1), (8, 1), (12, 0), (17, 0), (19, 1), (16, 1), (10, 1), (4, 1), (1, 1), (0, 1), (2, 1), (6, 1), (14, 1), (18, 1), (15, 0), (7, 0), (11, 1), (5, 1), (13, 1), (9, 0), (3, 0), (8, 0), (12, 1), (17, 1), (19, 0), (16, 0), (10, 0)] = true := by decide +kernel

theorem match_f40_f80 : matchB f40_f80 s4_2_18 [0, 1, 4, 11, 28, 21, 30, 35, 23, 12, 5, 13, 29, 20, 9, 3, 8, 18, 31, 36, 39, 38, 25, 15, 6, 14, 24, 27, 26, 16, 34, 19, 32, 10, 22, 37, 33, 17, 7, 2]
  [(4, 0), (1, 0), (0, 0), (3, 0), (9, 0), (21, 0), (30, 1), (17, 1), (33, 0), (13, 0), (5, 0), (12, 0), (31, 0), (36, 0), (28, 0), (11, 1), (26, 1), (27, 0), (29, 0), (20, 1), (25, 1), (38, 1), (39, 0), (37, 0), (22, 0), (14, 1), (24, 0), (18, 0), (8, 0), (19, 0), (34, 1), (16, 1), (7, 1), (2, 1), (6, 1), (15, 1), (23, 0), (35, 1), (32, 1), (10, 1), (4, 1), (1, 1), (0, 1), (3, 1), (9, 1), (21, 1), (30, 0), (17, 0), (33, 1), (13, 1), (5, 1), (12, 1), (31, 1), (36, 1), (28, 1), (11, 0), (26, 0), (27, 1), (29, 1), (20, 0), (25, 0), (38, 0), (39, 1), (37, 1), (22, 1), (14, 0), (24, 1), (18, 1), (8, 1), (19, 1), (34, 0), (16, 0), (7, 0), (2, 0), (6, 0), (15, 0), (23, 1), (35, 0), (32, 0), (10, 0)] = true := by decide +kernel

theorem match_tutte_foster : matchB tutte_foster s4_3_13 [0, 1, 4, 11, 26, 17, 27, 18, 22, 10, 28, 21, 9, 20, 24, 14, 6, 2, 7, 16, 25, 12, 5, 13, 29, 15, 23, 19, 8, 3]
  [(4, 0), (10, 0), (22, 0), (14, 1), (24, 2), (20, 0), (9, 0), (3, 0), (8, 0), (18, 0), (27, 2), (13, 2), (5, 2), (12, 2), (25, 0), (19, 1), (23, 0), (11, 0), (26, 1), (17, 1), (7, 1), (16, 1), (28, 2), (21, 0), (29, 1), (15, 2), (6, 2), (2, 2), (0, 2), (1, 2), (4, 2), (10, 2), (22, 2), (14, 0), (24, 1), (20, 2), (9, 2), (3, 2), (8, 2), (18, 2), (27, 1), (13, 1), (5, 1), (12, 1), (25, 2), (19, 0), (23, 2), (11, 2), (26, 0), (17, 0), (7, 0), (16, 0), (28, 1), (21, 2), (29, 0), (15, 1), (6, 1), (2, 1), (0, 1), (1, 1), (4, 1), (10, 1), (22, 1), (14, 2), (24, 0), (20, 1), (9, 1), (3, 1), (8, 1), (18, 1), (27, 0), (13, 0), (5, 0), (12, 0), (25, 1), (19, 2), (23, 1), (11, 1), (26, 2), (17, 2), (7, 2), (16, 2), (28, 0), (21, 1), (29, 2), (15, 0), (6, 0), (2, 0), (0, 0), (1, 0)] = true := by decide +kernel

end ExtremalCovers.Cubic
