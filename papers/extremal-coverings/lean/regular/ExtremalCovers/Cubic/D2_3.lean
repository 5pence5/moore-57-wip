import ExtremalCovers.Cubic.Checker

set_option maxRecDepth 100000

namespace ExtremalCovers.Cubic

def s2_3_0 : St := [[(1,[0,1,2]),(2,[0,1,2]),(3,[0,1,2])],[(0,[0,1,2]),(3,[0,1,2])],[(0,[0,1,2]),(3,[2,0,1])],[(0,[0,1,2]),(1,[0,1,2]),(2,[1,2,0])]]
def c2_3_0 : Cert := .walk [0,1,3] 1 (.step [(.step [.stop] [(.split [.stop,.stop,.stop,.stop,.stop,.stop])] .stop),(.step [.stop,.stop] [] .stop)] [] .stop)
def s2_3_1 : St := [[(1,[0,1,2]),(2,[0,1,2]),(3,[0,1,2])],[(0,[0,1,2]),(3,[0,2,1])],[(0,[0,1,2]),(3,[1,0,2])],[(0,[0,1,2]),(1,[0,2,1]),(2,[1,0,2])]]
def c2_3_1 : Cert := .walk [0,1,3] 2 (.step [(.step [.stop] [(.split [.stop,.stop,.stop,.stop,.stop,.stop])] .stop),(.step [.stop,.stop] [] .stop)] [] .stop)
def s2_3_2 : St := [[(1,[0,1,2]),(2,[0,1,2]),(3,[0,1,2])],[(0,[0,1,2]),(3,[2,0,1])],[(0,[0,1,2]),(3,[1,2,0])],[(0,[0,1,2]),(1,[1,2,0]),(2,[2,0,1])]]
def c2_3_2 : Cert := .walk [0,1,3] 0 (.step [(.step [.stop] [(.split [.stop,.stop,.stop,.stop,.stop,.stop])] .stop),(.step [.stop,.stop] [] .stop)] [] .stop)
def s2_3_3 : St := [[(1,[0,1,2]),(2,[0,1,2]),(3,[0,1,2])],[(0,[0,1,2]),(4,[0,1,2]),(5,[0,1,2])],[(0,[0,1,2]),(4,[2,0,1]),(5,[1,2,0])],[(0,[0,1,2]),(4,[1,2,0]),(5,[2,0,1])],[(1,[0,1,2]),(2,[1,2,0]),(3,[2,0,1])],[(1,[0,1,2]),(2,[2,0,1]),(3,[1,2,0])]]
def c2_3_3 : Cert := .fin 0
def s2_3_4 : St := [[(1,[0,1,2]),(2,[0,1,2]),(3,[0,1,2])],[(0,[0,1,2]),(4,[0,1,2]),(5,[0,1,2])],[(0,[0,1,2]),(4,[2,0,1]),(5,[1,2,0])],[(0,[0,1,2]),(4,[1,2,0])],[(1,[0,1,2]),(2,[1,2,0]),(3,[2,0,1])],[(1,[0,1,2]),(2,[2,0,1])]]
def c2_3_4 : Cert := .walk [0,1,5] 2 (.step [(.step [.stop,.stop] [] .stop),(.step [.stop] [(.split [.stop,.stop,.stop,.stop,(.go 3 [0,1,2,3,4,5] [[0,1,2],[0,1,2],[0,1,2],[0,1,2],[0,1,2],[0,1,2]]),(.two 1 [0,3,5] [0,1,5])])] .stop)] [] .stop)
def s2_3_5 : St := [[(1,[0,1,2]),(2,[0,1,2]),(3,[0,1,2])],[(0,[0,1,2]),(4,[0,1,2])],[(0,[0,1,2]),(4,[2,0,1])],[(0,[0,1,2]),(4,[1,2,0])],[(1,[0,1,2]),(2,[1,2,0]),(3,[2,0,1])]]
def c2_3_5 : Cert := .walk [1,0,2] 2 (.step [(.step [.stop,.stop] [] .stop)] [(.split [(.step [.stop,.stop] [] .stop),(.step [.stop,.stop] [] .stop),(.step [.stop,.stop] [] .stop),(.step [.stop,.stop] [] .stop),(.step [.stop,.stop] [] .stop),(.step [.stop,.stop] [] .stop)]),(.split [(.step [.stop,.stop] [] .stop),(.step [.stop,.stop] [] .stop),(.step [.stop,.stop] [] .stop),(.step [.stop,.stop] [] .stop),(.step [.stop,.stop] [] .stop),(.step [.stop,.stop] [] .stop)])] (.step [] [(.split [.stop,.stop,.stop,.stop,(.go 4 [0,1,2,3,4,5] [[0,1,2],[0,1,2],[0,1,2],[0,1,2],[0,1,2],[0,1,2]]),(.two 1 [0,2,5] [0,1,5])]),(.split [.stop,.stop,.stop,.stop,.stop,.stop])] .stop))
def s2_3_6 : St := [[(1,[0,1,2]),(2,[0,1,2]),(3,[0,1,2])],[(0,[0,1,2]),(4,[0,1,2])],[(0,[0,1,2]),(4,[2,0,1])],[(0,[0,1,2])],[(1,[0,1,2]),(2,[1,2,0])]]
def c2_3_6 : Cert := .walk [0,1,4] 1 (.step [(.step [.stop] [(.split [.stop,.stop,.stop,.stop,.stop,.stop]),(.split [.stop,.stop,.stop,.stop,.stop,.stop])] .stop),(.step [] [(.split [.stop,.stop,.stop,.stop,.stop,.stop]),(.split [.stop,.stop,.stop,.stop,.stop,.stop]),(.split [.stop,.stop,(.two 2 [0,3,4] [0,1,4]),(.go 5 [0,1,2,3,4] [[0,1,2],[0,1,2],[0,1,2],[0,1,2],[0,1,2]]),.stop,.stop])] .stop)] [] .stop)
def s2_3_7 : St := [[(1,[0,1,2]),(2,[0,1,2]),(3,[0,1,2])],[(0,[0,1,2])],[(0,[0,1,2])],[(0,[0,1,2])]]
def c2_3_7 : Cert := .walk [1,0,2] 1 (.step [] [(.split [(.step [.stop] [(.split [.stop,.stop,.stop,.stop,.stop,.stop])] .stop),(.step [.stop] [(.split [.stop,.stop,.stop,.stop,.stop,.stop])] .stop),(.step [.stop] [(.split [.stop,.stop,.stop,.stop,.stop,.stop])] .stop),(.step [.stop] [(.split [.stop,.stop,.stop,.stop,.stop,.stop])] .stop),(.step [.stop] [(.split [.stop,.stop,.stop,.stop,.stop,.stop])] .stop),(.step [.stop] [(.split [.stop,.stop,.stop,.stop,.stop,.stop])] .stop)]),(.split [(.step [.stop] [(.split [.stop,.stop,(.two 2 [0,2,3] [0,1,3]),(.go 0 [0,1,2,3] [[0,1,2],[0,1,2],[0,1,2],[0,1,2]]),.stop,.stop])] .stop),(.step [.stop] [(.split [.stop,.stop,(.go 1 [0,1,2,3] [[0,1,2],[0,1,2],[0,1,2],[0,1,2]]),(.two 2 [0,2,3] [0,1,3]),.stop,.stop])] .stop),(.step [.stop] [(.split [(.two 2 [0,2,3] [0,1,3]),.stop,.stop,.stop,.stop,(.go 1 [0,2,1,3] [[1,0,2],[1,0,2],[1,0,2],[1,0,2]])])] .stop),(.step [.stop] [(.split [(.go 0 [0,2,1,3] [[0,2,1],[0,2,1],[0,2,1],[0,2,1]]),.stop,.stop,.stop,.stop,(.two 2 [0,2,3] [0,1,3])])] .stop),(.step [.stop] [(.split [.stop,(.two 2 [0,2,3] [0,1,3]),.stop,.stop,(.go 2 [0,1,2,3] [[0,1,2],[0,1,2],[0,1,2],[0,1,2]]),.stop])] .stop),(.step [.stop] [(.split [.stop,(.go 1 [0,2,1,3] [[0,2,1],[0,2,1],[0,2,1],[0,2,1]]),.stop,.stop,(.two 2 [0,2,3] [0,1,3]),.stop])] .stop)])] (.step [] [(.split [.stop,.stop,(.two 2 [0,2,4] [0,1,4]),(.go 6 [0,1,2,3,4] [[0,1,2],[0,1,2],[0,1,2],[0,1,2],[0,1,2]]),.stop,.stop]),(.split [.stop,.stop,.stop,.stop,.stop,.stop])] .stop))
def s2_3_8 : St := [[]]
def c2_3_8 : Cert := (.grow 0 [] (.grow 0 [] (.grow 0 [] (.go 7 [0,1,2,3] [[0,1,2],[0,1,2],[0,1,2],[0,1,2]]))))

def F2_3 (s : St) : Bool := s == s2_3_3

def L2_3 : List (St × Cert) := [(s2_3_0, c2_3_0), (s2_3_1, c2_3_1), (s2_3_2, c2_3_2), (s2_3_3, c2_3_3), (s2_3_4, c2_3_4), (s2_3_5, c2_3_5), (s2_3_6, c2_3_6), (s2_3_7, c2_3_7), (s2_3_8, c2_3_8)]

theorem t2_3_0 : chk 2 3 ((L2_3.map Prod.fst).take 0) F2_3 60 s2_3_0 0 0 0 0 0 0 c2_3_0 = true := by decide +kernel

theorem t2_3_1 : chk 2 3 ((L2_3.map Prod.fst).take 1) F2_3 60 s2_3_1 0 0 0 0 0 0 c2_3_1 = true := by decide +kernel

theorem t2_3_2 : chk 2 3 ((L2_3.map Prod.fst).take 2) F2_3 60 s2_3_2 0 0 0 0 0 0 c2_3_2 = true := by decide +kernel

theorem t2_3_3 : chk 2 3 ((L2_3.map Prod.fst).take 3) F2_3 60 s2_3_3 0 0 0 0 0 0 c2_3_3 = true := by decide +kernel

theorem t2_3_4 : chk 2 3 ((L2_3.map Prod.fst).take 4) F2_3 60 s2_3_4 0 0 0 0 0 0 c2_3_4 = true := by decide +kernel

theorem t2_3_5 : chk 2 3 ((L2_3.map Prod.fst).take 5) F2_3 60 s2_3_5 0 0 0 0 0 0 c2_3_5 = true := by decide +kernel

theorem t2_3_6 : chk 2 3 ((L2_3.map Prod.fst).take 6) F2_3 60 s2_3_6 0 0 0 0 0 0 c2_3_6 = true := by decide +kernel

theorem t2_3_7 : chk 2 3 ((L2_3.map Prod.fst).take 7) F2_3 60 s2_3_7 0 0 0 0 0 0 c2_3_7 = true := by decide +kernel

theorem t2_3_8 : chk 2 3 ((L2_3.map Prod.fst).take 8) F2_3 60 s2_3_8 0 0 0 0 0 0 c2_3_8 = true := by decide +kernel

theorem ok2_3 : chkAll 2 3 F2_3 [] L2_3 = true :=
  chkAll_cons t2_3_0 (chkAll_cons t2_3_1 (chkAll_cons t2_3_2 (chkAll_cons t2_3_3 (chkAll_cons t2_3_4 (chkAll_cons t2_3_5 (chkAll_cons t2_3_6 (chkAll_cons t2_3_7 (chkAll_cons t2_3_8 (rfl)))))))))

end ExtremalCovers.Cubic
