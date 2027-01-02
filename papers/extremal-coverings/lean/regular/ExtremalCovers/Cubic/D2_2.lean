import ExtremalCovers.Cubic.Checker

set_option maxRecDepth 100000

namespace ExtremalCovers.Cubic

def s2_2_0 : St := [[(1,[0,1]),(2,[0,1]),(3,[0,1])],[(0,[0,1]),(3,[0,1])],[(0,[0,1]),(3,[1,0])],[(0,[0,1]),(1,[0,1]),(2,[1,0])]]
def c2_2_0 : Cert := .walk [0,3,1] 1 (.step [(.step [.stop] [(.split [.stop,.stop])] .stop),(.step [.stop] [(.split [.stop,(.two 0 [0,3,2] [0,1,2])])] .stop)] [] .stop)
def s2_2_1 : St := [[(1,[0,1]),(2,[0,1]),(3,[0,1])],[(0,[0,1]),(4,[0,1]),(5,[0,1])],[(0,[0,1]),(4,[1,0]),(6,[0,1])],[(0,[0,1]),(5,[1,0]),(6,[1,0])],[(1,[0,1]),(2,[1,0]),(7,[0,1])],[(1,[0,1]),(3,[1,0]),(7,[1,0])],[(2,[0,1]),(3,[1,0]),(7,[0,1])],[(4,[0,1]),(5,[1,0]),(6,[0,1])]]
def c2_2_1 : Cert := .fin 0
def s2_2_2 : St := [[(1,[0,1]),(2,[0,1]),(3,[0,1])],[(0,[0,1]),(4,[0,1]),(5,[0,1])],[(0,[0,1]),(4,[1,0]),(6,[0,1])],[(0,[0,1]),(5,[1,0]),(6,[1,0])],[(1,[0,1]),(2,[1,0]),(7,[0,1])],[(1,[0,1]),(3,[1,0]),(7,[1,0])],[(2,[0,1]),(3,[1,0])],[(4,[0,1]),(5,[1,0])]]
def c2_2_2 : Cert := .walk [2,4,7] 0 (.step [(.step [.stop,.stop] [] .stop),(.step [.stop] [(.split [(.go 1 [0,1,2,3,4,5,6,7] [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1]]),.stop])] .stop)] [] .stop)
def s2_2_3 : St := [[(1,[0,1]),(2,[0,1]),(3,[0,1])],[(0,[0,1]),(4,[0,1]),(5,[0,1])],[(0,[0,1]),(4,[1,0]),(6,[0,1])],[(0,[0,1]),(5,[1,0]),(6,[1,0])],[(1,[0,1]),(2,[1,0])],[(1,[0,1]),(3,[1,0])],[(2,[0,1]),(3,[1,0])]]
def c2_2_3 : Cert := .walk [4,1,5] 1 (.step [(.step [.stop,.stop] [] .stop)] [(.split [(.step [.stop,.stop] [] .stop),(.step [.stop,.stop] [] .stop)]),(.split [(.step [.stop,.stop] [] .stop),(.step [.stop,.stop] [] .stop)])] (.step [] [(.split [.stop,(.go 2 [0,1,2,3,4,5,6,7] [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1]])]),(.split [.stop,.stop])] .stop))
def s2_2_4 : St := [[(1,[0,1]),(2,[0,1]),(3,[0,1])],[(0,[0,1]),(4,[0,1]),(5,[0,1])],[(0,[0,1]),(4,[1,0])],[(0,[0,1]),(5,[1,0])],[(1,[0,1]),(2,[1,0])],[(1,[0,1]),(3,[1,0])]]
def c2_2_4 : Cert := .walk [2,0,3] 1 (.step [(.step [.stop] [(.split [(.two 0 [0,3,4] [0,1,4]),.stop]),(.split [.stop,.stop])] .stop)] [(.split [(.step [.stop,.stop] [] .stop),(.step [.stop,.stop] [] .stop)]),(.split [(.two 0 [0,2,5] [0,1,5]),(.two 0 [0,3,5] [0,2,5])])] (.step [] [(.split [.stop,(.go 3 [0,1,2,3,4,5,6] [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1]])]),(.split [.stop,.stop]),(.split [.stop,.stop])] .stop))
def s2_2_5 : St := [[(1,[0,1]),(2,[0,1]),(3,[0,1])],[(0,[0,1]),(4,[0,1])],[(0,[0,1]),(4,[1,0])],[(0,[0,1])],[(1,[0,1]),(2,[1,0])]]
def c2_2_5 : Cert := .walk [1,0,3] 1 (.step [(.step [.stop] [(.split [.stop,(.two 0 [0,3,4] [0,2,4])])] .stop)] [(.split [(.step [.stop,.stop] [] .stop),(.step [.stop,.stop] [] .stop)]),(.split [(.step [.stop] [(.split [.stop,.stop]),(.split [.stop,.stop])] .stop),(.step [.stop] [(.split [.stop,.stop]),(.split [.stop,.stop])] .stop)])] (.step [] [(.split [.stop,.stop]),(.split [.stop,(.go 4 [0,1,2,3,4,5] [[0,1],[0,1],[0,1],[0,1],[0,1],[0,1]])]),(.split [.stop,.stop])] .stop))
def s2_2_6 : St := [[(1,[0,1]),(2,[0,1]),(3,[0,1])],[(0,[0,1])],[(0,[0,1])],[(0,[0,1])]]
def c2_2_6 : Cert := .walk [1,0,2] 1 (.step [] [(.split [(.step [.stop] [(.split [.stop,.stop])] .stop),(.step [.stop] [(.split [.stop,.stop])] .stop)]),(.split [(.step [.stop] [(.split [.stop,(.go 0 [0,1,2,3] [[0,1],[0,1],[0,1],[0,1]])])] .stop),(.step [.stop] [(.split [(.go 0 [0,2,1,3] [[0,1],[0,1],[0,1],[0,1]]),.stop])] .stop)])] (.step [] [(.split [.stop,(.go 5 [0,1,2,3,4] [[0,1],[0,1],[0,1],[0,1],[0,1]])]),(.split [.stop,.stop])] .stop))
def s2_2_7 : St := [[]]
def c2_2_7 : Cert := (.grow 0 [] (.grow 0 [] (.grow 0 [] (.go 6 [0,1,2,3] [[0,1],[0,1],[0,1],[0,1]]))))

def F2_2 (s : St) : Bool := s == s2_2_1

def L2_2 : List (St × Cert) := [(s2_2_0, c2_2_0), (s2_2_1, c2_2_1), (s2_2_2, c2_2_2), (s2_2_3, c2_2_3), (s2_2_4, c2_2_4), (s2_2_5, c2_2_5), (s2_2_6, c2_2_6), (s2_2_7, c2_2_7)]

theorem t2_2_0 : chk 2 2 ((L2_2.map Prod.fst).take 0) F2_2 60 s2_2_0 0 0 0 0 0 0 c2_2_0 = true := by decide +kernel

theorem t2_2_1 : chk 2 2 ((L2_2.map Prod.fst).take 1) F2_2 60 s2_2_1 0 0 0 0 0 0 c2_2_1 = true := by decide +kernel

theorem t2_2_2 : chk 2 2 ((L2_2.map Prod.fst).take 2) F2_2 60 s2_2_2 0 0 0 0 0 0 c2_2_2 = true := by decide +kernel

theorem t2_2_3 : chk 2 2 ((L2_2.map Prod.fst).take 3) F2_2 60 s2_2_3 0 0 0 0 0 0 c2_2_3 = true := by decide +kernel

theorem t2_2_4 : chk 2 2 ((L2_2.map Prod.fst).take 4) F2_2 60 s2_2_4 0 0 0 0 0 0 c2_2_4 = true := by decide +kernel

theorem t2_2_5 : chk 2 2 ((L2_2.map Prod.fst).take 5) F2_2 60 s2_2_5 0 0 0 0 0 0 c2_2_5 = true := by decide +kernel

theorem t2_2_6 : chk 2 2 ((L2_2.map Prod.fst).take 6) F2_2 60 s2_2_6 0 0 0 0 0 0 c2_2_6 = true := by decide +kernel

theorem t2_2_7 : chk 2 2 ((L2_2.map Prod.fst).take 7) F2_2 60 s2_2_7 0 0 0 0 0 0 c2_2_7 = true := by decide +kernel

theorem ok2_2 : chkAll 2 2 F2_2 [] L2_2 = true :=
  chkAll_cons t2_2_0 (chkAll_cons t2_2_1 (chkAll_cons t2_2_2 (chkAll_cons t2_2_3 (chkAll_cons t2_2_4 (chkAll_cons t2_2_5 (chkAll_cons t2_2_6 (chkAll_cons t2_2_7 (rfl))))))))

end ExtremalCovers.Cubic
