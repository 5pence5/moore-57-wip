import sys
tot=""
for a in sys.argv[1:]:
    L=open(f"c_{a}.txt").read().split("\n")[:-1]; n=len(L)//2
    o="import ExtremalCovers.Cubic.Checker\n\nset_option maxRecDepth 100000\n\nnamespace ExtremalCovers.Cubic\n\n"
    fin=[]
    for i in range(n):
        o+=f"def s{a}_{i} : St := {L[2*i]}\ndef c{a}_{i} : Cert := {L[2*i+1]}\n"
        if L[2*i+1].startswith(".fin"): fin.append(i)
    o+=f"\ndef F{a} (s : St) : Bool := "+(" || ".join(f"s == s{a}_{i}" for i in fin) or "false")+"\n"
    o+=f"\ndef L{a} : List (St × Cert) := ["+", ".join(f"(s{a}_{i}, c{a}_{i})" for i in range(n))+"]\n"
    m,r=a.split("_")
    for i in range(n):
        o+=f"\ntheorem t{a}_{i} : chk {m} {r} ((L{a}.map Prod.fst).take {i}) F{a} 60 s{a}_{i} 0 0 0 0 0 0 c{a}_{i} = true := by decide +kernel\n"
    o+=f"\ntheorem ok{a} : chkAll {m} {r} F{a} [] L{a} = true :=\n  "+"".join(f"chkAll_cons t{a}_{i} (" for i in range(n))+"rfl"+")"*n+"\n\nend ExtremalCovers.Cubic\n"
    open(f"../lean/regular/ExtremalCovers/Cubic/D{a}.lean","w").write(o)
