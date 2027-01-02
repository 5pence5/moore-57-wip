"""Compare Theorem 5.1 with every line of Appendix C of Nelson and Swartz. Usage: check_table.py CharThTechPDS.tex
Needs GAP with the small groups library. For every class of elements whose order is divisible by a prime p
not dividing r - s, the class must meet the set in (k - theta)/|centraliser| elements."""
import re, subprocess, sys, tempfile
cur, out = None, []
text = open(sys.argv[1]).read(); text = text[text.index("We now provide all successful computations"):]
for l in text.split("\n"):
    m = re.search(r'\$\((\d+), *(\d+), *(\d+), *(\d+)\)\$', l)
    if m: cur = list(map(int, m.groups()))
    m = re.match(r'.*?&\s*(\d+)\s*&([^&]*)&\s*\[(.*?)\]', l)
    if m and cur: out.append([cur, int(m.group(1)), [int(x) for x in m.group(3).split(',')]])
g = 'LoadPackage("smallgrp");; good:=0;; used:=0;;\nfor c in %s do\n' % out + '''
 v:=c[1][1];; k:=c[1][2];; d:=c[1][3]-c[1][4];; w:=RootInt(d^2+4*(k-c[1][4]));; th:=[(d+w)/2,(d-w)/2];;
 ps:=Filtered(Set(Factors(v)),p->RemInt(w,p)<>0);; pred:=[];; ok:=true;;
 for x in ConjugacyClasses(SmallGroup(v,c[2])) do
  qs:=Filtered(ps,p->RemInt(Order(Representative(x)),p)=0);;
  for q in qs do t:=First(th,t->RemInt(k-t,q)=0);; ok:=ok and IsInt((k-t)*Size(x)/v);; od;
  if qs<>[] then Add(pred,(k-t)*Size(x)/v);; fi; od;
 ok:=ok and ForAll(Collected(pred),q->Number(c[3],y->y=q[1])>=q[2]);;
 if pred<>[] then used:=used+1;; fi; if ok then good:=good+1;; else Print("DISAGREES ",c,"\\n");; fi; od;
Print("lines ",%d,", agree ",good,", with a condition ",used,"\\n"); QUIT;
''' % len(out)
with tempfile.NamedTemporaryFile("w", suffix=".g") as f:
    f.write(g); f.flush()
    print(subprocess.run(["gap", "-q", f.name], capture_output=True, text=True).stdout.strip()[-600:])
