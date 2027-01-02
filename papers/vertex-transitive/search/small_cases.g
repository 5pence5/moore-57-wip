# Theorem 7.3: primitive groups whose degree divides n and whose order has each of the two primes exactly once.
LoadPackage("primgrp");;
for e in [[1276,11,29],[3404,23,37]] do
  for d in Filtered(DivisorsInt(e[1]),x->x>4) do for i in [1..NrPrimitiveGroups(d)] do
    G:=PrimitiveGroup(d,i); z:=Size(G);
    if z mod (e[2]*e[3])=0 and z mod e[2]^2<>0 and z mod e[3]^2<>0 then Print(e[1],": degree ",d," ",Name(G),"\n"); fi;
  od; od; Print(e[1]," done\n");
od; QUIT;
