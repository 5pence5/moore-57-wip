LoadPackage("primgrp");;
for v in [[154,7,11],[238,7,17],[374,11,17],[598,13,23],[754,13,29],[1102,19,29],[329,7,47],[1189,29,41]] do
 n:=v[1];p:=v[2];q:=v[3]; c:=[];
 for d in DivisorsInt(n) do if d>4 then
  for i in [1..NrPrimitiveGroups(d)] do g:=PrimitiveGroup(d,i);
   if ONanScottType(g)="2" then s:=Socle(g); o:=Size(s);
    if o mod (p*q)=0 and o mod p^2<>0 and o mod q^2<>0 then
      Add(c,[d,Name(g),Collected(Factors(o))]); fi; fi; od; fi; od;
 Print(n,": ",c,"\n");
od;
