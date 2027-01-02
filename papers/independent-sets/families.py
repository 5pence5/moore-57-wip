# Needs sympy. Two infinite families of feasible parameters: r=(2m-1)(m+1)/j - m, mu=(r+1)/2, for j=2 (m=3 mod 4) and j=3 (m=2 mod 3)
from sympy import *
n=symbols("n",integer=True,nonnegative=True)
for j,m,start in((2,4*n+3,0),(3,3*n+5,0)):
    r=expand((2*m-1)*(m+1)/Integer(j)-m);mu=expand((r+1)/2);k=expand(mu+r*m);lam=expand(mu+r-m);s=-m
    v=factor(cancel((k-r)*(k+m)/mu));f=factor(cancel(((v-1)*m-k)/(r+m)));g=factor(v-1-f)
    H=cancel(v*m/(k+m));c=expand(m*(2*m-1)-j);a=factor(cancel(H-c));Q=factor(cancel(a*(m*(m-1)-(1-a)*mu)/2))
    print("j",j,"m",m,"\n v",v,"\n k",factor(k),"\n lam",factor(lam),"\n mu",factor(mu),"\n r",factor(r),"\n multiplicities",f,"|",g,"\n c",expand(c),"a",a,"Q",Q)
    chk={"Krein1":(k+r)*(s+1)**2-(r+1)*(k+r+2*r*s),"Krein2":(k+s)*(r+1)**2-(s+1)*(k+s+2*r*s),"abs f":f*(f+3)-2*v,"abs g":g*(g+3)-2*v,"am<2":numer(together(2-a*m))*sign(denom(together(2-a*m)).subs(n,0)),"Q<r-a mu+1":r-a*mu+1-Q,"lam":lam,"a>0":a,"a(k+m)<v-c":v-c-a*(k+m)}
    for w,e in chk.items():
        e=together(cancel(e));nu,de=fraction(e);P=Poly(expand(nu),n);D=Poly(expand(de),n)
        ok=(all(x>=0 for x in P.all_coeffs()) and P.eval(0)>0 and all(x>=0 for x in D.all_coeffs()));print("  ",w,"nonnegative coefficients, positive constant:",ok);assert ok
    print("  first:",[tuple(int(x.subs(n,i)) for x in(v,k,lam,mu,c)) for i in range(4)])
