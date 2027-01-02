from feas import *; from fractions import Fraction as F
def info(m,k,l):
    a,b=k-1,l-1; s=m//2; odd=m%2; P=fam(a,b,s,odd); h=1
    for i in range(1,s): h*=a*b if (odd or i>1) else a*(b+1)
    r=[]
    for g,e in P[s].factor()[1]:
        if g.degree()==1:
            y=int(-g[0]); t=y+a+b; w=F(h,int(P[s].derivative()(y)*P[s-1](y)))
            if odd: w=w*F(l*k,1)/t/k  # weight of t*mu total = l
            r.append((t,w))
        else: r.append((str(g),'quad'))
    return r
for x in [(3,3,4),(3,2,3),(4,3,6),(4,4,5),(4,3,10),(5,3,4),(5,3,7),(5,4,5),(5,2,3),(5,2,7),(8,3,4),(6,2,5)]:
    i=info(*x); q=[w for t,w in i if w!='quad']; print(x,[(t,str(w)) for t,w in i], "left at 0:",str(1-sum(q)))
