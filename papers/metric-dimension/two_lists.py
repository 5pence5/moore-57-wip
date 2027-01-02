"""Two lists of arrays {k, k+1-s, s; 1, 1, k+1-s} (so a_1 = s-2, c_2 = 1, -1 an eigenvalue), checked
symbolically for every n: whole sizes, multiplicities and intersection numbers, Krein numbers.
Then the count of lines, which rules out all but finitely many.   Needs sympy."""
from sympy import *
n=symbols('n',integer=True,nonnegative=True)
def whole(e):            # polynomial in n with whole values: differences at 0 are whole
    e=Poly(cancel(e),n); d=max(0,e.total_degree()) if not e.is_zero else 0; v=[e.eval(i) for i in range(d+1)]
    while v:
        if not v[0].is_integer: return False
        v=[y-x for x,y in zip(v,v[1:])]
    return True
def nonneg(e):           # num and den have coefficients of one sign
    p,q=fraction(cancel(e)); p=Poly(p,n).all_coeffs(); q=Poly(q,n).all_coeffs()
    s=lambda c: all(x>=0 for x in c) or -all(x<=0 for x in c)
    return p==[0] or (s(p)*s(q)>0)
def run(name,a):
    s=2*a+1
    if name=='A': k=a**2*(a**2+1); h=a*a+a; t=a*a-a+2
    else: k=(a*a+1)*((a*a+1)*(a+1)**2-1); w=2*(a*a+1)*(a+1); h=(w+2*a-2)/2; t=w-h
    b1,b2,c2,c3=k+1-s,s,1,k+1-s
    al=[0,s-2,k-b2-c2,k-c3]; K=[1,k,k*b1,k*b1*b2/c3]; v=sum(K)
    ok=all(whole(x) for x in K)
    ok&=all(whole(x*y/2) for x,y in zip(K,al)) and whole(K[1]*al[1]/6*v)
    U=[];M=[]
    for th in (h,-1,-t):
        u=[Integer(1),th/k]; u.append(cancel(((th-al[1])*u[1]-1)/b1)); u.append(cancel(((th-al[2])*u[2]-c2*u[1])/b2))
        assert cancel((th-al[3])*u[3]-c3*u[2])==0
        m=cancel(v/sum(p*q*q for p,q in zip(K,u))); ok&=whole(m) and nonneg(m); U.append(u);M.append(factor(m))
    kr=all(nonneg(sum(K[i]*U[x][i]*U[y][i]*U[z][i] for i in range(4))) for x in range(3) for y in range(x,3) for z in range(y,3))
    C=[0,1,c2,c3];B=[k,b1,b2,0]
    M1=Matrix(4,4,lambda i,j: C[i] if j==i-1 else al[i] if j==i else B[i] if j==i+1 else 0)
    M2=(M1*M1-al[1]*M1-k*eye(4))/c2; M3=(M1*M2-al[2]*M2-b1*M1)/c3
    pn=all(whole(x) and nonneg(x) for m in (M1,M2,M3) for x in m)
    L=Poly(cancel(v-K[2]),n); V=Poly(cancel(v),n)
    lines=cancel(v*k/((s-1)*s)); q,r=div(Poly(cancel(v*k/(s-1)),n),Poly(s,n))
    print(name,'whole',ok,'Krein',kr,'p^h_ij',pn,'mult',M,'degrees L,v',L.degree(),V.degree(),'| lines: remainder mod s',r.as_expr())
run('A',n+2)
run('B',2*n+2)
