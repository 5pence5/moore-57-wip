# all simple groups of Lie type whose order divides 2^12*3^5*5*7*11*17*41
from math import gcd,prod
M=2**12*3**5*5*7*11*17*41
def orders(q):
    for m in range(1,8):
        yield f"L{m+1}({q})",m*(m+1)//2,q**(m*(m+1)//2)*prod(q**i-1 for i in range(2,m+2))//gcd(m+1,q-1)
        if m>1: yield f"U{m+1}({q})",m*(m+1)//2,q**(m*(m+1)//2)*prod(q**i-(-1)**i for i in range(2,m+2))//gcd(m+1,q+1)
        if m>1: yield f"S{2*m}({q}) or O{2*m+1}({q})",m*m,q**(m*m)*prod(q**(2*i)-1 for i in range(1,m+1))//gcd(2,q-1)
        if m>3:
            for e in(1,-1): yield f"O{2*m}{'+' if e>0 else '-'}({q})",m*(m-1),q**(m*(m-1))*(q**m-e)*prod(q**(2*i)-1 for i in range(1,m))//gcd(4,q**m-e)
    yield f"G2({q})",6,q**6*(q**6-1)*(q*q-1)
    yield f"3D4({q})",12,q**12*(q**8+q**4+1)*(q**6-1)*(q*q-1)
    yield f"2F4({q})",12,q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
    yield f"2F4(2)'",11,2**11*3**3*25*13
    if q in (8,32,128,512,2048): yield f"Sz({q})",2,q*q*(q*q+1)*(q-1)
    yield f"2G2({q})",3,q**3*(q**3+1)*(q-1)
S=set()
for l,a in ((2,12),(3,5),(5,1),(7,1),(11,1),(17,1),(41,1)):
    for e in range(1,a+1):
        for nm,N,o in orders(l**e):
            if M%o==0 and o>=60: S.add((o,nm))
for s in sorted(S): print(*s)
