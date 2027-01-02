"""The costly case in Section 5: all eigenvalues whole, k = a b (the last table).
Lists arrays with b_2 = c_2 = c and p = c - 1 that pass the usual conditions, and the exponent log L / log v.
Run: python3 product_case.py [largest c]"""
import sys
from math import log
from sympy import factorint
from exact_check import full

def divisors_of_product(fs, hi):
    f = {}
    for x in fs:
        for p, e in factorint(abs(x)).items(): f[p] = f.get(p, 0) + e
    d = [1]
    for p, e in f.items(): d = [y for x in d for y in (x*p**i for i in range(e+1)) if y <= hi]
    return d

def arrays(c):
    s, p = c, c - 1                      # c_2 a - (c s - c + p^2) divides the product below
    off = c*s - c + p*p
    for D in divisors_of_product([p]*6 + [2*c-1]*3 + [2*c*c-2*c+1, c*c-c+1], 10**22):
        if (D + off) % c: continue
        a = (D + off)//c
        if a <= s + p or (a + 1 - s - p) % p: continue
        b = 1 + (a + 1 - s - p)//p
        if not 2 <= b <= a: continue
        try: z = full(a*b, (a+1)*(b-1), s, c, a*(b-1), (a, a-s-p, -(b+c-p)))
        except (ZeroDivisionError, AssertionError): continue
        if z: yield round(z['e'], 4), a, b

if __name__ == '__main__':
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    low = []
    for c in range(3, top+1):
        r = sorted(arrays(c))
        if r: print(c, len(r), r[0])
        low += [c for x in r if x[0] < 5/9]
    print('arrays with L below v^(5/9):', len(low), 'largest c:', max(low))
    good = [c for c in range(3, 2001) if (lambda D: (D + 2*c*c - 3*c + 1) % c == 0 and (lambda a: (a - 2*c + 2) % (c-1) == 0 and
        full(a*(1+(a-2*c+2)//(c-1)), (a+1)*((a-2*c+2)//(c-1)), c, c, a*((a-2*c+2)//(c-1)), (a, a-2*c+1, -(2+(a-2*c+2)//(c-1)))))
        ((D + 2*c*c - 3*c + 1)//c))((c-1)**2*(2*c-1)*(2*c*c-2*c+1)*(c*c-c+1))]
    print('c for which the product (c-1)^2(2c-1)(2c^2-2c+1)(c^2-c+1) works, up to 2000:', good)
