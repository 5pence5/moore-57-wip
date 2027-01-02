"""Checks the numbers in order-two.tex. Uses only the standard library. Given the TeX source of
arXiv:2507.23039v3 as an argument, it also reads the seven lines of the table from that file."""
import re, sys
def a(k, r, s, f, i):                      # Theorem 2.2(2)
    o, e = (r, s) if r % 2 else (s, r)
    return k + o*(i-1) + e*(f-i) if k % 2 else k + o*i + e*(f-i-1)
for m in range(1, 400, 2):                 # stars K_{1,m} at degree 57
    f = m+1; byedges = 3250 - f - (57*f - 2*m)
    assert a(57, 7, -8, f, 2) == 72-8*m and byedges == 3192-56*m
    assert (72-8*m == byedges) == (m == 65)
assert a(57, 7, -8, 10, 6) == 60 and 3250-10-10*54 == 2700
assert a(57, 7, -8, 50, 22) == -20
assert a(21, 3, -6, 4, 2) == 12            # star K_{1,3} at (162,21,0,3)
x3 = 3*2//3; x1 = (4*21-6) - 3*x3; assert (x3, x1, 158-x1-x3) == (2, 72, 84)
left = []                                  # Lemma 4.4: at most twenty fixed vertices at (162,21,0,3)
for f in range(0, 21, 2):
    for i in range(0, f+1, 2):
        x0 = 18 + 9*i - 6*f
        for S in range(3*f, f*max(f-1, 0)+1, 2):
            x3, rem = divmod(21*f - S - (162-f-x0), 2)    # x1+x3 = 162-f-x0 and x1+3*x3 = 21f-S
            x1 = 162 - f - x0 - x3; Q = 18*f - 3*S + 3*f*f - x1 - 9*x3
            if min(x0, x1, x3) < 0 or rem or Q < f*(f-1) or 8*S > Q+15*f or (Q-f) % 8: continue
            left.append((f, S, x0, x1, x3))
assert left == [(10, 30, 12, 120, 20)]
for f in range(1, 200):
    assert f*(3*f*f-45*f) - (24*f-486)**2 == 3*(f-162)*(f-18)*(f-27)
for n, k, l, m in [(216,90,39,36), (250,81,24,27), (210,95,40,45), (300,65,10,15), (162,21,0,3), (100,33,14,9)]:
    assert k*(k-l-1) == (n-k-1)*m and n % 2 == 0 and (l-m) % 2 == 1 and 0 < m < k < n-1
if len(sys.argv) > 1:
    cur, rows = None, []
    for line in open(sys.argv[1], errors='replace'):
        c = [x.strip(' $') for x in line.split('&')]
        if len(c) < 3: continue
        p = re.search(r'\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)', c[0])
        if p: cur = tuple(map(int, p.groups()))
        if cur and c[1].isdigit() and cur[0] % 2 == 0: rows.append((cur, int(c[1]), c[2]))
    odd = [x for x in rows if (x[0][2]-x[0][3]) % 2]
    print(*odd, sep='\n'); assert len(odd) == 7 and len(rows) == 21 and all(x[2] == '?' for x in odd)
print('all checks pass')
