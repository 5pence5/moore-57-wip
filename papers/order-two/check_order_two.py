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
