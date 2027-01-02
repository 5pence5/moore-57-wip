"""Exact check of the certificates for 48 kept branches.  Standard library only (fractions).

b is a trace of one completion that is not a trace of the other.  x_a = number of traces of the other completion that
meet b in exactly a leaves (a = 1..8; zero for the rest, 504 in all).  Every certificate is a list of multipliers for
facts proved in the paper; this program adds them up exactly and checks that the sum is negative, which is impossible."""
import json, os
from fractions import Fraction as Fr
T, M, NN, V, CAP = 48, 9, 56, 504, 3080
def parts(total, big, k, exact):
    if k == 0:
        if not exact or total == 0: yield ()
        return
    for a in range(min(total, big), -1, -1):
        if exact and a * k < total: break
        for r in parts(total - a, a, k - 1, exact): yield (a,) + r
OFF = list(parts(8, 8, 9, False))                                   # sizes of the nine traces through a leaf off b
IN = [tuple(a + 1 for a in p) for p in parts(47, 7, 9, True)]       # the same for a leaf of b
def pairs(d=8): return [(a, b) for a in range(1, d + 1) for b in range(a, d + 1)]
class Form:
    """c + l.x + e.e + sum q_ab x_a x_b (a<=b)"""
    def __init__(s): s.c = Fr(0); s.l = [Fr(0)] * 9; s.e = [Fr(0)] * 9; s.q = {p: Fr(0) for p in pairs()}
    def addq(s, a, b, v): s.q[(min(a, b), max(a, b))] += v
    def square(s, w, c, l):            # + w (c + l.x)^2
        s.c += w * c * c
        for a in range(1, 9):
            s.l[a] += 2 * w * c * l[a]
            for b in range(1, 9):
                if l[a] and l[b]: s.addq(a, b, w * l[a] * l[b])
def check(C, D):
    f = lambda v: Fr(v, D)
    mode = C['mode']; lo = [0] + C['box'][0]; hi = [0] + C['box'][1]; F = Form(); k = lo[8]
    if mode == 7: assert lo[8] == hi[8] == 0
    if mode == 8: assert lo[8] == hi[8] == k >= 1
    Y = [[f(v) for v in y] for y in C['Y']]; G = [[f(v) for v in g] for g in C['G']]; H = [[f(v) for v in h] for h in C['H']]
    TH = Fr(225, 4); al = Fr(6, 7); N2 = T * (T + M - 1) - T * M * al
    def tot(y): return V * y[0], [0] + [y[a] - y[0] for a in range(1, 9)]       # sum over all traces of y[size]
    def square_sum(y, w):                                                       # - w * sum over branches of (branch sum of y)^2, bounded above
        if mode == 8:
            es = [f(v) for v in C['es']]; ns = [f(v) for v in C['ns']]
            p = sum(a * b for a, b in zip(y, es)); q = sum(a * b for a, b in zip(y, ns))
            # s0 = y.(branch of the 8s), s1 = y.(other eight);  s0^2 + s1^2/8 >= 2 p s0 - p^2 + (2 q s1 - q^2)/8
            F.c += w * (p * p + q * q / 8)
            s0c = y[0] * (NN - k) + y[8] * k; s0e = [0] + [y[a] - y[0] for a in range(1, 8)] + [0]
            tc, tl = tot(y)
            F.c += -2 * w * p * s0c - w * q / 4 * (tc - s0c)
            for a in range(1, 9): F.e[a] += (-2 * w * p + w * q / 4) * s0e[a]; F.l[a] += -w * q / 4 * tl[a]
        else:
            c, l = tot(y); F.square(-w / M, c, l)
    for y in Y:                     # 0 <= 56.25 |z|^2 + (6/7) T^2 - (56.25/56) sum s_j^2 - sum over leaves (..)^2
        F.c += TH * V * y[0] ** 2
        for a in range(1, 9): F.l[a] += TH * (y[a] ** 2 - y[0] ** 2)
        c, l = tot(y); F.square(Fr(6, 7), c, l); square_sum(y, TH / NN)
    for g in G:                     # the same for the 48 leaves of b
        F.c += (M - 1) * V * g[0] ** 2
        for a in range(1, 9): F.l[a] += (M - 1) * (g[a] ** 2 - g[0] ** 2)
        F.square(Fr(1, T), Fr(0), [a * g[a] for a in range(9)])
        h = [(a - al) * g[a] for a in range(9)]; c, l = tot(h); F.square(-Fr(M - 1) / N2, c, l); square_sum(g, Fr(M - 1, NN))
    for h in H: F.square(Fr(1), h[0], [0] + [h[a] / 10 for a in range(1, 9)])
    P = {tuple(map(int, s.split(','))): f(v) for s, v in C['P'].items()}; assert min(P.values(), default=0) >= 0
    for (a, b), p in P.items():     # two traces of different branches share at most one leaf
        F.q[(a, b)] += p
        if a == b:
            F.l[a] += T * p
            if mode == 8:
                ea, na = f(C['es'][a]), f(C['ns'][a]); F.c += p * (ea ** 2 + na ** 2 / 8); F.l[a] -= p * na / 4
                if a < 8: F.e[a] += p * (na / 4 - 2 * ea)
                else: F.c += p * k * (na / 4 - 2 * ea)
            else: F.q[(a, a)] -= p / M
    for key, A, B, s in (('LL', lo, lo, 1), ('HH', hi, hi, 1), ('HL', hi, lo, -1), ('LH', lo, hi, -1)):
        for ab, v in C[key].items():
            a, b = map(int, ab.split(',')); v = f(v); assert v >= 0
            F.c += s * v * A[a] * B[b]; F.q[(a, b)] += s * v; F.l[b] -= s * v * A[a]; F.l[a] -= s * v * B[b]
    mu = f(C['mu']); assert mu >= 0; F.c += mu * CAP
    a0, b0 = f(C['a0']), f(C['b0']); ofc = 55 * T
    A = [0] + [f(v) for v in C['al']]; B = [0] + [f(v) for v in C['be']]
    for a in range(1, 9): F.l[a] -= (T - a) * A[a] + a * B[a]
    e1, e2 = f(C['e1']), f(C['e2']); F.c -= 432 * e1 + 2688 * e2
    for a in range(1, 9): F.l[a] += e1 * a + e2 * a * a
    for a in range(1, 9):
        z1, z2 = f(C['z1'][a - 1]), f(C['z2'][a - 1]); F.l[a] -= 432 * z1 + 2688 * z2
        for b in range(1, 9): F.addq(a, b, z1 * b + z2 * b * b)
        v, w = f(C['lo'][a - 1]), f(C['hi'][a - 1]); assert v >= 0 and w >= 0
        F.l[a] += v - w; F.c += w * hi[a] - v * lo[a]
    if mode == 72:
        e0 = f(C['e0']); F.c -= 72 * e0
        for a in range(1, 9):
            F.l[a] += e0; z = f(C['z0'][a - 1]); F.l[a] -= 72 * z
            for b in range(1, 9): F.addq(a, b, z)
    r8 = [Fr(0)] * 9
    if mode == 8:
        q48, q64, n1 = f(C['q48']), f(C['q64']), f(C['n1']); assert n1 >= 0
        F.c += -q48 * (T - 8 * k) - q64 * (64 + k) + 8 * n1; F.l[1] -= n1; F.e[1] += n1; F.l[8] += q64
        for a in range(1, 8):
            g, n = f(C['ge'][a - 1]), f(C['gn'][a - 1]); assert g >= 0 and n >= 0
            r8[a] = f(C['r8'][a - 1]); F.e[a] += g - n + q48 * a - q64 + r8[a] * k; F.l[a] += n + q64 - r8[a] * k
    # coefficient of each kind of leaf
    def quad(p, vs): return -sum(sum(v[a] for a in p) ** 2 for v in vs)
    def count(p, a): return p.count(a)
    cu = []
    for p in OFF:
        w = (8 - sum(p)) * (7 - sum(p)); cu.append(quad(p, Y) - mu * w + a0 + sum(A[a] for a in p if a) - sum(v * p.count(a) * p.count(b) for (a, b), v in P.items()))
    cv = [quad(p, Y) + quad(p, G) + b0 + sum(B[a] for a in p) - sum(v * p.count(a) * p.count(b) for (a, b), v in P.items())
          + sum(r8[a] * p.count(a) for a in range(1, 8)) * p.count(8) for p in IN]
    total = F.c - a0 * ofc - b0 * T + ofc * max(cu) + T * max(cv)
    total += sum(abs(F.l[a]) * hi[a] + abs(F.e[a]) * hi[a] for a in range(1, 9)) + sum(abs(v) * hi[a] * hi[b] for (a, b), v in F.q.items())
    return total
def cover(boxes, lo, hi):
    """do the boxes cover all integer points of [lo,hi]?"""
    boxes = [b for b in boxes if all(b[0][i] <= hi[i] and b[1][i] >= lo[i] for i in range(8))]
    if any(all(b[0][i] <= lo[i] and b[1][i] >= hi[i] for i in range(8)) for b in boxes): return True
    if not boxes: return False
    for i in range(7, -1, -1):
        for b in boxes:
            for cut in (b[0][i] - 1, b[1][i]):
                if lo[i] <= cut < hi[i]:
                    return cover(boxes, lo, hi[:i] + [cut] + hi[i + 1:]) and cover(boxes, lo[:i] + [cut + 1] + lo[i + 1:], hi)
    return False
if __name__ == '__main__':
    J = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates.json"))); D = J['D']; worst = None; top = [min(432 // a, 2688 // a ** 2) for a in range(1, 9)]
    for i, C in enumerate(J['leaves']):
        t = check(C, D)
        if t >= 0: print('FAILED', i, C['mode'], C['box'], float(t)); 
        worst = t if worst is None else max(worst, t)
    print(len(J['leaves']), 'certificates, largest total', float(worst)); ok = worst < 0
    bx = lambda m: [C['box'] for C in J['leaves'] if C['mode'] == m]
    c7 = cover(bx(7), [0] * 8, top[:7] + [0]); c8 = all(cover(bx(8), [0] * 7 + [k], top[:7] + [k]) for k in range(1, 7))
    c72 = cover(bx(72), [0] * 7 + [2], [72, 72, 72, 72, 72, 72, 54, 42]); print('cover', c7, c8, c72)
    assert ok and c7 and c8 and c72; print('all checks passed')
