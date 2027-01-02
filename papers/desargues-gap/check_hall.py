"""Share of Desargues configurations (centre off the axis) that fail in the derived plane
of AG(2, q^2), the Hall plane of order n = q^2 for q >= 3, by random sampling."""
import random, sys, itertools
def field(p, e):
    # elements as tuples; find an irreducible polynomial by brute force
    q = p**e
    if e == 1:
        return [[(a+b)%p for b in range(p)] for a in range(p)], [[a*b%p for b in range(p)] for a in range(p)]
    dig = lambda x: [x//p**i%p for i in range(e)]
    num = lambda d: sum(c*p**i for i, c in enumerate(d))
    def mul(a, b, f):
        r = [0]*(2*e-1)
        for i, x in enumerate(dig(a)):
            for j, y in enumerate(dig(b)): r[i+j] = (r[i+j]+x*y)%p
        for i in range(2*e-2, e-1, -1):
            c = r[i]; r[i] = 0
            for j in range(e): r[i-e+j] = (r[i-e+j]-c*f[j])%p
        return num(r[:e])
    add = [[num([(x+y)%p for x, y in zip(dig(a), dig(b))]) for b in range(q)] for a in range(q)]
    for f in itertools.product(range(p), repeat=e):
        M = [[mul(a, b, f) for b in range(q)] for a in range(q)]
        if all(M[a][b] for a in range(1, q) for b in range(1, q)): return add, M
def plane(p, e, derive=True):
    """projective plane of order n = p^e (e even): points 0..n^2+n; lines as sets"""
    n = p**e; add, M = field(p, e); r = p**(e//2)
    pw = lambda a, k: a if k == 1 else M[a][pw(a, k-1)]
    sub = [a for a in range(n) if pw(a, r) == a]; assert len(sub) == r
    lines = []; inf = lambda m: n*n+m           # slope m, and n for vertical
    for m in range(n):
        if derive and m in sub: continue
        for b in range(n): lines.append([x*n+add[M[m][x]][b] for x in range(n)]+[inf(m)])
    if derive:
        # Baer subplanes {(a s + c, a t + d)} replace the lines with slope in sub or vertical
        seen = set()
        reps = []
        for a in range(1, n):
            key = frozenset(M[a][s] for s in sub)
            if key not in seen: seen.add(key); reps.append(a)
        assert len(reps) == r+1
        slopes = sub+[n]
        for a, m in zip(reps, slopes):
            done = [False]*(n*n)
            for z in range(n*n):
                if done[z]: continue
                c, d = divmod(z, n)
                l = [add[M[a][s]][c]*n+add[M[a][t]][d] for s in sub for t in sub]
                for y in l: done[y] = True
                lines.append(l+[inf(m)])
    else:
        for x in range(n): lines.append([x*n+y for y in range(n)]+[inf(n)])
    lines.append([inf(m) for m in range(n+1)])
    N = n*n+n+1; assert len(lines) == N and all(len(set(l)) == n+1 for l in lines)
    J = [[-1]*N for _ in range(N)]
    for i, l in enumerate(lines):
        for x in l:
            for y in l:
                if x != y:
                    assert J[x][y] in (-1, i); J[x][y] = i
    S = [frozenset(l) for l in lines]
    return n, N, lines, S, J
def sample(pl, T, rng):
    n, N, lines, S, J = pl; bad = tot = 0
    mt = lambda a, b: next(iter(S[a] & S[b]))
    while tot < T:
        C = rng.randrange(N); l = rng.randrange(N)
        if C in S[l]: continue
        A = rng.randrange(N)
        if A == C or A in S[l]: continue
        c = J[C][A]; A1 = rng.choice(lines[c])
        if A1 == C or A1 in S[l]: continue
        X = rng.randrange(N); Y = rng.randrange(N)
        if X in S[l] or Y in S[l] or X in S[c] or Y in S[c] or Y in S[J[C][X]]: continue
        f = lambda Z: mt(J[C][Z], J[mt(J[A][Z], l)][A1])
        X1, Y1 = f(X), f(Y); tot += 1
        bad += mt(J[X][Y], l) not in S[J[X1][Y1]]
    return bad/tot
if __name__ == "__main__":
    rng = random.Random(1)
    print("check, Desarguesian plane of order 9:", sample(plane(3, 2, False), 5000, rng))
    for p, e, t in ((3, 2, 40000), (2, 4, 40000), (5, 2, 40000), (7, 2, 20000)):
        pl = plane(p, e); s = sample(pl, t, rng); n = pl[0]
        print(f"order {n}: share failing {s:.4f}, times sqrt(n) {s*n**.5:.2f}, lower bound in Lean {(n-1)/(8*n*(n*n+n+1)):.6f}")
