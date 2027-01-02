"""Checks for section 8 of the paper: the constants, the comparators, the router, and the table of sizes."""
import itertools, math

# ---- 1. constants.  Densities are sizes divided by the number N of vertices of a side.
# After multiplying by powers of delta and L, every condition is monotone, so a wide grid is a fair check.
C = 2e12
def constants(dl, L):
    d = C * dl**-5 * L**3                      # smallest degree allowed
    q = dl/250; s = 5e-4*dl**2*q/L; ka = 4.9e-6*dl**2*q/L**2
    u = (q-s)/2; h = 2*q*ka; m = ka-h; e = 10*ka/dl; D = .999*m*d
    al = .465*dl; g = .92*dl; w = 1.01*(s+2*ka)*d
    return {
     'smallest set sampled':       min(m, u, e) == m and max(m, u, e) <= dl/100,
     'Lemma 8.1':                    D >= 7500*dl**-2*4*L,
     'degrees within .02 delta':   (.02*dl)**2*D/3 >= 4*L,
     'degrees within .01':         1e-4*min(s, 3*q, 2*ka)*d/3 >= 4*L,
     'rounding':                   h*d >= 1e4,
     'Lemma 8.1 conclusion':         2.74/7500**.5 + .01 <= .05,
     'g':                          .93*dl >= g*(1+.02*dl),
     'Lemma 8.2':                    w <= g**2*.999*u*d/(800*L),
     'enough cycles':              s/(100*L) >= 1.01*ka and .99*s*d >= 100,
     'path to spare':              .4*dl*e >= 2*ka*1.01,
     'enough layers':              q/2 >= 2.1*e + 3*ka,
     'W_t':                        3*q + 5*ka <= 3.03*q,
     'A1, B1':                     1.5*1.001*h*d <= al*D/20 and h*d/12 >= 4*L,
     'X_i':                        4.67*q*D + 1 <= al*D/20 and 3.11*q*D/12 >= 4*L,
     'eta against alpha':          .02*dl <= al/10 and al <= .5,
    }
bad = [(dl, L, k) for dl in [.5*.8**i for i in range(60)] for L in [40*1.3**j for j in range(40)]
       for k, v in constants(dl, L).items() if not v]
print('constants:', 'all hold' if not bad else bad[:5])
assert math.exp(40) < C*2**5*40**3             # so log n > 40 whenever n > d

# ---- 2. comparator: an even cycle c0..c_{k-1} with extra paths along P
def comparator(k):
    r = k//2
    P = [] if k == 4 else [(2*j+1, 2*j+4) for j in range(1, r-2)] + [(2*r-3, 2*r-1)]
    out = 3 if k == 4 else 4
    ends = {0, 1, 2, out}
    assert sorted(x for p in P for x in p) == sorted(set(range(k)) - ends)
    for M, want in (([(2*i, 2*i+1) for i in range(r)], {frozenset((0, 1)), frozenset((2, out))}),
                    ([(2*i+1, (2*i+2) % k) for i in range(r)], {frozenset((1, 2)), frozenset((0, out))})):
        nb = {v: [] for v in range(k)}
        for a, b in M + P: nb[a].append(b); nb[b].append(a)
        seen, got = set(), set()
        for v in ends:
            if v in seen: continue
            path = [v]; seen.add(v)
            while True:
                nx = [w for w in nb[path[-1]] if w not in seen]
                if not nx: break
                path.append(nx[0]); seen.add(nx[0])
            got.add(frozenset((path[0], path[-1])))
        assert got == want and len(seen) == k
for k in range(4, 300, 2): comparator(k)
print('comparators: even cycles of length 4 to 298 work')

# ---- 3. router: for every permutation some choice of the n-1 swaps gives one cycle
def one_cycle(p):
    x, c = 0, 0
    while True:
        x = p[x]; c += 1
        if x == 0: return c == len(p)
for n in range(2, 8):
    for phi in itertools.permutations(range(n)):
        for ch in itertools.product((0, 1), repeat=n-1):
            tr = list(range(n))
            for start in (0, 1):
                sw = list(range(n))
                for i in range(start, n-1, 2):
                    if ch[i]: sw[i], sw[i+1] = i+1, i
                tr = [sw[x] for x in tr]
            if one_cycle([phi[x] for x in tr]): break
        else: raise SystemExit(('router fails', n, phi))
print('router: every permutation of 2 to 7 tracks can be closed to one cycle')

# ---- 4. sizes for distance-regular graphs of diameter at most D
def moore(k, D): return 1 + k*sum((k-1)**i for i in range(D))
for D in range(2, 9):
    dl = 2/(2*D+1)**2
    x = 20.0
    good = lambda x: x*math.log(10) >= math.log(C) - 5*math.log(dl) + 3*math.log(D*x*math.log(10)+.01)
    while not good(x): x += .01
    print(f'diameter {D}: degree at least 10^{x:.2f} is enough, so more than 10^{math.ceil(D*x)} vertices are enough')
