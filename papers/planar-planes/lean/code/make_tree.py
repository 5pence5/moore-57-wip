"""Writes Planes/Data*.lean, the certificate for Planes/Checker.lean. With the argument "moebius" it writes the
certificate for the 32-vertex graph that counts Moebius-Kantor configurations. Standard library only.

Patterns are sets of pairs (point, line) with labels 0..15. The search applies the reduction rules, puts every
pattern in a canonical form and keeps one copy. Lean checks the result, so nothing here has to be trusted."""
import itertools, os, sys
from canon import canon
sys.setrecursionlimit(100000)
HERE = os.path.dirname(os.path.abspath(__file__))
delL = lambda E, v: frozenset(e for e in E if e[1] != v)
mP = lambda E, a, b: frozenset((a if p == b else p, l) for p, l in E)
mL = lambda E, a, b: frozenset((p, a if l == b else l) for p, l in E)
swap = lambda E: frozenset((l, p) for p, l in E)
def perm(m):
    free = [x for x in range(16) if x not in m.values()]
    return sum((m[i] if i in m else free.pop(0)) << 4 * i for i in range(16))
memo = {}
def form(E):
    """canonical form and the reference (mask, f, g, flip) from E to it"""
    if E not in memo:
        o = []
        for fl, F in ((0, E), (1, swap(E))):
            C, f, g = canon(F); o.append((sorted(C), fl, C, f, g))
        _, fl, C, f, g = min(o, key=lambda t: t[:2])
        memo[E] = C, (mask(C), perm(f), perm(g), fl)
    return memo[E]
mask = lambda E: sum(1 << 16 * p + l for p, l in E)
def options(E):
    o = []
    for fl, F in ((0, E), (1, swap(E))):
        N = {}
        for p, l in sorted(F): N.setdefault(l, []).append(p)
        for v, a in N.items():
            G = delL(F, v)
            if len(a) == 1: return [(fl, "l1", (v, a[0]), [G])]
            if len(a) == 2: o.append((fl, "l2", (v, *a), [G, mP(G, *a)]))
    if o: return sorted(o, key=lambda r: sum(map(len, r[3])))
    N = {}
    for p, l in E: N.setdefault(p, set()).add(l)
    for x, y in itertools.combinations(sorted(N), 2):
        c = sorted(N[x] & N[y])
        if len(c) > 1:
            l, m = c[:2]; X = mP(E, x, y); o.append((0, "c4", (x, y, l, m), [X, mL(E, l, m), mL(X, l, m)]))
    return sorted(o, key=lambda r: sum(map(len, r[3])))
nodes = {}
def run(C):
    if C in nodes: return
    if not C: nodes[C] = (0, "nil", (), []); return
    o = options(C)
    if not o: raise SystemExit("irreducible: %s" % sorted(C))
    r = min(o, key=lambda r: (sum(form(k)[0] not in nodes for k in r[3]), sum(map(len, r[3]))))
    nodes[C] = r
    for k in r[3]: run(form(k)[0])

# ---- the patterns, with the same labels as in Planes/Patterns.lean
def cube():
    """chamfered cube: 16 points, 16 lines; returns the edges and the six square faces (x, y, l, m)"""
    V = list(itertools.product((0, 1), repeat=3)); even = [v for v in V if sum(v) % 2 == 0]; odd = [v for v in V if sum(v) % 2]
    P = {("v", v): i for i, v in enumerate(even)}; L = {("v", v): i for i, v in enumerate(odd)}; E = []; sq = []
    for i in range(3):
        for s in (0, 1):
            a = [v for v in even if v[i] == s]; b = [v for v in odd if v[i] == s]
            for v in b: P[i, s, v] = len(P)
            for v in a: L[i, s, v] = len(L)
            E += [(P["v", v], L[i, s, v]) for v in a] + [(P[i, s, w], L["v", w]) for w in b]
            E += [(P[i, s, w], L[i, s, v]) for v in a for w in b]
            sq.append((P[i, s, b[0]], P[i, s, b[1]], L[i, s, a[0]], L[i, s, a[1]]))
    return frozenset(E), sq
OPEN = [(0, i) for i in range(3)] + [(1 + i, i) for i in range(3)] + [(4 + i, i) for i in range(3)]
OPEN += [(1 + i, 3 + k) for k in range(3) for i in range(3) if i != k] + [(4 + i, 6 + k) for k in range(3) for i in range(3) if i != k]
OPEN += [(7 + k, 3 + k) for k in range(3)] + [(7 + k, 6 + k) for k in range(3)]
OPEN = frozenset(OPEN); DES = OPEN | {(7, 9), (8, 9), (9, 9)}
PAIRS = [(mL, 3, 6), (mL, 4, 7), (mL, 5, 8), (mP, 1, 2), (mP, 4, 5)]
def quotients(E, ps):
    if not ps: return [E]
    f, a, b = ps[0]
    return quotients(E, ps[1:]) + quotients(f(E, a, b), ps[1:])

def targets():
    T = [("desQ", quotients(DES, PAIRS)[1:]), ("openQ", quotients(OPEN, PAIRS)), ("pointQ", quotients(mP(mP(OPEN, 7, 8), 7, 9), PAIRS))]
    E, sq = cube(); G = []
    for x, y, l, m in sq:
        X = mP(E, x, y); G += [X, mL(E, l, m)]; E = mL(X, l, m)
    return T + [("cubeQ", G)], E

def moebius():
    """the 32-vertex graph that counts Moebius-Kantor configurations. Labels: the eight square faces are
    (i, i+8; j, j+8), and identifying both pairs at all of them gives the lines {i, i+1, i+3} mod 8"""
    return frozenset(MOEBIUS), SQUARES
MK = frozenset((p % 8, i) for i in range(8) for p in (i, i + 1, i + 3))
MPAIRS = [(mL, 0, 7), (mL, 4, 5), (mP, 0, 1), (mP, 0, 2), (mP, 5, 6)]
MOEBIUS = [(0, 0), (0, 8), (0, 13), (1, 6), (1, 9), (1, 14), (2, 1), (2, 9), (2, 10), (3, 3), (3, 8), (3, 11), (4, 4), (4, 11), (4, 12), (5, 2), (5, 5), (5, 10), (6, 3), (6, 5), (6, 13), (7, 7), (7, 14), (7, 15), (8, 0), (8, 7), (8, 8), (9, 0), (9, 6), (9, 14), (10, 1), (10, 9), (10, 15), (11, 2), (11, 3), (11, 11), (12, 1), (12, 4), (12, 12), (13, 2), (13, 4), (13, 10), (14, 5), (14, 6), (14, 13), (15, 7), (15, 12), (15, 15)]
SQUARES = [(0, 8, 0, 8), (1, 9, 6, 14), (2, 10, 1, 9), (3, 11, 3, 11), (4, 12, 4, 12), (5, 13, 2, 10), (6, 14, 5, 13), (7, 15, 7, 15)]

def moebius_targets():
    E, sq = moebius(); G = []
    for x, y, l, m in sq:
        X = mP(E, x, y); G += [X, mL(E, l, m)]; E = mL(X, l, m)
    assert E == MK
    return [("mkQ", quotients(MK, MPAIRS)[1:]), ("graphQ", G)], E

if __name__ == "__main__":
    M = sys.argv[1:] == ["moebius"]; S_ = "M" if M else ""      # file and namespace suffix
    T, last = moebius_targets() if M else targets(); refs = {}
    for name, G in T:
        for g in reversed(G): run(form(g)[0])
        refs[name] = [form(g)[1] for g in G]; print(name, len(G), len(nodes))
    num = lambda x: hex(x) if x > 99 else str(x)
    ref = lambda r: "⟨%s, %s, %s, %s⟩" % (num(r[0]), num(r[1]), num(r[2]), ("false", "true")[r[3]])
    S = sorted(nodes, key=mask)
    def pack(E): return sum((16 * p + l) << 8 * i for i, (p, l) in enumerate(sorted(E)))
    def term(C):
        fl, rule, arg, kids = nodes[C]
        body = ".nil" if rule == "nil" else "(.%s %s %s)" % (rule, " ".join(map(str, arg)), " ".join(ref(form(k)[1]) for k in kids))
        return "%s %d %s %s %s" % (num(mask(C)), len(C), num(pack(C)), ("false", "true")[fl], body)
    out, leaves, upper = [], [], []
    def small(lo, hi):
        if lo == hi: return ".leaf"
        m = (lo + hi) // 2
        return "(.node %s %s %s)" % (small(lo, m), term(S[m]), small(m + 1, hi))
    def tree(lo, hi):
        """balanced tree; parts of at most 20 nodes are written out, and each larger part has its own check"""
        k = len(out); out.append(None)
        if hi - lo <= 20:
            out[k] = "def t%d : Tree := %s" % (k, small(lo, hi)); leaves.append(k)
        else:
            m = (lo + hi) // 2; l = tree(lo, m); r = tree(m + 1, hi)
            out[k] = (l, r, "def t%d : Tree := .node t%d %s t%d" % (k, l, term(S[m]), r)); upper.append((k, l, r))
        return k
    root = "t%d" % tree(0, len(S))
    out = [x if isinstance(x, str) else x[2] for x in reversed(out)]
    N = 4
    for q in range(N):
        with open(os.path.join(HERE, "..", "Planes", "Verify%s%d.lean" % (S_, q)), "w") as f:
            f.write("import Planes.Data%s\n\n/-! The kernel checks part %d of the certificate. Written by `code/make_tree.py`. -/\n\nnamespace Planes.Data%s\n\n" % (S_, q, S_))
            for k in leaves[q::N]: f.write("theorem ok%d : okAll tree t%d = true := by decide +kernel\n" % (k, k))
            f.write("\nend Planes.Data%s\n" % S_)
    with open(os.path.join(HERE, "..", "Planes", "Verify%s.lean" % S_), "w") as f:
        f.write("".join("import Planes.Verify%s%d\n" % (S_, q) for q in range(N)))
        f.write("\n/-! The whole certificate is correct. Written by `code/make_tree.py`. -/\n\nnamespace Planes.Data%s\n\n" % S_)
        for k, l, r in upper: f.write("theorem ok%d : okAll tree t%d = true := okAll_mk (by decide +kernel) ok%d ok%d\n" % (k, k, l, r))
        f.write("\ntheorem tree_ok : okAll tree tree = true := ok0\n\nend Planes.Data%s\n" % S_)
    with open(os.path.join(HERE, "..", "Planes", "Data%s.lean" % S_), "w") as f:
        f.write("import Planes.Checker\n\n/-! The certificate, written by `code/make_tree.py`. -/\n\nnamespace Planes.Data%s\n\n" % S_)
        f.write("\n".join(out) + "\n\n/-- The whole tree, %d patterns. -/\ndef tree : Tree := %s\n\n" % (len(S), root))
        for name, R in refs.items():
            f.write("def %s : List Ref := [%s]\n\n" % (name, ",\n  ".join(map(ref, R))))
        if not M: C, r = form(last); D, r2 = form(DES); assert C == D; f.write("-- last pattern of the cube and the Desargues pattern have the same form: %s, %s\n" % (ref(r), ref(r2)))
        f.write("\nend Planes.Data%s\n" % S_)
    print(len(S), "patterns,", len(out), "definitions")
