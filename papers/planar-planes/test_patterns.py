#!/usr/bin/env python3
"""Random test of the four-point identity in Section 5. Needs numpy, networkx and opt_einsum.

  python3 test_patterns.py q seed seconds [switch]

Takes a planar 3-regular graph with six square faces and hexagons otherwise (cages.json), removes a random
connected piece, marks four points on the new face, and evaluates the pattern in PG(2,q), q = 3, 4 or 5, at
four collinear points. With "switch", two edges are exchanged at random first, which usually makes the graph nonplanar.
"""
import json, os, random, sys, time
import networkx as nx, numpy as np, opt_einsum as oe
q, seed, limit = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); switch = len(sys.argv) > 4
random.seed(seed)
D = {3: [0, 1, 3, 9], 4: [0, 1, 4, 14, 16], 5: [0, 1, 3, 8, 12, 18]}[q]; v = q*q + q + 1
N = np.array([[float((j - i) % v in D) for j in range(v)] for i in range(v)])
line = np.nonzero(N[:, 0])[0]; x, y, z, w = line[:4]
cages = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "cages.json")))
t0 = time.time(); tested = bad = crossratio = 0
while time.time() - t0 < limit:
    G = nx.Graph(cages[random.choice(list(cages))]); col = nx.bipartite.color(G)
    if random.random() < .5: col = {a: 1 - b for a, b in col.items()}
    R = [random.choice(list(G))]
    for _ in range(random.randint(0, 6)):
        R.append(random.choice([t for r in R for t in G[r] if t not in R]))
    H = G.copy(); H.remove_nodes_from(R)
    if not nx.is_connected(H): continue
    K = H.copy(); K.add_edges_from(("o", t) for r in R for t in G[r] if t in H)
    emb = nx.check_planarity(K)[1]; nb = list(emb.neighbors_cw_order("o"))
    nxt = {f[1]: f[1:] for f in (emb.traverse_face("o", t) for t in nb)}
    cur, walk = nb[0], []
    for _ in nb: walk += nxt[cur][:-1]; cur = nxt[cur][-1]
    P = [a for a in dict.fromkeys(walk) if col[a] == 0]      # points on the new face, in cyclic order
    if cur != nb[0] or len(P) < 4: continue
    B = [P[i] for i in sorted(random.sample(range(len(P)), 4))]; C = H.copy()
    if switch:
        e, f = random.sample([(a, b) if col[a] == 0 else (b, a) for a, b in C.edges()], 2)
        C.remove_edges_from([e, f]); C.add_edges_from([(e[0], f[1]), (f[0], e[1])])
    if any(b not in C or not C[b] for b in B): continue
    s = {a: oe.get_symbol(i) for i, a in enumerate(C)}
    eq = ",".join(s[a] + s[b] if col[a] == 0 else s[b] + s[a] for a, b in C.edges()) + "->" + "".join(s[b] for b in B)
    ops = [N] * C.number_of_edges(); path, info = oe.contract_path(eq, *ops, optimize="greedy")
    if float(info.largest_intermediate) > 1.2e6: continue
    f = oe.contract(eq, *ops, optimize=path)
    if f.max() > 2**50: continue
    tested += 1
    bad += f[x, y, x, y] - f[x, y, x, w] - f[x, y, z, y] + f[x, y, z, w] != 0
    crossratio += len({f[x, y, z, t] for t in line if t not in (x, y, z)}) > 1
print(f"q={q} seed={seed} switch={switch}: tested {tested}, identity fails {bad}, depends on the fourth point {crossratio}")
