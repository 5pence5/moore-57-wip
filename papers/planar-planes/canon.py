def canon(E):
    """canonical form of a 2-coloured bipartite graph: returns (edges, mapP, mapL)"""
    P=sorted({p for p,l in E}); L=sorted({l for p,l in E}); V=[(0,p) for p in P]+[(1,l) for l in L]
    N={v:[] for v in V}
    for p,l in E: N[0,p].append((1,l)); N[1,l].append((0,p))
    def refine(c):
        k=len(set(c.values()))
        while True:
            s={v:(c[v],tuple(sorted(c[w] for w in N[v]))) for v in V}
            r={x:i for i,x in enumerate(sorted(set(s.values())))}
            c={v:r[s[v]] for v in V}
            if len(r)==k: return c
            k=len(r)
    best=[None,None]; budget=[400]
    def go(c):
        c=refine(c); cl={}
        for v in V: cl.setdefault(c[v],[]).append(v)
        t=[x for x in sorted(cl) if len(cl[x])>1]
        if not t:
            e=tuple(sorted((c[0,p],c[1,l]) for p,l in E))
            if best[0] is None or e<best[0]: best[0]=e;best[1]=c
            return
        cell=cl[t[0]]
        for v in cell:
            if budget[0]<=0 and best[0] is not None: return
            budget[0]-=1
            d={w:2*c[w] for w in V}; d[v]-=1; go(d)
    if not E: return frozenset(),{}, {}
    go({v:v[0] for v in V}); c=best[1]
    mp={p:c[0,p] for p in P}; ml={l:c[1,l]-len(P) for l in L}
    return frozenset((mp[p],ml[l]) for p,l in E),mp,ml
