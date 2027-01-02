"""Play the general strategy with k-1 probes on the Hoffman-Singleton graph (k = 7). Standard library only.
Every choice left open by the proof is made at random, so each run tests other positions."""
import random, sys
def hs():
    adj={v:set() for v in range(50)}
    def e(u,v): adj[u].add(v); adj[v].add(u)
    for h in range(5):
        for j in range(5):
            e(5*h+j,5*h+(j+1)%5); e(25+5*h+j,25+5*h+(j+2)%5)
            for i in range(5): e(5*h+j,25+5*i+(h*i+j)%5)
    return adj
A=hs(); V=set(A); k=7
assert all(len(A[u])==k for u in V) and all(len(A[u]&A[v])==(0 if v in A[u] else 1) for u in V for v in V if u!=v)
def com(u,v): (z,)=A[u]&A[v]; return z
def classes(Y,P):
    assert len(P)==k-1
    d={}
    for v in Y: d.setdefault(tuple(0 if v==p else 1 if p in A[v] else 2 for p in sorted(P)),set()).add(v)
    return [c for c in d.values() if len(c)>1]
def cl(X): return set(X).union(*(A[x] for x in X))
pick=lambda s:random.choice(sorted(s))
def kind(C):
    """Recognise a class: a star (r), a vertex with r neighbours, or a star and one vertex apart."""
    C=set(C)
    if len(C)==2:
        a,b=C
        if b not in A[a]: return ("pair",a,b)
    for c in V:
        if C<=A[c]: return ("star",c,C)
    for c in C:
        if C-{c}<=A[c]: return ("centre",c,C-{c})
    for u in C:
        for c in V-A[u]-{u}:
            if C-{u}<=A[c] and not (C-{u})&A[u]: return ("apart",c,C-{u},u)
    raise AssertionError(C)
def probe(s):
    if s[0]=="pair":
        a,b=s[1:]; w=com(a,b); x=random.sample(sorted(A[a]-{w}),2)
        return set(x)|(A[b]-{w}-{com(z,b) for z in x})
    if s[0] in("star","apart"): return A[pick(s[2])]-{s[1]}
    p,X=s[1:]; u=pick(A[p]-X); w=pick(A[u]-{p}); x=pick(X)
    return {x}|(A[w]-{u,com(w,x)})
def size(s): return {"pair":0,"star":2*len(s[2]),"centre":2*len(s[2])+1,"apart":2*len(s[2])+2}[s[0]] if s[0]!="pair" else 0
def play(Y,P,last):
    t=1
    for C in classes(Y,P):
        s=kind(C); assert size(s)<last,(s,last)
        t=max(t,1+play(cl(C),probe(s),size(s)))
    return t
if __name__=="__main__":
    best=0
    for seed in range(int(sys.argv[1]) if len(sys.argv)>1 else 2):
        random.seed(seed); w=pick(V); best=max(best,play(V,A[w]-{pick(A[w])},99))
    assert best<=2*k; print("always found; most rounds used:",best)
