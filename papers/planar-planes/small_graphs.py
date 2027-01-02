"""Which 3-regular planar graphs with two colour classes are blind? Needs networkx.

Applies Lemma 2.1 of the paper until no vertex has degree 1 or 2 and there is no 4-cycle. What is left is a
constant plus a combination of configurations.

    python3 small_graphs.py            the four graphs found, and a direct count for the plane of order 2
    python3 small_graphs.py LIST P OF  part P of OF of a list written by plantri (plantri -bda n LIST)

plantri is at https://users.cecs.anu.edu.au/~bdm/plantri/. With n = 6 to 18 (at most 32 vertices) the lists have
2306 graphs, and exactly the four below are not blind."""
import sys,networkx as nx
from canon import canon
sys.setrecursionlimit(10000)
N=1000003
memo={}; irr=[]
def key(E):
    g=nx.Graph(); 
    for p,l in E: g.add_node((0,p),c=0); g.add_node((1,l),c=1); g.add_edge((0,p),(1,l))
    h=nx.weisfeiler_lehman_graph_hash(g,node_attr='c')
    for i,(h2,g2) in enumerate(irr):
        if h==h2 and nx.is_isomorphic(g,g2,node_match=lambda a,b:a['c']==b['c']): return i
    irr.append((h,g)); return len(irr)-1
def add(r,d,c):
    for k,v in d.items():
        r[k]=r.get(k,0)+c*v
        if r[k]==0: del r[k]
def mp(E,a,b): return frozenset((a if p==b else p,l) for p,l in E)
def ml(E,a,b): return frozenset((p,a if l==b else l) for p,l in E)
def nf(E,np_=0):
    """E connected-or-not edge set without isolated vertices; returns dict irreducible->coeff; -1 = constant"""
    if not E: return {-1:1}
    k=canon(E)[0]
    if k in memo: return memo[k]
    A={};B={}
    for p,l in E: A.setdefault(p,set()).add(l); B.setdefault(l,set()).add(p)
    V=N*N+N+1; r={}
    def done(r): memo[k]=r; return r
    def iso(E2,np0,nl0):  # factor for vertices left isolated
        return V**(np0-len({p for p,_ in E2})+nl0-len({l for _,l in E2}))
    for side,M in ((0,A),(1,B)):
        for v,S in M.items():
            if len(S)<=2:
                E1=frozenset(e for e in E if e[side]!=v)
                a=len(A)-(side==0); b=len(B)-(side==1)
                if len(S)==1: add(r,nf(E1),(N+1)*iso(E1,a,b)); return done(r)
                x,y=sorted(S)
                add(r,nf(E1),iso(E1,a,b))
                # merge x,y; each still counted (may be isolated)
                E2=(ml if side==0 else mp)(E1,x,y)
                add(r,nf(E2),N*iso(E2,a-(side==1),b-(side==0))); return done(r)
    Ps=sorted(A)
    for i,x in enumerate(Ps):
        for y in Ps[i+1:]:
            c=sorted(A[x]&A[y])
            if len(c)>=2:
                l,m=c[:2]
                X=mp(E,x,y);L=ml(E,l,m);Z=ml(X,l,m)
                add(r,nf(X),1);add(r,nf(L),1);add(r,nf(Z),-1); return done(r)
    return done({key(k):1})
def parse(line):
    n,s=line.split(); ad=[[ord(c)-97 for c in t] for t in s.split(',')]
    col={0:0};st=[0]
    while st:
        u=st.pop()
        for w in ad[u]:
            if w not in col: col[w]=1-col[u]; st.append(w)
    return ad,frozenset((u,w) for u in range(len(ad)) if col[u]==0 for w in ad[u])
FOUND={'F30, three flags and two triangles (9_3)': '30 bcd,aef,agh,ahi,bjk,blm,cmn,cod,dpj,eiq,ers,fst,ftg,guv,hvw,iwq,jpx,kxy,kyl,lzm,nz{,n|o,o|p,q}r,r~s,t~u,u~},v}w,x|{,y{z',
 'chamfered cube, Desargues': '32 bcd,aef,agh,ahi,bjk,blm,cmn,cod,dpj,eiq,eqr,frs,fsg,gtu,huv,ivw,jxk,kyl,lzm,nz{,n{o,o|p,p|x,qw},r}~,s~t,t\x7fu,v\x7fw,x\x80y,y\x80z,{\x80|,}\x7f~',
 'another 10_3': '32 bcd,aef,agh,aij,bkl,blm,cmn,cop,dpq,dqk,ejr,esf,ftg,gtu,huv,hvi,iwj,kxy,lyz,mzn,n{o,o|p,q|x,rw},r}s,s~t,u~\x7f,v\x7fw,x\x80y,z\x80{,{\x80|,}\x7f~',
 'F32, Moebius-Kantor (8_3)': '32 bcd,aef,afg,ahi,bjk,blc,cmn,dno,doj,eip,epq,frs,gst,gth,hui,jvk,kwx,lxy,lym,mzn,o{v,pu|,q|},q}r,r~s,t~\x7f,u\x7f|,v{w,w\x80x,y\x80z,z\x80{,}\x7f~'}
def nonzero(E): return {k:v for k,v in nf(E).items() if k!=-1}
def homs(E,lines,v):
    """colour-respecting homomorphisms to a plane, by removing one vertex at a time"""
    import numpy as np
    A=np.zeros((v,v),dtype=np.int64)
    for j,l in enumerate(lines): A[l,j]=1
    T=[(((0,p),(1,l)),A) for p,l in E]; vs={x for t,_ in T for x in t}; res=1
    while vs:
        b=min(vs,key=lambda u:len({x for t,_ in T if u in t for x in t}))
        I=[t for t in T if b in t[0]]; T=[t for t in T if b not in t[0]]
        out=sorted({x for t,_ in I for x in t}-{b}); ix={x:i for i,x in enumerate(out+[b])}; a=[]
        for t,m in I: a+=[m,[ix[x] for x in t]]
        T.append((tuple(out),np.einsum(*a,[ix[x] for x in out],optimize=True))); vs.discard(b)
    for _,a in T: res*=int(a)
    return res
if __name__=="__main__":
    if len(sys.argv)>1:
        for i,line in enumerate(open(sys.argv[1],encoding='latin-1')):
            if i%int(sys.argv[3])==int(sys.argv[2]):
                r=nonzero(parse(line)[1])
                if r: print(i,[(irr[k][1].number_of_nodes(),v) for k,v in r.items()],line.strip())
    else:
        fano=[[i,(i+1)%7,(i+3)%7] for i in range(7)]; N=2
        for name,line in FOUND.items():
            E=parse(line)[1]; r=nf(E)
            G=nx.Graph([((0,p),(1,l)) for p,l in E]); assert nx.check_planarity(G)[0]
            want=r[-1]
            for k,v in r.items():
                if k!=-1: want+=v*homs([(a[1],b[1]) if a[0]==0 else (b[1],a[1]) for a,b in irr[k][1].edges()],fano,7)
            got=homs(E,fano,7); assert got==want
            print(name,'|',[(irr[k][1].number_of_nodes(),v) for k,v in r.items() if k!=-1],'| order 2:',got)
