"""The exchange on the known triangle-free graphs with 50, 56 and 77 vertices.
For each largest independent set C: the sets D of the same size with |C - D| = k ("planes"), whether they
form a symmetric design, whether the exchange is strongly regular and isomorphic to the first graph."""
import itertools, networkx as nx
from collections import Counter
def golay_s3622():
    # extended Golay code from the cyclic code of length 23
    g=0b101011100011; code=[0]
    for i in range(12): code+=[c^(g<<i) for c in code]
    code=[c|((bin(c).count('1')&1)<<23) for c in code]
    oct_=[c for c in code if bin(c).count('1')==8]
    a,b=23,22
    hexs=[frozenset(i for i in range(22) if c>>i&1) for c in oct_ if c>>a&1 and c>>b&1]
    assert len(hexs)==77
    return hexs
def graphs():
    h=golay_s3622()
    g77=nx.Graph((i,j) for i,j in itertools.combinations(range(77),2) if not h[i]&h[j])
    keep=[i for i in range(77) if 0 not in h[i]]
    g56=nx.convert_node_labels_to_integers(g77.subgraph(keep))
    hs=nx.convert_node_labels_to_integers(nx.hoffman_singleton_graph())
    return [(hs,(50,7,0,1),15,2,3),(g56,(56,10,0,2),16,2,4),(g77,(77,16,0,4),21,2,6)]
def srg(g,p):
    v,k,l,m=p
    if len(g)!=v or any(d!=k for _,d in g.degree()): return False
    n={x:set(g[x]) for x in g}
    return all(len(n[x]&n[y])==(l if y in n[x] else m) for x,y in itertools.combinations(g,2))
def cocliques(g,c,m,tmp="/tmp/coq"):
    """all independent sets of size c in which every outside vertex has exactly m neighbours (C program)"""
    import subprocess,os
    src=r"""
#include <stdio.h>
#include <string.h>
typedef unsigned __int128 B; int n,c,m; B nb[128];
static int pc(B x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
static int lo(B x){unsigned long long a=x; return a?__builtin_ctzll(a):64+__builtin_ctzll((unsigned long long)(x>>64));}
void rec(B in,B cand,int sz){ /* in chosen, cand undecided, rest outside */
  if(sz>c||sz+pc(cand)<c) return;
  B o=(((B)1<<n)-1)&~in&~cand; int best=999; B bs=0;
  while(o){int i=lo(o);o&=o-1;int h=pc(nb[i]&in);B q=nb[i]&cand;int r=pc(q);
    if(h>m||h+r<m) return; if(h==m){ if(q){rec(in,cand&~q,sz);return;} continue;}
    if(h+r==m){int j=lo(q);rec(in|((B)1<<j),cand&~((B)1<<j)&~nb[j],sz+1);return;}
    if(r<best){best=r;bs=q;}}
  if(!cand){ if(sz==c) printf("%llu %llu\n",(unsigned long long)in,(unsigned long long)(in>>64)); return;}
  int j=lo(bs?bs:cand); B b=(B)1<<j;
  rec(in|b,cand&~b&~nb[j],sz+1); rec(in,cand&~b,sz);}
int main(){scanf("%d %d %d",&n,&c,&m);int x,y;while(scanf("%d %d",&x,&y)==2){nb[x]|=(B)1<<y;nb[y]|=(B)1<<x;} rec(0,((B)1<<n)-1,0);}
"""
    open(tmp+".c","w").write(src); subprocess.check_call(["gcc","-O2","-w","-o",tmp,tmp+".c"])
    inp=f"{len(g)} {c} {m}\n"+"\n".join(f"{x} {y}" for x,y in g.edges())
    r=subprocess.run([tmp],input=inp,capture_output=True,text=True).stdout.split()
    return [int(r[i])|int(r[i+1])<<64 for i in range(0,len(r),2)]
if __name__=="__main__":
    for g,p,c,r,m in graphs():
        assert srg(g,p)
        S=cocliques(g,c,m); k=p[1]
        pc=lambda x: bin(x).count('1')
        print(p,"independent sets of size",c,":",len(S), "overlaps from one set", sorted(Counter(pc(S[0]&t) for t in S).items()))
        res=Counter()
        for C in S[:3]:
            D=[t for t in S if pc(C&~t)==k]
            P=[C&~t for t in D]
            # all families of c planes forming a symmetric design: pairwise meeting in k - r^2
            H=nx.Graph(); H.add_nodes_from(range(len(D)))
            H.add_edges_from((i,j) for i,j in itertools.combinations(range(len(D)),2) if pc(P[i]&P[j])==k-r*r)
            fam=[q for q in nx.find_cliques(H) if len(q)==c] if len(D)>c else ([list(range(len(D)))] if len(D)==c and H.number_of_edges()==c*(c-1)//2 else [])
            oks=[]
            for q in fam[:4]:
                h=nx.Graph(); Cs=[i for i in g if C>>i&1]; Y=[i for i in g if not C>>i&1]
                h.add_nodes_from(Y); h.add_edges_from((x,y) for x,y in g.edges() if x in set(Y) and y in set(Y))
                for j,i in enumerate(q):
                    L=D[i]&~C
                    h.add_edges_from((('n',j),y) for y in Y if L>>y&1)
                oks.append((srg(h,p), nx.faster_could_be_isomorphic(g,h)))
            res[(len(D),tuple(sorted(Counter(pc(a&b) for a,b in itertools.combinations(P,2)).items())),len(fam),tuple(oks))]+=1
        for x,y in res.items(): print("   sets:",y,"| planes",x[0],"| planes meet in",x[1],"| designs",x[2],"| (strongly regular, could be isomorphic)",x[3])
