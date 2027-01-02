import networkx as nx, re, itertools, ast, json
def load(a):
    L=open(f"c_{a}.txt").read().split("\n")[:-1]; out=[]
    for i in range(0,len(L),2):
        if L[i+1].startswith(".fin"): out.append((i//2,ast.literal_eval(L[i])))
    return out
def graphs(s):
    G=nx.Graph();H=nx.Graph()
    for a,x in enumerate(s):
        for b,p in x:
            G.add_edge(a,b)
            for i,j in enumerate(p): H.add_edge((a,i),(b,j))
    return G,H
def lcf(n,l):
    G=nx.cycle_graph(n)
    for i in range(n): G.add_edge(i,(i+l[i%len(l)])%n)
    return G
if __name__=="__main__":
    s=load("4_2")[0][1];G,H=graphs(s);N=80
    print(nx.girth(H),nx.diameter(H))
    import time;t=time.time()
    for L in (2,4,8):
        odd=[x for x in range(-39,40,2) if abs(x)>=9]
        found=[]
        def rec(c):
            if time.time()-t>60:return
            i=next((i for i in range(L) if c[i] is None),None)
            if i is None:
                g=lcf(N,c)
                if nx.is_regular(g) and nx.girth(g)==10 and nx.diameter(g)==8 and nx.faster_could_be_isomorphic(g,H) and nx.is_isomorphic(g,H): found.append(list(c))
                return
            for x in odd:
                j=(i+x)%L
                if c[j] is None and j!=i:
                    c[i]=x;c[j]=-x;rec(c);c[i]=c[j]=None
                    if found:return
        rec([None]*L); print(L,found[:3],time.time()-t)
        if found:break
