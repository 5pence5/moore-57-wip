import sys,pynauty,pickle,collections
def g6(s):
    n=ord(s[0])-63;b=''.join(format(ord(c)-63,'06b') for c in s[1:]);a=[0]*n;k=0
    for j in range(1,n):
        for i in range(j):
            if b[k]=='1':a[i]|=1<<j;a[j]|=1<<i
            k+=1
    return a
def pg(a):
    n=len(a);return pynauty.Graph(n,adjacency_dict={i:[j for j in range(n) if a[i]>>j&1] for i in range(n)})
def canon(a):
    l=pynauty.canon_label(pg(a));pos={v:i for i,v in enumerate(l)};n=len(a);c=[0]*n
    for i in range(n):
        for j in range(n):
            if a[i]>>j&1:c[pos[i]]|=1<<pos[j]
    return tuple(c),l   # canonical vertex i is l[i]
def core(a):
    al=(1<<len(a))-1;ch=1
    while ch:
        ch=0
        for v in range(len(a)):
            if al>>v&1 and bin(a[v]&al).count('1')<3:al^=1<<v;ch=1
    return al
def to6(a):
    n=len(a);b=''.join(str(a[i]>>j&1) for j in range(1,n) for i in range(j));b+='0'*(-len(b)%6)
    return chr(n+63)+''.join(chr(63+int(b[i:i+6],2)) for i in range(0,len(b),6))
def load(f):
    return [list(map(int,l.split()))[1:] for l in open(f)]
if __name__=='__main__':
    names={}
    for n in (10,12,13):
        for l in open(f's3.{n}.txt'):
            s=l.split()[0];names[canon(g6(s))[0]]=s
    for f in sys.argv[1:]:
        c=collections.Counter();cl=set()
        for a in load(f):
            if core(a):c['core']+=1;continue
            k=canon(a)[0];c[names.get(k) or '?'+to6(a)]+=1;cl.add(k)
        print(f,len(cl),c)
