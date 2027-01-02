"""The counting step for 13 vertices, in exact rationals. Writes each count on <= 13 vertices as a nonnegative
combination of known nonnegative counts plus a constant >= 0, with a positive part. The linear program only
suggests the combination; the identity and signs are checked with Fractions. Usage: exact13.py c13.pkl (from counts.py 13 57)"""
import pickle,numpy as np,time,sys
from fractions import Fraction as Fr
from multiprocessing import Pool
from scipy.optimize import linprog
k,free,out=pickle.load(open(sys.argv[1],'rb'));G,Z=zip(*out);n=k*k+1;c=n*k*56**2*55;nf=7
def core(a):
    al=(1<<len(a))-1;ch=True
    while ch:
        ch=False
        for v in range(len(a)):
            if al>>v&1 and bin(a[v]&al).count('1')<3: al^=1<<v;ch=True
    return al
# rows in units of c: const/c, coefficients of p/c, f1/c, ...
row=lambda z:(Fr(z.get(0,0),c),)+tuple(Fr(z.get(i+1,0)) for i in range(nf))
tgt={}
for a,z in zip(G,Z):
    if core(a)==0: tgt[row(z)]=tgt.get(row(z),0)+1
al={row(z) for z in Z}
u=lambda d:tuple(Fr(d.get(i,0)) for i in range(nf+1))
S=[u({0:1,1:-1}),u({0:k-4,1:1,2:-1}),u({0:k-3,3:-1}),u({0:1,1:-1,4:-1}), # parity theorem, Propositions 4.2 and 4.3, Theorem 1.3 of the paper
   u({0:k-4,1:1,3:-1,4:1}),u({0:k-4,1:1,7:-1}),u({0:k-3,3:-1,6:-1}),u({0:k-5,1:2,6:-1}),u({0:k-5,1:2,4:1,7:-1})] # the new five
assert all(s in al for s in S); ns=len(S)
W=[u({i:1}) for i in range(1,nf+1)]+[r for r in al if len([x for x in r if x])<=5 and r[0]<=k and min(r[1:])<0 and r not in S]
W=S+W;A=np.array([[float(x) for x in r] for r in W]);d=np.array([1e-3]*ns+[0]*(len(W)-ns))
UB=[0,1,k-3,k-3,1,k-3,k-3,k-3] # each follows from a row of S or W (asserted below)
F4=u({0:k-4,1:1,2:-1,5:-1}); assert F4 in al
def cert(h):
    if h[0]+sum(min(x,0)*b for x,b in zip(h[1:],UB[1:]))>0: return True
    hf=np.array([float(x) for x in h]);m=abs(hf).max()
    r=linprog(hf[1:]/m,A_ub=-A[:,1:],b_ub=A[:,0]-d,bounds=[(None,None)]*nf,method='highs-ds')
    if r.status:return None
    lam=-r.ineqlin.marginals;B=[i for i in range(len(W)) if lam[i]>1e-13]
    # exact solve sum lam_i W_i[1:] = h[1:]
    M=[[W[i][j] for i in B]+[h[j]] for j in range(1,nf+1)];piv=[];rr=0
    for col in range(len(B)):
        p=next((i for i in range(rr,nf) if M[i][col]),None)
        if p is None:return None
        M[rr],M[p]=M[p],M[rr];q=M[rr][col];M[rr]=[x/q for x in M[rr]]
        for i in range(nf):
            if i!=rr and M[i][col]: q=M[i][col];M[i]=[x-q*y for x,y in zip(M[i],M[rr])]
        rr+=1
    if any(M[i][-1] for i in range(rr,nf)):return None
    l=[M[i][-1] for i in range(len(B))];mu=h[0]-sum(a*W[i][0] for a,i in zip(l,B))
    if min(l+[0])<0 or mu<0:return None
    assert all(h[j]==sum(a*W[i][j] for a,i in zip(l,B)) for j in range(1,nf+1))
    return mu>0 or any(a>0 and i<ns for a,i in zip(l,B))
if __name__=='__main__':
    t=time.time();H=list(tgt);print('formulas',len(H),'graphs',sum(tgt.values()),'constraints',len(W),flush=True)
    with Pool(4) as p: r=p.map(cert,H,chunksize=50)
    bad=[h for h,x in zip(H,r) if not x];print('certified graphs',sum(tgt[h] for h,x in zip(H,r) if x),'left',[(tgt[h],{i:str(x) for i,x in enumerate(h) if x}) for h in bad][:12],len(bad),round(time.time()-t))
