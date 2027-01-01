"""Count completions with individual signs. No external inputs."""
from itertools import permutations
from collections import Counter
from verify import sign_lines

def test(n,delete):
    T=[[(i+j)%n for j in range(n)] for i in range(n)]
    signs=sign_lines(T)
    m=n//2
    S={(i,j) for i in range(n) for j in range(n) if i+j<m-delete or i+j>=n+m}
    cand=[[p for p in permutations(range(n)) if all(p[j]==T[i][j] for j in range(n) if (i,j) in S)] for i in range(n)]
    r=sorted(range(n),key=lambda i:len(cand[i]))
    A=[None]*n
    used=[0]*n
    def gen(d):
        if d==n:
            yield sign_lines(A)
            return
        i=r[d]
        for p in cand[i]:
            if any(used[j]>>a&1 for j,a in enumerate(p)):continue
            A[i]=p
            for j,a in enumerate(p):used[j]|=1<<a
            yield from gen(d+1)
            for j,a in enumerate(p):used[j]^=1<<a
    c=Counter(gen(0))
    total=sum(c.values())
    if delete==0:assert (total,c[signs])==(1,1)
    else:
        assert (total,c[signs])=={3:(4,1),4:(32,1),5:(288,8),6:(12160,1)}[n]
    for h in range(1,4):
        for prefix in {s[0][:h] for s in c}:
            count=sum(v for s,v in c.items() if s[0][:h]==prefix)
            assert count>=2**max(0,n*n//4-len(S)-2*h)
    print(f"n={n}, clues={len(S)}, completions={total}, distinct profiles={len(c)}, cyclic profile={c[signs]}")
if __name__=='__main__':
    for n in range(3,7):
        for delete in range(2):test(n,delete)
    print("Passed.")
