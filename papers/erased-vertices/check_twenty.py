"""A set of 20 vertices of the Hoffman-Singleton graph that contains no pair set and can be restored in two ways."""
from check_erased import hs, moore
from check_hs import second
A = hs(); assert moore(A)
S = {0,1,2,5,7,11,14,16,17,19,20,21,22,24,28,34,36,41,44,48}
pairs = [(A[a] ^ A[b]) - {a, b} for a in range(50) for b in range(a)]
assert len(S) == 20 and all(len(P) == 12 and not P <= S for P in pairs)
B = second(A, S)
assert B and moore(B) and all(A[v]-S == B[v]-S for v in range(50) if v not in S)
ta = sorted(sorted(A[x]-S) for x in S); tb = sorted(sorted(B[x]-S) for x in S)
print('second restoration found; the traces differ:', ta != tb)
