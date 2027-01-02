"""Checks for Section 6 of working paper 4: the determinant lemma modulo 8 on random matrices, and the steps of the
theorem on the Petersen and Hoffman--Singleton graphs. Needs NumPy and SymPy."""
import random
from itertools import combinations
import numpy as np
import sympy
from sympy import ZZ, Matrix
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.matrices import DomainMatrix

det = lambda M: int(DomainMatrix.from_Matrix(Matrix(M)).convert_to(ZZ).det())
s2 = lambda F: (int(np.trace(F)) ** 2 - int(np.trace(F @ F))) // 2


def inverse8(K):
    """Inverse modulo 8 of an integer matrix with odd determinant."""
    n = len(K)
    M = np.hstack([K % 8, np.eye(n, dtype=int)])
    for j in range(n):
        i = next(i for i in range(j, n) if M[i, j] % 2)
        M[[i, j]] = M[[j, i]]
        M[j] = M[j] * pow(int(M[j, j]), -1, 8) % 8
        for i in range(n):
            if i != j:
                M[i] = (M[i] - M[i, j] * M[j]) % 8
    return M[:, n:]


random.seed(1)
tested = 0
while tested < 300:
    n = random.choice([2, 4, 6, 8])
    L = np.array([[random.randrange(-4, 5) for _ in range(n)] for _ in range(n)])
    D = det(L + L.T)
    if D % 2:
        assert D % 8 == (1 - n + 4 * s2(inverse8(L - L.T) @ L.T)) % 8
        tested += 1
print("Lemma holds on", tested, "random matrices")

V = list(combinations(range(5), 2))
petersen = np.array([[int(not set(a) & set(b)) for b in V] for a in V])
hs = np.zeros((50, 50), int)
for h in range(5):
    for j in range(5):
        for a, b in [(5*h + j, 5*h + (j+1) % 5), (25 + 5*h + j, 25 + 5*h + (j+2) % 5)]:
            hs[a, b] = hs[b, a] = 1
        for i in range(5):
            a, b = 5*h + j, 25 + 5*i + (h*i + j) % 5
            hs[a, b] = hs[b, a] = 1

# k is the degree, even and odd are the other two eigenvalues
for name, A, k, even, odd in (("Petersen", petersen, 3, -2, 1), ("Hoffman-Singleton", hs, 7, 2, -3)):
    n = len(A)
    assert (A @ A + A == (k - 1) * np.eye(n, dtype=int) + 1).all()
    R = np.triu(A, 1)
    out, into, e = R.sum(1), R.sum(0), int(R.sum())
    assert 2 * s2(A @ R.T) == e * e + e - int((out**2 + into**2).sum())
    # den * P is an integer matrix, where P projects onto the eigenspace of the even eigenvalue
    den = (even - odd) * n
    num = n * (A - odd * np.eye(n, dtype=int)) - (k - odd)
    if den < 0:
        den, num = -den, -num
    g = int(np.gcd.reduce(num.flatten()))
    g = int(np.gcd(g, den))
    den, num = den // g, num // g
    assert den % 2
    snf = smith_normal_form(Matrix(num.tolist()), domain=ZZ)
    gamma = 1
    for i in range(n):
        if snf[i, i]:
            gamma *= den // int(np.gcd(den, abs(int(snf[i, i]))))
    m = int(np.trace(num)) // den
    size, top = n - m, k * odd ** (n - m - 1)
    # det(Gamma) = det(Y^T Y), and top * det(Y^T Y) = 1 - size + 4 s_2(A R^T) modulo 8
    assert gamma * top % 8 == (1 - size + 4 * s2(A @ R.T)) % 8
    print(name, "determinant", sympy.factorint(gamma), "is", gamma % 8, "modulo 8, as predicted")
