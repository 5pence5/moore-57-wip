"""Counts homomorphisms from the cube graph to the incidence graphs of two symmetric designs with 31
points: the points and hyperplanes of PG(4,2), and the design of
the squares modulo 31, where point p lies in block b if b - p is a non-zero square."""
import numpy as np

points = range(1, 32)
space = np.array([[1 - bin(p & h).count("1") % 2 for h in points] for p in points], dtype=np.int64)
squares = {x * x % 31 for x in range(1, 31)}
paley = np.array([[int((h - p) % 31 in squares) for h in range(31)] for p in range(31)], dtype=np.int64)

def design(A, r, lam):
    off = A @ A.T - lam * np.ones_like(A @ A.T)
    return (off == (r - lam) * np.eye(len(A), dtype=int)).all()

def cube(A):
    # four vertices of the cube are points, each of the other four is joined to three of them
    def half(A):
        T = np.einsum("ai,bi,ci->abc", A, A, A)
        return int(np.einsum("abc,abd,acd,bcd->", T, T, T, T, optimize=True))
    return half(A) + half(A.T)

assert design(space, 15, 7) and design(paley, 15, 7)
a, b = cube(space), cube(paley)
print("PG(4,2):", a, " squares modulo 31:", b)
assert (a, b) == (364248450, 364307970)
print("all checks passed")
