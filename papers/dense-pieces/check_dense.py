"""Checks for paper 23: the five graphs of Theorem 1.3, the inequality behind Theorems 1.1 and 1.2,
the constants in the table, and samples of hooked cycles. Standard library only."""
from math import factorial
import sample_cycles as sc

W1 = "01 05 0a 16 1b 23 27 2c 34 38 3d 49 4e 57 58 68 69 79 ac ad bd be ce".split()
W2 = "01 05 0a 16 1b 23 27 2c 34 38 3d 49 4e 57 58 68 69 79 ad ae bc bd ce".split()
petersen = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
hexa = lambda es: [(int(e[0], 16), int(e[1], 16)) for e in es]
graphs = {"Petersen": petersen, "W1": hexa(W1), "W2": hexa(W2), "W3": hexa(W1 + ["9a"]), "W4": hexa(W1 + ["6c", "7b"])}
for name, es in graphs.items():
    n = 1 + max(map(max, es))
    A = [set() for _ in range(n)]
    for a, b in es:
        A[a].add(b); A[b].add(a)
    assert all(len(A[a] & A[b]) == 0 for a, b in es), "triangle"
    assert all(len(A[a] & A[b]) <= 1 for a in range(n) for b in range(a)), "four-cycle"
    assert min(map(len, A)) >= 3
    print(name, n, "vertices", len(es), "edges, girth at least five, minimum degree", min(map(len, A)))

good = [k for k in range(5, 200) if (k - 1) ** 2 * (k - 2) * (k - 5) > k**3]
assert good == list(range(7, 200))
print("the inequality for Moore graphs fails to hold exactly from degree 7 on")
# Theorem 1.6: every proper part T of the eight inner places meets at least 2|T| edges of the pattern
P = [(0, 2), (2, 3), (3, 1), (0, 4), (4, 5), (5, 1), (0, 6), (6, 7), (7, 1)] + [(i, i + 6) for i in range(2, 8)]
assert all(sum((1 << a | 1 << b) & T > 0 for a, b in P) >= 2 * bin(T).count("1") for T in range(255))
print("the pattern of Theorem 1.6 is balanced")
for h, m, c in ((6, 3, 1.76), (4, 2, 1.31)):
    assert c**h < factorial(h - 1) / (2 * (m - 1)) < (c + 0.02) ** h
print("constants 1.76 and 1.31 agree with the formula")

sc.random.seed(1)
A, n = sc.polarity(13); sc.run("polarity q=13", A, n, 2, 6, 3, 20)
A, n = sc.plane(13); sc.run("plane", A, n, 2, 6, 3, 100)
A, n = sc.wq(7); sc.run("W(7)", A, n, 3, 4, 2, 300)
print("every union of disjoint cycles was a D-core")
