"""Exact arithmetic for working paper 4. Python 3.10 or later, standard library only."""
from fractions import Fraction
from math import comb, prod

if not __debug__:
    raise SystemExit("Run without -O. The checks use assertions.")

lower = lambda w: Fraction(57 * w * w, w + 56 * 55)
# Section 3: d = rank(A - I + J) modulo 3, w = d - 57
up3 = lambda d: comb(d, 2) - 89376 - 110 + d - 57
# Section 4: r = rank(A - 2I) modulo 5, w = r - 58
up5 = lambda r: comb(r + 1, 2) - 92625 - 1596
assert all(lower(d - 57) > up3(d) for d in range(57, 429)) and lower(372) < up3(429)
assert all(lower(r - 58) > up5(r) for r in range(58, 440)) and lower(382) < up5(440)
for name, x, lo, hi in (("d", 428, lower(371), up3(428)), ("d", 430, lower(373), up3(430)),
                        ("r", 439, lower(381), up5(439)), ("r", 441, lower(383), up5(441))):
    print(f"{name} = {x}: rank at least {float(lo):.1f}, at most {hi}")

# Section 6: 2 s_2(A R^T) = e^2 + e - (sum of 3250 numbers that are 1 modulo 4)
e = 3250 * 57 // 2
assert e == 92625 and (e * e + e - 3250) % 4 == 0 and (57 * pow(7, 1729, 8)) % 8 == 7 and (1 - 1730) % 8 == 7

# Section 8: the 57 inequalities, as products of phi(0), ..., phi(k)
phi = [Fraction(207480 - 3640 * k, 455 + k) for k in range(58)]
assert phi[57] == 0 and all(phi[k] == 456 - Fraction(4096 * k, 455 + k) for k in range(58))
P, q = Fraction(12148, 25), Fraction(493, 500)
assert all(prod(phi[:k + 1]) <= P ** (k + 1) * q ** (k * (k + 1)) for k in range(57))
pairs = Fraction(185250 * (456 ** 2 - 64 ** 2), 975 ** 2)
assert pairs > 39722  # rounding down only weakens the bound
assert (975 / P) ** 1520 * (1 / q) ** 39722 > 2 ** 2335
print("57 inequalities hold, and the short lower bound exceeds 2^2335")

D = lambda r3, r5: 13 * 3 ** (r3 - 1) * 5 ** r5
odd3, odd5 = range(431, 1522, 2), range(441, 1522, 2)
assert D(431, 709) < 2 ** 2332 and D(597, 597) < 2 ** 2335
assert min(a + b for a in odd3 for b in odd5 if D(a, b) > 2 ** 2335) == 1142
assert min(max(a, b) for a in odd3 for b in odd5 if D(a, b) > 2 ** 2335) == 599

# Section 9: consequences of the bound 2^2951.13, using only the weaker 2^2951
assert D(753, 753) < 2 ** 2945 and D(431, 975) < 2 ** 2950 and D(1213, 441) < 2 ** 2950
ok = [(a, b) for a in odd3 for b in odd5 if D(a, b) > 2 ** 2951]
assert min(a + b for a, b in ok) == 1408 and min(max(a, b) for a, b in ok) == 755
assert min(b for a, b in ok if a == 431) == 977 and min(a for a, b in ok if b == 441) == 1215
print("Consequences: sums 1142 and 1408, larger ranks 599 and 755")
