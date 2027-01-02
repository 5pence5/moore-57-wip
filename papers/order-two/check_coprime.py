"""Check the two numerical statements at the end of Section 6.

python3 check_coprime.py                      the search for 2-Frobenius groups of order below 10^6
python3 check_coprime.py CharThTechPDS.tex srgtab1.html srgtab2.html ...
    also compares Theorem 6.2 with Brouwer's tables (saved pages for 1 to 1300 vertices) and with
    Appendix C of Nelson and Swartz (TeX source of arXiv:2507.23039v3)."""
import html, re, sys
from math import gcd, isqrt

LIMIT = 10**6


def parameters(n, f):
    """All (k, lam, mu, r, s) with n vertices, integers r > s of multiplicities f and n - 1 - f, in either
    order, and gcd(n, r - s) = 1. Uses only that the traces of A and A^2 are 0 and nk."""
    found = set()
    for f, g in ((f, n - 1 - f), (n - 1 - f, f)):
        s = -1
        while g * s * s < n * n // 2:          # g s^2 <= nk - k^2 <= n^2 / 4
            # k = -(f r + g s) and f r^2 + g s^2 + k^2 - n k = 0: a quadratic in r
            a, b, c = f * f + f, 2 * f * g * s + n * f, g * g * s * s + g * s * s + n * g * s
            d = b * b - 4 * a * c
            if d >= 0 and isqrt(d) ** 2 == d:
                for e in {isqrt(d), -isqrt(d)}:
                    if (e - b) % (2 * a) == 0:
                        r = (e - b) // (2 * a)
                        k = -(f * r + g * s)
                        mu = k + r * s
                        if r > s and 0 < mu < k < n - 1 and mu + r + s >= 0 and gcd(n, r - s) == 1:
                            found.add((k, mu + r + s, mu, r, s))
            s -= 1
    return found


def two_frobenius():
    """Orders (|A|, |B|, |C|) with n odd and below LIMIT that pass the conditions in the text."""
    for c in range(3, 40, 2):
        for a0 in range(3, LIMIT, 2):
            a = a0**c
            if a * c * (2 * c + 1) >= LIMIT:
                break
            for b in range(2 * c + 1, LIMIT // (a * c) + 1, 2 * c):
                if (a - 1) % b == 0 and gcd(a * c, b) == 1:
                    yield a, b, c


def factors(n):
    out, p = {}, 2
    while n > 1:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    return out


def frobenius(n, f):
    """Can a multiplicity f be m - 1 for the kernel order m of a Frobenius group of odd order n?"""
    m = f + 1
    if n % m or n % 2 == 0 or m in (1, n):
        return False
    c = n // m
    return all((p**e - 1) % c == 0 for p, e in factors(m).items())


def brouwer(pages):
    rows = set()
    for page in pages:
        last = None
        for row in re.findall(r"<tr bgcolor[^>]*>(.*?)</tr>", open(page, encoding="utf8").read(), re.S):
            cell = [html.unescape(re.sub("<[^>]*>", "", re.sub("<sup>", "^", x))).replace("\xa0", "").strip()
                    .replace("\u2013", "-") for x in re.findall(r"<td>(.*?)</td>", row, re.S)]
            if len(cell) < 7:
                continue
            last = cell[1] or last
            try:
                r, s = int(cell[5].split("^")[0]), int(cell[6].split("^")[0])
            except ValueError:
                continue                       # irrational eigenvalues
            rows.add((int(last), int(cell[2]), int(cell[3]), int(cell[4]), r, s, "-" in cell[0]))
    return rows


triples = list(two_frobenius())
hits = [(a, b, c, a * b * c) + x for a, b, c in triples for x in sorted(parameters(a * b * c, a * (b - 1)))]
print(len(triples), "orders of 2-Frobenius type below", LIMIT, "; parameter sets:", hits)
assert {h[3:7] for h in hits} == {(27951, 4030, 533, 589), (27951, 23920, 20478, 20424)}

if len(sys.argv) > 2:
    text = open(sys.argv[1]).read()
    text = text[text.index("We now provide all successful computations"):]
    table = {tuple(map(int, m)) for m in re.findall(r"\$\((\d+), *(\d+), *(\d+), *(\d+)\)\$", text)}
    rows = [x for x in brouwer(sys.argv[2:]) if 2 * x[1] < x[0] and 0 < x[3] < x[1] and gcd(x[0], x[4] - x[5]) == 1]
    left = []
    for n, k, lam, mu, r, s, none in rows:
        f = (-k - s * (n - 1)) // (r - s)
        if frobenius(n, f) or frobenius(n, n - 1 - f):
            left.append((n, k, lam, mu, none))
    listed = [x for x in table if gcd(x[0], isqrt((x[2] - x[3]) ** 2 + 4 * (x[1] - x[3]))) == 1]
    rest = [x for x in left if x[:4] not in table]
    print(len(rows), "parameter sets,", len(left), "left;", len(listed), "of them in Appendix C;",
          "missing from ours:", set(listed) - {x[:4] for x in left})
    print("not in Appendix C:", sorted(rest))
