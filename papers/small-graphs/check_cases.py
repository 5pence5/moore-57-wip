"""The 67 case analyses of Section 6 (Theorem 1.1, parts 3 and 4). Standard library only for the first five.

Each entry of cases13.json and cases14.json has a start graph (known to occur), target graphs with one common
count, and a list of pairs whose common neighbours are added in order. Suppose that no target occurs. The program
splits into cases until each one is impossible, which proves that the targets occur.

A state is a graph on distinct vertices of the Moore graph. Every other pair is either known to be nonadjacent or
unknown. An edge between vertices at distance at most 3 would close a cycle of length at most 4.
Whenever a target appears with all its edges, some pair at distance more than 3 in the target must be adjacent,
since otherwise that copy is induced. As a control, each entry of cases13.json must fail without its last pair.

Usage: check_cases.py runs the five of cases13.json. check_cases.py all also runs all 67 with the faster
cases.cpp, which needs g++."""
import json
import subprocess
import sys
import tempfile
from multiprocessing.pool import ThreadPool
from pathlib import Path

sys.setrecursionlimit(10000)


def masks(edges):
    a = [0]*(1+max(map(max, edges)))
    for x, y in edges:
        a[x] |= 1 << y
        a[y] |= 1 << x
    return a


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b


def near(a, x, y):
    """Is the distance from x to y at most 3?"""
    return x == y or a[x] >> y & 1 or bool(a[x] & a[y]) or any(a[z] & a[y] for z in bits(a[x]))


class Target:
    def __init__(self, edges):
        self.a = a = masks(edges)
        self.far = [(i, j) for i in range(len(a)) for j in range(i) if not near(a, i, j)]
        self.order = []
        while len(self.order) < len(a):
            done = sum(1 << v for v in self.order)
            self.order.append(max((v for v in range(len(a)) if not done >> v & 1),
                                  key=lambda v: bin(a[v] & done).count('1')))
        self.before = [[u for u in self.order[:i] if a[v] >> u & 1] for i, v in enumerate(self.order)]

    def copies(self, g):
        """All injective maps to g that preserve edges."""
        m = [0]*len(self.a)

        def rec(d, used):
            if d == len(m):
                yield m
                return
            c = ((1 << len(g))-1) & ~used
            for u in self.before[d]:
                c &= g[m[u]]
            for x in bits(c):
                m[self.order[d]] = x
                yield from rec(d+1, used | 1 << x)
        yield from rec(0, 0)


class Cases:
    def __init__(self, start, targets, pairs):
        self.start, self.pairs = masks(start), pairs
        self.targets = [Target(t) for t in targets]
        self.closed = 0

    @staticmethod
    def join(a, no, x, y):
        """Add the edge xy. Return False if that is impossible."""
        if a[x] >> y & 1:
            return True
        if no[x] >> y & 1 or near(a, x, y):
            return False
        a[x] |= 1 << y
        a[y] |= 1 << x
        return True

    def forced(self, a, no):
        """Some target copy with the fewest pairs that may still be edges: that list, or None if no copy."""
        best = None
        for t in self.targets:
            for m in t.copies(a):
                far = [(m[i], m[j]) for i, j in t.far]
                if any(a[x] >> y & 1 for x, y in far):
                    continue
                free = [(x, y) for x, y in far if not no[x] >> y & 1 and not near(a, x, y)]
                if best is None or len(free) < len(best):
                    best = free
                    if not best:
                        return best
        return best

    def solve(self, a, no, name, changed=True):
        """True if every case ends. name[i] is the vertex that plays the i-th role, or None if it does not exist."""
        if changed:
            free = self.forced(a, no)
            if free is not None:
                for x, y in free:
                    b = a[:]
                    if self.join(b, no, x, y) and not self.solve(b, no[:], name):
                        return False
                    no[x] |= 1 << y
                    no[y] |= 1 << x
                self.closed += 1
                return True
        i = len(name)-len(self.start)
        if i == len(self.pairs):
            return False
        x, y = (name[j] for j in self.pairs[i])
        if x is None or y is None or x == y or a[x] >> y & 1:
            return self.solve(a, no, name+[None], False)
        if a[x] & a[y]:
            return self.solve(a, no, name+[next(bits(a[x] & a[y]))], False)
        if not no[x] >> y & 1:                       # case 1: x and y are adjacent
            b = a[:]
            if self.join(b, no, x, y) and not self.solve(b, no[:], name+[None]):
                return False
            no[x] |= 1 << y
            no[y] |= 1 << x
        for z in range(len(a)):                      # case 2: the common neighbour is a vertex already present
            b = a[:]
            if z not in (x, y) and self.join(b, no, z, x) and self.join(b, no, z, y) and not self.solve(b, no[:], name+[z]):
                return False
        z = len(a)                                   # case 3: it is a new vertex
        a, no = a+[1 << x | 1 << y], no+[0]
        a[x] |= 1 << z
        a[y] |= 1 << z
        return self.solve(a, no, name+[z])

    def run(self):
        n = len(self.start)
        return self.solve(self.start[:], [((1 << n)-1) & ~self.start[i] & ~(1 << i) for i in range(n)], list(range(n)))


def compiled(task):
    """The same case analysis in C++ (cases.cpp)."""
    exe, r = task
    def block(edges):
        a = masks(edges)
        return [len(a), *a]
    data = block(r['seed'])+[len(r['targets'])]+[x for t in r['targets'] for x in block(t)]
    data += [len(r['common_neighbours'])]+[x for p in r['common_neighbours'] for x in p]
    out = subprocess.run([exe], input=' '.join(map(str, data)), capture_output=True, text=True, check=True).stdout.strip()
    return len(r['common_neighbours']), out


def main():
    here = Path(__file__).resolve().parent
    five = json.loads((here/'cases13.json').read_text())
    for r in five:
        pairs = r['common_neighbours']
        c = Cases(r['seed'], r['targets'], pairs)
        assert c.run(), r['count']
        assert not Cases(r['seed'], r['targets'], pairs[:-1]).run(), 'the control should fail'
        print(f"{r['count']}: {len(pairs)} common neighbours, {c.closed} closed cases, proved")
    print('all 5 case analyses proved')
    if sys.argv[1:] == ['all']:
        with tempfile.TemporaryDirectory() as tmp, ThreadPool() as pool:
            exe = str(Path(tmp)/'cases')
            subprocess.run(['g++', '-O2', '-w', '-o', exe, str(here/'cases.cpp')], check=True)
            more = json.loads((here/'cases14.json').read_text())
            for n, out in pool.imap(compiled, [(exe, r) for r in five+more]):
                print(f'{n} common neighbours, {out}')
                assert out.startswith('PROVED')
        print(f'all {len(five+more)} case analyses proved')


if __name__ == '__main__':
    main()
