"""The case analyses of Sections 6 and 7. Standard library only.

  python3 check_cases.py       the 24 case analyses on 13 vertices, in about a second
  python3 check_cases.py all   also the 368 on 14 vertices

Each line of a data file names a target, a start that is settled before it (both in graph6) and a tree of cases:
  [0, [_, copy], []]           the target is at these places
  [1, [_, copy], branches]     its edges are there; one branch for each pair of its vertices that may still be adjacent
  [2, [x, y], branches]        x and y are not adjacent; one branch for each place their common neighbour can have
  [3, [x, y], branches]        the same, after a first branch in which x and y are adjacent
"""
import json, sys
from pathlib import Path

D = Path(__file__).resolve().parent / 'rules'
sys.setrecursionlimit(10000)


def graph(s):
    n = ord(s[0]) - 63
    bits = [(ord(c) - 63) >> k & 1 for c in s[1:] for k in range(5, -1, -1)]
    a, k = [set() for _ in range(n)], 0
    for j in range(n):
        for i in range(j):
            if bits[k]:
                a[i].add(j); a[j].add(i)
            k += 1
    return a


def near(a, x, y):
    """Distance at most 3: a further edge xy would give a cycle of length at most 4."""
    return x == y or y in a[x] or bool(a[x] & a[y]) or any(a[w] & a[y] for w in a[x])


class State:
    """Distinct vertices of the Moore graph, with the edges and the nonadjacent pairs known so far."""
    def __init__(self, a, no):
        self.a, self.no = [set(s) for s in a], set(no)

    def copy(self):
        return State(self.a, self.no)

    def apart(self, x, y):
        return y not in self.a[x] and (frozenset((x, y)) in self.no or near(self.a, x, y))

    def join(self, *pairs):
        """The state with these edges added, or None if that cannot happen."""
        s = self.copy()
        for x, y in pairs:
            if y in s.a[x]:
                continue
            if s.apart(x, y):
                return None
            s.a[x].add(y); s.a[y].add(x)
        return s

    def separate(self, x, y):
        self.no.add(frozenset((x, y)))


def prove(target, tree, s):
    kind, d, branches = tree
    branches = iter(branches)
    s = s.copy()
    cases = 0
    if kind <= 1:
        m = d[1:]
        n = len(target)
        assert len(m) == n == len(set(m)) and all(0 <= v < len(s.a) for v in m)
        assert all(m[j] in s.a[m[i]] for i in range(n) for j in target[i]), 'edge missing'
        for i in range(n):
            for j in range(i):
                x, y = m[i], m[j]
                if j in target[i]:
                    continue
                assert y not in s.a[x], 'extra edge'
                t = s.join((x, y))
                if t is not None:
                    assert kind == 1, 'pair not known to be nonadjacent'
                    cases += prove(target, next(branches), t)
                    s.separate(x, y)
        cases += 1
    else:
        x, y = d
        assert x != y and y not in s.a[x]
        if kind == 3:
            cases += prove(target, next(branches), s.join((x, y)))
            s.separate(x, y)
        assert s.apart(x, y)
        for z in range(len(s.a)):
            if z not in (x, y):
                t = s.join((z, x), (z, y))
                if t is not None:
                    cases += prove(target, next(branches), t)
        z = len(s.a)
        t = State(s.a + [{x, y}], s.no)
        t.a[x].add(z); t.a[y].add(z)
        cases += prove(target, next(branches), t)
    assert next(branches, None) is None, 'unused branch'
    return cases


def run(files, settled):
    lines = [l.split(' ', 2) for f in files for l in open(D / f)]
    done, most, waiting = 0, 0, lines
    while waiting:
        later = []
        for t, start, tree in waiting:
            if start not in settled:
                later.append((t, start, tree)); continue
            a = graph(start)
            no = [frozenset((i, j)) for i in range(len(a)) for j in range(i) if j not in a[i]]
            most = max(most, prove(graph(t), json.loads(tree), State(a, no)))
            settled.add(t); done += 1
        assert len(later) < len(waiting), ('start not settled', [l[1] for l in later][:5])
        waiting = later
    return done, most


if __name__ == '__main__':
    # Starts: the stiff graphs on at most 12 vertices, the graph L of Theorem 1.3, and a 13-vertex graph that is not stiff.
    settled = {'I?`acgwg_', 'L??ED@OICHeoRO', 'L??CB@Wp?kD_k?'}
    settled |= {l.split()[0] for l in open(D / 's3.12.txt')}
    n, most = run(['pf13_0.txt', 'pf13a.txt', 'pf13b.txt', 'pf13c_7_20000_4.txt'], settled)
    print(f'all {n} case analyses on 13 vertices proved, at most {most} final cases')
    if sys.argv[1:] == ['all']:
        n, most = run(['c14all.txt', 'miss14.txt', 'one14.txt'], settled)
        print(f'all {n} case analyses on 14 vertices proved, at most {most} final cases')
