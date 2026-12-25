"""Independent exhaustive certificates for both sharpness families.

All coefficients are integers. At concrete parameter values we also construct
and verify rational transfers for every EF1 allocation, without any LP solver.
"""
from itertools import permutations, product
from fractions import Fraction
from collections import Counter

I = (0, 1, 2)


class Poly:
    """A polynomial in two independent nonnegative real increments."""
    def __init__(self, c):
        if isinstance(c, int):
            c = {(0, 0): c}
        self.c = {k: v for k, v in c.items() if v}

    def __add__(self, other):
        if not isinstance(other, Poly):
            other = Poly(other)
        d = self.c.copy()
        for key, val in other.c.items():
            d[key] = d.get(key, 0)+val
        return Poly(d)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.c.items()})

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self)+y

    def __mul__(self, other):
        if not isinstance(other, Poly):
            other = Poly(other)
        d = Counter()
        for (a, b), x in self.c.items():
            for (i, j), y in other.c.items():
                d[a+i, b+j] += x*y
        return Poly(dict(d))

    __rmul__ = __mul__


def nonneg(x):
    return min(x.c.values(), default=0) >= 0 if isinstance(x, Poly) else x >= 0


def pos(x):
    return nonneg(x) and (x.c.get((0, 0), 0) > 0 if isinstance(x, Poly) else x > 0)


def zero(x):
    return not x.c if isinstance(x, Poly) else x == 0


def one(t):
    return ((3*t+1, t-1, t-8, t-8, t-10, -t),
            (3*t-1, t-2, t-6, t-6, t-9, -t),
            (3*t, t-7, t-7, t-7, t-8, -t)), (0, 1, 1, 2, 2, 0)


def close(t, r):
    a = (4*r*t, -t, -t, -4*t)
    b = (4*r*t+1, -t-1, -t-1, -4*t)
    return (a, b, b), (1, 0, 1, 1)


def totals(v, owners):
    return tuple(sum(v[i][k] for k, h in enumerate(owners) if h == i) for i in I)


def fair(v, owners):
    # Contributions to i's utility minus i's evaluation of j. Deleting
    # one item removes its contribution, whether beneficial or harmful.
    decided = True
    for i, j in permutations(I, 2):
        parts = [v[i][k] if h == i else -v[i][k]
                 for k, h in enumerate(owners) if h == i or h == j]
        margin = sum(parts)
        repairs = [margin] + [margin-p for p in parts]
        if all(pos(-r) for r in repairs):
            return False
        if not any(nonneg(r) for r in repairs):
            decided = False
    assert decided, ("no uniform EF1 certificate", owners)
    return True


def exchanges(v, owners):
    # Directed edge i -> j: a unit transfer costs i L and benefits j G.
    # The item travels forward for a good, backward for a chore.
    edges = {(i, j): [] for i, j in permutations(I, 2)}
    for k, h in enumerate(owners):
        for other in I:
            if h == other:
                continue
            if pos(v[h][k]):
                i, j = h, other
                loss, gain = v[i][k], v[j][k]
            else:
                i, j = other, h
                loss, gain = -v[i][k], -v[j][k]
            assert pos(loss) and pos(gain)
            edges[i, j].append((k, loss, gain))
    for cycle in [(0,1), (0,2), (1,2), (0,1,2), (0,2,1)]:
        arcs = zip(cycle, cycle[1:]+cycle[:1])
        for moves in product(*(edges[e] for e in arcs)):
            cost = benefit = 1
            for k, loss, gain in moves:
                cost *= loss
                benefit *= gain
            if pos(benefit-cost):
                assert len({m[0] for m in moves}) == len(moves)
                return cycle, moves
    raise AssertionError(("no uniformly profitable cycle", owners))


def execute(v, owners, cycle, moves):
    q = [Fraction(1)]
    for a, b in zip(moves, moves[1:]):
        q.append(q[-1]*a[2]/b[1])
    shares = [[Fraction(i == h) for h in owners] for i in I]
    for j, (k, _, _) in enumerate(moves):
        h = owners[k]
        u, w = cycle[j], cycle[(j+1) % len(cycle)]
        assert h in (u, w)
        recipient = w if h == u else u
        share = q[j]/max(q)
        shares[h][k] -= share
        shares[recipient][k] += share
    assert all(min(col) >= 0 and sum(col) == 1 for col in zip(*shares))
    old = totals(v, owners)
    delta = [sum(s*x for s, x in zip(shares[i], v[i]))-old[i] for i in I]
    assert min(delta) >= 0 and delta[cycle[0]] > 0


def verify(data):
    v, proposal = data
    base = totals(v, proposal)
    assert fair(v, proposal)
    count = Counter()
    for owners in product(I, repeat=len(proposal)):
        # Whole-item Pareto optimality of the designated fair allocation.
        gaps = [a-b for a, b in zip(base, totals(v, owners))]
        assert any(pos(d) for d in gaps) or all(zero(d) for d in gaps), owners
        if fair(v, owners):
            cycle, moves = exchanges(v, owners)
            count[len(cycle)] += 1
            if isinstance(v[0][0], int):
                execute(v, owners, cycle, moves)
    return sum(count.values()), count[2], count[3]


def main():
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    print("region | EF1 | two-edge certificates | three-edge certificates")
    for t in (16, 17):
        print("single", t, *verify(one(t)))
    x, y = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    print("single t>=18", *verify(one(18+x)))
    print("nearby t>=2 and R>=2", *verify(close(2+x, 2+y)))
    for t in (18, 32, 1000, 10**6):
        print("single", t, *verify(one(t)))
    for t, r in product((2, 3, 16, 10**6), (2, 3, 1000)):
        print("nearby", t, r, *verify(close(t, r)))


if __name__ == "__main__":
    main()
