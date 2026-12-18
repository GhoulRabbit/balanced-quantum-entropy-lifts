"""Finite exact tests for lifts.py. Python 3.11+ standard library."""
from itertools import combinations, product
from fractions import Fraction as F
from random import Random
from lifts import Lift, atoms, combine

rng = Random(41683)


def value(row, h):
    return sum(x*h(mask) for mask, x in row.items())


def submasks(x):
    s = x
    while True:
        yield s
        if not s:
            return
        s = (s-1) & x


def integer_inverse(k, f):
    full = (1 << k)-1
    return {d: sum((-1)**((d^e).bit_count()) * (-f[full ^ e])
                   for e in submasks(d)) for d in range(1, full+1)}


def check_rows():
    nrows = nbits = 0
    for k, flags, cube in product(range(1, 8), [False, True], [False, True]):
        m = Lift(k, flags, cube)
        assert m.restrict(m.error) == m.imbalance(m.error) == {}
        for s in range(1, 1 << k):
            form = m.row(s)
            assert all(v and isinstance(v, int) for v in form.values())
            assert all(0 < d <= m.all for d in form)
            assert not m.imbalance(form)
            assert m.restrict(form) == {s: 1}
            for j in range(m.n):
                assert value(form, lambda d: (d >> j) & 1) == 0
                nbits += 1
            nrows += 1
    print("integer rows on k = 1 through 7", nrows)
    print("physical private-bit tests", nbits)


def check_inversion():
    count = 0
    for k in range(1, 8):
        u = range(1 << k)
        for _ in range(20):
            f = {x: rng.randrange(-19, 20) if x else 0 for x in u}
            inv = integer_inverse(k, f)
            assert max(abs(t) for t in inv.values()) <= 19*(1 << k)
            for s in u:
                assert sum(a for t, a in inv.items() if s & t) == f[s]
                assert sum(1 for d in u if s & d) == (1 << k)-(1 << (k-s.bit_count()))
                count += 1
    print("Boolean inversion and correction entries", count)


def rank2(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j in pivots:
                row ^= pivots[j]
            else:
                pivots[j] = row
                break
    return len(pivots)


def graph_state(m, env):
    # A graph state's marginal entropy is the binary rank across the cut.
    n = m.n + env
    graph = [0]*n
    for i, j in combinations(range(n), 2):
        if rng.getrandbits(1):
            graph[i] |= 1 << j
            graph[j] |= 1 << i
    def entropy(a):
        return rank2(graph[q.bit_length()-1] & ~a for q in atoms(a))
    return entropy


def independent_formula(m, h):
    """Evaluate the displayed entropy formulas without using sparse rows."""
    d = [h(m.all) - h(m.all ^ (1 << a)) for a in range(m.n)]
    def f(mask):
        return h(mask) - sum(d[j] for j in range(m.n) if (mask >> j) & 1)
    def con(a,b):
        return h(a|b)-h(b)
    e = 0
    for i in range(m.k):
        data = [8**i * (2**j) for j in range(3)]
        aux = [8**(m.k+(0 if m.flags else i))*(2**j) for j in range(3)]
        z = [sum(8**j for j in range(m.k))*a for a in (1,2,4)] if m.flags else data
        gamma = sum(map(con,aux,z)) - con(sum(aux),sum(z))
        b = f(sum(data))
        assert gamma >= 0
        w = h(sum(data)) + h(sum(aux)) - h(sum(data)+sum(aux)) + gamma
        gaps = [b - h(a) + con(a,b0) for a,b0 in zip(data,aux)]
        assert min(gaps) >= 0
        ei = sum(gaps)+gamma
        for a, b0 in zip(data, aux):
            assert 0 <= w - h(a) + con(a,b0) <= ei
            delta = b - f(a)
            slack = ei - (b-h(a)+con(a,b0))
            assert 0 <= slack <= ei
            assert con(a,b0)+slack == h(m.all)-h(m.all^a)+ei-delta >= 0
            for other, pair in zip(data,aux):
                if other != a:
                    assert w - h(other) + con(other,pair) <= slack
        e += ei
    out = {0:0}
    for s in range(1, 2**m.k):
        count = sum(1 for j in range(1,2**m.k) if s & j)
        b = f(sum(7*8**i for i in range(m.k) if s & (1 << i)))
        scale = count*(2**m.k)
        if m.rank_cube:
            width = 2*(2**(m.k//2) + 2**(m.k - m.k//2) + 1)
            scale = 2*width*sum(min(t,s.bit_count()) for t in range(1,m.k+1)) - 1
        out[s] = b + scale*(7*m.k+4)*e
    return e,out


def check_graphs():
    trials = 0
    for k, flags, cube in product(range(1, 6),[False,True],[False, True]):
        m = Lift(k,flags,cube)
        for env in [0,1,4]:
            for _ in range(5):
                h = graph_state(m, env)
                e,out = independent_formula(m,h)
                assert e == value(m.error,h)
                assert all(value(m.row(s),h) == out[s] for s in out if s)
                if e and not cube:
                    assert min(integer_inverse(k,out).values()) >= 0
                trials += 1
    print("binary cut-rank test inputs",trials)


def table(a, x, y, z):
    if a == 0:
        return F(0)
    if a in (1,2):
        return F(z)
    if a in (4,8):
        return F(z+x+2*y,2)
    if a.bit_count() == 2 and a != 12:
        return F(z+x+y)
    return F(z+x+2*y)


def geom():
    def mi(i,j,l=0):
        return combine([(1,{l|i:1,l|j:1}),(-1,{l:1,l|i|j:1})])
    W = {1: 1}
    I = combine([(1,mi(1,2)),(-1,mi(1,2,4)),(-1,mi(1,2,8)),(-1,mi(4,8))])
    L = combine((1,mi(i,e,3^i)) for i,e in product([1,2],[4,8]))
    for mask in (1,2,4):
        x,y,z = [int(bool(mask&i)) for i in (1,2,4)]
        h = lambda a: table(a,x,y,z)
        assert [value(r,h) for r in (I,L,W)] == [y-2*x,4*x,z]
    m = Lift(4,True)
    def h(a):
        t = 15 if a >> 12 else sum(1<<i for i in range(4) if (a >> (3*i)) & 7)
        return table(t,0,1,2)
    # This monotone submodular test table belongs to the basic cone.
    # A negative value is expected. It is not a sample of a quantum state.
    base = [table(t,0,1,2) for t in range(16)]
    for a,b in product(range(16),repeat=2):
        assert base[a|b] >= base[a]
        assert base[a]+base[b] >= base[a|b]+base[a&b]
    form = combine([(1,W),(1,L),(-3,I)])
    lifted = m.lift(form)
    assert not m.imbalance(lifted) and m.restrict(lifted)==form
    assert value(lifted,h)==-1
    print("15-system basic table, index 2, expected -1",value(lifted,h))


def order_test():
    # P is the projection onto (1,1), Q onto (1,0), v=(1,0).
    # P(I-Q)v=0 but (I-Q)Pv has squared length 1/4.
    P = lambda x: ((x[0]+x[1])/2,)*2
    keep = lambda x: (F(0),x[1])
    v = F(1),F(0)
    assert P(keep(v)) == (0,0)
    assert sum(y*y for y in keep(P(v))) == F(1,4)
    print("squared residuals with ordered and reversed filters",0,F(1,4))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use ordinary Python so that assertions are enabled")
    check_rows()
    check_inversion()
    check_graphs()
    geom()
    order_test()
    from rank_cube import check
    check()
