"""Unit deficits on a Boolean layer, with exact tests over prime fields.

The columns are formed directly. Neither the Lagrange reduction nor a
determinant oracle is used to compute their ranks. See the appendix.
"""
from itertools import combinations
from random import Random


def graph(k, chosen):
    """Return the constant part and the k variable parts of the pencil.

    Nonzero entries have the form (row, column, value). Each half has a
    vertex for every subset. An arc from u to v has matrix entry (v,u).
    """
    cut = k // 2
    left, right = 1 << cut, 1 << (k-cut)
    q = left + right + 1
    pieces = [[] for _ in range(k+1)]
    pieces[0] = [(i, i, 1) for i in range(q)]
    pieces[0] += [(0, q-1, 1), (q-1, left, 1)]
    for s in range(1, left):
        pieces[s.bit_length()].append((s, s ^ (1 << (s.bit_length()-1)), -1))
    for s in range(1, right):
        pieces[cut+s.bit_length()].append(
            (left+(s ^ (1 << (s.bit_length()-1))), left+s, -1))
    for s in sorted(set(chosen)):
        pieces[0].append((left+(s >> cut), s & (left-1), -1))
    return q, pieces


def arrangement(k, a, chosen, p):
    """k blocks of 2q columns over F_p, p prime >= k. Labels are bits."""
    assert 1 <= a <= k <= p and all(0 < s < 2**k and s.bit_count() == a for s in chosen)
    q, pieces = graph(k, chosen)
    def block(t):
        cols = [[0]*(2*a*q) for _ in range(2*q)]
        for j in range(a+1):
            val = pow(t,j,p)
            off = (a-1+j)*q
            for y in range(q):
                if j < a-1:
                    cols[y][j*q+y] = val
                cols[q+y][off+y] = val
            if j == a:
                for row,col,w in pieces[0]:
                    cols[col][off+row] += pow(t,a-1,p)*w
            if j > 0:
                for row,col,w in pieces[t+1]:
                    cols[col][off+row] += j*pow(t,j-1,p)*w
        return [[x % p for x in col] for col in cols]
    return [block(t) for t in range(k)]


def rank(columns, p):
    pivots = {}
    for col in columns:
        row = {j: x for j,x in enumerate(col) if x % p}
        while row:
            i = min(row)
            if i not in pivots:
                inv = pow(row[i], -1, p)
                pivots[i] = {j: (x*inv) % p for j,x in row.items()}
                break
            coeff = row[i]
            for j,x in pivots[i].items():
                val = (row.get(j,0)-coeff*x) % p
                if val:
                    row[j] = val
                else:
                    row.pop(j,None)
    return len(pivots)


def check():
    rng = Random(72419)
    tests = families = 0
    for k,p in [(1,2),(2,2),(3,3),(4,5),(5,5),(6,7),(7,7)]:
        for a in range(1,k+1):
            layer = [sum(1 << i for i in x) for x in combinations(range(k),a)]
            if k <= 4:
                choices = (set(x for j,x in enumerate(layer) if h >> j & 1)
                           for h in range(1 << len(layer)))
            else:
                choices = [set(), set(layer), set(layer[::2]),
                           {x for x in layer if rng.randrange(2)}]
            for H in choices:
                mat = arrangement(k,a,H,p)
                d = len(mat[0])
                families += 1
                for s in range(1 << k):
                    cols = (col for i,block in enumerate(mat) if s >> i & 1 for col in block)
                    actual = rank(cols,p)
                    expected = d*min(a,s.bit_count()) - int(s in H)
                    assert actual == expected, (k,a,H,p,s,actual,expected)
                    tests += 1
    print('rank-cube families, subspace dimensions',families,tests)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    check()
