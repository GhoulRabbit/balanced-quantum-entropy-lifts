"""Sparse balanced entropy lifts. Subsets are nonnegative integer bit masks.

Data register (i,c), with zero-based indices, is bit 3*i+c.
Ordinary helpers occupy the next 3*k bits in the same order.
In the flag version only bits 3*k through 3*k+2 are appended.
An input row maps nonempty classical subset masks to coefficients.
The command line accepts JSON with decimal keys and integer values.
"""
import argparse
from collections import defaultdict
from functools import reduce
from operator import or_
import json


def atoms(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def combine(weighted):
    out = defaultdict(int)
    for scale, row in weighted:
        for mask, coefficient in row.items():
            out[mask] += scale * coefficient
    return {a: b for a, b in out.items() if a and b}


def union(masks):
    return reduce(or_, masks, 0)


class Lift:
    def __init__(self, k, flags=False, rank_cube=False):
        if type(k) is not int or k < 1:
            raise ValueError("k must be a positive integer")
        self.k = k
        self.flags = flags
        self.rank_cube = rank_cube
        self.n = 3*k + (3 if flags else 3*k)
        self.all = (1 << self.n) - 1
        self.labels = (1 << k) - 1
        self.x = [[1 << (3*i+c) for c in range(3)] for i in range(k)]
        self.y = [[1 << (3*k+(0 if flags else 3*i)+c)
                   for c in range(3)] for i in range(k)]
        self.support = {q: 1 << i for i, group in enumerate(self.x) for q in group}
        for i, group in enumerate(self.y):
            self.support.update({q: self.labels if flags else 1 << i for q in group})
        self.error = self._error()

    def _tight(self, mask):
        # h(A) - sum_{a in A} [h(Omega) - h(Omega minus a)]
        row = defaultdict(int)
        row[mask] = 1
        for a in atoms(mask):
            row[self.all] -= 1
            row[self.all ^ a] += 1
        return {s: x for s, x in row.items() if s and x}

    def _error(self):
        whole = [union(row[c] for row in self.x) for c in range(3)]
        terms = []
        for x, y in zip(self.x, self.y):
            z = whole if self.flags else x
            # gamma: sum of three conditional entropies minus the joint one
            terms.append((-1, {union(y) | union(z): 1, union(z): -1}))
            terms.append((3, self._tight(union(x))))
            for a, b, c in zip(x, y, z):
                terms.append((1, {b | c: 1, c: -1}))
                terms.append((-1, {a: 1, b: 1, a | b: -1}))
        return combine(terms)

    def row(self, subset):
        if type(subset) is not int or not 1 <= subset <= self.labels:
            raise ValueError("input masks must be nonempty and within the label set")
        data = union(union(self.x[bit.bit_length()-1]) for bit in atoms(subset))
        seen = (1 << self.k) - (1 << (self.k - subset.bit_count()))
        t = subset.bit_count()
        if self.rank_cube:
            d = 2*((1 << (self.k//2)) + (1 << ((self.k+1)//2)) + 1)
            scale = d*t*(2*self.k+1-t)-1
        else:
            scale = (1 << self.k)*seen
        coeff = (7*self.k + 4)*scale
        return combine([(1, self._tight(data)), (coeff, self.error)])

    def lift(self, form):
        return combine((a, self.row(s)) for s, a in form.items())

    def restrict(self, form):
        return combine((a, {union(self.support[q] for q in atoms(s)): 1})
                       for s, a in form.items())

    def imbalance(self, form):
        out = defaultdict(int)
        for s, a in form.items():
            for q in atoms(s):
                out[q] += a
        return {q: a for q, a in out.items() if a}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("k", type=int)
    ap.add_argument("form", help='e.g. {"1":1,"2":1,"3":-1}')
    ap.add_argument("--flags", action="store_true")
    ap.add_argument("--rank-cube", action="store_true", help="use the smaller asymptotic correction")
    a = ap.parse_args()
    lift = Lift(a.k, a.flags, a.rank_cube)
    original = {int(s): x for s, x in json.loads(a.form).items() if x}
    if any(type(x) is not int for x in original.values()):
        ap.error("expected integer coefficients")
    result = lift.lift(original)
    if lift.imbalance(result) or lift.restrict(result) != original:
        raise ArithmeticError("invalid lift")
    print(json.dumps({"systems": lift.n, "coefficients": result}, sort_keys=True))
