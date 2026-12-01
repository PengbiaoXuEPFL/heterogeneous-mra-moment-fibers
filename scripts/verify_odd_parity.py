"""Odd lengths: a Fourier separation criterion and a rational CRT counterexample."""
from itertools import combinations_with_replacement
import numpy as np
import sympy as sp


def freiman_constraints(length):
    """Exact rank over F_2 for necessary phase-color relations, not over R."""
    def bit(k):
        return 1 << (k-1)

    equations = [bit(k) ^ bit(length-k) for k in range(1, length)]
    equations += [bit(i+1) ^ bit(1) ^ bit(i) ^ bit(2) for i in range(1, length-1)]
    pivots = {}
    for row in equations:
        while row:
            column = row.bit_length()-1
            if column not in pivots:
                pivots[column] = row
                break
            row ^= pivots[column]
    assert len(pivots) == length-2  # Only the two constant colorings remain.
    return len(pivots)


def b(i):
    return (0, 1, -1)[i % 3]


def c(i):
    return (0, 1, 0, 0, -1)[i % 5]


def symbolic_witness():
    p, q = sp.symbols('p q')
    # At (0,0,0,1,2), only the singleton index 1 or 2 can carry the
    # unique anchor. Lower odd-plane degrees cancel and reflection kills degree 5.
    total = 0
    for u, v in ((p, q), (-q, p)):
        for w, sign in ((v, 1), (-v, -1)):
            for j, other in ((1, 2), (2, 1)):
                for orient in (-1, 1):
                    def h(i):
                        return u*b(orient*i) + w*c(orient*i)
                    total += sign*h(-j)**3*h(other-j)
    assert sp.expand(total/4 + p*q*(p*p-q*q)) == 0


def crt_images(length, mirror):
    # Signals are scaled by 5. The CRT construction needs 15 | L.
    rows = [(4, 3), (-3, 4)]
    if mirror:
        rows = [(u, -v) for u, v in rows]
    signals = np.array([[10 + 20*(i == 0) + u*b(i) + v*c(i)
                         for i in range(length)] for u, v in rows], dtype=np.int64)
    assert signals.min() > 0
    idx = np.arange(length)
    group = np.array([(shift+orient*idx) % length
                      for shift in range(length) for orient in (-1, 1)])
    return signals, signals[:, group].reshape(-1, length)


def check_crt(length, every_entry):
    x, left = crt_images(length, False)
    y, right = crt_images(length, True)
    assert int(max(left.max(), right.max()))**5 * len(left) < np.iinfo(np.int64).max
    if every_entry:
        for d in range(1, 5):
            indices = np.array([(0, *tail) for tail in
                                combinations_with_replacement(range(length), d-1)])
            def totals(images):
                return images[:, indices].prod(axis=-1).sum(axis=0)
            assert np.array_equal(totals(left), totals(right))
    def entry(images):
        return int(sum(row[0]**3 * row[1] * row[2] for row in images))
    gap = sp.Rational(entry(left) - entry(right), len(left)*5**5)
    assert gap == -sp.Rational(336, 625*length)
    orbit_cost = [[min(sum((a-b)**2 for a, b in zip(row, image))
                       for image in right[j*2*length:(j+1)*2*length])
                   for j in range(2)] for row in x]
    d2 = sp.Rational(min(orbit_cost[0][0]+orbit_cost[1][1],
                         orbit_cost[0][1]+orbit_cost[1][0]), 2*25)
    assert d2 >= sp.Rational(16, 25)
    if length == 15:
        assert d2 == sp.Rational(16, 25)
    z = sp.Symbol('z')
    for row in [*x,*y]:
        polynomial = sp.Poly.from_list(row[::-1].tolist(), z)
        assert sp.gcd(polynomial, sp.Poly(z**length-1,z)).degree() == 0
    return gap, d2


if __name__ == '__main__':
    for length in range(5, 102, 2):
        freiman_constraints(length)
    print('Odd L=5,7,...,101: phase-color system has nullity 1 over F_2.')
    symbolic_witness()
    for length in (15, 45, 75):
        gap, d2 = check_crt(length, every_entry=(length==15))
        print(f'L={length}: fifth moment gap={gap}, squared orbit RMS={d2}'
              + (', all entries through degree 4 agree' if length==15 else ''))
