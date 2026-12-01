"""Exact even-length conjugate pairs for the square and rational hexagon."""
import itertools

import numpy as np
import sympy as sp

from verify_polygons import orbit_data, phase, polygon_rows, x, y


def centered_signal(length, u, v, anchor=4):
    """The background 2*1 is removed here. The odd part has support +/-1, +/-(m-1)."""
    m = length//2
    data = [0]*length
    data[0] = anchor
    for index, value in [(1, u), (m-1, v)]:
        data[index], data[-index] = value, -value
    return data


def witness(data, d):
    n = len(data)
    m = n//2
    return sp.expand(sum(value*(data[(i+1) % n]**(d-1)*data[(i+m-1) % n]
                                + data[(i-1) % n]**(d-1)*data[(i-m+1) % n])
                         for i, value in enumerate(data))/sp.Integer(2))


def symbolic_check(length, k):
    """Certify the covariant exchange and the separating higher-degree invariant."""
    m, d = length//2, 2*k
    A = sp.Symbol("A")
    odd = centered_signal(length, x, y, anchor=0)
    assert odd[m:] + odd[:m] == centered_signal(length, -y, -x, anchor=0)
    rows = polygon_rows(k, x, y)
    mirror = polygon_rows(k, y, x)
    # Exchanging the two coordinates carries the row set to the conjugate
    # polygon up to signs. Reflection R_0 inserts the signs into the group orbit.
    mirror_set = set(mirror + [(-u, -v) for u, v in mirror])
    assert {(v, u) for u, v in rows}.issubset(mirror_set)

    z = x+sp.I*y if k == 2 else x+y*(-1+sp.I*sp.sqrt(3))/2
    D = sum(u**(d-1)*v - v**(d-1)*u for u, v in rows)/k
    predicted = sp.im(z**d)/4 if k == 2 else -2*sp.im(z**d)/(9*sp.sqrt(3))
    assert sp.expand(D-predicted) == 0
    observed = witness(centered_signal(length, x, y, A), d)
    single_row = (2*A*x**(d-1)*y - A**(d-1)*x**2 if m == 3 else A*x**(d-1)*y)
    assert sp.expand(observed-single_row) == 0
    difference = (sum(observed.subs({x: u, y: v}, simultaneous=True) for u, v in rows)
                  - sum(observed.subs({x: u, y: v}, simultaneous=True) for u, v in mirror))/k
    assert sp.expand(difference-A*(2 if m == 3 else 1)*D) == 0
    t = phase(k, sp.Rational(1, 3))
    return sp.factor(difference.subs({A: 4, x: t[0], y: t[1]}))


def exact_integer_check(length, k):
    """Independently verify every coordinate of d<=2K at rational t=1/3."""
    u, v = phase(k, sp.Rational(1, 3))
    den = int(sp.ilcm(sp.denom(u), sp.denom(v)))
    def scaled_images(rows):
        rows = [centered_signal(length, x0, y0) for x0, y0 in rows]
        return np.array([image for row in rows
                         for image in orbit_data([int(den*(c+2)) for c in row])], dtype=np.int64)
    left = scaled_images(polygon_rows(k, u, v))
    right = scaled_images(polygon_rows(k, v, u))
    # Guard against overflow even if the fixed witness or lengths are modified.
    bound = int(max(abs(left).max(), abs(right).max()))**(2*k) * len(left)
    assert bound <= np.iinfo(np.int64).max
    count = 0
    for d in range(1, 2*k+1):
        suffixes = itertools.combinations_with_replacement(range(length), d-1)
        while chunk := list(itertools.islice(suffixes, 512)):
            indices = np.array([(0, *s) for s in chunk], dtype=int)
            def totals(rows):
                return rows[:, indices].prod(axis=-1).sum(axis=0)
            assert np.array_equal(totals(left), totals(right))
            count += len(chunk)
    block = 2*length
    ds = [[int(((left[i*block]-right[j*block:(j+1)*block])**2).sum(axis=1).min())
           for j in range(k)] for i in range(k)]
    match_sums = [sum(ds[i][j] for i,j in enumerate(perm)) for perm in itertools.permutations(range(k))]
    rms2 = sp.Rational(min(match_sums), k*den**2)
    min2 = sp.Rational(min(min(row) for row in ds), den**2)
    expected = ((sp.Rational(4, 25), sp.Rational(4, 25)) if k==2
                else (sp.Rational(32, 147), sp.Rational(8, 49)))
    assert (rms2, min2) == expected
    return count, rms2, min2


if __name__ == "__main__":
    for length in range(6, 17, 2):
        for k in (2, 3):
            gap = symbolic_check(length, k)
            count, rms2, min2 = exact_integer_check(length, k)
            print(f"L={length:2} K={k}: {count} moment entries through d={2*k} exact, "
                  f"order-{2*k+1} witness gap={gap}, orbit RMS^2={rms2}, min cross-orbit^2={min2}")
