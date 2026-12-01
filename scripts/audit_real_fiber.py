"""Exact feasibility of a real O(2) two-parameter fiber and quartic edge ranks."""
from fractions import Fraction as Q

import sympy as sp

from scan_continuous import basis, jacobian, samples_for


def point(value):
    return Q(value), Q(value)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def subtract(x, y):
    return x[0] - y[1], x[1] - y[0]


def multiply(x, y):
    products = [a*b for a in x for b in y]
    return min(products), max(products)


def divide(x, y):
    assert y[0]*y[1] > 0
    return multiply(x, (1/y[1], 1/y[0]))


def horner(coefficients, x):
    result = point(0)
    for coefficient in coefficients:
        result = add(multiply(result, x), point(coefficient))
    return result


def check_real_fiber():
    # t = s-513. These are exact interpolants through the report's witness.
    t = sp.Symbol("t")
    data = samples_for(2, 3)
    centers = [s-513 for s, *_ in data]
    weights = [Q(i, 6) for i in (1, 2, 3)]
    assert centers == [-1, 0, 1]
    moments = [sum(w*c**d for w, c in zip(weights, centers)) for d in range(5)]
    q2 = [1, Q(-1, 5), Q(-3, 5)]
    assert all(sum(w*c**d*horner(q2, point(c))[0] for w, c in zip(weights, centers)) == 0
               for d in (0, 1))
    f0 = [1, 0, -1, 0]
    assert sp.Poly.from_list(f0, t).as_expr() == sp.prod(t-c for c in centers).expand()

    power1 = [-143, 102, 441]
    power2 = [Q(-971, 2), Q(-343, 2), 802]
    cubic = [-8865, 4, 9261]
    for c, (_, z1, real2, imag2) in zip(centers, data):
        assert [horner(f, point(c))[0] for f in (power1, power2, cubic)] == [
            z1**2, real2**2 + imag2**2, z1**2*real2]

    u = (-Q(1, 1000), Q(1, 1000))
    v = (-Q(1), Q(1))
    windows = [(c-Q(1, 100), c+Q(1, 100)) for c in centers]
    for i, interval in enumerate(windows):
        # Uniform endpoint signs place exactly one simple real root in each
        # of the three disjoint windows throughout the entire u interval.
        endpoints = [point(e) for e in interval]
        left, right = [add(horner(f0, e), multiply(u, horner(q2, e))) for e in endpoints]
        assert left[1] < 0 < right[0] or right[1] < 0 < left[0]

        # w_i is the observed expectation of the i-th quadratic Lagrange basis.
        s, r = [window for j, window in enumerate(windows) if j != i]
        numerator = add(subtract(point(moments[2]), multiply(point(moments[1]), add(s, r))),
                        multiply(s, r))
        weight = divide(numerator, multiply(subtract(interval, s), subtract(interval, r)))
        p, q = [horner(f, interval) for f in (power1, power2)]
        c = add(horner(cubic, interval), multiply(v, horner(q2, interval)))
        slack = subtract(multiply(multiply(p, p), q), multiply(c, c))
        assert weight[0] > Q(15, 100) and p[0] > 192 and q[0] > 133
        assert slack[0] > 17_000_000
    print("Certified the full rectangle |u| <= 1/1000, |v| <= 1 over the reals.")


def check_quartic_ranks():
    # Exact characteristic-zero ranks on the physical Fourier-coordinate slice.
    moments = basis(2, "O2", 4)
    expected = [(4, 4), (9, 8), (12, 11), (14, 14), (15, 15), (15, 15)]
    for k, pair in enumerate(expected, 1):
        samples = samples_for(2, k)
        ranks = tuple(sp.Matrix(jacobian(moments, samples, known)).to_DM().rank()
                      for known in (False, True))
        assert ranks == pair
        print(f"K={k}: unknown-weight rank {ranks[0]}, fixed-weight rank {ranks[1]}")


if __name__ == "__main__":
    check_real_fiber()
    check_quartic_ranks()
