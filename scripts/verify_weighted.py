"""Exact weighted mixtures on a common reflection-odd line in dihedral MRA.

Run with Python 3 and SymPy. The default examples use K=2,3 and L=5,...,15.
"""

from math import comb, prod

import sympy as sp


def signed_weights(radii):
    """Positive entries form one probability measure, negatives the other."""
    radii = tuple(map(sp.Rational, radii))
    if len(radii) < 2 or len(radii) % 2 or any(r <= 0 for r in radii):
        raise ValueError("An even number of positive rational radii is required")
    if any(r >= s for r, s in zip(radii, radii[1:])):
        raise ValueError("Radii must be strictly increasing")
    squares = [r**2 for r in radii]
    weights = [1 / prod(s - u for u in squares if s != u) for s in squares]
    positive_mass = sum(w for w in weights if w > 0)
    return tuple(w / positive_mass for w in weights), 1 / positive_mass


def verify(k):
    radii = tuple(range(1, 2 * k + 1))
    signed, lead = signed_weights(radii)
    assert sum(w for w in signed if w > 0) == -sum(w for w in signed if w < 0) == 1
    assert sum(1 for w in signed if w > 0) == k
    first_degree = 4 * k - 2
    u, v = sp.symbols("u v")
    for d in range(first_degree + 1):
        # u=<z,ga>, v=<z,gb> for any test vector z and rotation g.
        # Pairing the two reflected orientations keeps the even powers of v.
        delta = sum(
            comb(d, 2 * j) * u ** (d - 2 * j) * v ** (2 * j)
            * sum(w * r ** (2 * j) for r, w in zip(radii, signed))
            for j in range(d // 2 + 1)
        )
        expected = lead * v**d if d == first_degree else 0
        assert sp.Poly(delta - expected, u, v).is_zero

    base = 2 * k + 1
    peak = 4 * k + 4
    z = sp.symbols("z")
    for length in range(5, 16):
        root_polynomial = sp.Poly(z**length - 1, z)
        signals = []
        for r in radii:
            x = [base] * length
            x[0] += peak
            x[1] += r
            x[-1] -= r
            signals.append(x)
        for i, x in enumerate(signals):
            assert min(x) > 0
            signal_polynomial = sp.Poly.from_list(x[::-1], z)
            assert sp.gcd(signal_polynomial, root_polynomial).degree() == 0
            for j, y in enumerate(signals[:i]):
                distance_sq = min(
                    sum((x[h] - y[(offset + sign * h) % length]) ** 2
                        for h in range(length))
                    for offset in range(length) for sign in (-1, 1)
                )
                assert distance_sq == 2 * (radii[i] - radii[j]) ** 2
        # The invariant sum_j x_j^d is a contraction of the degree-d tensor.
        power_sum_difference = sum(w * sum(value ** first_degree for value in x)
                                   for w, x in zip(signed, signals))
        assert power_sum_difference == 2 * lead
    positive = [(r, str(w)) for r, w in zip(radii, signed) if w > 0]
    negative = [(r, str(-w)) for r, w in zip(radii, signed) if w < 0]
    print(f"K={k}; positive={positive}; negative={negative}")
    print(f"  Equal through degree {first_degree - 1}; degree {first_degree} "
          f"power-sum difference = {2 * lead}; nearest orbit distance = sqrt(2)")


if __name__ == "__main__":
    for num_components in (2, 3):
        verify(num_components)
