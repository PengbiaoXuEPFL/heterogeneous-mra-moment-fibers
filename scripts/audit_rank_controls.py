"""Independent exact Jacobian checks for the three length-five observation models.

Run from the repository root with python -B scripts/audit_rank_controls.py.
Orbit coordinates sum distinct monomials. To obtain a single averaged tensor
entry, divide such a row by its monomial orbit size. For projected pMRA the
integer rows sum over the five shifts, and the measured moment divides by 5.
Signal columns in the integer matrix omit each component's weight. The two
weight columns already use w3 = 1 - w1 - w2. Indices below are zero-based.
"""

from itertools import combinations_with_replacement
from math import prod

import sympy as sp


X = sp.symbols("x0:5")
SIGNALS = [(4, 5, 1, 6, 5), (1, 3, 7, 1, 2), (5, 1, 1, 6, 6)]
WEIGHTS = [sp.Rational(i, 6) for i in (1, 2, 3)]
COLUMN_FACTORS = [w for w in WEIGHTS for _ in X] + [1, 1]


def orbit_polynomials(degree, signs):
    """Lexicographic orbit representatives of sorted index tuples."""
    seen = set()
    for indices in combinations_with_replacement(range(5), degree):
        if indices in seen:
            continue
        orbit = {tuple(sorted((a + sign * j) % 5 for j in indices))
                 for a in range(5) for sign in signs}
        seen.update(orbit)
        yield sp.Poly(sum(prod(X[j] for j in term) for term in orbit), *X)


def projected_polynomials(degree):
    """F[d,j] = sum_s u_s**(d-j) v_s**j, in ascending j order."""
    views = [(X[(1-s) % 5] + X[(-1-s) % 5],
              X[(2-s) % 5] + X[(-2-s) % 5]) for s in range(5)]
    for j in range(degree + 1):
        yield sp.Poly(sum(u**(degree-j) * v**j for u, v in views), *X)


def jacobian(polynomials):
    rows = []
    for f in polynomials:
        gradients = [f.diff(x) for x in X]
        values = [f(*signal) for signal in SIGNALS]
        rows.append([df(*signal) for signal in SIGNALS for df in gradients]
                    + [value - values[-1] for value in values[:-1]])
    return sp.Matrix(rows)


def check_minor(name, matrix, rows, columns, integer_expected, rational_expected,
                row_divisor=1):
    integer_det = int(matrix.extract(rows, columns).to_DM().det())
    true_det = sp.Rational(integer_det, row_divisor**len(rows)) * prod(
        COLUMN_FACTORS[c] for c in columns)
    assert integer_det == integer_expected, (name, integer_det)
    assert true_det == rational_expected, (name, true_det)
    print(f"{name}: det_Z={integer_det} mod101={integer_det % 101} det_Q={true_det}")


def main():
    dihedral = jacobian(f for d in range(1, 6) for f in orbit_polynomials(d, (-1, 1)))
    cyclic = jacobian(f for d in range(1, 5) for f in orbit_polynomials(d, (1,)))
    projected = jacobian(f for d in range(1, 5) for f in projected_polynomials(d))

    for name, matrix, ends, expected in [
        ("D5", dihedral, [1, 4, 9, 19], [1, 4, 9, 16]),
        ("C5", cyclic, [1, 4, 11, 25], [1, 4, 11, 17]),
        ("pMRA", projected, [2, 5, 9, 14], [1, 4, 8, 13]),
    ]:
        ranks = [matrix[:end, :].to_DM().rank() for end in ends]
        assert ranks == expected, (name, ranks)
        print(f"{name}: ranks at the rational point, degrees 1..4: {ranks}")

    check_minor("D5 <=4 known weights", dihedral, range(15), range(15),
                8242581150720000000, sp.Rational(1226855000000, 9))
    check_minor("D5 <=4", dihedral, range(16), range(16),
                99640070479872000000, sp.Rational(44492344000000, 27))
    check_minor("D5 <=5", dihedral, [*range(16), 19], range(17),
                80074404880943616000000, sp.Rational(965403222426500000, 729))
    check_minor("C5 <=4", cyclic, range(17), range(17),
                841697145755377415417088, sp.Rational(365319941734104780997, 26244))

    # In 2D the 14 entries through degree four satisfy this polynomial
    # identity for every signal. Thus the projected rank is at most 13.
    mean_u, mean_v = projected_polynomials(1)
    assert mean_u == mean_v == sp.Poly(2 * sum(X), *X)
    check_minor("pMRA <=4", projected, [0, *range(2, 14)], range(13),
                -2218673020129719091200, sp.Rational(-475538627428352, 3955078125),
                row_divisor=5)
    check_gram_identities()


def check_gram_identities():
    """Every four-row/four-column Gram minor factors through three columns."""
    # Any such submatrix is AB, with the three weights absorbed into A.
    # Independent indeterminates prove the identity under every substitution.
    left = sp.Matrix(4, 3, sp.symbols("a0:12"))
    right = sp.Matrix(3, 4, sp.symbols("b0:12"))
    assert (left*right).det(method="berkowitz").expand() == 0

    # This identity also covers the off-diagonal border P,Q. No inverse is used.
    h = sp.Matrix(3, 3, sp.symbols("h0:9"))
    left_border = sp.Matrix(1, 3, sp.symbols("l0:3"))
    right_border = sp.Matrix(3, 1, sp.symbols("r0:3"))
    c = sp.Symbol("c")
    border = h.row_join(right_border).col_join(left_border.row_join(sp.Matrix([[c]])))
    expected = h.det()*c - (left_border*h.adjugate()*right_border)[0]
    assert sp.expand(border.det(method="berkowitz") - expected) == 0
    print("Universal 4x4 Gram minors and the denominator-free border identity verified.")


if __name__ == "__main__":
    main()
