"""Exact checks for arbitrary polygon order in the sparse half-turn model.

Checks rational cyclotomic identities at the algebraic angle pi/(4K), the
spatial group contractions that expose a prescribed coefficient moment, and
the planar rational obstruction. The proof for unbounded K,L is in the report.
"""

import argparse
from collections import Counter
from math import comb

import sympy as sp


Z = sp.Symbol("Z")


def anchor_coefficient(length, u_count, v_count):
    """A^1 part of the unnormalized group sum at (0,1^a,(h+1)^b)."""
    half = length // 2
    # An odd vector takes values u,-u,v,-v. Use signed labels for its entries.
    labels = {0: "A", 1: "u", length - 1: "-u",
              half - 1: "v", half + 1: "-v"}
    out = Counter()
    indices = [(0, 1), (1, u_count), (half + 1, v_count)]
    for orientation in (1, -1):
        for shift in range(length):
            exponents = Counter()
            sign = 1
            for position, multiplicity in indices:
                if multiplicity == 0:
                    continue
                label = labels.get((orientation * position + shift) % length)
                if label is None:
                    break
                exponents[label.lstrip("-")] += multiplicity
                if label.startswith("-"):
                    sign *= (-1)**multiplicity
            else:
                if exponents["A"] == 1:
                    out[exponents["u"], exponents["v"]] += sign
    return {key: value for key, value in out.items() if value}


def trig_average(k, a, b, modulus):
    """Average of cos^a sin^b on the 2K vertices, exactly in Q[zeta_(8K)].

    Vertex j is zeta^(1+4j). Expand cos and sin in the two Laurent characters.
    Only the final cyclotomic reduction uses a polynomial algebra library.
    """
    vertex_count = 2*k
    order = 8*k
    degree = a+b
    coefficients = [0]*order
    # (2i)^(-b) contributes i^(-b) = zeta^(-2Kb).
    for minus_cos in range(a+1):
        for minus_sin in range(b+1):
            frequency = degree - 2*(minus_cos+minus_sin)
            scalar = comb(a, minus_cos)*comb(b, minus_sin)*(-1)**minus_sin
            for j in range(vertex_count):
                exponent = ((1+4*j)*frequency - 2*k*b) % order
                coefficients[exponent] += scalar
    raw = sp.Poly.from_list(coefficients[::-1], Z, domain=sp.QQ)
    return raw.rem(modulus).mul_ground(sp.Rational(1, vertex_count * 2**degree))


def check_polygon(k):
    m = 2*k
    modulus = sp.Poly(sp.cyclotomic_poly(8*k, Z), Z, domain=sp.QQ)
    for degree in range(m):
        for sine_power in range(degree+1):
            # Odd sine power changes sign under conjugation, all others agree.
            if sine_power % 2:
                assert trig_average(k, degree-sine_power, sine_power, modulus).is_zero
    gap = 2*trig_average(k, m-1, 1, modulus)
    assert gap == sp.Poly(sp.Rational(1, 2**(m-2)), Z, domain=sp.QQ)
    return gap.as_expr()


def four_site_stabilizer(sites, length):
    """Transformations contributing to a pure odd monomial using all four sites."""
    support = set(sites)
    return [(orientation, shift) for orientation in (1, -1) for shift in range(length)
            if {(orientation*position + shift) % length for position in support} == support]


def check_rational_obstruction(k):
    """A rational matrix of order 2K in dimension two needs phi(2K) <= 2."""
    m = 2*k
    phi = int(sp.Poly(sp.cyclotomic_poly(m, Z), Z).degree())
    assert (phi <= 2) == (k in (2, 3))
    return phi


def check_minimal_field(k):
    """Construct all K rows over Q(2 cos(pi/K)), using t=1/10 exactly."""
    m = 2*k
    zero = sp.Poly(0, Z, domain=sp.QQ)
    one = sp.Poly(1, Z, domain=sp.QQ)
    modulus = sp.Poly(sp.minimal_polynomial(2*sp.cos(sp.pi/k), Z), Z, domain=sp.QQ)
    assert modulus.degree() == sp.totient(m)//2
    cosine = sp.Poly(Z/2, Z, domain=sp.QQ).rem(modulus)
    sine_squared = (one-cosine**2).rem(modulus)
    t = sp.Rational(1, 10)
    normalization = (one+t**2*sine_squared).invert(modulus)
    s0 = ((one-t**2*sine_squared)*normalization).rem(modulus)
    d0 = (2*t*normalization).rem(modulus)
    s, d = s0, d0
    rows = []
    for j in range(k):
        assert (s*s+sine_squared*d*d-one).rem(modulus).is_zero
        rows.append((s, d))
        s, d = ((cosine*s-sine_squared*d).rem(modulus), (s+cosine*d).rem(modulus))
    assert (s, d) == (-s0, -d0)
    for degree in range(2, m+1, 2):
        for b in range(1, degree, 2):
            moment = sum(((s**(degree-b)).rem(modulus)*(d**b).rem(modulus)
                          for s, d in rows), zero).rem(modulus)
            if degree < m:
                assert moment.is_zero
            elif b == 1:
                gap = (sp.Rational(2, k)*moment).rem(modulus)
                predicted = sp.Poly(sp.chebyshevu(m-1, Z), Z, domain=sp.QQ)
                harmonic = (predicted.compose(s0)*d0).rem(modulus)
                assert gap == sp.Rational(1, 2**(m-2))*harmonic
                assert not gap.is_zero
    return modulus.as_expr()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-k", type=int, default=10)
    parser.add_argument("--max-length", type=int, default=19)
    args = parser.parse_args()
    if args.max_k < 2 or args.max_length < 6:
        parser.error("max-k >= 2 and max-length >= 6 are required")

    for k in range(2, args.max_k+1):
        gap = check_polygon(k)
        phi = check_rational_obstruction(k)
        field = check_minimal_field(k)
        for length in range(6, args.max_length+1, 2):
            for degree in range(2, 2*k+1, 2):
                for b in range(degree+1):
                    a = degree-b
                    assert anchor_coefficient(length, a, b) == {(a, b): 2*(-1)**b}
        print(f"K={k:2}, phi(2K)={phi:2}, trace polynomial={field}, "
              f"pi/(4K) coefficient gap={gap}; minimal-field t=1/10 also separated")

    for length in range(5, args.max_length+1, 2):
        sites = (1, length-1, 2, length-2)
        assert four_site_stabilizer(sites, length) == [(1, 0), (-1, 0)]
    print(f"Odd fixed-site support stabilizer and even anchor extraction verified, L <= {args.max_length}")


if __name__ == "__main__":
    main()
