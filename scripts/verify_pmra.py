"""Exact projected-MRA certificates for the even- and odd-length fold operators.

Usage: python -B scripts/verify_pmra.py
Even L: Weicht–Wein, arXiv:2606.11701v1, (16) and Lemma 3.4.
Odd L: Balanov et al., arXiv:2605.25533v1, (2.2). Shift before folding.
"""
import argparse
from itertools import combinations_with_replacement
from math import lcm, prod

import sympy as sp

from verify_even import centered_signal
from verify_polygons import phase, polygon_rows
from verify_weighted import signed_weights
from verify_odd_parity import b as crt_b, c as crt_c, crt_images


def folded_shifts(row):
    """Odd L omits j=0 and pairs ±j; even L pairs j with −1−j."""
    n = len(row)
    h = n//2
    start, offset = (1, 0) if n % 2 else (0, -1)
    return [tuple(row[(j-s) % n]+row[(offset-j-s) % n] for j in range(start,start+h))
            for s in range(n)]


def check_pushforward(n):
    row = [j*j+3*j+1 for j in range(n)]
    # ΠJ=Π and S^sJ=JS^(-s), so the reflected cyclic orbit adds the
    # identical list in reverse shift order, including all multiplicities.
    first = folded_shifts(row)
    reflected = [row[-j % n] for j in range(n)] if n % 2 else row[::-1]
    second = folded_shifts(reflected)
    assert all(second[s] == first[-s % n] for s in range(n))
    if not n % 2:
        assert all(not any(image) for image in folded_shifts([(-1)**j for j in range(n)]))


def pullback_formula(p, m, h, weight):
    """Contraction of the antisymmetric m-th coefficient tensor after folding.

    p is homogeneous of even degree m and satisfies p(a,b)=-p(b,a).
    The (m+1)-th centered directional moment gap is A*(m+1)/h times
    the returned polynomial for an anchor A e0.
    """
    if h == 3:
        return p(weight-1, -weight)
    if h == 4:
        return p(1, weight)+weight*(weight-1)**m*p(0, 1)
    return p(1, weight)+weight*p(0, 1)


def check_pullback_basis(h, m):
    """Check the universal contraction on a basis of antisymmetric forms."""
    t = sp.Symbol("t")
    output = [0]*h
    output[0], output[h-2] = 1, t
    c = output + output[::-1]   # coefficients of Π^T(e0+t e[h−2])
    n = 2*h

    def b(s):
        return c[(s+1) % n]-c[(s-1) % n]

    for j in range(m//2):
        def p(u, v):
            return u**(m-j)*v**j - v**(m-j)*u**j
        # Each shifted anchor gives a term c_s P(B_s,-B_{s+h}).
        # J contributes in equal pairs and explains the factor 2.
        direct = sum(c[s]*p(b(s), -b(s+h)) for s in range(n))
        formula = pullback_formula(p, m, h, t)
        assert sp.expand(direct-2*formula) == 0


def square_hexagon_certificate(n, k):
    """Directly compare every projected tensor coordinate through degree 2K."""
    h, m = n//2, 2*k
    uv = phase(k, sp.Rational(1, 3))
    rows = polygon_rows(k, *uv)
    exchanged = [(v, u) for u, v in rows]
    den = lcm(*(int(sp.denom(a)) for row in rows for a in row))

    def images(config):
        return [image for u, v in config
                for image in folded_shifts([int(den*(z+2)) for z in centered_signal(n,u,v)])]

    left, right = images(rows), images(exchanged)
    count = 0
    for d in range(1, m+1):
        for indices in combinations_with_replacement(range(h), d):
            def numerator(side):
                return sum(prod(row[j] for j in indices) for row in side)
            assert numerator(left) == numerator(right)
            count += 1

    def directional_numerator(side):
        return sum((row[0]+3*row[h-2])**(m+1) for row in side)

    gap = sp.Rational(directional_numerator(left)-directional_numerator(right),
                      k*n*den**(m+1))
    def p(a, b):
        return sum((a*u+b*v)**m-(a*v+b*u)**m for u,v in rows)/k

    via_pullback = sp.Rational(4*(m+1), h)*pullback_formula(p, m, h, 3)
    expected = {
        (2, True): sp.Rational(8064, 25),
        (2, False): -sp.Rational(32256, 125),
        (3, True): -sp.Rational(16473600, 16807),
        (3, False): -sp.Rational(16473600, 2401),
    }[k, h == 3]
    assert gap == via_pullback and h*gap == expected
    return count, gap


def weighted_line_certificate(n, k):
    """At the first separating degree the projected diagonal gap is unchanged."""
    radii = list(range(1, 2*k+1))
    weights, lead = signed_weights(radii)
    d = 4*k-2
    projected = []
    for r in radii:
        row = [2*k+1]*n
        row[0] += 4*k+4
        row[1] += r
        row[-1] -= r
        projected.append(folded_shifts(row))
    gap = sum(w*sum(sum(value**d for value in image) for image in views)
              for w,views in zip(weights,projected))/n
    assert gap == 2*lead
    direction = [0]*n
    direction[1],direction[-1] = 1,-1
    assert all(sorted(value for value in view if value) == [-1,1]
               for view in folded_shifts(direction))
    return gap


def odd_crt_certificate(n, all_entries):
    """All odd multiples of 15 use only the four offsets ±1,±2 in the first gap."""
    assert n % 2 and n % 15 == 0
    p, q = sp.symbols("p q")
    delta = 0
    offsets = (-2,-1,1,2)
    for shift in offsets:
        B = sum(crt_b(j-shift) for j in offsets)
        C = sum(crt_c(j-shift) for j in offsets)
        for u,v in ((p,q),(-q,p)):
            delta += 10*((B*u+C*v)**4-(B*u-C*v)**4)
    assert sp.expand(delta-960*p*q*(p*p-q*q)) == 0
    images = []
    for mirror in (False, True):
        signals,_ = crt_images(n, mirror)
        images.append([view for row in signals for view in folded_shifts(row.tolist())])
    left,right = images
    if all_entries:
        for d in range(1,5):
            for indices in combinations_with_replacement(range(n//2), d):
                def numerator(side):
                    return sum(prod(row[j] for j in indices) for row in side)
                assert numerator(left) == numerator(right)
    def fifth(side):
        return sum((row[0]+row[1])**5 for row in side)
    gap = sp.Rational(fifth(left)-fifth(right), 2*n*5**5)
    assert gap == sp.Rational(16128, 125*n)
    return gap


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-length", type=int, default=16)
    args = parser.parse_args()
    if args.max_length < 6:
        parser.error("max-length must be at least 6")
    for n in range(4, args.max_length+1, 2):
        check_pushforward(n)
        weighted = [weighted_line_certificate(n,k) for k in (2,3)]
        print(f"L={n}: weighted d=6,10 projected power-sum gaps {weighted}")
        if n >= 6:
            for m in (4,6,8):
                check_pullback_basis(n//2, m)
            for k in (2,3):
                count,gap = square_hexagon_certificate(n,k)
                print(f"  K={k}, {count} symmetric projected coordinates through {2*k} equal; "
                      f"degree-{2*k+1} gap={gap}")
    for n in (15,45,75):
        check_pushforward(n)
        gap = odd_crt_certificate(n, all_entries=n==15)
        print(f"Odd CRT L={n}: projected fifth moment gap={gap}"
              + (", all projected coordinates through degree 4 equal" if n==15 else ""))


if __name__ == "__main__":
    main()
