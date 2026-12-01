"""Recover the rational conic from numerical hits and verify full dihedral tensors.

The coefficients of each moment equation are recovered from an unisolvent
integer grid. No circle equation or Fourier identity is used to form them.
"""

import argparse
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp


P, Q, T, Z = sp.symbols("p q t z")
DEFAULT_DATA = Path(__file__).with_name("numerical_hits.json")


def basis(length):
    a = np.full(length, 2, dtype=np.int64)
    a[0] += 4
    b, c = np.zeros_like(a), np.zeros_like(a)
    b[1], b[-1] = 1, -1
    c[2], c[-2] = 1, -1
    return a, b, c


def numerator_rows(length, p, q, denominator=1):
    a, b, c = basis(length)
    a = denominator * a
    return np.stack([a + denominator*b, a + denominator*c,
                     a + p*b + q*c, a - q*b + p*c])


def coordinate_indices(length):
    # Translate the first tensor index to zero. Permute the remaining indices.
    return [np.array([(0,) + tail for tail in itertools.combinations_with_replacement(
        range(length), d-1)], dtype=np.int64) for d in (1, 2, 3)]


def integer_residues(rows, indices):
    """Differences of orbit sums (Y-X), before dividing by 4L and row scales."""
    length = rows.shape[1]
    shifts = np.arange(length)
    group = np.stack([(offset + sign*shifts) % length
                      for offset in shifts for sign in (1, -1)])
    result = []
    for reps in indices:
        # The bound also protects CLI inputs if the rational denominator changes.
        bound = 4 * len(group) * int(np.abs(rows).max())**reps.shape[1]
        dtype = np.int64 if bound <= np.iinfo(np.int64).max else object
        reached = rows.astype(dtype)[:, group[:, reps]]
        totals = reached.prod(axis=-1).sum(axis=1)
        result.extend((totals[2] + totals[3] - totals[0] - totals[1]).tolist())
    return result


def extract_ideal(length):
    powers = [(i, d-i) for d in range(4) for i in range(d+1)]
    monomials = [P**i * Q**j for i, j in powers]
    evaluation = sp.Matrix([[p**i * q**j for i, j in powers] for p, q in powers])
    indices = coordinate_indices(length)
    samples = sp.Matrix([integer_residues(numerator_rows(length, p, q), indices)
                         for p, q in powers])
    # Tensor entries are polynomials of total degree at most three.
    # Invert the interpolation map over Q, independently for every entry.
    coeffs = evaluation.inv() * samples
    distinct = set()
    for column in range(coeffs.cols):
        expr = sum(a*b for a, b in zip(coeffs.col(column), monomials))
        if expr:
            distinct.add(sp.Poly(expr, P, Q, domain=sp.QQ).monic().as_expr())
    generators = sp.groebner(sorted(distinct, key=sp.default_sort_key), P, Q, domain=sp.QQ)
    assert list(generators) == [P**2 + Q**2 - 1]
    return coeffs.cols, generators[0]


def conic_parameter(generator):
    # Intersect with the line q=t(1+p) through the known point (-1,0).
    roots = sp.solve(generator.subs(Q, T*(1+P)), P)
    (p,) = [root for root in roots if root != -1]
    q = sp.factor(T*(1+p))
    assert sp.cancel(generator.subs({P: p, Q: q})) == 0
    return p, q


def distance_and_spectrum(length, p, q):
    den = math.lcm(int(p.q), int(q.q))
    rows = numerator_rows(length, int(p*den), int(q*den), den)
    assert all(v == 0 for v in integer_residues(rows, coordinate_indices(length)))
    i = np.arange(length)
    costs = [[min(int(sum((x.astype(object) - y[(offset+sign*i) % length])**2))
                  for offset in i for sign in (1, -1)) for y in rows[2:]] for x in rows[:2]]
    direct = sp.Rational(min(costs[0][0]+costs[1][1], costs[0][1]+costs[1][0]), 2*den**2)
    expected = 4*(1-max(abs(p), abs(q)))
    assert direct == expected and direct > sp.Rational(1, 100)
    for row in rows:
        assert min(row) > 0
        polynomial = sp.Poly.from_list(row[::-1].tolist(), gens=Z, domain=sp.QQ)
        assert sp.gcd(polynomial, sp.Poly(Z**length-1, Z, domain=sp.QQ)).degree() == 0
    return direct


def fitted_coefficients(hit):
    row = hit["Y"][0]
    p, q = (row[1]-row[-1])/2, (row[2]-row[-2])/2
    assert abs(p-hit["p"]) < 1e-12 and abs(q-hit["q"]) < 1e-12
    return p, q


def infer_conic(hits):
    # Fit every quadratic coefficient, including linear and constant terms.
    # These floating-point results suggest an equation. extract_ideal proves it.
    if len(hits) < 6:
        raise ValueError("Six or more accepted two-component sector hits are needed")
    samples = [fitted_coefficients(hit) for hit in hits]
    design = np.array([[p*p, p*q, q*q, p, q, 1.] for p, q in samples])
    _, singular_values, right = np.linalg.svd(design, full_matrices=False)
    if singular_values[-2] < 1e-8 or singular_values[-1] > 1e-10:
        raise ValueError("The accepted samples do not isolate a quadratic relation")
    direction = right[-1]
    scale_index = next(i for i, coefficient in enumerate(direction) if abs(coefficient) > 1e-6)
    coefficients = [Fraction(float(v)).limit_denominator(24) for v in direction/direction[scale_index]]
    relation = sum(sp.Rational(v.numerator, v.denominator)*m for v, m in
                   zip(coefficients, [P**2, P*Q, Q**2, P, Q, 1]))
    print(f"{len(hits)} numerical samples: last two singular values {singular_values[-2]:.3g}, "
          f"{singular_values[-1]:.3g}; candidate relation {relation}")
    return sp.Poly(relation, P, Q).monic().as_expr()


def recover_hits(hits, p_expr, q_expr):
    grid = [Fraction(n, d) for d in range(1, 25) for n in range(0, d+1)
            if math.gcd(n, d) == 1]
    for length in range(5, 9):
        eligible = [h for h in hits if h["L"] == length]
        if not eligible:
            raise ValueError(f"No admissible structured hit for L={length}")
        hit = min(eligible, key=lambda h: h["residual"])
        p_raw, q_raw = fitted_coefficients(hit)
        # Rotate by a multiple of pi/2 (component permutation/reflection)
        # to put the fitted point in the sector p>0, |q|<=p.
        orbit = [(p_raw,q_raw), (-q_raw,p_raw), (-p_raw,-q_raw), (q_raw,-p_raw)]
        p_fit, q_fit = max(orbit, key=lambda pair: pair[0])
        t_fit = q_fit/(1+p_fit)
        candidates = []
        for mag in grid:
            t = sp.Rational(mag.numerator, mag.denominator) * (1 if t_fit >= 0 else -1)
            p, q = p_expr.subs(T, t), q_expr.subs(T, t)
            if abs(q) <= p and 4*(1-p) > sp.Rational(1, 100):
                candidates.append((abs(float(t)-t_fit), t, p, q))
        error, t, p, q = min(candidates)
        dist2 = distance_and_spectrum(length, p, q)
        print(f"L={length} seed={hit['seed']} R={hit['residual']:.3g} "
              f"fitted=({p_fit:.7f},{q_fit:.7f}) t~{t_fit:.7f} "
              f"exact t={t}, (p,q)=({p},{q}), |delta t|={error:.3g}, distance^2={dist2}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hits", type=Path, default=DEFAULT_DATA)
    args = parser.parse_args()
    hits = [h for h in json.loads(args.hits.read_text())["hits"] if h["round"] == 3
            and h["K"] == 2 and 5 <= h["L"] <= 8 and h["residual"] < 1e-14]
    candidate = infer_conic(hits)
    for length in range(5, 16):
        count, generator = extract_ideal(length)
        assert generator == candidate
        p_expr, q_expr = conic_parameter(generator)
        p, q = (expr.subs(T, sp.Rational(1, 3)) for expr in (p_expr, q_expr))
        dist2 = distance_and_spectrum(length, p, q)
        print(f"L={length:2}: {count:3} tensor coordinates, ideal=<{generator}>, "
              f"symbolic remainder=0, t=1/3 distance^2={dist2}")
    recover_hits(hits, p_expr, q_expr)


if __name__ == "__main__":
    main()
