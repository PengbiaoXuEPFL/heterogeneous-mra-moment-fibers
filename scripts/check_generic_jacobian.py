#!/usr/bin/env python3
"""Exact dihedral mixture Jacobians and nonzero minor certificates over Q.

Use --write to create generic_jacobian_certificates.json; with no arguments
the calculation is rerun and compared to the shipped certificate. Integer
orbit sums F_I are |orbit(I)| times the corresponding tensor coordinate.
Rows are ordered first by degree, then by the lexicographically least sorted
index tuple in the orbit. Columns are signal entries, component by
component, followed by w_1,...,w_{K-1}, with w_K=1-sum_{i<K} w_i.

One exceptional upper bound is structural. For (L,K,d)=(5,3,4), write
s=sum(x), P=sum(x_i^2), Q=sum(x_i x_{i+1}). In the rank-at-most-three Gram
matrix of (1,s,s^2,P,Q), the leading three-by-three block is invertible at
distinct component sums. Its Schur complement expresses E(P^2), E(PQ),
E(Q^2) in the other moment coordinates. There are 19 coordinates and these
three may be removed: the six quadratics in the degree-two invariants
(s^2,P,Q) are linearly independent, since these three invariants themselves
are algebraically independent. The rank is therefore <=16 on a dense
open set, hence everywhere by polynomiality of minors. All other upper
bounds used below come from the row/column counts.
"""

import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import json
from math import prod
from pathlib import Path

import sympy as sp

POINT = (
    (4, 5, 1, 6, 5, 1, 3, 5, 2, 2, 1, 3, 7, 2, 7, 5, 3, 6, 2, 7, 1, 4, 3, 4),
    (1, 3, 7, 1, 2, 1, 4, 3, 1, 3, 2, 3, 3, 5, 5, 4, 3, 1, 5, 5, 5, 5, 2, 3),
    (5, 1, 1, 6, 6, 7, 2, 7, 5, 5, 7, 5, 6, 6, 7, 1, 1, 1, 3, 7, 2, 7, 5, 4),
)
PRIME = 101
DEFAULT_CERTIFICATE = Path(__file__).resolve().parents[1] / "data" / "generic_jacobian_certificates.json"


@lru_cache(maxsize=None)
def orbit_basis(length, degree):
    basis = []
    seen = set()
    for rep in combinations_with_replacement(range(length), degree):
        if rep in seen:
            continue
        orbit = {tuple(sorted((a + sign*j) % length for j in rep))
                 for a in range(length) for sign in (-1, 1)}
        assert rep == min(orbit)
        basis.append((rep, sorted(orbit)))
        seen.update(orbit)
    return basis


def evaluate_orbit(orbit, signal):
    """Compute F and its integer partial derivatives at a positive point."""
    value = 0
    grad = [0] * len(signal)
    for indices in orbit:
        monomial = prod(signal[j] for j in indices)
        value += monomial
        for j in indices:
            grad[j] += monomial // signal[j]
    return value, grad


def jacobian_rows(orbit_definitions, signals):
    # Removing w_k from each signal-derivative column leaves integer entries.
    rows = []
    for _, orbit in orbit_definitions:
        values, gradients = zip(*(evaluate_orbit(orbit, x) for x in signals))
        rows.append([entry for grad in gradients for entry in grad]
                    + [value - values[-1] for value in values[:-1]])
    return rows


def modular_pivots(rows):
    pivots, selected, echelon = [], [], []
    for idx, row in enumerate(rows):
        reduced = [int(v) % PRIME for v in row]
        for pivot, vector in zip(pivots, echelon):
            c = reduced[pivot]
            if c:
                reduced = [(x-c*y) % PRIME for x, y in zip(reduced, vector)]
        pivot = next((j for j, v in enumerate(reduced) if v), None)
        if pivot is None:
            continue
        inv = pow(reduced[pivot], -1, PRIME)
        echelon.append([(v*inv) % PRIME for v in reduced])
        pivots.append(pivot)
        selected.append(idx)
    return selected, sorted(pivots)


def check_nondegeneracy(signals):
    length = len(signals[0])
    z = sp.Symbol("z")
    sums = [sum(row) for row in signals]
    assert len(set(sums)) == len(signals)
    odd_parts = []
    for x in signals:
        assert min(x) > 0
        assert sp.gcd(sum(c*z**j for j, c in enumerate(x)), z**length-1) == 1
        orbit = {tuple(x[(a+sign*j) % length] for j in range(length))
                 for a in range(length) for sign in (-1, 1)}
        assert len(orbit) == 2*length
        odd_parts.append({tuple(v[j] - v[-j] for j in range(length)) for v in orbit})
    # Distinct coordinate sums distinguish every pair of even parts; this
    # independent test separates the odd parts even after an arbitrary posing.
    assert all(left.isdisjoint(right) for left, right in combinations(odd_parts, 2))


def gram_check(signals, weights):
    v = sp.Matrix([[1, sum(x), sum(x)**2, sum(c*c for c in x),
                    sum(x[i]*x[i-1] for i in range(len(x)))] for x in signals])
    gram = v.T * sp.diag(*weights) * v
    h = gram[:3, :3]
    b = gram[:3, 3:]
    assert h.det() != 0 and gram[3:, 3:] == b.T * h.inv() * b
    # Jacobian of (s^2,P,Q) in variables (x0,x1,x2) at e0.
    assert sp.Matrix([[2,2,2],[2,0,0],[0,1,0]]).det() == 4


def check_moment_demixing(signals, weights):
    """Unmix degree <=3 orbit sums from invariant polynomial expectations alone.

    The first block synthesizes those observations at the certificate point.
    The decoder receives only scalar moments and (E[s^j F]) columns. Each
    entry is a contraction of the measured tensor of degree j+deg(F).
    """
    k, length = len(signals), len(signals[0])
    totals = [sum(x) for x in signals]
    scalar = [sum(w*s**j for w,s in zip(weights, totals)) for j in range(2*k)]
    all_orbits = [orbit for d in (1,2,3) for _,orbit in orbit_basis(length, d)]
    component_features = sp.Matrix([[evaluate_orbit(o, x)[0] for o in all_orbits]
                                    for x in signals])
    observed = sp.Matrix([[w*s**j for w,s in zip(weights, totals)] for j in range(k)]) * component_features
    # Prony recovery: the annihilating monic polynomial vanishes at all sums.
    hankel = sp.Matrix(k, k, lambda i,j: scalar[i+j])
    coeff = hankel.inv() * -sp.Matrix(scalar[k:2*k])
    z = sp.Symbol("z")
    roots = sp.roots(z**k + sum(coeff[i]*z**i for i in range(k)), z)
    assert len(roots) == k and all(mult == 1 for mult in roots.values())
    ordered = sorted(roots)
    vandermonde = sp.Matrix([[s**j for s in ordered] for j in range(k)])
    recovered_w = vandermonde.inv() * sp.Matrix(scalar[:k])
    recovered_f = sp.diag(*(1/w for w in recovered_w)) * vandermonde.inv() * observed
    order = sorted(range(k), key=totals.__getitem__)
    assert ordered == [totals[i] for i in order]
    assert list(recovered_w) == [weights[i] for i in order]
    assert recovered_f == component_features[order, :]


def certify_case(length, k):
    signals = [row[:length] for row in POINT[:k]]
    check_nondegeneracy(signals)
    weights = [Fraction(i, k*(k+1)//2) for i in range(1, k+1)]
    check_moment_demixing(signals, weights)
    if (length, k) == (5, 3):
        gram_check(signals, weights)
    parameters = k*length+k-1
    scales = [w for w in weights for _ in range(length)] + [Fraction(1)]*(k-1)
    rows = []
    levels = []
    for degree in range(1, 6):
        rows.extend(jacobian_rows(orbit_basis(length, degree), signals))
        row_ids, cols = modular_pivots(rows)
        r = len(cols)
        bound = 16 if (length,k,degree) == (5,3,4) else min(len(rows), parameters)
        assert r == bound
        # Fraction-free elimination over Z by SymPy (ZZ rank equals Q rank).
        dense = sp.Matrix(rows)
        assert dense.to_DM().rank() == r
        if (length, k, degree) == (5, 3, 4):
            # If the weights are given, the first 15 signal columns already
            # have full rank, for any three fixed positive weights.
            assert dense[:15, :15].to_DM().det() == 8242581150720000000
        det = int(dense.extract(row_ids, cols).to_DM().det())
        assert det % PRIME != 0
        exact = det * prod(scales[j] for j in cols)
        levels.append({
            "degree": degree, "coordinates": len(rows), "Q_rank": r,
            "rows_zero_based": row_ids, "cols_zero_based": cols,
            "integer_minor": str(det), "integer_minor_mod_101": det % PRIME,
            "orbit_sum_Jacobian_minor_Q": str(exact),
        })
        if r == parameters:
            break
    assert levels[-1]["Q_rank"] == parameters
    return {"L": length, "K": k, "weights": [str(w) for w in weights],
            "parameters": parameters, "first_full_degree": levels[-1]["degree"],
            "levels": levels}


def build_certificate():
    cases = [(l,k) for l in range(5, 9) for k in (2, 3)]
    # The requested grid is underdetermined at order 3. These two checks
    # test cubic local identifiability at the first dimensionally feasible L.
    cases.extend([(10,2), (24,3)])
    return {
        "signals": POINT, "point_convention": "Use the first K rows truncated to the first L entries.",
        "basis": "Sum distinct orbit monomials, ascending degree then lexicographic canonical index tuple.",
        "columns": "All K*L signal coordinates, then K-1 independent mixture weights.",
        "integer_minor": "Signal columns divided by their component weight; indices ascending and zero-based.",
        "cases": [certify_case(l,k) for l,k in cases],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--write", action="store_true", help="export freshly calculated certificates")
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    args = parser.parse_args()
    result = build_certificate()
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.write:
        args.certificate.write_text(text)
    else:
        assert json.loads(text) == json.loads(args.certificate.read_text()), "Certificate mismatch"
    for case in result["cases"]:
        ranks = " ".join(str(x["Q_rank"]) for x in case["levels"])
        print(f"L={case['L']:2d} K={case['K']} n={case['parameters']:2d} ranks={ranks}"
              f" first_full={case['first_full_degree']}"
              f" detZ_mod101={case['levels'][-1]['integer_minor_mod_101']}")
    print("Hankel/Vandermonde demixing recovered all degree <=3 component orbit sums in every case.")
    print(f"Exact certificates {'written to' if args.write else 'verified against'} {args.certificate}")


if __name__ == "__main__":
    main()
