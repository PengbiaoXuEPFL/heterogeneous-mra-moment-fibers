"""Exact Jacobian scans for rotating before the odd/even reflection folds.

Python 3, SymPy and NumPy. Run from the repository root with python -B scripts/scan_projected.py.
Linear dimensions are characteristic-zero ranks of polynomial coefficient maps.
Lower bounds are nonzero Jacobian minors modulo 1000003, valid over Q.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import prod
import argparse
import csv
import random
from pathlib import Path

import numpy as np
import sympy as sp


PRIME = 1000003
OUT = Path(__file__).resolve().parents[1] / "data" / "projected_results.csv"


def folds(n):
    if n % 2:
        return [(j, (-j) % n) for j in range(1, n // 2 + 1)]
    return [(j, (-1-j) % n) for j in range(n // 2)]


@lru_cache(None)
def cyclic_type(n, indices):
    # Every translated representative with zero as an index is considered.
    return min(tuple(sorted((x-i) % n for x in indices)) for i in indices)


@lru_cache(None)
def degree_map(n, d):
    pairs = folds(n)
    multi = list(combinations_with_replacement(range(len(pairs)), d))
    rows = []
    for inds in multi:
        row = Counter(cyclic_type(n, tuple(sorted(indices)))
                      for indices in product(*(pairs[j] for j in inds)))
        rows.append(row)
    columns = sorted(set().union(*(r.keys() for r in rows)))
    # Orbit stabilizers and the common 1/n multiply columns by nonzero
    # constants and do not change row dependence.
    coeff = sp.Matrix([[row[c] for c in columns] for row in rows])
    pivots = coeff.T.to_DM().rref()[1]
    return tuple(multi[i] for i in pivots)


def values_and_grad(n, multi, row):
    pairs = folds(n)
    images = [[row[(a-s)%n] + row[(b-s)%n] for a, b in pairs] for s in range(n)]
    evaluated, derivatives = [], []
    for inds in multi:
        value = 0
        grad = [0]*n
        for s, img in enumerate(images):
            term = prod(img[j] for j in inds)
            value += term
            for j in inds:
                left, right = pairs[j]
                derivative = term // img[j]
                grad[(left-s) % n] += derivative
                grad[(right-s) % n] += derivative
        # Even fold has exact common null mode, of alternating sign.
        if not n % 2:
            assert sum(grad[::2]) == sum(grad[1::2])
        evaluated.append(value)
        derivatives.append(grad[:n if n % 2 else n-1])
    return np.asarray(evaluated, dtype=np.int64), np.asarray(derivatives, dtype=np.int64)


def pivots_mod(matrix):
    rows = matrix.copy() % PRIME
    ids = list(range(len(rows)))
    chosen, columns = [], []
    for col in range(rows.shape[1]):
        lead = len(chosen)
        found = np.flatnonzero(rows[lead:, col])
        if not len(found):
            continue
        pivot = lead + int(found[0])
        rows[[lead, pivot]] = rows[[pivot, lead]]
        ids[lead], ids[pivot] = ids[pivot], ids[lead]
        inv = pow(int(rows[lead,col]), -1, PRIME)
        rows[lead] = (rows[lead] * inv) % PRIME
        rows[lead+1:] = (rows[lead+1:] - rows[lead+1:, col, None]*rows[lead]) % PRIME
        chosen.append(ids[lead]); columns.append(col)
    return chosen, columns


def det_mod(matrix):
    arr = matrix.copy() % PRIME
    value = 1
    for col in range(len(arr)):
        hits = np.flatnonzero(arr[col:,col])
        if not len(hits):
            return 0
        pivot = col + int(hits[0])
        if pivot != col:
            arr[[pivot, col]] = arr[[col, pivot]]
            value = -value
        p = int(arr[col, col])
        value = value*p % PRIME
        multipliers = (arr[col+1:,col]*pow(p, -1, PRIME)) % PRIME
        arr[col+1:] = (arr[col+1:] - multipliers[:,None]*arr[col]) % PRIME
    return value % PRIME


def scan(n, k, d):
    multis = [m for degree in range(1, d+1) for m in degree_map(n, degree)]
    rng = random.Random(280000+n)
    points = [[rng.randrange(1,50) for _ in range(n)] for _ in range(k)]
    vals, grads = zip(*(values_and_grad(n, multis, x) for x in points))
    jac = np.column_stack([*grads, *(v-vals[-1] for v in vals[:-1])])
    # The true normalized Jacobian additionally has row factors 1/L and
    # signal-column factors w_i. Take positive w_i=i/sum(1..K); all scales
    # are nonzero modulo PRIME. Last signal column per even component can
    # be dropped, since grad annihilates its alternating Nyquist vector.
    row_ids, col_ids = pivots_mod(jac)
    rank = len(row_ids)
    determinant = det_mod(jac[np.ix_(row_ids, col_ids)])
    assert determinant != 0 and rank == min(jac.shape)
    return dict(model="pMRA_odd" if n%2 else "pMRA_even_quotient",
                L=n, K=k, d=d, N_param=jac.shape[1], N_inv=len(multis), generic_rank=rank,
                defect=min(jac.shape)-rank, genuine=int(len(multis) >= jac.shape[1] > rank),
                N_param_raw=k*n+k-1, minor_mod_1000003=determinant,
                rows=" ".join(map(str,row_ids)), columns=" ".join(map(str,col_ids)))


def absolute_frequency(k, n):
    t = k % n
    return min(t, n-t)


def signed_sums(indices, n):
    return {absolute_frequency(sum(sign*k for k, sign in zip(indices, signs)), n)
            for signs in product((1,-1), repeat=len(indices))}


def check_cubic_projection(n):
    """All invariant tensors on the Nyquist-visible coordinates, or full odd D_n.

    Each zero-sum triple has a unique signed multiset up to overall negation
    once its absolute indices are known. For odd n>=7 the missing central
    test coordinate imposes u0=-2*sum(ui); the nonresonant i,i,j entries
    and (1,1,1) recover the coefficients of the monomials involving u0.
    """
    visible = [k for k in range(n) if n % 2 or k != n//2]
    for degree in range(1,4):
        types = {}
        for multiset in combinations_with_replacement(visible, degree):
            if sum(multiset) % n:
                continue
            absolute = tuple(sorted(absolute_frequency(k,n) for k in multiset))
            signed = min(multiset, tuple(sorted(-k % n for k in multiset)))
            assert types.setdefault(absolute, signed) == signed
        if n % 2 and degree == 3 and n >= 7:
            for i in range(1,n//2+1):
                assert any(j != i and (min(i,j), i, max(i,j)) not in types
                           for j in range(1,n//2+1))
            assert (1,1,1) not in types
        expected_loss = int(n == 5 and degree == 3)
        assert len(types)-len(degree_map(n,degree)) == expected_loss


def quartic_dc_equations(n):
    """Rows absent from the all-positive resonant quartic support.

    In order of increasing number of positive indices, columns multiply
    S^4, S^2 u_i^2, or S*u_{i}u_{j}u_{k}, with S=sum(ui). The factors
    -2 in the eliminated coordinate u0=-2S are invertible column scales.
    The resonant pure quartic coefficients can then be read off one by one.
    """
    frequencies = range(1,n//2+1)
    missing = [t for t in combinations_with_replacement(frequencies,4)
               if 0 not in signed_sums(t,n)]
    columns = [((),4)] + [((i,i),2) for i in frequencies]
    columns += [(t,1) for t in combinations_with_replacement(frequencies,3)
                if 0 in signed_sums(t,n)]
    indices = {term:index for index,term in enumerate(missing)}
    matrix = np.zeros((len(missing),len(columns)),dtype=np.int64)
    for j,(part,degree) in enumerate(columns):
        for more in product(frequencies,repeat=degree):
            row = indices.get(tuple(sorted(part+more)))
            if row is not None:
                matrix[row,j] += 1
    return matrix


def verify_projection_theorems():
    for n in range(5,17):
        check_cubic_projection(n)
    # These are the finite cases below the elementary large-q proof in the
    # report. At 5,7,9 verify the actual deficiency also from exact Q ranks.
    for n in range(5,27,2):
        matrix = quartic_dc_equations(n)
        rows, cols = pivots_mod(matrix)
        nullity = matrix.shape[1]-len(cols)
        assert nullity == {5:5, 7:5, 9:2}.get(n,0)
        if nullity:
            assert sp.Matrix(matrix.shape[0], matrix.shape[1],
                             matrix.ravel().tolist()).to_DM().rank() == len(cols)
        det = det_mod(matrix[np.ix_(rows,cols)])
        assert det != 0
        print(f"Odd L={n}, fourth-order projection kernel={nullity}, "
              f"reduced coefficient minor={det} mod {PRIME}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write computed CSV; default is verify")
    args = parser.parse_args()
    verify_projection_theorems()
    cases = {(n,k,d) for n in (5,7,9,11) for k in (2,3,4) for d in (3,4)}
    for n in range(6,17):
        dim = sum(len(degree_map(n, j)) for j in (1,2,3))
        num_signal = n if n%2 else n-1
        for k in range(1,(dim+1)//(num_signal+1)+2):
            cases.add((n,k,3))
    result = [scan(*case) for case in sorted(cases)]
    for row in result:
        print(row['L'],row['K'],row['d'],row['N_param'],row['N_inv'],row['generic_rank'],row['defect'])
    if args.write:
        with OUT.open('w', newline='') as f:
            writer = csv.DictWriter(f,fieldnames=result[0].keys(), lineterminator='\n')
            writer.writeheader(); writer.writerows(result)
    else:
        with OUT.open(newline='') as f:
            assert list(csv.DictReader(f)) == [{k:str(v) for k,v in row.items()} for row in result]


if __name__ == "__main__":
    main()
