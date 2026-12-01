"""Exact Jacobian grid for cyclic/dihedral MRA (all mixture weights unknown)."""
import argparse
import csv
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from pathlib import Path
import random

import numpy as np
import sympy as sp

from check_generic_jacobian import evaluate_orbit

PRIME = 1_000_003
OUTPUT = Path(__file__).resolve().parents[1] / "data" / "discrete_results.csv"


@lru_cache(maxsize=None)
def orbit_basis(group, length, degree):
    result, seen = [], set()
    signs = (1,) if group == "C" else (1, -1)
    for indices in combinations_with_replacement(range(length), degree):
        if indices in seen:
            continue
        orbit = {tuple(sorted((s*i+a) % length for i in indices))
                 for s in signs for a in range(length)}
        result.append(sorted(orbit))
        seen.update(orbit)
    return result


@lru_cache(maxsize=None)
def sample_signal(length, component):
    # Same positive integer witness for every K and degree at a given length.
    rng = random.Random(415_099 + 10_001 * length + component)
    return [rng.randrange(1, 1000) for _ in range(length)]


@lru_cache(maxsize=None)
def signal_data(group, length, degree, component):
    signal = sample_signal(length, component)
    return [evaluate_orbit(orbit, signal) for orbit in orbit_basis(group, length, degree)]


def jacobian(group, length, k, d):
    rows = []
    for degree in range(1, d+1):
        blocks = [signal_data(group, length, degree, j) for j in range(k)]
        for value_gradients in zip(*blocks):
            values, gradients = zip(*value_gradients)
            # Divide every signal column by its nonzero weight. E.g. w_j=1/K.
            rows.append([g % PRIME for gradient in gradients for g in gradient]
                        + [(v - values[-1]) % PRIME for v in values[:-1]])
    return np.asarray(rows, dtype=np.int64)


def modular_minor(array):
    """Return a nonzero integer minor modulo PRIME, in the pivot order given."""
    a = array.copy() % PRIME
    row_names = np.arange(len(a))
    cols = []
    det = 1
    for col in range(a.shape[1]):
        j = len(cols)
        pivots = np.flatnonzero(a[j:, col])
        if not len(pivots):
            continue
        pivot = j + pivots[0]
        a[[j, pivot]] = a[[pivot, j]]
        row_names[[j, pivot]] = row_names[[pivot, j]]
        x = int(a[j, col])
        det = det * x % PRIME
        factors = a[j+1:, col] * pow(x, -1, PRIME) % PRIME
        a[j+1:, col:] = (a[j+1:, col:] - factors[:, None] * a[j, col:]) % PRIME
        cols.append(col)
    return list(map(int, row_names[:len(cols)])), cols, det


def power_gram_count(length, k):
    remaining = max(0, length//2 + 3 - k)
    return remaining*(remaining+1)//2


def polynomial_product(left, right):
    result = Counter()
    for x, a in left.items():
        for y, b in right.items():
            result[tuple(sorted(x+y))] += a*b
    return result


def verify_left_kernel(group, length, k, jac):
    """Differentiate the complete set of independent phase-free Schur borders."""
    s = Counter({(i,): 1 for i in range(length)})
    features = [Counter({(): 1}), s, polynomial_product(s, s)]
    for lag in range(length//2):
        features.append(Counter(tuple(sorted((i,(i+lag) % length))) for i in range(length)))
    reps = [orbit[0] for d in range(1,5) for orbit in orbit_basis(group,length,d)]
    # Product of invariants has constant monomial coefficient on each orbit.
    # Thus the coefficient at one representative is its orbit-sum coefficient.
    gram_coeffs = np.array([[[poly[rep] for rep in [(),*reps]]
                             for right in features
                             for poly in [polynomial_product(left,right)]]
                            for left in features], dtype=np.int64)
    mixed = []
    for d in range(1,5):
        values = [[f for f,_ in signal_data(group,length,d,j)] for j in range(k)]
        mixed.extend((np.array(values,dtype=np.int64).sum(axis=0) % PRIME)
                     * pow(k,-1,PRIME) % PRIME)
    gram = gram_coeffs @ np.array([1,*mixed],dtype=np.int64) % PRIME
    h_inv = np.array(sp.Matrix(gram[:k,:k]).inv_mod(PRIME).tolist(), dtype=np.int64)
    remaining = len(features)-k
    null = np.vstack([-(h_inv @ gram[:k,k:]) % PRIME, np.eye(remaining,dtype=np.int64)])
    assert not np.any(gram @ null % PRIME)
    gradients = []
    for i in range(remaining):
        for j in range(i,remaining):
            # In the reduced update z_i^T dG z_j, z=( -H^-1 B ; I ).
            # Constants have zero derivative. Reduce between matrix products.
            pair = np.outer(null[:,i],null[:,j]) % PRIME
            gradients.append((pair.ravel() @ gram_coeffs.reshape(len(pair)**2,-1))[1:] % PRIME)
    normals = np.array(gradients)
    assert not np.any(normals @ jac % PRIME)
    assert len(modular_minor(normals)[0]) == len(gradients)
    return len(gradients)


def verify_quartic_classification():
    """Classify all L>=5 where the quadratic Gram forces a genuine defect."""
    # For 2<=K<=m+2, n+g(K) increases with K and max(n+g)=(m+2)(L+1).
    # At L>=23 the number of quartic orbit-sums alone exceeds this:
    # binom(L+3,4)/(2L) >= (L+4)(L+1)/2,
    # equivalent to L^2-19L-90>=0, increasing from L=23 onwards.
    assert 23**2-19*23-90 >= 0
    forced = set()
    for length in range(5,23):
        n_inv = sum(len(orbit_basis("D",length,d)) for d in range(1,5))
        for k in range(2,length//2+3):
            n = (length+1)*k-1
            if n_inv >= n > n_inv-power_gram_count(length,k):
                forced.add((length,k))
    assert forced == {(5,3), (6,4), (7,4), (8,5)}
    return sorted(forced)


def verify_bandlimited_transfer():
    """Sampling at L>d*M preserves every zero-weight monomial through degree d."""
    m, d = 3, 4
    tuples = [word for degree in range(1,d+1) for word in
              combinations_with_replacement(range(-m,m+1),degree)]
    haar = {word for word in tuples if sum(word) == 0}
    assert len(haar) == 31
    assert len({min(word, tuple(-j for j in reversed(word))) for word in haar}) == 25
    for length in (13,14,17,32):
        assert {word for word in tuples if sum(word) % length == 0} == haar
    # The strict inequality is necessary; the degree-four all-3 monomial aliases at L=12.
    assert sum([3]*4) % 12 == 0


def check_sixth_order_phase_border():
    """At (D5,K4) a phase-bearing degree-six border coexists with full column rank."""
    features = []
    for i in range(4):
        signal = sample_signal(5,i)
        s = sum(signal)
        # F=sum x_j^3 contains Re(z1^2 conj(z2)) in the Fourier basis.
        # F^2 therefore contains a nonzero doubled phase character.
        f = sum(v**3 for v in signal)
        features.append([1,s,s*s,s**3,f])
    v = sp.Matrix(features)
    gram = v.T*v / 4
    h = gram[:4,:4]
    border = gram[:4,4]
    assert h.det() != 0 and gram.det() == 0
    assert h.det()*gram[4,4] == (border.T*h.adjugate()*border)[0]


def scan(group, length, k, d):
    a = jacobian(group, length, k, d)
    row, col, minor = modular_minor(a)
    upper = min(a.shape)
    # The leading K Gram block is invertible generically (see the report).
    gram_relations = 0
    if d == 4 and k >= 2:
        gram_relations = power_gram_count(length,k)
        upper = min(upper, len(a)-gram_relations)
    assert len(col) == upper, (group,length,k,d,len(col),upper)
    genuine = len(a) >= a.shape[1] and len(col) < a.shape[1]
    if genuine:
        assert d == 4 and verify_left_kernel(group,length,k,a) == len(a)-len(col)
    return dict(model=group, L=length, K=k, d=d, N_param=a.shape[1],
                N_inv=len(a), generic_rank=len(col), upper=upper,
                defect=min(a.shape)-len(col), genuine=int(genuine),
                gram_relations_4=gram_relations, minor_mod_1000003=minor,
                rows=" ".join(map(str, row)), columns=" ".join(map(str,col)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    results = [scan("D", l, k, 4) for l in range(5,10) for k in range(2,6)]
    results += [scan("D",5,4,d) for d in (5,6)]
    for l in range(6,17):
        for group in ("C","D"):
            n = sum(len(orbit_basis(group,l,d)) for d in (1,2,3))
            for k in range(1, (n+1)//(l+1)+2):
                results.append(scan(group,l,k,3))
    verify_bandlimited_transfer()
    check_sixth_order_phase_border()
    with args.output.open("w",newline="") as out:
        writer = csv.DictWriter(out, fieldnames=results[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(results)
    print("Gram-forced genuine quartic cases, all L>=5,K>=2:", verify_quartic_classification())
    print("rows", len(results))
    for v in results:
        if v["upper"] != v["generic_rank"] or v["defect"]:
            print(*(v[k] for k in ("model","L","K","d","N_inv","N_param","generic_rank","upper","defect")))


if __name__ == "__main__":
    main()
