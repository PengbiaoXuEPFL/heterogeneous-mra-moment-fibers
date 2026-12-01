"""Exact Jacobians for bandlimited SO(2)/O(2) mixtures on a rotation slice.

The coordinates in one row are (a0, positive real z1, Re z2, Im z2, ...).
Zero-total-frequency monomials and their conjugates give a real basis:
one real part per conjugate pair for O(2), plus its imaginary part for
SO(2) when the two monomials differ. Degree zero is excluded. CSV rows
and columns are zero based in the ordering generated here. Positive integer
witnesses, scaled integer minors, and analytic upper bounds certify all
ranks in characteristic zero. No finite-field rank alone is an upper bound.
"""
import argparse
import csv
from itertools import combinations_with_replacement
from math import prod, comb
from pathlib import Path
import random
import sympy as sp

PRIME = 1000003


def basis(m, group, degree, grid_length=None):
    modes = tuple(range(-m,m+1))
    result = []
    for d in range(1,degree+1):
        for powers in combinations_with_replacement(modes,d):
            total = sum(powers)
            if (total if grid_length is None else total % grid_length) != 0:
                continue
            opposite = tuple(-f for f in reversed(powers))
            if powers > opposite:
                continue
            result.append((powers,0))
            if group == 'SO2' and powers != opposite:
                result.append((powers,1))
    return result


def product(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])


def evaluate(moment, sample):
    powers, part = moment
    a, r, *pair_coordinates = sample
    z = [(a,0),(r,0)] + list(zip(pair_coordinates[::2],pair_coordinates[1::2]))
    terms = [(z[abs(f)][0], (1 if f>=0 else -1)*z[abs(f)][1]) for f in powers]
    def monomial(skip=None):
        value = (1,0)
        for idx,t in enumerate(terms):
            if idx != skip:
                value = product(value,t)
        return value
    value = monomial()[part]
    gradient = [0]*len(sample)
    for i,f in enumerate(powers):
        deriv = monomial(i)
        j = abs(f) if abs(f)<2 else 2*abs(f)-2
        gradient[j] += deriv[part]
        if abs(f)>=2:
            gradient[j+1] += product(deriv,(0,1 if f>0 else -1))[part]
    return value, gradient


def jacobian(labels, samples, known):
    k = len(samples)
    rows = []
    for moment in labels:
        vals, grads = zip(*(evaluate(moment, sample) for sample in samples))
        # Positive integer weights 1,2,...,K, normalized by W=K(K+1)/2.
        # Multiply all signal columns by W; weight columns use independent w1..w(K-1).
        row = [v*(i+1) for i,grad in enumerate(grads) for v in grad]
        if not known:
            row += [v-vals[-1] for v in vals[:-1]]
        rows.append(row)
    return rows


def pivots(rows):
    cache, out = {}, []
    for i, row in enumerate(rows):
        v = [x % PRIME for x in row]
        for j in sorted(cache):
            z = v[j]
            if z:
                v = [(a-z*b)%PRIME for a,b in zip(v,cache[j])]
        if not any(v):
            continue
        j = next(j for j,x in enumerate(v) if x)
        inv = pow(v[j],-1,PRIME)
        cache[j] = [x*inv % PRIME for x in v]
        out.append(i)
    return out, sorted(cache)


def samples_for(m,k):
    rng = random.Random(190291+m)
    return [tuple([512+i, rng.randrange(1,30)] + [rng.randrange(1,30) for _ in range(2*m-2)]) for i in range(k)]


def structural_bound(m, k, d, known, n, p):
    # All homogeneous powers P_i=|z_i|² are algebraically independent with s.
    # Leading K columns among (1,s,s²,P1,...,PM) are generically independent
    # for K>=3 up to its width. Schur solves for the trailing P_i P_j entries.
    # No product eliminated this way is a pure DC moment.
    missing = max(0, m+3-k)
    gram = comb(missing+1, 2) if d>=4 and k>=3 else 0
    dc = max(0, d-k) if known else 0
    return min(p,n-gram-dc)


def verify_left_normals(m, k, d, labels, jmat, samples, known, rank):
    """Independent exact classification of *all* left normals at genuine cells.

    The normals are zero on every moment coordinate containing phase. Each
    Gram normal is the differential of a (bordered) determinantal relation,
    up to a nonzero leading determinant. DC normals at fixed weights come
    from moment-map differentiation; elimination gives algebraic relations.
    """
    lookup = {label:i for i,label in enumerate(labels)}
    normals = []
    if d>=4 and k>=3:
        v = [(), (0,), (0,0)] + [(-i,i) for i in range(1,m+1)]
        values = sp.Matrix([[evaluate((modes,0), x)[0] if modes else 1
                             for modes in v] for x in samples])
        assert values.rank() == min(k,len(v))
        kernel = values.nullspace()
        for j,left in enumerate(kernel):
            for right in kernel[j:]:
                a = [0]*len(labels)
                for i,wm in enumerate(v):
                    for l,wn in enumerate(v):
                        freq = tuple(sorted(wm+wn))
                        if freq:
                            a[lookup[freq,0]] += left[i]*right[l]
                normals.append(a)
    if known and d>k:
        z = sp.Symbol('z')
        ann = prod(z - sample[0] for sample in samples)
        for e in range(d-k):
            primitive = sp.Poly(sp.integrate(z**e*ann,z),z)
            a = [0]*len(labels)
            for (deg,),coeff in primitive.terms():
                if deg:
                    a[lookup[(0,)*deg,0]] = coeff
            normals.append(a)
    assert normals
    normals = sp.Matrix(normals)
    assert normals*jmat == sp.zeros(normals.rows,jmat.cols)
    assert normals.rank() == len(labels)-rank
    return f"phase_free:{normals.rank()}"


def scan():
    result=[]
    for m in (2,3):
        for group in ('O2','SO2'):
            labels = basis(m, group, 5)
            # Sampling more than 5M points introduces no aliases to this order.
            assert basis(m, group, 5, grid_length=5*m+1) == labels
            for k in (2,3,4):
                for known in (False,True):
                    samples=samples_for(m,k)
                    rows=jacobian(labels,samples,known)
                    for d in range(1,6):
                        n = sum(len(modes)<=d for modes,_ in labels)
                        rr,cc = pivots(rows[:n])
                        r = len(rr)
                        p = len(rows[0])
                        bound = structural_bound(m,k,d,known,n,p)
                        assert r == bound
                        # Compute the integer minor in characteristic zero before reduction.
                        jmat = sp.Matrix(rows[:n])
                        residue = int(jmat.extract(rr,cc).to_DM().det())%PRIME
                        assert residue
                        genuine = (n>=p and r<p)
                        left = ''
                        if genuine:
                            left = verify_left_normals(m,k,d,labels[:n],jmat,samples,known,r)
                        result.append(dict(model=group,M=m,K=k,
                            weights='known' if known else 'unknown',d=d,
                            N_param_raw=p+k,N_param=p,N_inv=n,generic_rank=r,
                            defect=min(n,p)-r,genuine=int(genuine),
                            minor_mod_1000003=residue,
                            rows=' '.join(map(str,rr)),columns=' '.join(map(str,cc)),
                            left_kernel_genuine=left))
    return result


def phase_free_quartic_rank(m, k, known):
    # Coordinates generated by s, P1,...,Pm with weighted degrees 1,2,...,2.
    n = 4 + 3*m + comb(m+1,2)
    missing = max(0,m+3-k)
    loss = comb(missing+1,2)
    if known:
        loss += min(4,2*k-1) - min(4,k)
    return n-loss


def verify_all_k_formula():
    # Fixed K rank checks; the proof of the unbounded formula is in the report.
    for m in (2,3):
        labels = basis(m,'O2',4)
        pf_labels = [(f,p) for f,p in labels if f == tuple(-a for a in reversed(f))]
        for k in range(1,9):
            samples = samples_for(m,k)
            for known in (False,True):
                expected = phase_free_quartic_rank(m,k,known)
                pf_rows = jacobian(pf_labels,samples,known)
                assert len(pivots(pf_rows)[0]) == expected
                if m == 2:
                    full = jacobian(labels,samples,known)
                    assert len(pivots(full)[0]) == expected + min(2,k)


def verify_generic_fiber_coordinates():
    # Complete symbolic two-parameter fiber through the K=3, M=2 witness.
    x, u, v = sp.symbols('x u v')
    samples = samples_for(2,3)
    weights = [sp.Rational(i,6) for i in (1,2,3)]
    functional = lambda h: sum(w*h.subs(x,s[0]) for w,s in zip(weights,samples))
    mus = [functional(x**i) for i in range(5)]
    c0,c1 = sp.Matrix([[mus[0], mus[1]], [mus[1], mus[2]]]).inv()*sp.Matrix([-mus[2],-mus[3]])
    tangent = x**2+c1*x+c0
    original_f = prod(x-s[0] for s in samples)
    cubic = original_f+u*tangent
    powers = [sp.interpolate([(s[0],s[1]**2) for s in samples],x),
              sp.interpolate([(s[0],s[2]**2+s[3]**2) for s in samples],x)]
    phase = sp.interpolate([(s[0],s[1]**2*s[2]) for s in samples],x)
    phase_new = phase+v*tangent
    def new_value(h):
        remainder = sp.Poly(sp.rem(h,cubic,x),x)
        return sum(mus[i]*remainder.nth(i) for i in range(3))
    pf_features = ([x**d for d in range(5)]
                   + [x**j*p for p in powers for j in range(3)]
                   + [p*q for i,p in enumerate(powers) for q in powers[i:]])
    for h in pf_features:
        assert sp.expand(new_value(h)-functional(h)) == 0
    for j in range(2):
        assert sp.expand(new_value(x**j*phase_new)-functional(x**j*phase)) == 0
    # These two invisible coordinates recover u and v at full rank on this chart.
    assert sp.Poly(cubic,x).nth(2) == sp.Poly(original_f,x).nth(2) + u
    assert sp.Poly(phase_new,x).nth(2) == sp.Poly(phase,x).nth(2) + v


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).resolve().parents[1] / 'data' / 'continuous_results.csv')
    args = parser.parse_args()
    verify_all_k_formula()
    verify_generic_fiber_coordinates()
    data = scan()
    with args.output.open('w',newline='') as out:
        writer = csv.DictWriter(out,fieldnames=data[0].keys(),lineterminator='\n')
        writer.writeheader()
        writer.writerows(data)
    for row in data:
        if row['genuine']:
            print(*(row[key] for key in ('model','M','K','weights','d','N_inv',
                                         'N_param','generic_rank','left_kernel_genuine')))
    print(f'{len(data)} rank bounds and nonzero integer minors certified.')
