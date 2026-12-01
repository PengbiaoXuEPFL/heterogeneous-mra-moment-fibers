"""Exact fourth-order rank at the L=12 alias boundary, for M=K=3.

Fourier coordinates are (s, Re z1, Im z1, ..., Re z3, Im z3).
Weights are (1,2,3)/6 with two free weight coordinates. For the integer
minors only, multiply the 21 signal columns by 6. Each real observable is
the real or imaginary part of a monomial, with no multiplicity factors.
"""
from itertools import combinations_with_replacement
from math import prod

import sympy as sp


X = sp.symbols("s x1 y1 x2 y2 x3 y3", real=True)
SAMPLES = ((512, 22, 0, 13, 2, 25, 9), (513, 10, 0, 1, 20, 21, 18),
           (514, 28, 0, 26, 14, 16, 1))


def moment_rows():
    modes = {0: X[0]}
    for j in range(1, 4):
        modes[j] = X[2*j-1] + sp.I*X[2*j]
        modes[-j] = sp.conjugate(modes[j])
    for d in range(1, 5):
        for word in combinations_with_replacement(range(-3, 4), d):
            total = sum(word)
            conjugate_word = tuple(-j for j in reversed(word))
            if total % 12 or word > conjugate_word:
                continue
            mono = prod(modes[j] for j in word)
            for part in ("real", "imag"):
                if part == "imag" and word == conjugate_word:
                    continue
                expr = sp.re(mono) if part == "real" else sp.im(mono)
                poly = sp.Poly(expr.expand(complex=True), *X)
                derivatives = [poly.diff(x) for x in X]
                values = [poly(*p) for p in SAMPLES]
                row = [k*der(*p) for k, p in enumerate(SAMPLES, 1) for der in derivatives]
                yield word, part, row + [v-values[-1] for v in values[:-1]]


def certify(name, matrix, expected_rank):
    dm = matrix.to_DM()
    cols = dm.rref()[1]
    rows = dm.transpose().rref()[1]
    assert len(rows) == len(cols) == expected_rank
    det = int(dm.extract(rows, cols).det())
    assert det % 1_000_003
    print(f"{name}: {matrix.rows} x {matrix.cols}, rank {expected_rank}, "
          f"minor mod 1000003 = {det % 1_000_003}, rows={rows}, cols={cols}")


def main():
    rows = list(moment_rows())
    assert {w for w, _, _ in rows if sum(w)} == {(-3, -3, -3, -3)}
    for group, continuous_rank, boundary_rank in (("D", 19, 20), ("C", 20, 22)):
        group_rows = [(w, r) for w, p, r in rows if group == "C" or p == "real"]
        baseline = sp.Matrix([r for w, r in group_rows if sum(w) == 0])
        boundary = sp.Matrix([r for _, r in group_rows])
        certify(f"{group}, L>=13", baseline, continuous_rank)
        certify(f"{group}, L=12", boundary, boundary_rank)
        if group == "D":
            # A weight-changing tangent survives on the full finite-group model:
            # dimensions of the unknown- and fixed-weight kernels are 3 and 2.
            certify("D, L>=13, fixed weights", baseline[:, :21], 18)
            certify("D, L=12, fixed weights", boundary[:, :21], 19)
            # Fix Im z1=0 in each component. At L=12 this is a restriction
            # on admissible signals, since arbitrary rotations change the alias.
            slice_cols = [j for j in range(23) if j not in (2, 9, 16)]
            certify("D, L=12, fixed absolute phases", boundary[:, slice_cols], 20)


if __name__ == "__main__":
    main()
