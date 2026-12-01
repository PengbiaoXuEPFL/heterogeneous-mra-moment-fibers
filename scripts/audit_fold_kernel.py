"""Independent time-domain audit of the homogeneous quartic odd-fold kernels.

Columns specify the common tensor value on a D_L orbit of unordered indices.
Rows in the restriction matrix are ordinary polynomial coefficients after
setting t[0]=0 and t[j]=t[-j]=y[j]. Use --basis to print each rational basis.
"""
import argparse
from itertools import combinations_with_replacement, product

import sympy as sp
from scan_projected import pivots_mod, quartic_dc_equations


def orbit_columns(length):
    columns = []
    lookup = {}
    for term in combinations_with_replacement(range(length), 4):
        if term in lookup:
            continue
        column = len(columns)
        columns.append(term)
        for shift in range(length):
            for sign in (-1, 1):
                image = tuple(sorted((shift + sign*i) % length for i in term))
                lookup[image] = column
    return columns, lookup


def restriction_matrix(length, columns, lookup):
    outputs = range(1, length//2 + 1)
    rows = {term: i for i, term in enumerate(combinations_with_replacement(outputs, 4))}
    matrix = sp.zeros(len(rows), len(columns))
    # Sum all ordered tensor entries, keeping their multinomial multiplicities.
    # An index zero contributes nothing because the projection omits that site.
    for indices in product(range(1, length), repeat=4):
        monomial = tuple(sorted(min(i, length-i) for i in indices))
        matrix[rows[monomial], lookup[tuple(sorted(indices))]] += 1
    return matrix


def audit(length, expected_rank, expected_nullity, show_basis):
    columns, lookup = orbit_columns(length)
    matrix = restriction_matrix(length, columns, lookup)
    basis = matrix.nullspace()
    rank = matrix.to_DM().rank()
    assert rank == expected_rank
    assert len(basis) == expected_nullity == matrix.cols - rank
    assert sp.Matrix.hstack(*basis).to_DM().rank() == len(basis)

    # Evaluate the actual four-mode fold at *every ordered* output entry.
    # This applies the 16-term operator directly to each lifted basis tensor.
    outputs = range(1, length//2 + 1)
    for indices in product(outputs, repeat=4):
        lifts = product(*[(j, length-j) for j in indices])
        input_columns = [lookup[tuple(sorted(lift))] for lift in lifts]
        for vector in basis:
            assert sum(vector[c] for c in input_columns) == 0
    print(f"L={length}: shape={matrix.shape}, Q-rank={rank}, "
          f"{len(basis)} basis vectors vanish on all {len(outputs)**4} ordered outputs")
    if show_basis:
        print("Tensor orbit representatives:", columns)
        for vector in basis:
            print(list(vector))


def check_boundary_minors():
    """Check the report's selected minor over Z for every finite boundary case."""
    expected = [-256, 512, 1024, 2048, 4096, 8192, 16384, 32768]
    for length, target in zip(range(11, 26, 2), expected):
        matrix = quartic_dc_equations(length)
        rows, columns = pivots_mod(matrix)
        assert len(columns) == matrix.shape[1]
        integer_minor = sp.Matrix(matrix).extract(rows, columns).to_DM().det()
        assert int(integer_minor) == target
        print(f"L={length}: integer boundary determinant {target}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--basis", action="store_true")
    args = parser.parse_args()
    for n, r, k in [(5, 5, 5), (7, 15, 5), (9, 33, 2)]:
        audit(n, r, k, args.basis)
    check_boundary_minors()
