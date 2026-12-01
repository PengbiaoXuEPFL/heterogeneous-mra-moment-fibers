"""Recompute the orbit counts and integer boundary minors printed in paper/main.tex."""
import argparse
import re
from math import gcd
from pathlib import Path

import sympy as sp

from scan_discrete import orbit_basis
from scan_projected import pivots_mod, quartic_dc_equations


PAPER = Path(__file__).resolve().parents[1] / "paper" / "main.tex"


def array_rows(source, anchor, labels, width):
    """Read the first displayed array after a named theorem or equation."""
    _, found, following = source.partition(r"\label{" + anchor + "}")
    assert found, f"Missing manuscript label: {anchor}"
    array = re.search(r"\\begin\s*\{array\}\s*\{[^\n]*\}\s*\n(.*?)\\end\s*\{array\}",
                      following, re.DOTALL)
    assert array, f"Missing array after {anchor}"
    body = re.sub(r"\\(?:toprule|midrule|bottomrule|hline)\b", "", array[1])
    rows = [[re.sub(r"\s+", "", cell) for cell in row.split("&")]
            for row in body.split(r"\\") if row.strip()]
    assert [row[0] for row in rows] == labels, f"Unexpected row labels after {anchor}"
    assert all(len(row) == width + 1 for row in rows), f"Unexpected column count after {anchor}"
    return [row[1:] for row in rows]


def fixed_monomials(cycle_lengths):
    """Coefficients of the cycle product, truncated after degree four."""
    coeffs = [1, 0, 0, 0, 0]
    for size in cycle_lengths:
        for degree in range(size, 5):
            coeffs[degree] += coeffs[degree - size]
    return sum(coeffs[1:])


def burnside_count(length):
    total = 0
    for shift in range(length):
        cycles = gcd(shift, length)
        total += fixed_monomials([length // cycles] * cycles)
        singletons = sum((2 * j - shift) % length == 0 for j in range(length))
        pairs = (length - singletons) // 2
        total += fixed_monomials([1] * singletons + [2] * pairs)
    count, remainder = divmod(total, 2 * length)
    assert remainder == 0
    return count


def check_orbit_counts(source):
    left_lengths, left_counts, right_lengths, right_counts = array_rows(
        source, "thm:gram-four", ["L", "N", "L", "N"], 9)
    lengths = list(map(int, left_lengths + right_lengths))
    assert lengths == list(range(5, 23))
    print("Theorem 4.1: dihedral orbit counts through degree four")
    for length, printed in zip(lengths, left_counts + right_counts):
        enumerated = sum(len(orbit_basis("D", length, degree)) for degree in range(1, 5))
        burnside = burnside_count(length)
        assert int(printed) == burnside == enumerated, (length, printed, burnside, enumerated)
        print(f"L={length:2d}  N={enumerated}")


def parse_determinant(cell):
    match = re.fullmatch(r"(-?)2\^(?:\{(\d+)\}|(\d))", cell)
    assert match, f"Expected a signed power of two, got {cell!r}"
    sign, braced, unbraced = match.groups()
    power = 2 ** int(braced or unbraced)
    return -power if sign else power


def check_boundary_minors(source):
    length_row, column_row, determinant_row = array_rows(
        source, "eq:fold-finite-matrix", ["L", r"\#\text{columns}", r"\det(E_qB_q)"], 8)
    lengths = list(map(int, length_row))
    assert lengths == list(range(11, 26, 2))
    print("\nTheorem 5.1: integer determinants of the selected boundary minors")
    for length, columns, determinant in zip(lengths, column_row, determinant_row):
        matrix = quartic_dc_equations(length)
        pivot_rows, pivot_columns = pivots_mod(matrix)
        assert list(pivot_columns) == list(range(matrix.shape[1]))
        assert int(columns) == len(pivot_columns), (length, columns, len(pivot_columns))
        exact = sp.Matrix(matrix[pivot_rows, :].tolist()).det(method="bareiss")
        assert parse_determinant(determinant) == exact, (length, determinant, exact)
        print(f"L={length}  columns={len(pivot_columns)}  det={exact}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this checker without -O so all assertions are enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex", type=Path, default=PAPER,
                        help="manuscript source (default: project paper/main.tex)")
    manuscript = parser.parse_args().tex.read_text(encoding="utf-8")
    check_orbit_counts(manuscript)
    check_boundary_minors(manuscript)
    print("\nAll 18 orbit counts and eight boundary minors agree with the manuscript.")
