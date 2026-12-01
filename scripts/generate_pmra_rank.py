"""Regenerate the three ordered-output rank minors and their inverses modulo 101.

Run with SymPy and NumPy from a checkout containing audit_fold_kernel.py.
The printed blocks are checked in Tier1C/PMRAKernels.lean.
"""
import argparse
from collections import Counter
from itertools import combinations_with_replacement, product
from math import factorial, prod
from pathlib import Path

import numpy as np
import sympy as sp

from audit_fold_kernel import orbit_columns, restriction_matrix
from scan_projected import pivots_mod


PROJECT = Path(__file__).resolve().parents[1]


def vector(entries):
    return '![' + ', '.join(map(str, entries)) + ']'


def matrix(rows):
    return '![\n  ' + ',\n  '.join(vector(row) for row in rows) + ']'


def generate(length, rank):
    q = length // 2
    columns, lookup = orbit_columns(length)
    polynomial = restriction_matrix(length, columns, lookup)
    outputs = list(combinations_with_replacement(range(1, q + 1), 4))
    ordered = []
    for i, row in enumerate(outputs):
        counts = Counter(lookup[tuple(sorted(lift))]
                         for lift in product(*[(j, length - j) for j in row]))
        multiplicity = factorial(4) // prod(factorial(n) for n in Counter(row).values())
        entries = [counts[k] for k in range(len(columns))]
        assert [multiplicity * v for v in entries] == list(polynomial.row(i))
        ordered.append(entries)
    rows, cols = pivots_mod(np.array(ordered, dtype=np.int64))
    assert len(rows) == rank == len(cols)
    selected = sp.Matrix(ordered).extract(rows, cols)
    inverse = selected.inv_mod(101)
    assert (selected * inverse - sp.eye(rank)).applyfunc(lambda x: x % 101).is_zero_matrix

    yield f'-- L = {length}. Coordinates in the row selector are zero-based folded output indices.'
    yield f'private def rankRows{length} : Fin {rank} → Fin 4 → Fin {q} := ' + matrix(
        [[x - 1 for x in outputs[i]] for i in rows])
    yield ''
    yield f'private def rankCols{length} : Fin {rank} → Fin {len(columns)} := ' + vector(cols)
    yield ''
    yield f'private def rankMatrix{length} : Matrix (Fin {rank}) (Fin {rank}) ℤ := ' + matrix(selected.tolist())
    yield ''
    yield f'private def rankInverse{length} : Matrix (Fin {rank}) (Fin {rank}) (ZMod 101) := ' + matrix(inverse.tolist())
    yield ''
    yield 'set_option maxRecDepth 32768 in'
    yield 'set_option maxHeartbeats 8000000 in'
    yield f'private theorem rankInverse{length}_verified :'
    yield f'    rankMatrix{length}.map (Int.cast : ℤ → ZMod 101) * rankInverse{length} = 1 := by'
    yield '  apply Matrix.ext'
    yield '  decide +kernel'
    yield ''
    yield f'private theorem rank{length}_of_counts (D : OrbitChart {q} {len(columns)})'
    yield f'    (h : ∀ i j, orderedOrbitCount D.index (rankRows{length} i) (rankCols{length} j) = rankMatrix{length} i j) :'
    yield f'    {rank} ≤ Module.finrank ℝ (LinearMap.range (invariantPush {q} 4)) :='
    yield f'  orbit_minor_rank D _ _ _ _ h rankInverse{length}_verified'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    certificates = '\n\n'.join('\n'.join(generate(n, r)) for n, r in [(5, 5), (7, 15), (9, 33)])
    if args.check:
        path = PROJECT / 'Tier1C' / 'PMRAKernels.lean'
        if certificates not in path.read_text():
            raise SystemExit(f'Generated rank certificates differ from {path}')
        print('All three ordered-output minors and their inverses modulo 101 agree.')
    else:
        print(certificates)


if __name__ == '__main__':
    main()
