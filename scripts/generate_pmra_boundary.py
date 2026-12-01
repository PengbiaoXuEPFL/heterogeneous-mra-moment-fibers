"""Print the Lean proof block for the eight odd four-moment boundary lengths.

Run from the repository root with Python, NumPy and SymPy. Use --check to
recompute and compare the certificates to Tier1C/PMRAOrder3And4.lean.
"""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import factorial, prod
from pathlib import Path

import sympy as sp

from scan_projected import pivots_mod, quartic_dc_equations, signed_sums


PROJECT = Path(__file__).resolve().parents[1]


def multiplicity(indices):
    counts = Counter(indices)
    return factorial(len(indices)) // prod(factorial(count) for count in counts.values())


def boundary_minor(q):
    length = 2 * q + 1

    def resonant(indices):
        return 0 in signed_sums([index + 1 for index in indices], length)

    missing = [term for term in combinations_with_replacement(range(q), 4) if not resonant(term)]
    triples = [term for term in combinations_with_replacement(range(q), 3) if resonant(term)]
    coefficients = quartic_dc_equations(length)
    rows, columns = pivots_mod(coefficients)
    assert list(columns) == list(range(1 + q + len(triples)))
    selected = [missing[row] for row in rows]

    # Going from ordered tensor entries to a polynomial multiplies each
    # row by its multinomial multiplicity. In the A, B, C coordinates the
    # fixed column scales are 1, 6, and -4 times the triple multiplicity.
    scales = [1] + [6] * q + [-4 * multiplicity(triple) for triple in triples]
    for row, term in zip(rows, selected):
        pairs = Counter(i for i, j in combinations(term, 2) if i == j)
        copies = Counter(combinations(term, 3))
        polarized = [1] + [pairs[i] for i in range(q)] + [-copies[t] for t in triples]
        assert all(multiplicity(term) * polarized[j] == scales[j] * coefficients[row, j]
                   for j in columns)

    minor = sp.Matrix(coefficients[rows, :])
    assert minor.to_DM().det() == (-1 if q == 5 else 1) * 2 ** (q + 3)
    inverse = minor.inv()
    assert inverse * minor == sp.eye(minor.rows)
    assert all(int(value.q) & (int(value.q) - 1) == 0 for value in inverse)
    return selected, triples, scales, inverse


def lean_triple(indices):
    return 'R.C ' + ' '.join(map(str, indices))


def lean_combo(coefficients):
    denominator = sp.ilcm(*[value.q for value in coefficients])
    expression = ''
    for row, value in enumerate(coefficients):
        if not value:
            continue
        multiplier = abs(int(value * denominator))
        term = f'h{row}' if multiplier == 1 else f'{multiplier} * h{row}'
        if expression:
            expression += ' - ' if value < 0 else ' + '
        elif value < 0:
            expression = '-'
        expression += term
    return expression if denominator == 1 else f'({expression}) / {denominator}'


def certificate(q):
    selected, triples, scales, inverse = boundary_minor(q)
    yield f'-- Odd length {2*q+1}. The {inverse.rows} equations use the pivot rows of the audited minor.'
    yield f'private theorem boundary_{q} (R : QuarticReduction {q}) : R.Vanishes := by'
    for row, term in enumerate(selected):
        pairs = [f'R.B {i}' if i == j else '0' for i, j in combinations(term, 2)]
        subtriples = [lean_triple(t) if t in triples else '0' for t in combinations(term, 3)]
        expression = ' + '.join(['R.A', *pairs]) + ' - ' + ' - '.join(subtriples)
        coordinates = ' '.join(map(str, term))
        yield f'  have h{row} : {multiplicity(term)} * ({expression}) = 0 :='
        yield f'    mul_eq_zero_of_right _ (boundaryRow R {coordinates} (by decide))'

    variables = ['R.A'] + [f'R.B {i}' for i in range(q)] + [lean_triple(t) for t in triples]
    for index, variable in enumerate(variables):
        yield f'  have x{index} : {variable} = 0 := by'
        if scales[index] != 1:
            yield (f'    apply fun h : ({scales[index]} : ℂ) * ({variable}) = 0 => '
                   '(mul_eq_zero.mp h).resolve_left (by norm_num)')
        yield '    linear_combination ' + lean_combo(inverse.row(index))
    yield '  refine ⟨x0, fun i => ?_, boundary_symmetry R ?_⟩'
    yield '  · fin_cases i <;> assumption'
    data = ', '.join('(' + ', '.join(map(str, t)) + ')' for t in triples)
    yield f'  · let ts : List (Fin {q} × Fin {q} × Fin {q}) := [{data}]'
    yield f'    have cover : ∀ a b c : Fin {q}, a ≤ b → b ≤ c → triRes a b c → (a,b,c) ∈ ts := by'
    yield '      decide'
    yield '    have values : ∀ t ∈ ts, R.C t.1 t.2.1 t.2.2 = 0 := by'
    yield ('      simp only [ts, List.forall_mem_cons, List.not_mem_nil, false_implies, '
           'forall_const, and_true]')
    yield '      exact ⟨' + ', '.join(f'x{i}' for i in range(1 + q, inverse.rows)) + '⟩'
    yield '    intro a b c hab hbc'
    yield '    by_cases hr : triRes a b c'
    yield '    · exact values _ (cover a b c hab hbc hr)'
    yield '    · exact R.c_zero a b c hr'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='compare against the Lean source')
    args = parser.parse_args()
    block = '\n\n'.join('\n'.join(certificate(q)) for q in range(5, 13))
    if args.check:
        path = PROJECT / 'Tier1C' / 'PMRAOrder3And4.lean'
        if block not in path.read_text():
            raise SystemExit(f'Generated boundary certificates differ from {path}')
        print('All eight exact dyadic left inverses and emitted Lean expressions agree.')
    else:
        print(block)


if __name__ == '__main__':
    main()
