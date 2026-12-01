"""Exact checks for the two cubic branches and the quartic selector for real D5.

Use the unnormalized Fourier coordinates of discovery_report.md. Write z1,z2
for the two positive frequencies. All coordinates at negative frequencies
are their conjugates. The zero frequency is the sum of signal entries.
"""

from itertools import combinations_with_replacement, product

import sympy as sp


def conjugate_orbits(degree):
    """Zero-sum multisets modulo simultaneous frequency negation."""
    result = set()
    for frequencies in combinations_with_replacement(range(5), degree):
        if sum(frequencies) % 5 == 0:
            negative = tuple(sorted(-j % 5 for j in frequencies))
            result.add(min(frequencies, negative))
    return result


def features(z1, z2):
    u = sp.expand_complex(z1**2 * sp.conjugate(z2))
    v = sp.expand_complex(z1 * z2**2)
    t = sp.re(sp.expand_complex(z1**3 * z2))
    return u, v, t


def main():
    # Thus the only cubic phase data are Re U and Re V. The other entries
    # are determined by the DC and the two powers.
    assert conjugate_orbits(1) == {(0,)}
    assert conjugate_orbits(2) == {(0, 0), (1, 4), (2, 3)}
    assert conjugate_orbits(3) == {
        (0, 0, 0), (0, 1, 4), (0, 2, 3), (1, 1, 3), (1, 2, 2)
    }
    # On the phase torus this integer matrix has kernel of size five.
    # A single cyclic shift generates all five elements of that kernel.
    phase_map = sp.Matrix([[2, -1], [1, 2]])
    assert phase_map.det() == 5
    assert phase_map * sp.Matrix([1, 2]) == sp.Matrix([0, 5])

    # With known modulus and real part, each of U and V has the two choices
    # y and conjugate(y). Reflection conjugates both simultaneously.
    a, b, c, d = sp.symbols("a b c d", real=True)
    z1, z2 = a + b*sp.I, c + d*sp.I
    u, v, t = features(z1, z2)
    power2 = c**2 + d**2
    assert sp.expand(sp.re(u*v) - power2*t) == 0
    assert sp.expand(sp.re(u*sp.conjugate(v)) - power2*t
                     - 2*sp.im(u)*sp.im(v)) == 0

    # Construct a real-signal Fourier pair with nonzero real AND imaginary
    # parts in both cubics. U=t_a^5 and V=t_b^5. Conjugating t_b leaves U
    # unchanged and conjugates V, producing the other cubic orbit exactly.
    t_a, t_b = (24 + 7*sp.I)/25, (12 + 5*sp.I)/13
    branches = []
    for root_b in (t_b, sp.conjugate(t_b)):
        z1 = sp.expand_complex(t_a**2 * root_b)
        z2 = sp.expand_complex(sp.conjugate(t_a) * root_b**2)
        assert abs(z1) == abs(z2) == 1
        u, v, t = features(z1, z2)
        assert u == sp.expand_complex(t_a**5)
        assert v == sp.expand_complex(root_b**5)
        assert all(part != 0 for part in (sp.re(u), sp.im(u), sp.re(v), sp.im(v)))
        branches.append(t)
    assert branches[0] != branches[1]

    # Use one such pair for each component and distinct DC labels. The
    # inverse DFT has entries >= (DC - 2|z1| - 2|z2|)/5 > 0 on both branches.
    dc = (10, 11, 12)
    assert len(set(dc)) == 3 and min(dc) > 4
    weights = [sp.Rational(n, 7) for n in (1, 2, 4)]
    base = branches[0]
    observed = set()
    for flips in product((0, 1), repeat=3):
        mixed_t = sum(w * branches[bit] for w, bit in zip(weights, flips))
        assert (mixed_t == base) == (not any(flips))
        observed.add(mixed_t)
    assert len(observed) == 8

    # In general a nonempty flipped subset changes the mixed quartic by
    # sum_i 2 w_i Im(U_i) Im(V_i)/|z2_i|^2 over that subset. Clearing the
    # nonzero powers gives a polynomial for each subset. This common witness
    # makes every one nonzero, hence their joint nonvanishing is Zariski open
    # dense. Distinct DC labels were recovered before this finite step.
    print("D5 cubic phase kernel has order 5; two relative signs modulo reflection.")
    print("Verified the quartic difference identity and separated all 8 labelled branches.")


if __name__ == "__main__":
    main()
