"""Exact square and hexagon moment certificates. Run with Python and SymPy."""

import argparse
import itertools
import math

import sympy as sp


x, y = sp.symbols("x y", real=True)


def polygon_rows(k, x_coord, y_coord):
    """One point from each antipodal pair in the square or hexagon."""
    if k == 2:
        return [(x_coord, y_coord), (-y_coord, x_coord)]
    if k == 3:
        return [(x_coord, y_coord), (-y_coord, x_coord - y_coord),
                (y_coord - x_coord, -x_coord)]
    raise ValueError("k must be 2 or 3")


def phase(k, t):
    t = sp.sympify(t)
    if k == 2:
        return (1 - t**2) / (1 + t**2), 2*t / (1 + t**2)
    denominator = 1 - t + t**2
    return (1 - t**2) / denominator, (2*t - t**2) / denominator


def signal(length, u, v, background=2):
    """2*1+4*e0+u*(e1-e[-1])+v*(e2-e[-2]), with L >= 5."""
    data = [background] * length
    data[0] += 4
    for j, value in [(1, u), (2, v)]:
        data[j] += value
        data[-j] -= value
    return data


def observable_f(data, m):
    length = len(data)
    return sum(data[i]**(m - 2) *
               (data[(i - 2) % length]*data[(i + 1) % length]
                + data[(i + 2) % length]*data[(i - 1) % length])
               for i in range(length))


def observable_j(data, degree):
    length = len(data)
    return sum(value**(degree - 2) *
               (data[(i + 1) % length]*data[(i + 2) % length]
                + data[(i - 1) % length]*data[(i - 2) % length])
               for i, value in enumerate(data))


def quotient_remainder(polynomial, conic):
    return sp.rem(polynomial.expand(), conic, x).expand()


def symbolic_certificate(lengths, k):
    """Verify all phase-dependent coefficient moments plus the full witnesses."""
    m = 2*k
    rows = polygon_rows(k, x, y)
    conic = x**2 + y**2 - 1 if k == 2 else x**2 - x*y + y**2 - 1
    imaginary_unit_scale = 1 if k == 2 else sp.sqrt(3)
    z = x + sp.I*y if k == 2 else x - y/2 + sp.I*sp.sqrt(3)*y/2
    cosine = sp.re(z**m).expand()
    sine_scaled = (sp.im(z**m) / imaginary_unit_scale).expand()
    t = sp.Symbol("t", real=True)
    t_coords = phase(k, t)
    assert sp.cancel(conic.subs(dict(zip((x, y), t_coords)))) == 0

    # Reflection adds the antipodes before the rotation average. Proving this
    # for every monomial proves every tensor coordinate symbolically at every L.
    signed_rows = rows + [(-u, -v) for u, v in rows]
    for degree in range(m):
        for j in range(degree + 1):
            moment = sum(u**(degree - j)*v**j for u, v in signed_rows)/(2*k)
            difference = moment - sp.sympify(moment).subs({x: 1, y: 0})
            assert quotient_remainder(difference, conic) == 0

    if k == 2:
        h_prediction = 4**m + sp.Rational(3, 2) + cosine/2
        f_prediction = -sine_scaled/4
    else:
        h_prediction = 4**m + sp.Rational(80, 27) - 8*cosine/27
        f_prediction = (-sp.Rational(512, 3) - sp.Rational(20, 27)
                        + 2*cosine/27 + 2*sine_scaled/9)
    # (constant, cosine, scaled sine), in the rational coordinate basis.
    short_j = {
        (2, 5): (-sp.Rational(1, 4), sp.Rational(1, 4), -sp.Rational(1, 4)),
        (2, 6): (-3, -1, -1),
        (3, 5): (sp.Rational(4612, 27), -sp.Rational(4, 27), sp.Rational(4, 9)),
        (3, 6): (sp.Rational(18352, 27), sp.Rational(8, 27), sp.Rational(8, 9)),
    }
    for length in lengths:
        centered = [signal(length, u, v, background=0) for u, v in rows]
        h = sum(sum(a**m for a in data) for data in centered)/k
        assert quotient_remainder(h - h_prediction, conic) == 0
        if length >= 7:
            f = sum(observable_f(data, m) for data in centered)/k
            assert quotient_remainder(f - f_prediction, conic) == 0
        else:
            degree = m if length == 5 else m + 1
            constant, cos_coeff, sin_coeff = short_j[k, length]
            prediction = constant + cos_coeff*cosine + sin_coeff*sine_scaled
            j = sum(observable_j(data, degree) for data in centered)/k
            assert quotient_remainder(j - prediction, conic) == 0
            if length == 6:
                # On the homogeneous degree-m term, a three-step shift exchanges
                # x,y and changes both signs, taking z to -i*bar(z) or -ω*bar(z).
                # Lower-degree terms in the odd signal are phase-independent.
                odd = signal(length, x, y, background=0)
                odd[0] = 0
                half_shift = odd[3:] + odd[:3]
                exchanged = signal(length, -y, -x, background=0)
                exchanged[0] = 0
                assert half_shift == exchanged


def orbit_data(data):
    length = len(data)
    return [tuple(data[(epsilon*i - shift) % length] for i in range(length))
            for epsilon in (1, -1) for shift in range(length)]


def integer_orbits(length, reference_rows, other_rows):
    all_entries = [coord for row in reference_rows + other_rows for coord in row]
    denominator = int(sp.ilcm(*(sp.denom(c) for c in all_entries)))

    def scaled_orbits(rows):
        result = []
        for u, v in rows:
            scaled = [int(denominator*a) for a in signal(length, u, v)]
            result.extend(orbit_data(scaled))
        return result

    return denominator, scaled_orbits(reference_rows), scaled_orbits(other_rows)


def rational_tensor_check(length, k, t_reference, t_other, highest_degree):
    """Direct independent checks of all tensor entries modulo translation."""
    reference = polygon_rows(k, *phase(k, t_reference))
    other = polygon_rows(k, *phase(k, t_other))
    den, first, second = integer_orbits(length, reference, other)
    checked = 0
    # Fix the first index to zero by translation, then permute the others.
    # Products are exact Python integers with a shared positive denominator.
    for degree in range(1, highest_degree + 1):
        for indices in itertools.combinations_with_replacement(range(length), degree - 1):
            def total(rows):
                return sum(row[0]*math.prod(row[i] for i in indices) for row in rows)
            assert total(first) == total(second)
            checked += 1

    # Coordinate-by-coordinate minimization over all independent group actions.
    block = 2*length
    distances = [[min(sum((a - b)**2 for a, b in zip(first[block*i], rotated))
                      for rotated in second[block*j:block*(j + 1)])
                  for j in range(k)] for i in range(k)]
    optimum = min(max(distances[i][perm[i]] for i in range(k))
                  for perm in itertools.permutations(range(k)))
    bottleneck_squared = sp.Rational(optimum, den**2)
    return checked, bottleneck_squared


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-length", type=int, default=5)
    parser.add_argument("--max-length", type=int, default=15)
    args = parser.parse_args()
    if not 5 <= args.min_length <= args.max_length:
        parser.error("specify 5 <= min-length <= max-length")
    lengths = range(args.min_length, args.max_length + 1)
    for k in (2, 3):
        symbolic_certificate(lengths, k)
        print(f"K={k}: all monomials below degree {2*k} verified modulo the unit conic.")
        print(f"Degree-{2*k} diagonal witness verified. Full-phase observables "
              f"verified at order {2*k} for L=5 or L>=7 and order {2*k+1} for L=6 in range.")
        for length in lengths:
            checked, distance = rational_tensor_check(length, k, 0, sp.Rational(1, 3), 2*k - 1)
            assert distance == (sp.Rational(4, 5) if k == 2 else sp.Rational(26, 49))
            print(f"  L={length:2}, anchored tensor coordinates={checked:4}, "
                  f"exact squared bottleneck={distance}")
        if 6 in lengths:
            mirror = -sp.Rational(1, 3) if k == 2 else -sp.Rational(1, 2)
            count, distance = rational_tensor_check(6, k, sp.Rational(1, 3), mirror, 2*k)
            assert distance == (sp.Rational(4, 25) if k == 2 else sp.Rational(16, 49))
            print(f"  L=6 conjugate pair: {count} coordinates through degree {2*k}, "
                  f"exact squared bottleneck={distance}")


if __name__ == "__main__":
    main()
