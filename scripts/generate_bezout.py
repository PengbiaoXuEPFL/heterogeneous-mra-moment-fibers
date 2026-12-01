"""Generate rational extended-Euclidean certificates for the four §11 signals."""

import argparse
from pathlib import Path

import sympy as sp


from verify_odd_parity import crt_images


OUTPUT = Path(__file__).resolve().parents[1] / "Tier1" / "BezoutCoefficients.lean"


def lean_table(name, rows):
    def vector(entries):
        return "![" + ", ".join(str(value) for value in entries) + "]"

    def on_side(first, second):
        return "![" + vector(first) + ",\n     " + vector(second) + "]"

    return (
        f"def {name} : Bool → Fin 2 → Fin 15 → ℚ\n"
        f"  | false => {on_side(*rows[:2])}\n"
        f"  | true => {on_side(*rows[2:])}\n"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the published Lean source")
    args = parser.parse_args()
    z = sp.symbols("z")
    period = sp.Poly(z**15 - 1, z, domain=sp.QQ)
    signals, bezout_a, bezout_b = [], [], []
    for mirrored in (False, True):
        numerators, _ = crt_images(15, mirrored)
        for row in numerators:
            coefficients = [sp.Rational(int(value), 5) for value in row]
            signal = sp.Poly.from_list(coefficients[::-1], z, domain=sp.QQ)
            a, b, gcd = sp.gcdex(signal, period)
            assert gcd.is_one and (a * signal + b * period).is_one
            signals.append(coefficients)
            bezout_a.append([a.nth(i) for i in range(15)])
            bezout_b.append([b.nth(i) for i in range(15)])
    header = """import Tier1.L15Signals

/-! Rational coefficients in ascending order of the exponent.
Regenerate these exact extended-Euclidean certificates with
`scripts/generate_bezout.py`. -/

namespace Tier1

"""
    tables = [lean_table(name, values) for name, values in
              [("crtTable", signals), ("bezoutACoeff", bezout_a), ("bezoutBCoeff", bezout_b)]]
    source = header + "\n".join(tables) + "\nend Tier1\n"
    if args.check:
        if OUTPUT.read_text(encoding="utf-8") != source:
            raise SystemExit(f"Certificate mismatch in {OUTPUT.name}")
        print(f"Verified {OUTPUT.name}")
    else:
        OUTPUT.write_text(source, encoding="utf-8")


if __name__ == "__main__":
    main()
