"""Export dihedral orbit tables and permutation witnesses for the ordered quartic fold."""
import argparse
from itertools import permutations, product
from pathlib import Path

from audit_fold_kernel import orbit_columns


PROJECT = Path(__file__).resolve().parents[1]


def arr(items):
    return "#[" + ", ".join(map(str, items)) + "]"


def packed_six(items):
    """Entry i occupies bits 6*i through 6*i+5, starting at the low end."""
    if any(x < 0 or x >= 64 for x in items):
        raise ValueError("An orbit label or witness exceeds one six-bit slot.")
    code = sum(value << (6 * i) for i, value in enumerate(items))
    assert [(code >> (6 * i)) % 64 for i in range(len(items))] == items
    return f"0x{code:x}"


def chart_data(length):
    q = length // 2
    reps, lookup = orbit_columns(length)
    n = len(reps)
    idx, witnesses = [], []
    perms = list(permutations(range(4)))
    for values in product(range(length), repeat=3):
        target = (0, *values)
        label = lookup[tuple(sorted(target))]
        idx.append(label)
        for pid, perm in enumerate(perms):
            coords = [reps[label][j] for j in perm]
            for rev in (0, 1):
                sg = 1 - 2*rev
                if tuple(sg*(x-coords[0]) % length for x in coords) == target:
                    witnesses.append(2*pid+rev)
                    break
            else:
                continue
            break
        else:
            raise ValueError((length, target))
    return f"""
private def lab{length} : ℕ := {packed_six(idx)}

def chartIndex{length} : (Fin 4 → Site {q}) → Fin {n} := chartIndexTable lab{length}

private def rep{length} (i : Fin {n}) : Fin 4 → Site {q} :=
  {arr(["![" + ",".join(map(str,r)) + "]" for r in reps])}[i.val]!

private def witness{length} : ℕ := {packed_six(witnesses)}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    permutations_lean = arr(["![" + ",".join(map(str, p)) + "]" for p in permutations(range(4))])
    permutation_table = "private def chartPerm (m : Fin 24) : Fin 4 → Fin 4 :=\n  " + permutations_lean + "[m.val]!"
    tables = [permutation_table, *(chart_data(length).strip() for length in (5, 7, 9))]
    if args.check:
        source = (PROJECT / "Tier1C" / "PMRAKernels.lean").read_text()
        if not all(table in source for table in tables):
            raise SystemExit("An orbit table differs from the Lean source.")
        print("All orbit labels, representatives and permutation witnesses agree.")
    else:
        print("\n\n".join(tables))


if __name__ == "__main__":
    main()
