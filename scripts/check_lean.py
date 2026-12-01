"""Scan first-party Lean source and summarize fresh kernel axiom reports."""

import argparse
from collections import Counter
import os
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|ofReduceBool)\b")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PRINT = re.compile(r"^\s*#print\s+axioms\s+(\S+)\s*$", re.MULTILINE)
REPORT = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$"
)


def scan_sources(root):
    ignored_dirs = {".git", ".lake", ".toolchain", ".scratch", ".venv", "venv", "__pycache__"}
    files = 0
    problems = []
    for directory, subdirs, names in os.walk(root):
        directory = Path(directory)
        subdirs[:] = sorted(d for d in subdirs if d not in ignored_dirs)
        if directory == root / "verification" and "runs" in subdirs:
            subdirs.remove("runs")
        for name in sorted(names):
            if not name.endswith(".lean"):
                continue
            path = directory / name
            files += 1
            for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
                for match in FORBIDDEN.finditer(line):
                    problems.append(f"{path.relative_to(root)}:{number}: {match.group()}")
    if problems:
        raise SystemExit("\n".join(problems))
    if not files:
        raise SystemExit("No first-party Lean source files found.")
    print(f"Scanned {files} Lean files. No forbidden tokens found.")


def check_report(source, log):
    expected = Counter(PRINT.findall(source.read_text(encoding="utf-8")))
    if not expected:
        raise SystemExit(f"No #print axioms commands in {source}.")
    reported = Counter()
    dependencies = Counter()
    for line in log.read_text(encoding="utf-8").splitlines():
        match = REPORT.fullmatch(line)
        if not match:
            if "depends on axioms:" in line or "does not depend on any axioms" in line:
                raise SystemExit(f"Unrecognized axiom report in {log}: {line}")
            continue
        name, raw_axioms = match.groups()
        axioms = [a.strip() for a in raw_axioms.split(",")] if raw_axioms else []
        unexpected = set(axioms) - ALLOWED_AXIOMS
        if unexpected:
            raise SystemExit(f"{name} depends on unexpected axioms: {', '.join(sorted(unexpected))}")
        reported[name] += 1
        dependencies.update(axioms)
    if reported != expected:
        missing = sorted((expected - reported).elements())
        extra = sorted((reported - expected).elements())
        raise SystemExit(f"{source} report mismatch. Missing {missing}. Extra {extra}.")
    return sum(reported.values()), dependencies


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("scan")
    axioms = commands.add_parser("axioms")
    axioms.add_argument("files", nargs="+", type=Path, help="pairs of Lean source and fresh output log")
    args = parser.parse_args()
    if args.command == "scan":
        scan_sources(ROOT)
        return
    if len(args.files) % 2:
        parser.error("Pass each Lean source followed by its axiom log.")
    total = 0
    dependencies = Counter()
    for source, log in zip(args.files[::2], args.files[1::2]):
        count, local_dependencies = check_report(source, log)
        print(f"{source}: {count} declarations")
        total += count
        dependencies.update(local_dependencies)
    print(f"{total} declarations checked. Axioms and dependent declaration counts:")
    for axiom, count in sorted(dependencies.items()):
        print(f"  {axiom}: {count}")


if __name__ == "__main__":
    main()
