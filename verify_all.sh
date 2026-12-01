#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
mkdir -p verification/runs
run_dir=$(mktemp -d verification/runs/run.XXXXXXXX)
printf 'Verification logs: %s\n' "$run_dir"

# All of the mathematical Python checks use ordinary assert statements.
unset PYTHONOPTIMIZE
python_candidates=(python3 python)
if [[ -n ${PYTHON:-} ]]; then
    python_candidates=("$PYTHON")
fi
python_bin=''
for candidate in "${python_candidates[@]}"; do
    if "$candidate" -B -c 'import sys, numpy, sympy; sys.exit(not __debug__)' 2>/dev/null; then
        python_bin="$candidate"
        break
    fi
done
if [[ -z $python_bin ]]; then
    echo 'Install requirements.txt in a Python environment and activate it, or set PYTHON to its interpreter.' >&2
    exit 1
fi

if ! command -v lake >/dev/null; then
    for lake_bin in .toolchain/*/bin ../../.toolchain/*/bin; do
        if [[ -x "$lake_bin/lake" ]] && "$lake_bin/lake" --version >/dev/null 2>&1; then
            export PATH="$PWD/$lake_bin:$PATH"
            break
        fi
    done
fi
if ! command -v lake >/dev/null; then
    echo 'Install Elan and make lake available on PATH.' >&2
    exit 1
fi
lake_version=$(lake --version)
pin=$(<lean-toolchain)
if [[ "$lake_version" != *"(Lean version ${pin##*:v})"* ]]; then
    printf 'Expected %s, found %s\n' "$pin" "$lake_version" >&2
    exit 1
fi
{
    "$python_bin" -B -c 'import sys, numpy, sympy; print(f"Python {sys.version.split()[0]}, SymPy {sympy.__version__}, NumPy {numpy.__version__}")'
    printf '%s\n' "$lake_version"
} | tee "$run_dir/environment.log"

run_logged() {
    local name="$1" status
    shift
    printf '  %s\n' "$name"
    if "$@" >"$run_dir/$name.log" 2>&1; then
        return 0
    else
        status=$?
        printf 'Failed (%d). See %s/%s.log\n' "$status" "$run_dir" "$name" >&2
        tail -n 30 "$run_dir/$name.log" >&2
        return "$status"
    fi
}

echo '[1/4] Python symbolic and certificate audits'
run_logged rationalize "$python_bin" -B archive/rationalize.py
for name in verify_polygons verify_even verify_weighted verify_general_halfturn \
            verify_odd_parity verify_pmra verify_so3_lowres check_generic_jacobian \
            audit_rank_controls audit_d5_branches audit_real_fiber audit_bandlimit_boundary; do
    run_logged "$name" "$python_bin" -B "scripts/$name.py"
done
run_logged audit_fold_kernel "$python_bin" -B scripts/audit_fold_kernel.py --basis
for name in generate_witness generate_bezout generate_pmra_boundary generate_pmra_charts generate_pmra_rank; do
    run_logged "$name" "$python_bin" -B "scripts/$name.py" --check
done
for name in discrete continuous; do
    run_logged "scan_$name" "$python_bin" -B "scripts/scan_$name.py" --output "$run_dir/${name}_results.csv"
    run_logged "compare_$name" cmp "data/${name}_results.csv" "$run_dir/${name}_results.csv"
done
run_logged scan_projected "$python_bin" -B scripts/scan_projected.py
if [[ -f ../paper1/main.tex ]]; then
    run_logged check_paper_tables "$python_bin" -B scripts/check_paper_tables.py --tex ../paper1/main.tex
elif [[ -f paper/main.tex ]]; then
    run_logged check_paper_tables "$python_bin" -B scripts/check_paper_tables.py --tex paper/main.tex
fi

echo '[2/4] Forbidden Lean constructs'
run_logged lean-source-scan "$python_bin" -B scripts/check_lean.py scan
cat "$run_dir/lean-source-scan.log"

echo '[3/4] Full project build'
run_logged lake-build lake build
tail -n 1 "$run_dir/lake-build.log"

echo '[4/4] Kernel axiom reports'
reports=()
for source in verification/PrintAxioms.lean verification/PrintAxiomsTier1B.lean verification/PrintAxiomsTier1C.lean; do
    filename=${source##*/}
    name="axioms-${filename%.lean}"
    run_logged "$name" lake env lean "$source"
    reports+=("$source" "$run_dir/$name.log")
done
run_logged axiom-summary "$python_bin" -B scripts/check_lean.py axioms "${reports[@]}"
cat "$run_dir/axiom-summary.log"
printf 'All checks passed. Logs: %s\n' "$run_dir"
