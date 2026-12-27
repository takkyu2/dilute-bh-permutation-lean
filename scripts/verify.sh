#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -s) == Linux && $# == 0 ]] || { echo 'Run this script on Linux with no arguments' >&2; exit 2; }
export PATH="/opt/palomar/bin:$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export BLIS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_OPTIONAL_LOCKS=0
unset LEAN_PATH LEAN_SRC_PATH LAKE_CHECK_EXPORT LEAN_SYSROOT
export JOBS=${VERIFY_JOBS:-4}
[[ "$JOBS" =~ ^[1-4]$ ]] || { echo 'Use 1 through 4 verification jobs' >&2; exit 2; }
mkdir -p docs/verification
# A single build pass, then disjoint audit tasks and one kernel comparison.
{
  date -u '+%FT%TZ'
  /usr/bin/time -v python3 -B -u scripts/check.py || exit $?
  date -u '+%FT%TZ'
} 2>&1 | tee docs/verification/verify.log
exec scripts/compare.sh
