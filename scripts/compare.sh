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
export COMPARATOR_BWRAP=/opt/palomar/bin/bwrap
[[ -x "$COMPARATOR_BWRAP" && -x /opt/palomar/bin/con-ron ]]
mkdir -p .lake/audit docs/verification
tmp=$(mktemp -d "$PWD/.lake/audit/comparator.XXXXXXXX")
config="$tmp/config.json"
cleanup() {
  if [[ -f "$config" ]]; then unlink "$config"; fi
  rmdir "$tmp"
}
trap cleanup EXIT
{
  date -u '+%FT%TZ'
  python3 -B - "$config" <<'PY' || exit $?
import hashlib
import json
from pathlib import Path
import sys

checker = Path("/opt/palomar/bin/con-ron")
revision = Path("/opt/palomar/PalomarSubmission/checker-revisions.json")
data = json.loads(revision.read_text())["checkers"]["leanprover/lean4:v4.36.0"]
digest = hashlib.sha256(checker.read_bytes()).hexdigest()
if digest != data["binary_sha256"]["con-ron"] or digest != (
        "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de"):
    raise SystemExit("Unexpected con-ron executable")
raw = Path("comparator.json").read_bytes()
cfg = json.loads(raw)
if set(cfg) != {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}:
    raise SystemExit("Unexpected submitted configuration")
if cfg["permitted_axioms"] != ["propext", "Classical.choice", "Quot.sound"]:
    raise SystemExit("Unexpected axiom whitelist")
if cfg["challenge_module"] != "Challenge" or cfg["solution_module"] != "Solution":
    raise SystemExit("Unexpected module")
if cfg["theorem_names"] != json.loads(Path("formalization.yaml").read_text())["alignment"]["targets"]:
    raise SystemExit("Target inventory mismatch")
args = [str(checker), "--jobs=2", "--verified"]
cfg["external_kernels"] = {"con-ron": args}
with open(sys.argv[1], "x", encoding="utf-8") as out:
    json.dump(cfg, out, indent=2)
print("Submitted comparator.json SHA-256", hashlib.sha256(raw).hexdigest())
print("Checker", data["release_tag"], "SHA-256", digest)
print("Lean kernel and", " ".join(args))
PY
  lean --version || exit $?
  echo "Sandbox $COMPARATOR_BWRAP"
  sha256sum --check --quiet docs/verification/sources.sha256 || exit $?
  /usr/bin/time -v lake comparator --config "$config" || exit $?
  date -u '+%FT%TZ'
} 2>&1 | tee docs/verification/comparator.log
