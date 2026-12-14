#!/bin/sh
# Run the checks of math3-lean in order: the Mathlib cache, the build, then each check.
# Usage: scripts/ci.sh
# Lean does not run on macOS here: run this script on server3 or server4, or in CI.
set -eu
cd "$(dirname "$0")/.."
if [ "$(uname -s)" = "Darwin" ]; then
  echo "ci.sh: run this script on server3 or server4, not on a Mac" >&2
  exit 2
fi
mkdir -p build

step() { printf '\n== %s\n' "$1"; }
timed() {
  t0=$(date +%s)
  "$@"
  printf '%s\t%s\n' "$*" "$(( $(date +%s) - t0 ))" >> build/times.tsv
}
: > build/times.tsv

step "Mathlib cache"
timed lake exe cache get

step "build the main libraries"
timed lake build --wfail Math3Core
for v in F1 A1 A2 N1 N2 D1 P1 S11 S23; do
  timed lake build --wfail "$v"
done

step "tests: the attribute book and the golden file of bookexport"
timed lake test
timed lake build bookexport
lake exe bookexport --no-git --out build/fixture.json Math3Test.Fixture
diff -u tests/golden/fixture.json build/fixture.json

step "book.json"
timed lake exe bookexport --out build/book.json

step "times (seconds)"
cat build/times.tsv
echo "ci.sh: all checks pass"
