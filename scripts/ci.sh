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
# bookexport and checkaxioms load the .olean files of the package from .lake/build. With the
# artifact cache of Lake on, a build may leave them out of .lake/build, so turn the cache off.
export LAKE_ARTIFACT_CACHE=false

step() { printf '\n== %s\n' "$1"; }
timed() {
  t0=$(date +%s)
  "$@"
  printf '%s\t%s\n' "$*" "$(( $(date +%s) - t0 ))" >> build/times.tsv
}
: > build/times.tsv

step "text: no dash, and no escape hatch in the main libraries and Solutions"
if grep -rnP '[\x{2013}\x{2014}]' Math3 Math3Test scripts tests; then
  echo "an em dash or an en dash" >&2
  exit 1
fi
# A line that holds only a comment or only the label of the book, such as
# `@[book "exr:ide-sorry-hunt"]`, is not an escape hatch.
libs="Math3/Core Math3/Core.lean Math3/Solutions Math3/Solutions.lean $(ls -d Math3/[A-Z][0-9]*)"
# shellcheck disable=SC2086
if grep -rnE '\bsorry\b|\badmit\b|^\s*(private |protected )?(axiom|opaque) |native_decide|decide \+native|implemented_by|@\[extern' $libs \
    | grep -vE ':[0-9]+:\s*(--|/-|@\[book "[^"]*"\]\s*$)'; then
  echo "an escape hatch in a main library or in Solutions" >&2
  exit 1
fi

step "text: no two modules declare the same name"
# Lake builds each module alone, so only a module that imports both would show it, at the end.
python3 scripts/dupnames.py Math3
python3 scripts/dupnames.py tests/dupnames/good
if python3 scripts/dupnames.py tests/dupnames/bad > build/dupnames-bad.log; then
  echo "dupnames passed the files that break the rule" >&2
  exit 1
fi
grep -q ", 3 problem(s)" build/dupnames-bad.log || { cat build/dupnames-bad.log; exit 1; }

step "text: each tie has a declaration of the kind of its label"
# The handbook refuses a theorem under a definition, and data under a theorem. The text shows
# almost each kind. The step "book.json" does the check again with the kinds that Lean gives.
python3 scripts/tiekinds.py Math3
python3 scripts/tiekinds.py tests/tiekinds/good
if python3 scripts/tiekinds.py tests/tiekinds/bad tests/tiekinds/bad/book.json > build/tiekinds-bad.log; then
  echo "tiekinds passed the files that break the rule" >&2
  exit 1
fi
grep -q ", 7 problem(s)" build/tiekinds-bad.log || { cat build/tiekinds-bad.log; exit 1; }

step "Mathlib cache"
timed lake exe cache get

step "imports: the graph of volumes"
timed lake build checkimports
lake exe checkimports
lake exe checkimports --root tests/checkimports/good
if lake exe checkimports --root tests/checkimports/bad > build/checkimports-bad.log; then
  echo "checkimports passed the files that break the rules" >&2
  exit 1
fi
grep -q "8 problem(s)" build/checkimports-bad.log || { cat build/checkimports-bad.log; exit 1; }

step "build the main libraries"
timed lake build --wfail Math3Core
for v in F1 A1 A2 N1 N2 D1 D11 P1 F2 F3 F4 A3 A4 N3 N4 N5 D2 D3 T1 G1 G3 C1 D12 P2 F6 F7 C5 D4 A7 A9 D5 N7 N8 N9 G2 G6 G7 T2 P4 C6 C8 F5 T5 A6 N13 G13 G12 G4 C4 C3 A10 A5 A8 G5 S1 S11 S23 P3 N23 C7 F8; do
  timed lake build --wfail "$v"
done

step "exercises and solutions"
# Exercises builds without --wfail: its only allowed warnings are the sorry warnings of the stubs.
timed lake build Exercises > build/exercises.log 2>&1 || { cat build/exercises.log; exit 1; }
if grep -i "warning" build/exercises.log | grep -v "declaration uses .sorry."; then
  echo "Exercises has a warning that is not a sorry warning" >&2
  exit 1
fi
# Solutions imports the statements of Exercises, so Lake shows the sorry warnings of those files
# again, and --wfail would fail on them. Any other warning fails the step.
timed lake build Solutions > build/solutions.log 2>&1 || { cat build/solutions.log; exit 1; }
if grep -i "warning" build/solutions.log | grep -v "Math3/Exercises/.*declaration uses .sorry."; then
  echo "Solutions has a warning of its own" >&2
  exit 1
fi

step "tests: the attribute book and the golden file of bookexport"
timed lake test
timed lake build bookexport
lake exe bookexport --no-git --out build/fixture.json Math3Test.Fixture
diff -u tests/golden/fixture.json build/fixture.json

step "axioms and sorry"
timed lake build checkaxioms
timed lake exe checkaxioms
if lake exe checkaxioms Math3Test.Fixture > build/checkaxioms-bad.log; then
  echo "checkaxioms passed the fixture, which uses sorry and an axiom" >&2
  exit 1
fi
grep -q ", 3 use an axiom" build/checkaxioms-bad.log || { cat build/checkaxioms-bad.log; exit 1; }

step "book.json"
timed lake exe bookexport --out build/book.json
python3 scripts/tiekinds.py build/book.json

step "times (seconds)"
cat build/times.tsv
echo "ci.sh: all checks pass"
