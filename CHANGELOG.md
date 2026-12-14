# Changelog

All notable changes to math3-lean are in this file. The versions follow the milestones of the handbook.

## Unreleased

### Added

- The Lake package `Math3` on Lean v4.36.0 and Mathlib v4.36.0, with the library `Math3Core` and one library for each volume of the first year: F1, A1, A2, N1, N2, D1 and P1.
- The attribute `@[book "label"]` in `Math3.Core`, which ties a declaration to a label of the handbook, and `lake exe bookexport`, which writes `book.json`. A golden test checks the output on the fixture `Math3Test.Fixture`.
- `scripts/ci.sh`, which gets the Mathlib cache and builds each library, and the workflow `ci`.
