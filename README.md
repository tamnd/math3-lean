# math3-lean

math3-lean is the Lean 4 and Mathlib source of Math 3.0, a handbook of all of mathematics for self-learners who study with others and share what they learn. Each formal statement of the handbook (a definition, theorem, proposition, lemma or corollary) has a Lean declaration here, or a written reason in the handbook why it has none. The handbook is in [tamnd/math3-handbook](https://github.com/tamnd/math3-handbook).

## Versions

| Part | Version |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0` (file `lean-toolchain`) |
| Mathlib | tag `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (files `lakefile.toml` and `lake-manifest.json`) |

The pin moves once a month to the newest stable Lean release and the Mathlib tag of the same name. Do not run `lake update` outside such a bump: it moves all dependencies at once.

## Layout

The package is `Math3`. It has one library for Core, one library for each volume of the first year, and one library for each school volume that has Lean.

| Library | Modules | Namespace | What it holds |
| --- | --- | --- | --- |
| `Math3Core` | `Math3.Core`, `Math3/Core/` | `Math3` | What two or more volumes need. It imports only Lean and Mathlib. |
| `F1` | `Math3.F1`, `Math3/F1/` | `Math3.F1` | F1 Proofs |
| `A1` | `Math3.A1`, `Math3/A1/` | `Math3.A1` | A1 Linear Algebra |
| `A2` | `Math3.A2`, `Math3/A2/` | `Math3.A2` | A2 Advanced Linear Algebra |
| `N1` | `Math3.N1`, `Math3/N1/` | `Math3.N1` | N1 Calculus |
| `N2` | `Math3.N2`, `Math3/N2/` | `Math3.N2` | N2 Multivariable Calculus |
| `D1` | `Math3.D1`, `Math3/D1/` | `Math3.D1` | D1 Discrete Mathematics |
| `D11` | `Math3.D11`, `Math3/D11/` | `Math3.D11` | D11 Olympiad Combinatorics |
| `P1` | `Math3.P1`, `Math3/P1/` | `Math3.P1` | P1 Probability |
| `F2` | `Math3.F2`, `Math3/F2/` | `Math3.F2` | F2 Logic |
| `F3` | `Math3.F3`, `Math3/F3/` | `Math3.F3` | F3 Set Theory |
| `F4` | `Math3.F4`, `Math3/F4/` | `Math3.F4` | F4 Formal Mathematics |
| `A3` | `Math3.A3`, `Math3/A3/` | `Math3.A3` | A3 Groups |
| `A4` | `Math3.A4`, `Math3/A4/` | `Math3.A4` | A4 Rings |
| `N3` | `Math3.N3`, `Math3/N3/` | `Math3.N3` | N3 Real Analysis |
| `N4` | `Math3.N4`, `Math3/N4/` | `Math3.N4` | N4 Ordinary Differential Equations |
| `D2` | `Math3.D2`, `Math3/D2/` | `Math3.D2` | D2 Combinatorics |
| `G1` | `Math3.G1`, `Math3/G1/` | `Math3.G1` | G1 Topology |
| `G3` | `Math3.G3`, `Math3/G3/` | `Math3.G3` | G3 Curves and Surfaces |
| `N5` | `Math3.N5`, `Math3/N5/` | `Math3.N5` | N5 Complex Analysis |
| `D3` | `Math3.D3`, `Math3/D3/` | `Math3.D3` | D3 Graph Theory |
| `T1` | `Math3.T1`, `Math3/T1/` | `Math3.T1` | T1 Elementary Number Theory |
| `C1` | `Math3.C1`, `Math3/C1/` | `Math3.C1` | C1 Numerical Analysis |
| `D12` | `Math3.D12`, `Math3/D12/` | `Math3.D12` | D12 Algorithms |
| `P2` | `Math3.P2`, `Math3/P2/` | `Math3.P2` | P2 Statistics |
| `F6` | `Math3.F6`, `Math3/F6/` | `Math3.F6` | F6 Category Theory |
| `F7` | `Math3.F7`, `Math3/F7/` | `Math3.F7` | F7 Type Theory |
| `C5` | `Math3.C5`, `Math3/C5/` | `Math3.C5` | C5 Data Analysis |
| `D4` | `Math3.D4`, `Math3/D4/` | `Math3.D4` | D4 Probabilistic Method |
| `A7` | `Math3.A7`, `Math3/A7/` | `Math3.A7` | A7 Commutative Algebra |
| `A9` | `Math3.A9`, `Math3/A9/` | `Math3.A9` | A9 Lie Algebras |
| `D5` | `Math3.D5`, `Math3/D5/` | `Math3.D5` | D5 Coding Theory |
| `N7` | `Math3.N7`, `Math3/N7/` | `Math3.N7` | N7 Functional Analysis |
| `N8` | `Math3.N8`, `Math3/N8/` | `Math3.N8` | N8 Fourier Analysis |
| `N9` | `Math3.N9`, `Math3/N9/` | `Math3.N9` | N9 Partial Differential Equations |
| `G2` | `Math3.G2`, `Math3/G2/` | `Math3.G2` | G2 Classical Geometry |
| `G6` | `Math3.G6`, `Math3/G6/` | `Math3.G6` | G6 Riemann Surfaces |
| `G7` | `Math3.G7`, `Math3/G7/` | `Math3.G7` | G7 Algebraic Varieties |
| `T2` | `Math3.T2`, `Math3/T2/` | `Math3.T2` | T2 Algebraic Number Theory |
| `P4` | `Math3.P4`, `Math3/P4/` | `Math3.P4` | P4 Stochastic Processes |
| `C6` | `Math3.C6`, `Math3/C6/` | `Math3.C6` | C6 Signal Processing |
| `C8` | `Math3.C8`, `Math3/C8/` | `Math3.C8` | C8 Classical Mechanics |
| `F5` | `Math3.F5`, `Math3/F5/` | `Math3.F5` | F5 Computability |
| `T5` | `Math3.T5`, `Math3/T5/` | `Math3.T5` | T5 Local Fields |
| `A6` | `Math3.A6`, `Math3/A6/` | `Math3.A6` | A6 Modules |
| `N13` | `Math3.N13`, `Math3/N13/` | `Math3.N13` | N13 Harmonic Analysis |
| `G13` | `Math3.G13`, `Math3/G13/` | `Math3.G13` | G13 Schemes |
| `G12` | `Math3.G12`, `Math3/G12/` | `Math3.G12` | G12 Lie Groups |
| `G4` | `Math3.G4`, `Math3/G4/` | `Math3.G4` | G4 Manifolds |
| `C4` | `Math3.C4`, `Math3/C4/` | `Math3.C4` | C4 Optimization |
| `C3` | `Math3.C3`, `Math3/C3/` | `Math3.C3` | C3 Numerical Linear Algebra |
| `A10` | `Math3.A10`, `Math3/A10/` | `Math3.A10` | A10 Homological Algebra |
| `A5` | `Math3.A5`, `Math3/A5/` | `Math3.A5` | A5 Galois Theory |
| `A8` | `Math3.A8`, `Math3/A8/` | `Math3.A8` | A8 Representations of Finite Groups |
| `G5` | `Math3.G5`, `Math3/G5/` | `Math3.G5` | G5 Algebraic Topology |
| `S1` | `Math3.S1`, `Math3/S1/` | `Math3.S1` | S1 Numbers to 100 (school shelf) |
| `S11` | `Math3.S11`, `Math3/S11/` | `Math3.S11` | S11 Expressions and Equations (school shelf) |
| `S23` | `Math3.S23`, `Math3/S23/` | `Math3.S23` | S23 Vectors and Complex Numbers (school shelf) |
| `P3` | `Math3.P3`, `Math3/P3/` | `Math3.P3` | P3 Probability Theory |
| `N23` | `Math3.N23`, `Math3/N23/` | `Math3.N23` | N23 Special Functions, Asymptotics and Approximation |
| `C7` | `Math3.C7`, `Math3/C7/` | `Math3.C7` | C7 Combinatorial Optimization |
| `F8` | `Math3.F8`, `Math3/F8/` | `Math3.F8` | F8 Model Theory |
| `Exercises` | `Math3.Exercises`, `Math3/Exercises/` | `Math3.Exercises.<code>` | The Lean form of the exercises, each with a stub that holds `sorry` |
| `Solutions` | `Math3.Solutions`, `Math3/Solutions/` | `Math3.Solutions.<code>` | One complete proof for each exercise |

A volume imports only Mathlib, `Math3.Core` and the volumes that the roadmap names as its prerequisites. `lake build A1` builds A1, its prerequisites and Core, and no other volume. Each volume has a placeholder module until its first chapter comes.

## Build

Lean builds on server3 or server4, in `~/math3/math3-lean`. Get the compiled Mathlib from the Mathlib cache first. Without the cache, Lake builds Mathlib from source, and that takes hours.

```sh
lake exe cache get
lake build
```

To build one volume, give its library: `lake build A1`. To run all checks in order, as CI does, run `scripts/ci.sh`.

## Exercises and solutions

An exercise of the book with a formal statement has a Lean form in `Exercises`, in the file of its chapter, as `Math3/Exercises/F1/Ch03Proofs.lean`. The statement is a `def` of type `Prop` that carries the label of the exercise, and next to it is a theorem whose proof is `sorry`. To do the exercise in Lean, replace that `sorry` by your proof and build the file:

```lean
@[book "exr:sum-of-two-evens"]
def SumOfTwoEvens : Prop :=
  ∀ m n : ℤ, Even m → Even n → Even (m + n)

/-- Replace `sorry` by your proof. -/
theorem sumOfTwoEvens : SumOfTwoEvens := by
  sorry
```

The solution is in `Solutions`, in the file with the same path, as a theorem with the same label that proves the statement of `Exercises`. Compare your proof with it when you are done, or when you are stuck and want a hint. `Exercises` is the only library where `sorry` is allowed. No main library imports `Exercises` or `Solutions`, so `lake build` and `lake build A1` do not build them; use `lake build Exercises` and `lake build Solutions`.

## The link to the book

A declaration that states something from the book carries the attribute `book` with the label of the book:

```lean
/-- **Theorem (rank-nullity).** Let $V$ and $W$ be vector spaces over a field $F$, ... -/
@[book "thm:rank-nullity"]
theorem finrank_eq_finrank_ker_add_finrank_range ... := ...
```

A label has the form `kind:slug`. The kind is one of `def`, `thm`, `prop`, `lem`, `cor`, `alg` and `exr`, and the slug has lower case letters, digits and hyphens. The attribute rejects any other form when the file is built.

`lake exe bookexport` writes `book.json`. It has one entry for each tied declaration: the name, the label, the kind, the library and the volume, the module, the file and the lines, the statement as Lean prints it (the short name, the binders and the type, in lines of at most 80 columns, with a first line `open ...` when it uses an open namespace such as `MeasureTheory`), the docstring, the axioms that the proof uses, and whether the proof is complete. The file has no time stamp, so the same commit always gives the same file. The handbook reads it to put a Lean mark after each formal statement. `lake exe bookexport --out FILE MODULE ...` writes the entries of other modules to another file; the golden test uses this on `Math3Test.Fixture`.

## The checks

`scripts/ci.sh` runs these checks: `checkimports` before the build, and `checkaxioms` after it. Each one also runs on files that must fail, so that a check that stops working is seen at once.

`lake exe checkimports` reads the imports of each file, before any build, and compares them with the graph of volumes in `volumes.json`. A volume may import Lean, Std, Batteries, Mathlib (narrow modules, never `Mathlib` as a whole), `Math3.Core`, its own modules, and the volumes that it requires, directly or through other volumes. So N2 requires N1 and A1, N1 requires F1, and a file of N2 may import F1 but not D1. Core imports no volume. A file of `Exercises` for a volume may import what the volume may import, the volume itself, and other exercises of the volume. A file of `Solutions` may also import the exercises and the other solutions of its volume. The program also checks that each volume of `volumes.json`, and `Exercises` and `Solutions`, has a library in `lakefile.toml` and a root file that imports each module of its folder.

The edges of `volumes.json` are those of the roadmap of the handbook. C7 also requires F4, which the handbook does not ask of its readers: `Math3.C7.Ch02Duality` takes one theorem from it, `Math3.F4.farkas`. F1 and A1 require S24 Precalculus, the last volume of the school shelf. S24 has no library yet, because the school track starts after the first year, so no file can import it, and `checkimports` only notes the edge. In the same way, S11 requires S9 and S10, and S23 requires S19 and S20, and these have no library yet.

`lake exe checkaxioms` imports the libraries and collects the axioms of each declaration of the package. It fails when a declaration uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`. A `sorry` leaves the axiom `sorryAx`, so it fails too. The one exception is a stub in `Exercises`, which may use `sorryAx` if it carries no label: the labelled exercise is the statement, never the stub.

Before the build, `scripts/ci.sh` also scans the text. It fails on an em dash or an en dash, and on `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `implemented_by` and `@[extern]` in the main libraries and in `Solutions`. `Exercises` builds without `--wfail`, and its only allowed warnings are the `sorry` warnings of the stubs. `Solutions` may have no warning of its own. It imports the statements of `Exercises`, so its build shows the `sorry` warnings of those files again, and `--wfail` would fail on them; `scripts/ci.sh` reads the log of the build in its place.

## Continuous integration

`python3 scripts/dupnames.py` reads the names of the declarations in the text, before the build. It fails when two modules declare the same name, because no module can import both. Lake builds each module alone, so the build of the chapters does not show this fault. Run it before each pull request.

`python3 scripts/tiekinds.py` reads each tie `@[book "..."]` in the text, before the build. It fails when the declaration does not have the kind of the label: a label `def:` needs a definition or a structure, and `thm:`, `prop:`, `lem:` and `cor:` need a theorem or a statement of the type `Prop`. The handbook refuses the other ties. `scripts/ci.sh` does this check again on `book.json`, with the kinds that Lean gives. Run it before each pull request.

The workflow `.github/workflows/ci.yml` runs `scripts/ci.sh` on a GitHub-hosted runner with the Mathlib cache. The repository is public, so no job runs on a self-hosted machine. Each pull request also gives the result of `scripts/ci.sh` on server3.

## License

Apache 2.0, as Mathlib. See [LICENSE](LICENSE).
