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
| `P1` | `Math3.P1`, `Math3/P1/` | `Math3.P1` | P1 Probability |
| `S11` | `Math3.S11`, `Math3/S11/` | `Math3.S11` | S11 Expressions and Equations (school shelf) |
| `S23` | `Math3.S23`, `Math3/S23/` | `Math3.S23` | S23 Vectors and Complex Numbers (school shelf) |

A volume imports only Mathlib, `Math3.Core` and the volumes that the roadmap names as its prerequisites. `lake build A1` builds A1, its prerequisites and Core, and no other volume. Each volume has a placeholder module until its first chapter comes.

## Build

Lean builds on server3 or server4, in `~/math3/math3-lean`. Get the compiled Mathlib from the Mathlib cache first. Without the cache, Lake builds Mathlib from source, and that takes hours.

```sh
lake exe cache get
lake build
```

To build one volume, give its library: `lake build A1`. To run all checks in order, as CI does, run `scripts/ci.sh`.

## The link to the book

A declaration that states something from the book carries the attribute `book` with the label of the book:

```lean
/-- **Theorem (rank-nullity).** Let $V$ and $W$ be vector spaces over a field $F$, ... -/
@[book "thm:rank-nullity"]
theorem finrank_eq_finrank_ker_add_finrank_range ... := ...
```

A label has the form `kind:slug`. The kind is one of `def`, `thm`, `prop`, `lem`, `cor`, `alg` and `exr`, and the slug has lower case letters, digits and hyphens. The attribute rejects any other form when the file is built.

`lake exe bookexport` writes `book.json`. It has one entry for each tied declaration: the name, the label, the kind, the library and the volume, the module, the file and the lines, the statement as Lean prints it, the docstring, the axioms that the proof uses, and whether the proof is complete. The file has no time stamp, so the same commit always gives the same file. The handbook reads it to put a Lean mark after each formal statement. `lake exe bookexport --out FILE MODULE ...` writes the entries of other modules to another file; the golden test uses this on `Math3Test.Fixture`.

## Continuous integration

The workflow `.github/workflows/ci.yml` runs `scripts/ci.sh` on a GitHub-hosted runner with the Mathlib cache. The repository is public, so no job runs on a self-hosted machine. Each pull request also gives the result of `scripts/ci.sh` on server3.

## License

Apache 2.0, as Mathlib. See [LICENSE](LICENSE).
