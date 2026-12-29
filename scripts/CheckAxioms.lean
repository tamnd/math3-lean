/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Lean.Util.CollectAxioms
import Math3.Core.Book

/-!
# lake exe checkaxioms

Checks the axioms of the declarations of the package.

```
lake exe checkaxioms [MODULE ...]
```

The program imports the modules, by default the root module of each library of the package, and
collects the axioms of each declaration of the package. It fails when a declaration uses an axiom
beyond `propext`, `Classical.choice` and `Quot.sound`. The axiom `sorryAx` (the trace of `sorry`)
is allowed only in the library `Exercises`, and there only in a declaration without `@[book]`:
an exercise carries its statement, and the stub that holds `sorry` carries no label.
-/

open Lean Math3

/-- The root modules that `checkaxioms` imports when the command line names none. -/
def defaultRoots : List Name :=
  [`Math3.Core, `Math3.F1, `Math3.A1, `Math3.A2, `Math3.N1, `Math3.N2, `Math3.D1, `Math3.D11,
    `Math3.P1, `Math3.F2, `Math3.F3, `Math3.F4, `Math3.A3, `Math3.A4, `Math3.N3, `Math3.N4,
    `Math3.N5, `Math3.D2, `Math3.D3, `Math3.T1, `Math3.G1, `Math3.G3, `Math3.C1, `Math3.D12,
    `Math3.P2, `Math3.F6, `Math3.F7, `Math3.C5, `Math3.D4, `Math3.A7, `Math3.A9, `Math3.D5,
    `Math3.N7, `Math3.N8, `Math3.N9, `Math3.G2, `Math3.G6, `Math3.G7, `Math3.T2, `Math3.P4,
    `Math3.C6, `Math3.C8, `Math3.F5, `Math3.T5, `Math3.A6, `Math3.N13, `Math3.G13, `Math3.G12,
    `Math3.G4, `Math3.C4, `Math3.C3, `Math3.A10,
    `Math3.A5, `Math3.A8, `Math3.G5, `Math3.S1, `Math3.S11, `Math3.S23, `Math3.P3, `Math3.N23,
    `Math3.C7, `Math3.F8, `Math3.Exercises, `Math3.Solutions]

/-- The axioms that `n` may use: the standard ones, and `sorryAx` for an untied declaration of
`Exercises`. -/
def allowed (lib : String) (tied : Bool) (a : Name) : Bool :=
  Book.standardAxioms.contains a || (a == ``sorryAx && lib == "Exercises" && !tied)

unsafe def main (args : List String) : IO UInt32 := do
  if args.any (·.startsWith "-") then
    IO.eprintln "usage: lake exe checkaxioms [MODULE ...]"
    return 2
  let roots := if args.isEmpty then defaultRoots else args.map String.toName
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules (roots.toArray.map ({ module := · })) {} (loadExts := true)
  let decls := env.constants.fold (init := #[]) fun acc n _ =>
    match Book.moduleOf? env n >>= Book.placeOf with
    | some (lib, _) => acc.push (n, lib)
    | none => acc
  let decls := decls.qsort fun a b => Name.lt a.1 b.1
  let ctx : Core.Context := { fileName := "<checkaxioms>", fileMap := default, maxHeartbeats := 0 }
  let offenders : CoreM (Array (Name × String × Array Name)) :=
    decls.filterMapM fun (n, lib) => do
      let tied := (bookAttr.getParam? env n).isSome
      let axioms := (← collectAxioms n).qsort Name.lt
      let extra := axioms.filter (!allowed lib tied ·)
      return if extra.isEmpty then none else some (n, lib, extra)
  let (bad, _) ← offenders.toIO ctx { env }
  for (n, lib, extra) in bad do
    IO.println s!"{n} ({lib}) uses {extra.toList}"
  IO.println s!"checkaxioms: {decls.size} declaration(s) checked, {bad.size} use an axiom that \
    is not allowed"
  return if bad.isEmpty then 0 else 1
