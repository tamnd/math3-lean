/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Lean.Elab.ParseImportsFast
import Lean.Data.Json
import Math3.Core.Book

/-!
# lake exe checkimports

Checks the imports of each file of the package against the graph of volumes in `volumes.json`.

```
lake exe checkimports [--root DIR]
```

The program reads the source text, not the compiled files, so it runs in a second and before any
build. The rules:

* a file of `Math3.Core` imports only Lean, Std, Batteries, Mathlib and other files of
  `Math3.Core`;
* a file of volume `V` imports Lean, Std, Batteries, Mathlib, `Math3.Core`, modules of `V`, and
  modules of each volume in the transitive closure of the prerequisites of `V`;
* a file of `Math3.Exercises.V` imports what `V` may import, `V` itself, and exercises of `V`;
* a file of `Math3.Solutions.V` imports what `Math3.Exercises.V` may import, and solutions of `V`;
* no file imports `Mathlib` as a whole, and no main library imports `Exercises` or `Solutions`.

It also checks `volumes.json` itself: each volume, and also `Exercises` and `Solutions`, has a
library block in `lakefile.toml`, a folder and a root file, each module of the folder is imported
by the root file, and the graph has no cycle. A code in `requires` that is not a volume of the file is a volume with no library yet,
as S24 Precalculus: no file can import it, so the program only notes it.

`--root DIR` checks the tree `DIR/Math3` in place of `Math3`; the tests use it on files that must
fail. `volumes.json` and `lakefile.toml` are read from the current folder in both cases.
-/

open Lean System Math3

/-- One volume of `volumes.json`. -/
structure Volume where
  code : String
  title : String
  level : String
  year : Option Nat := none
  requires : Array String
  deriving FromJson

/-- The file `volumes.json`. -/
structure Volumes where
  volumes : Array Volume
  deriving FromJson

/-- The transitive closure of the prerequisites of `v`, without `v`, or the cycle through `v`. -/
partial def closure (vols : Array Volume) (v : String) : Except String (List String) :=
  go [v] v
where
  go (path : List String) (w : String) : Except String (List String) := do
    let direct := (vols.find? (·.code == w)).map (·.requires.toList) |>.getD []
    let mut acc := []
    for u in direct do
      if path.contains u then throw s!"cycle {" -> ".intercalate (path.reverse ++ [u])}"
      acc := acc ++ u :: (← go (path ++ [u]) u)
    return acc.eraseDups

/-- The first part of the module names that every library may import. -/
def outside : List Name := [`Init, `Lean, `Std, `Batteries, `Mathlib]

/-- `none` when the file of module `src` may import `imp`, or the reason why not. -/
def check (vols : Array Volume) (src imp : Name) : Option String :=
  if imp == `Mathlib then some "import the narrow Mathlib modules, not `Mathlib`" else
  match Book.placeOf src, Book.placeOf imp with
  | none, _ => none
  | some ("Math3Test", _), _ => none
  | _, none =>
    if outside.contains imp.getRoot then none
    else some s!"{imp.getRoot} is not Lean, Std, Batteries or Mathlib"
  | some ("Math3Core", _), some ("Math3Core", _) => none
  | some ("Math3Core", _), some _ => some "Math3.Core imports only Lean, Std, Batteries and Mathlib"
  | _, some ("Math3Core", _) => none
  | _, some ("Math3Test", _) => some "no library imports the tests"
  | some (lib, v), some (lib', w) =>
    let mainLib := lib != "Exercises" && lib != "Solutions"
    let mainImp := lib' != "Exercises" && lib' != "Solutions"
    if mainLib && !mainImp then
      some "a main library does not import Exercises or Solutions"
    else if mainImp then
      -- a module of volume `w`: allowed for `v` itself and for the closure of `v`
      if v == w || ((closure vols v).toOption.getD []).contains w then none
      else if v.isEmpty then
        some s!"the root of {lib} imports only the modules of {lib}"
      else some s!"{v} does not require {w} in volumes.json"
    else if lib' == lib && (v == w || v.isEmpty) then none
    else if lib == "Solutions" && lib' == "Exercises" && v == w then none
    else some s!"{lib} of {v} does not import {lib'} of {w}"

/-- The module name of a path such as `Math3/A1/Ch05Rank.lean`, relative to its root. -/
def moduleOf (p : FilePath) : Name :=
  (p.withExtension "").components.foldl Name.str .anonymous

/-- The Lean files under `dir`, sorted, with paths relative to `root`. -/
def leanFiles (root : FilePath) (dir : FilePath) : IO (Array FilePath) := do
  if !(← (root / dir).isDir) then return #[]
  let files ← (root / dir).walkDir
  let files := files.filter (·.extension == some "lean")
  let rel := files.filterMap fun p =>
    (p.toString.dropPrefix? (root.toString ++ "/")).map (FilePath.mk ·.toString)
  return rel.qsort (·.toString < ·.toString)

/-- The direct imports of a Lean file. -/
def importsOf (path : FilePath) : IO (Array Name) := do
  let header ← parseImports' (← IO.FS.readFile path) path.toString
  return header.imports.map (·.module)

def main (args : List String) : IO UInt32 := do
  let root : FilePath ← match args with
    | [] => pure "."
    | ["--root", d] => pure d
    | _ => do
      IO.eprintln "usage: lake exe checkimports [--root DIR]"
      return 2
  let vols := (← IO.ofExcept <|
    Json.parse (← IO.FS.readFile "volumes.json") >>= fromJson? (α := Volumes)).volumes
  let lakefile ← IO.FS.readFile "lakefile.toml"
  let mut bad := 0
  -- the graph of volumes
  for vol in vols do
    if let .error e := closure vols vol.code then
      IO.println s!"volumes.json: {e}"
      bad := bad + 1
    for r in vol.requires do
      unless vols.any (·.code == r) do
        IO.println s!"note: {vol.code} requires {r}, a volume with no library yet"
  -- the files of each volume
  if root == "." then
    for lib in vols.map (·.code) ++ #["Exercises", "Solutions"] do
      unless (lakefile.splitOn s!"name = \"{lib}\"").length == 2 do
        IO.println s!"lakefile.toml: no lean_lib block for {lib}"
        bad := bad + 1
      let rootFile : FilePath := "Math3" / s!"{lib}.lean"
      unless ← rootFile.pathExists do
        IO.println s!"{rootFile}: the root file of {lib} is missing"
        bad := bad + 1
        continue
      let rootImports ← importsOf rootFile
      let modules ← leanFiles "." ("Math3" / lib)
      if modules.isEmpty then
        IO.println s!"Math3/{lib}: the folder of {lib} has no module"
        bad := bad + 1
      for m in modules do
        unless rootImports.contains (moduleOf m) do
          IO.println s!"{rootFile}: does not import {moduleOf m}"
          bad := bad + 1
  -- the imports of each file
  let mut files := 0
  for p in ← leanFiles root "Math3" do
    files := files + 1
    for imp in ← importsOf (root / p) do
      if let some why := check vols (moduleOf p) imp then
        IO.println s!"{p}: import {imp}: {why}"
        bad := bad + 1
  IO.println s!"checkimports: {files} file(s) checked, {bad} problem(s)"
  return if bad == 0 then 0 else 1
