/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Lean.Util.CollectAxioms
import Lean.PrettyPrinter
import Lean.Linter.Deprecated
import Math3.Core.Book

/-!
# lake exe bookexport

Writes `book.json`: one entry for each declaration that carries `@[book]`.

```
lake exe bookexport [--out FILE] [--no-git] [MODULE ...]
```

The program imports the modules, by default the root module of each library of the package, and
walks the environment. For each tied declaration it writes the name, the label, the kind, the
library, the volume, the module, the file, the first and last line, the statement as Lean prints
it, the docstring, the axioms, whether the proof is complete (no `sorryAx`), and the status.

The statement is the signature with the last part of the name only (the entry gives the full
name), the binders and the type, broken into lines of at most 80 columns at the binders and the
operators. A type that is a chain of `∧` has each part on its own line, in parentheses when it
needs them. Lean prints the statement inside the namespace of the declaration and with the
namespaces of `openNamespaces` open, so a name such as `MeasureTheory.Integrable` prints as
`Integrable`. When the statement needs one of these namespaces, its first line is `open` with
them.
The output has no time stamp, so the same commit gives the same file. With `--no-git` the fields
`commit` and `dirty` are empty, which the golden test uses.
-/

open Lean Meta Math3

/-- The namespaces that a statement is printed with, as if they were open. A short name prints
only when it names the same declaration, so two of them with the same short name keep their
namespace. -/
def openNamespaces : List Name :=
  [`MeasureTheory, `ProbabilityTheory, `Filter, `Topology, `Finset, `Polynomial, `Matrix,
    `PowerSeries, `Function]

/-- The width of a printed statement, in columns. -/
def statementWidth : Nat := 80

open PrettyPrinter Delaborator SubExpr in
/-- The conjuncts of the expression `a ∧ b ∧ ...`, along the right, each at its own place. -/
partial def delabConjuncts : DelabM (Array Term) := do
  let ty : DelabM Term := withOptions (pp.piBinderTypes.set · true) delab
  if (← getExpr).isAppOfArity ``And 2 then
    let a ← withAppFn (withAppArg ty)
    return #[a] ++ (← withAppArg delabConjuncts)
  else
    return #[← ty]

/-- The name that stands for the type in a signature whose type is printed apart. -/
def typeHole : Name := `statementTypeHole

open PrettyPrinter Delaborator SubExpr in
/-- The signature of the constant of the expression with its name inside its namespace (the last
part of the name, the binders and the type), then the same signature with `typeHole` for the type,
then the conjuncts of the type: all three as the arguments of one node. -/
def delabShortSig : Delab := do
  let e ← getExpr
  let .const n _ := e | failure
  let id := mkIdent (n.updatePrefix .anonymous)
  descend (← inferType e) 1 <|
    delabForallParamsWithSignature fun groups type => do
      -- not a term, as in `PrettyPrinter.ppSignature`: the formatter goes by the kind of the node
      let sig ← `(Lean.PrettyPrinter.Delaborator.declSigWithId| $id:ident $groups* : $type)
      let hole := mkIdent typeHole
      let head ← `(Lean.PrettyPrinter.Delaborator.declSigWithId| $id:ident $groups* : $hole)
      let parts ← delabConjuncts
      return ⟨mkNullNode (#[sig.raw, head.raw] ++ parts.map (·.raw))⟩

/-- Puts two spaces before each line of `s`. -/
def indent2 (s : String) : String :=
  "\n".intercalate ((s.splitOn "\n").map ("  " ++ ·))

/-- The signature of `n`, printed inside the namespace of `n` and with the namespaces `opens` open,
so that its name is the last part only. When the type is a conjunction that does not fit on one
line, each conjunct starts a line, with the same indent, and not one indent deeper than the last. -/
def ppStatementWith (n : Name) (opens : List Name) : MetaM String := do
  let info ← getConstInfo n
  let e := Expr.const n (info.levelParams.map mkLevelParam)
  withTheReader Core.Context (fun c => { c with
      currNamespace := n.getPrefix,
      openDecls := opens.map (OpenDecl.simple · []) }) do
    let (stx, _) ← PrettyPrinter.delabCore e (delab := delabShortSig)
    let pp (s : Syntax) (w : Nat) : MetaM String := do
      return ((← PrettyPrinter.ppTerm ⟨s⟩).pretty w).trimAscii.toString
    let args := stx.raw.getArgs
    let whole ← pp args[0]! statementWidth
    let parts := args.extract 2 args.size
    if parts.size < 2 then
      return whole
    -- each conjunct gets the parentheses that it needs as an argument of `∧`: on the left, a
    -- binder such as `∀ x, p x` takes them, and on the right it does not
    let parts ← parts.mapIdxM fun i p => do
      let t : Term := ⟨p⟩
      if i + 1 < parts.size then
        return (← PrettyPrinter.parenthesizeTerm (← `($t ∧ True))).getArg 0
      else
        return (← PrettyPrinter.parenthesizeTerm (← `(True ∧ $t))).getArg 2
    let conj ← parts.mapM (pp · (statementWidth - 2))
    if (" ∧ ".intercalate conj.toList).length + 2 ≤ statementWidth then
      return whole
    let head ← pp args[1]! statementWidth
    let hole := typeHole.toString
    unless head.endsWith hole do
      return whole
    let head := String.ofList (head.toList.take (head.length - hole.length))
    let head := head.trimAsciiEnd.toString
    let body := conj.toList.zipIdx.map fun (c, i) =>
      indent2 c ++ (if i + 1 < conj.size then " ∧" else "")
    return head ++ "\n" ++ "\n".intercalate body

/-- The statement of `n` for `book.json`: the signature with the short name, with a first line
`open ...` for the namespaces of `openNamespaces` that make it shorter. -/
def ppStatement (n : Name) : MetaM String := do
  let info ← getConstInfo n
  let used := info.type.getUsedConstants
  let cands := openNamespaces.filter fun ns => used.any (ns.isPrefixOf ·)
  let s ← ppStatementWith n cands
  let mut need : List Name := []
  for ns in cands do
    if (← ppStatementWith n (cands.filter (· != ns))) != s then
      need := need ++ [ns]
  if need.isEmpty then
    return ← ppStatementWith n []
  let s ← ppStatementWith n need
  return s!"open {" ".intercalate (need.map (·.toString))}\n{s}"

/-- The root modules that `bookexport` imports when the command line names none. -/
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

/-- The path of the source file of a module of the package, as `Math3/A1/Ch05Rank.lean`. -/
def modulePath (m : Name) : String :=
  "/".intercalate (m.components.map (·.toString)) ++ ".lean"

/-- Joins the lines of each paragraph of a docstring into one line. Paragraphs stay apart, with
one empty line between them. -/
def joinParagraphs (s : String) : String :=
  let paras := (s.trimAscii.toString.splitOn "\n\n").map fun p =>
    " ".intercalate ((p.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty))
  "\n\n".intercalate (paras.filter (!·.isEmpty))

/-- The kind of a tied declaration. -/
def kindOf (lib : String) (info : ConstantInfo) : MetaM String := do
  match info with
  | .thmInfo _ => return if lib == "Solutions" then "solution" else "theorem"
  | .defnInfo _ =>
    if ← forallTelescope info.type fun _ b => return b.isProp then
      return if lib == "Exercises" then "exercise" else "statement"
    return if ← isInstance info.name then "instance" else "definition"
  | .inductInfo _ =>
    return if isStructure (← getEnv) info.name then "structure" else "inductive"
  | .axiomInfo _ => return "axiom"
  | .opaqueInfo _ => return "opaque"
  | _ => return "other"

/-- The status from the kind and the axioms. -/
def statusOf (kind : String) (axioms : Array Name) : String :=
  if axioms.contains ``sorryAx then "sorry"
  else if axioms.any (!Book.standardAxioms.contains ·) then "axiom"
  else match kind with
    | "theorem" | "solution" => "proved"
    | "statement" | "exercise" => "stated"
    | _ => "defined"

/-- One entry of `book.json`, with the file and the first line as the sort key. -/
def entry (tagged : NameSet) (n : Name) (label : String) :
    MetaM ((String × Nat) × Json) := do
  let env ← getEnv
  let info ← getConstInfo n
  let modName := (Book.moduleOf? env n).getD .anonymous
  let (lib, vol) := (Book.placeOf modName).getD ("", "")
  let kind ← kindOf lib info
  let axioms := (← collectAxioms n).qsort Name.lt
  let (first, last) := match ← findDeclarationRanges? n with
    | some r => (r.range.pos.line, r.range.endPos.line)
    | none => (0, 0)
  let sig ← ppStatement n
  let doc ← findDocString? env n
  let proves : Json := match info with
    | .thmInfo t => match t.type.getAppFn with
      | .const c _ => if tagged.contains c then toJson c.toString else Json.null
      | _ => Json.null
    | _ => Json.null
  let hasSorry := axioms.contains ``sorryAx
  let file := modulePath modName
  return ((file, first), Json.mkObj [
    ("name", n.toString),
    ("label", label),
    ("kind", kind),
    ("library", lib),
    ("volume", if vol.isEmpty then Json.null else toJson vol),
    ("module", modName.toString),
    ("file", file),
    ("lines", toJson [first, last]),
    ("statement", sig),
    ("docstring", match doc with | some d => toJson (joinParagraphs d) | none => Json.null),
    ("axioms", toJson (axioms.map (·.toString))),
    ("sorry", hasSorry),
    ("complete", !hasSorry),
    ("status", statusOf kind axioms),
    ("proves", proves),
    ("deprecated", Linter.isDeprecated env n)])

/-- The output of a command, trimmed, or the empty string when the command fails. -/
def run (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  return if out.exitCode == 0 then out.stdout.trimAscii.toString else ""

/-- The tag and the commit of Mathlib in `lake-manifest.json`. -/
def mathlibPin : IO Json := do
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile "lake-manifest.json"))
  let pkgs ← IO.ofExcept (manifest.getObjValAs? (Array Json) "packages")
  for p in pkgs do
    if let .ok "mathlib" := p.getObjValAs? String "name" then
      return Json.mkObj [
        ("rev", (p.getObjValD "inputRev")),
        ("commit", (p.getObjValD "rev"))]
  return Json.null

/-- The options of the command line. -/
structure ExportOptions where
  out : String := "book.json"
  git : Bool := true
  roots : List Name := []

/-- Reads the command line. -/
def parseArgs : List String → ExportOptions → Except String ExportOptions
  | [], o => .ok o
  | "--out" :: f :: rest, o => parseArgs rest { o with out := f }
  | "--no-git" :: rest, o => parseArgs rest { o with git := false }
  | a :: rest, o =>
    if a.startsWith "-" then .error s!"unknown option {a}"
    else parseArgs rest { o with roots := o.roots ++ [a.toName] }

unsafe def main (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args {} with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"bookexport: {e}\nusage: lake exe bookexport [--out FILE] [--no-git] [MODULE ...]"
      return 2
  let roots := if opts.roots.isEmpty then defaultRoots else opts.roots
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules (roots.toArray.map ({ module := · })) {} (loadExts := true)
  let tagged := env.constants.fold (init := #[]) fun acc n _ =>
    match bookAttr.getParam? env n with
    | some l => acc.push (n, l)
    | none => acc
  let names := tagged.foldl (fun s (n, _) => s.insert n) NameSet.empty
  let ctx : Core.Context := { fileName := "<bookexport>", fileMap := default, maxHeartbeats := 0 }
  let (decls, _) ← (MetaM.run' (tagged.mapM fun (n, l) => entry names n l)).toIO ctx
    { env }
  let decls := decls.qsort fun a b =>
    a.1.1 < b.1.1 || (a.1.1 == b.1.1 && (a.1.2 < b.1.2 ||
      (a.1.2 == b.1.2 && (a.2.getObjValD "name").compress < (b.2.getObjValD "name").compress)))
  let (commit, dirty) ← if opts.git then do
      pure (← run "git" #["rev-parse", "HEAD"], !(← run "git" #["status", "--porcelain"]).isEmpty)
    else pure ("", false)
  let out := Json.mkObj [
    ("schema", (1 : Nat)),
    ("repository", "tamnd/math3-lean"),
    ("commit", commit),
    ("dirty", dirty),
    ("toolchain", Lean.versionString),
    ("mathlib", ← mathlibPin),
    ("decls", toJson (decls.map (·.2)))]
  if let some dir := (System.FilePath.mk opts.out).parent then
    unless dir.toString.isEmpty do IO.FS.createDirAll dir
  IO.FS.writeFile opts.out (out.pretty ++ "\n")
  IO.println s!"bookexport: {decls.size} tied declaration(s) written to {opts.out}"
  return 0
