# Contributing to math3-lean

## Where Lean runs

Lean builds on server3 or server4, in `~/math3/math3-lean`. Run `lake exe cache get` before the first build, then `lake build` or `scripts/ci.sh`. Edit the files where you like, but build and check them on a server.

CI runs `lake build --wfail`, so every warning fails it. To check one file fast, run `~/math3/bin/leansnip FILE.lean` on server4, with `import Math3.Core.Book` in place of `import Math3.Core`. It turns on the options of `lakefile.toml` (`weak.linter.mathlibStandardSet` and `maxSynthPendingDepth = 3`), so it shows the warnings of CI, among them flexible `simp` and lines over 100 characters. A file is ready when leansnip shows no warning. A plain `lake env lean` does not read these options: pass `-Dweak.linter.mathlibStandardSet=true -DmaxSynthPendingDepth=3`, or put `set_option linter.mathlibStandardSet true` after the imports.

## One chapter, one pull request

1. Make a branch for the chapter, for example `a1/ch05-rank`.
2. Add the chapter file `Math3/<code>/ChNN<Slug>.lean`, for example `Math3/A1/Ch05Rank.lean` for the folder `05-rank` of the handbook. Import it in the root file of the volume, for example `Math3/A1.lean`.
3. Put each declaration in the namespace of the volume, for example `Math3.A1`, in the order of the chapter.
4. Give each declaration of the book a docstring that quotes the statement of the book, and the attribute `@[book "label"]` with the label of the book. When the Lean statement leaves out a part of the book statement, follow "Partial ties" below.
5. Run `python3 scripts/dupnames.py`. It needs no build, and it finds a name that another module of the volume has already.
6. Run `scripts/ci.sh` on server3 or server4. Put the host, the commit and the last lines of its output in the pull request.

## A new volume

A new volume needs a line in five places, in the same pull request as its first chapter:

- a `[[lean_lib]]` block in `lakefile.toml`, and its name in `defaultTargets`;
- its code in the loop over the volumes in `scripts/ci.sh`;
- its code, title, level and prerequisites in `volumes.json`, with the edges of the roadmap of the handbook;
- its root module in `defaultRoots` in `scripts/CheckAxioms.lean`;
- its root module in `defaultRoots` in `scripts/BookExport.lean`.

Without the last three, `checkimports` does not check the library and the root file of the volume, `checkaxioms` does not check its declarations, and `book.json` leaves out its ties. Also add the volume to the table in the README.

## Rules

- Follow the Mathlib naming conventions and the Mathlib style. Lines have at most 100 characters.
- Import the narrow Mathlib modules that a file needs, never `Mathlib` as a whole.
- A volume imports only Mathlib, `Math3.Core` and the volumes that are its prerequisites.
- The main libraries have no `sorry` and use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. A statement without a proof is a `def` of type `Prop`, never an `axiom` and never a `sorry`.
- Write in plain technical English: short sentences, active voice, no em dash and no en dash.

## Partial ties

A tie is partial when the Lean statement proves the main claim of the label but leaves out another part. A partial tie is allowed only when all three points hold:

1. The Lean statement proves the main claim of the label. A special case, one direction of an equivalence, one step of a proof or a different statement is not the main claim. Then the declaration gets no `@[book]` attribute, and the handbook gives the reason in `lean="none: ..."`.
2. The docstring ends with a last paragraph `Partial: <one or more full sentences>.` that names each part that is left out. Write "Partial:" with a capital letter and a colon, one time, and start the text after it with a capital letter. For example: `Partial: Part (2) and the uniqueness are left out.`
3. The handbook tells the reader. The tools read the text after "Partial:" and mark the box as partial, so the text must be clear without the Lean code.

Do not write "partial", "not stated" or "only part 1" in another place of the docstring in place of this paragraph. A tie without the paragraph says that the whole statement of the label is there.

## Pull requests

Each pull request has the labels that fit (`kind/lean`, `vol/A1` and so on) and the milestone of its release. Its body starts with "Part of tamnd/math3-handbook#N.", then has the sections "Changes" and "Checks". The checks section names the commands, their results and the host.
