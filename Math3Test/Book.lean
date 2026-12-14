/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core

/-!
# Tests of the attribute `book`

Each test gives the attribute a label and checks the message with `#guard_msgs`.
-/

namespace Math3Test.BookAttr

open Lean Math3

/-- A label of each kind is accepted. -/
@[book "def:a"] def labelDef : Nat := 0
@[book "thm:rank-nullity"] theorem labelThm : True := trivial
@[book "prop:p2"] theorem labelProp : True := trivial
@[book "lem:a-b-c"] theorem labelLem : True := trivial
@[book "cor:x"] theorem labelCor : True := trivial
@[book "alg:euclid"] def labelAlg : Nat := 1
@[book "exr:rank-of-product"] theorem labelExr : True := trivial

/-- The attribute stores the label. -/
example : True := by
  run_tac do
    let env ← getEnv
    unless bookAttr.getParam? env ``labelThm == some "thm:rank-nullity" do
      throwError "the label of labelThm is lost"
    unless (bookAttr.getParam? env ``Nat.add).isNone do
      throwError "Nat.add has a label"
  trivial

/-- error: `thm:Rank` is not a book label: write `kind:slug`, with a kind of def, thm, prop, lem, cor, alg, exr and a slug of lower case letters, digits and hyphens -/
#guard_msgs in
@[book "thm:Rank"] theorem upperCase : True := trivial

/-- error: `ex:rank` is not a book label: write `kind:slug`, with a kind of def, thm, prop, lem, cor, alg, exr and a slug of lower case letters, digits and hyphens -/
#guard_msgs in
@[book "ex:rank"] theorem unknownKind : True := trivial

/-- error: `thm:` is not a book label: write `kind:slug`, with a kind of def, thm, prop, lem, cor, alg, exr and a slug of lower case letters, digits and hyphens -/
#guard_msgs in
@[book "thm:"] theorem emptySlug : True := trivial

/-- error: `thm:-rank` is not a book label: write `kind:slug`, with a kind of def, thm, prop, lem, cor, alg, exr and a slug of lower case letters, digits and hyphens -/
#guard_msgs in
@[book "thm:-rank"] theorem leadingHyphen : True := trivial

/-- error: `rank-nullity` is not a book label: write `kind:slug`, with a kind of def, thm, prop, lem, cor, alg, exr and a slug of lower case letters, digits and hyphens -/
#guard_msgs in
@[book "rank-nullity"] theorem noKind : True := trivial

end Math3Test.BookAttr

/-- error: only a declaration in the namespace `Math3` can carry `@[book]` -/
#guard_msgs in
@[book "thm:outside"] theorem outsideMath3 : True := trivial
