# mkex.py NN Name ImportsCSV OpenLine DocTitle DocBody Label DefName StubName DefBodyFile SolDoc SolBodyFile
import sys, textwrap
def W(first, text):
    return textwrap.fill(first+text+" -/", width=100, break_long_words=False, break_on_hyphens=False)
NN,Name,imps,opn,title,doc,label,D,stub,defb,soldoc,solb=sys.argv[1:13]
H="""/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
"""
n=int(NN)
imports="".join("import %s\n"%i for i in imps.split(","))
ex=H+imports+"import Math3.Core\n\n"+f"""/-!
# G3 Curves and Surfaces, Chapter {n}: exercises

The Lean form of the exercises of Chapter {n} of G3 Curves and Surfaces. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.G3.Ch{NN}{Name}`.
-/

namespace Math3.Exercises.G3

{opn}

{W("/-- **Exercise ("+title+").** ", doc)}
@[book "{label}"]
def {D} : Prop :=
{open(defb).read().rstrip()}

/-- Replace `sorry` by your proof. -/
theorem {stub} : {D} := by
  sorry

end Math3.Exercises.G3
"""
sol=H+f"""import Math3.Exercises.G3.Ch{NN}{Name}

/-!
# G3 Curves and Surfaces, Chapter {n}: solutions

The solutions of the Lean exercises of Chapter {n} of G3 Curves and Surfaces, stated in
`Math3.Exercises.G3.Ch{NN}{Name}`. Each proof here is complete.
-/

namespace Math3.Solutions.G3

{opn.replace("open ","open ",1)} Math3.Exercises.G3

{W("/-- Solution of the exercise `"+label+"`: ", soldoc)}
@[book "{label}"]
theorem {stub} : {D} := by
{open(solb).read().rstrip()}

end Math3.Solutions.G3
"""
d="/root/math3/lean-lf-c7-logs/scratch/g3/"
open(d+f"ExG3c{NN}.lean","w").write(ex)
open(d+f"SolG3c{NN}.lean","w").write(sol)
e=ex.replace("import Math3.Core\n","import Math3.Core\n\nset_option linter.mathlibStandardSet true\n",1)
open(d+f"E{n}.lean","w").write(e+"\n"+sol[sol.index("namespace Math3.Solutions.G3"):])
