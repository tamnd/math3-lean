cd ~/math3/lean-lf-c7-logs/scratch/g3
python3 mkex.py 11 MinimalSurfaces Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp,Mathlib.Tactic.FieldSimp,Mathlib.Tactic.LinearCombination "open Real" "the catenary in Lean" "The proof that the catenoid is minimal checks that the catenary solves \`ρρ'' = 1 + ρ'^2\` with the identity \`cosh^2 - sinh^2 = 1\`, which is \`Real.cosh_sq_sub_sinh_sq\` in Mathlib. Complete the proof of the identity and of the formula for \`ρ'\`. The first part is \`ρρ''\` written out, since \`ρ'' = cosh(z/a)/a\`." exr:msf-lean MsfLean msfLean d11.txt "\`field_simp\` clears the division by \`a\`, and \`Real.cosh_sq_sub_sinh_sq\` gives the identity. The derivative comes from \`HasDerivAt.cosh\` and \`HasDerivAt.div_const\`." s11.txt
python3 - <<'PY'
import re
for f in ["ExG3c11.lean","SolG3c11.lean","E11.lean"]:
    s=open(f).read(); s=re.sub(r"\n\n\n+","\n\n",s); open(f,"w").write(s)
PY
