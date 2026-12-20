cd ~/math3/lean-lf-c7-logs/scratch/g3
python3 mkex.py 12 ConstantCurvature Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic "open Real" "angles of the net in Lean" "The proof of the area of a quadrilateral of the net ends with an inequality for four angles between \`0\` and \`π\`, and the kink uses the half-angle formula for the sine. Complete the proof of both facts. The lemma \`Real.sin_two_mul\` gives the formula for the sine of a double angle." exr:ccs-lean CcsLean ccsLean d12.txt "the upper bound uses the upper bounds of \`a\` and \`d\` and the lower bounds of \`b\` and \`c\`, and the lower bound uses the other four hypotheses, so \`linarith\` gives both. The half-angle formula is \`Real.sin_two_mul\` at \`x/2\`." s12.txt
python3 - <<'PY'
import re
for f in ["ExG3c12.lean","SolG3c12.lean","E12.lean"]:
    s=open(f).read(); s=re.sub(r"\n\n\n+","\n\n",s); open(f,"w").write(s)
PY
