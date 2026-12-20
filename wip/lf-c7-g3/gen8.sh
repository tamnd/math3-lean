cd ~/math3/lean-lf-c7-logs/scratch/g3
python3 mkex.py 08 Geodesics Mathlib.Analysis.InnerProductSpace.Calculus,Mathlib.Analysis.InnerProductSpace.PiL2,Mathlib.Analysis.Calculus.MeanValue "open InnerProductSpace" "constant length in Lean" "The proof that a parallel field has constant length uses \`⟨w, w⟩' = 2⟨w', w⟩\`, and the proof that parallel transport keeps inner products uses the same rule for two fields. Complete the two proofs for curves in \`ℝ^3\` whose derivatives are known. The lemmas \`HasDerivAt.inner\`, \`is_const_of_deriv_eq_zero\`, \`real_inner_self_eq_norm_sq\` and \`sq_eq_sq₀\` help." exr:geo-lean GeoLean geoLean d8.txt "the derivative of the inner product is zero by \`HasDerivAt.inner\`, so the inner product is constant by \`is_const_of_deriv_eq_zero\`. For the length, take square roots with \`sq_eq_sq₀\`." s8.txt
python3 - <<'PY'
import re
for f in ["ExG3c08.lean","SolG3c08.lean","E8.lean"]:
    s=open(f).read(); s=re.sub(r"\n\n\n+","\n\n",s); open(f,"w").write(s)
PY
