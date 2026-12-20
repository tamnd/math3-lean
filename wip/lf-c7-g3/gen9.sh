cd ~/math3/lean-lf-c7-logs/scratch/g3
python3 mkex.py 09 LocalGaussBonnet Mathlib.Geometry.Euclidean.Triangle,Mathlib.Analysis.InnerProductSpace.PiL2 "open EuclideanGeometry" "the exterior angles in Lean" "In the plane, the exterior angles of a triangle add up to \`2π\`, which is the turning formula for a triangle. Complete the proof. The lemma \`EuclideanGeometry.angle_add_angle_add_angle_eq_pi\` helps." exr:lgb-lean LgbLean lgbLean d9.txt "the three angles of the triangle add up to \`π\` by \`angle_add_angle_add_angle_eq_pi\`, and \`linarith\` gives the sum of the exterior angles." s9.txt
python3 - <<'PY'
import re
for f in ["ExG3c09.lean","SolG3c09.lean","E9.lean"]:
    s=open(f).read(); s=re.sub(r"\n\n\n+","\n\n",s); open(f,"w").write(s)
PY
