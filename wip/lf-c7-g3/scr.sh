export PATH=$HOME/.elan/bin:$PATH
cd ~/math3/lean-lf-c7
F=$1
~/math3/bin/leanslot timeout 1200 lake env lean ~/math3/lean-lf-c7-logs/scratch/g3/$F.lean > ~/math3/lean-lf-c7-logs/scratch/g3/$F.out 2>&1; echo EXIT $? >> ~/math3/lean-lf-c7-logs/scratch/g3/$F.out
