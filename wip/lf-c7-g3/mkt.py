import sys, re
s=open(sys.argv[1]).read()
lines=s.split("\n")
last=max(i for i,l in enumerate(lines) if l.startswith("import "))
lines.insert(last+1,"\nset_option linter.mathlibStandardSet true")
open(sys.argv[2],"w").write("\n".join(lines))
