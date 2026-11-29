#!/usr/bin/env python3
"""rep.py: apply literal replacements to master.lean. Reads pairs from a file: blocks separated by lines '=====' (old) '-----' (new) ."""
import sys
p='/agent/repos/open-math-agents/work/geometry-class1/master.lean'
s=open(p).read()
blocks=open(sys.argv[1]).read().split('\n=====\n')
for b in blocks:
    if not b.strip(): continue
    old,new=b.split('\n-----\n')
    old=old.strip('\n'); new=new.strip('\n')
    cnt=s.count(old)
    if cnt==0: print('NOT FOUND:',old[:120]); sys.exit(1)
    if cnt>1 and not (len(sys.argv)>2 and sys.argv[2]=='all'): print('AMBIGUOUS (%d):'%cnt,old[:120]); sys.exit(1)
    s=s.replace(old,new)
open(p,'w').write(s)
print('ok')
