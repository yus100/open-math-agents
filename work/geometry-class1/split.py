#!/usr/bin/env python3
"""Split master.lean at its '/- Name -/' markers into the lake library Geo1 (one module per section, chained imports)."""
import re,os,sys
ROOT='/agent/repos/open-math-agents'; FC=ROOT+'/.oma/formal-conjectures'; OUT=FC+'/Geo1'
os.makedirs(OUT,exist_ok=True)
s=open(os.path.dirname(os.path.abspath(__file__))+'/master.lean').read()
parts=re.split(r'(?m)^(?=/- Tunnell\w+ -/$)',s)
head,secs=parts[0],parts[1:]
prev=None; names=[]
for sec in secs:
    name=re.match(r'/- (\w+) -/',sec).group(1)
    assert name not in names, name
    names.append(name)
    imp=head if prev is None else 'import Geo1.%s\n\n'%prev
    txt=imp+sec
    p='%s/%s.lean'%(OUT,name)
    if not os.path.exists(p) or open(p).read()!=txt: open(p,'w').write(txt)
    prev=name
for f in os.listdir(OUT):
    if f.endswith('.lean') and f[:-5] not in names: os.remove(OUT+'/'+f)
lf=open(FC+'/lakefile.toml').read()
if 'name = "Geo1"' not in lf: open(FC+'/lakefile.toml','a').write('\n[[lean_lib]]\nname = "Geo1"\nglobs = ["Geo1.+"]\n')
open(os.path.dirname(os.path.abspath(__file__))+'/order.txt','w').write('\n'.join(names)+'\n')
print(len(names),'sections; last',names[-1])
