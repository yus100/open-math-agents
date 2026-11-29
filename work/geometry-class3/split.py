#!/usr/bin/env python3
"""split.py: cut the even geometry proof into its `/- TunnellX -/` sections (even/NN_Name.lean, no imports)."""
import re,os
src=open('/agent/repos/open-math-agents/proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean').read().split('\n')
marks=[(i,m.group(1)) for i,l in enumerate(src) if (m:=re.match(r'^/- (Tunnell\w+) -/\s*$',l))]
os.makedirs('even',exist_ok=True)
parts=[('Header',2,marks[0][0])]
for k,(i,name) in enumerate(marks):
    j=marks[k+1][0] if k+1<len(marks) else None
    parts.append((name,i,j))
# last part: cut off the final OMA.solution into its own piece
out=[]
for k,(name,i,j) in enumerate(parts):
    body=src[i:j] if j is not None else src[i:]
    fn=f'even/{k:03d}_{name}.lean'
    open(fn,'w').write('\n'.join(body).rstrip('\n')+'\n')
    out.append((k,name,i+1,(j if j is not None else len(src)),len('\n'.join(body).encode())))
open('even/INDEX.tsv','w').write('\n'.join('\t'.join(map(str,r)) for r in out))
print(len(out)); print(out[:3],out[-2:])
