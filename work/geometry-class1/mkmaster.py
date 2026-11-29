#!/usr/bin/env python3
"""One-shot: build the first version of master.lean from the even proof (mechanical dictionary only)."""
import re,sys
SRC='/agent/repos/open-math-agents/proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean'
DROP={'TunnellCMLComplete','TunnellTestVector','TunnellQuaternionUnits','TunnellQuaternionResidue','TunnellQuaternionClasses',
      'TunnellJacobiOdd','TunnellJacobiTwo','TunnellJacobiFourSquares'}
s=open(SRC).read()
parts=re.split(r'(?m)^(?=/- Tunnell\w+ -/$)',s)
head,secs=parts[0],parts[1:]
out=[]
for sec in secs:
    name=re.match(r'/- (\w+) -/',sec).group(1)
    if name in DROP: continue
    out.append(sec)
t=''.join(out)
t=t.replace('(2*d)%4=2','d%4=1 ∧ 1<d').replace('n%4=2','n%4=1 ∧ 1<n')
t=t.replace('(2*d:ℕ)','(d:ℕ)').replace('(2*d)','d')
t=t.replace('OMA.R_CongruentNumber_Tunnell_even_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1','OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H1_R1.H2')
head='import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H1_R1\nimport Mathlib\n\n'
open('master.lean','w').write(head+t)
