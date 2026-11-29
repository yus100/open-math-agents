# Builds the Mathlib-only prefix modules Dy/P1..P4 from verbatim line ranges of the merged even proof.
import os
ROOT='/agent/repos/open-math-agents'
F=ROOT+'/proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean'
L=open(F).read().split('\n')
def rng(a,b): return L[a-1:b]   # 1-based inclusive
def find(pat,start=1):
    for i in range(start-1,len(L)):
        if L[i].startswith(pat): return i+1
    raise Exception(pat)
P={}
# P1: Hurwitz order mod 4, Hurwitz order, shell basics, Lipschitz model and shells
P['P1']=(rng(295,488)+['']+rng(491,591)+['']
  +['/- TunnellShell (first definitions only) -/','section','namespace TunnellShell','open Finset']+rng(599,617)+['end TunnellShell','end','']
  +['/- TunnellHurwitzEmbeddings (pure only) -/','section','namespace TunnellHurwitz','open Quaternion TunnellShell']+rng(752,760)+['end TunnellHurwitz','end','']
  +rng(981,1497))
P['P2']=rng(2636,2983)+['end']
P['P3']=(['/- TunnellToricOrbits (act and norm_ham only) -/','section','namespace TunnellToric',
   'open TunnellShell TunnellHurwitz TunnellHurwitzFour Finset Quaternion']+rng(1904,1904)+rng(1959,1959)+['end TunnellToric','end','']
  +rng(6388,7107))
P['P4']=(['/- TunnellRamifiedTwoOrder (ham_injective only) -/','section','namespace TunnellRamifiedTwoOrder',
   'open TunnellHurwitzFour TunnellHurwitz']+rng(7219,7230)+['end TunnellRamifiedTwoOrder','end','',
   '/- TunnellTwoProjectionTransport (bar and ham_bar only) -/','section','namespace TunnellTwoProjectionTransport',
   'open TunnellHurwitzFour TunnellHurwitz']+rng(7340,7343)+['end TunnellTwoProjectionTransport','end','']
  +rng(7387,8237)+['end'])
# deviations from the verbatim text, needed only because the standalone prefix imports Mathlib alone
PATCH=[(l,'noncomputable '+l) for l in open(ROOT+'/.oma/work/dy/ncdefs.txt').read().split('\n') if l]
for k in P:
    for a,b in PATCH: P[k]=[l.replace(a,b) if l==a else l for l in P[k]]
FC=ROOT+'/.oma/formal-conjectures'
os.makedirs(FC+'/Dy',exist_ok=True)
prev=None; order=['P1','P2','P3','P4']
for k in order:
    imp=['import Mathlib']+(['import Dy.'+p for p in order[:order.index(k)]])
    txt='\n'.join(imp+['']+P[k])+'\n'
    path=FC+'/Dy/%s.lean'%k
    if not os.path.exists(path) or open(path).read()!=txt: open(path,'w').write(txt)
open(ROOT+'/.oma/work/dy/prefix_body.lean','w').write('\n\n'.join('\n'.join(P[k]) for k in order)+'\n')
print({k:sum(len(l)+1 for l in P[k]) for k in order})
