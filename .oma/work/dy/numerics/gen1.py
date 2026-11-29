from h4 import *
from t3 import rotate
def cyc(v):
    x,y,z=v
    if x%2==1: return (x,y,z)
    if y%2==1: return (y,z,x)
    return (z,x,y)
def Phi(w):
    x,y,z=w
    if y%4==0 and z%4==0: return 1 if (y+z)%8==0 else -1
    return 0
def Phip(w):
    x,y,z=w
    if y%4==2 and z%4==2: return 1 if ((y==z)==(x%4==3)) else -1
    return 0
def cl(q):
    W=cyc(rotate(q,(1,0,0)))
    if Phi(W)==1: return 0
    if Phi(W)==-1: return 1
    if Phip(W)==1: return 2
    if Phip(W)==-1: return 3
    raise Exception(q)
CL={q:cl(q) for q in units}
dc=dcosets(ord1)
for o in dc: print({CL[x] for x in o}, len(o), {nr(x) for x in o})
phi=[1,-1,0,0]; phip=[0,0,1,-1]
chi=lambda x: 1 if x%4==1 else -1
bad=0; n=0
for q in units:
  for x in (1,3,5,7):
    for k in (0,1):
      for l in (0,1):
        v=(x,4*k,4*l); W=rotate(q,v)
        if W[0]%2==1:
            n+=1
            if Phi(W)!=phi[CL[q]]*Phi(v) or Phip(W)!=phip[CL[q]]*Phi(v)*chi(x): bad+=1
print('table bad',bad,'of',n)
# shift by 4u
import random
U8=[q for q in itertools.product(range(8),repeat=4) if nr(q,8)%2==1]
bad=0
for q in U8:
    q4=tuple(t%4 for t in q)
    for v in [(1,0,0),(3,4,0),(5,0,4),(7,4,4)]:
        W=rotate(q,v)
        if W[0]%2==1 and (Phi(W)!=phi[CL[q4]]*Phi(v) or Phip(W)!=phip[CL[q4]]*Phi(v)*chi(v[0])): bad+=1
print('mod 8 bad',bad)
reps=[(1,0,0,0),(1,0,2,0),(0,0,1,1),(1,0,0,1)]
print([CL[r] for r in reps])
code=sum(CL.get((i%4,(i//4)%4,(i//16)%4,(i//64)%4),0)*4**i for i in range(256))
print(code)
open('code.txt','w').write(str(code))
# norm statement, Z4
def rot4(q,v): return tuple(t%4 for t in rotate(q,v,8))
bad=0
for q in units:
    for v in [(1,0,0),(3,0,0),(1,2,2),(3,2,2)]:
        W=rot4(q,v)
        if W[0]%2==1:
            if ((W[1]==0)==(v[1]==0))!=(nr(q)==1): bad+=1
print('norm bad',bad)
# stabilizer / coset card
print(all(sum(1 for t in units if prod(x,t) in ord1)==8 for x in units))
