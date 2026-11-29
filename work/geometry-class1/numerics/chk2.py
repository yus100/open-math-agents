from hq import *
print(len(units),len(G),len(R))
Rs=set(R)
# closure
assert all(prod(a,b,4) in Rs for a in R for b in R)
assert all(bar(a,4) in Rs for a in R)
assert all(nr(a,4)==1 for a in R)
# double cosets
seen={}; orbs=[]
for s in units:
    if s in seen: continue
    o={prod(prod(g,s,4),r,4) for g in G for r in R}
    for x in o: seen[x]=len(orbs)
    orbs.append(o)
print('orbits',[len(o) for o in orbs],[min(o) for o in orbs],[ {nr(x,4) for x in o} for o in orbs])
# S1: kernel table
Z8=range(8)
bad=0
for x in (1,3,5,7):
  for k in (0,1):
    for l in (0,1):
      v=V(x,4*k,4*l); v=tuple(t%8 for t in v)
      onev=add(E,v,8)
      for q in itertools.product(Z8,repeat=4):
        F=add(q,prod(prod(v,q,8),v,8),8)
        lhs=prod(onev,F,8)==(0,0,0,0)
        rhs=(q[2]%4==0 and q[3]%4==0)
        if lhs!=rhs: bad+=1
print('S1 mismatches',bad)
# units in R iff t.2.2.1=0 and t.2.2.2=0
print('unit crit',all(((t[2]==0 and t[3]==0)==(t in Rs)) for t in units))
import pickle; pickle.dump((seen,[min(o) for o in orbs]),open('orb.pkl','wb'))
