import itertools,pickle
from collections import defaultdict
Z4=range(4)
def E4(d,u,q):
    d1,d2,d3=d; u1,u2,u3=u; a,b,c,e=q
    return ((-(d1*b+d2*c+d3*e))%4,(a*d1+u2*e-u3*c)%4,(a*d2+u3*b-u1*e)%4,(a*d3+u1*c-u2*b)%4)
def lam2(X): return all(x%2==0 for x in X) and (X[0]+X[1])%4==0
def Cz(d,u,q): return lam2(E4(d,u,q))
def adm(d,u):
    v=tuple((a-b)%4 for a,b in zip(u,d)); w=tuple((a+b)%4 for a,b in zip(u,d))
    return all(x%2==1 for x in v) and (v[0]*v[1]*v[2])%4==(w[0]*w[1]*w[2])%4 and sum(a*b for a,b in zip(d,u))%4==0
def sig(d,u): return 1 if (u[1]*d[1]-u[2]*d[2])%4==0 else -1
ALLQ=list(itertools.product(Z4,repeat=4))
P=[(d,u) for d in itertools.product(Z4,repeat=3) for u in itertools.product(Z4,repeat=3) if adm(d,u)]
print('adm params',len(P))
Kset={(d,u):frozenset(q for q in ALLQ if Cz(d,u,q)) for d,u in P}
print('distinct K',len(set(Kset.values())),{len(K) for K in Kset.values()})
ref={1:((0,0,0),(1,1,1)),-1:((1,0,1),(2,1,2))}
assert all(adm(*ref[s]) and sig(*ref[s])==s for s in ref)
def beta(d,u):
    v=tuple((a-b)%4 for a,b in zip(u,d))
    return ((v[1]-v[2])%4//2, d[0]%2, d[1]%2)
perms=list(itertools.permutations(range(4))); signs=list(itertools.product([1,-1],repeat=4))
def act(g,q):
    p,e=g; return tuple((e[i]*q[p[i]])%4 for i in range(4))
def cost(g):
    p,e=g; return (sum(1 for i in range(4) if p[i]!=i), sum(1 for x in e if x==-1), p, e)
Gs=sorted([(p,e) for p in perms for e in signs],key=cost)
tab={}
for (d,u),K in Kset.items():
    key=(sig(d,u),)+beta(d,u)
    tab.setdefault(key,set()).add(K)
print('keys',len(tab),'well-defined',all(len(x)==1 for x in tab.values()))
gtab={}
for key,Ks in sorted(tab.items()):
    K=next(iter(Ks)); R=Kset[ref[key[0]]]
    # want: q in K <-> g q in R
    for g in Gs:
        if frozenset(act(g,q) for q in K)==R: gtab[key]=g; break
    print(key,gtab[key])
pickle.dump(gtab,open('gtab.pkl','wb'))
# check valid integer pairs mod 8 -> adm
O=[1,3,5,7]
bad=0
for v in itertools.product(O,repeat=3):
    for w in itertools.product(O,repeat=3):
        if (v[0]*v[1]*v[2])%4!=(w[0]*w[1]*w[2])%4 or sum(x*x for x in v)%16!=sum(x*x for x in w)%16: continue
        d=tuple(((b-a)//2)%4 for a,b in zip(v,w)); u=tuple(((a+b)//2)%4 for a,b in zip(v,w))
        if not adm(d,u): bad+=1
print('valid not adm',bad)
