import itertools
from collections import defaultdict
def qmul(x,y,M=8):
    a,b,c,d=x; e,f,g,h=y
    r=(a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)
    return tuple(t%M for t in r) if M else r
def z(v,w,q,N=3):
    ev=(0,)+tuple(v); ew=(0,)+tuple(w)
    t=qmul(qmul(ew,q),ev)
    return tuple((N*a+b)%8 for a,b in zip(q,t))
def P(v,w,q):
    zz=z(v,w,q)
    return all(t%4==0 for t in zz) and (zz[0]+zz[1])%8==0
O=[1,3,5,7]
ALLQ=list(itertools.product(range(8),repeat=4))
def s(v): return 1 if (v[1]**2-v[2]**2)%16==0 else -1
def ori(v): return (v[0]*v[1]*v[2])%4
Ks={}
cnt=defaultdict(list)
for v in itertools.product(O,repeat=3):
    for w in itertools.product(O,repeat=3):
        if ori(v)!=ori(w): continue
        K=frozenset(q for q in ALLQ if P(v,w,q))
        Ks[(v,w)]=K; cnt[K].append((v,w))
print('pairs',len(Ks),'distinct K',len(cnt),'sizes',{len(K) for K in cnt})
# mod-4 determined?
ok=all(all(tuple((a+4*e)%8 for a,e in zip(q,d)) in K for q in list(K)[:50] for d in [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]) for K in cnt)
print('contains 4L cosets',ok)
import pickle; pickle.dump(Ks,open('Ks.pkl','wb'))
# K depends on v,w mod 4 only?
dep=defaultdict(set)
for (v,w),K in Ks.items(): dep[(tuple(t%4 for t in v),tuple(t%4 for t in w))].add(K)
print('determined by v,w mod 4:',all(len(x)==1 for x in dep.values()), len(dep))
# sigma for each K
sg={K:{s(v)*s(w) for v,w in L} for K,L in cnt.items()}
print({K:1 for K in []}, [ (len(L),sg[K]) for K,L in cnt.items()][:40])
