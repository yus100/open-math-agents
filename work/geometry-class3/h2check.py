#!/usr/bin/env python3
"""h2check.py: numerical check of H2 of the reduction ...H2.R1.H2.R1 (the count):
sum over all ordered pairs of classes of W N (form, form') m = 2 * sum_{v,w in rep N} cnt N m v w, m odd."""
import math, itertools, sys
from collections import defaultdict
def primes(N): return [p for p in range(2,N+1) if N%p==0 and all(p%r for r in range(2,p))]
def Wlist(N,a,b,a2,b2,M):
    ps=primes(N)
    f=lambda a,b,x1,x2:(a*x1+b*x2)**2+N*x2*x2
    def pts(a,b,bound):
        B=int(math.isqrt(bound))+2; out=defaultdict(int)
        for x2 in range(-B,B+1):
            if N*x2*x2>bound: continue
            for u in range(-B,B+1):           # u = a*x1+b*x2, multiple of N
                if u%N or (u-b*x2)%a: continue
                v=u*u+N*x2*x2
                if v<=bound: out[(v,x2%N)]+=1
        return out
    X=pts(a,b,N*N*M*a); Y=pts(a2,b2,N*N*M*a2//8+1)
    dens={}
    for r1 in range(N):
        for r2 in range(N):
            d=1
            for p in ps: d*=sum(1 for t in range(p) if (a*t*t+8*a2)%p==0 and (a2*r1-t*a*r2)%p==0)
            dens[(r1,r2)]=d
    W=[0]*(M+1)
    for (fx,r1),cx in X.items():
        for (fy,r2),cy in Y.items():
            v=fx*a2+8*fy*a
            if v%(N*N*a*a2): continue
            m=v//(N*N*a*a2)
            if m<=M: W[m]+=cx*cy*dens[(r1,r2)]
    return W
def qmul(p,q):
    a,b,c,d=p; e,f,g,h=q
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def cnt(N,m,v,w):
    ev=(0,)+v; ew=(0,)+w; B=math.isqrt(m); t=0
    for q in itertools.product(range(-B,B+1),repeat=4):
        if sum(x*x for x in q)!=m: continue
        z=tuple(N*x+y for x,y in zip(q,qmul(qmul(ew,q),ev)))
        if all(x%4==0 for x in z) and (z[0]//4+z[1]//4)%2==0: t+=1
    return t
def rep(N):
    B=math.isqrt(N)
    return [v for v in itertools.product(range(-B,B+1),repeat=3) if sum(x*x for x in v)==N and v[1]>0 and v[2]>0 and (v[0]*v[1]*v[2])%4==1]
forms={3:[(1,0)],11:[(1,0),(3,1),(3,-1)],19:[(1,0),(4,1),(4,-1)],35:[(1,0),(12,7),(3,1),(3,-1),(4,1),(4,-1)],51:[(1,0),(3*0+4,1),(4,-1),(5,2),(5,-2),(13,1)]}
for N in [3,11,19,35]:
    F=forms[N]; R=rep(N); M=7 if N<35 else 5
    assert len(F)==len(R),(N,len(F),len(R))
    for (a,b) in F: assert (b*b+N)%a==0 and math.gcd(a,N)==1
    tot=[0]*(M+1)
    for (a,b) in F:
        for (a2,b2) in F:
            W=Wlist(N,a,b,a2,b2,M)
            for m in range(M+1): tot[m]+=W[m]
    for m in range(1,M+1,2):
        rhs=2*sum(cnt(N,m,v,w) for v in R for w in R)
        print(N,'h=',len(R),'m=',m,'sum W=',tot[m],'2*sum cnt=',rhs,'OK' if tot[m]==rhs else 'FAIL')
