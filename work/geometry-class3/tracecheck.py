#!/usr/bin/env python3
"""tracecheck.py: numerical check of H1 of the reduction ...H2.R1.H2.R1 (trace expansion):
T N i z = sum_m W N i m q^m, for small N and forms i = (a,b,a',b')."""
import cmath, math, itertools
def check(N,a,b,a2,b2,t=0.6,M=14):
    assert (b*b+N)%a==0 and (b2*b2+N)%a2==0 and math.gcd(a,N)==1 and math.gcd(a2,N)==1
    z=1j*t; q=cmath.exp(2j*cmath.pi*z)
    ps=[p for p in range(2,N+1) if N%p==0 and all(p%r for r in range(2,p))]
    B=int(math.sqrt(N*N*M*max(a,a2)))+N+3
    def R(a,k,b,u):
        s=0
        for x2 in range(-B//N-2,B//N+3):
            for x1 in range(-B,B+1):
                e=k*((a*x1+b*x2)**2+N*(x2+a*u/N)**2)/a
                if e<M+2: s+=cmath.exp(2j*cmath.pi*z*e)
        return s
    Ru=[R(a,1,b,u) for u in range(N)]; Rv=[R(a2,8,b2,u) for u in range(N)]
    T=0
    for w1 in range(N):
        for w2 in range(N):
            d=1
            for p in ps:
                d*=sum(1 for r in range(p) if (a*r*r+8*a2)%p==0 and (w1-r*w2)%p==0)
            T+=d*Ru[w1]*Rv[w2]
    # W
    W=[0]*(M+2)
    f=lambda a,b,x1,x2:(a*x1+b*x2)**2+N*x2*x2
    X=[(x1,x2) for x2 in range(-B,B+1) for x1 in range(-B,B+1) if (a*x1+b*x2)%N==0 and f(a,b,x1,x2)<=N*N*(M+1)*a]
    Y=[(y1,y2) for y2 in range(-B,B+1) for y1 in range(-B,B+1) if (a2*y1+b2*y2)%N==0 and 8*f(a2,b2,y1,y2)<=N*N*(M+1)*a2]
    for x in X:
        fx=f(a,b,*x)*a2
        for y in Y:
            v=fx+8*f(a2,b2,*y)*a
            if v%(N*N*a*a2): continue
            m=v//(N*N*a*a2)
            if m>M+1: continue
            d=1
            for p in ps:
                d*=sum(1 for r in range(p) if (a*r*r+8*a2)%p==0 and (a2*x[1]-r*a*y[1])%p==0)
            W[m]+=d
    S=sum(W[m]*q**m for m in range(M+1))
    return abs(T-S),abs(T),W[:8]
for args in [(3,1,0,1,0),(3,1,0,4,1),(11,1,0,1,0),(11,3,1,4,1),(11,3,1,3,-1),(35,1,0,3,1),(35,4,1,9,1)]:
    print(args,check(*args,M=6 if args[0]>11 else 10))
