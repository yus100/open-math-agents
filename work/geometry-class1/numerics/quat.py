# Hurwitz quaternion numerics for the Tunnell-odd central-value design.
# Quaternions in doubled coordinates (A,B,C,D) = 2*(a,b,c,d), all of the same parity.
import itertools, math, sys
from collections import defaultdict
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return ((a*e-b*f-c*g-d*h)//2,(a*f+b*e+c*h-d*g)//2,(a*g-b*h+c*e+d*f)//2,(a*h+b*g-c*f+d*e)//2)
def conj(x): return (x[0],-x[1],-x[2],-x[3])
def nrm(x): return (x[0]**2+x[1]**2+x[2]**2+x[3]**2)//4
def red(x,M):   # class mod M*O (M even): doubled coords mod 2M, and x ~ x+(M,M,M,M)
    a=tuple(t%(2*M) for t in x); b=tuple((t+M)%(2*M) for t in x)
    return min(a,b)
def hurwitz_norm(m):
    out=[]; B=int(math.isqrt(4*m))
    sq={i*i:i for i in range(B+1)}
    for A in range(-B,B+1):
        for Bq in range(-B,B+1):
            if (A-Bq)%2: continue
            r=4*m-A*A-Bq*Bq
            if r<0: continue
            for C in range(-B,B+1):
                if (A-C)%2: continue
                r2=r-C*C
                if r2<0: continue
                if r2 in sq:
                    D=sq[r2]
                    if (D-A)%2==0:
                        out.append((A,Bq,C,D))
                        if D: out.append((A,Bq,C,-D))
    return out
UNITS=hurwitz_norm(1)
def shell(N):
    out=[]; B=math.isqrt(N)
    for a in range(-B,B+1):
        for b in range(-B,B+1):
            r=N-a*a-b*b
            if r<0: continue
            c=math.isqrt(r)
            if c*c==r:
                out.append((a,b,c))
                if c: out.append((a,b,-c))
    return out
def sigma(m): return sum(k for k in range(1,m+1) if m%k==0)
def eta_coeffs(n):
    P=[0]*(n+1); P[0]=1
    for k in range(1,n//4+1):
        for _ in range(2):
            for i in range(n,4*k-1,-1): P[i]-=P[i-4*k]
    for k in range(1,n//8+1):
        for _ in range(2):
            for i in range(n,8*k-1,-1): P[i]-=P[i-8*k]
    return [0]+P[:n]
def tunnell_a(n):
    P=[0]*(n+1); P[0]=1
    for k in range(1,n//8+1):
        for i in range(n,8*k-1,-1): P[i]-=P[i-8*k]
    for k in range(1,n//16+1):
        for i in range(n,16*k-1,-1): P[i]-=P[i-16*k]
    g=[0]+P[:n]
    out=[0]*(n+1)
    k=0
    while 2*k*k<=n:
        w=1 if k==0 else 2
        for i in range(n+1-2*k*k): out[i+2*k*k]+=w*g[i]
        k+=1
    return out
