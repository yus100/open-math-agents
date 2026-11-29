import itertools, math
from collections import defaultdict
def prod(x,y,M=4):
    a,b,c,d=x; u,v,w,t=y
    r=(a*u-b*v-c*w-d*t-b*w+c*v-b*t-d*w,
       a*v+b*u-b*w+c*v+d*v+c*t-d*w,
       a*w+c*u-b*w+c*v-b*t+d*v+c*t,
       a*t+d*u+2*b*w-2*c*v+b*t-d*v-c*t+d*w+d*t)
    return tuple(z%M for z in r) if M else r
def nr(x,M=4):
    a,b,c,d=x
    r=a*a+b*b+c*c+d*d+(a+b+c)*d
    return r%M if M else r
def bar(x,M=4):
    r=(x[0]+x[3],-x[1],-x[2],-x[3])
    return tuple(z%M for z in r) if M else r
Z4=range(4)
ALL=list(itertools.product(Z4,repeat=4))
units=[x for x in ALL if nr(x)%2==1]
lip=[(1,0,0,0),(3,0,0,0),(0,1,0,0),(0,3,0,0),(0,0,1,0),(0,0,3,0),(3,3,3,2),(1,1,1,2)]
S=[0,3];T=[0,1]
glob=set(lip)|{(a,b,c,1) for a in S for b in S for c in S}|{(a,b,c,3) for a in T for b in T for c in T}
glob=sorted(glob)
ordE=sorted({(a,b,b,0) for a in (1,3) for b in Z4})
ord1=sorted({(a,b,0,0) for a in Z4 for b in Z4 if (a+b)%2==1})
e=(1,0,0,0)
def orbit(x,O):
    return {prod(prod(g,x),u) for g in glob for u in O}
def dcosets(O):
    seen=set(); out=[]
    for x in units:
        if x in seen: continue
        o=orbit(x,O); seen|=o; out.append(sorted(o))
    return out
# integer Hurwitz
def normshell(m):
    # a+bi+cj+d w ; real coords (a+d/2,b+d/2,c+d/2,d/2) ; 4m=(2a+d)^2+(2b+d)^2+(2c+d)^2+d^2
    out=[]; B=int(math.isqrt(4*m))
    for d in range(-B,B+1):
        for A in range(-B,B+1):
            if (A-d)%2: continue
            for Bq in range(-B,B+1):
                if (Bq-d)%2: continue
                r=4*m-A*A-Bq*Bq-d*d
                if r<0: continue
                C=math.isqrt(r)
                if C*C!=r or (C-d)%2: continue
                for CC in ({C,-C}):
                    out.append(((A-d)//2,(Bq-d)//2,(CC-d)//2,d))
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
