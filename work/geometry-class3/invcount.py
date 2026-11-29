#!/usr/bin/env python3
"""invcount.py: number of invertible ideals of Z[sqrt(-N)] of norm m (HNF c^2 a = m, primitive (a,2b,(b^2+N)/a))
against r(m) + 2 r(m/4), r(m) = sum_{e|m} jacobi(e,N), for squarefree N = 3 mod 8."""
from math import gcd, isqrt
def jac(a,n):
    a%=n; t=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in(3,5): t=-t
        a,n=n,a
        if a%4==3 and n%4==3: t=-t
        a%=n
    return t if n==1 else 0
def sqfree(n): return all(n%(p*p) for p in range(2,isqrt(n)+1))
def r(N,m): return sum(jac(e,N) for e in range(1,m+1) if m%e==0)
def cnt(N,m):
    t=0
    for c in range(1,isqrt(m)+1):
        if m%(c*c): continue
        a=m//(c*c)
        for b in range(a):
            if (b*b+N)%a==0 and gcd(gcd(a,2*b),(b*b+N)//a)==1: t+=1
    return t
bad=0; tot=0
for N in range(3,200,8):
    if not sqfree(N): continue
    for m in range(1,400):
        tot+=1
        if cnt(N,m)!=r(N,m)+(2*r(N,m//4) if m%4==0 else 0): bad+=1; print('FAIL',N,m)
print('checked',tot,'failures',bad)
