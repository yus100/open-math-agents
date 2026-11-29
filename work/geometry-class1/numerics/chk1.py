# class-1 check: criterion eight((1+w)(N q + w q v)) summed over pairs of representatives
from quat import *
import sys
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sc(t,x): return tuple(t*a for a in x)
def pure(v): return (0,2*v[0],2*v[1],2*v[2])
ONE=(2,0,0,0)
def isrep(v): return v[0]%2==1 and v[0]>0 and (v[1]>0 or (v[1]==0 and v[2]>0))
def in8O(x):
    # x in doubled coords; x in 8O iff x/8 in O: doubled coords divisible by 8 and all same parity after division
    if any(a%8 for a in x): return False
    y=[a//8 for a in x]
    return len(set(a%2 for a in y))==1
def admits(N,v,w,q):
    F=add(sc(N,q),mul(mul(pure(w),q),pure(v)))
    return in8O(mul(add(ONE,pure(w)),F))
def P(N):
    s=shell(N)
    return sum(1 for v in s if (v[1]-v[2])%8==0)-sum(1 for v in s if (v[1]-v[2])%8==4)
if __name__=='__main__':
    eta=eta_coeffs(60)
    for N in eval(sys.argv[1]):
        reps=[v for v in shell(N) if isrep(v)]
        h=sum(1 for v in shell(N) if v[0]%2==1 and v[0]>0)
        H=len(reps); p=P(N)
        print('N',N,'H',H,'h',h,'P',p)
        for m in eval(sys.argv[2]):
            S=hurwitz_norm(m)
            tot=0
            for a in reps:
                for b in reps:
                    tot+=sum(1 for q in S if admits(N,b,a,q))
            print('  m',m,'sum',tot,'expected',H*H*sigma(m)+p*p*eta[m]/8, 'S/24',len(S)/24)
