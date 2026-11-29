# H-coordinates (a,b,c,d) = a + b i + c j + d (1+i+j+k)/2, as in the Lean files
import itertools
def prod(x,y,M=None):
    a,b,c,d=x; u,v,w,t=y
    r=(a*u-b*v-c*w-d*t-b*w+c*v-b*t-d*w,
       a*v+b*u-b*w+c*v+d*v+c*t-d*w,
       a*w+c*u-b*w+c*v-b*t+d*v+c*t,
       a*t+d*u+2*b*w-2*c*v+b*t-d*v-c*t+d*w+d*t)
    return tuple(z%M for z in r) if M else r
def nr(x,M=None):
    a,b,c,d=x; r=a*a+b*b+c*c+d*d+(a+b+c)*d
    return r%M if M else r
def bar(q,M=None):
    r=(q[0]+q[3],-q[1],-q[2],-q[3]); return tuple(z%M for z in r) if M else r
def add(x,y,M=None):
    r=tuple(a+b for a,b in zip(x,y)); return tuple(z%M for z in r) if M else r
def V(x,y,z): return (-z,x-z,y-z,2*z)
def rotate(q,v,M=None):
    a,b,c,d=q; x,y,z=v
    l=(a+b+c)*d+d*d
    r=((a*a+b*b-c*c+(a+b-c)*d)*x+(2*b*c+(b+c-a)*d)*y+(2*a*c+l)*z,
       (2*b*c+l)*x+(a*a-b*b+c*c+(a-b+c)*d)*y+(-2*a*b+(c-a-b)*d)*z,
       (-2*a*c+(b-a-c)*d)*x+(2*a*b+l)*y+(a*a-b*b-c*c+(a-b-c)*d)*z)
    return tuple(t%M for t in r) if M else r
H4=list(itertools.product(range(4),repeat=4))
units=[x for x in H4 if nr(x,4)%2==1]
lip=[(1,0,0,0),(3,0,0,0),(0,1,0,0),(0,3,0,0),(0,0,1,0),(0,0,3,0),(3,3,3,2),(1,1,1,2)]
G=set(lip)|{(a,b,c,1) for a in (0,3) for b in (0,3) for c in (0,3)}|{(a,b,c,3) for a in (0,1) for b in (0,1) for c in (0,1)}
R=[(A,B,0,0) for A in range(4) for B in range(4) if (A+B)%2==1]
E=(1,0,0,0)
