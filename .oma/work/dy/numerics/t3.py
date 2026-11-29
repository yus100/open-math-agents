from h4 import *
import sys
def rotate(q,v,M=8):
    a,b,c,d=q; x,y,z=v
    l=(a+b+c)*d+d*d
    r=((a*a+b*b-c*c+(a+b-c)*d)*x+(2*b*c+(b+c-a)*d)*y+(2*a*c+l)*z,
       (2*b*c+l)*x+(a*a-b*b+c*c+(a-b+c)*d)*y+(-2*a*b+(c-a-b)*d)*z,
       (-2*a*c+(b-a-c)*d)*x+(2*a*b+l)*y+(a*a-b*b-c*c+(a-b-c)*d)*z)
    return tuple(t%M for t in r)
dc=dcosets(ord1)
c0=[o for o in dc if e in o][0]
c1=[o for o in dc if e not in o and nr(o[0])==1][0]
c23=sorted([o for o in dc if nr(o[0])==3])
cls={}
for i,o in enumerate([c0,c1]+c23):
    for x in o: cls[x]=i
U8=[q for q in itertools.product(range(8),repeat=4) if nr(q,8)%2==1]
print(len(U8))
# for each base v0, table w mod 8 -> set of classes
res={}
for x in (1,3,5,7):
  for k in (0,1):
    for l in (0,1):
      v=(x,4*k,4*l)
      tab=defaultdict(set)
      for q in U8:
          n=nr(q,8); ninv=pow(n,-1,8)
          w=tuple(t*ninv%8 for t in rotate(q,v))
          tab[w].add(cls[tuple(t%4 for t in q)])
      amb=[w for w,s in tab.items() if len(s)>1]
      res[v]=tab
      print(v,'ambiguous',len(amb),'keys',len(tab))
import pickle
pickle.dump({k:dict(v) for k,v in res.items()},open('tab.pkl','wb'))
