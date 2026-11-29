import re,sys,json
F='/agent/repos/open-math-agents/proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean'
L=open(F).read().split('\n')
heads=[i for i,l in enumerate(L) if l.startswith('/- Tunnell')]
secs=[]
for k,i in enumerate(heads):
    j=heads[k+1] if k+1<len(heads) else len(L)
    name=L[i][3:-3].strip()
    secs.append(dict(name=name,start=i,end=j,text='\n'.join(L[i:j])))
for s in secs:
    s['ns']=set(re.findall(r'^namespace (\S+)',s['text'],re.M))
    s['tok']=set(re.findall(r'[A-Za-z_][A-Za-z_0-9]*',s['text']))
allns=set().union(*[s['ns'] for s in secs])
for k,s in enumerate(secs):
    deps=set()
    for i in range(k):
        t=secs[i]
        if t['ns'] & (s['tok']):  deps.add(i)
    s['deps']=deps
def closure(targets):
    todo=[k for k,s in enumerate(secs) if s['name'] in targets]; seen=set()
    while todo:
        k=todo.pop()
        if k in seen: continue
        seen.add(k); todo+=list(secs[k]['deps'])
    return sorted(seen)
if __name__=='__main__':
    c=closure(sys.argv[1:])
    tot=0
    for k in c:
        s=secs[k]; n=len(s['text']); tot+=n
        print(s['start']+1,s['name'],n,sorted(secs[i]['name'][7:] for i in s['deps']))
    print('total bytes',tot,'sections',len(c))
