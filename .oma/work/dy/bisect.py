# compile each top-level lemma of a source file separately (defs kept), report time
import re,subprocess,sys,os,time,concurrent.futures as cf
FC='/agent/repos/open-math-agents/.oma/formal-conjectures'
src=open(sys.argv[1]).read(); imports=sys.argv[2:]
env=dict(os.environ); env['PATH']=os.path.expanduser('~/.elan/bin')+':'+env['PATH']
# split into blocks at lines starting a declaration
lines=src.split('\n'); blocks=[]; cur=[]
for l in lines:
    if re.match(r'(set_option|lemma|theorem|def|/-|end|section|namespace|open|private|abbrev)',l) and cur and not cur[-1].startswith('set_option'):
        blocks.append(cur); cur=[]
    cur.append(l)
blocks.append(cur)
def kind(b):
    for l in b:
        m=re.match(r'(lemma|theorem) (\S+)',l)
        if m: return m.group(2)
    return None
names=[kind(b) for b in blocks]
def run(i):
    txt='\n'.join(['import Mathlib']+['import Dy.'+x for x in imports]+['']+['\n'.join(b) if (names[j] is None or j==i) else re.sub(r':= by[^\n]*(\n  .*)*$',':= by sorry','\n'.join(b)) if False else ('\n'.join(b) if j==i or names[j] is None else '') for j,b in enumerate(blocks)])
    p='/tmp/bis_%d.lean'%i; open(p,'w').write(txt); t=time.time()
    try:
        r=subprocess.run(['timeout',sys.argv[0] and '300','lake','env','lean',p],cwd=FC,capture_output=True,text=True,env=env)
        out=(r.stdout+r.stderr); err=[l for l in out.split('\n') if 'error' in l][:2]
        return names[i],round(time.time()-t),r.returncode,err
    except Exception as ex: return names[i],-1,-1,[str(ex)]
with cf.ThreadPoolExecutor(7) as ex:
    for res in ex.map(run,[i for i,n in enumerate(names) if n]): print(res,flush=True)
