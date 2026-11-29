# iterate: build module, for each 'failed to compile definition' error add the def line to PATCH list in ncdefs.txt
import subprocess,re,sys,os
FC='/agent/repos/open-math-agents/.oma/formal-conjectures'
mod=sys.argv[1]
env=dict(os.environ); env['PATH']=os.path.expanduser('~/.elan/bin')+':'+env['PATH']
for it in range(12):
    subprocess.run(['python3','mkprefix.py'],check=True,capture_output=True)
    p=subprocess.run(['lake','build','Dy.'+mod],cwd=FC,capture_output=True,text=True,env=env)
    out=p.stdout+p.stderr
    errs=re.findall(r'error: (Dy/\w+\.lean):(\d+):\d+: failed to compile definition',out)
    if not errs:
        print('\n'.join(l for l in out.split('\n') if 'error' in l)[:3000] or 'OK '+mod); break
    for f,n in errs:
        L=open(FC+'/'+f).read().split('\n'); i=int(n)-1
        while not re.match(r'(private )?(def|abbrev|instance) ',L[i]): i-=1
        open('ncdefs.txt','a').write(L[i]+'\n'); print('nc:',L[i][:80])
