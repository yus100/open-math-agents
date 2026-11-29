import re
E='/agent/repos/open-math-agents/.oma/work/geo3/even/'
G='/agent/repos/open-math-agents/.oma/formal-conjectures/OMADev/Geo3/'
def rd(n): return open(E+n).read()
def body(txt,a,b):
    i=txt.index(a); j=txt.index(b,i); return txt[i:j]
def sub1(t,a,b,cnt=1):
    assert t.count(a)==cnt,(a[:70],t.count(a)); return t.replace(a,b)
def fix(t):
    """generic rewrites for verbatim sections: the oriented shell carries a conjunction"""
    t=re.sub(r'((?:TunnellShell\.)?mem_shell)\.mp (\w+)',r'(\1.mp \2).1',t)
    return t
def write(name,parts):
    open(G+name,'w').write('\n'.join(parts))
