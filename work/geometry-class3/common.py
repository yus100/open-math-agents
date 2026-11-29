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

def inv(t):
    """ideal sections: non-zero ideals become invertible ideals"""
    t=t.replace("n%4=2","n%8=3")
    t=t.replace("(hI : I≠⊥)","(hI : IsInv I)")
    t=t.replace("norm_conjugate hn h2 I hI","hI.2")
    t=t.replace("normI_positive (by omega) I hI","normI_positive (by omega) I hI.1")
    t=t.replace("NormIdeals n m","InvIdeals n m")
    return t
def nd(t):
    """sections written for n = 2*d"""
    for a,b in [("(2*d)%4=2","n%8=3"),("Squarefree (2*d)","Squarefree n"),("shell (2*d)","shell n"),
                ("representatives (2*d)","representatives n"),("{d : ℕ}","{n : ℕ}"),("R (2*d)","R n")]:
        t=t.replace(a,b)
    return t
