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
def inv2(t):
    """class-group sections: every `≠⊥` hypothesis on an ideal becomes `IsInv`"""
    t=t.replace("n%4=2","n%8=3")
    t=re.sub(r'([({])(h\w*) ?: ?([^(){}≠:]+?)≠⊥([)}])',lambda m: f"{m.group(1)}{m.group(2)} : IsInv {m.group(3) if re.fullmatch(r'[\w₀-₉]+',m.group(3)) else '('+m.group(3)+')'}{m.group(4)}",t)
    t=t.replace("mul_ne_bot (by omega)","isInv_mul hn h2")
    t=t.replace("preimage_ne_bot hn h2 hv","preimage_inv hn h2 hv")
    t=t.replace("top_ne_bot","(isInv_top hn h2)")
    t=re.sub(r'(?<![\w.])conj_ne_bot','isInv_conjugate hn h2',t)
    t=re.sub(r'(?<![\w.])nonzero_principal','isInv_principal hn h2',t)
    t=re.sub(r'norm_conjugate hn h2 (\w+) (h\w+)',r'\2.2',t)
    t=re.sub(r'normI_positive \(by omega\) (\S+) (h\w+)\b(?!\.)',r'normI_positive (by omega) \1 \2.1',t)
    t=re.sub(r'int_pos_mem \(by omega\) (\S+) (h\w+)\b(?!\.)',r'int_pos_mem (by omega) \1 \2.1',t)
    t=re.sub(r'normI_positive \(by omega\) (\S+) \(([^()]*)\)',r'normI_positive (by omega) \1 (\2).1',t)
    t=re.sub(r'have (h\w*) : ([^=≠]+?)≠⊥ :=',r'have \1 : IsInv (\2) :=',t)
    t=re.sub(r'normal_form \(by omega\) (h\w+)\b(?!\.)',r'normal_form (by omega) \1.1',t)
    return t
def d2n(t):
    """sections written for n = 2*d with d odd: now the odd number n itself"""
    for a,b in [("(hs : Squarefree d) (hn : Squarefree (2*d))","(hn : Squarefree n)"),("(2*d)%4=2","n%8=3"),
                ("shell (2*d)","shell n"),("representatives (2*d)","representatives n"),("R (2*d)","R n"),
                ("{d : ℕ}","{n : ℕ}"),("{d a b : ℕ}","{n a b : ℕ}"),("{d a : ℕ}","{n a : ℕ}"),("Odd d","Odd n"),("d.divisors","n.divisors"),
                ("Squarefree (2*d)","Squarefree n"),("∣2*d","∣n"),("n%4=2","n%8=3")]:
        t=t.replace(a,b)
    return t
