# G14: ramified planes and lines at the odd primes (verbatim sections)
from common import *
out=["import OMADev.Geo3.G13\n"]
for f in ['055_TunnellRamifiedPlane.lean','056_TunnellOddDiscriminant.lean','057_TunnellRamifiedLines.lean','058_TunnellAllRamifiedLines.lean']:
    t=fix(rd(f))
    if f.startswith('056'):
        # the second lattice carries θ(8z): the plane is A x² + 8 D y², parameter −8D/A, character (−2/p)
        t=sub1(t,"    let t := -(4:(ZMod p))*D/A","    let t := -(8:(ZMod p))*D/A")
        t=sub1(t,"(quadraticChar (ZMod p)) t=(quadraticChar (ZMod p)) (-1)*","(quadraticChar (ZMod p)) t=(quadraticChar (ZMod p)) (-2)*")
        t=sub1(t,"(A*v.1^2+4*D*v.2^2)","(A*v.1^2+8*D*v.2^2)")
        t=sub1(t,"  have h₄ : (4:(ZMod p))≠0 := by simpa only [show (4:(ZMod p))=2^2 by norm_num] using pow_ne_zero 2 h₂","  have h₄ : (8:(ZMod p))≠0 := by simpa only [show (8:(ZMod p))=2^3 by norm_num] using pow_ne_zero 3 h₂")
        t=sub1(t,"  · change (quadraticChar (ZMod p)) (-4*D/A)=_","  · change (quadraticChar (ZMod p)) (-8*D/A)=_")
        t=sub1(t,"show -(4:(ZMod p))=(-1)*2^2 by ring","show -(8:(ZMod p))=(-2)*2^2 by ring")
    out.append(t)
write('G14.lean',out)
