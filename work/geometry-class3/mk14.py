# G14: ramified planes and lines at the odd primes (verbatim sections)
from common import *
out=["import OMADev.Geo3.G13\n"]
for f in ['055_TunnellRamifiedPlane.lean','056_TunnellOddDiscriminant.lean','057_TunnellRamifiedLines.lean','058_TunnellAllRamifiedLines.lean']:
    out.append(fix(rd(f)))
write('G14.lean',out)
