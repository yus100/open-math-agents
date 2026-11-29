# G04: local structure at odd primes (verbatim, without the weight lemmas)
from common import *
out=["import OMADev.Geo3.G03\n"]
for n in ['009_TunnellQuaternionSplit.lean','010_TunnellQuaternionLine.lean','011_TunnellQuaternionLift.lean','012_TunnellQuaternionModel.lean']:
    out.append(rd(n))
t=rd('013_TunnellQuaternionOrbit.lean')
i=t.index("def lastWeight"); j=t.index("end TunnellQuaternion")
t=t[:i]+t[j:]
t=sub1(t,'def quatShell (N : ℕ) : Finset QInt :=','noncomputable def quatShell (N : ℕ) : Finset QInt :=')
out.append(t)
out.append(rd('014_TunnellShellFibers.lean')); out.append(rd('015_TunnellQuaternionIncidence.lean'))
t=fix(rd('016_TunnellToricOddLocal.lean'))
out.append(t)
write('G04.lean',out)
