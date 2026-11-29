# G09: generators of ideals, representations by an invertible ideal, count over the classes
from common import *
out=["import OMADev.Geo3.G08\n"]
out.append(inv(rd('032_TunnellIdealGenerators.lean')))
out.append('''/- TunnellInvertibleIdealsFinite -/
section
namespace TunnellIdealHNF
lemma finite_invIdeals {n m : ℕ} (hn : 0<n) (hm : 0 < m) : Finite (InvIdeals n m) := by
  have : Finite (NormIdeals n m) := Finite.of_equiv (finiteRoot n m) ((divisorEquiv hm).symm.trans (indexedEquiv hn))
  exact Finite.of_injective (fun B : InvIdeals n m => (⟨B.val,B.property.1.1,B.property.2⟩ : NormIdeals n m))
    (fun a b h => Subtype.ext (congrArg (fun B : NormIdeals n m => B.val) h))
end TunnellIdealHNF
end
''')
t=inv(rd('033_TunnellIdealRepresentations.lean'))
old=body(t,"  have hB : divide I x.val≠⊥ := by","  have hnorm")
t=t.replace(old,"  have hB : IsInv (divide I x.val) := isInv_of_mul_principal hn h2 x.property.2.1 he\n")
out.append(t)
t=rd('034_TunnellClassThetaCount.lean')
keep=body(t,"lemma conj_ne_bot","include hn h2 in")
t=inv(t.replace(keep,"@@KEEP@@")).replace("@@KEEP@@",keep)
old=body(t,"lemma lift_ne_bot","lemma fiber_iff")
t=t.replace(old,'''lemma lift_ne_bot (c : ProperIdealClass v) : IsInv (liftClass hv c) :=
  isInv_conjugate hn h2 (preimage_inv hn h2 hv c.out)
''')
t=sub1(t,"  letI : Fintype (InvIdeals n m) := Fintype.ofEquiv (finiteRoot n m) ((divisorEquiv hm).symm.trans (indexedEquiv (by omega)))\n",
"  have hfin : Finite (InvIdeals n m) := finite_invIdeals (by omega) hm\n  letI : Fintype (InvIdeals n m) := Fintype.ofFinite _\n")
out.append(t)
write('G09.lean',out)
