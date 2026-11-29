# G10: theta series of ideals and of intertwiner lattices; the sum over the classes
from common import *
out=["import OMADev.Geo3.G09\n"]
out.append(rd('035_TunnellIdealTheta.lean'))
t=inv(rd('036_TunnellIdealThetaExpansion.lean'))
old=body(t,"    have hB : divide I x.val≠⊥ := by","    have eq : x.val.norm.toNat")
t=t.replace(old,"    have hB : IsInv (divide I x.val) := isInv_of_mul_principal hn h2 hx he\n")
out.append(t)
t=inv(rd('038_TunnellClassThetaExpansion.lean'))
t=sub1(t,"  obtain ⟨s,rfl⟩ := normal_form hn' hI\n","  obtain ⟨s,rfl⟩ := normal_form hn' hI.1\n")
t=sub1(t,"  letI := Fintype.ofEquiv (finiteRoot n m) ((divisorEquiv hm).symm.trans (indexedEquiv (by omega)))\n","  have := finite_invIdeals (n:=n) (by omega) hm\n")
out.append(t)
out.append('''/- TunnellInvertibleTheta -/
section
namespace TunnellRankin
open TunnellIdealHNF Function
open scoped UpperHalfPlane
/-- The number of invertible ideals of norm m of ℤ[√−n], as a combination of divisor sums. -/
def invCoeff (n m : ℕ) : ℤ := rcount n m+if 4∣m then 2*rcount n (m/4) else 0
lemma invCoeff_zero (n : ℕ) : invCoeff n 0=0 := by simp [invCoeff,rcount]
noncomputable def theta (n : ℕ) (z : ℍ) : ℂ :=
  ∑' m : ℕ,(invCoeff n m:ℂ)*Periodic.qParam 1 z^m
end TunnellRankin
end
''')
t=nd(rd('039_TunnellFullClassTheta.lean'))
t=t.replace("TunnellRankin.theta d z","TunnellRankin.theta n z").replace("idealCoeff d m","invCoeff n m")
t=sub1(t,"    · rw [if_neg hm,rankin_ideal_count d m hn (Nat.pos_of_ne_zero hm)]","    · rw [if_neg hm,invCoeff,←inv_ideal_count hn h2 (Nat.pos_of_ne_zero hm)]")
t=sub1(t,"    · subst m; simp [idealCoeff]","    · subst m; simp [invCoeff_zero]")
out.append(t)
t=fix(inv(rd('040_TunnellFrameNorm.lean')))
old=body(t,"lemma ideal_norm_gcd","theorem frame_norm")
t=t.replace(old,"")
out.append(t)
t=nd(inv(rd('041_TunnellIntertwinerTheta.lean')))
old=body(t,"lemma conj_norm","def conjEquiv")
t=t.replace(old,'''lemma conj_norm {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {I : Ideal (R n)} (hI : IsInv I) :
    normI (conjugate I)=normI I := normI_conjugate hn h2 hI
''')
t=t.replace("preimage_ne_bot hn h2 hv c.out","preimage_inv hn h2 hv c.out")
out.append(t)
out.append(rd('042_TunnellCMGluing.lean'))
write('G10.lean',out)
