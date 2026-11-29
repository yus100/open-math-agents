# G19: the anticommuting frame of the reference class; isometry of the glue, norms, the geometric packet
from common import *
out=["import OMADev.Geo3.G18\n"]
out.append('''/- TunnellReferenceFrame -/
section
namespace TunnellReferenceGenus
open TunnellShell TunnellHurwitz TunnellIdealHNF TunnellEmbeddedIdeals TunnellToricClass TunnellToricLocal
open TunnellFrameNorm TunnellProperClassGroup TunnellGenusMap
noncomputable section
/-- The reference class with an anticommuting frame: `image hv C = u·(anti-part)`, and u has half the norm of C. -/
theorem reference_frame {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) :
    ∃ (C : Ideal (R n)) (hC : IsInv C) (u : Q), u≠0 ∧
      (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v) ∧ Quaternion.normSq u*2=(normI C:ℚ) ∧
      image hv C=line u*Ja v v ∧
      ∀ p : ↥n.primeFactors, letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      ((genus hn h2 hv (cls hn h2 hv hC) p:ℤˣ):ℤ)=quadraticChar (ZMod p.val) (-2) := by
  obtain ⟨C,hC,a,h0,hA,H,hχ⟩ := reference hn h2 hv
  have hg := gq_ne
  refine ⟨C,hC,a*gq⁻¹,mul_ne_zero h0 (inv_ne_zero hg),?_,?_,?_,hχ⟩
  · apply mul_right_cancel₀ hg
    have e₁ : (TunnellHurwitz.pure v*(a*gq⁻¹))*gq=a*TunnellHurwitz.pure (tau v) := by
      rw [mul_assoc,mul_assoc,inv_mul_cancel₀ hg,mul_one,hA.2]
    have e₂ : (-(a*gq⁻¹*TunnellHurwitz.pure v))*gq=a*TunnellHurwitz.pure (tau v) := by
      rw [neg_mul,mul_assoc,gq_anti,mul_neg,neg_neg,mul_assoc,←mul_assoc gq⁻¹,inv_mul_cancel₀ hg,one_mul]
    rw [e₁,e₂]
  · have na := frame_norm hn h2 hv (tau_shell hv) hC hA H
    have ng : Quaternion.normSq gq=2 := by rw [Quaternion.normSq_def']; norm_num [gq]
    rw [map_mul,map_inv₀,na,ng]; field_simp
  · rw [H,←mul_assoc,line_mul,mul_assoc,inv_mul_cancel₀ hg,mul_one]
end
end TunnellReferenceGenus
end
''')
# ---- 071
t=rd('071_TunnellGlueIsometry.lean')
old=body(t,"lemma admits_mem","variable {d : ℕ} {v : Triple} (hv : v∈shell (2*d))")
t=t.replace(old,'''lemma admits_mem (d : ℕ) (s t : Triple) (q : Q) : admits d s t q ↔ (d:Q)*q∈pairL s t := by
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    rw [e]; exact Submodule.add_mem_sup hx (Submodule.mem_span_singleton_mul.mpr ⟨y,hy,rfl⟩)
  · intro he; obtain ⟨x,hx,z,hz,e⟩ := Submodule.mem_sup.mp he
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_span_singleton_mul.mp hz
    exact ⟨x,hx,y,hy,e.symm⟩
''')
RI="(ram_inv hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩))"
t=t.replace("mul_ne_bot (by omega : 0<2*d) hA (ram_ne_bot (2*d) r)","isInv_mul hn h2 hA "+RI)
t=t.replace("mul_ne_bot (by omega : 0<2*d) hB (ram_ne_bot (2*d) r)","isInv_mul hn h2 hB "+RI)
t=t.replace("(ram_ne_bot _ _)",RI)
t=sub1(t,"open TunnellClassThetaCount TunnellFrameNorm TunnellIntertwinerTheta TunnellIdealThetaExpansion TunnellGenusCharacter\nnoncomputable section\ndef action",
 "open TunnellClassThetaCount TunnellFrameNorm TunnellIntertwinerTheta TunnellIdealThetaExpansion TunnellGenusCharacter TunnellReferenceGenus\nnoncomputable section\ndef action")
t=inv2(dn(t))
out.append(t)
# ---- 072
t=rd('072_TunnellGlueNorms.lean')
t=sub1(t,HU_OLD,HU_NEW)
t=sub1(t,"  have nC := frame_norm hn h2 hv (shell_neg hv) hC hu ec\n","  have nC : Quaternion.normSq u=(normI C₀:ℚ)/2 := by linarith\n")
t=sub1(t,"  have hu' : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v) := by simpa [pure_neg] using hu.2\n","  have hu' := hu\n")
t=sub1(t,"open TunnellFrameNorm TunnellIntertwinerTheta TunnellGlueIsometry TunnellGenusCharacter TunnellClassThetaCount TunnellIdealThetaExpansion\nnoncomputable section",
 "open TunnellFrameNorm TunnellIntertwinerTheta TunnellGlueIsometry TunnellGenusCharacter TunnellClassThetaCount TunnellIdealThetaExpansion TunnellReferenceGenus\nnoncomputable section")
t=inv2(dn(t))
out.append(t)
# ---- 073
t=rd('073_TunnellGeometricPacket.lean')
assert t.count(HU_OLD)==2
t=t.replace(HU_OLD,HU_NEW)
t=sub1(t,"  simpa only [zsmul_eq_mul,Int.cast_ofNat] using O.smul_mem (2:ℤ) hy.1\nlemma recover","  simpa only [zsmul_eq_mul,Int.cast_ofNat] using O.smul_mem (2:ℤ) (Ja_le s t hy).1\nlemma recover")
t=sub1(t,"range_eq hv hn h2 (by simpa [pure_neg] using hu.2) hu0 ec B A","range_eq hv hn h2 hu hu0 ec B A")
t=sub1(t,"distinct hs hn hodd h2 hv hB (conj_ne_bot hA)","distinct hn hodd h2 hv hB (conj_ne_bot hA)")
t=sub1(t,"frames hv hn h2 hA hB (Nat.pos_of_dvd_of_pos hr h₀) (hr.trans (dvd_mul_left ..))","frames hv hn h2 hA hB (Nat.pos_of_dvd_of_pos hr h₀) hr")
t=t.replace("(ram_ne_bot _ r.val)","(ram_inv hn h2 r.property)")
t=sub1(t,"eval_norm hv hn h2 hA hB hC hu hu0 ec","eval_norm hv hn h2 hA hB hC hu hu0 nC ec")
t=sub1(t,"properties hv hs hn h2 hodd hA hB hC hu hu0 ec","properties hv hn h2 hodd hA hB hC hu hu0 nC ec")
t=sub1(t,"TunnellIntegralPacket.trace U V hs hn h2","TunnellIntegralPacket.trace U V hn h2")
t=sub1(t,"open TunnellIdealFormBasis TunnellRamifiedLines TunnellGluePacket TunnellFramedGlue\nnoncomputable section","open TunnellIdealFormBasis TunnellRamifiedLines TunnellGluePacket TunnellFramedGlue TunnellReferenceGenus\nnoncomputable section")
t=inv2(dn(t))
out.append(t)
write('G19.lean',out)
