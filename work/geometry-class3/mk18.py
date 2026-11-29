# G18: framed glue lattices, packets at the odd primes, the integral packet with κ = 8
from common import *
out=["import OMADev.Geo3.G17\n"]
out.append('''/- TunnellQuarterTurnFrames -/
section
namespace TunnellReferenceGenus
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellPairComponents
noncomputable section
lemma conj_gq' {a' : Q} (ha : a'∈O) : ∃ a∈O, a*gq=gq*a' := by
  obtain ⟨⟨a₀,a₁,a₂,a₃⟩,rfl⟩ := ha
  refine ⟨lip (a₀,a₁,-a₃,a₂),⟨_,rfl⟩,?_⟩
  rw [gq_lip,lip_mul,lip_mul]
  congr 1
  simp only [Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩
/-- Conjugation by 1 + i carries intertwiners to intertwiners of the quarter turns. -/
lemma J_gq_eq (v t : Triple) : J v t*line gq=line gq*J (tau v) (tau t) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Submodule.mem_mul_span_singleton.mp hx
    obtain ⟨a',ha',e⟩ := conj_gq ha.1
    rw [e]
    refine Submodule.mem_span_singleton_mul.mpr ⟨a',⟨ha',?_⟩,rfl⟩
    apply mul_left_cancel₀ gq_ne
    have hc : TunnellHurwitz.pure (-t)*a=a*TunnellHurwitz.pure (-v) := by rw [pure_neg,pure_neg,neg_mul,mul_neg,ha.2]
    calc gq*(TunnellHurwitz.pure (tau t)*a')=TunnellHurwitz.pure (-t)*(gq*a') := by rw [←mul_assoc,←gq_tau,mul_assoc]
         _=a*(TunnellHurwitz.pure (-v)*gq) := by rw [←e,←mul_assoc,hc,mul_assoc]
         _=gq*(a'*TunnellHurwitz.pure (tau v)) := by rw [gq_tau,←mul_assoc,e,mul_assoc]
  · intro x hx
    obtain ⟨a',ha',rfl⟩ := Submodule.mem_span_singleton_mul.mp hx
    obtain ⟨a,ha,e⟩ := conj_gq' ha'.1
    rw [←e]
    refine Submodule.mem_mul_span_singleton.mpr ⟨a,⟨ha,?_⟩,rfl⟩
    apply mul_right_cancel₀ gq_ne
    calc TunnellHurwitz.pure t*a*gq=TunnellHurwitz.pure t*(gq*a') := by rw [mul_assoc,e]
         _= -(gq*(TunnellHurwitz.pure (tau t)*a')) := by rw [←mul_assoc,gq_anti t,neg_mul,mul_assoc]
         _= -(gq*(a'*TunnellHurwitz.pure (tau v))) := by rw [ha'.2]
         _=a*TunnellHurwitz.pure v*gq := by rw [←mul_assoc,←e,mul_assoc a,mul_assoc a,gq_anti v,mul_neg]
lemma J_Ja {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v t : Triple} (hv : v∈shell n) : J v t*Ja v v=Ja v t := by
  calc J v t*(line gq*J v (tau v))=(J v t*line gq)*J v (tau v) := (mul_assoc ..).symm
       _=line gq*(J (tau v) (tau t)*J v (tau v)) := by rw [J_gq_eq,mul_assoc]
       _=_ := by rw [J_comp hn h2 hv (tau_shell hv)]
lemma Ja_J {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {s v t : Triple} (hs : s∈shell n) (hv : v∈shell n) :
    Ja v t*J s v=Ja s t := by
  change line gq*J v (tau t)*J s v=line gq*J s (tau t)
  rw [mul_assoc,J_comp hn h2 hs hv]
end
end TunnellReferenceGenus
end
''')
t=rd('068_TunnellFramedGlue.lean').replace("n%4=2","n%8=3")
t=sub1(t,"open TunnellIdealHNF TunnellRamifiedClasses TunnellCMGluing\nnoncomputable section","open TunnellIdealHNF TunnellRamifiedClasses TunnellCMGluing TunnellReferenceGenus\nnoncomputable section")
t=sub1(t,"  have h₁ : J v t*J v (-v)=J (-v) t := by rw [←J_opposite,J_comp hn h2 (shell_neg hv) hv]\n","  have h₁ : J v t*Ja v v=Ja v t := J_Ja hn h2 hv\n")
t=sub1(t,"  have h₂ : J (-v) t*J s v=J (-s) t := by rw [←J_neg s v,J_comp hn h2 (shell_neg hs) (shell_neg hv)]\n","  have h₂ : Ja v t*J s v=Ja s t := Ja_J hn h2 hs hv\n")
t=sub1(t,"  have hanti : J v (-v)≤anti v := by rw [←anti_order]; exact inf_le_right\n","  have hanti : Ja v v≤anti v := (Ja_le v v).trans (by rw [←anti_order]; exact inf_le_right)\n")
t=t.replace("J v (-v)","Ja v v")
t=sub1(t,"ram_square hn h2 ha hd","ram_square hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩)")
out.append(inv2(t))
out.append(rd('069_TunnellGluePacket.lean'))
t=rd('070_TunnellIntegralPacket.lean')
t=sub1(t,"variable {d : ℕ} {I J : Ideal (R (2*d))}","variable {n : ℕ} {I J : Ideal (R n)}")
t=sub1(t,"def value (x : I×J) : ℤ := (valence x.1:ℤ)+4*(valence x.2:ℤ)","def value (x : I×J) : ℤ := (valence x.1:ℤ)+8*(valence x.2:ℤ)")
t=sub1(t,"fun (a b : ℤ) => a+4*b","fun (a b : ℤ) => a+8*b")
t=sub1(t,"((valence _ :ℤ)+4*_)-((valence _ :ℤ)+4*_)","((valence _ :ℤ)+8*_)-((valence _ :ℤ)+8*_)")
t=sub1(t,"apply radical_of_values 4 d (by omega) hp (by simpa [show (8:ZMod i.val)=2^3 by norm_num] using pow_ne_zero 3 hu)","apply radical_of_values 8 n (by omega) hp (by simpa [show (16:ZMod i.val)=2^4 by norm_num] using pow_ne_zero 4 hu)")
t=sub1(t,"apply radical_of_values 1 d (by omega) hp","apply radical_of_values 1 n (by omega) hp")
t=sub1(t,"def parameter (i : P d) := -(4:ZMod i.val)*(V i).A/(U i).A","def parameter (i : P d) := -(8:ZMod i.val)*(V i).A/(U i).A")
t=sub1(t,"(by simpa [show (4:ZMod i.val)=2^2 by norm_num] using pow_ne_zero 2 hu)","(by simpa [show (8:ZMod i.val)=2^3 by norm_num] using pow_ne_zero 3 hu)")
t=sub1(t,"distinguish U V hs (by omega) (dvd_mul_left ..) hI hJ (hgood a) (hgood b) (hD b) e.le","distinguish U V hn (by omega) dvd_rfl hI.1 hJ.1 (hgood a) (hgood b) (hD b) e.le")
t=sub1(t,"distinguish U V hs (by omega) (dvd_mul_left ..) hI hJ (hgood b) (hgood a) (hD a) e.ge","distinguish U V hn (by omega) dvd_rfl hI.1 hJ.1 (hgood b) (hgood a) (hD a) e.ge")
t=sub1(t,"  have hpd (i : P d) := (Nat.dvd_of_mem_primeFactors i.property).trans (dvd_mul_left d 2)\n","  have hpd (i : P d) := Nat.dvd_of_mem_primeFactors i.property\n")
t=sub1(t,"  apply TunnellAllRamifiedLines.exhaustive hs hd (parameter U V) _ S hin hxQ hnon","  apply TunnellAllRamifiedLines.exhaustive hn hd (parameter U V) _ S hin hxQ hnon")
t=inv2(d2n(t))
t=re.sub(r'\bP d\b','P n',t).replace("(d:ℤ)","(n:ℤ)").replace("(i.val:ℤ)∣d)","(i.val:ℤ)∣n)").replace("Packet d","Packet n")
out.append(t)
write('G18.lean',out)
