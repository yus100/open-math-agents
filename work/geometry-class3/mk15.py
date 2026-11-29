# G15: glue orders at the ramified ideals, their components, the filtered glue lattices, ideal gluings
from common import *
out=["import OMADev.Geo3.G14\n"]
# ---- 059
t=fix(rd('059_TunnellRamifiedSwitch.lean'))
old=body(t,"lemma double_rat","lemma rat_injective")
t=t.replace(old,'''lemma double_rat {x : Q} (hx : x∈O) : ∃ y : Quaternion ℤ, (2:Q)*x=rat y := by
  obtain ⟨y,rfl⟩ := mem_rat hx
  refine ⟨y+y,?_⟩
  rw [two_mul]; apply QuaternionAlgebra.ext <;>
    simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add] <;>
    simp [rat]
''')
old=body(t,"theorem injective","end\nend TunnellRamifiedSwitch")
new=old
for a,b in [("{d : ℕ} (hs : Squarefree d) (hn : Squarefree (2*d)) (hd : Odd d)","{n : ℕ} (hn : Squarefree n) (hd : Odd n)"),
            ("shell (2*d)","shell n"),("d.divisors","n.divisors"),("hs.squarefree_of_dvd","hn.squarefree_of_dvd"),("(hh : p∣d)","(hh : p∣n)")]:
    assert a in new,a; new=new.replace(a,b)
t=t.replace(old,new)
out.append(t)
# ---- quarter turn lemmas
out.append('''/- TunnellQuarterTurn -/
section
namespace TunnellReferenceGenus
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellPairComponents
noncomputable section
lemma lip_mul (a b c d e f g h : ℤ) : lip (a,b,c,d)*lip (e,f,g,h)=
    lip (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e) := by
  apply QuaternionAlgebra.ext
  · rw [Quaternion.re_mul]; dsimp only [lip]; push_cast; ring
  · rw [Quaternion.imI_mul]; dsimp only [lip]; push_cast; ring
  · rw [Quaternion.imJ_mul]; dsimp only [lip]; push_cast; ring
  · rw [Quaternion.imK_mul]; dsimp only [lip]; push_cast; ring
lemma gq_lip : gq=lip (1,1,0,0) := by
  apply QuaternionAlgebra.ext <;> simp [gq,lip]
lemma gq_star (r : Q) : gq*(star gq*r)=2*r := by
  have hn : Quaternion.normSq gq=2 := by rw [Quaternion.normSq_def']; norm_num [gq]
  rw [←mul_assoc,Quaternion.self_mul_star,hn,Quaternion.coe_mul_eq_smul,two_smul,two_mul]
lemma star_gq_mem : star gq∈O := star_order (integer_coords 1 1 0 0)
/-- 1 + i normalises the Lipschitz order. -/
lemma conj_gq {a : Q} (ha : a∈O) : ∃ a'∈O, a*gq=gq*a' := by
  obtain ⟨⟨a₀,a₁,a₂,a₃⟩,rfl⟩ := ha
  refine ⟨lip (a₀,a₁,a₃,-a₂),⟨_,rfl⟩,?_⟩
  rw [gq_lip,lip_mul,lip_mul]
  congr 1
  simp only [Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩
/-- Anti-intertwiners come back to intertwiners of the quarter turn after multiplication by 1 − i. -/
lemma anti_back {v w : Triple} {r : Q} (hr : r∈J v (-w)) : star gq*r∈J v (tau w) := by
  refine ⟨order.mul_mem star_gq_mem hr.1,?_⟩
  have h := congrArg star (gq_tau w)
  rw [star_mul,star_mul,pure_star,pure_star,mul_neg,neg_mul,neg_inj] at h
  rw [←mul_assoc,←h,mul_assoc,hr.2,mul_assoc]
lemma two_anti {v w : Triple} {r : Q} (hr : r∈J v (-w)) : 2*r∈line gq*J v (tau w) := by
  apply Submodule.mem_span_singleton_mul.mpr
  exact ⟨star gq*r,anti_back hr,gq_star r⟩
/-- The anti-part of the gluing at v and w. -/
abbrev Ja (v w : Triple) : Lattice := line gq*J v (tau w)
lemma Ja_le (v w : Triple) : Ja v w≤J v (-w) := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := Submodule.mem_span_singleton_mul.mp hx
  exact anti_mem hq
lemma J_gq {n : ℕ} {v : Triple} : J v v*line gq≤line gq*J (tau v) (tau v) := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Submodule.mem_mul_span_singleton.mp hx
  obtain ⟨a',ha',e⟩ := conj_gq ha.1
  rw [e]
  refine Submodule.mem_span_singleton_mul.mpr ⟨a',⟨ha',?_⟩,rfl⟩
  apply mul_left_cancel₀ gq_ne
  have hc : TunnellHurwitz.pure (-v)*a=a*TunnellHurwitz.pure (-v) := by rw [pure_neg,neg_mul,mul_neg,ha.2]
  calc gq*(TunnellHurwitz.pure (tau v)*a')=TunnellHurwitz.pure (-v)*(gq*a') := by rw [←mul_assoc,←gq_tau,mul_assoc]
       _=a*(TunnellHurwitz.pure (-v)*gq) := by rw [←e,←mul_assoc,hc,mul_assoc]
       _=gq*(a'*TunnellHurwitz.pure (tau v)) := by rw [gq_tau,←mul_assoc,e,mul_assoc]
lemma Ja_stable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) :
    J v v*Ja v v*J v v≤Ja v v := by
  have hw := tau_shell hv
  calc J v v*(line gq*J v (tau v))*J v v=(J v v*line gq)*(J v (tau v)*J v v) := by simp only [mul_assoc]
       _≤(line gq*J (tau v) (tau v))*(J v (tau v)*J v v) := mul_le_mul_left (J_gq (n:=n)) _
       _=line gq*(J (tau v) (tau v)*(J v (tau v)*J v v)) := by simp only [mul_assoc]
       _=_ := by rw [J_comp hn h2 hv hv,J_comp hn h2 hv hw]
end
end TunnellReferenceGenus
end
''')
# ---- 060
t=rd('060_TunnellSwitchComponents.lean').replace("n%4=2","n%8=3")
old=body(t,"def ramData","lemma line_central")
t=t.replace(old,"")
t=sub1(t,"    rw [←image_mul,ram_square hn h2 ha hd,principal,image_principal hn h2 hv,map_natCast]","    rw [←image_mul,ram_square hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩),principal,image_principal hn h2 hv,map_natCast]")
t=sub1(t,"  have hR : J v v*J v (-v)=J v (-v) := by rw [←J_opposite,J_comp hn h2 (shell_neg hv) hv,J_opposite]\n",
'''  have hR : J v v*J v (-v)=J v (-v) := by
    apply le_antisymm
    · apply Submodule.mul_le.mpr
      intro x hx y hy
      refine ⟨order.mul_mem hx.1 hy.1,?_⟩
      have h1 : TunnellHurwitz.pure (-v)*x=x*TunnellHurwitz.pure (-v) := by rw [pure_neg,neg_mul,mul_neg,hx.2]
      rw [←mul_assoc,h1,mul_assoc,hy.2,mul_assoc]
    · intro x hx; simpa using Submodule.mul_mem_mul (one_J v) hx
''')
out.append(t)
write('G15.lean',out)
