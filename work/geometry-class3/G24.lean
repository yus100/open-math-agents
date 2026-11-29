import OMADev.Geo3.G23

/- TunnellGlueCount -/
section
namespace TunnellGlueCount
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellPairComponents TunnellReferenceGenus
open TunnellTwoProjection TunnellGeometricCoefficient
noncomputable section
lemma lip_inj {x y : ℤ×ℤ×ℤ×ℤ} (h : lip x=lip y) : x=y := by
  obtain ⟨a,b,c,d⟩ := x
  obtain ⟨e,f,g,k⟩ := y
  have h₀ := congrArg QuaternionAlgebra.re h
  have h₁ := congrArg QuaternionAlgebra.imI h
  have h₂ := congrArg QuaternionAlgebra.imJ h
  have h₃ := congrArg QuaternionAlgebra.imK h
  dsimp [lip] at h₀ h₁ h₂ h₃
  have ea : a=e := by exact_mod_cast h₀
  have eb : b=f := by exact_mod_cast h₁
  have ec : c=g := by exact_mod_cast h₂
  have ed : d=k := by exact_mod_cast h₃
  rw [ea,eb,ec,ed]
/-- An anti-intertwiner between oriented vectors whose first two coordinates have even sum is 1 + i
times an intertwiner to the quarter turn. -/
theorem anti_part {n : ℕ} (h8 : n%8=3) {v w : Triple} (hv : v∈shell n) (hw : w∈shell n)
    {c : ℤ×ℤ×ℤ×ℤ} (hy : lip c∈J v (-w)) (hpar : (c.1+c.2.1)%2=0) : lip c∈Ja v w := by
  have hwn := shell_norm hw
  have hwo := (mem_shell.mp hw).2
  have hneg : (-w).1^2+(-w).2.1^2+(-w).2.2^2=(n:ℤ) := by
    change (-w.1)^2+(-w.2.1)^2+(-w.2.2)^2=(n:ℤ); rw [neg_sq,neg_sq,neg_sq]; exact hwn
  have hor : ((-w).1*(-w).2.1*(-w).2.2)%4≠1 := by
    change ((-w.1)*(-w.2.1)*(-w.2.2))%4≠1
    rw [show (-w.1)*(-w.2.1)*(-w.2.2)= -(w.1*w.2.1*w.2.2) by ring]; omega
  obtain ⟨x,hx,hsum⟩ := opposite_even h8 hv hneg hor hy
  have ex := lip_inj hx
  subst ex
  obtain ⟨c₀,c₁,c₂,c₃⟩ := x
  dsimp only at hpar hsum
  let l : Q := lip ((c₀+c₁)/2,(c₁-c₀)/2,(c₂+c₃)/2,(c₃-c₂)/2)
  have e : gq*l=lip (c₀,c₁,c₂,c₃) := by
    change gq*lip _=_
    rw [gq_lip,lip_mul]
    congr 1
    simp only [Prod.mk.injEq]
    refine ⟨by omega,by omega,by omega,by omega⟩
  have hl : l∈J v (tau w) := by
    refine ⟨⟨_,rfl⟩,?_⟩
    have hb := (anti_back hy).2
    have e2 : star gq*lip (c₀,c₁,c₂,c₃)=(2:ℚ) • l := by
      have hn : Quaternion.normSq gq=2 := by rw [Quaternion.normSq_def']; norm_num [gq]
      rw [←e,←mul_assoc,Quaternion.star_mul_self,hn,Quaternion.coe_mul_eq_smul]
    rw [e2] at hb
    apply smul_right_injective Q (by norm_num : (2:ℚ)≠0)
    change (2:ℚ) • (TunnellHurwitz.pure (tau w)*l)=(2:ℚ) • (l*TunnellHurwitz.pure v)
    rw [←Algebra.mul_smul_comm,hb,smul_mul_assoc]
  rw [←e]
  exact Submodule.mem_span_singleton_mul.mpr ⟨l,hl,rfl⟩
lemma rat_add (x y : Quaternion ℤ) : rat (x+y)=rat x+rat y := by
  apply QuaternionAlgebra.ext <;>
    simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add] <;>
    simp [rat]
lemma rat_lip (y : Quaternion ℤ) : rat y=lip (y.re,y.imI,y.imJ,y.imK) := rfl
/-- The count of the statement: Lipschitz quaternions q of norm m with N·q + e_w·q·e_v in 4·(1+i)L. -/
def cnt (N m : ℕ) (v w : Triple) : ℕ := Nat.card {q : Quaternion ℤ // Quaternion.normSq q=(m:ℤ) ∧
  ∃ y : Quaternion ℤ, (N:ℤ)•q+TunnellQuaternion.pure w*q*TunnellQuaternion.pure v=(4:ℤ)•y ∧ Even (y.re+y.imI)}
lemma filt_rat (n : ℕ) (v w : Triple) (q : Quaternion ℤ) :
    filt n v w (rat q)=rat ((n:ℤ)•q+TunnellQuaternion.pure w*q*TunnellQuaternion.pure v) := by
  rw [rat_add,TunnellRamifiedSwitch.rat_smul,rat_mul,rat_mul]; rfl
/-- The gluing condition in coordinates. -/
theorem admits_coords {n : ℕ} (h8 : n%8=3) {v w : Triple} (hv : v∈shell n) (hw : w∈shell n) (q : Quaternion ℤ) :
    admits n v w (rat q) ↔ ∃ y : Quaternion ℤ,
      (n:ℤ)•q+TunnellQuaternion.pure w*q*TunnellQuaternion.pure v=(4:ℤ)•y ∧ Even (y.re+y.imI) := by
  rw [admits_iff hv hw (by omega) (rat_mem q),filt_rat]
  constructor
  · rintro ⟨b,hb,e⟩
    obtain ⟨l,hl,rfl⟩ := Submodule.mem_span_singleton_mul.mp hb
    obtain ⟨l',rfl⟩ := mem_rat hl.1
    refine ⟨gz*l',?_,?_⟩
    · apply TunnellRamifiedSwitch.rat_injective
      rw [e,TunnellRamifiedSwitch.rat_smul,rat_mul,rat_gz]; norm_num
    · rw [Quaternion.re_mul,Quaternion.imI_mul]
      simp only [gz]
      exact ⟨l'.re,by ring⟩
  · rintro ⟨y,e,hpar⟩
    have e' : filt n v w (rat q)=4*rat y := by
      rw [filt_rat,e,TunnellRamifiedSwitch.rat_smul]; norm_num
    refine ⟨rat y,?_,by rw [←filt_rat]; exact e'⟩
    rw [rat_lip]
    apply anti_part h8 hv hw
    · rw [←rat_lip]
      refine ⟨rat_mem y,?_⟩
      have ha := filt_anti hv hw (rat q)
      rw [e'] at ha
      have h4 : (4:Q)≠0 := by intro he; have H:=congrArg QuaternionAlgebra.re he; change (4:ℚ)=0 at H; norm_num at H
      have hc4 (s t : Q) : s*(4*t)=4*(s*t) := by noncomm_ring
      rw [hc4,mul_assoc,←mul_neg] at ha
      have hh := mul_left_cancel₀ h4 ha
      rw [pure_neg,neg_mul,hh,neg_neg]
    · obtain ⟨k,hk⟩ := hpar
      dsimp only; omega
theorem geom_eq_cnt {n m : ℕ} (h8 : n%8=3) {v w : Triple} (hv : v∈shell n) (hw : w∈shell n) :
    geom n m w v=cnt n m v w := by
  unfold geom cnt
  apply Nat.card_congr
  refine Equiv.symm (Equiv.ofBijective (fun q => ⟨rat q.val,rat_mem _,(admits_coords h8 hv hw q.val).mpr q.property.2,
    by rw [rat_norm,q.property.1]; norm_num⟩) ⟨?_,?_⟩)
  · intro a b h
    exact Subtype.ext (TunnellRamifiedSwitch.rat_injective (congrArg Subtype.val h))
  · rintro ⟨q,hq,ha,hN⟩
    obtain ⟨q',rfl⟩ := mem_rat hq
    refine ⟨⟨q',?_,(admits_coords h8 hv hw q').mp ha⟩,rfl⟩
    rw [rat_norm] at hN
    exact_mod_cast hN
end
end TunnellGlueCount
end
