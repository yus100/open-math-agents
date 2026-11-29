# G07: ideal classes of the embedded order and oriented representatives (Lipschitz order)
from common import *
out=["import OMADev.Geo3.G06\n"]
t=rd('022_TunnellToricIdealClass.lean')
t=t.replace("n%4=2","n%8=3")
# --- principal extension for invertible lattices
old=body(t,"lemma principal_extension","lemma J_right")
new='''lemma J_self_O (v : Triple) : J v v*O=O := by
  apply le_antisymm
  · exact (mul_le_mul_left (show J v v ≤ O from fun _ h => h.1) _).trans mul_O.le
  · intro a ha; simpa using Submodule.mul_mem_mul (one_J v) ha
/-- The extension of an invertible lattice of the embedded order to the Lipschitz order is principal. -/
lemma principal_extension {v : Triple} {A B : Lattice} (ha : A≤O) (hne : A≠⊥) (hBA : B*A=J v v) :
    ∃ a∈A*O, a≠0 ∧ A*O=line a*O := by
  let D := A*O
  have hm : D*O=D := by change (A*O)*O=A*O; rw [mul_assoc,mul_O]
  have hi : D≤O := (mul_le_mul_left ha _).trans mul_O.le
  obtain ⟨b,hb,hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨a,h₁,h₂,h₃⟩ := right_ideal_dichotomy (D:Set Q) hi
    (fun x hx y hy => D.sub_mem hx hy)
    (fun x hx y hy => hm ▸ Submodule.mul_mem_mul hx (show y∈O from hy))
    ⟨b,by simpa using Submodule.mul_mem_mul hb one_O,hb0⟩
  refine ⟨a,h₁,h₂,?_⟩
  rcases h₃ with h₃|h₃
  · ext x
    change x∈(D:Set Q) ↔ _
    rw [h₃,Submodule.mem_span_singleton_mul]
    constructor <;> rintro ⟨z,hz,h⟩ <;> exact ⟨z,hz,h.symm⟩
  · exfalso
    have hBD : B*D=O := by change B*(A*O)=O; rw [←mul_assoc,hBA,J_self_O]
    let f : Q →ₗ[ℤ] Q := (AddMonoidHom.mulRight half).toIntLinearMap
    have hle : B*D ≤ (B*D).comap f := by
      apply Submodule.mul_le.mpr
      intro x hx y hy
      change x*y*half∈B*D
      rw [mul_assoc]
      exact Submodule.mul_mem_mul hx (h₃ y hy)
    have h1 : (1:Q)∈B*D := hBD ▸ one_O
    have hh := hle h1
    change (1:Q)*half∈B*D at hh
    rw [one_mul,hBD] at hh
    exact half_not_mem hh
'''
t=t.replace(old,new)
# --- the even sublattice and orientation of an invertible frame
old=body(t,"lemma classify_ideal","lemma line_mul")
new='''/-- The quaternions of even norm in the Lipschitz order: those with even coordinate sum. -/
def evenL : Lattice where
  carrier := {q | ∃ x : ℤ×ℤ×ℤ×ℤ, lip x=q ∧ (x.1+x.2.1+x.2.2.1+x.2.2.2)%2=0}
  zero_mem' := ⟨(0,0,0,0),by apply QuaternionAlgebra.ext <;> simp [lip] <;> rfl,by decide⟩
  add_mem' := by
    rintro _ _ ⟨⟨a,b,c,d⟩,rfl,h⟩ ⟨⟨e,f,g,k⟩,rfl,h'⟩
    refine ⟨(a+e,b+f,c+g,d+k),?_,by dsimp only at h h' ⊢; omega⟩
    apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add] <;> simp [lip]
  smul_mem' := by
    rintro m _ ⟨⟨a,b,c,d⟩,rfl,h⟩
    refine ⟨(m*a,m*b,m*c,m*d),?_,?_⟩
    · apply QuaternionAlgebra.ext <;> simp only [zsmul_eq_mul,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
        Quaternion.re_intCast,Quaternion.imI_intCast,Quaternion.imJ_intCast,Quaternion.imK_intCast] <;> simp [lip]
    · dsimp only at h ⊢
      rw [show m*a+m*b+m*c+m*d=m*(a+b+c+d) by ring,Int.mul_emod,h]; simp
lemma evenL_mul {x y : Q} (hx : x∈O) (hy : y∈O) (h : x∈evenL ∨ y∈evenL) : x*y∈evenL := by
  have par : ∀ {z : Q} {t : ℤ×ℤ×ℤ×ℤ}, lip t=z → z∈evenL → (t.1+t.2.1+t.2.2.1+t.2.2.2)%2=0 := by
    rintro _ ⟨a,b,c,d⟩ rfl ⟨⟨a',b',c',d'⟩,e,hp⟩
    have h₀ := congrArg QuaternionAlgebra.re e
    have h₁ := congrArg QuaternionAlgebra.imI e
    have h₂ := congrArg QuaternionAlgebra.imJ e
    have h₃ := congrArg QuaternionAlgebra.imK e
    dsimp [lip] at h₀ h₁ h₂ h₃
    have ea : a'=a := by exact_mod_cast h₀
    have eb : b'=b := by exact_mod_cast h₁
    have ec : c'=c := by exact_mod_cast h₂
    have ed : d'=d := by exact_mod_cast h₃
    subst ea eb ec ed
    exact hp
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := hx
  obtain ⟨⟨e,f,g,k⟩,rfl⟩ := hy
  have hz : ((a+b+c+d)*(e+f+g+k))%2=0 := by
    rcases h with h|h
    · have := par rfl h; dsimp only at this; rw [Int.mul_emod,this]; simp
    · have := par rfl h; dsimp only at this; rw [Int.mul_emod,this]; simp
  refine ⟨(a*e-b*f-c*g-d*k,a*f+b*e+c*k-d*g,a*g-b*k+c*e+d*f,a*k+b*g-c*f+d*e),?_,?_⟩
  · apply QuaternionAlgebra.ext
    · rw [Quaternion.re_mul]; dsimp only [lip]; push_cast; ring
    · rw [Quaternion.imI_mul]; dsimp only [lip]; push_cast; ring
    · rw [Quaternion.imJ_mul]; dsimp only [lip]; push_cast; ring
    · rw [Quaternion.imK_mul]; dsimp only [lip]; push_cast; ring
  · dsimp only
    have e2 : a*e-b*f-c*g-d*k+(a*f+b*e+c*k-d*g)+(a*g-b*k+c*e+d*f)+(a*k+b*g-c*f+d*e)=
        (a+b+c+d)*(e+f+g+k)-2*(b*f+c*g+d*k+d*g+b*k+c*f) := by ring
    rw [e2]; omega
lemma one_not_evenL : (1:Q)∉evenL := by
  rintro ⟨⟨a,b,c,d⟩,h,hp⟩
  have h₀ := congrArg QuaternionAlgebra.re h
  have h₁ := congrArg QuaternionAlgebra.imI h
  have h₂ := congrArg QuaternionAlgebra.imJ h
  have h₃ := congrArg QuaternionAlgebra.imK h
  dsimp [lip] at h₀ h₁ h₂ h₃
  have ea : a=1 := by exact_mod_cast h₀
  have eb : b=0 := by exact_mod_cast h₁
  have ec : c=0 := by exact_mod_cast h₂
  have ed : d=0 := by exact_mod_cast h₃
  subst ea eb ec ed
  exact absurd hp (by decide)
/-- Three odd numbers with product 3 modulo 4: an odd number of them is 3 modulo 4. -/
lemma opposite_residues (a b c : ℤ) (ha : a%2=1) (hb : b%2=1) (hc : c%2=1) (h : (a*b*c)%4≠1) :
    a%4+b%4+c%4=5 ∨ a%4+b%4+c%4=9 := by
  have e : (a*b*c)%4=((a%4)*(b%4)%4*(c%4))%4 := by rw [Int.mul_emod,Int.mul_emod a b]
  have ha' : a%4=1 ∨ a%4=3 := by omega
  have hb' : b%4=1 ∨ b%4=3 := by omega
  have hc' : c%4=1 ∨ c%4=3 := by omega
  rw [e] at h
  rcases ha' with x|x <;> rcases hb' with y|y <;> rcases hc' with z|z <;> rw [x,y,z] at h ⊢ <;> omega
lemma parity_table : ∀ (x : ZMod 2×ZMod 2×ZMod 2×ZMod 2) (δ : ZMod 2×ZMod 2×ZMod 2), δ.1+δ.2.1+δ.2.2=1 →
    δ.1*x.2.1+δ.2.1*x.2.2.1+δ.2.2*x.2.2.2=0 →
    δ.1*x.1+(δ.2.1+1)*x.2.2.2+(δ.2.2+1)*x.2.2.1=0 → δ.2.1*x.1+(δ.1+1)*x.2.2.2+(δ.2.2+1)*x.2.1=0 →
    δ.2.2*x.1+(δ.1+1)*x.2.2.1+(δ.2.1+1)*x.2.1=0 → x.1+x.2.1+x.2.2.1+x.2.2.2=0 := by decide
/-- Between an oriented sphere vector and one of the opposite orientation every intertwiner in the
Lipschitz order has even norm. -/
lemma opposite_even {n : ℕ} (hn : n%8=3) {v w : Triple} (hv : v∈shell n)
    (hw : w.1^2+w.2.1^2+w.2.2^2=(n:ℤ)) (ho : (w.1*w.2.1*w.2.2)%4≠1) {q : Q} (hq : q∈J v w) : q∈evenL := by
  obtain ⟨v₁,v₂,v₃⟩ := odd_coordinates hn (shell_norm hv)
  obtain ⟨w₁,w₂,w₃⟩ := odd_coordinates hn hw
  have ov := orientation_residues _ _ _ v₁ v₂ v₃ (mem_shell.mp hv).2
  have ow := opposite_residues _ _ _ w₁ w₂ w₃ ho
  obtain ⟨⟨⟨a,b,c,d⟩,rfl⟩,he⟩ := hq
  refine ⟨(a,b,c,d),rfl,?_⟩
  have e₀ := congrArg QuaternionAlgebra.re he
  have e₁ := congrArg QuaternionAlgebra.imI he
  have e₂ := congrArg QuaternionAlgebra.imJ he
  have e₃ := congrArg QuaternionAlgebra.imK he
  rw [Quaternion.re_mul,Quaternion.re_mul] at e₀
  rw [Quaternion.imI_mul,Quaternion.imI_mul] at e₁
  rw [Quaternion.imJ_mul,Quaternion.imJ_mul] at e₂
  rw [Quaternion.imK_mul,Quaternion.imK_mul] at e₃
  dsimp [TunnellHurwitz.pure,lip] at e₀ e₁ e₂ e₃
  let δ₁ := (w.1-v.1)/2
  let δ₂ := (w.2.1-v.2.1)/2
  let δ₃ := (w.2.2-v.2.2)/2
  have d₁ : w.1=v.1+2*δ₁ := by dsimp only [δ₁]; omega
  have d₂ : w.2.1=v.2.1+2*δ₂ := by dsimp only [δ₂]; omega
  have d₃ : w.2.2=v.2.2+2*δ₃ := by dsimp only [δ₃]; omega
  have hsum : (δ₁+δ₂+δ₃)%2=1 := by omega
  have z₀ : δ₁*b+δ₂*c+δ₃*d=0 := by
    have h : (2:ℚ)*(δ₁*b+δ₂*c+δ₃*d)=0 := by
      have t₁ : (w.1:ℚ)=v.1+2*δ₁ := by exact_mod_cast d₁
      have t₂ : (w.2.1:ℚ)=v.2.1+2*δ₂ := by exact_mod_cast d₂
      have t₃ : (w.2.2:ℚ)=v.2.2+2*δ₃ := by exact_mod_cast d₃
      rw [t₁,t₂,t₃] at e₀; linarith
    have h' : (δ₁*b+δ₂*c+δ₃*d:ℚ)=0 := by linarith
    exact_mod_cast h'
  have z₁ : δ₁*a+(δ₂+v.2.1)*d-(δ₃+v.2.2)*c=0 := by
    have h : (2:ℚ)*(δ₁*a+(δ₂+v.2.1)*d-(δ₃+v.2.2)*c)=0 := by
      have t₁ : (w.1:ℚ)=v.1+2*δ₁ := by exact_mod_cast d₁
      have t₂ : (w.2.1:ℚ)=v.2.1+2*δ₂ := by exact_mod_cast d₂
      have t₃ : (w.2.2:ℚ)=v.2.2+2*δ₃ := by exact_mod_cast d₃
      rw [t₁,t₂,t₃] at e₁; linarith
    have h' : (δ₁*a+(δ₂+v.2.1)*d-(δ₃+v.2.2)*c:ℚ)=0 := by linarith
    exact_mod_cast h'
  have z₂ : δ₂*a-(δ₁+v.1)*d+(δ₃+v.2.2)*b=0 := by
    have h : (2:ℚ)*(δ₂*a-(δ₁+v.1)*d+(δ₃+v.2.2)*b)=0 := by
      have t₁ : (w.1:ℚ)=v.1+2*δ₁ := by exact_mod_cast d₁
      have t₂ : (w.2.1:ℚ)=v.2.1+2*δ₂ := by exact_mod_cast d₂
      have t₃ : (w.2.2:ℚ)=v.2.2+2*δ₃ := by exact_mod_cast d₃
      rw [t₁,t₂,t₃] at e₂; linarith
    have h' : (δ₂*a-(δ₁+v.1)*d+(δ₃+v.2.2)*b:ℚ)=0 := by linarith
    exact_mod_cast h'
  have z₃ : δ₃*a+(δ₁+v.1)*c-(δ₂+v.2.1)*b=0 := by
    have h : (2:ℚ)*(δ₃*a+(δ₁+v.1)*c-(δ₂+v.2.1)*b)=0 := by
      have t₁ : (w.1:ℚ)=v.1+2*δ₁ := by exact_mod_cast d₁
      have t₂ : (w.2.1:ℚ)=v.2.1+2*δ₂ := by exact_mod_cast d₂
      have t₃ : (w.2.2:ℚ)=v.2.2+2*δ₃ := by exact_mod_cast d₃
      rw [t₁,t₂,t₃] at e₃; linarith
    have h' : (δ₃*a+(δ₁+v.1)*c-(δ₂+v.2.1)*b:ℚ)=0 := by linarith
    exact_mod_cast h'
  have one (x : ℤ) (hx : x%2=1) : (x:ZMod 2)=1 := by
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 x 2).mpr (by norm_num; omega)
    simpa using h.symm
  have c₀ := congrArg (fun t:ℤ => (t:ZMod 2)) z₀
  have c₁ := congrArg (fun t:ℤ => (t:ZMod 2)) z₁
  have c₂ := congrArg (fun t:ℤ => (t:ZMod 2)) z₂
  have c₃ := congrArg (fun t:ℤ => (t:ZMod 2)) z₃
  have cs := one _ hsum
  push_cast at c₀ c₁ c₂ c₃ cs
  rw [one _ v₁,one _ v₂,one _ v₃] at *
  have neg (x : ZMod 2) : -x=x := by revert x; decide
  simp only [sub_eq_add_neg,neg] at c₁ c₂ c₃
  have fin := parity_table ((a:ZMod 2),(b:ZMod 2),(c:ZMod 2),(d:ZMod 2)) ((δ₁:ZMod 2),(δ₂:ZMod 2),(δ₃:ZMod 2)) cs c₀ c₁ c₂ c₃
  have : ((a+b+c+d:ℤ):ZMod 2)=0 := by push_cast; exact fin
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this |> Int.emod_eq_zero_of_dvd
lemma classify_ideal {n : ℕ} (hs : Squarefree n) (hn : n%8=3) {v : Triple} (hv : v∈shell n)
    {A B : Lattice} (ha : A≤O) (hA : A≤C v) (hB : B≤C v) (hAB : A*B=J v v) (hR : A*J v v=A) :
    ∃ w∈shell n, ∃ a∈J w v, a≠0 ∧ A=line a*J v w := by
  have hBA := (ideals_comm hs hv hB hA).trans hAB
  have hh := contract hA hB hAB hBA hR
  have hne : A≠⊥ := by
    rintro rfl; rw [Submodule.bot_mul] at hAB
    have h₁ := one_J v; rw [←hAB] at h₁; exact one_ne_zero h₁
  obtain ⟨a,haD,ha0,he⟩ := principal_extension ha hne hBA
  have hO : a∈O := (mul_le_mul_left ha _).trans mul_O.le haD
  have hco : J v v ≤ C v := fun _ h => mem_C.mpr h.2
  have hra : J v v*A=A := (ideals_comm hs hv hco hA).trans hR
  have hp : TunnellHurwitz.pure v∈J v v := ⟨pure_mem _,rfl⟩
  have hm := Submodule.mul_mem_mul hp haD
  rw [←mul_assoc,hra,he,Submodule.mem_span_singleton_mul] at hm
  obtain ⟨t,ht,heq⟩ := hm
  have ht2 : t*t= -(n:Q) := by
    apply mul_left_cancel₀ ha0
    calc a*(t*t)=(TunnellHurwitz.pure v*TunnellHurwitz.pure v)*a := by rw [←mul_assoc,heq,mul_assoc,heq,←mul_assoc]
         _=a* -(n:Q) := by rw [pure_square hv,neg_mul,mul_neg,Nat.cast_comm]
  obtain ⟨hr,hN⟩ := negative_root (show 0<n by omega) t ht2
  obtain ⟨w,rfl⟩ := trace_zero_integral ht hr
  have hwn : w.1^2+w.2.1^2+w.2.2^2=(n:ℤ) := by rw [pure_norm] at hN; exact_mod_cast hN
  have eA : A=line a*J v w := by rw [←hh,he,J_right ha0 heq.symm]
  have hw : w∈shell n := by
    rw [mem_shell]; refine ⟨hwn,?_⟩
    by_contra ho
    -- B·a consists of integral intertwiners from w to v
    have hBa : B*line a ≤ J w v := by
      have hO' : (B*line a)*O=O := by rw [mul_assoc,←he,←mul_assoc,hBA,J_self_O]
      intro x hx
      have hxO : x*1∈(B*line a)*O := Submodule.mul_mem_mul hx one_O
      rw [mul_one,hO'] at hxO
      refine ⟨hxO,?_⟩
      obtain ⟨b,hb,rfl⟩ := Submodule.mem_mul_span_singleton.mp hx
      rw [←mul_assoc,mem_C.mp (hB hb),mul_assoc,←heq,mul_assoc]
    have h1 : (1:Q)∈(B*line a)*J v w := by rw [mul_assoc,←eA,hBA]; exact one_J v
    have hle : (B*line a)*J v w ≤ evenL := by
      apply Submodule.mul_le.mpr
      intro x hx y hy
      exact evenL_mul (hBa hx).1 hy.1 (Or.inr (opposite_even hn hv hwn ho hy))
    exact one_not_evenL (hle h1)
  exact ⟨w,hw,a,⟨hO,heq.symm⟩,ha0,eA⟩
'''
t=t.replace(old,new)
out.append(t)
t=rd('023_TunnellIdealTorsor.lean').replace("n%4=2","n%8=3")
i=t.index("theorem sum_class_representatives"); j=t.index("end TunnellToricClass")
t=t[:i]+t[j:]
out.append(t)
write('G07.lean',out)
