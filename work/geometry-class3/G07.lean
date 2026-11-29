import OMADev.Geo3.G06

/- TunnellToricIdealClass -/
section
namespace TunnellToricClass
open TunnellShell TunnellHurwitz TunnellToricLocal
open scoped Pointwise
abbrev Lattice := Submodule ℤ Q
abbrev O : Lattice := order.toAddSubgroup.toIntSubmodule
abbrev J (v w : Triple) : Lattice := (intertwiner v w).toIntSubmodule
abbrev line (a : Q) : Lattice := Submodule.span ℤ {a}
def C (v : Triple) : Lattice := LinearMap.ker ((AddMonoidHom.mulLeft (TunnellHurwitz.pure v)).toIntLinearMap - (AddMonoidHom.mulRight (TunnellHurwitz.pure v)).toIntLinearMap)
lemma mem_C {v : Triple} {a : Q} : a∈C v ↔ TunnellHurwitz.pure v*a=a*TunnellHurwitz.pure v := sub_eq_zero
lemma mem_J {v w : Triple} {a : Q} : a∈J v w ↔ a∈O ∧ TunnellHurwitz.pure w*a=a*TunnellHurwitz.pure v := Iff.rfl
lemma order_commutant (v : Triple) : O ⊓ C v = J v v := by ext x; rw [Submodule.mem_inf,mem_C,mem_J]
lemma one_O : (1:Q)∈O := order.one_mem
lemma one_J (v : Triple) : (1:Q)∈J v v := ⟨one_O,by simp⟩
lemma mul_O : O*O=O := by
  apply le_antisymm (Submodule.mul_le.mpr fun _ ha _ hb => order.mul_mem ha hb)
  intro a ha; simpa using Submodule.mul_mem_mul ha one_O
lemma mul_C (v : Triple) : C v * C v ≤ C v := by
  apply Submodule.mul_le.mpr
  intro a ha b hb
  apply mem_C.mpr
  rw [←mul_assoc,mem_C.mp ha,mul_assoc,mem_C.mp hb,mul_assoc]
lemma central_comm {n : ℕ} (hn : Squarefree n) {v : Triple} (hv : v∈shell n) {a b : Q} (ha : a∈C v) (hb : b∈C v) : a*b=b*a := by
  obtain ⟨r,er⟩ := centralizer hn hv a (mem_C.mp ha).symm
  obtain ⟨s,es⟩ := centralizer hn hv b (mem_C.mp hb).symm
  conv_lhs => rw [er,es]
  conv_rhs => rw [es,er]
  apply QuaternionAlgebra.ext
  all_goals first | rw [Quaternion.re_mul,Quaternion.re_mul] | rw [Quaternion.imI_mul,Quaternion.imI_mul] | rw [Quaternion.imJ_mul,Quaternion.imJ_mul] | rw [Quaternion.imK_mul,Quaternion.imK_mul]
  all_goals dsimp only [evalRat]; ring
lemma ideals_comm {n : ℕ} (hn : Squarefree n) {v : Triple} (hv : v∈shell n) {A B : Lattice} (ha : A≤C v) (hb : B≤C v) : A*B=B*A := by
  apply le_antisymm <;> apply Submodule.mul_le.mpr
  · intro a h₁ b h₂; rw [central_comm hn hv (ha h₁) (hb h₂)]; exact Submodule.mul_mem_mul h₂ h₁
  · intro a h₁ b h₂; rw [central_comm hn hv (hb h₁) (ha h₂)]; exact Submodule.mul_mem_mul h₂ h₁
lemma J_comp {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {u v w : Triple} (hu : u∈shell n) (hv : v∈shell n) : J v w * J u v = J u w := by
  refine Eq.trans ?_ (compose_ideals hn h2 u v w hu hv)
  apply le_antisymm (Submodule.mul_le.mpr fun _ ha _ hb => idealProd_mem ha hb)
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact Submodule.mul_mem_mul ha hb
lemma J_extends {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {u v : Triple} (hu : u∈shell n) (hv : v∈shell n) : J u v*O=O := by
  have h₁ : 1 ≤ J u v*J v u := by rw [J_comp hn h2 hv hu]; exact Submodule.one_le.mpr (one_J v)
  have h₂ : 1 ≤ J u v*O := h₁.trans (mul_le_mul_right (show J v u ≤ O from fun _ h => h.1) _)
  apply le_antisymm
  · exact (mul_le_mul_left (show J u v ≤ O from fun _ h => h.1) _).trans mul_O.le
  · calc O = 1*O := (one_mul _).symm
         _ ≤ (J u v*O)*O := mul_le_mul_left h₂ _
         _ = _ := by rw [mul_assoc,mul_O]
 
lemma contract {v : Triple} {A B : Lattice} (hA : A≤C v) (hB : B≤C v)
    (hAB : A*B=J v v) (hBA : B*A=J v v) (hR : A*J v v=A) : A*O ⊓ C v=A := by
  let D := A*O ⊓ C v
  have hBD : B*D ≤ J v v := by
    rw [←order_commutant]
    apply le_inf
    · calc B*D ≤ B*(A*O) := mul_le_mul_right inf_le_left _
           _ = J v v*O := by rw [←mul_assoc,hBA]
           _ ≤ O*O := mul_le_mul_left (show J v v ≤ O from fun _ h => h.1) _
           _ = O := mul_O
    · exact (mul_le_mul' hB (show D≤C v from inf_le_right)).trans (mul_C v)
  apply le_antisymm
  · calc D = 1*D := (one_mul _).symm
         _ ≤ J v v*D := mul_le_mul_left (Submodule.one_le.mpr (one_J v)) _
         _ = A*(B*D) := by rw [←mul_assoc,hAB]
         _ ≤ A*J v v := mul_le_mul_right hBD _
         _ = A := hR
  · apply le_inf _ hA
    intro a ha; simpa using Submodule.mul_mem_mul ha one_O
lemma J_self_O (v : Triple) : J v v*O=O := by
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
lemma J_right {u v : Triple} {a : Q} (ha : a≠0) (he : TunnellHurwitz.pure v*a=a*TunnellHurwitz.pure u) :
    line a*O ⊓ C v = line a*J v u := by
  ext x
  simp only [Submodule.mem_inf,Submodule.mem_span_singleton_mul,mem_C]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hh⟩
    refine ⟨y,⟨hy,mul_left_cancel₀ ha ?_⟩,rfl⟩
    rw [←mul_assoc,←he,mul_assoc,hh,mul_assoc]
  · rintro ⟨y,hy,rfl⟩
    refine ⟨⟨y,hy.1,rfl⟩,?_⟩
    rw [←mul_assoc,he,mul_assoc,hy.2,mul_assoc]
 

/-- The quaternions of even norm in the Lipschitz order: those with even coordinate sum. -/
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
lemma line_mul (a b : Q) : line a * line b = line (a*b) := by rw [line,line,Submodule.span_mul_span,Set.singleton_mul_singleton]
lemma line_one : line 1=1 := (Submodule.one_eq_span).symm
lemma two_sided_inverse {a : Q} (ha : a≠0) : line a⁻¹*line a=1 := by rw [line_mul,inv_mul_cancel₀ ha,line_one]
 
def isIdeal (v : Triple) (A : Lattice) : Prop :=
  A≤O ∧ A≤C v ∧ A*J v v=A ∧ ∃ B≤C v, A*B=J v v
lemma from_embedding {n : ℕ} (hs : Squarefree n) (hn : n%8=3) {v w : Triple}
    (hv : v∈shell n) (hw : w∈shell n) {a : Q} (ha : a∈J w v) (ha0 : a≠0) :
    isIdeal v (line a*J v w) := by
  let A := line a*J v w
  let B := J w v*line a⁻¹
  have hi : A ≤ O := by
    intro z hz; obtain ⟨q,hq,rfl⟩ := Submodule.mem_span_singleton_mul.mp hz
    exact order.mul_mem ha.1 hq.1
  have hA : A≤C v := by change line a*J v w≤_; rw [←J_right ha0 ha.2]; exact inf_le_right
  have hB : B≤C v := by
    intro z hz; obtain ⟨q,hq,rfl⟩ := Submodule.mem_mul_span_singleton.mp hz
    apply mem_C.mpr
    apply mul_right_cancel₀ ha0
    calc (TunnellHurwitz.pure v * (q*a⁻¹))*a = TunnellHurwitz.pure v*q := by simp [mul_assoc,ha0]
         _=q*TunnellHurwitz.pure w := hq.2
         _=(q*a⁻¹*TunnellHurwitz.pure v)*a := by rw [mul_assoc,ha.2]; simp [mul_assoc,ha0]
  have hBA : B*A=J v v := by
    change (J w v*line a⁻¹)*(line a*J v w)=_
    rw [mul_assoc,←mul_assoc (line a⁻¹),two_sided_inverse ha0,one_mul,J_comp hs hn hv hw]
  refine ⟨hi,hA,?_,B,hB,(ideals_comm hs hv hA hB).trans hBA⟩
  rw [mul_assoc,J_comp hs hn hv hv]
end TunnellToricClass
end

/- TunnellIdealTorsor -/
section
namespace TunnellToricClass
open TunnellShell TunnellHurwitz TunnellToricLocal TunnellToric
open scoped Pointwise
lemma line_O {q : Q} (hq : q∈O) (hq' : q⁻¹∈O) (h0 : q≠0) : line q*O=O := by
  apply le_antisymm
  · intro z hz; obtain ⟨x,hx,rfl⟩ := Submodule.mem_span_singleton_mul.mp hz
    exact order.mul_mem hq hx
  · intro x hx; exact Submodule.mem_span_singleton_mul.mpr ⟨q⁻¹*x,order.mul_mem hq' hx,by simp [h0]⟩
lemma line_O_equal {a b : Q} (_ha : a≠0) (hb : b≠0) (h : line a*O=line b*O) :
    ∃ q∈O, Quaternion.normSq q=1 ∧ a=b*q := by
  have owned (t : Q) : t∈line t*O := Submodule.mem_span_singleton_mul.mpr ⟨1,one_O,mul_one _⟩
  obtain ⟨q,hq,e₁⟩ := Submodule.mem_span_singleton_mul.mp (h ▸ owned a)
  obtain ⟨r,hr,e₂⟩ := Submodule.mem_span_singleton_mul.mp (h.symm ▸ owned b)
  have e : q*r=1 := mul_left_cancel₀ hb (by rw [←mul_assoc,e₁,e₂,mul_one])
  obtain ⟨N,hN⟩ := norm_int hq
  obtain ⟨M,hM⟩ := norm_int hr
  have hn := congrArg Quaternion.normSq e
  rw [map_mul,map_one,hN,hM] at hn
  have hnm : N*M=1 := by exact_mod_cast hn
  rw [Nat.eq_one_of_dvd_one (show N∣1 from ⟨M,hnm.symm⟩)] at hN
  exact ⟨q,hq,by simpa using hN,e₁.symm⟩
lemma inv_eq_star_of_unit {q : Q} (hq : Quaternion.normSq q=1) : q⁻¹=star q := by
  have hq0 : q≠0 := by intro h; simp [h] at hq
  apply mul_right_cancel₀ hq0
  rw [inv_mul_cancel₀ hq0,Quaternion.star_mul_self,hq,Quaternion.coe_one]
lemma unit_frame {n : ℕ} (hn : n%8=3) {v w : Triple} (hw : w∈shell n)
    {a : Q} (ha : a∈J w v) (h0 : a≠0) :
    ∃ z∈representatives n, ∃ b∈J z v, b≠0 ∧ line a*J v w=line b*J v z := by
  obtain ⟨z,hz,q,hq,hN,hact⟩ := rep_exists hn hw
  have hq0 : q≠0 := by intro h; simp [h] at hN
  have hi : q⁻¹∈O := inv_eq_star_of_unit hN ▸ star_order hq
  have he' : (TunnellHurwitz.pure) z=q*(TunnellHurwitz.pure) w*q⁻¹ := hact.symm.trans (by rw [inv_eq_star_of_unit hN]; rfl)
  have he : (TunnellHurwitz.pure) v*(a*q⁻¹)=(a*q⁻¹)*(TunnellHurwitz.pure) z := by
    rw [←mul_assoc,ha.2,he']; simp [mul_assoc,hq0]
  have hqO : line q⁻¹*O=O := line_O hi (by rw [inv_inv]; exact hq) (inv_ne_zero hq0)
  have heO : line (a*q⁻¹)*O=line a*O := by rw [←line_mul,mul_assoc,hqO]
  refine ⟨z,hz,a*q⁻¹,⟨order.mul_mem ha.1 hi,he⟩,mul_ne_zero h0 (inv_ne_zero hq0),?_⟩
  rw [←J_right h0 ha.2,←J_right (mul_ne_zero h0 (inv_ne_zero hq0)) he,heO]
lemma classify_rep {n : ℕ} (hs : Squarefree n) (hn : n%8=3) {v : Triple} (hv : v∈shell n)
    {A : Lattice} (h : isIdeal v A) :
    ∃ w∈representatives n, ∃ a∈J w v, a≠0 ∧ A=line a*J v w := by
  obtain ⟨ho,hA,hR,B,hB,hAB⟩ := h
  obtain ⟨w,hw,a,ha,h₀,e⟩ := classify_ideal hs hn hv ho hA hB hAB hR
  obtain ⟨z,hz,b,hb,hb0,hh⟩ := unit_frame hn hw ha h₀
  exact ⟨z,hz,b,hb,hb0,e.trans hh⟩
def homothetic (v : Triple) (A B : Lattice) : Prop := ∃ c∈C v, c≠0 ∧ line c*A=B
lemma frame_unique {n : ℕ} (hs : Squarefree n) (hn : n%8=3) {v w z : Triple} (hv : v∈shell n)
    (hw : w∈representatives n) (hz : z∈representatives n) {a b : Q} (ha : a∈J w v) (hb : b∈J z v)
    (ha0 : a≠0) (hb0 : b≠0) :
    homothetic v (line a*J v w) (line b*J v z) ↔ w=z := by
  classical
  constructor
  · rintro ⟨c,hc,hc0,he⟩
    have e := congrArg (fun I:Lattice => I*O) he
    change (line c*(line a*J v w))*O=(line b*J v z)*O at e
    rw [←mul_assoc (line c), line_mul] at e
    rw [mul_assoc,J_extends hs hn hv (Finset.mem_filter.mp hw).1,mul_assoc,J_extends hs hn hv (Finset.mem_filter.mp hz).1] at e
    obtain ⟨q,hq,hnq,e'⟩ := line_O_equal (mul_ne_zero hc0 ha0) hb0 e
    have hq0 : q≠0 := by intro h; simp [h] at hnq
    have ht : q*(TunnellHurwitz.pure) w=(TunnellHurwitz.pure) z*q := by
      apply mul_left_cancel₀ hb0
      calc b*(q*(TunnellHurwitz.pure) w)=(c*a)*(TunnellHurwitz.pure) w := by rw [←mul_assoc,←e']
           _=(TunnellHurwitz.pure) v*(c*a) := by rw [←mul_assoc ((TunnellHurwitz.pure) v),mem_C.mp hc,mul_assoc c ((TunnellHurwitz.pure) v),ha.2,mul_assoc]
           _=b*((TunnellHurwitz.pure) z*q) := by rw [e',←mul_assoc,hb.2,mul_assoc]
    apply rep_unique hw hz
    refine ⟨q,hq,hnq,?_⟩
    change q*(TunnellHurwitz.pure) w*star q=(TunnellHurwitz.pure) z
    rw [ht,←inv_eq_star_of_unit hnq,mul_assoc,mul_inv_cancel₀ hq0,mul_one]
  · rintro rfl
    refine ⟨b*a⁻¹,mem_C.mpr ?_,mul_ne_zero hb0 (inv_ne_zero ha0),?_⟩
    · apply mul_right_cancel₀ ha0
      calc ((TunnellHurwitz.pure) v*(b*a⁻¹))*a=(TunnellHurwitz.pure) v*b := by simp [mul_assoc,ha0]
           _=b*(TunnellHurwitz.pure) w := hb.2
           _=(b*a⁻¹*(TunnellHurwitz.pure) v)*a := by rw [mul_assoc,ha.2]; simp [mul_assoc,ha0]
    · rw [←mul_assoc,line_mul,mul_assoc,inv_mul_cancel₀ ha0,mul_one]
abbrev IntegralIdeal (v : Triple) := {A : Lattice // isIdeal v A}
def idealSetoid (v : Triple) : Setoid (IntegralIdeal v) where
  r A B := homothetic v A.val B.val
  iseqv := {
    refl := fun _ => ⟨1,mem_C.mpr (by simp),one_ne_zero,by rw [line_one,one_mul]⟩
    symm := by
      rintro A B ⟨c,hc,h₀,he⟩
      refine ⟨c⁻¹,mem_C.mpr ((show Commute ((TunnellHurwitz.pure) v) c from mem_C.mp hc).inv_right₀),inv_ne_zero h₀,?_⟩
      rw [←he,←mul_assoc,two_sided_inverse h₀,one_mul]
    trans := by
      rintro A B D ⟨c,hc,hc₀,he⟩ ⟨d,hd,hd₀,he'⟩
      refine ⟨d*c,(mul_C v) (Submodule.mul_mem_mul hd hc),mul_ne_zero hd₀ hc₀,?_⟩
      rw [←line_mul,mul_assoc,he,he'] }
abbrev ProperIdealClass (v : Triple) := Quotient (idealSetoid v)
noncomputable def representative {n : ℕ} (hs : Squarefree n) (hn : n%8=3) {v : Triple}
    (hv : v∈shell n) (A : IntegralIdeal v) : ↥(representatives n) :=
  ⟨(classify_rep hs hn hv A.property).choose,(classify_rep hs hn hv A.property).choose_spec.1⟩
lemma representative_frame {n : ℕ} (hs : Squarefree n) (hn : n%8=3) {v : Triple}
    (hv : v∈shell n) (A : IntegralIdeal v) :
    ∃ a∈J (representative hs hn hv A).val v, a≠0 ∧ A.val=line a*J v (representative hs hn hv A).val :=
  (classify_rep hs hn hv A.property).choose_spec.2
lemma class_iff_same_rep {n : ℕ} (hs : Squarefree n) (hn : n%8=3) {v : Triple}
    (hv : v∈shell n) (A B : IntegralIdeal v) : homothetic v A B ↔ representative hs hn hv A=representative hs hn hv B := by
  obtain ⟨a,ha,h₀,he⟩ := representative_frame hs hn hv A
  obtain ⟨b,hb,h₁,he'⟩ := representative_frame hs hn hv B
  exact (show homothetic v A B ↔ (representative hs hn hv A).val=(representative hs hn hv B).val by
    conv_lhs => rw [he,he']
    exact frame_unique hs hn hv (representative hs hn hv A).property (representative hs hn hv B).property ha hb h₀ h₁).trans Subtype.ext_iff.symm
 
noncomputable def idealEquiv {n : ℕ} (hs : Squarefree n) (hn : n%8=3) {v : Triple}
    (hv : v∈shell n) : ProperIdealClass v ≃ ↥(representatives n) := by
  classical
  let f : ProperIdealClass v → ↥(representatives n) := Quotient.lift (representative hs hn hv)
    (fun a b h => (class_iff_same_rep hs hn hv a b).mp h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b
    induction a using Quotient.inductionOn with | _ A =>
      induction b using Quotient.inductionOn with | _ B =>
        intro h
        exact Quotient.sound ((class_iff_same_rep hs hn hv A B).mpr h)
  · intro w
    have hw := (Finset.mem_filter.mp w.property).1
    obtain ⟨a,ha,ha0,he⟩ := intertwine w.val v hw hv
    have haJ : a∈J w.val v := ⟨ha,he⟩
    let A : IntegralIdeal v := ⟨line a*J v w.val,from_embedding hs hn hv hw haJ ha0⟩
    refine ⟨Quotient.mk (idealSetoid v) A,Subtype.ext ?_⟩
    obtain ⟨b,hb,hb0,he'⟩ := representative_frame hs hn hv A
    apply (frame_unique hs hn hv (representative hs hn hv A).property w.property hb haJ hb0 ha0).mp
    rw [←he']; exact (idealSetoid v).refl A
end TunnellToricClass
end
