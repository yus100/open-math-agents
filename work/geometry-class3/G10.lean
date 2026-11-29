import OMADev.Geo3.G09

/- TunnellIdealTheta -/
section
namespace TunnellIdealTheta
open Complex Finset Real
open scoped Classical
noncomputable section
def shift (u z : ℂ) : ℂ := Complex.exp (π*I*u^2*z)*jacobiTheta₂ (u*z) z
lemma shift_hasSum (u z : ℂ) (hz : 0 < z.im) :
    HasSum (fun k : ℤ => Complex.exp (π*I*((k:ℂ)+u)^2*z)) (shift u z) := by
  apply ((hasSum_jacobiTheta₂_term (u*z) hz).mul_left _).congr_fun
  intro k
  rw [jacobiTheta₂_term,←Complex.exp_add]
  congr 1
  ring
def theta (n a : ℕ) [NeZero a] (b : ℤ) (z : ℂ) : ℂ :=
  ∑ r : ZMod a, shift ((b:ℂ)*r.val/a) (2*a*z)*shift ((r.val:ℂ)/a) (2*n*a*z)
def term (n a : ℕ) (z : ℂ) (uv : ℤ×ℤ) : ℂ :=
  Complex.exp (2*π*I*z*((n:ℂ)*(uv.1:ℂ)^2+(uv.2:ℂ)^2)/a)
def admitted (a : ℕ) (b : ℤ) (uv : ℤ×ℤ) : Prop :=
  (uv.2:ZMod a)=(b:ZMod a)*(uv.1:ZMod a)
private lemma product_sum {f g : ℤ→ℂ} {A B : ℂ} (hf : HasSum f A) (hg : HasSum g B) :
    HasSum (fun v : ℤ×ℤ => f v.1*g v.2) (A*B) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)
private lemma refine_residue {a : ℕ} [NeZero a] (r u : ℤ)
    (h : (u:ZMod a)=(r:ZMod a)) : ∃ k:ℤ, (a:ℤ)*k+r=u := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub r u a).mp h.symm
  exact ⟨k,by omega⟩
theorem theta_hasSum (n a : ℕ) [NeZero n] [NeZero a] (b : ℤ) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun uv : ℤ×ℤ => if admitted a b uv then term n a z uv else 0) (theta n a b z) := by
  classical
  have ha : (a:ℂ)≠0 := by exact_mod_cast NeZero.ne a
  have hap : (0:ℝ)<a := Nat.cast_pos.mpr (NeZero.pos a)
  have hnp : (0:ℝ)<n := Nat.cast_pos.mpr (NeZero.pos n)
  let cls (r : ZMod a) (uv : ℤ×ℤ) := if (uv.1:ZMod a)=r ∧ (uv.2:ZMod a)=(b:ZMod a)*r then term n a z uv else 0
  have hsum (r : ZMod a) : HasSum (cls r) (shift ((b:ℂ)*r.val/a) (2*a*z)*shift ((r.val:ℂ)/a) (2*n*a*z)) := by
    let e (v : ℤ×ℤ) : ℤ×ℤ := (a*v.2+r.val,a*v.1+b*r.val)
    have hi : Function.Injective e := by
      rintro ⟨x,y⟩ ⟨x',y'⟩ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only [e] at h1 h2
      have hac : (a:ℤ)≠0 := by exact_mod_cast NeZero.ne a
      exact Prod.ext (mul_left_cancel₀ hac (add_right_cancel h2)) (mul_left_cancel₀ hac (add_right_cancel h1))
    apply (hi.hasSum_iff ?_).mp
    · have H := product_sum (shift_hasSum ((b:ℂ)*r.val/a) (2*a*z)
          (by simpa [Complex.mul_im] using (show (0:ℝ)<2*a*z.im by positivity)))
        (shift_hasSum ((r.val:ℂ)/a) (2*n*a*z)
          (by simpa [Complex.mul_im] using (show (0:ℝ)<2*n*a*z.im by positivity)))
      apply H.congr_fun
      rintro ⟨x,y⟩
      simp only [Function.comp_apply,e,cls,Int.cast_add,Int.cast_mul,Int.cast_natCast,
        ZMod.natCast_self,zero_mul,zero_add,ZMod.natCast_zmod_val,and_self,ite_true]
      simp only [term,Int.cast_add,Int.cast_mul,Int.cast_natCast,←Complex.exp_add]
      congr 1
      field_simp
      ring
    · rintro ⟨u,v⟩ h
      unfold cls
      split_ifs with hc
      · exfalso; apply h
        obtain ⟨y,hy⟩ := refine_residue (a:=a) r.val u (by simpa using hc.1)
        obtain ⟨x,hx⟩ := refine_residue (a:=a) (b*r.val) v (by simpa using hc.2)
        exact ⟨(x,y),Prod.ext hy hx⟩
      · rfl
  apply (hasSum_sum (s:=univ) (fun r _ => hsum r)).congr_fun
  rintro ⟨u,v⟩
  dsimp only [cls,admitted]
  rw [sum_eq_single (u:ZMod a)]
  · by_cases h : (v:ZMod a)=(b:ZMod a)*(u:ZMod a) <;> simp [h]
  · intro s _ h; simp [Ne.symm h]
  · simp
end
end TunnellIdealTheta
end

/- TunnellIdealThetaExpansion -/
section
namespace TunnellIdealThetaExpansion
open TunnellIdealGenerators TunnellIdealHNF TunnellIdealTheta TunnellClassThetaCount
open TunnellShell TunnellToricClass TunnellToric Complex
open scoped Classical
noncomputable section
variable {n : ℕ}
def normTerm (I : Ideal (R n)) (z : ℂ) (x : I) :=
  Complex.exp (2*Real.pi*Complex.I*z*((x.val.norm:ℤ):ℂ)/normI I)
lemma admit_iff (s : Data n) (u : ℤ×ℤ) :
    admitted s.a (s.b:ℤ) u ↔ (s.a:ℤ)∣u.2-s.b*u.1 := by
  unfold admitted
  rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub,dvd_sub_comm]
def point (s : Data n) (u : ℤ×ℤ) : R n := ⟨(s.c:ℤ)*u.2,(s.c:ℤ)*u.1⟩
lemma point_mem (s : Data n) {u : ℤ×ℤ} (hu : admitted s.a (s.b:ℤ) u) : point s u∈ideal s := by
  obtain ⟨t,ht⟩ := (admit_iff s u).mp hu
  refine (mem_ideal s _).mpr ⟨⟨u.1,rfl⟩,⟨t,?_⟩⟩
  dsimp only [point]; linear_combination s.c*ht
def pointEquiv (s : Data n) : {u : ℤ×ℤ // admitted s.a (s.b:ℤ) u} ≃ ideal s := by
  let f (u : {u : ℤ×ℤ // admitted s.a (s.b:ℤ) u}) : ideal s := ⟨point s u.val,point_mem s u.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b e
    have e₁ := congrArg (fun t : ideal s => t.val.re) e
    have e₂ := congrArg (fun t : ideal s => t.val.im) e
    have hc : (s.c:ℤ)≠0 := by exact_mod_cast s.pos_c.ne'
    exact Subtype.ext (Prod.ext (mul_left_cancel₀ hc e₂) (mul_left_cancel₀ hc e₁))
  · rintro ⟨x,hx⟩
    obtain ⟨u,v,e⟩ := basis_expansion s hx
    refine ⟨⟨(v,s.a*u+s.b*v),(admit_iff s _).mpr ⟨u,by dsimp only; ring⟩⟩,Subtype.ext ?_⟩
    exact e.symm
lemma point_term (s : Data n) (z : ℂ) (u : {u : ℤ×ℤ // admitted s.a (s.b:ℤ) u}) :
    normTerm (ideal s) z (pointEquiv s u)=term n s.a z u.val := by
  have hc : (s.c:ℂ)≠0 := by exact_mod_cast s.pos_c.ne'
  have ha : (s.a:ℂ)≠0 := by exact_mod_cast s.pos_a.ne'
  rw [normTerm,term,normI,quotient_card]
  change Complex.exp (_ * (((s.c:ℤ)*u.val.2*((s.c:ℤ)*u.val.2) - -(n:ℤ)*((s.c:ℤ)*u.val.1)*((s.c:ℤ)*u.val.1):ℤ) : ℂ)/ _) = _
  congr 1
  push_cast
  field_simp
  ring
theorem hnf_hasSum (s : Data n) (hn : 0<n) {z : ℂ} (hz : 0<z.im) :
    letI : NeZero s.a := ⟨s.pos_a.ne'⟩
    HasSum (normTerm (ideal s) z) (theta n s.a s.b z) := by
  letI : NeZero s.a := ⟨s.pos_a.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  have h := theta_hasSum n s.a (s.b:ℤ) hz
  apply (pointEquiv s).hasSum_iff.mp
  apply HasSum.congr_fun _ (fun u => point_term s z u)
  apply (hasSum_subtype_iff_indicator (f:=term n s.a z) (s:={u : ℤ×ℤ | admitted s.a (s.b:ℤ) u})).mpr
  exact h
def valence {I : Ideal (R n)} (x : I) := x.val.norm.toNat/normI I
lemma norm_valence (hn : Squarefree n) (h2 : n%8=3) {I : Ideal (R n)} (hI : IsInv I) (x : I) :
    x.val.norm.toNat=valence x*normI I := by
  have hpos := normI_positive (by omega) I hI.1
  by_cases hx : x.val=0
  · simp [valence,hx,Zsqrtd.norm_zero]
  · have he := divide_mul hn h2 hI x.property
    have hB : IsInv (divide I x.val) := isInv_of_mul_principal hn h2 hx he
    have eq : x.val.norm.toNat=normI (divide I x.val)*normI I := by
      rw [←normI_principal hn h2 hx,←he,normI_mul hn h2 hB hI]
    simp [valence,eq,Nat.mul_div_cancel _ hpos]
end
end TunnellIdealThetaExpansion
end

/- TunnellClassThetaExpansion -/
section
namespace TunnellClassThetaExpansion
open TunnellIdealGenerators TunnellIdealHNF TunnellIdealTheta TunnellClassThetaCount TunnellIdealThetaExpansion
open TunnellShell TunnellToricClass TunnellToric Complex
open scoped Classical
noncomputable section
variable {n : ℕ} {I : Ideal (R n)} (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I)
def thetaI (I : Ideal (R n)) (z : ℂ) : ℂ := ∑' x : I, normTerm I z x
lemma thetaI_hasSum (hn' : 0<n) (hI : IsInv I) {z : ℂ} (hz : 0<z.im) :
    HasSum (normTerm I z) (thetaI I z) := by
  obtain ⟨s,rfl⟩ := normal_form hn' hI.1
  exact (hnf_hasSum s hn' hz).summable.hasSum
include hn h2 hI in
lemma valence_zero (x : I) : valence x=0 ↔ x.val=0 := by
  constructor
  · intro h; by_contra e
    have eq := norm_valence hn h2 hI x
    rw [h,zero_mul] at eq
    have H := positive_norm (by omega) e
    omega
  · intro h; simp [valence,h,Zsqrtd.norm_zero]
def finiteRep (m : ℕ) (hm : 0 < m) {v : Triple} (hv : v∈shell n) : Finite (Representations I m) := by
  have := finite_invIdeals (n:=n) (by omega) hm
  exact Finite.of_equiv _ (repEquiv hn h2 hv hI)
def fiberRep {m : ℕ} (hm : 0 < m) : {x : I // valence x=m} ≃ Representations I m where
  toFun u := ⟨u.val.val,u.val.property,fun e => hm.ne' (u.property.symm.trans ((valence_zero hn h2 hI _).mpr e)),
    (norm_valence hn h2 hI u.val).trans (by rw [u.property])⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,by
    change x.val.norm.toNat/normI I=m
    rw [x.property.2.2,Nat.mul_div_cancel _ (normI_positive (by omega) I hI.1)]⟩
  left_inv _ := rfl
  right_inv _ := rfl
def fiberZero : {x : I // valence x=0} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨0,(valence_zero hn h2 hI _).mpr rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (((valence_zero hn h2 hI x.val).mp x.property).symm))
  right_inv _ := rfl
def thetaCoeff (I : Ideal (R n)) (m : ℕ) := if m=0 then 1 else Nat.card (Representations I m)
include hn h2 hI in
lemma normTerm_fiber {m : ℕ} {z : ℂ} (x : {x : I // valence x=m}) :
    normTerm I z x.val = (Function.Periodic.qParam 1 z)^m := by
  have H := norm_valence hn h2 hI x.val
  rw [x.property] at H
  have e : x.val.val.norm=(m:ℤ)*normI I := by
    have H' : (x.val.val.norm.toNat:ℤ)=(m:ℤ)*normI I := by exact_mod_cast H
    rwa [Int.toNat_of_nonneg (Zsqrtd.norm_nonneg (by omega) _)] at H'
  have hN : (normI I:ℂ)≠0 := by exact_mod_cast (normI_positive (by omega) I hI.1).ne'
  rw [normTerm,e,Function.Periodic.qParam,←Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp <;> ring
include hn h2 hI in
theorem thetaI_expansion {v : Triple} (hv : v∈shell n) {z : ℂ} (hz : 0<z.im) :
    HasSum (fun m : ℕ => (thetaCoeff I m:ℂ)*(Function.Periodic.qParam 1 z)^m) (thetaI I z) := by
  have H := ((Equiv.sigmaFiberEquiv (@valence n I)).hasSum_iff).mpr (thetaI_hasSum (by omega) hI hz)
  apply H.sigma
  intro m
  let F := {x : I // valence x=m}
  have Hf : Finite F := by
    by_cases hm : m=0
    · subst m; exact Finite.of_equiv Unit (fiberZero hn h2 hI).symm
    · letI := finiteRep hn h2 hI m (Nat.pos_of_ne_zero hm) hv
      exact Finite.of_equiv _ (fiberRep hn h2 hI (Nat.pos_of_ne_zero hm)).symm
  letI := Fintype.ofFinite F
  have hc : Nat.card F=thetaCoeff I m := by
    by_cases hm : m=0
    · subst m; rw [Nat.card_congr (fiberZero hn h2 hI)]; simp [thetaCoeff]
    · simpa [thetaCoeff,hm] using Nat.card_congr (fiberRep hn h2 hI (Nat.pos_of_ne_zero hm))
  have hfin := hasSum_fintype (fun _ : F => (Function.Periodic.qParam 1 z)^m)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,hc] at hfin
  exact hfin.congr_fun (fun x => normTerm_fiber hn h2 hI x)
end
end TunnellClassThetaExpansion
end

/- TunnellInvertibleTheta -/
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

/- TunnellFullClassTheta -/
section
namespace TunnellFullClassTheta
open TunnellShell TunnellToricClass TunnellToric TunnellClassThetaCount TunnellClassThetaExpansion
open TunnellRankin TunnellIdealHNF Complex Finset
open scoped Classical UpperHalfPlane
noncomputable section
variable {n : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n)
def classFintype : Fintype (ProperIdealClass v) := Fintype.ofEquiv ↥(representatives n) (idealEquiv hn h2 hv).symm
def full (z : ℍ) : ℂ := by
  letI := classFintype hn h2 hv
  exact ∑ c : ProperIdealClass v, thetaI (liftClass hv c) z
theorem full_expansion (z : ℍ) : letI := classFintype hn h2 hv
    full hn h2 hv z= (Fintype.card (ProperIdealClass v):ℂ)+2*TunnellRankin.theta n z := by
  classical
  letI := classFintype hn h2 hv
  let q := Function.Periodic.qParam 1 (z:ℂ)
  let h : ℂ := Fintype.card (ProperIdealClass v)
  have H := hasSum_sum (s:=univ) (fun (c : ProperIdealClass v) _ => thetaI_expansion hn h2 (lift_ne_bot hn h2 hv c) hv z.im_pos)
  have H' : HasSum (fun m : ℕ => (if m=0 then h else 2*(invCoeff n m:ℂ))*q^m) (full hn h2 hv z) := by
    apply H.congr_fun
    intro m
    change (if m=0 then h else 2*(invCoeff n m:ℂ))*q^m = ∑ c : ProperIdealClass v, (thetaCoeff (liftClass hv c) m:ℂ)*q^m
    rw [←sum_mul]; congr 1
    by_cases hm : m=0
    · subst m; simp [h,thetaCoeff]
    · rw [if_neg hm,invCoeff,←inv_ideal_count hn h2 (Nat.pos_of_ne_zero hm)]
      simp only [thetaCoeff,hm,if_false,←Nat.cast_sum,Int.cast_natCast]
      exact_mod_cast (total_count hn h2 hv (Nat.pos_of_ne_zero hm)).symm
  have h0 : HasSum (fun m : ℕ => if m=0 then h else 0) h := by simpa using (hasSum_ite_eq (0:ℕ) h)
  have A : HasSum (fun m : ℕ => 2*((invCoeff n m:ℂ)*q^m)) (full hn h2 hv z-h) := by
    apply (H'.sub h0).congr_fun
    intro m; by_cases hm : m=0
    · subst m; simp [invCoeff_zero]
    · simp [hm,mul_assoc]
  have e := A.tsum_eq
  rw [tsum_mul_left] at e
  change 2*TunnellRankin.theta n z=full hn h2 hv z-h at e
  change _=h+_
  linear_combination -e
end
end TunnellFullClassTheta
end

/- TunnellFrameNorm -/
section
namespace TunnellFrameNorm
open TunnellIdealHNF TunnellHurwitz TunnellToricClass TunnellShell TunnellEmbeddedIdeals TunnellToricLocal
open TunnellIdealThetaExpansion
noncomputable section
lemma norm_embed {n : ℕ} {v : Triple} (hv : v∈shell n) (x : R n) :
    Quaternion.normSq (embed n v hv x)=(x.norm:ℚ) := by
  have H := (TunnellShell.mem_shell.mp hv).1
  have h : (v.1:ℚ)^2+v.2.1^2+v.2.2^2=(n:ℚ) := by exact_mod_cast H
  rw [Quaternion.normSq_def']
  change (x.re:ℚ)^2+((x.im:ℚ)*v.1)^2+((x.im:ℚ)*v.2.1)^2+((x.im:ℚ)*v.2.2)^2=((x.re*x.re- -(n:ℤ)*x.im*x.im:ℤ):ℚ)
  push_cast
  linear_combination (x.im:ℚ)^2*h
theorem frame_norm {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v w : Triple} (hv : v∈shell n) (hw : w∈shell n)
    {I : Ideal (R n)} (hI : IsInv I) {a : Q} (ha : a∈J w v) (e : image hv I=line a*J v w) :
    Quaternion.normSq a=(normI I:ℚ) := by
  obtain ⟨g,hg⟩ := norm_int ha.1
  have hgN : (g:ℤ)∣(normI I:ℤ) := by
    apply ideal_norm_gcd hn h2 hI
    intro x hx
    have hm : embed n v hv x∈line a*J v w := e ▸ ⟨x,hx,rfl⟩
    obtain ⟨q,hq,eq⟩ := Submodule.mem_span_singleton_mul.mp hm
    obtain ⟨k,hk⟩ := norm_int (show q∈J v w from hq).1
    have E := congrArg Quaternion.normSq eq
    rw [map_mul,hg,hk,norm_embed hv] at E
    exact ⟨k,by exact_mod_cast E.symm⟩
  have hNg : (normI I:ℤ)∣(g:ℤ) := by
    let S : Ideal ℤ := (Ideal.span {(normI I:ℤ)}).colon {(g:ℤ)}
    have hle : Ideal.span (norms v w)≤S := by
      apply Ideal.span_le.mpr
      rintro k ⟨q,hq,hk⟩
      obtain ⟨x,hx,eq⟩ := (mem_image hv).mp (e.symm ▸ Submodule.mem_span_singleton_mul.mpr ⟨q,hq,rfl⟩ : a*q∈image hv I)
      have E := congrArg Quaternion.normSq eq
      rw [norm_embed,map_mul,hg,hk] at E
      have hZ : x.norm=(g:ℤ)*k := by exact_mod_cast E
      have H := norm_valence hn h2 hI (⟨x,hx⟩:I)
      change x.norm.toNat=_ at H
      have hcast : x.norm=((valence (⟨x,hx⟩:I):ℕ):ℤ)*normI I := by
        rw [←Int.toNat_of_nonneg (Zsqrtd.norm_nonneg (by omega) x)]
        exact_mod_cast H
      apply Submodule.mem_colon_singleton.mpr
      apply Ideal.mem_span_singleton.mpr
      exact ⟨_,(mul_comm _ _).trans (hZ.symm.trans (hcast.trans (mul_comm _ _)))⟩
    rw [norm_ideal_top hn h2 v w hv hw] at hle
    have H : (1:ℤ)∈S := hle (Submodule.mem_top)
    have H' := Ideal.mem_span_singleton.mp (Submodule.mem_colon_singleton.mp H)
    simpa using H'
  rw [hg]
  exact_mod_cast Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hgN) (Int.natCast_dvd_natCast.mp hNg)
end
end TunnellFrameNorm
end

/- TunnellIntertwinerTheta -/
section
namespace TunnellIntertwinerTheta
open TunnellIdealHNF TunnellHurwitz TunnellToricClass TunnellShell TunnellEmbeddedIdeals TunnellToricLocal
open TunnellClassThetaExpansion TunnellIdealThetaExpansion TunnellClassThetaCount TunnellToric TunnellFrameNorm
open scoped Classical UpperHalfPlane
noncomputable section
variable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v w : Triple} (hv : v∈shell n) (hw : w∈shell n)
  {I : Ideal (R n)} (hI : IsInv I) {a : Q} (ha : a∈J w v) (h0 : a≠0) (e : image hv I=line a*J v w)
def frameEquiv : I ≃ J v w := by
  let f (x : I) : J v w := ⟨a⁻¹*(embed n v hv x.val),by
    have h : embed n v hv x.val∈line a*J v w := e ▸ ⟨_,x.property,rfl⟩
    obtain ⟨q,hq,he⟩ := Submodule.mem_span_singleton_mul.mp h
    rw [←he,←mul_assoc,inv_mul_cancel₀ h0,one_mul]; exact hq⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    exact Subtype.ext (embed_inj hn hv (mul_left_cancel₀ (inv_ne_zero h0) (congrArg Subtype.val h)))
  · rintro ⟨q,hq⟩
    obtain ⟨x,hx,ex⟩ := (mem_image hv).mp (e.symm ▸ Submodule.mem_span_singleton_mul.mpr ⟨q,hq,rfl⟩ : a*q∈image hv I)
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    change a⁻¹*(embed n v hv x)=q; rw [ex,←mul_assoc,inv_mul_cancel₀ h0,one_mul]
def jterm (z : ℂ) (q : Q) := Complex.exp (2*Real.pi*Complex.I*z*((Quaternion.normSq q:ℚ):ℂ))
def jtheta (v w : Triple) (z : ℂ) := ∑' q : J v w, jterm z q.val
include hn hv h2 hw hI ha h0 e in
theorem frame_theta (z : ℂ) : thetaI I z=jtheta v w z := by
  have hN := frame_norm hn h2 hv hw hI ha e
  have hN' : (normI I:ℂ)≠0 := by exact_mod_cast (normI_positive (by omega) I hI.1).ne'
  let E := frameEquiv hn hv h0 e
  rw [jtheta,←E.tsum_eq (fun q => jterm z q.val),thetaI]
  apply tsum_congr
  intro x
  have he : a*(E x).val=embed n v hv x.val := by
    change a*(a⁻¹*_)=_; rw [←mul_assoc,mul_inv_cancel₀ h0,one_mul]
  have hnorm := congrArg Quaternion.normSq he
  rw [map_mul,norm_embed hv,hN] at hnorm
  have hh : (normI I:ℂ)*((Quaternion.normSq (E x).val:ℚ):ℂ)=(x.val.norm:ℂ) := by exact_mod_cast hnorm
  rw [normTerm,jterm,←hh]; congr 1; field_simp
lemma conj_norm {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {I : Ideal (R n)} (hI : IsInv I) :
    normI (conjugate I)=normI I := normI_conjugate hn h2 hI
def conjEquiv (I : Ideal (R n)) : (conjugate I) ≃ I where
  toFun x := ⟨star x.val,x.property⟩
  invFun x := ⟨star x.val,conj_mem _ x.property⟩
  left_inv x := Subtype.ext (star_star _)
  right_inv x := Subtype.ext (star_star _)
include hn h2 hI in
lemma conj_theta (z : ℂ) : thetaI (conjugate I) z=thetaI I z := by
  rw [thetaI,thetaI,←(conjEquiv I).tsum_eq (normTerm I z)]
  apply tsum_congr
  intro x
  simp only [normTerm,conj_norm hn h2 hI,conjEquiv,Equiv.coe_fn_mk,Zsqrtd.norm_conj]
theorem full_by_embeddings {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) (z : ℍ) :
    TunnellFullClassTheta.full hn h2 hv z=∑ w : ↥(representatives n), jtheta v w.val z := by
  letI := TunnellFullClassTheta.classFintype hn h2 hv
  let E := idealEquiv hn h2 hv
  rw [TunnellFullClassTheta.full,← E.sum_comp (fun w => jtheta v w.val z)]
  apply Finset.sum_congr rfl
  intro c _
  have hc : E c=representative hn h2 hv c.out := by
    conv_lhs => rw [←Quotient.out_eq c]
    rfl
  rw [hc,liftClass,conj_theta hn h2 (preimage_inv hn h2 hv c.out)]
  obtain ⟨a,ha,h0,e⟩ := representative_frame hn h2 hv c.out
  exact frame_theta hn h2 hv (Finset.mem_filter.mp (representative hn h2 hv c.out).property).1 (preimage_inv hn h2 hv c.out) ha h0
    ((image_preimage hn h2 hv c.out).trans e) z
end
end TunnellIntertwinerTheta
end

/- TunnellCMGluing -/
section
namespace TunnellCMGluing
open TunnellHurwitz TunnellToricClass TunnellShell
abbrev R (v : Triple) := J v v
def anti (v : Triple) : Lattice :=
  LinearMap.ker ((AddMonoidHom.mulLeft ((TunnellHurwitz.pure) v)).toIntLinearMap+(AddMonoidHom.mulRight ((TunnellHurwitz.pure) v)).toIntLinearMap)
lemma mem_anti {v : Triple} {a : Q} : a∈anti v ↔ (TunnellHurwitz.pure) v*a= -(a*(TunnellHurwitz.pure) v) := add_eq_zero_iff_eq_neg
lemma C_anti (v : Triple) : C v*anti v ≤ anti v := by
  apply Submodule.mul_le.mpr; intro a ha b hb; apply mem_anti.mpr
  rw [←mul_assoc,mem_C.mp ha,mul_assoc,mem_anti.mp hb,mul_neg,mul_assoc]
lemma anti_C (v : Triple) : anti v*C v ≤ anti v := by
  apply Submodule.mul_le.mpr; intro a ha b hb; apply mem_anti.mpr
  rw [←mul_assoc,mem_anti.mp ha,neg_mul,mul_assoc,mem_C.mp hb,mul_assoc]
lemma ROR (v : Triple) : R v*O*R v≤O := by
  have hr : R v≤O := fun _ h => h.1
  calc R v*O*R v ≤ O*O*O := mul_le_mul' (mul_le_mul_left hr _) hr
       _ = O := by rw [mul_O,mul_O]
 

lemma transport {v : Triple} {A A' B B' W : Lattice}
    (hA : A≤C v) (hA' : A'≤C v) (hB : B≤C v) (hB' : B'≤C v)
    (h₁ : A*A'=R v) (h₂ : A'*A=R v) (h₃ : B*B'=R v) (h₄ : B'*B=R v)
    (hLW : C v*W≤W) (hWR : W*C v≤W) :
    A*O*B ⊓ W=A*(O ⊓ W)*B := by
  let D := A*O*B ⊓ W
  have hU (X Y : Lattice) (hX : X≤C v) (hY : Y≤C v) (P : Lattice) (hP : P≤W) : X*P*Y≤W :=
    (mul_le_mul' ((mul_le_mul' hX hP).trans hLW) hY).trans hWR
  have hT : A'*D*B'≤O ⊓ W := by
    refine le_inf ?_ (hU _ _ hA' hB' D inf_le_right)
    calc A'*D*B' ≤ A'*(A*O*B)*B' := mul_le_mul_left (mul_le_mul_right inf_le_left _) _
         _ = (A'*A)*O*(B*B') := by simp only [mul_assoc]
         _ ≤ O := by rw [h₂,h₃]; exact ROR v
  have hR : (1:Lattice)≤R v := Submodule.one_le.mpr (one_J v)
  apply le_antisymm
  · calc D = 1*D*1 := by rw [one_mul,mul_one]
         _ ≤ R v*D*R v := mul_le_mul' (mul_le_mul_left hR _) hR
         _ = A*(A'*D*B')*B := by calc R v*D*R v=(A*A')*D*(B'*B) := congrArg₂ (·*·) (congrArg (·*D) h₁.symm) h₄.symm
                       _=_ := by simp only [mul_assoc]
         _ ≤ A*(O ⊓ W)*B := mul_le_mul_left (mul_le_mul_right hT _) _
  · exact le_inf (mul_le_mul_left (mul_le_mul_right inf_le_left _) _) (hU _ _ hA hB _ inf_le_right)
lemma anti_order (v : Triple) : O ⊓ anti v = J v (-v) := by
  have he : (TunnellHurwitz.pure) (-v)= -(TunnellHurwitz.pure) v := by apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg] <;> simp [TunnellHurwitz.pure]
  ext x
  simp only [Submodule.mem_inf,mem_anti,mem_J,he,neg_mul,neg_eq_iff_eq_neg]
lemma inter_components {v : Triple} {A A' B B' : Lattice}
    (hA : A≤C v) (hA' : A'≤C v) (hB : B≤C v) (hB' : B'≤C v)
    (h₁ : A*A'=R v) (h₂ : A'*A=R v) (h₃ : B*B'=R v) (h₄ : B'*B=R v) (hs : A*R v=A) :
    A*O*B ⊓ C v=A*B ∧ A*O*B ⊓ anti v=A*J v (-v)*B := by
  constructor
  · rw [transport hA hA' hB hB' h₁ h₂ h₃ h₄ (mul_C v) (mul_C v),order_commutant,hs]
  · rw [transport hA hA' hB hB' h₁ h₂ h₃ h₄ (C_anti v) (anti_C v),anti_order]
lemma integral_projectors {n : ℕ} {v : Triple} (hv : v∈shell n) {D : Lattice}
    (hD : R v*D*R v≤D) {x : Q} (hx : x∈D) :
    ∃ l∈D ⊓ C v, ∃ r∈D ⊓ anti v, ((2*n:ℕ):Q)*x=l+r := by
  let V := (TunnellHurwitz.pure) v
  have hV : V∈R v := ⟨pure_mem v,rfl⟩
  have ht : V*x*V∈D := hD (Submodule.mul_mem_mul (Submodule.mul_mem_mul hV hx) hV)
  have hnx : (n:Q)*x∈D := by simpa only [zsmul_eq_mul,Int.cast_natCast] using D.smul_mem (n:ℤ) hx
  have hsq : V*V= -(n:Q) := pure_square hv
  have L : V*(V*x*V)= -((n:Q)*x*V) := by rw [←mul_assoc,←mul_assoc,hsq,neg_mul,neg_mul]
  have R : (V*x*V)*V= -((n:Q)*V*x) := by rw [mul_assoc (V*x),hsq,mul_neg,←Nat.cast_comm n (V*x),←mul_assoc]
  have hl : V*((n:Q)*x)=(n:Q)*V*x := by rw [←mul_assoc,Nat.commute_cast]
  refine ⟨(n:Q)*x-V*x*V,⟨D.sub_mem hnx ht,mem_C.mpr ?_⟩,(n:Q)*x+V*x*V,⟨D.add_mem hnx ht,mem_anti.mpr ?_⟩,?_⟩
  · change V*(_-_) = (_-_)*V; rw [mul_sub,sub_mul,L,R,hl]; abel
  · change V*(_+_) = -(( _+_)*V); rw [mul_add,add_mul,L,R,hl]; abel
  · push_cast; noncomm_ring
end TunnellCMGluing
end
