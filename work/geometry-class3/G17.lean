import OMADev.Geo3.G16

/- TunnellTwoProjection -/
section
namespace TunnellTwoProjection
open TunnellHurwitz TunnellToricClass TunnellShell TunnellToricLocal TunnellReferenceGenus TunnellPairComponents
noncomputable section
def filt (n : ℕ) (v w : Triple) (q : Q) := (n:Q)*q+(TunnellHurwitz.pure) w*q*(TunnellHurwitz.pure) v
/-- The gluing condition: n·q is an intertwiner plus twice an element of the anti-part. -/
def admits (n : ℕ) (v w : Triple) (q : Q) := ∃ x∈J v w, ∃ y∈Ja v w, (n:Q)*q=x+2*y
lemma filt_left {n : ℕ} {v w : Triple} (hw : w∈shell n) (q : Q) :
    (TunnellHurwitz.pure) w*filt n v w q=(n:Q)*((TunnellHurwitz.pure) w*q-q*(TunnellHurwitz.pure) v) := by
  have h₁ : (TunnellHurwitz.pure) w*((n:Q)*q)=(n:Q)*((TunnellHurwitz.pure) w*q) := by rw [←mul_assoc,Nat.commute_cast,mul_assoc]
  have h₂ : (TunnellHurwitz.pure) w*((TunnellHurwitz.pure) w*q*(TunnellHurwitz.pure) v)= -(n:Q)*q*(TunnellHurwitz.pure) v := by rw [←mul_assoc,←mul_assoc,pure_square hw]
  rw [filt,mul_add,h₁,h₂]; noncomm_ring
lemma filt_anti {n : ℕ} {v w : Triple} (hv : v∈shell n) (hw : w∈shell n) (q : Q) :
    (TunnellHurwitz.pure) w*filt n v w q= -(filt n v w q*(TunnellHurwitz.pure) v) := by
  have h₃ : ((TunnellHurwitz.pure) w*q*(TunnellHurwitz.pure) v)*(TunnellHurwitz.pure) v = -((n:Q)*((TunnellHurwitz.pure) w*q)) := by
    rw [mul_assoc ((TunnellHurwitz.pure) w*q),pure_square hv,mul_neg,Nat.commute_cast]
  rw [filt_left hw,filt,add_mul,h₃]; noncomm_ring
lemma Ja_anti {v w : Triple} {y : Q} (hy : y∈Ja v w) :
    (TunnellHurwitz.pure) w*y= -(y*(TunnellHurwitz.pure) v) := by
  have h := (Ja_le v w hy).2
  rw [pure_neg,neg_mul] at h
  rw [←h,neg_neg]
theorem admits_iff {n : ℕ} {v w : Triple} (hv : v∈shell n) (hw : w∈shell n)
    (hd : 0<n) {q : Q} (hq : q∈O) : admits n v w q ↔ ∃ b∈Ja v w, filt n v w q=4*b := by
  have hdq : (n:Q)≠0 := by intro e; have H:=congrArg QuaternionAlgebra.re e; change (n:ℚ)=0 at H; exact hd.ne' (by exact_mod_cast H)
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    refine ⟨y,hy,mul_left_cancel₀ hdq ?_⟩
    have ey := Ja_anti hy
    have hd' (r : Q) : (n:Q)*r=r*n := Nat.cast_comm n r
    have hx' : ((TunnellHurwitz.pure) w*x)*(TunnellHurwitz.pure) v = -((n:Q)*x) := by
      rw [hx.2,mul_assoc,pure_square hv,mul_neg,Nat.commute_cast]
    have hy' : ((TunnellHurwitz.pure) w*y)*(TunnellHurwitz.pure) v = (n:Q)*y := by
      rw [ey,neg_mul,mul_assoc,pure_square hv,mul_neg,neg_neg,Nat.commute_cast]
    calc (n:Q)*filt n v w q=(n:Q)*((n:Q)*q)+(TunnellHurwitz.pure) w*((n:Q)*q)*(TunnellHurwitz.pure) v := by
           rw [filt,mul_add]; congr 1
           rw [←mul_assoc,←mul_assoc,hd' ((TunnellHurwitz.pure) w),mul_assoc, mul_assoc]; simp only [mul_assoc]
         _=(n:Q)*(4*y) := by rw [e]; noncomm_ring [hx',hy']
  · rintro ⟨b,hb,e⟩
    have h4 : (4:Q)≠0 := by intro he; have H:=congrArg QuaternionAlgebra.re he; change (4:ℚ)=0 at H; norm_num at H
    have hC (k : ℕ) (s t : Q) : s*((k:Q)*t)=(k:Q)*(s*t) := by rw [←mul_assoc,Nat.commute_cast,mul_assoc]
    have hc4 (s t : Q) : s*(4*t)=4*(s*t) := by noncomm_ring
    have hc2 (s t : Q) : s*(2*t)=2*(s*t) := by noncomm_ring
    have ha := Ja_anti hb
    have hbO : b∈O := (Ja_le v w hb).1
    have hF := filt_left hw (v:=v) q
    rw [e,hc4] at hF
    let x := (n:Q)*q-2*b
    have hx : x∈O := O.sub_mem (by simpa only [zsmul_eq_mul,Int.cast_natCast] using O.smul_mem (n:ℤ) hq) (by simpa only [zsmul_eq_mul,Int.cast_ofNat] using O.smul_mem (2:ℤ) hbO)
    refine ⟨x,⟨hx,?_⟩,b,hb,by dsimp [x]; abel⟩
    change (TunnellHurwitz.pure) w*((n:Q)*q-2*b)=((n:Q)*q-2*b)*(TunnellHurwitz.pure) v
    rw [mul_sub,sub_mul,hC,hc2,mul_assoc,mul_assoc]
    have h : (n:Q)*((TunnellHurwitz.pure) w*q)=4*((TunnellHurwitz.pure) w*b)+(n:Q)*(q*(TunnellHurwitz.pure) v) := by
      rw [hF]; noncomm_ring
    rw [h,ha]; noncomm_ring
end
end TunnellTwoProjection
end

/- TunnellOddGlueCoordinates -/
section
namespace TunnellOddGlueCoordinates
open TunnellOddDiscriminant
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def redPair (x : ℤ×ℤ) : (ZMod p)×(ZMod p) := (x.1,x.2)
def coord (A : ℤ) (x : ℤ×ℤ) : (ZMod p) := (x.2:(ZMod p))/(A:(ZMod p))
lemma coordinates {A B C n : ℤ} (hdet : A*C-B^2=n) (hn : (p:ℤ)∣n) (ha : (A:(ZMod p))≠0) (x : ℤ×ℤ)
    (hx : pairing (A:(ZMod p)) B C (redPair x)=0) :
    let r := coord (p:=p) A x
    ∃ u v : ℤ, x.1= -B*(r.val:ℤ)+(p:ℤ)*u ∧ x.2=A*(r.val:ℤ)+(p:ℤ)*v := by
  have h : (A:(ZMod p))*(C:(ZMod p))-(B:(ZMod p))^2=0 := by
    have e := congrArg (fun z:ℤ => (z:(ZMod p))) hdet; push_cast at e; rw [e]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
  obtain ⟨r,hr⟩ := (radical ha h (redPair x)).mp hx
  have he₂ := congrArg Prod.snd hr
  change (x.2:(ZMod p))=A*r at he₂
  have he : coord (p:=p) A x=r := by unfold coord; rw [he₂]; field_simp
  dsimp only; rw [he]
  have e₁ : ((-B*(r.val:ℤ):ℤ):(ZMod p))=x.1 := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact (congrArg Prod.fst hr).symm
  have e₂ : ((A*(r.val:ℤ):ℤ):(ZMod p))=x.2 := by push_cast; rw [ZMod.natCast_zmod_val]; exact he₂.symm
  obtain ⟨u,hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e₁
  obtain ⟨v,hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e₂
  exact ⟨u,v,by linarith,by linarith⟩
lemma residue {A B C n : ℤ} (hdet : A*C-B^2=n) (hn : (p:ℤ)∣n) (ha : (A:(ZMod p))≠0) (x : ℤ×ℤ)
    (hx : pairing (A:(ZMod p)) B C (redPair x)=0) :
    ∃ k : ℤ, quad A B C x=A*n*((coord (p:=p) A x).val:ℤ)^2+(p:ℤ)^2*k := by
  let r := (coord (p:=p) A x).val
  obtain ⟨u,v,eu,ev⟩ := coordinates hdet hn ha x hx
  change x.1= -B*(r:ℤ)+p*u at eu
  change x.2=A*(r:ℤ)+p*v at ev
  obtain ⟨m,hm⟩ := hn
  refine ⟨quad A B C (u,v)+2*m*r*v,?_⟩
  unfold quad; rw [eu,ev]; change _=A*n*(r:ℤ)^2+_
  linear_combination (A*(r:ℤ)^2+2*(p:ℤ)*r*v)*hdet+2*(p:ℤ)*r*v*hm
lemma square_condition {A B C D E G : ℤ} {n : ℕ} (hAC : A*C-B^2=n) (hDG : D*G-E^2=n)
    (hn : Squarefree n) (hp : p∣n) (hA : (A:(ZMod p))≠0) (hD : (D:(ZMod p))≠0) (x y : ℤ×ℤ)
    (hx : pairing (A:(ZMod p)) B C (redPair x)=0) (hy : pairing (D:(ZMod p)) E G (redPair y)=0)
    (hQ : (p:ℤ)^2 ∣ quad A B C x+8*quad D E G y) :
    (coord (p:=p) A x)^2=(-(8:(ZMod p))*D/A)*(coord (p:=p) D y)^2 := by
  obtain ⟨k,hk⟩ := residue hAC (by exact_mod_cast hp) hA x hx
  obtain ⟨l,hl⟩ := residue hDG (by exact_mod_cast hp) hD y hy
  obtain ⟨m,hm⟩ := hQ
  let r := (coord (p:=p) A x).val
  let s := (coord (p:=p) D y).val
  have en : (n:ℤ)=(p:ℤ)*(n/p:ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hp).symm
  have e : ((n/p:ℕ):ℤ)*(A*(r:ℤ)^2+8*D*(s:ℤ)^2)=(p:ℤ)*(m-k-8*l) := by
    apply mul_left_cancel₀ (a:=(p:ℤ)) (by exact_mod_cast (Fact.out:p.Prime).ne_zero)
    dsimp only [r,s]; rw [hk,hl,en] at hm; linear_combination hm
  have e' := congrArg (fun z:ℤ => (z:(ZMod p))) e
  simp only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_sub,Int.cast_pow,Int.cast_natCast] at e'; rw [ZMod.natCast_self,zero_mul] at e'
  dsimp only [r,s] at e'; rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at e'
  have h := (mul_eq_zero.mp e').resolve_left (quotient_nonzero hn hp)
  field_simp
  linear_combination h
lemma radical_of_values {A B C : ℤ} (a d : ℕ) (hd : d≠0) (h : p∣d) (hu : ((2*a:ℕ):(ZMod p))≠0)
    (x : ℤ×ℤ) (hr : ∀ y:ℤ×ℤ, (d:ℤ)^2∣(a:ℤ)*(quad A B C (x+(d:ℤ) • y)-quad A B C x)) :
    pairing (A:(ZMod p)) B C (redPair x)=0 := by
  have e₁ := hr (1,0)
  have e₂ := hr (0,1)
  obtain ⟨u,eu⟩ := e₁; obtain ⟨v,ev⟩ := e₂
  change (a:ℤ)*(A*(x.1+d*1)^2+2*B*(x.1+d*1)*(x.2+d*0)+C*(x.2+d*0)^2-quad A B C x)=_ at eu
  change (a:ℤ)*(A*(x.1+d*0)^2+2*B*(x.1+d*0)*(x.2+d*1)+C*(x.2+d*1)^2-quad A B C x)=_ at ev
  have ex : (2*a:ℤ)*(A*x.1+B*x.2)=(d:ℤ)*(u-a*A) := by
    apply mul_left_cancel₀ (a:=(d:ℤ)) (by exact_mod_cast hd); unfold quad at eu; linear_combination eu
  have ey : (2*a:ℤ)*(B*x.1+C*x.2)=(d:ℤ)*(v-a*C) := by
    apply mul_left_cancel₀ (a:=(d:ℤ)) (by exact_mod_cast hd); unfold quad at ev; linear_combination ev
  have ez := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have ef := congrArg (fun z:ℤ => (z:(ZMod p))) ex; have eg := congrArg (fun z:ℤ => (z:(ZMod p))) ey
  push_cast at hu ef eg; rw [ez,zero_mul] at ef eg
  exact Prod.ext ((mul_eq_zero.mp ef).resolve_left hu) ((mul_eq_zero.mp eg).resolve_left hu)
end
end TunnellOddGlueCoordinates
end

/- TunnellGlueMaximal -/
section
namespace TunnellGlueMaximal
open TunnellHurwitz TunnellToricClass TunnellShell TunnellToricLocal TunnellQuaternion TunnellPairComponents
open TunnellTwoProjection TunnellRamifiedSwitch TunnellIdealGluings TunnellReferenceGenus
noncomputable section
lemma middle_two {F : Type*} [Field F] {V W : M2 F} (hv : V≠0) (hw : W≠0) :
    ∃ X : M2 F, W*X*V≠0 := by
  classical
  obtain ⟨i,j,hij⟩ : ∃ i j, W i j≠0 := by by_contra! h; exact hw (Matrix.ext h)
  obtain ⟨k,l,hkl⟩ : ∃ k l, V k l≠0 := by by_contra! h; exact hv (Matrix.ext h)
  refine ⟨Matrix.single j k 1,fun he => ?_⟩
  have e := congrArg (fun M:M2 F => M i l) he
  have h : (W*(Matrix.single j k 1:M2 F)*V) i l=W i j*V k l := by
    rw [Matrix.mul_apply,Finset.sum_eq_single k]
    · rw [Matrix.mul_single_apply_same]; simp
    · intro a _ ha; rw [Matrix.mul_single_apply_of_ne 1 j k i a ha W]; simp
    · simp
  exact (mul_ne_zero hij hkl) (h.symm.trans e)
def pairL (s t : Triple) : Lattice := J s t ⊔ line 2*Ja s t
lemma middle_of_mem {n : ℕ} {s t : Triple} (hs : s∈shell n) {x : Q} (hx : x∈pairL s t) :
    ∃ y∈O, (TunnellHurwitz.pure) t*x*(TunnellHurwitz.pure) s=(n:Q)*y := by
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_span_singleton_mul.mp hz
  have he : (TunnellHurwitz.pure) t*v= -(v*(TunnellHurwitz.pure) s) := Ja_anti hv
  have hv : v∈J s (-t) := Ja_le s t hv
  have e₁ : (TunnellHurwitz.pure) t*u*(TunnellHurwitz.pure) s= -(n:Q)*u := by rw [hu.2,mul_assoc,pure_square hs,mul_neg,←Nat.cast_comm n u,neg_mul]
  have e₂ : (TunnellHurwitz.pure) t*v*(TunnellHurwitz.pure) s=(n:Q)*v := by rw [he,neg_mul,mul_assoc,pure_square hs,mul_neg,neg_neg,←Nat.cast_comm n v]
  have hz : 2*v∈O := by simpa only [zsmul_eq_mul,Int.cast_ofNat] using O.smul_mem (2:ℤ) hv.1
  refine ⟨-u+2*v,O.add_mem (O.neg_mem hu.1) hz,?_⟩
  calc _=(TunnellHurwitz.pure) t*u*(TunnellHurwitz.pure) s+2*((TunnellHurwitz.pure) t*v*(TunnellHurwitz.pure) s) := by noncomm_ring
       _=_ := by rw [e₁,e₂]; noncomm_ring
lemma reduction_forces {p b n : ℕ} [Fact p.Prime] (hp2 : p≠2) (hb : ¬p∣b) (hp : p∣n) {x : Quaternion ℤ}
    (y : Q) (hy : y∈O) (e : (b:Q)*rat x=(n:Q)*y) : red p x=0 := by
  obtain ⟨z,ez⟩ := double_rat hy
  have he : rat (((2*b:ℕ):ℤ) • x)=rat ((n:ℤ) • z) := by
    rw [rat_smul,rat_smul,←ez]; push_cast
    calc _=2*((b:Q)*rat x) := by noncomm_ring
         _=_ := by rw [e]; noncomm_ring
  have hh := congrArg (red p) (rat_injective he); rw [red_smul,red_smul] at hh; push_cast at hh
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hp,zero_smul] at hh
  have h2 : (2:ZMod p)≠0 := by intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out:p.Prime) Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  exact (smul_eq_zero.mp hh).resolve_left (mul_ne_zero h2 ((ZMod.natCast_eq_zero_iff _ _).not.mpr hb))
theorem nonzero {n p : ℕ} [Fact p.Prime] (hp : p∣n) (hp2 : p≠2) (hn : Squarefree n) (hd : 0<n)
    {s t : Triple} (hs : s∈shell n) (ht : t∈shell n) :
    ∃ q∈O, admits n s t q ∧ ((n/p:ℕ):Q)*q∉pairL s t := by
  let M := localModel hp2
  obtain ⟨X,hX⟩ := middle_two (residue_nonzero M hn hs) (residue_nonzero M hn ht)
  let z := lift p (M.f.symm X)
  let m := TunnellQuaternion.pure t*z*TunnellQuaternion.pure s
  have hm : red p m≠0 := by
    intro he; apply hX; rw [←residue_surj M X,←map_mul,←map_mul,residue_zero]; exact he
  have hz : rat z∈O := integer_coords _ _ _ _
  have h8 : 8*rat z∈O := by simpa only [zsmul_eq_mul,Int.cast_ofNat] using O.smul_mem (8:ℤ) hz
  refine ⟨8*rat z,h8,(admits_iff hs ht hd h8).mpr ?_,?_⟩
  · have hf : filt n s t (rat z)∈J s (-t) := by
      refine ⟨O.add_mem ?_ (order.mul_mem (order.mul_mem (pure_mem t) hz) (pure_mem s)),?_⟩
      · simpa only [zsmul_eq_mul,Int.cast_natCast] using O.smul_mem (n:ℤ) hz
      · rw [pure_neg,neg_mul,filt_anti hs ht,neg_neg]
    refine ⟨2*filt n s t (rat z),two_anti hf,?_⟩
    unfold filt; noncomm_ring
  · intro he
    obtain ⟨y,hy,ey⟩ := middle_of_mem hs he
    have H : (((n/p)*8:ℕ):Q)*rat m=(n:Q)*y := by
      rw [←ey]; simp only [Nat.cast_mul,Nat.cast_ofNat,m,rat_mul]
      change ((n/p:ℕ):Q)*8*((TunnellHurwitz.pure) t*rat z*(TunnellHurwitz.pure) s)=(TunnellHurwitz.pure) t*(((n/p:ℕ):Q)*(8*rat z))*(TunnellHurwitz.pure) s
      rw [←mul_assoc ((TunnellHurwitz.pure) t) ((n/p:ℕ):Q),←Nat.cast_comm (n/p) ((TunnellHurwitz.pure) t)]
      noncomm_ring
    apply hm (reduction_forces hp2 (fun h => ?_) hp y hy H)
    rcases (Fact.out:p.Prime).dvd_mul.mp h with e|e
    · exact TunnellOddDiscriminant.quotient_nonzero hn hp ((ZMod.natCast_eq_zero_iff _ _).mpr e)
    · have he := (Fact.out:p.Prime).dvd_of_dvd_pow (n:=3) (show p∣2^3 from e)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out:p.Prime) Nat.prime_two).mp he)
end
end TunnellGlueMaximal
end

/- TunnellIdealFormBasis -/
section
namespace TunnellIdealFormBasis
open TunnellIdealHNF TunnellOddDiscriminant TunnellIdealThetaExpansion TunnellGenusCharacter
noncomputable section
variable {n p : ℕ}
def basisPoint (s : Data n) (x : ℤ×ℤ) : R n := ⟨s.c*(s.a*x.1+s.b*x.2),s.c*x.2⟩
lemma basis_mem (s : Data n) (x : ℤ×ℤ) : basisPoint s x∈ideal s := by
  apply (mem_ideal _ _).mpr
  exact ⟨⟨x.2,rfl⟩,⟨x.1,by dsimp [basisPoint]; ring⟩⟩
def basisHom (s : Data n) : (ℤ×ℤ) →+ ideal s where
  toFun x := ⟨basisPoint s x,basis_mem s x⟩
  map_zero' := Subtype.ext (Zsqrtd.ext (by simp [basisPoint]) (by simp [basisPoint]))
  map_add' x y := by apply Subtype.ext; apply Zsqrtd.ext <;> dsimp [basisPoint] <;> ring
def basis (s : Data n) : (ℤ×ℤ) ≃+ ideal s := by
  apply AddEquiv.ofBijective (basisHom s)
  refine ⟨?_,?_⟩
  · intro x y e
    have ex := congrArg (fun w : ideal s => w.val.re) e
    have ey := congrArg (fun w : ideal s => w.val.im) e
    change (s.c:ℤ)*(s.a*x.1+s.b*x.2)=s.c*(s.a*y.1+s.b*y.2) at ex
    change (s.c:ℤ)*x.2=s.c*y.2 at ey
    have hc : (s.c:ℤ)≠0 := by exact_mod_cast s.pos_c.ne'
    have ha : (s.a:ℤ)≠0 := by exact_mod_cast s.pos_a.ne'
    have hy := mul_left_cancel₀ hc ey
    rw [hy] at ex
    exact Prod.ext (mul_left_cancel₀ ha (add_right_cancel (mul_left_cancel₀ hc ex))) hy
  · rintro ⟨x,hx⟩; obtain ⟨u,v,e⟩ := basis_expansion s hx; exact ⟨(u,v),Subtype.ext e.symm⟩
lemma basis_norm (s : Data n) (C : ℤ) (hC : (s.b:ℤ)^2+n=s.a*C) (x : ℤ×ℤ) :
    (basis s x).val.norm=(normI (ideal s):ℤ)*quad (s.a:ℤ) s.b C x := by
  rw [normI,quotient_card]; change (s.c:ℤ)*(s.a*x.1+s.b*x.2)*(s.c*(s.a*x.1+s.b*x.2))- -(n:ℤ)*(s.c*x.2)*(s.c*x.2)=_
  unfold quad; push_cast; linear_combination (s.c:ℤ)^2*x.2^2*hC
structure LocalBasis (p : ℕ) [Fact p.Prime] (I : Ideal (R n)) where
  A : ℤ
  B : ℤ
  C : ℤ
  det : A*C-B^2=n
  unit : (A:ZMod p)≠0
  basis : (ℤ×ℤ) ≃+ I
  norm : ∀ x, (basis x).val.norm=(normI I:ℤ)*quad A B C x
variable [Fact p.Prime]
end
end TunnellIdealFormBasis
end

/- TunnellBinaryPairModel -/
section
namespace TunnellBinaryPairModel
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellEmbeddedIdeals
open TunnellIdealHNF TunnellPairComponents TunnellCMGluing TunnellSwitchComponents TunnellIdealGluings
open TunnellFrameNorm TunnellIntertwinerTheta TunnellReferenceGenus
noncomputable section
lemma pure_nonzero {n : ℕ} (hn : n≠0) {v : Triple} (hv : v∈shell n) : (TunnellHurwitz.pure) v≠0 := by
  intro e; have h := pure_square hv; rw [e,zero_mul] at h
  exact TunnellRamifiedSwitch.nat_nonzero hn (neg_eq_zero.mp h.symm)
lemma re_comm (x y : Q) : (x*y).re=(y*x).re := by rw [Quaternion.re_mul,Quaternion.re_mul]; ring
lemma anti_re {n : ℕ} (hn : n≠0) {v : Triple} (hv : v∈shell n) {x : Q} (hx : x∈anti v) : x.re=0 := by
  have hu := pure_nonzero hn hv
  have H : (TunnellHurwitz.pure) v*x*((TunnellHurwitz.pure) v)⁻¹= -x := by rw [mem_anti.mp hx,neg_mul,mul_assoc,mul_inv_cancel₀ hu,mul_one]
  have e := congrArg QuaternionAlgebra.re H
  rw [re_comm,←mul_assoc,inv_mul_cancel₀ hu,one_mul,Quaternion.re_neg] at e
  linarith
lemma anti_star {v : Triple} {y : Q} (hy : y∈anti v) : star y∈anti v := by
  have h := congrArg star (mem_anti.mp hy)
  simp only [star_mul,pure_star,star_neg,mul_neg,neg_mul,neg_neg] at h
  exact mem_anti.mpr h.symm
lemma orthogonal {n : ℕ} (hn : n≠0) {v : Triple} (hv : v∈shell n) {x y : Q} (hx : x∈C v) (hy : y∈anti v) :
    Quaternion.normSq (x+y)=Quaternion.normSq x+Quaternion.normSq y := by
  rw [Quaternion.normSq_add,anti_re hn hv ((C_anti v) (Submodule.mul_mem_mul hx (anti_star hy))),mul_zero,add_zero]
lemma disjoint {n : ℕ} (hn : n≠0) {v : Triple} (hv : v∈shell n) : Disjoint (C v) (anti v) := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  have e := (mem_C.mp hx).symm.trans (mem_anti.mp hy)
  have e' : (2:Q)*(x*(TunnellHurwitz.pure) v)=0 := by rw [two_mul,add_eq_zero_iff_eq_neg]; exact e
  have h₂ : (2:Q)≠0 := TunnellRamifiedSwitch.nat_nonzero (a:=2) (by decide)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e').resolve_left h₂)).resolve_right (pure_nonzero hn hv)
variable {n : ℕ} {v : Triple} (hv : v∈shell n)
def plusI (B A : Ideal (TunnellIdealHNF.R n)) := B*conjugate A
def minusI (B A C₀ : Ideal (TunnellIdealHNF.R n)) := conjugate B*C₀*conjugate A
def eval (u : Q) (I J : Ideal (TunnellIdealHNF.R n)) : (I×J) →+ Q where
  toFun x := embed n v hv x.1.val+2*(u⁻¹*embed n v hv x.2.val)
  map_zero' := by simp
  map_add' x y := by change embed n v hv (_+_)+2*(u⁻¹*embed n v hv (_+_))=_; rw [map_add,map_add,mul_add,mul_add]; abel
lemma scale_anti {u : Q} (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (hu0 : u≠0) {q : Q} (hq : q∈C v) :
    u⁻¹*q∈anti v := by
  apply mem_anti.mpr
  apply mul_left_cancel₀ hu0
  have he : u*(TunnellHurwitz.pure) v= -((TunnellHurwitz.pure) v*u) := by rw [hu,neg_neg]
  rw [←mul_assoc u,he,neg_mul,mul_assoc ((TunnellHurwitz.pure) v),←mul_assoc u,mul_inv_cancel₀ hu0,one_mul,
    mul_neg,←mul_assoc u,←mul_assoc u,mul_inv_cancel₀ hu0,one_mul,mem_C.mp hq]
lemma injective (hn : Squarefree n) (h0 : n≠0) {u : Q} (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (hu0 : u≠0) (I J : Ideal (TunnellIdealHNF.R n)) :
    Function.Injective (eval hv u I J) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x hx
  have he : embed n v hv x.1.val= -(2*(u⁻¹*embed n v hv x.2.val)) := add_eq_zero_iff_eq_neg.mp hx
  have hc (L : Ideal (TunnellIdealHNF.R n)) (w:L) : embed n v hv w.val∈C v := center_image hv L ⟨_,w.property,rfl⟩
  have hanti := scale_anti hu hu0 (hc J x.2)
  have hright : -(2*(u⁻¹*embed n v hv x.2.val))∈anti v := (anti v).neg_mem (by simpa only [zsmul_eq_mul,Int.cast_ofNat] using (anti v).smul_mem (2:ℤ) hanti)
  have z := (Submodule.disjoint_def.mp (disjoint h0 hv)) _ (hc I x.1) (he ▸ hright)
  have z₂ : embed n v hv x.2.val=0 := by
    rw [z,zero_eq_neg] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (TunnellRamifiedSwitch.nat_nonzero (a:=2) (by decide)))).resolve_left (inv_ne_zero hu0)
  exact Prod.ext (Subtype.ext (embed_inj hn hv (z.trans (map_zero _).symm))) (Subtype.ext (embed_inj hn hv (z₂.trans (map_zero _).symm)))
lemma components (hn : Squarefree n) (h2 : n%8=3) {u : Q} (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (hu0 : u≠0)
    {C₀ : Ideal (TunnellIdealHNF.R n)} (ec : image hv C₀=line u*Ja v v) (B A : Ideal (TunnellIdealHNF.R n)) :
    sandwich hv B (conjugate A) (J v v)=image hv (plusI B A) ∧
    sandwich hv B (conjugate A) (Ja v v)=line u⁻¹*image hv (minusI B A C₀) := by
  have H : image hv B*J v v=image hv B := by rw [←image_order hn h2 hv,←image_mul,Ideal.mul_top]
  constructor
  · rw [plusI,image_mul,sandwich,H]
  · unfold minusI sandwich
    rw [image_mul,image_mul,ec,←mul_assoc (image hv (conjugate B)),←anti_scalar hv hu B]
    calc _=line u⁻¹*line u*(image hv B*Ja v v*image hv (conjugate A)) := by rw [two_sided_inverse hu0,one_mul]
         _=_ := by simp only [mul_assoc]
theorem range_eq (hn : Squarefree n) (h2 : n%8=3) {u : Q} (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (hu0 : u≠0)
    {C₀ : Ideal (TunnellIdealHNF.R n)} (ec : image hv C₀=line u*Ja v v) (B A : Ideal (TunnellIdealHNF.R n)) :
    (eval hv u (plusI B A) (minusI B A C₀)).range.toIntSubmodule=sandwich hv B (conjugate A) (TunnellFilteredGlue.binary v) := by
  obtain ⟨e₁,e₂⟩ := components hv hn h2 hu hu0 ec B A
  have e₃ : sandwich hv B (conjugate A) (line 2*Ja v v)=line 2*sandwich hv B (conjugate A) (Ja v v) := by
    unfold sandwich; rw [←mul_assoc (image hv B),←line_central (2:Q) (fun q => by noncomm_ring)]; simp only [mul_assoc]
  have e₄ : sandwich hv B (conjugate A) (TunnellFilteredGlue.binary v)=image hv (plusI B A) ⊔ line 2*(line u⁻¹*image hv (minusI B A C₀)) := by
    unfold TunnellFilteredGlue.binary sandwich at *; rw [Submodule.mul_sup,Submodule.sup_mul,e₁,e₃,e₂]
  rw [e₄]; ext q; constructor
  · rintro ⟨x,rfl⟩
    exact Submodule.add_mem_sup ⟨_,x.1.property,rfl⟩ (Submodule.mem_span_singleton_mul.mpr ⟨_,Submodule.mem_span_singleton_mul.mpr ⟨_,⟨_,x.2.property,rfl⟩,rfl⟩,rfl⟩)
  · intro h; obtain ⟨x,⟨j,hj,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨w,hw,ew⟩ := Submodule.mem_span_singleton_mul.mp hy
    change w∈line u⁻¹*image hv (minusI B A C₀) at hw
    obtain ⟨z,hz,ez⟩ := Submodule.mem_span_singleton_mul.mp hw
    obtain ⟨k,hk,ek⟩ := (mem_image hv).mp hz
    refine ⟨(⟨j,hj⟩,⟨k,hk⟩),?_⟩
    change embed n v hv j+2*(u⁻¹*embed n v hv k)=_; rw [ek,ez,ew]; rfl
end
end TunnellBinaryPairModel
end
