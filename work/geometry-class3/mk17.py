# G17: the criterion for the gluing condition, coordinates at odd primes (κ = 8), maximality of the glue,
# and the model of the binary pair lattice
from common import *
out=["import OMADev.Geo3.G16\n"]
out.append('''/- TunnellTwoProjection -/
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
''')
t=rd('064_TunnellOddGlueCoordinates.lean')
t=sub1(t,"    (hQ : (p:ℤ)^2 ∣ quad A B C x+4*quad D E G y) :","    (hQ : (p:ℤ)^2 ∣ quad A B C x+8*quad D E G y) :")
t=sub1(t,"    (coord (p:=p) A x)^2=(-(4:(ZMod p))*D/A)*(coord (p:=p) D y)^2 := by","    (coord (p:=p) A x)^2=(-(8:(ZMod p))*D/A)*(coord (p:=p) D y)^2 := by")
t=sub1(t,"  have e : ((n/p:ℕ):ℤ)*(A*(r:ℤ)^2+4*D*(s:ℤ)^2)=(p:ℤ)*(m-k-4*l) := by","  have e : ((n/p:ℕ):ℤ)*(A*(r:ℤ)^2+8*D*(s:ℤ)^2)=(p:ℤ)*(m-k-8*l) := by")
out.append(t)
t=rd('065_TunnellGlueMaximal.lean')
t=sub1(t,"open TunnellTwoProjection TunnellRamifiedSwitch TunnellIdealGluings\n","open TunnellTwoProjection TunnellRamifiedSwitch TunnellIdealGluings TunnellReferenceGenus\n")
t=sub1(t,"def pairL (s t : Triple) : Lattice := J s t ⊔ line 2*J (-s) t","def pairL (s t : Triple) : Lattice := J s t ⊔ line 2*Ja s t")
t=sub1(t,"  have he : (TunnellHurwitz.pure) t*v= -(v*(TunnellHurwitz.pure) s) := by simpa [pure_neg] using hv.2\n","  have he : (TunnellHurwitz.pure) t*v= -(v*(TunnellHurwitz.pure) s) := Ja_anti hv\n  have hv : v∈J s (-t) := Ja_le s t hv\n")
old=body(t,"theorem nonzero","end\nend TunnellGlueMaximal")
t=t.replace(old,'''theorem nonzero {n p : ℕ} [Fact p.Prime] (hp : p∣n) (hp2 : p≠2) (hn : Squarefree n) (hd : 0<n)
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
''')
out.append(fix(t))
out.append(rd('066_TunnellIdealFormBasis.lean'))
t=rd('067_TunnellBinaryPairModel.lean').replace("n%4=2","n%8=3")
t=sub1(t,"open TunnellFrameNorm TunnellIntertwinerTheta\nnoncomputable section","open TunnellFrameNorm TunnellIntertwinerTheta TunnellReferenceGenus\nnoncomputable section")
assert t.count("J v (-v)")>=4
t=t.replace("J v (-v)","Ja v v")
out.append(fix(t))
write('G17.lean',out)
