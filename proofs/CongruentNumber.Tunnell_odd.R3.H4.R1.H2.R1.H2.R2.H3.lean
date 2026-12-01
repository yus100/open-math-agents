-- Adapted from proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean of this repository (pull request 8469); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2
import Mathlib

/- TunnellIdealHNF -/
section
namespace TunnellIdealHNF
abbrev R (n : ℕ) := Zsqrtd (-(n:ℤ))
structure Data (n : ℕ) where
  c : ℕ
  a : ℕ
  b : ℕ
  pos_c : 0<c
  pos_a : 0<a
  lt_b : b<a
  divides : (a:ℤ)∣(b:ℤ)^2+n
def ideal {n : ℕ} (s : Data n) : Ideal (R n) where
  carrier := {x | (s.c:ℤ)∣x.im ∧ (s.c:ℤ)*s.a∣x.re-s.b*x.im}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨dvd_add hx hy,?_⟩
    change _ ∣ x.re+y.re-_* (x.im+y.im)
    rw [show x.re+y.re-(s.b:ℤ)*(x.im+y.im)=(x.re-s.b*x.im)+(y.re-s.b*y.im) by ring]
    exact dvd_add hx' hy'
  smul_mem' := by
    rintro x y ⟨⟨u,hu⟩,⟨t,ht⟩⟩
    obtain ⟨C,hC⟩ := s.divides
    change _ ∣ (x*y).im ∧ _ ∣ (x*y).re - _ * (x*y).im
    rw [Zsqrtd.re_mul,Zsqrtd.im_mul]
    constructor
    · exact ⟨x.re*u+(s.a*t+s.b*u)*x.im,by linear_combination (x.re+s.b*x.im)*hu+x.im*ht⟩
    · exact ⟨(x.re-s.b*x.im)*t-x.im*C*u,by linear_combination (x.re-s.b*x.im)*ht-
        x.im*((s.b:ℤ)^2+n)*hu-x.im*(s.c:ℤ)*u*hC⟩
lemma mem_ideal {n : ℕ} (s : Data n) (x : R n) : x∈ideal s ↔
    (s.c:ℤ)∣x.im ∧ (s.c:ℤ)*s.a∣x.re-s.b*x.im := Iff.rfl
lemma real_slice {n : ℕ} (s : Data n) (x : ℤ) : (⟨x,0⟩:R n)∈ideal s ↔ (s.c:ℤ)*s.a∣x := by simp [mem_ideal]
lemma lift_basis {n : ℕ} (s : Data n) : (⟨s.c*s.b,s.c⟩:R n)∈ideal s := by simp [mem_ideal,mul_comm]
lemma real_basis {n : ℕ} (s : Data n) : (⟨s.c*s.a,0⟩:R n)∈ideal s := (real_slice _ _).mpr dvd_rfl
lemma positive_generator (S : Ideal ℤ) {x : ℤ} (hx : x∈S) (hx0 : x≠0) :
    ∃ c : ℕ, 0<c ∧ ∀ y : ℤ, y∈S ↔ (c:ℤ)∣y := by
  let a := Submodule.IsPrincipal.generator S
  have h (y : ℤ) : y∈S ↔ a∣y := Submodule.IsPrincipal.mem_iff_generator_dvd S
  have h0 : a≠0 := by intro he; have := (h x).mp hx; simp [he,hx0] at this
  exact ⟨a.natAbs,Int.natAbs_pos.mpr h0,fun y => (h y).trans Int.natAbs_dvd.symm⟩
def imHom (n : ℕ) : R n →+ ℤ where
  toFun := Zsqrtd.im
  map_zero' := rfl
  map_add' _ _ := rfl
lemma cast_int {n : ℕ} (a : ℤ) : (a:R n)=⟨a,0⟩ := rfl
lemma normal_form {n : ℕ} (hn : 0<n) {I : Ideal (R n)} (hI : I≠⊥) :
    ∃ s : Data n, I=ideal s := by
  obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hnorm : (z.norm:R n)∈I := by rw [Zsqrtd.norm_eq_mul_conj]; exact I.mul_mem_right _ hz
  have hnorm0 : z.norm≠0 := by
    intro h; apply hz0
    change z.re*z.re- -(n:ℤ)*z.im*z.im=0 at h
    have ha : z.im=0 := by
      by_contra ha
      have hsq : 0<z.im*z.im := mul_self_pos.mpr ha
      have e := mul_pos (show 0<(n:ℤ) by exact_mod_cast hn) hsq
      nlinarith [mul_self_nonneg z.re]
    have hb : z.re=0 := by rw [ha] at h; simpa using h
    exact Zsqrtd.ext hb ha
  let S := I.comap (Int.castRingHom (R n))
  obtain ⟨A,hA,real_iff⟩ := positive_generator S hnorm hnorm0
  change ∀ y : ℤ, (y:R n)∈I ↔ (A:ℤ)∣y at real_iff
  have hR := (real_iff A).mpr dvd_rfl
  let T := (I.toAddSubgroup.map (imHom n)).toIntSubmodule
  have hT : ∀ y : ℤ, y∈T ↔ ∃ x∈I, x.im=y := fun _ => Iff.rfl
  have hroot (x : R n) (h : x∈I) : x.re∈T := (hT _).mpr ⟨Zsqrtd.sqrtd*x,I.mul_mem_left _ h,by simp [Zsqrtd.im_mul]⟩
  obtain ⟨c,hc,imag_iff⟩ := positive_generator T (hroot _ hR) (show ((A:R n).re:ℤ)≠0 by simpa using hA.ne')
  have ca : (c:ℤ)∣A := (imag_iff _).mp (hroot _ hR)
  obtain ⟨a,haa⟩ := (Int.natCast_dvd_natCast.mp ca)
  have hap : 0<a := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp [this] at haa; omega
  have eA : (A:ℤ)=c*a := by exact_mod_cast haa
  obtain ⟨v,hv,he⟩ := (hT _).mp ((imag_iff c).mpr dvd_rfl)
  obtain ⟨b₀,hb₀⟩ := (imag_iff v.re).mp (hroot v hv)
  let b := b₀%(a:ℤ)
  have hbpos : 0≤b := Int.emod_nonneg _ (by exact_mod_cast hap.ne')
  have hblt : b<(a:ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hap)
  have hlin : (⟨c*b,c⟩:R n)∈I := by
    have hh := I.sub_mem hv (I.mul_mem_left ((b₀/(a:ℤ):ℤ):R n) hR)
    convert hh using 1
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_sub,Zsqrtd.re_mul,cast_int,mul_zero,add_zero]
      change (c:ℤ)*b = v.re - b₀/a*A
      rw [eA,hb₀]
      dsimp [b]
      linear_combination (c:ℤ)*(Int.emod_add_mul_ediv b₀ a)
    · simp only [Zsqrtd.im_sub,Zsqrtd.im_mul,cast_int,mul_zero,zero_mul,zero_add,sub_zero]; exact he.symm
  have mem (x : R n) : x∈I ↔ (c:ℤ)∣x.im ∧ (A:ℤ)∣x.re-b*x.im := by
    constructor
    · intro hx
      obtain ⟨t,ht⟩ := (imag_iff x.im).mp ((hT _).mpr ⟨x,hx,rfl⟩)
      refine ⟨⟨t,ht⟩,(real_iff _).mp ?_⟩
      have hh := I.sub_mem hx (I.mul_mem_left (t:R n) hlin)
      convert hh using 1; apply Zsqrtd.ext
      · change x.re-b*x.im=x.re-(t*(c*b)+ -(n:ℤ)*0*c); rw [ht]; ring
      · change (0:ℤ)=x.im-(t*c+0*(c*b)); rw [ht]; ring
    · rintro ⟨⟨t,ht⟩,hA'⟩
      have hh := I.add_mem ((real_iff _).mpr hA') (I.mul_mem_left (t:R n) hlin)
      convert hh using 1; apply Zsqrtd.ext
      · change x.re=x.re-b*x.im+(t*(c*b)+ -(n:ℤ)*0*c); rw [ht]; ring
      · change x.im=0+(t*c+0*(c*b)); rw [ht]; ring
  have hmultiple := ((mem _).mp (I.mul_mem_left Zsqrtd.sqrtd hlin)).2
  rw [Zsqrtd.re_mul,Zsqrtd.im_mul] at hmultiple
  simp only [Zsqrtd.re_sqrtd,Zsqrtd.im_sqrtd,zero_mul,mul_one,one_mul,zero_add] at hmultiple
  obtain ⟨t,ht⟩ := hmultiple
  have e : (b^2+(n:ℤ))=(a:ℤ)*(-t) := by
    apply mul_left_cancel₀ (show (c:ℤ)≠0 by exact_mod_cast hc.ne')
    rw [eA] at ht
    linear_combination -ht
  let s : Data n := ⟨c,a,b.toNat,hc,hap,by omega,by exact ⟨-t,by simpa [Int.toNat_of_nonneg hbpos] using e⟩⟩
  refine ⟨s,?_⟩
  ext x
  rw [mem,mem_ideal]
  change _ ↔ (c:ℤ)∣x.im ∧ (c:ℤ)*a∣x.re-b.toNat*x.im
  rw [←eA,Int.toNat_of_nonneg hbpos]
lemma ideal_ne_bot {n : ℕ} (s : Data n) : ideal s≠⊥ := by
  intro h
  have he := real_basis s
  rw [h] at he
  have hh := congrArg Zsqrtd.re (show (⟨(s.c:ℤ)*s.a,0⟩:R n)=0 from he)
  change (s.c:ℤ)*s.a=0 at hh
  exact (mul_ne_zero (by exact_mod_cast s.pos_c.ne') (by exact_mod_cast s.pos_a.ne')) hh
lemma ideal_injective {n : ℕ} : Function.Injective (@ideal n) := by
  intro s t h
  have mono {s t : Data n} (h : ideal s ≤ ideal t) : t.c∣s.c ∧ t.c*t.a∣s.c*s.a ∧ (t.c:ℤ)*t.a∣s.c*s.b-t.b*s.c := by
    have e := (mem_ideal _ _).mp (h (lift_basis s))
    have e' := (real_slice _ _).mp (h (real_basis s))
    exact ⟨Int.natCast_dvd_natCast.mp (show (t.c:ℤ)∣(s.c:ℤ) from e.1),by exact_mod_cast e',e.2⟩
  obtain ⟨c₁,a₁,b₁⟩ := mono h.le
  obtain ⟨c₂,a₂,_⟩ := mono h.ge
  have c := Nat.dvd_antisymm c₂ c₁
  have ca := Nat.dvd_antisymm a₂ a₁
  have a : s.a=t.a := by rw [←c] at ca; exact Nat.eq_of_mul_eq_mul_left s.pos_c ca
  rw [←c,←a] at b₁
  obtain ⟨k,hk⟩ := b₁
  have he : (s.b:ℤ)-(t.b:ℤ)=s.a*k := by
    apply mul_left_cancel₀ (show (s.c:ℤ)≠0 by exact_mod_cast s.pos_c.ne')
    linear_combination hk
  have hm : (t.b:ℤ) ≡ (s.b:ℤ) [ZMOD s.a] := Int.modEq_iff_dvd.mpr ⟨k,he⟩
  have eb : t.b=s.b := by
    change (t.b:ℤ)%s.a=(s.b:ℤ)%s.a at hm
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast a ▸ t.lt_b),Int.emod_eq_of_lt (by positivity) (by exact_mod_cast s.lt_b)] at hm
    exact_mod_cast hm
  cases s; cases t; dsimp only at c a eb; congr; exact eb.symm
def residues {n : ℕ} (s : Data n) : R n →+ (ZMod s.c × ZMod (s.c*s.a)) where
  toFun x := (x.im,(x.re:ZMod (s.c*s.a))-s.b*x.im)
  map_zero' := by simp
  map_add' x y := by simp [mul_add]; abel
lemma residues_surj {n : ℕ} (s : Data n) : Function.Surjective (residues s) := by
  rintro ⟨u,t⟩
  letI : NeZero s.c := ⟨s.pos_c.ne'⟩
  letI : NeZero (s.c*s.a) := ⟨mul_ne_zero s.pos_c.ne' s.pos_a.ne'⟩
  exact ⟨⟨(t.val:ℤ)+s.b*u.val,u.val⟩,by simp [residues]⟩
lemma residues_ker {n : ℕ} (s : Data n) : (residues s).ker=(ideal s).toAddSubgroup := by
  ext x
  change ((x.im:ZMod s.c),(x.re:ZMod (s.c*s.a))-s.b*x.im)=(0,0) ↔ _
  simp only [Prod.mk.injEq,mem_ideal,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have he : ((x.re:ZMod (s.c*s.a))-s.b*x.im) = ((x.re-s.b*x.im:ℤ):ZMod (s.c*s.a)) := by push_cast; rfl
  rw [he,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_mul]
  rfl
theorem quotient_card {n : ℕ} (s : Data n) : Nat.card (R n ⧸ ideal s)=s.c^2*s.a := by
  letI : NeZero s.c := ⟨s.pos_c.ne'⟩
  letI : NeZero (s.c*s.a) := ⟨mul_ne_zero s.pos_c.ne' s.pos_a.ne'⟩
  let e := (AddSubgroup.quotientEquivOfEq (residues_ker s).symm).trans (QuotientAddGroup.quotientKerEquivOfSurjective (residues s) (residues_surj s)).toEquiv
  have h := Nat.card_congr e
  change Nat.card (R n ⧸ ideal s)=_ at h
  simpa [Nat.card_prod,Nat.card_zmod,pow_two,mul_assoc] using h
end TunnellIdealHNF
end

/- TunnellLipschitzOrder -/
section
namespace TunnellHurwitz
open Quaternion
abbrev Q := Quaternion ℚ
def lip (x : ℤ×ℤ×ℤ×ℤ) : Q := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
def order : Subring Q where
  carrier := Set.range lip
  zero_mem' := ⟨(0,0,0,0),by apply QuaternionAlgebra.ext <;> simp [lip]⟩
  one_mem' := ⟨(1,0,0,0),by apply QuaternionAlgebra.ext <;> simp [lip]⟩
  add_mem' := by
    rintro _ _ ⟨⟨a,b,c,d⟩,rfl⟩ ⟨⟨e,f,g,h⟩,rfl⟩
    exact ⟨(a+e,b+f,c+g,d+h),by apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add] <;> simp [lip]⟩
  neg_mem' := by
    rintro _ ⟨⟨a,b,c,d⟩,rfl⟩
    exact ⟨(-a,-b,-c,-d),by apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg] <;> simp [lip]⟩
  mul_mem' := by
    rintro _ _ ⟨⟨a,b,c,d⟩,rfl⟩ ⟨⟨e,f,g,h⟩,rfl⟩
    refine ⟨(a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e),?_⟩
    apply QuaternionAlgebra.ext
    · rw [Quaternion.re_mul]; dsimp only [lip]; push_cast; ring
    · rw [Quaternion.imI_mul]; dsimp only [lip]; push_cast; ring
    · rw [Quaternion.imJ_mul]; dsimp only [lip]; push_cast; ring
    · rw [Quaternion.imK_mul]; dsimp only [lip]; push_cast; ring
lemma integer_coords (a b c d : ℤ) : (⟨a,b,c,d⟩:Q)∈order := ⟨(a,b,c,d),rfl⟩
lemma norm_int {q : Q} (hq : q∈order) : ∃ n : ℕ, normSq q=n := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := hq
  refine ⟨(a^2+b^2+c^2+d^2).toNat,?_⟩
  rw [normSq_def']
  have h : 0≤a^2+b^2+c^2+d^2 := by positivity
  have e : ((a^2+b^2+c^2+d^2).toNat:ℤ)=a^2+b^2+c^2+d^2 := Int.toNat_of_nonneg h
  have e' := congrArg (fun t:ℤ => (t:ℚ)) e
  push_cast at e'
  dsimp only [lip]
  linarith
/-- The Hurwitz unit with four half coordinates. -/
def half : Q := ⟨1/2,1/2,1/2,1/2⟩
lemma half_not_mem : half∉order := by
  rintro ⟨⟨a,b,c,d⟩,h⟩
  have e := (congrArg QuaternionAlgebra.re h).symm
  change (1/2:ℚ)=(a:ℚ) at e
  have e2 : (2*a:ℤ)=1 := by
    have : (2:ℚ)*a=1 := by linarith
    exact_mod_cast this
  omega
lemma half_sq : half*half=half-1 := by
  apply QuaternionAlgebra.ext
  · rw [Quaternion.re_sub,Quaternion.re_mul,Quaternion.re_one]; norm_num [half]
  · rw [Quaternion.imI_sub,Quaternion.imI_mul,Quaternion.imI_one]; norm_num [half]
  · rw [Quaternion.imJ_sub,Quaternion.imJ_mul,Quaternion.imJ_one]; norm_num [half]
  · rw [Quaternion.imK_sub,Quaternion.imK_mul,Quaternion.imK_one]; norm_num [half]
lemma mul_half {r : Q} (hr : r∈order) : r*half∈order ∨ r*half-half∈order := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := hr
  by_cases h : (a+b+c+d)%2=0
  · left
    refine ⟨((a-b-c-d)/2,(a+b+c-d)/2,(a-b+c+d)/2,(a+b-c+d)/2),?_⟩
    have e₁ : (((a-b-c-d)/2:ℤ):ℚ)=((a:ℚ)-b-c-d)/2 := by
      have : (a-b-c-d)/2*2=a-b-c-d := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    have e₂ : (((a+b+c-d)/2:ℤ):ℚ)=((a:ℚ)+b+c-d)/2 := by
      have : (a+b+c-d)/2*2=a+b+c-d := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    have e₃ : (((a-b+c+d)/2:ℤ):ℚ)=((a:ℚ)-b+c+d)/2 := by
      have : (a-b+c+d)/2*2=a-b+c+d := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    have e₄ : (((a+b-c+d)/2:ℤ):ℚ)=((a:ℚ)+b-c+d)/2 := by
      have : (a+b-c+d)/2*2=a+b-c+d := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    apply QuaternionAlgebra.ext
    · rw [Quaternion.re_mul]; dsimp only [half,lip]; rw [e₁]; ring
    · rw [Quaternion.imI_mul]; dsimp only [half,lip]; rw [e₂]; ring
    · rw [Quaternion.imJ_mul]; dsimp only [half,lip]; rw [e₃]; ring
    · rw [Quaternion.imK_mul]; dsimp only [half,lip]; rw [e₄]; ring
  · right
    refine ⟨((a-b-c-d-1)/2,(a+b+c-d-1)/2,(a-b+c+d-1)/2,(a+b-c+d-1)/2),?_⟩
    have e₁ : (((a-b-c-d-1)/2:ℤ):ℚ)=((a:ℚ)-b-c-d-1)/2 := by
      have : (a-b-c-d-1)/2*2=a-b-c-d-1 := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    have e₂ : (((a+b+c-d-1)/2:ℤ):ℚ)=((a:ℚ)+b+c-d-1)/2 := by
      have : (a+b+c-d-1)/2*2=a+b+c-d-1 := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    have e₃ : (((a-b+c+d-1)/2:ℤ):ℚ)=((a:ℚ)-b+c+d-1)/2 := by
      have : (a-b+c+d-1)/2*2=a-b+c+d-1 := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    have e₄ : (((a+b-c+d-1)/2:ℤ):ℚ)=((a:ℚ)+b-c+d-1)/2 := by
      have : (a+b-c+d-1)/2*2=a+b-c+d-1 := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    apply QuaternionAlgebra.ext
    · rw [Quaternion.re_sub,Quaternion.re_mul]; dsimp only [half,lip]; rw [e₁]; ring
    · rw [Quaternion.imI_sub,Quaternion.imI_mul]; dsimp only [half,lip]; rw [e₂]; ring
    · rw [Quaternion.imJ_sub,Quaternion.imJ_mul]; dsimp only [half,lip]; rw [e₃]; ring
    · rw [Quaternion.imK_sub,Quaternion.imK_mul]; dsimp only [half,lip]; rw [e₄]; ring
/-- Rounding into the Lipschitz order: the error has norm below 1 unless all four coordinates are half-odd. -/
lemma approximate (q : Q) : ∃ r∈order, normSq (q-r)<1 ∨ q=r-half := by
  let r : Q := ⟨round q.re,round q.imI,round q.imJ,round q.imK⟩
  have hr : r∈order := integer_coords _ _ _ _
  by_cases h : normSq (q-r)<1
  · exact ⟨r,hr,Or.inl h⟩
  let err (t : ℚ) := t-round t
  have bound (t : ℚ) : err t ^ 2 ≤ 1/4 := by
    have hl := round_le_add_half t
    have hh := sub_half_lt_round t
    dsimp [err]
    nlinarith [mul_nonneg (show 0≤t-round t+1/2 by linarith) (show 0≤1/2-(t-round t) by linarith)]
  have eqn (t : ℚ) (ht : 1/4 ≤ err t^2) : err t = -1/2 := by
    have he := le_antisymm (bound t) ht
    have hlt : err t<1/2 := by dsimp [err]; linarith [sub_half_lt_round t]
    have hf : (err t-1/2)*(err t+1/2)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with ha|ha <;> linarith
  have he : ¬err q.re^2+err q.imI^2+err q.imJ^2+err q.imK^2<1 := by
    rw [normSq_def'] at h
    exact h
  have a := eqn q.re (by linarith [bound q.imI,bound q.imJ,bound q.imK])
  have b := eqn q.imI (by linarith [bound q.re,bound q.imJ,bound q.imK])
  have c := eqn q.imJ (by linarith [bound q.re,bound q.imI,bound q.imK])
  have d := eqn q.imK (by linarith [bound q.re,bound q.imI,bound q.imJ])
  refine ⟨r,hr,Or.inr ?_⟩
  dsimp only [err] at a b c d
  apply QuaternionAlgebra.ext
  · change q.re=(round q.re:ℚ)-1/2; linarith
  · change q.imI=(round q.imI:ℚ)-1/2; linarith
  · change q.imJ=(round q.imJ:ℚ)-1/2; linarith
  · change q.imK=(round q.imK:ℚ)-1/2; linarith
/-- A right ideal of the Lipschitz order is generated by an element of least norm, unless it is stable
under right multiplication by the half unit. -/
theorem right_ideal_dichotomy (S : Set Q) (hin : S⊆order)
    (hsub : ∀ a∈S, ∀ b∈S, a-b∈S) (hmul : ∀ a∈S, ∀ b∈order, a*b∈S)
    (hne : ∃ a∈S, a≠0) :
    ∃ a∈S, a≠0 ∧ (S={x | ∃ b∈order, x=a*b} ∨ ∀ x∈S, x*half∈S) := by
  classical
  let P (n : ℕ) := ∃ a∈S, a≠0 ∧ normSq a = n
  obtain ⟨q,hq,hq0⟩ := hne
  obtain ⟨n,hn⟩ := norm_int (hin hq)
  have hP : ∃ n, P n := ⟨n,q,hq,hq0,hn⟩
  obtain ⟨a,ha,ha0,han⟩ := Nat.find_spec hP
  have hzero : (0:Q)∈S := by simpa using hsub a ha a ha
  have hneg (x : Q) (hx : x∈S) : -x∈S := by simpa using hsub 0 hzero x hx
  have hadd (x y : Q) (hx : x∈S) (hy : y∈S) : x+y∈S := by simpa using hsub x hx (-y) (hneg y hy)
  -- every element is a times a Lipschitz or a shifted Lipschitz quaternion
  have shape (x : Q) (hx : x∈S) : (∃ r∈order, x=a*r) ∨ ∃ r∈order, x=a*r-a*half := by
    obtain ⟨r,hr,ht⟩ := approximate (a⁻¹*x)
    rcases ht with ht|ht
    · left
      have hv : x-a*r∈S := hsub x hx _ (hmul a ha r hr)
      have he : x-a*r=a*(a⁻¹*x-r) := by rw [mul_sub,←mul_assoc,mul_inv_cancel₀ ha0,one_mul]
      have ha' : 0<normSq a := lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr ha0).symm
      have hlt : normSq (x-a*r)<normSq a := by
        rw [he,map_mul]; simpa using mul_lt_mul_of_pos_left ht ha'
      have hz : x-a*r=0 := by
        by_contra h0
        obtain ⟨k,hk⟩ := norm_int (hin hv)
        have hmin := Nat.find_min' hP (show P k from ⟨x-a*r,hv,h0,hk⟩)
        rw [hk,han] at hlt
        exact (not_lt_of_ge hmin) (by exact_mod_cast hlt)
      exact ⟨r,hr,sub_eq_zero.mp hz⟩
    · right
      refine ⟨r,hr,?_⟩
      have e : x=a*(a⁻¹*x) := by rw [←mul_assoc,mul_inv_cancel₀ ha0,one_mul]
      rw [e,ht,mul_sub]
  refine ⟨a,ha,ha0,?_⟩
  by_cases hh : a*half∈S
  · right
    have step (r : Q) (hr : r∈order) : a*r*half∈S := by
      rcases mul_half hr with h|h
      · rw [mul_assoc]; exact hmul a ha _ h
      · have e : a*r*half=a*(r*half-half)+a*half := by rw [mul_sub,mul_assoc]; abel
        rw [e]; exact hadd _ _ (hmul a ha _ h) hh
    have hsq : a*half*half∈S := by
      rw [mul_assoc,half_sq,mul_sub,mul_one]; exact hsub _ hh _ ha
    intro x hx
    rcases shape x hx with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩
    · exact step r hr
    · rw [sub_mul]; exact hsub _ (step r hr) _ hsq
  · left
    ext x
    constructor
    · intro hx
      rcases shape x hx with h|⟨r,hr,e⟩
      · exact h
      · exfalso; apply hh
        have : a*half=a*r-x := by rw [e]; abel
        rw [this]; exact hsub _ (hmul a ha r hr) _ hx
    · rintro ⟨r,hr,rfl⟩; exact hmul a ha r hr
end TunnellHurwitz
end

/- TunnellShell -/
section
namespace TunnellShell
open Finset
abbrev Triple := ℤ × ℤ × ℤ
def normSq (v : Triple) : ℤ := v.1^2+v.2.1^2+v.2.2^2
/-- The oriented sphere: vectors of square length N whose coordinates have product 1 modulo 4. -/
noncomputable def shell (N : ℕ) : Finset Triple :=
  let I := Finset.Icc (-(N:ℤ)-1) (N+1:ℤ)
  (I ×ˢ (I ×ˢ I)).filter (fun v => normSq v=N ∧ (v.1*v.2.1*v.2.2)%4=1)
lemma mem_shell {N : ℕ} {v : Triple} : v ∈ shell N ↔ normSq v=N ∧ (v.1*v.2.1*v.2.2)%4=1 := by
  obtain ⟨x,y,z⟩ := v
  simp only [shell,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have h' := h.1
  change x^2+y^2+z^2=(N:ℤ) at h'
  have hbound (a:ℤ) (ha:a^2≤N) : -(N:ℤ)-1 ≤ a ∧ a ≤ N+1 :=
    ⟨by nlinarith [sq_nonneg (a+1)],by nlinarith [sq_nonneg (a-1)]⟩
  exact ⟨hbound x (by nlinarith [sq_nonneg y,sq_nonneg z]), hbound y (by nlinarith [sq_nonneg x,sq_nonneg z]),
    hbound z (by nlinarith [sq_nonneg x,sq_nonneg y])⟩
lemma shell_norm {N : ℕ} {v : Triple} (hv : v∈shell N) : v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) := (mem_shell.mp hv).1
lemma square_mod_eight (x : ℤ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  have h : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> (rw [pow_two,Int.mul_emod,h]; norm_num)
lemma odd_of_square (x : ℤ) (h : x^2%8=1) : x%2=1 := by
  by_contra hh
  obtain ⟨k,rfl⟩ : ∃ k, x=2*k := ⟨x/2,by omega⟩
  have e : (2*k)^2=4*k^2 := by ring
  omega
/-- On the sphere of a number congruent to 3 modulo 8 every coordinate is odd. -/
lemma odd_coordinates {N : ℕ} (hN : N%8=3) {v : Triple} (hv : v.1^2+v.2.1^2+v.2.2^2=(N:ℤ)) :
    v.1%2=1 ∧ v.2.1%2=1 ∧ v.2.2%2=1 := by
  have hN' : ((N:ℤ))%8=3 := by omega
  rcases square_mod_eight v.1 with a|a|a <;> rcases square_mod_eight v.2.1 with b|b|b <;>
    rcases square_mod_eight v.2.2 with c|c|c <;> first
    | exact ⟨odd_of_square _ a,odd_of_square _ b,odd_of_square _ c⟩
    | (exfalso; omega)
end TunnellShell
end

/- TunnellHurwitzEmbeddings -/
section
namespace TunnellHurwitz
open Quaternion TunnellShell
def pure (v : Triple) : Q := ⟨0,v.1,v.2.1,v.2.2⟩
lemma pure_mem (v : Triple) : pure v∈order := integer_coords 0 _ _ _
lemma pure_injective : Function.Injective pure := by
  intro v w h
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  dsimp [pure] at hi hj hk
  exact Prod.ext (by exact_mod_cast hi) (Prod.ext (by exact_mod_cast hj) (by exact_mod_cast hk))
lemma trace_zero_integral {q : Q} (hq : q∈order) (hr : q.re=0) : ∃ v, q=pure v := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := hq
  change (a:ℚ)=0 at hr
  refine ⟨(b,c,d),?_⟩
  apply QuaternionAlgebra.ext <;> dsimp [lip,pure]
  exact hr
lemma pure_norm (v : Triple) : Quaternion.normSq (pure v)=(TunnellShell.normSq v:ℚ) := by
  rw [Quaternion.normSq_def']
  simp [pure,TunnellShell.normSq]
def quadraticValue (d : ℕ) (v : Triple) (z : Zsqrtd (-(d:ℤ))) : Q :=
  ⟨z.re,z.im*v.1,z.im*v.2.1,z.im*v.2.2⟩
def embed (d : ℕ) (v : Triple) (hv : v∈shell d) : Zsqrtd (-(d:ℤ)) →+* Q where
  toFun := quadraticValue d v
  map_one' := by
    apply QuaternionAlgebra.ext <;> dsimp [quadraticValue] <;> simp
  map_zero' := by
    apply QuaternionAlgebra.ext <;> dsimp [quadraticValue] <;> simp
  map_add' x y := by
    apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add]
    all_goals dsimp [quadraticValue]; push_cast; ring
  map_mul' x y := by
    have hn := shell_norm hv
    have hq : (v.1:ℚ)^2+(v.2.1:ℚ)^2+(v.2.2:ℚ)^2=d := by exact_mod_cast hn
    apply QuaternionAlgebra.ext
    · rw [Quaternion.re_mul]
      dsimp [quadraticValue]; push_cast
      linear_combination (x.im:ℚ)*y.im*hq
    · rw [Quaternion.imI_mul]; dsimp [quadraticValue]; push_cast; ring
    · rw [Quaternion.imJ_mul]; dsimp [quadraticValue]; push_cast; ring
    · rw [Quaternion.imK_mul]; dsimp [quadraticValue]; push_cast; ring
lemma embed_root (d : ℕ) (v : Triple) (hv : v∈shell d) : embed d v hv Zsqrtd.sqrtd=pure v := by
  change quadraticValue d v _=_
  apply QuaternionAlgebra.ext <;> simp [quadraticValue,pure]
lemma embed_integral (d : ℕ) (v : Triple) (hv : v∈shell d) (z) : embed d v hv z ∈ order := by
  have he : embed d v hv z = (⟨z.re,(z.im*v.1:ℤ),(z.im*v.2.1:ℤ),(z.im*v.2.2:ℤ)⟩ : Q) := by
    change quadraticValue d v z=_
    apply QuaternionAlgebra.ext <;> simp [quadraticValue]
  rw [he]
  exact integer_coords _ _ _ _
lemma negative_root {d : ℕ} (hd : 0<d) (q : Q) (h : q*q= -(d:Q)) :
    q.re=0 ∧ Quaternion.normSq q=d := by
  have h₀ := congrArg QuaternionAlgebra.re h
  have h₁ := congrArg QuaternionAlgebra.imI h
  have h₂ := congrArg QuaternionAlgebra.imJ h
  have h₃ := congrArg QuaternionAlgebra.imK h
  simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg,
    Quaternion.re_natCast,Quaternion.imI_natCast,Quaternion.imJ_natCast,Quaternion.imK_natCast,neg_zero] at h₀ h₁ h₂ h₃
  have hr : q.re=0 := by
    by_contra hr
    have hI : q.imI=0 := (mul_eq_zero.mp (show q.re*q.imI=0 by nlinarith [h₁])).resolve_left hr
    have hJ : q.imJ=0 := (mul_eq_zero.mp (show q.re*q.imJ=0 by nlinarith [h₂])).resolve_left hr
    have hK : q.imK=0 := (mul_eq_zero.mp (show q.re*q.imK=0 by nlinarith [h₃])).resolve_left hr
    rw [hI,hJ,hK] at h₀
    have hp : (0:ℚ)<d := by exact_mod_cast hd
    nlinarith [sq_nonneg q.re]
  exact ⟨hr,by rw [normSq_def',hr]; rw [hr] at h₀; nlinarith⟩
end TunnellHurwitz
end

/- TunnellHurwitzOptimal -/
section
namespace TunnellHurwitz
open Quaternion TunnellShell
lemma primitive {n : ℕ} (hs : Squarefree n) {v : Triple} (hv : v∈shell n) :
    ∃ a b c : ℤ, v.1*a+v.2.1*b+v.2.2*c=1 := by
  obtain ⟨x,y,z⟩ := v
  let g := Int.gcd x y
  let h := Int.gcd (g:ℤ) z
  have hg (u : ℤ) (hu : (g:ℤ) ∣ u) : (h:ℤ) ∣ u := (Int.gcd_dvd_left (g:ℤ) z).trans hu
  obtain ⟨a,ha⟩ := hg x (Int.gcd_dvd_left x y)
  obtain ⟨b,hb⟩ := hg y (Int.gcd_dvd_right x y)
  obtain ⟨c,hc⟩ := Int.gcd_dvd_right (g:ℤ) z
  have hn : x^2+y^2+z^2=(n:ℤ) := shell_norm hv
  have hdiv : (h:ℤ)*(h:ℤ) ∣ n := by
    refine ⟨a^2+b^2+c^2,?_⟩
    rw [←hn,ha,hb,hc]; ring
  have hd : h*h ∣ n := by exact_mod_cast hdiv
  have h1 := Nat.isUnit_iff.mp (hs h hd)
  let u := Int.gcdA (g:ℤ) z
  let w := Int.gcdB (g:ℤ) z
  refine ⟨Int.gcdA x y*u,Int.gcdB x y*u,w,?_⟩
  have hg' := Int.gcd_eq_gcd_ab x y
  have hh := Int.gcd_eq_gcd_ab (g:ℤ) z
  change (g:ℤ)=_ at hg'
  change (h:ℤ)=g*u+z*w at hh
  dsimp only
  rw [h1] at hh
  norm_cast at hh
  linear_combination -hh - u*hg'
def evalRat (v : Triple) (a b : ℚ) : Q := ⟨a,b*v.1,b*v.2.1,b*v.2.2⟩
lemma eval_norm {n : ℕ} {v : Triple} (hv : v∈shell n) (a b : ℚ) :
    normSq (evalRat v a b)=a^2+n*b^2 := by
  have h := shell_norm hv
  have hh : (v.1:ℚ)^2+(v.2.1:ℚ)^2+(v.2.2:ℚ)^2=n := by exact_mod_cast h
  rw [normSq_def']; dsimp [evalRat]; linear_combination b^2*hh
lemma int_coords {q : Q} (hq : q∈order) :
    ∃ A B C D : ℤ, (A:ℚ)=q.re ∧ (B:ℚ)=q.imI ∧ (C:ℚ)=q.imJ ∧ (D:ℚ)=q.imK := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := hq
  exact ⟨a,b,c,d,rfl,rfl,rfl,rfl⟩
/-- The embedding of ℤ[√−n] given by a primitive vector is optimal in the Lipschitz order. -/
lemma optimal {n : ℕ} (hs : Squarefree n) {v : Triple} (hv : v∈shell n) (a b : ℚ) :
    evalRat v a b∈order ↔ (∃ x : ℤ, a=x) ∧ (∃ y : ℤ, b=y) := by
  constructor
  · intro h
    obtain ⟨i,j,k,hi⟩ := primitive hs hv
    obtain ⟨A,B,C,D,hA,hB,hC,hD⟩ := int_coords h
    dsimp only [evalRat] at hA hB hC hD
    have hi' : (v.1:ℚ)*i+(v.2.1:ℚ)*j+(v.2.2:ℚ)*k=1 := by exact_mod_cast hi
    refine ⟨⟨A,hA.symm⟩,⟨i*B+j*C+k*D,?_⟩⟩
    push_cast
    linear_combination -(i:ℚ)*hB-(j:ℚ)*hC-(k:ℚ)*hD-b*hi'
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    exact embed_integral n v hv ⟨a,b⟩
lemma centralizer {n : ℕ} (hs : Squarefree n) {v : Triple} (hv : v∈shell n) (q : Q)
    (h : q*pure v=pure v*q) : ∃ b : ℚ, q=evalRat v q.re b := by
  obtain ⟨i,j,k,hi⟩ := primitive hs hv
  have hi' : (v.1:ℚ)*i+(v.2.1:ℚ)*j+(v.2.2:ℚ)*k=1 := by exact_mod_cast hi
  have e₁ := congrArg QuaternionAlgebra.imI h
  have e₂ := congrArg QuaternionAlgebra.imJ h
  have e₃ := congrArg QuaternionAlgebra.imK h
  rw [Quaternion.imI_mul,Quaternion.imI_mul] at e₁
  rw [Quaternion.imJ_mul,Quaternion.imJ_mul] at e₂
  rw [Quaternion.imK_mul,Quaternion.imK_mul] at e₃
  dsimp [pure] at e₁ e₂ e₃
  refine ⟨i*q.imI+j*q.imJ+k*q.imK,?_⟩
  apply QuaternionAlgebra.ext
  · rfl
  · dsimp [evalRat]; linear_combination -q.imI*hi'+(j:ℚ)/2*e₃-(k:ℚ)/2*e₂
  · dsimp [evalRat]; linear_combination -q.imJ*hi'-(i:ℚ)/2*e₃+(k:ℚ)/2*e₁
  · dsimp [evalRat]; linear_combination -q.imK*hi'+(i:ℚ)/2*e₂-(j:ℚ)/2*e₁
lemma integral_centralizer {n : ℕ} (hs : Squarefree n) {v : Triple}
    (hv : v∈shell n) {q : Q} (hq : q∈order) (h : q*pure v=pure v*q) :
    ∃ z, q=embed n v hv z := by
  obtain ⟨b,hb⟩ := centralizer hs hv q h
  have hl : evalRat v q.re b ∈ order := hb ▸ hq
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := (optimal hs hv q.re b).mp hl
  refine ⟨⟨x,y⟩,?_⟩
  calc q = evalRat v q.re b := hb
       _ = _ := by rw [hx,hy]; rfl
end TunnellHurwitz
end

/- TunnellToricIntertwiners -/
section
namespace TunnellHurwitz
open TunnellShell Quaternion
lemma pure_square {n : ℕ} {v : Triple} (hv : v∈shell n) : pure v*pure v=-(n:Q) := by
  have h := congrArg (embed n v hv) (Zsqrtd.dmuld (d:=-(n:ℤ)))
  simpa only [map_mul,embed_root,map_intCast,map_neg,map_natCast,Int.cast_neg,Int.cast_natCast] using h
lemma intertwine {n : ℕ} (v w : Triple) (hv : v∈shell n) (hw : w∈shell n) :
    ∃ q∈order, q≠0 ∧ pure w*q=q*pure v := by
  by_cases h : pure w+pure v=0
  · have hw' : pure w= -pure v := eq_neg_of_add_eq_zero_left h
    obtain ⟨a,b,c⟩ := v
    by_cases hab : a=0 ∧ b=0
    · obtain ⟨rfl,rfl⟩ := hab
      let q : Q := pure (1,0,0)
      refine ⟨q,pure_mem _,fun he => ?_,?_⟩
      · have t := congrArg QuaternionAlgebra.imI he
        norm_num [q,pure] at t
      · rw [hw',neg_mul]
        apply QuaternionAlgebra.ext <;>
          simp only [Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg,
          Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
        all_goals simp [pure,q]
    · let q : Q := pure (-b,a,0)
      refine ⟨q,pure_mem _,fun he => ?_,?_⟩
      · apply hab
        have h1 := congrArg QuaternionAlgebra.imI he
        have h2 := congrArg QuaternionAlgebra.imJ he
        simp [q,pure] at h1 h2
        exact ⟨h2,h1⟩
      · rw [hw',neg_mul]
        apply QuaternionAlgebra.ext <;>
          simp only [Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg,
          Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
        all_goals simp [pure,q] <;> ring
  · exact ⟨pure w+pure v,order.add_mem (pure_mem _) (pure_mem _),h,
      by rw [mul_add,add_mul,pure_square hw,pure_square hv,add_comm]⟩
def intertwiner (v w : Triple) : AddSubgroup Q where
  carrier := {q | q∈order ∧ pure w*q=q*pure v}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,hea⟩ ⟨hb,heb⟩
    exact ⟨order.add_mem ha hb,by rw [mul_add,add_mul,hea,heb]⟩
  neg_mem' := by rintro a ⟨ha,he⟩; exact ⟨order.neg_mem ha,by rw [mul_neg,neg_mul,he]⟩
lemma intertwiner_comp {u v w : Triple} {a b : Q} (ha : a∈intertwiner v w) (hb : b∈intertwiner u v) :
    a*b∈intertwiner u w := by
  exact ⟨order.mul_mem ha.1 hb.1,by rw [←mul_assoc,ha.2,mul_assoc,hb.2,mul_assoc]⟩
end TunnellHurwitz
end

/- TunnellQuaternionSplit -/
section
namespace TunnellQuaternion
open Matrix Quaternion
variable {K : Type*} [Field K]
def matrixOf (a b : K) (x : Quaternion K) : Matrix (Fin 2) (Fin 2) K :=
  !![x.re + a*x.imJ + b*x.imK, x.imI+b*x.imJ-a*x.imK;
     -x.imI+b*x.imJ-a*x.imK, x.re-a*x.imJ-b*x.imK]
def splitHom (a b : K) (hab : a^2+b^2 = -1) : Quaternion K →+* Matrix (Fin 2) (Fin 2) K where
  toFun := matrixOf a b
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring
  map_mul' x y := by
    have hb : b^2= -1-a^2 := by linear_combination hab
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixOf,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf <;> rw [hb] <;> ring
lemma split_det (a b : K) (hab : a^2+b^2 = -1) (x : Quaternion K) :
    (splitHom a b hab x).det = normSq x := by
  change (matrixOf a b x).det = _
  simp [Matrix.det_fin_two,matrixOf,normSq_def']
  linear_combination -(x.imJ^2+x.imK^2)*hab
lemma split_trace (a b : K) (hab : a^2+b^2 = -1) (x : Quaternion K) :
    (splitHom a b hab x).trace = 2*x.re := by
  change (matrixOf a b x).trace = _
  simp [Matrix.trace_fin_two,matrixOf]
  ring
lemma split_star (a b : K) (hab : a^2+b^2 = -1) (x : Quaternion K) :
    splitHom a b hab (star x) = (splitHom a b hab x).adjugate := by
  change matrixOf a b (star x) = (matrixOf a b x).adjugate
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring
def quaternionOf (a b : K) (m : Matrix (Fin 2) (Fin 2) K) : Quaternion K :=
  ⟨(m 0 0+m 1 1)/2,(m 0 1-m 1 0)/2,
    -(a*(m 0 0-m 1 1) + b*(m 0 1+m 1 0))/2,
    -(b*(m 0 0-m 1 1) - a*(m 0 1+m 1 0))/2⟩
lemma split_iso (a b : K) (hab : a^2+b^2 = -1) (htwo : (2:K) ≠ 0) :
    Function.Bijective (splitHom a b hab) := by
  have hb : b^2 = -1-a^2 := by linear_combination hab
  have left : Function.LeftInverse (quaternionOf a b) (splitHom a b hab) := by
    intro x
    change quaternionOf a b (matrixOf a b x) = x
    ext <;> dsimp [matrixOf,quaternionOf] <;> field_simp <;> ring_nf <;> rw [hb] <;> ring
  have right : Function.RightInverse (quaternionOf a b) (splitHom a b hab) := by
    intro M
    change matrixOf a b (quaternionOf a b M) = M
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp [matrixOf,quaternionOf] <;> field_simp <;> ring_nf <;> rw [hb] <;> ring
  exact ⟨left.injective,right.surjective⟩
lemma exists_splitting (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ a b : ZMod p, a^2+b^2 = -1 ∧ (2:ZMod p) ≠ 0 := by
  obtain ⟨a,b,ha,hb,h⟩ := Nat.sq_add_sq_zmodEq p (-1)
  refine ⟨a,b,?_,?_⟩
  · exact_mod_cast ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h)
  · intro he
    have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have := (Nat.dvd_prime Nat.prime_two).mp hh
    have := (Fact.out : p.Prime).ne_one
    tauto
end TunnellQuaternion
end

/- TunnellQuaternionLine -/
section
namespace TunnellQuaternion
open Matrix
variable {K : Type*} [Field K]
abbrev M2 (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev V2 (K : Type*) := Fin 2 → K
def inLine (l : Option K) (M : M2 K) : Prop :=
  match l with
  | none => ∀ j, M 0 j = 0
  | some r => ∀ j, M 1 j = r*M 0 j
def direction (l : Option K) : V2 K := match l with
  | none => ![0,1]
  | some r => ![1,r]
def rowOf (l : Option K) (M : M2 K) : V2 K := match l with
  | none => M 1
  | some _ => M 0
lemma line_factored {l : Option K} {M : M2 K} (h : inLine l M) :
    vecMulVec (direction l) (rowOf l M) = M := by
  ext i j
  cases l <;> fin_cases i <;> fin_cases j <;> simp_all [inLine,rowOf,direction,vecMulVec]
lemma line_mul {l : Option K} {M : M2 K} (h : inLine l M) (B : M2 K) :
    inLine l (M*B) := by
  cases l with
  | none => change ∀ j, M 0 j = 0 at h; intro j; simp [Matrix.mul_apply,h]
  | some r =>
    intro j
    change ∀ j, M 1 j=r*M 0 j at h
    simp [Matrix.mul_apply,h,mul_assoc,mul_add]
lemma line_smul {l : Option K} {M : M2 K} (h : inLine l M) (t : K) :
    inLine l (t • M) := by
  cases l with
  | none => change ∀ j, M 0 j = 0 at h; intro j; simp [h]
  | some r => intro j; change ∀ j, M 1 j = r*M 0 j at h; simp [h,mul_left_comm]
lemma det_line {l : Option K} {M : M2 K} (h : inLine l M) : M.det=0 := by
  cases l <;> simp_all [inLine, Matrix.det_fin_two] <;> ring
lemma line_unique (M : M2 K) (h : M≠0) (hd : M.det=0) : ∃! l, inLine l M := by
  by_cases h0 : ∀ j, M 0 j=0
  · refine ⟨none,h0,?_⟩
    rintro (_|r) he
    · rfl
    · change ∀ j, M 1 j=r*M 0 j at he; exfalso; apply h; ext i j; fin_cases i <;> simp [h0,he]
  · obtain ⟨j,hj⟩ := not_forall.mp h0
    refine ⟨some (M 1 j/M 0 j),?_,?_⟩
    · intro k
      rw [div_mul_eq_mul_div,eq_div_iff hj]
      rw [Matrix.det_fin_two] at hd
      fin_cases j <;> fin_cases k
      · rfl
      · change M 1 1 * M 0 0 = M 1 0 * M 0 1; linear_combination hd
      · change M 1 0 * M 0 1 = M 1 1 * M 0 0; linear_combination -hd
      · rfl
    · rintro (_|r) he
      · exact False.elim (hj (he j))
      · congr 1
        exact (eq_div_iff hj).mpr (he j).symm
lemma adj_mul_zero_iff {l : Option K} {A : M2 K} (hA : A≠0)
    (hdl : inLine l A) (B : M2 K) : A.adjugate * B = 0 ↔ inLine l B := by
  by_cases hr : rowOf l A = 0
  · have := line_factored hdl
    rw [hr, Matrix.vecMulVec_zero] at this
    exact False.elim (hA this.symm)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
  rw [Matrix.adjugate_fin_two]
  cases l with
  | none =>
    change ∀ j, A 0 j=0 at hdl
    change A 1 i ≠ 0 at hi
    constructor
    · intro h j
      have h₀ := congrArg (fun M:M2 K => M 0 j) h
      have h₁ := congrArg (fun M:M2 K => M 1 j) h
      simp [Matrix.mul_apply,Fin.sum_univ_two,hdl] at h₀ h₁
      fin_cases i <;> grind
    · intro h; change ∀ j, B 0 j=0 at h; ext i j; fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hdl,h]
  | some r =>
    change ∀ j, A 1 j=r*A 0 j at hdl
    change A 0 i ≠ 0 at hi
    constructor
    · intro h j
      have h₀ := congrArg (fun M:M2 K => M 0 j) h
      have h₁ := congrArg (fun M:M2 K => M 1 j) h
      simp [Matrix.mul_apply,Fin.sum_univ_two,hdl] at h₀ h₁
      fin_cases i
      · apply mul_left_cancel₀ hi
        change A 0 0 * B 1 j = A 0 0 * (r*B 0 j)
        linear_combination h₁
      · apply mul_left_cancel₀ hi
        change A 0 1 * B 1 j = A 0 1 * (r*B 0 j)
        linear_combination -h₀
    · intro h; change ∀ j, B 1 j=r*B 0 j at h
      ext i j; fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hdl,h] <;> ring
end TunnellQuaternion
end

/- TunnellQuaternionLift -/
section
namespace TunnellQuaternion
open Quaternion
def redFun (p : ℕ) (q : Quaternion ℤ) : Quaternion (ZMod p) := ⟨q.re,q.imI,q.imJ,q.imK⟩
def red (p : ℕ) : Quaternion ℤ →+* Quaternion (ZMod p) where
  toFun := redFun p
  map_add' x y := by apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add] <;> simp [redFun]
  map_mul' x y := by
    apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> simp [redFun]
  map_zero' := by ext <;> simp [redFun]
  map_one' := by ext <;> simp [redFun]
lemma red_apply (p : ℕ) (x : Quaternion ℤ) : red p x = redFun p x := rfl
lemma red_star (p : ℕ) (x : Quaternion ℤ) : red p (star x) = star (red p x) := by
  change redFun p (star x) = star (redFun p x)
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;> simp [redFun]
lemma red_norm (p : ℕ) (x : Quaternion ℤ) : ((normSq x:ℤ) : ZMod p) = normSq (red p x) := by
  rw [normSq_def',normSq_def']
  simp [red_apply,redFun]
lemma red_smul (p : ℕ) (t : ℤ) (x : Quaternion ℤ) :
    red p (t • x) = (t:ZMod p) • red p x := by
  change redFun p (t • x) = (t:ZMod p) • redFun p x
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul] <;> simp [redFun,smul_eq_mul]
lemma norm_smul (t : ℤ) (x : Quaternion ℤ) : normSq (t • x) = t^2*normSq x := by
  rw [← coe_mul_eq_smul, map_mul, normSq_coe]
lemma div_iff (m : ℕ) (q : Quaternion ℤ) : red m q = 0 ↔ ∃ v : Quaternion ℤ, q = (m:ℤ) • v := by
  constructor
  · intro h
    have hd (a : ℤ) (ha : (a:ZMod m)=0) : a=(m:ℤ)*(a/m) :=
      (Int.mul_ediv_cancel' (ZMod.intCast_zmod_eq_zero_iff_dvd a m |>.mp ha)).symm
    refine ⟨⟨q.re/m,q.imI/m,q.imJ/m,q.imK/m⟩,?_⟩
    cases q with | mk a b c d =>
      exact QuaternionAlgebra.ext (hd a (congrArg (fun q : Quaternion (ZMod m) => q.re) h)) (hd b (congrArg (fun q : Quaternion (ZMod m) => q.imI) h))
        (hd c (congrArg (fun q : Quaternion (ZMod m) => q.imJ) h)) (hd d (congrArg (fun q : Quaternion (ZMod m) => q.imK) h))
  · rintro ⟨v,rfl⟩
    rw [red_smul]; simp
def lift (m : ℕ) (x : Quaternion (ZMod m)) : Quaternion ℤ :=
  ⟨x.re.valMinAbs,x.imI.valMinAbs,x.imJ.valMinAbs,x.imK.valMinAbs⟩
@[simp] lemma red_lift (m : ℕ) (x : Quaternion (ZMod m)) : red m (lift m x)=x := by
  change redFun m (lift m x)=x
  apply QuaternionAlgebra.ext <;> dsimp only [redFun,lift] <;> simp
lemma norm_lift_lt {m : ℕ} [NeZero m] (hm : Odd m) (x : Quaternion (ZMod m)) :
    normSq (lift m x) < (m:ℤ)^2 := by
  have hn : 0<(m:ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have h (a : ZMod m) : 4*a.valMinAbs^2 < (m:ℤ)^2 := by
    obtain ⟨hl,hu⟩ := a.valMinAbs_mem_Ioc
    have hm' := hm
    rcases hm' with ⟨k,hk⟩
    have hu2 : a.valMinAbs*2 < (m:ℤ) := by omega
    nlinarith [mul_pos (sub_pos.mpr hu2) (by linarith [hl] : 0<(m:ℤ)+a.valMinAbs*2)]
  rw [normSq_def']
  dsimp only [lift]
  linarith [h x.re,h x.imI,h x.imJ,h x.imK]
lemma even_descent (x : Quaternion ℤ) (h : Even (normSq x)) :
    ∃ r : Quaternion ℤ, normSq r=2 ∧ red 2 (x*r)=0 := by
  let i : Quaternion ℤ := ⟨1,1,0,0⟩
  let j : Quaternion ℤ := ⟨1,0,1,0⟩
  let k : Quaternion ℤ := ⟨1,0,0,1⟩
  have ee : normSq (red 2 x)=0 := by rw [←red_norm]; exact h.intCast_zmod_two
  letI : DecidableEq (Quaternion (ZMod 2)) := (Quaternion.equivProd _).decidableEq
  have claim : ∀ w : Quaternion (ZMod 2), normSq w=0 →
      w*red 2 i=0 ∨ w*red 2 j=0 ∨ w*red 2 k=0 := by
    intro ⟨a,b,c,d⟩
    revert a b c d
    decide
  rcases claim _ ee with h|h|h
  · exact ⟨i,by decide, by simpa using h⟩
  · exact ⟨j,by decide, by simpa using h⟩
  · exact ⟨k,by decide, by simpa using h⟩
theorem find_generator {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (S : Set (Quaternion (ZMod p)))
    (hS : ∀ a ∈ S, ∀ b, a*b ∈ S)
    (hSc : ∀ (r : ZMod p) a, a ∈ S → r • a ∈ S)
    (hzero : ∀ a ∈ S, normSq a=0) (hne : ∃ a ∈ S, a≠0) :
    ∃ q : Quaternion ℤ, normSq q = p ∧ red p q ∈ S := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two ho
  have initial : ∃ m : ℕ, 0 < m ∧ m < p ∧ ∃ x : Quaternion ℤ, normSq x = (m:ℤ)*p ∧ red p x ∈ S := by
    obtain ⟨a,ha,ha0⟩ := hne
    let x := lift p a
    have hr : red p x = a := red_lift p a
    have hd : (p:ℤ) ∣ normSq x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by rw [red_norm,hr,hzero _ ha])
    obtain ⟨v,hv⟩ := hd
    have hx : 0 < normSq x := (normSq_nonneg (a:=x)).lt_of_ne' (normSq_ne_zero.mpr
      (fun he => ha0 (by rw [←hr,he,map_zero])))
    have hpos : 0 < v := pos_of_mul_pos_right (hv ▸ hx) (by positivity : (0:ℤ) ≤ p)
    have hlt := norm_lift_lt hodd a
    change normSq x < (p:ℤ)^2 at hlt
    refine ⟨v.toNat,by omega,?_,x,?_,hr ▸ ha⟩
    · rw [hv,sq] at hlt
      have := lt_of_mul_lt_mul_left hlt (by positivity : (0:ℤ) ≤ p)
      omega
    · rw [Int.toNat_of_nonneg hpos.le,hv,mul_comm]
  obtain ⟨m,⟨hm0,hmp,x,hx,hxs⟩,minimal⟩ := Nat.findX initial
  by_cases hm1 : m=1
  · subst m; exact ⟨x,by simpa using hx,hxs⟩
  have hm : 1 < m := by omega
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hm0' : (0:ℤ) < m := by exact_mod_cast hm0
  have preserve {d : ℕ} (hd : 0 < d) (hdp : d < p) {r y : Quaternion ℤ}
      (hy : x*r = (d:ℤ) • y) : red p y ∈ S := by
    have hd0 : (d:ZMod p)≠0 := fun hh =>
      have hh' := (ZMod.natCast_eq_zero_iff _ _).mp hh
      (Nat.not_dvd_of_pos_of_lt hd hdp) hh'
    have hs := hS _ hxs (red p r)
    rw [←map_mul,hy,red_smul] at hs
    have := hSc ((d:ZMod p)⁻¹) _ hs
    simpa [smul_smul,hd0] using this
  exfalso
  by_cases he : Even m
  · obtain ⟨u,hu⟩ := he
    have hx2 : Even (normSq x) := by rw [hx]; exact (by exact_mod_cast (show Even m from ⟨u,hu⟩) : Even (m:ℤ)).mul_right _
    obtain ⟨r,hr,hr0⟩ := even_descent x hx2
    obtain ⟨y,hy⟩ := (div_iff 2 _).mp hr0
    have hnorm := congrArg normSq hy
    rw [map_mul,hx,hr,norm_smul] at hnorm
    have hu' : (m:ℤ)=u+u := by exact_mod_cast hu
    refine minimal u (by omega) ⟨by omega,by omega,y,?_,preserve (d:=2) (by decide) (by omega) hy⟩
    norm_num at hnorm
    nlinarith [congrArg (fun k:ℤ => k*p) hu']
  · have hmOdd := Nat.not_even_iff_odd.mp he
    letI : NeZero m := ⟨hm0.ne'⟩
    let r := lift m (red m x)
    have hr : red m r = red m x := red_lift m _
    have hm_norm : ((normSq x:ℤ):ZMod m)=0 := by simp [hx]
    have hd : (m:ℤ) ∣ normSq r := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      rw [red_norm,hr,←red_norm]; exact hm_norm)
    obtain ⟨u,hu⟩ := hd
    have hr0 : r≠0 := by
      intro hz
      have hz' : red m x=0 := by rw [←hr,hz,map_zero]
      obtain ⟨w,hw⟩ := (div_iff m x).mp hz'
      rw [hw,norm_smul] at hx
      have hdiv : (m:ℤ) ∣ p := ⟨normSq w,by
        apply mul_left_cancel₀ hm0'.ne' (b := (p:ℤ))
        nlinarith [hx]⟩
      have hdvd : m ∣ p := by exact_mod_cast hdiv
      rcases (Nat.dvd_prime hp).mp hdvd with ee|ee <;> omega
    have hupos : 0 < u := pos_of_mul_pos_right (hu ▸ (normSq_nonneg (a:=r)).lt_of_ne' (normSq_ne_zero.mpr hr0)) hm0'.le
    have hless := norm_lift_lt hmOdd (red m x)
    change normSq r < (m:ℤ)^2 at hless
    rw [hu,sq] at hless
    have huLt := lt_of_mul_lt_mul_left hless hm0'.le
    have hz : red m (x*star r)=0 := by
      rw [map_mul,red_star,hr,self_mul_star,←red_norm,hm_norm,coe_zero]
    obtain ⟨y,hy⟩ := (div_iff m _).mp hz
    have hnorm := congrArg normSq hy
    rw [map_mul,normSq_star,norm_smul,hx,hu] at hnorm
    refine minimal u.toNat (by omega) ⟨by omega,by omega,y,?_,preserve hm0 hmp hy⟩
    rw [Int.toNat_of_nonneg hupos.le]
    apply mul_left_cancel₀ (pow_ne_zero 2 hm0'.ne') (b := normSq y)
    linear_combination -hnorm
end TunnellQuaternion
end

/- TunnellQuaternionModel -/
section
namespace TunnellQuaternion
open Matrix Quaternion
variable {p : ℕ} [Fact p.Prime]
structure Model (p : ℕ) where
  f : Quaternion (ZMod p) ≃+* M2 (ZMod p)
  det (x) : (f x).det=normSq x
  trace (x) : (f x).trace=2*x.re
  bar (x) : f (star x) = (f x).adjugate
  smul (t : ZMod p) (x) : f (t • x)=t • f x
noncomputable def localModel (hp : p≠2) : Model p := Classical.choice <| by
  classical
  obtain ⟨a,b,hab,h2⟩ := exists_splitting p hp
  refine ⟨?_⟩
  exact ⟨RingEquiv.ofBijective (splitHom a b hab) (split_iso a b hab h2),split_det a b hab,
    split_trace a b hab,split_star a b hab,fun t x => by
      change matrixOf a b (t • x) = t • matrixOf a b x
      ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring⟩
variable (M : Model p)
def residue : Quaternion ℤ →+* M2 (ZMod p) := M.f.toRingHom.comp (red p)
lemma residue_zero (x : Quaternion ℤ) : residue M x = 0 ↔ red p x = 0 :=
  M.f.map_eq_zero_iff
lemma residue_star (x : Quaternion ℤ) : residue M (star x) = (residue M x).adjugate := by
  change M.f (red p (star x)) = _
  rw [red_star,M.bar]
  rfl
lemma residue_det (x : Quaternion ℤ) : (residue M x).det = (normSq x : ℤ) :=
  (M.det _).trans (red_norm p x).symm
lemma norm_prime_nonzero {x : Quaternion ℤ} (hx : normSq x = p) : residue M x ≠ 0 := by
  intro h
  obtain ⟨v,hv⟩ := (div_iff p x).mp ((residue_zero M x).mp h)
  have pp := Fact.out (p:=p.Prime)
  have hh := congrArg normSq hv
  rw [hx,norm_smul,pow_two,mul_assoc] at hh
  have eq := mul_left_cancel₀ (by exact_mod_cast pp.ne_zero : (p:ℤ)≠0)
    (show (p:ℤ)*1=p*((p:ℤ)*normSq v) by simpa using hh)
  have hd : (p:ℤ) ∣ 1 := ⟨_,eq⟩
  have hdn : p ∣ 1 := by exact_mod_cast hd
  exact pp.not_dvd_one hdn
lemma exists_at_line (hp : p≠2) (l : Option (ZMod p)) :
    ∃ x : Quaternion ℤ, normSq x = p ∧ inLine l (residue M x) := by
  let S := {a : Quaternion (ZMod p) | inLine l (M.f a)}
  apply find_generator Fact.out hp S
  · intro a ha b; change inLine l (M.f (a*b)); rw [map_mul]; exact line_mul ha _
  · intro r a ha; change inLine l (M.f (r • a)); rw [M.smul]; exact line_smul ha _
  · intro a ha; rw [←M.det]; exact det_line ha
  · let B : M2 (ZMod p) := vecMulVec (direction l) ![1,0]
    refine ⟨M.f.symm B,?_,?_⟩
    · change inLine l (M.f (M.f.symm B))
      rw [M.f.apply_symm_apply]
      cases l <;> intro j <;> fin_cases j <;> simp [B,vecMulVec,direction]
    · intro h
      have := congrArg M.f h
      rw [M.f.apply_symm_apply,map_zero] at this
      cases l with
      | none => simpa [B,vecMulVec,direction] using congrArg (fun m:M2 (ZMod p) => m 1 0) this
      | some r => simpa [B,vecMulVec,direction] using congrArg (fun m:M2 (ZMod p) => m 0 0) this
lemma scalar_cancel (d : ℤ) (hd : d≠0) {x y : Quaternion ℤ} (h : d • x = d • y) : x=y := by
  apply QuaternionAlgebra.ext
  all_goals
    first
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.re) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imI) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imJ) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imK) h)
lemma divide_left {q w : Quaternion ℤ} (hq : normSq q=p) {l : Option (ZMod p)}
    (hl : inLine l (residue M q)) (hw : inLine l (residue M w)) :
    ∃ x, w=q*x := by
  have hz := (adj_mul_zero_iff (norm_prime_nonzero M hq) hl (residue M w)).mpr hw
  rw [←residue_star,←map_mul,residue_zero] at hz
  obtain ⟨x,hx⟩ := (div_iff p _).mp hz
  refine ⟨x,?_⟩
  apply scalar_cancel (p:ℤ) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have he := congrArg (q*·) hx
  simpa only [←mul_assoc,self_mul_star,hq,coe_mul_eq_smul,Algebra.mul_smul_comm] using he
lemma same_line_iff {q w : Quaternion ℤ} (hq : normSq q=p) (hw : normSq w=p)
    {l : Option (ZMod p)} (hl : inLine l (residue M q)) :
    inLine l (residue M w) ↔ ∃ u : Quaternion ℤ, normSq u=1 ∧ w=q*u := by
  constructor
  · intro hh
    obtain ⟨u,hu⟩ := divide_left M hq hl hh
    have h := hw
    rw [hu,map_mul,hq] at h
    refine ⟨u,?_,hu⟩
    apply mul_left_cancel₀ (by exact_mod_cast (Fact.out:p.Prime).ne_zero : (p:ℤ)≠0)
    simpa using h
  · rintro ⟨u,_,rfl⟩; rw [map_mul]; exact line_mul hl _
end TunnellQuaternion
end

/- TunnellQuaternionOrbit -/
section
namespace TunnellQuaternion
open Finset Quaternion TunnellShell
abbrev QInt := Quaternion ℤ
lemma normSq_mk (a b c d : ℤ) : Quaternion.normSq (⟨a,b,c,d⟩:QInt) = a^2+b^2+c^2+d^2 := Quaternion.normSq_def' _
abbrev coordsEquiv := Quaternion.equivProd ℤ
noncomputable def quatShell (N : ℕ) : Finset QInt :=
  let I := Icc (-(N:ℤ)) (N:ℤ)
  ((I ×ˢ (I ×ˢ (I ×ˢ I))).map coordsEquiv.symm.toEmbedding).filter (fun q => Quaternion.normSq q=N)
@[simp] lemma mem_quatShell {q : QInt} {N : ℕ} : q ∈ quatShell N ↔ Quaternion.normSq q=N := by
  simp only [quatShell,mem_filter,mem_map_equiv]
  refine ⟨And.right,fun hn => ⟨?_,hn⟩⟩
  rw [Quaternion.normSq_def'] at hn
  obtain ⟨a,b,c,d⟩ := q
  change a^2+b^2+c^2+d^2 = (N:ℤ) at hn
  simp only [mem_product,mem_Icc]
  change (- (N:ℤ) ≤ a ∧ a ≤ N) ∧ (- (N:ℤ) ≤ b ∧ b ≤ N) ∧
    (- (N:ℤ) ≤ c ∧ c ≤ N) ∧ - (N:ℤ) ≤ d ∧ d ≤ N
  have hb (x : ℤ) (h : x^2 ≤ N) : -(N:ℤ) ≤ x ∧ x ≤ N := by
    constructor <;> by_contra! he
    · have := mul_nonneg_of_nonpos_of_nonpos (by omega : x ≤ 0) (by omega : x+1 ≤ 0)
      nlinarith
    · have := mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ x-1)
      nlinarith
  exact ⟨hb _ (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c])⟩
def pure (v : Triple) : QInt := ⟨0,v.1,v.2.1,v.2.2⟩
def vec (q : QInt) : Triple := (q.imI,q.imJ,q.imK)
def rotate (q : QInt) (v : Triple) : Triple := vec (q*pure v*star q)
lemma rotate_apply (a b c d x y z : ℤ) :
    rotate ⟨a,b,c,d⟩ (x,y,z) =
      ((a^2+b^2-c^2-d^2)*x+2*(b*c-a*d)*y+2*(b*d+a*c)*z,
       2*(b*c+a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d-a*b)*z,
       2*(b*d-a*c)*x+2*(c*d+a*b)*y+(a^2-b^2-c^2+d^2)*z) := by
  suffices h : ∀ (q : QInt) (v : Triple), rotate q v =
      ((q.re^2+q.imI^2-q.imJ^2-q.imK^2)*v.1+2*(q.imI*q.imJ-q.re*q.imK)*v.2.1+2*(q.imI*q.imK+q.re*q.imJ)*v.2.2,
       2*(q.imI*q.imJ+q.re*q.imK)*v.1+(q.re^2-q.imI^2+q.imJ^2-q.imK^2)*v.2.1+2*(q.imJ*q.imK-q.re*q.imI)*v.2.2,
       2*(q.imI*q.imK-q.re*q.imJ)*v.1+2*(q.imJ*q.imK+q.re*q.imI)*v.2.1+(q.re^2-q.imI^2-q.imJ^2+q.imK^2)*v.2.2) from h _ _
  intro q v
  ext <;> simp only [rotate,vec,Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;> simp [pure] <;> ring
end TunnellQuaternion
end

/- TunnellShellFibers -/
section
namespace TunnellShellFibers
open Finset TunnellShell
def divisible (p : ℕ) (v : Triple) : Prop := (p:ℤ) ∣ v.1 ∧ (p:ℤ) ∣ v.2.1 ∧ (p:ℤ) ∣ v.2.2
end TunnellShellFibers
end

/- TunnellQuaternionIncidence -/
section
namespace TunnellQuaternion
open Quaternion Finset TunnellShell
lemma norm_pure (v : Triple) : Quaternion.normSq (pure v)=TunnellShell.normSq v := by
  rw [Quaternion.normSq_def']
  change (0:ℤ)^2+v.1^2+v.2.1^2+v.2.2^2=_
  simp [TunnellShell.normSq]
variable {p : ℕ} [Fact p.Prime] (M : Model p)
lemma residue_trace (w : QInt) : (residue M w).trace=2*(w.re:ZMod p) :=
  M.trace _
lemma residue_pure_zero (v : Triple) :
    residue M (pure v)=0 ↔ TunnellShellFibers.divisible p v := by
  rw [residue_zero]
  constructor
  · intro h
    refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg QuaternionAlgebra.imI h),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg QuaternionAlgebra.imJ h),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg QuaternionAlgebra.imK h)⟩
  · rintro ⟨a,b,c⟩
    apply QuaternionAlgebra.ext
    · exact Int.cast_zero
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr a
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr b
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr c
end TunnellQuaternion
end

/- TunnellToricOddLocal -/
section
namespace TunnellToricLocal
open Matrix TunnellQuaternion
variable {K : Type*} [Field K]
def cyclicBasis (x y : K) (A : M2 K) : M2 K :=
  !![x,A 0 0*x+A 0 1*y;y,A 1 0*x+A 1 1*y]
lemma cyclic_exists (A : M2 K) (h2 : (2:K)≠0) (hn : A≠0) (ht : A.trace=0) :
    ∃ x y : K, (cyclicBasis x y A).det ≠ 0 := by
  by_contra! h
  have h1 := h 1 0
  have h2' := h 0 1
  have h3 := h 1 1
  simp only [cyclicBasis,det_fin_two,of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_sub,neg_eq_zero] at h1 h2' h3
  have htt : A 0 0+A 1 1=0 := by simpa [Matrix.trace,Fin.sum_univ_two] using ht
  have hd : A 0 0=0 := (mul_eq_zero.mp (show 2*A 0 0=0 by linear_combination htt - h3 - h2' + h1)).resolve_left h2
  apply hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all
lemma cyclic_action (A : M2 K) (ht : A.trace=0) (x y : K) :
    A*cyclicBasis x y A = cyclicBasis x y A*!![0,-A.det;1,0] := by
  have htt : A 0 0+A 1 1=0 := by simpa [Matrix.trace,Fin.sum_univ_two] using ht
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [cyclicBasis,det_fin_two,mul_apply,Fin.sum_univ_two]
  all_goals first | linear_combination (A 0 0*x+A 0 1*y)*htt | linear_combination (A 1 0*x+A 1 1*y)*htt
lemma matrix_intertwiner (V W : M2 K) (h2 : (2:K)≠0) (hv : V≠0) (hw : W≠0)
    (htv : V.trace=0) (htw : W.trace=0) (hd : V.det=W.det) :
    ∃ S : M2 K, (W*S+S*V).det≠0 := by
  obtain ⟨x,y,hb⟩ := cyclic_exists V h2 hv htv
  obtain ⟨u,v,hc⟩ := cyclic_exists W h2 hw htw
  let B := cyclicBasis x y V
  let C := cyclicBasis u v W
  let J : M2 K := !![0,-V.det;1,0]
  let T : M2 K := !![0,1;0,0]
  have heB : V*B=B*J := cyclic_action V htv _ _
  have heC : W*C=C*J := by simpa [C,J,hd] using cyclic_action W htw u v
  have hIB : J*B⁻¹=B⁻¹*V := by
    have hu := (isUnit_iff_ne_zero.mpr hb : IsUnit B.det)
    calc J*B⁻¹ = B⁻¹*(B*J)*B⁻¹ := by simp [←mul_assoc,Matrix.nonsing_inv_mul B hu]
         _ = _ := by rw [←heB]; simp [mul_assoc,Matrix.mul_nonsing_inv B hu]
  have hJT : J*T+T*J=1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [J,T,mul_apply,Fin.sum_univ_two]
  refine ⟨C*T*B⁻¹,?_⟩
  have h : W*(C*T*B⁻¹)+C*T*B⁻¹*V=C*B⁻¹ := by
    calc _=C*(J*T+T*J)*B⁻¹ := by
           rw [mul_add,add_mul]
           simp only [mul_assoc]
           rw [←hIB]
           simp only [←mul_assoc,heC]
         _=_ := by rw [hJT,mul_one]
  rw [h,det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
  exact mul_ne_zero hc (inv_ne_zero hb)
variable {p : ℕ} [Fact p.Prime]
lemma residue_surj (M : Model p) (S : M2 (ZMod p)) :
    residue M (lift p (M.f.symm S))=S := by
  change M.f (red p (lift p (M.f.symm S)))=S
  rw [red_lift,M.f.apply_symm_apply]
lemma residue_nonzero (M : Model p) {n : ℕ} (hs : Squarefree n) {v : TunnellShell.Triple}
    (hv : v∈TunnellShell.shell n) : residue M (TunnellQuaternion.pure v)≠0 := by
  intro hz
  obtain ⟨hx,hy,hz⟩ := (residue_pure_zero M v).mp hz
  obtain ⟨a,b,c,he⟩ := TunnellHurwitz.primitive hs hv
  have hdiv : (p:ℤ)∣1 := he ▸ dvd_add (dvd_add (dvd_mul_of_dvd_left hx a) (dvd_mul_of_dvd_left hy b)) (dvd_mul_of_dvd_left hz c)
  exact (Fact.out : p.Prime).not_dvd_one (by exact_mod_cast hdiv)
lemma coprime_intertwiner (hp : p≠2) {n : ℕ} (hs : Squarefree n) (v w : TunnellShell.Triple)
    (hv : v∈TunnellShell.shell n) (hw : w∈TunnellShell.shell n) :
    ∃ q : Quaternion ℤ, TunnellQuaternion.pure w*q=q*TunnellQuaternion.pure v ∧ ¬ (p:ℤ) ∣ Quaternion.normSq q := by
  let M := localModel hp
  let V := residue M (TunnellQuaternion.pure v)
  let W := residue M (TunnellQuaternion.pure w)
  have ht (u : TunnellShell.Triple) : (residue M (TunnellQuaternion.pure u)).trace=0 := by
    rw [residue_trace]; simp [TunnellQuaternion.pure]
  have hd : V.det=W.det := by
    change (residue M _).det=(residue M _).det
    rw [residue_det,residue_det,norm_pure,norm_pure,(TunnellShell.mem_shell.mp hv).1,(TunnellShell.mem_shell.mp hw).1]
  have h2 : (2:ZMod p)≠0 := by
    intro hh
    have hp2 : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hh)
    exact hp ((Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left (Fact.out : p.Prime).ne_one)
  obtain ⟨S,hS⟩ := matrix_intertwiner V W h2 (residue_nonzero M hs hv) (residue_nonzero M hs hw) (ht v) (ht w) hd
  let s := lift p (M.f.symm S)
  let q := TunnellQuaternion.pure w*s+s*TunnellQuaternion.pure v
  have he (u : TunnellShell.Triple) (hu : u∈TunnellShell.shell n) : TunnellQuaternion.pure u*TunnellQuaternion.pure u=-(n:Quaternion ℤ) := by
    have hm : star (TunnellQuaternion.pure u) = -TunnellQuaternion.pure u := by
      apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg,
        Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;> simp [TunnellQuaternion.pure]
    have hn := Quaternion.self_mul_star (TunnellQuaternion.pure u)
    rw [hm,mul_neg,norm_pure,(TunnellShell.mem_shell.mp hu).1] at hn
    simpa only [neg_neg,Quaternion.coe_natCast] using congrArg Neg.neg hn
  refine ⟨q,?_,?_⟩
  · dsimp only [q]
    rw [mul_add,add_mul,←mul_assoc,he w hw,mul_assoc s,he v hv,mul_assoc,neg_mul,mul_neg]
    rw [Nat.cast_comm,add_comm]
  · intro h
    apply hS
    have hq : residue M q=W*S+S*V := by simp only [q,map_add,map_mul,s,residue_surj,W,V]
    rw [←hq,residue_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
end TunnellToricLocal
end

/- TunnellToricTwoLocal -/
section
namespace TunnellToricLocal
open TunnellHurwitz TunnellShell Quaternion
def rat (a : Quaternion ℤ) : Q := ⟨a.re,a.imI,a.imJ,a.imK⟩
lemma rat_mul (a b : Quaternion ℤ) : rat (a*b)=rat a*rat b := by
  apply QuaternionAlgebra.ext
  all_goals
    first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] | rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]
    dsimp only [rat]
    simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,Int.cast_sub,Int.cast_mul,Int.cast_add]
lemma rat_norm (a : Quaternion ℤ) : Quaternion.normSq (rat a)=((Quaternion.normSq a:ℤ):ℚ) := by
  rw [Quaternion.normSq_def',Quaternion.normSq_def']; simp [rat]
lemma rat_mem (a : Quaternion ℤ) : rat a∈order := integer_coords _ _ _ _
lemma mem_rat {q : Q} (hq : q∈order) : ∃ a : Quaternion ℤ, rat a=q := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := hq
  exact ⟨⟨a,b,c,d⟩,rfl⟩
/-- Three odd numbers with product 1 modulo 4: an even number of them is 3 modulo 4. -/
lemma orientation_residues (a b c : ℤ) (ha : a%2=1) (hb : b%2=1) (hc : c%2=1) (h : (a*b*c)%4=1) :
    a%4+b%4+c%4=3 ∨ a%4+b%4+c%4=7 := by
  have e : (a*b*c)%4=((a%4)*(b%4)%4*(c%4))%4 := by rw [Int.mul_emod,Int.mul_emod a b]
  have ha' : a%4=1 ∨ a%4=3 := by omega
  have hb' : b%4=1 ∨ b%4=3 := by omega
  have hc' : c%4=1 ∨ c%4=3 := by omega
  rw [e] at h
  rcases ha' with x|x <;> rcases hb' with y|y <;> rcases hc' with z|z <;> rw [x,y,z] at h ⊢ <;> omega
/-- Two sphere vectors of the same orientation have an intertwiner of odd norm in the Lipschitz order:
half the sum of the two pure quaternions. -/
theorem odd_intertwiner {n : ℕ} (hn : n%8=3) (v w : Triple) (hv : v∈shell n) (hw : w∈shell n) :
    ∃ q∈intertwiner v w, ∃ N : ℕ, Quaternion.normSq q=N ∧ Odd N := by
  obtain ⟨v₁,v₂,v₃⟩ := odd_coordinates hn (shell_norm hv)
  obtain ⟨w₁,w₂,w₃⟩ := odd_coordinates hn (shell_norm hw)
  have ov := orientation_residues _ _ _ v₁ v₂ v₃ (mem_shell.mp hv).2
  have ow := orientation_residues _ _ _ w₁ w₂ w₃ (mem_shell.mp hw).2
  let a := (v.1+w.1)/2
  let b := (v.2.1+w.2.1)/2
  let c := (v.2.2+w.2.2)/2
  have ea : 2*a=v.1+w.1 := by dsimp only [a]; omega
  have eb : 2*b=v.2.1+w.2.1 := by dsimp only [b]; omega
  have ec : 2*c=v.2.2+w.2.2 := by dsimp only [c]; omega
  have hodd : (a+b+c)%2=1 := by omega
  let q : Q := ⟨0,a,b,c⟩
  have hq : q∈order := integer_coords 0 a b c
  have h2q : (2:ℚ) • q=TunnellHurwitz.pure w+TunnellHurwitz.pure v := by
    have ea' : (2:ℚ)*a=v.1+w.1 := by exact_mod_cast ea
    have eb' : (2:ℚ)*b=v.2.1+w.2.1 := by exact_mod_cast eb
    have ec' : (2:ℚ)*c=v.2.2+w.2.2 := by exact_mod_cast ec
    apply QuaternionAlgebra.ext <;>
      simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
        Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,smul_eq_mul] <;>
      dsimp only [q,TunnellHurwitz.pure] <;> push_cast <;> linarith
  have hint : TunnellHurwitz.pure w*q=q*TunnellHurwitz.pure v := by
    apply smul_right_injective Q (by norm_num : (2:ℚ)≠0)
    change (2:ℚ) • (TunnellHurwitz.pure w*q)=(2:ℚ) • (q*TunnellHurwitz.pure v)
    rw [←Algebra.mul_smul_comm,←smul_mul_assoc,h2q,mul_add,add_mul,pure_square hw,pure_square hv,add_comm]
  refine ⟨q,⟨hq,hint⟩,(a^2+b^2+c^2).toNat,?_,?_⟩
  · rw [Quaternion.normSq_def']
    have h0 : 0≤a^2+b^2+c^2 := by positivity
    have e : ((a^2+b^2+c^2).toNat:ℤ)=a^2+b^2+c^2 := Int.toNat_of_nonneg h0
    have e' := congrArg (fun t:ℤ => (t:ℚ)) e
    push_cast at e'
    dsimp only [q]
    linarith
  · have h0 : 0≤a^2+b^2+c^2 := by positivity
    have par (x : ℤ) : x^2%2=x%2 := by
      rcases Int.emod_two_eq_zero_or_one x with h|h <;> rw [pow_two,Int.mul_emod,h] <;> norm_num
    have hp : (a^2+b^2+c^2)%2=1 := by have := par a; have := par b; have := par c; omega
    rw [Nat.odd_iff]; omega
lemma local_prime (p n : ℕ) (hp : p.Prime) (hn : Squarefree n) (h2 : n%8=3)
    (v w : Triple) (hv : v∈shell n) (hw : w∈shell n) :
    ∃ q∈intertwiner v w, ∃ N : ℤ, Quaternion.normSq q=(N:ℚ) ∧ ¬(p:ℤ)∣N := by
  by_cases hp2 : p=2
  · subst p
    obtain ⟨q,hq,N,hN,ho⟩ := odd_intertwiner h2 v w hv hw
    exact ⟨q,hq,N,by simpa using hN,by exact_mod_cast (Nat.not_even_iff_odd.mpr ho : ¬Even N) ∘ (fun h : (2:ℕ)∣N => even_iff_two_dvd.mpr h)⟩
  · letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨q,he,hd⟩ := coprime_intertwiner hp2 hn v w hv hw
    refine ⟨rat q,⟨integer_coords _ _ _ _,?_⟩,_,rat_norm _,hd⟩
    have h := congrArg rat he
    simp only [rat_mul] at h
    exact h
def norms (v w : Triple) : Set ℤ := {N | ∃ q∈intertwiner v w, Quaternion.normSq q=(N:ℚ)}
lemma norm_ideal_top {n : ℕ} (hn : Squarefree n) (h2 : n%8=3)
    (v w : Triple) (hv : v∈shell n) (hw : w∈shell n) : Ideal.span (norms v w)=⊤ := by
  let I := Ideal.span (norms v w)
  let g := Submodule.IsPrincipal.generator I
  suffices h : IsUnit g from I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I) h
  by_contra h
  have hg : g.natAbs ≠ 1 := by intro hh; exact h (by simpa [Int.isUnit_iff_natAbs_eq] using hh)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hg
  obtain ⟨q,hq,N,hN,he⟩ := local_prime p n hp hn h2 v w hv hw
  have him : N∈I := Ideal.subset_span (show N∈norms v w from ⟨q,hq,hN⟩)
  exact he ((Int.natCast_dvd.mpr hd).trans ((Submodule.IsPrincipal.mem_iff_generator_dvd I).mp him))
lemma star_order {q : Q} (hq : q∈order) : star q∈order := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := hq
  refine ⟨(a,-b,-c,-d),?_⟩
  apply QuaternionAlgebra.ext
  all_goals simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;> simp [lip]
lemma pure_star (v : Triple) : star (TunnellHurwitz.pure v)= -TunnellHurwitz.pure v := by
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;> simp [TunnellHurwitz.pure]
lemma star_intertwines {v w : Triple} {q : Q} (hq : q∈intertwiner v w) : star q∈intertwiner w v := by
  have he := congrArg star hq.2
  simp only [star_mul,pure_star,mul_neg,neg_mul,neg_inj] at he
  exact ⟨star_order hq.1,he.symm⟩
def idealProd (A B : AddSubgroup Q) : Submodule ℤ Q := Submodule.span ℤ {x | ∃ a∈A, ∃ b∈B, x=a*b}
lemma idealProd_mem {A B : AddSubgroup Q} {a b : Q} (ha : a∈A) (hb : b∈B) :
    a*b∈idealProd A B := Submodule.subset_span ⟨a,ha,b,hb,rfl⟩
lemma idealProd_one {n : ℕ} (hn : Squarefree n) (h2 : n%8=3)
    (v w : Triple) (hv : v∈shell n) (hw : w∈shell n) : (1:Q)∈idealProd (intertwiner w v) (intertwiner v w) := by
  let f : ℤ →ₗ[ℤ] Q := (Int.castRingHom Q).toAddMonoidHom.toIntLinearMap
  let I := idealProd (intertwiner w v) (intertwiner v w)
  have hle : Ideal.span (norms v w) ≤ I.comap f := by
    apply Submodule.span_le.mpr
    rintro N ⟨q,hq,hn⟩
    change (N:Q)∈I
    have he : star q*q=(N:Q) := by rw [star_mul_self,hn]; rfl
    rw [←he]
    exact idealProd_mem (star_intertwines hq) hq
  have h := hle (show (1:ℤ) ∈ Ideal.span (norms v w) by rw [norm_ideal_top hn h2 v w hv hw]; exact Submodule.mem_top)
  change ((1:ℤ):Q)∈I at h
  simpa using h
lemma compose_ideals {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) (u v w : Triple)
    (hu : u∈shell n) (hv : v∈shell n) :
    idealProd (intertwiner v w) (intertwiner u v)=(intertwiner u w).toIntSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact intertwiner_comp ha hb
  · intro x hx
    let f : Q →ₗ[ℤ] Q := (AddMonoidHom.mulLeft x).toIntLinearMap
    let I := idealProd (intertwiner v w) (intertwiner u v)
    have hle : idealProd (intertwiner v u) (intertwiner u v) ≤ I.comap f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,b,hb,rfl⟩
      change x*(a*b)∈I
      rw [←mul_assoc]
      exact idealProd_mem (intertwiner_comp hx ha) hb
    have he := hle (idealProd_one hn h2 u v hu hv)
    change x*1∈I at he
    simpa using he
end TunnellToricLocal
end

/- TunnellToricOrbits -/
section
namespace TunnellToric
open TunnellShell TunnellHurwitz TunnellToricLocal Finset Quaternion
/-- The double sign changes: the conjugations by the units of the Lipschitz order. -/
def signs (s : Fin 4) (v : Triple) : Triple :=
  ![v, (v.1,-v.2.1,-v.2.2),(-v.1,v.2.1,-v.2.2),(-v.1,-v.2.1,v.2.2)] s
def act (q : Q) (v : Triple) : Q := q*pure v*star q
lemma act_rat (u : Quaternion ℤ) (v : Triple) : act (rat u) v=pure (TunnellQuaternion.rotate u v) := by
  obtain ⟨x,y,z⟩ := v
  have e : TunnellQuaternion.rotate u (x,y,z)=_ := TunnellQuaternion.rotate_apply u.re u.imI u.imJ u.imK x y z
  rw [e]
  apply QuaternionAlgebra.ext
  all_goals
    simp only [act,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
      Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
    dsimp [TunnellHurwitz.pure,rat]
    push_cast
    ring
lemma unit_cases (u : Quaternion ℤ) (h : Quaternion.normSq u=1) :
    (u.re=1 ∧ u.imI=0 ∧ u.imJ=0 ∧ u.imK=0) ∨ (u.re= -1 ∧ u.imI=0 ∧ u.imJ=0 ∧ u.imK=0) ∨
    (u.re=0 ∧ u.imI=1 ∧ u.imJ=0 ∧ u.imK=0) ∨ (u.re=0 ∧ u.imI= -1 ∧ u.imJ=0 ∧ u.imK=0) ∨
    (u.re=0 ∧ u.imI=0 ∧ u.imJ=1 ∧ u.imK=0) ∨ (u.re=0 ∧ u.imI=0 ∧ u.imJ= -1 ∧ u.imK=0) ∨
    (u.re=0 ∧ u.imI=0 ∧ u.imJ=0 ∧ u.imK=1) ∨ (u.re=0 ∧ u.imI=0 ∧ u.imJ=0 ∧ u.imK= -1) := by
  rw [Quaternion.normSq_def'] at h
  have bd (x : ℤ) (hx : x^2≤1) : x= -1 ∨ x=0 ∨ x=1 := by
    have h₁ : -1≤x := by nlinarith
    have h₂ : x≤1 := by nlinarith
    omega
  have ha := bd u.re (by nlinarith [sq_nonneg u.imI,sq_nonneg u.imJ,sq_nonneg u.imK])
  have hb := bd u.imI (by nlinarith [sq_nonneg u.re,sq_nonneg u.imJ,sq_nonneg u.imK])
  have hc := bd u.imJ (by nlinarith [sq_nonneg u.re,sq_nonneg u.imI,sq_nonneg u.imK])
  have hd := bd u.imK (by nlinarith [sq_nonneg u.re,sq_nonneg u.imI,sq_nonneg u.imJ])
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> rcases hc with hc|hc|hc <;>
    rcases hd with hd|hd|hd <;> rw [ha,hb,hc,hd] at h <;>
    first | (exfalso; norm_num at h; done) | simp [ha,hb,hc,hd]
lemma conjugate_iff (v w : Triple) :
    (∃ q∈order, Quaternion.normSq q=1 ∧ act q v=pure w) ↔ ∃ s, signs s v=w := by
  constructor
  · rintro ⟨q,hq,hn,hact⟩
    obtain ⟨u,rfl⟩ := mem_rat hq
    rw [rat_norm] at hn
    have hu : Quaternion.normSq u=1 := by exact_mod_cast hn
    rw [act_rat] at hact
    have e := pure_injective hact
    obtain ⟨x,y,z⟩ := v
    have e2 : TunnellQuaternion.rotate u (x,y,z)=_ := TunnellQuaternion.rotate_apply u.re u.imI u.imJ u.imK x y z
    rw [e2] at e
    rcases unit_cases u hu with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩ <;>
      rw [a,b,c,d] at e
    · exact ⟨0,by rw [←e]; simp [signs]⟩
    · exact ⟨0,by rw [←e]; simp [signs]⟩
    · exact ⟨1,by rw [←e]; simp [signs]⟩
    · exact ⟨1,by rw [←e]; simp [signs]⟩
    · exact ⟨2,by rw [←e]; simp [signs]⟩
    · exact ⟨2,by rw [←e]; simp [signs]⟩
    · exact ⟨3,by rw [←e]; simp [signs]⟩
    · exact ⟨3,by rw [←e]; simp [signs]⟩
  · rintro ⟨s,rfl⟩
    obtain ⟨x,y,z⟩ := v
    have key (u : Quaternion ℤ) : act (rat u) (x,y,z)=pure (_:Triple) :=
      (act_rat u (x,y,z)).trans (congrArg pure (TunnellQuaternion.rotate_apply u.re u.imI u.imJ u.imK x y z))
    have nrm (u : Quaternion ℤ) : Quaternion.normSq (rat u)=((u.re^2+u.imI^2+u.imJ^2+u.imK^2:ℤ):ℚ) := by
      rw [rat_norm,Quaternion.normSq_def']
    fin_cases s
    · exact ⟨rat 1,rat_mem _,by rw [nrm]; simp,by rw [key]; simp [signs]⟩
    · exact ⟨rat (TunnellQuaternion.pure (1,0,0)),rat_mem _,by rw [nrm]; simp [TunnellQuaternion.pure],
        by rw [key]; simp [signs,TunnellQuaternion.pure]⟩
    · exact ⟨rat (TunnellQuaternion.pure (0,1,0)),rat_mem _,by rw [nrm]; simp [TunnellQuaternion.pure],
        by rw [key]; simp [signs,TunnellQuaternion.pure]⟩
    · exact ⟨rat (TunnellQuaternion.pure (0,0,1)),rat_mem _,by rw [nrm]; simp [TunnellQuaternion.pure],
        by rw [key]; simp [signs,TunnellQuaternion.pure]⟩
end TunnellToric
end

/- TunnellToricPeriod -/
section
namespace TunnellToric
open TunnellShell TunnellHurwitz Finset
open scoped Classical
/-- One vector in each orbit of the double sign changes on the oriented sphere. -/
def isRep (v : Triple) : Prop := 0<v.2.1 ∧ 0<v.2.2
noncomputable def representatives (n : ℕ) : Finset Triple := (shell n).filter isRep
lemma signs_shell (s : Fin 4) {n : ℕ} {v : Triple} (hv : v∈shell n) : signs s v∈shell n := by
  rw [mem_shell] at hv ⊢
  obtain ⟨a,b,c⟩ := v
  obtain ⟨h₁,h₂⟩ := hv
  change a^2+b^2+c^2=(n:ℤ) at h₁
  dsimp only at h₂
  fin_cases s
  · exact ⟨h₁,h₂⟩
  · refine ⟨by change a^2+(-b)^2+(-c)^2=(n:ℤ); rw [neg_sq,neg_sq]; exact h₁,?_⟩
    change (a*(-b)*(-c))%4=1; rw [show a*(-b)*(-c)=a*b*c by ring]; exact h₂
  · refine ⟨by change (-a)^2+b^2+(-c)^2=(n:ℤ); rw [neg_sq,neg_sq]; exact h₁,?_⟩
    change ((-a)*b*(-c))%4=1; rw [show (-a)*b*(-c)=a*b*c by ring]; exact h₂
  · refine ⟨by change (-a)^2+(-b)^2+c^2=(n:ℤ); rw [neg_sq,neg_sq]; exact h₁,?_⟩
    change ((-a)*(-b)*c)%4=1; rw [show (-a)*(-b)*c=a*b*c by ring]; exact h₂
lemma exists_rep {n : ℕ} (hn : n%8=3) {v : Triple} (hv : v∈shell n) : ∃ s, isRep (signs s v) := by
  obtain ⟨_,o₂,o₃⟩ := odd_coordinates hn (shell_norm hv)
  obtain ⟨a,b,c⟩ := v
  dsimp only at o₂ o₃
  by_cases hB : 0<b <;> by_cases hC : 0<c
  · exact ⟨0,by simp [isRep,signs,hB,hC]⟩
  · exact ⟨2,by simp [isRep,signs,hB]; omega⟩
  · exact ⟨3,by simp [isRep,signs,hC]; omega⟩
  · exact ⟨1,by simp [isRep,signs]; omega⟩
lemma represents_once {v : Triple} (hv : isRep v) (s : Fin 4) : isRep (signs s v) ↔ s=0 := by
  rcases v with ⟨a,b,c⟩
  obtain ⟨hp,hq⟩ := hv
  dsimp only at hp hq
  fin_cases s <;> simp [isRep,signs,hp,hq] <;> omega
lemma rep_unique {n : ℕ} {v w : Triple} (hv : v∈representatives n) (hw : w∈representatives n)
    (he : ∃ q∈order, Quaternion.normSq q=1 ∧ act q v=pure w) : v=w := by
  obtain ⟨s,h⟩ := (conjugate_iff v w).mp he
  have hm : isRep (signs s v) := h ▸ (mem_filter.mp hw).2
  have hs := (represents_once (mem_filter.mp hv).2 s).mp hm
  subst hs
  exact h
lemma rep_exists {n : ℕ} (hn : n%8=3) {v : Triple} (hv : v∈shell n) :
    ∃ w∈representatives n, ∃ q∈order, Quaternion.normSq q=1 ∧ act q v=pure w := by
  obtain ⟨s,he⟩ := exists_rep hn hv
  exact ⟨signs s v,mem_filter.mpr ⟨signs_shell s hv,he⟩,(conjugate_iff v _).mpr ⟨s,rfl⟩⟩
end TunnellToric
end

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

/-! # Wanted (piece 2): the ideal layer of ℤ[√−n], n ≡ 3 mod 8, with invertibility.
Proved by bc-f51faa76 (class-number-class3/W2.lean in the store); the count `inv_ideal_count` and
`ideal_norm_gcd` are in W3. -/

/- TunnellIdealInverse -/
section
namespace TunnellIdealHNF
def conjugate {n : ℕ} (I : Ideal (R n)) := I.comap (starRingEnd _)
lemma mem_conjugate {n : ℕ} (I : Ideal (R n)) (x : R n) : x∈conjugate I ↔ star x∈I := Iff.rfl
def idx {n : ℕ} (s : Data n) : ℕ := s.c^2*s.a
lemma basis_expansion {n : ℕ} (s : Data n) {x : R n} (hx : x∈ideal s) :
    ∃ u v : ℤ, x=⟨s.c*(s.a*u+s.b*v),s.c*v⟩ := by
  obtain ⟨⟨v,hv⟩,⟨u,hu⟩⟩ := (mem_ideal s x).mp hx
  exact ⟨u,v,Zsqrtd.ext (by dsimp only; linear_combination hu+(s.b:ℤ)*hv) hv⟩
end TunnellIdealHNF
end

/- TunnellQuadraticIdealNorm -/
section
namespace TunnellIdealHNF

noncomputable def normI {n : ℕ} (I : Ideal (R n)) := Nat.card (R n ⧸ I)
def principal {n : ℕ} (x : R n) := Ideal.span {x}
lemma normI_positive {n : ℕ} (hn : 0<n) (I : Ideal (R n)) (hI : I≠⊥) : 0<normI I := by
  obtain ⟨s,rfl⟩ := normal_form hn hI
  rw [normI,quotient_card]; exact mul_pos (pow_pos s.pos_c _) s.pos_a
lemma int_pos_mem {n : ℕ} (hn : 0<n) (I : Ideal (R n)) (hI : I≠⊥) : ∃ A : ℕ, 0<A ∧ (A:R n)∈I := by
  obtain ⟨s,rfl⟩ := normal_form hn hI
  exact ⟨s.c*s.a,mul_pos s.pos_c s.pos_a,by
    have he : ((s.c*s.a:ℕ):R n)=⟨(s.c:ℤ)*s.a,0⟩ := by
      change (⟨((s.c*s.a:ℕ):ℤ),0⟩ : R n)=_; rw [Nat.cast_mul]
    rw [he]; exact real_basis s⟩
lemma mul_ne_bot {n : ℕ} (hn : 0<n) {I J : Ideal (R n)} (hI : I≠⊥) (hJ : J≠⊥) : I*J≠⊥ := by
  obtain ⟨a,ha,hi⟩ := int_pos_mem hn I hI; obtain ⟨b,hb,hj⟩ := int_pos_mem hn J hJ
  intro h; have hh := Ideal.mul_mem_mul hi hj; rw [h,←Nat.cast_mul] at hh
  exact Nat.cast_ne_zero.mpr (mul_ne_zero ha.ne' hb.ne') (show ((a*b:ℕ):R n)=0 from hh)
lemma conj_mem {n : ℕ} (I : Ideal (R n)) {x : R n} (h : x∈I) : star x∈conjugate I := by simpa [mem_conjugate] using h
lemma conjugate_mul {n : ℕ} (I J : Ideal (R n)) : conjugate (I*J)=conjugate I*conjugate J := by
  apply le_antisymm
  · intro x hx
    change star x∈I*J at hx
    have h (y : R n) (hy : y∈I*J) : star y∈conjugate I*conjugate J := by
      apply Submodule.mul_induction_on (C := fun y => star y∈conjugate I*conjugate J) hy
      · intro a ha b hb; rw [star_mul']; exact Ideal.mul_mem_mul (conj_mem _ ha) (conj_mem _ hb)
      · intro a b ha hb; rw [star_add]; exact add_mem ha hb
    simpa using h (star x) hx
  · apply Ideal.mul_le.mpr
    intro a ha b hb; change star (a*b)∈I*J
    rw [star_mul']; exact Ideal.mul_mem_mul ha hb

lemma principal_injective_nat {n a b : ℕ} (h : principal (a:R n)=principal b) : a=b := by
  have mono {x y : ℕ} (h : principal (x:R n) ≤ principal y) : y∣x := by
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (h (Ideal.mem_span_singleton_self _))
    have he := congrArg Zsqrtd.re hz
    change (x:ℤ)=y*z.re+ -(n:ℤ)*0*z.im at he
    exact Int.natCast_dvd_natCast.mp ⟨z.re,by simpa using he⟩
  exact Nat.dvd_antisymm (mono h.ge) (mono h.le)
lemma principal_mul {n : ℕ} (x y : R n) : principal (x*y)=principal x*principal y := (Ideal.span_singleton_mul_span_singleton x y).symm

lemma principal_star {n : ℕ} (x : R n) : conjugate (principal x)=principal (star x) := by
  ext y
  change star y∈Ideal.span {x} ↔ _
  change star y∈Ideal.span {x} ↔ y∈Ideal.span {star x}
  rw [Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z,he⟩; exact ⟨star z,by rw [←star_mul',←he,star_star]⟩
  · rintro ⟨z,rfl⟩; exact ⟨star z,by rw [star_mul',star_star]⟩
lemma positive_norm {n : ℕ} (hn : 0<n) {z : R n} (hz : z≠0) : 0<z.norm := by
  change 0<z.re*z.re- -(n:ℤ)*z.im*z.im
  by_cases h : z.im=0
  · have he : z.re≠0 := fun he => hz (Zsqrtd.ext he h)
    rw [h]; simpa using mul_self_pos.mpr he
  · nlinarith [mul_self_nonneg z.re,mul_pos (show 0<(n:ℤ) by exact_mod_cast hn) (mul_self_pos.mpr h)]

/-- Invertible ideals of the order ℤ[√−n]. -/
def IsInv {n : ℕ} (I : Ideal (R n)) : Prop := I≠⊥ ∧ I*conjugate I=principal (normI I:R n)

lemma mul_conj_le {n : ℕ} (s : Data n) : ideal s*conjugate (ideal s) ≤ Ideal.span {((idx s:ℕ):R n)} := by
  let N : ℤ := idx s
  have Ne : N=(s.c:ℤ)^2*s.a := by simp [N,idx]
  obtain ⟨C,hC⟩ := s.divides
  change ideal s*conjugate (ideal s) ≤ Ideal.span {(N:R n)}
  apply Ideal.mul_le.mpr
  intro x hx y hy
  obtain ⟨u,v,hx'⟩ := basis_expansion s hx
  obtain ⟨t,w,hy'⟩ := basis_expansion s ((mem_conjugate _ _).mp hy)
  apply Ideal.mem_span_singleton.mpr
  refine ⟨⟨s.a*u*t+s.b*(u*w+v*t)+C*v*w,v*t-u*w⟩,?_⟩
  have e : y=star (⟨s.c*(s.a*t+s.b*w),s.c*w⟩:R n) := by rw [←hy',star_star]
  rw [hx',e]
  apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star,cast_int,Ne]
  · linear_combination (s.c:ℤ)^2*v*w*hC
  · ring

lemma cross_mem {n : ℕ} (s : Data n) :
    (⟨(idx s:ℤ)*s.b,(idx s:ℤ)⟩:R n)∈ideal s*conjugate (ideal s) := by
  let g : R n := ⟨s.c*s.a,0⟩
  let u : R n := ⟨s.c*s.b,s.c⟩
  have g₂ : g∈conjugate (ideal s) := by
    apply (mem_conjugate _ _).mpr; simpa [g,Zsqrtd.star_mk] using real_basis s
  have hh : u*g=(⟨(idx s:ℤ)*s.b,(idx s:ℤ)⟩:R n) := by
    apply Zsqrtd.ext <;> simp only [g,u,idx,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> push_cast <;> ring
  rw [←hh]; exact Ideal.mul_mem_mul (lift_basis s) g₂

/-- If K·conj K is generated by a positive integer, that integer is the index of K. -/
lemma norm_of_mul_conj {n : ℕ} (hn : 0<n) {K : Ideal (R n)} (hK : K≠⊥) {M : ℕ} (hM : 0<M)
    (h : K*conjugate K=principal (M:R n)) : normI K=M := by
  obtain ⟨s,rfl⟩ := normal_form hn hK
  rw [normI,quotient_card]
  change idx s=M
  apply Nat.dvd_antisymm
  · have hm : (M:R n)∈ideal s*conjugate (ideal s) := by rw [h]; exact Ideal.mem_span_singleton_self _
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (mul_conj_le s hm)
    have he := congrArg Zsqrtd.re hz
    change (M:ℤ)=(idx s:ℤ)*z.re+ -(n:ℤ)*0*z.im at he
    exact Int.natCast_dvd_natCast.mp ⟨z.re,by simpa using he⟩
  · have hc := cross_mem s
    rw [h] at hc
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hc
    have he := congrArg Zsqrtd.im hz
    change (idx s:ℤ)=(M:ℤ)*z.im+0*z.re at he
    exact Int.natCast_dvd_natCast.mp ⟨z.im,by simpa using he⟩

lemma times_conj_coprime {n : ℕ} (s : Data n) {C : ℤ} (hC : (s.b:ℤ)^2+n=s.a*C)
    (hb : ∃ x y z : ℤ, (s.a:ℤ)*x+(2*s.b)*y+C*z=1) :
    ideal s*conjugate (ideal s)=Ideal.span {((idx s:ℕ):R n)} := by
  let N : ℤ := idx s
  have Ne : N=(s.c:ℤ)^2*s.a := by simp [N,idx]
  let P := ideal s*conjugate (ideal s)
  apply le_antisymm (mul_conj_le s)
  change Ideal.span {(N:R n)} ≤ P
  rw [Ideal.span_singleton_le_iff_mem]
  let g : R n := ⟨s.c*s.a,0⟩
  let u : R n := ⟨s.c*s.b,s.c⟩
  have g₁ : g∈ideal s := real_basis s
  have u₁ : u∈ideal s := lift_basis s
  have g₂ : g∈conjugate (ideal s) := by apply (mem_conjugate _ _).mpr; simpa [g,Zsqrtd.star_mk] using g₁
  have u₂ : star u∈conjugate (ideal s) := (mem_conjugate _ _).mpr (by simpa using u₁)
  have hA : ((N*(s.a:ℤ):ℤ):R n)∈P := by
    have hh : g*g=((N*(s.a:ℤ):ℤ):R n) := by
      change g*g=⟨N*(s.a:ℤ),0⟩
      apply Zsqrtd.ext <;> simp only [g,Ne,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
    rw [←hh]; exact Ideal.mul_mem_mul g₁ g₂
  have hB : ((N*(2*s.b:ℤ):ℤ):R n)∈P := by
    have hh : u*g+g*star u=((N*(2*s.b:ℤ):ℤ):R n) := by
      change u*g+g*star u=⟨N*(2*s.b:ℤ),0⟩
      apply Zsqrtd.ext <;> simp only [g,u,Ne,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.star_mk] <;> ring
    rw [←hh]; exact P.add_mem (Ideal.mul_mem_mul u₁ g₂) (Ideal.mul_mem_mul g₁ u₂)
  have hD : ((N*C:ℤ):R n)∈P := by
    have hh : u*star u=((N*C:ℤ):R n) := by
      rw [←Zsqrtd.norm_eq_mul_conj]; congr 1
      dsimp [u,Zsqrtd.norm]; rw [Ne]; linear_combination (s.c:ℤ)^2*hC
    rw [←hh]; exact Ideal.mul_mem_mul u₁ u₂
  obtain ⟨x,y,z,h⟩ := hb
  have hh := P.add_mem (P.add_mem (P.mul_mem_left (x:R n) hA) (P.mul_mem_left (y:R n) hB)) (P.mul_mem_left (z:R n) hD)
  have he : N=x*(N*s.a)+y*(N*(2*s.b))+z*(N*C) := by linear_combination -N*h
  simpa only [←Int.cast_mul,←Int.cast_add,←he] using hh

lemma bezout3 (a b C : ℤ) (h : ∀ p : ℕ, p.Prime → ¬((p:ℤ)∣a ∧ (p:ℤ)∣2*b ∧ (p:ℤ)∣C)) :
    ∃ x y z : ℤ, a*x+(2*b)*y+C*z=1 := by
  let g := Int.gcd a (2*b)
  let k := Int.gcd (g:ℤ) C
  have h₁ : (k:ℤ) ∣ a := (Int.gcd_dvd_left (g:ℤ) C).trans (Int.gcd_dvd_left a (2*b))
  have h₂ : (k:ℤ) ∣ 2*b := (Int.gcd_dvd_left (g:ℤ) C).trans (Int.gcd_dvd_right a (2*b))
  have h₃ : (k:ℤ) ∣ C := Int.gcd_dvd_right (g:ℤ) C
  have hk : k=1 := by
    by_contra e
    obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd e
    have hpz := Int.natCast_dvd_natCast.mpr hp'
    exact h p hp ⟨hpz.trans h₁,hpz.trans h₂,hpz.trans h₃⟩
  have hf := Int.gcd_eq_gcd_ab a (2*b)
  have hf' := Int.gcd_eq_gcd_ab (g:ℤ) C
  change (g:ℤ)=_ at hf
  change (k:ℤ)=_ at hf'
  rw [hk] at hf'; norm_cast at hf'
  refine ⟨Int.gcdA a (2*b)*Int.gcdA (g:ℤ) C,Int.gcdB a (2*b)*Int.gcdA (g:ℤ) C,Int.gcdB (g:ℤ) C,?_⟩
  linear_combination -hf' - Int.gcdA (g:ℤ) C*hf

lemma isInv_data {n : ℕ} (s : Data n) {C : ℤ} (hC : (s.b:ℤ)^2+n=s.a*C)
    (hb : ∃ x y z : ℤ, (s.a:ℤ)*x+(2*s.b)*y+C*z=1) : IsInv (ideal s) := by
  refine ⟨ideal_ne_bot s,?_⟩
  rw [normI,quotient_card]
  exact times_conj_coprime s hC hb

lemma conjugate_conjugate {n : ℕ} (I : Ideal (R n)) : conjugate (conjugate I)=I := by
  ext x
  rw [mem_conjugate,mem_conjugate,star_star]

lemma conjugate_ne_bot {n : ℕ} {I : Ideal (R n)} (hI : I≠⊥) : conjugate I≠⊥ := by
  intro h
  apply hI
  rw [←conjugate_conjugate I,h]
  ext x
  rw [mem_conjugate,Ideal.mem_bot,Ideal.mem_bot]
  exact star_eq_zero

variable {n : ℕ} (hs : Squarefree n) (h8 : n%8=3)
include hs h8
lemma normI_principal {x : R n} (hx : x≠0) : normI (principal x)=x.norm.toNat := by
  have hn : 0<n := by omega
  have hp := positive_norm hn hx
  apply norm_of_mul_conj hn (by rw [principal]; exact fun h => hx (Ideal.span_singleton_eq_bot.mp h))
    (by omega : 0<x.norm.toNat)
  rw [principal_star,←principal_mul,←Zsqrtd.norm_eq_mul_conj]
  congr 1
  have : ((x.norm.toNat:ℕ):ℤ)=x.norm := Int.toNat_of_nonneg hp.le
  rw [←this]; rfl
lemma isInv_principal {x : R n} (hx : x≠0) : IsInv (principal x) := by
  have hn : 0<n := by omega
  have hp := positive_norm hn hx
  refine ⟨by rw [principal]; exact fun h => hx (Ideal.span_singleton_eq_bot.mp h),?_⟩
  rw [normI_principal hs h8 hx,principal_star,←principal_mul,←Zsqrtd.norm_eq_mul_conj]
  congr 1
  have : ((x.norm.toNat:ℕ):ℤ)=x.norm := Int.toNat_of_nonneg hp.le
  rw [←this]; rfl
lemma isInv_top : IsInv (⊤ : Ideal (R n)) := by
  have h := isInv_principal hs h8 (x := (1:R n)) one_ne_zero
  rwa [show principal (1:R n)=⊤ from Ideal.span_singleton_one] at h
lemma normI_conjugate {I : Ideal (R n)} (hI : IsInv I) : normI (conjugate I)=normI I := by
  have hn : 0<n := by omega
  apply norm_of_mul_conj hn (conjugate_ne_bot hI.1) (normI_positive hn I hI.1)
  rw [conjugate_conjugate,mul_comm]; exact hI.2
lemma isInv_conjugate {I : Ideal (R n)} (hI : IsInv I) : IsInv (conjugate I) := by
  refine ⟨conjugate_ne_bot hI.1,?_⟩
  rw [normI_conjugate hs h8 hI,conjugate_conjugate,mul_comm]; exact hI.2
lemma normI_mul {I J : Ideal (R n)} (hI : IsInv I) (hJ : IsInv J) : normI (I*J)=normI I*normI J := by
  have hn : 0<n := by omega
  apply norm_of_mul_conj hn (mul_ne_bot hn hI.1 hJ.1)
    (Nat.mul_pos (normI_positive hn I hI.1) (normI_positive hn J hJ.1))
  rw [conjugate_mul,mul_mul_mul_comm,hI.2,hJ.2,←principal_mul,Nat.cast_mul]
lemma isInv_mul {I J : Ideal (R n)} (hI : IsInv I) (hJ : IsInv J) : IsInv (I*J) := by
  have hn : 0<n := by omega
  refine ⟨mul_ne_bot hn hI.1 hJ.1,?_⟩
  rw [normI_mul hs h8 hI hJ,conjugate_mul,mul_mul_mul_comm,hI.2,hJ.2,←principal_mul,Nat.cast_mul]
/-- An ideal with an inverse up to a principal ideal is invertible. -/
lemma isInv_of_mul_principal {I J : Ideal (R n)} {x : R n} (hx : x≠0) (h : I*J=principal x) : IsInv I := by
  have hn : 0<n := by omega
  have hI : I≠⊥ := by
    rintro rfl
    rw [Ideal.bot_mul] at h
    exact hx (Ideal.span_singleton_eq_bot.mp h.symm)
  obtain ⟨s,rfl⟩ := normal_form hn hI
  obtain ⟨C,hC⟩ := s.divides
  apply isInv_data s hC
  apply bezout3
  rintro p hp ⟨⟨A,hA⟩,⟨B,hB⟩,⟨D,hD⟩⟩
  let ν : R n := ⟨s.b,1⟩
  have step : ∀ w∈ideal s*J, ∃ w'∈ideal s*J, ν*w=(p:R n)*w' := by
    intro w hw
    refine Submodule.mul_induction_on (C := fun w => ∃ w'∈ideal s*J, ν*w=(p:R n)*w') hw ?_ ?_
    · intro y hy z hz
      obtain ⟨u,v,rfl⟩ := basis_expansion s hy
      let y' : R n := ((-(D*v):ℤ):R n)*⟨s.c*s.a,0⟩+((A*u+B*v:ℤ):R n)*⟨s.c*s.b,s.c⟩
      have hy' : y'∈ideal s :=
        (ideal s).add_mem ((ideal s).mul_mem_left _ (real_basis s)) ((ideal s).mul_mem_left _ (lift_basis s))
      refine ⟨y'*z,Ideal.mul_mem_mul hy' hz,?_⟩
      rw [←mul_assoc,←mul_assoc]
      congr 1
      apply Zsqrtd.ext
      · simp only [ν,y',Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add,cast_int,Zsqrtd.re_natCast,
          Zsqrtd.im_natCast]
        linear_combination -(s.c:ℤ)*v*hC+(s.c:ℤ)*u*(s.b:ℤ)*hA+(s.c:ℤ)*v*(s.b:ℤ)*hB-(s.c:ℤ)*v*(s.a:ℤ)*hD
      · simp only [ν,y',Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add,cast_int,Zsqrtd.re_natCast,
          Zsqrtd.im_natCast]
        linear_combination (s.c:ℤ)*u*hA+(s.c:ℤ)*v*hB
    · rintro a b ⟨a',ha',ea⟩ ⟨b',hb',eb⟩
      exact ⟨a'+b',add_mem ha' hb',by rw [mul_add,mul_add,ea,eb]⟩
  obtain ⟨w',hw',e⟩ := step x (by rw [h]; exact Ideal.mem_span_singleton_self _)
  rw [h] at hw'
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hw'
  have e2 : (ν-(p:R n)*t)*x=0 := by linear_combination e
  have hz : ν-(p:R n)*t=0 := by
    by_contra hne
    have h1 := positive_norm hn hne
    have h2 := positive_norm hn hx
    have h3 := congrArg Zsqrtd.norm e2
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero] at h3
    nlinarith
  have him := congrArg Zsqrtd.im hz
  simp only [ν,Zsqrtd.im_sub,Zsqrtd.im_mul,Zsqrtd.re_natCast,Zsqrtd.im_natCast,Zsqrtd.im_zero] at him
  have hdvd : (p:ℤ)∣1 := ⟨t.im,by linarith⟩
  have := Int.natCast_dvd_natCast.mp (show ((p:ℕ):ℤ)∣((1:ℕ):ℤ) by simpa using hdvd)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)
lemma isInv_of_odd {I : Ideal (R n)} (hI : I≠⊥) (ho : Odd (normI I)) : IsInv I := by
  have hn : 0<n := by omega
  obtain ⟨s,rfl⟩ := normal_form hn hI
  rw [normI,quotient_card] at ho
  have hao : Odd s.a := (Nat.odd_mul.mp ho).2
  obtain ⟨C,hC⟩ := s.divides
  apply isInv_data s hC
  apply bezout3
  rintro p hp ⟨⟨A,hA⟩,h2b,⟨D,hD⟩⟩
  have hp2 : p≠2 := by
    rintro rfl
    have : (2:ℕ)∣s.a := Int.natCast_dvd_natCast.mp ⟨A,by exact_mod_cast hA⟩
    exact (Nat.not_even_iff_odd.mpr hao) (even_iff_two_dvd.mpr this)
  have hpn : ¬(p:ℤ)∣2 := by
    intro h; have ht : p∣2 := by exact_mod_cast h
    rcases (Nat.dvd_prime Nat.prime_two).mp ht with h|h
    · exact hp.ne_one h
    · exact hp2 h
  obtain ⟨B,hB⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h2b).resolve_left hpn
  have he : (p:ℤ)*p∣n := ⟨A*D-B^2,by rw [hA,hD,hB] at hC; linear_combination hC⟩
  have ht : p*p∣n := by exact_mod_cast he
  exact hp.ne_one (Nat.isUnit_iff.mp (hs p ht))
end TunnellIdealHNF
end


/- TunnellIdealDivisorCount -/
section
namespace TunnellIdealHNF
open Finset
def roots (n a : ℕ) : Finset ℕ := (range a).filter (fun b => (a:ℤ)∣(b:ℤ)^2+n)
noncomputable def divisors (m : ℕ) : Finset ℕ := m.divisors.filter (fun a => IsSquare (m/a))
abbrev indexed (n m : ℕ) := {s : Data n // s.c^2*s.a=m}
abbrev finiteRoot (n m : ℕ) := ↥((divisors m).sigma (roots n))
lemma quotient_by_a {n m : ℕ} (s : indexed n m) : m/s.val.a=s.val.c^2 := by
  exact (congrArg (·/s.val.a) s.property.symm).trans (Nat.mul_div_cancel _ s.val.pos_a)
noncomputable def divisorEquiv {n m : ℕ} (hm : 0 < m) : indexed n m ≃ finiteRoot n m := by
  classical
  let f : indexed n m → finiteRoot n m := fun s => ⟨⟨s.val.a,s.val.b⟩,mem_sigma.mpr ⟨mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨⟨s.val.c^2,s.property.symm.trans (mul_comm _ _)⟩,hm.ne'⟩,
      ⟨s.val.c,by rw [quotient_by_a s,pow_two]⟩⟩,mem_filter.mpr ⟨mem_range.mpr s.val.lt_b,s.val.divides⟩⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro s t h
    have ha : s.val.a=t.val.a := congrArg (fun x : finiteRoot n m => x.val.fst) h
    have hb : s.val.b=t.val.b := congrArg (fun x : finiteRoot n m => x.val.snd) h
    have hc : s.val.c^2=t.val.c^2 := by rw [←quotient_by_a s,←quotient_by_a t,ha]
    have hc' : s.val.c=t.val.c := by nlinarith
    apply Subtype.ext
    cases s with | mk S _ =>
      cases t with | mk T _ =>
        cases S; cases T; dsimp only at ha hb hc'; congr
  · rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨ha,hb⟩ := mem_sigma.mp h
    obtain ⟨hdiv,c,hc⟩ := mem_filter.mp ha
    have ha0 : 0<a := Nat.pos_of_mem_divisors hdiv
    have hd : a∣m := Nat.dvd_of_mem_divisors hdiv
    have he : c^2*a=m := by rw [pow_two,←hc,Nat.div_mul_cancel hd]
    have hc0 : 0<c := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp [this] at he; omega
    obtain ⟨hb',hbn⟩ := mem_filter.mp hb
    exact ⟨⟨⟨c,a,b,hc0,ha0,mem_range.mp hb',hbn⟩,he⟩,rfl⟩
abbrev NormIdeals (n m : ℕ) := {I : Ideal (R n) // I≠⊥ ∧ Nat.card (R n ⧸ I)=m}
noncomputable def indexedEquiv {n m : ℕ} (hn : 0<n) : indexed n m ≃ NormIdeals n m := by
  let f : indexed n m → NormIdeals n m := fun s => ⟨ideal s.val,ideal_ne_bot _,(quotient_card _).trans s.property⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => Subtype.ext (ideal_injective (congrArg Subtype.val h)),?_⟩
  rintro ⟨I,hI,hm⟩
  obtain ⟨s,rfl⟩ := normal_form hn hI
  exact ⟨⟨s,(quotient_card _).symm.trans hm⟩,rfl⟩
theorem ideal_count {n m : ℕ} (hn : 0<n) (hm : 0 < m) :
    Nat.card (NormIdeals n m)=∑ a∈divisors m,(roots n a).card := by
  classical
  have e : NormIdeals n m ≃ finiteRoot n m := (indexedEquiv hn).symm.trans (divisorEquiv hm)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,card_sigma]
 
theorem roots_zmod (n a : ℕ) (ha : 0<a) : letI : NeZero a := ⟨ha.ne'⟩
    (roots n a).card=((univ : Finset (ZMod a)).filter (fun x => x^2= -(n:ZMod a))).card := by
  letI : NeZero a := ⟨ha.ne'⟩
  apply card_nbij' (fun b:ℕ => (b:ZMod a)) (fun x:ZMod a => x.val)
  · intro b hb; obtain ⟨_,h⟩ := mem_filter.mp hb
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ a).mpr h
    push_cast at e; exact eq_neg_of_add_eq_zero_left e
  · intro z hz; refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt z),?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ a).mp
    push_cast; rw [ZMod.natCast_zmod_val,(mem_filter.mp hz).2,neg_add_cancel]
  · intro b hb; change (b:ZMod a).val=b; rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)]
  · intro x _; exact ZMod.natCast_zmod_val _
end TunnellIdealHNF
end


/- TunnellInvertibleIdealCount -/
section
namespace TunnellIdealHNF
open Finset
/-- The coefficient of the theta series of the maximal order: Σ_{e ∣ m} (e/n). -/
def rcount (n m : ℕ) : ℤ := ∑ e∈m.divisors, jacobiSym e n
abbrev InvIdeals (n m : ℕ) := {I : Ideal (R n) // IsInv I ∧ normI I=m}
end TunnellIdealHNF
end

/-! # The ideal layer of ℤ[√−n], n ≡ 3 mod 8, continued: primitive Hermite forms and the count of
invertible ideals of given norm.

By bc-aa12eec6. Imports `W2` = bc-f51faa76's `class-number-class3/W2.lean` with its last theorem (the
`sorry` stub of `inv_ideal_count`) deleted; the definitions `rcount` and `InvIdeals` there are kept.
Main statements: `TunnellIdealHNF.isInv_iff_prim`, `TunnellIdealHNF.ideal_norm_gcd`,
`TunnellIdealHNF.inv_ideal_count`, `TunnellRankin.primRoots_convolution`. -/

/- TunnellPrimitiveIdeals -/
section
namespace TunnellIdealHNF
/-- No prime divides all three coefficients a, 2b, C of the norm form of an ideal. -/
def Prim (a b C : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬((p:ℤ)∣a ∧ (p:ℤ)∣2*b ∧ (p:ℤ)∣C)
lemma prim_of_mul_principal {n : ℕ} (hn : 0<n) {s : Data n} {J : Ideal (R n)} {x : R n} (hx : x≠0)
    (h : ideal s*J=principal x) {C : ℤ} (hC : (s.b:ℤ)^2+n=s.a*C) : Prim s.a s.b C := by
  rintro p hp ⟨⟨A,hA⟩,⟨B,hB⟩,⟨D,hD⟩⟩
  let ν : R n := ⟨s.b,1⟩
  have step : ∀ w∈ideal s*J, ∃ w'∈ideal s*J, ν*w=(p:R n)*w' := by
    intro w hw
    refine Submodule.mul_induction_on (C := fun w => ∃ w'∈ideal s*J, ν*w=(p:R n)*w') hw ?_ ?_
    · intro y hy z hz
      obtain ⟨u,v,rfl⟩ := basis_expansion s hy
      let y' : R n := ((-(D*v):ℤ):R n)*⟨s.c*s.a,0⟩+((A*u+B*v:ℤ):R n)*⟨s.c*s.b,s.c⟩
      have hy' : y'∈ideal s :=
        (ideal s).add_mem ((ideal s).mul_mem_left _ (real_basis s)) ((ideal s).mul_mem_left _ (lift_basis s))
      refine ⟨y'*z,Ideal.mul_mem_mul hy' hz,?_⟩
      rw [←mul_assoc,←mul_assoc]
      congr 1
      apply Zsqrtd.ext
      · simp only [ν,y',Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add,cast_int,Zsqrtd.re_natCast,
          Zsqrtd.im_natCast]
        linear_combination -(s.c:ℤ)*v*hC+(s.c:ℤ)*u*(s.b:ℤ)*hA+(s.c:ℤ)*v*(s.b:ℤ)*hB-(s.c:ℤ)*v*(s.a:ℤ)*hD
      · simp only [ν,y',Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add,cast_int,Zsqrtd.re_natCast,
          Zsqrtd.im_natCast]
        linear_combination (s.c:ℤ)*u*hA+(s.c:ℤ)*v*hB
    · rintro a b ⟨a',ha',ea⟩ ⟨b',hb',eb⟩
      exact ⟨a'+b',add_mem ha' hb',by rw [mul_add,mul_add,ea,eb]⟩
  obtain ⟨w',hw',e⟩ := step x (by rw [h]; exact Ideal.mem_span_singleton_self _)
  rw [h] at hw'
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hw'
  have e2 : (ν-(p:R n)*t)*x=0 := by linear_combination e
  have hz : ν-(p:R n)*t=0 := by
    by_contra hne
    have h1 := positive_norm hn hne
    have h2 := positive_norm hn hx
    have h3 := congrArg Zsqrtd.norm e2
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero] at h3
    nlinarith
  have him := congrArg Zsqrtd.im hz
  simp only [ν,Zsqrtd.im_sub,Zsqrtd.im_mul,Zsqrtd.re_natCast,Zsqrtd.im_natCast,Zsqrtd.im_zero] at him
  have hdvd : (p:ℤ)∣1 := ⟨t.im,by linarith⟩
  have := Int.natCast_dvd_natCast.mp (show ((p:ℕ):ℤ)∣((1:ℕ):ℤ) by simpa using hdvd)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)
lemma isInv_iff_prim {n : ℕ} (hn : 0<n) (s : Data n) {C : ℤ} (hC : (s.b:ℤ)^2+n=s.a*C) :
    IsInv (ideal s) ↔ Prim s.a s.b C := by
  constructor
  · intro hI
    have hN : ((normI (ideal s):ℕ):R n)≠0 := Nat.cast_ne_zero.mpr (normI_positive hn _ hI.1).ne'
    exact prim_of_mul_principal hn hN hI.2 hC
  · intro h; exact isInv_data s hC (bezout3 _ _ _ h)
/-- The norm of an invertible ideal is the gcd of the norms of its elements. -/
lemma ideal_norm_gcd {n : ℕ} (hs : Squarefree n) (h8 : n%8=3) {I : Ideal (R n)} (hI : IsInv I)
    (g : ℤ) (h : ∀ x∈I, g∣Zsqrtd.norm x) : g∣(normI I:ℤ) := by
  have hn : 0<n := by omega
  obtain ⟨s,rfl⟩ := normal_form hn hI.1
  obtain ⟨C,hC⟩ := s.divides
  obtain ⟨A,B,D,e⟩ := bezout3 _ _ _ ((isInv_iff_prim hn s hC).mp hI)
  let N : ℤ := (s.c:ℤ)^2*s.a
  let u : R n := ⟨s.c*s.a,0⟩
  let t : R n := ⟨s.c*s.b,s.c⟩
  have hu : u∈ideal s := real_basis s
  have ht : t∈ideal s := lift_basis s
  have h₁ : u.norm=N*s.a := by dsimp [u,N,Zsqrtd.norm]; ring
  have h₂ : t.norm=N*C := by dsimp [t,N,Zsqrtd.norm]; linear_combination (s.c:ℤ)^2*hC
  have h₃ : (u+t).norm-u.norm-t.norm=N*(2*s.b) := by dsimp [t,u,N,Zsqrtd.norm]; ring
  have ha := h u hu
  have hc := h t ht
  have hb := dvd_sub (dvd_sub (h _ ((ideal s).add_mem hu ht)) ha) hc
  rw [h₁] at ha; rw [h₂] at hc; rw [h₃] at hb
  obtain ⟨a,ha⟩ := ha; obtain ⟨b,hb⟩ := hb; obtain ⟨c,hc⟩ := hc
  refine ⟨a*A+b*B+c*D,?_⟩
  rw [normI,quotient_card]; push_cast
  change N=_
  linear_combination -N*e+A*ha+B*hb+D*hc
open scoped Classical in
/-- The primitive roots of x² ≡ −n modulo a: none for a ≡ 2 mod 4, all of them otherwise. -/
lemma prim_roots {n a : ℕ} (hs : Squarefree n) (h8 : n%8=3) (ha : 0<a) :
    ((roots n a).filter (fun b : ℕ => Prim (a:ℤ) (b:ℤ) (((b:ℤ)^2+n)/a))).card=if a%4=2 then 0 else (roots n a).card := by
  classical
  have quot {b : ℕ} (hb : b∈roots n a) : ∃ C : ℤ, (b:ℤ)^2+n=a*C ∧ ((b:ℤ)^2+n)/a=C := by
    obtain ⟨C,hC⟩ := (Finset.mem_filter.mp hb).2
    exact ⟨C,hC,by rw [hC]; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast ha.ne')⟩
  split_ifs with h4
  · rw [Finset.card_eq_zero]
    apply Finset.filter_false_of_mem
    intro b hb hP
    obtain ⟨C,hC,e⟩ := quot hb
    rw [e] at hP
    apply hP 2 Nat.prime_two
    refine ⟨by exact_mod_cast (show (2:ℕ)∣a by omega),dvd_mul_right _ _,?_⟩
    have chk : ∀ b C : ZMod 4, b^2+3=2*C → C.val%2=0 := by decide
    have hc := congrArg (fun x:ℤ => (x:ZMod 4)) hC
    push_cast at hc
    rw [show (n:ZMod 4)=3 from by exact_mod_cast (ZMod.natCast_eq_natCast_iff' n 3 4).mpr (by omega),
      show (a:ZMod 4)=2 from by exact_mod_cast (ZMod.natCast_eq_natCast_iff' a 2 4).mpr (by omega)] at hc
    have hv := chk _ _ hc
    have hC4 := ZMod.val_intCast (n:=4) C
    exact Int.dvd_of_emod_eq_zero (by omega)
  · congr 1
    apply Finset.filter_true_of_mem
    intro b hb
    obtain ⟨C,hC,e⟩ := quot hb
    rw [e]
    rintro p hp ⟨⟨A,hA⟩,h2b,⟨D,hD⟩⟩
    by_cases hp2 : p=2
    · subst hp2
      have h2a : (2:ℕ)∣a := Int.natCast_dvd_natCast.mp ⟨A,by exact_mod_cast hA⟩
      obtain ⟨a',ha'⟩ : 4∣a := by omega
      have chk : ∀ b : ZMod 8, b^2+3≠0 := by decide
      have hc := congrArg (fun x:ℤ => (x:ZMod 8)) hC
      rw [hD,ha'] at hc
      push_cast at hc
      rw [show (n:ZMod 8)=3 from by exact_mod_cast (ZMod.natCast_eq_natCast_iff' n 3 8).mpr (by omega)] at hc
      apply chk _
      rw [hc]
      calc (4:ZMod 8)*a'*(2*D)=(8:ZMod 8)*(a'*D) := by ring
           _=0 := by rw [show (8:ZMod 8)=0 by decide,zero_mul]
    · have hpn : ¬(p:ℤ)∣2 := by
        intro h; have ht : p∣2 := by exact_mod_cast h
        rcases (Nat.dvd_prime Nat.prime_two).mp ht with h|h
        · exact hp.ne_one h
        · exact hp2 h
      obtain ⟨B,hB⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h2b).resolve_left hpn
      have he : (p:ℤ)*p∣n := ⟨A*D-B^2,by rw [hA,hD,hB] at hC; linear_combination hC⟩
      have ht : p*p∣n := by exact_mod_cast he
      exact hp.ne_one (Nat.isUnit_iff.mp (hs p ht))
open scoped Classical in
/-- Invertible ideals of norm m by their Hermite normal forms. -/
lemma card_invIdeals {n m : ℕ} (hn : 0<n) (hm : 0 < m) :
    Nat.card (InvIdeals n m)=
      ∑ a∈divisors m, ((roots n a).filter (fun b : ℕ => Prim (a:ℤ) (b:ℤ) (((b:ℤ)^2+n)/a))).card := by
  classical
  let P (x : Σ _ : ℕ, ℕ) : Prop := Prim (x.1:ℤ) (x.2:ℤ) (((x.2:ℤ)^2+n)/x.1)
  let e₁ : InvIdeals n m ≃ {B : NormIdeals n m // IsInv B.val} :=
    { toFun := fun I => ⟨⟨I.val,I.property.1.1,I.property.2⟩,I.property.1⟩
      invFun := fun B => ⟨B.val.val,B.property,B.val.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have key (s : indexed n m) : IsInv (ideal s.val) ↔ P (divisorEquiv hm s).val := by
    obtain ⟨C,hC⟩ := s.val.divides
    have e : ((s.val.b:ℤ)^2+n)/s.val.a=C := by
      rw [hC]; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast s.val.pos_a.ne')
    change _ ↔ Prim (s.val.a:ℤ) (s.val.b:ℤ) (((s.val.b:ℤ)^2+n)/s.val.a)
    rw [e]; exact isInv_iff_prim hn s.val hC
  let e₂ : {s : indexed n m // IsInv (ideal s.val)} ≃ {B : NormIdeals n m // IsInv B.val} :=
    Equiv.subtypeEquiv (indexedEquiv hn) (fun s => Iff.rfl)
  let e₃ : {s : indexed n m // IsInv (ideal s.val)} ≃ {x : finiteRoot n m // P x.val} :=
    Equiv.subtypeEquiv (divisorEquiv hm) key
  let S := (divisors m).sigma (roots n)
  rw [Nat.card_congr (e₁.trans (e₂.symm.trans e₃)),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S) P),
    Nat.card_congr (Equiv.subtypeEquivRight (fun x => (Finset.mem_filter (s:=S) (p:=P)).symm)),
    Nat.card_eq_finsetCard]
  have hS : S.filter P=(divisors m).sigma (fun a => (roots n a).filter (fun b : ℕ => Prim (a:ℤ) (b:ℤ) (((b:ℤ)^2+n)/a))) := by
    ext ⟨a,b⟩; simp [S,P,Finset.mem_sigma,Finset.mem_filter,and_assoc]
  rw [hS,Finset.card_sigma]
end TunnellIdealHNF
end

/- TunnellInvertibleRoots -/
section
namespace TunnellRankin
open Finset
abbrev rootSet (n a : ℕ) := {x : ZMod a // x^2 = -((n:ℕ) : ZMod a)}
noncomputable def rho (n a : ℕ) : ℕ := if a = 0 then 0 else Nat.card (rootSet n a)
lemma rho_eq_card (n a : ℕ) [NeZero a] : rho n a =
    Fintype.card {x : ZMod a // x^2 = -((n:ℕ) : ZMod a)} := by
  simp only [rho,if_neg (NeZero.ne a),Nat.card_eq_fintype_card]
lemma rho_zero (n : ℕ) : rho n 0 = 0 := by simp [rho]
lemma rho_one (n : ℕ) : rho n 1 = 1 := by
  rw [rho_eq_card]
  have : Unique (rootSet n 1) := ⟨⟨⟨0,Subsingleton.elim _ _⟩⟩,fun _ => Subsingleton.elim _ _⟩
  exact Fintype.card_unique
lemma rho_mul (n : ℕ) {a b : ℕ} (h : a.Coprime b) :
    rho n (a*b) = rho n a * rho n b := by
  classical
  rcases eq_or_ne a 0 with rfl|ha
  · simp [rho_zero]
  rcases eq_or_ne b 0 with rfl|hb
  · simp [rho_zero]
  let : NeZero a := ⟨ha⟩
  let : NeZero b := ⟨hb⟩
  let e := ZMod.chineseRemainder h
  have he (x : ZMod (a*b)) : x^2 = -((n:ℕ):ZMod (a*b)) ↔
      (e x).1^2 = -((n:ℕ):ZMod a) ∧ (e x).2^2 = -((n:ℕ):ZMod b) := by
    rw [← e.injective.eq_iff, map_pow,map_neg,map_natCast,Prod.ext_iff]
    rfl
  let E : rootSet n (a*b) ≃ rootSet n a × rootSet n b := {
    toFun := fun x => (⟨(e x.val).1,((he _).mp x.property).1⟩,⟨(e x.val).2,((he _).mp x.property).2⟩)
    invFun := fun x => ⟨e.symm (x.1.val,x.2.val),(he _).mpr (by simp [x.1.property,x.2.property])⟩
    left_inv := fun _ => Subtype.ext (by simp)
    right_inv := fun _ => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }
  simp only [rho_eq_card,← Fintype.card_prod]
  exact Fintype.card_congr E
theorem roots_lift {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (hk : ∀ x, f x = 0 → x^2 = 0)
    (n : R) (hn : IsUnit n) (h₂ : IsUnit (2:R)) :
    Function.Bijective (fun x : {x:R // x^2=n} => (⟨f x,by rw [← map_pow,x.property]⟩ : {x:S // x^2=f n})) := by
  have liftUnit (x : R) (h : IsUnit (f x)) : IsUnit x := by
    obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨t,rfl⟩ := hf s
    have he := hk (1-x*t) (by simp [hs])
    exact isUnit_iff_exists_inv.mpr ⟨t*(2-x*t),by linear_combination -he⟩
  have rootUnit (x : {x:S // x^2=f n}) : IsUnit x.val :=
    (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (x.property ▸ hn.map f)
  constructor
  · intro x y hxy
    have h : f x.val = f y.val := congrArg Subtype.val hxy
    have hu : IsUnit (x.val+y.val) := liftUnit _ (by
      rw [map_add,←h,←two_mul]
      exact (by simpa only [map_ofNat] using h₂.map f : IsUnit (2:S)).mul
        (rootUnit ⟨f x.val,by rw [←map_pow,x.property]⟩))
    obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hu
    apply Subtype.ext
    linear_combination t*(x.property - y.property) - (x.val-y.val)*ht
  · intro x
    obtain ⟨y,hy⟩ := hf x.val
    have hu : IsUnit (2*y) := h₂.mul (liftUnit _ (hy ▸ rootUnit x))
    obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hu
    have hε : f (y^2-n) = 0 := by simp [hy,x.property]
    have hε₂ := hk _ hε
    refine ⟨⟨y-(y^2-n)*t,?_⟩,Subtype.ext ?_⟩
    · linear_combination t^2*hε₂ - (y^2-n)*ht
    · simpa [hε] using (show f (y-(y^2-n)*t) = x.val by rw [map_sub,map_mul,hε,zero_mul,sub_zero,hy])
lemma rho_good_lift {n p k : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) (h2 : ¬p∣2) (hk : 0 < k) :
    rho n (p^(k+1)) = rho n (p^k) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (pow_dvd_pow p (show k ≤ k+1 by omega)) (ZMod (p^k))
  have ker (x : ZMod (p^(k+1))) (hx : f x = 0) : x^2=0 := by
    rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff] at hx
    rw [←ZMod.natCast_zmod_val x,←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact dvd_trans (pow_dvd_pow p (show k+1 ≤ k*2 by omega))
      (by simpa [pow_mul] using pow_dvd_pow_of_dvd hx 2)
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=n) hp (by omega : 0<k+1)).mpr hn
  have h₂ := (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2) hp (by omega : 0<k+1)).mpr h2
  have h := roots_lift f (ZMod.ringHom_surjective f) ker _ hu.neg (by simpa using h₂)
  have e := Equiv.ofBijective _ h
  simpa only [rho_eq_card,map_neg,map_natCast] using Fintype.card_congr e
lemma rho_good_pow {n p : ℕ} (hp : p.Prime) (hn : ¬p ∣ n) (h2 : ¬p∣2) (k : ℕ) :
    rho n (p^(k+1)) = rho n p := by
  induction k with
  | zero => simp
  | succ k ih => exact (rho_good_lift hp hn h2 (Nat.succ_pos _)).trans ih
lemma rho_ramified_pow {n p : ℕ} (hp : p.Prime) (hn : p ∣ n)
    (hs : Squarefree n) (k : ℕ) : rho n (p^(k+2)) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [rho_eq_card,Fintype.card_eq_zero_iff]
  refine ⟨fun x => ?_⟩
  have hx : p^(k+2) ∣ x.val.val^2+n := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    simpa only [ZMod.natCast_zmod_val] using (add_eq_zero_iff_eq_neg.mpr x.property))
  have h2 : p^2 ∣ x.val.val^2+n := dvd_trans (pow_dvd_pow p (by omega : 2≤k+2)) hx
  have h1 : p ∣ x.val.val^2 := (Nat.dvd_add_iff_left hn).mpr
    ((dvd_pow_self p (by decide : 2≠0)).trans h2)
  have hx2 := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h1) 2
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (by
    simpa [sq] using (Nat.dvd_add_iff_right hx2).mpr h2)
lemma rho_prime (n p : ℕ) (hp : p.Prime) (h₂ : p≠2) :
    (rho n p : ℤ) = 1+jacobiSym (-((n:ℕ):ℤ)) p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [←jacobiSym.legendreSym.to_jacobiSym,add_comm,rho_eq_card]
  simpa [Fintype.card_subtype] using legendreSym.card_sqrts p h₂ (-((n:ℕ):ℤ))
lemma rho_four {n : ℕ} (h : n%4=3) : rho n 4=2 := by
  rw [rho_eq_card,show ((n:ℕ):ZMod 4)=3 from by exact_mod_cast (ZMod.natCast_eq_natCast_iff' n 3 4).mpr (by omega)]
  decide
lemma rho_eight {n : ℕ} (h : n%8=3) (k : ℕ) : rho n (2^(k+3))=0 := by
  rw [rho_eq_card,Fintype.card_eq_zero_iff]
  refine ⟨fun x => ?_⟩
  let f := ZMod.castHom (show 8∣2^(k+3) from ⟨2^k,by ring⟩) (ZMod 8)
  have e := congrArg f x.property
  rw [map_pow,map_neg,map_natCast,show ((n:ℕ):ZMod 8)=3 from by exact_mod_cast (ZMod.natCast_eq_natCast_iff' n 3 8).mpr (by omega)] at e
  exact (show ∀ y : ZMod 8, y^2≠ -3 by decide) _ e
/-- Reciprocity for the character of ℚ(√−n), n ≡ 3 mod 4. -/
lemma recip {n p : ℕ} (hn : n%4=3) (hp : Odd p) : jacobiSym (-((n:ℕ):ℤ)) p=jacobiSym p n := by
  have h4 : p%4=1 ∨ p%4=3 := by have := Nat.odd_iff.mp hp; omega
  rw [jacobiSym.neg _ hp,ZMod.χ₄_nat_eq_if_mod_four]
  rcases h4 with h|h
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h (Nat.odd_iff.mpr (by omega))]
    simp [h,Nat.odd_iff.mp hp]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four hn h]
    simp [h,Nat.odd_iff.mp hp]
def squareIndicator : ArithmeticFunction ℤ :=
  ⟨fun m => if m ≠ 0 ∧ IsSquare m then 1 else 0,by simp⟩
lemma coprime_square_iff {a b : ℕ} (hc : a.Coprime b) :
    IsSquare (a*b) ↔ IsSquare a ∧ IsSquare b := by
  have left {x y : ℕ} (hh : x.Coprime y) (hs : IsSquare (x*y)) : IsSquare x := by
    obtain ⟨r,hr⟩ := hs
    obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow
      (by change IsUnit (x.gcd y); rw [hh.gcd_eq_one]; simp : IsUnit (gcd x y))
      (by simpa [sq] using hr : x*y=r^2)
    exact ⟨t,by simpa [sq] using ht⟩
  exact ⟨fun h => ⟨left hc h,left hc.symm (mul_comm a b ▸ h)⟩,fun h => h.1.mul h.2⟩
lemma squareIndicator_mult : squareIndicator.IsMultiplicative := by
  refine ⟨by simp [squareIndicator],?_⟩
  intro a b h
  simp only [squareIndicator,ArithmeticFunction.coe_mk,mul_ne_zero_iff,coprime_square_iff h]
  split_ifs <;> simp_all
lemma square_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    IsSquare (p^j) ↔ Even j := by
  constructor
  · rintro ⟨b,hb⟩
    rw [←sq] at hb
    have hv := congrArg (fun n : ℕ => n.factorization p) hb
    change (p^j).factorization p = (b^2).factorization p at hv
    rw [Nat.factorization_pow_self hp,Nat.factorization_pow] at hv
    simp only [Finsupp.smul_apply,smul_eq_mul] at hv
    exact ⟨b.factorization p,by omega⟩
  · rintro ⟨k,rfl⟩
    exact ⟨p^k,pow_add p k k⟩
/-- The number of primitive roots of x² ≡ −n modulo m. -/
noncomputable def primRoots (n : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun m => if m%4=2 then 0 else (rho n m:ℤ),by simp [rho_zero]⟩
lemma primRoots_mult (n : ℕ) : (primRoots n).IsMultiplicative := by
  refine ⟨by simp [primRoots,rho_one],?_⟩
  intro a b h
  simp only [primRoots,ArithmeticFunction.coe_mk]
  have odd_of {x y : ℕ} (hc : x.Coprime y) (hx : x%4=2) : y%4=1 ∨ y%4=3 := by
    by_contra hy
    have h2a : 2∣x := by omega
    have h2b : 2∣y := by omega
    have := Nat.dvd_gcd h2a h2b
    rw [hc.gcd_eq_one] at this; omega
  by_cases ha : a%4=2
  · have hb := odd_of h ha
    have : (a*b)%4=2 := by rw [Nat.mul_mod,ha]; rcases hb with e|e <;> rw [e]
    simp [ha,this]
  by_cases hb : b%4=2
  · have ha' := odd_of h.symm hb
    have : (a*b)%4=2 := by rw [Nat.mul_mod,hb]; rcases ha' with e|e <;> rw [e]
    simp [hb,this]
  have : (a*b)%4≠2 := by
    rw [Nat.mul_mod]
    have ea : a%4=0 ∨ a%4=1 ∨ a%4=3 := by omega
    have eb : b%4=0 ∨ b%4=1 ∨ b%4=3 := by omega
    rcases ea with e|e|e <;> rcases eb with e'|e'|e' <;> rw [e,e'] <;> decide
  simp [ha,hb,this,rho_mul n h]
noncomputable def localRoots (n p k : ℕ) : ℤ :=
  ∑ j ∈ range (k+1),if Even j then primRoots n (p^(k-j)) else 0
lemma convolution_pow (n p k : ℕ) (hp : p.Prime) :
    (primRoots n*squareIndicator) (p^k)=localRoots n p k := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal' (fun x y => primRoots n x*squareIndicator y),
    Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro j hj
  have hjk : j≤k := by simpa using hj
  simp [squareIndicator,Nat.pow_div hjk hp.pos,hp.ne_zero,square_prime_pow hp,mul_ite]
lemma localRoots_step (n p k : ℕ) :
    localRoots n p (k+2) = primRoots n (p^(k+2)) + localRoots n p k := by
  unfold localRoots
  rw [sum_range_succ',sum_range_succ']
  simp only [Even.zero,if_true,Nat.sub_zero,zero_add,Nat.not_even_one,if_false,add_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp [Nat.even_add]
lemma localRoots_zero (n p : ℕ) : localRoots n p 0=1 := by
  unfold localRoots
  rw [sum_range_one]
  simp [primRoots,rho_one]
lemma localRoots_one (n p : ℕ) : localRoots n p 1=primRoots n p := by
  simp [localRoots,sum_range_succ]
lemma primRoots_odd (n : ℕ) {a : ℕ} (ha : Odd a) : primRoots n a=rho n a := by
  have := Nat.odd_iff.mp ha
  simp only [primRoots,ArithmeticFunction.coe_mk]
  rw [if_neg (by omega)]
/-- The character (·/n) and the divisor sums of the reduction. -/
def chi (n : ℕ) (hn : 1<n) : ArithmeticFunction ℤ := ⟨fun e => jacobiSym e n,by simp [jacobiSym.zero_left hn]⟩
lemma chi_mult (n : ℕ) (hn : 1<n) : (chi n hn).IsMultiplicative :=
  ⟨by simp [chi],fun _ => by simp [chi,jacobiSym.mul_left]⟩
lemma rcount_eq (n : ℕ) (hn : 1<n) (m : ℕ) :
    (chi n hn*(ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m=TunnellIdealHNF.rcount n m := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]; rfl
lemma rcount_prime_pow (n p k : ℕ) (hp : p.Prime) :
    TunnellIdealHNF.rcount n (p^k)=∑ j∈range (k+1),(jacobiSym p n)^j := by
  rw [TunnellIdealHNF.rcount,Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro j _
  rw [Nat.cast_pow,jacobiSym.pow_left]
lemma localRoots_eq {n : ℕ} (hs : Squarefree n) (h8 : n%8=3) (p k : ℕ) (hp : p.Prime) (h2 : p≠2) :
    localRoots n p k = ∑ j ∈ range (k+1),(jacobiSym p n)^j := by
  have ho := hp.odd_of_ne_two h2
  have hw : jacobiSym (-((n:ℕ):ℤ)) p=jacobiSym p n := recip (by omega) ho
  have hp2 : ¬p∣2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  induction k using Nat.twoStepInduction with
  | zero => simp [localRoots_zero]
  | one => rw [localRoots_one,primRoots_odd n ho,rho_prime n p hp h2,hw]; simp [sum_range_succ]
  | more k ih _ =>
    rw [localRoots_step,ih,sum_range_succ (n:=k+2),sum_range_succ (n:=k+1)]
    suffices h : (primRoots n (p^(k+2)):ℤ) = (jacobiSym p n)^(k+1) * (1+jacobiSym p n) by
      rw [h,pow_succ (jacobiSym (p:ℤ) n) (k+1)]
      ring
    rw [primRoots_odd n ho.pow]
    by_cases hz : p∣n
    · have h0 : jacobiSym (p:ℤ) n=0 := by
        haveI : NeZero n := ⟨by omega⟩
        apply jacobiSym.eq_zero_iff_not_coprime.mpr
        rw [Int.gcd_natCast_natCast,Nat.gcd_eq_left hz]; exact hp.ne_one
      simp [rho_ramified_pow hp hz hs,h0]
    · have hc : Int.gcd (p:ℤ) n=1 := by
        rw [Int.gcd_natCast_natCast]; exact (hp.coprime_iff_not_dvd.mpr hz)
      rw [rho_good_pow hp hz hp2 (k+1),rho_prime n p hp h2,hw]
      rcases jacobiSym.eq_one_or_neg_one hc with h|h <;> rw [h] <;> simp
/-- The 2-adic factor: 1 + 2·4^(−s). -/
def tw : ArithmeticFunction ℤ := ⟨fun m => if m=1 then 1 else if m=4 then 2 else 0,by simp⟩
lemma tw_mult : tw.IsMultiplicative := by
  refine ⟨by simp [tw],?_⟩
  intro a b h
  simp only [tw,ArithmeticFunction.coe_mk]
  by_cases ha : a=1
  · subst ha; simp
  by_cases hb : b=1
  · subst hb; simp
  have h1 : a*b≠1 := fun e => ha (Nat.eq_one_of_mul_eq_one_right e)
  have h4 : a*b≠4 := by
    intro e
    have hd : a∣4 := ⟨b,e.symm⟩
    have hle := Nat.le_of_dvd (by norm_num) hd
    interval_cases a
    · omega
    · omega
    · have : b=2 := by omega
      subst this; revert h; decide
    · omega
    · omega
  have h44 : ¬(a=4 ∧ b=4) := by rintro ⟨rfl,rfl⟩; revert h; decide
  rw [if_neg h1,if_neg h4,if_neg ha,if_neg hb]
  by_cases a4 : a=4 <;> by_cases b4 : b=4 <;> simp [a4,b4]
  exact h44 ⟨a4,b4⟩
lemma twist_apply (n : ℕ) (hn : 1<n) {m : ℕ} (hm : 0 < m) :
    (tw*(chi n hn*(ArithmeticFunction.zeta : ArithmeticFunction ℤ))) m=
      TunnellIdealHNF.rcount n m+if 4∣m then 2*TunnellIdealHNF.rcount n (m/4) else 0 := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
    (fun x y => tw x*(chi n hn*(ArithmeticFunction.zeta : ArithmeticFunction ℤ)) y)]
  simp_rw [rcount_eq]
  have hterm (x : ℕ) : tw x*TunnellIdealHNF.rcount n (m/x)=
      (if x=1 then TunnellIdealHNF.rcount n m else 0)+(if x=4 then 2*TunnellIdealHNF.rcount n (m/4) else 0) := by
    by_cases h1 : x=1
    · subst h1; simp [tw]
    by_cases h4 : x=4
    · subst h4; simp [tw]
    simp [tw,h1,h4]
  simp_rw [hterm]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
  simp [Nat.mem_divisors,hm.ne']
lemma alternating (k : ℕ) : ∑ j∈range (k+1),(-1:ℤ)^j=if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    by_cases h : Even k
    · have h' : ¬Even (k+1) := by rw [Nat.even_add_one]; exact not_not.mpr h
      rw [if_pos h,if_neg h',Odd.neg_one_pow (Nat.not_even_iff_odd.mp h')]; norm_num
    · have h' : Even (k+1) := by rw [Nat.even_add_one]; exact h
      rw [if_neg h,if_pos h',Even.neg_one_pow h']; norm_num
lemma two_weight {n : ℕ} (h8 : n%8=3) : jacobiSym ((2:ℕ):ℤ) n= -1 := by
  have h := jacobiSym.at_two (b:=n) (Nat.odd_iff.mpr (by omega))
  rw [ZMod.χ₈_nat_eq_if_mod_eight] at h
  rw [Nat.cast_ofNat,h]; simp [show n%2≠0 by omega,show ¬(n%8=1 ∨ n%8=7) by omega]
lemma local_two {n : ℕ} (h8 : n%8=3) (k : ℕ) :
    localRoots n 2 k=TunnellIdealHNF.rcount n (2^k)+if 4∣2^k then 2*TunnellIdealHNF.rcount n (2^k/4) else 0 := by
  have r (j : ℕ) : TunnellIdealHNF.rcount n (2^j)=if Even j then 1 else 0 := by
    rw [rcount_prime_pow n 2 j Nat.prime_two,two_weight h8,alternating]
  have L (j : ℕ) : localRoots n 2 (j+2)=if Even j then 3 else 0 := by
    induction j using Nat.twoStepInduction with
    | zero =>
      rw [localRoots_step,localRoots_zero]
      simp [primRoots,rho_four (show n%4=3 by omega)]
    | one =>
      rw [localRoots_step,localRoots_one]
      have e8 := rho_eight h8 0
      simp only [primRoots,ArithmeticFunction.coe_mk]
      norm_num at e8 ⊢
      rw [e8]
    | more j ih _ =>
      rw [localRoots_step,ih]
      have e8 := rho_eight h8 (j+1)
      have hm : (2^(j+2+2))%4≠2 := by
        have : 2^(j+2+2)=4*2^(j+2) := by ring
        omega
      simp only [primRoots,ArithmeticFunction.coe_mk,if_neg hm]
      rw [show j+2+2=j+1+3 by ring,e8]
      simp [Nat.even_add]
  rcases k with _|_|k
  · rw [localRoots_zero]; simp [TunnellIdealHNF.rcount]
  · have r1 := r 1
    rw [pow_one] at r1
    rw [localRoots_one]; simp [primRoots,r1]
  · have hd : 4∣2^(k+2) := ⟨2^k,by ring⟩
    have hq : 2^(k+2)/4=2^k := by rw [show 2^(k+2)=4*2^k by ring]; exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [L,if_pos hd,hq,r,r]
    by_cases h : Even k <;> simp [h,Nat.even_add]
theorem primRoots_convolution {n : ℕ} (hs : Squarefree n) (h8 : n%8=3) :
    primRoots n*squareIndicator=tw*(chi n (by omega)*(ArithmeticFunction.zeta : ArithmeticFunction ℤ)) := by
  have hn1 : 1<n := by omega
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ ((primRoots_mult n).mul squareIndicator_mult) _
    (tw_mult.mul ((chi_mult n hn1).mul ArithmeticFunction.isMultiplicative_zeta.natCast))).mpr
  intro p k hp
  rw [convolution_pow n p k hp,twist_apply n hn1 (pow_pos hp.pos k)]
  by_cases h2 : p=2
  · subst h2; exact local_two h8 k
  · have h4 : ¬4∣p^k := by
      intro h
      have : 2∣p^k := (show 2∣4 by norm_num).trans h
      exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow this)).symm
    rw [if_neg h4,add_zero,localRoots_eq hs h8 p k hp h2,rcount_prime_pow n p k hp]
end TunnellRankin
end

/- TunnellInvertibleIdealCount -/
section
namespace TunnellIdealHNF
open Finset TunnellRankin
/-- The number of invertible ideals of norm m of the order of conductor 2. -/
theorem inv_ideal_count {n m : ℕ} (hs : Squarefree n) (h8 : n%8=3) (hm : 0 < m) :
    (Nat.card (InvIdeals n m):ℤ)=rcount n m+if 4∣m then 2*rcount n (m/4) else 0 := by
  classical
  have hn : 0<n := by omega
  rw [←twist_apply n (by omega) hm,←primRoots_convolution hs h8,card_invIdeals hn hm,
    ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => primRoots n x*squareIndicator y),
    divisors,sum_filter]
  push_cast
  apply sum_congr rfl
  intro a ha
  have hap := Nat.pos_of_mem_divisors ha
  obtain ⟨hdiv,hm0⟩ := Nat.mem_divisors.mp ha
  have hq : 0 < m / a := Nat.div_pos (Nat.le_of_dvd hm hdiv) hap
  letI : NeZero a := ⟨hap.ne'⟩
  have h : (roots n a).card=rho n a := by
    rw [roots_zmod _ _ hap,rho_eq_card,Fintype.card_subtype]
  rw [prim_roots hs h8 hap,h]
  simp only [primRoots,squareIndicator,ArithmeticFunction.coe_mk]
  by_cases hsq : IsSquare (m/a) <;> by_cases h4 : a%4=2 <;> simp [hsq,h4,hq.ne']
end TunnellIdealHNF
end

/- TunnellEmbeddedIdeals -/
section
namespace TunnellEmbeddedIdeals
open TunnellIdealHNF TunnellShell TunnellHurwitz TunnellToricClass
def image {n : ℕ} {v : Triple} (hv : v∈shell n) (I : Ideal (TunnellIdealHNF.R n)) : Lattice :=
  I.toAddSubgroup.toIntSubmodule.map ((embed n v hv).toAddMonoidHom.toIntLinearMap)
lemma mem_image {n : ℕ} {v : Triple} (hv : v∈shell n) {I : Ideal (TunnellIdealHNF.R n)} {q : Q} :
    q∈image hv I ↔ ∃ z∈I, embed n v hv z=q := Iff.rfl
lemma embed_inj {n : ℕ} {v : Triple} (hn : Squarefree n) (hv : v∈shell n) : Function.Injective (embed n v hv) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  obtain ⟨x,y,z,he⟩ := primitive hn hv
  have e₁ := congrArg QuaternionAlgebra.re h
  have e₂ := congrArg QuaternionAlgebra.imI h
  have e₃ := congrArg QuaternionAlgebra.imJ h
  have e₄ := congrArg QuaternionAlgebra.imK h
  change (a:ℚ)=c at e₁
  change (b:ℚ)*v.1=d*v.1 at e₂
  change (b:ℚ)*v.2.1=d*v.2.1 at e₃
  change (b:ℚ)*v.2.2=d*v.2.2 at e₄
  apply Zsqrtd.ext (by exact_mod_cast e₁)
  have h' : (v.1:ℚ)*x+v.2.1*y+v.2.2*z=1 := by exact_mod_cast he
  have H : (b:ℚ)=d := by linear_combination x*e₂+y*e₃+z*e₄-(b-d)*h'
  exact_mod_cast H
lemma image_injective {n : ℕ} {v : Triple} (hn : Squarefree n) (hv : v∈shell n) : Function.Injective (image hv) := by
  intro I K he; ext z
  have h (J : Ideal _) : (embed n v hv z)∈image hv J ↔ z∈J := by
    constructor
    · rintro ⟨y,hy,ey⟩; exact embed_inj hn hv ey ▸ hy
    · intro hz; exact ⟨z,hz,rfl⟩
  rw [←h,he,h]
lemma image_order {n : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n) :
    image hv ⊤=J v v := by
  ext q
  constructor
  · rw [mem_image]; rintro ⟨z,_,rfl⟩
    exact ⟨embed_integral _ _ _ _,by rw [←embed_root n v hv,←map_mul,←map_mul,mul_comm]⟩
  · rintro ⟨hq,he⟩; obtain ⟨z,ez⟩ := integral_centralizer hn hv hq he.symm
    exact ⟨z,Submodule.mem_top,ez.symm⟩
lemma image_mul {n : ℕ} {v : Triple} (hv : v∈shell n) (A B : Ideal (R n)) :
    image hv (A*B)=image hv A*image hv B := by
  apply le_antisymm
  · intro q hq; obtain ⟨z,hz,rfl⟩ := (mem_image _).mp hq
    apply Submodule.mul_induction_on (C := fun a => embed n v hv a ∈ image hv A*image hv B) hz
    · intro a ha b hb
      rw [map_mul]
      exact Submodule.mul_mem_mul ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    · intro a b ha hb
      rw [map_add]; exact add_mem ha hb
  · apply Submodule.mul_le.mpr
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := (mem_image _).mp hx
    obtain ⟨b,hb,rfl⟩ := (mem_image _).mp hy
    exact ⟨a*b,Ideal.mul_mem_mul ha hb,map_mul (embed n v hv) a b⟩
lemma image_principal {n : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n) (a : R n) :
    image hv (Ideal.span {a})=line (embed n v hv a)*J v v := by
  rw [←image_order hn h2 hv]
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩; obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hz
    exact Submodule.mem_span_singleton_mul.mpr ⟨_,⟨b,Submodule.mem_top,rfl⟩,(map_mul ..).symm⟩
  · intro h
    obtain ⟨t,ht,rfl⟩ := Submodule.mem_span_singleton_mul.mp h
    obtain ⟨b,_,rfl⟩ := (mem_image _).mp ht
    exact ⟨a*b,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),map_mul (embed n v hv) a b⟩
lemma center_image {n : ℕ} {v : Triple} (hv : v∈shell n) (I : Ideal (R n)) : image hv I≤C v := by
  intro q hq; obtain ⟨a,_,rfl⟩ := (mem_image _).mp hq; apply mem_C.mpr; rw [←embed_root n v hv,←map_mul,←map_mul,mul_comm]
lemma image_isIdeal {n : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n) (I : Ideal (R n)) (hI : IsInv I) :
    isIdeal v (image hv I) := by
  let N : Q := normI I
  have hpos := normI_positive (show 0<n by omega) I hI.1
  have hN : N≠0 := by intro h; have H := congrArg QuaternionAlgebra.re h; change ((normI I:ℕ):ℚ)=0 at H; exact hpos.ne' (by exact_mod_cast H)
  have his : ∀ x : Q, x*N=N*x := fun x => (Nat.cast_comm (normI I) x).symm
  have hN' : N⁻¹∈C v := mem_C.mpr (show Commute ((TunnellHurwitz.pure) v) N from his _).inv_right₀
  let K := image hv (conjugate I)*line N⁻¹
  have hline : line N⁻¹ ≤ C v := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hN')
  have hK : K≤C v := (mul_le_mul' (center_image hv _) hline).trans (mul_C v)
  refine ⟨fun q hq => by obtain ⟨x,_,rfl⟩ := (mem_image _).mp hq; exact embed_integral _ _ _ _,center_image hv _,?_,K,hK,?_⟩
  · rw [←image_order hn h2 hv,←image_mul,Ideal.mul_top]
  · change image hv I*(image hv (conjugate I)*line N⁻¹)=_
    rw [←mul_assoc,←image_mul,hI.2,principal,image_principal hn h2 hv,map_natCast]
    change line N * J v v * line N⁻¹ = _
    rw [mul_assoc,ideals_comm hn hv (show J v v ≤ C v from fun _ h => mem_C.mpr h.2) hline,
      ←mul_assoc,line_mul,mul_inv_cancel₀ hN,line_one,one_mul]
def preimage {n : ℕ} {v : Triple} (hv : v∈shell n) (A : IntegralIdeal v) : Ideal (R n) where
  carrier := {x | embed n v hv x∈A.val}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; change embed n v hv (x+y)∈A.val; rw [map_add]; exact A.val.add_mem hx hy
  smul_mem' := by
    intro x y hy
    have hx : embed n v hv x∈J v v := ⟨embed_integral _ _ _ _,by rw [←embed_root n v hv,←map_mul,←map_mul,mul_comm]⟩
    change embed n v hv (x*y)∈A.val
    rw [mul_comm,map_mul,←A.property.2.2.1]
    exact Submodule.mul_mem_mul hy hx
lemma image_preimage {n : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n) (A : IntegralIdeal v) :
    image hv (preimage hv A)=A.val := by
  ext q; constructor
  · rintro ⟨a,ha,rfl⟩; exact ha
  · intro hq
    obtain ⟨z,he⟩ := integral_centralizer hn hv (A.property.1 hq) (mem_C.mp (A.property.2.1 hq)).symm
    refine (mem_image _).mpr ⟨z,?_,he.symm⟩
    change embed n v hv z∈A.val; rwa [←he]
lemma preimage_ne_bot {n : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n) (A : IntegralIdeal v) :
    preimage hv A≠⊥ := by
  intro h
  have he := image_preimage hn h2 hv A
  rw [h] at he
  have hbot : image hv ⊥=⊥ := by apply le_antisymm _ bot_le; rintro _ ⟨x,hx,rfl⟩; rw [show x=0 from hx,map_zero]; exact Submodule.zero_mem _
  obtain ⟨B,_,hB⟩ := A.property.2.2.2
  rw [←he,hbot,Submodule.bot_mul] at hB
  have h₁ := one_J v; rw [←hB] at h₁
  exact one_ne_zero h₁
/-- The ideal behind an invertible lattice is invertible. -/
lemma preimage_inv {n : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n) (A : IntegralIdeal v) :
    IsInv (preimage hv A) := by
  have hne := preimage_ne_bot hn h2 hv A
  obtain ⟨t,ht,htI⟩ := int_pos_mem (show 0<n by omega) _ hne
  obtain ⟨_,hAC,hAR,B,hB,hAB⟩ := A.property
  have hco : J v v ≤ C v := fun _ h => mem_C.mpr h.2
  let B' := B*J v v
  have hB' : B'≤C v := (mul_le_mul' hB hco).trans (mul_C v)
  have hAB' : A.val*B'=J v v := by
    change A.val*(B*J v v)=_; rw [←mul_assoc,hAB,J_comp hn h2 hv hv]
  let T : Lattice := line (t:Q)*B'
  have hT : T≤J v v := by
    have hmem : (t:Q)∈A.val := by
      have := htI; change embed n v hv (t:R n)∈A.val at this; rwa [map_natCast] at this
    calc T ≤ A.val*B' := mul_le_mul_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)) _
         _ = J v v := hAB'
  have hTJ : T*J v v=T := by change line (t:Q)*(B*J v v)*J v v=_; rw [mul_assoc,mul_assoc,J_comp hn h2 hv hv]
  let K : Ideal (R n) :=
    { carrier := {x | embed n v hv x∈T}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy; change embed n v hv (x+y)∈T; rw [map_add]; exact T.add_mem hx hy
      smul_mem' := by
        intro x y hy
        have hx : embed n v hv x∈J v v := ⟨embed_integral _ _ _ _,by rw [←embed_root n v hv,←map_mul,←map_mul,mul_comm]⟩
        change embed n v hv (x*y)∈T
        rw [mul_comm,map_mul,←hTJ]
        exact Submodule.mul_mem_mul hy hx }
  have hK : image hv K=T := by
    ext q; constructor
    · rintro ⟨a,ha,rfl⟩; exact ha
    · intro hq
      have hq' := hT hq
      rw [←image_order hn h2 hv] at hq'
      obtain ⟨z,_,rfl⟩ := (mem_image _).mp hq'
      exact (mem_image _).mpr ⟨z,hq,rfl⟩
  have ht0 : (t:R n)≠0 := by
    intro e; have := congrArg Zsqrtd.re e; simp at this; omega
  apply isInv_of_mul_principal hn h2 ht0 (J:=K)
  apply image_injective hn hv
  rw [image_mul,image_preimage hn h2 hv,hK,principal,image_principal hn h2 hv,map_natCast]
  change A.val*(line (t:Q)*B')=_
  have hl : line (t:Q)≤C v := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_C.mpr (Nat.cast_comm t _).symm))
  rw [←mul_assoc,ideals_comm hn hv hAC hl,mul_assoc,hAB']
noncomputable def integralEquiv {n : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n) :
    {I : Ideal (R n) // IsInv I} ≃ IntegralIdeal v where
  toFun I := ⟨image hv I.val,image_isIdeal hn h2 hv I.val I.property⟩
  invFun A := ⟨preimage hv A,preimage_inv hn h2 hv A⟩
  left_inv I := Subtype.ext (image_injective hn hv (image_preimage hn h2 hv _))
  right_inv A := Subtype.ext (image_preimage hn h2 hv A)
end TunnellEmbeddedIdeals
end

/- TunnellIdealGenerators -/
section
namespace TunnellIdealGenerators
open TunnellIdealHNF TunnellShell TunnellHurwitz TunnellToricClass TunnellEmbeddedIdeals
noncomputable section
lemma domain {n : ℕ} (hn : 0<n) : IsDomain (R n) := by
  letI : NoZeroDivisors (R n) := ⟨by
    intro x y h
    by_contra! hxy
    have hN := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero] at hN
    exact (mul_pos (positive_norm hn hxy.1) (positive_norm hn hxy.2)).ne' hN⟩
  exact NoZeroDivisors.to_isDomain _
lemma unit_sign {n : ℕ} (hn : 2≤n) (u : (R n)ˣ) : (u:R n)=1 ∨ (u:R n)= -1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (d:= -(n:ℤ)) (by omega) u.val).mpr u.isUnit
  change u.val.re*u.val.re- -(n:ℤ)*u.val.im*u.val.im=1 at h
  have h0 : u.val.im=0 := by
    by_contra hn0
    have hi : 1≤u.val.im*u.val.im := mul_self_pos.mpr hn0
    nlinarith [mul_le_mul_of_nonneg_left hi (show 0≤(n:ℤ) by omega),mul_self_nonneg u.val.re]
  rw [h0] at h
  have he : (u.val.re-1)*(u.val.re+1)=0 := by nlinarith
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl (Zsqrtd.ext (by change u.val.re=1; omega) h0)
  · exact Or.inr (Zsqrtd.ext (by change u.val.re= -1; omega) (by simpa using h0))
lemma generator_sign {n : ℕ} (hn : 2≤n) {x y : R n} (h : principal x=principal y) :
    y=x ∨ y= -x := by
  letI := domain (show 0<n by omega)
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  rcases unit_sign hn u with h|h <;> simp [h] at hu <;> exact (by tauto)
def divide {n : ℕ} (I : Ideal (R n)) (x : R n) : Ideal (R n) :=
  (principal x*conjugate I).colon {(normI I:R n)}
lemma mul_right_cancel_ideal {n : ℕ} (hn : Squarefree n) (h2 : n%8=3)
    {I A B : Ideal (R n)} (hI : IsInv I) (h : A*I=B*I) : A=B := by
  letI := domain (show 0<n by omega)
  apply (Ideal.span_singleton_mul_left_inj (Nat.cast_ne_zero.mpr (normI_positive (by omega) I hI.1).ne')).mp
  change A*principal (normI I:R n)=B*principal (normI I:R n)
  rw [←hI.2,←mul_assoc,←mul_assoc,h]
lemma divide_mul {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {I : Ideal (R n)} (hI : IsInv I) {x : R n} (hx : x∈I) :
    divide I x*I=principal x := by
  letI := domain (show 0<n by omega)
  let P := principal x*conjugate I
  let N : R n := normI I
  have hp0 : principal x≤I := by rw [principal,Ideal.span_singleton_le_iff_mem]; exact hx
  have hp : P≤principal N := (mul_le_mul_left hp0 _).trans_eq (hI.2)
  have hP : divide I x*principal N = P := by
    ext t
    rw [principal,Ideal.mem_mul_span_singleton]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact Submodule.mem_colon_singleton.mp hy
    · intro ht
      obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (hp ht)
      exact ⟨y,Submodule.mem_colon_singleton.mpr (show y*N∈P by rwa [mul_comm,←hy]),(mul_comm _ _).trans hy.symm⟩
  have hN : N≠0 := Nat.cast_ne_zero.mpr (normI_positive (by omega) I hI.1).ne'
  apply (Ideal.span_singleton_mul_left_inj hN).mp
  change divide I x*I*principal N=principal x*principal N
  calc
    _ = (divide I x*principal N)*I := by ac_rfl
    _ = principal x*(I*conjugate I) := by rw [hP]; dsimp [P]; ac_rfl
    _ = _ := by rw [hI.2]
lemma image_principal_mul {n : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n)
    (x : R n) (I : Ideal (R n)) : image hv (principal x * I) = line (embed n v hv x)*image hv I := by
  rw [image_mul,principal,image_principal hn h2 hv, mul_assoc,←image_order hn h2 hv,←image_mul,Ideal.top_mul]
theorem inverse_class_iff {n : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n)
    {I B : Ideal (R n)} (hI : IsInv I) :
    homothetic v (image hv (conjugate I)) (image hv B) ↔ ∃ x : R n, x≠0 ∧ B*I=principal x := by
  let N : Q := normI I
  have hN : N≠0 := by
    intro h
    have H := congrArg QuaternionAlgebra.re h
    change ((normI I:ℕ):ℚ)=0 at H
    exact (normI_positive (by omega) I hI.1).ne' (by exact_mod_cast H)
  have hNc : N∈C v := mem_C.mpr (Nat.cast_comm (normI I) _).symm
  constructor
  · rintro ⟨c,_,hc,e⟩
    have h : image hv (B*I)=line (c*N)*J v v := by
      rw [image_mul,←e,mul_assoc,←image_mul,mul_comm (conjugate I),hI.2,principal,image_principal hn h2 hv,map_natCast,←mul_assoc,line_mul]
    have hm : c*N ∈ image hv (B*I) := by
      rw [h]; exact Submodule.mem_span_singleton_mul.mpr ⟨1,one_J v,mul_one _⟩
    obtain ⟨x,_,ex⟩ := (mem_image _).mp hm
    refine ⟨x,fun H => (mul_ne_zero hc hN) (by simpa [H] using ex.symm),image_injective hn hv ?_⟩
    rw [h,principal,image_principal hn h2 hv,ex]
  · rintro ⟨x,hx,e⟩
    let X := embed n v hv x
    have hX : X≠0 := fun h => hx (embed_inj hn hv (h.trans (map_zero _).symm))
    have hXc : X∈C v := center_image hv (principal x) ⟨x,Ideal.mem_span_singleton_self _,rfl⟩
    have he : line N*image hv B = line X*image hv (conjugate I) := by
      have H : principal (normI I:R n)*B = principal x*conjugate I := by
        rw [←hI.2,←e]; ac_rfl
      have H' := congrArg (image hv) H
      rw [image_principal_mul hn h2 hv,image_principal_mul hn h2 hv,map_natCast] at H'
      exact H'
    refine ⟨N⁻¹*X,(mul_C v) (Submodule.mul_mem_mul (mem_C.mpr ((show Commute _ N from mem_C.mp hNc).inv_right₀)) hXc),
      mul_ne_zero (inv_ne_zero hN) hX,?_⟩
    rw [←line_mul,mul_assoc,←he,←mul_assoc,two_sided_inverse hN,one_mul]
end
end TunnellIdealGenerators
end

/- TunnellInvertibleIdealsFinite -/
section
namespace TunnellIdealHNF
lemma finite_invIdeals {n m : ℕ} (hn : 0<n) (hm : 0 < m) : Finite (InvIdeals n m) := by
  have : Finite (NormIdeals n m) := Finite.of_equiv (finiteRoot n m) ((divisorEquiv hm).symm.trans (indexedEquiv hn))
  exact Finite.of_injective (fun B : InvIdeals n m => (⟨B.val,B.property.1.1,B.property.2⟩ : NormIdeals n m))
    (fun a b h => Subtype.ext (congrArg (fun B : NormIdeals n m => B.val) h))
end TunnellIdealHNF
end

/- TunnellIdealRepresentations -/
section
namespace TunnellIdealGenerators
open TunnellIdealHNF TunnellShell TunnellHurwitz TunnellToricClass TunnellEmbeddedIdeals
noncomputable section
abbrev Representations {n : ℕ} (I : Ideal (R n)) (m : ℕ) := {x : R n // x∈I ∧ x≠0 ∧ x.norm.toNat=m*normI I}
abbrev InverseClass {n : ℕ} {v : Triple} (hv : v∈shell n) (I : Ideal (R n)) (m : ℕ) :=
  {B : InvIdeals n m // homothetic v (image hv (conjugate I)) (image hv B.val)}
variable {n m : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n)
  {I : Ideal (R n)} (hI : IsInv I)
def gen (b : InverseClass hv I m) : R n := ((inverse_class_iff hn h2 hv hI).mp b.property).choose
lemma gen_spec (b : InverseClass hv I m) :
    gen hn h2 hv hI b≠0 ∧ b.val.val*I=principal (gen hn h2 hv hI b) :=
  ((inverse_class_iff hn h2 hv hI).mp b.property).choose_spec
def mkRep (b : InverseClass hv I m) : Representations I m := ⟨gen hn h2 hv hI b,by
  obtain ⟨h₀,he⟩ := gen_spec hn h2 hv hI b
  refine ⟨Ideal.mul_le_right (I:=b.val.val) (J:=I) (he.symm ▸ Ideal.mem_span_singleton_self _),h₀,?_⟩
  rw [←normI_principal hn h2 h₀,←he,normI_mul hn h2 b.val.property.1 hI,show normI b.val.val=m from b.val.property.2]⟩
def repNeg (x : Representations I m) : Representations I m :=
  ⟨-x.val,I.neg_mem x.property.1,neg_ne_zero.mpr x.property.2.1,by simpa only [Zsqrtd.norm_neg] using x.property.2.2⟩
def pick (s : Bool) (b : InverseClass hv I m) : Representations I m :=
  if s then mkRep hn h2 hv hI b else repNeg (mkRep hn h2 hv hI b)
lemma pick_principal (s : Bool) (b : InverseClass hv I m) :
    principal (pick hn h2 hv hI s b).val=b.val.val*I := by
  have he := (gen_spec hn h2 hv hI b).2.symm
  cases s
  · exact (Ideal.span_singleton_neg _).trans he
  · exact he
def repIdeal (x : Representations I m) : InverseClass hv I m := by
  have he := divide_mul hn h2 hI x.property.1
  have hB : IsInv (divide I x.val) := isInv_of_mul_principal hn h2 x.property.2.1 he
  have hnorm : normI (divide I x.val)*normI I=m*normI I := by
    rw [←normI_mul hn h2 hB hI,he,normI_principal hn h2 x.property.2.1,x.property.2.2]
  exact ⟨⟨divide I x.val,hB,Nat.mul_right_cancel (normI_positive (by omega) I hI.1) hnorm⟩,
    (inverse_class_iff hn h2 hv hI).mpr ⟨_,x.property.2.1,he⟩⟩
lemma neg_ne_self {x : R n} (hx : x≠0) : -x≠x := by
  intro e; apply hx; apply Zsqrtd.ext
  · have h := congrArg Zsqrtd.re e; change -x.re=x.re at h; change x.re=0; omega
  · have h := congrArg Zsqrtd.im e; change -x.im=x.im at h; change x.im=0; omega
def repEquiv : Bool × InverseClass hv I m ≃ Representations I m := by
  let f (t : Bool × InverseClass hv I m) := pick hn h2 hv hI t.1 t.2
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨s,b⟩ ⟨s',b'⟩ h
    have he := congrArg (fun x : Representations I m => principal x.val) h
    change principal (pick hn h2 hv hI s b).val=principal (pick hn h2 hv hI s' b').val at he
    rw [pick_principal,pick_principal] at he
    have eb : b=b' := Subtype.ext (Subtype.ext (mul_right_cancel_ideal hn h2 hI he))
    subst b'
    have ex := congrArg Subtype.val h
    obtain hs | hs := Bool.dichotomy s
    all_goals obtain hs' | hs' := Bool.dichotomy s'
    all_goals subst s; subst s'
    · rfl
    · exact False.elim (neg_ne_self (gen_spec hn h2 hv hI b).1 ex)
    · exact False.elim (neg_ne_self (gen_spec hn h2 hv hI b).1 ex.symm)
    · rfl
  · intro x
    let b := repIdeal hn h2 hv hI x
    have he : principal (gen hn h2 hv hI b)=principal x.val :=
      (gen_spec hn h2 hv hI b).2.symm.trans (divide_mul hn h2 hI x.property.1)
    rcases generator_sign (by omega) he with h|h
    · exact ⟨(true,b),Subtype.ext h.symm⟩
    · exact ⟨(false,b),Subtype.ext h.symm⟩
include hn h2 hI in
theorem classwise_count : Nat.card (Representations I m)=2*Nat.card (InverseClass hv I m) := by
  rw [←Nat.card_congr (repEquiv hn h2 hv hI),Nat.card_prod]
  simp
end
end TunnellIdealGenerators
end

/- TunnellClassThetaCount -/
section
namespace TunnellClassThetaCount
open TunnellHurwitz TunnellToricLocal TunnellToric TunnellIdealHNF TunnellShell TunnellToricClass TunnellEmbeddedIdeals TunnellIdealGenerators
noncomputable section
variable {n m : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n)
def liftClass (c : ProperIdealClass v) : Ideal (R n) := conjugate (preimage hv c.out)
def classOf (B : InvIdeals n m) : ProperIdealClass v :=
  Quotient.mk _ (integralEquiv hn h2 hv ⟨B.val,B.property.1⟩)
lemma conj_invol (I : Ideal (R n)) : conjugate (conjugate I)=I := by
  ext x; simp only [mem_conjugate,star_star]
lemma conj_ne_bot {I : Ideal (R n)} (hI : I≠⊥) : conjugate I≠⊥ := by
  intro h; apply hI; rw [←conj_invol I,h]; ext t; simp [mem_conjugate]
include hn h2 in
lemma lift_ne_bot (c : ProperIdealClass v) : IsInv (liftClass hv c) :=
  isInv_conjugate hn h2 (preimage_inv hn h2 hv c.out)
lemma fiber_iff (c : ProperIdealClass v) (B : InvIdeals n m) :
    homothetic v (image hv (conjugate (liftClass hv c))) (image hv B.val) ↔ classOf hn h2 hv B=c := by
  rw [liftClass,conj_invol,image_preimage hn h2 hv]
  calc
    _ ↔ Quotient.mk (idealSetoid v) c.out=classOf hn h2 hv B := Quotient.eq.symm
    _ ↔ _ := by rw [Quotient.out_eq,eq_comm]
def fiberEquiv (c : ProperIdealClass v) :
    InverseClass hv (liftClass hv c) m ≃ {B : InvIdeals n m // classOf hn h2 hv B=c} :=
  Equiv.subtypeEquivRight (fiber_iff hn h2 hv c)
theorem total_count (hm : 0 < m) :
    letI := Fintype.ofEquiv ↥(representatives n) (idealEquiv hn h2 hv).symm
    (∑ c : ProperIdealClass v, Nat.card (Representations (liftClass hv c) m))=2*Nat.card (InvIdeals n m) := by
  classical
  letI := Fintype.ofEquiv ↥(representatives n) (idealEquiv hn h2 hv).symm
  have hfin : Finite (InvIdeals n m) := finite_invIdeals (by omega) hm
  letI : Fintype (InvIdeals n m) := Fintype.ofFinite _
  calc
    _=∑ c : ProperIdealClass v, 2*Nat.card {B : InvIdeals n m // classOf hn h2 hv B=c} := by
      apply Finset.sum_congr rfl
      intro c _
      rw [classwise_count hn h2 hv (lift_ne_bot hn h2 hv c),Nat.card_congr (fiberEquiv hn h2 hv c)]
    _=_ := by
      rw [←Finset.mul_sum,←Nat.card_sigma,Nat.card_congr (Equiv.sigmaFiberEquiv (classOf hn h2 hv : InvIdeals n m → _))]
end
end TunnellClassThetaCount
end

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

/- TunnellProperClassGroup -/
section
namespace TunnellProperClassGroup
open TunnellIdealHNF TunnellIdealGenerators TunnellClassThetaCount TunnellToricClass TunnellShell TunnellEmbeddedIdeals TunnellHurwitz
noncomputable section
variable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
def cls {I : Ideal (R n)} (hI : IsInv I) : ProperIdealClass v :=
  Quotient.mk _ (integralEquiv hn h2 hv ⟨I,hI⟩)
lemma cls_congr {I B : Ideal (R n)} {hI : IsInv I} {hB : IsInv B} (e : I=B) : cls hn h2 hv hI=cls hn h2 hv hB := by cases e; rfl
lemma cls_eq {I B : Ideal (R n)} (hI : IsInv I) (hB : IsInv B) :
    cls hn h2 hv hI=cls hn h2 hv hB ↔ homothetic v (image hv I) (image hv B) := Quotient.eq
lemma exists_rep (c : ProperIdealClass v) : ∃ (I : Ideal (R n)) (hI : IsInv I), cls hn h2 hv hI=c := by
  refine ⟨preimage hv c.out,preimage_inv hn h2 hv c.out,?_⟩
  calc _=Quotient.mk (idealSetoid v) c.out := congrArg (Quotient.mk (idealSetoid v)) (Subtype.ext (image_preimage hn h2 hv c.out))
       _=_ := Quotient.out_eq _
def mulI (A B : IntegralIdeal v) : IntegralIdeal v :=
  integralEquiv hn h2 hv ⟨preimage hv A*preimage hv B,isInv_mul hn h2 (preimage_inv hn h2 hv A) (preimage_inv hn h2 hv B)⟩
lemma val_mulI (A B : IntegralIdeal v) : (mulI hn h2 hv A B).val=A.val*B.val := by
  change image hv (preimage hv A*preimage hv B)=_
  rw [image_mul,image_preimage hn h2 hv A,image_preimage hn h2 hv B]
def mul : ProperIdealClass v → ProperIdealClass v → ProperIdealClass v :=
  Quotient.map₂ (mulI hn h2 hv) (by
    rintro A A' ⟨s,hs,hs₀,e⟩ B B' ⟨t,ht,ht₀,e'⟩
    change homothetic v (mulI hn h2 hv A B).val (mulI hn h2 hv A' B').val
    rw [val_mulI,val_mulI,←e,←e']
    refine ⟨s*t,(mul_C v) (Submodule.mul_mem_mul hs ht),mul_ne_zero hs₀ ht₀,?_⟩
    have ht' : line t≤C v := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ht)
    calc line (s*t)*(A.val*B.val)=line s*(line t*A.val)*B.val := by rw [←line_mul]; simp only [mul_assoc]
         _= _ := by rw [ideals_comm hn hv ht' A.property.2.1]; simp only [mul_assoc])
lemma cls_mul {I B : Ideal (R n)} (hI : IsInv I) (hB : IsInv B) :
    mul hn h2 hv (cls hn h2 hv hI) (cls hn h2 hv hB)=cls hn h2 hv (isInv_mul hn h2 hI hB) := by
  apply congrArg (Quotient.mk (idealSetoid v)); apply Subtype.ext
  rw [val_mulI]
  exact (image_mul hv I B).symm
def one : ProperIdealClass v := cls hn h2 hv (I:=⊤) (isInv_top hn h2)
lemma cls_principal {x : R n} (hx : x≠0) (hi : IsInv (principal x)) : cls hn h2 hv hi=one hn h2 hv := by
  symm; apply (cls_eq ..).mpr
  refine ⟨embed n v hv x,center_image hv (principal x) ⟨x,Ideal.mem_span_singleton_self _,rfl⟩,?_,?_⟩
  · exact fun h => hx (embed_inj hn hv (h.trans (map_zero _).symm))
  · rw [principal,image_principal hn h2 hv,image_order hn h2 hv]
def inv (c : ProperIdealClass v) : ProperIdealClass v := cls hn h2 hv (isInv_conjugate hn h2 (preimage_inv hn h2 hv c.out))
lemma inv_mul (c : ProperIdealClass v) : mul hn h2 hv (inv hn h2 hv c) c=one hn h2 hv := by
  let A := preimage hv c.out
  have hA : IsInv (A) := preimage_inv hn h2 hv c.out
  have e : cls hn h2 hv hA=c := by
    calc _ = Quotient.mk (idealSetoid v) c.out := congrArg _ (Subtype.ext (image_preimage hn h2 hv c.out))
         _ = _ := Quotient.out_eq _
  change mul hn h2 hv (cls hn h2 hv (isInv_conjugate hn h2 hA)) c=_
  rw [←e,cls_mul]
  have hN : (normI A:R n)≠0 := Nat.cast_ne_zero.mpr (normI_positive (by omega) A hA.1).ne'
  have he : conjugate A*A=principal (normI A:R n) := (mul_comm ..).trans (hA.2)
  have hi : IsInv (principal (normI A:R n)) := he ▸ isInv_mul hn h2 (isInv_conjugate hn h2 hA) hA
  exact (cls_congr hn h2 hv he).trans (cls_principal hn h2 hv hN hi)
def group : CommGroup (ProperIdealClass v) where
  mul := mul hn h2 hv
  one := one hn h2 hv
  inv := inv hn h2 hv
  mul_assoc := by
    intro a b c
    change mul hn h2 hv (mul hn h2 hv a b) c=mul hn h2 hv a (mul hn h2 hv b c)
    obtain ⟨A,hA,rfl⟩ := exists_rep hn h2 hv a
    obtain ⟨B,hB,rfl⟩ := exists_rep hn h2 hv b
    obtain ⟨C,hC,rfl⟩ := exists_rep hn h2 hv c
    simp only [cls_mul]; exact cls_congr _ _ _ (mul_assoc ..)
  one_mul := by
    intro a; obtain ⟨A,hA,rfl⟩ := exists_rep hn h2 hv a
    change mul hn h2 hv (one hn h2 hv) (cls hn h2 hv hA)=_
    rw [one,cls_mul]; exact cls_congr _ _ _ (Ideal.top_mul _)
  mul_one := by
    intro a; obtain ⟨A,hA,rfl⟩ := exists_rep hn h2 hv a
    change mul hn h2 hv (cls hn h2 hv hA) (one hn h2 hv)=_
    rw [one,cls_mul]; exact cls_congr _ _ _ (Ideal.mul_top _)
  mul_comm := by
    intro a b
    change mul hn h2 hv a b=mul hn h2 hv b a
    obtain ⟨A,hA,rfl⟩ := exists_rep hn h2 hv a
    obtain ⟨B,hB,rfl⟩ := exists_rep hn h2 hv b
    simp only [cls_mul]; exact cls_congr _ _ _ (mul_comm ..)
  inv_mul_cancel := inv_mul hn h2 hv
end
end TunnellProperClassGroup
end

/- TunnellAmbiguousClass -/
section
namespace TunnellAmbiguousClass
open TunnellIdealHNF TunnellIdealGenerators TunnellClassThetaCount TunnellToricClass TunnellShell TunnellEmbeddedIdeals TunnellHurwitz TunnellProperClassGroup
noncomputable section
variable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
include hn h2 in
lemma cross_mult {I B : Ideal (R n)} (hI : IsInv I) (h : homothetic v (image hv I) (image hv B)) :
    ∃ m : ℕ, 0 < m ∧ ∃ x : R n, x≠0 ∧ principal x*I=principal (m:R n)*B := by
  obtain ⟨c,_,hc,e⟩ := h
  obtain ⟨m,hm,hM⟩ := int_pos_mem (by omega) I hI.1
  have hm' : (m:Q)≠0 := by intro h; have H:=congrArg QuaternionAlgebra.re h; change (m:ℚ)=0 at H; exact hm.ne' (by exact_mod_cast H)
  have hq : c*(m:Q)∈image hv B := by
    rw [←e]; exact Submodule.mem_span_singleton_mul.mpr ⟨_,⟨(m:R n),hM,map_natCast (embed n v hv) m⟩,rfl⟩
  obtain ⟨x,_,eq⟩ := (mem_image hv).mp hq
  refine ⟨m,hm,x,fun H => (mul_ne_zero hc hm') (by simpa [H] using eq.symm),image_injective hn hv ?_⟩
  rw [image_principal_mul hn h2 hv,image_principal_mul hn h2 hv,map_natCast,eq,←e,←mul_assoc,line_mul,Nat.cast_comm]
lemma scalar_class {I : Ideal (R n)} (hI : IsInv I) {z : R n} (hz : z≠0) :
    cls hn h2 hv (isInv_mul hn h2 (isInv_principal hn h2 hz) hI)=cls hn h2 hv hI := by
  symm; apply (cls_eq ..).mpr
  refine ⟨embed n v hv z,center_image hv (principal z) ⟨z,Ideal.mem_span_singleton_self _,rfl⟩,?_,?_⟩
  · exact fun e => hz (embed_inj hn hv (e.trans (map_zero _).symm))
  · exact (image_principal_mul hn h2 hv z I).symm
theorem stable_rep {I : Ideal (R n)} (hI : IsInv I)
    (h : cls hn h2 hv hI=cls hn h2 hv (isInv_conjugate hn h2 hI)) :
    ∃ (B : Ideal (R n)) (hB : IsInv B), conjugate B=B ∧ cls hn h2 hv hB=cls hn h2 hv hI := by
  obtain ⟨m,hm,x,hx,e⟩ := cross_mult hn h2 hv hI ((cls_eq ..).mp h)
  letI := domain (show 0<n by omega)
  have hm' : (m:R n)≠0 := Nat.cast_ne_zero.mpr hm.ne'
  have hN := congrArg normI e
  rw [normI_mul hn h2 (isInv_principal hn h2 hx) hI,normI_mul hn h2 (isInv_principal hn h2 hm') (isInv_conjugate hn h2 hI),
    TunnellIntertwinerTheta.conj_norm hn h2 hI,normI_principal hn h2 hx,normI_principal hn h2 hm'] at hN
  have h' := Nat.mul_right_cancel (normI_positive (by omega) I hI.1) hN
  have hnorm : x.norm=((m:R n)).norm := by
    have h₁ := positive_norm (by omega) hx; have h₂ := positive_norm (by omega) hm'; omega
  have he : star x*x=(m:R n)*m := by
    rw [mul_comm (star x),←Zsqrtd.norm_eq_mul_conj,hnorm,Zsqrtd.norm_eq_mul_conj,star_natCast]
  by_cases hx' : x= -(m:R n)
  · rw [hx',principal,Ideal.span_singleton_neg] at e
    refine ⟨I,hI,?_,rfl⟩; exact ((Ideal.span_singleton_mul_right_inj hm').mp e).symm
  · let z : R n := x+m
    have hz : z≠0 := by simpa [z,add_eq_zero_iff_eq_neg] using hx'
    have hh : star z*x=(m:R n)*z := by rw [show star z=star x+m by simp [z],add_mul,he]; dsimp [z]; ring
    let B := principal z*I
    refine ⟨B,isInv_mul hn h2 (isInv_principal hn h2 hz) hI,?_,scalar_class hn h2 hv hI hz⟩
    apply (Ideal.span_singleton_mul_right_inj hm').mp
    change principal (m:R n)*conjugate (principal z*I)=principal (m:R n)*(principal z*I)
    calc _=principal (star z)*(principal (m:R n)*conjugate I) := by rw [conjugate_mul,principal_star]; ac_rfl
         _=principal (star z*x)*I := by rw [←e,principal_mul,mul_assoc]
         _=_ := by rw [hh,principal_mul,mul_assoc]
/-- A conjugation-stable invertible ideal is a multiple of a ramified one: for n ≡ 3 mod 8 the Hermite
form with a = 2b is never primitive. -/
theorem stable_hnf {n : ℕ} (h2 : n%8=3) (s : Data n) (hI : IsInv (ideal s)) (h : conjugate (ideal s)=ideal s) :
    s.b=0 ∧ s.a∣n := by
  have H := conj_mem _ (lift_basis s)
  rw [h] at H
  obtain ⟨k,hk⟩ := ((mem_ideal s _).mp H).2
  change (s.c:ℤ)*s.b-s.b*(-(s.c:ℤ))=s.c*s.a*k at hk
  have hc : (s.c:ℤ)≠0 := by exact_mod_cast s.pos_c.ne'
  have e : (2:ℤ)*s.b=s.a*k := mul_left_cancel₀ hc (by linear_combination hk)
  have hpos : (0:ℤ)<s.a := by exact_mod_cast s.pos_a
  have hlt : (s.b:ℤ)<s.a := by exact_mod_cast s.lt_b
  have hk0 : 0≤k := nonneg_of_mul_nonneg_right (by rw [←e]; positivity) hpos
  have hk2 : k<2 := by by_contra! hh; nlinarith [mul_le_mul_of_nonneg_left hh hpos.le]
  obtain ⟨C,hC⟩ := s.divides
  have hb : s.b=0 := by
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · simp at e; exact e
    · simp only [mul_one] at e
      exfalso
      apply (isInv_iff_prim (by omega) s hC).mp hI 2 Nat.prime_two
      refine ⟨⟨s.b,by push_cast; linarith⟩,dvd_mul_right _ _,?_⟩
      have chk : ∀ b C : ZMod 8, b^2+3=2*b*C → C.val%2=0 := by decide
      have hc' := congrArg (fun x:ℤ => (x:ZMod 8)) hC
      rw [←e] at hc'
      push_cast at hc'
      rw [show (n:ZMod 8)=3 from by exact_mod_cast (ZMod.natCast_eq_natCast_iff' n 3 8).mpr (by omega)] at hc'
      have hv := chk _ _ hc'
      have hC8 := ZMod.val_intCast (n:=8) C
      exact Int.dvd_of_emod_eq_zero (by omega)
  refine ⟨hb,Int.natCast_dvd_natCast.mp ⟨C,?_⟩⟩
  simpa [hb] using hC
end
end TunnellAmbiguousClass
end

/- TunnellGenusCharacter -/
section
namespace TunnellGenusCharacter
open TunnellIdealHNF TunnellIdealGenerators TunnellClassThetaCount TunnellToricClass TunnellShell TunnellEmbeddedIdeals
open TunnellFrameNorm TunnellProperClassGroup TunnellIdealThetaExpansion TunnellAmbiguousClass
noncomputable section
variable {n p : ℕ} [hpFact : Fact p.Prime] (hn : Squarefree n) (h2 : n%8=3)
include hn h2 in
lemma norm_valZ {I : Ideal (R n)} (hI : IsInv I) (x : I) : x.val.norm=(valence x:ℤ)*normI I := by
  have h : (x.val.norm.toNat:ℤ)=(valence x:ℤ)*normI I := by exact_mod_cast norm_valence hn h2 hI x
  rwa [Int.toNat_of_nonneg (Zsqrtd.norm_nonneg (by omega) x.val)] at h
include hn h2 hpFact in
lemma good_exists {I : Ideal (R n)} (hI : IsInv I) : ∃ x:I, (valence x:(ZMod p))≠0 := by
  by_contra! e
  have hNI := normI_positive (by omega) I hI.1
  have H := ideal_norm_gcd hn h2 hI ((p:ℤ)*normI I) (by
    intro x hx; let t : I := ⟨x,hx⟩
    obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff (valence t) p).mp (e t)
    refine ⟨k,?_⟩
    have H := norm_valZ hn h2 hI t
    change x.norm=_ at H
    rw [H,hk,Nat.cast_mul]; ring)
  have e' : p*normI I∣normI I := Int.natCast_dvd_natCast.mp (by simpa using H)
  have hp := (Fact.out : p.Prime).one_lt
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd hNI e')) (by nlinarith)
def good {I : Ideal (R n)} (hI : IsInv I) : I := (good_exists (p:=p) hn h2 hI).choose
lemma good_nonzero {I : Ideal (R n)} (hI : IsInv I) : (valence (good (p:=p) hn h2 hI):(ZMod p))≠0 := (good_exists hn h2 hI).choose_spec
def charI {I : Ideal (R n)} (hI : IsInv I) := (quadraticChar (ZMod p)) (valence (good (p:=p) hn h2 hI):(ZMod p))
lemma norm_square (hp : p∣n) (x : R n) : (x.norm:(ZMod p))=(x.re:(ZMod p))^2 := by
  have h := (ZMod.natCast_eq_zero_iff n p).mpr hp
  change ((x.re*x.re- -(n:ℤ)*x.im*x.im:ℤ):(ZMod p))=_
  push_cast; rw [h]; ring
include hn h2 in
lemma independent (hp : p∣n) {I : Ideal (R n)} (hI : IsInv I) (x y : I) (hx : (valence x:(ZMod p))≠0) (hy : (valence y:(ZMod p))≠0) :
    (quadraticChar (ZMod p)) (valence x:(ZMod p))=(quadraticChar (ZMod p)) (valence y:(ZMod p)) := by
  have hxy := Ideal.mul_mem_mul x.property (conj_mem I y.property)
  rw [hI.2] at hxy
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hxy
  have H := congrArg Zsqrtd.norm hz
  simp only [Zsqrtd.norm_mul,Zsqrtd.norm_conj] at H
  have hN : ((normI I:R n)).norm=(normI I:ℤ)^2 := by
    change (normI I:ℤ)*normI I- -(n:ℤ)*0*0=_; ring
  rw [norm_valZ hn h2 hI x,norm_valZ hn h2 hI y,hN] at H
  have hn0 : (normI I:ℤ)≠0 := by exact_mod_cast (normI_positive (by omega) I hI.1).ne'
  have eq : (valence x:ℤ)*valence y=z.norm := mul_left_cancel₀ (pow_ne_zero 2 hn0) (by linear_combination H)
  have e : (valence x:(ZMod p))*(valence y:(ZMod p))=(z.re:(ZMod p))^2 := by
    rw [←norm_square hp z]; exact_mod_cast congrArg (fun w:ℤ => (w:(ZMod p))) eq
  have hc : (quadraticChar (ZMod p)) (valence x:(ZMod p))*(quadraticChar (ZMod p)) (valence y:(ZMod p))=1 := by
    rw [←map_mul,e,quadraticChar_sq_one' (fun he => (mul_ne_zero hx hy) (by simpa [he] using e))]
  rcases quadraticChar_dichotomy hx with h|h <;> rcases quadraticChar_dichotomy hy with h'|h' <;> rw [h,h'] at hc ⊢ <;> norm_num at *
lemma charI_eq (hp : p∣n) {I : Ideal (R n)} (hI : IsInv I) (x : I) (hx : (valence x:(ZMod p))≠0) :
    charI (p:=p) hn h2 hI=(quadraticChar (ZMod p)) (valence x:(ZMod p)) := independent hn h2 hp hI _ _ (good_nonzero hn h2 hI) hx
include hn h2 in
lemma val_mul {A B : Ideal (R n)} (hA : IsInv A) (hB : IsInv B) (x : A) (y : B) :
    valence (⟨x.val*y.val,Ideal.mul_mem_mul x.property y.property⟩:A*B)=valence x*valence y := by
  let z : A*B := ⟨x.val*y.val,Ideal.mul_mem_mul x.property y.property⟩
  have hz := norm_valZ hn h2 (isInv_mul hn h2 hA hB) z
  change (x.val*y.val).norm=_ at hz
  rw [Zsqrtd.norm_mul,norm_valZ hn h2 hA x,norm_valZ hn h2 hB y,normI_mul hn h2 hA hB,Nat.cast_mul] at hz
  have hN : (normI A:ℤ)*normI B≠0 := by exact_mod_cast (mul_ne_zero (normI_positive (by omega) A hA.1).ne' (normI_positive (by omega) B hB.1).ne')
  exact_mod_cast (show (valence z:ℤ)=(valence x:ℤ)*valence y from mul_right_cancel₀ hN (by linear_combination -hz))
lemma charI_mul (hp : p∣n) {A B : Ideal (R n)} (hA : IsInv A) (hB : IsInv B) :
    charI (p:=p) hn h2 (isInv_mul hn h2 hA hB)=charI (p:=p) hn h2 hA*charI (p:=p) hn h2 hB := by
  let x := good (p:=p) hn h2 hA
  let y := good (p:=p) hn h2 hB
  let z : A*B := ⟨x.val*y.val,Ideal.mul_mem_mul x.property y.property⟩
  have H : (valence z:(ZMod p))=(valence x:(ZMod p))*(valence y:(ZMod p)) := by rw [←Nat.cast_mul]; exact congrArg (fun k:ℕ => (k:(ZMod p))) (val_mul hn h2 hA hB x y)
  rw [charI_eq hn h2 hp _ z (H ▸ mul_ne_zero (good_nonzero hn h2 hA) (good_nonzero hn h2 hB)),H,map_mul]
  rfl
lemma charI_principal (hp : p∣n) {x : R n} (hx : x≠0) :
    charI (p:=p) hn h2 (isInv_principal hn h2 hx)=1 := by
  let z : principal x := ⟨x,Ideal.mem_span_singleton_self _⟩
  have hz : valence z=1 := by
    change x.norm.toNat/normI (principal x)=1
    rw [←normI_principal hn h2 hx,Nat.div_self (normI_positive (by omega) _ (isInv_principal hn h2 hx).1)]
  rw [charI_eq hn h2 hp _ z (by rw [hz,Nat.cast_one]; exact one_ne_zero),hz,Nat.cast_one,map_one]
lemma charI_congr {v : Triple} (hv : v∈shell n) (hp : p∣n) {A B : Ideal (R n)} (hA : IsInv A) (hB : IsInv B)
    (h : cls hn h2 hv hA=cls hn h2 hv hB) : charI (p:=p) hn h2 hA=charI (p:=p) hn h2 hB := by
  obtain ⟨m,hm,x,hx,e⟩ := cross_mult hn h2 hv hA ((cls_eq ..).mp h)
  have hM : (m:R n)≠0 := Nat.cast_ne_zero.mpr hm.ne'
  have he : charI (p:=p) hn h2 (isInv_mul hn h2 (isInv_principal hn h2 hx) hA)=
      charI (p:=p) hn h2 (isInv_mul hn h2 (isInv_principal hn h2 hM) hB) := by
    have eq {P Q : Ideal (R n)} {hP : IsInv P} {hQ : IsInv Q} (H : P=Q) : charI (p:=p) hn h2 hP=charI (p:=p) hn h2 hQ := by cases H; rfl
    exact eq e
  have H := (charI_mul (p:=p) hn h2 hp (isInv_principal hn h2 hx) hA).symm.trans (he.trans (charI_mul hn h2 hp (isInv_principal hn h2 hM) hB))
  simpa only [charI_principal hn h2 hp hx,charI_principal hn h2 hp hM,one_mul] using H
end
end TunnellGenusCharacter
end

/- TunnellGenusPrimes -/
section
namespace TunnellGenusPrimes
open Finset
noncomputable section
def eps (b : Bool) : ℤ := if b then -1 else 1
lemma local_value {p : ℕ} (hp : p.Prime) (h2 : p≠2) (b : Bool) :
    ∃ a : ℕ, ¬p∣a ∧ jacobiSym (a:ℤ) p=eps b := by
  letI : Fact p.Prime := ⟨hp⟩
  cases b
  · exact ⟨1,hp.not_dvd_one,by simp [eps]⟩
  · obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' (F:=ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using h2)
    refine ⟨u.val.val,fun H => u.ne_zero ((ZMod.natCast_zmod_val u.val).symm.trans ((ZMod.natCast_eq_zero_iff _ p).mpr H)),?_⟩
    rw [←jacobiSym.legendreSym.to_jacobiSym p]
    change quadraticChar (ZMod p) (((u.val.val:ℤ):ZMod p))= -1
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hu
lemma prescribe {d : ℕ} (hd : d%2=1) (f : ↥d.primeFactors→Bool) :
    ∃ a : ℕ, a.Coprime d ∧ ∀ p : ↥d.primeFactors, jacobiSym (a:ℤ) p.val=eps (f p) := by
  classical
  have prime (p : ↥d.primeFactors) := Nat.prime_of_mem_primeFactors p.property
  have odd (p : ↥d.primeFactors) : p.val≠2 := by intro h; have k:=Nat.dvd_of_mem_primeFactors p.property; rw [h] at k; omega
  choose r hr hs using fun p : ↥d.primeFactors => local_value (prime p) (odd p) (f p)
  let s (p : ↥d.primeFactors) := p.val
  have hpair : Set.Pairwise (univ : Finset ↥d.primeFactors) (fun a b => Nat.Coprime (s a) (s b)) := by
    intro i _ j _ e; exact (Nat.coprime_primes (prime i) (prime j)).mpr (fun h => e (Subtype.ext h))
  let A := Nat.chineseRemainderOfFinset r s univ (fun p _ => (prime p).ne_zero) hpair
  have he (p : ↥d.primeFactors) : A.val ≡ r p [MOD p.val] := A.property p (mem_univ _)
  refine ⟨A.val,?_ ,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp ha hd'
    let i : ↥d.primeFactors := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd',by omega⟩⟩
    apply hr i
    exact Nat.modEq_zero_iff_dvd.mp ((he i).symm.trans (Nat.modEq_zero_iff_dvd.mpr ha))
  · intro p
    rw [←hs p]
    exact jacobiSym.mod_left' (by exact_mod_cast he p)
/-- The Jacobi symbol modulo a squarefree number is the product of the symbols at its primes. -/
lemma jacobi_prod {n : ℕ} (hs : Squarefree n) (a : ℤ) :
    jacobiSym a n=∏ p : ↥n.primeFactors, jacobiSym a p.val := by
  have gen (s : Finset ℕ) (h : ∀ p∈s, p≠0) : jacobiSym a (∏ p∈s, p)=∏ p∈s, jacobiSym a p := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      have hx0 : x≠0 := h x (mem_insert_self _ _)
      have hs0 : ∏ p∈s, p≠0 := prod_ne_zero_iff.mpr (fun p hp => h p (mem_insert_of_mem hp))
      have : NeZero x := ⟨hx0⟩
      have : NeZero (∏ p∈s, p) := ⟨hs0⟩
      rw [prod_insert hx,prod_insert hx,jacobiSym.mul_right,ih (fun p hp => h p (mem_insert_of_mem hp))]
  have e := gen n.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [Nat.prod_primeFactors_of_squarefree hs] at e
  rw [e,←Finset.prod_coe_sort]
/-- A split prime with prescribed characters at the primes of n; the characters must have product one. -/
theorem split_prime {n : ℕ} (hs : Squarefree n) (h8 : n%8=3) (f : ↥n.primeFactors→Bool)
    (hf : ∏ p : ↥n.primeFactors, eps (f p)=1) :
    ∃ q u : ℕ, q.Prime ∧ n<q ∧ u<q ∧ (q:ℤ)∣(u:ℤ)^2+n ∧
      ∀ p : ↥n.primeFactors, jacobiSym (q:ℤ) p.val=eps (f p) := by
  obtain ⟨r,hr,hsr⟩ := prescribe (show n%2=1 by omega) f
  obtain ⟨q,hqgt,hq,hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq n (q:=n) (a:=(r:ℤ)) (by omega) (by exact_mod_cast hr.isCoprime)
  letI : Fact q.Prime := ⟨hq⟩
  have hqd : q ≡ r [MOD n] := by exact_mod_cast hmod
  have ho : Odd q := hq.odd_of_ne_two (by omega)
  have hchar (p : ↥n.primeFactors) : jacobiSym (q:ℤ) p.val=eps (f p) := by
    rw [←hsr p]
    exact jacobiSym.mod_left' (by exact_mod_cast hqd.of_dvd (Nat.dvd_of_mem_primeFactors p.property))
  have hnn : ((-(n:ℤ):ℤ):ZMod q)≠0 := by
    have he : (n:ZMod q)≠0 := by
      intro he; exact (not_le_of_gt hqgt) (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ q).mp he))
    push_cast; simpa using he
  have hj : legendreSym q (-(n:ℤ))=1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym,TunnellRankin.recip (show n%4=3 by omega) ho,jacobi_prod hs]
    simp_rw [hchar]; exact hf
  obtain ⟨u,hu⟩ := (legendreSym.eq_one_iff q hnn).mp hj
  refine ⟨q,u.val,hq,hqgt,ZMod.val_lt _,?_,hchar⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  push_cast; rw [ZMod.natCast_zmod_val]; push_cast at hu; linear_combination -hu
end
end TunnellGenusPrimes
end

/- TunnellRamifiedClasses -/
section
namespace TunnellRamifiedClasses
open TunnellIdealHNF TunnellIdealGenerators TunnellClassThetaCount TunnellToricClass TunnellShell TunnellEmbeddedIdeals
open TunnellProperClassGroup TunnellAmbiguousClass
noncomputable section
def ram (n a : ℕ) : Ideal (R n) := principal (a:R n) ⊔ principal Zsqrtd.sqrtd
lemma root_ne_zero (n : ℕ) : (Zsqrtd.sqrtd:R n)≠0 := by intro h; exact one_ne_zero (congrArg Zsqrtd.im h : (1:ℤ)=0)
lemma ram_ne_bot (n a : ℕ) : ram n a≠⊥ := by
  intro h; have he : principal (Zsqrtd.sqrtd:R n) ≤ ram n a := le_sup_right
  rw [h] at he
  exact root_ne_zero n (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp he))
lemma hnf_eq {n : ℕ} (s : Data n) (hb : s.b=0) : ideal s = principal (s.c:R n)*ram n s.a := by
  rw [ram,Ideal.mul_sup,←principal_mul,←principal_mul]
  let x : R n := ⟨s.c*s.a,0⟩
  let y : R n := ⟨0,s.c⟩
  have ex : (s.c:R n)*s.a=x := by change (⟨s.c,0⟩:R n)*⟨s.a,0⟩=x; apply Zsqrtd.ext <;> simp [x,Zsqrtd.re_mul,Zsqrtd.im_mul]
  have ey : (s.c:R n)*Zsqrtd.sqrtd=y := by change (⟨s.c,0⟩:R n)*⟨0,1⟩=y; apply Zsqrtd.ext <;> simp [y,Zsqrtd.re_mul,Zsqrtd.im_mul]
  rw [ex,ey]
  apply le_antisymm
  · intro z hz
    obtain ⟨u,v,e⟩ := basis_expansion s hz
    have q : z=(u:R n)*x+(v:R n)*y := by
      rw [e,hb]; apply Zsqrtd.ext <;> simp [x,y,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
    rw [q]
    apply add_mem
    · exact (show principal x≤principal x ⊔ principal y from le_sup_left) (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x))
    · exact (show principal y≤principal x ⊔ principal y from le_sup_right) (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self y))
  · apply sup_le
    · rw [principal,Ideal.span_singleton_le_iff_mem]; exact real_basis s
    · rw [principal,Ideal.span_singleton_le_iff_mem]
      simpa only [hb,Nat.cast_zero,mul_zero] using lift_basis s
lemma complement {n a b : ℕ} (e : n=a*b) :
    principal (Zsqrtd.sqrtd:R n)*ram n a=principal (a:R n)*ram n b := by
  rw [ram,ram,Ideal.mul_sup,Ideal.mul_sup,←principal_mul,←principal_mul,←principal_mul,←principal_mul]
  have he : (Zsqrtd.sqrtd:R n)*Zsqrtd.sqrtd= -((a:R n)*(b:R n)) := by
    rw [←Nat.cast_mul,←e]; apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]
  rw [he,mul_comm (Zsqrtd.sqrtd:R n)]; simp only [principal,Ideal.span_singleton_neg,sup_comm]
def ramData {n a : ℕ} (ha : 0<a) (h : a∣n) : Data n :=
  ⟨1,a,0,by decide,ha,ha,by simpa using (show (a:ℤ)∣n by exact_mod_cast h)⟩
lemma ram_as_hnf {n a : ℕ} (ha : 0<a) (h : a∣n) : ram n a=ideal (ramData ha h) := by
  simpa [ramData,principal] using (hnf_eq (ramData ha h) rfl).symm
lemma ram_conj {n a : ℕ} (ha : 0<a) (h : a∣n) : conjugate (ram n a)=ram n a := by
  rw [ram_as_hnf ha h]; ext z; change star z∈ideal (ramData ha h) ↔ _
  simp [mem_ideal,ramData]
lemma ram_norm {n a : ℕ} (ha : 0<a) (h : a∣n) : normI (ram n a)=a := by
  rw [ram_as_hnf ha h]; simpa [normI,ramData] using quotient_card (ramData ha h)
variable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
include hn h2 in
/-- The ramified ideals are invertible: their norms are odd. -/
lemma ram_inv {a : ℕ} (ha : a∈n.divisors) : IsInv (ram n a) := by
  obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp ha
  have hpos := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h0)
  apply isInv_of_odd hn h2 (ram_ne_bot n a)
  rw [ram_norm hpos hd]
  obtain ⟨k,rfl⟩ := hd
  have : (a*k)%2=1 := by omega
  rw [Nat.odd_iff]
  by_contra h
  have h0' : a%2=0 := by omega
  rw [Nat.mul_mod,h0'] at this; simp at this
include hn h2 in
lemma ram_square {a : ℕ} (ha : a∈n.divisors) : ram n a*ram n a=principal (a:TunnellIdealHNF.R n) := by
  obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp ha
  have hpos := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h0)
  have h := (ram_inv hn h2 ha).2
  rwa [ram_conj hpos hd,ram_norm hpos hd] at h
theorem inv_cls {I : Ideal (R n)} (hI : IsInv I) : letI := group hn h2 hv
    (cls hn h2 hv hI)⁻¹=cls hn h2 hv (isInv_conjugate hn h2 hI) := by
  letI := group hn h2 hv
  have he : conjugate I*I=principal (normI I:R n) := (mul_comm ..).trans (hI.2)
  have hc : cls hn h2 hv (isInv_conjugate hn h2 hI)*cls hn h2 hv hI=1 := by
    change mul hn h2 hv _ _=one hn h2 hv
    rw [cls_mul]
    have hN : (normI I:R n)≠0 := Nat.cast_ne_zero.mpr (normI_positive (by omega) I hI.1).ne'
    exact (cls_congr hn h2 hv he).trans (cls_principal hn h2 hv hN (isInv_principal hn h2 hN))
  exact (eq_inv_of_mul_eq_one_left hc).symm
/-- Complementary ramified ideals are in the same class. -/
theorem ram_complement {a b : ℕ} (ha : a∈n.divisors) (hb : b∈n.divisors) (e : n=a*b) :
    cls hn h2 hv (ram_inv hn h2 ha)=cls hn h2 hv (ram_inv hn h2 hb) := by
  have hA : (a:R n)≠0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors ha).ne'
  exact (scalar_class hn h2 hv (ram_inv hn h2 ha) (root_ne_zero _)).symm.trans
    ((cls_congr hn h2 hv (complement e)).trans (scalar_class hn h2 hv (ram_inv hn h2 hb) hA))
theorem ram_classes_cover (c : ProperIdealClass v) : letI := group hn h2 hv
    c⁻¹=c → ∃ (a : ℕ) (ha : a∈n.divisors), c=cls hn h2 hv (ram_inv hn h2 ha) := by
  letI := group hn h2 hv
  obtain ⟨I,hI,rfl⟩ := TunnellProperClassGroup.exists_rep hn h2 hv c
  rw [inv_cls hn h2 hv hI]; intro e
  obtain ⟨B,hB,hstable,e⟩ := stable_rep hn h2 hv hI e.symm
  obtain ⟨s,rfl⟩ := normal_form (by omega) hB.1
  obtain ⟨hb,ha⟩ := stable_hnf h2 s hB hstable
  have hc : (s.c:R n)≠0 := Nat.cast_ne_zero.mpr s.pos_c.ne'
  have hmem : s.a∈n.divisors := Nat.mem_divisors.mpr ⟨ha,by omega⟩
  exact ⟨s.a,hmem,e.symm.trans ((cls_congr hn h2 hv (hnf_eq s hb)).trans (scalar_class hn h2 hv (ram_inv hn h2 hmem) hc))⟩
end
end TunnellRamifiedClasses
end

/- TunnellGenusMap -/
section
namespace TunnellGenusMap
open TunnellIdealHNF TunnellIdealGenerators TunnellClassThetaCount TunnellToricClass TunnellShell TunnellEmbeddedIdeals
open TunnellProperClassGroup TunnellAmbiguousClass TunnellGenusCharacter TunnellGenusPrimes TunnellIdealThetaExpansion
noncomputable section
variable {n p : ℕ} [hpFact : Fact p.Prime] (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
def charClass (c : ProperIdealClass v) : ℤ := charI (p:=p) hn h2 (preimage_inv hn h2 hv c.out)
lemma charClass_cls (hp : p∣n) {I : Ideal (R n)} (hI : IsInv I) : charClass (p:=p) hn h2 hv (cls hn h2 hv hI)=charI (p:=p) hn h2 hI := by
  apply charI_congr hn h2 hv hp
  let c := cls hn h2 hv hI
  calc _=Quotient.mk (idealSetoid v) c.out := congrArg _ (Subtype.ext (image_preimage hn h2 hv c.out))
       _=_ := Quotient.out_eq _
def charHom (hp : p∣n) : letI := group hn h2 hv
    ProperIdealClass v →* ℤ := by
  letI := group hn h2 hv
  refine { toFun := charClass (p:=p) hn h2 hv, map_one' := ?_, map_mul' := ?_ }
  · have e : (1:ProperIdealClass v)=cls hn h2 hv (isInv_principal hn h2 (one_ne_zero : (1:R n)≠0)) := (cls_principal hn h2 hv one_ne_zero (isInv_principal hn h2 one_ne_zero)).symm
    rw [e,charClass_cls hn h2 hv hp,charI_principal hn h2 hp one_ne_zero]
  · intro a b
    obtain ⟨A,hA,rfl⟩ := TunnellProperClassGroup.exists_rep hn h2 hv a
    obtain ⟨B,hB,rfl⟩ := TunnellProperClassGroup.exists_rep hn h2 hv b
    change charClass (p:=p) hn h2 hv (mul hn h2 hv _ _)=_
    rw [cls_mul,charClass_cls hn h2 hv hp,charClass_cls hn h2 hv hp,charClass_cls hn h2 hv hp,charI_mul hn h2 hp]
def genus : letI := group hn h2 hv
    ProperIdealClass v →* (↥n.primeFactors → ℤˣ) := by
  letI := group hn h2 hv
  letI (p : ↥n.primeFactors) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  exact MonoidHom.pi (fun p : ↥n.primeFactors =>
    (charHom (p:=p.val) hn h2 hv (Nat.dvd_of_mem_primeFactors p.property)).toHomUnits)
lemma genus_eval {I : Ideal (R n)} (hI : IsInv I) (p : ↥n.primeFactors) :
    letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    ((genus hn h2 hv (cls hn h2 hv hI) p:ℤˣ):ℤ)=charI (p:=p.val) hn h2 hI := by
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  exact charClass_cls hn h2 hv (Nat.dvd_of_mem_primeFactors p.property) hI
/-- The genus map reaches every family of signs of product one. -/
theorem genus_onto (f : ↥n.primeFactors → ℤˣ) (hf : ∏ p, f p=1) : ∃ c, genus hn h2 hv c=f := by
  let s (p : ↥n.primeFactors) : Bool := decide ((f p:ℤ) = -1)
  have hs (p : ↥n.primeFactors) : eps (s p)=(f p:ℤ) := by
    unfold eps s
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (f p).val_inv with h|h <;> rw [h] <;> decide
  have hprod : ∏ p : ↥n.primeFactors, eps (s p)=1 := by
    simp_rw [hs]
    have := congrArg (fun u : ℤˣ => (u:ℤ)) hf
    simpa only [Units.coe_prod,Units.val_one] using this
  obtain ⟨q,u,hq,hq',hu,he,hf'⟩ := split_prime hn h2 s hprod
  let S : Data n := ⟨1,q,u,one_pos,hq.pos,hu,by simpa using he⟩
  let I := ideal S
  let z : I := ⟨(q:R n),by change (⟨(q:ℤ),0⟩:R n)∈ideal S; simpa only [S,Nat.cast_one,one_mul] using real_basis S⟩
  have e : normI I=q := by rw [normI,quotient_card]; simp [S]
  have hI : IsInv I := isInv_of_odd hn h2 (ideal_ne_bot S) (e ▸ hq.odd_of_ne_two (by omega))
  have hZ : valence z=q := by
    change ((q:R n)).norm.toNat/normI I=q
    have eq : (q:R n).norm=(q:ℤ)*q := by change (q:ℤ)*q- -(↑n:ℤ)*0*0=_; ring
    rw [eq,e,←Nat.cast_mul,Int.toNat_natCast,Nat.mul_div_cancel _ hq.pos]
  refine ⟨cls hn h2 hv hI,?_⟩
  funext p; apply Units.ext
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  have hnp : p.val∣n := Nat.dvd_of_mem_primeFactors p.property
  have he : (valence z:ZMod p.val)≠0 := by
    intro hh
    have h := (ZMod.natCast_eq_zero_iff q p.val).mp (by simpa only [hZ] using hh)
    have h' := ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.val.Prime) hq).mp h)
    have e := Nat.le_of_dvd (show 0<n by omega) hnp
    omega
  rw [genus_eval,charI_eq hn h2 hnp hI z he,hZ,←hs,←hf']
  rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast]
end
end TunnellGenusMap
end

/- TunnellPrincipalGenus -/
section
namespace TunnellPrincipalGenus
open TunnellProperClassGroup TunnellGenusMap TunnellRamifiedClasses TunnellToricClass TunnellToric TunnellShell
noncomputable section
variable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
include hn in
lemma divisor_card : n.divisors.card=2^n.primeFactors.card := by
  rw [Nat.card_divisors hn.ne_zero]
  calc _=∏ _p∈n.primeFactors, 2 := by
         apply Finset.prod_congr rfl
         intro p hp; rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
       _=_ := Finset.prod_const _
include hn h2 in
lemma not_self_complement {a : ℕ} (e : n=a*a) : False := by
  have h1 := Nat.isUnit_iff.mp (hn a ⟨1,by rw [e,mul_one]⟩)
  rw [h1] at e; omega
/-- Two divisors a and n/a for every class of order at most two. -/
lemma bound_two_torsion : letI := group hn h2 hv
    2*Nat.card (powMonoidHom (α:=ProperIdealClass v) 2).ker ≤ 2^n.primeFactors.card := by
  letI := group hn h2 hv
  let P := powMonoidHom (α:=ProperIdealClass v) 2
  letI := Fintype.ofEquiv ↥(representatives n) (idealEquiv hn h2 hv).symm
  have cover (x : P.ker) : ∃ a : ↥n.divisors, x.val=cls hn h2 hv (ram_inv hn h2 a.property) := by
    have H : x.val*x.val=1 := by simpa only [P,powMonoidHom_apply,pow_two] using MonoidHom.mem_ker.mp x.property
    obtain ⟨a,ha,e⟩ := ram_classes_cover hn h2 hv x.val (eq_inv_of_mul_eq_one_left H).symm
    exact ⟨⟨a,ha⟩,e⟩
  choose f hf using cover
  have compl (a : ↥n.divisors) : n/a.val∈n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors a.property),hn.ne_zero⟩
  have hprod (a : ↥n.divisors) : n=a.val*(n/a.val) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors a.property)).symm
  let g (x : P.ker) : ↥n.divisors := ⟨n/(f x).val,compl (f x)⟩
  have hg (x : P.ker) : x.val=cls hn h2 hv (ram_inv hn h2 (g x).property) :=
    (hf x).trans (ram_complement hn h2 hv (f x).property (compl (f x)) (hprod (f x)))
  let F : P.ker ⊕ P.ker → ↥n.divisors := Sum.elim f g
  have hi : Function.Injective F := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext ((hf x).trans ((show f x=f y from h) ▸ (hf y).symm)))
    · exfalso
      have hxy : f x=g y := h
      have e : x=y := Subtype.ext ((hf x).trans (hxy ▸ (hg y).symm))
      subst e
      have := congrArg Subtype.val hxy
      change (f x).val=n/(f x).val at this
      have hp := hprod (f x); rw [←this] at hp
      exact not_self_complement hn h2 hp
    · exfalso
      have hxy : g x=f y := h
      have e : x=y := Subtype.ext ((hg x).trans (hxy ▸ (hf y).symm))
      subst e
      have := congrArg Subtype.val hxy
      change n/(f x).val=(f x).val at this
      have hp := hprod (f x); rw [this] at hp
      exact not_self_complement hn h2 hp
    · exact congrArg Sum.inr (Subtype.ext ((hg x).trans ((show g x=g y from h) ▸ (hg y).symm)))
  have hle := Nat.card_le_card_of_injective F hi
  rw [Nat.card_sum,Nat.card_eq_finsetCard,divisor_card hn] at hle
  change 2*Nat.card P.ker≤_
  omega
lemma units_sq (a : ℤˣ) : a^2=1 := by
  apply Units.ext
  rcases Int.eq_one_or_neg_one_of_mul_eq_one a.val_inv with h|h <;> simp [h]
/-- A homomorphism to a group of exponent two whose image has at least half of the elements that twice the
2-torsion allows: squares are exactly its kernel. -/
theorem finite_group_argument {G H : Type*} [CommGroup G] [Group H] [Finite G] [Finite H]
    (Γ : G →* H) (hH : ∀ x:H, x^2=1)
    (hbd : 2*Nat.card (powMonoidHom (α:=G) 2).ker ≤ Nat.card H) (himg : Nat.card H ≤ 2*Nat.card Γ.range) :
    (powMonoidHom (α:=G) 2).range=Γ.ker ∧ 2*Nat.card (powMonoidHom (α:=G) 2).ker=Nat.card H := by
  let P := powMonoidHom (α:=G) 2
  have hbd' : 2*Nat.card P.ker≤Nat.card H := hbd
  have hle : P.range≤Γ.ker := by
    rintro _ ⟨x,rfl⟩
    change Γ (x^2)=1
    rw [map_pow,hH]
  have hΓ : Nat.card Γ.ker*Nat.card Γ.range=Nat.card G := by
    rw [←Subgroup.index_ker]; exact Γ.ker.card_mul_index
  have hP : Nat.card P.ker*Nat.card P.range=Nat.card G := by rw [←Subgroup.index_ker]; exact P.ker.card_mul_index
  have h₁ : Nat.card P.ker≤Nat.card Γ.range := by omega
  have h₂ : Nat.card P.range≤Nat.card Γ.ker := Subgroup.card_le_of_le hle
  have pk : 0<Nat.card P.ker := Nat.card_pos
  have pr : 0<Nat.card P.range := Nat.card_pos
  have e₁ : Nat.card P.ker=Nat.card Γ.range := by
    by_contra hne
    have hlt : Nat.card P.ker<Nat.card Γ.range := lt_of_le_of_ne h₁ hne
    have : Nat.card P.ker*Nat.card P.range<Nat.card Γ.ker*Nat.card Γ.range := by
      calc _<Nat.card Γ.range*Nat.card P.range := Nat.mul_lt_mul_of_pos_right hlt pr
           _≤Nat.card Γ.range*Nat.card Γ.ker := Nat.mul_le_mul_left _ h₂
           _=_ := mul_comm _ _
    omega
  have e₂ : Nat.card P.range=Nat.card Γ.ker := by
    rw [e₁] at hP
    have := hP.trans hΓ.symm
    rw [mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_right (e₁ ▸ pk) this
  have he : P.range=Γ.ker := SetLike.ext' (Set.eq_of_subset_of_ncard_le hle (by
    simpa only [←Nat.card_coe_set_eq,SetLike.coe_sort_coe] using e₂.ge))
  exact ⟨he,show 2*Nat.card P.ker=Nat.card H by omega⟩
/-- The signs of product one are half of all signs. -/
lemma product_one_card {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Nat.card (ι → ℤˣ)=2*Nat.card (MonoidHom.ker (∏ i : ι, Pi.evalMonoidHom (fun _ : ι => ℤˣ) i)) := by
  let Pr := ∏ i : ι, Pi.evalMonoidHom (fun _ : ι => ℤˣ) i
  have hs : Function.Surjective Pr := by
    intro u
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    refine ⟨Pi.mulSingle i u,?_⟩
    change (∏ j : ι, Pi.evalMonoidHom (fun _ : ι => ℤˣ) j) (Pi.mulSingle i u)=u
    rw [MonoidHom.finset_prod_apply]
    simp [Pi.mulSingle_apply]
  have e := Pr.ker.card_mul_index
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hs,Nat.card_congr (Subgroup.topEquiv.toEquiv),
    Nat.card_eq_fintype_card (α:=ℤˣ),Fintype.card_units_int] at e
  change _=2*Nat.card Pr.ker
  omega
include hn h2 in
theorem principal_genus : letI := group hn h2 hv
    (powMonoidHom (α:=ProperIdealClass v) 2).range=(genus hn h2 hv).ker ∧
    2*Nat.card (powMonoidHom (α:=ProperIdealClass v) 2).ker=2^n.primeFactors.card := by
  classical
  letI := group hn h2 hv
  letI := Fintype.ofEquiv ↥(representatives n) (idealEquiv hn h2 hv).symm
  have hH : Nat.card (↥n.primeFactors → ℤˣ)=2^n.primeFactors.card := by
    rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=ℤˣ),Fintype.card_units_int,Nat.card_eq_finsetCard]
  have hne : Nonempty ↥n.primeFactors := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    exact ⟨⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩⟩
  rw [←hH]
  refine finite_group_argument (genus hn h2 hv) (fun f => funext fun p => units_sq (f p))
    ((bound_two_torsion hn h2 hv).trans_eq hH.symm) ?_
  rw [product_one_card]
  apply Nat.mul_le_mul_left
  apply Subgroup.card_le_of_le
  intro f hf
  have hf' : ∏ p, f p=1 := by
    have := MonoidHom.mem_ker.mp hf
    rwa [MonoidHom.finset_prod_apply] at this
  obtain ⟨c,hc⟩ := genus_onto hn h2 hv f hf'
  exact ⟨c,hc⟩
end
end TunnellPrincipalGenus
end

/- TunnellPairComponents -/
section
namespace TunnellPairComponents
open TunnellShell TunnellHurwitz TunnellIdealHNF TunnellEmbeddedIdeals TunnellToricClass TunnellToricLocal
open TunnellClassThetaCount TunnellFrameNorm TunnellIntertwinerTheta TunnellIdealGenerators
noncomputable section
lemma pure_neg (v : Triple) : (TunnellHurwitz.pure) (-v)= -(TunnellHurwitz.pure) v := by
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg] <;> simp [TunnellHurwitz.pure]
lemma J_neg (s t : Triple) : J (-s) (-t)=J s t := by
  ext q; simp only [mem_J,pure_neg,neg_mul,mul_neg,neg_inj]
lemma J_opposite (s t : Triple) : J (-s) t=J s (-t) := by rw [←J_neg (-s) t,neg_neg]
lemma embed_star {n : ℕ} {v : Triple} (hv : v∈shell n) (x : R n) :
    embed n v hv (star x)=star (embed n v hv x) := by
  apply QuaternionAlgebra.ext
  all_goals first | rw [Quaternion.re_star] | rw [Quaternion.imI_star] | rw [Quaternion.imJ_star] | rw [Quaternion.imK_star]
  all_goals change _=_
  · rfl
  all_goals change ((-x.im:ℤ):ℚ)*_= -((x.im:ℚ)*_); push_cast; ring
lemma image_conj_star {n : ℕ} {v : Triple} (hv : v∈shell n) (A : Ideal (R n)) (q : Q) :
    q∈image hv (conjugate A) ↔ star q∈image hv A := by
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨star x,hx,embed_star hv x⟩
  · rintro ⟨x,hx,e⟩; change embed n v hv x=star q at e
    exact ⟨star x,conj_mem A hx,by change embed n v hv (star x)=q; rw [embed_star,e,star_star]⟩
lemma conj_frame {n : ℕ} {v w : Triple} (hv : v∈shell n) {A : Ideal (R n)} {a : Q}
    (e : image hv A=line a*J v w) : image hv (conjugate A)=J w v*line (star a) := by
  ext q; rw [image_conj_star,e]
  constructor
  · intro h; obtain ⟨z,hz,he⟩ := Submodule.mem_span_singleton_mul.mp h
    exact Submodule.mem_mul_span_singleton.mpr ⟨star z,star_intertwines hz,by rw [←star_mul,he,star_star]⟩
  · intro h; obtain ⟨z,hz,rfl⟩ := Submodule.mem_mul_span_singleton.mp h
    exact Submodule.mem_span_singleton_mul.mpr ⟨star z,star_intertwines hz,by rw [star_mul,star_star]⟩
lemma embed_expand {n : ℕ} {v : Triple} (hv : v∈shell n) (x : R n) :
    embed n v hv x=(x.re:Q)+(x.im:Q)*(TunnellHurwitz.pure) v := by
  apply QuaternionAlgebra.ext
  all_goals simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,Quaternion.re_intCast,Quaternion.imI_intCast,Quaternion.imJ_intCast,Quaternion.imK_intCast]
  all_goals change _=_; dsimp [TunnellHurwitz.pure]; simp <;> rfl
lemma anti_scalar {n : ℕ} {v : Triple} (hv : v∈shell n) {u : Q}
    (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (B : Ideal (R n)) : line u*image hv B=image hv (conjugate B)*line u := by
  have he (x : R n) : u*(embed n v hv x)=embed n v hv (star x)*u := by
    rw [embed_expand hv,embed_expand hv,Zsqrtd.re_star,Zsqrtd.im_star,Int.cast_neg,mul_add,add_mul,←mul_assoc,
      ←Int.cast_comm x.re u,←Int.cast_comm x.im u,neg_mul,neg_mul]
    rw [mul_assoc (x.im:Q),mul_assoc (x.im:Q),hu,mul_neg,neg_neg]
  ext q
  constructor
  · intro h; obtain ⟨y,hy,rfl⟩ := Submodule.mem_span_singleton_mul.mp h; obtain ⟨x,hx,rfl⟩ := (mem_image _).mp hy
    exact Submodule.mem_mul_span_singleton.mpr ⟨_,⟨star x,conj_mem _ hx,rfl⟩,(he x).symm⟩
  · intro h; obtain ⟨y,hy,rfl⟩ := Submodule.mem_mul_span_singleton.mp h; obtain ⟨x,hx,rfl⟩ := (mem_image _).mp hy
    exact Submodule.mem_span_singleton_mul.mpr ⟨_,⟨star x,hx,rfl⟩,by change u*embed n v hv (star x)=embed n v hv x*u; rw [he,star_star]⟩
end
end TunnellPairComponents
end

/- TunnellAntiGenus -/
section
namespace TunnellAntiGenus
open TunnellShell TunnellToricLocal TunnellHurwitz TunnellToricClass TunnellQuaternion Matrix
noncomputable section
lemma anti_det {K : Type*} [Field K] (h2 : (2:K)≠0) (V X : M2 K)
    (hn : V≠0) (ht : V.trace=0) (hd : V.det=0) (e : V*X= -(X*V)) : ∃ r : K, X.det= -r^2 := by
  obtain ⟨x,y,hB⟩ := cyclic_exists V h2 hn ht
  let B := cyclicBasis x y V
  let D : M2 K := !![0,0;1,0]
  let Y := B⁻¹*X*B
  have hD : V*B=B*D := by simpa [D,hd] using cyclic_action V ht x y
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hIB : D*B⁻¹=B⁻¹*V := by
    calc _=B⁻¹*(B*D)*B⁻¹ := by simp [←mul_assoc,Matrix.nonsing_inv_mul B hu]
         _=_ := by rw [←hD]; simp [mul_assoc,Matrix.mul_nonsing_inv B hu]
  have hy : D*Y= -(Y*D) := by
    dsimp only [Y]
    rw [←mul_assoc,←mul_assoc,hIB,mul_assoc B⁻¹,e,mul_neg,neg_mul]
    simp only [mul_assoc]; rw [hD]
  have e₀ := congrArg (fun t:M2 K => t 0 0) hy
  have e₁ := congrArg (fun t:M2 K => t 1 0) hy
  simp only [D,mul_apply,Fin.sum_univ_two,of_apply,cons_val_zero,cons_val_one,cons_val_fin_one,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,Matrix.neg_apply,zero_eq_neg] at e₀ e₁
  have hdet : Y.det=X.det := by dsimp only [Y]; rw [det_mul,det_mul,det_nonsing_inv,Ring.inverse_eq_inv]; field_simp [hu.ne_zero]
  refine ⟨Y 0 0,?_⟩
  have hy0 : Y 0 1=0 := by simpa using e₀
  rw [←hdet,det_fin_two,hy0]; linear_combination (Y 0 0)*e₁
lemma rat_injective : Function.Injective rat := by
  intro x y e; apply QuaternionAlgebra.ext
  · exact_mod_cast (show ((x.re:ℤ):ℚ)=y.re from congrArg QuaternionAlgebra.re e)
  · exact_mod_cast (show ((x.imI:ℤ):ℚ)=y.imI from congrArg QuaternionAlgebra.imI e)
  · exact_mod_cast (show ((x.imJ:ℤ):ℚ)=y.imJ from congrArg QuaternionAlgebra.imJ e)
  · exact_mod_cast (show ((x.imK:ℤ):ℚ)=y.imK from congrArg QuaternionAlgebra.imK e)
lemma rat_neg (x : Quaternion ℤ) : rat (-x)= -(rat x) := by
  apply QuaternionAlgebra.ext
  all_goals simp only [Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg] <;> dsimp [rat] <;> simp
/-- The norm of an integral quaternion anticommuting with a sphere vector is minus a square at the primes of n. -/
lemma anti_char {p n : ℕ} [Fact p.Prime] (hp2 : p≠2) (hn : Squarefree n) (hp : p∣n)
    {v : Triple} (hv : v∈shell n) {x : Quaternion ℤ} (e : TunnellHurwitz.pure v*rat x= -(rat x*TunnellHurwitz.pure v))
    (hq : ((Quaternion.normSq x:ℤ):ZMod p)≠0) :
    quadraticChar (ZMod p) ((Quaternion.normSq x:ℤ):ZMod p)=quadraticChar (ZMod p) (-1) := by
  let M := localModel hp2
  let V := residue M (TunnellQuaternion.pure v)
  let X := residue M x
  have hV : V.trace=0 := by rw [residue_trace]; simp [TunnellQuaternion.pure]
  have hD : V.det=0 := by rw [residue_det,norm_pure,(mem_shell.mp hv).1,Int.cast_natCast,ZMod.natCast_eq_zero_iff]; exact hp
  have h2 : (2:ZMod p)≠0 := by
    intro h; have ht := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out:p.Prime) Nat.prime_two).mp ht)
  have hqZ : TunnellQuaternion.pure v*x= -(x*TunnellQuaternion.pure v) := by
    apply rat_injective; rw [rat_mul,rat_neg,rat_mul]
    exact e
  have hX : V*X= -(X*V) := by simpa only [map_mul,map_neg,V,X] using congrArg (residue M) hqZ
  obtain ⟨r,hr⟩ := anti_det h2 V X (residue_nonzero M hn hv) hV hD hX
  rw [show X.det=((Quaternion.normSq x:ℤ):ZMod p) from residue_det _ _] at hr
  have hr0 : r≠0 := fun h => hq (by simpa [h] using hr)
  rw [hr,←neg_one_mul,map_mul,quadraticChar_sq_one' hr0,mul_one]
end
end TunnellAntiGenus
end
/- TunnellReferenceGenus -/
section
namespace TunnellReferenceGenus
open TunnellShell TunnellHurwitz TunnellIdealHNF TunnellEmbeddedIdeals TunnellToricClass TunnellToricLocal
open TunnellClassThetaCount TunnellFrameNorm TunnellIntertwinerTheta TunnellIdealGenerators TunnellPairComponents
open TunnellProperClassGroup TunnellGenusMap TunnellGenusCharacter TunnellIdealThetaExpansion TunnellToric
noncomputable section
/-- Minus the quarter turn about the first axis: it preserves the orientation. -/
def tau (v : Triple) : Triple := (-v.1,-v.2.2,v.2.1)
lemma tau_shell {n : ℕ} {v : Triple} (hv : v∈shell n) : tau v∈shell n := by
  rw [mem_shell] at hv ⊢
  obtain ⟨h1,h2⟩ := hv
  change v.1^2+v.2.1^2+v.2.2^2=(n:ℤ) at h1
  refine ⟨?_,?_⟩
  · change (-v.1)^2+(-v.2.2)^2+v.2.1^2=(n:ℤ); rw [neg_sq,neg_sq]; linarith
  · change ((-v.1)*(-v.2.2)*v.2.1)%4=1; rw [show (-v.1)*(-v.2.2)*v.2.1=v.1*v.2.1*v.2.2 by ring]; exact h2
/-- The quaternion 1 + i; it normalises the Lipschitz order and generates the two-sided ideal (1+i). -/
def gq : Q := ⟨1,1,0,0⟩
def gz : Quaternion ℤ := ⟨1,1,0,0⟩
lemma rat_gz : rat gz=gq := rfl
lemma gz_norm : Quaternion.normSq gz=2 := by rw [Quaternion.normSq_def']; norm_num [gz]
lemma gq_ne : gq≠0 := by
  intro h; have := congrArg QuaternionAlgebra.re h
  change (1:ℚ)=0 at this; norm_num at this
/-- Conjugation by 1 + i takes the quarter-turned vector to the opposite vector. -/
lemma gq_tau (v : Triple) : TunnellHurwitz.pure (-v)*gq=gq*TunnellHurwitz.pure (tau v) := by
  obtain ⟨a,b,c⟩ := v
  apply QuaternionAlgebra.ext
  · rw [Quaternion.re_mul,Quaternion.re_mul]; simp [TunnellHurwitz.pure,gq,tau] <;> ring
  · rw [Quaternion.imI_mul,Quaternion.imI_mul]; simp [TunnellHurwitz.pure,gq,tau] <;> ring
  · rw [Quaternion.imJ_mul,Quaternion.imJ_mul]; simp [TunnellHurwitz.pure,gq,tau] <;> ring
  · rw [Quaternion.imK_mul,Quaternion.imK_mul]; simp [TunnellHurwitz.pure,gq,tau] <;> ring
lemma gq_anti (v : Triple) : TunnellHurwitz.pure v*gq= -(gq*TunnellHurwitz.pure (tau v)) := by
  rw [←gq_tau,pure_neg,neg_mul,neg_neg]
/-- The part of the anti-intertwiners lying in (1+i)·L is (1+i) times the intertwiners to the quarter turn. -/
lemma anti_mem {v w : Triple} {q : Q} (hq : q∈J v (tau w)) : gq*q∈J v (-w) := by
  refine ⟨order.mul_mem (integer_coords 1 1 0 0) hq.1,?_⟩
  rw [←mul_assoc,gq_tau,mul_assoc,hq.2,mul_assoc]
/-- The reference class: the class of the quarter turn; its genus characters are (−2/p). -/
theorem reference {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) :
    ∃ (C : Ideal (R n)) (hC : IsInv C) (a : Q), a≠0 ∧ a∈J (tau v) v ∧
      image hv C=line a*J v (tau v) ∧
      ∀ p : ↥n.primeFactors, letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      ((genus hn h2 hv (cls hn h2 hv hC) p:ℤˣ):ℤ)=quadraticChar (ZMod p.val) (-2) := by
  have hw := tau_shell hv
  obtain ⟨a,ha,h0,e⟩ := intertwine (tau v) v hw hv
  have hA : a∈J (tau v) v := ⟨ha,e⟩
  let A : IntegralIdeal v := ⟨line a*J v (tau v),from_embedding hn h2 hv hw hA h0⟩
  let C := preimage hv A
  have hC : IsInv C := preimage_inv hn h2 hv _
  have H : image hv C=line a*J v (tau v) := image_preimage hn h2 hv A
  refine ⟨C,hC,a,h0,hA,H,?_⟩
  intro p
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  have hpd := Nat.dvd_of_mem_primeFactors p.property
  have hp2 : p.val≠2 := by intro e; rw [e] at hpd; omega
  have h2ne : (2:ZMod p.val)≠0 := by
    intro h; have ht := (ZMod.natCast_eq_zero_iff 2 p.val).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out:p.val.Prime) Nat.prime_two).mp ht)
  let x := good (p:=p.val) hn h2 hC
  have hx : (valence x:ZMod p.val)≠0 := good_nonzero hn h2 hC
  have xmem : embed n v hv x.val∈line a*J v (tau v) := H ▸ ⟨x.val,x.property,rfl⟩
  obtain ⟨q,hq,he⟩ := Submodule.mem_span_singleton_mul.mp xmem
  obtain ⟨y,rfl⟩ := mem_rat (show q∈J v (tau v) from hq).1
  have hint := (show rat y∈J v (tau v) from hq).2
  have ee := congrArg Quaternion.normSq he
  rw [map_mul,rat_norm,frame_norm hn h2 hv hw hC hA H,norm_embed hv,norm_valZ hn h2 hC x] at ee
  have eZ : (normI C:ℤ)*Quaternion.normSq y=valence x*(normI C:ℤ) := by exact_mod_cast ee
  have eq : (Quaternion.normSq y:ℤ)=valence x := by
    rw [mul_comm (valence x:ℤ)] at eZ
    exact mul_left_cancel₀ (show (normI C:ℤ)≠0 by exact_mod_cast (normI_positive (by omega) C hC.1).ne') eZ
  have hanti : TunnellHurwitz.pure v*rat (gz*y)= -(rat (gz*y)*TunnellHurwitz.pure v) := by
    rw [rat_mul,rat_gz,←mul_assoc,gq_anti,neg_mul,mul_assoc,hint,mul_assoc]
  have hnorm : Quaternion.normSq (gz*y)=2*Quaternion.normSq y := by rw [map_mul,gz_norm]
  have hq0 : ((Quaternion.normSq (gz*y):ℤ):ZMod p.val)≠0 := by
    rw [hnorm,eq]; push_cast; exact mul_ne_zero h2ne hx
  have key := TunnellAntiGenus.anti_char hp2 hn hpd hv hanti hq0
  rw [hnorm,eq] at key; push_cast at key; rw [map_mul] at key
  have h22 : quadraticChar (ZMod p.val) 2*quadraticChar (ZMod p.val) 2=1 := by
    rw [←map_mul,←pow_two]; exact quadraticChar_sq_one' h2ne
  rw [genus_eval,charI_eq hn h2 hpd hC x hx,show (-2:ZMod p.val)=(-1)*2 by ring,map_mul,←key]
  linear_combination (-(quadraticChar (ZMod p.val) (valence x:ZMod p.val)))*h22
end
end TunnellReferenceGenus
end

/- TunnellRamifiedPlane -/
section
namespace TunnellRamifiedPlane
open Finset ZMod
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def form (a t : (ZMod p)) (v : (ZMod p)×(ZMod p)) := a*(v.1^2-t*v.2^2)
end
end TunnellRamifiedPlane
end

/- TunnellOddDiscriminant -/
section
namespace TunnellOddDiscriminant
open TunnellIdealHNF TunnellIdealGenerators TunnellGenusCharacter TunnellIdealThetaExpansion
noncomputable section
variable {n p : ℕ} [Fact p.Prime]
def quad {K : Type*} [CommRing K] (A B C : K) (x : K×K) := A*x.1^2+2*B*x.1*x.2+C*x.2^2
def pairing {K : Type*} [CommRing K] (A B C : K) (x : K×K) := (A*x.1+B*x.2,B*x.1+C*x.2)
lemma radical {A B C : (ZMod p)} (ha : A≠0) (h : A*C-B^2=0) (x : (ZMod p)×(ZMod p)) :
    pairing A B C x=0 ↔ ∃ r:(ZMod p), x=(-B*r,A*r) := by
  constructor
  · intro e; have e₁ := congrArg Prod.fst e
    change A*x.1+B*x.2=0 at e₁
    refine ⟨x.2/A,Prod.ext ?_ ?_⟩
    · dsimp only; field_simp; linear_combination e₁
    · dsimp only; field_simp
  · rintro ⟨r,rfl⟩; apply Prod.ext <;> dsimp [pairing]
    · ring
    · linear_combination r*h
lemma quotient_nonzero (hn : Squarefree n) (hp : p∣n) : ((n/p:ℕ):(ZMod p))≠0 := by
  intro e; have he := (ZMod.natCast_eq_zero_iff _ _).mp e
  have hh : p*p∣n := by
    have hmul := Nat.mul_dvd_mul_left p he
    rwa [Nat.mul_div_cancel' hp] at hmul
  exact (Fact.out:p.Prime).ne_one (Nat.isUnit_iff.mp (hn p hh))
theorem plane_parameter (hn : Squarefree n) (hp : p∣n) (hp2 : p≠2) {A D : (ZMod p)} (ha : A≠0) (hd : D≠0) :
    let a := ((n/p:ℕ):(ZMod p))*A
    let t := -(8:(ZMod p))*D/A
    a≠0 ∧ t≠0 ∧ (quadraticChar (ZMod p)) t=(quadraticChar (ZMod p)) (-2)*(quadraticChar (ZMod p)) D*(quadraticChar (ZMod p)) A ∧
    ∀ v:(ZMod p)×(ZMod p), TunnellRamifiedPlane.form a t v=((n/p:ℕ):(ZMod p))*(A*v.1^2+8*D*v.2^2) := by
  have h₂ : (2:(ZMod p))≠0 := by
    intro e; exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out:p.Prime) Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp e))
  have h₄ : (8:(ZMod p))≠0 := by simpa only [show (8:(ZMod p))=2^3 by norm_num] using pow_ne_zero 3 h₂
  refine ⟨mul_ne_zero (quotient_nonzero hn hp) ha,div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₄) hd) ha,?_,?_⟩
  · change (quadraticChar (ZMod p)) (-8*D/A)=_
    rw [div_eq_mul_inv,show -(8:(ZMod p))=(-2)*2^2 by ring,map_mul,map_mul,map_mul,quadraticChar_sq_one' h₂,mul_one]
    have hinv : (quadraticChar (ZMod p)) A⁻¹=(quadraticChar (ZMod p)) A := by
      have h := quadraticChar_sq_one ha
      have e : (quadraticChar (ZMod p)) A*(quadraticChar (ZMod p)) A⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ ha,map_one]
      have hc : (quadraticChar (ZMod p)) A ≠ 0 := fun h₀ => ha (quadraticChar_eq_zero_iff.mp h₀)
      apply mul_left_cancel₀ hc
      rw [e,←pow_two,h]
    rw [hinv]
  · intro v; dsimp only [TunnellRamifiedPlane.form]; field_simp; ring
end
end TunnellOddDiscriminant
end

/- TunnellRamifiedLines -/
section
namespace TunnellRamifiedLines
open Finset
noncomputable section
variable {F : Type*} [Field F]
lemma unique_slope (h2 : (2:F)≠0) {t : F} {x : F×F} (hx : x≠0) (hQ : x.1^2=t*x.2^2) :
    let r := x.1/x.2
    r^2=t ∧ ∀ y : F×F, y.1^2=t*y.2^2 → (x.1+y.1)^2=t*(x.2+y.2)^2 → y.1=r*y.2 := by
  have h : x.2≠0 := by
    intro hz; rw [hz,zero_pow (by decide),mul_zero] at hQ
    exact hx (Prod.ext (sq_eq_zero_iff.mp hQ) hz)
  constructor
  · rw [div_pow,hQ,mul_div_cancel_right₀ _ (pow_ne_zero _ h)]
  · intro y hy hxy
    have e : (2:F)*(x.1*y.1-t*x.2*y.2)=0 := by linear_combination hxy - hQ - hy
    have ez := (mul_eq_zero.mp e).resolve_left h2
    field_simp
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination x.2^2*hy + y.2^2*hQ - (2*x.2*y.2)*ez
variable {d : ℕ}
abbrev P (d : ℕ) := ↥d.primeFactors
abbrev Packet (d : ℕ) := (p : P d) → ZMod p.val × ZMod p.val
private instance prime (p : P d) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
lemma selector (r : (p : P d) → ZMod p.val) : ∃ a : ℕ, ∀ p : P d, (a:ZMod p.val)=r p := by
  classical
  have hpair : Set.Pairwise (univ : Finset (P d)) (fun a b : P d => Nat.Coprime a.val b.val) := by
    intro i _ j _ e; exact (Nat.coprime_primes (prime i).out (prime j).out).mpr (fun h => e (Subtype.ext h))
  let A := Nat.chineseRemainderOfFinset (fun p : P d => (r p).val) Subtype.val univ (fun p _ => (prime p).out.ne_zero) hpair
  refine ⟨A.val,fun p => ?_⟩
  have e := A.property p (mem_univ p)
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr e |>.trans (ZMod.natCast_zmod_val _)
lemma independent (S : AddSubgroup (Packet d)) (x : Packet d)
    (hx : ∀ p : P d, ∃ y∈S, y p=x p) : x∈S := by
  classical
  choose y hy e using hx
  have he (p : P d) : ∃ a : ℕ, ∀ q : P d, (a:ZMod q.val)=if q=p then 1 else 0 :=
    selector (fun q => if q=p then 1 else 0)
  choose a ha using he
  have h : (∑ p, a p • y p)=x := by
    funext q; rw [Finset.sum_apply]; simp only [Pi.smul_apply]
    rw [Finset.sum_eq_single q]
    · apply Prod.ext <;> simp [nsmul_eq_mul,ha,e]
    · intro b _ hb; apply Prod.ext <;> simp [nsmul_eq_mul,ha,Ne.symm hb]
    · simp
  exact h ▸ S.sum_mem (fun p _ => S.nsmul_mem (hy p) _)
def linePacket (r : (p : P d) → ZMod p.val) : AddSubgroup (Packet d) where
  carrier := {x | ∀ p, (x p).1=r p*(x p).2}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy p; change (x p).1+(y p).1=r p*((x p).2+(y p).2); rw [hx p,hy p,mul_add]
  neg_mem' := by intro x hx p; change -(x p).1=r p*(-(x p).2); rw [hx p,mul_neg]
theorem classification (hd : Odd d) (S : AddSubgroup (Packet d)) (t : (p : P d) → ZMod p.val)
    (hQ : ∀ x∈S, ∀ p : P d, (x p).1^2=t p*(x p).2^2)
    (hS : ∀ p : P d, ∃ x∈S, x p≠0) :
    ∃ r : (p : P d) → ZMod p.val, (∀ p, r p^2=t p) ∧ S=linePacket r := by
  classical
  choose u hu h0 using hS
  let r (p : P d) := (u p p).1/(u p p).2
  have h2 (p : P d) : (2:ZMod p.val)≠0 := by
    intro hh; have e := (Nat.prime_dvd_prime_iff_eq (prime p).out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p.val).mp hh)
    have hv := Nat.dvd_of_mem_primeFactors p.property; rw [e] at hv; exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hv)
  have hsl (p : P d) := unique_slope (h2 p) (h0 p) (hQ _ (hu p) p)
  have he (x : Packet d) (hx : x∈S) (p : P d) : (x p).1=r p*(x p).2 :=
    (hsl p).2 _ (hQ x hx p) (hQ (u p+x) (S.add_mem (hu p) hx) p)
  refine ⟨r,fun p => (hsl p).1,le_antisymm (fun x hx p => he x hx p) ?_⟩
  intro x hx; apply independent S x; intro p
  have h₂ : (u p p).2≠0 := by intro ez; apply h0 p; exact Prod.ext (by rw [he _ (hu p) p,ez,mul_zero]; rfl) ez
  let m := ((x p).2/(u p p).2).val
  refine ⟨m • u p,S.nsmul_mem (hu p) m,?_⟩
  have em : (m:ZMod p.val)=(x p).2/(u p p).2 := ZMod.natCast_zmod_val _
  apply Prod.ext
  · change m • (u p p).1=(x p).1; rw [nsmul_eq_mul,em,he _ (hu p) p,hx p]; field_simp
  · change m • (u p p).2=(x p).2; rw [nsmul_eq_mul,em,div_mul_cancel₀ _ h₂]
end
end TunnellRamifiedLines
end

/- TunnellAllRamifiedLines -/
section
namespace TunnellAllRamifiedLines
open TunnellRamifiedLines
noncomputable section
variable {d : ℕ}
private instance prime (p : P d) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
def signed (r : (p : P d) → ZMod p.val) (e : P d → Bool) (p : P d) := if e p then -(r p) else r p
theorem exhaustive (hs : Squarefree d) (hd : Odd d) (t : (p : P d) → ZMod p.val) (ht : ∀ p, t p≠0)
    (S : ↥d.divisors → AddSubgroup (Packet d)) (hi : Function.Injective S)
    (hQ : ∀ a x, x∈S a → ∀ p : P d, (x p).1^2=t p*(x p).2^2)
    (hS : ∀ a (p : P d), ∃ x∈S a, x p≠0) :
    ∃ r : (p : P d) → ZMod p.val, (∀ p, r p^2=t p) ∧
      ∃ E : ↥d.divisors ≃ (P d → Bool), ∀ a, S a=linePacket (signed r (E a)) := by
  classical
  choose f hf he using fun a => classification hd (S a) t (hQ a) (hS a)
  let one : ↥d.divisors := ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hs.ne_zero⟩⟩
  let r := f one
  let g (a : ↥d.divisors) (p : P d) := decide (f a p≠r p)
  have hg (a : ↥d.divisors) : f a=signed r (g a) := by
    funext p
    have h : (f a p)^2=(r p)^2 := (hf a p).trans (hf one p).symm
    have e := sq_eq_sq_iff_eq_or_eq_neg.mp h
    rcases e with e|e
    · simp [signed,g,e]
    · by_cases h' : f a p=r p
      · simp [signed,g,h']
      · simp [signed,g,h',e]
  have H (a : ↥d.divisors) : S a=linePacket (signed r (g a)) := (he a).trans (congrArg linePacket (hg a))
  have hI : Function.Injective g := by intro a b e; apply hi; rw [H a,H b,e]
  have hc : Fintype.card ↥d.divisors=Fintype.card (P d→Bool) := by
    rw [Fintype.card_coe,TunnellPrincipalGenus.divisor_card hs,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  have hB := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hI,hc⟩
  exact ⟨r,hf one,Equiv.ofBijective g hB,H⟩
end
end TunnellAllRamifiedLines
end

/- TunnellRamifiedSwitch -/
section
namespace TunnellRamifiedSwitch
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellEmbeddedIdeals TunnellRamifiedClasses
open TunnellIdealHNF TunnellQuaternion
noncomputable section
lemma middle_matrix {F : Type*} [Field F] {V : M2 F} (hV : V≠0) :
    ∃ X : M2 F, V*X*V≠0 := by
  classical
  obtain ⟨i,j,hh⟩ : ∃ i j, V i j≠0 := by by_contra! h; exact hV (Matrix.ext h)
  refine ⟨Matrix.single j i 1,?_⟩
  intro he
  have e := congrArg (fun M : M2 F => M i j) he
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.single] at e <;> aesop
lemma middle_nonzero {n p : ℕ} [Fact p.Prime] (hp : p≠2) (hn : Squarefree n) {v : Triple} (hv : v∈shell n) :
    ∃ x : Quaternion ℤ, red p (TunnellQuaternion.pure v*x*TunnellQuaternion.pure v)≠0 := by
  let M := localModel hp
  obtain ⟨X,h⟩ := middle_matrix (residue_nonzero M hn hv)
  refine ⟨lift p (M.f.symm X),?_⟩
  intro e; apply h
  rw [←residue_surj M X,←map_mul,←map_mul,residue_zero]; exact e
def glue {n : ℕ} {v : Triple} (hv : v∈shell n) (a : ℕ) : Lattice :=
  line (a:Q)⁻¹*(image hv (ram n a)*O*image hv (ram n a))
lemma nat_nonzero {a : ℕ} (h : a≠0) : (a:Q)≠0 := by
  intro e; have hh := congrArg QuaternionAlgebra.re e; exact h (by exact_mod_cast (hh : (a:ℚ)=0))
lemma clear_denom {n : ℕ} {v : Triple} (hv : v∈shell n) {a : ℕ} (ha : a≠0) {x : Q} (hx : x∈glue hv a) :
    (a:Q)*x∈O := by
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_span_singleton_mul.mp hx
  rw [←mul_assoc,mul_inv_cancel₀ (nat_nonzero ha),one_mul]
  have hi : image hv (ram n a) ≤ O := by rintro _ ⟨z,_,rfl⟩; exact embed_integral n v hv z
  have hle : image hv (ram n a)*O*image hv (ram n a) ≤ O*O*O := mul_le_mul' (mul_le_mul_left hi O) hi
  rw [mul_O,mul_O] at hle
  exact hle hy
lemma contains_middle {n : ℕ} {v : Triple} (hv : v∈shell n) (a : ℕ) (x : Quaternion ℤ) :
    (a:Q)⁻¹*rat (TunnellQuaternion.pure v*x*TunnellQuaternion.pure v)∈glue hv a := by
  have h : TunnellHurwitz.pure v∈image hv (ram n a) :=
    ⟨Zsqrtd.sqrtd, (show principal (Zsqrtd.sqrtd:R n) ≤ ram n a from le_sup_right)
      (Ideal.mem_span_singleton_self _),embed_root n v hv⟩
  have hx : rat x∈O := integer_coords _ _ _ _
  apply Submodule.mem_span_singleton_mul.mpr
  refine ⟨_,Submodule.mul_mem_mul (Submodule.mul_mem_mul h hx) h,?_⟩
  simp only [rat_mul]; rfl
lemma double_rat {x : Q} (hx : x∈O) : ∃ y : Quaternion ℤ, (2:Q)*x=rat y := by
  obtain ⟨y,rfl⟩ := mem_rat hx
  refine ⟨y+y,?_⟩
  rw [two_mul]; apply QuaternionAlgebra.ext <;>
    simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add] <;>
    simp [rat]
lemma rat_injective : Function.Injective rat := by
  intro x y h; apply QuaternionAlgebra.ext
  · have e := congrArg QuaternionAlgebra.re h; change (x.re:ℚ)=y.re at e; exact_mod_cast e
  · have e := congrArg QuaternionAlgebra.imI h; change (x.imI:ℚ)=y.imI at e; exact_mod_cast e
  · have e := congrArg QuaternionAlgebra.imJ h; change (x.imJ:ℚ)=y.imJ at e; exact_mod_cast e
  · have e := congrArg QuaternionAlgebra.imK h; change (x.imK:ℚ)=y.imK at e; exact_mod_cast e
lemma rat_smul (a : ℤ) (x : Quaternion ℤ) : rat (a • x)=(a:Q)*rat x := by
  rw [zsmul_eq_mul,rat_mul]; rfl
lemma only_if_prime {n p a b : ℕ} [Fact p.Prime] (hp : p≠2) (hn : Squarefree n) {v : Triple} (hv : v∈shell n)
    (ha : a≠0) (hb : b≠0) (hd : p∣a) (e : glue hv a ≤ glue hv b) : p∣b := by
  obtain ⟨x,hx⟩ := middle_nonzero hp hn hv
  let z := TunnellQuaternion.pure v*x*TunnellQuaternion.pure v
  obtain ⟨y,ey⟩ := double_rat (clear_denom hv hb (e (contains_middle hv a x)))
  change 2*((b:Q)*((a:Q)⁻¹*rat z))=rat y at ey
  have H : rat (((2*b:ℕ):ℤ) • z)=rat ((a:ℤ) • y) := by
    rw [rat_smul,rat_smul,←ey]; push_cast
    have hc := Nat.cast_comm a (b:Q)
    have hcancel : (a:Q)*((a:Q)⁻¹*rat z)=rat z := by rw [←mul_assoc,mul_inv_cancel₀ (nat_nonzero ha),one_mul]
    have hs (q : Q) : (a:Q)*(2*((b:Q)*q))=2*((b:Q)*((a:Q)*q)) := by
      rw [←mul_assoc,Nat.cast_comm a (2:Q),mul_assoc,←mul_assoc (a:Q),hc,mul_assoc (b:Q)]
    rw [hs,hcancel,mul_assoc]
  have he := congrArg (red p) (rat_injective H)
  rw [red_smul,red_smul] at he; push_cast at he
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_smul] at he
  have h2 : (2:ZMod p)≠0 := by
    intro h; exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out:p.Prime) Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hx)).resolve_left h2)
theorem injective {n : ℕ} (hn : Squarefree n) (hd : Odd n) {v : Triple} (hv : v∈shell n) :
    Function.Injective (fun a : ↥n.divisors => glue hv a.val) := by
  intro a b he
  obtain ⟨ha,hd0⟩ := Nat.mem_divisors.mp a.property
  obtain ⟨hb,_⟩ := Nat.mem_divisors.mp b.property
  have sa := hn.squarefree_of_dvd ha
  have sb := hn.squarefree_of_dvd hb
  have hp (p : ℕ) (h : p.Prime) (hh : p∣n) : p≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hh)
  have eq : a.val.primeFactors=b.val.primeFactors := by
    ext p; rw [Nat.mem_primeFactors,Nat.mem_primeFactors]
    constructor
    · rintro ⟨hh,had,_⟩; letI : Fact p.Prime := ⟨hh⟩
      exact ⟨hh,only_if_prime (hp p hh (had.trans ha)) hn hv sa.ne_zero sb.ne_zero had he.le,sb.ne_zero⟩
    · rintro ⟨hh,hbd,_⟩; letI : Fact p.Prime := ⟨hh⟩
      exact ⟨hh,only_if_prime (hp p hh (hbd.trans hb)) hn hv sb.ne_zero sa.ne_zero hbd he.ge,sa.ne_zero⟩
  apply Subtype.ext
  rw [←Nat.prod_primeFactors_of_squarefree sa,←Nat.prod_primeFactors_of_squarefree sb,eq]
end
end TunnellRamifiedSwitch
end

/- TunnellQuarterTurn -/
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

/- TunnellSwitchComponents -/
section
namespace TunnellSwitchComponents
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellEmbeddedIdeals TunnellRamifiedClasses
open TunnellIdealHNF TunnellPairComponents TunnellCMGluing TunnellRamifiedSwitch TunnellIdealGenerators
noncomputable section
lemma line_central (u : Q) (hu : ∀ x:Q, u*x=x*u) (L : Lattice) : line u*L=L*line u := by
  ext q; rw [Submodule.mem_span_singleton_mul,Submodule.mem_mul_span_singleton]
  exact exists_congr fun x => and_congr_right fun _ => by rw [hu x]
lemma scalar_inf (u : Q) (hu : u≠0) (D W : Lattice) (h₁ : line u*W≤W) (h₂ : line u⁻¹*W≤W) :
    line u*D ⊓ W=line u*(D ⊓ W) := by
  ext q; simp only [Submodule.mem_inf,Submodule.mem_span_singleton_mul]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hW⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    have h := h₂ (Submodule.mem_span_singleton_mul.mpr ⟨u*x,hW,rfl⟩)
    simpa only [←mul_assoc,inv_mul_cancel₀ hu,one_mul] using h
  · rintro ⟨x,⟨hx,hW⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,h₁ (Submodule.mem_span_singleton_mul.mpr ⟨x,hW,rfl⟩)⟩
lemma scalar_C {v : Triple} (a : ℕ) : line (a:Q)≤C v := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_C.mpr (Nat.cast_comm a _).symm))
lemma invscalar_C {v : Triple} (a : ℕ) : line (a:Q)⁻¹≤C v := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (mem_C.mpr (show Commute ((TunnellHurwitz.pure) v) (a:Q) from (Nat.cast_comm a _).symm).inv_right₀))
lemma anti_ideal (J : Lattice) {n : ℕ} {v : Triple} (hv : v∈shell n) (hJ : J≤anti v) (I : Ideal (TunnellIdealHNF.R n)) :
    J*image hv I=image hv (conjugate I)*J := by
  have e (x : Q) (hx : x∈J) := anti_scalar hv (mem_anti.mp (hJ hx)) I
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    intro x hx y hy
    have he : x*y∈line x*image hv I := Submodule.mem_span_singleton_mul.mpr ⟨y,hy,rfl⟩
    rw [e x hx] at he
    exact mul_le_mul_right (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) _ he
  · apply Submodule.mul_le.mpr
    intro y hy x hx
    have he : y*x∈image hv (conjugate I)*line x := Submodule.mem_mul_span_singleton.mpr ⟨y,hy,rfl⟩
    rw [←e x hx] at he
    exact mul_le_mul_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) _ he
theorem fixed_components {n a : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
    (ha : 0<a) (hd : a∣n) :
    glue hv a ⊓ C v=J v v ∧ glue hv a ⊓ anti v=J v (-v) := by
  let I := image hv (ram n a)
  let U := line (a:Q)⁻¹
  have hu := nat_nonzero ha.ne'
  have hU : U≤C v := invscalar_C _
  have hI : I≤C v := center_image hv _
  have hII : I*I=line (a:Q)*J v v := by
    change image hv _*image hv _=_
    rw [←image_mul,ram_square hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩),principal,image_principal hn h2 hv,map_natCast]
  have hU₁ : U*line (a:Q)=1 := two_sided_inverse hu
  have hRI : I*J v v=I := by rw [←image_order hn h2 hv,←image_mul,Ideal.mul_top]
  let K := U*I
  have hK : K≤C v := (mul_le_mul' hU hI).trans (mul_C v)
  have hKI : K*I=J v v := by change U*I*I=_; rw [mul_assoc,hII,←mul_assoc,hU₁,one_mul]
  have hIK := (ideals_comm hn hv hI hK).trans hKI
  obtain ⟨e₁,e₂⟩ := inter_components hI hK hI hK hIK hKI hIK hKI hRI
  have s₁ := scalar_inf (a:Q)⁻¹ (inv_ne_zero hu) (I*O*I) (C v)
    ((mul_le_mul_left hU _).trans (mul_C v)) (by rw [inv_inv]; exact (mul_le_mul_left (scalar_C a) _).trans (mul_C v))
  have s₂ := scalar_inf (a:Q)⁻¹ (inv_ne_zero hu) (I*O*I) (anti v)
    ((mul_le_mul_left hU _).trans (C_anti v)) (by rw [inv_inv]; exact (mul_le_mul_left (scalar_C a) _).trans (C_anti v))
  change U*(I*O*I) ⊓ C v=_ ∧ U*(I*O*I) ⊓ anti v=_
  rw [s₁,s₂,e₁,e₂]
  have hanti : J v (-v)≤anti v := by rw [←anti_order]; exact inf_le_right
  have hcomm : J v (-v)*I=I*J v (-v) := by simpa only [ram_conj ha hd] using anti_ideal (J v (-v)) hv hanti (ram n a)
  have hR : J v v*J v (-v)=J v (-v) := by
    apply le_antisymm
    · apply Submodule.mul_le.mpr
      intro x hx y hy
      refine ⟨order.mul_mem hx.1 hy.1,?_⟩
      have h1 : TunnellHurwitz.pure (-v)*x=x*TunnellHurwitz.pure (-v) := by rw [pure_neg,neg_mul,mul_neg,hx.2]
      rw [←mul_assoc,h1,mul_assoc,hy.2,mul_assoc]
    · intro x hx; simpa using Submodule.mul_mem_mul (one_J v) hx
  constructor
  · exact (mul_assoc ..).symm.trans hKI
  · change U*(I*J v (-v)*I)=_
    rw [mul_assoc I,hcomm,←mul_assoc I,←mul_assoc U,←mul_assoc U,hKI,hR]
end
end TunnellSwitchComponents
end

/- TunnellFilteredGlue -/
section
namespace TunnellFilteredGlue
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellEmbeddedIdeals TunnellRamifiedClasses
open TunnellIdealHNF TunnellPairComponents TunnellCMGluing TunnellRamifiedSwitch TunnellSwitchComponents TunnellReferenceGenus
noncomputable section
/-- The intertwiners of v together with twice the anti-part. -/
def binary (v : Triple) : Lattice := J v v ⊔ line 2*Ja v v
def filt (n : ℕ) (v : Triple) (D : Lattice) : Lattice :=
  D ⊓ (binary v).comap ((AddMonoidHom.mulLeft (n:Q)).toIntLinearMap)
lemma mem_filt (n : ℕ) (v : Triple) (D : Lattice) (x : Q) :
    x∈filt n v D ↔ x∈D ∧ (n:Q)*x∈binary v := Iff.rfl
lemma stable {n a : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) :
    J v v*glue hv a*J v v=glue hv a := by
  let I := image hv (ram n a)
  let U := line (a:Q)⁻¹
  have he : I*J v v=I := by rw [←image_order hn h2 hv,←image_mul,Ideal.mul_top]
  have he' : J v v*I=I := by rw [←image_order hn h2 hv,←image_mul,Ideal.top_mul]
  have hc : J v v*U=U*J v v := ideals_comm hn hv (fun _ h => mem_C.mpr h.2) (invscalar_C a)
  change J v v*(U*(I*O*I))*J v v=_
  calc _=U*((J v v*I)*O*(I*J v v)) := by rw [←mul_assoc (J v v),hc]; simp only [mul_assoc]
       _=_ := by rw [he,he']; rfl
lemma eight_mem {n a : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
    (ha : 0<a) (had : a∣n) {x : Q} (hx : x∈glue hv a) : (8:Q)*x∈filt n v (glue hv a) := by
  obtain ⟨l,hl,r,hr,e⟩ := integral_projectors hv (stable hn h2 hv).le hx
  have hc := fixed_components hn h2 hv ha had
  rw [hc.1] at hl; rw [hc.2] at hr
  have el : 4*l∈J v v := by simpa only [zsmul_eq_mul,Int.cast_ofNat] using (J v v).smul_mem (4:ℤ) hl
  have er : 2*(2*r)∈line 2*Ja v v := Submodule.mem_span_singleton_mul.mpr ⟨2*r,two_anti hr,rfl⟩
  have e' : (n:Q)*(8*x)=4*l+2*(2*r) := by
    calc _=4*(((2*n:ℕ):Q)*x) := by push_cast; noncomm_ring
         _=_ := by rw [e,mul_add]; noncomm_ring
  rw [mem_filt]; constructor
  · simpa only [zsmul_eq_mul,Int.cast_ofNat] using (glue hv a).smul_mem (8:ℤ) hx
  · rw [e']; exact Submodule.add_mem_sup el er
lemma contains_scalar {n a : ℕ} {v : Triple} (hv : v∈shell n) (ha : a≠0) {x : Q} (hx : x∈O) : (a:Q)*x∈glue hv a := by
  have h : (a:Q)∈image hv (ram n a) := ⟨a,(show principal (a:TunnellIdealHNF.R n) ≤ ram n a from le_sup_left)
    (Ideal.mem_span_singleton_self _),map_natCast (embed n v hv) a⟩
  apply Submodule.mem_span_singleton_mul.mpr
  refine ⟨_,Submodule.mul_mem_mul (Submodule.mul_mem_mul h hx) h,?_⟩
  rw [←mul_assoc,←mul_assoc,inv_mul_cancel₀ (nat_nonzero ha),one_mul,Nat.cast_comm a]
lemma recover {n a b : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
    (ha : 0<a) (hb : 0<b) (had : a∣n) (hab : Odd (a*b))
    (h : filt n v (glue hv a) ≤ filt n v (glue hv b)) : glue hv a ≤ glue hv b := by
  obtain ⟨u,w,eh⟩ := ((Nat.coprime_two_right.mpr hab).pow_right 3 : Nat.Coprime (a*b) 8).isCoprime
  intro x hx
  have h8 := (h (eight_mem hn h2 hv ha had hx)).1
  have h₁ := contains_scalar hv hb.ne' (clear_denom hv ha.ne' hx)
  have e : (u:ℤ)*(a*b)+w*8=1 := by exact_mod_cast eh
  have e' := congrArg (fun k:ℤ => (k:Q)) e
  push_cast at e'
  have eQ : x=(u:Q)*((b:Q)*((a:Q)*x))+(w:Q)*(8*x) := by
    calc x=(((u:Q)*(a*b)+w*8)*x) := by rw [e',one_mul]
         _=_ := by rw [Nat.cast_comm a (b:Q)]; noncomm_ring
  rw [eQ]
  exact (glue hv b).add_mem (by simpa only [zsmul_eq_mul] using (glue hv b).smul_mem u h₁)
    (by simpa only [zsmul_eq_mul] using (glue hv b).smul_mem w h8)
theorem injective {n : ℕ} (hn : Squarefree n) (hd : Odd n) (h2 : n%8=3)
    {v : Triple} (hv : v∈shell n) : Function.Injective (fun a : ↥n.divisors => filt n v (glue hv a.val)) := by
  intro a b e
  obtain ⟨ha,h0⟩ := Nat.mem_divisors.mp a.property
  obtain ⟨hb,_⟩ := Nat.mem_divisors.mp b.property
  have ha0 := Nat.pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero h0)
  have hb0 := Nat.pos_of_dvd_of_pos hb (Nat.pos_of_ne_zero h0)
  have hO {k : ℕ} (hk : k∣n) : Odd k := Nat.not_even_iff_odd.mp fun hh => (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hh).trans hk))
  apply TunnellRamifiedSwitch.injective hn hd hv
  exact le_antisymm (recover hn h2 hv ha0 hb0 ha ((hO ha).mul (hO hb)) e.le)
    (recover hn h2 hv hb0 ha0 hb ((hO hb).mul (hO ha)) e.ge)
end
end TunnellFilteredGlue
end

/- TunnellIdealGluings -/
section
namespace TunnellIdealGluings
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellEmbeddedIdeals TunnellRamifiedClasses
open TunnellIdealHNF TunnellPairComponents TunnellCMGluing TunnellRamifiedSwitch TunnellSwitchComponents TunnellFilteredGlue TunnellReferenceGenus
noncomputable section
def bimod (v : Triple) (D : Lattice) := J v v*D*J v v=D
lemma bimod_iff {v : Triple} {D : Lattice} : bimod v D ↔ J v v*D*J v v≤D := by
  refine ⟨fun h => h.le,fun h => le_antisymm h ?_⟩
  have hR : 1≤J v v := Submodule.one_le.mpr (one_J v)
  calc D=1*D*1 := by rw [one_mul,mul_one]
       _≤_ := mul_le_mul' (mul_le_mul_left hR D) hR
lemma bimod_inf {v : Triple} {D E : Lattice} (hd : bimod v D) (he : bimod v E) : bimod v (D ⊓ E) := by
  apply bimod_iff.mpr; apply le_inf
  · exact (mul_le_mul_left (mul_le_mul_right inf_le_left _) _).trans hd.le
  · exact (mul_le_mul_left (mul_le_mul_right inf_le_right _) _).trans he.le
lemma bimod_sup {v : Triple} {D E : Lattice} (hd : bimod v D) (he : bimod v E) : bimod v (D ⊔ E) := by
  change _=_; rw [Submodule.mul_sup,Submodule.sup_mul,hd,he]
lemma bimod_scalar {v : Triple} {D : Lattice} (hd : bimod v D) (u : Q) (hu : ∀ q:Q,u*q=q*u) : bimod v (line u*D) := by
  unfold bimod
  rw [←mul_assoc,←line_central u hu (J v v)]
  simpa only [mul_assoc] using congrArg (line u*·) hd
lemma cutoff {n : ℕ} (hd : n≠0) (v : Triple) (D : Lattice) :
    filt n v D=D ⊓ line (n:Q)⁻¹*binary v := by
  ext x; rw [mem_filt,Submodule.mem_inf,Submodule.mem_span_singleton_mul]
  apply and_congr_right; intro _
  constructor
  · intro h; exact ⟨(n:Q)*x,h,by rw [←mul_assoc,inv_mul_cancel₀ (nat_nonzero hd),one_mul]⟩
  · rintro ⟨y,hy,rfl⟩; rw [←mul_assoc,mul_inv_cancel₀ (nat_nonzero hd),one_mul]; exact hy
lemma binary_stable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) :
    bimod v (binary v) := by
  have hr : bimod v (J v v) := by unfold bimod; rw [J_comp hn h2 hv hv,J_comp hn h2 hv hv]
  have hs : bimod v (Ja v v) := bimod_iff.mpr (Ja_stable hn h2 hv)
  exact bimod_sup hr (bimod_scalar hs 2 (fun q => by noncomm_ring))
lemma filt_stable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) {D : Lattice} (hD : bimod v D) :
    bimod v (filt n v D) := by
  rw [cutoff (by omega)]
  exact bimod_inf hD (bimod_scalar (binary_stable hn h2 hv) _ (fun q => (show Commute (n:Q) q from Nat.cast_comm n q).inv_left₀))
def sandwich {n : ℕ} {v : Triple} (hv : v∈shell n) (A B : Ideal (TunnellIdealHNF.R n)) (D : Lattice) :=
  image hv A*D*image hv B
lemma cancel {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) {A B : Ideal (TunnellIdealHNF.R n)}
    (hA : IsInv A) (hB : IsInv B) {D E : Lattice} (hD : bimod v D) (hE : bimod v E)
    (eq : sandwich hv A B D=sandwich hv A B E) : D=E := by
  obtain ⟨A',hA',eA⟩ := (image_isIdeal hn h2 hv A hA).2.2.2
  obtain ⟨B',_,eB⟩ := (image_isIdeal hn h2 hv B hB).2.2.2
  have eA' := (ideals_comm hn hv hA' (center_image hv A)).trans eA
  have tr (L : Lattice) : A'*sandwich hv A B L*B'=J v v*L*J v v := by
    calc _=(A'*image hv A)*L*(image hv B*B') := by simp only [sandwich,mul_assoc]
         _=_ := by rw [eA',eB]
  exact hD.symm.trans ((tr D).symm.trans ((congrArg (fun L => A'*L*B') eq).trans ((tr E).trans hE)))
theorem distinct {n : ℕ} (hn : Squarefree n) (hd : Odd n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
    {A B : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B) :
    Function.Injective (fun a : ↥n.divisors => sandwich hv A B (filt n v (glue hv a.val))) := by
  intro a b he
  apply TunnellFilteredGlue.injective hn hd h2 hv
  exact cancel hn h2 hv hA hB (filt_stable hn h2 hv (stable hn h2 hv)) (filt_stable hn h2 hv (stable hn h2 hv)) he
theorem base_change {n : ℕ} {v : Triple} (hv : v∈shell n) (a : ℕ) (A B : Ideal (TunnellIdealHNF.R n)) :
    sandwich hv A B (glue hv a)=line (a:Q)⁻¹*sandwich hv (A*ram n a) (ram n a*B) O := by
  have hc (q : Q) : (a:Q)⁻¹*q=q*(a:Q)⁻¹ := (show Commute (a:Q) q from Nat.cast_comm a q).inv_left₀
  unfold sandwich glue; rw [image_mul,image_mul]
  rw [←mul_assoc (image hv A),←line_central _ hc (image hv A)]
  simp only [mul_assoc]
lemma O_extends {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v s : Triple} (hv : v∈shell n) (hs : s∈shell n) :
    O*J v s=O := by
  have hle : (1:Lattice)≤J s v*J v s := by rw [J_comp hn h2 hv hs]; exact Submodule.one_le.mpr (one_J _)
  have hle' : (1:Lattice)≤O*J v s := hle.trans (mul_le_mul_left (show J s v≤O from fun _ h => h.1) _)
  apply le_antisymm ((mul_le_mul_right (show J v s≤O from fun _ h => h.1) _).trans mul_O.le)
  calc O=O*1 := (mul_one _).symm
       _≤O*(O*J v s) := mul_le_mul_right hle' _
       _=_ := by rw [←mul_assoc,mul_O]
theorem framed {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v s t : Triple} (hv : v∈shell n) (hs : s∈shell n) (ht : t∈shell n)
    {A B : Ideal (TunnellIdealHNF.R n)} {a b : Q} (eB : image hv B=line b*J v t) (eA : image hv A=line a*J v s) :
    sandwich hv B (conjugate A) O=line b*O*line (star a) := by
  unfold sandwich; rw [eB,conj_frame hv eA,mul_assoc (line b) (J v t),J_extends hn h2 hv ht]
  calc _=line b*(O*J s v)*line (star a) := by simp only [mul_assoc]
       _=_ := by rw [O_extends hn h2 hs hv]
end
end TunnellIdealGluings
end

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

/- TunnellQuarterTurnFrames -/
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

/- TunnellFramedGlue -/
section
namespace TunnellFramedGlue
open TunnellHurwitz TunnellToricClass TunnellShell TunnellToricLocal TunnellPairComponents TunnellRamifiedSwitch
open TunnellIdealGluings TunnellSwitchComponents TunnellFilteredGlue TunnellGlueMaximal TunnellEmbeddedIdeals
open TunnellIdealHNF TunnellRamifiedClasses TunnellCMGluing TunnellReferenceGenus
noncomputable section
variable {n : ℕ} {v : Triple} (hv : v∈shell n)
lemma inf_twist (hn : Squarefree n) (h2 : n%8=3) {A B : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B)
    {D E : Lattice} (hD : bimod v D) (hE : bimod v E) :
    sandwich hv A B (D ⊓ E)=sandwich hv A B D ⊓ sandwich hv A B E := by
  obtain ⟨A',hA',eA⟩ := (image_isIdeal hn h2 hv A hA).2.2.2
  obtain ⟨B',hB',eB⟩ := (image_isIdeal hn h2 hv B hB).2.2.2
  have eA' := (ideals_comm hn hv hA' (center_image hv A)).trans eA
  have eB' := (ideals_comm hn hv hB' (center_image hv B)).trans eB
  have tr (X : Lattice) (hX : bimod v X) : A'*sandwich hv A B X*B'=X := by
    calc _=(A'*image hv A)*X*(image hv B*B') := by simp only [sandwich,mul_assoc]
         _=_ := by rw [eA',eB,hX]
  let Y := sandwich hv A B D ⊓ sandwich hv A B E
  have hb : A'*Y*B'≤D ⊓ E := le_inf ((mul_le_mul_left (mul_le_mul_right inf_le_left _) _).trans_eq (tr D hD))
      ((mul_le_mul_left (mul_le_mul_right inf_le_right _) _).trans_eq (tr E hE))
  refine le_antisymm (le_inf (mul_le_mul_left (mul_le_mul_right inf_le_left _) _) (mul_le_mul_left (mul_le_mul_right inf_le_right _) _)) ?_
  have hR : 1≤J v v := Submodule.one_le.mpr (one_J v)
  calc Y=1*Y*1 := by rw [one_mul,mul_one]
       _≤J v v*Y*J v v := mul_le_mul' (mul_le_mul_left hR _) hR
       _=sandwich hv A B (A'*Y*B') := by
         calc _=(image hv A*A')*Y*(B'*image hv B) := by rw [eA,eB']
              _=_ := by simp only [sandwich,mul_assoc]
       _≤_ := mul_le_mul_left (mul_le_mul_right hb _) _
lemma scalar_twist (A B : Ideal (TunnellIdealHNF.R n)) (u : Q) (hu : ∀ q:Q,u*q=q*u) (D : Lattice) :
    sandwich hv A B (line u*D)=line u*sandwich hv A B D := by
  unfold sandwich; rw [←mul_assoc (image hv A),←line_central u hu]; simp only [mul_assoc]
lemma frame {a b : Q} {A B : Ideal (TunnellIdealHNF.R n)} {s t : Triple} (hn : Squarefree n) (h2 : n%8=3) (hs : s∈shell n)
    (eA : image hv A=line a*J v s) (eB : image hv B=line b*J v t) :
    sandwich hv B (conjugate A) (binary v)=line b*pairL s t*line (star a) := by
  have one (L : Lattice) : sandwich hv B (conjugate A) L=line b*(J v t*L*J s v)*line (star a) := by
    simp only [sandwich,eB,conj_frame hv eA,mul_assoc]
  have e₁ : J v t*J v v*J s v=J s t := by rw [J_comp hn h2 hv hv,J_comp hn h2 hs hv]
  have h₁ : J v t*Ja v v=Ja v t := J_Ja hn h2 hv
  have h₂ : Ja v t*J s v=Ja s t := Ja_J hn h2 hs hv
  have H (L : Lattice) : line b*(line 2*L)*line (star a)=line 2*(line b*L*line (star a)) := by
    rw [←mul_assoc (line b),←line_central (2:Q) (fun q => by noncomm_ring)]; simp only [mul_assoc]
  have hdist (D E : Lattice) : sandwich hv B (conjugate A) (D ⊔ E)=sandwich hv B (conjugate A) D ⊔ sandwich hv B (conjugate A) E := by
    unfold sandwich; rw [Submodule.mul_sup,Submodule.sup_mul]
  unfold binary pairL
  rw [hdist,scalar_twist hv _ _ (2:Q) (fun q => by noncomm_ring),one,one,e₁,h₁,h₂,Submodule.mul_sup,Submodule.sup_mul,H]
lemma ram_pass {a : ℕ} (hn : Squarefree n) (h2 : n%8=3) (ha : 0<a) (hd : a∣n) :
    image hv (ram n a)*binary v*image hv (ram n a)=line (a:Q)*binary v := by
  let I := image hv (ram n a)
  have hI := center_image hv (ram n a)
  have Rleft : J v v*I=I := by rw [←image_order hn h2 hv,←image_mul,Ideal.top_mul]
  have Rright : I*J v v=I := by rw [←image_order hn h2 hv,←image_mul,Ideal.mul_top]
  have hanti : Ja v v≤anti v := (Ja_le v v).trans (by rw [←anti_order]; exact inf_le_right)
  have hcomm : Ja v v*I=I*Ja v v := by simpa only [ram_conj ha hd] using anti_ideal (Ja v v) hv hanti (ram n a)
  have ec : binary v*I=I*binary v := by
    unfold binary; rw [Submodule.sup_mul,Submodule.mul_sup,Rleft,Rright,mul_assoc,hcomm,←mul_assoc,←mul_assoc I (line 2),line_central (2:Q) (fun q => by noncomm_ring) I]
  have hII : I*I=line (a:Q)*J v v := by rw [←image_mul,ram_square hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩),principal,image_principal hn h2 hv,map_natCast]
  have hact : J v v*binary v=binary v := by
    have hR : 1≤J v v := Submodule.one_le.mpr (one_J v)
    have e := binary_stable hn h2 hv
    apply le_antisymm
    · calc J v v*binary v=J v v*binary v*1 := (mul_one _).symm
           _≤_ := (mul_le_mul_right hR _).trans e.le
    · simpa only [one_mul] using mul_le_mul_left hR (binary v)
  change I*binary v*I=_
  rw [mul_assoc,ec,←mul_assoc,hII,mul_assoc,hact]
lemma ram_binary {a : ℕ} (hn : Squarefree n) (h2 : n%8=3) (ha : 0<a) (hd : a∣n) (B A : Ideal (TunnellIdealHNF.R n)) :
    sandwich hv (B*ram n a) (conjugate (A*ram n a)) (binary v)=line (a:Q)*sandwich hv B (conjugate A) (binary v) := by
  have h : sandwich hv (B*ram n a) (conjugate (A*ram n a)) (binary v)=sandwich hv B (conjugate A) (image hv (ram n a)*binary v*image hv (ram n a)) := by
    rw [conjugate_mul,ram_conj ha hd,mul_comm (conjugate A)]; simp only [sandwich,image_mul,mul_assoc]
  rw [h,ram_pass hv hn h2 ha hd,scalar_twist hv _ _ _ (Nat.cast_comm a)]
lemma ram_full {a : ℕ} (ha : 0<a) (hd : a∣n) (B A : Ideal (TunnellIdealHNF.R n)) :
    sandwich hv B (conjugate A) (glue hv a)=line (a:Q)⁻¹*sandwich hv (B*ram n a) (conjugate (A*ram n a)) O := by
  rw [base_change,conjugate_mul,ram_conj ha hd,mul_comm (conjugate A)]
end
end TunnellFramedGlue
end

/- TunnellGluePacket -/
section
namespace TunnellGluePacket
open TunnellIdealHNF TunnellIdealFormBasis TunnellOddDiscriminant TunnellOddGlueCoordinates TunnellRamifiedLines
noncomputable section
variable {n d : ℕ} {p : ℕ} [Fact p.Prime] {I J : Ideal (R n)}
def coordinate (L : LocalBasis p I) : I →+ ZMod p where
  toFun x := coord L.A (L.basis.symm x)
  map_zero' := by simp [coord]
  map_add' x y := by simp [coord,add_div]
def admissible (L : LocalBasis p I) (x : I) :=
  pairing (L.A:ZMod p) L.B L.C (redPair (L.basis.symm x))=0
lemma red_zero (x : ℤ×ℤ) : redPair (p:=p) x=0 ↔ ∃ y : ℤ×ℤ, x=(p:ℤ) • y := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.1 p).mp (congrArg Prod.fst h)
    obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.2 p).mp (congrArg Prod.snd h)
    exact ⟨(u,v),Prod.ext hu hv⟩
  · rintro ⟨⟨u,v⟩,rfl⟩; apply Prod.ext <;> simp [redPair,zsmul_eq_mul]
lemma no_coordinate (hp : p∣n) (L : LocalBasis p I) {x : I} (hx : admissible L x) :
    coordinate L x=0 ↔ ∃ y : I, x=(p:ℤ) • y := by
  have hr : (L.A:ZMod p)*(L.C:ZMod p)-(L.B:ZMod p)^2=0 := by
    have e := congrArg (fun x:ℤ => (x:ZMod p)) L.det; push_cast at e; rw [e]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hp
  obtain ⟨r,er⟩ := (radical L.unit hr _).mp hx
  have e : coordinate L x=r := by
    change ((L.basis.symm x).2:ZMod p)/(L.A:ZMod p)=r
    have H := congrArg Prod.snd er
    change ((L.basis.symm x).2:ZMod p)=(L.A:ZMod p)*r at H
    rw [H]; field_simp [L.unit]
  constructor
  · intro he
    rw [←e,he] at er
    obtain ⟨y,hy⟩ := (red_zero (p:=p) _).mp (by change redPair (p:=p) (L.basis.symm x)=(0,0); simpa using er)
    exact ⟨L.basis y,by rw [←map_zsmul,←hy,L.basis.apply_symm_apply]⟩
  · rintro ⟨y,rfl⟩; rw [map_zsmul,zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
lemma admissible_sub (L : LocalBasis p I) {x y : I} (hx : admissible L x) (hy : admissible L y) : admissible L (x-y) := by
  apply Prod.ext
  · have ex := congrArg Prod.fst hx; have ey := congrArg Prod.fst hy
    change _=0; unfold pairing redPair; rw [map_sub]; simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
    change (L.A:ZMod p)*(_-_)+(L.B:ZMod p)*(_-_)=0
    change (L.A:ZMod p)*_+(L.B:ZMod p)*_=0 at ex ey; dsimp only [redPair] at ex ey; linear_combination ex - ey
  · have ex := congrArg Prod.snd hx; have ey := congrArg Prod.snd hy
    change _=0; unfold pairing redPair; rw [map_sub]; simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
    change (L.B:ZMod p)*(_-_)+(L.C:ZMod p)*(_-_)=0
    change (L.B:ZMod p)*_+(L.C:ZMod p)*_=0 at ex ey; dsimp only [redPair] at ex ey; linear_combination ex - ey
private instance prime (i : P d) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
lemma int_dvd (hs : Squarefree d) {z : ℤ} (h : ∀ i : P d, (i.val:ℤ)∣z) : (d:ℤ)∣z := by
  rw [←Nat.prod_primeFactors_of_squarefree hs,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hpq).isCoprime
  · intro p hp; exact h ⟨p,hp⟩
lemma ideal_dvd (hs : Squarefree d) (hn : 0<n) (hI : I≠⊥) {x : I} (h : ∀ i : P d, ∃ y : I, x=(i.val:ℤ) • y) :
    ∃ y : I, x=(d:ℤ) • y := by
  obtain ⟨s,rfl⟩ := normal_form hn hI
  let E := basis s
  have H (i : P d) : ∃ y : ℤ×ℤ, E.symm x=(i.val:ℤ) • y := by
    obtain ⟨y,hy⟩ := h i
    exact ⟨E.symm y,by rw [hy,map_zsmul]⟩
  obtain ⟨u,hu⟩ := int_dvd hs (z:=(E.symm x).1) (fun i => by obtain ⟨y,hy⟩ := H i; exact ⟨y.1,congrArg Prod.fst hy⟩)
  obtain ⟨v,hv⟩ := int_dvd hs (z:=(E.symm x).2) (fun i => by obtain ⟨y,hy⟩ := H i; exact ⟨y.2,congrArg Prod.snd hy⟩)
  have he : E.symm x=(d:ℤ) • (u,v) := Prod.ext hu hv
  exact ⟨E (u,v),by rw [←map_zsmul,←he,E.apply_symm_apply]⟩
variable (U : (i : P d) → LocalBasis i.val I) (V : (i : P d) → LocalBasis i.val J)
def packet : (I×J) →+ Packet d where
  toFun x i := (coordinate (U i) x.1,coordinate (V i) x.2)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp
def good (x : I×J) := ∀ i : P d, admissible (U i) x.1 ∧ admissible (V i) x.2
theorem distinguish (hs : Squarefree d) (hn : 0<n) (hd : d∣n) (hI : I≠⊥) (hJ : J≠⊥) {S T : AddSubgroup (I×J)}
    (hS : ∀ x∈S, good U V x) (hT : ∀ x∈T, good U V x) (hD : ∀ y:I×J, (d:ℤ) • y∈T)
    (he : S.map (packet U V)≤T.map (packet U V)) : S≤T := by
  intro x hx
  obtain ⟨y,hy,ey⟩ := he (show packet U V x∈S.map (packet U V) from ⟨x,hx,rfl⟩)
  have H (i : P d) := congrFun ey i
  have hδ (i : P d) := (Nat.dvd_of_mem_primeFactors i.property).trans hd
  have h₁ := ideal_dvd hs hn hI (x:=x.1-y.1) (fun i => (no_coordinate (hδ i) (U i) (admissible_sub _ (hS x hx i).1 (hT y hy i).1)).mp (by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst (H i)).symm))
  have h₂ := ideal_dvd hs hn hJ (x:=x.2-y.2) (fun i => (no_coordinate (hδ i) (V i) (admissible_sub _ (hS x hx i).2 (hT y hy i).2)).mp (by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.snd (H i)).symm))
  obtain ⟨u,eu⟩ := h₁; obtain ⟨v,ev⟩ := h₂
  have e : x-y=(d:ℤ) • (u,v) := Prod.ext eu ev
  have hxy : x-y∈T := e ▸ hD (u,v)
  simpa only [sub_add_cancel] using T.add_mem hxy hy
end
end TunnellGluePacket
end

/- TunnellIntegralPacket -/
section
namespace TunnellIntegralPacket
open TunnellIdealHNF TunnellOddDiscriminant TunnellOddGlueCoordinates TunnellRamifiedLines
open TunnellIdealFormBasis TunnellGluePacket TunnellIdealThetaExpansion TunnellGenusCharacter
noncomputable section
variable {n : ℕ} {I J : Ideal (R n)}
private instance prime (i : P n) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
def value (x : I×J) : ℤ := (valence x.1:ℤ)+8*(valence x.2:ℤ)
lemma chart_value {p : ℕ} [Fact p.Prime] (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I)
    (L : LocalBasis p I) (x : I) : (valence x:ℤ)=quad L.A L.B L.C (L.basis.symm x) := by
  have e := L.norm (L.basis.symm x)
  rw [L.basis.apply_symm_apply,norm_valZ hn h2 hI,mul_comm] at e
  exact mul_left_cancel₀ (show (normI I:ℤ)≠0 by exact_mod_cast (normI_positive (by omega) I hI.1).ne') e
variable (U : (i : P n) → LocalBasis i.val I) (V : (i : P n) → LocalBasis i.val J)
lemma valid (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I) (hJ : IsInv J) (hd : Odd n)
    (X : AddSubgroup (I×J)) (hD : ∀ y : I×J, (n:ℤ) • y∈X) (hN : ∀ x∈X, (n:ℤ)^2∣value x)
    {x : I×J} (hx : x∈X) : good U V x := by
  intro i
  have hp := Nat.dvd_of_mem_primeFactors i.property
  have hodd : i.val≠2 := by intro h; rw [h] at hp; exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hp)
  have hu : (2:ZMod i.val)≠0 := by
    intro ee; exact hodd ((Nat.prime_dvd_prime_iff_eq (prime i).out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 i.val).mp ee))
  have he (z : I×J) := congrArg₂ (fun (a b : ℤ) => a+8*b) (chart_value hn h2 hI (U i) z.1) (chart_value hn h2 hJ (V i) z.2)
  have addD (y : I×J) := dvd_sub (hN (x+(n:ℤ) • y) (X.add_mem hx (hD y))) (hN x hx)
  constructor
  · apply radical_of_values 1 n (by omega) hp (by simpa using hu)
    intro y; have h := addD ((U i).basis y,0)
    change (n:ℤ)^2 ∣ ((valence _ :ℤ)+8*_)-((valence _ :ℤ)+8*_) at h
    change (n:ℤ)^2 ∣ value (x+(n:ℤ) • ((U i).basis y,0))-value x at h
    rw [show value (x+(n:ℤ) • ((U i).basis y,0))=_ from he _,show value x=_ from he x] at h
    simpa [map_add,map_zsmul] using h
  · apply radical_of_values 8 n (by omega) hp (by simpa [show (16:ZMod i.val)=2^4 by norm_num] using pow_ne_zero 4 hu)
    intro y; have h := addD (0,(V i).basis y)
    rw [show value (x+(n:ℤ) • (0,(V i).basis y))=_ from he _,show value x=_ from he x] at h
    simpa only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero,map_add,map_zsmul,
      AddEquiv.symm_apply_apply,Nat.cast_ofNat,mul_sub,add_sub_add_left_eq_sub] using h
def parameter (i : P n) := -(8:ZMod i.val)*(V i).A/(U i).A
theorem trace (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I) (hJ : IsInv J) (hd : Odd n)
    (X : ↥n.divisors → AddSubgroup (I×J)) (hi : Function.Injective X)
    (hD : ∀ a (y : I×J), (n:ℤ) • y∈X a) (hN : ∀ a x, x∈X a → (n:ℤ)^2∣value x)
    (hmax : ∀ a (i : P n), ∃ x∈X a, ¬∃ y : I×J, x=(i.val:ℤ) • y) :
    ∃ r : (i : P n) → ZMod i.val, (∀ i, r i^2=parameter U V i) ∧
      ∃ E : ↥n.divisors ≃ (P n → Bool), ∀ a, (X a).map (packet U V)=linePacket (TunnellAllRamifiedLines.signed r (E a)) := by
  classical
  let S a := (X a).map (packet U V)
  have hgood a x := valid U V hn h2 hI hJ hd (X a) (hD a) (hN a) (x:=x)
  have hin : Function.Injective S := by
    intro a b e; apply hi
    exact le_antisymm (distinguish U V hn (by omega) dvd_rfl hI.1 hJ.1 (hgood a) (hgood b) (hD b) e.le)
      (distinguish U V hn (by omega) dvd_rfl hI.1 hJ.1 (hgood b) (hgood a) (hD a) e.ge)
  have hpd (i : P n) := Nat.dvd_of_mem_primeFactors i.property
  have hxQ a (x : Packet n) (hx : x∈S a) (i : P n) : (x i).1^2=parameter U V i*(x i).2^2 := by
    obtain ⟨z,hz,rfl⟩ := hx
    have hh := hgood a z hz i
    apply square_condition (U i).det (V i).det hn (hpd i) (U i).unit (V i).unit _ _ hh.1 hh.2
    rw [←chart_value hn h2 hI,←chart_value hn h2 hJ]
    exact (pow_dvd_pow_of_dvd (by exact_mod_cast Nat.dvd_of_mem_primeFactors i.property : (i.val:ℤ)∣n) 2).trans (hN a z hz)
  have hnon a (i : P n) : ∃ x∈S a, x i≠0 := by
    obtain ⟨x,hx,hnx⟩ := hmax a i
    refine ⟨_,⟨x,hx,rfl⟩,fun he => hnx ?_⟩
    obtain ⟨u,eu⟩ := (no_coordinate (hpd i) (U i) (hgood a x hx i).1).mp (congrArg Prod.fst he)
    obtain ⟨v,ev⟩ := (no_coordinate (hpd i) (V i) (hgood a x hx i).2).mp (congrArg Prod.snd he)
    exact ⟨(u,v),Prod.ext eu ev⟩
  apply TunnellAllRamifiedLines.exhaustive hn hd (parameter U V) _ S hin hxQ hnon
  intro i
  have hp := Nat.dvd_of_mem_primeFactors i.property
  have hu : (2:ZMod i.val)≠0 := by
    intro e; have eq := (Nat.prime_dvd_prime_iff_eq (prime i).out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 i.val).mp e)
    rw [eq] at hp; exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hp)
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by simpa [show (8:ZMod i.val)=2^3 by norm_num] using pow_ne_zero 3 hu)) (V i).unit) (U i).unit
end
end TunnellIntegralPacket
end

/- TunnellReferenceFrame -/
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

/- TunnellGlueIsometry -/
section
namespace TunnellGlueIsometry
open TunnellHurwitz TunnellToricClass TunnellShell TunnellToricLocal TunnellPairComponents TunnellRamifiedSwitch
open TunnellIdealGluings TunnellSwitchComponents TunnellFilteredGlue TunnellGlueMaximal TunnellEmbeddedIdeals
open TunnellIdealHNF TunnellRamifiedClasses TunnellFramedGlue TunnellTwoProjection TunnellBinaryPairModel
open TunnellClassThetaCount TunnellFrameNorm TunnellIntertwinerTheta TunnellIdealThetaExpansion TunnellGenusCharacter TunnellReferenceGenus
noncomputable section
def action (b c : Q) (x : Q) := b*x*c
def transport (b c : Q) (D : Lattice) := line b*D*line c
lemma mem_transport {b c x : Q} {D : Lattice} : x∈transport b c D ↔ ∃ y∈D, action b c y=x := by
  rw [transport,Submodule.mem_mul_span_singleton]
  constructor
  · rintro ⟨j,hj,rfl⟩; obtain ⟨y,hy,rfl⟩ := Submodule.mem_span_singleton_mul.mp hj; exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩; exact ⟨_,Submodule.mem_span_singleton_mul.mpr ⟨_,hy,rfl⟩,rfl⟩
lemma action_inj {b c : Q} (hb : b≠0) (hc : c≠0) : Function.Injective (action b c) :=
  fun _ _ e => mul_left_cancel₀ hb (mul_right_cancel₀ hc e)
lemma action_mem {b c : Q} (hb : b≠0) (hc : c≠0) (D : Lattice) (x : Q) : action b c x∈transport b c D ↔ x∈D := by
  rw [mem_transport]; exact ⟨fun ⟨y,hy,e⟩ => (action_inj hb hc e) ▸ hy,fun h => ⟨_,h,rfl⟩⟩
lemma action_nat (b c : Q) (k : ℕ) (x : Q) : (k:Q)*action b c x=action b c ((k:Q)*x) := by
  unfold action; rw [←mul_assoc,←mul_assoc,Nat.cast_comm k b,mul_assoc b]
lemma transport_scale {a : ℕ} (b c : Q) (D : Lattice) : line (a:Q)⁻¹*transport b c D=transport ((a:Q)⁻¹*b) c D := by
  unfold transport; rw [←mul_assoc,←mul_assoc,line_mul]
lemma admits_mem (n : ℕ) (s t : Triple) (q : Q) : admits n s t q ↔ (n:Q)*q∈pairL s t := by
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    rw [e]; exact Submodule.add_mem_sup hx (Submodule.mem_span_singleton_mul.mpr ⟨y,hy,rfl⟩)
  · intro he; obtain ⟨x,hx,z,hz,e⟩ := Submodule.mem_sup.mp he
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_span_singleton_mul.mp hz
    exact ⟨x,hx,y,hy,e.symm⟩
variable {n : ℕ} {v : Triple} (hv : v∈shell n)
def rep (hn : Squarefree n) (h2 : n%8=3) {I : Ideal (TunnellIdealHNF.R n)} (hI : IsInv I) :=
  representative hn h2 hv ⟨image hv I,image_isIdeal hn h2 hv I hI⟩
theorem frames (hn : Squarefree n) (h2 : n%8=3) {A B : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B)
    {r : ℕ} (hr : 0<r) (hd : r∣n) :
    let hA' := isInv_mul hn h2 hA (ram_inv hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩))
    let hB' := isInv_mul hn h2 hB (ram_inv hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩))
    let s := (rep hv hn h2 hA').val
    let t := (rep hv hn h2 hB').val
    ∃ b c : Q, b≠0 ∧ c≠0 ∧
      Quaternion.normSq b*Quaternion.normSq c=(normI B:ℚ)*normI A ∧
      sandwich hv B (conjugate A) (glue hv r)=transport b c O ∧
      sandwich hv B (conjugate A) (binary v)=transport b c (pairL s t) := by
  classical
  dsimp only
  let A' := A*ram n r; let B' := B*ram n r
  have ha0 : IsInv (A') := isInv_mul hn h2 hA (ram_inv hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩))
  have hb0 : IsInv (B') := isInv_mul hn h2 hB (ram_inv hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩))
  let s := rep hv hn h2 ha0; let t := rep hv hn h2 hb0
  have hs := (Finset.mem_filter.mp s.property).1; have ht := (Finset.mem_filter.mp t.property).1
  obtain ⟨c,hc,hc0,ec⟩ := representative_frame hn h2 hv ⟨image hv A',image_isIdeal hn h2 hv A' ha0⟩
  obtain ⟨b,hb,hb0',eb⟩ := representative_frame hn h2 hv ⟨image hv B',image_isIdeal hn h2 hv B' hb0⟩
  change image hv A'=line c*J v s.val at ec; change image hv B'=line b*J v t.val at eb
  have hfull := framed hn h2 hv hs ht eb ec
  have hL := frame hv hn h2 hs ec eb
  have ea := nat_nonzero hr.ne'
  have eC : star c≠0 := by simpa using hc0
  refine ⟨(r:Q)⁻¹*b,star c,mul_ne_zero (inv_ne_zero ea) hb0',eC,?_,?_,?_⟩
  · have nB := frame_norm hn h2 hv ht hb0 hb eb
    have nA := frame_norm hn h2 hv hs ha0 hc ec
    rw [show normI B'=normI B*r by dsimp only [B']; rw [normI_mul hn h2 hB (ram_inv hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩)),ram_norm hr hd]] at nB
    rw [show normI A'=normI A*r by dsimp only [A']; rw [normI_mul hn h2 hA (ram_inv hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩)),ram_norm hr hd]] at nA
    rw [map_mul,map_inv₀,Quaternion.normSq_star,nB,nA]
    have e : Quaternion.normSq (r:Q)=(r:ℚ)^2 := by simpa only [Quaternion.coe_natCast] using Quaternion.normSq_coe (r:ℚ)
    rw [e]; push_cast; field_simp
  · rw [ram_full hv hr hd B A,hfull,←transport_scale]; rfl
  · have h := ram_binary hv hn h2 hr hd B A
    change sandwich hv B' (conjugate A') (binary v)=_ at h
    have e : line (r:Q)⁻¹*(line (r:Q)*sandwich hv B (conjugate A) (binary v))=sandwich hv B (conjugate A) (binary v) := by
      rw [←mul_assoc,two_sided_inverse ea,one_mul]
    rw [←e,←h,hL]; exact transport_scale ..
theorem filtered (hn : Squarefree n) (h2 : n%8=3) {A B : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B) (r : ℕ) (q : Q) :
    q∈sandwich hv B (conjugate A) (TunnellFilteredGlue.filt n v (glue hv r)) ↔
      q∈sandwich hv B (conjugate A) (glue hv r) ∧ (n:Q)*q∈sandwich hv B (conjugate A) (binary v) := by
  have hd : n≠0 := by omega
  have hw : bimod v (line (n:Q)⁻¹*binary v) := bimod_scalar (binary_stable hn h2 hv) _
    (fun q => (show Commute (n:Q) q from Nat.cast_comm n q).inv_left₀)
  rw [cutoff hd,inf_twist hv hn h2 hB (isInv_conjugate hn h2 hA) (stable hn h2 hv) hw,
    scalar_twist hv _ _ _ (fun q => (show Commute (n:Q) q from Nat.cast_comm n q).inv_left₀),Submodule.mem_inf,Submodule.mem_span_singleton_mul]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨y,hy,rfl⟩; rw [←mul_assoc,mul_inv_cancel₀ (nat_nonzero hd),one_mul]; exact hy
  · intro h; exact ⟨_,h,by rw [←mul_assoc,inv_mul_cancel₀ (nat_nonzero hd),one_mul]⟩
end
end TunnellGlueIsometry
end

/- TunnellGlueNorms -/
section
namespace TunnellGlueNorms
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellEmbeddedIdeals
open TunnellIdealHNF TunnellPairComponents TunnellCMGluing TunnellSwitchComponents TunnellIdealGluings TunnellBinaryPairModel
open TunnellFrameNorm TunnellIntertwinerTheta TunnellGlueIsometry TunnellGenusCharacter TunnellClassThetaCount TunnellIdealThetaExpansion TunnellReferenceGenus
noncomputable section
variable {n : ℕ} {v : Triple} (hv : v∈shell n)
lemma norm_plusI (hn : Squarefree n) (h2 : n%8=3) {A B : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B) :
    normI (plusI B A)=normI B*normI A := by rw [plusI,normI_mul hn h2 hB (isInv_conjugate hn h2 hA),conj_norm hn h2 hA]
lemma norm_minusI (hn : Squarefree n) (h2 : n%8=3) {A B C₀ : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B) (hC : IsInv C₀) :
    normI (minusI B A C₀)=normI B*normI C₀*normI A := by
  rw [minusI,normI_mul hn h2 (isInv_mul hn h2 (isInv_conjugate hn h2 hB) hC) (isInv_conjugate hn h2 hA),
    normI_mul hn h2 (isInv_conjugate hn h2 hB) hC,conj_norm hn h2 hA,conj_norm hn h2 hB]
theorem eval_norm (hn : Squarefree n) (h2 : n%8=3) {A B C₀ : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B) (hC : IsInv C₀)
    {u : Q} (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (hu0 : u≠0) (nC : Quaternion.normSq u*2=(normI C₀:ℚ)) (ec : image hv C₀=line u*Ja v v) (x : (plusI B A)×(minusI B A C₀)) :
    Quaternion.normSq (eval hv u _ _ x)=(normI B:ℚ)*normI A*(TunnellIntegralPacket.value x:ℤ) := by
  have nC : Quaternion.normSq u=(normI C₀:ℚ)/2 := by linarith
  have hc0 : (normI C₀:ℚ)≠0 := by exact_mod_cast (normI_positive (by omega) C₀ hC.1).ne'
  have hu' := hu
  have hc (L : Ideal (TunnellIdealHNF.R n)) (y : L) : embed n v hv y.val∈C v := center_image hv L ⟨_,y.property,rfl⟩
  have hright := scale_anti hu' hu0 (hc _ x.2)
  have hright' : 2*(u⁻¹*embed n v hv x.2.val)∈anti v := by simpa only [zsmul_eq_mul,Int.cast_ofNat] using (anti v).smul_mem (2:ℤ) hright
  change Quaternion.normSq (embed _ _ hv x.1.val+2*(u⁻¹*embed _ _ hv x.2.val))=_
  have n2 : Quaternion.normSq (2:Q)=4 := by
    have e (k : ℕ) : Quaternion.normSq (k:Q)=(k:ℚ)^2 := by simpa only [Quaternion.coe_natCast] using Quaternion.normSq_coe (k:ℚ)
    exact (e 2).trans (by norm_num)
  have hI : IsInv (plusI B A) := isInv_mul hn h2 hB (isInv_conjugate hn h2 hA)
  have hJ : IsInv (minusI B A C₀) := isInv_mul hn h2 (isInv_mul hn h2 (isInv_conjugate hn h2 hB) hC) (isInv_conjugate hn h2 hA)
  rw [orthogonal (by omega) hv (hc _ x.1) hright',map_mul,map_mul,map_inv₀,n2,nC,norm_embed,norm_embed,
    norm_valZ hn h2 hI,norm_valZ hn h2 hJ,norm_plusI hn h2 hA hB,norm_minusI hn h2 hA hB hC]
  unfold TunnellIntegralPacket.value; push_cast; field_simp <;> ring
lemma act_norm (b c : Q) (N : ℚ) (hn : Quaternion.normSq b*Quaternion.normSq c=N) (x : Q) :
    Quaternion.normSq (action b c x)=N*Quaternion.normSq x := by
  unfold action; rw [map_mul,map_mul,←hn]; ring
end
end TunnellGlueNorms
end

/- TunnellGeometricPacket -/
section
namespace TunnellGeometricPacket
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellEmbeddedIdeals
open TunnellIdealHNF TunnellPairComponents TunnellSwitchComponents TunnellIdealGluings TunnellBinaryPairModel
open TunnellFrameNorm TunnellIntertwinerTheta TunnellGlueIsometry TunnellGenusCharacter TunnellClassThetaCount TunnellIdealThetaExpansion
open TunnellRamifiedSwitch TunnellFilteredGlue TunnellGlueMaximal TunnellRamifiedClasses TunnellGlueNorms TunnellIntegralPacket
open TunnellIdealFormBasis TunnellRamifiedLines TunnellGluePacket TunnellFramedGlue TunnellReferenceGenus
noncomputable section
variable {M : Type*} [AddCommGroup M]
def numerator (n : ℕ) (e : M →+ Q) (D : Lattice) : AddSubgroup M :=
  (line (n:Q)*D).toAddSubgroup.comap e
lemma mem_num (n : ℕ) (e : M →+ Q) (D : Lattice) (x : M) :
    x∈numerator n e D ↔ ∃ q∈D, (n:Q)*q=e x := Submodule.mem_span_singleton_mul
lemma range_in (n : ℕ) {e : M →+ Q} {D L : Lattice} (he : e.range.toIntSubmodule=L) (hle : L≤D) (x : M) :
    (n:ℤ) • x∈numerator n e D := by
  rw [mem_num,map_zsmul,zsmul_eq_mul,Int.cast_natCast]
  exact ⟨e x,hle (he ▸ (show e x∈e.range.toIntSubmodule from ⟨x,rfl⟩)),rfl⟩
lemma pairL_le (s t : Triple) : pairL s t≤O := by
  apply sup_le (fun _ h => h.1)
  intro x hx; obtain ⟨y,hy,rfl⟩ := Submodule.mem_span_singleton_mul.mp hx
  simpa only [zsmul_eq_mul,Int.cast_ofNat] using O.smul_mem (2:ℤ) (Ja_le s t hy).1
lemma recover {n : ℕ} (hd : n≠0) {e : M →+ Q} {D D' K K' L : Lattice} (eL : e.range.toIntSubmodule=L)
    (hK : ∀ q, q∈K ↔ q∈D ∧ (n:Q)*q∈L) (hK' : ∀ q, q∈K' ↔ q∈D' ∧ (n:Q)*q∈L)
    (h : numerator n e D ≤ numerator n e D') : K≤K' := by
  intro q hq; obtain ⟨hx,hy⟩ := (hK _).mp hq
  obtain ⟨x,ex⟩ : ∃ x, e x=(n:Q)*q := by rw [←eL] at hy; exact hy
  obtain ⟨q',hq',eq⟩ := (mem_num _ _ _ _).mp (h ((mem_num _ _ _ _).mpr ⟨q,hx,ex.symm⟩))
  exact (hK' _).mpr ⟨(mul_left_cancel₀ (nat_nonzero hd) (eq.trans ex)) ▸ hq',hy⟩
lemma maximal {n p : ℕ} [Fact p.Prime] (hp : p∣n) (hp2 : p≠2) (hn : Squarefree n) (hd : 0<n)
    {s t : Triple} (hs : s∈shell n) (ht : t∈shell n) {e : M →+ Q} {D L : Lattice} (eL : e.range.toIntSubmodule=L)
    {b c : Q} (hb : b≠0) (hc : c≠0) (hD : D=transport b c O) (hL : L=transport b c (pairL s t)) :
    ∃ x∈numerator n e D, ¬∃ y:M, x=(p:ℤ) • y := by
  obtain ⟨q,hq,ha,h₀⟩ := nonzero hp hp2 hn hd hs ht
  have hq' : action b c q∈D := hD ▸ (action_mem hb hc O q).mpr hq
  have hqL : (n:Q)*action b c q∈L := by rw [hL,action_nat,action_mem hb hc]; exact (admits_mem ..).mp ha
  obtain ⟨x,ex⟩ : ∃ x, e x=(n:Q)*action b c q := by rw [←eL] at hqL; exact hqL
  refine ⟨x,(mem_num _ _ _ _).mpr ⟨_,hq',ex.symm⟩,?_⟩
  rintro ⟨y,rfl⟩
  rw [map_zsmul,zsmul_eq_mul,Int.cast_natCast] at ex
  have hdv : (n:Q)=(p:Q)*((n/p:ℕ):Q) := by rw [←Nat.cast_mul,Nat.mul_div_cancel' hp]
  rw [hdv,mul_assoc] at ex
  have her := mul_left_cancel₀ (nat_nonzero (Fact.out:p.Prime).ne_zero) ex
  have hmem : e y∈L := eL ▸ (show e y∈e.range.toIntSubmodule from ⟨y,rfl⟩)
  rw [her,action_nat,hL,action_mem hb hc] at hmem
  exact h₀ hmem
variable {n : ℕ} {v : Triple} (hv : v∈shell n)
private instance prime (i : P n) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
def orders (A B : Ideal (TunnellIdealHNF.R n)) (r : ↥n.divisors) := sandwich hv B (conjugate A) (glue hv r.val)
def gluing (u : Q) (A B C₀ : Ideal (TunnellIdealHNF.R n)) (r : ↥n.divisors) := numerator n (eval hv u (plusI B A) (minusI B A C₀)) (orders hv A B r)
theorem properties (hn : Squarefree n) (h2 : n%8=3) (hodd : Odd n)
    {A B C₀ : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B) (hC : IsInv C₀)
    {u : Q} (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (hu0 : u≠0) (nC : Quaternion.normSq u*2=(normI C₀:ℚ)) (ec : image hv C₀=line u*Ja v v)
    : let X := gluing hv u A B C₀
      Function.Injective X ∧ (∀ r (y : (plusI B A)×(minusI B A C₀)), (n:ℤ) • y∈X r) ∧
      (∀ r x, x∈X r → (n:ℤ)^2∣value x) ∧ (∀ r (i : P n), ∃ x∈X r, ¬∃ y : (plusI B A)×(minusI B A C₀), x=(i.val:ℤ) • y) := by
  classical
  let e := eval hv u (plusI B A) (minusI B A C₀)
  let L := sandwich hv B (conjugate A) (binary v)
  let D := orders hv A B
  let X := gluing hv u A B C₀
  let K (r : ↥n.divisors) := sandwich hv B (conjugate A) (TunnellFilteredGlue.filt n v (glue hv r.val))
  have h₀ : 0<n := by omega
  have hI : IsInv (plusI B A) := isInv_mul hn h2 hB (isInv_conjugate hn h2 hA)
  have hJ : IsInv (minusI B A C₀) := isInv_mul hn h2 (isInv_mul hn h2 (isInv_conjugate hn h2 hB) hC) (isInv_conjugate hn h2 hA)
  have eL : e.range.toIntSubmodule=L := range_eq hv hn h2 hu hu0 ec B A
  have hK (r : ↥n.divisors) (q : Q) : q∈K r ↔ q∈D r ∧ (n:Q)*q∈L := filtered hv hn h2 hA hB r.val q
  have hi : Function.Injective X := by
    intro a b eq; apply distinct hn hodd h2 hv hB (isInv_conjugate hn h2 hA)
    exact le_antisymm (recover h₀.ne' eL (hK a) (hK b) eq.le) (recover h₀.ne' eL (hK b) (hK a) eq.ge)
  have F (r : ↥n.divisors) : ∃ s∈shell n, ∃ t∈shell n, ∃ b c : Q, b≠0 ∧ c≠0 ∧
      Quaternion.normSq b*Quaternion.normSq c=(normI B:ℚ)*normI A ∧ D r=transport b c O ∧ L=transport b c (pairL s t) := by
    obtain ⟨hr,hd0⟩ := Nat.mem_divisors.mp r.property
    obtain ⟨b,c,hb,hc,hnr,hD,hL⟩ := frames hv hn h2 hA hB (Nat.pos_of_dvd_of_pos hr h₀) hr
    refine ⟨_,(Finset.mem_filter.mp (rep hv hn h2 (isInv_mul hn h2 hA (ram_inv hn h2 r.property))).property).1,
      _,(Finset.mem_filter.mp (rep hv hn h2 (isInv_mul hn h2 hB (ram_inv hn h2 r.property))).property).1,b,c,hb,hc,hnr,hD,hL⟩
  refine ⟨hi,?_,?_,?_⟩
  · intro r x; obtain ⟨s,_,t,_,b,c,hb,hc,_,hD,hL⟩ := F r
    apply range_in n eL _ x
    change L≤D r; rw [hL,hD]; exact mul_le_mul_left (mul_le_mul_right (pairL_le s t) _) _
  · intro r x hx; obtain ⟨s,_,t,_,b,c,hb,hc,hNr,hD,_⟩ := F r
    obtain ⟨q,hq,eq⟩ := (mem_num n e (D r) x).mp hx
    obtain ⟨y,hy,rfl⟩ := mem_transport.mp (hD ▸ hq)
    obtain ⟨k,hk⟩ := norm_int hy
    have ee := congrArg Quaternion.normSq eq
    rw [map_mul,act_norm b c _ hNr,hk,eval_norm hv hn h2 hA hB hC hu hu0 nC ec] at ee
    have eN : Quaternion.normSq (n:Q)=(n:ℚ)^2 := by simpa only [Quaternion.coe_natCast] using Quaternion.normSq_coe (n:ℚ)
    rw [eN] at ee
    have hp : (normI B:ℚ)*normI A≠0 := mul_ne_zero (by exact_mod_cast (normI_positive (by omega) B hB.1).ne') (by exact_mod_cast (normI_positive (by omega) A hA.1).ne')
    refine ⟨k,?_⟩
    have h : (value x:ℚ)=(n:ℚ)^2*k := by apply mul_left_cancel₀ hp; linear_combination -ee
    exact_mod_cast h
  · intro r i; obtain ⟨s,hs',t,ht',b,c,hb,hc,_,hD,hL⟩ := F r
    have hp := Nat.dvd_of_mem_primeFactors i.property
    have hp2 : i.val≠2 := by intro he; rw [he] at hp; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp)
    exact maximal hp hp2 hn h₀ hs' ht' eL hb hc hD hL
theorem geometric (hn : Squarefree n) (h2 : n%8=3) (hodd : Odd n)
    {A B C₀ : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B) (hC : IsInv C₀)
    {u : Q} (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (hu0 : u≠0) (nC : Quaternion.normSq u*2=(normI C₀:ℚ)) (ec : image hv C₀=line u*Ja v v)
    (U : (i : P n) → LocalBasis i.val (plusI B A)) (V : (i : P n) → LocalBasis i.val (minusI B A C₀)) :
    ∃ z : (i : P n) → ZMod i.val, (∀ i, z i^2=parameter U V i) ∧
      ∃ E : ↥n.divisors ≃ (P n → Bool), ∀ r, (gluing hv u A B C₀ r).map (packet U V)=linePacket (TunnellAllRamifiedLines.signed z (E r)) := by
  obtain ⟨hi,hD,hN,hmax⟩ := properties hv hn h2 hodd hA hB hC hu hu0 nC ec
  exact TunnellIntegralPacket.trace U V hn h2 (isInv_mul hn h2 hB (isInv_conjugate hn h2 hA))
    (isInv_mul hn h2 (isInv_mul hn h2 (isInv_conjugate hn h2 hB) hC) (isInv_conjugate hn h2 hA)) hodd _ hi hD hN hmax
end
end TunnellGeometricPacket
end

/- TunnellGeometricCoefficient -/
section
namespace TunnellGeometricCoefficient
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellEmbeddedIdeals
open TunnellIdealHNF TunnellPairComponents TunnellIdealGluings TunnellBinaryPairModel TunnellFrameNorm
open TunnellGlueIsometry TunnellClassThetaCount TunnellRamifiedSwitch TunnellFilteredGlue TunnellGlueMaximal TunnellRamifiedClasses
open TunnellGlueNorms TunnellIntegralPacket TunnellGeometricPacket TunnellTwoProjection TunnellReferenceGenus
open TunnellToric
noncomputable section
def HShell (n m : ℕ) (s t : Triple) := {q : Q // q∈O ∧ admits n s t q ∧ Quaternion.normSq q=(m:ℚ)}
/-- The number of Lipschitz quaternions of norm m satisfying the gluing condition from s to t. -/
def geom (n m : ℕ) (t s : Triple) : ℕ := Nat.card (HShell n m s t)
variable {M : Type*} [AddCommGroup M]
def SubShell (n m : ℕ) (X : AddSubgroup M) (V : M→ℤ) := {x:M // x∈X ∧ V x=(n:ℤ)^2*m}
lemma shell_bij (n m : ℕ) (hd : n≠0) (N : ℚ) (hN : N≠0)
    (e : M→+ Q) (hi : Function.Injective e) (V : M→ℤ) (hn : ∀ x, Quaternion.normSq (e x)=N*(V x:ℚ)) {s t : Triple}
    {D L : Lattice} (eL : e.range.toIntSubmodule=L) {b c : Q} (hb : b≠0) (hc : c≠0)
    (hnr : Quaternion.normSq b*Quaternion.normSq c=N) (hD : D=transport b c O) (hL : L=transport b c (pairL s t)) :
    Nonempty (SubShell n m (numerator n e D) V ≃ HShell n m s t) := by
  classical
  have hd' : (n:ℚ)^2≠0 := pow_ne_zero _ (by exact_mod_cast hd)
  have same {x : M} {q:Q} (eq : (n:Q)*action b c q=e x) : V x=(n:ℤ)^2*m ↔ Quaternion.normSq q=(m:ℚ) := by
    have he := congrArg Quaternion.normSq eq
    have hdQ : Quaternion.normSq (n:Q)=(n:ℚ)^2 := by simpa only [Quaternion.coe_natCast] using Quaternion.normSq_coe (n:ℚ)
    rw [map_mul,act_norm b c _ hnr,hdQ,hn] at he
    have e' : (n:ℚ)^2*Quaternion.normSq q=(V x:ℚ) := by apply mul_left_cancel₀ hN; linear_combination he
    constructor
    · intro h; rw [h] at e'; push_cast at e'; exact mul_left_cancel₀ hd' e'
    · intro h; rw [h] at e'; exact_mod_cast e'.symm
  have F (x : SubShell n m (numerator n e D) V) : ∃ q : HShell n m s t, (n:Q)*action b c q.val=e x.val := by
    obtain ⟨w,hw,ew⟩ := (mem_num n e D x.val).mp x.property.1
    obtain ⟨y,hy,rfl⟩ := mem_transport.mp (hD ▸ hw)
    have hz : (n:Q)*action b c y∈L := ew ▸ (eL ▸ (show e x.val∈e.range.toIntSubmodule from ⟨x.val,rfl⟩))
    rw [hL,action_nat,action_mem hb hc] at hz
    exact ⟨⟨y,hy,(admits_mem ..).mpr hz,(same ew).mp x.property.2⟩,ew⟩
  choose f hf using F
  have fi : Function.Injective f := by
    intro x y he; apply Subtype.ext; apply hi; rw [←hf x,←hf y,he]
  have fs : Function.Surjective f := by
    intro q
    have hq : (n:Q)*action b c q.val∈L := by rw [hL,action_nat,action_mem hb hc]; exact (admits_mem ..).mp q.property.2.1
    obtain ⟨x,ex⟩ : ∃ x, e x=(n:Q)*action b c q.val := by rw [←eL] at hq; exact hq
    have hqD : action b c q.val∈D := hD ▸ (action_mem hb hc O q.val).mpr q.property.1
    let X : SubShell n m (numerator n e D) V := ⟨x,(mem_num n e D x).mpr ⟨_,hqD,ex.symm⟩,(same ex.symm).mpr q.property.2.2⟩
    refine ⟨X,Subtype.ext (action_inj hb hc (mul_left_cancel₀ (nat_nonzero hd) ((hf X).trans ex)))⟩
  exact ⟨Equiv.ofBijective f ⟨fi,fs⟩⟩
theorem coeff {n m : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
    {A B C₀ : Ideal (R n)} (hA : IsInv A) (hB : IsInv B) (hC : IsInv C₀) {u : Q} (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (hu0 : u≠0) (nC : Quaternion.normSq u*2=(normI C₀:ℚ)) (ec : image hv C₀=line u*Ja v v) (r : ↥n.divisors) :
    let hA' := isInv_mul hn h2 hA (ram_inv hn h2 r.property)
    let hB' := isInv_mul hn h2 hB (ram_inv hn h2 r.property)
    Nat.card (SubShell n m (gluing hv u A B C₀ r) value)=geom n m (TunnellGlueIsometry.rep hv hn h2 hB').val (TunnellGlueIsometry.rep hv hn h2 hA').val := by
  classical
  obtain ⟨hr,h₀⟩ := Nat.mem_divisors.mp r.property
  obtain ⟨b,c,hb,hc,hNr,hD,hL⟩ := frames hv hn h2 hA hB (Nat.pos_of_dvd_of_pos hr (by omega)) hr
  have hi := injective hv hn (by omega) hu hu0 (plusI B A) (minusI B A C₀)
  have N : (normI B:ℚ)*normI A≠0 := mul_ne_zero (by exact_mod_cast (normI_positive (by omega) B hB.1).ne') (by exact_mod_cast (normI_positive (by omega) A hA.1).ne')
  obtain ⟨E⟩ := shell_bij n m (by omega) _ N _ hi _ (eval_norm hv hn h2 hA hB hC hu hu0 nC ec) (range_eq hv hn h2 hu hu0 ec B A) hb hc hNr hD hL
  exact Nat.card_congr E
end
end TunnellGeometricCoefficient
end

/- TunnellRamifiedFrameFiber -/
section
namespace TunnellRamifiedFrameFiber
open TunnellIdealHNF TunnellToricClass TunnellToric TunnellShell TunnellRamifiedClasses TunnellProperClassGroup
open TunnellPrincipalGenus TunnellSwitchComponents TunnellBinaryPairModel TunnellClassThetaCount
noncomputable section
variable {G : Type*} [CommGroup G]
def pairMap (C : G) (a : G×G) := (a.2/a.1,C/(a.1*a.2))
def pairFiber (C : G) (a : G×G) :
    (powMonoidHom (α:=G) 2).ker ≃ {b : G×G // pairMap C b=pairMap C a} := by
  let f (k : (powMonoidHom (α:=G) 2).ker) := (a.1*k.val,a.2*k.val)
  have h (k : (powMonoidHom (α:=G) 2).ker) : pairMap C (f k)=pairMap C a := by
    have hh : k.val^2=1 := k.property
    apply Prod.ext
    · change (a.2*k.val)/(a.1*k.val)=a.2/a.1; simp
    · change C/((a.1*k.val)*(a.2*k.val))=C/(a.1*a.2)
      rw [show (a.1*k.val)*(a.2*k.val)=(a.1*a.2)*k.val^2 by rw [pow_two]; ac_rfl,hh,mul_one]
  refine Equiv.ofBijective (fun k => ⟨f k,h k⟩) ⟨?_,?_⟩
  · intro k l e
    exact Subtype.ext (mul_left_cancel (congrArg (fun x : {b : G×G // _} => x.val.1) e))
  · rintro ⟨b,e⟩
    have e₁ := congrArg Prod.fst e; have e₂ := congrArg Prod.snd e
    change b.2/b.1=a.2/a.1 at e₁
    change C/(b.1*b.2)=C/(a.1*a.2) at e₂
    have hb : b.1*b.2=a.1*a.2 := div_right_inj.mp e₂
    let k := b.1/a.1
    have h₁ : a.1*k=b.1 := by simp [k]
    have h₂ : a.2*k=b.2 := by
      change a.2*(b.1/a.1)=b.2
      calc _=(a.2/a.1)*b.1 := by simp only [div_eq_mul_inv]; ac_rfl
           _=_ := by rw [←e₁,div_mul_cancel]
    have hk : k^2=1 := by
      apply mul_left_cancel (a:=a.1*a.2)
      calc (a.1*a.2)*k^2=(a.1*k)*(a.2*k) := by rw [pow_two]; ac_rfl
           _=_ := by rw [h₁,h₂,hb,mul_one]
    exact ⟨⟨k,hk⟩,Subtype.ext (Prod.ext h₁ h₂)⟩
variable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
/-- The class of a ramified ideal, as an element of order at most two. -/
def ramK (a : ↥n.divisors) : letI := group hn h2 hv
    (powMonoidHom (α:=ProperIdealClass v) 2).ker := by
  letI := group hn h2 hv
  refine ⟨cls hn h2 hv (ram_inv hn h2 a.property),?_⟩
  have h := ram_square hn h2 a.property
  change (cls hn h2 hv (ram_inv hn h2 a.property))^2=1
  rw [pow_two]
  change mul hn h2 hv _ _=one hn h2 hv
  have hne : (a.val:R n)≠0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors a.property).ne'
  rw [cls_mul]; exact (cls_congr hn h2 hv h).trans (cls_principal hn h2 hv hne (isInv_principal hn h2 hne))
open scoped Classical in
/-- Every class of order at most two is the class of exactly two ramified ideals. -/
theorem ram_fibers : letI := group hn h2 hv
    letI := TunnellFullClassTheta.classFintype hn h2 hv
    ∀ k : (powMonoidHom (α:=ProperIdealClass v) 2).ker,
      (Finset.univ.filter (fun a : ↥n.divisors => ramK hn h2 hv a=k)).card=2 := by
  classical
  letI := group hn h2 hv
  letI := TunnellFullClassTheta.classFintype hn h2 hv
  let K := (powMonoidHom (α:=ProperIdealClass v) 2).ker
  let c (k : K) := (Finset.univ.filter (fun a : ↥n.divisors => ramK hn h2 hv a=k)).card
  have hge (k : K) : 2≤c k := by
    obtain ⟨kc,hk⟩ := k
    have hk' : kc*kc=1 := by simpa only [powMonoidHom_apply,pow_two] using MonoidHom.mem_ker.mp hk
    obtain ⟨a,ha,e⟩ := ram_classes_cover hn h2 hv kc (eq_inv_of_mul_eq_one_left hk').symm
    have hd := Nat.dvd_of_mem_divisors ha
    have hb : n/a∈n.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,hn.ne_zero⟩
    have hprod : n=a*(n/a) := (Nat.mul_div_cancel' hd).symm
    have hne : (⟨a,ha⟩ : ↥n.divisors)≠⟨n/a,hb⟩ := by
      intro h
      have h' : a=n/a := congrArg Subtype.val h
      rw [←h'] at hprod
      exact TunnellPrincipalGenus.not_self_complement hn h2 hprod
    have e₁ : ramK hn h2 hv ⟨a,ha⟩=⟨kc,hk⟩ := Subtype.ext e.symm
    have e₂ : ramK hn h2 hv ⟨n/a,hb⟩=⟨kc,hk⟩ := Subtype.ext ((ram_complement hn h2 hv ha hb hprod).symm.trans e.symm)
    calc 2=({⟨a,ha⟩,⟨n/a,hb⟩} : Finset ↥n.divisors).card := (Finset.card_pair hne).symm
         _≤_ := Finset.card_le_card (by
           intro x hx
           rcases Finset.mem_insert.mp hx with rfl|hx
           · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e₁⟩
           · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e₂⟩)
  have htot : ∑ k : K, c k=∑ _k : K, 2 := by
    have h1 : ∑ k : K, c k=Fintype.card ↥n.divisors := by
      rw [←Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise (f:=ramK hn h2 hv) (fun _ _ => Finset.mem_univ _)).symm
    rw [h1,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_coe,TunnellPrincipalGenus.divisor_card hn,
      ←(TunnellPrincipalGenus.principal_genus hn h2 hv).2,Nat.card_eq_fintype_card,mul_comm]
  intro k
  exact ((Finset.sum_eq_sum_iff_of_le (fun k _ => hge k)).mp htot.symm k (Finset.mem_univ _)).symm
open scoped Classical in
/-- Summing over the divisors of n counts every class of order at most two twice. -/
theorem ram_sum {β : Type*} [AddCommMonoid β] : letI := group hn h2 hv
    letI := TunnellFullClassTheta.classFintype hn h2 hv
    ∀ g : (powMonoidHom (α:=ProperIdealClass v) 2).ker → β,
      ∑ a : ↥n.divisors, g (ramK hn h2 hv a)=2 • ∑ k, g k := by
  classical
  letI := group hn h2 hv
  letI := TunnellFullClassTheta.classFintype hn h2 hv
  intro g
  rw [←Finset.sum_fiberwise (s:=Finset.univ) (g:=ramK hn h2 hv) (f:=fun a => g (ramK hn h2 hv a)),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_congr rfl (fun a ha => congrArg g (Finset.mem_filter.mp ha).2),Finset.sum_const,ram_fibers hn h2 hv k]
theorem classes {A B C : Ideal (R n)} (hA : IsInv A) (hB : IsInv B) (hC : IsInv C) : letI := group hn h2 hv
    pairMap (cls hn h2 hv hC) (cls hn h2 hv hA,cls hn h2 hv hB)=
      (cls hn h2 hv (isInv_mul hn h2 hB (isInv_conjugate hn h2 hA)),cls hn h2 hv (isInv_mul hn h2 (isInv_mul hn h2 (isInv_conjugate hn h2 hB) hC) (isInv_conjugate hn h2 hA))) := by
  letI := group hn h2 hv
  have hm {I J : Ideal (R n)} (hI : IsInv I) (hJ : IsInv J) : cls hn h2 hv hI*cls hn h2 hv hJ=cls hn h2 hv (isInv_mul hn h2 hI hJ) := cls_mul hn h2 hv hI hJ
  apply Prod.ext
  · change cls hn h2 hv hB/cls hn h2 hv hA=_
    rw [div_eq_mul_inv,inv_cls,hm]
  · change cls hn h2 hv hC/(cls hn h2 hv hA*cls hn h2 hv hB)=_
    rw [div_eq_mul_inv,mul_inv_rev,inv_cls,inv_cls]
    calc _=(cls hn h2 hv (isInv_conjugate hn h2 hB)*cls hn h2 hv hC)*cls hn h2 hv (isInv_conjugate hn h2 hA) := by ac_rfl
         _=_ := by rw [hm,hm]
end
end TunnellRamifiedFrameFiber
end

/- TunnellLineCoefficient -/
section
namespace TunnellLineCoefficient
open TunnellIdealHNF TunnellIdealFormBasis TunnellOddGlueCoordinates TunnellRamifiedLines TunnellGluePacket TunnellIntegralPacket
open TunnellGeometricPacket TunnellGeometricCoefficient TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal
open TunnellBinaryPairModel TunnellClassThetaCount TunnellEmbeddedIdeals TunnellRamifiedClasses TunnellGlueIsometry
open TunnellRamifiedFrameFiber TunnellToric TunnellProperClassGroup TunnellReferenceGenus TunnellAllRamifiedLines
open scoped Classical
noncomputable section
variable {n : ℕ} {I J : Ideal (R n)}
private instance prime (i : P n) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
variable (U : (i : P n) → LocalBasis i.val I) (V : (i : P n) → LocalBasis i.val J)
def lineShell (m : ℕ) (r : (i : P n) → ZMod i.val) :=
  {x : I×J // good U V x ∧ packet U V x∈linePacket r ∧ value x=(n:ℤ)^2*m}
lemma recovered (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I) (hJ : IsInv J) (hodd : Odd n)
    (X : AddSubgroup (I×J)) (hD : ∀ y : I×J, (n:ℤ) • y∈X) (hN : ∀ x∈X, (n:ℤ)^2∣value x)
    (r : (i : P n) → ZMod i.val) (he : X.map (packet U V)=linePacket r) (x : I×J) :
    x∈X ↔ good U V x ∧ packet U V x∈linePacket r := by
  have hgood x hx := valid U V hn h2 hI hJ hodd X hD hN (x:=x) hx
  constructor
  · intro hx; exact ⟨hgood x hx,he ▸ (show packet U V x∈X.map (packet U V) from ⟨x,hx,rfl⟩)⟩
  · rintro ⟨hg,hx⟩; rw [←he] at hx
    obtain ⟨y,hy,ey⟩ := hx
    have hδ (i : P n) := Nat.dvd_of_mem_primeFactors i.property
    have H (i : P n) := congrFun ey i
    obtain ⟨u,eu⟩ := ideal_dvd hn (by omega) hI.1 (x:=x.1-y.1) (fun i => (no_coordinate (hδ i) (U i) (admissible_sub _ (hg i).1 (hgood y hy i).1)).mp (by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst (H i)).symm))
    obtain ⟨v,ev⟩ := ideal_dvd hn (by omega) hJ.1 (x:=x.2-y.2) (fun i => (no_coordinate (hδ i) (V i) (admissible_sub _ (hg i).2 (hgood y hy i).2)).mp (by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.snd (H i)).symm))
    have e : x-y=(n:ℤ) • (u,v) := Prod.ext eu ev
    have hxy : x-y∈X := e ▸ hD (u,v)
    simpa only [sub_add_cancel] using X.add_mem hxy hy
variable {v : Triple} (hv : v∈shell n)
lemma rep_cls (hn : Squarefree n) (h2 : n%8=3) {I : Ideal (R n)} (hI : IsInv I) :
    TunnellGlueIsometry.rep hv hn h2 hI=idealEquiv hn h2 hv (cls hn h2 hv hI) := rfl
set_option maxHeartbeats 4000000 in
/-- The lines of the traced theta against the quaternion counts: every element of the fibre of the pair map
is met by two of the 2^t root lines. -/
theorem odd_coefficient {m : ℕ} (hn : Squarefree n) (h2 : n%8=3)
    {A B C₀ : Ideal (R n)} (hA : IsInv A) (hB : IsInv B) (hC : IsInv C₀) {u : Q} (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (hu0 : u≠0) (nC : Quaternion.normSq u*2=(normI C₀:ℚ)) (ec : image hv C₀=line u*Ja v v)
    (U : (i : P n) → LocalBasis i.val (plusI B A)) (V : (i : P n) → LocalBasis i.val (minusI B A C₀)) :
    letI := group hn h2 hv
    letI := TunnellFullClassTheta.classFintype hn h2 hv
    let a := (cls hn h2 hv hA,cls hn h2 hv hB)
    let C := cls hn h2 hv hC
    ∃ z : (i : P n) → ZMod i.val, (∀ i, z i^2=parameter U V i) ∧
      ∑ e : P n→Bool, Nat.card (lineShell U V m (TunnellAllRamifiedLines.signed z e)) =
      2*∑ q : {b : ProperIdealClass v×ProperIdealClass v // pairMap C b=pairMap C a},
        geom n m (idealEquiv hn h2 hv q.val.2).val (idealEquiv hn h2 hv q.val.1).val := by
  classical
  letI := group hn h2 hv
  letI := TunnellFullClassTheta.classFintype hn h2 hv
  let a := (cls hn h2 hv hA,cls hn h2 hv hB)
  let C := cls hn h2 hv hC
  let X := gluing hv u A B C₀
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  obtain ⟨_,hD,hN,_⟩ := properties hv hn h2 hodd hA hB hC hu hu0 nC ec
  obtain ⟨z,hz,E,he⟩ := geometric hv hn h2 hodd hA hB hC hu hu0 nC ec U V
  have hI : IsInv (plusI B A) := isInv_mul hn h2 hB (isInv_conjugate hn h2 hA)
  have hJ : IsInv (minusI B A C₀) := isInv_mul hn h2 (isInv_mul hn h2 (isInv_conjugate hn h2 hB) hC) (isInv_conjugate hn h2 hA)
  have hm' (r : ↥n.divisors) := recovered U V hn h2 hI hJ hodd (X r) (hD r) (hN r) _ (he r)
  let f (e : P n→Bool) := Nat.card (lineShell U V m (TunnellAllRamifiedLines.signed z e))
  let g (q : {b : ProperIdealClass v×ProperIdealClass v // pairMap C b=pairMap C a}) := geom n m (idealEquiv hn h2 hv q.val.2).val (idealEquiv hn h2 hv q.val.1).val
  refine ⟨z,hz,?_⟩; change ∑ e, f e=2*∑ q, g q
  have hr (r : ↥n.divisors) : f (E r)=g (pairFiber C a (ramK hn h2 hv r)) := by
    have eq : f (E r)=Nat.card (SubShell n m (X r) value) := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro x; change (good U V x ∧ _ ∧ _) ↔ _ ∧ _
      rw [hm' r x]; exact and_assoc.symm
    rw [eq,show Nat.card (SubShell n m (X r) value)=_ from coeff hn h2 hv hA hB hC hu hu0 nC ec r]
    change _=geom n m (idealEquiv hn h2 hv (pairFiber C a (ramK hn h2 hv r)).val.2).val (idealEquiv hn h2 hv (pairFiber C a (ramK hn h2 hv r)).val.1).val
    have ef : (pairFiber C a (ramK hn h2 hv r)).val=(cls hn h2 hv hA*cls hn h2 hv (ram_inv hn h2 r.property),cls hn h2 hv hB*cls hn h2 hv (ram_inv hn h2 r.property)) := rfl
    have hmul {I : Ideal (R n)} (hI : IsInv I) : cls hn h2 hv hI*cls hn h2 hv (ram_inv hn h2 r.property)=cls hn h2 hv (isInv_mul hn h2 hI (ram_inv hn h2 r.property)) := cls_mul hn h2 hv hI (ram_inv hn h2 r.property)
    rw [ef,rep_cls,rep_cls]; dsimp only; rw [hmul,hmul]
  rw [←E.sum_comp f,Finset.sum_congr rfl (fun r _ => hr r),ram_sum hn h2 hv (fun k => g (pairFiber C a k)),smul_eq_mul]
  congr 1
  exact (pairFiber C a).sum_comp g
end
end TunnellLineCoefficient
end

/- TunnellUniformBasis -/
section
namespace TunnellUniformBasis
open TunnellIdealHNF TunnellIdealFormBasis TunnellOddDiscriminant TunnellRamifiedLines TunnellIdealThetaExpansion TunnellGenusCharacter
noncomputable section
variable {n : ℕ}
private instance prime (i : P n) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
structure Basis (n : ℕ) (I : Ideal (R n)) where
  a : ℕ
  b : ℤ
  c : ℤ
  pos : 0<a
  cop : a.Coprime n
  det : (a:ℤ)*c-b^2=n
  basis : (ℤ×ℤ) ≃+ I
  norm : ∀ x, (basis x).val.norm=(normI I:ℤ)*quad (a:ℤ) b c x
def shear (t : ℤ) : (ℤ×ℤ) ≃+ (ℤ×ℤ) where
  toFun x := (x.1,t*x.1+x.2)
  invFun x := (x.1,x.2-t*x.1)
  left_inv x := Prod.ext rfl (by dsimp; ring)
  right_inv x := Prod.ext rfl (by dsimp; ring)
  map_add' x y := Prod.ext rfl (by dsimp; ring)
theorem exists_basis (hn : Squarefree n) (h2 : n%8=3) {I : Ideal (R n)} (hI : IsInv I) : Nonempty (Basis n I) := by
  classical
  obtain ⟨s,rfl⟩ := normal_form (by omega) hI.1
  obtain ⟨C,hC⟩ := s.divides
  let A : ℤ := s.a; let B : ℤ := s.b
  have det : A*C-B^2=n := by dsimp [A,B]; push_cast at hC; linear_combination -hC
  have hpr := bezout3 _ _ _ ((isInv_iff_prim (by omega) s hC).mp hI)
  let ε (i : P n) : ZMod i.val := if (A:ZMod i.val)=0 then 1 else 0
  obtain ⟨t,ht⟩ := selector ε
  let K : ℤ := A+2*B*t+C*(t:ℤ)^2
  let L : ℤ := B+C*t
  have hunit (i : P n) : (K:ZMod i.val)≠0 := by
    have hi := Nat.dvd_of_mem_primeFactors i.property
    have hmod : ((n:ℕ):ZMod i.val)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hi
    have he := congrArg (fun z:ℤ => (z:ZMod i.val)) det; push_cast at he
    rw [hmod] at he
    dsimp only [K]; push_cast; rw [ht]
    by_cases hA : (A:ZMod i.val)=0
    · have hB : (B:ZMod i.val)=0 := by rw [hA,zero_mul,zero_sub,neg_eq_zero] at he; exact sq_eq_zero_iff.mp he
      have hCu : (C:ZMod i.val)≠0 := by
        rintro hz; obtain ⟨u,v,w,e⟩ := hpr
        have hh := congrArg (fun z:ℤ => (z:ZMod i.val)) e
        push_cast at hh; have hA' : (s.a:ZMod i.val)=0 := by simpa only [A,Int.cast_natCast] using hA
        have hB' : (s.b:ZMod i.val)=0 := by simpa only [B,Int.cast_natCast] using hB
        simp [hA',hB',hz] at hh
      simpa [ε,hA,hB] using hCu
    · simpa [ε,hA] using hA
  have hA : 0<A := by dsimp [A]; exact_mod_cast s.pos_a
  have hn0 : (0:ℤ)<n := by omega
  have hK : 0<K := by
    by_cases ht : t=0
    · simpa [K,ht] using hA
    have hpos := mul_pos hn0 (sq_pos_of_ne_zero (by exact_mod_cast ht : (t:ℤ)≠0))
    have e : A*K=(A+B*t)^2+(n:ℤ)*(t:ℤ)^2 := by dsimp only [K]; linear_combination (t:ℤ)^2*det
    exact pos_of_mul_pos_right (e ▸ add_pos_of_nonneg_of_pos (sq_nonneg _) hpos) hA.le
  have hnat : (K.toNat:ℤ)=K := Int.toNat_of_nonneg hK.le
  have cop : K.toNat.Coprime n := by
    apply Nat.coprime_of_dvd; intro p hp ha hd
    let i : P n := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
    apply hunit i
    have e : ((K.toNat:ℤ):ZMod i.val)=0 := by
      rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).mpr ha
    rwa [hnat] at e
  refine ⟨⟨K.toNat,L,C,by omega,cop,?_,(shear t).trans (TunnellIdealFormBasis.basis s),?_⟩⟩
  · rw [hnat]; dsimp only [K,L]; linear_combination det
  · intro x; change ((TunnellIdealFormBasis.basis s) ((shear t) x)).val.norm=_
    rw [basis_norm s C hC,hnat]; congr 1
    dsimp [quad,shear,K,L,A,B]; ring
def Basis.atPrime {I : Ideal (R n)} (L : Basis n I) (i : P n) : LocalBasis i.val I where
  A := L.a
  B := L.b
  C := L.c
  det := L.det
  unit := by
    rw [Int.cast_natCast]; intro e
    have hp := (ZMod.natCast_eq_zero_iff _ _).mp e
    exact (prime i).out.not_dvd_one (L.cop ▸ Nat.dvd_gcd hp (Nat.dvd_of_mem_primeFactors i.property))
  basis := L.basis
  norm := L.norm
theorem character {I : Ideal (R n)} (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I) (L : Basis n I) (i : P n) :
    charI (p:=i.val) hn h2 hI=quadraticChar (ZMod i.val) (L.a:ZMod i.val) := by
  let x := L.basis (1,0)
  have he : (valence x:ℤ)=L.a := by
    simpa [x,Basis.atPrime,quad] using TunnellIntegralPacket.chart_value hn h2 hI (L.atPrime i) x
  have hx : (valence x:ZMod i.val)=L.a := by exact_mod_cast congrArg (fun z:ℤ => (z:ZMod i.val)) he
  have hu : (L.a:ZMod i.val)≠0 := by simpa [Basis.atPrime] using (L.atPrime i).unit
  exact (charI_eq hn h2 (Nat.dvd_of_mem_primeFactors i.property) hI x (hx ▸ hu)).trans (congrArg _ hx)
end
end TunnellUniformBasis
end

/- TunnellTraceChoices -/
section
namespace TunnellTraceChoices
open TunnellIdealHNF TunnellIdealFormBasis TunnellRamifiedLines TunnellGluePacket TunnellIntegralPacket TunnellLineCoefficient
open TunnellAllRamifiedLines TunnellUniformBasis TunnellGeometricPacket TunnellGeometricCoefficient TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal
open TunnellBinaryPairModel TunnellClassThetaCount TunnellEmbeddedIdeals TunnellRamifiedClasses TunnellGlueIsometry
open TunnellRamifiedFrameFiber TunnellToric TunnellProperClassGroup TunnellGenusMap TunnellPrincipalGenus
open scoped Classical
noncomputable section
variable {n : ℕ}
private instance prime (i : P n) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
def Roots (t : (i : P n) → ZMod i.val) := {z : (i : P n) → ZMod i.val // ∀ i, z i^2=t i}
instance root_fintype (t : (i : P n) → ZMod i.val) : Fintype (Roots t) := inferInstanceAs (Fintype (Subtype _))
def signs (hd : Odd n) (t : (i : P n) → ZMod i.val) (ht : ∀ i, t i≠0) {z : (i : P n) → ZMod i.val} (hz : ∀ i, z i^2=t i) :
    (P n → Bool) ≃ Roots t := by
  classical
  let f (e : P n→Bool) : Roots t := ⟨signed z e,by intro i; dsimp [signed]; split <;> simp [hz]⟩
  have hne (i : P n) : -(z i)≠z i := by
    intro he
    have hh : (2:ZMod i.val)*z i=0 := by rw [two_mul,add_eq_zero_iff_eq_neg]; exact he.symm
    rcases mul_eq_zero.mp hh with h|h
    · have e := (Nat.prime_dvd_prime_iff_eq (prime i).out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)
      have H := Nat.dvd_of_mem_primeFactors i.property; rw [e] at H; exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr H)
    · apply ht i; rw [←hz i,h,zero_pow (by decide)]
  apply Equiv.ofBijective f
  constructor
  · intro a b he; funext i
    have h := congrArg (fun w : Roots t => w.val i) he
    change (if a i then -(z i) else z i)=(if b i then -(z i) else z i) at h
    have hh := hne i
    cases ha : a i <;> cases hb : b i <;> simp [ha,hb] at h ⊢ <;> first | exact hh h | exact hh h.symm
  · intro w
    let e (i : P n) := decide (w.val i≠z i)
    refine ⟨e,Subtype.ext (funext fun i => ?_)⟩
    have H := sq_eq_sq_iff_eq_or_eq_neg.mp ((w.property i).trans (hz i).symm)
    rcases H with H|H <;> simp [f,signed,e,H,hne i]
variable {I J : Ideal (R n)}
def weight (U : (i : P n) → LocalBasis i.val I) (V : (i : P n) → LocalBasis i.val J) (m : ℕ) :=
  ∑ r : Roots (parameter U V), Nat.card (lineShell U V m r.val)
lemma weight_eq (hd : Odd n) (U : (i : P n) → LocalBasis i.val I) (V : (i : P n) → LocalBasis i.val J)
    (m : ℕ) {z : (i : P n) → ZMod i.val} (hz : ∀ i, z i^2=parameter U V i) :
    weight U V m=∑ e:P n→Bool, Nat.card (lineShell U V m (signed z e)) := by
  have ht (i : P n) : parameter U V i≠0 := by
    have hu : (2:ZMod i.val)≠0 := by
      intro h; have e := (Nat.prime_dvd_prime_iff_eq (prime i).out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)
      have H := Nat.dvd_of_mem_primeFactors i.property; rw [e] at H; exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr H)
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by simpa only [show (8:ZMod i.val)=2^3 by norm_num] using pow_ne_zero 3 hu)) (V i).unit) (U i).unit
  exact ((signs hd _ ht hz).sum_comp (fun r => Nat.card (lineShell U V m r.val))).symm
lemma inv_sign (u : ℤˣ) : u⁻¹=u := by apply inv_eq_of_mul_eq_one_right; simpa only [←pow_two] using units_sq u
variable (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
lemma compatible {C : ProperIdealClass v}
    (eC : ∀ i : P n, ((genus hn h2 hv C i:ℤˣ):ℤ)=quadraticChar (ZMod i.val) (-2))
    (hI : IsInv I) (hJ : IsInv J) (U : TunnellUniformBasis.Basis n I) (V : TunnellUniformBasis.Basis n J) :
    letI := group hn h2 hv
    Nonempty (Roots (parameter U.atPrime V.atPrime)) → ∃ a : ProperIdealClass v×ProperIdealClass v,
      pairMap C a=(cls hn h2 hv hI,cls hn h2 hv hJ) := by
  letI := group hn h2 hv
  let s := cls hn h2 hv hI; let t := cls hn h2 hv hJ
  let Γ := genus hn h2 hv
  rintro ⟨r⟩
  have hγ : Γ (C/(s*t))=1 := by
    funext i; apply Units.ext
    have hp := Nat.dvd_of_mem_primeFactors i.property
    have hodd : i.val≠2 := by intro e; rw [e] at hp; omega
    let A := ((U.atPrime i).A:ZMod i.val); let D := ((V.atPrime i).A:ZMod i.val)
    have pp := TunnellOddDiscriminant.plane_parameter hn hp hodd (U.atPrime i).unit (V.atPrime i).unit
    have ec := pp.2.2.1
    change quadraticChar (ZMod i.val) (parameter U.atPrime V.atPrime i)=_ at ec
    have hr : IsSquare (parameter U.atPrime V.atPrime i) := ⟨r.val i,by rw [←r.property i,pow_two]⟩
    have et : quadraticChar (ZMod i.val) (parameter U.atPrime V.atPrime i)=1 := (quadraticChar_one_iff_isSquare pp.2.1).mpr hr
    rw [et] at ec
    have hU := TunnellUniformBasis.character hn h2 hI U i; have hV := TunnellUniformBasis.character hn h2 hJ V i
    have hU' : ((Γ s i:ℤˣ):ℤ)=quadraticChar (ZMod i.val) ((U.atPrime i).A:ZMod i.val) := (genus_eval hn h2 hv hI i).trans (by simpa [TunnellUniformBasis.Basis.atPrime] using hU)
    have hV' : ((Γ t i:ℤˣ):ℤ)=quadraticChar (ZMod i.val) ((V.atPrime i).A:ZMod i.val) := (genus_eval hn h2 hv hJ i).trans (by simpa [TunnellUniformBasis.Basis.atPrime] using hV)
    rw [←eC i,←hU',←hV'] at ec
    change ((Γ (C/(s*t)) i:ℤˣ):ℤ)=1
    rw [map_div,map_mul,Pi.div_apply,Pi.mul_apply,div_eq_mul_inv,inv_sign,Units.val_mul,Units.val_mul]; linear_combination -ec
  have he : C/(s*t)∈(powMonoidHom (α:=ProperIdealClass v) 2).range := (principal_genus hn h2 hv).1 ▸ hγ
  obtain ⟨a,ha⟩ := he; change a^2=C/(s*t) at ha
  refine ⟨(a,s*a),Prod.ext ?_ ?_⟩
  · change s*a/a=s; simp
  · change C/(a*(s*a))=t
    apply (div_eq_iff_eq_mul).mpr
    calc C=(C/(s*t))*(s*t) := (div_mul_cancel ..).symm
         _=t*(a*(s*a)) := by rw [←ha,pow_two]; ac_rfl
end
end TunnellTraceChoices
end

/- TunnellOddTraceHeight -/
section
open TunnellIdealHNF TunnellIdealFormBasis TunnellRamifiedLines TunnellIntegralPacket TunnellLineCoefficient
open TunnellTraceChoices TunnellUniformBasis TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal
open TunnellBinaryPairModel TunnellClassThetaCount TunnellEmbeddedIdeals TunnellRamifiedFrameFiber TunnellGeometricCoefficient
open TunnellToric TunnellProperClassGroup TunnellClassThetaExpansion TunnellIntertwinerTheta TunnellGlueIsometry TunnellReferenceGenus
open scoped Classical UpperHalfPlane
noncomputable section
namespace TunnellOddTraceHeight
variable {n : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n)
structure Data (n : ℕ) where
  I : Ideal (TunnellIdealHNF.R n)
  J : Ideal (TunnellIdealHNF.R n)
  hI : IsInv I
  hJ : IsInv J
  U : TunnellUniformBasis.Basis n I
  V : TunnellUniformBasis.Basis n J
set_option maxHeartbeats 4000000 in
lemma per_class (a : (ProperIdealClass v)×(ProperIdealClass v)) {C₀ : Ideal (TunnellIdealHNF.R n)} (hC : IsInv C₀) {u : Q} (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (hu0 : u≠0) (nC : Quaternion.normSq u*2=(normI C₀:ℚ)) (ec : image hv C₀=line u*Ja v v)
    (eC : ∀ i : P n, letI : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
      ((TunnellGenusMap.genus hn h2 hv (cls hn h2 hv hC) i:ℤˣ):ℤ)=quadraticChar (ZMod i.val) (-2)) :
    letI := group hn h2 hv
    letI := TunnellFullClassTheta.classFintype hn h2 hv
    ∃ D : Data n, (cls hn h2 hv D.hI,cls hn h2 hv D.hJ)=a ∧
      ∀ m : ℕ, weight D.U.atPrime D.V.atPrime m=
        2*∑ q : {b : (ProperIdealClass v)×(ProperIdealClass v) // pairMap (cls hn h2 hv hC) b=a},
          geom n m (idealEquiv hn h2 hv q.val.2).val (idealEquiv hn h2 hv q.val.1).val := by
  classical
  letI := group hn h2 hv
  letI := TunnellFullClassTheta.classFintype hn h2 hv
  let C := cls hn h2 hv hC
  by_cases H : ∃ b : (ProperIdealClass v)×(ProperIdealClass v), pairMap C b=a
  · obtain ⟨⟨s,t⟩,rfl⟩ := H
    obtain ⟨A,hA,rfl⟩ := TunnellProperClassGroup.exists_rep hn h2 hv s
    obtain ⟨B,hB,rfl⟩ := TunnellProperClassGroup.exists_rep hn h2 hv t
    have hI : IsInv (plusI B A) := isInv_mul hn h2 hB (isInv_conjugate hn h2 hA)
    have hJ : IsInv (minusI B A C₀) := isInv_mul hn h2 (isInv_mul hn h2 (isInv_conjugate hn h2 hB) hC) (isInv_conjugate hn h2 hA)
    obtain ⟨U⟩ := TunnellUniformBasis.exists_basis hn h2 hI
    obtain ⟨V⟩ := TunnellUniformBasis.exists_basis hn h2 hJ
    refine ⟨⟨_,_,hI,hJ,U,V⟩,(classes hn h2 hv hA hB hC).symm,?_⟩
    intro m
    obtain ⟨z,hz,he⟩ := odd_coefficient hv (m:=m) hn h2 hA hB hC hu hu0 nC ec U.atPrime V.atPrime
    exact (weight_eq (Nat.odd_iff.mpr (by omega)) U.atPrime V.atPrime m hz).trans he
  · obtain ⟨I,hI,eI⟩ := TunnellProperClassGroup.exists_rep hn h2 hv a.1
    obtain ⟨J,hJ,eJ⟩ := TunnellProperClassGroup.exists_rep hn h2 hv a.2
    obtain ⟨U⟩ := TunnellUniformBasis.exists_basis hn h2 hI
    obtain ⟨V⟩ := TunnellUniformBasis.exists_basis hn h2 hJ
    have hE : IsEmpty (Roots (parameter U.atPrime V.atPrime)) := ⟨fun r => H (by
      obtain ⟨b,hb⟩ := compatible hn h2 hv eC hI hJ U V ⟨r⟩
      exact ⟨b,hb.trans (Prod.ext eI eJ)⟩)⟩
    have hF : IsEmpty {b : (ProperIdealClass v)×(ProperIdealClass v) // pairMap C b=a} := ⟨fun x => H ⟨x.val,x.property⟩⟩
    refine ⟨⟨I,J,hI,hJ,U,V⟩,Prod.ext eI eJ,fun m => ?_⟩
    change weight U.atPrime V.atPrime m=2*∑ q : {b : (ProperIdealClass v)×(ProperIdealClass v) // pairMap C b=a}, _
    simp [TunnellTraceChoices.weight]
lemma theta_class {I : Ideal (TunnellIdealHNF.R n)} (hI : IsInv I) (z : ℂ) :
    thetaI I z=jtheta v (idealEquiv hn h2 hv (cls hn h2 hv hI)).val z := by
  classical
  obtain ⟨a,ha,h0,e⟩ := representative_frame hn h2 hv ⟨image hv I,image_isIdeal hn h2 hv I hI⟩
  exact frame_theta hn h2 hv (Finset.mem_filter.mp (TunnellGlueIsometry.rep hv hn h2 hI).property).1 hI ha h0 e z
set_option maxHeartbeats 4000000 in
/-- One pair of ideals for every pair of classes: the class thetas multiply out, and the weights add up to
twice the count of glue quaternions over all pairs of oriented representatives. -/
theorem total :
    letI := group hn h2 hv
    letI := TunnellFullClassTheta.classFintype hn h2 hv
    ∃ D : (ProperIdealClass v)×(ProperIdealClass v) → Data n,
      (∀ z w : ℍ, TunnellFullClassTheta.full hn h2 hv z*TunnellFullClassTheta.full hn h2 hv w=
        ∑ a, thetaI (D a).I z*thetaI (D a).J w) ∧
      ∀ m : ℕ, (∑ a : (ProperIdealClass v)×(ProperIdealClass v), weight (D a).U.atPrime (D a).V.atPrime m) =
        2*∑ s : ↥(representatives n), ∑ t : ↥(representatives n), geom n m s.val t.val := by
  classical
  letI := group hn h2 hv
  letI := TunnellFullClassTheta.classFintype hn h2 hv
  let E := idealEquiv hn h2 hv
  obtain ⟨C₀,hC,u,hu0,hu,nC,ec,eC⟩ := reference_frame hn h2 hv
  choose D hD hcoef using fun a : (ProperIdealClass v)×(ProperIdealClass v) => per_class hn h2 hv a hC hu hu0 nC ec eC
  refine ⟨D,?_,?_⟩
  · intro z w
    have h (a : (ProperIdealClass v)×(ProperIdealClass v)) : thetaI (D a).I z*thetaI (D a).J w=jtheta v (E a.1).val z*jtheta v (E a.2).val w := by
      rw [theta_class hn h2 hv (D a).hI,theta_class hn h2 hv (D a).hJ]
      have h := hD a; rw [show cls hn h2 hv (D a).hI=a.1 from congrArg Prod.fst h,show cls hn h2 hv (D a).hJ=a.2 from congrArg Prod.snd h]
    simp_rw [h]; rw [full_by_embeddings hn h2 hv z,full_by_embeddings hn h2 hv w,←E.sum_comp (fun s => jtheta v s.val z),
      ←E.sum_comp (fun s => jtheta v s.val w),Fintype.sum_prod_type,Finset.sum_mul]
    simp only [Finset.mul_sum]
  · intro m
    let f (a : (ProperIdealClass v)×(ProperIdealClass v)) := geom n m (E a.2).val (E a.1).val
    let W := pairMap (cls hn h2 hv hC)
    have he : ∑ a : (ProperIdealClass v)×(ProperIdealClass v), weight (D a).U.atPrime (D a).V.atPrime m=2*∑ a : (ProperIdealClass v)×(ProperIdealClass v), f a := by
      simp_rw [fun a => hcoef a m]
      rw [←Finset.mul_sum]
      have H := (Equiv.sigmaFiberEquiv W).sum_comp f
      rw [Fintype.sum_sigma] at H
      rw [←H]; rfl
    rw [he,Fintype.sum_prod_type]
    congr 1
    change (∑ a : (ProperIdealClass v), ∑ b : (ProperIdealClass v), geom n m (E b).val (E a).val)=_
    rw [Finset.sum_comm]
    exact Fintype.sum_equiv E _ _ (fun y => Fintype.sum_equiv E _ _ (fun x => rfl))
end TunnellOddTraceHeight
end
end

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

/- TunnellWeightCount -/
section
namespace TunnellWeightCount
open TunnellIdealHNF TunnellIdealFormBasis TunnellOddDiscriminant TunnellOddGlueCoordinates TunnellRamifiedLines
open TunnellGluePacket TunnellIntegralPacket TunnellLineCoefficient TunnellTraceChoices TunnellUniformBasis
open TunnellIdealThetaExpansion TunnellGenusCharacter
noncomputable section
variable {n : ℕ}
private instance prime (i : P n) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
/-- The conditions of the count of the statement for two forms (a, b), (a′, b′), a point of each form
lattice and a family of roots. -/
def Cond (N : ℕ) (i : ℕ×ℤ×ℕ×ℤ) (m : ℕ) (u : (ℤ×ℤ)×(ℤ×ℤ)×((p : ↥N.primeFactors) → ZMod p.val)) : Prop :=
  (N:ℤ)∣i.1*u.1.1+i.2.1*u.1.2 ∧ (N:ℤ)∣i.2.2.1*u.2.1.1+i.2.2.2*u.2.1.2 ∧
  ((i.1*u.1.1+i.2.1*u.1.2)^2+N*u.1.2^2)*i.2.2.1+8*((i.2.2.1*u.2.1.1+i.2.2.2*u.2.1.2)^2+N*u.2.1.2^2)*i.1=(N:ℤ)^2*m*i.1*i.2.2.1 ∧
  ∀ p, (i.1:ZMod p.val)*u.2.2 p^2= -8*i.2.2.1 ∧ (i.2.2.1:ZMod p.val)*u.1.2=u.2.2 p*i.1*u.2.1.2
def W (N : ℕ) (i : ℕ×ℤ×ℕ×ℤ) (m : ℕ) : ℕ := Nat.card {u // Cond N i m u}
variable {I J : Ideal (R n)}
lemma unit_a (L : Basis n I) (i : P n) : ((L.a:ℕ):ZMod i.val)≠0 := by
  have h := (L.atPrime i).unit
  change (((L.a:ℕ):ℤ):ZMod i.val)≠0 at h
  rwa [Int.cast_natCast] at h
lemma admissible_iff (hn : Squarefree n) (L : Basis n I) (X : ℤ×ℤ) :
    (∀ i : P n, admissible (L.atPrime i) (L.basis X)) ↔ (n:ℤ)∣L.a*X.1+L.b*X.2 := by
  have key (i : P n) : admissible (L.atPrime i) (L.basis X) ↔
      (((L.a:ℤ)*X.1+L.b*X.2:ℤ):ZMod i.val)=0 ∧ ((L.b*X.1+L.c*X.2:ℤ):ZMod i.val)=0 := by
    change pairing (((L.a:ℕ):ℤ):ZMod i.val) L.b L.c (redPair (L.basis.symm (L.basis X)))=0 ↔ _
    rw [L.basis.symm_apply_apply]
    unfold pairing redPair
    rw [Prod.mk_eq_zero]; push_cast; rfl
  constructor
  · intro h
    apply int_dvd hn
    intro i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((key i).mp (h i)).1
  · intro h i
    have hp : ((i.val:ℕ):ℤ)∣(n:ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors i.property
    have h1 : (((L.a:ℤ)*X.1+L.b*X.2:ℤ):ZMod i.val)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hp.trans h)
    refine (key i).mpr ⟨h1,?_⟩
    have hn0 : ((n:ℤ):ZMod i.val)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp
    have e : (L.a:ℤ)*(L.b*X.1+L.c*X.2)=L.b*((L.a:ℤ)*X.1+L.b*X.2)+(n:ℤ)*X.2 := by linear_combination X.2*L.det
    have e' := congrArg (fun z:ℤ => (z:ZMod i.val)) e
    simp only [Int.cast_mul,Int.cast_add] at e' h1 ⊢
    rw [h1,hn0] at e'
    have hu : ((L.a:ℤ):ZMod i.val)≠0 := by rw [Int.cast_natCast]; exact unit_a L i
    have hz : ((L.a:ℤ):ZMod i.val)*((L.b:ZMod i.val)*X.1+L.c*X.2)=0 := by rw [e']; ring
    exact (mul_eq_zero.mp hz).resolve_left hu
lemma val_quad (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I) (L : Basis n I) (X : ℤ×ℤ) :
    (L.a:ℤ)*(valence (L.basis X):ℤ)=((L.a:ℤ)*X.1+L.b*X.2)^2+(n:ℤ)*X.2^2 := by
  have e := L.norm X
  rw [norm_valZ hn h2 hI,mul_comm] at e
  have h : (valence (L.basis X):ℤ)=quad (L.a:ℤ) L.b L.c X :=
    mul_left_cancel₀ (show (normI I:ℤ)≠0 by exact_mod_cast (normI_positive (by omega) I hI.1).ne') e
  rw [h]; unfold quad; linear_combination X.2^2*L.det
/-- The conditions of the statement are the conditions on the root family and the point of I × J. -/
theorem cond_iff (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I) (hJ : IsInv J) (U : Basis n I) (V : Basis n J)
    (m : ℕ) (X Y : ℤ×ℤ) (t : (i : P n) → ZMod i.val) :
    Cond n (U.a,U.b,V.a,V.b) m (X,Y,t) ↔ (∀ i, t i^2=parameter U.atPrime V.atPrime i) ∧
      good U.atPrime V.atPrime (U.basis X,V.basis Y) ∧
      packet U.atPrime V.atPrime (U.basis X,V.basis Y)∈linePacket t ∧ value (U.basis X,V.basis Y)=(n:ℤ)^2*m := by
  have ha : (U.a:ℤ)≠0 := by exact_mod_cast U.pos.ne'
  have ha' : (V.a:ℤ)≠0 := by exact_mod_cast V.pos.ne'
  have hgood : good U.atPrime V.atPrime (U.basis X,V.basis Y) ↔
      (n:ℤ)∣U.a*X.1+U.b*X.2 ∧ (n:ℤ)∣V.a*Y.1+V.b*Y.2 := by
    rw [←admissible_iff hn U X,←admissible_iff hn V Y]
    exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩
  have hval : value (U.basis X,V.basis Y)=(n:ℤ)^2*m ↔
      (((U.a:ℤ)*X.1+U.b*X.2)^2+(n:ℤ)*X.2^2)*V.a+8*(((V.a:ℤ)*Y.1+V.b*Y.2)^2+(n:ℤ)*Y.2^2)*U.a=(n:ℤ)^2*m*U.a*V.a := by
    have e₁ := val_quad hn h2 hI U X
    have e₂ := val_quad hn h2 hJ V Y
    unfold value
    constructor
    · intro h; rw [←e₁,←e₂]; linear_combination (U.a:ℤ)*V.a*h
    · intro h
      apply mul_left_cancel₀ (mul_ne_zero ha ha')
      rw [←e₁,←e₂] at h; linear_combination h
  have hroot (i : P n) : t i^2=parameter U.atPrime V.atPrime i ↔ (U.a:ZMod i.val)*t i^2= -8*V.a := by
    change t i^2= -(8:ZMod i.val)*(((V.a:ℕ):ℤ):ZMod i.val)/(((U.a:ℕ):ℤ):ZMod i.val) ↔ _
    rw [Int.cast_natCast,Int.cast_natCast,eq_div_iff (unit_a U i),mul_comm]
  have hline (i : P n) : (packet U.atPrime V.atPrime (U.basis X,V.basis Y) i).1=t i*(packet U.atPrime V.atPrime (U.basis X,V.basis Y) i).2 ↔
      (V.a:ZMod i.val)*X.2=t i*U.a*Y.2 := by
    change coord (((U.a:ℕ):ℤ)) (U.basis.symm (U.basis X))=t i*coord (((V.a:ℕ):ℤ)) (V.basis.symm (V.basis Y)) ↔ _
    rw [U.basis.symm_apply_apply,V.basis.symm_apply_apply]
    unfold coord
    rw [Int.cast_natCast,Int.cast_natCast]
    have hu := unit_a U i; have hv := unit_a V i
    constructor
    · intro h; field_simp at h; linear_combination h
    · intro h; field_simp; linear_combination h
  unfold Cond
  dsimp only
  rw [hgood,hval]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨fun i => (hroot i).mpr (h₄ i).1,⟨h₁,h₂⟩,fun i => (hline i).mpr (h₄ i).2,h₃⟩
  · rintro ⟨h₁,⟨h₂,h₃⟩,h₄,h₅⟩
    exact ⟨h₂,h₃,h₅,fun i => ⟨(hroot i).mp (h₁ i),(hline i).mp (h₄ i)⟩⟩
lemma sq_bound {x K : ℤ} (h : x^2≤K) : abs (x)≤K := by
  have h1 := Int.le_self_sq x
  have h2 := Int.le_self_sq (-x)
  rw [neg_sq] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma form_bound {a : ℕ} {b x₁ x₂ N K : ℤ} (ha : 0<a) (hN : 1≤N) (hK : ((a:ℤ)*x₁+b*x₂)^2+N*x₂^2≤K) :
    abs (x₁)≤K*(1+abs (b)) ∧ abs (x₂)≤K := by
  have h2 : x₂^2≤K := by nlinarith [sq_nonneg x₂,sq_nonneg ((a:ℤ)*x₁+b*x₂)]
  have hs : ((a:ℤ)*x₁+b*x₂)^2≤K := by nlinarith [sq_nonneg x₂]
  have b2 := sq_bound h2
  have bs := sq_bound hs
  refine ⟨?_,b2⟩
  have ha1 : (1:ℤ)≤a := by exact_mod_cast ha
  have e : (a:ℤ)*x₁=((a:ℤ)*x₁+b*x₂)-b*x₂ := by ring
  have h3 : abs ((a:ℤ)*x₁)≤K+abs (b)*K := by
    rw [e]
    calc abs (((a:ℤ)*x₁+b*x₂)-b*x₂)≤abs ((a:ℤ)*x₁+b*x₂)+abs (b*x₂) := abs_sub _ _
         _≤K+abs (b)*K := by rw [abs_mul]; exact add_le_add bs (mul_le_mul_of_nonneg_left b2 (abs_nonneg b))
  have h4 : abs (x₁)≤abs ((a:ℤ)*x₁) := by
    rw [abs_mul,abs_of_pos (by linarith : (0:ℤ)<a)]
    nlinarith [abs_nonneg x₁]
  linarith
lemma finite_cond (hn : 0<n) (i : ℕ×ℤ×ℕ×ℤ) (h1 : 0 < i.1) (h2 : 0 < i.2.2.1) (m : ℕ) : Finite {u // Cond n i m u} := by
  let K : ℤ := (n:ℤ)^2*m*i.1*i.2.2.1
  let B : ℤ := K*(1+abs (i.2.1))+K*(1+abs (i.2.2.2))
  have hfin : (((Set.Icc (-B) B ×ˢ Set.Icc (-B) B) ×ˢ ((Set.Icc (-B) B ×ˢ Set.Icc (-B) B) ×ˢ
      (Set.univ : Set ((p : ↥n.primeFactors) → ZMod p.val)))) : Set ((ℤ×ℤ)×(ℤ×ℤ)×((p : ↥n.primeFactors) → ZMod p.val))).Finite :=
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).prod (((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).prod Set.finite_univ)
  apply Set.finite_coe_iff.mpr
  apply hfin.subset
  rintro ⟨⟨x₁,x₂⟩,⟨y₁,y₂⟩,t⟩ ⟨_,_,he,_⟩
  dsimp only at he
  have ha : (1:ℤ) ≤ i.1 := by exact_mod_cast h1
  have ha' : (1:ℤ) ≤ i.2.2.1 := by exact_mod_cast h2
  have hN : (1:ℤ)≤n := by exact_mod_cast hn
  have p₁ : 0≤((i.1:ℤ)*x₁+i.2.1*x₂)^2+(n:ℤ)*x₂^2 := by positivity
  have p₂ : 0≤((i.2.2.1:ℤ)*y₁+i.2.2.2*y₂)^2+(n:ℤ)*y₂^2 := by positivity
  have e₁ : ((i.1:ℤ)*x₁+i.2.1*x₂)^2+(n:ℤ)*x₂^2≤K := by nlinarith
  have e₂ : ((i.2.2.1:ℤ)*y₁+i.2.2.2*y₂)^2+(n:ℤ)*y₂^2≤K := by nlinarith
  obtain ⟨bx₁,bx₂⟩ := form_bound h1 hN e₁
  obtain ⟨by₁,by₂⟩ := form_bound h2 hN e₂
  have hK : 0≤K := le_trans (abs_nonneg _) bx₂
  have c₁ : 0≤K*(1+abs (i.2.1)) := mul_nonneg hK (by positivity)
  have c₂ : 0≤K*(1+abs (i.2.2.2)) := mul_nonneg hK (by positivity)
  have d₁ : K≤K*(1+abs (i.2.1)) := by nlinarith [abs_nonneg i.2.1]
  have d₂ : K≤K*(1+abs (i.2.2.2)) := by nlinarith [abs_nonneg i.2.2.2]
  refine ⟨⟨?_,?_⟩,⟨⟨?_,?_⟩,Set.mem_univ _⟩⟩
  · exact Set.mem_Icc.mpr (abs_le.mp (by linarith))
  · exact Set.mem_Icc.mpr (abs_le.mp (by linarith))
  · exact Set.mem_Icc.mpr (abs_le.mp (by linarith))
  · exact Set.mem_Icc.mpr (abs_le.mp (by linarith))
/-- The weight of a pair of ideals with uniform bases is the count of the statement for their forms. -/
theorem weight_eq_W (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I) (hJ : IsInv J) (U : Basis n I) (V : Basis n J)
    (m : ℕ) : weight U.atPrime V.atPrime m=W n (U.a,U.b,V.a,V.b) m := by
  classical
  have hfin : Finite {u // Cond n (U.a,U.b,V.a,V.b) m u} := finite_cond (show 0<n by omega) (U.a,U.b,V.a,V.b) U.pos V.pos m
  let E : {u // Cond n (U.a,U.b,V.a,V.b) m u} ≃
      Σ r : Roots (parameter U.atPrime V.atPrime), lineShell U.atPrime V.atPrime m r.val :=
    { toFun := fun u => ⟨⟨u.val.2.2,((cond_iff hn h2 hI hJ U V m u.val.1 u.val.2.1 u.val.2.2).mp u.property).1⟩,
        ⟨(U.basis u.val.1,V.basis u.val.2.1),((cond_iff hn h2 hI hJ U V m u.val.1 u.val.2.1 u.val.2.2).mp u.property).2⟩⟩
      invFun := fun x => ⟨(U.basis.symm x.2.val.1,V.basis.symm x.2.val.2,x.1.val),
        (cond_iff hn h2 hI hJ U V m _ _ _).mpr ⟨x.1.property,by
          rw [U.basis.apply_symm_apply,V.basis.apply_symm_apply]; exact x.2.property⟩⟩
      left_inv := by
        rintro ⟨⟨X,Y,t⟩,hu⟩
        apply Subtype.ext
        simp only [AddEquiv.symm_apply_apply]
      right_inv := by
        rintro ⟨⟨t,ht⟩,⟨⟨x₁,x₂⟩,hx⟩⟩
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext ?_ ?_)))
        · exact U.basis.apply_symm_apply x₁
        · exact V.basis.apply_symm_apply x₂ }
  have hF (r : Roots (parameter U.atPrime V.atPrime)) : Finite (lineShell U.atPrime V.atPrime m r.val) :=
    Finite.of_injective (fun x => E.symm ⟨r,x⟩) (fun x y h => by
      have h' := E.symm.injective h
      exact eq_of_heq (Sigma.mk.inj h').2)
  unfold weight W
  rw [Nat.card_congr E,Nat.card_sigma]
end
end TunnellWeightCount
end

section
/- Selling reduction of positive integral ternary lattices of determinant one.
The six entries are conorms for a superbase indexed by the four vertices of a tetrahedron. -/
namespace TunnellSelling
structure W where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
abbrev V := ℤ × ℤ × ℤ × ℤ

def energy (p : W) (u : V) : ℤ :=
  let (x,y,z,t) := u
  p.a*(x-y)^2+p.b*(x-z)^2+p.c*(x-t)^2+p.d*(y-z)^2+p.e*(y-t)^2+p.f*(z-t)^2

def mass (p : W) := p.a+p.b+p.c+p.d+p.e+p.f

def det (p : W) : ℤ :=
  p.a*p.b*p.c+p.a*p.b*p.e+p.a*p.b*p.f+p.a*p.c*p.d
  +p.a*p.c*p.f+p.a*p.d*p.e+p.a*p.d*p.f+p.a*p.e*p.f
  +p.b*p.c*p.d+p.b*p.c*p.e+p.b*p.d*p.e+p.b*p.d*p.f
  +p.b*p.e*p.f+p.c*p.d*p.e+p.c*p.d*p.f+p.c*p.e*p.f
def psd (p : W) : Prop := ∀ u, 0≤energy p u

lemma mass_nonneg {p : W} (h : psd p) : 0≤ mass p := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  have A := h (1,0,0,0); have B := h (0,1,0,0); have C := h (0,0,1,0); have D := h (0,0,0,1)
  norm_num [energy,mass] at *
  omega

def swapW (i : Fin 6) (p : W) : W :=
  ![⟨p.a,p.b,p.c,p.d,p.e,p.f⟩,
    ⟨p.b,p.a,p.c,p.d,p.f,p.e⟩,
    ⟨p.c,p.b,p.a,p.f,p.e,p.d⟩,
    ⟨p.d,p.b,p.f,p.a,p.e,p.c⟩,
    ⟨p.e,p.f,p.c,p.d,p.a,p.b⟩,
    ⟨p.f,p.b,p.d,p.c,p.e,p.a⟩] i

def swapV (i : Fin 6) (u : V) : V :=
  let (x,y,z,t) := u
  ![(x,y,z,t), (x,z,y,t), (x,t,z,y), (z,y,x,t), (t,y,z,x), (z,t,x,y)] i

lemma swap_energy (i : Fin 6) (p : W) (u : V) : energy (swapW i p) (swapV i u)=energy p u := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  obtain ⟨x,y,z,t⟩ := u
  fin_cases i <;> dsimp [swapW,swapV,energy] <;> ring

lemma swap_vv (i : Fin 6) (u : V) : swapV i (swapV i u)=u := by
  obtain ⟨x,y,z,t⟩ := u; fin_cases i <;> rfl

lemma swap_det (i : Fin 6) (p : W) : det (swapW i p)=det p := by
  obtain ⟨a,b,c,d,e,f⟩ := p; fin_cases i <;> dsimp [det,swapW] <;> ring

lemma swap_mass (i : Fin 6) (p : W) : mass (swapW i p)=mass p := by
  obtain ⟨a,b,c,d,e,f⟩ := p; fin_cases i <;> dsimp [mass,swapW] <;> ring

def reduceW (p : W) : W := ⟨-p.a,p.a+p.c,p.a+p.b,p.d+p.a,p.e+p.a,p.f-p.a⟩
def reduceV (u : V) : V := (u.2.2.1+u.2.2.2-u.1,u.2.1,u.2.2.1,u.2.2.2)

lemma reduce_energy (p : W) (u : V) : energy (reduceW p) (reduceV u) = energy p u := by
  obtain ⟨a,b,c,d,e,f⟩ := p; obtain ⟨x,y,z,t⟩ := u; dsimp [energy,reduceW,reduceV]; ring

lemma reduce_vv (u : V) : reduceV (reduceV u)=u := by
  obtain ⟨x,y,z,t⟩ := u; simp [reduceV]

lemma reduce_det (p : W) : det (reduceW p)=det p := by
  obtain ⟨a,b,c,d,e,f⟩ := p; dsimp [det,reduceW]; ring

lemma reduce_mass (p : W) : mass (reduceW p)=mass p+p.a := by dsimp [mass,reduceW]; ring

def nonnegative (p : W) := 0≤p.a ∧ 0≤p.b ∧ 0≤p.c ∧ 0≤p.d ∧ 0≤p.e ∧ 0≤p.f

lemma reduce_to_nonnegative {p : W} (hp : psd p) (hd : det p=1) {N : ℤ} (u : V) (hu : energy p u=N) :
    ∃ q, nonnegative q ∧ det q=1 ∧ ∃ t, energy q t=N := by
  classical
  let P (m : ℕ) := ∃ q, psd q ∧ det q=1 ∧ (∃ t, energy q t=N) ∧ mass q=(m:ℤ)
  have he : ∃ m, P m := ⟨(mass p).toNat,p,hp,hd,⟨u,hu⟩,(Int.toNat_of_nonneg (mass_nonneg hp)).symm⟩
  obtain ⟨q,hq,hdet,⟨t,ht⟩,hm⟩ := Nat.find_spec he
  refine ⟨q,?_,hdet,t,ht⟩
  have good (i : Fin 6) : 0≤(swapW i q).a := by
    by_contra! hn
    let r := swapW i q
    have h₁ : psd r := fun x => by
      have e := swap_energy i q (swapV i x); rw [swap_vv] at e
      rw [show energy r x=_ from e]; exact hq _
    have h₂ : psd (reduceW r) := fun x => by
      have e := reduce_energy r (reduceV x); rw [reduce_vv] at e
      rw [e]; exact h₁ _
    have hr : P (mass (reduceW r)).toNat := ⟨reduceW r,h₂,(reduce_det r).trans ((swap_det i q).trans hdet),
      ⟨reduceV (swapV i t),(reduce_energy r _).trans ((swap_energy i q t).trans ht)⟩,
      (Int.toNat_of_nonneg (mass_nonneg h₂)).symm⟩
    have hmin := Nat.find_min' he hr
    have hmass := reduce_mass r
    have heq : mass r=mass q := swap_mass i q
    change r.a<0 at hn
    have hcast : (Nat.find he:ℤ) ≤ ((mass (reduceW r)).toNat:ℤ) := by exact_mod_cast hmin
    have hnon := mass_nonneg h₂
    omega
  exact ⟨good 0,good 1,good 2,good 3,good 4,good 5⟩

lemma triple_one {a b c : ℤ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a*b*c=1) :
    a=1 ∧ b=1 ∧ c=1 := by
  have e₁ := Int.eq_one_or_neg_one_of_mul_eq_one (show a*(b*c)=1 by simpa [mul_assoc] using h)
  have e₂ := Int.eq_one_or_neg_one_of_mul_eq_one (show b*(a*c)=1 by simpa [mul_assoc,mul_left_comm,mul_comm] using h)
  have e₃ := Int.eq_one_or_neg_one_of_mul_eq_one (show c*(a*b)=1 by simpa [mul_assoc,mul_left_comm,mul_comm] using h)
  omega

lemma three_sq {p : W} (h : nonnegative p) (hd : det p=1) (u : V) :
    ∃ x y z : ℤ, energy p u=x^2+y^2+z^2 := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  obtain ⟨ha,hb,hc,hd',he,hf⟩ := h
  dsimp only at ha hb hc hd' he hf
  dsimp only [det] at hd
  obtain ⟨w,x,y,z⟩ := u
  have t0 := mul_nonneg (mul_nonneg ha hb) hc
  have t1 := mul_nonneg (mul_nonneg ha hb) he
  have t2 := mul_nonneg (mul_nonneg ha hb) hf
  have t3 := mul_nonneg (mul_nonneg ha hc) hd'
  have t4 := mul_nonneg (mul_nonneg ha hc) hf
  have t5 := mul_nonneg (mul_nonneg ha hd') he
  have t6 := mul_nonneg (mul_nonneg ha hd') hf
  have t7 := mul_nonneg (mul_nonneg ha he) hf
  have t8 := mul_nonneg (mul_nonneg hb hc) hd'
  have t9 := mul_nonneg (mul_nonneg hb hc) he
  have t10 := mul_nonneg (mul_nonneg hb hd') he
  have t11 := mul_nonneg (mul_nonneg hb hd') hf
  have t12 := mul_nonneg (mul_nonneg hb he) hf
  have t13 := mul_nonneg (mul_nonneg hc hd') he
  have t14 := mul_nonneg (mul_nonneg hc hd') hf
  have t15 := mul_nonneg (mul_nonneg hc he) hf
  have hone : a*b*c=1 ∨ a*b*e=1 ∨ a*b*f=1 ∨ a*c*d=1 ∨ a*c*f=1 ∨ a*d*e=1 ∨ a*d*f=1 ∨ a*e*f=1 ∨ b*c*d=1 ∨ b*c*e=1 ∨ b*d*e=1 ∨ b*d*f=1 ∨ b*e*f=1 ∨ c*d*e=1 ∨ c*d*f=1 ∨ c*e*f=1 := by omega
  rcases hone with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have z0 : a*c*d=0 := by omega
    have z1 : a*b*e=0 := by omega
    have z2 : a*b*f=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one ha hb hc h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-x,w-y,w-z,by dsimp [energy]; ring⟩
  · have z0 : a*b*c=0 := by omega
    have z1 : a*d*e=0 := by omega
    have z2 : a*b*f=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one ha hb he h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-x,w-y,x-z,by dsimp [energy]; ring⟩
  · have z0 : a*b*c=0 := by omega
    have z1 : a*d*f=0 := by omega
    have z2 : a*b*e=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one ha hb hf h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-x,w-y,y-z,by dsimp [energy]; ring⟩
  · have z0 : a*b*c=0 := by omega
    have z1 : a*d*e=0 := by omega
    have z2 : a*c*f=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one ha hc hd' h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-x,w-z,x-y,by dsimp [energy]; ring⟩
  · have z0 : a*b*c=0 := by omega
    have z1 : a*c*d=0 := by omega
    have z2 : a*e*f=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one ha hc hf h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-x,w-z,y-z,by dsimp [energy]; ring⟩
  · have z0 : a*b*e=0 := by omega
    have z1 : a*c*d=0 := by omega
    have z2 : a*d*f=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one ha hd' he h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-x,x-y,x-z,by dsimp [energy]; ring⟩
  · have z0 : a*b*f=0 := by omega
    have z1 : a*c*d=0 := by omega
    have z2 : a*d*e=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one ha hd' hf h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-x,x-y,y-z,by dsimp [energy]; ring⟩
  · have z0 : a*b*e=0 := by omega
    have z1 : a*c*f=0 := by omega
    have z2 : a*d*e=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one ha he hf h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-x,x-z,y-z,by dsimp [energy]; ring⟩
  · have z0 : a*b*c=0 := by omega
    have z1 : b*c*e=0 := by omega
    have z2 : b*d*f=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one hb hc hd' h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-y,w-z,x-y,by dsimp [energy]; ring⟩
  · have z0 : a*b*c=0 := by omega
    have z1 : b*c*d=0 := by omega
    have z2 : b*e*f=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one hb hc he h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-y,w-z,x-z,by dsimp [energy]; ring⟩
  · have z0 : a*b*e=0 := by omega
    have z1 : b*c*d=0 := by omega
    have z2 : b*d*f=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one hb hd' he h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-y,x-y,x-z,by dsimp [energy]; ring⟩
  · have z0 : a*b*f=0 := by omega
    have z1 : b*c*d=0 := by omega
    have z2 : b*d*e=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one hb hd' hf h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-y,x-y,y-z,by dsimp [energy]; ring⟩
  · have z0 : a*b*e=0 := by omega
    have z1 : b*c*e=0 := by omega
    have z2 : b*d*e=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one hb he hf h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-y,x-z,y-z,by dsimp [energy]; ring⟩
  · have z0 : a*c*d=0 := by omega
    have z1 : b*c*d=0 := by omega
    have z2 : c*d*f=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one hc hd' he h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-z,x-y,x-z,by dsimp [energy]; ring⟩
  · have z0 : a*c*d=0 := by omega
    have z1 : b*c*d=0 := by omega
    have z2 : c*d*e=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one hc hd' hf h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-z,x-y,y-z,by dsimp [energy]; ring⟩
  · have z0 : a*c*f=0 := by omega
    have z1 : b*c*e=0 := by omega
    have z2 : c*d*e=0 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := triple_one hc he hf h
    simp only [mul_one,one_mul] at z0 z1 z2
    subst_vars
    exact ⟨w-z,x-z,y-z,by dsimp [energy]; ring⟩

theorem three_squares {p : W} (hp : psd p) (hd : det p=1) (u : V) :
    ∃ x y z : ℤ, energy p u=x^2+y^2+z^2 := by
  obtain ⟨q,hq,hd',w,he⟩ := reduce_to_nonnegative hp hd u rfl
  exact he ▸ three_sq hq hd' w

end TunnellSelling
end

section
/- Three squares for N ≡ 3 mod 8: the auxiliary modulus is twice a prime q ≡ 1 mod 4 with 2q ≡ −1 mod N. -/
namespace TunnellThreeSquaresThree
open TunnellSelling

lemma auxiliary_prime (d : ℕ) (hd : d%8=3) :
    ∃ p b A C : ℤ, 0<p ∧ A*d=p+1 ∧ p*C=b^2+d := by
  have hpos : 0<d := by omega
  obtain ⟨k,hk⟩ : ∃ k : ℕ, d=8*k+3 := ⟨d/8,by omega⟩
  let a : ℤ := 4*k+1
  have hbez : IsCoprime a (4*d:ℤ) := by
    refine ⟨8*(k:ℤ)+1,-(k:ℤ),?_⟩
    dsimp [a]
    rw [hk]
    push_cast
    ring
  obtain ⟨q,hqgt,hq,hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq (4*d) (q:=4*d) (a:=a) (by omega) (by simpa using hbez)
  letI : Fact q.Prime := ⟨hq⟩
  have hmd : (q:ℤ) ≡ a [ZMOD (d:ℤ)] := hmod.of_dvd (by exact_mod_cast (dvd_mul_left d 4))
  have h4 : q%4=1 := by
    have he : (q:ℤ) ≡ a [ZMOD 4] := hmod.of_dvd (by exact_mod_cast (dvd_mul_right 4 d))
    change (q:ℤ)%4=a%4 at he
    dsimp only [a] at he; omega
  have hoq : Odd q := Nat.odd_iff.mpr (by omega)
  have hod : Odd d := Nat.odd_iff.mpr (by omega)
  have hnn : ((-1*(d:ℤ)):ZMod q)≠0 := by
    have he : ((d:ℕ):ZMod q)≠0 := by
      intro he
      have ht := (ZMod.natCast_eq_zero_iff _ _).mp he
      exact (not_le_of_gt (show d<q by omega)) (Nat.le_of_dvd (by positivity) ht)
    push_cast at he ⊢
    simpa using he
  -- (q/d) = (a/d) and (2/d)(a/d) = (2a/d) = (−1/d), with (2/d) = (−1/d) = −1 for d ≡ 3 mod 8
  have h2a : jacobiSym (2*a) d = jacobiSym (-1) d := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1,?_⟩
    dsimp [a]; rw [hk]; push_cast; ring
  have hm1 : jacobiSym (-1) d = -1 := by
    rw [jacobiSym.at_neg_one hod, ZMod.χ₄_nat_three_mod_four (by omega)]
  have h2 : jacobiSym 2 d = -1 := by
    rw [jacobiSym.at_two hod, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega), if_neg (by omega)]
  have hqd : jacobiSym a d = 1 := by
    rw [jacobiSym.mul_left, h2, hm1] at h2a
    linarith
  have hsym : legendreSym q (-1*d)=1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.mul_left,jacobiSym.at_neg_one hoq,
      ZMod.χ₄_nat_one_mod_four h4,jacobiSym.quadratic_reciprocity_one_mod_four' hod h4,
      jacobiSym.mod_left' hmd, hqd]
    norm_num
  obtain ⟨u,hu⟩ := (legendreSym.eq_one_iff q (a:=-1*(d:ℤ)) (by simpa using hnn)).mp hsym
  have hq1 : (q:ℤ) ∣ ((u.val:ℤ)^2+d) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    push_cast at hu
    linear_combination -hu
  -- an odd representative b of the square root
  obtain ⟨b,hbq,hbo⟩ : ∃ b : ℤ, (q:ℤ) ∣ b^2+d ∧ b%2=1 := by
    rcases Int.emod_two_eq_zero_or_one (u.val:ℤ) with h | h
    · refine ⟨(u.val:ℤ)+q,?_,?_⟩
      · obtain ⟨c,hc⟩ := hq1
        exact ⟨c+2*(u.val:ℤ)+q,by linear_combination hc⟩
      · have : (q:ℤ)%2=1 := by omega
        omega
    · exact ⟨(u.val:ℤ),hq1,h⟩
  have h2q : (2*(q:ℤ)) ∣ b^2+d := by
    have hco : IsCoprime (2:ℤ) (q:ℤ) := by
      obtain ⟨m,hm⟩ := hoq
      exact ⟨-(m:ℤ),1,by rw [hm]; push_cast; ring⟩
    apply hco.mul_dvd _ hbq
    have hb2 : (b^2+(d:ℤ))%2=0 := by
      have : b^2%2=1 := by rw [pow_two, Int.mul_emod, hbo]; norm_num
      omega
    exact Int.dvd_of_emod_eq_zero hb2
  obtain ⟨C,hC⟩ := h2q
  obtain ⟨t,ht⟩ := hmd.dvd
  refine ⟨2*q,b,1-2*t,C,by have := hq.pos; positivity,?_,hC.symm⟩
  dsimp only [a] at ht
  rw [hk] at ht ⊢
  push_cast at ht ⊢
  linear_combination 2*ht

def coefficients (p b A C : ℤ) : W :=
  ⟨0,-1,A+1,-b,p+b,C+b+1⟩

lemma form_eval (p b A C : ℤ) (u : V) :
    energy (coefficients p b A C) u=
      A*(u.1-u.2.2.2)^2+p*(u.2.1-u.2.2.2)^2+C*(u.2.2.1-u.2.2.2)^2+
      2*(u.1-u.2.2.2)*(u.2.2.1-u.2.2.2)+2*b*(u.2.1-u.2.2.2)*(u.2.2.1-u.2.2.2) := by
  obtain ⟨x,y,z,t⟩ := u
  dsimp [coefficients,energy]; ring

/- Every natural number congruent to three modulo eight is a sum of three squares. -/
theorem three_squares_three (N : ℕ) (hN : N%8=3) : ∃ x y z : ℤ, x^2+y^2+z^2=(N:ℤ) := by
  obtain ⟨p,b,A,C,hp,hA,hC⟩ := auxiliary_prime N hN
  let n : ℤ := N
  have hn : 0<n := by dsimp [n]; omega
  change A*n=p+1 at hA
  change p*C=b^2+n at hC
  let q := coefficients p b A C
  have hdet : det q=1 := by
    dsimp [q,coefficients,det]
    linear_combination A*hC+hA
  have hpos : psd q := by
    rintro ⟨x,y,z,t⟩
    let X := x-t
    let Y := y-t
    let Z := z-t
    have hQ := form_eval p b A C (x,y,z,t)
    change energy q (x,y,z,t)=A*X^2+p*Y^2+C*Z^2+2*X*Z+2*b*Y*Z at hQ
    have hv : p*n*energy q (x,y,z,t)=(p*X+n*Z)^2+n*(p*Y+b*Z)^2+p*X^2 := by
      rw [hQ]
      linear_combination p*X^2*hA+n*Z^2*hC
    have hpn : 0<p*n := mul_pos hp hn
    exact nonneg_of_mul_nonneg_right (show 0≤p*n*energy q (x,y,z,t) by rw [hv]; positivity) hpn
  have hre : energy q (n,b,-p,0)=n := by
    rw [form_eval]
    dsimp only; ring_nf
    linear_combination n*hA+p*hC
  obtain ⟨x,y,z,h⟩ := three_squares hpos hdet (n,b,-p,0)
  exact ⟨x,y,z,by rw [←h,hre]⟩

end TunnellThreeSquaresThree
end

section
/- The oriented sphere representatives are counted by the points of the sphere with positive
coordinates, and the sphere of a number congruent to 3 modulo 8 is not empty. -/
namespace TunnellSphereCount
open TunnellShell TunnellToric Finset
open scoped Classical
noncomputable section

def positive (N : ℕ) : Finset Triple :=
  let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
  let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ))
  s.filter (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2)

lemma sq_mod (a : ℤ) : a^2%4=0 ∧ a%2=0 ∨ a^2%4=1 ∧ a%2=1 := by
  have h : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  rcases h with h|h|h|h <;> simp [pow_two,Int.mul_emod,h] <;> omega

lemma all_odd {N : ℕ} (h8 : N%8=3) {a b c : ℤ} (h : a^2+b^2+c^2=(N:ℤ)) :
    a%2=1 ∧ b%2=1 ∧ c%2=1 := by
  have ha := sq_mod a
  have hb := sq_mod b
  have hc := sq_mod c
  omega

lemma product_odd {a b c : ℤ} (ha : a%2=1) (hb : b%2=1) (hc : c%2=1) : (a*b*c)%2=1 :=
  Int.odd_iff.mp (Int.odd_mul.mpr ⟨Int.odd_mul.mpr ⟨Int.odd_iff.mpr ha,Int.odd_iff.mpr hb⟩,
    Int.odd_iff.mpr hc⟩)

lemma in_box {N : ℕ} {a b c : ℤ} (h : a^2+b^2+c^2=(N:ℤ)) :
    a∈Icc (-(N:ℤ)-1) ((N:ℤ)+1) := by
  rw [mem_Icc]
  constructor <;> nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg (a-1),sq_nonneg (a+1)]

lemma mem_positive {N : ℕ} {v : Triple} :
    v∈positive N ↔ v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) ∧ 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2 := by
  obtain ⟨a,b,c⟩ := v
  simp only [positive,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨-,h⟩,hp⟩; exact ⟨h,hp⟩
  · rintro ⟨h,hp⟩
    exact ⟨⟨⟨in_box h,in_box (by linarith : b^2+a^2+c^2=(N:ℤ)),
      in_box (by linarith : c^2+a^2+b^2=(N:ℤ))⟩,h⟩,hp⟩

lemma mem_rep {N : ℕ} {v : Triple} :
    v∈representatives N ↔ (v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) ∧ (v.1*v.2.1*v.2.2)%4=1) ∧
      0<v.2.1 ∧ 0<v.2.2 := by
  rw [representatives,mem_filter,mem_shell]
  rfl

theorem card_representatives {N : ℕ} (h8 : N%8=3) : (representatives N).card=(positive N).card := by
  apply card_bij (fun v _ => ((|v.1|,v.2.1,v.2.2) : Triple))
  · rintro ⟨a,b,c⟩ hv
    obtain ⟨⟨h,hm⟩,hb,hc⟩ := mem_rep.mp hv
    dsimp only at h hm hb hc
    rw [mem_positive]
    dsimp only
    have ha : a≠0 := by rintro rfl; have := all_odd h8 h; omega
    exact ⟨by rw [sq_abs]; exact h,abs_pos.mpr ha,hb,hc⟩
  · rintro ⟨a,b,c⟩ hv ⟨a',b',c'⟩ hv' he
    obtain ⟨⟨h,hm⟩,-,-⟩ := mem_rep.mp hv
    obtain ⟨⟨h',hm'⟩,-,-⟩ := mem_rep.mp hv'
    dsimp only at h hm h' hm'
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1,rfl,rfl⟩ := he
    rcases abs_eq_abs.mp e1 with rfl|rfl
    · rfl
    · exfalso
      rw [show -a'*b*c= -(a'*b*c) by ring] at hm
      omega
  · rintro ⟨a,b,c⟩ hv
    obtain ⟨h,ha,hb,hc⟩ := mem_positive.mp hv
    dsimp only at h ha hb hc
    obtain ⟨oa,ob,oc⟩ := all_odd h8 h
    have hp := product_odd oa ob oc
    by_cases h1 : (a*b*c)%4=1
    · exact ⟨(a,b,c),mem_rep.mpr ⟨⟨h,h1⟩,hb,hc⟩,by simp [abs_of_pos ha]⟩
    · refine ⟨(-a,b,c),mem_rep.mpr ⟨⟨by dsimp only; rw [neg_sq]; exact h,?_⟩,hb,hc⟩,
        by simp [abs_of_pos ha]⟩
      dsimp only
      rw [show -a*b*c= -(a*b*c) by ring]
      omega

theorem shell_nonempty {N : ℕ} (h8 : N%8=3) : ∃ v : Triple, v∈shell N := by
  obtain ⟨a,b,c,h⟩ := TunnellThreeSquaresThree.three_squares_three N h8
  obtain ⟨oa,ob,oc⟩ := all_odd h8 h
  have hp := product_odd oa ob oc
  by_cases h1 : (a*b*c)%4=1
  · exact ⟨(a,b,c),mem_shell.mpr ⟨h,h1⟩⟩
  · refine ⟨(-a,b,c),mem_shell.mpr ⟨?_,?_⟩⟩
    · unfold TunnellShell.normSq; dsimp only; rw [neg_sq]; exact h
    · dsimp only
      rw [show -a*b*c= -(a*b*c) by ring]
      omega

end
end TunnellSphereCount
end

/- TunnellThetaSeries -/
section
namespace TunnellThetaSeries
open TunnellIdealHNF TunnellRankin TunnellUniformBasis TunnellClassThetaExpansion TunnellIdealFormBasis TunnellIdealThetaExpansion
open TunnellRamifiedLines TunnellSphereCount TunnellFullClassTheta TunnellShell TunnellToric TunnellToricClass TunnellOddDiscriminant
open scoped UpperHalfPlane Classical
noncomputable section
lemma norm_rcount (n m : ℕ) : ‖(rcount n m:ℂ)‖≤(m:ℝ) := by
  rw [rcount,Int.cast_sum]
  calc
    _ ≤ ∑ e∈m.divisors,‖((jacobiSym e n:ℤ):ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _e∈m.divisors,(1:ℝ) := Finset.sum_le_sum (fun e _ => by
        rcases jacobiSym.trichotomy (e:ℤ) n with h|h|h <;> rw [h] <;> norm_num)
    _ = m.divisors.card := by simp
    _ ≤ m := by
      exact_mod_cast (show m.divisors.card ≤ m by
        have h : m.divisors ⊆ Finset.Icc 1 m := by
          intro e he
          obtain ⟨hdiv,hm⟩ := Nat.mem_divisors.mp he
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hm),
            Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdiv⟩
        simpa using Finset.card_le_card h)

def thetaK (N : ℕ) (z : ℂ) : ℂ := ((positive N).card:ℂ)/3 + 2*∑' m : ℕ,
  (∑ e ∈ m.divisors, (jacobiSym e N:ℂ))*Function.Periodic.qParam 1 z^m
def theta (N : ℕ) (z : ℂ) : ℂ := thetaK N z+2*thetaK N (4*z)
lemma series_summable (N : ℕ) {q : ℂ} (hq : ‖q‖<1) : Summable (fun m : ℕ => (rcount N m:ℂ)*q^m) := by
  apply Summable.of_norm_bounded (summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖(‖q‖:ℝ)‖<1 by simpa using hq))
  intro m
  rw [norm_mul,norm_pow,pow_one]
  exact mul_le_mul_of_nonneg_right (norm_rcount N m) (by positivity)
lemma coeff_cast (N m : ℕ) : (∑ e ∈ m.divisors, (jacobiSym e N:ℂ))=(rcount N m:ℂ) := by
  rw [rcount,Int.cast_sum]
/-- The series of the statement is the class number plus twice the series of the invertible ideals. -/
theorem theta_series (N : ℕ) (z : ℍ) :
    theta N z=((positive N).card:ℂ)+2*TunnellRankin.theta N z := by
  let q := Function.Periodic.qParam 1 (z:ℂ)
  have hq : ‖q‖<1 := by
    exact Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
  have hq4 : ‖q^4‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have e4 : Function.Periodic.qParam 1 (4*(z:ℂ))=q^4 := by
    simp only [q,Function.Periodic.qParam,←Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have h1 := (series_summable N hq).hasSum
  have h4 := (series_summable N hq4).hasSum
  let g (m : ℕ) : ℂ := if 4∣m then (rcount N (m/4):ℂ) else 0
  have hι : Function.Injective (fun m : ℕ => 4*m) := mul_right_injective₀ (by norm_num)
  have hz : ∀ k : ℕ, k∉Set.range (fun m : ℕ => 4*m) → g k*q^k=0 := by
    intro k hk
    have h4n : ¬ 4∣k := fun ⟨c,hc⟩ => hk ⟨c,hc.symm⟩
    simp [g,h4n]
  have hg : HasSum (fun k : ℕ => g k*q^k) (∑' m : ℕ, (rcount N m:ℂ)*(q^4)^m) := by
    refine (hι.hasSum_iff hz).mp ?_
    refine h4.congr_fun (fun m => ?_)
    simp only [Function.comp_apply,g,dvd_mul_right,if_true,Nat.mul_div_cancel_left m (show 0<4 by norm_num)]
    rw [pow_mul]
  have hsum : HasSum (fun m : ℕ => (invCoeff N m:ℂ)*q^m)
      ((∑' m : ℕ, (rcount N m:ℂ)*q^m)+2*∑' m : ℕ, (rcount N m:ℂ)*(q^4)^m) := by
    refine (h1.add (hg.mul_left 2)).congr_fun (fun m => ?_)
    by_cases h : 4∣m
    · simp only [invCoeff,g,if_pos h]; push_cast; ring
    · simp only [invCoeff,g,if_neg h]; push_cast; ring
  have e := hsum.tsum_eq
  change TunnellRankin.theta N z=_ at e
  unfold theta thetaK
  rw [e4,e]
  simp only [coeff_cast]
  change _+2*(∑' m : ℕ, (rcount N m:ℂ)*q^m)+_=_
  ring
def Rser (N a k : ℕ) (b u : ℤ) (z : ℂ) : ℂ := ∑' x : ℤ×ℤ,
  Complex.exp (2*Real.pi*Complex.I*z*k*((a*x.1+b*x.2:ℤ)^2+(N:ℂ)*((x.2:ℂ)+(a:ℂ)*u/N)^2)/a)
variable {n : ℕ} {I : Ideal (R n)}
/-- The theta series of an ideal with a uniform basis is the series of its form. -/
theorem thetaI_Rser (hn : 0<n) (hI : IsInv I) (U : Basis n I) (k : ℕ) (z : ℂ) :
    thetaI I (k*z)=Rser n U.a k U.b 0 z := by
  unfold thetaI Rser
  rw [←U.basis.toEquiv.tsum_eq]
  refine tsum_congr (fun X => ?_)
  change normTerm I (k*z) (U.basis X)=_
  unfold normTerm
  congr 1
  have hN : (normI I:ℂ)≠0 := by exact_mod_cast (normI_positive hn I hI.1).ne'
  have ha : ((U.a:ℕ):ℂ)≠0 := by exact_mod_cast U.pos.ne'
  have hd : ((U.a:ℕ):ℂ)*(U.c:ℂ)-(U.b:ℂ)^2=(n:ℂ) := by exact_mod_cast congrArg (fun t:ℤ => (t:ℂ)) U.det
  have e : ((quad (U.a:ℤ) U.b U.c X:ℤ):ℂ)=
      ((((U.a:ℕ):ℤ)*X.1+U.b*X.2:ℤ)^2+(n:ℂ)*((X.2:ℂ)+((U.a:ℕ):ℂ)*((0:ℤ):ℂ)/n)^2)/((U.a:ℕ):ℂ) := by
    rw [eq_div_iff ha]
    unfold quad
    push_cast
    linear_combination (X.2:ℂ)^2*hd
  rw [U.norm X,Int.cast_mul,Int.cast_natCast,e]
  field_simp
end
end TunnellThetaSeries
end

/- TunnellGlobalCount -/
section
namespace TunnellGlobalCount
open TunnellIdealHNF TunnellUniformBasis TunnellSphereCount TunnellFullClassTheta TunnellShell TunnellToric
open TunnellToricClass TunnellThetaSeries TunnellWeightCount TunnellGlueCount TunnellOddTraceHeight
open TunnellGeometricCoefficient TunnellTraceChoices TunnellProperClassGroup Finset
open scoped UpperHalfPlane Classical
noncomputable section
def repS (N : ℕ) : Finset (ℤ×ℤ×ℤ) :=
  let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
  (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) ∧ 0<v.2.1 ∧ 0<v.2.2 ∧
    (v.1*v.2.1*v.2.2)%4=1)
lemma repS_eq (N : ℕ) : repS N=representatives N := by
  ext ⟨a,b,c⟩
  rw [mem_rep]
  simp only [repS,mem_filter,mem_product]
  constructor
  · rintro ⟨-,h,hb,hc,hm⟩; exact ⟨⟨h,hm⟩,hb,hc⟩
  · rintro ⟨⟨h,hm⟩,hb,hc⟩
    exact ⟨⟨in_box h,in_box (by linarith : b^2+a^2+c^2=(N:ℤ)),in_box (by linarith : c^2+a^2+b^2=(N:ℤ))⟩,h,hb,hc,hm⟩
def Gc (N : ℕ) (i : ℕ×ℤ×ℕ×ℤ) : Prop := 0 < i.1 ∧ 0 < i.2.2.1 ∧ i.1.Coprime N ∧ i.2.2.1.Coprime N ∧
  (i.1:ℤ)∣i.2.1^2+N ∧ (i.2.2.1:ℤ)∣i.2.2.2^2+N
def eight (z : ℍ) : ℍ := ⟨8*(z:ℂ),by simpa [Complex.mul_im] using z.im_pos⟩
set_option maxHeartbeats 4000000 in
/-- The family of forms: the product of the two series is the sum of the products of the form series, and
the counts add up to twice the count of glue quaternions. -/
theorem final (N : ℕ) (hs : Squarefree N) (h8 : N%8=3) :
    ∃ (n : ℕ) (D : Fin n → ℕ×ℤ×ℕ×ℤ), (∀ i, Gc N (D i)) ∧
      (∀ z : ℍ, TunnellThetaSeries.theta N z*TunnellThetaSeries.theta N (8*(z:ℂ))=
        ∑ i, Rser N (D i).1 1 (D i).2.1 0 z*Rser N (D i).2.2.1 8 (D i).2.2.2 0 z) ∧
      ∀ m, Odd m → ∑ i, W N (D i) m=2*∑ v∈repS N, ∑ w∈repS N, cnt N m v w := by
  classical
  obtain ⟨v,hv⟩ := shell_nonempty h8
  letI := group hs h8 hv
  letI := classFintype hs h8 hv
  obtain ⟨D,hθ,hW⟩ := total hs h8 hv
  let E := Fintype.equivFin ((ProperIdealClass v)×(ProperIdealClass v))
  let F (a : (ProperIdealClass v)×(ProperIdealClass v)) : ℕ×ℤ×ℕ×ℤ := ((D a).U.a,(D a).U.b,(D a).V.a,(D a).V.b)
  have hcard : (Fintype.card (ProperIdealClass v):ℂ)=((positive N).card:ℂ) := by
    rw [Fintype.card_congr (idealEquiv hs h8 hv),Fintype.card_coe,card_representatives h8]
  refine ⟨_,fun i => F (E.symm i),?_,?_,?_⟩
  · intro i
    have dvd {I : Ideal (R N)} (U : Basis N I) : ((U.a:ℕ):ℤ)∣U.b^2+N := ⟨U.c,by linear_combination -U.det⟩
    exact ⟨(D (E.symm i)).U.pos,(D (E.symm i)).V.pos,(D (E.symm i)).U.cop,(D (E.symm i)).V.cop,
      dvd (D (E.symm i)).U,dvd (D (E.symm i)).V⟩
  · intro z
    have e1 := theta_series N z
    have e8 := theta_series N (eight z)
    change TunnellThetaSeries.theta N (8*(z:ℂ))=_ at e8
    have f1 := full_expansion hs h8 hv z
    have f8 := full_expansion hs h8 hv (eight z)
    rw [hcard] at f1 f8
    rw [e1,e8,←f1,←f8,hθ z (eight z)]
    rw [←E.symm.sum_comp]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have a1 := thetaI_Rser (show 0<N by omega) (D (E.symm i)).hI (D (E.symm i)).U 1 z
    have a8 := thetaI_Rser (show 0<N by omega) (D (E.symm i)).hJ (D (E.symm i)).V 8 z
    rw [Nat.cast_one,one_mul] at a1
    rw [←a1,←a8]
    rfl
  · intro m _
    have e : ∑ i, W N (F (E.symm i)) m=∑ a, weight (D a).U.atPrime (D a).V.atPrime m := by
      rw [E.symm.sum_comp (fun a => W N (F a) m)]
      exact Finset.sum_congr rfl (fun a _ => (weight_eq_W hs h8 (D a).hI (D a).hJ (D a).U (D a).V m).symm)
    rw [e,hW m,repS_eq]
    congr 1
    have g (s t : ↥(representatives N)) : geom N m s.val t.val=cnt N m t.val s.val :=
      geom_eq_cnt h8 (Finset.mem_filter.mp t.property).1 (Finset.mem_filter.mp s.property).1
    simp_rw [g]
    rw [Finset.sum_comm]
    rw [←Finset.sum_coe_sort (representatives N) (fun v => ∑ w∈representatives N, cnt N m v w)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [←Finset.sum_coe_sort (representatives N) (fun w => cnt N m t.val w)]
end
end TunnellGlobalCount
end

open TunnellGlobalCount in
theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2.H3 := by
  intro N hs h8 _
  obtain ⟨n,D,hG,hQ,hW⟩ := final N hs h8
  exact ⟨n,D,hG,hQ,hW⟩
