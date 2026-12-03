-- Adapted from proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.lean of this repository (pull request 8470); changed for the odd case.
-- Adapted from proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H1.lean of this repository (pull request 8467); changed for the odd case.
-- Adapted from proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean of this repository (pull request 8469); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H1_R2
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

/-! # The ideal layer of ℤ[√−n], n ≡ 3 mod 8, with invertibility.
The count `inv_ideal_count` and `ideal_norm_gcd` are proved further below. -/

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

Uses the definitions `rcount` and `InvIdeals` of the ideal layer above.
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
-- The next lemma is adapted from proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean of this repository (pull request 8469).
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

-- The next four sections (TunnellQuaternionLine, TunnellQuaternionLift, TunnellQuaternionModel, TunnellQuaternionOrbit) are adapted from proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean of this repository (pull request 8469).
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

section
/- Fricke transformation of a binary quadratic ideal theta series, via the Jacobi theta function. -/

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

lemma shift_invert (u z : ℂ) (hz : z≠0) :
    shift u (-1/z) = (-I*z)^(1/2:ℂ)*jacobiTheta₂ u z := by
  rw [shift,jacobiTheta₂_functional_equation u z]
  rw [show u*(-1/z)= -(u/z) by ring,jacobiTheta₂_neg_left]
  rw [show (π:ℂ)*I*u^2*(-1/z)= -π*I*u^2/z by ring]
  have h : (-I*z)^(1/2:ℂ)≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by simp) hz))
  field_simp

lemma half_scale {r : ℝ} (hr : 0<r) {w : ℂ} (hw : w≠0) :
    ((r:ℂ)*w)^(1/2:ℂ) = (√r:ℂ)*w^(1/2:ℂ) := by
  have hc : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc hw),Complex.log_ofReal_mul hr hw,add_mul,Complex.exp_add,
    ←Complex.cpow_def_of_ne_zero hw,Complex.ofReal_log hr.le,←Complex.cpow_def_of_ne_zero hc]
  congr 1
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hr.le]
  norm_num

def theta (n a : ℕ) [NeZero a] (b : ℤ) (z : ℂ) : ℂ :=
  ∑ r : ZMod a, shift ((b:ℂ)*r.val/a) (2*a*z)*shift ((r.val:ℂ)/a) (2*n*a*z)

def term (n a : ℕ) (z : ℂ) (uv : ℤ×ℤ) : ℂ :=
  Complex.exp (2*π*I*z*((n:ℂ)*(uv.1:ℂ)^2+(uv.2:ℂ)^2)/a)

def admitted (a : ℕ) (b : ℤ) (uv : ℤ×ℤ) : Prop :=
  (uv.2:ZMod a)=(b:ZMod a)*(uv.1:ZMod a)

private lemma product_sum {f g : ℤ→ℂ} {A B : ℂ} (hf : HasSum f A) (hg : HasSum g B) :
    HasSum (fun v : ℤ×ℤ => f v.1*g v.2) (A*B) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

private lemma half_factors {z : ℂ} (hz : z≠0) (n a : ℕ) [NeZero n] [NeZero a] :
    (-I*(2*n*z/a))^(1/2:ℂ)*(-I*(2*z/a))^(1/2:ℂ)= 2*(√n:ℂ)*(-I*z)/a := by
  have ha : (0:ℝ)<a := Nat.cast_pos.mpr (NeZero.pos a)
  have hn : (0:ℝ)<n := Nat.cast_pos.mpr (NeZero.pos n)
  have he (r : ℝ) (hr : 0<r) : (-I*((r:ℂ)*z))^(1/2:ℂ) = (√r:ℂ)*(-I*z)^(1/2:ℂ) := by
    rw [show -I*((r:ℂ)*z)=(r:ℂ)*(-I*z) by ring,half_scale hr (mul_ne_zero (by simp) hz)]
  rw [show (2:ℂ)*n*z/a= ((2*(n:ℝ)/a:ℝ):ℂ)*z by push_cast; ring,
    show (2:ℂ)*z/a= ((2/(a:ℝ):ℝ):ℂ)*z by push_cast; ring,he _ (by positivity),he _ (by positivity)]
  have hpow : ((-I*z)^(1/2:ℂ))^2 = -I*z := by rw [←Complex.cpow_mul_ofNat]; norm_num
  have hroot : √(2*(n:ℝ)/a)*√(2/(a:ℝ))=2*√n/a := by
    rw [←Real.sqrt_mul (by positivity),show 2*(n:ℝ)/a*(2/a)=(2/a)^2*n by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    ring
  calc
    _ = (((√(2*(n:ℝ)/a)*√(2/(a:ℝ)):ℝ):ℂ))*((-I*z)^(1/2:ℂ))^2 := by push_cast; ring
    _ = _ := by rw [hpow,hroot]; push_cast; ring

lemma theta_invert_packet (n a : ℕ) [NeZero n] [NeZero a] (b : ℤ) {z : ℂ} (hz : z≠0) :
    theta n a b (-1/(4*n*z)) = 2*(√n:ℂ)*(-I*z)/a *
      ∑ r : ZMod a, jacobiTheta₂ ((b:ℂ)*r.val/a) (2*n*z/a) *
        jacobiTheta₂ (-(r.val:ℂ)/a) (2*z/a) := by
  have ha : (a:ℂ)≠0 := by exact_mod_cast NeZero.ne a
  have hn : (n:ℂ)≠0 := by exact_mod_cast NeZero.ne n
  unfold theta
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  rw [show 2*(a:ℂ)*(-1/(4*n*z))= -1/(2*n*z/a) by field_simp; norm_num,
    show 2*(n:ℂ)*a*(-1/(4*n*z))= -1/(2*z/a) by field_simp; norm_num,
    shift_invert _ _ (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn) hz) ha),
    shift_invert _ _ (div_ne_zero (mul_ne_zero (by norm_num) hz) ha),
    neg_div,jacobiTheta₂_neg_left,←half_factors hz n a]
  ring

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

private lemma dual_hsum (n a : ℕ) [NeZero n] [NeZero a] (b : ℤ) {z : ℂ} (hz : 0 < z.im)
    (r : ZMod a) :
    HasSum (fun uv : ℤ×ℤ => ZMod.stdAddChar (r*((b:ZMod a)*(uv.1:ZMod a)-(uv.2:ZMod a)))*term n a z uv)
      (jacobiTheta₂ ((b:ℂ)*r.val/a) (2*n*z/a) * jacobiTheta₂ (-(r.val:ℂ)/a) (2*z/a)) := by
  have hap : (0:ℝ)<a := Nat.cast_pos.mpr (NeZero.pos a)
  have hnp : (0:ℝ)<n := Nat.cast_pos.mpr (NeZero.pos n)
  have hA : 0 < (2*(n:ℂ)*z/a).im := by
    simp [div_eq_mul_inv,Complex.mul_im,Complex.mul_re]; positivity
  have hB : 0 < (2*z/a).im := by
    simp [div_eq_mul_inv,Complex.mul_im,Complex.mul_re]; positivity
  apply (product_sum (hasSum_jacobiTheta₂_term _ hA) (hasSum_jacobiTheta₂_term _ hB)).congr_fun
  rintro ⟨u,v⟩
  rw [show r*((b:ZMod a)*(u:ZMod a)-v)=(((r.val:ℤ)*(b*u-v):ℤ):ZMod a) by push_cast; simp,
    ZMod.stdAddChar_coe]
  simp only [jacobiTheta₂_term,term,←Complex.exp_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
  congr 1
  ring

lemma dual_packet (n a : ℕ) [NeZero n] [NeZero a] (b : ℤ) {z : ℂ} (hz : 0 < z.im) :
    (∑ r : ZMod a, jacobiTheta₂ ((b:ℂ)*r.val/a) (2*n*z/a) * jacobiTheta₂ (-(r.val:ℂ)/a) (2*z/a)) =
      (a:ℂ)*theta n a b z := by
  classical
  apply (hasSum_sum (s:=univ) (fun r _ => dual_hsum n a b hz r)).unique
  apply ((theta_hasSum n a b hz).mul_left (a:ℂ)).congr_fun
  rintro ⟨u,v⟩
  rw [←sum_mul,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar a),ZMod.card]
  unfold admitted
  simp only [sub_eq_zero,eq_comm (a:=(b:ZMod a)*(u:ZMod a))]
  split_ifs <;> simp_all

/- Every binary ideal form (a x+b y)²/a+n y²/a is Fricke-invariant at weight one and level 4n
with the standard multiplier −i. -/
theorem theta_fricke (n a : ℕ) [NeZero n] [NeZero a] (b : ℤ) {z : ℂ} (hz : 0 < z.im) :
    theta n a b (-1/(4*n*z)) = 2*(√n:ℂ)*(-I*z)*theta n a b z := by
  rw [theta_invert_packet n a b (by intro h; simp [h] at hz),dual_packet n a b hz]
  have ha : (a:ℂ)≠0 := by exact_mod_cast NeZero.ne a
  field_simp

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

def inverted (n : ℕ) (hn : 0<n) (z : ℍ) : ℍ := ⟨-1/(4*n*(z:ℂ)),by
  have h : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hq : (0:ℝ)<(4*(n:ℂ)*(z:ℂ)).im := by simpa [Complex.mul_im] using (show 0<4*(n:ℝ)*z.im by positivity)
  have hq' : (4*(n:ℂ)*(z:ℂ))≠0 := fun h => by rw [h] at hq; exact lt_irrefl _ hq
  rw [neg_div,one_div,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_pos hq (Complex.normSq_pos.mpr hq')⟩

theorem ideal_fricke {n : ℕ} (hn : 0<n) (I : Ideal (R n)) (hI : I≠⊥) (z : ℍ) :
    thetaI I (inverted n hn z)= 2*(Real.sqrt n:ℂ)*(-Complex.I*z)*thetaI I z := by
  obtain ⟨s,rfl⟩ := normal_form hn hI
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero s.a := ⟨s.pos_a.ne'⟩
  rw [thetaI,(TunnellIdealThetaExpansion.hnf_hasSum s hn (inverted n hn z).im_pos).tsum_eq,
    thetaI,(TunnellIdealThetaExpansion.hnf_hasSum s hn z.im_pos).tsum_eq]
  exact TunnellIdealTheta.theta_fricke n s.a s.b z.im_pos

theorem full_fricke (z : ℍ) : full hn h2 hv (inverted n (by omega) z) =
    2*(Real.sqrt (n:ℕ):ℂ)*(-Complex.I*z)*full hn h2 hv z := by
  letI := classFintype hn h2 hv
  simp only [full,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun c _ => ideal_fricke (by omega) _ (lift_ne_bot hn h2 hv c).1 z)
end
end TunnellFullClassTheta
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
/- The weight-one Eisenstein kernel with the integer Euler factor applied before summation. -/

namespace TunnellCMRegularized

open Complex Filter Set
open scoped Topology

noncomputable def kernel (s w : ℂ) := w * exp (-2*s*(Real.log ‖w‖ : ℂ))

lemma kernel_mul (s w u : ℂ) : kernel s (w*u) = kernel s w * kernel s u := by
  by_cases hw : w=0
  · simp [hw,kernel]
  by_cases hu : u=0
  · simp [hu,kernel]
  rw [kernel,kernel,kernel,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hu),
    ofReal_add,mul_add,exp_add]
  ring

lemma norm_kernel (s w : ℂ) (hw : w≠0) : ‖kernel s w‖ = ‖w‖^(1-2*s.re) := by
  have hp := norm_pos_iff.mpr hw
  rw [kernel,norm_mul,norm_exp,Real.rpow_def_of_pos hp]
  nth_rw 1 [← Real.exp_log hp]
  rw [← Real.exp_add]
  congr 1
  simp [Complex.mul_re]
  ring

lemma kernel_differentiable (w : ℂ) : Differentiable ℂ (kernel · w) := by
  unfold kernel
  fun_prop

lemma norm_log_error {u : ℂ} (hu : ‖u‖ ≤ 1/2) :
    |Real.log ‖1+u‖-u.re| ≤ ‖u‖^2 := by
  have hi : (1-‖u‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
    linarith
  calc
    _ ≤ ‖log (1+u)-u‖ := by simpa only [sub_re, log_re] using abs_re_le_norm (log (1+u)-u)
    _ ≤ ‖u‖^2 * (1-‖u‖)⁻¹ / 2 := norm_log_one_add_sub_self_le (by linarith)
    _ ≤ ‖u‖^2 * 2 / 2 := by gcongr
    _ = _ := by ring

noncomputable def linearPart (s u : ℂ) := u - 2*s*(u.re : ℂ)

lemma local_error {s u : ℂ} {R : ℝ} (hs : ‖s‖ ≤ R) (hu : ‖u‖ ≤ 1/2)
    (hsmall : 3*R*‖u‖ ≤ 1) :
    ‖kernel s (1+u) - 1 - linearPart s u‖ ≤ (9*R^2+8*R)*‖u‖^2 := by
  have hR := (norm_nonneg s).trans hs
  have hu0 := norm_nonneg u
  let A : ℂ := -2*s*(Real.log ‖1+u‖ : ℂ)
  let B : ℂ := -2*s*(u.re : ℂ)
  have ha : ‖A‖ ≤ 3*R*‖u‖ := by
    have hl : |Real.log ‖1+u‖| ≤ 3/2*‖u‖ :=
      by simpa only [log_re] using (abs_re_le_norm (log (1+u))).trans (norm_log_one_add_half_le_self hu)
    dsimp [A]
    simp only [norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ 2*R*(3/2*‖u‖) := by gcongr
      _ = _ := by ring
  have hAB : ‖A-B‖ ≤ 2*R*‖u‖^2 := by
    dsimp [A,B]
    rw [← mul_sub, ← ofReal_sub]
    simp only [norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
    gcongr
    exact norm_log_error hu
  have e : kernel s (1+u) - 1 - linearPart s u =
      (exp A-1-A) + (A-B) + u*(exp A-1) := by
    unfold kernel linearPart
    dsimp [A,B]
    ring
  rw [e]
  calc
    _ ≤ (‖exp A-1-A‖+‖A-B‖) + ‖u‖*‖exp A-1‖ := by
      rw [← norm_mul]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ((3*R*‖u‖)^2+2*R*‖u‖^2) + ‖u‖*(2*(3*R*‖u‖)) := by
      gcongr
      · exact (norm_exp_sub_one_sub_id_le (ha.trans hsmall)).trans (pow_le_pow_left₀ (norm_nonneg _) ha 2)
      · exact (norm_exp_sub_one_le (ha.trans hsmall)).trans (by gcongr)
    _ = _ := by ring

noncomputable def difference (a : ℕ) (z w s : ℂ) :=
  (a:ℂ)^2 * (kernel s (w+z)-kernel s w) -
    (a:ℂ) * (kernel s (w+(a:ℂ)*z)-kernel s w)

lemma linear_nat (a : ℕ) (s u : ℂ) :
    linearPart s ((a:ℂ)*u) = (a:ℂ)*linearPart s u := by
  simp [linearPart, Complex.mul_re]
  ring

lemma difference_bound {s z w : ℂ} (hw : w≠0) {R : ℝ} (hs : ‖s‖ ≤ R) (a : ℕ)
    (hu : ‖z/w‖ ≤ 1/2) (hv : ‖(a:ℂ)*(z/w)‖ ≤ 1/2)
    (hsu : 3*R*‖z/w‖ ≤ 1) (hsv : 3*R*‖(a:ℂ)*(z/w)‖ ≤ 1) :
    ‖difference a z w s‖ ≤ (((a:ℝ)^2+(a:ℝ)^3)*(9*R^2+8*R)*‖z‖^2) *
      ‖w‖^(-1-2*s.re) := by
  let u := z/w
  let err (v : ℂ) := kernel s (1+v) - 1 - linearPart s v
  have e : difference a z w s = kernel s w * ((a:ℂ)^2*err u-(a:ℂ)*err ((a:ℂ)*u)) := by
    have e₁ : w+z = w*(1+u) := by dsimp [u]; field_simp
    have e₂ : w+(a:ℂ)*z = w*(1+(a:ℂ)*u) := by dsimp [u]; field_simp
    unfold difference
    rw [e₁,e₂,kernel_mul,kernel_mul]
    dsimp [err]
    rw [linear_nat]
    ring
  have h₁ := local_error hs hu hsu
  have h₂ := local_error hs hv hsv
  rw [e,norm_mul,norm_kernel _ _ hw]
  calc
    _ ≤ ‖w‖^(1-2*s.re) * ((a:ℝ)^2 * ((9*R^2+8*R)*‖u‖^2) +
        (a:ℝ) * ((9*R^2+8*R)*‖(a:ℂ)*u‖^2)) := by
      gcongr
      apply (norm_sub_le _ _).trans
      simp only [norm_mul,norm_pow,Complex.norm_natCast]
      gcongr
      simpa only [norm_mul,Complex.norm_natCast] using h₂
    _ = _ := by
      have hp := norm_pos_iff.mpr hw
      have he : (-1-2*s.re)=(1-2*s.re)-2 := by ring
      simp only [u,norm_div,norm_mul,Complex.norm_natCast]
      rw [he,Real.rpow_sub hp (1-2*s.re) 2,Real.rpow_ofNat]
      ring

def domain : Set ℂ := {s | 3/4 < s.re}

lemma domain_open : IsOpen domain := isOpen_lt continuous_const continuous_re

theorem regularized_summable (L : PeriodPair) (a : ℕ) (z : ℂ) :
    SummableLocallyUniformlyOn (fun (w : L.lattice) => difference a z w) domain := by
  apply SummableLocallyUniformlyOn.of_locally_bounded_eventually domain_open
  intro K hK hc
  obtain ⟨R₀,hR₀⟩ := hc.exists_bound_of_continuousOn (continuous_id (X := ℂ)).continuousOn
  let R := max R₀ 1
  have hR : 0 ≤ R := le_trans (by norm_num : (0:ℝ)≤1) (le_max_right _ _)
  let C := ((a:ℝ)^2+(a:ℝ)^3)*(9*R^2+8*R)*‖z‖^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨fun w => C*‖(w:ℂ)‖^(-5/2:ℝ),
    (ZLattice.summable_norm_rpow L.lattice _ (by simp; norm_num)).mul_left _, ?_⟩
  have htop : Tendsto (fun w : L.lattice => ‖(w:ℂ)‖) cofinite atTop :=
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding L.isClosed_lattice.isClosedEmbedding_subtypeVal
  have ht : Tendsto (fun w : L.lattice => ‖z/(w:ℂ)‖) cofinite (𝓝 0) := by
    simp only [norm_div]
    exact tendsto_const_nhds.div_atTop htop
  have ht' : Tendsto (fun w : L.lattice => ‖(a:ℂ)*(z/(w:ℂ))‖) cofinite (𝓝 0) := by
    simpa only [norm_mul,mul_zero] using ht.const_mul ‖(a:ℂ)‖
  have hu := ht.eventually_le_const (by norm_num : (0:ℝ)<1/2)
  have hv := ht'.eventually_le_const (by norm_num : (0:ℝ)<1/2)
  have hsu : ∀ᶠ w : L.lattice in cofinite, 3*R*‖z/(w:ℂ)‖ ≤ 1 :=
    ((ht.const_mul (3*R)).eventually_le_const (by simp))
  have hsv : ∀ᶠ w : L.lattice in cofinite, 3*R*‖(a:ℂ)*(z/(w:ℂ))‖ ≤ 1 :=
    ((ht'.const_mul (3*R)).eventually_le_const (by simp))
  filter_upwards [hu,hv,hsu,hsv,htop.eventually_ge_atTop 1] with w h1 h2 h3 h4 hw
  intro s hs
  have hsR : ‖s‖ ≤ R := (hR₀ s hs).trans (le_max_left _ _)
  apply (difference_bound (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hw)) hsR a h1 h2 h3 h4).trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact Real.rpow_le_rpow_of_exponent_le hw (by have := hK hs; change 3/4 < s.re at this; linarith)

noncomputable def regularized (L : PeriodPair) (a : ℕ) (z s : ℂ) :=
  ∑' w : L.lattice, difference a z w s

theorem regularized_holomorphic (L : PeriodPair) (a : ℕ) (z : ℂ) :
    DifferentiableOn ℂ (regularized L a z) domain := by
  apply (regularized_summable L a z).differentiableOn domain_open
  intro w s _
  unfold difference kernel
  fun_prop

open scoped ComplexConjugate

lemma kernel_one (w : ℂ) : kernel 1 w = conj (w⁻¹) := by
  by_cases hw : w = 0
  · simp [hw,kernel]
  have hp := norm_pos_iff.mpr hw
  have e : (-2:ℂ)*1*(Real.log ‖w‖ : ℂ) = (↑(-2*Real.log ‖w‖ : ℝ):ℂ) := by push_cast; ring
  rw [kernel,e,← Complex.ofReal_exp,show (-2:ℝ)*Real.log ‖w‖ = -(Real.log ‖w‖ * 2) by ring,
    Real.exp_neg,Real.exp_mul,Real.exp_log hp,Real.rpow_ofNat,← normSq_eq_norm_sq,Complex.inv_def]
  simp

lemma shifted_summable (L : PeriodPair) (z s : ℂ) (hs : 3/2<s.re) :
    Summable (fun w : L.lattice => kernel s (w+z)) := by
  have he : 1-2*s.re < -2 := by linarith
  apply Summable.of_norm
  apply (ZLattice.summable_norm_sub_rpow L.lattice (1-2*s.re) (by simpa using he) (-z)).congr
  intro w
  simp only [sub_neg_eq_add]
  by_cases h : (w:ℂ)+z=0
  · rw [h]
    simp [kernel,Real.zero_rpow (show 1-2*s.re≠0 by linarith)]
  · exact (norm_kernel _ _ h).symm

lemma unshifted_zero (L : PeriodPair) (s : ℂ) : ∑' w : L.lattice, kernel s w = 0 := by
  have h := (Equiv.neg L.lattice).tsum_eq (fun w : L.lattice => kernel s w)
  simp only [Equiv.neg_apply,Submodule.coe_neg] at h
  have hneg (w : ℂ) : kernel s (-w) = -(kernel s w) := by simp [kernel]
  simp only [hneg,tsum_neg] at h
  linear_combination -h/2

lemma shifted_period (L : PeriodPair) (z s : ℂ) (l : L.lattice) :
    (∑' w : L.lattice, kernel s (w+(z+l))) = ∑' w : L.lattice, kernel s (w+z) := by
  convert (Equiv.addRight l).tsum_eq (fun w : L.lattice => kernel s (w+z)) using 2 with w
  congr 1
  simp [add_left_comm,add_comm,add_assoc]

theorem regularized_large (L : PeriodPair) (a : ℕ) (z s : ℂ) (hs : 3/2<s.re)
    (hz : ((a:ℂ)-1)*z ∈ L.lattice) :
    regularized L a z s = ((a:ℂ)^2-(a:ℂ)) * ∑' w : L.lattice, kernel s (w+z) := by
  let l : L.lattice := ⟨((a:ℂ)-1)*z,hz⟩
  have he : (a:ℂ)*z=z+l := by dsimp [l]; ring
  have h₀ : Summable fun w : L.lattice => kernel s w := by
    simpa using shifted_summable L 0 s hs
  have h := (((shifted_summable L z s hs).hasSum.sub h₀.hasSum).mul_left ((a:ℂ)^2)).sub
    (((shifted_summable L ((a:ℂ)*z) s hs).hasSum.sub h₀.hasSum).mul_left (a:ℂ))
  rw [show regularized L a z s = _ from h.tsum_eq,unshifted_zero,he,shifted_period]
  ring

end TunnellCMRegularized
end

section
/- Jacobi characters of conductor d and 4d, for squarefree d congruent to one modulo four. -/

namespace TunnellTwistCharacter

lemma primitive_of_witness {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hw : ∀ p : ℕ, p.Prime → p ∣ N → ∃ a : ℕ, a ≡ 1 [MOD N/p] ∧ χ a = -1) :
    χ.IsPrimitive := by
  change χ.conductor = N
  by_contra h
  obtain ⟨q,heq⟩ := χ.conductor_dvd_level
  have hq : q ≠ 1 := by rintro rfl; simp_all
  obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd hq
  have hn : N = (χ.conductor*r)*p := heq.trans (by rw [hr]; ring)
  have hdiv : N/p = χ.conductor*r := (congrArg (· / p) hn).trans (Nat.mul_div_cancel _ hp.pos)
  obtain ⟨a,ha,hval⟩ := hw p hp (hn ▸ dvd_mul_left _ _)
  have hunit : IsUnit (a : ZMod N) := by
    by_contra hu
    rw [χ.map_nonunit hu] at hval
    norm_num at hval
  have hsmall : (a : ZMod χ.conductor) = 1 := by
    have h := ha.of_dvd (show χ.conductor ∣ N/p by rw [hdiv]; exact dvd_mul_right _ _)
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hc := ((ZMod.isUnit_iff_coprime a N).mp hunit).isCoprime
  have hv := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter χ.conductor_dvd_level hc
  rw [χ.changeLevel_primitiveCharacter] at hv
  simp only [Int.cast_natCast] at hv
  rw [hsmall,map_one,hval] at hv
  norm_num at hv

lemma jacobi_congr {a b d : ℕ} (h : a ≡ b [MOD d]) : jacobiSym a d = jacobiSym b d := by
  apply jacobiSym.mod_left'
  exact_mod_cast h

lemma jacobi_pred {n : ℕ} (hn : 0<n) (k : ℕ) (hk : 0<k) :
    jacobiSym ((k*n-1:ℕ):ℤ) n = jacobiSym (-1) n := by
  apply jacobiSym.mod_left'
  rw [Nat.cast_sub (Nat.mul_pos hk hn)]
  push_cast
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-k,by ring⟩

lemma nonresidue_witness {n : ℕ} (hn : Odd n) (hs : Squarefree n) (k : ℕ) (hk : k=1 ∨ k=4)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    ∃ a : ℕ, a ≡ 1 [MOD k*n/p] ∧ a ≡ 1 [MOD k] ∧ jacobiSym a n = -1 := by
  have ht : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hpn)
  have hk8 : p.Coprime k := by
    have hc := hp.coprime_iff_not_dvd.mpr (fun h => ht ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    rcases hk with rfl|rfl
    · exact Nat.coprime_one_right p
    · exact hc.pow_right 2
  obtain ⟨v,hv⟩ := hpn
  have hpv : p.Coprime v := Nat.coprime_of_squarefree_mul (hv ▸ hs)
  have hv0 : v ≠ 0 := by rintro rfl; simp_all
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using ht)
  obtain ⟨a,hab,ha1⟩ := Nat.chineseRemainder (Nat.coprime_mul_iff_right.mpr ⟨hk8,hpv⟩) b.val 1
  have htk : a ≡ 1 [MOD k] := ha1.of_dvd (dvd_mul_right ..)
  have hv1 : a ≡ 1 [MOD v] := ha1.of_dvd (dvd_mul_left ..)
  have hj : jacobiSym a p = -1 := by
    rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym]
    simpa only [ZMod.natCast_eq_natCast_iff, Int.cast_natCast,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hab,ZMod.natCast_zmod_val] using hb
  refine ⟨a, ?_, htk, ?_⟩
  · convert ha1 using 1
    rw [hv,show k*(p*v) = (k*v)*p by ring, Nat.mul_div_cancel _ hp.pos]
  · rw [hv,jacobiSym.mul_right' _ hp.ne_zero hv0,hj,jacobi_congr hv1]
    simp

noncomputable def oddCharacter (n : ℕ) [NeZero n] : DirichletCharacter ℂ n where
  toFun z := (jacobiSym z.val n : ℂ)
  map_one' := by
    rw [ZMod.val_one_eq_one_mod,jacobi_congr (Nat.mod_modEq 1 n)]
    simp
  map_mul' a b := by
    rw [ZMod.val_mul,jacobi_congr (Nat.mod_modEq _ n),Nat.cast_mul,jacobiSym.mul_left]
    push_cast
    rfl
  map_nonunit' a ha := by
    have h : ¬a.val.Coprime n := fun hc => ha (by
      simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr hc)
    have hz : jacobiSym a.val n = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime,Int.gcd_natCast_natCast]
      exact h
    rw [hz]
    norm_num

lemma oddCharacter_apply_nat (n : ℕ) [NeZero n] (m : ℕ) :
    oddCharacter n (m : ZMod n) = (jacobiSym m n : ℂ) := by
  change (jacobiSym (m : ZMod n).val n : ℂ) = _
  rw [ZMod.val_natCast,jacobi_congr (Nat.mod_modEq m n)]

lemma oddCharacter_quadratic (n : ℕ) [NeZero n] : (oddCharacter n).IsQuadratic := by
  intro a
  change (jacobiSym a.val n : ℂ) = 0 ∨ (jacobiSym a.val n : ℂ) = 1 ∨ (jacobiSym a.val n : ℂ) = -1
  exact_mod_cast jacobiSym.trichotomy a.val n

lemma oddCharacter_odd {n : ℕ} [NeZero n] (hn : n%4=3) : (oddCharacter n).Odd := by
  have hz : (-1 : ZMod n) = ((1*n-1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega)]
    simp
  change oddCharacter n (-1) = -1
  rw [hz,oddCharacter_apply_nat,jacobi_pred (by omega) 1 one_pos,
    jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_three_mod_four hn]
  norm_num

lemma oddCharacter_ne_one {n : ℕ} [NeZero n] (hn : n%4=3) : oddCharacter n≠1 := by
  intro h
  have e := oddCharacter_odd hn
  rw [DirichletCharacter.Odd,h,MulChar.one_apply (by simp)] at e
  norm_num at e

theorem oddCharacter_primitive {n : ℕ} [NeZero n] (hn : n%4=3) (hs : Squarefree n) :
    (oddCharacter n).IsPrimitive := by
  apply primitive_of_witness
  intro p hp hpn
  obtain ⟨a,ha,_,hj⟩ := nonresidue_witness (Nat.odd_iff.mpr (by omega)) hs 1 (Or.inl rfl) hp hpn
  refine ⟨a,by simpa only [one_mul] using ha,?_⟩
  rw [oddCharacter_apply_nat,hj]
  norm_num

lemma zmod_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) [NeZero N] (f : ℕ → M) :
    ∑ j : ZMod N, f j.val = ∑ j ∈ Finset.range N, f j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  exact (Finset.sum_range f).symm

end TunnellTwistCharacter
end

section
/- A weight-one Eisenstein lattice sum for the Rankin integral. Its auxiliary finite
difference removes the convergence restriction at the central point. -/

namespace TunnellRankinEisenstein

open Complex TunnellCMRegularized TunnellRankin TunnellTwistCharacter Set Finset
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology

/- The physical lattice coordinates have horizontal period N and vertical period N·kz.
The conjugate periods allow the regularized holomorphic parameter s to retain the
denominator cz+t at s=1. -/
def periods (k : ℕ) [NeZero k] (z : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := (k:ℂ)*conj (z:ℂ)
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro x y h
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    have hk : (k:ℝ)≠0 := by exact_mod_cast NeZero.ne k
    simp [Complex.mul_im,Complex.mul_re,hk,z.im_pos.ne'] at hi
    simp_all

def aux (N : ℕ) := N+1

lemma aux_ne (N : ℕ) [NeZero N] : (aux N:ℂ)^2-(aux N:ℂ)≠0 := by
  have h : 0 < N := NeZero.pos N
  unfold aux
  push_cast
  have hn : (N:ℂ)≠0 := by exact_mod_cast h.ne'
  rw [show ((N:ℂ)+1)^2-((N:ℂ)+1)=(N:ℂ)*((N:ℂ)+1) by ring]
  exact mul_ne_zero hn (by exact_mod_cast Nat.succ_ne_zero N)

noncomputable def regular (N k : ℕ) [NeZero N] [NeZero k] (χ : ZMod N → ℂ) (z : ℍ) (s : ℂ) : ℂ :=
  (∑ r : ZMod N, χ r*regularized (periods k z) (aux N) ((r.val:ℂ)/N) s) /
    ((aux N:ℂ)^2-(aux N:ℂ))

theorem regular_analytic (N k : ℕ) [NeZero N] [NeZero k] (χ : ZMod N → ℂ) (z : ℍ) :
    AnalyticOnNhd ℂ (regular N k χ z) domain := by
  apply DifferentiableOn.analyticOnNhd _ domain_open
  apply DifferentiableOn.div_const
  apply DifferentiableOn.fun_sum
  intro r _
  exact (regularized_holomorphic _ _ _).const_mul _

theorem regular_large (N k : ℕ) [NeZero N] [NeZero k] (χ : ZMod N → ℂ) (z : ℍ)
    {s : ℂ} (hs : 3/2<s.re) :
    regular N k χ z s=∑ r : ZMod N, χ r * ∑' j:ℤ×ℤ,
      kernel s ((j.1:ℂ)+(j.2:ℂ)*((k:ℂ)*conj (z:ℂ))+(r.val:ℂ)/N) := by
  classical
  rw [regular,div_eq_iff (aux_ne N),sum_mul]
  apply sum_congr rfl
  intro r _
  have he : ((aux N:ℂ)-1)*((r.val:ℂ)/N)∈(periods k z).lattice := by
    apply PeriodPair.mem_lattice.mpr
    refine ⟨(r.val:ℤ),0,?_⟩
    simp only [periods,aux,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Int.cast_natCast,Int.cast_zero,zero_mul,mul_one,add_zero]
    have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
    field_simp [hN]
  rw [regularized_large _ _ _ _ hs he]
  have es := (periods k z).latticeEquivProd.symm.toEquiv.tsum_eq
    (fun w : (periods k z).lattice => kernel s ((w:ℂ)+(r.val:ℂ)/N))
  have eh (j : ℤ×ℤ) : ((periods k z).latticeEquivProd.symm.toEquiv j:ℂ)=
      (j.1:ℂ)+(j.2:ℂ)*((k:ℂ)*conj (z:ℂ)) := by
    change ((periods k z).latticeEquivProd.symm j:ℂ)=_
    rw [PeriodPair.latticeEquiv_symm_apply]
    simp [periods]
  rw [←es]
  simp only [eh]
  ring

end TunnellRankinEisenstein
end

section
/- Discrete Fourier transformation of the horizontal rows of the central Eisenstein series. -/
namespace TunnellRankinCotangent
open Complex Finset TunnellRankin UpperHalfPlane
open scoped Real
noncomputable section

def q (z : ℂ) := Complex.exp (2*Real.pi*Complex.I*z)

def row {N : ℕ} [NeZero N] (χ : ZMod N→ℂ) (z : ℂ) :=
  ∑ r : ZMod N,χ r*((Real.pi:ℂ)*Complex.cot (Real.pi*(z+(r.val:ℂ)/N)))

lemma exp_mul_char {N : ℕ} [NeZero N] (r : ZMod N) (k : ℕ) (z : ℂ) :
    (q (z+(r.val:ℂ)/N))^k = ZMod.stdAddChar (r*(k:ZMod N))*(q z)^k := by
  rw [show r*(k:ZMod N)=(((r.val:ℤ)*(k:ℤ):ℤ):ZMod N) by push_cast; simp,ZMod.stdAddChar_coe]
  simp only [q,←Complex.exp_nat_mul,Int.cast_mul,Int.cast_natCast,←Complex.exp_add]
  congr 1
  ring

lemma finite_dft {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic) (k : ℕ) :
    ∑ r : ZMod N,χ r*ZMod.stdAddChar (r*(k:ZMod N))=χ k*gaussSum χ ZMod.stdAddChar := by
  simpa only [ZMod.dft_apply,mul_neg,neg_neg,smul_eq_mul,hq.inv,mul_comm] using
    hχ.fourierTransform_eq_inv_mul_gaussSum (-(k:ZMod N))

lemma row_qExpansion {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hq : χ.IsQuadratic) (hnt : χ≠1) (z : ℍ) :
    row χ z = (-2*Real.pi*Complex.I*gaussSum χ ZMod.stdAddChar) * ∑' k : ℕ,χ k*(q z)^k := by
  classical
  let e (r : ZMod N) : ℍ := ⟨(z:ℂ)+(r.val:ℂ)/N,by
    change 0 < ((z:ℂ) + ((r.val:ℕ):ℂ)/(N:ℂ)).im
    simp only [Complex.add_im,Complex.div_im,Complex.natCast_im,mul_zero,zero_mul,sub_zero,zero_div,add_zero]
    exact z.im_pos⟩
  have es (r : ZMod N) : ‖q (e r)‖<1 := norm_exp_two_pi_I_lt_one _
  have eg (r : ZMod N) := (hasSum_geometric_of_norm_lt_one (es r)).summable
  have hgeom (r : ZMod N) : Summable (fun k : ℕ => χ r*(q (e r))^k) := (eg r).mul_left _
  have he (r : ZMod N) : (Real.pi:ℂ)*Complex.cot (Real.pi*(e r:ℂ)) =
      Real.pi*Complex.I-2*Real.pi*Complex.I*∑' k : ℕ,(q (e r))^k := pi_mul_cot_pi_q_exp _
  change ∑ r, χ r*((Real.pi:ℂ)*Complex.cot (Real.pi*(e r:ℂ))) = _
  simp only [he,mul_sub,sum_sub_distrib,←sum_mul,χ.sum_eq_zero_of_ne_one hnt,zero_mul,zero_sub]
  have e1 (r : ZMod N) : χ r*(2*Real.pi*Complex.I*∑' k : ℕ,q (e r)^k) =
      (2*Real.pi*Complex.I)*∑' k : ℕ,χ r*q (e r)^k := by rw [tsum_mul_left]; ring
  simp only [e1,←mul_sum]
  rw [←Summable.tsum_finsetSum (fun r _ => hgeom r)]
  have hk (k : ℕ) : ∑ r,χ r*q (e r)^k=gaussSum χ ZMod.stdAddChar*(χ (k:ZMod N)*(q z)^k) := by
    simp only [e,exp_mul_char,←mul_assoc,←sum_mul,finite_dft hχ hq]
    ring
  simp only [hk,tsum_mul_left]
  ring

end
end TunnellRankinCotangent
end

section
/- Evaluation of the horizontal fibers of the regularization at the critical point. -/
namespace TunnellRankinEisenstein
open Complex TunnellCMRegularized Finset Set TunnellRankinCotangent
open scoped ComplexConjugate Topology
noncomputable section

def cotValue (x : ℂ) : ℂ := Real.pi * cot (Real.pi * x)

lemma cotValue_add_nat (x : ℂ) (m : ℕ) : cotValue (x+m) = cotValue x := by
  have he (w : ℂ) : cot w = (tan w)⁻¹ := by simp [Complex.cot,Complex.tan]
  simp only [cotValue,he,show (Real.pi:ℂ)*(x+(m:ℂ))=Real.pi*x+(m:ℂ)*Real.pi by ring,
    Complex.tan_add_nat_mul_pi]

lemma cotPairs {x : ℂ} (hx : x=0 ∨ x∈integerComplement) :
    HasSum (fun n : ℕ+ => (x-(n.val:ℂ))⁻¹+(x+(n.val:ℂ))⁻¹) (cotValue x-x⁻¹) := by
  rcases hx with rfl | hx
  · simpa [cotValue,Complex.cot] using (hasSum_zero (ι:=ℕ+) (M:=ℂ))
  have hs : Summable (fun n : ℕ+ => (x-(n.val:ℂ))⁻¹+(x+(n.val:ℂ))⁻¹) := by
    rw [summable_pnat_iff_summable_succ (f:=fun n : ℕ => (x-(n:ℂ))⁻¹+(x+(n:ℂ))⁻¹)]
    simpa [cotTerm] using summable_cotTerm hx
  apply hs.hasSum_iff.mpr
  have h := cot_series_rep hx
  simp only [one_div] at h
  exact eq_sub_iff_add_eq.mpr (by simpa only [cotValue,add_comm] using h.symm)

def centralFiber (a : ℕ) (t x : ℂ) (j : ℤ) : ℂ :=
  (a:ℂ)^2 * ((t+x+j)⁻¹ - (t+j)⁻¹) -
    (a:ℂ) * ((t+(a:ℂ)*x+j)⁻¹ - (t+j)⁻¹)

lemma tsum_symmetric (F : ℤ→ℂ) (hF : Summable F) :
    ∑' j, F j = F 0 + ∑' n : ℕ+, (F (-(n.val:ℤ))+F (n.val:ℤ)) := by
  have hp : Summable (fun n : ℕ+ => F (n.val:ℤ)) := hF.comp_injective (Nat.cast_injective.comp PNat.coe_injective)
  have hn : Summable (fun n : ℕ+ => F (-(n.val:ℤ))) := hF.comp_injective (neg_injective.comp (Nat.cast_injective.comp PNat.coe_injective))
  rw [tsum_int_eq_zero_add_tsum_pnat hF, Summable.tsum_add hn hp]
  ring

lemma critical_fiber (a : ℕ) (t x : ℂ) (ht : t=0 ∨ t∈integerComplement)
    (hx : t+x=0 ∨ t+x∈integerComplement) (hax : t+(a:ℂ)*x=0 ∨ t+(a:ℂ)*x∈integerComplement)
    (hs : Summable (centralFiber a t x)) :
    ∑' j, centralFiber a t x j =
      (a:ℂ)^2*(cotValue (t+x)-cotValue t) -
        (a:ℂ)*(cotValue (t+(a:ℂ)*x)-cotValue t) := by
  have h := (((cotPairs hx).sub (cotPairs ht)).mul_left ((a:ℂ)^2)).sub
    (((cotPairs hax).sub (cotPairs ht)).mul_left (a:ℂ))
  rw [tsum_symmetric _ hs]
  have hh : (∑' n : ℕ+, (centralFiber a t x (-(n.val:ℤ))+centralFiber a t x (n.val:ℤ))) = _ :=
    (h.congr_fun (g:=fun n : ℕ+ => centralFiber a t x (-(n.val:ℤ))+centralFiber a t x (n.val:ℤ)) (by
      intro n
      simp only [centralFiber,Int.cast_neg,Int.cast_natCast,sub_eq_add_neg]
      <;> ring)).tsum_eq
  rw [hh]
  simp [centralFiber]
  ring

end
end TunnellRankinEisenstein
end

section
/- The cotangent value of the odd Hurwitz zeta function at s = 1. -/
namespace TunnellRankinEisenstein
open Complex TunnellCMRegularized Filter Set HurwitzZeta
open scoped Topology ComplexConjugate
noncomputable section

lemma horizontal_locally (a : ℕ) (z : ℂ) :
    SummableLocallyUniformlyOn (fun (w : ℤ) => difference a z w) domain := by
  apply SummableLocallyUniformlyOn.of_locally_bounded_eventually domain_open
  intro K hK hc
  obtain ⟨R₀,hR₀⟩ := hc.exists_bound_of_continuousOn (continuous_id (X := ℂ)).continuousOn
  let R := max R₀ 1
  have hR : 0 ≤ R := le_trans (by norm_num : (0:ℝ)≤1) (le_max_right _ _)
  let C := ((a:ℝ)^2+(a:ℝ)^3)*(9*R^2+8*R)*‖z‖^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨fun w => C*|(w:ℝ)|^(-5/2:ℝ),
    (by simpa only [neg_div] using (Real.summable_abs_int_rpow (b:=5/2) (by norm_num)).mul_left C), ?_⟩
  have htop : Tendsto (fun w : ℤ => ‖(w:ℂ)‖) cofinite atTop := by
    exact tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding Complex.isClosedEmbedding_intCast
  have ht : Tendsto (fun w : ℤ => ‖z/(w:ℂ)‖) cofinite (𝓝 0) := by
    simp only [norm_div]
    exact tendsto_const_nhds.div_atTop htop
  have ht' : Tendsto (fun w : ℤ => ‖(a:ℂ)*(z/(w:ℂ))‖) cofinite (𝓝 0) := by
    simpa only [norm_mul,mul_zero] using ht.const_mul ‖(a:ℂ)‖
  have hu := ht.eventually_le_const (by norm_num : (0:ℝ)<1/2)
  have hv := ht'.eventually_le_const (by norm_num : (0:ℝ)<1/2)
  have hsu : ∀ᶠ w : ℤ in cofinite, 3*R*‖z/(w:ℂ)‖ ≤ 1 :=
    ((ht.const_mul (3*R)).eventually_le_const (by simp))
  have hsv : ∀ᶠ w : ℤ in cofinite, 3*R*‖(a:ℂ)*(z/(w:ℂ))‖ ≤ 1 :=
    ((ht'.const_mul (3*R)).eventually_le_const (by simp))
  filter_upwards [hu,hv,hsu,hsv,htop.eventually_ge_atTop 1] with w h1 h2 h3 h4 hw
  intro s hs
  have hsR : ‖s‖ ≤ R := (hR₀ s hs).trans (le_max_left _ _)
  rw [← Complex.norm_intCast]
  apply (difference_bound (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hw)) hsR a h1 h2 h3 h4).trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact Real.rpow_le_rpow_of_exponent_le hw (by have := hK hs; change 3/4 < s.re at this; linarith)

def horizontal (a : ℕ) (z s : ℂ) := ∑' j : ℤ, difference a z j s

lemma horizontal_analytic (a : ℕ) (z : ℂ) : AnalyticOnNhd ℂ (horizontal a z) domain := by
  apply DifferentiableOn.analyticOnNhd _ domain_open
  apply (horizontal_locally a z).differentiableOn domain_open
  intro w s _
  unfold difference kernel
  fun_prop

lemma kernel_real (s : ℂ) (w : ℝ) :
    kernel s (w:ℂ)=(SignType.sign w:ℂ)/((|w|:ℝ):ℂ)^(2*s-1) := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have hp : 0 < -w := neg_pos.mpr hw
    rw [kernel,abs_of_neg hw,sign_neg hw,Complex.norm_real,Real.norm_eq_abs,abs_of_neg hw,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'),←Complex.ofReal_log hp.le,
      div_eq_mul_inv,←Complex.exp_neg]
    simp only [SignType.coe_neg,SignType.coe_one]
    rw [show -((Real.log (-w):ℂ)*(2*s-1)) = -2*s*(Real.log (-w):ℂ)+(Real.log (-w):ℂ) by ring,
      Complex.exp_add,←Complex.ofReal_exp,Real.exp_log hp]
    push_cast
    ring
  · simp [kernel]
  · rw [kernel,abs_of_pos hw,sign_pos hw,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'),←Complex.ofReal_log hw.le,
      div_eq_mul_inv,←Complex.exp_neg]
    simp only [SignType.coe_one]
    rw [show -((Real.log w:ℂ)*(2*s-1)) = -2*s*(Real.log w:ℂ)+(Real.log w:ℂ) by ring,
      Complex.exp_add,←Complex.ofReal_exp,Real.exp_log hw]
    ring

lemma shifted_hurwitz (x : ℝ) {s : ℂ} (hs : 1<s.re) :
    HasSum (fun j : ℤ => kernel s ((j:ℂ)+(x:ℂ))) (2*hurwitzZetaOdd x (2*s-1)) := by
  have h := (hasSum_int_hurwitzZetaOdd x (s:=2*s-1) (by simp [Complex.mul_re]; linarith)).mul_left (2:ℂ)
  apply h.congr_fun
  intro j
  rw [show (j:ℂ)+(x:ℂ)=((j+x:ℝ):ℂ) by push_cast; rfl,kernel_real]
  ring

end
end TunnellRankinEisenstein
end

section
/- The positive vertical rows of the central Rankin Eisenstein series recover the
quadratic ideal-counting theta series. -/
namespace TunnellRankinCotangent
open Complex Finset TunnellRankin TunnellTwistCharacter UpperHalfPlane
noncomputable section

lemma lambert (w : ℕ→ℤ) (hw : ∀ b, ‖(w b:ℂ)‖≤1) {r : ℂ} (hr : ‖r‖ < 1) :
    (∑' a : ℕ+, ∑' b : ℕ+, (w b : ℂ)*r^((a:ℕ)*(b:ℕ))) =
      ∑' m : ℕ, ((∑ e∈m.divisors, w e : ℤ) : ℂ)*r^m := by
  let F (x : ℕ+×ℕ+) := (w x.2:ℂ)*r^((x.1:ℕ)*(x.2:ℕ))
  have hsum : Summable F := by
    have h : Summable (fun x : ℕ+×ℕ+ => ‖r‖^((x.1:ℕ)*(x.2:ℕ))) := by
      simpa using (summable_prod_mul_pow 0 (r:=‖r‖) (by simpa using hr))
    apply h.of_norm_bounded
    intro x
    exact (norm_mul _ _).trans_le (by rw [norm_pow]; exact mul_le_of_le_one_left (by positivity) (hw _))
  change (∑' a : ℕ+, ∑' b : ℕ+, F (a,b)) = _
  have hS : Summable (fun x => F (sigmaAntidiagonalEquivProd x)) := sigmaAntidiagonalEquivProd.summable_iff.mpr hsum
  rw [← hsum.tsum_prod, ←sigmaAntidiagonalEquivProd.tsum_eq F, hS.tsum_sigma,
    ←tsum_pnat_eq_tsum_of_eq_zero (f:=fun m : ℕ => ((∑ e∈m.divisors, w e : ℤ):ℂ)*r^m) (by simp)]
  apply tsum_congr
  intro n
  rw [tsum_fintype]
  simp only [sigmaAntidiagonalEquivProd,F,Equiv.coe_fn_mk,divisorsAntidiagonalFactors,PNat.mk_coe,
    Nat.mem_divisorsAntidiagonal,Finset.univ_eq_attach,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_attach _ (fun p : ℕ×ℕ => (w p.2:ℂ)*r^(p.1*p.2)),
    Nat.sum_divisorsAntidiagonal' (fun x y => (w y:ℂ)*r^(x*y))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hi)]

def multiple (a : ℕ+) (z : ℍ) : ℍ :=
  ⟨(a.val:ℂ)*(z:ℂ), by simpa [Complex.mul_im] using z.im_pos⟩

end
end TunnellRankinCotangent
end

section
/- The explicit central specialization of the Rankin Eisenstein lattice. -/
namespace TunnellRankinEisenstein
open Complex TunnellCMRegularized TunnellRankin TunnellRankinCotangent Finset Set TunnellTwistCharacter
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology

noncomputable section

def coord (k : ℕ) (z : ℍ) (c : ℤ) : ℂ := (c:ℂ)*((k:ℂ)*(z:ℂ))
def offset {N : ℕ} (r : ZMod N) : ℂ := (r.val:ℂ)/N

def centralIndex (k : ℕ) [NeZero k] (z : ℍ) : ℤ×ℤ ≃ (periods k z).lattice :=
  (Equiv.prodComm ℤ ℤ).trans (periods k z).latticeEquivProd.symm.toEquiv

lemma centralIndex_val (k : ℕ) [NeZero k] (z : ℍ) (p : ℤ×ℤ) :
    (centralIndex k z p:ℂ)=(p.2:ℂ)+(p.1:ℂ)*((k:ℂ)*conj (z:ℂ)) := by
  change ((periods k z).latticeEquivProd.symm (p.2,p.1):ℂ)=_
  rw [PeriodPair.latticeEquiv_symm_apply]
  simp [periods]

lemma difference_index {N k : ℕ} [NeZero N] [NeZero k] (z : ℍ) (r : ZMod N) (p : ℤ×ℤ) :
    difference (aux N) (offset r) (centralIndex k z p) 1 =
      centralFiber (aux N) (coord k z p.1) (offset r) p.2 := by
  rw [centralIndex_val]
  simp only [difference,kernel_one,centralFiber,coord,offset,map_inv₀,map_add,map_mul,map_div₀,
    map_intCast,map_natCast,Complex.conj_conj]
  abel_nf

lemma indexed_hasSum {N k : ℕ} [NeZero N] [NeZero k] (z : ℍ) (r : ZMod N) :
    HasSum (fun p : ℤ×ℤ => centralFiber (aux N) (coord k z p.1) (offset r) p.2)
      (regularized (periods k z) (aux N) (offset r) 1) := by
  have h := (centralIndex k z).hasSum_iff.mpr
    ((regularized_summable (periods k z) (aux N) (offset r)).summable
      (show (1:ℂ)∈domain by norm_num [domain])).hasSum
  exact h.congr_fun (fun p => (difference_index z r p).symm)

lemma aux_offset {N : ℕ} [NeZero N] (r : ZMod N) :
    (aux N:ℂ)*offset r=offset r+(r.val:ℂ) := by
  have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  unfold aux offset
  push_cast
  field_simp [hN]
  ring

lemma coord_im {k : ℕ} [NeZero k] (z : ℍ) {c : ℤ} (hc : c≠0) :
    (coord k z c).im≠0 := by
  simp [coord,Complex.mul_im,hc,NeZero.ne k,z.im_pos.ne']

lemma offset_im {N : ℕ} (r : ZMod N) : (offset r).im=0 := by
  simp only [offset,Complex.div_im,Complex.natCast_im,mul_zero,zero_mul,sub_zero,zero_div]

lemma offset_mem {N : ℕ} [NeZero N] (r : ZMod N) (hr : r≠0) : offset r∈integerComplement := by
  rintro ⟨b,hb⟩
  have hN : (0:ℝ)<N := Nat.cast_pos.mpr (NeZero.pos N)
  unfold offset at hb
  have h : (b:ℝ)=(r.val:ℝ)/N := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_intCast,Complex.ofReal_div,Complex.ofReal_natCast] using hb
  have h1 : (0:ℝ)<(b:ℝ) := by rw [h]; exact div_pos (Nat.cast_pos.mpr (ZMod.val_pos.mpr hr)) hN
  have h2 : (b:ℝ)<1 := by rw [h,div_lt_one hN]; exact_mod_cast r.val_lt
  have e1 : 0<b := by exact_mod_cast h1
  have e2 : b<1 := by exact_mod_cast h2
  omega

lemma critical_fiber_row {N k : ℕ} [NeZero N] [NeZero k] (z : ℍ) (r : ZMod N) (c : ℤ) :
    ∑' j : ℤ, centralFiber (aux N) (coord k z c) (offset r) j =
      ((aux N:ℂ)^2-(aux N:ℂ))*(cotValue (coord k z c+offset r)-cotValue (coord k z c)) := by
  by_cases hr : r=0
  · subst r
    simp [offset,centralFiber]
  let t := coord k z c
  have ht : t=0 ∨ t∈integerComplement := by
    by_cases hc : c=0
    · simp [t,coord,hc]
    · right; rintro ⟨b,hb⟩
      exact coord_im z hc (by simpa using (congrArg Complex.im hb).symm)
  have hx : t+offset r∈integerComplement := by
    by_cases hc : c=0
    · simpa [t,coord,hc] using offset_mem r hr
    · rintro ⟨b,hb⟩; exact coord_im z hc (by simpa [t,offset_im] using (congrArg Complex.im hb).symm)
  have hx' : t+(aux N:ℂ)*offset r∈integerComplement := by
    rw [aux_offset,←add_assoc]
    simpa using (add_intCast_mem_integerComplement (r.val:ℤ)).mpr hx
  change (∑' j : ℤ, centralFiber (aux N) t (offset r) j) = _
  rw [critical_fiber _ _ _ ht (.inr hx) (.inr hx') ((indexed_hasSum z r).summable.prod_factor c),
    aux_offset,←add_assoc,cotValue_add_nat]
  ring

theorem regular_rows {N k : ℕ} [NeZero N] [NeZero k] {χ : DirichletCharacter ℂ N} (hnt : χ≠1) (z : ℍ) :
    HasSum (fun c : ℤ => row χ (coord k z c)) (regular N k χ z 1) := by
  classical
  let A := (aux N:ℂ)^2-(aux N:ℂ)
  have hA : A≠0 := aux_ne N
  have hh (r : ZMod N) := (indexed_hasSum (k:=k) z r).prod_fiberwise
    (fun c => ((indexed_hasSum (k:=k) z r).summable.prod_factor c).hasSum)
  have he := hasSum_sum (fun r (_ : r∈(univ:Finset (ZMod N))) => (hh r).mul_left (χ r))
  have h := he.mul_right A⁻¹
  change HasSum _ ((∑ r : ZMod N, χ r * regularized (periods k z) (aux N) (offset r) 1)*A⁻¹)
  apply h.congr_fun
  intro c
  simp only [critical_fiber_row]
  have h0 := χ.sum_eq_zero_of_ne_one hnt
  change (∑ r,χ r*cotValue (coord k z c+offset r))=
    (∑ r,χ r*(A*(cotValue (coord k z c+offset r)-cotValue (coord k z c))))*A⁻¹
  simp_rw [show ∀ b u v : ℂ,b*(A*(u-v))=A*(b*u-b*v) by intros; ring]
  rw [←mul_sum,sum_sub_distrib,←sum_mul,h0,zero_mul,sub_zero]
  field_simp
lemma row_neg {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.Odd) (x : ℂ) :
    row χ (-x)=row χ x := by
  classical
  have hc (y : ℂ) : cotValue (-y)= -cotValue y := by simp [cotValue,Complex.cot,div_neg]
  change (∑ r,χ r*cotValue (-x+offset r))=∑ r,χ r*cotValue (x+offset r)
  apply Fintype.sum_equiv (Equiv.neg _) _ _
  intro r
  simp only [Equiv.neg_apply,hχ.eval_neg]
  by_cases hr : r=0
  · subst r; simp [offset,hc]
  · haveI : NeZero r := ⟨hr⟩
    have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
    have he : x+offset (-r) = -(-x+offset r)+(1:ℕ) := by
      simp only [offset,ZMod.val_neg_of_ne_zero,Nat.cast_sub r.val_lt.le,Nat.cast_one]
      field_simp
      ring
    rw [he,cotValue_add_nat,hc,neg_mul_neg]

/- The normalized Eisenstein lattice specializes at the central point to the quadratic
ideal-counting theta series, with an explicit finite cotangent constant. -/
end
end TunnellRankinEisenstein
end

section
/- The exact Dirichlet L-value of the constant term of the Rankin Eisenstein family. -/
namespace TunnellRankinEisenstein
open Complex TunnellCMRegularized TunnellRankinCotangent HurwitzZeta Filter Set Finset
open scoped ComplexConjugate Topology

noncomputable section

lemma horizontal_large {a : ℕ} {x : ℝ} {m : ℤ} (hx : (a:ℝ)*x=x+(m:ℝ)) {s : ℂ} (hs : 1<s.re) :
    horizontal a x s=((a:ℂ)^2-(a:ℂ))*(2*hurwitzZetaOdd x (2*s-1)) := by
  have hh := shifted_hurwitz x hs
  have h0 : HasSum (fun j : ℤ => kernel s j) 0 := by
    have hz : hurwitzZetaOdd 0 (2*s-1)=0 := by
      have h := hurwitzZetaOdd_neg 0 (2*s-1)
      simp only [neg_zero] at h
      linear_combination h/2
    simpa [hz] using shifted_hurwitz 0 hs
  have hax : (a:ℂ)*(x:ℂ)=(x:ℂ)+(m:ℂ) := by exact_mod_cast hx
  have hh' := (Equiv.addRight m).hasSum_iff.mpr hh
  have hm : HasSum (fun j : ℤ => kernel s ((j:ℂ)+(a:ℂ)*(x:ℂ))) (2*hurwitzZetaOdd x (2*s-1)) := by
    apply hh'.congr_fun
    intro j
    rw [hax]
    simp [add_comm,add_assoc,add_left_comm]
  have H := (((hh.sub h0).mul_left ((a:ℂ)^2)).sub ((hm.sub h0).mul_left (a:ℂ))).tsum_eq
  unfold horizontal
  simpa only [difference,sub_zero,sub_mul] using H

lemma horizontal_eq {a : ℕ} {x : ℝ} {m : ℤ} (hx : (a:ℝ)*x=x+(m:ℝ)) :
    horizontal a x 1=((a:ℂ)^2-(a:ℂ))*(2*hurwitzZetaOdd x 1) := by
  let G (s : ℂ) := ((a:ℂ)^2-(a:ℂ))*(2*hurwitzZetaOdd x (2*s-1))
  have hG : AnalyticOnNhd ℂ G domain := by
    apply analyticOnNhd_const.mul
    apply analyticOnNhd_const.mul
    intro s _
    exact ((differentiable_hurwitzZetaOdd x).analyticAt _).comp (by fun_prop)
  have he : EqOn (horizontal a x) G domain :=
    (horizontal_analytic _ _).eqOn_of_preconnected_of_eventuallyEq hG
      (convex_halfSpace_re_gt _).isPreconnected (by norm_num [domain] : (2:ℂ)∈domain) (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (1:ℝ)<(2:ℂ).re by norm_num)] with s hs
        exact horizontal_large hx hs)
  convert he (by norm_num [domain] : (1:ℂ)∈domain) using 1
  dsimp [G]
  norm_num

lemma cot_offset {N : ℕ} [NeZero N] (r : ZMod N) :
    cotValue (offset r)=2*hurwitzZetaOdd (ZMod.toAddCircle r) 1 := by
  let x : ℝ := (r.val:ℝ)/N
  have hx : (aux N:ℝ)*x=x+(r.val:ℤ) := by
    have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
    dsimp [aux,x]
    push_cast
    field_simp
    ring
  have H := horizontal_eq hx
  have he : (x:ℂ)=offset r := by simp only [x,offset,Complex.ofReal_div,Complex.ofReal_natCast]
  rw [he] at H
  have t := critical_fiber_row (k:=1) UpperHalfPlane.I r 0
  have h (j : ℤ) : difference (aux N) (offset r) j 1=centralFiber (aux N) 0 (offset r) j := by
    simpa [centralIndex_val,coord] using difference_index (k:=1) UpperHalfPlane.I r (0,j)
  simp only [horizontal,h] at H
  have h0 : cotValue 0=0 := by simp [cotValue,Complex.cot]
  simp only [coord,Int.cast_zero,zero_mul,zero_add,h0,sub_zero] at t
  rw [t] at H
  rw [ZMod.toAddCircle_apply]
  exact mul_left_cancel₀ (aux_ne N) H

lemma constant_L {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (ho : χ.Odd) :
    row χ 0=2*(N:ℂ)*χ.LFunction 1 := by
  have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  change (∑ r,χ r*cotValue (0+offset r))=_
  simp only [zero_add,cot_offset,DirichletCharacter.LFunction,ZMod.LFunction_def_odd ho.to_fun,
    Complex.cpow_neg_one]
  simp_rw [show ∀ a b : ℂ,a*(2*b)=2*(a*b) by intros; ring,←mul_sum]
  field_simp


end
end TunnellRankinEisenstein
end


section
/- The Dirichlet series of the invertible ideals of the order ℤ[√−n] is
(1+2·4^(−s))·ζ(s)·L(s,χ) on Re(s)>1, with χ the Jacobi symbol modulo n. -/
namespace TunnellClassThetaMellin
open Complex TunnellRankin DirichletCharacter TunnellIdealHNF TunnellTwistCharacter
noncomputable section

lemma rcount_hasSum {n : ℕ} [NeZero n] {s : ℂ} (hs : 1<s.re) :
    HasSum (fun m : ℕ => (rcount n m:ℂ)/(m:ℂ)^s) (riemannZeta s*(oddCharacter n).LFunction s) := by
  let χ := oddCharacter n
  have hc : LSeriesHasSum (fun k : ℕ => χ k) s (χ.LFunction s) := by
    rw [DirichletCharacter.LFunction_eq_LSeries _ hs]
    exact (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
  apply ((LSeriesHasSum_one hs).convolution hc).congr_fun
  intro m
  rw [LSeries.term_of_ne_zero' (by intro e; simp [e] at hs; linarith)]
  congr 1
  simp only [LSeries.convolution_def,Pi.one_apply,one_mul,χ,oddCharacter_apply_nat,
    rcount,Int.cast_sum,Nat.sum_divisorsAntidiagonal' (fun _ b => ((jacobiSym b n:ℤ):ℂ))]

lemma inv_hasSum {n : ℕ} [NeZero n] {s : ℂ} (hs : 1<s.re) :
    HasSum (fun m : ℕ => (invCoeff n m:ℂ)/(m:ℂ)^s)
      ((1+2*(4:ℂ)^(-s))*(riemannZeta s*(oddCharacter n).LFunction s)) := by
  have h1 := rcount_hasSum (n:=n) hs
  have hι : Function.Injective (fun m : ℕ => 4*m) := mul_right_injective₀ (by norm_num)
  let g (m : ℕ) : ℂ := (if 4∣m then (rcount n (m/4):ℂ) else 0)/(m:ℂ)^s
  have h4 : HasSum g ((4:ℂ)^(-s)*(riemannZeta s*(oddCharacter n).LFunction s)) := by
    apply (hι.hasSum_iff (f:=g) ?_).mp
    · apply (h1.mul_left ((4:ℂ)^(-s))).congr_fun
      intro m
      have hm : rcount n (4*m/4)=rcount n m := by rw [Nat.mul_div_cancel_left _ (show 0<4 by norm_num)]
      simp only [Function.comp_apply,g,dvd_mul_right,if_true,hm]
      rw [Nat.cast_mul,Complex.natCast_mul_natCast_cpow,Complex.cpow_neg]
      simp only [div_eq_mul_inv,mul_inv,Nat.cast_ofNat]
      ring
    · intro m hm
      have h4m : ¬4∣m := fun ⟨c,hc⟩ => hm ⟨c,hc.symm⟩
      simp [g,h4m]
  have e : (1+2*(4:ℂ)^(-s))*(riemannZeta s*(oddCharacter n).LFunction s)=
      riemannZeta s*(oddCharacter n).LFunction s+
        2*((4:ℂ)^(-s)*(riemannZeta s*(oddCharacter n).LFunction s)) := by ring
  rw [e]
  apply (h1.add (h4.mul_left 2)).congr_fun
  intro m
  by_cases h : 4∣m
  · simp only [invCoeff,g,if_pos h]; push_cast; ring
  · simp only [invCoeff,g,if_neg h]; push_cast; ring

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

lemma norm_invCoeff (n m : ℕ) : ‖(invCoeff n m:ℂ)‖≤3*(m:ℝ) := by
  have h1 := norm_rcount n m
  have h2 : ‖(rcount n (m/4):ℂ)‖≤(m:ℝ) :=
    (norm_rcount n (m/4)).trans (by exact_mod_cast Nat.div_le_self m 4)
  unfold invCoeff
  split_ifs
  · push_cast
    have h := norm_add_le (rcount n m:ℂ) (2*(rcount n (m/4):ℂ))
    rw [norm_mul,Complex.norm_two] at h
    linarith
  · push_cast
    rw [add_zero]
    linarith [norm_nonneg (rcount n m:ℂ)]

end
end TunnellClassThetaMellin
end

section
/- The weak functional equation of the class theta of the order on the imaginary axis. -/
namespace TunnellClassThetaMellin
open Complex TunnellRankin TunnellFullClassTheta TunnellShell TunnellToricClass TunnellToric
open Filter MeasureTheory Set Asymptotics
open scoped Topology UpperHalfPlane
noncomputable section

def term (d : ℕ) (u t : ℝ) (m : ℕ) : ℂ :=
  (invCoeff d m:ℂ)*(Real.exp (-u*m*t):ℝ)

def radial (d : ℕ) (u t : ℝ) := ∑' m : ℕ, term d u t m

lemma comparison_summable {u : ℝ} (hu : 0<u) :
    Summable (fun m : ℕ => 3*((m:ℝ)*Real.exp (-u*m))) := by
  simpa using (Real.summable_pow_mul_exp_neg_nat_mul 1 hu).mul_left 3

lemma norm_term (d m : ℕ) (u t : ℝ) :
    ‖term d u t m‖≤3*((m:ℝ)*Real.exp (-u*m*t)) := by
  simp only [term,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [←mul_assoc]
  gcongr
  exact norm_invCoeff d m

lemma summable_term (d : ℕ) {u t : ℝ} (hu : 0<u) (ht : 0<t) :
    Summable (term d u t) := by
  apply (comparison_summable (mul_pos hu ht)).of_norm_bounded
  intro m
  have h := norm_term d m u t
  rwa [show -u*m*t= -(u*t)*m by ring] at h

lemma continuous_radial (d : ℕ) {u : ℝ} (hu : 0<u) : ContinuousOn (radial d u) (Ioi 0) := by
  intro t ht
  have h : 0<t/2 := by have := ht; change 0<t at this; linarith
  have hs : ContinuousOn (radial d u) (Ioi (t/2)) := by
    apply continuousOn_tsum (u:=fun m : ℕ => 3*((m:ℝ)*Real.exp (-(u*(t/2))*m)))
    · intro m; unfold term; fun_prop
    · exact comparison_summable (mul_pos hu h)
    · intro m x hx
      apply (norm_term d m u x).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Nat.cast_nonneg _)
      change t/2<x at hx
      nlinarith [mul_nonneg (mul_nonneg hu.le (Nat.cast_nonneg (α:=ℝ) m)) (sub_nonneg.mpr hx.le)]
  exact (hs.continuousAt (isOpen_Ioi.mem_nhds (show t∈Ioi (t/2) by change t/2<t; linarith))).continuousWithinAt

lemma radial_decay (d : ℕ) {u : ℝ} (hu : 0<u) (r : ℝ) :
    radial d u =O[atTop] (fun t : ℝ => t^r) := by
  have hu' : 0<u/2 := by linarith
  refine IsBigO.trans (g:=fun t : ℝ => Real.exp (-(u/2)*t)) ?_ (isLittleO_exp_neg_mul_rpow_atTop hu' r).isBigO
  apply IsBigO.of_bound (∑' m : ℕ,3*((m:ℝ)*Real.exp (-(u/2)*m)))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),radial]
  rw [←tsum_mul_right]
  apply (norm_tsum_le_tsum_norm (summable_term d hu (by linarith : 0<t)).norm).trans
  apply Summable.tsum_le_tsum _ (summable_term d hu (by linarith : 0<t)).norm ((comparison_summable hu').mul_right _)
  intro m
  by_cases hm : m=0
  · subst m; simp [term,invCoeff_zero]
  · have hm' : 1≤(m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    rw [mul_assoc,mul_assoc,←Real.exp_add]
    apply (norm_term d m u t).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Nat.cast_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr ht),
       mul_nonneg hu.le (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hm' ht)),
       mul_nonneg hu.le (mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr ht))]

def axis (v t : ℝ) (hv : 0<v) (ht : 0<t) : ℍ :=
  ⟨Complex.I*(t/v:ℝ),by simpa using div_pos ht hv⟩

lemma theta_axis (d : ℕ) {v t : ℝ} (hv : 0<v) (ht : 0<t) :
    theta d (axis v t hv ht)=radial d (2*Real.pi/v) t := by
  unfold theta radial
  apply tsum_congr
  intro m
  unfold term
  congr 1
  simp only [Function.Periodic.qParam,axis,Complex.ofReal_one,div_one,←Complex.exp_nat_mul,Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

variable {d : ℕ} {b : Triple} (hs : Squarefree d) (h2 : d%8=3) (hb : b∈shell d)

def v (d : ℕ) : ℝ := 2*Real.sqrt (d:ℕ)

lemma v_pos (hd : 0<d) : 0<v d := by unfold v; positivity
lemma v_sq (d : ℕ) : v d^2=4*(d:ℕ) := by unfold v; rw [mul_pow,Real.sq_sqrt (by positivity)]; ring

def hclass : ℂ := (Nat.card (ProperIdealClass b):ℂ)

def classRadial (d : ℕ) (h : ℂ) (t : ℝ) := h+2*radial d (2*Real.pi/v d) t

lemma axial_expansion {t : ℝ} (ht : 0<t) :
    full hs h2 hb (axis (v d) t (v_pos (by omega)) ht)=classRadial d (hclass (b:=b)) t := by
  rw [full_expansion hs h2 hb,theta_axis,classRadial]
  congr 1
  letI := classFintype hs h2 hb
  simp [hclass,Nat.card_eq_fintype_card]

include hs h2 hb in
lemma classRadial_feq {t : ℝ} (ht : 0<t) : classRadial d (hclass (b:=b)) (1/t) =
    (t:ℂ)*classRadial d (hclass (b:=b)) t := by
  have hv := v_pos (show 0<d by omega)
  rw [←axial_expansion hs h2 hb (one_div_pos.mpr ht),←axial_expansion hs h2 hb ht]
  have he : axis (v d) (1/t) hv (one_div_pos.mpr ht)=inverted d (by omega) (axis (v d) t hv ht) := by
    ext1
    change Complex.I*((1/t)/v d:ℝ) = -1/(4*(d:ℕ)*(Complex.I*(t/v d:ℝ)))
    have hv' : (v d:ℂ)^2=4*((d:ℕ):ℂ) := by exact_mod_cast v_sq d
    rw [←hv']
    push_cast
    field_simp [Complex.I_ne_zero,hv.ne',ht.ne']
    ring_nf
    rw [Complex.I_sq]
  rw [he,full_fricke]
  congr 1
  rw [←show (v d:ℂ)=2*(Real.sqrt (d:ℕ):ℂ) by simp [v]]
  change (v d:ℂ)*(-Complex.I*(Complex.I*(t/v d:ℝ)))=t
  push_cast
  field_simp [hv.ne']
  ring_nf
  rw [Complex.I_sq]
  ring

include hs h2 hb in
def pair : WeakFEPair ℂ := by
  let h := hclass (b:=b)
  let u := 2*Real.pi/v d
  have hu : 0<u := div_pos (by positivity) (v_pos (by omega))
  have hc : ContinuousOn (classRadial d h) (Ioi 0) :=
    continuousOn_const.add (continuousOn_const.mul (continuous_radial _ hu))
  have hr (r : ℝ) : (fun t => classRadial d h t-h) =O[atTop] (fun t : ℝ => t^r) := by
    simpa only [classRadial,add_sub_cancel_left] using (radial_decay d hu r).const_mul_left (2:ℂ)
  exact ⟨classRadial d h,classRadial d h,1,1,h,h,hc.locallyIntegrableOn isOpen_Ioi.measurableSet,
    hc.locallyIntegrableOn isOpen_Ioi.measurableSet,one_pos,one_ne_zero,
    fun t ht => by simpa using classRadial_feq hs h2 hb ht,hr,hr⟩

end
end TunnellClassThetaMellin
end

section
/- The class-number formula of the order: 3·√n·L(1,χ) = π·h. -/
namespace TunnellClassThetaMellin
open Complex TunnellRankin TunnellShell Set Filter TunnellTwistCharacter TunnellToricClass
open scoped Topology
noncomputable section

variable {d : ℕ} {b : Triple} (hsq : Squarefree d) (h2 : d%8=3) (hb : b∈shell d)

lemma pair_large {s : ℂ} (hs : 1<s.re) :
    haveI : NeZero d := ⟨by omega⟩
    (pair hsq h2 hb).Λ s =
      2*Gamma s/((2*Real.pi/v d:ℝ):ℂ)^s *
        ((1+2*(4:ℂ)^(-s))*(riemannZeta s * (oddCharacter d).LFunction s)) := by
  haveI : NeZero d := ⟨by omega⟩
  let u := 2*Real.pi/v d
  have hu : 0<u := div_pos (by positivity) (v_pos (by omega))
  have hs0 : s≠0 := by intro h; rw [h] at hs; norm_num at hs
  have HD := inv_hasSum (n:=d) hs
  have hsum : Summable (fun m : ℕ => ‖(invCoeff d m:ℂ)‖/(m:ℝ)^s.re) := by
    apply HD.summable.norm.congr
    intro m
    by_cases hm : m=0
    · subst m; simp [invCoeff_zero]
    · rw [norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm)]
  have hnorm : Summable (fun m : ℕ => ‖(2:ℂ)*(invCoeff d m:ℂ)‖/(u*(m:ℝ))^s.re) := by
    apply (hsum.mul_left (2/u^s.re)).congr
    intro m
    rw [norm_mul,Complex.norm_ofNat,Real.mul_rpow hu.le (Nat.cast_nonneg _)]
    ring
  have hq (m : ℕ) : 2*(invCoeff d m:ℂ)=0 ∨ 0<u*m := by
    by_cases hm : m=0
    · simp [hm,invCoeff_zero]
    · exact Or.inr (mul_pos hu (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)))
  let P := pair hsq h2 hb
  have hF (t : ℝ) (ht : t∈Ioi 0) :
      HasSum (fun m : ℕ => (2*(invCoeff d m:ℂ)) * (Real.exp (-(u*m)*t):ℝ)) (P.f t-P.f₀) := by
    change HasSum _ (classRadial _ _ t-hclass (b:=b))
    simp only [classRadial,add_sub_cancel_left]
    apply ((summable_term d hu ht).hasSum.mul_left 2).congr_fun
    intro m; simp [term,mul_assoc]
  have H := hasSum_mellin (s:=s) hq (by linarith) hF hnorm
  rw [(P.hasMellin (show P.k<s.re from hs)).2] at H
  apply H.unique
  apply (HD.mul_left (2*Gamma s/(u:ℂ)^s)).congr_fun
  intro m
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hu.le (Nat.cast_nonneg m),Complex.ofReal_natCast]
  ring

include hsq h2 hb in
theorem class_number :
    haveI : NeZero d := ⟨by omega⟩
    3*(Real.sqrt d:ℂ)*(oddCharacter d).LFunction 1=Real.pi * hclass (b:=b) := by
  haveI : NeZero d := ⟨by omega⟩
  let P := pair hsq h2 hb
  let u := 2*Real.pi/v d
  have hv := v_pos (show 0<d by omega)
  have hu : 0<u := div_pos (by positivity) hv
  have hχ : oddCharacter d≠1 := oddCharacter_ne_one (by omega)
  have incl : Tendsto ((↑):ℝ→ℂ) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    intro x hx hx'
    change (x:ℂ)=1 at hx'
    have : x=1 := by exact_mod_cast hx'
    exact (ne_of_gt hx) this
  have hc : ContinuousAt (fun s : ℂ => 2*Gamma s/(u:ℂ)^s *
      ((1+2*(4:ℂ)^(-s))*(oddCharacter d).LFunction s)) 1 := by
    have hL := ((oddCharacter d).differentiable_LFunction hχ).continuous.continuousAt (x:=(1:ℂ))
    have hGa : ContinuousAt Gamma (1:ℂ) := (differentiableAt_Gamma 1 (by intro n h; have := congrArg Complex.re h; simp at this; linarith)).continuousAt
    have h4 : ContinuousAt (fun s : ℂ => (4:ℂ)^(-s)) 1 :=
      continuousAt_id.neg.const_cpow (Or.inl (by norm_num))
    apply ContinuousAt.mul _ ((continuousAt_const.add (continuousAt_const.mul h4)).mul hL)
    apply (continuousAt_const.mul hGa).div
    · exact continuousAt_id.const_cpow (Or.inl (show (u:ℂ)≠0 by exact_mod_cast hu.ne'))
    · simp [hu.ne']
  have H := (hc.tendsto.comp (incl.mono_right nhdsWithin_le_nhds)).mul (riemannZeta_residue_one.comp incl)
  have H' : Tendsto (fun s : ℝ => ((s:ℂ)-1)*P.Λ s) (𝓝[>] (1:ℝ)) (𝓝 (hclass (b:=b))) := by
    simpa only [P,pair,Complex.ofReal_one,one_smul,smul_eq_mul,one_mul,Function.comp_def] using P.Λ_residue_k.comp incl
  have he := tendsto_nhds_unique H' (H.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 1<s at hs
    change _ = ((s:ℂ)-1)*P.Λ s
    rw [show P.Λ s = _ from pair_large hsq h2 hb (by simpa using hs)]
    dsimp only [Function.comp_apply,u]
    ring))
  simp only [Gamma_one,mul_one,Complex.cpow_one,Complex.cpow_neg_one] at he
  dsimp [u,v] at he
  push_cast at he
  have hsq0 : (Real.sqrt d:ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast (show 0<d by omega) : (0:ℝ)<d)).ne'
  have hpi : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  rw [he]
  field_simp
  ring

end
end TunnellClassThetaMellin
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


section
/- The phase of the Gauss sum of the Jacobi symbol from the duality of the class theta. -/
namespace TunnellClassThetaMellin
open Complex TunnellRankin DirichletCharacter TunnellShell Set Filter TunnellTwistCharacter
open TunnellToricClass
open scoped Topology

noncomputable section

def product (d : ℕ) [NeZero d] (s : ℂ) : ℂ :=
  (v d:ℂ)^s*(1+2*(4:ℂ)^(-s))*completedRiemannZeta s*(oddCharacter d).completedLFunction s

lemma gamma_normalization {v : ℝ} (hv : 0<v) {s : ℂ} :
    2*Gamma s/((2*Real.pi/v:ℝ):ℂ)^s=(v:ℂ)^s * Gammaℂ s := by
  rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (by positivity) hv.le,Gammaℂ_def]
  push_cast
  rw [Complex.cpow_neg]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

variable {d : ℕ} {b : Triple} (hsq : Squarefree d) (h2 : d%8=3) (hb : b∈shell d)

lemma product_large {s : ℂ} (hs : 1<s.re) :
    haveI : NeZero d := ⟨by omega⟩
    (pair hsq h2 hb).Λ s=product d s := by
  haveI : NeZero d := ⟨by omega⟩
  let χ := oddCharacter d
  have hs0 : s≠0 := by intro h; norm_num [h] at hs
  have hg1 := Gammaℝ_ne_zero_of_re_pos (by linarith : 0<s.re)
  have hg2 := Gammaℝ_ne_zero_of_re_pos (show 0<(s+1).re by simp; linarith)
  rw [pair_large hsq h2 hb hs,gamma_normalization (v_pos (by omega)),←Gammaℝ_mul_Gammaℝ_add_one,
    riemannZeta_def_of_ne_zero hs0,LFunction_eq_completed_div_gammaFactor _ _ (.inl hs0),
    (oddCharacter_odd (show d%4=3 by omega)).gammaFactor_def,product]
  field_simp

lemma product_upper :
    haveI : NeZero d := ⟨by omega⟩
    EqOn (pair hsq h2 hb).Λ (product d) {s : ℂ | 0<s.im} := by
  haveI : NeZero d := ⟨by omega⟩
  let P := pair hsq h2 hb
  have h0 {z : ℂ} (hz : 0<z.im) : z≠0 ∧ z≠1 := by
    constructor <;> intro h <;> simp [h] at hz
  have ho : IsOpen {s : ℂ | 0<s.im} := isOpen_lt continuous_const continuous_im
  have hf : AnalyticOnNhd ℂ P.Λ {s : ℂ | 0<s.im} := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro s hs
    exact (P.differentiableAt_Λ (.inl (h0 hs).1) (.inl (by simpa [P,pair] using (h0 hs).2))).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (product d) {s : ℂ | 0<s.im} := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro s hs
    have hv : (v d:ℂ)≠0 := by exact_mod_cast (v_pos (show 0<d by omega)).ne'
    have H := (oddCharacter d).differentiableAt_completedLFunction s (.inl (h0 hs).1) (.inl (h0 hs).2)
    have h4 : DifferentiableAt ℂ (fun s : ℂ => 1+2*(4:ℂ)^(-s)) s :=
      (differentiableAt_const _).add ((differentiableAt_const _).mul
        (differentiableAt_id.neg.const_cpow (.inl (by norm_num))))
    exact ((((differentiableAt_id.const_cpow (.inl hv)).mul h4).mul
      (differentiableAt_completedZeta (h0 hs).1 (h0 hs).2)).mul H).differentiableWithinAt
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_im_gt 0).isPreconnected
    (z₀:=2+I) (by simp)
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show 1<(2+I).re by norm_num)] with s hs
  exact product_large hsq h2 hb hs

include hsq h2 hb in
lemma completed_zero :
    haveI : NeZero d := ⟨by omega⟩
    3*(oddCharacter d).completedLFunction 0=hclass (b:=b) := by
  haveI : NeZero d := ⟨by omega⟩
  let P := pair hsq h2 hb
  let χ := oddCharacter d
  let t (r : ℝ) := (r:ℂ)*I
  have tn : Tendsto t (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    have he : t 0=0 := by simp [t]
    conv in 𝓝[≠] (0:ℂ) => rw [←he]
    apply (show ContinuousAt t 0 by dsimp [t]; fun_prop).continuousWithinAt.tendsto_nhdsWithin
    intro r hr hr0
    exact (ne_of_gt hr) (by simpa [t] using hr0)
  have ht (r : ℝ) (hr : 0<r) : 0<(t r).im := by simpa [t] using hr
  have hZ : Tendsto (fun s : ℂ => s*completedRiemannZeta s) (𝓝[≠] 0) (𝓝 (-1)) := by
    simpa only [HurwitzZeta.completedHurwitzZetaEven_zero,if_true] using HurwitzZeta.completedHurwitzZetaEven_residue_zero 0
  have hχ : χ≠1 := oddCharacter_ne_one (by omega)
  have hv : (v d:ℂ)≠0 := by exact_mod_cast (v_pos (show 0<d by omega)).ne'
  have hvC : ContinuousAt (fun s : ℂ => (v d:ℂ)^s*(1+2*(4:ℂ)^(-s))) 0 :=
    (continuousAt_id.const_cpow (.inl hv)).mul (continuousAt_const.add (continuousAt_const.mul
      (continuousAt_id.neg.const_cpow (.inl (by norm_num)))))
  have H₀ := P.Λ_residue_zero.comp tn
  have HH := ((hvC.tendsto.mono_left nhdsWithin_le_nhds).mul hZ).mul
    ((differentiable_completedLFunction hχ).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have he := tendsto_nhds_unique H₀ ((HH.comp tn).congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    change _ = t r*P.Λ (t r)
    rw [show P.Λ (t r)=_ from product_upper hsq h2 hb (ht r hr), product]
    dsimp only [Function.comp_apply,χ]
    ring))
  have e2 : -(hclass (b:=b))=((v d:ℂ)^(0:ℂ)*(1+2*(4:ℂ)^(-(0:ℂ))))*(-1)*χ.completedLFunction 0 := he
  rw [Complex.cpow_zero,neg_zero,Complex.cpow_zero] at e2
  linear_combination e2

include hsq h2 hb in
theorem gauss_phase :
    haveI : NeZero d := ⟨by omega⟩
    gaussSum (oddCharacter d) ZMod.stdAddChar=I*(Real.sqrt d:ℂ) := by
  haveI : NeZero d := ⟨by omega⟩
  let χ := oddCharacter d
  have ho : χ.Odd := oddCharacter_odd (by omega)
  have hq : χ.IsQuadratic := oddCharacter_quadratic d
  have hp : χ.IsPrimitive := oddCharacter_primitive (by omega) hsq
  have e := hp.completedLFunction_one_sub 1
  rw [sub_self,hq.inv,rootNumber,if_neg ho.not_even,pow_one,show (1:ℂ)-1/2=1/2 by ring] at e
  have nn : ((d:ℂ)^(1/2:ℂ))≠0 := Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast NeZero.ne d))
  have h' : χ.completedLFunction 0 = (gaussSum χ ZMod.stdAddChar/I)*χ.completedLFunction 1 := by
    rw [e]; field_simp
  have hg : Gammaℝ (1+1)=1/(Real.pi:ℂ) := by simpa using (Gammaℝ_mul_Gammaℝ_add_one 1).trans Gammaℂ_one
  have hχ : χ≠1 := oddCharacter_ne_one (by omega)
  have hL := χ.LFunction_eq_completed_div_gammaFactor 1 (.inl one_ne_zero)
  rw [ho.gammaFactor_def,hg] at hL
  have hnL : χ.completedLFunction 1 ≠ 0 := by
    intro h; rw [h,zero_div] at hL; exact χ.LFunction_apply_one_ne_zero hχ hL
  have hn := class_number hsq h2 hb
  change 3*(Real.sqrt d:ℂ)*χ.LFunction 1=Real.pi*hclass (b:=b) at hn
  rw [hL,←completed_zero hsq h2 hb] at hn
  change _=Real.pi*(3*χ.completedLFunction 0) at hn
  rw [h'] at hn
  change gaussSum χ ZMod.stdAddChar=I*(Real.sqrt d:ℂ)
  have hpi : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp at hn
  rw [←hn]; ring

end
end TunnellClassThetaMellin
end

section
/- The sign of the quadratic Gauss sum. -/
open TunnellClassThetaMellin TunnellSphereCount TunnellTwistCharacter TunnellShell Finset
noncomputable section

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H1_R2.H1 := by
  intro N hs h8 h1
  haveI : NeZero N := ⟨by omega⟩
  obtain ⟨v,hv⟩ := shell_nonempty h8
  have hg := gauss_phase hs h8 hv
  rw [←hg]
  symm
  unfold gaussSum
  refine Eq.trans ?_ (zmod_sum_range N (fun k : ℕ => (jacobiSym k N:ℂ)*Complex.exp (2*Real.pi*Complex.I*k/N)))
  apply Finset.sum_congr rfl
  intro j _
  have h := ZMod.stdAddChar_coe (N:=N) (j.val:ℤ)
  rw [Int.cast_natCast,ZMod.natCast_zmod_val] at h
  change oddCharacter N j*ZMod.stdAddChar j=(jacobiSym j.val N:ℂ)*Complex.exp (2*Real.pi*Complex.I*j.val/N)
  rw [h,Int.cast_natCast]
  rfl

end
