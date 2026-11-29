import OMADev.Geo3.G01

/-! # Wanted (piece 2): the ideal layer of ℤ[√−n], n ≡ 3 mod 8, with invertibility.
Every `sorry` below is a statement wanted from piece 2; everything else is verbatim from the even proof. -/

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
/-- The number of invertible ideals of norm m of the order of conductor 2. -/
theorem inv_ideal_count {n m : ℕ} (hs : Squarefree n) (h8 : n%8=3) (hm : 0 < m) :
    (Nat.card (InvIdeals n m):ℤ)=rcount n m+if 4∣m then 2*rcount n (m/4) else 0 := by
  sorry
end TunnellIdealHNF
end
