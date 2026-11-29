import OMADev.Geo3.G10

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
