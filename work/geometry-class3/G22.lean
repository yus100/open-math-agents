import OMADev.Geo3.G21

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
