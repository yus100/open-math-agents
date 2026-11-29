import OMADev.Geo3.G19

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
