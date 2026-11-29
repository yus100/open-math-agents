# G23: for every pair of classes a pair of ideals with uniform bases; the class thetas and the total weight
from common import *
out=["import OMADev.Geo3.G22\n"]
out.append('''/- TunnellOddTraceHeight -/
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
lemma per_class (a : (ProperIdealClass v)×(ProperIdealClass v)) {C₀ : Ideal (TunnellIdealHNF.R n)} (hC : IsInv C₀) '''+HU_NEW+'''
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
''')
write('G23.lean',out)
