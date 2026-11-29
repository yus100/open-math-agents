import OMADev.Geo3.G26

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
