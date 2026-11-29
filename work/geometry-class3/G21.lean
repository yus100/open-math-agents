import OMADev.Geo3.G20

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
