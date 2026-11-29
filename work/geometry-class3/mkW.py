# W2: statements wanted from piece 2 (bc-f51faa76), as stubs; the proved parts are verbatim even sections.
# Piece 1 is delivered: T1.lean is class-number-class3/ThreeSquaresThree.lean from the store, unchanged.
from common import *
t25=rd('025_TunnellQuadraticIdealNorm.lean')
keep=lambda a,b: body(t25,a,b)
parts=['''import OMADev.Geo3.G01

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
''',
keep("noncomputable def normI","lemma norm_conjugate"),
keep("lemma principal_injective_nat","lemma normI_mul"),
keep("lemma principal_star","lemma normI_principal"),
'''/-- Invertible ideals of the order ℤ[√−n]. -/
def IsInv {n : ℕ} (I : Ideal (R n)) : Prop := I≠⊥ ∧ I*conjugate I=principal (normI I:R n)
variable {n : ℕ} (hs : Squarefree n) (h8 : n%8=3)
include hs h8
lemma isInv_top : IsInv (⊤ : Ideal (R n)) := by
  sorry
lemma isInv_principal {x : R n} (hx : x≠0) : IsInv (principal x) := by
  sorry
lemma normI_principal {x : R n} (hx : x≠0) : normI (principal x)=x.norm.toNat := by
  sorry
lemma isInv_conjugate {I : Ideal (R n)} (hI : IsInv I) : IsInv (conjugate I) := by
  sorry
lemma normI_conjugate {I : Ideal (R n)} (hI : IsInv I) : normI (conjugate I)=normI I := by
  sorry
lemma isInv_mul {I J : Ideal (R n)} (hI : IsInv I) (hJ : IsInv J) : IsInv (I*J) := by
  sorry
lemma normI_mul {I J : Ideal (R n)} (hI : IsInv I) (hJ : IsInv J) : normI (I*J)=normI I*normI J := by
  sorry
/-- An ideal with an inverse up to a principal ideal is invertible. -/
lemma isInv_of_mul_principal {I J : Ideal (R n)} {x : R n} (hx : x≠0) (h : I*J=principal x) : IsInv I := by
  sorry
lemma isInv_of_odd {I : Ideal (R n)} (hI : I≠⊥) (ho : Odd (normI I)) : IsInv I := by
  sorry
end TunnellIdealHNF
end

''',
rd('026_TunnellIdealDivisorCount.lean'),
'''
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
''']
write('W2.lean',parts)
