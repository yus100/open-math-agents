import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H4_R1
import Mathlib

/-!
The statement is a conjunction of two lemmas that are proved separately; this step only splits it.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H4_R1_H3_R1
section
open Module Function Subgroup
open Algebra (ofId)
open _root_.Set hiding inclusion
open Complex MeasureTheory NumberField IsDedekindDomain IsLocalRing IntermediateField WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical NumberField
open Complex
open Module Function Subgroup
open Algebra (ofId)
open _root_.Set hiding inclusion
open Complex MeasureTheory NumberField IsDedekindDomain IsLocalRing IntermediateField WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical NumberField
open Complex
open Module Function Subgroup
open Algebra (ofId)
open _root_.Set hiding inclusion
open Complex MeasureTheory NumberField IsDedekindDomain IsLocalRing IntermediateField WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical NumberField
open Complex
open Module Function Subgroup
open _root_.Set hiding inclusion
open MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing WeierstrassCurve.Affine
open scoped Classical NumberField
open Complex
set_option maxHeartbeats 4000000 in
def H1 : Prop :=
  (
∀(D:Type)[Field D][NumberField D](w:HeightOneSpectrum (𝓞 D))(k:ℕ),
  let O:=w.adicCompletionIntegers D;let L:=w.adicCompletion D
  ∀[DecidableEq L](U:WeierstrassCurve O)(W:WeierstrassCurve L)[W.IsElliptic],
  U.map (algebraMap O L)=W → ∀(x y:L)(h:W.toAffine.Nonsingular x y)(t:O)(δ:O≃+*O),
  1<Valued.v x → (t:L)= -x/y → maximalIdeal O=Ideal.span {t} →
  let par (P:W.toAffine.Point):L:=match P with | .zero=>0 | .some a b _=> -a/b
  ((δ t:O):L)=par (k•(Point.some x y h)) → δ t-k*t∈maximalIdeal O^2
) ∧
  (
∀(T D:Type)[Field T][Field D][NumberField T][NumberField D][Algebra T D][IsAbelianGalois T D]
  (w:HeightOneSpectrum (𝓞 T))(v:HeightOneSpectrum (𝓞 D)),v.asIdeal.LiesOver w.asIdeal→
  let L:=w.adicCompletion T;let C:=v.adicCompletion D
  ∀f:L→+*C,Continuous f→(∀z:T,f (z:L)=(algebraMap T D z:C))→letI:=f.toAlgebra
  FiniteDimensional L C∧IsAbelianGalois L C∧((∀s≠v,¬s.asIdeal.LiesOver w.asIdeal)→∀z:D,Algebra.norm L (z:C)=(Algebra.norm T z:L))
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H4_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H4_R1_H3_R1
section
open Module Function Subgroup
open Algebra (ofId)
open _root_.Set hiding inclusion
open Complex MeasureTheory NumberField IsDedekindDomain IsLocalRing IntermediateField WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical NumberField
open Complex
open Module Function Subgroup
open Algebra (ofId)
open _root_.Set hiding inclusion
open Complex MeasureTheory NumberField IsDedekindDomain IsLocalRing IntermediateField WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical NumberField
open Complex
open Module Function Subgroup
open Algebra (ofId)
open _root_.Set hiding inclusion
open Complex MeasureTheory NumberField IsDedekindDomain IsLocalRing IntermediateField WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical NumberField
open Complex
open Module Function Subgroup
open _root_.Set hiding inclusion
open MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing WeierstrassCurve.Affine
open scoped Classical NumberField
open Complex
set_option maxHeartbeats 4000000 in
def H2 : Prop :=
  (
∀(D N:Type)[Field D][Field N][NumberField D][NumberField N][Algebra D N][FiniteDimensional D N][IsGalois D N][DecidableEq D][DecidableEq N]
    (n p r:ℕ)(q:GaussianInt)(i:𝓞 D),p.Prime→¬p∣2*n→q.norm.natAbs=p→i^2= -1→
    let W:WeierstrassCurve D:=⟨0,0,0,-(n:D)^2,0⟩;let V:=(W.baseChange N).toAffine;let a:=q^r
    ∀(x y:N)(h:V.Nonsingular x y)(l:V.Nonsingular (-x) (algebraMap D N i*y))(P:(W.baseChange D).toAffine.Point),
    adjoin D {x,y}=⊤→a.re•(Point.some x y h)+a.im•(.some (-x) _ l)=Point.baseChange (W':=W.toAffine) D N P→
    (∃P':(W.baseChange D).toAffine.Point,p^r•(Point.some x y h)=Point.baseChange (W':=W.toAffine) D N P')∧
    ∀(v:HeightOneSpectrum (𝓞 D))(w:HeightOneSpectrum (𝓞 N)),(p:𝓞 D)∈v.asIdeal→(q.re:𝓞 D)+(q.im:𝓞 D)*i∉v.asIdeal→
      w.asIdeal.LiesOver v.asIdeal→w.asIdeal.ramificationIdx (𝓞 D)=1
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H4_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H4_R1_H3_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H4_R1.H3 :=
  fun h1 h2 =>
    ⟨h1, h2⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H4_R1_H3_R1
