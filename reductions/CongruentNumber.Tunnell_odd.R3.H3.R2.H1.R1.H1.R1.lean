-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.lean of this repository (pull request 8742); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.lean of this repository (pull request 7733); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean of this repository (pull request 8650); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean of this repository (pull request 8499); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean of this repository (pull request 28648); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.lean of this repository (pull request 8492); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1
import Mathlib

/-!
A primitive local Gaussian division point has parameter of degree p−1 and signed Hasse unit different from −1 in the residue field. The global comparison transfers that sign and the valuation of the parameter to the first analytic division field.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

Several statements of the argument are carried by one hypothesis where they are needed together; each such
hypothesis is equivalent to the conjunction of the statements it replaces, and the lemmas `provider` and
`consumer` in the `B` namespaces below prove the equivalence in both directions.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1
section
open MeasureTheory
open scoped ComplexConjugate Classical
open Set hiding inclusion
open Complex NumberField IsDedekindDomain IntermediateField IsLocalRing WeierstrassCurve.Affine
open scoped NumberField
set_option maxHeartbeats 1500000 in
def H1 : Prop :=
  (∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let f : ℂ := (4*n:ℕ)
  let a : ℂ := (1+3*(4*n):ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n),
    let b : GaussianInt := ⟨v.1.val,v.2.val⟩
    let m := b.norm.natAbs
    let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
      (if Odd m then jacobiSym n m else 0) else 0
    (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
  ∀ L : ℂ→ℂ, AnalyticOnNhd ℂ L Set.univ → (∀ s : ℝ, 2<s →
    HasProd (fun p : Nat.Primes => if p.val ∣ 2*n then (1:ℂ) else
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      let t : ℤ := (p.val:ℤ)-(Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2=xy.1^3-(n:ZMod p.val)^2*xy.1)).card
      let T : ℂ := (p.val:ℂ)^(-(s:ℂ))
      (1-(t:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → (a^2-a)*L 1=U) ∧
(∀(Ω:Type)[Field Ω][CharZero Ω][IsAlgClosed Ω][Algebra.IsAlgebraic ℚ Ω](K:Type)[Field K][NumberField K][Algebra K Ω](n:ℕ),0<n→
∃B:ℕ,∀p>B,p.Prime→∀(r:ℕ)(D:IntermediateField K Ω)[NumberField D](N:IntermediateField D Ω)[NumberField N][IsGalois D N][dD:DecidableEq D][dN:DecidableEq N],
Module.finrank D N∣p^r→let W:WeierstrassCurve D:=⟨0,0,0,-(n:D)^2,0⟩
∀(x y:N)(h:(W.baseChange N).toAffine.Nonsingular x y)(P:(W.baseChange D).toAffine.Point),
adjoin D {x,y}=⊤→p^r•(Point.some x y h)=Point.baseChange (W':=W.toAffine) D N P→
∀(v:HeightOneSpectrum (𝓞 D))(j:HeightOneSpectrum (𝓞 N)),(p:𝓞 D)∉v.asIdeal→j.asIdeal.LiesOver v.asIdeal→j.asIdeal.ramificationIdx (𝓞 D)=1)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
open Complex
open Complex
set_option maxHeartbeats 1700000 in
def H2 : Prop :=
  ∀ (n p:ℕ) (hp:p.Prime),0<n → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let v:HeightOneSpectrum ℤ:=Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  let Q:Type:=v.adicCompletion ℚ
  let Z:ValuationSubring (v.adicCompletion ℚ):=v.adicCompletionIntegers ℚ
  ∀ j:Z,j^2= -1 → IsUnit ((Int.castRingHom Z) q.re-(Int.castRingHom Z) q.im*j) →
  ∃ (N:Type) (fN:Field N),letI:=fN;
  ∃ R:ValuationSubring N,IsDiscreteValuationRing R ∧ ∃ (g:Q→+*N) (f:Z→+*R),IsLocalHom f ∧
    (∀ z:Z,(f z:N)=g z.val) ∧ ∃ (s:R) (u:Rˣ),s∈maximalIdeal R ∧
    (u:R)*s^(p-1)=(p:R) ∧ residue R (u:R)≠ -1 ∧
    (letI:Algebra Q N:=g.toAlgebra; (minpoly Q (s:N)).natDegree=p-1) ∧
    let W:WeierstrassCurve N:=⟨0,0,0,-(n:N)^2,0⟩
    ∃ (x y:N) (h:W.toAffine.Nonsingular x y) (l:W.toAffine.Nonsingular (-x) ((f j:N)*y)),
    let P:=WeierstrassCurve.Affine.Point.some x y h;
    -x/y=(s:N) ∧ addOrderOf P=p ∧ q.re • P+q.im • (.some (-x) ((f j:N)*y) l)=0

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
open Complex
open Complex
set_option maxHeartbeats 1700000 in
def H3 : Prop :=
  ∀ (n:ℕ),0<n → ∀ M:PeriodPair,
  let ω:ℝ:=∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹
  M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ (p:ℕ) (hp:p.Prime), p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  (let v:HeightOneSpectrum ℤ:=Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  let Q:Type:=v.adicCompletion ℚ
  let Z:ValuationSubring (v.adicCompletion ℚ):=v.adicCompletionIntegers ℚ
  ∀ j:Z,j^2= -1 → IsUnit ((Int.castRingHom Z) q.re-(Int.castRingHom Z) q.im*j) →
  ∃ (N:Type) (fN:Field N),letI:=fN;
  ∃ R:ValuationSubring N,IsDiscreteValuationRing R ∧ ∃ (g:Q→+*N) (f:Z→+*R),IsLocalHom f ∧
    (∀ z:Z,(f z:N)=g z.val) ∧ ∃ (s:R) (u:Rˣ),s∈maximalIdeal R ∧
    (u:R)*s^(p-1)=(p:R) ∧ residue R (u:R)≠ -1 ∧
    (letI:Algebra Q N:=g.toAlgebra; (minpoly Q (s:N)).natDegree=p-1) ∧
    let W:WeierstrassCurve N:=⟨0,0,0,-(n:N)^2,0⟩
    ∃ (x y:N) (h:W.toAffine.Nonsingular x y) (l:W.toAffine.Nonsingular (-x) ((f j:N)*y)),
    let P:=WeierstrassCurve.Affine.Point.some x y h;
    -x/y=(s:N) ∧ addOrderOf P=p ∧ q.re • P+q.im • (.some (-x) ((f j:N)*y) l)=0) →
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let t:=M.ω₁/(q:ℂ)^1
  let T:=(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  ∀ hT:NumberField T,letI:=hT
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T),z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T
  HenselianLocalRing O ∧ Nonempty (ResidueField O≃+*ZMod p) ∧
    ∃ (τ:O) (u:Oˣ),maximalIdeal O=Ideal.span {τ} ∧ (u:O)*τ^(p-1)=(p:O) ∧ residue O (u:O)≠ -1

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
def H4 : Prop :=
  ∀ (O:Type) [CommRing O] [IsDomain O] [IsLocalRing O] (p:ℕ),p.Prime → p≠2 →
  ∀ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
    Nonempty (ResidueField O≃+*ZMod p) → (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) →
    maximalIdeal O=Ideal.span {τ} → δ τ-k*τ∈maximalIdeal O^2 → orderOf (k:ZMod p)=p-1 →
    (∃v:Oˣ,χ v≠0) → (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) →
    ∀u u₀:Oˣ,maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} → χ (u/u₀)≠0

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1.G1
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
open Complex
open Complex

section
end


section
end

set_option maxHeartbeats 13600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1 : (set_option maxHeartbeats 1700000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
  ∀ (n p:ℕ) (hp:p.Prime),0<n → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let v:HeightOneSpectrum ℤ:=Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  let Q:Type:=v.adicCompletion ℚ
  let Z:ValuationSubring (v.adicCompletion ℚ):=v.adicCompletionIntegers ℚ
  ∀ j:Z,j^2= -1 → IsUnit ((Int.castRingHom Z) q.re-(Int.castRingHom Z) q.im*j) →
  ∃ (N:Type) (fN:Field N),letI:=fN;
  ∃ R:ValuationSubring N,IsDiscreteValuationRing R ∧ ∃ (g:Q→+*N) (f:Z→+*R),IsLocalHom f ∧
    (∀ z:Z,(f z:N)=g z.val) ∧ ∃ (s:R) (u:Rˣ),s∈maximalIdeal R ∧
    (u:R)*s^(p-1)=(p:R) ∧ residue R (u:R)≠ -1 ∧
    (letI:Algebra Q N:=g.toAlgebra; (minpoly Q (s:N)).natDegree=p-1) ∧
    let W:WeierstrassCurve N:=⟨0,0,0,-(n:N)^2,0⟩
    ∃ (x y:N) (h:W.toAffine.Nonsingular x y) (l:W.toAffine.Nonsingular (-x) ((f j:N)*y)),
    let P:=WeierstrassCurve.Affine.Point.some x y h;
    -x/y=(s:N) ∧ addOrderOf P=p ∧ q.re • P+q.im • (.some (-x) ((f j:N)*y) l)=0)) → (set_option maxHeartbeats 1700000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
  ∀ (n:ℕ),0<n → ∀ M:PeriodPair,
  let ω:ℝ:=∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹
  M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ (p:ℕ) (hp:p.Prime), p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  (let v:HeightOneSpectrum ℤ:=Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  let Q:Type:=v.adicCompletion ℚ
  let Z:ValuationSubring (v.adicCompletion ℚ):=v.adicCompletionIntegers ℚ
  ∀ j:Z,j^2= -1 → IsUnit ((Int.castRingHom Z) q.re-(Int.castRingHom Z) q.im*j) →
  ∃ (N:Type) (fN:Field N),letI:=fN;
  ∃ R:ValuationSubring N,IsDiscreteValuationRing R ∧ ∃ (g:Q→+*N) (f:Z→+*R),IsLocalHom f ∧
    (∀ z:Z,(f z:N)=g z.val) ∧ ∃ (s:R) (u:Rˣ),s∈maximalIdeal R ∧
    (u:R)*s^(p-1)=(p:R) ∧ residue R (u:R)≠ -1 ∧
    (letI:Algebra Q N:=g.toAlgebra; (minpoly Q (s:N)).natDegree=p-1) ∧
    let W:WeierstrassCurve N:=⟨0,0,0,-(n:N)^2,0⟩
    ∃ (x y:N) (h:W.toAffine.Nonsingular x y) (l:W.toAffine.Nonsingular (-x) ((f j:N)*y)),
    let P:=WeierstrassCurve.Affine.Point.some x y h;
    -x/y=(s:N) ∧ addOrderOf P=p ∧ q.re • P+q.im • (.some (-x) ((f j:N)*y) l)=0) →
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let t:=M.ω₁/(q:ℂ)^1
  let T:=(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  ∀ hT:NumberField T,letI:=hT
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T),z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T
  HenselianLocalRing O ∧ Nonempty (ResidueField O≃+*ZMod p) ∧
    ∃ (τ:O) (u:Oˣ),maximalIdeal O=Ideal.span {τ} ∧ (u:O)*τ^(p-1)=(p:O) ∧ residue O (u:O)≠ -1)) → (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n:ℕ),0<n → ∀ M:PeriodPair,
  let ω:ℝ:=∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹
  M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ p:ℕ,p.Prime → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let t:=M.ω₁/(q:ℂ)^1
  let T:=(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  ∀ hT:NumberField T,letI:=hT
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T),z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T
  HenselianLocalRing O ∧ Nonempty (ResidueField O≃+*ZMod p) ∧
    ∃ (τ:O) (u:Oˣ),maximalIdeal O=Ideal.span {τ} ∧ (u:O)*τ^(p-1)=(p:O) ∧ residue O (u:O)≠ -1)) := by
  intro primitive compare
  refine fun n hn M ht₁ ht₂ p hp hmod good q hq => ?_
  exact compare n hn M ht₁ ht₂ p hp hmod good q hq (primitive n p hp hn hmod good q hq)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1.G1

set_option maxHeartbeats 4000000 in
theorem glue : (set_option maxHeartbeats 1700000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
  ∀ (n p:ℕ) (hp:p.Prime),0<n → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let v:HeightOneSpectrum ℤ:=Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  let Q:Type:=v.adicCompletion ℚ
  let Z:ValuationSubring (v.adicCompletion ℚ):=v.adicCompletionIntegers ℚ
  ∀ j:Z,j^2= -1 → IsUnit ((Int.castRingHom Z) q.re-(Int.castRingHom Z) q.im*j) →
  ∃ (N:Type) (fN:Field N),letI:=fN;
  ∃ R:ValuationSubring N,IsDiscreteValuationRing R ∧ ∃ (g:Q→+*N) (f:Z→+*R),IsLocalHom f ∧
    (∀ z:Z,(f z:N)=g z.val) ∧ ∃ (s:R) (u:Rˣ),s∈maximalIdeal R ∧
    (u:R)*s^(p-1)=(p:R) ∧ residue R (u:R)≠ -1 ∧
    (letI:Algebra Q N:=g.toAlgebra; (minpoly Q (s:N)).natDegree=p-1) ∧
    let W:WeierstrassCurve N:=⟨0,0,0,-(n:N)^2,0⟩
    ∃ (x y:N) (h:W.toAffine.Nonsingular x y) (l:W.toAffine.Nonsingular (-x) ((f j:N)*y)),
    let P:=WeierstrassCurve.Affine.Point.some x y h;
    -x/y=(s:N) ∧ addOrderOf P=p ∧ q.re • P+q.im • (.some (-x) ((f j:N)*y) l)=0)) → (set_option maxHeartbeats 1700000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
  ∀ (n:ℕ),0<n → ∀ M:PeriodPair,
  let ω:ℝ:=∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹
  M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ (p:ℕ) (hp:p.Prime), p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  (let v:HeightOneSpectrum ℤ:=Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  let Q:Type:=v.adicCompletion ℚ
  let Z:ValuationSubring (v.adicCompletion ℚ):=v.adicCompletionIntegers ℚ
  ∀ j:Z,j^2= -1 → IsUnit ((Int.castRingHom Z) q.re-(Int.castRingHom Z) q.im*j) →
  ∃ (N:Type) (fN:Field N),letI:=fN;
  ∃ R:ValuationSubring N,IsDiscreteValuationRing R ∧ ∃ (g:Q→+*N) (f:Z→+*R),IsLocalHom f ∧
    (∀ z:Z,(f z:N)=g z.val) ∧ ∃ (s:R) (u:Rˣ),s∈maximalIdeal R ∧
    (u:R)*s^(p-1)=(p:R) ∧ residue R (u:R)≠ -1 ∧
    (letI:Algebra Q N:=g.toAlgebra; (minpoly Q (s:N)).natDegree=p-1) ∧
    let W:WeierstrassCurve N:=⟨0,0,0,-(n:N)^2,0⟩
    ∃ (x y:N) (h:W.toAffine.Nonsingular x y) (l:W.toAffine.Nonsingular (-x) ((f j:N)*y)),
    let P:=WeierstrassCurve.Affine.Point.some x y h;
    -x/y=(s:N) ∧ addOrderOf P=p ∧ q.re • P+q.im • (.some (-x) ((f j:N)*y) l)=0) →
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let t:=M.ω₁/(q:ℂ)^1
  let T:=(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  ∀ hT:NumberField T,letI:=hT
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T),z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T
  HenselianLocalRing O ∧ Nonempty (ResidueField O≃+*ZMod p) ∧
    ∃ (τ:O) (u:Oˣ),maximalIdeal O=Ideal.span {τ} ∧ (u:O)*τ^(p-1)=(p:O) ∧ residue O (u:O)≠ -1)) → (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n:ℕ),0<n → ∀ M:PeriodPair,
  let ω:ℝ:=∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹
  M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ p:ℕ,p.Prime → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let t:=M.ω₁/(q:ℂ)^1
  let T:=(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  ∀ hT:NumberField T,letI:=hT
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T),z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T
  HenselianLocalRing O ∧ Nonempty (ResidueField O≃+*ZMod p) ∧
    ∃ (τ:O) (u:Oˣ),maximalIdeal O=Ideal.span {τ} ∧ (u:O)*τ^(p-1)=(p:O) ∧ residue O (u:O)≠ -1)) :=
  fun h1 h2 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1 h1 h2

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1.B0

section
open scoped ComplexConjugate Classical

lemma sum_fin (k : ℕ) [NeZero k] (F : ℕ → ℕ → ℂ) :
    ∑ v : ZMod k × ZMod k, F v.1.val v.2.val = ∑ v : Fin k × Fin k, F v.1 v.2 := by
  cases k with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => rfl

lemma odd_norm {b : GaussianInt} (h : (⟨2,2⟩ : GaussianInt) ∣ b-1) : Odd b.norm.natAbs := by
  obtain ⟨c,hc⟩ := h
  have hb : b = 1+⟨2,2⟩*c := by rw [←hc]; ring
  rw [Int.natAbs_odd,hb]
  refine ⟨2*(c.re-c.im)^2+2*(c.re-c.im)+2*(c.re+c.im)^2,?_⟩
  simp [Zsqrtd.norm_def]
  ring

lemma U_eq (k : ℕ) [NeZero k] (n : ℕ) (a : ℂ) (ζ : ℂ → ℂ) :
    (∑ v : ZMod k × ZMod k,
      let b : GaussianInt := ⟨v.1.val,v.2.val⟩
      let m := b.norm.natAbs
      let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then (if Odd m then jacobiSym n m else 0) else 0
      (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))) =
    ∑ v : Fin k × Fin k, let b : GaussianInt := ⟨v.1,v.2⟩
      if ⟨2,2⟩ ∣ b-1 then jacobiSym n b.norm.natAbs*conj (a^2*ζ b-a*ζ (a*b)) else 0 := by
  refine (sum_fin k (fun x y =>
      let b : GaussianInt := ⟨x,y⟩
      let m := b.norm.natAbs
      let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then (if Odd m then jacobiSym n m else 0) else 0
      (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ))))).trans (Finset.sum_congr rfl fun v _ => ?_)
  dsimp only
  by_cases h : (⟨2,2⟩ : GaussianInt) ∣ (⟨(v.1:ℕ),(v.2:ℕ)⟩ : GaussianInt)-1
  · rw [if_pos h,if_pos h,if_pos (odd_norm h),←map_neg,neg_sub]
  · rw [if_neg h,if_neg h,Int.cast_zero,zero_mul]

lemma zeta_eq (f : ℂ) (hf : f ≠ 0) (g : ℂ → ℂ) :
    ∑' w : Submodule.span ℤ {f,f*Complex.I}, g (w:ℂ) = ∑' w : GaussianInt, g (f*(w:ℂ)) := by
  have hm (w : GaussianInt) : f*(w:ℂ) ∈ Submodule.span ℤ {f,f*Complex.I} :=
    Submodule.mem_span_pair.mpr ⟨w.re,w.im,by
      rw [GaussianInt.toComplex_def,zsmul_eq_mul,zsmul_eq_mul]; ring⟩
  let e : GaussianInt ≃ Submodule.span ℤ {f,f*Complex.I} :=
    Equiv.ofBijective (fun w => ⟨f*(w:ℂ),hm w⟩) ⟨fun w w' h => by
      have h' := congrArg Subtype.val h
      exact GaussianInt.toComplex_inj.mp (mul_left_cancel₀ hf h'),fun x => by
      have obg_1 := Submodule.mem_span_pair.mp x.property
      obtain ⟨c,d,h⟩ := obg_1
      refine ⟨⟨c,d⟩,Subtype.ext ?_⟩
      change f*((⟨c,d⟩:GaussianInt):ℂ)=x.val
      rw [←h,GaussianInt.toComplex_def,zsmul_eq_mul,zsmul_eq_mul]; ring⟩
  exact (e.tsum_eq (fun w => g (w:ℂ))).symm

lemma card_eq (p : ℕ) [NeZero p] (P : ZMod p × ZMod p → Prop) [DecidablePred P] :
    Nat.card {x // P x} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

end

set_option maxHeartbeats 16000000 in
theorem provider : (open _root_.Set _root_.MeasureTheory in open scoped _root_.ComplexConjugate _root_.Classical in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let f : ℂ := (4*n:ℕ)
  let a : ℂ := (1+3*(4*n):ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n),
    let b : GaussianInt := ⟨v.1.val,v.2.val⟩
    let m := b.norm.natAbs
    let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
      (if Odd m then jacobiSym n m else 0) else 0
    (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
  ∀ L : ℂ→ℂ, AnalyticOnNhd ℂ L Set.univ → (∀ s : ℝ, 2<s →
    HasProd (fun p : Nat.Primes => if p.val ∣ 2*n then (1:ℂ) else
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      let t : ℤ := (p.val:ℤ)-(Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2=xy.1^3-(n:ZMod p.val)^2*xy.1)).card
      let T : ℂ := (p.val:ℂ)^(-(s:ℂ))
      (1-(t:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → (a^2-a)*L 1=U)) → (set_option maxHeartbeats 1500000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing _root_.WeierstrassCurve.Affine in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.IsDedekindDomain _root_.NumberField in open scoped _root_.Classical _root_.NumberField in (
  ∀(Ω:Type)[Field Ω][CharZero Ω][IsAlgClosed Ω][Algebra.IsAlgebraic ℚ Ω](K:Type)[Field K][NumberField K][Algebra K Ω](n:ℕ),0<n→
∃B:ℕ,∀p>B,p.Prime→∀(r:ℕ)(D:IntermediateField K Ω)[NumberField D](N:IntermediateField D Ω)[NumberField N][IsGalois D N][dD:DecidableEq D][dN:DecidableEq N],
Module.finrank D N∣p^r→let W:WeierstrassCurve D:=⟨0,0,0,-(n:D)^2,0⟩
∀(x y:N)(h:(W.baseChange N).toAffine.Nonsingular x y)(P:(W.baseChange D).toAffine.Point),
adjoin D {x,y}=⊤→p^r•(Point.some x y h)=Point.baseChange (W':=W.toAffine) D N P→
∀(v:HeightOneSpectrum (𝓞 D))(j:HeightOneSpectrum (𝓞 N)),(p:𝓞 D)∉v.asIdeal→j.asIdeal.LiesOver v.asIdeal→j.asIdeal.ramificationIdx (𝓞 D)=1)) → (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n:ℕ),0<n → ∀ M:PeriodPair,
  let ω:ℝ:=∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹
  M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ p:ℕ,p.Prime → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let t:=M.ω₁/(q:ℂ)^1
  let T:=(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  ∀ hT:NumberField T,letI:=hT
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T),z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T
  HenselianLocalRing O ∧ Nonempty (ResidueField O≃+*ZMod p) ∧
    ∃ (τ:O) (u:Oˣ),maximalIdeal O=Ideal.span {τ} ∧ (u:O)*τ^(p-1)=(p:O) ∧ residue O (u:O)≠ -1)) → (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (O:Type) [CommRing O] [IsDomain O] [IsLocalRing O] (p:ℕ),p.Prime → p≠2 →
  ∀ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
    Nonempty (ResidueField O≃+*ZMod p) → (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) →
    maximalIdeal O=Ideal.span {τ} → δ τ-k*τ∈maximalIdeal O^2 → orderOf (k:ZMod p)=p-1 →
    (∃v:Oˣ,χ v≠0) → (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) →
    ∀u u₀:Oˣ,maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} → χ (u/u₀)≠0)) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4
  refine ⟨?_,h2,h3,h4⟩
  · intro n k a ζ L hL hP
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [a,k]
    have hk : (4*n) ≠ 0 := by omega
    have : NeZero (4*n) := ⟨hk⟩
    have hf : ((4*n:ℕ):ℂ) ≠ 0 := by exact_mod_cast hk
    have h := h1 n hn L (Complex.analyticOnNhd_univ_iff_differentiable.mpr hL) (fun s hs => by
      have e := hP s hs
      convert e using 4
      rename_i p hp
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      rw [card_eq])
    have ea : ((1+3*(4*n):ℕ):ℂ)=a := by simp only [a,k]; push_cast; ring
    have eζ : (fun z : ℂ => ∑' w : Submodule.span ℤ {((4*n:ℕ):ℂ),((4*n:ℕ):ℂ)*Complex.I},
        ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2))=ζ :=
      funext fun z => zeta_eq _ hf (fun l => (z-l)⁻¹+l⁻¹+z/l^2)
    have hU := U_eq (4*n) n a ζ
    rw [←hU,←ea,←eζ]
    exact h

set_option maxHeartbeats 16000000 in
theorem consumer : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.H1 → (open _root_.Set _root_.MeasureTheory in open scoped _root_.ComplexConjugate _root_.Classical in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let f : ℂ := (4*n:ℕ)
  let a : ℂ := (1+3*(4*n):ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n),
    let b : GaussianInt := ⟨v.1.val,v.2.val⟩
    let m := b.norm.natAbs
    let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
      (if Odd m then jacobiSym n m else 0) else 0
    (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
  ∀ L : ℂ→ℂ, AnalyticOnNhd ℂ L Set.univ → (∀ s : ℝ, 2<s →
    HasProd (fun p : Nat.Primes => if p.val ∣ 2*n then (1:ℂ) else
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      let t : ℤ := (p.val:ℤ)-(Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2=xy.1^3-(n:ZMod p.val)^2*xy.1)).card
      let T : ℂ := (p.val:ℂ)^(-(s:ℂ))
      (1-(t:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → (a^2-a)*L 1=U)) ∧ (set_option maxHeartbeats 1500000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing _root_.WeierstrassCurve.Affine in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.IsDedekindDomain _root_.NumberField in open scoped _root_.Classical _root_.NumberField in (
  ∀(Ω:Type)[Field Ω][CharZero Ω][IsAlgClosed Ω][Algebra.IsAlgebraic ℚ Ω](K:Type)[Field K][NumberField K][Algebra K Ω](n:ℕ),0<n→
∃B:ℕ,∀p>B,p.Prime→∀(r:ℕ)(D:IntermediateField K Ω)[NumberField D](N:IntermediateField D Ω)[NumberField N][IsGalois D N][dD:DecidableEq D][dN:DecidableEq N],
Module.finrank D N∣p^r→let W:WeierstrassCurve D:=⟨0,0,0,-(n:D)^2,0⟩
∀(x y:N)(h:(W.baseChange N).toAffine.Nonsingular x y)(P:(W.baseChange D).toAffine.Point),
adjoin D {x,y}=⊤→p^r•(Point.some x y h)=Point.baseChange (W':=W.toAffine) D N P→
∀(v:HeightOneSpectrum (𝓞 D))(j:HeightOneSpectrum (𝓞 N)),(p:𝓞 D)∉v.asIdeal→j.asIdeal.LiesOver v.asIdeal→j.asIdeal.ramificationIdx (𝓞 D)=1)) ∧ (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n:ℕ),0<n → ∀ M:PeriodPair,
  let ω:ℝ:=∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹
  M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ p:ℕ,p.Prime → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let t:=M.ω₁/(q:ℂ)^1
  let T:=(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  ∀ hT:NumberField T,letI:=hT
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T),z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T
  HenselianLocalRing O ∧ Nonempty (ResidueField O≃+*ZMod p) ∧
    ∃ (τ:O) (u:Oˣ),maximalIdeal O=Ideal.span {τ} ∧ (u:O)*τ^(p-1)=(p:O) ∧ residue O (u:O)≠ -1)) ∧ (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (O:Type) [CommRing O] [IsDomain O] [IsLocalRing O] (p:ℕ),p.Prime → p≠2 →
  ∀ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
    Nonempty (ResidueField O≃+*ZMod p) → (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) →
    maximalIdeal O=Ideal.span {τ} → δ τ-k*τ∈maximalIdeal O^2 → orderOf (k:ZMod p)=p-1 →
    (∃v:Oˣ,χ v≠0) → (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) →
    ∀u u₀:Oˣ,maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} → χ (u/u₀)≠0)) := by
  intro h
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨?_,h2,h3,h4⟩
  · skip
    intro n hn f a Λ ζ U L hL hP
    have hk : (4*n) ≠ 0 := by omega
    have : NeZero (4*n) := ⟨hk⟩
    have hf : ((4*n:ℕ):ℂ) ≠ 0 := by exact_mod_cast hk
    have h := h1 n L (Complex.analyticOnNhd_univ_iff_differentiable.mp hL) (fun s hs => by
      have e := hP s hs
      convert e using 4
      rename_i p hp
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      rw [card_eq])
    have ea : a=1+3*((4*n:ℕ):ℂ) := by simp only [a]; push_cast; ring
    have eζ : ζ=fun z : ℂ => ∑' w : GaussianInt, ((z-((4*n:ℕ):ℂ)*(w:ℂ))⁻¹+
        (((4*n:ℕ):ℂ)*(w:ℂ))⁻¹+z/(((4*n:ℕ):ℂ)*(w:ℂ))^2) :=
      funext fun z => zeta_eq _ hf (fun l => (z-l)⁻¹+l⁻¹+z/l^2)
    refine Eq.trans ?_ (U_eq (4*n) n a ζ).symm
    rw [ea,eζ]
    exact h
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1.B0

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.H1 :=
  fun h1 h2 h3 h4 =>
    B0.provider h1.1 h1.2 (G1.glue h2 h3) h4

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H1_R1
