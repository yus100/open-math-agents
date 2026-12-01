import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1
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

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1
section
open NumberField IsDedekindDomain
open scoped Classical NumberField
def H1 : Prop :=
  (∀(K:Type)[Field K][ValuativeRel K][TopologicalSpace K][IsNonarchimedeanLocalField K]
(L:Type)[Field L][Algebra K L][FiniteDimensional K L](Y:Type)[Field Y][Algebra L Y]
[FiniteDimensional L Y][IsGalois L Y][IsCyclic Gal(Y/L)],
Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S:=Y))).range)=Module.finrank L Y) ∧
((∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
let L := w.adicCompletion F
∃ p : HeightOneSpectrum (𝓞 ℚ), ∃ i : p.adicCompletion ℚ →+* L,
Continuous i ∧ (letI := i.toAlgebra; FiniteDimensional (p.adicCompletion ℚ) L) ∧
∀ (d : L ≃+* L), (∀ z : L, Valued.v (d z) = Valued.v z) →
∀ z : p.adicCompletion ℚ, d (i z) = i z
) ∧
(∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
let Ω := SeparableClosure k
let A := Rep.ofAlgebraAutOnUnits k Ω
let G := Gal(Ω/k)
let S := ClosedSubgroup G
let U := fun H : S => H.toSubgroup
letI : Module ℤ A.V := A.hV2
let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
let M := fun H J : S => (U J).subgroupOf (U H)
(∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
[IsMulCommutative (U H ⧸ M H J)], let Q := U H ⧸ M H J
∃ f : B H →+ Additive Q, Function.Surjective f ∧
(∀ a, f a = 0 ↔ ∃ b : B J, ∑ᶠ q : Q, A.ρ q.out.val b.val = a.val) ∧
∀ s : G, (U H).map (MulAut.conj s) = U H → (U J).map (MulAut.conj s) = U J →
∀ (x y : B H) (a b : U H), y.val = A.ρ s x.val → b.val = s * a.val * s⁻¹ →
f x = Additive.ofMul (a : Q) → f y = Additive.ofMul (b : Q)) →
∀ (L Y : Type) [Field L] [Algebra k L] [FiniteDimensional k L]
[Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsAbelianGalois L Y]
[Algebra k Y] [IsScalarTower k L Y],
∃ f : Lˣ →* Gal(Y/L), Function.Surjective f ∧
f.ker = (Units.map (Algebra.norm L (S := Y))).range ∧
∀ (d : Gal(L/k)) (s : Gal(Y/k)), (∀ z : L, s (algebraMap L Y z) = algebraMap L Y (d z)) →
∀ (u : Lˣ) (z : Y), s (f u z) = f (Units.map d.toMonoidHom u) (s z)
))

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1.G1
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1.G1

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

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1.B0

set_option maxHeartbeats 4000000 in
theorem provider : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField in (
  ∀(K:Type)[Field K][ValuativeRel K][TopologicalSpace K][IsNonarchimedeanLocalField K]
   (L:Type)[Field L][Algebra K L][FiniteDimensional K L](Y:Type)[Field Y][Algebra L Y]
   [FiniteDimensional L Y][IsGalois L Y][IsCyclic Gal(Y/L)],
   Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S:=Y))).range)=Module.finrank L Y)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
  (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
  let L := w.adicCompletion F
  ∃ p : HeightOneSpectrum (𝓞 ℚ), ∃ i : p.adicCompletion ℚ →+* L,
    Continuous i ∧ (letI := i.toAlgebra; FiniteDimensional (p.adicCompletion ℚ) L) ∧
    ∀ (d : L ≃+* L), (∀ z : L, Valued.v (d z) = Valued.v z) →
      ∀ z : p.adicCompletion ℚ, d (i z) = i z
  ) ∧
  (∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let G := Gal(Ω/k)
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)], let Q := U H ⧸ M H J
    ∃ f : B H →+ Additive Q, Function.Surjective f ∧
      (∀ a, f a = 0 ↔ ∃ b : B J, ∑ᶠ q : Q, A.ρ q.out.val b.val = a.val) ∧
      ∀ s : G, (U H).map (MulAut.conj s) = U H → (U J).map (MulAut.conj s) = U J →
        ∀ (x y : B H) (a b : U H), y.val = A.ρ s x.val → b.val = s * a.val * s⁻¹ →
        f x = Additive.ofMul (a : Q) → f y = Additive.ofMul (b : Q)) →
  ∀ (L Y : Type) [Field L] [Algebra k L] [FiniteDimensional k L]
    [Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsAbelianGalois L Y]
    [Algebra k Y] [IsScalarTower k L Y],
    ∃ f : Lˣ →* Gal(Y/L), Function.Surjective f ∧
      f.ker = (Units.map (Algebra.norm L (S := Y))).range ∧
      ∀ (d : Gal(L/k)) (s : Gal(Y/k)), (∀ z : L, s (algebraMap L Y z) = algebraMap L Y (d z)) →
        ∀ (u : Lˣ) (z : Y), s (f u z) = f (Units.map d.toMonoidHom u) (s z)
  ))) → (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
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
    ∃ (τ:O) (u:Oˣ),maximalIdeal O=Ideal.span {τ} ∧ (u:O)*τ^(p-1)=(p:O) ∧ residue O (u:O)≠ -1)) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3
  refine ⟨h2.1, h3, ?_⟩
  intro L Y _ _ _ _ N
  refine ⟨?_, ?_⟩
  · intro K _ _ _ _ _ _ _ _
    exact h1 K L Y
  · intro p k Ω A S B hyp _ _ _ _ _
    exact h2.2 p (fun H J _ hJH _ _ _ => hyp H J hJH) L Y

set_option maxHeartbeats 4000000 in
theorem consumer : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.H1 → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField in (
  ∀(K:Type)[Field K][ValuativeRel K][TopologicalSpace K][IsNonarchimedeanLocalField K]
   (L:Type)[Field L][Algebra K L][FiniteDimensional K L](Y:Type)[Field Y][Algebra L Y]
   [FiniteDimensional L Y][IsGalois L Y][IsCyclic Gal(Y/L)],
   Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S:=Y))).range)=Module.finrank L Y)) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
  (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
  let L := w.adicCompletion F
  ∃ p : HeightOneSpectrum (𝓞 ℚ), ∃ i : p.adicCompletion ℚ →+* L,
    Continuous i ∧ (letI := i.toAlgebra; FiniteDimensional (p.adicCompletion ℚ) L) ∧
    ∀ (d : L ≃+* L), (∀ z : L, Valued.v (d z) = Valued.v z) →
      ∀ z : p.adicCompletion ℚ, d (i z) = i z
  ) ∧
  (∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let G := Gal(Ω/k)
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)], let Q := U H ⧸ M H J
    ∃ f : B H →+ Additive Q, Function.Surjective f ∧
      (∀ a, f a = 0 ↔ ∃ b : B J, ∑ᶠ q : Q, A.ρ q.out.val b.val = a.val) ∧
      ∀ s : G, (U H).map (MulAut.conj s) = U H → (U J).map (MulAut.conj s) = U J →
        ∀ (x y : B H) (a b : U H), y.val = A.ρ s x.val → b.val = s * a.val * s⁻¹ →
        f x = Additive.ofMul (a : Q) → f y = Additive.ofMul (b : Q)) →
  ∀ (L Y : Type) [Field L] [Algebra k L] [FiniteDimensional k L]
    [Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsAbelianGalois L Y]
    [Algebra k Y] [IsScalarTower k L Y],
    ∃ f : Lˣ →* Gal(Y/L), Function.Surjective f ∧
      f.ker = (Units.map (Algebra.norm L (S := Y))).range ∧
      ∀ (d : Gal(L/k)) (s : Gal(Y/k)), (∀ z : L, s (algebraMap L Y z) = algebraMap L Y (d z)) →
        ∀ (u : Lˣ) (z : Y), s (f u z) = f (Units.map d.toMonoidHom u) (s z)
  ))) ∧ (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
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
  intro h
  obtain ⟨a, b, c⟩ := h
  refine ⟨?_, ⟨a, ?_⟩, b⟩
  · intro K _ _ _ _ L _ _ _ Y _ _ _ _ _
    exact (c L Y).1 K
  · intro p k Ω A G S U B M hyp L Y _ _ _ _ _ _ _ _ _
    exact (c L Y).2 p (fun H J _ hJH _ _ _ => hyp H J hJH)
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1.B0

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.H1 :=
  fun h1 h2 h3 =>
    B0.provider h1.1 h1.2 (G1.glue h2 h3)

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1
