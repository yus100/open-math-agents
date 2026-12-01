-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean of this repository (pull request 28642); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean of this repository (pull request 28648); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean of this repository (pull request 8582); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean of this repository (pull request 8499); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.lean of this repository (pull request 32509); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean of this repository (pull request 9020); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.lean of this repository (pull request 7733); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean of this repository (pull request 9124); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.lean of this repository (pull request 32535); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean of this repository (pull request 8650); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.lean of this repository (pull request 8492); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R2
import Mathlib

/-!
# The first Gaussian division completion
The residue of the first division completion is the prime field. At ramification degree p−1 the pth-power map on first principal units reaches the pth principal units. The remaining character construction supplies the tame action and the unit in its kernel.

The local Artin map identifies the norm quotient of a finite abelian extension with its Galois group and respects conjugation. The geometric argument applies that identification to the cyclic translation group of a division lift.

# Hensel lifting at the first Gaussian division prime
Writing p=uτ^(p−1) converts the pth-power equation to a polynomial over the residue field. The signed residue condition makes its linear coefficient invertible and supplies a root mod τ which lifts.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

In a cyclic tower of local fields the norm index equals the cyclic extension degree. Finite local reciprocity turns these indices into the natural norm-quotient isomorphisms.

Local reciprocity over a rational completion and the associated norm maps.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

A cyclic Kummer extension has a tame Galois character at a distinguished prime. Global good reduction accounts for primes away from the residue characteristic. The finite Artin map and Hilbert 90 descend the character to the first division field.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

Several statements of the argument are carried by one hypothesis where they are needed together; each such
hypothesis is equivalent to the conjunction of the statements it replaces, and the lemmas `provider` and
`consumer` in the `B` namespaces below prove the equivalence in both directions.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1
section
open Set hiding inclusion
open MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing WeierstrassCurve.Affine Ideal
open scoped ComplexConjugate Classical NumberField
def H1 : Prop :=
  (∀ n:ℕ,let k:=4*n;let a:ℂ:=1+3*k;let ζ (z:ℂ):=∑' w:GaussianInt,((z-k*w)⁻¹+(k*w:ℂ)⁻¹+z/(k*w)^2);∀ L:ℂ→ℂ,Differentiable ℂ L→(∀ s:ℝ,2<s→HasProd (fun p:Nat.Primes=>if (p:ℕ)∣2*n then 1 else let T:ℂ:=p^(-s:ℂ);(1-(p-Nat.card {x:ZMod p×ZMod p//x.2^2=x.1^3-n^2*x.1}:ℤ)*T+p*T^2)⁻¹) (L s))→(a^2-a)*L 1=∑ v:Fin k×Fin k,let b:GaussianInt:=⟨v.1,v.2⟩;if ⟨2,2⟩∣b-1 then jacobiSym n b.norm.natAbs*conj (a^2*ζ b-a*ζ (a*b)) else 0)∧(∀(Ω:Type)[Field Ω][CharZero Ω][IsAlgClosed Ω][Algebra.IsAlgebraic ℚ Ω](K:Type)[Field K][NumberField K][Algebra K Ω](n:ℕ),0<n→∃ B:ℕ,∀ p>B,p.Prime→∀(r:ℕ)(D:IntermediateField K Ω)[NumberField D](N:IntermediateField D Ω)[NumberField N][IsGalois D N][DecidableEq D][DecidableEq N],Module.finrank D N∣p^r→let W:WeierstrassCurve D:=⟨0,0,0,-n^2,0⟩
∀(x y:N)(h:(W.baseChange N).toAffine.Nonsingular x y)(P:(W.baseChange D).toAffine.Point),adjoin D {x,y}=⊤→p^r•(Point.some x y h)=Point.baseChange (W':=W.toAffine) D N P→∀(v:HeightOneSpectrum (𝓞 D))(j:HeightOneSpectrum (𝓞 N)),(p:𝓞 D)∉v.asIdeal→j.asIdeal.LiesOver v.asIdeal→j.asIdeal.ramificationIdx (𝓞 D)=1)∧(∀ n:ℕ,0<n→∀ M:PeriodPair,let ω:=∫ x in Ioi (n:ℝ),(√(x^3-n^2*x))⁻¹
M.ω₁=ω→M.ω₂=I*ω→∀ p:ℕ,p.Prime→p%4=1→¬p∣2*n→∀ q:GaussianInt,q.norm.natAbs=p→let K:=ℚ⟮I⟯
let Ω:=algebraicClosure K ℂ
let t:=M.ω₁/q^1
let T:=(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap Ω.val
∀[NumberField T](w:HeightOneSpectrum (𝓞 T))(z:𝓞 T),z∈w.asIdeal→(z:T).1.1=q→let O:=w.adicCompletionIntegers T
HenselianLocalRing O∧Nonempty (ResidueField O≃+*ZMod p)∧∃(τ:O)(u:Oˣ),maximalIdeal O=span {τ}∧u*τ^(p-1)=p∧residue O u≠-1)∧∀(O:Type)[CommRing O][IsDomain O][IsLocalRing O](p:ℕ),p.Prime→p≠2→∀(τ:O)(δ:O≃+*O)(k:ℕ)(χ:Additive Oˣ→+ZMod p),Nonempty (ResidueField O≃+*ZMod p)→(∀ c,∃ y,(1+τ*y)^p=1+τ^p*c)→maximalIdeal O=span {τ}→δ τ-k*τ∈maximalIdeal O^2→ orderOf (k:ZMod p)=p-1→(∃ v:Oˣ,χ v≠0)→(∀ v:Oˣ,χ (Units.map δ.toMonoidHom v)=k*χ v)→∀ u u₀:Oˣ,maximalIdeal O=span {u.1-u₀.1}→χ (u/u₀)≠0

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1
section
open NumberField IsDedekindDomain Function Module MulAut Additive Representation
open scoped Classical NumberField
def H2 : Prop :=
  (∀ (F:Type) [Field F] [NumberField F] (w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F;∃ (p:HeightOneSpectrum (𝓞 ℚ)) (i:p.adicCompletion ℚ→+*L),Continuous i∧i.Finite∧∀ d:L≃+*L,(∀ z,Valued.v (d z)=Valued.v z)→∀ z,d (i z)=i z)∧
∀ (L Y:Type) [Field L] [Field Y] [Algebra L Y] [FiniteDimensional L Y],let N:=(Units.map (Algebra.norm L (S:=Y))).range
(∀ (K:Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K L] [FiniteDimensional K L] [IsGalois L Y] [IsCyclic Gal(Y/L)],N.index=finrank L Y)∧
∀ p:HeightOneSpectrum (𝓞 ℚ),
let k:=p.adicCompletion ℚ
let Ω:=SeparableClosure k
let A:=Rep.ofAlgebraAutOnUnits k Ω
let G:=Gal(Ω/k)
let S:=ClosedSubgroup G
let M (H J:S):=J.1.subgroupOf H.1
(∀ (H J:S) [H.1.FiniteIndex],J≤H→∀ [(M H J).Normal] [Fintype (H.1⧸M H J)] [IsCyclic (H.1⧸M H J)],let P:=(Rep.res H.1.subtype A).quotientToInvariants (M H J);Nat.card (tateCohomology P 0)=Nat.card (H.1⧸M H J)∧Subsingleton (tateCohomology P (-1)))∧
letI:Module ℤ A.V:=A.hV2
let B (H:S):=(invariants (A.ρ.comp H.1.subtype)).toAddSubgroup
(let T:S:=⟨⊤,isClosed_univ⟩
let Z:=(Int.castRingHom (∀ n:ℕ+,ZMod n)).range.topologicalClosure
∃ (d:G→*Multiplicative Z) (v:B T→+Z),Continuous d∧Surjective d∧(∀ m:ℤ,(m:Z)∈v.range)∧(∀ (n:ℕ+) (x:B T),(v x).1 n=0→∃ y,n.1•v y=v x)∧∀ (H:S) [H.1.FiniteIndex] (z:Z),(∃ a:B T,(∃ b:B H,∑ᶠ q:T.1⧸M T H,A.ρ q.out b=a)∧v a=z)↔∃ a,(H.1.map d).index•v a=z)∧
((∀ (H J:S) [H.1.FiniteIndex],let Q:=H.1⧸M H J;J≤H→∀ [(M H J).Normal] [Fintype Q] [IsMulCommutative Q],∃ f:B H→+Additive Q,Surjective f∧(∀ a,f a=0↔∃ b:B J,∑ᶠ q:Q,A.ρ q.out b=a)∧∀ s,H.1.map (conj s)=H.1→J.1.map (conj s)=J.1→∀ (x y:B H) (a b:H.1),y.1=A.ρ s x→b.1=s*a*s⁻¹→f x=ofMul (a:Q)→f y=ofMul (b:Q))→∀ [Algebra k L] [FiniteDimensional k L] [IsAbelianGalois L Y] [Algebra k Y] [IsScalarTower k L Y],∃ f:Lˣ→*Gal(Y/L),Surjective f∧f.ker=N∧∀ (d:Gal(L/k)) (s:Gal(Y/k)),(∀ z,s (algebraMap L Y z)=algebraMap L Y (d z))→∀ u z,s (f u z)=f (Units.map d u) (s z))

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical
open Set MeasureTheory Complex IntermediateField IsLocalRing
def H3 : Prop :=
  (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  let N := fun (H J : S) (a : A.V) =>
    ∃ b : B J, ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b.val = a
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z),
  Continuous d → Function.Surjective d →
  (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ a : B T, N T H a ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)],
    let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧
      Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)],
    let Q := U H ⧸ M H J
    ∃ f : B H →+ Additive Q, Function.Surjective f ∧
      (∀ a, f a = 0 ↔ N H J a) ∧
      ∀ s : G, (U H).map (MulAut.conj s) = U H → (U J).map (MulAut.conj s) = U J →
        ∀ (x y : B H) (a b : U H), y.val = A.ρ s x.val → b.val = s * a.val * s⁻¹ →
        f x = Additive.ofMul (a : Q) → f y = Additive.ofMul (b : Q)) ∧
(∀ (O:Type) [CommRing O] [IsDomain O] [HenselianLocalRing O] (p:ℕ),p.Prime →
  Nonempty (ResidueField O≃+*ZMod p) →
  ∀ (s:O) (u:Oˣ),maximalIdeal O=Ideal.span {s} → (u:O)*s^(p-1)=(p:O) → residue O (u:O)≠ -1 →
  ∀t:O,maximalIdeal O=Ideal.span {t} → ∀c:O,∃y:O,(1+t*y)^p=1+t^p*c)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1
section
open Set hiding inclusion
open MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing WeierstrassCurve.Affine
open scoped Classical NumberField
open Complex
open IsDedekindDomain NumberField
open scoped Classical NumberField
set_option maxHeartbeats 3000000 in
def H4 : Prop :=
  ∀n:ℕ,0<n→∀M:PeriodPair,M.ω₁=((∫x in Ioi (n:ℝ),(Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹):ℝ)→M.ω₂=I*M.ω₁→
(∃P:(⟨0,0,0,-(n:ℚ)^2,0⟩:WeierstrassCurve ℚ).toAffine.Point,¬IsOfFinAddOrder P)→
∃B:ℕ,∀p>B,p.Prime→p%4=1→¬p∣2*n→∀q:GaussianInt,q.norm.natAbs=p→
let K:=ℚ⟮I⟯;let Ω:=algebraicClosure K ℂ;let A(r:ℕ):=(let s:=M.ω₁/(q:ℂ)^r;(adjoin K {M.weierstrassP s,M.derivWeierstrassP s/2}).comap Ω.val);let T:=A 1
∀[NumberField T](w:HeightOneSpectrum (𝓞 T))(z:𝓞 T),z∈w.asIdeal→(((z:T):Ω):ℂ)=(q:ℂ)→
∃(r:ℕ)(h:T≤A (r+1)),let D:=A (r+1);letI:Algebra T D:=(inclusion h).toAlgebra
∃hD:NumberField D,letI:=hD
∃(v:HeightOneSpectrum (𝓞 D))(N:IntermediateField D Ω)(hN:NumberField N),letI:=hN
IsAbelianGalois D N∧(∀i≠v,(p:𝓞 D)∈i.asIdeal→∀j:HeightOneSpectrum (𝓞 N),j.asIdeal.LiesOver i.asIdeal→j.asIdeal.ramificationIdx (𝓞 D)=1)∧
let W:WeierstrassCurve D:=⟨0,0,0,-(n:D)^2,0⟩
(∃(x y:N)(h:(W.baseChange N).toAffine.Nonsingular x y)(P:(W.baseChange D).toAffine.Point),adjoin D {x,y}=⊤∧p^(r+1)•(.some x y h)=Point.baseChange (W':=W.toAffine) D N P)∧Module.finrank D N∣p^(r+1)∧
let C:=v.adicCompletion D;let L:=w.adicCompletion T;let O:=w.adicCompletionIntegers T
∀j:HeightOneSpectrum (𝓞 N),j.asIdeal.LiesOver v.asIdeal→
let E:=j.adicCompletion N;∃(f:L→+*C)(g:C→+*E),letI:=f.toAlgebra;letI:=g.toAlgebra
Continuous g∧(∀z:D,g (z:C)=(algebraMap D N z:E))∧(∀z:D,Algebra.norm L (z:C)=(Algebra.norm T z:L))∧
FiniteDimensional L C∧IsAbelianGalois L C∧FiniteDimensional C E∧IsAbelianGalois C E∧
let m:=maximalIdeal O;let k₀:=ZMod p
∃(τ:O)(δ:O≃+*O)(d:L≃+*L)(μ:C≃+*C)(σ:Gal(C/L))(k:ℕ)(κ:Gal(E/C)→*Multiplicative k₀),m=Ideal.span {τ}∧δ τ-k*τ∈m^2∧orderOf (k:k₀)=p-1∧
(∀z:O,d z=(δ z:O))∧(∀z,Valued.v (d z)=Valued.v z)∧(∀b:K,d (algebraMap K T b:L)=algebraMap K T b)∧(∀z,μ (f z)=f (d z))∧(∀(b:Gal(C/L))z,μ (b z)=b (μ z))∧
(∀t:Gal(C/L),t∈Subgroup.zpowers σ)∧Function.Surjective κ∧
∀(a:C≃+*C)(l:k₀),(a=μ∧l=k∨a=σ.toRingEquiv∧l=1)→(∀z,Valued.v (a z)=Valued.v z)∧∃s:E≃+*E,(∀z,s (g z)=g (a z))∧∀b c:Gal(E/C),(∀z,s (b z)=c (s z))→(κ c).toAdd=l*(κ b).toAdd

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St

set_option maxHeartbeats 4000000 in
theorem S1 : ∃ B : Prop, B = (set_option maxHeartbeats 1200000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p →
  let K:=ℚ⟮I⟯;
  let Ω:=algebraicClosure K ℂ;
  let A (r : ℕ) := (let t:=M.ω₁/(q:ℂ)^r;
                    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val);
  let T:=A 1;
  ∀ hT:NumberField T, letI:=hT;
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T), z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T; let L:=w.adicCompletion T; let e (x:T):L:=x;
  ∃ (r:ℕ) (h:T≤A (r+1)), let D:=A (r+1);
    letI : Algebra T D:=(IntermediateField.inclusion h).toAlgebra;
    ∃ hd:NumberField D, letI:=hd;
    ∃ (v:HeightOneSpectrum (𝓞 D)) (N:Type) (hn:Field N), letI:=hn;
    ∃ hN:NumberField N, letI:=hN;
    ∃ g:Algebra D N, letI:=g;
    FiniteDimensional D N ∧ IsAbelianGalois D N ∧ (∀ i:InfinitePlace D,i.IsComplex) ∧
    (∀ s:HeightOneSpectrum (𝓞 D),s≠v → ∀ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver s.asIdeal →
      t.asIdeal.ramificationIdx (𝓞 D)=1) ∧
    ∀ (x:(𝓞 D)ˣ) (b:K),
    ∀ u u₀:Oˣ, ((u:O):L)=e (Algebra.norm T x.val.val) →
      ((u₀:O):L)=e (algebraMap K T b) →
    let V:=v.adicCompletion D;
    (∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
      Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
      letI:Algebra V (t.adicCompletion N):=f.toAlgebra;
      ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=(x.val.val:V)) →
    ∃ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
      Nonempty (ResidueField O≃+*ZMod p) ∧ (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) ∧
      maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
      (∃ v:Oˣ,χ v≠0) ∧ (∀ v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) := ⟨_, rfl⟩

set_option maxHeartbeats 4000000 in
theorem S2 : ∃ B : Prop, B = (set_option maxHeartbeats 2200000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
  ∀(F:Type)[Field F][NumberField F](w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F
  ∀(Y:Type)[Field Y][Algebra L Y][FiniteDimensional L Y][IsAbelianGalois L Y],
  ∃ f:Lˣ→*Gal(Y/L),Function.Surjective f ∧ f.ker=(Units.map (Algebra.norm L (S:=Y))).range ∧
  ∀(d:L≃+*L)(s:Y≃+*Y),(∀z,Valued.v (d z)=Valued.v z) → (∀z:L,s (algebraMap L Y z)=algebraMap L Y (d z)) →
  ∀(u:Lˣ)(z:Y),s (f u z)=f (Units.map d.toMonoidHom u) (s z))) := ⟨_, rfl⟩

set_option maxHeartbeats 4000000 in
theorem S3 : ∃ B : Prop, B = (set_option maxHeartbeats 2200000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
  (∀(F:Type)[Field F][NumberField F](w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F
  ∀(Y:Type)[Field Y][Algebra L Y][FiniteDimensional L Y][IsAbelianGalois L Y],
  ∃ f:Lˣ→*Gal(Y/L),Function.Surjective f ∧ f.ker=(Units.map (Algebra.norm L (S:=Y))).range ∧
  ∀(d:L≃+*L)(s:Y≃+*Y),(∀z,Valued.v (d z)=Valued.v z) → (∀z:L,s (algebraMap L Y z)=algebraMap L Y (d z)) →
  ∀(u:Lˣ)(z:Y),s (f u z)=f (Units.map d.toMonoidHom u) (s z)) →
  ∀ n:ℕ,0<n → ∀ M:PeriodPair,M.ω₁=((∫ x in Ioi (n:ℝ),(Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹):ℝ) → M.ω₂=I*M.ω₁ →
  (∃ P:(⟨0,0,0,-(n:ℚ)^2,0⟩:WeierstrassCurve ℚ).toAffine.Point,¬IsOfFinAddOrder P) →
  ∃ B:ℕ,∀ p>B,p.Prime → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let K:=ℚ⟮I⟯;let Ω:=algebraicClosure K ℂ
  let A(r:ℕ):=(let t:=M.ω₁/(q:ℂ)^r;(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap Ω.val)
  let T:=A 1;∀hT:NumberField T,letI:=hT
  ∀(w:HeightOneSpectrum (𝓞 T))(z:𝓞 T),z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T;let L:=w.adicCompletion T
  ∃(r:ℕ)(h:T≤A (r+1)),let D:=A (r+1);letI:Algebra T D:=(inclusion h).toAlgebra
  ∃ hD:NumberField D,letI:=hD
  ∃(v:HeightOneSpectrum (𝓞 D))(N:IntermediateField D Ω)(hN:NumberField N),letI:=hN
  IsAbelianGalois D N ∧
  (∀i:HeightOneSpectrum (𝓞 D),i≠v → ∀j:HeightOneSpectrum (𝓞 N),j.asIdeal.LiesOver i.asIdeal → j.asIdeal.ramificationIdx (𝓞 D)=1) ∧
  ∀(x:(𝓞 D)ˣ)(b:K)(u u₀:Oˣ),((u:O):L)=(Algebra.norm T x.val.val:L) → ((u₀:O):L)=((algebraMap K T b:T):L) →
  let V:=v.adicCompletion D
  (∃t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃f:V→+*t.adicCompletion N,Continuous f ∧
    (∀c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧ letI:Algebra V (t.adicCompletion N):=f.toAlgebra
    ∃y:t.adicCompletion N,Algebra.norm V y=(x.val.val:V)) →
  ∃(τ:O)(δ:O≃+*O)(k:ℕ)(χ:Additive Oˣ→+ZMod p),maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
   (∃v:Oˣ,χ v≠0) ∧ (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) := ⟨_, rfl⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G1
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
set_option maxHeartbeats 4800000 in
theorem st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1 : ∃ B : Prop, B = (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p →
  let K:=ℚ⟮I⟯;
  let Ω:=algebraicClosure K ℂ;
  let A (r : ℕ) := (let t:=M.ω₁/(q:ℂ)^r;
                    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val);
  let T:=A 1;
  ∀ hT:NumberField T, letI:=hT;
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T), z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T; let L:=w.adicCompletion T; let e (x:T):L:=x;
  ∃ (r:ℕ) (h:T≤A (r+1)), let D:=A (r+1);
    letI : Algebra T D:=(IntermediateField.inclusion h).toAlgebra;
    ∃ hd:NumberField D, letI:=hd;
    ∃ (v:HeightOneSpectrum (𝓞 D)) (N:Type) (hn:Field N), letI:=hn;
    ∃ hN:NumberField N, letI:=hN;
    ∃ g:Algebra D N, letI:=g;
    FiniteDimensional D N ∧ IsAbelianGalois D N ∧ (∀ i:InfinitePlace D,i.IsComplex) ∧
    (∀ s:HeightOneSpectrum (𝓞 D),s≠v → ∀ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver s.asIdeal →
      t.asIdeal.ramificationIdx (𝓞 D)=1) ∧
    ∀ (x:(𝓞 D)ˣ) (b:K),
    ∀ u u₀:Oˣ, ((u:O):L)=e (Algebra.norm T x.val.val) →
      ((u₀:O):L)=e (algebraMap K T b) →
    let V:=v.adicCompletion D;
    (∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
      Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
      letI:Algebra V (t.adicCompletion N):=f.toAlgebra;
      ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=(x.val.val:V)) →
    ∃ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
      maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
      (∃ v:Oˣ,χ v≠0) ∧ (∀ v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0) := ⟨_, rfl⟩

theorem st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2 : ∃ B : Prop, B = (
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
  Nonempty (ResidueField O≃+*ZMod p) ∧
    ∀τ:O,maximalIdeal O=Ideal.span {τ} → ∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) := ⟨_, rfl⟩

set_option maxHeartbeats 665600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 : st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.choose → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.choose → (set_option maxHeartbeats 1200000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p →
  let K:=ℚ⟮I⟯;
  let Ω:=algebraicClosure K ℂ;
  let A (r : ℕ) := (let t:=M.ω₁/(q:ℂ)^r;
                    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val);
  let T:=A 1;
  ∀ hT:NumberField T, letI:=hT;
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T), z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T; let L:=w.adicCompletion T; let e (x:T):L:=x;
  ∃ (r:ℕ) (h:T≤A (r+1)), let D:=A (r+1);
    letI : Algebra T D:=(IntermediateField.inclusion h).toAlgebra;
    ∃ hd:NumberField D, letI:=hd;
    ∃ (v:HeightOneSpectrum (𝓞 D)) (N:Type) (hn:Field N), letI:=hn;
    ∃ hN:NumberField N, letI:=hN;
    ∃ g:Algebra D N, letI:=g;
    FiniteDimensional D N ∧ IsAbelianGalois D N ∧ (∀ i:InfinitePlace D,i.IsComplex) ∧
    (∀ s:HeightOneSpectrum (𝓞 D),s≠v → ∀ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver s.asIdeal →
      t.asIdeal.ramificationIdx (𝓞 D)=1) ∧
    ∀ (x:(𝓞 D)ˣ) (b:K),
    ∀ u u₀:Oˣ, ((u:O):L)=e (Algebra.norm T x.val.val) →
      ((u₀:O):L)=e (algebraMap K T b) →
    let V:=v.adicCompletion D;
    (∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
      Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
      letI:Algebra V (t.adicCompletion N):=f.toAlgebra;
      ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=(x.val.val:V)) →
    ∃ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
      Nonempty (ResidueField O≃+*ZMod p) ∧ (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) ∧
      maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
      (∃ v:Oˣ,χ v≠0) ∧ (∀ v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) := by
  intro x1 x2
  replace x1 := (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.choose_spec).mp x1
  replace x2 := (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.choose_spec).mp x2
  revert x2
  revert x1
  intro character residue
  refine fun n hn M h₁ h₂ P hP => ?_
  have obt_1 := character n hn M h₁ h₂ P hP
  obtain ⟨B,hB⟩ := obt_1
  refine ⟨B,?_⟩
  refine fun p hp hb hm hg q hq hT w z hz he => ?_
  have obt_2 := residue n hn M h₁ h₂ p hp hm hg q hq hT w z hz he
  obtain ⟨ρ,powers⟩ := obt_2
  have data:=hB p hp hb hm hg q hq hT w z hz he
  obtain ⟨r,le,hd,v,N,field,hN,g,fd,ab,hC,hu,detect⟩:=data
  refine ⟨r,le,hd,v,N,field,hN,g,fd,ab,hC,hu,?_⟩
  refine fun x b u u₀ h h₀ norm => ?_
  have obt_3 := detect x b u u₀ h h₀ norm
  obtain ⟨τ,δ,k,χ,m,tangent,ord,nonzero,eigen,kernel⟩ := obt_3
  exact ⟨τ,δ,k,χ,ρ,powers τ m,m,tangent,ord,nonzero,eigen,kernel⟩

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G1
section
open Set hiding inclusion
open MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
open Complex
open Complex

section
end


section
end

set_option maxHeartbeats 588800000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S2.choose → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S3.choose → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.choose := by
  intro sx1 sx2
  replace sx1 := OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S2.choose_spec.mp sx1
  replace sx2 := OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S3.choose_spec.mp sx2
  revert sx1 sx2
  intro x1 x2
  refine (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.choose_spec).mpr ?_
  revert x2
  revert x1
  intro reciprocity geom
  refine fun n hn M h₁ h₂ P hP => ?_
  have hper:M.ω₂=I*M.ω₁:=h₂.trans (congrArg (fun z:ℂ=>I*z) h₁).symm
  have obt_4 := geom reciprocity n hn M h₁ hper ⟨P,hP⟩
  obtain ⟨B,choose⟩ := obt_4
  refine ⟨B,fun p hp hB hs hg q hq hT w z hz he=>?_⟩
  have obt_5 := choose p hB hp hs hg q hq hT w z hz he
  obtain ⟨r,h,hD,v,N,hN,ab,un,detect⟩ := obt_5
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A(r:ℕ):=(let t:=M.ω₁/(q:ℂ)^r;(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap Ω.val)
  let T:=A 1
  let D:=A (r+1)
  letI:NumberField D:=hD
  letI:NumberField N:=hN
  have fd:FiniteDimensional D N:=Module.Finite.of_restrictScalars_finite ℚ D N
  have pure (j:InfinitePlace D):j.IsComplex:=by
    let i:K:=⟨I,subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    have hh : i^2= -1 := K.val.injective I_sq
    apply InfinitePlace.not_isReal_iff_isComplex.mp
    intro real
    let f:K→+*ℝ:=(InfinitePlace.embedding_of_isReal real).comp (algebraMap K D)
    have e:=congrArg f hh
    simp only [map_pow,map_neg,map_one] at e
    nlinarith [sq_nonneg (f i)]
  refine ⟨r,h,hD,v,N,inferInstance,hN,inferInstance,fd,ab,pure,un,?_⟩
  refine fun x b u u₀ he₁ he₀ hloc=>?_
  apply detect x b u u₀ he₁ he₀
  obtain ⟨t,hv,g,hg,hc,y,hy⟩:=hloc
  exact ⟨t,hv,g,hg,hc,(y:t.adicCompletion N),hy⟩

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G1
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField

section
end


section
end

set_option maxHeartbeats 51200000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1 : (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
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
  ∀ (O:Type) [CommRing O] [IsDomain O] [HenselianLocalRing O] (p:ℕ),p.Prime →
  Nonempty (ResidueField O≃+*ZMod p) →
  ∀ (s:O) (u:Oˣ),maximalIdeal O=Ideal.span {s} → (u:O)*s^(p-1)=(p:O) → residue O (u:O)≠ -1 →
  ∀t:O,maximalIdeal O=Ideal.span {t} → ∀c:O,∃y:O,(1+t*y)^p=1+t^p*c)) → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.choose := by
  intro x1 x2
  refine (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.choose_spec).mpr ?_
  revert x2
  revert x1
  intro first lifting
  refine fun n hn M h₁ h₂ p hp hm good q hq hT w z hz he => ?_
  have obt_6 := first n hn M h₁ h₂ p hp hm good q hq hT w z hz he
  obtain ⟨hensel,ρ,s,u,hs,hu,hr⟩ := obt_6
  letI:=hensel
  exact ⟨ρ,lifting _ p hp ρ s u hs hu hr⟩

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G1

set_option maxHeartbeats 16000000 in
theorem glue : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S2.choose → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S3.choose → (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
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
  ∀ (O:Type) [CommRing O] [IsDomain O] [HenselianLocalRing O] (p:ℕ),p.Prime →
  Nonempty (ResidueField O≃+*ZMod p) →
  ∀ (s:O) (u:Oˣ),maximalIdeal O=Ideal.span {s} → (u:O)*s^(p-1)=(p:O) → residue O (u:O)≠ -1 →
  ∀t:O,maximalIdeal O=Ideal.span {t} → ∀c:O,∃y:O,(1+t*y)^p=1+t^p*c)) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S1.choose := by
  first
    | exact fun sx1 sx2 sx3 sx4 => ((fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 h1 h2) (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1 h3 h4)) sx1 sx2 sx3 sx4)
    | exact fun sx1 sx2 sx3 sx4 => ((fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 h1 h2) (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1 h3 h4)) sx1 (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S3.choose_spec.mp sx2) sx3 sx4)
    | exact fun sx1 sx2 sx3 sx4 => ((fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 h1 h2) (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1 h3 h4)) (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S2.choose_spec.mp sx1) sx2 sx3 sx4)
    | exact fun sx1 sx2 sx3 sx4 => ((fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 h1 h2) (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1 h3 h4)) (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S2.choose_spec.mp sx1) (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S3.choose_spec.mp sx2) sx3 sx4)
    | exact fun sx1 sx2 sx3 sx4 => (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S1.choose_spec.mpr ((fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 h1 h2) (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1 h3 h4)) sx1 sx2 sx3 sx4))
    | exact fun sx1 sx2 sx3 sx4 => (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S1.choose_spec.mpr ((fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 h1 h2) (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1 h3 h4)) sx1 (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S3.choose_spec.mp sx2) sx3 sx4))
    | exact fun sx1 sx2 sx3 sx4 => (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S1.choose_spec.mpr ((fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 h1 h2) (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1 h3 h4)) (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S2.choose_spec.mp sx1) sx2 sx3 sx4))
    | exact fun sx1 sx2 sx3 sx4 => (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S1.choose_spec.mpr ((fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 h1 h2) (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1 h3 h4)) (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S2.choose_spec.mp sx1) (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S3.choose_spec.mp sx2) sx3 sx4))

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G2
section
open NumberField IsDedekindDomain
open scoped Classical NumberField

section
end

theorem st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2 : ∃ B : Prop, B = (
  (∀(K:Type)[Field K][ValuativeRel K][TopologicalSpace K][IsNonarchimedeanLocalField K]
   (L:Type)[Field L][Algebra K L][FiniteDimensional K L](Y:Type)[Field Y][Algebra L Y]
   [FiniteDimensional L Y][IsGalois L Y][IsCyclic Gal(Y/L)],
   Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S:=Y))).range)=Module.finrank L Y) →
  ∀(F:Type)[Field F][NumberField F](w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F
  ∀(Y:Type)[Field Y][Algebra L Y][FiniteDimensional L Y][IsAbelianGalois L Y],
  ∃ f:Lˣ→*Gal(Y/L),Function.Surjective f ∧ f.ker=(Units.map (Algebra.norm L (S:=Y))).range ∧
  ∀(d:L≃+*L)(s:Y≃+*Y),(∀z,Valued.v (d z)=Valued.v z) → (∀z:L,s (algebraMap L Y z)=algebraMap L Y (d z)) →
  ∀(u:Lˣ)(z:Y),s (f u z)=f (Units.map d.toMonoidHom u) (s z)) := ⟨_, rfl⟩

set_option maxHeartbeats 25600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField in (
  ∀(K:Type)[Field K][ValuativeRel K][TopologicalSpace K][IsNonarchimedeanLocalField K]
   (L:Type)[Field L][Algebra K L][FiniteDimensional K L](Y:Type)[Field Y][Algebra L Y]
   [FiniteDimensional L Y][IsGalois L Y][IsCyclic Gal(Y/L)],
   Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S:=Y))).range)=Module.finrank L Y)) → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.choose → (set_option maxHeartbeats 2200000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
  ∀(F:Type)[Field F][NumberField F](w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F
  ∀(Y:Type)[Field Y][Algebra L Y][FiniteDimensional L Y][IsAbelianGalois L Y],
  ∃ f:Lˣ→*Gal(Y/L),Function.Surjective f ∧ f.ker=(Units.map (Algebra.norm L (S:=Y))).range ∧
  ∀(d:L≃+*L)(s:Y≃+*Y),(∀z,Valued.v (d z)=Valued.v z) → (∀z:L,s (algebraMap L Y z)=algebraMap L Y (d z)) →
  ∀(u:Lˣ)(z:Y),s (f u z)=f (Units.map d.toMonoidHom u) (s z))) := by
  intro x1 x2
  replace x2 := (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.choose_spec).mp x2
  revert x2
  revert x1
  exact (
 fun h reciprocity=>reciprocity h)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G2
section
open NumberField IsDedekindDomain
open scoped NumberField Classical

section
end


section
end


section
end

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G2
section
open NumberField IsDedekindDomain
open scoped NumberField Classical
private theorem fromLocalCompletions : (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
  let L := w.adicCompletion F
  ∃ p : HeightOneSpectrum (𝓞 ℚ), ∃ i : p.adicCompletion ℚ →+* L,
    Continuous i ∧ (letI := i.toAlgebra; FiniteDimensional (p.adicCompletion ℚ) L) ∧
    ∀ (d : L ≃+* L), (∀ z : L, Valued.v (d z) = Valued.v z) →
      ∀ z : p.adicCompletion ℚ, d (i z) = i z) → ((∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (Y : Type) [Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsGalois L Y] [IsCyclic Gal(Y/L)],
    Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S := Y))).range) = Module.finrank L Y) →
  ∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  ∀ (L Y : Type) [Field L] [Algebra k L] [FiniteDimensional k L]
    [Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsAbelianGalois L Y]
    [Algebra k Y] [IsScalarTower k L Y],
    ∃ f : Lˣ →* Gal(Y/L), Function.Surjective f ∧
      f.ker = (Units.map (Algebra.norm L (S := Y))).range ∧
      ∀ (d : Gal(L/k)) (s : Gal(Y/k)),
      (∀ z : L, s (algebraMap L Y z) = algebraMap L Y (d z)) →
      ∀ (u : Lˣ) (z : Y), s (f u z) = f (Units.map d.toMonoidHom u) (s z)) → (
  (∀(K:Type)[Field K][ValuativeRel K][TopologicalSpace K][IsNonarchimedeanLocalField K]
   (L:Type)[Field L][Algebra K L][FiniteDimensional K L](Y:Type)[Field Y][Algebra L Y]
   [FiniteDimensional L Y][IsGalois L Y][IsCyclic Gal(Y/L)],
   Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S:=Y))).range)=Module.finrank L Y) →
  ∀(F:Type)[Field F][NumberField F](w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F
  ∀(Y:Type)[Field Y][Algebra L Y][FiniteDimensional L Y][IsAbelianGalois L Y],
  ∃ f:Lˣ→*Gal(Y/L),Function.Surjective f ∧ f.ker=(Units.map (Algebra.norm L (S:=Y))).range ∧
  ∀(d:L≃+*L)(s:Y≃+*Y),(∀z,Valued.v (d z)=Valued.v z) → (∀z:L,s (algebraMap L Y z)=algebraMap L Y (d z)) →
  ∀(u:Lˣ)(z:Y),s (f u z)=f (Units.map d.toMonoidHom u) (s z)) := by
  intro base relative index F _ _ w L Y _ _ _ _
  have obg_1 := base F w
  obtain ⟨p, i, _, hfinite, fixed⟩ := obg_1
  let k := p.adicCompletion ℚ
  let : Algebra k L := i.toAlgebra
  have : FiniteDimensional k L := hfinite
  let : Algebra k Y := ((algebraMap L Y).comp i).toAlgebra
  let : IsScalarTower k L Y := .of_algebraMap_eq' rfl
  have obg_2 := relative index p L Y
  obtain ⟨f, hf, hk, naturality⟩ := obg_2
  refine ⟨f, hf, hk, ?_⟩
  intro d s hd hs u z
  let d' : Gal(L/k) := { d with commutes' := fixed d hd }
  have hs' (t : k) : s (algebraMap k Y t) = algebraMap k Y t :=
    (hs (i t)).trans (congrArg (algebraMap L Y) (fixed d hd t))
  let s' : Gal(Y/k) := { s with commutes' := hs' }
  exact naturality d' s' hs u z

private theorem fromAbstract : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  let N := fun (H J : S) (a : A.V) =>
    ∃ b : B J, ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b.val = a
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z),
  Continuous d → Function.Surjective d →
  (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ a : B T, N T H a ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)],
    let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧
      Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)],
    let Q := U H ⧸ M H J
    ∃ f : B H →+ Additive Q, Function.Surjective f ∧
      (∀ a, f a = 0 ↔ N H J a) ∧
      ∀ s : G, (U H).map (MulAut.conj s) = U H → (U J).map (MulAut.conj s) = U J →
        ∀ (x y : B H) (a b : U H), y.val = A.ρ s x.val → b.val = s * a.val * s⁻¹ →
        f x = Additive.ofMul (a : Q) → f y = Additive.ofMul (b : Q))) → (∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let G := Gal(Ω/k)
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∃ (d : G →* Multiplicative Z) (v : B T →+ Z), Continuous d ∧ Function.Surjective d ∧
    (∀ m : ℤ, (m : Z) ∈ v.range) ∧
    (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) ∧
    ∀ (H : S) [(U H).FiniteIndex] (z : Z),
      (∃ a : B T, (∃ b : B H, ∑ᶠ q : U T ⧸ (U H).subgroupOf (U T), A.ρ q.out.val b.val = a.val) ∧ v a = z) ↔
      ∃ a, ((U H).map d).index • v a = z) → ((∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (Y : Type) [Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsGalois L Y] [IsCyclic Gal(Y/L)],
    Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S := Y))).range) = Module.finrank L Y) →
  ∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let S := ClosedSubgroup Gal(Ω/k)
  let U := fun H : S => H.toSubgroup
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [((U J).subgroupOf (U H)).Normal]
    [Fintype (U H ⧸ (U J).subgroupOf (U H))] [IsCyclic (U H ⧸ (U J).subgroupOf (U H))],
    let P := (Rep.res (U H).subtype A).quotientToInvariants ((U J).subgroupOf (U H))
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ (U J).subgroupOf (U H)) ∧
      Subsingleton (tateCohomology P (-1))) → (∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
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
        ∀ (u : Lˣ) (z : Y), s (f u z) = f (Units.map d.toMonoidHom u) (s z)) → ((∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (Y : Type) [Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsGalois L Y] [IsCyclic Gal(Y/L)],
    Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S := Y))).range) = Module.finrank L Y) →
  ∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  ∀ (L Y : Type) [Field L] [Algebra k L] [FiniteDimensional k L]
    [Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsAbelianGalois L Y]
    [Algebra k Y] [IsScalarTower k L Y],
    ∃ f : Lˣ →* Gal(Y/L), Function.Surjective f ∧
      f.ker = (Units.map (Algebra.norm L (S := Y))).range ∧
      ∀ (d : Gal(L/k)) (s : Gal(Y/k)),
      (∀ z : L, s (algebraMap L Y z) = algebraMap L Y (d z)) →
      ∀ (u : Lˣ) (z : Y), s (f u z) = f (Units.map d.toMonoidHom u) (s z)) := by
  intro core values tate field index p
  have obg_3 := values p
  obtain ⟨d,v,hd,sd,vi,divides,norms⟩ := obg_3
  exact field p (core _ _ d v hd sd vi divides norms (tate index p))

set_option maxHeartbeats 6400000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  let N := fun (H J : S) (a : A.V) =>
    ∃ b : B J, ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b.val = a
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z),
  Continuous d → Function.Surjective d →
  (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ a : B T, N T H a ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)],
    let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧
      Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)],
    let Q := U H ⧸ M H J
    ∃ f : B H →+ Additive Q, Function.Surjective f ∧
      (∀ a, f a = 0 ↔ N H J a) ∧
      ∀ s : G, (U H).map (MulAut.conj s) = U H → (U J).map (MulAut.conj s) = U J →
        ∀ (x y : B H) (a b : U H), y.val = A.ρ s x.val → b.val = s * a.val * s⁻¹ →
        f x = Additive.ofMul (a : Q) → f y = Additive.ofMul (b : Q))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
  (∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let G := Gal(Ω/k)
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∃ (d : G →* Multiplicative Z) (v : B T →+ Z), Continuous d ∧ Function.Surjective d ∧
    (∀ m : ℤ, (m : Z) ∈ v.range) ∧
    (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) ∧
    ∀ (H : S) [(U H).FiniteIndex] (z : Z),
      (∃ a : B T, (∃ b : B H, ∑ᶠ q : U T ⧸ (U H).subgroupOf (U T), A.ρ q.out.val b.val = a.val) ∧ v a = z) ↔
      ∃ a, ((U H).map d).index • v a = z
  ) ∧
  ((∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (Y : Type) [Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsGalois L Y] [IsCyclic Gal(Y/L)],
    Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S := Y))).range) = Module.finrank L Y) →
  ∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let S := ClosedSubgroup Gal(Ω/k)
  let U := fun H : S => H.toSubgroup
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [((U J).subgroupOf (U H)).Normal]
    [Fintype (U H ⧸ (U J).subgroupOf (U H))] [IsCyclic (U H ⧸ (U J).subgroupOf (U H))],
    let P := (Rep.res (U H).subtype A).quotientToInvariants ((U J).subgroupOf (U H))
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ (U J).subgroupOf (U H)) ∧
      Subsingleton (tateCohomology P (-1))
  ))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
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
  ))) → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.choose := by
  intro x1 x2 x3
  refine (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.choose_spec).mpr ?_
  revert x3
  revert x2
  revert x1
  exact (
 fun core pair place =>
  fromLocalCompletions place.1 (fromAbstract core pair.1 pair.2 place.2))

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G2

set_option maxHeartbeats 16000000 in
theorem glue : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField in (
  ∀(K:Type)[Field K][ValuativeRel K][TopologicalSpace K][IsNonarchimedeanLocalField K]
   (L:Type)[Field L][Algebra K L][FiniteDimensional K L](Y:Type)[Field Y][Algebra L Y]
   [FiniteDimensional L Y][IsGalois L Y][IsCyclic Gal(Y/L)],
   Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S:=Y))).range)=Module.finrank L Y)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  let N := fun (H J : S) (a : A.V) =>
    ∃ b : B J, ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b.val = a
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z),
  Continuous d → Function.Surjective d →
  (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ a : B T, N T H a ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)],
    let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧
      Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)],
    let Q := U H ⧸ M H J
    ∃ f : B H →+ Additive Q, Function.Surjective f ∧
      (∀ a, f a = 0 ↔ N H J a) ∧
      ∀ s : G, (U H).map (MulAut.conj s) = U H → (U J).map (MulAut.conj s) = U J →
        ∀ (x y : B H) (a b : U H), y.val = A.ρ s x.val → b.val = s * a.val * s⁻¹ →
        f x = Additive.ofMul (a : Q) → f y = Additive.ofMul (b : Q))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
  (∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let G := Gal(Ω/k)
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∃ (d : G →* Multiplicative Z) (v : B T →+ Z), Continuous d ∧ Function.Surjective d ∧
    (∀ m : ℤ, (m : Z) ∈ v.range) ∧
    (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) ∧
    ∀ (H : S) [(U H).FiniteIndex] (z : Z),
      (∃ a : B T, (∃ b : B H, ∑ᶠ q : U T ⧸ (U H).subgroupOf (U T), A.ρ q.out.val b.val = a.val) ∧ v a = z) ↔
      ∃ a, ((U H).map d).index • v a = z
  ) ∧
  ((∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (Y : Type) [Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsGalois L Y] [IsCyclic Gal(Y/L)],
    Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S := Y))).range) = Module.finrank L Y) →
  ∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let S := ClosedSubgroup Gal(Ω/k)
  let U := fun H : S => H.toSubgroup
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [((U J).subgroupOf (U H)).Normal]
    [Fintype (U H ⧸ (U J).subgroupOf (U H))] [IsCyclic (U H ⧸ (U J).subgroupOf (U H))],
    let P := (Rep.res (U H).subtype A).quotientToInvariants ((U J).subgroupOf (U H))
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ (U J).subgroupOf (U H)) ∧
      Subsingleton (tateCohomology P (-1))
  ))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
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
  ))) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S2.choose := by
  first
    | exact fun sx1 sx2 sx3 sx4 => ((fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 h1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 h2 h3 h4)) sx1 sx2 sx3 sx4)
    | exact fun sx1 sx2 sx3 sx4 => (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S2.choose_spec.mpr ((fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 h1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 h2 h3 h4)) sx1 sx2 sx3 sx4))

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G3
section
open Set hiding inclusion
open MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing WeierstrassCurve.Affine
open scoped Classical NumberField
open Complex
open IsDedekindDomain NumberField
open scoped Classical NumberField

section
end


section
end

private theorem descend {A B k:Type*} [AddCommGroup A] [AddCommGroup B] [Field k]
    (N:A→+B) (s d:A→+A) (D:B→+B) (q:k) (hq:q≠1)
    (hN:∀ x,N (d x)=D (N x))
    (h90:∀ x,N x=0 → ∃ y,x=y-s y)
    (hrange:∀ x,∃ y,N y=D x-x)
    (α:A→+k) (ha:Function.Surjective α) (hs:∀ x,α (s x)=α x) (hd:∀ x,α (d x)=q*α x) :
    ∃ β:B→+k,Function.Surjective β ∧ (∀ x,β (N x)=α x) ∧ ∀ x,β (D x)=q*β x := by
  have same (x y:A) (h:N x=N y) : α x=α y := by
    have hh : N (x-y)=0 := by rw [map_sub,h,sub_self]
    have obt_1 := h90 _ hh
    obtain ⟨t,ht⟩ := obt_1
    apply sub_eq_zero.mp
    rw [←map_sub,ht,map_sub,hs,sub_self]
  let l (x:B) := (hrange x).choose
  have hl (x:B) : N (l x)=D x-x := (hrange x).choose_spec
  have hn : q-1≠0 := sub_ne_zero.mpr hq
  let β:B→+k := {
    toFun x := α (l x)/(q-1)
    map_zero' := by
      have h : α (l 0)=α 0 := same _ _ (by simp [hl])
      rw [h,map_zero,zero_div]
    map_add' x y := by
      have h : α (l (x+y))=α (l x+l y) :=
        same _ _ (by rw [hl,map_add,map_add,hl,hl]; abel)
      rw [h,map_add,add_div] }
  have hb (x:A) : β (N x)=α x := by
    have h : α (l (N x))=α (d x-x) := same _ _ (by rw [hl,map_sub,hN])
    change α (l (N x))/(q-1)=α x
    rw [h,map_sub,hd,div_eq_iff hn]; ring
  refine ⟨β,fun x => ?_,hb,fun x => ?_⟩
  · have obt_2 := ha x
    obtain ⟨y,hy⟩ := obt_2
    exact ⟨N y,(hb y).trans hy⟩
  · have h : α (l (D x))=α (d (l x)) := same _ _ (by rw [hl,hN,hl,map_sub])
    change α (l (D x))/(q-1)=q*(α (l x)/(q-1))
    rw [h,hd,mul_div_assoc]

lemma norm_hilbert90 {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L] [IsCyclic (L≃ₐ[F]L)] (σ : L≃ₐ[F]L) (hσ : ∀ g, g∈Subgroup.zpowers σ)
    (x : Lˣ) (hx : Units.map (Algebra.norm F : L→*F) x=1) :
    ∃ y : Lˣ, x=y / Units.map σ.toMonoidHom y := by
  have hnorm : Algebra.norm F (x:L) = 1 := congrArg Units.val hx
  have obt_3 := groupCohomology.exists_div_of_norm_eq_one hσ hnorm
  obtain ⟨y,hy⟩ := obt_3
  refine ⟨y,Units.ext ?_⟩
  rw [Units.val_div_eq_div_val,Units.coe_map]
  change (x:L)=(y:L)/σ (y:L)
  exact hy.symm

private lemma integral_displacement {T:Type} [Field T] [NumberField T] (w:HeightOneSpectrum (𝓞 T))
    (d:w.adicCompletion T≃+*w.adicCompletion T) (hd:∀z,Valued.v (d z)=Valued.v z) (x:(w.adicCompletion T)ˣ) :
    ∃u:(w.adicCompletionIntegers T)ˣ,Units.map (algebraMap (w.adicCompletionIntegers T) (w.adicCompletion T)).toMonoidHom u=Units.map d.toMonoidHom x/x := by
  let u:=Units.map d.toMonoidHom x/x
  have hu:Valued.v (u:w.adicCompletion T)=1:=by
    dsimp only [u]
    rw [Units.val_div_eq_div_val,Units.coe_map]
    change Valued.v (d x/x)=1
    rw [map_div₀,hd,div_self (by simpa using x.ne_zero)]
  let a:w.adicCompletionIntegers T:=⟨u,hu.le⟩
  let b:w.adicCompletionIntegers T:=⟨↑u⁻¹,by change Valued.v (↑u⁻¹:w.adicCompletion T)≤1; rw [Units.val_inv_eq_inv_val,map_inv₀,hu,inv_one]⟩
  exact ⟨⟨a,b,Subtype.ext u.val_inv,Subtype.ext u.inv_val⟩,Units.ext rfl⟩

set_option maxHeartbeats 6000000 in
theorem obtain_character
    {T D N:Type} [Field T] [NumberField T] [Field D] [NumberField D] [Field N] [NumberField N]
    (w:HeightOneSpectrum (𝓞 T)) (v:HeightOneSpectrum (𝓞 D)) (j:HeightOneSpectrum (𝓞 N)) {p:ℕ} [Fact p.Prime]
    (f:w.adicCompletion T→+*v.adicCompletion D) (g:v.adicCompletion D→+*j.adicCompletion N) :
    let L:=w.adicCompletion T;let C:=v.adicCompletion D;let E:=j.adicCompletion N;let O:=w.adicCompletionIntegers T
    letI:=f.toAlgebra;letI:=g.toAlgebra
    ∀[FiniteDimensional L C][IsAbelianGalois L C][FiniteDimensional C E][IsAbelianGalois C E]
    (R:Lˣ→*Gal(C/L))(S:Cˣ→*Gal(E/C)),R.ker=(Units.map (Algebra.norm L (S:=C))).range →
    Function.Surjective S → S.ker=(Units.map (Algebra.norm C (S:=E))).range →
    ∀(δ:O≃+*O)(d:L≃+*L)(μ:C≃+*C)(σ:Gal(C/L))(k:ZMod p)(κ:Gal(E/C)→*Multiplicative (ZMod p)),k≠1 →
    (∀z:O,d z=(δ z:O)) → (∀z,Valued.v (d z)=Valued.v z) → (∀z,μ (f z)=f (d z)) →
    (∀(b:Gal(C/L))z,μ (b z)=b (μ z)) → (∀(x:Lˣ)z,μ (R x z)=R (Units.map d.toMonoidHom x) (μ z)) →
    (∀t:Gal(C/L),t∈Subgroup.zpowers σ) → Function.Surjective κ →
    (∀(a:C≃+*C)(l:ZMod p),(a=μ∧l=k∨a=σ.toRingEquiv∧l=1) →
       ∀x:Cˣ,(κ (S (Units.map a.toMonoidHom x))).toAdd=l*(κ (S x)).toAdd) →
    ∀(y:Eˣ)(x₀:Lˣ)(u u₀:Oˣ),d (x₀:L)=x₀ →
     ((u:O):L)=Algebra.norm L (Algebra.norm C (y:E)) → ((u₀:O):L)=x₀ →
     ∃χ:Additive Oˣ→+ZMod p,(∃x:Oˣ,χ x≠0)∧(∀x:Oˣ,χ (Units.map δ.toMonoidHom x)=k*χ x)∧χ (u/u₀)=0 := by
  intro L C E O _ _ _ _ R S hR onto hS δ d μ σ k κ hk hd hv hc comm equiv gen surj eigen y x₀ u u₀ h₀ hu hu₀
  letI:Algebra L C:=f.toAlgebra
  letI:Algebra C E:=g.toAlgebra
  let F:=Units.map (algebraMap O L).toMonoidHom
  let Nc:=Units.map (Algebra.norm L (S:=C))
  let Ne:=Units.map (Algebra.norm C (S:=E))
  let α:Additive Cˣ→+ZMod p:=(κ.comp S).toAdditive
  let Dd:=(Units.map d.toMonoidHom).toAdditive
  let Ds:=(Units.map σ.toMonoidHom).toAdditive
  let Dμ:=(Units.map μ.toMonoidHom).toAdditive
  haveI:IsCyclic Gal(C/L):=⟨σ,gen⟩
  have hn(x:Additive Cˣ):Nc.toAdditive (Dμ x)=Dd (Nc.toAdditive x):=by
    apply Units.ext
    change Algebra.norm L (μ (x.toMul:C))=d (Algebra.norm L (x.toMul:C))
    have eq:(algebraMap L C).comp d.toRingHom=μ.toRingHom.comp (algebraMap L C):=RingHom.ext (fun z=>(hc z).symm)
    symm
    rw [Algebra.norm_eq_of_equiv_equiv d μ eq]
    exact d.apply_symm_apply _
  have nr(x:Additive Lˣ):∃z,Nc.toAdditive z=Dd x-x:=by
    have e:R (Units.map d.toMonoidHom x.toMul)=R x.toMul:=by
      apply AlgEquiv.ext
      intro z
      have obt_4 := μ.surjective z
      obtain ⟨z,rfl⟩ := obt_4
      exact (equiv x.toMul z).symm.trans (comm _ _)
    have h:Units.map d.toMonoidHom x.toMul/x.toMul∈R.ker:=by
      apply MonoidHom.mem_ker.mpr
      rw [map_div,e,div_self']
    rw [hR] at h
    exact h
  have ha:Function.Surjective α:=surj.comp onto
  have obt_5 := descend Nc.toAdditive Ds Dμ Dd k hk hn
    (fun x hx=>norm_hilbert90 σ gen x.toMul hx) nr α ha
    (fun x=>by
      change (κ (S (Units.map σ.toRingEquiv.toMonoidHom x.toMul))).toAdd=(κ (S x.toMul)).toAdd
      rw [eigen σ.toRingEquiv 1 (Or.inr ⟨rfl,rfl⟩),one_mul])
    (fun x=>eigen μ k (Or.inl ⟨rfl,rfl⟩) x.toMul)
  obtain ⟨β,hβ,nβ,dβ⟩ := obt_5
  let χ:=β.comp F.toAdditive
  refine ⟨χ,?_,?_,?_⟩
  · have obt_6 := hβ 1
    obtain ⟨x,hx⟩ := obt_6
    have obt_7 := integral_displacement w d hv x.toMul
    obtain ⟨t,ht⟩ := obt_7
    refine ⟨t,?_⟩
    change β (Additive.ofMul (F t))≠0
    rw [show F t=Units.map d.toMonoidHom x.toMul/x.toMul from ht]
    change β (Dd x-x)≠0
    rw [map_sub,dβ,hx,mul_one]
    exact sub_ne_zero.mpr hk
  · intro z
    have e:F (Units.map δ.toMonoidHom z)=Units.map d.toMonoidHom (F z):=Units.ext (hd z.val).symm
    change β (Additive.ofMul (F (Units.map δ.toMonoidHom z)))=k*β (Additive.ofMul (F z))
    rw [e]
    exact dβ _
  · have hN:Ne y∈S.ker:=by rw [hS]; exact ⟨y,rfl⟩
    have hN':S (Ne y)=1:=hN
    have hU:β (Additive.ofMul (F u))=0:=by
      rw [show F u=Nc (Ne y) from Units.ext hu]
      change β (Nc.toAdditive (Additive.ofMul (Ne y)))=0
      rw [nβ]
      change (κ (S (Ne y))).toAdd=0
      rw [hN',map_one]
      rfl
    have hfix:Dd (Additive.ofMul (F u₀))=Additive.ofMul (F u₀):=by
      apply Units.ext
      change d ((u₀:O):L)=((u₀:O):L)
      rw [hu₀,h₀]
    have ee:=dβ (Additive.ofMul (F u₀))
    rw [hfix] at ee
    have hbase:β (Additive.ofMul (F u₀))=0:=(mul_eq_zero.mp (show (k-1)*β (Additive.ofMul (F u₀))=0 by linear_combination -ee)).resolve_left (sub_ne_zero.mpr hk)
    change χ (Additive.ofMul u-Additive.ofMul u₀)=0
    rw [map_sub]
    exact (congrArg₂ (·-·) hU hbase).trans (sub_zero 0)

set_option maxHeartbeats 5600000 in
theorem finish (law:(set_option maxHeartbeats 2200000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
  ∀(F:Type)[Field F][NumberField F](w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F
  ∀(Y:Type)[Field Y][Algebra L Y][FiniteDimensional L Y][IsAbelianGalois L Y],
  ∃ f:Lˣ→*Gal(Y/L),Function.Surjective f ∧ f.ker=(Units.map (Algebra.norm L (S:=Y))).range ∧
  ∀(d:L≃+*L)(s:Y≃+*Y),(∀z,Valued.v (d z)=Valued.v z) → (∀z:L,s (algebraMap L Y z)=algebraMap L Y (d z)) →
  ∀(u:Lˣ)(z:Y),s (f u z)=f (Units.map d.toMonoidHom u) (s z))))
    {K T D N:Type} [Field K] [Field T] [NumberField T] [Field D] [NumberField D] [Field N] [NumberField N]
    [Algebra K T] [Algebra T D] [Algebra D N] (w:HeightOneSpectrum (𝓞 T)) (v:HeightOneSpectrum (𝓞 D))
    {p:ℕ} (hp:p.Prime) (hsplit:p%4=1)
    (localData : (by exact (
    let L:=w.adicCompletion T;let C:=v.adicCompletion D;let O:=w.adicCompletionIntegers T
∀j:HeightOneSpectrum (𝓞 N),j.asIdeal.LiesOver v.asIdeal→
let E:=j.adicCompletion N;∃(f:L→+*C)(g:C→+*E),letI:=f.toAlgebra;letI:=g.toAlgebra
Continuous g∧(∀z:D,g (z:C)=(algebraMap D N z:E))∧(∀z:D,Algebra.norm L (z:C)=(Algebra.norm T z:L))∧
FiniteDimensional L C∧IsAbelianGalois L C∧FiniteDimensional C E∧IsAbelianGalois C E∧
let m:=maximalIdeal O;let k₀:=ZMod p
∃(τ:O)(δ:O≃+*O)(d:L≃+*L)(μ:C≃+*C)(σ:Gal(C/L))(k:ℕ)(κ:Gal(E/C)→*Multiplicative k₀),m=Ideal.span {τ}∧δ τ-k*τ∈m^2∧orderOf (k:k₀)=p-1∧
(∀z:O,d z=(δ z:O))∧(∀z,Valued.v (d z)=Valued.v z)∧(∀b:K,d (algebraMap K T b:L)=algebraMap K T b)∧(∀z,μ (f z)=f (d z))∧(∀(b:Gal(C/L))z,μ (b z)=b (μ z))∧
(∀t:Gal(C/L),t∈Subgroup.zpowers σ)∧Function.Surjective κ∧
∀(a:C≃+*C)(l:k₀),(a=μ∧l=k∨a=σ.toRingEquiv∧l=1)→(∀z,Valued.v (a z)=Valued.v z)∧∃s:E≃+*E,(∀z,s (g z)=g (a z))∧∀b c:Gal(E/C),(∀z,s (b z)=c (s z))→(κ c).toAdd=l*(κ b).toAdd))) : (by exact (
    let L:=w.adicCompletion T;let C:=v.adicCompletion D;let O:=w.adicCompletionIntegers T
  ∀(x:(𝓞 D)ˣ)(b:K)(u u₀:Oˣ),((u:O):L)=(Algebra.norm T x.val.val:L) → ((u₀:O):L)=((algebraMap K T b:T):L) →
  let V:=v.adicCompletion D
  (∃t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃f:V→+*t.adicCompletion N,Continuous f ∧
    (∀c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧ letI:Algebra V (t.adicCompletion N):=f.toAlgebra
    ∃y:t.adicCompletion N,Algebra.norm V y=(x.val.val:V)) →
  ∃(τ:O)(δ:O≃+*O)(k:ℕ)(χ:Additive Oˣ→+ZMod p),maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
   (∃v:Oˣ,χ v≠0) ∧ (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) := by

  let L:=w.adicCompletion T
  let C:=v.adicCompletion D
  let O:=w.adicCompletionIntegers T
  dsimp only
  intro x b u u₀ hu hu₀

  rintro ⟨j,hj,g',cg',coe',y,hy⟩

  have obt_8 := localData j hj
  obtain ⟨f,g,cg,coe,norm,fd₁,ab₁,fd₂,ab₂,τ,δ,d,μ,σ,k,κ,span,tangent,ord,hd,hv,ground,restrict,comm,gen,onto,actions⟩ := obt_8

  let E:=j.adicCompletion N

  have eq:g'=g:=by
    apply DFunLike.coe_injective
    apply (v.denseRange_algebraMap D).equalizer cg' cg
    exact funext fun c=>(coe' c).trans (coe c).symm

  subst g'

  letI:Algebra L C:=f.toAlgebra

  letI:Algebra C E:=g.toAlgebra

  letI:FiniteDimensional L C:=fd₁

  letI:IsAbelianGalois L C:=ab₁

  letI:FiniteDimensional C E:=fd₂

  letI:IsAbelianGalois C E:=ab₂

  letI:Fact p.Prime:=⟨hp⟩

  have obt_9 := law T w C
  obtain ⟨R,_,hR,fr⟩ := obt_9

  have obt_10 := law D v E
  obtain ⟨S,hS,ker,fs⟩ := obt_10

  have hne:(k:ZMod p)≠1:=by
    intro e
    rw [e,orderOf_one] at ord
    have :=hp.two_le
    omega

  have yn:y≠0:=by
    rintro rfl
    rw [Algebra.norm_zero] at hy
    have h:(x.val.val:D)≠0:=fun ha=>x.ne_zero (Subtype.ext ha)
    exact h ((algebraMap D C).injective (hy.symm.trans (map_zero _).symm))

  let u₀':=Units.map (algebraMap O L).toMonoidHom u₀

  have hfix:d (u₀':L)=u₀':=by
    change d ((u₀:O):L)=((u₀:O):L)
    rw [hu₀,ground]

  have obt_11 := obtain_character w v j f g R S hR hS ker δ d μ σ k κ hne hd hv restrict comm (fr d μ hv restrict)
    gen onto (fun a l ha x=>by
      have obg_4 := actions a l ha
      obtain ⟨val,s,restr,cov⟩ := obg_4
      exact cov _ _ (fs a s val restr x)) (Units.mk0 y yn) u₀' u u₀ hfix
    (show ((u:O):L)=Algebra.norm L (Algebra.norm C y) by rw [hy,norm]; exact hu) rfl
  obtain ⟨χ,hnz,eig,kill⟩ := obt_11

  exact ⟨τ,δ,k,χ,span,tangent,ord,hnz,eig,kill⟩

set_option maxHeartbeats 5200000 in
theorem step (law:(set_option maxHeartbeats 2200000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
  ∀(F:Type)[Field F][NumberField F](w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F
  ∀(Y:Type)[Field Y][Algebra L Y][FiniteDimensional L Y][IsAbelianGalois L Y],
  ∃ f:Lˣ→*Gal(Y/L),Function.Surjective f ∧ f.ker=(Units.map (Algebra.norm L (S:=Y))).range ∧
  ∀(d:L≃+*L)(s:Y≃+*Y),(∀z,Valued.v (d z)=Valued.v z) → (∀z:L,s (algebraMap L Y z)=algebraMap L Y (d z)) →
  ∀(u:Lˣ)(z:Y),s (f u z)=f (Units.map d.toMonoidHom u) (s z)))) {K Ω:Type}[Field K][NumberField K][Field Ω][Algebra K Ω] (A:ℕ→IntermediateField K Ω)
    (decD:∀r:ℕ,DecidableEq (A r))(decN:∀(r:ℕ)(N:IntermediateField (A r) Ω),DecidableEq N)
    {n p J:ℕ}(hp:p.Prime)(hsplit:p%4=1)(hlarge:J<p)
    (hJ:∀p>J,p.Prime→∀(r:ℕ)(D:IntermediateField K Ω)[NumberField D](N:IntermediateField D Ω)[NumberField N][IsGalois D N][dD:DecidableEq D][dN:DecidableEq N],
      Module.finrank D N∣p^r→let W:WeierstrassCurve D:=⟨0,0,0,-(n:D)^2,0⟩
      ∀(x y:N)(h:(W.baseChange N).toAffine.Nonsingular x y)(P:(W.baseChange D).toAffine.Point),
      adjoin D {x,y}=⊤→p^r•(Point.some x y h)=Point.baseChange (W':=W.toAffine) D N P→
      ∀(v:HeightOneSpectrum (𝓞 D))(j:HeightOneSpectrum (𝓞 N)),(p:𝓞 D)∉v.asIdeal→j.asIdeal.LiesOver v.asIdeal→j.asIdeal.ramificationIdx (𝓞 D)=1) [hT:NumberField (A 1)] (w:HeightOneSpectrum (𝓞 (A 1))) (geometry : (by exact (let T:=A 1
∃(r:ℕ)(h:T≤A (r+1)),let D:=A (r+1);letI:Algebra T D:=(inclusion h).toAlgebra
∃hD:NumberField D,letI:=hD
∃(v:HeightOneSpectrum (𝓞 D))(N:IntermediateField D Ω)(hN:NumberField N),letI:=hN
IsAbelianGalois D N∧(∀i≠v,(p:𝓞 D)∈i.asIdeal→∀j:HeightOneSpectrum (𝓞 N),j.asIdeal.LiesOver i.asIdeal→j.asIdeal.ramificationIdx (𝓞 D)=1)∧
letI:=decD (r+1);letI:=decN (r+1) N
let W:WeierstrassCurve D:=⟨0,0,0,-(n:D)^2,0⟩
(∃(x y:N)(h:(W.baseChange N).toAffine.Nonsingular x y)(P:(W.baseChange D).toAffine.Point),adjoin D {x,y}=⊤∧p^(r+1)•(.some x y h)=Point.baseChange (W':=W.toAffine) D N P)∧Module.finrank D N∣p^(r+1)∧
let C:=v.adicCompletion D;let L:=w.adicCompletion T;let O:=w.adicCompletionIntegers T
∀j:HeightOneSpectrum (𝓞 N),j.asIdeal.LiesOver v.asIdeal→
let E:=j.adicCompletion N;∃(f:L→+*C)(g:C→+*E),letI:=f.toAlgebra;letI:=g.toAlgebra
Continuous g∧(∀z:D,g (z:C)=(algebraMap D N z:E))∧(∀z:D,Algebra.norm L (z:C)=(Algebra.norm T z:L))∧
FiniteDimensional L C∧IsAbelianGalois L C∧FiniteDimensional C E∧IsAbelianGalois C E∧
let m:=maximalIdeal O;let k₀:=ZMod p
∃(τ:O)(δ:O≃+*O)(d:L≃+*L)(μ:C≃+*C)(σ:Gal(C/L))(k:ℕ)(κ:Gal(E/C)→*Multiplicative k₀),m=Ideal.span {τ}∧δ τ-k*τ∈m^2∧orderOf (k:k₀)=p-1∧
(∀z:O,d z=(δ z:O))∧(∀z,Valued.v (d z)=Valued.v z)∧(∀b:K,d (algebraMap K T b:L)=algebraMap K T b)∧(∀z,μ (f z)=f (d z))∧(∀(b:Gal(C/L))z,μ (b z)=b (μ z))∧
(∀t:Gal(C/L),t∈Subgroup.zpowers σ)∧Function.Surjective κ∧
∀(a:C≃+*C)(l:k₀),(a=μ∧l=k∨a=σ.toRingEquiv∧l=1)→(∀z,Valued.v (a z)=Valued.v z)∧∃s:E≃+*E,(∀z,s (g z)=g (a z))∧∀b c:Gal(E/C),(∀z,s (b z)=c (s z))→(κ c).toAdd=l*(κ b).toAdd))) : (by exact (let T:=A 1;let O:=w.adicCompletionIntegers T;let L:=w.adicCompletion T
  ∃(r:ℕ)(h:T≤A (r+1)),let D:=A (r+1);letI:Algebra T D:=(inclusion h).toAlgebra
  ∃ hD:NumberField D,letI:=hD
  ∃(v:HeightOneSpectrum (𝓞 D))(N:IntermediateField D Ω)(hN:NumberField N),letI:=hN
  IsAbelianGalois D N ∧
  (∀i:HeightOneSpectrum (𝓞 D),i≠v → ∀j:HeightOneSpectrum (𝓞 N),j.asIdeal.LiesOver i.asIdeal → j.asIdeal.ramificationIdx (𝓞 D)=1) ∧
  ∀(x:(𝓞 D)ˣ)(b:K)(u u₀:Oˣ),((u:O):L)=(Algebra.norm T x.val.val:L) → ((u₀:O):L)=((algebraMap K T b:T):L) →
  let V:=v.adicCompletion D
  (∃t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃f:V→+*t.adicCompletion N,Continuous f ∧
    (∀c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧ letI:Algebra V (t.adicCompletion N):=f.toAlgebra
    ∃y:t.adicCompletion N,Algebra.norm V y=(x.val.val:V)) →
  ∃(τ:O)(δ:O≃+*O)(k:ℕ)(χ:Additive Oˣ→+ZMod p),maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
   (∃v:Oˣ,χ v≠0) ∧ (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) := by
  let T:=A 1
  let O:=w.adicCompletionIntegers T
  let L:=w.adicCompletion T
  rcases geometry with ⟨r,h,hD,v,N,hN,ab,unram,⟨x,y,xy,P,hgen,hmul⟩,deg,localData⟩
  let D:=A (r+1)
  letI:Algebra T D:=(inclusion h).toAlgebra
  letI:NumberField D:=hD
  letI:NumberField N:=hN
  letI:IsAbelianGalois D N:=ab
  letI:DecidableEq D:=decD (r+1)
  letI:DecidableEq N:=decN (r+1) N

  refine ⟨r,h,hD,v,N,hN,ab,?_,?_⟩
  · intro i hi j hj
    by_cases mem:(p:𝓞 D)∈i.asIdeal
    · exact unram i hi mem j hj
    · exact hJ p hlarge hp (r+1) D N deg x y xy P hgen hmul i j mem hj
  · exact finish (K:=K) (N:=N) law w v hp hsplit localData

set_option maxHeartbeats 627200000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1 : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.H4 → (set_option maxHeartbeats 1500000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing _root_.WeierstrassCurve.Affine in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.IsDedekindDomain _root_.NumberField in open scoped _root_.Classical _root_.NumberField in (
  ∀(Ω:Type)[Field Ω][CharZero Ω][IsAlgClosed Ω][Algebra.IsAlgebraic ℚ Ω](K:Type)[Field K][NumberField K][Algebra K Ω](n:ℕ),0<n→
∃B:ℕ,∀p>B,p.Prime→∀(r:ℕ)(D:IntermediateField K Ω)[NumberField D](N:IntermediateField D Ω)[NumberField N][IsGalois D N][dD:DecidableEq D][dN:DecidableEq N],
Module.finrank D N∣p^r→let W:WeierstrassCurve D:=⟨0,0,0,-(n:D)^2,0⟩
∀(x y:N)(h:(W.baseChange N).toAffine.Nonsingular x y)(P:(W.baseChange D).toAffine.Point),
adjoin D {x,y}=⊤→p^r•(Point.some x y h)=Point.baseChange (W':=W.toAffine) D N P→
∀(v:HeightOneSpectrum (𝓞 D))(j:HeightOneSpectrum (𝓞 N)),(p:𝓞 D)∉v.asIdeal→j.asIdeal.LiesOver v.asIdeal→j.asIdeal.ramificationIdx (𝓞 D)=1)) → (set_option maxHeartbeats 2200000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
  (∀(F:Type)[Field F][NumberField F](w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F
  ∀(Y:Type)[Field Y][Algebra L Y][FiniteDimensional L Y][IsAbelianGalois L Y],
  ∃ f:Lˣ→*Gal(Y/L),Function.Surjective f ∧ f.ker=(Units.map (Algebra.norm L (S:=Y))).range ∧
  ∀(d:L≃+*L)(s:Y≃+*Y),(∀z,Valued.v (d z)=Valued.v z) → (∀z:L,s (algebraMap L Y z)=algebraMap L Y (d z)) →
  ∀(u:Lˣ)(z:Y),s (f u z)=f (Units.map d.toMonoidHom u) (s z)) →
  ∀ n:ℕ,0<n → ∀ M:PeriodPair,M.ω₁=((∫ x in Ioi (n:ℝ),(Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹):ℝ) → M.ω₂=I*M.ω₁ →
  (∃ P:(⟨0,0,0,-(n:ℚ)^2,0⟩:WeierstrassCurve ℚ).toAffine.Point,¬IsOfFinAddOrder P) →
  ∃ B:ℕ,∀ p>B,p.Prime → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let K:=ℚ⟮I⟯;let Ω:=algebraicClosure K ℂ
  let A(r:ℕ):=(let t:=M.ω₁/(q:ℂ)^r;(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap Ω.val)
  let T:=A 1;∀hT:NumberField T,letI:=hT
  ∀(w:HeightOneSpectrum (𝓞 T))(z:𝓞 T),z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T;let L:=w.adicCompletion T
  ∃(r:ℕ)(h:T≤A (r+1)),let D:=A (r+1);letI:Algebra T D:=(inclusion h).toAlgebra
  ∃ hD:NumberField D,letI:=hD
  ∃(v:HeightOneSpectrum (𝓞 D))(N:IntermediateField D Ω)(hN:NumberField N),letI:=hN
  IsAbelianGalois D N ∧
  (∀i:HeightOneSpectrum (𝓞 D),i≠v → ∀j:HeightOneSpectrum (𝓞 N),j.asIdeal.LiesOver i.asIdeal → j.asIdeal.ramificationIdx (𝓞 D)=1) ∧
  ∀(x:(𝓞 D)ˣ)(b:K)(u u₀:Oˣ),((u:O):L)=(Algebra.norm T x.val.val:L) → ((u₀:O):L)=((algebraMap K T b:T):L) →
  let V:=v.adicCompletion D
  (∃t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃f:V→+*t.adicCompletion N,Continuous f ∧
    (∀c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧ letI:Algebra V (t.adicCompletion N):=f.toAlgebra
    ∃y:t.adicCompletion N,Algebra.norm V y=(x.val.val:V)) →
  ∃(τ:O)(δ:O≃+*O)(k:ℕ)(χ:Additive Oˣ→+ZMod p),maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
   (∃v:Oˣ,χ v≠0) ∧ (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) := by
  intro geom away law n hn M h₁ h₂ nontorsion
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  have hI:IsIntegral ℚ I:=⟨Polynomial.X^2-Polynomial.C (-1),Polynomial.monic_X_pow_sub_C _ (by decide),by simp⟩
  letI:FiniteDimensional ℚ K:=IntermediateField.adjoin.finiteDimensional hI
  letI:NumberField K:=⟨⟩
  letI:IsAlgClosure K Ω:=algebraicClosure.isAlgClosure K ℂ
  letI:IsAlgClosed Ω:=IsAlgClosure.isAlgClosed K
  letI:Algebra.IsAlgebraic ℚ Ω:=Algebra.IsAlgebraic.trans ℚ K Ω
  have obt_12 := geom n hn M h₁ h₂ nontorsion
  obtain ⟨B,hB⟩ := obt_12
  have obt_13 := away Ω K n hn
  obtain ⟨J,hJ⟩ := obt_13
  refine ⟨max B J,?_⟩
  intro p hlarge hp hsplit hgood q hq
  intro K' Ω' A T hT
  letI:NumberField T:=hT
  intro w z hz hez
  exact step (K:=K) (Ω:=Ω) (n:=n) law A (fun r=>inferInstance) (fun r N=>inferInstance) hp hsplit ((le_max_right _ _).trans_lt hlarge) hJ w
    (@hB p ((le_max_left _ _).trans_lt hlarge) hp hsplit hgood q hq hT w z hz hez)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G3

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G3

set_option maxHeartbeats 16000000 in
theorem glue : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.H4 → (set_option maxHeartbeats 1500000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing _root_.WeierstrassCurve.Affine in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.IsDedekindDomain _root_.NumberField in open scoped _root_.Classical _root_.NumberField in (
  ∀(Ω:Type)[Field Ω][CharZero Ω][IsAlgClosed Ω][Algebra.IsAlgebraic ℚ Ω](K:Type)[Field K][NumberField K][Algebra K Ω](n:ℕ),0<n→
∃B:ℕ,∀p>B,p.Prime→∀(r:ℕ)(D:IntermediateField K Ω)[NumberField D](N:IntermediateField D Ω)[NumberField N][IsGalois D N][dD:DecidableEq D][dN:DecidableEq N],
Module.finrank D N∣p^r→let W:WeierstrassCurve D:=⟨0,0,0,-(n:D)^2,0⟩
∀(x y:N)(h:(W.baseChange N).toAffine.Nonsingular x y)(P:(W.baseChange D).toAffine.Point),
adjoin D {x,y}=⊤→p^r•(Point.some x y h)=Point.baseChange (W':=W.toAffine) D N P→
∀(v:HeightOneSpectrum (𝓞 D))(j:HeightOneSpectrum (𝓞 N)),(p:𝓞 D)∉v.asIdeal→j.asIdeal.LiesOver v.asIdeal→j.asIdeal.ramificationIdx (𝓞 D)=1)) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S3.choose := by
  first
    | exact fun sx1 sx2 => ((fun h1 h2 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1 h1 h2) sx1 sx2)
    | exact fun sx1 sx2 => (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S3.choose_spec.mpr ((fun h1 h2 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1 h1 h2) sx1 sx2))

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.G3

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.B1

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
      have obg_5 := Submodule.mem_span_pair.mp x.property
      obtain ⟨c,d,h⟩ := obg_5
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
    ∀u u₀:Oˣ,maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} → χ (u/u₀)≠0)) → H1 := by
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
theorem consumer : H1 → (open _root_.Set _root_.MeasureTheory in open scoped _root_.ComplexConjugate _root_.Classical in (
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.B1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.B2

set_option maxHeartbeats 16000000 in
theorem provider : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField in (
  ∀(K:Type)[Field K][ValuativeRel K][TopologicalSpace K][IsNonarchimedeanLocalField K]
   (L:Type)[Field L][Algebra K L][FiniteDimensional K L](Y:Type)[Field Y][Algebra L Y]
   [FiniteDimensional L Y][IsGalois L Y][IsCyclic Gal(Y/L)],
   Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S:=Y))).range)=Module.finrank L Y)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
  (∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let G := Gal(Ω/k)
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∃ (d : G →* Multiplicative Z) (v : B T →+ Z), Continuous d ∧ Function.Surjective d ∧
    (∀ m : ℤ, (m : Z) ∈ v.range) ∧
    (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) ∧
    ∀ (H : S) [(U H).FiniteIndex] (z : Z),
      (∃ a : B T, (∃ b : B H, ∑ᶠ q : U T ⧸ (U H).subgroupOf (U T), A.ρ q.out.val b.val = a.val) ∧ v a = z) ↔
      ∃ a, ((U H).map d).index • v a = z
  ) ∧
  ((∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (Y : Type) [Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsGalois L Y] [IsCyclic Gal(Y/L)],
    Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S := Y))).range) = Module.finrank L Y) →
  ∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let S := ClosedSubgroup Gal(Ω/k)
  let U := fun H : S => H.toSubgroup
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [((U J).subgroupOf (U H)).Normal]
    [Fintype (U H ⧸ (U J).subgroupOf (U H))] [IsCyclic (U H ⧸ (U J).subgroupOf (U H))],
    let P := (Rep.res (U H).subtype A).quotientToInvariants ((U J).subgroupOf (U H))
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ (U J).subgroupOf (U H)) ∧
      Subsingleton (tateCohomology P (-1))
  ))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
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
  ))) → H2 := by
  intro h1 h2 h3
  refine ⟨h3.1,?_⟩
  intro L Y _ _ _ _ N
  refine ⟨fun K _ _ _ _ _ _ _ _ => h1 K L Y,fun p => ⟨h2.2 h1 p,h2.1 p,?_⟩⟩
  intro hyp _ _ _ _ _
  exact h3.2 p (fun H J _ hJH _ _ _ => hyp H J hJH) L Y

set_option maxHeartbeats 16000000 in
theorem consumer : H2 → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField in (
  ∀(K:Type)[Field K][ValuativeRel K][TopologicalSpace K][IsNonarchimedeanLocalField K]
   (L:Type)[Field L][Algebra K L][FiniteDimensional K L](Y:Type)[Field Y][Algebra L Y]
   [FiniteDimensional L Y][IsGalois L Y][IsCyclic Gal(Y/L)],
   Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S:=Y))).range)=Module.finrank L Y)) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
  (∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let G := Gal(Ω/k)
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∃ (d : G →* Multiplicative Z) (v : B T →+ Z), Continuous d ∧ Function.Surjective d ∧
    (∀ m : ℤ, (m : Z) ∈ v.range) ∧
    (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) ∧
    ∀ (H : S) [(U H).FiniteIndex] (z : Z),
      (∃ a : B T, (∃ b : B H, ∑ᶠ q : U T ⧸ (U H).subgroupOf (U T), A.ρ q.out.val b.val = a.val) ∧ v a = z) ↔
      ∃ a, ((U H).map d).index • v a = z
  ) ∧
  ((∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (Y : Type) [Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsGalois L Y] [IsCyclic Gal(Y/L)],
    Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S := Y))).range) = Module.finrank L Y) →
  ∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let S := ClosedSubgroup Gal(Ω/k)
  let U := fun H : S => H.toSubgroup
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [((U J).subgroupOf (U H)).Normal]
    [Fintype (U H ⧸ (U J).subgroupOf (U H))] [IsCyclic (U H ⧸ (U J).subgroupOf (U H))],
    let P := (Rep.res (U H).subtype A).quotientToInvariants ((U J).subgroupOf (U H))
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ (U J).subgroupOf (U H)) ∧
      Subsingleton (tateCohomology P (-1))
  ))) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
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
  ))) := by
  intro h
  obtain ⟨b,c⟩ := h
  refine ⟨?_,⟨fun p => ((c ℚ ℚ).2 p).2.1,fun _ p => ((c ℚ ℚ).2 p).1⟩,b,?_⟩
  · intro K _ _ _ _ L _ _ _ Y _ _ _ _ _
    exact (c L Y).1 K
  · intro p k Ω A G S U B M hyp L Y _ _ _ _ _ _ _ _ _
    exact ((c L Y).2 p).2.2 (fun H J _ hJH _ _ _ => hyp H J hJH)
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.B2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.B0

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
      have obg_6 := Submodule.mem_span_pair.mp x.property
      obtain ⟨c,d,h⟩ := obg_6
      refine ⟨⟨c,d⟩,Subtype.ext ?_⟩
      change f*((⟨c,d⟩:GaussianInt):ℂ)=x.val
      rw [←h,GaussianInt.toComplex_def,zsmul_eq_mul,zsmul_eq_mul]; ring⟩
  exact (e.tsum_eq (fun w => g (w:ℂ))).symm

lemma card_eq (p : ℕ) [NeZero p] (P : ZMod p × ZMod p → Prop) [DecidablePred P] :
    Nat.card {x // P x} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

end


lemma fd (D M : Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] :
    FiniteDimensional D M := Module.Finite.of_restrictScalars_finite ℚ D M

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
      (1-(t:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → (a^2-a)*L 1=U)) → (set_option maxHeartbeats 1200000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p →
  let K:=ℚ⟮I⟯;
  let Ω:=algebraicClosure K ℂ;
  let A (r : ℕ) := (let t:=M.ω₁/(q:ℂ)^r;
                    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val);
  let T:=A 1;
  ∀ hT:NumberField T, letI:=hT;
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T), z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T; let L:=w.adicCompletion T; let e (x:T):L:=x;
  ∃ (r:ℕ) (h:T≤A (r+1)), let D:=A (r+1);
    letI : Algebra T D:=(IntermediateField.inclusion h).toAlgebra;
    ∃ hd:NumberField D, letI:=hd;
    ∃ (v:HeightOneSpectrum (𝓞 D)) (N:Type) (hn:Field N), letI:=hn;
    ∃ hN:NumberField N, letI:=hN;
    ∃ g:Algebra D N, letI:=g;
    FiniteDimensional D N ∧ IsAbelianGalois D N ∧ (∀ i:InfinitePlace D,i.IsComplex) ∧
    (∀ s:HeightOneSpectrum (𝓞 D),s≠v → ∀ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver s.asIdeal →
      t.asIdeal.ramificationIdx (𝓞 D)=1) ∧
    ∀ (x:(𝓞 D)ˣ) (b:K),
    ∀ u u₀:Oˣ, ((u:O):L)=e (Algebra.norm T x.val.val) →
      ((u₀:O):L)=e (algebraMap K T b) →
    let V:=v.adicCompletion D;
    (∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
      Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
      letI:Algebra V (t.adicCompletion N):=f.toAlgebra;
      ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=(x.val.val:V)) →
    ∃ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
      Nonempty (ResidueField O≃+*ZMod p) ∧ (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) ∧
      maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
      (∃ v:Oˣ,χ v≠0) ∧ (∀ v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) → (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (O:Type) [CommRing O] [IsDomain O] [IsLocalRing O] (p:ℕ),p.Prime → p≠2 →
  ∀ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
    Nonempty (ResidueField O≃+*ZMod p) → (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) →
    maximalIdeal O=Ideal.span {τ} → δ τ-k*τ∈maximalIdeal O^2 → orderOf (k:ZMod p)=p-1 →
    (∃v:Oˣ,χ v≠0) → (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) →
    ∀u u₀:Oˣ,maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} → χ (u/u₀)≠0)) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.H1 := by
  intro h1 h2 h3
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.H1
  intro H Y
  refine ⟨fun n => ⟨?_,?_⟩,fun O _ _ _ p u u₀ hp hp2 hm ⟨τ,δ,k,χ,c1,c2,c3,c4,c5,c6,c7,h0⟩ =>
    h3 O p hp hp2 τ δ k χ c1 c2 c3 c4 c5 c6 c7 u u₀ hm h0⟩
  · intro k a ζ L hL hP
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
  · intro hn ω M e1 e2 P hP
    have obg_7 := h2 n hn M e1 e2 P hP
    obtain ⟨B,hB⟩ := obg_7
    refine ⟨B,fun p hp hBp h4 hnd q hq => ?_⟩
    intro K Ω A T hT w z hz hzq O L
    have obg_8 := hB p hp hBp h4 hnd q hq hT w z hz hzq
    obtain ⟨r,h,hd,v,N,i1,i2,i3,-,rest⟩ := obg_8
    exact ⟨r,h,hd,v,N,i1,i2,i3,rest⟩

set_option maxHeartbeats 16000000 in
theorem consumer : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.H1 → (open _root_.Set _root_.MeasureTheory in open scoped _root_.ComplexConjugate _root_.Classical in (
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
      (1-(t:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → (a^2-a)*L 1=U)) ∧ (set_option maxHeartbeats 1200000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p →
  let K:=ℚ⟮I⟯;
  let Ω:=algebraicClosure K ℂ;
  let A (r : ℕ) := (let t:=M.ω₁/(q:ℂ)^r;
                    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val);
  let T:=A 1;
  ∀ hT:NumberField T, letI:=hT;
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T), z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T; let L:=w.adicCompletion T; let e (x:T):L:=x;
  ∃ (r:ℕ) (h:T≤A (r+1)), let D:=A (r+1);
    letI : Algebra T D:=(IntermediateField.inclusion h).toAlgebra;
    ∃ hd:NumberField D, letI:=hd;
    ∃ (v:HeightOneSpectrum (𝓞 D)) (N:Type) (hn:Field N), letI:=hn;
    ∃ hN:NumberField N, letI:=hN;
    ∃ g:Algebra D N, letI:=g;
    FiniteDimensional D N ∧ IsAbelianGalois D N ∧ (∀ i:InfinitePlace D,i.IsComplex) ∧
    (∀ s:HeightOneSpectrum (𝓞 D),s≠v → ∀ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver s.asIdeal →
      t.asIdeal.ramificationIdx (𝓞 D)=1) ∧
    ∀ (x:(𝓞 D)ˣ) (b:K),
    ∀ u u₀:Oˣ, ((u:O):L)=e (Algebra.norm T x.val.val) →
      ((u₀:O):L)=e (algebraMap K T b) →
    let V:=v.adicCompletion D;
    (∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
      Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
      letI:Algebra V (t.adicCompletion N):=f.toAlgebra;
      ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=(x.val.val:V)) →
    ∃ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
      Nonempty (ResidueField O≃+*ZMod p) ∧ (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) ∧
      maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
      (∃ v:Oˣ,χ v≠0) ∧ (∀ v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) ∧ (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (O:Type) [CommRing O] [IsDomain O] [IsLocalRing O] (p:ℕ),p.Prime → p≠2 →
  ∀ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
    Nonempty (ResidueField O≃+*ZMod p) → (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) →
    maximalIdeal O=Ideal.span {τ} → δ τ-k*τ∈maximalIdeal O^2 → orderOf (k:ZMod p)=p-1 →
    (∃v:Oˣ,χ v≠0) → (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) →
    ∀u u₀:Oˣ,maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} → χ (u/u₀)≠0)) := by
  intro h
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.H1 at h
  obtain ⟨h12,h3⟩ := h
  refine ⟨?_,?_,fun O _ _ _ p hp hp2 τ δ k χ c1 c2 c3 c4 c5 c6 c7 u u₀ hm h0 =>
    h3 O p u u₀ hp hp2 hm ⟨τ,δ,k,χ,c1,c2,c3,c4,c5,c6,c7,h0⟩⟩
  · skip
    intro n hn f a Λ ζ U L hL hP
    have hk : (4*n) ≠ 0 := by omega
    have : NeZero (4*n) := ⟨hk⟩
    have hf : ((4*n:ℕ):ℂ) ≠ 0 := by exact_mod_cast hk
    have h := (h12 n).1 L (Complex.analyticOnNhd_univ_iff_differentiable.mp hL) (fun s hs => by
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
  · intro n hn ω M e1 e2 P hP
    have obg_9 := (h12 n).2 hn M e1 e2 P hP
    obtain ⟨B,hB⟩ := obg_9
    refine ⟨B,fun p hp hBp h4 hnd q hq => ?_⟩
    intro K Ω A T hT w z hz hzq O L e
    have obg_10 := hB p hp hBp h4 hnd q hq w z hz hzq
    obtain ⟨r,h,hd,v,N,i1,i2,i3,rest⟩ := obg_10
    refine ⟨r,h,hd,v,N,i1,i2,i3,?_,rest⟩
    exact fd _ N
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.B0

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.H1 :=
  fun h1 h2 h3 h4 =>
    B0.provider (B1.consumer h1).1 (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.St.S1.choose_spec.mp (G1.glue (G2.glue (B2.consumer h2).1 h3.1 (B2.consumer h2).2.1 (B2.consumer h2).2.2) (G3.glue h4 (B1.consumer h1).2.1) (B1.consumer h1).2.2.1 h3.2)) (B1.consumer h1).2.2.2

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1
