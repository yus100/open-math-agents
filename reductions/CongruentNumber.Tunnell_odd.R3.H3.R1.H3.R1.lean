import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1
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

Several statements of the argument are carried by one hypothesis where they are needed together; each such
hypothesis is equivalent to the conjunction of the statements it replaces, and the lemmas `provider` and
`consumer` in the `B` namespaces below prove the equivalence in both directions.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1
section
open NumberField IsDedekindDomain Set MeasureTheory Complex IntermediateField IsLocalRing Function Module MulAut Additive Representation
open scoped Classical NumberField
def H1 : Prop :=
  (∀(F:Type)[Field F][NumberField F](w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F;∃(p:HeightOneSpectrum (𝓞 ℚ))(i:p.adicCompletion ℚ→+*L),Continuous i∧(letI:=i.toAlgebra;FiniteDimensional (p.adicCompletion ℚ) L)∧∀ d:L≃+*L,(∀ z,Valued.v (d z)=Valued.v z)→∀ z,d (i z)=i z)∧(∀ n:ℕ,0<n→∀ M:PeriodPair,let ω:ℝ:=∫ x in Ioi (n:ℝ),(√(x^3-n^2*x))⁻¹;M.ω₁=ω→M.ω₂=I*ω→∀ p:ℕ,p.Prime→p%4=1→¬p∣2*n→∀ q:GaussianInt,q.norm.natAbs=p→let K:=ℚ⟮I⟯;let Ω:=algebraicClosure K ℂ;let t:=M.ω₁/(q:ℂ)^1;let T:=(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap Ω.val;∀[NumberField T](w:HeightOneSpectrum (𝓞 T)),∀ z∈w.asIdeal,(((z:T):Ω):ℂ)=q→let O:=w.adicCompletionIntegers T;HenselianLocalRing O∧Nonempty (ResidueField O≃+*ZMod p)∧∃(τ:O)(u:Oˣ),maximalIdeal O=.span {τ}∧u*τ^(p-1)=p∧residue O u≠-1)∧∀(L Y:Type)[Field L][Field Y][Algebra L Y][FiniteDimensional L Y],let N:=(Units.map (Algebra.norm L (S:=Y))).range;(∀(K:Type)[Field K][ValuativeRel K][TopologicalSpace K][IsNonarchimedeanLocalField K][Algebra K L][FiniteDimensional K L][IsGalois L Y][IsCyclic Gal(Y/L)],N.index=finrank L Y)∧∀ p:HeightOneSpectrum (𝓞 ℚ),let k:=p.adicCompletion ℚ;let Ω:=SeparableClosure k;let A:=Rep.ofAlgebraAutOnUnits k Ω;letI:Module ℤ A.V:=A.hV2;let S:=ClosedSubgroup Gal(Ω/k);let B:=fun H:S=>(invariants (A.ρ.comp H.1.subtype)).toAddSubgroup;(∀(H J:S)[H.1.FiniteIndex],let Q:=H.1⧸J.1.subgroupOf H.1;J≤H→∀[(J.1.subgroupOf H.1).Normal][Fintype Q][IsMulCommutative Q],∃ f:B H→+Additive Q,Surjective f∧(∀ a,f a=0↔∃ b:B J,∑ᶠ q:Q,A.ρ q.out b=a)∧∀ s,H.1.map (conj s)=H.1→J.1.map (conj s)=J.1→∀(x y:B H)(a b:H.1),y.1=A.ρ s x→b.1=s*a*s⁻¹→f x=ofMul (a:Q)→f y=ofMul (b:Q))→∀[Algebra k L][FiniteDimensional k L][IsAbelianGalois L Y][Algebra k Y][IsScalarTower k L Y],∃ f:Lˣ→*Gal(Y/L),Surjective f∧f.ker=N∧∀(d:Gal(L/k))(s:Gal(Y/k)),(∀ z,s (algebraMap L Y z)=algebraMap L Y (d z))→∀ u z,s (f u z)=f (Units.map d.toMonoidHom u) (s z)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical
open Set MeasureTheory Complex IntermediateField IsLocalRing
def H2 : Prop :=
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
(∀ (O:Type) [CommRing O] [IsDomain O] [IsLocalRing O] (p:ℕ),p.Prime → p≠2 →
∀ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
Nonempty (ResidueField O≃+*ZMod p) → (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) →
maximalIdeal O=Ideal.span {τ} → δ τ-k*τ∈maximalIdeal O^2 → orderOf (k:ZMod p)=p-1 →
(∃v:Oˣ,χ v≠0) → (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) →
∀u u₀:Oˣ,maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} → χ (u/u₀)≠0)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical
open Set MeasureTheory Complex IntermediateField IsLocalRing
def H3 : Prop :=
  ((∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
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
)) ∧
(∀ (O:Type) [CommRing O] [IsDomain O] [HenselianLocalRing O] (p:ℕ),p.Prime →
Nonempty (ResidueField O≃+*ZMod p) →
∀ (s:O) (u:Oˣ),maximalIdeal O=Ideal.span {s} → (u:O)*s^(p-1)=(p:O) → residue O (u:O)≠ -1 →
∀t:O,maximalIdeal O=Ideal.span {t} → ∀c:O,∃y:O,(1+t*y)^p=1+t^p*c)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1
section
open Set hiding inclusion
open MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
open Complex
open Complex
set_option maxHeartbeats 2200000 in
def H4 : Prop :=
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
   (∃v:Oˣ,χ v≠0) ∧ (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G1
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
set_option maxHeartbeats 1200000 in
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

set_option maxHeartbeats 41600000 in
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G1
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

set_option maxHeartbeats 36800000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 : (set_option maxHeartbeats 2200000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
  ∀(F:Type)[Field F][NumberField F](w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F
  ∀(Y:Type)[Field Y][Algebra L Y][FiniteDimensional L Y][IsAbelianGalois L Y],
  ∃ f:Lˣ→*Gal(Y/L),Function.Surjective f ∧ f.ker=(Units.map (Algebra.norm L (S:=Y))).range ∧
  ∀(d:L≃+*L)(s:Y≃+*Y),(∀z,Valued.v (d z)=Valued.v z) → (∀z:L,s (algebraMap L Y z)=algebraMap L Y (d z)) →
  ∀(u:Lˣ)(z:Y),s (f u z)=f (Units.map d.toMonoidHom u) (s z))) → (set_option maxHeartbeats 2200000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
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
   (∃v:Oˣ,χ v≠0) ∧ (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.choose := by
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G1
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField

section
end


section
end

set_option maxHeartbeats 12800000 in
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G1

set_option maxHeartbeats 4000000 in
theorem glue : (set_option maxHeartbeats 2200000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
  ∀(F:Type)[Field F][NumberField F](w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F
  ∀(Y:Type)[Field Y][Algebra L Y][FiniteDimensional L Y][IsAbelianGalois L Y],
  ∃ f:Lˣ→*Gal(Y/L),Function.Surjective f ∧ f.ker=(Units.map (Algebra.norm L (S:=Y))).range ∧
  ∀(d:L≃+*L)(s:Y≃+*Y),(∀z,Valued.v (d z)=Valued.v z) → (∀z:L,s (algebraMap L Y z)=algebraMap L Y (d z)) →
  ∀(u:Lˣ)(z:Y),s (f u z)=f (Units.map d.toMonoidHom u) (s z))) → (set_option maxHeartbeats 2200000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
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
   (∃v:Oˣ,χ v≠0) ∧ (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) → (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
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
  ∀t:O,maximalIdeal O=Ideal.span {t} → ∀c:O,∃y:O,(1+t*y)^p=1+t^p*c)) → (set_option maxHeartbeats 1200000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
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
      (∃ v:Oˣ,χ v≠0) ∧ (∀ v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 h1 h2) (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1 h3 h4)

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G2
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

set_option maxHeartbeats 1600000 in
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G2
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G2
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

set_option maxHeartbeats 1600000 in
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G2

set_option maxHeartbeats 4000000 in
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
  ))) → (set_option maxHeartbeats 2200000 in open _root_.Set hiding inclusion in open _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in open _root_.Complex in open _root_.Complex in (
  ∀(F:Type)[Field F][NumberField F](w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F
  ∀(Y:Type)[Field Y][Algebra L Y][FiniteDimensional L Y][IsAbelianGalois L Y],
  ∃ f:Lˣ→*Gal(Y/L),Function.Surjective f ∧ f.ker=(Units.map (Algebra.norm L (S:=Y))).range ∧
  ∀(d:L≃+*L)(s:Y≃+*Y),(∀z,Valued.v (d z)=Valued.v z) → (∀z:L,s (algebraMap L Y z)=algebraMap L Y (d z)) →
  ∀(u:Lˣ)(z:Y),s (f u z)=f (Units.map d.toMonoidHom u) (s z))) :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 h1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 h2 h3 h4)

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.B1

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
    ∃ (τ:O) (u:Oˣ),maximalIdeal O=Ideal.span {τ} ∧ (u:O)*τ^(p-1)=(p:O) ∧ residue O (u:O)≠ -1)) → H1 := by
  intro h1 h2 h3
  refine ⟨h2.1, h3, ?_⟩
  intro L Y _ _ _ _ N
  refine ⟨?_, ?_⟩
  · intro K _ _ _ _ _ _ _ _
    exact h1 K L Y
  · intro p k Ω A S B hyp _ _ _ _ _
    exact h2.2 p (fun H J _ hJH _ _ _ => hyp H J hJH) L Y

set_option maxHeartbeats 4000000 in
theorem consumer : H1 → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField in (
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.B1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.B0

set_option maxHeartbeats 4000000 in
theorem provider : (set_option maxHeartbeats 1200000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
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
    ∀u u₀:Oˣ,maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} → χ (u/u₀)≠0)) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H3 := by
  intro h1 h2
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H3
  intro Y
  exact ⟨h1,fun O _ _ _ p u u₀ hp hp2 hm ⟨τ,δ,k,χ,c1,c2,c3,c4,c5,c6,c7,h0⟩ =>
    h2 O p hp hp2 τ δ k χ c1 c2 c3 c4 c5 c6 c7 u u₀ hm h0⟩

set_option maxHeartbeats 4000000 in
theorem consumer : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H3 → (set_option maxHeartbeats 1200000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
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
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H3 at h
  exact ⟨h.1,fun O _ _ _ p hp hp2 τ δ k χ c1 c2 c3 c4 c5 c6 c7 u u₀ hm h0 =>
    h.2 O p u u₀ hp hp2 hm ⟨τ,δ,k,χ,c1,c2,c3,c4,c5,c6,c7,h0⟩⟩
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.B0

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H3 :=
  fun h1 h2 h3 h4 =>
    B0.provider (G1.glue (G2.glue (B1.consumer h1).1 h2.1 h3.1 (B1.consumer h1).2.1) h4 (B1.consumer h1).2.2 h3.2) h2.2

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1
