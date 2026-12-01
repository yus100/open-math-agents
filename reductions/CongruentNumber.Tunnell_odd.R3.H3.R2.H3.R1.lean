-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean of this repository (pull request 32560); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean of this repository (pull request 28654); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean of this repository (pull request 8496); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean of this repository (pull request 8494); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R2
import Mathlib

/-!
Over the rationals, the procyclic degree and the idele valuation have the same norm images. The abstract class field theorem applied to these data gives the Galois presentation of the norm quotient.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

Several statements of the argument are carried by one hypothesis where they are needed together; each such
hypothesis is equivalent to the conjunction of the statements it replaces, and the lemmas `provider` and
`consumer` in the `B` namespaces below prove the equivalence in both directions.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1
section
open Complex NumberField IsDedekindDomain IntermediateField IsLocalRing Set MeasureTheory
open scoped Classical NumberField
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let a := 1+3*(4*n)
  let ω : ℝ := (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹)
  let b (v : ZMod (4*n) × ZMod (4*n)) : GaussianInt := ⟨v.1.val,v.2.val⟩
  let χ (v : ZMod (4*n) × ZMod (4*n)) : ℤ :=
    let m := (b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt) ∣ b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=Complex.I*(ω:ℂ) →
  let t (j : Fin a × Fin a) : ℂ := ((j.1.val:ℂ)*M.ω₁+(j.2.val:ℂ)*M.ω₂)/(a:ℂ)
  let D (z : ℂ) := ∏ j ∈ Finset.univ.filter (fun j => t j ∉ M.lattice),
    (M.weierstrassP z-M.weierstrassP (t j))
  let G (z : ℂ) := ∏ v ∈ Finset.univ.filter (fun v => χ v≠0),
    D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → ∀ c : ℚ, c≠0 → logDeriv G 0=(c:ℂ) → ∀ B : ℕ,
  ∃ p : ℕ, p.Prime ∧ B<p ∧ 3<p ∧ p%4=1 ∧ ¬p∣2*n ∧ ∃ q : GaussianInt, q.norm.natAbs=p ∧
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r : ℕ) :=
    let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  let T:=A 1
  let V (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F) :=
    let O:=v.adicCompletionIntegers F
    let L:=v.adicCompletion F
    ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
      maximalIdeal O=Ideal.span {(u:O)-(b:O)}
  ∃ hT : NumberField T, letI:=hT;
    ∃ (w : HeightOneSpectrum (𝓞 T)) (z : 𝓞 T), z∈w.asIdeal ∧ (((z:T):Ω):ℂ)=(q:ℂ) ∧
    ∃ (a : (𝓞 T)ˣ) (b : K), @V T _ hT w a.val.val (algebraMap K T b) ∧
      ∀ r : ℕ, ∃ h : T≤A (r+1), letI : Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra;
        ∃ x : (𝓞 (A (r+1)))ˣ, Algebra.norm T x.val.val=a.val.val

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
def H2 : Prop :=
  ((
(let R := ∀ n:ℕ+,ZMod (n:ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  let Ω := SeparableClosure ℚ
  let A := AdeleRing (𝓞 ℚ) ℚ
  ∃ d : Gal(Ω/ℚ) →* Multiplicative Z, Continuous d ∧ Function.Surjective d ∧
  ∃ v : Aˣ →* Multiplicative Z, Function.Surjective v ∧
    (∀ x:ℚˣ,v (Units.map (algebraMap ℚ A).toMonoidHom x)=1) ∧
    ∀ H:ClosedSubgroup Gal(Ω/ℚ), H.toSubgroup.FiniteIndex →
      let F := IntermediateField.fixedField H.toSubgroup
      (v.comp (Units.map (Algebra.norm A (S:=A ⊗[ℚ] F)))).range=H.toSubgroup.map d) ∧ (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1)
)) ∧
((
  let Z:=(Int.castRingHom (∀ n:ℕ+,ZMod (n:ℕ))).range.topologicalClosure
  (∀(n:ℕ+)(x:Z),x.val n=0 → ∃ y:Z,(n:ℕ) • y=x) ∧
  ∀(K:Subgroup (Multiplicative Z))[K.FiniteIndex], K=(powMonoidHom K.index : Multiplicative Z →* Multiplicative Z).range
) ∧
  (
  let Ω:=SeparableClosure ℚ
  ∀ [IsGalois ℚ Ω],
  (∀ (D F:Type)[Field D][NumberField D][Field F][NumberField F][Algebra D F]
    [FiniteDimensional D F][IsGalois D F](e:F →ₐ[ℚ] Ω),
    let H:=(e.comp (IsScalarTower.toAlgHom ℚ D F)).fieldRange.fixingSubgroup
    let J:=e.fieldRange.fixingSubgroup
    H.FiniteIndex ∧ J≤H ∧ ∃ h:(J.subgroupOf H).Normal, Nonempty ((H ⧸ J.subgroupOf H) ≃* Gal(F/D))) ∧
  ∀ (D M:Type)[Field D][NumberField D][Field M][NumberField M][Algebra D M] (e:M →ₐ[ℚ] Ω)
    (E F:IntermediateField D M), E⊔F=⊤ →
    e.fieldRange.fixingSubgroup =
      (e.comp (E.val.restrictScalars ℚ)).fieldRange.fixingSubgroup ⊓
      (e.comp (F.val.restrictScalars ℚ)).fieldRange.fixingSubgroup
))

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField
open scoped NumberField Classical TensorProduct IsMulCommutative
def H3 : Prop :=
  (
∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S:=ClosedSubgroup G
  let U:=fun H:S => H.toSubgroup
  let M:=fun H J:S => (U J).subgroupOf (U H)
  let T:S := ⟨⊤,isClosed_univ⟩
  letI : Module ℤ A.V := A.hV2
  let B:=fun H:S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let N:=fun (H J:S) (a:A.V) => ∃ b:B J, ∑ᶠ q:U H ⧸ M H J, A.ρ q.out.val b.val=a
  let Z:=(Int.castRingHom (∀ n:ℕ+,ZMod (n:ℕ))).range.topologicalClosure
  ∀ (d:G →* Multiplicative Z) (v:B T →+ Z), Continuous d → Function.Surjective d →
  (∀ m:ℤ,(m:Z)∈v.range) → (∀(n:ℕ+)(x:B T),(v x).val n=0 → ∃ y:B T,(n:ℕ) • v y=v x) →
  (∀(H:S)[(U H).FiniteIndex](z:Z),(∃ a:B T,N T H a ∧ v a=z) ↔ ∃ a,((U H).map d).index • v a=z) →
  (∀(H J:S)[(U H).FiniteIndex], J≤H → ∀[(M H J).Normal][Fintype (U H ⧸ M H J)][IsCyclic (U H ⧸ M H J)],
    let C:=(Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology C 0)=Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology C (-1))) →
  ∀ (H J:S)[(U H).FiniteIndex], J≤H → ∀[(M H J).Normal][Fintype (U H ⧸ M H J)][IsMulCommutative (U H ⧸ M H J)],
    let W:=AddSubgroup.closure {a:B H | N H J a}
    Nonempty ((B H ⧸ W) ≃+ Additive (U H ⧸ M H J)) ∧
    ∀ a:B H, ∃ t:U H, ∀ L:S, J≤L → L≤H → ∀[(M H L).Normal][Fintype (U H ⧸ M H L)]
      [IsMulCommutative (U H ⧸ M H L)], (t.val∈L ↔ N H L a)
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField
open scoped NumberField Classical TensorProduct IsMulCommutative
def H4 : Prop :=
  (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  let Ω:=SeparableClosure ℚ
  let G:=Gal(Ω/ℚ)
  ∀ [IsGalois ℚ Ω], ∃ A:Rep ℤ G, letI : Module ℤ A.V:=A.hV2
    let S:=ClosedSubgroup G
    let U:=fun H:S => H.toSubgroup
    let M:=fun H J:S => (U J).subgroupOf (U H)
    let B:=fun H:S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
    let N:=fun (H J:S) (a:A.V) => ∃ b:B J, ∑ᶠ q:U H ⧸ M H J, A.ρ q.out.val b.val=a
    (∀(H J:S)[(U H).FiniteIndex], J≤H → ∀[(M H J).Normal][Fintype (U H ⧸ M H J)][IsCyclic (U H ⧸ M H J)],
      let C:=(Rep.res (U H).subtype A).quotientToInvariants (M H J)
      Nat.card (tateCohomology C 0)=Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology C (-1))) ∧
    ∀ (D:Type)[Field D][NumberField D](j:D →ₐ[ℚ] Ω),
      let R:=AdeleRing (𝓞 D) D
      let H:S:=⟨j.fieldRange.fixingSubgroup,InfiniteGalois.fixingSubgroup_isClosed _⟩
      let P:=(Units.map (algebraMap D R).toMonoidHom).range
      ∃ i:Rˣ →* Multiplicative (B H), Function.Surjective i ∧ i.ker=P ∧
        ∀ (F:Type)[Field F][NumberField F][Algebra D F][FiniteDimensional D F](e:F →ₐ[ℚ] Ω),
          (∀ x:D,e (algebraMap D F x)=j x) → ∀ z:Rˣ,
          N H ⟨e.fieldRange.fixingSubgroup,InfiniteGalois.fixingSubgroup_isClosed _⟩ (i z).toAdd.val ↔
            z∈P ⊔ (Units.map (Algebra.norm R (S:=R⊗[D]F))).range
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.G1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField
open scoped NumberField Classical TensorProduct IsMulCommutative
section


section
end

end

section


section
end

end

section


section
end

end

section


section
end

end

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.G1

section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.G1.I2
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative





theorem deriveRationalProcyclicNorms : (
(let R := ∀ n:ℕ+,ZMod (n:ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  let Ω := SeparableClosure ℚ
  let A := AdeleRing (𝓞 ℚ) ℚ
  ∃ d : Gal(Ω/ℚ) →* Multiplicative Z, Continuous d ∧ Function.Surjective d ∧
  ∃ v : Aˣ →* Multiplicative Z, Function.Surjective v ∧
    (∀ x:ℚˣ,v (Units.map (algebraMap ℚ A).toMonoidHom x)=1) ∧
    ∀ H:ClosedSubgroup Gal(Ω/ℚ), H.toSubgroup.FiniteIndex →
      let F := IntermediateField.fixedField H.toSubgroup
      (v.comp (Units.map (Algebra.norm A (S:=A ⊗[ℚ] F)))).range=H.toSubgroup.map d) ∧ (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1)
) → (
(let R := ∀ n:ℕ+,ZMod (n:ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  let Ω := SeparableClosure ℚ
  let A := AdeleRing (𝓞 ℚ) ℚ
  ∃ d : Gal(Ω/ℚ) →* Multiplicative Z, Continuous d ∧ Function.Surjective d ∧
  ∃ v : Aˣ →* Multiplicative Z, Function.Surjective v ∧
    (∀ x:ℚˣ,v (Units.map (algebraMap ℚ A).toMonoidHom x)=1) ∧
    ∀ H:ClosedSubgroup Gal(Ω/ℚ), H.toSubgroup.FiniteIndex →
      let F := IntermediateField.fixedField H.toSubgroup
      (v.comp (Units.map (Algebra.norm A (S:=A ⊗[ℚ] F)))).range=H.toSubgroup.map d) →
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  ∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  Nonempty ((Aˣ ⧸ P M) ≃* Gal(M/D)) ∧ (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F
) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  Nonempty ((Aˣ ⧸ P M) ≃* Gal(M/D)) ∧ (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) ∧ (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1))) := fun values reciprocity classes => ⟨reciprocity values.1 classes,values.2⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.G1.I2

end

section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.G1.I1
open NumberField
open scoped NumberField Classical TensorProduct IsMulCommutative





theorem descend {X B Z:Type} [CommGroup X] [CommGroup B] [CommGroup Z]
    (i:X →* B) (si:Function.Surjective i) (v:X →* Z) (kv:i.ker≤v.ker) :
    ∃ w:B →* Z, ∀ x,w (i x)=v x := by
  let e:=QuotientGroup.quotientKerEquivOfSurjective i si
  let f:=QuotientGroup.lift i.ker v kv
  refine ⟨f.comp e.symm.toMonoidHom,?_⟩
  intro x
  have h : e ((QuotientGroup.mk' i.ker) x)=i x := rfl
  change f (e.symm (i x))=v x
  rw [←h,e.symm_apply_apply]
  rfl

theorem sup_image {Y Z:Type} [CommGroup Y] [CommGroup Z] (v:Y →* Z)
    (P N:Subgroup Y) (kill:P≤v.ker) : (P⊔N).map v=N.map v := by
  rw [Subgroup.map_sup,(P.map_eq_bot_iff).mpr kill,bot_sup_eq]

theorem induced_quotient {X B:Type} [CommGroup X] [AddCommGroup B]
    (i:X →* Multiplicative B) (si:Function.Surjective i) (P:Subgroup X)
    (N:B → Prop) (det:∀ x,N (i x).toAdd ↔ x∈P) :
    Nonempty ((X ⧸ P) ≃* Multiplicative (B ⧸ AddSubgroup.closure {a | N a})) := by
  let W:=AddSubgroup.closure {a | N a}
  let Q:=((QuotientAddGroup.mk' W).toMultiplicative).comp i
  have eq : W=(P.map i).toAddSubgroup := by
    apply le_antisymm
    · apply (AddSubgroup.closure_le _).mpr
      intro a ha
      have obg_1 := si (Multiplicative.ofAdd a)
      obtain ⟨x,hx⟩ := obg_1
      refine ⟨x,(det x).mp ?_,hx⟩
      rw [hx]; exact ha
    · rintro a ⟨x,hx,hxa⟩
      apply AddSubgroup.subset_closure
      change N a
      have h : (i x).toAdd=a := congrArg Multiplicative.toAdd hxa
      exact h ▸ (det x).mpr hx
  have ker : Q.ker=P := by
    ext x
    change ((QuotientAddGroup.mk' W) (i x).toAdd=0) ↔ x∈P
    rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,eq]
    constructor
    · rintro ⟨y,hy,hyx⟩
      exact (det x).mp (hyx ▸ (det y).mpr hy)
    · exact fun hx => ⟨x,hx,rfl⟩
  have surj : Function.Surjective Q := by
    intro z
    have obg_2 := QuotientAddGroup.mk'_surjective W z.toAdd
    obtain ⟨b,hb⟩ := obg_2
    have obg_3 := si (Multiplicative.ofAdd b)
    obtain ⟨x,hx⟩ := obg_3
    exact ⟨x,by change Multiplicative.ofAdd ((QuotientAddGroup.mk' W) (i x).toAdd)=z; rw [hx]; exact congrArg Multiplicative.ofAdd hb⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective Q surj)⟩

theorem rational_norm_range {F R:Type} [Field F] [CommRing R] [Algebra ℚ R]
    (a b:Algebra ℚ F) :
    (letI := a; (Units.map (Algebra.norm R (S:=R⊗[ℚ]F))).range) =
    (letI := b; (Units.map (Algebra.norm R (S:=R⊗[ℚ]F))).range) := by
  cases Subsingleton.elim a b
  rfl

theorem image_range {X Y Z:Type} [Group X] [Group Y] [Group Z] (f:X →* Y) (v:Y →* Z) :
    f.range.map v=(v.comp f).range := by
  ext a
  exact ⟨fun ⟨_,⟨x,rfl⟩,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨f x,⟨x,rfl⟩,h⟩⟩

set_option maxHeartbeats 750000 in
theorem from_law (geometry:(
  let Ω:=SeparableClosure ℚ
  ∀ [IsGalois ℚ Ω],
  (∀ (D F:Type)[Field D][NumberField D][Field F][NumberField F][Algebra D F]
    [FiniteDimensional D F][IsGalois D F](e:F →ₐ[ℚ] Ω),
    let H:=(e.comp (IsScalarTower.toAlgHom ℚ D F)).fieldRange.fixingSubgroup
    let J:=e.fieldRange.fixingSubgroup
    H.FiniteIndex ∧ J≤H ∧ ∃ h:(J.subgroupOf H).Normal, Nonempty ((H ⧸ J.subgroupOf H) ≃* Gal(F/D))) ∧
  ∀ (D M:Type)[Field D][NumberField D][Field M][NumberField M][Algebra D M] (e:M →ₐ[ℚ] Ω)
    (E F:IntermediateField D M), E⊔F=⊤ →
    e.fieldRange.fixingSubgroup =
      (e.comp (E.val.restrictScalars ℚ)).fieldRange.fixingSubgroup ⊓
      (e.comp (F.val.restrictScalars ℚ)).fieldRange.fixingSubgroup
)) [IsGalois ℚ (SeparableClosure ℚ)] (A:Rep.{0} ℤ Gal(SeparableClosure ℚ/ℚ)) :
  let Ω:=SeparableClosure ℚ
  let G:=Gal(Ω/ℚ)
  letI : Module ℤ A.V:=A.hV2
  let S:=ClosedSubgroup G
  let U:=fun H:S => H.toSubgroup
  let B:=fun H:S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M:=fun H J:S => (U J).subgroupOf (U H)
  let N:=fun (H J:S) (a:A.V) => ∃ b:B J, ∑ᶠ q:U H ⧸ M H J, A.ρ q.out.val b.val=a
  (∀ (H J:S)[(U H).FiniteIndex], J≤H → ∀[(M H J).Normal][Fintype (U H ⧸ M H J)][IsMulCommutative (U H ⧸ M H J)],
    let W:=AddSubgroup.closure {a:B H | N H J a}
    Nonempty ((B H ⧸ W) ≃+ Additive (U H ⧸ M H J)) ∧
    ∀ a:B H, ∃ t:U H, ∀ L:S, J≤L → L≤H → ∀[(M H L).Normal][Fintype (U H ⧸ M H L)]
      [IsMulCommutative (U H ⧸ M H L)], (t.val∈L ↔ N H L a)) →
  (∀ (D:Type)[Field D][NumberField D](j:D →ₐ[ℚ] Ω),
      let R:=AdeleRing (𝓞 D) D
      let H:S:=⟨j.fieldRange.fixingSubgroup,InfiniteGalois.fixingSubgroup_isClosed _⟩
      let P:=(Units.map (algebraMap D R).toMonoidHom).range
      ∃ i:Rˣ →* Multiplicative (B H), Function.Surjective i ∧ i.ker=P ∧
        ∀ (F:Type)[Field F][NumberField F][Algebra D F][FiniteDimensional D F](e:F →ₐ[ℚ] Ω),
          (∀ x:D,e (algebraMap D F x)=j x) → ∀ z:Rˣ,
          N H ⟨e.fieldRange.fixingSubgroup,InfiniteGalois.fixingSubgroup_isClosed _⟩ (i z).toAdd.val ↔
            z∈P ⊔ (Units.map (Algebra.norm R (S:=R⊗[D]F))).range) →
  ∀ (D M:Type)[Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  Nonempty ((Aˣ ⧸ P M) ≃* Gal(M/D)) ∧ (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F := by
  dsimp only
  intro law model
  let Ω:=SeparableClosure ℚ
  let G:=Gal(Ω/ℚ)
  letI : Module ℤ A.V:=A.hV2
  let S:=ClosedSubgroup G
  let U:=fun H:S => H.toSubgroup
  let B:=fun H:S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M:=fun H J:S => (U J).subgroupOf (U H)
  let N:=fun (H J:S) (a:A.V) => ∃ b:B J, ∑ᶠ q:U H ⧸ M H J, A.ρ q.out.val b.val=a
  let fix {F:Type} [Field F] [Algebra ℚ F] (e:F →ₐ[ℚ] Ω) : S :=
    ⟨e.fieldRange.fixingSubgroup,InfiniteGalois.fixingSubgroup_isClosed _⟩
  intro D L _ _ _ _ _ _ _
  let R:=AdeleRing (𝓞 D) D
  let P (X:Type) [Field X][Algebra D X]:=(Units.map (algebraMap D R).toMonoidHom).range ⊔ (Units.map (Algebra.norm R (S:=R⊗[D]X))).range
  let e:L →ₐ[ℚ] Ω:=IsSepClosed.lift
  let jD:=e.comp (IsScalarTower.toAlgHom ℚ D L)
  let H:=fix jD
  let J:=fix e
  have obg_4 := geometry.1 D L e
  obtain ⟨idx,below,normal,⟨galois⟩⟩ := obg_4
  letI : (U H).FiniteIndex := idx
  letI : (M H J).Normal := normal
  letI : Fintype (U H ⧸ M H J) := Fintype.ofEquiv Gal(L/D) galois.symm.toEquiv
  letI : IsMulCommutative (U H ⧸ M H J) := ⟨⟨fun a b => galois.injective (by rw [map_mul,map_mul,mul_comm])⟩⟩
  have obg_5 := model D jD
  obtain ⟨iD,siD,_,normD⟩ := obg_5
  have nd (x:Rˣ) : N H J (iD x).toAdd.val ↔ x∈P L := normD L e (fun _ => rfl) x
  have obg_6 := law H J below
  obtain ⟨⟨iso⟩,detect⟩ := obg_6
  have obg_7 := induced_quotient iD siD (P L) (fun a:B H=>N H J a.val) nd
  obtain ⟨first⟩ := obg_7
  let f:=first.trans (iso.toMultiplicative.trans galois)
  refine ⟨⟨f⟩,(Nat.card_congr f.toEquiv).trans (IsGalois.card_aut_eq_finrank D L),?_⟩
  intro E F h
  ext x
  let sub (X:IntermediateField D L):= e.comp (X.val.restrictScalars ℚ)
  have obg_8 := detect (iD x).toAdd
  obtain ⟨t,wt⟩ := obg_8
  have base_mem : t.val∈J ↔ x∈P L := (wt J le_rfl below).trans (nd x)
  have sub_mem (X:IntermediateField D L) : t.val∈fix (sub X) ↔ x∈P X := by
    let u:=sub X
    have base_eq : (u.comp (IsScalarTower.toAlgHom ℚ D X))=jD := by ext a; rfl
    have geom:=geometry.1 D X u
    dsimp only at geom
    rw [base_eq] at geom
    obtain ⟨_,hj,nn,⟨gg⟩⟩:=geom
    letI : (M H (fix u)).Normal := nn
    letI : Fintype (U H ⧸ M H (fix u)) := Fintype.ofEquiv Gal(X/D) gg.symm.toEquiv
    letI : IsMulCommutative (U H ⧸ M H (fix u)) := ⟨⟨fun a b => gg.injective (by rw [map_mul,map_mul,mul_comm])⟩⟩
    have lower : J≤fix u := by
      apply u.fieldRange.fixingSubgroup_le
      rintro _ ⟨a,rfl⟩
      exact ⟨a.val,rfl⟩
    exact (wt (fix u) lower hj).trans (normD X u (fun _ => rfl) x)
  change x∈P L ↔ x∈P E ∧ x∈P F
  rw [←base_mem,←sub_mem E,←sub_mem F]
  change t.val∈e.fieldRange.fixingSubgroup ↔ _
  rw [geometry.2 D L e E F h]
  rfl

set_option maxHeartbeats 2800000 in
theorem deriveGlobalCompatibleNorms : (
∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S:=ClosedSubgroup G
  let U:=fun H:S => H.toSubgroup
  let M:=fun H J:S => (U J).subgroupOf (U H)
  let T:S := ⟨⊤,isClosed_univ⟩
  letI : Module ℤ A.V := A.hV2
  let B:=fun H:S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let N:=fun (H J:S) (a:A.V) => ∃ b:B J, ∑ᶠ q:U H ⧸ M H J, A.ρ q.out.val b.val=a
  let Z:=(Int.castRingHom (∀ n:ℕ+,ZMod (n:ℕ))).range.topologicalClosure
  ∀ (d:G →* Multiplicative Z) (v:B T →+ Z), Continuous d → Function.Surjective d →
  (∀ m:ℤ,(m:Z)∈v.range) → (∀(n:ℕ+)(x:B T),(v x).val n=0 → ∃ y:B T,(n:ℕ) • v y=v x) →
  (∀(H:S)[(U H).FiniteIndex](z:Z),(∃ a:B T,N T H a ∧ v a=z) ↔ ∃ a,((U H).map d).index • v a=z) →
  (∀(H J:S)[(U H).FiniteIndex], J≤H → ∀[(M H J).Normal][Fintype (U H ⧸ M H J)][IsCyclic (U H ⧸ M H J)],
    let C:=(Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology C 0)=Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology C (-1))) →
  ∀ (H J:S)[(U H).FiniteIndex], J≤H → ∀[(M H J).Normal][Fintype (U H ⧸ M H J)][IsMulCommutative (U H ⧸ M H J)],
    let W:=AddSubgroup.closure {a:B H | N H J a}
    Nonempty ((B H ⧸ W) ≃+ Additive (U H ⧸ M H J)) ∧
    ∀ a:B H, ∃ t:U H, ∀ L:S, J≤L → L≤H → ∀[(M H L).Normal][Fintype (U H ⧸ M H L)]
      [IsMulCommutative (U H ⧸ M H L)], (t.val∈L ↔ N H L a)
) → (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  let Ω:=SeparableClosure ℚ
  let G:=Gal(Ω/ℚ)
  ∀ [IsGalois ℚ Ω], ∃ A:Rep ℤ G, letI : Module ℤ A.V:=A.hV2
    let S:=ClosedSubgroup G
    let U:=fun H:S => H.toSubgroup
    let M:=fun H J:S => (U J).subgroupOf (U H)
    let B:=fun H:S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
    let N:=fun (H J:S) (a:A.V) => ∃ b:B J, ∑ᶠ q:U H ⧸ M H J, A.ρ q.out.val b.val=a
    (∀(H J:S)[(U H).FiniteIndex], J≤H → ∀[(M H J).Normal][Fintype (U H ⧸ M H J)][IsCyclic (U H ⧸ M H J)],
      let C:=(Rep.res (U H).subtype A).quotientToInvariants (M H J)
      Nat.card (tateCohomology C 0)=Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology C (-1))) ∧
    ∀ (D:Type)[Field D][NumberField D](j:D →ₐ[ℚ] Ω),
      let R:=AdeleRing (𝓞 D) D
      let H:S:=⟨j.fieldRange.fixingSubgroup,InfiniteGalois.fixingSubgroup_isClosed _⟩
      let P:=(Units.map (algebraMap D R).toMonoidHom).range
      ∃ i:Rˣ →* Multiplicative (B H), Function.Surjective i ∧ i.ker=P ∧
        ∀ (F:Type)[Field F][NumberField F][Algebra D F][FiniteDimensional D F](e:F →ₐ[ℚ] Ω),
          (∀ x:D,e (algebraMap D F x)=j x) → ∀ z:Rˣ,
          N H ⟨e.fieldRange.fixingSubgroup,InfiniteGalois.fixingSubgroup_isClosed _⟩ (i z).toAdd.val ↔
            z∈P ⊔ (Units.map (Algebra.norm R (S:=R⊗[D]F))).range
) → (
  let Z:=(Int.castRingHom (∀ n:ℕ+,ZMod (n:ℕ))).range.topologicalClosure
  (∀(n:ℕ+)(x:Z),x.val n=0 → ∃ y:Z,(n:ℕ) • y=x) ∧
  ∀(K:Subgroup (Multiplicative Z))[K.FiniteIndex], K=(powMonoidHom K.index : Multiplicative Z →* Multiplicative Z).range
) → (
  let Ω:=SeparableClosure ℚ
  ∀ [IsGalois ℚ Ω],
  (∀ (D F:Type)[Field D][NumberField D][Field F][NumberField F][Algebra D F]
    [FiniteDimensional D F][IsGalois D F](e:F →ₐ[ℚ] Ω),
    let H:=(e.comp (IsScalarTower.toAlgHom ℚ D F)).fieldRange.fixingSubgroup
    let J:=e.fieldRange.fixingSubgroup
    H.FiniteIndex ∧ J≤H ∧ ∃ h:(J.subgroupOf H).Normal, Nonempty ((H ⧸ J.subgroupOf H) ≃* Gal(F/D))) ∧
  ∀ (D M:Type)[Field D][NumberField D][Field M][NumberField M][Algebra D M] (e:M →ₐ[ℚ] Ω)
    (E F:IntermediateField D M), E⊔F=⊤ →
    e.fieldRange.fixingSubgroup =
      (e.comp (E.val.restrictScalars ℚ)).fieldRange.fixingSubgroup ⊓
      (e.comp (F.val.restrictScalars ℚ)).fieldRange.fixingSubgroup
) → (
(let R := ∀ n:ℕ+,ZMod (n:ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  let Ω := SeparableClosure ℚ
  let A := AdeleRing (𝓞 ℚ) ℚ
  ∃ d : Gal(Ω/ℚ) →* Multiplicative Z, Continuous d ∧ Function.Surjective d ∧
  ∃ v : Aˣ →* Multiplicative Z, Function.Surjective v ∧
    (∀ x:ℚˣ,v (Units.map (algebraMap ℚ A).toMonoidHom x)=1) ∧
    ∀ H:ClosedSubgroup Gal(Ω/ℚ), H.toSubgroup.FiniteIndex →
      let F := IntermediateField.fixedField H.toSubgroup
      (v.comp (Units.map (Algebra.norm A (S:=A ⊗[ℚ] F)))).range=H.toSubgroup.map d) →
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  ∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  Nonempty ((Aˣ ⧸ P M) ≃* Gal(M/D)) ∧ (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F
) := by
  intro core realization arithmetic geometry values classes
  obtain ⟨d,cd,sd,v,sv,kill,images⟩:=values
  let Ω:=SeparableClosure ℚ
  let G:=Gal(Ω/ℚ)
  letI : IsGalois ℚ Ω := @IsSepClosure.isGalois ℚ _ Ω _ ((separableClosure ℚ (AlgebraicClosure ℚ)).algebra)
    (separableClosure.isSepClosure ℚ (AlgebraicClosure ℚ))
  have obg_9 := realization classes
  obtain ⟨A,tate,model⟩ := obg_9
  letI : Module ℤ A.V:=A.hV2
  let S:=ClosedSubgroup G
  let U:=fun H:S => H.toSubgroup
  let B:=fun H:S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M:=fun H J:S => (U J).subgroupOf (U H)
  let N:=fun (H J:S) (a:A.V) => ∃ b:B J, ∑ᶠ q:U H ⧸ M H J, A.ρ q.out.val b.val=a
  let T:S:=⟨⊤,isClosed_univ⟩
  let fix {F:Type} [Field F] [Algebra ℚ F] (e:F →ₐ[ℚ] Ω) : S :=
    ⟨e.fieldRange.fixingSubgroup,InfiniteGalois.fixingSubgroup_isClosed _⟩
  let j:=Algebra.ofId ℚ Ω
  have ht : fix j=T := by
    apply SetLike.ext
    intro g
    change (g∈j.fieldRange.fixingSubgroup) ↔ g∈(⊤:Subgroup G)
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun _ => trivial,fun _ x ⟨y,hy⟩ => hy ▸ g.commutes y⟩
  let AQ:=AdeleRing (𝓞 ℚ) ℚ
  let Z:=(Int.castRingHom (∀ n:ℕ+,ZMod (n:ℕ))).range.topologicalClosure
  let principal:=Units.map (algebraMap ℚ AQ).toMonoidHom
  have base : ∃ i:AQˣ →* Multiplicative (B T), Function.Surjective i ∧ i.ker=principal.range ∧
      ∀(F:Type)[Field F][NumberField F](e:F →ₐ[ℚ] Ω),
        (∀ x:ℚ,e (algebraMap ℚ F x)=j x) → ∀ z:AQˣ,
        N T (fix e) (i z).toAdd.val ↔ z∈principal.range ⊔ (Units.map (Algebra.norm AQ (S:=AQ⊗[ℚ]F))).range := by
    rw [←ht]
    have obg_10 := model ℚ j
    obtain ⟨ii,sii,kii,nii⟩ := obg_10
    refine ⟨ii,sii,kii,?_⟩
    intro F _ _ e h x
    exact nii F e h x
  obtain ⟨i,si,ki,ni⟩:=base
  have obg_11 := descend i si v (by rw [ki]; rintro _ ⟨x,rfl⟩; exact kill x)
  obtain ⟨w,hw⟩ := obg_11
  let val:B T →+ Z:=AddMonoidHom.toMultiplicative.symm w
  have onto : Function.Surjective val := by
    intro z
    have obg_12 := sv (Multiplicative.ofAdd z)
    obtain ⟨x,hx⟩ := obg_12
    exact ⟨(i x).toAdd, (hw x).trans hx⟩
  have hn (H:S) [(U H).FiniteIndex] (z:Z) :
      (∃ a:B T,N T H a ∧ val a=z) ↔ ∃ a:B T, ((U H).map d).index • val a=z := by
    let F:=IntermediateField.fixedField (U H)
    let a0 : Algebra ℚ F:=F.algebra
    let det₀:=letI:=a0; Units.map (Algebra.norm AQ (S:=AQ⊗[ℚ]F))
    have pre : (v.comp det₀).range=(U H).map d := images H (inferInstanceAs (U H).FiniteIndex)
    letI : FiniteDimensional ℚ F := (InfiniteGalois.isOpen_iff_finite F).mp (by
      change IsOpen (F.fixingSubgroup : Set G)
      rw [InfiniteGalois.fixingSubgroup_fixedField H]
      exact H.toSubgroup.isOpen_of_isClosed_of_finiteIndex H.isClosed')
    letI : NumberField F:=NumberField.of_module_finite ℚ F
    let a1 : Algebra ℚ F:=DivisionRing.toRatAlgebra
    let det:=letI:=a1; Units.map (Algebra.norm AQ (S:=AQ⊗[ℚ]F))
    let P:=principal.range ⊔ det.range
    let emb : @AlgHom ℚ F Ω _ _ _ a1 _ := F.val
    have hf : @fix F _ a1 emb=H := by
      have same : emb.fieldRange=F := by
        ext x
        change (∃ y:F, emb y=x) ↔ x∈F
        exact ⟨fun ⟨y,h⟩=>h ▸ y.property,fun hx=>⟨⟨x,hx⟩,rfl⟩⟩
      apply SetLike.coe_injective
      change (emb.fieldRange.fixingSubgroup : Set G)=(H:Set G)
      rw [same,InfiniteGalois.fixingSubgroup_fixedField H]
      rfl
    have nd (x:AQˣ) : N T H (i x).toAdd.val ↔ x∈P := by
      have nh:=ni F emb (fun _ => rfl) x
      change N T (@fix F _ a1 emb) (i x).toAdd.val ↔ x∈P at nh
      exact hf ▸ nh
    have en : det.range=det₀.range := rational_norm_range a1 a0
    have eq : P.map v=(U H).map d := by
      have kp : principal.range≤v.ker := by rintro _ ⟨x,rfl⟩; exact kill x
      calc P.map v=det.range.map v := sup_image v principal.range det.range kp
           _ = det₀.range.map v := congrArg (fun K:Subgroup AQˣ=>K.map v) en
           _ = (v.comp det₀).range := image_range det₀ v
           _ = _ := pre
    let K:=(U H).map d
    letI : K.FiniteIndex:=⟨ne_zero_of_dvd_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=U H)) ((U H).index_map_dvd sd)⟩
    have mem : (∃ a:B T,N T H a ∧ val a=z) ↔ Multiplicative.ofAdd z ∈ K := by
      rw [show K=P.map v from eq.symm]
      constructor
      · rintro ⟨a,ha,hz⟩
        have obg_13 := si (Multiplicative.ofAdd a)
        obtain ⟨x,hx⟩ := obg_13
        exact ⟨x,(nd x).mp (hx.symm ▸ ha),(hw x).symm.trans ((congrArg w hx).trans (congrArg Multiplicative.ofAdd hz))⟩
      · rintro ⟨x,hp,hx⟩
        exact ⟨(i x).toAdd,(nd x).mpr hp,(hw x).trans hx⟩
    rw [mem,arithmetic.2 K]
    constructor
    · rintro ⟨x,hx⟩
      have obg_14 := onto x.toAdd
      obtain ⟨a,ha⟩ := obg_14
      exact ⟨a,by rw [ha]; exact hx⟩
    · rintro ⟨a,ha⟩
      exact ⟨Multiplicative.ofAdd (val a),ha⟩
  have law:=core (ProfiniteGrp.of G) A d val cd sd (fun n=>onto n) (fun n x hx => by
    have obg_15 := arithmetic.1 n (val x) hx
    obtain ⟨y,hy⟩ := obg_15
    have obg_16 := onto y
    obtain ⟨b,hb⟩ := obg_16
    exact ⟨b,hb ▸ hy⟩) hn tate
  exact from_law geometry A law model

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.G1.I1

end

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.G1
section
set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1 : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
(let R := ∀ n:ℕ+,ZMod (n:ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  let Ω := SeparableClosure ℚ
  let A := AdeleRing (𝓞 ℚ) ℚ
  ∃ d : Gal(Ω/ℚ) →* Multiplicative Z, Continuous d ∧ Function.Surjective d ∧
  ∃ v : Aˣ →* Multiplicative Z, Function.Surjective v ∧
    (∀ x:ℚˣ,v (Units.map (algebraMap ℚ A).toMonoidHom x)=1) ∧
    ∀ H:ClosedSubgroup Gal(Ω/ℚ), H.toSubgroup.FiniteIndex →
      let F := IntermediateField.fixedField H.toSubgroup
      (v.comp (Units.map (Algebra.norm A (S:=A ⊗[ℚ] F)))).range=H.toSubgroup.map d) ∧ (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S:=ClosedSubgroup G
  let U:=fun H:S => H.toSubgroup
  let M:=fun H J:S => (U J).subgroupOf (U H)
  let T:S := ⟨⊤,isClosed_univ⟩
  letI : Module ℤ A.V := A.hV2
  let B:=fun H:S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let N:=fun (H J:S) (a:A.V) => ∃ b:B J, ∑ᶠ q:U H ⧸ M H J, A.ρ q.out.val b.val=a
  let Z:=(Int.castRingHom (∀ n:ℕ+,ZMod (n:ℕ))).range.topologicalClosure
  ∀ (d:G →* Multiplicative Z) (v:B T →+ Z), Continuous d → Function.Surjective d →
  (∀ m:ℤ,(m:Z)∈v.range) → (∀(n:ℕ+)(x:B T),(v x).val n=0 → ∃ y:B T,(n:ℕ) • v y=v x) →
  (∀(H:S)[(U H).FiniteIndex](z:Z),(∃ a:B T,N T H a ∧ v a=z) ↔ ∃ a,((U H).map d).index • v a=z) →
  (∀(H J:S)[(U H).FiniteIndex], J≤H → ∀[(M H J).Normal][Fintype (U H ⧸ M H J)][IsCyclic (U H ⧸ M H J)],
    let C:=(Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology C 0)=Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology C (-1))) →
  ∀ (H J:S)[(U H).FiniteIndex], J≤H → ∀[(M H J).Normal][Fintype (U H ⧸ M H J)][IsMulCommutative (U H ⧸ M H J)],
    let W:=AddSubgroup.closure {a:B H | N H J a}
    Nonempty ((B H ⧸ W) ≃+ Additive (U H ⧸ M H J)) ∧
    ∀ a:B H, ∃ t:U H, ∀ L:S, J≤L → L≤H → ∀[(M H L).Normal][Fintype (U H ⧸ M H L)]
      [IsMulCommutative (U H ⧸ M H L)], (t.val∈L ↔ N H L a)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  let Ω:=SeparableClosure ℚ
  let G:=Gal(Ω/ℚ)
  ∀ [IsGalois ℚ Ω], ∃ A:Rep ℤ G, letI : Module ℤ A.V:=A.hV2
    let S:=ClosedSubgroup G
    let U:=fun H:S => H.toSubgroup
    let M:=fun H J:S => (U J).subgroupOf (U H)
    let B:=fun H:S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
    let N:=fun (H J:S) (a:A.V) => ∃ b:B J, ∑ᶠ q:U H ⧸ M H J, A.ρ q.out.val b.val=a
    (∀(H J:S)[(U H).FiniteIndex], J≤H → ∀[(M H J).Normal][Fintype (U H ⧸ M H J)][IsCyclic (U H ⧸ M H J)],
      let C:=(Rep.res (U H).subtype A).quotientToInvariants (M H J)
      Nat.card (tateCohomology C 0)=Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology C (-1))) ∧
    ∀ (D:Type)[Field D][NumberField D](j:D →ₐ[ℚ] Ω),
      let R:=AdeleRing (𝓞 D) D
      let H:S:=⟨j.fieldRange.fixingSubgroup,InfiniteGalois.fixingSubgroup_isClosed _⟩
      let P:=(Units.map (algebraMap D R).toMonoidHom).range
      ∃ i:Rˣ →* Multiplicative (B H), Function.Surjective i ∧ i.ker=P ∧
        ∀ (F:Type)[Field F][NumberField F][Algebra D F][FiniteDimensional D F](e:F →ₐ[ℚ] Ω),
          (∀ x:D,e (algebraMap D F x)=j x) → ∀ z:Rˣ,
          N H ⟨e.fieldRange.fixingSubgroup,InfiniteGalois.fixingSubgroup_isClosed _⟩ (i z).toAdd.val ↔
            z∈P ⊔ (Units.map (Algebra.norm R (S:=R⊗[D]F))).range
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
  let Z:=(Int.castRingHom (∀ n:ℕ+,ZMod (n:ℕ))).range.topologicalClosure
  (∀(n:ℕ+)(x:Z),x.val n=0 → ∃ y:Z,(n:ℕ) • y=x) ∧
  ∀(K:Subgroup (Multiplicative Z))[K.FiniteIndex], K=(powMonoidHom K.index : Multiplicative Z →* Multiplicative Z).range
) ∧
  (
  let Ω:=SeparableClosure ℚ
  ∀ [IsGalois ℚ Ω],
  (∀ (D F:Type)[Field D][NumberField D][Field F][NumberField F][Algebra D F]
    [FiniteDimensional D F][IsGalois D F](e:F →ₐ[ℚ] Ω),
    let H:=(e.comp (IsScalarTower.toAlgHom ℚ D F)).fieldRange.fixingSubgroup
    let J:=e.fieldRange.fixingSubgroup
    H.FiniteIndex ∧ J≤H ∧ ∃ h:(J.subgroupOf H).Normal, Nonempty ((H ⧸ J.subgroupOf H) ≃* Gal(F/D))) ∧
  ∀ (D M:Type)[Field D][NumberField D][Field M][NumberField M][Algebra D M] (e:M →ₐ[ℚ] Ω)
    (E F:IntermediateField D M), E⊔F=⊤ →
    e.fieldRange.fixingSubgroup =
      (e.comp (E.val.restrictScalars ℚ)).fieldRange.fixingSubgroup ⊓
      (e.comp (F.val.restrictScalars ℚ)).fieldRange.fixingSubgroup
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  Nonempty ((Aˣ ⧸ P M) ≃* Gal(M/D)) ∧ (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) ∧ (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1))) :=
  fun v1 v2 v3 v4 =>
    (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.G1.I2.deriveRationalProcyclicNorms v1 (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.G1.I1.deriveGlobalCompatibleNorms v2 v3 v4.1 v4.2))

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.G1

set_option maxHeartbeats 4000000 in
theorem glue : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
(let R := ∀ n:ℕ+,ZMod (n:ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  let Ω := SeparableClosure ℚ
  let A := AdeleRing (𝓞 ℚ) ℚ
  ∃ d : Gal(Ω/ℚ) →* Multiplicative Z, Continuous d ∧ Function.Surjective d ∧
  ∃ v : Aˣ →* Multiplicative Z, Function.Surjective v ∧
    (∀ x:ℚˣ,v (Units.map (algebraMap ℚ A).toMonoidHom x)=1) ∧
    ∀ H:ClosedSubgroup Gal(Ω/ℚ), H.toSubgroup.FiniteIndex →
      let F := IntermediateField.fixedField H.toSubgroup
      (v.comp (Units.map (Algebra.norm A (S:=A ⊗[ℚ] F)))).range=H.toSubgroup.map d) ∧ (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S:=ClosedSubgroup G
  let U:=fun H:S => H.toSubgroup
  let M:=fun H J:S => (U J).subgroupOf (U H)
  let T:S := ⟨⊤,isClosed_univ⟩
  letI : Module ℤ A.V := A.hV2
  let B:=fun H:S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let N:=fun (H J:S) (a:A.V) => ∃ b:B J, ∑ᶠ q:U H ⧸ M H J, A.ρ q.out.val b.val=a
  let Z:=(Int.castRingHom (∀ n:ℕ+,ZMod (n:ℕ))).range.topologicalClosure
  ∀ (d:G →* Multiplicative Z) (v:B T →+ Z), Continuous d → Function.Surjective d →
  (∀ m:ℤ,(m:Z)∈v.range) → (∀(n:ℕ+)(x:B T),(v x).val n=0 → ∃ y:B T,(n:ℕ) • v y=v x) →
  (∀(H:S)[(U H).FiniteIndex](z:Z),(∃ a:B T,N T H a ∧ v a=z) ↔ ∃ a,((U H).map d).index • v a=z) →
  (∀(H J:S)[(U H).FiniteIndex], J≤H → ∀[(M H J).Normal][Fintype (U H ⧸ M H J)][IsCyclic (U H ⧸ M H J)],
    let C:=(Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology C 0)=Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology C (-1))) →
  ∀ (H J:S)[(U H).FiniteIndex], J≤H → ∀[(M H J).Normal][Fintype (U H ⧸ M H J)][IsMulCommutative (U H ⧸ M H J)],
    let W:=AddSubgroup.closure {a:B H | N H J a}
    Nonempty ((B H ⧸ W) ≃+ Additive (U H ⧸ M H J)) ∧
    ∀ a:B H, ∃ t:U H, ∀ L:S, J≤L → L≤H → ∀[(M H L).Normal][Fintype (U H ⧸ M H L)]
      [IsMulCommutative (U H ⧸ M H L)], (t.val∈L ↔ N H L a)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  let Ω:=SeparableClosure ℚ
  let G:=Gal(Ω/ℚ)
  ∀ [IsGalois ℚ Ω], ∃ A:Rep ℤ G, letI : Module ℤ A.V:=A.hV2
    let S:=ClosedSubgroup G
    let U:=fun H:S => H.toSubgroup
    let M:=fun H J:S => (U J).subgroupOf (U H)
    let B:=fun H:S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
    let N:=fun (H J:S) (a:A.V) => ∃ b:B J, ∑ᶠ q:U H ⧸ M H J, A.ρ q.out.val b.val=a
    (∀(H J:S)[(U H).FiniteIndex], J≤H → ∀[(M H J).Normal][Fintype (U H ⧸ M H J)][IsCyclic (U H ⧸ M H J)],
      let C:=(Rep.res (U H).subtype A).quotientToInvariants (M H J)
      Nat.card (tateCohomology C 0)=Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology C (-1))) ∧
    ∀ (D:Type)[Field D][NumberField D](j:D →ₐ[ℚ] Ω),
      let R:=AdeleRing (𝓞 D) D
      let H:S:=⟨j.fieldRange.fixingSubgroup,InfiniteGalois.fixingSubgroup_isClosed _⟩
      let P:=(Units.map (algebraMap D R).toMonoidHom).range
      ∃ i:Rˣ →* Multiplicative (B H), Function.Surjective i ∧ i.ker=P ∧
        ∀ (F:Type)[Field F][NumberField F][Algebra D F][FiniteDimensional D F](e:F →ₐ[ℚ] Ω),
          (∀ x:D,e (algebraMap D F x)=j x) → ∀ z:Rˣ,
          N H ⟨e.fieldRange.fixingSubgroup,InfiniteGalois.fixingSubgroup_isClosed _⟩ (i z).toAdd.val ↔
            z∈P ⊔ (Units.map (Algebra.norm R (S:=R⊗[D]F))).range
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
  let Z:=(Int.castRingHom (∀ n:ℕ+,ZMod (n:ℕ))).range.topologicalClosure
  (∀(n:ℕ+)(x:Z),x.val n=0 → ∃ y:Z,(n:ℕ) • y=x) ∧
  ∀(K:Subgroup (Multiplicative Z))[K.FiniteIndex], K=(powMonoidHom K.index : Multiplicative Z →* Multiplicative Z).range
) ∧
  (
  let Ω:=SeparableClosure ℚ
  ∀ [IsGalois ℚ Ω],
  (∀ (D F:Type)[Field D][NumberField D][Field F][NumberField F][Algebra D F]
    [FiniteDimensional D F][IsGalois D F](e:F →ₐ[ℚ] Ω),
    let H:=(e.comp (IsScalarTower.toAlgHom ℚ D F)).fieldRange.fixingSubgroup
    let J:=e.fieldRange.fixingSubgroup
    H.FiniteIndex ∧ J≤H ∧ ∃ h:(J.subgroupOf H).Normal, Nonempty ((H ⧸ J.subgroupOf H) ≃* Gal(F/D))) ∧
  ∀ (D M:Type)[Field D][NumberField D][Field M][NumberField M][Algebra D M] (e:M →ₐ[ℚ] Ω)
    (E F:IntermediateField D M), E⊔F=⊤ →
    e.fieldRange.fixingSubgroup =
      (e.comp (E.val.restrictScalars ℚ)).fieldRange.fixingSubgroup ⊓
      (e.comp (F.val.restrictScalars ℚ)).fieldRange.fixingSubgroup
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  Nonempty ((Aˣ ⧸ P M) ≃* Gal(M/D)) ∧ (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) ∧ (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1))) :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1 h1 h2 h3 h4

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.B0

section
open NumberField IsDedekindDomain IsLocalRing
open scoped NumberField Classical

lemma lt_one_iff (x : WithZero (Multiplicative ℤ)) : x < 1 ↔ x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with rfl|h
  · simp
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, x = WithZero.exp k := ⟨WithZero.log x,(WithZero.exp_log h).symm⟩
    rw [← WithZero.exp_zero,WithZero.exp_lt_exp,WithZero.exp_le_exp]
    omega

variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

lemma val_map (x : F) : Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

lemma mem_max (z : v.adicCompletionIntegers F) :
    z ∈ maximalIdeal (v.adicCompletionIntegers F) ↔ Valued.v z.1 ≤ WithZero.exp (-1) := by
  rw [mem_maximalIdeal,mem_nonunits_iff,HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
    ← lt_one_iff]
  exact ⟨fun h => lt_of_le_of_ne z.2 h,fun h => h.ne⟩

lemma dvd_iff (a b : v.adicCompletionIntegers F) : a ∣ b ↔ Valued.v b.1 ≤ Valued.v a.1 :=
  (HeightOneSpectrum.adicCompletionIntegers.integers F v).dvd_iff_le

/-- A unit of the ring of integers has valuation one at every prime. -/
lemma val_unit (a : (𝓞 F)ˣ) : v.valuation F (a.val.val) = 1 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F a.val) ≤ 1 := v.valuation_le_one a.val
  have h2 : v.valuation F (algebraMap (𝓞 F) F a.inv) ≤ 1 := v.valuation_le_one a.inv
  have h3 : v.valuation F (algebraMap (𝓞 F) F a.val)*v.valuation F (algebraMap (𝓞 F) F a.inv)=1 := by
    rw [← map_mul,← map_mul,a.val_inv,map_one,map_one]
  change v.valuation F (algebraMap (𝓞 F) F a.val) = 1
  refine le_antisymm h1 ?_
  rw [← h3]
  exact mul_le_of_le_one_right' h2

/-- Two elements of a number field, the first of valuation one at `v`, lift to units of the completed
integers whose difference generates the maximal ideal exactly when their difference is a uniformizer. -/
lemma V_iff (x y : F) (hx : v.valuation F x = 1) :
    (let O := v.adicCompletionIntegers F
     let L := v.adicCompletion F
     ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
       maximalIdeal O=Ideal.span {(u:O)-(b:O)}) ↔ v.valuation F (x-y)=WithZero.exp (-1) := by
  let O := v.adicCompletionIntegers F
  let L := v.adicCompletion F
  change (∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
    maximalIdeal O=Ideal.span {(u:O)-(b:O)}) ↔ _
  have key : Valued.v (algebraMap F L x-algebraMap F L y)=v.valuation F (x-y) := by
    rw [← map_sub]; exact val_map F v _
  constructor
  · rintro ⟨u,b,hu,hb,hm⟩
    rw [← key,← hu,← hb]
    have e : ((u:O):L)-((b:O):L)=(((u:O)-(b:O):O):L) := rfl
    rw [e]
    apply le_antisymm
    · exact (mem_max F v _).mp (hm ▸ Ideal.subset_span rfl)
    · have obg_17 := HeightOneSpectrum.valuedAdicCompletion_surjective F v (WithZero.exp (-1))
      obtain ⟨ϖ,hϖ⟩ := obg_17
      have hmem : ϖ ∈ O := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr (by
        rw [hϖ]; exact ((lt_one_iff _).mpr le_rfl).le)
      have h1 : (⟨ϖ,hmem⟩ : O) ∈ maximalIdeal O := (mem_max F v _).mpr hϖ.le
      rw [hm,Ideal.mem_span_singleton] at h1
      have h2 := (dvd_iff F v _ _).mp h1
      rwa [hϖ] at h2
  · intro h
    rw [← key] at h
    have hx' : Valued.v (algebraMap F L x)=1 := by rw [val_map,hx]
    have hy' : Valued.v (algebraMap F L y)=1 := by
      rw [← hx']
      apply Valuation.map_eq_of_sub_lt
      rw [← Valuation.map_neg,neg_sub,h,hx']
      exact (lt_one_iff _).mpr le_rfl
    let u₀ : O := ⟨algebraMap F L x,hx'.le⟩
    let b₀ : O := ⟨algebraMap F L y,hy'.le⟩
    have iu : IsUnit u₀ := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hx'
    have ib : IsUnit b₀ := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hy'
    refine ⟨iu.unit,ib.unit,rfl,rfl,?_⟩
    ext z
    rw [mem_max,Ideal.mem_span_singleton,dvd_iff,← h]
    rfl

lemma fd (D M : Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] :
    FiniteDimensional D M := Module.Finite.of_restrictScalars_finite ℚ D M

lemma prod_fin (k : ℕ) [NeZero k] (G : ℕ → ℕ → ℂ) :
    ∏ v : ZMod k × ZMod k, G v.1.val v.2.val = ∏ v : Fin k × Fin k, G v.1 v.2 := by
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

/-- The product over the residues modulo `k` with nonzero character is the product over all pairs of
`Fin k`, and the test for an odd norm is implied by the congruence modulo `2+2i`. -/
lemma G_eq (k n : ℕ) [NeZero k] (D : ℂ → ℂ) (c : ℂ) :
    (fun z : ℂ => ∏ v ∈ Finset.univ.filter (fun v : ZMod k × ZMod k =>
        (let b : GaussianInt := ⟨v.1.val,v.2.val⟩
         let m := b.norm.natAbs
         if (⟨2,2⟩:GaussianInt) ∣ b-1 then (if Odd m then jacobiSym n m else 0) else 0) ≠ 0),
      D (z+c*(((⟨v.1.val,v.2.val⟩:GaussianInt)):ℂ))^
        (let b : GaussianInt := ⟨v.1.val,v.2.val⟩
         let m := b.norm.natAbs
         if (⟨2,2⟩:GaussianInt) ∣ b-1 then (if Odd m then jacobiSym n m else 0) else 0)) =
    fun z : ℂ => ∏ v : Fin k × Fin k, D (z+c*(((⟨v.1,v.2⟩:GaussianInt)):ℂ))^
      (if (⟨2,2⟩:GaussianInt) ∣ (⟨v.1,v.2⟩:GaussianInt)-1 then
        jacobiSym n (⟨v.1,v.2⟩:GaussianInt).norm.natAbs else 0) := by
  funext z
  refine Eq.trans (Finset.prod_filter_of_ne ?_) ?_
  · intro v _ h h0
    exact h (by rw [h0,zpow_zero])
  refine (prod_fin k (fun x y => D (z+c*(((⟨x,y⟩:GaussianInt)):ℂ))^
    (let b : GaussianInt := ⟨x,y⟩
     let m := b.norm.natAbs
     if (⟨2,2⟩:GaussianInt) ∣ b-1 then (if Odd m then jacobiSym n m else 0) else 0))).trans
    (Finset.prod_congr rfl fun v _ => ?_)
  dsimp only
  by_cases h : (⟨2,2⟩ : GaussianInt) ∣ (⟨(v.1:ℕ),(v.2:ℕ)⟩ : GaussianInt)-1
  · rw [if_pos h,if_pos h,if_pos (odd_norm h)]
  · rw [if_neg h,if_neg h]

lemma mod_four (q : GaussianInt) (hp : q.norm.natAbs.Prime) (h3 : 3 < q.norm.natAbs) :
    q.norm.natAbs%4=1 := by
  have hs : ∀ a : ℤ, a^2%4=0 ∨ a^2%4=1 := fun a => by
    rcases Int.even_or_odd' a with ⟨k,rfl|rfl⟩ <;> ring_nf <;> omega
  have hn : q.norm=q.re^2+q.im^2 := by simp [Zsqrtd.norm_def]; ring
  have ho : q.norm.natAbs%2=1 := by
    rcases hp.eq_two_or_odd with h|h <;> omega
  have h1 := hs q.re
  have h2 := hs q.im
  have h4 := sq_nonneg q.re
  have h5 := sq_nonneg q.im
  omega
end

set_option maxHeartbeats 16000000 in
theorem provider : (open _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing _root_.Set _root_.MeasureTheory in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let a := 1+3*(4*n)
  let ω : ℝ := (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹)
  let b (v : ZMod (4*n) × ZMod (4*n)) : GaussianInt := ⟨v.1.val,v.2.val⟩
  let χ (v : ZMod (4*n) × ZMod (4*n)) : ℤ :=
    let m := (b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt) ∣ b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=Complex.I*(ω:ℂ) →
  let t (j : Fin a × Fin a) : ℂ := ((j.1.val:ℂ)*M.ω₁+(j.2.val:ℂ)*M.ω₂)/(a:ℂ)
  let D (z : ℂ) := ∏ j ∈ Finset.univ.filter (fun j => t j ∉ M.lattice),
    (M.weierstrassP z-M.weierstrassP (t j))
  let G (z : ℂ) := ∏ v ∈ Finset.univ.filter (fun v => χ v≠0),
    D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → ∀ c : ℚ, c≠0 → logDeriv G 0=(c:ℂ) → ∀ B : ℕ,
  ∃ p : ℕ, p.Prime ∧ B<p ∧ 3<p ∧ p%4=1 ∧ ¬p∣2*n ∧ ∃ q : GaussianInt, q.norm.natAbs=p ∧
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r : ℕ) :=
    let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  let T:=A 1
  let V (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F) :=
    let O:=v.adicCompletionIntegers F
    let L:=v.adicCompletion F
    ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
      maximalIdeal O=Ideal.span {(u:O)-(b:O)}
  ∃ hT : NumberField T, letI:=hT;
    ∃ (w : HeightOneSpectrum (𝓞 T)) (z : 𝓞 T), z∈w.asIdeal ∧ (((z:T):Ω):ℂ)=(q:ℂ) ∧
    ∃ (a : (𝓞 T)ˣ) (b : K), @V T _ hT w a.val.val (algebraMap K T b) ∧
      ∀ r : ℕ, ∃ h : T≤A (r+1), letI : Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra;
        ∃ x : (𝓞 (A (r+1)))ˣ, Algebra.norm T x.val.val=a.val.val)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  Nonempty ((Aˣ ⧸ P M) ≃* Gal(M/D)) ∧ (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) ∧ (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1))) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.H3 := by
  intro h1 h2
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.H3
  intro P
  refine ⟨?_,?_⟩
  · intro n a ω b χ M e1 e2 ℘ t D h8 hsq h1n c hc hG B
    have hn : 0 < n := by omega
    have : NeZero (4*n) := ⟨by omega⟩
    have obg_18 := h1 n hn M e1 e2 h8 ⟨hsq,h1n⟩ c hc
      ((congrArg (fun G : ℂ → ℂ => logDeriv G 0) (G_eq (4*n) n D ((ω/(4*n):ℝ):ℂ))).trans hG) B.toNat
    obtain ⟨p,hp,hBp,-,-,-,q,hq,hT,w,z,hz,hzq,a',b',hV,hr⟩ := obg_18
    have hq0 : (q.norm.natAbs:ℤ)=q.norm := Int.natAbs_of_nonneg (GaussianInt.norm_nonneg q)
    refine ⟨q,Int.prime_iff_natAbs_prime.mpr (hq ▸ hp),by omega,hT,w,z,hz,hzq,a',b',?_,hr⟩
    exact (V_iff _ w _ _ (val_unit _ w a')).mp hV
  · intro hX
    have obg_19 := h2 (fun D N _ _ _ _ _ _ _ g hg => hX D N g hg)
    obtain ⟨hY,hZ⟩ := obg_19
    refine ⟨fun D M _ _ _ _ _ _ => have := fd D M; hY D M,?_⟩
    intro m hm v n q z hz h1 hw hq hl
    exact hZ m hm v n z h1 hw hq hl hz

set_option maxHeartbeats 16000000 in
theorem consumer : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.H3 → (open _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing _root_.Set _root_.MeasureTheory in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let a := 1+3*(4*n)
  let ω : ℝ := (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹)
  let b (v : ZMod (4*n) × ZMod (4*n)) : GaussianInt := ⟨v.1.val,v.2.val⟩
  let χ (v : ZMod (4*n) × ZMod (4*n)) : ℤ :=
    let m := (b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt) ∣ b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=Complex.I*(ω:ℂ) →
  let t (j : Fin a × Fin a) : ℂ := ((j.1.val:ℂ)*M.ω₁+(j.2.val:ℂ)*M.ω₂)/(a:ℂ)
  let D (z : ℂ) := ∏ j ∈ Finset.univ.filter (fun j => t j ∉ M.lattice),
    (M.weierstrassP z-M.weierstrassP (t j))
  let G (z : ℂ) := ∏ v ∈ Finset.univ.filter (fun v => χ v≠0),
    D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → ∀ c : ℚ, c≠0 → logDeriv G 0=(c:ℂ) → ∀ B : ℕ,
  ∃ p : ℕ, p.Prime ∧ B<p ∧ 3<p ∧ p%4=1 ∧ ¬p∣2*n ∧ ∃ q : GaussianInt, q.norm.natAbs=p ∧
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r : ℕ) :=
    let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  let T:=A 1
  let V (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F) :=
    let O:=v.adicCompletionIntegers F
    let L:=v.adicCompletion F
    ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
      maximalIdeal O=Ideal.span {(u:O)-(b:O)}
  ∃ hT : NumberField T, letI:=hT;
    ∃ (w : HeightOneSpectrum (𝓞 T)) (z : 𝓞 T), z∈w.asIdeal ∧ (((z:T):Ω):ℂ)=(q:ℂ) ∧
    ∃ (a : (𝓞 T)ˣ) (b : K), @V T _ hT w a.val.val (algebraMap K T b) ∧
      ∀ r : ℕ, ∃ h : T≤A (r+1), letI : Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra;
        ∃ x : (𝓞 (A (r+1)))ˣ, Algebra.norm T x.val.val=a.val.val)) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  Nonempty ((Aˣ ⧸ P M) ≃* Gal(M/D)) ∧ (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) ∧ (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1))) := by
  intro h
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.H3 at h
  obtain ⟨h1,h2⟩ := h
  refine ⟨?_,?_⟩
  · intro n hn a ω b χ M e1 e2 t D G h8 hsq c hc hG B
    have : NeZero (4*n) := ⟨by omega⟩
    have obg_20 := h1 n M e1 e2 h8 hsq.1 hsq.2 c hc
      ((congrArg (fun G : ℂ → ℂ => logDeriv G 0) (G_eq (4*n) n D ((ω/(4*n):ℝ):ℂ))).symm.trans hG)
      ((B+3+2*n:ℕ):ℤ)
    obtain ⟨q,hpr,hB,hT,w,z,hz,hzq,a',b',hv,hr⟩ := obg_20
    have hp := Int.prime_iff_natAbs_prime.mp hpr
    have hq0 : (q.norm.natAbs:ℤ)=q.norm := Int.natAbs_of_nonneg (GaussianInt.norm_nonneg q)
    have h3 : 3 < q.norm.natAbs := by omega
    refine ⟨q.norm.natAbs,hp,by omega,h3,mod_four q hp h3,fun hd => ?_,q,rfl,hT,w,z,hz,hzq,a',b',?_,hr⟩
    · have := Nat.le_of_dvd (by omega) hd
      omega
    · exact (V_iff _ w _ _ (val_unit _ w a')).mpr hv
  · intro hX
    have obg_21 := h2 (fun D N _ _ _ _ _ _ g hg => have := fd D N; hX D N g hg)
    obtain ⟨hY,hZ⟩ := obg_21
    refine ⟨fun D M _ _ _ _ _ _ _ => hY D M,?_⟩
    intro m hm v n A z h1 hw hq hl hz
    exact hZ m hm v n z hz h1 hw hq hl
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.B0

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.H3 :=
  fun h1 h2 h3 h4 =>
    B0.provider h1 (G1.glue h2.1 h3 h4 h2.2)

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1
