-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.lean of this repository (pull request 37158); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.lean of this repository (pull request 32570); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean of this repository (pull request 28654); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean of this repository (pull request 37164); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1
import Mathlib

/-!
The local order of a norm gives a cyclotomic obstruction for an unsplit prime-degree extension. Prime-degree layers then detect a general cyclic norm.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

Several statements of the argument are carried by one hypothesis where they are needed together; each such
hypothesis is equivalent to the conjunction of the statements it replaces, and the lemmas `provider` and
`consumer` in the `B` namespaces below prove the equivalence in both directions.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1
section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct IsMulCommutative
def H1 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (t : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 ℚ)),
    t.asIdeal.LiesOver v.asIdeal → ∀ (f : v.adicCompletion ℚ →+* t.adicCompletion E), Continuous f →
    letI : Algebra (v.adicCompletion ℚ) (t.adicCompletion E) := f.toAlgebra
    ∀ y : (t.adicCompletion E)ˣ, WithZero.log (Valued.v (Algebra.norm (v.adicCompletion ℚ) y.val)) =
      (t.asIdeal.inertiaDeg (𝓞 ℚ) : ℤ) * WithZero.log (Valued.v y.val)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1
section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct IsMulCommutative
def H2 : Prop :=
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) → (∀ (E : Type) [Field E] [NumberField E] (t : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 ℚ)),
    t.asIdeal.LiesOver v.asIdeal → ∀ (f : v.adicCompletion ℚ →+* t.adicCompletion E), Continuous f →
    letI : Algebra (v.adicCompletion ℚ) (t.adicCompletion E) := f.toAlgebra
    ∀ y : (t.adicCompletion E)ˣ, WithZero.log (Valued.v (Algebra.norm (v.adicCompletion ℚ) y.val)) =
      (t.asIdeal.inertiaDeg (𝓞 ℚ) : ℤ) * WithZero.log (Valued.v y.val)) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
  [FiniteDimensional D N] [IsAbelianGalois D N] (v:HeightOneSpectrum (𝓞 D)),
  (Module.finrank D N).Prime → (v.asIdeal.primesOver (𝓞 N)).Subsingleton →
  let A:=AdeleRing (𝓞 D) D
  ∃ z:Aˣ, z.val.1=1 ∧ (∀ w:HeightOneSpectrum (𝓞 D), w≠v → z.val.2 w=1) ∧
    z∉(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1
section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct IsMulCommutative
def H3 : Prop :=
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M) → (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y) → (∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
  [FiniteDimensional D N] [IsAbelianGalois D N] (v:HeightOneSpectrum (𝓞 D)),
  (Module.finrank D N).Prime → (v.asIdeal.primesOver (𝓞 N)).Subsingleton →
  let A:=AdeleRing (𝓞 D) D
  ∃ z:Aˣ, z.val.1=1 ∧ (∀ w:HeightOneSpectrum (𝓞 D), w≠v → z.val.2 w=1) ∧
    z∉(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open scoped NumberField TensorProduct
def H4 : Prop :=
  (
(∀ (D : Type) [Field D] [NumberField D] (p : HeightOneSpectrum (𝓞 D)), let k := p.adicCompletion D
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let S := ClosedSubgroup Gal(Ω/k)
  let U := fun H : S => H.toSubgroup
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [((U J).subgroupOf (U H)).Normal]
    [Fintype (U H ⧸ (U J).subgroupOf (U H))] [IsCyclic (U H ⧸ (U J).subgroupOf (U H))],
    let P := (Rep.res (U H).subtype A).quotientToInvariants ((U J).subgroupOf (U H))
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ (U J).subgroupOf (U H)) ∧
      Subsingleton (tateCohomology P (-1))) ∧
  (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y)
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1.G1
section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct IsMulCommutative

section
end


section
end


section
end

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1 : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.IsMulCommutative in (
  ∀ (E : Type) [Field E] [NumberField E] (t : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 ℚ)),
    t.asIdeal.LiesOver v.asIdeal → ∀ (f : v.adicCompletion ℚ →+* t.adicCompletion E), Continuous f →
    letI : Algebra (v.adicCompletion ℚ) (t.adicCompletion E) := f.toAlgebra
    ∀ y : (t.adicCompletion E)ˣ, WithZero.log (Valued.v (Algebra.norm (v.adicCompletion ℚ) y.val)) =
      (t.asIdeal.inertiaDeg (𝓞 ℚ) : ℤ) * WithZero.log (Valued.v y.val))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) → (∀ (E : Type) [Field E] [NumberField E] (t : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 ℚ)),
    t.asIdeal.LiesOver v.asIdeal → ∀ (f : v.adicCompletion ℚ →+* t.adicCompletion E), Continuous f →
    letI : Algebra (v.adicCompletion ℚ) (t.adicCompletion E) := f.toAlgebra
    ∀ y : (t.adicCompletion E)ˣ, WithZero.log (Valued.v (Algebra.norm (v.adicCompletion ℚ) y.val)) =
      (t.asIdeal.inertiaDeg (𝓞 ℚ) : ℤ) * WithZero.log (Valued.v y.val)) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
  [FiniteDimensional D N] [IsAbelianGalois D N] (v:HeightOneSpectrum (𝓞 D)),
  (Module.finrank D N).Prime → (v.asIdeal.primesOver (𝓞 N)).Subsingleton →
  let A:=AdeleRing (𝓞 D) D
  ∃ z:Aˣ, z.val.1=1 ∧ (∀ w:HeightOneSpectrum (𝓞 D), w≠v → z.val.2 w=1) ∧
    z∉(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M) → (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y) → (∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
  [FiniteDimensional D N] [IsAbelianGalois D N] (v:HeightOneSpectrum (𝓞 D)),
  (Module.finrank D N).Prime → (v.asIdeal.primesOver (𝓞 N)).Subsingleton →
  let A:=AdeleRing (𝓞 D) D
  ∃ z:Aˣ, z.val.1=1 ∧ (∀ w:HeightOneSpectrum (𝓞 D), w≠v → z.val.2 w=1) ∧
    z∉(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) → (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)) := by
  intro valuation prime induction lattice rational localIndex
  apply induction _ localIndex (prime lattice rational valuation)
  intro D N _ _ _ _ _ _ _
  exact (lattice D N).1

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1.G1

set_option maxHeartbeats 4000000 in
theorem glue : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.IsMulCommutative in (
  ∀ (E : Type) [Field E] [NumberField E] (t : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 ℚ)),
    t.asIdeal.LiesOver v.asIdeal → ∀ (f : v.adicCompletion ℚ →+* t.adicCompletion E), Continuous f →
    letI : Algebra (v.adicCompletion ℚ) (t.adicCompletion E) := f.toAlgebra
    ∀ y : (t.adicCompletion E)ˣ, WithZero.log (Valued.v (Algebra.norm (v.adicCompletion ℚ) y.val)) =
      (t.asIdeal.inertiaDeg (𝓞 ℚ) : ℤ) * WithZero.log (Valued.v y.val))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) → (∀ (E : Type) [Field E] [NumberField E] (t : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 ℚ)),
    t.asIdeal.LiesOver v.asIdeal → ∀ (f : v.adicCompletion ℚ →+* t.adicCompletion E), Continuous f →
    letI : Algebra (v.adicCompletion ℚ) (t.adicCompletion E) := f.toAlgebra
    ∀ y : (t.adicCompletion E)ˣ, WithZero.log (Valued.v (Algebra.norm (v.adicCompletion ℚ) y.val)) =
      (t.asIdeal.inertiaDeg (𝓞 ℚ) : ℤ) * WithZero.log (Valued.v y.val)) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
  [FiniteDimensional D N] [IsAbelianGalois D N] (v:HeightOneSpectrum (𝓞 D)),
  (Module.finrank D N).Prime → (v.asIdeal.primesOver (𝓞 N)).Subsingleton →
  let A:=AdeleRing (𝓞 D) D
  ∃ z:Aˣ, z.val.1=1 ∧ (∀ w:HeightOneSpectrum (𝓞 D), w≠v → z.val.2 w=1) ∧
    z∉(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M) → (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y) → (∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
  [FiniteDimensional D N] [IsAbelianGalois D N] (v:HeightOneSpectrum (𝓞 D)),
  (Module.finrank D N).Prime → (v.asIdeal.primesOver (𝓞 N)).Subsingleton →
  let A:=AdeleRing (𝓞 D) D
  ∃ z:Aˣ, z.val.1=1 ∧ (∀ w:HeightOneSpectrum (𝓞 D), w≠v → z.val.2 w=1) ∧
    z∉(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) → (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)) :=
  fun h1 h2 h3 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1 h1 h2 h3

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1.B0

lemma fd (D M : Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] :
    FiniteDimensional D M := Module.Finite.of_restrictScalars_finite ℚ D M

set_option maxHeartbeats 16000000 in
theorem provider : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) → (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
  (
(∀ (D : Type) [Field D] [NumberField D] (p : HeightOneSpectrum (𝓞 D)), let k := p.adicCompletion D
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let S := ClosedSubgroup Gal(Ω/k)
  let U := fun H : S => H.toSubgroup
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [((U J).subgroupOf (U H)).Normal]
    [Fintype (U H ⧸ (U J).subgroupOf (U H))] [IsCyclic (U H ⧸ (U J).subgroupOf (U H))],
    let P := (Rep.res (U H).subtype A).quotientToInvariants ((U J).subgroupOf (U H))
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ (U J).subgroupOf (U H)) ∧
      Subsingleton (tateCohomology P (-1))) ∧
  (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y)
))) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.H1 := by
  intro h1 h2
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.H1
  intro P
  refine ⟨?_,h2.1,h2.2⟩
  intro hY hZ D N _ _ _ _ _ _ _ v V x z hz hz1 hx hw
  have := fd D N
  exact h1 (fun D M _ _ _ _ _ _ _ => hY D M)
    (fun m hm v n z h1 hw hq hl hz => hZ m hm v n z hz h1 hw hq hl) h2.2 D N v x z hz1 hx hw hz

set_option maxHeartbeats 16000000 in
theorem consumer : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.H1 → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) → (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
  (
(∀ (D : Type) [Field D] [NumberField D] (p : HeightOneSpectrum (𝓞 D)), let k := p.adicCompletion D
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let S := ClosedSubgroup Gal(Ω/k)
  let U := fun H : S => H.toSubgroup
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [((U J).subgroupOf (U H)).Normal]
    [Fintype (U H ⧸ (U J).subgroupOf (U H))] [IsCyclic (U H ⧸ (U J).subgroupOf (U H))],
    let P := (Rep.res (U H).subtype A).quotientToInvariants ((U J).subgroupOf (U H))
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ (U J).subgroupOf (U H)) ∧
      Subsingleton (tateCohomology P (-1))) ∧
  (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y)
))) := by
  intro h
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.H1 at h
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨?_,h2,h3⟩
  intro hY hZ _ D N _ _ _ _ _ _ _ _ v A P V x z hz1 hx hw hz
  exact h1 (fun D M _ _ _ _ _ _ => have := fd D M; hY D M)
    (fun m hm v n z hz h1 hw hq hl => hZ m hm v n z h1 hw hq hl hz) D N v x z hz hz1 hx hw
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1.B0

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.H1 :=
  fun h1 h2 h3 h4 =>
    B0.provider (G1.glue h1 h2 h3) h4

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1_H1_R1
