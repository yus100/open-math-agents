import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1
import Mathlib

/-!
At a finite place, restrict a global norm class to each cyclic subextension. Cyclic detection then recovers the full local norm. A local tensor norm extends to a supported adelic norm.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

Several statements of the argument are carried by one hypothesis where they are needed together; each such
hypothesis is equivalent to the conjunction of the statements it replaces, and the lemmas `provider` and
`consumer` in the `B` namespaces below prove the equivalence in both directions.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1
section
open Set MeasureTheory
open scoped ComplexConjugate Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct IsMulCommutative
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
((∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
  let V:=v.adicCompletion D
  ∀ x:Vˣ,(∀ (E:IntermediateField D N),IsCyclic Gal(E/D) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]E))).range) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) ∧ (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y))

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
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
  m ∣ v.asIdeal.absNorm ^ n - 1) → (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
def H3 : Prop :=
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) →
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
  let V:=v.adicCompletion D
  ∀ x:Vˣ,(∀ (E:IntermediateField D N),IsCyclic Gal(E/D) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]E))).range) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v : HeightOneSpectrum (𝓞 D)),
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1.G1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative

section
end


section
end


section
end

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1 : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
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
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
  let V:=v.adicCompletion D
  ∀ x:Vˣ,(∀ (E:IntermediateField D N),IsCyclic Gal(E/D) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]E))).range) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) ∧ (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) →
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
  let V:=v.adicCompletion D
  ∀ x:Vˣ,(∀ (E:IntermediateField D N),IsCyclic Gal(E/D) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]E))).range) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v : HeightOneSpectrum (𝓞 D)),
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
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
  m ∣ v.asIdeal.absNorm ^ n - 1) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v : HeightOneSpectrum (𝓞 D)),
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val))) := fun makeCyclic detect assemble lattice rational => assemble (makeCyclic lattice rational detect.2) detect.1

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1.G1

set_option maxHeartbeats 4000000 in
theorem glue : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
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
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
  let V:=v.adicCompletion D
  ∀ x:Vˣ,(∀ (E:IntermediateField D N),IsCyclic Gal(E/D) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]E))).range) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) ∧ (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) →
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
  let V:=v.adicCompletion D
  ∀ x:Vˣ,(∀ (E:IntermediateField D N),IsCyclic Gal(E/D) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]E))).range) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v : HeightOneSpectrum (𝓞 D)),
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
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
  m ∣ v.asIdeal.absNorm ^ n - 1) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v : HeightOneSpectrum (𝓞 D)),
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val))) :=
  fun h1 h2 h3 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1 h1 h2 h3

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1.B0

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

lemma fd (D M : Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] :
    FiniteDimensional D M := Module.Finite.of_restrictScalars_finite ℚ D M

set_option maxHeartbeats 4000000 in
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
      (1-(t:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → (a^2-a)*L 1=U)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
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
  m ∣ v.asIdeal.absNorm ^ n - 1) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v : HeightOneSpectrum (𝓞 D)),
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val))) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H1 := by
  intro h1 h2
  refine ⟨?_,?_⟩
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
  · intro P hX hY D N _ _ _ _ _ _ v
    have := fd D N
    have obg_2 := h2 (fun D M _ _ _ _ _ _ _ => hX D M)
      (fun m hm v n z h1 hw hq hl hz => hY m hm v n z hz h1 hw hq hl) D N v
    obtain ⟨t,ht,f,hf,hc,hz⟩ := obg_2
    refine ⟨t,ht,f,hf,hc,fun z h1 hw => ?_⟩
    have e1 : z.val.2 v*z.inv.2 v=1 := by
      have e : (z.val*z.inv).2 v=(1:NumberField.AdeleRing (NumberField.RingOfIntegers D) D).2 v := by
        rw [z.val_inv]
      exact e
    have e2 : z.inv.2 v*z.val.2 v=1 := by
      have e : (z.inv*z.val).2 v=(1:NumberField.AdeleRing (NumberField.RingOfIntegers D) D).2 v := by
        rw [z.inv_val]
      exact e
    exact hz ⟨z.val.2 v,z.inv.2 v,e1,e2⟩ z h1 rfl hw

set_option maxHeartbeats 4000000 in
theorem consumer : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H1 → (open _root_.Set _root_.MeasureTheory in open scoped _root_.ComplexConjugate _root_.Classical in (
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
      (1-(t:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → (a^2-a)*L 1=U)) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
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
  m ∣ v.asIdeal.absNorm ^ n - 1) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v : HeightOneSpectrum (𝓞 D)),
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val))) := by
  intro h
  obtain ⟨h1,h2⟩ := h
  refine ⟨?_,?_⟩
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
  · intro hX hY D N _ _ _ _ _ _ _ v
    have obg_3 := h2 (fun D M _ _ _ _ _ _ => haveI := fd D M; hX D M)
      (fun m hm v n z hz h1 hw hq hl => hY m hm v n z h1 hw hq hl hz) D N v
    obtain ⟨t,ht,f,hf,hc,hz⟩ := obg_3
    refine ⟨t,ht,f,hf,hc,fun x z h1 hx hw => ?_⟩
    rw [←hx]
    exact hz z h1 hw
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1.B0

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H1 :=
  fun h1 h2 h3 =>
    B0.provider h1.1 (G1.glue h2 h1.2 h3)

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1
