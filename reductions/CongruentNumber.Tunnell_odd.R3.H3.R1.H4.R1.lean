import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1
import Mathlib

/-!
# Three independent inputs of the descent
The statement is a conjunction of the trace formula for the central value, the detection of
units on the first principal units, and the surjectivity of the unramified local norm on units.
They are proved separately.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1
section
open Set MeasureTheory
open scoped ComplexConjugate Classical
def H1 : Prop :=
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
      (1-(t:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → (a^2-a)*L 1=U

section
end

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
def H2 : Prop :=
  ∀ (O:Type) [CommRing O] [IsDomain O] [IsLocalRing O] (p:ℕ),p.Prime → p≠2 →
  ∀ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
    Nonempty (ResidueField O≃+*ZMod p) → (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) →
    maximalIdeal O=Ideal.span {τ} → δ τ-k*τ∈maximalIdeal O^2 → orderOf (k:ZMod p)=p-1 →
    (∃v:Oˣ,χ v≠0) → (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) →
    ∀u u₀:Oˣ,maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} → χ (u/u₀)≠0

section
end

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1
section
open NumberField IsDedekindDomain
open scoped Classical NumberField IsMulCommutative
def H3 : Prop :=
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  ∀ (v : HeightOneSpectrum (𝓞 D)) (t : HeightOneSpectrum (𝓞 N)),
    t.asIdeal.LiesOver v.asIdeal → t.asIdeal.ramificationIdx (𝓞 D) = 1 →
    let V := v.adicCompletion D
    ∀ f : V →+* t.adicCompletion N, Continuous f →
      (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) →
      letI : Algebra V (t.adicCompletion N) := f.toAlgebra
      ∀ u : (𝓞 D)ˣ, ∃ y : (t.adicCompletion N)ˣ,
        Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val

section
end

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H4 :=
  fun h1 h2 h3 => ⟨h1, h2, h3⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1
