import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1
import Mathlib

/-!
The statement is a conjunction of two lemmas that are proved separately; this step only splits it.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1_H3_R1
section
open NumberField IsDedekindDomain
open scoped TensorProduct NumberField Classical
open NumberField IsDedekindDomain
open scoped TensorProduct NumberField Classical
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
def H1 : Prop :=
  (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   let A:=AdeleRing (𝓞 D) D
   let U(S T:Finset V):=Subgroup.closure {a:Aˣ |
     (∀ w:InfinitePlace D,∃ y:w.Completion,y^p=a.val.1 w) ∧
     (∀ v∈S,∃ y:v.adicCompletion D,y^p=a.val.2 v) ∧
     ∀ v:V,v∉S∪T → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let split(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → ∀ g:Gal(E/D),
     HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv g).toRingEquiv t=t → g=1
   let unram(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 D) t.asIdeal
   ∀ S T:Finset V, (∀ v∈T,split v) → (∀ v:V,v∉S∪T → unram v) →
     U S T ≤ (Units.map (Algebra.norm A (S:=A⊗[D]E))).range
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1_H3_R1
section
open NumberField IsDedekindDomain
open scoped Classical NumberField IsMulCommutative
def H2 : Prop :=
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

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1_H3_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1.H3 :=
  fun h1 h2 =>
    ⟨h1, h2⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1_H3_R1
