-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean of this repository (pull request 37140); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean of this repository (pull request 32552); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1
import Mathlib

/-!
Start with a finite support for ramification and ideal classes. Auxiliary split primes separate the local powers of supported units. The principal ideles convert this separation to a subgroup equality.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

Several statements of the argument are carried by one hypothesis where they are needed together; each such
hypothesis is equivalent to the conjunction of the statements it replaces, and the lemmas `provider` and
`consumer` in the `B` namespaces below prove the equivalence in both directions.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open scoped NumberField Classical TensorProduct IsMulCommutative
def H1 : Prop :=
  (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   let split(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → ∀ g:Gal(E/D),
     HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv g).toRingEquiv t=t → g=1
   let A:=AdeleRing (𝓞 D) D
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∀ B:Finset V,∃ S T:Finset V,B⊆S ∧ (∀ v∈T,split v) ∧ Disjoint S T ∧
     T.card+1=Nat.card (InfinitePlace D)+S.card ∧ (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) ∧ j.range⊔J S=⊤ ∧ (∀ x:(S:Set V).unit D, (∀ v:T, ∃ y:v.val.adicCompletion D,y^p=(x.val.val:v.val.adicCompletion D)) →
        ∃ z:E,z^p=algebraMap D E x.val.val)
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open scoped NumberField Classical TensorProduct IsMulCommutative
def H2 : Prop :=
  (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   let A:=AdeleRing (𝓞 D) D
   let unram(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 D) t.asIdeal
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∃ B:Finset V,(∀ v:V,v∉B → unram v) ∧
     (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈B) ∧ j.range⊔J B=⊤
) ∧
  (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   ∀ S T:Finset V,Disjoint S T → T.card+1=Nat.card (InfinitePlace D)+S.card →
     (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) → (∀ x:(S:Set V).unit D, (∀ v:T, ∃ y:v.val.adicCompletion D,y^p=(x.val.val:v.val.adicCompletion D)) →
        ∃ z:E,z^p=algebraMap D E x.val.val) → (∀ u:(∀ v:T,(v.val.adicCompletionIntegers D)ˣ),∃ x:(S:Set V).unit D,∀ v:T,
      ∃ y:(v.val.adicCompletionIntegers D)ˣ, ((y.val.val:v.val.adicCompletion D)^p)*(x.val.val:v.val.adicCompletion D)=(u v).val.val)
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
def H3 : Prop :=
  ((
∀(D M:Type)[Field D][NumberField D][Field M][Algebra D M][FiniteDimensional D M][IsGalois D M][IsCyclic Gal(M/D)]
(p:ℕ),0<p→ let V:=HeightOneSpectrum (𝓞 D)
let A:=AdeleRing (𝓞 D) D
let J(F:Finset V):=Subgroup.closure {a:Aˣ|∀v:V,v∉F→ a.val.2 v∈v.adicCompletionIntegers D∧(a⁻¹).val.2 v∈v.adicCompletionIntegers D}
let j:=Units.map (algebraMap D A).toMonoidHom
∀S T:Finset V,Disjoint S T→ j.range⊔J S=⊤→ (∀u:(∀v:T,(v.val.adicCompletionIntegers D)ˣ),∃x:(S:Set V).unit D,∀v:T,
∃y:(v.val.adicCompletionIntegers D)ˣ,((y.val.val:v.val.adicCompletion D)^p)*(x.val.val:v.val.adicCompletion D)=(u v).val.val)→
(let norm (F:Type) [Field F] [Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]M))).range
(∀w:InfinitePlace D,norm w.Completion=⊤)∧(∀v∈S,norm (v.adicCompletion D)=⊤)∧
(∀v∈T,(powMonoidHom p:(v.adicCompletion D)ˣ→*(v.adicCompletion D)ˣ).range≤norm (v.adicCompletion D))∧
(∀v:V,v∉S∪T→ (Units.map (v.adicCompletionIntegers D).subtype.toMonoidHom).range≤norm (v.adicCompletion D)))→ j.range⊔(Units.map (Algebra.norm A (S:=A⊗[D]M))).range=⊤
)) ∧
((
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
[FiniteDimensional D E][IsGalois D E],
let p:=Module.finrank D E
p.Prime→ (primitiveRoots p D).Nonempty→
letI:NumberField E:=NumberField.of_module_finite D E
let V:=HeightOneSpectrum (𝓞 D)
let A:=AdeleRing (𝓞 D) D
let U(S T:Finset V):=Subgroup.closure {a:Aˣ|
(∀w:InfinitePlace D,∃y:w.Completion,y^p=a.val.1 w)∧
(∀v∈S,∃y:v.adicCompletion D,y^p=a.val.2 v)∧
∀v:V,v∉S∪T→ a.val.2 v∈v.adicCompletionIntegers D∧(a⁻¹).val.2 v∈v.adicCompletionIntegers D}
let split(v:V):=∀t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal→ ∀g:Gal(E/D),
HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv g).toRingEquiv t=t→ g=1
let unram(v:V):=∀t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal→ Algebra.IsUnramifiedAt (𝓞 D) t.asIdeal
∀S T:Finset V,(∀v∈T,split v)→ (∀v:V,v∉S∪T→ unram v)→
U S T≤(Units.map (Algebra.norm A (S:=A⊗[D]E))).range
))

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open scoped NumberField Classical TensorProduct IsMulCommutative
def H4 : Prop :=
  (
∀(D:Type)[Field D][NumberField D](p:ℕ),p.Prime → (primitiveRoots p D).Nonempty →
   let V:=HeightOneSpectrum (𝓞 D)
   ∀ S T:Finset V,(∀v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) →
    ∀x:(↑(S∪T):Set V).unit D,(∀w:InfinitePlace D,∃ y:w.Completion,y^p=(x.val.val:w.Completion)) →
    (∀v∈S,∃y:v.adicCompletion D,y^p=(x.val.val:v.adicCompletion D)) →
    ∃ M:IntermediateField D (SeparableClosure D),FiniteDimensional D M ∧ IsGalois D M ∧ IsCyclic Gal(M/D) ∧
       (∃z:M,z^p=algebraMap D M x.val.val) ∧ let norm (F:Type) [Field F] [Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]M))).range
    (∀w:InfinitePlace D,norm w.Completion=⊤) ∧ (∀v∈S,norm (v.adicCompletion D)=⊤) ∧
    (∀v∈T,(powMonoidHom p:(v.adicCompletion D)ˣ→*(v.adicCompletion D)ˣ).range≤norm (v.adicCompletion D)) ∧
    (∀v:V,v∉S∪T → (Units.map (v.adicCompletionIntegers D).subtype.toMonoidHom).range≤norm (v.adicCompletion D))
) ∧
  (
∀(D:Type)[Field D][NumberField D](p:ℕ),0<p →
   let V:=HeightOneSpectrum (𝓞 D)
   let A:=AdeleRing (𝓞 D) D
   let U(S T:Finset V):=Subgroup.closure {a:Aˣ |
     (∀ w:InfinitePlace D,∃ y:w.Completion,y^p=a.val.1 w) ∧
     (∀ v∈S,∃ y:v.adicCompletion D,y^p=a.val.2 v) ∧
     ∀ v:V,v∉S∪T → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∀ S T:Finset V,let W:=(↑(S∪T):Set V).unit D
     (J (S∪T)).comap j=W ∧ ((∀ x:W,(∀ w:InfinitePlace D,∃ y:w.Completion,y^p=(x.val.val:w.Completion)) →
       (∀ v∈S,∃ y:v.adicCompletion D,y^p=(x.val.val:v.adicCompletion D)) → ∃ y:W,y^p=x) → (U S T).comap j=(powMonoidHom p:W→*W).range.map W.subtype)
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1

section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open scoped NumberField Classical TensorProduct IsMulCommutative

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1.I4
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative




theorem deriveAuxiliarySplitPrimes : (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   let A:=AdeleRing (𝓞 D) D
   let unram(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 D) t.asIdeal
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∃ B:Finset V,(∀ v:V,v∉B → unram v) ∧
     (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈B) ∧ j.range⊔J B=⊤
) → (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)],
    let A:=AdeleRing (𝓞 D) D
    (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range=⊤ →
    Module.finrank D N=1) →
  ∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   let split(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → ∀ g:Gal(E/D),
     HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv g).toRingEquiv t=t → g=1
   ∀ B:Finset V,∃ S T:Finset V,B⊆S ∧ (∀ v∈T,split v) ∧ Disjoint S T ∧
     T.card+1=Nat.card (InfinitePlace D)+S.card ∧ let W:=(↑(S∪T):Set V).unit D
     (∀ x:W,(∀ w:InfinitePlace D,∃ y:w.Completion,y^p=(x.val.val:w.Completion)) →
       (∀ v∈S,∃ y:v.adicCompletion D,y^p=(x.val.val:v.adicCompletion D)) → ∃ y:W,y^p=x)
) → (
∀(D:Type)[Field D][NumberField D](p:ℕ),0<p →
   let V:=HeightOneSpectrum (𝓞 D)
   let A:=AdeleRing (𝓞 D) D
   let U(S T:Finset V):=Subgroup.closure {a:Aˣ |
     (∀ w:InfinitePlace D,∃ y:w.Completion,y^p=a.val.1 w) ∧
     (∀ v∈S,∃ y:v.adicCompletion D,y^p=a.val.2 v) ∧
     ∀ v:V,v∉S∪T → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∀ S T:Finset V,let W:=(↑(S∪T):Set V).unit D
     (J (S∪T)).comap j=W ∧ ((∀ x:W,(∀ w:InfinitePlace D,∃ y:w.Completion,y^p=(x.val.val:w.Completion)) →
       (∀ v∈S,∃ y:v.adicCompletion D,y^p=(x.val.val:v.adicCompletion D)) → ∃ y:W,y^p=x) → (U S T).comap j=(powMonoidHom p:W→*W).range.map W.subtype)
) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)],
    let A:=AdeleRing (𝓞 D) D
    (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range=⊤ →
    Module.finrank D N=1) →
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
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∃ S T:Finset V, (∀ v∈T,split v) ∧ (∀ v:V,v∉S∪T → unram v) ∧ Disjoint S T ∧
     T.card+1=Nat.card (InfinitePlace D)+S.card ∧ (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) ∧
     j.range⊔J (S∪T)=⊤ ∧ let E:=(↑(S∪T):Set V).unit D
     (J (S∪T)).comap j=E ∧ (U S T).comap j=(powMonoidHom p:E→*E).range.map E.subtype
))) := by
  intro seed separate principal lower
  have separate := separate lower
  intro D _ _ E _ _
  dsimp only
  intro hp hmu
  letI : NumberField E := NumberField.of_module_finite D E
  let p:=Module.finrank D E
  let V:=HeightOneSpectrum (𝓞 D)
  let A:=AdeleRing (𝓞 D) D
  let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
  let j:=Units.map (algebraMap D A).toMonoidHom
  have obg_1 := seed D E hp hmu
  obtain ⟨B,hun,hpB,hB⟩ := obg_1
  have obg_2 := separate D E hp hmu B
  obtain ⟨S,T,hBS,hspl,hd,hcard,hpow⟩ := obg_2
  have obg_3 := principal D p hp.pos S T
  obtain ⟨hs,hu⟩ := obg_3
  have inclusion:B⊆S∪T:=hBS.trans Finset.subset_union_left
  have mono:J B≤J (S∪T):=Subgroup.closure_mono fun a ha w hw=>ha w (fun h=>hw (inclusion h))
  refine ⟨S,T,hspl,fun v hv=>hun v (fun h=>hv (inclusion h)),hd,hcard,fun v hv=>hBS (hpB v hv),?_,hs,hu hpow⟩
  exact top_unique (hB ▸ (show j.range⊔J B≤j.range⊔J (S∪T) from sup_le_sup_left mono _))

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1.I4

end

section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1.I3
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative



theorem deriveLocalUnitApproximation : (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   let split(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → ∀ g:Gal(E/D),
     HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv g).toRingEquiv t=t → g=1
   let A:=AdeleRing (𝓞 D) D
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∀ B:Finset V,∃ S T:Finset V,B⊆S ∧ (∀ v∈T,split v) ∧ Disjoint S T ∧
     T.card+1=Nat.card (InfinitePlace D)+S.card ∧ (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) ∧ j.range⊔J S=⊤ ∧ (∀ u:(∀ v:T,(v.val.adicCompletionIntegers D)ˣ),∃ x:(S:Set V).unit D,∀ v:T,
      ∃ y:(v.val.adicCompletionIntegers D)ˣ, ((y.val.val:v.val.adicCompletion D)^p)*(x.val.val:v.val.adicCompletion D)=(u v).val.val)
) → (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)],
    let A:=AdeleRing (𝓞 D) D
    (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range=⊤ →
    Module.finrank D N=1) →
  ∀(D:Type)[Field D][NumberField D](p:ℕ),p.Prime → (primitiveRoots p D).Nonempty →
   let V:=HeightOneSpectrum (𝓞 D)
   let A:=AdeleRing (𝓞 D) D
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∀ S T:Finset V,Disjoint S T → ((∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) ∧ j.range⊔J S=⊤) → (∀ u:(∀ v:T,(v.val.adicCompletionIntegers D)ˣ),∃ x:(S:Set V).unit D,∀ v:T,
      ∃ y:(v.val.adicCompletionIntegers D)ˣ, ((y.val.val:v.val.adicCompletion D)^p)*(x.val.val:v.val.adicCompletion D)=(u v).val.val) →
     let W:=(↑(S∪T):Set V).unit D
     (∀ x:W,(∀ w:InfinitePlace D,∃ y:w.Completion,y^p=(x.val.val:w.Completion)) →
       (∀ v∈S,∃ y:v.adicCompletion D,y^p=(x.val.val:v.adicCompletion D)) → ∃ y:W,y^p=x)
) → (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)],
    let A:=AdeleRing (𝓞 D) D
    (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range=⊤ →
    Module.finrank D N=1) →
  ∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   let split(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → ∀ g:Gal(E/D),
     HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv g).toRingEquiv t=t → g=1
   ∀ B:Finset V,∃ S T:Finset V,B⊆S ∧ (∀ v∈T,split v) ∧ Disjoint S T ∧
     T.card+1=Nat.card (InfinitePlace D)+S.card ∧ let W:=(↑(S∪T):Set V).unit D
     (∀ x:W,(∀ w:InfinitePlace D,∃ y:w.Completion,y^p=(x.val.val:w.Completion)) →
       (∀ v∈S,∃ y:v.adicCompletion D,y^p=(x.val.val:v.adicCompletion D)) → ∃ y:W,y^p=x)
) := by
  intro choose detect lower
  have detect := detect lower
  intro D _ _ E _ _
  dsimp only
  intro hp hmu B
  have obg_4 := choose D E hp hmu B
  obtain ⟨S,T,hBS,split,hd,hc,hs,hJ,sur⟩ := obg_4
  exact ⟨S,T,hBS,split,hd,hc,detect D (Module.finrank D E) hp hmu S T hd ⟨hs,hJ⟩ sur⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1.I3

end

section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1.I2
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative



theorem deriveCyclicRadicalLocalization : (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   let split(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → ∀ g:Gal(E/D),
     HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv g).toRingEquiv t=t → g=1
   let A:=AdeleRing (𝓞 D) D
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∀ B:Finset V,∃ S T:Finset V,B⊆S ∧ (∀ v∈T,split v) ∧ Disjoint S T ∧
     T.card+1=Nat.card (InfinitePlace D)+S.card ∧ (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) ∧ j.range⊔J S=⊤ ∧ (∀ x:(S:Set V).unit D, (∀ v:T, ∃ y:v.val.adicCompletion D,y^p=(x.val.val:v.val.adicCompletion D)) →
        ∃ z:E,z^p=algebraMap D E x.val.val)
) → (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   ∀ S T:Finset V,Disjoint S T → T.card+1=Nat.card (InfinitePlace D)+S.card →
     (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) → (∀ x:(S:Set V).unit D, (∀ v:T, ∃ y:v.val.adicCompletion D,y^p=(x.val.val:v.val.adicCompletion D)) →
        ∃ z:E,z^p=algebraMap D E x.val.val) → (∀ u:(∀ v:T,(v.val.adicCompletionIntegers D)ˣ),∃ x:(S:Set V).unit D,∀ v:T,
      ∃ y:(v.val.adicCompletionIntegers D)ˣ, ((y.val.val:v.val.adicCompletion D)^p)*(x.val.val:v.val.adicCompletion D)=(u v).val.val)
) → (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   let split(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → ∀ g:Gal(E/D),
     HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv g).toRingEquiv t=t → g=1
   let A:=AdeleRing (𝓞 D) D
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∀ B:Finset V,∃ S T:Finset V,B⊆S ∧ (∀ v∈T,split v) ∧ Disjoint S T ∧
     T.card+1=Nat.card (InfinitePlace D)+S.card ∧ (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) ∧ j.range⊔J S=⊤ ∧ (∀ u:(∀ v:T,(v.val.adicCompletionIntegers D)ˣ),∃ x:(S:Set V).unit D,∀ v:T,
      ∃ y:(v.val.adicCompletionIntegers D)ˣ, ((y.val.val:v.val.adicCompletion D)^p)*(x.val.val:v.val.adicCompletion D)=(u v).val.val)
) := by
  intro select count D _ _ E _ _
  dsimp only
  intro hp hmu B
  have obg_5 := select D E hp hmu B
  obtain ⟨S,T,bs,split,disj,card,prime,classes,roots⟩ := obg_5
  exact ⟨S,T,bs,split,disj,card,prime,classes,count D E hp hmu S T disj card prime roots⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1.I2

end

section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open scoped NumberField TensorProduct Classical

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1.I1
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical



theorem deriveKummerLocalRootDetection : (
∀(D:Type)[Field D][NumberField D](p:ℕ),p.Prime → (primitiveRoots p D).Nonempty →
   let V:=HeightOneSpectrum (𝓞 D)
   ∀ S T:Finset V,(∀v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) →
    ∀x:(↑(S∪T):Set V).unit D,(∀w:InfinitePlace D,∃ y:w.Completion,y^p=(x.val.val:w.Completion)) →
    (∀v∈S,∃y:v.adicCompletion D,y^p=(x.val.val:v.adicCompletion D)) →
    ∃ M:IntermediateField D (SeparableClosure D),FiniteDimensional D M ∧ IsGalois D M ∧ IsCyclic Gal(M/D) ∧
       (∃z:M,z^p=algebraMap D M x.val.val) ∧ let norm (F:Type) [Field F] [Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]M))).range
    (∀w:InfinitePlace D,norm w.Completion=⊤) ∧ (∀v∈S,norm (v.adicCompletion D)=⊤) ∧
    (∀v∈T,(powMonoidHom p:(v.adicCompletion D)ˣ→*(v.adicCompletion D)ˣ).range≤norm (v.adicCompletion D)) ∧
    (∀v:V,v∉S∪T → (Units.map (v.adicCompletionIntegers D).subtype.toMonoidHom).range≤norm (v.adicCompletion D))
) → (
∀(D M:Type)[Field D][NumberField D][Field M][Algebra D M][FiniteDimensional D M][IsGalois D M][IsCyclic Gal(M/D)]
    (p:ℕ),0<p → let V:=HeightOneSpectrum (𝓞 D)
    let A:=AdeleRing (𝓞 D) D
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
    ∀S T:Finset V,Disjoint S T → j.range⊔J S=⊤ → (∀ u:(∀ v:T,(v.val.adicCompletionIntegers D)ˣ),∃ x:(S:Set V).unit D,∀ v:T,
      ∃ y:(v.val.adicCompletionIntegers D)ˣ, ((y.val.val:v.val.adicCompletion D)^p)*(x.val.val:v.val.adicCompletion D)=(u v).val.val) →
    (let norm (F:Type) [Field F] [Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]M))).range
    (∀w:InfinitePlace D,norm w.Completion=⊤) ∧ (∀v∈S,norm (v.adicCompletion D)=⊤) ∧
    (∀v∈T,(powMonoidHom p:(v.adicCompletion D)ˣ→*(v.adicCompletion D)ˣ).range≤norm (v.adicCompletion D)) ∧
    (∀v:V,v∉S∪T → (Units.map (v.adicCompletionIntegers D).subtype.toMonoidHom).range≤norm (v.adicCompletion D))) → j.range⊔(Units.map (Algebra.norm A (S:=A⊗[D]M))).range=⊤
) → (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)],
    let A:=AdeleRing (𝓞 D) D
    (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range=⊤ →
    Module.finrank D N=1) →
  ∀(D:Type)[Field D][NumberField D](p:ℕ),p.Prime → (primitiveRoots p D).Nonempty →
   let V:=HeightOneSpectrum (𝓞 D)
   let A:=AdeleRing (𝓞 D) D
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∀ S T:Finset V,Disjoint S T → ((∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) ∧ j.range⊔J S=⊤) → (∀ u:(∀ v:T,(v.val.adicCompletionIntegers D)ˣ),∃ x:(S:Set V).unit D,∀ v:T,
      ∃ y:(v.val.adicCompletionIntegers D)ˣ, ((y.val.val:v.val.adicCompletion D)^p)*(x.val.val:v.val.adicCompletion D)=(u v).val.val) →
     let W:=(↑(S∪T):Set V).unit D
     (∀ x:W,(∀ w:InfinitePlace D,∃ y:w.Completion,y^p=(x.val.val:w.Completion)) →
       (∀ v∈S,∃ y:v.adicCompletion D,y^p=(x.val.val:v.adicCompletion D)) → ∃ y:W,y^p=x)
) := by
  intro build norms lower D _ _ p hp hmu
  dsimp only
  intro S T disj hS approx x hi hf
  have obg_6 := build D p hp hmu S T hS.1 x hi hf
  obtain ⟨M,dim,gal,cyc,⟨z,hz⟩,loc⟩ := obg_6
  letI := dim
  letI := gal
  letI := cyc
  letI : NumberField M:=NumberField.of_module_finite D M
  have one:=lower D M (norms D M p hp.pos S T disj hS.2 approx loc)
  have obg_7 := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp one).surjective z
  obtain ⟨y,hy⟩ := obg_7
  have pow:y^p=x.val.val:=(algebraMap D M).injective (by rw [map_pow,hy,hz])
  have nz:y≠0:=by rintro rfl;rw [zero_pow hp.ne_zero] at pow;exact x.val.ne_zero pow.symm
  let u:=Units.mk0 y nz
  have hu:u^p=x.val:=Units.ext pow
  have mem:u∈((S∪T:Finset (HeightOneSpectrum (𝓞 D))):Set (HeightOneSpectrum (𝓞 D))).unit D:=by
    have powmem:u^p∈((S∪T:Finset (HeightOneSpectrum (𝓞 D))):Set (HeightOneSpectrum (𝓞 D))).unit D:=hu ▸ x.property
    intro v hv
    have h:=powmem v hv
    change v.valuation D ((u.val:D)^p)=1 at h
    rw [map_pow] at h
    exact (pow_eq_one_iff_left hp.ne_zero).mp h
  exact ⟨⟨u,mem⟩,Subtype.ext hu⟩
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1.I1

end

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1
section
set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1 : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   let split(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → ∀ g:Gal(E/D),
     HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv g).toRingEquiv t=t → g=1
   let A:=AdeleRing (𝓞 D) D
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∀ B:Finset V,∃ S T:Finset V,B⊆S ∧ (∀ v∈T,split v) ∧ Disjoint S T ∧
     T.card+1=Nat.card (InfinitePlace D)+S.card ∧ (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) ∧ j.range⊔J S=⊤ ∧ (∀ x:(S:Set V).unit D, (∀ v:T, ∃ y:v.val.adicCompletion D,y^p=(x.val.val:v.val.adicCompletion D)) →
        ∃ z:E,z^p=algebraMap D E x.val.val)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   let A:=AdeleRing (𝓞 D) D
   let unram(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 D) t.asIdeal
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∃ B:Finset V,(∀ v:V,v∉B → unram v) ∧
     (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈B) ∧ j.range⊔J B=⊤
) ∧
  (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   ∀ S T:Finset V,Disjoint S T → T.card+1=Nat.card (InfinitePlace D)+S.card →
     (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) → (∀ x:(S:Set V).unit D, (∀ v:T, ∃ y:v.val.adicCompletion D,y^p=(x.val.val:v.val.adicCompletion D)) →
        ∃ z:E,z^p=algebraMap D E x.val.val) → (∀ u:(∀ v:T,(v.val.adicCompletionIntegers D)ˣ),∃ x:(S:Set V).unit D,∀ v:T,
      ∃ y:(v.val.adicCompletionIntegers D)ˣ, ((y.val.val:v.val.adicCompletion D)^p)*(x.val.val:v.val.adicCompletion D)=(u v).val.val)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
∀(D M:Type)[Field D][NumberField D][Field M][Algebra D M][FiniteDimensional D M][IsGalois D M][IsCyclic Gal(M/D)]
    (p:ℕ),0<p → let V:=HeightOneSpectrum (𝓞 D)
    let A:=AdeleRing (𝓞 D) D
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
    ∀S T:Finset V,Disjoint S T → j.range⊔J S=⊤ → (∀ u:(∀ v:T,(v.val.adicCompletionIntegers D)ˣ),∃ x:(S:Set V).unit D,∀ v:T,
      ∃ y:(v.val.adicCompletionIntegers D)ˣ, ((y.val.val:v.val.adicCompletion D)^p)*(x.val.val:v.val.adicCompletion D)=(u v).val.val) →
    (let norm (F:Type) [Field F] [Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]M))).range
    (∀w:InfinitePlace D,norm w.Completion=⊤) ∧ (∀v∈S,norm (v.adicCompletion D)=⊤) ∧
    (∀v∈T,(powMonoidHom p:(v.adicCompletion D)ˣ→*(v.adicCompletion D)ˣ).range≤norm (v.adicCompletion D)) ∧
    (∀v:V,v∉S∪T → (Units.map (v.adicCompletionIntegers D).subtype.toMonoidHom).range≤norm (v.adicCompletion D))) → j.range⊔(Units.map (Algebra.norm A (S:=A⊗[D]M))).range=⊤
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
∀(D:Type)[Field D][NumberField D](p:ℕ),p.Prime → (primitiveRoots p D).Nonempty →
   let V:=HeightOneSpectrum (𝓞 D)
   ∀ S T:Finset V,(∀v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) →
    ∀x:(↑(S∪T):Set V).unit D,(∀w:InfinitePlace D,∃ y:w.Completion,y^p=(x.val.val:w.Completion)) →
    (∀v∈S,∃y:v.adicCompletion D,y^p=(x.val.val:v.adicCompletion D)) →
    ∃ M:IntermediateField D (SeparableClosure D),FiniteDimensional D M ∧ IsGalois D M ∧ IsCyclic Gal(M/D) ∧
       (∃z:M,z^p=algebraMap D M x.val.val) ∧ let norm (F:Type) [Field F] [Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]M))).range
    (∀w:InfinitePlace D,norm w.Completion=⊤) ∧ (∀v∈S,norm (v.adicCompletion D)=⊤) ∧
    (∀v∈T,(powMonoidHom p:(v.adicCompletion D)ˣ→*(v.adicCompletion D)ˣ).range≤norm (v.adicCompletion D)) ∧
    (∀v:V,v∉S∪T → (Units.map (v.adicCompletionIntegers D).subtype.toMonoidHom).range≤norm (v.adicCompletion D))
) ∧
  (
∀(D:Type)[Field D][NumberField D](p:ℕ),0<p →
   let V:=HeightOneSpectrum (𝓞 D)
   let A:=AdeleRing (𝓞 D) D
   let U(S T:Finset V):=Subgroup.closure {a:Aˣ |
     (∀ w:InfinitePlace D,∃ y:w.Completion,y^p=a.val.1 w) ∧
     (∀ v∈S,∃ y:v.adicCompletion D,y^p=a.val.2 v) ∧
     ∀ v:V,v∉S∪T → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∀ S T:Finset V,let W:=(↑(S∪T):Set V).unit D
     (J (S∪T)).comap j=W ∧ ((∀ x:W,(∀ w:InfinitePlace D,∃ y:w.Completion,y^p=(x.val.val:w.Completion)) →
       (∀ v∈S,∃ y:v.adicCompletion D,y^p=(x.val.val:v.adicCompletion D)) → ∃ y:W,y^p=x) → (U S T).comap j=(powMonoidHom p:W→*W).range.map W.subtype)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)],
    let A:=AdeleRing (𝓞 D) D
    (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range=⊤ →
    Module.finrank D N=1) →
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
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∃ S T:Finset V, (∀ v∈T,split v) ∧ (∀ v:V,v∉S∪T → unram v) ∧ Disjoint S T ∧
     T.card+1=Nat.card (InfinitePlace D)+S.card ∧ (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) ∧
     j.range⊔J (S∪T)=⊤ ∧ let E:=(↑(S∪T):Set V).unit D
     (J (S∪T)).comap j=E ∧ (U S T).comap j=(powMonoidHom p:E→*E).range.map E.subtype
))) :=
  fun v1 v2 v3 v4 =>
    (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1.I4.deriveAuxiliarySplitPrimes v2.1 (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1.I3.deriveLocalUnitApproximation (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1.I2.deriveCyclicRadicalLocalization v1 v2.2) (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1.I1.deriveKummerLocalRootDetection v4.1 v3)) v4.2)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1

set_option maxHeartbeats 4000000 in
theorem glue : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   let split(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → ∀ g:Gal(E/D),
     HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv g).toRingEquiv t=t → g=1
   let A:=AdeleRing (𝓞 D) D
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∀ B:Finset V,∃ S T:Finset V,B⊆S ∧ (∀ v∈T,split v) ∧ Disjoint S T ∧
     T.card+1=Nat.card (InfinitePlace D)+S.card ∧ (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) ∧ j.range⊔J S=⊤ ∧ (∀ x:(S:Set V).unit D, (∀ v:T, ∃ y:v.val.adicCompletion D,y^p=(x.val.val:v.val.adicCompletion D)) →
        ∃ z:E,z^p=algebraMap D E x.val.val)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   let A:=AdeleRing (𝓞 D) D
   let unram(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 D) t.asIdeal
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∃ B:Finset V,(∀ v:V,v∉B → unram v) ∧
     (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈B) ∧ j.range⊔J B=⊤
) ∧
  (
∀(D:Type)[Field D][NumberField D](E:IntermediateField D (SeparableClosure D))
   [FiniteDimensional D E][IsGalois D E],
   let p:=Module.finrank D E
   p.Prime → (primitiveRoots p D).Nonempty →
   letI:NumberField E:=NumberField.of_module_finite D E
   let V:=HeightOneSpectrum (𝓞 D)
   ∀ S T:Finset V,Disjoint S T → T.card+1=Nat.card (InfinitePlace D)+S.card →
     (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) → (∀ x:(S:Set V).unit D, (∀ v:T, ∃ y:v.val.adicCompletion D,y^p=(x.val.val:v.val.adicCompletion D)) →
        ∃ z:E,z^p=algebraMap D E x.val.val) → (∀ u:(∀ v:T,(v.val.adicCompletionIntegers D)ˣ),∃ x:(S:Set V).unit D,∀ v:T,
      ∃ y:(v.val.adicCompletionIntegers D)ˣ, ((y.val.val:v.val.adicCompletion D)^p)*(x.val.val:v.val.adicCompletion D)=(u v).val.val)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
∀(D M:Type)[Field D][NumberField D][Field M][Algebra D M][FiniteDimensional D M][IsGalois D M][IsCyclic Gal(M/D)]
    (p:ℕ),0<p → let V:=HeightOneSpectrum (𝓞 D)
    let A:=AdeleRing (𝓞 D) D
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
    ∀S T:Finset V,Disjoint S T → j.range⊔J S=⊤ → (∀ u:(∀ v:T,(v.val.adicCompletionIntegers D)ˣ),∃ x:(S:Set V).unit D,∀ v:T,
      ∃ y:(v.val.adicCompletionIntegers D)ˣ, ((y.val.val:v.val.adicCompletion D)^p)*(x.val.val:v.val.adicCompletion D)=(u v).val.val) →
    (let norm (F:Type) [Field F] [Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]M))).range
    (∀w:InfinitePlace D,norm w.Completion=⊤) ∧ (∀v∈S,norm (v.adicCompletion D)=⊤) ∧
    (∀v∈T,(powMonoidHom p:(v.adicCompletion D)ˣ→*(v.adicCompletion D)ˣ).range≤norm (v.adicCompletion D)) ∧
    (∀v:V,v∉S∪T → (Units.map (v.adicCompletionIntegers D).subtype.toMonoidHom).range≤norm (v.adicCompletion D))) → j.range⊔(Units.map (Algebra.norm A (S:=A⊗[D]M))).range=⊤
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (
∀(D:Type)[Field D][NumberField D](p:ℕ),p.Prime → (primitiveRoots p D).Nonempty →
   let V:=HeightOneSpectrum (𝓞 D)
   ∀ S T:Finset V,(∀v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) →
    ∀x:(↑(S∪T):Set V).unit D,(∀w:InfinitePlace D,∃ y:w.Completion,y^p=(x.val.val:w.Completion)) →
    (∀v∈S,∃y:v.adicCompletion D,y^p=(x.val.val:v.adicCompletion D)) →
    ∃ M:IntermediateField D (SeparableClosure D),FiniteDimensional D M ∧ IsGalois D M ∧ IsCyclic Gal(M/D) ∧
       (∃z:M,z^p=algebraMap D M x.val.val) ∧ let norm (F:Type) [Field F] [Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]M))).range
    (∀w:InfinitePlace D,norm w.Completion=⊤) ∧ (∀v∈S,norm (v.adicCompletion D)=⊤) ∧
    (∀v∈T,(powMonoidHom p:(v.adicCompletion D)ˣ→*(v.adicCompletion D)ˣ).range≤norm (v.adicCompletion D)) ∧
    (∀v:V,v∉S∪T → (Units.map (v.adicCompletionIntegers D).subtype.toMonoidHom).range≤norm (v.adicCompletion D))
) ∧
  (
∀(D:Type)[Field D][NumberField D](p:ℕ),0<p →
   let V:=HeightOneSpectrum (𝓞 D)
   let A:=AdeleRing (𝓞 D) D
   let U(S T:Finset V):=Subgroup.closure {a:Aˣ |
     (∀ w:InfinitePlace D,∃ y:w.Completion,y^p=a.val.1 w) ∧
     (∀ v∈S,∃ y:v.adicCompletion D,y^p=a.val.2 v) ∧
     ∀ v:V,v∉S∪T → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∀ S T:Finset V,let W:=(↑(S∪T):Set V).unit D
     (J (S∪T)).comap j=W ∧ ((∀ x:W,(∀ w:InfinitePlace D,∃ y:w.Completion,y^p=(x.val.val:w.Completion)) →
       (∀ v∈S,∃ y:v.adicCompletion D,y^p=(x.val.val:v.adicCompletion D)) → ∃ y:W,y^p=x) → (U S T).comap j=(powMonoidHom p:W→*W).range.map W.subtype)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)],
    let A:=AdeleRing (𝓞 D) D
    (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range=⊤ →
    Module.finrank D N=1) →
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
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∃ S T:Finset V, (∀ v∈T,split v) ∧ (∀ v:V,v∉S∪T → unram v) ∧ Disjoint S T ∧
     T.card+1=Nat.card (InfinitePlace D)+S.card ∧ (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) ∧
     j.range⊔J (S∪T)=⊤ ∧ let E:=(↑(S∪T):Set V).unit D
     (J (S∪T)).comap j=E ∧ (U S T).comap j=(powMonoidHom p:E→*E).range.map E.subtype
))) :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1 h1 h2 h3 h4

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.B0

set_option maxHeartbeats 16000000 in
theorem provider : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)],
    let A:=AdeleRing (𝓞 D) D
    (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range=⊤ →
    Module.finrank D N=1) →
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
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∃ S T:Finset V, (∀ v∈T,split v) ∧ (∀ v:V,v∉S∪T → unram v) ∧ Disjoint S T ∧
     T.card+1=Nat.card (InfinitePlace D)+S.card ∧ (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) ∧
     j.range⊔J (S∪T)=⊤ ∧ let E:=(↑(S∪T):Set V).unit D
     (J (S∪T)).comap j=E ∧ (U S T).comap j=(powMonoidHom p:E→*E).range.map E.subtype
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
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
))) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H4 := by
  intro h1 h2
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H4
  intro D _ _ E _ _ p hp hr V A U split unram
  exact ⟨fun hX => h1 hX D E hp hr,h2 D E hp hr⟩

set_option maxHeartbeats 16000000 in
theorem consumer : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H4 → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)],
    let A:=AdeleRing (𝓞 D) D
    (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range=⊤ →
    Module.finrank D N=1) →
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
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∃ S T:Finset V, (∀ v∈T,split v) ∧ (∀ v:V,v∉S∪T → unram v) ∧ Disjoint S T ∧
     T.card+1=Nat.card (InfinitePlace D)+S.card ∧ (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) ∧
     j.range⊔J (S∪T)=⊤ ∧ let E:=(↑(S∪T):Set V).unit D
     (J (S∪T)).comap j=E ∧ (U S T).comap j=(powMonoidHom p:E→*E).range.map E.subtype
))) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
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
))) := by
  intro h
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H4 at h
  exact ⟨fun hX D _ _ E _ _ hp hr => (h D E hp hr).1 hX,
    fun D _ _ E _ _ hp hr => (h D E hp hr).2⟩
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1.B0

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H4 :=
  fun h1 h2 h3 h4 =>
    B0.provider (G1.glue h1 h2 h3.1 h4) h3.2

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H4_R1
