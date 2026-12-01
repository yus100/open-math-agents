-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean of this repository (pull request 37130); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean of this repository (pull request 32552); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1
import Mathlib

/-!
Several statements of the argument are carried by one hypothesis where they are needed together; each such
hypothesis is equivalent to the conjunction of the statements it replaces, and the lemmas `provider` and
`consumer` in the `B` namespaces below prove the equivalence in both directions.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H3_R1
section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
def H1 : Prop :=
  (
∀ (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
  let G:=Gal(L/K)
  ∀ (S:Finset (HeightOneSpectrum (𝓞 L))) (σ:G), (∀ g:G,g∈Subgroup.zpowers σ) →
  let p (g:G):=HeightOneSpectrum.equivOfRingEquiv (NumberField.RingOfIntegers.mapAlgEquiv g).toRingEquiv
  (∀ g w,w∈S ↔ p g w∈S) →
  let U:=(S:Set (HeightOneSpectrum (𝓞 L))).unit L
  let P:=InfinitePlace L ⊕ ↥S
  ∃ (j:MulAction G P),letI:=j; letI:Fintype (MulAction.orbitRel.Quotient G P):=Fintype.ofFinite _
    (∀ g:G,∀ i:InfinitePlace L,g • (Sum.inl i:P)=Sum.inl (g • i)) ∧
    (∀ g:G,∀ s:↥S,Sum.map id Subtype.val (g • (Sum.inr s:P))=Sum.inr (p g s.val)) ∧
    ∃ n b:U→*U,(∀ x:U,((n x).val:L)=∏ g:G,g (x.val:L)) ∧ (∀ x:U,((b x).val:L)=σ (x.val:L)/(x.val:L)) ∧
    let h:=n.range.relIndex b.ker
    let k:=b.range.relIndex n.ker
    0<h ∧ 0<k ∧ h*Nat.card G=k*∏ i:MulAction.orbitRel.Quotient G P,Nat.card (MulAction.stabilizer G i.out)
) ∧
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let I:=(Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let C:=Tˣ⧸I
   let q:=QuotientGroup.mk' I
   let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   ∃ c:MulDistribMulAction G C,letI:=c; (∀ s:G,∀ z:Tˣ,s•q z=q (a s z)) ∧
   let idx(M:Type)[CommGroup M][MulDistribMulAction G M]:=
    let a(s:G):M→*M:=MulDistribMulAction.toMonoidEnd G M s
    let n:M→*M:=∏ s:G,a s
    let b:=a g / MonoidHom.id M
    (n.range.relIndex b.ker,b.range.relIndex n.ker)
   (idx C).1=P.index
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H3_R1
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
def H2 : Prop :=
  (
∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] [FiniteDimensional D M],
  let T:=AdeleRing (𝓞 D) D ⊗[D] M
  letI : Algebra M T:=Algebra.TensorProduct.rightAlgebra
  Nonempty (T≃ₐ[M]AdeleRing (𝓞 M) M)
) ∧
  (
∀(D:Type)[Field D][NumberField D](p:ℕ),p.Prime → (primitiveRoots p D).Nonempty →
   let V:=HeightOneSpectrum (𝓞 D)
   let A:=AdeleRing (𝓞 D) D
   let U(S T:Finset V):=Subgroup.closure {a:Aˣ |
     (∀ w:InfinitePlace D,∃ y:w.Completion,y^p=a.val.1 w) ∧
     (∀ v∈S,∃ y:v.adicCompletion D,y^p=a.val.2 v) ∧
     ∀ v:V,v∉S∪T → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   ∀ S T:Finset V,(∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) →
      (U S T).relIndex (J (S∪T))=p^(2*(Nat.card (InfinitePlace D)+S.card))
) ∧
  (
∀(D:Type)[Field D][NumberField D](p:ℕ),p.Prime → (primitiveRoots p D).Nonempty →
   ∀ F:Finset (HeightOneSpectrum (𝓞 D)),
     let E:=(F:Set (HeightOneSpectrum (𝓞 D))).unit D
     (powMonoidHom p:E→*E).range.index=p^(Nat.card (InfinitePlace D)+F.card)
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H3_R1.B0

set_option maxHeartbeats 16000000 in
theorem provider : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀ (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
  let G:=Gal(L/K)
  ∀ (S:Finset (HeightOneSpectrum (𝓞 L))) (σ:G), (∀ g:G,g∈Subgroup.zpowers σ) →
  let p (g:G):=HeightOneSpectrum.equivOfRingEquiv (NumberField.RingOfIntegers.mapAlgEquiv g).toRingEquiv
  (∀ g w,w∈S ↔ p g w∈S) →
  let U:=(S:Set (HeightOneSpectrum (𝓞 L))).unit L
  let P:=InfinitePlace L ⊕ ↥S
  ∃ (j:MulAction G P),letI:=j; letI:Fintype (MulAction.orbitRel.Quotient G P):=Fintype.ofFinite _
    (∀ g:G,∀ i:InfinitePlace L,g • (Sum.inl i:P)=Sum.inl (g • i)) ∧
    (∀ g:G,∀ s:↥S,Sum.map id Subtype.val (g • (Sum.inr s:P))=Sum.inr (p g s.val)) ∧
    ∃ n b:U→*U,(∀ x:U,((n x).val:L)=∏ g:G,g (x.val:L)) ∧ (∀ x:U,((b x).val:L)=σ (x.val:L)/(x.val:L)) ∧
    let h:=n.range.relIndex b.ker
    let k:=b.range.relIndex n.ker
    0<h ∧ 0<k ∧ h*Nat.card G=k*∏ i:MulAction.orbitRel.Quotient G P,Nat.card (MulAction.stabilizer G i.out)
) ∧
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let I:=(Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let C:=Tˣ⧸I
   let q:=QuotientGroup.mk' I
   let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   ∃ c:MulDistribMulAction G C,letI:=c; (∀ s:G,∀ z:Tˣ,s•q z=q (a s z)) ∧
   let idx(M:Type)[CommGroup M][MulDistribMulAction G M]:=
    let a(s:G):M→*M:=MulDistribMulAction.toMonoidEnd G M s
    let n:M→*M:=∏ s:G,a s
    let b:=a g / MonoidHom.id M
    (n.range.relIndex b.ker,b.range.relIndex n.ker)
   (idx C).1=P.index
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] [FiniteDimensional D M],
  let T:=AdeleRing (𝓞 D) D ⊗[D] M
  letI : Algebra M T:=Algebra.TensorProduct.rightAlgebra
  Nonempty (T≃ₐ[M]AdeleRing (𝓞 M) M)
) ∧
  (
∀(D:Type)[Field D][NumberField D](p:ℕ),p.Prime → (primitiveRoots p D).Nonempty →
   let V:=HeightOneSpectrum (𝓞 D)
   let A:=AdeleRing (𝓞 D) D
   let U(S T:Finset V):=Subgroup.closure {a:Aˣ |
     (∀ w:InfinitePlace D,∃ y:w.Completion,y^p=a.val.1 w) ∧
     (∀ v∈S,∃ y:v.adicCompletion D,y^p=a.val.2 v) ∧
     ∀ v:V,v∉S∪T → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   ∀ S T:Finset V,(∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) →
      (U S T).relIndex (J (S∪T))=p^(2*(Nat.card (InfinitePlace D)+S.card))
) ∧
  (
∀(D:Type)[Field D][NumberField D](p:ℕ),p.Prime → (primitiveRoots p D).Nonempty →
   ∀ F:Finset (HeightOneSpectrum (𝓞 D)),
     let E:=(F:Set (HeightOneSpectrum (𝓞 D))).unit D
     (powMonoidHom p:E→*E).range.index=p^(Nat.card (InfinitePlace D)+F.card)
))) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H3 := by
  intro h1 h2
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H3
  intro K L _ _ _ _ _ _ A T V
  refine ⟨h2.1 K L,fun p hp hr => ⟨h2.2.1 K p hp hr,h2.2.2 K p hp hr⟩,?_⟩
  intro _ σ hσ G
  exact ⟨fun S => h1.1 K L S σ hσ,h1.2 K L σ hσ⟩

set_option maxHeartbeats 16000000 in
theorem consumer : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H3 → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀ (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
  let G:=Gal(L/K)
  ∀ (S:Finset (HeightOneSpectrum (𝓞 L))) (σ:G), (∀ g:G,g∈Subgroup.zpowers σ) →
  let p (g:G):=HeightOneSpectrum.equivOfRingEquiv (NumberField.RingOfIntegers.mapAlgEquiv g).toRingEquiv
  (∀ g w,w∈S ↔ p g w∈S) →
  let U:=(S:Set (HeightOneSpectrum (𝓞 L))).unit L
  let P:=InfinitePlace L ⊕ ↥S
  ∃ (j:MulAction G P),letI:=j; letI:Fintype (MulAction.orbitRel.Quotient G P):=Fintype.ofFinite _
    (∀ g:G,∀ i:InfinitePlace L,g • (Sum.inl i:P)=Sum.inl (g • i)) ∧
    (∀ g:G,∀ s:↥S,Sum.map id Subtype.val (g • (Sum.inr s:P))=Sum.inr (p g s.val)) ∧
    ∃ n b:U→*U,(∀ x:U,((n x).val:L)=∏ g:G,g (x.val:L)) ∧ (∀ x:U,((b x).val:L)=σ (x.val:L)/(x.val:L)) ∧
    let h:=n.range.relIndex b.ker
    let k:=b.range.relIndex n.ker
    0<h ∧ 0<k ∧ h*Nat.card G=k*∏ i:MulAction.orbitRel.Quotient G P,Nat.card (MulAction.stabilizer G i.out)
) ∧
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let I:=(Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let C:=Tˣ⧸I
   let q:=QuotientGroup.mk' I
   let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   ∃ c:MulDistribMulAction G C,letI:=c; (∀ s:G,∀ z:Tˣ,s•q z=q (a s z)) ∧
   let idx(M:Type)[CommGroup M][MulDistribMulAction G M]:=
    let a(s:G):M→*M:=MulDistribMulAction.toMonoidEnd G M s
    let n:M→*M:=∏ s:G,a s
    let b:=a g / MonoidHom.id M
    (n.range.relIndex b.ker,b.range.relIndex n.ker)
   (idx C).1=P.index
))) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] [FiniteDimensional D M],
  let T:=AdeleRing (𝓞 D) D ⊗[D] M
  letI : Algebra M T:=Algebra.TensorProduct.rightAlgebra
  Nonempty (T≃ₐ[M]AdeleRing (𝓞 M) M)
) ∧
  (
∀(D:Type)[Field D][NumberField D](p:ℕ),p.Prime → (primitiveRoots p D).Nonempty →
   let V:=HeightOneSpectrum (𝓞 D)
   let A:=AdeleRing (𝓞 D) D
   let U(S T:Finset V):=Subgroup.closure {a:Aˣ |
     (∀ w:InfinitePlace D,∃ y:w.Completion,y^p=a.val.1 w) ∧
     (∀ v∈S,∃ y:v.adicCompletion D,y^p=a.val.2 v) ∧
     ∀ v:V,v∉S∪T → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   ∀ S T:Finset V,(∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) →
      (U S T).relIndex (J (S∪T))=p^(2*(Nat.card (InfinitePlace D)+S.card))
) ∧
  (
∀(D:Type)[Field D][NumberField D](p:ℕ),p.Prime → (primitiveRoots p D).Nonempty →
   ∀ F:Finset (HeightOneSpectrum (𝓞 D)),
     let E:=(F:Set (HeightOneSpectrum (𝓞 D))).unit D
     (powMonoidHom p:E→*E).range.index=p^(Nat.card (InfinitePlace D)+F.card)
))) := by
  intro h
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H3 at h
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro K L _ _ _ _ _ _ _ G S σ hσ
    exact ((h K L).2.2 σ hσ).1 S
  · intro D N _ _ _ _ _ _ _ g hg
    exact ((h D N).2.2 g hg).2
  · intro D M _ _ _ _ _ _
    exact (h D M).1
  · intro D _ _ p hp hr
    exact ((h D D).2.1 p hp hr).1
  · intro D _ _ p hp hr
    exact ((h D D).2.1 p hp hr).2
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H3_R1.B0

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H3_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H3 :=
  fun h1 h2 =>
    B0.provider h1 h2

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H3_R1
