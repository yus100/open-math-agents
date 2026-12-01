-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.R1.lean of this repository (pull request 44334); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean of this repository (pull request 37130); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean of this repository (pull request 8498); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1
import Mathlib

/-!
The norm quotient of the restricted local product is the product of its unrestricted norm indices. Each such local index is its place stabilizer order.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

Several statements of the argument are carried by one hypothesis where they are needed together; each such
hypothesis is equivalent to the conjunction of the statements it replaces, and the lemmas `provider` and
`consumer` in the `B` namespaces below prove the equivalence in both directions.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1
section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
def H1 : Prop :=
  ((
∀ (G U J C:Type)[Group G][Fintype G][CommGroup U][CommGroup J][CommGroup C]
    [MulDistribMulAction G U][MulDistribMulAction G J][MulDistribMulAction G C]
    (g:G), (∀ s,s∈Subgroup.zpowers g) → ∀ (i:U→*J)(j:J→*C),
    (∀ s:G,∀ x:U,i (s•x)=s•i x) → (∀ s:G,∀ x:J,j (s•x)=s•j x) →
    Function.Injective i → Function.Surjective j → i.range=j.ker →
    let idx(M:Type)[CommGroup M][MulDistribMulAction G M]:=
    let a(s:G):M→*M:=MulDistribMulAction.toMonoidEnd G M s
    let n:M→*M:=∏ s:G,a s
    let b:=a g / MonoidHom.id M
    (n.range.relIndex b.ker,b.range.relIndex n.ker)
    let u:=idx U
    let v:=idx J
    let w:=idx C
    0<u.1 → 0<u.2 → 0<v.1 → 0<v.2 → 0<w.1 ∧ 0<w.2 ∧ v.1*u.2*w.2=v.2*u.1*w.1
)) ∧
((
∀(F:Type)[Field F][ValuativeRel F][TopologicalSpace F][IsNonarchimedeanLocalField F]
   (Y:Type)[Field Y][Algebra F Y][FiniteDimensional F Y][IsGalois F Y][IsCyclic Gal(Y/F)],
   (Units.map (Algebra.norm F (S:=Y))).range.index=Module.finrank F Y
))

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1
section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open scoped IsMulCommutative
def H2 : Prop :=
  ((
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let F(v:V):=v.adicCompletion D
   let o(B:Type)[CommRing B][Algebra D B](v:V)(e:B→F v)(x:B⊗[D]N):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:F v→+*w.adicCompletion N)(f:B⊗[D]N→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:B,∀b:N,f (a ⊗ₜ[D] b)=m (e a)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(B:Type)[CommRing B][Algebra D B](s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=B) (A₁:=B)) s).toMulEquiv
   let t(v:V)(x:(F v⊗[D]N)ˣ):=o (F v) v id x.val ∧ o (F v) v id x.inv
   let n(v:V)(x:(F v⊗[D]N)ˣ):=∏s:G,a (F v) s x
   let b(v:V)(x:(F v⊗[D]N)ˣ):=a (F v) g x/x
   ∀v:V,(∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   ∀x:(F v⊗[D]N)ˣ,t v x →
    (b v x=1 → ∃y,t v y ∧ n v y=x) ∧ (n v x=1 → ∃y,t v y ∧ b v y=x)
)) ∧
(∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  ∀ (v : HeightOneSpectrum (𝓞 D)) (t : HeightOneSpectrum (𝓞 N)),
    t.asIdeal.LiesOver v.asIdeal → t.asIdeal.ramificationIdx (𝓞 D) = 1 →
    let V := v.adicCompletion D
    ∀ f : V →+* t.adicCompletion N, Continuous f →
      (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) →
      letI : Algebra V (t.adicCompletion N) := f.toAlgebra
      ∀ u : (𝓞 D)ˣ, ∃ y : (t.adicCompletion N)ˣ,
        Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1
section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
def H3 : Prop :=
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let F(v:V):=v.adicCompletion D
   let o(B:Type)[CommRing B][Algebra D B](v:V)(e:B→F v)(x:B⊗[D]N):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:F v→+*w.adicCompletion N)(f:B⊗[D]N→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:B,∀b:N,f (a ⊗ₜ[D] b)=m (e a)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(B:Type)[CommRing B][Algebra D B](s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=B) (A₁:=B)) s).toMulEquiv
   let t(v:V)(x:(F v⊗[D]N)ˣ):=o (F v) v id x.val ∧ o (F v) v id x.inv
   let n(v:V)(x:(F v⊗[D]N)ˣ):=∏s:G,a (F v) s x
   let b(v:V)(x:(F v⊗[D]N)ˣ):=a (F v) g x/x
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let d(P:Type)[Field P][Algebra D P]:=(Units.map (Algebra.norm P (S:=P⊗[D]N))).range.index
   ∀(R:Finset V)(J:Subgroup Tˣ),(∀v:V,v∉R → ∀x:(F v⊗[D]N)ˣ,t v x →
    (b v x=1 → ∃y,t v y ∧ n v y=x) ∧ (n v x=1 → ∃y,t v y ∧ b v y=x)) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o A v (fun a=>a.2 v) x.val ∧ o A v (fun a=>a.2 v) x.inv) →
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a A s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let t:=b g / MonoidHom.id J
   t.range.relIndex n.ker=1 ∧ n.range.relIndex t.ker=(∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (F v.val)
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1
section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
def H4 : Prop :=
  (
(∀(F:Type)[Field F][ValuativeRel F][TopologicalSpace F][IsNonarchimedeanLocalField F]
   (Y:Type)[Field Y][Algebra F Y][FiniteDimensional F Y][IsGalois F Y][IsCyclic Gal(Y/F)],
   (Units.map (Algebra.norm F (S:=Y))).range.index=Module.finrank F Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let d(F:Type)[Field F][Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]N))).range.index
   ∀(R:Finset V)(S:Finset W),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   (∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (v.val.adicCompletion D)=∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1
section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1

section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1.I3
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
noncomputable section



set_option maxHeartbeats 2400000 in
theorem deriveSupportedNormLocalDegrees : (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let o(v:V)(x:T):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:v.adicCompletion D→+*w.adicCompletion N)(f:T→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:A,∀b:N,f (a ⊗ₜ[D] b)=m (a.2 v)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let d(F:Type)[Field F][Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]N))).range.index
   ∀(R:Finset V)(J:Subgroup Tˣ),(∀v:V,v∉R → ∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o v x.val ∧ o v x.inv) →
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let t:=b g / MonoidHom.id J
   t.range.relIndex n.ker=1 ∧ n.range.relIndex t.ker=(∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (v.val.adicCompletion D)
) → (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let d(F:Type)[Field F][Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]N))).range.index
   ∀(R:Finset V)(S:Finset W),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   (∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (v.val.adicCompletion D)=∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let o(v:V)(x:T):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:v.adicCompletion D→+*w.adicCompletion N)(f:T→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:A,∀b:N,f (a ⊗ₜ[D] b)=m (a.2 v)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   ∀(R:Finset V)(S:Finset W)(J:Subgroup Tˣ),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   (∀v:V,v∉R → ∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o v x.val ∧ o v x.inv) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let d:=b g / MonoidHom.id J
   let h:=n.range.relIndex d.ker
   let k:=d.range.relIndex n.ker
   0<h ∧ 0<k ∧ h=k*∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
))) := by
  intro supported places D N _ _ _ _ _ _ _ g gen
  dsimp only
  intro R S J above ram actual
  have obg_1 := places D N g gen R S above
  obtain ⟨j,ha,hb,hp⟩ := obg_1
  have obg_2 := supported D N g gen R J ram actual
  obtain ⟨β,he,hm,hz⟩ := obg_2
  refine ⟨j,ha,hb,β,he,?_,?_,?_⟩
  · rw [hz,hp]
    apply Finset.prod_pos
    intro t _
    exact Nat.card_pos
  · rw [hm]
    decide
  · rw [hm,one_mul]
    exact hz.trans hp

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1.I3

end

section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1.I2
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
noncomputable section



set_option maxHeartbeats 2400000 in
theorem deriveUnramifiedTensorAssembly : (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let F(v:V):=v.adicCompletion D
   let o(B:Type)[CommRing B][Algebra D B](v:V)(e:B→F v)(x:B⊗[D]N):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:F v→+*w.adicCompletion N)(f:B⊗[D]N→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:B,∀b:N,f (a ⊗ₜ[D] b)=m (e a)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(B:Type)[CommRing B][Algebra D B](s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=B) (A₁:=B)) s).toMulEquiv
   let t(v:V)(x:(F v⊗[D]N)ˣ):=o (F v) v id x.val ∧ o (F v) v id x.inv
   let n(v:V)(x:(F v⊗[D]N)ˣ):=∏s:G,a (F v) s x
   let b(v:V)(x:(F v⊗[D]N)ˣ):=a (F v) g x/x
   ∀v:V,(∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   ∀x:(F v⊗[D]N)ˣ,t v x →
    (b v x=1 → ∃y,t v y ∧ n v y=x) ∧ (n v x=1 → ∃y,t v y ∧ b v y=x)
) → (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let F(v:V):=v.adicCompletion D
   let o(B:Type)[CommRing B][Algebra D B](v:V)(e:B→F v)(x:B⊗[D]N):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:F v→+*w.adicCompletion N)(f:B⊗[D]N→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:B,∀b:N,f (a ⊗ₜ[D] b)=m (e a)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(B:Type)[CommRing B][Algebra D B](s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=B) (A₁:=B)) s).toMulEquiv
   let t(v:V)(x:(F v⊗[D]N)ˣ):=o (F v) v id x.val ∧ o (F v) v id x.inv
   let n(v:V)(x:(F v⊗[D]N)ˣ):=∏s:G,a (F v) s x
   let b(v:V)(x:(F v⊗[D]N)ˣ):=a (F v) g x/x
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let d(P:Type)[Field P][Algebra D P]:=(Units.map (Algebra.norm P (S:=P⊗[D]N))).range.index
   ∀(R:Finset V)(J:Subgroup Tˣ),(∀v:V,v∉R → ∀x:(F v⊗[D]N)ˣ,t v x →
    (b v x=1 → ∃y,t v y ∧ n v y=x) ∧ (n v x=1 → ∃y,t v y ∧ b v y=x)) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o A v (fun a=>a.2 v) x.val ∧ o A v (fun a=>a.2 v) x.inv) →
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a A s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let t:=b g / MonoidHom.id J
   t.range.relIndex n.ker=1 ∧ n.range.relIndex t.ker=(∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (F v.val)
) → (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let o(v:V)(x:T):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:v.adicCompletion D→+*w.adicCompletion N)(f:T→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:A,∀b:N,f (a ⊗ₜ[D] b)=m (a.2 v)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let d(F:Type)[Field F][Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]N))).range.index
   ∀(R:Finset V)(J:Subgroup Tˣ),(∀v:V,v∉R → ∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o v x.val ∧ o v x.inv) →
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let t:=b g / MonoidHom.id J
   t.range.relIndex n.ker=1 ∧ n.range.relIndex t.ker=(∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (v.val.adicCompletion D)
) := by
  intro unram glue D N _ _ _ _ _ _ _ g gen
  dsimp only
  intro R J hr hJ
  exact glue D N g gen R J (fun v hv=>unram D N g gen v (hr v hv)) hJ

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1.I2

end

section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1.I1
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
noncomputable section



set_option maxHeartbeats 2400000 in
theorem deriveSupportedCompletionNormIndex : (
∀(F:Type)[Field F][ValuativeRel F][TopologicalSpace F][IsNonarchimedeanLocalField F]
   (Y:Type)[Field Y][Algebra F Y][FiniteDimensional F Y][IsGalois F Y][IsCyclic Gal(Y/F)],
   (Units.map (Algebra.norm F (S:=Y))).range.index=Module.finrank F Y
) → (
(∀(F:Type)[Field F][ValuativeRel F][TopologicalSpace F][IsNonarchimedeanLocalField F]
   (Y:Type)[Field Y][Algebra F Y][FiniteDimensional F Y][IsGalois F Y][IsCyclic Gal(Y/F)],
   (Units.map (Algebra.norm F (S:=Y))).range.index=Module.finrank F Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let d(F:Type)[Field F][Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]N))).range.index
   ∀(R:Finset V)(S:Finset W),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   (∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (v.val.adicCompletion D)=∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
) → (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let d(F:Type)[Field F][Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]N))).range.index
   ∀(R:Finset V)(S:Finset W),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   (∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (v.val.adicCompletion D)=∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
) := by
  intro localDegree places
  exact places localDegree

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1.I1

end

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1
section
set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1 : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let F(v:V):=v.adicCompletion D
   let o(B:Type)[CommRing B][Algebra D B](v:V)(e:B→F v)(x:B⊗[D]N):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:F v→+*w.adicCompletion N)(f:B⊗[D]N→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:B,∀b:N,f (a ⊗ₜ[D] b)=m (e a)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(B:Type)[CommRing B][Algebra D B](s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=B) (A₁:=B)) s).toMulEquiv
   let t(v:V)(x:(F v⊗[D]N)ˣ):=o (F v) v id x.val ∧ o (F v) v id x.inv
   let n(v:V)(x:(F v⊗[D]N)ˣ):=∏s:G,a (F v) s x
   let b(v:V)(x:(F v⊗[D]N)ˣ):=a (F v) g x/x
   ∀v:V,(∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   ∀x:(F v⊗[D]N)ˣ,t v x →
    (b v x=1 → ∃y,t v y ∧ n v y=x) ∧ (n v x=1 → ∃y,t v y ∧ b v y=x)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let F(v:V):=v.adicCompletion D
   let o(B:Type)[CommRing B][Algebra D B](v:V)(e:B→F v)(x:B⊗[D]N):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:F v→+*w.adicCompletion N)(f:B⊗[D]N→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:B,∀b:N,f (a ⊗ₜ[D] b)=m (e a)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(B:Type)[CommRing B][Algebra D B](s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=B) (A₁:=B)) s).toMulEquiv
   let t(v:V)(x:(F v⊗[D]N)ˣ):=o (F v) v id x.val ∧ o (F v) v id x.inv
   let n(v:V)(x:(F v⊗[D]N)ˣ):=∏s:G,a (F v) s x
   let b(v:V)(x:(F v⊗[D]N)ˣ):=a (F v) g x/x
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let d(P:Type)[Field P][Algebra D P]:=(Units.map (Algebra.norm P (S:=P⊗[D]N))).range.index
   ∀(R:Finset V)(J:Subgroup Tˣ),(∀v:V,v∉R → ∀x:(F v⊗[D]N)ˣ,t v x →
    (b v x=1 → ∃y,t v y ∧ n v y=x) ∧ (n v x=1 → ∃y,t v y ∧ b v y=x)) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o A v (fun a=>a.2 v) x.val ∧ o A v (fun a=>a.2 v) x.inv) →
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a A s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let t:=b g / MonoidHom.id J
   t.range.relIndex n.ker=1 ∧ n.range.relIndex t.ker=(∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (F v.val)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(F:Type)[Field F][ValuativeRel F][TopologicalSpace F][IsNonarchimedeanLocalField F]
   (Y:Type)[Field Y][Algebra F Y][FiniteDimensional F Y][IsGalois F Y][IsCyclic Gal(Y/F)],
   (Units.map (Algebra.norm F (S:=Y))).range.index=Module.finrank F Y
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
(∀(F:Type)[Field F][ValuativeRel F][TopologicalSpace F][IsNonarchimedeanLocalField F]
   (Y:Type)[Field Y][Algebra F Y][FiniteDimensional F Y][IsGalois F Y][IsCyclic Gal(Y/F)],
   (Units.map (Algebra.norm F (S:=Y))).range.index=Module.finrank F Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let d(F:Type)[Field F][Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]N))).range.index
   ∀(R:Finset V)(S:Finset W),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   (∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (v.val.adicCompletion D)=∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let o(v:V)(x:T):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:v.adicCompletion D→+*w.adicCompletion N)(f:T→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:A,∀b:N,f (a ⊗ₜ[D] b)=m (a.2 v)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   ∀(R:Finset V)(S:Finset W)(J:Subgroup Tˣ),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   (∀v:V,v∉R → ∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o v x.val ∧ o v x.inv) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let d:=b g / MonoidHom.id J
   let h:=n.range.relIndex d.ker
   let k:=d.range.relIndex n.ker
   0<h ∧ 0<k ∧ h=k*∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
))) :=
  fun v1 v2 v3 v4 =>
    (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1.I3.deriveSupportedNormLocalDegrees (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1.I2.deriveUnramifiedTensorAssembly v1 v2) (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1.I1.deriveSupportedCompletionNormIndex v3 v4))

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1

set_option maxHeartbeats 4000000 in
theorem glue : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let F(v:V):=v.adicCompletion D
   let o(B:Type)[CommRing B][Algebra D B](v:V)(e:B→F v)(x:B⊗[D]N):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:F v→+*w.adicCompletion N)(f:B⊗[D]N→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:B,∀b:N,f (a ⊗ₜ[D] b)=m (e a)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(B:Type)[CommRing B][Algebra D B](s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=B) (A₁:=B)) s).toMulEquiv
   let t(v:V)(x:(F v⊗[D]N)ˣ):=o (F v) v id x.val ∧ o (F v) v id x.inv
   let n(v:V)(x:(F v⊗[D]N)ˣ):=∏s:G,a (F v) s x
   let b(v:V)(x:(F v⊗[D]N)ˣ):=a (F v) g x/x
   ∀v:V,(∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   ∀x:(F v⊗[D]N)ˣ,t v x →
    (b v x=1 → ∃y,t v y ∧ n v y=x) ∧ (n v x=1 → ∃y,t v y ∧ b v y=x)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let F(v:V):=v.adicCompletion D
   let o(B:Type)[CommRing B][Algebra D B](v:V)(e:B→F v)(x:B⊗[D]N):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:F v→+*w.adicCompletion N)(f:B⊗[D]N→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:B,∀b:N,f (a ⊗ₜ[D] b)=m (e a)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(B:Type)[CommRing B][Algebra D B](s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=B) (A₁:=B)) s).toMulEquiv
   let t(v:V)(x:(F v⊗[D]N)ˣ):=o (F v) v id x.val ∧ o (F v) v id x.inv
   let n(v:V)(x:(F v⊗[D]N)ˣ):=∏s:G,a (F v) s x
   let b(v:V)(x:(F v⊗[D]N)ˣ):=a (F v) g x/x
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let d(P:Type)[Field P][Algebra D P]:=(Units.map (Algebra.norm P (S:=P⊗[D]N))).range.index
   ∀(R:Finset V)(J:Subgroup Tˣ),(∀v:V,v∉R → ∀x:(F v⊗[D]N)ˣ,t v x →
    (b v x=1 → ∃y,t v y ∧ n v y=x) ∧ (n v x=1 → ∃y,t v y ∧ b v y=x)) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o A v (fun a=>a.2 v) x.val ∧ o A v (fun a=>a.2 v) x.inv) →
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a A s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let t:=b g / MonoidHom.id J
   t.range.relIndex n.ker=1 ∧ n.range.relIndex t.ker=(∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (F v.val)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(F:Type)[Field F][ValuativeRel F][TopologicalSpace F][IsNonarchimedeanLocalField F]
   (Y:Type)[Field Y][Algebra F Y][FiniteDimensional F Y][IsGalois F Y][IsCyclic Gal(Y/F)],
   (Units.map (Algebra.norm F (S:=Y))).range.index=Module.finrank F Y
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
(∀(F:Type)[Field F][ValuativeRel F][TopologicalSpace F][IsNonarchimedeanLocalField F]
   (Y:Type)[Field Y][Algebra F Y][FiniteDimensional F Y][IsGalois F Y][IsCyclic Gal(Y/F)],
   (Units.map (Algebra.norm F (S:=Y))).range.index=Module.finrank F Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let d(F:Type)[Field F][Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]N))).range.index
   ∀(R:Finset V)(S:Finset W),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   (∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (v.val.adicCompletion D)=∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let o(v:V)(x:T):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:v.adicCompletion D→+*w.adicCompletion N)(f:T→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:A,∀b:N,f (a ⊗ₜ[D] b)=m (a.2 v)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   ∀(R:Finset V)(S:Finset W)(J:Subgroup Tˣ),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   (∀v:V,v∉R → ∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o v x.val ∧ o v x.inv) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let d:=b g / MonoidHom.id J
   let h:=n.range.relIndex d.ker
   let k:=d.range.relIndex n.ker
   0<h ∧ 0<k ∧ h=k*∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
))) :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1 h1 h2 h3 h4

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.B0

set_option maxHeartbeats 16000000 in
theorem provider : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀ (G U J C:Type)[Group G][Fintype G][CommGroup U][CommGroup J][CommGroup C]
    [MulDistribMulAction G U][MulDistribMulAction G J][MulDistribMulAction G C]
    (g:G), (∀ s,s∈Subgroup.zpowers g) → ∀ (i:U→*J)(j:J→*C),
    (∀ s:G,∀ x:U,i (s•x)=s•i x) → (∀ s:G,∀ x:J,j (s•x)=s•j x) →
    Function.Injective i → Function.Surjective j → i.range=j.ker →
    let idx(M:Type)[CommGroup M][MulDistribMulAction G M]:=
    let a(s:G):M→*M:=MulDistribMulAction.toMonoidEnd G M s
    let n:M→*M:=∏ s:G,a s
    let b:=a g / MonoidHom.id M
    (n.range.relIndex b.ker,b.range.relIndex n.ker)
    let u:=idx U
    let v:=idx J
    let w:=idx C
    0<u.1 → 0<u.2 → 0<v.1 → 0<v.2 → 0<w.1 ∧ 0<w.2 ∧ v.1*u.2*w.2=v.2*u.1*w.1
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let o(v:V)(x:T):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:v.adicCompletion D→+*w.adicCompletion N)(f:T→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:A,∀b:N,f (a ⊗ₜ[D] b)=m (a.2 v)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   ∀(R:Finset V)(S:Finset W)(J:Subgroup Tˣ),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   (∀v:V,v∉R → ∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o v x.val ∧ o v x.inv) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let d:=b g / MonoidHom.id J
   let h:=n.range.relIndex d.ker
   let k:=d.range.relIndex n.ker
   0<h ∧ 0<k ∧ h=k*∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField _root_.IsMulCommutative in (
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  ∀ (v : HeightOneSpectrum (𝓞 D)) (t : HeightOneSpectrum (𝓞 N)),
    t.asIdeal.LiesOver v.asIdeal → t.asIdeal.ramificationIdx (𝓞 D) = 1 →
    let V := v.adicCompletion D
    ∀ f : V →+* t.adicCompletion N, Continuous f →
      (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) →
      letI : Algebra V (t.adicCompletion N) := f.toAlgebra
      ∀ u : (𝓞 D)ˣ, ∃ y : (t.adicCompletion N)ˣ,
        Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val)) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H2
  intro idx
  refine ⟨h1,?_⟩
  intro D N _ _ _ _ _ _ _ G V W E F l κ
  refine ⟨fun g hg => h2 D N g hg,?_⟩
  intro hc
  have : IsAbelianGalois D N := { }
  exact h3 D N

set_option maxHeartbeats 16000000 in
theorem consumer : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H2 → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀ (G U J C:Type)[Group G][Fintype G][CommGroup U][CommGroup J][CommGroup C]
    [MulDistribMulAction G U][MulDistribMulAction G J][MulDistribMulAction G C]
    (g:G), (∀ s,s∈Subgroup.zpowers g) → ∀ (i:U→*J)(j:J→*C),
    (∀ s:G,∀ x:U,i (s•x)=s•i x) → (∀ s:G,∀ x:J,j (s•x)=s•j x) →
    Function.Injective i → Function.Surjective j → i.range=j.ker →
    let idx(M:Type)[CommGroup M][MulDistribMulAction G M]:=
    let a(s:G):M→*M:=MulDistribMulAction.toMonoidEnd G M s
    let n:M→*M:=∏ s:G,a s
    let b:=a g / MonoidHom.id M
    (n.range.relIndex b.ker,b.range.relIndex n.ker)
    let u:=idx U
    let v:=idx J
    let w:=idx C
    0<u.1 → 0<u.2 → 0<v.1 → 0<v.2 → 0<w.1 ∧ 0<w.2 ∧ v.1*u.2*w.2=v.2*u.1*w.1
))) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let o(v:V)(x:T):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:v.adicCompletion D→+*w.adicCompletion N)(f:T→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:A,∀b:N,f (a ⊗ₜ[D] b)=m (a.2 v)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   ∀(R:Finset V)(S:Finset W)(J:Subgroup Tˣ),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   (∀v:V,v∉R → ∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o v x.val ∧ o v x.inv) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let d:=b g / MonoidHom.id J
   let h:=n.range.relIndex d.ker
   let k:=d.range.relIndex n.ker
   0<h ∧ 0<k ∧ h=k*∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
))) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField _root_.IsMulCommutative in (
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  ∀ (v : HeightOneSpectrum (𝓞 D)) (t : HeightOneSpectrum (𝓞 N)),
    t.asIdeal.LiesOver v.asIdeal → t.asIdeal.ramificationIdx (𝓞 D) = 1 →
    let V := v.adicCompletion D
    ∀ f : V →+* t.adicCompletion N, Continuous f →
      (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) →
      letI : Algebra V (t.adicCompletion N) := f.toAlgebra
      ∀ u : (𝓞 D)ˣ, ∃ y : (t.adicCompletion N)ˣ,
        Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val)) := by
  intro h
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H2 at h
  refine ⟨h.1,?_,?_⟩
  · intro D N _ _ _ _ _ _ _ g hg
    exact (h.2 D N).1 g hg
  · intro D N _ _ _ _ _ _ _
    exact (h.2 D N).2 inferInstance
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1.B0

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H2 :=
  fun h1 h2 h3 h4 =>
    B0.provider h1.1 (G1.glue h2.1 h3 h1.2 h4) h2.2

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H2_R1
