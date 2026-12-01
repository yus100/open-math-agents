import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1_H1_R1
import Mathlib

/-!
The statement is a conjunction of two lemmas that are proved separately; this step only splits it.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1_H1_R1_H1_R1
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
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1_H1_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1_H1_R1_H1_R1
section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
def H2 : Prop :=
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
   let l:=Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom
   ∃(R:Finset V)(S:Finset W)(J:Subgroup Tˣ),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) ∧
   (∀v:V,v∉R → ∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) ∧
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o v x.val ∧ o v x.inv) ∧
   J⊔l.range=⊤ ∧ Function.Injective l ∧ J.comap l=(S:Set W).unit N ∧ (∀s w,w∈S ↔ p s w∈S) ∧
   let U:=(S:Set W).unit N
   ∃ u:MulDistribMulAction G U,letI:=u; ∀s:G,∀x:U,((s•x).val:N)=s (x.val:N)
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1_H1_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1_H1_R1_H1_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1_H1_R1.H1 :=
  fun h1 h2 =>
    ⟨h1, h2⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1_H1_R1_H1_R1
