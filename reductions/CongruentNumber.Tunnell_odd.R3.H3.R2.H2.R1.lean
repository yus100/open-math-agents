-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean of this repository (pull request 32552); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean of this repository (pull request 37130); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean of this repository (pull request 37140); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.R1.lean of this repository (pull request 44334); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.lean of this repository (pull request 8492); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean of this repository (pull request 8498); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.lean of this repository (pull request 7733); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R2
import Mathlib

/-!
The cyclic Herbrand quotient and the norm bound for prime-degree Kummer extensions imply both cyclic class-field conditions. Determinant norms descend through coprime cyclotomic base change and compose along the cyclic tower.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

The S-unit logarithmic lattice gives the quotient of its fixed-unit index by its norm-one index. The supported-idèle exact sequence and the finite and infinite local factors then compute the norm index for the cyclic idèle classes.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

Several statements of the argument are carried by one hypothesis where they are needed together; each such
hypothesis is equivalent to the conjunction of the statements it replaces, and the lemmas `provider` and
`consumer` in the `B` namespaces below prove the equivalence in both directions.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1
section
open Complex MeasureTheory NumberField IsDedekindDomain Function
open Submodule (span)
open Set (Ioi)
open Subgroup (zpowers)
open Algebra.TensorProduct (includeRight)
open scoped Classical ComplexConjugate NumberField TensorProduct
def H1 : Prop :=
  (∀ (n:ℕ) (hn:0<n),letI:NeZero (4*n):=⟨by omega⟩
let a:=1+3*(4*n)
let ω:=∫ x in Ioi (n:ℝ),(√(x^3-n^2*x))⁻¹
let b (v:ZMod (4*n)×ZMod (4*n)):GaussianInt:=⟨v.1.val,v.2.val⟩
let χ v:ℤ:=let m:=(b v).norm.natAbs;if ⟨2,2⟩∣b v-1 then (if Odd m then jacobiSym n m else 0) else 0
∀ M:PeriodPair,M.ω₁=ω→M.ω₂=I*ω→
let t (j:Fin a×Fin a):ℂ:=(j.1*M.ω₁+j.2*M.ω₂)/a
let D z:=∏ j with t j∉M.lattice,(M.weierstrassP z-M.weierstrassP (t j))
let G z:=∏ v with χ v≠0,D (z+(ω/(4*n):ℝ)*b v)^χ v
let f:ℂ:=(4*n:ℕ)
let ζ (z:ℂ):=∑' w:span ℤ {f,f*I},((z-w)⁻¹+(w:ℂ)⁻¹+z/w^2)
∀ r:ℚ,r≠0→(a^2-a:ℂ)*(r*ω)=∑ v,χ v*-conj (a*ζ (a*b v)-a^2*ζ (b v))→∃ c:ℚ,c≠0∧logDeriv G 0=c)∧
∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N] [FiniteDimensional D N] [IsGalois D N] (g:Gal(N/D)),(∀ s,s∈zpowers g)→
let G:=Gal(N/D)
let V:=HeightOneSpectrum (𝓞 D)
let W:=HeightOneSpectrum (𝓞 N)
let A:=AdeleRing (𝓞 D) D
let T:=A⊗[D]N
let o (v:V) (x:T):=∀ w:W,w.asIdeal.LiesOver v.asIdeal→∀ (m:v.adicCompletion D→+*w.adicCompletion N) (f:T→+*w.adicCompletion N),Continuous m→(∀ d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d))→(∀ (a:A) (b:N),f (a⊗ₜ[D] b)=m (a.2 v)*algebraMap N _ b)→f x∈w.adicCompletionIntegers N
let p (s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
let l:=Units.map (includeRight:N→ₐ[D]T).toMonoidHom
∃ (R:Finset V) (S:Finset W) (J:Subgroup Tˣ),(∀ w:W,w∈S↔∃ v∈R,w.asIdeal.LiesOver v.asIdeal)∧(∀ v∉R,∀ w:W,w.asIdeal.LiesOver v.asIdeal→w.asIdeal.ramificationIdx (𝓞 D)=1)∧(∀ x:Tˣ,x∈J↔∀ v∉R,o v x.val∧o v x.inv)∧J⊔l.range=⊤∧Injective l∧J.comap l=(S:Set W).unit N∧(∀ s w,w∈S↔p s w∈S)∧
let U:=(S:Set W).unit N
∃ _:MulDistribMulAction G U,∀ (s:G) (x:U),((s•x).val:N)=s (x.val:N)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1
section
open NumberField IsDedekindDomain Function Subgroup MulAction MulDistribMulAction Sum Algebra.TensorProduct HeightOneSpectrum RingOfIntegers
open scoped NumberField TensorProduct Classical IsMulCommutative
def H2 : Prop :=
  let idx(G M:Type)[Group G][Fintype G][CommGroup M][MulDistribMulAction G M](g:G):=let a(s:G):M→*M:=toMonoidEnd G M s
let n:M→*M:=∏ s:G,a s
let b:=a g/MonoidHom.id M
(n.range.relIndex b.ker,b.range.relIndex n.ker)
(∀(G U J C:Type)[Group G][Fintype G][CommGroup U][CommGroup J][CommGroup C][MulDistribMulAction G U][MulDistribMulAction G J][MulDistribMulAction G C](g:G),(∀ s,s∈zpowers g)→∀(i:U→*J)(j:J→*C),(∀(s:G) x,i (s•x)=s•i x)→(∀(s:G) x,j (s•x)=s•j x)→Injective i→Surjective j→i.range=j.ker→let u:=idx G U g
let v:=idx G J g
let w:=idx G C g
0<u.1→0<u.2→0<v.1→0<v.2→0<w.1∧0<w.2∧v.1*u.2*w.2=v.2*u.1*w.1)∧∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N][FiniteDimensional D N][IsGalois D N],let G:=Gal(N/D)
let V:=HeightOneSpectrum (𝓞 D)
let W:=HeightOneSpectrum (𝓞 N)
let E(v:V):=v.adicCompletion D
let F(w:W):=w.adicCompletion N
let l(v:V)(w:W):=w.asIdeal.LiesOver v.asIdeal
let κ(w:W):=w.asIdeal.ramificationIdx (𝓞 D)=1
(∀ g:G,(∀ s,s∈zpowers g)→let A:=AdeleRing (𝓞 D) D
let T:=A⊗[D]N
let θ(v:V)(x:T):=∀ w,l v w→∀(m:E v→+*F w)(f:T→+*F w),Continuous m→(∀ d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d))→(∀ a b,f (a⊗ₜ[D]b)=m (a.2 v)*algebraMap N _ b)→f x∈w.adicCompletionIntegers N
∀(R:Finset V)(S:Finset W)(J:Subgroup Tˣ),(∀ w,w∈S↔∃ v∈R,l v w)→(∀ v,v∉R→∀ w,l v w→κ w)→(∀ x:Tˣ,x∈J↔∀ v,v∉R→θ v x.1∧θ v x.2)→let X:=InfinitePlace N⊕S
∃ _:MulAction G X,let O:=orbitRel.Quotient G X
letI:Fintype O:=.ofFinite _
(∀(s:G) w,s•(inl w:X)=inl (s•w))∧(∀(s:G) w,Sum.map id Subtype.val (s•(inr w:X))=inr (equivOfRingEquiv (mapAlgEquiv s).toRingEquiv w.1))∧∃ _:MulDistribMulAction G J,(∀(s:G)(x:J),(s•x).1=Units.mapEquiv (congr (1:A≃ₐ[A]A) s).toMulEquiv x.1)∧let e:=idx G J g
0<e.1∧0<e.2∧e.1=e.2*∏ t:O,Nat.card (stabilizer G t.out))∧(IsMulCommutative G→∀(v:V)(t:W),l v t→κ t→∀ f:E v→+*F t,Continuous f→(∀ c:D,f (algebraMap D _ c)=algebraMap N _ (algebraMap D N c))→letI:=f.toAlgebra
∀ u:(𝓞 D)ˣ,∃ y:(F t)ˣ,Algebra.norm (E v) y.1=algebraMap D _ u.val.val)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1
section
open NumberField IsDedekindDomain Subgroup QuotientGroup MulAction MulDistribMulAction Sum Algebra.TensorProduct HeightOneSpectrum RingOfIntegers
open scoped NumberField TensorProduct Classical
def H3 : Prop :=
  ∀(K L:Type)[Field K][NumberField K][Field L][NumberField L][Algebra K L][FiniteDimensional K L],let A:=AdeleRing (𝓞 K) K
let T:=A⊗[K]L
let V:=HeightOneSpectrum (𝓞 K)
(letI:Algebra L T:=rightAlgebra
Nonempty (T≃ₐ[L]AdeleRing (𝓞 L) L))∧(∀ p:ℕ,p.Prime→(primitiveRoots p K).Nonempty→(let J(F:Finset V):={a:Aˣ|∀ v,v∉F→a.1.2 v∈v.adicCompletionIntegers K∧(a⁻¹).1.2 v∈v.adicCompletionIntegers K}
∀ S T:Finset V,(∀ v:V,v.asIdeal∣Ideal.span {(p:𝓞 K)}→v∈S)→(Subgroup.closure ({a:Aˣ|∀ w:InfinitePlace K,∃ y:w.Completion,y^p=a.1.1 w}∩({a:Aˣ|∀ v∈S,∃ y:v.adicCompletion K,y^p=a.1.2 v}∩J (S∪T)))).relIndex (Subgroup.closure (J (S∪T)))=p^(2*(Nat.card (InfinitePlace K)+S.card)))∧∀ F:Finset V,let E:=(F:Set V).unit K
(powMonoidHom p:E→*E).range.index=p^(Nat.card (InfinitePlace K)+F.card))∧∀[IsGalois K L](σ:Gal(L/K)),(∀ g,g∈zpowers σ)→let G:=Gal(L/K)
(∀ S:Finset (HeightOneSpectrum (𝓞 L)),let p(g:G):=equivOfRingEquiv (mapAlgEquiv g).toRingEquiv
(∀ g w,w∈S↔p g w∈S)→let U:=(S:Set (HeightOneSpectrum (𝓞 L))).unit L
let P:=InfinitePlace L⊕S
∃ _:MulAction G P,let O:=orbitRel.Quotient G P
letI:Fintype O:=.ofFinite _
(∀(g:G)(i:InfinitePlace L),g•(inl i:P)=inl (g•i))∧(∀(g:G)(s:S),Sum.map id Subtype.val (g•(inr s:P))=inr (p g s.1))∧∃ n b:U→*U,(∀ x:U,(n x).1.1=∏ g:G,g x.1.1)∧(∀ x:U,(b x).1.1=σ x.1.1/x.1.1)∧let h:=n.range.relIndex b.ker
let k:=b.range.relIndex n.ker
0<h∧0<k∧h*Nat.card G=k*∏ i:O,Nat.card (stabilizer G i.out))∧let I:=(Units.map (includeRight:L→ₐ[K]T).toMonoidHom).range
let C:=Tˣ⧸I
let q:=mk' I
let a(s:G):=Units.mapEquiv (congr (1:A≃ₐ[A]A) s).toMulEquiv
∃ _:MulDistribMulAction G C,(∀(s:G)(z:Tˣ),s•q z=q (a s z))∧letI:CommGroup C:=inferInstance
let a(s:G):C→*C:=toMonoidEnd G C s
let n:C→*C:=∏ s:G,a s
n.range.relIndex (a σ/MonoidHom.id C).ker=((Units.map (algebraMap K A).toMonoidHom).range⊔(Units.map (Algebra.norm A (S:=T))).range).index

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1
section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
def H4 : Prop :=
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
   (
   (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
       [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)],
       let A:=AdeleRing (𝓞 D) D
       (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range=⊤ →
       Module.finrank D N=1) →
   let J(F:Finset V):=Subgroup.closure {a:Aˣ | ∀ v:V,v∉F → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let j:=Units.map (algebraMap D A).toMonoidHom
   ∃ S T:Finset V, (∀ v∈T,split v) ∧ (∀ v:V,v∉S∪T → unram v) ∧ Disjoint S T ∧
     T.card+1=Nat.card (InfinitePlace D)+S.card ∧ (∀ v:V,v.asIdeal ∣ Ideal.span {(p:𝓞 D)} → v∈S) ∧
     j.range⊔J (S∪T)=⊤ ∧ let E:=(↑(S∪T):Set V).unit D
     (J (S∪T)).comap j=E ∧ (U S T).comap j=(powMonoidHom p:E→*E).range.map E.subtype) ∧
   ∀ S T:Finset V, (∀ v∈T,split v) → (∀ v:V,v∉S∪T → unram v) →
     U S T ≤ (Units.map (Algebra.norm A (S:=A⊗[D]E))).range

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1

section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open scoped TensorProduct NumberField Classical

 

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1
section
open NumberField IsDedekindDomain
open scoped TensorProduct NumberField Classical
noncomputable section

theorem tower_dvd {X Y Z : Type*} [CommGroup X] [CommGroup Y] [CommGroup Z]
    (f : Y →* X) (g : Z →* Y) (A : Subgroup X) (B : Subgroup Y)
    (hB : B.map f ≤ A) :
    (A ⊔ (f.comp g).range).index ∣ (B ⊔ g.range).index * (A ⊔ f.range).index := by
  let L := A ⊔ (f.comp g).range
  let M := A ⊔ f.range
  have hf : (f.comp g).range ≤ f.range := by rintro _ ⟨z,rfl⟩; exact ⟨g z,rfl⟩
  have hlm : L ≤ M := sup_le_sup_left hf A
  have hm : L ⊔ f.range=M := by change (A ⊔ _) ⊔ _ = _; rw [sup_assoc,sup_eq_right.mpr hf]
  have hi : (L.comap f).index = L.relIndex M := by rw [Subgroup.index_comap,←hm,Subgroup.relIndex_sup_left]
  have hsub : B ⊔ g.range ≤ L.comap f := by
    apply sup_le
    · exact Subgroup.map_le_iff_le_comap.mp (hB.trans le_sup_left)
    · rintro _ ⟨z,rfl⟩
      exact (show (f.comp g).range ≤ L from le_sup_right) ⟨z,rfl⟩
  change L.index ∣ _ * M.index
  rw [←Subgroup.relIndex_mul_index hlm]
  rw [← hi]
  exact Nat.mul_dvd_mul (Subgroup.index_dvd_of_le hsub) dvd_rfl

section Tower

variable (K M L : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field L] [NumberField L]
  [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
  [FiniteDimensional K M] [FiniteDimensional M L]

theorem norm_data (base : (
∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] [FiniteDimensional D M],
  let T:=AdeleRing (𝓞 D) D ⊗[D] M
  letI : Algebra M T:=Algebra.TensorProduct.rightAlgebra
  Nonempty (T≃ₐ[M]AdeleRing (𝓞 M) M)
)) :
    ∃ (j : ((AdeleRing (𝓞 K) K))ˣ →* ((AdeleRing (𝓞 M) M))ˣ) (f : ((AdeleRing (𝓞 M) M))ˣ →* ((AdeleRing (𝓞 K) K))ˣ),
      (∀ x, f (j x) = x ^ Module.finrank K M) ∧ f.range = ((Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] M)))).range ∧
      ((Units.map (algebraMap M (AdeleRing (𝓞 M) M)).toMonoidHom)).range.map f ≤ ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom)).range ∧ (f.comp ((Units.map (Algebra.norm (AdeleRing (𝓞 M) M) (S:=(AdeleRing (𝓞 M) M) ⊗[M] L))))).range = ((Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] L)))).range := by
  letI : Algebra M (((AdeleRing (𝓞 K) K) ⊗[K] M)) := Algebra.TensorProduct.rightAlgebra
  letI : Nontrivial ((AdeleRing (𝓞 K) K)) := (AdeleRing.algebraMap_injective (R:=𝓞 K) (K:=K)).nontrivial
  let R := (AdeleRing (𝓞 K) K)
  let T := ((AdeleRing (𝓞 K) K) ⊗[K] M)
  let W := T ⊗[M] L
  letI : Algebra L W := Algebra.TensorProduct.rightAlgebra
  letI : Algebra L (R ⊗[K] L) := Algebra.TensorProduct.rightAlgebra
  let e₁ := (Algebra.TensorProduct.commRight M L T).symm
  let e₂ := Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[M] L)
    (Algebra.TensorProduct.commRight K M R).symm
  let e₃ := Algebra.TensorProduct.cancelBaseChange K M L L R
  let e₄ := Algebra.TensorProduct.commRight K L R
  let eflat : W ≃ₐ[R] R ⊗[K] L := { e₁.toRingEquiv.trans (e₂.toRingEquiv.trans
      (e₃.toRingEquiv.trans e₄.toRingEquiv)) with
    commutes' := by
      intro a
      change e₄ (e₃ (e₂ (e₁ ((a ⊗ₜ[K] (1:M)) ⊗ₜ[M] (1:L))))) = a ⊗ₜ[K] (1:L)
      simp [e₁,e₂,e₃,e₄] }
  let flat := Units.mapEquiv eflat.toMulEquiv
  let e := (base K M).some
  let u := Units.mapEquiv e.toMulEquiv
  let E := Algebra.TensorProduct.congr e (AlgEquiv.refl (R:=M) (A₁:=L))
  let U := Units.mapEquiv E.toMulEquiv
  let f := ((Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] M)))).comp u.symm.toMonoidHom
  let g := (Units.map (Algebra.norm (AdeleRing (𝓞 M) M) (S:=(AdeleRing (𝓞 M) M) ⊗[M] L)))
  have hB : ((Units.map (algebraMap M (AdeleRing (𝓞 M) M)).toMonoidHom)).range.map f ≤ ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom)).range := by
    rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
    refine ⟨Units.map (Algebra.norm K) m,?_⟩
    apply Units.ext
    change algebraMap K ((AdeleRing (𝓞 K) K)) (Algebra.norm K (m:M)) = Algebra.norm ((AdeleRing (𝓞 K) K)) (e.symm (algebraMap M ((AdeleRing (𝓞 M) M)) (m:M)))
    rw [e.symm.commutes]
    exact by
      symm
      classical
      let b := Module.Free.chooseBasis K M
      let bA := b.baseChange ((AdeleRing (𝓞 K) K))
      rw [Algebra.norm_eq_matrix_det bA,Algebra.norm_eq_matrix_det b,(algebraMap K ((AdeleRing (𝓞 K) K))).map_det]
      congr 1
      ext i j
      simp [bA,b,Algebra.smul_def,Algebra.leftMulMatrix_eq_repr_mul,
        Algebra.TensorProduct.right_algebraMap_apply,Algebra.TensorProduct.tmul_mul_tmul]
  have hr : f.range=((Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] M)))).range := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩;exact ⟨u.symm y,rfl⟩
    · rintro ⟨y,rfl⟩;exact ⟨u y,congrArg ((Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] M)))) (u.symm_apply_apply y)⟩
  have normU (z : Wˣ) : f (g (U z)) =
      (Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] L))) (flat z) := by
    have hcompat : (algebraMap ((AdeleRing (𝓞 M) M)) (((AdeleRing (𝓞 M) M) ⊗[M] L))).comp e.toRingHom =
        E.toRingHom.comp (algebraMap (((AdeleRing (𝓞 K) K) ⊗[K] M)) (W)) := by
      apply DFunLike.ext _ _
      intro x
      change e x ⊗ₜ[M] (1:L) = E (x ⊗ₜ[M] (1:L))
      rfl
    have ht := Algebra.norm_eq_of_equiv_equiv e.toRingEquiv E.toRingEquiv hcompat z.val
    apply Units.ext
    change Algebra.norm ((AdeleRing (𝓞 K) K)) (e.symm (Algebra.norm ((AdeleRing (𝓞 M) M)) (E z.val))) =
      Algebra.norm ((AdeleRing (𝓞 K) K)) (eflat z.val)
    exact (congrArg (Algebra.norm ((AdeleRing (𝓞 K) K))) ht.symm).trans
      (Algebra.norm_norm.trans (Algebra.norm_eq_of_algEquiv (eflat) z.val).symm)
  have hfg : (f.comp g).range=((Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] L)))).range := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      have obg_1 := U.surjective y
      obtain ⟨z,rfl⟩ := obg_1
      exact ⟨_,(normU z).symm⟩
    · rintro ⟨y,rfl⟩
      have obg_2 := (flat).surjective y
      obtain ⟨z,rfl⟩ := obg_2
      exact ⟨_,normU z⟩
  let j := u.toMonoidHom.comp (Units.map (algebraMap ((AdeleRing (𝓞 K) K)) (((AdeleRing (𝓞 K) K) ⊗[K] M))).toMonoidHom)
  refine ⟨j,f,?_,hr,hB,hfg⟩
  intro x
  change (Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] M))) (u.symm (u _))=_
  rw [u.symm_apply_apply]
  apply Units.ext
  change Algebra.norm ((AdeleRing (𝓞 K) K)) (algebraMap ((AdeleRing (𝓞 K) K)) ((AdeleRing (𝓞 K) K) ⊗[K] M) x.val)=x.val^_
  rw [Algebra.norm_algebraMap,Module.finrank_baseChange]

theorem norm_tower (base : (
∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] [FiniteDimensional D M],
  let T:=AdeleRing (𝓞 D) D ⊗[D] M
  letI : Algebra M T:=Algebra.TensorProduct.rightAlgebra
  Nonempty (T≃ₐ[M]AdeleRing (𝓞 M) M)
)) : ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] L))).range).index ∣ ((Units.map (algebraMap M (AdeleRing (𝓞 M) M)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 M) M) (S:=(AdeleRing (𝓞 M) M) ⊗[M] L))).range).index * ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] M))).range).index := by
  have obg_3 := norm_data K M L base
  obtain ⟨_,f,_,hr,hB,hfg⟩ := obg_3
  simpa only [hr,hfg] using tower_dvd f ((Units.map (Algebra.norm (AdeleRing (𝓞 M) M) (S:=(AdeleRing (𝓞 M) M) ⊗[M] L)))) ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom)).range ((Units.map (algebraMap M (AdeleRing (𝓞 M) M)).toMonoidHom)).range hB

end Tower

theorem coprime_mem {X : Type*} [CommGroup X] (H:Subgroup X) (x:X) {d p:ℕ} (hc:d.Coprime p)
    (hm:x^d∈H) (hn:x^p∈H): x∈H := by
  let q:=QuotientGroup.mk' H
  have hd : orderOf (q x) ∣ d := orderOf_dvd_of_pow_eq_one (by rw [←map_pow];exact (QuotientGroup.eq_one_iff _).mpr hm)
  have hp : orderOf (q x) ∣ p := orderOf_dvd_of_pow_eq_one (by rw [←map_pow];exact (QuotientGroup.eq_one_iff _).mpr hn)
  exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hd hp)))

theorem coprime_index (base : (
∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] [FiniteDimensional D M],
  let T:=AdeleRing (𝓞 D) D ⊗[D] M
  letI : Algebra M T:=Algebra.TensorProduct.rightAlgebra
  Nonempty (T≃ₐ[M]AdeleRing (𝓞 M) M)
)) (K M L N : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K L] [Algebra K M] [Algebra L N] [Algebra M N] [Algebra K N]
    [IsScalarTower K L N] [IsScalarTower K M N] [FiniteDimensional K L] [FiniteDimensional K M]
    [FiniteDimensional L N] [FiniteDimensional M N] (hc:(Module.finrank K M).Coprime (Module.finrank K L)) :
    ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] L))).range).index ∣ ((Units.map (algebraMap M (AdeleRing (𝓞 M) M)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 M) M) (S:=(AdeleRing (𝓞 M) M) ⊗[M] N))).range).index := by
  letI : Nontrivial ((AdeleRing (𝓞 K) K)) := (AdeleRing.algebraMap_injective (R:=𝓞 K) (K:=K)).nontrivial
  have obg_4 := norm_data K M N base
  obtain ⟨j,f,hpow,_,hf,hfg⟩ := obg_4
  have obg_5 := norm_data K L N base
  obtain ⟨_,f',_,hr',_,he'⟩ := obg_5
  have hm : (((Units.map (algebraMap M (AdeleRing (𝓞 M) M)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 M) M) (S:=(AdeleRing (𝓞 M) M) ⊗[M] N))).range)).map f ≤ ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] N))).range) := by
    rw [Subgroup.map_sup,show ((Units.map (Algebra.norm (AdeleRing (𝓞 M) M) (S:=(AdeleRing (𝓞 M) M) ⊗[M] N)))).range.map f=(f.comp ((Units.map (Algebra.norm (AdeleRing (𝓞 M) M) (S:=(AdeleRing (𝓞 M) M) ⊗[M] N))))).range from MonoidHom.map_range _ _,hfg]
    exact sup_le_sup_right hf _
  have hsub : ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] N))).range) ≤ ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] L))).range) := by
    apply sup_le_sup_left
    rw [←he',←hr']
    rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  have hinc : (((Units.map (algebraMap M (AdeleRing (𝓞 M) M)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 M) M) (S:=(AdeleRing (𝓞 M) M) ⊗[M] N))).range)).comap j ≤ ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] L))).range) := by
    intro x hx
    apply coprime_mem _ x hc
    · rw [←hpow]
      exact hsub (hm ⟨j x,hx,rfl⟩)
    · apply (show ((Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] L)))).range ≤ ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] L))).range) from le_sup_right)
      refine ⟨Units.map (algebraMap ((AdeleRing (𝓞 K) K)) ((AdeleRing (𝓞 K) K)⊗[K]L)).toMonoidHom x,?_⟩
      apply Units.ext
      change Algebra.norm ((AdeleRing (𝓞 K) K)) (algebraMap ((AdeleRing (𝓞 K) K)) ((AdeleRing (𝓞 K) K)⊗[K]L) x.val)=x.val^_
      rw [Algebra.norm_algebraMap,Module.finrank_baseChange]
  apply (Subgroup.index_dvd_of_le hinc).trans
  rw [Subgroup.index_comap]
  exact Subgroup.relIndex_dvd_index_of_normal _ _

theorem degree_one (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (h : Module.finrank K L=1) : ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] L))).range).index=1 := by
  letI : Nontrivial ((AdeleRing (𝓞 K) K)) := (AdeleRing.algebraMap_injective (R:=𝓞 K) (K:=K)).nontrivial
  have hs : Function.Surjective ((Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] L)))) := by
    intro x
    use Units.map (algebraMap ((AdeleRing (𝓞 K) K)) ((AdeleRing (𝓞 K) K) ⊗[K] L)).toMonoidHom x
    apply Units.ext
    change Algebra.norm ((AdeleRing (𝓞 K) K)) (algebraMap ((AdeleRing (𝓞 K) K)) ((AdeleRing (𝓞 K) K)⊗[K]L) x.val)=x.val
    rw [Algebra.norm_algebraMap,Module.finrank_baseChange,h,pow_one]
  simp [MonoidHom.range_eq_top.mpr hs]

theorem cyclotomicField_finrank_le_totient
    (F : Type*) [Field F] [CharZero F]
    (m : ℕ) (hm : 0 < m) :
    Module.finrank F (CyclotomicField m F) ≤
      Nat.totient m := by
  let : NeZero m := ⟨hm.ne'⟩
  let C := CyclotomicField m F
  let : IsCyclotomicExtension {m} F C :=
    CyclotomicField.isCyclotomicExtension m F
  let : FiniteDimensional F C :=
    IsCyclotomicExtension.finiteDimensional {m} F C
  have obg_6 :=
    (CyclotomicField.isCyclotomicExtension m F).exists_isPrimitiveRoot
      (Set.mem_singleton m) hm.ne'
  obtain ⟨ζ, hζ⟩ := obg_6
  have hgen : Algebra.adjoin F ({ζ} : Set C) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have htop :
      IntermediateField.adjoin F ({ζ} : Set C) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra
      F ({ζ} : Set C) hgen
  have hroot :
      Polynomial.aeval ζ
          (Polynomial.cyclotomic m F) = 0 := by
    rw [Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map,
      Polynomial.map_cyclotomic,
      ← Polynomial.IsRoot.def]
    exact hζ.isRoot_cyclotomic hm
  have hdegree :
      (minpoly F ζ).natDegree ≤
        (Polynomial.cyclotomic m F).natDegree :=
    Polynomial.natDegree_le_natDegree
      (minpoly.min F ζ
        (Polynomial.cyclotomic.monic m F) hroot)
  calc
    Module.finrank F (CyclotomicField m F) =
        Module.finrank F C := rfl
    _ = Module.finrank F
          (IntermediateField.adjoin F ({ζ} : Set C)) := by
      rw [htop]
      simp
    _ = (minpoly F ζ).natDegree :=
      IntermediateField.adjoin.finrank
        (IsIntegral.of_finite F ζ)
    _ ≤ (Polynomial.cyclotomic m F).natDegree :=
      hdegree
    _ = Nat.totient m :=
      Polynomial.natDegree_cyclotomic m F

 

section Disjoint

variable
    (K M L : Type)
    [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L]
    [hKM : FiniteDimensional K M]
    [hKL : FiniteDimensional K L]

 

theorem tensorProduct_isField_of_finrank_coprime
    (hcoprime :
      (Module.finrank K M).Coprime
        (Module.finrank K L)) :
    IsField (M ⊗[K] L) := by
  let Ω := AlgebraicClosure K
  let iM : M →ₐ[K] Ω := IsAlgClosed.lift
  let iL : L →ₐ[K] Ω := IsAlgClosed.lift
  let eM : M ≃ₐ[K] iM.fieldRange :=
    AlgEquiv.ofInjectiveField iM
  let eL : L ≃ₐ[K] iL.fieldRange :=
    AlgEquiv.ofInjectiveField iL
  have hdegrees :
      (Module.finrank K iM.fieldRange).Coprime
        (Module.finrank K iL.fieldRange) := by
    rw [← eM.toLinearEquiv.finrank_eq,
      ← eL.toLinearEquiv.finrank_eq]
    exact hcoprime
  have hdisjoint :
      iM.fieldRange.LinearDisjoint iL.fieldRange :=
    IntermediateField.LinearDisjoint.of_finrank_coprime
      hdegrees
  exact
    IntermediateField.LinearDisjoint.isField_of_isAlgebraic'
      hdisjoint
      (Or.inl (Algebra.IsAlgebraic.of_finite K M))

end Disjoint

theorem prime_degree (base : (
∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] [FiniteDimensional D M],
  let T:=AdeleRing (𝓞 D) D ⊗[D] M
  letI : Algebra M T:=Algebra.TensorProduct.rightAlgebra
  Nonempty (T≃ₐ[M]AdeleRing (𝓞 M) M)
)) (kummer : ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N],(Module.finrank D N).Prime →
   (primitiveRoots (Module.finrank D N) D).Nonempty →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   ((Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range).index ∣ Module.finrank D N) (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (p : ℕ) (hp : p.Prime) (hdegree : Module.finrank K L = p) : ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] L))).range).index ∣ p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let M := CyclotomicField p K
  letI : IsCyclotomicExtension {p} K M := CyclotomicField.isCyclotomicExtension p K
  letI : FiniteDimensional K M := IsCyclotomicExtension.finiteDimensional {p} K M
  letI : NumberField M := NumberField.of_module_finite K M
  have hlt : Module.finrank K M < p := by
    have hle := cyclotomicField_finrank_le_totient K p hp.pos
    rw [Nat.totient_prime hp] at hle
    exact hle.trans_lt (Nat.sub_one_lt hp.ne_zero)
  have hc : (Module.finrank K M).Coprime (Module.finrank K L) := by
    rw [hdegree]
    exact (Nat.coprime_of_lt_prime Module.finrank_pos.ne' hlt hp).symm
  let N := M ⊗[K] L
  letI : Field N := (tensorProduct_isField_of_finrank_coprime K M L hc).toField
  letI : Algebra L N := Algebra.TensorProduct.rightAlgebra
  letI : Algebra M N := Algebra.TensorProduct.leftAlgebra
  letI : FiniteDimensional M N := Module.Finite.of_restrictScalars_finite K M N
  letI : FiniteDimensional L N := Module.Finite.of_restrictScalars_finite K L N
  letI : NumberField N := NumberField.of_module_finite M N
  have hd : Module.finrank M N = Module.finrank K L := Module.finrank_baseChange
  let au (g : Gal(L/K)) : Gal(N/M) := { (Algebra.TensorProduct.congr (AlgEquiv.refl : M ≃ₐ[K] M) g).toRingEquiv with
    commutes' := by
      intro m
      change (Algebra.TensorProduct.congr (AlgEquiv.refl : M ≃ₐ[K] M) g) (m⊗ₜ[K](1:L)) = m⊗ₜ[K](1:L)
      simp }
  have hi : Function.Injective au := by
    intro g h eq
    apply AlgEquiv.ext
    intro x
    apply (Algebra.TensorProduct.includeRight (R:=K) (A:=M) (B:=L)).injective
    exact DFunLike.congr_fun eq ((1:M)⊗ₜ[K]x)
  letI : IsGalois M N := IsGalois.of_card_aut_eq_finrank M N (by
    apply Nat.le_antisymm
    · rw [Nat.card_eq_fintype_card];exact AlgEquiv.card_le
    · rw [hd,←IsGalois.card_aut_eq_finrank K L]; exact Nat.card_le_card_of_injective au hi)
  have obg_7 := (CyclotomicField.isCyclotomicExtension p K).exists_isPrimitiveRoot (Set.mem_singleton p) hp.ne_zero
  obtain ⟨ζ,hζ⟩ := obg_7
  have hm : (primitiveRoots (Module.finrank M N) M).Nonempty := by
    rw [hd,hdegree]
    exact ⟨ζ,(mem_primitiveRoots hp.pos).2 hζ⟩
  have hp' : (Module.finrank M N).Prime := by rw [hd,hdegree];exact hp
  have hy : ((Units.map (algebraMap M (AdeleRing (𝓞 M) M)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 M) M) (S:=(AdeleRing (𝓞 M) M) ⊗[M] N))).range).index ∣ Module.finrank M N := kummer M N hp' hm
  rw [hd,hdegree] at hy
  exact (coprime_index base K M L N hc).trans hy

theorem degree_dvd (base : (
∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] [FiniteDimensional D M],
  let T:=AdeleRing (𝓞 D) D ⊗[D] M
  letI : Algebra M T:=Algebra.TensorProduct.rightAlgebra
  Nonempty (T≃ₐ[M]AdeleRing (𝓞 M) M)
)) (kummer : ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N],(Module.finrank D N).Prime →
   (primitiveRoots (Module.finrank D N) D).Nonempty →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   ((Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range).index ∣ Module.finrank D N) (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] : ((Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 K) K) (S:=(AdeleRing (𝓞 K) K) ⊗[K] L))).range).index ∣ Module.finrank K L := by
  induction he : Module.finrank K L using Nat.strong_induction_on generalizing K L with
  | h n ih =>
    by_cases h1 : Module.finrank K L = 1
    · rw [degree_one K L h1];exact one_dvd _
    have obg_8 := Nat.exists_prime_and_dvd h1
    obtain ⟨p,hp,hpdiv⟩ := obg_8
    have obg_9 := IsCyclic.exists_generator (α:=Gal(L/K))
    obtain ⟨g,hgen⟩ := obg_9
    let H := Subgroup.zpowers (g^p)
    let M := IntermediateField.fixedField H
    letI : H.Normal := inferInstance
    letI : NumberField M := NumberField.of_module_finite K M
    letI : IsGalois K M := by dsimp [M];infer_instance
    letI : IsGalois M L := IsGalois.of_fixed_field L H
    letI : IsCyclic Gal(L/M) := (IntermediateField.subgroupEquivAlgEquiv H).isCyclic.mp (inferInstance : IsCyclic H)
    have hg : orderOf g = Module.finrank K L :=
      (orderOf_eq_card_of_forall_mem_zpowers hgen).trans (IsGalois.card_aut_eq_finrank K L)
    have ht : Module.finrank M L = Module.finrank K L / p := by
      change Module.finrank (IntermediateField.fixedField H) L=_
      rw [IntermediateField.finrank_fixedField_eq_card,Nat.card_zpowers,orderOf_pow_of_dvd hp.ne_zero (hg ▸ hpdiv),hg]
    have hm : Module.finrank K M=p := by
      have long := Module.finrank_mul_finrank K M L
      apply Nat.mul_right_cancel (Module.finrank_pos (R:=M) (M:=L))
      rw [long,ht,Nat.mul_div_cancel' hpdiv]
    have htop := ih (Module.finrank M L) (by rw [ht,←he];exact Nat.div_lt_self Module.finrank_pos hp.one_lt) M L rfl
    have hbase := prime_degree base kummer K M p hp hm
    apply (norm_tower K M L base).trans
    rw [←he,←Module.finrank_mul_finrank K M L,Nat.mul_comm (Module.finrank K M)]
    exact Nat.mul_dvd_mul htop (hm ▸ hbase)

theorem degree_bound (base : (
∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] [FiniteDimensional D M],
  let T:=AdeleRing (𝓞 D) D ⊗[D] M
  letI : Algebra M T:=Algebra.TensorProduct.rightAlgebra
  Nonempty (T≃ₐ[M]AdeleRing (𝓞 M) M)
)) (kummer : ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N],(Module.finrank D N).Prime →
   (primitiveRoots (Module.finrank D N) D).Nonempty →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   ((Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range).index ∣ Module.finrank D N) :
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   ((Units.map (algebraMap D (AdeleRing (𝓞 D) D)).toMonoidHom).range ⊔ (Units.map (Algebra.norm (AdeleRing (𝓞 D) D) (S:=(AdeleRing (𝓞 D) D) ⊗[D] N))).range).index ≤ Module.finrank D N := by
  intro K L _ _ _ _ _ _ _ g gen
  letI : IsCyclic Gal(L/K) := ⟨g,gen⟩
  exact Nat.le_of_dvd Module.finrank_pos (degree_dvd base kummer K L)

theorem deriveCyclicClassFormation : (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let n:=q.comp (∏ s:Gal(N/D),(a s).toMonoidHom)
   let b:=q.comp ((a g).toMonoidHom / MonoidHom.id Tˣ)
   let k:=b.range.relIndex (n.ker.map q)
   0<k ∧ P.index=Module.finrank D N*k
) → (
∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] [FiniteDimensional D M],
  let T:=AdeleRing (𝓞 D) D ⊗[D] M
  letI : Algebra M T:=Algebra.TensorProduct.rightAlgebra
  Nonempty (T≃ₐ[M]AdeleRing (𝓞 M) M)
) → (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)],
    let A:=AdeleRing (𝓞 D) D
    (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range=⊤ →
    Module.finrank D N=1) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N],(Module.finrank D N).Prime →
   (primitiveRoots (Module.finrank D N) D).Nonempty →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   ((Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range).index ∣ Module.finrank D N
) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z)) := by
  intro first base kummer
  have lower : (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)],
    let A:=AdeleRing (𝓞 D) D
    (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range=⊤ →
    Module.finrank D N=1) := by
    intro D N _ _ _ _ _ _ _ _
    dsimp only
    intro top
    have obg_10 := IsCyclic.exists_generator (α:=Gal(N/D))
    obtain ⟨g,hg⟩ := obg_10
    have obg_11 := first D N g hg
    obtain ⟨pos,eq⟩ := obg_11
    dsimp only at eq
    rw [top,Subgroup.index_top] at eq
    exact le_antisymm ((Nat.le_mul_of_pos_right _ pos).trans_eq eq.symm) Module.finrank_pos
  have second := degree_bound base (kummer lower)
  intro D N _ _ _ _ _ _ _ g gen
  have obg_12 := first D N g gen
  obtain ⟨hk,he⟩ := obg_12
  have hle := second D N g gen
  let A:=AdeleRing (𝓞 D) D
  let T:=A⊗[D]N
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
  let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
  let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
  let n:=q.comp (∏ s:Gal(N/D),(a s).toMonoidHom)
  let b:=q.comp ((a g).toMonoidHom / MonoidHom.id Tˣ)
  let k:=b.range.relIndex (n.ker.map q)
  change 0<k at hk
  change P.index=Module.finrank D N*k at he
  change P.index≤Module.finrank D N at hle
  have hpos : 0 < Module.finrank D N := Module.finrank_pos
  have hkle : k ≤ 1 := by
    rw [he] at hle
    exact Nat.le_of_mul_le_mul_left (show Module.finrank D N*k ≤ Module.finrank D N*1 by simpa using hle) hpos
  have hkone : k = 1 := by omega
  refine ⟨by simpa only [hkone,Nat.mul_one] using he,?_⟩
  intro z hz
  have zker : z ∈ n.ker := by
    change q ((∏ s:Gal(N/D), (a s).toMonoidHom) z) = 1
    rw [MonoidHom.finsetProd_apply,map_prod]
    exact hz
  have obg_13 := (Subgroup.relIndex_eq_one.mp hkone) (show q z ∈ n.ker.map q from ⟨z,zker,rfl⟩)
  obtain ⟨y,hy⟩ := obg_13
  exact ⟨y,hy⟩

end

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1

end

section
open NumberField IsDedekindDomain
open scoped TensorProduct NumberField Classical
open scoped NumberField TensorProduct Classical

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1.I2
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
noncomputable section



theorem deriveKummerPrimeNorm : (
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
   ∃ S T:Finset V, (∀ v∈T,split v) ∧ (∀ v:V,v∉S∪T → unram v) ∧
     ((Units.map (algebraMap D A).toMonoidHom).range ⊔ U S T).index=p
) → (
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
) → (
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)],
    let A:=AdeleRing (𝓞 D) D
    (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range=⊤ →
    Module.finrank D N=1) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N],(Module.finrank D N).Prime →
   (primitiveRoots (Module.finrank D N) D).Nonempty →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   ((Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range).index ∣ Module.finrank D N
) := by
  intro aux norms lower
  have aux := aux lower
  intro D N _ _ _ _ _ _ _ hp hmu
  let i : N →ₐ[D] SeparableClosure D := IsSepClosed.lift
  let E := i.fieldRange
  let e : N ≃ₐ[D] E := AlgHom.equivFieldRange i
  letI : FiniteDimensional D E := e.toLinearEquiv.finiteDimensional
  letI : IsGalois D E := IsGalois.of_algEquiv e
  letI : NumberField E := NumberField.of_module_finite D E
  have hd : Module.finrank D N=Module.finrank D E := e.toLinearEquiv.finrank_eq
  have hpE : (Module.finrank D E).Prime := hd ▸ hp
  have hmuE : (primitiveRoots (Module.finrank D E) D).Nonempty := hd ▸ hmu
  have obg_14 := aux D E hpE hmuE
  obtain ⟨S,T,hs,hu,hi⟩ := obg_14
  have hn := norms D E hpE hmuE S T hs hu
  let A:=AdeleRing (𝓞 D) D
  let normN:=Units.map (Algebra.norm A (S:=A⊗[D]N))
  let normE:=Units.map (Algebra.norm A (S:=A⊗[D]E))
  let j := Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) e
  let u := Units.mapEquiv j.toMulEquiv
  have hr : normE.range ≤ normN.range := by
    rintro _ ⟨y,rfl⟩
    have obg_15 := u.surjective y
    obtain ⟨z,rfl⟩ := obg_15
    refine ⟨z,Units.ext ?_⟩
    exact (Algebra.norm_eq_of_algEquiv j z.val).symm
  rw [hd,←hi]
  exact Subgroup.index_dvd_of_le (sup_le_sup_left (hn.trans hr) _)
end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1.I2

end

section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1.I1
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
noncomputable section




theorem factor {X A:Type} [CommGroup X] [CommGroup A] (j:X→*A) (U J:Subgroup A)
    (hUJ:U≤J) (hj:j.range⊔J=⊤) :
    (U.comap j).relIndex (J.comap j) * (j.range⊔U).index=U.relIndex J := by
  let P:=j.range⊔U
  have h1:U≤P:=le_sup_right
  have h2:P⊔J=⊤:=by
    change j.range⊔U⊔J=⊤
    rwa [sup_assoc,sup_of_le_right hUJ]
  have h3:(j.range ⊓ J)⊔U=P⊓J:=by
    change (j.range ⊓ J)⊔U=(j.range⊔U)⊓J
    rw [sup_comm (j.range⊓J) U,sup_comm j.range U,sup_inf_assoc_of_le _ hUJ]
  rw [Subgroup.relIndex_comap,Subgroup.map_comap_eq,← Subgroup.relIndex_sup_right _ U,h3]
  change U.relIndex (P⊓J)*P.index=U.relIndex J
  rw [←Subgroup.relIndex_top_right P,←h2,Subgroup.relIndex_sup_left,Subgroup.relIndex_inf_mul_relIndex,inf_of_le_left h1]

theorem deriveKummerSUnitPowerIndex : (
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
) → (
∀(D:Type)[Field D][NumberField D](p:ℕ),p.Prime → (primitiveRoots p D).Nonempty →
   ∀ F:Finset (HeightOneSpectrum (𝓞 D)),
     let E:=(F:Set (HeightOneSpectrum (𝓞 D))).unit D
     (powMonoidHom p:E→*E).range.index=p^(Nat.card (InfinitePlace D)+F.card)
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
   let A:=AdeleRing (𝓞 D) D
   let U(S T:Finset V):=Subgroup.closure {a:Aˣ |
     (∀ w:InfinitePlace D,∃ y:w.Completion,y^p=a.val.1 w) ∧
     (∀ v∈S,∃ y:v.adicCompletion D,y^p=a.val.2 v) ∧
     ∀ v:V,v∉S∪T → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
   let split(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → ∀ g:Gal(E/D),
     HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv g).toRingEquiv t=t → g=1
   let unram(v:V):=∀ t:HeightOneSpectrum (𝓞 E),t.asIdeal.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 D) t.asIdeal
   ∃ S T:Finset V, (∀ v∈T,split v) ∧ (∀ v:V,v∉S∪T → unram v) ∧
     ((Units.map (algebraMap D A).toMonoidHom).range ⊔ U S T).index=p
) := by
  intro places units aux lower
  have aux := aux lower
  intro D _ _ N _ _
  dsimp only
  intro hp hmu
  letI : NumberField N:=NumberField.of_module_finite D N
  let p:=Module.finrank D N
  let A:=AdeleRing (𝓞 D) D
  let V:=HeightOneSpectrum (𝓞 D)
  let j:=Units.map (algebraMap D A).toMonoidHom
  have obg_16 := aux D N hp hmu
  obtain ⟨S,T,hS,hU,hd,hc,hpS,hlarge,him,hpow⟩ := obg_16
  refine ⟨S,T,hS,hU,?_⟩
  let J:=Subgroup.closure {a:Aˣ | ∀ v:V,v∉S∪T → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
  let U:=Subgroup.closure {a:Aˣ | (∀ w:InfinitePlace D,∃ y:w.Completion,y^p=a.val.1 w) ∧ (∀ v∈S,∃ y:v.adicCompletion D,y^p=a.val.2 v) ∧ ∀ v:V,v∉S∪T → a.val.2 v∈v.adicCompletionIntegers D ∧ (a⁻¹).val.2 v∈v.adicCompletionIntegers D}
  let E:=(↑(S∪T):Set V).unit D
  have hu:U≤J:=Subgroup.closure_mono fun _ hx=>hx.2.2
  have he:=(factor j U J hu hlarge)
  change J.comap j=E at him
  change U.comap j=(powMonoidHom p:E→*E).range.map E.subtype at hpow
  rw [hpow,him] at he
  have hleft(H:Subgroup E):(H.map E.subtype).relIndex E=H.index:=by
    change (H.map E.subtype).relIndex E=H.index
    have hmap := Subgroup.relIndex_map_map_of_injective H ⊤ E.subtype_injective
    rw [← E.subtype.range_eq_map, E.range_subtype,Subgroup.relIndex_top_right] at hmap
    exact hmap
  rw [hleft,units D p hp hmu (S∪T),places D p hp hmu S T hpS] at he
  rw [Finset.card_union_of_disjoint hd] at he
  have hexp:2*(Nat.card (InfinitePlace D)+S.card)=Nat.card (InfinitePlace D)+(S.card+T.card)+1:=by omega
  rw [hexp,pow_succ] at he
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) he
end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1.I1

end

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1
section
set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let n:=q.comp (∏ s:Gal(N/D),(a s).toMonoidHom)
   let b:=q.comp ((a g).toMonoidHom / MonoidHom.id Tˣ)
   let k:=b.range.relIndex (n.ker.map q)
   0<k ∧ P.index=Module.finrank D N*k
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
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z)) :=
  fun v1 v2 v3 v4 =>
    (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1.deriveCyclicClassFormation v1 v2.1 (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1.I2.deriveKummerPrimeNorm (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1.I1.deriveKummerSUnitPowerIndex v2.2.1 v2.2.2 v3) v4))

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1

set_option maxHeartbeats 4000000 in
theorem glue : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let n:=q.comp (∏ s:Gal(N/D),(a s).toMonoidHom)
   let b:=q.comp ((a g).toMonoidHom / MonoidHom.id Tˣ)
   let k:=b.range.relIndex (n.ker.map q)
   0<k ∧ P.index=Module.finrank D N*k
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
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z)) :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 h1 h2 h3 h4

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2

section
open NumberField IsDedekindDomain
open scoped TensorProduct NumberField Classical
open scoped NumberField TensorProduct Classical

 

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2
section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
noncomputable section

theorem deriveSupportedIdeleClasses : (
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
) → (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
  (let G:=Gal(N/D)
  ∀ (S:Finset (HeightOneSpectrum (𝓞 N))) (σ:G), (∀ g:G,g∈Subgroup.zpowers σ) →
  let p (g:G):=HeightOneSpectrum.equivOfRingEquiv (NumberField.RingOfIntegers.mapAlgEquiv g).toRingEquiv
  (∀ g w,w∈S ↔ p g w∈S) →
  let U:=(S:Set (HeightOneSpectrum (𝓞 N))).unit N
  let P:=InfinitePlace N ⊕ ↥S
  ∃ (j:MulAction G P),letI:=j; letI:Fintype (MulAction.orbitRel.Quotient G P):=Fintype.ofFinite _
    (∀ g:G,∀ i:InfinitePlace N,g • (Sum.inl i:P)=Sum.inl (g • i)) ∧
    (∀ g:G,∀ s:↥S,Sum.map id Subtype.val (g • (Sum.inr s:P))=Sum.inr (p g s.val)) ∧
    ∃ n b:U→*U,(∀ x:U,((n x).val:N)=∏ g:G,g (x.val:N)) ∧ (∀ x:U,((b x).val:N)=σ (x.val:N)/(x.val:N)) ∧
    let h:=n.range.relIndex b.ker
    let k:=b.range.relIndex n.ker
    0<h ∧ 0<k ∧ h*Nat.card G=k*∏ i:MulAction.orbitRel.Quotient G P,Nat.card (MulAction.stabilizer G i.out)) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let n:=q.comp (∏ s:Gal(N/D),(a s).toMonoidHom)
   let b:=q.comp ((a g).toMonoidHom / MonoidHom.id Tˣ)
   let k:=b.range.relIndex (n.ker.map q)
   0<k ∧ P.index=Module.finrank D N*k
) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let n:=q.comp (∏ s:Gal(N/D),(a s).toMonoidHom)
   let b:=q.comp ((a g).toMonoidHom / MonoidHom.id Tˣ)
   let k:=b.range.relIndex (n.ker.map q)
   0<k ∧ P.index=Module.finrank D N*k
))) := by
  intro units supported D N _ _ _ _ _ _ _ g gen
  exact supported D N g gen (units D N)

end

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2

end

section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2.I2
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
noncomputable section




set_option maxHeartbeats 2400000 in
theorem deriveSupportedIdeleHerbrand : (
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
) → (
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
) → (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let I:=(Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let C:=Tˣ⧸I
   let q:=QuotientGroup.mk' I
   let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   ∀ c:MulDistribMulAction G C,letI:=c; (∀ s:G,∀ z:Tˣ,s•q z=q (a s z)) →
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   ∃ S:Finset (HeightOneSpectrum (𝓞 N)), (∀ s w,w∈S ↔ p s w∈S) ∧
   let U:=(S:Set (HeightOneSpectrum (𝓞 N))).unit N
   let X:=InfinitePlace N ⊕ ↥S
   ∃ u:MulDistribMulAction G U, letI:=u; (∀ s:G,∀ x:U,((s•x).val:N)=s (x.val:N)) ∧
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀ s:G,∀ w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀ s:G,∀ w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   ∃ (J:Type)(j₀:CommGroup J), letI:=j₀; ∃ β:MulDistribMulAction G J, letI:=β
   ∃ (i:U→*J)(j:J→*C),(∀ s:G,∀ x:U,i (s•x)=s•i x) ∧ (∀ s:G,∀ x:J,j (s•x)=s•j x) ∧
   Function.Injective i ∧ Function.Surjective j ∧ i.range=j.ker ∧
   let idx(M:Type)[CommGroup M][MulDistribMulAction G M]:=
    let a(s:G):M→*M:=MulDistribMulAction.toMonoidEnd G M s
    let n:M→*M:=∏ s:G,a s
    let b:=a g / MonoidHom.id M
    (n.range.relIndex b.ker,b.range.relIndex n.ker)
   let v:=idx J
   0<v.1 ∧ 0<v.2 ∧ v.1=v.2*∏ t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
) → (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
  (let G:=Gal(N/D)
  ∀ (S:Finset (HeightOneSpectrum (𝓞 N))) (σ:G), (∀ g:G,g∈Subgroup.zpowers σ) →
  let p (g:G):=HeightOneSpectrum.equivOfRingEquiv (NumberField.RingOfIntegers.mapAlgEquiv g).toRingEquiv
  (∀ g w,w∈S ↔ p g w∈S) →
  let U:=(S:Set (HeightOneSpectrum (𝓞 N))).unit N
  let P:=InfinitePlace N ⊕ ↥S
  ∃ (j:MulAction G P),letI:=j; letI:Fintype (MulAction.orbitRel.Quotient G P):=Fintype.ofFinite _
    (∀ g:G,∀ i:InfinitePlace N,g • (Sum.inl i:P)=Sum.inl (g • i)) ∧
    (∀ g:G,∀ s:↥S,Sum.map id Subtype.val (g • (Sum.inr s:P))=Sum.inr (p g s.val)) ∧
    ∃ n b:U→*U,(∀ x:U,((n x).val:N)=∏ g:G,g (x.val:N)) ∧ (∀ x:U,((b x).val:N)=σ (x.val:N)/(x.val:N)) ∧
    let h:=n.range.relIndex b.ker
    let k:=b.range.relIndex n.ker
    0<h ∧ 0<k ∧ h*Nat.card G=k*∏ i:MulAction.orbitRel.Quotient G P,Nat.card (MulAction.stabilizer G i.out)) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let n:=q.comp (∏ s:Gal(N/D),(a s).toMonoidHom)
   let b:=q.comp ((a g).toMonoidHom / MonoidHom.id Tˣ)
   let k:=b.range.relIndex (n.ker.map q)
   0<k ∧ P.index=Module.finrank D N*k
) := by
  intro exactSeq classes geo D N _ _ _ _ _ _ _ g gen cut
  let G := Gal(N/D)
  let A := AdeleRing (𝓞 D) D
  let T := A ⊗[D] N
  let I := (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
  let C := Tˣ ⧸ I
  let q := QuotientGroup.mk' I
  let a (s:G) := Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
  have obg_17 := classes D N g gen
  obtain ⟨c,compat,idx⟩ := obg_17
  letI : MulDistribMulAction G C := c
  have obg_18 :=
    geo D N g gen c compat
  obtain ⟨S,stable,u,ua,z,pinf,pfin,J,group,action,i,j,hi,hj,hinj,hsur,hker,j0,j1,jprod⟩ := obg_18
  letI : CommGroup J := group
  letI : MulDistribMulAction G J := action
  let U := (S:Set (HeightOneSpectrum (𝓞 N))).unit N
  letI : MulDistribMulAction G U := u
  let X := InfinitePlace N ⊕ ↥S
  letI : MulAction G X := z
  letI : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  have obg_19 := cut S g gen stable
  obtain ⟨z',pinf',pfin',nu,bu,hnu,hbu,hu,ku,units⟩ := obg_19
  have ez : z'=z := by
    apply MulAction.ext
    funext s x
    cases x with
    | inl w => exact (pinf' s w).trans (pinf s w).symm
    | inr w => exact (Function.injective_id.sumMap Subtype.val_injective) ((pfin' s w).trans (pfin s w).symm)
  subst z'
  let aut (M : Type) [CommGroup M] [MulDistribMulAction G M] (s:G) : M →* M := MulDistribMulAction.toMonoidEnd G M s
  let norm (M : Type) [CommGroup M] [MulDistribMulAction G M] : M →* M := ∏ s:G, aut M s
  have norm_apply (M:Type) [CommGroup M] [MulDistribMulAction G M] (x:M) : norm M x=∏ s:G,s • x :=
    MonoidHom.finsetProd_apply (aut M) Finset.univ x
  let cob (M : Type) [CommGroup M] [MulDistribMulAction G M] := aut M g / MonoidHom.id M
  let h (M : Type) [CommGroup M] [MulDistribMulAction G M] := (norm M).range.relIndex (cob M).ker
  let k (M : Type) [CommGroup M] [MulDistribMulAction G M] := (cob M).range.relIndex (norm M).ker
  have n_eq : nu=norm U := by
    ext x
    rw [hnu x]
    change _ = ((Units.coeHom N).comp U.subtype) ((∏ s:G,aut U s) x)
    rw [MonoidHom.finsetProd_apply,map_prod]
    exact Finset.prod_congr rfl (fun s _ => (ua s x).symm)
  have b_eq : bu=cob U := by
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply Units.ext
    rw [hbu x,←ua g x]
    exact (map_div ((Units.coeHom N).comp U.subtype) (g • x) x).symm
  subst nu
  subst bu
  let m := ∏ t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
  change 0<h U at hu
  change 0<k U at ku
  change h U*Nat.card G=k U*m at units
  change h J=k J*m at jprod
  change 0<k J at j1
  have obg_20 := exactSeq G U J C g gen i j hi hj hinj hsur hker hu ku j0 j1
  obtain ⟨c0,c1,bal⟩ := obg_20
  change h J*k U*k C=k J*h U*h C at bal
  have hc : h C=Nat.card G*k C := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos j1 hu)
    calc k J*h U*h C = h J*k U*k C := bal.symm
         _ = k J*(k U*m)*k C := by rw [jprod]; ac_rfl
         _ = k J*h U*(Nat.card G*k C) := by rw [←units]; ac_rfl
  let nn := q.comp (∏ s:G,(a s).toMonoidHom)
  let bb := q.comp ((a g).toMonoidHom / MonoidHom.id Tˣ)
  have nn_eq (w:Tˣ) : nn w=norm C (q w) := by
    calc nn w = ∏ s:G,q (a s w) := by simp only [nn,MonoidHom.comp_apply,MonoidHom.finsetProd_apply,map_prod,MulEquiv.toMonoidHom_eq_coe,MulEquiv.coe_toMonoidHom]; rfl
         _ = ∏ s:G,s • (q w:C) := Finset.prod_congr rfl (fun s _ => (compat s w).symm)
         _ = norm C (q w) := (norm_apply C (q w)).symm
  have bb_eq (w:Tˣ) : bb w=cob C (q w) := by
    change q (a g w / w) = (g • q w) / q w
    rw [map_div,compat]
  have kn : nn.ker.map q=(norm C).ker := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (nn_eq z).symm.trans hz
    · intro hw
      have obg_21 := QuotientGroup.mk'_surjective I w
      obtain ⟨z,rfl⟩ := obg_21
      exact ⟨z,(nn_eq z).trans hw,rfl⟩
  have rb : bb.range=(cob C).range := by
    ext w
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨q z,(bb_eq z).symm⟩
    · rintro ⟨w,rfl⟩
      have obg_22 := QuotientGroup.mk'_surjective I w
      obtain ⟨z,rfl⟩ := obg_22
      exact ⟨z,bb_eq z⟩
  change 0<bb.range.relIndex (nn.ker.map q) ∧ _=Module.finrank D N*bb.range.relIndex (nn.ker.map q)
  rw [rb,kn,←idx,←IsGalois.card_aut_eq_finrank]
  exact ⟨c1,hc⟩

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2.I2

end

section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2.I1
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
noncomputable section



set_option maxHeartbeats 2400000 in
theorem deriveSupportedClassLocalFactors : (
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
) → (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let I:=(Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let C:=Tˣ⧸I
   let q:=QuotientGroup.mk' I
   let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   ∀ c:MulDistribMulAction G C,letI:=c; (∀ s:G,∀ z:Tˣ,s•q z=q (a s z)) →
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   ∃ S:Finset (HeightOneSpectrum (𝓞 N)), (∀ s w,w∈S ↔ p s w∈S) ∧
   let U:=(S:Set (HeightOneSpectrum (𝓞 N))).unit N
   let X:=InfinitePlace N ⊕ ↥S
   ∃ u:MulDistribMulAction G U, letI:=u; (∀ s:G,∀ x:U,((s•x).val:N)=s (x.val:N)) ∧
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀ s:G,∀ w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀ s:G,∀ w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   ∃ (J:Type)(j₀:CommGroup J), letI:=j₀; ∃ β:MulDistribMulAction G J, letI:=β
   ∃ (i:U→*J)(j:J→*C),(∀ s:G,∀ x:U,i (s•x)=s•i x) ∧ (∀ s:G,∀ x:J,j (s•x)=s•j x) ∧
   Function.Injective i ∧ Function.Surjective j ∧ i.range=j.ker ∧
   let idx(M:Type)[CommGroup M][MulDistribMulAction G M]:=
    let a(s:G):M→*M:=MulDistribMulAction.toMonoidEnd G M s
    let n:M→*M:=∏ s:G,a s
    let b:=a g / MonoidHom.id M
    (n.range.relIndex b.ker,b.range.relIndex n.ker)
   let v:=idx J
   0<v.1 ∧ 0<v.2 ∧ v.1=v.2*∏ t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
) := by
  intro support factors D N _ _ _ _ _ _ _ g gen
  dsimp only
  intro c compat
  let G:=Gal(N/D)
  let A:=AdeleRing (𝓞 D) D
  let T:=A⊗[D]N
  let l:=Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom
  let C:=Tˣ⧸l.range
  let q:=QuotientGroup.mk' l.range
  let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
  letI : MulDistribMulAction G C:=c
  have obg_23 := support D N g gen
  obtain ⟨R,S,J,above,ram,integral,hJ,hl,principal,stable,u,ua⟩ := obg_23
  have obg_24 := factors D N g gen R S J above ram integral
  obtain ⟨z,zinf,zfin,β,βa,h,k,e⟩ := obg_24
  let U:=(S:Set (HeightOneSpectrum (𝓞 N))).unit N
  letI : MulDistribMulAction G U:=u
  letI : MulDistribMulAction G J:=β
  let i:U→*J := (l.comp U.subtype).codRestrict J (fun x => by
    change x.val ∈ J.comap l
    rw [principal]
    exact x.property)
  let j:J→*C:=q.comp J.subtype
  refine ⟨S,stable,u,ua,z,zinf,zfin,J,inferInstance,β,i,j,?_,?_,?_,?_,?_,h,k,e⟩
  · intro s x
    apply Subtype.ext
    change l (s • x).val = (s • i x).val
    rw [βa]
    apply Units.ext
    change (1:A) ⊗ₜ[D] ((s•x).val:N) = (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s) ((1:A) ⊗ₜ[D] (x.val:N))
    rw [ua]
    rfl
  · intro s y
    change q (s•y).val=s • q y.val
    rw [βa,compat]
  · intro x y e
    exact Subtype.ext (hl (congrArg Subtype.val e))
  · intro x
    have obg_25 := QuotientGroup.mk'_surjective l.range x
    obtain ⟨y,rfl⟩ := obg_25
    have hy : y∈J⊔l.range:=by rw [hJ]; trivial
    have obg_26 := Subgroup.mem_sup.mp hy
    obtain ⟨t,ht,b,hb,rfl⟩ := obg_26
    refine ⟨⟨t,ht⟩,?_⟩
    change q t=q (t*b)
    have hq:q b=1:= (QuotientGroup.eq_one_iff b).2 hb
    rw [map_mul,hq]
    exact (mul_one (q t)).symm
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (QuotientGroup.eq_one_iff _).mpr ⟨y.val,rfl⟩
    · intro hx
      change q x.val=1 at hx
      have hx' : x.val∈l.range := (QuotientGroup.eq_one_iff x.val).mp hx
      obtain ⟨y,hy⟩:=hx'
      have hyU:y∈U:=by
        change y∈(S:Set (HeightOneSpectrum (𝓞 N))).unit N
        rw [←principal]
        exact (show l y∈J from hy.symm ▸ x.property)
      exact ⟨⟨y,hyU⟩,Subtype.ext hy⟩

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2.I1

end

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2
section
set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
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
   let l:=Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom
   ∃(R:Finset V)(S:Finset W)(J:Subgroup Tˣ),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) ∧
   (∀v:V,v∉R → ∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) ∧
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o v x.val ∧ o v x.inv) ∧
   J⊔l.range=⊤ ∧ Function.Injective l ∧ J.comap l=(S:Set W).unit N ∧ (∀s w,w∈S ↔ p s w∈S) ∧
   let U:=(S:Set W).unit N
   ∃ u:MulDistribMulAction G U,letI:=u; ∀s:G,∀x:U,((s•x).val:N)=s (x.val:N)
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
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let n:=q.comp (∏ s:Gal(N/D),(a s).toMonoidHom)
   let b:=q.comp ((a g).toMonoidHom / MonoidHom.id Tˣ)
   let k:=b.range.relIndex (n.ker.map q)
   0<k ∧ P.index=Module.finrank D N*k
))) :=
  fun v1 v2 v3 v4 =>
    (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2.deriveSupportedIdeleClasses v2.1 (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2.I2.deriveSupportedIdeleHerbrand v1 v2.2 (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2.I1.deriveSupportedClassLocalFactors v3 v4)))

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2

set_option maxHeartbeats 4000000 in
theorem glue : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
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
   let l:=Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom
   ∃(R:Finset V)(S:Finset W)(J:Subgroup Tˣ),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) ∧
   (∀v:V,v∉R → ∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) ∧
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o v x.val ∧ o v x.inv) ∧
   J⊔l.range=⊤ ∧ Function.Injective l ∧ J.comap l=(S:Set W).unit N ∧ (∀s w,w∈S ↔ p s w∈S) ∧
   let U:=(S:Set W).unit N
   ∃ u:MulDistribMulAction G U,letI:=u; ∀s:G,∀x:U,((s•x).val:N)=s (x.val:N)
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
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let n:=q.comp (∏ s:Gal(N/D),(a s).toMonoidHom)
   let b:=q.comp ((a g).toMonoidHom / MonoidHom.id Tˣ)
   let k:=b.range.relIndex (n.ker.map q)
   0<k ∧ P.index=Module.finrank D N*k
))) :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 h1 h2 h3 h4

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.B1

set_option maxHeartbeats 16000000 in
theorem provider : (open _root_.Complex _root_.MeasureTheory _root_.Set in open scoped _root_.Classical _root_.ComplexConjugate in (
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
  let f : ℂ := (4*n:ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n), (χ v:ℂ)*(-conj
    ((a:ℂ)*ζ ((a:ℂ)*(b v:ℂ))-(a:ℂ)^2*ζ (b v:ℂ)))
  ∀ r : ℚ, r≠0 → ((a:ℂ)^2-(a:ℂ))*((r:ℂ)*(ω:ℂ))=U → ∃ c : ℚ, c≠0 ∧ logDeriv G 0=(c:ℂ))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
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
))) → H1 := by
  intro h1 h2
  exact ⟨h1,h2⟩

set_option maxHeartbeats 16000000 in
theorem consumer : H1 → (open _root_.Complex _root_.MeasureTheory _root_.Set in open scoped _root_.Classical _root_.ComplexConjugate in (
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
  let f : ℂ := (4*n:ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n), (χ v:ℂ)*(-conj
    ((a:ℂ)*ζ ((a:ℂ)*(b v:ℂ))-(a:ℂ)^2*ζ (b v:ℂ)))
  ∀ r : ℚ, r≠0 → ((a:ℂ)^2-(a:ℂ))*((r:ℂ)*(ω:ℂ))=U → ∃ c : ℚ, c≠0 ∧ logDeriv G 0=(c:ℂ))) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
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
))) := by
  intro h
  exact h
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.B1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.B2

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
        Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val)) → H2 := by
  intro h1 h2 h3
  unfold H2
  intro idx
  refine ⟨h1,?_⟩
  intro D N _ _ _ _ _ _ _ G V W E F l κ
  refine ⟨fun g hg => h2 D N g hg,?_⟩
  intro hc
  have : IsAbelianGalois D N := { }
  exact h3 D N

set_option maxHeartbeats 16000000 in
theorem consumer : H2 → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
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
  unfold H2 at h
  refine ⟨h.1,?_,?_⟩
  · intro D N _ _ _ _ _ _ _ g hg
    exact (h.2 D N).1 g hg
  · intro D N _ _ _ _ _ _ _
    exact (h.2 D N).2 inferInstance
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.B2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.B3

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
))) → H3 := by
  intro h1 h2
  unfold H3
  intro K L _ _ _ _ _ _ A T V
  refine ⟨h2.1 K L,fun p hp hr => ⟨h2.2.1 K p hp hr,h2.2.2 K p hp hr⟩,?_⟩
  intro _ σ hσ G
  exact ⟨fun S => h1.1 K L S σ hσ,h1.2 K L σ hσ⟩

set_option maxHeartbeats 16000000 in
theorem consumer : H3 → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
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
  unfold H3 at h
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.B3

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.B4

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
))) → H4 := by
  intro h1 h2
  unfold H4
  intro D _ _ E _ _ p hp hr V A U split unram
  exact ⟨fun hX => h1 hX D E hp hr,h2 D E hp hr⟩

set_option maxHeartbeats 16000000 in
theorem consumer : H4 → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.TensorProduct _root_.NumberField _root_.Classical in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.TensorProduct _root_.Classical in (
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
  unfold H4 at h
  exact ⟨fun hX D _ _ E _ _ hp hr => (h D E hp hr).1 hX,
    fun D _ _ E _ _ hp hr => (h D E hp hr).2⟩
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.B4

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.B0

set_option maxHeartbeats 16000000 in
theorem provider : (open _root_.Complex _root_.MeasureTheory _root_.Set in open scoped _root_.Classical _root_.ComplexConjugate in (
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
  let f : ℂ := (4*n:ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n), (χ v:ℂ)*(-conj
    ((a:ℂ)*ζ ((a:ℂ)*(b v:ℂ))-(a:ℂ)^2*ζ (b v:ℂ)))
  ∀ r : ℚ, r≠0 → ((a:ℂ)^2-(a:ℂ))*((r:ℂ)*(ω:ℂ))=U → ∃ c : ℚ, c≠0 ∧ logDeriv G 0=(c:ℂ))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField _root_.IsMulCommutative in (
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  ∀ (v : HeightOneSpectrum (𝓞 D)) (t : HeightOneSpectrum (𝓞 N)),
    t.asIdeal.LiesOver v.asIdeal → t.asIdeal.ramificationIdx (𝓞 D) = 1 →
    let V := v.adicCompletion D
    ∀ f : V →+* t.adicCompletion N, Continuous f →
      (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) →
      letI : Algebra V (t.adicCompletion N) := f.toAlgebra
      ∀ u : (𝓞 D)ˣ, ∃ y : (t.adicCompletion N)ˣ,
        Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val)) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.H2 := by
  intro h1 h2 h3
  exact ⟨h1,h2,h3⟩

set_option maxHeartbeats 16000000 in
theorem consumer : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.H2 → (open _root_.Complex _root_.MeasureTheory _root_.Set in open scoped _root_.Classical _root_.ComplexConjugate in (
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
  let f : ℂ := (4*n:ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n), (χ v:ℂ)*(-conj
    ((a:ℂ)*ζ ((a:ℂ)*(b v:ℂ))-(a:ℂ)^2*ζ (b v:ℂ)))
  ∀ r : ℚ, r≠0 → ((a:ℂ)^2-(a:ℂ))*((r:ℂ)*(ω:ℂ))=U → ∃ c : ℚ, c≠0 ∧ logDeriv G 0=(c:ℂ))) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z)) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField _root_.IsMulCommutative in (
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
  exact h
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.B0

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.H2 :=
  fun h1 h2 h3 h4 =>
    B0.provider (B1.consumer h1).1 (G1.glue (G2.glue (B2.consumer h2).1 (B3.consumer h3).1 (B1.consumer h1).2 (B2.consumer h2).2.1) (B3.consumer h3).2 (B4.consumer h4).1 (B4.consumer h4).2) (B2.consumer h2).2.2

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1
