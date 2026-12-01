import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1
import Mathlib

/-!
# The first Gaussian division completion
The residue of the first division completion is the prime field. At ramification degree p−1 the pth-power map on first principal units reaches the pth principal units. The remaining character construction supplies the tame action and the unit in its kernel.

The local Artin map identifies the norm quotient of a finite abelian extension with its Galois group and respects conjugation. The geometric argument applies that identification to the cyclic translation group of a division lift.

# Hensel lifting at the first Gaussian division prime
Writing p=uτ^(p−1) converts the pth-power equation to a polynomial over the residue field. The signed residue condition makes its linear coefficient invertible and supplies a root mod τ which lifts.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
set_option maxHeartbeats 1200000 in
theorem st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1 : ∃ B : Prop, B = (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p →
  let K:=ℚ⟮I⟯;
  let Ω:=algebraicClosure K ℂ;
  let A (r : ℕ) := (let t:=M.ω₁/(q:ℂ)^r;
                    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val);
  let T:=A 1;
  ∀ hT:NumberField T, letI:=hT;
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T), z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T; let L:=w.adicCompletion T; let e (x:T):L:=x;
  ∃ (r:ℕ) (h:T≤A (r+1)), let D:=A (r+1);
    letI : Algebra T D:=(IntermediateField.inclusion h).toAlgebra;
    ∃ hd:NumberField D, letI:=hd;
    ∃ (v:HeightOneSpectrum (𝓞 D)) (N:Type) (hn:Field N), letI:=hn;
    ∃ hN:NumberField N, letI:=hN;
    ∃ g:Algebra D N, letI:=g;
    FiniteDimensional D N ∧ IsAbelianGalois D N ∧ (∀ i:InfinitePlace D,i.IsComplex) ∧
    (∀ s:HeightOneSpectrum (𝓞 D),s≠v → ∀ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver s.asIdeal →
      t.asIdeal.ramificationIdx (𝓞 D)=1) ∧
    ∀ (x:(𝓞 D)ˣ) (b:K),
    ∀ u u₀:Oˣ, ((u:O):L)=e (Algebra.norm T x.val.val) →
      ((u₀:O):L)=e (algebraMap K T b) →
    let V:=v.adicCompletion D;
    (∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
      Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
      letI:Algebra V (t.adicCompletion N):=f.toAlgebra;
      ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=(x.val.val:V)) →
    ∃ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
      maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
      (∃ v:Oˣ,χ v≠0) ∧ (∀ v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0) := ⟨_, rfl⟩

theorem st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2 : ∃ B : Prop, B = (
  ∀ (n:ℕ),0<n → ∀ M:PeriodPair,
  let ω:ℝ:=∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹
  M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ p:ℕ,p.Prime → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let t:=M.ω₁/(q:ℂ)^1
  let T:=(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  ∀ hT:NumberField T,letI:=hT
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T),z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T
  Nonempty (ResidueField O≃+*ZMod p) ∧
    ∀τ:O,maximalIdeal O=Ideal.span {τ} → ∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) := ⟨_, rfl⟩

set_option maxHeartbeats 41600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 : st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.choose → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.choose → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H1 := by
  intro x1 x2
  replace x1 := (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.choose_spec).mp x1
  replace x2 := (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.choose_spec).mp x2
  revert x2
  revert x1
  intro character residue
  refine fun n hn M h₁ h₂ P hP => ?_
  have obt_1 := character n hn M h₁ h₂ P hP
  obtain ⟨B,hB⟩ := obt_1
  refine ⟨B,?_⟩
  refine fun p hp hb hm hg q hq hT w z hz he => ?_
  have obt_2 := residue n hn M h₁ h₂ p hp hm hg q hq hT w z hz he
  obtain ⟨ρ,powers⟩ := obt_2
  have data:=hB p hp hb hm hg q hq hT w z hz he
  obtain ⟨r,le,hd,v,N,field,hN,g,fd,ab,hC,hu,detect⟩:=data
  refine ⟨r,le,hd,v,N,field,hN,g,fd,ab,hC,hu,?_⟩
  refine fun x b u u₀ h h₀ norm => ?_
  have obt_3 := detect x b u u₀ h h₀ norm
  obtain ⟨τ,δ,k,χ,m,tangent,ord,nonzero,eigen,kernel⟩ := obt_3
  exact ⟨τ,δ,k,χ,ρ,powers τ m,m,tangent,ord,nonzero,eigen,kernel⟩

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1
section
open Set hiding inclusion
open MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
open Complex
open Complex
set_option maxHeartbeats 2200000 in
def H1 : Prop :=
  ∀(F:Type)[Field F][NumberField F](w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F
  ∀(Y:Type)[Field Y][Algebra L Y][FiniteDimensional L Y][IsAbelianGalois L Y],
  ∃ f:Lˣ→*Gal(Y/L),Function.Surjective f ∧ f.ker=(Units.map (Algebra.norm L (S:=Y))).range ∧
  ∀(d:L≃+*L)(s:Y≃+*Y),(∀z,Valued.v (d z)=Valued.v z) → (∀z:L,s (algebraMap L Y z)=algebraMap L Y (d z)) →
  ∀(u:Lˣ)(z:Y),s (f u z)=f (Units.map d.toMonoidHom u) (s z)

section
end

set_option maxHeartbeats 2200000 in
def H2 : Prop :=
  (∀(F:Type)[Field F][NumberField F](w:HeightOneSpectrum (𝓞 F)),let L:=w.adicCompletion F
  ∀(Y:Type)[Field Y][Algebra L Y][FiniteDimensional L Y][IsAbelianGalois L Y],
  ∃ f:Lˣ→*Gal(Y/L),Function.Surjective f ∧ f.ker=(Units.map (Algebra.norm L (S:=Y))).range ∧
  ∀(d:L≃+*L)(s:Y≃+*Y),(∀z,Valued.v (d z)=Valued.v z) → (∀z:L,s (algebraMap L Y z)=algebraMap L Y (d z)) →
  ∀(u:Lˣ)(z:Y),s (f u z)=f (Units.map d.toMonoidHom u) (s z)) →
  ∀ n:ℕ,0<n → ∀ M:PeriodPair,M.ω₁=((∫ x in Ioi (n:ℝ),(Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹):ℝ) → M.ω₂=I*M.ω₁ →
  (∃ P:(⟨0,0,0,-(n:ℚ)^2,0⟩:WeierstrassCurve ℚ).toAffine.Point,¬IsOfFinAddOrder P) →
  ∃ B:ℕ,∀ p>B,p.Prime → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let K:=ℚ⟮I⟯;let Ω:=algebraicClosure K ℂ
  let A(r:ℕ):=(let t:=M.ω₁/(q:ℂ)^r;(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap Ω.val)
  let T:=A 1;∀hT:NumberField T,letI:=hT
  ∀(w:HeightOneSpectrum (𝓞 T))(z:𝓞 T),z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T;let L:=w.adicCompletion T
  ∃(r:ℕ)(h:T≤A (r+1)),let D:=A (r+1);letI:Algebra T D:=(inclusion h).toAlgebra
  ∃ hD:NumberField D,letI:=hD
  ∃(v:HeightOneSpectrum (𝓞 D))(N:IntermediateField D Ω)(hN:NumberField N),letI:=hN
  IsAbelianGalois D N ∧
  (∀i:HeightOneSpectrum (𝓞 D),i≠v → ∀j:HeightOneSpectrum (𝓞 N),j.asIdeal.LiesOver i.asIdeal → j.asIdeal.ramificationIdx (𝓞 D)=1) ∧
  ∀(x:(𝓞 D)ˣ)(b:K)(u u₀:Oˣ),((u:O):L)=(Algebra.norm T x.val.val:L) → ((u₀:O):L)=((algebraMap K T b:T):L) →
  let V:=v.adicCompletion D
  (∃t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃f:V→+*t.adicCompletion N,Continuous f ∧
    (∀c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧ letI:Algebra V (t.adicCompletion N):=f.toAlgebra
    ∃y:t.adicCompletion N,Algebra.norm V y=(x.val.val:V)) →
  ∃(τ:O)(δ:O≃+*O)(k:ℕ)(χ:Additive Oˣ→+ZMod p),maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
   (∃v:Oˣ,χ v≠0) ∧ (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0

section
end

set_option maxHeartbeats 36800000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 : H1 → H2 → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.choose := by
  intro x1 x2
  refine (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.choose_spec).mpr ?_
  revert x2
  revert x1
  intro reciprocity geom
  refine fun n hn M h₁ h₂ P hP => ?_
  have hper:M.ω₂=I*M.ω₁:=h₂.trans (congrArg (fun z:ℂ=>I*z) h₁).symm
  have obt_4 := geom reciprocity n hn M h₁ hper ⟨P,hP⟩
  obtain ⟨B,choose⟩ := obt_4
  refine ⟨B,fun p hp hB hs hg q hq hT w z hz he=>?_⟩
  have obt_5 := choose p hB hp hs hg q hq hT w z hz he
  obtain ⟨r,h,hD,v,N,hN,ab,un,detect⟩ := obt_5
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A(r:ℕ):=(let t:=M.ω₁/(q:ℂ)^r;(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap Ω.val)
  let T:=A 1
  let D:=A (r+1)
  letI:NumberField D:=hD
  letI:NumberField N:=hN
  have fd:FiniteDimensional D N:=Module.Finite.of_restrictScalars_finite ℚ D N
  have pure (j:InfinitePlace D):j.IsComplex:=by
    let i:K:=⟨I,subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    have hh : i^2= -1 := K.val.injective I_sq
    apply InfinitePlace.not_isReal_iff_isComplex.mp
    intro real
    let f:K→+*ℝ:=(InfinitePlace.embedding_of_isReal real).comp (algebraMap K D)
    have e:=congrArg f hh
    simp only [map_pow,map_neg,map_one] at e
    nlinarith [sq_nonneg (f i)]
  refine ⟨r,h,hD,v,N,inferInstance,hN,inferInstance,fd,ab,pure,un,?_⟩
  refine fun x b u u₀ he₁ he₀ hloc=>?_
  apply detect x b u u₀ he₁ he₀
  obtain ⟨t,hv,g,hg,hc,y,hy⟩:=hloc
  exact ⟨t,hv,g,hg,hc,(y:t.adicCompletion N),hy⟩

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
def H3 : Prop :=
  ∀ (n:ℕ),0<n → ∀ M:PeriodPair,
  let ω:ℝ:=∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹
  M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ p:ℕ,p.Prime → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let t:=M.ω₁/(q:ℂ)^1
  let T:=(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  ∀ hT:NumberField T,letI:=hT
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T),z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T
  HenselianLocalRing O ∧ Nonempty (ResidueField O≃+*ZMod p) ∧
    ∃ (τ:O) (u:Oˣ),maximalIdeal O=Ideal.span {τ} ∧ (u:O)*τ^(p-1)=(p:O) ∧ residue O (u:O)≠ -1

section
end

def H4 : Prop :=
  ∀ (O:Type) [CommRing O] [IsDomain O] [HenselianLocalRing O] (p:ℕ),p.Prime →
  Nonempty (ResidueField O≃+*ZMod p) →
  ∀ (s:O) (u:Oˣ),maximalIdeal O=Ideal.span {s} → (u:O)*s^(p-1)=(p:O) → residue O (u:O)≠ -1 →
  ∀t:O,maximalIdeal O=Ideal.span {t} → ∀c:O,∃y:O,(1+t*y)^p=1+t^p*c

section
end

set_option maxHeartbeats 12800000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1 : H3 → H4 → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.choose := by
  intro x1 x2
  refine (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.choose_spec).mpr ?_
  revert x2
  revert x1
  intro first lifting
  refine fun n hn M h₁ h₂ p hp hm good q hq hT w z hz he => ?_
  have obt_6 := first n hn M h₁ h₂ p hp hm good q hq hT w z hz he
  obtain ⟨hensel,ρ,s,u,hs,hu,hr⟩ := obt_6
  letI:=hensel
  exact ⟨ρ,lifting _ p hp ρ s u hs hu hr⟩

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H1 :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 h1 h2) (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1 h3 h4)

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1
