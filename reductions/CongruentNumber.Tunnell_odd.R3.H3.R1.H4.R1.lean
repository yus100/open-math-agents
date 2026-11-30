import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1
import Mathlib

/-!
# The one-prime norm obstruction
A point of infinite order gives a depth in the Gaussian division tower at which a local norm from a Kummer extension has vanishing linear coefficient. Global reciprocity supplies those local norms for every global unit when the extension can ramify at only one finite prime.

# Detection on the first principal units
A sufficiently deep division field provides a tame eigencharacter on the integral units of the first completion. The filtration by powers of its maximal ideal detects a unit ratio with nonzero first coefficient.

Global Artin reciprocity says that the product of the local symbols of a principal
idele is one. Unramified extensions of local fields have surjective norm on units.
For a global unit over a totally imaginary base, these facts leave only the
specified finite place in the product.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
set_option maxHeartbeats 1200000 in
theorem st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 : ∃ B : Prop, B = (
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
      ((u₀:O):L)=e (algebraMap K T b) → maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} →
    let V:=v.adicCompletion D;
    ¬∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
      Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
      letI:Algebra V (t.adicCompletion N):=f.toAlgebra;
      ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=(x.val.val:V)) := ⟨_, rfl⟩

theorem st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2 : ∃ B : Prop, B = (
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v:HeightOneSpectrum (𝓞 D)),
  (∀ i:InfinitePlace D,i.IsComplex) →
  (∀ s:HeightOneSpectrum (𝓞 D),s≠v → ∀ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver s.asIdeal →
    t.asIdeal.ramificationIdx (𝓞 D)=1) →
  ∀ x:(𝓞 D)ˣ,let V:=v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (algebraMap D V c)=algebraMap N (t.adicCompletion N) (algebraMap D N c)) ∧
    letI:Algebra V (t.adicCompletion N):=f.toAlgebra
    ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=algebraMap D V x.val.val) := ⟨_, rfl⟩

set_option maxHeartbeats 9600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1 : st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.choose → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.choose → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H4 := by
  intro x1 x2
  replace x1 := (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.choose_spec).mp x1
  replace x2 := (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.choose_spec).mp x2
  revert x2
  revert x1
  intro geometric reciprocity
  refine fun n hn M h₁ h₂ P hP => ?_
  obtain ⟨B,hB⟩:=geometric n hn M h₁ h₂ P hP
  refine ⟨B,?_⟩
  intro p hp hb hm hg q hq witness
  obtain ⟨hT,w,z,hz,he,a,b,⟨u,u₀,hu,h₀,hspan⟩,upper⟩:=witness
  obtain ⟨r,h,hd,v,N,hfield,hN,g,fd,ab,complex,unramified,obstruct⟩:=
    hB p hp hb hm hg q hq hT w z hz he
  obtain ⟨h',x,hx⟩:=upper r
  exact obstruct x b u u₀ (hx ▸ hu) h₀ hspan (@reciprocity _ N _ hd hfield hN g fd ab v complex unramified x)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
set_option maxHeartbeats 1200000 in
def H1 : Prop :=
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
      Nonempty (ResidueField O≃+*ZMod p) ∧ (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) ∧
      maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
      (∃ v:Oˣ,χ v≠0) ∧ (∀ v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0

section
end

def H2 : Prop :=
  ∀ (O:Type) [CommRing O] [IsDomain O] [IsLocalRing O] (p:ℕ),p.Prime → p≠2 →
  ∀ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
    Nonempty (ResidueField O≃+*ZMod p) → (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) →
    maximalIdeal O=Ideal.span {τ} → δ τ-k*τ∈maximalIdeal O^2 → orderOf (k:ZMod p)=p-1 →
    (∃v:Oˣ,χ v≠0) → (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) →
    ∀u u₀:Oˣ,maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} → χ (u/u₀)≠0

section
end

set_option maxHeartbeats 9600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1 : H1 → H2 → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.choose := by
  intro x1 x2
  refine (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.choose_spec).mpr ?_
  revert x2
  revert x1
  intro geometry detection
  refine fun n hn M h₁ h₂ P hP => ?_
  obtain ⟨B,hB⟩:=geometry n hn M h₁ h₂ P hP
  refine ⟨B,?_⟩
  intro p hp hb hmod good q hq
  dsimp only
  intro hT w z hz he
  obtain ⟨r,le,hd,v,N,field,hN,g,fd,ab,hC,hu,detect⟩:=hB p hp hb hmod good q hq hT w z hz he
  refine ⟨r,le,hd,v,N,field,hN,g,fd,ab,hC,hu,?_⟩
  intro x b u u₀ h h₀ hspan localNorm
  obtain ⟨τ,δ,k,χ,ρ,power,uniformizer,tangent,ord,nonzero,eigen,kernel⟩:=detect x b u u₀ h h₀ localNorm
  exact detection _ p hp (by omega) τ δ k χ ρ power uniformizer tangent ord nonzero eigen u u₀ hspan kernel

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1
section
open NumberField IsDedekindDomain
open scoped Classical NumberField IsMulCommutative
def H3 : Prop :=
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  (∀ i : InfinitePlace D, i.IsComplex) →
  ∃ σ : HeightOneSpectrum (𝓞 D) → (𝓞 D)ˣ → Gal(N/D),
    (∀ u, ∏ᶠ v, σ v u = 1) ∧
    ∀ v : HeightOneSpectrum (𝓞 D), let V := v.adicCompletion D
      ∃ t : HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧
        ∃ f : V →+* t.adicCompletion N, Continuous f ∧
          (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) ∧
          letI : Algebra V (t.adicCompletion N) := f.toAlgebra
          ∀ u : (𝓞 D)ˣ, σ v u = 1 ↔ ∃ y : (t.adicCompletion N)ˣ,
            Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val

section
end

def H4 : Prop :=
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

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1 : H3 → H4 → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.choose := by
  intro x1 x2
  refine (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.choose_spec).mpr ?_
  revert x2
  revert x1
  intro symbols units D N _ _ _ _ _ _ _ v complex unramified x
  obtain ⟨σ, product, kernel⟩ := symbols D N complex
  have outside (s : HeightOneSpectrum (𝓞 D)) (hs : s ≠ v) : σ s x = 1 := by
    obtain ⟨t, ht, f, hf, hc, norm⟩ := kernel s
    exact (norm x).2 (units D N s t ht (unramified s hs t ht) f hf hc x)
  obtain ⟨t, ht, f, hf, hc, norm⟩ := kernel v
  refine ⟨t, ht, f, hf, hc, (norm x).1 ?_⟩
  exact (finprod_eq_single (fun s => σ s x) v outside).symm.trans (product x)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1.H4 :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1 h1 h2) (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1 h3 h4)

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H4_R1
