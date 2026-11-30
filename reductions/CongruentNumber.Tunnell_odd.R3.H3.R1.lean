import OMAReductions.R_CongruentNumber_Tunnell_odd_R3
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib

/-!
# The Gaussian zeta trace at the central point

The analytic continuation of the Euler product determines a finite trace of
regularized Weierstrass zeta values on the square lattice. The arithmetic
step says that for a congruent-number curve with a point of infinite order,
a rational multiple of the real period giving this trace must vanish.

# The first derivative of the translated elliptic unit

Integer multiplication on the period lattice expresses the finite zeta trace
as a logarithmic derivative of a product of Weierstrass functions. The
arithmetic input excludes a nonzero rational derivative in the presence
of a point of infinite order on the congruent-number curve.

# Universal elliptic-unit norms in the Gaussian division fields

The coordinates of the primitive point with complex parameter ω/qʳ generate
the r-th division field. A nonzero rational logarithmic derivative produces,
at arbitrarily large split primes, a unit of the first field which is a norm
of a unit at every higher level. Its difference from a ground-field value
generates the local maximal ideal. A rational point of infinite order excludes
that combination for all sufficiently large primes.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1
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

theorem st_H2_R1_H2_R1_H2 : ∃ B : Prop, B = (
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
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) →
    ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
    ∀ r : ℚ, (a^2-a)*((r:ℂ)*(((∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹):ℝ):ℂ))=U → r=0) := ⟨_, rfl⟩

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1 : H1 → st_H2_R1_H2_R1_H2.choose → OMA.R_CongruentNumber_Tunnell_odd_R3.H3 := by
  intro x1 x2
  replace x2 := (st_H2_R1_H2_R1_H2.choose_spec).mp x2
  revert x2
  revert x1
  intro htrace hrank n hsq hmod hex P hP L hL r hR
  have hn : 0<n := by omega
  have hn2 : 1<n := by omega
  have h := htrace n hn L hL.1 hL.2
  rw [hR] at h
  have hr := hrank n hn hmod ⟨hsq,hn2⟩ P hP r h
  refine ⟨0,fun _ _ _ _ _ _ => ?_⟩
  simp [hr]

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1
section
open Complex MeasureTheory Set
open scoped Classical ComplexConjugate
lemma square_period (x : ℝ) (hx : x≠0) : ∃ M : PeriodPair, M.ω₁=(x:ℂ) ∧ M.ω₂=I*(x:ℂ) := by
  refine ⟨⟨(x:ℂ),I*(x:ℂ),?_⟩,rfl,rfl⟩
  apply LinearIndependent.pair_iff.mpr
  intro u v h
  have hr:=congrArg re h
  have hi:=congrArg im h
  simp [Complex.mul_re,Complex.mul_im,hx] at hr hi
  exact ⟨hr,hi⟩

def H2 : Prop :=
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
  ∀ r : ℚ, r≠0 → ((a:ℂ)^2-(a:ℂ))*((r:ℂ)*(ω:ℂ))=U → ∃ c : ℚ, c≠0 ∧ logDeriv G 0=(c:ℂ)

section
end

theorem st_H2_R1_H2_R1_H2_R1_H2 : ∃ B : Prop, B = (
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
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point,
    ¬IsOfFinAddOrder P → ¬(∃ c : ℚ, c≠0 ∧ logDeriv G 0=(c:ℂ))) := ⟨_, rfl⟩

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1 : H2 → st_H2_R1_H2_R1_H2_R1_H2.choose → st_H2_R1_H2_R1_H2.choose := by
  intro x1 x2
  replace x2 := (st_H2_R1_H2_R1_H2_R1_H2.choose_spec).mp x2
  refine (st_H2_R1_H2_R1_H2.choose_spec).mpr ?_
  revert x2
  revert x1
  intro hG hP
  refine fun n hn h8 hlarge P hInf r hv => ?_
  by_contra hr
  have hpos:=TunnellCoates.realPeriod_pos (show (0:ℝ)<n by exact_mod_cast hn)
  obtain ⟨M,h₁,h₂⟩:=square_period _ hpos.ne'
  exact hP n hn M h₁ h₂ h8 hlarge P hInf (hG n hn M h₁ h₂ r hr hv)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1
section
open Complex NumberField IsDedekindDomain IntermediateField IsLocalRing Set MeasureTheory
open scoped Classical NumberField
def H3 : Prop :=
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
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → ∀ c : ℚ, c≠0 → logDeriv G 0=(c:ℂ) → ∀ B : ℕ,
  ∃ p : ℕ, p.Prime ∧ B<p ∧ 3<p ∧ p%4=1 ∧ ¬p∣2*n ∧ ∃ q : GaussianInt, q.norm.natAbs=p ∧
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r : ℕ) :=
    let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  let T:=A 1
  let V (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F) :=
    let O:=v.adicCompletionIntegers F
    let L:=v.adicCompletion F
    ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
      maximalIdeal O=Ideal.span {(u:O)-(b:O)}
  ∃ hT : NumberField T, letI:=hT;
    ∃ (w : HeightOneSpectrum (𝓞 T)) (z : 𝓞 T), z∈w.asIdeal ∧ (((z:T):Ω):ℂ)=(q:ℂ) ∧
    ∃ (a : (𝓞 T)ˣ) (b : K), @V T _ hT w a.val.val (algebraMap K T b) ∧
      ∀ r : ℕ, ∃ h : T≤A (r+1), letI : Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra;
        ∃ x : (𝓞 (A (r+1)))ˣ, Algebra.norm T x.val.val=a.val.val

section
end

def H4 : Prop :=
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p → ¬(
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r : ℕ) :=
    let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  let T:=A 1
  let V (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F) :=
    let O:=v.adicCompletionIntegers F
    let L:=v.adicCompletion F
    ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
      maximalIdeal O=Ideal.span {(u:O)-(b:O)}
  ∃ hT : NumberField T, letI:=hT;
    ∃ (w : HeightOneSpectrum (𝓞 T)) (z : 𝓞 T), z∈w.asIdeal ∧ (((z:T):Ω):ℂ)=(q:ℂ) ∧
    ∃ (a : (𝓞 T)ˣ) (b : K), @V T _ hT w a.val.val (algebraMap K T b) ∧
      ∀ r : ℕ, ∃ h : T≤A (r+1), letI : Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra;
        ∃ x : (𝓞 (A (r+1)))ˣ, Algebra.norm T x.val.val=a.val.val)

section
end

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1 : H3 → H4 → st_H2_R1_H2_R1_H2_R1_H2.choose := by
  intro x1 x2
  refine (st_H2_R1_H2_R1_H2_R1_H2.choose_spec).mpr ?_
  revert x2
  revert x1
  intro production exclusion
  refine fun n hn M h₁ h₂ hmod hlarge P hP ⟨c,hc,hder⟩ => ?_
  obtain ⟨B,hB⟩:=exclusion n hn M h₁ h₂ P hP
  obtain ⟨p,hp,hb,_,hs,hg,q,hq,witness⟩:=production n hn M h₁ h₂ hmod hlarge c hc hder B
  exact hB p hp hb hs hg q hq witness

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3.H3 :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1 h1 (step_H2_R1_H2_R1_H2_R1 h2 (step_H2_R1_H2_R1_H2_R1_H2_R1 h3 h4))

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1
