-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.lean of this repository (pull request 8671); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean of this repository (pull request 8502); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean of this repository (pull request 8496); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean of this repository (pull request 8494); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1
import Mathlib

/-!
The signed division product takes integral unit values at all torsion translates of order coprime to its conductor. The norm construction uses these global units at the levels of the Gaussian division tower.

The primitive Gaussian division fields have the cyclotomic degrees. At the first level the local parameter of a primitive affine point generates the maximal ideal. The rational derivative selects large split primes where evaluation at such a point gives a unit with a nonzero first-order difference and a global norm from every higher level.

The ordinary formal division equation has a primitive root whose degree is φ(pʳ) and whose φ(pʳ)-th power is p times a unit. Its corresponding affine point has exact primary order. Comparing the local parameter degree and the global Gaussian division degree identifies the analytic fields and the uniformizer at the first place.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1_H1_R1
section
open Complex NumberField IsDedekindDomain IntermediateField IsLocalRing Set MeasureTheory
open scoped Classical NumberField
def H1 : Prop :=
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
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → ∀ (m:ℕ), 0 < m → (4*n).Coprime (a*m) → ∀ z:ℂ, (m:ℂ)*z∈M.lattice →
    ∃ u:(𝓞 (algebraicClosure ℚ ℂ))ˣ, ((u.val.val:algebraicClosure ℚ ℂ):ℂ)=G z

section
end

theorem st_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2 : ∃ B : Prop, B = (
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
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → (∀ (m:ℕ), 0 < m → (4*n).Coprime (a*m) → ∀ z:ℂ, (m:ℂ)*z∈M.lattice →
    ∃ u:(𝓞 (algebraicClosure ℚ ℂ))ˣ, ((u.val.val:algebraicClosure ℚ ℂ):ℂ)=G z) → ∀ c : ℚ, c≠0 → logDeriv G 0=(c:ℂ) → ∀ B : ℕ,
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
        ∃ x : (𝓞 (A (r+1)))ˣ, Algebra.norm T x.val.val=a.val.val) := ⟨_, rfl⟩

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1 : H1 → st_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.choose → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.H1 := by
  intro x1 x2
  replace x2 := (st_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.choose_spec).mp x2
  revert x2
  revert x1
  intro integrality production
  refine fun n hn M h₁ h₂ hmod hlarge => ?_
  exact production n hn M h₁ h₂ hmod hlarge (integrality n hn M h₁ h₂ hmod hlarge)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1_H1_R1
section
open Complex NumberField IsDedekindDomain IntermediateField IsLocalRing Set MeasureTheory
open scoped Classical NumberField
theorem st_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1 : ∃ B : Prop, B = (
  ∀ (n:ℕ),0<n → let ω:ℝ:=∫ x in Ioi (n:ℝ),(Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹
  ∀ M:PeriodPair,M.ω₁=ω → M.ω₂=I*ω → ∀ p:ℕ,p.Prime → 3<p → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r:ℕ):=let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap Ω.val
  let T:=A 1
  (∀ r:ℕ,@Module.finrank K (A (r+1)) _ _ (IntermediateField.module' (A (r+1)))=(p^(r+1)).totient) ∧ ∃ hT:NumberField T,letI:=hT; ∃ (w:HeightOneSpectrum (𝓞 T)) (k:𝓞 T),k∈w.asIdeal ∧ (((k:T):Ω):ℂ)=q ∧
  let O:=w.adicCompletionIntegers T
  let L:=w.adicCompletion T
  let t:=M.ω₁/(q:ℂ)
  ∃ (x y:T) (f:T→ₐ[K]ℂ) (s h:O),f x=M.weierstrassP t ∧ f y=M.derivWeierstrassP t/2 ∧
    h-1∈maximalIdeal O ∧ maximalIdeal O=Ideal.span {s} ∧
    algebraMap T L x=1/((s:L)^2*h) ∧ algebraMap T L y= -1/((s:L)^3*h)) := ⟨_, rfl⟩

def H4 : Prop :=
  ∀ (n:ℕ) (hn:0<n),
  letI:NeZero (4*n):=⟨by omega⟩
  let ω:ℝ:=∫ x in Ioi (n:ℝ),(Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹
  ∀ M:PeriodPair,M.ω₁=ω → M.ω₂=I*ω →
  let a:=1+3*(4*n)
  let b (v:ZMod (4*n)×ZMod (4*n)):GaussianInt:=⟨v.1.val,v.2.val⟩
  let χ (v:ZMod (4*n)×ZMod (4*n)):ℤ:=let m:=(b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt)∣b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  let t (j:Fin a×Fin a):ℂ:=(j.1.val*M.ω₁+j.2.val*M.ω₂)/a
  let D z:=∏ j ∈ Finset.univ.filter (fun j=>t j∉M.lattice),(M.weierstrassP z-M.weierstrassP (t j))
  let G z:=∏ v ∈ Finset.univ.filter (fun v=>χ v≠0),D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → (∀ (m:ℕ) (z:ℂ),0 < m → (4*n).Coprime (a*m) → (m:ℂ)*z∈M.lattice →
    ∃ u:(𝓞 (algebraicClosure ℚ ℂ))ˣ,(u.val.val.val:ℂ)=G z) → ∀ c:ℚ,c≠0 → logDeriv G 0=c → ∀ B:ℕ,
  ∃ p:ℕ,p.Prime ∧ B<p ∧ 3<p ∧ p%4=1 ∧ ¬p∣2*n ∧ ∃ q:GaussianInt,q.norm.natAbs=p ∧
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r:ℕ):=let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap Ω.val
  let T:=A 1
  (∀ r:ℕ,@Module.finrank K (A (r+1)) _ _ (IntermediateField.module' (A (r+1)))=(p^(r+1)).totient) → ∀ hT:NumberField T,letI:=hT; ∀ (w:HeightOneSpectrum (𝓞 T)) (k:𝓞 T),k∈w.asIdeal → (((k:T):Ω):ℂ)=q →
  let O:=w.adicCompletionIntegers T
  let L:=w.adicCompletion T
  (let t:=M.ω₁/(q:ℂ)
  ∃ (x y:T) (f:T→ₐ[K]ℂ) (s h:O),f x=M.weierstrassP t ∧ f y=M.derivWeierstrassP t/2 ∧
    h-1∈maximalIdeal O ∧ maximalIdeal O=Ideal.span {s} ∧
    algebraMap T L x=1/((s:L)^2*h) ∧ algebraMap T L y= -1/((s:L)^3*h)) →
  ∃ (u:(𝓞 T)ˣ) (b:K) (v c:Oˣ),((v:O):L)=algebraMap T L u.val.val ∧
    ((c:O):L)=algebraMap T L (algebraMap K T b) ∧ maximalIdeal O=Ideal.span {(v:O)-(c:O)} ∧
    ∀ r:ℕ,∃ h:T≤A (r+1),letI:Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra
      ∃ x:(𝓞 (A (r+1)))ˣ,Algebra.norm T x.val.val=u.val.val

section
end

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1 : st_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1.choose → H4 → st_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.choose := by
  intro x1 x2
  replace x1 := (st_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1.choose_spec).mp x1
  refine (st_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.choose_spec).mpr ?_
  revert x2
  revert x1
  intro geometry evaluate
  refine fun n hn M h₁ h₂ hmod hlarge integral c hc hc' B => ?_
  have obg_1 :=
    evaluate n hn M h₁ h₂ hmod hlarge (fun m z hm hcop h => integral m hm hcop z h) c hc hc' B
  obtain ⟨p,hp,hB,h₃,h₄,good,q,hq,ev⟩ := obg_1
  have obg_2 := geometry n hn M h₁ h₂ p hp h₃ h₄ good q hq
  obtain ⟨deg,hT,w,k,hk,eq,parameter⟩ := obg_2
  have obg_3 := ev deg hT w k hk eq parameter
  obtain ⟨u,b,v,d,hv,hd,htop,norms⟩ := obg_3
  exact ⟨p,hp,hB,h₃,h₄,good,q,hq,hT,w,k,hk,eq,u,b,⟨v,d,hv,hd,htop⟩,norms⟩

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1_H1_R1
section
open Complex NumberField IsDedekindDomain IntermediateField IsLocalRing Set MeasureTheory
open scoped Classical NumberField
open Complex
open Complex
set_option maxHeartbeats 1400000 in
def H2 : Prop :=
  ∀ (n p:ℕ) (hp:p.Prime),0<n → 3<p → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let v:HeightOneSpectrum ℤ:=Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  let Q:Type:=v.adicCompletion ℚ
  let Z:ValuationSubring (v.adicCompletion ℚ):=v.adicCompletionIntegers ℚ
  ∀ (j:Z),j^2= -1 → IsUnit ((Int.castRingHom (v.adicCompletionIntegers ℚ)) q.re-(Int.castRingHom (v.adicCompletionIntegers ℚ)) q.im*j) → ∀ r:ℕ,
  let a:=q^(r+1)
  let d:=(p^(r+1)).totient
  ∃ N:Type,∃ hN:Field N,letI:=hN;
  ∃ O:ValuationSubring N,IsDiscreteValuationRing O ∧ ∃ (g:(v.adicCompletion ℚ)→+*N) (f:(v.adicCompletionIntegers ℚ)→+*O),IsLocalHom (f:(v.adicCompletionIntegers ℚ)→+*O) ∧
    (∀ z:Z,(f z:N)=g z.val) ∧ ∃ (t h:O) (u:Oˣ),t∈maximalIdeal O ∧ h-1∈maximalIdeal O ∧
    t^d=(p:O)*u.val ∧ (letI:Algebra Q N:=g.toAlgebra; (minpoly Q (t:N)).natDegree=d) ∧
    let x:=1/((t:N)^2*h)
    let y:= -1/((t:N)^3*h)
    let W:WeierstrassCurve N:=⟨0,0,0,-(n:N)^2,0⟩
    ∃ (k:W.toAffine.Nonsingular x y) (l:W.toAffine.Nonsingular (-x) ((f j:N)*y)),
    let P:=WeierstrassCurve.Affine.Point.some x y k
    addOrderOf P=p^(r+1) ∧ a.re • P+a.im • (.some (-x) ((f j:N)*y) l)=0

section
end

set_option maxHeartbeats 1400000 in
def H3 : Prop :=
  ∀ (n:ℕ),0<n → let ω:ℝ:=∫ x in Ioi (n:ℝ),(Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹
  ∀ M:PeriodPair,M.ω₁=ω → M.ω₂=I*ω → ∀ (p:ℕ) (hp:p.Prime), 3<p → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let v:HeightOneSpectrum ℤ:=Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  let Q:Type:=v.adicCompletion ℚ
  let Z:ValuationSubring (v.adicCompletion ℚ):=v.adicCompletionIntegers ℚ
  (∀ (j:Z),j^2= -1 → IsUnit ((Int.castRingHom (v.adicCompletionIntegers ℚ)) q.re-(Int.castRingHom (v.adicCompletionIntegers ℚ)) q.im*j) → ∀ r:ℕ,
  let a:=q^(r+1)
  let d:=(p^(r+1)).totient
  ∃ N:Type,∃ hN:Field N,letI:=hN;
  ∃ O:ValuationSubring N,IsDiscreteValuationRing O ∧ ∃ (g:(v.adicCompletion ℚ)→+*N) (f:(v.adicCompletionIntegers ℚ)→+*O),IsLocalHom (f:(v.adicCompletionIntegers ℚ)→+*O) ∧
    (∀ z:Z,(f z:N)=g z.val) ∧ ∃ (t h:O) (u:Oˣ),t∈maximalIdeal O ∧ h-1∈maximalIdeal O ∧
    t^d=(p:O)*u.val ∧ (letI:Algebra Q N:=g.toAlgebra; (minpoly Q (t:N)).natDegree=d) ∧
    let x:=1/((t:N)^2*h)
    let y:= -1/((t:N)^3*h)
    let W:WeierstrassCurve N:=⟨0,0,0,-(n:N)^2,0⟩
    ∃ (k:W.toAffine.Nonsingular x y) (l:W.toAffine.Nonsingular (-x) ((f j:N)*y)),
    let P:=WeierstrassCurve.Affine.Point.some x y k
    addOrderOf P=p^(r+1) ∧ a.re • P+a.im • (.some (-x) ((f j:N)*y) l)=0) →
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r:ℕ):=let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap Ω.val
  let T:=A 1
  (∀ r:ℕ,@Module.finrank K (A (r+1)) _ _ (IntermediateField.module' (A (r+1)))=(p^(r+1)).totient) ∧ ∃ hT:NumberField T,letI:=hT; ∃ (w:HeightOneSpectrum (𝓞 T)) (k:𝓞 T),k∈w.asIdeal ∧ (((k:T):Ω):ℂ)=q ∧
  let O:=w.adicCompletionIntegers T
  let L:=w.adicCompletion T
  let t:=M.ω₁/(q:ℂ)
  ∃ (x y:T) (f:T→ₐ[K]ℂ) (s h:O),f x=M.weierstrassP t ∧ f y=M.derivWeierstrassP t/2 ∧
    h-1∈maximalIdeal O ∧ maximalIdeal O=Ideal.span {s} ∧
    algebraMap T L x=1/((s:L)^2*h) ∧ algebraMap T L y= -1/((s:L)^3*h)

section
end

set_option maxHeartbeats 11200000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1 : H2 → H3 → st_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1.choose := by
  intro x1 x2
  refine (st_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1.choose_spec).mpr ?_
  revert x2
  revert x1
  intro primitive compare
  refine fun n hn M h₁ h₂ p hp h₃ hmod good q hq => ?_
  exact compare n hn M h₁ h₂ p hp h₃ hmod good q hq (primitive n p hp hn h₃ hmod good q hq)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1_H1_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1.H1 :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1 h1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1 h2 h3) h4)

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H3_R1_H1_R1
