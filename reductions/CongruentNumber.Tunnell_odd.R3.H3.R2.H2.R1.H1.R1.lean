-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.lean of this repository (pull request 8492); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean of this repository (pull request 37130); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean of this repository (pull request 8496); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean of this repository (pull request 8494); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.R1.lean of this repository (pull request 44334); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.lean of this repository (pull request 7733); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1
import Mathlib

/-!
Several statements of the argument are carried by one hypothesis where they are needed together; each such
hypothesis is equivalent to the conjunction of the statements it replaces, and the lemmas `provider` and
`consumer` in the `B` namespaces below prove the equivalence in both directions.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H1_R1
section
open Complex MeasureTheory Set
open scoped Classical ComplexConjugate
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
  let f : ℂ := (4*n:ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n), (χ v:ℂ)*(-conj
    ((a:ℂ)*ζ ((a:ℂ)*(b v:ℂ))-(a:ℂ)^2*ζ (b v:ℂ)))
  ∀ r : ℚ, r≠0 → ((a:ℂ)^2-(a:ℂ))*((r:ℂ)*(ω:ℂ))=U → ∃ c : ℚ, c≠0 ∧ logDeriv G 0=(c:ℂ)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H1_R1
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H1_R1.B0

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
))) → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H1 := by
  intro h1 h2
  exact ⟨h1,h2⟩

set_option maxHeartbeats 16000000 in
theorem consumer : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H1 → (open _root_.Complex _root_.MeasureTheory _root_.Set in open scoped _root_.Classical _root_.ComplexConjugate in (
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H1_R1.B0

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H1_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1.H1 :=
  fun h1 h2 =>
    B0.provider h1 h2

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H2_R1_H1_R1
