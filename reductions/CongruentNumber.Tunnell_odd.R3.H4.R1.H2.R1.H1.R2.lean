-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.lean of this repository (pull request 7927); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1
import Mathlib

/-!
# The Rankin integral in the class 3 modulo 8: arithmetic inputs and unfolding

The weight-one series θ_K of the Rankin hypothesis is an Eisenstein series exactly when its
constant term h/3 is the value forced by the Dirichlet L-function of the Jacobi symbol modulo N.
The first two hypotheses state this in finite terms. The first is the sign of the quadratic
Gauss sum: the sum of (a/N)·e(a/N) over the residues is i√N. The second is the class number
formula in cotangent form, with the class number of the order of discriminant −4N counted by
the points of the sphere of N with positive coordinates: the sum of (a/N)·cot(πa/N) is 2√N·h/3.
This is Gauss's theorem on sums of three squares together with Dirichlet's formula.

The third hypothesis is the Rankin–Selberg evaluation itself, for every N at which the two
identities hold. Its proof unfolds the Petersson pairing against the Eisenstein family of the
Jacobi symbol on odd arguments at level 32N; the part of the theta product of level 16N pairs
to zero with the eta product. See Rankin, Contributions to the theory of Ramanujan's function
τ(n) and similar arithmetical functions II, Proc. Cambridge Philos. Soc. 35 (1939), and Gross
and Zagier, Heegner points and derivatives of L-series, Invent. Math. 84 (1986), section IV.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H1_R2
open Finset Polynomial MeasureTheory MatrixGroups ModularGroup CongruenceSubgroup
open scoped UpperHalfPlane Classical ComplexConjugate

def H1 : Prop :=
  ∀ N : ℕ, Squarefree N → N%8=3 → 1<N →
    ∑ a∈range N, (jacobiSym a N:ℂ)*Complex.exp (2*Real.pi*Complex.I*a/N)=Complex.I*Real.sqrt N

def H2 : Prop :=
  let h (N : ℕ) : ℕ :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ))
    (s.filter (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2)).card
  ∀ N : ℕ, Squarefree N → N%8=3 → 1<N →
    ∑ a∈range N, (jacobiSym a N:ℝ)*Real.cot (Real.pi*a/N)=2*Real.sqrt N*(h N)/3

def H3 : Prop :=
  let i : GaussianInt := ⟨0,1⟩
  let rot (k : ℤ) := if k%4=0 then 1 else if k%4=1 then i else if k%4=2 then -1 else -i
  let S := Nat.rec (motive:=fun _ => ℤ → ℕ → GaussianInt) (fun _ _ => 1)
    (fun _ f a n => let r := a.bmod n
                    rot (a.bdiv n)*(if r=0 then 1 else if 2*r=-(n:ℤ) then 1-i else
                      1-f (if 0≤r then -(n:ℤ) else (n:ℤ)) (2*r.natAbs)))
  let W (N : ℕ) : ℤ :=
    let c (j : ℕ) : ℤ[X] := (X^(4*N-2*j)-X^(2*j))*X^N
    let R := ∏ k∈range ((N-1)/2), c (k+1)
    let G := ∑ j∈range N, C (jacobiSym j N)*X^(4*j)
    (if (G-X^N*R) %ₘ cyclotomic (4*N) ℤ = 0 then 1 else -1)*
      (∑ j∈range N, (jacobiSym j N:GaussianInt)*S N (4*j) N).im
  let h (N : ℕ) : ℕ :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ))
    (s.filter (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2)).card
  let θK (N : ℕ) (z : ℂ) := (h N:ℂ)/3 + 2*∑' m : ℕ,
    (∑ e ∈ m.divisors, (jacobiSym e N:ℂ))*Function.Periodic.qParam 1 z^m
  let θ (N : ℕ) (z : ℂ) := θK N z+2*θK N (4*z)
  let Q (N:ℕ) (z:ℍ) := θ N z*θ N (8*(z:ℂ))
  let A (F:ℍ→ℂ) (z:ℍ) := (z.im:ℂ)^2*(ModularForm.eta (4*(z:ℂ))^2*ModularForm.eta (8*(z:ℂ))^2)*conj (F z)
  let L (n:ℕ) (F:ℍ→ℂ) := ∑' q:SL(2,ℤ) ⧸ Gamma0 n, ∫ z in fdo, A F (q.out⁻¹ • z)
  let regθ (N:ℕ) := Measurable (A (Q N)) ∧ (∀ (g:Gamma0 (32*N)) z,A (Q N) (g.val • z)=A (Q N) z) ∧
    ∀ q:SL(2,ℤ) ⧸ Gamma0 (32*N), IntegrableOn (fun z => A (Q N) (q.out⁻¹ • z)) fdo
  ∃ C : ℂ, C≠0 ∧ ∀ N : ℕ, Squarefree N → N%8=3 → 1<N →
    ∑ a∈range N, (jacobiSym a N:ℂ)*Complex.exp (2*Real.pi*Complex.I*a/N)=Complex.I*Real.sqrt N →
    ∑ a∈range N, (jacobiSym a N:ℝ)*Real.cot (Real.pi*a/N)=2*Real.sqrt N*(h N)/3 →
    regθ N ∧ L (32*N) (Q N)=(W N:ℂ)*C

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1.H1 := by
  intro gauss classNumber rankin
  obtain ⟨C, hC, h⟩ := rankin
  exact ⟨C, hC, fun N hs h8 h1 => h N hs h8 h1 (gauss N hs h8 h1) (classNumber N hs h8 h1)⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H1_R2
