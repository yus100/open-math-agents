import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
# The global step for the class 3 modulo 8: the trace expansion and the count of glue lattices

The traced theta series of a pair of binary forms of discriminant −4N counts, by a rearrangement of
lattice sums, the points of the product of the two form lattices that lie on one of the root lines
modulo the primes of N. The first hypothesis is this expansion, a statement about two forms and
nothing else. The second hypothesis is the arithmetic: there is a family of pairs of forms, one
pair for each pair of classes of invertible ideals of ℤ[√−N], whose untraced thetas add up to
θ(z)·θ(8z) and whose line counts add up to twice the count of Lipschitz quaternions in the glue
lattices of the oriented sphere vectors.

The count `W N i m` of a pair of forms i = (a, b, a′, b′): triples of a point x of the first
lattice, a point y of the second and a family of roots t, one modulo each prime p of N, with
N ∣ a·x₁ + b·x₂ and N ∣ a′·y₁ + b′·y₂, value f(x) + 8·f′(y) = N²·m for the forms
f(x) = ((a·x₁+b·x₂)² + N·x₂²)/a, and a·t² = −8·a′, a′·x₂ = t·a·y₂ modulo p.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R1_H2_R1
open Finset Polynomial MeasureTheory MatrixGroups ModularGroup CongruenceSubgroup
open scoped UpperHalfPlane Classical ComplexConjugate

def H1 : Prop :=
  let R (N a k:ℕ) (b u:ℤ) (z:ℂ) := ∑' x:ℤ×ℤ,
    Complex.exp (2*Real.pi*Complex.I*z*k*((a*x.1+b*x.2:ℤ)^2+(N:ℂ)*((x.2:ℂ)+(a:ℂ)*u/N)^2)/a)
  let K (N:ℕ) (i:ℕ×ℤ×ℕ×ℤ) (u v:ℤ) (z:ℂ) := R N i.1 1 i.2.1 u z*R N i.2.2.1 8 i.2.2.2 v z
  let T (N:ℕ) (i:ℕ×ℤ×ℕ×ℤ) (z:ℂ) := ∑' w:ZMod N×ZMod N,
    (∏ p:↥N.primeFactors, (Nat.card {t:ZMod p.val // (i.1:ZMod p.val)*t^2= -8*i.2.2.1 ∧
      (w.1.val:ZMod p.val)=t*w.2.val}:ℂ))*K N i w.1.val w.2.val z
  let G (N:ℕ) (i:ℕ×ℤ×ℕ×ℤ) := 0 < i.1 ∧ 0 < i.2.2.1 ∧ i.1.Coprime N ∧ i.2.2.1.Coprime N ∧
    (i.1:ℤ)∣i.2.1^2+N ∧ (i.2.2.1:ℤ)∣i.2.2.2^2+N
  let f (N a:ℕ) (b:ℤ) (x:ℤ×ℤ) : ℤ := (a*x.1+b*x.2)^2+N*x.2^2
  let W (N:ℕ) (i:ℕ×ℤ×ℕ×ℤ) (m:ℕ) : ℕ :=
    Nat.card {u:(ℤ×ℤ)×(ℤ×ℤ)×((p:↥N.primeFactors)→ZMod p.val) //
      (N:ℤ)∣i.1*u.1.1+i.2.1*u.1.2 ∧ (N:ℤ)∣i.2.2.1*u.2.1.1+i.2.2.2*u.2.1.2 ∧
      f N i.1 i.2.1 u.1*i.2.2.1+8*f N i.2.2.1 i.2.2.2 u.2.1*i.1=(N:ℤ)^2*m*i.1*i.2.2.1 ∧
      ∀ p, (i.1:ZMod p.val)*u.2.2 p^2= -8*i.2.2.1 ∧ (i.2.2.1:ZMod p.val)*u.1.2=u.2.2 p*i.1*u.2.1.2}
  ∀ (N:ℕ) (i:ℕ×ℤ×ℕ×ℤ), Squarefree N → N%8=3 → G N i → ∀ z:ℍ,
    HasSum (fun m:ℕ => (W N i m:ℂ)*Function.Periodic.qParam 1 z^m) (T N i z)

def H2 : Prop :=
  let e (v : ℤ×ℤ×ℤ) : Quaternion ℤ := ⟨0,v.1,v.2.1,v.2.2⟩
  let cnt (N m : ℕ) (v w : ℤ×ℤ×ℤ) : ℕ := Nat.card {q : Quaternion ℤ // Quaternion.normSq q=(m:ℤ) ∧
    ∃ y : Quaternion ℤ, (N:ℤ)•q+e w*q*e v=(4:ℤ)•y ∧ Even (y.re+y.imI)}
  let rep (N : ℕ) : Finset (ℤ×ℤ×ℤ) :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) ∧ 0<v.2.1 ∧ 0<v.2.2 ∧
      (v.1*v.2.1*v.2.2)%4=1)
  let h (N : ℕ) : ℕ :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ))
    (s.filter (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2)).card
  let θK (N : ℕ) (z : ℂ) := (h N:ℂ)/3 + 2*∑' m : ℕ,
    (∑ e ∈ m.divisors, (jacobiSym e N:ℂ))*Function.Periodic.qParam 1 z^m
  let θ (N : ℕ) (z : ℂ) := θK N z+2*θK N (4*z)
  let Q (N:ℕ) (z:ℍ) := θ N z*θ N (8*(z:ℂ))
  let R (N a k:ℕ) (b u:ℤ) (z:ℂ) := ∑' x:ℤ×ℤ,
    Complex.exp (2*Real.pi*Complex.I*z*k*((a*x.1+b*x.2:ℤ)^2+(N:ℂ)*((x.2:ℂ)+(a:ℂ)*u/N)^2)/a)
  let K (N:ℕ) (i:ℕ×ℤ×ℕ×ℤ) (u v:ℤ) (z:ℂ) := R N i.1 1 i.2.1 u z*R N i.2.2.1 8 i.2.2.2 v z
  let G (N:ℕ) (i:ℕ×ℤ×ℕ×ℤ) := 0 < i.1 ∧ 0 < i.2.2.1 ∧ i.1.Coprime N ∧ i.2.2.1.Coprime N ∧
    (i.1:ℤ)∣i.2.1^2+N ∧ (i.2.2.1:ℤ)∣i.2.2.2^2+N
  let f (N a:ℕ) (b:ℤ) (x:ℤ×ℤ) : ℤ := (a*x.1+b*x.2)^2+N*x.2^2
  let W (N:ℕ) (i:ℕ×ℤ×ℕ×ℤ) (m:ℕ) : ℕ :=
    Nat.card {u:(ℤ×ℤ)×(ℤ×ℤ)×((p:↥N.primeFactors)→ZMod p.val) //
      (N:ℤ)∣i.1*u.1.1+i.2.1*u.1.2 ∧ (N:ℤ)∣i.2.2.1*u.2.1.1+i.2.2.2*u.2.1.2 ∧
      f N i.1 i.2.1 u.1*i.2.2.1+8*f N i.2.2.1 i.2.2.2 u.2.1*i.1=(N:ℤ)^2*m*i.1*i.2.2.1 ∧
      ∀ p, (i.1:ZMod p.val)*u.2.2 p^2= -8*i.2.2.1 ∧ (i.2.2.1:ZMod p.val)*u.1.2=u.2.2 p*i.1*u.2.1.2}
  ∀ N:ℕ, Squarefree N → N%8=3 → 1<N → ∃ (n:ℕ) (D:Fin n→ℕ×ℤ×ℕ×ℤ),
    (∀ i,G N (D i)) ∧ (∀ z:ℍ, Q N z=∑ i,K N (D i) 0 0 z) ∧
    ∀ m,Odd m → ∑ i,W N (D i) m=2*∑ v∈rep N,∑ w∈rep N,cnt N m v w

/-- Series with natural coefficients add up, and so do their coefficients. -/
lemma add_series {n : ℕ} (Wf : Fin n → ℕ → ℕ) (Tf : Fin n → ℍ → ℂ) (c : ℕ → ℕ)
    (hE : ∀ (i : Fin n) (z : ℍ), HasSum (fun m:ℕ => (Wf i m:ℂ)*Function.Periodic.qParam 1 z^m) (Tf i z))
    (hC : ∀ m, Odd m → ∑ i, Wf i m=c m) :
    ∃ a : ℕ → ℂ, (∀ z : ℍ, HasSum (fun m:ℕ => a m*Function.Periodic.qParam 1 z^m) (∑ i, Tf i z)) ∧
      ∀ m, Odd m → a m=(c m:ℂ) := by
  refine ⟨fun m => ((∑ i,Wf i m:ℕ):ℂ),?_,?_⟩
  · intro z
    exact (hasSum_sum (s:=Finset.univ) (fun i _ => hE i z)).congr_fun
      (fun m => by change ((∑ i,Wf i m:ℕ):ℂ)*_=_; rw [Nat.cast_sum,Finset.sum_mul])
  · intro m hm
    change ((∑ i,Wf i m:ℕ):ℂ)=_
    rw [hC m hm]

/-- The expansion of each traced theta and the two identities of the family give the series, its
coefficients and their values. -/
theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R1.H2 := by
  intro trace count N hs h8 h1
  obtain ⟨n,D,hG,hQ,hW⟩ := count N hs h8 h1
  have hT := fun (i : Fin n) (z : ℍ) => trace N (D i) hs h8 (hG i) z
  beta_reduce at hT hW
  obtain ⟨a,ha,hc⟩ := add_series _ _ _ hT hW
  refine ⟨n,D,a,fun i => ⟨(hG i).1,(hG i).2.1,(hG i).2.2.1,(hG i).2.2.2.1⟩,hQ,ha,?_⟩
  intro m hm
  rw [hc m hm]
  push_cast
  rfl
end OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R1_H2_R1
