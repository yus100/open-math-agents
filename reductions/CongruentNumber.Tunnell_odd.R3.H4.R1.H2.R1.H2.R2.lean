import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1
import Mathlib

/-!
# The toric trace for the class 3 modulo 8 through the Lipschitz order

The order of discriminant −4N embeds optimally in the Lipschitz order of integral quaternions.
A sphere vector with odd coordinates has an orientation, the residue of the product of its
coordinates modulo 4, and each oriented orbit under double sign changes has one representative
with positive second and third coordinate.

The first hypothesis is the dyadic count: for two sphere vectors v, w of the same orientation the
Lipschitz quaternions q of odd norm m with N·q + w·q·v in four times the two-sided ideal generated
by 1+i number one universal sequence plus a signed multiple of a second one, the sign of a vector
being decided by its last two coordinates modulo 16.

The second hypothesis is the global step: the product of the two class theta series is a finite
sum of products of binary theta series, and the odd Fourier coefficients of the traced family are
twice the sum of these counts over all pairs of oriented representatives.

In the proof of main the representatives are counted by sign symmetries of the sphere: they number
the positive octant, and four times the sum of their signs is the signed sphere count.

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

The intermediate statements of the argument are proved here from the hypotheses below, with the original arguments.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2
section
open Finset Polynomial MeasureTheory MatrixGroups ModularGroup CongruenceSubgroup
open scoped UpperHalfPlane Classical ComplexConjugate
def H1 : Prop :=
  let e (v : ℤ×ℤ×ℤ) : Quaternion ℤ := ⟨0,v.1,v.2.1,v.2.2⟩
  let s (v : ℤ×ℤ×ℤ) : ℤ := if (v.2.1^2-v.2.2^2)%16=0 then 1 else -1
  let cnt (N m : ℕ) (v w : ℤ×ℤ×ℤ) : ℕ := Nat.card {q : Quaternion ℤ // Quaternion.normSq q=(m:ℤ) ∧
    ∃ y : Quaternion ℤ, (N:ℤ)•q+e w*q*e v=(4:ℤ)•y ∧ Even (y.re+y.imI)}
  ∃ u c : ℕ→ℤ, ∀ (N m : ℕ) (v w : ℤ×ℤ×ℤ), N%8=3 → Odd m →
    v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) → w.1^2+w.2.1^2+w.2.2^2=(N:ℤ) →
    (v.1*v.2.1*v.2.2)%4=(w.1*w.2.1*w.2.2)%4 →
    (cnt N m v w:ℤ)=u m+s v*s w*c m

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2
section
open Finset Polynomial MeasureTheory MatrixGroups ModularGroup CongruenceSubgroup
open scoped UpperHalfPlane Classical ComplexConjugate
def H2 : Prop :=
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

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2
section
open Finset Polynomial MeasureTheory MatrixGroups ModularGroup CongruenceSubgroup
open scoped UpperHalfPlane Classical ComplexConjugate
def H3 : Prop :=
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

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2.St

set_option maxHeartbeats 4000000 in
theorem S1 : ∃ B : Prop, B = (open _root_.Finset _root_.Polynomial _root_.MeasureTheory _root_.MatrixGroups _root_.ModularGroup _root_.CongruenceSubgroup in open scoped _root_.UpperHalfPlane _root_.Classical _root_.ComplexConjugate in (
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
  let T (N:ℕ) (i:ℕ×ℤ×ℕ×ℤ) (z:ℂ) := ∑' w:ZMod N×ZMod N,
    (∏ p:↥N.primeFactors, (Nat.card {t:ZMod p.val // (i.1:ZMod p.val)*t^2= -8*i.2.2.1 ∧
      (w.1.val:ZMod p.val)=t*w.2.val}:ℂ))*K N i w.1.val w.2.val z
  let G (N:ℕ) (i:ℕ×ℤ×ℕ×ℤ) := 0 < i.1 ∧ 0 < i.2.2.1 ∧ i.1.Coprime N ∧ i.2.2.1.Coprime N
  let E (F:ℍ→ℂ) (a:ℕ→ℂ) := ∀ z:ℍ,HasSum (fun m:ℕ => a m*Function.Periodic.qParam 1 z^m) (F z)
  ∀ N:ℕ, Squarefree N → N%8=3 → 1<N → ∃ (n:ℕ) (D:Fin n→ℕ×ℤ×ℕ×ℤ) (a:ℕ→ℂ),
    (∀ i,G N (D i)) ∧ (∀ z:ℍ, Q N z=∑ i,K N (D i) 0 0 z) ∧ E (fun z => ∑ i,T N (D i) z) a ∧
    ∀ m,Odd m → a m=2*∑ v∈rep N,∑ w∈rep N,(cnt N m v w:ℂ))) := ⟨_, rfl⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2.St

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2.G1
open Finset Polynomial MeasureTheory MatrixGroups ModularGroup CongruenceSubgroup
open scoped UpperHalfPlane Classical ComplexConjugate



/-- A sum over a set stable under an involution that preserves the summand and exchanges a
predicate with its negation is twice the sum over the part where the predicate holds. -/
lemma half_sum {T : Type*} (S : Finset T) (σ : T→T) (hS : ∀ v∈S, σ v∈S) (hσ : ∀ v, σ (σ v)=v)
    (g : T→ℤ) (A : T→Prop) [DecidablePred A] (hg : ∀ v∈S, g (σ v)=g v)
    (hA : ∀ v∈S, (A (σ v) ↔ ¬A v)) : ∑ v∈S, g v=2*∑ v∈S.filter A, g v := by
  rw [←Finset.sum_filter_add_sum_filter_not S A g,two_mul]
  congr 1
  apply Finset.sum_nbij' σ σ
  · intro v hv
    have obg_1 := Finset.mem_filter.mp hv
    obtain ⟨h₁,h₂⟩ := obg_1
    exact Finset.mem_filter.mpr ⟨hS v h₁,(hA v h₁).mpr h₂⟩
  · intro v hv
    have obg_2 := Finset.mem_filter.mp hv
    obtain ⟨h₁,h₂⟩ := obg_2
    exact Finset.mem_filter.mpr ⟨hS v h₁,fun h => ((hA v h₁).mp h) h₂⟩
  · intro v _; exact hσ v
  · intro v _; exact hσ v
  · intro v hv; exact (hg v (Finset.mem_filter.mp hv).1).symm

lemma square_mod_eight (x : ℤ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  have h : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> (rw [pow_two,Int.mul_emod,h]; norm_num)

lemma odd_of_square (x : ℤ) (h : x^2%8=1) : x%2=1 := by
  by_contra hh
  obtain ⟨k,rfl⟩ : ∃ k, x=2*k := ⟨x/2,by omega⟩
  have e : (2*k)^2=4*k^2 := by ring
  omega

/-- On the sphere of a number congruent to 3 modulo 8 every coordinate is odd. -/
lemma odd_coordinates {N : ℕ} (hN : N%8=3) {v : ℤ×ℤ×ℤ} (hv : v.1^2+v.2.1^2+v.2.2^2=(N:ℤ)) :
    v.1%2=1 ∧ v.2.1%2=1 ∧ v.2.2%2=1 := by
  have hN' : ((N:ℤ))%8=3 := by omega
  rcases square_mod_eight v.1 with a|a|a <;> rcases square_mod_eight v.2.1 with b|b|b <;>
    rcases square_mod_eight v.2.2 with c|c|c <;> first
    | exact ⟨odd_of_square _ a,odd_of_square _ b,odd_of_square _ c⟩
    | (exfalso; omega)

lemma sign_table : ∀ r t : Fin 16, (r.val:ℤ)%2=1 → (t.val:ℤ)%2=1 →
    ((if ((r.val:ℤ)-t.val)%8=0 then (1:ℤ) else 0)-(if ((r.val:ℤ)-t.val)%8=4 then 1 else 0))+
      ((if ((r.val:ℤ)+t.val)%8=0 then (1:ℤ) else 0)-(if ((r.val:ℤ)+t.val)%8=4 then 1 else 0))=
    if ((r.val:ℤ)^2-(t.val:ℤ)^2)%16=0 then 1 else -1 := by decide

/-- The sign of two odd numbers b, c, read off the two differences b − c and b + c modulo 8. -/
lemma sign_pair (b c : ℤ) (hb : b%2=1) (hc : c%2=1) :
    ((if (b-c)%8=0 then (1:ℤ) else 0)-(if (b-c)%8=4 then 1 else 0))+
      ((if (b+c)%8=0 then (1:ℤ) else 0)-(if (b+c)%8=4 then 1 else 0))=
    if (b^2-c^2)%16=0 then 1 else -1 := by
  obtain ⟨i,r,hr,rfl⟩ : ∃ (i : ℤ) (r : Fin 16), (r.val:ℤ)%2=1 ∧ b=16*i+r.val :=
    ⟨b/16,⟨(b%16).toNat,by omega⟩,by simp only; omega,by simp only; omega⟩
  obtain ⟨j,t,ht,rfl⟩ : ∃ (j : ℤ) (t : Fin 16), (t.val:ℤ)%2=1 ∧ c=16*j+t.val :=
    ⟨c/16,⟨(c%16).toNat,by omega⟩,by simp only; omega,by simp only; omega⟩
  have e₁ : (16*i+(r.val:ℤ)-(16*j+t.val))%8=((r.val:ℤ)-t.val)%8 := by omega
  have e₂ : (16*i+(r.val:ℤ)+(16*j+t.val))%8=((r.val:ℤ)+t.val)%8 := by omega
  have e₃ : ((16*i+(r.val:ℤ))^2-(16*j+(t.val:ℤ))^2)%16=((r.val:ℤ)^2-(t.val:ℤ)^2)%16 := by
    rw [show (16*i+(r.val:ℤ))^2-(16*j+(t.val:ℤ))^2=
      (r.val:ℤ)^2-(t.val:ℤ)^2+16*(16*i^2+2*i*r.val-16*j^2-2*j*t.val) by ring,Int.add_mul_emod_self_left]
  rw [e₁,e₂,e₃]
  exact sign_table r t hr ht

set_option maxHeartbeats 64000000 in
theorem glue : OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2.H1 → OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2.St.S1.choose → OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1.H2 := by
  intro sx1 sx2
  replace sx2 := OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2.St.S1.choose_spec.mp sx2
  revert sx1 sx2
  intro dyadic global
  obtain ⟨u,c,hc⟩ := dyadic
  refine ⟨fun m => 2*(u m:ℂ),fun m => (c m:ℂ)/8,?_⟩
  intro N hs h8 h1
  have obg_3 := global N hs h8 h1
  obtain ⟨n,D,a,hG,hQ,hE,ha⟩ := obg_3
  refine ⟨n,D,a,hG,hQ,hE,?_⟩
  intro m hm
  -- the sphere, its sign changes and the sign function
  let B := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
  let S := (B ×ˢ (B ×ˢ B)).filter (fun v : ℤ×ℤ×ℤ => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ))
  let sg (v : ℤ×ℤ×ℤ) : ℤ := if (v.2.1^2-v.2.2^2)%16=0 then 1 else -1
  let f₁ (v : ℤ×ℤ×ℤ) : ℤ×ℤ×ℤ := (-v.1,v.2.1,v.2.2)
  let f₂ (v : ℤ×ℤ×ℤ) : ℤ×ℤ×ℤ := (v.1,-v.2.1,v.2.2)
  let f₃ (v : ℤ×ℤ×ℤ) : ℤ×ℤ×ℤ := (v.1,v.2.1,-v.2.2)
  have memS (v : ℤ×ℤ×ℤ) : v∈S ↔ (v.1∈B ∧ v.2.1∈B ∧ v.2.2∈B) ∧ v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) := by
    simp only [S,Finset.mem_filter,Finset.mem_product]
  have negB (x : ℤ) : -x∈B ↔ x∈B := by simp only [B,Finset.mem_Icc]; constructor <;> intro h <;> constructor <;> omega
  have st₁ : ∀ v∈S, f₁ v∈S := fun v hv => by
    rw [memS] at hv ⊢; exact ⟨⟨(negB _).mpr hv.1.1,hv.1.2.1,hv.1.2.2⟩,by simpa [f₁] using hv.2⟩
  have st₂ : ∀ v∈S, f₂ v∈S := fun v hv => by
    rw [memS] at hv ⊢; exact ⟨⟨hv.1.1,(negB _).mpr hv.1.2.1,hv.1.2.2⟩,by simpa [f₂] using hv.2⟩
  have st₃ : ∀ v∈S, f₃ v∈S := fun v hv => by
    rw [memS] at hv ⊢; exact ⟨⟨hv.1.1,hv.1.2.1,(negB _).mpr hv.1.2.2⟩,by simpa [f₃] using hv.2⟩
  have inv₁ : ∀ v, f₁ (f₁ v)=v := fun v => by simp [f₁]
  have inv₂ : ∀ v, f₂ (f₂ v)=v := fun v => by simp [f₂]
  have inv₃ : ∀ v, f₃ (f₃ v)=v := fun v => by simp [f₃]
  have odd : ∀ v∈S, v.1%2=1 ∧ v.2.1%2=1 ∧ v.2.2%2=1 := fun v hv => odd_coordinates h8 ((memS v).mp hv).2
  -- three halvings: positive second coordinate, positive third coordinate, orientation
  let S₂ := S.filter (fun v => 0<v.2.1)
  let S₃ := S₂.filter (fun v => 0<v.2.2)
  let Rp := S₃.filter (fun v => (v.1*v.2.1*v.2.2)%4=1)
  have sub₂ : ∀ v∈S₂, v∈S := fun v hv => (Finset.mem_filter.mp hv).1
  have sub₃ : ∀ v∈S₃, v∈S := fun v hv => sub₂ v (Finset.mem_filter.mp hv).1
  have eighth (g : (ℤ×ℤ×ℤ)→ℤ) (g₁ : ∀ v, g (f₁ v)=g v) (g₂ : ∀ v, g (f₂ v)=g v) (g₃ : ∀ v, g (f₃ v)=g v) :
      ∑ v∈S, g v=8*∑ v∈Rp, g v := by
    have a₂ := half_sum S f₂ st₂ inv₂ g (fun v => 0<v.2.1) (fun v _ => g₂ v)
      (fun v hv => by have := (odd v hv).2.1; simp only [f₂]; omega)
    have a₃ := half_sum S₂ f₃ (fun v hv => Finset.mem_filter.mpr ⟨st₃ v (sub₂ v hv),(Finset.mem_filter.mp hv).2⟩)
      inv₃ g (fun v => 0<v.2.2) (fun v _ => g₃ v)
      (fun v hv => by have := (odd v (sub₂ v hv)).2.2; simp only [f₃]; omega)
    have a₁ := half_sum S₃ f₁ (fun v hv => Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨st₁ v (sub₃ v hv),(Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2⟩,
          (Finset.mem_filter.mp hv).2⟩)
      inv₁ g (fun v => (v.1*v.2.1*v.2.2)%4=1) (fun v _ => g₁ v)
      (fun v hv => by
        have obg_4 := odd v (sub₃ v hv)
        obtain ⟨o₁,o₂,o₃⟩ := obg_4
        have hp : (v.1*v.2.1*v.2.2)%2=1 := by
          rw [Int.mul_emod,Int.mul_emod v.1,o₁,o₂,o₃]; norm_num
        have en : -v.1*v.2.1*v.2.2= -(v.1*v.2.1*v.2.2) := by ring
        simp only [f₁]; rw [en]; omega)
    rw [a₂,a₃,a₁]; ring
  -- the representatives of the second hypothesis
  have hRp : Rp=(B ×ˢ (B ×ˢ B)).filter (fun v : ℤ×ℤ×ℤ => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) ∧ 0<v.2.1 ∧ 0<v.2.2 ∧
      (v.1*v.2.1*v.2.2)%4=1) := by
    ext v
    simp only [Rp,S₃,S₂,S,Finset.mem_filter,and_assoc]
  -- the positive octant, by the same symmetries
  have octant : ∑ v∈S, (1:ℤ)=8*∑ v∈S.filter (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2), (1:ℤ) := by
    have a₁ := half_sum S f₁ st₁ inv₁ (fun _ => (1:ℤ)) (fun v => 0<v.1) (fun _ _ => rfl)
      (fun v hv => by have := (odd v hv).1; simp only [f₁]; omega)
    have a₂ := half_sum (S.filter (fun v => 0<v.1)) f₂
      (fun v hv => Finset.mem_filter.mpr ⟨st₂ v (Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2⟩)
      inv₂ (fun _ => (1:ℤ)) (fun v => 0<v.2.1) (fun _ _ => rfl)
      (fun v hv => by have := (odd v (Finset.mem_filter.mp hv).1).2.1; simp only [f₂]; omega)
    have a₃ := half_sum ((S.filter (fun v => 0<v.1)).filter (fun v => 0<v.2.1)) f₃
      (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨st₃ v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1,(Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2⟩,
          (Finset.mem_filter.mp hv).2⟩)
      inv₃ (fun _ => (1:ℤ)) (fun v => 0<v.2.2) (fun _ _ => rfl)
      (fun v hv => by
        have := (odd v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).2.2; simp only [f₃]; omega)
    rw [a₁,a₂,a₃]
    have e : ((S.filter (fun v => 0<v.1)).filter (fun v => 0<v.2.1)).filter (fun v => 0<v.2.2)=
        S.filter (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2) := by
      ext v; simp only [Finset.mem_filter,and_assoc]
    rw [e]; ring
  have card_rep : (Rp.card:ℤ)=((S.filter (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2)).card:ℤ) := by
    have e := eighth (fun _ => 1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rw [octant] at e
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at e
    omega
  -- the signed sphere count
  let f (x : ℤ) : ℤ := (if x%8=0 then 1 else 0)-(if x%8=4 then 1 else 0)
  have period : ((S.filter (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ)-(S.filter (fun v => (v.2.1-v.2.2)%8=4)).card=
      ∑ v∈S, f (v.2.1-v.2.2) := by
    simp only [f,Finset.sum_sub_distrib,Finset.card_filter]
    push_cast
    rfl
  have flip : ∑ v∈S, f (v.2.1+v.2.2)=∑ v∈S, f (v.2.1-v.2.2) := by
    apply Finset.sum_nbij' f₃ f₃ st₃ st₃ (fun v _ => inv₃ v) (fun v _ => inv₃ v)
    intro v _
    simp only [f₃,sub_neg_eq_add]
  have signs : ∑ v∈S, sg v=2*∑ v∈S, f (v.2.1-v.2.2) := by
    rw [two_mul]
    nth_rw 2 [←flip]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    have obg_5 := odd v hv
    obtain ⟨_,o₂,o₃⟩ := obg_5
    exact (sign_pair v.2.1 v.2.2 o₂ o₃).symm
  have sign_rep : 4*∑ v∈Rp, sg v=
      ((S.filter (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ)-(S.filter (fun v => (v.2.1-v.2.2)%8=4)).card := by
    have e := eighth sg (fun v => rfl) (fun v => by simp only [sg,f₂,neg_sq]) (fun v => by simp only [sg,f₃,neg_sq])
    rw [signs,←period] at e
    omega
  -- the count for two representatives
  let e (v : ℤ×ℤ×ℤ) : Quaternion ℤ := ⟨0,v.1,v.2.1,v.2.2⟩
  let cnt (v w : ℤ×ℤ×ℤ) : ℕ := Nat.card {q : Quaternion ℤ // Quaternion.normSq q=(m:ℤ) ∧
    ∃ y : Quaternion ℤ, (N:ℤ)•q+e w*q*e v=(4:ℤ)•y ∧ Even (y.re+y.imI)}
  have point : ∀ v∈Rp, ∀ w∈Rp, (cnt v w:ℤ)=u m+sg v*sg w*c m := by
    intro v hv w hw
    have ov := Finset.mem_filter.mp hv
    have ow := Finset.mem_filter.mp hw
    exact hc N m v w h8 hm ((memS v).mp (sub₃ v ov.1)).2 ((memS w).mp (sub₃ w ow.1)).2 (ov.2.trans ow.2.symm)
  -- assemble
  have total : (∑ v∈Rp, ∑ w∈Rp, (cnt v w:ℤ))=
      (Rp.card:ℤ)^2*u m+(∑ v∈Rp, sg v)^2*c m := by
    rw [Finset.sum_congr rfl (fun v hv => Finset.sum_congr rfl (fun w hw => point v hv w hw))]
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    have e' : ∑ v∈Rp, ∑ w∈Rp, sg v*sg w*c m=(∑ v∈Rp, sg v)^2*c m := by
      rw [pow_two,Finset.sum_mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun v _ => by rw [Finset.sum_mul])
    rw [e']; ring
  have totalC := congrArg (fun t : ℤ => (t:ℂ)) total
  have cardC := congrArg (fun t : ℤ => (t:ℂ)) card_rep
  have signC := congrArg (fun t : ℤ => (t:ℂ)) sign_rep
  push_cast at totalC cardC signC
  have ha' : a m=2*∑ v∈Rp, ∑ w∈Rp, (cnt v w:ℂ) := by rw [hRp]; exact ha m hm
  have fin : 2*∑ v∈Rp, ∑ w∈Rp, (cnt v w:ℂ)=
      ((S.filter (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2)).card:ℂ)^2*(2*(u m:ℂ))+
      ((((S.filter (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ)-(S.filter (fun v => (v.2.1-v.2.2)%8=4)).card:ℤ):ℂ)^2*((c m:ℂ)/8) := by
    push_cast
    rw [totalC,cardC,←signC]
    ring
  exact ha'.trans fin

end OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2.G2
open Finset Polynomial MeasureTheory MatrixGroups ModularGroup CongruenceSubgroup
open scoped UpperHalfPlane Classical ComplexConjugate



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

set_option maxHeartbeats 64000000 in
/-- The expansion of each traced theta and the two identities of the family give the series, its
coefficients and their values. -/
theorem glue : OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2.H2 → OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2.H3 → OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2.St.S1.choose := by
  intro sx1 sx2
  refine OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2.St.S1.choose_spec.mpr ?_
  change id _
  revert sx1 sx2
  intro trace count N hs h8 h1
  have obg_6 := count N hs h8 h1
  obtain ⟨n,D,hG,hQ,hW⟩ := obg_6
  have hT := fun (i : Fin n) (z : ℍ) => trace N (D i) hs h8 (hG i) z
  beta_reduce at hT hW
  have obg_7 := add_series _ _ _ hT hW
  obtain ⟨a,ha,hc⟩ := obg_7
  refine ⟨n,D,a,fun i => ⟨(hG i).1,(hG i).2.1,(hG i).2.2.1,(hG i).2.2.2.1⟩,hQ,ha,?_⟩
  intro m hm
  rw [hc m hm]
  push_cast
  rfl
end OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1.H2 :=
  fun h1 h2 h3 =>
    (G1.glue h1 (G2.glue h2 h3))

end OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R2
