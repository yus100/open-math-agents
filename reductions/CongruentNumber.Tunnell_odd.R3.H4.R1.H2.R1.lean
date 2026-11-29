import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H4_R1
import Mathlib

/-!
# Rankin integral and toric trace for the odd twists in the class 3 modulo 8

Here the order of discriminant −4N has conductor 2 in the field of the square root of −N. Its
class theta series is θ_K(z) + 2θ_K(4z), where θ_K is the weight-one Eisenstein series of the
field. The first hypothesis pairs the level-32 eta product with the product of two copies of
this theta series, with one common nonzero period, and records that the pairing is regular at
level 32N. The second gives the Fourier expansion of the traced binary theta products: on odd
indices it is a combination of two universal sequences with coefficients the squares of the
class number and of the signed sphere count. The third identifies the trace with the level-32
Petersson moment. The fourth is the half-translation orthogonality on level 32.

In the proof of main we evaluate the winding numbers, sphere counts and class numbers at
N = 3 and N = 11, with their cyclotomic sign tests, and eliminate the two universal sequences.
This file merges and adapts the reductions CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1
and CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1 of the even case.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1
open Finset Polynomial MeasureTheory MatrixGroups ModularGroup CongruenceSubgroup
open scoped UpperHalfPlane Classical ComplexConjugate

def H1 : Prop :=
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
  ∃ C : ℂ, C≠0 ∧ ∀ N : ℕ, Squarefree N → N%8=3 → 1<N → regθ N ∧ L (32*N) (Q N)=(W N:ℂ)*C

def H2 : Prop :=
  let h (N : ℕ) : ℕ :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ))
    (s.filter (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2)).card
  let P (N : ℕ) : ℤ :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ))
    ((s.filter (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ)-(s.filter (fun v => (v.2.1-v.2.2)%8=4)).card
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
  ∃ U V:ℕ→ℂ, ∀ N:ℕ, Squarefree N → N%8=3 → 1<N → ∃ (n:ℕ) (D:Fin n→ℕ×ℤ×ℕ×ℤ) (a:ℕ→ℂ),
    (∀ i,G N (D i)) ∧ (∀ z:ℍ, Q N z=∑ i,K N (D i) 0 0 z) ∧ E (fun z => ∑ i,T N (D i) z) a ∧
    ∀ m,Odd m → a m=(h N:ℂ)^2*U m+(P N:ℂ)^2*V m

def H3 : Prop :=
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
  let A (F:ℍ→ℂ) (z:ℍ) := (z.im:ℂ)^2*(ModularForm.eta (4*(z:ℂ))^2*ModularForm.eta (8*(z:ℂ))^2)*conj (F z)
  let L (n:ℕ) (F:ℍ→ℂ) := ∑' q:SL(2,ℤ) ⧸ Gamma0 n, ∫ z in fdo, A F (q.out⁻¹ • z)
  let reg (F:ℍ→ℂ) := Measurable (A F) ∧ (∀ (g:Gamma0 32) z,A F (g.val • z)=A F z) ∧
    ∀ q:SL(2,ℤ) ⧸ Gamma0 32, IntegrableOn (fun z => A F (q.out⁻¹ • z)) fdo
  let regθ (N:ℕ) := Measurable (A (Q N)) ∧ (∀ (g:Gamma0 (32*N)) z,A (Q N) (g.val • z)=A (Q N) z) ∧
    ∀ q:SL(2,ℤ) ⧸ Gamma0 (32*N), IntegrableOn (fun z => A (Q N) (q.out⁻¹ • z)) fdo
  ∀ N:ℕ, Squarefree N → N%8=3 → 1<N → regθ N → ∀ n (D:Fin n→ℕ×ℤ×ℕ×ℤ),
    (∀ i,G N (D i)) → (∀ z:ℍ,Q N z=∑ i,K N (D i) 0 0 z) →
    let F (z:ℍ) := ∑ i,T N (D i) z
    reg F ∧ L 32 F=L (32*N) (Q N)

def H4 : Prop :=
  let A (F:ℍ→ℂ) (z:ℍ) := (z.im:ℂ)^2*(ModularForm.eta (4*(z:ℂ))^2*ModularForm.eta (8*(z:ℂ))^2)*conj (F z)
  let L (n:ℕ) (F:ℍ→ℂ) := ∑' q:SL(2,ℤ) ⧸ Gamma0 n, ∫ z in fdo, A F (q.out⁻¹ • z)
  let reg (F:ℍ→ℂ) := Measurable (A F) ∧ (∀ (g:Gamma0 32) z,A F (g.val • z)=A F z) ∧
    ∀ q:SL(2,ℤ) ⧸ Gamma0 32, IntegrableOn (fun z => A F (q.out⁻¹ • z)) fdo
  let E (F:ℍ→ℂ) (a:ℕ→ℂ) := ∀ z:ℍ,HasSum (fun m:ℕ => a m*Function.Periodic.qParam 1 z^m) (F z)
  ∀ (F Y Z:ℍ→ℂ) (a b c u v:ℕ→ℂ) (x y w:ℕ) (t s r:ℤ),
    reg F → reg Y → reg Z → E F a → E Y b → E Z c →
    (∀ m,Odd m → a m=(x:ℂ)^2*u m+(t:ℂ)^2*v m) →
    (∀ m,Odd m → b m=(y:ℂ)^2*u m+(s:ℂ)^2*v m) →
    (∀ m,Odd m → c m=(w:ℂ)^2*u m+(r:ℂ)^2*v m) →
    ((y:ℂ)^2*(r:ℂ)^2-(s:ℂ)^2*(w:ℂ)^2)*L 32 F+((w:ℂ)^2*(t:ℂ)^2-(x:ℂ)^2*(r:ℂ)^2)*L 32 Y+
      ((x:ℂ)^2*(s:ℂ)^2-(y:ℂ)^2*(t:ℂ)^2)*L 32 Z=0

/-! ### Finite calibrations -/

lemma cyclotomic_dvd_half (N : ℕ) (hN : 0 < N) : cyclotomic (4*N) ℤ ∣ (X^(2*N)+1 : ℤ[X]) := by
  have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (show 2*N ∈ (4*N).properDivisors by
      rw [Nat.mem_properDivisors]; exact ⟨⟨2, by ring⟩, by omega⟩)
  have e : (X^(4*N)-1 : ℤ[X]) = (X^(2*N)-1)*(X^(2*N)+1) := by ring
  rw [e] at h
  have ne : (X^(2*N)-1 : ℤ[X]) ≠ 0 := by
    have := X_pow_sub_C_ne_zero (R:=ℤ) (show 0 < 2*N by omega) 1
    simpa using this
  exact (mul_dvd_mul_iff_left ne).mp h

lemma jacobi_table_3 : ∀ j ∈ range 3, jacobiSym (j:ℤ) 3 =
    (if j = 0 then 0 else if j ∈ ([1] : List ℕ) then 1 else -1) := by
  intro j hj
  rw [mem_range] at hj
  interval_cases j <;> norm_num

lemma jacobi_table_11 : ∀ j ∈ range 11, jacobiSym (j:ℤ) 11 =
    (if j = 0 then 0 else if j ∈ ([1, 3, 4, 5, 9] : List ℕ) then 1 else -1) := by
  intro j hj
  rw [mem_range] at hj
  interval_cases j <;> norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma sign_3 : ((∑ j∈range 3, C (jacobiSym (j:ℤ) 3)*X^(4*j) : ℤ[X]) -
    X^3*∏ k∈range ((3-1)/2), ((X^(4*3-2*(k+1))-X^(2*(k+1)))*X^3 : ℤ[X])) %ₘ cyclotomic (4*3) ℤ = 0 := by
  rw [modByMonic_eq_zero_iff_dvd (cyclotomic.monic _ _)]
  refine (cyclotomic_dvd_half 3 (by norm_num)).trans ⟨((1)*X^4 + (-1)*X^10 : ℤ[X]), ?_⟩
  rw [sum_congr rfl (fun j hj => by rw [jacobi_table_3 j hj])]
  norm_num [sum_range_succ, prod_range_succ]
  ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma sign_11 : ((∑ j∈range 11, C (jacobiSym (j:ℤ) 11)*X^(4*j) : ℤ[X]) -
    X^11*∏ k∈range ((11-1)/2), ((X^(4*11-2*(k+1))-X^(2*(k+1)))*X^11 : ℤ[X])) %ₘ cyclotomic (4*11) ℤ = 0 := by
  rw [modByMonic_eq_zero_iff_dvd (cyclotomic.monic _ _)]
  refine (cyclotomic_dvd_half 11 (by norm_num)).trans ⟨((1)*X^4 + (-1)*X^8 + (1)*X^12 + (1)*X^16 + (1)*X^20 + (-1)*X^24 + (-1)*X^26 + (-1)*X^28 + (1)*X^30 + (-1)*X^32 + (-1)*X^34 + (1)*X^36 + (-1)*X^38 + (-1)*X^40 + (-1)*X^42 + (1)*X^46 + (1)*X^48 + (1)*X^50 + (-1)*X^52 + (1)*X^54 + (1)*X^56 + (-1)*X^58 + (1)*X^60 + (1)*X^62 + (1)*X^64 + (-1)*X^68 + (-1)*X^70 + (-1)*X^72 + (1)*X^74 + (-1)*X^76 + (-1)*X^78 + (1)*X^80 + (-1)*X^82 + (-1)*X^84 + (-1)*X^86 + (1)*X^90 + (1)*X^92 + (1)*X^94 + (1)*X^98 + (1)*X^100 + (-1)*X^102 + (1)*X^104 + (1)*X^106 + (1)*X^108 + (-1)*X^112 + (-1)*X^114 + (-1)*X^116 + (-2)*X^120 + (-1)*X^122 + (-1)*X^126 + (-2)*X^128 + (-1)*X^130 + (-1)*X^132 + (1)*X^134 + (1)*X^138 + (2)*X^142 + (1)*X^144 + (2)*X^148 + (2)*X^150 + (2)*X^152 + (1)*X^154 + (1)*X^156 + (1)*X^160 + (-1)*X^166 + (1)*X^168 + (-2)*X^170 + (-1)*X^172 + (-2)*X^174 + (-1)*X^176 + (-1)*X^178 + (-1)*X^180 + (-1)*X^182 + (-1)*X^184 + (-1)*X^188 + (-1)*X^190 + (1)*X^194 + (1)*X^198 + (1)*X^202 + (1)*X^206 + (1)*X^210 + (1)*X^212 + (-1)*X^234 : ℤ[X]), ?_⟩
  rw [sum_congr rfl (fun j hj => by rw [jacobi_table_11 j hj])]
  norm_num [sum_range_succ, prod_range_succ]
  ring

lemma sphere_small (n : ℕ) (r : ℤ) (hr : 0 ≤ r) (hn : (n:ℤ) < (r+1)^2) (hu : r ≤ (n:ℤ)+1) :
    ((Icc (-(n:ℤ)-1) ((n:ℤ)+1)) ×ˢ ((Icc (-(n:ℤ)-1) ((n:ℤ)+1)) ×ˢ
      (Icc (-(n:ℤ)-1) ((n:ℤ)+1)))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(n:ℤ)) =
    ((Icc (-r) r) ×ˢ ((Icc (-r) r) ×ˢ (Icc (-r) r))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(n:ℤ)) := by
  ext ⟨x, y, z⟩
  simp only [mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨_, he⟩
    have bd (a : ℤ) (ha : a^2 ≤ n) : -r ≤ a ∧ a ≤ r := by
      constructor
      · by_contra! H
        have := mul_nonneg (show 0 ≤ -a-(r+1) by omega) (show 0 ≤ -a+(r+1) by omega)
        nlinarith
      · by_contra! H
        have := mul_nonneg (show 0 ≤ a-(r+1) by omega) (show 0 ≤ a+(r+1) by omega)
        nlinarith
    exact ⟨⟨bd x (by nlinarith [sq_nonneg y, sq_nonneg z]), bd y (by nlinarith [sq_nonneg x, sq_nonneg z]),
      bd z (by nlinarith [sq_nonneg x, sq_nonneg y])⟩, he⟩
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩, he⟩
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩, he⟩

lemma period_small (n : ℕ) (r : ℤ) (hr : 0 ≤ r) (hn : (n:ℤ) < (r+1)^2) (hu : r ≤ (n:ℤ)+1) :
    (((((Icc (-(n:ℤ)-1) ((n:ℤ)+1)) ×ˢ ((Icc (-(n:ℤ)-1) ((n:ℤ)+1)) ×ˢ
      (Icc (-(n:ℤ)-1) ((n:ℤ)+1)))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(n:ℤ))).filter
        (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ) -
      ((((Icc (-(n:ℤ)-1) ((n:ℤ)+1)) ×ˢ ((Icc (-(n:ℤ)-1) ((n:ℤ)+1)) ×ˢ
      (Icc (-(n:ℤ)-1) ((n:ℤ)+1)))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(n:ℤ))).filter
        (fun v => (v.2.1-v.2.2)%8=4)).card =
    (((((Icc (-r) r) ×ˢ ((Icc (-r) r) ×ˢ (Icc (-r) r))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(n:ℤ))).filter
        (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ) -
      ((((Icc (-r) r) ×ˢ ((Icc (-r) r) ×ˢ (Icc (-r) r))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(n:ℤ))).filter
        (fun v => (v.2.1-v.2.2)%8=4)).card := by
  rw [sphere_small n r hr hn hu]

lemma mass_small (n : ℕ) (r : ℤ) (hr : 0 ≤ r) (hn : (n:ℤ) < (r+1)^2) (hu : r ≤ (n:ℤ)+1) :
    ((((Icc (-(n:ℤ)-1) ((n:ℤ)+1)) ×ˢ ((Icc (-(n:ℤ)-1) ((n:ℤ)+1)) ×ˢ
      (Icc (-(n:ℤ)-1) ((n:ℤ)+1)))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(n:ℤ))).filter
        (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2)).card =
    ((((Icc (-r) r) ×ˢ ((Icc (-r) r) ×ˢ (Icc (-r) r))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(n:ℤ))).filter
        (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2)).card := by
  rw [sphere_small n r hr hn hu]

set_option maxRecDepth 20000 in
lemma period_3 : (((((Icc (-1:ℤ) 1) ×ˢ ((Icc (-1:ℤ) 1) ×ˢ (Icc (-1:ℤ) 1))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((3:ℕ):ℤ))).filter
        (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ) -
      ((((Icc (-1:ℤ) 1) ×ˢ ((Icc (-1:ℤ) 1) ×ˢ (Icc (-1:ℤ) 1))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((3:ℕ):ℤ))).filter
        (fun v => (v.2.1-v.2.2)%8=4)).card = 4 := by decide

set_option maxRecDepth 20000 in
lemma mass_3 : ((((Icc (-1:ℤ) 1) ×ˢ ((Icc (-1:ℤ) 1) ×ˢ (Icc (-1:ℤ) 1))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((3:ℕ):ℤ))).filter
        (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2)).card = 1 := by decide

set_option maxRecDepth 20000 in
lemma period_11 : (((((Icc (-3:ℤ) 3) ×ˢ ((Icc (-3:ℤ) 3) ×ˢ (Icc (-3:ℤ) 3))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((11:ℕ):ℤ))).filter
        (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ) -
      ((((Icc (-3:ℤ) 3) ×ˢ ((Icc (-3:ℤ) 3) ×ˢ (Icc (-3:ℤ) 3))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((11:ℕ):ℤ))).filter
        (fun v => (v.2.1-v.2.2)%8=4)).card = -4 := by decide

set_option maxRecDepth 20000 in
lemma mass_11 : ((((Icc (-3:ℤ) 3) ×ˢ ((Icc (-3:ℤ) 3) ×ˢ (Icc (-3:ℤ) 3))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((11:ℕ):ℤ))).filter
        (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2)).card = 3 := by decide

/-! ### Elimination of the universal sequences -/

lemma trace_identity (ρ : ℕ) (h : ℕ→ℕ) (P : ℕ→ℤ) (Q : ℕ→ℍ→ℂ)
    (K : ℕ→ℕ×ℤ×ℕ×ℤ→ℤ→ℤ→ℂ→ℂ) (T : ℕ→ℕ×ℤ×ℕ×ℤ→ℂ→ℂ) (G : ℕ→ℕ×ℤ×ℕ×ℤ→Prop)
    (E : (ℍ→ℂ)→(ℕ→ℂ)→Prop) (reg : (ℍ→ℂ)→Prop) (L : ℕ→(ℍ→ℂ)→ℂ) (regθ : ℕ→Prop)
    (hreg : ∀ N:ℕ, Squarefree N → N%8=ρ → 1<N → regθ N)
    (geometry : ∃ U V:ℕ→ℂ, ∀ N:ℕ, Squarefree N → N%8=ρ → 1<N → ∃ (n:ℕ) (D:Fin n→ℕ×ℤ×ℕ×ℤ) (a:ℕ→ℂ),
      (∀ i,G N (D i)) ∧ (∀ z:ℍ, Q N z=∑ i,K N (D i) 0 0 z) ∧ E (fun z:ℍ => ∑ i,T N (D i) z) a ∧
      ∀ m,Odd m → a m=(h N:ℂ)^2*U m+(P N:ℂ)^2*V m)
    (modularity : ∀ N:ℕ, Squarefree N → N%8=ρ → 1<N → regθ N → ∀ n (D:Fin n→ℕ×ℤ×ℕ×ℤ),
      (∀ i,G N (D i)) → (∀ z:ℍ,Q N z=∑ i,K N (D i) 0 0 z) →
      reg (fun z:ℍ => ∑ i,T N (D i) z) ∧ L 32 (fun z:ℍ => ∑ i,T N (D i) z)=L (32*N) (Q N))
    (orthogonal : ∀ (F Y Z:ℍ→ℂ) (a b c u v:ℕ→ℂ) (x y w:ℕ) (t s r:ℤ),
      reg F → reg Y → reg Z → E F a → E Y b → E Z c →
      (∀ m,Odd m → a m=(x:ℂ)^2*u m+(t:ℂ)^2*v m) →
      (∀ m,Odd m → b m=(y:ℂ)^2*u m+(s:ℂ)^2*v m) →
      (∀ m,Odd m → c m=(w:ℂ)^2*u m+(r:ℂ)^2*v m) →
      ((y:ℂ)^2*(r:ℂ)^2-(s:ℂ)^2*(w:ℂ)^2)*L 32 F+((w:ℂ)^2*(t:ℂ)^2-(x:ℂ)^2*(r:ℂ)^2)*L 32 Y+
        ((x:ℂ)^2*(s:ℂ)^2-(y:ℂ)^2*(t:ℂ)^2)*L 32 Z=0)
    (N M₀ M₁ : ℕ) (hN : Squarefree N ∧ N%8=ρ ∧ 1<N) (h0 : Squarefree M₀ ∧ M₀%8=ρ ∧ 1<M₀)
    (h1 : Squarefree M₁ ∧ M₁%8=ρ ∧ 1<M₁) :
    ((h M₀:ℂ)^2*(P M₁:ℂ)^2-(P M₀:ℂ)^2*(h M₁:ℂ)^2)*L (32*N) (Q N)+
      ((h M₁:ℂ)^2*(P N:ℂ)^2-(h N:ℂ)^2*(P M₁:ℂ)^2)*L (32*M₀) (Q M₀)+
      ((h N:ℂ)^2*(P M₀:ℂ)^2-(h M₀:ℂ)^2*(P N:ℂ)^2)*L (32*M₁) (Q M₁)=0 := by
  obtain ⟨U, V, hD⟩ := geometry
  obtain ⟨n, D, a, hg, hq, ha, hodd⟩ := hD N hN.1 hN.2.1 hN.2.2
  obtain ⟨n₀, D₀, b, hg₀, hq₀, hb, hodd₀⟩ := hD M₀ h0.1 h0.2.1 h0.2.2
  obtain ⟨n₁, D₁, c, hg₁, hq₁, hc, hodd₁⟩ := hD M₁ h1.1 h1.2.1 h1.2.2
  obtain ⟨r, p⟩ := modularity N hN.1 hN.2.1 hN.2.2 (hreg N hN.1 hN.2.1 hN.2.2) n D hg hq
  obtain ⟨r₀, p₀⟩ := modularity M₀ h0.1 h0.2.1 h0.2.2 (hreg M₀ h0.1 h0.2.1 h0.2.2) n₀ D₀ hg₀ hq₀
  obtain ⟨r₁, p₁⟩ := modularity M₁ h1.1 h1.2.1 h1.2.2 (hreg M₁ h1.1 h1.2.1 h1.2.2) n₁ D₁ hg₁ hq₁
  have e := orthogonal _ _ _ a b c U V (h N) (h M₀) (h M₁) (P N) (P M₀) (P M₁) r r₀ r₁ ha hb hc
    hodd hodd₀ hodd₁
  rw [p, p₀, p₁] at e
  exact e

lemma combine (W P : ℕ→ℤ) (h : ℕ→ℕ) (J : ℕ→ℂ) (regθ : ℕ→Prop)
    (hR : ∃ C : ℂ, C≠0 ∧ ∀ N : ℕ, Squarefree N → N%8=3 → 1<N → regθ N ∧ J N=(W N:ℂ)*C)
    (hT : ∀ N : ℕ, Squarefree N → N%8=3 → 1<N →
      ((h 3:ℂ)^2*(P 11:ℂ)^2-(P 3:ℂ)^2*(h 11:ℂ)^2)*J N+
        ((h 11:ℂ)^2*(P N:ℂ)^2-(h N:ℂ)^2*(P 11:ℂ)^2)*J 3+
        ((h N:ℂ)^2*(P 3:ℂ)^2-(h 3:ℂ)^2*(P N:ℂ)^2)*J 11=0)
    (c3 : W 3=4 ∧ P 3^2=16 ∧ h 3=1) (c11 : W 11=4 ∧ P 11^2=16 ∧ h 11=3) :
    ∀ N : ℕ, Squarefree N → N%8=3 → 4*W N=P N^2 := by
  intro N hs h8
  have hN : 1<N := by omega
  obtain ⟨C, hC, H⟩ := hR
  have s3 : Squarefree 3 := (by norm_num : Nat.Prime 3).squarefree
  have s11 : Squarefree 11 := (by norm_num : Nat.Prime 11).squarefree
  have e := hT N hs h8 hN
  rw [(H N hs h8 hN).2, (H 3 s3 (by norm_num) (by norm_num)).2, (H 11 s11 (by norm_num) (by norm_num)).2,
    c3.1, c11.1, c3.2.2, c11.2.2] at e
  push_cast at e
  have hp3 : (P 3:ℂ)^2 = 16 := by exact_mod_cast c3.2.1
  have hp11 : (P 11:ℂ)^2 = 16 := by exact_mod_cast c11.2.1
  rw [hp3, hp11] at e
  have e' : (32*C)*((P N:ℂ)^2-4*(W N:ℂ))=0 := by linear_combination e
  have q := sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left (mul_ne_zero (by norm_num) hC))
  exact_mod_cast q.symm

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1.H2 := by
  intro rankin geometry modularity orthogonal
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
  let P (N : ℕ) : ℤ :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ))
    ((s.filter (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ)-(s.filter (fun v => (v.2.1-v.2.2)%8=4)).card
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
  let A (F:ℍ→ℂ) (z:ℍ) := (z.im:ℂ)^2*(ModularForm.eta (4*(z:ℂ))^2*ModularForm.eta (8*(z:ℂ))^2)*conj (F z)
  let L (n:ℕ) (F:ℍ→ℂ) := ∑' q:SL(2,ℤ) ⧸ Gamma0 n, ∫ z in fdo, A F (q.out⁻¹ • z)
  let reg (F:ℍ→ℂ) := Measurable (A F) ∧ (∀ (g:Gamma0 32) z,A F (g.val • z)=A F z) ∧
    ∀ q:SL(2,ℤ) ⧸ Gamma0 32, IntegrableOn (fun z => A F (q.out⁻¹ • z)) fdo
  let regθ (N:ℕ) := Measurable (A (Q N)) ∧ (∀ (g:Gamma0 (32*N)) z,A (Q N) (g.val • z)=A (Q N) z) ∧
    ∀ q:SL(2,ℤ) ⧸ Gamma0 (32*N), IntegrableOn (fun z => A (Q N) (q.out⁻¹ • z)) fdo
  have s3 : Squarefree 3 := (by norm_num : Nat.Prime 3).squarefree
  have s11 : Squarefree 11 := (by norm_num : Nat.Prime 11).squarefree
  have z3 : (∑ j∈range 3, (jacobiSym (j:ℤ) 3:GaussianInt)*S 3 (4*j) 3) = ⟨0,4⟩ := by
    rw [sum_congr rfl (fun j hj => by rw [jacobi_table_3 j hj])]
    decide
  have z11 : (∑ j∈range 11, (jacobiSym (j:ℤ) 11:GaussianInt)*S 11 (4*j) 11) = ⟨0,4⟩ := by
    rw [sum_congr rfl (fun j hj => by rw [jacobi_table_11 j hj])]
    decide
  have c3 : W 3=4 ∧ P 3^2=16 ∧ h 3=1 := by
    have hP : P 3 = 4 := (period_small 3 1 (by norm_num) (by norm_num) (by norm_num)).trans period_3
    refine ⟨?_, by rw [hP]; norm_num, (mass_small 3 1 (by norm_num) (by norm_num) (by norm_num)).trans mass_3⟩
    show (if _ then (1:ℤ) else -1)*_ = 4
    split_ifs with hc
    · rw [one_mul]
      exact congrArg Zsqrtd.im z3
    · exact absurd sign_3 hc
  have c11 : W 11=4 ∧ P 11^2=16 ∧ h 11=3 := by
    have hP : P 11 = -4 := (period_small 11 3 (by norm_num) (by norm_num) (by norm_num)).trans period_11
    refine ⟨?_, by rw [hP]; norm_num, (mass_small 11 3 (by norm_num) (by norm_num) (by norm_num)).trans mass_11⟩
    show (if _ then (1:ℤ) else -1)*_ = 4
    split_ifs with hc
    · rw [one_mul]
      exact congrArg Zsqrtd.im z11
    · exact absurd sign_11 hc
  have hreg : ∀ N:ℕ, Squarefree N → N%8=3 → 1<N → regθ N := by
    obtain ⟨C, hC, H⟩ := rankin
    exact fun N a b c => (H N a b c).1
  have key := combine W P h (fun N => L (32*N) (Q N)) regθ rankin
    (fun N hs h8 hN => trace_identity 3 h P Q K T G E reg L regθ hreg geometry modularity orthogonal N 3 11
      ⟨hs, h8, hN⟩ ⟨s3, by norm_num, by norm_num⟩ ⟨s11, by norm_num, by norm_num⟩)
    c3 c11
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1.H2
  intro _ _ _ _ _ N hs h8
  have h4 : ¬ N%4=1 := by omega
  show 4*(if N%4=1 then _ else _)=_
  rw [if_neg h4]
  exact key N hs h8

end OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1
