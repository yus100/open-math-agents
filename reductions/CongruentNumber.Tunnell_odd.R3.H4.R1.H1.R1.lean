import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H4_R1
import Mathlib

/-!
# Rankin integral and toric trace for the odd twists in the class 1 modulo 8

The first hypothesis pairs the level-32 eta product with the product of two copies of the
weight-one Eisenstein series of the field of the square root of −N, with one common nonzero
period, and records that this pairing is regular at level 32N. The second gives the Fourier expansion of the traced binary theta products: on odd
indices it is a combination of two universal sequences with coefficients the squares of the
class number and of the signed sphere count. The third identifies the trace with the level-32
Petersson moment. The fourth is the half-translation orthogonality on level 32.

In the proof of main we evaluate the winding numbers and sphere counts at N = 1, 17 and 41 (with the
cyclotomic sign test at 17) and eliminate the two universal sequences. The value N = 1 is
calibrated directly: there the class group has extra units and the general statements are
not asserted. This file merges and adapts the reductions CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1
and CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1 of the even case.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H1_R1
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
    (if (G-R) %ₘ cyclotomic (4*N) ℤ = 0 then 1 else -1)*
      (∑ j∈range N, (jacobiSym j N:GaussianInt)*S N (4*j) N).re
  let h (N : ℕ) : ℕ :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    ((b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) ∧ Odd v.1 ∧ 0<v.1)).card
  let θ (N : ℕ) (z : ℂ) := (h N:ℂ)/2 + 2*∑' m : ℕ,
    (∑ e ∈ m.divisors, ((if Odd e then jacobiSym (-(N:ℤ)) e else 0 : ℤ):ℂ))*Function.Periodic.qParam 1 z^m
  let Q (N:ℕ) (z:ℍ) := θ N z*θ N (8*(z:ℂ))
  let A (F:ℍ→ℂ) (z:ℍ) := (z.im:ℂ)^2*(ModularForm.eta (4*(z:ℂ))^2*ModularForm.eta (8*(z:ℂ))^2)*conj (F z)
  let L (n:ℕ) (F:ℍ→ℂ) := ∑' q:SL(2,ℤ) ⧸ Gamma0 n, ∫ z in fdo, A F (q.out⁻¹ • z)
  let regθ (N:ℕ) := Measurable (A (Q N)) ∧ (∀ (g:Gamma0 (32*N)) z,A (Q N) (g.val • z)=A (Q N) z) ∧
    ∀ q:SL(2,ℤ) ⧸ Gamma0 (32*N), IntegrableOn (fun z => A (Q N) (q.out⁻¹ • z)) fdo
  ∃ C : ℂ, C≠0 ∧ ∀ N : ℕ, Squarefree N → N%8=1 → 1<N → regθ N ∧ L (32*N) (Q N)=(W N:ℂ)*C

def H2 : Prop :=
  let h (N : ℕ) : ℕ :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    ((b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) ∧ Odd v.1 ∧ 0<v.1)).card
  let P (N : ℕ) : ℤ :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ))
    ((s.filter (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ)-(s.filter (fun v => (v.2.1-v.2.2)%8=4)).card
  let θ (N : ℕ) (z : ℂ) := (h N:ℂ)/2 + 2*∑' m : ℕ,
    (∑ e ∈ m.divisors, ((if Odd e then jacobiSym (-(N:ℤ)) e else 0 : ℤ):ℂ))*Function.Periodic.qParam 1 z^m
  let Q (N:ℕ) (z:ℍ) := θ N z*θ N (8*(z:ℂ))
  let R (N a k:ℕ) (b u:ℤ) (z:ℂ) := ∑' x:ℤ×ℤ,
    Complex.exp (2*Real.pi*Complex.I*z*k*((a*x.1+b*x.2:ℤ)^2+(N:ℂ)*((x.2:ℂ)+(a:ℂ)*u/N)^2)/a)
  let K (N:ℕ) (i:ℕ×ℤ×ℕ×ℤ) (u v:ℤ) (z:ℂ) := R N i.1 1 i.2.1 u z*R N i.2.2.1 8 i.2.2.2 v z
  let T (N:ℕ) (i:ℕ×ℤ×ℕ×ℤ) (z:ℂ) := ∑' w:ZMod N×ZMod N,
    (∏ p:↥N.primeFactors, (Nat.card {t:ZMod p.val // (i.1:ZMod p.val)*t^2= -8*i.2.2.1 ∧
      (w.1.val:ZMod p.val)=t*w.2.val}:ℂ))*K N i w.1.val w.2.val z
  let G (N:ℕ) (i:ℕ×ℤ×ℕ×ℤ) := 0 < i.1 ∧ 0 < i.2.2.1 ∧ i.1.Coprime N ∧ i.2.2.1.Coprime N
  let E (F:ℍ→ℂ) (a:ℕ→ℂ) := ∀ z:ℍ,HasSum (fun m:ℕ => a m*Function.Periodic.qParam 1 z^m) (F z)
  ∃ U V:ℕ→ℂ, ∀ N:ℕ, Squarefree N → N%8=1 → 1<N → ∃ (n:ℕ) (D:Fin n→ℕ×ℤ×ℕ×ℤ) (a:ℕ→ℂ),
    (∀ i,G N (D i)) ∧ (∀ z:ℍ, Q N z=∑ i,K N (D i) 0 0 z) ∧ E (fun z => ∑ i,T N (D i) z) a ∧
    ∀ m,Odd m → a m=(h N:ℂ)^2*U m+(P N:ℂ)^2*V m

def H3 : Prop :=
  let h (N : ℕ) : ℕ :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    ((b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) ∧ Odd v.1 ∧ 0<v.1)).card
  let θ (N : ℕ) (z : ℂ) := (h N:ℂ)/2 + 2*∑' m : ℕ,
    (∑ e ∈ m.divisors, ((if Odd e then jacobiSym (-(N:ℤ)) e else 0 : ℤ):ℂ))*Function.Periodic.qParam 1 z^m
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
  ∀ N:ℕ, Squarefree N → N%8=1 → 1<N → regθ N → ∀ n (D:Fin n→ℕ×ℤ×ℕ×ℤ),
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

lemma jacobi_table_17 : ∀ j ∈ range 17, jacobiSym (j:ℤ) 17 =
    (if j = 0 then 0 else if j ∈ ([1, 2, 4, 8, 9, 13, 15, 16] : List ℕ) then 1 else -1) := by
  intro j hj
  rw [mem_range] at hj
  interval_cases j <;> norm_num

lemma jacobi_table_41 : ∀ j ∈ range 41, jacobiSym (j:ℤ) 41 =
    (if j = 0 then 0 else if j ∈ ([1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 21, 23, 25, 31, 32, 33, 36, 37, 39, 40] : List ℕ) then 1 else -1) := by
  intro j hj
  rw [mem_range] at hj
  interval_cases j <;> norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma sign_17 : ((∑ j∈range 17, C (jacobiSym (j:ℤ) 17)*X^(4*j) : ℤ[X]) -
    ∏ k∈range ((17-1)/2), ((X^(4*17-2*(k+1))-X^(2*(k+1)))*X^17 : ℤ[X])) %ₘ cyclotomic (4*17) ℤ = 0 := by
  rw [modByMonic_eq_zero_iff_dvd (cyclotomic.monic _ _)]
  refine (cyclotomic_dvd_half 17 (by norm_num)).trans ⟨((1)*X^4 + (1)*X^8 + (-1)*X^12 + (1)*X^16 + (-1)*X^20 + (-1)*X^24 + (-1)*X^28 + (1)*X^32 + (1)*X^36 + (-1)*X^38 + (-1)*X^40 + (-1)*X^42 + (-1)*X^44 + (1)*X^46 + (-1)*X^48 + (-1)*X^50 + (1)*X^52 + (1)*X^54 + (-1)*X^56 + (1)*X^58 + (1)*X^60 + (1)*X^62 + (1)*X^64 + (-1)*X^66 + (-1)*X^70 + (1)*X^72 + (1)*X^74 + (1)*X^76 + (1)*X^78 + (-1)*X^80 + (1)*X^82 + (1)*X^84 + (-1)*X^86 + (-1)*X^88 + (1)*X^90 + (-1)*X^92 + (-1)*X^94 + (-1)*X^96 + (-1)*X^98 + (1)*X^100 + (1)*X^104 + (-1)*X^106 + (-1)*X^108 + (-1)*X^110 + (-1)*X^112 + (1)*X^114 + (-1)*X^116 + (-1)*X^118 + (1)*X^120 + (1)*X^122 + (-1)*X^124 + (1)*X^126 + (1)*X^128 + (1)*X^130 + (1)*X^132 + (-1)*X^134 + (-1)*X^138 + (1)*X^140 + (1)*X^142 + (1)*X^144 + (1)*X^146 + (-1)*X^148 + (1)*X^150 + (1)*X^152 + (-1)*X^154 + (-1)*X^156 + (1)*X^158 + (-1)*X^160 + (-1)*X^162 + (-1)*X^164 + (-1)*X^166 + (1)*X^168 + (1)*X^172 + (-1)*X^174 + (-1)*X^176 + (-1)*X^178 + (-1)*X^180 + (1)*X^182 + (-1)*X^184 + (-1)*X^186 + (1)*X^188 + (1)*X^190 + (-1)*X^192 + (1)*X^194 + (1)*X^196 + (1)*X^198 + (1)*X^200 + (-1)*X^202 + (-1)*X^206 + (1)*X^210 + (1)*X^212 + (1)*X^214 + (-1)*X^216 + (1)*X^218 + (1)*X^220 + (-1)*X^222 + (-1)*X^224 + (1)*X^226 + (-1)*X^228 + (-1)*X^230 + (-1)*X^232 + (-1)*X^234 + (1)*X^236 + (1)*X^240 + (-1)*X^246 + (1)*X^250 + (-1)*X^254 + (2)*X^256 + (1)*X^258 + (1)*X^262 + (2)*X^264 + (1)*X^266 + (2)*X^268 + (-1)*X^270 + (1)*X^272 + (-1)*X^274 + (1)*X^280 + (-2)*X^284 + (-2)*X^290 + (-3)*X^292 + (-3)*X^296 + (-2)*X^298 + (-4)*X^300 + (-2)*X^302 + (-2)*X^304 + (-1)*X^306 + (-3)*X^308 + (-3)*X^312 + (-1)*X^314 + (-3)*X^316 + (2)*X^318 + (-2)*X^320 + (3)*X^326 + (3)*X^330 + (2)*X^332 + (4)*X^334 + (4)*X^336 + (2)*X^338 + (4)*X^340 + (3)*X^342 + (4)*X^344 + (3)*X^346 + (6)*X^348 + (3)*X^350 + (4)*X^352 + (2)*X^354 + (6)*X^356 + (3)*X^360 + (3)*X^364 + (-2)*X^366 + (1)*X^368 + (-4)*X^370 + (2)*X^372 + (-4)*X^374 + (-1)*X^376 + (-4)*X^378 + (-2)*X^380 + (-6)*X^382 + (-4)*X^384 + (-4)*X^386 + (-4)*X^388 + (-6)*X^390 + (-5)*X^392 + (-3)*X^394 + (-5)*X^396 + (-3)*X^398 + (-5)*X^400 + (-1)*X^402 + (-3)*X^404 + (-2)*X^406 + (-4)*X^408 + (1)*X^410 + (-3)*X^412 + (2)*X^414 + (-1)*X^416 + (4)*X^418 + (-1)*X^420 + (4)*X^422 + (1)*X^424 + (5)*X^426 + (1)*X^428 + (5)*X^430 + (2)*X^432 + (5)*X^434 + (2)*X^436 + (3)*X^438 + (4)*X^440 + (4)*X^442 + (3)*X^444 + (3)*X^446 + (3)*X^448 + (1)*X^450 + (2)*X^452 + (1)*X^454 + (2)*X^456 + (-1)*X^458 + (1)*X^460 + (-1)*X^462 + (1)*X^464 + (-2)*X^466 + (-2)*X^470 + (1)*X^472 + (-4)*X^474 + (-1)*X^476 + (-3)*X^478 + (-1)*X^480 + (-3)*X^482 + (-1)*X^484 + (-2)*X^486 + (-1)*X^488 + (-2)*X^490 + (-1)*X^492 + (-1)*X^494 + (-1)*X^496 + (-1)*X^498 + (-1)*X^500 + (-1)*X^504 + (-1)*X^506 + (1)*X^510 + (1)*X^514 + (1)*X^518 + (1)*X^522 + (1)*X^526 + (1)*X^530 + (1)*X^534 + (1)*X^538 + (1)*X^540 + (-1)*X^574 : ℤ[X]), ?_⟩
  rw [sum_congr rfl (fun j hj => by rw [jacobi_table_17 j hj])]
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

lemma period_1 : (((((Icc (-1:ℤ) 1) ×ˢ ((Icc (-1:ℤ) 1) ×ˢ (Icc (-1:ℤ) 1))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((1:ℕ):ℤ))).filter
        (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ) -
      ((((Icc (-1:ℤ) 1) ×ˢ ((Icc (-1:ℤ) 1) ×ˢ (Icc (-1:ℤ) 1))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((1:ℕ):ℤ))).filter
        (fun v => (v.2.1-v.2.2)%8=4)).card = 2 := by decide

set_option maxRecDepth 20000 in
lemma period_17 : (((((Icc (-4:ℤ) 4) ×ˢ ((Icc (-4:ℤ) 4) ×ˢ (Icc (-4:ℤ) 4))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((17:ℕ):ℤ))).filter
        (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ) -
      ((((Icc (-4:ℤ) 4) ×ˢ ((Icc (-4:ℤ) 4) ×ˢ (Icc (-4:ℤ) 4))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((17:ℕ):ℤ))).filter
        (fun v => (v.2.1-v.2.2)%8=4)).card = -8 := by decide

set_option maxRecDepth 40000 in
lemma period_41 : (((((Icc (-6:ℤ) 6) ×ˢ ((Icc (-6:ℤ) 6) ×ˢ (Icc (-6:ℤ) 6))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((41:ℕ):ℤ))).filter
        (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ) -
      ((((Icc (-6:ℤ) 6) ×ˢ ((Icc (-6:ℤ) 6) ×ˢ (Icc (-6:ℤ) 6))).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((41:ℕ):ℤ))).filter
        (fun v => (v.2.1-v.2.2)%8=4)).card = 0 := by decide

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
    (hR : ∃ C : ℂ, C≠0 ∧ ∀ N : ℕ, Squarefree N → N%8=1 → 1<N → regθ N ∧ J N=(W N:ℂ)*C)
    (hT : ∀ N : ℕ, Squarefree N → N%8=1 → 1<N →
      ((h 17:ℂ)^2*(P 41:ℂ)^2-(P 17:ℂ)^2*(h 41:ℂ)^2)*J N+
        ((h 41:ℂ)^2*(P N:ℂ)^2-(h N:ℂ)^2*(P 41:ℂ)^2)*J 17+
        ((h N:ℂ)^2*(P 17:ℂ)^2-(h 17:ℂ)^2*(P N:ℂ)^2)*J 41=0)
    (c1 : 4*W 1=P 1^2) (c17 : W 17=16 ∧ P 17^2=64) (c41 : W 41=0 ∧ P 41=0 ∧ 0<h 41) :
    ∀ N : ℕ, Squarefree N → N%8=1 → 4*W N=P N^2 := by
  intro N hs h8
  rcases Nat.lt_or_ge 1 N with hN | hN
  · obtain ⟨C, hC, H⟩ := hR
    have s17 : Squarefree 17 := (by norm_num : Nat.Prime 17).squarefree
    have s41 : Squarefree 41 := (by norm_num : Nat.Prime 41).squarefree
    have e := hT N hs h8 hN
    rw [(H N hs h8 hN).2, (H 17 s17 (by norm_num) (by norm_num)).2, (H 41 s41 (by norm_num) (by norm_num)).2,
      c17.1, c41.1, c41.2.1] at e
    push_cast at e
    have hp : (P 17:ℂ)^2 = 64 := by exact_mod_cast c17.2
    have hh : (h 41:ℂ) ≠ 0 := by exact_mod_cast c41.2.2.ne'
    rw [hp] at e
    have e' : (16*(h 41:ℂ)^2*C)*((P N:ℂ)^2-4*(W N:ℂ))=0 := by linear_combination e
    have q := sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hh)) hC))
    exact_mod_cast q.symm
  · have hN1 : N = 1 := by omega
    subst hN1
    exact c1

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1.H1 := by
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
    (if (G-R) %ₘ cyclotomic (4*N) ℤ = 0 then 1 else -1)*
      (∑ j∈range N, (jacobiSym j N:GaussianInt)*S N (4*j) N).re
  let h (N : ℕ) : ℕ :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    ((b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) ∧ Odd v.1 ∧ 0<v.1)).card
  let P (N : ℕ) : ℤ :=
    let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ))
    ((s.filter (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ)-(s.filter (fun v => (v.2.1-v.2.2)%8=4)).card
  let θ (N : ℕ) (z : ℂ) := (h N:ℂ)/2 + 2*∑' m : ℕ,
    (∑ e ∈ m.divisors, ((if Odd e then jacobiSym (-(N:ℤ)) e else 0 : ℤ):ℂ))*Function.Periodic.qParam 1 z^m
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
  have s17 : Squarefree 17 := (by norm_num : Nat.Prime 17).squarefree
  have s41 : Squarefree 41 := (by norm_num : Nat.Prime 41).squarefree
  have z1 : (∑ j∈range 1, (jacobiSym (j:ℤ) 1:GaussianInt)*S 1 (4*j) 1) = ⟨1,0⟩ := by
    rw [sum_range_one, show jacobiSym ((0:ℕ):ℤ) 1 = 1 by norm_num]
    decide
  have z17 : (∑ j∈range 17, (jacobiSym (j:ℤ) 17:GaussianInt)*S 17 (4*j) 17) = ⟨16,0⟩ := by
    rw [sum_congr rfl (fun j hj => by rw [jacobi_table_17 j hj])]
    decide
  have z41 : (∑ j∈range 41, (jacobiSym (j:ℤ) 41:GaussianInt)*S 41 (4*j) 41) = ⟨0,0⟩ := by
    rw [sum_congr rfl (fun j hj => by rw [jacobi_table_41 j hj])]
    decide
  have c1 : 4*W 1=P 1^2 := by
    have hP : P 1 = 2 := (period_small 1 1 (by norm_num) (by norm_num) (by norm_num)).trans period_1
    have hW : W 1 = 1 := by
      show (if _ then (1:ℤ) else -1)*_ = 1
      rw [if_pos (by simp), one_mul]
      exact congrArg Zsqrtd.re z1
    rw [hP, hW]
    norm_num
  have c17 : W 17=16 ∧ P 17^2=64 := by
    have hP : P 17 = -8 := (period_small 17 4 (by norm_num) (by norm_num) (by norm_num)).trans period_17
    refine ⟨?_, by rw [hP]; norm_num⟩
    show (if _ then (1:ℤ) else -1)*_ = 16
    split_ifs with hc
    · rw [one_mul]
      exact congrArg Zsqrtd.re z17
    · exact absurd sign_17 hc
  have c41 : W 41=0 ∧ P 41=0 ∧ 0<h 41 := by
    refine ⟨?_, (period_small 41 6 (by norm_num) (by norm_num) (by norm_num)).trans period_41, ?_⟩
    · show (if _ then (1:ℤ) else -1)*_ = 0
      have hz : (∑ j∈range 41, (jacobiSym (j:ℤ) 41:GaussianInt)*S 41 (4*j) 41).re = 0 :=
        congrArg Zsqrtd.re z41
      rw [hz, mul_zero]
    · apply Finset.card_pos.mpr
      refine ⟨(5, 4, 0), ?_⟩
      simp only [mem_filter, mem_product, mem_Icc]
      refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
        by norm_num, by decide, by norm_num⟩
  have hreg : ∀ N:ℕ, Squarefree N → N%8=1 → 1<N → regθ N := by
    obtain ⟨C, hC, H⟩ := rankin
    exact fun N a b c => (H N a b c).1
  have key := combine W P h (fun N => L (32*N) (Q N)) regθ rankin
    (fun N hs h8 hN => trace_identity 1 h P Q K T G E reg L regθ hreg geometry modularity orthogonal N 17 41
      ⟨hs, h8, hN⟩ ⟨s17, by norm_num, by norm_num⟩ ⟨s41, by norm_num, by norm_num⟩)
    c1 c17 c41
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1.H1
  intro _ _ _ _ _ N hs h8
  have h4 : N%4=1 := by omega
  show 4*(if N%4=1 then _ else _)=_
  rw [if_pos h4]
  exact key N hs h8

end OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H1_R1
