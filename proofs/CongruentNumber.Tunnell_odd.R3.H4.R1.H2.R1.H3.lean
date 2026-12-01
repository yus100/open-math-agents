-- Adapted from proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.lean of this repository (pull request 8470); changed for the odd case.
-- Adapted from proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H1.lean of this repository (pull request 8467); changed for the odd case.
-- Adapted from proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean of this repository (pull request 8469); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1
import Mathlib

/-! Level lowering for a finite family of rectangular theta products of odd squarefree modulus N:
the coset trace from level 32N to level 32 of a regular source equal to a finite sum of products
of two rectangular theta series is the sum of their local density traces at the primes of N.
The form coefficient and the trace modulus are both N and the second factor is dilated by 8.
Adapted from the level-lowering step of the even case (CongruentNumber.Tunnell_even.R1), with
the regularity of the source pairing at level 32N taken as a hypothesis. -/

section
/- Disk primitive and level-two Fricke transformation for the conductor-32 eta product. -/

namespace TunnellFricke

open Complex hiding eta
open Function ModularForm Set Filter Metric
open UpperHalfPlane hiding I
open scoped Real Topology

noncomputable def h (z : ℂ) := eta z ^2 * eta (2*z)^2
noncomputable def W (z : ℂ) := -1/(2*z)
noncomputable def disk (q : ℂ) := (∏' n : ℕ, (1-(q^4)^(n+1)))^2 *
  (∏' n : ℕ, (1-(q^8)^(n+1)))^2

lemma disk_rot (q : ℂ) : disk (I*q) = disk q := by
  simp [disk,mul_pow,I_pow_four,show Complex.I^8=1 by rw [show 8=4*2 by decide,pow_mul,I_pow_four,one_pow]]

lemma present (z : ℂ) : h z = Periodic.qParam 4 z * disk (Periodic.qParam 4 z) := by
  have h1 : Periodic.qParam 1 z = Periodic.qParam 4 z ^4 := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul]; push_cast; congr 1; ring
  have h2 : Periodic.qParam 1 (2*z) = Periodic.qParam 4 z ^8 := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul]; push_cast; congr 1; ring
  have h0 : Periodic.qParam 24 z ^2 * Periodic.qParam 24 (2*z)^2 = Periodic.qParam 4 z := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul,← Complex.exp_add]; push_cast; congr 1; ring
  simp only [h,eta,eta_q,h1,h2,mul_pow,disk]
  linear_combination (∏' k : ℕ, (1-(Periodic.qParam 4 z ^ 4)^(k+1)))^2 *
    (∏' k : ℕ, (1-(Periodic.qParam 4 z ^ 8)^(k+1)))^2 * h0

lemma sq_csqrt (z : ℂ) (hz : z ≠ 0) : sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz,← exp_nat_mul]
  convert Complex.exp_log hz using 2 <;> ring

lemma eta_S_sq (z : ℂ) (hz : 0<z.im) : eta (-1/z)^2 = (-I)*z*eta z^2 := by
  have e : eta (-1/z) = (sqrt I)⁻¹*(sqrt z * eta z) := eta_comp_eq_csqrt_I_inv hz
  rw [e,mul_pow,mul_pow,inv_pow,sq_csqrt I I_ne_zero,sq_csqrt z (ne_zero (⟨z,hz⟩:ℍ)),inv_I]
  ring

lemma h_fricke (z : ℂ) (hz : 0<z.im) : h (W z) = -2*z^2*h z := by
  have hz' : 0<(2*z).im := by simpa [mul_im] using hz
  have hz0 := ne_zero (⟨z,hz⟩:ℍ)
  simp only [h,W,eta_S_sq _ hz',show 2*(-1/(2*z)) = -1/z by field_simp,eta_S_sq _ hz]
  linear_combination 2*z^2*eta z^2*eta (2*z)^2*I_sq

lemma W_mem {z : ℂ} (hz : 0<z.im) : 0<(W z).im := by
  have h2 : 0<(2*z).im := by simpa [mul_im] using hz
  simpa [W,neg_div] using (⟨2*z,h2⟩:ℍ).im_inv_neg_coe_pos

lemma q_T (z : ℂ) : Periodic.qParam 4 (z+1) = I*Periodic.qParam 4 z := by
  simp only [Periodic.qParam]
  push_cast
  rw [show 2*(Real.pi:ℂ)*I*(z+1)/4 = Real.pi/2*I + 2*Real.pi*I*z/4 by ring,
    exp_add,exp_pi_div_two_mul_I]

end TunnellFricke
end

section
/-
# The base cusp form for the congruent-number curves

The twelfth power of the eta product is a product of two rational dilates of
the modular discriminant. Its multiplier therefore has finite image, and on
the kernel the eta product is a weight-two cusp form. Its period is one.
Uniform convergence of the truncated products on compact subsets of the disk
identifies the Fourier coefficients with the prescribed integer coefficients.
-/

namespace TunnellEtaValue
open UpperHalfPlane Function MatrixGroups ModularForm
open scoped Manifold Real Topology

noncomputable def etaValue (z : ℍ) : ℂ :=
  eta (4*(z:ℂ))^2 * eta (8*(z:ℂ))^2

end TunnellEtaValue

open UpperHalfPlane MatrixGroups
open TunnellEtaValue

end

section
/- Shifted Jacobi theta functions and their inversion. -/

namespace TunnellIdealTheta
open Complex Finset Real
open scoped Classical
noncomputable section

def shift (u z : ℂ) : ℂ := Complex.exp (π*I*u^2*z)*jacobiTheta₂ (u*z) z

lemma shift_hasSum (u z : ℂ) (hz : 0 < z.im) :
    HasSum (fun k : ℤ => Complex.exp (π*I*((k:ℂ)+u)^2*z)) (shift u z) := by
  apply ((hasSum_jacobiTheta₂_term (u*z) hz).mul_left _).congr_fun
  intro k
  rw [jacobiTheta₂_term,←Complex.exp_add]
  congr 1
  ring

lemma shift_invert (u z : ℂ) (hz : z≠0) :
    shift u (-1/z) = (-I*z)^(1/2:ℂ)*jacobiTheta₂ u z := by
  rw [shift,jacobiTheta₂_functional_equation u z]
  rw [show u*(-1/z)= -(u/z) by ring,jacobiTheta₂_neg_left]
  rw [show (π:ℂ)*I*u^2*(-1/z)= -π*I*u^2/z by ring]
  have h : (-I*z)^(1/2:ℂ)≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by simp) hz))
  field_simp

lemma half_scale {r : ℝ} (hr : 0<r) {w : ℂ} (hw : w≠0) :
    ((r:ℂ)*w)^(1/2:ℂ) = (√r:ℂ)*w^(1/2:ℂ) := by
  have hc : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc hw),Complex.log_ofReal_mul hr hw,add_mul,Complex.exp_add,
    ←Complex.cpow_def_of_ne_zero hw,Complex.ofReal_log hr.le,←Complex.cpow_def_of_ne_zero hc]
  congr 1
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hr.le]
  norm_num

end
end TunnellIdealTheta
end

section
/- Finite Weil trace of a quadratic plane at an odd ramified prime. -/
namespace TunnellRamifiedPlane
open Finset ZMod
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def form (a t : (ZMod p)) (v : (ZMod p)×(ZMod p)) := a*(v.1^2-t*v.2^2)
def gauss (a t : (ZMod p)) : ℂ := ∑ v : (ZMod p)×(ZMod p), (ZMod.stdAddChar (N:=p)) (form a t v)
def trace (a t : (ZMod p)) (f : (ZMod p)×(ZMod p) → ℂ) : ℂ :=
  f (0,0) + gauss a t / (p:ℂ)^2 * ∑ j : (ZMod p), ∑ v : (ZMod p)×(ZMod p), (ZMod.stdAddChar (N:=p)) (j*form a t v)*f v

lemma unary (hp : p≠2) {a : (ZMod p)} (ha : a≠0) :
    ∑ x : (ZMod p), (ZMod.stdAddChar (N:=p)) (a*x^2)=(MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) a * gaussSum (MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) (ZMod.stdAddChar (N:=p)) := by
  classical
  have hc : ringChar (ZMod p)≠2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  let g (y:(ZMod p)) := (ZMod.stdAddChar (N:=p)) (a*y)
  calc
    _ = ∑ y : (ZMod p), ∑ x∈univ.filter (fun x : (ZMod p) => x^2=y),g (x^2) := by
      rw [sum_fiberwise_of_maps_to (fun x _ => mem_univ (x^2))]
    _ = ∑ y : (ZMod p), ((MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) y+1)*g y := by
      apply sum_congr rfl
      intro y _
      have e : ∑ x∈univ.filter (fun x : (ZMod p) => x^2=y), g (x^2) = ∑ _x∈univ.filter (fun x : (ZMod p) => x^2=y),g y :=
        sum_congr rfl (fun x hx => congrArg g (mem_filter.mp hx).2)
      rw [e,sum_const,nsmul_eq_mul]
      have h := quadraticChar_card_sqrts hc y
      rw [Set.toFinset_ofPred] at h
      congr 1
      change _=(quadraticChar (ZMod p) y:ℂ)+1
      exact_mod_cast h
    _ = gaussSum (MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) (AddChar.mulShift (ZMod.stdAddChar (N:=p)) a) := by
      simp only [add_mul,sum_add_distrib,one_mul,g]
      have e := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar p)
      simp only [ha,if_false] at e
      have e1 : (∑ y:(ZMod p), (ZMod.stdAddChar (N:=p)) (a*y))=0 := by simpa only [mul_comm a, Nat.cast_zero] using e
      rw [e1,add_zero]
      simp only [gaussSum,AddChar.mulShift_apply,mul_comm a]
    _ = _ := by
      have e := gaussSum_mulShift_eq (MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) (ZMod.stdAddChar (N:=p)) (Units.mk0 a ha)
      rw [((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).inv] at e
      exact e

theorem gauss_eq (hp : p≠2) {a t:(ZMod p)} (ha:a≠0) (ht:t≠0) :
    gauss a t=(p:ℂ)*(MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) t := by
  classical
  have e : ∀ x y:(ZMod p), form a t (x,y)=a*x^2+(-a*t)*y^2 := by intros; dsimp [form]; ring
  rw [gauss,Fintype.sum_prod_type]
  simp_rw [e,AddChar.map_add_eq_mul,←mul_sum]
  rw [←sum_mul,unary hp ha,unary hp (mul_ne_zero (neg_ne_zero.mpr ha) ht)]
  have hC : ringChar (ZMod p)≠2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have hne : (MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) ≠ 1 := (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr (quadraticChar_ne_one hC)
  have hG := gaussSum_sq hne ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)) (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at hG
  calc
    _ = (MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) (a*(-a*t)) * gaussSum (MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) (ZMod.stdAddChar (N:=p)) ^ 2 := by rw [map_mul (MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) a (-a*t)]; ring
    _ = (p:ℂ)*(MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) ((a^2)*t) := by rw [hG,show a^2*t=a*(-a*t)*(-1) by ring,map_mul (MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) (a*(-a*t)) (-1)]; ring
    _ = _ := by
      have u : (MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) (a^2) = 1 := by
        change ((quadraticChar (ZMod p) (a^2) : ℤ) : ℂ) = 1
        rw [quadraticChar_sq_one' ha,Int.cast_one]
      rw [map_mul (MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) (a^2) t,u,one_mul]

lemma trace_eq (hp : p≠2) {a t:(ZMod p)} (ha:a≠0) (ht:t≠0) (f : (ZMod p)×(ZMod p) → ℂ) :
    trace a t f=f (0,0)+(MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)) t*∑ v ∈ univ.filter (fun v => form a t v=0), f v := by
  classical
  have he : (∑ j : (ZMod p), ∑ v:(ZMod p)×(ZMod p), (ZMod.stdAddChar (N:=p)) (j*form a t v)*f v)= (p:ℂ)*∑ v∈univ.filter (fun v => form a t v=0),f v := by
    rw [sum_comm,sum_filter,mul_sum]
    apply sum_congr rfl
    intro v _
    rw [←sum_mul,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card]
    split_ifs <;> simp
  rw [trace,he,gauss_eq hp ha ht]
  have hn : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  field_simp

theorem trace_anisotropic (hp : p≠2) {a t:(ZMod p)} (ha:a≠0) (ht:t≠0) (hs:¬IsSquare t) (f : (ZMod p)×(ZMod p)→ℂ) :
    trace a t f=0 := by
  classical
  have he : univ.filter (fun v:(ZMod p)×(ZMod p) => form a t v=0) = {(0,0)} := by
    ext ⟨x,y⟩
    simp only [mem_filter,mem_univ,true_and,mem_singleton,form,mul_eq_zero,ha,false_or,sub_eq_zero,Prod.mk.injEq]
    constructor
    · intro h
      by_cases hy : y=0
      · exact ⟨by simpa [hy] using h,hy⟩
      · exfalso; apply hs; refine ⟨x/y,?_⟩
        field_simp; linear_combination -h
    · rintro ⟨rfl,rfl⟩; simp
  rw [trace_eq hp ha ht,he,sum_singleton]
  change _+(quadraticChar (ZMod p) t:ℂ)*_=0
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs]; simp

lemma filter_line (r : (ZMod p)) (f : (ZMod p)×(ZMod p)→ℂ) :
    (∑ v∈univ.filter (fun v:(ZMod p)×(ZMod p) => v.1=r*v.2),f v)=∑ y:(ZMod p),f (r*y,y) := by
  classical
  symm
  apply sum_nbij' (fun y => (r*y,y)) Prod.snd
  · simp
  · simp
  · simp
  · intro v hv; exact Prod.ext (mem_filter.mp hv).2.symm rfl
  · simp

theorem trace_split (hp : p≠2) {a r:(ZMod p)} (ha:a≠0) (hr:r≠0) (f : (ZMod p)×(ZMod p)→ℂ) :
    trace a (r^2) f=(∑ y:(ZMod p), f (r*y,y))+(∑ y:(ZMod p), f (-r*y,y)) := by
  classical
  rw [trace_eq hp ha (pow_ne_zero _ hr),←filter_line,←filter_line]
  change _+(quadraticChar (ZMod p) (r^2):ℂ)*_=_
  rw [quadraticChar_sq_one' hr,Int.cast_one,one_mul]
  have h0 : f (0,0)=∑ v:(ZMod p)×(ZMod p), if v=(0,0) then f v else 0 := by simp
  rw [h0,sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  have h : form a (r^2) (x,y)=0 ↔ x=r*y ∨ x= -r*y := by
    rw [form,show (x^2-r^2*y^2)=(x-r*y)*(x- -r*y) by ring,mul_eq_zero,mul_eq_zero]
    simp only [ha,false_or,sub_eq_zero]
  have hi (e : x=r*y) (e' : x= -r*y) : y=0 := by
    have h2 : (2:(ZMod p))≠0 := by
      change ¬ ((2:ℕ):(ZMod p))=0
      rw [ZMod.natCast_eq_zero_iff]
      intro h; exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out:p.Prime) Nat.prime_two).mp h)
    have z : 2*r*y=0 := by linear_combination e'-e
    exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero h2 hr)
  by_cases e : x=r*y <;> by_cases e' : x= -r*y
  · obtain rfl := hi e e'; simp_all
  · have hxy : (x,y)≠(0,0) := by rintro ⟨⟩; simp at e'
    change (if (x,y)=(0,0) then _ else _) + (if form a (r^2) (x,y)=0 then _ else _) = (if x=r*y then _ else _)+(if x= -r*y then _ else _)
    rw [if_neg hxy]
    rw [if_pos (h.mpr (Or.inl e)),if_pos e,if_neg e']; simp
  · have hxy : (x,y)≠(0,0) := by rintro ⟨⟩; simp at e
    change (if (x,y)=(0,0) then _ else _) + (if form a (r^2) (x,y)=0 then _ else _) = (if x=r*y then _ else _)+(if x= -r*y then _ else _)
    rw [if_neg hxy]
    rw [if_pos (h.mpr (Or.inr e')),if_neg e,if_pos e']
  · have hxy : (x,y)≠(0,0) := by rintro ⟨⟩; simp at e
    change (if (x,y)=(0,0) then _ else _) + (if form a (r^2) (x,y)=0 then _ else _) = (if x=r*y then _ else _)+(if x= -r*y then _ else _)
    rw [if_neg hxy]
    rw [if_neg (fun hx => (h.mp hx).elim e e'),if_neg e,if_neg e']

end
end TunnellRamifiedPlane
end

section
/- The product of local Weil trace densities equals the sum of line families over the squarefree modulus. -/
namespace TunnellLineDensity
open TunnellRamifiedPlane Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
abbrev RootsAt (t : K) (x : K×K) := {r:K // r^2=t ∧ x.1=r*x.2}
def density (t : K) (x : K×K) := Nat.card (RootsAt t x)

lemma scale (t k : K) (hk : k≠0) (x : K×K) : density t (k*x.1,k*x.2)=density t x := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro r; apply and_congr_right; intro _
  change k*x.1=r*(k*x.2) ↔ x.1=r*x.2
  rw [mul_left_comm,mul_right_inj' hk]

lemma roots_sum {p : ℕ} [Fact p.Prime] (hp : p≠2) {a t : ZMod p} (ha : a≠0) (ht : t≠0) (f : ZMod p×ZMod p→ℂ) :
    TunnellRamifiedPlane.trace a t f=∑ x, (density t x:ℂ)*f x := by
  classical
  by_cases h : IsSquare t
  · obtain ⟨r,hr⟩ := h
    have hrr : t=r^2 := by simpa [pow_two] using hr
    have hr0 : r≠0 := by intro hz; apply ht; rw [hrr,hz,zero_pow (by decide)]
    have h2 : (2:ZMod p)≠0 := fun e => hp ((Nat.prime_dvd_prime_iff_eq (Fact.out:p.Prime) Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp e))
    have he : r≠ -r := fun hh => hr0 ((mul_eq_zero.mp (show (2:ZMod p)*r=0 by rw [two_mul,add_eq_zero_iff_eq_neg]; exact hh)).resolve_left h2)
    rw [hrr,trace_split hp ha hr0,←filter_line,←filter_line,sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl; intro x _
    have hh : density (r^2) x=(if x.1=r*x.2 then 1 else 0)+(if x.1= -r*x.2 then 1 else 0) := by
      let S : Finset (ZMod p) := {r,-r}
      have hset : univ.filter (fun v:ZMod p => v^2=r^2 ∧ x.1=v*x.2)=S.filter (fun v => x.1=v*x.2) := by
        ext v; simp [S,sq_eq_sq_iff_eq_or_eq_neg]
      have hc : density (r^2) x=(univ.filter (fun v:ZMod p => v^2=r^2 ∧ x.1=v*x.2)).card := by
        rw [density,Nat.card_eq_fintype_card]; exact Fintype.card_subtype _
      rw [hc,hset]; dsimp only [S]; rw [Finset.card_filter,Finset.sum_insert (by simpa using he),Finset.sum_singleton]
    rw [hh]; split_ifs <;> simp [two_mul]
  · rw [trace_anisotropic hp ha ht h]
    symm; apply sum_eq_zero; intro x _
    have hE : IsEmpty (RootsAt t x) := ⟨fun r => h ⟨r.val,by simpa only [pow_two] using r.property.1.symm⟩⟩
    letI := hE
    simp [density]

end
end TunnellLineDensity
end

section
/- Isotropic subgroups in the product of the ramified discriminant planes factor into lines. -/
namespace TunnellRamifiedLines
open Finset
noncomputable section

variable {F : Type*} [Field F]

variable {d : ℕ}
abbrev P (d : ℕ) := ↥d.primeFactors
abbrev Packet (d : ℕ) := (p : P d) → ZMod p.val × ZMod p.val
private instance prime (p : P d) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩

lemma selector (r : (p : P d) → ZMod p.val) : ∃ a : ℕ, ∀ p : P d, (a:ZMod p.val)=r p := by
  classical
  have hpair : Set.Pairwise (univ : Finset (P d)) (fun a b : P d => Nat.Coprime a.val b.val) := by
    intro i _ j _ e; exact (Nat.coprime_primes (prime i).out (prime j).out).mpr (fun h => e (Subtype.ext h))
  let A := Nat.chineseRemainderOfFinset (fun p : P d => (r p).val) Subtype.val univ (fun p _ => (prime p).out.ne_zero) hpair
  refine ⟨A.val,fun p => ?_⟩
  have e := A.property p (mem_univ p)
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr e |>.trans (ZMod.natCast_zmod_val _)

end
end TunnellRamifiedLines
end

section
/- Reduction of the integral binary components to their ramified discriminant coordinates. -/
namespace TunnellGluePacket
open TunnellRamifiedLines
noncomputable section
variable {d : ℕ}

lemma int_dvd (hs : Squarefree d) {z : ℤ} (h : ∀ i : P d, (i.val:ℤ)∣z) : (d:ℤ)∣z := by
  rw [←Nat.prod_primeFactors_of_squarefree hs,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hpq).isCoprime
  · intro p hp; exact h ⟨p,hp⟩

end
end TunnellGluePacket
end

section
/- Identification of the rectangular translates with the odd discriminant coordinates of a quadratic ideal. -/
namespace TunnellRectangularClasses
open TunnellRamifiedLines TunnellGluePacket
noncomputable section
variable {d : ℕ}
private instance prime (i : P d) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩

def reduce (i : P d) : ZMod d →+* ZMod i.val := ZMod.castHom (Nat.dvd_of_mem_primeFactors i.property) _

lemma red_ext (hs : Squarefree d) {r s : ZMod d} (h : ∀ i : P d, reduce i r=reduce i s) : r=s := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective r
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective s
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub a b d).mpr (int_dvd hs fun i => ?_)
  have hi := h i; rw [map_intCast,map_intCast] at hi
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi

def redEquiv (hs : Squarefree d) : ZMod d ≃ ((i : P d) → ZMod i.val) := by
  apply Equiv.ofBijective (fun s i => reduce i s)
  constructor
  · intro a b h; exact red_ext hs (congrFun h)
  · intro r; obtain ⟨k,hk⟩ := selector r; exact ⟨k,funext fun i => (map_natCast (reduce i) k).trans (hk i)⟩

end
end TunnellRectangularClasses
end

section
/- The translated theta packet of the even rank-one lattice.  The index D is twice
the positive integral coefficient of its quadratic form. -/
namespace TunnellRankOnePacket
open Complex Finset Real TunnellIdealTheta
open scoped Classical
noncomputable section

def packet (D : ℕ) [NeZero D] (r : ZMod D) (z : ℂ) : ℂ :=
  shift ((r.val:ℂ)/D) ((D:ℂ)*z)

def kernel (D : ℕ) (z : ℂ) (u : ℤ) := Complex.exp (π*I*(u:ℂ)^2*z/D)

def phase (D : ℕ) [NeZero D] (r : ZMod D) := Complex.exp (π*I*(r.val:ℂ)^2/D)

lemma packet_hasSum {D : ℕ} [NeZero D] (r : ZMod D) {z : ℂ} (hz : 0<z.im) :
    HasSum (fun l : ℤ => kernel D z (D*l+r.val)) (packet D r z) := by
  have hD : (D:ℂ)≠0 := by exact_mod_cast NeZero.ne D
  have hp : (0:ℝ)<D := Nat.cast_pos.mpr (NeZero.pos D)
  apply (shift_hasSum ((r.val:ℂ)/D) ((D:ℂ)*z) (by simpa [Complex.mul_im] using (mul_pos hp hz))).congr_fun
  intro l
  unfold kernel
  congr 1
  push_cast
  field_simp

lemma class_hasSum {D : ℕ} [NeZero D] (r : ZMod D) {z : ℂ} (hz : 0<z.im) :
    HasSum (fun n : ℤ => if (n:ZMod D)=r then kernel D z n else 0) (packet D r z) := by
  let e (l : ℤ) := (D:ℤ)*l+r.val
  have hD : (D:ℤ)≠0 := by exact_mod_cast NeZero.ne D
  have hi : Function.Injective e := fun a b h => mul_left_cancel₀ hD (add_right_cancel h)
  apply (hi.hasSum_iff ?_).mp
  · apply (packet_hasSum r hz).congr_fun
    intro l
    simp [Function.comp_def,e]
  · intro n hn
    split_ifs with h
    · exfalso
      apply hn
      obtain ⟨l,hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (r.val:ℤ) n D).mp (by simpa using h.symm)
      exact ⟨l,by dsimp [e]; omega⟩
    · rfl

lemma jacobi_packet {D : ℕ} [NeZero D] (r : ZMod D) {z : ℂ} (hz : 0<z.im) :
    jacobiTheta₂ ((r.val:ℂ)/D) (z/D) = ∑ s : ZMod D, ZMod.stdAddChar (r*s)*packet D s z := by
  have hp : (0:ℝ)<D := Nat.cast_pos.mpr (NeZero.pos D)
  have hz' : 0<(z/(D:ℂ)).im := by simp [div_eq_mul_inv,Complex.mul_im]; positivity
  apply (hasSum_jacobiTheta₂_term _ hz').unique
  apply (hasSum_sum (s:=univ) (fun s _ => (class_hasSum s hz).mul_left (ZMod.stdAddChar (r*s)))).congr_fun
  intro n
  rw [sum_eq_single (n:ZMod D)]
  · rw [if_pos rfl,show r*(n:ZMod D)=(((r.val:ℤ)*n:ℤ):ZMod D) by push_cast; simp,ZMod.stdAddChar_coe]
    simp only [kernel,jacobiTheta₂_term,←Complex.exp_add,Int.cast_mul,Int.cast_natCast]
    congr 1
    ring
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

theorem packet_S {D : ℕ} [NeZero D] (r : ZMod D) {z : ℂ} (hz : 0<z.im) :
    packet D r (-1/z) = ((-I*z)^(1/2:ℂ)/(√(D:ℝ):ℂ))*
      ∑ s : ZMod D, ZMod.stdAddChar (r*s)*packet D s z := by
  have hD : (D:ℂ)≠0 := by exact_mod_cast NeZero.ne D
  have hp : (0:ℝ)<D := Nat.cast_pos.mpr (NeZero.pos D)
  have hzne : z≠0 := by intro e; simp [e] at hz
  rw [packet, show (D:ℂ)*(-1/z)= -1/(z/D) by field_simp, shift_invert _ _ (div_ne_zero hzne hD),
    jacobi_packet r hz]
  congr 1
  rw [show -I*(z/(D:ℂ))=(((D:ℝ)⁻¹:ℝ):ℂ)*(-I*z) by push_cast; ring,
    half_scale (inv_pos.mpr hp) (mul_ne_zero (by simp) hzne),Real.sqrt_inv,Complex.ofReal_inv]
  ring

end
end TunnellRankOnePacket
end

section
/- Rectangular theta packets for a translated ramified quadratic ideal coset. -/
namespace TunnellRectangularIdeal
open TunnellRankOnePacket
open Finset
open scoped Classical
noncomputable section

lemma offset_sum {D : ℕ} [NeZero D] (r : ℤ) {z : ℂ} (hz : 0<z.im) :
    HasSum (fun l:ℤ => kernel D z ((D:ℤ)*l+r)) (TunnellRankOnePacket.packet D (r:ZMod D) z) := by
  let f (l : ℤ) := (D:ℤ)*l+r
  have hi : Function.Injective f := fun _ _ e => mul_left_cancel₀ (by exact_mod_cast (NeZero.ne D) : (D:ℤ)≠0) (add_right_cancel e)
  have h := class_hasSum (r:ZMod D) hz
  have ht : HasSum (fun l => if ((f l):ZMod D)=(r:ZMod D) then kernel D z (f l) else 0) (TunnellRankOnePacket.packet D (r:ZMod D) z) := by
    apply (hi.hasSum_iff ?_).mpr h
    intro n hn
    split_ifs with e
    · exfalso; apply hn
      obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub r n D).mp e.symm
      exact ⟨k,by dsimp [f]; omega⟩
    · rfl
  simpa [f] using ht

def rect (d a κ : ℕ) [NeZero d] [NeZero a] [NeZero κ] (b s : ℤ) (z : ℂ) :=
  ∑ i : ZMod a,
    TunnellRankOnePacket.packet (2*κ*a) ((2*(κ:ℤ)*b*i.val:ℤ):ZMod (2*κ*a)) z *
    TunnellRankOnePacket.packet (2*κ*a*d) (((2*(κ:ℤ)*(d:ℤ)*i.val+2*κ*a*s):ℤ):ZMod (2*κ*a*d)) z

def term (d a κ : ℕ) (b s : ℤ) (z : ℂ) (x : ℤ×ℤ) :=
  Complex.exp (2*Real.pi*Complex.I*z*κ*((a*x.1+b*x.2:ℤ)^2+(d:ℂ)*((x.2:ℂ)+(a:ℂ)*s/d)^2)/a)

private lemma product_sum {X Y : Type*} {f : X→ℂ} {g : Y→ℂ} {x y : ℂ} (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun z:X×Y => f z.1*g z.2) (x*y) := hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

set_option maxHeartbeats 600000 in
theorem translated (d a κ : ℕ) [NeZero d] [NeZero a] [NeZero κ] (b s : ℤ) {z : ℂ} (hz : 0<z.im) :
    HasSum (term d a κ b s z) (rect d a κ b s z) := by
  classical
  let weight (i : ZMod a) (x : ℤ×ℤ) := if (x.2:ZMod a)=i then term d a κ b s z x else 0
  unfold rect
  have hterm (i : ZMod a) : HasSum (weight i)
      (TunnellRankOnePacket.packet (2*κ*a) ((2*(κ:ℤ)*b*i.val:ℤ):ZMod (2*κ*a)) z *
      TunnellRankOnePacket.packet (2*κ*a*d) (((2*(κ:ℤ)*(d:ℤ)*i.val+2*κ*a*s):ℤ):ZMod (2*κ*a*d)) z) := by
    let f (l : ℤ×ℤ) := (l.1-b*l.2,(a:ℤ)*l.2+i.val)
    have hi : Function.Injective f := by
      intro l k e
      have he := congrArg Prod.snd e
      have hk := mul_left_cancel₀ (by exact_mod_cast (NeZero.ne a) : (a:ℤ)≠0) (add_right_cancel he)
      have hr := congrArg Prod.fst e; change l.1-b*l.2=k.1-b*k.2 at hr
      exact Prod.ext (by rw [hk] at hr; exact sub_left_inj.mp hr) hk
    apply (hi.hasSum_iff ?_).mp
    · have h₁ := offset_sum (D:=2*κ*a) (2*(κ:ℤ)*b*i.val) hz
      have h₂ := offset_sum (D:=2*κ*a*d) (2*(κ:ℤ)*(d:ℤ)*i.val+2*κ*a*s) hz
      have H := product_sum h₁ h₂
      apply H.congr_fun
      rintro ⟨l,k⟩
      simp only [Function.comp_apply,f,weight,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,zero_add,ZMod.natCast_zmod_val,ite_true]
      simp only [term,kernel,←Complex.exp_add]
      congr 1; push_cast
      have ha : (a:ℂ)≠0 := by exact_mod_cast NeZero.ne a
      have hd : (d:ℂ)≠0 := by exact_mod_cast NeZero.ne d
      have hk : (κ:ℂ)≠0 := by exact_mod_cast NeZero.ne κ
      field_simp; ring
    · rintro ⟨x,y⟩ he
      unfold weight
      split_ifs with h
      · exfalso; apply he
        obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (i.val:ℤ) y a).mp (by simpa using h.symm)
        exact ⟨(x+b*k,k),Prod.ext (by dsimp [f]; ring) (by dsimp [f]; omega)⟩
      · rfl
  apply (hasSum_sum (s:=univ) (fun i _ => hterm i)).congr_fun
  intro x; simp [weight]

end
end TunnellRectangularIdeal
end

section
/- The arithmetic trace of the rectangular theta series in orthogonal local coordinates. -/
namespace TunnellDensityTrace
open TunnellRamifiedLines TunnellRectangularClasses TunnellLineDensity TunnellGluePacket
open TunnellRectangularIdeal
open scoped Classical
noncomputable section
variable {d : ℕ}
private instance prime (i : P d) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩

def shifts (hs : Squarefree d) (k : (i : P d) → (ZMod i.val)ˣ) : Packet d ≃ ZMod d×ZMod d where
  toFun x := ((redEquiv hs).symm (fun i => (k i:ZMod i.val)*(x i).1),
    (redEquiv hs).symm (fun i => (k i:ZMod i.val)*(x i).2))
  invFun w i := (((k i)⁻¹:ZMod i.val)*reduce i w.1,((k i)⁻¹:ZMod i.val)*reduce i w.2)
  left_inv x := by
    funext i; apply Prod.ext
    · change ((k i)⁻¹:ZMod i.val) * ((redEquiv hs) ((redEquiv hs).symm _)) i = (x i).1
      rw [Equiv.apply_symm_apply]; exact inv_mul_cancel_left₀ (Units.ne_zero (k i)) _
    · change ((k i)⁻¹:ZMod i.val) * ((redEquiv hs) ((redEquiv hs).symm _)) i = (x i).2
      rw [Equiv.apply_symm_apply]; exact inv_mul_cancel_left₀ (Units.ne_zero (k i)) _
  right_inv w := by
    apply Prod.ext
    · apply (redEquiv hs).injective
      rw [Equiv.apply_symm_apply]; funext i; change (k i:ZMod i.val)*(((k i)⁻¹:ZMod i.val)*_)=_; exact mul_inv_cancel_left₀ (Units.ne_zero (k i)) _
    · apply (redEquiv hs).injective
      rw [Equiv.apply_symm_apply]; funext i; change (k i:ZMod i.val)*(((k i)⁻¹:ZMod i.val)*_)=_; exact mul_inv_cancel_left₀ (Units.ne_zero (k i)) _

lemma shifts_apply (hs : Squarefree d) (k : (i : P d) → (ZMod i.val)ˣ) (x : Packet d) (i : P d) :
    (reduce i (shifts hs k x).1,reduce i (shifts hs k x).2)=((k i:ZMod i.val)*(x i).1,(k i:ZMod i.val)*(x i).2) := by
  apply Prod.ext
  · exact congrFun ((redEquiv hs).apply_symm_apply _) i
  · exact congrFun ((redEquiv hs).apply_symm_apply _) i

end
end TunnellDensityTrace
end

section
/- Recovering the rectangular shift after adjoining orthogonal ramified packet coordinates. -/
namespace TunnellDensityTrace
open TunnellRamifiedLines TunnellRectangularClasses Finset
open scoped Classical
noncomputable section
variable {d : ℕ}
private instance prime_for_density_shift (i : P d) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩

def complementaryUnit (hs : Squarefree d) (i : P d) : (ZMod i.val)ˣ :=
  ZMod.unitOfCoprime (d/i.val) (Nat.coprime_of_squarefree_mul (by rwa [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors i.property)]))

def assemble (x : (i : P d) → ZMod i.val) : ZMod d := ∑ i : P d, (((d/i.val)*(x i).val:ℕ):ZMod d)

lemma reduce_assemble (x : (i : P d) → ZMod i.val) (i : P d) :
    reduce i (assemble x)=((d/i.val:ℕ):ZMod i.val)*x i := by
  rw [assemble,map_sum,Finset.sum_eq_single i]
  · rw [map_natCast,Nat.cast_mul,ZMod.natCast_zmod_val]
  · intro j _ hj
    have hc : i.val.Coprime j.val := (Nat.coprime_primes (prime_for_density_shift i).out (prime_for_density_shift j).out).mpr (fun e => hj (Subtype.ext e.symm))
    have hj' := Nat.dvd_of_mem_primeFactors j.property
    have h : i.val ∣ d/j.val := Nat.dvd_div_of_mul_dvd (hc.symm.mul_dvd_of_dvd_of_dvd hj' (Nat.dvd_of_mem_primeFactors i.property))
    simp [map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr h]
  · simp

theorem shifts_eq (hs : Squarefree d) (x : Packet d) :
    shifts hs (complementaryUnit hs) x = (assemble (fun i => (x i).1),assemble (fun i => (x i).2)) := by
  apply Prod.ext
  · apply red_ext hs; intro i; rw [reduce_assemble]
    have h := congrArg Prod.fst (shifts_apply hs (complementaryUnit hs) x i)
    simpa [complementaryUnit] using h
  · apply red_ext hs; intro i; rw [reduce_assemble]
    have h := congrArg Prod.snd (shifts_apply hs (complementaryUnit hs) x i)
    simpa [complementaryUnit] using h

end
end TunnellDensityTrace
end

section
/- A reduction proof for Γ₀(2) in the coordinates (a,b,c,d) representing
the integer matrix with rows (a,b) and (2c,d). -/
namespace TunnellEtaLevel

lemma centered (b a : ℤ) (ha : a≠0) :
    ∃ n : ℤ, 2*(b+n*a).natAbs≤a.natAbs := by
  have pos : 0<a.natAbs := Int.natAbs_pos.mpr ha
  let r := b.bmod a.natAbs
  let q := b.bdiv a.natAbs
  have bound := (Int.bmod_eq_iff (a:=b) pos).mp (rfl : b.bmod a.natAbs=r)
  have he : r+(a.natAbs:ℤ)*q=b := by simpa [q,r,mul_comm] using Int.bmod_add_bdiv b a.natAbs
  by_cases h : 0≤a
  · have ee : (a.natAbs:ℤ)=a := by omega
    rw [ee] at he
    refine ⟨-q,?_⟩
    rw [show b+ -q*a=r by linear_combination -he]
    omega
  · have ee : (a.natAbs:ℤ)= -a := by omega
    rw [ee] at he
    refine ⟨q,?_⟩
    rw [show b+q*a=r by linear_combination -he]
    omega

theorem gamma_two_induction (P : ℤ→ℤ→ℤ→ℤ→Prop)
    (base : ∀ a b d, a*d=1 → P a b 0 d)
    (T : ∀ n a b c d, P (a+2*n*c) (b+n*d) c d → P a b c d)
    (U : ∀ n a b c d, P a b (c+n*a) (d+2*n*b) → P a b c d)
    {a b c d : ℤ} (det : a*d-2*b*c=1) : P a b c d := by
  suffices ∀ m : ℕ, ∀ a b c d : ℤ, a.natAbs=m → a*d-2*b*c=1 → P a b c d by exact this _ _ _ _ _ rfl det
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b c d hm det
    have ha : a≠0 := by
      intro h
      have he : 2*(b*c) = -1 := by rw [h] at det; linear_combination -det
      omega
    obtain ⟨n,hn⟩ := centered c a ha
    let r := c+n*a
    let e := d+2*n*b
    apply U n
    change P a b r e
    have det' : a*e-2*b*r=1 := by dsimp [e,r]; linear_combination det
    by_cases hr : r=0
    · subst_vars; rw [hr]; apply base; simpa [hr] using det'
    · obtain ⟨j,hj⟩ := centered a (2*r) (mul_ne_zero (by decide) hr)
      apply T j
      let u := a+2*j*r
      have hu : u.natAbs < m := by
        change 2*r.natAbs≤a.natAbs at hn
        rw [show a+j*(2*r)=u by dsimp [u]; ring,Int.natAbs_mul] at hj
        norm_num at hj
        omega
      apply ih _ hu _ _ _ _ rfl
      linear_combination det'

end TunnellEtaLevel
end

section
/- Translation and lower unipotent laws for the level-two eta product. -/
namespace TunnellEtaLevel
open Complex TunnellFricke Matrix MatrixGroups ModularGroup
open UpperHalfPlane hiding I
open scoped ModularForm
noncomputable section

lemma trans_one (z : ℂ) : h (z+1)=I*h z := by
  rw [present,q_T,disk_rot,present z,mul_assoc]

lemma trans (n : ℤ) (z : ℂ) : h (z+(n:ℂ))=I^n*h z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    simpa [zpow_add₀ I_ne_zero,add_assoc,mul_left_comm,mul_comm,mul_assoc] using
      (trans_one (z+k)).trans (congrArg (I*·) ih)
  | pred k ih =>
    let m : ℤ := -(k:ℤ)
    change h (z+(m:ℂ))=I^m*h z at ih
    change h (z+((m-1:ℤ):ℂ))=I^(m-1)*h z
    have he := trans_one (z+(m:ℂ)-1)
    rw [sub_add_cancel,ih] at he
    simp only [Int.cast_sub,Int.cast_one]
    rw [show z+((m:ℂ)-1)=z+(m:ℂ)-1 by ring]
    apply mul_left_cancel₀ I_ne_zero
    rw [←he,zpow_sub₀ I_ne_zero,zpow_one]
    field_simp

lemma lower (n : ℤ) (z : ℍ) :
    h ((z:ℂ)/(2*(n:ℂ)*z+1))=I^(-n)*(2*(n:ℂ)*z+1)^2*h z := by
  let w := W (z:ℂ) + ((-n:ℤ):ℂ)
  have hw : 0<w.im := by simpa [w] using W_mem z.im_pos
  have hw₀ := ne_zero (⟨w,hw⟩:ℍ)
  have hden : 2*(n:ℂ)*z+1≠0 := by
    have H := linear_ne_zero (cd:=![(2*(n:ℝ)),1]) z (by
      intro he; have hh := congrFun he 1; norm_num at hh)
    simpa using H
  have hW : W w=(z:ℂ)/(2*(n:ℂ)*z+1) := by
    rw [W,div_eq_div_iff (mul_ne_zero two_ne_zero hw₀) hden]
    dsimp [w,W]; push_cast; field_simp [z.ne_zero]; ring
  rw [←hW,h_fricke _ hw,show h w=I^(-n)*h (W z) from trans (-n) _,h_fricke _ z.im_pos]
  dsimp [w,W]; push_cast; field_simp [z.ne_zero]; ring

def mat (a b c d : ℤ) (hd : a*d-2*b*c=1) : SL(2,ℤ) :=
  ⟨!![a,b;2*c,d],by simp [Matrix.det_fin_two]; linear_combination hd⟩

def H (z : ℍ) := h (z:ℂ)

lemma slash_mat (a b c d : ℤ) (hd : a*d-2*b*c=1) (z : ℍ) :
    (H ∣[(2:ℤ)] (mat a b c d hd)) z =
      h (((a:ℂ)*z+b)/(2*(c:ℂ)*z+d))*(2*(c:ℂ)*z+d)^(-(2:ℤ)) := by
  rw [ModularForm.SL_slash_apply]
  unfold H
  rw [UpperHalfPlane.coe_specialLinearGroup_apply,ModularGroup.denom_apply]
  simp [mat]

lemma upper_slash (n : ℤ) : H ∣[(2:ℤ)] (mat 1 n 0 1 (by ring)) = I^n • H := by
  ext z : 1
  simp [slash_mat,trans,H]

lemma lower_slash (n : ℤ) : H ∣[(2:ℤ)] (mat 1 0 n 1 (by ring)) = I^(-n) • H := by
  ext z : 1
  rw [slash_mat]
  simp only [Int.cast_one,one_mul,Int.cast_zero,add_zero,lower,Pi.smul_apply,smul_eq_mul,H,
    _root_.zpow_neg,zpow_ofNat]
  have hden : 2*(n:ℂ)*z+1≠0 := by
    have HH := linear_ne_zero (cd:=![(2*(n:ℝ)),1]) z (by
      intro he; have hh := congrFun he 1; norm_num at hh)
    simpa using HH
  field_simp [hden]

lemma phase {u v : ℤ} (e : (u:ZMod 4)=(v:ZMod 4)) : I^u=I^v := by
  rw [I_zpow_eq_zpow_mod u,I_zpow_eq_zpow_mod v]
  exact congrArg (I^·) ((ZMod.intCast_eq_intCast_iff' u v 4).mp e)

set_option maxRecDepth 8000 in
lemma phase_upper (a b c d n : ℤ) (det : a*d-2*b*c=1) :
    I^((a+2*n*c)*(b+n*d-c))=I^n*I^(a*(b-c)) := by
  rw [←zpow_add₀ I_ne_zero]
  apply phase
  push_cast
  have t : ∀ a b c d n : ZMod 4, a*d-2*b*c=1 →
      (a+2*n*c)*(b+n*d-c)=n+a*(b-c) := by decide
  apply t a b c d n
  simpa using congrArg (fun x : ℤ => (x:ZMod 4)) det

set_option maxRecDepth 8000 in
lemma phase_lower (a b c d n : ℤ) (det : a*d-2*b*c=1) :
    I^(a*(b-(c+n*a)))=I^(-n)*I^(a*(b-c)) := by
  rw [←zpow_add₀ I_ne_zero]
  apply phase
  push_cast
  have t : ∀ a b c d n : ZMod 4, a*d-2*b*c=1 →
      a*(b-(c+n*a))= -n+a*(b-c) := by decide
  apply t a b c d n
  simpa using congrArg (fun x : ℤ => (x:ZMod 4)) det
end
end TunnellEtaLevel
end

section
/- The conductor-32 eta product transforms with trivial character on Γ₀(32). -/
namespace TunnellEtaLevel
open Complex TunnellFricke Matrix MatrixGroups ModularGroup CongruenceSubgroup TunnellEtaValue
open UpperHalfPlane hiding I
open scoped ModularForm
noncomputable section

lemma left_upper (a b c d n : ℤ) (hd : a*d-2*b*c=1) :
    mat 1 n 0 1 (by ring)*mat a b c d hd=
      mat (a+2*n*c) (b+n*d) c d (by linear_combination hd) := by
  apply Subtype.ext
  change !![(1:ℤ),n;0,1]*!![a,b;2*c,d]=!![a+2*n*c,b+n*d;2*c,d]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_two] <;> ring

lemma left_lower (a b c d n : ℤ) (hd : a*d-2*b*c=1) :
    mat 1 0 n 1 (by ring)*mat a b c d hd=
      mat a b (c+n*a) (d+2*n*b) (by linear_combination hd) := by
  apply Subtype.ext
  change !![(1:ℤ),0;2*n,1]*!![a,b;2*c,d]=!![a,b;2*(c+n*a),d+2*n*b]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_two] <;> ring

lemma cancel_phase (w : ℂ) (nw : w≠0) (f g : ℍ → ℂ) (e : w • f = w • g) : f=g := by
  ext z : 1
  exact mul_left_cancel₀ nw (congrFun e z)

lemma gamma_two (a b c d : ℤ) (hd : a*d-2*b*c=1) :
    H ∣[(2:ℤ)] (mat a b c d hd)= I^(a*(b-c)) • H := by
  let P (a b c d : ℤ) := ∀ hd : a*d-2*b*c=1,
    H ∣[(2:ℤ)] (mat a b c d hd)=I^(a*(b-c)) • H
  suffices P a b c d from this hd
  apply gamma_two_induction P _ _ _ hd
  · intro a b d e hd
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using upper_slash b
    · ext z : 1
      rw [slash_mat]
      simp [H,show -(z:ℂ)+(b:ℂ) = -(z+(-b:ℤ)) by push_cast; ring,trans]
      rw [show ((b:ℂ)+ -(z:ℂ)) / -1=(z:ℂ)+((-b:ℤ):ℂ) by push_cast; ring,trans,_root_.zpow_neg]
  · intro n a b c d ih hd
    have he := ih (by linear_combination hd)
    rw [←left_upper a b c d n hd,SlashAction.slash_mul,upper_slash,ModularForm.SL_smul_slash,phase_upper _ _ _ _ _ hd,mul_smul] at he
    exact cancel_phase _ (zpow_ne_zero _ I_ne_zero) _ _ he
  · intro n a b c d ih hd
    have he := ih (by linear_combination hd)
    rw [←left_lower a b c d n hd,SlashAction.slash_mul,lower_slash,ModularForm.SL_smul_slash,phase_lower _ _ _ _ _ hd,mul_smul] at he
    exact cancel_phase _ (zpow_ne_zero _ I_ne_zero) _ _ he

lemma physical (z : ℍ) : etaValue z = h (4*(z:ℂ)) := by
  simp [etaValue,h,show 2*(4*(z:ℂ))=8*z by ring]

theorem eta_level (g : SL(2,ℤ)) (hg : g∈Gamma0 32) (z : ℍ) :
    etaValue (g • z)=denom g z^2*etaValue z := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  let a := g 0 0
  let b := g 0 1
  let d := g 1 1
  have hdet : a*d-2*(4*b)*(4*c)=1 := by
    have e := g.property
    rw [Matrix.det_fin_two,hc] at e
    dsimp [a,b,d]; norm_num at e; linear_combination e
  let w : ℍ := ⟨4*(z:ℂ),by simpa [Complex.mul_im] using z.im_pos⟩
  have ee := congrFun (gamma_two a (4*b) (4*c) d hdet) w
  have ep : I^(a*(4*b-4*c))=1 := by
    rw [show a*(4*b-4*c)=4*(a*(b-c)) by ring,_root_.zpow_mul]
    simp [zpow_ofNat,I_pow_four]
  rw [slash_mat,ep,one_smul] at ee
  have hd : denom g z=2*((4*c:ℤ):ℂ)*(w:ℂ)+(d:ℂ) := by
    simp [ModularGroup.denom_apply,hc,w,d]; ring
  have he : 4*((g • z:ℍ):ℂ)=((a:ℂ)*(w:ℂ)+((4*b:ℤ):ℂ))/denom g z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [ModularGroup.denom_apply,a,b,w,mul_div_assoc',mul_add]; ring
  rw [physical,physical,he,hd]
  change h _ * _ = h (w:ℂ) at ee
  have hn := hd ▸ denom_ne_zero g z
  rw [_root_.zpow_neg,zpow_ofNat,←div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hn)] at ee
  simpa [mul_comm,w] using ee
end
end TunnellEtaLevel
end

section
/- Divisibility of levels and the weight-two height factor. -/
namespace TunnellRankinIntegral
open Complex Matrix MatrixGroups ModularGroup CongruenceSubgroup
open TunnellEtaValue
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

lemma gamma_dvd {N L : ℕ} (h : N∣L) {g : SL(2,ℤ)} (hg : g∈Gamma0 L) : g∈Gamma0 N :=
  Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (dvd_trans (by exact_mod_cast h) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg))))

lemma height_cancel (y : ℝ) {J : ℂ} (hn : J≠0) :
    (((y/‖J‖^2:ℝ):ℂ)^2*J^2)*(conj J)^2=(y:ℂ)^2 := by
  have hh : (‖J‖:ℂ)^2=J*conj J := by
    rw [mul_conj,normSq_eq_norm_sq,ofReal_pow]
  rw [ofReal_div,ofReal_pow,hh]
  field_simp [hn]

end
end TunnellRankinIntegral
end

section
/- Coset representatives of a congruence subgroup. -/
namespace TunnellRankinIntegral
open Matrix MatrixGroups ModularGroup CongruenceSubgroup
noncomputable section

abbrev Cosets (L : ℕ) := SL(2,ℤ) ⧸ Gamma0 L

def rep {L : ℕ} (q : Cosets L) : SL(2,ℤ) := q.out⁻¹

def cosetProd {L : ℕ} (p : Cosets L × Gamma0 L) : SL(2,ℤ) := p.2.val*rep p.1

lemma cosetProd_class {L : ℕ} (q : Cosets L) (g : Gamma0 L) :
    (QuotientGroup.mk (cosetProd (q,g))⁻¹:Cosets L)=q := by
  change QuotientGroup.mk ((g.val*q.out⁻¹)⁻¹)=q
  rw [_root_.mul_inv_rev,inv_inv,QuotientGroup.mk_mul_of_mem _ ((Gamma0 L).inv_mem g.property)]
  exact Quotient.out_eq' _

lemma cosetProd_bijective (L : ℕ) : Function.Bijective (cosetProd (L:=L)) := by
  constructor
  · rintro ⟨q,g⟩ ⟨w,h⟩ eq
    have e := congrArg (fun γ : SL(2,ℤ) => (QuotientGroup.mk γ⁻¹:Cosets L)) eq
    rw [cosetProd_class,cosetProd_class] at e
    subst w
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel eq))
  · intro g
    let q : Cosets L := QuotientGroup.mk g⁻¹
    have he : ((g⁻¹:SL(2,ℤ)):Cosets L)=((q.out:SL(2,ℤ)):Cosets L) := (Quotient.out_eq' q).symm
    have hh := QuotientGroup.eq.mp he
    rw [inv_inv] at hh
    exact ⟨(q,⟨g*q.out,hh⟩),by simp [cosetProd,rep]⟩

end
end TunnellRankinIntegral
end

section
/- The unnormalized Petersson sum over the translates of the modular polygon. -/
namespace TunnellRankinIntegral
open Complex Matrix MatrixGroups ModularGroup CongruenceSubgroup
open TunnellEtaValue Set MeasureTheory
open UpperHalfPlane hiding I
open scoped ComplexConjugate ENNReal
noncomputable section

def petersson (L : ℕ) (F : ℍ→ℂ) : ℂ :=
  ∑' q : Cosets L, ∫ z in fdo,F (rep q • z)

end
end TunnellRankinIntegral
end

section
/- The weight-two eta pairing and its integrability on the level-32 tiles. -/
namespace TunnellHalfPairing
open ModularForm Complex MeasureTheory MatrixGroups ModularGroup CongruenceSubgroup UpperHalfPlane
open scoped UpperHalfPlane ComplexConjugate
noncomputable section
def pair (F : ℍ→ℂ) (z : ℍ) := (z.im:ℂ)^2*(ModularForm.eta (4*(z:ℂ))^2*ModularForm.eta (8*(z:ℂ))^2)*conj (F z)
def regular (F : ℍ→ℂ) :=
  Measurable (pair F) ∧ (∀ (g : Gamma0 32) z, pair F (g.val • z)=pair F z) ∧
  ∀ q : SL(2,ℤ) ⧸ Gamma0 32, IntegrableOn (fun z => pair F (q.out⁻¹ • z)) fdo

end
end TunnellHalfPairing
end

section
/- The eta pairing pulls a level-32 substitution back to the weight-two slash action. -/
namespace TunnellLevelPairing
open Complex Matrix MatrixGroups ModularGroup ModularForm CongruenceSubgroup MeasureTheory
open TunnellRankinIntegral TunnellHalfPairing
open TunnellEtaValue
open UpperHalfPlane hiding I
open scoped ModularForm ComplexConjugate
noncomputable section

lemma pair_eta (F : ℍ→ℂ) (z : ℍ) : pair F z=(z.im:ℂ)^2*etaValue z*conj (F z) := rfl

lemma pair_pull {g : SL(2,ℤ)} (h : g∈Gamma0 32) (F : ℍ→ℂ) (z : ℍ) :
    pair F (g • z)=pair (F ∣[(2:ℤ)] g) z := by
  let J := denom g z
  have hn : J≠0 := denom_ne_zero _ _
  have hc : conj J≠0 := (map_ne_zero conj).mpr hn
  rw [pair_eta,pair_eta,SL_slash_apply,TunnellEtaLevel.eta_level _ h,ModularGroup.im_smul_eq_div_normSq,normSq_eq_norm_sq]
  change ((z.im/‖J‖^2:ℝ):ℂ)^2*(J^2*etaValue z)*conj (F (g • z)) =
      (z.im:ℂ)^2*etaValue z*conj (F (g • z)*J^(-2:ℤ))
  rw [map_mul,map_zpow₀]
  rw [_root_.zpow_neg,zpow_ofNat]
  field_simp [hc]
  linear_combination etaValue z*conj (F (g • z))*height_cancel z.im hn

end
end TunnellLevelPairing
end

section
/- Orthogonal prime-to-prime coordinates of a rectangular discriminant group.
Coordinates are represented by the two perpendicular subgroups M x and p y. -/
namespace TunnellPacketCRT
open Complex Real TunnellRankOnePacket
noncomputable section

def merge {p M : ℕ} (hc : p.Coprime M) : ZMod p × ZMod M ≃ ZMod (p*M) :=
  ((ZMod.unitOfCoprime M hc.symm).mulLeft.prodCongr (ZMod.unitOfCoprime p hc).mulLeft).trans
    (ZMod.chineseRemainder hc).symm.toEquiv

lemma merge_lifts {p M : ℕ} (hc : p.Coprime M) (x y : ℤ) :
    merge hc ((x:ZMod p),(y:ZMod M))=(((M:ℤ)*x+p*y:ℤ):ZMod (p*M)) := by
  apply (ZMod.chineseRemainder hc).injective
  change (ZMod.chineseRemainder hc) ((ZMod.chineseRemainder hc).symm _) = _
  rw [RingEquiv.apply_symm_apply,map_intCast]
  apply Prod.ext <;> simp [Units.mulLeft,Equiv.prodCongr,ZMod.coe_unitOfCoprime]

lemma fourier_split {p M : ℕ} [NeZero p] [NeZero M] (hc : p.Coprime M)
    (x y : ZMod p) (u v : ZMod M) :
    ZMod.stdAddChar (merge hc (x,u)*merge hc (y,v)) =
      ZMod.stdAddChar ((M:ZMod p)*x*y)*ZMod.stdAddChar ((p:ZMod M)*u*v) := by
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨y,rfl⟩ := ZMod.intCast_surjective y
  obtain ⟨u,rfl⟩ := ZMod.intCast_surjective u
  obtain ⟨v,rfl⟩ := ZMod.intCast_surjective v
  have hp : (p:ℂ)≠0 := by exact_mod_cast NeZero.ne p
  have hM : (M:ℂ)≠0 := by exact_mod_cast NeZero.ne M
  rw [merge_lifts,merge_lifts,←Int.cast_mul,
    show (M:ZMod p)*(x:ZMod p)*(y:ZMod p)=(((M:ℤ)*x*y:ℤ):ZMod p) by push_cast; rfl,
    show (p:ZMod M)*(u:ZMod M)*(v:ZMod M)=(((p:ℤ)*u*v:ℤ):ZMod M) by push_cast; rfl]
  rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  push_cast
  let k : ℤ := x*v+u*y
  have e : (2:ℂ)*π*I*((M*x+p*u)*(M*y+p*v))/(p*M) =
      (2*π*I*(M*x*y)/p+2*π*I*(p*u*v)/M) + (k:ℂ)*(2*π*I) := by
    dsimp [k]; push_cast; field_simp; ring
  rw [e,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one,Complex.exp_add]

def expQ (D : ℕ) (j x : ℤ) : ℂ := Complex.exp (π*I*(j:ℂ)*(x:ℂ)^2/D)

lemma expQ_period {D : ℕ} [NeZero D] (hD : Even D) (j x l : ℤ) :
    expQ D j (x+D*l)=expQ D j x := by
  have hD' : (D:ℂ)≠0 := by exact_mod_cast NeZero.ne D
  obtain ⟨k,hk⟩ := hD
  have hk' : (D:ℂ)=(k:ℂ)+k := by exact_mod_cast hk
  let m : ℤ := j*(x*l+k*l^2)
  have e : (π:ℂ)*I*j*((x:ℂ)+D*l)^2/D =
      π*I*j*(x:ℂ)^2/D + (m:ℂ)*(2*π*I) := by
    dsimp [m]; push_cast; field_simp; rw [hk']; ring
  unfold expQ
  push_cast
  rw [e,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

lemma phase_lift {D : ℕ} [NeZero D] (hD : Even D) (j x : ℤ) :
    (phase D (x:ZMod D))^j=expQ D j x := by
  let r : ZMod D := x
  have he : ((r.val:ℤ):ZMod D)=(x:ZMod D) := by simp [r]
  obtain ⟨l,hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (r.val:ℤ) x D).mp he
  have he' : x=(r.val:ℤ)+D*l := by omega
  calc
    _ = expQ D j (r.val:ℤ) := by
      change (Complex.exp (π*I*(r.val:ℂ)^2/D))^j = _
      rw [←Complex.exp_int_mul]
      unfold expQ
      push_cast
      congr 1
      ring
    _ = expQ D j x := by conv_rhs => rw [he',expQ_period hD]

lemma translate_trivial {D : ℕ} [NeZero D] (hD : Even D) (j : ℤ) (hj : (2*(D:ℤ))∣j) (r : ZMod D) :
    (phase D r)^j=1 := by
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective r
  obtain ⟨l,rfl⟩ := hj
  rw [phase_lift hD]
  unfold expQ
  have hp : (D:ℂ)≠0 := by exact_mod_cast NeZero.ne D
  convert Complex.exp_int_mul_two_pi_mul_I (l*x^2) using 2
  push_cast; field_simp

lemma translate_split {p k : ℕ} [NeZero p] [NeZero k] (hc : p.Coprime (2*k)) (j : ℤ)
    (hj : 4*(k:ℤ) ∣ j) (x : ZMod p) (u : ZMod (2*k)) :
    (phase (p*(2*k)) (merge hc (x,u)))^j = ZMod.stdAddChar ((j:ZMod p)*(k:ZMod p)*x^2) := by
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨u,rfl⟩ := ZMod.intCast_surjective u
  obtain ⟨l,hl⟩ := hj
  have he : Even (p*(2*k)) := by exact (even_two.mul_right k).mul_left p
  have hp : (p:ℂ)≠0 := by exact_mod_cast NeZero.ne p
  have hk : (k:ℂ)≠0 := by exact_mod_cast NeZero.ne k
  rw [merge_lifts,phase_lift he,
    show (j:ZMod p)*(k:ZMod p)*(x:ZMod p)^2=(((j:ℤ)*(k:ℤ)*x^2:ℤ):ZMod p) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  let m : ℤ := j*x*u+l*p*u^2
  have e : (π:ℂ)*I*j*((2*k:ℂ)*x+p*u)^2/(p*(2*k)) =
      2*π*I*(j*(k:ℂ)*x^2)/p+(m:ℂ)*(2*π*I) := by
    dsimp [m]; rw [hl]; push_cast; field_simp; ring
  unfold expQ
  push_cast
  rw [e,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

end
end TunnellPacketCRT
end

section
/- Fourier inversion on the prime-to-p complement of a rectangular packet. -/
namespace TunnellPacketComplement
open Finset Complex
noncomputable section

def char {D : ℕ} [NeZero D] (k : ZMod D) (x y : ZMod D) : ℂ := ZMod.stdAddChar (k*x*y)

lemma char_inverse {D : ℕ} [NeZero D] (k : ZMod D) (hk : IsUnit k) (x y : ZMod D) :
    ∑ u, char k x u*char (-k) u y=if x=y then (D:ℂ) else 0 := by
  simp only [char,←AddChar.map_add_eq_mul]
  have h (u:ZMod D) : k*x*u + -k*u*y = u*((x-y)*k) := by ring
  simp only [h]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar D),ZMod.card]
  simp only [hk.mul_left_eq_zero,sub_eq_zero]
  split_ifs <;> simp

def tensor {X Y : Type*} (K : X→X→ℂ) (L : Y→Y→ℂ) (x y : X×Y) : ℂ :=
  K x.1 y.1*L x.2 y.2

lemma tensor_inverse {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {K J : X→X→ℂ} {L M : Y→Y→ℂ} {b c : ℂ}
    (h : ∀ x y, ∑ u,K x u*J u y=if x=y then b else 0)
    (g : ∀ x y, ∑ v,L x v*M v y=if x=y then c else 0) (x y : X×Y) :
    ∑ u,tensor K L x u*tensor J M u y=if x=y then b*c else 0 := by
  rw [Fintype.sum_prod_type]
  unfold tensor
  have e (i : X) (j : Y) : K x.1 i * L x.2 j * (J i y.1 * M j y.2)=
      (K x.1 i*J i y.1)*(L x.2 j*M j y.2) := by ring
  simp only [e,←mul_sum,←sum_mul,h,g]
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,v⟩
  by_cases h : x=y <;> by_cases h' : u=v <;> simp [h,h']

abbrev Box (A M B N : ℕ) := ZMod A × ZMod M × ZMod B × ZMod N

def boxChar (A M B N p : ℕ) [NeZero A] [NeZero M] [NeZero B] [NeZero N] (j : ℤ) :
    Box A M B N → Box A M B N → ℂ :=
  tensor (char (j:ZMod A)) (tensor (char ((j:ZMod M)*p))
    (tensor (char (j:ZMod B)) (char ((j:ZMod N)*p))))

theorem box_inverse {A M B N p : ℕ} [NeZero A] [NeZero M] [NeZero B] [NeZero N]
    (hc : p.Coprime M) (hd : p.Coprime N) (x y : Box A M B N) :
    ∑ u, boxChar A M B N p 1 x u*boxChar A M B N p (-1) u y =
      if x=y then (A:ℂ)*(M*(B*N)) else 0 := by
  have hM := (ZMod.isUnit_iff_coprime p M).mpr hc
  have hN := (ZMod.isUnit_iff_coprime p N).mpr hd
  simpa only [boxChar,Int.cast_one,Int.cast_neg,neg_mul,one_mul] using
    tensor_inverse (char_inverse (1:ZMod A) isUnit_one)
      (tensor_inverse (char_inverse (p:ZMod M) hM)
        (tensor_inverse (char_inverse (1:ZMod B) isUnit_one) (char_inverse (p:ZMod N) hN))) x y

end
end TunnellPacketComplement
end

section
/- The integral weight-two action on a product of four unary lattice packets. -/
namespace TunnellRectangularPacket
open Complex Real Finset TunnellRankOnePacket TunnellPacketCRT MatrixGroups ModularGroup ModularForm
open UpperHalfPlane hiding I
open scoped ModularForm
noncomputable section

lemma packet_Tpow {D : ℕ} [NeZero D] (he : Even D) (r : ZMod D) {z : ℂ} (hz : 0<z.im) (j : ℤ) :
    packet D r (z+(j:ℂ))=(phase D r)^j*packet D r z := by
  apply (packet_hasSum r (z:=z+(j:ℂ)) (by simpa using hz)).unique
  apply ((packet_hasSum r hz).mul_left ((phase D r)^j)).congr_fun
  intro l
  let a : ℤ := D*l+r.val
  have h : (a:ZMod D)=r := by simp [a]
  have hh := phase_lift he j a
  rw [h] at hh
  rw [hh]
  unfold kernel expQ
  rw [←Complex.exp_add]
  congr 1
  dsimp [a]
  ring

lemma packet_neg {D : ℕ} [NeZero D] (r : ZMod D) {z : ℂ} (hz : 0<z.im) :
    packet D (-r) z=packet D r z := by
  apply (class_hasSum (-r) hz).unique
  apply (((Equiv.neg ℤ).hasSum_iff).mpr (class_hasSum r hz)).congr_fun
  intro n
  simp [kernel,neg_eq_iff_eq_neg,Function.comp_def]

lemma packet_Sneg {D : ℕ} [NeZero D] (r : ZMod D) {z : ℂ} (hz : 0<z.im) :
    packet D r (-1/z) = ((-I*z)^(1/2:ℂ)/(√(D:ℝ):ℂ))*
      ∑ s : ZMod D, ZMod.stdAddChar (-(r*s))*packet D s z := by
  let w : ℍ := ⟨z,hz⟩
  have hp : 0<(-1/z).im := by simpa [w,neg_div,one_div,inv_neg] using w.im_inv_neg_coe_pos
  rw [←packet_neg r hp,packet_S _ hz]
  simp only [neg_mul]

abbrev Index (D : Fin 4→ℕ) := (i : Fin 4)→ZMod (D i)
variable (D : Fin 4→ℕ) [∀ i, NeZero (D i)]

def theta (r : Index D) (z : ℍ) : ℂ := ∏ i,packet (D i) (r i) z

def scale : ℂ := -(∏ i, (√(D i:ℝ):ℂ))⁻¹

def pair (r s : Index D) : ℂ := ∏ i, ZMod.stdAddChar (r i*s i)

def negPair (r s : Index D) : ℂ := ∏ i, ZMod.stdAddChar (-(r i*s i))

def diag (j : ℤ) (r : Index D) : ℂ := ∏ i,(phase (D i) (r i))^j

lemma theta_T (he : ∀ i, Even (D i)) (j : ℤ) (r : Index D) (z : ℍ) :
    ((theta D r) ∣[(2:ℤ)] (T^j)) z = diag D j r*theta D r z := by
  rw [SL_slash_apply,modular_T_zpow_smul,theta]
  have hj : denom (T^j:SL(2,ℤ)) z=1 := by rw [ModularGroup.denom_apply]; simp [coe_T_zpow]
  simp only [hj,one_zpow,mul_one,UpperHalfPlane.coe_vadd,Complex.ofReal_intCast,add_comm (j:ℂ)]
  simp only [packet_Tpow (he _) _ z.im_pos,prod_mul_distrib,diag,theta]

private lemma S_slash {K : ∀ i, ZMod (D i)→ZMod (D i)→ℂ}
    (h : ∀ i (r : ZMod (D i)) (z : ℍ), packet (D i) r (-1/(z:ℂ)) =
      ((-I*z)^(1/2:ℂ)/(√(D i:ℝ):ℂ))*∑ s, K i r s*packet (D i) s z)
    (r : Index D) (z : ℍ) :
    ((theta D r) ∣[(2:ℤ)] S) z = scale D*∑ s : Index D, (∏ i, K i (r i) (s i))*theta D s z := by
  rw [SL_slash_apply,modular_S_smul,denom_S]
  unfold theta
  change (∏ i,packet (D i) (r i) (-(↑z:ℂ))⁻¹)*_ = _
  simp only [show (-(↑z:ℂ))⁻¹= -1/(z:ℂ) by ring,h,prod_mul_distrib,Finset.prod_div_distrib,
    prod_const,Finset.card_univ,Fintype.card_fin]
  have pow : ((-I*(z:ℂ))^(1/2:ℂ))^4 = -(z:ℂ)^2 := by
    rw [←Complex.cpow_mul_ofNat,show (1/2:ℂ)*4=2 by norm_num,Complex.cpow_ofNat]
    ring_nf
    simp
  rw [pow,Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]
  unfold scale
  have hn : (z:ℂ)≠0 := z.ne_zero
  rw [zpow_neg,zpow_ofNat]
  field_simp

theorem theta_S (r : Index D) (z : ℍ) :
    ((theta D r) ∣[(2:ℤ)] S) z = scale D*∑ s : Index D,pair D r s*theta D s z :=
  S_slash D (fun i r z => packet_S r z.im_pos) r z

theorem theta_Sminus (r : Index D) (z : ℍ) :
    ((theta D r) ∣[(2:ℤ)] S) z = scale D*∑ s : Index D,negPair D r s*theta D s z :=
  S_slash D (fun i r z => packet_Sneg r z.im_pos) r z

lemma scale_sq : (scale D)^2*(Fintype.card (Index D):ℂ)=1 := by
  have pos (i : Fin 4) : (D i:ℝ)>0 := by exact_mod_cast NeZero.pos (D i)
  have h (i : Fin 4) : (√(D i:ℝ):ℂ)^2=(D i:ℂ) := by exact_mod_cast Real.sq_sqrt (pos i).le
  have p : ∏ i, (√(D i:ℝ):ℂ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Real.sqrt_pos.mpr (pos i)).ne'
  rw [scale,neg_sq,inv_pow,Fintype.card_pi]
  push_cast
  simp only [ZMod.card,←Finset.prod_pow,h]
  have q : ∏ i,(D i:ℂ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast NeZero.ne (D i)
  field_simp

end
end TunnellRectangularPacket
end

section
/- The Weyl representative built from the two elementary unipotents of a ramified
quadratic plane. Its first row gives the exact scalar for the level trace. -/
namespace TunnellRamifiedWeyl
open Finset TunnellRamifiedPlane
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def bil (a t : (ZMod p)) (x y : ((ZMod p)×(ZMod p))) : (ZMod p) := 2*a*(x.1*y.1-t*x.2*y.2)
def translate (a t k : (ZMod p)) (f : ((ZMod p)×(ZMod p))→ℂ) (x : ((ZMod p)×(ZMod p))) : ℂ := (ZMod.stdAddChar (N:=p)) (k*form a t x)*f x
def fourier (a t k : (ZMod p)) (f : ((ZMod p)×(ZMod p))→ℂ) (x : ((ZMod p)×(ZMod p))) : ℂ := ∑ u : ((ZMod p)×(ZMod p)), (ZMod.stdAddChar (N:=p)) (k*bil a t x u)*f u
def lower (a t : (ZMod p)) (f : ((ZMod p)×(ZMod p))→ℂ) (x : ((ZMod p)×(ZMod p))) : ℂ :=
  ((p:ℂ)^2)⁻¹*fourier a t 1 (translate a t (-1) (fourier a t (-1) f)) x
def weyl (a t : (ZMod p)) (f : ((ZMod p)×(ZMod p))→ℂ) :=
  translate a t (-1) (lower a t (translate a t (-1) f))

lemma complete (a t : (ZMod p)) (x v u : ((ZMod p)×(ZMod p))) :
    -(form a t x) + bil a t x u - form a t u - bil a t u v - form a t v =
      form (-a) t (u+(v-x)) - bil a t x v := by
  simp [form,bil]
  ring

lemma weyl_kernel (hp : p≠2) {a t : (ZMod p)} (ha : a≠0) (ht : t≠0) (f : ((ZMod p)×(ZMod p))→ℂ) (x : ((ZMod p)×(ZMod p))) :
    weyl a t f x=gauss a t/(p:ℂ)^2*fourier a t (-1) f x := by
  classical
  have hG : gauss (-a) t=gauss a t := (gauss_eq hp (neg_ne_zero.mpr ha) ht).trans (gauss_eq hp ha ht).symm
  have block (u v : ((ZMod p)×(ZMod p))) : (ZMod.stdAddChar (N:=p)) (-(form a t x))* ((ZMod.stdAddChar (N:=p)) (bil a t x u)*
      ((ZMod.stdAddChar (N:=p)) (-form a t u)*((ZMod.stdAddChar (N:=p)) (-bil a t u v)*((ZMod.stdAddChar (N:=p)) (-form a t v)*f v)))) =
      (ZMod.stdAddChar (N:=p)) (form (-a) t (u+(v-x)))*((ZMod.stdAddChar (N:=p)) (-bil a t x v)*f v) := by
    simp only [←mul_assoc,←AddChar.map_add_eq_mul]
    congr 2
    convert complete a t x v u using 1 <;> ring
  have hsum (v : ((ZMod p)×(ZMod p))) : (∑ u : ((ZMod p)×(ZMod p)), (ZMod.stdAddChar (N:=p)) (form (-a) t (u+(v-x))))=gauss a t := by
    rw [←hG,gauss]
    exact Equiv.sum_comp (Equiv.addRight (v-x)) (fun w : ((ZMod p)×(ZMod p)) => (ZMod.stdAddChar (N:=p)) (form (-a) t w))
  unfold weyl lower translate fourier
  simp only [one_mul,neg_one_mul]
  calc
    _ = ((p:ℂ)^2)⁻¹*∑ u : ((ZMod p)×(ZMod p)), ∑ v : ((ZMod p)×(ZMod p)), (ZMod.stdAddChar (N:=p)) (-(form a t x))*((ZMod.stdAddChar (N:=p)) (bil a t x u)*
          ((ZMod.stdAddChar (N:=p)) (-form a t u)*((ZMod.stdAddChar (N:=p)) (-bil a t u v)*((ZMod.stdAddChar (N:=p)) (-form a t v)*f v)))) := by
      rw [mul_left_comm]
      simp only [mul_sum]
    _ = ((p:ℂ)^2)⁻¹*∑ v : ((ZMod p)×(ZMod p)), (∑ u : ((ZMod p)×(ZMod p)), (ZMod.stdAddChar (N:=p)) (form (-a) t (u+(v-x))))*((ZMod.stdAddChar (N:=p)) (-bil a t x v)*f v) := by
      congr 1
      simp only [block,sum_mul]
      rw [sum_comm]
    _ = _ := by simp only [hsum,←mul_sum]; ring

theorem weyl_trace (hp : p≠2) {a t : (ZMod p)} (ha : a≠0) (ht : t≠0) (f : ((ZMod p)×(ZMod p))→ℂ) :
    f 0 + ∑ j : (ZMod p), weyl a t (translate a t j f) 0 = trace a t f := by
  simp [weyl_kernel hp ha ht,fourier,bil,translate,trace,Finset.mul_sum]
  rfl

end
end TunnellRamifiedWeyl
end

section
/- Orthogonal p-primary coordinates for the rectangular discriminant group
(A, pM, B, pN). -/
namespace TunnellSplitIndex
open Finset Complex TunnellPacketComplement TunnellPacketCRT TunnellRectangularPacket
open TunnellRamifiedWeyl TunnellRamifiedPlane
noncomputable section

abbrev dims (A H B K : ℕ) : Fin 4 → ℕ := ![A,H,B,K]

lemma dims₀ (A H B K : ℕ) : dims A H B K 0=A := rfl
lemma dims₁ (A H B K : ℕ) : dims A H B K 1=H := rfl
lemma dims₂ (A H B K : ℕ) : dims A H B K 2=B := rfl
lemma dims₃ (A H B K : ℕ) : dims A H B K 3=K := rfl

instance dims_pos {A H B K : ℕ} [NeZero A] [NeZero H] [NeZero B] [NeZero K] (i : Fin 4) :
    NeZero (dims A H B K i) := by fin_cases i <;> assumption

def toIndex (A H B K : ℕ) : Box A H B K ≃ Index (dims A H B K) where
  toFun b := Fin.cons b.1 (Fin.cons b.2.1 (Fin.cons b.2.2.1 (Fin.cons b.2.2.2 (fun i => Fin.elim0 i))))
  invFun r := (r 0,r 1,r 2,r 3)
  left_inv b := rfl
  right_inv r := by funext i; fin_cases i <;> rfl

variable {A M B N p : ℕ} [NeZero A] [NeZero M] [NeZero B] [NeZero N] [Fact p.Prime]

def pack (hc : p.Coprime M) (hd : p.Coprime N) : (Box A M B N) × (ZMod p × ZMod p) ≃ Index (dims A (p*M) B (p*N)) where
  toFun w := toIndex _ _ _ _ (w.1.1,merge hc (w.2.1,w.1.2.1),w.1.2.2.1,merge hd (w.2.2,w.1.2.2.2))
  invFun r :=
    let b := (toIndex _ _ _ _).symm r
    let u := (merge hc).symm b.2.1
    let v := (merge hd).symm b.2.2.2
    ((b.1,u.2,b.2.2.1,v.2),(u.1,v.1))
  left_inv w := by simp
  right_inv r := by
    simp only [Prod.mk.eta,merge,Equiv.apply_symm_apply,Equiv.symm_apply_apply]

lemma pack₀ (hc : p.Coprime M) (hd : p.Coprime N) (x : (Box A M B N)) (u : (ZMod p × ZMod p)) : pack hc hd (x,u) 0=x.1 := rfl
lemma pack₁ (hc : p.Coprime M) (hd : p.Coprime N) (x : (Box A M B N)) (u : (ZMod p × ZMod p)) : pack hc hd (x,u) 1=merge hc (u.1,x.2.1) := rfl
lemma pack₂ (hc : p.Coprime M) (hd : p.Coprime N) (x : (Box A M B N)) (u : (ZMod p × ZMod p)) : pack hc hd (x,u) 2=x.2.2.1 := rfl
lemma pack₃ (hc : p.Coprime M) (hd : p.Coprime N) (x : (Box A M B N)) (u : (ZMod p × ZMod p)) : pack hc hd (x,u) 3=merge hd (u.2,x.2.2.2) := rfl

lemma pair_split (hc : p.Coprime M) (hd : p.Coprime N)
    {a t : ZMod p} (ha : (M:ZMod p)=2*a) (hb : (N:ZMod p)= -2*a*t)
    (x y : (Box A M B N)) (u v : (ZMod p × ZMod p)) : pair (dims A (p*M) B (p*N)) (pack hc hd (x,u)) (pack hc hd (y,v)) =
    boxChar A M B N p 1 x y*(ZMod.stdAddChar (N:=p)) (bil a t u v) := by
  unfold pair
  rw [Fin.prod_univ_four]
  simp only [pack₀,pack₁,pack₂,pack₃,dims₀,dims₁,dims₂,dims₃]
  change ZMod.stdAddChar (x.1*y.1:ZMod A) *
    ZMod.stdAddChar (merge hc (u.1,x.2.1)*merge hc (v.1,y.2.1):ZMod (p*M)) *
    ZMod.stdAddChar (x.2.2.1*y.2.2.1:ZMod B) *
    ZMod.stdAddChar (merge hd (u.2,x.2.2.2)*merge hd (v.2,y.2.2.2):ZMod (p*N))=_
  rw [fourier_split hc u.1 v.1 x.2.1 y.2.1,fourier_split hd u.2 v.2 x.2.2.2 y.2.2.2]
  have e : bil a t u v=(M:ZMod p)*u.1*v.1+N*u.2*v.2 := by rw [ha,hb]; unfold bil; ring
  rw [e,AddChar.map_add_eq_mul]
  simp only [boxChar,tensor,char,Int.cast_one,one_mul]
  ring

lemma diag_split {k l : ℕ} [NeZero k] [NeZero l] (hc : p.Coprime (2*k)) (hd : p.Coprime (2*l))
    (eA : Even A) (eB : Even B) (j : ℤ) (hA : 2*(A:ℤ)∣j) (hB : 2*(B:ℤ)∣j)
    (hk : 4*(k:ℤ)∣j) (hl : 4*(l:ℤ)∣j) {a t : ZMod p}
    (ha : (k:ZMod p)=a) (hb : (l:ZMod p)= -a*t) (x : Box A (2*k) B (2*l)) (u : (ZMod p × ZMod p)) :
    TunnellRectangularPacket.diag (dims A (p*(2*k)) B (p*(2*l))) j (pack hc hd (x,u))=(ZMod.stdAddChar (N:=p)) ((j:ZMod p)*form a t u) := by
  unfold TunnellRectangularPacket.diag
  rw [Fin.prod_univ_four]
  simp only [pack₀,pack₁,pack₂,pack₃,dims₀,dims₁,dims₂,dims₃]
  rw [translate_trivial eA j hA,translate_trivial eB j hB,translate_split hc j hk,translate_split hd j hl,
    one_mul,mul_one,←AddChar.map_add_eq_mul,ha,hb]
  congr 1
  unfold form
  ring

end
end TunnellSplitIndex
end

section
/- Linear operators on the complementary factor and the ramified quadratic plane
of a four-dimensional theta packet. -/
namespace TunnellPacketOperators
open Complex Finset MatrixGroups ModularGroup ModularForm
open scoped ModularForm
open UpperHalfPlane hiding I
noncomputable section

variable {X Y : Type*}

def Law (F : X→Y→ℍ→ℂ) (g : SL(2,ℤ)) (A : Module.End ℂ (X→Y→ℂ)) : Prop :=
  ∀ x y z, ((F x y) ∣[(2:ℤ)] g) z = A (fun x y => F x y z) x y

lemma law_mul {F : X→Y→ℍ→ℂ} {g h : SL(2,ℤ)} {A B : Module.End ℂ (X→Y→ℂ)}
    (hg : Law F g A) (hh : Law F h B) : Law F (g*h) (A.comp B) := by
  intro x y z
  rw [SlashAction.slash_mul,SL_slash_apply,hg]
  have H : B (fun x y => F x y z)=((denom h z)^(-2:ℤ)) • (fun x y => F x y (h • z)) := by
    funext i j
    rw [←hh i j z,SL_slash_apply]
    simp [mul_comm]
  rw [LinearMap.comp_apply,H,map_smul]
  simp [mul_comm]

def plane (A : Module.End ℂ (Y→ℂ)) : Module.End ℂ (X→Y→ℂ) where
  toFun f x := A (f x)
  map_add' f g := funext (fun x => A.map_add _ _)
  map_smul' c f := funext (fun x => A.map_smul _ _)

def left [Fintype X] (K : X→X→ℂ) : Module.End ℂ (X→Y→ℂ) where
  toFun f x := ∑ u, K x u • f u
  map_add' f g := by ext x y; simp [smul_add,sum_add_distrib]
  map_smul' c f := by ext x y; simp [Finset.mul_sum,mul_left_comm]

lemma commute [Fintype X] (A : Module.End ℂ (Y→ℂ)) (K : X→X→ℂ) (f : X→Y→ℂ) :
    left K (plane A f)=plane A (left K f) := by
  funext x
  change ∑ u, K x u • A (f u) = A (∑ u, K x u • f u)
  simp

lemma left_cancel [Fintype X] [DecidableEq X] (K J : X→X→ℂ) (c : ℂ)
    (h : ∀ x y, ∑ u, K x u*J u y=if x=y then c else 0) (f : X→Y→ℂ) :
    left K (left J f)=c • f := by
  ext x y
  change (∑ u, K x u • (∑ v, J u v • f v)) y = c*f x y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←mul_assoc]
  rw [sum_comm]
  simp_rw [←sum_mul,h]
  simp

def matrix [Fintype Y] (A : Y→Y→ℂ) : Module.End ℂ (Y→ℂ) where
  toFun f x := ∑ y, A x y*f y
  map_add' f g := by ext x; simp [mul_add,sum_add_distrib]
  map_smul' c f := by ext x; simp [mul_sum,mul_left_comm]

def diagonal (t : Y→ℂ) : Module.End ℂ (Y→ℂ) where
  toFun f x := t x*f x
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]

def weylLift (m : ℤ) : SL(2,ℤ) := T^(-m)*S*T^(-m)*S*T^(-m)

open TunnellRamifiedPlane TunnellRamifiedWeyl
variable {p : ℕ} [Fact p.Prime]

def U (a t j : (ZMod p)) : Module.End ℂ (((ZMod p) × (ZMod p))→ℂ) := diagonal fun x => (ZMod.stdAddChar (N:=p)) (j*form a t x)
def W (a t j : (ZMod p)) : Module.End ℂ (((ZMod p) × (ZMod p))→ℂ) := matrix fun x y => (ZMod.stdAddChar (N:=p)) (j*bil a t x y)

theorem weyl_slash [Fintype X] [DecidableEq X] (F : X→((ZMod p) × (ZMod p))→ℍ→ℂ) (m : ℤ) (a t : (ZMod p))
    (c b : ℂ) (hc : c*c*b=((p:ℂ)^2)⁻¹) (K J : X→X→ℂ)
    (inv : ∀ x y, ∑ u, K x u*J u y=if x=y then b else 0)
    (hT : Law F (T^(-m)) (plane (U a t (-1))))
    (hS : Law F S (c • (left K).comp (plane (W a t 1))))
    (hi : Law F S (c • (left J).comp (plane (W a t (-1)))))
    (x : X) (v : ((ZMod p) × (ZMod p))) (z : ℍ) :
    ((F x v) ∣[(2:ℤ)] (weylLift m)) z=weyl a t (fun v => F x v z) v := by
  have h := law_mul (law_mul (law_mul (law_mul hT hS) hT) hi) hT x v z
  rw [weylLift,h]
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,commute]
  rw [left_cancel K J b inv]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,←mul_assoc,hc]
  let H := TunnellRamifiedWeyl.fourier a t 1 (TunnellRamifiedWeyl.translate a t (-1)
      (TunnellRamifiedWeyl.fourier a t (-1) (TunnellRamifiedWeyl.translate a t (-1) (fun u => F x u z)))) v
  change ((p:ℂ)^2)⁻¹ * ((ZMod.stdAddChar (N:=p)) ((-1)*form a t v)*H) = (ZMod.stdAddChar (N:=p)) ((-1)*form a t v)*(((p:ℂ)^2)⁻¹*H)
  ac_rfl

end
end TunnellPacketOperators
end

section
/- The p-supported weight-two slash transformations of the actual rectangular
theta packet, including the Weyl representative and its local trace. -/
namespace TunnellLocalizedPacket
open Complex Finset TunnellRankOnePacket TunnellRectangularPacket TunnellPacketComplement TunnellSplitIndex
open TunnellPacketOperators TunnellRamifiedPlane TunnellRamifiedWeyl ModularGroup MatrixGroups
open UpperHalfPlane hiding I
open scoped ModularForm ComplexConjugate
noncomputable section
variable {A M B N p : ℕ} [NeZero A] [NeZero M] [NeZero B] [NeZero N] [Fact p.Prime]

def family (hc : p.Coprime M) (hd : p.Coprime N) (x : (Box A M B N)) (v : (ZMod p × ZMod p)) : ℍ→ℂ :=
  theta (dims A (p*M) B (p*N)) (pack hc hd (x,v))

lemma neg_pair_split (hc : p.Coprime M) (hd : p.Coprime N)
    {a t : ZMod p} (ha : (M:ZMod p)=2*a) (hb : (N:ZMod p)= -2*a*t)
    (x y : (Box A M B N)) (u v : (ZMod p × ZMod p)) : negPair (dims A (p*M) B (p*N)) (pack hc hd (x,u)) (pack hc hd (y,v)) =
    boxChar A M B N p (-1) x y*(ZMod.stdAddChar (N:=p)) (-bil a t u v) := by
  have e := congrArg conj (pair_split hc hd ha hb x y u v)
  rw [map_mul] at e
  rw [negPair]
  simp only [AddChar.map_neg_eq_conj,←map_prod]
  rw [show (∏ i, ZMod.stdAddChar (pack hc hd (x,u) i*pack hc hd (y,v) i))=pair (dims A (p*M) B (p*N)) _ _ from rfl,e]
  congr 1
  simp [boxChar,tensor,char,←AddChar.map_neg_eq_conj,neg_mul]

private lemma sum_rule (hc : p.Coprime M) (hd : p.Coprime N) (K : Index (dims A (p*M) B (p*N))→Index (dims A (p*M) B (p*N))→ℂ)
    (L : (Box A M B N)→(Box A M B N)→ℂ) (Q : (ZMod p × ZMod p)→(ZMod p × ZMod p)→ℂ) (h : ∀ (x y : (Box A M B N)) (u v : (ZMod p × ZMod p)),
        K (pack hc hd (x,u)) (pack hc hd (y,v))= L x y*Q u v)
    (hS : ∀ r z, ((theta (dims A (p*M) B (p*N)) r) ∣[(2:ℤ)] S) z=scale (dims A (p*M) B (p*N))*∑ s, K r s*theta (dims A (p*M) B (p*N)) s z) :
    Law (family hc hd) S (scale (dims A (p*M) B (p*N)) • (left L).comp (plane (matrix Q))) := by
  intro x u z
  rw [family,hS,←(pack hc hd).sum_comp (fun s => K (pack hc hd (x,u)) s*theta (dims A (p*M) B (p*N)) s z),Fintype.sum_prod_type]
  simp only [h,mul_assoc]
  change _ = scale (dims A (p*M) B (p*N)) * (∑ y, L x y • fun v => ∑ w, Q v w*family hc hd y w z) u
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,family]

lemma law_plus (hc : p.Coprime M) (hd : p.Coprime N) {a t : ZMod p}
    (ha : (M:ZMod p)=2*a) (hb : (N:ZMod p)= -2*a*t) :
    Law (family (A:=A) (B:=B) hc hd) S (scale (dims A (p*M) B (p*N)) •
      (left (boxChar A M B N p 1)).comp (plane (W a t 1))) := by
  apply sum_rule hc hd (pair (dims A (p*M) B (p*N))) _ (fun u v => (ZMod.stdAddChar (N:=p)) (1*bil a t u v)) _ (theta_S (dims A (p*M) B (p*N)))
  intro x y u v
  simpa using pair_split hc hd ha hb x y u v

lemma law_minus (hc : p.Coprime M) (hd : p.Coprime N) {a t : ZMod p}
    (ha : (M:ZMod p)=2*a) (hb : (N:ZMod p)= -2*a*t) :
    Law (family (A:=A) (B:=B) hc hd) S (scale (dims A (p*M) B (p*N)) •
      (left (boxChar A M B N p (-1))).comp (plane (W a t (-1)))) := by
  apply sum_rule hc hd (negPair (dims A (p*M) B (p*N))) _ (fun u v => (ZMod.stdAddChar (N:=p)) ((-1)*bil a t u v)) _ (theta_Sminus (dims A (p*M) B (p*N)))
  intro x y u v
  simpa using neg_pair_split hc hd ha hb x y u v

lemma local_scale : scale (dims A (p*M) B (p*N))*scale (dims A (p*M) B (p*N))*((A:ℂ)*(M*(B*N)))=((p:ℂ)^2)⁻¹ := by
  have h := scale_sq (dims A (p*M) B (p*N))
  rw [←Fintype.card_congr (toIndex A (p*M) B (p*N))] at h
  simp only [Box,Fintype.card_prod,ZMod.card,Nat.cast_mul] at h
  have hp : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp
  linear_combination h

variable {k l : ℕ} [NeZero k] [NeZero l]

lemma law_T (hc : p.Coprime (2*k)) (hd : p.Coprime (2*l)) (eA : Even A) (eB : Even B)
    (j : ℤ) (hA : 2*(A:ℤ)∣j) (hB : 2*(B:ℤ)∣j) (hk : 4*(k:ℤ)∣j) (hl : 4*(l:ℤ)∣j)
    {a t : ZMod p} (ha : (k:ZMod p)=a) (hb : (l:ZMod p)= -a*t) :
    Law (family (A:=A) (B:=B) hc hd) (T^j) (plane (U a t (j:ZMod p))) := by
  intro x u z
  have he : ∀ i, Even ((dims A (p*(2*k)) B (p*(2*l))) i) := by
    intro i; fin_cases i
    · exact eA
    · exact (even_two.mul_right k).mul_left p
    · exact eB
    · exact (even_two.mul_right l).mul_left p
  rw [family,theta_T (dims A (p*(2*k)) B (p*(2*l))) he,diag_split hc hd eA eB j hA hB hk hl ha hb x u]
  rfl

theorem localized_weyl (hc : p.Coprime (2*k)) (hd : p.Coprime (2*l)) (eA : Even A) (eB : Even B)
    (m : ℤ) (hm : (m:ZMod p)=1)
    (hA : 2*(A:ℤ)∣m) (hB : 2*(B:ℤ)∣m) (hk : 4*(k:ℤ)∣m) (hl : 4*(l:ℤ)∣m)
    {a t : ZMod p} (ha : (k:ZMod p)=a) (hb : (l:ZMod p)= -a*t)
    (x : (Box A (2*k) B (2*l))) (v : (ZMod p × ZMod p)) (z : ℍ) :
    ((family hc hd x v) ∣[(2:ℤ)] (weylLift m)) z=weyl a t (fun v => family hc hd x v z) v := by
  have ha' : ((2*k:ℕ):ZMod p)=2*a := by push_cast; rw [ha]
  have hb' : ((2*l:ℕ):ZMod p)= -2*a*t := by push_cast; rw [hb]; ring
  apply weyl_slash _ _ _ _ _ _ local_scale _ _ (box_inverse hc hd) _ (law_plus hc hd ha' hb') (law_minus hc hd ha' hb')
  simpa only [Int.cast_neg,hm] using law_T hc hd eA eB (-m) (dvd_neg.mpr hA) (dvd_neg.mpr hB) (dvd_neg.mpr hk) (dvd_neg.mpr hl) ha hb

end
end TunnellLocalizedPacket
end

section
/- Projective bottom rows index the level 32N to level 32 cosets. -/
namespace TunnellTraceCosets
open Finset Matrix MatrixGroups CongruenceSubgroup TunnellRamifiedLines TunnellGluePacket
noncomputable section
variable {d : ℕ}
private instance pPrime (i : P d) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩

abbrev Choices (d : ℕ) := (i : P d)→Option (ZMod i.val)

def slope (g : SL(2,ℤ)) : Choices d := fun i =>
  if (g 1 0:ZMod i.val)=0 then none else some ((g 1 1:ZMod i.val)/(g 1 0:ZMod i.val))

lemma row_nz (g : SL(2,ℤ)) (i : P d) : (g 1 0:ZMod i.val)=0 → (g 1 1:ZMod i.val)≠0 := by
  intro h0 h1
  have e := g.det_coe
  rw [Matrix.det_fin_two] at e
  have he := congrArg (fun n : ℤ => (n:ZMod i.val)) e
  push_cast at he
  simp [h0,h1] at he

lemma slope_iff (g h : SL(2,ℤ)) (i : P d) : slope g i=slope h i ↔
    (g 1 0:ZMod i.val)*h 1 1-(g 1 1:ZMod i.val)*h 1 0=0 := by
  unfold slope
  by_cases hg : (g 1 0:ZMod i.val)=0 <;> by_cases hh : (h 1 0:ZMod i.val)=0
  · simp [hg,hh]
  · simp [hg,hh,row_nz g i hg]
  · simp [hg,hh,row_nz h i hh]
  · simp only [hg,hh,if_false,Option.some.injEq,div_eq_div_iff hg hh,sub_eq_zero]
    constructor <;> intro H <;> linear_combination -H

lemma slope_level (hs : Squarefree d) (hd : d%2=1) (g h : Gamma0 32) :
    slope (d:=d) g.val=slope h.val ↔ g.val*h.val⁻¹ ∈ Gamma0 (32*d) := by
  have c (g h : SL(2,ℤ)) : (g*h⁻¹) 1 0=g 1 0*h 1 1-g 1 1*h 1 0 := by
    change (g.val*h⁻¹.val) 1 0=_
    rw [Matrix.mul_apply,Fin.sum_univ_two,SpecialLinearGroup.SL2_inv_expl]
    simp; ring
  have h32 : (32:ℤ)∣(g.val*h.val⁻¹) 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (Gamma0_mem.mp (Subgroup.mul_mem _ g.property (Subgroup.inv_mem _ h.property)))
  have cop : IsCoprime (32:ℤ) (d:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change Nat.gcd 32 d=1
    have h2 : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    simpa using h2.pow_left 5
  rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · intro e
    apply cop.mul_dvd h32
    apply int_dvd hs
    intro i
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,c]
    push_cast
    exact (slope_iff _ _ i).mp (congrFun e i)
  · intro H
    funext i
    apply (slope_iff _ _ i).mpr
    have hi : (i.val:ℤ)∣(g.val*h.val⁻¹) 1 0 := dvd_trans (by exact_mod_cast Nat.dvd_of_mem_primeFactors i.property : (i.val:ℤ)∣(d:ℤ)) (dvd_trans (dvd_mul_left _ _) H)
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hi
    rw [c] at e
    push_cast at e
    exact e

end
end TunnellTraceCosets
end

section
/- Transitivity of the unnormalized Petersson integral from level 32N to level 32. -/
namespace TunnellPeterssonTrace
open Complex Matrix MatrixGroups ModularGroup CongruenceSubgroup TunnellTraceCosets
open TunnellRankinIntegral MeasureTheory
open UpperHalfPlane hiding I
noncomputable section
variable {d : ℕ}

def cls {L : ℕ} (g : SL(2,ℤ)) : Cosets L := QuotientGroup.mk g⁻¹

lemma cls_eq {L : ℕ} (g h : SL(2,ℤ)) : cls (L:=L) g=cls h ↔ g*h⁻¹ ∈ Gamma0 L := by
  simp only [cls,QuotientGroup.eq,inv_inv]

lemma cls_rep {L : ℕ} (q : Cosets L) : cls (rep q)=q := by
  simp [cls,rep,Quotient.out_eq']

def compose (R : Choices d→Gamma0 32) (w : Cosets 32 × Choices d) : SL(2,ℤ) := (R w.2).val*rep w.1

lemma large_cls (R : Choices d→Gamma0 32) (w : Cosets 32 × Choices d) :
    cls (L:=32) (compose R w)=w.1 := cosetProd_class w.1 (R w.2)

def transitive (hs : Squarefree d) (hd : d%2=1) (R : Choices d→Gamma0 32)
    (hR : ∀ j,slope (R j).val=j) : Cosets 32 × Choices d ≃ Cosets (32*d) :=
  Equiv.ofBijective (fun w => cls (compose R w)) (by
    constructor
    · rintro ⟨q,i⟩ ⟨r,j⟩ H
      have h := (cls_eq _ _).mp H
      have h' := gamma_dvd (dvd_mul_right 32 d) h
      have e := (cls_eq _ _).mpr h'
      rw [large_cls,large_cls] at e
      dsimp only at e
      subst r
      have C : (R i).val*(R j).val⁻¹∈Gamma0 (32*d) := by simpa [compose,mul_assoc] using h
      exact Prod.ext rfl (by simpa only [hR] using (slope_level hs hd (R i) (R j)).mpr C)
    · intro q
      obtain ⟨⟨r,h⟩,he⟩ := (cosetProd_bijective 32).surjective (rep q)
      let j := slope (d:=d) h.val
      refine ⟨(r,j),?_⟩
      rw [←cls_rep q]
      apply (cls_eq _ _).mpr
      rw [←he]
      have H := (slope_level hs hd (R j) h).mp (hR j)
      simpa [compose,cosetProd,mul_assoc] using H)

theorem trace_integral (hs : Squarefree d) (hd : d%2=1) (R : Choices d→Gamma0 32)
    (hR : ∀ j,slope (R j).val=j) (F : ℍ→ℂ)
    (H : ∀ g∈Gamma0 (32*d),∀ z,F (g • z)=F z)
    (hi : ∀ (q : Cosets 32) i, IntegrableOn (fun z => F ((R i).val • (rep q • z))) fdo) :
    TunnellRankinIntegral.petersson (32*d) F=TunnellRankinIntegral.petersson 32 (fun z => ∑ i,F ((R i).val • z)) := by
  classical
  letI : NeZero (32*d) := ⟨by omega⟩
  letI := Fintype.ofFinite (Cosets 32)
  letI := Fintype.ofFinite (Cosets (32*d))
  let E := transitive hs hd R hR
  have HE (w : Cosets 32 × Choices d) z : F (rep (E w) • z)=F (compose R w • z) := by
    have hh : cls (rep (E w))=cls (compose R w) := cls_rep (E w)
    have hh' := (cls_eq _ _).mp hh
    simpa [mul_smul] using H _ hh' (compose R w • z)
  unfold TunnellRankinIntegral.petersson
  rw [←E.tsum_eq (fun q => ∫ z in fdo,F (rep q • z))]
  simp only [tsum_fintype,Fintype.sum_prod_type,HE,compose,mul_smul,
    MeasureTheory.integral_finsetSum _ (fun i _ => hi _ i)]

end
end TunnellPeterssonTrace
end

section
/- Regularity and Petersson evaluation after taking an actual coset trace. -/
namespace TunnellModularTraceRegular
open Complex Finset Matrix MatrixGroups ModularGroup ModularForm CongruenceSubgroup MeasureTheory
open TunnellTraceCosets TunnellPeterssonTrace TunnellRankinIntegral TunnellHalfPairing TunnellLevelPairing
open UpperHalfPlane hiding I
open scoped ModularForm ComplexConjugate
noncomputable section
variable {d : ℕ}

def series (R : Choices d→Gamma0 32) (F : ℍ→ℂ) (z : ℍ) := ∑ i,(F ∣[(2:ℤ)] (R i).val) z

lemma pair_series (R : Choices d→Gamma0 32) (F : ℍ→ℂ) (z : ℍ) :
    pair (series R F) z=∑ i,pair F ((R i).val • z) := by
  calc
    _ = ∑ i,pair (F ∣[(2:ℤ)] (R i).val) z := by
      simp only [pair_eta,series,map_sum,mul_sum]
    _ = _ := sum_congr rfl (fun i _ => (pair_pull (R i).property F z).symm)

def move (R : Choices d→Gamma0 32) (g : Gamma0 32) (i : Choices d) : Choices d := slope ((R i)*g).val

lemma move_slope (hs : Squarefree d) (hd : d%2=1) (R : Choices d→Gamma0 32)
    (hR : ∀ j,slope (R j).val=j) (g h : Gamma0 32) : move R g (slope h.val)=slope (h*g).val := by
  apply (slope_level hs hd _ _).mpr
  have e := (slope_level hs hd (R (slope h.val)) h).mp (hR _)
  simpa [Subgroup.coe_mul,mul_assoc] using e

def perm (hs : Squarefree d) (hd : d%2=1) (R : Choices d→Gamma0 32)
    (hR : ∀ j,slope (R j).val=j) (g : Gamma0 32) : Equiv.Perm (Choices d) where
  toFun := move R g
  invFun := move R g⁻¹
  left_inv i := by change move R g⁻¹ (slope ((R i)*g).val)=_; rw [move_slope hs hd R hR]; simp [hR]
  right_inv i := by change move R g (slope ((R i)*g⁻¹).val)=_; rw [move_slope hs hd R hR]; simp [hR]

lemma sum_invariant (hs : Squarefree d) (hd : d%2=1) (R : Choices d→Gamma0 32)
    (hR : ∀ j,slope (R j).val=j) {F : ℍ→ℂ} (hi : ∀ g∈Gamma0 (32*d), ∀ z, F (g • z)=F z)
    (g : Gamma0 32) (z : ℍ) :
    (∑ i,F ((R i).val • (g.val • z)))=∑ i,F ((R i).val • z) := by
  let E := perm hs hd R hR g
  rw [←Equiv.sum_comp E (fun i => F ((R i).val • z))]
  apply sum_congr rfl
  intro i _
  have e := (slope_level hs hd (R i*g) (R (E i))).mp (hR (E i)).symm
  simpa only [Subgroup.coe_mul,mul_smul,inv_smul_smul] using hi _ e ((R (E i)).val • z)

theorem regularity (hs : Squarefree d) (hd : d%2=1) (R : Choices d→Gamma0 32) (hR : ∀ j,slope (R j).val=j)
    (F : ℍ→ℂ) (hmeas : Measurable (pair F)) (hinv : ∀ g∈Gamma0 (32*d),∀ z,pair F (g • z)=pair F z)
    (hint : ∀ g : SL(2,ℤ),IntegrableOn (fun z => pair F (g • z)) fdo) :
    regular (series R F) ∧
      TunnellRankinIntegral.petersson 32 (pair (series R F))=
      TunnellRankinIntegral.petersson (32*d) (pair F) := by
  have hi (q : Cosets 32) (i : Choices d) : IntegrableOn (fun z => pair F ((R i).val • (rep q • z))) fdo := by
    simpa only [mul_smul] using hint ((R i).val*rep q)
  have he : pair (series R F)=fun z=>∑ i,pair F ((R i).val • z) := funext (pair_series R F)
  constructor
  · unfold regular
    rw [he]
    refine ⟨?_,?_,?_⟩
    · exact Finset.measurable_fun_sum _ (fun i _ => hmeas.comp (measurePreserving_smul ((R i).val:GL (Fin 2) ℝ) volume).measurable)
    · exact sum_invariant hs hd R hR hinv
    · intro q
      exact integrable_finsetSum _ (fun i _ => hi q i)
  · rw [he,←trace_integral hs hd R hR _ hinv hi]

end
end TunnellModularTraceRegular
end

section
/- Composition of independent local slash traces in a fixed order. -/
namespace TunnellOrderedTrace
open MatrixGroups ModularGroup ModularForm Finset
open scoped ModularForm UpperHalfPlane
noncomputable section

def word {n : ℕ} {C : Fin n→Type*} (g : (i : Fin n)→C i→SL(2,ℤ)) (j : ∀ i,C i) :=
  (List.ofFn (fun i => g i (j i))).prod

lemma word_cons {n : ℕ} {C : Fin (n+1)→Type*} (g : (i : Fin (n+1))→C i→SL(2,ℤ))
    (j : C 0) (t : ∀ i : Fin n,C i.succ) :
    word g (Fin.cons j t)=g 0 j*word (fun i => g i.succ) t := by
  simp [word,List.ofFn_succ]

lemma sum_cons {n : ℕ} (C : Fin (n+1)→Type*) [∀ i,Fintype (C i)] {E : Type*} [AddCommMonoid E]
    (f : (∀ i,C i)→E) : ∑ i, f i=∑ x : C 0, ∑ t : ∀ i : Fin n,C i.succ,f (Fin.cons x t) := by
  rw [←(Fin.consEquiv C).sum_comp f,Fintype.sum_prod_type]
  rfl

variable {G : Type*} [AddCommMonoid G]
theorem average {n : ℕ} {C V : Fin n→Type*} [∀ i,Fintype (C i)] [∀ i,Fintype (V i)]
    (g : (i : Fin n)→C i→SL(2,ℤ)) (offset : (i : Fin n)→V i→G) (weight : (i : Fin n)→V i→ℂ)
    (ok : Fin n→G→Prop) (F : G→ℍ→ℂ)
    (step : ∀ i s,ok i s → (∑ j : C i,(F s) ∣[(2:ℤ)] (g i j)) =
      ∑ v : V i, weight i v • F (s+offset i v))
    (stable : ∀ i j, i≠j → ∀ s v,ok i s → ok i (s+offset j v))
    (s : G) (hs : ∀ i, ok i s) :
    (∑ j : ∀ i,C i,(F s) ∣[(2:ℤ)] (word g j)) =
      ∑ v : ∀ i,V i,(∏ i,weight i (v i)) • F (s+∑ i,offset i (v i)) := by
  classical
  induction n generalizing s with
  | zero =>
    simp [word]
  | succ n ih =>
    let gt (i : Fin n) := g i.succ
    have H (v : V 0) :
        (∑ j : ∀ i : Fin n,C i.succ,(F (s+offset 0 v)) ∣[(2:ℤ)] (word gt j))=
          ∑ w : ∀ i : Fin n,V i.succ,(∏ i : Fin n,weight i.succ (w i)) •
            F ((s+offset 0 v)+∑ i : Fin n,offset i.succ (w i)) :=
      ih gt (fun i => offset i.succ) (fun i => weight i.succ) (fun i => ok i.succ)
        (fun i => step i.succ) (fun i j ne => stable i.succ j.succ (by simpa))
        _ (fun i => stable i.succ 0 (Fin.succ_ne_zero i) s v (hs i.succ))
    rw [sum_cons C,sum_cons V]
    simp only [word_cons,SlashAction.slash_mul,Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [sum_comm]
    have at0 (j : ∀ i : Fin n,C i.succ) :
        (∑ h : C 0, ((F s) ∣[(2:ℤ)] g 0 h) ∣[(2:ℤ)] word gt j) =
        ∑ v : V 0, weight 0 v • ((F (s+offset 0 v)) ∣[(2:ℤ)] word gt j) := by
      rw [←SlashAction.sum_slash,step 0 s (hs 0),SlashAction.sum_slash]
      simp only [SL_smul_slash]
    calc
      _ = ∑ j : ∀ i : Fin n,C i.succ, ∑ v : V 0,
            weight 0 v • ((F (s+offset 0 v)) ∣[(2:ℤ)] word gt j) :=
        sum_congr rfl (fun j _ => at0 j)
      _ = _ := ?_
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [←Finset.smul_sum,H]
    simp only [Finset.smul_sum,smul_smul,add_assoc]

end
end TunnellOrderedTrace
end

section
/- Explicit words in S,T whose reductions are the desired Bruhat representatives
at just one prime and the identity at all other relevant primes. -/
namespace TunnellTraceLifts
open Matrix MatrixGroups ModularGroup CongruenceSubgroup TunnellTraceCosets TunnellPacketOperators TunnellRamifiedLines
noncomputable section
variable {d : ℕ}
private instance pPrime (i : P d) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩

def step (m j : ℤ) : SL(2,ℤ) := -(weylLift m)*T^(m*j)

lemma step_entries (m j : ℤ) : (step m j).val =
    !![1-m^2, (1-m^2)*(m*j)+m^3-2*m; m, m*(m*j)+1-m^2] := by
  change (-((T^(-m)).val*S.val*(T^(-m)).val*S.val*(T^(-m)).val))*(T^(m*j)).val=_
  rw [coe_T_zpow,coe_T_zpow]
  ext i k
  fin_cases i <;> fin_cases k <;> simp [S,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

def localRep (m : ℤ) {q : ℕ} : Option (ZMod q) → SL(2,ℤ)
  | none => 1
  | some j => step m j.val

def reduction (q : ℕ) : SL(2,ℤ)→*SL(2,ZMod q) := SpecialLinearGroup.map (Int.castRingHom _)

lemma off {p q : ℕ} (m : ℤ) (hm : (m:ZMod p)=0) (j : Option (ZMod q)) :
    reduction p (localRep m j)=1 := by
  cases j with
  | none => exact map_one _
  | some j =>
    apply Subtype.ext
    change (Int.castRingHom (ZMod p)).mapMatrix (step m j.val).val=1
    rw [step_entries]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hm]

lemma supported {m : ℤ} (hm : (32:ℤ)∣m) {q : ℕ} (j : Option (ZMod q)) : localRep m j∈Gamma0 32 := by
  cases j with
  | none => exact Subgroup.one_mem _
  | some j =>
    apply Gamma0_mem.mpr
    change ((step m j.val).val 1 0:ZMod 32)=0
    rw [step_entries]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hm

lemma on {m : ℤ} (i : P d) (hm : (m:ZMod i.val)=1) (j : Option (ZMod i.val)) :
    slope (localRep m j) i=j := by
  cases j with
  | none => simp [localRep,TunnellTraceCosets.slope]
  | some j =>
    unfold localRep TunnellTraceCosets.slope
    change (if ((step m j.val).val 1 0:ZMod i.val)=0 then none else some (((step m j.val).val 1 1:ZMod i.val)/((step m j.val).val 1 0:ZMod i.val)))=_
    rw [step_entries]
    simp [hm]

lemma slope_congr (i : P d) {g h : SL(2,ℤ)} (e : reduction i.val g=reduction i.val h) :
    slope g i=slope h i := by
  have hh (j : Fin 2) := congrArg (fun k : SL(2,ZMod i.val) => k 1 j) e
  change ∀ j : Fin 2, (g 1 j:ZMod i.val)=(h 1 j:ZMod i.val) at hh
  simp [TunnellTraceCosets.slope,hh]

lemma single_prod {G I : Type*} [Monoid G] [DecidableEq I] (f : I→G) (i : I) (l : List I)
    (hd : l.Nodup) (h : ∀ j∈l,j≠i → f j=1) :
    (l.map f).prod=if i∈l then f i else 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' := ih hd.of_cons (fun j hj => h j (by simp [hj]))
    by_cases e : a=i
    · subst a; simp [h',hd.notMem]
    · simp [h',h a (by simp) e,Ne.symm e]

def primes (d : ℕ) : List (P d) := Finset.univ.sort (·≤·)

def lift (m : P d→ℤ) (r : Choices d) : SL(2,ℤ) :=
  ((primes d).map (fun i => localRep (m i) (r i))).prod

lemma lift_mem (m : P d→ℤ) (hm : ∀ i,(32:ℤ)∣m i) (r : Choices d) : lift m r∈Gamma0 32 := by
  unfold lift
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  exact supported (hm i) _

lemma lift_slope (m : P d→ℤ) (one : ∀ i, (m i:ZMod i.val)=1)
    (zero : ∀ i j : P d,i≠j → (m j:ZMod i.val)=0) (r : Choices d) :
    slope (lift m r)=r := by
  funext i
  apply Eq.trans (slope_congr i (h:=localRep (m i) (r i)) ?_) (on i (one i) _)
  unfold lift
  rw [map_list_prod,List.map_map]
  change ((primes d).map (fun j => reduction i.val (localRep (m j) (r j)))).prod=_
  rw [single_prod (fun j => reduction i.val (localRep (m j) (r j))) i (primes d)
    (Finset.sort_nodup _ _) (fun j _ h => off _ (zero i j (Ne.symm h)) _)]
  simp [primes]

end
end TunnellTraceLifts
end

section
/- Multiplying the independent level-lowering traces along the prime factors of d. -/
namespace TunnellPrimeTrace
open Finset TunnellTraceCosets TunnellTraceLifts TunnellRamifiedLines TunnellOrderedTrace
open MatrixGroups ModularGroup ModularForm
open scoped ModularForm UpperHalfPlane
noncomputable section
variable {d : ℕ}

def order (d : ℕ) : Fin (primes d).length ≃ P d :=
  Equiv.ofBijective (primes d).get ⟨(Finset.sort_nodup _ _).injective_get,fun i =>
    List.mem_iff_get.mp (by simp [primes] : i∈primes d)⟩

def addCoord (i : P d) (v : ZMod i.val × ZMod i.val) : ℤ×ℤ :=
  ((((d/i.val)*v.1.val:ℕ):ℤ),(((d/i.val)*v.2.val:ℕ):ℤ))
def admissible (i : P d) (s : ℤ×ℤ) : Prop := (i.val:ℤ)∣s.1 ∧ (i.val:ℤ)∣s.2

lemma stable (i j : P d) (ne : i≠j) (s : ℤ×ℤ) (v : ZMod j.val × ZMod j.val) (hs : admissible i s) :
    admissible i (s+addCoord j v) := by
  have hi := Nat.prime_of_mem_primeFactors i.property
  have hj := Nat.prime_of_mem_primeFactors j.property
  have hc : i.val.Coprime j.val := (Nat.coprime_primes hi hj).mpr (fun h => ne (Subtype.ext h))
  have H : i.val ∣ d/j.val := Nat.dvd_div_of_mul_dvd (hc.symm.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors j.property) (Nat.dvd_of_mem_primeFactors i.property))
  exact ⟨dvd_add hs.1 (by dsimp [addCoord]; exact_mod_cast dvd_mul_of_dvd_left H v.1.val),
    dvd_add hs.2 (by dsimp [addCoord]; exact_mod_cast dvd_mul_of_dvd_left H v.2.val)⟩

theorem assemble_average (m : P d→ℤ) (F : (ℤ×ℤ)→ℍ→ℂ)
    (w : (i : P d)→ZMod i.val × ZMod i.val→ℂ)
    (H : ∀ i s,admissible i s → (∑ u : Option (ZMod i.val), F s ∣[(2:ℤ)] localRep (m i) u)=
      ∑ v : ZMod i.val × ZMod i.val,w i v • F (s+addCoord i v)) :
    (∑ u : Choices d,F 0 ∣[(2:ℤ)] lift m u)=
      ∑ v : Packet d,(∏ i,w i (v i)) • F (∑ i,addCoord i (v i)) := by
  classical
  let E := order d
  let C := Equiv.piCongrLeft' (fun i : P d => Option (ZMod i.val)) E.symm
  let V := Equiv.piCongrLeft' (fun i : P d => ZMod i.val × ZMod i.val) E.symm
  let g (i : Fin (primes d).length) := fun u : Option (ZMod (E i).val) => localRep (m (E i)) u
  have word_eq (u : Choices d) : word g (C u)=lift m u := by
    unfold word lift
    change (List.ofFn (fun i : Fin (primes d).length => localRep (m ((primes d).get i)) (u ((primes d).get i)))).prod=_
    exact congrArg List.prod (List.ofFn_getElem_eq_map (primes d) (fun i => localRep (m i) (u i)))
  have HH := average g (fun i => addCoord (E i)) (fun i => w (E i))
    (fun i => admissible (E i)) F (fun i => H (E i))
    (fun i j hij => stable (E i) (E j) (E.injective.ne hij)) 0 (fun i => ⟨dvd_zero _,dvd_zero _⟩)
  calc
    _ = ∑ u : Choices d,F 0 ∣[(2:ℤ)] word g (C u) := by simp only [word_eq]
    _ = _ := C.sum_comp (fun u => F 0 ∣[(2:ℤ)] word g u)
    _ = _ := HH
    _ = ∑ v : Packet d,(∏ i,w (E i) ((V v) i)) • F (0+∑ i,addCoord (E i) ((V v) i)) :=
      (V.sum_comp (fun x => (∏ i,w (E i) (x i)) • F (0+∑ i,addCoord (E i) (x i)))).symm
    _ = _ := by
      apply sum_congr rfl; intro v _
      change (∏ i,w (E i) (v (E i))) • F (0+∑ i,addCoord (E i) (v (E i)))=_
      rw [zero_add,E.prod_comp (fun i => w i (v i)),E.sum_comp (fun i => addCoord i (v i))]

end
end TunnellPrimeTrace
end

section
namespace TunnellPublicRectangle
open Finset Polynomial MeasureTheory MatrixGroups ModularGroup CongruenceSubgroup
open scoped UpperHalfPlane Classical ComplexConjugate
noncomputable section
def R (d a k:ℕ) (b u:ℤ) (z:ℂ) := ∑' x:ℤ×ℤ,
    Complex.exp (2*Real.pi*Complex.I*z*k*((a*x.1+b*x.2:ℤ)^2+(d:ℂ)*((x.2:ℂ)+(a:ℂ)*u/d)^2)/a)
def K (d:ℕ) (i:ℕ×ℤ×ℕ×ℤ) (u v:ℤ) (z:ℂ) := R d i.1 1 i.2.1 u z*R d i.2.2.1 8 i.2.2.2 v z
def T (d:ℕ) (i:ℕ×ℤ×ℕ×ℤ) (z:ℂ) := ∑' w:ZMod d×ZMod d,
    (∏ p:↥d.primeFactors, (Nat.card {t:ZMod p.val // (i.1:ZMod p.val)*t^2= -8*i.2.2.1 ∧
      (w.1.val:ZMod p.val)=t*w.2.val}:ℂ))*K d i w.1.val w.2.val z
def G (d:ℕ) (i:ℕ×ℤ×ℕ×ℤ) := 0 < i.1 ∧ 0 < i.2.2.1 ∧ i.1.Coprime d ∧ i.2.2.1.Coprime d

open TunnellRamifiedLines
open TunnellLineDensity TunnellRectangularClasses TunnellRectangularIdeal

theorem R_eq {d a k:ℕ} [NeZero d] [NeZero a] [NeZero k] (b u:ℤ) (z:ℍ) :
    R d a k b u z=rect d a k b u z := (translated d a k b u z.im_pos).tsum_eq

def rootCount (p a c:ℕ) (x y:ZMod p) :=
  Nat.card {t:ZMod p // (a:ZMod p)*t^2= -8*c ∧ x=t*y}

theorem count_eq {p a c:ℕ} [Fact p.Prime] (ha:(a:ZMod p)≠0) (x y:ZMod p) :
    rootCount p a c x y=density (-(8:ZMod p)*c/a) (x,y) := by
  unfold rootCount density RootsAt
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro t
  apply and_congr_left; intro _
  rw [eq_div_iff ha,mul_comm (t^2)]

theorem reduce_val {d:ℕ} [NeZero d] (i:P d) (w:ZMod d) :
    (w.val:ZMod i.val)=reduce i w := by
  have e := congrArg (reduce i) (ZMod.natCast_zmod_val w)
  simpa only [map_natCast] using e

end
end TunnellPublicRectangle
end

section
/- The complete one-prime level trace of a four-dimensional rectangular theta
packet, written with its integral modular-group representatives. -/
namespace TunnellRectangularLocalTrace
open Complex Finset TunnellPacketComplement TunnellLocalizedPacket TunnellTraceLifts
open TunnellPacketOperators TunnellRamifiedPlane TunnellRamifiedWeyl ModularGroup MatrixGroups ModularForm
open UpperHalfPlane hiding I
open scoped ModularForm
noncomputable section
variable {A B k l p : ℕ} [NeZero A] [NeZero B] [NeZero k] [NeZero l] [Fact p.Prime]

lemma neg_slash (g : SL(2,ℤ)) (F : ℍ→ℂ) : F ∣[(2:ℤ)] (-g)= F ∣[(2:ℤ)] g := by
  funext z
  rw [SL_slash_apply,SL_slash_apply,SL_neg_smul]
  rw [ModularGroup.denom_apply (-g) z,ModularGroup.denom_apply g z]
  have h (i j : Fin 2) : ((-g) i j:ℤ) = -(g i j) := rfl
  simp only [h,Int.cast_neg,show (-(g 1 0:ℂ))*(z:ℂ)+ -(g 1 1:ℂ) = -((g 1 0:ℂ)*z+g 1 1) by ring,
    zpow_neg,zpow_ofNat,neg_sq]

variable (hc : p.Coprime (2*k)) (hd : p.Coprime (2*l)) (eA : Even A) (eB : Even B)
    (m : ℤ) (hm : (m:ZMod p)=1)
    (hA : 2*(A:ℤ)∣m) (hB : 2*(B:ℤ)∣m) (hk : 4*(k:ℤ)∣m) (hl : 4*(l:ℤ)∣m)
    {a t : ZMod p} (ha : (k:ZMod p)=a) (hb : (l:ZMod p)= -a*t)
    (hp : p≠2) (ha0 : a≠0) (ht : t≠0)

include hc hd eA eB m hm hA hB hk hl ha hb hp ha0 ht in
lemma actual_step (j : ZMod p) (x : (Box A (2*k) B (2*l))) (v : (ZMod p × ZMod p)) (z : ℍ) :
    ((family hc hd x v) ∣[(2:ℤ)] step m j.val) z=
      weyl a t (TunnellRamifiedWeyl.translate a t j (fun u => family hc hd x u z)) v := by
  let F := family (A:=A) (B:=B) hc hd
  have hW : Law F (weylLift m) (plane ((gauss a t/(p:ℂ)^2) • W a t (-1))) := by
    intro x u z
    rw [localized_weyl hc hd eA eB m hm hA hB hk hl ha hb x u z,weyl_kernel hp ha0 ht]
    rfl
  have hT := law_T hc hd eA eB (m*j.val) (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_left hB _)
    (dvd_mul_of_dvd_left hk _) (dvd_mul_of_dvd_left hl _) ha hb
  have hW' : Law F (-(weylLift m)) (plane ((gauss a t/(p:ℂ)^2) • W a t (-1))) := by
    intro x y z; rw [neg_slash]; exact hW x y z
  have H := law_mul hW' hT x v z
  rw [step,H,weyl_kernel hp ha0 ht]
  simp only [Int.cast_mul,Int.cast_natCast,hm,one_mul,ZMod.natCast_zmod_val]
  rfl

include hc hd eA eB m hm hA hB hk hl ha hb hp ha0 ht in
theorem local_trace (x : (Box A (2*k) B (2*l))) (z : ℍ) :
    (∑ j : Option (ZMod p), ((family hc hd x 0) ∣[(2:ℤ)] localRep m j) z) =
      trace a t (fun u => family hc hd x u z) := by
  rw [Fintype.sum_option]
  change ((family hc hd x 0) ∣[(2:ℤ)] (1:SL(2,ℤ))) z+
    (∑ i : ZMod p, ((family hc hd x 0) ∣[(2:ℤ)] step m i.val) z)=_
  simp only [SlashAction.slash_one,actual_step hc hd eA eB m hm hA hB hk hl ha hb hp ha0 ht]
  exact weyl_trace hp ha0 ht (fun u => family hc hd x u z)

end
end TunnellRectangularLocalTrace
end

section
/- Prime-supported slash traces in the integral residue coordinates of two
quadratic ideal bases. -/
namespace TunnellRectangleRows
open Complex Finset TunnellRankOnePacket TunnellPacketComplement TunnellSplitIndex TunnellPacketCRT
open TunnellLocalizedPacket TunnellRectangularLocalTrace TunnellTraceLifts TunnellRectangularIdeal
open TunnellRamifiedWeyl TunnellRamifiedPlane TunnellLineDensity ModularGroup MatrixGroups ModularForm
open UpperHalfPlane hiding I
open scoped ModularForm
noncomputable section

def raw (D : ℕ) [NeZero D] (r : ℤ) (z : ℍ) : ℂ := packet D (r:ZMod D) z

lemma raw_congr {D H : ℕ} [NeZero D] [NeZero H] (e : D=H) {r s : ℤ} (h : r=s) (z : ℍ) :
    raw D r z=raw H s z := by subst H; subst s; rfl

lemma family_raw {A M B N p : ℕ} [NeZero A] [NeZero M] [NeZero B] [NeZero N] [Fact p.Prime]
    (hc : p.Coprime M) (hd : p.Coprime N) (r s t w : ℤ) (v : ZMod p×ZMod p) (z : ℍ) :
    family hc hd ((r:ZMod A),(s:ZMod M),(t:ZMod B),(w:ZMod N)) v z =
    (raw A r z*raw (p*M) (M*(v.1.val:ℤ)+p*s) z)*
      (raw B t z*raw (p*N) (N*(v.2.val:ℤ)+p*w) z) := by
  rw [family,TunnellRectangularPacket.theta,Fin.prod_univ_four]
  simp only [pack₀,pack₁,pack₂,pack₃,dims₀,dims₁,dims₂,dims₃]
  have h (M : ℕ) (hm : p.Coprime M) (x : ZMod p) (y : ℤ) :
      merge hm (x,(y:ZMod M))=(((M:ℤ)*x.val+p*y:ℤ):ZMod (p*M)) := by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using merge_lifts hm (x.val:ℤ) y
  change packet A _ (z:ℂ)*packet (p*M) _ (z:ℂ)*packet B _ (z:ℂ)*packet (p*N) _ (z:ℂ)=_
  rw [h _ hc,h _ hd]
  unfold raw
  ring

def row (d a κ : ℕ) [NeZero d] [NeZero a] [NeZero κ] (b i s : ℤ) (z : ℍ) :=
  raw (2*κ*a) (2*κ*b*i) z*raw (2*κ*a*d) (2*κ*d*i+2*κ*a*s) z

lemma rect_sum {d a κ : ℕ} [NeZero d] [NeZero a] [NeZero κ] (b s : ℤ) (z : ℍ) :
    rect d a κ b s z=∑ i : ZMod a, row d a κ b i.val s z := by
  unfold rect row raw
  apply sum_congr rfl
  intro i _
  congr 2

variable {p e a c : ℕ} [Fact p.Prime] [NeZero e] [NeZero a] [NeZero c]

def rawOrigin (b i h f j k : ℤ) : Box ((2*1*a)) (2*((a*e))) ((2*8*c)) (2*((8*c*e))) :=
  ((2*b*i:ℤ),(2*e*i+2*a*h:ℤ),(16*f*j:ℤ),(16*e*j+16*c*k:ℤ))

lemma rows (hc : p.Coprime (2*((a*e)))) (hd : p.Coprime (2*((8*c*e)))) (b i h f j k : ℤ) (v : (ZMod p × ZMod p)) (z : ℍ) :
    family hc hd (rawOrigin (e:=e) (a:=a) (c:=c) b i h f j k) v z =
      row (p*e) a 1 b i (p*h+e*v.1.val) z * row (p*e) c 8 f j (p*k+e*v.2.val) z := by
  rw [rawOrigin,family_raw]
  unfold row
  congr 1 <;> congr 1 <;> apply raw_congr <;> push_cast <;> ring

end
end TunnellRectangleRows
end

section
/- A single prime trace of the product of two arbitrary translated quadratic
ideal theta series, in the same coordinates as the geometric line-family trace. -/
namespace TunnellRectangleTrace
open Complex Finset TunnellRectangleRows TunnellRectangularIdeal TunnellRectangularLocalTrace
open TunnellLocalizedPacket TunnellTraceLifts TunnellLineDensity ModularForm ModularGroup MatrixGroups
open UpperHalfPlane hiding I
open scoped ModularForm
noncomputable section

def piece (d a c : ℕ) [NeZero d] [NeZero a] [NeZero c] (b f : ℤ) (s : ℤ×ℤ) (z : ℍ) :=
  rect d a 1 b s.1 z*rect d c 8 f s.2 z

def oneRow (d a c : ℕ) [NeZero d] [NeZero a] [NeZero c] (b f i j : ℤ) (s : ℤ×ℤ) (z : ℍ) :=
  row d a 1 b i s.1 z*row d c 8 f j s.2 z

lemma piece_rows (d a c : ℕ) [NeZero d] [NeZero a] [NeZero c] (b f : ℤ) (s : ℤ×ℤ) :
    piece d a c b f s=∑ q : ZMod a×ZMod c,oneRow d a c b f q.1.val q.2.val s := by
  funext z
  simp only [piece,rect_sum,oneRow,Finset.sum_apply,Fintype.sum_prod_type,sum_mul,mul_sum]
  rw [sum_comm]

variable {p e a c : ℕ} [Fact p.Prime] [NeZero e] [NeZero a] [NeZero c]
def shift (e : ℕ) (v : ZMod p×ZMod p) : ℤ×ℤ := (e*v.1.val,e*v.2.val)

variable (hc : p.Coprime (2*(a*e))) (hd : p.Coprime (2*(8*c*e))) (m : ℤ) (hm : (m:ZMod p)=1)
    (hA : 2*((2*1*a:ℕ):ℤ)∣m) (hB : 2*((2*8*c:ℕ):ℤ)∣m) (hk : 4*((a*e:ℕ):ℤ)∣m) (hl : 4*((8*c*e:ℕ):ℤ)∣m)
    {α t : ZMod p} (ha : ((a*e:ℕ):ZMod p)=α) (hb : ((8*c*e:ℕ):ZMod p)= -α*t)
    (hp : p≠2) (hα : α≠0) (ht : t≠0)

include hc hd m hm hA hB hk hl ha hb hp hα ht in
lemma row_trace (b f i j : ℤ) (s : ℤ×ℤ) (hx : (p:ℤ)∣s.1) (hy : (p:ℤ)∣s.2) :
    (∑ ξ : Option (ZMod p), (oneRow (p*e) a c b f i j s) ∣[(2:ℤ)] localRep m ξ) =
      ∑ u : (ZMod p × ZMod p),(density t u:ℂ) • oneRow (p*e) a c b f i j (s+shift e u) := by
  let h : ℤ := Classical.choose hx
  let k : ℤ := Classical.choose hy
  have hh : s.1=(p:ℤ)*h := Classical.choose_spec hx
  have hk' : s.2=(p:ℤ)*k := Classical.choose_spec hy
  let x := rawOrigin (e:=e) (a:=a) (c:=c) b i h f j k
  have P (u : (ZMod p × ZMod p)) : family hc hd x u=oneRow (p*e) a c b f i j (s+shift e u) := by
    funext z
    simpa only [x,oneRow,shift,Prod.fst_add,Prod.snd_add,hh,hk',Int.natCast_mul] using rows hc hd b i h f j k u z
  have z0 : shift e (0:(ZMod p × ZMod p))=(0:ℤ×ℤ) := by ext <;> simp [shift]
  have Z : family hc hd x 0=oneRow (p*e) a c b f i j s := by simpa only [z0,add_zero] using P 0
  rw [←Z]
  funext z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [local_trace hc hd (((even_two.mul_right _).mul_right a)) (((even_two.mul_right _).mul_right c)) m hm hA hB hk hl ha hb hp hα ht,
    roots_sum hp hα ht]
  simp only [P]

include hc hd m hm hA hB hk hl ha hb hp hα ht in
theorem piece_trace (b f : ℤ) (s : ℤ×ℤ) (hx : (p:ℤ)∣s.1) (hy : (p:ℤ)∣s.2) :
    (∑ ξ : Option (ZMod p), (piece (p*e) a c b f s) ∣[(2:ℤ)] localRep m ξ) =
      ∑ u : (ZMod p × ZMod p),(density t u:ℂ) • piece (p*e) a c b f (s+shift e u) := by
  simp only [piece_rows,SlashAction.sum_slash,Finset.smul_sum]
  rw [sum_comm]
  simp_rw [row_trace hc hd m hm hA hB hk hl ha hb hp hα ht _ _ _ _ s hx hy]
  rw [sum_comm]

lemma rect_period {d a κ : ℕ} [NeZero d] [NeZero a] [NeZero κ] (b : ℤ) {r s : ℤ}
    (h : (r:ZMod d)=(s:ZMod d)) (z : ℂ) : rect d a κ b r z=rect d a κ b s z := by
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub r s d).mp h
  unfold rect
  apply sum_congr rfl
  intro i _
  apply congrArg (fun y : ZMod (2*κ*a*d) =>
    TunnellRankOnePacket.packet (2*κ*a) ((2*(κ:ℤ)*b*i.val:ℤ):ZMod (2*κ*a)) z *
      TunnellRankOnePacket.packet (2*κ*a*d) y z)
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  refine ⟨j,?_⟩
  push_cast
  linear_combination 2*(κ:ℤ)*a*hj

end
end TunnellRectangleTrace
end

section
namespace TunnellPublicRectangle
open TunnellRamifiedLines TunnellRectangleTrace TunnellPrimeTrace TunnellDensityTrace TunnellLineDensity
open TunnellRectangularClasses TunnellRectangularIdeal Finset
open scoped UpperHalfPlane Classical
noncomputable section
private instance prime {d:ℕ} (i:P d) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩

theorem public_trace {d a c:ℕ} [NeZero d] [NeZero a] [NeZero c] (hs : Squarefree d)
    (ha : a.Coprime d) (b f:ℤ) (z:ℍ) :
    T d (a,b,c,f) z=∑ x : Packet d,
      (∏ i:P d,(density (-(8:ZMod i.val)*c/a) (x i):ℂ))*
        piece d a c b f (∑ i:P d,addCoord i (x i)) z := by
  classical
  let k := complementaryUnit hs
  let e := shifts hs k
  let t (i:P d) := -(8:ZMod i.val)*c/a
  have hu (i:P d) : (a:ZMod i.val)≠0 := by
    intro h
    have p := (ZMod.natCast_eq_zero_iff a i.val).mp h
    exact (prime i).out.not_dvd_one (ha ▸ Nat.dvd_gcd p (Nat.dvd_of_mem_primeFactors i.property))
  let F (w:ZMod d×ZMod d) := K d (a,b,c,f) w.1.val w.2.val z
  have H : T d (a,b,c,f) z=∑ w:ZMod d×ZMod d,
      (∏ i:P d,(density (t i) (reduce i w.1,reduce i w.2):ℂ))*F w := by
    unfold T
    rw [tsum_fintype]
    apply sum_congr rfl; intro w _
    apply congrArg (·*F w); apply prod_congr rfl; intro i _
    apply congrArg (fun k:ℕ => (k:ℂ))
    change rootCount i.val a c (w.1.val:ZMod i.val) (w.2.val:ZMod i.val)=_
    rw [count_eq (hu i),reduce_val,reduce_val]
  rw [H,←e.sum_comp (fun w => (∏ i:P d,(density (t i) (reduce i w.1,reduce i w.2):ℂ))*F w)]
  apply sum_congr rfl; intro x _
  congr 1
  · apply prod_congr rfl; intro i _
    change (density (t i) (reduce i ((shifts hs k) x).1,reduce i ((shifts hs k) x).2):ℂ)=_
    rw [shifts_apply]; exact congrArg (fun n:ℕ => (n:ℂ)) (scale (t i) (k i:ZMod i.val) (Units.ne_zero (k i)) (x i))
  · change R d a 1 b ((shifts hs (complementaryUnit hs) x).1.val) z*
      R d c 8 f ((shifts hs (complementaryUnit hs) x).2.val) z=_
    rw [R_eq,R_eq,shifts_eq]
    unfold piece
    congr 1 <;> apply rect_period
    all_goals
      simp [addCoord,assemble,Prod.fst_sum,Prod.snd_sum] <;> simp only [←Int.natCast_ediv,Int.cast_natCast]

end
end TunnellPublicRectangle
end

section
/- The geometric rectangular theta trace is precisely the modular-group trace
of each class-pair theta product. -/
namespace TunnellTraceIdentification
open Complex Finset TunnellRectangleTrace TunnellPrimeTrace
open TunnellDensityTrace TunnellRamifiedLines TunnellTraceCosets TunnellTraceLifts TunnellLineDensity
open ModularGroup MatrixGroups ModularForm
open UpperHalfPlane hiding I
open scoped ModularForm
noncomputable section
variable {d : ℕ} [NeZero d]

lemma piece_modulus {n d a c : ℕ} [NeZero n] [NeZero d] [NeZero a] [NeZero c]
    (e : n=d) (b f : ℤ) : piece n a c b f=piece d a c b f := by subst d; rfl

lemma shift_matches (i : P d) (v : ZMod i.val×ZMod i.val) : shift (d/i.val) v=addCoord i v := by
  ext <;> simp only [shift,addCoord,Nat.cast_mul]

end
end TunnellTraceIdentification
end

section
/- Local density traces for arbitrary positive rectangular coefficients. -/
namespace TunnellRawPrimeTrace
open Complex Finset TunnellTraceIdentification TunnellRectangleTrace TunnellPrimeTrace TunnellDensityTrace
open TunnellRamifiedLines TunnellTraceCosets TunnellTraceLifts TunnellLineDensity
open ModularGroup MatrixGroups ModularForm
open scoped UpperHalfPlane ModularForm
noncomputable section
variable {d a c : ℕ} [NeZero d] [NeZero a] [NeZero c]
private instance prime (i : P d) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩

lemma unit_at {a : ℕ} (h : a.Coprime d) (i : P d) : (a:ZMod i.val)≠0 :=
  isUnit_iff_ne_zero.mp ((ZMod.isUnit_iff_coprime _ _).mpr (h.of_dvd_right (Nat.dvd_of_mem_primeFactors i.property)))

set_option maxHeartbeats 280000 in
theorem factor (hs : Squarefree d) (hd : d%2=1) (b f : ℤ) (hCa : a.Coprime d) (hCc : c.Coprime d)
    (i : P d) (m : ℤ) (hm : (m:ZMod i.val)=1)
    (hA : 32*(d/i.val)*a ∣ m.natAbs) (hB : 32*(d/i.val)*c ∣ m.natAbs)
    (s : ℤ×ℤ) (hS : TunnellPrimeTrace.admissible i s) :
    (∑ j : Option (ZMod i.val), piece d a c b f s ∣[(2:ℤ)] localRep m j)=
      ∑ v : ZMod i.val × ZMod i.val,(density (-(8:ZMod i.val)*c/a) v:ℂ) •
        piece d a c b f (s+addCoord i v) := by
  let e := d/i.val
  have de : i.val*e=d := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors i.property)
  letI : NeZero e := ⟨by intro h; rw [h,mul_zero] at de; exact NeZero.ne d de.symm⟩
  have hp := (prime i).out
  have hp2 : i.val≠2 := by intro eq; have h := Nat.dvd_of_mem_primeFactors i.property; rw [eq] at h; omega
  have h2 : (2:ZMod i.val)≠0 := by
    change ¬ ((2:ℕ):ZMod i.val)=0
    rw [ZMod.natCast_eq_zero_iff]
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have h8 : (8:ZMod i.val)≠0 := by rw [show (8:ZMod i.val)=2^3 by norm_num]; exact pow_ne_zero _ h2
  have he : (e:ZMod i.val)≠0 := by simpa [complementaryUnit,e] using Units.ne_zero (complementaryUnit hs i)
  let α : ZMod i.val := a*e
  let t : ZMod i.val := -(8:ZMod i.val)*c/a
  have hu := unit_at hCa i
  have hv := unit_at hCc i
  have hα : α≠0 := mul_ne_zero hu he
  have hl : (8:ZMod i.val)*c*e≠0 := mul_ne_zero (mul_ne_zero h8 hv) he
  have hCM : i.val.Coprime (2*(a*e)) := ((ZMod.isUnit_iff_coprime _ _).mp
      (isUnit_iff_ne_zero.mpr (by push_cast; exact mul_ne_zero h2 hα))).symm
  have hCN : i.val.Coprime (2*(8*c*e)) := ((ZMod.isUnit_iff_coprime _ _).mp
      (isUnit_iff_ne_zero.mpr (by push_cast; exact mul_ne_zero h2 hl))).symm
  have hlt : (8:ZMod i.val)*c*e= -α*t := by
    dsimp [α,t]
    field_simp [hu]
    <;> ring
  have ht : t≠0 := by intro h; rw [h,mul_zero] at hlt; exact hl hlt
  have H₁ : (32:ℤ)*e*a ∣ m := by exact_mod_cast Int.natCast_dvd.mpr hA
  have H₂ : (32:ℤ)*e*c ∣ m := by exact_mod_cast Int.natCast_dvd.mpr hB
  have H := piece_trace (a:=a) (c:=c) (e:=e) (p:=i.val) (α:=α) (t:=t) hCM hCN m hm (by push_cast; exact dvd_trans (show 2*(2*1*(a:ℤ))∣32*e*a from ⟨8*e,by ring⟩) H₁)
    (by push_cast; exact dvd_trans (show 2*(2*8*(c:ℤ))∣32*e*c from ⟨e,by ring⟩) H₂)
    (by push_cast; exact dvd_trans (show 4*((a:ℤ)*e)∣32*e*a from ⟨8,by ring⟩) H₁)
    (by push_cast; exact dvd_trans (show 4*(8*(c:ℤ)*e)∣32*e*c from ⟨1,by ring⟩) H₂)
    (by push_cast; rfl : ((a*e:ℕ):ZMod i.val)=α) (by push_cast; exact hlt) hp2 hα ht b f s hS.1 hS.2
  rw [piece_modulus (a:=a) (c:=c) de b f] at H
  simpa only [e,t,shift_matches i] using H

theorem full (hs : Squarefree d) (hd : d%2=1) (b f : ℤ) (hCa : a.Coprime d) (hCc : c.Coprime d)
    (m : P d→ℤ) (hm : ∀ i,(m i:ZMod i.val)=1)
    (hA : ∀ i,32*(d/i.val)*a∣(m i).natAbs) (hB : ∀ i,32*(d/i.val)*c∣(m i).natAbs) (z : ℍ) :
    (∑ j : Choices d,(piece d a c b f 0 ∣[(2:ℤ)] lift m j) z)=
      ∑ u : Packet d,(∏ i : P d,(density (-(8:ZMod i.val)*c/a) (u i):ℂ)) *
        piece d a c b f (∑ i,addCoord i (u i)) z := by
  have H := assemble_average m (piece d a c b f) (fun i v => (density (-(8:ZMod i.val)*c/a) v:ℂ))
    (fun i s h => factor hs hd b f hCa hCc i (m i) (hm i) (hA i) (hB i) s h)
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun H z

end
end TunnellRawPrimeTrace
end

section
/- One prime-supported integer translation for all the finitely many ideal bases. -/
namespace TunnellUniformTranslation
open Finset TunnellRamifiedLines
noncomputable section
variable {d : ℕ}
private instance pPrime (i : P d) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩

theorem exists_translation (hs : Squarefree d) (hd : d%2=1) {α : Type*} [Fintype α]
    (a : α→ℕ) (ha : ∀ (i : P d) u,i.val.Coprime (a u)) :
    ∃ m : P d→ℤ, (∀ i,(m i:ZMod i.val)=1) ∧ (∀ i j : P d,i≠j → (m j:ZMod i.val)=0) ∧
      (∀ i,(32:ℤ)∣m i) ∧ (∀ i u,(32*(d/i.val)*(a u):ℕ)∣(m i).natAbs) := by
  classical
  let C (i : P d) := 32*(d/i.val)*∏ u,a u
  have cop (i : P d) : (C i).Coprime i.val := by
    have dvd := Nat.dvd_of_mem_primeFactors i.property
    have h2 : (2:ℕ).Coprime i.val := Nat.prime_two.coprime_iff_not_dvd.mpr (by intro h; have H := dvd_trans h dvd; omega)
    have h32 : (32:ℕ).Coprime i.val := by simpa using h2.pow_left 5
    have hdiv : (d/i.val).Coprime i.val := by
      simpa [Nat.gcd_eq_right dvd] using Nat.coprime_div_gcd_of_squarefree (n:=i.val) hs (pPrime i).out.ne_zero
    exact (h32.mul_left hdiv).mul_left (Nat.Coprime.prod_left fun u _ => (ha i u).symm)
  let b (i : P d) := (((ZMod.unitOfCoprime (C i) (cop i))⁻¹: (ZMod i.val)ˣ):ZMod i.val).val
  let m (i : P d) : ℕ := C i*b i
  refine ⟨fun i => (m i:ℤ),?_,?_,?_,?_⟩
  · intro i
    change (((m i:ℕ):ℤ):ZMod i.val)=1
    rw [Int.cast_natCast]
    simp only [m,b,Nat.cast_mul,ZMod.natCast_zmod_val]
    rw [←ZMod.coe_unitOfCoprime (C i) (cop i),Units.mul_inv]
  · intro i j hij
    have dvd := Nat.dvd_of_mem_primeFactors j.property
    have hi : i.val∣d/j.val := by
      have hh := dvd_trans (Nat.dvd_of_mem_primeFactors i.property) (dvd_of_eq (Nat.div_mul_cancel dvd).symm)
      apply ((pPrime i).out.dvd_mul.mp hh).resolve_right
      intro eq
      exact hij (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (pPrime i).out (pPrime j).out).mp eq))
    change (((m j:ℕ):ℤ):ZMod i.val)=0
    rw [Int.cast_natCast]
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact dvd_trans hi (dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)))
  · intro i
    change (32:ℤ)∣((m i:ℕ):ℤ)
    exact_mod_cast (dvd_trans (dvd_mul_right 32 _) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) : 32 ∣ m i)
  · intro i u
    change 32*(d/i.val)*(a u) ∣ m i
    apply dvd_trans _ (dvd_mul_right (C i) (b i))
    exact Nat.mul_dvd_mul_left _ (Finset.dvd_prod_of_mem a (mem_univ u))

end
end TunnellUniformTranslation
end

section
/- Uniform conjugation and level lowering of a finite family of binary theta rectangles. -/
namespace TunnellRawTraceBridge
open Finset MatrixGroups CongruenceSubgroup ModularForm
open TunnellLevelPairing TunnellModularTraceRegular TunnellUniformTranslation TunnellRawPrimeTrace
open TunnellTraceLifts TunnellRamifiedLines TunnellTraceCosets TunnellPrimeTrace TunnellLineDensity
open TunnellPublicRectangle TunnellRectangleTrace TunnellHalfPairing TunnellRankinIntegral
open MeasureTheory
open scoped ModularForm UpperHalfPlane Classical
noncomputable section

abbrev Form := ℕ×ℤ×ℕ×ℤ
def base (d : ℕ) (i : Form) (z : ℍ) := K d i 0 0 z
lemma raw_zero {d : ℕ} [NeZero d] (i : Form) [NeZero i.1] [NeZero i.2.2.1] :
    base d i=piece d i.1 i.2.2.1 i.2.1 i.2.2.2 0 := by
  funext z; simp only [base,K,R_eq,piece,Prod.fst_zero,Prod.snd_zero]

theorem lower {d : ℕ} [NeZero d] (hs : Squarefree d) (hd : d%2=1) (Q : ℍ→ℂ)
    (hmeas : Measurable (pair Q)) (hinv : ∀ g∈Gamma0 (32*d),∀ z,pair Q (g • z)=pair Q z)
    (hint : ∀ g : SL(2,ℤ),IntegrableOn (fun z => pair Q (g • z)) ModularGroup.fdo)
    {n : ℕ} (D : Fin n→Form)
    (good : ∀ i,G d (D i)) (Hbase : ∀ z : ℍ,Q z=∑ i,base d (D i) z)
    (Htrace : ∀ i (z : ℍ),
      let j := D i
      letI : NeZero j.1 := ⟨(good i).1.ne'⟩
      letI : NeZero j.2.2.1 := ⟨(good i).2.1.ne'⟩
      T d j z=∑ u : Packet d,(∏ p : P d,(density (-(8:ZMod p.val)*j.2.2.1/j.1) (u p):ℂ)) *
        piece d j.1 j.2.2.1 j.2.1 j.2.2.2 (∑ p,addCoord p (u p)) z) :
    let F := fun z : ℍ => ∑ i,T d (D i) z
    regular F ∧ TunnellRankinIntegral.petersson 32 (pair F)=TunnellRankinIntegral.petersson (32*d) (pair Q) := by
  let lead (x : Fin n×Bool) := if x.2 then (D x.1).2.2.1 else (D x.1).1
  have hcop (p : P d) (x : Fin n×Bool) : p.val.Coprime (lead x) := by
    have H := good x.1
    unfold lead
    split <;> first | exact (H.2.2.1.of_dvd_right (Nat.dvd_of_mem_primeFactors p.property)).symm
                     | exact (H.2.2.2.of_dvd_right (Nat.dvd_of_mem_primeFactors p.property)).symm
  obtain ⟨m,hm,hzero,h32,hwidth⟩ := exists_translation hs hd lead hcop
  let R (j : Choices d) : Gamma0 32 := ⟨lift m j,lift_mem m h32 j⟩
  have hR (j : Choices d) : TunnellTraceCosets.slope (R j).val=j := lift_slope m hm hzero j
  have B : Q=∑ i,base d (D i) := by funext z; rw [Finset.sum_apply,Hbase]
  have Tr : series R Q=fun z : ℍ => ∑ i,T d (D i) z := by
    funext z
    rw [B,series]
    simp only [SlashAction.sum_slash,Finset.sum_apply]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    let j := D i
    letI : NeZero j.1 := ⟨(good i).1.ne'⟩
    letI : NeZero j.2.2.1 := ⟨(good i).2.1.ne'⟩
    change (∑ q : Choices d,(base d j ∣[(2:ℤ)] lift m q) z)=_
    rw [raw_zero,Htrace i z]
    exact TunnellRawPrimeTrace.full hs hd j.2.1 j.2.2.2 (good i).2.2.1 (good i).2.2.2 m hm
      (fun p => by simpa [lead] using hwidth p (i,false)) (fun p => by simpa [lead] using hwidth p (i,true)) z
  have H := regularity hs hd R hR Q hmeas hinv hint
  rw [Tr] at H
  exact H

end
end TunnellRawTraceBridge
end

section
/- The modular trace of each finite rectangle presentation realizes its level-32 moment. Only the
oddness and squarefreeness of the modulus are used. -/
open Finset TunnellRawTraceBridge TunnellPublicRectangle TunnellHalfPairing MatrixGroups CongruenceSubgroup MeasureTheory
open scoped UpperHalfPlane
noncomputable section

lemma TunnellRawTraceBridge.translate_integrable {L : ℕ} {f : ℍ→ℂ} (hinv : ∀ (g : Gamma0 L) z,f (g.val • z)=f z)
    (hint : ∀ q : SL(2,ℤ) ⧸ Gamma0 L,IntegrableOn (fun z => f (q.out⁻¹ • z)) ModularGroup.fdo) (g : SL(2,ℤ)) :
    IntegrableOn (fun z => f (g • z)) ModularGroup.fdo := by
  let q : SL(2,ℤ) ⧸ Gamma0 L := QuotientGroup.mk g⁻¹
  have hq : g*q.out∈Gamma0 L := by
    have h := QuotientGroup.eq.mp (Quotient.out_eq' q).symm
    rwa [inv_inv] at h
  have e : (fun z => f (g • z))=fun z => f (q.out⁻¹ • z) := by
    funext z
    have h := hinv ⟨g*q.out,hq⟩ (q.out⁻¹ • z)
    rw [←h,mul_smul,smul_inv_smul]
  rw [e]
  exact hint q

theorem TunnellRawTraceBridge.level_lowering (N : ℕ) (hs : Squarefree N) (hodd : N%2=1) (Q : ℍ→ℂ)
    (hQ : Measurable (pair Q) ∧ (∀ (g : Gamma0 (32*N)) z,pair Q (g.val • z)=pair Q z) ∧
      ∀ q : SL(2,ℤ) ⧸ Gamma0 (32*N),IntegrableOn (fun z => pair Q (q.out⁻¹ • z)) ModularGroup.fdo)
    (n : ℕ) (D : Fin n→Form) (good : ∀ i,G N (D i)) (hbase : ∀ z : ℍ,Q z=∑ i,base N (D i) z) :
    let F := fun z : ℍ => ∑ i,T N (D i) z
    regular F ∧ TunnellRankinIntegral.petersson 32 (pair F)=TunnellRankinIntegral.petersson (32*N) (pair Q) := by
  letI : NeZero N := ⟨by omega⟩
  apply lower hs hodd Q hQ.1 (fun g hg z => hQ.2.1 ⟨g,hg⟩ z)
    (translate_integrable hQ.2.1 hQ.2.2) D good hbase
  intro i z
  let j := D i
  letI : NeZero j.1 := ⟨(good i).1.ne'⟩
  letI : NeZero j.2.2.1 := ⟨(good i).2.1.ne'⟩
  exact public_trace (d:=N) (a:=j.1) (c:=j.2.2.1) hs (good i).2.2.1 j.2.1 j.2.2.2 z

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1.H3 :=
  fun N hs h8 _ hθ n D good hbase => level_lowering N hs (by omega) _ hθ n D good hbase

end

end
