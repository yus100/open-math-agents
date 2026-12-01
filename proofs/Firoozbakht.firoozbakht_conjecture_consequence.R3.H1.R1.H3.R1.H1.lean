import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H3_R1
import Mathlib

-- Step Firoozbakht.firoozbakht_conjecture_consequence.R3.H1.R1.H3.R1.H1: the four inputs of Littlewood's lemma in integrated form.
--
-- CNT  the exact count of the zeros of the Riemann zeta function up to a height T that carries no zero
--      (argument principle for xi on a rectangle, the functional equation, the digamma integral for the
--      Gamma factor, and the argument of zeta on the line re s = 5/4), and monotonicity of the count.
--      First namespace TL below: the count formula with the integral of re(zeta'/zeta) along re s = 5/4
--      replaced by arg zeta(5/4 + iT), and the two ways of counting identified.
-- AL   arg zeta(5/4 + it) is continuous in t and the absolute value of its integral over any interval is
--      at most 33/10. Second namespace TL: with K(s) the Dirichlet series with coefficients
--      Lambda(n)/log^2 n, K'' = -zeta'/zeta, so the real part of K(5/4 + it) is an antiderivative of
--      arg zeta(5/4 + it); and |K(5/4 + it)| <= sum Lambda(n) n^(-5/4)/log^2 n
--      <= 2^(-5/4)/log 2 + (log zeta(5/4) - 2^(-5/4))/log 3 <= 33/20.
-- TH   the phase of the Gamma factor. With P y the integral over [0, y] of Re psi(1/4 + i u) (psi the
--      digamma function), T -> P (T/2) is continuous and P (T/2) - (T/2) log pi is within 2/T^3 of the
--      Stirling form T/2 log(T/2 pi) - T/2 - pi/8 + 1/(48 T) for T >= 600. Namespace SP: a Stirling
--      formula with explicit remainder, Gamma(z) = sqrt(2 pi) exp(Lf z + sum_j rr(z+j)) for Re z > 0, with
--      its bounds on the line Re z = 1/4. Namespace TH identifies the branch:
--      Gamma(1/4 + i u) = Gamma(1/4) exp(i times the integral over [0, u] of psi(1/4 + i v)) (the quotient
--      has derivative zero), so Im (Lf + sum rr) - P is a continuous function of u whose sine vanishes and
--      whose cosine is positive, and it vanishes at u = 0; hence it vanishes identically.
-- INT  the horizontal integral J t of log |zeta (sigma + t i)| over 1/2 <= sigma <= 5/4 is an
--      antiderivative of minus the horizontal integral of Im (zeta'/zeta) across heights that carry
--      zeros. Namespace TuringInt: J is continuous (dominated convergence, with the bound read off a
--      factorisation of zeta on the rectangle into finitely many linear factors and a zero-free analytic
--      function), J is differentiable at every height without zeros (differentiation under the integral),
--      and the fundamental theorem of calculus with a countable exceptional set.
--
-- Everything before the first namespace TL is the part of proofs/OeisA38098.conjecture1.R1.H2.R1.H1.lean
-- (Apache-2.0) that CNT and AL depend on, pruned by dependency and otherwise unchanged.
-- That file's source notice, exactly as it stands there:
-- Backlund's argument as formalised in Garald1/RSBounds (Apache-2.0) and calr3/ternary-goldbach
-- (Apache-2.0), pruned to the declarations the proof uses and ported to this Mathlib.
-- One lemma of that text (a Mertens-type sum over prime powers) also stands in the merged file
-- proofs/Erdos694.erdos_694.R1.H1.lean (Apache-2.0) under the following notice, exactly as it stands there
-- (its lines 3 to 6):
-- Port of the PrimeNumberTheoremAnd project contributors,
-- AlexKontorovich/PrimeNumberTheoremAnd at 55270df80721, Apache-2.0.
-- Mertens contributions include Terence Tao, A. J. Irving, Giuseppe Sorge,
-- Robby Sneiderman and Yan Yablonovskiy. The comparison uses the reciprocal product.

section
lemma HasDerivAt.logDeriv_Gamma {g : ℂ → ℂ} {a s : ℂ} (hg : HasDerivAt g a s)
  (h : ∀ m : ℕ, g s ≠ -(m : ℂ)) :
  logDeriv (fun z ↦ Complex.Gamma (g z)) s = a * Complex.digamma (g s) := by
 rw [show (fun z ↦ Complex.Gamma (g z)) = Complex.Gamma ∘ g from rfl,
  logDeriv_comp (Complex.differentiableAt_Gamma _ h) hg.differentiableAt, hg.deriv,
  Complex.digamma_def]
 exact mul_comm _ _
section ZetaConj
open Complex ComplexConjugate
lemma Complex.Gammaℝ_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
 have hpi : (Real.pi : ℂ).arg ≠ Real.pi := by
  rw [arg_ofReal_of_nonneg Real.pi_pos.le]
  exact Real.pi_pos.ne
 have h := cpow_conj (Real.pi : ℂ) (-s / 2) hpi
 rw [conj_ofReal] at h
 rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Gamma_conj, ← h]
 congr 2 <;> simp [map_div₀, map_neg, map_ofNat]
lemma completedRiemannZeta_conj_of_re_pos' {s : ℂ} (hs : 0 < s.re) :
  completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
 have hcs : 0 < (conj s).re := by rwa [conj_re]
 have key {z : ℂ} (hz : 0 < z.re) : completedRiemannZeta z = riemannZeta z * Gammaℝ z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [riemannZeta_def_of_ne_zero hz0]
  exact (div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hz)).symm
 rw [key hcs, key hs, map_mul, riemannZeta_conj, Complex.Gammaℝ_conj]
lemma completedRiemannZeta_conj (s : ℂ) :
  completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
 rcases lt_or_ge 0 s.re with hs | hs
 ·exact completedRiemannZeta_conj_of_re_pos' hs
 ·have h1 : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  have hcs : conj (1 - s) = 1 - conj s := by simp
  have := completedRiemannZeta_conj_of_re_pos' h1
  rwa [hcs, completedRiemannZeta_one_sub, completedRiemannZeta_one_sub] at this
end ZetaConj
end
section
namespace vaa.vab.vao
noncomputable def scalar (H L V σ : ℝ) : ℝ :=
 if 5 / 4 ≤ σ then Real.log ‖riemannZeta (σ : ℂ)‖
 else H + L / 2 * (max (1 - σ) 0 + max (-σ) 0) +
  if 0 ≤ σ ∧ σ < 1 then V else 0
end vaa.vab.vao
end
section
namespace vaa.vlv
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
lemma vlw (s : ℝ) (hs : 1 < s) :
  log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) := by
 have hsc : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
 have hep := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) hsc
 set S : ℂ := ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) with hS
 have hcpow : ∀ p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
  intro p
  rw [Complex.ofReal_cpow (by positivity)]
  push_cast; ring_nf
 set z : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-s) with hz
 have hz_pos : ∀ p : Nat.Primes, 0 < z p := fun p => by
  have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
  positivity
 have hz_lt_one : ∀ p : Nat.Primes, z p < 1 := by
  intro p
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  change (p : ℝ) ^ (-s) < 1
  rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
  right
  exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1, by linarith⟩)
 have hterm : ∀ p : Nat.Primes,
   -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) = ((-Real.log (1 - z p) : ℝ) : ℂ) := by
  intro p
  rw [hcpow p]
  have h1z : (0 : ℝ) < 1 - z p := by have := hz_lt_one p; linarith
  rw [show (1 : ℂ) - ((z p : ℝ) : ℂ) = (((1 - z p : ℝ)) : ℂ) by push_cast; ring]
  rw [← Complex.ofReal_log h1z.le]
  push_cast; ring
 set Sr : ℝ := ∑' p : Nat.Primes, -Real.log (1 - z p) with hSr
 have hSeq : S = (Sr : ℂ) := by
  rw [hS, hSr, Complex.ofReal_tsum]
  exact tsum_congr hterm
 have hSim : S.im = 0 := by rw [hSeq]; exact Complex.ofReal_im _
 have hSre : S.re = Sr := by rw [hSeq]; exact Complex.ofReal_re _
 have hlog_zeta : Complex.log (riemannZeta (s : ℂ)) = S := by
  rw [← hep, Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
   (by rw [hSim]; exact Real.pi_pos.le)]
 have hkey : Real.log (riemannZeta (s : ℂ)).re = Sr := by
  have hζim : (riemannZeta (s : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
  have hζeq : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) := by
   apply Complex.ext <;> simp [hζim]
  have : Real.log (riemannZeta (s : ℂ)).re
    = (Complex.log (riemannZeta (s : ℂ))).re := by
   conv_rhs => rw [hζeq]
   rw [Complex.log_ofReal_re]
  rw [this, hlog_zeta, hSre]
 rw [hkey]
 have habs : ∀ p : Nat.Primes, |z p| < 1 := by
  intro p
  rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
 have htaylor : ∀ p : Nat.Primes,
   HasSum (fun n : ℕ => (z p) ^ (n + 1) / (n + 1)) (-Real.log (1 - z p)) :=
  fun p => hasSum_pow_div_log_of_abs_lt_one (habs p)
 have hSr_double : Sr = ∑' (p : Nat.Primes) (n : ℕ), (z p) ^ (n + 1) / (n + 1) := by
  rw [hSr]
  exact tsum_congr fun p => ((htaylor p).tsum_eq).symm
 have hsummable_z : Summable z := Nat.Primes.summable_rpow.mpr (by linarith)
 have hsummable_prime : Summable (fun p : Nat.Primes => -Real.log (1 - z p)) := by
  have := Real.summable_log_one_add_of_summable hsummable_z.neg
  convert! this.neg using 1
 have hg_nonneg : ∀ pk : Nat.Primes × ℕ, 0 ≤ (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1) := by
  intro pk; positivity [hz_pos pk.1]
 have hsummable_g : Summable (fun pk : Nat.Primes × ℕ => (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1)) := by
  rw [summable_prod_of_nonneg hg_nonneg]
  refine ⟨fun p => (htaylor p).summable, ?_⟩
  refine hsummable_prime.congr (fun p => ?_)
  exact ((htaylor p).tsum_eq).symm
 have hpoint : ∀ (p : Nat.Primes) (n : ℕ),
   Λ ((p : ℕ) ^ (n + 1)) /
    ((((p : ℕ) ^ (n + 1) : ℕ) : ℝ) ^ s * Real.log (((p : ℕ) ^ (n + 1) : ℕ) : ℝ))
   = (z p) ^ (n + 1) / (n + 1) := by
  intro p n
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n), vonMangoldt_apply_prime p.prop]
  have hcast : (((p : ℕ) ^ (n + 1) : ℕ) : ℝ) = (p : ℝ) ^ (n + 1) := by push_cast; ring
  rw [hcast, Real.log_pow]
  rw [show (z p) ^ (n + 1) = ((p : ℝ) ^ (n + 1)) ^ (-s) by
   rw [hz]; rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) (n + 1),
    ← Real.rpow_natCast ((p : ℝ)) (n + 1), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity)]; ring_nf]
  rw [Real.rpow_neg (by positivity)]
  field_simp
  push_cast
  ring
 set F : ℕ → ℝ := fun n => Λ n / ((n : ℝ) ^ s * Real.log n) with hF
 have hsupp : Function.support F ⊆ {n : ℕ | IsPrimePow n} := by
  intro n hn
  rw [Function.mem_support] at hn
  simp only [Set.mem_ofPred_eq]
  by_contra hpp
  apply hn
  simp only [hF, vonMangoldt_eq_zero_iff.mpr hpp, zero_div]
 have hprod_eq : (∑' pk : Nat.Primes × ℕ, (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1))
   = ∑' m : {n : ℕ // IsPrimePow n}, F m.val := by
  rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m : {n : ℕ // IsPrimePow n} => F m.val)]
  apply tsum_congr
  intro pk
  rw [Nat.Primes.coe_prodNatEquiv_apply, hF]
  exact (hpoint pk.1 pk.2).symm
 rw [hSr_double, ← hsummable_g.tsum_prod' (fun p => (htaylor p).summable), hprod_eq]
 exact tsum_subtype_eq_of_support_subset hsupp
end vaa.vlv
end
section
open scoped BigOperators
open Finset MeasureTheory
namespace vaa.vab.vbg
lemma vbJ {σ : ℝ} (hσ : 1 < σ) :
  ‖riemannZeta (σ : ℂ)‖ = ∑' n : ℕ, (n : ℝ) ^ (-σ) := by
 have hc : riemannZeta (σ : ℂ) =
   Complex.ofReal (∑' n : ℕ, (n : ℝ) ^ (-σ)) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hσ), Complex.ofReal_tsum]
  congr 1
  funext n
  rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg,
   Complex.ofReal_natCast, Complex.cpow_neg, one_div]
 rw [hc, Complex.norm_of_nonneg (tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _))]
noncomputable def vbD (σ : ℝ) (n : ℕ) : ℕ → ℝ
 | 0 => 0
 | m + 1 => (n : ℝ) ^ (-σ) + vbD σ (n + 1) m
lemma viS (σ : ℝ) (n m : ℕ) :
  vbD σ n m = ∑ j ∈ Finset.range m, ((j + n : ℕ) : ℝ) ^ (-σ) := by
 induction m generalizing n with
 | zero => simp [vbD]
 | succ m ih =>
  simp [vbD, Finset.sum_range_succ', ih, Nat.add_assoc, add_comm, add_left_comm]
lemma vcW {σ : ℝ} (hσ : 1 < σ) {N : ℕ} (hN : 0 < N) :
  ‖riemannZeta (σ : ℂ)‖ ≤
   vbD σ 1 N + (N : ℝ) ^ (1 - σ) / (σ - 1) := by
 have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
  Real.summable_nat_rpow.mpr (by linarith)
 have hN' : (0 : ℝ) < N := by exact_mod_cast hN
 have anti : AntitoneOn (fun t : ℝ => t ^ (-σ)) (Set.Ici (N : ℝ)) := by
  intro x hx y hy hxy
  exact Real.rpow_le_rpow_of_nonpos (hN'.trans_le hx) hxy (by linarith)
 have ht := anti.tsum_comp_add_le_integral N
  (integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) hN')
  (fun t ht => Real.rpow_nonneg (le_of_lt (hN'.trans ht)) _)
 rw [integral_Ioi_rpow_of_lt (by linarith : -σ < -1) hN'] at ht
 have htail : (∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-σ)) ≤
   (N : ℝ) ^ (1 - σ) / (σ - 1) := by
  convert ht using 1
  rw [show -σ + 1 = 1 - σ by ring, show σ - 1 = -(1 - σ) by ring,
   div_neg, neg_div]
 rw [vbJ hσ, hsum.tsum_eq_zero_add]
 rw [Nat.cast_zero, Real.zero_rpow (by linarith : -σ ≠ 0), zero_add]
 have hs1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := hsum.comp_injective (fun a b h => Nat.add_right_cancel h : Function.Injective (fun n : ℕ => n + 1))
 rw [← hs1.sum_add_tsum_nat_add N, viS]
 exact add_le_add le_rfl htail
lemma vfB {n p k : ℕ} (hn : 0 < n) (hk : 0 < k) :
  ((n : ℝ) ^ (-(p : ℝ) / k)) ^ k = ((n : ℝ) ^ p)⁻¹ := by
 rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
 have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
 rw [div_mul_cancel₀ _ hk', Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast]
lemma vlO {n p k D b : ℕ} (hn : 0 < n) (hk : 0 < k) (hD : 0 < D)
  (hb : b ^ k * n ^ p ≤ D ^ k) :
  (b : ℝ) / D ≤ (n : ℝ) ^ (-(p : ℝ) / k) := by
 apply (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _) hk.ne').mp
 rw [div_pow, vfB hn hk]
 have hn' : 0 < (n : ℝ) ^ p := pow_pos (by exact_mod_cast hn) _
 have hD' : 0 < (D : ℝ) ^ k := pow_pos (by exact_mod_cast hD) _
 rw [div_le_iff₀ hD', le_inv_mul_iff₀ hn']
 exact_mod_cast (by simpa [mul_comm] using hb : n ^ p * b ^ k ≤ D ^ k)
lemma vex {n p k D b : ℕ} (hn : 0 < n) (hk : 0 < k) (hD : 0 < D)
  (hb : D ^ k ≤ b ^ k * n ^ p) :
  (n : ℝ) ^ (-(p : ℝ) / k) ≤ (b : ℝ) / D := by
 apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity) hk.ne').mp
 rw [div_pow, vfB hn hk]
 have hn' : 0 < (n : ℝ) ^ p := pow_pos (by exact_mod_cast hn) _
 have hD' : 0 < (D : ℝ) ^ k := pow_pos (by exact_mod_cast hD) _
 rw [le_div_iff₀ hD', inv_mul_le_iff₀ hn']
 exact_mod_cast (by simpa [mul_comm] using hb : D ^ k ≤ n ^ p * b ^ k)
def vej (p k D n : ℕ) : List ℕ → Bool
 | [] => true
 | b :: bs => decide (b ^ k * n ^ p ≤ D ^ k ∧ D ^ k ≤ (b + 1) ^ k * n ^ p) &&
   vej p k D (n + 1) bs
lemma veI {p k D n : ℕ} (hn : 0 < n) (hk : 0 < k) (hD : 0 < D)
  {bs : List ℕ} (hc : vej p k D n bs = true) :
  (bs.sum : ℝ) / D ≤ vbD ((p : ℝ) / k) n bs.length ∧
  vbD ((p : ℝ) / k) n bs.length ≤ ((bs.sum + bs.length : ℕ) : ℝ) / D := by
 induction bs generalizing n with
 | nil => simp [vbD]
 | cons b bs ih =>
  simp only [vej, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hl, hu⟩ := ih (by omega) hc.2
  have hbl := vlO hn hk hD hc.1.1
  have hbu := vex hn hk hD hc.1.2
  simp only [List.sum_cons, List.length_cons, vbD, Nat.cast_add, Nat.cast_one]
  rw [neg_div] at hbl hbu
  simp only [Nat.cast_add, Nat.cast_one, add_div] at hbu hu ⊢
  constructor <;> linarith
end vaa.vab.vbg
end
section
open Real Complex Set Filter MeasureTheory Finset ArithmeticFunction
open scoped Topology BigOperators
namespace vaa.vab.vbe
noncomputable def vaE (σ : ℝ) : ℝ := Real.log ‖riemannZeta (σ : ℂ)‖
noncomputable def vdm (n : ℕ) : ℝ := Λ n / Real.log n
lemma vda (n : ℕ) : 0 ≤ vdm n :=
 div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n)
lemma vlo (n : ℕ) : vdm n ≤ 1 := by
 by_cases hn : n ≤ 1
 ·interval_cases n <;> norm_num [vdm]
 have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
 exact (div_le_one hl).mpr vonMangoldt_le_log
lemma vbi {σ : ℝ} (hσ : 1 < σ) :
  Summable (fun n : ℕ => vdm n * (n : ℝ) ^ (-σ)) := by
 apply Summable.of_nonneg_of_le (fun n => mul_nonneg (vda n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  (fun n => ?_) (Real.summable_nat_rpow.mpr (show -σ < -1 by linarith))
 exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) (vlo n)
lemma vbP {σ : ℝ} (hσ : 1 < σ) :
  vaE σ = ∑' n : ℕ, vdm n * (n : ℝ) ^ (-σ) := by
 have he : riemannZeta (σ : ℂ) = ((riemannZeta (σ : ℂ)).re : ℂ) := by
  apply Complex.ext <;> simp [riemannZeta_im_eq_zero_of_one_lt hσ]
 unfold vaE
 rw [he, Complex.norm_of_nonneg (riemannZeta_re_pos_of_one_lt hσ).le,
  vaa.vlv.vlw σ hσ]
 apply tsum_congr
 intro n
 rw [vdm, Real.rpow_neg (Nat.cast_nonneg n)]
 simp only [div_eq_mul_inv, mul_inv_rev]
 ring
end vaa.vab.vbe
end
section
namespace vac
open Complex
lemma vfV {f : ℂ → ℂ} {g : ℝ → ℝ} {g' s : ℝ}
  (hf : DifferentiableAt ℂ f s) (hg : HasDerivAt g g' s) (hfg : ∀ s : ℝ, f ↑s = ↑(g s)) :
  HasDerivAt f ↑g' s := by
 refine HasDerivAt.congr_deriv hf.hasDerivAt ?_
 rw [← (funext hfg ▸ hf.hasDerivAt.comp_ofReal.deriv :)]
 exact hg.ofReal_comp.deriv
lemma vep {x : ℝ} (hx : 0 < x) (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) := by
 intro h
 have hx' : x = -(m : ℝ) := by exact_mod_cast h
 have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
 linarith
lemma vcB {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ Real.Gamma x :=
 Real.differentiableAt_Gamma (fun m ↦ by
  intro hcon
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [hcon] at hx
  linarith)
lemma vhH {x : ℝ} (hx : 0 < x) :
  HasDerivAt Complex.Gamma ((deriv Real.Gamma x : ℝ) : ℂ) (x : ℂ) :=
 vfV
  (Complex.differentiableAt_Gamma _ (vep hx))
  (vcB hx).hasDerivAt
  Complex.Gamma_ofReal
lemma vjU {x : ℝ} (hx : 0 < x) :
  deriv (fun t ↦ Real.log (Real.Gamma t)) x = deriv Real.Gamma x / Real.Gamma x := by
 have hpos := Real.Gamma_pos_of_pos hx
 have h := (Real.hasDerivAt_log hpos.ne').comp x (vcB hx).hasDerivAt
 simp only [Function.comp_def] at h
 rw [h.deriv]
 ring
lemma vdo {x : ℝ} (hx : 0 < x) :
  Complex.digamma (x : ℂ) = ((deriv (fun t ↦ Real.log (Real.Gamma t)) x : ℝ) : ℂ) := by
 have hpos := Real.Gamma_pos_of_pos hx
 rw [Complex.digamma_def, logDeriv_apply, (vhH hx).deriv,
  Complex.Gamma_ofReal, vjU hx]
 push_cast
 ring
end vac
end
section
namespace vac
open Complex
def vaB : Set ℂ := {s : ℂ | 0 < s.re}
lemma vcy : IsOpen vaB :=
 isOpen_lt continuous_const Complex.continuous_re
lemma van {s : ℂ} : s ∈ vaB ↔ 0 < s.re := Iff.rfl
lemma vat {s : ℂ} (hs : s ∈ vaB) (m : ℕ) : s ≠ -(m : ℂ) := by
 intro h
 have hre : s.re = -(m : ℝ) := by rw [h]; simp
 have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
 have := van.mp hs
 linarith
lemma vdd :
  DifferentiableOn ℂ Complex.Gamma vaB := fun s hs ↦
 (Complex.differentiableAt_Gamma s (vat hs)).differentiableWithinAt
lemma vhr : DifferentiableOn ℂ Complex.digamma vaB := by
 have hΓ := vdd
 have hd : DifferentiableOn ℂ (deriv Complex.Gamma) vaB :=
  hΓ.deriv vcy
 have hne : ∀ s ∈ vaB, Complex.Gamma s ≠ 0 := fun s hs ↦
  Complex.Gamma_ne_zero (vat hs)
 have := hd.div hΓ hne
 simpa only [Complex.digamma_def, logDeriv] using this
lemma veo : AnalyticOnNhd ℂ Complex.digamma vaB :=
 vhr.analyticOnNhd vcy
end vac
end
section
open Complex Metric Set Filter Topology
namespace vaa.vaz
variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
noncomputable abbrev divB (f : ℂ → ℂ) (c : ℂ) (R : ℝ) := MeromorphicOn.divisor f (closedBall c R)
lemma vfp (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : (divB f c R).support.Finite :=
 (divB f c R).finiteSupport (isCompact_closedBall c R)
noncomputable def vbM (f : ℂ → ℂ) (c : ℂ) (R r : ℝ) : Finset ℂ :=
 (vfp f c R).toFinset.filter fun u => ‖u - c‖ < r
lemma vis (hR : 0 < R) : Preperfect (closedBall c R) := by
 rw [← closure_ball c hR.ne']
 exact (isOpen_ball.preperfect).perfect_closure.acc
lemma vnJ (hf : Differentiable ℂ f) (hfc : f c ≠ 0) (hR : 0 < R) :
  ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ z ∈ ball c (R / 2), g z ≠ 0) ∧
   ∀ z ∈ closedBall c R,
    f z = (∏ u ∈ vbM f c R (R / 2), (z - u) ^ (divB f c R u).toNat) * g z := by
 have hfa : AnalyticOnNhd ℂ f (closedBall c R) := fun z _ => hf.analyticAt z
 have hfa' : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
 have hc0 : analyticOrderAt f c ≠ ⊤ := by
  rw [(hf.analyticAt c).analyticOrderAt_eq_zero.2 hfc]; simp
 have h₂f : ∀ u : closedBall c R, meromorphicOrderAt f u ≠ ⊤ := fun u => by
  rw [(hf.analyticAt u).meromorphicOrderAt_eq]
  have := hfa'.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c)
   (mem_univ (u : ℂ)) hc0
  intro h
  apply this
  cases hk : analyticOrderAt f u <;> simp_all
 obtain ⟨g, hg, hg0, hfg⟩ := hfa.meromorphicOn.extract_zeros_poles h₂f (vfp f c R)
 set D := divB f c R with hD
 set S := (vfp f c R).toFinset with hS
 have hDnn : ∀ u, 0 ≤ D u := fun u => (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa) u
 have hP : ∀ z, (∏ᶠ u, (· - u) ^ D u) z = ∏ u ∈ S, (z - u) ^ (D u).toNat := by
  intro z
  rw [Function.FactorizedRational.finprod_eq_fun (vfp f c R)]
  simp only
  rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
  ·refine Finset.prod_congr rfl fun u _ => ?_
   rw [← zpow_natCast, Int.toNat_of_nonneg (hDnn u)]
  ·intro u hu
   rw [Function.mem_mulSupport] at hu
   simp only [hS, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
   intro h0; apply hu; rw [h0, zpow_zero]
 have heq : ∀ z ∈ closedBall c R, f z = (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z := by
  intro z hz
  have hPa : AnalyticAt ℂ (fun z => (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z) z := by
   refine AnalyticAt.mul ?_ (hg z hz)
   exact Finset.analyticAt_fun_prod _ fun u _ => ((analyticAt_id.sub analyticAt_const).pow _)
  have hfg' : f =ᶠ[codiscreteWithin (closedBall c R)]
    (fun z => (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z) := by
   refine hfg.trans (Filter.Eventually.of_forall fun w => ?_)
   simp only [Pi.smul_apply', smul_eq_mul]
   rw [hP w]
  have h := (hf.analyticAt z).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
   hPa.meromorphicAt hz (vis hR) hfg'
  exact tendsto_nhds_unique ((hf.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
   (hPa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr' h.symm)
 set Sout := S.filter fun u => ¬ ‖u - c‖ < R / 2
 refine ⟨fun z => (∏ u ∈ Sout, (z - u) ^ (D u).toNat) * g z, ?_, ?_, ?_⟩
 ·intro z hz
  refine AnalyticAt.mul ?_ (hg z hz)
  exact Finset.analyticAt_fun_prod _ fun u _ => ((analyticAt_id.sub analyticAt_const).pow _)
 ·intro z hz
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ ?_)
   (hg0 ⟨z, ball_subset_closedBall (ball_subset_ball (by linarith) hz)⟩)
  intro h
  rw [sub_eq_zero] at h
  rw [Finset.mem_filter] at hu
  rw [mem_ball, dist_eq_norm, h] at hz
  exact hu.2 hz
 ·intro z hz
  rw [heq z hz, vbM, ← mul_assoc, Finset.prod_filter_mul_prod_filter_not]
noncomputable def Pin (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
 ∏ u ∈ vbM f c R (R / 2), (z - u) ^ (divB f c R u).toNat
lemma vfo {f : ℂ → ℂ} {c u : ℂ} {R r : ℝ} (hu : u ∈ vbM f c R r) :
  ‖u - c‖ < r ∧ divB f c R u ≠ 0 := by
 rw [vbM, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support] at hu
 exact ⟨hu.2, hu.1⟩
lemma vnu {z : ℂ} (hz : ∀ u ∈ vbM f c R (R / 2), z ≠ u) :
  logDeriv (Pin f c R) z = ∑ u ∈ vbM f c R (R / 2), ((divB f c R u).toNat : ℂ) / (z - u) := by
 have e : Pin f c R = fun w => ∏ u ∈ vbM f c R (R / 2), (w - u) ^ (divB f c R u).toNat := rfl
 rw [e, logDeriv_prod (f := fun (u : ℂ) (w : ℂ) => (w - u) ^ (divB f c R u).toNat) (x := z)
  (fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hz u hu)))
  (fun u _ => (differentiableAt_id.sub_const u).pow _)]
 refine Finset.sum_congr rfl fun u hu => ?_
 have hd : DifferentiableAt ℂ (fun w : ℂ => w - u) z := differentiableAt_id.sub_const u
 rw [logDeriv_fun_pow hd, logDeriv_apply, deriv_sub_const, deriv_id'']
 ring
end vaa.vaz
end
section
open Complex Set MeasureTheory intervalIntegral Metric
open scoped Real Interval
namespace vaa.vaz
noncomputable def vaC (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
 (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
  I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))
lemma vel {a b : ℝ} {κ : ℂ} (h : ∀ x ∈ [[a, b]], (x : ℂ) + κ ∈ slitPlane) :
  ∫ x : ℝ in a..b, ((x : ℂ) + κ)⁻¹ = Complex.log (b + κ) - Complex.log (a + κ) := by
 have hd : ∀ x ∈ [[a, b]], HasDerivAt (fun x : ℝ => Complex.log ((x : ℂ) + κ)) ((x : ℂ) + κ)⁻¹ x := by
  intro x hx
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + κ) 1 x := (hasDerivAt_id x).ofReal_comp.add_const κ
  have := h1.clog_real (h x hx)
  simpa using this
 have hc : ContinuousOn (fun x : ℝ => ((x : ℂ) + κ)⁻¹) [[a, b]] := by
  refine ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_
  exact slitPlane_ne_zero (h x hx)
 exact integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)
lemma viy {c d σ : ℝ} {κ : ℂ}
  (h : ∀ y ∈ [[c, d]], (σ : ℂ) + y * I + κ ∈ slitPlane) :
  ∫ y : ℝ in c..d, ((σ : ℂ) + y * I + κ)⁻¹ =
   -I * (Complex.log (σ + d * I + κ) - Complex.log (σ + c * I + κ)) := by
 have hd : ∀ y ∈ [[c, d]], HasDerivAt (fun y : ℝ => -I * Complex.log ((σ : ℂ) + y * I + κ))
   ((σ : ℂ) + y * I + κ)⁻¹ y := by
  intro y hy
  have h1 : HasDerivAt (fun y : ℝ => (σ : ℂ) + y * I + κ) I y := by
   have := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (σ : ℂ) |>.add_const κ
   simpa using this
  have := (h1.clog_real (h y hy)).const_mul (-I)
  refine this.congr_deriv ?_
  have hne := slitPlane_ne_zero (h y hy)
  field_simp
  rw [I_sq]; ring
 have hc : ContinuousOn (fun y : ℝ => ((σ : ℂ) + y * I + κ)⁻¹) [[c, d]] := by
  refine ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_
  exact slitPlane_ne_zero (h y hy)
 rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
 ring
lemma vgB {c d σ : ℝ} {κ : ℂ}
  (h : ∀ y ∈ [[c, d]], -((σ : ℂ) + y * I + κ) ∈ slitPlane) :
  ∫ y : ℝ in c..d, ((σ : ℂ) + y * I + κ)⁻¹ =
   -I * (Complex.log (-((σ : ℂ) + d * I + κ)) - Complex.log (-((σ : ℂ) + c * I + κ))) := by
 have hd : ∀ y ∈ [[c, d]], HasDerivAt (fun y : ℝ => -I * Complex.log (-((σ : ℂ) + y * I + κ)))
   ((σ : ℂ) + y * I + κ)⁻¹ y := by
  intro y hy
  have h1 : HasDerivAt (fun y : ℝ => -((σ : ℂ) + y * I + κ)) (-I) y :=
   ((((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (σ : ℂ)).add_const κ).neg.congr_deriv
    (by simp)
  have := (h1.clog_real (h y hy)).const_mul (-I)
  refine this.congr_deriv ?_
  have hne : (σ : ℂ) + y * I + κ ≠ 0 := by
   intro h0; have := slitPlane_ne_zero (h y hy); rw [h0, neg_zero] at this; exact this rfl
  field_simp
  rw [I_sq]; ring
 have hc : ContinuousOn (fun y : ℝ => ((σ : ℂ) + y * I + κ)⁻¹) [[c, d]] := by
  refine ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_
  intro h0; have := slitPlane_ne_zero (h y hy); rw [h0, neg_zero] at this; exact this rfl
 rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
 ring
lemma vgG {p : ℂ} (hp : 0 < p.im) :
  Complex.log p - Complex.log (-p) = π * I := by
 rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hp]
 push_cast; ring
lemma vgu {p : ℂ} (hp : p.im < 0) :
  Complex.log p - Complex.log (-p) = -(π * I) := by
 rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hp]
 push_cast; ring
lemma vlr {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im)
  (h4 : ρ.im < w.im) : vaC (fun s => (s - ρ)⁻¹) z w = 2 * π * I := by
 unfold vaC
 have hB : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - ρ)⁻¹ =
   Complex.log (w.re + (z.im * I - ρ)) - Complex.log (z.re + (z.im * I - ρ)) := by
  have := vel (a := z.re) (b := w.re) (κ := z.im * I - ρ) (fun x _ => by
   refine Or.inr ?_
   simp; linarith)
  simpa [add_sub_assoc] using this
 have hT : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + w.im * I - ρ)⁻¹ =
   Complex.log (w.re + (w.im * I - ρ)) - Complex.log (z.re + (w.im * I - ρ)) := by
  have := vel (a := z.re) (b := w.re) (κ := w.im * I - ρ) (fun x _ => by
   refine Or.inr ?_
   simp; linarith)
  simpa [add_sub_assoc] using this
 have hR : ∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + y * I - ρ)⁻¹ =
   -I * (Complex.log (w.re + w.im * I + -ρ) - Complex.log (w.re + z.im * I + -ρ)) := by
  have := viy (c := z.im) (d := w.im) (σ := w.re) (κ := -ρ) (fun y _ => by
   refine Or.inl ?_
   simp; linarith)
  simpa [sub_eq_add_neg] using this
 have hL : ∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + y * I - ρ)⁻¹ =
   -I * (Complex.log (-((z.re : ℂ) + w.im * I + -ρ)) - Complex.log (-((z.re : ℂ) + z.im * I + -ρ))) := by
  have := vgB (c := z.im) (d := w.im) (σ := z.re) (κ := -ρ) (fun y _ => by
   refine Or.inl ?_
   simp; linarith)
  simpa [sub_eq_add_neg] using this
 simp only [smul_eq_mul]
 rw [hB, hT, hR, hL]
 have eTL : Complex.log ((z.re : ℂ) + (w.im * I - ρ)) - Complex.log (-((z.re : ℂ) + w.im * I + -ρ)) =
   π * I := by
  have hp : 0 < ((z.re : ℂ) + (w.im * I - ρ)).im := by simp; linarith
  rw [← vgG hp]; congr 2; ring
 have eBL : Complex.log ((z.re : ℂ) + (z.im * I - ρ)) - Complex.log (-((z.re : ℂ) + z.im * I + -ρ)) =
   -(π * I) := by
  have hp : ((z.re : ℂ) + (z.im * I - ρ)).im < 0 := by simp; linarith
  rw [← vgu hp]; congr 2; ring
 have e1 : Complex.log ((w.re : ℂ) + w.im * I + -ρ) = Complex.log ((w.re : ℂ) + (w.im * I - ρ)) := by
  congr 1; ring
 have e2 : Complex.log ((w.re : ℂ) + z.im * I + -ρ) = Complex.log ((w.re : ℂ) + (z.im * I - ρ)) := by
  congr 1; ring
 rw [e1, e2]
 have hII : I * -I = 1 := by rw [mul_neg, I_mul_I, neg_neg]
 linear_combination eTL - eBL + (Complex.log ((w.re : ℂ) + (w.im * I - ρ)) -
  Complex.log ((w.re : ℂ) + (z.im * I - ρ))) * hII -
  (Complex.log (-((z.re : ℂ) + w.im * I + -ρ)) - Complex.log (-((z.re : ℂ) + z.im * I + -ρ))) * hII
lemma veK {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im)
  (h4 : ρ.im < w.im) :
  (∀ x : ℝ, (x : ℂ) + z.im * I ≠ ρ) ∧ (∀ x : ℝ, (x : ℂ) + w.im * I ≠ ρ) ∧
   (∀ y : ℝ, (w.re : ℂ) + y * I ≠ ρ) ∧ (∀ y : ℝ, (z.re : ℂ) + y * I ≠ ρ) := by
 refine ⟨fun x h => ?_, fun x h => ?_, fun y h => ?_, fun y h => ?_⟩
 ·have := congrArg Complex.im h; simp at this; linarith
 ·have := congrArg Complex.im h; simp at this; linarith
 ·have := congrArg Complex.re h; simp at this; linarith
 ·have := congrArg Complex.re h; simp at this; linarith
lemma vgr (c : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
  vaC (fun s => c * f s) z w = c * vaC f z w := by
 unfold vaC
 simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
 ring
lemma vcX {f g : ℂ → ℂ} {z w : ℂ}
  (hf1 : IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re)
  (hf2 : IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re)
  (hf3 : IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im)
  (hf4 : IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im)
  (hg1 : IntervalIntegrable (fun x : ℝ => g (x + z.im * I)) volume z.re w.re)
  (hg2 : IntervalIntegrable (fun x : ℝ => g (x + w.im * I)) volume z.re w.re)
  (hg3 : IntervalIntegrable (fun y : ℝ => g (w.re + y * I)) volume z.im w.im)
  (hg4 : IntervalIntegrable (fun y : ℝ => g (z.re + y * I)) volume z.im w.im) :
  vaC (fun s => f s + g s) z w = vaC f z w + vaC g z w := by
 unfold vaC
 rw [integral_add hf1 hg1, integral_add hf2 hg2, integral_add hf3 hg3, integral_add hf4 hg4]
 simp only [smul_eq_mul]
 ring
lemma vmE {f g : ℂ → ℂ} {z w : ℂ}
  (h1 : ∀ x : ℝ, f (x + z.im * I) = g (x + z.im * I)) (h2 : ∀ x : ℝ, f (x + w.im * I) = g (x + w.im * I))
  (h3 : ∀ y : ℝ, f (w.re + y * I) = g (w.re + y * I)) (h4 : ∀ y : ℝ, f (z.re + y * I) = g (z.re + y * I)) :
  vaC f z w = vaC g z w := by
 unfold vaC
 simp only [h1, h2, h3, h4]
lemma vcr {f : ℂ → ℂ} {z w : ℂ}
  (hf : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) :
  IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im ∧
  IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im := by
 refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
  refine hf.comp (by fun_prop) fun t ht => ?_ <;>
  simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
   sub_self, add_zero, add_im, mul_im, zero_add]
 ·exact ⟨ht, left_mem_uIcc⟩
 ·exact ⟨ht, right_mem_uIcc⟩
 ·exact ⟨right_mem_uIcc, ht⟩
 ·exact ⟨left_mem_uIcc, ht⟩
lemma vgE {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re)
  (h3 : z.im < ρ.im) (h4 : ρ.im < w.im) :
  IntervalIntegrable (fun x : ℝ => ((x + z.im * I : ℂ) - ρ)⁻¹) volume z.re w.re ∧
  IntervalIntegrable (fun x : ℝ => ((x + w.im * I : ℂ) - ρ)⁻¹) volume z.re w.re ∧
  IntervalIntegrable (fun y : ℝ => ((w.re + y * I : ℂ) - ρ)⁻¹) volume z.im w.im ∧
  IntervalIntegrable (fun y : ℝ => ((z.re + y * I : ℂ) - ρ)⁻¹) volume z.im w.im := by
 obtain ⟨b1, b2, b3, b4⟩ := veK h1 h2 h3 h4
 refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
  refine ContinuousOn.inv₀ (by fun_prop) fun t _ => sub_ne_zero.2 ?_
 exacts [b1 t, b2 t, b3 t, b4 t]
lemma vjt {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {z w ρ : ℂ}
  (hsub : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U) (hg : DifferentiableOn ℂ g U)
  (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im) (h4 : ρ.im < w.im) :
  vaC (fun s => g s * (s - ρ)⁻¹) z w = 2 * π * I * g ρ := by
 set R := [[z.re, w.re]] ×ℂ [[z.im, w.im]] with hR
 have hρU : ρ ∈ U := hsub (mem_reProdIm.2 ⟨Set.mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩),
  Set.mem_uIcc.2 (Or.inl ⟨h3.le, h4.le⟩)⟩)
 have hgρ : DifferentiableAt ℂ g ρ := hg.differentiableAt (hU.mem_nhds hρU)
 have hdc : ContinuousOn (dslope g ρ) R := by
  intro s hs
  by_cases hsρ : s = ρ
  ·subst hsρ; exact (continuousAt_dslope_same.2 hgρ).continuousWithinAt
  ·have hgs : DifferentiableAt ℂ g s := hg.differentiableAt (hU.mem_nhds (hsub hs))
   exact ((differentiableAt_dslope_of_ne hsρ).2 hgs).continuousAt.continuousWithinAt
 have hdd : ∀ s ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) \ {ρ},
   DifferentiableAt ℂ (dslope g ρ) s := by
  intro s hs
  have hsR : s ∈ R := ⟨Ioo_subset_Icc_self hs.1.1, Ioo_subset_Icc_self hs.1.2⟩
  have hgs : DifferentiableAt ℂ g s := hg.differentiableAt (hU.mem_nhds (hsub hsR))
  exact (differentiableAt_dslope_of_ne hs.2).2 hgs
 have h0 : vaC (dslope g ρ) z w = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable (dslope g ρ)
   z w {ρ} (countable_singleton ρ) hdc hdd
 obtain ⟨b1, b2, b3, b4⟩ := veK h1 h2 h3 h4
 have hpt : ∀ s, s ≠ ρ → g s * (s - ρ)⁻¹ = dslope g ρ s + g ρ * (s - ρ)⁻¹ := by
  intro s hs
  rw [dslope_of_ne _ hs, slope_def_field]
  have : s - ρ ≠ 0 := sub_ne_zero.2 hs
  field_simp
  ring
 rw [vmE (g := fun s => dslope g ρ s + g ρ * (s - ρ)⁻¹)
  (fun x => hpt _ (b1 x)) (fun x => hpt _ (b2 x)) (fun y => hpt _ (b3 y)) (fun y => hpt _ (b4 y))]
 obtain ⟨d1, d2, d3, d4⟩ := vcr hdc
 obtain ⟨i1, i2, i3, i4⟩ := vgE h1 h2 h3 h4
 rw [vcX d1 d2 d3 d4 (i1.const_mul _) (i2.const_mul _) (i3.const_mul _)
  (i4.const_mul _), h0, zero_add, vgr, vlr h1 h2 h3 h4]
 ring
lemma vmu {f g : ℂ → ℂ} {z w : ℂ}
  (h1 : ∀ x ∈ [[z.re, w.re]], f (x + z.im * I) = g (x + z.im * I))
  (h2 : ∀ x ∈ [[z.re, w.re]], f (x + w.im * I) = g (x + w.im * I))
  (h3 : ∀ y ∈ [[z.im, w.im]], f (w.re + y * I) = g (w.re + y * I))
  (h4 : ∀ y ∈ [[z.im, w.im]], f (z.re + y * I) = g (z.re + y * I)) :
  vaC f z w = vaC g z w := by
 unfold vaC
 rw [integral_congr (fun x hx => h1 x hx), integral_congr (fun x hx => h2 x hx),
  integral_congr (fun y hy => h3 y hy), integral_congr (fun y hy => h4 y hy)]
def vaK (F : ℂ → ℂ) (z w : ℂ) : Prop :=
 IntervalIntegrable (fun x : ℝ => F (x + z.im * I)) volume z.re w.re ∧
 IntervalIntegrable (fun x : ℝ => F (x + w.im * I)) volume z.re w.re ∧
 IntervalIntegrable (fun y : ℝ => F (w.re + y * I)) volume z.im w.im ∧
 IntervalIntegrable (fun y : ℝ => F (z.re + y * I)) volume z.im w.im
lemma vaK.const_mul {F : ℂ → ℂ} {z w : ℂ} (hF : vaK F z w) (c : ℂ) :
  vaK (fun s => c * F s) z w :=
 ⟨hF.1.const_mul c, hF.2.1.const_mul c, hF.2.2.1.const_mul c, hF.2.2.2.const_mul c⟩
lemma veD {F : ℂ → ℂ} {z w : ℂ}
  (hF : ContinuousOn F ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : vaK F z w :=
 vcr hF
lemma vjH {F G : ℂ → ℂ} {z w : ℂ} (hF : vaK F z w) (hG : vaK G z w) :
  vaC (fun s => F s + G s) z w = vaC F z w + vaC G z w :=
 vcX hF.1 hF.2.1 hF.2.2.1 hF.2.2.2 hG.1 hG.2.1 hG.2.2.1 hG.2.2.2
lemma vkb {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) {z w : ℂ}
  (hF : ∀ i ∈ S, vaK (F i) z w) :
  vaC (fun s => ∑ i ∈ S, F i s) z w = ∑ i ∈ S, vaC (F i) z w := by
 classical
 induction S using Finset.induction_on with
 | empty => simp [vaC]
 | insert a S ha ih =>
  have hS : vaK (fun s => ∑ i ∈ S, F i s) z w := by
   have key : ∀ (φ : ℝ → ℂ) (a b : ℝ),
     (∀ i ∈ S, IntervalIntegrable (fun t => F i (φ t)) volume a b) →
     IntervalIntegrable (fun t => ∑ i ∈ S, F i (φ t)) volume a b := by
    intro φ a b h
    have := IntervalIntegrable.sum S h
    simpa [Finset.sum_fn] using this
   exact ⟨key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).1,
    key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).2.1,
    key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).2.2.1,
    key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).2.2.2⟩
  simp only [Finset.sum_insert ha]
  rw [vjH (hF a (Finset.mem_insert_self a S)) hS,
   ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]
lemma vlY {z w u : ℂ} (hu : u ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]]) (hzw1 : z.re < w.re)
  (hzw2 : z.im < w.im) :
  (z.re < u.re ∧ u.re < w.re ∧ z.im < u.im ∧ u.im < w.im) ∨ u.im = z.im ∨ u.im = w.im ∨
   u.re = w.re ∨ u.re = z.re := by
 rw [mem_reProdIm, Set.uIcc_of_le hzw1.le, Set.uIcc_of_le hzw2.le] at hu
 obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hu
 rcases a1.lt_or_eq with a1 | a1
 ·rcases a2.lt_or_eq with a2 | a2
  ·rcases b1.lt_or_eq with b1 | b1
   ·rcases b2.lt_or_eq with b2 | b2
    ·exact Or.inl ⟨a1, a2, b1, b2⟩
    ·exact Or.inr (Or.inr (Or.inl b2))
   ·exact Or.inr (Or.inl b1.symm)
  ·exact Or.inr (Or.inr (Or.inr (Or.inl a2)))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr a1.symm)))
def vfj (F : ℂ → ℂ) (z w : ℂ) : Prop :=
 (∀ x ∈ [[z.re, w.re]], F (x + z.im * I) ≠ 0) ∧ (∀ x ∈ [[z.re, w.re]], F (x + w.im * I) ≠ 0) ∧
 (∀ y ∈ [[z.im, w.im]], F (w.re + y * I) ≠ 0) ∧ (∀ y ∈ [[z.im, w.im]], F (z.re + y * I) ≠ 0)
lemma vfK {h : ℂ → ℂ} {z w u : ℂ}
  (hh : ContinuousOn h ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
  (hu1 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + z.im * I ≠ u) (hu2 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + w.im * I ≠ u)
  (hu3 : ∀ y ∈ [[z.im, w.im]], (w.re : ℂ) + y * I ≠ u) (hu4 : ∀ y ∈ [[z.im, w.im]], (z.re : ℂ) + y * I ≠ u) :
  vaK (fun s => h s * (s - u)⁻¹) z w := by
 have hs := vcr hh
 refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_
 ·refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun x hx => sub_ne_zero.2 (hu1 x hx))
  exact hh.comp (by fun_prop) fun x hx => by
   simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨hx, left_mem_uIcc⟩
 ·refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun x hx => sub_ne_zero.2 (hu2 x hx))
  exact hh.comp (by fun_prop) fun x hx => by
   simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨hx, right_mem_uIcc⟩
 ·refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun y hy => sub_ne_zero.2 (hu3 y hy))
  exact hh.comp (by fun_prop) fun y hy => by
   simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨right_mem_uIcc, hy⟩
 ·refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun y hy => sub_ne_zero.2 (hu4 y hy))
  exact hh.comp (by fun_prop) fun y hy => by
   simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨left_mem_uIcc, hy⟩
lemma viV {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {R : ℝ} (hR : 0 < R)
  (hfc : f c ≠ 0) {z w : ℂ} (hzw1 : z.re < w.re) (hzw2 : z.im < w.im)
  (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ ball c (R / 2)) (hbd : vfj f z w)
  {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hsubU : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U)
  (hh : DifferentiableOn ℂ h U) :
  vaC (fun s => logDeriv f s * h s) z w = 2 * π * I *
   ∑ u ∈ (vbM f c R (R / 2)).filter
    (fun u => z.re < u.re ∧ u.re < w.re ∧ z.im < u.im ∧ u.im < w.im),
    ((divB f c R u).toNat : ℂ) * h u := by
 classical
 obtain ⟨g, hg, hg0, hfg⟩ := vnJ hf hfc hR
 set Z := vbM f c R (R / 2) with hZ
 set Rect := [[z.re, w.re]] ×ℂ [[z.im, w.im]] with hRect
 have hRb : Rect ⊆ ball c R := hrect.trans (ball_subset_ball (by linarith))
 have hfu : ∀ u ∈ Z, f u = 0 := by
  intro u hu
  have hu' := (vfo hu).2
  have hucR : u ∈ closedBall c R := by
   rw [mem_closedBall, dist_eq_norm]; linarith [(vfo hu).1]
  rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
   (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (closedBall c R)) hucR] at hu'
  by_contra hne
  exact hu' (by rw [(hf.analyticAt u).analyticOrderAt_eq_zero.2 hne]; simp)
 have hdec : ∀ s ∈ Rect, f s ≠ 0 →
   logDeriv f s = ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) / (s - u) + logDeriv g s := by
  intro s hs hfs
  have hsZ : ∀ u ∈ Z, s ≠ u := fun u hu h => hfs (h ▸ hfu u hu)
  have hsb : s ∈ ball c R := hRb hs
  have hsb2 : s ∈ ball c (R / 2) := hrect hs
  have hPs : Pin f c R s ≠ 0 :=
   Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hsZ u hu))
  have hgs : g s ≠ 0 := hg0 s hsb2
  have hloc : f =ᶠ[nhds s] fun w => Pin f c R w * g w := by
   filter_upwards [isOpen_ball.mem_nhds hsb] with v hv
   exact hfg v (ball_subset_closedBall hv)
  have hPd : DifferentiableAt ℂ (Pin f c R) s := by
   have : Pin f c R = fun w => ∏ u ∈ Z, (w - u) ^ (divB f c R u).toNat := rfl
   rw [this]
   exact DifferentiableAt.fun_finsetProd fun u _ => (differentiableAt_id.sub_const u).pow _
  have hgd : DifferentiableAt ℂ g s := (hg s (ball_subset_closedBall hsb)).differentiableAt
  rw [(logDeriv_congr_nhds hloc).eq_of_nhds,
   logDeriv_mul (f := Pin f c R) (g := g) s hPs hgs hPd hgd, vnu hsZ]
 have hside1 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + z.im * I ∈ Rect := fun x hx =>
  mem_reProdIm.2 ⟨by simpa using hx, by simp [left_mem_uIcc]⟩
 have hside2 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + w.im * I ∈ Rect := fun x hx =>
  mem_reProdIm.2 ⟨by simpa using hx, by simp [right_mem_uIcc]⟩
 have hside3 : ∀ y ∈ [[z.im, w.im]], (w.re : ℂ) + y * I ∈ Rect := fun y hy =>
  mem_reProdIm.2 ⟨by simp [right_mem_uIcc], by simpa using hy⟩
 have hside4 : ∀ y ∈ [[z.im, w.im]], (z.re : ℂ) + y * I ∈ Rect := fun y hy =>
  mem_reProdIm.2 ⟨by simp [left_mem_uIcc], by simpa using hy⟩
 set F : ℂ → ℂ := fun s => (∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h s * (s - u)⁻¹)) +
  logDeriv g s * h s with hF
 have hpt : ∀ s ∈ Rect, f s ≠ 0 → logDeriv f s * h s = F s := by
  intro s hs hfs
  rw [hdec s hs hfs, add_mul, Finset.sum_mul, hF]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [div_eq_mul_inv]; ring
 obtain ⟨b1, b2, b3, b4⟩ := hbd
 rw [vmu (g := F) (fun x hx => hpt _ (hside1 x hx) (b1 x hx))
  (fun x hx => hpt _ (hside2 x hx) (b2 x hx)) (fun y hy => hpt _ (hside3 y hy) (b3 y hy))
  (fun y hy => hpt _ (hside4 y hy) (b4 y hy))]
 have hhc : ContinuousOn h Rect := hh.continuousOn.mono hsubU
 have hnot : ∀ u ∈ Z, (∀ x ∈ [[z.re, w.re]], (x : ℂ) + z.im * I ≠ u) ∧
   (∀ x ∈ [[z.re, w.re]], (x : ℂ) + w.im * I ≠ u) ∧
   (∀ y ∈ [[z.im, w.im]], (w.re : ℂ) + y * I ≠ u) ∧ (∀ y ∈ [[z.im, w.im]], (z.re : ℂ) + y * I ≠ u) := by
  intro u hu
  refine ⟨fun x hx h' => b1 x hx (h' ▸ hfu u hu), fun x hx h' => b2 x hx (h' ▸ hfu u hu),
   fun y hy h' => b3 y hy (h' ▸ hfu u hu), fun y hy h' => b4 y hy (h' ▸ hfu u hu)⟩
 have hint_u : ∀ u ∈ Z, vaK (fun s => h s * (s - u)⁻¹) z w := fun u hu =>
  vfK hhc (hnot u hu).1 (hnot u hu).2.1 (hnot u hu).2.2.1 (hnot u hu).2.2.2
 have hgdiff : DifferentiableOn ℂ (fun s => logDeriv g s * h s) Rect := by
  intro s hs
  have hga : AnalyticAt ℂ g s := hg s (ball_subset_closedBall (hRb hs))
  have hgs : g s ≠ 0 := hg0 s (hrect hs)
  have hhs : DifferentiableAt ℂ h s := hh.differentiableAt (hU.mem_nhds (hsubU hs))
  have : DifferentiableAt ℂ (logDeriv g) s := by
   have e : logDeriv g = fun s => deriv g s / g s := funext fun s => logDeriv_apply g s
   rw [e]; exact hga.deriv.differentiableAt.div hga.differentiableAt hgs
  exact (this.mul hhs).differentiableWithinAt
 have hint_g : vaK (fun s => logDeriv g s * h s) z w :=
  veD hgdiff.continuousOn
 have hint_sum : vaK (fun s => ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h s * (s - u)⁻¹)) z w := by
  have key : ∀ (φ : ℝ → ℂ) (a b : ℝ),
    (∀ u ∈ Z, IntervalIntegrable (fun t => h (φ t) * (φ t - u)⁻¹) volume a b) →
    IntervalIntegrable (fun t => ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h (φ t) * (φ t - u)⁻¹))
     volume a b := by
   intro φ a b hφ
   have := IntervalIntegrable.sum Z fun u hu => (hφ u hu).const_mul ((divB f c R u).toNat : ℂ)
   simpa [Finset.sum_fn] using this
  exact ⟨key _ _ _ fun u hu => (hint_u u hu).1, key _ _ _ fun u hu => (hint_u u hu).2.1,
   key _ _ _ fun u hu => (hint_u u hu).2.2.1, key _ _ _ fun u hu => (hint_u u hu).2.2.2⟩
 have hg0' : vaC (fun s => logDeriv g s * h s) z w = 0 := by
  exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun s => logDeriv g s * h s) z w hgdiff
 rw [hF, vjH hint_sum hint_g, hg0', add_zero,
  vkb Z _ fun u hu => (hint_u u hu).const_mul _]
 simp only [vgr]
 have hterm : ∀ u ∈ Z, ((divB f c R u).toNat : ℂ) * vaC (fun s => h s * (s - u)⁻¹) z w =
   if z.re < u.re ∧ u.re < w.re ∧ z.im < u.im ∧ u.im < w.im then
    2 * π * I * (((divB f c R u).toNat : ℂ) * h u) else 0 := by
  intro u hu
  split_ifs with hin
  ·rw [vjt hU hsubU hh hin.1 hin.2.1 hin.2.2.1 hin.2.2.2]; ring
  ·by_cases huR : u ∈ Rect
   ·exfalso
    rcases vlY huR hzw1 hzw2 with h' | h' | h' | h' | h'
    ·exact hin h'
    ·exact (hnot u hu).1 u.re (by
      rw [mem_reProdIm] at huR; exact huR.1) (by apply Complex.ext <;> simp [h'])
    ·exact (hnot u hu).2.1 u.re (by
      rw [mem_reProdIm] at huR; exact huR.1) (by apply Complex.ext <;> simp [h'])
    ·exact (hnot u hu).2.2.1 u.im (by
      rw [mem_reProdIm] at huR; exact huR.2) (by apply Complex.ext <;> simp [h'])
    ·exact (hnot u hu).2.2.2 u.im (by
      rw [mem_reProdIm] at huR; exact huR.2) (by apply Complex.ext <;> simp [h'])
   ·have hd : DifferentiableOn ℂ (fun s => h s * (s - u)⁻¹) Rect := by
     intro s hs
     have hsu : s - u ≠ 0 := sub_ne_zero.2 (fun h' => huR (h' ▸ hs))
     exact ((hh.differentiableAt (hU.mem_nhds (hsubU hs))).mul
      ((differentiableAt_id.sub_const u).inv hsu)).differentiableWithinAt
    have h0 : vaC (fun s => h s * (s - u)⁻¹) z w = 0 := by
     exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun s => h s * (s - u)⁻¹) z w hd
    rw [h0, mul_zero]
 rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
end vaa.vaz
end
section
open Complex MeasureTheory Set Filter
open Finset (range Icc)
namespace vaa.vaz
variable {q : ℕ} [NeZero q]
lemma vfP {t : ℝ} (ht : 0 < t) (s : ℂ) :
  ‖(t : ℂ) ^ (-(s + 1))‖ = t ^ (-(s.re + 1)) := by
 rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
end vaa.vaz
end
section
open Complex MeasureTheory Set Filter Asymptotics
open scoped Real Topology ArithmeticFunction.vonMangoldt Interval
namespace vaa.vaz
noncomputable def RT (T : ℝ) : ℝ := 2 * (T + 3)
end vaa.vaz
end
section
open Complex MeasureTheory Set Filter Asymptotics Metric
open scoped Real Topology ArithmeticFunction.vonMangoldt Interval
namespace vaa.vaz
noncomputable def vhQ (f : ℂ → ℂ) (T : ℝ) (u : ℂ) : ℕ :=
 (divB f 2 (RT T) u).toNat
end vaa.vaz
end
section
open Complex MeasureTheory Set Filter Asymptotics
open scoped Real Topology
namespace vaa.vaz
noncomputable def vce : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1
lemma vbm {s : ℂ} (hs : s ≠ 1) : vce s = (s - 1) * riemannZeta s :=
 Function.update_of_ne hs _ _
lemma vcu {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ vce s := by
 have : vce =ᶠ[𝓝 s] fun s => (s - 1) * riemannZeta s := by
  filter_upwards [isOpen_ne.mem_nhds hs] with t ht using vbm ht
 exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
  this
lemma veE : Differentiable ℂ vce := by
 intro s
 rcases ne_or_eq s 1 with hs | rfl
 ·exact vcu hs
 ·refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
  ·filter_upwards [self_mem_nhdsWithin] with t ht
   exact vcu ht
  ·simpa only [vce, continuousAt_update_same] using riemannZeta_residue_one
noncomputable def saw (t : ℝ) : ℂ := ((⌊t⌋₊ : ℝ) : ℂ) - t
lemma vih {t : ℝ} (ht : 0 ≤ t) : ‖saw t‖ ≤ 1 := by
 rw [saw, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
  abs_of_nonneg (by linarith [Nat.floor_le ht])]
 linarith [Nat.lt_floor_add_one t]
lemma vmf : Measurable saw := by
 unfold saw
 exact (Complex.measurable_ofReal.comp (measurable_from_nat.comp Nat.measurable_floor)).sub
  Complex.measurable_ofReal
noncomputable def vcd (s : ℂ) : ℂ := ∫ t in Ioi (1:ℝ), saw t * (t : ℂ) ^ (-(s + 1))
lemma vdf (s : ℂ) :
  AEStronglyMeasurable (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (volume.restrict (Ioi 1)) := by
 refine vmf.aestronglyMeasurable.mul ?_
 refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
 exact (Complex.continuousAt_ofReal_cpow_const t _
  (Or.inr (by have : (1:ℝ) < t := ht; positivity))).continuousWithinAt
lemma vaW {s : ℂ} (hs : 0 < s.re) :
  IntegrableOn (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
 refine ((integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul
  (1 : ℝ)).mono' (vdf s) ?_
 refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
 have ht' : (0:ℝ) < t := lt_trans one_pos ht
 rw [norm_mul, vfP ht']
 exact mul_le_mul_of_nonneg_right (vih ht'.le) (Real.rpow_nonneg ht'.le _)
lemma vkZ {s₀ : ℂ} (hs : 0 < s₀.re) :
    HasDerivAt vcd (∫ t in Ioi (1:ℝ), saw t * (t : ℂ) ^ (-(s₀ + 1)) * (-(Real.log t : ℂ))) s₀ := by
  set σ₀ := s₀.re
  have hball : ∀ s ∈ Metric.ball s₀ (σ₀ / 2), σ₀ / 2 < s.re := fun s hs' => by
    rw [Metric.mem_ball, dist_eq_norm] at hs'
    have := Complex.abs_re_le_norm (s - s₀)
    rw [Complex.sub_re] at this
    linarith [neg_abs_le (s.re - s₀.re)]
  have hbd : IntegrableOn (fun t : ℝ => (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 1))
    (F := fun s t => saw t * (t : ℂ) ^ (-(s + 1)))
    (F' := fun s t => saw t * (t : ℂ) ^ (-(s + 1)) * (-(Real.log t : ℂ))) (x₀ := s₀)
    (bound := fun t => (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1))
    (Metric.ball_mem_nhds s₀ (half_pos hs))
    (Filter.Eventually.of_forall fun s => vdf s)
    (vaW hs)
    ((vdf s₀).mul
      (Complex.measurable_ofReal.comp Real.measurable_log).neg.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s hs' => by
      have ht' : (1:ℝ) < t := ht
      have ht0 : (0:ℝ) < t := by linarith
      have hσ := hball s hs'
      rw [norm_mul, norm_mul, vfP ht0, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht'.le)]
      have hlog : Real.log t ≤ t ^ (σ₀ / 4) / (σ₀ / 4) := Real.log_le_rpow_div ht0.le (by positivity)
      have hpow : t ^ (-(s.re + 1)) ≤ t ^ (-(σ₀ / 2) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith)
      have e : t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) = (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by
        rw [mul_div_assoc', ← Real.rpow_add ht0, show -(σ₀ / 2) - 1 + σ₀ / 4 = -(σ₀ / 4) - 1 by ring]
        field_simp
      calc ‖saw t‖ * t ^ (-(s.re + 1)) * Real.log t
          ≤ (1 : ℝ) * t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) :=
            mul_le_mul (mul_le_mul (vih ht0.le) hpow (Real.rpow_nonneg ht0.le _)
              (by positivity)) hlog (Real.log_nonneg ht'.le) (by positivity)
          _ = (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by rw [mul_assoc, e]; ring))
    hbd
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s _ => by
      have ht0 : (0:ℝ) < t := lt_trans one_pos ht
      have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have h1 : HasDerivAt (fun s : ℂ => -(s + 1)) (-1) s := ((hasDerivAt_id s).add_const 1).neg
      refine ((h1.const_cpow (Or.inl ht0')).const_mul (saw t)).congr_deriv ?_
      rw [← Complex.ofReal_log ht0.le]; ring))
  exact h.2
lemma viT {s : ℂ} (hs : 1 < s.re) :
  riemannZeta s = s / (s - 1) + s * vcd s := by
 have hs0 : 0 < s.re := by linarith
 rw [← LSeries_one_eq_riemannZeta hs]
 have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
  simp
 have hsum : LSeriesSummable 1 s := by
  rw [show (1 : ℕ → ℂ) = fun _ => 1 from rfl]
  exact (LSeriesSummable_one_iff).2 hs
 rw [LSeries_eq_mul_integral _ zero_le_one hs hsum hO]
 have e1 : ∀ t : ℝ, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = ((⌊t⌋₊ : ℝ) : ℂ) := by
  intro t; simp
 simp_rw [e1]
 have hI1 : IntegrableOn (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) :=
  vaW hs0
 have hI2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
  integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
 have e2 : ∀ t ∈ Ioi (1:ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
   saw t * (t : ℂ) ^ (-(s + 1)) + (t : ℂ) ^ (-s) := by
  intro t ht
  have ht' : (0:ℝ) < t := lt_trans one_pos ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht'.ne'
  rw [saw, sub_mul, show (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) by
   rw [show -s = 1 + -(s + 1) by ring, Complex.cpow_add _ _ ht0, Complex.cpow_one]]
  ring
 rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_add hI1 hI2,
  integral_Ioi_cpow_of_lt (by simp; linarith) one_pos, Complex.ofReal_one, Complex.one_cpow]
 have hs1 : s - 1 ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; linarith
 have hs1' : -s + 1 ≠ 0 := by
  intro h; apply hs1; linear_combination -h
 rw [vcd]
 field_simp
 ring
lemma vkM {s : ℂ} (hs : 0 < s.re) : vce s = s + s * (s - 1) * vcd s := by
 set U := {s : ℂ | 0 < s.re}
 have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
 have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
 have hf : AnalyticOnNhd ℂ vce U := fun z _ => veE.analyticAt z
 have hg : AnalyticOnNhd ℂ (fun s => s + s * (s - 1) * vcd s) U := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
  exact (differentiableAt_id.add ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
   (vkZ hz).differentiableAt)).differentiableWithinAt
 have h2 : (2 : ℂ) ∈ U := by show (0:ℝ) < (2:ℂ).re; norm_num
 have hev : vce =ᶠ[nhds (2 : ℂ)] fun s => s + s * (s - 1) * vcd s := by
  have hopen : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
   (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1:ℝ) < (2:ℂ).re; norm_num)
  filter_upwards [hopen] with s hs1
  have hne : s ≠ 1 := by intro h; rw [h] at hs1; simp at hs1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hne
  rw [vbm hne, viT hs1]
  field_simp
 exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h2 hev hs
end vaa.vaz
end
section
open Complex MeasureTheory Set Filter Metric
open scoped Real Topology
namespace vaa.vaz
lemma vko {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
  logDeriv vce s = 1 / (s - 1) + logDeriv riemannZeta s := by
 have hev : vce =ᶠ[𝓝 s] fun s => (s - 1) * riemannZeta s := by
  filter_upwards [isOpen_ne.mem_nhds hs] with t ht using vbm ht
 have hd : deriv vce s = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
  rw [hev.deriv_eq]
  exact ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs).hasDerivAt |>.deriv
 have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
 rw [logDeriv_apply, logDeriv_apply, hd, vbm hs]
 field_simp
end vaa.vaz
end
section
open Complex MeasureTheory Set Filter
open scoped Real
namespace vaa.vaz
lemma vdK {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c u : ℂ} {R r : ℝ}
  (hu : u ∈ vbM f c R r) : f u = 0 := by
 by_contra hfu
 apply (vfo hu).2
 by_cases hcR : u ∈ Metric.closedBall c R
 ·rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
   (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c R)) hcR,
   (hf.analyticAt u).analyticOrderAt_eq_zero.2 hfu]
  simp
 ·exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hcR
end vaa.vaz
end
section
open Complex MeasureTheory Set Filter
open scoped Real Topology
namespace vaa.vaz
noncomputable def xiF (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1
lemma vax : Differentiable ℂ xiF := by
 unfold xiF
 exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1
lemma vie (s : ℂ) : xiF (1 - s) = xiF s := by
 unfold xiF
 rw [completedRiemannZeta₀_one_sub]; ring
lemma vhq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) : xiF s = s * Gammaℝ s * vce s := by
 have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
 have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
 rw [vbm hs1, riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq, xiF]
 have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
 have h2 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
 field_simp
 ring
lemma vnY : xiF 1 = 1 := by simp [xiF]
lemma vow : xiF 0 = 1 := by simp [xiF]
lemma vaJ {s : ℂ} (hs : 1 ≤ s.re) : xiF s ≠ 0 := by
 rcases eq_or_ne s 1 with rfl | hs1
 ·rw [vnY]; exact one_ne_zero
 rw [vhq (by linarith) hs1, vbm hs1]
 have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
 exact mul_ne_zero (mul_ne_zero hs0 (Gammaℝ_ne_zero_of_re_pos (by linarith)))
  (mul_ne_zero (sub_ne_zero.2 hs1) (riemannZeta_ne_zero_of_one_le_re hs))
lemma vbY {s : ℂ} (hs : s.re ≤ 0) : xiF s ≠ 0 := by
 rw [← vie]
 exact vaJ (by simp; linarith)
lemma vhS {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : xiF s = 0 ↔ riemannZeta s = 0 := by
 have hs1 : s ≠ 1 := by intro h; rw [h] at h1; simp at h1
 have hs0 : s ≠ 0 := by intro h; rw [h] at h0; simp at h0
 rw [vhq h0 hs1, vbm hs1]
 simp [hs0, Gammaℝ_ne_zero_of_re_pos h0, sub_ne_zero.2 hs1]
lemma logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
  logDeriv Gammaℝ s = -(1 / 2) * Complex.log π + 1 / 2 * Complex.digamma (s / 2) := by
 have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
 have hm : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith
 have hd1 : HasDerivAt (fun w : ℂ => (π : ℂ) ^ (-w / 2)) ((π : ℂ) ^ (-s / 2) * Complex.log π * (-1 / 2)) s := by
  have : HasDerivAt (fun w : ℂ => -w / 2) (-1 / 2) s := by
   simpa using ((hasDerivAt_id s).neg).div_const 2
  exact this.const_cpow (Or.inl hpi)
 have hd2 : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) s := by
  simpa using (hasDerivAt_id s).div_const 2
 have hp0 : (π : ℂ) ^ (-s / 2) ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]; tauto
 have hG0 : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hm
 have e : Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) := by
  ext w; rw [Gammaℝ]
 rw [e, logDeriv_mul (f := fun w : ℂ => (π : ℂ) ^ (-w / 2)) (g := fun w => Complex.Gamma (w / 2)) s
  hp0 hG0 hd1.differentiableAt (differentiableAt_Gamma _ hm |>.comp s hd2.differentiableAt),
  hd2.logDeriv_Gamma hm, logDeriv_apply, hd1.deriv]
 field_simp
lemma vnk {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (hξ : xiF s ≠ 0) :
  logDeriv xiF s = 1 / s + (-(1 / 2) * Complex.log π + 1 / 2 * Complex.digamma (s / 2)) +
   logDeriv vce s := by
 have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
 have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
 have hz : vce s ≠ 0 := by
  intro h; apply hξ; rw [vhq hs hs1, h, mul_zero]
 have hloc : xiF =ᶠ[𝓝 s] fun w => w * Gammaℝ w * vce w := by
  have hU : {w : ℂ | 0 < w.re ∧ w ≠ 1} ∈ 𝓝 s :=
   ((isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).inter
    (isOpen_ne (x := (1 : ℂ)))).mem_nhds (show s ∈ {b : ℂ | 0 < b.re} ∩ {y : ℂ | y ≠ 1} from ⟨hs, hs1⟩)
  filter_upwards [hU] with w hw using vhq hw.1 hw.2
 have hm : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith
 have hGd : DifferentiableAt ℂ Gammaℝ s := by
  have e : Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) := by
   ext w; rw [Gammaℝ]
  rw [e]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi)).mul ?_
  exact (differentiableAt_Gamma _ hm).comp s (by fun_prop)
 rw [(logDeriv_congr_nhds hloc).eq_of_nhds,
  logDeriv_mul (f := fun w => w * Gammaℝ w) (g := vce) s (mul_ne_zero hs0 hG) hz
   (differentiableAt_id.mul hGd) (veE s),
  logDeriv_mul (f := fun w : ℂ => w) (g := Gammaℝ) s hs0 hG differentiableAt_id hGd,
  logDeriv_id', logDeriv_Gammaℝ hs]
end vaa.vaz
end
section
open Complex Set Metric Filter
open scoped Real Interval Topology ArithmeticFunction.vonMangoldt
namespace vaa.vaz
lemma vkC (w : ℂ) : deriv xiF (1 - w) = -deriv xiF w := by
 have h1 : HasDerivAt (fun s => xiF (1 - s)) (deriv xiF (1 - w) * (-1)) w := by
  have h3 : HasDerivAt (fun s : ℂ => 1 - s) (-1) w := by simpa using (hasDerivAt_id w).const_sub 1
  exact ((vax _).hasDerivAt).comp w h3
 have e : (fun s => xiF (1 - s)) = xiF := funext vie
 rw [e] at h1
 have := h1.unique (vax w).hasDerivAt
 linear_combination -this
lemma viI (w : ℂ) : logDeriv xiF (1 - w) = -logDeriv xiF w := by
 rw [logDeriv_apply, logDeriv_apply, vkC, vie]; ring
lemma vdb {u : ℂ} (hu : xiF u ≠ 0) : ContinuousAt (logDeriv xiF) u := by
 have h1 : ContinuousAt (deriv xiF) u := (vax.analyticAt u).deriv.continuousAt
 have h2 : ContinuousAt xiF u := vax.continuous.continuousAt
 exact h1.div h2 hu
lemma vnv (s : ℂ) : xiF (starRingEnd ℂ s) = starRingEnd ℂ (xiF s) := by
 rcases eq_or_ne s 0 with rfl | h0
 ·simp [vow]
 rcases eq_or_ne s 1 with rfl | h1
 ·simp [vnY]
 have h0' : starRingEnd ℂ s ≠ 0 := by simpa using h0
 have h1' : starRingEnd ℂ s ≠ 1 := by
  intro h; apply h1; simpa using congrArg (starRingEnd ℂ) h
 have e : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → xiF w = w * (w - 1) * (completedRiemannZeta w + 1 / w + 1 / (1 - w)) + 1 := by
  intro w _ _
  rw [completedRiemannZeta_eq]; unfold xiF; ring
 rw [e _ h0' h1', e _ h0 h1, completedRiemannZeta_conj]
 simp [map_add, map_mul, map_sub, map_div₀, map_one]
lemma vgk (s : ℂ) : logDeriv xiF (starRingEnd ℂ s) = starRingEnd ℂ (logDeriv xiF s) := by
 have hf : (starRingEnd ℂ ∘ xiF ∘ starRingEnd ℂ) = xiF := by
  funext w; simp [Function.comp, vnv]
 have hd := deriv_conj_conj (f := xiF)
 rw [hf] at hd
 have h2 : deriv xiF (starRingEnd ℂ s) = starRingEnd ℂ (deriv xiF s) := by
  rw [congrFun hd (starRingEnd ℂ s)]; simp [Function.comp]
 rw [logDeriv_apply, logDeriv_apply, h2, vnv, map_div₀]
end vaa.vaz
end
section
open Complex MeasureTheory Set
open scoped Real Topology Interval
namespace vaa.vab.vae
open vaa.vaz
noncomputable def vck (T : ℝ) : ℝ :=
 (∫ t in (0 : ℝ)..(T / 2), (Complex.digamma (1 / 4 + t * I)).re) -
  T / 2 * Real.log Real.pi
noncomputable def vcx (f : ℂ → ℂ) (a T : ℝ) : ℝ :=
 (∫ t in (0 : ℝ)..T, (logDeriv f ((a : ℂ) + t * I)).re) -
  ∫ σ in (1 / 2 : ℝ)..a, (logDeriv f ((σ : ℂ) + T * I)).im
noncomputable def vbV (T : ℝ) : ℝ := vcx riemannZeta (5 / 4) T
noncomputable def vhh (T : ℝ) : ℝ := vcx xiF (5 / 4) T
def vah (T : ℝ) : Prop :=
 ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T
noncomputable def vaH (T : ℝ) : Finset ℂ :=
 (vbM xiF 2 (RT T) (RT T / 2)).filter (fun ρ => 0 < ρ.im ∧ ρ.im < T)
noncomputable def N (T : ℝ) : ℕ :=
 ∑ ρ ∈ vaH T, vhQ xiF T ρ
end vaa.vab.vae
end
section
open Complex MeasureTheory Set Filter
open scoped Real Topology
namespace vaa.vab.vae
open vaa.vaz
lemma vlg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
  x ≤ (vce (x : ℂ)).re := by
 have hs : 0 < (x : ℂ).re := hx0
 rw [vkM hs]
 have hI : (vcd (x : ℂ)).re ≤ 0 := by
  unfold vcd
  have hint := vaW hs
  rw [show (∫ t in Ioi (1 : ℝ), saw t * (t : ℂ) ^ (-((x : ℂ) + 1))).re =
    RCLike.re (∫ t in Ioi (1 : ℝ), saw t * (t : ℂ) ^ (-((x : ℂ) + 1))) from rfl,
   ← integral_re hint]
  refine setIntegral_nonpos measurableSet_Ioi fun t (ht : 1 < t) => ?_
  have he : (t : ℂ) ^ (-((x : ℂ) + 1)) = ((t ^ (-(x + 1)) : ℝ) : ℂ) := by
   rw [Complex.ofReal_cpow (by linarith)]
   push_cast
   rfl
  rw [show RCLike.re (saw t * (t : ℂ) ^ (-((x : ℂ) + 1))) =
    (saw t * (t : ℂ) ^ (-((x : ℂ) + 1))).re from rfl,
   he, saw, Complex.re_mul_ofReal]
  simp only [Complex.sub_re, Complex.ofReal_re]
  have hfloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hp : 0 < t ^ (-(x + 1)) := Real.rpow_pos_of_pos (by linarith) _
  nlinarith
 simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, one_re, one_im,
  sub_zero, sub_self, mul_zero, zero_mul, sub_zero, add_zero]
 have hc : x * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0.le (by linarith)
 nlinarith [mul_nonneg_of_nonpos_of_nonpos hc hI]
lemma vlk (x : ℝ) : xiF (x : ℂ) ≠ 0 := by
 by_cases hx0 : x ≤ 0
 ·exact vbY hx0
 by_cases hx1 : 1 ≤ x
 ·exact vaJ hx1
 have hx0' : 0 < x := lt_of_not_ge hx0
 have hx1' : x < 1 := lt_of_not_ge hx1
 have hxne1 : (x : ℂ) ≠ 1 := by exact_mod_cast (ne_of_lt hx1')
 rw [vhq hx0' hxne1]
 apply mul_ne_zero (mul_ne_zero (by exact_mod_cast hx0'.ne')
  (Gammaℝ_ne_zero_of_re_pos hx0'))
 intro hz
 have hh := vlg hx0' hx1'
 rw [hz] at hh
 simp only [zero_re] at hh
 linarith
lemma vbR {ρ : ℂ} (hρ : xiF ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
 constructor
 ·by_contra h
  exact vbY (not_lt.mp h) hρ
 ·by_contra h
  exact vaJ (not_lt.mp h) hρ
lemma vdc {T : ℝ} (hg : vah T)
  {s : ℂ} (hs : s.im = T) : xiF s ≠ 0 := by
 intro hz
 have hstrip := vbR hz
 exact hg s ((vhS hstrip.1 hstrip.2).mp hz) hs
end vaa.vab.vae
end
section
open Complex MeasureTheory Set Filter Metric
open scoped Real Topology Interval
namespace vaa.vab.vae
open vaa.vaz
noncomputable def vaX : ℂ := -1 / 4
noncomputable def vaZ (T : ℝ) : ℂ := 5 / 4 + T * I
@[simp] theorem vdt : vaX.re = -1 / 4 := by norm_num [vaX]
@[simp] theorem vdr : vaX.im = 0 := by norm_num [vaX]
@[simp] theorem vds (T : ℝ) : (vaZ T).re = 5 / 4 := by simp [vaZ]
@[simp] theorem vdp (T : ℝ) : (vaZ T).im = T := by simp [vaZ]
lemma vgC (ρ : ℂ) : analyticOrderAt xiF ρ ≠ ⊤ := by
 have h2 : xiF 2 ≠ 0 := vaJ (by norm_num)
 have hc : analyticOrderAt xiF 2 ≠ ⊤ := by
  rw [(vax.analyticAt 2).analyticOrderAt_eq_zero.mpr h2]
  simp
 exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
  (fun z _ => vax.analyticAt z : AnalyticOnNhd ℂ xiF univ)
  isPreconnected_univ (mem_univ 2) (mem_univ ρ) hc
lemma veg {T : ℝ} (hT : 0 < T) {ρ : ℂ} :
  ρ ∈ vaH T ↔ xiF ρ = 0 ∧ 0 < ρ.im ∧ ρ.im < T := by
 classical
 constructor
 ·intro h
  obtain ⟨hz, him0, himT⟩ := Finset.mem_filter.mp h
  exact ⟨vdK vax hz, him0, himT⟩
 ·rintro ⟨hz, him0, himT⟩
  have hre := vbR hz
  have hnorm : ‖ρ - 2‖ < RT T / 2 := by
   refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
   simp only [sub_re, sub_im]
   norm_num only [re_ofNat, im_ofNat, sub_zero]
   rw [abs_of_neg (by linarith : ρ.re - 2 < 0), abs_of_pos him0]
   unfold RT
   linarith
  have hρR : ρ ∈ closedBall (2 : ℂ) (RT T) := by
   rw [mem_closedBall, dist_eq_norm]
   unfold RT at *
   linarith
  have han : AnalyticOnNhd ℂ xiF (closedBall 2 (RT T)) :=
   fun z _ => vax.analyticAt z
  have hdiv : divB xiF 2 (RT T) ρ ≠ 0 := by
   rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply han hρR]
   have horder : analyticOrderAt xiF ρ ≠ 0 := by
    rw [Ne, (vax.analyticAt ρ).analyticOrderAt_eq_zero]
    exact not_not.mpr hz
   have hfinite := vgC ρ
   cases ho : analyticOrderAt xiF ρ with
   | top => exact absurd ho hfinite
   | coe n => simpa [ho] using horder
  rw [vaH, Finset.mem_filter, vbM, Finset.mem_filter,
   Set.Finite.mem_toFinset, Function.mem_support]
  exact ⟨⟨hdiv, hnorm⟩, him0, himT⟩
lemma vdv {T : ℝ} (hT : 0 < T) {ρ : ℂ}
  (hρ : ρ ∈ vaH T) :
  vhQ xiF T ρ = (analyticOrderAt xiF ρ).toNat := by
 have hz := (Finset.mem_filter.mp hρ).1
 have hnorm := (vfo hz).1
 have hρR : ρ ∈ closedBall (2 : ℂ) (RT T) := by
  rw [mem_closedBall, dist_eq_norm]
  unfold RT at *
  linarith
 rw [vhQ, divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
  (fun z _ => vax.analyticAt z : AnalyticOnNhd ℂ xiF (closedBall 2 (RT T))) hρR]
 cases ho : analyticOrderAt xiF ρ <;> simp
lemma vij {T : ℝ} (hT : 0 < T) :
  N T = ∑ ρ ∈ vaH T, (analyticOrderAt xiF ρ).toNat := by
 unfold N
 exact Finset.sum_congr rfl (fun ρ hρ => vdv hT hρ)
lemma vdL {T : ℝ} (hT : 0 < T) :
  (vbM xiF 2 (RT T) (RT T / 2)).filter
   (fun ρ => vaX.re < ρ.re ∧ ρ.re < (vaZ T).re ∧
    vaX.im < ρ.im ∧ ρ.im < (vaZ T).im) = vaH T := by
 classical
 apply Finset.ext
 intro ρ
 simp only [Finset.mem_filter, vdt, vdr, vds,
  vdp, vaH]
 constructor
 ·rintro ⟨hz, _, _, h0, hT⟩
  exact ⟨hz, h0, hT⟩
 ·rintro ⟨hz, h0, hT⟩
  have hre := vbR (vdK vax hz)
  exact ⟨hz, by linarith [hre.1], by linarith [hre.2], h0, hT⟩
lemma vkw {T : ℝ} (hg : vah T) :
  vfj xiF vaX (vaZ T) := by
 unfold vfj
 simp only [vdt, vdr, vds, vdp,
  ofReal_zero, zero_mul, add_zero]
 refine ⟨fun x _ => vlk x, ?_, ?_, ?_⟩
 ·intro x _
  exact vdc hg (by simp)
 ·intro y _
  exact vaJ (by norm_num)
 ·intro y _
  exact vbY (by norm_num)
lemma vgZ {T : ℝ} (hT : 0 < T) (hg : vah T) :
  vaC (logDeriv xiF) vaX (vaZ T) =
   2 * Real.pi * I * (N T : ℂ) := by
 have hR : 0 < RT T := by unfold RT; linarith
 have hrect : [[vaX.re, (vaZ T).re]] ×ℂ
   [[vaX.im, (vaZ T).im]] ⊆ ball 2 (RT T / 2) := by
  intro s hs
  rw [mem_reProdIm, vdt, vdr, vds, vdp,
   Set.uIcc_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 5 / 4),
   Set.uIcc_of_le hT.le] at hs
  rw [mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  simp only [sub_re, sub_im]
  norm_num only [re_ofNat, im_ofNat, sub_zero]
  rw [abs_of_neg (by linarith [hs.1.2] : s.re - 2 < 0), abs_of_nonneg hs.2.1]
  unfold RT
  linarith [hs.1.1, hs.2.2]
 have hh := viV vax hR
  (vaJ (by norm_num : 1 ≤ (2 : ℂ).re))
  (by norm_num : vaX.re < (vaZ T).re)
  (by simpa using hT : vaX.im < (vaZ T).im)
  hrect (vkw hg) isOpen_univ (subset_univ _)
  (differentiableOn_const (c := (1 : ℂ)))
 simp only [mul_one] at hh
 rw [vdL hT] at hh
 simpa only [N, Nat.cast_sum, vhQ] using hh
end vaa.vab.vae
end
section
open Complex MeasureTheory Set Filter
open scoped Real Topology Interval ComplexConjugate
namespace vaa.vab.vae
open vaa.vaz
lemma ves :
  Continuous (fun t : ℝ => logDeriv xiF ((5 / 4 : ℂ) + t * I)) := by
 rw [continuous_iff_continuousAt]
 intro t
 apply ContinuousAt.comp (f := fun t : ℝ => (5 / 4 : ℂ) + t * I)
 ·exact vdb (vaJ (by norm_num))
 ·fun_prop
lemma vdP {T : ℝ} (hg : vah T) :
  Continuous (fun σ : ℝ => logDeriv xiF ((σ : ℂ) + T * I)) := by
 rw [continuous_iff_continuousAt]
 intro σ
 apply ContinuousAt.comp (f := fun σ : ℝ => (σ : ℂ) + T * I)
 ·exact vdb (vdc hg (by simp))
 ·fun_prop
private lemma veU (σ T : ℝ) :
  logDeriv xiF (((1 - σ : ℝ) : ℂ) + T * I) =
   -conj (logDeriv xiF ((σ : ℂ) + T * I)) := by
 have he : (((1 - σ : ℝ) : ℂ) + T * I) = 1 - conj ((σ : ℂ) + T * I) := by
  apply Complex.ext <;> simp
 rw [he, viI, vgk]
lemma vfl {T : ℝ} (hg : vah T) :
  (vaC (logDeriv xiF) vaX (vaZ T)).im = 2 * vhh T := by
 set F := logDeriv xiF
 set A : ℂ := ∫ σ in (1 / 2 : ℝ)..(5 / 4), F ((σ : ℂ) + T * I)
 set B : ℂ := ∫ t in (0 : ℝ)..T, F ((5 / 4 : ℂ) + t * I)
 have ht : ∀ a b : ℝ, IntervalIntegrable
   (fun σ : ℝ => F ((σ : ℂ) + T * I)) volume a b :=
  (vdP hg).intervalIntegrable
 have hv := ves.intervalIntegrable (μ := volume) (0 : ℝ) T
 have hbottom : (∫ x in (-1 / 4 : ℝ)..(5 / 4), F (x : ℂ)).im = 0 := by
  have hc : conj (∫ x in (-1 / 4 : ℝ)..(5 / 4), F (x : ℂ)) =
    ∫ x in (-1 / 4 : ℝ)..(5 / 4), F (x : ℂ) := by
   rw [← intervalIntegral.intervalIntegral_conj]
   apply intervalIntegral.integral_congr
   intro x _
   exact (vgk (x : ℂ)).symm.trans (by simp [F])
  have hh := congrArg Complex.im hc
  simp only [conj_im] at hh
  linarith
 have hleft : (∫ t in (0 : ℝ)..T, F ((-1 / 4 : ℂ) + t * I)) = -conj B := by
  rw [← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  simpa only [show (1 : ℝ) - 5 / 4 = -1 / 4 by norm_num, ofReal_div,
   ofReal_neg, ofReal_one, ofReal_ofNat] using veU (5 / 4) t
 have htopLeft : (∫ σ in (-1 / 4 : ℝ)..(1 / 2), F ((σ : ℂ) + T * I)) =
   -conj A := by
  have hs := intervalIntegral.integral_comp_sub_left
   (a := (1 / 2 : ℝ)) (b := 5 / 4)
   (fun σ : ℝ => F ((σ : ℂ) + T * I)) 1
  rw [show (1 : ℝ) - 5 / 4 = -1 / 4 by norm_num,
   show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hs
  rw [← hs, ← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro σ _
  exact veU σ T
 have htop : (∫ σ in (-1 / 4 : ℝ)..(5 / 4), F ((σ : ℂ) + T * I)) =
   A - conj A := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (ht (-1 / 4) (1 / 2))
   (ht (1 / 2) (5 / 4)), htopLeft]
  change -conj A + A = A - conj A
  ring
 have hAim : A.im = ∫ σ in (1 / 2 : ℝ)..(5 / 4),
   (F ((σ : ℂ) + T * I)).im := by
  exact (Complex.imCLM.intervalIntegral_comp_comm (ht (1 / 2) (5 / 4))).symm
 have hBre : B.re = ∫ t in (0 : ℝ)..T, (F ((5 / 4 : ℂ) + t * I)).re := by
  exact (Complex.reCLM.intervalIntegral_comp_comm hv).symm
 unfold vaC
 simp only [vdt, vdr, vds, vdp,
  ofReal_zero, zero_mul, add_zero, smul_eq_mul,
  ofReal_div, ofReal_neg, ofReal_one, ofReal_ofNat]
 change ((∫ x in (-1 / 4 : ℝ)..(5 / 4), F (x : ℂ)) -
   (∫ x in (-1 / 4 : ℝ)..(5 / 4), F ((x : ℂ) + T * I)) +
   I * B - I * (∫ t in (0 : ℝ)..T, F ((-1 / 4 : ℂ) + t * I))).im = _
 rw [htop, hleft]
 simp only [sub_im, add_im, I_mul_im, neg_re, conj_re, conj_im, hbottom]
 unfold vhh vcx
 norm_num only [ofReal_div, ofReal_ofNat]
 rw [← hBre, ← hAim]
 ring
lemma viL {T : ℝ} (hT : 0 < T) (hg : vah T) :
  Real.pi * (N T : ℝ) = vhh T := by
 have hr := congrArg Complex.im (vgZ hT hg)
 rw [vfl hg] at hr
 simp only [mul_im, mul_re, ofReal_re, ofReal_im, natCast_re, natCast_im,
  I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add] at hr
 norm_num at hr
 linarith
end vaa.vab.vae
end
section
open Complex MeasureTheory Set Filter
open scoped Real Topology Interval
namespace vaa.vab.vae
open vaa.vaz
lemma vhu {ρ : ℂ} (him : ρ.im ≠ 0)
  (hz : riemannZeta ρ = 0) : xiF ρ = 0 := by
 have hρ0 : ρ ≠ 0 := by intro h; apply him; simp [h]
 have hρ1 : ρ ≠ 1 := by intro h; apply him; simp [h]
 have hG : Gammaℝ ρ ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Gammaℝ_eq_zero_iff.mp h
  apply him
  rw [hm]
  simp
 have hΛ : completedRiemannZeta ρ = 0 := by
  rw [riemannZeta_def_of_ne_zero hρ0] at hz
  exact (div_eq_zero_iff.mp hz).resolve_right hG
 have he : completedRiemannZeta₀ ρ = completedRiemannZeta ρ +
   1 / ρ + 1 / (1 - ρ) := by
  rw [completedRiemannZeta_eq]
  ring
 rw [xiF, he, hΛ]
 have h1 : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
 field_simp
 ring
lemma vbo {T : ℝ} (hT : 0 < T) {ρ : ℂ} :
  ρ ∈ vaH T ↔ riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im < T := by
 rw [veg hT]
 constructor
 ·rintro ⟨hz, h0, hT⟩
  have hre := vbR hz
  exact ⟨(vhS hre.1 hre.2).mp hz, h0, hT⟩
 ·rintro ⟨hz, h0, hT⟩
  exact ⟨vhu h0.ne' hz, h0, hT⟩
lemma vfZ {ρ : ℂ} (hρ : xiF ρ = 0) :
  analyticOrderAt xiF ρ = analyticOrderAt riemannZeta ρ := by
 have hre := vbR hρ
 have hρ0 : ρ ≠ 0 := by intro h; simp [h] at hre
 have hρ1 : ρ ≠ 1 := by intro h; simp [h] at hre
 have hloc : xiF =ᶠ[𝓝 ρ] fun s => (s * Gammaℝ s * (s - 1)) * riemannZeta s := by
  have hu : {s : ℂ | 0 < s.re ∧ s ≠ 1} ∈ 𝓝 ρ :=
   ((isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).inter
    (isOpen_ne (x := (1 : ℂ)))).mem_nhds
    (show ρ ∈ {b : ℂ | 0 < b.re} ∩ {y : ℂ | y ≠ 1} from ⟨hre.1, hρ1⟩)
  filter_upwards [hu] with s hs
  rw [vhq hs.1 hs.2, vbm hs.2]
  ring
 have hGamma : AnalyticAt ℂ Gammaℝ ρ := by
  apply DifferentiableOn.analyticOnNhd (s := {s : ℂ | 0 < s.re}) _
   (isOpen_lt continuous_const Complex.continuous_re) ρ hre.1
  intro s hs
  change 0 < s.re at hs
  have hm : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
   intro m h
   have hr := congrArg Complex.re h
   simp at hr
   have hn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
   linarith
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd : DifferentiableAt ℂ
    (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)) s :=
   (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi)).mul
    ((Complex.differentiableAt_Gamma _ hm).comp s (differentiableAt_id.div_const 2))
  exact hd.differentiableWithinAt
 have he : AnalyticAt ℂ (fun s : ℂ => s * Gammaℝ s * (s - 1)) ρ :=
  (analyticAt_id.mul hGamma).mul (analyticAt_id.sub analyticAt_const)
 have hen : ρ * Gammaℝ ρ * (ρ - 1) ≠ 0 :=
  mul_ne_zero (mul_ne_zero hρ0 (Gammaℝ_ne_zero_of_re_pos hre.1)) (sub_ne_zero.mpr hρ1)
 rw [analyticOrderAt_congr hloc,
  show (fun s : ℂ => (s * Gammaℝ s * (s - 1)) * riemannZeta s) =
   (fun s : ℂ => s * Gammaℝ s * (s - 1)) * riemannZeta from rfl,
  analyticOrderAt_mul he (analyticOn_riemannZeta ρ hρ1),
  he.analyticOrderAt_eq_zero.mpr hen, zero_add]
lemma vgM {T : ℝ} (hT : 0 < T) :
  N T = ∑ ρ ∈ vaH T, (analyticOrderAt riemannZeta ρ).toNat := by
 rw [vij hT]
 apply Finset.sum_congr rfl
 intro ρ hρ
 rw [vfZ ((veg hT).mp hρ).1]
end vaa.vab.vae
end
section
open Complex MeasureTheory Set
open scoped Real Topology Interval
namespace vaa.vab.vae
noncomputable def vaM (s : ℂ) : ℂ := 1 / s + 1 / (s - 1)
lemma vdk {b : ℝ} (hb : 0 < b) (T : ℝ) :
  (∫ t in (0 : ℝ)..T, (1 / ((b : ℂ) + t * I)).re) = Real.arctan (T / b) := by
 have hpt (t : ℝ) : (1 / ((b : ℂ) + t * I)).re = b / (b ^ 2 + t ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp [-Complex.ofReal_arctan]
  ring_nf
 simp_rw [hpt]
 have hd : ∀ t ∈ [[(0 : ℝ), T]], HasDerivAt (fun t : ℝ => Real.arctan (t / b))
   (b / (b ^ 2 + t ^ 2)) t := by
  intro t _
  have hh := (Real.hasDerivAt_arctan (t / b)).comp t ((hasDerivAt_id t).div_const b)
  change HasDerivAt (fun u : ℝ => Real.arctan (u / b))
   ((1 / (1 + (t / b) ^ 2)) * (1 / b)) t at hh
  apply hh.congr_deriv
  field_simp <;> ring
 have hc : Continuous (fun t : ℝ => b / (b ^ 2 + t ^ 2)) :=
  continuous_const.div (g := fun t : ℝ => b ^ 2 + t ^ 2) (by fun_prop) (fun _ => by positivity)
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
 simp [-Complex.ofReal_arctan]
lemma vgD {a : ℝ} (ha : 1 < a) (T : ℝ) :
  (∫ t in (0 : ℝ)..T, (vaM ((a : ℂ) + t * I)).re) =
   Real.arctan (T / a) + Real.arctan (T / (a - 1)) := by
 have he (t : ℝ) : ((a : ℂ) + t * I) - 1 = ((a - 1 : ℝ) : ℂ) + t * I := by
  push_cast
  ring
 have hc (b : ℝ) (hb : 0 < b) : Continuous (fun t : ℝ => (1 / ((b : ℂ) + t * I)).re) := by
  apply Complex.continuous_re.comp
  apply continuous_const.div (g := fun t : ℝ => (b : ℂ) + t * I) (by fun_prop)
  intro t h
  have hr := congrArg Complex.re h
  simp [-Complex.ofReal_arctan] at hr
  linarith
 simp only [vaM, add_im, add_re, he]
 rw [intervalIntegral.integral_add ((hc a (by linarith)).intervalIntegrable _ _)
  ((hc (a - 1) (by linarith)).intervalIntegrable _ _),
  vdk (by linarith), vdk (by linarith)]
lemma vfx {T : ℝ} (hT : 0 < T) (a : ℝ) :
  (∫ σ in (1 / 2 : ℝ)..a, (vaM ((σ : ℂ) + T * I)).im) =
   -(Real.arctan (a / T) + Real.arctan ((a - 1) / T)) := by
 have hpt (σ : ℝ) : (vaM ((σ : ℂ) + T * I)).im =
   -(T / (σ ^ 2 + T ^ 2)) - T / ((σ - 1) ^ 2 + T ^ 2) := by
  rw [vaM, add_im, one_div, one_div, inv_im, inv_im, normSq_apply, normSq_apply]
  simp [-Complex.ofReal_arctan]
  ring_nf
 simp_rw [hpt]
 have hd : ∀ σ ∈ [[(1 / 2 : ℝ), a]],
   HasDerivAt (fun u : ℝ => -Real.arctan (u / T) - Real.arctan ((u - 1) / T))
    (-(T / (σ ^ 2 + T ^ 2)) - T / ((σ - 1) ^ 2 + T ^ 2)) σ := by
  intro σ _
  have h1 := (Real.hasDerivAt_arctan (σ / T)).comp σ ((hasDerivAt_id σ).div_const T)
  have h2 := (Real.hasDerivAt_arctan ((σ - 1) / T)).comp σ
   (((hasDerivAt_id σ).sub_const 1).div_const T)
  have hh : HasDerivAt (fun u : ℝ => -Real.arctan (u / T) - Real.arctan ((u - 1) / T))
    (-(1 / (1 + (σ / T) ^ 2) * (1 / T)) -
     (1 / (1 + ((σ - 1) / T) ^ 2) * (1 / T))) σ := h1.neg.sub h2
  apply hh.congr_deriv
  field_simp
  ring
 have hc : Continuous (fun σ : ℝ => -(T / (σ ^ 2 + T ^ 2)) -
   T / ((σ - 1) ^ 2 + T ^ 2)) := by
  have c1 : Continuous (fun σ : ℝ => T / (σ ^ 2 + T ^ 2)) :=
   continuous_const.div (g := fun σ : ℝ => σ ^ 2 + T ^ 2) (by fun_prop) (fun _ => by positivity)
  have c2 : Continuous (fun σ : ℝ => T / ((σ - 1) ^ 2 + T ^ 2)) :=
   continuous_const.div (g := fun σ : ℝ => (σ - 1) ^ 2 + T ^ 2) (by fun_prop)
    (fun _ => by positivity)
  exact c1.neg.sub c2
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
 rw [show ((1 : ℝ) / 2 - 1) / T = -((1 / 2) / T) by ring, Real.arctan_neg]
 ring
lemma vmo {a T : ℝ} (ha : 1 < a) (hT : 0 < T) :
  (∫ t in (0 : ℝ)..T, (vaM ((a : ℂ) + t * I)).re) -
   (∫ σ in (1 / 2 : ℝ)..a, (vaM ((σ : ℂ) + T * I)).im) = Real.pi := by
 rw [vgD ha, vfx hT]
 have h1 := Real.arctan_inv_of_pos (show 0 < T / a by positivity)
 have h2 := Real.arctan_inv_of_pos (show 0 < T / (a - 1) by positivity)
 rw [inv_div] at h1 h2
 linarith
end vaa.vab.vae
end
section
open Complex Real MeasureTheory intervalIntegral
open scoped Topology Interval
namespace vaa.vab.vam
noncomputable def vbp (T : ℝ) : ℝ :=
 ∫ t in (0 : ℝ)..(T / 2), (Complex.digamma (1 / 4 + t * Complex.I)).re
lemma vby {z : ℂ} (hz : 0 < z.re) :
  DifferentiableAt ℂ Complex.digamma z :=
 (vac.veo z hz).differentiableAt
lemma vig {x : ℝ} (hx : 0 < x) :
  (Complex.digamma (x : ℂ)).im = 0 := by
 rw [vac.vdo hx]
 rfl
lemma vcg {a : ℝ} (ha : 0 < a) :
  Continuous (fun t : ℝ ↦ Complex.digamma (((a : ℂ) + t * I) / 2)) := by
 rw [continuous_iff_continuousAt]
 intro t
 have hp : 0 < (((a : ℂ) + t * I) / 2).re := by
  simp [Complex.div_ofNat_re]
  positivity
 exact ContinuousAt.comp (g := Complex.digamma)
  (f := fun t : ℝ ↦ ((a : ℂ) + t * I) / 2) (x := t)
  (vby hp).continuousAt (by fun_prop)
lemma vbx (T : ℝ) :
  ContinuousOn (fun a : ℝ ↦ Complex.digamma (((a : ℂ) + T * I) / 2))
   (Set.Ioi 0) := by
 intro a ha
 change 0 < a at ha
 have hp : 0 < (((a : ℂ) + T * I) / 2).re := by
  simpa [Complex.div_ofNat_re] using div_pos ha (by norm_num : (0 : ℝ) < 2)
 exact (ContinuousAt.comp (g := Complex.digamma)
  (f := fun a : ℝ ↦ ((a : ℂ) + T * I) / 2) (x := a)
  (vby hp).continuousAt (by fun_prop)).continuousWithinAt
private lemma integral_im {f : ℝ → ℂ} {a b : ℝ}
  (hf : IntervalIntegrable f volume a b) :
  (∫ t in a..b, f t).im = ∫ t in a..b, (f t).im := by
 exact (Complex.imCLM.intervalIntegral_comp_comm hf).symm
private lemma integral_re {f : ℝ → ℂ} {a b : ℝ}
  (hf : IntervalIntegrable f volume a b) :
  (∫ t in a..b, f t).re = ∫ t in a..b, (f t).re := by
 exact (Complex.reCLM.intervalIntegral_comp_comm hf).symm
lemma vkt {a : ℝ} (ha : 1 / 2 ≤ a) (T : ℝ) :
  (∫ t in (0 : ℝ)..T, (Complex.digamma (((a : ℂ) + t * I) / 2)).re) -
   (∫ σ in (1 / 2 : ℝ)..a, (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) =
   2 * vbp T := by
 let f : ℂ → ℂ := fun s ↦ Complex.digamma (s / 2)
 have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
 have ha0 : 0 < a := hhalf.trans_le ha
 have hc : Set.uIcc (1 / 2 : ℝ) a = Set.Icc (1 / 2 : ℝ) a := Set.uIcc_of_le ha
 have hdiff : DifferentiableOn ℂ f
   (Set.uIcc ((1 / 2 : ℂ).re) (((a : ℂ) + T * I).re) ×ℂ
    Set.uIcc ((1 / 2 : ℂ).im) (((a : ℂ) + T * I).im)) := by
  intro s hs
  rw [Complex.mem_reProdIm] at hs
  have hre : 1 / 2 ≤ s.re := by
   have hsr : s.re ∈ Set.uIcc (1 / 2 : ℝ) a := by simpa using hs.1
   rw [hc] at hsr
   exact hsr.1
  have hp : 0 < (s / 2).re := by
   rw [Complex.div_ofNat_re]
   linarith
  exact ((vby hp).comp s
   (differentiableAt_id.div_const 2)).differentiableWithinAt
 have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
  f (1 / 2 : ℂ) ((a : ℂ) + T * I) hdiff
 have hsub : Set.uIcc (1 / 2 : ℝ) a ⊆ Set.Ioi 0 := by
  intro t ht
  rw [hc] at ht
  exact hhalf.trans_le ht.1
 have htop : IntervalIntegrable (fun σ : ℝ ↦ f ((σ : ℂ) + T * I)) volume (1 / 2) a :=
  ((vbx T).mono hsub).intervalIntegrable
 have hbot : IntervalIntegrable (fun σ : ℝ ↦ f ((σ : ℂ) + (0 : ℂ) * I))
   volume (1 / 2) a :=
  ((vbx 0).mono hsub).intervalIntegrable
 have hright : IntervalIntegrable (fun t : ℝ ↦ f ((a : ℂ) + t * I)) volume 0 T :=
  (vcg ha0).intervalIntegrable 0 T
 have hleft : IntervalIntegrable (fun t : ℝ ↦ f ((1 / 2 : ℂ) + t * I)) volume 0 T :=
  by simpa [f] using (vcg hhalf).intervalIntegrable 0 T
 have him := congrArg Complex.im hrect
 simp only [Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
  Complex.one_im, zero_div, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
  Complex.ofReal_im, sub_zero, Complex.add_im, Complex.mul_I_im, zero_add,
  neg_zero, add_zero] at him
 norm_num only [Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_one,
  Complex.ofReal_ofNat] at him
 rw [Complex.sub_im, Complex.add_im, Complex.sub_im, Complex.zero_im,
  smul_eq_mul, smul_eq_mul, Complex.I_mul_im, Complex.I_mul_im,
  integral_im hbot, integral_im htop, integral_re hright, integral_re hleft] at him
 have hbot0 : (∫ σ in (1 / 2 : ℝ)..a, (f ((σ : ℂ) + (0 : ℂ) * I)).im) = 0 := by
  calc
   _ = ∫ _σ in (1 / 2 : ℝ)..a, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro σ hσ
    have hσ0 : 0 < σ := hsub hσ
    have he : ((σ : ℂ) + (0 : ℂ) * I) / 2 = ((σ / 2 : ℝ) : ℂ) := by
     push_cast
     ring
    dsimp [f]
    rw [he]
    exact vig (by positivity)
   _ = 0 := by simp
 rw [hbot0] at him
 have hl : (∫ t in (0 : ℝ)..T, (f ((1 / 2 : ℂ) + t * I)).re) =
   2 * vbp T := by
  have he : (fun t : ℝ ↦ (f ((1 / 2 : ℂ) + t * I)).re) =
    (fun t : ℝ ↦ (Complex.digamma (1 / 4 + (t / 2 : ℝ) * I)).re) := by
   funext t
   dsimp [f]
   congr 2
   push_cast
   ring
  rw [he, intervalIntegral.integral_comp_div
   (fun u : ℝ ↦ (Complex.digamma (1 / 4 + u * I)).re) (two_ne_zero)]
  simp [vbp, smul_eq_mul]
 rw [hl] at him
 dsimp [f] at him
 linarith
end vaa.vab.vam
end
section
open Complex MeasureTheory Set Filter
open scoped Real Topology Interval
namespace vaa.vab.vae
open vaa.vaz
private lemma vcN {s : ℂ} (hs : s ≠ 1)
  (hz : riemannZeta s ≠ 0) : ContinuousAt (logDeriv riemannZeta) s := by
 have ha : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs
 exact ha.deriv.continuousAt.div ha.continuousAt hz
private lemma vhl :
  Continuous (fun t : ℝ => logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)) := by
 rw [continuous_iff_continuousAt]
 intro t
 apply ContinuousAt.comp (f := fun t : ℝ => (5 / 4 : ℂ) + t * I)
 ·apply vcN
  ·intro h
   have hh := congrArg Complex.re h
   norm_num at hh
  ·exact riemannZeta_ne_zero_of_one_lt_re (by norm_num)
 ·fun_prop
private lemma vgf {T : ℝ} (hT : 0 < T) (hg : vah T) :
  Continuous (fun σ : ℝ => logDeriv riemannZeta ((σ : ℂ) + T * I)) := by
 rw [continuous_iff_continuousAt]
 intro σ
 apply ContinuousAt.comp (f := fun σ : ℝ => (σ : ℂ) + T * I)
 ·apply vcN
  ·intro h
   have hh := congrArg Complex.im h
   simp at hh
   linarith
  ·intro hz
   exact hg _ hz (by simp)
 ·fun_prop
lemma vcY {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
  (hz : riemannZeta s ≠ 0) :
  logDeriv xiF s = vaM s - (Real.log Real.pi : ℂ) / 2 +
   (1 / 2 : ℂ) * Complex.digamma (s / 2) + logDeriv riemannZeta s := by
 have hx : xiF s ≠ 0 := by
  rw [vhq hs hs1, vbm hs1]
  apply mul_ne_zero
  ·apply mul_ne_zero
   ·intro h
    simp [h] at hs
   ·exact Gammaℝ_ne_zero_of_re_pos hs
  ·exact mul_ne_zero (sub_ne_zero.mpr hs1) hz
 rw [vnk hs hs1 hx, vko hs1 hz,
  ← Complex.ofReal_log Real.pi_pos.le]
 unfold vaM
 push_cast
 ring
private lemma vhv :
  Continuous (fun t : ℝ => vaM ((5 / 4 : ℂ) + t * I)) := by
 unfold vaM
 apply Continuous.add
 ·apply continuous_const.div (g := fun t : ℝ => (5 / 4 : ℂ) + t * I) (by fun_prop)
  intro t h
  have hh := congrArg Complex.re h
  norm_num at hh
 ·apply continuous_const.div (g := fun t : ℝ => (5 / 4 : ℂ) + t * I - 1) (by fun_prop)
  intro t h
  have hh := congrArg Complex.re h
  norm_num at hh
private lemma vgb {T : ℝ} (hT : 0 < T) :
  Continuous (fun σ : ℝ => vaM ((σ : ℂ) + T * I)) := by
 unfold vaM
 apply Continuous.add
 ·apply continuous_const.div (g := fun σ : ℝ => (σ : ℂ) + T * I) (by fun_prop)
  intro σ h
  have hh := congrArg Complex.im h
  simp at hh
  linarith
 ·apply continuous_const.div (g := fun σ : ℝ => (σ : ℂ) + T * I - 1) (by fun_prop)
  intro σ h
  have hh := congrArg Complex.im h
  simp at hh
  linarith
lemma vcR {T : ℝ}
  (hT : 0 < T) (hg : vah T) :
  vhh T = Real.pi + vck T + vbV T := by
 have hpv := (Complex.continuous_re.comp vhv).intervalIntegrable (μ := volume) (0 : ℝ) T
 have hgv := (Complex.continuous_re.comp
  (vam.vcg (by norm_num : (0 : ℝ) < 5 / 4))).intervalIntegrable (μ := volume) (0 : ℝ) T
 have hzv := (Complex.continuous_re.comp vhl).intervalIntegrable (μ := volume) (0 : ℝ) T
 have hph := (Complex.continuous_im.comp (vgb hT)).intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 4)
 have hgh : IntervalIntegrable (fun σ : ℝ =>
   (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) volume (1 / 2) (5 / 4) := by
  apply ContinuousOn.intervalIntegrable
  apply Complex.continuous_im.comp_continuousOn
  apply (vam.vbx T).mono
  intro σ hσ
  rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4)] at hσ
  exact show (0 : ℝ) < σ from lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hσ.1
 have hzh := (Complex.continuous_im.comp (vgf hT hg)).intervalIntegrable (μ := volume)
  (1 / 2 : ℝ) (5 / 4)
 dsimp only [Function.comp_def] at hpv hgv hzv hph hzh
 norm_num only [ofReal_div, ofReal_ofNat] at hgv
 have hv : (∫ t in (0 : ℝ)..T, (logDeriv xiF ((5 / 4 : ℂ) + t * I)).re) =
   (∫ t in (0 : ℝ)..T, (vaM ((5 / 4 : ℂ) + t * I)).re) - T / 2 * Real.log Real.pi +
   (1 / 2) * (∫ t in (0 : ℝ)..T, (Complex.digamma (((5 / 4 : ℂ) + t * I) / 2)).re) +
   (∫ t in (0 : ℝ)..T, (logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)).re) := by
  have he (t : ℝ) : (logDeriv xiF ((5 / 4 : ℂ) + t * I)).re =
    (vaM ((5 / 4 : ℂ) + t * I)).re - Real.log Real.pi / 2 +
    (1 / 2) * (Complex.digamma (((5 / 4 : ℂ) + t * I) / 2)).re +
    (logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)).re := by
   rw [vcY (by norm_num) (by
    intro h; have hh := congrArg Complex.re h; norm_num at hh)
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))]
   simp [add_re, sub_re, mul_re, div_ofNat_re]
  simp_rw [he]
  rw [intervalIntegral.integral_add ((hpv.sub intervalIntegrable_const).add (hgv.const_mul _)) hzv,
   intervalIntegral.integral_add (hpv.sub intervalIntegrable_const) (hgv.const_mul _),
   intervalIntegral.integral_sub hpv intervalIntegrable_const,
   intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring
 have hh : (∫ σ in (1 / 2 : ℝ)..(5 / 4), (logDeriv xiF ((σ : ℂ) + T * I)).im) =
   (∫ σ in (1 / 2 : ℝ)..(5 / 4), (vaM ((σ : ℂ) + T * I)).im) +
   (1 / 2) * (∫ σ in (1 / 2 : ℝ)..(5 / 4), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) +
   (∫ σ in (1 / 2 : ℝ)..(5 / 4), (logDeriv riemannZeta ((σ : ℂ) + T * I)).im) := by
  have he : EqOn (fun σ : ℝ => (logDeriv xiF ((σ : ℂ) + T * I)).im)
    (fun σ : ℝ => (vaM ((σ : ℂ) + T * I)).im +
     (1 / 2) * (Complex.digamma (((σ : ℂ) + T * I) / 2)).im +
     (logDeriv riemannZeta ((σ : ℂ) + T * I)).im) [[(1 / 2 : ℝ), 5 / 4]] := by
   intro σ hσ
   rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4)] at hσ
   have hs : 0 < (((σ : ℂ) + T * I)).re := by simp; linarith [hσ.1]
   have hs1 : ((σ : ℂ) + T * I) ≠ 1 := by
    intro h; have hi := congrArg Complex.im h; simp at hi; linarith
   have hz : riemannZeta ((σ : ℂ) + T * I) ≠ 0 := by
    intro hz; exact hg _ hz (by simp)
   dsimp only
   rw [vcY hs hs1 hz]
   simp [add_im, sub_im, mul_im, div_ofNat_im]
  rw [intervalIntegral.integral_congr he,
   intervalIntegral.integral_add (hph.add (hgh.const_mul _)) hzh,
   intervalIntegral.integral_add hph (hgh.const_mul _), intervalIntegral.integral_const_mul]
 have hp := vmo (by norm_num : (1 : ℝ) < 5 / 4) hT
 have hgamma := vam.vkt (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4) T
 unfold vhh vcx
 norm_num only [ofReal_div, ofReal_ofNat]
 rw [hv, hh]
 unfold vbV vcx vck vam.vbp at *
 norm_num only [ofReal_div, ofReal_ofNat] at *
 linarith
lemma vlX {T : ℝ} (hT : 0 < T) (hg : vah T) :
  (N T : ℝ) = 1 + vck T / Real.pi + vbV T / Real.pi := by
 have h := viL hT hg
 rw [vcR hT hg] at h
 field_simp
 nlinarith
end vaa.vab.vae
end
section
namespace vaa.vab.vbg
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def vns : List ℕ := [
 100000000, 42044820, 25327856, 17677669, 13374806, 10649051, 8782687, 7432544, 6415002, 5623413, 4991822, 4477374,
 4051079, 3692665, 3387551, 3125000, 2896935, 2697176, 2520913, 2364354, 2224466, 2098802, 1985364, 1882504,
 1788854, 1703269, 1624782, 1552574, 1485944, 1424290, 1367092, 1313900, 1264321, 1218011, 1174667, 1134023,
 1095841, 1059913, 1026051, 994088, 963873, 935272, 908164, 882437, 857994, 834742, 812601, 791495,
 771356, 752120, 733731, 716136, 699286, 683136, 667646, 652777, 638493, 624762, 611554, 598840,
 586594, 574791, 563409, 552427, 541824, 531581, 521682, 512110, 502850, 493886, 485207, 476797,
 468647, 460744, 453078, 445638, 438416, 431401, 424586, 417962, 411522, 405259, 399164, 393233,
 387459, 381836, 376357, 371019, 365815, 360742, 355793, 350966, 346255, 341656, 337167, 332782,
 328499, 324315, 320225, 316227, 312318, 308496, 304756, 301098, 297518, 294013, 290583, 287223,
 283933, 280710, 277553, 274458, 271426, 268453, 265538, 262680, 259876, 257126, 254428, 251781,
 249182, 246632, 244128, 241670, 239255, 236884, 234555, 232267, 230018, 227808, 225637, 223502,
 221403, 219340, 217311, 215316, 213353, 211422, 209522, 207653, 205814, 204004, 202222, 200468,
 198742, 197042, 195367, 193719, 192095, 190496, 188920, 187368, 185838, 184331, 182845, 181382,
 179939, 178516, 177114, 175731, 174368, 173023, 171698, 170390, 169100, 167828, 166572, 165334,
 164112, 162906, 161716, 160542, 159383, 158238, 157109, 155994, 154893, 153806, 152733, 151673,
 150626, 149592, 148571, 147563, 146566, 145582, 144609, 143649, 142699, 141761, 140834, 139917,
 139012, 138117, 137232, 136357, 135493, 134638, 133793, 132957, 132131, 131313, 130505, 129706,
 128916, 128134, 127361, 126596, 125839, 125090, 124350, 123617, 122892, 122175, 121465, 120762,
 120067, 119379, 118698, 118024, 117357, 116696, 116042, 115395, 114755, 114120, 113492, 112870,
 112254, 111645, 111041, 110443, 109851, 109264, 108683, 108108, 107538, 106974, 106414, 105860,
 105312, 104768, 104229, 103696, 103167, 102643, 102124, 101609, 101099, 100594, 100093, 99597,
 99105, 98618, 98135, 97656, 97181, 96710, 96244, 95781, 95323, 94868, 94418, 93971,
 93528, 93088, 92653, 92221, 91793, 91368, 90947, 90529, 90114, 89703, 89296, 88892,
 88491, 88093, 87699, 87307, 86919, 86534, 86152, 85773, 85397, 85024, 84654, 84286,
 83922, 83560, 83201, 82845, 82492, 82142, 81794, 81448, 81106, 80766, 80428, 80093,
 79761, 79431, 79103, 78778, 78455, 78135, 77817, 77501, 77188, 76877, 76568, 76261,
 75957, 75655, 75354, 75056, 74761, 74467, 74175, 73886, 73598, 73312, 73029, 72747,
 72467, 72190, 71914, 71640, 71368, 71098, 70829, 70563, 70298, 70035, 69774, 69514,
 69256, 69000, 68746, 68493, 68242, 67993, 67745, 67499, 67255, 67012, 66771, 66531,
 66293, 66056, 65821, 65587, 65355, 65124, 64895, 64667, 64441, 64216, 63992, 63770,
 63550, 63330, 63112, 62896, 62680, 62466, 62254, 62042, 61832, 61623, 61416, 61209,
 61004, 60800, 60598, 60396, 60196, 59997, 59799, 59603, 59407, 59213, 59020, 58828,
 58637, 58447, 58258, 58071, 57884, 57699, 57514, 57331, 57149, 56967, 56787, 56608,
 56430, 56253, 56076, 55901, 55727, 55554, 55382, 55210, 55040, 54870, 54702, 54534,
 54368, 54202, 54037, 53873, 53710, 53548, 53387, 53227, 53067, 52909, 52751, 52594,
 52438, 52282, 52128, 51974, 51821, 51669, 51518, 51368, 51218, 51069, 50921, 50774,
 50627, 50482, 50337, 50192, 50049, 49906, 49764, 49623, 49482, 49342, 49203, 49064,
 48927, 48790, 48653, 48517, 48382, 48248, 48114, 47981, 47849, 47717, 47586, 47456,
 47326, 47197, 47068, 46941, 46813, 46687, 46561, 46435, 46310, 46186, 46063, 45940,
 45817, 45695, 45574, 45454, 45333, 45214, 45095, 44977, 44859, 44741, 44625, 44509,
 44393, 44278, 44163, 44049, 43936, 43823, 43710, 43598, 43487, 43376, 43266, 43156,
 43046, 42937, 42829, 42721, 42614, 42507, 42400, 42294, 42189, 42084, 41979, 41875,
 41772, 41668, 41566, 41463, 41362, 41260, 41159, 41059, 40959, 40859, 40760, 40661,
 40563, 40465, 40368, 40271, 40174, 40078, 39982, 39887, 39792, 39697, 39603, 39510,
 39416, 39323, 39231, 39139, 39047, 38955, 38864, 38774, 38684, 38594, 38504, 38415,
 38326, 38238, 38150, 38062, 37975, 37888, 37802, 37715, 37630, 37544, 37459, 37374,
 37290, 37205, 37122, 37038, 36955, 36872, 36790, 36708, 36626, 36545, 36464, 36383,
 36302, 36222, 36142, 36063, 35984, 35905, 35826, 35748, 35670, 35592, 35515, 35438,
 35361, 35285, 35208, 35132, 35057, 34982, 34907, 34832, 34758, 34683, 34610, 34536,
 34463, 34390, 34317, 34245, 34172, 34100, 34029, 33958, 33886, 33816, 33745, 33675,
 33605, 33535, 33465, 33396, 33327, 33259, 33190, 33122, 33054, 32986, 32919, 32851,
 32784, 32718, 32651, 32585, 32519, 32453, 32388, 32322, 32257, 32193, 32128, 32064,
 32000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma vmP : vej 5 4 100000000 1 vns = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma vmN : vns.length = 625 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma voa : vns.sum = 379526862 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma vha :
  (379526862 : ℝ) / 100000000 ≤ vbD (5 / 4) 1 625 ∧
  vbD (5 / 4) 1 625 ≤ (379527487 : ℝ) / 100000000 := by
 have h := veI (by norm_num : 0 < 1) (by norm_num : 0 < 4)
  (by norm_num : 0 < 100000000) vmP
 simpa only [vmN, voa, Nat.cast_ofNat, Nat.reduceAdd] using h
end vaa.vab.vbg
end
section
namespace vaa.vab
open vbg
private lemma vjK :
  ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ ≤ (459527487 : ℝ) / 100000000 := by
 have ht := vcW (σ := 5 / 4) (by norm_num) (N := 625) (by norm_num)
 have hr := vex (n := 625) (p := 1) (k := 4) (D := 5) (b := 1)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 norm_num only [Nat.cast_ofNat] at hr
 rw [show (1 : ℝ) - 5 / 4 = -(1 : ℝ) / 4 by norm_num,
  show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num] at ht
 linarith [vha.2]
lemma vhM :
  ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ < (23 / 5 : ℝ) := by
 linarith [vjK]
end vaa.vab
end
section
open Complex Filter MeasureTheory
open scoped Topology Interval
namespace vaa.vab.viC
noncomputable def vcJ (s : ℂ) : ℂ :=
 ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-s))
lemma vhJ {z : ℂ} (hz : ‖z‖ < 1) :
  ‖-Complex.log (1 - z)‖ ≤ -Real.log (1 - ‖z‖) := by
 apply (Complex.hasSum_taylorSeries_neg_log' hz).norm_le_of_bounded
  (Real.hasSum_pow_div_log_of_abs_lt_one (by simpa using hz))
 intro n
 have hd : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
  simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)
 simp only [norm_div, norm_pow, hd, le_refl]
lemma vjl {σ : ℝ} (hσ : 1 < σ) :
  vcJ (σ : ℂ) =
   ((∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
 rw [vcJ, Complex.ofReal_tsum]
 apply tsum_congr
 intro p
 have hp : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
 have hp0 : 0 < (p : ℝ) := by linarith
 have hpow : (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_natCast] using
   (Complex.ofReal_cpow hp0.le (-σ)).symm
 have hlt : (p : ℝ) ^ (-σ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
 rw [hpow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
  ← Complex.ofReal_log (by linarith)]
 simp
lemma vkU {s : ℂ} (hs : 1 < s.re) :
  ‖vcJ s‖ ≤ Real.log ‖riemannZeta (s.re : ℂ)‖ := by
 let r : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-s.re)
 have hrs : Summable r := Nat.Primes.summable_rpow.mpr (by linarith)
 have hlogs : Summable (fun p => -Real.log (1 - r p)) := by
  simpa only [sub_eq_add_neg] using
   (Real.summable_log_one_add_of_summable hrs.neg).neg
 have he : Real.log ‖riemannZeta (s.re : ℂ)‖ =
   ∑' p : Nat.Primes, -Real.log (1 - r p) := by
  rw [← riemannZeta_eulerProduct_exp_log (by simpa using hs),
   show (∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s.re : ℂ)))) =
    vcJ (s.re : ℂ) from rfl,
   vjl hs, Complex.norm_exp, Complex.ofReal_re, Real.log_exp]
 rw [he]
 apply tsum_of_norm_bounded hlogs.hasSum
 intro p
 have hp : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
 have hp0 : 0 < (p : ℝ) := by linarith
 have hn : ‖(p : ℂ) ^ (-s)‖ = r p := by
  simpa only [r, Complex.neg_re, Complex.ofReal_natCast] using
   Complex.norm_cpow_eq_rpow_re_of_pos hp0 (-s)
 have hlt : r p < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
 simpa only [hn] using vhJ (z := (p : ℂ) ^ (-s)) (hn ▸ hlt)
lemma vdZ :
  Real.log ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ < Real.pi / 2 := by
 have he := Real.sum_le_exp_of_nonneg (x := (31 / 20 : ℝ)) (by norm_num) 6
 norm_num [Finset.sum_range_succ] at he
 have hπ : (31 / 20 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d2]
 have hz : 0 < ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ :=
  norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
 apply (Real.log_lt_iff_lt_exp hz).mpr
 exact vhM.trans
  ((show (23 / 5 : ℝ) < Real.exp (31 / 20) by linarith).trans
   (Real.exp_lt_exp.mpr hπ))
lemma vfv (t : ℝ) :
  0 < (riemannZeta ((5 / 4 : ℂ) + t * I)).re := by
 let s : ℂ := (5 / 4 : ℂ) + t * I
 have hs : 1 < s.re := by simp [s]; norm_num
 have hb : ‖vcJ s‖ < Real.pi / 2 :=
  (vkU hs).trans_lt (by simpa [s] using vdZ)
 have hi : |(vcJ s).im| < Real.pi / 2 :=
  (Complex.abs_im_le_norm _).trans_lt hb
 have hc : 0 < Real.cos (vcJ s).im := Real.cos_pos_of_mem_Ioo (abs_lt.mp hi)
 change 0 < (riemannZeta s).re
 rw [← riemannZeta_eulerProduct_exp_log hs, show
  (∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-s))) = vcJ s from rfl,
  Complex.exp_re]
 exact mul_pos (Real.exp_pos _) hc
private lemma vjo (t : ℝ) : (5 / 4 : ℂ) + t * I ≠ 1 := by
 intro h
 have := congrArg Complex.re h
 norm_num at this
private lemma vlT (t : ℝ) : riemannZeta ((5 / 4 : ℂ) + t * I) ≠ 0 :=
 riemannZeta_ne_zero_of_one_lt_re (by simp; norm_num)
set_option maxHeartbeats 1000000 in
lemma viz (t : ℝ) :
  HasDerivAt (fun u : ℝ => Complex.log (riemannZeta ((5 / 4 : ℂ) + u * I)))
   (logDeriv riemannZeta ((5 / 4 : ℂ) + t * I) * I) t := by
 have hl : HasDerivAt (fun u : ℝ => (5 / 4 : ℂ) + u * I) I t := by
  convert ((Complex.ofRealCLM.hasFDerivAt).hasDerivAt.mul_const I).const_add (5 / 4) using 1 <;> (try simp)
  all_goals try rfl
 have hz := (differentiableAt_riemannZeta (vjo t)).hasDerivAt.scomp t hl
 have h := hz.clog_real (Complex.mem_slitPlane_iff.mpr (Or.inl (vfv t)))
 simp only [Function.comp_def, smul_eq_mul] at h
 convert h using 1 <;> (try simp only [logDeriv_apply]) <;> (try ring)
 all_goals try rfl
lemma veQ :
  Continuous (fun t : ℝ => (logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)).re) := by
 rw [continuous_iff_continuousAt]
 intro t
 have hl : ContinuousAt (fun u : ℝ => (5 / 4 : ℂ) + u * I) t := by fun_prop
 have ha : AnalyticAt ℂ riemannZeta ((5 / 4 : ℂ) + t * I) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_ne_nhds (vjo t)] with z hz
  exact differentiableAt_riemannZeta hz
 have hc : ContinuousAt (fun u : ℝ =>
   deriv riemannZeta ((5 / 4 : ℂ) + u * I) /
    riemannZeta ((5 / 4 : ℂ) + u * I)) t :=
  ContinuousAt.comp (g := fun s : ℂ => deriv riemannZeta s / riemannZeta s)
   (f := fun u : ℝ => (5 / 4 : ℂ) + u * I)
   (ha.deriv.continuousAt.div ha.continuousAt (vlT t)) hl
 simpa only [logDeriv_apply, Function.comp_def] using Complex.continuous_re.continuousAt.comp hc
lemma vgW (T : ℝ) :
  (∫ t in (0 : ℝ)..T, (logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)).re) =
   (riemannZeta ((5 / 4 : ℂ) + T * I)).arg := by
 have hd (t : ℝ) :
   HasDerivAt (fun u : ℝ => (Complex.log (riemannZeta ((5 / 4 : ℂ) + u * I))).im)
    (logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)).re t := by
  convert! Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (viz t) using 1 <;>
   simp [Function.comp_def]
 have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
  (fun t _ => hd t) (veQ.intervalIntegrable 0 T)
 rw [he]
 simp only [Complex.log_im, Complex.ofReal_zero, zero_mul, add_zero]
 have hs := vjl (σ := (5 / 4 : ℝ)) (by norm_num)
 have he' := riemannZeta_eulerProduct_exp_log (s := ((5 / 4 : ℝ) : ℂ)) (by norm_num)
 change Complex.exp (vcJ ((5 / 4 : ℝ) : ℂ)) = _ at he'
 rw [hs] at he'
 norm_num only [Complex.ofReal_div, Complex.ofReal_ofNat] at he'
 have harg : (riemannZeta (5 / 4 : ℂ)).arg = 0 := by
  rw [← he', ← Complex.ofReal_exp]
  exact Complex.arg_ofReal_of_nonneg (Real.exp_nonneg _)
 rw [harg, sub_zero]
end vaa.vab.viC
end
section
open Complex MeasureTheory Set Filter
open scoped Real Topology Interval
namespace vaa.vab.vae
noncomputable def vbF (T : ℝ) : Finset ℂ :=
 (vaH (T + 1)).filter (fun ρ => ρ.im ≤ T)
noncomputable def N_le (T : ℝ) : ℕ :=
 ∑ ρ ∈ vbF T, (analyticOrderAt riemannZeta ρ).toNat
lemma vbL {T : ℝ} (hT : 0 < T) {ρ : ℂ} :
  ρ ∈ vbF T ↔ riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T := by
 rw [vbF, Finset.mem_filter, vbo (by linarith)]
 constructor
 ·rintro ⟨⟨hz, h0, _⟩, hT⟩
  exact ⟨hz, h0, hT⟩
 ·rintro ⟨hz, h0, hT⟩
  exact ⟨⟨hz, h0, by linarith⟩, hT⟩
end vaa.vab.vae
end
section
open Complex Real MeasureTheory
namespace vaa.vab.veG
open vae
noncomputable def vcp (T : ℝ) : ℝ := by
 classical
 exact ∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then
  ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0
lemma viH {T : ℝ} (hT : 0 < T) :
  vcp T = (N_le T : ℝ) := by
 classical
 have hs : ∀ ρ ∉ vbF T,
   (if 0 < ρ.im ∧ ρ.im ≤ T then
    ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) = 0 := by
  intro ρ hρ
  by_cases hi : 0 < ρ.im ∧ ρ.im ≤ T
  ·have hz : riemannZeta ρ ≠ 0 := by
    intro hz
    exact hρ ((vbL hT).mpr ⟨hz, hi.1, hi.2⟩)
   rw [if_pos hi, analyticOrderAt_eq_zero.mpr (Or.inr hz)]
   simp
  ·simp [hi]
 unfold vcp
 rw [tsum_eq_sum hs]
 unfold N_le
 push_cast
 apply Finset.sum_congr rfl
 intro ρ hρ
 have hi := (vbL hT).mp hρ
 simp only [if_pos (show 0 < ρ.im ∧ ρ.im ≤ T from ⟨hi.2.1, hi.2.2⟩)]
end vaa.vab.veG
end

namespace TL
open Complex vaa.vab vaa.vab.vae

lemma count_eq {T : ℝ} (hT : 0 < T) :
    (∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0)
      = (N_le T : ℝ) := by
  have h := veG.viH hT
  unfold veG.vcp at h
  convert h

lemma N_eq_N_le {T : ℝ} (hT : 0 < T) (hg : vah T) : N T = N_le T := by
  rw [vgM hT]
  unfold N_le
  have hs : vaH T = vbF T := by
    apply Finset.ext
    intro ρ
    rw [vbo hT, vbL hT]
    constructor
    · rintro ⟨hz, h0, h1⟩
      exact ⟨hz, h0, h1.le⟩
    · rintro ⟨hz, h0, h1⟩
      exact ⟨hz, h0, lt_of_le_of_ne h1 (hg ρ hz)⟩
  rw [hs]

lemma cnt1 (T : ℝ) (hT : 0 < T) (hg : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) :
    (∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) =
      1 + ((∫ u in (0 : ℝ)..(T / 2), (Complex.digamma (1 / 4 + u * I)).re)
          - T / 2 * Real.log Real.pi) / Real.pi
        + ((riemannZeta (5 / 4 + T * I)).arg
            - ∫ σ in (1 / 2 : ℝ)..(5 / 4), (logDeriv riemannZeta (σ + T * I)).im) / Real.pi := by
  rw [count_eq hT, ← N_eq_N_le hT hg, vlX hT hg]
  have h1 : vbV T = (riemannZeta (5 / 4 + T * I)).arg
      - ∫ σ in (1 / 2 : ℝ)..(5 / 4), (logDeriv riemannZeta (σ + T * I)).im := by
    unfold vbV vcx
    rw [← viC.vgW T]
    norm_num
  rw [h1]
  unfold vck
  ring

lemma cnt2 (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ a then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) ≤
    (∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ b then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [count_eq ha, count_eq hb]
  unfold N_le
  have hsub : vbF a ⊆ vbF b := by
    intro ρ hρ
    obtain ⟨hz, h0, h1⟩ := (vbL ha).mp hρ
    exact (vbL hb).mpr ⟨hz, h0, h1.trans hab⟩
  exact_mod_cast Finset.sum_le_sum_of_subset hsub

end TL

namespace TL
open Complex vaa.vab

/-- coefficients of the second antiderivative of -zeta'/zeta -/
noncomputable def cf (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n / Real.log n ^ 2 : ℝ) : ℂ)

/-- coefficients of the logarithm of zeta -/
noncomputable def cf1 (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ)

lemma logMul_cf : LSeries.logMul cf = cf1 := by
  funext n
  unfold LSeries.logMul cf cf1
  rw [← Complex.natCast_log, ← Complex.ofReal_mul]
  congr 1
  by_cases h : Real.log (n : ℝ) = 0
  · simp [h]
  · field_simp

lemma logMul_cf1 : LSeries.logMul cf1 = fun n => (ArithmeticFunction.vonMangoldt n : ℂ) := by
  funext n
  unfold LSeries.logMul cf1
  rw [← Complex.natCast_log, ← Complex.ofReal_mul]
  congr 1
  by_cases h : Real.log (n : ℝ) = 0
  · have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have h2 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    rw [h] at h1
    have h3 : ArithmeticFunction.vonMangoldt n = 0 := le_antisymm h1 h2
    simp [h, h3]
  · field_simp

lemma norm_cf_le (n : ℕ) : ‖cf n‖ ≤ 2 := by
  unfold cf
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h2 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
  rw [abs_of_nonneg (by positivity)]
  by_cases hn : n ≤ 1
  · interval_cases n <;> simp
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hl2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
    have hl := Real.log_two_gt_d9
    have hpos : 0 < Real.log (n : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith

lemma absc_cf : LSeries.abscissaOfAbsConv cf ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨2, fun n _ => norm_cf_le n⟩

lemma line_re (t : ℝ) : ((5 / 4 : ℂ) + t * I).re = 5 / 4 := by simp

lemma line_ne_one (t : ℝ) : (5 / 4 : ℂ) + t * I ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

lemma absc_cf_lt (t : ℝ) : LSeries.abscissaOfAbsConv cf < (((5 / 4 : ℂ) + t * I).re : EReal) := by
  rw [line_re]
  exact lt_of_le_of_lt absc_cf (by exact_mod_cast (by norm_num : (1 : ℝ) < 5 / 4))

lemma absc_cf1_lt (t : ℝ) :
    LSeries.abscissaOfAbsConv cf1 < (((5 / 4 : ℂ) + t * I).re : EReal) := by
  rw [← logMul_cf, LSeries.abscissaOfAbsConv_logMul]
  exact absc_cf_lt t

lemma hasDerivAt_line (t : ℝ) : HasDerivAt (fun u : ℝ => (5 / 4 : ℂ) + u * I) I t := by
  have h := ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (5 / 4 : ℂ)
  simpa using h

lemma hasDerivAt_K (t : ℝ) :
    HasDerivAt (fun u : ℝ => LSeries cf ((5 / 4 : ℂ) + u * I))
      (I • (-LSeries cf1 ((5 / 4 : ℂ) + t * I))) t := by
  have h := LSeries_hasDerivAt (absc_cf_lt t)
  rw [logMul_cf] at h
  exact h.scomp t (hasDerivAt_line t)

lemma hasDerivAt_m (t : ℝ) :
    HasDerivAt (fun u : ℝ => LSeries cf1 ((5 / 4 : ℂ) + u * I))
      (I • logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)) t := by
  have h := LSeries_hasDerivAt (absc_cf1_lt t)
  rw [logMul_cf1] at h
  have hs : 1 < ((5 / 4 : ℂ) + t * I).re := by rw [line_re]; norm_num
  have e : -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((5 / 4 : ℂ) + t * I)
      = logDeriv riemannZeta ((5 / 4 : ℂ) + t * I) := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, logDeriv_apply]
    ring
  rw [e] at h
  exact h.scomp t (hasDerivAt_line t)

lemma im_LSeries_cf1_real : (LSeries cf1 (((5 / 4 : ℝ) : ℂ))).im = 0 := by
  have hlt : LSeries.abscissaOfAbsConv cf1 < ((((5 / 4 : ℝ) : ℂ)).re : EReal) := by
    have h := absc_cf1_lt 0
    simpa using h
  have hs := (LSeriesSummable_of_abscissaOfAbsConv_lt_re hlt).hasSum
  have h2 := Complex.hasSum_im hs
  have h0 : (fun n => (LSeries.term cf1 (((5 / 4 : ℝ) : ℂ)) n).im) = fun _ => 0 := by
    funext n
    rw [LSeries.term_def₀ (by simp [cf1])]
    unfold cf1
    rw [show -(((5 / 4 : ℝ) : ℂ)) = ((-(5 / 4) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
      ← Complex.ofReal_mul]
    exact Complex.ofReal_im _
  rw [h0] at h2
  exact h2.unique hasSum_zero

lemma arg_eq (t : ℝ) :
    (riemannZeta ((5 / 4 : ℂ) + t * I)).arg = (LSeries cf1 ((5 / 4 : ℂ) + t * I)).im := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => Complex.log (riemannZeta ((5 / 4 : ℂ) + u * I))
      - LSeries cf1 ((5 / 4 : ℂ) + u * I)) 0 u := by
    intro u
    have h := (viC.viz u).sub (hasDerivAt_m u)
    have e : logDeriv riemannZeta ((5 / 4 : ℂ) + u * I) * I
        - I • logDeriv riemannZeta ((5 / 4 : ℂ) + u * I) = 0 := by
      rw [smul_eq_mul]
      ring
    rw [e] at h
    exact h
  have hconst := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  have h0 : ((5 / 4 : ℂ) + ((0 : ℝ) : ℂ) * I) = ((5 / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [h0] at hconst
  have hi := congrArg Complex.im hconst
  rw [Complex.sub_im, Complex.sub_im, Complex.log_im, Complex.log_im, im_LSeries_cf1_real] at hi
  have ha : (riemannZeta (((5 / 4 : ℝ) : ℂ))).arg = 0 := by
    rw [Complex.arg_eq_zero_iff]
    exact ⟨(riemannZeta_re_pos_of_one_lt (by norm_num)).le,
      riemannZeta_im_eq_zero_of_one_lt (by norm_num)⟩
  rw [ha] at hi
  linarith

lemma continuous_arg :
    Continuous (fun t : ℝ => (riemannZeta ((5 / 4 : ℂ) + t * I)).arg) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h1 : ContinuousAt (fun u : ℝ => riemannZeta ((5 / 4 : ℂ) + u * I)) t :=
    ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => (5 / 4 : ℂ) + u * I)
      (differentiableAt_riemannZeta (line_ne_one t)).continuousAt (by fun_prop)
  exact ContinuousAt.comp (g := Complex.arg)
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (viC.vfv t)))) h1

lemma hasDerivAt_reK (t : ℝ) :
    HasDerivAt (fun u : ℝ => (LSeries cf ((5 / 4 : ℂ) + u * I)).re)
      ((riemannZeta ((5 / 4 : ℂ) + t * I)).arg) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_K t)
  have e : Complex.reCLM (I • -LSeries cf1 ((5 / 4 : ℂ) + t * I))
      = (riemannZeta ((5 / 4 : ℂ) + t * I)).arg := by
    rw [arg_eq]
    simp
  rw [e] at h
  exact h

/-- the numerical bound for the coefficient sum -/
lemma log_zeta_le : vbe.vaE (5 / 4) ≤ 2 * Real.log 2 + 3 / 20 := by
  unfold vbe.vaE
  have h1 := vhM
  have hpos : 0 < ‖riemannZeta (((5 / 4 : ℝ) : ℂ))‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have h2 : Real.log ‖riemannZeta (((5 / 4 : ℝ) : ℂ))‖ ≤ Real.log (23 / 5) :=
    Real.log_le_log hpos h1.le
  have h3 : Real.log (23 / 5 : ℝ) = Real.log 4 + Real.log (23 / 20) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h5 : Real.log (23 / 20 : ℝ) ≤ 3 / 20 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 23 / 20 by norm_num)
    linarith
  linarith

lemma two_rpow_le : (2 : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 4205 / 10000 := by
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(5 / 4 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have h4 : ((2 : ℝ) ^ (-(5 / 4 : ℝ))) ^ 4 = 1 / 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hc
  push Not at hc
  have h5 : (4205 / 10000 : ℝ) ^ 4 < ((2 : ℝ) ^ (-(5 / 4 : ℝ))) ^ 4 :=
    pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  rw [h4] at h5
  norm_num at h5

lemma norm_term_cf_le (t : ℝ) (n : ℕ) :
    ‖LSeries.term cf ((5 / 4 : ℂ) + t * I) n‖ ≤
      vbe.vdm n * (n : ℝ) ^ (-(5 / 4 : ℝ)) / Real.log 3
        + (if n = 2 then (2 : ℝ) ^ (-(5 / 4 : ℝ)) * (1 / Real.log 2 - 1 / Real.log 3) else 0) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd0 : 0 ≤ vbe.vdm n * (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
    mul_nonneg (vbe.vda n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [LSeries.norm_term_eq, line_re]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [if_true]
    have : (0 : ℕ) ≠ 2 := by norm_num
    simp only [this, if_false, add_zero]
    positivity
  simp only [hn0, if_false]
  have hnorm : ‖cf n‖ = ArithmeticFunction.vonMangoldt n / Real.log n ^ 2 := by
    unfold cf
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hterm : ‖cf n‖ / (n : ℝ) ^ (5 / 4 : ℝ)
      = vbe.vdm n * (n : ℝ) ^ (-(5 / 4 : ℝ)) / Real.log n := by
    rw [hnorm, Real.rpow_neg hnpos.le]
    unfold vbe.vdm
    by_cases h : Real.log (n : ℝ) = 0
    · simp [h]
    · field_simp
  rw [hterm]
  by_cases hn2 : n = 2
  · subst hn2
    simp only [if_true]
    have hv : vbe.vdm 2 = 1 := by
      unfold vbe.vdm
      rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      exact div_self (by exact_mod_cast hl2.ne')
    rw [hv]
    apply le_of_eq
    push_cast
    field_simp
    ring
  · simp only [hn2, if_false, add_zero]
    by_cases hn1 : n = 1
    · subst hn1
      simp [vbe.vdm]
    · have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
      have hlog : Real.log 3 ≤ Real.log n := Real.log_le_log (by norm_num) hn3
      exact div_le_div_of_nonneg_left hd0 hl3 hlog

lemma norm_K_le (t : ℝ) : ‖LSeries cf ((5 / 4 : ℂ) + t * I)‖ ≤ 33 / 20 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : Summable (fun n => ‖LSeries.term cf ((5 / 4 : ℂ) + t * I) n‖) :=
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re (absc_cf_lt t)).norm
  have hd : HasSum (fun n : ℕ => vbe.vdm n * (n : ℝ) ^ (-(5 / 4 : ℝ))) (vbe.vaE (5 / 4)) := by
    rw [vbe.vbP (by norm_num)]
    exact (vbe.vbi (by norm_num)).hasSum
  have hmaj := (hd.div_const (Real.log 3)).add
    (hasSum_ite_eq 2 ((2 : ℝ) ^ (-(5 / 4 : ℝ)) * (1 / Real.log 2 - 1 / Real.log 3)))
  have h1 : ‖LSeries cf ((5 / 4 : ℂ) + t * I)‖
      ≤ ∑' n, ‖LSeries.term cf ((5 / 4 : ℂ) + t * I) n‖ := norm_tsum_le_tsum_norm hsum
  have h2 : ∑' n, ‖LSeries.term cf ((5 / 4 : ℂ) + t * I) n‖ ≤
      vbe.vaE (5 / 4) / Real.log 3
        + (2 : ℝ) ^ (-(5 / 4 : ℝ)) * (1 / Real.log 2 - 1 / Real.log 3) :=
    hasSum_le (norm_term_cf_le t) hsum.hasSum hmaj
  have h3 := log_zeta_le
  have h4 := two_rpow_le
  have a2 := Real.log_two_gt_d9
  have b2 := Real.log_two_lt_d9
  have a3 := Real.log_three_gt_d9
  have b3 := Real.log_three_lt_d9
  have h5 : vbe.vaE (5 / 4) / Real.log 3 ≤ (2 * Real.log 2 + 3 / 20) / Real.log 3 :=
    div_le_div_of_nonneg_right h3 hl3.le
  have h6 : 0 ≤ 1 / Real.log 2 - 1 / Real.log 3 := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hl2 (by linarith)
  have h7 : (2 : ℝ) ^ (-(5 / 4 : ℝ)) * (1 / Real.log 2 - 1 / Real.log 3)
      ≤ 4205 / 10000 * (1 / Real.log 2 - 1 / Real.log 3) :=
    mul_le_mul_of_nonneg_right h4 h6
  have h8 : (2 * Real.log 2 + 3 / 20) / Real.log 3
      + 4205 / 10000 * (1 / Real.log 2 - 1 / Real.log 3)
      = (2 * Real.log 2 + 3 / 20 - 4205 / 10000) / Real.log 3 + 4205 / 10000 / Real.log 2 := by
    ring
  have h9 : (2 * Real.log 2 + 3 / 20 - 4205 / 10000) / Real.log 3 ≤ 102 / 100 := by
    rw [div_le_iff₀ hl3]
    norm_num at a2 b2 a3 b3 ⊢
    linarith
  have h10 : (4205 / 10000 : ℝ) / Real.log 2 ≤ 61 / 100 := by
    rw [div_le_iff₀ hl2]
    norm_num at a2 b2 ⊢
    linarith
  linarith

lemma integral_arg_le (t₁ t₂ : ℝ) :
    |∫ t in t₁..t₂, (riemannZeta ((5 / 4 : ℂ) + t * I)).arg| ≤ 33 / 10 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_reK t) (continuous_arg.intervalIntegrable t₁ t₂)
  rw [h]
  have h1 := (Complex.abs_re_le_norm _).trans (norm_K_le t₂)
  have h2 := (Complex.abs_re_le_norm _).trans (norm_K_le t₁)
  have h3 := abs_sub (LSeries cf ((5 / 4 : ℂ) + t₂ * I)).re (LSeries cf ((5 / 4 : ℂ) + t₁ * I)).re
  linarith

end TL

section

open Complex Filter Topology

namespace SP

noncomputable def Lf (w : ℂ) : ℂ := (w - 1/2) * log w - w + 1/(12*w) - 1/(360*w^3)

noncomputable def rr (w : ℂ) : ℂ := Lf (w+1) - Lf w - log w

lemma exp_Lf_succ {w : ℂ} (hw : w ≠ 0) : exp (Lf (w+1)) = w * exp (rr w) * exp (Lf w) := by
  have : Lf (w+1) = log w + rr w + Lf w := by unfold rr; ring
  rw [this, exp_add, exp_add, exp_log hw]

lemma add_nat_ne_zero {z : ℂ} (hz : 0 < z.re) (n : ℕ) : z + n ≠ 0 := by
  intro h
  have h2 := congrArg re h
  simp at h2
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma shift_identity {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    exp (Lf (z + n)) * Gamma z =
      Gamma (z + n) * (exp (Lf z) * exp (∑ j ∈ Finset.range n, rr (z + j))) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    have hne : z + n ≠ 0 := add_nat_ne_zero hz n
    have e : z + ((n+1 : ℕ) : ℂ) = (z + n) + 1 := by push_cast; ring
    rw [e, exp_Lf_succ hne, Gamma_add_one _ hne, Finset.sum_range_succ, exp_add]
    linear_combination (((z + n) * exp (rr (z + n))) * ih)

lemma gamma_prod {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Gamma (z + ((n : ℕ) : ℂ)) = (∏ j ∈ Finset.range n, (z + j)) * Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : z + n ≠ 0 := add_nat_ne_zero hz n
    have e : z + ((n+1 : ℕ) : ℂ) = (z + n) + 1 := by push_cast; ring
    rw [e, Gamma_add_one _ hne, Finset.prod_range_succ, ih]
    ring

lemma factorial_stirling (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) =
      Real.sqrt 2 * Stirling.stirlingSeq n * Real.exp ((n + 1/2) * Real.log n - n) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : Real.exp ((n + 1/2) * Real.log n - n) = Real.sqrt n * (n / Real.exp 1) ^ n := by
    have h2 : ((n:ℝ) + 1/2) * Real.log n - n = Real.log n / 2 + (Real.log n - 1) * n := by ring
    rw [h2, Real.exp_add, ← Real.log_sqrt hn0.le, Real.exp_log (Real.sqrt_pos.mpr hn0),
        ← Real.rpow_natCast (n / Real.exp 1) n, Real.rpow_def_of_pos (by positivity),
        Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [h1, Stirling.stirlingSeq]
  have h3 : Real.sqrt (2 * n) = Real.sqrt 2 * Real.sqrt n := Real.sqrt_mul (by norm_num) _
  rw [h3]
  have h4 : Real.sqrt 2 ≠ 0 := by positivity
  have h5 : Real.sqrt n ≠ 0 := by positivity
  have h6 : ((n:ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  field_simp

lemma cpow_mul_factorial (z : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℂ) ^ z * (n.factorial : ℂ) =
      ((Real.sqrt 2 * Stirling.stirlingSeq n : ℝ) : ℂ) *
        exp ((z + n + 1/2) * (Real.log n : ℂ) - n) := by
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hf : (n.factorial : ℂ) = ((n.factorial : ℝ) : ℂ) := by push_cast; rfl
  rw [hf, factorial_stirling n hn, cpow_def_of_ne_zero hn0]
  push_cast
  have h : exp ((z + n + 1/2) * log (n:ℂ) - n) =
      exp (log (n:ℂ) * z) * exp (((n:ℂ) + 1/2) * log (n:ℂ) - n) := by
    rw [← exp_add]; congr 1; ring
  rw [h]; ring

lemma tendsto_log_term (z : ℂ) :
    Tendsto (fun n : ℕ => (z + n + 1/2) * log (1 + (z+1)/n) - (z+1)) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => ((n:ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have he' : Tendsto (fun n : ℕ => ((n:ℂ))⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨he, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]
    omega
  have hd : HasDerivAt (fun e : ℂ => log (1 + (z+1) * e)) (z+1) 0 := by
    have h1 : HasDerivAt (fun e : ℂ => 1 + (z+1) * e) (z+1) 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).const_mul (z+1)).const_add 1
    have h3 := h1.clog (by simp)
    simpa using h3
  have hs := hd.tendsto_slope_zero.comp he'
  have hc : Tendsto (fun n : ℕ => (z + 1/2) * log (1 + (z+1) * (n:ℂ)⁻¹)) atTop (𝓝 0) := by
    have hca : ContinuousAt (fun e : ℂ => (z + 1/2) * log (1 + (z+1) * e)) 0 := by
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.clog (by fun_prop) (by simp)
    have h4 := hca.tendsto.comp he
    simpa [Function.comp_def] using h4
  have h5 := (hc.add hs).sub_const (z+1)
  simp only [zero_add, sub_self] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [Function.comp, mul_zero, add_zero, log_one, sub_zero, inv_inv, smul_eq_mul,
    div_eq_mul_inv]
  ring

lemma tendsto_inv_shift (z : ℂ) :
    Tendsto (fun n : ℕ => (z + n + 1)⁻¹) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => ((n:ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hca : ContinuousAt (fun e : ℂ => e / (1 + (z+1) * e)) 0 := by
    apply ContinuousAt.div continuousAt_id (by fun_prop) (by simp)
  have h4 := hca.tendsto.comp he
  simp only [zero_div] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [Function.comp]
  have h : 1 + (z+1) * (n:ℂ)⁻¹ = (z + n + 1) / n := by
    field_simp
    ring
  rw [h, div_div_eq_mul_div, inv_mul_cancel₀ hn0, one_div]

lemma tendsto_corr (z : ℂ) :
    Tendsto (fun n : ℕ => 1/(12*(z + n + 1)) - 1/(360*(z+n+1)^3)) atTop (𝓝 0) := by
  have h := tendsto_inv_shift z
  have h2 := (h.div_const 12).sub ((h.pow 3).div_const 360)
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self] at h2
  refine h2.congr ?_
  intro n
  simp only [one_div, mul_inv_rev, inv_pow]
  ring

lemma alg1 (G S a b : ℂ) (hS : S ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    G / (S * a) * S * b = G / (a / b) := by
  field_simp

lemma alg2 (G G' e a b : ℂ) (he : e ≠ 0) (h : e * G = G' * (a * b)) :
    G' / e * a * b = G := by
  field_simp
  linear_combination -h

lemma stirling_limit {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => Gamma (z + ((n+1 : ℕ) : ℂ)) / exp (Lf (z + ((n+1:ℕ):ℂ)))) atTop
      (𝓝 ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) := by
  have hG : Tendsto (fun n : ℕ => Gamma z / GammaSeq z n) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := Gamma z)).div (GammaSeq_tendsto_Gamma z)
      (Gamma_ne_zero_of_re_pos hz)
    rwa [div_self (Gamma_ne_zero_of_re_pos hz)] at this
  have hS : Tendsto (fun n : ℕ => ((Real.sqrt 2 * Stirling.stirlingSeq n : ℝ) : ℂ)) atTop
      (𝓝 ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) := by
    have h1 := (Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (Real.sqrt 2))
    rw [← Real.sqrt_mul (by norm_num)] at h1
    exact (continuous_ofReal.tendsto _).comp h1
  have hE : Tendsto (fun n : ℕ => exp (-((z + n + 1/2) * log (1 + (z+1)/n) - (z+1))
      - (1/(12*(z + n + 1)) - 1/(360*(z+n+1)^3)))) atTop (𝓝 1) := by
    have h1 := ((tendsto_log_term z).neg.sub (tendsto_corr z))
    simp only [neg_zero, sub_zero] at h1
    have h2 := (continuous_exp.tendsto 0).comp h1
    simpa [Function.comp_def] using h2
  have hAll := (hG.mul hS).mul hE
  simp only [one_mul, mul_one] at hAll
  refine hAll.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hprod := gamma_prod hz (n+1)
  have hcf := cpow_mul_factorial z n hn
  have hcf0 : (n : ℂ) ^ z * (n.factorial : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · rw [cpow_def_of_ne_zero hn0]; exact exp_ne_zero _
    · exact_mod_cast Nat.factorial_ne_zero n
  have hx : (1 + (z+1)/n : ℂ) ≠ 0 := by
    intro h
    have h2 := congrArg re h
    have h3 : ((z+1)/(n:ℂ)).re = (z.re + 1)/n := by
      rw [← ofReal_natCast, div_ofReal_re]; simp
    simp only [add_re, one_re, zero_re, h3] at h2
    have : 0 < (z.re + 1)/n := by positivity
    linarith
  have hlog : log (z + ((n+1:ℕ):ℂ)) = (Real.log n : ℂ) + log (1 + (z+1)/n) := by
    rw [← log_ofReal_mul hnr hx]
    congr 1
    push_cast
    field_simp
    ring
  have hLf : Lf (z + ((n+1:ℕ):ℂ)) = ((z + n + 1/2) * (Real.log n : ℂ) - n)
      - (-((z + n + 1/2) * log (1 + (z+1)/n) - (z+1))
      - (1/(12*(z + n + 1)) - 1/(360*(z+n+1)^3))) := by
    unfold Lf
    rw [hlog]
    push_cast
    ring
  have h1 : Gamma z / GammaSeq z n =
      Gamma (z + ((n+1:ℕ):ℂ)) / ((n : ℂ) ^ z * (n.factorial : ℂ)) := by
    rw [hprod, GammaSeq, div_div_eq_mul_div, mul_comm]
  rw [h1, hLf, Complex.exp_sub ((z + n + 1/2) * (Real.log n : ℂ) - n) _, hcf]
  have hs0 : ((Real.sqrt 2 * Stirling.stirlingSeq n : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hcf
    exact hcf0 hcf
  exact alg1 _ _ _ _ hs0 (exp_ne_zero _) (exp_ne_zero _)

theorem gamma_stirling {z : ℂ} (hz : 0 < z.re) (hs : Summable (fun j : ℕ => rr (z + j))) :
    Gamma z = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * exp (Lf z + ∑' j : ℕ, rr (z + j)) := by
  have h1 : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n+1), rr (z + j)) atTop
      (𝓝 (∑' j : ℕ, rr (z + j))) :=
    (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have h2 := (continuous_exp.tendsto _).comp h1
  have h3 := ((stirling_limit hz).mul_const (exp (Lf z))).mul h2
  have h4 : Tendsto (fun _ : ℕ => Gamma z) atTop
      (𝓝 (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * exp (Lf z) * exp (∑' j : ℕ, rr (z + j)))) := by
    refine h3.congr ?_
    intro n
    exact alg2 _ _ _ _ _ (exp_ne_zero _) (shift_identity hz (n+1))
  rw [tendsto_nhds_unique tendsto_const_nhds h4, exp_add]; ring

lemma rr_eq {w : ℂ} (hre : 0 < w.re) :
    rr w = (w + 1/2) * (log (1 + 1/w) - logTaylor 7 (1/w))
      - (50*w^3 + 135*w^2 + 114*w + 30) / (360 * w^6 * (w+1)^3) := by
  have hw0 : w ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hw1 : w + 1 ≠ 0 := by
    intro h; have h2 := congrArg re h; simp at h2; linarith
  have hx : (1 + 1/w : ℂ) ≠ 0 := by
    have h1 : (1 + 1/w : ℂ) = (w+1)/w := by field_simp
    rw [h1]; exact div_ne_zero hw1 hw0
  have hlog : log (w + 1) = log w + log (1 + 1/w) := by
    have h1 : w + 1 = w * (1 + 1/w) := by field_simp
    have ha1 : |arg w| < Real.pi/2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hre2 : 0 < (1 + 1/w).re := by
      simp only [one_div, add_re, one_re, inv_re]
      have : 0 < w.re / normSq w := div_pos hre (normSq_pos.mpr hw0)
      linarith
    have ha2 : |arg (1+1/w)| < Real.pi/2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre2)
    rw [abs_lt] at ha1 ha2
    have h2 := Complex.log_mul hw0 hx ⟨by linarith, by linarith⟩
    rw [← h1] at h2
    exact h2
  have hT : logTaylor 7 (1/w) =
      1/w - (1/w)^2/2 + (1/w)^3/3 - (1/w)^4/4 + (1/w)^5/5 - (1/w)^6/6 := by
    simp [logTaylor, Finset.sum_range_succ]; ring
  unfold rr Lf
  rw [hlog, hT]
  field_simp
  ring

lemma rr_bound {w : ℂ} (hre : 0 < w.re) (hw : 5 ≤ ‖w‖) : ‖rr w‖ ≤ (43/100) / ‖w‖^6 := by
  have hnpos : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.mp hnpos
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ‖w‖⁻¹ := ⟨_, rfl⟩
  have hupos : 0 < u := by rw [hu]; positivity
  have hu5 : u ≤ 1/5 := by
    rw [hu, inv_le_comm₀ hnpos (by norm_num)]; norm_num; exact hw
  have hr : ‖w‖ = u⁻¹ := by rw [hu, inv_inv]
  have hz : ‖(1/w : ℂ)‖ = u := by rw [hu]; simp
  have hE := norm_log_sub_logTaylor_le 6 (z := 1/w) (by rw [hz]; linarith)
  have hE' : ‖log (1 + 1/w) - logTaylor 7 (1/w)‖ ≤ (5/28) * u^7 := by
    refine hE.trans ?_
    rw [hz]
    have h1 : (1 - u)⁻¹ ≤ 5/4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h2 : 0 ≤ u^7 := by positivity
    norm_num
    nlinarith
  have hw1 : ‖w‖ ≤ ‖w + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero]
    nlinarith
  have hhalf : ‖w + 1/2‖ ≤ u⁻¹ + 1/2 := by
    calc ‖w + 1/2‖ ≤ ‖w‖ + ‖(1/2:ℂ)‖ := norm_add_le _ _
      _ = u⁻¹ + 1/2 := by rw [hr]; norm_num
  have hpoly : ‖50*w^3 + 135*w^2 + 114*w + 30‖ ≤ 50*‖w‖^3 + 135*‖w‖^2 + 114*‖w‖ + 30 := by
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans ?_) (by norm_num)
    refine add_le_add ((norm_add_le _ _).trans ?_) (by simp)
    refine add_le_add (by simp) (by simp)
  have hden : 360 * ‖w‖^6 * ‖w‖^3 ≤ ‖(360 * w^6 * (w+1)^3 : ℂ)‖ := by
    simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    have : ‖w‖^3 ≤ ‖w+1‖^3 := pow_le_pow_left₀ hnpos.le hw1 3
    have h6 : 0 ≤ 360 * ‖w‖^6 := by positivity
    nlinarith
  have hfrac : ‖(50*w^3 + 135*w^2 + 114*w + 30) / (360 * w^6 * (w+1)^3)‖ ≤
      (50*u^6 + 135*u^7 + 114*u^8 + 30*u^9)/360 := by
    rw [norm_div]
    have h1 : ‖50*w^3 + 135*w^2 + 114*w + 30‖ / ‖(360 * w^6 * (w+1)^3 : ℂ)‖ ≤
        (50*‖w‖^3 + 135*‖w‖^2 + 114*‖w‖ + 30) / (360 * ‖w‖^6 * ‖w‖^3) :=
      div_le_div₀ (by positivity) hpoly (by positivity) hden
    refine h1.trans (le_of_eq ?_)
    rw [hr]
    field_simp
  rw [rr_eq hre]
  have hfinal : (43/100) / ‖w‖^6 = (43/100) * u^6 := by rw [hr]; field_simp
  rw [hfinal]
  calc ‖(w + 1/2) * (log (1 + 1/w) - logTaylor 7 (1/w))
        - (50*w^3 + 135*w^2 + 114*w + 30) / (360 * w^6 * (w+1)^3)‖
      ≤ ‖(w + 1/2) * (log (1 + 1/w) - logTaylor 7 (1/w))‖
        + ‖(50*w^3 + 135*w^2 + 114*w + 30) / (360 * w^6 * (w+1)^3)‖ := norm_sub_le _ _
    _ ≤ (u⁻¹ + 1/2) * ((5/28) * u^7) + (50*u^6 + 135*u^7 + 114*u^8 + 30*u^9)/360 := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul hhalf hE' (norm_nonneg _) (by positivity)) hfrac
    _ = u^6 * ((5/28) * (1 + u/2) + (50 + 135*u + 114*u^2 + 30*u^3)/360) := by
        field_simp
    _ ≤ u^6 * (43/100) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hu2 : u^2 ≤ 1/25 := by nlinarith
        have hu3 : u^3 ≤ 1/125 := by nlinarith
        linarith
    _ = (43/100) * u^6 := by ring

lemma norm_shift_lower {y : ℝ} (hy : 5 ≤ y) (j : ℕ) :
    y ≤ ‖((1/4:ℂ) + y * I) + j‖ ∧ 4 * y^4 * (j:ℝ)^2 ≤ ‖((1/4:ℂ) + y * I) + j‖^6 := by
  have hsq : ‖((1/4:ℂ) + y * I) + j‖^2 = (1/4 + j)^2 + y^2 := by
    rw [Complex.sq_norm, normSq_apply]; simp; ring
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hN : 0 ≤ ‖((1/4:ℂ) + y * I) + j‖ := norm_nonneg _
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ‖((1/4:ℂ) + y * I) + j‖ := ⟨_, rfl⟩
  rw [← hNdef] at hsq hN ⊢
  have h1 : y^2 + (j:ℝ)^2 ≤ N^2 := by rw [hsq]; nlinarith
  constructor
  · nlinarith
  · have h2 : (y^2 + (j:ℝ)^2)^3 ≤ (N^2)^3 := pow_le_pow_left₀ (by positivity) h1 3
    have h3 : 4 * y^4 * (j:ℝ)^2 ≤ (y^2 + (j:ℝ)^2)^3 := by
      have ha : 0 ≤ y^2 := by positivity
      have hb : 0 ≤ (j:ℝ)^2 := by positivity
      nlinarith [mul_nonneg ha (sq_nonneg (y^2 - (j:ℝ)^2/2)), mul_nonneg ha (mul_nonneg hb hb),
        mul_nonneg hb (mul_nonneg hb hb)]
    calc 4 * y^4 * (j:ℝ)^2 ≤ (y^2 + (j:ℝ)^2)^3 := h3
      _ ≤ (N^2)^3 := h2
      _ = N^6 := by ring

lemma rr_sum {y : ℝ} (hy : 5 ≤ y) :
    Summable (fun j : ℕ => rr (((1/4:ℂ) + y * I) + j)) ∧
    ‖∑' j : ℕ, rr (((1/4:ℂ) + y * I) + j)‖ ≤
      (43/100) / (4*y^4) * (Real.pi^2/6) + (43/100)/y^6 := by
  have hy0 : 0 < y := by linarith
  have hb : ∀ j : ℕ, ‖rr (((1/4:ℂ) + y * I) + j)‖ ≤
      (43/100) / (4*y^4) * (1/(j:ℝ)^2) + (if j = 0 then (43/100)/y^6 else 0) := by
    intro j
    obtain ⟨h1, h2⟩ := norm_shift_lower hy j
    have hre : 0 < (((1/4:ℂ) + y * I) + j).re := by
      simp
      positivity
    have h3 := rr_bound hre (by linarith)
    refine h3.trans ?_
    by_cases hj : j = 0
    · subst hj
      simp only [Nat.cast_zero, add_zero] at h1 ⊢
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, mul_zero,
        ↓reduceIte, zero_add]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_left₀ hy0.le h1 6
    · simp only [hj, ↓reduceIte, add_zero]
      have hjpos : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
      have h4 : (43/100) / (4*y^4) * (1/(j:ℝ)^2) = (43/100) / (4 * y^4 * (j:ℝ)^2) := by
        field_simp
      rw [h4]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
  have hg : HasSum (fun j : ℕ => (43/100) / (4*y^4) * (1/(j:ℝ)^2)
      + (if j = 0 then (43/100)/y^6 else 0))
      ((43/100) / (4*y^4) * (Real.pi^2/6) + (43/100)/y^6) :=
    (hasSum_zeta_two.mul_left _).add (hasSum_ite_eq 0 _)
  exact ⟨Summable.of_norm_bounded hg.summable hb, tsum_of_norm_bounded hg hb⟩

lemma arctan_bounds {v : ℝ} (hv : 0 < v) : v - v^3 ≤ Real.arctan v ∧ Real.arctan v ≤ v := by
  have h0 : 0 < Real.arctan v := Real.arctan_pos.mpr hv
  constructor
  · have h1 := (Real.sin_lt h0).le
    rw [Real.sin_arctan] at h1
    refine le_trans ?_ h1
    have h2 : Real.sqrt (1 + v^2) ≤ 1 + v^2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg v, sq_nonneg (v^2)]
    have h3 : 0 < Real.sqrt (1 + v^2) := by positivity
    rw [le_div_iff₀ h3]
    have h4 : v - v^3 ≤ v / (1 + v^2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg v, sq_nonneg (v^2), mul_pos hv (sq_pos_of_pos hv)]
    by_cases h5 : 0 ≤ v - v^3
    · calc (v - v^3) * Real.sqrt (1 + v^2) ≤ (v - v^3) * (1 + v^2) :=
          mul_le_mul_of_nonneg_left h2 h5
        _ ≤ v := by
          rw [le_div_iff₀ (by positivity)] at h4
          exact h4
    · rw [not_le] at h5
      nlinarith
  · have h1 := Real.le_tan h0.le (Real.arctan_lt_pi_div_two v)
    rwa [Real.tan_arctan] at h1

lemma log_bounds {u : ℝ} (hu : 0 < u) : u - u^2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u := by
  constructor
  · have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + u)
    refine le_trans ?_ h1
    have h2 : (1 + u)⁻¹ ≤ 1 - u + u^2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith [mul_pos hu (sq_pos_of_pos hu)]
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
    linarith

lemma Lf_im {y : ℝ} (hy : 5 ≤ y) :
    |(Lf ((1/4:ℂ) + y * I)).im - (y * Real.log y - y - Real.pi/8 + 1/(96*y))| ≤
      (1/100) / y^3 := by
  have hy0 : 0 < y := by linarith
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (1/4:ℂ) + y * I := ⟨_, rfl⟩
  rw [← hz]
  have hre : z.re = 1/4 := by rw [hz]; simp
  have him : z.im = y := by rw [hz]; simp
  have hns : normSq z = 1/16 + y^2 := by rw [normSq_apply, hre, him]; ring
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hre; simp at hre
  -- the argument
  have harg : arg z = Real.pi/2 - Real.arctan (1/(4*y)) := by
    have h1 : |arg z| < Real.pi/2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hre]; norm_num))
    rw [abs_lt] at h1
    have h2 := Real.arctan_tan h1.1 h1.2
    rw [tan_arg, hre, him] at h2
    have h3 : y / (1/4) = (1/(4*y))⁻¹ := by field_simp
    rw [h3, Real.arctan_inv_of_pos (by positivity)] at h2
    exact h2.symm
  -- the modulus
  have hlogre : (log z).re = Real.log y + Real.log (1 + 1/(16*y^2)) / 2 := by
    rw [log_re]
    have h1 : ‖z‖ = Real.sqrt (1/16 + y^2) := by
      rw [← hns, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [h1, Real.log_sqrt (by positivity)]
    have h2 : 1/16 + y^2 = y^2 * (1 + 1/(16*y^2)) := by field_simp; ring
    rw [h2, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hlogim : (log z).im = Real.pi/2 - Real.arctan (1/(4*y)) := by rw [log_im, harg]
  have hinv : (1/(12*z)).im = -(y / (12 * (1/16 + y^2))) := by
    rw [one_div, inv_im, map_mul, hns]
    simp only [mul_im, him]
    norm_num
    field_simp
    norm_num
  have hq : |(1/(360*z^3)).im| ≤ (1/360) / y^3 := by
    refine (abs_im_le_norm _).trans ?_
    rw [norm_div, norm_one, norm_mul, norm_pow, Complex.norm_ofNat]
    have h1 : y ≤ ‖z‖ := by
      have h2 : y^2 ≤ ‖z‖^2 := by rw [Complex.sq_norm, hns]; linarith
      exact le_of_sq_le_sq h2 (norm_nonneg _) |> fun h => by
        nlinarith [norm_nonneg z]
    have h3 : y^3 ≤ ‖z‖^3 := pow_le_pow_left₀ hy0.le h1 3
    rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hLf : (Lf z).im = y * Real.log y - y - Real.pi/8
      + (Real.arctan (1/(4*y)) / 4 + y * Real.log (1 + 1/(16*y^2)) / 2
          - y / (12 * (1/16 + y^2))) - (1/(360*z^3)).im := by
    unfold Lf
    simp only [sub_im, add_im, mul_im, hinv, hlogre, hlogim, hre, him, sub_re]
    norm_num
    ring
  rw [hLf]
  obtain ⟨hA1, hA2⟩ := arctan_bounds (v := 1/(4*y)) (by positivity)
  obtain ⟨hL1, hL2⟩ := log_bounds (u := 1/(16*y^2)) (by positivity)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1/y := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have e1 : 1/(4*y) = r/4 := by rw [hr]; field_simp
  have e2 : 1/(16*y^2) = r^2/16 := by rw [hr]; field_simp
  have e3 : 1/(96*y) = r/96 := by rw [hr]; field_simp
  have e4 : (1/360) / y^3 = r^3/360 := by rw [hr]; field_simp
  have e5 : (1/100) / y^3 = r^3/100 := by rw [hr]; field_simp
  have hyr : y * r = 1 := by rw [hr]; field_simp
  rw [e1] at hA1 hA2
  rw [e2] at hL1 hL2
  rw [e4] at hq
  rw [e1, e2, e3, e5]
  have hL1' : r/16 - r^3/256 ≤ y * Real.log (1 + r^2/16) := by
    have h := mul_le_mul_of_nonneg_left hL1 hy0.le
    have h2 : y * (r^2/16 - (r^2/16)^2) = r/16 - r^3/256 := by
      have : y * (r^2/16 - (r^2/16)^2) = (y*r) * (r/16 - r^3/256) := by ring
      rw [this, hyr, one_mul]
    linarith
  have hL2' : y * Real.log (1 + r^2/16) ≤ r/16 := by
    have h := mul_le_mul_of_nonneg_left hL2 hy0.le
    have h2 : y * (r^2/16) = r/16 := by
      have : y * (r^2/16) = (y*r) * (r/16) := by ring
      rw [this, hyr, one_mul]
    linarith
  have hF : y / (12 * (1/16 + y^2)) = r / (12 * (1 + r^2/16)) := by
    rw [hr]; field_simp; ring
  have hF1 : r/12 - r^3/192 ≤ r / (12 * (1 + r^2/16)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_pos hr0 (mul_pos hr0 hr0), mul_pos (mul_pos hr0 hr0) (mul_pos hr0 (mul_pos hr0 hr0))]
  have hF2 : r / (12 * (1 + r^2/16)) ≤ r/12 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hr0 (mul_pos hr0 hr0)]
  rw [hF]
  have hr3 : 0 < r^3 := by positivity
  rw [abs_le] at hq ⊢
  have hA1' : r/4 - r^3/64 ≤ Real.arctan (r/4) := by
    have : (r/4)^3 = r^3/64 := by ring
    linarith
  constructor <;> linarith [hq.1, hq.2]

lemma phase_of (c : ℝ) (hc : 0 < c) (W : ℂ) :
    ((c:ℂ) * exp W) / ((‖(c:ℂ) * exp W‖ : ℝ) : ℂ) = exp ((W.im : ℂ) * I) := by
  have h1 : ‖(c:ℂ) * exp W‖ = c * Real.exp W.re := by
    rw [norm_mul, norm_exp, Complex.norm_of_nonneg hc.le]
  have h2 : exp W = exp (W.re : ℂ) * exp ((W.im:ℂ) * I) := by
    rw [← exp_add, re_add_im]
  rw [h1, h2]
  push_cast
  have h3 : exp (W.re:ℂ) ≠ 0 := exp_ne_zero _
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

lemma final_numeric {y : ℝ} (hy : 5 ≤ y) :
    (1/100)/y^3 + ((43/100) / (4*y^4) * (Real.pi^2/6) + (43/100)/y^6) ≤ 1/(2*y)^3 := by
  have hy0 : 0 < y := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1/y := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr5 : r ≤ 1/5 := by
    rw [hr]; exact one_div_le_one_div_of_le (by norm_num) hy
  have e1 : (1/100)/y^3 = r^3/100 := by rw [hr]; field_simp
  have e2 : (43/100) / (4*y^4) = (43/400) * r^4 := by rw [hr]; field_simp; norm_num
  have e3 : (43/100)/y^6 = (43/100) * r^6 := by rw [hr]; field_simp
  have e4 : 1/(2*y)^3 = r^3/8 := by rw [hr]; field_simp; norm_num
  rw [e1, e2, e3, e4]
  have hpi : Real.pi^2/6 ≤ 10/6 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  have hr3 : 0 < r^3 := by positivity
  have h4 : r^4 ≤ r^3 * (1/5) := by
    have : r^4 = r^3 * r := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hr5 hr3.le
  have h3 : r^3 ≤ 1/125 := by
    have := pow_le_pow_left₀ hr0.le hr5 3
    norm_num at this ⊢
    exact this
  have h6 : r^6 ≤ r^3 * (1/125) := by
    have : r^6 = r^3 * r^3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h3 hr3.le
  have h7 : (43/400) * r^4 * (Real.pi^2/6) ≤ (43/400) * r^4 * (10/6) :=
    mul_le_mul_of_nonneg_left hpi (by positivity)
  linarith

end SP

namespace TH

open Complex Filter Topology SP

lemma ne_neg_nat {w : ℂ} (hw : 0 < w.re) (m : ℕ) : w ≠ -(m : ℂ) := by
  intro h
  have h2 := congrArg re h
  simp at h2
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma continuousAt_Lf {w : ℂ} (hw : 0 < w.re) : ContinuousAt Lf w := by
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  have hs : w ∈ slitPlane := Or.inl hw
  have hlog : ContinuousAt log w := continuousAt_clog hs
  have h12 : (12 * w : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hw0
  have h3 : (360 * w^3 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hw0)
  have h : ContinuousAt (fun w : ℂ => (w - 1/2) * log w - w + 1/(12*w) - 1/(360*w^3)) w :=
    ((((continuousAt_id.sub continuousAt_const).mul hlog).sub continuousAt_id).add
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id) h12)).sub
      (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3)) h3)
  exact h

lemma continuousAt_rr {w : ℂ} (hw : 0 < w.re) : ContinuousAt rr w := by
  have h1 : ContinuousAt Lf (w + 1) := continuousAt_Lf (by simp; linarith)
  have h1' : ContinuousAt (fun w : ℂ => Lf (w + 1)) w :=
    ContinuousAt.comp (f := fun w : ℂ => w + 1) h1 (by fun_prop)
  have h : ContinuousAt (fun w : ℂ => Lf (w + 1) - Lf w - log w) w :=
    (h1'.sub (continuousAt_Lf hw)).sub (continuousAt_clog (Or.inl hw))
  exact h

lemma continuous_Lf_line : Continuous (fun u : ℝ => Lf ((1/4:ℂ) + u * I)) := by
  rw [continuous_iff_continuousAt]
  intro u
  exact ContinuousAt.comp (f := fun u : ℝ => (1/4:ℂ) + u * I) (continuousAt_Lf (by simp))
    (by fun_prop)

lemma continuous_rr_line (n : ℕ) :
    Continuous (fun u : ℝ => rr (((1/4:ℂ) + u * I) + (n : ℂ))) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hre : 0 < (((1/4:ℂ) + u * I) + (n : ℂ)).re := by simp; positivity
  exact ContinuousAt.comp (f := fun u : ℝ => ((1/4:ℂ) + u * I) + (n : ℂ)) (continuousAt_rr hre)
    (by fun_prop)

lemma rr_tail_bound (u : ℝ) (j : ℕ) :
    ‖rr (((1/4:ℂ) + u * I) + ((j + 5 : ℕ) : ℂ))‖ ≤ (43/100) * (1 / ((j + 5 : ℕ) : ℝ)^2) := by
  set w : ℂ := ((1/4:ℂ) + u * I) + ((j + 5 : ℕ) : ℂ) with hw
  have hre : w.re = 1/4 + ((j + 5 : ℕ) : ℝ) := by simp [hw]
  have hj : (5:ℝ) ≤ ((j + 5 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hn : ((j + 5 : ℕ) : ℝ) ≤ ‖w‖ := by
    have h1 := Complex.abs_re_le_norm w
    rw [hre] at h1
    have h2 := le_abs_self (1/4 + ((j + 5 : ℕ) : ℝ))
    linarith
  have h := rr_bound (w := w) (by rw [hre]; linarith) (by linarith)
  refine h.trans ?_
  rw [← div_eq_mul_one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have h1 : ((j + 5 : ℕ) : ℝ)^2 ≤ ‖w‖^2 := pow_le_pow_left₀ (by linarith) hn 2
  have h2 : ‖w‖^2 ≤ ‖w‖^6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

lemma summable_tail_bound :
    Summable (fun j : ℕ => (43/100 : ℝ) * (1 / ((j + 5 : ℕ) : ℝ)^2)) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  exact ((summable_nat_add_iff 5).mpr h).mul_left _

lemma summable_rr_line (u : ℝ) : Summable (fun j : ℕ => rr (((1/4:ℂ) + u * I) + (j : ℂ))) := by
  rw [← summable_nat_add_iff 5]
  exact Summable.of_norm_bounded summable_tail_bound (rr_tail_bound u)

lemma continuous_tsum_rr :
    Continuous (fun u : ℝ => ∑' j : ℕ, rr (((1/4:ℂ) + u * I) + (j : ℂ))) := by
  have h : (fun u : ℝ => ∑' j : ℕ, rr (((1/4:ℂ) + u * I) + (j : ℂ))) =
      fun u : ℝ => (∑ j ∈ Finset.range 5, rr (((1/4:ℂ) + u * I) + (j : ℂ)))
        + ∑' j : ℕ, rr (((1/4:ℂ) + u * I) + ((j + 5 : ℕ) : ℂ)) := by
    funext u
    exact ((summable_rr_line u).sum_add_tsum_nat_add 5).symm
  rw [h]
  apply Continuous.add
  · exact continuous_finsetSum _ (fun j _ => continuous_rr_line j)
  · exact continuous_tsum (fun j => continuous_rr_line (j + 5)) summable_tail_bound
      (fun j u => rr_tail_bound u j)

lemma continuous_digamma_line : Continuous (fun u : ℝ => digamma ((1/4:ℂ) + u * I)) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hre : 0 < ((1/4:ℂ) + u * I).re := by simp
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ Gamma {w : ℂ | 0 < w.re} :=
    fun w hw => (differentiableAt_Gamma w (ne_neg_nat hw)).differentiableWithinAt
  have hdc : ContinuousAt (deriv Gamma) ((1/4:ℂ) + u * I) :=
    ((hd.analyticOnNhd hopen).deriv _ hre).continuousAt
  have hc : ContinuousAt Gamma ((1/4:ℂ) + u * I) :=
    (differentiableAt_Gamma _ (ne_neg_nat hre)).continuousAt
  have h : ContinuousAt digamma ((1/4:ℂ) + u * I) := by
    rw [digamma_def]
    exact hdc.div hc (Gamma_ne_zero_of_re_pos hre)
  exact ContinuousAt.comp (f := fun u : ℝ => (1/4:ℂ) + u * I) h (by fun_prop)

/-- On the line `Re = 1/4`, Gamma is `Γ(1/4)` times the exponential of `i` times the integral of
digamma. -/
lemma gamma_line (u : ℝ) :
    Gamma ((1/4:ℂ) + u * I) =
      Gamma (1/4) * exp (I * ∫ v in (0:ℝ)..u, digamma ((1/4:ℂ) + v * I)) := by
  set Q : ℝ → ℂ := fun u => ∫ v in (0:ℝ)..u, digamma ((1/4:ℂ) + v * I) with hQ
  have hQd : ∀ u : ℝ, HasDerivAt Q (digamma ((1/4:ℂ) + u * I)) u := fun u =>
    (continuous_digamma_line.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hγ : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (1/4:ℂ) + u * I) I u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    simpa using (h1.mul_const I).const_add (1/4:ℂ)
  have hG : ∀ u : ℝ, HasDerivAt (fun u : ℝ => Gamma ((1/4:ℂ) + u * I))
      (I • deriv Gamma ((1/4:ℂ) + u * I)) u := by
    intro u
    have hd : DifferentiableAt ℂ Gamma ((1/4:ℂ) + u * I) :=
      differentiableAt_Gamma _ (ne_neg_nat (by simp))
    exact HasDerivAt.scomp u hd.hasDerivAt (hγ u)
  set k : ℝ → ℂ := fun u => Gamma ((1/4:ℂ) + u * I) * exp (-(I * Q u)) with hk
  have hkd : ∀ u, HasDerivAt k 0 u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => exp (-(I * Q x)))
        (exp (-(I * Q u)) * -(I * digamma ((1/4:ℂ) + u * I))) u :=
      ((hQd u).const_mul I).neg.cexp
    have h2 := (hG u).mul h1
    have hne : Gamma ((1/4:ℂ) + u * I) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
    have hz : I • deriv Gamma ((1/4:ℂ) + u * I) * exp (-(I * Q u)) +
        Gamma ((1/4:ℂ) + u * I) * (exp (-(I * Q u)) * -(I * digamma ((1/4:ℂ) + u * I))) = 0 := by
      rw [digamma_def, logDeriv_apply, smul_eq_mul]
      have hc : deriv Gamma ((1/4:ℂ) + u * I) / Gamma ((1/4:ℂ) + u * I) *
          Gamma ((1/4:ℂ) + u * I) = deriv Gamma ((1/4:ℂ) + u * I) := div_mul_cancel₀ _ hne
      linear_combination (-(I * exp (-(I * Q u)))) * hc
    rw [hz] at h2
    exact h2
  have hconst : k u = k 0 :=
    is_const_of_deriv_eq_zero (fun x => (hkd x).differentiableAt) (fun x => (hkd x).deriv) u 0
  have hk0 : k 0 = Gamma (1/4) := by simp [hk, hQ]
  have hu : Gamma ((1/4:ℂ) + u * I) = k u * exp (I * Q u) := by
    simp only [hk]
    rw [mul_assoc, ← exp_add]
    simp
  rw [hu, hconst, hk0]

lemma Lf_real {x : ℝ} (hx : 0 < x) : (Lf (x:ℂ)).im = 0 := by
  unfold Lf
  rw [← ofReal_log hx.le]
  have h : ((x:ℂ) - 1/2) * ((Real.log x : ℝ) : ℂ) - x + 1/(12 * (x:ℂ)) - 1/(360 * (x:ℂ)^3) =
      (((x - 1/2) * Real.log x - x + 1/(12*x) - 1/(360*x^3) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, ofReal_im]

lemma rr_real {x : ℝ} (hx : 0 < x) : (rr (x:ℂ)).im = 0 := by
  unfold rr
  have h1 : (x:ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, sub_im, sub_im, Lf_real hx, Lf_real (by linarith), ← ofReal_log hx.le, ofReal_im]
  ring

/-- The branch: the integral of the real part of digamma is the imaginary part of the Stirling
logarithm. -/
lemma branch (y : ℝ) :
    (∫ v in (0:ℝ)..y, (digamma ((1/4:ℂ) + v * I)).re) =
      (Lf ((1/4:ℂ) + y * I) + ∑' j : ℕ, rr (((1/4:ℂ) + y * I) + (j : ℂ))).im := by
  set Λ : ℝ → ℂ := fun u => Lf ((1/4:ℂ) + u * I) + ∑' j : ℕ, rr (((1/4:ℂ) + u * I) + (j : ℂ))
    with hΛ
  set Q : ℝ → ℂ := fun u => ∫ v in (0:ℝ)..u, digamma ((1/4:ℂ) + v * I) with hQ
  set D : ℝ → ℝ := fun u => (Λ u).im - (Q u).re with hD
  have hΛc : Continuous Λ := continuous_Lf_line.add continuous_tsum_rr
  have hQc : Continuous Q := intervalIntegral.continuous_primitive
    (fun a b => continuous_digamma_line.intervalIntegrable a b) 0
  have hDc : Continuous D := (continuous_im.comp hΛc).sub (continuous_re.comp hQc)
  have hs2 : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hG4 : 0 < Real.Gamma (1/4) := Real.Gamma_pos_of_pos (by norm_num)
  have hrel : ∀ u : ℝ, exp (Λ u - I * Q u) =
      ((Real.Gamma (1/4) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    intro u
    have h1 := gamma_stirling (z := (1/4:ℂ) + u * I) (by simp) (summable_rr_line u)
    have h2 := gamma_line u
    have h3 : Gamma (1/4 : ℂ) = ((Real.Gamma (1/4) : ℝ) : ℂ) := by
      have h4 : ((1/4 : ℝ) : ℂ) = 1/4 := by push_cast; ring
      rw [← h4, Complex.Gamma_ofReal]
    rw [h2, h3] at h1
    have hsc : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs2.ne'
    rw [exp_sub]
    push_cast
    rw [div_eq_div_iff (exp_ne_zero _) hsc, h1]
    ring
  have hsc : ∀ u, Real.sin (D u) = 0 ∧ 0 < Real.cos (D u) := by
    intro u
    have h := hrel u
    have hc : 0 < Real.Gamma (1/4) / Real.sqrt (2 * Real.pi) := div_pos hG4 hs2
    have hD' : (Λ u - I * Q u).im = D u := by simp [hD]
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [Complex.exp_re, hD', ofReal_re] at hre
    rw [Complex.exp_im, hD', ofReal_im] at him
    have hpos := Real.exp_pos (Λ u - I * Q u).re
    constructor
    · rcases mul_eq_zero.mp him with h0 | h0
      · exact absurd h0 hpos.ne'
      · exact h0
    · by_contra hneg
      have hneg' := not_lt.mp hneg
      nlinarith
  have hD0 : D 0 = 0 := by
    have hQ0 : Q 0 = 0 := by simp [hQ]
    have hz : ∀ j : ℕ, ((1/4:ℂ) + ((0:ℝ):ℂ) * I) + (j : ℂ) = ((1/4 + j : ℝ) : ℂ) := by
      intro j; push_cast; ring
    have hz0 : (1/4:ℂ) + ((0:ℝ):ℂ) * I = ((1/4 : ℝ) : ℂ) := by push_cast; ring
    have hs : (∑' j : ℕ, rr (((1/4:ℂ) + ((0:ℝ):ℂ) * I) + (j : ℂ))).im = 0 := by
      have hj : ∀ j : ℕ, (rr (((1/4:ℂ) + ((0:ℝ):ℂ) * I) + (j : ℂ))).im = 0 := by
        intro j
        rw [hz j]
        exact rr_real (by positivity)
      rw [Complex.im_tsum (summable_rr_line 0), tsum_congr hj, tsum_zero]
    simp only [hD, hΛ, hQ0, add_im, hs, zero_re, sub_zero, add_zero]
    rw [hz0]
    exact Lf_real (by norm_num)
  have hDy : D y = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp (hsc y).1
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
      exact hne hn.symm
    have hpi := Real.pi_pos
    rcases lt_or_gt_of_ne hn0 with hneg | hpos
    · have hn1 : (n:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have hle : D y ≤ -Real.pi := by rw [← hn]; nlinarith
      have hmem : -(Real.pi/2) ∈ Set.Icc (D y) (D 0) := ⟨by linarith, by rw [hD0]; linarith⟩
      obtain ⟨x, hx⟩ := intermediate_value_univ y 0 hDc hmem
      have hcos := (hsc x).2
      rw [hx, Real.cos_neg, Real.cos_pi_div_two] at hcos
      exact lt_irrefl _ hcos
    · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hpos
      have hle : Real.pi ≤ D y := by rw [← hn]; nlinarith
      have hmem : Real.pi/2 ∈ Set.Icc (D 0) (D y) := ⟨by rw [hD0]; linarith, by linarith⟩
      obtain ⟨x, hx⟩ := intermediate_value_univ 0 y hDc hmem
      have hcos := (hsc x).2
      rw [hx, Real.cos_pi_div_two] at hcos
      exact lt_irrefl _ hcos
  have hre : (Q y).re = ∫ v in (0:ℝ)..y, (digamma ((1/4:ℂ) + v * I)).re := by
    have h := Complex.reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      (continuous_digamma_line.intervalIntegrable 0 y)
    exact h.symm
  rw [← hre]
  simp only [hD] at hDy
  linarith

end TH

end

namespace TuringInt

open Real Set Filter MeasureTheory Topology Interval

/-- The order of zeta is finite away from the pole. -/
lemma zeta_order_ne_top {z : ℂ} (hz : z ≠ 1) : analyticOrderAt riemannZeta z ≠ ⊤ := by
  have h2 : analyticOrderAt riemannZeta 2 ≠ ⊤ := by
    have h0 : analyticOrderAt riemannZeta 2 = 0 := by
      rw [(analyticOn_riemannZeta 2 (by norm_num)).analyticOrderAt_eq_zero]
      exact riemannZeta_ne_zero_of_one_le_re (by norm_num)
    simp [h0]
  exact analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected (by norm_num) hz h2

/-- On a compact set, `log ‖f‖` is a finite combination of `log ‖· - u‖` plus `log ‖g‖` with `g`
analytic and zero-free, off a finite set. -/
lemma log_factor {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K)
    (hord : ∀ u ∈ K, analyticOrderAt f u ≠ ⊤) :
    ∃ (S : Finset ℂ) (D : ℂ → ℤ) (g : ℂ → ℂ) (E : Set ℂ), E.Finite ∧ AnalyticOnNhd ℂ g K ∧
      (∀ z ∈ K, g z ≠ 0) ∧
      ∀ z ∈ K, z ∉ E →
        Real.log ‖f z‖ = ∑ u ∈ S, (D u : ℝ) * Real.log ‖z - u‖ + Real.log ‖g z‖ := by
  have hm : MeromorphicOn f K := hf.meromorphicOn
  have h2 : ∀ u : K, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    rw [(hf u u.2).meromorphicOrderAt_eq]
    have := hord u u.2
    intro h
    apply this
    simpa using h
  have h3 := (MeromorphicOn.divisor f K).finiteSupport hK
  obtain ⟨g, hg, hg0, hfg⟩ := hm.extract_zeros_poles h2 h3
  have hlog := MeromorphicOn.extract_zeros_poles_log hg0 hfg
  have hE := hK.finite_sdiff_of_mem_codiscreteWithin hlog
  refine ⟨h3.toFinset, MeromorphicOn.divisor f K, g, _, hE, hg, fun z hz => hg0 ⟨z, hz⟩, ?_⟩
  intro z hz hzE
  have hmem : z ∈ {x | (fun z => Real.log ‖f z‖) x =
      (∑ᶠ u, (fun z => ((MeromorphicOn.divisor f K u : ℤ) : ℝ) * Real.log ‖z - u‖) +
        fun z => Real.log ‖g z‖) x} := by
    by_contra hcon
    exact hzE ⟨hz, hcon⟩
  have hmem' : Real.log ‖f z‖ =
      (∑ᶠ u, (fun z => ((MeromorphicOn.divisor f K u : ℤ) : ℝ) * Real.log ‖z - u‖)) z +
        Real.log ‖g z‖ := hmem
  rw [hmem', finsum_eq_sum_of_support_subset (s := h3.toFinset)]
  · simp [Finset.sum_apply]
  · intro u hu
    simp only [Finite.coe_toFinset, Function.mem_support]
    intro h0
    apply hu
    funext w
    simp [h0]

/-- The elementary bound that dominates `log ‖σ + t i - u‖`. -/
lemma abs_log_norm_le (σ t : ℝ) (u : ℂ) (hσ : σ ≠ u.re) :
    |Real.log ‖(σ : ℂ) + t * Complex.I - u‖| ≤
      |Real.log (σ - u.re)| + (|σ - u.re| + |t - u.im|) := by
  set z : ℂ := (σ : ℂ) + t * Complex.I - u with hz
  have hre : z.re = σ - u.re := by simp [hz]
  have him : z.im = t - u.im := by simp [hz]
  have h1 : |σ - u.re| ≤ ‖z‖ := by rw [← hre]; exact Complex.abs_re_le_norm z
  have h2 : ‖z‖ ≤ |σ - u.re| + |t - u.im| := by
    rw [← hre, ← him]; exact Complex.norm_le_abs_re_add_abs_im z
  have hpos : 0 < |σ - u.re| := abs_pos.mpr (sub_ne_zero.mpr hσ)
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hpos h1
  rcases le_or_gt 1 ‖z‖ with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have := Real.log_le_sub_one_of_pos hzpos
    have := abs_nonneg (Real.log (σ - u.re))
    linarith
  · rw [abs_of_nonpos (Real.log_nonpos hzpos.le h.le)]
    have hl : Real.log (σ - u.re) ≤ Real.log ‖z‖ := by
      rw [← Real.log_abs (σ - u.re)]; exact Real.log_le_log hpos h1
    have := neg_abs_le (Real.log (σ - u.re))
    have := abs_nonneg (σ - u.re)
    have := abs_nonneg (t - u.im)
    linarith

/-- Continuity of zeta along horizontal lines off the real axis. -/
lemma zeta_line_ne_one (σ : ℝ) {t : ℝ} (ht : t ≠ 0) : (σ : ℂ) + t * Complex.I ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact ht this

lemma continuous_zeta_line {t : ℝ} (ht : t ≠ 0) :
    Continuous (fun σ : ℝ => riemannZeta ((σ : ℂ) + t * Complex.I)) := by
  rw [continuous_iff_continuousAt]
  intro σ
  have h1 : ContinuousAt riemannZeta ((σ : ℂ) + t * Complex.I) :=
    (differentiableAt_riemannZeta (zeta_line_ne_one σ ht)).continuousAt
  exact ContinuousAt.comp (f := fun σ : ℝ => (σ : ℂ) + t * Complex.I) h1 (by fun_prop)

lemma measurable_log_zeta_line {t : ℝ} (ht : t ≠ 0) :
    Measurable (fun σ : ℝ => Real.log ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖) :=
  Real.measurable_log.comp (continuous_zeta_line ht).norm.measurable

lemma uIoc_sub : Ι (1/2:ℝ) (5/4) ⊆ Icc (1/2:ℝ) (5/4) := by
  rw [uIoc_of_le (by norm_num)]; exact Ioc_subset_Icc_self

/-- `J` is continuous on every compact interval of positive heights. -/
lemma J_continuousOn (t₁ t₂ : ℝ) (h1 : 0 < t₁) :
    ContinuousOn (fun t : ℝ => ∫ σ in (1/2:ℝ)..(5/4),
      Real.log ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖) (Icc t₁ t₂) := by
  set K : Set ℂ := Icc (1/2:ℝ) (5/4) ×ℂ Icc t₁ t₂ with hKdef
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hmemK : ∀ σ t : ℝ, σ ∈ Icc (1/2:ℝ) (5/4) → t ∈ Icc t₁ t₂ →
      (σ : ℂ) + t * Complex.I ∈ K := by
    intro σ t hσ ht
    rw [hKdef, Complex.mem_reProdIm]
    exact ⟨by simpa using hσ, by simpa using ht⟩
  have hK1 : K ⊆ {1}ᶜ := by
    intro z hz h
    rw [hKdef, Complex.mem_reProdIm] at hz
    have h0 : z.im = 0 := by rw [mem_singleton_iff.mp h]; simp
    linarith [hz.2.1]
  obtain ⟨S, D, g, E, hE, hg, hg0, hfac⟩ := log_factor hK (analyticOn_riemannZeta.mono hK1)
    (fun u hu => zeta_order_ne_top (hK1 hu))
  have hgc : ContinuousOn (fun z => Real.log ‖g z‖) K := by
    intro z hz
    exact ((hg z hz).continuousAt.norm.log (by simpa using hg0 z hz)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hgc
  intro t₀ ht₀
  apply intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun σ => ∑ u ∈ S, |(D u : ℝ)| *
      (|Real.log (σ - u.re)| + (|σ - u.re| + (t₂ + |u.im|))) + C)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (measurable_log_zeta_line (by linarith [ht.1])).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hfin1 : {σ : ℝ | (σ : ℂ) + t * Complex.I ∈ E}.Finite :=
      hE.preimage (fun a _ b _ hab => by simpa using hab)
    have hfin2 : (Complex.re '' (S : Set ℂ)).Finite := S.finite_toSet.image _
    filter_upwards [hfin1.countable.ae_notMem volume, hfin2.countable.ae_notMem volume]
      with σ hσ1 hσ2 hσ
    have hz := hmemK σ t (uIoc_sub hσ) ht
    rw [Real.norm_eq_abs, hfac _ hz hσ1]
    have hC' := hC _ hz
    rw [Real.norm_eq_abs] at hC'
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum ?_)) hC')
    intro u hu
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hne : σ ≠ u.re := fun h => hσ2 ⟨u, hu, h.symm⟩
    refine (abs_log_norm_le σ t u hne).trans ?_
    have : |t - u.im| ≤ t₂ + |u.im| := by
      calc |t - u.im| ≤ |t| + |u.im| := abs_sub _ _
        _ ≤ t₂ + |u.im| := by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2]
    linarith
  · apply IntervalIntegrable.add _ intervalIntegrable_const
    have hsum : (fun σ : ℝ => ∑ u ∈ S, |(D u : ℝ)| *
        (|Real.log (σ - u.re)| + (|σ - u.re| + (t₂ + |u.im|)))) =
        ∑ u ∈ S, fun σ : ℝ => |(D u : ℝ)| *
          (|Real.log (σ - u.re)| + (|σ - u.re| + (t₂ + |u.im|))) := by
      funext σ; simp [Finset.sum_apply]
    rw [hsum]
    apply IntervalIntegrable.sum
    intro u hu
    apply IntervalIntegrable.const_mul
    apply IntervalIntegrable.add
    · have h := (intervalIntegral.intervalIntegrable_log' (a := 1/2 - u.re) (b := 5/4 - u.re)).comp_sub_right u.re
      simpa using h.abs
    · apply Continuous.intervalIntegrable; fun_prop
  · have hfin : {σ : ℝ | (σ : ℂ) + t₀ * Complex.I ∈ K ∩ riemannZetaZeros}.Finite :=
      hK.inter_riemannZetaZeros_finite.preimage (fun a _ b _ hab => by simpa using hab)
    filter_upwards [hfin.countable.ae_notMem volume] with σ hσ1 hσ
    have hz := hmemK σ t₀ (uIoc_sub hσ) ht₀
    have hne : riemannZeta ((σ : ℂ) + t₀ * Complex.I) ≠ 0 := fun h => hσ1 ⟨hz, h⟩
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt riemannZeta ((σ : ℂ) + t₀ * Complex.I) :=
      (differentiableAt_riemannZeta (hK1 hz)).continuousAt
    have h2 : ContinuousAt (fun t : ℝ => riemannZeta ((σ : ℂ) + t * Complex.I)) t₀ :=
      ContinuousAt.comp (f := fun t : ℝ => (σ : ℂ) + t * Complex.I) h1 (by fun_prop)
    exact h2.norm.log (by simpa using hne)

/-- Derivative of `log ‖f‖` along a vertical line. -/
lemma hasDerivAt_log_norm_vert {f : ℂ → ℂ} {σ t : ℝ}
    (hf : DifferentiableAt ℂ f ((σ : ℂ) + t * Complex.I))
    (h0 : f ((σ : ℂ) + t * Complex.I) ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ‖f ((σ : ℂ) + t * Complex.I)‖)
      (-(logDeriv f ((σ : ℂ) + t * Complex.I)).im) t := by
  set z : ℂ := (σ : ℂ) + t * Complex.I with hz
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hγ : HasDerivAt (fun t : ℝ => (σ : ℂ) + t * Complex.I) Complex.I t := by
    simpa using (h1.mul_const Complex.I).const_add (σ : ℂ)
  have hc : HasDerivAt (fun t : ℝ => f ((σ : ℂ) + t * Complex.I)) (Complex.I • deriv f z) t :=
    HasDerivAt.scomp t hf.hasDerivAt hγ
  have hn := hc.norm_sq
  have hpos : ‖f z‖ ^ 2 ≠ 0 := by positivity
  have hl := (hn.log hpos).const_mul (1/2 : ℝ)
  have hfun : (fun t : ℝ => Real.log ‖f ((σ : ℂ) + t * Complex.I)‖) =
      fun t : ℝ => (1/2 : ℝ) * Real.log (‖f ((σ : ℂ) + t * Complex.I)‖ ^ 2) := by
    funext s; rw [Real.log_pow]; push_cast; ring
  rw [hfun]
  have hval : -(logDeriv f z).im =
      1 / 2 * (2 * inner ℝ (f z) (Complex.I • deriv f z) / ‖f z‖ ^ 2) := by
    have hns : Complex.normSq (f z) ≠ 0 := by simpa [Complex.normSq_eq_norm_sq] using hpos
    rw [Complex.inner, logDeriv_apply, Complex.div_im, ← Complex.normSq_eq_norm_sq]
    simp
    field_simp
    ring
  rw [hval]
  exact hl

/-- `J` is differentiable at heights whose segment carries no zero. -/
lemma J_hasDerivAt (t₀ : ℝ) (h0 : 0 < t₀)
    (hz : ∀ σ ∈ Icc (1/2:ℝ) (5/4), riemannZeta ((σ : ℂ) + t₀ * Complex.I) ≠ 0) :
    HasDerivAt (fun t : ℝ => ∫ σ in (1/2:ℝ)..(5/4),
        Real.log ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖)
      (∫ σ in (1/2:ℝ)..(5/4), -(logDeriv riemannZeta ((σ : ℂ) + t₀ * Complex.I)).im) t₀ := by
  set V : Set ℂ := {1}ᶜ ∩ riemannZetaZerosᶜ with hV
  have hVo : IsOpen V := isOpen_compl_singleton.inter isClosed_riemannZetaZeros.isOpen_compl
  set K₀ : Set ℂ := (fun σ : ℝ => (σ : ℂ) + t₀ * Complex.I) '' Icc (1/2:ℝ) (5/4) with hK₀
  have hK₀c : IsCompact K₀ := isCompact_Icc.image (by fun_prop)
  have hK₀V : K₀ ⊆ V := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨zeta_line_ne_one σ h0.ne', hz σ hσ⟩
  obtain ⟨δ, hδ, hδV⟩ := hK₀c.exists_cthickening_subset_open hVo hK₀V
  have hmemV : ∀ σ t : ℝ, σ ∈ Icc (1/2:ℝ) (5/4) → |t - t₀| ≤ δ →
      (σ : ℂ) + t * Complex.I ∈ V := by
    intro σ t hσ ht
    apply hδV
    refine Metric.mem_cthickening_of_dist_le _ ((σ : ℂ) + t₀ * Complex.I) δ K₀ ⟨σ, hσ, rfl⟩ ?_
    rw [Complex.dist_eq]
    have h : (σ : ℂ) + t * Complex.I - ((σ : ℂ) + t₀ * Complex.I) =
        ((t - t₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact ht
  set R : Set ℂ := Icc (1/2:ℝ) (5/4) ×ℂ Icc (t₀ - δ) (t₀ + δ) with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hRV : R ⊆ V := by
    intro z hz
    rw [hR, Complex.mem_reProdIm] at hz
    have h := hmemV z.re z.im hz.1 (abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
    rwa [Complex.re_add_im] at h
  have hdiff : ∀ z ∈ V, DifferentiableAt ℂ riemannZeta z :=
    fun z hz => differentiableAt_riemannZeta hz.1
  have hcont : ContinuousOn (fun z => (logDeriv riemannZeta z).im) V := by
    have hd : ContinuousOn (deriv riemannZeta) V := by
      have h : AnalyticOnNhd ℂ (deriv riemannZeta) {1}ᶜ := analyticOn_riemannZeta.deriv
      exact h.continuousOn.mono inter_subset_left
    have hζ : ContinuousOn riemannZeta V :=
      fun z hz => (hdiff z hz).continuousAt.continuousWithinAt
    have h : ContinuousOn (logDeriv riemannZeta) V := hd.div hζ (fun z (hz : z ∈ V) => hz.2)
    exact Complex.continuous_im.comp_continuousOn h
  obtain ⟨C, hC⟩ := hRc.exists_bound_of_continuousOn (hcont.mono hRV)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
    (F := fun t σ => Real.log ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖)
    (F' := fun t σ => -(logDeriv riemannZeta ((σ : ℂ) + t * Complex.I)).im)
    (x₀ := t₀) (s := Metric.closedBall t₀ δ) (a := 1/2) (b := 5/4) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds t₀ hδ) ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · filter_upwards [lt_mem_nhds h0] with t ht
    exact (measurable_log_zeta_line ht.ne').aestronglyMeasurable
  · apply ContinuousOn.intervalIntegrable
    intro σ hσ
    rw [uIcc_of_le (by norm_num)] at hσ
    have hv := hmemV σ t₀ hσ (by simpa using hδ.le)
    have h1 : ContinuousAt riemannZeta ((σ : ℂ) + t₀ * Complex.I) := (hdiff _ hv).continuousAt
    have h2 : ContinuousAt (fun σ : ℝ => riemannZeta ((σ : ℂ) + t₀ * Complex.I)) σ :=
      ContinuousAt.comp (f := fun σ : ℝ => (σ : ℂ) + t₀ * Complex.I) h1 (by fun_prop)
    exact (h2.norm.log (norm_ne_zero_iff.mpr hv.2)).continuousWithinAt
  · have h : ContinuousOn (fun σ : ℝ => -(logDeriv riemannZeta ((σ : ℂ) + t₀ * Complex.I)).im)
        (Ι (1/2:ℝ) (5/4)) :=
      (hcont.comp (f := fun σ : ℝ => (σ : ℂ) + t₀ * Complex.I) (s := Ι (1/2:ℝ) (5/4))
        (by fun_prop) (fun σ hσ => hmemV σ t₀ (uIoc_sub hσ) (by simpa using hδ.le))).neg
    exact h.aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall (fun σ hσ t ht => ?_)
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    have hzR : (σ : ℂ) + t * Complex.I ∈ R := by
      rw [hR, Complex.mem_reProdIm]
      have hab := abs_le.mp ht
      have him : ((σ : ℂ) + t * Complex.I).im = t := by simp
      refine ⟨by simpa using uIoc_sub hσ, ?_⟩
      rw [him]
      exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
    simpa using hC _ hzR
  · exact intervalIntegrable_const
  · refine Eventually.of_forall (fun σ hσ t ht => ?_)
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    have hv := hmemV σ t (uIoc_sub hσ) ht
    exact hasDerivAt_log_norm_vert (hdiff _ hv) hv.2

end TuringInt

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H3_R1.H1 := by
  refine ⟨⟨TL.cnt1, TL.cnt2⟩, ?_, ⟨TL.continuous_arg, TL.integral_arg_le⟩, ?_⟩
  · -- TH
    constructor
    · have hc : Continuous (fun u : ℝ => (Complex.digamma ((1/4:ℂ) + u * Complex.I)).re) :=
        Complex.continuous_re.comp TH.continuous_digamma_line
      have hp := intervalIntegral.continuous_primitive (μ := MeasureTheory.volume)
        (fun a b => hc.intervalIntegrable a b) 0
      exact hp.comp (continuous_id.div_const 2)
    · intro T hT
      obtain ⟨y, rfl⟩ : ∃ y : ℝ, T = 2 * y := ⟨T/2, by ring⟩
      have e : 2 * y / 2 = y := by ring
      rw [e]
      have hy5 : 5 ≤ y := by linarith
      have hy0 : 0 < y := by linarith
      have hpi : 0 < Real.pi := Real.pi_pos
      have hb := TH.branch y
      obtain ⟨hsum, hS⟩ := SP.rr_sum hy5
      have hLf := SP.Lf_im hy5
      have hfin := SP.final_numeric hy5
      obtain ⟨S, hSdef⟩ : ∃ S : ℂ, S = ∑' j : ℕ, SP.rr (((1/4:ℂ) + y * Complex.I) + j) := ⟨_, rfl⟩
      rw [← hSdef] at hb hS
      have hb' : (∫ u in (0:ℝ)..y, (Complex.digamma (1/4 + u * Complex.I)).re) =
          (SP.Lf ((1/4:ℂ) + y * Complex.I)).im + S.im := by
        rw [← Complex.add_im]; exact hb
      rw [hb']
      have hTy : y * Real.log (2 * y / (2 * Real.pi)) - y - Real.pi / 8 + 1 / (48 * (2 * y)) =
          y * Real.log y - y - Real.pi/8 + 1/(96*y) - Real.log Real.pi * y := by
        have h1 : 2*y/(2*Real.pi) = y/Real.pi := by field_simp
        rw [h1, Real.log_div hy0.ne' hpi.ne']
        field_simp; ring
      rw [hTy]
      have hSim : |S.im| ≤ ‖S‖ := Complex.abs_im_le_norm S
      have h2 : (1:ℝ) / (2 * y)^3 ≤ 2 / (2 * y)^3 := by
        apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc |(SP.Lf ((1/4:ℂ) + y * Complex.I)).im + S.im - y * Real.log Real.pi
            - (y * Real.log y - y - Real.pi/8 + 1/(96*y) - Real.log Real.pi * y)|
          = |((SP.Lf ((1/4:ℂ) + y * Complex.I)).im
            - (y * Real.log y - y - Real.pi/8 + 1/(96*y))) + S.im| := by
            congr 1; ring
        _ ≤ |(SP.Lf ((1/4:ℂ) + y * Complex.I)).im - (y * Real.log y - y - Real.pi/8 + 1/(96*y))|
            + |S.im| := abs_add_le _ _
        _ ≤ (1/100)/y^3 + ((43/100) / (4*y^4) * (Real.pi^2/6) + (43/100)/y^6) :=
            add_le_add hLf (hSim.trans hS)
        _ ≤ 1 / (2 * y)^3 := hfin
        _ ≤ 2 / (2 * y)^3 := h2
  · -- INT
    intro t₁ t₂ h1 h12 F hF hFeq
    have hcount : (Complex.im '' riemannZetaZeros).Countable := by
      apply Set.Countable.image
      have hsub : riemannZetaZeros ⊆ ⋃ n : ℕ, Metric.closedBall (0:ℂ) n ∩ riemannZetaZeros := by
        intro z hz
        obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
        exact Set.mem_iUnion.mpr ⟨n, by simpa using hn, hz⟩
      exact (Set.countable_iUnion fun n : ℕ =>
        ((isCompact_closedBall (0:ℂ) n).inter_riemannZetaZeros_finite).countable).mono hsub
    have key := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
      (fun t : ℝ => ∫ σ in (1/2:ℝ)..(5/4), Real.log ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖) F
      h12.le hcount (TuringInt.J_continuousOn t₁ t₂ h1) ?_ hF
    · exact key
    · intro t ht
      have hnz : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t := fun ρ hρ him => ht.2 ⟨ρ, hρ, him⟩
      rw [hFeq t ht.1 hnz, ← intervalIntegral.integral_neg]
      exact TuringInt.J_hasDerivAt t (h1.trans ht.1.1) (fun σ _ h => hnz _ h (by simp))
