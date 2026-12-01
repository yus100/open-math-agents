import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H3_R1
import Mathlib

-- Step Firoozbakht.firoozbakht_conjecture_consequence.R3.H1.R1.H3.R1.H2 (ZB): explicit bounds for the Riemann zeta
-- function: the convexity bound in the strip 0 <= sigma <= 1 for t >= 50, |zeta(s)| <= log t on and right of the 1-line,
-- 5/23 <= |zeta(s)| <= 23/5 for re s >= 5/4, |zeta(s)| <= 3 for re s >= 3/2 and |zeta(s)| <= 5/3 for re s >= 2.
-- Everything before namespace TL is the part of proofs/OeisA38098.conjecture1.R1.H2.R1.H1.lean (Apache-2.0) that these
-- bounds depend on, pruned by dependency and otherwise unchanged. Namespace TL derives the five statements from it:
-- real zeta is decreasing on (1, oo), |zeta(s)| <= zeta(re s), |zeta(s)| >= zeta(2 re s)/zeta(re s) >= 1/zeta(re s),
-- zeta(5/4) < 23/5 and zeta(2) = pi^2/6 < 5/3.
-- That file's source notice, exactly as it stands there:
-- Backlund's argument as formalised in Garald1/RSBounds (Apache-2.0) and calr3/ternary-goldbach
-- (Apache-2.0), pruned to the declarations the proof uses and ported to this Mathlib.
-- The Stirling estimates on vertical lines and the Euler-Maclaurin part of that text also stand in the merged file
-- proofs/RiemannHypothesis.li_criterion.lean (Apache-2.0) under the following notices, exactly as they stand there:
-- from its header (its lines 19 to 22 and 25 to 36), then the notice before its part with the Stirling estimates
-- (its lines 6879 to 6883), then the notice before its Euler-Maclaurin part (its lines 1590 to 1603).
/-
The local count, gamma estimates, and Riemann–von Mangoldt formula below are
adapted from the indicated modules of
https://github.com/anthropics/zeta-23-lean/tree/3635e74826a4c1fcece7d1cd2b6fa75e43a00510.
Their dependencies have been combined and adapted to the pinned Mathlib.

Zeta23 — a Lean 4 formalization of critical-line zero-proportion theorems
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

This product includes software derived from PrimeNumberTheoremAnd
(https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
Copyright the PrimeNumberTheoremAnd contributors, licensed under the Apache License, Version 2.0.
The derived files are the ones under Zeta23/FromPNTPlus/; each carries its upstream notice
(source file, upstream commit, original copyright line) and a description of the local modifications.
Some of those files in turn derive from mathlib (https://github.com/leanprover-community/mathlib4),
Copyright the mathlib contributors, Apache License, Version 2.0; their original headers are preserved.
-/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
-- One lemma of that text (a Mertens-type sum over prime powers) also stands in the merged file
-- proofs/Erdos694.erdos_694.R1.H1.lean (Apache-2.0) under the following notice, exactly as it stands there
-- (its lines 3 to 6):
-- Port of the PrimeNumberTheoremAnd project contributors,
-- AlexKontorovich/PrimeNumberTheoremAnd at 55270df80721, Apache-2.0.
-- Mertens contributions include Terence Tao, A. J. Irving, Giuseppe Sorge,
-- Robby Sneiderman and Yan Yablonovskiy. The comparison uses the reciprocal product.

section

section
lemma Complex.digamma_apply_add_nat {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (n : ℕ) :
  Complex.digamma (s + n) = Complex.digamma s + ∑ k ∈ Finset.range n, (s + k)⁻¹ := by
 induction n with
 | zero => simp
 | succ n ih =>
  have hsn (m : ℕ) : s + (n : ℂ) ≠ -(m : ℂ) := fun h =>
   hs (m + n) (by push_cast at h ⊢; linear_combination h)
  rw [show s + ((n + 1 : ℕ) : ℂ) = (s + (n : ℂ)) + 1 by push_cast; ring,
   Complex.digamma_apply_add_one _ hsn, ih, Finset.sum_range_succ]
  ring
lemma Complex.digamma_nat_add_one (n : ℕ) :
  Complex.digamma (n + 1) = harmonic n - Real.eulerMascheroniConstant := by
 have hs : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
 rw [add_comm _ 1, Complex.digamma_apply_add_nat hs n, Complex.digamma_one, harmonic]
 push_cast [add_comm (1 : ℂ)]
 ring
lemma Complex.norm_exp_mul_I (x : ℂ) : ‖Complex.exp (x * Complex.I)‖ = Real.exp (-x.im) := by
 rw [Complex.norm_exp, Complex.mul_I_re]
lemma Real.arctan_le_self {x : ℝ} (h : 0 ≤ x) : Real.arctan x ≤ x := by
 have h0 : 0 ≤ Real.arctan x := Real.arctan_nonneg.mpr h
 have h1 := Real.le_tan h0 (Real.arctan_lt_pi_div_two x)
 rwa [Real.tan_arctan] at h1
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
section EulerMaclaurin
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2
lemma vmt {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
 unfold B1
 refine abs_le.mpr ⟨?_, ?_⟩
 ·grind [Nat.floor_le hx]
 ·grind [Nat.lt_succ_floor x]
lemma vfc (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
  (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
  ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
 rw [← Set.uIcc_of_le hab] at hf_diff
 have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
  intro t ht
  simp only [hasDerivAt_add_const_iff]
  convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
  simp
 replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
 rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
 simp
lemma veu (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
  IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
 refine IntervalIntegrable.continuousOn_mul ?_ h_cont
 rw [intervalIntegrable_iff']
 apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by unfold B1; fun_prop) (M := 1 / 2)
 filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
 rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
 norm_cast
 exact vmt (by linarith)
lemma ved (ha : 0 ≤ a) (hab : a ≤ b)
  (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
  ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
 calc
 _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
  congr
  ext
  simp only [B1]
  push_cast
  ring
 _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
  exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (veu ha hab h_cont)
 _ = _ := by
  conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
  rw [vfc _ hab h_cont.intervalIntegrable hf_diff]
lemma vdE (ha : 0 ≤ a) (hab : a ≤ b)
  (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
  (h_cont : ContinuousOn (deriv f) [[a, b]]) :
  ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
   f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
 have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
 simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
  Nat.cast_one] at this
 rw [this, ← intervalIntegral.integral_of_le hab]
 rw [ved ha hab hf_diff h_cont]
 unfold B1
 push_cast
 ring
end EulerMaclaurin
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
open Complex Filter
open scoped Topology
namespace vaa.vab
private lemma vkT {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
  {z : ℂ} (hz : ‖z‖ = a) :
  ‖(1 - (a : ℂ) ^ 2)⁻¹‖ ≤
   ‖(1 - (a : ℂ))⁻¹‖ * ‖(1 - z)⁻¹‖ := by
 have h1 : 0 < 1 - a := sub_pos.mpr ha1
 have h2 : 0 < 1 - a ^ 2 := by nlinarith
 have hz1 : 0 < ‖(1 : ℂ) - z‖ := by
  apply norm_pos_iff.mpr
  intro h
  have he : z = 1 := (sub_eq_zero.mp h).symm
  have : a = 1 := by simpa [he] using hz.symm
  linarith
 have htri : ‖(1 : ℂ) - z‖ ≤ 1 + a := by
  simpa only [norm_one, hz] using norm_sub_le (1 : ℂ) z
 have hreal1 : ‖(1 : ℂ) - (a : ℂ)‖ = 1 - a := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg h1.le]
 have hreal2 : ‖(1 : ℂ) - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
   Complex.norm_of_nonneg h2.le]
 rw [norm_inv, norm_inv, norm_inv, hreal1, hreal2, ← mul_inv]
 apply (inv_le_inv₀ h2 (mul_pos h1 hz1)).mpr
 nlinarith [mul_le_mul_of_nonneg_left htri h1.le]
lemma vfr {s : ℂ} (hs : 1 < s.re) :
  ‖riemannZeta ((2 * s.re : ℝ) : ℂ)‖ / ‖riemannZeta (s.re : ℂ)‖ ≤
   ‖riemannZeta s‖ := by
 have hσ : 1 < ((s.re : ℂ)).re := by simpa using hs
 have h2σ : 1 < (((2 * s.re : ℝ) : ℂ)).re := by simpa using (show 1 < 2 * s.re by linarith)
 have hprod := (riemannZeta_eulerProduct_hasProd hσ).norm.mul
  (riemannZeta_eulerProduct_hasProd hs).norm
 have hprod2 := (riemannZeta_eulerProduct_hasProd h2σ).norm
 have hfactor (p : Nat.Primes) :
   ‖(1 - (p : ℂ) ^ (-((2 * s.re : ℝ) : ℂ)))⁻¹‖ ≤
    ‖(1 - (p : ℂ) ^ (-(s.re : ℂ)))⁻¹‖ *
     ‖(1 - (p : ℂ) ^ (-s))⁻¹‖ := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  let a : ℝ := (p : ℝ) ^ (-s.re)
  have ha : 0 ≤ a := Real.rpow_nonneg hp0.le _
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  have hpow : (p : ℂ) ^ (-(s.re : ℂ)) = (a : ℂ) := by
   simpa only [a, Complex.ofReal_neg, Complex.ofReal_natCast] using
    (Complex.ofReal_cpow hp0.le (-s.re)).symm
  have hpow2 : (p : ℂ) ^ (-((2 * s.re : ℝ) : ℂ)) = (a : ℂ) ^ 2 := by
   rw [show -((2 * s.re : ℝ) : ℂ) = -(s.re : ℂ) * (2 : ℕ) by push_cast; ring,
    Complex.cpow_mul_nat, hpow]
  have hz : ‖(p : ℂ) ^ (-s)‖ = a := by
   simpa only [a, Complex.neg_re, Complex.ofReal_natCast] using
    Complex.norm_cpow_eq_rpow_re_of_pos hp0 (-s)
  rw [hpow, hpow2]
  exact vkT ha ha1 hz
 have hlim : ‖riemannZeta ((2 * s.re : ℝ) : ℂ)‖ ≤
   ‖riemannZeta (s.re : ℂ)‖ * ‖riemannZeta s‖ := by
  apply le_of_tendsto_of_tendsto' hprod2 hprod
  intro S
  exact Finset.prod_le_prod (fun p _ => norm_nonneg _) (fun p _ => hfactor p)
 have hζ : 0 < ‖riemannZeta (s.re : ℂ)‖ :=
  norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hσ)
 exact (div_le_iff₀ hζ).mpr (by simpa only [mul_comm] using hlim)
end vaa.vab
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
lemma vjZ {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
  vbD σ 1 N ≤ ‖riemannZeta (σ : ℂ)‖ := by
 rw [vbJ hσ]
 have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
  Real.summable_nat_rpow.mpr (by linarith)
 have hs1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := hsum.comp_injective (fun a b h => Nat.add_right_cancel h : Function.Injective (fun n : ℕ => n + 1))
 rw [hsum.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith : -σ ≠ 0), zero_add, viS]
 exact hs1.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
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
lemma vfs : AntitoneOn vaE (Ioi 1) := by
 intro x hx y hy hxy
 rw [vbP hx, vbP hy]
 apply (vbi hy).tsum_le_tsum _ (vbi hx)
 intro n
 by_cases hn : n = 0
 ·simp [hn, vdm]
 apply mul_le_mul_of_nonneg_left _ (vda n)
 exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)) (by linarith)
end vaa.vab.vbe
end
section
open Complex Real
open scoped ComplexConjugate
namespace vaa.vab.ven
lemma vhg (t : ℝ) :
  ‖Complex.Gamma (1 - (t : ℂ) * I)‖ = ‖Complex.Gamma (1 + (t : ℂ) * I)‖ := by
 have he : 1 - (t : ℂ) * I = conj (1 + (t : ℂ) * I) := by simp [sub_eq_add_neg]
 rw [he, Complex.Gamma_conj, norm_conj]
lemma vfC {t : ℝ} (ht : 0 < t) :
  ‖Complex.Gamma (1 + (t : ℂ) * I)‖ ^ 2 =
   Real.pi * t / Real.sinh (Real.pi * t) := by
 have htC : (t : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') I_ne_zero
 have hs : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)
 have hsin : ‖Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I))‖ = Real.sinh (Real.pi * t) := by
  have he : (Real.pi : ℂ) * ((t : ℂ) * I) = ((Real.pi * t : ℝ) : ℂ) * I := by
   push_cast
   ring
  rw [he, Complex.sin_mul_I, ← Complex.ofReal_sinh (Real.pi * t), norm_mul,
   norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
 have hr := congrArg norm (Complex.Gamma_mul_Gamma_one_sub ((t : ℂ) * I))
 rw [norm_mul, norm_div, vhg, hsin] at hr
 have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [Real.pi_pos.le]
 rw [hpi] at hr
 have hc := congrArg norm (Complex.Gamma_add_one ((t : ℂ) * I) htC)
 rw [norm_mul, norm_mul] at hc
 have harg : (t : ℂ) * I + 1 = 1 + (t : ℂ) * I := add_comm _ _
 rw [harg] at hc
 simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_I, mul_one] at hc
 calc
  _ = t * (‖Complex.Gamma ((t : ℂ) * I)‖ * ‖Complex.Gamma (1 + (t : ℂ) * I)‖) := by
   rw [pow_two, hc]
   ring
  _ = t * (Real.pi / Real.sinh (Real.pi * t)) := by rw [hr]
  _ = _ := by ring
end vaa.vab.ven
end
section
open Complex Real
open scoped ComplexConjugate
namespace vaa.vab.vaP
noncomputable def vgv (s : ℂ) : ℂ :=
 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
  Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)
lemma functional_equation {s : ℂ} (hs : s.im ≠ 0) :
  riemannZeta s = vgv s * riemannZeta (1 - s) := by
 have hn : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := by
  intro n he
  have hh := congrArg Complex.im he
  simp only [Complex.sub_im, Complex.one_im, Complex.neg_im, Complex.natCast_im,
   neg_zero, zero_sub] at hh
  exact hs (neg_eq_zero.mp hh)
 have hone : 1 - s ≠ 1 := by
  intro he
  have hh := congrArg Complex.im he
  simp only [Complex.sub_im, Complex.one_im, zero_sub] at hh
  exact hs (neg_eq_zero.mp hh)
 have hh := riemannZeta_one_sub hn hone
 simpa [vgv, sub_sub_cancel] using hh
end vaa.vab.vaP
end
section
open Real
namespace vaa.vab.vdj
lemma vkB {t : ℝ} (ht : 50 ≤ t) :
  Real.exp (-Real.pi * t) ≤ 1 / (8 * t ^ 2) := by
 have ht0 : 0 < t := by linarith
 have hp := Real.pow_div_factorial_le_exp (Real.pi * t) (by positivity : 0 ≤ Real.pi * t) 3
 norm_num at hp
 have hcub : (3 * t) ^ 3 ≤ (Real.pi * t) ^ 3 := by
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_right (Real.pi_gt_three).le ht0.le
 have hbig : 8 * t ^ 2 ≤ (Real.pi * t) ^ 3 / 6 := by
  have hh := mul_nonneg (by linarith : 0 ≤ t - 2) (sq_nonneg t)
  nlinarith
 have hexp : 8 * t ^ 2 ≤ Real.exp (Real.pi * t) := hbig.trans hp
 have he : -Real.pi * t = -(Real.pi * t) := by ring
 rw [he, Real.exp_neg, ← one_div]
 exact one_div_le_one_div_of_le (by positivity) hexp
lemma vks {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
  Real.sqrt ((1 + q) / (1 - q)) ≤ Real.exp (2 * q) := by
 have hd : 0 < 1 - q := by linarith
 have hr : (1 + q) / (1 - q) ≤ 1 + 4 * q := by
  rw [div_le_iff₀ hd]
  nlinarith [mul_nonneg hq0 (by linarith : 0 ≤ 1 / 2 - q)]
 have he : 1 + 4 * q ≤ Real.exp (4 * q) := by
  linarith [Real.add_one_le_exp (4 * q)]
 have heq : Real.exp (4 * q) = Real.exp (2 * q) ^ 2 := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring
 have hs : Real.sqrt ((1 + q) / (1 - q)) ^ 2 = (1 + q) / (1 - q) :=
  Real.sq_sqrt (by positivity)
 rw [heq] at he
 nlinarith [Real.sqrt_nonneg ((1 + q) / (1 - q)), Real.exp_pos (2 * q)]
lemma vkp {t : ℝ} (ht : 50 ≤ t) :
  Real.sqrt ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t))) ≤
   Real.exp (1 / (4 * t ^ 2)) := by
 have ht0 : 0 < t := by linarith
 have hq := vkB ht
 have hu : 1 / (8 * t ^ 2) ≤ (1 / 2 : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith
 have hb := vks (Real.exp_pos _).le (hq.trans hu)
 refine hb.trans (Real.exp_le_exp.mpr ?_)
 calc
  2 * Real.exp (-Real.pi * t) ≤ 2 * (1 / (8 * t ^ 2)) := by gcongr
  _ = 1 / (4 * t ^ 2) := by ring
end vaa.vab.vdj
end
section
namespace vac
open Complex
noncomputable def vaf (s : ℂ) (k : ℕ) : ℂ := ((k : ℂ) + 1)⁻¹ - ((k : ℂ) + s)⁻¹
lemma vkf {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (k : ℕ) :
  vaf s k = (s - 1) / (((k : ℂ) + 1) * ((k : ℂ) + s)) := by
 have h1 : ((k : ℂ) + 1) ≠ 0 := by
  intro h
  have : ((k : ℝ) + 1) = 0 := by exact_mod_cast congrArg Complex.re h
  have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith
 have h2 : ((k : ℂ) + s) ≠ 0 := fun h ↦ hs k (by linear_combination h)
 simp only [vaf]
 field_simp
 ring
lemma vau {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) : Summable (vaf s) := by
 obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖s‖)
 have hcomp : Summable (fun k : ℕ ↦ 2 * ‖s - 1‖ / (k : ℝ) ^ 2) := by
  simpa [div_eq_mul_inv] using
   (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * ‖s - 1‖)
 refine Summable.of_norm_bounded_eventually_nat hcomp ?_
 filter_upwards [Filter.eventually_ge_atTop (max N 1)] with k hk
 have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hk
 have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hk
 have hks : 2 * ‖s‖ < (k : ℝ) := lt_of_lt_of_le hN hkN
 have hlow : (k : ℝ) / 2 ≤ ‖(k : ℂ) + s‖ := by
  have h := norm_sub_norm_le ((k : ℂ)) (-s)
  simp only [norm_neg, sub_neg_eq_add] at h
  have hkabs : ‖((k : ℕ) : ℂ)‖ = (k : ℝ) := by
   simp
  rw [hkabs] at h
  linarith
 have hpos : (0 : ℝ) < (k : ℝ) := by linarith
 rw [vkf hs k, norm_div, norm_mul]
 have hk1n : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
  have hcast : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
 rw [hk1n]
 have hs1 : (0 : ℝ) ≤ ‖s - 1‖ := norm_nonneg _
 have hnormpos : (0 : ℝ) < ‖(k : ℂ) + s‖ := by linarith
 have hden1 : (0 : ℝ) < ((k : ℝ) + 1) * ‖(k : ℂ) + s‖ :=
  mul_pos (by linarith) hnormpos
 have hden2 : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
 rw [div_le_div_iff₀ hden1 hden2]
 have hmul : ((k : ℝ) + 1) * ((k : ℝ) / 2) ≤ ((k : ℝ) + 1) * ‖(k : ℂ) + s‖ :=
  mul_le_mul_of_nonneg_left hlow (by linarith)
 nlinarith [hmul, hs1, hk1, hpos]
end vac
end
section
namespace vac
open Complex
noncomputable def gaussSum (s : ℂ) : ℂ :=
 -(Real.eulerMascheroniConstant : ℂ) + ∑' k, vaf s k
lemma vhV {F : Type*} [NormedAddCommGroup F] [CompleteSpace F] {f : ℕ → F}
  (hsum : Summable fun k ↦ f k - f (k + 1))
  (hlim : Filter.Tendsto f Filter.atTop (nhds 0)) :
  HasSum (fun k ↦ f k - f (k + 1)) (f 0) := by
 have hpart : ∀ n : ℕ, ∑ i ∈ Finset.range n, (f i - f (i + 1)) = f 0 - f n :=
  fun n ↦ Finset.sum_range_sub' f n
 have h1 := hsum.hasSum.tendsto_sum_nat
 simp only [hpart] at h1
 have h2 : Filter.Tendsto (fun n : ℕ ↦ f 0 - f n) Filter.atTop (nhds (f 0)) := by
  simpa using tendsto_const_nhds.sub hlim
 rw [← tendsto_nhds_unique h1 h2]
 exact hsum.hasSum
lemma vhK (s : ℂ) :
  Filter.Tendsto (fun k : ℕ ↦ ((k : ℂ) + s)⁻¹) Filter.atTop (nhds 0) := by
 rw [tendsto_zero_iff_norm_tendsto_zero]
 simp only [norm_inv]
 refine Filter.Tendsto.inv_tendsto_atTop ?_
 refine Filter.tendsto_atTop_mono (fun k ↦ ?_)
  (Filter.tendsto_atTop_add_const_right _ (-‖s‖) tendsto_natCast_atTop_atTop)
 have h := norm_sub_norm_le ((k : ℂ)) (-s)
 simp only [norm_neg, sub_neg_eq_add] at h
 rw [Complex.norm_natCast] at h
 exact (by linarith : (k : ℝ) + -‖s‖ ≤ ‖(k : ℂ) + s‖)
lemma vhp {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
  gaussSum (s + 1) = gaussSum s + s⁻¹ := by
 have hs' : ∀ n : ℕ, s + 1 ≠ -n := fun n h ↦
  hs (n + 1) (by push_cast at h ⊢; linear_combination h)
 set f : ℕ → ℂ := fun k ↦ ((k : ℂ) + s)⁻¹ with hf
 have hdiff : ∀ k : ℕ, vaf (s + 1) k - vaf s k = f k - f (k + 1) := by
  intro k
  simp only [vaf, hf]
  push_cast
  ring
 have hsub : Summable (fun k ↦ f k - f (k + 1)) := by
  have h := (vau hs').sub (vau hs)
  simpa only [hdiff] using h
 have htel := vhV hsub (vhK s)
 have hHS : HasSum (fun k ↦ vaf (s + 1) k - vaf s k)
   ((∑' k, vaf (s + 1) k) - ∑' k, vaf s k) :=
  (vau hs').hasSum.sub (vau hs).hasSum
 have hHS' : HasSum (fun k ↦ vaf (s + 1) k - vaf s k) (f 0) := by
  simpa only [hdiff] using htel
 have hkey := hHS.unique hHS'
 have hf0 : f 0 = s⁻¹ := by simp [hf]
 rw [hf0] at hkey
 simp only [gaussSum]
 linear_combination hkey
@[simp]
lemma voK (k : ℕ) : vaf 1 k = 0 := by simp [vaf]
lemma vnx : gaussSum 1 = -(Real.eulerMascheroniConstant : ℂ) := by
 simp [gaussSum]
lemma viW (n : ℕ) :
  gaussSum ((n : ℂ) + 1)
   = -(Real.eulerMascheroniConstant : ℂ) + ((harmonic n : ℚ) : ℂ) := by
 induction n with
 | zero => simpa using vnx
 | succ n ih =>
  have hne : ∀ m : ℕ, ((n : ℂ) + 1) ≠ -(m : ℂ) := by
   intro m h
   have hre : (n : ℝ) + 1 = -(m : ℝ) := by exact_mod_cast congrArg Complex.re h
   have h1 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
   have h2 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
   linarith
  have hstep : gaussSum (((n : ℂ) + 1) + 1) = gaussSum ((n : ℂ) + 1) + ((n : ℂ) + 1)⁻¹ :=
   vhp hne
  have hcast : (((n : ℕ) + 1 : ℕ) : ℂ) + 1 = ((n : ℂ) + 1) + 1 := by push_cast; ring
  rw [hcast, hstep, ih, harmonic_succ]
  push_cast
  ring
lemma ver (n : ℕ) :
  Complex.digamma ((n : ℂ) + 1) = gaussSum ((n : ℂ) + 1) := by
 rw [Complex.digamma_nat_add_one n, viW n]
 ring
end vac
end
section
namespace vac
open Real Set
lemma vaV {x : ℝ} (hx : 0 < x) :
  DifferentiableAt ℝ (fun t ↦ Real.log (Real.Gamma t)) x := by
 have hΓ : DifferentiableAt ℝ Real.Gamma x :=
  Real.differentiableAt_Gamma (fun m ↦ by
   intro hcon
   have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
   rw [hcon] at hx
   linarith)
 exact (Real.differentiableAt_log (Real.Gamma_pos_of_pos hx).ne').comp x hΓ
lemma vip {x : ℝ} (hx : 0 < x) :
  Real.log (Real.Gamma (x + 1)) - Real.log (Real.Gamma x) = Real.log x := by
 rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
 ring
lemma vhz {x : ℝ} (hx : 0 < x) :
  deriv (fun t ↦ Real.log (Real.Gamma t)) (x + 1)
   = deriv (fun t ↦ Real.log (Real.Gamma t)) x + 1 / x := by
 have hpos : {t : ℝ | 0 < t} ∈ nhds x :=
  (isOpen_lt continuous_const continuous_id).mem_nhds hx
 have hEq : (fun t : ℝ ↦ Real.log t + Real.log (Real.Gamma t))
   =ᶠ[nhds x] (fun t : ℝ ↦ Real.log (Real.Gamma (t + 1))) := by
  filter_upwards [hpos] with t ht
  rw [Real.Gamma_add_one (ne_of_gt ht), Real.log_mul (ne_of_gt ht)
   (Real.Gamma_pos_of_pos ht).ne']
 have hL : HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (t + 1)))
   (deriv (fun t ↦ Real.log (Real.Gamma t)) (x + 1)) x := by
  have hshift : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
  have hout := (vaV (by linarith : (0:ℝ) < x + 1)).hasDerivAt
  simpa [Function.comp_def] using hout.comp x hshift
 have hR : HasDerivAt (fun t : ℝ ↦ Real.log t + Real.log (Real.Gamma t))
   (x⁻¹ + deriv (fun t ↦ Real.log (Real.Gamma t)) x) x :=
  (Real.hasDerivAt_log hx.ne').add (vaV hx).hasDerivAt
 have hLR : HasDerivAt (fun t : ℝ ↦ Real.log t + Real.log (Real.Gamma t))
   (deriv (fun t ↦ Real.log (Real.Gamma t)) (x + 1)) x := hL.congr_of_eventuallyEq hEq
 have := hLR.unique hR
 rw [this, one_div]
 ring
lemma vcM :
  MonotoneOn (deriv (fun t ↦ Real.log (Real.Gamma t))) (Ioi 0) :=
 Real.convexOn_log_Gamma.monotoneOn_deriv (fun _ hx ↦ vaV hx)
lemma vgz {x : ℝ} (hx : 0 < x) :
  deriv (fun t ↦ Real.log (Real.Gamma t)) x ≤ Real.log x ∧
   Real.log x ≤ deriv (fun t ↦ Real.log (Real.Gamma t)) (x + 1) := by
 have hsub : Icc x (x + 1) ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le hx ht.1
 have hcont : ContinuousOn (fun t ↦ Real.log (Real.Gamma t)) (Icc x (x + 1)) := fun t ht ↦
  (vaV (hsub ht)).continuousAt.continuousWithinAt
 obtain ⟨c, hc, hcs⟩ :=
  exists_deriv_eq_slope (fun t ↦ Real.log (Real.Gamma t)) (by linarith) hcont
   (fun t ht ↦ (vaV (lt_trans hx ht.1)).differentiableWithinAt)
 have hslope : (Real.log (Real.Gamma (x + 1)) - Real.log (Real.Gamma x)) / (x + 1 - x)
   = Real.log x := by
  rw [add_sub_cancel_left, div_one, vip hx]
 rw [hslope] at hcs
 have hcpos : (0 : ℝ) < c := lt_trans hx hc.1
 have h1 : deriv (fun t ↦ Real.log (Real.Gamma t)) x ≤ Real.log x := by
  rw [← hcs]
  exact vcM (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hcpos) hc.1.le
 have h2 : Real.log x ≤ deriv (fun t ↦ Real.log (Real.Gamma t)) (x + 1) := by
  rw [← hcs]
  exact vcM (Set.mem_Ioi.mpr hcpos)
   (Set.mem_Ioi.mpr (by linarith)) hc.2.le
 exact ⟨h1, h2⟩
lemma vbB {x : ℝ} (hx : 0 < x) :
  |deriv (fun t ↦ Real.log (Real.Gamma t)) x - Real.log x| ≤ 1 / x := by
 obtain ⟨hle, hge⟩ := vgz hx
 rw [vhz hx] at hge
 rw [abs_le]
 constructor <;> linarith
end vac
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
lemma vfG {t : ℝ} (ht : 1 ≤ t) :
  Summable (fun k : ℕ ↦ (((k : ℝ) + t) * ((k : ℝ) + t + 1))⁻¹) := by
 have hcomp : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr one_lt_two
 refine Summable.of_norm_bounded_eventually_nat hcomp ?_
 filter_upwards [Filter.eventually_ge_atTop 1] with k hk
 have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
 have hsq : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
 have hpos : (0 : ℝ) < ((k : ℝ) + t) * ((k : ℝ) + t + 1) := by nlinarith
 rw [Real.norm_of_nonneg (by positivity), inv_eq_one_div, div_le_div_iff₀ hpos hsq]
 nlinarith
lemma vmv {t : ℝ} (ht : 1 ≤ t) :
  ∑' k : ℕ, (((k : ℝ) + t) * ((k : ℝ) + t + 1))⁻¹ = t⁻¹ := by
 set f : ℕ → ℝ := fun k ↦ ((k : ℝ) + t)⁻¹ with hf
 have hne : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + t := fun k ↦ by
  have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith
 have hdiff : ∀ k : ℕ, f k - f (k + 1) = (((k : ℝ) + t) * ((k : ℝ) + t + 1))⁻¹ := by
  intro k
  have h1 : ((k : ℝ) + t) ≠ 0 := (hne k).ne'
  have h2 : (((k : ℕ) + 1 : ℕ) : ℝ) + t ≠ 0 := (hne (k + 1)).ne'
  simp only [hf]
  push_cast at h2 ⊢
  field_simp
  ring
 have hsum : Summable (fun k : ℕ ↦ f k - f (k + 1)) := by
  simpa only [hdiff] using vfG ht
 have hlim : Filter.Tendsto f Filter.atTop (nhds 0) := by
  simp only [hf]
  exact Filter.Tendsto.inv_tendsto_atTop
   (Filter.tendsto_atTop_add_const_right _ t tendsto_natCast_atTop_atTop)
 have h := vhV hsum hlim
 have hf0 : f 0 = t⁻¹ := by simp [hf]
 rw [hf0] at h
 simpa only [hdiff] using h.tsum_eq
lemma vdC {t : ℝ} (ht : 1 ≤ t) (c : ℝ) :
  HasSum (fun k : ℕ ↦ c * (2 * (((k : ℝ) + t) * ((k : ℝ) + t + 1))⁻¹)) (c * (2 * t⁻¹)) := by
 have h : HasSum (fun k : ℕ ↦ (((k : ℝ) + t) * ((k : ℝ) + t + 1))⁻¹) t⁻¹ := by
  rw [← vmv ht]
  exact (vfG ht).hasSum
 exact (h.mul_left 2).mul_left c
lemma vmO {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
  vaf (a : ℂ) k - vaf (b : ℂ) k
   = ((a : ℂ) - b) / (((k : ℂ) + a) * ((k : ℂ) + b)) := by
 have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
 have h1 : ((k : ℂ) + a) ≠ 0 := by
  intro h
  have : (k : ℝ) + a = 0 := by exact_mod_cast congrArg Complex.re h
  linarith
 have h2 : ((k : ℂ) + b) ≠ 0 := by
  intro h
  have : (k : ℝ) + b = 0 := by exact_mod_cast congrArg Complex.re h
  linarith
 simp only [vaf]
 field_simp
 ring
lemma viQ {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : (n : ℝ) ≤ a) (hb : (n : ℝ) ≤ b) :
    ‖gaussSum (a : ℂ) - gaussSum (b : ℂ)‖ ≤ |a - b| * (2 / n) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hapos : (0 : ℝ) < a := by linarith
  have hbpos : (0 : ℝ) < b := by linarith
  have habs : (0 : ℝ) ≤ |a - b| := abs_nonneg _
  have hsa : ∀ m : ℕ, (a : ℂ) ≠ -m := fun m h ↦ by
    have h' : a = -(m : ℝ) := by exact_mod_cast h
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hsb : ∀ m : ℕ, (b : ℂ) ≠ -m := fun m h ↦ by
    have h' : b = -(m : ℝ) := by exact_mod_cast h
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hHS : HasSum (fun k ↦ vaf (a : ℂ) k - vaf (b : ℂ) k)
      (gaussSum (a : ℂ) - gaussSum (b : ℂ)) := by
    have h := (vau hsa).hasSum.sub (vau hsb).hasSum
    simpa only [gaussSum, add_sub_add_left_eq_sub] using h
  have hbound : ∀ k : ℕ, ‖vaf (a : ℂ) k - vaf (b : ℂ) k‖
      ≤ |a - b| * (2 * (((k : ℝ) + n) * ((k : ℝ) + n + 1))⁻¹) := by
    intro k
    have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hka : (0 : ℝ) < (k : ℝ) + a := by linarith
    have hkb : (0 : ℝ) < (k : ℝ) + b := by linarith
    have hknpos : (0 : ℝ) < (k : ℝ) + n := by linarith
    have hprod : (0 : ℝ) < ((k : ℝ) + a) * ((k : ℝ) + b) := mul_pos hka hkb
    have hnprod : (0 : ℝ) < ((k : ℝ) + n) * ((k : ℝ) + n + 1) := by positivity
    rw [vmO hapos hbpos k, norm_div, norm_mul]
    have hna : ‖((k : ℂ) + a)‖ = (k : ℝ) + a := by
      have hc : ((k : ℂ) + a) = (((k : ℝ) + a : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_of_nonneg hka.le]
    have hnb : ‖((k : ℂ) + b)‖ = (k : ℝ) + b := by
      have hc : ((k : ℂ) + b) = (((k : ℝ) + b : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_of_nonneg hkb.le]
    have hnum : ‖((a : ℂ) - b)‖ = |a - b| := by
      have hc : ((a : ℂ) - b) = ((a - b : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_eq_abs]
    rw [hna, hnb, hnum]
    have hcmp : 1 / (((k : ℝ) + a) * ((k : ℝ) + b))
        ≤ 2 / (((k : ℝ) + n) * ((k : ℝ) + n + 1)) := by
      rw [div_le_div_iff₀ hprod hnprod]
      nlinarith
    calc |a - b| / (((k : ℝ) + a) * ((k : ℝ) + b))
        = |a - b| * (1 / (((k : ℝ) + a) * ((k : ℝ) + b))) := by ring
      _ ≤ |a - b| * (2 / (((k : ℝ) + n) * ((k : ℝ) + n + 1))) :=
          mul_le_mul_of_nonneg_left hcmp habs
      _ = |a - b| * (2 * (((k : ℝ) + n) * ((k : ℝ) + n + 1))⁻¹) := by ring
  have hle := hHS.norm_le_of_bounded (vdC hn1 |a - b|) hbound
  refine hle.trans_eq ?_
  field_simp
lemma vkj {n : ℝ} (hn : 0 < n) {a b : ℝ} (ha : n ≤ a) (hb : n ≤ b) :
  |Real.log a - Real.log b| ≤ |a - b| / n := by
 have key : ∀ u v : ℝ, n ≤ u → n ≤ v → v ≤ u → Real.log u - Real.log v ≤ (u - v) / n := by
  intro u v hu hv hvu
  have hvpos : (0 : ℝ) < v := lt_of_lt_of_le hn hv
  have hupos : (0 : ℝ) < u := lt_of_lt_of_le hn hu
  rw [← Real.log_div hupos.ne' hvpos.ne']
  have h1 : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : u / v - 1 = (u - v) / v := by field_simp
  have h3 : (u - v) / v ≤ (u - v) / n := by gcongr
  linarith
 rcases le_total b a with h | h
 ·have hlog : Real.log b ≤ Real.log a := Real.log_le_log (lt_of_lt_of_le hn hb) h
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  exact key a b ha hb h
 ·have hlog : Real.log a ≤ Real.log b := Real.log_le_log (lt_of_lt_of_le hn ha) h
  rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (by linarith),
   abs_of_nonneg (by linarith)]
  exact key b a hb ha h
lemma vfU {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
  (ha : (n : ℝ) ≤ a) (hb : (n : ℝ) ≤ b) (hab : |a - b| ≤ 1) :
  |deriv (fun t ↦ Real.log (Real.Gamma t)) a - deriv (fun t ↦ Real.log (Real.Gamma t)) b|
   ≤ 3 / n := by
 have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
 have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
 have hapos : (0 : ℝ) < a := by linarith
 have hbpos : (0 : ℝ) < b := by linarith
 have h1 := vbB hapos
 have h2 := vbB hbpos
 have h3 := vkj hnpos ha hb
 have h1n : (1 : ℝ) / a ≤ 1 / n := by gcongr
 have h2n : (1 : ℝ) / b ≤ 1 / n := by gcongr
 have h3n : |a - b| / n ≤ 1 / n := by gcongr
 have t1 := abs_sub_le (deriv (fun t ↦ Real.log (Real.Gamma t)) a) (Real.log a)
  (deriv (fun t ↦ Real.log (Real.Gamma t)) b)
 have t2 := abs_sub_le (Real.log a) (Real.log b)
  (deriv (fun t ↦ Real.log (Real.Gamma t)) b)
 have t3 : |Real.log b - deriv (fun t ↦ Real.log (Real.Gamma t)) b|
   = |deriv (fun t ↦ Real.log (Real.Gamma t)) b - Real.log b| := abs_sub_comm _ _
 have hthree : (3 : ℝ) / n = 1 / n + 1 / n + 1 / n := by ring
 linarith
lemma vkA {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
  (ha : (n : ℝ) ≤ a) (hb : (n : ℝ) ≤ b) (hab : |a - b| ≤ 1) :
  ‖(Complex.digamma (a : ℂ) - gaussSum (a : ℂ))
    - (Complex.digamma (b : ℂ) - gaussSum (b : ℂ))‖ ≤ 5 / n := by
 have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
 have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
 have hapos : (0 : ℝ) < a := by linarith
 have hbpos : (0 : ℝ) < b := by linarith
 have hsplit : (Complex.digamma (a : ℂ) - gaussSum (a : ℂ))
   - (Complex.digamma (b : ℂ) - gaussSum (b : ℂ))
   = (Complex.digamma (a : ℂ) - Complex.digamma (b : ℂ))
    - (gaussSum (a : ℂ) - gaussSum (b : ℂ)) := by ring
 have hpsi : ‖Complex.digamma (a : ℂ) - Complex.digamma (b : ℂ)‖ ≤ 3 / n := by
  rw [vdo hapos, vdo hbpos, ← Complex.ofReal_sub, Complex.norm_real,
   Real.norm_eq_abs]
  exact vfU hn ha hb hab
 have hG : ‖gaussSum (a : ℂ) - gaussSum (b : ℂ)‖ ≤ 2 / n := by
  refine (viQ hn ha hb).trans ?_
  have hle : |a - b| * (2 / n) ≤ 1 * (2 / n) := by gcongr
  simpa using hle
 have hfive : (5 : ℝ) / n = 3 / n + 2 / n := by ring
 rw [hsplit]
 refine (norm_sub_le _ _).trans ?_
 linarith
end vac
end
section
namespace vac
lemma vcA {F : Type*} [NormedAddCommGroup F]
  {E : ℝ → F} {C : ℝ}
  (hper : ∀ x : ℝ, 0 < x → E (x + 1) = E x)
  (hnat : ∀ n : ℕ, E ((n : ℝ) + 1) = 0)
  (hosc : ∀ n : ℕ, 1 ≤ n → ∀ a b : ℝ, (n : ℝ) ≤ a → (n : ℝ) ≤ b → |a - b| ≤ 1 →
   ‖E a - E b‖ ≤ C / n)
  {x : ℝ} (hx : 0 < x) : E x = 0 := by
 have hshift : ∀ n : ℕ, ∀ y : ℝ, 0 < y → E (y + n) = E y := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
   intro y hy
   have hyn : (0 : ℝ) < y + n := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
   have hre : y + ((n + 1 : ℕ) : ℝ) = (y + (n : ℝ)) + 1 := by push_cast; ring
   rw [hre, hper (y + n) hyn, ih y hy]
 have key : ∀ n : ℕ, 1 ≤ n → ‖E x‖ ≤ C / n := by
  intro n hn
  set m : ℕ := ⌊x⌋₊ with hm
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx.le
  have hxm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hnnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hEx : E x = E (x + n) := (hshift n x hx).symm
  have hzero : E (((m + n : ℕ) : ℝ) + 1) = 0 := hnat (m + n)
  have hle_a : (n : ℝ) ≤ x + n := by linarith
  have hle_b : (n : ℝ) ≤ ((m + n : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hclose : |(x + n) - (((m + n : ℕ) : ℝ) + 1)| ≤ 1 := by
   push_cast
   rw [abs_le]
   constructor <;> linarith
  have hb := hosc n hn (x + n) (((m + n : ℕ) : ℝ) + 1) hle_a hle_b hclose
  rwa [hzero, sub_zero, ← hEx] at hb
 have hlim : Filter.Tendsto (fun n : ℕ ↦ C / (n : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_div_atTop_nhds_zero_nat C
 have hle : ‖E x‖ ≤ 0 :=
  ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ key n hn⟩)
 exact norm_le_zero_iff.mp hle
end vac
end
section
namespace vac
open Complex
noncomputable def vbU (x : ℝ) : ℂ :=
 Complex.digamma (x : ℂ) - gaussSum (x : ℂ)
lemma vkv {x : ℝ} (hx : 0 < x) (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) :=
 vep hx m
lemma vjF {x : ℝ} (hx : 0 < x) : vbU (x + 1) = vbU x := by
 have hne := vkv hx
 have hcast : ((x + 1 : ℝ) : ℂ) = (x : ℂ) + 1 := by push_cast; ring
 have hx0 : (x : ℂ) ≠ 0 := by simpa using hne 0
 simp only [vbU, hcast]
 rw [Complex.digamma_apply_add_one _ hne, vhp hne]
 ring
lemma vic (n : ℕ) : vbU ((n : ℝ) + 1) = 0 := by
 have hcast : (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
 simp only [vbU, hcast]
 rw [ver n, sub_self]
lemma via {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
  (ha : (n : ℝ) ≤ a) (hb : (n : ℝ) ≤ b) (hab : |a - b| ≤ 1) :
  ‖vbU a - vbU b‖ ≤ 5 / n :=
 vkA hn ha hb hab
lemma vfS {x : ℝ} (hx : 0 < x) :
  Complex.digamma (x : ℂ) = gaussSum (x : ℂ) := by
 have h : vbU x = 0 :=
  vcA
   (fun y hy ↦ vjF hy)
   vic
   (fun n hn a b ha hb hab ↦ via hn ha hb hab)
   hx
 rwa [vbU, sub_eq_zero] at h
end vac
end
section
namespace vac
open Complex
def vaB : Set ℂ := {s : ℂ | 0 < s.re}
lemma vcy : IsOpen vaB :=
 isOpen_lt continuous_const Complex.continuous_re
lemma veN : IsPreconnected vaB :=
 (convex_halfSpace_re_gt 0).isPreconnected
lemma van {s : ℂ} : s ∈ vaB ↔ 0 < s.re := Iff.rfl
lemma vat {s : ℂ} (hs : s ∈ vaB) (m : ℕ) : s ≠ -(m : ℂ) := by
 intro h
 have hre : s.re = -(m : ℝ) := by rw [h]; simp
 have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
 have := van.mp hs
 linarith
lemma vhP {δ M : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {s : ℂ}
    (hre : δ ≤ s.re) (hM : ‖s‖ ≤ M) (k : ℕ) :
    ‖vaf s k‖ ≤ (M + 1) / (δ * ((k : ℝ) + 1) ^ 2) := by
  have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hspos : (0 : ℝ) < s.re := lt_of_lt_of_le hδ0 hre
  have hne : ∀ m : ℕ, s ≠ -(m : ℂ) := vat (van.mpr hspos)
  have hMnn : (0 : ℝ) ≤ M := le_trans (norm_nonneg s) hM
  have hk1 : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
    have hc : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hks : (k : ℝ) + δ ≤ ‖(k : ℂ) + s‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  have hkspos : (0 : ℝ) < ‖(k : ℂ) + s‖ := lt_of_lt_of_le (by linarith) hks
  have hnum : ‖s - 1‖ ≤ M + 1 := by
    refine le_trans (norm_sub_le s 1) ?_
    simpa using hM
  rw [vkf hne k, norm_div, norm_mul, hk1]
  have hden : (0 : ℝ) < ((k : ℝ) + 1) * ‖(k : ℂ) + s‖ := by positivity
  have hden2 : (0 : ℝ) < δ * ((k : ℝ) + 1) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden hden2]
  have hstep : δ * ((k : ℝ) + 1) ≤ ‖(k : ℂ) + s‖ := by nlinarith
  have hM1 : (0 : ℝ) ≤ (M + 1) * ((k : ℝ) + 1) := by positivity
  calc ‖s - 1‖ * (δ * ((k : ℝ) + 1) ^ 2)
      = (‖s - 1‖ * ((k : ℝ) + 1)) * (δ * ((k : ℝ) + 1)) := by ring
    _ ≤ ((M + 1) * ((k : ℝ) + 1)) * ‖(k : ℂ) + s‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hnum (by linarith)) hstep (by positivity) hM1
    _ = (M + 1) * (((k : ℝ) + 1) * ‖(k : ℂ) + s‖) := by ring
lemma vhj {δ M : ℝ} (hδ0 : 0 < δ) :
  Summable (fun k : ℕ ↦ (M + 1) / (δ * ((k : ℝ) + 1) ^ 2)) := by
 have hbase : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
  have h := (_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using h
 have hEq : ∀ k : ℕ, (M + 1) / (δ * ((k : ℝ) + 1) ^ 2)
   = ((M + 1) / δ) * (1 / ((k : ℝ) + 1) ^ 2) := by
  intro k
  field_simp
 simpa only [hEq] using hbase.mul_left ((M + 1) / δ)
lemma vfY (k : ℕ) {V : Set ℂ} (hV : V ⊆ vaB) :
  DifferentiableOn ℂ (fun s ↦ vaf s k) V := by
 intro s hs
 have hne : ((k : ℂ) + s) ≠ 0 := by
  intro h
  have hre : (k : ℝ) + s.re = 0 := by
   have := congrArg Complex.re h
   simpa using this
  have h1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h2 := van.mp (hV hs)
  linarith
 refine DifferentiableAt.differentiableWithinAt ?_
 simp only [vaf]
 exact (differentiableAt_const _).sub (((differentiableAt_const _).add differentiableAt_id).inv hne)
lemma vgy {s₀ : ℂ} (hs₀ : s₀ ∈ vaB) :
  DifferentiableAt ℂ gaussSum s₀ := by
 have hre₀ : 0 < s₀.re := van.mp hs₀
 set δ : ℝ := min (s₀.re / 2) 1 with hδ
 set M : ℝ := ‖s₀‖ + 1 with hM
 have hδ0 : 0 < δ := lt_min (by linarith) one_pos
 have hδ1 : δ ≤ 1 := min_le_right _ _
 have hδre : δ < s₀.re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
 set V : Set ℂ := {s : ℂ | δ < s.re} ∩ Metric.ball 0 M with hV
 have hVopen : IsOpen V :=
  (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
 have hs₀V : s₀ ∈ V := by
  refine ⟨hδre, ?_⟩
  simp [Metric.mem_ball, dist_zero_right, hM]
 have hVsub : V ⊆ vaB := fun s hs ↦
  van.mpr (lt_trans hδ0 hs.1)
 have hbound : ∀ (k : ℕ) (w : ℂ), w ∈ V → ‖vaf w k‖ ≤ (M + 1) / (δ * ((k : ℝ) + 1) ^ 2) := by
  intro k w hw
  refine vhP hδ0 hδ1 (le_of_lt hw.1) ?_ k
  have := hw.2
  simp only [Metric.mem_ball, dist_zero_right] at this
  exact this.le
 have hsum : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' k : ℕ, vaf w k) V :=
  Complex.differentiableOn_tsum_of_summable_norm (vhj (M := M) hδ0)
   (fun k ↦ vfY k hVsub) hVopen hbound
 have hat : DifferentiableAt ℂ (fun w : ℂ ↦ ∑' k : ℕ, vaf w k) s₀ :=
  hsum.differentiableAt (hVopen.mem_nhds hs₀V)
 have hres : DifferentiableAt ℂ
   (fun w : ℂ ↦ -(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, vaf w k) s₀ :=
  (differentiableAt_const _).add hat
 exact hres
lemma vgH : DifferentiableOn ℂ gaussSum vaB :=
 fun _ hs ↦ (vgy hs).differentiableWithinAt
lemma vhW : AnalyticOnNhd ℂ gaussSum vaB :=
 vgH.analyticOnNhd vcy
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
lemma vev :
  ∃ᶠ z in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, Complex.digamma z = gaussSum z := by
 set u : ℕ → ℂ := fun n ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hu
 have hpos : ∀ n : ℕ, (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by
  intro n
  have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  positivity
 have htend : Filter.Tendsto u Filter.atTop (nhds (1 : ℂ)) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)) :=
   tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds (1 : ℝ)) :=
   tendsto_const_nhds
  have hr : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) Filter.atTop
    (nhds (1 : ℝ)) := by simpa using hc.add h0
  simpa [hu, Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hr
 have hne : ∀ n : ℕ, u n ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
  intro n
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  simp only [hu, Set.mem_compl_iff, Set.mem_singleton_iff]
  intro h
  have : (1 : ℝ) + 1 / ((n : ℝ) + 1) = 1 := by exact_mod_cast h
  linarith
 have hwithin : Filter.Tendsto u Filter.atTop (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u htend
   (Filter.Eventually.of_forall hne)
 refine hwithin.frequently (Filter.Frequently.of_forall fun n ↦ ?_)
 simpa [hu] using vfS (hpos n)
lemma vbc {s : ℂ} (hs : 0 < s.re) : Complex.digamma s = gaussSum s := by
 have h1 : (1 : ℂ) ∈ vaB := by simp [van]
 exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq veo
  vhW veN h1 vev
  (van.mpr hs)
end vac
end
section
open Complex
namespace vaa.vab.vbX.vfR
lemma vlf (N : ℕ) :
  ((harmonic N : ℚ) : ℝ) = ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) := by
 rw [harmonic]
 push_cast
 refine Finset.sum_congr rfl fun m _ => ?_
 rw [one_div]
lemma viu {z : ℂ} (hz : 0 < z.re) :
  HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
   (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z) := by
 have hz' : 0 < (z + 1).re := by simp; linarith
 have hne := vac.vat hz
 have hne' := vac.vat (s := z + 1) hz'
 have hs := (vac.vau hne').hasSum
 have he : (∑' k, vac.vaf (z + 1) k) =
   Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z := by
  have h := vac.vbc hz'
  rw [Complex.digamma_apply_add_one z hne, vac.gaussSum] at h
  simp only [one_div]
  linear_combination -h
 rw [he] at hs
 change HasSum (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + (z + 1))⁻¹)
  (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z) at hs
 simpa only [vac.vaf, one_div, add_assoc, add_comm,
  add_left_comm] using hs
end vaa.vab.vbX.vfR
end
section
noncomputable section
namespace vaa.vab.vbX
namespace vjL
open Complex Filter Topology MeasureTheory intervalIntegral Set
lemma vfi (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) :
  ∫ x in a..b, f x * c = (∫ x in a..b, f x) * c :=
 intervalIntegral.integral_mul_const c f
lemma vkk {w : ℂ} (x : ℝ) : |w.im| ≤ ‖(x : ℂ) + w‖ := by
 have := Complex.abs_im_le_norm ((x : ℂ) + w)
 simpa using this
lemma vlx {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : 0 < ((x : ℂ) + w).re := by
 simp; linarith
lemma vkE {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
  (x : ℂ) + w ∈ Complex.slitPlane :=
 Complex.mem_slitPlane_iff.mpr (Or.inl (vlx hw hx))
lemma add_ne_zero {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + w ≠ 0 :=
 fun h => by have := vlx hw hx; rw [h] at this; simp at this
lemma vjY {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
  HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) + w)) (((x : ℂ) + w)⁻¹) x := by
 have h1 : HasDerivAt (fun z : ℂ => Complex.log (z + w)) (((x : ℂ) + w)⁻¹) (x : ℂ) := by
  have := (Complex.hasDerivAt_log (vkE hw hx)).comp (x : ℂ)
   ((hasDerivAt_id (x : ℂ)).add_const w)
  simpa [Function.comp_def] using this
 exact h1.comp_ofReal
lemma vcD {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
  ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
   = Complex.log (((m + 1 : ℝ) : ℂ) + w) - Complex.log ((m : ℂ) + w) := by
 have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ) + w)⁻¹) (uIcc m (m + 1)) := by
  apply ContinuousOn.inv₀ (by fun_prop)
  intro x hx
  rw [uIcc_of_le (by linarith)] at hx
  exact add_ne_zero hw (by linarith [hx.1])
 rw [integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.log ((y : ℂ) + w))
  (fun x hx => by
   rw [uIcc_of_le (by linarith)] at hx
   exact vjY hw (by linarith [hx.1]))
  (hcont.intervalIntegrable)]
lemma vmr {w : ℂ} {x m : ℝ} (hxw : (x : ℂ) + w ≠ 0) (hmw : (m : ℂ) + w ≠ 0) :
  ((x : ℂ) + w)⁻¹
   = ((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
    + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) := by
 field_simp
 push_cast
 ring
def eps (w : ℂ) (m : ℝ) : ℂ :=
 ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))
lemma veX {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
  ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
   = ((m : ℂ) + w)⁻¹ - (1 / 2 : ℂ) / ((m : ℂ) + w) ^ 2 + eps w m := by
 have hmw := add_ne_zero hw hm
 have hcongr : ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹ = ∫ x in m..(m + 1),
   (((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
    + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) := by
  apply integral_congr
  intro x hx
  rw [uIcc_of_le (by linarith)] at hx
  exact vmr (add_ne_zero hw (by linarith [hx.1])) hmw
 rw [hcongr]
 have hI : ∀ {f : ℝ → ℂ}, Continuous f → IntervalIntegrable f volume m (m + 1) :=
  fun hf => hf.intervalIntegrable _ _
 have hR : IntervalIntegrable (fun x : ℝ =>
   ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) volume m (m + 1) := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div (f := fun x : ℝ => ((x - m : ℝ) : ℂ) ^ 2)
   (g := fun x : ℝ => ((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) (by fun_prop) (by fun_prop)
  intro x hx
  rw [uIcc_of_le (by linarith)] at hx
  exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
 have hmid : ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
   = ((1 / 2 : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
  have e : (fun x : ℝ => ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2)
    = fun x : ℝ => ((x - m : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
   funext x; rw [div_eq_mul_inv]
  rw [e, vfi, intervalIntegral.integral_ofReal,
   intervalIntegral.integral_comp_sub_right (fun u : ℝ => u) m]
  simp only [sub_self, add_sub_cancel_left, integral_id]
  norm_num
 rw [integral_add ((hI (by fun_prop)).sub (hI (by fun_prop))) hR,
  integral_sub (hI (by fun_prop)) (hI (by fun_prop)), intervalIntegral.integral_const, hmid,
  show m + 1 - m = (1 : ℝ) by ring, one_smul]
 unfold eps
 push_cast
 ring
lemma vkI {w : ℂ} (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) {m : ℝ} (hm : 0 ≤ m) :
    ‖eps w m‖ ≤ 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
  have hmw := add_ne_zero hw hm
  have hM : 0 < ‖(m : ℂ) + w‖ := norm_pos_iff.mpr hmw
  have ht0 : 0 < |w.im| := by linarith
  unfold eps
  calc ‖∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖
      ≤ ∫ x in m..(m + 1), ‖((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ x in m..(m + 1), (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · refine (ContinuousOn.intervalIntegrable ?_).norm
          apply ContinuousOn.div (f := fun x : ℝ => ((x - m : ℝ) : ℂ) ^ 2)
            (g := fun x : ℝ => ((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) (by fun_prop) (by fun_prop)
          intro x hx
          rw [uIcc_of_le (by linarith)] at hx
          exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
        · exact (by fun_prop : Continuous fun x : ℝ => (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|))
            |>.intervalIntegrable _ _
        · intro x hx
          have hx0 : 0 ≤ x := by linarith [hx.1]
          have hxw : |w.im| ≤ ‖(x : ℂ) + w‖ := vkk x
          rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            sq_abs]
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hxw (by positivity)
    _ = 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ 2) m]
        simp only [sub_self, add_sub_cancel_left, integral_pow]
        norm_num
        field_simp
section Seq
variable {w : ℂ}
lemma vnD (hw : 0 < w.re) (n : ℕ) : 0 < ((n : ℂ) + 1 + w).re := by
 simp; positivity
lemma vdT (hw : 0 < w.re) (n : ℕ) : (n : ℂ) + 1 + w ≠ 0 := fun h => by
 have := vnD hw n; rw [h] at this; simp at this
lemma vjn (hw : 0 < w.re) (n : ℕ) : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + w‖ := by
 have h := Complex.re_le_norm ((n : ℂ) + 1 + w)
 simp at h; linarith
lemma vna (hw : 0 < w.re) (n : ℕ) :
  ((n : ℂ) + 1 + w)⁻¹
   = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
    + (1 / 2 : ℂ) / ((n : ℂ) + 1 + w) ^ 2 - eps w ((n : ℝ) + 1) := by
 have hm : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
 have h1 := veX hw hm
 have h2 := vcD hw hm
 rw [h2] at h1
 have e1 : ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w := by push_cast; ring
 have e2 : ((((n : ℝ) + 1 + 1 : ℝ)) : ℂ) + w = ((n + 1 : ℕ) : ℂ) + 1 + w := by push_cast; ring
 rw [e1, e2] at h1
 linear_combination (-1 : ℂ) * h1
def rho (w : ℂ) (n : ℕ) : ℂ := 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))
lemma vlz (hw : 0 < w.re) (n : ℕ) :
  1 / ((n : ℂ) + 1 + w) ^ 2
   = (((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n := by
 have h1 := vdT hw n
 have h2 := vdT hw (n + 1)
 have e : ((n + 1 : ℕ) : ℂ) + 1 + w = (n : ℂ) + 2 + w := by push_cast; ring
 rw [e] at h2 ⊢
 unfold rho
 field_simp
 ring
lemma vik (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
  ‖rho w n‖ ≤ 1 / (‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
 have h1 := vdT hw n
 have hn2 : |w.im| ≤ ‖(n : ℂ) + 2 + w‖ := by
  have := Complex.abs_im_le_norm ((n : ℂ) + 2 + w); simpa using this
 have ht0 : 0 < |w.im| := by linarith
 unfold rho
 rw [norm_div, norm_one, norm_mul, norm_pow]
 apply div_le_div_of_nonneg_left zero_le_one (by positivity)
 exact mul_le_mul_of_nonneg_left hn2 (by positivity)
lemma vdG (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
  ‖eps w ((n : ℝ) + 1)‖ ≤ 1 / (3 * ‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
 have := vkI hw ht (m := (n : ℝ) + 1) (by positivity)
 rw [show ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w by push_cast; ring] at this
 exact this
lemma vlU (hw : 0 < w.re) (N : ℕ) :
  ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
   = (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
    - (Complex.log ((N : ℂ) + 1 + w) - Complex.log ((0 : ℕ) + 1 + w : ℂ))
    - (1 / 2 : ℂ) * (((0 : ℕ) + 1 + w : ℂ)⁻¹ - ((N : ℂ) + 1 + w)⁻¹
      + ∑ n ∈ Finset.range N, rho w n)
    + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
 rw [Finset.sum_sub_distrib]
 have hterm : ∀ n ∈ Finset.range N, (1 : ℂ) / (w + n + 1)
   = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
    + (1 / 2 : ℂ) * ((((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n)
    - eps w ((n : ℝ) + 1) := by
  intro n _
  have A := vna hw n
  have B := vlz hw n
  rw [show (1 : ℂ) / (w + n + 1) = ((n : ℂ) + 1 + w)⁻¹ by rw [one_div]; ring_nf]
  linear_combination A + (1 / 2 : ℂ) * B
 rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
  Finset.sum_range_sub (fun n => Complex.log ((n : ℂ) + 1 + w)) N, ← Finset.mul_sum,
  Finset.sum_add_distrib, Finset.sum_range_sub' (fun n => ((n : ℂ) + 1 + w)⁻¹) N]
 push_cast
 ring
lemma vln (hw : 0 < w.re) (n : ℕ) :
  ((n : ℝ) + 1) ^ 2 + w.im ^ 2 ≤ ‖(n : ℂ) + 1 + w‖ ^ 2 := by
 rw [Complex.sq_norm, Complex.normSq_apply]
 have hre : ((n : ℂ) + 1 + w).re = (n : ℝ) + 1 + w.re := by simp
 have him : ((n : ℂ) + 1 + w).im = w.im := by simp
 rw [hre, him]
 nlinarith
lemma vhs (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) := by
  have h1 := vln hw n
  have ht0 : 0 < |w.im| := by linarith
  have hpos : 0 < ((n : ℝ) + 1) ^ 2 + w.im ^ 2 := by positivity
  have htele : 1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)
      = 1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|)) := by
    field_simp; ring
  rw [htele]
  have hsq : w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
  calc 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 1 / (((n : ℝ) + 1) ^ 2 + w.im ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one hpos h1
    _ ≤ 2 * (1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|))) := by
        rw [hsq, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((n : ℝ) + 1 - |w.im|)]
lemma vjI (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| := by
  have ht0 : 0 < |w.im| := by linarith
  calc ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2
      ≤ ∑ n ∈ Finset.range N, 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) :=
        Finset.sum_le_sum fun n _ => vhs hw ht n
    _ = 2 * (1 / |w.im| - 1 / ((N : ℝ) + |w.im|)) := by
        rw [← Finset.mul_sum, Finset.sum_congr rfl (fun (i : ℕ) _ => by
          rw [show ((i : ℝ) + 1 + |w.im|) = (((i + 1 : ℕ) : ℝ) + |w.im|) by push_cast; ring]),
          Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + |w.im|)) N]
        push_cast
        ring
    _ ≤ 2 / |w.im| := by
        have : 0 ≤ 1 / ((N : ℝ) + |w.im|) := by positivity
        rw [div_eq_mul_one_div 2]
        linarith
lemma vbh (hw : 0 < w.re) :
  Summable (fun n : ℕ => 1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
 have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have := (Real.summable_one_div_nat_pow.mpr one_lt_two)
  exact_mod_cast (summable_nat_add_iff 1).mpr this
 refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
 exact div_le_div_of_nonneg_left zero_le_one (by positivity)
  (pow_le_pow_left₀ (by positivity) (vjn hw n) 2)
lemma vmR (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (rho w) := by
 refine Summable.of_norm_bounded ((vbh hw).mul_left (1 / |w.im|)) fun n => ?_
 refine le_trans (vik hw ht n) (le_of_eq ?_)
 field_simp
lemma vmT (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
  Summable (fun n : ℕ => eps w ((n : ℝ) + 1)) := by
 refine Summable.of_norm_bounded ((vbh hw).mul_left (1 / (3 * |w.im|)))
  fun n => ?_
 refine le_trans (vdG hw ht n) (le_of_eq ?_)
 field_simp
lemma vgj (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (fun n => ‖rho w n‖) := by
 refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
  ((vbh hw).mul_left (1 / |w.im|))
 refine le_trans (vik hw ht n) (le_of_eq ?_)
 field_simp
lemma vgm (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
  Summable (fun n : ℕ => ‖eps w ((n : ℝ) + 1)‖) := by
 refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
  ((vbh hw).mul_left (1 / (3 * |w.im|)))
 refine le_trans (vdG hw ht n) (le_of_eq ?_)
 field_simp
lemma veT (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
  ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| :=
 Real.tsum_le_of_sum_range_le (fun n => by positivity) (vjI hw ht)
lemma vlc (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n, rho w n‖ ≤ 2 / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := veT hw ht
  calc ‖∑' n, rho w n‖ ≤ ∑' n, ‖rho w n‖ := norm_tsum_le_tsum_norm (vgj hw ht)
    _ ≤ ∑' n : ℕ, (1 / |w.im|) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (vgj hw ht)
          ((vbh hw).mul_left _)
        refine le_trans (vik hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / |w.im|) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / |w.im|) * (2 / |w.im|) := by gcongr
    _ = 2 / w.im ^ 2 := by rw [← sq_abs]; field_simp
lemma vkP (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ (2 / 3) / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := veT hw ht
  calc ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ ∑' n : ℕ, ‖eps w ((n : ℝ) + 1)‖ :=
        norm_tsum_le_tsum_norm (vgm hw ht)
    _ ≤ ∑' n : ℕ, (1 / (3 * |w.im|)) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (vgm hw ht)
          ((vbh hw).mul_left _)
        refine le_trans (vdG hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / (3 * |w.im|)) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / (3 * |w.im|)) * (2 / |w.im|) := by gcongr
    _ = (2 / 3) / w.im ^ 2 := by rw [← sq_abs]; field_simp
lemma vgO (hw : 0 < w.re) :
  Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
   - Complex.log ((N : ℂ) + 1 + w)) atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
 have hdecomp : ∀ N : ℕ, (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
   - Complex.log ((N : ℂ) + 1 + w)
   = (((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ)
    - Complex.log (1 + w / ((N : ℂ) + 1)) := by
  intro N
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
  have hq' : 1 + w / ((N : ℂ) + 1) = ((N : ℂ) + 1 + w) / ((N : ℂ) + 1) := by
   field_simp
  have hq : 1 + w / ((N : ℂ) + 1) ≠ 0 := by
   rw [hq']; exact div_ne_zero (vdT hw N) hN1
  have hlog : Complex.log ((N : ℂ) + 1 + w)
    = Real.log ((N : ℝ) + 1) + Complex.log (1 + w / ((N : ℂ) + 1)) := by
   rw [← Complex.log_ofReal_mul hN hq, hq']
   congr 1
   push_cast
   field_simp
  rw [hlog, vaa.vab.vbX.vfR.vlf]
  push_cast
  ring
 simp_rw [hdecomp]
 have h1 : Tendsto (fun N : ℕ => ((((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ) : ℂ))
   atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
  (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log_add_one
 have h2 : Tendsto (fun N : ℕ => Complex.log (1 + w / ((N : ℂ) + 1))) atTop (𝓝 0) := by
  have hq : Tendsto (fun N : ℕ => w / ((N : ℂ) + 1)) atTop (𝓝 0) := by
   rw [tendsto_zero_iff_norm_tendsto_zero]
   have : (fun N : ℕ => ‖w / ((N : ℂ) + 1)‖) = fun N : ℕ => ‖w‖ * (1 / ((N : ℝ) + 1)) := by
    funext N
    rw [norm_div, show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
     Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
   rw [this]
   simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖w‖
  have hcont : ContinuousAt Complex.log 1 := continuousAt_clog (by simp)
  have := hcont.tendsto.comp (by simpa using hq.const_add 1)
  simpa [Function.comp_def] using this
 simpa using h1.sub h2
lemma vku (hw : 0 < w.re) :
  Tendsto (fun N : ℕ => ((N : ℂ) + 1 + w)⁻¹) atTop (𝓝 0) := by
 rw [tendsto_zero_iff_norm_tendsto_zero]
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
  tendsto_one_div_add_atTop_nhds_zero_nat (fun N => norm_nonneg _) (fun N => ?_)
 rw [norm_inv]
 have h := vjn hw N
 have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
 rw [inv_eq_one_div]
 exact one_div_le_one_div_of_le hpos h
lemma vod (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
  Complex.digamma w = Complex.log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹
   - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
 have hL := (vaa.vab.vbX.vfR.viu hw).tendsto_sum_nat
 have hR : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)))
   atTop (𝓝 ((Real.eulerMascheroniConstant : ℂ) + Complex.log (1 + w)
    - (1 / 2 : ℂ) * ((1 + w)⁻¹ - 0 + ∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1))) := by
  have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
    = ((∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)) - Complex.log ((N : ℂ) + 1 + w))
     + Complex.log (1 + w)
     - (1 / 2 : ℂ) * ((1 + w)⁻¹ - ((N : ℂ) + 1 + w)⁻¹ + ∑ n ∈ Finset.range N, rho w n)
     + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
   intro N
   rw [vlU hw N]
   push_cast
   ring
  simp_rw [e]
  refine (((vgO hw).add tendsto_const_nhds).sub
   (((tendsto_const_nhds.sub (vku hw)).add
    (vmR hw ht).hasSum.tendsto_sum_nat).const_mul _)).add
   (vmT hw ht).hasSum.tendsto_sum_nat
 have := tendsto_nhds_unique hL hR
 rw [sub_zero] at this
 linear_combination this
lemma vjE (hw : 0 < w.re) :
  Complex.log (1 + w) - Complex.log w = w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0 := by
 have h1 := veX hw (m := 0) le_rfl
 have h2 := vcD hw (m := 0) le_rfl
 rw [h2] at h1
 simpa [add_comm] using h1
lemma vld (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : ‖eps w 0‖ ≤ (1 / 3) / |w.im| ^ 3 := by
  have h := vkI hw ht (m := 0) le_rfl
  have ht0 : 0 < |w.im| := by linarith
  have hw' : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  simp only [Complex.ofReal_zero, zero_add] at h
  calc ‖eps w 0‖ ≤ 1 / (3 * ‖w‖ ^ 2 * |w.im|) := h
    _ ≤ 1 / (3 * |w.im| ^ 2 * |w.im|) := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        gcongr
    _ = (1 / 3) / |w.im| ^ 3 := by field_simp
lemma vlb (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤ 3 / w.im ^ 2 := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h1w : 1 + w ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ht0 : 0 < |w.im| := by linarith
  have hwn : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have h1wn : |w.im| ≤ ‖1 + w‖ := by have := Complex.abs_im_le_norm (1 + w); simpa using this
  have hid := vod hw ht
  have hlog := vjE hw
  have key : Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w
      = -(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0
        - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
    rw [hid, show Complex.log (1 + w) = Complex.log w + (w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0) by
      rw [← hlog]; ring]
    field_simp
    ring
  rw [key]
  have hsq : |w.im| ^ 2 = w.im ^ 2 := sq_abs _
  have b1 : ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ ≤ (1 / 2) / w.im ^ 2 := by
    rw [norm_div, norm_neg, norm_mul, norm_pow]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this, ← hsq]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1 : 1 ≤ ‖1 + w‖ := le_trans (by simp; linarith) (Complex.re_le_norm (1 + w))
    calc |w.im| ^ 2 = |w.im| ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖w‖ ^ 2 * ‖1 + w‖ := by gcongr
  have b2 : ‖eps w 0‖ ≤ (2 / 3) / w.im ^ 2 := by
    refine le_trans (vld hw ht) ?_
    rw [← hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : |w.im| ^ 3 = |w.im| ^ 2 * |w.im| := by ring
    rw [h3]
    have : 0 < |w.im| ^ 2 := by positivity
    nlinarith
  have b3 : ‖(1 / 2 : ℂ) * ∑' n, rho w n‖ ≤ 1 / w.im ^ 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h := mul_le_mul_of_nonneg_left (vlc hw ht) (by norm_num : (0:ℝ) ≤ 1 / 2)
    calc 1 / 2 * ‖∑' n, rho w n‖ ≤ 1 / 2 * (2 / w.im ^ 2) := h
      _ = 1 / w.im ^ 2 := by ring
  have b4 := vkP hw ht
  calc ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n
        + ∑' n : ℕ, eps w ((n : ℝ) + 1)‖
      ≤ ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ + ‖eps w 0‖ + ‖(1 / 2 : ℂ) * ∑' n, rho w n‖
        + ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ := by
        have s1 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n)
          (∑' n : ℕ, eps w ((n : ℝ) + 1))
        have s2 := norm_sub_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0) ((1 / 2 : ℂ) * ∑' n, rho w n)
        have s3 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))) (eps w 0)
        linarith
    _ ≤ (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2 := by
        gcongr
    _ ≤ 3 / w.im ^ 2 := by
        have hpos : 0 < w.im ^ 2 := by rw [← hsq]; positivity
        rw [show (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2
          = (17 / 6) / w.im ^ 2 by ring]
        apply div_le_div_of_nonneg_right _ hpos.le
        norm_num
end Seq
end vjL
end vaa.vab.vbX
end
end
section
open Complex Real
namespace vaa.vab.vaF
lemma vgL {a t : ℝ}
  (ha : 1 / 2 ≤ a) (ha' : a ≤ 3 / 2) (ht : 50 ≤ t) :
  |(Complex.digamma ((a : ℂ) + t * I)).re - Real.log t| ≤ 9 / (2 * t ^ 2) := by
 let w : ℂ := (a : ℂ) + t * I
 have ha0 : 0 < a := by linarith
 have ht0 : 0 < t := by linarith
 have hre : w.re = a := by simp [w]
 have him : w.im = t := by simp [w]
 have hw : 0 < w.re := by simpa [hre] using ha0
 have hD : 0 < a ^ 2 + t ^ 2 := by positivity
 have hmain := vaa.vab.vbX.vjL.vlb hw
  (by rw [him, abs_of_pos ht0]; linarith)
 rw [him] at hmain
 have hlogre : (Complex.log w).re = Real.log (a ^ 2 + t ^ 2) / 2 := by
  rw [Complex.log_re, show ‖w‖ = Real.sqrt (a ^ 2 + t ^ 2) by
   rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him], Real.log_sqrt hD.le]
 have hinvre : ((1 / 2 : ℂ) / w).re = a / (2 * (a ^ 2 + t ^ 2)) := by
  rw [show (1 / 2 : ℂ) / w = ((1 / 2 : ℝ) : ℂ) * w⁻¹ by push_cast; ring,
   Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply, hre, him]
  field_simp
 have hR : |(Complex.digamma w).re - Real.log (a ^ 2 + t ^ 2) / 2 +
   a / (2 * (a ^ 2 + t ^ 2))| ≤ 3 / t ^ 2 := by
  have h := (Complex.abs_re_le_norm _).trans hmain
  simpa only [Complex.add_re, Complex.sub_re, hlogre, hinvre] using h
 have hlog : 0 ≤ Real.log (a ^ 2 + t ^ 2) / 2 - Real.log t ∧
   Real.log (a ^ 2 + t ^ 2) / 2 - Real.log t ≤ 9 / (8 * t ^ 2) := by
  have he : a ^ 2 + t ^ 2 = t ^ 2 * (1 + a ^ 2 / t ^ 2) := by
   field_simp
   ring
  rw [he, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hl0 : 0 ≤ Real.log (1 + a ^ 2 / t ^ 2) :=
   Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hl1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + a ^ 2 / t ^ 2)
  have ha2 : a ^ 2 ≤ 9 / 4 := by nlinarith
  have hq : a ^ 2 / t ^ 2 ≤ (9 / 4) / t ^ 2 :=
   div_le_div_of_nonneg_right ha2 (sq_nonneg t)
  ring_nf at hq hl0 hl1 ⊢
  constructor <;> linarith
 have hi : 0 ≤ a / (2 * (a ^ 2 + t ^ 2)) ∧
   a / (2 * (a ^ 2 + t ^ 2)) ≤ 3 / (4 * t ^ 2) := by
  constructor
  ·positivity
  ·rw [div_le_div_iff₀ (by positivity) (by positivity)]
   nlinarith [mul_nonneg (by linarith : 0 ≤ 3 / 2 - a) (sq_nonneg t)]
 rw [abs_le] at hR ⊢
 change -(9 / (2 * t ^ 2)) ≤ (Complex.digamma w).re - Real.log t ∧
  (Complex.digamma w).re - Real.log t ≤ 9 / (2 * t ^ 2)
 have ht2 : 0 < t ^ 2 := by positivity
 ring_nf at hR hlog hi ⊢
 constructor <;> nlinarith [hR.1, hR.2, hlog.1, hlog.2, hi.1, hi.2,
  sq_nonneg t⁻¹]
end vaa.vab.vaF
end
section
open Complex Real Set
open scoped RealInnerProductSpace
namespace vaa.vab.vaF
lemma vjq {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
  (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
  HasDerivAt (fun u => Real.log ‖f u‖) (f' / f x).re x := by
 have hn : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
 have h := (hf.norm_sq.log (pow_ne_zero 2 hn)).div_const 2
 have e1 : (fun u => Real.log ‖f u‖) = fun x => Real.log (‖f x‖ ^ 2) / 2 := by
  funext u
  rw [Real.log_pow]
  push_cast
  ring
 rw [e1]
 refine h.congr_deriv ?_
 symm
 rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.div_re,
  Complex.sq_norm]
 change f'.re * (f x).re / Complex.normSq (f x) +
  f'.im * (f x).im / Complex.normSq (f x) =
  2 * (f' * (starRingEnd ℂ) (f x)).re / Complex.normSq (f x) / 2
 simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
 ring
lemma vgK {a t : ℝ} (ha : 0 < a) :
  HasDerivAt (fun x : ℝ => Real.log ‖Complex.Gamma ((x : ℂ) + t * I)‖)
   (Complex.digamma ((a : ℂ) + t * I)).re a := by
 have hz : 0 < ((a : ℂ) + t * I).re := by simpa using ha
 have hne := vac.vat (s := (a : ℂ) + t * I) hz
 have hG := (Complex.differentiableAt_Gamma _ hne).hasDerivAt
 have hC := hG.comp (a : ℂ) ((hasDerivAt_id (a : ℂ)).add_const ((t : ℂ) * I))
 have hreal : HasDerivAt (fun x : ℝ => Complex.Gamma ((x : ℂ) + t * I))
   (deriv Complex.Gamma ((a : ℂ) + t * I)) a := by
  simpa using hC.comp_ofReal
 have h := vjq hreal (Complex.Gamma_ne_zero hne)
 simpa [Complex.digamma_def, logDeriv_apply] using h
lemma vgF {a t : ℝ}
  (ha : 1 / 2 ≤ a) (ha' : a ≤ 3 / 2) (ht : 50 ≤ t) :
  |Real.log ‖Complex.Gamma ((a : ℂ) + t * I)‖ -
   Real.log ‖Complex.Gamma (1 + t * I)‖ - (a - 1) * Real.log t| ≤
   9 / (4 * t ^ 2) := by
 let f : ℝ → ℝ := fun x => Real.log ‖Complex.Gamma ((x : ℂ) + t * I)‖ - x * Real.log t
 let f' : ℝ → ℝ := fun x => (Complex.digamma ((x : ℂ) + t * I)).re - Real.log t
 have hd : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2), HasDerivWithinAt f (f' x)
   (Icc (1 / 2 : ℝ) (3 / 2)) x := by
  intro x hx
  exact (((vgK (t := t)
   (by linarith [hx.1] : 0 < x)).sub
    ((hasDerivAt_id x).mul_const (Real.log t))).congr_deriv (by simp [f'])).hasDerivWithinAt
 have hb : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2), ‖f' x‖ ≤ 9 / (2 * t ^ 2) := by
  intro x hx
  simpa [f', Real.norm_eq_abs] using vgL hx.1 hx.2 ht
 have h := (convex_Icc (1 / 2 : ℝ) (3 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
  hd hb (x := 1) (y := a) (by norm_num) ⟨ha, ha'⟩
 have hdist : |a - 1| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
 have hc : 0 ≤ 9 / (2 * t ^ 2) := by positivity
 have h' := h.trans (mul_le_mul_of_nonneg_left
  (show ‖a - 1‖ ≤ (1 / 2 : ℝ) by simpa [Real.norm_eq_abs] using hdist) hc)
 rw [Real.norm_eq_abs] at h'
 have e3 : f a - f 1 = Real.log ‖Complex.Gamma ((a : ℂ) + t * I)‖ -
   Real.log ‖Complex.Gamma (1 + t * I)‖ - (a - 1) * Real.log t := by
  simp only [f]
  push_cast
  ring
 rw [e3] at h'
 exact h'.trans (le_of_eq (by ring))
lemma vhy {a t : ℝ}
  (ha : 1 / 2 ≤ a) (ha' : a ≤ 3 / 2) (ht : 50 ≤ t) :
  ‖Complex.Gamma ((a : ℂ) + t * I)‖ ≤
   ‖Complex.Gamma (1 + t * I)‖ * t ^ (a - 1) * Real.exp (9 / (4 * t ^ 2)) := by
 have h := (abs_le.mp (vgF ha ha' ht)).2
 have hGa : 0 < ‖Complex.Gamma ((a : ℂ) + t * I)‖ := by
  apply norm_pos_iff.mpr
  apply Complex.Gamma_ne_zero_of_re_pos
  simp
  linarith
 have hG1 : 0 < ‖Complex.Gamma (1 + t * I)‖ := by
  apply norm_pos_iff.mpr
  apply Complex.Gamma_ne_zero_of_re_pos
  norm_num
 have ht0 : 0 < t := by linarith
 have he := Real.exp_le_exp.mpr (show
  Real.log ‖Complex.Gamma ((a : ℂ) + t * I)‖ ≤
   Real.log ‖Complex.Gamma (1 + t * I)‖ + (a - 1) * Real.log t +
    9 / (4 * t ^ 2) by linarith)
 rw [Real.exp_log hGa, Real.exp_add, Real.exp_add, Real.exp_log hG1] at he
 rw [Real.rpow_def_of_pos ht0]
 simpa [mul_comm (a - 1) (Real.log t)] using he
end vaa.vab.vaF
end
section
open Complex Real
open scoped ComplexConjugate
namespace vaa.vab.vaP
lemma vjA (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
 rw [Complex.cos, norm_div, Complex.norm_ofNat]
 calc
  _ ≤ (‖Complex.exp (z * I)‖ + ‖Complex.exp (-z * I)‖) / 2 := by
   gcongr
   exact norm_add_le _ _
  _ = Real.cosh z.im := by
   rw [Complex.norm_exp_mul_I, Complex.norm_exp_mul_I, Complex.neg_im, neg_neg,
    Real.cosh_eq]
   ring
lemma vei {t : ℝ} (ht : 0 < t) :
  Real.cosh (Real.pi * t / 2) / Real.sinh (Real.pi * t / 2) =
   (1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t)) := by
 have h : 0 < Real.pi * t / 2 := by positivity
 have he : Real.exp (-Real.pi * t) = (Real.exp (Real.pi * t / 2))⁻¹ ^ 2 := by
  rw [← Real.exp_neg, ← Real.exp_nat_mul]
  congr 1
  ring
 have hp : 1 < Real.exp (Real.pi * t / 2) := Real.one_lt_exp_iff.mpr h
 have hn : Real.exp (Real.pi * t / 2) ≠ 0 := (Real.exp_pos _).ne'
 rw [he, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
 field_simp <;> ring
lemma vjz {t : ℝ} (ht : 0 < t) :
  ‖Complex.Gamma (1 + (t : ℂ) * I)‖ * Real.cosh (Real.pi * t / 2) / Real.pi =
   Real.sqrt (t / (2 * Real.pi)) *
    Real.sqrt ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t))) := by
 have hs : 0 < Real.sinh (Real.pi * t / 2) := Real.sinh_pos_iff.mpr (by positivity)
 have hc : 0 < Real.cosh (Real.pi * t / 2) := Real.cosh_pos _
 have hd : Real.sinh (Real.pi * t) =
   2 * Real.sinh (Real.pi * t / 2) * Real.cosh (Real.pi * t / 2) := by
  convert Real.sinh_two_mul (x := Real.pi * t / 2) using 1 <;> ring
 have hq : 0 ≤ (1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t)) := by
  rw [← vei ht]
  positivity
 have he : (‖Complex.Gamma (1 + (t : ℂ) * I)‖ * Real.cosh (Real.pi * t / 2) / Real.pi) ^ 2 =
   t / (2 * Real.pi) * ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t))) := by
  rw [div_pow, mul_pow, ven.vfC ht,
   ← vei ht, hd]
  field_simp <;> ring
 have hs1 := Real.sq_sqrt (by positivity : 0 ≤ t / (2 * Real.pi))
 have hs2 := Real.sq_sqrt hq
 have hprod : (Real.sqrt (t / (2 * Real.pi)) *
   Real.sqrt ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t)))) ^ 2 =
   t / (2 * Real.pi) * ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t))) := by
  rw [mul_pow, hs1, hs2]
 have hL : 0 ≤ ‖Complex.Gamma (1 + (t : ℂ) * I)‖ * Real.cosh (Real.pi * t / 2) / Real.pi := by positivity
 have hR : 0 ≤ Real.sqrt (t / (2 * Real.pi)) *
   Real.sqrt ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t))) := by positivity
 nlinarith
lemma vjy {t : ℝ} (ht : 0 < t) (σ : ℝ) :
  (2 * Real.pi) ^ σ * t ^ (-σ) * Real.sqrt (t / (2 * Real.pi)) =
   (t / (2 * Real.pi)) ^ (1 / 2 - σ) := by
 have hp : 0 < 2 * Real.pi := by positivity
 have hd : 0 < t / (2 * Real.pi) := div_pos ht hp
 rw [Real.sqrt_eq_rpow]
 simp only [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos ht,
  Real.rpow_def_of_pos hd]
 rw [← Real.exp_add, ← Real.exp_add, Real.log_div ht.ne' hp.ne']
 congr 1
 ring
lemma vgY {σ t : ℝ}
  (hσ : -(1 / 2 : ℝ) ≤ σ) (hσ' : σ ≤ 1 / 2) (ht : 50 ≤ t) :
  ‖vgv ((σ : ℂ) + t * I)‖ ≤
   (t / (2 * Real.pi)) ^ (1 / 2 - σ) * Real.exp (5 / (2 * t ^ 2)) := by
 have ht0 : 0 < t := by linarith
 have hp : 0 < 2 * Real.pi := by positivity
 have hG : ‖Complex.Gamma (1 - ((σ : ℂ) + t * I))‖ ≤
   ‖Complex.Gamma (1 + (t : ℂ) * I)‖ * t ^ (-σ) * Real.exp (9 / (4 * t ^ 2)) := by
  have he : 1 - ((σ : ℂ) + t * I) = conj (((1 - σ : ℝ) : ℂ) + t * I) := by
   simp
   push_cast
   ring
  rw [he, Complex.Gamma_conj, norm_conj]
  convert vaF.vhy
   (a := 1 - σ) (t := t) (by linarith) (by linarith) ht using 1 <;> ring
 have hP : ‖(2 * (Real.pi : ℂ)) ^ (-(1 - ((σ : ℂ) + t * I)))‖ =
   (2 * Real.pi) ^ (σ - 1) := by
  have he : 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [he, Complex.norm_cpow_eq_rpow_re_of_pos hp]
  congr 1
  simp <;> ring
 have hC : ‖Complex.cos ((Real.pi : ℂ) * (1 - ((σ : ℂ) + t * I)) / 2)‖ ≤
   Real.cosh (Real.pi * t / 2) := by
  have he : (((Real.pi : ℂ) * (1 - ((σ : ℂ) + t * I)) / 2)).im = -(Real.pi * t / 2) := by
   simp [Complex.div_ofNat_im, Complex.mul_im] <;> ring
  simpa [he, Real.cosh_neg] using vjA
   ((Real.pi : ℂ) * (1 - ((σ : ℂ) + t * I)) / 2)
 have hpow : 2 * (2 * Real.pi) ^ (σ - 1) = (2 * Real.pi) ^ σ / Real.pi := by
  rw [Real.rpow_sub hp, Real.rpow_one]
  field_simp
 unfold vgv
 rw [norm_mul, norm_mul, norm_mul, hP, Complex.norm_ofNat]
 calc
  _ ≤ 2 * (2 * Real.pi) ^ (σ - 1) *
    (‖Complex.Gamma (1 + (t : ℂ) * I)‖ * t ^ (-σ) * Real.exp (9 / (4 * t ^ 2))) *
    Real.cosh (Real.pi * t / 2) := by gcongr
  _ = ((2 * Real.pi) ^ σ * t ^ (-σ) * Real.sqrt (t / (2 * Real.pi))) *
    Real.sqrt ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t))) *
    Real.exp (9 / (4 * t ^ 2)) := by
   rw [hpow]
   have he := vjz ht0
   calc
    _ = ((2 * Real.pi) ^ σ * t ^ (-σ)) *
      (‖Complex.Gamma (1 + (t : ℂ) * I)‖ * Real.cosh (Real.pi * t / 2) / Real.pi) *
      Real.exp (9 / (4 * t ^ 2)) := by ring
    _ = _ := by rw [he]; ring
  _ ≤ (t / (2 * Real.pi)) ^ (1 / 2 - σ) * Real.exp (1 / (4 * t ^ 2)) *
    Real.exp (9 / (4 * t ^ 2)) := by
   rw [vjy ht0]
   gcongr
   exact vdj.vkp ht
  _ = _ := by
   rw [mul_assoc, ← Real.exp_add]
   congr 2
   ring
lemma vcv {σ t : ℝ}
  (hσ : -(1 / 2 : ℝ) ≤ σ) (hσ' : σ ≤ 1 / 2) (ht : 50 ≤ t) :
  ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤
   (t / (2 * Real.pi)) ^ (1 / 2 - σ) * Real.exp (5 / (2 * t ^ 2)) *
    ‖riemannZeta (((1 - σ : ℝ) : ℂ) + t * I)‖ := by
 have ht0 : 0 < t := by linarith
 rw [functional_equation (by simpa using ht0.ne'), norm_mul]
 have he : 1 - ((σ : ℂ) + t * I) = conj (((1 - σ : ℝ) : ℂ) + t * I) := by
  simp
  push_cast
  ring
 rw [he, riemannZeta_conj, norm_conj]
 exact mul_le_mul_of_nonneg_right (vgY hσ hσ' ht) (norm_nonneg _)
end vaa.vab.vaP
end
section
open Complex MeasureTheory Set Filter
open scoped Interval Topology
namespace vaa.vab.vdO
noncomputable def vbH (a x : ℝ) : ℂ := ((x - a - 1 / 2 : ℝ) : ℂ)
noncomputable def vbK (a x : ℝ) : ℂ :=
 (((x - a) ^ 2 - (x - a) + 1 / 6 : ℝ) / 2 : ℝ)
lemma vin (a x : ℝ) :
  HasDerivAt (vbH a) 1 x := by
 unfold vbH
 convert (((hasDerivAt_id x).sub_const a).sub_const (1 / 2)).ofReal_comp using 1 <;> simp
lemma vhF (a x : ℝ) :
  HasDerivAt (vbK a) (vbH a x) x := by
 unfold vbK vbH
 convert ((((hasDerivAt_id x).sub_const a).pow 2).sub
  ((hasDerivAt_id x).sub_const a) |>.add_const (1 / 6) |>.div_const 2).ofReal_comp using 1 <;>
  simp <;> ring
lemma viK (a : ℝ) {x : ℝ} (hx : x ∈ Icc a (a + 1)) :
  ‖vbK a x‖ ≤ 1 / 12 := by
 rw [vbK, Complex.norm_real, Real.norm_eq_abs, abs_le]
 have hu : 0 ≤ x - a := by linarith [hx.1]
 have hv : x - a ≤ 1 := by linarith [hx.2]
 have hp : (x - a) ^ 2 ≤ x - a := by nlinarith
 constructor <;> nlinarith [sq_nonneg (x - a - 1 / 2)]
lemma vml {f g h : ℝ → ℂ} {a : ℝ}
  (hf : ∀ x ∈ Icc a (a + 1), HasDerivAt f (g x) x)
  (hg : ∀ x ∈ Icc a (a + 1), HasDerivAt g (h x) x)
  (hgi : IntervalIntegrable g volume a (a + 1))
  (hhi : IntervalIntegrable h volume a (a + 1)) :
  (f a + f (a + 1)) / 2 - (∫ x in a..a + 1, f x)
   - (g (a + 1) - g a) / 12 =
   -(∫ x in a..a + 1, vbK a x * h x) := by
 have hab : a ≤ a + 1 := by linarith
 have hfi : IntervalIntegrable f volume a (a + 1) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
 have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
  (u := vbH a) (u' := fun _ => (1 : ℂ)) (v := f) (v' := g)
  (fun x _ => vin a x)
  (fun x hx => hf x (by simpa [uIcc_of_le hab] using hx))
  intervalIntegrable_const hgi
 have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
  (u := vbK a) (u' := vbH a) (v := g) (v' := h)
  (fun x _ => vhF a x)
  (fun x hx => hg x (by simpa [uIcc_of_le hab] using hx))
  ((show Continuous (vbH a) by unfold vbH; fun_prop).intervalIntegrable _ _) hhi
 simp only [one_mul] at h1
 rw [h1] at h2
 norm_num [vbH, vbK] at h2
 unfold vbK
 push_cast
 linear_combination h2
lemma vmg {f g h : ℝ → ℂ} {a : ℝ}
  (hf : ∀ x ∈ Icc a (a + 1), HasDerivAt f (g x) x)
  (hg : ∀ x ∈ Icc a (a + 1), HasDerivAt g (h x) x)
  (hgi : IntervalIntegrable g volume a (a + 1))
  (hhi : IntervalIntegrable h volume a (a + 1)) :
  ‖(f a + f (a + 1)) / 2 - (∫ x in a..a + 1, f x)
   - (g (a + 1) - g a) / 12‖ ≤
   (1 / 12 : ℝ) * ∫ x in a..a + 1, ‖h x‖ := by
 rw [vml hf hg hgi hhi, norm_neg, ← intervalIntegral.integral_const_mul]
 apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ (hhi.norm.const_mul _)
 ·filter_upwards with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (viK a ⟨hx.1.le, hx.2⟩) (norm_nonneg _)
lemma vlD {f g h : ℝ → ℂ} (N M : ℕ) (hNM : N ≤ M)
  (hf : ∀ x : ℝ, (N : ℝ) ≤ x → HasDerivAt f (g x) x)
  (hg : ∀ x : ℝ, (N : ℝ) ≤ x → HasDerivAt g (h x) x)
  (hc : ContinuousOn h (Ici (N : ℝ))) :
  ‖(∑ k ∈ Finset.Ico N M, f k) + (f M - f N) / 2
    - (∫ x in (N : ℝ)..M, f x) - (g M - g N) / 12‖ ≤
   (1 / 12 : ℝ) * ∫ x in (N : ℝ)..M, ‖h x‖ := by
 have hfc : ContinuousOn f (Ici (N : ℝ)) :=
  fun x hx => (hf x hx).continuousAt.continuousWithinAt
 have hgc : ContinuousOn g (Ici (N : ℝ)) :=
  fun x hx => (hg x hx).continuousAt.continuousWithinAt
 have hint {u v : ℝ} (hu : (N : ℝ) ≤ u) (huv : u ≤ v) :
   IntervalIntegrable f volume u v ∧ IntervalIntegrable g volume u v ∧
    IntervalIntegrable h volume u v := by
  have hsub : uIcc u v ⊆ Ici (N : ℝ) := by
   rw [uIcc_of_le huv]
   exact fun x hx => hu.trans hx.1
  exact ⟨(hfc.mono hsub).intervalIntegrable,
   (hgc.mono hsub).intervalIntegrable, (hc.mono hsub).intervalIntegrable⟩
 induction M, hNM using Nat.le_induction with
 | base => simp
 | succ M hNM ih =>
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hM1 : (M : ℝ) ≤ M + 1 := by linarith
  have hI1 := hint (u := N) (v := M) le_rfl hNM'
  have hI2 := hint (u := M) (v := M + 1) hNM' hM1
  have hloc := vmg (a := (M : ℝ))
   (fun x hx => hf x (hNM'.trans hx.1))
   (fun x hx => hg x (hNM'.trans hx.1)) hI2.2.1 hI2.2.2
  have hsumF := intervalIntegral.integral_add_adjacent_intervals hI1.1 hI2.1
  have hsumH := intervalIntegral.integral_add_adjacent_intervals hI1.2.2.norm hI2.2.2.norm
  rw [Finset.sum_Ico_succ_top hNM]
  push_cast
  calc
   _ = ‖((∑ k ∈ Finset.Ico N M, f k) + (f M - f N) / 2
     - (∫ x in (N : ℝ)..M, f x) - (g M - g N) / 12)
     + ((f M + f (M + 1)) / 2 - (∫ x in (M : ℝ)..M + 1, f x)
      - (g (M + 1) - g M) / 12)‖ := by
    congr 1
    rw [← hsumF]
    ring
   _ ≤ ‖(∑ k ∈ Finset.Ico N M, f k) + (f M - f N) / 2
     - (∫ x in (N : ℝ)..M, f x) - (g M - g N) / 12‖
     + ‖(f M + f (M + 1)) / 2 - (∫ x in (M : ℝ)..M + 1, f x)
      - (g (M + 1) - g M) / 12‖ := norm_add_le _ _
   _ ≤ (1 / 12 : ℝ) * (∫ x in (N : ℝ)..M, ‖h x‖)
     + (1 / 12 : ℝ) * (∫ x in (M : ℝ)..M + 1, ‖h x‖) :=
    add_le_add ih hloc
   _ = (1 / 12 : ℝ) * ∫ x in (N : ℝ)..M + 1, ‖h x‖ := by
    rw [← mul_add, hsumH]
lemma veP {f g h : ℝ → ℂ} (N : ℕ) {L : ℂ}
  (hf : ∀ x : ℝ, (N : ℝ) ≤ x → HasDerivAt f (g x) x)
  (hg : ∀ x : ℝ, (N : ℝ) ≤ x → HasDerivAt g (h x) x)
  (hc : ContinuousOn h (Ici (N : ℝ)))
  (hsumint : Tendsto (fun M : ℕ => (∑ k ∈ Finset.Ico N M, f k) -
   (∫ x in (N : ℝ)..M, f x)) atTop (𝓝 L))
  (hf0 : Tendsto (fun M : ℕ => f M) atTop (𝓝 0))
  (hg0 : Tendsto (fun M : ℕ => g M) atTop (𝓝 0))
  (hhi : IntegrableOn h (Ioi (N : ℝ))) :
  ‖L - f N / 2 + g N / 12‖ ≤
   (1 / 12 : ℝ) * ∫ x in Ioi (N : ℝ), ‖h x‖ := by
 have hIH := intervalIntegral_tendsto_integral_Ioi (N : ℝ) hhi.norm
  tendsto_natCast_atTop_atTop
 have hL := ((hsumint.add ((hf0.sub_const (f N)).div_const 2)).sub
  ((hg0.sub_const (g N)).div_const 12)).norm
 have hR := hIH.const_mul (1 / 12 : ℝ)
 have hlim := le_of_tendsto_of_tendsto hL hR
  (show ∀ᶠ M : ℕ in atTop,
   ‖((∑ k ∈ Finset.Ico N M, f k) - (∫ x in (N : ℝ)..M, f x)) +
    (f M - f N) / 2 - (g M - g N) / 12‖ ≤
    (1 / 12 : ℝ) * ∫ x in (N : ℝ)..M, ‖h x‖ from by
   filter_upwards [eventually_ge_atTop N] with M hM
   convert vlD N M hM hf hg hc using 1 <;> congr 1 <;> ring)
 convert hlim using 1 <;> congr 1 <;> ring
end vaa.vab.vdO
end
section
open Complex MeasureTheory Set Filter
namespace vaa.vaz
variable {q : ℕ} [NeZero q]
lemma vfP {t : ℝ} (ht : 0 < t) (s : ℂ) :
  ‖(t : ℂ) ^ (-(s + 1))‖ = t ^ (-(s.re + 1)) := by
 rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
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
lemma vmG {s : ℂ} (hs : 0 < s.re) : ‖vce s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by
 rw [vkM hs]
 have hb : ‖vcd s‖ ≤ 1 / s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul (1 : ℝ)
  refine (norm_integral_le_of_norm_le hi ((ae_restrict_iff' measurableSet_Ioi).2
   (Filter.Eventually.of_forall fun t ht => ?_))).trans (le_of_eq ?_)
  ·have ht' : (0:ℝ) < t := lt_trans one_pos ht
   rw [norm_mul, vfP ht']
   exact mul_le_mul_of_nonneg_right (vih ht'.le) (Real.rpow_nonneg ht'.le _)
  ·rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
    show -(s.re + 1) + 1 = -s.re by ring]
   have : s.re ≠ 0 := hs.ne'
   field_simp
 refine (norm_add_le _ _).trans ?_
 rw [norm_mul, norm_mul]
 have := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ ‖s‖ * ‖s - 1‖)
 rw [mul_one_div] at this
 linarith
end vaa.vaz
end
section
open Complex MeasureTheory Set Filter Finset
open scoped Topology Interval
namespace vaa.vab.vcO
open vaa.vaz
lemma vjb {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
  riemannZeta s = 1 + 1 / (s - 1) + s * vcd s := by
 have hh := vkM hs
 rw [vbm hs1] at hh
 have hn : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
 apply (mul_left_cancel₀ hn)
 calc
  (s - 1) * riemannZeta s = s + s * (s - 1) * vcd s := hh
  _ = (s - 1) * (1 + 1 / (s - 1) + s * vcd s) := by field_simp [hn]; ring
noncomputable def vbG (s : ℂ) (x : ℝ) : ℂ :=
 (-s * (x : ℂ) ^ (-s - 1)) * (B1 x : ℝ)
lemma vgl (s : ℂ) (x : ℝ) :
  vbG s x = s * (saw x * (x : ℂ) ^ (-(s + 1))) +
   (s / 2) * (x : ℂ) ^ (-s - 1) := by
 unfold vbG B1 saw
 push_cast
 rw [show -(s + 1) = -s - 1 by ring]
 ring
lemma vfE {s : ℂ} (hs : 0 < s.re) :
  IntegrableOn (vbG s) (Ioi (1 : ℝ)) := by
 change IntegrableOn (fun x => vbG s x) (Ioi (1 : ℝ))
 simp_rw [vgl]
 exact ((vaW hs).const_mul s).add
  ((integrableOn_Ioi_cpow_of_lt (a := -s - 1) (by simp; linarith)
   (by norm_num : (0 : ℝ) < 1)).const_mul (s / 2))
lemma vhE {s : ℂ} (hs : 0 < s.re) :
  (∫ x in Ioi (1 : ℝ), vbG s x) = s * vcd s + 1 / 2 := by
 have hs0 : s ≠ 0 := by intro he; simp [he] at hs
 have hfi := vaW hs
 have hgi := integrableOn_Ioi_cpow_of_lt (a := -s - 1) (by simp; linarith)
  (by norm_num : (0 : ℝ) < 1)
 simp_rw [vgl]
 rw [integral_add (hfi.const_mul s) (hgi.const_mul (s / 2)),
  integral_const_mul, integral_const_mul,
  integral_Ioi_cpow_of_lt (by simp; linarith) (by norm_num : (0 : ℝ) < 1)]
 simp only [Complex.ofReal_one, Complex.one_cpow, vcd]
 field_simp [hs0]
 ring
lemma vid {s : ℂ} (hs : 0 < s.re) {M : ℕ} (hM : 1 ≤ M) :
  (∑ k ∈ range M, (k : ℂ) ^ (-s)) - (∫ x in (1 : ℝ)..M, (x : ℂ) ^ (-s)) =
   (1 - (M : ℂ) ^ (-s)) / 2 + ∫ x in (1 : ℝ)..M, vbG s x := by
 let f : ℝ → ℂ := fun x => (x : ℂ) ^ (-s)
 have hs0 : -s ≠ 0 := by
  intro he
  have := congrArg Complex.re he
  simp at this
  linarith
 have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
 have hderiv (x : ℝ) (hx : 1 ≤ x) :
   HasDerivAt f (-s * (x : ℂ) ^ (-s - 1)) x :=
  hasDerivAt_ofReal_cpow_const (by linarith) hs0
 have hc : ContinuousOn (deriv f) (uIcc (1 : ℝ) M) := by
  rw [uIcc_of_le hM']
  apply ContinuousOn.congr (f := fun x : ℝ => -s * (x : ℂ) ^ (-s - 1))
  ·intro x hx
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
    (Or.inr (by linarith [hx.1])))).continuousWithinAt
  ·intro x hx
   exact (hderiv x hx.1).deriv
 have hh := vdE (f := f)
  (a := 1) (b := (M : ℝ)) (by norm_num) hM'
  (fun x hx => (hderiv x hx.1).differentiableAt) hc
 simp only [RCLike.ofReal_eq_complex_ofReal] at hh
 have hsets : Finset.Ioc 1 M = Finset.Ico 2 (M + 1) := by ext k; simp; omega
 have hint : (∫ x in (1 : ℝ)..M, deriv f x * (B1 x : ℝ)) =
   ∫ x in (1 : ℝ)..M, vbG s x := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hM'] at hx
  dsimp only
  rw [(hderiv x hx.1).deriv]
  rfl
 rw [hint] at hh
 simp only [Nat.floor_one, Nat.floor_natCast] at hh
 rw [hsets, sum_Ico_eq_sub _ (by omega)] at hh
 simp only [sum_range_succ, sum_range_zero, add_zero] at hh
 norm_num [f, B1, hs0] at hh
 linear_combination hh
lemma vea {s : ℂ} (hs : 0 < s.re) :
  Tendsto (fun M : ℕ => (∑ k ∈ range M, (k : ℂ) ^ (-s)) -
   (∫ x in (1 : ℝ)..M, (x : ℂ) ^ (-s))) atTop (𝓝 (1 + s * vcd s)) := by
 have hf0 : Tendsto (fun M : ℕ => (M : ℂ) ^ (-s)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  change Tendsto (fun M : ℕ => ‖(M : ℂ) ^ (-s)‖) atTop (𝓝 0)
  simp only [Complex.norm_natCast_cpow_of_re_ne_zero _
   (show (-s).re ≠ 0 by simp only [Complex.neg_re]; linarith), Complex.neg_re]
  exact (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
 have hI := intervalIntegral_tendsto_integral_Ioi (1 : ℝ)
  (vfE hs) tendsto_natCast_atTop_atTop
 have hlim := ((hf0.const_sub 1).div_const 2).add hI
 rw [vhE hs] at hlim
 have he : (1 - (0 : ℂ)) / 2 + (s * vcd s + 1 / 2) = 1 + s * vcd s := by ring
 rw [he] at hlim
 apply hlim.congr'
 filter_upwards [eventually_ge_atTop 1] with M hM
 exact (vid hs hM).symm
lemma vhI {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
  {N : ℕ} (hN : 1 ≤ N) :
  Tendsto (fun M : ℕ => (∑ k ∈ Ico N M, (k : ℂ) ^ (-s)) -
   (∫ x in (N : ℝ)..M, (x : ℂ) ^ (-s))) atTop
   (𝓝 (riemannZeta s - (∑ k ∈ range N, (k : ℂ) ^ (-s)) -
    (N : ℂ) ^ (1 - s) / (s - 1))) := by
 have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
 have hint {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
   IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro x hx
  exact (Complex.continuousAt_ofReal_cpow_const _ _
   (Or.inr (by linarith [hx.1]))).continuousWithinAt
 have hIN : (∫ x in (1 : ℝ)..N, (x : ℂ) ^ (-s)) =
   ((N : ℂ) ^ (1 - s) - 1) / (1 - s) := by
  rw [integral_cpow (Or.inr ⟨by intro he; exact hs1 (neg_inj.mp he),
   by rw [uIcc_of_le hN']; simp⟩), Complex.ofReal_one, Complex.one_cpow]
  push_cast
  congr 2 <;> ring
 have hlim := ((vea hs).sub_const
  (∑ k ∈ range N, (k : ℂ) ^ (-s))).add_const
   (∫ x in (1 : ℝ)..N, (x : ℂ) ^ (-s))
 have htarget : (1 + s * vcd s - (∑ k ∈ range N, (k : ℂ) ^ (-s))) +
   (∫ x in (1 : ℝ)..N, (x : ℂ) ^ (-s)) =
   riemannZeta s - (∑ k ∈ range N, (k : ℂ) ^ (-s)) -
    (N : ℂ) ^ (1 - s) / (s - 1) := by
  rw [hIN, vjb hs hs1]
  field_simp [sub_ne_zero.mpr hs1, sub_ne_zero.mpr hs1.symm]
  ring
 rw [htarget] at hlim
 apply hlim.congr'
 filter_upwards [eventually_ge_atTop N] with M hM
 have hM' : (N : ℝ) ≤ M := by exact_mod_cast hM
 have hcat := intervalIntegral.integral_add_adjacent_intervals
  (hint le_rfl hN') (hint hN' hM')
 rw [sum_Ico_eq_sub _ hM, ← hcat]
 ring
end vaa.vab.vcO
end
section
open Real Finset Filter Topology
namespace vaa.vcP.vjc
lemma vlE {a : ℝ} (ha : 0 < a) :
  HasSum (fun k : ℕ => (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1))
   (Real.log (1 + a⁻¹)) := Real.hasSum_log_one_add_inv ha
lemma vhU {a : ℝ} (ha : 0 < a) (k : ℕ) :
  0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) := by positivity
lemma vjR {a : ℝ} (ha : 0 < a) : 2 / (2 * a + 1) ≤ Real.log (1 + a⁻¹) := by
 have := le_hasSum (vlE ha) 0 (fun k _ => vhU ha k)
 simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at this
 rw [div_eq_mul_one_div]; exact this
lemma vbn {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) ≤
        Real.log (1 + a⁻¹) ∧
      Real.log (1 + a⁻¹) ≤ ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) +
        2 / (2 * K + 1) * (1 / (2 * a + 1)) ^ (2 * K + 1) / (1 - (1 / (2 * a + 1)) ^ 2) := by
  have h := vlE ha
  refine ⟨sum_le_hasSum _ (fun k _ => vhU ha k) h, ?_⟩
  set y : ℝ := 1 / (2 * a + 1) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by linarith)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  set f : ℕ → ℝ := fun k => (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) with hf
  have htail := (hasSum_nat_add_iff' K).2 h
  have hg : HasSum (fun k : ℕ => 2 / (2 * K + 1) * y ^ (2 * K + 1) * (y ^ 2) ^ k)
      (2 / (2 * K + 1) * y ^ (2 * K + 1) / (1 - y ^ 2)) := by
    have := (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 / (2 * K + 1) * y ^ (2 * K + 1))
    rwa [← div_eq_mul_inv] at this
  have hle : ∀ k, f (k + K) ≤ 2 / (2 * K + 1) * y ^ (2 * K + 1) * (y ^ 2) ^ k := by
    intro k
    simp only [hf]
    have e : y ^ (2 * (↑(k + K) : ℕ) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [show (2 : ℝ) * ((k + K : ℕ) : ℝ) + 1 = 2 * (k + K : ℕ) + 1 from rfl]
    have e2 : y ^ (2 * (k + K) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e2]
    have hk : (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) ≤ 2 / (2 * K + 1) := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hp : 0 ≤ y ^ (2 * K + 1) * (y ^ 2) ^ k := by positivity
    calc (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * (y ^ (2 * K + 1) * (y ^ 2) ^ k)
        ≤ 2 / (2 * K + 1) * (y ^ (2 * K + 1) * (y ^ 2) ^ k) := mul_le_mul_of_nonneg_right hk hp
      _ = _ := by ring
  have hT := hasSum_le hle htail hg
  linarith
lemma vkg {a : ℝ} (ha : 0 < a) :
  Real.log (1 + a⁻¹) ≤ 2 / (2 * a + 1) + 1 / (6 * a * (a + 1) * (2 * a + 1)) := by
 have h := (vbn ha 1).2
 simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, zero_add, div_one, mul_one,
  pow_one, Nat.cast_one] at h
 refine h.trans (le_of_eq ?_)
 have h1 : (2 * a + 1) ≠ 0 := by positivity
 have h3 : (1 : ℝ) - (1 / (2 * a + 1)) ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by
  field_simp; ring
 have h4 : (2 : ℝ) / (2 + 1) * (1 / (2 * a + 1)) ^ (2 + 1) / (4 * a * (a + 1) / (2 * a + 1) ^ 2) =
   1 / (6 * a * (a + 1) * (2 * a + 1)) := by
  have : a + 1 ≠ 0 := by positivity
  rw [show (2 : ℕ) + 1 = 3 from rfl, div_pow, one_pow]
  field_simp; ring
 rw [h3, h4, mul_one_div]
lemma vmx {k : ℕ} (hk : 1 ≤ k) :
  1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2)) ≤
    Real.log ((k : ℝ) + 1) - Real.log k - 1 / ((k : ℝ) + 1) ∧
   Real.log ((k : ℝ) + 1) - Real.log k - 1 / ((k : ℝ) + 1) ≤
    1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) := by
 have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
 have hlog : Real.log ((k : ℝ) + 1) - Real.log k = Real.log (1 + (k : ℝ)⁻¹) := by
  rw [← Real.log_div (by positivity) hk0.ne']; congr 1; field_simp
 rw [hlog]
 have hl := vjR hk0
 have hu := vkg hk0
 constructor
 ·have : 1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2)) ≤ 2 / (2 * k + 1) - 1 / ((k : ℝ) + 1) := by
   rw [div_sub_div _ _ (by positivity) (by positivity), div_sub_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
   nlinarith [hk0]
  linarith
 ·have : 2 / (2 * (k : ℝ) + 1) + 1 / (6 * k * (k + 1) * (2 * k + 1)) - 1 / ((k : ℝ) + 1) ≤
    1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) := by
   have e1 : 2 / (2 * (k : ℝ) + 1) + 1 / (6 * k * (k + 1) * (2 * k + 1)) - 1 / ((k : ℝ) + 1) =
     (6 * k + 1) / (6 * k * (k + 1) * (2 * k + 1)) := by field_simp; ring
   have e2 : 1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) = 3 * (2 * k + 1) / (6 * k * (k + 1) * (2 * k + 1)) := by
    field_simp; ring
   rw [e1, e2]
   exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith
lemma vmy (n : ℕ) : ∀ M, n ≤ M →
  ((harmonic n : ℚ) : ℝ) - Real.log n - (((harmonic M : ℚ) : ℝ) - Real.log M) =
   ∑ k ∈ Ico n M, (Real.log ((k : ℝ) + 1) - Real.log k - 1 / ((k : ℝ) + 1)) := by
 intro M hM
 induction M, hM using Nat.le_induction with
 | base => simp
 | succ M hnM ih =>
  rw [sum_Ico_succ_top hnM, ← ih, harmonic_succ]
  push_cast
  ring
lemma vil {n : ℕ} (hn : 1 ≤ n) :
  1 / (2 * ((n : ℝ) + 1)) ≤ ((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant ∧
   ((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant ≤ 1 / (2 * (n : ℝ)) := by
 set u : ℕ → ℝ := fun M => ((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniSeq' M with hu
 have hlim : Tendsto u atTop (𝓝 (((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant)) :=
  tendsto_const_nhds.sub tendsto_eulerMascheroniSeq'
 have hseq : ∀ M, 1 ≤ M → eulerMascheroniSeq' M = ((harmonic M : ℚ) : ℝ) - Real.log M := by
  intro M hM; rw [eulerMascheroniSeq', if_neg (by omega)]
 have hlow : ∀ M, n ≤ M → 1 / (2 * ((n : ℝ) + 1)) - 1 / (2 * ((M : ℝ) + 1)) ≤ u M := by
  intro M hM
  simp only [hu]
  rw [hseq M (le_trans hn hM), vmy n M hM]
  have hsum : ∑ k ∈ Ico n M, (1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2))) =
    1 / (2 * ((n : ℝ) + 1)) - 1 / (2 * ((M : ℝ) + 1)) := by
   induction M, hM using Nat.le_induction with
   | base => simp
   | succ M hnM ih => rw [sum_Ico_succ_top hnM, ih]; push_cast; ring
  rw [← hsum]
  exact sum_le_sum fun k hk => (vmx (le_trans hn (mem_Ico.1 hk).1)).1
 have hup : ∀ M, n ≤ M → u M ≤ 1 / (2 * (n : ℝ)) - 1 / (2 * (M : ℝ)) := by
  intro M hM
  simp only [hu]
  rw [hseq M (le_trans hn hM), vmy n M hM]
  have hsum : ∑ k ∈ Ico n M, (1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1))) =
    1 / (2 * (n : ℝ)) - 1 / (2 * (M : ℝ)) := by
   induction M, hM using Nat.le_induction with
   | base => simp
   | succ M hnM ih => rw [sum_Ico_succ_top hnM, ih]; push_cast; ring
  rw [← hsum]
  exact sum_le_sum fun k hk => (vmx (le_trans hn (mem_Ico.1 hk).1)).2
 have hz1 : Tendsto (fun M : ℕ => 1 / (2 * ((M : ℝ) + 1))) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
  simp only [mul_zero] at this
  refine this.congr fun M => ?_
  field_simp
 have hz2 : Tendsto (fun M : ℕ => 1 / (2 * (M : ℝ))) atTop (𝓝 0) := by
  have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
  simp only [mul_zero] at this
  refine this.congr fun M => ?_
  field_simp
 constructor
 ·have h1 : Tendsto (fun M => u M + 1 / (2 * ((M : ℝ) + 1))) atTop
    (𝓝 (((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant + 0)) := hlim.add hz1
  rw [add_zero] at h1
  exact ge_of_tendsto h1 (eventually_atTop.2 ⟨n, fun M hM => by linarith [hlow M hM]⟩)
 ·have h1 : Tendsto (fun M => u M + 1 / (2 * (M : ℝ))) atTop
    (𝓝 (((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant + 0)) := hlim.add hz2
  rw [add_zero] at h1
  exact le_of_tendsto h1 (eventually_atTop.2 ⟨n, fun M hM => by linarith [hup M hM]⟩)
end vaa.vcP.vjc
end
section
open Finset Real
namespace vaa.vcP.vkl
open vaa.vcP.vjc (vbn)
def vdq : ℕ → ℕ → ℕ
 | 0, _ => 0
 | k + 1, n => vdq k n + 2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1))
def vjS (n : ℕ) : ℕ := vdq 12 n
def vir (n : ℕ) : ℕ := vdq 12 n + 12 + 3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) + 1
lemma vlH (n : ℕ) : ∀ k, (vdq k n : ℝ) ≤
  10 ^ 30 * ∑ j ∈ range k, (2 : ℝ) * (1 / (2 * j + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * j + 1)
 | 0 => by simp [vdq]
 | k + 1 => by
  rw [vdq, sum_range_succ, mul_add, Nat.cast_add]
  refine add_le_add (vlH n k) ?_
  have := Nat.cast_div_le (α := ℝ) (m := 2 * 10 ^ 30) (n := (2 * k + 1) * (2 * n + 1) ^ (2 * k + 1))
  refine this.trans (le_of_eq ?_)
  rw [one_div_pow]
  push_cast
  field_simp
  norm_num
lemma vlQ (n : ℕ) : ∀ k, 10 ^ 30 * ∑ j ∈ range k,
  (2 : ℝ) * (1 / (2 * j + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * j + 1) ≤ (vdq k n : ℝ) + k
 | 0 => by simp [vdq]
 | k + 1 => by
  rw [vdq, sum_range_succ, mul_add, Nat.cast_add, Nat.cast_succ]
  have h1 := vlQ n k
  have hpos : 0 < (2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) := by positivity
  have h2 := Nat.lt_div_mul_add (a := 2 * 10 ^ 30) hpos
  have h3 : ((2 * 10 ^ 30 : ℕ) : ℝ) < ((2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1)) : ℕ) : ℝ) *
    (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) + (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by
   exact_mod_cast h2
  have hq : (0 : ℝ) < (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by exact_mod_cast hpos
  have h4 : (10 : ℝ) ^ 30 * (2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * k + 1)) ≤
    ((2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1)) : ℕ) : ℝ) + 1 := by
   have e : (10 : ℝ) ^ 30 * (2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * k + 1)) =
     ((2 * 10 ^ 30 : ℕ) : ℝ) / (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by
    rw [one_div_pow]; push_cast; field_simp; norm_num
   rw [e, div_le_iff₀ hq]; linarith
  linarith
lemma vkL {n : ℕ} (hn : 1 ≤ n) :
  (vjS n : ℝ) ≤ 10 ^ 30 * Real.log (1 + (n : ℝ)⁻¹) ∧
   10 ^ 30 * Real.log (1 + (n : ℝ)⁻¹) ≤ (vir n : ℝ) := by
 have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
 obtain ⟨h1, h2⟩ := vbn hn0 12
 refine ⟨(vlH n 12).trans (by nlinarith), ?_⟩
 have h3 := vlQ n 12
 set y : ℝ := 1 / (2 * (n : ℝ) + 1) with hy
 have hy0 : 0 < y := by positivity
 have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
 have hy3 : y ≤ 1 / 3 := by
  rw [hy, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
 have htail : 2 / (2 * ((12 : ℕ) : ℝ) + 1) * y ^ (2 * 12 + 1) / (1 - y ^ 2) ≤ 3 / 25 * y ^ 25 := by
  have h1y : 8 / 9 ≤ 1 - y ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  push_cast
  have : 0 ≤ y ^ 25 := by positivity
  nlinarith
 have hfl : (10 : ℝ) ^ 30 * (3 / 25 * y ^ 25) ≤ ((3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) : ℕ) : ℝ) + 1 := by
  have hpos : 0 < 25 * (2 * n + 1) ^ 25 := by positivity
  have h2 := Nat.lt_div_mul_add (a := 3 * 10 ^ 30) hpos
  have hq : (0 : ℝ) < ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by exact_mod_cast hpos
  have h3' : ((3 * 10 ^ 30 : ℕ) : ℝ) < ((3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) : ℕ) : ℝ) *
    ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) + ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by exact_mod_cast h2
  have e : (10 : ℝ) ^ 30 * (3 / 25 * y ^ 25) = ((3 * 10 ^ 30 : ℕ) : ℝ) / ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by
   rw [hy, one_div_pow]; push_cast; field_simp; norm_num
  rw [e, div_le_iff₀ hq]; linarith
 unfold vir
 push_cast
 push_cast at h3
 nlinarith
def isPr (p : ℕ) : Bool :=
 2 ≤ p && (List.range' 2 146).all (fun d => p < d * d || p % d != 0)
lemma voE {p : ℕ} (hp : p < 21609) : isPr p = true ↔ p.Prime := by
 unfold isPr
 simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
  Bool.or_eq_true, bne_iff_ne, ne_eq]
 constructor
 ·intro h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm2 hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.1 hms
  have hm : m ≤ 147 := by nlinarith
  rcases h.2 m ⟨hm2, by omega⟩ with h1 | h1
  ·omega
  ·exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
 ·intro h
  refine ⟨h.two_le, fun d hd => ?_⟩
  by_cases hdd : p < d * d
  ·exact Or.inl hdd
  ·right
   intro hmod
   have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
   rcases h.eq_one_or_self_of_dvd d hdvd with h1 | h1
   ·omega
   ·subst h1; nlinarith
lemma vbZ (a b : ℕ) (hb : 0 < b) :
  ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
 refine ⟨Nat.cast_div_le, ?_⟩
 have h2 := Nat.lt_div_mul_add (a := a) hb
 have hq : (0 : ℝ) < b := by exact_mod_cast hb
 have : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h2
 rw [div_le_iff₀ hq]; linarith
end vaa.vcP.vkl
end
section
open Finset Real
namespace vaa.vcP.vjc
open vaa.vcP.vkl
structure WS where
 Llo : ℕ
 Lhi : ℕ
 Hlo : ℕ
 Hhi : ℕ
 Aplo : ℕ
 Aphi : ℕ
 Anlo : ℕ
 Anhi : ℕ
 Tlo : ℕ
 Thi : ℕ
deriving DecidableEq
def voI (n : ℕ) (s : WS) : WS :=
  let Llo := s.Llo + vjS n
  let Lhi := s.Lhi + vir n
  let w := 10 ^ 30 / ((n + 1) ^ 2)
  { Llo := Llo, Lhi := Lhi,
    Hlo := s.Hlo + 10 ^ 30 / (n + 1), Hhi := s.Hhi + 10 ^ 30 / (n + 1) + 1,
    Aplo := if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 1 then s.Aplo + Llo * w else s.Aplo,
    Aphi := if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 1 then s.Aphi + Lhi * (w + 1) else s.Aphi,
    Anlo := if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 0 then s.Anlo + Llo * w else s.Anlo,
    Anhi := if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 0 then s.Anhi + Lhi * (w + 1) else s.Anhi,
    Tlo := if isPr (n + 1) then s.Tlo + Llo * (10 ^ 30 / (n * (n + 1) * (n + 2))) else s.Tlo,
    Thi := if isPr (n + 1) then s.Thi + Lhi * (10 ^ 30 / (n * (n + 1) * (n + 2)) + 1) else s.Thi }
def vbj : ℕ → ℕ → WS → Option WS
 | _, 0, s => some s
 | n, len + 1, s =>
  if s.Llo + s.Lhi + s.Hlo + s.Hhi + s.Aplo + s.Aphi + s.Anlo + s.Anhi + s.Tlo + s.Thi < 10 ^ 200 then
   vbj (n + 1) len (voI n s) else none
noncomputable def AP (n : ℕ) : ℝ :=
 ∑ k ∈ Icc 1 n, if k ≤ 2000 ∧ k % 2 = 1 then Real.log k / (k : ℝ) ^ 2 else 0
noncomputable def AN (n : ℕ) : ℝ :=
 ∑ k ∈ Icc 1 n, if k ≤ 2000 ∧ k % 2 = 0 then Real.log k / (k : ℝ) ^ 2 else 0
noncomputable def TP (n : ℕ) : ℝ :=
 ∑ k ∈ Icc 1 n, if k.Prime then Real.log k / ((k : ℝ) ^ 3 - k) else 0
noncomputable def Hn (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, 1 / (k : ℝ)
def Inv (n : ℕ) (s : WS) : Prop :=
 (s.Llo : ℝ) ≤ 10 ^ 30 * Real.log n ∧ 10 ^ 30 * Real.log n ≤ s.Lhi ∧
 (s.Hlo : ℝ) ≤ 10 ^ 30 * Hn n ∧ 10 ^ 30 * Hn n ≤ s.Hhi ∧
 (s.Aplo : ℝ) ≤ 10 ^ 60 * AP n ∧ 10 ^ 60 * AP n ≤ s.Aphi ∧
 (s.Anlo : ℝ) ≤ 10 ^ 60 * AN n ∧ 10 ^ 60 * AN n ≤ s.Anhi ∧
 (s.Tlo : ℝ) ≤ 10 ^ 60 * TP n ∧ 10 ^ 60 * TP n ≤ s.Thi
set_option maxHeartbeats 1000000 in
lemma voz {n : ℕ} (hn : 1 ≤ n) (hn' : n + 1 < 21609) {s : WS} (h : Inv n s) :
  Inv (n + 1) (voI n s) := by
 obtain ⟨l1, l2, h1, h2, p1, p2, q1, q2, t1, t2⟩ := h
 have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
 obtain ⟨i1, i2⟩ := vkL hn
 have hlog : Real.log ((n + 1 : ℕ) : ℝ) = Real.log n + Real.log (1 + (n : ℝ)⁻¹) := by
  rw [← Real.log_mul hn0.ne' (by positivity)]; congr 1; push_cast; field_simp
 have hL1 : ((s.Llo + vjS n : ℕ) : ℝ) ≤ 10 ^ 30 * Real.log ((n + 1 : ℕ) : ℝ) := by
  rw [hlog]; push_cast; linarith
 have hL2 : 10 ^ 30 * Real.log ((n + 1 : ℕ) : ℝ) ≤ ((s.Lhi + vir n : ℕ) : ℝ) := by
  rw [hlog]; push_cast; linarith
 have hlog0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
 obtain ⟨f1, f2⟩ := vbZ (10 ^ 30) (n + 1) (by omega)
 obtain ⟨g1, g2⟩ := vbZ (10 ^ 30) ((n + 1) ^ 2) (by positivity)
 have hH : Hn (n + 1) = Hn n + 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [Hn, Hn, sum_Icc_succ_top (by omega)]
 have hAP : AP (n + 1) = AP n + if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 1 then
   Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 else 0 := by
  rw [AP, AP, sum_Icc_succ_top (by omega)]
 have hAN : AN (n + 1) = AN n + if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 0 then
   Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 else 0 := by
  rw [AN, AN, sum_Icc_succ_top (by omega)]
 have hTP : TP (n + 1) = TP n + if (n + 1).Prime then
   Real.log ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ)) else 0 := by
  rw [TP, TP, sum_Icc_succ_top (by omega)]
 have hpr : isPr (n + 1) = true ↔ (n + 1).Prime := voE hn'
 set Lo := s.Llo + vjS n
 set Hi := s.Lhi + vir n
 set w := 10 ^ 30 / ((n + 1) ^ 2)
 have hw : ((10 ^ 30 : ℕ) : ℝ) / (((n + 1) ^ 2 : ℕ) : ℝ) = 10 ^ 30 / ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
 rw [hw] at g1 g2
 have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
 have hLo0 : (0 : ℝ) ≤ Lo := Nat.cast_nonneg _
 have hT1 : ((Lo * w : ℕ) : ℝ) ≤ 10 ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  rw [Nat.cast_mul]
  have e : (10 : ℝ) ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) =
    (10 ^ 30 * Real.log ((n + 1 : ℕ) : ℝ)) * (10 ^ 30 / ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
  rw [e]
  exact mul_le_mul hL1 g1 hw0 (by positivity)
 have hT2 : 10 ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) ≤ ((Hi * (w + 1) : ℕ) : ℝ) := by
  rw [Nat.cast_mul, show ((w + 1 : ℕ) : ℝ) = (w : ℝ) + 1 by push_cast; ring]
  have e : (10 : ℝ) ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) =
    (10 ^ 30 * Real.log ((n + 1 : ℕ) : ℝ)) * (10 ^ 30 / ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
  rw [e]
  exact mul_le_mul hL2 g2 (by positivity) (by positivity)
 set w3 := 10 ^ 30 / (n * (n + 1) * (n + 2))
 obtain ⟨k1, k2⟩ := vbZ (10 ^ 30) (n * (n + 1) * (n + 2)) (by positivity)
 have hw3 : ((10 ^ 30 : ℕ) : ℝ) / ((n * (n + 1) * (n + 2) : ℕ) : ℝ) =
   10 ^ 30 / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ)) := by push_cast; ring_nf
 rw [hw3] at k1 k2
 have hw30 : (0 : ℝ) ≤ w3 := Nat.cast_nonneg _
 have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ) := by
  push_cast
  have : (0 : ℝ) < (n : ℝ) * (n + 1) * (n + 2) := by positivity
  nlinarith
 have hU1 : ((Lo * w3 : ℕ) : ℝ) ≤
   10 ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ))) := by
  rw [Nat.cast_mul]
  have e : (10 : ℝ) ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ))) =
    (10 ^ 30 * Real.log ((n + 1 : ℕ) : ℝ)) * (10 ^ 30 / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ))) := by
   ring
  rw [e]
  exact mul_le_mul hL1 k1 hw30 (by positivity)
 have hU2 : 10 ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ))) ≤
   ((Hi * (w3 + 1) : ℕ) : ℝ) := by
  rw [Nat.cast_mul, show ((w3 + 1 : ℕ) : ℝ) = (w3 : ℝ) + 1 by push_cast; ring]
  have e : (10 : ℝ) ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ))) =
    (10 ^ 30 * Real.log ((n + 1 : ℕ) : ℝ)) * (10 ^ 30 / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ))) := by
   ring
  rw [e]
  exact mul_le_mul hL2 k2 (by positivity) (by positivity)
 refine ⟨hL1, hL2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·show ((s.Hlo + 10 ^ 30 / (n + 1) : ℕ) : ℝ) ≤ _
  have e : (10 : ℝ) ^ 30 * (Hn n + 1 / ((n + 1 : ℕ) : ℝ)) =
    10 ^ 30 * Hn n + ((10 ^ 30 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hH, e, Nat.cast_add s.Hlo]; linarith
 ·show _ ≤ ((s.Hhi + 10 ^ 30 / (n + 1) + 1 : ℕ) : ℝ)
  have e : (10 : ℝ) ^ 30 * (Hn n + 1 / ((n + 1 : ℕ) : ℝ)) =
    10 ^ 30 * Hn n + ((10 ^ 30 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hH, e, Nat.cast_add (s.Hhi + 10 ^ 30 / (n + 1)) 1, Nat.cast_add s.Hhi, Nat.cast_one]; linarith
 ·show ((if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 1 then s.Aplo + Lo * w else s.Aplo : ℕ) : ℝ) ≤ _
  rw [hAP]; split_ifs
  ·push_cast at hT1 ⊢; linarith
  ·linarith
 ·show _ ≤ ((if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 1 then s.Aphi + Hi * (w + 1) else s.Aphi : ℕ) : ℝ)
  rw [hAP]; split_ifs
  ·push_cast at hT2 ⊢; linarith
  ·linarith
 ·show ((if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 0 then s.Anlo + Lo * w else s.Anlo : ℕ) : ℝ) ≤ _
  rw [hAN]; split_ifs
  ·push_cast at hT1 ⊢; linarith
  ·linarith
 ·show _ ≤ ((if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 0 then s.Anhi + Hi * (w + 1) else s.Anhi : ℕ) : ℝ)
  rw [hAN]; split_ifs
  ·push_cast at hT2 ⊢; linarith
  ·linarith
 ·show ((if isPr (n + 1) then s.Tlo + Lo * w3 else s.Tlo : ℕ) : ℝ) ≤ _
  rw [hTP]
  by_cases hp : (n + 1).Prime
  ·rw [if_pos (hpr.2 hp), if_pos hp, Nat.cast_add s.Tlo]; linarith
  ·rw [if_neg (fun h' => hp (hpr.1 h')), if_neg hp]; linarith
 ·show _ ≤ ((if isPr (n + 1) then s.Thi + Hi * (w3 + 1) else s.Thi : ℕ) : ℝ)
  rw [hTP]
  by_cases hp : (n + 1).Prime
  ·rw [if_pos (hpr.2 hp), if_pos hp, Nat.cast_add s.Thi]; linarith
  ·rw [if_neg (fun h' => hp (hpr.1 h')), if_neg hp]; linarith
lemma vaA : ∀ (len n : ℕ) (s s' : WS), 1 ≤ n → n + len < 21609 → Inv n s →
  vbj n len s = some s' → Inv (n + len) s' := by
 intro len
 induction len with
 | zero => intro n s s' _ _ h hw; simp only [vbj, Option.some.injEq] at hw; subst hw; simpa using h
 | succ len ih =>
  intro n s s' hn hl h hw
  rw [vbj] at hw
  split_ifs at hw
  rw [show n + (len + 1) = n + 1 + len by ring]
  exact ih (n + 1) _ _ (by omega) (by omega) (voz hn (by omega) h) hw
lemma voJ : Inv 1 ⟨0, 0, 10 ^ 30, 10 ^ 30, 0, 0, 0, 0, 0, 0⟩ := by
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Hn, AP, AN, TP] <;> norm_num
lemma wk_1 : vbj 1 999 ⟨0, 0, 1000000000000000000000000000000, 1000000000000000000000000000000, 0, 0, 0, 0, 0, 0⟩ = some ⟨6907755278982031797560645885971, 6907755278982173426209847618105, 7485470860550344912656518203889, 7485470860550344912656518204888, 414161961504611866112429851201522357116253156701092759254066, 414161961504644893991352381387024730346154811309554525795294, 515481990341862445653354812546282635595971934886259701770738, 515481990341920617256590012138992855618994460069094222347433, 185405121375821021928608374452994659023263748269892300871818, 185405121375852387410085774719818692258987424866495758945095⟩ := by decide +kernel
lemma wk_2 : vbj 1000 1000 ⟨6907755278982031797560645885971, 6907755278982173426209847618105, 7485470860550344912656518203889, 7485470860550344912656518204888, 414161961504611866112429851201522357116253156701092759254066, 414161961504644893991352381387024730346154811309554525795294, 515481990341862445653354812546282635595971934886259701770738, 515481990341920617256590012138992855618994460069094222347433, 185405121375821021928608374452994659023263748269892300871818, 185405121375852387410085774719818692258987424866495758945095⟩ = some ⟨7600902459541977106977878005395, 7600902459542118735627079750529, 8178368103610282409577656570719, 8178368103610282409577656572718, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405493882399587505837836209168658420609376961454990886384, 185405493882430952994675611114672547964337666297689662125743⟩ := by decide +kernel
lemma wk_3 : vbj 2000 1 ⟨7600902459541977106977878005395, 7600902459542118735627079750529, 8178368103610282409577656570719, 8178368103610282409577656572718, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405493882399587505837836209168658420609376961454990886384, 185405493882430952994675611114672547964337666297689662125743⟩ = some ⟨7601402334583628154891941620977, 7601402334583769783541143366124, 8178867853735219940812039379314, 8178867853735219940812039381314, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405493882399587505837836209168658420609376961454990886384, 185405493882430952994675611114672547964337666297689662125743⟩ := by decide +kernel
lemma wk_4 : vbj 2001 1 ⟨7601402334583628154891941620977, 7601402334583769783541143366124, 8178867853735219940812039379314, 8178867853735219940812039381314, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405493882399587505837836209168658420609376961454990886384, 185405493882430952994675611114672547964337666297689662125743⟩ = some ⟨7601901959875060640144687404312, 7601901959875202268793889149472, 8179367354234720440312538879813, 8179367354234720440312538881814, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405493882399587505837836209168658420609376961454990886384, 185405493882430952994675611114672547964337666297689662125743⟩ := by decide +kernel
lemma wk_5 : vbj 2002 998 ⟨7601901959875060640144687404312, 7601901959875202268793889149472, 8179367354234720440312538879813, 8179367354234720440312538881814, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405493882399587505837836209168658420609376961454990886384, 185405493882430952994675611114672547964337666297689662125743⟩ = some ⟨8006367567650141488955891118828, 8006367567650283117605092876962, 8583749889959187114343792089862, 8583749889959187114343792092861, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405562840222149984480950547839097581236279845441168941712, 185405562840253515474574868107395388073706668107632243579897⟩ := by decide +kernel
lemma wk_6 : vbj 3000 1000 ⟨8006367567650141488955891118828, 8006367567650283117605092876962, 8583749889959187114343792089862, 8583749889959187114343792092861, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405562840222149984480950547839097581236279845441168941712, 185405562840253515474574868107395388073706668107632243579897⟩ = some ⟨8294049640101922416395110122829, 8294049640102064045044311893963, 8871390299795227230713699726351, 8871390299795227230713699730350, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405586570700973189143874705600131186844277402355603049491, 185405586570732338679650831198156255970473208035157501409983⟩ := by decide +kernel
lemma wk_7 : vbj 4000 1000 ⟨8294049640101922416395110122829, 8294049640102064045044311893963, 8871390299795227230713699726351, 8871390299795227230713699730350, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405586570700973189143874705600131186844277402355603049491, 185405586570732338679650831198156255970473208035157501409983⟩ = some ⟨8517193191416132172161405211175, 8517193191416273800810606995309, 9094508852984436967261245531026, 9094508852984436967261245536025, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405597884874748944150465593974393035140758369103051998724, 185405597884906114434848307486060782829088741145557899728730⟩ := by decide +kernel
lemma wk_8 : vbj 5000 1000 ⟨8517193191416132172161405211175, 8517193191416273800810606995309, 9094508852984436967261245531026, 9094508852984436967261245536025, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405597884874748944150465593974393035140758369103051998724, 185405597884906114434848307486060782829088741145557899728730⟩ = some ⟨8699514748210086798373123234359, 8699514748210228427022325031493, 9276813744130243438421523395398, 9276813744130243438421523401397, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405603885359607389524997272036452755855648576719573672389, 185405603885390972880321629328068820037185415902008790936384⟩ := by decide +kernel
lemma wk_9 : vbj 6000 1000 ⟨8699514748210086798373123234359, 8699514748210228427022325031493, 9276813744130243438421523395398, 9276813744130243438421523401397, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405603885359607389524997272036452755855648576719573672389, 185405603885390972880321629328068820037185415902008790936384⟩ = some ⟨8853665428037345102665998617383, 8853665428037486731315200427517, 9430952519809731520556343117182, 9430952519809731520556343124181, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405607665968443979406887680025710340879430170905492343236, 185405607665999809470264556289612257220669970949979533905607⟩ := by decide +kernel
lemma voO : vbj 7000 1000 ⟨8853665428037345102665998617383, 8853665428037486731315200427517, 9430952519809731520556343117182, 9430952519809731520556343124181, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405607665968443979406887680025710340879430170905492343236, 185405607665999809470264556289612257220669970949979533905607⟩ = some ⟨8987196820661867725812342236424, 8987196820662009354461544059558, 9564474984261422509613354674515, 9564474984261422509613354682514, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405609941934997464197237640246365463757466126735449724966, 185405609941966362955091050280089764792907769828688168573434⟩ := by decide +kernel
lemma voR : vbj 8000 1000 ⟨8987196820661867725812342236424, 8987196820662009354461544059558, 9564474984261422509613354674515, 9564474984261422509613354682514, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405609941934997464197237640246365463757466126735449724966, 185405609941966362955091050280089764792907769828688168573434⟩ = some ⟨9104979856318251180351136343753, 9104979856318392809000338179887, 9682251075746638267914524139659, 9682251075746638267914524148658, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405611571748684985824108809499500714336328280398167916276, 185405611571780050476743444981990857461042353696567948584608⟩ := by decide +kernel
lemma voP : vbj 9000 1000 ⟨9104979856318251180351136343753, 9104979856318392809000338179887, 9682251075746638267914524139659, 9682251075746638267914524148658, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405611571748684985824108809499500714336328280398167916276, 185405611571780050476743444981990857461042353696567948584608⟩ = some ⟨9210340371976077481578637322766, 9210340371976219110227839171900, 9787606036044382264178477900021, 9787606036044382264178477910020, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405612778800474506518477656384828942886747350506934400227, 185405612778831839997456488856567570421760399094258202397594⟩ := by decide +kernel
lemma voV : vbj 10000 1000 ⟨9210340371976077481578637322766, 9210340371976219110227839171900, 9787606036044382264178477900021, 9787606036044382264178477910020, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405612778800474506518477656384828942886747350506934400227, 185405612778831839997456488856567570421760399094258202397594⟩ = some ⟨9305650551780402341622589444417, 9305650551780543970271791306551, 9882911670538789768586373744237, 9882911670538789768586373755236, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405613632061745038105615667633045904919338071692393101857, 185405613632093110529056684205319865549693021838760857481343⟩ := by decide +kernel
lemma voS : vbj 11000 1000 ⟨9305650551780402341622589444417, 9305650551780543970271791306551, 9882911670538789768586373744237, 9882911670538789768586373755236, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405613632061745038105615667633045904919338071692393101857, 185405613632093110529056684205319865549693021838760857481343⟩ = some ⟨9392661928770032107790355344703, 9392661928770173736439557219837, 9969919259759633186255036461821, 9969919259759633186255036473820, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405614265533812178530379595677479754215198851111693146230, 185405614265565177669491045658023386175948951140939192359990⟩ := by decide +kernel
lemma voL : vbj 12000 1000 ⟨9392661928770032107790355344703, 9392661928770173736439557219837, 9969919259759633186255036461821, 9969919259759633186255036473820, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405614265533812178530379595677479754215198851111693146230, 185405614265565177669491045658023386175948951140939192359990⟩ = some ⟨9472704636443568533614133304897, 9472704636443710162263335193031, 10049958762390571540524484725040, 10049958762390571540524484738039, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405614793232699750782288155165736735592139957905911854612, 185405614793264065241750879149519721559821378832381348709617⟩ := by decide +kernel
lemma voY : vbj 13000 1000 ⟨9472704636443568533614133304897, 9472704636443710162263335193031, 10049958762390571540524484725040, 10049958762390571540524484738039, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405614793232699750782288155165736735592139957905911854612, 185405614793264065241750879149519721559821378832381348709617⟩ = some ⟨9546812608597290412083230726710, 9546812608597432040732432627844, 10124063987359472745087069645754, 10124063987359472745087069659753, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405615200271717094108079921431646149778586031555567148362, 185405615200303082585082734603141234909956562831579646345822⟩ := by decide +kernel
lemma voW : vbj 14000 1000 ⟨9546812608597290412083230726710, 9546812608597432040732432627844, 10124063987359472745087069645754, 10124063987359472745087069659753, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405615200271717094108079921431646149778586031555567148362, 185405615200303082585082734603141234909956562831579646345822⟩ = some ⟨9615805480084241863556650430424, 9615805480084383492205852344558, 10193054477948842941784063033116, 10193054477948842941784063048115, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405615520041953905750454815799045209500994395129683450609, 185405615520073319396729836800893669108196386519008033187939⟩ := by decide +kernel
lemma voU : vbj 15000 1000 ⟨9615805480084241863556650430424, 9615805480084383492205852344558, 10193054477948842941784063033116, 10193054477948842941784063048115, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405615520041953905750454815799045209500994395129683450609, 185405615520073319396729836800893669108196386519008033187939⟩ = some ⟨9680344001221813035229574344616, 9680344001221954663878776271750, 10257590915797930317123238174156, 10257590915797930317123238190155, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405615800609902871636529466790095524909668645128437503790, 185405615800641268362620031465517162531161439749248164790480⟩ := by decide +kernel
lemma voX : vbj 16000 1000 ⟨9680344001221813035229574344616, 9680344001221954663878776271750, 10257590915797930317123238174156, 10257590915797930317123238190155, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405615800609902871636529466790095524909668645128437503790, 185405615800641268362620031465517162531161439749248164790480⟩ = some ⟨9740968623038247877810180475156, 9740968623038389506459382415290, 10318213699416241240991341929008, 10318213699416241240991341946007, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405616012809629959673977973227052151010421286828247893257, 185405616012840995450660576018234530801974690896565198596358⟩ := by decide +kernel
lemma voQ : vbj 17000 1000 ⟨9740968623038247877810180475156, 9740968623038389506459382415290, 10318213699416241240991341929008, 10318213699416241240991341946007, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405616012809629959673977973227052151010421286828247893257, 185405616012840995450660576018234530801974690896565198596358⟩ = some ⟨9798127036878196489768368451090, 9798127036878338118417570404224, 10375370479300410736634835063035, 10375370479300410736634835081034, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405616202476518305879147381139012292220653002123318946794, 185405616202507883796868496080778727733379112010328213584568⟩ := by decide +kernel
lemma voT : vbj 18000 1000 ⟨9798127036878196489768368451090, 9798127036878338118417570404224, 10375370479300410736634835063035, 10375370479300410736634835081034, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405616202476518305879147381139012292220653002123318946794, 185405616202507883796868496080778727733379112010328213584568⟩ = some ⟨9852194258148472257569673286171, 9852194258148613886218875252305, 10429436238608743798402895296429, 10429436238608743798402895315428, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405616349488495077860053744194375715964180024136680178820, 185405616349519860568851523105681366648117016025530091458113⟩ := by decide +kernel
lemma voM : vbj 19000 1000 ⟨9852194258148472257569673286171, 9852194258148613886218875252305, 10429436238608743798402895296429, 10429436238608743798402895315428, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405616349488495077860053744194375715964180024136680178820, 185405616349519860568851523105681366648117016025530091458113⟩ = some ⟨9903487552536022790995869428895, 9903487552536164419645071408029, 10480728217229327572814460020486, 10480728217229327572814460040485, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405616488059363053054707220436096183781492452508949937766, 185405616488090728544048164453708440410915279815882807287005⟩ := by decide +kernel
lemma voN : Inv 1 ⟨0, 0, 1000000000000000000000000000000, 1000000000000000000000000000000, 0, 0, 0, 0, 0, 0⟩ := voJ
lemma voC : Inv 1000 ⟨6907755278982031797560645885971, 6907755278982173426209847618105, 7485470860550344912656518203889, 7485470860550344912656518204888, 414161961504611866112429851201522357116253156701092759254066, 414161961504644893991352381387024730346154811309554525795294, 515481990341862445653354812546282635595971934886259701770738, 515481990341920617256590012138992855618994460069094222347433, 185405121375821021928608374452994659023263748269892300871818, 185405121375852387410085774719818692258987424866495758945095⟩ := vaA 999 1 _ _ (by norm_num) (by norm_num) voN wk_1
lemma voG : Inv 2000 ⟨7600902459541977106977878005395, 7600902459542118735627079750529, 8178368103610282409577656570719, 8178368103610282409577656572718, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405493882399587505837836209168658420609376961454990886384, 185405493882430952994675611114672547964337666297689662125743⟩ := vaA 1000 1000 _ _ (by norm_num) (by norm_num) voC wk_2
lemma vox : Inv 2001 ⟨7601402334583628154891941620977, 7601402334583769783541143366124, 8178867853735219940812039379314, 8178867853735219940812039381314, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405493882399587505837836209168658420609376961454990886384, 185405493882430952994675611114672547964337666297689662125743⟩ := vaA 1 2000 _ _ (by norm_num) (by norm_num) voG wk_3
lemma vou : Inv 2002 ⟨7601901959875060640144687404312, 7601901959875202268793889149472, 8179367354234720440312538879813, 8179367354234720440312538881814, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405493882399587505837836209168658420609376961454990886384, 185405493882430952994675611114672547964337666297689662125743⟩ := vaA 1 2001 _ _ (by norm_num) (by norm_num) vox wk_4
lemma voF : Inv 3000 ⟨8006367567650141488955891118828, 8006367567650283117605092876962, 8583749889959187114343792089862, 8583749889959187114343792092861, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405562840222149984480950547839097581236279845441168941712, 185405562840253515474574868107395388073706668107632243579897⟩ := vaA 998 2002 _ _ (by norm_num) (by norm_num) vou wk_5
lemma voy : Inv 4000 ⟨8294049640101922416395110122829, 8294049640102064045044311893963, 8871390299795227230713699726351, 8871390299795227230713699730350, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405586570700973189143874705600131186844277402355603049491, 185405586570732338679650831198156255970473208035157501409983⟩ := vaA 1000 3000 _ _ (by norm_num) (by norm_num) voF wk_6
lemma voH : Inv 5000 ⟨8517193191416132172161405211175, 8517193191416273800810606995309, 9094508852984436967261245531026, 9094508852984436967261245536025, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405597884874748944150465593974393035140758369103051998724, 185405597884906114434848307486060782829088741145557899728730⟩ := vaA 1000 4000 _ _ (by norm_num) (by norm_num) voy wk_7
lemma voB : Inv 6000 ⟨8699514748210086798373123234359, 8699514748210228427022325031493, 9276813744130243438421523395398, 9276813744130243438421523401397, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405603885359607389524997272036452755855648576719573672389, 185405603885390972880321629328068820037185415902008790936384⟩ := vaA 1000 5000 _ _ (by norm_num) (by norm_num) voH wk_8
lemma voD : Inv 7000 ⟨8853665428037345102665998617383, 8853665428037486731315200427517, 9430952519809731520556343117182, 9430952519809731520556343124181, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405607665968443979406887680025710340879430170905492343236, 185405607665999809470264556289612257220669970949979533905607⟩ := vaA 1000 6000 _ _ (by norm_num) (by norm_num) voB wk_9
lemma voA : Inv 8000 ⟨8987196820661867725812342236424, 8987196820662009354461544059558, 9564474984261422509613354674515, 9564474984261422509613354682514, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405609941934997464197237640246365463757466126735449724966, 185405609941966362955091050280089764792907769828688168573434⟩ := vaA 1000 7000 _ _ (by norm_num) (by norm_num) voD voO
lemma vov : Inv 9000 ⟨9104979856318251180351136343753, 9104979856318392809000338179887, 9682251075746638267914524139659, 9682251075746638267914524148658, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405611571748684985824108809499500714336328280398167916276, 185405611571780050476743444981990857461042353696567948584608⟩ := vaA 1000 8000 _ _ (by norm_num) (by norm_num) voA voR
lemma voi : Inv 10000 ⟨9210340371976077481578637322766, 9210340371976219110227839171900, 9787606036044382264178477900021, 9787606036044382264178477910020, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405612778800474506518477656384828942886747350506934400227, 185405612778831839997456488856567570421760399094258202397594⟩ := vaA 1000 9000 _ _ (by norm_num) (by norm_num) vov voP
lemma vok : Inv 11000 ⟨9305650551780402341622589444417, 9305650551780543970271791306551, 9882911670538789768586373744237, 9882911670538789768586373755236, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405613632061745038105615667633045904919338071692393101857, 185405613632093110529056684205319865549693021838760857481343⟩ := vaA 1000 10000 _ _ (by norm_num) (by norm_num) voi voV
lemma voq : Inv 12000 ⟨9392661928770032107790355344703, 9392661928770173736439557219837, 9969919259759633186255036461821, 9969919259759633186255036473820, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405614265533812178530379595677479754215198851111693146230, 185405614265565177669491045658023386175948951140939192359990⟩ := vaA 1000 11000 _ _ (by norm_num) (by norm_num) vok voS
lemma vog : Inv 13000 ⟨9472704636443568533614133304897, 9472704636443710162263335193031, 10049958762390571540524484725040, 10049958762390571540524484738039, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405614793232699750782288155165736735592139957905911854612, 185405614793264065241750879149519721559821378832381348709617⟩ := vaA 1000 12000 _ _ (by norm_num) (by norm_num) voq voL
lemma von : Inv 14000 ⟨9546812608597290412083230726710, 9546812608597432040732432627844, 10124063987359472745087069645754, 10124063987359472745087069659753, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405615200271717094108079921431646149778586031555567148362, 185405615200303082585082734603141234909956562831579646345822⟩ := vaA 1000 13000 _ _ (by norm_num) (by norm_num) vog voY
lemma voj : Inv 15000 ⟨9615805480084241863556650430424, 9615805480084383492205852344558, 10193054477948842941784063033116, 10193054477948842941784063048115, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405615520041953905750454815799045209500994395129683450609, 185405615520073319396729836800893669108196386519008033187939⟩ := vaA 1000 14000 _ _ (by norm_num) (by norm_num) von voW
lemma vor : Inv 16000 ⟨9680344001221813035229574344616, 9680344001221954663878776271750, 10257590915797930317123238174156, 10257590915797930317123238190155, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405615800609902871636529466790095524909668645128437503790, 185405615800641268362620031465517162531161439749248164790480⟩ := vaA 1000 15000 _ _ (by norm_num) (by norm_num) voj voU
lemma vof : Inv 17000 ⟨9740968623038247877810180475156, 9740968623038389506459382415290, 10318213699416241240991341929008, 10318213699416241240991341946007, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405616012809629959673977973227052151010421286828247893257, 185405616012840995450660576018234530801974690896565198596358⟩ := vaA 1000 16000 _ _ (by norm_num) (by norm_num) vor voX
lemma voo : Inv 18000 ⟨9798127036878196489768368451090, 9798127036878338118417570404224, 10375370479300410736634835063035, 10375370479300410736634835081034, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405616202476518305879147381139012292220653002123318946794, 185405616202507883796868496080778727733379112010328213584568⟩ := vaA 1000 17000 _ _ (by norm_num) (by norm_num) vof voQ
lemma vot : Inv 19000 ⟨9852194258148472257569673286171, 9852194258148613886218875252305, 10429436238608743798402895296429, 10429436238608743798402895315428, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405616349488495077860053744194375715964180024136680178820, 185405616349519860568851523105681366648117016025530091458113⟩ := vaA 1000 18000 _ _ (by norm_num) (by norm_num) voo voT
lemma vos : Inv 20000 ⟨9903487552536022790995869428895, 9903487552536164419645071408029, 10480728217229327572814460020486, 10480728217229327572814460040485, 415965612609194953981771179511765782034699251719094814675474, 415965612609228017267835359632587260998168063343960781626071, 517283140441681910657737343026314586432520974860560751180381, 517283140441740117615065411569467023913029209691431588727885, 185405616488059363053054707220436096183781492452508949937766, 185405616488090728544048164453708440410915279815882807287005⟩ := vaA 1000 19000 _ _ (by norm_num) (by norm_num) vot voM
end vaa.vcP.vjc
end
section
open Finset Real
namespace vaa.vab.vcT
open vaa.vcP.vkl
open vaa.vcP.vjc (Hn vil vbn)
lemma viF : ∀ n, ((harmonic n : ℚ) : ℝ) = Hn n
 | 0 => by simp [Hn]
 | n + 1 => by
  rw [harmonic_succ, Rat.cast_add, viF n, Hn, Hn, sum_Icc_succ_top (by omega)]
  push_cast; ring
lemma veC : (0.5772156646 : ℝ) ≤ eulerMascheroniConstant ∧
  eulerMascheroniConstant ≤ 0.577215666 := by
 obtain ⟨b1, b2⟩ := vil (n := 20000) (by norm_num)
 rw [viF] at b1 b2
 obtain ⟨l1, l2, h1, h2, -⟩ := vaa.vcP.vjc.vos
 dsimp only at l1 l2 h1 h2
 push_cast at b1 b2 l1 l2 h1 h2
 constructor <;> linarith
end vaa.vab.vcT
end
section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace vaa.vab.vaT
lemma vdR {s : ℂ} (hs : 1 < s.re) :
  ‖riemannZeta s‖ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
 rw [zeta_eq_tsum_one_div_nat_cpow hs, vbg.vbJ hs]
 have hsum := Complex.summable_one_div_nat_cpow.mpr hs
 calc
  _ ≤ ∑' n : ℕ, ‖1 / (n : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hsum.norm
  _ = ∑' n : ℕ, (n : ℝ) ^ (-s.re) := by
   congr 1
   funext n
   rw [one_div, ← Complex.cpow_neg,
    Complex.norm_natCast_cpow_of_re_ne_zero _ (by simp; linarith), Complex.neg_re]
lemma vjN {s : ℂ} (hs : 3 / 2 ≤ s.re) : ‖riemannZeta s‖ ≤ 3 := by
 have hs1 : 1 < s.re := by linarith
 have hh := vbg.vcW hs1 (N := 1) (by norm_num)
 norm_num [vbg.vbD] at hh
 have hden : (0 : ℝ) < s.re - 1 := by linarith
 have hdiv : 1 / (s.re - 1) ≤ 2 := by
  apply (div_le_iff₀ hden).mpr
  linarith
 simp only [one_div] at hdiv
 exact (vdR hs1).trans (by linarith)
lemma vek {a : ℂ} (ha : a.re < 0) :
  Tendsto (fun n : ℕ => (n : ℂ) ^ a) atTop (𝓝 0) := by
 rw [tendsto_zero_iff_norm_tendsto_zero]
 simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ ha.ne]
 simpa only [neg_neg, Function.comp_def] using
  (tendsto_rpow_neg_atTop (by linarith : 0 < -a.re)).comp
   tendsto_natCast_atTop_atTop
lemma vfA {s : ℂ} (hs : 0 < s.re) (hs_one : s ≠ 1)
  {N : ℕ} (hN : 1 ≤ N) :
  ‖riemannZeta s - (∑ k ∈ Finset.range N, (k : ℂ) ^ (-s))
    - (N : ℂ) ^ (-s) / 2
    - (N : ℂ) ^ (1 - s) / (s - 1)
    - s * (N : ℂ) ^ (-s - 1) / 12‖ ≤
   (1 / 12 : ℝ) * ∫ x in Ioi (N : ℝ),
    ‖s * (s + 1) * (x : ℂ) ^ (-s - 2)‖ := by
 have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
 have hs0 : -s ≠ 0 := by
  intro he
  have := congrArg Complex.re he
  simp only [Complex.neg_re, Complex.zero_re] at this
  linarith
 have hs1 : -s - 1 ≠ 0 := by
  intro he
  have := congrArg Complex.re he
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.zero_re] at this
  linarith
 have hf (x : ℝ) (hx : (N : ℝ) ≤ x) :
   HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s))
    (-s * (x : ℂ) ^ (-s - 1)) x :=
  hasDerivAt_ofReal_cpow_const (hN0.trans_le hx).ne' hs0
 have hg (x : ℝ) (hx : (N : ℝ) ≤ x) :
   HasDerivAt (fun y : ℝ => -s * (y : ℂ) ^ (-s - 1))
    (s * (s + 1) * (x : ℂ) ^ (-s - 2)) x := by
  refine ((hasDerivAt_ofReal_cpow_const (hN0.trans_le hx).ne' hs1).const_mul (-s)).congr_deriv ?_
  rw [show -s - 1 - 1 = -s - 2 by ring]
  ring
 have hc : ContinuousOn (fun x : ℝ => s * (s + 1) * (x : ℂ) ^ (-s - 2))
   (Ici (N : ℝ)) := by
  intro x hx
  exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
   (Or.inr (hN0.trans_le hx).ne'))).continuousWithinAt
 have hf0 := vek (a := -s) (by simp; linarith)
 have hg0 := (vek (a := -s - 1) (by simp; linarith)).const_mul (-s)
 simp only [mul_zero] at hg0
 have hhi := (integrableOn_Ioi_cpow_of_lt (a := -s - 2) (by simp; linarith)
  hN0).const_mul (s * (s + 1))
 have hh := vdO.veP N hf hg hc
  (vcO.vhI hs hs_one hN) hf0 hg0 hhi
 push_cast at hh
 refine Eq.trans_le ?_ hh
 refine congrArg (fun z : ℂ => ‖z‖) ?_
 ring
lemma vbr {s : ℂ} (hs : 0 < s.re)
  (hs_one : s ≠ 1)
  {N : ℕ} (hN : 1 ≤ N) :
  ‖riemannZeta s - (∑ k ∈ Finset.range N, (k : ℂ) ^ (-s))
    - (N : ℂ) ^ (-s) / 2 - (N : ℂ) ^ (1 - s) / (s - 1)
    - s * (N : ℂ) ^ (-s - 1) / 12‖ ≤
   ‖s * (s + 1)‖ / (12 * (s.re + 1)) * (N : ℝ) ^ (-s.re - 1) := by
 have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
 have hIH : (∫ x in Ioi (N : ℝ), ‖s * (s + 1) * (x : ℂ) ^ (-s - 2)‖) =
   ‖s * (s + 1)‖ * ((N : ℝ) ^ (-s.re - 1) / (s.re + 1)) := by
  calc
   _ = ∫ x in Ioi (N : ℝ), ‖s * (s + 1)‖ * x ^ (-s.re - 2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hN0.trans hx)]
    simp
   _ = ‖s * (s + 1)‖ * ((N : ℝ) ^ (-s.re - 1) / (s.re + 1)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hN0]
    congr 1
    rw [show -s.re - 2 + 1 = -s.re - 1 by ring,
     show -s.re - 1 = -(s.re + 1) by ring, div_neg, neg_div, neg_neg]
 have hh := vfA hs hs_one hN
 rw [hIH] at hh
 convert hh using 1
 field_simp
lemma vdi {s : ℂ} (hs : 1 < s.re)
  {N : ℕ} (hN : 1 ≤ N) :
  ‖riemannZeta s - (∑ k ∈ Finset.range N, (k : ℂ) ^ (-s))
    - (N : ℂ) ^ (-s) / 2 - (N : ℂ) ^ (1 - s) / (s - 1)
    - s * (N : ℂ) ^ (-s - 1) / 12‖ ≤
   ‖s * (s + 1)‖ / (12 * (s.re + 1)) * (N : ℝ) ^ (-s.re - 1) :=
 vbr (by linarith)
  (by intro he; simp [he] at hs) hN
lemma vfm {s : ℂ} (hs : 1 ≤ s.re) (n : ℕ) :
  ‖∑ k ∈ Finset.range (n + 1), (k : ℂ) ^ (-s)‖ ≤ (harmonic n : ℚ) := by
 have hs0 : -s ≠ 0 := by
  intro he
  have := congrArg Complex.re he
  simp at this
  linarith
 rw [Finset.sum_range_succ']
 simp only [Nat.cast_zero, Complex.zero_cpow hs0, add_zero]
 calc
  _ ≤ ∑ k ∈ Finset.range n, ‖((k + 1 : ℕ) : ℂ) ^ (-s)‖ := norm_sum_le _ _
  _ ≤ ∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1) := by
   apply Finset.sum_le_sum
   intro k hk
   rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k), Complex.neg_re]
   have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos k)
   have hh := Real.rpow_le_rpow_of_exponent_le hk1 (show -s.re ≤ -1 by linarith)
   simpa only [Real.rpow_neg_one, Nat.cast_add, Nat.cast_one, Nat.cast_succ, one_div] using hh
  _ = (harmonic n : ℚ) := by simp [harmonic, Rat.cast_sum, one_div]
lemma vfd {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
  ‖riemannZeta s‖ ≤ (harmonic n : ℚ) + ((n + 1 : ℕ) : ℝ) ^ (-s.re) / 2
   + ((n + 1 : ℕ) : ℝ) ^ (1 - s.re) / ‖s - 1‖
   + ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) / 12
   + ‖s * (s + 1)‖ / (12 * (s.re + 1)) * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
 let N : ℕ := n + 1
 let P : ℂ := ∑ k ∈ Finset.range N, (k : ℂ) ^ (-s)
 let a : ℂ := (N : ℂ) ^ (-s) / 2
 let b : ℂ := (N : ℂ) ^ (1 - s) / (s - 1)
 let c : ℂ := s * (N : ℂ) ^ (-s - 1) / 12
 let R : ℂ := riemannZeta s - P - a - b - c
 have hN0 : 0 < N := Nat.succ_pos n
 have hR := vdi hs (N := N) (by omega)
 have hP := vfm hs.le n
 have ha : ‖a‖ = (N : ℝ) ^ (-s.re) / 2 := by
  simp [a, norm_div, Complex.norm_natCast_cpow_of_pos hN0]
 have hb : ‖b‖ = (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ := by
  simp [b, norm_div, Complex.norm_natCast_cpow_of_pos hN0]
 have hc : ‖c‖ = ‖s‖ * (N : ℝ) ^ (-s.re - 1) / 12 := by
  simp [c, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hN0]
 have htri : ‖riemannZeta s‖ ≤ ‖P‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖R‖ := by
  calc
   _ = ‖P + a + b + c + R‖ := by congr 1; dsimp [R]; ring
   _ ≤ ‖P + a + b + c‖ + ‖R‖ := norm_add_le _ _
   _ ≤ (‖P + a + b‖ + ‖c‖) + ‖R‖ := by gcongr; exact norm_add_le _ _
   _ ≤ ((‖P + a‖ + ‖b‖) + ‖c‖) + ‖R‖ := by gcongr; exact norm_add_le _ _
   _ ≤ ((‖P‖ + ‖a‖ + ‖b‖) + ‖c‖) + ‖R‖ := by gcongr; exact norm_add_le _ _
 rw [ha, hb, hc] at htri
 exact htri.trans (by dsimp [R, P, a, b, c, N] at *; linarith)
lemma vgQ (n : ℕ) :
  (harmonic n : ℚ) + 1 / (2 * ((n + 1 : ℕ) : ℝ)) ≤
   Real.log ((n + 1 : ℕ) : ℝ) + Real.eulerMascheroniConstant := by
 have hh := (vaa.vcP.vjc.vil
  (n := n + 1) (by omega)).2
 rw [harmonic_succ] at hh
 push_cast at hh ⊢
 have hden : (n : ℝ) + 1 ≠ 0 := by positivity
 have he : ((n : ℝ) + 1)⁻¹ = 2 * (1 / (2 * ((n : ℝ) + 1))) := by
  field_simp
 rw [he] at hh
 linarith
lemma vhO {s : ℂ} (hs : 1 < s.re) (ht : 0 < s.im) (n : ℕ) :
  ‖riemannZeta s‖ ≤ Real.log ((n + 1 : ℕ) : ℝ) + Real.eulerMascheroniConstant
   + 1 / s.im + ‖s‖ / (12 * (((n + 1 : ℕ) : ℝ) ^ 2))
   + ‖s * (s + 1)‖ / (24 * (((n + 1 : ℕ) : ℝ) ^ 2)) := by
 let N : ℝ := ((n + 1 : ℕ) : ℝ)
 have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_pos n
 have hN0 : 0 < N := by linarith
 have hp1 : N ^ (-s.re) ≤ 1 / N := by
  have hh := Real.rpow_le_rpow_of_exponent_le hN1 (show -s.re ≤ -1 by linarith)
  simpa only [Real.rpow_neg_one, one_div] using hh
 have hp0 : N ^ (1 - s.re) ≤ 1 := by
  have hh := Real.rpow_le_rpow_of_exponent_le hN1 (show 1 - s.re ≤ 0 by linarith)
  simpa only [Real.rpow_zero] using hh
 have hp2 : N ^ (-s.re - 1) ≤ 1 / N ^ 2 := by
  have hh := Real.rpow_le_rpow_of_exponent_le hN1 (show -s.re - 1 ≤ -2 by linarith)
  simpa only [Real.rpow_neg hN0.le, Real.rpow_two, one_div] using hh
 have hden : s.im ≤ ‖s - 1‖ := by
  simpa using (le_abs_self (s - 1).im).trans (Complex.abs_im_le_norm (s - 1))
 have hden0 : 0 < ‖s - 1‖ := ht.trans_le hden
 have hb : N ^ (1 - s.re) / ‖s - 1‖ ≤ 1 / s.im := by
  exact (div_le_div_of_nonneg_right hp0 hden0.le).trans
   (one_div_le_one_div_of_le ht hden)
 have hc : ‖s‖ * N ^ (-s.re - 1) / 12 ≤ ‖s‖ / (12 * N ^ 2) := by
  calc
   _ ≤ ‖s‖ * (1 / N ^ 2) / 12 := by gcongr
   _ = _ := by ring
 have hd0 : ‖s * (s + 1)‖ / (12 * (s.re + 1)) ≤ ‖s * (s + 1)‖ / 24 := by
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by linarith)
 have hd : ‖s * (s + 1)‖ / (12 * (s.re + 1)) * N ^ (-s.re - 1) ≤
   ‖s * (s + 1)‖ / (24 * N ^ 2) := by
  calc
   _ ≤ (‖s * (s + 1)‖ / 24) * (1 / N ^ 2) :=
    mul_le_mul hd0 hp2 (Real.rpow_nonneg hN0.le _) (by positivity)
   _ = _ := by ring
 have ha : (harmonic n : ℚ) + N ^ (-s.re) / 2 ≤
   Real.log N + Real.eulerMascheroniConstant := by
  calc
   _ ≤ (harmonic n : ℚ) + (1 / N) / 2 := by gcongr
   _ = (harmonic n : ℚ) + 1 / (2 * N) := by ring
   _ ≤ _ := vgQ n
 have hz := vfd hs n
 change ‖riemannZeta s‖ ≤ _ at hz
 change ‖riemannZeta s‖ ≤ Real.log N + Real.eulerMascheroniConstant +
  1 / s.im + ‖s‖ / (12 * N ^ 2) + ‖s * (s + 1)‖ / (24 * N ^ 2)
 dsimp only [N] at ha hb hc hd
 linarith
lemma vka {s : ℂ} (hs0 : 1 ≤ s.re) (hs1 : s.re ≤ 3 / 2)
  (ht : 50 ≤ s.im) :
  ‖s‖ ≤ 1.001 * s.im ∧ ‖s * (s + 1)‖ ≤ 1.004 * s.im ^ 2 := by
 have ht0 : 0 ≤ s.im := by linarith
 have ht2 : 2500 ≤ s.im ^ 2 := by nlinarith
 have hs2 : s.re ^ 2 ≤ 9 / 4 := by nlinarith
 have hs3 : (s.re + 1) ^ 2 ≤ 25 / 4 := by nlinarith
 have hn1 := Complex.sq_norm_sub_sq_im s
 have hn2 := Complex.sq_norm_sub_sq_im (s + 1)
 simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hn2
 have h1 : ‖s‖ ≤ 1.001 * s.im := by nlinarith [norm_nonneg s]
 have h2 : ‖s + 1‖ ≤ 1.002 * s.im := by nlinarith [norm_nonneg (s + 1)]
 refine ⟨h1, ?_⟩
 rw [norm_mul]
 have hp := mul_le_mul h1 h2 (norm_nonneg (s + 1)) (by positivity)
 nlinarith
lemma vbE {s : ℂ}
  (hs : 1 < s.re) (hs1 : s.re ≤ 3 / 2) (ht : 50 ≤ s.im) :
  ‖riemannZeta s‖ ≤ Real.log s.im - 0.048 := by
 let n : ℕ := ⌊s.im / 3⌋₊
 let N : ℝ := ((n + 1 : ℕ) : ℝ)
 have ht0 : 0 < s.im := by linarith
 have hNlo : s.im / 3 ≤ N := by
  dsimp [N, n]
  simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (s.im / 3)).le
 have hNhi : N ≤ s.im / 3 + 1 := by
  dsimp [N, n]
  push_cast
  have hh := Nat.floor_le (show (0 : ℝ) ≤ s.im / 3 by positivity)
  linarith
 have hN0 : 0 < N := by linarith
 have hN2 : s.im ^ 2 ≤ 9 * N ^ 2 := by
  have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ s.im / 3) hNlo 2
  nlinarith
 have hlog : Real.log N ≤ Real.log s.im - Real.log 3 + 3 / s.im := by
  have he : s.im / 3 + 1 = (s.im / 3) * (1 + 3 / s.im) := by field_simp
  calc
   _ ≤ Real.log (s.im / 3 + 1) := Real.log_le_log hN0 hNhi
   _ = Real.log s.im - Real.log 3 + Real.log (1 + 3 / s.im) := by
    rw [he, Real.log_mul (by positivity) (by positivity), Real.log_div ht0.ne' (by norm_num)]
   _ ≤ Real.log s.im - Real.log 3 + 3 / s.im := by
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 3 / s.im)
    linarith
 obtain ⟨h1, h2⟩ := vka hs.le hs1 ht
 have hc : ‖s‖ / (12 * N ^ 2) ≤ 0.75075 / s.im := by
  apply (div_le_div_iff₀ (by positivity) ht0).mpr
  have hh := mul_le_mul_of_nonneg_right h1 ht0.le
  nlinarith
 have hd : ‖s * (s + 1)‖ / (24 * N ^ 2) ≤ 0.3765 := by
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith
 have hcorr : (4 + 0.75075) / s.im ≤ 0.095015 := by
  apply (div_le_iff₀ ht0).mpr
  nlinarith
 have hγ : Real.eulerMascheroniConstant ≤ 0.578 := by
  linarith [vcT.veC.2]
 have hlog3 : 1.098 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
 have hz := vhO hs ht0 n
 change ‖riemannZeta s‖ ≤ Real.log N + Real.eulerMascheroniConstant +
  1 / s.im + ‖s‖ / (12 * N ^ 2) + ‖s * (s + 1)‖ / (24 * N ^ 2) at hz
 have he : 3 / s.im + 1 / s.im + 0.75075 / s.im = (4 + 0.75075) / s.im := by ring
 linarith
lemma vft {s : ℂ} (hs : s.re = 1) (ht : 50 ≤ s.im) :
  ‖riemannZeta s‖ ≤ Real.log s.im - 0.048 := by
 let δ : ℕ → ℝ := fun n => (1 / ((n : ℝ) + 1)) / 2
 have hδ : Tendsto δ atTop (𝓝 0) := by
  simpa only [zero_div, δ] using
   (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
 have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
 have hδle (n : ℕ) : δ n ≤ 1 / 2 := by
  have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
   (by have := Nat.cast_nonneg (α := ℝ) n; linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
  dsimp [δ]
  norm_num at hh
  simp only [one_div]
  linarith
 have hzseq : Tendsto (fun n : ℕ => s + (δ n : ℂ)) atTop (𝓝 s) := by
  simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hδ).const_add s
 have hsne : s ≠ 1 := by
  intro he
  have := congrArg Complex.im he
  simp at this
  linarith
 have hζlim := ((differentiableAt_riemannZeta hsne).continuousAt.tendsto.comp hzseq).norm
 apply le_of_tendsto hζlim
 filter_upwards with n
 have hh := vbE (s := s + (δ n : ℂ))
  (by simp [hs]; exact hδpos n) (by simp [hs]; linarith [hδle n]) (by simpa using ht)
 simpa using hh
lemma vbT {s : ℂ} (hs : 1 ≤ s.re) (ht : 50 ≤ s.im) :
  ‖riemannZeta s‖ ≤ Real.log s.im - 0.048 := by
 rcases eq_or_lt_of_le hs with he | hs'
 ·exact vft he.symm ht
 by_cases hs1 : s.re ≤ 3 / 2
 ·exact vbE hs' hs1 ht
 have hz := vjN (le_of_not_ge hs1)
 have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 27)
  (by linarith : (27 : ℝ) ≤ s.im)
 have he : Real.log (27 : ℝ) = 3 * Real.log 3 := by
  rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, Real.log_pow]
  norm_num
 rw [he] at hlog
 linarith [Real.log_three_gt_d9]
end vaa.vab.vaT
end
section
namespace vaa.vab.vaF
lemma vnL {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / 2 := by
 have h := Real.log_le_sub_one_of_pos (show 0 < t / 2 by positivity)
 rw [Real.log_div ht.ne' (by norm_num)] at h
 have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
 linarith
lemma vct {t : ℝ} (ht : 50 ≤ t) :
  Real.exp (5 / (2 * t ^ 2)) * (Real.log t - 6 / 125) < Real.log t := by
 have ht0 : 0 < t := by linarith
 have ht2 : 0 < t ^ 2 := by positivity
 have hl0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
 have hq : 5 / (2 * t ^ 2) * Real.log t < 6 / 125 := by
  have h := mul_le_mul_of_nonneg_left (vnL ht0)
   (by positivity : 0 ≤ 5 / (2 * t ^ 2))
  have he : 5 / (2 * t ^ 2) * (t / 2) = 5 / (4 * t) := by
   field_simp
   ring
  rw [he] at h
  have hb : 5 / (4 * t) < 6 / 125 := by
   rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
   linarith
  exact h.trans_lt hb
 have hexp := Real.add_one_le_exp (-(5 / (2 * t ^ 2)))
 have hprod := mul_le_mul_of_nonneg_right hexp hl0
 have hs : Real.log t - 6 / 125 <
   Real.exp (-(5 / (2 * t ^ 2))) * Real.log t := by
  nlinarith
 have hm := mul_lt_mul_of_pos_left hs (Real.exp_pos (5 / (2 * t ^ 2)))
 have he : Real.exp (5 / (2 * t ^ 2)) *
   (Real.exp (-(5 / (2 * t ^ 2))) * Real.log t) = Real.log t := by
  rw [← mul_assoc, ← Real.exp_add]
  simp
 rwa [he] at hm
end vaa.vab.vaF
end
section
open Complex Real Set Filter Metric
open scoped Topology
namespace vaa.vab.vgo
private lemma vjf {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
  Tendsto (fun t : ℝ => Real.exp (ε * (1 - t ^ 2)) * (C * t ^ 2))
   atTop (𝓝 0) := by
 have hp : Tendsto (fun t : ℝ => ε * t ^ 2) atTop atTop :=
  (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop hε
 have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hp).const_mul
  (C * Real.exp ε / ε)
 convert hh using 1
 ·funext t
  simp only [Function.comp_apply, pow_one]
  rw [show ε * (1 - t ^ 2) = ε + -(ε * t ^ 2) by ring, Real.exp_add]
  field_simp
 ·ring
lemma norm_le_one {f : ℂ → ℂ} {a : ℝ} (ha : 1 ≤ a)
  (hd : DiffContOnCl ℂ f (Ioo (0 : ℝ) 1 ×ℂ Ioi a))
  (hleft : ∀ z : ℂ, z.re = 0 → a ≤ z.im → ‖f z‖ ≤ 1)
  (hright : ∀ z : ℂ, z.re = 1 → a ≤ z.im → ‖f z‖ ≤ 1)
  (hbottom : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → z.im = a → ‖f z‖ ≤ 1)
  (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
   0 ≤ z.re → z.re ≤ 1 → a ≤ z.im → ‖f z‖ ≤ C * z.im ^ 2)
  {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) (hza : a ≤ z.im) :
  ‖f z‖ ≤ 1 := by
 obtain ⟨C, hC, hgrowth⟩ := hgrowth
 suffices h : ∀ᶠ ε : ℝ in 𝓝[>] 0,
   ‖Complex.exp ((ε : ℂ) * z ^ 2) * f z‖ ≤ 1 by
  apply le_of_tendsto _ h
  have hc : Continuous fun ε : ℝ => ‖Complex.exp ((ε : ℂ) * z ^ 2) * f z‖ := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
 filter_upwards [self_mem_nhdsWithin] with ε hε
 have hε0 : 0 < ε := hε
 let g : ℂ → ℂ := fun w => Complex.exp ((ε : ℂ) * w ^ 2) * f w
 have he (w : ℂ) : ‖g w‖ =
   Real.exp (ε * (w.re ^ 2 - w.im ^ 2)) * ‖f w‖ := by
  simp only [g, norm_mul, Complex.norm_exp]
  congr 2
  simp [pow_two]
 obtain ⟨R, hRz, hRa, hR⟩ : ∃ R : ℝ, z.im < R ∧ a < R ∧
   Real.exp (ε * (1 - R ^ 2)) * (C * R ^ 2) ≤ 1 := by
  have hevent := (vjf hε0 C).eventually
   (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  exact ((eventually_gt_atTop z.im).and
   ((eventually_gt_atTop a).and hevent)).exists
 have hgd : DiffContOnCl ℂ g (Ioo (0 : ℝ) 1 ×ℂ Ioo a R) := by
  have hgexp : Differentiable ℂ (fun w : ℂ => Complex.exp ((ε : ℂ) * w ^ 2)) :=
   ((differentiable_id.pow 2).const_mul _).cexp
  simpa only [smul_eq_mul] using (hgexp.diffContOnCl.smul hd).mono
   (fun w (hw : w ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo a R) => (⟨hw.1, hw.2.1⟩ : w ∈ Ioo (0 : ℝ) 1 ×ℂ Ioi a))
 have hweight (w : ℂ) (hw0 : 0 ≤ w.re) (hw1 : w.re ≤ 1) (hwa : a ≤ w.im) :
   Real.exp (ε * (w.re ^ 2 - w.im ^ 2)) ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  apply mul_nonpos_of_nonneg_of_nonpos hε0.le
  have hr2 : w.re ^ 2 ≤ 1 := pow_le_one₀ hw0 hw1
  nlinarith
 apply Complex.norm_le_of_forall_mem_frontier_norm_le
  ((isBounded_Ioo (0 : ℝ) 1).reProdIm (isBounded_Ioo a R)) hgd
 ·intro w hw
  rw [frontier_reProdIm, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1),
   closure_Ioo hRa.ne, frontier_Ioo (by norm_num : (0 : ℝ) < 1),
   frontier_Ioo hRa] at hw
  simp only [mem_union, mem_reProdIm, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with ⟨⟨hw0, hw1⟩, hwa | hwR⟩ | ⟨hw0 | hw1, ⟨hwa, _⟩⟩
  ·rw [he]
   exact mul_le_one₀ (hweight w hw0 hw1 hwa.ge) (norm_nonneg _)
    (hbottom w hw0 hw1 hwa)
  ·rw [he, hwR]
   have hr2 : w.re ^ 2 ≤ 1 := pow_le_one₀ hw0 hw1
   calc
    _ ≤ Real.exp (ε * (1 - R ^ 2)) * (C * R ^ 2) := by
     apply mul_le_mul
     ·exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hε0.le)
     ·simpa [hwR] using hgrowth w hw0 hw1 (by linarith)
     ·exact norm_nonneg _
     ·positivity
    _ ≤ 1 := hR
  ·rw [he]
   exact mul_le_one₀ (hweight w hw0.ge (by linarith) hwa) (norm_nonneg _)
    (hleft w hw0 hwa)
  ·rw [he]
   exact mul_le_one₀ (hweight w (by linarith) hw1.le hwa) (norm_nonneg _)
    (hright w hw1 hwa)
 ·rw [closure_reProdIm, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), closure_Ioo hRa.ne]
  exact ⟨⟨hz0, hz1⟩, ⟨hza, hRz.le⟩⟩
end vaa.vab.vgo
end
section
open Complex Real MeasureTheory Set
open scoped Topology
namespace vaa.vab.vdx
noncomputable def exponent (s : ℂ) : ℂ :=
 (s - 1) / 2 * Complex.log (-s * I / (2 * Real.pi)) - s / 2
noncomputable def vaG (s : ℂ) : ℂ :=
 riemannZeta s * Complex.exp (exponent s) / Complex.log (-s * I)
lemma vhB {z : ℂ} (hz : 0 < z.re) :
  z.arg = Real.arctan (z.im / z.re) := by
 rw [← Complex.tan_arg]
 exact (Real.arctan_tan
  (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz))
  (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz))).symm
lemma vjP {x : ℝ} (hx : 0 ≤ x) :
  x - x ^ 3 / 3 ≤ Real.arctan x := by
 have hf : Continuous (fun u : ℝ => 1 - u ^ 2) := by fun_prop
 have hg : Continuous (fun u : ℝ => 1 / (1 + u ^ 2)) := by
  have h1 : ∀ u : ℝ, 1 + u ^ 2 ≠ 0 := fun u => by positivity
  have h2 : Continuous (fun u : ℝ => 1 + u ^ 2) := by fun_prop
  exact Continuous.div (f := fun _ : ℝ => (1 : ℝ)) (g := fun u : ℝ => 1 + u ^ 2)
   continuous_const h2 h1
 have hi := intervalIntegral.integral_mono_on (μ := volume) hx
  (hf.intervalIntegrable 0 x) (hg.intervalIntegrable 0 x)
  (fun u _ => by
   apply (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2)).mpr
   nlinarith [sq_nonneg (u ^ 2)])
 rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
  ((show Continuous (fun u : ℝ => u ^ 2) by fun_prop).intervalIntegrable _ _),
  intervalIntegral.integral_const, integral_pow, integral_one_div_one_add_sq] at hi
 norm_num at hi ⊢
 exact hi
noncomputable def vay (σ t : ℝ) : ℝ :=
 (σ - 1) / 4 * Real.log (1 + (σ / t) ^ 2) +
  t / 2 * Real.arctan (σ / t) - σ / 2
lemma vgx {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
  (ht : 0 < t) : vay σ t ≤ 0 := by
 have hlog : 0 ≤ Real.log (1 + (σ / t) ^ 2) :=
  Real.log_nonneg (by nlinarith [sq_nonneg (σ / t)])
 have ha := Real.arctan_le_self (div_nonneg hσ0 ht.le)
 have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ t / 2 by positivity)
 have he : t / 2 * (σ / t) = σ / 2 := by field_simp
 rw [he] at hm
 unfold vay
 have hn : (σ - 1) / 4 * Real.log (1 + (σ / t) ^ 2) ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog
 linarith
lemma vhe {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
  (ht : 0 < t) : -(1 / t ^ 2) ≤ vay σ t := by
 have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
 have hu : 0 ≤ σ / t := div_nonneg hσ0 ht.le
 have hl : Real.log (1 + (σ / t) ^ 2) ≤ (σ / t) ^ 2 := by
  simpa [-Complex.ofReal_arctan] using Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (σ / t) ^ 2)
 have ha := vjP hu
 have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ t / 2 by positivity)
 have hml := mul_le_mul_of_nonpos_left hl (show (σ - 1) / 4 ≤ 0 by linarith)
 have hs2 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ0 hσ1
 have hs3 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ0 hσ1
 have he : (σ - 1) / 4 * (σ / t) ^ 2 +
   t / 2 * (σ / t - (σ / t) ^ 3 / 3) - σ / 2 =
   (σ ^ 3 / 12 - σ ^ 2 / 4) / t ^ 2 := by
  field_simp
  ring
 have hlo : (σ ^ 3 / 12 - σ ^ 2 / 4) / t ^ 2 ≤ vay σ t := by
  rw [← he]
  unfold vay
  linarith
 refine le_trans ?_ hlo
 rw [← neg_div, div_le_div_iff_of_pos_right ht2]
 nlinarith [pow_nonneg hσ0 3]
noncomputable def vbI (σ t : ℝ) : ℝ :=
 Real.sqrt ((Real.log t + Real.log (1 + (σ / t) ^ 2) / 2) ^ 2 +
  (Real.arctan (σ / t)) ^ 2)
noncomputable def correction (σ t : ℝ) : ℝ :=
 Real.exp (vay σ t) * Real.log t / vbI σ t
lemma vdF {σ t : ℝ} (ht : 1 ≤ t) :
  Real.log t ≤ vbI σ t := by
 have ht0 : 0 < t := by linarith
 have hL : 0 ≤ Real.log t := Real.log_nonneg ht
 have hl : 0 ≤ Real.log (1 + (σ / t) ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg (σ / t)])
 unfold vbI
 apply (Real.le_sqrt (by positivity) (by positivity)).mpr
 nlinarith [sq_nonneg (Real.arctan (σ / t))]
lemma vkq {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
  (ht : 1 < t) : correction σ t ≤ 1 := by
 have hL : 0 < Real.log t := Real.log_pos ht
 have hD := vdF (σ := σ) ht.le
 have he : Real.exp (vay σ t) ≤ 1 :=
  Real.exp_le_one_iff.mpr (vgx hσ0 hσ1 (by linarith))
 unfold correction
 apply (div_le_one (hL.trans_le hD)).mpr
 exact (mul_le_of_le_one_left hL.le he).trans hD
lemma vcl {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
 have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) ht
 linarith [Real.log_three_gt_d9]
lemma vkN {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
  (ht : 3 ≤ t) : vbI σ t ≤ Real.log t + 1 / t ^ 2 := by
 have ht0 : 0 < t := by linarith
 have hL := vcl ht
 have hd : 0 ≤ 1 / t ^ 2 := by positivity
 have hu2 : (σ / t) ^ 2 ≤ 1 / t ^ 2 := by
  rw [div_pow]
  exact div_le_div_of_nonneg_right (pow_le_one₀ hσ0 hσ1) (sq_nonneg t)
 have hl0 : 0 ≤ Real.log (1 + (σ / t) ^ 2) :=
  Real.log_nonneg (by nlinarith [sq_nonneg (σ / t)])
 have hl1 : Real.log (1 + (σ / t) ^ 2) ≤ 1 / t ^ 2 := by
  have h := Real.log_le_sub_one_of_pos
   (by positivity : (0 : ℝ) < 1 + (σ / t) ^ 2)
  linarith
 have ha0 : 0 ≤ Real.arctan (σ / t) := Real.arctan_nonneg.mpr (by positivity)
 have ha1 : Real.arctan (σ / t) ≤ 1 / t :=
  (Real.arctan_le_self (by positivity)).trans
   (div_le_div_of_nonneg_right hσ1 ht0.le)
 have ha2 : Real.arctan (σ / t) ^ 2 ≤ 1 / t ^ 2 := by
  have hsq : Real.arctan (σ / t) ^ 2 ≤ (1 / t) ^ 2 := by nlinarith
  simpa [-Complex.ofReal_arctan, div_pow] using hsq
 have hlsq : (Real.log t + Real.log (1 + (σ / t) ^ 2) / 2) ^ 2 ≤
   (Real.log t + (1 / t ^ 2) / 2) ^ 2 := by gcongr
 unfold vbI
 apply Real.sqrt_le_iff.mpr
 constructor
 ·linarith
 ·have hm := mul_nonneg (sub_nonneg.mpr hL) hd
  nlinarith
lemma vkS {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
  (ht : 3 ≤ t) : 1 - 4 / t ^ 2 ≤ correction σ t := by
 have ht0 : 0 < t := by linarith
 have hL := vcl ht
 have hD := vdF (σ := σ) (by linarith : 1 ≤ t)
 have hDpos : 0 < vbI σ t := by linarith
 have hd : 0 ≤ 1 / t ^ 2 := by positivity
 have hdsmall : 1 / t ^ 2 ≤ 1 / 9 := by
  apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 9)
  nlinarith
 have hcoef : 0 ≤ 1 - 4 / t ^ 2 := by
  rw [show 4 / t ^ 2 = 4 * (1 / t ^ 2) by ring]
  linarith
 have hDupper : vbI σ t ≤ Real.log t * (1 + 1 / t ^ 2) := by
  refine (vkN hσ0 hσ1 ht).trans ?_
  have hm := mul_nonneg (sub_nonneg.mpr hL) hd
  nlinarith
 have he : 1 - 1 / t ^ 2 ≤ Real.exp (vay σ t) := by
  have he0 := vhe hσ0 hσ1 ht0
  have he1 := Real.add_one_le_exp (vay σ t)
  linarith
 unfold correction
 apply (le_div_iff₀ hDpos).mpr
 calc
  _ ≤ (1 - 4 / t ^ 2) * (Real.log t * (1 + 1 / t ^ 2)) :=
   mul_le_mul_of_nonneg_left hDupper hcoef
  _ ≤ (1 - 1 / t ^ 2) * Real.log t := by
   have h1 := mul_nonneg (show 0 ≤ Real.log t by linarith) hd
   have h2 := mul_nonneg (show 0 ≤ Real.log t by linarith) (sq_nonneg (1 / t ^ 2))
   linear_combination 2 * h1 + 4 * h2
  _ ≤ Real.exp (vay σ t) * Real.log t :=
   mul_le_mul_of_nonneg_right he (by linarith)
lemma vjr {σ t : ℝ} (ht : 0 < t) :
  Real.log ‖(t : ℂ) - σ * I‖ =
   Real.log t + Real.log (1 + (σ / t) ^ 2) / 2 := by
 have hq : 0 < 1 + (σ / t) ^ 2 := by positivity
 have hn : ‖(t : ℂ) - σ * I‖ = t * Real.sqrt (1 + (σ / t) ^ 2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hq.le, Complex.sq_norm, Complex.normSq_apply]
  simp [-Complex.ofReal_arctan]
  field_simp
 rw [hn, Real.log_mul ht.ne' (Real.sqrt_pos.mpr hq).ne', Real.log_sqrt hq.le]
lemma viq {σ t : ℝ} (ht : 0 < t) :
  Complex.log ((t : ℂ) - σ * I) =
   ((Real.log t + Real.log (1 + (σ / t) ^ 2) / 2 : ℝ) : ℂ) -
    (Real.arctan (σ / t) : ℂ) * I := by
 apply Complex.ext
 ·simpa [-Complex.ofReal_arctan, Complex.log_re] using vjr (σ := σ) ht
 ·rw [Complex.log_im, vhB (by simpa [-Complex.ofReal_arctan] using ht)]
  simp [-Complex.ofReal_arctan, neg_div, Real.arctan_neg]
lemma vjw {σ t : ℝ} (ht : 0 < t) :
  ‖Complex.log ((t : ℂ) - σ * I)‖ = vbI σ t := by
 rw [viq ht, Complex.norm_def]
 simp [-Complex.ofReal_arctan, vbI, Complex.normSq_apply, pow_two]
lemma vgN {s : ℂ} (hs : 1 < s.im) :
  AnalyticAt ℂ vaG s := by
 have ht : 0 < s.im := by linarith
 have hp : s ≠ 1 := by
  intro he
  have hh := congrArg Complex.im he
  simp [-Complex.ofReal_arctan] at hh
  linarith
 have hw : -s * I ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  simpa [-Complex.ofReal_arctan] using ht
 have hw' : -s * I / (2 * Real.pi) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
   Complex.div_ofReal_re]
  simpa [-Complex.ofReal_arctan] using div_pos ht (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
 have hnorm : 1 < ‖-s * I‖ := by
  have h := Complex.re_le_norm (-s * I)
  have hr : (-s * I).re = s.im := by simp [-Complex.ofReal_arctan]
  rw [hr] at h
  linarith
 have hn : Complex.log (-s * I) ≠ 0 := by
  intro he
  have h := congrArg Complex.re he
  rw [Complex.log_re, Complex.zero_re] at h
  have hp := Real.log_pos hnorm
  linarith
 have hd : AnalyticAt ℂ (fun z : ℂ => Complex.log (-z * I)) s :=
  (analyticAt_id.neg.mul analyticAt_const).clog hw
 have hc : AnalyticAt ℂ (fun z : ℂ => Complex.log (-z * I / (2 * Real.pi))) s :=
  ((analyticAt_id.neg.mul analyticAt_const).div_const).clog hw'
 have he : AnalyticAt ℂ exponent s := by
  unfold exponent
  exact (((analyticAt_id.sub analyticAt_const).div_const).mul hc).sub
   analyticAt_id.div_const
 have hz : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simpa [-Complex.ofReal_arctan] using hp)
 exact (hz.mul he.cexp).div hd hn
lemma vif {σ t : ℝ} (ht : 0 < t) :
  (exponent ((σ : ℂ) + t * I)).re =
   (σ - 1) / 2 * Real.log (t / (2 * Real.pi)) + vay σ t := by
 have hp : 0 < 2 * Real.pi := by positivity
 have hw : (t : ℂ) - σ * I ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp [-Complex.ofReal_arctan] at hh
  exact ht.ne' hh
 have hrot : -((σ : ℂ) + t * I) * I = (t : ℂ) - σ * I := by
  ring_nf
  simp [-Complex.ofReal_arctan]
 have hdiv : ((t : ℂ) - σ * I) / (2 * Real.pi) =
   ((t : ℂ) - σ * I) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl
 have hl : Complex.log (((t : ℂ) - σ * I) / (2 * Real.pi)) =
   -(Real.log (2 * Real.pi) : ℂ) +
   ((Real.log t + Real.log (1 + (σ / t) ^ 2) / 2 : ℝ) : ℂ) -
    (Real.arctan (σ / t) : ℂ) * I := by
  rw [hdiv, Complex.log_mul_ofReal _ (inv_pos.mpr hp) _ hw,
   Real.log_inv, viq ht]
  push_cast
  ring
 unfold exponent
 rw [hrot, hl, Real.log_div ht.ne' hp.ne']
 simp [-Complex.ofReal_arctan, vay, Complex.mul_re, Complex.mul_im, div_ofNat_re, div_ofNat_im]
 ring
lemma vcj {σ t : ℝ} (ht : 1 < t) :
  ‖vaG ((σ : ℂ) + t * I)‖ =
   (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
    ‖riemannZeta ((σ : ℂ) + t * I)‖ / Real.log t * correction σ t := by
 have ht0 : 0 < t := by linarith
 have hp : 0 < t / (2 * Real.pi) := by positivity
 have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
 have hD : vbI σ t ≠ 0 := ne_of_gt
  ((Real.log_pos ht).trans_le (vdF ht.le))
 have hrot : -((σ : ℂ) + t * I) * I = (t : ℂ) - σ * I := by
  ring_nf
  simp [-Complex.ofReal_arctan]
 rw [vaG, norm_div, norm_mul, Complex.norm_exp,
  vif ht0, Real.exp_add, hrot, vjw ht0]
 rw [Real.rpow_def_of_pos hp]
 unfold correction
 field_simp
lemma veO {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
  (ht : 3 ≤ t) (hφ : ‖vaG ((σ : ℂ) + t * I)‖ ≤ 1) :
  ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤
   t ^ 2 / (t ^ 2 - 4) * (t / (2 * Real.pi)) ^ ((1 - σ) / 2) * Real.log t := by
 have ht0 : 0 < t := by linarith
 have ht2 : 0 < t ^ 2 - 4 := by nlinarith
 have hp : 0 < t / (2 * Real.pi) := by positivity
 have hL : 0 < Real.log t := Real.log_pos (by linarith)
 have hA : 0 < (t / (2 * Real.pi)) ^ ((σ - 1) / 2) := Real.rpow_pos_of_pos hp _
 have hq0 : 0 < 1 - 4 / t ^ 2 := by
  apply sub_pos.mpr
  apply (div_lt_one (sq_pos_of_pos ht0)).mpr
  nlinarith
 have hq := vkS hσ0 hσ1 ht
 rw [vcj (by linarith : 1 < t)] at hφ
 have hprod : (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
   ‖riemannZeta ((σ : ℂ) + t * I)‖ / Real.log t * (1 - 4 / t ^ 2) ≤ 1 :=
  (mul_le_mul_of_nonneg_left hq (by positivity)).trans hφ
 have hab : (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
   (t / (2 * Real.pi)) ^ ((1 - σ) / 2) = 1 := by
  rw [← Real.rpow_add hp, show (σ - 1) / 2 + (1 - σ) / 2 = 0 by ring,
   Real.rpow_zero]
 have htarget : (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
   (t ^ 2 / (t ^ 2 - 4) * (t / (2 * Real.pi)) ^ ((1 - σ) / 2) * Real.log t) /
    Real.log t * (1 - 4 / t ^ 2) = 1 := by
  have he : 1 - 4 / t ^ 2 = (t ^ 2 - 4) / t ^ 2 := by field_simp
  rw [he]
  field_simp
  nlinarith [hab]
 have hm : 0 < (t / (2 * Real.pi)) ^ ((σ - 1) / 2) / Real.log t *
   (1 - 4 / t ^ 2) := by positivity
 apply (mul_le_mul_iff_right₀ hm).mp
 convert hprod.trans_eq htarget.symm using 1 <;> (try ring)
 all_goals try rfl
end vaa.vab.vdx
end
section
open Complex Real Finset
namespace vaa.vab.vaD
open vaa.vcP.vkl
def vkn : ℕ → ℕ
 | 0 => 0
 | n + 1 => if n = 0 then 0 else vkn n + vjS n
def vkm : ℕ → ℕ
 | 0 => 0
 | n + 1 => if n = 0 then 0 else vkm n + vir n
lemma viZ (n : ℕ) (hn : 1 ≤ n) :
  (vkn n : ℝ) ≤ 10 ^ 30 * Real.log n ∧
   10 ^ 30 * Real.log n ≤ (vkm n : ℝ) := by
 induction n with
 | zero => omega
 | succ n ih =>
  by_cases hn0 : n = 0
  ·subst n
   simp [vkn, vkm]
  ·have hn1 : 1 ≤ n := by omega
   obtain ⟨hl, hu⟩ := ih hn1
   obtain ⟨hil, hiu⟩ := vkL hn1
   have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
   have hlog : Real.log (n + 1 : ℕ) = Real.log n + Real.log (1 + (n : ℝ)⁻¹) := by
    rw [← Real.log_mul hnR.ne' (by positivity)]
    congr 1
    push_cast
    field_simp
   simp only [Nat.cast_add, Nat.cast_one] at hlog
   simp only [vkn, vkm, if_neg hn0, Nat.cast_add, Nat.cast_one]
   rw [hlog]
   constructor <;> linarith
def piLo : ℚ := 314159265358979323846 / 10 ^ 20
def piHi : ℚ := 314159265358979323847 / 10 ^ 20
def viO (n m : ℕ) (q : ℚ) : Bool := decide
 (-(1 / 100000 : ℚ) ≤ 50 * (vkn n : ℚ) / 10 ^ 30 - q - m * piHi / 2 ∧
  50 * (vkm n : ℚ) / 10 ^ 30 - q - m * piLo / 2 ≤ 1 / 100000)
lemma vll {n m : ℕ} {q : ℚ} (hn : 1 ≤ n)
  (hc : viO n m q = true) :
  |50 * Real.log n - ((q : ℝ) + m * Real.pi / 2)| ≤ 1 / 100000 := by
 have hc' : -(1 / 100000 : ℚ) ≤ 50 * (vkn n : ℚ) / 10 ^ 30 - q - m * piHi / 2 ∧
   50 * (vkm n : ℚ) / 10 ^ 30 - q - m * piLo / 2 ≤ 1 / 100000 :=
  of_decide_eq_true hc
 have hlo := Rat.cast_mono (K := ℝ) hc'.1
 have hhi := Rat.cast_mono (K := ℝ) hc'.2
 push_cast at hlo hhi
 obtain ⟨hl, hu⟩ := viZ n hn
 have hpiL : (piLo : ℝ) ≤ Real.pi := by
  norm_num [piLo]
  linarith [Real.pi_gt_d20]
 have hpiU : Real.pi ≤ (piHi : ℝ) := by
  norm_num [piHi]
  linarith [Real.pi_lt_d20]
 have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
 have hml := mul_le_mul_of_nonneg_left hpiL hm0
 have hmu := mul_le_mul_of_nonneg_left hpiU hm0
 rw [abs_le]
 constructor <;> linarith
noncomputable def taylor (x : ℝ) : ℂ :=
 ∑ k ∈ Finset.range 8, ((x : ℂ) * I) ^ k / k.factorial
def cosPoly (x : ℚ) : ℚ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720
def sinPoly (x : ℚ) : ℚ := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040
lemma vop (q : ℚ) :
  taylor (q : ℝ) = (cosPoly q : ℂ) + (sinPoly q : ℂ) * I := by
 unfold taylor cosPoly sinPoly
 simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
 push_cast
 ring_nf
 simp
 ring
lemma vkX {x : ℝ} (hx : |x| ≤ 1) :
  ‖Complex.exp ((x : ℂ) * I) - taylor x‖ ≤ 1 / 30000 := by
 have hnorm : ‖(x : ℂ) * I‖ ≤ 1 := by simpa using hx
 have h := Complex.exp_bound hnorm (by norm_num : (0 : ℕ) < 8)
 have hp : |x| ^ 8 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
 norm_num [Nat.factorial] at h
 unfold taylor
 nlinarith
def vdg (q : ℚ) (m : ℕ) : ℚ :=
 if m % 4 = 0 then cosPoly q else if m % 4 = 1 then -sinPoly q
 else if m % 4 = 2 then -cosPoly q else sinPoly q
def vdh (q : ℚ) (m : ℕ) : ℚ :=
 if m % 4 = 0 then sinPoly q else if m % 4 = 1 then cosPoly q
 else if m % 4 = 2 then -sinPoly q else -cosPoly q
lemma vkO (q : ℚ) (m : ℕ) :
  taylor (q : ℝ) * I ^ m = (vdg q m : ℂ) + (vdh q m : ℂ) * I := by
 rw [vop, Complex.I_pow_eq_pow_mod]
 have hm : m % 4 < 4 := Nat.mod_lt m (by decide)
 interval_cases h : m % 4 <;> simp [vdg, vdh, h] <;> ring_nf <;> simp <;> ring
lemma vjd {q : ℚ} (hq : |(q : ℝ)| ≤ 1) (m : ℕ) :
  ‖Complex.exp (((q : ℝ) + m * Real.pi / 2 : ℝ) * I) -
   ((vdg q m : ℂ) + (vdh q m : ℂ) * I)‖ ≤ 1 / 30000 := by
 rw [← vkO]
 have he : Complex.exp (((q : ℝ) + m * Real.pi / 2 : ℝ) * I) =
   Complex.exp ((q : ℂ) * I) * I ^ m := by
  push_cast
  rw [show ((q : ℂ) + m * Real.pi / 2) * I =
   (q : ℂ) * I + (m : ℂ) * (Real.pi / 2 * I) by ring,
   Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
 rw [he, ← sub_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
 exact vkX hq
lemma vnG {n m : ℕ} {q : ℚ} (hn : 1 ≤ n)
  (hc : viO n m q = true) (hq : |(q : ℝ)| ≤ 1) :
  |Real.cos (50 * Real.log n) - (vdg q m : ℝ)| ≤ 1 / 10000 ∧
   |Real.sin (50 * Real.log n) - (vdh q m : ℝ)| ≤ 1 / 10000 := by
 have ha := vll hn hc
 have ht := vjd hq m
 have hr := (Complex.abs_re_le_norm _).trans ht
 have hi := (Complex.abs_im_le_norm _).trans ht
 simp only [Complex.sub_re, Complex.add_re, Complex.mul_I_re, Complex.ratCast_re,
  Complex.ratCast_im, neg_zero, add_zero, Complex.exp_ofReal_mul_I_re] at hr
 simp only [Complex.sub_im, Complex.add_im, Complex.mul_I_im, Complex.ratCast_re,
  Complex.ratCast_im, zero_add, Complex.exp_ofReal_mul_I_im] at hi
 have hcr := (Real.abs_cos_sub_cos_le (50 * Real.log n)
  ((q : ℝ) + m * Real.pi / 2)).trans ha
 have hsi := (Real.abs_sin_sub_sin_le (50 * Real.log n)
  ((q : ℝ) + m * Real.pi / 2)).trans ha
 constructor
 ·have h := abs_add_le (Real.cos (50 * Real.log n) -
   Real.cos ((q : ℝ) + m * Real.pi / 2))
   (Real.cos ((q : ℝ) + m * Real.pi / 2) - (vdg q m : ℝ))
  rw [sub_add_sub_cancel] at h
  linarith
 ·have h := abs_add_le (Real.sin (50 * Real.log n) -
   Real.sin ((q : ℝ) + m * Real.pi / 2))
   (Real.sin ((q : ℝ) + m * Real.pi / 2) - (vdh q m : ℝ))
  rw [sub_add_sub_cancel] at h
  linarith
end vaa.vab.vaD
end
section
namespace vaa.vab.vaD
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def vaQ : ℕ → ℕ
 | 1 => 0
 | 2 => 22
 | 3 => 35
 | 4 => 44
 | 5 => 51
 | 6 => 57
 | 7 => 62
 | 8 => 66
 | 9 => 70
 | 10 => 73
 | 11 => 76
 | 12 => 79
 | 13 => 82
 | 14 => 84
 | 15 => 86
 | 16 => 88
 | 17 => 90
 | 18 => 92
 | 19 => 94
 | 20 => 95
 | _ => 0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def vaI : ℕ → ℚ
 | 1 => 0
 | 2 => (312 / 3125)
 | 3 => (-47257 / 1000000)
 | 4 => (624 / 3125)
 | 5 => (361283 / 1000000)
 | 6 => (52583 / 1000000)
 | 7 => (-18773 / 200000)
 | 8 => (936 / 3125)
 | 9 => (-47257 / 500000)
 | 10 => (461123 / 1000000)
 | 11 => (514243 / 1000000)
 | 12 => (152423 / 1000000)
 | 13 => (-557831 / 1000000)
 | 14 => (239 / 40000)
 | 15 => (157013 / 500000)
 | 16 => (399359 / 1000000)
 | 17 => (144499 / 500000)
 | 18 => (2663 / 500000)
 | 19 => (-216453 / 500000)
 | 20 => (560963 / 1000000)
 | _ => 0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def vci : ℕ → ℕ
 | 1 => 1000000
 | 2 => 707107
 | 3 => 577351
 | 4 => 500000
 | 5 => 447214
 | 6 => 408249
 | 7 => 377965
 | 8 => 353554
 | 9 => 333334
 | 10 => 316228
 | 11 => 301512
 | 12 => 288676
 | 13 => 277351
 | 14 => 267262
 | 15 => 258199
 | 16 => 250000
 | 17 => 242536
 | 18 => 235703
 | 19 => 229416
 | 20 => 223607
 | _ => 0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def viJ (n : ℕ) : Bool :=
 viO n (vaQ n) (vaI n) &&
  decide (|vaI n| ≤ 1 ∧ 10 ^ 12 ≤ (vci n) ^ 2 * n)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma vkR : (List.range' 1 20).all viJ = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def vcS (n : ℕ) : ℚ := 1 / n
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def vcm (n : ℕ) : ℚ := (vci n : ℚ) / 10 ^ 6
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def vjO (n : ℕ) : ℚ := min
 (vcS n * (vdg (vaI n) (vaQ n) - 1 / 10000))
 (vcm n * (vdg (vaI n) (vaQ n) - 1 / 10000))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def vkd (n : ℕ) : ℚ := max
 (vcS n * (vdg (vaI n) (vaQ n) + 1 / 10000))
 (vcm n * (vdg (vaI n) (vaQ n) + 1 / 10000))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def vjJ (n : ℕ) : ℚ := min
 (vcS n * (vdh (vaI n) (vaQ n) - 1 / 10000))
 (vcm n * (vdh (vaI n) (vaQ n) - 1 / 10000))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def vjQ (n : ℕ) : ℚ := max
 (vcS n * (vdh (vaI n) (vaQ n) + 1 / 10000))
 (vcm n * (vdh (vaI n) (vaQ n) + 1 / 10000))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def weight (n : ℕ) : ℚ := if n = 20 then 1 / 2 else 1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma vcq :
  -(127 / 100 : ℚ) ≤ ∑ n ∈ Finset.Icc 1 20, weight n * vjO n ∧
  (∑ n ∈ Finset.Icc 1 20, weight n * vkd n) ≤ 159 / 100 ∧
  -(125 / 100 : ℚ) ≤ ∑ n ∈ Finset.Icc 1 20, weight n * vjJ n ∧
  (∑ n ∈ Finset.Icc 1 20, weight n * vjQ n) ≤ 125 / 100 := by decide +kernel
end vaa.vab.vaD
end
section
open Complex Real Finset
namespace vaa.vab.vaD
lemma vkK {n : ℕ} (hn : n ∈ Finset.Icc 1 20) : viJ n = true := by
 obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
 have hm : n ∈ List.range' 1 20 := by
  rw [List.mem_range']
  exact ⟨n - 1, by omega, by omega⟩
 exact List.all_eq_true.mp vkR n hm
lemma vhd {n : ℕ} (hn : n ∈ Finset.Icc 1 20)
  {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
  (vcS n : ℝ) ≤ (n : ℝ) ^ (-σ) ∧
   (n : ℝ) ^ (-σ) ≤ (vcm n : ℝ) := by
 have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
 have hn0 : 0 < n := by omega
 have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
 have hc := vkK hn
 simp only [viJ, Bool.and_eq_true, decide_eq_true_eq] at hc
 have hc' := hc.2
 have hu := vbg.vex (n := n) (p := 1) (k := 2)
  (D := 10 ^ 6) (b := vci n) hn0 (by norm_num) (by norm_num)
  (by norm_num; exact hc'.2)
 constructor
 ·have hh := Real.rpow_le_rpow_of_exponent_le hnR (show (-1 : ℝ) ≤ -σ by linarith)
  simpa [vcS, Real.rpow_neg_one, one_div] using hh
 ·have hh := Real.rpow_le_rpow_of_exponent_le hnR (show -σ ≤ -(1 / 2 : ℝ) by linarith)
  apply hh.trans
  norm_num [vcm] at hu ⊢
  exact hu
lemma vdy {A B C D x y : ℝ}
  (hx0 : 0 ≤ x) (hxl : A ≤ x) (hxu : x ≤ B) (hyl : C ≤ y) (hyu : y ≤ D) :
  min (A * C) (B * C) ≤ x * y ∧ x * y ≤ max (A * D) (B * D) := by
 constructor
 ·apply le_trans _ (mul_le_mul_of_nonneg_left hyl hx0)
  by_cases hC : 0 ≤ C
  ·exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hxl hC)
  ·exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hxu (le_of_not_ge hC))
 ·apply le_trans (mul_le_mul_of_nonneg_left hyu hx0)
  by_cases hD : 0 ≤ D
  ·exact (mul_le_mul_of_nonneg_right hxu hD).trans (le_max_right _ _)
  ·exact (mul_le_mul_of_nonpos_right hxl (le_of_not_ge hD)).trans (le_max_left _ _)
lemma vkQ {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
  ((n : ℂ) ^ (-((σ : ℂ) + 50 * I))).re =
   (n : ℝ) ^ (-σ) * Real.cos (50 * Real.log n) ∧
  ((n : ℂ) ^ (-((σ : ℂ) + 50 * I))).im =
   -((n : ℝ) ^ (-σ) * Real.sin (50 * Real.log n)) := by
 have hn0 : 0 < n := by omega
 have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
 have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
 have hl : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
  simpa using (Complex.ofReal_log hnR.le).symm
 have he : Complex.log (n : ℂ) * (-((σ : ℂ) + 50 * I)) =
   ((-σ * Real.log n : ℝ) : ℂ) + ((-(50 * Real.log n) : ℝ) : ℂ) * I := by
  rw [hl]
  push_cast
  ring
 have hp : (n : ℂ) ^ (-((σ : ℂ) + 50 * I)) =
   Complex.exp (((-σ * Real.log n : ℝ) : ℂ) + ((-(50 * Real.log n) : ℝ) : ℂ) * I) := by
  rw [Complex.cpow_def_of_ne_zero hnC, he]
 have hlr : (Complex.log (n : ℂ)).re = Real.log n := by rw [hl]; rfl
 have hli : (Complex.log (n : ℂ)).im = 0 := by rw [hl]; rfl
 constructor <;> rw [hp] <;>
  simp [Complex.exp_re, Complex.exp_im, Real.rpow_def_of_pos hnR, hlr, hli, mul_comm]
lemma vdu {n : ℕ} (hn : n ∈ Finset.Icc 1 20)
  {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
  (vjO n : ℝ) ≤ ((n : ℂ) ^ (-((σ : ℂ) + 50 * I))).re ∧
   ((n : ℂ) ^ (-((σ : ℂ) + 50 * I))).re ≤ (vkd n : ℝ) ∧
  (vjJ n : ℝ) ≤ -((n : ℂ) ^ (-((σ : ℂ) + 50 * I))).im ∧
   -((n : ℂ) ^ (-((σ : ℂ) + 50 * I))).im ≤ (vjQ n : ℝ) := by
 have hn1 := (Finset.mem_Icc.mp hn).1
 have hc := vkK hn
 simp only [viJ, Bool.and_eq_true, decide_eq_true_eq] at hc
 have hq : |(vaI n : ℝ)| ≤ 1 := by
  exact_mod_cast hc.2.1
 obtain ⟨hcos, hsin⟩ := vnG hn1 hc.1 hq
 rw [abs_le] at hcos hsin
 obtain ⟨ha, hb⟩ := vhd hn hσ0 hσ1
 have hnn := Real.rpow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (-σ)
 have hR := vdy hnn ha hb
  (show (vdg (vaI n) (vaQ n) : ℝ) - 1 / 10000 ≤
   Real.cos (50 * Real.log n) by linarith)
  (show Real.cos (50 * Real.log n) ≤
   (vdg (vaI n) (vaQ n) : ℝ) + 1 / 10000 by linarith)
 have hI := vdy hnn ha hb
  (show (vdh (vaI n) (vaQ n) : ℝ) - 1 / 10000 ≤
   Real.sin (50 * Real.log n) by linarith)
  (show Real.sin (50 * Real.log n) ≤
   (vdh (vaI n) (vaQ n) : ℝ) + 1 / 10000 by linarith)
 obtain ⟨hr, hi⟩ := vkQ hn1 σ
 rw [hr, hi, neg_neg]
 exact ⟨by simpa [vjO] using hR.1, by simpa [vkd] using hR.2,
  by simpa [vjJ] using hI.1, by simpa [vjQ] using hI.2⟩
noncomputable def vap (σ : ℝ) : ℂ :=
 ∑ n ∈ Finset.Icc 1 20, (weight n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + 50 * I))
lemma viR {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
  -(127 / 100 : ℝ) ≤ (vap σ).re ∧ (vap σ).re ≤ 159 / 100 ∧
   -(125 / 100 : ℝ) ≤ -(vap σ).im ∧ -(vap σ).im ≤ 125 / 100 := by
 have hw (n : ℕ) : 0 ≤ (weight n : ℝ) := by unfold weight; split_ifs <;> norm_num
 have h1 : (∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (vjO n : ℝ)) ≤ (vap σ).re := by
  simp only [vap, Complex.re_sum, Complex.mul_re, Complex.ratCast_re,
   Complex.ratCast_im, zero_mul, sub_zero]
  exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
   (vdu hn hσ0 hσ1).1 (hw n)
 have h2 : (vap σ).re ≤ ∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (vkd n : ℝ) := by
  simp only [vap, Complex.re_sum, Complex.mul_re, Complex.ratCast_re,
   Complex.ratCast_im, zero_mul, sub_zero]
  exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
   (vdu hn hσ0 hσ1).2.1 (hw n)
 have h3 : (∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (vjJ n : ℝ)) ≤ -(vap σ).im := by
  simp only [vap, Complex.im_sum, Complex.mul_im, Complex.ratCast_re,
   Complex.ratCast_im, zero_mul, add_zero, ← Finset.sum_neg_distrib, ← mul_neg]
  exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
   (vdu hn hσ0 hσ1).2.2.1 (hw n)
 have h4 : -(vap σ).im ≤ ∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (vjQ n : ℝ) := by
  simp only [vap, Complex.im_sum, Complex.mul_im, Complex.ratCast_re,
   Complex.ratCast_im, zero_mul, add_zero, ← Finset.sum_neg_distrib, ← mul_neg]
  exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
   (vdu hn hσ0 hσ1).2.2.2 (hw n)
 have ha : -(127 / 100 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (vjO n : ℝ) := by
  have hh := Rat.cast_mono (K := ℝ) vcq.1
  push_cast at hh
  exact hh
 have hb : (∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (vkd n : ℝ)) ≤ 159 / 100 := by
  have hh := Rat.cast_mono (K := ℝ) vcq.2.1
  push_cast at hh
  exact hh
 have hc : -(125 / 100 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (vjJ n : ℝ) := by
  have hh := Rat.cast_mono (K := ℝ) vcq.2.2.1
  push_cast at hh
  exact hh
 have hd : (∑ n ∈ Finset.Icc 1 20, (weight n : ℝ) * (vjQ n : ℝ)) ≤ 125 / 100 := by
  have hh := Rat.cast_mono (K := ℝ) vcq.2.2.2
  push_cast at hh
  exact hh
 exact ⟨ha.trans h1, h2.trans hb, hc.trans h3, h4.trans hd⟩
lemma vkh {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
  ‖vap σ‖ ≤ 2.03 := by
 obtain ⟨hlr, hur, hli, hui⟩ := viR hσ0 hσ1
 have hr : (vap σ).re ^ 2 ≤ (1.59 : ℝ) ^ 2 := by nlinarith
 have hi : (vap σ).im ^ 2 ≤ (1.25 : ℝ) ^ 2 := by nlinarith
 have hn := Complex.sq_norm_sub_sq_im (vap σ)
 nlinarith [norm_nonneg (vap σ)]
lemma vmB (σ : ℝ) :
  vap σ = (∑ n ∈ Finset.range 20, (n : ℂ) ^ (-((σ : ℂ) + 50 * I))) +
   (20 : ℂ) ^ (-((σ : ℂ) + 50 * I)) / 2 := by
 have hs0 : -((σ : ℂ) + 50 * I) ≠ 0 := by
  intro he
  have hh := congrArg Complex.im he
  norm_num at hh
 have hsets : Finset.Icc (1 : ℕ) 20 = insert 20 (Finset.Icc 1 19) := by ext n; simp; omega
 have hsets' : Finset.Icc (1 : ℕ) 19 = Finset.Ico 1 20 := by ext n; simp; omega
 have hsum : (∑ n ∈ Finset.Icc 1 19, (weight n : ℂ) *
   (n : ℂ) ^ (-((σ : ℂ) + 50 * I))) =
   ∑ n ∈ Finset.Icc (1 : ℕ) 19, (n : ℂ) ^ (-((σ : ℂ) + 50 * I)) := by
  apply Finset.sum_congr rfl
  intro n hn
  have hn20 : n ≠ 20 := by have := (Finset.mem_Icc.mp hn).2; omega
  simp [weight, hn20]
 rw [vap, hsets, Finset.sum_insert (by decide), hsum, hsets',
  Finset.sum_Ico_eq_sub _ (by decide)]
 simp only [Finset.sum_range_one, Nat.cast_zero, Complex.zero_cpow hs0, sub_zero]
 norm_num [weight, Finset.sum_range_one, hs0]
 ring
lemma vkD {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
  ‖riemannZeta ((σ : ℂ) + 50 * I)‖ ≤ 3.75 := by
 let s : ℂ := (σ : ℂ) + 50 * I
 have hsr : s.re = σ := by simp [s]
 have hsi : s.im = 50 := by simp [s]
 have hs0 : 0 < s.re := by rw [hsr]; linarith
 have hs1 : s ≠ 1 := by intro he; have := congrArg Complex.im he; simp [hsi] at this
 have hn1 : ‖s‖ ≤ 50.01 := by
  have hh := Complex.sq_norm_sub_sq_im s
  rw [hsr, hsi] at hh
  nlinarith [norm_nonneg s]
 have hn2 : ‖s + 1‖ ≤ 50.04 := by
  have hh := Complex.sq_norm_sub_sq_im (s + 1)
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
   hsr, hsi, add_zero] at hh
  nlinarith [norm_nonneg (s + 1)]
 have hp : ‖s * (s + 1)‖ ≤ 50.01 * 50.04 := by
  rw [norm_mul]
  exact mul_le_mul hn1 hn2 (norm_nonneg _) (by norm_num)
 have ha : (20 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 0.223607 := by
  have hh := (vhd (n := 20) (by decide)
   (σ := 1 / 2) (by norm_num) (by norm_num)).2
  norm_num [vcm, vci] at hh ⊢
  exact hh
 have hpow : (20 : ℝ) ^ (-σ - 1) ≤ 0.01118035 := by
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 20)
   (show -σ - 1 ≤ -(1 / 2 : ℝ) + -1 by linarith)
  rw [Real.rpow_add (by norm_num), Real.rpow_neg_one] at hh
  nlinarith
 have hmainpow : (20 : ℝ) ^ (1 - σ) ≤ 4.473 := by
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 20)
   (show 1 - σ ≤ (1 / 2 : ℝ) by linarith)
  rw [← Real.sqrt_eq_rpow] at hh
  exact hh.trans ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
 have hd : (50 : ℝ) ≤ ‖s - 1‖ := by
  simpa [hsi] using Complex.abs_im_le_norm (s - 1)
 let a : ℂ := (20 : ℂ) ^ (1 - s) / (s - 1)
 let b : ℂ := s * (20 : ℂ) ^ (-s - 1) / 12
 have hpowNorm (z : ℂ) : ‖(20 : ℂ) ^ z‖ = (20 : ℝ) ^ z.re := by
  simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 20) z
 have hna : ‖a‖ ≤ 0.08946 := by
  have he : ‖a‖ = (20 : ℝ) ^ (1 - σ) / ‖s - 1‖ := by
   simp [a, norm_div, hpowNorm, hsr]
  rw [he]
  apply (div_le_iff₀ (by linarith : 0 < ‖s - 1‖)).mpr
  nlinarith
 have hnb : ‖b‖ ≤ 0.047 := by
  have he : ‖b‖ = ‖s‖ * (20 : ℝ) ^ (-σ - 1) / 12 := by
   simp [b, norm_div, norm_mul, hpowNorm, hsr]
  rw [he]
  have hh := mul_le_mul hn1 hpow
   (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 20) _) (by norm_num)
  linarith
 have hcoef : ‖s * (s + 1)‖ / (12 * (σ + 1)) ≤ (50.01 * 50.04 : ℝ) / 18 := by
  apply (div_le_div_iff₀ (by linarith : 0 < 12 * (σ + 1)) (by norm_num)).mpr
  nlinarith
 have htail : ‖s * (s + 1)‖ / (12 * (σ + 1)) * (20 : ℝ) ^ (-σ - 1) ≤ 1.555 := by
  calc
   _ ≤ ((50.01 * 50.04 : ℝ) / 18) * 0.01118035 := mul_le_mul hcoef hpow
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 20) _) (by norm_num)
   _ ≤ _ := by norm_num
 let R : ℂ := riemannZeta s - vap σ - a - b
 have hR : ‖R‖ ≤ 1.555 := by
  have hh := vaT.vbr
   hs0 hs1 (N := 20) (by decide)
  norm_num only [Nat.cast_ofNat] at hh
  rw [hsr] at hh
  have he : riemannZeta s - (∑ k ∈ Finset.range 20, (k : ℂ) ^ (-s)) -
    (20 : ℂ) ^ (-s) / 2 - (20 : ℂ) ^ (1 - s) / (s - 1) -
    s * (20 : ℂ) ^ (-s - 1) / 12 = R := by
   dsimp [R, a, b]
   rw [vmB]
   dsimp [s]
   ring
  rw [he] at hh
  exact hh.trans htail
 have hH := vkh hσ0 hσ1
 have htri : ‖riemannZeta s‖ ≤ ‖vap σ‖ + ‖a‖ + ‖b‖ + ‖R‖ := by
  calc
   _ = ‖vap σ + a + b + R‖ := by congr 1; dsimp [R]; ring
   _ ≤ ‖vap σ + a + b‖ + ‖R‖ := norm_add_le _ _
   _ ≤ ‖vap σ + a‖ + ‖b‖ + ‖R‖ := by gcongr; exact norm_add_le _ _
   _ ≤ ‖vap σ‖ + ‖a‖ + ‖b‖ + ‖R‖ := by gcongr; exact norm_add_le _ _
 change ‖riemannZeta s‖ ≤ 3.75
 linarith
lemma vcZ {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
  ‖riemannZeta ((σ : ℂ) + (50 : ℂ) * I)‖ ≤ 3.75 :=
 vkD hσ0 hσ1
end vaa.vab.vaD
end
section
open Complex Real Set
open scoped Topology
namespace vaa.vab.vjj
open vdx
private lemma vkH {t : ℝ} (ht : 50 ≤ t) : 1 ≤ t / (2 * Real.pi) := by
 rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
 linarith [Real.pi_lt_four]
private lemma vkG {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
  (ht : 50 ≤ t) :
  ‖vaG ((σ : ℂ) + t * I)‖ ≤
   (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
    ‖riemannZeta ((σ : ℂ) + t * I)‖ / Real.log t := by
 rw [vcj (by linarith : 1 < t)]
 have hL : 0 < Real.log t := Real.log_pos (by linarith)
 exact mul_le_of_le_one_right (by positivity)
  (vkq hσ0 hσ1 (by linarith))
private lemma vcL {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
  (ht : 50 ≤ t) :
  ‖vaG ((σ : ℂ) + t * I)‖ ≤
   ‖riemannZeta ((σ : ℂ) + t * I)‖ / Real.log t := by
 have hL : 0 < Real.log t := Real.log_pos (by linarith)
 have hP : (t / (2 * Real.pi)) ^ ((σ - 1) / 2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (vkH ht) (by linarith)
 exact (vkG hσ0 hσ1 ht).trans
  (div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hP) hL.le)
private lemma vdH {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1 / 2)
  (ht : 50 ≤ t) :
  ‖vaG ((σ : ℂ) + t * I)‖ ≤ Real.exp (5 / (2 * t ^ 2)) *
   ‖riemannZeta (((1 - σ : ℝ) : ℂ) + t * I)‖ / Real.log t := by
 have hL : 0 < Real.log t := Real.log_pos (by linarith)
 have hp : 0 < t / (2 * Real.pi) := by positivity
 have hP : (t / (2 * Real.pi)) ^ (-σ / 2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (vkH ht) (by linarith)
 have hab : (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
   (t / (2 * Real.pi)) ^ (1 / 2 - σ) = (t / (2 * Real.pi)) ^ (-σ / 2) := by
  rw [← Real.rpow_add hp]
  congr 1
  ring
 calc
  _ ≤ (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
   ‖riemannZeta ((σ : ℂ) + t * I)‖ / Real.log t :=
    vkG hσ0 (by linarith) ht
  _ ≤ (t / (2 * Real.pi)) ^ ((σ - 1) / 2) *
   ((t / (2 * Real.pi)) ^ (1 / 2 - σ) * Real.exp (5 / (2 * t ^ 2)) *
    ‖riemannZeta (((1 - σ : ℝ) : ℂ) + t * I)‖) / Real.log t := by
   gcongr
   exact vaP.vcv (by linarith) hσ1 ht
  _ = (t / (2 * Real.pi)) ^ (-σ / 2) *
   (Real.exp (5 / (2 * t ^ 2)) * ‖riemannZeta (((1 - σ : ℝ) : ℂ) + t * I)‖) /
    Real.log t := by rw [← hab]; ring
  _ ≤ _ := div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hP) hL.le
private lemma vlR {t : ℝ} (ht : 50 ≤ t) :
  ‖vaG (1 + (t : ℂ) * I)‖ ≤ 1 := by
 have hL : 0 < Real.log t := Real.log_pos (by linarith)
 have hz := vaT.vbT
  (s := 1 + (t : ℂ) * I) (by simp) (by simpa using ht)
 have hraw := vcL (σ := 1) (by norm_num) le_rfl ht
 simp only [Complex.ofReal_one] at hraw
 refine hraw.trans ?_
 apply (div_le_one hL).mpr
 simp only [Complex.add_im, Complex.one_im, Complex.mul_I_im, Complex.ofReal_re,
  zero_add] at hz
 linarith
private lemma vmj {t : ℝ} (ht : 50 ≤ t) :
  ‖vaG ((t : ℂ) * I)‖ ≤ 1 := by
 have hL : 0 < Real.log t := Real.log_pos (by linarith)
 have hz := vaT.vbT
  (s := 1 + (t : ℂ) * I) (by simp) (by simpa using ht)
 simp only [Complex.add_im, Complex.one_im, Complex.mul_I_im, Complex.ofReal_re,
  zero_add] at hz
 have hraw := vdH (σ := 0) le_rfl (by norm_num) ht
 norm_num at hraw
 refine hraw.trans ?_
 apply (div_le_one hL).mpr
 have hb : ‖riemannZeta (1 + (t : ℂ) * I)‖ ≤ Real.log t - 6 / 125 := by
  convert hz using 1 <;> norm_num
 exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans
  (vaF.vct ht).le
private lemma vjm : (3.75 : ℝ) ≤ Real.log 50 - 6 / 125 := by
 have h48 : Real.log (48 : ℝ) = 4 * Real.log 2 + Real.log 3 := by
  rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num,
   Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num
 have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 48) (by norm_num : (48 : ℝ) ≤ 50)
 rw [h48] at hle
 linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
private lemma vlh {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
  ‖vaG ((σ : ℂ) + (50 : ℂ) * I)‖ ≤ 1 := by
 have hL : 0 < Real.log (50 : ℝ) := Real.log_pos (by norm_num)
 by_cases hh : 1 / 2 ≤ σ
 ·refine (vcL hσ0 hσ1 (by norm_num : (50 : ℝ) ≤ 50)).trans ?_
  apply (div_le_one hL).mpr
  have h := vaD.vcZ hh hσ1
  norm_num at h ⊢
  linarith [vjm]
 ·have href := vaD.vcZ
   (σ := 1 - σ) (by linarith) (by linarith)
  refine (vdH hσ0 (by linarith) (by norm_num : (50 : ℝ) ≤ 50)).trans ?_
  apply (div_le_one hL).mpr
  have hbound : ‖riemannZeta (((1 - σ : ℝ) : ℂ) + (50 : ℂ) * I)‖ ≤
    Real.log 50 - 6 / 125 := href.trans vjm
  exact (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le).trans
   (vaF.vct (by norm_num : (50 : ℝ) ≤ 50)).le
private lemma vgn {σ t : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1)
  (ht : 50 ≤ t) : ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ 5 * t := by
 let s : ℂ := (σ : ℂ) + t * I
 have hs : 0 < s.re := by simp [s]; linarith
 have ht0 : 0 < t := by linarith
 have hp : s ≠ 1 := by
  intro he
  have hh := congrArg Complex.im he
  simp [s] at hh
  linarith
 have hsn : ‖s‖ ≤ 2 * t := by
  have hh := norm_add_le (σ : ℂ) ((t : ℂ) * I)
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hh
  rw [abs_of_nonneg (by linarith : 0 ≤ σ), abs_of_pos ht0] at hh
  change ‖(σ : ℂ) + t * I‖ ≤ 2 * t
  linarith
 have hdn : t ≤ ‖s - 1‖ := by
  have hh := Complex.abs_im_le_norm (s - 1)
  simpa [s, abs_of_pos ht0] using hh
 have hdpos : 0 < ‖s - 1‖ := ht0.trans_le hdn
 have hh := vaa.vaz.vmG hs
 rw [vaa.vaz.vbm hp, norm_mul] at hh
 have hdiv : ‖s‖ * ‖s - 1‖ / s.re ≤ 2 * ‖s‖ * ‖s - 1‖ := by
  apply (div_le_iff₀ hs).mpr
  have hsr : 1 / 2 ≤ s.re := by simpa [s] using hσ0
  have hm := mul_nonneg (mul_nonneg (norm_nonneg s) (norm_nonneg (s - 1)))
   (show 0 ≤ 2 * s.re - 1 by linarith)
  nlinarith
 have hprod : ‖s - 1‖ * ‖riemannZeta s‖ ≤ 2 * t + 4 * t * ‖s - 1‖ := by
  have hm := mul_le_mul_of_nonneg_right hsn (norm_nonneg (s - 1))
  nlinarith
 apply (mul_le_mul_iff_right₀ hdpos).mp
 change ‖s - 1‖ * ‖riemannZeta s‖ ≤ ‖s - 1‖ * (5 * t)
 refine hprod.trans ?_
 have hm := mul_nonneg ht0.le (show 0 ≤ ‖s - 1‖ - 2 by linarith)
 nlinarith
private lemma vnI {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
  (ht : 50 ≤ t) : ‖vaG ((σ : ℂ) + t * I)‖ ≤ t ^ 2 := by
 have ht0 : 0 < t := by linarith
 have hL : 1 ≤ Real.log t := vcl (by linarith)
 have hL0 : 0 < Real.log t := by linarith
 by_cases hh : 1 / 2 ≤ σ
 ·refine (vcL hσ0 hσ1 ht).trans ?_
  have hz := vgn hh hσ1 ht
  apply (div_le_iff₀ hL0).mpr
  have hm := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hL)
  nlinarith
 ·refine (vdH hσ0 (by linarith) ht).trans ?_
  have hz := vgn (σ := 1 - σ) (by linarith) (by linarith) ht
  have he : Real.exp (5 / (2 * t ^ 2)) ≤ 3 := by
   apply (Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le
   apply (div_le_one (by positivity : (0 : ℝ) < 2 * t ^ 2)).mpr
   nlinarith
  have hm := mul_le_mul he hz (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  apply (div_le_iff₀ hL0).mpr
  have hmul := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hL)
  nlinarith
lemma vfM {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
  (ht : 50 ≤ t) : ‖vaG ((σ : ℂ) + t * I)‖ ≤ 1 := by
 have hd : DiffContOnCl ℂ vaG (Ioo (0 : ℝ) 1 ×ℂ Ioi (50 : ℝ)) := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  rw [closure_reProdIm, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), closure_Ioi] at hz
  have hzim : (50 : ℝ) ≤ z.im := hz.2
  exact (vgN (by linarith)).differentiableAt.differentiableWithinAt
 apply vgo.norm_le_one (a := 50) (by norm_num) hd
 ·intro z hre hzt
  have he : z = (z.im : ℂ) * I := by apply Complex.ext <;> simp [hre]
  rw [he]
  exact vmj hzt
 ·intro z hre hzt
  have he : z = 1 + (z.im : ℂ) * I := by apply Complex.ext <;> simp [hre]
  rw [he]
  exact vlR hzt
 ·intro z hz0 hz1 hzt
  have he : z = (z.re : ℂ) + (50 : ℂ) * I := by apply Complex.ext <;> simp [hzt]
  rw [he]
  exact vlh hz0 hz1
 ·refine ⟨1, by norm_num, ?_⟩
  intro z hz0 hz1 hzt
  simpa only [Complex.re_add_im, one_mul] using vnI hz0 hz1 hzt
 ·simpa using hσ0
 ·simpa using hσ1
 ·simpa using ht
lemma vjW {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
  (ht : 50 ≤ t) :
  ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤
   t ^ 2 / (t ^ 2 - 4) * (t / (2 * Real.pi)) ^ ((1 - σ) / 2) * Real.log t :=
 veO hσ0 hσ1 (by linarith)
  (vfM hσ0 hσ1 ht)
end vaa.vab.vjj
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
noncomputable section
open Complex Real
open scoped Topology
end
end
section
noncomputable section
open Complex Real MeasureTheory
open scoped Topology ComplexConjugate
end
end
section
open Set MeasureTheory intervalIntegral
open scoped Interval
namespace vaa.vab.vdD
noncomputable section
end
end vaa.vab.vdD
end
end

namespace TL
open Complex vaa.vab

lemma zb1 (σ t : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (ht : 50 ≤ t) :
    ‖riemannZeta (σ + t * I)‖ ≤
      t ^ 2 / (t ^ 2 - 4) * (t / (2 * Real.pi)) ^ ((1 - σ) / 2) * Real.log t :=
  vjj.vjW h0 h1 ht

lemma zb2 (s : ℂ) (h1 : 1 ≤ s.re) (ht : 50 ≤ s.im) : ‖riemannZeta s‖ ≤ Real.log s.im := by
  have h := vaT.vbT h1 ht
  norm_num at h
  linarith

lemma zeta_real_antitone {σ a : ℝ} (ha : 1 < a) (h : a ≤ σ) :
    ‖riemannZeta (σ : ℂ)‖ ≤ ‖riemannZeta (a : ℂ)‖ := by
  have h1 := vbe.vfs (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr (lt_of_lt_of_le ha h)) h
  unfold vbe.vaE at h1
  have hp : 0 < ‖riemannZeta (σ : ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simp; linarith))
  have hq : 0 < ‖riemannZeta (a : ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa using ha))
  exact (Real.log_le_log_iff hp hq).mp h1

lemma zb3 (s : ℂ) (h : 5 / 4 ≤ s.re) :
    5 / 23 ≤ ‖riemannZeta s‖ ∧ ‖riemannZeta s‖ ≤ 23 / 5 := by
  have hs1 : 1 < s.re := by linarith
  have hup : ‖riemannZeta (s.re : ℂ)‖ ≤ 23 / 5 :=
    (zeta_real_antitone (a := 5 / 4) (by norm_num) h).trans vhM.le
  have hpos : 0 < ‖riemannZeta (s.re : ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa using hs1))
  refine ⟨?_, (vaT.vdR hs1).trans hup⟩
  have h2 := vfr hs1
  have h3 : 1 ≤ ‖riemannZeta ((2 * s.re : ℝ) : ℂ)‖ := by
    have h4 := vbg.vjZ (σ := 2 * s.re) (by linarith) 1
    simpa [vbg.vbD] using h4
  calc (5 / 23 : ℝ) = 1 / (23 / 5) := by norm_num
    _ ≤ 1 / ‖riemannZeta (s.re : ℂ)‖ := one_div_le_one_div_of_le hpos hup
    _ ≤ ‖riemannZeta ((2 * s.re : ℝ) : ℂ)‖ / ‖riemannZeta (s.re : ℂ)‖ :=
      div_le_div_of_nonneg_right h3 hpos.le
    _ ≤ _ := h2

lemma zb5 (s : ℂ) (h : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ 5 / 3 := by
  have hs1 : 1 < s.re := by linarith
  have h1 := vaT.vdR hs1
  have h2 := zeta_real_antitone (a := 2) (by norm_num) h
  have h3 : ‖riemannZeta ((2 : ℝ) : ℂ)‖ = Real.pi ^ 2 / 6 := by
    rw [show ((2 : ℝ) : ℂ) = 2 by norm_num, riemannZeta_two,
      show ((Real.pi : ℂ) ^ 2 / 6) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  nlinarith

theorem main_zb : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H3_R1.H2 :=
  ⟨zb1, zb2, zb3, fun _ h => vaT.vjN h, zb5⟩

end TL

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H3_R1.H2 := TL.main_zb
