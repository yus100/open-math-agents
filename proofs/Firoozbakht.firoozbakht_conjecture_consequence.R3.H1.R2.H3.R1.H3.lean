import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2_H3_R1
import Mathlib

/-! Two leaves of the chain in one file, each unchanged: first `HJ`, then `the low part`.
The last theorem joins their two statements. -/

section

/-! HJ: a Harnack-Jensen lower bound for the integral of log|f| along a radius of a disc.

Let f be analytic near the closed disc of radius 5/4 about c with f c nonzero, and let
log|f z| be at most a0 - a1 (Re z - Re c) on the circle. Then log|f(c - x)| is integrable on
0 <= x <= 3/4 and its integral is at least 3/4 a0 + 9/32 a1 - 5/2 (a0 - log|f c|).

Proof. Put k z = f (z + c) exp (-(a0 - a1 z)); then |k| <= 1 on the circle, hence on the closed
disc (maximum modulus), and the claim reads: the integral of log|k(-x)| over 0 <= x <= 3/4 is at
least 5/2 log|k 0|. Fix a radius r < 5/4 whose circle carries no zero of k (all but finitely
many r). The extended canonical decomposition of Mathlib on the disc of radius r gives an
analytic zero-free h with log|k w| = log|h w| - sum over the zeros i of m_i log|B_i w|, where
B_i is the canonical factor (so log|B_i| is the Green function of the disc with pole i) and
|h| = |k| <= 1 on the circle. Then
* Harnack (from the Poisson formula): log|h w| >= (r + |w|)/(r - |w|) log|h 0|, and
  (r + x)/(r - x) <= 1 + 5x/r for x <= 3r/5, whose integral over [0, 3r/5] is 3r/2 <= 2r;
* for every zero i, log|B_i(-x)| <= log((1 - yu)/|y - u|) with y = x/r, u = |i|/r (the Green
  function is largest when the pole lies on the radius), and the integral of the right side
  over 0 <= y <= 3/5 is at most 2 log(1/u) (lemma psi_bound).
Together: the integral of log|k(-x)| over [0, 3r/5] is at least 2r log|k 0|. Letting r tend to
5/4 from below gives the claim; the integral is continuous in its upper limit. -/

open Real MeasureTheory intervalIntegral Set Metric Filter Topology MeromorphicOn

namespace HJ



lemma int_log_abs (u : ℝ) :
    ∫ y in (0:ℝ)..(3/5), log |y - u| = (3/5 - u) * log (3/5 - u) + u * log u - 3/5 := by
  have h1 : ∫ y in (0:ℝ)..(3/5), log |y - u| = ∫ y in (0:ℝ)..(3/5), log (y - u) := by
    congr 1; ext y; rw [Real.log_abs]
  rw [h1, intervalIntegral.integral_comp_sub_right (fun x => log x) u, integral_log]
  rw [show (0:ℝ) - u = -u by ring, Real.log_neg_eq_log]; ring

lemma ii_log_abs (u : ℝ) :
    IntervalIntegrable (fun y : ℝ => log |y - u|) volume 0 (3/5) := by
  have h := (intervalIntegral.intervalIntegrable_log' (a := 0 - u) (b := 3/5 - u)).comp_sub_right u
  simp only [sub_add_cancel] at h
  exact h.congr (fun y _ => (Real.log_abs _).symm)

lemma ii_log_one_sub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    IntervalIntegrable (fun y : ℝ => log (1 - y * u)) volume 0 (3/5) := by
  apply ContinuousOn.intervalIntegrable
  intro y hy
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 3/5)] at hy
  have : (1:ℝ) - y * u ≠ 0 := by nlinarith [hy.1, hy.2]
  exact ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).log this).continuousWithinAt

lemma int_log_one_sub_le {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∫ y in (0:ℝ)..(3/5), log (1 - y * u) ≤ -(9/50) * u := by
  have h2 : ∫ y in (0:ℝ)..(3/5), (-(y * u)) = -(9/50) * u := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, integral_id]; ring
  rw [← h2]
  apply intervalIntegral.integral_mono_on (by norm_num) (ii_log_one_sub hu0 hu1)
  · exact (continuous_id.mul continuous_const).neg.intervalIntegrable _ _
  · intro y hy
    have hpos : (0:ℝ) < 1 - y * u := by nlinarith [hy.1, hy.2]
    have := Real.log_le_sub_one_of_pos hpos
    linarith

lemma log_17_5 : log (17/5 : ℝ) ≤ 13/10 := by
  have he := Real.sum_le_exp_of_nonneg (x := (13/10 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at he
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith

/-- tangent bound: `-w log w ≤ w₀ - w + w log (1/w₀)` -/
lemma neg_mul_log_le {w w₀ : ℝ} (hw : 0 < w) (hw₀ : 0 < w₀) :
    -(w * log w) ≤ w₀ - w - w * log w₀ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hw₀ hw)
  rw [Real.log_div hw₀.ne' hw.ne'] at h
  have h2 : w * (log w₀ - log w) ≤ w * (w₀ / w - 1) := mul_le_mul_of_nonneg_left h hw.le
  have h3 : w * (w₀ / w - 1) = w₀ - w := by field_simp
  linarith

lemma psi_bound (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    ∫ y in (0:ℝ)..(3/5), (log (1 - y * u) - log |y - u|) ≤ -2 * log u := by
  have hI1 := ii_log_one_sub hu0 hu1
  have hI2 := ii_log_abs u
  have hl2lo := Real.log_two_gt_d9
  have hl2hi := Real.log_two_lt_d9
  have hl3lo := Real.log_three_gt_d9
  have hL1 : log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have hLneg : log u < 0 := Real.log_neg hu0 hu1
  by_cases hB1 : 17/20 ≤ u
  · -- Harnack-type pointwise bound
    have hpt : ∀ y ∈ Icc (0:ℝ) (3/5), log (1 - y * u) - log |y - u| ≤ (-log u) * (-1 + 2 * u * (1 / (u - y))) := by
      intro y hy
      have hyu : 0 < u - y := by linarith [hy.2]
      have h1 : (0:ℝ) < 1 - y * u := by nlinarith [hy.1, hy.2]
      rw [abs_sub_comm, abs_of_pos hyu, ← Real.log_div h1.ne' hyu.ne']
      have he : (1 - y * u) / (u - y) = (1 / u) * (1 + y * (1 - u^2) / (u - y)) := by
        field_simp; ring
      have hpos2 : 0 < 1 + y * (1 - u^2) / (u - y) := by
        have : 0 ≤ y * (1 - u^2) / (u - y) := div_nonneg (mul_nonneg hy.1 (by nlinarith)) hyu.le
        linarith
      rw [he, Real.log_mul (by positivity) hpos2.ne', Real.log_div one_ne_zero hu0.ne', Real.log_one]
      have h3 := Real.log_le_sub_one_of_pos hpos2
      have h4 : 1 - u^2 ≤ -2 * log u := by
        have := Real.log_le_sub_one_of_pos (pow_pos hu0 2)
        rw [Real.log_pow] at this; push_cast at this; linarith
      have h5 : y * (1 - u^2) / (u - y) ≤ y * (-2 * log u) / (u - y) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hy.1) hyu.le
      have h6 : (-log u) * (-1 + 2 * u * (1 / (u - y))) = -log u + y * (-2 * log u) / (u - y) := by
        field_simp; ring
      linarith
    have hint : ∫ y in (0:ℝ)..(3/5), (-log u) * (-1 + 2 * u * (1 / (u - y))) =
        (-log u) * (-(3/5) + 2 * u * (log u - log (u - 3/5))) := by
      have hd : ∀ y ∈ uIcc (0:ℝ) (3/5), HasDerivAt (fun y => (-log u) * (-y + 2 * u * (-log (u - y))))
          ((-log u) * (-1 + 2 * u * (1 / (u - y)))) y := by
        intro y hy
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 3/5)] at hy
        have hyu : u - y ≠ 0 := by linarith [hy.2]
        have h1 : HasDerivAt (fun y : ℝ => u - y) (-1) y := by
          simpa using (hasDerivAt_id y).const_sub u
        have h2 := (h1.log hyu).neg
        have h3 := ((hasDerivAt_id y).neg.add (h2.const_mul (2 * u))).const_mul (-log u)
        exact (show HasDerivAt (fun y => (-log u) * (-y + 2 * u * (-log (u - y)))) _ y from h3).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
      · rw [sub_zero]; ring
      · apply ContinuousOn.intervalIntegrable
        intro y hy
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 3/5)] at hy
        have hyu : u - y ≠ 0 := by linarith [hy.2]
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := assumption)
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 3/5) (hI1.sub hI2)
      (by
        apply ContinuousOn.intervalIntegrable
        intro y hy
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 3/5)] at hy
        have hyu : u - y ≠ 0 := by linarith [hy.2]
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := assumption)) hpt
    rw [hint] at hmono
    refine hmono.trans ?_
    have hq : log u - log (u - 3/5) ≤ 13/10 := by
      rw [← Real.log_div hu0.ne' (by linarith)]
      refine le_trans (Real.log_le_log (div_pos hu0 (by linarith)) ?_) log_17_5
      rw [div_le_iff₀ (by linarith)]; linarith
    have hq0 : 0 ≤ log u - log (u - 3/5) := by
      have := Real.log_le_log (by linarith : (0:ℝ) < u - 3/5) (by linarith : u - 3/5 ≤ u)
      linarith
    have h7 : -(3/5) + 2 * u * (log u - log (u - 3/5)) ≤ 2 := by nlinarith
    nlinarith
  · rw [not_le] at hB1
    have h3 := int_log_one_sub_le hu0 hu1
    rw [intervalIntegral.integral_sub hI1 hI2, int_log_abs]
    rcases le_or_gt u (3/5) with hA | hB
    · rcases le_or_gt u (1/2) with hA1 | hA2
      · -- A1
        have hw : 0 < 3/5 - u := by linarith
        have ht := neg_mul_log_le hw (by norm_num : (0:ℝ) < 3/8)
        have hl83 : log (3/8 : ℝ) = log 3 - 3 * log 2 := by
          rw [Real.log_div (by norm_num) (by norm_num), show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; push_cast; ring
        have hlu : log u ≤ -log 2 := by
          have := Real.log_le_log hu0 hA1
          rw [show (1/2:ℝ) = 2⁻¹ by norm_num, Real.log_inv] at this; exact this
        rw [hl83] at ht
        nlinarith [mul_nonneg hw.le (by linarith : (0:ℝ) ≤ log 3 - 3 * log 2 + 1),
          mul_nonneg (by linarith : (0:ℝ) ≤ 1/2 - u) (by linarith : (0:ℝ) ≤ -log u)]
      · -- A2
        have hw : 0 ≤ 3/5 - u := by linarith
        have ht : -((3/5 - u) * log (3/5 - u)) ≤ 1/8 - (3/5 - u) + (3/5 - u) * (3 * log 2) := by
          rcases hw.eq_or_lt with h0 | hpos
          · rw [← h0]; norm_num
          · have := neg_mul_log_le hpos (by norm_num : (0:ℝ) < 1/8)
            have hl8 : log (1/8 : ℝ) = -(3 * log 2) := by
              rw [show (1/8:ℝ) = (2^3)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
            rw [hl8] at this; linarith
        have hlu : log u ≤ 2 * u - 1 - log 2 := by
          have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2 * u)
          rw [Real.log_mul (by norm_num) hu0.ne'] at this; linarith
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ log 2 - 0.6931) (by linarith : (0:ℝ) ≤ 1/5 + 2*u),
          sq_nonneg (u - 11/20), mul_nonneg (by linarith : (0:ℝ) ≤ 2 - u) (by linarith : (0:ℝ) ≤ 2 * u - 1 - log 2 - log u)]
    · -- B2
      have hv : 0 < u - 3/5 := by linarith
      have hlv : log (3/5 - u) ≤ -(2 * log 2) := by
        rw [← Real.log_neg_eq_log, show -(3/5 - u) = u - 3/5 by ring]
        have := Real.log_le_log hv (by linarith : u - 3/5 ≤ 1/4)
        rw [show (1/4:ℝ) = (2^2)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at this
        push_cast at this; linarith
      nlinarith [mul_nonneg hv.le (by linarith : (0:ℝ) ≤ -(2 * log 2) - log (3/5 - u)),
        mul_nonneg (by linarith : (0:ℝ) ≤ log 2 - 0.693) hv.le, sq_nonneg (u - 717/1000),
        mul_nonneg (by linarith : (0:ℝ) ≤ 2 - u) (by linarith : (0:ℝ) ≤ u - 1 - log u)]


lemma cf_bound {r : ℝ} {i : ℂ} {x : ℝ} (hr : 0 < r) (hi0 : 0 < ‖i‖) (hir : ‖i‖ < r)
    (hx0 : 0 ≤ x) (hxr : x < r) (hne : x ≠ ‖i‖) :
    log ‖Complex.canonicalFactor r i (-(x:ℂ))‖
      ≤ log (1 - x / r * (‖i‖ / r)) - log |x / r - ‖i‖ / r| := by
  have hib : i ∈ ball (0:ℂ) r := by simpa using hir
  have hnx : ‖(-(x:ℂ))‖ = x := by simp [abs_of_nonneg hx0]
  have hzi : (-(x:ℂ)) ≠ i := by
    intro h; apply hne; rw [← h, hnx]
  have hz : (-(x:ℂ)) ∈ closedBall (0:ℂ) r := by
    rw [mem_closedBall_zero_iff, hnx]; exact hxr.le
  have hpos : 0 < ‖Complex.canonicalFactor r i (-(x:ℂ))‖ :=
    norm_pos_iff.mpr (Complex.canonicalFactor_ne_zero hib hz hzi)
  have hB : 0 < |x / r - ‖i‖ / r| := by
    apply abs_pos.mpr; rw [← sub_div]; exact div_ne_zero (sub_ne_zero.mpr hne) hr.ne'
  have hB2 : 0 < (x / r - ‖i‖ / r) ^ 2 := by rw [← sq_abs]; positivity
  have hA : 0 < 1 - x / r * (‖i‖ / r) := by
    have h1 : x / r < 1 := (div_lt_one hr).mpr hxr
    have h2 : ‖i‖ / r < 1 := (div_lt_one hr).mpr hir
    have h3 : 0 ≤ x / r := div_nonneg hx0 hr.le
    have h4 : 0 < ‖i‖ / r := div_pos hi0 hr
    nlinarith
  rw [← Real.log_div hA.ne' hB.ne']
  apply Real.log_le_log hpos
  rw [← sq_le_sq₀ (norm_nonneg _) (div_nonneg hA.le hB.le), div_pow, sq_abs, le_div_iff₀ hB2]
  have hs2 : ‖i‖ ^ 2 = i.re ^ 2 + i.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have has : 0 ≤ i.re + ‖i‖ := by
    have := Complex.abs_re_le_norm i
    have := neg_abs_le i.re
    linarith
  have hN : ‖(r:ℂ) ^ 2 - (starRingEnd ℂ) i * (-(x:ℂ))‖ ^ 2
      = (r ^ 2 + i.re * x) ^ 2 + (i.im * x) ^ 2 := by
    have e1 : ((r:ℂ) ^ 2).re = r ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have e2 : ((r:ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [e1, e2]; ring
  have hD : ‖(r:ℂ) * (-(x:ℂ) - i)‖ ^ 2 = r ^ 2 * ((x + i.re) ^ 2 + i.im ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hDpos : 0 < r ^ 2 * ((x + i.re) ^ 2 + i.im ^ 2) := by
    rw [← hD]
    exact pow_pos (norm_pos_iff.mpr (mul_ne_zero (by exact_mod_cast hr.ne') (sub_ne_zero.mpr hzi))) 2
  rw [Complex.canonicalFactor_apply, norm_div, div_pow, hN, hD, div_mul_eq_mul_div,
    div_le_iff₀ hDpos]
  have key : ((r ^ 2 + i.re * x) ^ 2 + (i.im * x) ^ 2) * (x - ‖i‖) ^ 2
      ≤ (r ^ 2 - x * ‖i‖) ^ 2 * ((x + i.re) ^ 2 + i.im ^ 2) := by
    have h1 : (r ^ 2 - x * ‖i‖) ^ 2 * ((x + i.re) ^ 2 + i.im ^ 2)
        - ((r ^ 2 + i.re * x) ^ 2 + (i.im * x) ^ 2) * (x - ‖i‖) ^ 2
        = 2 * x * (i.re + ‖i‖) * (r ^ 2 - x ^ 2) * (r ^ 2 - ‖i‖ ^ 2) := by
      have : i.im ^ 2 = ‖i‖ ^ 2 - i.re ^ 2 := by linarith
      linear_combination ((r ^ 2 - x * ‖i‖) ^ 2 - x ^ 2 * (x - ‖i‖) ^ 2) * this
    have h2 : 0 ≤ 2 * x * (i.re + ‖i‖) * (r ^ 2 - x ^ 2) * (r ^ 2 - ‖i‖ ^ 2) := by
      have h3 : 0 ≤ r ^ 2 - x ^ 2 := by nlinarith
      have h4 : 0 ≤ r ^ 2 - ‖i‖ ^ 2 := by nlinarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) has) h3) h4
    linarith
  calc ((r ^ 2 + i.re * x) ^ 2 + (i.im * x) ^ 2) * (x / r - ‖i‖ / r) ^ 2
      = (((r ^ 2 + i.re * x) ^ 2 + (i.im * x) ^ 2) * (x - ‖i‖) ^ 2) / r ^ 2 := by field_simp
    _ ≤ ((r ^ 2 - x * ‖i‖) ^ 2 * ((x + i.re) ^ 2 + i.im ^ 2)) / r ^ 2 := by gcongr
    _ = (1 - x / r * (‖i‖ / r)) ^ 2 * (r ^ 2 * ((x + i.re) ^ 2 + i.im ^ 2)) := by field_simp

lemma integral_bound {r : ℝ} (hr : 0 < r) (T : Finset ℂ) (m : ℂ → ℝ) (L₀ : ℝ) (hL : L₀ ≤ 0)
    (hT : ∀ i ∈ T, 0 ≤ m i ∧ 0 < ‖i‖ ∧ ‖i‖ < r) (φ : ℝ → ℝ)
    (hφ : IntervalIntegrable φ volume 0 (3/5*r))
    (hpt : ∀ x ∈ Icc (0:ℝ) (3/5*r), (∀ i ∈ T, x ≠ ‖i‖) →
      (r + x) / (r - x) * L₀ - ∑ i ∈ T, m i * log ‖Complex.canonicalFactor r i (-(x:ℂ))‖ ≤ φ x) :
    2 * r * (L₀ - ∑ i ∈ T, m i * log (r / ‖i‖)) ≤ ∫ x in (0:ℝ)..(3/5*r), φ x := by
  have h35 : (0:ℝ) ≤ 3/5*r := by positivity
  have hg_int : ∀ i ∈ T, IntervalIntegrable
      (fun x : ℝ => log (1 - x / r * (‖i‖ / r)) - log |x / r - ‖i‖ / r|) volume 0 (3/5*r) := by
    intro i hi
    obtain ⟨_, h0, h1⟩ := hT i hi
    have hu0 : 0 < ‖i‖ / r := div_pos h0 hr
    have hu1 : ‖i‖ / r < 1 := (div_lt_one hr).mpr h1
    have h2 : IntervalIntegrable (fun y : ℝ => log (1 - y * (‖i‖ / r)) - log |y - ‖i‖ / r|)
        volume 0 (3/5) := (ii_log_one_sub hu0 hu1).sub (ii_log_abs (‖i‖ / r))
    have h3 := h2.comp_mul_right (c := r⁻¹)
    simp only [div_inv_eq_mul] at h3
    simpa [div_eq_mul_inv] using h3
  have hg_val : ∀ i ∈ T,
      ∫ x in (0:ℝ)..(3/5*r), (log (1 - x / r * (‖i‖ / r)) - log |x / r - ‖i‖ / r|)
        ≤ 2 * r * log (r / ‖i‖) := by
    intro i hi
    obtain ⟨_, h0, h1⟩ := hT i hi
    have hu0 : 0 < ‖i‖ / r := div_pos h0 hr
    have hu1 : ‖i‖ / r < 1 := (div_lt_one hr).mpr h1
    have h := intervalIntegral.integral_comp_div (a := 0) (b := 3/5*r)
      (fun y => log (1 - y * (‖i‖ / r)) - log |y - ‖i‖ / r|) hr.ne'
    have hb : 3/5*r/r = 3/5 := by field_simp
    rw [zero_div, hb, smul_eq_mul] at h
    have h2 := psi_bound (‖i‖ / r) hu0 hu1
    have h3 : log (‖i‖ / r) = - log (r / ‖i‖) := by rw [← Real.log_inv, inv_div]
    calc ∫ x in (0:ℝ)..(3/5*r), (log (1 - x / r * (‖i‖ / r)) - log |x / r - ‖i‖ / r|)
        = r * ∫ y in (0:ℝ)..(3/5), (log (1 - y * (‖i‖ / r)) - log |y - ‖i‖ / r|) := h
      _ ≤ r * (-2 * log (‖i‖ / r)) := mul_le_mul_of_nonneg_left h2 hr.le
      _ = 2 * r * log (r / ‖i‖) := by rw [h3]; ring
  have hlin : IntervalIntegrable (fun x : ℝ => (1 + 5 / r * x) * L₀) volume 0 (3/5*r) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hsum_int : IntervalIntegrable (fun x : ℝ => ∑ i ∈ T,
      m i * (log (1 - x / r * (‖i‖ / r)) - log |x / r - ‖i‖ / r|)) volume 0 (3/5*r) := by
    have := IntervalIntegrable.sum T (f := fun i (x : ℝ) =>
      m i * (log (1 - x / r * (‖i‖ / r)) - log |x / r - ‖i‖ / r|)) (μ := volume) (a := 0)
      (b := 3/5*r) (fun i hi => (hg_int i hi).const_mul _)
    rw [Finset.sum_fn] at this
    exact this
  have hF_val : ∫ x in (0:ℝ)..(3/5*r), ((1 + 5 / r * x) * L₀ - ∑ i ∈ T,
      m i * (log (1 - x / r * (‖i‖ / r)) - log |x / r - ‖i‖ / r|))
      = 3/2 * r * L₀ - ∑ i ∈ T, m i *
        ∫ x in (0:ℝ)..(3/5*r), (log (1 - x / r * (‖i‖ / r)) - log |x / r - ‖i‖ / r|) := by
    rw [intervalIntegral.integral_sub hlin hsum_int,
      intervalIntegral.integral_finsetSum (fun i hi => (hg_int i hi).const_mul _)]
    congr 1
    · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add
        intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_id]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_const_mul]
  have hFφ : ∫ x in (0:ℝ)..(3/5*r), ((1 + 5 / r * x) * L₀ - ∑ i ∈ T,
      m i * (log (1 - x / r * (‖i‖ / r)) - log |x / r - ‖i‖ / r|))
      ≤ ∫ x in (0:ℝ)..(3/5*r), φ x := by
    apply intervalIntegral.integral_mono_ae_restrict h35 (hlin.sub hsum_int) hφ
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have hS : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ((T.image (fun i => ‖i‖) : Finset ℝ) : Set ℝ) :=
      (Finset.finite_toSet _).countable.ae_notMem _
    filter_upwards [hS] with x hx hxI
    have hxT : ∀ i ∈ T, x ≠ ‖i‖ := by
      intro i hi h
      apply hx
      simp only [Finset.coe_image, mem_image, Finset.mem_coe]
      exact ⟨i, hi, h.symm⟩
    refine le_trans ?_ (hpt x hxI hxT)
    have hxr : x < r := by have := hxI.2; linarith
    have h1 : (r + x) / (r - x) ≤ 1 + 5 / r * x := by
      rw [div_le_iff₀ (by linarith)]
      have e : (1 + 5 / r * x) * (r - x) = r + 4 * x - 5 * x ^ 2 / r := by field_simp; ring
      rw [e]
      have : 5 * x ^ 2 / r ≤ 3 * x := by
        rw [div_le_iff₀ hr]; nlinarith [hxI.1, hxI.2]
      linarith
    have h2 : (1 + 5 / r * x) * L₀ ≤ (r + x) / (r - x) * L₀ := mul_le_mul_of_nonpos_right h1 hL
    have h3 : ∑ i ∈ T, m i * log ‖Complex.canonicalFactor r i (-(x:ℂ))‖
        ≤ ∑ i ∈ T, m i * (log (1 - x / r * (‖i‖ / r)) - log |x / r - ‖i‖ / r|) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hm, h0, h1⟩ := hT i hi
      exact mul_le_mul_of_nonneg_left (cf_bound hr h0 h1 hxI.1 hxr (hxT i hi)) hm
    linarith
  have hsum : ∑ i ∈ T, m i *
      ∫ x in (0:ℝ)..(3/5*r), (log (1 - x / r * (‖i‖ / r)) - log |x / r - ‖i‖ / r|)
      ≤ ∑ i ∈ T, m i * (2 * r * log (r / ‖i‖)) :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hg_val i hi) (hT i hi).1)
  have e2 : ∑ i ∈ T, m i * (2 * r * log (r / ‖i‖)) = 2 * r * ∑ i ∈ T, m i * log (r / ‖i‖) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have e3 : 2 * r * L₀ ≤ 3/2 * r * L₀ := by nlinarith
  linarith [hFφ, hF_val]



lemma order_eq_zero {k : ℂ → ℂ} {z : ℂ} (hk : AnalyticAt ℂ k z) (hz : k z ≠ 0) :
    meromorphicOrderAt k z = 0 :=
  hk.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hz

lemma order_ne_top {k : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hk : AnalyticOnNhd ℂ k (closedBall 0 r))
    (h0 : k 0 ≠ 0) : ∀ u : closedBall (0:ℂ) r, meromorphicOrderAt k u ≠ ⊤ := by
  rw [← hk.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall (isConnected_closedBall hr.le)]
  have s₁ : (0 : ℂ) ∈ closedBall (0:ℂ) r := by simp [hr.le]
  refine ⟨⟨0, s₁⟩, ?_⟩
  simp [order_eq_zero (hk 0 s₁) h0]

lemma decomp {k : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hk : AnalyticOnNhd ℂ k (closedBall 0 r))
    (h0 : k 0 ≠ 0) (hs : ∀ z ∈ sphere (0:ℂ) r, k z ≠ 0 ∧ ‖k z‖ ≤ 1) :
    ∃ (T : Finset ℂ) (m : ℂ → ℝ) (L₀ : ℝ), L₀ ≤ 0 ∧
      (∀ i ∈ T, 0 ≤ m i ∧ 0 < ‖i‖ ∧ ‖i‖ < r) ∧
      log ‖k 0‖ = L₀ - ∑ i ∈ T, m i * log (r / ‖i‖) ∧
      ∀ w ∈ ball (0:ℂ) r, w ∉ T →
        k w ≠ 0 ∧ (r + ‖w‖) / (r - ‖w‖) * L₀ - ∑ i ∈ T, m i * log ‖Complex.canonicalFactor r i w‖
          ≤ log ‖k w‖ := by
  have hne := order_ne_top hr hk h0
  obtain ⟨h, D⟩ := hk.meromorphicOn.exists_ecanonicalDecomp hne
  have hfin := hk.meromorphicOn.divisor_ball_support_finite
  have h00 : (0:ℂ) ∈ closedBall (0:ℂ) r := by simp [hr.le]
  have hsph : ∀ i, divisor k (sphere 0 r) i = 0 := by
    intro i
    by_cases hi : i ∈ sphere (0:ℂ) r
    · rw [(hk.mono sphere_subset_closedBall).meromorphicOn.divisor_apply hi,
        order_eq_zero (hk i (sphere_subset_closedBall hi)) (hs i hi).1]; rfl
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hi
  have hzero : ∀ w ∈ ball (0:ℂ) r, w ∉ hfin.toFinset → k w ≠ 0 := by
    intro w hw hD
    have hD' : divisor k (ball 0 r) w = 0 := by simpa using hD
    rw [(hk.mono ball_subset_closedBall).meromorphicOn.divisor_apply hw] at hD'
    have h1 := hne ⟨w, ball_subset_closedBall hw⟩
    have h2 : meromorphicOrderAt k w = 0 := by
      rcases WithTop.untop₀_eq_zero.mp hD' with h | h
      · exact h
      · exact absurd h h1
    exact (hk w (ball_subset_closedBall hw)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp h2
  have key : ∀ w ∈ closedBall (0:ℂ) r, k w ≠ 0 →
      log ‖h w‖ = ∑ i ∈ hfin.toFinset,
        (divisor k (ball 0 r) i : ℝ) * log ‖Complex.canonicalFactor r i w‖ + log ‖k w‖ := by
    intro w hw hkw
    have := D.log_norm_eq hw (order_eq_zero (hk w hw) hkw) hr
    rw [(hk w hw).meromorphicTrailingCoeffAt_of_ne_zero hkw] at this
    rw [this]
    simp only [hsph, Int.cast_zero, zero_mul, finsum_zero, sub_zero]
    congr 1
    apply finsum_eq_sum_of_support_subset
    intro i hi
    simp only [Function.mem_support] at hi
    simp only [Finite.coe_toFinset, Function.mem_support]
    intro h
    simp [h] at hi
  have hL : InnerProductSpace.HarmonicOnNhd (fun z => log ‖h z‖) (closedBall 0 r) :=
    fun x hx => (D.analyticOnNhd x hx).harmonicAt_log_norm (D.ne_zero x hx)
  have hLs : ∀ z ∈ sphere (0:ℂ) r, log ‖h z‖ ≤ 0 := by
    intro z hz
    rw [key z (sphere_subset_closedBall hz) (hs z hz).1]
    have : ∑ i ∈ hfin.toFinset,
        (divisor k (ball 0 r) i : ℝ) * log ‖Complex.canonicalFactor r i z‖ = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      have hib : i ∈ ball (0:ℂ) r := (divisor k (ball 0 r)).supportWithinDomain (by simpa using hi)
      rw [Complex.norm_canonicalFactor_eval_circle_eq_one hib hz, log_one, mul_zero]
    rw [this, zero_add]
    exact log_nonpos (norm_nonneg _) (hs z hz).2
  have hmean : circleAverage (fun z => log ‖h z‖) 0 r = log ‖h 0‖ := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq; rwa [abs_of_pos hr]
  have hLint : CircleIntegrable (fun z => log ‖h z‖) 0 r :=
    (hL.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
  have hL0 : log ‖h 0‖ ≤ 0 := by
    rw [← hmean]
    exact circleAverage_mono_on_of_le_circle hLint (by rwa [abs_of_pos hr])
  have harnack : ∀ w ∈ ball (0:ℂ) r, (r + ‖w‖) / (r - ‖w‖) * log ‖h 0‖ ≤ log ‖h w‖ := by
    intro w hw
    have hP := hL.circleAverage_poissonKernel_smul hw
    have hwr : ‖w‖ < r := by simpa using hw
    have hPc : ContinuousOn (poissonKernel 0 w) (sphere 0 r) := by
      have : poissonKernel 0 w = fun z => (‖z‖ ^ 2 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2 := by
        ext z; simp [poissonKernel_def]
      rw [this]
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro z hz
      have hzw : z ≠ w := by
        rintro rfl
        have : ‖z‖ = r := by simpa using hz
        linarith
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzw))
    rw [← hP, ← hmean, ← smul_eq_mul, ← circleAverage_fun_smul]
    apply circleAverage_mono
    · refine ContinuousOn.circleIntegrable hr.le ?_
      simp only [smul_eq_mul]
      exact continuousOn_const.mul (hL.continuousOn.mono sphere_subset_closedBall)
    · exact (hPc.smul (hL.continuousOn.mono sphere_subset_closedBall)).circleIntegrable hr.le
    · intro z hz
      rw [abs_of_pos hr] at hz
      have h1 := re_herglotzRieszKernel_le hz hw
      simp only [sub_zero] at h1
      have h2 : poissonKernel 0 w z ≤ (r + ‖w‖) / (r - ‖w‖) := by
        rw [poissonKernel_eq_re_herglotzRieszKernel]
        simpa [herglotzRieszKernel_def] using h1
      have h3 := hLs z hz
      simp only [Pi.smul_apply', smul_eq_mul]
      nlinarith
  have hT : ∀ i ∈ hfin.toFinset, 0 ≤ (divisor k (ball 0 r) i : ℝ) ∧ 0 < ‖i‖ ∧ ‖i‖ < r := by
    intro i hi
    have hi' : divisor k (ball 0 r) i ≠ 0 := by simpa using hi
    have hib : i ∈ ball (0:ℂ) r := (divisor k (ball 0 r)).supportWithinDomain hi'
    refine ⟨?_, ?_, by simpa using hib⟩
    · exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hk.mono ball_subset_closedBall)) i
    · rw [norm_pos_iff]
      rintro rfl
      apply hi'
      rw [(hk.mono ball_subset_closedBall).meromorphicOn.divisor_apply hib,
        order_eq_zero (hk 0 h00) h0]; rfl
  refine ⟨hfin.toFinset, fun i => (divisor k (ball 0 r) i : ℝ), log ‖h 0‖, hL0, hT, ?_, ?_⟩
  · have := key 0 h00 h0
    rw [this]
    have : ∀ i ∈ hfin.toFinset, (divisor k (ball 0 r) i : ℝ) * log ‖Complex.canonicalFactor r i 0‖
        = (divisor k (ball 0 r) i : ℝ) * log (r / ‖i‖) := by
      intro i hi
      have hi0 := (hT i hi).2.1
      congr 2
      rw [Complex.canonicalFactor_apply]
      simp only [mul_zero, sub_zero, zero_sub, norm_div, norm_mul, norm_neg, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      field_simp
    rw [Finset.sum_congr rfl this]; ring
  · intro w hw hwT
    have hkw := hzero w hw hwT
    refine ⟨hkw, ?_⟩
    have := key w (ball_subset_closedBall hw) hkw
    have := harnack w hw
    linarith


lemma core {k : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hk : AnalyticOnNhd ℂ k (closedBall 0 r))
    (h0 : k 0 ≠ 0) (hs : ∀ z ∈ sphere (0:ℂ) r, k z ≠ 0 ∧ ‖k z‖ ≤ 1) (φ : ℝ → ℝ)
    (hφ : IntervalIntegrable φ volume 0 (3/5*r))
    (hφk : ∀ x ∈ Icc (0:ℝ) (3/5*r), k (-(x:ℂ)) ≠ 0 → φ x = log ‖k (-(x:ℂ))‖) :
    2 * r * log ‖k 0‖ ≤ ∫ x in (0:ℝ)..(3/5*r), φ x := by
  obtain ⟨T, m, L₀, hL, hT, h0eq, hw⟩ := decomp hr hk h0 hs
  rw [h0eq]
  apply integral_bound hr T m L₀ hL hT φ hφ
  intro x hx hxT
  have hnx : ‖(-(x:ℂ))‖ = x := by simp [abs_of_nonneg hx.1]
  have hxb : (-(x:ℂ)) ∈ ball (0:ℂ) r := by
    rw [mem_ball_zero_iff, hnx]; linarith [hx.2]
  have hxnT : (-(x:ℂ)) ∉ T := by
    intro h; exact hxT _ h hnx.symm
  obtain ⟨h1, h2⟩ := hw _ hxb hxnT
  rw [hφk x hx h1]
  rw [hnx] at h2
  exact h2

theorem main_hj (f : ℂ → ℂ) (c : ℂ) (a₀ a₁ : ℝ)
    (hf : AnalyticOnNhd ℂ f (closedBall c (5/4))) (hfc : f c ≠ 0)
    (hb : ∀ z ∈ sphere c (5/4), ‖f z‖ ≤ exp (a₀ - a₁ * (z.re - c.re))) :
    IntervalIntegrable (fun x : ℝ => log ‖f (c - x)‖) volume 0 (3/4) ∧
    3/4 * a₀ + 9/32 * a₁ - 5/2 * (a₀ - log ‖f c‖) ≤ ∫ x in (0:ℝ)..(3/4), log ‖f (c - x)‖ := by
  have hint : IntervalIntegrable (fun x : ℝ => log ‖f (c - x)‖) volume 0 (3/4) := by
    apply MeromorphicOn.intervalIntegrable_log_norm
    intro x hx
    apply AnalyticAt.meromorphicAt
    have hx' : x ∈ Icc (0:ℝ) (3/4) := by rwa [uIcc_of_le (by norm_num)] at hx
    have hmem : c - (x:ℂ) ∈ closedBall c (5/4) := by
      rw [mem_closedBall, dist_eq_norm]
      simp only [sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hx'.1]
      linarith [hx'.2]
    have h1 : AnalyticAt ℝ f (c - (x:ℂ)) := (hf _ hmem).restrictScalars
    have h2 : AnalyticAt ℝ (fun y : ℝ => c - (y:ℂ)) x :=
      analyticAt_const.fun_sub (Complex.ofRealCLM.analyticAt x)
    exact AnalyticAt.fun_comp (g := f) (f := fun y : ℝ => c - (y:ℂ)) h1 h2
  refine ⟨hint, ?_⟩
  set k : ℂ → ℂ := fun z => f (z + c) * Complex.exp (-((a₀:ℂ) - a₁ * z)) with hkdef
  have hk : AnalyticOnNhd ℂ k (closedBall 0 (5/4)) := by
    intro z hz
    have hmem : z + c ∈ closedBall c (5/4) := by simpa [dist_eq_norm] using hz
    have h2 : AnalyticAt ℂ (fun z : ℂ => z + c) z := by fun_prop
    have h1 : AnalyticAt ℂ (fun z => f (z + c)) z :=
      AnalyticAt.fun_comp (g := f) (f := fun z : ℂ => z + c) (hf _ hmem) h2
    exact h1.mul (by fun_prop)
  have hknorm : ∀ z, ‖k z‖ = ‖f (z + c)‖ * exp (-(a₀ - a₁ * z.re)) := by
    intro z; simp [hkdef, Complex.norm_exp]
  have hk0 : k 0 ≠ 0 := by simp [hkdef, hfc]
  have hlogk0 : log ‖k 0‖ = log ‖f c‖ - a₀ := by
    rw [hknorm, Real.log_mul (by simpa using hfc) (exp_pos _).ne', Real.log_exp]
    simp; ring
  have hsph : ∀ z ∈ sphere (0:ℂ) (5/4), ‖k z‖ ≤ 1 := by
    intro z hz
    have hmem : z + c ∈ sphere c (5/4) := by simpa [dist_eq_norm] using hz
    have h1 := hb _ hmem
    rw [hknorm]
    have e : (z + c).re - c.re = z.re := by simp
    rw [e] at h1
    calc ‖f (z + c)‖ * exp (-(a₀ - a₁ * z.re))
        ≤ exp (a₀ - a₁ * z.re) * exp (-(a₀ - a₁ * z.re)) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have hball : ∀ z ∈ closedBall (0:ℂ) (5/4), ‖k z‖ ≤ 1 := by
    intro z hz
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0:ℂ) (5/4)) isBounded_ball
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num)]
      exact hk.differentiableOn
    · intro w hw
      rw [frontier_ball _ (by norm_num)] at hw
      exact hsph w hw
    · rw [closure_ball _ (by norm_num)]; exact hz
  have hne := order_ne_top (r := 5/4) (by norm_num) hk hk0
  have hZfin : {z ∈ closedBall (0:ℂ) (5/4) | k z = 0}.Finite := by
    apply ((divisor k (closedBall 0 (5/4))).finiteSupport (isCompact_closedBall _ _)).subset
    intro z hz
    obtain ⟨hz, hkz⟩ := hz
    simp only [Function.mem_support]
    rw [hk.meromorphicOn.divisor_apply hz]
    intro h
    rcases WithTop.untop₀_eq_zero.mp h with h | h
    · exact ((hk z hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp h) hkz
    · exact hne ⟨z, hz⟩ h
  set φ : ℝ → ℝ := fun x => log ‖f (c - x)‖ - (a₀ + a₁ * x) with hφdef
  have hφint : IntervalIntegrable φ volume 0 (3/4) :=
    hint.sub (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hev : ∀ᶠ r in 𝓝[<] (5/4:ℝ), 2 * r * log ‖k 0‖ ≤ ∫ x in (0:ℝ)..(3/5*r), φ x := by
    have hB : (norm '' {z ∈ closedBall (0:ℂ) (5/4) | k z = 0}).Finite := hZfin.image _
    have h1 : ((norm '' {z ∈ closedBall (0:ℂ) (5/4) | k z = 0}) \ {5/4})ᶜ ∈ 𝓝 (5/4:ℝ) :=
      (hB.subset sdiff_subset).isClosed.compl_mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1,
      Ioo_mem_nhdsLT (show (0:ℝ) < 5/4 by norm_num)] with r hr1 hr2
    have hr0 : 0 < r := hr2.1
    have hr54 : r < 5/4 := hr2.2
    have hsub : closedBall (0:ℂ) r ⊆ closedBall (0:ℂ) (5/4) :=
      closedBall_subset_closedBall hr54.le
    apply core hr0 (hk.mono hsub) hk0
    · intro z hz
      have hzc : z ∈ closedBall (0:ℂ) (5/4) := hsub (sphere_subset_closedBall hz)
      refine ⟨?_, hball z hzc⟩
      intro hkz
      apply hr1
      refine ⟨⟨z, ⟨hzc, hkz⟩, by simpa using hz⟩, ?_⟩
      simp only [mem_singleton_iff]
      exact hr54.ne
    · apply hφint.mono_set
      rw [uIcc_of_le (by positivity), uIcc_of_le (by norm_num)]
      apply Icc_subset_Icc le_rfl
      linarith
    · intro x hx hkx
      have e : (-(x:ℂ)) + c = c - x := by ring
      have hfx : f (c - x) ≠ 0 := by
        intro h
        apply hkx
        simp only [hkdef, e, h, zero_mul]
      simp only [hφdef]
      rw [hknorm, e, Real.log_mul (norm_ne_zero_iff.mpr hfx) (exp_pos _).ne', Real.log_exp]
      simp
      ring
  have hlim1 : Tendsto (fun r : ℝ => 2 * r * log ‖k 0‖) (𝓝[<] (5/4:ℝ))
      (𝓝 (2 * (5/4) * log ‖k 0‖)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact (Continuous.tendsto (by fun_prop) _)
  have hlim2 : Tendsto (fun r : ℝ => ∫ x in (0:ℝ)..(3/5*r), φ x) (𝓝[<] (5/4:ℝ))
      (𝓝 (∫ x in (0:ℝ)..(3/4), φ x)) := by
    have hcont : ContinuousOn (fun b => ∫ x in (0:ℝ)..b, φ x) (uIcc 0 (3/4)) :=
      intervalIntegral.continuousOn_primitive_interval' hφint left_mem_uIcc
    have hc34 := hcont (3/4) right_mem_uIcc
    have hmap : Tendsto (fun r : ℝ => 3/5*r) (𝓝[<] (5/4:ℝ)) (𝓝[uIcc 0 (3/4)] (3/4:ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h2 : Tendsto (fun r : ℝ => 3/5*r) (𝓝 (5/4:ℝ)) (𝓝 (3/5 * (5/4))) :=
          (Continuous.tendsto (by fun_prop) _)
        rw [show (3/5 * (5/4) : ℝ) = 3/4 by norm_num] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 5/4 by norm_num)] with r hr
        rw [uIcc_of_le (by norm_num)]
        constructor <;> linarith [hr.1, hr.2]
    exact hc34.tendsto.comp hmap
  have hfinal := le_of_tendsto_of_tendsto hlim1 hlim2 hev
  have hφval : ∫ x in (0:ℝ)..(3/4), φ x
      = (∫ x in (0:ℝ)..(3/4), log ‖f (c - x)‖) - (3/4 * a₀ + 9/32 * a₁) := by
    simp only [hφdef]
    rw [intervalIntegral.integral_sub hint (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_id]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hφval, hlogk0] at hfinal
  linarith

end HJ

end

section

-- Step Firoozbakht.firoozbakht_conjecture_consequence.R3.H1.R2.H3 (LOW):
-- the punctured block from 200 to 2573599/256 with index 0 on the natural-number path:
-- 10126 sample points on the grid 1/256, of which 10118 go through the kernel checker in 183 chunks
-- and 8 are listed and certified by membership in the list. At a checked point the first
-- Riemann-Siegel approximant exceeds 5 t^(-3/4) with the sign (-1)^i.
-- Method: fixed-point arithmetic on natural numbers, evaluated by the kernel. The main sum has its
-- phases in turns at scale 2^96 from a checked table of logarithms and a cosine at scale 2^48; the
-- fixed part of a point (theta, the correction term, the margin) is in natural numbers as well.
-- The sample points were located by a floating-point survey; nothing in the proof depends on it.

open OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2
open OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.NxS


/-! Kernel definitions of the natural-number evaluator (track sign-scalar). These are the only
text of the layer a leaf must carry; every lemma about them is stated in `NxS` for arbitrary
functions with the same defining equations. Scales: `S = 2^48 = 281474976710656` for values,
`M = 2^96 = 79228162514264337593543950336` for phases in turns,
`Q = 2^128 = 340282366920938463463374607431768211456` for logarithms and for
`54157620742477409023451113735280473968 = round (Q / (2 π))`. -/

namespace Nx

/-! Cosine: `S (1 + cos (2 π u / M))` for `u < M`, within 14500. -/
def fZ (u : ℕ) : ℕ := Nat.div (Nat.mul u 221069929750889) 79228162514264337593543950336
def fW (z : ℕ) : ℕ := Nat.div (Nat.mul z z) 281474976710656
def fH (w q kS : ℕ) : ℕ := Nat.sub 281474976710656 (Nat.div (Nat.mul w q) kS)
def fC (w : ℕ) : ℕ :=
  fH w (fH w (fH w (fH w (fH w (fH w 281474976710656 37154696925806592)
    25332747903959040) 15762598695796736) 8444249301319680) 3377699720527872) 562949953421312
def fSq (d : ℕ) : ℕ := Nat.div (Nat.mul d d) 140737488355328
def fAbs (b : ℕ) : ℕ := Nat.add (Nat.sub b 281474976710656) (Nat.sub 281474976710656 b)
def fcos (u : ℕ) : ℕ := fSq (fAbs (fSq (fAbs (fSq (fC (fW (fZ u)))))))

/-! Square root candidate: eighteen Newton steps from a guess above the root. The result is never
trusted: `finCore` checks `(r - 1)^2 ≤ n < (r + 1)^2`. -/
def nwt (n x : ℕ) : ℕ := Nat.div (Nat.add x (Nat.div n x)) 2
def nsq (n g : ℕ) : ℕ :=
  nwt n (nwt n (nwt n (nwt n (nwt n (nwt n (nwt n (nwt n (nwt n (nwt n (nwt n (nwt n (nwt n (nwt n
    (nwt n (nwt n (nwt n (nwt n g)))))))))))))))))

/-! The fixed part of a point `t = T / D`: floor of `√(t/2π)`, correction term, margin, and the
final comparison, given bounds `L - B ≤ S sum ≤ H - B` for the main sum. -/
def pX (T D : ℕ) : ℕ :=
  Nat.div (Nat.mul T 54157620742477409023451113735280473968) (Nat.mul D 1208925819614629174706176)
def pU1 (A N : ℕ) : ℕ := Nat.mul (Nat.sub A (Nat.mul N 281474976710656)) 281474976710656
def pU2 (A N : ℕ) : ℕ :=
  Nat.mul (Nat.sub (Nat.add (Nat.div (Nat.mul (Nat.sub A (Nat.mul N 281474976710656))
    (Nat.sub A (Nat.mul N 281474976710656))) 281474976710656) 263882790666240)
    (Nat.sub A (Nat.mul N 281474976710656))) 281474976710656
def cLo (R d1 d2 : ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.div 79228162514264337593543950336 (Nat.add R 11))
    (Nat.div (Nat.mul (Nat.sub d2 15000) 281474976710656) (Nat.add d1 15000))) 281474976710656
def cHi (R d1 d2 : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.mul (Nat.add (Nat.div 79228162514264337593543950336 (Nat.sub R 11)) 1)
    (Nat.add (Nat.div (Nat.mul (Nat.add d2 15000) 281474976710656) (Nat.sub d1 15000)) 1))
    281474976710656) 1
def mHi (A R : ℕ) : ℕ :=
  Nat.add (Nat.div 31385508676933403819178947116038332080511777222320172564480
    (Nat.mul 1117055350605000 (Nat.mul (Nat.sub A 10) (Nat.sub R 11)))) 1
def finCore (X A R b1 b2 N L H B : ℕ) (sg : Bool) : Bool :=
  and (Nat.ble 281474976710665 X)
  (and (Nat.ble 1 A)
  (and (Nat.ble (Nat.mul (Nat.sub A 1) (Nat.sub A 1)) (Nat.mul X 281474976710656))
  (and (Nat.blt (Nat.mul X 281474976710656) (Nat.mul (Nat.add A 1) (Nat.add A 1)))
  (and (Nat.ble (Nat.add (Nat.mul N 281474976710656) 10) A)
  (and (Nat.blt (Nat.add A 10) (Nat.mul (Nat.add N 1) 281474976710656))
  (and (or (and (Nat.blt 281474976725656 b1) (Nat.blt 281474976725656 b2))
           (and (Nat.blt (Nat.add b1 15000) 281474976710656) (Nat.blt (Nat.add b2 15000) 281474976710656)))
  (and (Nat.blt 11 R)
  (and (Nat.ble (Nat.mul (Nat.sub R 1) (Nat.sub R 1)) (Nat.mul A 281474976710656))
  (and (Nat.blt (Nat.mul A 281474976710656) (Nat.mul (Nat.add R 1) (Nat.add R 1)))
    (cond sg
      (cond (Nat.beq (Nat.mod N 2) 1)
        (Nat.blt (Nat.add (mHi A R) (Nat.mul 2 B))
          (Nat.add (Nat.mul 2 L) (cLo R (fAbs b1) (fAbs b2))))
        (Nat.blt (Nat.add (Nat.add (mHi A R) (Nat.mul 2 B)) (cHi R (fAbs b1) (fAbs b2)))
          (Nat.mul 2 L)))
      (cond (Nat.beq (Nat.mod N 2) 1)
        (Nat.blt (Nat.add (Nat.add (mHi A R) (Nat.mul 2 H)) (cHi R (fAbs b1) (fAbs b2)))
          (Nat.mul 2 B))
        (Nat.blt (Nat.add (mHi A R) (Nat.mul 2 H))
          (Nat.add (Nat.mul 2 B) (cLo R (fAbs b1) (fAbs b2)))))))))))))))
def finB (X A N L H B : ℕ) (sg : Bool) : Bool :=
  finCore X A (nsq (Nat.mul A 281474976710656) (Nat.div (Nat.add A 281474976710656) 2))
    (fcos (pU1 A N)) (fcos (pU2 A N)) N L H B sg
def fin (T D N L H B : ℕ) (sg : Bool) : Bool :=
  and (Nat.ble T (Nat.mul D 33554432))
    (finB (pX T D) (nsq (Nat.mul (pX T D) 281474976710656)
      (Nat.div (Nat.add (pX T D) 281474976710656) 2)) N L H B sg)

/-! Logarithm: `Q log (p / q)` for `q ≤ p ≤ 2 q`, by 24 terms of the `artanh` series in Horner
form. -/
def lnA (a2 b2 c h : ℕ) : ℕ := Nat.add c (Nat.div (Nat.mul h a2) b2)
def lnH (a2 b2 : ℕ) : ℕ :=
  lnA a2 b2 340282366920938463463374607431768211456 (lnA a2 b2 113427455640312821154458202477256070485 (lnA a2 b2 68056473384187692692674921486353642291 (lnA a2 b2 48611766702991209066196372490252601636 (lnA a2 b2 37809151880104273718152734159085356828 (lnA a2 b2 30934760629176223951215873402888019223 (lnA a2 b2 26175566686226035651028815956289862419 (lnA a2 b2 22685491128062564230891640495451214097 (lnA a2 b2 20016609818878733144904388672456953615 (lnA a2 b2 17909598258996761234914453022724642708 (lnA a2 b2 16203922234330403022065457496750867212 (lnA a2 b2 14794885518301672324494548149207313541 (lnA a2 b2 13611294676837538538534984297270728458 (lnA a2 b2 12603050626701424572717578053028452276 (lnA a2 b2 11733874721411671153909469221785110739 (lnA a2 b2 10976850545836724627850793788121555208 (lnA a2 b2 10311586876392074650405291134296006407 (lnA a2 b2 9722353340598241813239274498050520327 (lnA a2 b2 9196820727592931444956070471128870579 (lnA a2 b2 8725188895408678550342938652096620806 (lnA a2 b2 8299569924900938133253039205652883206 (lnA a2 b2 7913543416766010778218014126320190964 (lnA a2 b2 7561830376020854743630546831817071365 (lnA a2 b2 7240050360019967307731374626207834286 0)))))))))))))))))))))))
def lnQ (p q : ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.mul 2 (Nat.sub p q)) (lnH (Nat.mul (Nat.sub p q) (Nat.sub p q))
    (Nat.mul (Nat.add p q) (Nat.add p q)))) (Nat.add p q)
/-- The two logarithm constants of a file: `Q log 2` and `Q log (π / 2)` (lower end). -/
def cstOK (ln2 lp : ℕ) : Bool :=
  and (Nat.beq ln2 (lnQ 2 1)) (Nat.beq lp (lnQ 314159265358979323846 200000000000000000000))

/-! Phase: `Q (log (t / 2π) - 1)` for `D 2^e ≤ T ≤ D 2^(e+1)`, and `θ(t) / 2π` modulo 1 at scale
`M`. -/
def pLg (T D e ln2 lp : ℕ) : ℕ :=
  Nat.sub (Nat.add (lnQ T (Nat.mul D (Nat.pow 2 e))) (Nat.mul e ln2))
    (Nat.add (Nat.add (Nat.mul 2 ln2) lp) 340282366920938463463374607431768211456)
def pTh (T D lg : ℕ) : ℕ :=
  Nat.mod (Nat.add (Nat.add (Nat.div (Nat.mul (Nat.mul T 54157620742477409023451113735280473968) lg)
      (Nat.mul D 2923003274661805836407369665432566039311865085952))
    74276402357122816493947453440)
    (Nat.div (Nat.mul D 54157620742477409023451113735280473968) (Nat.mul T 206158430208)))
    79228162514264337593543950336

/-! The table: row `n` is `(-M log n / (2 π D) mod M, round (S / √n))`. The first entry is
recomputed, the second is checked by squaring. -/
def eRow (D ln2 n k pw : ℕ) : ℕ :=
  Nat.sub 79228162514264337593543950336 (Nat.mod (Nat.div
    (Nat.mul (Nat.add (lnQ n pw) (Nat.mul k ln2)) 54157620742477409023451113735280473968)
    (Nat.mul D 1461501637330902918203684832716283019655932542976)) 79228162514264337593543950336)
def rowOK (D ln2 n k pw : ℕ) (r : ℕ × ℕ) : Bool :=
  and (Nat.beq r.1 (eRow D ln2 n k pw))
  (and (Nat.ble 1 r.2)
  (and (Nat.ble (Nat.mul (Nat.mul (Nat.sub r.2 1) (Nat.sub r.2 1)) n) 79228162514264337593543950336)
       (Nat.ble 79228162514264337593543950336 (Nat.mul (Nat.mul (Nat.add r.2 1) (Nat.add r.2 1)) n))))
/-- `tabOK D ln2 l n k pw`: the rows of `l` are those of `n, n + 1, …`; `pw = 2^k ≤ n < 2 pw`. -/
noncomputable def tabOK (D ln2 : ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun r _ ih n k pw => and (rowOK D ln2 n k pw r)
      (cond (Nat.beq (Nat.add n 1) (Nat.mul 2 pw))
        (ih (Nat.add n 1) (Nat.add k 1) (Nat.mul 2 pw)) (ih (Nat.add n 1) k pw))) l

/-! The main sum over the first `k` rows: `(∑ fcos(u_n) w_n, ∑ w_n)`, `u_n = (th + T e_n) mod M`. -/
noncomputable def fsum (th T : ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun _ => (0, 0))
    (fun r _ ih k => Nat.rec (motive := fun _ => ℕ × ℕ) (0, 0)
      (fun k' _ =>
        (Nat.add (Nat.mul (fcos (Nat.mod (Nat.add th (Nat.mul T r.1))
            79228162514264337593543950336)) r.2) (ih k').1,
          Nat.add r.2 (ih k').2)) k) l

/-! One point, and a chunk of points `T, T + 1 + δ_0, …` with the gaps packed in 12-bit fields. -/
def errB (N w : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.mul 17000 w) 281474976710656) (Nat.add (Nat.mul 8 N) 2)
def ptB (T D N : ℕ) (sg : Bool) (vw : ℕ × ℕ) : Bool :=
  fin T D N (Nat.div vw.1 281474976710656)
    (Nat.add (Nat.div vw.1 281474976710656) (Nat.add (Nat.mul 2 (errB N vw.2)) 1))
    (Nat.add vw.2 (errB N vw.2)) sg
noncomputable def ptOK (T D e N ln2 lp : ℕ) (tab : List (ℕ × ℕ)) (sg : Bool) : Bool :=
  and (Nat.ble (Nat.mul D (Nat.pow 2 e)) T)
  (and (Nat.ble T (Nat.mul D (Nat.pow 2 (Nat.add e 1))))
    (ptB T D N sg (fsum (pTh T D (pLg T D e ln2 lp)) T tab N)))
noncomputable def chunk (D e N ln2 lp : ℕ) (tab : List (ℕ × ℕ)) (Tend k : ℕ) : ℕ → ℕ → Bool → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool → Bool)
    (fun T _ _ => and (Nat.beq T Tend)
      (and (Nat.ble 5 e) (and (Nat.ble e 24) (Nat.ble N (List.length tab)))))
    (fun _ ih T ds sg => and (ptOK T D e N ln2 lp tab sg)
      (ih (Nat.add (Nat.add T 1) (Nat.mod ds 4096)) (Nat.div ds 4096) (not sg))) k

/-! The sign condition of the block statement at a height `q` with running index `j`, and the
validity of a table `l` whose first row belongs to `n` (tolerance `ρ` for the first entries). -/
def RSc (q : ℚ) (j : ℕ) : Prop :=
  (let t : ℝ := (q : ℝ)
   let a : ℝ := √(t/(2*Real.pi))
   let p : ℝ := a - ⌊a⌋₊
   5 * t^(-(3/4:ℝ)) < (-1:ℝ)^j *
    (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
        Real.cos (t/2*Real.log (t/(2*Real.pi)) - t/2 - Real.pi/8 + 1/(48*t) - t*Real.log n) / √n
     + (-1)^(⌊a⌋₊+1) * (t/(2*Real.pi))^(-(1/4:ℝ)) * (Real.cos (2*Real.pi*(p^2 - p - 1/16)) / Real.cos (2*Real.pi*p))))
def TabV (D : ℕ) (ρ : ℝ) (n : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  ∀ (i : ℕ) (hi : i < l.length),
    (∃ j : ℤ, |((l[i]).1 : ℝ) + 79228162514264337593543950336
      * (Real.log ((n + i : ℕ) : ℝ) / (2 * Real.pi * D)) - j * 79228162514264337593543950336|
      ≤ ρ) ∧
    |((l[i]).2 : ℝ) - 281474976710656 / √((n + i : ℕ) : ℝ)| ≤ 1

end Nx


/-! The low range (track sign-scalar): the two instance lines for the hosted lemmas, then the
lemmas about the kernel definitions of `NxDefs.lean`: logarithm and phase, table, main sum, points,
chunks of points and blocks. Only the low-range part of the first bulk leaf calls them, so they
travel with that leaf, after its definitions, and are stated about those definitions. -/

namespace Nx

def fcos_ok := NxS.fcos_spec (fH := fH) (fun _ _ _ => rfl) (fZ := fZ) (fun _ => rfl) (fW := fW)
  (fun _ => rfl) (fC := fC) (fun _ => rfl) (fSq := fSq) (fun _ => rfl) (fAbs := fAbs) (fun _ => rfl)
  (fcos := fcos) (fun _ => rfl)
def fin_ok {T D N L H B : ℕ} {sg : Bool} {sum : ℝ} (hT : 0 < T) (hD : 0 < D)
    (h : fin T D N L H B sg = true) (hlo : (L : ℝ) - B ≤ 281474976710656 * sum)
    (hhi : 281474976710656 * sum ≤ (H : ℝ) - B) :=
  NxS.fin_sound (nsq := nsq) fcos_ok (fAbs := fAbs) (fun _ => rfl) (pX := pX) (fun _ _ => rfl)
    (pU1 := pU1) (fun _ _ => rfl) (pU2 := pU2) (fun _ _ => rfl) (cLo := cLo) (fun _ _ _ => rfl)
    (cHi := cHi) (fun _ _ _ => rfl) (mHi := mHi) (fun _ _ => rfl) (finCore := finCore)
    (fun _ _ _ _ _ _ _ _ _ _ => rfl) (finB := finB) (fun _ _ _ _ _ _ _ => rfl) (fin := fin)
    (fun _ _ _ _ _ _ _ => rfl) hT hD h hlo hhi

end Nx

namespace NxS

open Real Nx

theorem rA (a b : ℕ) : Nat.add a b = a + b := rfl
theorem rS (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem rM (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem rD (a b : ℕ) : Nat.div a b = a / b := rfl
theorem rR (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem rP (a b : ℕ) : Nat.pow a b = a ^ b := rfl

/-! The logarithm: 24 terms of the `artanh` series in Horner form, at scale `Q = 2^128`. -/

/-- One Horner step of the series in natural numbers. -/
theorem ln_step {Qn a2 b2 h : ℕ} {s : ℝ} (j : ℕ) (hb : 0 < b2) (h9 : 9 * a2 ≤ b2)
    (hh : |(h : ℝ) - Qn * s| ≤ 3) :
    |((Qn / (2 * j + 1) + h * a2 / b2 : ℕ) : ℝ)
      - Qn * (1 / (2 * (j : ℝ) + 1) + (a2 : ℝ) / b2 * s)| ≤ 3 := by
  have hb' : (0 : ℝ) < b2 := by exact_mod_cast hb
  have h9' : (9 : ℝ) * a2 ≤ b2 := by exact_mod_cast h9
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (a2 : ℝ) / b2 := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := hy ▸ div_nonneg (Nat.cast_nonneg a2) hb'.le
  have hy9 : y ≤ 1 / 9 := by rw [hy, div_le_iff₀ hb']; linarith only [h9']
  obtain ⟨c1, c2⟩ := nat_div_bounds Qn (2 * j + 1) (Nat.succ_pos _)
  obtain ⟨u1, u2⟩ := nat_div_bounds (h * a2) b2 hb
  obtain ⟨m1, m2⟩ := abs_le.mp hh
  push_cast at c1 c2 u1 u2 ⊢
  rw [mul_div_assoc, ← hy] at u1 u2
  rw [← hy, mul_add, mul_one_div, abs_le]
  have p1 := mul_nonneg hy0 (sub_nonneg.mpr m2)
  have p2 := mul_nonneg hy0 (sub_nonneg.mpr m1)
  constructor <;> linarith only [c1, c2, u1, u2, p1, p2, hy9]

/-- `lnQ p q` is `Q log (p / q)` within `3199487971962739` (about `2^51.5`), for `q ≤ p ≤ 2 q`. -/
theorem lnQ_spec {p q : ℕ} (hq : 0 < q) (hqp : q ≤ p) (hp2 : p ≤ 2 * q) :
    |(lnQ p q : ℝ) - 340282366920938463463374607431768211456 * log ((p : ℝ) / q)|
      ≤ 3199487971962739 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hqp' : (q : ℝ) ≤ p := by exact_mod_cast hqp
  have hp2' : (p : ℝ) ≤ 2 * q := by exact_mod_cast hp2
  have hpq : 0 < p + q := by omega
  have hpq' : (0 : ℝ) < (p : ℝ) + q := by linarith only [hq', hqp']
  have hb := Nat.mul_pos hpq hpq
  have h9 : 9 * ((p - q) * (p - q)) ≤ (p + q) * (p + q) := by
    have h3 : 3 * (p - q) ≤ p + q := by omega
    nlinarith only [Nat.mul_le_mul h3 h3]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((p : ℝ) - q) / ((p : ℝ) + q) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ div_nonneg (by linarith only [hqp']) hpq'.le
  have hx3 : x ≤ 1 / 3 := by rw [hx, div_le_iff₀ hpq']; linarith only [hp2', hq']
  have e1 : ((p - q : ℕ) : ℝ) / ((p + q : ℕ) : ℝ) = x := by
    rw [Nat.cast_sub hqp, Nat.cast_add, hx]
  have e2 : (((p - q) * (p - q) : ℕ) : ℝ) / (((p + q) * (p + q) : ℕ) : ℝ) = x ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_mul, ← e1]
    ring
  have s : |((0 : ℕ) : ℝ) - (340282366920938463463374607431768211456 : ℕ) * (0 : ℝ)| ≤ 3 := by
    norm_num
  replace s := ln_step 0 hb h9 (ln_step 1 hb h9 (ln_step 2 hb h9 (ln_step 3 hb h9 (ln_step 4 hb h9 (ln_step 5 hb h9 (ln_step 6 hb h9 (ln_step 7 hb h9 (ln_step 8 hb h9 (ln_step 9 hb h9 (ln_step 10 hb h9 (ln_step 11 hb h9 (ln_step 12 hb h9 (ln_step 13 hb h9 (ln_step 14 hb h9 (ln_step 15 hb h9 (ln_step 16 hb h9 (ln_step 17 hb h9 (ln_step 18 hb h9 (ln_step 19 hb h9 (ln_step 20 hb h9 (ln_step 21 hb h9 (ln_step 22 hb h9 (ln_step 23 hb h9 (s))))))))))))))))))))))))
  obtain ⟨S, hS, hxS⟩ : ∃ S : ℝ,
      |(lnH ((p - q) * (p - q)) ((p + q) * (p + q)) : ℝ)
        - (340282366920938463463374607431768211456 : ℕ) * S| ≤ 3
      ∧ x * S = ∑ i ∈ Finset.range 24, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1) :=
    ⟨_, by
      exact s, by
      rw [e2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      push_cast
      ring⟩
  have hxy : (1 + x) / (1 - x) = (p : ℝ) / q := by
    have h1 : 1 + x = 2 * p / ((p : ℝ) + q) := by rw [hx]; field_simp; ring
    have h2 : 1 - x = 2 * q / ((p : ℝ) + q) := by rw [hx]; field_simp; ring
    rw [h1, h2]
    field_simp
  have hL := sum_range_sub_log_div_le (x := x) (by rw [abs_of_nonneg hx0]; linarith only [hx3]) 24
  rw [hxy, ← hxS, abs_of_nonneg hx0] at hL
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (1 / 3 : ℝ) ^ (49 : ℕ) := ⟨_, rfl⟩
  have ht : x ^ (2 * 24 + 1) / (1 - x ^ 2) ≤ τ / (8 / 9) := by
    have h2 : x ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx3 2
    rw [hτ]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hx0 hx3 _) (by norm_num)
      (by norm_num at h2 ⊢; linarith only [h2])
  have hnum : (340282366920938463463374607431768211456 : ℝ) * (9 / 4 * τ) + 3
      ≤ 3199487971962739 := by
    rw [hτ]
    norm_num
  obtain ⟨f1, f2⟩ :=
    nat_div_bounds (2 * (p - q) * lnH ((p - q) * (p - q)) ((p + q) * (p + q))) (p + q) hpq
  change ((lnQ p q : ℕ) : ℝ) ≤ _ at f1
  change _ < ((lnQ p q : ℕ) : ℝ) + 1 at f2
  obtain ⟨Hn, hHn⟩ : ∃ Hn : ℝ, Hn = (lnH ((p - q) * (p - q)) ((p + q) * (p + q)) : ℝ) := ⟨_, rfl⟩
  have ev : ((2 * (p - q) * lnH ((p - q) * (p - q)) ((p + q) * (p + q)) : ℕ) : ℝ) / ((p + q : ℕ) : ℝ)
      = 2 * (x * Hn) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← e1, hHn]
    ring
  rw [ev] at f1 f2
  rw [← hHn] at hS
  obtain ⟨m1, m2⟩ := abs_le.mp hS
  obtain ⟨l1, l2⟩ := abs_le.mp hL
  have p1 := mul_nonneg hx0 (sub_nonneg.mpr m2)
  have p2 := mul_nonneg hx0 (sub_nonneg.mpr m1)
  push_cast at p1 p2
  rw [abs_le]
  constructor <;> linarith only [f1, f2, p1, p2, l1, l2, ht, hnum, hx3]


/-! The two logarithm constants of a file and the phase. -/

theorem i2pq_bound :
    |(54157620742477409023451113735280473968 : ℝ) / 340282366920938463463374607431768211456
      - 1 / (2 * π)| ≤ 1 / 1180591620717411303424 := by
  have e : (54157620742477409023451113735280473968 : ℝ) / 340282366920938463463374607431768211456
      - 1 / (2 * π) = ((54157620742477409023451113735280473968 : ℝ) / 1208925819614629174706176
        - 281474976710656 / (2 * π)) / 281474976710656 := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 281474976710656), div_le_iff₀ (by norm_num)]
  exact i2p_bound.trans (by norm_num)

theorem log_pi_half :
    0 ≤ log (π / 2) - log ((314159265358979323846 : ℝ) / 200000000000000000000) ∧
    log (π / 2) - log ((314159265358979323846 : ℝ) / 200000000000000000000)
      ≤ 1 / 314159265358979323846 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hr : (0 : ℝ) < (314159265358979323846 : ℝ) / 200000000000000000000 := by norm_num
  have hp : (0 : ℝ) < π / 2 := by linarith [Real.pi_pos]
  rw [← Real.log_div hp.ne' hr.ne']
  have e : π / 2 / ((314159265358979323846 : ℝ) / 200000000000000000000)
      = π * (100000000000000000000 / 314159265358979323846) := by
    field_simp
    ring
  rw [e]
  have g1 : 1 ≤ π * (100000000000000000000 / 314159265358979323846 : ℝ) := by
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num)]
    linarith
  have g2 : π * (100000000000000000000 / 314159265358979323846 : ℝ)
      ≤ 1 + 1 / 314159265358979323846 := by
    rw [← mul_div_assoc, div_le_iff₀ (by norm_num)]
    linarith
  constructor
  · exact Real.log_nonneg g1
  · have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos g1)
    linarith

/-- `Q (log (t / 2π) - 1)` from the three logarithms, `t = T / D`, `D 2^e ≤ T`. -/
theorem lg_real {T D e ln2 lp l0 : ℕ} (hD : 0 < D) (he5 : 5 ≤ e) (he : e ≤ 25) (hlo : D * 2 ^ e ≤ T)
    (h0 : |(l0 : ℝ) - 340282366920938463463374607431768211456 *
      log ((T : ℝ) / ((D * 2 ^ e : ℕ) : ℝ))| ≤ 3199487971962739)
    (h2 : |(ln2 : ℝ) - 340282366920938463463374607431768211456 * log 2| ≤ 3199487971962739)
    (hp : |(lp : ℝ) - 340282366920938463463374607431768211456 * log (π / 2)| ≤ 1086351902821510921) :
    2 * ln2 + lp + 340282366920938463463374607431768211456 ≤ l0 + e * ln2 ∧
    |((l0 + e * ln2 - (2 * ln2 + lp + 340282366920938463463374607431768211456) : ℕ) : ℝ)
      - 340282366920938463463374607431768211456 *
        (log ((T : ℝ) / D / (2 * π)) - 1)| ≤ 1179137054008430352 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hpw : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hT : 0 < T := lt_of_lt_of_le (Nat.mul_pos hD (Nat.two_pow_pos e)) hlo
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  have a0 := abs_le.mp h0
  push_cast at a0
  have a2 := abs_le.mp h2
  have ap := abs_le.mp hp
  have hl2 := Real.log_two_gt_d9
  have hlp : log (π / 2) ≤ π / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have he5' : (5 : ℝ) ≤ e := by exact_mod_cast he5
  have he' : (e : ℝ) ≤ 25 := by exact_mod_cast he
  have hln2 : (0 : ℝ) ≤ ln2 := Nat.cast_nonneg ln2
  have hl0 : (0 : ℝ) ≤ l0 := Nat.cast_nonneg l0
  have hprod : (5 : ℝ) * ln2 ≤ e * ln2 := mul_le_mul_of_nonneg_right he5' hln2
  have hle : 2 * ln2 + lp + 340282366920938463463374607431768211456 ≤ l0 + e * ln2 := by
    have h : ((2 * ln2 + lp + 340282366920938463463374607431768211456 : ℕ) : ℝ)
        ≤ ((l0 + e * ln2 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  refine ⟨hle, ?_⟩
  rw [Nat.cast_sub hle]
  push_cast
  have elog : log ((T : ℝ) / D / (2 * π))
      = log ((T : ℝ) / (D * 2 ^ e)) + e * log 2 - 2 * log 2 - log (π / 2) := by
    have e1 : (T : ℝ) / D / (2 * π) = (T : ℝ) / (D * 2 ^ e) * 2 ^ e / (2 ^ 2 * (π / 2)) := by
      field_simp
    rw [e1, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [elog]
  have d1 : (e : ℝ) * ((ln2 : ℝ) - 340282366920938463463374607431768211456 * log 2)
      ≤ 25 * 3199487971962739 :=
    (mul_le_mul_of_nonneg_left a2.2 (by linarith)).trans
      (mul_le_mul_of_nonneg_right he' (by norm_num))
  have d2 : -(25 * 3199487971962739 : ℝ)
      ≤ (e : ℝ) * ((ln2 : ℝ) - 340282366920938463463374607431768211456 * log 2) := by
    have h := mul_le_mul_of_nonneg_left a2.1 (by linarith : (0 : ℝ) ≤ e)
    have h' : (e : ℝ) * (-3199487971962739) ≥ 25 * (-3199487971962739) := by
      have := mul_le_mul_of_nonneg_right he' (by norm_num : (0 : ℝ) ≤ 3199487971962739)
      linarith
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- The phase `θ(t) / 2π` at scale `M`, in real terms. -/
theorem th_core {t u v l Mr ev : ℝ} (hM : 0 < Mr) (ht0 : 0 < t) (ht : t ≤ 33554432)
    (hl0 : 0 ≤ l) (hl : l ≤ 16) (hu : |u - 1 / (2 * π)| ≤ 1 / 1180591620717411303424)
    (hv : |v - l| ≤ ev) (hev : ev ≤ 1) :
    |t * (Mr / 2) * u * v - Mr * (t * l / (4 * π))|
      ≤ Mr * 16777216 * (17 / 1180591620717411303424 + ev / 6) := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have e : t * (Mr / 2) * u * v - Mr * (t * l / (4 * π))
      = t * (Mr / 2) * ((u - 1 / (2 * π)) * v + 1 / (2 * π) * (v - l)) := by
    field_simp
    ring
  have hvabs : |v| ≤ 17 := by
    have a := abs_le.mp hv
    rw [abs_le]
    constructor <;> linarith
  have h1 : |(u - 1 / (2 * π)) * v| ≤ 1 / 1180591620717411303424 * 17 := by
    rw [abs_mul]
    exact mul_le_mul hu hvabs (abs_nonneg _) (by norm_num)
  have h6 : 1 / (2 * π) ≤ 1 / 6 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have h2 : |1 / (2 * π) * (v - l)| ≤ 1 / 6 * ev := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul h6 hv (abs_nonneg _) (by norm_num)
  have h3 : |(u - 1 / (2 * π)) * v + 1 / (2 * π) * (v - l)|
      ≤ 17 / 1180591620717411303424 + ev / 6 := by
    refine (abs_add_le _ _).trans ?_
    linarith
  rw [e, abs_mul, abs_of_pos (by positivity)]
  have h4 : t * (Mr / 2) ≤ Mr * 16777216 := by
    have := mul_le_mul_of_nonneg_right ht (by linarith : (0 : ℝ) ≤ Mr / 2)
    linarith
  exact mul_le_mul h4 h3 (abs_nonneg _) (by positivity)


/-- The two logarithm constants of a file. -/
theorem cst_spec {ln2 lp : ℕ} (h2 : ln2 = lnQ 2 1)
    (hp : lp = lnQ 314159265358979323846 200000000000000000000) :
    |(ln2 : ℝ) - 340282366920938463463374607431768211456 * log 2| ≤ 3199487971962739 ∧
    |(lp : ℝ) - 340282366920938463463374607431768211456 * log (π / 2)| ≤ 1086351902821510921 := by
  subst h2 hp
  constructor
  · have h := lnQ_spec (p := 2) (q := 1) (by decide) (by decide) (by decide)
    rwa [Nat.cast_ofNat, Nat.cast_one, div_one] at h
  · have h := lnQ_spec (p := 314159265358979323846) (q := 200000000000000000000) (by decide) (by decide)
      (by decide)
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at h
    obtain ⟨g1, g2⟩ := log_pi_half
    have a := abs_le.mp h
    have g3 : (340282366920938463463374607431768211456 : ℝ) * (log (π / 2)
        - log ((314159265358979323846 : ℝ) / 200000000000000000000)) ≤ 1083152414849548182 :=
      (mul_le_mul_of_nonneg_left g2 (by norm_num)).trans (by norm_num)
    have g4 : (0 : ℝ) ≤ 340282366920938463463374607431768211456 * (log (π / 2)
        - log ((314159265358979323846 : ℝ) / 200000000000000000000)) :=
      mul_nonneg (by norm_num) g1
    rw [abs_le]
    constructor <;> linarith [a.1, a.2]

/-- The phase of a point `t = T / D` with `D 2^e ≤ T ≤ D 2^(e+1)`, `5 ≤ e ≤ 24`: the value is
`θ(t) / 2π` modulo 1 at scale `M`, within `19907965836303548` (about `2^54`). -/
theorem phase_spec {T D e ln2 lp : ℕ} (hD : 0 < D) (he5 : 5 ≤ e) (he : e ≤ 24)
    (hlo : D * 2 ^ e ≤ T) (hhi : T ≤ D * 2 ^ (e + 1))
    (h2 : |(ln2 : ℝ) - 340282366920938463463374607431768211456 * log 2| ≤ 3199487971962739)
    (hp : |(lp : ℝ) - 340282366920938463463374607431768211456 * log (π / 2)| ≤ 1086351902821510921) :
    pTh T D (pLg T D e ln2 lp) < 79228162514264337593543950336 ∧
    ∃ j : ℤ, |(pTh T D (pLg T D e ln2 lp) : ℝ) - 79228162514264337593543950336 *
      (((T : ℝ) / D / 2 * log ((T : ℝ) / D / (2 * π)) - (T : ℝ) / D / 2 - π / 8
        + 1 / (48 * ((T : ℝ) / D))) / (2 * π) - j)| ≤ 19907965836303548 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hpw : 0 < D * 2 ^ e := Nat.mul_pos hD (Nat.two_pow_pos e)
  have hT : 0 < T := lt_of_lt_of_le hpw hlo
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  have hhi' : T ≤ 2 * (D * 2 ^ e) := by
    calc T ≤ D * 2 ^ (e + 1) := hhi
      _ = 2 * (D * 2 ^ e) := by rw [pow_succ]; ring
  have h0 := lnQ_spec hpw hlo hhi'
  obtain ⟨hle, hlg⟩ := lg_real hD he5 (he.trans (by decide)) hlo h0 h2 hp
  change |((pLg T D e ln2 lp : ℕ) : ℝ) - _| ≤ _ at hlg
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  have hlo' : ((D * 2 ^ e : ℕ) : ℝ) ≤ T := by exact_mod_cast hlo
  have hhic : (T : ℝ) ≤ ((D * 2 ^ (e + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
  push_cast at hlo' hhic
  set t : ℝ := (T : ℝ) / D with ht
  have ht1 : (2 : ℝ) ^ e ≤ t := by rw [ht, le_div_iff₀ hD']; linarith
  have ht2 : t ≤ (2 : ℝ) ^ (e + 1) := by rw [ht, div_le_iff₀ hD']; linarith
  have hp5 : (2 : ℝ) ^ 5 ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) he5
  have hp25 : (2 : ℝ) ^ (e + 1) ≤ 2 ^ 25 := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at hp5 hp25
  have ht32 : (32 : ℝ) ≤ t := by linarith
  have ht25 : t ≤ 33554432 := by linarith
  have ht0 : 0 < t := by linarith
  have hx4 : (2 : ℝ) ^ 2 ≤ t / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]; norm_num; linarith
  have hx23 : t / (2 * π) ≤ (2 : ℝ) ^ 23 := by
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  set l : ℝ := log (t / (2 * π)) - 1 with hl
  have hl0 : 0 ≤ l := by
    have h := Real.log_le_log (by norm_num) hx4
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  have hl16 : l ≤ 16 := by
    have h := Real.log_le_log (by positivity) hx23
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_lt_d9]
  have hu := i2pq_bound
  set lg : ℕ := pLg T D e ln2 lp with hlgdef
  have hv : |(lg : ℝ) / 340282366920938463463374607431768211456 - l|
      ≤ 1179137054008430352 / 340282366920938463463374607431768211456 := by
    have e : (lg : ℝ) / 340282366920938463463374607431768211456 - l
        = ((lg : ℝ) - 340282366920938463463374607431768211456 * l)
          / 340282366920938463463374607431768211456 := by field_simp
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 340282366920938463463374607431768211456)]
    exact div_le_div_of_nonneg_right hlg (by norm_num)
  have hcore := th_core (Mr := 79228162514264337593543950336) (by norm_num) ht0 ht25 hl0 hl16 hu hv
    (by norm_num)
  simp only [pTh, rA, rM, rD, rR]
  obtain ⟨f1, f2⟩ := nat_div_bounds (T * 54157620742477409023451113735280473968 * lg)
    (D * 2923003274661805836407369665432566039311865085952) (by positivity)
  obtain ⟨g1, g2⟩ := nat_div_bounds (D * 54157620742477409023451113735280473968) (T * 206158430208)
    (by positivity)
  set A1 : ℕ := T * 54157620742477409023451113735280473968 * lg
    / (D * 2923003274661805836407369665432566039311865085952) with hA1
  set A2 : ℕ := D * 54157620742477409023451113735280473968 / (T * 206158430208) with hA2
  push_cast at f1 f2 g1 g2
  have e1 : (T : ℝ) * 54157620742477409023451113735280473968 * lg
      / (D * 2923003274661805836407369665432566039311865085952)
      = t * (79228162514264337593543950336 / 2)
        * (54157620742477409023451113735280473968 / 340282366920938463463374607431768211456)
        * (lg / 340282366920938463463374607431768211456) := by
    rw [ht]; field_simp; ring
  have e2 : (D : ℝ) * 54157620742477409023451113735280473968 / (T * 206158430208)
      = 79228162514264337593543950336 * (1 / (48 * t))
        * (54157620742477409023451113735280473968 / 340282366920938463463374607431768211456) := by
    rw [ht]; field_simp; ring
  rw [e1] at f1 f2
  rw [e2] at g1 g2
  have hA2' : |(79228162514264337593543950336 : ℝ) * (1 / (48 * t))
        * (54157620742477409023451113735280473968 / 340282366920938463463374607431768211456)
      - 79228162514264337593543950336 * (1 / (48 * t)) * (1 / (2 * π))| ≤ 67108864 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have hc : (79228162514264337593543950336 : ℝ) * (1 / (48 * t))
        ≤ 79228162514264337593543950336 * (1 / 1536) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) (by linarith)) (by norm_num)
    exact (mul_le_mul hc hu (abs_nonneg _) (by norm_num)).trans (by norm_num)
  set V : ℕ := A1 + 74276402357122816493947453440 + A2 with hV
  have hdm : ((79228162514264337593543950336 * (V / 79228162514264337593543950336)
      + V % 79228162514264337593543950336 : ℕ) : ℝ) = ((A1 + 74276402357122816493947453440 + A2 : ℕ) : ℝ) := by
    rw [Nat.div_add_mod]
  push_cast at hdm
  refine ⟨((V / 79228162514264337593543950336 : ℕ) : ℤ) - 1, ?_⟩
  rw [Int.cast_sub, Int.cast_one, Int.cast_natCast]
  have ey : (t / 2 * log (t / (2 * π)) - t / 2 - π / 8 + 1 / (48 * t)) / (2 * π)
      = t * l / (4 * π) - 1 / 16 + 1 / (48 * t) * (1 / (2 * π)) := by
    rw [hl]; field_simp; ring
  rw [ey]
  have ac := abs_le.mp hcore
  have a2 := abs_le.mp hA2'
  have hnum : (79228162514264337593543950336 : ℝ) * 16777216 * (17 / 1180591620717411303424
      + 1179137054008430352 / 340282366920938463463374607431768211456 / 6) ≤ 19907965769194680 := by norm_num
  rw [abs_le]
  constructor <;> linarith [ac.1, ac.2, a2.1, a2.2]


/-! The table and the main sum. -/

theorem uv_core {u v l ev c : ℝ} (hl0 : 0 ≤ l) (hl : l + ev ≤ c)
    (hu : |u - 1 / (2 * π)| ≤ 1 / 1180591620717411303424) (hv : |v - l| ≤ ev) :
    |u * v - l / (2 * π)| ≤ c / 1180591620717411303424 + ev / 6 := by
  have hπ3 := Real.pi_gt_three
  obtain ⟨v1, v2⟩ := abs_le.mp hv
  have h1 := mul_le_mul hu (abs_le.mpr ⟨by linarith only [v1, hl0, hl], by linarith only [v2, hl]⟩ :
    |v| ≤ c) (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul (one_div_le_one_div_of_le (by norm_num) (by linarith only [hπ3]) :
    1 / (2 * π) ≤ 1 / 6) hv (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h1
  rw [← abs_of_pos (by positivity : 0 < 1 / (2 * π)), ← abs_mul] at h2
  rw [show u * v - l / (2 * π) = (u - 1 / (2 * π)) * v + 1 / (2 * π) * (v - l) by ring]
  exact (abs_add_le _ _).trans (by linarith only [h1, h2])

/-- A weight `w` checked by squaring is `S / √n` within 1. -/
theorem w_spec {w n : ℕ} (hn : 0 < n) (hw : 1 ≤ w)
    (h1 : (w - 1) * (w - 1) * n ≤ 79228162514264337593543950336)
    (h2 : 79228162514264337593543950336 ≤ (w + 1) * (w + 1) * n) :
    |(w : ℝ) - 281474976710656 / √(n : ℝ)| ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hn'
  have hsq := Real.mul_self_sqrt hn'.le
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have c1 : ((w : ℝ) - 1) * ((w : ℝ) - 1) * n ≤ 281474976710656 * 281474976710656 := by
    have h' : (((w - 1) * (w - 1) * n : ℕ) : ℝ) ≤ ((79228162514264337593543950336 : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hw, Nat.cast_one] at h'
    exact h'.trans (by norm_num)
  have c2 : (281474976710656 : ℝ) * 281474976710656 ≤ ((w : ℝ) + 1) * ((w : ℝ) + 1) * n :=
    (by norm_num : (281474976710656 : ℝ) * 281474976710656
      ≤ ((79228162514264337593543950336 : ℕ) : ℝ)).trans (by exact_mod_cast h2)
  have k1 : ((w : ℝ) - 1) * √(n : ℝ) ≤ 281474976710656 :=
    (mul_self_le_mul_self_iff (mul_nonneg (by linarith only [hw']) hs.le) (by norm_num)).mpr
      (by rw [mul_mul_mul_comm, hsq]; exact c1)
  have k2 : (281474976710656 : ℝ) ≤ ((w : ℝ) + 1) * √(n : ℝ) :=
    (mul_self_le_mul_self_iff (by norm_num) (by positivity)).mpr
      (by rw [mul_mul_mul_comm, hsq]; exact c2)
  rw [show (w : ℝ) - 281474976710656 / √(n : ℝ)
      = ((w : ℝ) * √(n : ℝ) - 281474976710656) / √(n : ℝ) by field_simp,
    abs_div, abs_of_pos hs, div_le_one hs, abs_le]
  constructor <;> linarith only [k1, k2]

/-- Bounds for `S ∑ cos / √n` from the two sums of the kernel. -/
theorem sum_bounds {S V W N : ℕ} (hS : 0 < S) {E s1 s0 : ℝ} (hE : E ≤ 17000)
    (h1 : |(V : ℝ) - S * S * s1| ≤ E * W + 2 * S * N) (h2 : |(W : ℝ) - S * s0| ≤ N) :
    ((V / S : ℕ) : ℝ) - ((W + (17000 * W / S + (8 * N + 2)) : ℕ) : ℝ) ≤ S * (s1 - s0) ∧
    S * (s1 - s0) ≤ ((V / S + (2 * (17000 * W / S + (8 * N + 2)) + 1) : ℕ) : ℝ)
      - ((W + (17000 * W / S + (8 * N + 2)) : ℕ) : ℝ) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨v1, v2⟩ := nat_div_bounds V S hS
  obtain ⟨u1, u2⟩ := nat_div_bounds (17000 * W) S hS
  push_cast at u1 u2
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hEW : E * W / S ≤ 17000 * W / S :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hE hW0) hS'.le
  have h1' : |(V : ℝ) / S - S * s1| ≤ E * W / S + 2 * N := by
    have e : (V : ℝ) / S - S * s1 = ((V : ℝ) - S * S * s1) / S := by field_simp
    have e' : E * W / S + 2 * N = (E * W + 2 * S * N) / S := by field_simp
    rw [e, e', abs_div, abs_of_pos hS']
    exact div_le_div_of_nonneg_right h1 hS'.le
  have a1 := abs_le.mp h1'
  have a2 := abs_le.mp h2
  have e0 : (S : ℝ) * (s1 - s0) = S * s1 - S * s0 := by ring
  push_cast
  rw [e0]
  constructor <;> linarith

/-- A recomputed table entry is `-M log n / (2 π D)` modulo `M`, within `1178000000 / D + 1`. -/
theorem row_spec {D ln2 n k : ℕ} (hD : 0 < D) (hk : k ≤ 24) (h1 : 2 ^ k ≤ n) (h2 : n ≤ 2 * 2 ^ k)
    (hln2 : |(ln2 : ℝ) - 340282366920938463463374607431768211456 * log 2| ≤ 3199487971962739) :
    ∃ j : ℤ, |(eRow D ln2 n k (2 ^ k) : ℝ) + 79228162514264337593543950336
      * (log (n : ℝ) / (2 * π * D)) - j * 79228162514264337593543950336|
      ≤ 1178000000 / D + 1 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hπ := Real.pi_pos
  have hpw : 0 < 2 ^ k := Nat.two_pow_pos k
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpw.trans_le h1
  have hn' : (0 : ℝ) < n := by linarith only [hn1]
  obtain ⟨a1, a2⟩ := abs_le.mp (lnQ_spec hpw h1 h2)
  obtain ⟨b1, b2⟩ := abs_le.mp hln2
  push_cast at a1 a2
  have hk' : (k : ℝ) ≤ 24 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have elog : log (n : ℝ) = log ((n : ℝ) / 2 ^ k) + k * log 2 := by
    rw [log_div hn'.ne' (by positivity), log_pow]
    ring
  have hq2 : log ((n : ℝ) / 2 ^ k) ≤ log 2 :=
    log_le_log (by positivity) (by rw [div_le_iff₀ (by positivity)]; exact_mod_cast h2)
  have hl2 := Real.log_two_lt_d9
  have hl2p := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have d1 := mul_le_mul_of_nonneg_left b2 hk0
  have d2 := mul_le_mul_of_nonneg_left b1 hk0
  have d3 := mul_le_mul_of_nonneg_right hk' (by norm_num : (0 : ℝ) ≤ 3199487971962739)
  have d4 := mul_le_mul_of_nonneg_right hk' hl2p.le
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = lnQ n (2 ^ k) + k * ln2 := ⟨_, rfl⟩
  have hv : |(L : ℝ) - 340282366920938463463374607431768211456 * log (n : ℝ)|
      ≤ 79987199299068475 := by
    rw [hL, elog, abs_le]
    push_cast
    constructor <;> linarith only [a1, a2, d1, d2, d3]
  have hcore := uv_core (c := 340282366920938463463374607431768211456 * (35 / 2))
    (mul_nonneg (by norm_num) (log_nonneg hn1))
    (by linarith only [elog, hq2, d4, hl2]) i2pq_bound hv
  obtain ⟨c1, c2⟩ := abs_le.mp hcore
  simp only [eRow, rA, rS, rM, rD, rR]
  rw [← hL]
  obtain ⟨f1, f2⟩ := nat_div_bounds (L * 54157620742477409023451113735280473968)
    (D * 1461501637330902918203684832716283019655932542976) (by positivity)
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = L * 54157620742477409023451113735280473968
    / (D * 1461501637330902918203684832716283019655932542976) := ⟨_, rfl⟩
  rw [← hW] at f1 f2 ⊢
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / ((D : ℝ) * 4294967296) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have e1 : ((L * 54157620742477409023451113735280473968 : ℕ) : ℝ)
      / ((D * 1461501637330902918203684832716283019655932542976 : ℕ) : ℝ)
      = r * (54157620742477409023451113735280473968 / 340282366920938463463374607431768211456 * L) := by
    rw [hr]
    push_cast
    field_simp
    ring
  have e3 : (79228162514264337593543950336 : ℝ) * (log (n : ℝ) / (2 * π * D))
      = r * (340282366920938463463374607431768211456 * log (n : ℝ) / (2 * π)) := by
    rw [hr]
    field_simp
    ring
  have e4 : (1178000000 : ℝ) / D = r * (1178000000 * 4294967296) := by
    rw [hr]
    field_simp
  rw [e1] at f1 f2
  have hmod := Nat.mod_lt W (by decide : 0 < 79228162514264337593543950336)
  have hdm : (W : ℝ) = 79228162514264337593543950336 * ((W / 79228162514264337593543950336 : ℕ) : ℝ)
      + ((W % 79228162514264337593543950336 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod W 79228162514264337593543950336).symm
  refine ⟨((W / 79228162514264337593543950336 : ℕ) : ℤ) + 1, ?_⟩
  rw [Nat.cast_sub hmod.le, Nat.cast_ofNat, Int.cast_add, Int.cast_one, Int.cast_natCast, e3, e4,
    abs_le]
  have s1 := mul_le_mul_of_nonneg_left c1 hr0
  have s2 := mul_le_mul_of_nonneg_left c2 hr0
  constructor <;> linarith only [f1, f2, hdm, s1, s2, hr0]

/-- The table check: every row of the list is valid. -/
theorem tab_sound {D ln2 : ℕ} (hD : 0 < D)
    (hln2 : |(ln2 : ℝ) - 340282366920938463463374607431768211456 * log 2| ≤ 3199487971962739) :
    ∀ (l : List (ℕ × ℕ)) (n k pw : ℕ), pw = 2 ^ k → pw ≤ n → n < 2 * pw →
      n + l.length ≤ 33554432 → tabOK D ln2 l n k pw = true →
      ∀ (i : ℕ) (hi : i < l.length),
        (∃ j : ℤ, |((l[i]).1 : ℝ) + 79228162514264337593543950336
          * (log ((n + i : ℕ) : ℝ) / (2 * π * D)) - j * 79228162514264337593543950336|
          ≤ 1178000000 / D + 1) ∧
        |((l[i]).2 : ℝ) - 281474976710656 / √((n + i : ℕ) : ℝ)| ≤ 1
  | [], _, _, _, _, _, _, _, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | r :: l, n, k, pw, hpw, h1, h2, hlen, h => by
    change (rowOK D ln2 n k pw r && cond (Nat.beq (n + 1) (2 * pw))
      (tabOK D ln2 l (n + 1) (k + 1) (2 * pw)) (tabOK D ln2 l (n + 1) k pw)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hrow, hrest⟩ := h
    simp only [rowOK, Bool.and_eq_true, Nat.ble_eq, rA, rS, rM] at hrow
    obtain ⟨he, hw1, hw2, hw3⟩ := hrow
    rw [List.length_cons] at hlen
    subst hpw
    have hp := Nat.two_pow_pos k
    intro i hi
    cases i with
    | zero =>
      have hk : k ≤ 24 := by
        by_contra hcon
        have h3 : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [List.getElem_cons_zero, Nat.add_zero, Nat.eq_of_beq_eq_true he]
      exact ⟨row_spec hD hk h1 h2.le hln2, w_spec (by omega) hw1 hw2 hw3⟩
    | succ i =>
      rw [List.getElem_cons_succ, show n + (i + 1) = n + 1 + i by omega]
      cases hb : Nat.beq (n + 1) (2 * 2 ^ k) <;> rw [hb] at hrest
      · exact tab_sound hD hln2 l (n + 1) k _ rfl (by omega)
          (by have := Nat.ne_of_beq_eq_false hb; omega) (by omega) hrest i (Nat.lt_of_succ_lt_succ hi)
      · exact tab_sound hD hln2 l (n + 1) (k + 1) _ (by rw [pow_succ]; ring)
          (by have := Nat.eq_of_beq_eq_true hb; omega) (by omega) (by omega) hrest i
          (Nat.lt_of_succ_lt_succ hi)


/-- One term: the natural-number cosine of the reduced phase against the real cosine. -/
theorem fterm_spec {D n e1 : ℕ} (hD : 0 < D) {ρ : ℝ}
    (h1 : ∃ j : ℤ, |(e1 : ℝ) + 79228162514264337593543950336
      * (log (n : ℝ) / (2 * π * D)) - j * 79228162514264337593543950336| ≤ ρ)
    {th eth : ℕ} {θ : ℝ}
    (hth : ∃ j : ℤ, |(th : ℝ) - 79228162514264337593543950336 * (θ / (2 * π) - j)| ≤ eth)
    (T : ℕ) :
    |(fcos ((th + T * e1) % 79228162514264337593543950336) : ℝ)
        - 281474976710656 * (1 + cos (θ - (T : ℝ) / D * log (n : ℝ)))|
      ≤ 14500 + 281474976710656 * (2 * π * ((eth + ρ * T) / 79228162514264337593543950336)) := by
  have hM : (0 : ℝ) < 79228162514264337593543950336 := by norm_num
  have hπ := Real.pi_pos
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨j0, h0⟩ := hth
  obtain ⟨j1, h1⟩ := h1
  have hult : (th + T * e1) % 79228162514264337593543950336 < 79228162514264337593543950336 :=
    Nat.mod_lt _ (by decide)
  have hdm : ((79228162514264337593543950336 * ((th + T * e1) / 79228162514264337593543950336)
      + (th + T * e1) % 79228162514264337593543950336 : ℕ) : ℝ) = ((th + T * e1 : ℕ) : ℝ) := by
    rw [Nat.div_add_mod]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul] at hdm
  set u : ℕ := (th + T * e1) % 79228162514264337593543950336 with hu
  set q : ℕ := (th + T * e1) / 79228162514264337593543950336 with hq
  set φ : ℝ := θ - (T : ℝ) / D * log (n : ℝ) with hφ
  set δ : ℝ := ((u : ℝ) - 79228162514264337593543950336
    * (φ / (2 * π) - ((j0 - T * j1 + q : ℤ) : ℝ))) / 79228162514264337593543950336 with hδ
  have hδ1 : |δ| ≤ (eth + ρ * T) / 79228162514264337593543950336 := by
    rw [hδ, abs_div, abs_of_pos hM]
    apply div_le_div_of_nonneg_right _ hM.le
    have e1' : (u : ℝ) - 79228162514264337593543950336
        * (φ / (2 * π) - ((j0 - T * j1 + q : ℤ) : ℝ))
        = ((th : ℝ) - 79228162514264337593543950336 * (θ / (2 * π) - j0))
          + T * ((e1 : ℝ) + 79228162514264337593543950336 * (log (n : ℝ) / (2 * π * D))
            - j1 * 79228162514264337593543950336) := by
      have hu' : (u : ℝ) = th + T * e1 - 79228162514264337593543950336 * q := by linarith
      rw [hu', hφ]
      push_cast
      field_simp
      ring
    rw [e1']
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg T : (0 : ℝ) ≤ (T : ℝ))]
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg T : (0 : ℝ) ≤ T)
    linarith
  have hang : 2 * π * ((u : ℝ) / 79228162514264337593543950336)
      = φ + 2 * π * δ - ((j0 - T * j1 + q : ℤ) : ℝ) * (2 * π) := by
    rw [hδ]
    field_simp
    ring
  have hcos : |cos (2 * π * ((u : ℝ) / 79228162514264337593543950336)) - cos φ|
      ≤ 2 * π * ((eth + ρ * T) / 79228162514264337593543950336) := by
    rw [hang, Real.cos_sub_int_mul_two_pi]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [show φ + 2 * π * δ - φ = 2 * π * δ by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    exact mul_le_mul_of_nonneg_left hδ1 (by positivity)
  have hf := fcos_ok u hult
  have e2 : (fcos u : ℝ) - 281474976710656 * (1 + cos φ)
      = ((fcos u : ℝ) - 281474976710656
          * (1 + cos (2 * π * ((u : ℝ) / 79228162514264337593543950336))))
        + 281474976710656
          * (cos (2 * π * ((u : ℝ) / 79228162514264337593543950336)) - cos φ) := by
    ring
  rw [e2]
  refine (abs_add_le _ _).trans (add_le_add hf ?_)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 281474976710656)]
  exact mul_le_mul_of_nonneg_left hcos (by norm_num)

theorem fsum_nil (th T k : ℕ) : fsum th T [] k = (0, 0) := rfl
theorem fsum_zero (th T : ℕ) (r : ℕ × ℕ) (l : List (ℕ × ℕ)) : fsum th T (r :: l) 0 = (0, 0) := rfl
theorem fsum_succ (th T : ℕ) (r : ℕ × ℕ) (l : List (ℕ × ℕ)) (k : ℕ) : fsum th T (r :: l) (k + 1) =
    (fcos ((th + T * r.1) % 79228162514264337593543950336) * r.2 + (fsum th T l k).1, r.2 + (fsum th T l k).2) := rfl

/-- The sum of `k` terms over the rows `n, n + 1, …` of a valid table. -/
theorem fsum_spec {D : ℕ} (hD : 0 < D) {th eth : ℕ} {θ ρ : ℝ}
    (hth : ∃ j : ℤ, |(th : ℝ) - 79228162514264337593543950336 * (θ / (2 * π) - j)| ≤ eth)
    (T : ℕ) {E : ℝ}
    (hE : 14500 + 281474976710656
      * (2 * π * ((eth + ρ * T) / 79228162514264337593543950336)) ≤ E) :
    ∀ (l : List (ℕ × ℕ)) (n k : ℕ),
      TabV D ρ n l → k ≤ l.length →
      |((fsum th T l k).1 : ℝ) - (281474976710656 : ℕ) * (281474976710656 : ℕ)
          * ∑ i ∈ Finset.range k,
          (1 + cos (θ - (T : ℝ) / D * log ((n + i : ℕ) : ℝ))) / √((n + i : ℕ) : ℝ)|
        ≤ E * (fsum th T l k).2 + 2 * (281474976710656 : ℕ) * k ∧
      |((fsum th T l k).2 : ℝ) - (281474976710656 : ℕ)
          * ∑ i ∈ Finset.range k, 1 / √((n + i : ℕ) : ℝ)| ≤ k
  | [], n, k, _, hk => by
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp [fsum_nil]
  | r :: l, n, 0, _, _ => by simp [fsum_zero]
  | r :: l, n, k + 1, h, hk => by
    have hSf : (0 : ℝ) < ((281474976710656 : ℕ) : ℝ) := by norm_num
    have htail : TabV D ρ (n + 1) l := by
      intro i hi
      have h' := h (i + 1) (by rw [List.length_cons]; exact Nat.succ_lt_succ hi)
      rw [List.getElem_cons_succ] at h'
      rw [show n + 1 + i = n + (i + 1) by omega]
      exact h'
    have hhead := h 0 (by rw [List.length_cons]; exact Nat.succ_pos _)
    rw [List.getElem_cons_zero, Nat.add_zero] at hhead
    obtain ⟨ih1, ih2⟩ := fsum_spec hD hth T hE l (n + 1) k htail
      (by rw [List.length_cons] at hk; omega)
    have ht := (fterm_spec hD hhead.1 hth T).trans hE
    have hw := hhead.2
    rw [fsum_succ, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have e1 : ∀ i : ℕ, ((n + (i + 1) : ℕ) : ℝ) = ((n + 1 + i : ℕ) : ℝ) := fun i => by
      congr 1; omega
    simp only [e1]
    set c : ℝ := cos (θ - (T : ℝ) / D * log (n : ℝ)) with hc
    set s1 : ℝ := ∑ i ∈ Finset.range k,
      (1 + cos (θ - (T : ℝ) / D * log ((n + 1 + i : ℕ) : ℝ))) / √((n + 1 + i : ℕ) : ℝ)
    set s2 : ℝ := ∑ i ∈ Finset.range k, 1 / √((n + 1 + i : ℕ) : ℝ)
    set fc : ℕ := fcos ((th + T * r.1) % 79228162514264337593543950336)
    have hc1 : -1 ≤ c := Real.neg_one_le_cos _
    have hc2 : c ≤ 1 := Real.cos_le_one _
    have hw0 : (0 : ℝ) ≤ (r.2 : ℝ) := Nat.cast_nonneg _
    have b1 := abs_le.mp ih1
    have b2 := abs_le.mp ih2
    have a2 := abs_le.mp hw
    rw [Nat.cast_ofNat] at hSf b1 b2 ⊢
    have hterm : |(fc : ℝ) * r.2 - 281474976710656 * 281474976710656 * ((1 + c) / √(n : ℝ))|
        ≤ E * r.2 + 2 * 281474976710656 := by
      have e2 : (fc : ℝ) * r.2 - 281474976710656 * 281474976710656 * ((1 + c) / √(n : ℝ))
          = ((fc : ℝ) - 281474976710656 * (1 + c)) * r.2
            + 281474976710656 * (1 + c) * ((r.2 : ℝ) - 281474976710656 / √(n : ℝ)) := by ring
      rw [e2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hw0,
        abs_of_nonneg (mul_nonneg (by norm_num) (by linarith) : (0 : ℝ) ≤ 281474976710656 * (1 + c))]
      have t1 : |(fc : ℝ) - 281474976710656 * (1 + c)| * r.2 ≤ E * r.2 :=
        mul_le_mul_of_nonneg_right ht hw0
      have t2 : (281474976710656 : ℝ) * (1 + c) * |(r.2 : ℝ) - 281474976710656 / √(n : ℝ)|
          ≤ 281474976710656 * 2 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hw (abs_nonneg _)
          (by norm_num)
      linarith
    have c1 := abs_le.mp hterm
    push_cast
    constructor
    · rw [abs_le]
      constructor <;> linarith [c1.1, c1.2, b1.1, b1.2]
    · have x2 : (281474976710656 : ℝ) * (s2 + 1 / √(n : ℝ))
          = 281474976710656 * s2 + 281474976710656 / √(n : ℝ) := by ring
      rw [x2, abs_le]
      constructor <;> linarith [a2.1, a2.2, b2.1, b2.2]

/-- Bounds for the main sum at a point, in the form `fin` takes. -/
theorem sum_ok {D : ℕ} (hD : 0 < D) (hD20 : D ≤ 1048576) {tab : List (ℕ × ℕ)}
    (htab : TabV D (1178000000 / D + 1) 1 tab)
    {th T N : ℕ} {θ : ℝ}
    (hth : ∃ j : ℤ, |(th : ℝ) - 79228162514264337593543950336 * (θ / (2 * π) - j)| ≤ 19907965836303548)
    (hT : T ≤ D * 33554432) (hN : N ≤ tab.length) :
    (((fsum th T tab N).1 / 281474976710656 : ℕ) : ℝ)
        - (((fsum th T tab N).2 + errB N (fsum th T tab N).2 : ℕ) : ℝ)
      ≤ 281474976710656 * ∑ i ∈ Finset.range N,
        cos (θ - (T : ℝ) / D * log ((1 + i : ℕ) : ℝ)) / √((1 + i : ℕ) : ℝ) ∧
    281474976710656 * ∑ i ∈ Finset.range N,
        cos (θ - (T : ℝ) / D * log ((1 + i : ℕ) : ℝ)) / √((1 + i : ℕ) : ℝ)
      ≤ (((fsum th T tab N).1 / 281474976710656 + (2 * errB N (fsum th T tab N).2 + 1) : ℕ) : ℝ)
        - (((fsum th T tab N).2 + errB N (fsum th T tab N).2 : ℕ) : ℝ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hπ := Real.pi_pos
  have hT' : (T : ℝ) ≤ D * 33554432 := by exact_mod_cast hT
  have hD20' : (D : ℝ) ≤ 1048576 := by exact_mod_cast hD20
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hρT : (1178000000 / (D : ℝ) + 1) * T ≤ 39600000000000000 := by
    have e : (1178000000 / (D : ℝ) + 1) * T = 1178000000 * ((T : ℝ) / D) + T := by field_simp
    have h1 : (T : ℝ) / D ≤ 33554432 := by rw [div_le_iff₀ hD']; linarith
    have h2 : (D : ℝ) * 33554432 ≤ 1048576 * 33554432 :=
      mul_le_mul_of_nonneg_right hD20' (by norm_num)
    rw [e]
    linarith
  have hρ0 : (0 : ℝ) ≤ (1178000000 / (D : ℝ) + 1) * T := by positivity
  have hE : 14500 + 281474976710656 * (2 * π * ((((19907965836303548 : ℕ) : ℝ)
      + (1178000000 / (D : ℝ) + 1) * T) / 79228162514264337593543950336)) ≤ 17000 := by
    rw [Nat.cast_ofNat]
    have h1 : ((19907965836303548 : ℝ) + (1178000000 / (D : ℝ) + 1) * T) / 79228162514264337593543950336
        ≤ 59600000000000000 / 79228162514264337593543950336 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have h0 : (0 : ℝ) ≤ ((19907965836303548 : ℝ) + (1178000000 / (D : ℝ) + 1) * T)
        / 79228162514264337593543950336 := div_nonneg (by linarith) (by norm_num)
    have h2 : 2 * π * (((19907965836303548 : ℝ) + (1178000000 / (D : ℝ) + 1) * T)
        / 79228162514264337593543950336) ≤ 7 * (59600000000000000 / 79228162514264337593543950336) :=
      mul_le_mul (by linarith [Real.pi_lt_d2]) h1 h0 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 281474976710656)
    have h4 : (281474976710656 : ℝ) * (7 * (59600000000000000 / 79228162514264337593543950336))
        ≤ 2500 := by norm_num
    linarith
  obtain ⟨j, hj⟩ := hth
  have hth' : ∃ j : ℤ, |(th : ℝ) - 79228162514264337593543950336 * (θ / (2 * π) - j)|
      ≤ ((19907965836303548 : ℕ) : ℝ) := ⟨j, by rw [Nat.cast_ofNat]; exact hj⟩
  obtain ⟨s1, s2⟩ := fsum_spec hD hth' T hE tab 1 N htab hN
  have hb := sum_bounds (S := 281474976710656) (by decide) le_rfl s1 s2
  have es : (∑ i ∈ Finset.range N,
        (1 + cos (θ - (T : ℝ) / D * log ((1 + i : ℕ) : ℝ))) / √((1 + i : ℕ) : ℝ))
      - ∑ i ∈ Finset.range N, 1 / √((1 + i : ℕ) : ℝ)
      = ∑ i ∈ Finset.range N,
        cos (θ - (T : ℝ) / D * log ((1 + i : ℕ) : ℝ)) / √((1 + i : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [es, Nat.cast_ofNat] at hb
  exact hb


/-! Points, chunks of points and blocks. -/

theorem sum_range_eq_Icc (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, f (1 + i) = ∑ n ∈ Finset.Icc 1 N, f n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih, add_comm 1 N]

theorem sign_pow (s : ℕ) : (if Nat.beq (s % 2) 0 = true then (1 : ℝ) else -1) = (-1) ^ s := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hb : Nat.beq (s % 2) 0 = true := by rw [h]; rfl
    rw [if_pos hb, (Nat.even_iff.mpr h).neg_one_pow]
  · have hb : ¬ (Nat.beq (s % 2) 0 = true) := by rw [h]; decide
    rw [if_neg hb, (Nat.odd_iff.mpr h).neg_one_pow]

theorem beq_succ (s : ℕ) : (!Nat.beq (s % 2) 0) = Nat.beq ((s + 1) % 2) 0 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have h' : (s + 1) % 2 = 1 := by omega
    rw [h, h']; rfl
  · have h' : (s + 1) % 2 = 0 := by omega
    rw [h, h']; rfl

/-- A chunk of `k` points checked by a loop gives a block of `k` points. -/
theorem chunk_ind (P : ℚ → ℕ → Prop) {D Tend : ℕ} (hD : 0 < D) {side : Bool}
    {chunkf : ℕ → ℕ → ℕ → Bool → Bool} {pt : ℕ → Bool → Bool}
    (c0 : ∀ T ds sg, chunkf 0 T ds sg = (Nat.beq T Tend && side))
    (cs : ∀ k T ds sg, chunkf (k + 1) T ds sg =
      (pt T sg && chunkf k (T + 1 + ds % 4096) (ds / 4096) (!sg)))
    (hpt : side = true → ∀ T s, pt T (Nat.beq (s % 2) 0) = true → P ((T : ℚ) / (D : ℚ)) s) :
    ∀ (k T ds s : ℕ), chunkf k T ds (Nat.beq (s % 2) 0) = true →
      side = true ∧ ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < k → τ i < τ (i + 1)) ∧ τ 0 = (T : ℚ) / (D : ℚ) ∧
        τ k = (Tend : ℚ) / (D : ℚ) ∧ ∀ i : ℕ, i < k → P (τ i) (s + i)
  | 0, T, ds, s, h => by
    rw [c0, Bool.and_eq_true] at h
    have hT := Nat.eq_of_beq_eq_true h.1
    exact ⟨h.2, fun _ => (T : ℚ) / (D : ℚ), fun i hi => absurd hi (Nat.not_lt_zero i), rfl,
      by rw [hT], fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | k + 1, T, ds, s, h => by
    rw [cs, Bool.and_eq_true, beq_succ] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hside, τ, hinc, h0, hk, hP⟩ :=
      chunk_ind P hD c0 cs hpt k (T + 1 + ds % 4096) (ds / 4096) (s + 1) h2
    refine ⟨hside, fun i => match i with | 0 => (T : ℚ) / (D : ℚ) | j + 1 => τ j, ?_, rfl, hk, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        show (T : ℚ) / (D : ℚ) < τ 0
        rw [h0]
        have hD' : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
        rw [div_lt_div_iff_of_pos_right hD']
        exact_mod_cast (show T < T + 1 + ds % 4096 by omega)
      | succ j => exact hinc j (by omega)
    · intro i hi
      cases i with
      | zero => exact hpt hside T s h1
      | succ j =>
        have h3 := hP j (by omega)
        rwa [show s + 1 + j = s + (j + 1) by omega] at h3

/-- Appending one listed point `x` after the end of a punctured block. -/
theorem blk_listed {Q : ℚ → ℕ → Prop} {L : List (ℚ × ℕ)} {a b x x' : ℚ} {s n : ℕ} (hn : 0 < n)
    (h : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i + 1)) ∧ τ 0 = a ∧ τ n = b ∧
      ∀ i : ℕ, i < n → Q (τ i) (s + i) ∨ (τ i, (s + i) % 2) ∈ L)
    (hbx : b ≤ x) (hxx : x < x') :
    ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n + 1 → τ i < τ (i + 1)) ∧ τ 0 = a ∧ τ (n + 1) = x' ∧
      ∀ i : ℕ, i < n + 1 → Q (τ i) (s + i) ∨ (τ i, (s + i) % 2) ∈ L ++ [(x, (s + n) % 2)] := by
  obtain ⟨τ, hinc, h0, hτn, hP⟩ := h
  refine ⟨fun i => if i < n then τ i else if i = n then x else x', ?_, ?_, ?_, ?_⟩
  · intro i hi
    show (if i < n then τ i else if i = n then x else x')
      < (if i + 1 < n then τ (i + 1) else if i + 1 = n then x else x')
    by_cases h1 : i + 1 < n
    · rw [if_pos (by omega), if_pos h1]
      exact hinc i (by omega)
    · by_cases h2 : i + 1 = n
      · rw [if_pos (by omega), if_neg h1, if_pos h2]
        have h3 := hinc i (by omega)
        rw [h2, hτn] at h3
        exact lt_of_lt_of_le h3 hbx
      · have h3 : i = n := by omega
        rw [if_neg (by omega), if_pos h3, if_neg h1, if_neg h2]
        exact hxx
  · show (if 0 < n then τ 0 else if 0 = n then x else x') = a
    rw [if_pos hn]
    exact h0
  · show (if n + 1 < n then τ (n + 1) else if n + 1 = n then x else x') = x'
    rw [if_neg (by omega), if_neg (by omega)]
  · intro i hi
    show Q (if i < n then τ i else if i = n then x else x') (s + i) ∨
      ((if i < n then τ i else if i = n then x else x'), (s + i) % 2) ∈ L ++ [(x, (s + n) % 2)]
    by_cases h1 : i < n
    · rw [if_pos h1]
      exact (hP i h1).imp_right (List.mem_append_left _)
    · have h3 : i = n := by omega
      rw [if_neg h1, if_pos h3, h3]
      exact Or.inr (List.mem_append_right _ (List.mem_singleton_self _))

/-- One point of the checker: the sign condition of the block statement at `T / D`. -/
theorem pt_sound {D ln2 lp : ℕ} {tab : List (ℕ × ℕ)} (hD : 0 < D) (hD20 : D ≤ 1048576)
    (h2 : |(ln2 : ℝ) - 340282366920938463463374607431768211456 * log 2| ≤ 3199487971962739)
    (hp : |(lp : ℝ) - 340282366920938463463374607431768211456 * log (π / 2)| ≤ 1086351902821510921)
    (htab : TabV D (1178000000 / D + 1) 1 tab) {T e N s : ℕ} (he5 : 5 ≤ e) (he : e ≤ 24)
    (hN : N ≤ tab.length) (h : ptOK T D e N ln2 lp tab (Nat.beq (s % 2) 0) = true) :
    RSc ((T : ℚ) / (D : ℚ)) s := by
  simp only [ptOK, ptB, Bool.and_eq_true, Nat.ble_eq, rA, rM, rD, rP] at h
  obtain ⟨hlo, hhi, hb⟩ := h
  have hT : 0 < T := lt_of_lt_of_le (Nat.mul_pos hD (Nat.two_pow_pos e)) hlo
  have hT25 : T ≤ D * 33554432 :=
    hhi.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide) (by omega : e + 1 ≤ 25)))
  obtain ⟨s1, s2⟩ := sum_ok hD hD20 htab (phase_spec hD he5 he hlo hhi h2 hp).2 hT25 hN
  obtain ⟨hfl, hmain⟩ := fin_ok hT hD hb s1 s2
  have hq : ((((T : ℚ) / (D : ℚ) : ℚ)) : ℝ) = (T : ℝ) / D := by
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  have es := sum_range_eq_Icc (fun n : ℕ => cos (((T : ℝ) / D / 2 * log ((T : ℝ) / D / (2 * π)) - (T : ℝ) / D / 2 - π / 8
      + 1 / (48 * ((T : ℝ) / D)))
      - (T : ℝ) / D * log (n : ℝ)) / √(n : ℝ)) N
  rw [es] at hmain
  unfold RSc
  dsimp only
  rw [hq, hfl, ← sign_pow s]
  exact hmain

/-- A chunk accepted by the kernel is a block with the empty list. -/
theorem chunk_block {D ln2 lp : ℕ} {tab : List (ℕ × ℕ)} (hD : 0 < D) (hD20 : D ≤ 1048576)
    (h2 : |(ln2 : ℝ) - 340282366920938463463374607431768211456 * log 2| ≤ 3199487971962739)
    (hp : |(lp : ℝ) - 340282366920938463463374607431768211456 * log (π / 2)| ≤ 1086351902821510921)
    (htab : TabV D (1178000000 / D + 1) 1 tab) {e N Tend k T ds s : ℕ}
    (h : chunk D e N ln2 lp tab Tend k T ds (Nat.beq (s % 2) 0) = true) :
    ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < k → τ i < τ (i + 1)) ∧ τ 0 = (T : ℚ) / (D : ℚ) ∧
      τ k = (Tend : ℚ) / (D : ℚ) ∧
      ∀ i : ℕ, i < k → RSc (τ i) (s + i) ∨ (τ i, (s + i) % 2) ∈ ([] : List (ℚ × ℕ)) :=
  (chunk_ind (fun q j => RSc q j ∨ (q, j % 2) ∈ ([] : List (ℚ × ℕ))) hD
    (side := (Nat.ble 5 e && (Nat.ble e 24 && Nat.ble N tab.length)))
    (chunkf := chunk D e N ln2 lp tab Tend) (pt := fun T sg => ptOK T D e N ln2 lp tab sg)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun hside T s h => by
      simp only [Bool.and_eq_true, Nat.ble_eq] at hside
      exact Or.inl (pt_sound hD hD20 h2 hp htab hside.1 hside.2.1 hside.2.2 h))
    k T ds s h).2

end NxS


namespace Nx

def LN2 : ℕ := 235865763225513294137944077785579291224
def LP : ℕ := 153665631816456298954857828323579820010
def TAB : List (ℕ × ℕ) := [(79228162514264337593543950336, 281474976710656), (79194020808824246722580610548, 199032864766430), (79174049191431126064551223613, 162509653574040), (79159879103384155851617270759, 140737488355328), (79148887929195621902441626941, 125879436378039), (79139907485991035193587883824, 114911678050480), (79132314629449657608349328429, 106387541237727), (79125737397944064980653930971, 99516432383215), (79119935868597914535558496899, 93824992236885), (79114746223755531031478287153, 89010203074852), (79110051618950686214541277770, 84867898693024), (79105765780550944322624544036, 81254826787020), (79101823191408751538121820822, 78067112406946), (79098172924009566737385988640, 75227351842960), (79094774606362410373448900218, 72676526478299), (79091595692503974109690591182, 70368744177664), (79088609561941051592481316101, 68267709408606), (79085794163157823664595157110, 66344288255476), (79083131024369489044292050834, 64574788348274), (79080604518315440160514947364, 62939718189019), (79078201306616446079356601715, 61422875572024), (79075909913510595343577937981, 60010666670890), (79073720394420637775779121066, 58691589840551), (79071624075110853451661204247, 57455839025240), (79069613344126906211339303546, 56294995342131), (79067681485968660667158481033, 55201784570604), (79065822545764703006565770176, 54169884524680), (79064031218569475866422648852, 53193770618863), (79062302758095132501563066079, 52268590988663), (79060632900922319502485560429, 51390064705889), (79059017803142723895131553881, 50554398205096), (79057453987063883238727251393, 49758216191607), (79055938296117474685548551056, 48998504155975), (79054467856500960721517976313, 48272560258898), (79053040044380941917247005043, 47577954833324), (79051652457717732793631817322, 46912496118442), (79050302891951143981709400521, 46274201123030), (79048989318929398173328711046, 45661270734750), (79047709868575540009129094108, 45072068363007), (79046462812875349289551607575, 44505101537426), (79045246551842698614482807739, 43959005990410)]
def kLn2 : LN2 = lnQ 2 1 := by decide +kernel
def kLp : LP = lnQ 314159265358979323846 200000000000000000000 := by decide +kernel
def cst := NxS.cst_spec kLn2 kLp
def tabv : tabOK 256 LN2 TAB 1 0 1 = true := by decide +kernel
def rows := NxS.tab_sound (by decide : 0 < 256) cst.1 TAB 1 0 1 rfl (by decide) (by decide) (by decide) tabv
def ck (e N Tend k T ds s : ℕ)
    (h : chunk 256 e N LN2 LP TAB Tend k T ds (Nat.beq (s % 2) 0) = true) :=
  NxS.chunk_block (by decide) (by decide) cst.1 cst.2 rows h

open OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2

def c0 := ck 7 5 57934 15 51200 0x1cc1b41b61552222241811811da1dd1fb1e817f1811d2 0 (by decide +kernel)
def c1 := ck 7 6 65913 18 57934 0x1a31b91fa1c517b14920a20a18b1a31a418d20021a1601741d5204 15 (by decide +kernel)
def c2 := ck 8 6 79004 31 65913 0x20414b18a1931821c51e71b111c1911e41e118618d1a71451ff20716416119c1e41bf1bb1b01431a12151f31301b7 33 (by decide +kernel)
def c3 := ck 8 7 102992 60 79004 0x1841cd1bb14617d1981111ca1e418213614c1ae1b518b1a117214e1541e31f511e16c1911781b21bb1991641111d81e418d15818c17d16a1ec1db12b1631841e01b516f1b414d15d1f11eb1661391ae1a61b11cd18816f13b1f7 64 (by decide +kernel)
def c4 := ck 8 8 126963 64 102992 0x13b1171691a818418317515615a1161dc1d812214217416518c19519018b0f61591b51c616f12e1801731391c21d213615212d1ae1c616017918113914e1c61d41690fd1961801911ab17d17f13013f1ee1cf12b17416618017b1c31bb12d13b 124 (by decide +kernel)
def c5 := ck 8 8 130420 9 126963 0x1c01b11111811781151821c11a5 188 (by decide +kernel)
def c6 := ck 8 9 131093 2 130420 0x139166 197 (by decide +kernel)
def c7 := ck 9 9 154122 64 131093 0x18817c18117313e17712f10a1c11c813012615715218216d18019611112c1501b31b313312917e1591251bb1a31491470fb1951b117114d17414a1351591c01c70f513b17316619317f16d1721381021c61c914e14413c18914f17f1bc17711c 199 (by decide +kernel)
def c8 := ck 9 9 161092 20 154122 0x17413617c1a316711713e1221bb1b410a16516013913918b1b217211110f 263 (by decide +kernel)
def c9 := ck 9 10 183075 64 161092 0x19a12b0e116215b17e18812216315f1061231b71ae11713f11516917314c18317a12212f11518a1b916a0e91671711081781951791580f712618919d15c14815614014d1121bd1c20fc13314015e17f17c15216e1630d91601b219b1510ff15e 283 (by decide +kernel)
def c10 := ck 9 10 194921 35 183075 0x1b213011712414616b18214115a17a0ef12b1541a419d10711215f15d12d17a19114113f11a1031b919c12714114914b129153198 347 (by decide +kernel)
def c11 := ck 9 11 216185 64 194921 0x16e17914715a1190d617a19c16b11e13214214112b1441a31910ce13a12915119116611a15c15410b1081a019a14312f0e516f16313e17716414812011c1211a71b40f412616912913c16317918412d0fe11918118816014312415f1490e21aa 382 (by decide +kernel)
def c12 := ck 9 11 231752 48 216185 0x15114412212c0df1aa1b010012a13813214713416917e1570fd0f815116e17d1640ec1581640ed13019c19012111711613418016612f16d14410d12f1181a31a410f10113f16a114 446 (by decide +kernel)
def c13 := ck 9 12 252319 64 231752 0x1441541260f515c1941621121250db17516b13c15614112e13410211e1a11981070ed15214012117014e15016d0ed10113718c18112a11f12115113d0fa19219d10612810b12217918113611e16213d0e314517818d15e0da11416514314c168 494 (by decide +kernel)
def c14 := ck 9 12 262522 32 252319 0x17d1a011a0e112914914314a16513713714d0ed0ef19f19212112910314713e12d14c1741710f310113213818e1820d9 558 (by decide +kernel)
def c15 := ck 10 12 270051 24 262522 0x10f17417f15510b0fb15c14e0d317718514611f10b0fb1471851651051461540f3136117 590 (by decide +kernel)
def c16 := ck 10 12 271917 5 270309 0x155136161156101 615 (by decide +kernel)
def c17 := ck 10 13 291800 64 271917 0x14011113b1101051911930fa10110914e12c15816310915a1470d010716c18515a10410612914813212017017610810712c0e918b18f11510914114510211516d17614d1330b313b16314415b14011f14811e1031101a119f0d112412d121147 620 (by decide +kernel)
def c18 := ck 10 13 311479 64 291800 0xf415517612d11812f0c713518717510111113e1320f91351431721760d90f012e14014d16312a11c13d12e1050df1a21900f712a0fe11815813913815214d1340d911f1271761861270c215714f0f013316716713e10f1050ee16518412e126 684 (by decide +kernel)
def c19 := ck 10 13 315413 13 311479 0x10714e1540d81141141751841221080ed146152 748 (by decide +kernel)
def c20 := ck 10 14 334866 64 315413 0x12d10217e17f0f20f510e12114a15e14b10312215610f0bb15f18315411a1080de15313913513a1491510f61101111081931930c111b13612f10f12515b15b14011f0e90e516d16413b1460f613413a10e0ea17818f1320d811912a11d165157 761 (by decide +kernel)
def c21 := ck 10 14 340255 18 334866 0xf11571350f216714f12714b0f00f80fe17e17d112106134116121 825 (by decide +kernel)
def c22 := ck 10 14 359656 64 340472 0x1520d11461530d910312c16616e1310d810112214f12712e15712e1141191140bf1931910ff10510f13312010f1461441541480de0d614413e15f15b0f510e14112b0ec10f17f18a0e41171100ef15516012612514b1221050ff10d16e17b140 844 (by decide +kernel)
def c23 := ck 10 14 362115 8 359656 0x17f15d0f80ff0fe11b13e169 908 (by decide +kernel)
def c24 := ck 10 15 381075 64 362115 0x17817c11c0ee11412011b1291271321661530a712510412917015c0ff0f713a1321060d517a1751181210f80d414e15512e13512413211c0f011410f1821890d70e512e13c0fc14614213214711e1040cd12c17f15d10812c0eb12f14a0df12b 916 (by decide +kernel)
def c25 := ck 10 15 399765 64 381075 0x14113c13311913010c1141120cb18d1920e50eb12810312f12813913612d1490fb0d510315c15b1481250c01341470fd0f915816c1330f01041050ff16b1730e912013f1140f81131111731740fa1050cb14f13b10e15613e10613b1260c4101 980 (by decide +kernel)
def c26 := ck 10 15 411983 42 399765 0x12713610c14b1510ed14213b0da0f010e17b16f0f31160f510f13b1280fa15b1670f91060fe0f412e1751560f30f313614c0bc11f15315214811c0d00ee13f 1044 (by decide +kernel)
def c27 := ck 10 16 430399 64 411983 0xf410511f12a1621560e80e30f812d1451341351260f41351280d00ed18817b0e611e0df11912912513e11b13714b0fc0c512911015e1791030d11221371190e813a1661420fd1160f40cb17316011811911b11d1111130e61491721590de0d1 1086 (by decide +kernel)
def c28 := ck 10 16 448790 64 430399 0x1050e417a1770f70e710413911e0e013615a12b12712e0a11041461531361211001101300f810e0f51751840d40e811411110f15014310012a13b1020f10d815216e13b1110f40d814913f0d215015112a1190ef1070de14d17814a0b6128141 1150 (by decide +kernel)
def c29 := ck 10 16 465035 57 448790 0xfd11714816713a0e00c014612f0f112a14113b11c1110f40f00e717e1750d511a1161061191160f614516b12f0e00e80f71401231471500c912a1401070b512a16915d11a0e21080f213113a11e11b14613f0cf113 1214 (by decide +kernel)
def c30 := ck 10 17 483175 64 465035 0x1501620fb0e714212e0c910710816b15d0f81150ca10014812c10014413910111510a0d60fe1701721020d211112e1100ea14712713115d0dd0dd0f312c14514d1250f011311112e0f80cb17a17c0f00f31160d712314913611e10d12f1360c4 1271 (by decide +kernel)
def c31 := ck 10 17 501119 64 483175 0x15613b0f20d510110414615112a10d0c913b13a0d20df1611621181090f90cd11f13713f1290f71391280d710e0fb10b17617c0a70fd10912411b0ff14113511c12310c0f10aa16316a1231130ff0ef12c11c0f210d15715b11a0c60f41240f8 1335 (by decide +kernel)
def c32 := ck 10 17 506168 18 501119 0x1331470fb12511e0e60f10e61751790e60e91111190f3131112115 1399 (by decide +kernel)
def c33 := ck 10 17 521176 53 506412 0x10610710d0b218217a0ed0f10e211f11d10212c13e10712c1440b90d711d1421511380f10e710e12d10b0ed11d1651570be10c10c0ca13716313b0d812112310e0fa0d913115314e11d0e60bd12614a 1418 (by decide +kernel)
def c34 := ck 10 18 524569 12 521176 0x14b1411160df0ec0eb13514e11011a127109 1471 (by decide +kernel)
def c35 := ck 11 18 542253 64 524569 0xe411d12d1040cb15c15d0f91180f60dc0e11571511151080f71311070dc1161021521681120a90f912b11111214511f1041261121060c20f717316c0df10d1080cf14011e0f112c14413f0ed0f20e110c12315415e0d40d914012e0cd0f9135 1483 (by decide +kernel)
def c36 := ck 11 18 559977 64 542253 0xfc16114c1181210ac10a12b11e0f01231401311160cb10a0f50eb1741690c40f512311d0ed0ff10913a1521240f00f60ad14913611613411d0ec11412f0e20c313c1701520c20fe0f811410712613d0f513114e0d30dd1090f915115e1150e6 1547 (by decide +kernel)
def c37 := ck 11 18 577385 64 559977 0xbf1201390dd0fc0ca15e1721080dc10b0e70f813b12a0f912b1391080ec0f30e910915915d1020d90de1391370a31381431251271100e70be11413e14c1230e41211060ff10f0fb0e116d1770cf0dd1070f811512b12c1300ed1201350e30c8 1611 (by decide +kernel)
def c38 := ck 11 18 580751 12 577385 0xef12413e13f1320ac0dd11912311914013a 1675 (by decide +kernel)
def c39 := ck 11 19 598094 64 580751 0x9c1271290ec0fe11e12812613910c0c10f80df14e14710f11a0f50ee1211220c70ee16f1610de1000e00f31181181431280d91301310ea0b612311115115e0e20e50dc1261270f311113613f1010f31180ce0d016c1680f20f610210e10c103 1687 (by decide +kernel)
def c40 := ck 11 19 615544 64 598094 0xcb1531681190d30d910312d1100e01461370f012a10f0c90c413315b13d0f20fd0eb11c1040fc10d10215a15a0b60ec0f21100fb14d1490e01001131250f70c010716114f0f810d0e90b613e1360f112912911111d0e30f80ea0f71641650ff 1751 (by decide +kernel)
def c41 := ck 11 19 632808 64 615544 0x12e1260d20d911813f13d1310f70b00f113610f10e1281181191051040e30fc0c71771810b00fe1080f411210211410f1331361070f40b110513012d13812e0c60ef13611e0bc0f41491551200e50e21060d513014511f0eb11b13d0cf0f510f 1815 (by decide +kernel)
def c42 := ck 11 19 643563 40 632808 0xe70f715e1640ea0d80d412711d0d913313a0ea12e1330c50e20e012d1541380f00f10f90f812011c0b314615d1230c51010fc0c913614712e0fe0d5 1879 (by decide +kernel)
def c43 := ck 11 20 660694 64 643563 0x12511c0c91021031071591570c60d50f210312b1041201300f910a10f10b0d10b017215f1010f60ed0ee1031260f111711e12d13b0dc0b91130f911515a1440bf0e61251250d60ee10815214b0e210f0e50be11a1481240f612710b0f51170e4 1919 (by decide +kernel)
def c44 := ck 11 20 677775 64 660694 0x1611040c410a10f1130f00cb13b13b1211220e60cd0c914412810413e0f20f811c0f70fc0d20f91671680cd0cd1091080eb11d12e10510d12f1170d80db0e81181551360f91160951351330de0d814214f1090fb1000c40f610e14c1480db0ee 1983 (by decide +kernel)
def c45 := ck 11 20 694771 64 677775 0xd311412714c1450b60cd11c12b0ee0d113613011f1210d40ff0c90eb15214d0ee0f71150fa0f61080fb0ca15a1630f30e50cb0f912210111c1391080da13213508b0f410c14f1490ff0f50d40f511b10d10b0f912e14b0f30d01030f30cb156 2047 (by decide +kernel)
def c46 := ck 11 20 709505 56 694771 0xda0ec0d412a12b0cc1181481180ea10d0e60d50dc15c1550fa0e70df1221170c111410f11e1431280e209c11311210f1361210fe0ee10b1140f70d10d716f1690c40f91070c510913010911410e11a12b0d90e8 2111 (by decide +kernel)
def c47 := ck 11 21 726478 64 709505 0x1551101000fb0ad10911911c10a11011211d1170bc0f710a0c316716e0cc0d70ea1290f80f010211c13411510c0fb0d00b513314811910c10d0da0fc1240f90c111014d1510fd0b01020f110710513d13a0af12e1330d90db0e910014914b109 2167 (by decide +kernel)
def c48 := ck 11 21 743269 64 726478 0xf00d715c1590de0e40eb0fe0c61351470f90f711510f1070c80fc0de13815211d0f80b80da1361220b81361330fd11210f0e30ce0d91321581370b51021120e51081030f610314d1520ae0eb0ed0e811b12612f11c0d40f71281100c10c414b 2231 (by decide +kernel)
def c49 := ck 11 21 760028 64 743269 0x10b11a0f60c614714c1020ec0d30e40fe10413813f0fc0b51261300d60bf11011f13b1410dd0e70cc0f212d11010711011a11e0d510511009a10a16a15b0b90f20f10fa1160ee0f713210c11c1330da0b00ef11f12113012b0eb0c41201170e5 2295 (by decide +kernel)
def c50 := ck 11 21 776660 64 760028 0xd81001070ef1111130f81301410ca0c90f30f91011441490d50e90ed1131220c40d313e15110e0df10f0d20ae14312811210f0f41111060f60d30fc0e914015e11b0900ea11810f0e511312a1091051230fa0c60ee0c81611510df1100e70de 2359 (by decide +kernel)
def c51 := ck 11 21 778749 8 776660 0x1140dd0c50df15b1560f30e8 2423 (by decide +kernel)
def c52 := ck 11 22 795377 64 778749 0x1081000ec0f60f30b916c1710c20cb1080e210810210f1220fc1131131060de09d11d1341311230f90d70ca12b1250b710212b1381250d10e50f10de0f21511470d40dc12011b0c31050e60fc14c13e0f80e60b70f611c1240e512a1340c311d 2431 (by decide +kernel)
def c53 := ck 11 22 811928 64 795377 0xef10a0ee1021010d40f51131491410c90e70ac12b1160dd13b12f0c61101200f90c10d610715114f0d40ea0f90d70fd1270fe0e212f1361060cd0ea0fa0bf13314b1230f80ae10c1320e90c50fe13f12410d12c0ab0d60ed1211241191090f7 2495 (by decide +kernel)
def c54 := ck 11 22 828460 64 811928 0x1580b60da1061190f50bf1240fd1201441060c20e10cf1171251171131060f20e61181030d20a916615e0ed0eb0db0ee0e811610a1141180e412c13208e0ef0fd0f61381481150b10d711e10a0f80d910e13f1290e60f40f90bf0d414914f0ed 2559 (by decide +kernel)
def c55 := ck 11 22 845016 64 828460 0x15d1590c30e70d510811d0eb0cb13612d0fc1121020d30a610a14212310b10d0c51120fc0ef0ff0cb1161521460c20b61090fd0dc12812c1110d910a1260e10e20c50fd15213b0ec1080d50b312e1270d01011301230f70f90eb0cb0ed0fc151 2623 (by decide +kernel)
def c56 := ck 11 22 851059 24 845016 0xc511f1340aa0d31031431470f30e10eb0cb10510711f1160da12c1240d40e30ec0ed0dc 2687 (by decide +kernel)
def c57 := ck 11 23 867449 64 851059 0xfa0db0fa1130f40d50d91591640ab0f50fb0c50f011912d1140f20ed1161130d50c20f711d12f1381110ac0ca10e1230ed0e41311141021190d10f10f209915b15d1000be1031050e30fc10c0d411713e1240f80c00d60e912110b11f12f0e4 2711 (by decide +kernel)
def c58 := ck 11 23 883780 64 867449 0xed1090b41121130e00ed1081341320fe0ab0e60f80f610514013e0a00f212b1020cd0e40df13a1401120e20de0e70bb13b1250d41211171000f20ed0fb0c30da1511530fc0d00c410f1190db0e612c10c1021301050c00b31111011341330e9 2775 (by decide +kernel)
def c59 := ck 11 23 900015 64 883780 0xc30cd0f91050da1091041080f812a1360b60e30e10d612313011e1120c80d910e11a0fd07d14114a1140f50ef0d70cc0f41241231170e50f11231000b50fd0f90d915715b0c10d50cf10c10f0e710a11011e1010ef11d0d40b80d814b14d0f1 2839 (by decide +kernel)
def c60 := ck 11 23 916285 64 900015 0x1050a70f70de0fe1180d712312e0cb11912b0c70c80c712712f12511a0cb0db0ec1140f90f00dc12514810c0c00e21000c90eb15113e0c60f60f31101030bd0f10f613a1340fa10b0ad0b613011c0e21171250ef0f01120f30c90db0eb15a159 2903 (by decide +kernel)
def c61 := ck 11 23 926509 40 916285 0x1090db11412b10e0f20e30ae10e0e51271461100d40ac12912c0b40da11112212b1120e70dd0cb0db1161331110ea1001120e20e810d0d20be15015a 2967 (by decide +kernel)
def c62 := ck 11 24 942719 64 926509 0x11a1290e60f812212209e0dd0fb0e41361470fa0d50e00d411e1140c40e513e1340eb0e80f70ec08a1321391220ff0c91031090f20df0da10910c1391440b80b40ef1061090f21231200d51071090f20e30c30d61621590b41050e90d00f2117 3007 (by decide +kernel)
def c63 := ck 11 24 958833 64 942719 0x11611c1050d81031121010a30ca12f14011a0f80ef0c30d111d11d0c311b10c11312d0b60ec0e70de0e014b1570d80a711210e0e80ea0e310112412910b0e80dd0b20ec13011d0f311b1080ba11410f0d40d20d615614e0e30df0c70f310b0d8 3071 (by decide +kernel)
def c64 := ck 11 24 974918 64 958833 0x11d1390cf0d710a1100e90c30d412914f12f09d0f81010ae10b11f1100ef0fa1221070d00e20ea0c612114212b0e70cb0ba12611c0c30df12d12b0ea11510a09d0e80db1251421090de0f10f31080d21000f90ba15415a0cf0cb0d90f50eb107 3135 (by decide +kernel)
def c65 := ck 11 24 990911 64 974918 0x1110e40fc0e40d41221010a40f614c1430da0da0e00d80ed10611512410e0af11b12c0d10a71060f112913e1080ed0970fe1051050ff0e011d1250f80e70ef0e90ce0ba1651550bf0f50e00f50fe0f50da0fb11411b1281000c00b70ec12a0ef 3199 (by decide +kernel)
def c66 := ck 11 24 1005464 58 990911 0xf80ee1011321350d809b0fc0fc0d31251381050db0d111710f0c70ef0ad14f14a0e40f90f30b40d012411d0e81031180f51010f50c90eb0d610314d14f0af0c20f11101060bb11011e0f211f11b0cb0ed0b20e412c130 3263 (by decide +kernel)
def c67 := ck 11 25 1021423 64 1005464 0xe811011310611c0be0c60d610212d1141131150930f41241020b90d912013f11b0db0de0d50e60dc1161351150b510f1230d20e70d70f40e01421520ce0da0d20d11221150b51261240f30f31031050a90b81211441270e80e10d90fc0f80eb 3321 (by decide +kernel)
def c68 := ck 11 25 1037352 64 1021423 0x12d0c710a1280da0ac0e50e81311430f90d30f50d10f110b0fd0d10f114213d0b30e20fc0b90ed10f1371260c90e50ed11c10009a0ed12211d1201170cb0cf0b112610f0ed11210a0f31020fc0d00fb0d80ac16215f0d30be0ef0fe0e20f210d 3385 (by decide +kernel)
def c69 := ck 11 25 1048777 46 1037352 0x10012b1000cb0b60f01000f013f13e0be0c00fb1150f60cd0d81101371230d90ef0d90d80b514512c0dd1090f40fa0f10e40f40ce0d51471400fe0e308c10c10c0f30de11b 3449 (by decide +kernel)
def c70 := ck 12 25 1064639 64 1048777 0x1240f90cd0d60c90f713d1290f70f90c20ca10e11f0dd0ac1401300ee1080c80e70ce0d61251391160d20c511b11a0a50f60f70e712613e11309f0de0d410710710010a1091030d80ff1080df09b0f115514c0c50e61000ad1061110db10e0fd 3495 (by decide +kernel)
def c71 := ck 12 25 1080455 64 1064639 0x11e0be0cd0bc1351381120fd0c40d60ec0ec1130f60ea10611c1220c90c01020e00b614c14c0eb0c20df0fb10a0f20bb0f71211260ff0f810708c0cb12211b0ff1110fa0e70e61011030b10fa0d114c15f0bc0c00e80f50ed0e71131210e10f3 3559 (by decide +kernel)
def c72 := ck 12 25 1087355 28 1080455 0xe60c30ce0fe14213e0a70ff1000e20ed0ee0fa0b91191491250bd0d70d00e01160f80fb1300fe0ab120 3623 (by decide +kernel)
def c73 := ck 12 26 1098949 47 1087355 0xaf0ef0ee11210b1171140b51040f50f10fa0bf0bb1591550cd0d50eb0e90bb10f11b0f80fe0f810210d0eb0ba0d00fc1001341320e40cf0a11241270ad0ee1141151140fc0e4 3651 (by decide +kernel)
def c74 := ck 12 26 1114967 64 1099128 0xda09013b1390fe0f31020c90e210d0f30db0c112113d1230cd0cb0c90fc0f70dd1381250bf0e811311a0b30c40fb0e813d13d0cf0ef0d80af1131190e80dc11612b0f00d41040d60c40cc13f1440ff0d00c41041000f20c30fc1180fa12112e 3699 (by decide +kernel)
def c75 := ck 12 26 1130762 64 1114967 0xdc1471450d80cc0e70fb0ed0dd0f91040c913813c0ce0de0b30f50e61041271130f20e20c51191190b10b410b1441280d71000d10b70eb11b0ff0ff1090e01131150b30de0f70c70fd14c14c0a90b70f81050e90f80d311211e0f61110e70db 3763 (by decide +kernel)
def c76 := ck 12 26 1146393 64 1130762 0x1620af0e60de0ce1180e20e40ff1120ff0fa11f0e50a50bc11610b1171210f50cb0cb10e1010e10cd0e113213c10b0930f90fb0a80fd12d11f0ef0cd10a1120cd0e90d60c912013111b0ff0bb0be0e01261080ac1281250de0fa1090de0bb0da 3827 (by decide +kernel)
def c77 := ck 12 26 1161957 64 1146393 0xb80aa10010e0e70db12310c0dd10c0ff0e70cd0ca0c21421420f10d30ef0ee0b511a1140ab0fd12112c0ff0c40d60df0cf10611012612c0920e211f10e0b90c20fd11612311d0ee0cd0be0df0fb11210c0e61021100eb0e30e90e80d70aa15f 3891 (by decide +kernel)
def c78 := ck 12 26 1172808 44 1161957 0xf20eb1051070df1211370910d70e10eb0ec1311340dd0db0c110410c0e40d20c31411400d00ef0f90ba0bc0ff12a1190e30fe0e80ef1110c40ce0fe0d21301490fb 3955 (by decide +kernel)
def c79 := ck 12 27 1174962 9 1172808 0x7910913d13a0fe0b20e50e30f0 3999 (by decide +kernel)
def c80 := ck 12 27 1190878 64 1175200 0xd81541520b50ba0eb0f00da1000fc1091030ec0f510e0fc0910e10e01381280ed1110c70a51111170d80d60f51271200ec0e80b90e80ea0c11411430dc0b30ff10f0e90c80ea0e60fb1331290db0d10d80ab11a1210d510a1200dc0e70f6100 4009 (by decide +kernel)
def c81 := ck 12 27 1206344 64 1190878 0x10f0ee0a70b71101020e410b11f1020a41191210ac0dc0c70f614d1380b30f40d20de0e10fd1180d80eb12311a0e00c10f20ca0d510e1391270cc0d20c71131120cc0a413011e0fa10c0f20d30b80c612510b10b1110c71000fb0d90e90f20c5 4073 (by decide +kernel)
def c82 := ck 12 27 1221902 64 1206344 0xb80e70df11a11f0ef1000f30cc0ef10b0e10c80ae1511510d40d60df0d90cb1100f01041200c70fc1200ed0c00b01030f411313c11908e0e70db10910d0b70f410f11d1150ca0e50f20c00aa1391440f50d00f00ed0ee0ec0e50db0dc11e12e 4137 (by decide +kernel)
def c83 := ck 12 27 1237519 64 1221902 0x12a1271060ed0e30d60ef0fb0e60d20ee0ec13914c09f0c50e50e30f30e212112d0c60dc10e0fa0e20db0a11041331300e90db10008d0f01221070b611111f0f30fb0e30cf0dc0ce0e513d13e0e50b80c31211070a31000f50fe1131181090b9 4201 (by decide +kernel)
def c84 := ck 12 27 1252795 64 1237519 0x930da1080d70e60f70e10f10ee11f1290e10cb0d70aa10d1110f611f10f0bb0ce10b11d0b60b90e91351310f10ee0b50e80d70e31151100f20df1051150e90a00fe0f309f14d1450ea0d50af0ef1011020d40d41221210dd0fb10a0bf0ac0d4 4265 (by decide +kernel)
def c85 := ck 12 27 1261124 34 1252795 0xd50c812811e0f00fe0be1091180c10c70d110311d1201100e30b20ad11d10e0d10ee1170fe0f90ff0d10f00c70c50e6150152 4329 (by decide +kernel)
def c86 := ck 12 28 1276590 64 1261124 0x12f12d0b50c21041160dd0af0ec0ec12e1340d80db0e90bb0bf12a10a0f10eb0ff11a0be0f80ef0c60c50f214313e0cf0c40cc0e91110e90b61231140d611211a0ce0a50db0e711212610d0ec0d10d90f60e70ff0ea09313d1490fa0b60e10e4 4363 (by decide +kernel)
def c87 := ck 12 28 1277541 4 1276590 0xe70f20e30f7 4427 (by decide +kernel)
def c88 := ck 12 28 1293213 64 1277678 0xf01221280eb0ec0d10b41201170a60c211d1341120ca0ee0f10891000fc1151200e50c90fe1140d10c60e30f00db13614a0cd0b00cc0f30f70f70ea0f411e0ed0e71050dc0e90ad0b31531400d20f60dd0ca0eb0f41000d10e41171161120f6 4432 (by decide +kernel)
def c89 := ck 12 28 1308464 64 1293213 0xd70e70bd0d91120eb0dc0eb0ee1301240ba0c90e60f00a311613d1200b50d60f90fe0e80d40ce0df1301180f81100a40cd0c011c11d0c111711b0c20f41060d80d10db0b41431480fa0a90ce0fd0ec0d40f510c0f00e711b1160c70d20be0e5 4496 (by decide +kernel)
def c90 := ck 12 28 1323882 64 1308464 0xbb1081100d80f110810410f0d50c20d80ce0f811312411c0db0791151160e20c80c512711210210e0ca0cb0d70c010113110a0d70f00f20fa0c90ef0f50b20df14e14b0a50e70c60ce1090f60d71131120e10df10f10d0a809e10410f12411e 4560 (by decide +kernel)
def c91 := ck 12 28 1338680 62 1323882 0xa71291240990d10e60cd11312e11a0df0bd0da0d51091070c60cd12d1290db0df0ec0db0b20cc12f1320fb0cd0e20e00fe10908f1060ef0f512e11f0dd0af0b10fd1100d210f11e0dc0e80e90fb0f50bc0d30bb14d1510c10cd0f60d7 4624 (by decide +kernel)
def c92 := ck 12 28 1352789 58 1338939 0x1010e00fe0b00bb10410d0e00ed0fa10410a0f30d40c00de0f40b214c1580a30d50cb10a0fe0c40df0f30fc1181170d80f10c909c0f41201140e71030f90c10ec0fd0f80b80b512213b1200cc0b90d70ef0e20ef0fa11a 4687 (by decide +kernel)
def c93 := ck 12 29 1368086 64 1352789 0xca0e00d911b11c0c70f210f0f40e30cb0cd0e30d41321320f00d70bd0b911b11a0a20e11251130dc1060f60bb0d20ad11412611a0fa0ac0f70fe0d00e40f50d70d212c13b10507d0e50f70bd1081001081120d50d30ff10a0d50b80b012713c 4745 (by decide +kernel)
def c94 := ck 12 29 1383376 64 1368086 0x11a1170cb0c610b11b0bf0a70ea0fe10c1271140c30bf0ce0e51090ff0cb10a0ff1031060ab0fb0f40920d614c1410d40c30dd0f20e00f00ed0c011510410011e0d90c30990ff1080f710a1170f10a20f71140e30ba0dd0d313f1460c00cd0e9 4809 (by decide +kernel)
def c95 := ck 12 29 1398580 64 1383376 0xfc0f40f10e208d10d1361200dc0d80ea0d008e1301180d41040f70e91000e40cf0da0cf0d911a13e11e09f0b40eb10e0ed0b810610a0f30fb1011050a30d70c70e413512a0cc0ee0fb0a90fb1010e20d50b51441400c50e60c80cd0dc0f30f8 4873 (by decide +kernel)
def c96 := ck 12 29 1413787 64 1398580 0xb61111241140fb0b60d70df0c90e111a1280f60ad0fa1130e50b50e10f50b813013f0e60d60c40b11050ff0f70cd1081250d20dc10d0f10960cf0e31421330c30f70be0dc0fe0e10df0f20ef0ef1261290a10c70ce0f70d810012e1150ba0cc 4937 (by decide +kernel)
def c97 := ck 12 29 1428860 64 1413787 0xc90c80d80e30c10e513511d0e00ea0a210e1190bc0be0dd10f1230fc0fc1000860c60fe1070f20fc0fa0f30e70f10ee0c20f30c30bc1501540c10a00fa0e50d50f70e50f70fd0ef1061070dc0ca0c20b112911010111b0cb0d00bc10f1150b5 5001 (by decide +kernel)
def c98 := ck 12 29 1444127 64 1428860 0xdc0ee1291250eb0a60c510e10d0b50e60d011412e0f70d30de0df0b80bd1261290ee0d50f30f80d60e40f60b90d50fa1301310d30bc0c00d710b1000af12312c0a31011140dc0d409d0e71051301230c60dc0d40e30d21080f90bf0ec128129 5065 (by decide +kernel)
def c99 := ck 12 29 1447800 16 1444127 0xd70d10e30cc0d00fb0ee0f50ea1000f210011f0a20a5102 5129 (by decide +kernel)
def c100 := ck 12 30 1463011 64 1447800 0xef0bb10e10e0fb0d50eb1150ea0bb0c90d00e51351260d10fb0cb0a80f311b0f409511011e10d0e60d00f20b80c20ee10c13111b0960da1030fb0d90ba0ea0ff0e81281330a90c70cf0cb1070ff0f01060f60ea0d90eb0fb0d70c4094155148 5145 (by decide +kernel)
def c101 := ck 12 30 1478071 64 1463011 0x1080c30c91181090a50af0e812312610c0cd0cf0e20ac10c0f40e61090ce1061260dd0a80ee0dc0c40e413b1430b30c00e40e21010f10b10e111a1170ec0f80f10b90a90d71241110e61060f30b50fe0f60cf0e10cd0cf13d1400d40c809e10a 5209 (by decide +kernel)
def c102 := ck 12 30 1493166 64 1478071 0xf90bd0c10e614714f07d0e80f30c30c010410b0f60fc0d40fa1040de0dd0a00e90f311312010b0e408a0d31150fd0d00c31141160e61040e50c20d40d90a814213d0d20d10dd0f50ea0c60f40f60a21201351040d30b80cd0ce1040f70ed114 5273 (by decide +kernel)
def c103 := ck 12 30 1508228 64 1493166 0x1291000b90b80dd0df0f30dd1211230c00b910d12509b0d50da0d01271280f80df0bd0d80c00f81190e40c011e1110d50ef0cf0e30dc08b12d14010b0c90cc0c21040fd0c80c710b1000ee11610a0c20a80c21040f50ff11d0f30c50ee0d50f7 5337 (by decide +kernel)
def c104 := ck 12 30 1523286 64 1508228 0xe10c911e10d0fc1080a40dd0fe0fd0e309b0cd14112c0d30f40dc0b10d00e01120fc0ef0ff0ca10a1020c20c10df0f10b914114b0bf0b40c70ee0fe0e80c50ff1000fb1050de0e90f208f0bf11512c1110cb0f10ee0aa0fa1090cb0c50ea11b 5401 (by decide +kernel)
def c105 := ck 12 30 1538219 64 1523286 0xfa0b00c51000f70d90dc0be10f1321140b60c00ee0d30c00f212c1240a60ed0f50ee0f30ba0d20d60f71271200dc0da0d707712711f0b00ef1170ff0d90e90fd0d80b00cb0df13013a0ea0a00e50ee0e90cd0f00f20e00f011e1210bd0ad0dd 5465 (by decide +kernel)
def c106 := ck 12 30 1546028 33 1538219 0x1080f20eb0e80ff0f10ba0f00eb0b40b614c1470cc0c80bc0ef0de0ed0f50c411610c0c511111609a0cc0b3102118104109 5529 (by decide +kernel)
def c107 := ck 12 31 1560976 64 1546028 0x1010ea0b80ed0be0f711312112908d0b00e30fc0f30d20f51190ed0c910c0f30c80cf0c00c013e1410cb0cc0f40cf0bd1010fb0dc0cb0fe12d1020bf0ee0aa0d20f30e211b1260e80b50c310c1140bf0901130f911411a0dd0e20af0cb0d9107 5562 (by decide +kernel)
def c108 := ck 12 31 1575980 64 1560976 0xf211e11b0dc0de0b00c50d71191000d61071040d00cc1050fb0a00c90d513d1400c30d30d80b80ff0eb0c910b1060c90ff11c0eb0b10ae0f20e10ea1311220b70df0bd0e910a0e20ce0ae12a12e0ec0d30d60f50a40b212811c0ef0f30d30dd 5626 (by decide +kernel)
def c109 := ck 12 31 1590831 64 1575980 0xb00aa1050f911610a0c70f40d60ef0ec0bd0f30d70b114c14e0aa0b90da0d90e40e70ec10a0f80e60df0f70ff0ce0bc0a210a12c10c0eb0f90b60c10d911110309610310f0ff10c0dd0a90e30e50ad1011331210d508b10a1100c10db0d50df 5690 (by decide +kernel)
def c110 := ck 12 31 1605712 64 1590831 0xbf0d10ea0e00de0f20d10d10e30ff11e10f0e00c70990e11011000cd1191280910ea1060f20cb0bf0b510c13311f0d50ad0ec0e20b10ff10f0dc0e30f410c1110a60d40e80be0cf11e12c1040c70cc0ad11410d0b50bd0fa1250fa0e51060d3 5754 (by decide +kernel)
def c111 := ck 12 31 1620664 64 1605712 0xc40c80f61090e410b1240a30cc0d90a311510e1020f60dd0e30d60da0f41030940bb13b13c0ec0ba0d30de0bd0eb0fb0f010a0f80be0f61160eb0800dd0f40e211e1260e90d50960e110b0ed0cf0e40e91151190c20e40e40bc0d70a614613f 5818 (by decide +kernel)
def c112 := ck 12 31 1635533 64 1620664 0xed0e60f40bd0990da13011a0eb0f50bd0de0e20ee0e00cf0e70d711d12f0ea0ae0aa0ee0f70bc1071240f60cc0ce0f71080ce0b30da0c61371390ba0ef0f00980c610e1060dc0d110d10a0d90f40cc0d70bf0d40ea12d1390ce0a50cd100100 5882 (by decide +kernel)
def c113 := ck 12 31 1647128 50 1635533 0xf80e60ba0ae0d80f41051050fb0fe0d908b11c1140af0c20c512012b0ff0d00d20c80cd0d80f110510d0e60b911510c0b00d10d90df0be12013c1090920d70d50d810c0f709111e1150e5 5946 (by decide +kernel)
def c114 := ck 12 32 1662075 64 1647128 0x1011251050dc0cc0d80d90df1040cf0c70d91321390b70b50ea0e509b0fc10c10f1050be0d30fd0f30e20c10a010e10d1071150e50bb0ad0cb1160fc0be0fd10c0e50ea0fd0c40d50e30a70da14a1480940d50dd0e30f10bd0fc0ed0c811510c 5996 (by decide +kernel)
def c115 := ck 12 32 1676803 64 1662075 0x9f0f41030d80cb1030f010c11e0a50cd0c00d70fd0d911f1330ba0a50ef1090f00b30ce0d61101251020cc0d60d00c10be11511c0d40df1050eb0d90e60d30d60d30aa1451380d10f20870dd1020f90bb0e31130fe0d00fd1110d407d0ea0db 6060 (by decide +kernel)
def c116 := ck 12 32 1691614 64 1676803 0xba1111110d10bd0c20d70cd11c11e0f00ee0cc0b20e110c0f30b60ae1291310db0dc0f30a60da0c10f012010b0e60d30c310e10808e0dd0f80c310213511a0aa0c20b40f70f30e40ea0f41030e80e30e40ea0e60a909c12713a1120aa0e70f1 6124 (by decide +kernel)
def c117 := ck 12 32 1706450 64 1691614 0xb10ef1261170ec0ee0c80a50f90eb0e20f80be0f71161080f50930db0ef0c20bd1371370c90c50ce0f30f60dc0c30c80f01181130e70ed0cf0b50981231130c31091000d60e30da0f90dd0a50db0de13613f0c309f0dc0f60ca0ee0d5107103 6188 (by decide +kernel)
def c118 := ck 12 32 1721162 64 1706450 0xd00e30c00d21140eb0db0ee0fb1020e10e20a80cd0de0ee10f1201040b10b50d011710a0810e11130fc1051010bf0e90b50b90e410c11d1030ab0f00ff0cd0d20eb0e10b10e31381380ba0ba0d90bc0f00f60e20e811010709910a1140be0b5 6252 (by decide +kernel)
def c119 := ck 12 32 1735944 64 1721162 0x1190c80c510d10e0b10c60b20ff0df1251310b10db0d70a410010a0d50c10f311a10f0c90cb0f30d30920e21241290ee0c70cd0d80ff0e50c00d00ec0fb10111110f0ac0880f50e70f30ef0f71130d50c20f80f80c90d60d20921541460b80d4 6316 (by decide +kernel)
def c120 := ck 12 32 1750611 64 1735944 0x8b0bc0df12d1270d60e50db0be0a910110f0cc0ec0fc0e31010fb0c50b00e80df0ac12913a10109f0a71040ff0c50df0d70e31110fe0f20f80b80d20ae0c912411d0cd0f80fc0b00e00f20ed0d40a10eb12e12c0e00b70cd0c00eb0f40c3113 6380 (by decide +kernel)
def c121 := ck 12 32 1751770 5 1750611 0xc10ea0c90fd111 6444 (by decide +kernel)
def c122 := ck 12 33 1766551 64 1751770 0xb30ef12612b0e409d0e00df0cc0bc1181110dd0e10d71091000970e80dd0a510d12610e0e70d40970d31070ff0ce0ae1231180c20f90f50cf0ad0c40d511b1261010af0da0e40e30e50c70ea0ec0b912813f0c00b40cd0ce0dd0ec0f0110106 6449 (by decide +kernel)
def c123 := ck 12 33 1781221 64 1766551 0xce0e60ae1070fb1031190b20b211210b0be0930ef0eb10e1130fe0f10950d20c70fe0f70df0ef0e31040fe0c50db0e10cb0be0ba14c14d0960d10e50c90e60fc0be0dd0fd0f10ff0ff0ed0d409c0ad1150f60ee1130fa0d10a60fa0ff0d80c9 6513 (by decide +kernel)
def c124 := ck 12 33 1793300 53 1781221 0x9e0fc0ee0770e310110b0f30d50f50ed0dc0ea0e20ab0dc0da0e51361310a50ce0a00f910e0c30c510a1070d50f31070d60bc0ce0af0e51301180d80d80d60e50b60f70ff0d209511f12e0f90db0b0 6577 (by decide +kernel)
def c125 := ck 12 33 1808332 64 1793569 0xeb12912009c0d20ff0f60db0aa0e40e10cb1261280e20c20b60d20c31150fc0ae10d10f0d30d80f00e70d60a60a513612d0f40de0bb0cb0eb0db0e00e70d61000dc10c1290ac0a40d30ec0d00ee1241120c90c40c71010f20cf0c80ae113133 6631 (by decide +kernel)
def c126 := ck 12 33 1822927 64 1808332 0x1000de0c40981221140e810b0e30ba0b90b010410b0e00f21070be0ed1050ab0eb0de0b50c213c1450d20920d90ed0d50d90e80f30ed0ee0ee0f20f70d60ac0b50de10a11a0f70e60f40a40b411810e0900e40dd11f11e0cf0e10bd0c70d90ce 6695 (by decide +kernel)
def c127 := ck 12 33 1837508 64 1822927 0xf70ce0c30e30d507912d1260f40ce0d40f90d20e10dc0d00d60ba1211290f60d00c00950f71070d50cf1161050c90cd10510f08f0b80e30d812d1310b80d60de0ba0e30e20f10f00bc0f31201160a30d10db0c90c30e71261180de0c90b20f5 6759 (by decide +kernel)
def c128 := ck 12 33 1852234 64 1837508 0x12512d0d20d20a20fe1120b60b30f70e90e311b1110d30c90980da0f50e31070f50de1000c70d60ef0ed0ca0a50c31441420b20ce0df0cc0bb0f30f80d40fc0f60cd10310f0bd0a80d00d60f70f611b12a08f0b90e20f40f60d30af0f010f10d 6823 (by decide +kernel)
def c129 := ck 12 33 1859495 32 1852234 0xe10ed1170fb09810910c0c10d40c50aa0f81241170dd0da0d30b80be10c10f0a60cd11e1090e40e10ca0e10a50e00cf 6887 (by decide +kernel)
def c130 := ck 12 34 1874052 64 1859495 0x10d0d50ad0a31021281130e10d60c80b80dc0e40eb0fb0ea0d10f91060ed0c409e0fd0dd09513d13c0d80b40cf0c11020f70b70d80da11810f0c80f80f00a20ae0cb1211070e90f60d70d60cf0f10e80c00d30ca10513111f0a009d0f30d80da 6919 (by decide +kernel)
def c131 := ck 12 34 1888523 64 1874052 0xab0d20c80dc0c90c31021160de0e20e60d61070e20ae0b60e50e51161150ee0ec0980a510e1050d20b010810a0e00ff0dc0c70e00b20be0eb13112e0ae0bb0ec0f90b90df0f70ba0e20f411f12209c0d30c70b50ef10a0d81001160c40b40f2 6983 (by decide +kernel)
def c132 := ck 12 34 1903227 64 1888523 0x1151190e00960ee1100ed0990cf0d50f111c11c0d90b90e20be0a91181000cd0e60ee1070f00b60e10ec0b709f10812e11e0da0980e20d30f11000960eb10e0ee0df11110508d0bf0c50ef0fa1001070eb0c80cb0e10f10d60db0cc0a0149142 7047 (by decide +kernel)
def c133 := ck 12 34 1917691 64 1903227 0xe707c0d611f1230f80be0e10df09c0c51120f20ef1090b90e110a0e30b70ca0d30e20cd12f13b0b70b40ac0f50f30d30e50d11050fc0e00ef0df0e40aa0c70ab1351370bc0e10fe09c0e50ec0e10e90ab0eb11c1120ea0d10a60bd0f70da0d6 7111 (by decide +kernel)
def c134 := ck 12 34 1932220 64 1917691 0xc40e50d10b90dd12311f0c70c00de1000e20c40ca0d30c41221190e30fb0b10af0b91081070cb0d211210b0a40f71060a90d10c70b11311350e90b90b60e50ea0da0c40f50f60c61001160fc0a90b80d90c30ec10110e1030c40dd0b90e1111 7175 (by decide +kernel)
def c135 := ck 12 34 1946701 64 1932220 0xf909d0ab11411109e0cc0c61081130f30f50e50a30bf0dc0ce1121040d70e60e10f40dd0bf0e40de0b60b71441480a70c40d10c50e20f20de0c710e0fd0c50fe0f10e10d405511210210010c0f20ca0c40c10ec1020cc0bc0e60f412111c097 7239 (by decide +kernel)
def c136 := ck 12 34 1961273 64 1946701 0xb01201270df0c30e00dc0b60a110511e1060d50cf0e30d50f40df0b10cd0ef0e11161280d90a00c00bd10710009e11810f0c00e80e80ed0d80bb0c30ac1251361030900ec0eb0a90d90ff0f00c20da10d10b0e70db0a50d70cd0cb10610910c 7303 (by decide +kernel)
def c137 := ck 12 34 1970527 41 1961273 0xe80dc1030e20ca0d50ed0f70a90a80e61381270c40dd0a20da0ec0cf0e50eb0f70fc0b010c12509a0ab0d80e40c711b11e0e70e20960dd0eb0eb0eb0c1 7367 (by decide +kernel)
def c138 := ck 12 35 1985020 64 1970527 0xe90f408c10813111f0c208b0db0f20bd0e80f60f40f80e40c50ec1090be0c30ae0c713111a0db0eb0d40c40951111020c00d30f00ff1030ee0c60c90be0d90d00d713613808a0c00e70f20e90cb0af0fa0dd0fc1210ec0bb0e40a50b110010d 7408 (by decide +kernel)
def c139 := ck 12 35 1999387 64 1985020 0x960b50e21010e70e110e10709c0d31000f60c609a0e20dc12e13809d0d30d90c30d10d70f90fb0e90bb1081150ba0cf0d10ba0db0ce11e12e0d40ca0c50a81091050c809310911b0ea0e10f70da0ac0b80c110c10c0fa0f00c30d10ee0ef0ad 7472 (by decide +kernel)
def c140 := ck 12 35 2013879 64 1999387 0xf40e10a40fd0f20c40cb0a413713d0ce0ad0e20d20a11000e00eb1120e60c50d51051030980b20db0ee0fc1101100da0950cd0d30fd0eb0cd0d00fd1050eb0f50ab0db0ec0a30a31421320ce0cd0c00ea0e60c80e90d30bf0fc1081010f90db 7536 (by decide +kernel)
def c141 := ck 12 35 2028341 64 2013879 0xd71191270b90bd09e0f60da0ce0fb11410a0a70c31020ec0cc0db0a10ca1221290e10ce0e00bd0c20b311c11009410b0fd0d90f80d10ca0cc0cd0b50fc12811d0d40a00b20fd1020c10b90f20ff0e40f31080de0b90b40be0e20fa1161000b9 7600 (by decide +kernel)
def c142 := ck 12 35 2042814 64 2028341 0x1161020e71080ee0a50c10f70ff0d40a50b412811a0eb0f709c0d90d10b90eb0f510e0f30b60df1030fc09d0c40ee0c70c71301300c20bf0c80af0f61020c90cd0f01071010b80ec1010b00980cc1031291080bb0e80c90c20f10e90c20d80e9 7664 (by decide +kernel)
def c143 := ck 12 35 2057137 64 2042814 0xd60f90d60b60de1371180af0bd0d80c90d60b111511b0e80d60c30d60f61000a90a40ef0ee1161070d60fc0ab0800fd10b0d70d70f60f50e10e50e40d20d10bd0d90a41401450c109a0dd0eb0d20d30e10e50d90f10f31030fe0a00d30be0ac 7728 (by decide +kernel)
def c144 := ck 12 35 2071446 64 2057137 0xdd0900be0ee0e20d512211d0b50d009a11510e0900d70d00e911e1110cb0cd0d10d00980ec1111040d90cd0f90e80d10d20d70e70910e51211240f90a70b90c70e30f60e90a01131200a10f21120d80a40c20b80f511510a0f40cb0ba0e00d3 7792 (by decide +kernel)
def c145 := ck 12 35 2084760 59 2071446 0x1050a50b010c11e0fb0c70d40da0be0ac0df10a1071020e608110a1020be0d40b10ec0e20ef12411a09b0a90d30d60e70f90cf0f41010d50df0e20da0e30ca0890db1401330a60db0e10bd0c20f70de0e20d50e61010f40f9 7856 (by decide +kernel)
def c146 := ck 12 36 2097312 56 2084760 0xd40df0e90e90c90d00af10f1110ed0ee0d90cb0a80a410f10c0d80e60fb0eb0ac0ef0f80bc0c40d80ab12e13a0dc0b00b90c90f80da0b51071020cf0da0fc0fd0d30b10ad0eb0be11a1230d50e60cc0b40c3106 7915 (by decide +kernel)
def c147 := ck 13 36 2111665 64 2097312 0xff0ea0e10ec0a40c00dd0ae1221290cc0c70df0e00e90c30d00e80d00a41371390b80d50b10bc0e00ea0ea0d80ff1040c80bf0fd1040b30a90a910e1151080f10c10d30b60cd0f10f40c60e40e80ea11610806e0e20ee0af0c610012c12107f 7971 (by decide +kernel)
def c148 := ck 13 36 2126076 64 2111665 0x1311270bf0d40c60c50fd0f109f0dc0e20f90ef10311509d0c00a10e91050d30f31140d60bb0e80df0e00e20b80a70e91361300b00a90e80f10830f71050dc0e90e30dc1060e60c20cf0a90d70e310910e0ff0e70880bb1001040d009a0f1108 8035 (by decide +kernel)
def c149 := ck 13 36 2140308 64 2126076 0xc30c410a0e30fa1060bc0e80c10ac0a711e1140e70e50d30e60c40c41030ea0950cc0ff1221150c10bb0ba0d00df0e20d51041120cd0a41051140bd0930e30ce0e11221130d50ce0c30aa0eb0eb0ed0e909b11911a0cc0d80cf0d50d009b0d9 8099 (by decide +kernel)
def c150 := ck 13 36 2154587 64 2140308 0xc80880e710211c1160ad0c40d60e60e20bb0e40e80c20ee11d1130c508f0d40dd0cb0e01080fd0e70ea0a60dd1080dc0b60bc0ab1351300bd0e10f608e0cc0cf1020f10d10f10e30e80f30e90b30b40e40d40ba12e1360d40910c00f20e70e3 8163 (by decide +kernel)
def c151 := ck 13 36 2168918 64 2154587 0xe10e10d30e40d10d31020f70d71010f609509f0e30e110c0f10ee10c0ab0ac0f20ff0ca0c30c40cf1221250df0a80c80dd0c60c30e61161050bb0cb0fb0f90bd0d50c00c10db0fe12010a0b30d30c109212010c0950d61151010c50f20dc0da 8227 (by decide +kernel)
def c152 := ck 13 36 2183183 64 2168918 0xf410a0ab0c40c90a60fb12a1190a80d90eb0b30d00eb0f20ca0b00f71231140a70ce0d10b80c20fc0dd10c1190b10bf0d41020f90ac08c0ff0f80fb1110ee0c00be0b20cd0f70f90d00f30df0e61040c30cc0d40dd0bf08d14a1400bc0c90b1 8291 (by decide +kernel)
def c153 := ck 13 36 2197382 64 2183183 0xd90bd0cc0d00c10f10e90ad1070ef0bc11610e0bc0b50ac0db0ed0c91121210d80a80d10d90ee0ee0be0b10d112411f0d10c10e00d10a90b11121120d60db0f50c40ea0fa0a30dc0cd0b80f811b1170e60ad0880ec1090ce0c50e70fd0fe0bb 8355 (by decide +kernel)
def c154 := ck 13 36 2202127 21 2197382 0x1180e70d20a20cb0bc0f31060cc0d91060ed0d30c20f210107e0cb0be12a130 8419 (by decide +kernel)
def c155 := ck 13 37 2216388 64 2202127 0xff0e60ce0e70d40e80c80d00cb0c70c713b1570670c80dc0c80e20d90d30f70f00df0dd0f10f00ca0c80a20ba10d1150f40e50e60c40960f00ff0e30b70b011b10b0e80f50b00b60dd0cf0af10f11b0fc0c60990fe10a0c10a70e80d60c411a 8440 (by decide +kernel)
def c156 := ck 13 37 2230644 64 2216388 0xd50ce11b1190e00d60970bf0d60fd0ef0af1121170a60c81050f70ae0b70bf0cd12711e0d90df09c0e40dd0af0fd0f80c10d70f710f0f40b50ad0e10dd0951051211070d00cd0a30e71020e20ae0aa10310f0f60e30e80da0ac08a1000ff0e1 8504 (by decide +kernel)
def c157 := ck 13 37 2244882 64 2230644 0xd60fe0fc0df0f20e40b90ef0cc0de0ef0ad07e13e1370eb0ac0cd0db0b20da0e30f10de0f00ed0bf1031030ab0af0b40fa0d70fe1220f10b50b70b01031060a20d50df0ef1130fe0b20d50e30ab0b90cf11f1250cb0af0f40e50bd0ec0d30be 8568 (by decide +kernel)
def c158 := ck 13 37 2259040 64 2244882 0xe30c60cb0cb0dc12511e0c80b90920f40dd0d20d010c1160a90d80ea0ed0f109a0bd0d60d11291250a90e60e00a00b110d1000b60cf0f010e0f40be0e00d30af0c80c80fe12310e0b90a90ca1010f20a70cf0d60fd0e30f911c0cb0950ce0c2 8632 (by decide +kernel)
def c159 := ck 13 37 2273216 64 2259040 0xdc0810ed0f20e00fe0f00ed0e40850ff10b0d108d0bf0f411d1160d20c60d60b20c00ee0dc0f40ef0dd0ca0f81160a90aa0e60d50ad0f012c1200b60a90c30ea0d90ee0da09a1041160df0db0f30c60c70a80a312a1110d40f40d80c00d40e4 8696 (by decide +kernel)
def c160 := ck 13 37 2287414 64 2273216 0xd20cf0e80e30c70c70af1291320da09d0c60ec0c70981120fc0eb0fa0aa0e60f80df0c80b90b60d61111010f610909d0af0bb0f41070c90ac10b1040ce0f30e20c00cb0c20bd0c41371310af0b40db0e10dc0ce0c70f50c50d11161170cf0bc 8760 (by decide +kernel)
def c161 := ck 13 37 2301566 64 2287414 0x1120af0a70d50ba0eb0df0e511b1090970aa10e1040a60d40a60e61001131070b60d70be0bc0c00f81010e30be0f61020d10d00d20d40c60b40c41381300b10d10c30a61020fc0a70c91010f30df0ea0f61000780b30da0ec0f31031000ce0c4 8824 (by decide +kernel)
def c162 := ck 13 37 2315722 64 2301566 0xe80c00cd0b00fd1010ab0be0b412c12f0ae0e10e10b30b10cd0ed0fe0fc0e00d00d10e80f40de0780f30ed0a412112f0e40ad0a40c80f20ec0c80d60f10f30e60e20e10d20dc0c10850e412c11f0c50cd0dc0ce0be0d70fe0d90981010f90ff 8888 (by decide +kernel)
def c163 := ck 13 37 2322846 32 2315722 0x10d0c80d40e50d90db0b60a10e21171231040910af0f40d50d10d50d70f20e70c91071180ac0b20bf0db0b810210a0f8 8952 (by decide +kernel)
def c164 := ck 13 38 2337070 64 2322846 0x1301370cf0a10c60d00cf0e20ec0c40ed1070db0c00fa0ff0b109c0b90ed1081100e30da0f90680ee0fc0d00d70cf0c610111a0f70af0c00c20dc0ce0aa12812d0b60c60ca0e80f90bc0cb0c10c70fd1101030d30d10d00840d31120fe0a20fc 8984 (by decide +kernel)
def c165 := ck 13 38 2351148 64 2337070 0xed0f80fa0c10c70fd0ea0a90c90ce09814313c0a90c80d60d30b90d30ee0ee0d30c11071040de0d70b20c10c50cf0f20ff10d1010950bd0d01050ff08b0b21021030f10fa0e50b50c00ce09910e0f90ef0fc0ab0e80fd0c80b40f00cf0b30b9 9048 (by decide +kernel)
def c166 := ck 13 38 2365251 64 2351148 0x930f213311c0b30d10b20c80d70ea0cc0de1090f40981051140b50be0a60d50e90e211811a0ae0c10ca0c00e90f70de08c0fa10b1060f20900ef0e908c0b60fe11f0fc0cb0d30c20e40eb0d20b90cb0d40ef10010d0f90b60980ad1060e80c7 9112 (by decide +kernel)
def c167 := ck 13 38 2379389 64 2365251 0xef0d30fa1090c30ce0e40e00e90d20950a910e11e0fe0d10d80ce0b80a010b1050a70e00ef0f40f00e60df08e0dd0dd0aa0ea12711f0bc0a10c01000f60ad0bf0f10c40fe1100de0eb0c90980d60b01011120d50d80f90e20a30ea0f20c90c8 9176 (by decide +kernel)
def c168 := ck 13 38 2393405 64 2379389 0x9d0c70b91081271070ae0c00c90d30cd0ba10b0fc0c70de0de0ff0f30990cd0cf0d30a91281220cf0e90af0940f81000d10c50a711e10f0c00ed0e50d80910b90dc0fb1110f90c90cd0c60f00d30c90d30d20d00cb12c13509a0a10da0cd0c8 9240 (by decide +kernel)
def c169 := ck 13 38 2407544 64 2393405 0xd00bc0f40f30f20f40d40a01021160a109c0db0d10fb1090fc0f60b20a70bd0e80fb0cf0cd0e90e31000f10c00cb0d20d709e0bb12a1300ec0750f10e90b20f00df0af0e00e90f01040f80c80c30a60a81050ff0c21031100b60b70da0f90ec 9304 (by decide +kernel)
def c170 := ck 13 38 2421586 64 2407544 0xe20c90b10bb0df1231220b10c90eb0c00840f310b0e40cd0e70e50f20db0c20e20c409b0f20cb1201330b00c40980e30fb0e50a70cc1100e90cb1070f40b30c30ab0c70de11210e0ce0d70d90c00db0cd0ea0f307c0d41331240b80d60ac0d0 9368 (by decide +kernel)
def c171 := ck 13 38 2435645 64 2421586 0xcc0a90d60e00e31121090850e60fd0e90c30a60db0dd0b31121250fa0a00b90cd0b90fb0ef0c60c51041080bf0d80ef0d20b50c00871391250d00e60c20bd0d30e70d20ce0df0c70f00fb1071010830a70e30e30c20e91101060c80a90da0f6 9432 (by decide +kernel)
def c172 := ck 13 38 2446697 50 2435645 0xff0f10b50fe1010ad0f30f20a50db0d10b30b313613c0bb0ad0b80de0f50aa0e40e70d60e80e10fe0ef0c70cb0a40b30ec0fb1000ef0e10e00b10a610910a09a0ad0df10a1130fa0ac0d4 9496 (by decide +kernel)
def c173 := ck 13 39 2460702 64 2446697 0xdc0bf0a811d1260f10be0b50b70be1020fa0871071060dd0c70dd1080d40940a70e60e810e1180cc0b30e50b80c90f30d60d20d40bd11e1250b70ad0cc0dd0b40c00f81140ff0c90c30ba0f70ec0cb0bd09c0f81110f80e30f60cb0810cd0da 9546 (by decide +kernel)
def c174 := ck 13 39 2474785 64 2460702 0xfc0e00d80ee0ed0e00dc0e00be0ee0e509a0b60c413913909b0c60e60bd0ba0e00ed0df0be0fe0de0e510d0cc0ae0a80d60d80e50f610c10c0a308e0f21020d00c10c10c011010a0e90e90a60d00dc0900d711f1020c80d20e20e80ce0d40c5 9610 (by decide +kernel)
def c175 := ck 13 39 2488726 64 2474785 0xca0c40bd0bb1111221070b80810e20e60c70da0d30fa1000bb0ce10710707f0d00da09410211a0fb0dc0d60b60c40bb0fd0fb0b809711011b0e70c80d20d20b40bc0c40fa1111040cd0b20c60f30f90b60a10e50f20c01191200b60d009a0b4 9674 (by decide +kernel)
def c176 := ck 13 39 2502780 64 2488726 0xd40c30f20f40c010b1080870e50f60e70cd0840c00fb11e1040cb0e10bc0ac0d10e90df0da0e10d40e31070f80af0bb0be0e00ca0ad1361370980c70c60cc0f50ea0a30d00d50f71140e00cd0ee0b70a809811b0fc0db0e90e20e80b10de0ec 9738 (by decide +kernel)
def c177 := ck 13 39 2516751 64 2502780 0xed0b40d70bb0a513913a0b70a50dd0d70ab0d80db0fb0f60bc0e50f30d70e80d50890d80ce0e610c10a0e60c70b608b10d1080ba0a00ef1090ea0e40ec0c00ce0b00c60b510f11c0ec0c70a50f70f20a60d50ee0bd0b80f911d1160a90b60b9 9802 (by decide +kernel)
def c178 := ck 13 39 2530723 64 2516751 0x8e0e60ec0c10e610c1000af0b11011040b50ab0b20eb0db1111180c50d00ab0d50af0ef1070bf0c20f70f90f30d70a60e20ec0840b611c11e0fa0c30ac0cc0e00e60d60c00b80fa0fb0d510210b0950a90bb0d70ff0d80f01070ca0d00b90ed 9866 (by decide +kernel)
def c179 := ck 13 39 2544743 64 2530723 0xed0f10c40ab09312e11e0e10d90b90dd0c008710a1030c30ec0f20bd0ee1020b70b30ca0d40c00e21221220c80800c80e60f10cd0c20d40ed0f00ee0e80d40df0b40ae0b60df12511109f0f40e50a90cf0ea0eb0ae0ce0ba11b12a0c60ca0cb 9930 (by decide +kernel)
def c180 := ck 13 39 2558693 64 2544743 0xc70e10bc0b50ff10e0f20c10b40fa0f50be0c30bd0d50b71081230e50c90ea07b0be0fc0f90cf0b30f11100e00b00f70ee09e0b70c40cb1221230cd0b20ce0c40e70eb0990f40e60bd0ee11310e0a30a70cb0cc0cc0ea0ef1070ed0b80d20c0 9994 (by decide +kernel)
def c181 := ck 13 39 2572704 64 2558693 0x11111607d0bd0d30e110f0fd0dd0f00ae0a40c00e80e50e90f20c60e70ee0d80da0b30da0d40ae0ab14113d0a10bd0bd0dc0c90de0ea0b00e71010d60e30f80d80c60a40980f810a0e20f31020b90a90da0dd0ee0e407c0ee0eb11111a0b60a9 10058 (by decide +kernel)
def c182 := ck 13 39 2573599 4 2572704 0x1520d40be097 10122 (by decide +kernel)
def j0 := NxS.blk_listed (x := (69133301/65536 : ℚ)) (x' := ((270309 : ℕ) : ℚ) / ((256 : ℕ) : ℚ)) (by decide) c15 (by norm_num) (by norm_num)
def j1 := NxS.blk_listed (x := (87105469/65536 : ℚ)) (x' := ((340472 : ℕ) : ℚ) / ((256 : ℕ) : ℚ)) (by decide) c21 (by norm_num) (by norm_num)
def j2 := NxS.blk_listed (x := (129579248/65536 : ℚ)) (x' := ((506412 : ℕ) : ℚ) / ((256 : ℕ) : ℚ)) (by decide) c32 (by norm_num) (by norm_num)
def j3 := NxS.blk_listed (x := (281331107/65536 : ℚ)) (x' := ((1099128 : ℕ) : ℚ) / ((256 : ℕ) : ℚ)) (by decide) c73 (by norm_num) (by norm_num)
def j4 := NxS.blk_listed (x := (300790398/65536 : ℚ)) (x' := ((1175200 : ℕ) : ℚ) / ((256 : ℕ) : ℚ)) (by decide) c79 (by norm_num) (by norm_num)
def j5 := NxS.blk_listed (x := (327050637/65536 : ℚ)) (x' := ((1277678 : ℕ) : ℚ) / ((256 : ℕ) : ℚ)) (by decide) c87 (by norm_num) (by norm_num)
def j6 := NxS.blk_listed (x := (342702182/65536 : ℚ)) (x' := ((1338939 : ℕ) : ℚ) / ((256 : ℕ) : ℚ)) (by decide) c91 (by norm_num) (by norm_num)
def j7 := NxS.blk_listed (x := (459085044/65536 : ℚ)) (x' := ((1793569 : ℕ) : ℚ) / ((256 : ℕ) : ℚ)) (by decide) c124 (by norm_num) (by norm_num)
def j8 := pblk_concat c0 c1
def j9 := pblk_concat c2 c3
def j10 := pblk_concat c4 c5
def j11 := pblk_concat c6 c7
def j12 := pblk_concat c8 c9
def j13 := pblk_concat c10 c11
def j14 := pblk_concat c12 c13
def j15 := pblk_concat c14 j0
def j16 := pblk_concat c16 c17
def j17 := pblk_concat c18 c19
def j18 := pblk_concat c20 j1
def j19 := pblk_concat c22 c23
def j20 := pblk_concat c24 c25
def j21 := pblk_concat c26 c27
def j22 := pblk_concat c28 c29
def j23 := pblk_concat c30 c31
def j24 := pblk_concat j2 c33
def j25 := pblk_concat c34 c35
def j26 := pblk_concat c36 c37
def j27 := pblk_concat c38 c39
def j28 := pblk_concat c40 c41
def j29 := pblk_concat c42 c43
def j30 := pblk_concat c44 c45
def j31 := pblk_concat c46 c47
def j32 := pblk_concat c48 c49
def j33 := pblk_concat c50 c51
def j34 := pblk_concat c52 c53
def j35 := pblk_concat c54 c55
def j36 := pblk_concat c56 c57
def j37 := pblk_concat c58 c59
def j38 := pblk_concat c60 c61
def j39 := pblk_concat c62 c63
def j40 := pblk_concat c64 c65
def j41 := pblk_concat c66 c67
def j42 := pblk_concat c68 c69
def j43 := pblk_concat c70 c71
def j44 := pblk_concat c72 j3
def j45 := pblk_concat c74 c75
def j46 := pblk_concat c76 c77
def j47 := pblk_concat c78 j4
def j48 := pblk_concat c80 c81
def j49 := pblk_concat c82 c83
def j50 := pblk_concat c84 c85
def j51 := pblk_concat c86 j5
def j52 := pblk_concat c88 c89
def j53 := pblk_concat c90 j6
def j54 := pblk_concat c92 c93
def j55 := pblk_concat c94 c95
def j56 := pblk_concat c96 c97
def j57 := pblk_concat c98 c99
def j58 := pblk_concat c100 c101
def j59 := pblk_concat c102 c103
def j60 := pblk_concat c104 c105
def j61 := pblk_concat c106 c107
def j62 := pblk_concat c108 c109
def j63 := pblk_concat c110 c111
def j64 := pblk_concat c112 c113
def j65 := pblk_concat c114 c115
def j66 := pblk_concat c116 c117
def j67 := pblk_concat c118 c119
def j68 := pblk_concat c120 c121
def j69 := pblk_concat c122 c123
def j70 := pblk_concat j7 c125
def j71 := pblk_concat c126 c127
def j72 := pblk_concat c128 c129
def j73 := pblk_concat c130 c131
def j74 := pblk_concat c132 c133
def j75 := pblk_concat c134 c135
def j76 := pblk_concat c136 c137
def j77 := pblk_concat c138 c139
def j78 := pblk_concat c140 c141
def j79 := pblk_concat c142 c143
def j80 := pblk_concat c144 c145
def j81 := pblk_concat c146 c147
def j82 := pblk_concat c148 c149
def j83 := pblk_concat c150 c151
def j84 := pblk_concat c152 c153
def j85 := pblk_concat c154 c155
def j86 := pblk_concat c156 c157
def j87 := pblk_concat c158 c159
def j88 := pblk_concat c160 c161
def j89 := pblk_concat c162 c163
def j90 := pblk_concat c164 c165
def j91 := pblk_concat c166 c167
def j92 := pblk_concat c168 c169
def j93 := pblk_concat c170 c171
def j94 := pblk_concat c172 c173
def j95 := pblk_concat c174 c175
def j96 := pblk_concat c176 c177
def j97 := pblk_concat c178 c179
def j98 := pblk_concat c180 c181
def j99 := pblk_concat j8 j9
def j100 := pblk_concat j10 j11
def j101 := pblk_concat j12 j13
def j102 := pblk_concat j14 j15
def j103 := pblk_concat j16 j17
def j104 := pblk_concat j18 j19
def j105 := pblk_concat j20 j21
def j106 := pblk_concat j22 j23
def j107 := pblk_concat j24 j25
def j108 := pblk_concat j26 j27
def j109 := pblk_concat j28 j29
def j110 := pblk_concat j30 j31
def j111 := pblk_concat j32 j33
def j112 := pblk_concat j34 j35
def j113 := pblk_concat j36 j37
def j114 := pblk_concat j38 j39
def j115 := pblk_concat j40 j41
def j116 := pblk_concat j42 j43
def j117 := pblk_concat j44 j45
def j118 := pblk_concat j46 j47
def j119 := pblk_concat j48 j49
def j120 := pblk_concat j50 j51
def j121 := pblk_concat j52 j53
def j122 := pblk_concat j54 j55
def j123 := pblk_concat j56 j57
def j124 := pblk_concat j58 j59
def j125 := pblk_concat j60 j61
def j126 := pblk_concat j62 j63
def j127 := pblk_concat j64 j65
def j128 := pblk_concat j66 j67
def j129 := pblk_concat j68 j69
def j130 := pblk_concat j70 j71
def j131 := pblk_concat j72 j73
def j132 := pblk_concat j74 j75
def j133 := pblk_concat j76 j77
def j134 := pblk_concat j78 j79
def j135 := pblk_concat j80 j81
def j136 := pblk_concat j82 j83
def j137 := pblk_concat j84 j85
def j138 := pblk_concat j86 j87
def j139 := pblk_concat j88 j89
def j140 := pblk_concat j90 j91
def j141 := pblk_concat j92 j93
def j142 := pblk_concat j94 j95
def j143 := pblk_concat j96 j97
def j144 := pblk_concat j98 c182
def j145 := pblk_concat j99 j100
def j146 := pblk_concat j101 j102
def j147 := pblk_concat j103 j104
def j148 := pblk_concat j105 j106
def j149 := pblk_concat j107 j108
def j150 := pblk_concat j109 j110
def j151 := pblk_concat j111 j112
def j152 := pblk_concat j113 j114
def j153 := pblk_concat j115 j116
def j154 := pblk_concat j117 j118
def j155 := pblk_concat j119 j120
def j156 := pblk_concat j121 j122
def j157 := pblk_concat j123 j124
def j158 := pblk_concat j125 j126
def j159 := pblk_concat j127 j128
def j160 := pblk_concat j129 j130
def j161 := pblk_concat j131 j132
def j162 := pblk_concat j133 j134
def j163 := pblk_concat j135 j136
def j164 := pblk_concat j137 j138
def j165 := pblk_concat j139 j140
def j166 := pblk_concat j141 j142
def j167 := pblk_concat j143 j144
def j168 := pblk_concat j145 j146
def j169 := pblk_concat j147 j148
def j170 := pblk_concat j149 j150
def j171 := pblk_concat j151 j152
def j172 := pblk_concat j153 j154
def j173 := pblk_concat j155 j156
def j174 := pblk_concat j157 j158
def j175 := pblk_concat j159 j160
def j176 := pblk_concat j161 j162
def j177 := pblk_concat j163 j164
def j178 := pblk_concat j165 j166
def j179 := pblk_concat j168 j169
def j180 := pblk_concat j170 j171
def j181 := pblk_concat j172 j173
def j182 := pblk_concat j174 j175
def j183 := pblk_concat j176 j177
def j184 := pblk_concat j178 j167
def j185 := pblk_concat j179 j180
def j186 := pblk_concat j181 j182
def j187 := pblk_concat j183 j184
def j188 := pblk_concat j185 j186
def j189 := pblk_concat j188 j187

theorem low_block : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 10126 → τ i < τ (i+1)) ∧ τ 0 = 200 ∧
  τ 10126 = 2573599/256 ∧
  ∀ i : ℕ, i < 10126 →
    (let t : ℝ := (τ i : ℝ)
     let a : ℝ := √(t/(2*Real.pi))
     let p : ℝ := a - ⌊a⌋₊
     5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(0+i) *
      (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
          Real.cos (t/2*Real.log (t/(2*Real.pi)) - t/2 - Real.pi/8 + 1/(48*t) - t*Real.log n) / √n
       + (-1)^(⌊a⌋₊+1) * (t/(2*Real.pi))^(-(1/4:ℝ)) * (Real.cos (2*Real.pi*(p^2 - p - 1/16)) / Real.cos (2*Real.pi*p))))
    ∨ (τ i, (0+i) % 2) ∈ ([(69133301/65536,0), (87105469/65536,1), (129579248/65536,1), (281331107/65536,0), (300790398/65536,0), (327050637/65536,1), (342702182/65536,0), (459085044/65536,0)] : List (ℚ × ℕ)) := by
  have h := j189
  rw [show ((51200 : ℕ) : ℚ) / ((256 : ℕ) : ℚ) = 200 by norm_num, show ((2573599 : ℕ) : ℚ) / ((256 : ℕ) : ℚ) = 2573599/256 by norm_num] at h
  exact h

end Nx

end

section
open Real

theorem OMA.FlatJoin.part_a : (∀ (f : ℂ → ℂ) (c : ℂ) (a₀ a₁ : ℝ),
 AnalyticOnNhd ℂ f (Metric.closedBall c (5/4)) → f c ≠ 0 →
 (∀ z ∈ Metric.sphere c (5/4), ‖f z‖ ≤ exp (a₀ - a₁ * (z.re - c.re))) →
 IntervalIntegrable (fun x : ℝ => log ‖f (c - x)‖) MeasureTheory.volume 0 (3/4) ∧
 3/4 * a₀ + 9/32 * a₁ - 5/2 * (a₀ - log ‖f c‖) ≤ ∫ x in (0:ℝ)..(3/4), log ‖f (c - x)‖) :=
  HJ.main_hj

theorem OMA.FlatJoin.part_b : (∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 10126 → τ i < τ (i+1)) ∧ τ 0 = 200 ∧
 τ 10126 = 2573599/256 ∧
 ∀ i : ℕ, i < 10126 →
 (let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(0+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
 ∨ (τ i, (0+i) % 2) ∈ ([(69133301/65536,0), (87105469/65536,1), (129579248/65536,1), (281331107/65536,0), (300790398/65536,0), (327050637/65536,1), (342702182/65536,0), (459085044/65536,0)] : List (ℚ × ℕ))) :=
  Nx.low_block

end

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2_H3_R1.H3 :=
  And.intro OMA.FlatJoin.part_a OMA.FlatJoin.part_b
