import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H3_R1
import Mathlib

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

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H3_R1.H3 :=
  HJ.main_hj
