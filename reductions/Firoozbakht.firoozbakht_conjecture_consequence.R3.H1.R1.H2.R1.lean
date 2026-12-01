import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1
import Mathlib

/-! The Riemann-Siegel formula with one correction term and remainder `5 t^(-3/4)` for `t ≥ 200` (RS)
and with two correction terms and remainder `20 t^(-5/4)` for `t ≥ 1000` (RS2), from four groups of statements.

* `H1`: the saddle-point estimates of the remainder integral to first and second order (SADDLE, SADDLE2) and the
  Stirling phase of `Gammaℝ` (STIRLING).
* `H2`: the closed form of the Gaussian over sine integral (MORDELL), its third derivative in the saddle parameter
  (MOMENTS), and the Mordell integral with a linear term (M1).
* `H3`: the residue shift of Siegel's line integral from the line through `1/2` to the line through `N + 1/2`
  (SHIFT), its holomorphy in the exponent (ANALYTIC), the Mellin representation of the power with the order of
  integration exchanged (MELLIN), and the Mellin transform of `1/(e^((1+i) r) - 1)` (ZETASUM).
* `H4`: the Mellin transform of the Gaussian over hyperbolic sine, folded onto the line (FOLD).

The main theorem chains three steps: Siegel's integral formula for zeta in the quarter plane `Re s > 2`, `Im s > 0`
(`half_main`); its continuation to the upper half plane and the formula on the critical line with `N` terms
(`rsi_main`); and the two asymptotic formulas (`rs_first`, `rs_second`). All line integrals run over
`x = c + (1+i) y`. The lemmas before the hypotheses are shared with the steps below this file. -/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H2_R1

open Real MeasureTheory

/- The line `x = c + (1+i) y`. -/

lemma line_re (c : ℂ) (y : ℝ) : (c + (1+Complex.I)*y).re = c.re + y := by simp
lemma line_im (c : ℂ) (hc : c.im = 0) (y : ℝ) : (c + (1+Complex.I)*y).im = y := by simp [hc]

lemma line_mem_slitPlane (c : ℂ) (hc : c.im = 0) (hc0 : 0 < c.re) (y : ℝ) :
    c + (1+Complex.I)*y ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hy : y = 0
  · left; simp [hy, hc0]
  · right; rw [line_im c hc]; exact hy

lemma line_ne_zero (c : ℂ) (hc : c.im = 0) (hc0 : 0 < c.re) (y : ℝ) :
    c + (1+Complex.I)*y ≠ 0 := Complex.slitPlane_ne_zero (line_mem_slitPlane c hc hc0 y)

/-- `|sin(π(N+1/2+(1+i)y))|² = cos²(πy) + sinh²(πy)`. -/
lemma normSq_sin_line (N : ℕ) (y : ℝ) :
    Complex.normSq (Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y)))
      = Real.cos (π*y)^2 + Real.sinh (π*y)^2 := by
  have hz : (π*((N:ℂ) + 1/2 + (1+Complex.I)*y)) = ((π*(N + 1/2 + y) : ℝ) : ℂ) + ((π*y : ℝ):ℂ)*Complex.I := by
    push_cast; ring
  rw [hz, Complex.sin_add_mul_I]
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero,
    zero_add]
  have h1 : Real.sin (π*(N + 1/2 + y)) ^ 2 = Real.cos (π*y)^2 := by
    have : π*((N:ℝ) + 1/2 + y) = π*y + π/2 + N*π := by ring
    rw [this, Real.sin_add_nat_mul_pi, Real.sin_add_pi_div_two]
    rw [mul_pow, ← pow_mul]; simp
  have h2 : Real.cos (π*(N + 1/2 + y)) ^ 2 = Real.sin (π*y)^2 := by
    have : π*((N:ℝ) + 1/2 + y) = π*y + π/2 + N*π := by ring
    rw [this, Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two]
    rw [mul_pow, ← pow_mul]; simp
  have h3 := Real.cosh_sq (π*y)
  have h4 := Real.sin_sq_add_cos_sq (π*y)
  nlinarith [h1, h2, h3, h4, sq_nonneg (Real.sinh (π*y)), sq_nonneg (Real.sin (π*y))]

lemma one_le_norm_sin_line (N : ℕ) (y : ℝ) :
    1 ≤ ‖Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))‖ := by
  have h := normSq_sin_line N y
  rw [Complex.normSq_eq_norm_sq] at h
  have h1 : Real.sin (π*y)^2 ≤ Real.sinh (π*y)^2 := by
    have e1 : |Real.sin (π*y)| ≤ |π*y| := Real.abs_sin_le_abs
    have e2 : |π*y| ≤ |Real.sinh (π*y)| := by
      rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
    exact sq_le_sq.mpr (e1.trans e2)
  have h4 := Real.sin_sq_add_cos_sq (π*y)
  have : 1 ≤ ‖Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))‖^2 := by rw [h]; linarith
  nlinarith [norm_nonneg (Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y)))]

lemma sin_line_ne_zero (N : ℕ) (y : ℝ) :
    Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y)) ≠ 0 := by
  intro h
  have := one_le_norm_sin_line N y
  rw [h, norm_zero] at this
  linarith

/-- `|1/(2i sin(πx))·(1+i)| ≤ √2/2` on the line through `N+1/2`. -/
lemma norm_inv_sin_line_le (N : ℕ) (y : ℝ) :
    ‖(1+Complex.I) / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y)))‖ ≤ √2/2 := by
  have h := one_le_norm_sin_line N y
  have h1 : ‖(1:ℂ)+Complex.I‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  rw [norm_div, h1, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith [Real.sqrt_nonneg 2]

/-- `|e^{πi x²}| = e^{-2π·Re x·Im x}`. -/
lemma norm_exp_pi_I_sq (x : ℂ) :
    ‖Complex.exp (π*Complex.I*x^2)‖ = Real.exp (-(2*π*x.re*x.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

/-- Integrability from a Gaussian bound with a linear exponential factor. -/
lemma integrable_of_gauss_bound {f : ℝ → ℂ} (hf : Continuous f) (C κ B : ℝ) (hκ : 0 < κ)
    (h : ∀ y, ‖f y‖ ≤ C * Real.exp (-κ*y^2 + B*|y|)) : Integrable f := by
  have h1 : Integrable (fun y : ℝ => ‖Complex.exp (-(κ:ℂ) * y^2 + (B:ℂ) * y + 0)‖) :=
    (integrable_cexp_quadratic (by simpa using hκ) _ _).norm
  have h2 : Integrable (fun y : ℝ => ‖Complex.exp (-(κ:ℂ) * y^2 + (-B:ℂ) * y + 0)‖) :=
    (integrable_cexp_quadratic (by simpa using hκ) _ _).norm
  have hg := (h1.add h2).const_mul C
  refine hg.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have hC : 0 ≤ C := by
    have := (norm_nonneg (f 0)).trans (h 0)
    have hpos : 0 < Real.exp (-κ*(0:ℝ)^2 + B*|(0:ℝ)|) := Real.exp_pos _
    by_contra hneg
    push Not at hneg
    nlinarith
  refine (h y).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  simp only [Complex.norm_exp, Pi.add_apply]
  have e1 : (-(κ:ℂ) * (y:ℂ)^2 + (B:ℂ) * y + 0).re = -κ*y^2 + B*y := by
    simp [pow_two]
  have e2 : (-(κ:ℂ) * (y:ℂ)^2 + (-B:ℂ) * y + 0).re = -κ*y^2 - B*y := by
    simp [pow_two]; ring
  rw [e1, e2]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-κ*y^2 - B*y)]
  · rw [abs_of_nonpos hy]
    have : -κ*y^2 + B*(-y) = -κ*y^2 - B*y := by ring
    rw [this]; linarith [Real.exp_pos (-κ*y^2 + B*y)]

lemma norm_line_sq (c : ℂ) (hc : c.im = 0) (y : ℝ) :
    ‖c + (1+Complex.I)*y‖^2 = (c.re + y)^2 + y^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, line_re, line_im c hc]; ring

lemma norm_line_ge (c : ℂ) (hc : c.im = 0) (hc0 : 0 < c.re) (y : ℝ) :
    c.re/2 ≤ ‖c + (1+Complex.I)*y‖ := by
  have h := norm_line_sq c hc y
  have h0 := norm_nonneg (c + (1+Complex.I)*y)
  nlinarith [sq_nonneg (y + c.re/2), sq_nonneg (c.re + 2*y)]

lemma norm_line_le (c : ℂ) (hc : c.im = 0) (hc0 : 0 < c.re) (y : ℝ) :
    ‖c + (1+Complex.I)*y‖ ≤ c.re + 2*|y| := by
  have h := norm_line_sq c hc y
  have h0 := norm_nonneg (c + (1+Complex.I)*y)
  have hy := abs_nonneg y
  have : ‖c + (1+Complex.I)*y‖^2 ≤ (c.re + 2*|y|)^2 := by
    rw [h]
    nlinarith [sq_abs y, le_abs_self y, neg_abs_le y]
  nlinarith

/-- Crude bound for the power on the line. -/
lemma norm_cpow_line_le (c : ℂ) (hc : c.im = 0) (hc0 : 0 < c.re) (s : ℂ) (y : ℝ) :
    ‖(c + (1+Complex.I)*y)^(-s)‖
      ≤ Real.exp (|s.re| * (c.re + 2/c.re) + π*|s.im| + 2*|s.re| *|y|) := by
  have hx := line_ne_zero c hc hc0 y
  have hxpos : 0 < ‖c + (1+Complex.I)*y‖ := norm_pos_iff.mpr hx
  rw [Complex.norm_cpow_of_ne_zero hx, Real.rpow_def_of_pos hxpos, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  simp only [Complex.neg_re, Complex.neg_im]
  have hlog1 : Real.log ‖c + (1+Complex.I)*y‖ ≤ c.re + 2*|y| :=
    (Real.log_le_sub_one_of_pos hxpos).trans (by linarith [norm_line_le c hc hc0 y])
  have hlog2 : -(2/c.re) ≤ Real.log ‖c + (1+Complex.I)*y‖ := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    rw [Real.log_inv] at h1
    have h2 : (‖c + (1+Complex.I)*y‖)⁻¹ ≤ 2/c.re := by
      rw [inv_le_comm₀ hxpos (by positivity)]
      have := norm_line_ge c hc hc0 y
      rw [inv_div]; linarith
    linarith
  have habs : |Real.log ‖c + (1+Complex.I)*y‖| ≤ c.re + 2/c.re + 2*|y| := by
    rw [abs_le]; constructor
    · have : 0 < 2/c.re := by positivity
      linarith [abs_nonneg y]
    · have : 0 < 2/c.re := by positivity
      linarith
  have h1 : Real.log ‖c + (1+Complex.I)*y‖ * -s.re ≤ |s.re| * (c.re + 2/c.re + 2*|y|) := by
    calc Real.log ‖c + (1+Complex.I)*y‖ * -s.re ≤ |Real.log ‖c + (1+Complex.I)*y‖ * -s.re| := le_abs_self _
      _ = |Real.log ‖c + (1+Complex.I)*y‖| * |s.re| := by rw [abs_mul, abs_neg]
      _ ≤ (c.re + 2/c.re + 2*|y|) * |s.re| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = _ := by ring
  have h2 : -(Complex.arg (c + (1+Complex.I)*y) * -s.im) ≤ π * |s.im| := by
    calc -(Complex.arg (c + (1+Complex.I)*y) * -s.im) ≤ |Complex.arg (c + (1+Complex.I)*y) * s.im| := by
            rw [mul_neg, neg_neg]; exact le_abs_self _
      _ = |Complex.arg (c + (1+Complex.I)*y)| * |s.im| := abs_mul _ _
      _ ≤ π * |s.im| := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)
  linarith

lemma continuous_cpow_line (c : ℂ) (hc : c.im = 0) (hc0 : 0 < c.re) (s : ℂ) :
    Continuous (fun y : ℝ => (c + (1+Complex.I)*y)^(-s)) := by
  refine Continuous.cpow (by fun_prop) continuous_const (fun y => line_mem_slitPlane c hc hc0 y)

/-- The Riemann-Siegel integrand on the line through `N + 1/2` is continuous. -/
lemma continuous_F (N : ℕ) (s : ℂ) :
    Continuous (fun y : ℝ => ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)
      * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) := by
  have h1 := continuous_cpow_line ((N:ℂ) + 1/2) (by simp) (by simp; positivity) s
  refine Continuous.mul (Continuous.div (h1.mul (by fun_prop)) (by fun_prop) (fun y => ?_)) continuous_const
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (sin_line_ne_zero N y)

/-- The Riemann-Siegel integrand on the line through `N + 1/2` is integrable, for every `s`. -/
lemma integrable_F (N : ℕ) (s : ℂ) :
    Integrable (fun y : ℝ => ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)
      * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) := by
  have hc : ((N:ℂ) + 1/2).im = 0 := by simp
  have hcre : ((N:ℂ) + 1/2).re = N + 1/2 := by simp
  have hc0 : 0 < ((N:ℂ) + 1/2).re := by rw [hcre]; positivity
  refine integrable_of_gauss_bound (continuous_F N s)
    (Real.exp (|s.re| * ((N:ℝ) + 1/2 + 2/((N:ℝ) + 1/2)) + π*|s.im|) * (√2/2)) (2*π)
    (2*|s.re| + 2*π*((N:ℝ)+1/2)) (by positivity) (fun y => ?_)
  have e1 := norm_cpow_line_le ((N:ℂ) + 1/2) hc hc0 s y
  have e2 := norm_exp_pi_I_sq ((N:ℂ) + 1/2 + (1+Complex.I)*y)
  rw [line_re, line_im _ hc, hcre] at e2
  have e3 := norm_inv_sin_line_le N y
  rw [hcre] at e1
  have hrw : ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)
      * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
      = ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)
      * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
      * ((1+Complex.I) / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y)))) := by ring
  rw [hrw, norm_mul, norm_mul, e2]
  have e4 : Real.exp (-(2*π*((N:ℝ)+1/2+y)*y)) ≤ Real.exp (-(2*π)*y^2 + 2*π*((N:ℝ)+1/2)*|y|) := by
    apply Real.exp_le_exp.mpr
    have : -(y) ≤ |y| := neg_le_abs y
    have hN : (0:ℝ) ≤ (N:ℝ) + 1/2 := by positivity
    nlinarith [Real.pi_pos, mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2*π) hN) (by linarith : 0 ≤ |y| + y)]
  calc ‖((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)‖ * Real.exp (-(2*π*((N:ℝ)+1/2+y)*y))
        * ‖(1+Complex.I) / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y)))‖
      ≤ Real.exp (|s.re| * ((N:ℝ) + 1/2 + 2/((N:ℝ) + 1/2)) + π*|s.im| + 2*|s.re| *|y|)
        * Real.exp (-(2*π)*y^2 + 2*π*((N:ℝ)+1/2)*|y|) * (√2/2) := by
        gcongr
    _ = Real.exp (|s.re| * ((N:ℝ) + 1/2 + 2/((N:ℝ) + 1/2)) + π*|s.im|) * (√2/2)
        * Real.exp (-(2*π)*y^2 + (2*|s.re| + 2*π*((N:ℝ)+1/2))*|y|) := by
        rw [← Real.exp_add, mul_right_comm (Real.exp _) (√2/2), ← Real.exp_add]
        congr 2; ring

/-- The Gaussian over sine integrand on the line through `N + 1/2`. -/
lemma continuous_h (N : ℕ) (a : ℝ) :
    Continuous (fun y : ℝ => Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) := by
  refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) (fun y => ?_)) continuous_const
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (sin_line_ne_zero N y)

lemma norm_h_le (N : ℕ) (a : ℝ) (y : ℝ) :
    ‖Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)‖
      ≤ √2/2 * Real.exp (-(4*π*(((N:ℝ) + 1/2 - a) + y)*y)) := by
  have hrw : Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
      = Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
        * ((1+Complex.I) / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y)))) := by ring
  rw [hrw, norm_mul, mul_comm]
  have e1 : ‖Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)‖
      = Real.exp (-(4*π*(((N:ℝ) + 1/2 - a) + y)*y)) := by
    rw [Complex.norm_exp]; congr 1
    simp [pow_two, Complex.mul_re, Complex.mul_im]
    ring
  rw [e1]
  exact mul_le_mul_of_nonneg_right (norm_inv_sin_line_le N y) (Real.exp_pos _).le

lemma integrable_h (N : ℕ) (a : ℝ) :
    Integrable (fun y : ℝ => Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) := by
  refine integrable_of_gauss_bound (continuous_h N a) (√2/2) (4*π) (4*π*|(N:ℝ) + 1/2 - a|)
    (by positivity) (fun y => ?_)
  refine (norm_h_le N a y).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h1 : -(((N:ℝ) + 1/2 - a) * y) ≤ |(N:ℝ) + 1/2 - a| * |y| := by
    rw [← abs_mul]; exact neg_le_abs _
  nlinarith [Real.pi_pos]

/-- The Gaussian over sine integral is at most 1 when the saddle is within 1/2 of the line. -/
lemma norm_integral_h_le (N : ℕ) (a : ℝ) (hδ : |(N:ℝ) + 1/2 - a| ≤ 1/2) :
    ‖∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)‖ ≤ 1 := by
  set δ : ℝ := (N:ℝ) + 1/2 - a with hδdef
  have hg0 : Integrable (fun y : ℝ => Real.exp (-(4*π) * y^2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hg : Integrable (fun y : ℝ => √2/2 * (Real.exp (π*δ^2) * Real.exp (-(4*π) * (y + δ/2)^2))) :=
    ((hg0.comp_add_right (δ/2)).const_mul _).const_mul _
  refine (norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun y => ?_)).trans ?_
  · refine (norm_h_le N a y).trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 2; ring
  · rw [integral_const_mul, integral_const_mul,
      integral_add_right_eq_self (fun y : ℝ => Real.exp (-(4*π) * y^2)) (δ/2), integral_gaussian]
    have h1 : √(π/(4*π)) = 1/2 := by
      rw [show π/(4*π) = (1/2:ℝ)^2 by field_simp; norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h1]
    have h2 : Real.exp (π*δ^2) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      have : δ^2 ≤ 1/4 := by
        have := abs_le.mp hδ
        nlinarith
      nlinarith [Real.pi_lt_four, Real.pi_pos]
    have h3 : Real.exp 1 < 2.72 := by
      have := Real.exp_one_lt_d9; linarith
    have h4 : √2 ≤ 1.42 := by
      rw [show (1.42:ℝ) = √(1.42^2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h5 : 0 ≤ √2 := Real.sqrt_nonneg 2
    nlinarith [Real.exp_pos (π*δ^2)]

/-- SADDLE, SADDLE2 and STIRLING. -/
def H1 : Prop := (∀ (a : ℝ) (N : ℕ), 200 ≤ 2*π*a^2 → (N:ℝ) ≤ a → a < N + 1 →
    ‖∫ y : ℝ, (((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-(1/2 + 2*π*a^2*Complex.I))
                * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
              - (a:ℂ)^(-(1/2 + 2*π*a^2*Complex.I)) * Complex.exp (π*Complex.I*a^2)
                * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2))
            / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)‖
      ≤ 3/5 * a^(-(3/2:ℝ))) ∧
  (∀ (a : ℝ) (N : ℕ), 1000 ≤ 2*π*a^2 → (N:ℝ) ≤ a → a < N + 1 →
    ‖∫ y : ℝ, (((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-(1/2 + 2*π*a^2*Complex.I))
                * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
              - (a:ℂ)^(-(1/2 + 2*π*a^2*Complex.I)) * Complex.exp (π*Complex.I*a^2)
                * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
                * (1 - ((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/(2*a)
                     - 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/(3*a)))
            / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)‖
      ≤ 9/10 * a^(-(5/2:ℝ))) ∧
  (∀ t : ℝ, 10 ≤ t →
  ‖Complex.Gammaℝ (1/2 + t*Complex.I) / (‖Complex.Gammaℝ (1/2 + t*Complex.I)‖ : ℂ)
     - Complex.exp (((t/2*Real.log (t/(2*Real.pi)) - t/2 - Real.pi/8 + 1/(48*t) : ℝ) : ℂ) * Complex.I)‖ ≤ 1/t^3)

/-- MORDELL, MOMENTS and M1. -/
def H2 : Prop := (∀ (a : ℝ) (N : ℕ), cos (2*π*a) ≠ 0 →
    ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
            / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
      = Complex.I * (√2 * Complex.exp (π*Complex.I/8) * sin (π*a)
          - (-1)^N * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 - a)^2)) / (2 * cos (2*π*a))) ∧
  (∀ (N : ℕ),
    ContDiff ℝ 3 (fun b : ℝ => ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
            / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) ∧
    ∀ a : ℝ,
      ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
            * (((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/2
                + 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/3)
            / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
        = iteratedDeriv 3 (fun b : ℝ => ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
            / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) a / (96*π^2)) ∧
  (∀ b : ℂ, Complex.exp b ≠ 1 →
  ∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2 - b*((1/2:ℂ) + (1+Complex.I)*y))
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)
    = (Complex.exp (Complex.I*b^2/(4*π) + b/2) - 1) / (Complex.exp b - 1))

/-- SHIFT, ANALYTIC, MELLIN and ZETASUM. -/
def H3 : Prop := (∀ (s : ℂ) (N : ℕ),
  ∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)
      * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
    = (∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
        * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
      + ∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-s)) ∧
  (Differentiable ℂ (fun w : ℂ =>
  ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-w)
      * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))) ∧
  (∀ s : ℂ, 0 < s.re →
  Complex.Gamma s * (∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
      * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
    = (1+Complex.I)^s * ∫ ρ in Set.Ioi (0:ℝ), (ρ:ℂ)^(s-1) *
        ∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
              - (1+Complex.I)*ρ*((1/2:ℂ) + (1+Complex.I)*y))
          / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) ∧
  (∀ s : ℂ, 1 < s.re →
  MeasureTheory.IntegrableOn
    (fun ρ : ℝ => (ρ:ℂ)^(s-1) / (Complex.exp ((1+Complex.I)*ρ) - 1)) (Set.Ioi 0) ∧
  ∫ ρ in Set.Ioi (0:ℝ), (ρ:ℂ)^(s-1) / (Complex.exp ((1+Complex.I)*ρ) - 1)
    = Complex.Gamma s * (1+Complex.I)^(-s) * riemannZeta s)

/-- FOLD. -/
def H4 : Prop := ∀ s : ℂ, 2 < s.re → 0 < s.im →
  MeasureTheory.IntegrableOn
    (fun ρ : ℝ => (ρ:ℂ)^(s-1) * Complex.exp (-(ρ:ℂ)^2/(2*π) + (1+Complex.I)*ρ/2)
      / (Complex.exp ((1+Complex.I)*ρ) - 1)) (Set.Ioi 0) ∧
  ∫ ρ in Set.Ioi (0:ℝ), (ρ:ℂ)^(s-1) * Complex.exp (-(ρ:ℂ)^2/(2*π) + (1+Complex.I)*ρ/2)
      / (Complex.exp ((1+Complex.I)*ρ) - 1)
    = (2*π:ℂ)^s * (1+Complex.I)^(-s) / (2 * Complex.cos (π*s/2)) *
      (starRingEnd ℂ) (- ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-(1 - (starRingEnd ℂ) s))
          * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
          / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))

/-- Real part of `e^{iϑ} n^{-s}` on the critical line. -/
lemma re_phase_mul_cpow (ϑ t : ℝ) (x : ℝ) (hx : 0 < x) :
    (Complex.exp ((ϑ:ℂ) * Complex.I) * (x:ℂ)^(-(1/2 + t*Complex.I))).re
      = cos (ϑ - t*log x) / √x := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le,
    ← Complex.exp_add, Complex.exp_re]
  have e1 : ((ϑ:ℂ) * Complex.I + (Real.log x : ℂ) * -(1/2 + t*Complex.I)).re = -(log x / 2) := by
    simp; ring
  have e2 : ((ϑ:ℂ) * Complex.I + (Real.log x : ℂ) * -(1/2 + t*Complex.I)).im = ϑ - t*log x := by
    simp; ring
  rw [e1, e2, ← Real.log_sqrt hx.le, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr hx)]
  ring

lemma two_pi_rpow_le : (2*π)^(3/4:ℝ) ≤ 3.97 := by
  have h1 : (2*π)^(3:ℕ) ≤ (3.97:ℝ)^(4:ℕ) := by
    have h := Real.pi_lt_d4
    have h0 := Real.pi_pos
    have : (2*π)^(3:ℕ) ≤ (6.2832:ℝ)^(3:ℕ) := pow_le_pow_left₀ (by positivity) (by linarith) 3
    refine this.trans (by norm_num)
  have h2 : ((2*π)^(3:ℕ))^(1/4:ℝ) ≤ ((3.97:ℝ)^(4:ℕ))^(1/4:ℝ) :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h3 : ((2*π)^(3:ℕ))^(1/4:ℝ) = (2*π)^(3/4:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h4 : ((3.97:ℝ)^(4:ℕ))^(1/4:ℝ) = 3.97 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h3, h4] at h2; exact h2

/-- The real part of `e^{-iπ/8}` times the closed form of the Gaussian over sine integral. -/
lemma re_closed_form (N : ℕ) (a : ℝ) :
    (Complex.exp (((-(π/8) : ℝ) : ℂ) * Complex.I) *
      (Complex.I * (√2 * Complex.exp (π*Complex.I/8) * sin (π*a)
        - (-1)^N * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 - a)^2)) / (2 * cos (2*π*a)))).re
      = (-1)^N * sin (2*π*((N:ℝ) + 1/2 - a)^2 - π/8) / (2 * cos (2*π*a)) := by
  have hx1 : Complex.exp (((-(π/8) : ℝ) : ℂ) * Complex.I) * Complex.exp (π*Complex.I/8) = 1 := by
    rw [← Complex.exp_add,
      show (((-(π/8):ℝ):ℂ)*Complex.I + (π:ℂ)*Complex.I/8) = 0 by push_cast; ring, Complex.exp_zero]
  have hx2 : Complex.exp (((-(π/8) : ℝ) : ℂ) * Complex.I)
      * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 - a)^2)
      = Complex.exp (((2*π*((N:ℝ) + 1/2 - a)^2 - π/8 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hrw : Complex.exp (((-(π/8) : ℝ) : ℂ) * Complex.I) *
      (Complex.I * (√2 * Complex.exp (π*Complex.I/8) * sin (π*a)
        - (-1)^N * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 - a)^2)) / (2 * cos (2*π*a)))
      = Complex.I * (((√2 * sin (π*a) : ℝ) : ℂ)
          * (Complex.exp (((-(π/8) : ℝ) : ℂ) * Complex.I) * Complex.exp (π*Complex.I/8))
        - (((-1:ℝ)^N : ℝ) : ℂ) * (Complex.exp (((-(π/8) : ℝ) : ℂ) * Complex.I)
          * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 - a)^2))) / ((2 * cos (2*π*a) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hrw, hx1, hx2, Complex.div_ofReal_re, Complex.I_mul_re, mul_one]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  ring

/-- The integrand of the first moment of the saddle expansion is integrable. -/
lemma integrable_hm (N : ℕ) (a : ℝ) :
    Integrable (fun y : ℝ => Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          * (((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/2
              + 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/3)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) := by
  have hcont : Continuous (fun y : ℝ => Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          * (((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/2
              + 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/3)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) := by
    refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) (fun y => ?_)) continuous_const
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (sin_line_ne_zero N y)
  set δ : ℝ := (N:ℝ) + 1/2 - a with hδ
  refine integrable_of_gauss_bound hcont (√2/2 * (60 * Real.exp |δ|)) (4*π) (4*π*|δ| + 2)
    (by positivity) (fun y => ?_)
  have hrw : Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          * (((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/2
              + 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/3)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
      = (Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
        * (((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/2
              + 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/3) := by ring
  rw [hrw, norm_mul]
  have h1 := norm_h_le N a y
  have hz : ‖(N:ℂ) + 1/2 + (1+Complex.I)*y - a‖ ≤ |δ| + 2*|y| := by
    have e : (N:ℂ) + 1/2 + (1+Complex.I)*y - a = ((δ:ℝ):ℂ) + (1+Complex.I)*y := by
      rw [hδ]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1I : ‖(1:ℂ)+Complex.I‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, Complex.norm_I]; norm_num
    nlinarith [abs_nonneg y]
  set R : ℝ := |δ| + 2*|y| with hR
  have hR0 : 0 ≤ R := by positivity
  have hpoly : ‖((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/2
              + 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/3‖ ≤ 60 * Real.exp R := by
    have hn0 := norm_nonneg ((N:ℂ) + 1/2 + (1+Complex.I)*y - a)
    have e1 : ‖((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/2‖ ≤ R/2 := by
      rw [norm_div, Complex.norm_two]; linarith
    have e2 : ‖2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/3‖ ≤ 2*π/3 * R^3 := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, Complex.norm_two,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have : ‖(3:ℂ)‖ = 3 := by norm_num
      rw [this]
      have h3 : ‖(N:ℂ) + 1/2 + (1+Complex.I)*y - a‖^3 ≤ R^3 := pow_le_pow_left₀ hn0 hz 3
      nlinarith [Real.pi_pos]
    have e3 : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
    have e4 : R^3 ≤ 27 * Real.exp R := by
      have h := Real.add_one_le_exp (R/3)
      have h0 : 0 ≤ R/3 := by positivity
      have : (R/3)^3 ≤ (Real.exp (R/3))^3 := pow_le_pow_left₀ h0 (by linarith) 3
      rw [← Real.exp_nat_mul] at this
      have e : ((3:ℕ):ℝ) * (R/3) = R := by push_cast; ring
      rw [e] at this
      nlinarith
    refine (norm_add_le _ _).trans ?_
    have hπ := Real.pi_lt_d2
    have hexp := Real.exp_pos R
    have e5 : 2*π/3 * R^3 ≤ 2*π/3 * (27 * Real.exp R) :=
      mul_le_mul_of_nonneg_left e4 (by positivity)
    have e6 : π * Real.exp R ≤ 3.15 * Real.exp R :=
      mul_le_mul_of_nonneg_right hπ.le hexp.le
    linarith
  calc ‖Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)‖
        * ‖((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/2
              + 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/3‖
      ≤ (√2/2 * Real.exp (-(4*π*(δ + y)*y))) * (60 * Real.exp R) :=
        mul_le_mul h1 hpoly (norm_nonneg _) (by positivity)
    _ = √2/2 * (60 * Real.exp |δ|) * Real.exp (-(4*π*(δ + y)*y) + 2*|y|) := by
        rw [hR, Real.exp_add, Real.exp_add]; ring
    _ ≤ √2/2 * (60 * Real.exp |δ|) * Real.exp (-(4*π)*y^2 + (4*π*|δ| + 2)*|y|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have h1 : -(δ * y) ≤ |δ| * |y| := by rw [← abs_mul]; exact neg_le_abs _
        nlinarith [Real.pi_pos]

/-- `Re (c * ·)` commutes with the third derivative. -/
lemma iteratedDeriv_three_re_const_mul (c : ℂ) (f : ℝ → ℂ) (hf : ContDiff ℝ 3 f) (x : ℝ) :
    iteratedDeriv 3 (fun b : ℝ => (c * f b).re) x = (c * iteratedDeriv 3 f x).re := by
  have hL : (fun b : ℝ => (c * f b).re)
      = (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c)) ∘ f := by
    funext b; simp
  rw [hL, iteratedDeriv_eq_iteratedFDeriv,
    (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c)).iteratedFDeriv_comp_left hf.contDiffAt le_rfl,
    iteratedDeriv_eq_iteratedFDeriv]
  simp

lemma iteratedDeriv_comp_sub_const' (n : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    iteratedDeriv n (fun b : ℝ => f (b - c)) = fun b : ℝ => iteratedDeriv n f (b - c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext b
    rw [iteratedDeriv_succ]
    exact deriv_comp_sub_const (iteratedDeriv n f) c b

lemma two_pi_rpow54_le : (2*π)^(5/4:ℝ) ≤ 9.95 := by
  have h1 : (2*π)^(5:ℕ) ≤ (9.95:ℝ)^(4:ℕ) := by
    have h := Real.pi_lt_d4
    have h0 := Real.pi_pos
    have : (2*π)^(5:ℕ) ≤ (6.2832:ℝ)^(5:ℕ) := pow_le_pow_left₀ (by positivity) (by linarith) 5
    refine this.trans (by norm_num)
  have h2 : ((2*π)^(5:ℕ))^(1/4:ℝ) ≤ ((9.95:ℝ)^(4:ℕ))^(1/4:ℝ) :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h3 : ((2*π)^(5:ℕ))^(1/4:ℝ) = (2*π)^(5/4:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h4 : ((9.95:ℝ)^(4:ℕ))^(1/4:ℝ) = 9.95 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h3, h4] at h2; exact h2

/-- The real part of the closed form in terms of the Riemann-Siegel function `Ψ`. -/
lemma closed_form_psi (N : ℕ) (b : ℝ) :
    (-1)^N * sin (2*π*((N:ℝ) + 1/2 - b)^2 - π/8) / (2 * cos (2*π*b))
      = -(1/2) * (-1)^(N+1) * (cos (2*π*((b - N)^2 - (b - N) - 1/16)) / cos (2*π*(b - N))) := by
  have e2 : cos (2*π*(b - N)) = cos (2*π*b) := by
    have : 2*π*(b - N) = 2*π*b - N*(2*π) := by ring
    rw [this, Real.cos_sub_nat_mul_two_pi]
  have e3 : sin (2*π*((N:ℝ) + 1/2 - b)^2 - π/8) = cos (2*π*((b - N)^2 - (b - N) - 1/16)) := by
    have : 2*π*((N:ℝ) + 1/2 - b)^2 - π/8 = 2*π*((b - N)^2 - (b - N) - 1/16) + π/2 := by ring
    rw [this, Real.sin_add_pi_div_two]
  rw [e2, e3, pow_succ]
  ring

lemma ar_a12 (a t : ℝ) (ht : 1000 ≤ t) (h0 : 0 ≤ a) (ha2 : a^2 = t/(2*π)) : 12 < a := by
  have hπ := Real.pi_pos
  have : 144 < a^2 := by rw [ha2, lt_div_iff₀ (by positivity)]; nlinarith [Real.pi_lt_d2]
  nlinarith

lemma ar_t6 (a : ℝ) : 6*a^2 ≤ 2*π*a^2 := by nlinarith [Real.pi_gt_three, sq_nonneg a]

lemma ar_h216 (a t : ℝ) (ha : 0 < a) (ht6 : 6*a^2 ≤ t) : 216*a^6 ≤ t^3 := by
  have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 6*a^2) ht6 3
  calc 216*a^6 = (6*a^2)^3 := by ring
    _ ≤ t^3 := h

lemma ar_Yge (a r Y : ℝ) (ha0 : 0 < a) (hY5 : Y*a^2 = r) (hr : 1/a ≤ r) : 1/a^3 ≤ Y := by
  rw [div_le_iff₀ (by positivity)]
  have e : Y*a^3 = r*a := by rw [← hY5]; ring
  rw [e]
  have := (div_le_iff₀ ha0).mp hr
  linarith

lemma ar_k3 (a t Y : ℝ) (ha : 12 < a) (ht6 : 6*a^2 ≤ t) (hY : 1/a^3 ≤ Y) :
    1/t^3 * (a + 8/5) ≤ Y/1000 := by
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < t := by nlinarith [mul_pos ha0 ha0]
  have h216 := ar_h216 a t ha0 ht6
  have h144 : 144*a ≤ a^3 := by nlinarith [mul_pos ha0 ha0]
  have h3 : 1/t^3 * (a + 8/5) ≤ 1/a^3/1000 := by
    rw [div_mul_eq_mul_div, one_mul, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h6 : a^6 = a^3 * a^3 := by ring
    have ha3 : 0 < a^3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h144 ha3.le]
  linarith

lemma ar_k2 (a t Y : ℝ) (ha : 12 < a) (ht6 : 6*a^2 ≤ t) (hY : 0 ≤ Y) :
    1/(48*t) * (3/2 * (Y * a)) ≤ Y/288 := by
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < t := by nlinarith [mul_pos ha0 ha0]
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h9 : 9*a ≤ t := by nlinarith
  have : 3/2 * (Y * a) * 288 = Y * (432 * a) := by ring
  rw [this]
  have : Y * (48 * t) = Y * (48*t) := rfl
  exact mul_le_mul_of_nonneg_left (by linarith) hY

lemma ne_neg_nat_of_im_pos {s : ℂ} (hs : 0 < s.im) (m : ℕ) : s ≠ -m := by
  intro h
  have h1 : s.im = (-(m:ℂ)).im := congrArg Complex.im h
  rw [Complex.neg_im, Complex.natCast_im, neg_zero] at h1
  linarith

lemma cos_ne_zero_of_im_pos {s : ℂ} (hs : 0 < s.im) : Complex.cos (π*s/2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
  have e1 : ((π:ℂ)*s/2) = ((π/2 : ℝ) : ℂ) * s := by push_cast; ring
  have e2 : (2*(k:ℂ)+1)*π/2 = (((2*(k:ℝ)+1)*π/2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2] at hk
  have := congrArg Complex.im hk
  rw [Complex.im_ofReal_mul, Complex.ofReal_im] at this
  nlinarith [Real.pi_pos]

/-- The functional-equation factor times `Gammaℝ s` is `Gammaℝ (1 - s)`. -/
lemma Gammaℝ_mul_chi {s : ℂ} (hs : 0 < s.im) :
    Complex.Gammaℝ s * ((2*π:ℂ)^s / (2 * Complex.Gamma s * Complex.cos (π*s/2)))
      = Complex.Gammaℝ (1 - s) := by
  have h := Complex.inv_Gammaℝ_one_sub (ne_neg_nat_of_im_pos hs)
  rw [Complex.Gammaℂ_def] at h
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero (ne_neg_nat_of_im_pos hs)
  have hcos := cos_ne_zero_of_im_pos hs
  have h2π : (2*π:ℂ) ≠ 0 := by
    have := Real.pi_pos.ne'
    exact mul_ne_zero two_ne_zero (by exact_mod_cast this)
  have hpow : (2*π:ℂ)^s ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
    intro h0; rw [h0] at hs; simp at hs)).mpr h2π
  rw [Complex.cpow_neg] at h
  rw [← inv_inj, h]
  field_simp

lemma Gammaℝ_conj (s : ℂ) :
    Complex.Gammaℝ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (Complex.Gammaℝ s) := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, ← Complex.Gamma_conj]
  congr 1
  · have h := Complex.cpow_conj (π:ℂ) (-s/2) (by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne)
    rw [Complex.conj_ofReal] at h
    rw [← h]; congr 1; simp [map_ofNat]
  · congr 1; simp [map_ofNat]


lemma exp_ray_ne_one {ρ : ℝ} (hρ : 0 < ρ) : Complex.exp ((1+Complex.I)*ρ) ≠ 1 := by
  intro h
  have := congrArg norm h
  rw [Complex.norm_exp, norm_one] at this
  have hre : ((1+Complex.I)*(ρ:ℂ)).re = ρ := by simp
  rw [hre] at this
  have : Real.exp ρ > 1 := Real.one_lt_exp_iff.mpr hρ
  linarith


/-- Siegel's integral formula for zeta in the quarter plane `Re s > 2`, `Im s > 0`. -/
lemma half_main
    (hM1 : ∀ b : ℂ, Complex.exp b ≠ 1 →
      ∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2 - b*((1/2:ℂ) + (1+Complex.I)*y))
          / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)
        = (Complex.exp (Complex.I*b^2/(4*π) + b/2) - 1) / (Complex.exp b - 1))
    (hMEL : ∀ s : ℂ, 0 < s.re →
      Complex.Gamma s * (∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
          * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
          / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
        = (1+Complex.I)^s * ∫ ρ in Set.Ioi (0:ℝ), (ρ:ℂ)^(s-1) *
            ∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
                  - (1+Complex.I)*ρ*((1/2:ℂ) + (1+Complex.I)*y))
              / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
    (hZS : ∀ s : ℂ, 1 < s.re →
      MeasureTheory.IntegrableOn
        (fun ρ : ℝ => (ρ:ℂ)^(s-1) / (Complex.exp ((1+Complex.I)*ρ) - 1)) (Set.Ioi 0) ∧
      ∫ ρ in Set.Ioi (0:ℝ), (ρ:ℂ)^(s-1) / (Complex.exp ((1+Complex.I)*ρ) - 1)
        = Complex.Gamma s * (1+Complex.I)^(-s) * riemannZeta s)
    (hFOLD : ∀ s : ℂ, 2 < s.re → 0 < s.im →
      MeasureTheory.IntegrableOn
        (fun ρ : ℝ => (ρ:ℂ)^(s-1) * Complex.exp (-(ρ:ℂ)^2/(2*π) + (1+Complex.I)*ρ/2)
          / (Complex.exp ((1+Complex.I)*ρ) - 1)) (Set.Ioi 0) ∧
      ∫ ρ in Set.Ioi (0:ℝ), (ρ:ℂ)^(s-1) * Complex.exp (-(ρ:ℂ)^2/(2*π) + (1+Complex.I)*ρ/2)
          / (Complex.exp ((1+Complex.I)*ρ) - 1)
        = (2*π:ℂ)^s * (1+Complex.I)^(-s) / (2 * Complex.cos (π*s/2)) *
          (starRingEnd ℂ) (- ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-(1 - (starRingEnd ℂ) s))
              * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
              / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))) :
    ∀ s : ℂ, 2 < s.re → 0 < s.im →
      riemannZeta s =
        - (∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
              * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
              / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
        + (2*π:ℂ)^s / (2 * Complex.Gamma s * Complex.cos (π*s/2)) *
          (starRingEnd ℂ) (- ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-(1 - (starRingEnd ℂ) s))
              * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
              / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) := by
  intro s hs2 hsim
  have hπ := Real.pi_pos
  obtain ⟨hZint, hZval⟩ := hZS s (by linarith)
  obtain ⟨hFint, hFval⟩ := hFOLD s hs2 hsim
  have hMel := hMEL s (by linarith)
  -- the inner integral in closed form
  have hinner : ∀ ρ ∈ Set.Ioi (0:ℝ), (ρ:ℂ)^(s-1) *
        (∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
              - (1+Complex.I)*ρ*((1/2:ℂ) + (1+Complex.I)*y))
          / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
      = (ρ:ℂ)^(s-1) * Complex.exp (-(ρ:ℂ)^2/(2*π) + (1+Complex.I)*ρ/2)
          / (Complex.exp ((1+Complex.I)*ρ) - 1)
        - (ρ:ℂ)^(s-1) / (Complex.exp ((1+Complex.I)*ρ) - 1) := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hρ
    have hne := exp_ray_ne_one hρ0
    rw [hM1 ((1+Complex.I)*ρ) hne]
    have hπC : (π:ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    have e : Complex.I*((1+Complex.I)*(ρ:ℂ))^2/(4*π) + (1+Complex.I)*ρ/2
        = -(ρ:ℂ)^2/(2*π) + (1+Complex.I)*ρ/2 := by
      have : ((1+Complex.I)*(ρ:ℂ))^2 = 2*Complex.I*(ρ:ℂ)^2 := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [this]
      have : Complex.I*(2*Complex.I*(ρ:ℂ)^2) = -2*(ρ:ℂ)^2 := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [this]; field_simp; ring
    rw [e]
    have hd : Complex.exp ((1+Complex.I)*ρ) - 1 ≠ 0 := sub_ne_zero.mpr hne
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_sub hFint hZint, hFval, hZval] at hMel
  have h1I : (1+Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hpow : (1+Complex.I : ℂ)^s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1I]; exact Complex.exp_ne_zero _
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  rw [Complex.cpow_neg] at hMel
  have hcos : Complex.cos (π*s/2) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
    have e1 : ((π:ℂ)*s/2) = ((π/2 : ℝ) : ℂ) * s := by push_cast; ring
    have e2 : (2*(k:ℂ)+1)*π/2 = (((2*(k:ℝ)+1)*π/2 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2] at hk
    have := congrArg Complex.im hk
    rw [Complex.im_ofReal_mul, Complex.ofReal_im] at this
    nlinarith [Real.pi_pos]
  generalize (starRingEnd ℂ) (- ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-(1 - (starRingEnd ℂ) s))
          * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
          / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) = C at hMel ⊢
  generalize (∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
          * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
          / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) = I0 at hMel ⊢
  have key : Complex.Gamma s * I0 = (2*π:ℂ)^s / (2 * Complex.cos (π*s/2)) * C
      - Complex.Gamma s * riemannZeta s := by
    rw [hMel]; field_simp
  have hk : Complex.Gamma s * riemannZeta s = (2*π:ℂ)^s / (2 * Complex.cos (π*s/2)) * C
      - Complex.Gamma s * I0 := by linear_combination key
  have hz : riemannZeta s = ((2*π:ℂ)^s / (2 * Complex.cos (π*s/2)) * C
      - Complex.Gamma s * I0) / Complex.Gamma s := by
    rw [← hk]; field_simp
  rw [hz]; field_simp; ring

/-- The Riemann-Siegel integral formula on the critical line, with `N` terms. -/
lemma rsi_main
    (hHALF : ∀ s : ℂ, 2 < s.re → 0 < s.im →
      riemannZeta s =
        - (∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
              * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
              / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
        + (2*π:ℂ)^s / (2 * Complex.Gamma s * Complex.cos (π*s/2)) *
          (starRingEnd ℂ) (- ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-(1 - (starRingEnd ℂ) s))
              * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
              / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)))
    (hAN : Differentiable ℂ (fun w : ℂ =>
      ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-w)
          * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
          / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)))
    (hSH : ∀ (s : ℂ) (N : ℕ),
      ∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)
          * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
        = (∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
            * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
            / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
          + ∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-s)) :
    ∀ t : ℝ, 0 < t → ∀ N : ℕ,
      (completedRiemannZeta (1/2 + t*Complex.I)).re =
        2 * (Complex.Gammaℝ (1/2 + t*Complex.I) *
          (∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-(1/2 + t*Complex.I))
            - ∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-(1/2 + t*Complex.I))
                * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
                / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))).re := by
  intro t ht N
  have hdiffI : Differentiable ℂ (fun w : ℂ =>
      ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-w)
        * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) := hAN
  have hHALF' : ∀ s : ℂ, 2 < s.re → 0 < s.im → riemannZeta s =
      - (fun w : ℂ => ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-w)
        * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) s
      + (2*π:ℂ)^s / (2 * Complex.Gamma s * Complex.cos (π*s/2)) *
        (starRingEnd ℂ) (- (fun w : ℂ => ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-w)
        * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
          (1 - (starRingEnd ℂ) s)) := hHALF
  have hSH' : ∀ (s : ℂ) (N : ℕ),
      ∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)
        * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
      = (fun w : ℂ => ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-w)
        * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) s
        + ∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-s) := hSH
  generalize (fun w : ℂ => ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-w)
        * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) = I0
      at hdiffI hHALF' hSH'
  have h2π : (2*π:ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne')
  have hUo : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected {s : ℂ | 0 < s.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ riemannZeta {s : ℂ | 0 < s.im} := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hUo
    refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
    rintro rfl
    simp at hs
  have hg : AnalyticOnNhd ℂ (fun s : ℂ => - I0 s
      + (2*π:ℂ)^s / (2 * Complex.Gamma s * Complex.cos (π*s/2)) *
        (starRingEnd ℂ) (- I0 (1 - (starRingEnd ℂ) s))) {s : ℂ | 0 < s.im} := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hUo
    apply DifferentiableAt.differentiableWithinAt
    have hs' : 0 < s.im := hs
    have d1 : DifferentiableAt ℂ (fun s : ℂ => (2*π:ℂ)^s) s :=
      differentiableAt_id.const_cpow (Or.inl h2π)
    have d2 : DifferentiableAt ℂ Complex.Gamma s :=
      Complex.differentiableAt_Gamma s (ne_neg_nat_of_im_pos hs')
    have d3 : DifferentiableAt ℂ (fun s : ℂ => Complex.cos (π*s/2)) s := by fun_prop
    have d4 : DifferentiableAt ℂ (fun s : ℂ => (starRingEnd ℂ) (- I0 (1 - (starRingEnd ℂ) s))) s := by
      have h0 : DifferentiableAt ℂ (fun z : ℂ => - I0 (1 - z)) ((starRingEnd ℂ) s) :=
        ((hdiffI _).comp _ (by fun_prop)).neg
      have h := h0.conj_conj
      rw [Complex.conj_conj] at h
      exact h
    have hden : 2 * Complex.Gamma s * Complex.cos (π*s/2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.Gamma_ne_zero (ne_neg_nat_of_im_pos hs')))
        (cos_ne_zero_of_im_pos hs')
    exact (hdiffI s).neg.add ((d1.div (((differentiableAt_const _).mul d2).mul d3) hden).mul d4)
  have hz0 : (3 + Complex.I : ℂ) ∈ {s : ℂ | 0 < s.im} := by simp
  have hev : riemannZeta =ᶠ[nhds (3 + Complex.I)] (fun s : ℂ => - I0 s
      + (2*π:ℂ)^s / (2 * Complex.Gamma s * Complex.cos (π*s/2)) *
        (starRingEnd ℂ) (- I0 (1 - (starRingEnd ℂ) s))) := by
    have hopen : IsOpen {s : ℂ | 2 < s.re ∧ 0 < s.im} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    filter_upwards [hopen.mem_nhds (by simp; norm_num)] with s hs
    exact hHALF' s hs.1 hs.2
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg hUc hz0 hev
  set s : ℂ := 1/2 + t*Complex.I with hs
  have hsim : 0 < s.im := by simp [hs, ht]
  have h1 : riemannZeta s = - I0 s
      + (2*π:ℂ)^s / (2 * Complex.Gamma s * Complex.cos (π*s/2)) *
        (starRingEnd ℂ) (- I0 (1 - (starRingEnd ℂ) s)) := heq hsim
  have hconj : 1 - (starRingEnd ℂ) s = s := by
    rw [hs]; simp [map_ofNat]; ring
  have hconj' : 1 - s = (starRingEnd ℂ) s := by
    linear_combination hconj
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hsim; simp at hsim
  have hGne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [hs])
  have hΛ : completedRiemannZeta s = Complex.Gammaℝ s * riemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hs0]; field_simp
  have hmain : completedRiemannZeta s = Complex.Gammaℝ s * (- I0 s)
      + (starRingEnd ℂ) (Complex.Gammaℝ s * (- I0 s)) := by
    rw [hΛ, h1, hconj, mul_add, ← mul_assoc, Gammaℝ_mul_chi hsim, hconj', Gammaℝ_conj, map_mul]
  rw [hmain, Complex.add_re, Complex.conj_re, hSH' s N]
  have : ∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-s) - (I0 s + ∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-s)) = - I0 s := by ring
  rw [this]; ring

set_option maxHeartbeats 2000000 in
/-- The first-order formula RS. -/
lemma rs_first
    (hRSI : ∀ t : ℝ, 0 < t → ∀ N : ℕ,
      (completedRiemannZeta (1/2 + t*Complex.I)).re =
        2 * (Complex.Gammaℝ (1/2 + t*Complex.I) *
          (∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-(1/2 + t*Complex.I))
            - ∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-(1/2 + t*Complex.I))
                * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
                / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))).re)
    (hSAD : ∀ (a : ℝ) (N : ℕ), 200 ≤ 2*π*a^2 → (N:ℝ) ≤ a → a < N + 1 →
      ‖∫ y : ℝ, (((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-(1/2 + 2*π*a^2*Complex.I))
                  * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
                - (a:ℂ)^(-(1/2 + 2*π*a^2*Complex.I)) * Complex.exp (π*Complex.I*a^2)
                  * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2))
              / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)‖
        ≤ 3/5 * a^(-(3/2:ℝ)))
    (hMOR : ∀ (a : ℝ) (N : ℕ), cos (2*π*a) ≠ 0 →
      ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
              / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
        = Complex.I * (√2 * Complex.exp (π*Complex.I/8) * sin (π*a)
            - (-1)^N * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 - a)^2)) / (2 * cos (2*π*a)))
    (hSTI : ∀ t : ℝ, 10 ≤ t →
      ‖Complex.Gammaℝ (1/2 + t*Complex.I) / (‖Complex.Gammaℝ (1/2 + t*Complex.I)‖ : ℂ)
         - Complex.exp (((t/2*Real.log (t/(2*Real.pi)) - t/2 - Real.pi/8 + 1/(48*t) : ℝ) : ℂ) * Complex.I)‖ ≤ 1/t^3) :
    ∀ t : ℝ, 200 ≤ t →
      cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)) ≠ 0 →
      |(completedRiemannZeta (1/2 + t*Complex.I)).re / ‖Complex.Gammaℝ (1/2 + t*Complex.I)‖
        - (2 * ∑ n ∈ Finset.Icc 1 ⌊√(t/(2*π))⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊√(t/(2*π))⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) *
              (cos (2*π*((√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)^2 - (√(t/(2*π)) - ⌊√(t/(2*π))⌋₊) - 1/16))
                / cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊))))| ≤ 5 * t^(-(3/4:ℝ)) := by
  intro t ht hcos
  have hπ := Real.pi_pos
  have ht0 : 0 < t := by linarith
  set a : ℝ := √(t/(2*π)) with ha
  set N : ℕ := ⌊a⌋₊ with hN
  have hapos : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a^2 = t/(2*π) := Real.sq_sqrt (by positivity)
  have hta : 2*π*a^2 = t := by rw [ha2]; field_simp
  have ha5 : 5 < a := by
    have : 25 < a^2 := by rw [ha2, lt_div_iff₀ (by positivity)]; nlinarith [Real.pi_lt_four]
    nlinarith
  have ha0 : 0 < a := by linarith
  have hNa : (N:ℝ) ≤ a := Nat.floor_le hapos
  have haN : a < N + 1 := Nat.lt_floor_add_one a
  have hδ : |(N:ℝ) + 1/2 - a| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
  -- the pieces
  have h1 := hRSI t ht0 N
  have h2 := hSAD a N (by rw [hta]; exact ht) hNa haN
  have htaC : (2:ℂ)*π*(a:ℂ)^2 = (t:ℂ) := by exact_mod_cast hta
  rw [htaC] at h2
  have hcos' : cos (2*π*a) ≠ 0 := by
    have : 2*π*(a - N) = 2*π*a - N*(2*π) := by ring
    rw [this, Real.cos_sub_nat_mul_two_pi] at hcos; exact hcos
  have h3 := hMOR a N hcos'
  have h4 := hSTI t (by linarith)
  -- names
  set s : ℂ := 1/2 + t*Complex.I with hs
  set G : ℂ := Complex.Gammaℝ s with hG
  set S : ℂ := ∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-s) with hS
  set L : ℂ := ∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)
      * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I) with hL
  set J : ℂ := ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I) with hJ
  set A : ℂ := (a:ℂ)^(-s) * Complex.exp (π*Complex.I*a^2) with hA
  set ϑ : ℝ := t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) with hϑ
  set θ : ℂ := Complex.exp ((ϑ:ℂ) * Complex.I) with hθ
  -- the saddle integral is L - A J
  have hE : ‖L - A*J‖ ≤ 3/5 * a^(-(3/2:ℝ)) := by
    refine le_of_eq_of_le (congrArg norm ?_) h2
    rw [hL, hJ, ← integral_const_mul, ← integral_sub (integrable_F N s) ((integrable_h N a).const_mul A)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hA]; ring
  have hGne : G ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [hs])
  have hg : 0 < ‖G‖ := norm_pos_iff.mpr hGne
  set u : ℂ := G / (‖G‖ : ℂ) with hu
  have hη : ‖u - θ‖ ≤ 1/t^3 := h4
  have hZ : (completedRiemannZeta s).re / ‖G‖ = 2 * (u * (S - L)).re := by
    rw [h1]
    have hgC : (‖G‖:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
    have : G * (S - L) = (‖G‖:ℂ) * (u * (S - L)) := by
      rw [hu]; field_simp
    rw [this, Complex.re_ofReal_mul]; field_simp
  -- the main sum
  have hC1 : (θ * S).re = ∑ n ∈ Finset.Icc 1 N, cos (ϑ - t*log n) / √n := by
    rw [hS, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have := re_phase_mul_cpow ϑ t (n:ℝ) (by exact_mod_cast hn1)
    rw [Complex.ofReal_natCast] at this
    exact this
  -- the phase of θ A
  have halog : log a = log (t/(2*π)) / 2 := Real.log_sqrt (by positivity)
  set r : ℝ := Real.exp (-(log a / 2)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := by
    rw [hr]; apply Real.exp_le_one_iff.mpr
    have : 0 ≤ log a := Real.log_nonneg (by linarith)
    linarith
  set τ : ℝ := 1/(48*t) with hτ
  have hτ0 : 0 < τ := by positivity
  have hθA : θ * A = (r:ℂ) * (Complex.exp ((τ:ℂ) * Complex.I)
      * Complex.exp (((-(π/8) : ℝ) : ℂ) * Complex.I)) := by
    have key : ϑ - t*log a + π*a^2 = τ + -(π/8) := by
      rw [hϑ, halog, ha2, hτ]; field_simp; ring
    rw [hθ, hA, Complex.cpow_def_of_ne_zero (by exact_mod_cast ha0.ne'), ← Complex.ofReal_log ha0.le,
      hr, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have key' : ((ϑ - t*log a + π*a^2 : ℝ) : ℂ) = ((τ + -(π/8) : ℝ) : ℂ) := by rw [key]
    push_cast at key' ⊢
    rw [hs]
    linear_combination Complex.I * key'
  set W : ℂ := Complex.exp (((-(π/8) : ℝ) : ℂ) * Complex.I) * J with hW
  have hWnorm : ‖W‖ ≤ 1 := by
    rw [hW, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_integral_h_le N a hδ
  have hWre : W.re = (-1)^N * sin (2*π*((N:ℝ) + 1/2 - a)^2 - π/8) / (2 * cos (2*π*a)) := by
    rw [hW, h3]; exact re_closed_form N a
  -- the correction term
  have hK : (-1)^(N+1) * (t/(2*π))^(-(1/4:ℝ)) *
          (cos (2*π*((a - N)^2 - (a - N) - 1/16)) / cos (2*π*(a - N))) = -2 * r * W.re := by
    have e1 : (t/(2*π))^(-(1/4:ℝ)) = r := by
      rw [Real.rpow_def_of_pos (by positivity), hr, halog]; congr 1; ring
    have e2 : cos (2*π*(a - N)) = cos (2*π*a) := by
      have : 2*π*(a - N) = 2*π*a - N*(2*π) := by ring
      rw [this, Real.cos_sub_nat_mul_two_pi]
    have e3 : sin (2*π*((N:ℝ) + 1/2 - a)^2 - π/8) = cos (2*π*((a - N)^2 - (a - N) - 1/16)) := by
      have : 2*π*((N:ℝ) + 1/2 - a)^2 - π/8 = 2*π*((a - N)^2 - (a - N) - 1/16) + π/2 := by ring
      rw [this, Real.sin_add_pi_div_two]
    rw [e1, e2, hWre, e3, pow_succ]
    field_simp
  -- decomposition of the error
  have hdec : (completedRiemannZeta s).re / ‖G‖
      - (2 * ∑ n ∈ Finset.Icc 1 N, cos (ϑ - t*log n) / √n
         + (-1)^(N+1) * (t/(2*π))^(-(1/4:ℝ)) *
          (cos (2*π*((a - N)^2 - (a - N) - 1/16)) / cos (2*π*(a - N))))
      = 2 * ((u - θ) * (S - L)).re - 2 * (θ * (L - A*J)).re
        - 2 * r * ((Complex.exp ((τ:ℂ) * Complex.I) - 1) * W).re := by
    rw [hZ, hK, ← hC1]
    have e : u * (S - L) = θ * S - (r:ℂ) * W - (r:ℂ) * ((Complex.exp ((τ:ℂ) * Complex.I) - 1) * W)
        - θ * (L - A*J) + (u - θ) * (S - L) := by
      have : θ * (A * J) = (r:ℂ) * W + (r:ℂ) * ((Complex.exp ((τ:ℂ) * Complex.I) - 1) * W) := by
        rw [← mul_assoc, hθA, hW]; ring
      linear_combination -this
    rw [e]
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
    ring
  -- bounds
  have hθ1 : ‖θ‖ = 1 := by rw [hθ, Complex.norm_exp_ofReal_mul_I]
  have hAn : ‖A‖ = r := by
    rw [hA, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha0,
      show (π:ℂ)*Complex.I*(a:ℂ)^2 = ((π*a^2 : ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, hr, Real.rpow_def_of_pos ha0]
    congr 1; simp [hs]; ring
  have hY1 : a^(-(3/2:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hY0 : 0 ≤ a^(-(3/2:ℝ)) := Real.rpow_nonneg hapos _
  have hJn : ‖J‖ ≤ 1 := norm_integral_h_le N a hδ
  have hLn : ‖L‖ ≤ 8/5 := by
    have : L = (L - A*J) + A*J := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hAn]
    nlinarith [norm_nonneg J]
  have hSn : ‖S‖ ≤ a := by
    refine le_trans ?_ hNa
    rw [hS]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ n ∈ Finset.Icc 1 N, ‖(n:ℂ)^(-s)‖ ≤ 1 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1)
      simp [hs]
    refine (Finset.sum_le_card_nsmul _ _ 1 this).trans ?_
    simp
  have hb1 : |((u - θ) * (S - L)).re| ≤ 1/t^3 * (a + 8/5) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul hη ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) (by positivity)
  have hb2 : |(θ * (L - A*J)).re| ≤ 3/5 * a^(-(3/2:ℝ)) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hθ1, one_mul]; exact hE
  have hb3 : |((Complex.exp ((τ:ℂ) * Complex.I) - 1) * W).re| ≤ τ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := τ)
    rw [mul_comm Complex.I, Real.norm_of_nonneg hτ0.le] at h
    calc ‖Complex.exp ((τ:ℂ) * Complex.I) - 1‖ * ‖W‖ ≤ τ * 1 :=
          mul_le_mul h hWnorm (norm_nonneg _) hτ0.le
      _ = τ := mul_one _
  -- arithmetic
  have hXY : a^(-(3/2:ℝ)) = (2*π)^(3/4:ℝ) * t^(-(3/4:ℝ)) := by
    have e1 : t^(-(3/4:ℝ)) = (2*π)^(-(3/4:ℝ)) * (a^2)^(-(3/4:ℝ)) := by
      rw [← hta, Real.mul_rpow (by positivity) (by positivity)]
    have e2 : (a^2)^(-(3/4:ℝ)) = a^(-(3/2:ℝ)) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul hapos]; norm_num
    have e3 : (2*π)^(3/4:ℝ) * (2*π)^(-(3/4:ℝ)) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    rw [e1, e2, ← mul_assoc, e3, one_mul]
  have hX0 : 0 < t^(-(3/4:ℝ)) := Real.rpow_pos_of_pos ht0 _
  have hX1 : 1/t ≤ t^(-(3/4:ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hat : a ≤ t := by
    have : a^2 ≤ t := by
      rw [ha2, div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    nlinarith
  have h2π := two_pi_rpow_le
  have ht3 : 1/t^3 * (a + 8/5) ≤ 1/100 * (1/t) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have : 1/100 * (1/t) * t^3 = t^2/100 := by field_simp
    rw [this]; nlinarith
  have hτb : τ ≤ 1/48 * (1/t) := by rw [hτ]; apply le_of_eq; field_simp
  show |(completedRiemannZeta s).re / ‖G‖
      - (2 * ∑ n ∈ Finset.Icc 1 N, cos (ϑ - t*log n) / √n
         + (-1)^(N+1) * (t/(2*π))^(-(1/4:ℝ)) *
          (cos (2*π*((a - N)^2 - (a - N) - 1/16)) / cos (2*π*(a - N))))| ≤ 5 * t^(-(3/4:ℝ))
  rw [hdec]
  have habs : |2 * ((u - θ) * (S - L)).re - 2 * (θ * (L - A*J)).re
        - 2 * r * ((Complex.exp ((τ:ℂ) * Complex.I) - 1) * W).re|
      ≤ 2 * (1/t^3 * (a + 8/5)) + 2 * (3/5 * a^(-(3/2:ℝ))) + 2 * τ := by
    have hb3' : |r * ((Complex.exp ((τ:ℂ) * Complex.I) - 1) * W).re| ≤ τ := by
      rw [abs_mul, abs_of_pos hr0]
      calc r * |((Complex.exp ((τ:ℂ) * Complex.I) - 1) * W).re| ≤ 1 * τ :=
            mul_le_mul hr1 hb3 (abs_nonneg _) (by norm_num)
        _ = τ := one_mul _
    have := abs_le.mp hb1
    have := abs_le.mp hb2
    have := abs_le.mp hb3'
    rw [abs_le]; constructor <;> linarith
  refine habs.trans ?_
  rw [hXY]
  have : (2*π)^(3/4:ℝ) * t^(-(3/4:ℝ)) ≤ 3.97 * t^(-(3/4:ℝ)) :=
    mul_le_mul_of_nonneg_right h2π hX0.le
  have ht1 : 0 < 1/t := by positivity
  nlinarith

set_option maxHeartbeats 2000000 in
/-- The second-order formula RS2. -/
lemma rs_second
    (hRSI : ∀ t : ℝ, 0 < t → ∀ N : ℕ,
      (completedRiemannZeta (1/2 + t*Complex.I)).re =
        2 * (Complex.Gammaℝ (1/2 + t*Complex.I) *
          (∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-(1/2 + t*Complex.I))
            - ∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-(1/2 + t*Complex.I))
                * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
                / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))).re)
    (hSAD : ∀ (a : ℝ) (N : ℕ), 200 ≤ 2*π*a^2 → (N:ℝ) ≤ a → a < N + 1 →
      ‖∫ y : ℝ, (((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-(1/2 + 2*π*a^2*Complex.I))
                  * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
                - (a:ℂ)^(-(1/2 + 2*π*a^2*Complex.I)) * Complex.exp (π*Complex.I*a^2)
                  * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2))
              / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)‖
        ≤ 3/5 * a^(-(3/2:ℝ)))
    (hSAD2 : ∀ (a : ℝ) (N : ℕ), 1000 ≤ 2*π*a^2 → (N:ℝ) ≤ a → a < N + 1 →
      ‖∫ y : ℝ, (((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-(1/2 + 2*π*a^2*Complex.I))
                  * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
                - (a:ℂ)^(-(1/2 + 2*π*a^2*Complex.I)) * Complex.exp (π*Complex.I*a^2)
                  * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
                  * (1 - ((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/(2*a)
                       - 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/(3*a)))
              / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)‖
        ≤ 9/10 * a^(-(5/2:ℝ)))
    (hMOR : ∀ (a : ℝ) (N : ℕ), cos (2*π*a) ≠ 0 →
      ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
              / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
        = Complex.I * (√2 * Complex.exp (π*Complex.I/8) * sin (π*a)
            - (-1)^N * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 - a)^2)) / (2 * cos (2*π*a)))
    (hMOM : ∀ (N : ℕ),
      ContDiff ℝ 3 (fun b : ℝ => ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
              / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) ∧
      ∀ a : ℝ,
        ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
              * (((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/2
                  + 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/3)
              / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
          = iteratedDeriv 3 (fun b : ℝ => ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
              / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) a / (96*π^2))
    (hSTI : ∀ t : ℝ, 10 ≤ t →
      ‖Complex.Gammaℝ (1/2 + t*Complex.I) / (‖Complex.Gammaℝ (1/2 + t*Complex.I)‖ : ℂ)
         - Complex.exp (((t/2*Real.log (t/(2*Real.pi)) - t/2 - Real.pi/8 + 1/(48*t) : ℝ) : ℂ) * Complex.I)‖ ≤ 1/t^3) :
    ∀ t : ℝ, 1000 ≤ t →
      cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)) ≠ 0 →
      |(completedRiemannZeta (1/2 + t*Complex.I)).re / ‖Complex.Gammaℝ (1/2 + t*Complex.I)‖
        - (2 * ∑ n ∈ Finset.Icc 1 ⌊√(t/(2*π))⌋₊,
              cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
           + (-1)^(⌊√(t/(2*π))⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) *
              (cos (2*π*((√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)^2 - (√(t/(2*π)) - ⌊√(t/(2*π))⌋₊) - 1/16))
                / cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊))
               - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q))
                   (√(t/(2*π)) - ⌊√(t/(2*π))⌋₊) / (96*π^2*√(t/(2*π)))))| ≤ 20 * t^(-(5/4:ℝ)) := by
  intro t ht hcos
  have hπ := Real.pi_pos
  have ht0 : 0 < t := by linarith
  set a : ℝ := √(t/(2*π)) with ha
  set N : ℕ := ⌊a⌋₊ with hN
  have hapos : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a^2 = t/(2*π) := Real.sq_sqrt (by positivity)
  have hta : 2*π*a^2 = t := by rw [ha2]; field_simp
  have ha12 : 12 < a := ar_a12 a t ht hapos ha2
  have ha0 : 0 < a := by linarith
  have hNa : (N:ℝ) ≤ a := Nat.floor_le hapos
  have haN : a < N + 1 := Nat.lt_floor_add_one a
  have hδ : |(N:ℝ) + 1/2 - a| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
  -- the pieces
  have h1 := hRSI t ht0 N
  have hs1 := hSAD a N (by rw [hta]; linarith) hNa haN
  have hs2 := hSAD2 a N (by rw [hta]; exact ht) hNa haN
  have htaC : (2:ℂ)*π*(a:ℂ)^2 = (t:ℂ) := by exact_mod_cast hta
  rw [htaC] at hs1 hs2
  have hcos' : cos (2*π*a) ≠ 0 := by
    have : 2*π*(a - N) = 2*π*a - N*(2*π) := by ring
    rw [this, Real.cos_sub_nat_mul_two_pi] at hcos; exact hcos
  have h3 := hMOR a N hcos'
  have h4 := hSTI t (by linarith)
  obtain ⟨hCD, hMval⟩ := hMOM N
  have hM := hMval a
  -- names
  set s : ℂ := 1/2 + t*Complex.I with hs
  set G : ℂ := Complex.Gammaℝ s with hG
  set S : ℂ := ∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-s) with hS
  set L : ℂ := ∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)
      * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I) with hL
  set J : ℂ := ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I) with hJ
  set M : ℂ := ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          * (((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/2
              + 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/3)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I) with hMdef
  set A : ℂ := (a:ℂ)^(-s) * Complex.exp (π*Complex.I*a^2) with hA
  set ϑ : ℝ := t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) with hϑ
  set θ : ℂ := Complex.exp ((ϑ:ℂ) * Complex.I) with hθ
  have haC : (a:ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  -- the two saddle integrals
  have hE : ‖L - A*J‖ ≤ 3/5 * a^(-(3/2:ℝ)) := by
    refine le_of_eq_of_le (congrArg norm ?_) hs1
    rw [hL, hJ, ← integral_const_mul, ← integral_sub (integrable_F N s) ((integrable_h N a).const_mul A)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hA]; ring
  have hE2 : ‖L - A*(J - M/a)‖ ≤ 9/10 * a^(-(5/2:ℝ)) := by
    refine le_of_eq_of_le (congrArg norm ?_) hs2
    have hsplit : L - A*(J - M/a) = L - A*J + (A/a)*M := by field_simp; ring
    have hi1 : Integrable (fun y : ℝ => ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)
          * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
        - A * (Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))) :=
      (integrable_F N s).sub ((integrable_h N a).const_mul A)
    have hi2 : Integrable (fun y : ℝ => (A/a) * (Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          * (((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/2
              + 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/3)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))) :=
      (integrable_hm N a).const_mul (A/a)
    have e : ∫ y : ℝ, (((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)
          * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
        - A * (Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
        + (A/a) * (Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          * (((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/2
              + 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/3)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))) = L - A*J + (A/a)*M := by
      rw [integral_add hi1 hi2, integral_sub (integrable_F N s) ((integrable_h N a).const_mul A),
        integral_const_mul, integral_const_mul]
    rw [hsplit, ← e]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hA]; field_simp; ring
  have hGne : G ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [hs])
  have hg : 0 < ‖G‖ := norm_pos_iff.mpr hGne
  set u : ℂ := G / (‖G‖ : ℂ) with hu
  have hη : ‖u - θ‖ ≤ 1/t^3 := h4
  have hZ : (completedRiemannZeta s).re / ‖G‖ = 2 * (u * (S - L)).re := by
    rw [h1]
    have hgC : (‖G‖:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
    have : G * (S - L) = (‖G‖:ℂ) * (u * (S - L)) := by
      rw [hu]; field_simp
    rw [this, Complex.re_ofReal_mul]; field_simp
  -- the main sum
  have hC1 : (θ * S).re = ∑ n ∈ Finset.Icc 1 N, cos (ϑ - t*log n) / √n := by
    rw [hS, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have := re_phase_mul_cpow ϑ t (n:ℝ) (by exact_mod_cast hn1)
    rw [Complex.ofReal_natCast] at this
    exact this
  -- the phase of θ A
  have halog : log a = log (t/(2*π)) / 2 := Real.log_sqrt (by positivity)
  set r : ℝ := Real.exp (-(log a / 2)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hlog0 : 0 ≤ log a := Real.log_nonneg (by linarith)
  have hr1 : r ≤ 1 := by
    rw [hr]; apply Real.exp_le_one_iff.mpr; linarith
  set τ : ℝ := 1/(48*t) with hτ
  have hτ0 : 0 < τ := by positivity
  have hθA : θ * A = (r:ℂ) * (Complex.exp ((τ:ℂ) * Complex.I)
      * Complex.exp (((-(π/8) : ℝ) : ℂ) * Complex.I)) := by
    have key : ϑ - t*log a + π*a^2 = τ + -(π/8) := by
      rw [hϑ, halog, ha2, hτ]; field_simp; ring
    rw [hθ, hA, Complex.cpow_def_of_ne_zero (by exact_mod_cast ha0.ne'), ← Complex.ofReal_log ha0.le,
      hr, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have key' : ((ϑ - t*log a + π*a^2 : ℝ) : ℂ) = ((τ + -(π/8) : ℝ) : ℂ) := by rw [key]
    push_cast at key' ⊢
    rw [hs]
    linear_combination Complex.I * key'
  set W : ℂ := Complex.exp (((-(π/8) : ℝ) : ℂ) * Complex.I) * J with hW
  set W3 : ℂ := Complex.exp (((-(π/8) : ℝ) : ℂ) * Complex.I) * M with hW3
  have hJn : ‖J‖ ≤ 1 := norm_integral_h_le N a hδ
  have hWnorm : ‖W‖ ≤ 1 := by
    rw [hW, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hJn
  have hW3norm : ‖W3‖ = ‖M‖ := by
    rw [hW3, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hWre : W.re = -(1/2) * (-1)^(N+1) *
      (cos (2*π*((a - N)^2 - (a - N) - 1/16)) / cos (2*π*(a - N))) := by
    rw [hW, h3, re_closed_form N a, closed_form_psi N a]
  -- the third derivative
  have hW3re : W3.re = -(1/2) * (-1)^(N+1) *
      iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) (a - N) / (96*π^2) := by
    have hev : (fun b : ℝ => (Complex.exp (((-(π/8) : ℝ) : ℂ) * Complex.I) *
          (∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
            / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))).re)
        =ᶠ[nhds a] (fun b : ℝ => -(1/2) * (-1)^(N+1) *
          (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) (b - N)) := by
      have hne : ∀ᶠ b in nhds a, cos (2*π*b) ≠ 0 :=
        (by fun_prop : Continuous fun b : ℝ => cos (2*π*b)).continuousAt.eventually_ne hcos'
      filter_upwards [hne] with b hb
      rw [hMOR b N hb, re_closed_form N b, closed_form_psi N b]
    have e1 := iteratedDeriv_three_re_const_mul (Complex.exp (((-(π/8) : ℝ) : ℂ) * Complex.I)) _ hCD a
    have e2 := Filter.EventuallyEq.iteratedDeriv_eq 3 hev
    have e3 := iteratedDeriv_const_mul_field (n := 3) (x := a) (-(1/2) * (-1)^(N+1) : ℝ)
      (fun b : ℝ => (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) (b - N))
    have e4 := congrFun (iteratedDeriv_comp_sub_const' 3
      (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) (N:ℝ)) a
    have hre : W3.re = (Complex.exp (((-(π/8) : ℝ) : ℂ) * Complex.I) *
        iteratedDeriv 3 (fun b : ℝ => ∫ y : ℝ,
          Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
            / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) a).re
          / (96*π^2) := by
      rw [hW3, hM, ← Complex.div_ofReal_re]
      congr 1; push_cast; ring
    rw [hre, ← e1, e2, e3, e4]
  -- the two correction terms
  have hK : (-1)^(N+1) * (t/(2*π))^(-(1/4:ℝ)) *
          (cos (2*π*((a - N)^2 - (a - N) - 1/16)) / cos (2*π*(a - N))
           - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) (a - N)
              / (96*π^2*a)) = -2 * r * (W.re - W3.re / a) := by
    have e1 : (t/(2*π))^(-(1/4:ℝ)) = r := by
      rw [Real.rpow_def_of_pos (by positivity), hr, halog]; congr 1; ring
    have hsq : ((-1:ℝ)^(N+1))^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e1, hWre, hW3re]
    field_simp
    ring
  -- decomposition of the error
  have hdec : (completedRiemannZeta s).re / ‖G‖
      - (2 * ∑ n ∈ Finset.Icc 1 N, cos (ϑ - t*log n) / √n
         + (-1)^(N+1) * (t/(2*π))^(-(1/4:ℝ)) *
          (cos (2*π*((a - N)^2 - (a - N) - 1/16)) / cos (2*π*(a - N))
           - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) (a - N)
              / (96*π^2*a)))
      = 2 * ((u - θ) * (S - L)).re - 2 * (θ * (L - A*(J - M/a))).re
        - 2 * (r * ((Complex.exp ((τ:ℂ) * Complex.I) - 1) * (W - W3/a)).re) := by
    rw [hZ, hK, ← hC1]
    have e : u * (S - L) = θ * S - (r:ℂ) * (W - W3/a)
        - (r:ℂ) * ((Complex.exp ((τ:ℂ) * Complex.I) - 1) * (W - W3/a))
        - θ * (L - A*(J - M/a)) + (u - θ) * (S - L) := by
      have : θ * (A * (J - M/a)) = (r:ℂ) * (W - W3/a)
          + (r:ℂ) * ((Complex.exp ((τ:ℂ) * Complex.I) - 1) * (W - W3/a)) := by
        rw [← mul_assoc, hθA, hW, hW3]; ring
      linear_combination -this
    rw [e]
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.div_ofReal_re]
    ring
  -- bounds
  have hθ1 : ‖θ‖ = 1 := by rw [hθ, Complex.norm_exp_ofReal_mul_I]
  have hAn : ‖A‖ = r := by
    rw [hA, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha0,
      show (π:ℂ)*Complex.I*(a:ℂ)^2 = ((π*a^2 : ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, hr, Real.rpow_def_of_pos ha0]
    congr 1; simp [hs]; ring
  -- powers of a
  have hrpow : r = a^(-(1/2:ℝ)) := by
    rw [hr, Real.rpow_def_of_pos ha0]; congr 1; ring
  have hY5 : a^(-(5/2:ℝ)) * a^2 = r := by
    rw [hrpow, ← Real.rpow_natCast a 2, ← Real.rpow_add ha0]; norm_num
  have hY3 : a^(-(3/2:ℝ)) = a^(-(5/2:ℝ)) * a := by
    have : a^(-(5/2:ℝ)) * a = a^(-(5/2:ℝ)) * a^(1:ℝ) := by rw [Real.rpow_one]
    rw [this, ← Real.rpow_add ha0]; norm_num
  have hY50 : 0 < a^(-(5/2:ℝ)) := Real.rpow_pos_of_pos ha0 _
  have hY51 : a^(-(5/2:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hY31 : a^(-(3/2:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hY30 : 0 ≤ a^(-(3/2:ℝ)) := Real.rpow_nonneg hapos _
  have hLn : ‖L‖ ≤ 8/5 := by
    have : L = (L - A*J) + A*J := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hAn]
    have : r * ‖J‖ ≤ 1 * 1 := mul_le_mul hr1 hJn (norm_nonneg _) (by norm_num)
    linarith
  have hSn : ‖S‖ ≤ a := by
    refine le_trans ?_ hNa
    rw [hS]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ n ∈ Finset.Icc 1 N, ‖(n:ℂ)^(-s)‖ ≤ 1 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1)
      simp [hs]
    refine (Finset.sum_le_card_nsmul _ _ 1 this).trans ?_
    simp
  -- the moment integral is bounded through the two saddle estimates
  have hMn : r * (‖M‖ / a) ≤ 3/2 * a^(-(3/2:ℝ)) := by
    have e : (A/a) * M = (L - A*(J - M/a)) - (L - A*J) := by field_simp; ring
    have h1 : ‖(A/a) * M‖ = r * (‖M‖ / a) := by
      rw [norm_mul, norm_div, hAn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; ring
    rw [← h1, e]
    refine (norm_sub_le _ _).trans ?_
    have : a^(-(5/2:ℝ)) ≤ a^(-(3/2:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have hb1 : |((u - θ) * (S - L)).re| ≤ 1/t^3 * (a + 8/5) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul hη ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) (by positivity)
  have hb2 : |(θ * (L - A*(J - M/a))).re| ≤ 9/10 * a^(-(5/2:ℝ)) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hθ1, one_mul]; exact hE2
  have hb3 : |r * ((Complex.exp ((τ:ℂ) * Complex.I) - 1) * (W - W3/a)).re|
      ≤ τ * (r + 3/2 * a^(-(3/2:ℝ))) := by
    rw [abs_mul, abs_of_pos hr0]
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := τ)
    rw [mul_comm Complex.I, Real.norm_of_nonneg hτ0.le] at h
    have hWW : ‖W - W3/a‖ ≤ 1 + ‖M‖/a := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, hW3norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      linarith
    have h2 : |((Complex.exp ((τ:ℂ) * Complex.I) - 1) * (W - W3/a)).re| ≤ τ * (1 + ‖M‖/a) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul h hWW (norm_nonneg _) hτ0.le
    calc r * |((Complex.exp ((τ:ℂ) * Complex.I) - 1) * (W - W3/a)).re|
        ≤ r * (τ * (1 + ‖M‖/a)) := mul_le_mul_of_nonneg_left h2 hr0.le
      _ = τ * (r + r * (‖M‖/a)) := by ring
      _ ≤ τ * (r + 3/2 * a^(-(3/2:ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hτ0.le; linarith
  -- arithmetic, in units of a^(-5/2)
  have ht6 : 6*a^2 ≤ t := by rw [← hta]; exact ar_t6 a
  have k1 : τ * r = a^(-(5/2:ℝ)) / (96*π) := by
    rw [hτ, ← hY5, ← hta]; field_simp; ring
  have k1' : τ * r ≤ a^(-(5/2:ℝ)) / 288 := by
    rw [k1]
    exact div_le_div_of_nonneg_left hY50.le (by norm_num) (by linarith [Real.pi_gt_three])
  have k2 : τ * (3/2 * a^(-(3/2:ℝ))) ≤ a^(-(5/2:ℝ)) / 288 := by
    rw [hY3, hτ]; exact ar_k2 a t _ ha12 ht6 hY50.le
  have hrge : 1/a ≤ r := by
    rw [hr, one_div, ← Real.exp_log ha0, ← Real.exp_neg, Real.exp_log ha0]
    apply Real.exp_le_exp.mpr; linarith
  have k3 : 1/t^3 * (a + 8/5) ≤ a^(-(5/2:ℝ)) / 1000 :=
    ar_k3 a t _ ha12 ht6 (ar_Yge a r _ ha0 hY5 hrge)
  have hXY : a^(-(5/2:ℝ)) = (2*π)^(5/4:ℝ) * t^(-(5/4:ℝ)) := by
    have e1 : t^(-(5/4:ℝ)) = (2*π)^(-(5/4:ℝ)) * (a^2)^(-(5/4:ℝ)) := by
      rw [← hta, Real.mul_rpow (by positivity) (by positivity)]
    have e2 : (a^2)^(-(5/4:ℝ)) = a^(-(5/2:ℝ)) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul hapos]; norm_num
    have e3 : (2*π)^(5/4:ℝ) * (2*π)^(-(5/4:ℝ)) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    rw [e1, e2, ← mul_assoc, e3, one_mul]
  have hX0 : 0 < t^(-(5/4:ℝ)) := Real.rpow_pos_of_pos ht0 _
  have h2π := two_pi_rpow54_le
  show |(completedRiemannZeta s).re / ‖G‖
      - (2 * ∑ n ∈ Finset.Icc 1 N, cos (ϑ - t*log n) / √n
         + (-1)^(N+1) * (t/(2*π))^(-(1/4:ℝ)) *
          (cos (2*π*((a - N)^2 - (a - N) - 1/16)) / cos (2*π*(a - N))
           - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) (a - N)
              / (96*π^2*a)))| ≤ 20 * t^(-(5/4:ℝ))
  rw [hdec]
  have habs : |2 * ((u - θ) * (S - L)).re - 2 * (θ * (L - A*(J - M/a))).re
        - 2 * (r * ((Complex.exp ((τ:ℂ) * Complex.I) - 1) * (W - W3/a)).re)|
      ≤ 2 * (1/t^3 * (a + 8/5)) + 2 * (9/10 * a^(-(5/2:ℝ)))
        + 2 * (τ * (r + 3/2 * a^(-(3/2:ℝ)))) := by
    have := abs_le.mp hb1
    have := abs_le.mp hb2
    have := abs_le.mp hb3
    rw [abs_le]; constructor <;> linarith
  refine habs.trans ?_
  have hsum : τ * (r + 3/2 * a^(-(3/2:ℝ))) = τ * r + τ * (3/2 * a^(-(3/2:ℝ))) := by ring
  have hfin : a^(-(5/2:ℝ)) ≤ 9.95 * t^(-(5/4:ℝ)) := by
    rw [hXY]; exact mul_le_mul_of_nonneg_right h2π hX0.le
  rw [hsum]
  linarith

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1.H2 := by
  intro h1 h2 h3 h4
  have hHALF := half_main h2.2.2 h3.2.2.1 h3.2.2.2 h4
  have hRSI := rsi_main hHALF h3.2.1 h3.1
  exact ⟨rs_first hRSI h1.1 h2.1 h1.2.2, rs_second hRSI h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2⟩

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H2_R1
