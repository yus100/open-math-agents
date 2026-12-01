import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H2_R1
import Mathlib

/-! SADDLE, SADDLE2 and STIRLING: the saddle-point remainder of the Riemann-Siegel integral on the line through
`N + 1/2` to first and second order (namespace `SaddlePart`), and the Stirling phase of `Gammaℝ` on the critical
line (namespace `StirlingPart`). Each part is proved against a local copy of its statement; the last theorem
puts them together. -/

namespace SaddlePart

section
open Real
/-- The statement proved in this part, as in the hypothesis it belongs to. -/
def Statement : Prop := (∀ (a : ℝ) (N : ℕ), 200 ≤ 2*π*a^2 → (N:ℝ) ≤ a → a < N + 1 →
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
      ≤ 9/10 * a^(-(5/2:ℝ)))
end

section
/-
SADDLE and SADDLE2: the saddle-point remainder of the Riemann-Siegel integral on the line through
N + 1/2, to first order (3/5 a^(-3/2), 200 <= 2 pi a^2) and with one more Taylor term subtracted
(9/10 a^(-5/2), 1000 <= 2 pi a^2).

Notation: c = N + 1/2, x = c + (1+i) y, z = x - a, delta = c - a, eta = y + delta/2, rho = |z|,
P = rho/2 + (2 pi/3) rho^3, Q = rho^2/4 + (pi/2) rho^4. Two zones, split at rho = (2/5) a.
  near (namespace NB): x^(-s) e^(pi i x^2) = a^(-s) e^(pi i a^2) e^(2 pi i z^2) e^w with
    |w| <= W = P/a + (5/3) Q/a^2; first order |e^w - 1| <= W + W^2/2 e^W; second order
    e^w - 1 - w1 = (e^w - 1 - w) + (w - w1), w1 = -z/(2a) - 2 pi i z^3/(3a), |w - w1| <= (5/3) Q/a^2.
  far (SD.far_bound, SD.far_bound2): the terms separately; |x^(-s) e^(pi i x^2)| = |x|^(-1/2) e^E,
    E = 2 pi a^2 arg x - 2 pi y (c + y), arg x <= y/c for y >= -pi c/2, arg x <= -pi/2 for y <= -c.
  majorants: a^(-1/2) (Gn(eta)/a + Gf a c y) and a^(-1/2) (Gn2(eta)/a^2 + Gf2 a c y);
    integral of Gn <= 0.465, a * integral of Gf <= 0.01; integral of Gn2 <= 0.66,
    a^2 * integral of Gf2 <= 0.04 (Gaussian moments at rates 4 pi and 3 pi).
-/

namespace NB

open Complex
open scoped Real

lemma exp_sub_one_le {W : ℝ} (hW : 0 ≤ W) : Real.exp W - 1 ≤ W + W ^ 2 / 2 * Real.exp W := by
  have h2 : Real.exp (-W) * Real.exp W = 1 := by rw [← Real.exp_add]; simp
  have key : Real.exp W - 1 - W ≤ W ^ 2 / 2 * Real.exp W := by
    have hmono : MonotoneOn (fun x : ℝ => x ^ 2 / 2 - 1 + Real.exp (-x) * (1 + x)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro x hx
        rw [interior_Ici] at hx
        have hx0 : 0 < x := hx
        have hd : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - 1 + Real.exp (-x) * (1 + x))
            (x - x * Real.exp (-x)) x := by
          have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - 1) x x := by
            have := ((hasDerivAt_pow 2 x).div_const 2).sub_const 1
            simpa using this
          have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
            simpa using (hasDerivAt_neg x).exp
          have h3 : HasDerivAt (fun x : ℝ => (1 + x)) 1 x := by
            simpa using (hasDerivAt_id x).const_add 1
          have h4 := h1.add (h2.mul h3)
          have e : x + (-Real.exp (-x) * (1 + x) + Real.exp (-x) * 1) = x - x * Real.exp (-x) := by
            ring
          rw [e] at h4
          exact h4
        rw [hd.deriv]
        have h5 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith
    have h0 := hmono Set.self_mem_Ici hW hW
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_sub,
      neg_zero, Real.exp_zero, add_zero, mul_one, neg_add_cancel] at h0
    have h4 : (W ^ 2 / 2 - 1 + Real.exp (-W) * (1 + W)) * Real.exp W
        = W ^ 2 / 2 * Real.exp W - Real.exp W + (1 + W) := by
      have h5 : Real.exp (-W) * (1 + W) * Real.exp W = (1 + W) * (Real.exp (-W) * Real.exp W) := by
        ring
      rw [add_mul, h5, h2]; ring
    have h6 := mul_nonneg h0 (Real.exp_pos W).le
    rw [h4] at h6
    linarith
  linarith

lemma cexp_sub_one_le (w : ℂ) {W : ℝ} (h : ‖w‖ ≤ W) :
    ‖cexp w - 1‖ ≤ W + W ^ 2 / 2 * Real.exp W := by
  have h1 := norm_exp_sub_sum_le_exp_norm_sub_sum w 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at h1
  have hW : 0 ≤ W := (norm_nonneg w).trans h
  have h2 : Real.exp ‖w‖ ≤ Real.exp W := Real.exp_le_exp.mpr h
  have h3 := exp_sub_one_le hW
  linarith

/-- The real inequalities: `W ≤ (3/2) P / a` and `W ≤ 9/640 + (π/2) ρ²`. -/
lemma real_part {a ρ P Q : ℝ} (ha0 : 0 < a) (ha : 100 ≤ π * a ^ 2) (hρ0 : 0 ≤ ρ)
    (hz : ρ ≤ 2 / 5 * a) (hP : P = ρ / 2 + 2 * π / 3 * ρ ^ 3)
    (hQ : Q = ρ ^ 2 / 4 + π / 2 * ρ ^ 4) :
    P / a + 5 / 3 * Q / a ^ 2 ≤ 3 / 2 * P / a ∧
    P / a + 5 / 3 * Q / a ^ 2 ≤ 9 / 640 + π / 2 * ρ ^ 2 := by
  have hpi : 0 < π := Real.pi_pos
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  -- W ≤ (3/2) P / a
  have hρ2 : ρ ^ 2 ≤ 2 / 5 * a * ρ := by
    calc ρ ^ 2 = ρ * ρ := by ring
      _ ≤ ρ * (2 / 5 * a) := mul_le_mul_of_nonneg_left hz hρ0
      _ = 2 / 5 * a * ρ := by ring
  have hρ3 : ρ ^ 3 ≤ 2 / 5 * a * ρ ^ 2 := by
    calc ρ ^ 3 = ρ ^ 2 * ρ := by ring
      _ ≤ ρ ^ 2 * (2 / 5 * a) := mul_le_mul_of_nonneg_left hz (pow_nonneg hρ0 2)
      _ = 2 / 5 * a * ρ ^ 2 := by ring
  have hρ4 : ρ ^ 4 ≤ 2 / 5 * a * ρ ^ 3 := by
    calc ρ ^ 4 = ρ ^ 3 * ρ := by ring
      _ ≤ ρ ^ 3 * (2 / 5 * a) := mul_le_mul_of_nonneg_left hz (pow_nonneg hρ0 3)
      _ = 2 / 5 * a * ρ ^ 3 := by ring
  have hQP : Q ≤ 3 * a / 10 * P := by
    rw [hQ, hP]
    have h1 := mul_le_mul_of_nonneg_left hρ4 hpi.le
    have h2 : 0 ≤ a * ρ := mul_nonneg ha0.le hρ0
    linarith
  have hW32 : P / a + 5 / 3 * Q / a ^ 2 ≤ 3 / 2 * P / a := by
    have e1 : 5 / 3 * Q / a ^ 2 ≤ 5 / 3 * (3 * a / 10 * P) / a ^ 2 := by gcongr
    have e2 : 5 / 3 * (3 * a / 10 * P) / a ^ 2 = 1 / 2 * P / a := by field_simp; ring
    have e3 : 3 / 2 * P / a = P / a + 1 / 2 * P / a := by ring
    linarith
  -- e^W ≤ e^{9/640} e^{(π/2) ρ²}
  have hWexp : P / a + 5 / 3 * Q / a ^ 2 ≤ 9 / 640 + π / 2 * ρ ^ 2 := by
    have e1 : 3 / 2 * P / a = 3 / 4 * ρ / a + π * (ρ ^ 3 / a) := by rw [hP]; field_simp; ring
    have e2 : ρ ^ 3 / a ≤ 2 / 5 * ρ ^ 2 := by
      rw [div_le_iff₀ ha0]; linarith
    have e3 : π * (ρ ^ 3 / a) ≤ π * (2 / 5 * ρ ^ 2) := mul_le_mul_of_nonneg_left e2 hpi.le
    have hb1 : (45 / (32 * π)) / a ^ 2 ≤ 9 / 640 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hb2 : 0 ≤ (π * ρ - (15 / 4) / a) ^ 2 / (10 * π) := by positivity
    have hb3 : (π * ρ - (15 / 4) / a) ^ 2 / (10 * π)
        = π / 10 * ρ ^ 2 - 3 / 4 * ρ / a + (45 / (32 * π)) / a ^ 2 := by
      field_simp; ring
    linarith
  exact ⟨hW32, hWexp⟩

/-- The bound for `w`. -/
lemma w_bound {a ρ P Q : ℝ} {ζ L w : ℂ} (ha0 : 0 < a) (hζn : ‖ζ‖ = ρ / a) (hζ25 : ‖ζ‖ ≤ 2 / 5)
    (hL : L = log (1 + ζ)) (hw : w = -L / 2 - 2 * π * I * a ^ 2 * (L - ζ + ζ ^ 2 / 2))
    (hP : P = ρ / 2 + 2 * π / 3 * ρ ^ 3) (hQ : Q = ρ ^ 2 / 4 + π / 2 * ρ ^ 4) :
    ‖w‖ ≤ P / a + 5 / 3 * Q / a ^ 2 := by
  have hpi : 0 < π := Real.pi_pos
  have hζ1 : ‖ζ‖ < 1 := by linarith
  have hinv : (1 - ‖ζ‖)⁻¹ ≤ 5 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  have hLζ : ‖L - ζ‖ ≤ 5 / 6 * (ρ / a) ^ 2 := by
    have h := norm_log_one_add_sub_self_le hζ1
    rw [← hL] at h
    calc ‖L - ζ‖ ≤ ‖ζ‖ ^ 2 * (1 - ‖ζ‖)⁻¹ / 2 := h
      _ ≤ ‖ζ‖ ^ 2 * (5 / 3) / 2 := by gcongr
      _ = 5 / 6 * (ρ / a) ^ 2 := by rw [hζn]; ring
  have hL3 : ‖L - (ζ - ζ ^ 2 / 2 + ζ ^ 3 / 3)‖ ≤ 5 / 12 * (ρ / a) ^ 4 := by
    have h := norm_log_sub_logTaylor_le 3 hζ1
    have e : logTaylor (3 + 1) ζ = ζ - ζ ^ 2 / 2 + ζ ^ 3 / 3 := by
      simp [logTaylor, Finset.sum_range_succ]
      ring
    rw [e, ← hL] at h
    calc ‖L - (ζ - ζ ^ 2 / 2 + ζ ^ 3 / 3)‖ ≤ ‖ζ‖ ^ (3 + 1) * (1 - ‖ζ‖)⁻¹ / ((3:ℕ) + 1) := h
      _ ≤ ‖ζ‖ ^ (3 + 1) * (5 / 3) / ((3:ℕ) + 1) := by gcongr
      _ = 5 / 12 * (ρ / a) ^ 4 := by rw [hζn]; push_cast; ring
  have hwdec : w = -(L - ζ) / 2 - ζ / 2 - 2 * π * I * a ^ 2 * (L - (ζ - ζ ^ 2 / 2 + ζ ^ 3 / 3))
      - 2 * π * I * a ^ 2 * (ζ ^ 3 / 3) := by
    rw [hw]; ring
  have hcoef : ‖(2:ℂ) * π * I * (a:ℂ) ^ 2‖ = 2 * π * a ^ 2 := by
    have e : (2:ℂ) * π * I * (a:ℂ) ^ 2 = ((2 * π * a ^ 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hW : ‖w‖ ≤ P / a + 5 / 3 * Q / a ^ 2 := by
    have n1 : ‖-(L - ζ) / 2‖ ≤ 5 / 12 * (ρ / a) ^ 2 := by
      rw [norm_div, norm_neg, Complex.norm_ofNat]
      linarith
    have n2 : ‖ζ / 2‖ = ρ / a / 2 := by
      rw [norm_div, hζn, Complex.norm_ofNat]
    have n3 : ‖2 * π * I * a ^ 2 * (L - (ζ - ζ ^ 2 / 2 + ζ ^ 3 / 3))‖
        ≤ 2 * π * a ^ 2 * (5 / 12 * (ρ / a) ^ 4) := by
      rw [norm_mul, hcoef]
      exact mul_le_mul_of_nonneg_left hL3 (by positivity)
    have n4 : ‖2 * π * I * a ^ 2 * (ζ ^ 3 / 3)‖ = 2 * π * a ^ 2 * ((ρ / a) ^ 3 / 3) := by
      rw [norm_mul, hcoef, norm_div, norm_pow, hζn, Complex.norm_ofNat]
    have h4 : ‖w‖ ≤ ‖-(L - ζ) / 2‖ + ‖ζ / 2‖
        + ‖2 * π * I * a ^ 2 * (L - (ζ - ζ ^ 2 / 2 + ζ ^ 3 / 3))‖
        + ‖2 * π * I * a ^ 2 * (ζ ^ 3 / 3)‖ := by
      rw [hwdec]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    have h5 : 5 / 12 * (ρ / a) ^ 2 + ρ / a / 2 + 2 * π * a ^ 2 * (5 / 12 * (ρ / a) ^ 4)
        + 2 * π * a ^ 2 * ((ρ / a) ^ 3 / 3) = P / a + 5 / 3 * Q / a ^ 2 := by
      rw [hP, hQ]; field_simp; ring
    linarith
  exact hW

/-- Lemma A. -/
lemma near_bound (a c y : ℝ) (ha0 : 0 < a) (ha : 100 ≤ Real.pi * a ^ 2)
    (hz : ‖((c:ℂ) + (1 + Complex.I) * y - a)‖ ≤ 2 / 5 * a) :
    ‖((c:ℂ) + (1 + Complex.I) * y) ^ (-(1 / 2 + 2 * Real.pi * a ^ 2 * Complex.I))
          * Complex.exp (Real.pi * Complex.I * ((c:ℂ) + (1 + Complex.I) * y) ^ 2)
        - (a:ℂ) ^ (-(1 / 2 + 2 * Real.pi * a ^ 2 * Complex.I))
          * Complex.exp (Real.pi * Complex.I * a ^ 2)
          * Complex.exp (2 * Real.pi * Complex.I * ((c:ℂ) + (1 + Complex.I) * y - a) ^ 2)‖
      ≤ a ^ (-(1 / 2 : ℝ))
          * Real.exp (Real.pi * (c - a) ^ 2 - 4 * Real.pi * (y + (c - a) / 2) ^ 2)
          * ((‖((c:ℂ) + (1 + Complex.I) * y - a)‖ / 2
                + 2 * Real.pi / 3 * ‖((c:ℂ) + (1 + Complex.I) * y - a)‖ ^ 3) / a
            + 5 / 3 * (‖((c:ℂ) + (1 + Complex.I) * y - a)‖ ^ 2 / 4
                + Real.pi / 2 * ‖((c:ℂ) + (1 + Complex.I) * y - a)‖ ^ 4) / a ^ 2
            + 9 / 8 * ((‖((c:ℂ) + (1 + Complex.I) * y - a)‖ / 2
                + 2 * Real.pi / 3 * ‖((c:ℂ) + (1 + Complex.I) * y - a)‖ ^ 3) ^ 2 / a ^ 2)
              * Real.exp (9 / 640)
              * Real.exp (Real.pi / 2 * ‖((c:ℂ) + (1 + Complex.I) * y - a)‖ ^ 2)) := by
  have hpi : 0 < π := Real.pi_pos
  -- the Gaussian factor
  have hG : ‖cexp (2 * π * I * ((c:ℂ) + (1 + I) * y - a) ^ 2)‖
      = Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2) := by
    rw [norm_exp]
    congr 1
    simp [pow_two]
    ring
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = (c:ℂ) + (1 + I) * y := ⟨_, rfl⟩
  rw [← hx] at hz hG ⊢
  rw [← hG]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ‖x - a‖ := ⟨_, rfl⟩
  rw [← hρ] at hz ⊢
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact norm_nonneg _
  have hane : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha0.ne'
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = (x - a) / a := ⟨_, rfl⟩
  have hζn : ‖ζ‖ = ρ / a := by
    rw [hζ, norm_div, hρ, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hζ25 : ‖ζ‖ ≤ 2 / 5 := by rw [hζn, div_le_iff₀ ha0]; linarith
  have hζ1 : ‖ζ‖ < 1 := by linarith
  have hxa : x = a * (1 + ζ) := by rw [hζ]; field_simp; ring
  have h1ζ : 1 + ζ ≠ 0 := by
    intro h
    have e : ζ = -1 := by linear_combination h
    rw [e, norm_neg, norm_one] at hζ1
    linarith
  have hx0 : x ≠ 0 := by rw [hxa]; exact mul_ne_zero hane h1ζ
  obtain ⟨L, hL⟩ : ∃ L : ℂ, L = log (1 + ζ) := ⟨_, rfl⟩
  have hlogx : log x = (Real.log a : ℂ) + L := by
    rw [hxa, hL]; exact log_ofReal_mul ha0 h1ζ
  have hloga : log (a:ℂ) = (Real.log a : ℂ) := (ofReal_log ha0.le).symm
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = 1 / 2 + 2 * π * a ^ 2 * I := ⟨_, rfl⟩
  rw [← hs]
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = -L / 2 - 2 * π * I * a ^ 2 * (L - ζ + ζ ^ 2 / 2) := ⟨_, rfl⟩
  -- the exact factorisation
  have hfac : x ^ (-s) * cexp (π * I * x ^ 2)
      = (a:ℂ) ^ (-s) * cexp (π * I * a ^ 2) * cexp (2 * π * I * (x - a) ^ 2) * cexp w := by
    rw [cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hane, hlogx, hloga, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hw, hs, hxa]
    ring
  have hdiff : x ^ (-s) * cexp (π * I * x ^ 2)
        - (a:ℂ) ^ (-s) * cexp (π * I * a ^ 2) * cexp (2 * π * I * (x - a) ^ 2)
      = (a:ℂ) ^ (-s) * cexp (π * I * a ^ 2) * cexp (2 * π * I * (x - a) ^ 2) * (cexp w - 1) := by
    rw [hfac]; ring
  rw [hdiff, norm_mul, norm_mul, norm_mul]
  have hsre : (-s).re = -(1 / 2 : ℝ) := by
    have es : s = (((1 / 2 : ℝ) : ℂ) + ((2 * π * a ^ 2 : ℝ) : ℂ) * I) := by
      rw [hs]; push_cast; ring
    rw [es, neg_re, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  have hn1 : ‖(a:ℂ) ^ (-s)‖ = a ^ (-(1 / 2 : ℝ)) := by
    rw [norm_cpow_eq_rpow_re_of_pos ha0, hsre]
  have hn2 : ‖cexp (π * I * a ^ 2)‖ = 1 := by
    have e : (π:ℂ) * I * (a:ℂ) ^ 2 = ((π * a ^ 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, norm_exp_ofReal_mul_I]
  rw [hn1, hn2, mul_one]
  -- the bound for w
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ρ / 2 + 2 * π / 3 * ρ ^ 3 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ρ ^ 2 / 4 + π / 2 * ρ ^ 4 := ⟨_, rfl⟩
  rw [← hP, ← hQ]
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hW : ‖w‖ ≤ P / a + 5 / 3 * Q / a ^ 2 := w_bound ha0 hζn hζ25 hL hw hP hQ
  have hE := cexp_sub_one_le w hW
  obtain ⟨hW32, hWexp⟩ := real_part ha0 ha hρ0 hz hP hQ
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = P / a + 5 / 3 * Q / a ^ 2 := ⟨_, rfl⟩
  rw [← hWdef] at hE hW32 hWexp ⊢
  have hW0 : 0 ≤ W := by rw [hWdef]; positivity
  have h32 : 0 ≤ 3 / 2 * P / a := by positivity
  have hsq : W ^ 2 ≤ 9 / 4 * (P ^ 2 / a ^ 2) := by
    have h := mul_self_le_mul_self hW0 hW32
    have e : 3 / 2 * P / a * (3 / 2 * P / a) = 9 / 4 * (P ^ 2 / a ^ 2) := by field_simp; ring
    rw [e] at h
    nlinarith
  have hexp : Real.exp W ≤ Real.exp (9 / 640) * Real.exp (π / 2 * ρ ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hWexp
  have hquad : W ^ 2 / 2 * Real.exp W
      ≤ 9 / 8 * (P ^ 2 / a ^ 2) * Real.exp (9 / 640) * Real.exp (π / 2 * ρ ^ 2) := by
    calc W ^ 2 / 2 * Real.exp W ≤ (9 / 4 * (P ^ 2 / a ^ 2)) / 2 * Real.exp W := by gcongr
      _ ≤ (9 / 4 * (P ^ 2 / a ^ 2)) / 2 * (Real.exp (9 / 640) * Real.exp (π / 2 * ρ ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 9 / 8 * (P ^ 2 / a ^ 2) * Real.exp (9 / 640) * Real.exp (π / 2 * ρ ^ 2) := by ring
  have hfin : ‖cexp w - 1‖
      ≤ W + 9 / 8 * (P ^ 2 / a ^ 2) * Real.exp (9 / 640) * Real.exp (π / 2 * ρ ^ 2) := by
    linarith
  exact mul_le_mul_of_nonneg_left hfin (by positivity)

/- Second order (added for SADDLE2). -/

lemma cexp_sub_one_sub_le (w : ℂ) {W : ℝ} (h : ‖w‖ ≤ W) :
    ‖cexp w - 1 - w‖ ≤ W ^ 2 / 2 * Real.exp W := by
  have h1 : ‖cexp w - (1 + w)‖ ≤ Real.exp ‖w‖ - (1 + ‖w‖) := by
    have h0 := norm_exp_sub_sum_le_exp_norm_sub_sum w 2
    simpa [Finset.sum_range_succ] using h0
  have hn : 0 ≤ ‖w‖ := norm_nonneg w
  have h3 := exp_sub_one_le hn
  have h4 : ‖w‖ ^ 2 / 2 * Real.exp ‖w‖ ≤ W ^ 2 / 2 * Real.exp W := by
    have h5 : ‖w‖ ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hn h 2
    have h6 : Real.exp ‖w‖ ≤ Real.exp W := Real.exp_le_exp.mpr h
    have h7 : ‖w‖ ^ 2 / 2 ≤ W ^ 2 / 2 := by linarith
    exact mul_le_mul h7 h6 (Real.exp_pos _).le (by positivity)
  have e : cexp w - 1 - w = cexp w - (1 + w) := by ring
  rw [e]
  linarith

lemma w_sub_bound {a ρ Q : ℝ} {ζ L w w₁ : ℂ} (ha0 : 0 < a) (hζn : ‖ζ‖ = ρ / a)
    (hζ25 : ‖ζ‖ ≤ 2 / 5) (hL : L = log (1 + ζ))
    (hw : w = -L / 2 - 2 * π * I * a ^ 2 * (L - ζ + ζ ^ 2 / 2))
    (hw₁ : w₁ = -ζ / 2 - 2 * π * I * a ^ 2 * (ζ ^ 3 / 3))
    (hQ : Q = ρ ^ 2 / 4 + π / 2 * ρ ^ 4) :
    ‖w - w₁‖ ≤ 5 / 3 * Q / a ^ 2 := by
  have hpi : 0 < π := Real.pi_pos
  have hζ1 : ‖ζ‖ < 1 := by linarith
  have hinv : (1 - ‖ζ‖)⁻¹ ≤ 5 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  have hLζ : ‖L - ζ‖ ≤ 5 / 6 * (ρ / a) ^ 2 := by
    have h := norm_log_one_add_sub_self_le hζ1
    rw [← hL] at h
    calc ‖L - ζ‖ ≤ ‖ζ‖ ^ 2 * (1 - ‖ζ‖)⁻¹ / 2 := h
      _ ≤ ‖ζ‖ ^ 2 * (5 / 3) / 2 := by gcongr
      _ = 5 / 6 * (ρ / a) ^ 2 := by rw [hζn]; ring
  have hL3 : ‖L - (ζ - ζ ^ 2 / 2 + ζ ^ 3 / 3)‖ ≤ 5 / 12 * (ρ / a) ^ 4 := by
    have h := norm_log_sub_logTaylor_le 3 hζ1
    have e : logTaylor (3 + 1) ζ = ζ - ζ ^ 2 / 2 + ζ ^ 3 / 3 := by
      simp [logTaylor, Finset.sum_range_succ]
      ring
    rw [e, ← hL] at h
    calc ‖L - (ζ - ζ ^ 2 / 2 + ζ ^ 3 / 3)‖ ≤ ‖ζ‖ ^ (3 + 1) * (1 - ‖ζ‖)⁻¹ / ((3:ℕ) + 1) := h
      _ ≤ ‖ζ‖ ^ (3 + 1) * (5 / 3) / ((3:ℕ) + 1) := by gcongr
      _ = 5 / 12 * (ρ / a) ^ 4 := by rw [hζn]; push_cast; ring
  have hdec : w - w₁ = -(L - ζ) / 2
      - 2 * π * I * a ^ 2 * (L - (ζ - ζ ^ 2 / 2 + ζ ^ 3 / 3)) := by
    rw [hw, hw₁]; ring
  have hcoef : ‖(2:ℂ) * π * I * (a:ℂ) ^ 2‖ = 2 * π * a ^ 2 := by
    have e : (2:ℂ) * π * I * (a:ℂ) ^ 2 = ((2 * π * a ^ 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have n1 : ‖-(L - ζ) / 2‖ ≤ 5 / 12 * (ρ / a) ^ 2 := by
    rw [norm_div, norm_neg, Complex.norm_ofNat]
    linarith
  have n3 : ‖2 * π * I * a ^ 2 * (L - (ζ - ζ ^ 2 / 2 + ζ ^ 3 / 3))‖
      ≤ 2 * π * a ^ 2 * (5 / 12 * (ρ / a) ^ 4) := by
    rw [norm_mul, hcoef]
    exact mul_le_mul_of_nonneg_left hL3 (by positivity)
  have h4 : ‖w - w₁‖ ≤ ‖-(L - ζ) / 2‖
      + ‖2 * π * I * a ^ 2 * (L - (ζ - ζ ^ 2 / 2 + ζ ^ 3 / 3))‖ := by
    rw [hdec]
    exact norm_sub_le _ _
  have h5 : 5 / 12 * (ρ / a) ^ 2 + 2 * π * a ^ 2 * (5 / 12 * (ρ / a) ^ 4)
      = 5 / 3 * Q / a ^ 2 := by
    rw [hQ]; field_simp; ring
  linarith

lemma near_bound2 (a c y : ℝ) (ha0 : 0 < a) (ha : 100 ≤ Real.pi * a ^ 2)
    (hz : ‖((c:ℂ) + (1 + Complex.I) * y - a)‖ ≤ 2 / 5 * a) :
    ‖((c:ℂ) + (1 + Complex.I) * y) ^ (-(1 / 2 + 2 * Real.pi * a ^ 2 * Complex.I))
          * Complex.exp (Real.pi * Complex.I * ((c:ℂ) + (1 + Complex.I) * y) ^ 2)
        - (a:ℂ) ^ (-(1 / 2 + 2 * Real.pi * a ^ 2 * Complex.I))
          * Complex.exp (Real.pi * Complex.I * a ^ 2)
          * Complex.exp (2 * Real.pi * Complex.I * ((c:ℂ) + (1 + Complex.I) * y - a) ^ 2)
          * (1 - ((c:ℂ) + (1 + Complex.I) * y - a) / (2 * a)
               - 2 * Real.pi * Complex.I * ((c:ℂ) + (1 + Complex.I) * y - a) ^ 3 / (3 * a))‖
      ≤ a ^ (-(1 / 2 : ℝ))
          * Real.exp (Real.pi * (c - a) ^ 2 - 4 * Real.pi * (y + (c - a) / 2) ^ 2)
          * (5 / 3 * (‖((c:ℂ) + (1 + Complex.I) * y - a)‖ ^ 2 / 4
                + Real.pi / 2 * ‖((c:ℂ) + (1 + Complex.I) * y - a)‖ ^ 4) / a ^ 2
            + 9 / 8 * ((‖((c:ℂ) + (1 + Complex.I) * y - a)‖ / 2
                + 2 * Real.pi / 3 * ‖((c:ℂ) + (1 + Complex.I) * y - a)‖ ^ 3) ^ 2 / a ^ 2)
              * Real.exp (9 / 640)
              * Real.exp (Real.pi / 2 * ‖((c:ℂ) + (1 + Complex.I) * y - a)‖ ^ 2)) := by
  have hpi : 0 < π := Real.pi_pos
  have hG : ‖cexp (2 * π * I * ((c:ℂ) + (1 + I) * y - a) ^ 2)‖
      = Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2) := by
    rw [norm_exp]
    congr 1
    simp [pow_two]
    ring
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = (c:ℂ) + (1 + I) * y := ⟨_, rfl⟩
  rw [← hx] at hz hG ⊢
  rw [← hG]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ‖x - a‖ := ⟨_, rfl⟩
  rw [← hρ] at hz ⊢
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact norm_nonneg _
  have hane : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha0.ne'
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = (x - a) / a := ⟨_, rfl⟩
  have hζn : ‖ζ‖ = ρ / a := by
    rw [hζ, norm_div, hρ, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hζ25 : ‖ζ‖ ≤ 2 / 5 := by rw [hζn, div_le_iff₀ ha0]; linarith
  have hζ1 : ‖ζ‖ < 1 := by linarith
  have hxa : x = a * (1 + ζ) := by rw [hζ]; field_simp; ring
  have h1ζ : 1 + ζ ≠ 0 := by
    intro h
    have e : ζ = -1 := by linear_combination h
    rw [e, norm_neg, norm_one] at hζ1
    linarith
  have hx0 : x ≠ 0 := by rw [hxa]; exact mul_ne_zero hane h1ζ
  obtain ⟨L, hL⟩ : ∃ L : ℂ, L = log (1 + ζ) := ⟨_, rfl⟩
  have hlogx : log x = (Real.log a : ℂ) + L := by
    rw [hxa, hL]; exact log_ofReal_mul ha0 h1ζ
  have hloga : log (a:ℂ) = (Real.log a : ℂ) := (ofReal_log ha0.le).symm
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = 1 / 2 + 2 * π * a ^ 2 * I := ⟨_, rfl⟩
  rw [← hs]
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = -L / 2 - 2 * π * I * a ^ 2 * (L - ζ + ζ ^ 2 / 2) := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : ℂ, w₁ = -ζ / 2 - 2 * π * I * a ^ 2 * (ζ ^ 3 / 3) := ⟨_, rfl⟩
  have hfac : x ^ (-s) * cexp (π * I * x ^ 2)
      = (a:ℂ) ^ (-s) * cexp (π * I * a ^ 2) * cexp (2 * π * I * (x - a) ^ 2) * cexp w := by
    rw [cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hane, hlogx, hloga, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hw, hs, hxa]
    ring
  have hmodel : (1 : ℂ) - (x - a) / (2 * a) - 2 * π * I * (x - a) ^ 3 / (3 * a) = 1 + w₁ := by
    rw [hw₁, hζ]
    field_simp
    ring
  have hdiff : x ^ (-s) * cexp (π * I * x ^ 2)
        - (a:ℂ) ^ (-s) * cexp (π * I * a ^ 2) * cexp (2 * π * I * (x - a) ^ 2)
          * (1 - (x - a) / (2 * a) - 2 * π * I * (x - a) ^ 3 / (3 * a))
      = (a:ℂ) ^ (-s) * cexp (π * I * a ^ 2) * cexp (2 * π * I * (x - a) ^ 2)
        * ((cexp w - 1 - w) + (w - w₁)) := by
    rw [hfac, hmodel]; ring
  rw [hdiff, norm_mul, norm_mul, norm_mul]
  have hsre : (-s).re = -(1 / 2 : ℝ) := by
    have es : s = (((1 / 2 : ℝ) : ℂ) + ((2 * π * a ^ 2 : ℝ) : ℂ) * I) := by
      rw [hs]; push_cast; ring
    rw [es, neg_re, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  have hn1 : ‖(a:ℂ) ^ (-s)‖ = a ^ (-(1 / 2 : ℝ)) := by
    rw [norm_cpow_eq_rpow_re_of_pos ha0, hsre]
  have hn2 : ‖cexp (π * I * a ^ 2)‖ = 1 := by
    have e : (π:ℂ) * I * (a:ℂ) ^ 2 = ((π * a ^ 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, norm_exp_ofReal_mul_I]
  rw [hn1, hn2, mul_one]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ρ / 2 + 2 * π / 3 * ρ ^ 3 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ρ ^ 2 / 4 + π / 2 * ρ ^ 4 := ⟨_, rfl⟩
  rw [← hP, ← hQ]
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hW : ‖w‖ ≤ P / a + 5 / 3 * Q / a ^ 2 := w_bound ha0 hζn hζ25 hL hw hP hQ
  have hE := cexp_sub_one_sub_le w hW
  have hS := w_sub_bound ha0 hζn hζ25 hL hw hw₁ hQ
  obtain ⟨hW32, hWexp⟩ := real_part ha0 ha hρ0 hz hP hQ
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = P / a + 5 / 3 * Q / a ^ 2 := ⟨_, rfl⟩
  rw [← hWdef] at hE hW32 hWexp
  have hW0 : 0 ≤ W := by rw [hWdef]; positivity
  have h32 : 0 ≤ 3 / 2 * P / a := by positivity
  have hsq : W ^ 2 ≤ 9 / 4 * (P ^ 2 / a ^ 2) := by
    have h := mul_self_le_mul_self hW0 hW32
    have e : 3 / 2 * P / a * (3 / 2 * P / a) = 9 / 4 * (P ^ 2 / a ^ 2) := by field_simp; ring
    rw [e] at h
    nlinarith
  have hexp : Real.exp W ≤ Real.exp (9 / 640) * Real.exp (π / 2 * ρ ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hWexp
  have hquad : W ^ 2 / 2 * Real.exp W
      ≤ 9 / 8 * (P ^ 2 / a ^ 2) * Real.exp (9 / 640) * Real.exp (π / 2 * ρ ^ 2) := by
    calc W ^ 2 / 2 * Real.exp W ≤ (9 / 4 * (P ^ 2 / a ^ 2)) / 2 * Real.exp W := by gcongr
      _ ≤ (9 / 4 * (P ^ 2 / a ^ 2)) / 2 * (Real.exp (9 / 640) * Real.exp (π / 2 * ρ ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 9 / 8 * (P ^ 2 / a ^ 2) * Real.exp (9 / 640) * Real.exp (π / 2 * ρ ^ 2) := by ring
  have hfin : ‖(cexp w - 1 - w) + (w - w₁)‖
      ≤ 5 / 3 * Q / a ^ 2
        + 9 / 8 * (P ^ 2 / a ^ 2) * Real.exp (9 / 640) * Real.exp (π / 2 * ρ ^ 2) := by
    have h := norm_add_le (cexp w - 1 - w) (w - w₁)
    linarith
  exact mul_le_mul_of_nonneg_left hfin (by positivity)

end NB

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace SD

/- ### Elementary real lemmas -/

lemma exp_sub_one_le {W : ℝ} (hW : 0 ≤ W) : Real.exp W - 1 ≤ W + W ^ 2 / 2 * Real.exp W := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ 2 / 2 - 1 + Real.exp (-x) * (1 + x)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := hx
      have hd : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - 1 + Real.exp (-x) * (1 + x))
          (x - x * Real.exp (-x)) x := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - 1) x x := by
          have := ((hasDerivAt_pow 2 x).div_const 2).sub_const 1
          simpa using this
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_neg x).exp
        have h3 : HasDerivAt (fun x : ℝ => (1 + x)) 1 x := by
          simpa using (hasDerivAt_id x).const_add 1
        have h4 := h1.add (h2.mul h3)
        have e : x + (-Real.exp (-x) * (1 + x) + Real.exp (-x) * 1) = x - x * Real.exp (-x) := by
          ring
        rw [e] at h4
        exact h4
      rw [hd.deriv]
      have h5 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
  have h0 := hmono self_mem_Ici hW hW
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_sub,
    neg_zero, Real.exp_zero, add_zero, mul_one, neg_add_cancel] at h0
  have he : Real.exp (-W) * Real.exp W = 1 := by rw [← Real.exp_add]; simp
  have h1 : (W ^ 2 / 2 - 1 + Real.exp (-W) * (1 + W)) * Real.exp W
      = W ^ 2 / 2 * Real.exp W - Real.exp W + (1 + W) := by
    have h2 : Real.exp (-W) * (1 + W) * Real.exp W = (1 + W) * (Real.exp (-W) * Real.exp W) := by
      ring
    rw [add_mul, h2, he]; ring
  have h3 := mul_nonneg h0 (Real.exp_pos W).le
  rw [h1] at h3
  linarith

lemma cexp_sub_one_le (w : ℂ) {W : ℝ} (h : ‖w‖ ≤ W) :
    ‖cexp w - 1‖ ≤ W + W ^ 2 / 2 * Real.exp W := by
  have h1 := norm_exp_sub_sum_le_exp_norm_sub_sum w 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at h1
  have hW : 0 ≤ W := (norm_nonneg w).trans h
  have h2 : Real.exp ‖w‖ ≤ Real.exp W := Real.exp_le_exp.mpr h
  have h3 := exp_sub_one_le hW
  linarith

/- ### Gaussian moments -/

lemma gauss_integrable {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  simpa [Real.rpow_natCast] using h

lemma gauss_rec {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∫ x : ℝ, x ^ (n + 2) * Real.exp (-b * x ^ 2)
      = ((n : ℝ) + 1) / (2 * b) * ∫ x : ℝ, x ^ n * Real.exp (-b * x ^ 2) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (n + 1) * Real.exp (-b * x ^ 2))
      (((n : ℝ) + 1) * (x ^ n * Real.exp (-b * x ^ 2))
        - 2 * b * (x ^ (n + 2) * Real.exp (-b * x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
      simpa using hasDerivAt_pow (n + 1) x
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-b * x ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
      have := ((hasDerivAt_pow 2 x).const_mul (-b)).exp
      simpa using this
    have h3 := h1.mul h2
    have e : ((n + 1 : ℕ) : ℝ) * x ^ n * Real.exp (-b * x ^ 2)
        + x ^ (n + 1) * (Real.exp (-b * x ^ 2) * (-b * (2 * x)))
        = ((n : ℝ) + 1) * (x ^ n * Real.exp (-b * x ^ 2))
          - 2 * b * (x ^ (n + 2) * Real.exp (-b * x ^ 2)) := by
      push_cast
      ring
    rw [e] at h3
    exact h3
  have hi1 : Integrable (fun x : ℝ => ((n : ℝ) + 1) * (x ^ n * Real.exp (-b * x ^ 2))) :=
    (gauss_integrable hb n).const_mul _
  have hi2 : Integrable (fun x : ℝ => 2 * b * (x ^ (n + 2) * Real.exp (-b * x ^ 2))) :=
    (gauss_integrable hb (n + 2)).const_mul _
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd (hi1.sub hi2)
    (gauss_integrable hb (n + 1))
  rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul] at h0
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

lemma gauss0 (b : ℝ) :
    ∫ x : ℝ, Real.exp (-b * x ^ 2) = √(π / b) := integral_gaussian b

lemma gauss2 {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = √(π / b) / (2 * b) := by
  have h := gauss_rec hb 0
  simp only [zero_add, pow_zero, one_mul, Nat.cast_zero] at h
  rw [h, gauss0 b]
  ring

lemma gauss4 {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) = 3 * √(π / b) / (4 * b ^ 2) := by
  have h := gauss_rec hb 2
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [h, gauss2 hb]
  field_simp
  ring

lemma gauss6 {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 6 * Real.exp (-b * x ^ 2) = 15 * √(π / b) / (8 * b ^ 3) := by
  have h := gauss_rec hb 4
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [h, gauss4 hb]
  field_simp
  ring

/- ### Geometry of the line `x = c + (1+i) y` -/

noncomputable def pt (c y : ℝ) : ℂ := (c : ℂ) + (1 + I) * y

lemma pt_re (c y : ℝ) : (pt c y).re = c + y := by simp [pt]

lemma pt_im (c y : ℝ) : (pt c y).im = y := by simp [pt]

lemma pt_ne_zero {c : ℝ} (hc : 0 < c) (y : ℝ) : pt c y ≠ 0 := by
  intro h
  have h1 := congrArg im h
  have h2 := congrArg re h
  rw [pt_im] at h1
  rw [pt_re] at h2
  simp at h1 h2
  linarith

lemma norm_one_add_I : ‖(1 + I : ℂ)‖ = √2 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp
  norm_num

lemma normSq_pt_sub (a c y : ℝ) :
    ‖pt c y - a‖ ^ 2 = 2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 := by
  rw [Complex.sq_norm, normSq_apply]
  simp [pt]
  ring

lemma normSq_pt (c y : ℝ) : ‖pt c y‖ ^ 2 = (c + y) ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, normSq_apply, pt_re, pt_im]
  ring

lemma norm_cexp_gauss (a c y : ℝ) :
    ‖cexp (2 * π * I * (pt c y - a) ^ 2)‖
      = Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2) := by
  rw [norm_exp]
  congr 1
  simp [pt, pow_two]
  ring

lemma norm_sin_ge_one (N : ℕ) (y : ℝ) :
    1 ≤ ‖Complex.sin (π * pt ((N : ℝ) + 1 / 2) y)‖ := by
  have hu : Real.sin (π * ((N : ℝ) + 1 / 2 + y)) ^ 2 = Real.cos (π * y) ^ 2 := by
    have e : π * ((N : ℝ) + 1 / 2 + y) = (π * y + π / 2) + N * π := by ring
    rw [e, Real.sin_add_nat_mul_pi, Real.sin_add_pi_div_two, mul_pow, ← pow_mul, mul_comm N 2,
      pow_mul]
    simp
  have hs : Real.sin (π * y) ^ 2 ≤ Real.sinh (π * y) ^ 2 := by
    apply sq_le_sq.mpr
    refine Real.abs_sin_le_abs.trans ?_
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have e1 : (π : ℂ) * pt ((N : ℝ) + 1 / 2) y
      = ((π * ((N : ℝ) + 1 / 2 + y) : ℝ) : ℂ) + ((π * y : ℝ) : ℂ) * I := by
    simp only [pt]
    push_cast
    ring
  have e2 : Complex.sin (((π * ((N : ℝ) + 1 / 2 + y) : ℝ) : ℂ) + ((π * y : ℝ) : ℂ) * I)
      = ((Real.sin (π * ((N : ℝ) + 1 / 2 + y)) * Real.cosh (π * y) : ℝ) : ℂ)
        + ((Real.cos (π * ((N : ℝ) + 1 / 2 + y)) * Real.sinh (π * y) : ℝ) : ℂ) * I := by
    rw [Complex.sin_add_mul_I]
    push_cast
    ring
  rw [e1, e2, ← one_le_sq_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_add_mul_I]
  have hc := Real.cosh_sq (π * y)
  have hsc := Real.sin_sq_add_cos_sq (π * y)
  have hsc2 := Real.sin_sq_add_cos_sq (π * ((N : ℝ) + 1 / 2 + y))
  nlinarith [sq_nonneg (Real.sinh (π * y)), sq_nonneg (Real.cos (π * ((N : ℝ) + 1 / 2 + y)))]

/- ### The argument along the line -/

lemma arg_pt_le_neg {c y : ℝ} (hc : 0 < c) (hy : y ≤ -c) : arg (pt c y) ≤ -(π / 2) := by
  by_contra h
  rw [not_le] at h
  have him : (pt c y).im < 0 := by rw [pt_im]; linarith
  have hre : (pt c y).re ≤ 0 := by rw [pt_re]; linarith
  have h1 : arg (pt c y) < 0 := arg_neg_iff.mpr him
  have h2 : 0 < Real.cos (arg (pt c y)) :=
    Real.cos_pos_of_mem_Ioo ⟨h, by linarith [Real.pi_pos]⟩
  rw [cos_arg (pt_ne_zero hc y)] at h2
  have h3 : (pt c y).re / ‖pt c y‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hre (norm_nonneg _)
  linarith

lemma arg_pt_le {c y : ℝ} (hc : 0 < c) (hy : -(π / 2) * c ≤ y) : arg (pt c y) ≤ y / c := by
  by_cases hre : 0 < c + y
  · have hx : 0 < (pt c y).re := by rw [pt_re]; exact hre
    have h1 : |arg (pt c y)| < π / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
    rw [abs_lt] at h1
    have h2 := Real.arctan_tan h1.1 h1.2
    rw [tan_arg, pt_re, pt_im] at h2
    rw [← h2]
    by_cases hy0 : 0 ≤ y
    · have hu : 0 ≤ y / (c + y) := div_nonneg hy0 hre.le
      have h3 : Real.arctan (y / (c + y)) ≤ y / (c + y) := by
        have h4 := Real.le_tan (Real.arctan_nonneg.mpr hu) (Real.arctan_lt_pi_div_two _)
        rwa [Real.tan_arctan] at h4
      have h5 : y / (c + y) ≤ y / c := div_le_div_of_nonneg_left hy0 hc (by linarith)
      linarith
    · rw [not_le] at hy0
      have hu : 0 < (-y) / (c + y) := div_pos (by linarith) hre
      have e : y / (c + y) = -((-y) / (c + y)) := by ring
      rw [e, Real.arctan_neg]
      have h3 := (Real.sin_lt (Real.arctan_pos.mpr hu)).le
      rw [Real.sin_arctan] at h3
      have h4 : Real.sqrt (1 + ((-y) / (c + y)) ^ 2) ≤ 1 + (-y) / (c + y) := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [hu]
      have h5 : (-y) / (c + y) / (1 + (-y) / (c + y))
          ≤ (-y) / (c + y) / Real.sqrt (1 + ((-y) / (c + y)) ^ 2) :=
        div_le_div_of_nonneg_left hu.le (by positivity) h4
      have hne : c + y ≠ 0 := hre.ne'
      have h6 : (-y) / (c + y) / (1 + (-y) / (c + y)) = -y / c := by
        have e2 : 1 + (-y) / (c + y) = c / (c + y) := by
          rw [eq_div_iff hne, add_mul, one_mul, div_mul_cancel₀ _ hne]
          ring
        rw [e2, div_div_div_cancel_right₀ hne]
      rw [h6] at h5
      have h7 : -y / c = -(y / c) := by ring
      linarith
  · rw [not_lt] at hre
    have h := arg_pt_le_neg hc (by linarith : y ≤ -c)
    have h2 : -(π / 2) ≤ y / c := by
      rw [le_div_iff₀ hc]
      linarith
    linarith

lemma E_bound1 {a c y : ℝ} (hc : 0 < c) (hy : -(π / 2) * c ≤ y) :
    2 * π * a ^ 2 * arg (pt c y) - 2 * π * y * (c + y)
      ≤ -2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y := by
  have h1 := arg_pt_le hc hy
  have h2 : 2 * π * a ^ 2 * arg (pt c y) ≤ 2 * π * a ^ 2 * (y / c) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 * π * a ^ 2 * (y / c) - 2 * π * y * (c + y)
      = -2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y := by
    field_simp
    ring
  linarith

lemma E_bound2 {a c y : ℝ} (hc : 0 < c) (hy : y < -(π / 2) * c) :
    2 * π * a ^ 2 * arg (pt c y) - 2 * π * y * (c + y)
      ≤ -(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2 := by
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hyc : y ≤ -c := by nlinarith
  have h1 := arg_pt_le_neg hc hyc
  have h2 : 2 * π * a ^ 2 * arg (pt c y) ≤ 2 * π * a ^ 2 * (-(π / 2)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : y ^ 2 / 3 ≤ y * (c + y) := by nlinarith
  have h4 : 2 * π * (y ^ 2 / 3) ≤ 2 * π * (y * (c + y)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

lemma norm_main_term {c : ℝ} (hc : 0 < c) (a y : ℝ) :
    ‖(pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)‖
      = ‖pt c y‖ ^ (-(1 / 2 : ℝ))
        * Real.exp (2 * π * a ^ 2 * arg (pt c y) - 2 * π * y * (c + y)) := by
  rw [norm_mul, norm_cpow_of_ne_zero (pt_ne_zero hc y), norm_exp]
  have es : (1 / 2 + 2 * (π : ℂ) * (a : ℂ) ^ 2 * I)
      = (((1 / 2 : ℝ) : ℂ) + ((2 * π * a ^ 2 : ℝ) : ℂ) * I) := by
    push_cast
    ring
  have e1 : (-(1 / 2 + 2 * (π : ℂ) * (a : ℂ) ^ 2 * I)).re = -(1 / 2 : ℝ) := by
    rw [es, neg_re, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  have e2 : (-(1 / 2 + 2 * (π : ℂ) * (a : ℂ) ^ 2 * I)).im = -(2 * π * a ^ 2) := by
    rw [es, neg_im, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
  have e3 : ((π : ℂ) * I * (pt c y) ^ 2).re = -(2 * π * y * (c + y)) := by
    simp [pt, pow_two]
    ring
  rw [e1, e2, e3, div_mul_eq_mul_div, mul_div_assoc, ← Real.exp_sub]
  congr 2
  ring

/- ### Far from the saddle: the two terms separately -/

lemma rpow_neg_half_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ 2 * q) :
    q ^ (-(1 / 2 : ℝ)) ≤ √2 * p ^ (-(1 / 2 : ℝ)) := by
  have hq : 0 < q := by linarith
  have h1 : q ^ (-(1 / 2 : ℝ)) ≤ (p / 2) ^ (-(1 / 2 : ℝ)) :=
    Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      (by simp; linarith : p / 2 ∈ Ioi (0 : ℝ)) (by simpa using hq : q ∈ Ioi (0 : ℝ))
      (by linarith)
  have h2 : (p / 2) ^ (-(1 / 2 : ℝ)) = p ^ (-(1 / 2 : ℝ)) * (2 : ℝ)⁻¹ ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, Real.mul_rpow hp.le (by norm_num)]
  have h3 : (2 : ℝ)⁻¹ ^ (-(1 / 2 : ℝ)) = √2 := by
    rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv, Real.sqrt_eq_rpow]
  rw [h2, h3] at h1
  linarith

lemma far_bound {a c y : ℝ} (ha : 2 ≤ a) (hc : a - 1 / 2 ≤ c) :
    ‖(pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)
        - (a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
          * cexp (2 * π * I * (pt c y - a) ^ 2)‖
      ≤ a ^ (-(1 / 2 : ℝ)) *
        (√2 * (Real.exp (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y)
                + Real.exp (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2))
          + Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2)) := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have hApos : 0 < a ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ha0 _
  -- second term
  have hB : ‖(a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
          * cexp (2 * π * I * (pt c y - a) ^ 2)‖
      = a ^ (-(1 / 2 : ℝ)) * Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2) := by
    rw [norm_mul, norm_mul, norm_cexp_gauss, Complex.norm_cpow_eq_rpow_re_of_pos ha0]
    have e1 : (-(1 / 2 + 2 * (π : ℂ) * (a : ℂ) ^ 2 * I)).re = -(1 / 2 : ℝ) := by
      have es : (1 / 2 + 2 * (π : ℂ) * (a : ℂ) ^ 2 * I)
          = (((1 / 2 : ℝ) : ℂ) + ((2 * π * a ^ 2 : ℝ) : ℂ) * I) := by
        push_cast
        ring
      rw [es, neg_re, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    have e2 : ‖cexp ((π : ℂ) * I * (a : ℂ) ^ 2)‖ = 1 := by
      have e3 : (π : ℂ) * I * (a : ℂ) ^ 2 = ((π * a ^ 2 : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [e3, norm_exp_ofReal_mul_I]
    rw [e1, e2, mul_one]
  -- first term
  have hx2 : a ^ 2 ≤ 4 * ‖pt c y‖ ^ 2 := by
    rw [normSq_pt]
    nlinarith [sq_nonneg (c + 2 * y)]
  have hx : a ≤ 2 * ‖pt c y‖ := by
    have h0 : 0 ≤ 2 * ‖pt c y‖ := by positivity
    nlinarith [norm_nonneg (pt c y)]
  have hpow := rpow_neg_half_le ha0 hx
  have hE : Real.exp (2 * π * a ^ 2 * arg (pt c y) - 2 * π * y * (c + y))
      ≤ Real.exp (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y)
        + Real.exp (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2) := by
    by_cases hy : -(π / 2) * c ≤ y
    · have h1 := Real.exp_le_exp.mpr (E_bound1 (a := a) hc0 hy)
      have h2 := Real.exp_pos (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2)
      linarith
    · rw [not_le] at hy
      have h1 := Real.exp_le_exp.mpr (E_bound2 (a := a) hc0 hy)
      have h2 := Real.exp_pos (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y)
      linarith
  have hAterm : ‖(pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)‖
      ≤ a ^ (-(1 / 2 : ℝ)) * (√2 *
        (Real.exp (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y)
          + Real.exp (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2))) := by
    rw [norm_main_term hc0]
    have h3 : 0 ≤ Real.exp (2 * π * a ^ 2 * arg (pt c y) - 2 * π * y * (c + y)) :=
      (Real.exp_pos _).le
    calc ‖pt c y‖ ^ (-(1 / 2 : ℝ))
          * Real.exp (2 * π * a ^ 2 * arg (pt c y) - 2 * π * y * (c + y))
        ≤ (√2 * a ^ (-(1 / 2 : ℝ)))
          * (Real.exp (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y)
            + Real.exp (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2)) :=
          mul_le_mul hpow hE h3 (by positivity)
      _ = _ := by ring
  refine (norm_sub_le _ _).trans ?_
  rw [hB]
  linarith

/- ### The near majorant and its integral -/

noncomputable def Pt (R : ℝ) : ℝ := (R + 81 / 400) * (5 / 9) + 2 * π / 3 * R * (R + 1 / 4)

noncomputable def Qf (R : ℝ) : ℝ := R / 4 + π / 2 * R ^ 2

noncomputable def P2f (R : ℝ) : ℝ := R / 4 + 2 * π / 3 * R ^ 2 + 4 * π ^ 2 / 9 * R ^ 3

noncomputable def Gn (η : ℝ) : ℝ :=
  √2 / 2 * Real.exp (π / 4) *
    (Real.exp (-(4 * π) * η ^ 2) * Pt (2 * η ^ 2 + 1 / 8)
      + 5 / 3 * (√π / 10) * (Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8))
      + 9 / 8 * (√π / 10) * Real.exp (9 / 640) * Real.exp (π / 16)
          * (Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8)))

lemma gauss_poly {b : ℝ} (hb : 0 < b) (c0 c1 c2 c3 : ℝ) :
    Integrable (fun x : ℝ => (c0 + c1 * x ^ 2 + c2 * x ^ 4 + c3 * x ^ 6) * Real.exp (-b * x ^ 2))
    ∧ ∫ x : ℝ, (c0 + c1 * x ^ 2 + c2 * x ^ 4 + c3 * x ^ 6) * Real.exp (-b * x ^ 2)
      = √(π / b) * (c0 + c1 / (2 * b) + 3 * c2 / (4 * b ^ 2) + 15 * c3 / (8 * b ^ 3)) := by
  have i0 : Integrable (fun x : ℝ => c0 * Real.exp (-b * x ^ 2)) := by
    have h := (gauss_integrable hb 0).const_mul c0
    simpa using h
  have i2 := (gauss_integrable hb 2).const_mul c1
  have i4 := (gauss_integrable hb 4).const_mul c2
  have i6 := (gauss_integrable hb 6).const_mul c3
  have e : (fun x : ℝ => (c0 + c1 * x ^ 2 + c2 * x ^ 4 + c3 * x ^ 6) * Real.exp (-b * x ^ 2))
      = fun x : ℝ => c0 * Real.exp (-b * x ^ 2) + c1 * (x ^ 2 * Real.exp (-b * x ^ 2))
          + c2 * (x ^ 4 * Real.exp (-b * x ^ 2)) + c3 * (x ^ 6 * Real.exp (-b * x ^ 2)) := by
    funext x
    ring
  rw [e]
  have i02 : Integrable (fun x : ℝ => c0 * Real.exp (-b * x ^ 2)
      + c1 * (x ^ 2 * Real.exp (-b * x ^ 2))) := i0.add i2
  have i024 : Integrable (fun x : ℝ => c0 * Real.exp (-b * x ^ 2)
      + c1 * (x ^ 2 * Real.exp (-b * x ^ 2)) + c2 * (x ^ 4 * Real.exp (-b * x ^ 2))) :=
    i02.add i4
  refine ⟨i024.add i6, ?_⟩
  rw [integral_add i024 i6, integral_add i02 i4, integral_add i0 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    gauss0, gauss2 hb, gauss4 hb, gauss6 hb]
  ring

lemma sqrt_quarter : √(π / (4 * π)) = 1 / 2 := by
  have h : π / (4 * π) = (1 / 2 : ℝ) ^ 2 := by
    field_simp
    norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma sqrt_third : √(π / (3 * π)) = √(1 / 3) := by
  congr 1
  field_simp

lemma inv_pi_le : 1 / π ≤ 31832 / 100000 := by
  rw [div_le_iff₀ Real.pi_pos]
  have := Real.pi_gt_d4
  linarith

lemma int_Pt :
    Integrable (fun η : ℝ => Real.exp (-(4 * π) * η ^ 2) * Pt (2 * η ^ 2 + 1 / 8))
    ∧ ∫ η : ℝ, Real.exp (-(4 * π) * η ^ 2) * Pt (2 * η ^ 2 + 1 / 8) ≤ 2238 / 10000 := by
  have hb : 0 < 4 * π := by positivity
  obtain ⟨hi, hv⟩ := gauss_poly hb (131 / 720 + π / 32) (10 / 9 + 2 * π / 3) (8 * π / 3) 0
  have e : (fun η : ℝ => Real.exp (-(4 * π) * η ^ 2) * Pt (2 * η ^ 2 + 1 / 8))
      = fun x : ℝ => ((131 / 720 + π / 32) + (10 / 9 + 2 * π / 3) * x ^ 2 + (8 * π / 3) * x ^ 4
          + 0 * x ^ 6) * Real.exp (-(4 * π) * x ^ 2) := by
    funext x
    unfold Pt
    ring
  rw [e]
  refine ⟨hi, ?_⟩
  rw [hv, sqrt_quarter]
  have hpi := Real.pi_lt_d4
  have hpos := Real.pi_pos
  have hinv := inv_pi_le
  have e2 : 1 / 2 * (131 / 720 + π / 32 + (10 / 9 + 2 * π / 3) / (2 * (4 * π))
      + 3 * (8 * π / 3) / (4 * (4 * π) ^ 2) + 15 * 0 / (8 * (4 * π) ^ 3))
      = 1 / 2 * (131 / 720 + π / 32 + 5 / 36 * (1 / π) + 1 / 12 + 1 / 8 * (1 / π)) := by
    field_simp
    ring
  rw [e2]
  linarith

lemma int_Qf :
    Integrable (fun η : ℝ => Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8))
    ∧ ∫ η : ℝ, Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8) ≤ 684 / 10000 := by
  have hb : 0 < 4 * π := by positivity
  obtain ⟨hi, hv⟩ := gauss_poly hb (1 / 32 + π / 128) (1 / 2 + π / 4) (2 * π) 0
  have e : (fun η : ℝ => Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8))
      = fun x : ℝ => ((1 / 32 + π / 128) + (1 / 2 + π / 4) * x ^ 2 + (2 * π) * x ^ 4
          + 0 * x ^ 6) * Real.exp (-(4 * π) * x ^ 2) := by
    funext x
    unfold Qf
    ring
  rw [e]
  refine ⟨hi, ?_⟩
  rw [hv, sqrt_quarter]
  have hpi := Real.pi_lt_d4
  have hpos := Real.pi_pos
  have hinv := inv_pi_le
  have e2 : 1 / 2 * (1 / 32 + π / 128 + (1 / 2 + π / 4) / (2 * (4 * π))
      + 3 * (2 * π) / (4 * (4 * π) ^ 2) + 15 * 0 / (8 * (4 * π) ^ 3))
      = 1 / 2 * (1 / 32 + π / 128 + 1 / 16 * (1 / π) + 1 / 32 + 3 / 32 * (1 / π)) := by
    field_simp
    ring
  rw [e2]
  linarith

lemma int_P2f :
    Integrable (fun η : ℝ => Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8))
    ∧ ∫ η : ℝ, Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8) ≤ 2203 / 10000 := by
  have hb : 0 < 3 * π := by positivity
  obtain ⟨hi, hv⟩ := gauss_poly hb (1 / 32 + π / 96 + π ^ 2 / 1152) (1 / 2 + π / 3 + π ^ 2 / 24)
    (8 * π / 3 + 2 * π ^ 2 / 3) (32 * π ^ 2 / 9)
  have e : (fun η : ℝ => Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8))
      = fun x : ℝ => ((1 / 32 + π / 96 + π ^ 2 / 1152) + (1 / 2 + π / 3 + π ^ 2 / 24) * x ^ 2
          + (8 * π / 3 + 2 * π ^ 2 / 3) * x ^ 4 + (32 * π ^ 2 / 9) * x ^ 6)
          * Real.exp (-(3 * π) * x ^ 2) := by
    funext x
    unfold P2f
    ring
  rw [e]
  refine ⟨hi, ?_⟩
  rw [hv, sqrt_third]
  have hpi := Real.pi_lt_d4
  have hpos := Real.pi_pos
  have hinv := inv_pi_le
  have hpi2 : π ^ 2 ≤ 986966 / 100000 := by nlinarith
  have hs : √(1 / 3 : ℝ) ≤ 57736 / 100000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have e2 : (1 / 32 + π / 96 + π ^ 2 / 1152) + (1 / 2 + π / 3 + π ^ 2 / 24) / (2 * (3 * π))
      + 3 * (8 * π / 3 + 2 * π ^ 2 / 3) / (4 * (3 * π) ^ 2)
      + 15 * (32 * π ^ 2 / 9) / (8 * (3 * π) ^ 3)
      = 1 / 32 + π / 96 + π ^ 2 / 1152 + 1 / 12 * (1 / π) + 1 / 18 + π / 144
        + 2 / 9 * (1 / π) + 1 / 18 + 20 / 81 * (1 / π) := by
    field_simp
    ring
  rw [e2]
  have h1 : 1 / 32 + π / 96 + π ^ 2 / 1152 + 1 / 12 * (1 / π) + 1 / 18 + π / 144
        + 2 / 9 * (1 / π) + 1 / 18 + 20 / 81 * (1 / π) ≤ 38134 / 100000 := by linarith
  have h0 : 0 ≤ 1 / 32 + π / 96 + π ^ 2 / 1152 + 1 / 12 * (1 / π) + 1 / 18 + π / 144
        + 2 / 9 * (1 / π) + 1 / 18 + 20 / 81 * (1 / π) := by positivity
  calc √(1 / 3 : ℝ) * (1 / 32 + π / 96 + π ^ 2 / 1152 + 1 / 12 * (1 / π) + 1 / 18 + π / 144
        + 2 / 9 * (1 / π) + 1 / 18 + 20 / 81 * (1 / π))
      ≤ 57736 / 100000 * (38134 / 100000) := mul_le_mul hs h1 h0 (by norm_num)
    _ ≤ 2203 / 10000 := by norm_num

/- ### Numerical constants -/

lemma sqrt2_le : √(2 : ℝ) ≤ 141422 / 100000 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

lemma sqrtpi_le : √π ≤ 177246 / 100000 := by
  rw [Real.sqrt_le_left (by norm_num)]
  have := Real.pi_lt_d4
  norm_num
  linarith

lemma exp_mul_one_sub_le (x : ℝ) : Real.exp x * (1 - x) ≤ 1 := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  rw [h2] at h3
  linarith

lemma exp_pi4_le : Real.exp (π / 4) ≤ 21965 / 10000 := by
  have hpi := Real.pi_lt_d4
  have hu : (2146 : ℝ) / 10000 ≤ 1 - π / 4 := by linarith
  have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - π / 4)
  have hq : (123762 : ℝ) / 100000 ≤ 1 + (1 - π / 4) + (1 - π / 4) ^ 2 / 2 := by nlinarith
  have h2 : Real.exp (π / 4) * Real.exp (1 - π / 4) = Real.exp 1 := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 := Real.exp_one_lt_d9
  have h4 : Real.exp (π / 4) * (123762 / 100000) ≤ Real.exp (π / 4) * Real.exp (1 - π / 4) :=
    mul_le_mul_of_nonneg_left (hq.trans h1) (Real.exp_pos _).le
  rw [h2] at h4
  norm_num at h3
  linarith

lemma exp_9_640_le : Real.exp (9 / 640) ≤ 10143 / 10000 := by
  have h := exp_mul_one_sub_le (9 / 640)
  norm_num at h
  linarith

lemma exp_pi16_le : Real.exp (π / 16) ≤ 123 / 100 := by
  have hpi := Real.pi_lt_d4
  have h := exp_mul_one_sub_le (π / 32)
  have hpos := Real.exp_pos (π / 32)
  have h1 : Real.exp (π / 32) ≤ 11089 / 10000 := by nlinarith
  have h2 : Real.exp (π / 16) = Real.exp (π / 32) * Real.exp (π / 32) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2]
  nlinarith

lemma exp_neg7_le : Real.exp (-7) ≤ 1 / 1000 := by
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : (1000 : ℝ) ≤ Real.exp 7 := by
    rw [h2]
    have h4 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
      norm_num at h1
      linarith
    calc (1000 : ℝ) ≤ (27 / 10) ^ 7 := by norm_num
      _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) h4 7
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h3

lemma int_Gn : Integrable Gn ∧ ∫ η : ℝ, Gn η ≤ 465 / 1000 := by
  obtain ⟨i1, b1⟩ := int_Pt
  obtain ⟨i2, b2⟩ := int_Qf
  obtain ⟨i3, b3⟩ := int_P2f
  have j2 : Integrable (fun η : ℝ => 5 / 3 * (√π / 10)
      * (Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8))) := i2.const_mul _
  have j3 : Integrable (fun η : ℝ => 9 / 8 * (√π / 10) * Real.exp (9 / 640) * Real.exp (π / 16)
      * (Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8))) := i3.const_mul _
  have j12 : Integrable (fun η : ℝ => Real.exp (-(4 * π) * η ^ 2) * Pt (2 * η ^ 2 + 1 / 8)
      + 5 / 3 * (√π / 10) * (Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8))) :=
    i1.add j2
  have j123 : Integrable (fun η : ℝ => Real.exp (-(4 * π) * η ^ 2) * Pt (2 * η ^ 2 + 1 / 8)
      + 5 / 3 * (√π / 10) * (Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8))
      + 9 / 8 * (√π / 10) * Real.exp (9 / 640) * Real.exp (π / 16)
          * (Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8))) := j12.add j3
  have hG : Gn = fun η : ℝ => √2 / 2 * Real.exp (π / 4) *
      (Real.exp (-(4 * π) * η ^ 2) * Pt (2 * η ^ 2 + 1 / 8)
      + 5 / 3 * (√π / 10) * (Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8))
      + 9 / 8 * (√π / 10) * Real.exp (9 / 640) * Real.exp (π / 16)
          * (Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8))) := by
    funext η
    rfl
  rw [hG]
  refine ⟨j123.const_mul _, ?_⟩
  rw [integral_const_mul, integral_add j12 j3, integral_add i1 j2, integral_const_mul,
    integral_const_mul]
  have h2 := sqrt2_le
  have hp := sqrtpi_le
  have he4 := exp_pi4_le
  have he1 := exp_9_640_le
  have he16 := exp_pi16_le
  have n1 : 0 ≤ ∫ η : ℝ, Real.exp (-(4 * π) * η ^ 2) * Pt (2 * η ^ 2 + 1 / 8) := by
    apply integral_nonneg
    intro η
    unfold Pt
    positivity
  have n2 : 0 ≤ ∫ η : ℝ, Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8) := by
    apply integral_nonneg
    intro η
    unfold Qf
    positivity
  have n3 : 0 ≤ ∫ η : ℝ, Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8) := by
    apply integral_nonneg
    intro η
    unfold P2f
    positivity
  calc √2 / 2 * Real.exp (π / 4) *
        ((∫ η : ℝ, Real.exp (-(4 * π) * η ^ 2) * Pt (2 * η ^ 2 + 1 / 8))
          + 5 / 3 * (√π / 10) * (∫ η : ℝ, Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8))
          + 9 / 8 * (√π / 10) * Real.exp (9 / 640) * Real.exp (π / 16)
            * ∫ η : ℝ, Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8))
      ≤ (141422 / 100000) / 2 * (21965 / 10000) *
        (2238 / 10000 + 5 / 3 * ((177246 / 100000) / 10) * (684 / 10000)
          + 9 / 8 * ((177246 / 100000) / 10) * (10143 / 10000) * (123 / 100) * (2203 / 10000)) := by
        gcongr
    _ ≤ 465 / 1000 := by norm_num

/- ### The far majorant and its integral -/

noncomputable def Gf (a c y : ℝ) : ℝ :=
  Real.exp (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y)
      * Real.exp (3 * π / 4 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2))
    + Real.exp (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2)
    + √2 / 2 * Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2)
      * Real.exp (π * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2))

lemma a_mul_exp_le (a : ℝ) : a * Real.exp (-(π / 100 * a ^ 2)) ≤ 3 := by
  have hpi := Real.pi_gt_three
  have h1 := Real.add_one_le_exp (π / 100 * a ^ 2)
  have h2 : Real.exp (π / 100 * a ^ 2) * Real.exp (-(π / 100 * a ^ 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : a ≤ 3 * Real.exp (π / 100 * a ^ 2) := by
    nlinarith [sq_nonneg (a - 50 / 9), sq_nonneg a]
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(π / 100 * a ^ 2))).le
  rw [mul_assoc, h2] at h4
  linarith

lemma int_Gf {a c : ℝ} (ha : 100 ≤ π * a ^ 2) (ha0 : 0 < a) (hc : 5 ≤ c)
    (hδ : |c - a| ≤ 1 / 2) :
    Integrable (Gf a c) ∧ a * ∫ y : ℝ, Gf a c y ≤ 1 / 100 := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hpos := Real.pi_pos
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 3 / 2 * (c - a) - 2 * ((c ^ 2 - a ^ 2) / c) := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ,
      K1 = π / 2 * κ ^ 2 + 3 * π / 4 * (c - a) ^ 2 - 3 * π / 25 * a ^ 2 := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ K3 : ℝ, K3 = 3 * π / 2 * (c - a) ^ 2 - 4 * π / 25 * a ^ 2 := ⟨_, rfl⟩
  have hG : Gf a c = fun y : ℝ =>
      Real.exp K1 * Real.exp (-(π / 2) * (y - κ) ^ 2)
      + Real.exp (-(π ^ 2 * a ^ 2)) * Real.exp (-(2 * π / 3) * y ^ 2)
      + √2 / 2 * Real.exp K3 * Real.exp (-(2 * π) * (y + (c - a) / 2) ^ 2) := by
    funext y
    have g1 : Real.exp (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y)
        * Real.exp (3 * π / 4 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2))
        = Real.exp K1 * Real.exp (-(π / 2) * (y - κ) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hK1, hκ]
      ring
    have g2 : Real.exp (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2)
        = Real.exp (-(π ^ 2 * a ^ 2)) * Real.exp (-(2 * π / 3) * y ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have g3 : √2 / 2 * Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2)
        * Real.exp (π * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2))
        = √2 / 2 * Real.exp K3 * Real.exp (-(2 * π) * (y + (c - a) / 2) ^ 2) := by
      rw [mul_assoc (√2 / 2), mul_assoc (√2 / 2), ← Real.exp_add, ← Real.exp_add]
      congr 2
      rw [hK3]
      ring
    unfold Gf
    rw [g1, g2, g3]
  have hb1 : 0 < π / 2 := by positivity
  have hb2 : 0 < 2 * π / 3 := by positivity
  have hb3 : 0 < 2 * π := by positivity
  have i1 : Integrable (fun y : ℝ => Real.exp K1 * Real.exp (-(π / 2) * (y - κ) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hb1).comp_sub_right κ).const_mul _
  have i2 : Integrable (fun y : ℝ =>
      Real.exp (-(π ^ 2 * a ^ 2)) * Real.exp (-(2 * π / 3) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq hb2).const_mul _
  have i3 : Integrable (fun y : ℝ =>
      √2 / 2 * Real.exp K3 * Real.exp (-(2 * π) * (y + (c - a) / 2) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hb3).comp_add_right ((c - a) / 2)).const_mul _
  have i12 : Integrable (fun y : ℝ => Real.exp K1 * Real.exp (-(π / 2) * (y - κ) ^ 2)
      + Real.exp (-(π ^ 2 * a ^ 2)) * Real.exp (-(2 * π / 3) * y ^ 2)) := i1.add i2
  rw [hG]
  refine ⟨i12.add i3, ?_⟩
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul]
  have v1 : ∫ y : ℝ, Real.exp (-(π / 2) * (y - κ) ^ 2) = √2 := by
    rw [integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(π / 2) * y ^ 2)) κ, gauss0]
    congr 1
    field_simp
  have v2 : ∫ y : ℝ, Real.exp (-(2 * π / 3) * y ^ 2) = √(3 / 2) := by
    rw [gauss0]
    congr 1
    field_simp
  have v3 : ∫ y : ℝ, Real.exp (-(2 * π) * (y + (c - a) / 2) ^ 2) = √(1 / 2) := by
    rw [integral_add_right_eq_self (fun y : ℝ => Real.exp (-(2 * π) * y ^ 2)) ((c - a) / 2),
      gauss0]
    congr 1
    field_simp
  rw [v1, v2, v3]
  -- size of the exponents
  obtain ⟨hδ1, hδ2⟩ := abs_le.mp hδ
  have hδsq : (c - a) ^ 2 ≤ 1 / 4 := by nlinarith
  have hκ2 : κ = -(5 / 2) * (c - a) + 2 * ((c - a) ^ 2 / c) := by
    rw [hκ]
    field_simp
    ring
  have hq : 0 ≤ (c - a) ^ 2 / c := by positivity
  have hq2 : (c - a) ^ 2 / c ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hκabs : κ ^ 2 ≤ 18225 / 10000 := by
    have h1 : -(135 / 100) ≤ κ := by rw [hκ2]; linarith
    have h2 : κ ≤ 135 / 100 := by rw [hκ2]; linarith
    nlinarith
  have hk : π / 2 * κ ^ 2 ≤ π / 2 * (18225 / 10000) :=
    mul_le_mul_of_nonneg_left hκabs (by positivity)
  have hd : 3 * π / 4 * (c - a) ^ 2 ≤ 3 * π / 4 * (1 / 4) :=
    mul_le_mul_of_nonneg_left hδsq (by positivity)
  have hd3 : 3 * π / 2 * (c - a) ^ 2 ≤ 3 * π / 2 * (1 / 4) :=
    mul_le_mul_of_nonneg_left hδsq (by positivity)
  have hE1 : K1 ≤ -7 + -(π / 100 * a ^ 2) := by
    rw [hK1]
    linarith
  have hE2 : -(π ^ 2 * a ^ 2) ≤ -7 + -(π / 100 * a ^ 2) := by
    have h1 : 3 * (π * a ^ 2) ≤ π * (π * a ^ 2) :=
      mul_le_mul_of_nonneg_right hpi.le (by positivity)
    have h2 : π ^ 2 * a ^ 2 = π * (π * a ^ 2) := by ring
    rw [h2]
    linarith
  have hE3 : K3 ≤ -7 + -(π / 100 * a ^ 2) := by
    rw [hK3]
    linarith
  have hx1 := Real.exp_le_exp.mpr hE1
  have hx2 := Real.exp_le_exp.mpr hE2
  have hx3 := Real.exp_le_exp.mpr hE3
  rw [Real.exp_add] at hx1 hx2 hx3
  have h7 := exp_neg7_le
  have hae := a_mul_exp_le a
  have hep := Real.exp_pos (-(π / 100 * a ^ 2))
  have he7 := Real.exp_pos (-7 : ℝ)
  have hmain : a * (Real.exp (-7) * Real.exp (-(π / 100 * a ^ 2))) ≤ 3 / 1000 := by
    have h1 : a * (Real.exp (-7) * Real.exp (-(π / 100 * a ^ 2)))
        = Real.exp (-7) * (a * Real.exp (-(π / 100 * a ^ 2))) := by ring
    rw [h1]
    have h2 : 0 ≤ a * Real.exp (-(π / 100 * a ^ 2)) := by positivity
    nlinarith
  have s2 := sqrt2_le
  have s2pos : 0 < √(2 : ℝ) := by positivity
  have s32 : √(3 / 2 : ℝ) ≤ 1225 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have s12 : √(1 / 2 : ℝ) ≤ 7072 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have s32pos : 0 ≤ √(3 / 2 : ℝ) := Real.sqrt_nonneg _
  have s12pos : 0 ≤ √(1 / 2 : ℝ) := Real.sqrt_nonneg _
  have hA1 : a * Real.exp K1 ≤ 3 / 1000 :=
    (mul_le_mul_of_nonneg_left hx1 ha0.le).trans hmain
  have hA2 : a * Real.exp (-(π ^ 2 * a ^ 2)) ≤ 3 / 1000 :=
    (mul_le_mul_of_nonneg_left hx2 ha0.le).trans hmain
  have hA3 : a * Real.exp K3 ≤ 3 / 1000 :=
    (mul_le_mul_of_nonneg_left hx3 ha0.le).trans hmain
  have t1 : a * (Real.exp K1 * √2) ≤ 3 / 1000 * (141422 / 100000) := by
    calc a * (Real.exp K1 * √2) = (a * Real.exp K1) * √2 := by ring
      _ ≤ 3 / 1000 * (141422 / 100000) := mul_le_mul hA1 s2 s2pos.le (by norm_num)
  have t2 : a * (Real.exp (-(π ^ 2 * a ^ 2)) * √(3 / 2)) ≤ 3 / 1000 * (1225 / 1000) := by
    calc a * (Real.exp (-(π ^ 2 * a ^ 2)) * √(3 / 2))
        = (a * Real.exp (-(π ^ 2 * a ^ 2))) * √(3 / 2) := by ring
      _ ≤ 3 / 1000 * (1225 / 1000) := mul_le_mul hA2 s32 s32pos (by norm_num)
  have t3 : a * (√2 / 2 * Real.exp K3 * √(1 / 2))
      ≤ 3 / 1000 * ((141422 / 100000) / 2 * (7072 / 10000)) := by
    have h0 : √2 / 2 * √(1 / 2) ≤ (141422 / 100000) / 2 * (7072 / 10000) :=
      mul_le_mul (by linarith) s12 s12pos (by norm_num)
    have h00 : 0 ≤ √2 / 2 * √(1 / 2) := by positivity
    calc a * (√2 / 2 * Real.exp K3 * √(1 / 2))
        = (a * Real.exp K3) * (√2 / 2 * √(1 / 2)) := by ring
      _ ≤ 3 / 1000 * ((141422 / 100000) / 2 * (7072 / 10000)) :=
          mul_le_mul hA3 h0 h00 (by norm_num)
  have e : a * (Real.exp K1 * √2 + Real.exp (-(π ^ 2 * a ^ 2)) * √(3 / 2)
      + √2 / 2 * Real.exp K3 * √(1 / 2))
      = a * (Real.exp K1 * √2) + a * (Real.exp (-(π ^ 2 * a ^ 2)) * √(3 / 2))
        + a * (√2 / 2 * Real.exp K3 * √(1 / 2)) := by ring
  rw [e]
  norm_num at t1 t2 t3 ⊢
  linarith

/- ### Pointwise majorant -/

lemma Pt_mono {r R : ℝ} (h0 : 0 ≤ r) (h : r ≤ R) : Pt r ≤ Pt R := by
  unfold Pt
  have hpi := Real.pi_pos
  have h1 : r * (r + 1 / 4) ≤ R * (R + 1 / 4) := by nlinarith
  have h2 : 2 * π / 3 * (r * (r + 1 / 4)) ≤ 2 * π / 3 * (R * (R + 1 / 4)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

lemma Qf_mono {r R : ℝ} (h0 : 0 ≤ r) (h : r ≤ R) : Qf r ≤ Qf R := by
  unfold Qf
  have hpi := Real.pi_pos
  have h1 : r ^ 2 ≤ R ^ 2 := by nlinarith
  have h2 : π / 2 * r ^ 2 ≤ π / 2 * R ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

lemma P2f_mono {r R : ℝ} (h0 : 0 ≤ r) (h : r ≤ R) : P2f r ≤ P2f R := by
  unfold P2f
  have hpi := Real.pi_pos
  have h1 : r ^ 2 ≤ R ^ 2 := by nlinarith
  have h3 : r ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ h0 h 3
  have h2 : 2 * π / 3 * r ^ 2 ≤ 2 * π / 3 * R ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : 4 * π ^ 2 / 9 * r ^ 3 ≤ 4 * π ^ 2 / 9 * R ^ 3 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

lemma Pt_nonneg {R : ℝ} (h : 0 ≤ R) : 0 ≤ Pt R := by
  unfold Pt
  positivity

lemma Qf_nonneg {R : ℝ} (h : 0 ≤ R) : 0 ≤ Qf R := by
  unfold Qf
  positivity

lemma P2f_nonneg {R : ℝ} (h : 0 ≤ R) : 0 ≤ P2f R := by
  unfold P2f
  positivity

lemma Gn_nonneg (η : ℝ) : 0 ≤ Gn η := by
  have h1 := Pt_nonneg (by positivity : (0 : ℝ) ≤ 2 * η ^ 2 + 1 / 8)
  have h2 := Qf_nonneg (by positivity : (0 : ℝ) ≤ 2 * η ^ 2 + 1 / 8)
  have h3 := P2f_nonneg (by positivity : (0 : ℝ) ≤ 2 * η ^ 2 + 1 / 8)
  unfold Gn
  positivity

lemma Gf_nonneg (a c y : ℝ) : 0 ≤ Gf a c y := by
  unfold Gf
  positivity

lemma assemble_near {E0 P Qr P2r u X e4 E4 e16 E3 PtR QfR P2fR k0 e1 : ℝ}
    (hE0n : 0 ≤ E0) (hPn : 0 ≤ P) (hQn : 0 ≤ Qr) (hP2n : 0 ≤ P2r) (hun : 0 ≤ u) (hXn : 0 ≤ X)
    (he1n : 0 ≤ e1) (he4n : 0 ≤ e4) (hE4n : 0 ≤ E4) (he16n : 0 ≤ e16) (hE3n : 0 ≤ E3)
    (hE0 : E0 ≤ e4 * E4) (hE0X : E0 * X ≤ e4 * e16 * E3) (hP : P ≤ PtR) (hQ : Qr ≤ QfR)
    (hP2 : P2r ≤ P2fR) (hu : u ≤ k0) :
    E0 * (P * u + 5 / 3 * Qr * u ^ 2 + 9 / 8 * (P2r * u ^ 2) * e1 * X)
      ≤ u * (e4 * (E4 * PtR + 5 / 3 * k0 * (E4 * QfR) + 9 / 8 * k0 * e1 * e16 * (E3 * P2fR))) := by
  have hk0 : 0 ≤ k0 := hun.trans hu
  have hPtR : 0 ≤ PtR := hPn.trans hP
  have hQfR : 0 ≤ QfR := hQn.trans hQ
  have hP2fR : 0 ≤ P2fR := hP2n.trans hP2
  have a1 : E0 * P ≤ (e4 * E4) * PtR := mul_le_mul hE0 hP hPn (by positivity)
  have a2 : E0 * Qr ≤ (e4 * E4) * QfR := mul_le_mul hE0 hQ hQn (by positivity)
  have a3 : (E0 * X) * P2r ≤ (e4 * e16 * E3) * P2fR := mul_le_mul hE0X hP2 hP2n (by positivity)
  have hu2 : u ^ 2 ≤ u * k0 := by nlinarith
  have t1 : E0 * (P * u) ≤ u * (e4 * (E4 * PtR)) := by
    have := mul_le_mul_of_nonneg_right a1 hun
    nlinarith
  have t2 : E0 * (5 / 3 * Qr * u ^ 2) ≤ u * (e4 * (5 / 3 * k0 * (E4 * QfR))) := by
    have h1 : (E0 * Qr) * u ^ 2 ≤ ((e4 * E4) * QfR) * (u * k0) :=
      mul_le_mul a2 hu2 (by positivity) (by positivity)
    nlinarith
  have t3 : E0 * (9 / 8 * (P2r * u ^ 2) * e1 * X)
      ≤ u * (e4 * (9 / 8 * k0 * e1 * e16 * (E3 * P2fR))) := by
    have h1 : ((E0 * X) * P2r) * u ^ 2 ≤ ((e4 * e16 * E3) * P2fR) * (u * k0) :=
      mul_le_mul a3 hu2 (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 9 / 8 * e1)
    nlinarith
  nlinarith

lemma inv_le_sqrtpi {a : ℝ} (ha0 : 0 < a) (ha : 100 ≤ π * a ^ 2) : 1 / a ≤ √π / 10 := by
  have hs : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hsp : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have h10 : 10 ≤ √π * a := by
    by_contra h
    rw [not_le] at h
    have h1 : 0 < √π * a := by positivity
    have h2 : (√π * a) ^ 2 < 100 := by nlinarith
    have h3 : (√π * a) ^ 2 = π * a ^ 2 := by rw [mul_pow, hs]
    linarith
  rw [div_le_div_iff₀ ha0 (by norm_num)]
  linarith

lemma near_major {a c y : ℝ} (ha0 : 0 < a) (ha : 100 ≤ π * a ^ 2) (hδ : |c - a| ≤ 1 / 2)
    (hz : ‖pt c y - a‖ ≤ 2 / 5 * a) :
    √2 / 2 * ‖(pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)
        - (a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
          * cexp (2 * π * I * (pt c y - a) ^ 2)‖
      ≤ a ^ (-(1 / 2 : ℝ)) * (1 / a * Gn (y + (c - a) / 2)) := by
  have hpi := Real.pi_pos
  have hnb : ‖(pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)
        - (a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
          * cexp (2 * π * I * (pt c y - a) ^ 2)‖
      ≤ a ^ (-(1 / 2 : ℝ))
          * Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2)
          * ((‖pt c y - a‖ / 2 + 2 * π / 3 * ‖pt c y - a‖ ^ 3) / a
            + 5 / 3 * (‖pt c y - a‖ ^ 2 / 4 + π / 2 * ‖pt c y - a‖ ^ 4) / a ^ 2
            + 9 / 8 * ((‖pt c y - a‖ / 2 + 2 * π / 3 * ‖pt c y - a‖ ^ 3) ^ 2 / a ^ 2)
              * Real.exp (9 / 640) * Real.exp (π / 2 * ‖pt c y - a‖ ^ 2)) :=
    NB.near_bound a c y ha0 ha hz
  have hρ2 := normSq_pt_sub a c y
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ‖pt c y - a‖ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact norm_nonneg _
  rw [← hρ] at hnb hρ2
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = y + (c - a) / 2 := ⟨_, rfl⟩
  rw [← hη] at hnb hρ2 ⊢
  obtain ⟨hδ1, hδ2⟩ := abs_le.mp hδ
  have hδsq : (c - a) ^ 2 ≤ 1 / 4 := by nlinarith
  have hrR : ρ ^ 2 ≤ 2 * η ^ 2 + 1 / 8 := by rw [hρ2]; linarith
  have hr0 : 0 ≤ ρ ^ 2 := by positivity
  have hApos : 0 < a ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ha0 _
  have hu := inv_le_sqrtpi ha0 ha
  have hun : 0 ≤ 1 / a := by positivity
  -- polynomial bounds
  have hP : ρ / 2 + 2 * π / 3 * ρ ^ 3 ≤ Pt (2 * η ^ 2 + 1 / 8) := by
    refine le_trans ?_ (Pt_mono hr0 hrR)
    unfold Pt
    have h1 : ρ / 2 ≤ (ρ ^ 2 + 81 / 400) * (5 / 9) := by nlinarith [sq_nonneg (ρ - 9 / 20)]
    have h2 : ρ ^ 3 ≤ ρ ^ 2 * (ρ ^ 2 + 1 / 4) := by
      nlinarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (ρ - 1 / 2))]
    have h3 : 2 * π / 3 * ρ ^ 3 ≤ 2 * π / 3 * (ρ ^ 2 * (ρ ^ 2 + 1 / 4)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hQ : ρ ^ 2 / 4 + π / 2 * ρ ^ 4 ≤ Qf (2 * η ^ 2 + 1 / 8) := by
    refine le_trans (le_of_eq ?_) (Qf_mono hr0 hrR)
    unfold Qf
    ring
  have hP2 : (ρ / 2 + 2 * π / 3 * ρ ^ 3) ^ 2 ≤ P2f (2 * η ^ 2 + 1 / 8) := by
    refine le_trans (le_of_eq ?_) (P2f_mono hr0 hrR)
    unfold P2f
    ring
  -- exponential bounds
  have hE0 : Real.exp (π * (c - a) ^ 2 - 4 * π * η ^ 2)
      ≤ Real.exp (π / 4) * Real.exp (-(4 * π) * η ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hE0X : Real.exp (π * (c - a) ^ 2 - 4 * π * η ^ 2) * Real.exp (π / 2 * ρ ^ 2)
      ≤ Real.exp (π / 4) * Real.exp (π / 16) * Real.exp (-(3 * π) * η ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hρ2]
    nlinarith
  have hmain := assemble_near (E0 := Real.exp (π * (c - a) ^ 2 - 4 * π * η ^ 2))
    (P := ρ / 2 + 2 * π / 3 * ρ ^ 3) (Qr := ρ ^ 2 / 4 + π / 2 * ρ ^ 4)
    (P2r := (ρ / 2 + 2 * π / 3 * ρ ^ 3) ^ 2) (u := 1 / a) (X := Real.exp (π / 2 * ρ ^ 2))
    (e4 := Real.exp (π / 4)) (E4 := Real.exp (-(4 * π) * η ^ 2)) (e16 := Real.exp (π / 16))
    (E3 := Real.exp (-(3 * π) * η ^ 2)) (k0 := √π / 10) (e1 := Real.exp (9 / 640))
    (Real.exp_pos _).le (by positivity) (by positivity) (by positivity) hun (Real.exp_pos _).le
    (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.exp_pos _).le hE0 hE0X hP hQ hP2 hu
  have e1 : a ^ (-(1 / 2 : ℝ)) * Real.exp (π * (c - a) ^ 2 - 4 * π * η ^ 2)
      * ((ρ / 2 + 2 * π / 3 * ρ ^ 3) / a + 5 / 3 * (ρ ^ 2 / 4 + π / 2 * ρ ^ 4) / a ^ 2
        + 9 / 8 * ((ρ / 2 + 2 * π / 3 * ρ ^ 3) ^ 2 / a ^ 2) * Real.exp (9 / 640)
          * Real.exp (π / 2 * ρ ^ 2))
      = a ^ (-(1 / 2 : ℝ)) * (Real.exp (π * (c - a) ^ 2 - 4 * π * η ^ 2)
        * ((ρ / 2 + 2 * π / 3 * ρ ^ 3) * (1 / a) + 5 / 3 * (ρ ^ 2 / 4 + π / 2 * ρ ^ 4) * (1 / a) ^ 2
          + 9 / 8 * ((ρ / 2 + 2 * π / 3 * ρ ^ 3) ^ 2 * (1 / a) ^ 2) * Real.exp (9 / 640)
            * Real.exp (π / 2 * ρ ^ 2))) := by
    field_simp
  rw [e1] at hnb
  have h5 := mul_le_mul_of_nonneg_left hmain hApos.le
  have h6 := hnb.trans h5
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ √2 / 2)
  refine h7.trans (le_of_eq ?_)
  unfold Gn
  ring

lemma far_major {a c y : ℝ} (ha : 2 ≤ a) (hc : a - 1 / 2 ≤ c)
    (hz : 2 / 5 * a < ‖pt c y - a‖) :
    √2 / 2 * ‖(pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)
        - (a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
          * cexp (2 * π * I * (pt c y - a) ^ 2)‖
      ≤ a ^ (-(1 / 2 : ℝ)) * Gf a c y := by
  have hpi := Real.pi_pos
  have ha0 : 0 < a := by linarith
  have hfb := far_bound (y := y) ha hc
  have hρ2 := normSq_pt_sub a c y
  have hΔ : 0 ≤ 2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2 := by
    rw [← hρ2]
    nlinarith [norm_nonneg (pt c y - a)]
  have hx1 : 1 ≤ Real.exp
      (3 * π / 4 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2)) :=
    Real.one_le_exp (mul_nonneg (by positivity) hΔ)
  have hx2 : 1 ≤ Real.exp
      (π * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2)) :=
    Real.one_le_exp (mul_nonneg hpi.le hΔ)
  have hs : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hApos : 0 < a ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ha0 _
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ,
      B1 = Real.exp (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y) := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℝ, B2 = Real.exp (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2) := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ,
      E0 = Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2) := ⟨_, rfl⟩
  have hB1p : 0 < B1 := by rw [hB1]; exact Real.exp_pos _
  have hB2p : 0 < B2 := by rw [hB2]; exact Real.exp_pos _
  have hE0p : 0 < E0 := by rw [hE0]; exact Real.exp_pos _
  unfold Gf
  rw [← hB1, ← hB2, ← hE0] at hfb ⊢
  have h1 := mul_le_mul_of_nonneg_left hfb (by positivity : (0 : ℝ) ≤ √2 / 2)
  have h2 : √2 / 2 * (a ^ (-(1 / 2 : ℝ)) * (√2 * (B1 + B2) + E0))
      = a ^ (-(1 / 2 : ℝ)) * (B1 + B2 + √2 / 2 * E0) := by
    linear_combination (a ^ (-(1 / 2 : ℝ)) * (B1 + B2) / 2) * hs
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hApos.le)
  have h3 : B1 ≤ B1 * Real.exp
      (3 * π / 4 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2)) :=
    le_mul_of_one_le_right hB1p.le hx1
  have h4 : √2 / 2 * E0 ≤ √2 / 2 * E0 * Real.exp
      (π * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2)) :=
    le_mul_of_one_le_right (by positivity) hx2
  linarith

/- ### Second order: one more Taylor term subtracted -/

noncomputable def Gn2 (η : ℝ) : ℝ :=
  √2 / 2 * Real.exp (π / 4) *
    (5 / 3 * (Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8))
      + 9 / 8 * Real.exp (9 / 640) * Real.exp (π / 16)
          * (Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8)))

noncomputable def Gf2 (a c y : ℝ) : ℝ :=
  Real.exp (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y)
      * Real.exp (3 * π / 4 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2))
    + Real.exp (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2)
    + √2 / 2 * (Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2)
      * (2 * Real.exp (π / 2 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2))))
      * Real.exp (π / 2 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2))

lemma Gn2_nonneg (η : ℝ) : 0 ≤ Gn2 η := by
  have h2 := Qf_nonneg (by positivity : (0 : ℝ) ≤ 2 * η ^ 2 + 1 / 8)
  have h3 := P2f_nonneg (by positivity : (0 : ℝ) ≤ 2 * η ^ 2 + 1 / 8)
  unfold Gn2
  positivity

lemma Gf2_nonneg (a c y : ℝ) : 0 ≤ Gf2 a c y := by
  unfold Gf2
  positivity

lemma int_Gn2 : Integrable Gn2 ∧ ∫ η : ℝ, Gn2 η ≤ 66 / 100 := by
  obtain ⟨i2, b2⟩ := int_Qf
  obtain ⟨i3, b3⟩ := int_P2f
  have j2 : Integrable (fun η : ℝ => 5 / 3
      * (Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8))) := i2.const_mul _
  have j3 : Integrable (fun η : ℝ => 9 / 8 * Real.exp (9 / 640) * Real.exp (π / 16)
      * (Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8))) := i3.const_mul _
  have j23 : Integrable (fun η : ℝ => 5 / 3
      * (Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8))
      + 9 / 8 * Real.exp (9 / 640) * Real.exp (π / 16)
          * (Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8))) := j2.add j3
  have hG : Gn2 = fun η : ℝ => √2 / 2 * Real.exp (π / 4) *
      (5 / 3 * (Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8))
      + 9 / 8 * Real.exp (9 / 640) * Real.exp (π / 16)
          * (Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8))) := by
    funext η
    rfl
  rw [hG]
  refine ⟨j23.const_mul _, ?_⟩
  rw [integral_const_mul, integral_add j2 j3, integral_const_mul, integral_const_mul]
  have h2 := sqrt2_le
  have he4 := exp_pi4_le
  have he1 := exp_9_640_le
  have he16 := exp_pi16_le
  have n2 : 0 ≤ ∫ η : ℝ, Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8) := by
    apply integral_nonneg
    intro η
    unfold Qf
    positivity
  have n3 : 0 ≤ ∫ η : ℝ, Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8) := by
    apply integral_nonneg
    intro η
    unfold P2f
    positivity
  calc √2 / 2 * Real.exp (π / 4) *
        (5 / 3 * (∫ η : ℝ, Real.exp (-(4 * π) * η ^ 2) * Qf (2 * η ^ 2 + 1 / 8))
          + 9 / 8 * Real.exp (9 / 640) * Real.exp (π / 16)
            * ∫ η : ℝ, Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8))
      ≤ (141422 / 100000) / 2 * (21965 / 10000) *
        (5 / 3 * (684 / 10000)
          + 9 / 8 * (10143 / 10000) * (123 / 100) * (2203 / 10000)) := by
        gcongr
    _ ≤ 66 / 100 := by norm_num

lemma int_Gf2 {a c : ℝ} (ha : 500 ≤ π * a ^ 2) (ha0 : 0 < a) (hc : 5 ≤ c)
    (hδ : |c - a| ≤ 1 / 2) :
    Integrable (Gf2 a c) ∧ a ^ 2 * ∫ y : ℝ, Gf2 a c y ≤ 4 / 100 := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hpos := Real.pi_pos
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 3 / 2 * (c - a) - 2 * ((c ^ 2 - a ^ 2) / c) := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ,
      K1 = π / 2 * κ ^ 2 + 3 * π / 4 * (c - a) ^ 2 - 3 * π / 25 * a ^ 2 := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ K3 : ℝ, K3 = 3 * π / 2 * (c - a) ^ 2 - 2 * π / 25 * a ^ 2 := ⟨_, rfl⟩
  have hG : Gf2 a c = fun y : ℝ =>
      Real.exp K1 * Real.exp (-(π / 2) * (y - κ) ^ 2)
      + Real.exp (-(π ^ 2 * a ^ 2)) * Real.exp (-(2 * π / 3) * y ^ 2)
      + √2 * Real.exp K3 * Real.exp (-(2 * π) * (y + (c - a) / 2) ^ 2) := by
    funext y
    have g1 : Real.exp (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y)
        * Real.exp (3 * π / 4 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2))
        = Real.exp K1 * Real.exp (-(π / 2) * (y - κ) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hK1, hκ]
      ring
    have g2 : Real.exp (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2)
        = Real.exp (-(π ^ 2 * a ^ 2)) * Real.exp (-(2 * π / 3) * y ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have g3 : √2 / 2 * (Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2)
        * (2 * Real.exp (π / 2 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2))))
        * Real.exp (π / 2 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2))
        = √2 * Real.exp K3 * Real.exp (-(2 * π) * (y + (c - a) / 2) ^ 2) := by
      have e : √2 / 2 * (Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2)
          * (2 * Real.exp (π / 2 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2))))
          * Real.exp (π / 2 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2))
          = √2 * (Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2)
            * Real.exp (π / 2 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2))
            * Real.exp (π / 2 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2)))
          := by ring
      rw [e, mul_assoc (√2), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2
      rw [hK3]
      ring
    unfold Gf2
    rw [g1, g2, g3]
  have hb1 : 0 < π / 2 := by positivity
  have hb2 : 0 < 2 * π / 3 := by positivity
  have hb3 : 0 < 2 * π := by positivity
  have i1 : Integrable (fun y : ℝ => Real.exp K1 * Real.exp (-(π / 2) * (y - κ) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hb1).comp_sub_right κ).const_mul _
  have i2 : Integrable (fun y : ℝ =>
      Real.exp (-(π ^ 2 * a ^ 2)) * Real.exp (-(2 * π / 3) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq hb2).const_mul _
  have i3 : Integrable (fun y : ℝ =>
      √2 * Real.exp K3 * Real.exp (-(2 * π) * (y + (c - a) / 2) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hb3).comp_add_right ((c - a) / 2)).const_mul _
  have i12 : Integrable (fun y : ℝ => Real.exp K1 * Real.exp (-(π / 2) * (y - κ) ^ 2)
      + Real.exp (-(π ^ 2 * a ^ 2)) * Real.exp (-(2 * π / 3) * y ^ 2)) := i1.add i2
  rw [hG]
  refine ⟨i12.add i3, ?_⟩
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul]
  have v1 : ∫ y : ℝ, Real.exp (-(π / 2) * (y - κ) ^ 2) = √2 := by
    rw [integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(π / 2) * y ^ 2)) κ, gauss0]
    congr 1
    field_simp
  have v2 : ∫ y : ℝ, Real.exp (-(2 * π / 3) * y ^ 2) = √(3 / 2) := by
    rw [gauss0]
    congr 1
    field_simp
  have v3 : ∫ y : ℝ, Real.exp (-(2 * π) * (y + (c - a) / 2) ^ 2) = √(1 / 2) := by
    rw [integral_add_right_eq_self (fun y : ℝ => Real.exp (-(2 * π) * y ^ 2)) ((c - a) / 2),
      gauss0]
    congr 1
    field_simp
  rw [v1, v2, v3]
  obtain ⟨hδ1, hδ2⟩ := abs_le.mp hδ
  have hδsq : (c - a) ^ 2 ≤ 1 / 4 := by nlinarith
  have hκ2 : κ = -(5 / 2) * (c - a) + 2 * ((c - a) ^ 2 / c) := by
    rw [hκ]
    field_simp
    ring
  have hq : 0 ≤ (c - a) ^ 2 / c := by positivity
  have hq2 : (c - a) ^ 2 / c ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hκabs : κ ^ 2 ≤ 18225 / 10000 := by
    have h1 : -(135 / 100) ≤ κ := by rw [hκ2]; linarith
    have h2 : κ ≤ 135 / 100 := by rw [hκ2]; linarith
    nlinarith
  have hk : π / 2 * κ ^ 2 ≤ π / 2 * (18225 / 10000) :=
    mul_le_mul_of_nonneg_left hκabs (by positivity)
  have hd : 3 * π / 4 * (c - a) ^ 2 ≤ 3 * π / 4 * (1 / 4) :=
    mul_le_mul_of_nonneg_left hδsq (by positivity)
  have hd3 : 3 * π / 2 * (c - a) ^ 2 ≤ 3 * π / 2 * (1 / 4) :=
    mul_le_mul_of_nonneg_left hδsq (by positivity)
  have hE1 : K1 ≤ -7 + -(π / 50 * a ^ 2) := by
    rw [hK1]
    linarith
  have hE2 : -(π ^ 2 * a ^ 2) ≤ -7 + -(π / 50 * a ^ 2) := by
    have h1 : 3 * (π * a ^ 2) ≤ π * (π * a ^ 2) :=
      mul_le_mul_of_nonneg_right hpi.le (by positivity)
    have h2 : π ^ 2 * a ^ 2 = π * (π * a ^ 2) := by ring
    rw [h2]
    linarith
  have hE3 : K3 ≤ -7 + -(π / 50 * a ^ 2) := by
    rw [hK3]
    linarith
  have hx1 := Real.exp_le_exp.mpr hE1
  have hx2 := Real.exp_le_exp.mpr hE2
  have hx3 := Real.exp_le_exp.mpr hE3
  rw [Real.exp_add] at hx1 hx2 hx3
  have h7 := exp_neg7_le
  have hae := a_mul_exp_le a
  have he7 := Real.exp_pos (-7 : ℝ)
  have hsq : a ^ 2 * Real.exp (-(π / 50 * a ^ 2)) ≤ 9 := by
    have h1 : a ^ 2 * Real.exp (-(π / 50 * a ^ 2))
        = (a * Real.exp (-(π / 100 * a ^ 2))) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [h1]
    have h2 : 0 ≤ a * Real.exp (-(π / 100 * a ^ 2)) := by positivity
    have h3 := pow_le_pow_left₀ h2 hae 2
    norm_num at h3
    exact h3
  have hmain : a ^ 2 * (Real.exp (-7) * Real.exp (-(π / 50 * a ^ 2))) ≤ 9 / 1000 := by
    have h1 : a ^ 2 * (Real.exp (-7) * Real.exp (-(π / 50 * a ^ 2)))
        = Real.exp (-7) * (a ^ 2 * Real.exp (-(π / 50 * a ^ 2))) := by ring
    rw [h1]
    have h2 : 0 ≤ a ^ 2 * Real.exp (-(π / 50 * a ^ 2)) := by positivity
    calc Real.exp (-7) * (a ^ 2 * Real.exp (-(π / 50 * a ^ 2)))
        ≤ 1 / 1000 * 9 := mul_le_mul h7 hsq h2 (by norm_num)
      _ = 9 / 1000 := by norm_num
  have ha2 : 0 ≤ a ^ 2 := by positivity
  have s2 := sqrt2_le
  have s2pos : 0 < √(2 : ℝ) := by positivity
  have s32 : √(3 / 2 : ℝ) ≤ 1225 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have s12 : √(1 / 2 : ℝ) ≤ 7072 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have s32pos : 0 ≤ √(3 / 2 : ℝ) := Real.sqrt_nonneg _
  have s12pos : 0 ≤ √(1 / 2 : ℝ) := Real.sqrt_nonneg _
  have hA1 : a ^ 2 * Real.exp K1 ≤ 9 / 1000 :=
    (mul_le_mul_of_nonneg_left hx1 ha2).trans hmain
  have hA2 : a ^ 2 * Real.exp (-(π ^ 2 * a ^ 2)) ≤ 9 / 1000 :=
    (mul_le_mul_of_nonneg_left hx2 ha2).trans hmain
  have hA3 : a ^ 2 * Real.exp K3 ≤ 9 / 1000 :=
    (mul_le_mul_of_nonneg_left hx3 ha2).trans hmain
  have t1 : a ^ 2 * (Real.exp K1 * √2) ≤ 9 / 1000 * (141422 / 100000) := by
    calc a ^ 2 * (Real.exp K1 * √2) = (a ^ 2 * Real.exp K1) * √2 := by ring
      _ ≤ 9 / 1000 * (141422 / 100000) := mul_le_mul hA1 s2 s2pos.le (by norm_num)
  have t2 : a ^ 2 * (Real.exp (-(π ^ 2 * a ^ 2)) * √(3 / 2)) ≤ 9 / 1000 * (1225 / 1000) := by
    calc a ^ 2 * (Real.exp (-(π ^ 2 * a ^ 2)) * √(3 / 2))
        = (a ^ 2 * Real.exp (-(π ^ 2 * a ^ 2))) * √(3 / 2) := by ring
      _ ≤ 9 / 1000 * (1225 / 1000) := mul_le_mul hA2 s32 s32pos (by norm_num)
  have t3 : a ^ 2 * (√2 * Real.exp K3 * √(1 / 2))
      ≤ 9 / 1000 * ((141422 / 100000) * (7072 / 10000)) := by
    have h0 : √2 * √(1 / 2) ≤ (141422 / 100000) * (7072 / 10000) :=
      mul_le_mul s2 s12 s12pos (by norm_num)
    have h00 : 0 ≤ √2 * √(1 / 2) := by positivity
    calc a ^ 2 * (√2 * Real.exp K3 * √(1 / 2))
        = (a ^ 2 * Real.exp K3) * (√2 * √(1 / 2)) := by ring
      _ ≤ 9 / 1000 * ((141422 / 100000) * (7072 / 10000)) :=
          mul_le_mul hA3 h0 h00 (by norm_num)
  have e : a ^ 2 * (Real.exp K1 * √2 + Real.exp (-(π ^ 2 * a ^ 2)) * √(3 / 2)
      + √2 * Real.exp K3 * √(1 / 2))
      = a ^ 2 * (Real.exp K1 * √2) + a ^ 2 * (Real.exp (-(π ^ 2 * a ^ 2)) * √(3 / 2))
        + a ^ 2 * (√2 * Real.exp K3 * √(1 / 2)) := by ring
  rw [e]
  norm_num at t1 t2 t3 ⊢
  linarith

lemma A_bound {a c y : ℝ} (ha : 2 ≤ a) (hc : a - 1 / 2 ≤ c) :
    ‖(pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)‖
      ≤ a ^ (-(1 / 2 : ℝ)) * (√2 *
        (Real.exp (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y)
          + Real.exp (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2))) := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have hx2 : a ^ 2 ≤ 4 * ‖pt c y‖ ^ 2 := by
    rw [normSq_pt]
    nlinarith [sq_nonneg (c + 2 * y)]
  have hx : a ≤ 2 * ‖pt c y‖ := by
    have h0 : 0 ≤ 2 * ‖pt c y‖ := by positivity
    nlinarith [norm_nonneg (pt c y)]
  have hpow := rpow_neg_half_le ha0 hx
  have hE : Real.exp (2 * π * a ^ 2 * arg (pt c y) - 2 * π * y * (c + y))
      ≤ Real.exp (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y)
        + Real.exp (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2) := by
    by_cases hy : -(π / 2) * c ≤ y
    · have h1 := Real.exp_le_exp.mpr (E_bound1 (a := a) hc0 hy)
      have h2 := Real.exp_pos (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2)
      linarith
    · rw [not_le] at hy
      have h1 := Real.exp_le_exp.mpr (E_bound2 (a := a) hc0 hy)
      have h2 := Real.exp_pos (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y)
      linarith
  rw [norm_main_term hc0]
  have h3 : 0 ≤ Real.exp (2 * π * a ^ 2 * arg (pt c y) - 2 * π * y * (c + y)) :=
    (Real.exp_pos _).le
  calc ‖pt c y‖ ^ (-(1 / 2 : ℝ))
        * Real.exp (2 * π * a ^ 2 * arg (pt c y) - 2 * π * y * (c + y))
      ≤ (√2 * a ^ (-(1 / 2 : ℝ)))
        * (Real.exp (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y)
          + Real.exp (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2)) :=
        mul_le_mul hpow hE h3 (by positivity)
    _ = _ := by ring

lemma far_bound2 {a c y : ℝ} (ha : 2 ≤ a) (hc : a - 1 / 2 ≤ c) :
    ‖(pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)
        - (a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
          * cexp (2 * π * I * (pt c y - a) ^ 2)
          * (1 - (pt c y - a) / (2 * a) - 2 * π * I * (pt c y - a) ^ 3 / (3 * a))‖
      ≤ a ^ (-(1 / 2 : ℝ)) *
        (√2 * (Real.exp (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y)
                + Real.exp (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2))
          + Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2)
            * (1 + ‖pt c y - a‖ / (2 * a) + 2 * π / 3 * ‖pt c y - a‖ ^ 3 / a)) := by
  have ha0 : 0 < a := by linarith
  have hpi := Real.pi_pos
  have hApos : 0 < a ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ha0 _
  have hB : ‖(a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
          * cexp (2 * π * I * (pt c y - a) ^ 2)‖
      = a ^ (-(1 / 2 : ℝ)) * Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2) := by
    rw [norm_mul, norm_mul, norm_cexp_gauss, Complex.norm_cpow_eq_rpow_re_of_pos ha0]
    have e1 : (-(1 / 2 + 2 * (π : ℂ) * (a : ℂ) ^ 2 * I)).re = -(1 / 2 : ℝ) := by
      have es : (1 / 2 + 2 * (π : ℂ) * (a : ℂ) ^ 2 * I)
          = (((1 / 2 : ℝ) : ℂ) + ((2 * π * a ^ 2 : ℝ) : ℂ) * I) := by
        push_cast
        ring
      rw [es, neg_re, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    have e2 : ‖cexp ((π : ℂ) * I * (a : ℂ) ^ 2)‖ = 1 := by
      have e3 : (π : ℂ) * I * (a : ℂ) ^ 2 = ((π * a ^ 2 : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [e3, norm_exp_ofReal_mul_I]
    rw [e1, e2, mul_one]
  have hpoly : ‖(1 : ℂ) - (pt c y - a) / (2 * a) - 2 * π * I * (pt c y - a) ^ 3 / (3 * a)‖
      ≤ 1 + ‖pt c y - a‖ / (2 * a) + 2 * π / 3 * ‖pt c y - a‖ ^ 3 / a := by
    have n1 : ‖(pt c y - a) / (2 * (a : ℂ))‖ = ‖pt c y - a‖ / (2 * a) := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      simp
    have n2 : ‖2 * (π : ℂ) * I * (pt c y - a) ^ 3 / (3 * (a : ℂ))‖
        = 2 * π / 3 * ‖pt c y - a‖ ^ 3 / a := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha0.le,
        Real.norm_of_nonneg hpi.le]
      simp
      field_simp
    calc ‖(1 : ℂ) - (pt c y - a) / (2 * a) - 2 * π * I * (pt c y - a) ^ 3 / (3 * a)‖
        ≤ ‖(1 : ℂ) - (pt c y - a) / (2 * a)‖ + ‖2 * π * I * (pt c y - a) ^ 3 / (3 * a)‖ :=
          norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖(pt c y - a) / (2 * (a : ℂ))‖)
          + ‖2 * π * I * (pt c y - a) ^ 3 / (3 * a)‖ := by
          gcongr
          exact norm_sub_le _ _
      _ = 1 + ‖pt c y - a‖ / (2 * a) + 2 * π / 3 * ‖pt c y - a‖ ^ 3 / a := by
          rw [n1, n2, norm_one]
  have hA := A_bound (y := y) ha hc
  have hBm : ‖(a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
          * cexp (2 * π * I * (pt c y - a) ^ 2)
          * (1 - (pt c y - a) / (2 * a) - 2 * π * I * (pt c y - a) ^ 3 / (3 * a))‖
      = a ^ (-(1 / 2 : ℝ)) * Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2)
        * ‖(1 : ℂ) - (pt c y - a) / (2 * a) - 2 * π * I * (pt c y - a) ^ 3 / (3 * a)‖ := by
    rw [norm_mul, hB]
  have h1 : a ^ (-(1 / 2 : ℝ)) * Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2)
      * ‖(1 : ℂ) - (pt c y - a) / (2 * a) - 2 * π * I * (pt c y - a) ^ 3 / (3 * a)‖
      ≤ a ^ (-(1 / 2 : ℝ)) * Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2)
      * (1 + ‖pt c y - a‖ / (2 * a) + 2 * π / 3 * ‖pt c y - a‖ ^ 3 / a) :=
    mul_le_mul_of_nonneg_left hpoly (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [hBm]
  linarith

lemma near_major2 {a c y : ℝ} (ha0 : 0 < a) (ha : 100 ≤ π * a ^ 2) (hδ : |c - a| ≤ 1 / 2)
    (hz : ‖pt c y - a‖ ≤ 2 / 5 * a) :
    √2 / 2 * ‖(pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)
        - (a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
          * cexp (2 * π * I * (pt c y - a) ^ 2)
          * (1 - (pt c y - a) / (2 * a) - 2 * π * I * (pt c y - a) ^ 3 / (3 * a))‖
      ≤ a ^ (-(1 / 2 : ℝ)) * (1 / a ^ 2 * Gn2 (y + (c - a) / 2)) := by
  have hpi := Real.pi_pos
  have hnb : ‖(pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)
        - (a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
          * cexp (2 * π * I * (pt c y - a) ^ 2)
          * (1 - (pt c y - a) / (2 * a) - 2 * π * I * (pt c y - a) ^ 3 / (3 * a))‖
      ≤ a ^ (-(1 / 2 : ℝ))
          * Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2)
          * (5 / 3 * (‖pt c y - a‖ ^ 2 / 4 + π / 2 * ‖pt c y - a‖ ^ 4) / a ^ 2
            + 9 / 8 * ((‖pt c y - a‖ / 2 + 2 * π / 3 * ‖pt c y - a‖ ^ 3) ^ 2 / a ^ 2)
              * Real.exp (9 / 640) * Real.exp (π / 2 * ‖pt c y - a‖ ^ 2)) :=
    NB.near_bound2 a c y ha0 ha hz
  have hρ2 := normSq_pt_sub a c y
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ‖pt c y - a‖ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact norm_nonneg _
  rw [← hρ] at hnb hρ2
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = y + (c - a) / 2 := ⟨_, rfl⟩
  rw [← hη] at hnb hρ2 ⊢
  obtain ⟨hδ1, hδ2⟩ := abs_le.mp hδ
  have hδsq : (c - a) ^ 2 ≤ 1 / 4 := by nlinarith
  have hrR : ρ ^ 2 ≤ 2 * η ^ 2 + 1 / 8 := by rw [hρ2]; linarith
  have hr0 : 0 ≤ ρ ^ 2 := by positivity
  have hApos : 0 < a ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ha0 _
  have hQ : ρ ^ 2 / 4 + π / 2 * ρ ^ 4 ≤ Qf (2 * η ^ 2 + 1 / 8) := by
    refine le_trans (le_of_eq ?_) (Qf_mono hr0 hrR)
    unfold Qf
    ring
  have hP2 : (ρ / 2 + 2 * π / 3 * ρ ^ 3) ^ 2 ≤ P2f (2 * η ^ 2 + 1 / 8) := by
    refine le_trans (le_of_eq ?_) (P2f_mono hr0 hrR)
    unfold P2f
    ring
  have hE0 : Real.exp (π * (c - a) ^ 2 - 4 * π * η ^ 2)
      ≤ Real.exp (π / 4) * Real.exp (-(4 * π) * η ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hE0X : Real.exp (π * (c - a) ^ 2 - 4 * π * η ^ 2) * Real.exp (π / 2 * ρ ^ 2)
      ≤ Real.exp (π / 4) * Real.exp (π / 16) * Real.exp (-(3 * π) * η ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hρ2]
    nlinarith
  have a2 : Real.exp (π * (c - a) ^ 2 - 4 * π * η ^ 2) * (ρ ^ 2 / 4 + π / 2 * ρ ^ 4)
      ≤ (Real.exp (π / 4) * Real.exp (-(4 * π) * η ^ 2)) * Qf (2 * η ^ 2 + 1 / 8) :=
    mul_le_mul hE0 hQ (by positivity) (by positivity)
  have a3 : (Real.exp (π * (c - a) ^ 2 - 4 * π * η ^ 2) * Real.exp (π / 2 * ρ ^ 2))
      * (ρ / 2 + 2 * π / 3 * ρ ^ 3) ^ 2
      ≤ (Real.exp (π / 4) * Real.exp (π / 16) * Real.exp (-(3 * π) * η ^ 2))
        * P2f (2 * η ^ 2 + 1 / 8) :=
    mul_le_mul hE0X hP2 (by positivity) (by positivity)
  have a3' := mul_le_mul_of_nonneg_left a3
    (by positivity : (0 : ℝ) ≤ 9 / 8 * Real.exp (9 / 640))
  have hu2 : 0 < 1 / a ^ 2 := by positivity
  have hsum : Real.exp (π * (c - a) ^ 2 - 4 * π * η ^ 2)
      * (5 / 3 * (ρ ^ 2 / 4 + π / 2 * ρ ^ 4) / a ^ 2
        + 9 / 8 * ((ρ / 2 + 2 * π / 3 * ρ ^ 3) ^ 2 / a ^ 2) * Real.exp (9 / 640)
          * Real.exp (π / 2 * ρ ^ 2))
      ≤ 1 / a ^ 2 * (Real.exp (π / 4) * (5 / 3 * (Real.exp (-(4 * π) * η ^ 2)
          * Qf (2 * η ^ 2 + 1 / 8))
        + 9 / 8 * Real.exp (9 / 640) * Real.exp (π / 16)
          * (Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8)))) := by
    have e1 : Real.exp (π * (c - a) ^ 2 - 4 * π * η ^ 2)
        * (5 / 3 * (ρ ^ 2 / 4 + π / 2 * ρ ^ 4) / a ^ 2
          + 9 / 8 * ((ρ / 2 + 2 * π / 3 * ρ ^ 3) ^ 2 / a ^ 2) * Real.exp (9 / 640)
            * Real.exp (π / 2 * ρ ^ 2))
        = 1 / a ^ 2 * (5 / 3 * (Real.exp (π * (c - a) ^ 2 - 4 * π * η ^ 2)
            * (ρ ^ 2 / 4 + π / 2 * ρ ^ 4))
          + 9 / 8 * Real.exp (9 / 640)
            * ((Real.exp (π * (c - a) ^ 2 - 4 * π * η ^ 2) * Real.exp (π / 2 * ρ ^ 2))
              * (ρ / 2 + 2 * π / 3 * ρ ^ 3) ^ 2)) := by
      field_simp
    rw [e1]
    apply mul_le_mul_of_nonneg_left _ hu2.le
    have e2 : Real.exp (π / 4) * (5 / 3 * (Real.exp (-(4 * π) * η ^ 2)
          * Qf (2 * η ^ 2 + 1 / 8))
        + 9 / 8 * Real.exp (9 / 640) * Real.exp (π / 16)
          * (Real.exp (-(3 * π) * η ^ 2) * P2f (2 * η ^ 2 + 1 / 8)))
        = 5 / 3 * ((Real.exp (π / 4) * Real.exp (-(4 * π) * η ^ 2)) * Qf (2 * η ^ 2 + 1 / 8))
          + 9 / 8 * Real.exp (9 / 640)
            * ((Real.exp (π / 4) * Real.exp (π / 16) * Real.exp (-(3 * π) * η ^ 2))
              * P2f (2 * η ^ 2 + 1 / 8)) := by ring
    rw [e2]
    linarith
  have h5 := mul_le_mul_of_nonneg_left hsum hApos.le
  rw [← mul_assoc] at h5
  have h6 := hnb.trans h5
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ √2 / 2)
  refine h7.trans (le_of_eq ?_)
  unfold Gn2
  ring

lemma poly_le_exp {a ρ : ℝ} (ha : 5 ≤ a) (hρ0 : 0 ≤ ρ) :
    1 + ρ / (2 * a) + 2 * π / 3 * ρ ^ 3 / a ≤ 2 * Real.exp (π / 2 * ρ ^ 2) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have h1 : ρ / (2 * a) ≤ ρ / 10 :=
    div_le_div_of_nonneg_left hρ0 (by norm_num) (by linarith)
  have h2 : 2 * π / 3 * ρ ^ 3 / a ≤ 2 * π / 3 * ρ ^ 3 / 5 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) ha
  have h3 : ρ ≤ (1 + ρ ^ 2) / 2 := by nlinarith [sq_nonneg (ρ - 1)]
  have h4 : ρ ^ 3 ≤ (ρ ^ 2 + ρ ^ 4) / 2 := by
    nlinarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (ρ - 1))]
  have h5 := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ π / 2 * ρ ^ 2)
  have h11 : (π / 2 * ρ ^ 2) ^ 2 / 2 = π * (π * ρ ^ 4) / 8 := by ring
  rw [h11] at h5
  have h6 : 2 * π / 3 * ρ ^ 3 / 5 ≤ π / 15 * ρ ^ 2 + π / 15 * ρ ^ 4 := by
    have h := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * π / 15)
    linarith
  have h7 : 0 ≤ ρ ^ 2 := by positivity
  have h8 : 0 ≤ ρ ^ 4 := by positivity
  have h9 : 3 * ρ ^ 2 ≤ π * ρ ^ 2 := mul_le_mul_of_nonneg_right hpi3.le h7
  have h10 : 3 * (π * ρ ^ 4) ≤ π * (π * ρ ^ 4) :=
    mul_le_mul_of_nonneg_right hpi3.le (by positivity)
  have hp2 : 0 ≤ π * ρ ^ 2 := by positivity
  have hp4 : 0 ≤ π * ρ ^ 4 := by positivity
  have e1 : π / 15 * ρ ^ 2 = (π * ρ ^ 2) / 15 := by ring
  have e2 : π / 15 * ρ ^ 4 = (π * ρ ^ 4) / 15 := by ring
  have e3 : π / 2 * ρ ^ 2 = (π * ρ ^ 2) / 2 := by ring
  rw [e1, e2] at h6
  rw [e3] at h5 ⊢
  linarith

lemma far_major2 {a c y : ℝ} (ha : 5 ≤ a) (hc : a - 1 / 2 ≤ c)
    (hz : 2 / 5 * a < ‖pt c y - a‖) :
    √2 / 2 * ‖(pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)
        - (a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
          * cexp (2 * π * I * (pt c y - a) ^ 2)
          * (1 - (pt c y - a) / (2 * a) - 2 * π * I * (pt c y - a) ^ 3 / (3 * a))‖
      ≤ a ^ (-(1 / 2 : ℝ)) * Gf2 a c y := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have ha0 : 0 < a := by linarith
  have hfb := far_bound2 (y := y) (by linarith : (2 : ℝ) ≤ a) hc
  have hρ2 := normSq_pt_sub a c y
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ‖pt c y - a‖ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact norm_nonneg _
  rw [← hρ] at hfb hρ2 hz
  have hΔ : 0 ≤ 2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2 := by
    rw [← hρ2]
    nlinarith
  have hx1 : 1 ≤ Real.exp
      (3 * π / 4 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2)) :=
    Real.one_le_exp (mul_nonneg (by positivity) hΔ)
  have hx2 : 1 ≤ Real.exp
      (π / 2 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2)) :=
    Real.one_le_exp (mul_nonneg (by positivity) hΔ)
  have hs : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hApos : 0 < a ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ha0 _
  have hpolyexp : 1 + ρ / (2 * a) + 2 * π / 3 * ρ ^ 3 / a
      ≤ 2 * Real.exp (π / 2 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2)) := by
    rw [← hρ2]
    exact poly_le_exp ha hρ0
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ,
      B1 = Real.exp (-2 * π * y ^ 2 - 2 * π * ((c ^ 2 - a ^ 2) / c) * y) := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℝ, B2 = Real.exp (-(π ^ 2 * a ^ 2) - 2 * π / 3 * y ^ 2) := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ,
      E0 = Real.exp (π * (c - a) ^ 2 - 4 * π * (y + (c - a) / 2) ^ 2) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ,
      X = Real.exp (π / 2 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2)) := ⟨_, rfl⟩
  have hB1p : 0 < B1 := by rw [hB1]; exact Real.exp_pos _
  have hB2p : 0 < B2 := by rw [hB2]; exact Real.exp_pos _
  have hE0p : 0 < E0 := by rw [hE0]; exact Real.exp_pos _
  have hXp : 0 < X := by rw [hX]; exact Real.exp_pos _
  unfold Gf2
  rw [← hB1, ← hB2, ← hE0] at hfb ⊢
  rw [← hX] at hpolyexp ⊢
  have h1 := mul_le_mul_of_nonneg_left hfb (by positivity : (0 : ℝ) ≤ √2 / 2)
  have h2 : √2 / 2 * (a ^ (-(1 / 2 : ℝ)) * (√2 * (B1 + B2)
      + E0 * (1 + ρ / (2 * a) + 2 * π / 3 * ρ ^ 3 / a)))
      = a ^ (-(1 / 2 : ℝ)) * (B1 + B2
        + √2 / 2 * (E0 * (1 + ρ / (2 * a) + 2 * π / 3 * ρ ^ 3 / a))) := by
    linear_combination (a ^ (-(1 / 2 : ℝ)) * (B1 + B2) / 2) * hs
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hApos.le)
  have h3 : B1 ≤ B1 * Real.exp
      (3 * π / 4 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2)) :=
    le_mul_of_one_le_right hB1p.le hx1
  have h4 : E0 * (1 + ρ / (2 * a) + 2 * π / 3 * ρ ^ 3 / a) ≤ E0 * (2 * X) :=
    mul_le_mul_of_nonneg_left hpolyexp hE0p.le
  have h5 : √2 / 2 * (E0 * (1 + ρ / (2 * a) + 2 * π / 3 * ρ ^ 3 / a))
      ≤ √2 / 2 * (E0 * (2 * X)) := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : √2 / 2 * (E0 * (2 * X)) ≤ √2 / 2 * (E0 * (2 * X)) * Real.exp
      (π / 2 * (2 * (y + (c - a) / 2) ^ 2 + (c - a) ^ 2 / 2 - 4 / 25 * a ^ 2)) :=
    le_mul_of_one_le_right (by positivity) hx2
  linarith

end SD

open SD

theorem saddle_bound (a : ℝ) (N : ℕ) (h200 : 200 ≤ 2 * π * a ^ 2) (hN : (N : ℝ) ≤ a)
    (hN1 : a < N + 1) :
    ‖∫ y : ℝ, (((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-(1/2 + 2*π*a^2*Complex.I))
              * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
            - (a:ℂ)^(-(1/2 + 2*π*a^2*Complex.I)) * Complex.exp (π*Complex.I*a^2)
              * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2))
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)‖
    ≤ 3/5 * a^(-(3/2:ℝ)) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d4
  have ha100 : 100 ≤ π * a ^ 2 := by linarith
  have haN : 0 ≤ a := (Nat.cast_nonneg N).trans hN
  have ha5 : 28 / 5 ≤ a := by
    by_contra h
    rw [not_le] at h
    have h1 : a ^ 2 < (28 / 5) ^ 2 := by nlinarith
    nlinarith
  have ha0 : 0 < a := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (N : ℝ) + 1 / 2 := ⟨_, rfl⟩
  have hcast : ∀ y : ℝ, (N:ℂ) + 1/2 + (1+Complex.I)*y = pt c y := by
    intro y
    rw [hc]
    simp only [pt]
    push_cast
    ring
  have hδ : |c - a| ≤ 1 / 2 := by
    rw [abs_le, hc]
    constructor <;> linarith
  have hca : a - 1 / 2 ≤ c := by rw [hc]; linarith
  have hc5 : 5 ≤ c := by linarith
  simp only [hcast]
  have hApos : 0 < a ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ha0 _
  have hpt : ∀ y : ℝ,
      ‖((pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)
          - (a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
            * cexp (2 * π * I * (pt c y - a) ^ 2))
        / (2 * I * Complex.sin (π * pt c y)) * (1 + I)‖
      ≤ a ^ (-(1 / 2 : ℝ)) * (1 / a * Gn (y + (c - a) / 2) + Gf a c y) := by
    intro y
    have hsin : 1 ≤ ‖Complex.sin (π * pt c y)‖ := by
      rw [hc]
      exact norm_sin_ge_one N y
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, norm_one_add_I, h2]
    have hGn := Gn_nonneg (y + (c - a) / 2)
    have hGf := Gf_nonneg a c y
    have hs2 : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg _
    have h1 : ‖(pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)
          - (a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
            * cexp (2 * π * I * (pt c y - a) ^ 2)‖ / (2 * 1 * ‖Complex.sin (π * pt c y)‖) * √2
        ≤ √2 / 2 * ‖(pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)
          - (a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
            * cexp (2 * π * I * (pt c y - a) ^ 2)‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h3 := norm_nonneg ((pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I))
          * cexp (π * I * (pt c y) ^ 2)
          - (a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
            * cexp (2 * π * I * (pt c y - a) ^ 2))
      have h4 := mul_nonneg h3 hs2
      nlinarith
    refine h1.trans ?_
    by_cases hz : ‖pt c y - a‖ ≤ 2 / 5 * a
    · refine (near_major ha0 ha100 hδ hz).trans ?_
      apply mul_le_mul_of_nonneg_left _ hApos.le
      linarith
    · rw [not_le] at hz
      refine (far_major (by linarith) hca hz).trans ?_
      apply mul_le_mul_of_nonneg_left _ hApos.le
      have : 0 ≤ 1 / a * Gn (y + (c - a) / 2) := by positivity
      linarith
  obtain ⟨iGn, bGn⟩ := int_Gn
  obtain ⟨iGf, bGf⟩ := int_Gf ha100 ha0 hc5 hδ
  have iGn' : Integrable (fun y : ℝ => 1 / a * Gn (y + (c - a) / 2)) :=
    (iGn.comp_add_right ((c - a) / 2)).const_mul (1 / a)
  have isum : Integrable (fun y : ℝ => 1 / a * Gn (y + (c - a) / 2) + Gf a c y) :=
    iGn'.add iGf
  have ig : Integrable (fun y : ℝ =>
      a ^ (-(1 / 2 : ℝ)) * (1 / a * Gn (y + (c - a) / 2) + Gf a c y)) := isum.const_mul _
  have h := norm_integral_le_of_norm_le ig (Filter.Eventually.of_forall hpt)
  refine h.trans ?_
  rw [integral_const_mul, integral_add iGn' iGf, integral_const_mul,
    integral_add_right_eq_self Gn ((c - a) / 2)]
  have hrp : a ^ (-(3 / 2 : ℝ)) = a ^ (-(1 / 2 : ℝ)) * (1 / a) := by
    rw [show (-(3 / 2 : ℝ)) = -(1 / 2) + (-1) by norm_num, Real.rpow_add ha0, Real.rpow_neg_one]
    ring
  rw [hrp]
  have h3 : 1 / a * (∫ η : ℝ, Gn η) + ∫ y : ℝ, Gf a c y ≤ 3 / 5 * (1 / a) := by
    have h4 : ∫ y : ℝ, Gf a c y ≤ 1 / 100 * (1 / a) := by
      rw [mul_one_div, le_div_iff₀ ha0]
      linarith
    have h5 : 1 / a * (∫ η : ℝ, Gn η) ≤ 1 / a * (465 / 1000) :=
      mul_le_mul_of_nonneg_left bGn (by positivity)
    have h6 : 0 < 1 / a := by positivity
    linarith
  calc a ^ (-(1 / 2 : ℝ)) * (1 / a * (∫ η : ℝ, Gn η) + ∫ y : ℝ, Gf a c y)
      ≤ a ^ (-(1 / 2 : ℝ)) * (3 / 5 * (1 / a)) := mul_le_mul_of_nonneg_left h3 hApos.le
    _ = 3 / 5 * (a ^ (-(1 / 2 : ℝ)) * (1 / a)) := by ring

theorem saddle2_bound (a : ℝ) (N : ℕ) (h1000 : 1000 ≤ 2 * π * a ^ 2) (hN : (N : ℝ) ≤ a)
    (hN1 : a < N + 1) :
    ‖∫ y : ℝ, (((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-(1/2 + 2*π*a^2*Complex.I))
              * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
            - (a:ℂ)^(-(1/2 + 2*π*a^2*Complex.I)) * Complex.exp (π*Complex.I*a^2)
              * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
              * (1 - ((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/(2*a)
                   - 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/(3*a)))
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)‖
    ≤ 9/10 * a^(-(5/2:ℝ)) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d4
  have ha500 : 500 ≤ π * a ^ 2 := by linarith
  have ha100 : 100 ≤ π * a ^ 2 := by linarith
  have haN : 0 ≤ a := (Nat.cast_nonneg N).trans hN
  have ha5 : 28 / 5 ≤ a := by
    by_contra h
    rw [not_le] at h
    have h1 : a ^ 2 < (28 / 5) ^ 2 := by nlinarith
    nlinarith
  have ha0 : 0 < a := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (N : ℝ) + 1 / 2 := ⟨_, rfl⟩
  have hcast : ∀ y : ℝ, (N:ℂ) + 1/2 + (1+Complex.I)*y = pt c y := by
    intro y
    rw [hc]
    simp only [pt]
    push_cast
    ring
  have hδ : |c - a| ≤ 1 / 2 := by
    rw [abs_le, hc]
    constructor <;> linarith
  have hca : a - 1 / 2 ≤ c := by rw [hc]; linarith
  have hc5 : 5 ≤ c := by linarith
  simp only [hcast]
  have hApos : 0 < a ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ha0 _
  have hpt : ∀ y : ℝ,
      ‖((pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * (pt c y) ^ 2)
          - (a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
            * cexp (2 * π * I * (pt c y - a) ^ 2)
            * (1 - (pt c y - a) / (2 * a) - 2 * π * I * (pt c y - a) ^ 3 / (3 * a)))
        / (2 * I * Complex.sin (π * pt c y)) * (1 + I)‖
      ≤ a ^ (-(1 / 2 : ℝ)) * (1 / a ^ 2 * Gn2 (y + (c - a) / 2) + Gf2 a c y) := by
    intro y
    have hsin : 1 ≤ ‖Complex.sin (π * pt c y)‖ := by
      rw [hc]
      exact norm_sin_ge_one N y
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, norm_one_add_I, h2]
    have hGn := Gn2_nonneg (y + (c - a) / 2)
    have hGf := Gf2_nonneg a c y
    have hs2 : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg _
    obtain ⟨V, hV⟩ : ∃ V : ℂ, V = (pt c y) ^ (-(1 / 2 + 2 * π * a ^ 2 * I))
          * cexp (π * I * (pt c y) ^ 2)
          - (a : ℂ) ^ (-(1 / 2 + 2 * π * a ^ 2 * I)) * cexp (π * I * a ^ 2)
            * cexp (2 * π * I * (pt c y - a) ^ 2)
            * (1 - (pt c y - a) / (2 * a) - 2 * π * I * (pt c y - a) ^ 3 / (3 * a)) := ⟨_, rfl⟩
    rw [← hV]
    have h1 : ‖V‖ / (2 * 1 * ‖Complex.sin (π * pt c y)‖) * √2 ≤ √2 / 2 * ‖V‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h3 := norm_nonneg V
      have h4 := mul_nonneg h3 hs2
      nlinarith
    refine h1.trans ?_
    rw [hV]
    by_cases hz : ‖pt c y - a‖ ≤ 2 / 5 * a
    · refine (near_major2 ha0 ha100 hδ hz).trans ?_
      apply mul_le_mul_of_nonneg_left _ hApos.le
      linarith
    · rw [not_le] at hz
      refine (far_major2 (by linarith) hca hz).trans ?_
      apply mul_le_mul_of_nonneg_left _ hApos.le
      have : 0 ≤ 1 / a ^ 2 * Gn2 (y + (c - a) / 2) := by positivity
      linarith
  obtain ⟨iGn, bGn⟩ := int_Gn2
  obtain ⟨iGf, bGf⟩ := int_Gf2 ha500 ha0 hc5 hδ
  have iGn' : Integrable (fun y : ℝ => 1 / a ^ 2 * Gn2 (y + (c - a) / 2)) :=
    (iGn.comp_add_right ((c - a) / 2)).const_mul (1 / a ^ 2)
  have isum : Integrable (fun y : ℝ => 1 / a ^ 2 * Gn2 (y + (c - a) / 2) + Gf2 a c y) :=
    iGn'.add iGf
  have ig : Integrable (fun y : ℝ =>
      a ^ (-(1 / 2 : ℝ)) * (1 / a ^ 2 * Gn2 (y + (c - a) / 2) + Gf2 a c y)) := isum.const_mul _
  have h := norm_integral_le_of_norm_le ig (Filter.Eventually.of_forall hpt)
  refine h.trans ?_
  rw [integral_const_mul, integral_add iGn' iGf, integral_const_mul,
    integral_add_right_eq_self Gn2 ((c - a) / 2)]
  have hrp : a ^ (-(5 / 2 : ℝ)) = a ^ (-(1 / 2 : ℝ)) * (1 / a ^ 2) := by
    rw [show (-(5 / 2 : ℝ)) = -(1 / 2) + (-2) by norm_num, Real.rpow_add ha0]
    congr 1
    rw [Real.rpow_neg ha0.le, Real.rpow_two, one_div]
  rw [hrp]
  have h3 : 1 / a ^ 2 * (∫ η : ℝ, Gn2 η) + ∫ y : ℝ, Gf2 a c y ≤ 9 / 10 * (1 / a ^ 2) := by
    have h4 : ∫ y : ℝ, Gf2 a c y ≤ 4 / 100 * (1 / a ^ 2) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    have h5 : 1 / a ^ 2 * (∫ η : ℝ, Gn2 η) ≤ 1 / a ^ 2 * (66 / 100) :=
      mul_le_mul_of_nonneg_left bGn (by positivity)
    have h6 : 0 < 1 / a ^ 2 := by positivity
    linarith
  calc a ^ (-(1 / 2 : ℝ)) * (1 / a ^ 2 * (∫ η : ℝ, Gn2 η) + ∫ y : ℝ, Gf2 a c y)
      ≤ a ^ (-(1 / 2 : ℝ)) * (9 / 10 * (1 / a ^ 2)) := mul_le_mul_of_nonneg_left h3 hApos.le
    _ = 9 / 10 * (a ^ (-(1 / 2 : ℝ)) * (1 / a ^ 2)) := by ring

theorem sol : Statement :=
  ⟨fun a N h200 hN hN1 => saddle_bound a N h200 hN hN1,
   fun a N h1000 hN hN1 => saddle2_bound a N h1000 hN hN1⟩

end

end SaddlePart

namespace StirlingPart

section
open Real
/-- The statement proved in this part, as in the hypothesis it belongs to. -/
def Statement : Prop := ∀ t : ℝ, 10 ≤ t →
  ‖Complex.Gammaℝ (1/2 + t*Complex.I) / (‖Complex.Gammaℝ (1/2 + t*Complex.I)‖ : ℂ)
     - Complex.exp (((t/2*Real.log (t/(2*Real.pi)) - t/2 - Real.pi/8 + 1/(48*t) : ℝ) : ℂ) * Complex.I)‖ ≤ 1/t^3
end

section
/-
Stirling phase lemma.

  stirling_phase : for t ≥ 10 the unit vector Gammaℝ(1/2+it)/|Gammaℝ(1/2+it)| is within 1/t^3 of
  exp(i (t/2 log(t/2π) - t/2 - π/8 + 1/(48 t))).

Method (no Binet integral):
  Lf w = (w - 1/2) log w - w + 1/(12 w) - 1/(360 w^3)   (Stirling approximant of log Γ - log √(2π))
  rr w = Lf (w+1) - Lf w - log w                          (defect of the functional equation)
  gamma_stirling : Γ(z) = √(2π) exp(Lf z + Σ_j rr(z+j))  for Re z > 0, given summability
     (recurrence Γ(w+1) = wΓ(w) pushed to infinity, Euler's limit GammaSeq and Stirling for n!)
  rr_bound       : |rr w| ≤ (43/100)/|w|^6 for Re w > 0, |w| ≥ 5   (log Taylor to order 6)
  rr_sum         : on z = 1/4 + iy, y ≥ 5 the series sums to at most (43/100)(π²/24)/y^4 + (43/100)/y^6
  Lf_im          : |Im Lf(1/4+iy) - (y log y - y - π/8 + 1/(96y))| ≤ (1/100)/y^3
Reusable: gamma_stirling, rr_bound, rr_sum, Lf_im, phase_of.
-/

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

open SP

theorem sol : Statement := by
  intro t ht
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = t/2 := ⟨_, rfl⟩
  have hty : t = 2*y := by rw [hy]; ring
  have hy5 : 5 ≤ y := by rw [hy]; linarith
  have hy0 : 0 < y := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨hsum, hS⟩ := rr_sum hy5
  have hzre : 0 < ((1/4:ℂ) + y * I).re := by simp
  have hG := gamma_stirling hzre hsum
  obtain ⟨S, hSdef⟩ : ∃ S : ℂ, S = ∑' j : ℕ, rr (((1/4:ℂ) + y * I) + j) := ⟨_, rfl⟩
  rw [← hSdef] at hG hS
  obtain ⟨W, hW⟩ : ∃ W : ℂ, W = (Real.log Real.pi : ℂ) * (-((1/4:ℂ) + y * I))
      + (Lf ((1/4:ℂ) + y * I) + S) := ⟨_, rfl⟩
  have hGR : Gammaℝ (1/2 + t * I) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * exp W := by
    have e1 : (1/2 + (t:ℂ) * I) / 2 = (1/4:ℂ) + y * I := by rw [hy]; push_cast; ring
    have e2 : -(1/2 + (t:ℂ) * I) / 2 = -((1/4:ℂ) + y * I) := by rw [hy]; push_cast; ring
    have hpic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    rw [Gammaℝ_def, e1, e2, hG, cpow_def_of_ne_zero hpic, ← ofReal_log hpi.le, hW,
      Complex.exp_add ((Real.log Real.pi : ℂ) * _) _]
    ring
  rw [hGR, phase_of _ (by positivity) W]
  obtain ⟨T, hT⟩ : ∃ T : ℝ,
      T = t/2*Real.log (t/(2*Real.pi)) - t/2 - Real.pi/8 + 1/(48*t) := ⟨_, rfl⟩
  rw [← hT]
  have hdiff : ‖exp ((W.im:ℂ) * I) - exp ((T:ℂ) * I)‖ ≤ |W.im - T| := by
    have h1 : exp ((W.im:ℂ) * I) - exp ((T:ℂ) * I) =
        exp ((T:ℂ) * I) * (exp (I * ((W.im - T : ℝ):ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← exp_add]; congr 2; push_cast; ring
    rw [h1, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine hdiff.trans ?_
  have hWim : W.im = -(Real.log Real.pi * y) + (Lf ((1/4:ℂ) + y * I)).im + S.im := by
    rw [hW]; simp; ring
  have hTy : T = y * Real.log y - y - Real.pi/8 + 1/(96*y) - Real.log Real.pi * y := by
    rw [hT, hty]
    have h1 : 2*y/(2*Real.pi) = y/Real.pi := by field_simp
    rw [h1, Real.log_div hy0.ne' hpi.ne']
    field_simp; ring
  have hLf := Lf_im hy5
  have hSim : |S.im| ≤ ‖S‖ := abs_im_le_norm S
  have hfin := final_numeric hy5
  rw [← hty] at hfin
  calc |W.im - T| = |((Lf ((1/4:ℂ) + y * I)).im
        - (y * Real.log y - y - Real.pi/8 + 1/(96*y))) + S.im| := by
        rw [hWim, hTy]; congr 1; ring
    _ ≤ |(Lf ((1/4:ℂ) + y * I)).im - (y * Real.log y - y - Real.pi/8 + 1/(96*y))|
        + |S.im| := abs_add_le _ _
    _ ≤ (1/100)/y^3 + ((43/100) / (4*y^4) * (Real.pi^2/6) + (43/100)/y^6) :=
        add_le_add hLf (hSim.trans hS)
    _ ≤ 1/t^3 := hfin

end

end StirlingPart

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H2_R1.H1 :=
  ⟨SaddlePart.sol.1, SaddlePart.sol.2, StirlingPart.sol⟩
