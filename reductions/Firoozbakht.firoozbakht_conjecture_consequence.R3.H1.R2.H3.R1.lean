import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2
import Mathlib

/-! Turing's bound for the integral of S(t), together with the sign data of the last window.
The first conjunct of the target (Turing's bound) is proved in two steps.
Lemma `lw` (Littlewood's lemma in integrated form): from the four statements of H1, the integral of
    S over [t1, t2] is the difference of the horizontal integrals of log|zeta| over
    1/2 <= sigma <= 5/4, up to a bounded term.
Then `main`, with
ZB  explicit bounds for zeta in the strip and to its right (H2), and
HJ  a Harnack-Jensen lower bound for the integral of log|f| along a radius of a disc (H3).
The second conjunct (TAIL, the sign data from 15000000 to 15000040) is the fourth hypothesis as it
stands. -/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2_H3_R1

open Real Metric

/-- CNT, TH, AL and INT, the four inputs of Littlewood's lemma in integrated form:
CNT the Riemann-von Mangoldt formula at heights carrying no zero (argument principle), and
    monotonicity of the count;
TH  Stirling's formula for the phase of the Gamma factor;
AL  the argument of zeta on the line Re s = 5/4 is continuous and its integral is bounded;
INT the horizontal integral of log|zeta| is an antiderivative of the horizontal integral of
    -Im(zeta'/zeta), across heights that carry zeros. -/
def H1 : Prop :=
  ((∀ T : ℝ, 0 < T → (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) →
    (∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) =
      1 + ((∫ u in (0:ℝ)..(T/2), (Complex.digamma (1/4 + u*Complex.I)).re) - T/2 * log π) / π
        + ((riemannZeta (5/4 + T*Complex.I)).arg
            - ∫ σ in (1/2:ℝ)..(5/4), (logDeriv riemannZeta (σ + T*Complex.I)).im) / π) ∧
  (∀ a b : ℝ, 0 < a → a ≤ b →
    (∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ a then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) ≤
    (∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ b then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0))) ∧
  (Continuous (fun T : ℝ => ∫ u in (0:ℝ)..(T/2), (Complex.digamma (1/4 + u*Complex.I)).re) ∧
  ∀ T : ℝ, 600 ≤ T →
    |((∫ u in (0:ℝ)..(T/2), (Complex.digamma (1/4 + u*Complex.I)).re) - T/2 * log π)
      - (T/2*log (T/(2*π)) - T/2 - π/8 + 1/(48*T))| ≤ 2/T^3) ∧
  (Continuous (fun t : ℝ => (riemannZeta (5/4 + t*Complex.I)).arg) ∧
  ∀ t₁ t₂ : ℝ, |∫ t in t₁..t₂, (riemannZeta (5/4 + t*Complex.I)).arg| ≤ 33/10) ∧
  (∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → ∀ F : ℝ → ℝ,
  IntervalIntegrable F MeasureTheory.volume t₁ t₂ →
  (∀ t ∈ Set.Ioo t₁ t₂, (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) →
     F t = -∫ σ in (1/2:ℝ)..(5/4), (logDeriv riemannZeta (σ + t*Complex.I)).im) →
  ∫ t in t₁..t₂, F t =
    (∫ σ in (1/2:ℝ)..(5/4), log ‖riemannZeta (σ + t₂*Complex.I)‖)
      - ∫ σ in (1/2:ℝ)..(5/4), log ‖riemannZeta (σ + t₁*Complex.I)‖)

/-- ZB: explicit bounds for zeta: convexity bound in the strip, logarithmic bound on and right of
the 1-line, and numerical bounds further right. -/
def H2 : Prop :=
  (∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 → 50 ≤ t →
    ‖riemannZeta (σ + t*Complex.I)‖ ≤ t^2/(t^2-4) * (t/(2*π))^((1-σ)/2) * log t) ∧
  (∀ s : ℂ, 1 ≤ s.re → 50 ≤ s.im → ‖riemannZeta s‖ ≤ log s.im) ∧
  (∀ s : ℂ, 5/4 ≤ s.re → 5/23 ≤ ‖riemannZeta s‖ ∧ ‖riemannZeta s‖ ≤ 23/5) ∧
  (∀ s : ℂ, 3/2 ≤ s.re → ‖riemannZeta s‖ ≤ 3) ∧
  (∀ s : ℂ, 2 ≤ s.re → ‖riemannZeta s‖ ≤ 5/3)

/-- HJ: if f is analytic near the closed disc of radius 5/4 about c, does not vanish at c, and
log|f| is at most a0 - a1 (Re z - Re c) on the circle, then the integral of log|f| along the
radius from c to c - 3/4 is at least the integral of that linear function minus
5/2 (a0 - log|f(c)|). -/
def H3 : Prop := (∀ (f : ℂ → ℂ) (c : ℂ) (a₀ a₁ : ℝ),
 AnalyticOnNhd ℂ f (Metric.closedBall c (5/4)) → f c ≠ 0 →
 (∀ z ∈ Metric.sphere c (5/4), ‖f z‖ ≤ exp (a₀ - a₁ * (z.re - c.re))) →
 IntervalIntegrable (fun x : ℝ => log ‖f (c - x)‖) MeasureTheory.volume 0 (3/4) ∧
 3/4 * a₀ + 9/32 * a₁ - 5/2 * (a₀ - log ‖f c‖) ≤ ∫ x in (0:ℝ)..(3/4), log ‖f (c - x)‖) ∧
  (∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 10126 → τ i < τ (i+1)) ∧ τ 0 = 200 ∧
 τ 10126 = 2573599/256 ∧
 ∀ i : ℕ, i < 10126 →
 (let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(0+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
 ∨ (τ i, (0+i) % 2) ∈ ([(69133301/65536,0), (87105469/65536,1), (129579248/65536,1), (281331107/65536,0), (300790398/65536,0), (327050637/65536,1), (342702182/65536,0), (459085044/65536,0)] : List (ℚ × ℕ)))

/-- TAIL: sign data of the Riemann-Siegel approximant in the window from 15000000 to 15000040,
with the count condition of Turing's method. -/
def H4 : Prop := ∃ (m : ℕ) (τ : ℕ → ℚ), (∀ i : ℕ, i < m → τ i < τ (i+1)) ∧ τ 0 = 15000000 ∧
    τ m ≤ 15000040 ∧
    (∀ i : ℕ, i ≤ m →
      let t : ℝ := (τ i : ℝ)
      let a : ℝ := √(t/(2*π))
      let p : ℝ := a - ⌊a⌋₊
      5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(32672085+i) *
        (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
            cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
         + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))) ∧
    (1852:ℚ) ≤ ∑ i ∈ Finset.Icc 1 m, (15000040 - τ i)

lemma lw_core (N θ θS A J : ℝ → ℝ) (t₁ t₂ : ℝ) (ht₁ : 600 ≤ t₁) (h12 : t₁ < t₂)
    (hN : IntervalIntegrable N MeasureTheory.volume t₁ t₂)
    (hθc : ContinuousOn θ (Set.uIcc t₁ t₂)) (hθS : ContinuousOn θS (Set.uIcc t₁ t₂))
    (hA : Continuous A)
    (hθ : ∀ T : ℝ, 600 ≤ T → |θ T - θS T| ≤ 2/T^3)
    (hAint : |∫ t in t₁..t₂, A t| ≤ 33/10)
    (hF : ∫ t in t₁..t₂, (π*(N t - 1) - θ t - A t) = J t₂ - J t₁) :
    |(∫ t in t₁..t₂, (N t - (θS t/π + 1))) - (J t₂ - J t₁)/π| ≤ 331/(100*π) := by
  have hπ : 0 < π := Real.pi_pos
  have hθi : IntervalIntegrable θ MeasureTheory.volume t₁ t₂ := hθc.intervalIntegrable
  have hθSi : IntervalIntegrable θS MeasureTheory.volume t₁ t₂ := hθS.intervalIntegrable
  have hAi : IntervalIntegrable A MeasureTheory.volume t₁ t₂ := hA.intervalIntegrable _ _
  have hFi : IntervalIntegrable (fun t => π*(N t - 1) - θ t - A t) MeasureTheory.volume t₁ t₂ :=
    (((hN.sub intervalIntegrable_const).const_mul π).sub hθi).sub hAi
  have hDi : IntervalIntegrable (fun t => θ t - θS t) MeasureTheory.volume t₁ t₂ := hθi.sub hθSi
  have e : (∫ t in t₁..t₂, (N t - (θS t/π + 1))) =
      (1/π) * (∫ t in t₁..t₂, (π*(N t - 1) - θ t - A t)) + (1/π) * (∫ t in t₁..t₂, (θ t - θS t))
        + (1/π) * (∫ t in t₁..t₂, A t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hFi.const_mul _) (hDi.const_mul _),
      ← intervalIntegral.integral_add ((hFi.const_mul _).add (hDi.const_mul _)) (hAi.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t _
    field_simp
    ring
  have hD : |∫ t in t₁..t₂, (θ t - θS t)| ≤ 1/100 := by
    have ht₁0 : 0 < t₁ := by linarith
    have hg : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt (fun t : ℝ => -(t⁻¹)^2) (2/t^3) t := by
      intro t ht
      rw [Set.uIcc_of_le h12.le] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h := ((hasDerivAt_inv ht0).pow 2).neg
      refine h.congr_deriv ?_
      norm_num
      field_simp
    have hgi : IntervalIntegrable (fun t : ℝ => 2/t^3) MeasureTheory.volume t₁ t₂ := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_le h12.le] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := simp [ht0])
    have h1 : |∫ t in t₁..t₂, (θ t - θS t)| ≤ ∫ t in t₁..t₂, |θ t - θS t| :=
      intervalIntegral.abs_integral_le_integral_abs h12.le
    have h2 : ∫ t in t₁..t₂, |θ t - θS t| ≤ ∫ t in t₁..t₂, 2/t^3 :=
      intervalIntegral.integral_mono_on h12.le hDi.abs hgi (fun t ht => hθ t (ht₁.trans ht.1))
    have h3 : ∫ t in t₁..t₂, 2/t^3 = -(t₂⁻¹)^2 - -(t₁⁻¹)^2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hg hgi
    have h4 : (t₁⁻¹)^2 ≤ 1/100 := by
      have : t₁⁻¹ ≤ 1/600 := by
        rw [inv_le_comm₀ ht₁0 (by norm_num)]; norm_num; linarith
      have h5 : 0 ≤ t₁⁻¹ := inv_nonneg.mpr ht₁0.le
      nlinarith
    have h6 : 0 ≤ (t₂⁻¹)^2 := sq_nonneg _
    linarith
  rw [e, hF]
  have e2 : 1 / π * (J t₂ - J t₁) + 1 / π * (∫ t in t₁..t₂, (θ t - θS t)) + 1 / π * (∫ t in t₁..t₂, A t)
      - (J t₂ - J t₁) / π = ((∫ t in t₁..t₂, (θ t - θS t)) + (∫ t in t₁..t₂, A t)) / π := by ring
  rw [e2, abs_div, abs_of_pos hπ, div_le_div_iff₀ hπ (by positivity)]
  have h7 := abs_add_le (∫ t in t₁..t₂, (θ t - θS t)) (∫ t in t₁..t₂, A t)
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Littlewood's lemma in integrated form, from CNT, TH, AL and INT. -/
lemma lw
    (hCNT : (∀ T : ℝ, 0 < T → (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) →
    (∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) =
      1 + ((∫ u in (0:ℝ)..(T/2), (Complex.digamma (1/4 + u*Complex.I)).re) - T/2 * log π) / π
        + ((riemannZeta (5/4 + T*Complex.I)).arg
            - ∫ σ in (1/2:ℝ)..(5/4), (logDeriv riemannZeta (σ + T*Complex.I)).im) / π) ∧
  (∀ a b : ℝ, 0 < a → a ≤ b →
    (∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ a then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) ≤
    (∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ b then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0)))
    (hTH : Continuous (fun T : ℝ => ∫ u in (0:ℝ)..(T/2), (Complex.digamma (1/4 + u*Complex.I)).re) ∧
  ∀ T : ℝ, 600 ≤ T →
    |((∫ u in (0:ℝ)..(T/2), (Complex.digamma (1/4 + u*Complex.I)).re) - T/2 * log π)
      - (T/2*log (T/(2*π)) - T/2 - π/8 + 1/(48*T))| ≤ 2/T^3)
    (hAL : Continuous (fun t : ℝ => (riemannZeta (5/4 + t*Complex.I)).arg) ∧
  ∀ t₁ t₂ : ℝ, |∫ t in t₁..t₂, (riemannZeta (5/4 + t*Complex.I)).arg| ≤ 33/10)
    (hINT : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → ∀ F : ℝ → ℝ,
  IntervalIntegrable F MeasureTheory.volume t₁ t₂ →
  (∀ t ∈ Set.Ioo t₁ t₂, (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) →
     F t = -∫ σ in (1/2:ℝ)..(5/4), (logDeriv riemannZeta (σ + t*Complex.I)).im) →
  ∫ t in t₁..t₂, F t =
    (∫ σ in (1/2:ℝ)..(5/4), log ‖riemannZeta (σ + t₂*Complex.I)‖)
      - ∫ σ in (1/2:ℝ)..(5/4), log ‖riemannZeta (σ + t₁*Complex.I)‖) :
    ∀ t₁ t₂ : ℝ, 600 ≤ t₁ → t₁ < t₂ →
  |(∫ t in t₁..t₂,
      ((∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0)
        - ((t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t))/π + 1)))
    - ((∫ σ in (1/2:ℝ)..(5/4), log ‖riemannZeta (σ + t₂*Complex.I)‖)
        - ∫ σ in (1/2:ℝ)..(5/4), log ‖riemannZeta (σ + t₁*Complex.I)‖) / π| ≤ 331/(100*π) := by
  intro t₁ t₂ ht₁ h12
  obtain ⟨hcnt, hmono⟩ := hCNT
  obtain ⟨hθc, hθ⟩ := hTH
  obtain ⟨hAc, hA⟩ := hAL
  have ht₁0 : 0 < t₁ := by linarith
  have hπ : 0 < π := Real.pi_pos
  let N : ℝ → ℝ := fun t =>
    ∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0
  let θ : ℝ → ℝ := fun T =>
    (∫ u in (0:ℝ)..(T/2), (Complex.digamma (1/4 + u*Complex.I)).re) - T/2 * log π
  let θS : ℝ → ℝ := fun t => t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t)
  let A : ℝ → ℝ := fun t => (riemannZeta (5/4 + t*Complex.I)).arg
  let J : ℝ → ℝ := fun t => ∫ σ in (1/2:ℝ)..(5/4), log ‖riemannZeta (σ + t*Complex.I)‖
  have hNmono : MonotoneOn N (Set.uIcc t₁ t₂) := by
    intro a ha b _ hab
    rw [Set.uIcc_of_le h12.le] at ha
    exact hmono a b (by linarith [ha.1]) hab
  have hNi : IntervalIntegrable N MeasureTheory.volume t₁ t₂ := hNmono.intervalIntegrable
  have hθcont : Continuous θ := hθc.sub (by fun_prop)
  have hθS : ContinuousOn θS (Set.uIcc t₁ t₂) := by
    intro t ht
    rw [Set.uIcc_of_le h12.le] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : t / (2 * π) ≠ 0 := by positivity
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := first | exact ht0 | exact ht1 | simp [ht0])
  have hF : ∫ t in t₁..t₂, (π*(N t - 1) - θ t - A t) = J t₂ - J t₁ := by
    apply hINT t₁ t₂ ht₁0 h12
    · exact (((hNi.sub intervalIntegrable_const).const_mul π).sub
        (hθcont.intervalIntegrable _ _)).sub (hAc.intervalIntegrable _ _)
    · intro t ht hgood
      have h := hcnt t (by linarith [ht.1]) hgood
      have h' : N t = 1 + θ t / π + (A t -
          ∫ σ in (1/2:ℝ)..(5/4), (logDeriv riemannZeta (σ + t*Complex.I)).im) / π := h
      rw [h']
      field_simp
      ring
  exact lw_core N θ θS A J t₁ t₂ ht₁ h12 hNi hθcont.continuousOn hθS hAc hθ (hA t₁ t₂) hF

set_option maxHeartbeats 1000000 in
/-- The bound on the circle of radius 5/4 about 5/4 + i t, from ZB and linear constraints. -/
lemma sphere_bound (hZB : H2) {t : ℝ} (ht : 600 ≤ t) {a₀ a₁ Hh L V : ℝ}
    (hH : Hh = log (log (t + 5/4))) (hL : L = log ((t + 5/4)/(2*π)))
    (hV : V = log ((t - 5/4)^2/((t - 5/4)^2 - 4)))
    (h0 : Hh + V + L/2 ≤ a₀ + 5/4 * a₁) (h1 : Hh + V ≤ a₀ + 1/4 * a₁)
    (h2 : Hh ≤ a₀) (ha₁ : 0 ≤ a₁)
    (h3 : log (23/5) ≤ a₀ - 1/4 * a₁) (h4 : log 3 ≤ a₀ - 3/4 * a₁)
    (h5 : log (5/3) ≤ a₀ - 5/4 * a₁) :
    ∀ z ∈ Metric.sphere ((5/4 : ℂ) + t * Complex.I) (5/4),
      ‖riemannZeta z‖ ≤ exp (a₀ - a₁ * (z.re - ((5/4 : ℂ) + t * Complex.I).re)) := by
  intro z hz
  obtain ⟨hz1, hz2, hz3, hz4, hz5⟩ := hZB
  have hc : ((5/4 : ℂ) + t * Complex.I).re = 5/4 := by simp
  rw [hc]
  have hn : (z.re - 5/4)^2 + (z.im - t)^2 = 25/16 := by
    have h := mem_sphere_iff_norm.mp hz
    have h' := Complex.sq_norm (z - ((5/4 : ℂ) + t * Complex.I))
    rw [h, Complex.normSq_apply] at h'
    simp at h'
    nlinarith
  have hσ : 0 ≤ z.re ∧ z.re ≤ 5/2 := by
    constructor <;> nlinarith [sq_nonneg (z.im - t)]
  have hτ : t - 5/4 ≤ z.im ∧ z.im ≤ t + 5/4 := by
    constructor <;> nlinarith [sq_nonneg (z.re - 5/4)]
  have hz_eq : ((z.re : ℝ) : ℂ) + (z.im : ℝ) * Complex.I = z := Complex.re_add_im z
  have hτ50 : (50:ℝ) ≤ z.im := by linarith
  have hτ0 : (0:ℝ) < z.im := by linarith
  have hTp : (0:ℝ) < t + 5/4 := by linarith
  have hlogTp : 0 < log (t + 5/4) := Real.log_pos (by linarith)
  have hlogτ : log z.im ≤ log (t + 5/4) := Real.log_le_log hτ0 hτ.2
  rcases le_or_gt z.re 1 with hσ1 | hσ1
  · have hb := hz1 z.re z.im hσ.1 hσ1 hτ50
    rw [hz_eq] at hb
    have hTm : (598:ℝ) ≤ t - 5/4 := by linarith
    have hTm4 : (0:ℝ) < (t - 5/4)^2 - 4 := by nlinarith
    have hτ4 : (0:ℝ) < z.im^2 - 4 := by nlinarith
    have he : 0 ≤ (1 - z.re)/2 := by linarith
    have hbase : (0:ℝ) < (t + 5/4)/(2*π) := by positivity
    have key : z.im^2/(z.im^2 - 4) * (z.im/(2*π))^((1 - z.re)/2) * log z.im ≤
        exp (V + (1 - z.re)/2 * L + Hh) := by
      rw [Real.exp_add, Real.exp_add, hV, hL, hH, Real.exp_log (div_pos (by positivity) hTm4),
        Real.exp_log hlogTp, mul_comm ((1 - z.re)/2) (log _), ← Real.rpow_def_of_pos hbase]
      apply mul_le_mul _ hlogτ (Real.log_nonneg (by linarith)) (by positivity)
      apply mul_le_mul _ _ (by positivity) (div_nonneg (by positivity) hTm4.le)
      · rw [div_le_div_iff₀ hτ4 hTm4]
        nlinarith [mul_le_mul hτ.1 hτ.1 (by linarith) (by linarith)]
      · apply Real.rpow_le_rpow (by positivity) _ he
        apply div_le_div_of_nonneg_right hτ.2 (by positivity)
    have lin : V + (1 - z.re)/2 * L + Hh ≤ a₀ - a₁ * (z.re - 5/4) := by
      have p0 := mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℝ) ≤ 1 - z.re)
      have p1 := mul_le_mul_of_nonneg_left h1 hσ.1
      linarith
    exact hb.trans (key.trans (Real.exp_le_exp.mpr lin))
  · rcases lt_or_ge z.re (5/4) with hσ2 | hσ2
    · have hb := hz2 z hσ1.le hτ50
      have h6 : log z.im ≤ exp Hh := by rw [hH, Real.exp_log hlogTp]; exact hlogτ
      have lin : Hh ≤ a₀ - a₁ * (z.re - 5/4) := by
        have := mul_nonneg ha₁ (by linarith : (0:ℝ) ≤ 5/4 - z.re)
        linarith
      exact hb.trans (h6.trans (Real.exp_le_exp.mpr lin))
    · rcases lt_or_ge z.re (3/2) with hσ3 | hσ3
      · have hb := (hz3 z hσ2).2
        have h6 : (23/5 : ℝ) = exp (log (23/5)) := (Real.exp_log (by norm_num)).symm
        have lin : log (23/5) ≤ a₀ - a₁ * (z.re - 5/4) := by
          have := mul_nonneg ha₁ (by linarith : (0:ℝ) ≤ 3/2 - z.re)
          linarith
        rw [h6] at hb
        exact hb.trans (Real.exp_le_exp.mpr lin)
      · rcases lt_or_ge z.re 2 with hσ4 | hσ4
        · have hb := hz4 z hσ3
          have h6 : (3 : ℝ) = exp (log 3) := (Real.exp_log (by norm_num)).symm
          have lin : log 3 ≤ a₀ - a₁ * (z.re - 5/4) := by
            have := mul_nonneg ha₁ (by linarith : (0:ℝ) ≤ 2 - z.re)
            linarith
          rw [h6] at hb
          exact hb.trans (Real.exp_le_exp.mpr lin)
        · have hb := hz5 z hσ4
          have h6 : (5/3 : ℝ) = exp (log (5/3)) := (Real.exp_log (by norm_num)).symm
          have lin : log (5/3) ≤ a₀ - a₁ * (z.re - 5/4) := by
            have := mul_nonneg ha₁ (by linarith [hσ.2] : (0:ℝ) ≤ 5/2 - z.re)
            linarith
          rw [h6] at hb
          exact hb.trans (Real.exp_le_exp.mpr lin)

/-- HJ applied to zeta on the disc about 5/4 + i t. -/
lemma J_lower (hZB : H2) (hHJ : (∀ (f : ℂ → ℂ) (c : ℂ) (a₀ a₁ : ℝ),
 AnalyticOnNhd ℂ f (Metric.closedBall c (5/4)) → f c ≠ 0 →
 (∀ z ∈ Metric.sphere c (5/4), ‖f z‖ ≤ exp (a₀ - a₁ * (z.re - c.re))) →
 IntervalIntegrable (fun x : ℝ => log ‖f (c - x)‖) MeasureTheory.volume 0 (3/4) ∧
 3/4 * a₀ + 9/32 * a₁ - 5/2 * (a₀ - log ‖f c‖) ≤ ∫ x in (0:ℝ)..(3/4), log ‖f (c - x)‖)) {t : ℝ} (ht : 600 ≤ t) {a₀ a₁ : ℝ}
    (hsph : ∀ z ∈ Metric.sphere ((5/4 : ℂ) + t * Complex.I) (5/4),
      ‖riemannZeta z‖ ≤ exp (a₀ - a₁ * (z.re - ((5/4 : ℂ) + t * Complex.I).re))) :
    IntervalIntegrable (fun σ : ℝ => log ‖riemannZeta (σ + t * Complex.I)‖)
        MeasureTheory.volume (1/2) (5/4) ∧
      3/4 * a₀ + 9/32 * a₁ - 5/2 * (a₀ + log (23/5)) ≤
        ∫ σ in (1/2:ℝ)..(5/4), log ‖riemannZeta (σ + t * Complex.I)‖ := by
  have han : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall ((5/4 : ℂ) + t * Complex.I) (5/4)) := by
    intro z hz
    apply analyticOn_riemannZeta z
    intro h1
    rw [Set.mem_singleton_iff] at h1
    have h2 := Complex.abs_im_le_norm (z - ((5/4 : ℂ) + t * Complex.I))
    have h3 := mem_closedBall_iff_norm.mp hz
    rw [h1] at h2 h3
    simp at h2
    have := (abs_le.mp (h2.trans h3)).2
    linarith
  have hc0 : riemannZeta ((5/4 : ℂ) + t * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp; norm_num)
  obtain ⟨hint, hlow⟩ := hHJ riemannZeta ((5/4 : ℂ) + t * Complex.I) a₀ a₁ han hc0 hsph
  have hsub : ∀ x : ℝ, ((5/4 : ℂ) + t * Complex.I) - x = ((5/4 - x : ℝ) : ℂ) + t * Complex.I := by
    intro x; push_cast; ring
  have e : ∫ x in (0:ℝ)..(3/4), log ‖riemannZeta (((5/4 : ℂ) + t * Complex.I) - x)‖ =
      ∫ σ in (1/2:ℝ)..(5/4), log ‖riemannZeta (σ + t * Complex.I)‖ := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun σ : ℝ => log ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖) (5/4) (a := 0) (b := 3/4)
    simp only [hsub]
    rw [h]
    norm_num
  have hint2 : IntervalIntegrable (fun σ : ℝ => log ‖riemannZeta (σ + t * Complex.I)‖)
      MeasureTheory.volume (1/2) (5/4) := by
    have h := (hint.comp_sub_left (5/4)).symm
    have e2 : (fun x : ℝ => log ‖riemannZeta (((5/4 : ℂ) + t * Complex.I) - ((5/4 - x : ℝ) : ℂ))‖) =
        fun σ : ℝ => log ‖riemannZeta (σ + t * Complex.I)‖ := by
      funext x
      congr 3
      push_cast; ring
    rw [e2] at h
    convert h using 1 <;> norm_num
  refine ⟨hint2, ?_⟩
  rw [← e]
  have hlc : -log (23/5) ≤ log ‖riemannZeta ((5/4 : ℂ) + t * Complex.I)‖ := by
    have h := (hZB.2.2.1 ((5/4 : ℂ) + t * Complex.I) (by simp)).1
    have h' := Real.log_le_log (by norm_num) h
    rw [show (5/23 : ℝ) = (23/5)⁻¹ by norm_num, Real.log_inv] at h'
    exact h'
  linarith

set_option maxHeartbeats 1000000 in
/-- The upper bound for the horizontal integral, from ZB. -/
lemma J_upper (hZB : H2) {t : ℝ} (ht : 600 ≤ t)
    (hint : IntervalIntegrable (fun σ : ℝ => log ‖riemannZeta (σ + t * Complex.I)‖)
        MeasureTheory.volume (1/2) (5/4)) :
    ∫ σ in (1/2:ℝ)..(5/4), log ‖riemannZeta (σ + t * Complex.I)‖ ≤
      3/4 * (log (t^2/(t^2 - 4)) + log (log t)) + log (t/(2*π))/16 := by
  obtain ⟨hz1, hz2, -, -, -⟩ := hZB
  have ht0 : (0:ℝ) < t := by linarith
  have ht4 : (0:ℝ) < t^2 - 4 := by nlinarith
  have hlogt : 1 < log t := by
    rw [Real.lt_log_iff_exp_lt ht0]
    exact (Real.exp_one_lt_d9.trans (by norm_num)).trans_le ht
  have hV0 : 0 ≤ log (t^2/(t^2 - 4)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ ht4]; linarith
  have hH0 : 0 ≤ log (log t) := Real.log_nonneg hlogt.le
  have hbase : (1:ℝ) ≤ t/(2*π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four]
  have hL0 : 0 ≤ log (t/(2*π)) := Real.log_nonneg hbase
  have hi1 : IntervalIntegrable (fun σ : ℝ => log ‖riemannZeta (σ + t * Complex.I)‖)
      MeasureTheory.volume (1/2) 1 :=
    hint.mono_set (by rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)];
                      exact Set.Icc_subset_Icc le_rfl (by norm_num))
  have hi2 : IntervalIntegrable (fun σ : ℝ => log ‖riemannZeta (σ + t * Complex.I)‖)
      MeasureTheory.volume 1 (5/4) :=
    hint.mono_set (by rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)];
                      exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hA : ∫ σ in (1/2:ℝ)..1, log ‖riemannZeta (σ + t * Complex.I)‖ ≤
      ∫ σ in (1/2:ℝ)..1, (log (t^2/(t^2 - 4)) + log (log t) + log (t/(2*π))/2 - log (t/(2*π))/2 * σ) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hi1 (by apply Continuous.intervalIntegrable; fun_prop)
    intro σ hσ
    by_cases hzero : riemannZeta (σ + t * Complex.I) = 0
    · rw [hzero, norm_zero, Real.log_zero]
      nlinarith [hσ.2]
    · have hb := hz1 σ t (by linarith [hσ.1]) hσ.2 (by linarith)
      have hpos : 0 < ‖riemannZeta (σ + t * Complex.I)‖ := norm_pos_iff.mpr hzero
      have h := Real.log_le_log hpos hb
      have hrp : 0 < (t/(2*π))^((1 - σ)/2) := Real.rpow_pos_of_pos (by positivity) _
      rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by positivity) hrp.ne',
        Real.log_rpow (by positivity)] at h
      linarith
  have hB : ∫ σ in (1:ℝ)..(5/4), log ‖riemannZeta (σ + t * Complex.I)‖ ≤
      ∫ σ in (1:ℝ)..(5/4), log (log t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hi2 intervalIntegrable_const
    intro σ hσ
    by_cases hzero : riemannZeta (σ + t * Complex.I) = 0
    · rw [hzero, norm_zero, Real.log_zero]; exact hH0
    · have hb := hz2 (σ + t * Complex.I) (by simpa using hσ.1) (by simp; linarith)
      have hpos : 0 < ‖riemannZeta (σ + t * Complex.I)‖ := norm_pos_iff.mpr hzero
      have h := Real.log_le_log hpos hb
      simpa using h
  have eA : ∫ σ in (1/2:ℝ)..1, (log (t^2/(t^2 - 4)) + log (log t) + log (t/(2*π))/2 - log (t/(2*π))/2 * σ) =
      (log (t^2/(t^2 - 4)) + log (log t))/2 + log (t/(2*π))/16 := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]
    ring
  have eB : ∫ σ in (1:ℝ)..(5/4), log (log t) = log (log t)/4 := by
    rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  rw [eA] at hA
  rw [eB] at hB
  linarith

lemma log_23_5 : log (23/5 : ℝ) ≤ 153/100 := by
  have he := Real.sum_le_exp_of_nonneg (x := (153/100 : ℝ)) (by norm_num) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith

lemma log_5_3 : 1/2 ≤ log (5/3 : ℝ) ∧ log (5/3 : ℝ) ≤ 13/25 := by
  constructor
  · have he := Real.exp_bound' (x := (1/2 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith
  · have he := Real.sum_le_exp_of_nonneg (x := (13/25 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith

set_option maxHeartbeats 1000000 in
/-- Both bounds for the horizontal integral in the form `a + b log t`. -/
lemma J_bounds (hZB : H2) (hHJ : (∀ (f : ℂ → ℂ) (c : ℂ) (a₀ a₁ : ℝ),
 AnalyticOnNhd ℂ f (Metric.closedBall c (5/4)) → f c ≠ 0 →
 (∀ z ∈ Metric.sphere c (5/4), ‖f z‖ ≤ exp (a₀ - a₁ * (z.re - c.re))) →
 IntervalIntegrable (fun x : ℝ => log ‖f (c - x)‖) MeasureTheory.volume 0 (3/4) ∧
 3/4 * a₀ + 9/32 * a₁ - 5/2 * (a₀ - log ‖f c‖) ≤ ∫ x in (0:ℝ)..(3/4), log ‖f (c - x)‖)) {t : ℝ} (ht : 600 ≤ t) :
    -(458/100 + 671/1440 * log t) ≤ ∫ σ in (1/2:ℝ)..(5/4), log ‖riemannZeta (σ + t * Complex.I)‖ ∧
    ∫ σ in (1/2:ℝ)..(5/4), log ‖riemannZeta (σ + t * Complex.I)‖ ≤ 79/100 + 7/48 * log t := by
  have ht0 : (0:ℝ) < t := by linarith
  have hl2lo := Real.log_two_gt_d9
  have hl2hi := Real.log_two_lt_d9
  have hl3lo := Real.log_three_gt_d9
  have hl3hi := Real.log_three_lt_d9
  have h235 := log_23_5
  obtain ⟨hcvlo, hcvhi⟩ := log_5_3
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  -- y' = log t, y = log (t + 5/4)
  have hy'6 : 9 * log 2 ≤ log t := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 512) (by linarith : (512:ℝ) ≤ t)
    rw [show (512:ℝ) = 2^9 by norm_num, Real.log_pow] at h
    push_cast at h; exact h
  have hyy' : log t ≤ log (t + 5/4) := Real.log_le_log ht0 (by linarith)
  have hy_up : log (t + 5/4) ≤ log t + 1/480 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0:ℝ) < t + 5/4) ht0)
    rw [Real.log_div (by linarith) ht0.ne'] at h
    have h2 : (t + 5/4)/t - 1 ≤ 1/480 := by
      rw [div_sub_one ht0.ne', div_le_div_iff₀ ht0 (by norm_num)]; linarith
    linarith
  -- log (2π)
  have hlogπlo : log 3 ≤ log π := Real.log_le_log (by norm_num) hπ3.le
  have hlogπhi : log π ≤ 2 * log 2 := by
    have h := Real.log_le_log Real.pi_pos hπ4.le
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h
    push_cast at h; exact h
  have hL_eq : ∀ x : ℝ, 0 < x → log (x/(2*π)) = log x - log 2 - log π := by
    intro x hx
    rw [Real.log_div hx.ne' (by positivity), Real.log_mul (by norm_num) Real.pi_ne_zero]; ring
  -- tangent bounds for log
  have htan : ∀ y y₀ : ℝ, 0 < y → 0 < y₀ → log y ≤ y/y₀ + log y₀ - 1 := by
    intro y y₀ hy hy₀
    have h := Real.log_le_sub_one_of_pos (div_pos hy hy₀)
    rw [Real.log_div hy.ne' hy₀.ne'] at h
    linarith
  have hlog9 : log (9:ℝ) = 2 * log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog4 : log (4:ℝ) = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
  have hy'pos : 0 < log t := by linarith
  have hypos : 0 < log (t + 5/4) := by linarith
  -- V bounds
  have hVb : ∀ x : ℝ, 598 ≤ x → 0 ≤ log (x^2/(x^2 - 4)) ∧ log (x^2/(x^2 - 4)) ≤ 1/80000 := by
    intro x hx
    have hx4 : (0:ℝ) < x^2 - 4 := by nlinarith
    constructor
    · apply Real.log_nonneg
      rw [le_div_iff₀ hx4]; linarith
    · have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0:ℝ) < x^2) hx4)
      have h2 : x^2/(x^2 - 4) - 1 ≤ 1/80000 := by
        rw [div_sub_one hx4.ne', div_le_div_iff₀ hx4 (by norm_num)]; nlinarith
      linarith
  -- the constants for HJ
  obtain ⟨Hh, hHh⟩ : ∃ Hh : ℝ, Hh = log (log (t + 5/4)) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = log ((t + 5/4)/(2*π)) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = log ((t - 5/4)^2/((t - 5/4)^2 - 4)) := ⟨_, rfl⟩
  obtain ⟨cv, hcv⟩ : ∃ cv : ℝ, cv = log (5/3) := ⟨_, rfl⟩
  obtain ⟨hV0, hV1⟩ := hVb (t - 5/4) (by linarith)
  rw [← hV] at hV0 hV1
  rw [← hcv] at hcvlo hcvhi
  have hLval : L = log (t + 5/4) - log 2 - log π := by rw [hL]; exact hL_eq _ (by linarith)
  have hH9 : Hh ≤ log (t + 5/4)/9 + 2 * log 3 - 1 := by
    rw [hHh, ← hlog9]; exact htan _ 9 hypos (by norm_num)
  have hH4 : Hh ≤ log (t + 5/4)/4 + 2 * log 2 - 1 := by
    rw [hHh, ← hlog4]; exact htan _ 4 hypos (by norm_num)
  have hHlo : log 2 + log 3 ≤ Hh := by
    rw [hHh, ← Real.log_mul (by norm_num) (by norm_num)]
    apply Real.log_le_log (by norm_num)
    linarith
  have hHL : Hh ≤ L/2 + 1/2 := by rw [hLval]; linarith
  have hLlo : 6 * log 2 ≤ L := by rw [hLval]; linarith
  have hsph := sphere_bound hZB ht (a₀ := (Hh + V + L/2 + cv)/2) (a₁ := (Hh + V + L/2 - cv) * (2/5))
    hHh hL hV (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by rw [← hcv]; linarith)
  obtain ⟨hint, hlow⟩ := J_lower hZB hHJ ht hsph
  have hup := J_upper hZB ht hint
  obtain ⟨hV0', hV1'⟩ := hVb t (by linarith)
  have hH9' : log (log t) ≤ log t/9 + 2 * log 3 - 1 := by
    rw [← hlog9]; exact htan _ 9 hy'pos (by norm_num)
  have hL' : log (t/(2*π)) = log t - log 2 - log π := hL_eq t ht0
  constructor
  · linarith
  · linarith

theorem main_tur : H1 → H2 → (∀ (f : ℂ → ℂ) (c : ℂ) (a₀ a₁ : ℝ),
 AnalyticOnNhd ℂ f (Metric.closedBall c (5/4)) → f c ≠ 0 →
 (∀ z ∈ Metric.sphere c (5/4), ‖f z‖ ≤ exp (a₀ - a₁ * (z.re - c.re))) →
 IntervalIntegrable (fun x : ℝ => log ‖f (c - x)‖) MeasureTheory.volume 0 (3/4) ∧
 3/4 * a₀ + 9/32 * a₁ - 5/2 * (a₀ - log ‖f c‖) ≤ ∫ x in (0:ℝ)..(3/4), log ‖f (c - x)‖) → H4 →
    ((∀ t₁ t₂ : ℝ, 600 ≤ t₁ → t₁ < t₂ →
 |∫ t in t₁..t₂,
 ((∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0)
 - ((t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t))/π + 1))| ≤ 3 + 1/5 * log t₂) ∧
 (∃ (m : ℕ) (τ : ℕ → ℚ), (∀ i : ℕ, i < m → τ i < τ (i+1)) ∧ τ 0 = 15000000 ∧
 τ m ≤ 15000040 ∧
 (∀ i : ℕ, i ≤ m →
 let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(32672085+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))) ∧
 (1852:ℚ) ≤ ∑ i ∈ Finset.Icc 1 m, (15000040 - τ i))) := by
  intro hIN hZB hHJ hTAIL
  obtain ⟨hCNT, hTH, hAL, hINT⟩ := hIN
  have hLW := lw hCNT hTH hAL hINT
  refine And.intro ?_ hTAIL
  intro t₁ t₂ ht₁ h12
  have hπ : 0 < π := Real.pi_pos
  have hπ3 := Real.pi_gt_d2
  have h := hLW t₁ t₂ ht₁ h12
  obtain ⟨hlo1, hup1⟩ := J_bounds hZB hHJ ht₁
  obtain ⟨hlo2, hup2⟩ := J_bounds hZB hHJ (ht₁.trans h12.le)
  have hlog12 : log t₁ ≤ log t₂ := Real.log_le_log (by linarith) h12.le
  have hlog1 : 0 ≤ log t₁ := Real.log_nonneg (by linarith)
  have hJ : |(∫ σ in (1/2:ℝ)..(5/4), log ‖riemannZeta (σ + t₂ * Complex.I)‖)
      - ∫ σ in (1/2:ℝ)..(5/4), log ‖riemannZeta (σ + t₁ * Complex.I)‖| ≤
      3 * π - 331/100 + π/5 * log t₂ := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_le] at h hJ ⊢
  have hdiv : ∀ x : ℝ, x / π * π = x := fun x => div_mul_cancel₀ x hπ.ne'
  have e1 : (3 * π - 331/100 + π/5 * log t₂)/π = 3 - 331/(100*π) + 1/5 * log t₂ := by
    field_simp
  have hJ1 := div_le_div_of_nonneg_right hJ.1 hπ.le
  have hJ2 := div_le_div_of_nonneg_right hJ.2 hπ.le
  rw [e1] at hJ2
  rw [neg_div, e1] at hJ1
  constructor <;> linarith

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨h3a, h3b⟩ := h3
  exact And.intro (main_tur h1 h2 h3a h4) h3b

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2_H3_R1
