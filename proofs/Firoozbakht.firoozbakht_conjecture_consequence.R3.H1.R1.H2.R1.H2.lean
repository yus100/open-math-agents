import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H2_R1
import Mathlib

/-! MORDELL, MOMENTS and M1: the Gaussian over sine integral on the line through `N + 1/2` in closed form and its
third derivative in the saddle parameter (namespace `MordellPart`), and the Mordell integral with a linear term
on the line through `1/2` (namespace `LinearPart`). Both parts use the strip lemma for lines of direction `1+i`
with one simple pole, pasted in each. Each part is proved against a local copy of its statement. -/

namespace MordellPart

section
open Real
/-- The statement proved in this part, as in the hypothesis it belongs to. -/
def Statement : Prop := (∀ (a : ℝ) (N : ℕ), cos (2*π*a) ≠ 0 →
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
            / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) a / (96*π^2))
end

section
/- MORDELL: the integral of `e^(2 pi i (x - a)^2) / (2 i sin(pi x))` over the line
`x = N + 1/2 + (1+i) y` in closed form. Two relations determine it: half shifts of `a` reduce a
combination to a Gaussian integral, and the unit shift of the line crosses the pole at `N + 1`.
The strip lemma (namespace `RSS`) is shared by several steps of this tree and pasted unchanged. -/

namespace RSS

open Complex Filter Topology MeasureTheory Set
open scoped Real

/- ### Rectangle integrals -/

lemma rect_zero (f : ℂ → ℂ) (a₁ a₂ b₁ b₂ : ℝ) (h1 : a₁ ≤ a₂) (h2 : b₁ ≤ b₂)
    (H : DifferentiableOn ℂ f (Icc a₁ a₂ ×ℂ Icc b₁ b₂)) :
    (∫ x : ℝ in a₁..a₂, f (x + b₁ * I)) - (∫ x : ℝ in a₁..a₂, f (x + b₂ * I)) +
      I • (∫ y : ℝ in b₁..b₂, f (a₂ + y * I)) - I • (∫ y : ℝ in b₁..b₂, f (a₁ + y * I)) = 0 := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f (a₁ + b₁ * I) (a₂ + b₂ * I)
    (by simpa [uIcc_of_le h1, uIcc_of_le h2] using H)
  simpa using h

lemma log_neg_of_im_pos {w : ℂ} (h : 0 < w.im) : log (-w) = log w - π * I := by
  rw [log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos h]; push_cast; ring

lemma log_neg_of_im_neg {w : ℂ} (h : w.im < 0) : log (-w) = log w + π * I := by
  rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h]; push_cast; ring

lemma int_inv_line (γ δ : ℂ) (hδ : δ ≠ 0) (b₁ b₂ : ℝ) (h : ∀ y : ℝ, γ + δ * y ∈ slitPlane) :
    ∫ y : ℝ in b₁..b₂, (γ + δ * y)⁻¹ = (log (γ + δ * b₂) - log (γ + δ * b₁)) / δ := by
  have hd : ∀ y ∈ uIcc b₁ b₂, HasDerivAt (fun y : ℝ => log (γ + δ * y) / δ) ((γ + δ * y)⁻¹) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => γ + δ * (y:ℂ)) δ y := by
      have := ((hasDerivAt_id y).ofReal_comp.const_mul δ).const_add γ
      simpa using this
    have h2 := (h1.clog_real (h y)).div_const δ
    have hne : γ + δ * (y:ℂ) ≠ 0 := slitPlane_ne_zero (h y)
    have e : δ / (γ + δ * (y:ℂ)) / δ = (γ + δ * (y:ℂ))⁻¹ := by field_simp
    rw [e] at h2
    exact h2
  have hint : IntervalIntegrable (fun y : ℝ => (γ + δ * y)⁻¹) volume b₁ b₂ := by
    apply Continuous.intervalIntegrable
    apply Continuous.inv₀ (by fun_prop)
    intro y
    exact slitPlane_ne_zero (h y)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

lemma rect_inv (x₀ y₀ A h₁ h₂ : ℝ) (hA : 0 < A) (h₁pos : 0 < h₁) (h₂pos : 0 < h₂) :
    (∫ x : ℝ in (x₀ - A)..(x₀ + A), ((x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I - (x₀ + y₀ * I))⁻¹)
    - (∫ x : ℝ in (x₀ - A)..(x₀ + A), ((x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I - (x₀ + y₀ * I))⁻¹)
    + I • (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), (((x₀ + A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I))⁻¹)
    - I • (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), (((x₀ - A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I))⁻¹)
    = 2 * π * I := by
  -- bottom
  have hB : (∫ x : ℝ in (x₀ - A)..(x₀ + A), ((x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I - (x₀ + y₀ * I))⁻¹)
      = log (A - h₂ * I) - log (-(A + h₂ * I)) := by
    have h := int_inv_line (-(x₀:ℂ) - h₂ * I) 1 one_ne_zero (x₀ - A) (x₀ + A) (by
      intro y; rw [mem_slitPlane_iff]; right; simp; exact h₂pos.ne')
    have e : ∀ x : ℝ, ((x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I - (x₀ + y₀ * I))⁻¹
        = (-(x₀:ℂ) - h₂ * I + 1 * x)⁻¹ := by
      intro x; congr 1; push_cast; ring
    simp only [e]
    rw [h]
    simp only [div_one]
    congr 2 <;> (push_cast; ring)
  have hT : (∫ x : ℝ in (x₀ - A)..(x₀ + A), ((x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I - (x₀ + y₀ * I))⁻¹)
      = log (A + h₁ * I) - log (-(A - h₁ * I)) := by
    have h := int_inv_line (-(x₀:ℂ) + h₁ * I) 1 one_ne_zero (x₀ - A) (x₀ + A) (by
      intro y; rw [mem_slitPlane_iff]; right; simp; exact h₁pos.ne')
    have e : ∀ x : ℝ, ((x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I - (x₀ + y₀ * I))⁻¹
        = (-(x₀:ℂ) + h₁ * I + 1 * x)⁻¹ := by
      intro x; congr 1; push_cast; ring
    simp only [e]
    rw [h]
    simp only [div_one]
    congr 2 <;> (push_cast; ring)
  have hR : (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), (((x₀ + A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I))⁻¹)
      = (log (A + h₁ * I) - log (A - h₂ * I)) / I := by
    have h := int_inv_line ((A:ℂ) - y₀ * I) I I_ne_zero (y₀ - h₂) (y₀ + h₁) (by
      intro y; rw [mem_slitPlane_iff]; left; simp; exact hA)
    have e : ∀ y : ℝ, (((x₀ + A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I))⁻¹
        = ((A:ℂ) - y₀ * I + I * y)⁻¹ := by
      intro y; congr 1; push_cast; ring
    simp only [e]
    rw [h]
    congr 3 <;> (push_cast; ring)
  have hL : (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), (((x₀ - A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I))⁻¹)
      = (log (A - h₁ * I) - log (A + h₂ * I)) / I := by
    have h := int_inv_line ((A:ℂ) + y₀ * I) (-I) (neg_ne_zero.mpr I_ne_zero) (y₀ - h₂) (y₀ + h₁) (by
      intro y; rw [mem_slitPlane_iff]; left; simp; exact hA)
    have e : ∀ y : ℝ, (((x₀ - A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I))⁻¹
        = -((A:ℂ) + y₀ * I + (-I) * y)⁻¹ := by
      intro y; rw [neg_inv]; congr 1; push_cast; ring
    simp only [e]
    rw [intervalIntegral.integral_neg, h]
    have e1 : (A:ℂ) + y₀ * I + -I * ((y₀ + h₁ : ℝ) : ℂ) = A - h₁ * I := by push_cast; ring
    have e2 : (A:ℂ) + y₀ * I + -I * ((y₀ - h₂ : ℝ) : ℂ) = A + h₂ * I := by push_cast; ring
    rw [e1, e2]
    field_simp
  rw [hB, hT, hR, hL]
  have l1 : log (-((A:ℂ) + h₂ * I)) = log ((A:ℂ) + h₂ * I) - π * I :=
    log_neg_of_im_pos (by simp; exact h₂pos)
  have l2 : log (-((A:ℂ) - h₁ * I)) = log ((A:ℂ) - h₁ * I) + π * I :=
    log_neg_of_im_neg (by simp; exact h₁pos)
  rw [l1, l2, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- Boundary integral of `g z / (z - z₀)` over a rectangle centred horizontally at `z₀`. -/
lemma rect_pole (g : ℂ → ℂ) (x₀ y₀ A h₁ h₂ : ℝ) (hA : 0 < A) (h₁pos : 0 < h₁) (h₂pos : 0 < h₂)
    (hg : DifferentiableOn ℂ g (Icc (x₀ - A) (x₀ + A) ×ℂ Icc (y₀ - h₂) (y₀ + h₁))) :
    (∫ x : ℝ in (x₀ - A)..(x₀ + A), g (x + ((y₀ - h₂ : ℝ) : ℂ) * I) /
        ((x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I - (x₀ + y₀ * I)))
    - (∫ x : ℝ in (x₀ - A)..(x₀ + A), g (x + ((y₀ + h₁ : ℝ) : ℂ) * I) /
        ((x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I - (x₀ + y₀ * I)))
    + I • (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), g (((x₀ + A : ℝ) : ℂ) + y * I) /
        (((x₀ + A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I)))
    - I • (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), g (((x₀ - A : ℝ) : ℂ) + y * I) /
        (((x₀ - A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I)))
    = 2 * π * I * g (x₀ + y₀ * I) := by
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, z₀ = x₀ + y₀ * I := ⟨_, rfl⟩
  rw [← hz₀]
  have hz₀re : z₀.re = x₀ := by rw [hz₀]; simp
  have hz₀im : z₀.im = y₀ := by rw [hz₀]; simp
  have hnhds : (Icc (x₀ - A) (x₀ + A) ×ℂ Icc (y₀ - h₂) (y₀ + h₁)) ∈ 𝓝 z₀ := by
    have ho : IsOpen (Ioo (x₀ - A) (x₀ + A) ×ℂ Ioo (y₀ - h₂) (y₀ + h₁)) :=
      isOpen_Ioo.reProdIm isOpen_Ioo
    have hmem : z₀ ∈ (Ioo (x₀ - A) (x₀ + A) ×ℂ Ioo (y₀ - h₂) (y₀ + h₁)) := by
      rw [mem_reProdIm, hz₀re, hz₀im]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    refine mem_of_superset (ho.mem_nhds hmem) ?_
    exact reProdIm_subset_iff'.mpr (Or.inl ⟨Ioo_subset_Icc_self, Ioo_subset_Icc_self⟩)
  have hd : DifferentiableOn ℂ (dslope g z₀)
      (Icc (x₀ - A) (x₀ + A) ×ℂ Icc (y₀ - h₂) (y₀ + h₁)) :=
    (differentiableOn_dslope hnhds).mpr hg
  have hcont := hd.continuousOn
  have h0 := rect_zero (dslope g z₀) (x₀ - A) (x₀ + A) (y₀ - h₂) (y₀ + h₁)
    (by linarith) (by linarith) hd
  have h1 := rect_inv x₀ y₀ A h₁ h₂ hA h₁pos h₂pos
  rw [← hz₀] at h1
  -- pointwise decomposition
  have key : ∀ z : ℂ, z ≠ z₀ → g z / (z - z₀) = dslope g z₀ z + g z₀ * (z - z₀)⁻¹ := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    have : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    field_simp
    ring
  -- the four sides avoid z₀
  have nB : ∀ x : ℝ, (x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I ≠ z₀ := by
    intro x h; have := congrArg im h; simp [hz₀im] at this; linarith
  have nT : ∀ x : ℝ, (x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I ≠ z₀ := by
    intro x h; have := congrArg im h; simp [hz₀im] at this; linarith
  have nR : ∀ y : ℝ, (((x₀ + A : ℝ) : ℂ)) + y * I ≠ z₀ := by
    intro y h; have := congrArg re h; simp [hz₀re] at this; linarith
  have nL : ∀ y : ℝ, (((x₀ - A : ℝ) : ℂ)) + y * I ≠ z₀ := by
    intro y h; have := congrArg re h; simp [hz₀re] at this; linarith
  -- continuity of dslope along the sides
  have cB : ContinuousOn (fun x : ℝ => dslope g z₀ ((x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I))
      (uIcc (x₀ - A) (x₀ + A)) := by
    apply hcont.comp (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    rw [mem_reProdIm]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨hx, ⟨by linarith, by linarith⟩⟩
  have cT : ContinuousOn (fun x : ℝ => dslope g z₀ ((x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I))
      (uIcc (x₀ - A) (x₀ + A)) := by
    apply hcont.comp (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    rw [mem_reProdIm]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨hx, ⟨by linarith, by linarith⟩⟩
  have cR : ContinuousOn (fun y : ℝ => dslope g z₀ ((((x₀ + A : ℝ) : ℂ)) + y * I))
      (uIcc (y₀ - h₂) (y₀ + h₁)) := by
    apply hcont.comp (by fun_prop)
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    rw [mem_reProdIm]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨⟨by linarith, by linarith⟩, hy⟩
  have cL : ContinuousOn (fun y : ℝ => dslope g z₀ ((((x₀ - A : ℝ) : ℂ)) + y * I))
      (uIcc (y₀ - h₂) (y₀ + h₁)) := by
    apply hcont.comp (by fun_prop)
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    rw [mem_reProdIm]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨⟨by linarith, by linarith⟩, hy⟩
  -- continuity of the inverse along the sides
  have iB : Continuous (fun x : ℝ => g z₀ * ((x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I - z₀)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun x => sub_ne_zero.mpr (nB x)))
  have iT : Continuous (fun x : ℝ => g z₀ * ((x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I - z₀)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun x => sub_ne_zero.mpr (nT x)))
  have iR : Continuous (fun y : ℝ => g z₀ * ((((x₀ + A : ℝ) : ℂ)) + y * I - z₀)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y => sub_ne_zero.mpr (nR y)))
  have iL : Continuous (fun y : ℝ => g z₀ * ((((x₀ - A : ℝ) : ℂ)) + y * I - z₀)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y => sub_ne_zero.mpr (nL y)))
  simp only [fun x : ℝ => key _ (nB x), fun x : ℝ => key _ (nT x), fun y : ℝ => key _ (nR y),
    fun y : ℝ => key _ (nL y)]
  rw [intervalIntegral.integral_add cB.intervalIntegrable (iB.intervalIntegrable _ _),
    intervalIntegral.integral_add cT.intervalIntegrable (iT.intervalIntegrable _ _),
    intervalIntegral.integral_add cR.intervalIntegrable (iR.intervalIntegrable _ _),
    intervalIntegral.integral_add cL.intervalIntegrable (iL.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul] at h0 h1 ⊢
  linear_combination h0 + g z₀ * h1

/- ### From rectangles to full lines -/

lemma strip_limit (F : ℂ → ℂ) (x₀ b₁ b₂ : ℝ) (κ : ℂ)
    (hrect : ∀ᶠ A : ℝ in atTop,
      (∫ x : ℝ in (x₀ - A)..(x₀ + A), F (x + b₁ * I))
      - (∫ x : ℝ in (x₀ - A)..(x₀ + A), F (x + b₂ * I))
      + I • (∫ y : ℝ in b₁..b₂, F (((x₀ + A : ℝ) : ℂ) + y * I))
      - I • (∫ y : ℝ in b₁..b₂, F (((x₀ - A : ℝ) : ℂ) + y * I)) = κ)
    (hi₁ : Integrable (fun x : ℝ => F (x + b₁ * I)))
    (hi₂ : Integrable (fun x : ℝ => F (x + b₂ * I)))
    (φ : ℝ → ℝ) (hφ : Tendsto φ atTop (𝓝 0))
    (hR : ∀ᶠ A : ℝ in atTop, ∀ y ∈ uIcc b₁ b₂, ‖F (((x₀ + A : ℝ) : ℂ) + y * I)‖ ≤ φ A)
    (hL : ∀ᶠ A : ℝ in atTop, ∀ y ∈ uIcc b₁ b₂, ‖F (((x₀ - A : ℝ) : ℂ) + y * I)‖ ≤ φ A) :
    (∫ x : ℝ, F (x + b₁ * I)) - (∫ x : ℝ, F (x + b₂ * I)) = κ := by
  have ha : Tendsto (fun A : ℝ => x₀ - A) atTop atBot :=
    tendsto_atBot_add_const_left atTop x₀ tendsto_neg_atTop_atBot
  have hb : Tendsto (fun A : ℝ => x₀ + A) atTop atTop :=
    tendsto_atTop_add_const_left atTop x₀ tendsto_id
  have t1 := intervalIntegral_tendsto_integral hi₁ ha hb
  have t2 := intervalIntegral_tendsto_integral hi₂ ha hb
  have hφ' : Tendsto (fun A : ℝ => φ A * |b₂ - b₁|) atTop (𝓝 0) := by
    simpa using hφ.mul_const (|b₂ - b₁|)
  have t3 : Tendsto (fun A : ℝ => ∫ y : ℝ in b₁..b₂, F (((x₀ + A : ℝ) : ℂ) + y * I)) atTop
      (𝓝 0) := by
    apply squeeze_zero_norm' _ hφ'
    filter_upwards [hR] with A hA
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    exact hA y (uIoc_subset_uIcc hy)
  have t4 : Tendsto (fun A : ℝ => ∫ y : ℝ in b₁..b₂, F (((x₀ - A : ℝ) : ℂ) + y * I)) atTop
      (𝓝 0) := by
    apply squeeze_zero_norm' _ hφ'
    filter_upwards [hL] with A hA
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    exact hA y (uIoc_subset_uIcc hy)
  have t5 := ((t1.sub t2).add (t3.const_smul I)).sub (t4.const_smul I)
  simp only [smul_zero, add_zero, sub_zero] at t5
  have t6 : Tendsto (fun _ : ℝ => κ) atTop
      (𝓝 ((∫ x : ℝ, F (x + b₁ * I)) - (∫ x : ℝ, F (x + b₂ * I)))) := by
    refine t5.congr' ?_
    filter_upwards [hrect] with A hA
    exact hA
  exact (tendsto_nhds_unique tendsto_const_nhds t6).symm

/-- Cauchy for a rectangle: continuous on the closed rectangle, differentiable inside. -/
lemma rect_zero_cont (f : ℂ → ℂ) (a₁ a₂ b₁ b₂ : ℝ) (h1 : a₁ ≤ a₂) (h2 : b₁ ≤ b₂)
    (Hc : ContinuousOn f (Icc a₁ a₂ ×ℂ Icc b₁ b₂))
    (Hd : ∀ z ∈ Ioo a₁ a₂ ×ℂ Ioo b₁ b₂, DifferentiableAt ℂ f z) :
    (∫ x : ℝ in a₁..a₂, f (x + b₁ * I)) - (∫ x : ℝ in a₁..a₂, f (x + b₂ * I)) +
      I • (∫ y : ℝ in b₁..b₂, f (a₂ + y * I)) - I • (∫ y : ℝ in b₁..b₂, f (a₁ + y * I)) = 0 := by
  have h := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f
    (a₁ + b₁ * I) (a₂ + b₂ * I) ∅ countable_empty
    (by simpa [uIcc_of_le h1, uIcc_of_le h2] using Hc)
    (by simpa [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2] using Hd)
  simpa using h

/- ### The kernel `2 i sin(π x)` -/

lemma two_I_sin_eq (x : ℂ) :
    2*I*sin (π*x) = cexp (π * I * x) - cexp (-(π * I * x)) := by
  have e1 : -((π:ℂ) * x) * I = -(π * I * x) := by ring
  have e2 : ((π:ℂ) * x) * I = π * I * x := by ring
  rw [Complex.sin, e1, e2]
  linear_combination (cexp (-(π * I * x)) - cexp (π * I * x)) * I_sq

lemma two_I_sin_eq_zero_iff (x : ℂ) : 2*I*sin (π*x) = 0 ↔ ∃ m : ℤ, x = m := by
  have h2 : (2*I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_eq_zero, or_iff_right h2, Complex.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, mul_left_cancel₀ hpi (by rw [hk]; ring)⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩

lemma norm_two_I_sin_ge (x : ℂ) :
    Real.exp (π * |x.im|) - Real.exp (-(π * |x.im|)) ≤ ‖2*I*sin (π*x)‖ := by
  rw [two_I_sin_eq]
  have h1 : ‖cexp (π * I * x)‖ = Real.exp (-(π * x.im)) := by
    rw [norm_exp]; congr 1; simp
  have h2 : ‖cexp (-(π * I * x))‖ = Real.exp (π * x.im) := by
    rw [norm_exp]; congr 1; simp
  rcases le_total 0 x.im with h | h
  · rw [abs_of_nonneg h]
    have := norm_sub_norm_le (cexp (-(π * I * x))) (cexp (π * I * x))
    rw [h1, h2, norm_sub_rev] at this
    exact this
  · rw [abs_of_nonpos h]
    have := norm_sub_norm_le (cexp (π * I * x)) (cexp (-(π * I * x)))
    rw [h1, h2] at this
    have e : π * -x.im = -(π * x.im) := by ring
    rw [e, neg_neg]
    exact this

lemma one_le_norm_two_I_sin {x : ℂ} (h : 1/2 ≤ |x.im|) : 1 ≤ ‖2*I*sin (π*x)‖ := by
  refine le_trans ?_ (norm_two_I_sin_ge x)
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have h1 : (1 : ℝ) ≤ π * |x.im| := by nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp (π * |x.im|) := by
    have := Real.add_one_le_exp (π * |x.im|)
    linarith
  have h3 : Real.exp (-(π * |x.im|)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    linarith
  linarith

/- ### The line `x = c + (1+i) y` -/

lemma line_re (c y : ℝ) : ((c:ℂ) + (1+I)*y).re = c + y := by simp

lemma line_im (c y : ℝ) : ((c:ℂ) + (1+I)*y).im = y := by simp

lemma line_kernel_ne_zero {c : ℝ} (hc : ∀ m : ℤ, c ≠ m) (y : ℝ) :
    2*I*sin (π*((c:ℂ) + (1+I)*y)) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := (two_I_sin_eq_zero_iff _).mp h
  have h1 := congrArg im hm
  rw [line_im] at h1
  have hy : y = 0 := by simpa using h1
  rw [hy] at hm
  have h2 := congrArg re hm
  simp at h2
  exact hc m h2

lemma norm_one_add_I_le : ‖(1:ℂ)+I‖ ≤ 2 := by
  calc ‖(1:ℂ)+I‖ ≤ ‖(1:ℂ)‖ + ‖I‖ := norm_add_le _ _
    _ = 2 := by rw [norm_one, norm_I]; norm_num

/- ### Gaussian bounds -/

lemma gauss_le_lin {κ : ℝ} (hκ : 0 < κ) (B y : ℝ) :
    -κ*y^2 + B*|y| ≤ (B+1)^2/(4*κ) - |y| := by
  have ht : y^2 = |y|^2 := (sq_abs y).symm
  rw [ht]
  generalize |y| = t
  have h : (B+1)^2/(4*κ) - t - (-κ*t^2 + B*t) = (2*κ*t - (B+1))^2/(4*κ) := by
    field_simp; ring
  have h2 : 0 ≤ (2*κ*t - (B+1))^2/(4*κ) := by positivity
  linarith

lemma gauss_le_sq {κ : ℝ} (hκ : 0 < κ) (B y : ℝ) :
    -κ*y^2 + B*|y| ≤ B^2/(2*κ) + -(κ/2)*y^2 := by
  have ht : y^2 = |y|^2 := (sq_abs y).symm
  rw [ht]
  generalize |y| = t
  have h : B^2/(2*κ) + -(κ/2)*t^2 - (-κ*t^2 + B*t) = (κ*t - B)^2/(2*κ) := by
    field_simp; ring
  have h2 : 0 ≤ (κ*t - B)^2/(2*κ) := by positivity
  linarith

/-- A continuous function with a Gaussian bound outside a bounded set is integrable. -/
lemma integrable_of_tail {f : ℝ → ℂ} {C κ B R : ℝ} (hκ : 0 < κ) (hf : Continuous f)
    (hbd : ∀ y : ℝ, R ≤ |y| → ‖f y‖ ≤ C * Real.exp (-κ*y^2 + B*|y|)) : Integrable f := by
  have h1 : IntegrableOn f (Icc (-|R|) |R|) := hf.continuousOn.integrableOn_Icc
  have h2 : IntegrableOn f (Icc (-|R|) |R|)ᶜ := by
    have hg : Integrable (fun y : ℝ => |C| * Real.exp (B^2/(2*κ)) * Real.exp (-(κ/2) * y^2)) :=
      (integrable_exp_neg_mul_sq (by positivity : (0:ℝ) < κ/2)).const_mul _
    refine Integrable.mono' hg.integrableOn hf.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc.compl).mpr (Filter.Eventually.of_forall fun y hy => ?_)
    have hy' : R ≤ |y| := by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hy
      have hR := le_abs_self R
      rcases hy with h | h
      · linarith [neg_le_abs y]
      · linarith [le_abs_self y]
    refine (hbd y hy').trans ?_
    calc C * Real.exp (-κ*y^2 + B*|y|) ≤ |C| * Real.exp (-κ*y^2 + B*|y|) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * Real.exp (B^2/(2*κ) + -(κ/2)*y^2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (gauss_le_sq hκ B y)) (abs_nonneg C)
      _ = |C| * Real.exp (B^2/(2*κ)) * Real.exp (-(κ/2) * y^2) := by rw [Real.exp_add]; ring
  have h3 := h1.union h2
  rwa [union_compl_self, integrableOn_univ] at h3

/-- The line integrand `H/(2i sin π·)·(1+i)` is integrable on a line through a non-integer. -/
lemma integrable_line {H : ℂ → ℂ} {c C κ B : ℝ} (hκ : 0 < κ) (hc : ∀ m : ℤ, c ≠ m)
    (hcont : Continuous (fun y : ℝ => H ((c:ℂ) + (1+I)*y)))
    (hbd : ∀ y : ℝ, ‖H ((c:ℂ) + (1+I)*y)‖ ≤ C * Real.exp (-κ*y^2 + B*|y|)) :
    Integrable (fun y : ℝ =>
      H ((c:ℂ) + (1+I)*y) / (2*I*sin (π*((c:ℂ) + (1+I)*y))) * (1+I)) := by
  have hcont' : Continuous (fun y : ℝ =>
      H ((c:ℂ) + (1+I)*y) / (2*I*sin (π*((c:ℂ) + (1+I)*y))) * (1+I)) :=
    (hcont.div (by fun_prop) (line_kernel_ne_zero hc)).mul continuous_const
  refine integrable_of_tail (C := 2*C) (B := B) (R := 1/2) hκ hcont' (fun y hy => ?_)
  rw [norm_mul, norm_div]
  have h1 := one_le_norm_two_I_sin (x := (c:ℂ) + (1+I)*y) (by rw [line_im]; exact hy)
  have h2 : ‖H ((c:ℂ) + (1+I)*y)‖ / ‖2*I*sin (π*((c:ℂ) + (1+I)*y))‖ ≤ C * Real.exp (-κ*y^2 + B*|y|) :=
    (div_le_self (norm_nonneg _) h1).trans (hbd y)
  calc ‖H ((c:ℂ) + (1+I)*y)‖ / ‖2*I*sin (π*((c:ℂ) + (1+I)*y))‖ * ‖(1:ℂ)+I‖
      ≤ C * Real.exp (-κ*y^2 + B*|y|) * 2 :=
        mul_le_mul h2 norm_one_add_I_le (norm_nonneg _) ((div_nonneg (norm_nonneg _) (norm_nonneg _)).trans h2)
    _ = 2*C * Real.exp (-κ*y^2 + B*|y|) := by ring

/- ### Rotation: `x = (1+i) u` turns the line through `c` into `Im u = -c/2` -/

lemma rot (ρ η : ℝ) :
    (1+I) * ((ρ:ℂ) + η * I) = ((-2*η : ℝ) : ℂ) + (1+I) * ((ρ + η : ℝ) : ℂ) := by
  push_cast
  linear_combination (η:ℂ) * I_sq

lemma rot_re_sub_im (u : ℂ) : ((1+I)*u).re - ((1+I)*u).im = -2*u.im := by
  simp; ring

/-- From the rectangle identity (all half-widths) to the two slanted lines. -/
lemma strip_core {F : ℂ → ℂ} {c₁ c₂ b₁ b₂ C κ B R x₀ : ℝ} {K : ℂ} (hκ : 0 < κ)
    (hb₁ : b₁ = -c₂/2) (hb₂ : b₂ = -c₁/2) (hc : c₁ ≤ c₂)
    (hrect : ∀ A : ℝ, 0 < A →
      (∫ x : ℝ in (x₀ - A)..(x₀ + A), F ((1+I) * (x + b₁ * I)) * (1+I))
      - (∫ x : ℝ in (x₀ - A)..(x₀ + A), F ((1+I) * (x + b₂ * I)) * (1+I))
      + I • (∫ y : ℝ in b₁..b₂, F ((1+I) * (((x₀ + A : ℝ) : ℂ) + y * I)) * (1+I))
      - I • (∫ y : ℝ in b₁..b₂, F ((1+I) * (((x₀ - A : ℝ) : ℂ) + y * I)) * (1+I)) = K)
    (hi₁ : Integrable (fun y : ℝ => F ((c₁:ℂ) + (1+I)*y) * (1+I)))
    (hi₂ : Integrable (fun y : ℝ => F ((c₂:ℂ) + (1+I)*y) * (1+I)))
    (hbd : ∀ c ∈ Icc c₁ c₂, ∀ y : ℝ, R ≤ |y| →
      ‖F ((c:ℂ) + (1+I)*y)‖ ≤ C * Real.exp (-κ*y^2 + B*|y|)) :
    (∫ y : ℝ, F ((c₂:ℂ) + (1+I)*y) * (1+I)) - (∫ y : ℝ, F ((c₁:ℂ) + (1+I)*y) * (1+I)) = K := by
  have line : ∀ c b : ℝ, b = -c/2 → ∀ ρ : ℝ,
      F ((1+I) * ((ρ:ℂ) + b * I)) * (1+I) = F ((c:ℂ) + (1+I) * ((ρ + b : ℝ) : ℂ)) * (1+I) := by
    intro c b hb ρ
    rw [rot]
    have e : ((-2*b : ℝ) : ℂ) = c := by rw [hb]; push_cast; ring
    rw [e]
  have hint : ∀ c b : ℝ, b = -c/2 → Integrable (fun y : ℝ => F ((c:ℂ) + (1+I)*y) * (1+I)) →
      Integrable (fun ρ : ℝ => F ((1+I) * ((ρ:ℂ) + b * I)) * (1+I)) := by
    intro c b hb hi
    have h := hi.comp_add_right b
    exact h.congr (Filter.Eventually.of_forall fun ρ => (line c b hb ρ).symm)
  have hval : ∀ c b : ℝ, b = -c/2 →
      (∫ ρ : ℝ, F ((1+I) * ((ρ:ℂ) + b * I)) * (1+I)) = ∫ y : ℝ, F ((c:ℂ) + (1+I)*y) * (1+I) := by
    intro c b hb
    rw [← integral_add_right_eq_self (fun y : ℝ => F ((c:ℂ) + (1+I)*y) * (1+I)) b]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ρ => line c b hb ρ)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |x₀| + |c₁| + |c₂| := ⟨_, rfl⟩
  have hφ : Tendsto (fun A : ℝ => 2 * (|C| * Real.exp ((B+1)^2/(4*κ) + D - A))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun A : ℝ => (B+1)^2/(4*κ) + D + -A) atTop atBot :=
      tendsto_atBot_add_const_left atTop ((B+1)^2/(4*κ) + D) tendsto_neg_atTop_atBot
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (2 * |C|)
    rw [mul_zero] at h2
    refine h2.congr (fun A => ?_)
    simp only [Function.comp]
    rw [← sub_eq_add_neg]; ring
  have side : ∀ ξ A : ℝ, R + D ≤ A → |ξ - x₀| = A → ∀ η ∈ uIcc b₁ b₂,
      ‖F ((1+I) * ((ξ:ℂ) + η * I)) * (1+I)‖
        ≤ 2 * (|C| * Real.exp ((B+1)^2/(4*κ) + D - A)) := by
    intro ξ A hA hξ η hη
    rw [uIcc_of_le (by rw [hb₁, hb₂]; linarith), mem_Icc, hb₁, hb₂] at hη
    rw [rot]
    have hcmem : -2*η ∈ Icc c₁ c₂ := by
      rw [mem_Icc]; constructor <;> linarith [hη.1, hη.2]
    have hηabs : |η| ≤ |c₁| + |c₂| := by
      rw [abs_le]; constructor
      · linarith [hη.1, le_abs_self c₂, abs_nonneg c₁, abs_nonneg c₂]
      · linarith [hη.2, neg_abs_le c₁, abs_nonneg c₂, abs_nonneg c₁]
    have hy : A - D ≤ |ξ + η| := by
      have h1 : |ξ - x₀| ≤ |ξ + η| + |x₀ + η| := by
        have e : ξ - x₀ = (ξ + η) + -(x₀ + η) := by ring
        rw [e]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      have h2 : |x₀ + η| ≤ |x₀| + |η| := abs_add_le _ _
      linarith
    have hb := hbd (-2*η) hcmem (ξ + η) (by linarith)
    have hg := gauss_le_lin hκ B (ξ + η)
    have hC : C * Real.exp (-κ*(ξ+η)^2 + B*|ξ+η|)
        ≤ |C| * Real.exp ((B+1)^2/(4*κ) + D - A) := by
      calc C * Real.exp (-κ*(ξ+η)^2 + B*|ξ+η|) ≤ |C| * Real.exp (-κ*(ξ+η)^2 + B*|ξ+η|) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
        _ ≤ |C| * Real.exp ((B+1)^2/(4*κ) + D - A) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg C)
    rw [norm_mul]
    calc ‖F (((-2*η : ℝ) : ℂ) + (1+I) * ((ξ + η : ℝ) : ℂ))‖ * ‖(1:ℂ)+I‖
        ≤ (|C| * Real.exp ((B+1)^2/(4*κ) + D - A)) * 2 :=
          mul_le_mul (hb.trans hC) norm_one_add_I_le (norm_nonneg _) (by positivity)
      _ = 2 * (|C| * Real.exp ((B+1)^2/(4*κ) + D - A)) := by ring
  have key := strip_limit (fun u => F ((1+I) * u) * (1+I)) x₀ b₁ b₂ K
    (Filter.eventually_atTop.mpr ⟨1, fun A hA => hrect A (by linarith)⟩)
    (hint c₂ b₁ hb₁ hi₂) (hint c₁ b₂ hb₂ hi₁)
    (fun A => 2 * (|C| * Real.exp ((B+1)^2/(4*κ) + D - A))) hφ
    (Filter.eventually_atTop.mpr ⟨max (R + D) 0, fun A hA y hy =>
      side (x₀ + A) A ((le_max_left _ _).trans hA)
        (by rw [add_sub_cancel_left, abs_of_nonneg ((le_max_right _ _).trans hA)]) y hy⟩)
    (Filter.eventually_atTop.mpr ⟨max (R + D) 0, fun A hA y hy =>
      side (x₀ - A) A ((le_max_left _ _).trans hA)
        (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg ((le_max_right _ _).trans hA)]) y hy⟩)
  beta_reduce at key
  rw [hval c₂ b₁ hb₁, hval c₁ b₂ hb₂] at key
  exact key

/- ### The strip lemma -/

/-- No pole: `F` continuous on the closed strip between the lines through `c₁ ≤ c₂`, differentiable
in the open strip, Gaussian decay far out. -/
theorem strip_free {F : ℂ → ℂ} {c₁ c₂ C κ B R : ℝ} (hκ : 0 < κ) (hc : c₁ ≤ c₂)
    (hcont : ContinuousOn F {x : ℂ | c₁ ≤ x.re - x.im ∧ x.re - x.im ≤ c₂})
    (hdiff : ∀ x : ℂ, c₁ < x.re - x.im → x.re - x.im < c₂ → DifferentiableAt ℂ F x)
    (hbd : ∀ c ∈ Set.Icc c₁ c₂, ∀ y : ℝ, R ≤ |y| →
      ‖F ((c:ℂ) + (1+I)*y)‖ ≤ C * Real.exp (-κ*y^2 + B*|y|)) :
    (∫ y : ℝ, F ((c₂:ℂ) + (1+I)*y) * (1+I)) = ∫ y : ℝ, F ((c₁:ℂ) + (1+I)*y) * (1+I) := by
  have hline : ∀ c ∈ Icc c₁ c₂, Integrable (fun y : ℝ => F ((c:ℂ) + (1+I)*y) * (1+I)) := by
    intro c hcm
    have hc' : Continuous (fun y : ℝ => F ((c:ℂ) + (1+I)*y)) := by
      refine hcont.comp_continuous (by fun_prop) (fun y => ?_)
      show c₁ ≤ ((c:ℂ) + (1+I)*y).re - ((c:ℂ) + (1+I)*y).im ∧
        ((c:ℂ) + (1+I)*y).re - ((c:ℂ) + (1+I)*y).im ≤ c₂
      rw [line_re, line_im]
      constructor <;> linarith [hcm.1, hcm.2]
    exact (integrable_of_tail hκ hc' (hbd c hcm)).mul_const _
  rw [← sub_eq_zero]
  refine strip_core (x₀ := 0) (b₁ := -c₂/2) (b₂ := -c₁/2) hκ rfl rfl hc (fun A hA => ?_)
    (hline c₁ ⟨le_rfl, hc⟩) (hline c₂ ⟨hc, le_rfl⟩) hbd
  refine rect_zero_cont (fun u => F ((1+I)*u) * (1+I)) (0 - A) (0 + A) (-c₂/2) (-c₁/2)
    (by linarith) (by linarith) ?_ ?_
  · refine ContinuousOn.mul (ContinuousOn.comp (g := F) (f := fun u : ℂ => (1+I)*u) hcont
      (by fun_prop) (fun u hu => ?_)) continuousOn_const
    rw [mem_reProdIm, mem_Icc, mem_Icc] at hu
    show c₁ ≤ ((1+I)*u).re - ((1+I)*u).im ∧ ((1+I)*u).re - ((1+I)*u).im ≤ c₂
    rw [rot_re_sub_im]
    constructor <;> linarith [hu.2.1, hu.2.2]
  · intro u hu
    rw [mem_reProdIm, mem_Ioo, mem_Ioo] at hu
    have hF : DifferentiableAt ℂ F ((1+I)*u) :=
      hdiff _ (by rw [rot_re_sub_im]; linarith [hu.2.2]) (by rw [rot_re_sub_im]; linarith [hu.2.1])
    exact (DifferentiableAt.comp (g := F) (f := fun u : ℂ => (1+I)*u) u hF (by fun_prop)).mul_const _

/-- One simple pole: the closed strip between the lines through `c₁ < n < c₂` contains the integer
`n` and no other. -/
theorem strip_pole {H : ℂ → ℂ} {c₁ c₂ C κ B : ℝ} {n : ℕ} (hκ : 0 < κ)
    (h1 : (n:ℝ) - 1 < c₁) (h1n : c₁ < n) (hn2 : (n:ℝ) < c₂) (h2 : c₂ < n + 1)
    (hH : ∀ c ∈ Set.Icc c₁ c₂, ∀ y : ℝ, DifferentiableAt ℂ H ((c:ℂ) + (1+I)*y))
    (hbd : ∀ c ∈ Set.Icc c₁ c₂, ∀ y : ℝ,
      ‖H ((c:ℂ) + (1+I)*y)‖ ≤ C * Real.exp (-κ*y^2 + B*|y|)) :
    (∫ y : ℝ, H ((c₂:ℂ) + (1+I)*y) / (2*I*sin (Real.pi*((c₂:ℂ) + (1+I)*y))) * (1+I))
      - (∫ y : ℝ, H ((c₁:ℂ) + (1+I)*y) / (2*I*sin (Real.pi*((c₁:ℂ) + (1+I)*y))) * (1+I))
      = (-1)^n * H n := by
  have hc : c₁ ≤ c₂ := by linarith
  -- the only integer in the closed strip is n
  have hint_c : ∀ c ∈ Icc c₁ c₂, ∀ m : ℤ, c = m → m = n := by
    intro c hcm m hm
    have h3 : (((n:ℤ) - 1 : ℤ) : ℝ) < m := by push_cast; rw [← hm]; linarith [hcm.1]
    have h4 : (m:ℝ) < (((n:ℤ) + 1 : ℤ) : ℝ) := by push_cast; rw [← hm]; linarith [hcm.2]
    have h5 : (n:ℤ) - 1 < m := by exact_mod_cast h3
    have h6 : m < (n:ℤ) + 1 := by exact_mod_cast h4
    omega
  have hc₁ : ∀ m : ℤ, c₁ ≠ m := by
    intro m hm
    have h := hint_c c₁ ⟨le_rfl, hc⟩ m hm
    rw [h] at hm; push_cast at hm; linarith
  have hc₂ : ∀ m : ℤ, c₂ ≠ m := by
    intro m hm
    have h := hint_c c₂ ⟨hc, le_rfl⟩ m hm
    rw [h] at hm; push_cast at hm; linarith
  have hcontH : ∀ c ∈ Icc c₁ c₂, Continuous (fun y : ℝ => H ((c:ℂ) + (1+I)*y)) := by
    intro c hcm
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact ContinuousAt.comp (g := H) (f := fun y : ℝ => (c:ℂ) + (1+I)*y)
      (hH c hcm y).continuousAt (Continuous.continuousAt (by fun_prop))
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun x => H x / (2*I*sin (π*x)) := ⟨_, rfl⟩
  have hFx : ∀ x, F x = H x / (2*I*sin (π*x)) := fun x => by rw [hF]
  have hi : ∀ c ∈ Icc c₁ c₂, (∀ m : ℤ, c ≠ m) →
      Integrable (fun y : ℝ => F ((c:ℂ) + (1+I)*y) * (1+I)) := by
    intro c hmem hcm
    simp only [hFx]
    exact integrable_line hκ hcm (hcontH c hmem) (hbd c hmem)
  have hbdF : ∀ c ∈ Icc c₁ c₂, ∀ y : ℝ, 1/2 ≤ |y| →
      ‖F ((c:ℂ) + (1+I)*y)‖ ≤ C * Real.exp (-κ*y^2 + B*|y|) := by
    intro c hcm y hy
    rw [hFx, norm_div]
    have h1 := one_le_norm_two_I_sin (x := (c:ℂ) + (1+I)*y) (by rw [line_im]; exact hy)
    exact (div_le_self (norm_nonneg _) h1).trans (hbd c hcm y)
  -- the pole in the rotated plane
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = n/2 := ⟨_, rfl⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = -n/2 := ⟨_, rfl⟩
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (n - c₁)/2 := ⟨_, rfl⟩
  obtain ⟨h₂, hh₂⟩ : ∃ h₂ : ℝ, h₂ = (c₂ - n)/2 := ⟨_, rfl⟩
  have h₁pos : 0 < h₁ := by rw [hh₁]; linarith
  have h₂pos : 0 < h₂ := by rw [hh₂]; linarith
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℂ, u₀ = x₀ + y₀ * I := ⟨_, rfl⟩
  have hu₀re : u₀.re = x₀ := by rw [hu₀]; simp
  have hu₀im : u₀.im = y₀ := by rw [hu₀]; simp
  have hu₀n : (1+I) * u₀ = n := by
    rw [hu₀, rot, hx₀, hy₀]; push_cast; ring
  have h1I : (1:ℂ) + I ≠ 0 := by
    intro h
    have := congrArg re h
    simp at this
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  -- the kernel in the rotated plane and its divided difference
  obtain ⟨s, hs⟩ : ∃ s : ℂ → ℂ, s = fun u => 2*I*sin (π*((1+I)*u)) := ⟨_, rfl⟩
  have hsx : ∀ u, s u = 2*I*sin (π*((1+I)*u)) := fun u => by rw [hs]
  have hsd : Differentiable ℂ s := by rw [hs]; fun_prop
  have hs0 : s u₀ = 0 := by
    rw [hsx, hu₀n]; exact (two_I_sin_eq_zero_iff _).mpr ⟨n, by simp⟩
  have hderiv : HasDerivAt s (2*I*(cos (π*((1+I)*u₀)) * (π*(1+I)))) u₀ := by
    rw [hs]
    have hlin : HasDerivAt (fun u : ℂ => (π:ℂ)*((1+I)*u)) (π*(1+I)) u₀ := by
      have h := ((hasDerivAt_id u₀).const_mul ((1:ℂ)+I)).const_mul (π:ℂ)
      simpa using h
    exact hlin.csin.const_mul (2*I)
  have hψ0 : dslope s u₀ u₀ = 2*I*((-1)^n * (π*(1+I))) := by
    rw [dslope_same, hderiv.deriv, hu₀n]
    have e : cos ((π:ℂ) * (n:ℂ)) = (-1)^n := by
      have e1 : (π:ℂ) * (n:ℂ) = ((n * π : ℝ) : ℂ) := by push_cast; ring
      rw [e1, ← ofReal_cos, Real.cos_nat_mul_pi]
      push_cast; rfl
    rw [e]
  have hεne : ((-1:ℂ))^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hψ0ne : dslope s u₀ u₀ ≠ 0 := by
    rw [hψ0]
    exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (mul_ne_zero hεne (mul_ne_zero hpi h1I))
  have hψu : ∀ u, u ≠ u₀ → dslope s u₀ u * (u - u₀) = s u := by
    intro u hu
    rw [dslope_of_ne _ hu, slope_def_field, hs0, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hu)]
  have hψd : Differentiable ℂ (dslope s u₀) := by
    have h := (differentiableOn_dslope (univ_mem : (univ : Set ℂ) ∈ 𝓝 u₀)).mpr hsd.differentiableOn
    exact differentiableOn_univ.mp h
  -- on the closed strip the kernel vanishes only at u₀
  have hψne : ∀ u : ℂ, -2*u.im ∈ Icc c₁ c₂ → dslope s u₀ u ≠ 0 := by
    intro u hcm
    by_cases hu : u = u₀
    · rw [hu]; exact hψ0ne
    · intro h0
      have hsu : s u = 0 := by rw [← hψu u hu, h0, zero_mul]
      rw [hsx] at hsu
      obtain ⟨m, hm⟩ := (two_I_sin_eq_zero_iff _).mp hsu
      have him : u.re + u.im = 0 := by
        have h := congrArg im hm
        simp at h
        linarith
      have hre : u.re - u.im = m := by
        have h := congrArg re hm
        simp at h
        linarith
      have hmn : m = n := hint_c (-2*u.im) hcm m (by linarith)
      rw [hmn] at hre
      push_cast at hre
      apply hu
      apply Complex.ext
      · rw [hu₀re, hx₀]; linarith
      · rw [hu₀im, hy₀]; linarith
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun u => H ((1+I)*u) * (1+I) / dslope s u₀ u := ⟨_, rfl⟩
  have hgx : ∀ u, g u = H ((1+I)*u) * (1+I) / dslope s u₀ u := fun u => by rw [hg]
  have key : ∀ u, u ≠ u₀ → g u / (u - u₀) = F ((1+I)*u) * (1+I) := by
    intro u hu
    rw [hgx, hFx, ← hsx u, div_div, hψu u hu]
    ring
  have hgd : ∀ A : ℝ, DifferentiableOn ℂ g (Icc (x₀ - A) (x₀ + A) ×ℂ Icc (y₀ - h₂) (y₀ + h₁)) := by
    intro A u hu
    rw [mem_reProdIm, mem_Icc, mem_Icc] at hu
    have hcm : -2*u.im ∈ Icc c₁ c₂ := by
      rw [mem_Icc]; constructor <;> linarith [hu.2.1, hu.2.2]
    have hHd : DifferentiableAt ℂ H ((1+I)*u) := by
      have h := hH (-2*u.im) hcm (u.re + u.im)
      have e : ((-2*u.im : ℝ) : ℂ) + (1+I)*((u.re + u.im : ℝ) : ℂ) = (1+I)*u := by
        rw [← rot, re_add_im]
      rwa [e] at h
    rw [hg]
    exact (((DifferentiableAt.comp (g := H) (f := fun u : ℂ => (1+I)*u) u hHd
      (by fun_prop)).mul_const (1+I)).div (hψd u) (hψne u hcm)).differentiableWithinAt
  have hrect : ∀ A : ℝ, 0 < A →
      (∫ x : ℝ in (x₀ - A)..(x₀ + A), F ((1+I) * (x + ((y₀ - h₂ : ℝ) : ℂ) * I)) * (1+I))
      - (∫ x : ℝ in (x₀ - A)..(x₀ + A), F ((1+I) * (x + ((y₀ + h₁ : ℝ) : ℂ) * I)) * (1+I))
      + I • (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), F ((1+I) * (((x₀ + A : ℝ) : ℂ) + y * I)) * (1+I))
      - I • (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), F ((1+I) * (((x₀ - A : ℝ) : ℂ) + y * I)) * (1+I))
      = (-1)^n * H n := by
    intro A hA
    have hp := rect_pole g x₀ y₀ A h₁ h₂ hA h₁pos h₂pos (hgd A)
    rw [← hu₀] at hp
    have nB : ∀ x : ℝ, (x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I ≠ u₀ := by
      intro x h; have := congrArg im h; simp [hu₀im] at this; linarith
    have nT : ∀ x : ℝ, (x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I ≠ u₀ := by
      intro x h; have := congrArg im h; simp [hu₀im] at this; linarith
    have nR : ∀ y : ℝ, (((x₀ + A : ℝ) : ℂ)) + y * I ≠ u₀ := by
      intro y h; have := congrArg re h; simp [hu₀re] at this; linarith
    have nL : ∀ y : ℝ, (((x₀ - A : ℝ) : ℂ)) + y * I ≠ u₀ := by
      intro y h; have := congrArg re h; simp [hu₀re] at this; linarith
    simp only [fun x : ℝ => key _ (nB x), fun x : ℝ => key _ (nT x), fun y : ℝ => key _ (nR y),
      fun y : ℝ => key _ (nL y)] at hp
    rw [hp, hgx, hψ0, hu₀n]
    have hinv : ((-1:ℂ)^n)⁻¹ = (-1)^n := by
      apply inv_eq_of_mul_eq_one_left
      rw [← mul_pow]; norm_num
    have e : 2 * (π:ℂ) * I * (H n * (1+I) / (2*I*((-1)^n * (π*(1+I))))) = ((-1:ℂ)^n)⁻¹ * H n := by
      field_simp
    rw [e, hinv]
  have hfin := strip_core (F := F) (x₀ := x₀) (b₁ := y₀ - h₂) (b₂ := y₀ + h₁) hκ
    (by rw [hy₀, hh₂]; ring) (by rw [hy₀, hh₁]; ring) hc hrect
    (hi c₁ ⟨le_rfl, hc⟩ hc₁) (hi c₂ ⟨hc, le_rfl⟩ hc₂) hbdF
  simp only [hFx] at hfin
  exact hfin

end RSS

namespace MOR
open Real MeasureTheory
open OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H2_R1

/-- The Gaussian `e^{2πi(w+(1+i)y)²}` written as a quadratic exponential in `y`. -/
lemma gauss_exponent (w : ℂ) (y : ℝ) :
    2*π*Complex.I*(w + (1+Complex.I)*y)^2
      = -(4*π:ℂ) * (y:ℂ)^2 + (4*π*Complex.I*(1+Complex.I)*w) * y + 2*π*Complex.I*w^2 := by
  linear_combination (2*π*(y:ℂ)^2*(Complex.I+2)) * Complex.I_sq

lemma gauss_integrable (w : ℂ) :
    Integrable (fun y : ℝ => Complex.exp (2*π*Complex.I*(w + (1+Complex.I)*y)^2)) := by
  have h := integrable_cexp_quadratic' (b := -(4*π:ℂ)) (by simp; positivity)
    (4*π*Complex.I*(1+Complex.I)*w) (2*π*Complex.I*w^2)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [gauss_exponent w y]

/-- The Gaussian integral along the line of direction `1+i`. -/
lemma gauss_line (w : ℂ) :
    ∫ y : ℝ, Complex.exp (2*π*Complex.I*(w + (1+Complex.I)*y)^2) = 1/2 := by
  have h := integral_cexp_quadratic (b := -(4*π:ℂ)) (by simp; positivity)
    (4*π*Complex.I*(1+Complex.I)*w) (2*π*Complex.I*w^2)
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have e0 : ∀ y : ℝ, Complex.exp (2*π*Complex.I*(w + (1+Complex.I)*y)^2)
      = Complex.exp (-(4*π:ℂ) * (y:ℂ)^2 + (4*π*Complex.I*(1+Complex.I)*w) * y + 2*π*Complex.I*w^2) :=
    fun y => by rw [gauss_exponent w y]
  simp_rw [e0]
  rw [h]
  have e1 : (2*π*Complex.I*w^2 - (4*π*Complex.I*(1+Complex.I)*w)^2 / (4 * -(4*π:ℂ))) = 0 := by
    have hc : (4*π*Complex.I*(1+Complex.I)*w)^2 = 4 * -(4*π:ℂ) * (2*π*Complex.I*w^2) := by
      linear_combination (16*(π:ℂ)^2*w^2*(Complex.I^2+2*Complex.I)) * Complex.I_sq
    rw [hc]; field_simp; ring
  have e2 : ((π:ℂ) / - -(4*π:ℂ))^(1/2:ℂ) = 1/2 := by
    have : ((π:ℂ) / - -(4*π:ℂ)) = (((1/2:ℝ)^(2:ℝ) : ℝ) : ℂ) := by
      rw [Real.rpow_two]; push_cast; field_simp; norm_num
    rw [this, show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl, ← Complex.ofReal_cpow (by positivity),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e1, e2, Complex.exp_zero, mul_one]

lemma two_I_sin (x : ℂ) :
    2*Complex.I*Complex.sin (π*x) = Complex.exp (π*Complex.I*x) - Complex.exp (-(π*Complex.I*x)) := by
  rw [Complex.sin]
  have e1 : -(↑π * x) * Complex.I = -(π*Complex.I*x) := by ring
  have e2 : (↑π * x) * Complex.I = π*Complex.I*x := by ring
  rw [e1, e2]
  linear_combination (Complex.exp (-(π*Complex.I*x)) - Complex.exp (π*Complex.I*x)) * Complex.I_sq

/-- Half shifts of the Gaussian, pointwise. -/
lemma pointwise1 (x : ℂ) (α : ℝ) (hsin : Complex.sin (π*x) ≠ 0) :
    Complex.exp (-(2*π*α*Complex.I)) *
        (Complex.exp (2*π*Complex.I*(x - ((α + 1/2 : ℝ):ℂ))^2)
          / (2*Complex.I*Complex.sin (π*x)) * (1+Complex.I))
      - Complex.exp (2*π*α*Complex.I) *
        (Complex.exp (2*π*Complex.I*(x - ((α - 1/2 : ℝ):ℂ))^2)
          / (2*Complex.I*Complex.sin (π*x)) * (1+Complex.I))
      = -(Complex.I * (1+Complex.I) * Complex.exp (-(π*Complex.I/8))) *
          (Complex.exp (π*Complex.I*α) * Complex.exp (2*π*Complex.I*(x - α + 1/4)^2)
           + Complex.exp (-(π*Complex.I*α)) * Complex.exp (2*π*Complex.I*(x - α - 1/4)^2)) := by
  have h2s := two_I_sin x
  have hne : Complex.exp (π*Complex.I*x) - Complex.exp (-(π*Complex.I*x)) ≠ 0 := by
    rw [← h2s]; exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsin
  have hEE : Complex.exp (π*Complex.I*x) * Complex.exp (-(π*Complex.I*x)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hI : Complex.exp (π/2*Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
  have hA : Complex.exp (-(2*π*α*Complex.I)) * Complex.exp (2*π*Complex.I*(x - ((α + 1/2 : ℝ):ℂ))^2)
      = Complex.I * (Complex.exp (2*π*Complex.I*(x - α)^2)
          * (Complex.exp (-(π*Complex.I*x)) * Complex.exp (-(π*Complex.I*x)))) := by
    have h : Complex.exp (-(2*π*α*Complex.I)) * Complex.exp (2*π*Complex.I*(x - ((α + 1/2 : ℝ):ℂ))^2)
        = Complex.exp (π/2*Complex.I) * (Complex.exp (2*π*Complex.I*(x - α)^2)
          * (Complex.exp (-(π*Complex.I*x)) * Complex.exp (-(π*Complex.I*x)))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h, hI]
  have hB : Complex.exp (2*π*α*Complex.I) * Complex.exp (2*π*Complex.I*(x - ((α - 1/2 : ℝ):ℂ))^2)
      = Complex.I * (Complex.exp (2*π*Complex.I*(x - α)^2)
          * (Complex.exp (π*Complex.I*x) * Complex.exp (π*Complex.I*x))) := by
    have h : Complex.exp (2*π*α*Complex.I) * Complex.exp (2*π*Complex.I*(x - ((α - 1/2 : ℝ):ℂ))^2)
        = Complex.exp (π/2*Complex.I) * (Complex.exp (2*π*Complex.I*(x - α)^2)
          * (Complex.exp (π*Complex.I*x) * Complex.exp (π*Complex.I*x))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h, hI]
  have hC : Complex.exp (-(π*Complex.I/8)) * (Complex.exp (π*Complex.I*α)
        * Complex.exp (2*π*Complex.I*(x - α + 1/4)^2))
      = Complex.exp (2*π*Complex.I*(x - α)^2) * Complex.exp (π*Complex.I*x) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have hD : Complex.exp (-(π*Complex.I/8)) * (Complex.exp (-(π*Complex.I*α))
        * Complex.exp (2*π*Complex.I*(x - α - 1/4)^2))
      = Complex.exp (2*π*Complex.I*(x - α)^2) * Complex.exp (-(π*Complex.I*x)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  rw [h2s]
  generalize Complex.exp (π*Complex.I*x) = E at *
  generalize Complex.exp (-(π*Complex.I*x)) = Ei at *
  generalize Complex.exp (2*π*Complex.I*(x - α)^2) = G at *
  have hAB : Complex.exp (-(2*π*α*Complex.I)) *
        (Complex.exp (2*π*Complex.I*(x - ((α + 1/2 : ℝ):ℂ))^2) / (E - Ei) * (1+Complex.I))
      - Complex.exp (2*π*α*Complex.I) *
        (Complex.exp (2*π*Complex.I*(x - ((α - 1/2 : ℝ):ℂ))^2) / (E - Ei) * (1+Complex.I))
      = (Complex.I * (G * (Ei * Ei)) - Complex.I * (G * (E * E))) / (E - Ei) * (1+Complex.I) := by
    rw [← hA, ← hB]; ring
  have hCD : -(Complex.I * (1+Complex.I) * Complex.exp (-(π*Complex.I/8))) *
          (Complex.exp (π*Complex.I*α) * Complex.exp (2*π*Complex.I*(x - α + 1/4)^2)
           + Complex.exp (-(π*Complex.I*α)) * Complex.exp (2*π*Complex.I*(x - α - 1/4)^2))
      = -(Complex.I * (1+Complex.I)) * (G * E + G * Ei) := by
    rw [← hC, ← hD]; ring
  rw [hAB, hCD]
  field_simp
  ring

/-- First relation: half shifts of the saddle and the Gaussian integral. -/
lemma rel1 (N : ℕ) (α : ℝ) :
    Complex.exp (-(2*π*α*Complex.I)) *
        (∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - ((α + 1/2 : ℝ):ℂ))^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
      - Complex.exp (2*π*α*Complex.I) *
        (∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - ((α - 1/2 : ℝ):ℂ))^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
      = -(Complex.I * (1+Complex.I) * Complex.exp (-(π*Complex.I/8))) * Complex.cos (π*α) := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_h N (α+1/2)).const_mul _) ((integrable_h N (α-1/2)).const_mul _)]
  have hpt : ∀ y : ℝ,
      Complex.exp (-(2*π*α*Complex.I)) *
        (Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - ((α + 1/2 : ℝ):ℂ))^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
      - Complex.exp (2*π*α*Complex.I) *
        (Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - ((α - 1/2 : ℝ):ℂ))^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
      = -(Complex.I * (1+Complex.I) * Complex.exp (-(π*Complex.I/8))) *
          (Complex.exp (π*Complex.I*α)
              * Complex.exp (2*π*Complex.I*(((N:ℂ) + 1/2 - α + 1/4) + (1+Complex.I)*y)^2)
           + Complex.exp (-(π*Complex.I*α))
              * Complex.exp (2*π*Complex.I*(((N:ℂ) + 1/2 - α - 1/4) + (1+Complex.I)*y)^2)) := by
    intro y
    rw [pointwise1 _ α (sin_line_ne_zero N y)]
    have e1 : (N:ℂ) + 1/2 + (1+Complex.I)*y - α + 1/4 = ((N:ℂ) + 1/2 - α + 1/4) + (1+Complex.I)*y := by ring
    have e2 : (N:ℂ) + 1/2 + (1+Complex.I)*y - α - 1/4 = ((N:ℂ) + 1/2 - α - 1/4) + (1+Complex.I)*y := by ring
    rw [e1, e2]
  simp_rw [hpt]
  rw [integral_const_mul, integral_add ((gauss_integrable _).const_mul _) ((gauss_integrable _).const_mul _),
    integral_const_mul, integral_const_mul, gauss_line, gauss_line]
  rw [Complex.cos, show (π:ℂ)*α*Complex.I = π*Complex.I*α by ring,
    show -((π:ℂ)*α)*Complex.I = -(π*Complex.I*α) by ring]
  ring

/-- Second relation: the unit shift of the line and the residue at `N + 1`. -/
lemma rel2 (N : ℕ) (β : ℝ) :
    (∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - ((β - 1 : ℝ):ℂ))^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
    + (∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - (β:ℂ))^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
      = (-1)^N * Complex.exp (2*π*Complex.I*((N:ℂ) + 1 - β)^2) := by
  have hbd : ∀ c ∈ Set.Icc ((N:ℝ) + 1/2) ((N:ℝ) + 1 + 1/2), ∀ y : ℝ,
      ‖(fun x : ℂ => Complex.exp (2*π*Complex.I*(x - β)^2)) ((c:ℂ) + (1+Complex.I)*y)‖
        ≤ 1 * Real.exp (-(4*π)*y^2 + (4*π*(|(N:ℝ) + 1/2 - β| + 1))*|y|) := by
    intro c hc y
    show ‖Complex.exp (2*π*Complex.I*((c:ℂ) + (1+Complex.I)*y - β)^2)‖ ≤ _
    rw [Complex.norm_exp, one_mul]
    apply Real.exp_le_exp.mpr
    have e1 : (2*π*Complex.I*((c:ℂ) + (1+Complex.I)*y - β)^2).re = -(4*π*((c - β) + y)*y) := by
      simp [pow_two, Complex.mul_re, Complex.mul_im]; ring
    rw [e1]
    have h1 : |c - β| ≤ |(N:ℝ) + 1/2 - β| + 1 := by
      have : c - β = ((N:ℝ) + 1/2 - β) + (c - ((N:ℝ) + 1/2)) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      have : |c - ((N:ℝ) + 1/2)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
      linarith
    have h2 : -((c - β) * y) ≤ |c - β| * |y| := by
      rw [← abs_mul]; exact neg_le_abs _
    have h3 : |c - β| * |y| ≤ (|(N:ℝ) + 1/2 - β| + 1) * |y| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    nlinarith [Real.pi_pos]
  have h := RSS.strip_pole (H := fun x : ℂ => Complex.exp (2*π*Complex.I*(x - β)^2))
    (c₁ := (N:ℝ) + 1/2) (c₂ := (N:ℝ) + 1 + 1/2) (n := N + 1) (C := 1) (κ := 4*π)
    (B := 4*π*(|(N:ℝ) + 1/2 - β| + 1)) (by positivity)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (fun c _ y => by fun_prop) hbd
  push_cast at h
  have hshift : (∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1 + 1/2 + (1+Complex.I)*y - β)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1 + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
      = - ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - ((β - 1 : ℝ):ℂ))^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I) := by
    rw [← integral_neg]
    congr 1; funext y
    have e1 : (N:ℂ) + 1 + 1/2 + (1+Complex.I)*y - β
        = (N:ℂ) + 1/2 + (1+Complex.I)*y - ((β - 1 : ℝ):ℂ) := by push_cast; ring
    have e2 : Complex.sin (π*((N:ℂ) + 1 + 1/2 + (1+Complex.I)*y))
        = - Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y)) := by
      rw [show (π:ℂ)*((N:ℂ) + 1 + 1/2 + (1+Complex.I)*y) = π*((N:ℂ) + 1/2 + (1+Complex.I)*y) + π by ring,
        Complex.sin_add_pi]
    rw [e1, e2, mul_neg, div_neg, neg_mul]
  rw [hshift, pow_succ] at h
  linear_combination (-1 : ℂ) * h

lemma one_add_I_eq : (1 + Complex.I) = (√2 : ℂ) * Complex.exp (π/4 * Complex.I) := by
  have h : Complex.exp (π/4 * Complex.I) = (√2/2 : ℝ) + (√2/2 : ℝ) * Complex.I := by
    have := Complex.exp_mul_I ((π/4 : ℝ) : ℂ)
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four] at this
    rw [← this]; push_cast; ring_nf
  rw [h]
  have h2 : (√2 : ℂ) * (√2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  push_cast
  linear_combination (-(1/2 : ℂ) - Complex.I/2) * h2

/-- MORDELL: the Gaussian over sine integral in closed form. -/
theorem mordell : ∀ (a : ℝ) (N : ℕ), cos (2*π*a) ≠ 0 →
  ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
    = Complex.I * (√2 * Complex.exp (π*Complex.I/8) * sin (π*a)
        - (-1)^N * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 - a)^2)) / (2 * cos (2*π*a)) := by
  intro a N hcos
  have r1 := rel1 N (a + 1/2)
  rw [show a + 1/2 + 1/2 = a + 1 by ring, show a + 1/2 - 1/2 = a by ring] at r1
  have r2 := rel2 N (a + 1)
  rw [show a + 1 - 1 = a by ring] at r2
  generalize (∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - ((a + 1 : ℝ):ℂ))^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) = J1 at r1 r2
  generalize (∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - (a:ℂ))^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) = J0 at r1 r2 ⊢
  have hnegπ : Complex.exp (-(π*Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have f1 : Complex.exp (-(2*π*((a + 1/2 : ℝ):ℂ)*Complex.I)) = - Complex.exp (-(2*π*a*Complex.I)) := by
    rw [show -(2*π*((a + 1/2 : ℝ):ℂ)*Complex.I) = -(2*π*a*Complex.I) + -(π*Complex.I) by push_cast; ring,
      Complex.exp_add, hnegπ]; ring
  have f2 : Complex.exp (2*π*((a + 1/2 : ℝ):ℂ)*Complex.I) = - Complex.exp (2*π*a*Complex.I) := by
    rw [show 2*π*((a + 1/2 : ℝ):ℂ)*Complex.I = 2*π*a*Complex.I + π*Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have f3 : Complex.cos (π*((a + 1/2 : ℝ):ℂ)) = - Complex.sin (π*a) := by
    rw [show (π:ℂ)*((a + 1/2 : ℝ):ℂ) = π*a + π/2 by push_cast; ring, Complex.cos_add_pi_div_two]
  have f4 : Complex.exp (2*π*Complex.I*((N:ℂ) + 1 - ((a + 1 : ℝ):ℂ))^2)
      = Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 - a)^2) * Complex.exp (2*π*a*Complex.I) * (-Complex.I) := by
    have h : Complex.exp (2*π*Complex.I*((N:ℂ) + 1 - ((a + 1 : ℝ):ℂ))^2)
        = Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 - a)^2) * Complex.exp (2*π*a*Complex.I)
          * (Complex.exp (-π/2 * Complex.I) * (Complex.exp ((N:ℂ) * (2*π*Complex.I)))⁻¹) := by
      rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h, Complex.exp_neg_pi_div_two_mul_I, Complex.exp_nat_mul_two_pi_mul_I]; ring
  rw [f1, f2, f3] at r1
  rw [f4] at r2
  have f5 : (1 + Complex.I) * Complex.exp (-(π*Complex.I/8)) = (√2 : ℂ) * Complex.exp (π*Complex.I/8) := by
    rw [one_add_I_eq, mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have hee : Complex.exp (2*π*a*Complex.I) * Complex.exp (-(2*π*a*Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcosC : ((cos (2*π*a) : ℝ) : ℂ)
      = (Complex.exp (2*π*a*Complex.I) + Complex.exp (-(2*π*a*Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    rw [show -(2*(π:ℂ)*a)*Complex.I = -(2*π*a*Complex.I) by ring]
  have hsinC : ((sin (π*a) : ℝ) : ℂ) = Complex.sin (π*a) := by push_cast; rfl
  have hden : (2 * ((cos (2*π*a) : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast hcos)
  rw [eq_div_iff hden, hcosC, hsinC]
  linear_combination r1 + Complex.exp (-(2*π*a*Complex.I)) * r2
    + (Complex.I * Complex.sin (π*a)) * f5
    - (Complex.I * (-1)^N * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 - a)^2)) * hee

end MOR

/- MOMENTS (second conjunct of the step; the text above this comment is the proof of MORDELL, unchanged): with `J b` the integral of `e^(2 pi i (x - b)^2) / (2 i sin(pi x))` over the line
`x = N + 1/2 + (1+i) y`, the function `J` is three times continuously differentiable in the real
parameter `b`, and the integral with the extra factor `z/2 + 2 pi i z^3/3`, `z = x - a`, is the
third derivative of `J` at `a` divided by `96 pi^2`. Differentiation under the integral sign: the
integrals `G k b` of `(x - b)^k e^(2 pi i (x - b)^2) / (2 i sin(pi x))` have the derivative
`-k G (k-1) - 4 pi i G (k+1)` in `b`, with a Gaussian dominating function, so the third derivative
of `J = G 0` is `48 pi^2 G 1 + 64 pi^3 i G 3`. -/

namespace MOM
open Real MeasureTheory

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

/-- Integrability from a Gaussian bound with a linear exponential factor. -/
lemma integrable_of_gauss_bound {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    (C κ B : ℝ) (hκ : 0 < κ)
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

lemma integrable_gauss (K κ B : ℝ) (hκ : 0 < κ) :
    Integrable (fun y : ℝ => K * Real.exp (-κ*y^2 + B*|y|)) := by
  refine integrable_of_gauss_bound (by fun_prop) |K| κ B hκ (fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- `|e^(2 pi i x^2)| = e^(-4 pi Re x Im x)`. -/
lemma norm_exp_two_pi_I_sq (x : ℂ) :
    ‖Complex.exp (2*π*Complex.I*x^2)‖ = Real.exp (-(4*π*x.re*x.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

lemma den_ne_zero (N : ℕ) (y : ℝ) :
    2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y)) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (sin_line_ne_zero N y)

/-- The integrand with the factor `(x - b)^k` is continuous on the line. -/
lemma continuous_F (N k : ℕ) (b : ℝ) :
    Continuous (fun y : ℝ => ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^k * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) :=
  Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) (fun y => den_ne_zero N y))
    continuous_const

/-- Gaussian bound for the integrand, uniform for `b` within `D` of `N + 1/2`. -/
lemma norm_F_le (N k : ℕ) {b D : ℝ} (hD : |(N:ℝ) + 1/2 - b| ≤ D) (y : ℝ) :
    ‖((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^k * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)‖
      ≤ √2/2 * Real.exp ((k : ℝ) * D) * Real.exp (-(4*π)*y^2 + (4*π*D + 2*(k : ℝ))*|y|) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  have hrw : ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^k * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
      = ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^k
        * (Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
        * ((1+Complex.I) / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))))) := by ring
  rw [hrw, norm_mul, norm_mul, norm_pow]
  have e : (N:ℂ) + 1/2 + (1+Complex.I)*y - b
      = (((N:ℝ) + 1/2 - b : ℝ) : ℂ) + (1+Complex.I)*y := by push_cast; ring
  have hz : ‖(N:ℂ) + 1/2 + (1+Complex.I)*y - b‖ ≤ D + 2*|y| := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖(1:ℂ)+Complex.I‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, Complex.norm_I]; norm_num
    have h2 : ‖(1:ℂ)+Complex.I‖ * |y| ≤ 2 * |y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg y)
    linarith
  have h1 : ‖(N:ℂ) + 1/2 + (1+Complex.I)*y - b‖^k ≤ Real.exp ((k : ℝ) * (D + 2*|y|)) := by
    calc ‖(N:ℂ) + 1/2 + (1+Complex.I)*y - b‖^k ≤ (D + 2*|y|)^k :=
          pow_le_pow_left₀ (norm_nonneg _) hz k
      _ ≤ (Real.exp (D + 2*|y|))^k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (D + 2*|y|)]) k
      _ = Real.exp ((k : ℝ) * (D + 2*|y|)) := by rw [← Real.exp_nat_mul]
  have h2 : ‖Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)‖
      ≤ Real.exp (-(4*π)*y^2 + 4*π*D*|y|) := by
    rw [norm_exp_two_pi_I_sq]
    apply Real.exp_le_exp.mpr
    have hre : ((N:ℂ) + 1/2 + (1+Complex.I)*y - b).re = (N:ℝ) + 1/2 - b + y := by
      rw [e]; simp
    have him : ((N:ℂ) + 1/2 + (1+Complex.I)*y - b).im = y := by
      rw [e]; simp
    rw [hre, him]
    have h3 : -(((N:ℝ) + 1/2 - b) * y) ≤ D * |y| := by
      calc -(((N:ℝ) + 1/2 - b) * y) ≤ |((N:ℝ) + 1/2 - b) * y| := neg_le_abs _
        _ = |(N:ℝ) + 1/2 - b| * |y| := abs_mul _ _
        _ ≤ D * |y| := mul_le_mul_of_nonneg_right hD (abs_nonneg y)
    nlinarith [Real.pi_pos]
  have h3 := norm_inv_sin_line_le N y
  have e1 : Real.exp ((k : ℝ) * (D + 2*|y|)) = Real.exp ((k : ℝ) * D) * Real.exp (2*(k : ℝ)*|y|) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(4*π)*y^2 + (4*π*D + 2*(k : ℝ))*|y|)
      = Real.exp (2*(k : ℝ)*|y|) * Real.exp (-(4*π)*y^2 + 4*π*D*|y|) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖(N:ℂ) + 1/2 + (1+Complex.I)*y - b‖^k
        * (‖Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)‖
          * ‖(1+Complex.I) / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y)))‖)
      ≤ Real.exp ((k : ℝ) * (D + 2*|y|)) * (Real.exp (-(4*π)*y^2 + 4*π*D*|y|) * (√2/2)) := by
        gcongr
    _ = √2/2 * Real.exp ((k : ℝ) * D) * Real.exp (-(4*π)*y^2 + (4*π*D + 2*(k : ℝ))*|y|) := by
        rw [e1, e2]; ring

/-- The integrand is integrable for every `k` and `b`. -/
lemma integrable_F (N k : ℕ) (b : ℝ) :
    Integrable (fun y : ℝ => ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^k * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) :=
  integrable_of_gauss_bound (continuous_F N k b) (√2/2 * Real.exp ((k : ℝ) * |(N:ℝ) + 1/2 - b|))
    (4*π) (4*π*|(N:ℝ) + 1/2 - b| + 2*(k : ℝ)) (by positivity) (fun y => norm_F_le N k le_rfl y)

/-- Differentiation in `b` at a fixed point of the line. -/
lemma hasDerivAt_F (N k : ℕ) (b y : ℝ) :
    HasDerivAt (fun b : ℝ => ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^k * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
      (-(k:ℂ) * (((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^(k-1) * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
        - 4*π*Complex.I * (((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^(k+1) * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))) b := by
  have hz : HasDerivAt (fun w : ℂ => (N:ℂ) + 1/2 + (1+Complex.I)*y - w) (-1) (b:ℂ) := by
    simpa using (hasDerivAt_id (b:ℂ)).const_sub ((N:ℂ) + 1/2 + (1+Complex.I)*y)
  have hp : HasDerivAt (fun w : ℂ => ((N:ℂ) + 1/2 + (1+Complex.I)*y - w)^k)
      ((k:ℂ) * ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^(k-1) * -1) (b:ℂ) := hz.pow k
  have hq : HasDerivAt (fun w : ℂ => ((N:ℂ) + 1/2 + (1+Complex.I)*y - w)^2)
      (((2:ℕ):ℂ) * ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^(2-1) * -1) (b:ℂ) := hz.pow 2
  have he : HasDerivAt (fun w : ℂ => Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - w)^2))
      (Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
        * (2*π*Complex.I * (((2:ℕ):ℂ) * ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^(2-1) * -1))) (b:ℂ) :=
    (hq.const_mul (2*π*Complex.I)).cexp
  have h : HasDerivAt (fun w : ℂ => ((N:ℂ) + 1/2 + (1+Complex.I)*y - w)^k * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - w)^2)
        / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
      (((k:ℂ) * ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^(k-1) * -1 * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
        + ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^k * (Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
          * (2*π*Complex.I * (((2:ℕ):ℂ) * ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^(2-1) * -1))))
        / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) (b:ℂ) :=
    ((hp.mul he).div_const _).mul_const _
  have h' := h.comp_ofReal
  convert h' using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Differentiation of the integral in `b`. -/
lemma hasDerivAt_G (N k : ℕ) (b₀ : ℝ) :
    HasDerivAt (fun b : ℝ => (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^k * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)))
      (-(k:ℂ) * (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b₀)^(k-1) * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b₀)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
        - 4*π*Complex.I * (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b₀)^(k+1) * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b₀)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))) b₀ := by
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℝ)
    (F := fun (b : ℝ) (y : ℝ) => ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^k * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
    (F' := fun (b : ℝ) (y : ℝ) => -(k:ℂ) * (((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^(k-1) * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
        - 4*π*Complex.I * (((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^(k+1) * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)))
    (x₀ := b₀)
    (bound := fun y : ℝ => (k : ℝ) * (√2/2 * Real.exp (((k-1 : ℕ) : ℝ) * (|(N:ℝ) + 1/2 - b₀| + 1)) * Real.exp (-(4*π)*y^2 + (4*π*(|(N:ℝ) + 1/2 - b₀| + 1) + 2*((k-1 : ℕ) : ℝ))*|y|))
        + 4*π * (√2/2 * Real.exp (((k+1 : ℕ) : ℝ) * (|(N:ℝ) + 1/2 - b₀| + 1)) * Real.exp (-(4*π)*y^2 + (4*π*(|(N:ℝ) + 1/2 - b₀| + 1) + 2*((k+1 : ℕ) : ℝ))*|y|)))
    (s := Metric.ball b₀ 1) (Metric.ball_mem_nhds b₀ one_pos)
    (Filter.Eventually.of_forall fun b => (continuous_F N k b).aestronglyMeasurable)
    (integrable_F N k b₀)
    ((continuous_const.mul (continuous_F N (k-1) b₀)).sub
      (continuous_const.mul (continuous_F N (k+1) b₀))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y b hb => by
      have hD : |(N:ℝ) + 1/2 - b| ≤ |(N:ℝ) + 1/2 - b₀| + 1 := by
        have h1 : |b - b₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hb
        have h2 : (N:ℝ) + 1/2 - b = ((N:ℝ) + 1/2 - b₀) + (b₀ - b) := by ring
        rw [h2]
        refine (abs_add_le _ _).trans ?_
        rw [abs_sub_comm b₀ b]; linarith
      have n1 := norm_F_le N (k-1) hD y
      have n2 := norm_F_le N (k+1) hD y
      refine (norm_sub_le _ _).trans ?_
      have n3 : ‖4*π*Complex.I‖ = 4*π := by
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos]
        simp
      rw [norm_mul (-(k:ℂ)) _, norm_mul (4*π*Complex.I) _, norm_neg, Complex.norm_natCast, n3]
      exact add_le_add (mul_le_mul_of_nonneg_left n1 (Nat.cast_nonneg k))
        (mul_le_mul_of_nonneg_left n2 (by positivity)))
    (((integrable_gauss _ (4*π) _ (by positivity)).const_mul _).add
      ((integrable_gauss _ (4*π) _ (by positivity)).const_mul _))
    (Filter.Eventually.of_forall fun y b _ => hasDerivAt_F N k b y)
  have e : (∫ y : ℝ, (-(k:ℂ) * (((N:ℂ) + 1/2 + (1+Complex.I)*y - b₀)^(k-1) * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b₀)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
        - 4*π*Complex.I * (((N:ℂ) + 1/2 + (1+Complex.I)*y - b₀)^(k+1) * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b₀)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))))
      = -(k:ℂ) * (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b₀)^(k-1) * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b₀)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
        - 4*π*Complex.I * (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b₀)^(k+1) * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b₀)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) := by
    rw [integral_sub ((integrable_F N (k-1) b₀).const_mul _) ((integrable_F N (k+1) b₀).const_mul _),
      integral_const_mul, integral_const_mul]
  rw [← e]
  exact key.2

/-- All the integrals are smooth in `b`. -/
lemma contDiff_G (N : ℕ) (n : ℕ) : ∀ k : ℕ,
    ContDiff ℝ (n : WithTop ℕ∞) (fun b : ℝ => (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^k * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))) := by
  induction n with
  | zero =>
    intro k
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun b => (hasDerivAt_G N k b).continuousAt
  | succ n ih =>
    intro k
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun b => (hasDerivAt_G N k b).differentiableAt, fun h => ?_, ?_⟩
    · exact absurd h (by exact_mod_cast (WithTop.coe_ne_top (a := (n : ℕ∞))))
    · have hd : deriv (fun b : ℝ => (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^k * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)))
          = fun b : ℝ => -(k:ℂ) * (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^(k-1) * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
            - 4*π*Complex.I * (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^(k+1) * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) :=
        funext fun b => (hasDerivAt_G N k b).deriv
      rw [hd]
      exact (contDiff_const.mul (ih (k-1))).sub (contDiff_const.mul (ih (k+1)))

/-- The third iterated derivative from three pointwise derivatives. -/
lemma iteratedDeriv_three {f f1 f2 f3 : ℝ → ℂ} (h0 : ∀ b, HasDerivAt f (f1 b) b)
    (h1 : ∀ b, HasDerivAt f1 (f2 b) b) (h2 : ∀ b, HasDerivAt f2 (f3 b) b) :
    iteratedDeriv 3 f = f3 := by
  have e0 : deriv f = f1 := funext fun b => (h0 b).deriv
  have e1 : deriv f1 = f2 := funext fun b => (h1 b).deriv
  have e2 : deriv f2 = f3 := funext fun b => (h2 b).deriv
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, e0, e1, e2]

/-- The algebra behind the third derivative. -/
lemma third_alg (X Z : ℂ) :
    1/2 * X + 2*π*Complex.I/3 * Z
      = -(4*π*Complex.I * (-(-(4*π*Complex.I * X)) - 4*π*Complex.I * (-(2 * X) - 4*π*Complex.I * Z)))
        / (96*π^2) := by
  have hπ : (96 * (π:ℂ)^2) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [eq_div_iff hπ]
  linear_combination (48*(π:ℂ)^2 * X + 64*(π:ℂ)^3*Complex.I*Z) * Complex.I_sq

theorem moments : ∀ (N : ℕ),
  ContDiff ℝ 3 (fun b : ℝ => ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) ∧
  ∀ a : ℝ,
    ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          * (((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/2
              + 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/3)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
      = iteratedDeriv 3 (fun b : ℝ => ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) a / (96*π^2) := by
  intro N
  have hJ : (fun b : ℝ => ∫ y : ℝ, Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
      = (fun b : ℝ => (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^0 * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))) := by
    funext b; congr 1; funext y; rw [pow_zero, one_mul]
  rw [hJ]
  refine ⟨by exact_mod_cast contDiff_G N 3 0, fun a => ?_⟩
  have d0 : ∀ b : ℝ, HasDerivAt (fun b : ℝ => (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^0 * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)))
      (-(4*π*Complex.I * (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^1 * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)))) b := by
    intro b
    have h := hasDerivAt_G N 0 b
    simp only [Nat.cast_zero, neg_zero, zero_mul, zero_sub, zero_add] at h
    exact h
  have d1 : ∀ b : ℝ, HasDerivAt (fun b : ℝ => (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^1 * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)))
      (-(∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^0 * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) - 4*π*Complex.I * (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2 * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))) b := by
    intro b
    have h := hasDerivAt_G N 1 b
    simp only [Nat.cast_one, neg_mul, one_mul, Nat.sub_self, Nat.reduceAdd] at h
    exact h
  have d2 : ∀ b : ℝ, HasDerivAt (fun b : ℝ => (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2 * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)))
      (-(2 * (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^1 * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))) - 4*π*Complex.I * (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^3 * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - b)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))) b := by
    intro b
    have h := hasDerivAt_G N 2 b
    simp only [Nat.cast_ofNat, neg_mul, Nat.add_one_sub_one, Nat.reduceAdd] at h
    exact h
  have e1 := fun b : ℝ => ((d1 b).const_mul (4*π*Complex.I)).neg
  have e2 := fun b : ℝ => ((((d0 b).neg).sub ((d2 b).const_mul (4*π*Complex.I))).const_mul
    (4*π*Complex.I)).neg
  have h3 := iteratedDeriv_three d0 e1 e2
  rw [h3]
  have hL : (fun y : ℝ => Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
          * (((N:ℂ) + 1/2 + (1+Complex.I)*y - a)/2
              + 2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3/3)
          / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
      = fun y : ℝ => 1/2 * (((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^1 * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
          + 2*π*Complex.I/3 * (((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^3 * Complex.exp (2*π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y - a)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)) := by
    funext y; ring
  rw [hL, integral_add ((integrable_F N 1 a).const_mul _) ((integrable_F N 3 a).const_mul _),
    integral_const_mul, integral_const_mul]
  exact third_alg _ _

end MOM

theorem sol : Statement :=
  ⟨MOR.mordell, MOM.moments⟩

end

end MordellPart

namespace LinearPart

section
open Real
/-- The statement proved in this part, as in the hypothesis it belongs to. -/
def Statement : Prop := ∀ b : ℂ, Complex.exp b ≠ 1 →
  ∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2 - b*((1/2:ℂ) + (1+Complex.I)*y))
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)
    = (Complex.exp (Complex.I*b^2/(4*π) + b/2) - 1) / (Complex.exp b - 1)
end

section
/- M1: closed form of the Mordell integral with a linear term on the line through 1/2.
   Part 1 (namespace RSS): the strip lemma for line integrals in the direction 1+i with the kernel
   1/(2 i sin(pi x)): Cauchy on rectangles, the residue of a simple pole, the width to infinity.
   Part 2 (namespace M1): the Gaussian relation Phi(b - i pi) - Phi(b + i pi), the shift relation
   Phi(b - 2 pi i) = 1 + e^b Phi(b) from the strip lemma with the pole at 1, and the algebra. -/

namespace RSS

open Complex Filter Topology MeasureTheory Set
open scoped Real

/- ### Rectangle integrals -/

lemma rect_zero (f : ℂ → ℂ) (a₁ a₂ b₁ b₂ : ℝ) (h1 : a₁ ≤ a₂) (h2 : b₁ ≤ b₂)
    (H : DifferentiableOn ℂ f (Icc a₁ a₂ ×ℂ Icc b₁ b₂)) :
    (∫ x : ℝ in a₁..a₂, f (x + b₁ * I)) - (∫ x : ℝ in a₁..a₂, f (x + b₂ * I)) +
      I • (∫ y : ℝ in b₁..b₂, f (a₂ + y * I)) - I • (∫ y : ℝ in b₁..b₂, f (a₁ + y * I)) = 0 := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f (a₁ + b₁ * I) (a₂ + b₂ * I)
    (by simpa [uIcc_of_le h1, uIcc_of_le h2] using H)
  simpa using h

lemma log_neg_of_im_pos {w : ℂ} (h : 0 < w.im) : log (-w) = log w - π * I := by
  rw [log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos h]; push_cast; ring

lemma log_neg_of_im_neg {w : ℂ} (h : w.im < 0) : log (-w) = log w + π * I := by
  rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h]; push_cast; ring

lemma int_inv_line (γ δ : ℂ) (hδ : δ ≠ 0) (b₁ b₂ : ℝ) (h : ∀ y : ℝ, γ + δ * y ∈ slitPlane) :
    ∫ y : ℝ in b₁..b₂, (γ + δ * y)⁻¹ = (log (γ + δ * b₂) - log (γ + δ * b₁)) / δ := by
  have hd : ∀ y ∈ uIcc b₁ b₂, HasDerivAt (fun y : ℝ => log (γ + δ * y) / δ) ((γ + δ * y)⁻¹) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => γ + δ * (y:ℂ)) δ y := by
      have := ((hasDerivAt_id y).ofReal_comp.const_mul δ).const_add γ
      simpa using this
    have h2 := (h1.clog_real (h y)).div_const δ
    have hne : γ + δ * (y:ℂ) ≠ 0 := slitPlane_ne_zero (h y)
    have e : δ / (γ + δ * (y:ℂ)) / δ = (γ + δ * (y:ℂ))⁻¹ := by field_simp
    rw [e] at h2
    exact h2
  have hint : IntervalIntegrable (fun y : ℝ => (γ + δ * y)⁻¹) volume b₁ b₂ := by
    apply Continuous.intervalIntegrable
    apply Continuous.inv₀ (by fun_prop)
    intro y
    exact slitPlane_ne_zero (h y)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

lemma rect_inv (x₀ y₀ A h₁ h₂ : ℝ) (hA : 0 < A) (h₁pos : 0 < h₁) (h₂pos : 0 < h₂) :
    (∫ x : ℝ in (x₀ - A)..(x₀ + A), ((x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I - (x₀ + y₀ * I))⁻¹)
    - (∫ x : ℝ in (x₀ - A)..(x₀ + A), ((x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I - (x₀ + y₀ * I))⁻¹)
    + I • (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), (((x₀ + A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I))⁻¹)
    - I • (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), (((x₀ - A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I))⁻¹)
    = 2 * π * I := by
  -- bottom
  have hB : (∫ x : ℝ in (x₀ - A)..(x₀ + A), ((x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I - (x₀ + y₀ * I))⁻¹)
      = log (A - h₂ * I) - log (-(A + h₂ * I)) := by
    have h := int_inv_line (-(x₀:ℂ) - h₂ * I) 1 one_ne_zero (x₀ - A) (x₀ + A) (by
      intro y; rw [mem_slitPlane_iff]; right; simp; exact h₂pos.ne')
    have e : ∀ x : ℝ, ((x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I - (x₀ + y₀ * I))⁻¹
        = (-(x₀:ℂ) - h₂ * I + 1 * x)⁻¹ := by
      intro x; congr 1; push_cast; ring
    simp only [e]
    rw [h]
    simp only [div_one]
    congr 2 <;> (push_cast; ring)
  have hT : (∫ x : ℝ in (x₀ - A)..(x₀ + A), ((x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I - (x₀ + y₀ * I))⁻¹)
      = log (A + h₁ * I) - log (-(A - h₁ * I)) := by
    have h := int_inv_line (-(x₀:ℂ) + h₁ * I) 1 one_ne_zero (x₀ - A) (x₀ + A) (by
      intro y; rw [mem_slitPlane_iff]; right; simp; exact h₁pos.ne')
    have e : ∀ x : ℝ, ((x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I - (x₀ + y₀ * I))⁻¹
        = (-(x₀:ℂ) + h₁ * I + 1 * x)⁻¹ := by
      intro x; congr 1; push_cast; ring
    simp only [e]
    rw [h]
    simp only [div_one]
    congr 2 <;> (push_cast; ring)
  have hR : (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), (((x₀ + A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I))⁻¹)
      = (log (A + h₁ * I) - log (A - h₂ * I)) / I := by
    have h := int_inv_line ((A:ℂ) - y₀ * I) I I_ne_zero (y₀ - h₂) (y₀ + h₁) (by
      intro y; rw [mem_slitPlane_iff]; left; simp; exact hA)
    have e : ∀ y : ℝ, (((x₀ + A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I))⁻¹
        = ((A:ℂ) - y₀ * I + I * y)⁻¹ := by
      intro y; congr 1; push_cast; ring
    simp only [e]
    rw [h]
    congr 3 <;> (push_cast; ring)
  have hL : (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), (((x₀ - A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I))⁻¹)
      = (log (A - h₁ * I) - log (A + h₂ * I)) / I := by
    have h := int_inv_line ((A:ℂ) + y₀ * I) (-I) (neg_ne_zero.mpr I_ne_zero) (y₀ - h₂) (y₀ + h₁) (by
      intro y; rw [mem_slitPlane_iff]; left; simp; exact hA)
    have e : ∀ y : ℝ, (((x₀ - A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I))⁻¹
        = -((A:ℂ) + y₀ * I + (-I) * y)⁻¹ := by
      intro y; rw [neg_inv]; congr 1; push_cast; ring
    simp only [e]
    rw [intervalIntegral.integral_neg, h]
    have e1 : (A:ℂ) + y₀ * I + -I * ((y₀ + h₁ : ℝ) : ℂ) = A - h₁ * I := by push_cast; ring
    have e2 : (A:ℂ) + y₀ * I + -I * ((y₀ - h₂ : ℝ) : ℂ) = A + h₂ * I := by push_cast; ring
    rw [e1, e2]
    field_simp
  rw [hB, hT, hR, hL]
  have l1 : log (-((A:ℂ) + h₂ * I)) = log ((A:ℂ) + h₂ * I) - π * I :=
    log_neg_of_im_pos (by simp; exact h₂pos)
  have l2 : log (-((A:ℂ) - h₁ * I)) = log ((A:ℂ) - h₁ * I) + π * I :=
    log_neg_of_im_neg (by simp; exact h₁pos)
  rw [l1, l2, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- Boundary integral of `g z / (z - z₀)` over a rectangle centred horizontally at `z₀`. -/
lemma rect_pole (g : ℂ → ℂ) (x₀ y₀ A h₁ h₂ : ℝ) (hA : 0 < A) (h₁pos : 0 < h₁) (h₂pos : 0 < h₂)
    (hg : DifferentiableOn ℂ g (Icc (x₀ - A) (x₀ + A) ×ℂ Icc (y₀ - h₂) (y₀ + h₁))) :
    (∫ x : ℝ in (x₀ - A)..(x₀ + A), g (x + ((y₀ - h₂ : ℝ) : ℂ) * I) /
        ((x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I - (x₀ + y₀ * I)))
    - (∫ x : ℝ in (x₀ - A)..(x₀ + A), g (x + ((y₀ + h₁ : ℝ) : ℂ) * I) /
        ((x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I - (x₀ + y₀ * I)))
    + I • (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), g (((x₀ + A : ℝ) : ℂ) + y * I) /
        (((x₀ + A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I)))
    - I • (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), g (((x₀ - A : ℝ) : ℂ) + y * I) /
        (((x₀ - A : ℝ) : ℂ) + y * I - (x₀ + y₀ * I)))
    = 2 * π * I * g (x₀ + y₀ * I) := by
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, z₀ = x₀ + y₀ * I := ⟨_, rfl⟩
  rw [← hz₀]
  have hz₀re : z₀.re = x₀ := by rw [hz₀]; simp
  have hz₀im : z₀.im = y₀ := by rw [hz₀]; simp
  have hnhds : (Icc (x₀ - A) (x₀ + A) ×ℂ Icc (y₀ - h₂) (y₀ + h₁)) ∈ 𝓝 z₀ := by
    have ho : IsOpen (Ioo (x₀ - A) (x₀ + A) ×ℂ Ioo (y₀ - h₂) (y₀ + h₁)) :=
      isOpen_Ioo.reProdIm isOpen_Ioo
    have hmem : z₀ ∈ (Ioo (x₀ - A) (x₀ + A) ×ℂ Ioo (y₀ - h₂) (y₀ + h₁)) := by
      rw [mem_reProdIm, hz₀re, hz₀im]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    refine mem_of_superset (ho.mem_nhds hmem) ?_
    exact reProdIm_subset_iff'.mpr (Or.inl ⟨Ioo_subset_Icc_self, Ioo_subset_Icc_self⟩)
  have hd : DifferentiableOn ℂ (dslope g z₀)
      (Icc (x₀ - A) (x₀ + A) ×ℂ Icc (y₀ - h₂) (y₀ + h₁)) :=
    (differentiableOn_dslope hnhds).mpr hg
  have hcont := hd.continuousOn
  have h0 := rect_zero (dslope g z₀) (x₀ - A) (x₀ + A) (y₀ - h₂) (y₀ + h₁)
    (by linarith) (by linarith) hd
  have h1 := rect_inv x₀ y₀ A h₁ h₂ hA h₁pos h₂pos
  rw [← hz₀] at h1
  -- pointwise decomposition
  have key : ∀ z : ℂ, z ≠ z₀ → g z / (z - z₀) = dslope g z₀ z + g z₀ * (z - z₀)⁻¹ := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    have : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    field_simp
    ring
  -- the four sides avoid z₀
  have nB : ∀ x : ℝ, (x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I ≠ z₀ := by
    intro x h; have := congrArg im h; simp [hz₀im] at this; linarith
  have nT : ∀ x : ℝ, (x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I ≠ z₀ := by
    intro x h; have := congrArg im h; simp [hz₀im] at this; linarith
  have nR : ∀ y : ℝ, (((x₀ + A : ℝ) : ℂ)) + y * I ≠ z₀ := by
    intro y h; have := congrArg re h; simp [hz₀re] at this; linarith
  have nL : ∀ y : ℝ, (((x₀ - A : ℝ) : ℂ)) + y * I ≠ z₀ := by
    intro y h; have := congrArg re h; simp [hz₀re] at this; linarith
  -- continuity of dslope along the sides
  have cB : ContinuousOn (fun x : ℝ => dslope g z₀ ((x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I))
      (uIcc (x₀ - A) (x₀ + A)) := by
    apply hcont.comp (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    rw [mem_reProdIm]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨hx, ⟨by linarith, by linarith⟩⟩
  have cT : ContinuousOn (fun x : ℝ => dslope g z₀ ((x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I))
      (uIcc (x₀ - A) (x₀ + A)) := by
    apply hcont.comp (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    rw [mem_reProdIm]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨hx, ⟨by linarith, by linarith⟩⟩
  have cR : ContinuousOn (fun y : ℝ => dslope g z₀ ((((x₀ + A : ℝ) : ℂ)) + y * I))
      (uIcc (y₀ - h₂) (y₀ + h₁)) := by
    apply hcont.comp (by fun_prop)
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    rw [mem_reProdIm]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨⟨by linarith, by linarith⟩, hy⟩
  have cL : ContinuousOn (fun y : ℝ => dslope g z₀ ((((x₀ - A : ℝ) : ℂ)) + y * I))
      (uIcc (y₀ - h₂) (y₀ + h₁)) := by
    apply hcont.comp (by fun_prop)
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    rw [mem_reProdIm]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨⟨by linarith, by linarith⟩, hy⟩
  -- continuity of the inverse along the sides
  have iB : Continuous (fun x : ℝ => g z₀ * ((x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I - z₀)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun x => sub_ne_zero.mpr (nB x)))
  have iT : Continuous (fun x : ℝ => g z₀ * ((x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I - z₀)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun x => sub_ne_zero.mpr (nT x)))
  have iR : Continuous (fun y : ℝ => g z₀ * ((((x₀ + A : ℝ) : ℂ)) + y * I - z₀)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y => sub_ne_zero.mpr (nR y)))
  have iL : Continuous (fun y : ℝ => g z₀ * ((((x₀ - A : ℝ) : ℂ)) + y * I - z₀)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y => sub_ne_zero.mpr (nL y)))
  simp only [fun x : ℝ => key _ (nB x), fun x : ℝ => key _ (nT x), fun y : ℝ => key _ (nR y),
    fun y : ℝ => key _ (nL y)]
  rw [intervalIntegral.integral_add cB.intervalIntegrable (iB.intervalIntegrable _ _),
    intervalIntegral.integral_add cT.intervalIntegrable (iT.intervalIntegrable _ _),
    intervalIntegral.integral_add cR.intervalIntegrable (iR.intervalIntegrable _ _),
    intervalIntegral.integral_add cL.intervalIntegrable (iL.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul] at h0 h1 ⊢
  linear_combination h0 + g z₀ * h1

/- ### From rectangles to full lines -/

lemma strip_limit (F : ℂ → ℂ) (x₀ b₁ b₂ : ℝ) (κ : ℂ)
    (hrect : ∀ᶠ A : ℝ in atTop,
      (∫ x : ℝ in (x₀ - A)..(x₀ + A), F (x + b₁ * I))
      - (∫ x : ℝ in (x₀ - A)..(x₀ + A), F (x + b₂ * I))
      + I • (∫ y : ℝ in b₁..b₂, F (((x₀ + A : ℝ) : ℂ) + y * I))
      - I • (∫ y : ℝ in b₁..b₂, F (((x₀ - A : ℝ) : ℂ) + y * I)) = κ)
    (hi₁ : Integrable (fun x : ℝ => F (x + b₁ * I)))
    (hi₂ : Integrable (fun x : ℝ => F (x + b₂ * I)))
    (φ : ℝ → ℝ) (hφ : Tendsto φ atTop (𝓝 0))
    (hR : ∀ᶠ A : ℝ in atTop, ∀ y ∈ uIcc b₁ b₂, ‖F (((x₀ + A : ℝ) : ℂ) + y * I)‖ ≤ φ A)
    (hL : ∀ᶠ A : ℝ in atTop, ∀ y ∈ uIcc b₁ b₂, ‖F (((x₀ - A : ℝ) : ℂ) + y * I)‖ ≤ φ A) :
    (∫ x : ℝ, F (x + b₁ * I)) - (∫ x : ℝ, F (x + b₂ * I)) = κ := by
  have ha : Tendsto (fun A : ℝ => x₀ - A) atTop atBot :=
    tendsto_atBot_add_const_left atTop x₀ tendsto_neg_atTop_atBot
  have hb : Tendsto (fun A : ℝ => x₀ + A) atTop atTop :=
    tendsto_atTop_add_const_left atTop x₀ tendsto_id
  have t1 := intervalIntegral_tendsto_integral hi₁ ha hb
  have t2 := intervalIntegral_tendsto_integral hi₂ ha hb
  have hφ' : Tendsto (fun A : ℝ => φ A * |b₂ - b₁|) atTop (𝓝 0) := by
    simpa using hφ.mul_const (|b₂ - b₁|)
  have t3 : Tendsto (fun A : ℝ => ∫ y : ℝ in b₁..b₂, F (((x₀ + A : ℝ) : ℂ) + y * I)) atTop
      (𝓝 0) := by
    apply squeeze_zero_norm' _ hφ'
    filter_upwards [hR] with A hA
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    exact hA y (uIoc_subset_uIcc hy)
  have t4 : Tendsto (fun A : ℝ => ∫ y : ℝ in b₁..b₂, F (((x₀ - A : ℝ) : ℂ) + y * I)) atTop
      (𝓝 0) := by
    apply squeeze_zero_norm' _ hφ'
    filter_upwards [hL] with A hA
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    exact hA y (uIoc_subset_uIcc hy)
  have t5 := ((t1.sub t2).add (t3.const_smul I)).sub (t4.const_smul I)
  simp only [smul_zero, add_zero, sub_zero] at t5
  have t6 : Tendsto (fun _ : ℝ => κ) atTop
      (𝓝 ((∫ x : ℝ, F (x + b₁ * I)) - (∫ x : ℝ, F (x + b₂ * I)))) := by
    refine t5.congr' ?_
    filter_upwards [hrect] with A hA
    exact hA
  exact (tendsto_nhds_unique tendsto_const_nhds t6).symm

/-- Cauchy for a rectangle: continuous on the closed rectangle, differentiable inside. -/
lemma rect_zero_cont (f : ℂ → ℂ) (a₁ a₂ b₁ b₂ : ℝ) (h1 : a₁ ≤ a₂) (h2 : b₁ ≤ b₂)
    (Hc : ContinuousOn f (Icc a₁ a₂ ×ℂ Icc b₁ b₂))
    (Hd : ∀ z ∈ Ioo a₁ a₂ ×ℂ Ioo b₁ b₂, DifferentiableAt ℂ f z) :
    (∫ x : ℝ in a₁..a₂, f (x + b₁ * I)) - (∫ x : ℝ in a₁..a₂, f (x + b₂ * I)) +
      I • (∫ y : ℝ in b₁..b₂, f (a₂ + y * I)) - I • (∫ y : ℝ in b₁..b₂, f (a₁ + y * I)) = 0 := by
  have h := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f
    (a₁ + b₁ * I) (a₂ + b₂ * I) ∅ countable_empty
    (by simpa [uIcc_of_le h1, uIcc_of_le h2] using Hc)
    (by simpa [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2] using Hd)
  simpa using h

/- ### The kernel `2 i sin(π x)` -/

lemma two_I_sin_eq (x : ℂ) :
    2*I*sin (π*x) = cexp (π * I * x) - cexp (-(π * I * x)) := by
  have e1 : -((π:ℂ) * x) * I = -(π * I * x) := by ring
  have e2 : ((π:ℂ) * x) * I = π * I * x := by ring
  rw [Complex.sin, e1, e2]
  linear_combination (cexp (-(π * I * x)) - cexp (π * I * x)) * I_sq

lemma two_I_sin_eq_zero_iff (x : ℂ) : 2*I*sin (π*x) = 0 ↔ ∃ m : ℤ, x = m := by
  have h2 : (2*I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_eq_zero, or_iff_right h2, Complex.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, mul_left_cancel₀ hpi (by rw [hk]; ring)⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩

lemma norm_two_I_sin_ge (x : ℂ) :
    Real.exp (π * |x.im|) - Real.exp (-(π * |x.im|)) ≤ ‖2*I*sin (π*x)‖ := by
  rw [two_I_sin_eq]
  have h1 : ‖cexp (π * I * x)‖ = Real.exp (-(π * x.im)) := by
    rw [norm_exp]; congr 1; simp
  have h2 : ‖cexp (-(π * I * x))‖ = Real.exp (π * x.im) := by
    rw [norm_exp]; congr 1; simp
  rcases le_total 0 x.im with h | h
  · rw [abs_of_nonneg h]
    have := norm_sub_norm_le (cexp (-(π * I * x))) (cexp (π * I * x))
    rw [h1, h2, norm_sub_rev] at this
    exact this
  · rw [abs_of_nonpos h]
    have := norm_sub_norm_le (cexp (π * I * x)) (cexp (-(π * I * x)))
    rw [h1, h2] at this
    have e : π * -x.im = -(π * x.im) := by ring
    rw [e, neg_neg]
    exact this

lemma one_le_norm_two_I_sin {x : ℂ} (h : 1/2 ≤ |x.im|) : 1 ≤ ‖2*I*sin (π*x)‖ := by
  refine le_trans ?_ (norm_two_I_sin_ge x)
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have h1 : (1 : ℝ) ≤ π * |x.im| := by nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp (π * |x.im|) := by
    have := Real.add_one_le_exp (π * |x.im|)
    linarith
  have h3 : Real.exp (-(π * |x.im|)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    linarith
  linarith

/- ### The line `x = c + (1+i) y` -/

lemma line_re (c y : ℝ) : ((c:ℂ) + (1+I)*y).re = c + y := by simp

lemma line_im (c y : ℝ) : ((c:ℂ) + (1+I)*y).im = y := by simp

lemma line_kernel_ne_zero {c : ℝ} (hc : ∀ m : ℤ, c ≠ m) (y : ℝ) :
    2*I*sin (π*((c:ℂ) + (1+I)*y)) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := (two_I_sin_eq_zero_iff _).mp h
  have h1 := congrArg im hm
  rw [line_im] at h1
  have hy : y = 0 := by simpa using h1
  rw [hy] at hm
  have h2 := congrArg re hm
  simp at h2
  exact hc m h2

lemma norm_one_add_I_le : ‖(1:ℂ)+I‖ ≤ 2 := by
  calc ‖(1:ℂ)+I‖ ≤ ‖(1:ℂ)‖ + ‖I‖ := norm_add_le _ _
    _ = 2 := by rw [norm_one, norm_I]; norm_num

/- ### Gaussian bounds -/

lemma gauss_le_lin {κ : ℝ} (hκ : 0 < κ) (B y : ℝ) :
    -κ*y^2 + B*|y| ≤ (B+1)^2/(4*κ) - |y| := by
  have ht : y^2 = |y|^2 := (sq_abs y).symm
  rw [ht]
  generalize |y| = t
  have h : (B+1)^2/(4*κ) - t - (-κ*t^2 + B*t) = (2*κ*t - (B+1))^2/(4*κ) := by
    field_simp; ring
  have h2 : 0 ≤ (2*κ*t - (B+1))^2/(4*κ) := by positivity
  linarith

lemma gauss_le_sq {κ : ℝ} (hκ : 0 < κ) (B y : ℝ) :
    -κ*y^2 + B*|y| ≤ B^2/(2*κ) + -(κ/2)*y^2 := by
  have ht : y^2 = |y|^2 := (sq_abs y).symm
  rw [ht]
  generalize |y| = t
  have h : B^2/(2*κ) + -(κ/2)*t^2 - (-κ*t^2 + B*t) = (κ*t - B)^2/(2*κ) := by
    field_simp; ring
  have h2 : 0 ≤ (κ*t - B)^2/(2*κ) := by positivity
  linarith

/-- A continuous function with a Gaussian bound outside a bounded set is integrable. -/
lemma integrable_of_tail {f : ℝ → ℂ} {C κ B R : ℝ} (hκ : 0 < κ) (hf : Continuous f)
    (hbd : ∀ y : ℝ, R ≤ |y| → ‖f y‖ ≤ C * Real.exp (-κ*y^2 + B*|y|)) : Integrable f := by
  have h1 : IntegrableOn f (Icc (-|R|) |R|) := hf.continuousOn.integrableOn_Icc
  have h2 : IntegrableOn f (Icc (-|R|) |R|)ᶜ := by
    have hg : Integrable (fun y : ℝ => |C| * Real.exp (B^2/(2*κ)) * Real.exp (-(κ/2) * y^2)) :=
      (integrable_exp_neg_mul_sq (by positivity : (0:ℝ) < κ/2)).const_mul _
    refine Integrable.mono' hg.integrableOn hf.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc.compl).mpr (Filter.Eventually.of_forall fun y hy => ?_)
    have hy' : R ≤ |y| := by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hy
      have hR := le_abs_self R
      rcases hy with h | h
      · linarith [neg_le_abs y]
      · linarith [le_abs_self y]
    refine (hbd y hy').trans ?_
    calc C * Real.exp (-κ*y^2 + B*|y|) ≤ |C| * Real.exp (-κ*y^2 + B*|y|) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * Real.exp (B^2/(2*κ) + -(κ/2)*y^2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (gauss_le_sq hκ B y)) (abs_nonneg C)
      _ = |C| * Real.exp (B^2/(2*κ)) * Real.exp (-(κ/2) * y^2) := by rw [Real.exp_add]; ring
  have h3 := h1.union h2
  rwa [union_compl_self, integrableOn_univ] at h3

/-- The line integrand `H/(2i sin π·)·(1+i)` is integrable on a line through a non-integer. -/
lemma integrable_line {H : ℂ → ℂ} {c C κ B : ℝ} (hκ : 0 < κ) (hc : ∀ m : ℤ, c ≠ m)
    (hcont : Continuous (fun y : ℝ => H ((c:ℂ) + (1+I)*y)))
    (hbd : ∀ y : ℝ, ‖H ((c:ℂ) + (1+I)*y)‖ ≤ C * Real.exp (-κ*y^2 + B*|y|)) :
    Integrable (fun y : ℝ =>
      H ((c:ℂ) + (1+I)*y) / (2*I*sin (π*((c:ℂ) + (1+I)*y))) * (1+I)) := by
  have hcont' : Continuous (fun y : ℝ =>
      H ((c:ℂ) + (1+I)*y) / (2*I*sin (π*((c:ℂ) + (1+I)*y))) * (1+I)) :=
    (hcont.div (by fun_prop) (line_kernel_ne_zero hc)).mul continuous_const
  refine integrable_of_tail (C := 2*C) (B := B) (R := 1/2) hκ hcont' (fun y hy => ?_)
  rw [norm_mul, norm_div]
  have h1 := one_le_norm_two_I_sin (x := (c:ℂ) + (1+I)*y) (by rw [line_im]; exact hy)
  have h2 : ‖H ((c:ℂ) + (1+I)*y)‖ / ‖2*I*sin (π*((c:ℂ) + (1+I)*y))‖ ≤ C * Real.exp (-κ*y^2 + B*|y|) :=
    (div_le_self (norm_nonneg _) h1).trans (hbd y)
  calc ‖H ((c:ℂ) + (1+I)*y)‖ / ‖2*I*sin (π*((c:ℂ) + (1+I)*y))‖ * ‖(1:ℂ)+I‖
      ≤ C * Real.exp (-κ*y^2 + B*|y|) * 2 :=
        mul_le_mul h2 norm_one_add_I_le (norm_nonneg _) ((div_nonneg (norm_nonneg _) (norm_nonneg _)).trans h2)
    _ = 2*C * Real.exp (-κ*y^2 + B*|y|) := by ring

/- ### Rotation: `x = (1+i) u` turns the line through `c` into `Im u = -c/2` -/

lemma rot (ρ η : ℝ) :
    (1+I) * ((ρ:ℂ) + η * I) = ((-2*η : ℝ) : ℂ) + (1+I) * ((ρ + η : ℝ) : ℂ) := by
  push_cast
  linear_combination (η:ℂ) * I_sq

lemma rot_re_sub_im (u : ℂ) : ((1+I)*u).re - ((1+I)*u).im = -2*u.im := by
  simp; ring

/-- From the rectangle identity (all half-widths) to the two slanted lines. -/
lemma strip_core {F : ℂ → ℂ} {c₁ c₂ b₁ b₂ C κ B R x₀ : ℝ} {K : ℂ} (hκ : 0 < κ)
    (hb₁ : b₁ = -c₂/2) (hb₂ : b₂ = -c₁/2) (hc : c₁ ≤ c₂)
    (hrect : ∀ A : ℝ, 0 < A →
      (∫ x : ℝ in (x₀ - A)..(x₀ + A), F ((1+I) * (x + b₁ * I)) * (1+I))
      - (∫ x : ℝ in (x₀ - A)..(x₀ + A), F ((1+I) * (x + b₂ * I)) * (1+I))
      + I • (∫ y : ℝ in b₁..b₂, F ((1+I) * (((x₀ + A : ℝ) : ℂ) + y * I)) * (1+I))
      - I • (∫ y : ℝ in b₁..b₂, F ((1+I) * (((x₀ - A : ℝ) : ℂ) + y * I)) * (1+I)) = K)
    (hi₁ : Integrable (fun y : ℝ => F ((c₁:ℂ) + (1+I)*y) * (1+I)))
    (hi₂ : Integrable (fun y : ℝ => F ((c₂:ℂ) + (1+I)*y) * (1+I)))
    (hbd : ∀ c ∈ Icc c₁ c₂, ∀ y : ℝ, R ≤ |y| →
      ‖F ((c:ℂ) + (1+I)*y)‖ ≤ C * Real.exp (-κ*y^2 + B*|y|)) :
    (∫ y : ℝ, F ((c₂:ℂ) + (1+I)*y) * (1+I)) - (∫ y : ℝ, F ((c₁:ℂ) + (1+I)*y) * (1+I)) = K := by
  have line : ∀ c b : ℝ, b = -c/2 → ∀ ρ : ℝ,
      F ((1+I) * ((ρ:ℂ) + b * I)) * (1+I) = F ((c:ℂ) + (1+I) * ((ρ + b : ℝ) : ℂ)) * (1+I) := by
    intro c b hb ρ
    rw [rot]
    have e : ((-2*b : ℝ) : ℂ) = c := by rw [hb]; push_cast; ring
    rw [e]
  have hint : ∀ c b : ℝ, b = -c/2 → Integrable (fun y : ℝ => F ((c:ℂ) + (1+I)*y) * (1+I)) →
      Integrable (fun ρ : ℝ => F ((1+I) * ((ρ:ℂ) + b * I)) * (1+I)) := by
    intro c b hb hi
    have h := hi.comp_add_right b
    exact h.congr (Filter.Eventually.of_forall fun ρ => (line c b hb ρ).symm)
  have hval : ∀ c b : ℝ, b = -c/2 →
      (∫ ρ : ℝ, F ((1+I) * ((ρ:ℂ) + b * I)) * (1+I)) = ∫ y : ℝ, F ((c:ℂ) + (1+I)*y) * (1+I) := by
    intro c b hb
    rw [← integral_add_right_eq_self (fun y : ℝ => F ((c:ℂ) + (1+I)*y) * (1+I)) b]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ρ => line c b hb ρ)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |x₀| + |c₁| + |c₂| := ⟨_, rfl⟩
  have hφ : Tendsto (fun A : ℝ => 2 * (|C| * Real.exp ((B+1)^2/(4*κ) + D - A))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun A : ℝ => (B+1)^2/(4*κ) + D + -A) atTop atBot :=
      tendsto_atBot_add_const_left atTop ((B+1)^2/(4*κ) + D) tendsto_neg_atTop_atBot
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (2 * |C|)
    rw [mul_zero] at h2
    refine h2.congr (fun A => ?_)
    simp only [Function.comp]
    rw [← sub_eq_add_neg]; ring
  have side : ∀ ξ A : ℝ, R + D ≤ A → |ξ - x₀| = A → ∀ η ∈ uIcc b₁ b₂,
      ‖F ((1+I) * ((ξ:ℂ) + η * I)) * (1+I)‖
        ≤ 2 * (|C| * Real.exp ((B+1)^2/(4*κ) + D - A)) := by
    intro ξ A hA hξ η hη
    rw [uIcc_of_le (by rw [hb₁, hb₂]; linarith), mem_Icc, hb₁, hb₂] at hη
    rw [rot]
    have hcmem : -2*η ∈ Icc c₁ c₂ := by
      rw [mem_Icc]; constructor <;> linarith [hη.1, hη.2]
    have hηabs : |η| ≤ |c₁| + |c₂| := by
      rw [abs_le]; constructor
      · linarith [hη.1, le_abs_self c₂, abs_nonneg c₁, abs_nonneg c₂]
      · linarith [hη.2, neg_abs_le c₁, abs_nonneg c₂, abs_nonneg c₁]
    have hy : A - D ≤ |ξ + η| := by
      have h1 : |ξ - x₀| ≤ |ξ + η| + |x₀ + η| := by
        have e : ξ - x₀ = (ξ + η) + -(x₀ + η) := by ring
        rw [e]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      have h2 : |x₀ + η| ≤ |x₀| + |η| := abs_add_le _ _
      linarith
    have hb := hbd (-2*η) hcmem (ξ + η) (by linarith)
    have hg := gauss_le_lin hκ B (ξ + η)
    have hC : C * Real.exp (-κ*(ξ+η)^2 + B*|ξ+η|)
        ≤ |C| * Real.exp ((B+1)^2/(4*κ) + D - A) := by
      calc C * Real.exp (-κ*(ξ+η)^2 + B*|ξ+η|) ≤ |C| * Real.exp (-κ*(ξ+η)^2 + B*|ξ+η|) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
        _ ≤ |C| * Real.exp ((B+1)^2/(4*κ) + D - A) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg C)
    rw [norm_mul]
    calc ‖F (((-2*η : ℝ) : ℂ) + (1+I) * ((ξ + η : ℝ) : ℂ))‖ * ‖(1:ℂ)+I‖
        ≤ (|C| * Real.exp ((B+1)^2/(4*κ) + D - A)) * 2 :=
          mul_le_mul (hb.trans hC) norm_one_add_I_le (norm_nonneg _) (by positivity)
      _ = 2 * (|C| * Real.exp ((B+1)^2/(4*κ) + D - A)) := by ring
  have key := strip_limit (fun u => F ((1+I) * u) * (1+I)) x₀ b₁ b₂ K
    (Filter.eventually_atTop.mpr ⟨1, fun A hA => hrect A (by linarith)⟩)
    (hint c₂ b₁ hb₁ hi₂) (hint c₁ b₂ hb₂ hi₁)
    (fun A => 2 * (|C| * Real.exp ((B+1)^2/(4*κ) + D - A))) hφ
    (Filter.eventually_atTop.mpr ⟨max (R + D) 0, fun A hA y hy =>
      side (x₀ + A) A ((le_max_left _ _).trans hA)
        (by rw [add_sub_cancel_left, abs_of_nonneg ((le_max_right _ _).trans hA)]) y hy⟩)
    (Filter.eventually_atTop.mpr ⟨max (R + D) 0, fun A hA y hy =>
      side (x₀ - A) A ((le_max_left _ _).trans hA)
        (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg ((le_max_right _ _).trans hA)]) y hy⟩)
  beta_reduce at key
  rw [hval c₂ b₁ hb₁, hval c₁ b₂ hb₂] at key
  exact key

/- ### The strip lemma -/

/-- No pole: `F` continuous on the closed strip between the lines through `c₁ ≤ c₂`, differentiable
in the open strip, Gaussian decay far out. -/
theorem strip_free {F : ℂ → ℂ} {c₁ c₂ C κ B R : ℝ} (hκ : 0 < κ) (hc : c₁ ≤ c₂)
    (hcont : ContinuousOn F {x : ℂ | c₁ ≤ x.re - x.im ∧ x.re - x.im ≤ c₂})
    (hdiff : ∀ x : ℂ, c₁ < x.re - x.im → x.re - x.im < c₂ → DifferentiableAt ℂ F x)
    (hbd : ∀ c ∈ Set.Icc c₁ c₂, ∀ y : ℝ, R ≤ |y| →
      ‖F ((c:ℂ) + (1+I)*y)‖ ≤ C * Real.exp (-κ*y^2 + B*|y|)) :
    (∫ y : ℝ, F ((c₂:ℂ) + (1+I)*y) * (1+I)) = ∫ y : ℝ, F ((c₁:ℂ) + (1+I)*y) * (1+I) := by
  have hline : ∀ c ∈ Icc c₁ c₂, Integrable (fun y : ℝ => F ((c:ℂ) + (1+I)*y) * (1+I)) := by
    intro c hcm
    have hc' : Continuous (fun y : ℝ => F ((c:ℂ) + (1+I)*y)) := by
      refine hcont.comp_continuous (by fun_prop) (fun y => ?_)
      show c₁ ≤ ((c:ℂ) + (1+I)*y).re - ((c:ℂ) + (1+I)*y).im ∧
        ((c:ℂ) + (1+I)*y).re - ((c:ℂ) + (1+I)*y).im ≤ c₂
      rw [line_re, line_im]
      constructor <;> linarith [hcm.1, hcm.2]
    exact (integrable_of_tail hκ hc' (hbd c hcm)).mul_const _
  rw [← sub_eq_zero]
  refine strip_core (x₀ := 0) (b₁ := -c₂/2) (b₂ := -c₁/2) hκ rfl rfl hc (fun A hA => ?_)
    (hline c₁ ⟨le_rfl, hc⟩) (hline c₂ ⟨hc, le_rfl⟩) hbd
  refine rect_zero_cont (fun u => F ((1+I)*u) * (1+I)) (0 - A) (0 + A) (-c₂/2) (-c₁/2)
    (by linarith) (by linarith) ?_ ?_
  · refine ContinuousOn.mul (ContinuousOn.comp (g := F) (f := fun u : ℂ => (1+I)*u) hcont
      (by fun_prop) (fun u hu => ?_)) continuousOn_const
    rw [mem_reProdIm, mem_Icc, mem_Icc] at hu
    show c₁ ≤ ((1+I)*u).re - ((1+I)*u).im ∧ ((1+I)*u).re - ((1+I)*u).im ≤ c₂
    rw [rot_re_sub_im]
    constructor <;> linarith [hu.2.1, hu.2.2]
  · intro u hu
    rw [mem_reProdIm, mem_Ioo, mem_Ioo] at hu
    have hF : DifferentiableAt ℂ F ((1+I)*u) :=
      hdiff _ (by rw [rot_re_sub_im]; linarith [hu.2.2]) (by rw [rot_re_sub_im]; linarith [hu.2.1])
    exact (DifferentiableAt.comp (g := F) (f := fun u : ℂ => (1+I)*u) u hF (by fun_prop)).mul_const _

/-- One simple pole: the closed strip between the lines through `c₁ < n < c₂` contains the integer
`n` and no other. -/
theorem strip_pole {H : ℂ → ℂ} {c₁ c₂ C κ B : ℝ} {n : ℕ} (hκ : 0 < κ)
    (h1 : (n:ℝ) - 1 < c₁) (h1n : c₁ < n) (hn2 : (n:ℝ) < c₂) (h2 : c₂ < n + 1)
    (hH : ∀ c ∈ Set.Icc c₁ c₂, ∀ y : ℝ, DifferentiableAt ℂ H ((c:ℂ) + (1+I)*y))
    (hbd : ∀ c ∈ Set.Icc c₁ c₂, ∀ y : ℝ,
      ‖H ((c:ℂ) + (1+I)*y)‖ ≤ C * Real.exp (-κ*y^2 + B*|y|)) :
    (∫ y : ℝ, H ((c₂:ℂ) + (1+I)*y) / (2*I*sin (Real.pi*((c₂:ℂ) + (1+I)*y))) * (1+I))
      - (∫ y : ℝ, H ((c₁:ℂ) + (1+I)*y) / (2*I*sin (Real.pi*((c₁:ℂ) + (1+I)*y))) * (1+I))
      = (-1)^n * H n := by
  have hc : c₁ ≤ c₂ := by linarith
  -- the only integer in the closed strip is n
  have hint_c : ∀ c ∈ Icc c₁ c₂, ∀ m : ℤ, c = m → m = n := by
    intro c hcm m hm
    have h3 : (((n:ℤ) - 1 : ℤ) : ℝ) < m := by push_cast; rw [← hm]; linarith [hcm.1]
    have h4 : (m:ℝ) < (((n:ℤ) + 1 : ℤ) : ℝ) := by push_cast; rw [← hm]; linarith [hcm.2]
    have h5 : (n:ℤ) - 1 < m := by exact_mod_cast h3
    have h6 : m < (n:ℤ) + 1 := by exact_mod_cast h4
    omega
  have hc₁ : ∀ m : ℤ, c₁ ≠ m := by
    intro m hm
    have h := hint_c c₁ ⟨le_rfl, hc⟩ m hm
    rw [h] at hm; push_cast at hm; linarith
  have hc₂ : ∀ m : ℤ, c₂ ≠ m := by
    intro m hm
    have h := hint_c c₂ ⟨hc, le_rfl⟩ m hm
    rw [h] at hm; push_cast at hm; linarith
  have hcontH : ∀ c ∈ Icc c₁ c₂, Continuous (fun y : ℝ => H ((c:ℂ) + (1+I)*y)) := by
    intro c hcm
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact ContinuousAt.comp (g := H) (f := fun y : ℝ => (c:ℂ) + (1+I)*y)
      (hH c hcm y).continuousAt (Continuous.continuousAt (by fun_prop))
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun x => H x / (2*I*sin (π*x)) := ⟨_, rfl⟩
  have hFx : ∀ x, F x = H x / (2*I*sin (π*x)) := fun x => by rw [hF]
  have hi : ∀ c ∈ Icc c₁ c₂, (∀ m : ℤ, c ≠ m) →
      Integrable (fun y : ℝ => F ((c:ℂ) + (1+I)*y) * (1+I)) := by
    intro c hmem hcm
    simp only [hFx]
    exact integrable_line hκ hcm (hcontH c hmem) (hbd c hmem)
  have hbdF : ∀ c ∈ Icc c₁ c₂, ∀ y : ℝ, 1/2 ≤ |y| →
      ‖F ((c:ℂ) + (1+I)*y)‖ ≤ C * Real.exp (-κ*y^2 + B*|y|) := by
    intro c hcm y hy
    rw [hFx, norm_div]
    have h1 := one_le_norm_two_I_sin (x := (c:ℂ) + (1+I)*y) (by rw [line_im]; exact hy)
    exact (div_le_self (norm_nonneg _) h1).trans (hbd c hcm y)
  -- the pole in the rotated plane
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = n/2 := ⟨_, rfl⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = -n/2 := ⟨_, rfl⟩
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (n - c₁)/2 := ⟨_, rfl⟩
  obtain ⟨h₂, hh₂⟩ : ∃ h₂ : ℝ, h₂ = (c₂ - n)/2 := ⟨_, rfl⟩
  have h₁pos : 0 < h₁ := by rw [hh₁]; linarith
  have h₂pos : 0 < h₂ := by rw [hh₂]; linarith
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℂ, u₀ = x₀ + y₀ * I := ⟨_, rfl⟩
  have hu₀re : u₀.re = x₀ := by rw [hu₀]; simp
  have hu₀im : u₀.im = y₀ := by rw [hu₀]; simp
  have hu₀n : (1+I) * u₀ = n := by
    rw [hu₀, rot, hx₀, hy₀]; push_cast; ring
  have h1I : (1:ℂ) + I ≠ 0 := by
    intro h
    have := congrArg re h
    simp at this
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  -- the kernel in the rotated plane and its divided difference
  obtain ⟨s, hs⟩ : ∃ s : ℂ → ℂ, s = fun u => 2*I*sin (π*((1+I)*u)) := ⟨_, rfl⟩
  have hsx : ∀ u, s u = 2*I*sin (π*((1+I)*u)) := fun u => by rw [hs]
  have hsd : Differentiable ℂ s := by rw [hs]; fun_prop
  have hs0 : s u₀ = 0 := by
    rw [hsx, hu₀n]; exact (two_I_sin_eq_zero_iff _).mpr ⟨n, by simp⟩
  have hderiv : HasDerivAt s (2*I*(cos (π*((1+I)*u₀)) * (π*(1+I)))) u₀ := by
    rw [hs]
    have hlin : HasDerivAt (fun u : ℂ => (π:ℂ)*((1+I)*u)) (π*(1+I)) u₀ := by
      have h := ((hasDerivAt_id u₀).const_mul ((1:ℂ)+I)).const_mul (π:ℂ)
      simpa using h
    exact hlin.csin.const_mul (2*I)
  have hψ0 : dslope s u₀ u₀ = 2*I*((-1)^n * (π*(1+I))) := by
    rw [dslope_same, hderiv.deriv, hu₀n]
    have e : cos ((π:ℂ) * (n:ℂ)) = (-1)^n := by
      have e1 : (π:ℂ) * (n:ℂ) = ((n * π : ℝ) : ℂ) := by push_cast; ring
      rw [e1, ← ofReal_cos, Real.cos_nat_mul_pi]
      push_cast; rfl
    rw [e]
  have hεne : ((-1:ℂ))^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hψ0ne : dslope s u₀ u₀ ≠ 0 := by
    rw [hψ0]
    exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (mul_ne_zero hεne (mul_ne_zero hpi h1I))
  have hψu : ∀ u, u ≠ u₀ → dslope s u₀ u * (u - u₀) = s u := by
    intro u hu
    rw [dslope_of_ne _ hu, slope_def_field, hs0, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hu)]
  have hψd : Differentiable ℂ (dslope s u₀) := by
    have h := (differentiableOn_dslope (univ_mem : (univ : Set ℂ) ∈ 𝓝 u₀)).mpr hsd.differentiableOn
    exact differentiableOn_univ.mp h
  -- on the closed strip the kernel vanishes only at u₀
  have hψne : ∀ u : ℂ, -2*u.im ∈ Icc c₁ c₂ → dslope s u₀ u ≠ 0 := by
    intro u hcm
    by_cases hu : u = u₀
    · rw [hu]; exact hψ0ne
    · intro h0
      have hsu : s u = 0 := by rw [← hψu u hu, h0, zero_mul]
      rw [hsx] at hsu
      obtain ⟨m, hm⟩ := (two_I_sin_eq_zero_iff _).mp hsu
      have him : u.re + u.im = 0 := by
        have h := congrArg im hm
        simp at h
        linarith
      have hre : u.re - u.im = m := by
        have h := congrArg re hm
        simp at h
        linarith
      have hmn : m = n := hint_c (-2*u.im) hcm m (by linarith)
      rw [hmn] at hre
      push_cast at hre
      apply hu
      apply Complex.ext
      · rw [hu₀re, hx₀]; linarith
      · rw [hu₀im, hy₀]; linarith
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun u => H ((1+I)*u) * (1+I) / dslope s u₀ u := ⟨_, rfl⟩
  have hgx : ∀ u, g u = H ((1+I)*u) * (1+I) / dslope s u₀ u := fun u => by rw [hg]
  have key : ∀ u, u ≠ u₀ → g u / (u - u₀) = F ((1+I)*u) * (1+I) := by
    intro u hu
    rw [hgx, hFx, ← hsx u, div_div, hψu u hu]
    ring
  have hgd : ∀ A : ℝ, DifferentiableOn ℂ g (Icc (x₀ - A) (x₀ + A) ×ℂ Icc (y₀ - h₂) (y₀ + h₁)) := by
    intro A u hu
    rw [mem_reProdIm, mem_Icc, mem_Icc] at hu
    have hcm : -2*u.im ∈ Icc c₁ c₂ := by
      rw [mem_Icc]; constructor <;> linarith [hu.2.1, hu.2.2]
    have hHd : DifferentiableAt ℂ H ((1+I)*u) := by
      have h := hH (-2*u.im) hcm (u.re + u.im)
      have e : ((-2*u.im : ℝ) : ℂ) + (1+I)*((u.re + u.im : ℝ) : ℂ) = (1+I)*u := by
        rw [← rot, re_add_im]
      rwa [e] at h
    rw [hg]
    exact (((DifferentiableAt.comp (g := H) (f := fun u : ℂ => (1+I)*u) u hHd
      (by fun_prop)).mul_const (1+I)).div (hψd u) (hψne u hcm)).differentiableWithinAt
  have hrect : ∀ A : ℝ, 0 < A →
      (∫ x : ℝ in (x₀ - A)..(x₀ + A), F ((1+I) * (x + ((y₀ - h₂ : ℝ) : ℂ) * I)) * (1+I))
      - (∫ x : ℝ in (x₀ - A)..(x₀ + A), F ((1+I) * (x + ((y₀ + h₁ : ℝ) : ℂ) * I)) * (1+I))
      + I • (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), F ((1+I) * (((x₀ + A : ℝ) : ℂ) + y * I)) * (1+I))
      - I • (∫ y : ℝ in (y₀ - h₂)..(y₀ + h₁), F ((1+I) * (((x₀ - A : ℝ) : ℂ) + y * I)) * (1+I))
      = (-1)^n * H n := by
    intro A hA
    have hp := rect_pole g x₀ y₀ A h₁ h₂ hA h₁pos h₂pos (hgd A)
    rw [← hu₀] at hp
    have nB : ∀ x : ℝ, (x:ℂ) + ((y₀ - h₂ : ℝ) : ℂ) * I ≠ u₀ := by
      intro x h; have := congrArg im h; simp [hu₀im] at this; linarith
    have nT : ∀ x : ℝ, (x:ℂ) + ((y₀ + h₁ : ℝ) : ℂ) * I ≠ u₀ := by
      intro x h; have := congrArg im h; simp [hu₀im] at this; linarith
    have nR : ∀ y : ℝ, (((x₀ + A : ℝ) : ℂ)) + y * I ≠ u₀ := by
      intro y h; have := congrArg re h; simp [hu₀re] at this; linarith
    have nL : ∀ y : ℝ, (((x₀ - A : ℝ) : ℂ)) + y * I ≠ u₀ := by
      intro y h; have := congrArg re h; simp [hu₀re] at this; linarith
    simp only [fun x : ℝ => key _ (nB x), fun x : ℝ => key _ (nT x), fun y : ℝ => key _ (nR y),
      fun y : ℝ => key _ (nL y)] at hp
    rw [hp, hgx, hψ0, hu₀n]
    have hinv : ((-1:ℂ)^n)⁻¹ = (-1)^n := by
      apply inv_eq_of_mul_eq_one_left
      rw [← mul_pow]; norm_num
    have e : 2 * (π:ℂ) * I * (H n * (1+I) / (2*I*((-1)^n * (π*(1+I))))) = ((-1:ℂ)^n)⁻¹ * H n := by
      field_simp
    rw [e, hinv]
  have hfin := strip_core (F := F) (x₀ := x₀) (b₁ := y₀ - h₂) (b₂ := y₀ + h₁) hκ
    (by rw [hy₀, hh₂]; ring) (by rw [hy₀, hh₁]; ring) hc hrect
    (hi c₁ ⟨le_rfl, hc⟩ hc₁) (hi c₂ ⟨hc, le_rfl⟩ hc₂) hbdF
  simp only [hFx] at hfin
  exact hfin

end RSS

namespace M1

open Real MeasureTheory

/- ### The line through 1/2 in direction 1+i -/

lemma normSq_sin_line (y : ℝ) :
    Complex.normSq (Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y)))
      = Real.cos (π*y)^2 + Real.sinh (π*y)^2 := by
  have hz : (π*((1/2:ℂ) + (1+Complex.I)*y)) = ((π*(1/2 + y) : ℝ) : ℂ) + ((π*y : ℝ):ℂ)*Complex.I := by
    push_cast; ring
  rw [hz, Complex.sin_add_mul_I]
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero,
    zero_add]
  have h1 : Real.sin (π*(1/2 + y)) = Real.cos (π*y) := by
    have : π*(1/2 + y) = π*y + π/2 := by ring
    rw [this, Real.sin_add_pi_div_two]
  have h2 : Real.cos (π*(1/2 + y)) = -Real.sin (π*y) := by
    have : π*(1/2 + y) = π*y + π/2 := by ring
    rw [this, Real.cos_add_pi_div_two]
  rw [h1, h2]
  have h3 := Real.cosh_sq (π*y)
  have h4 := Real.sin_sq_add_cos_sq (π*y)
  nlinarith [h3, h4, sq_nonneg (Real.sinh (π*y)), sq_nonneg (Real.sin (π*y))]

lemma one_le_norm_sin_line (y : ℝ) :
    1 ≤ ‖Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))‖ := by
  have h := normSq_sin_line y
  rw [Complex.normSq_eq_norm_sq] at h
  have h1 : Real.sin (π*y)^2 ≤ Real.sinh (π*y)^2 := by
    have e1 : |Real.sin (π*y)| ≤ |π*y| := Real.abs_sin_le_abs
    have e2 : |π*y| ≤ |Real.sinh (π*y)| := by
      rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
    exact sq_le_sq.mpr (e1.trans e2)
  have h4 := Real.sin_sq_add_cos_sq (π*y)
  have : 1 ≤ ‖Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))‖^2 := by rw [h]; linarith
  nlinarith [norm_nonneg (Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y)))]

lemma sin_line_ne_zero (y : ℝ) :
    Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y)) ≠ 0 := by
  intro h
  have := one_le_norm_sin_line y
  rw [h, norm_zero] at this
  linarith

lemma two_I_sin (z : ℂ) :
    2*Complex.I*Complex.sin z = Complex.exp (z*Complex.I) - Complex.exp (-z*Complex.I) := by
  rw [Complex.sin]
  linear_combination (Complex.exp (-z*Complex.I) - Complex.exp (z*Complex.I)) * Complex.I_sq

lemma norm_one_add_I : ‖(1:ℂ)+Complex.I‖ = √2 := by
  rw [Complex.norm_def, Complex.normSq_apply]; norm_num

/- ### The integrand -/

lemma exponent_eq (b : ℂ) (y : ℝ) :
    π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2 - b*((1/2:ℂ) + (1+Complex.I)*y)
      = -(2*π:ℂ) * (y:ℂ)^2 + ((1+Complex.I)*(π*Complex.I - b)) * y + (π*Complex.I/4 - b/2) := by
  linear_combination (π*(y:ℂ)^2*(Complex.I + 2)) * Complex.I_sq

lemma integrable_num (b : ℂ) :
    Integrable (fun y : ℝ =>
      Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2 - b*((1/2:ℂ) + (1+Complex.I)*y))) := by
  simp_rw [exponent_eq]
  exact integrable_cexp_quadratic (by simp; positivity) _ _

lemma continuous_f (b : ℂ) :
    Continuous (fun y : ℝ =>
      Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2 - b*((1/2:ℂ) + (1+Complex.I)*y))
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) := by
  refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) (fun y => ?_)) continuous_const
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (sin_line_ne_zero y)

lemma integrable_f (b : ℂ) :
    Integrable (fun y : ℝ =>
      Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2 - b*((1/2:ℂ) + (1+Complex.I)*y))
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) := by
  refine (integrable_num b).norm.mono' (continuous_f b).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have h := one_le_norm_sin_line y
  rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two, mul_one,
    norm_one_add_I]
  have h2 : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h0 := norm_nonneg
    (Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2 - b*((1/2:ℂ) + (1+Complex.I)*y)))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg 2]

/- ### The Gaussian relation -/

lemma gauss (b : ℂ) :
    ∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
        - b*((1/2:ℂ) + (1+Complex.I)*y)) * (1+Complex.I)
      = (1+Complex.I) * (1/2:ℂ)^(1/2:ℂ) * Complex.exp (Complex.I*b^2/(4*π)) := by
  have hpi : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := integral_cexp_quadratic (b := -(2*π:ℂ)) (by simp; positivity)
    ((1+Complex.I)*(π*Complex.I - b)) (π*Complex.I/4 - b/2)
  simp_rw [exponent_eq]
  rw [integral_mul_const, h]
  have e1 : (π:ℂ) / -(-(2*π:ℂ)) = 1/2 := by field_simp
  have e2 : π*Complex.I/4 - b/2 - ((1+Complex.I)*(π*Complex.I - b))^2 / (4 * -(2*π:ℂ))
      = Complex.I*b^2/(4*π) := by
    field_simp
    linear_combination (-2*π*b*(Complex.I+2) + π^2*Complex.I*(Complex.I+2) + b^2) * Complex.I_sq
  rw [e1, e2]
  ring

lemma relA (b : ℂ) :
    (∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
        - (b - π*Complex.I)*((1/2:ℂ) + (1+Complex.I)*y))
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
    - (∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
        - (b + π*Complex.I)*((1/2:ℂ) + (1+Complex.I)*y))
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
      = (1+Complex.I) * (1/2:ℂ)^(1/2:ℂ) * Complex.exp (Complex.I*b^2/(4*π)) := by
  rw [← integral_sub (integrable_f _) (integrable_f _), ← gauss b]
  congr 1
  funext y
  have hs := sin_line_ne_zero y
  have h2 := two_I_sin (π*((1/2:ℂ) + (1+Complex.I)*y))
  have hne : Complex.exp (π*((1/2:ℂ) + (1+Complex.I)*y)*Complex.I)
      - Complex.exp (-(π*((1/2:ℂ) + (1+Complex.I)*y))*Complex.I) ≠ 0 := by
    rw [← h2]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hs
  have e1 : Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
        - (b - π*Complex.I)*((1/2:ℂ) + (1+Complex.I)*y))
      = Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2 - b*((1/2:ℂ) + (1+Complex.I)*y))
        * Complex.exp (π*((1/2:ℂ) + (1+Complex.I)*y)*Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
        - (b + π*Complex.I)*((1/2:ℂ) + (1+Complex.I)*y))
      = Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2 - b*((1/2:ℂ) + (1+Complex.I)*y))
        * Complex.exp (-(π*((1/2:ℂ) + (1+Complex.I)*y))*Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e1, e2, h2]
  generalize Complex.exp (π*((1/2:ℂ) + (1+Complex.I)*y)*Complex.I) = P at hne ⊢
  generalize Complex.exp (-(π*((1/2:ℂ) + (1+Complex.I)*y))*Complex.I) = Q at hne ⊢
  field_simp

/- ### The shift relation -/

lemma norm_H (b : ℂ) (x : ℂ) :
    ‖Complex.exp (π*Complex.I*x^2 - b*x)‖
      = Real.exp (-(2*π*x.re*x.im) - (b.re*x.re - b.im*x.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

lemma H_bound (b : ℂ) (c' : ℝ) (h1 : 1/2 ≤ c') (h2 : c' ≤ 3/2) (y : ℝ) :
    ‖Complex.exp (π*Complex.I*((c':ℂ) + (1+Complex.I)*y)^2 - b*((c':ℂ) + (1+Complex.I)*y))‖
      ≤ Real.exp (3/2*|b.re|) * Real.exp (-(2*π)*y^2 + (3*π + |b.re| + |b.im|)*|y|) := by
  rw [norm_H, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hre : ((c':ℂ) + (1+Complex.I)*y).re = c' + y := by simp
  have him : ((c':ℂ) + (1+Complex.I)*y).im = y := by simp
  rw [hre, him]
  have hy1 : y ≤ |y| := le_abs_self y
  have hy2 : -y ≤ |y| := neg_le_abs y
  have hb1 : b.re ≤ |b.re| := le_abs_self _
  have hb2 : -b.re ≤ |b.re| := neg_le_abs _
  have hb3 : b.im ≤ |b.im| := le_abs_self _
  have hb4 : -b.im ≤ |b.im| := neg_le_abs _
  have hy0 := abs_nonneg y
  have hr0 := abs_nonneg b.re
  have hi0 := abs_nonneg b.im
  have t1 : -(2*π*c'*y) ≤ 3*π*|y| := by
    have : -(c'*y) ≤ 3/2*|y| := by nlinarith
    nlinarith [Real.pi_pos]
  have t2 : -(b.re*c') ≤ 3/2*|b.re| := by nlinarith
  have t3 : -(b.re*y) ≤ |b.re| * |y| := by
    have := neg_le_abs (b.re*y); rw [abs_mul] at this; exact this
  have t4 : b.im*y ≤ |b.im| * |y| := by
    have := le_abs_self (b.im*y); rw [abs_mul] at this; exact this
  nlinarith

lemma relB (b : ℂ) :
    (∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
        - (b - 2*π*Complex.I)*((1/2:ℂ) + (1+Complex.I)*y))
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
    = 1 + Complex.exp b *
      (∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
        - b*((1/2:ℂ) + (1+Complex.I)*y))
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) := by
  have h := RSS.strip_pole (H := fun x => Complex.exp (π*Complex.I*x^2 - b*x)) (c₁ := 1/2)
    (c₂ := 3/2) (n := 1) (C := Real.exp (3/2*|b.re|)) (κ := 2*π)
    (B := 3*π + |b.re| + |b.im|) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun c _ y => by fun_prop)
    (fun c' hc' y => H_bound b c' hc'.1 hc'.2 y)
  push_cast at h
  have hshift : ∀ y : ℝ,
      Complex.exp (π*Complex.I*((3/2:ℂ) + (1+Complex.I)*y)^2 - b*((3/2:ℂ) + (1+Complex.I)*y))
        / (2*Complex.I*Complex.sin (π*((3/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)
      = Complex.exp (-b) *
        (Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
          - (b - 2*π*Complex.I)*((1/2:ℂ) + (1+Complex.I)*y))
        / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) := by
    intro y
    have e1 : π*((3/2:ℂ) + (1+Complex.I)*y) = π*((1/2:ℂ) + (1+Complex.I)*y) + π := by ring
    have e2 : π*Complex.I*((3/2:ℂ) + (1+Complex.I)*y)^2 - b*((3/2:ℂ) + (1+Complex.I)*y)
        = (-b) + (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
          - (b - 2*π*Complex.I)*((1/2:ℂ) + (1+Complex.I)*y)) + π*Complex.I := by ring
    rw [e1, Complex.sin_add_pi, e2, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
    have hs := sin_line_ne_zero y
    field_simp
  simp only [hshift] at h
  rw [integral_const_mul] at h
  have hres : (-1:ℂ)^1 * Complex.exp (π*Complex.I*1^2 - b*1) = Complex.exp (-b) := by
    have e : π*Complex.I*1^2 - b*1 = (-b) + π*Complex.I := by ring
    rw [e, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hres] at h
  have hb : Complex.exp b * Complex.exp (-b) = 1 := by rw [← Complex.exp_add]; simp
  linear_combination (Complex.exp b) * h + (1 - (∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
        - (b - 2*π*Complex.I)*((1/2:ℂ) + (1+Complex.I)*y))
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))) * hb

/- ### Solving the two relations -/

lemma half_cpow : (1/2:ℂ)^(1/2:ℂ) = ((√2/2 : ℝ) : ℂ) := by
  have h : (1/2:ℂ)^(1/2:ℂ) = (((1/2:ℝ)^(1/2:ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num)]; push_cast; rfl
  rw [h, ← Real.sqrt_eq_rpow]
  congr 1
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
  nlinarith [Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

lemma exp_neg_pi_quarter :
    Complex.exp (-(π*Complex.I/4)) = ((√2/2 : ℝ) : ℂ) - ((√2/2 : ℝ) : ℂ) * Complex.I := by
  have h : (-(π*Complex.I/4) : ℂ) = ((-(π/4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

theorem m1 (b : ℂ) (hb : Complex.exp b ≠ 1) :
    ∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2 - b*((1/2:ℂ) + (1+Complex.I)*y))
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)
    = (Complex.exp (Complex.I*b^2/(4*π) + b/2) - 1) / (Complex.exp b - 1) := by
  have hpi : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hA := relA (b - π*Complex.I)
  have hB := relB b
  have e : b - π*Complex.I - π*Complex.I = b - 2*π*Complex.I := by ring
  rw [e, sub_add_cancel, hB, half_cpow] at hA
  have e3 : Complex.I*(b - π*Complex.I)^2/(4*π)
      = (Complex.I*b^2/(4*π) + b/2) + (-(π*Complex.I/4)) := by
    field_simp
    linear_combination (2*(-2*π*b + π^2*Complex.I)) * Complex.I_sq
  rw [e3, Complex.exp_add, exp_neg_pi_quarter] at hA
  have hs : ((√2/2 : ℝ) : ℂ) * ((√2/2 : ℝ) : ℂ) = 1/2 := by
    rw [← Complex.ofReal_mul]
    have : (√2/2) * (√2/2) = (1/2:ℝ) := by
      nlinarith [Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    rw [this]; push_cast; ring
  rw [eq_div_iff (sub_ne_zero.mpr hb)]
  linear_combination hA + (Complex.exp (Complex.I*b^2/(4*π) + b/2)) *
    ((1 - Complex.I^2) * hs - (1/2) * Complex.I_sq)

end M1

theorem sol : Statement :=
  fun b hb => M1.m1 b hb

end

end LinearPart

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H2_R1.H2 :=
  ⟨MordellPart.sol.1, MordellPart.sol.2, LinearPart.sol⟩
