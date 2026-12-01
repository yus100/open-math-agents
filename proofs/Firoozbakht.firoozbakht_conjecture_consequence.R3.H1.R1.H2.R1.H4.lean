import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H2_R1
import Mathlib

/-! FOLD: the Mellin transform of the Gaussian over hyperbolic sine equals the conjugated line integral, by a
change of variable to the ray of direction `1+i`, the symmetry of the two half lines, and the strip lemma
without pole between the lines through `0` and `1/2`. -/

namespace FoldPart

section
open Real
/-- The statement proved in this part, as in the hypothesis it belongs to. -/
def Statement : Prop := ∀ s : ℂ, 2 < s.re → 0 < s.im →
  MeasureTheory.IntegrableOn
    (fun ρ : ℝ => (ρ:ℂ)^(s-1) * Complex.exp (-(ρ:ℂ)^2/(2*π) + (1+Complex.I)*ρ/2)
      / (Complex.exp ((1+Complex.I)*ρ) - 1)) (Set.Ioi 0) ∧
  ∫ ρ in Set.Ioi (0:ℝ), (ρ:ℂ)^(s-1) * Complex.exp (-(ρ:ℂ)^2/(2*π) + (1+Complex.I)*ρ/2)
      / (Complex.exp ((1+Complex.I)*ρ) - 1)
    = (2*π:ℂ)^s * (1+Complex.I)^(-s) / (2 * Complex.cos (π*s/2)) *
      (starRingEnd ℂ) (- ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-(1 - (starRingEnd ℂ) s))
          * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
          / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
end

section

/- The strip lemma shared by several steps of this tree, pasted unchanged. -/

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

namespace RS3

open Real MeasureTheory Set Filter Asymptotics Topology

/-- A positive real factor comes out of a complex power. -/
lemma ofReal_mul_cpow (r : ℝ) (hr : 0 < r) (x : ℂ) (hx : x ≠ 0) (s : ℂ) :
    ((r:ℂ) * x) ^ s = (r:ℂ) ^ s * x ^ s := by
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hx), Complex.cpow_def_of_ne_zero hr0,
    Complex.cpow_def_of_ne_zero hx, Complex.log_ofReal_mul hr hx, ← Complex.exp_add,
    Complex.ofReal_log hr.le]
  ring_nf

lemma one_add_I_ne_zero : (1 + Complex.I) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma neg_cpow_of_im_pos {x : ℂ} (hx : 0 < x.im) (w : ℂ) :
    (-x) ^ w = x ^ w * Complex.exp (-(π * Complex.I * w)) := by
  have hx0 : x ≠ 0 := by intro h; rw [h] at hx; simp at hx
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hx0), Complex.cpow_def_of_ne_zero hx0,
    RSS.log_neg_of_im_pos hx, ← Complex.exp_add]
  congr 1; ring

lemma one_sub_I_cpow (s : ℂ) :
    (1 - Complex.I) ^ s = (1 + Complex.I) ^ s * Complex.exp (-(π/2 * Complex.I * s)) := by
  have h1 : (1:ℂ) - Complex.I = (1 + Complex.I) * (-Complex.I) := by
    rw [mul_neg, add_mul, Complex.I_mul_I]; ring
  have hne2 : (-Complex.I) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hlog : Complex.log ((1 + Complex.I) * (-Complex.I))
      = Complex.log (1 + Complex.I) + Complex.log (-Complex.I) := by
    apply (Complex.log_mul_eq_add_log_iff one_add_I_ne_zero hne2).mpr
    rw [Complex.arg_neg_I]
    have h1 : 0 ≤ Complex.arg (1+Complex.I) := Complex.arg_nonneg_iff.mpr (by simp)
    have h2 : |Complex.arg (1+Complex.I)| < π/2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp))
    have h2' := (abs_lt.mp h2).2
    constructor <;> linarith [Real.pi_pos]
  rw [h1, Complex.cpow_def_of_ne_zero (mul_ne_zero one_add_I_ne_zero hne2),
    Complex.cpow_def_of_ne_zero one_add_I_ne_zero, hlog, Complex.log_neg_I, ← Complex.exp_add]
  congr 1; ring

lemma fold_const (s : ℂ) :
    (1 - Complex.I) ^ (-s) * (2 * Complex.cos (π * s / 2))
      = (1 + Complex.I) ^ (-s) * (1 + Complex.exp (π * Complex.I * s)) := by
  rw [one_sub_I_cpow, Complex.two_cos, mul_assoc]
  congr 1
  rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
  have e1 : -(π/2 * Complex.I * -s) + π * s / 2 * Complex.I = π * Complex.I * s := by ring
  have e2 : -(π/2 * Complex.I * -s) + -(π * s / 2) * Complex.I = 0 := by ring
  rw [e1, e2, Complex.exp_zero, add_comm]

lemma norm_exp_pi_I_sq' (x : ℂ) :
    ‖Complex.exp (π*Complex.I*x^2)‖ = Real.exp (-(2*π*x.re*x.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

/-- Points of the closed strip between the lines through 0 and 1/2, other than 0. -/
lemma strip_pt {x : ℂ} (h0 : 0 ≤ x.re - x.im) (h1 : x.re - x.im ≤ 1/2) (hx : x ≠ 0) :
    x ∈ Complex.slitPlane ∧ Complex.sin (π * x) ≠ 0 := by
  constructor
  · rw [Complex.mem_slitPlane_iff]
    by_cases him : x.im = 0
    · left
      have hre : x.re ≠ 0 := by
        intro hre; exact hx (Complex.ext hre him)
      have : 0 ≤ x.re := by linarith
      exact lt_of_le_of_ne this (Ne.symm hre)
    · exact Or.inr him
  · intro hsin
    have h2 : 2*Complex.I*Complex.sin (π*x) = 0 := by rw [hsin, mul_zero]
    obtain ⟨m, hm⟩ := (RSS.two_I_sin_eq_zero_iff x).mp h2
    have hre : x.re = m := by rw [hm]; simp
    have him : x.im = 0 := by rw [hm]; simp
    rw [hre, him, sub_zero] at h0 h1
    have hm0 : (0:ℤ) ≤ m := by exact_mod_cast h0
    have hm1 : m < 1 := by
      have : (m:ℝ) < 1 := by linarith
      exact_mod_cast this
    have : m = 0 := by omega
    apply hx
    rw [hm, this]; simp

/-- The folded integrand is continuous on the closed strip between the lines through 0 and 1/2
(at 0 by removing the zero of the sine against one power of `x`). -/
lemma fold_cont (w : ℂ) (hw : 1 < w.re) :
    ContinuousOn (fun x : ℂ => x ^ w * Complex.exp (π * Complex.I * x ^ 2)
        / (2 * Complex.I * Complex.sin (π * x)))
      {x : ℂ | (0:ℝ) ≤ x.re - x.im ∧ x.re - x.im ≤ (1/2:ℝ)} := by
  have hdS : Differentiable ℂ (fun z : ℂ => Complex.sin (π * z)) := by fun_prop
  have hS0 : dslope (fun z : ℂ => Complex.sin (π * z)) 0 0 = π := by
    rw [dslope_same]
    have h := ((hasDerivAt_id (0:ℂ)).const_mul (π:ℂ)).csin
    have h' : HasDerivAt (fun z : ℂ => Complex.sin (π * z)) (π:ℂ) 0 := by
      simpa using h
    exact h'.deriv
  have hSx : ∀ x : ℂ, x ≠ 0 →
      dslope (fun z : ℂ => Complex.sin (π * z)) 0 x = Complex.sin (π * x) / x := by
    intro x hx
    rw [dslope_of_ne _ hx, slope_def_field]
    simp
  have hSc : ∀ x : ℂ, ContinuousAt (dslope (fun z : ℂ => Complex.sin (π * z)) 0) x := by
    intro x
    by_cases hx : x = 0
    · rw [hx]; exact continuousAt_dslope_same.mpr (hdS 0)
    · exact (continuousAt_dslope_of_ne hx).mpr (hdS x).continuousAt
  have hpi : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hw1 : w - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw; linarith
  have key : ContinuousOn (fun x : ℂ => x ^ (w - 1) * Complex.exp (π * Complex.I * x ^ 2)
        / (2 * Complex.I * dslope (fun z : ℂ => Complex.sin (π * z)) 0 x))
      {x : ℂ | (0:ℝ) ≤ x.re - x.im ∧ x.re - x.im ≤ (1/2:ℝ)} := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hc1 : ContinuousAt (fun x : ℂ => x ^ (w - 1)) x := by
      apply Complex.continuousAt_cpow_const_of_re_pos
      · by_cases him : x.im = 0
        · left; have := hx.1; rw [him] at this; linarith
        · exact Or.inr him
      · simp; linarith
    have hden : 2 * Complex.I * dslope (fun z : ℂ => Complex.sin (π * z)) 0 x ≠ 0 := by
      apply mul_ne_zero h2I
      by_cases hx0 : x = 0
      · rw [hx0, hS0]; exact hpi
      · rw [hSx x hx0]
        exact div_ne_zero (strip_pt hx.1 hx.2 hx0).2 hx0
    exact (hc1.mul (by fun_prop)).div (continuousAt_const.mul (hSc x)) hden
  refine key.congr ?_
  intro x hx
  simp only []
  by_cases hx0 : x = 0
  · rw [hx0, Complex.zero_cpow hw0, Complex.zero_cpow hw1]; simp
  · have hsin := (strip_pt hx.1 hx.2 hx0).2
    rw [hSx x hx0]
    have e : x ^ w = x ^ (w - 1) * x := by
      have : w = (w - 1) + 1 := by ring
      nth_rewrite 1 [this]
      rw [Complex.cpow_add _ _ hx0, Complex.cpow_one]
    rw [e]
    field_simp

lemma fold_diff (w : ℂ) (x : ℂ) (h0 : 0 < x.re - x.im) (h1 : x.re - x.im < 1/2) :
    DifferentiableAt ℂ (fun x : ℂ => x ^ w * Complex.exp (π * Complex.I * x ^ 2)
        / (2 * Complex.I * Complex.sin (π * x))) x := by
  have hx : x ≠ 0 := by
    intro h; rw [h] at h0; simp at h0
  obtain ⟨hs, hsin⟩ := strip_pt h0.le h1.le hx
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact ((differentiableAt_id.cpow_const hs).mul (by fun_prop)).div (by fun_prop)
    (mul_ne_zero h2I hsin)

lemma fold_bound (w : ℂ) (hw : 1 < w.re) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1/2) (y : ℝ)
    (hy : 1 ≤ |y|) :
    ‖((c:ℂ) + (1+Complex.I)*y) ^ w * Complex.exp (π * Complex.I * ((c:ℂ) + (1+Complex.I)*y) ^ 2)
        / (2 * Complex.I * Complex.sin (π * ((c:ℂ) + (1+Complex.I)*y)))‖
      ≤ Real.exp (π * |w.im|) * Real.exp (-(2*π) * y^2 + (3 * w.re + π) * |y|) := by
  have hre : ((c:ℂ) + (1+Complex.I)*y).re = c + y := RSS.line_re c y
  have him : ((c:ℂ) + (1+Complex.I)*y).im = y := RSS.line_im c y
  have hx : (c:ℂ) + (1+Complex.I)*y ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [him] at this
    simp at this
    rw [this] at hy; simp at hy; linarith
  have hy0 : 0 < |y| := by linarith
  have hsin : 1 ≤ ‖2 * Complex.I * Complex.sin (π * ((c:ℂ) + (1+Complex.I)*y))‖ :=
    RSS.one_le_norm_two_I_sin (by rw [him]; linarith)
  have hnorm : ‖(c:ℂ) + (1+Complex.I)*y‖ ≤ 3 * |y| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hre, him]
    have : |c + y| ≤ |c| + |y| := abs_add_le c y
    rw [abs_of_nonneg hc0] at this
    linarith
  have hpow : ‖((c:ℂ) + (1+Complex.I)*y) ^ w‖ ≤ Real.exp (3 * w.re * |y|) * Real.exp (π * |w.im|) := by
    rw [Complex.norm_cpow_of_ne_zero hx, div_eq_mul_inv, ← Real.exp_neg]
    apply mul_le_mul _ _ (Real.exp_pos _).le (Real.exp_pos _).le
    · calc ‖(c:ℂ) + (1+Complex.I)*y‖ ^ w.re ≤ (3 * |y|) ^ w.re :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)
        _ ≤ (Real.exp (3 * |y|)) ^ w.re :=
            Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp (3 * |y|)])
              (by linarith)
        _ = Real.exp (3 * w.re * |y|) := by
            rw [← Real.exp_mul]; congr 1; ring
    · apply Real.exp_le_exp.mpr
      have h1 := Complex.abs_arg_le_pi ((c:ℂ) + (1+Complex.I)*y)
      have h2 : -(Complex.arg ((c:ℂ) + (1+Complex.I)*y) * w.im)
          ≤ |Complex.arg ((c:ℂ) + (1+Complex.I)*y) * w.im| := neg_le_abs _
      rw [abs_mul] at h2
      have h3 := mul_le_mul_of_nonneg_right h1 (abs_nonneg w.im)
      linarith
  have hexp : ‖Complex.exp (π * Complex.I * ((c:ℂ) + (1+Complex.I)*y) ^ 2)‖
      ≤ Real.exp (-(2*π) * y^2 + π * |y|) := by
    rw [norm_exp_pi_I_sq', hre, him]
    apply Real.exp_le_exp.mpr
    have h1 : -(c * y) ≤ c * |y| := by
      have := neg_abs_le y
      nlinarith [abs_nonneg y]
    have h2 : c * |y| ≤ 1/2 * |y| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg y)
    nlinarith [Real.pi_pos]
  rw [norm_div, norm_mul]
  calc ‖((c:ℂ) + (1+Complex.I)*y) ^ w‖
        * ‖Complex.exp (π * Complex.I * ((c:ℂ) + (1+Complex.I)*y) ^ 2)‖
        / ‖2 * Complex.I * Complex.sin (π * ((c:ℂ) + (1+Complex.I)*y))‖
      ≤ ‖((c:ℂ) + (1+Complex.I)*y) ^ w‖
        * ‖Complex.exp (π * Complex.I * ((c:ℂ) + (1+Complex.I)*y) ^ 2)‖ :=
        div_le_self (by positivity) hsin
    _ ≤ (Real.exp (3 * w.re * |y|) * Real.exp (π * |w.im|))
        * Real.exp (-(2*π) * y^2 + π * |y|) :=
        mul_le_mul hpow hexp (norm_nonneg _) (by positivity)
    _ = Real.exp (π * |w.im|) * Real.exp (-(2*π) * y^2 + (3 * w.re + π) * |y|) := by
        rw [mul_comm (Real.exp (3 * w.re * |y|)), mul_assoc, ← Real.exp_add]
        congr 2; ring

/-- The line through 1/2 can be moved to the line through 0. -/
lemma fold_strip (w : ℂ) (hw : 1 < w.re) :
    ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y) ^ w
        * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)
      = ∫ y : ℝ, ((1+Complex.I)*y) ^ w * Complex.exp (π*Complex.I*((1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1+Complex.I)*y))) * (1+Complex.I) := by
  have h := RSS.strip_free (F := fun x : ℂ => x ^ w * Complex.exp (π * Complex.I * x ^ 2)
        / (2 * Complex.I * Complex.sin (π * x))) (c₁ := 0) (c₂ := 1/2)
      (C := Real.exp (π * |w.im|)) (κ := 2*π) (B := 3 * w.re + π) (R := 1)
      (by positivity) (by norm_num) (fold_cont w hw) (fun x h0 h1 => fold_diff w x h0 h1)
      (fun c hc y hy => fold_bound w hw c hc.1 hc.2 y hy)
  have e1 : (((1/2:ℝ)):ℂ) = (1/2:ℂ) := by push_cast; ring
  simp only [e1, Complex.ofReal_zero, zero_add] at h
  exact h

lemma fold_g_cont (w : ℂ) (hw : 1 < w.re) :
    Continuous (fun y : ℝ => ((1+Complex.I)*y) ^ w
        * Complex.exp (π*Complex.I*((1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1+Complex.I)*y))) * (1+Complex.I)) := by
  have h := (fold_cont w hw).comp_continuous (f := fun y : ℝ => (1+Complex.I)*(y:ℂ))
    (by fun_prop) (fun y => by
      have e : ((1+Complex.I)*(y:ℂ)).re - ((1+Complex.I)*(y:ℂ)).im = 0 := by simp
      exact ⟨by rw [e], by rw [e]; norm_num⟩)
  exact h.mul continuous_const

lemma fold_g_int (w : ℂ) (hw : 1 < w.re) :
    Integrable (fun y : ℝ => ((1+Complex.I)*y) ^ w
        * Complex.exp (π*Complex.I*((1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1+Complex.I)*y))) * (1+Complex.I)) := by
  refine RSS.integrable_of_tail (C := 2 * Real.exp (π * |w.im|)) (κ := 2*π) (B := 3 * w.re + π)
    (R := 1) (by positivity) (fold_g_cont w hw) (fun y hy => ?_)
  have h := fold_bound w hw 0 le_rfl (by norm_num) y hy
  simp only [Complex.ofReal_zero, zero_add] at h
  rw [norm_mul]
  have h2 := RSS.norm_one_add_I_le
  calc ‖((1+Complex.I)*y) ^ w * Complex.exp (π*Complex.I*((1+Complex.I)*y)^2)
          / (2*Complex.I*Complex.sin (π*((1+Complex.I)*y)))‖ * ‖(1:ℂ)+Complex.I‖
      ≤ (Real.exp (π * |w.im|) * Real.exp (-(2*π) * y^2 + (3 * w.re + π) * |y|)) * 2 :=
        mul_le_mul h h2 (norm_nonneg _) (by positivity)
    _ = 2 * Real.exp (π * |w.im|) * Real.exp (-(2*π) * y^2 + (3 * w.re + π) * |y|) := by ring

/-- The two halves of the line through 0 differ by a constant factor. -/
lemma fold_split (w : ℂ) (hw : 1 < w.re) :
    ∫ y : ℝ, ((1+Complex.I)*y) ^ w * Complex.exp (π*Complex.I*((1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1+Complex.I)*y))) * (1+Complex.I)
      = (1 - Complex.exp (-(π * Complex.I * w))) *
        ∫ y in Ioi (0:ℝ), ((1+Complex.I)*y) ^ w * Complex.exp (π*Complex.I*((1+Complex.I)*y)^2)
          / (2*Complex.I*Complex.sin (π*((1+Complex.I)*y))) * (1+Complex.I) := by
  have hint := fold_g_int w hw
  have h1 := integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) hint
  rw [compl_Ioi] at h1
  have h2 := integral_comp_neg_Ioi (0:ℝ) (fun y : ℝ => ((1+Complex.I)*y) ^ w
        * Complex.exp (π*Complex.I*((1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1+Complex.I)*y))) * (1+Complex.I))
  rw [neg_zero] at h2
  have h3 : ∫ u in Ioi (0:ℝ), ((1+Complex.I)*((-u : ℝ):ℂ)) ^ w
        * Complex.exp (π*Complex.I*((1+Complex.I)*((-u : ℝ):ℂ))^2)
        / (2*Complex.I*Complex.sin (π*((1+Complex.I)*((-u : ℝ):ℂ)))) * (1+Complex.I)
      = ∫ u in Ioi (0:ℝ), -Complex.exp (-(π * Complex.I * w)) *
        (((1+Complex.I)*u) ^ w * Complex.exp (π*Complex.I*((1+Complex.I)*u)^2)
          / (2*Complex.I*Complex.sin (π*((1+Complex.I)*u))) * (1+Complex.I)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : (0:ℝ) < u := hu
    have him : 0 < ((1+Complex.I)*(u:ℂ)).im := by simpa using hu0
    have e : (1+Complex.I)*((-u : ℝ):ℂ) = -((1+Complex.I)*(u:ℂ)) := by push_cast; ring
    rw [e, neg_cpow_of_im_pos him, neg_sq, mul_neg, Complex.sin_neg, mul_neg, div_neg]
    ring
  rw [← h1, ← h2, h3, integral_const_mul]
  ring

lemma conj_four (A B C D : ℂ) : (starRingEnd ℂ) (A * B / C * D)
    = (starRingEnd ℂ) A * (starRingEnd ℂ) B / (starRingEnd ℂ) C * (starRingEnd ℂ) D := by
  simp only [map_mul, map_div₀]

/-- The integrand on the ray, conjugated, is the integrand of FOLD up to a constant. -/
lemma fold_pt (s : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    (starRingEnd ℂ) (((1+Complex.I)*(((2*π)⁻¹ * ρ : ℝ):ℂ)) ^ (-(1 - (starRingEnd ℂ) s))
        * Complex.exp (π*Complex.I*((1+Complex.I)*(((2*π)⁻¹ * ρ : ℝ):ℂ))^2)
        / (2*Complex.I*Complex.sin (π*((1+Complex.I)*(((2*π)⁻¹ * ρ : ℝ):ℂ)))) * (1+Complex.I))
      = -(((2*π:ℂ))^(s-1))⁻¹ * (1 - Complex.I)^s *
        ((ρ:ℂ)^(s-1) * Complex.exp (-(ρ:ℂ)^2/(2*π) + (1+Complex.I)*ρ/2)
          / (Complex.exp ((1+Complex.I)*ρ) - 1)) := by
  have hpi : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (2*π)⁻¹ * ρ := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 < u := by rw [hu]; positivity
  have huc : (u:ℂ) = ρ / (2*π) := by rw [hu]; push_cast; field_simp
  have h1I : (1 - Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hI2 : (1 - Complex.I)^2 = -2 * Complex.I := by
    rw [sub_sq, Complex.I_sq]; ring
  have hcx : (starRingEnd ℂ) ((1+Complex.I)*(u:ℂ)) = (1 - Complex.I)*u := by
    simp [Complex.conj_ofReal, sub_eq_add_neg]
  have harg : ((1+Complex.I)*(u:ℂ)).arg ≠ π := by
    apply Complex.slitPlane_arg_ne_pi
    rw [Complex.mem_slitPlane_iff]; left; simpa using hu0
  have hA : (starRingEnd ℂ) (((1+Complex.I)*(u:ℂ)) ^ (-(1 - (starRingEnd ℂ) s)))
      = ((1 - Complex.I)*u) ^ (s-1) := by
    have e : -(1 - (starRingEnd ℂ) s) = (starRingEnd ℂ) (s - 1) := by
      rw [map_sub, map_one]; ring
    rw [e, Complex.cpow_conj _ _ harg, Complex.conj_conj, hcx]
  have hB : (starRingEnd ℂ) (Complex.exp (π*Complex.I*((1+Complex.I)*(u:ℂ))^2))
      = Complex.exp (-(ρ:ℂ)^2/(2*π)) := by
    rw [← Complex.exp_conj]
    congr 1
    rw [map_mul, map_mul, map_pow, hcx, Complex.conj_ofReal, Complex.conj_I, mul_pow, hI2]
    have h1 : (π:ℂ) * -Complex.I * (-2 * Complex.I * (u:ℂ)^2) = -2 * π * (u:ℂ)^2 := by
      linear_combination (2 * (π:ℂ) * (u:ℂ)^2) * Complex.I_sq
    rw [h1, huc]
    field_simp
  have hC : (starRingEnd ℂ) (2*Complex.I*Complex.sin (π*((1+Complex.I)*(u:ℂ))))
      = Complex.exp (-((1+Complex.I)*ρ/2)) - Complex.exp ((1+Complex.I)*ρ/2) := by
    have e1 : (starRingEnd ℂ) (2*Complex.I*Complex.sin (π*((1+Complex.I)*(u:ℂ))))
        = -(2*Complex.I*Complex.sin (π*((1 - Complex.I)*u))) := by
      have h2 : (starRingEnd ℂ) (2:ℂ) = 2 := map_ofNat _ 2
      rw [map_mul, map_mul, Complex.conj_I, ← Complex.sin_conj, map_mul, Complex.conj_ofReal, hcx,
        h2]
      ring
    have e2 : (π:ℂ) * Complex.I * ((1 - Complex.I)*u) = (1+Complex.I)*ρ/2 := by
      rw [huc]
      field_simp
      linear_combination (-(ρ:ℂ)) * Complex.I_sq
    rw [e1, RSS.two_I_sin_eq, e2]
    ring
  have hD : (starRingEnd ℂ) (1+Complex.I) = 1 - Complex.I := by
    simp [sub_eq_add_neg]
  rw [conj_four, hA, hB, hC, hD]
  -- the power
  have hpw : ((1 - Complex.I)*u) ^ (s-1)
      = (((2*π:ℂ))^(s-1))⁻¹ * (ρ:ℂ)^(s-1) * (1 - Complex.I)^(s-1) := by
    have e3 : (1 - Complex.I)*(u:ℂ) = (u:ℂ) * (1 - Complex.I) := by ring
    have e4 : (u:ℂ) = (((2*π)⁻¹ : ℝ):ℂ) * (ρ:ℂ) := by rw [hu]; push_cast; ring
    have e5 : ((((2*π)⁻¹ : ℝ)):ℂ) = (((2*π : ℝ)):ℂ)⁻¹ := by push_cast; ring
    have e6 : (((2*π : ℝ)):ℂ) = (2*π:ℂ) := by push_cast; ring
    rw [e3, ofReal_mul_cpow u hu0 _ h1I, e4,
      Complex.mul_cpow_ofReal_nonneg (by positivity) hρ.le, e5,
      Complex.inv_cpow_ofReal_nonneg (by positivity), e6]
  have hs1 : (1 - Complex.I)^s = (1 - Complex.I)^(s-1) * (1 - Complex.I) := by
    have : s = (s - 1) + 1 := by ring
    nth_rewrite 1 [this]
    rw [Complex.cpow_add _ _ h1I, Complex.cpow_one]
  have hEa : Complex.exp ((1+Complex.I)*ρ/2) ≠ 0 := Complex.exp_ne_zero _
  have hE2 : Complex.exp ((1+Complex.I)*ρ) = Complex.exp ((1+Complex.I)*ρ/2) * Complex.exp ((1+Complex.I)*ρ/2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hEsum : Complex.exp (-(ρ:ℂ)^2/(2*π) + (1+Complex.I)*ρ/2)
      = Complex.exp (-(ρ:ℂ)^2/(2*π)) * Complex.exp ((1+Complex.I)*ρ/2) := Complex.exp_add _ _
  have hden : Complex.exp ((1+Complex.I)*ρ/2) * Complex.exp ((1+Complex.I)*ρ/2) - 1 ≠ 0 := by
    rw [← hE2]
    intro h
    have h2 : ‖Complex.exp ((1+Complex.I)*ρ)‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
    rw [Complex.norm_exp] at h2
    have e : ((1+Complex.I)*(ρ:ℂ)).re = ρ := by simp
    rw [e] at h2
    have := Real.exp_lt_exp.mpr hρ
    rw [Real.exp_zero] at this
    linarith
  rw [hpw, hs1, hEsum, hE2, Complex.exp_neg]
  have e7 : (Complex.exp ((1+Complex.I)*ρ/2))⁻¹ - Complex.exp ((1+Complex.I)*ρ/2)
      = -(Complex.exp ((1+Complex.I)*ρ/2) * Complex.exp ((1+Complex.I)*ρ/2) - 1)
        / Complex.exp ((1+Complex.I)*ρ/2) := by
    field_simp; ring
  rw [e7]
  generalize Complex.exp ((1+Complex.I)*ρ/2) = Ea at hEa hden ⊢
  generalize Complex.exp (-(ρ:ℂ)^2/(2*π)) = E0
  generalize (((2*π:ℂ))^(s-1))⁻¹ = c1
  generalize (ρ:ℂ)^(s-1) = Rp
  generalize (1 - Complex.I)^(s-1) = P
  field_simp

theorem fold : ∀ s : ℂ, 2 < s.re → 0 < s.im →
    MeasureTheory.IntegrableOn
      (fun ρ : ℝ => (ρ:ℂ)^(s-1) * Complex.exp (-(ρ:ℂ)^2/(2*π) + (1+Complex.I)*ρ/2)
        / (Complex.exp ((1+Complex.I)*ρ) - 1)) (Set.Ioi 0) ∧
    ∫ ρ in Set.Ioi (0:ℝ), (ρ:ℂ)^(s-1) * Complex.exp (-(ρ:ℂ)^2/(2*π) + (1+Complex.I)*ρ/2)
        / (Complex.exp ((1+Complex.I)*ρ) - 1)
      = (2*π:ℂ)^s * (1+Complex.I)^(-s) / (2 * Complex.cos (π*s/2)) *
        (starRingEnd ℂ) (- ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-(1 - (starRingEnd ℂ) s))
            * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
            / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) := by
  intro s hs hsim
  have hw : 1 < (-(1 - (starRingEnd ℂ) s)).re := by simp; linarith
  have hpi : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : (2*π:ℂ) ≠ 0 := mul_ne_zero two_ne_zero hpi
  have h1I : (1 - Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hc1 : (2*π:ℂ)^(s-1) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => h2pi h.1
  have hP : (1 - Complex.I)^s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => h1I h.1
  have hQ : (1 + Complex.I)^(-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => one_add_I_ne_zero h.1
  -- the integrand is a constant times the conjugate of the ray integrand
  have hL : ∀ ρ : ℝ, 0 < ρ →
      (ρ:ℂ)^(s-1) * Complex.exp (-(ρ:ℂ)^2/(2*π) + (1+Complex.I)*ρ/2)
        / (Complex.exp ((1+Complex.I)*ρ) - 1)
      = -((2*π:ℂ)^(s-1) * ((1 - Complex.I)^s)⁻¹) *
        (starRingEnd ℂ) (((1+Complex.I)*(((2*π)⁻¹ * ρ : ℝ):ℂ)) ^ (-(1 - (starRingEnd ℂ) s))
        * Complex.exp (π*Complex.I*((1+Complex.I)*(((2*π)⁻¹ * ρ : ℝ):ℂ))^2)
        / (2*Complex.I*Complex.sin (π*((1+Complex.I)*(((2*π)⁻¹ * ρ : ℝ):ℂ)))) * (1+Complex.I)) := by
    intro ρ hρ
    rw [fold_pt s ρ hρ]
    field_simp
  have hgi := fold_g_int _ hw
  have hgi1 := hgi.comp_mul_left' (R := (2*π)⁻¹) (by positivity)
  have hgi2 : Integrable (fun ρ : ℝ => (starRingEnd ℂ)
      (((1+Complex.I)*(((2*π)⁻¹ * ρ : ℝ):ℂ)) ^ (-(1 - (starRingEnd ℂ) s))
        * Complex.exp (π*Complex.I*((1+Complex.I)*(((2*π)⁻¹ * ρ : ℝ):ℂ))^2)
        / (2*Complex.I*Complex.sin (π*((1+Complex.I)*(((2*π)⁻¹ * ρ : ℝ):ℂ)))) * (1+Complex.I))) :=
    Integrable.mono' hgi1.norm
      (Complex.continuous_conj.comp_aestronglyMeasurable hgi1.aestronglyMeasurable)
      (ae_of_all _ (fun x => le_of_eq (RCLike.norm_conj _)))
  have hκint := hgi2.const_mul (-((2*π:ℂ)^(s-1) * ((1 - Complex.I)^s)⁻¹))
  refine ⟨hκint.integrableOn.congr_fun (fun ρ hρ => (hL ρ hρ).symm) measurableSet_Ioi, ?_⟩
  have hval : ∫ ρ in Set.Ioi (0:ℝ), (ρ:ℂ)^(s-1) * Complex.exp (-(ρ:ℂ)^2/(2*π) + (1+Complex.I)*ρ/2)
        / (Complex.exp ((1+Complex.I)*ρ) - 1)
      = -((2*π:ℂ)^(s-1) * ((1 - Complex.I)^s)⁻¹) * ((2*π:ℂ) * (starRingEnd ℂ)
        (∫ u in Ioi (0:ℝ), ((1+Complex.I)*u) ^ (-(1 - (starRingEnd ℂ) s))
          * Complex.exp (π*Complex.I*((1+Complex.I)*u)^2)
          / (2*Complex.I*Complex.sin (π*((1+Complex.I)*u))) * (1+Complex.I))) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => hL ρ hρ), integral_const_mul]
    congr 1
    have h := integral_comp_mul_left_Ioi (fun u : ℝ => (starRingEnd ℂ)
        (((1+Complex.I)*u) ^ (-(1 - (starRingEnd ℂ) s))
          * Complex.exp (π*Complex.I*((1+Complex.I)*u)^2)
          / (2*Complex.I*Complex.sin (π*((1+Complex.I)*u))) * (1+Complex.I)))
      (0:ℝ) (b := (2*π)⁻¹) (by positivity)
    rw [mul_zero] at h
    rw [h, integral_conj, inv_inv, Complex.real_smul]
    push_cast
    ring
  have hconj : (starRingEnd ℂ) (1 - Complex.exp (-(π * Complex.I * (-(1 - (starRingEnd ℂ) s)))))
      = 1 + Complex.exp (π * Complex.I * s) := by
    rw [map_sub, map_one, ← Complex.exp_conj]
    have e : (starRingEnd ℂ) (-(π * Complex.I * (-(1 - (starRingEnd ℂ) s))))
        = π * Complex.I * s - π * Complex.I := by
      simp only [map_neg, map_mul, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_conj]
      ring
    rw [e, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    ring
  have hfc := fold_const s
  have hnorm : ‖Complex.exp (π * Complex.I * s)‖ < 1 := by
    rw [Complex.norm_exp]
    have e : (π * Complex.I * s).re = -(π * s.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [e]
    have h := Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos Real.pi_pos hsim))
    rwa [Real.exp_zero] at h
  have hcos : 2 * Complex.cos (π * s / 2) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfc
    have h2 : 1 + Complex.exp (π * Complex.I * s) = 0 := by
      rcases mul_eq_zero.mp hfc.symm with h3 | h3
      · exact absurd h3 hQ
      · exact h3
    have h3 : Complex.exp (π * Complex.I * s) = -1 := by linear_combination h2
    rw [h3, norm_neg, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  rw [hval, fold_strip _ hw, fold_split _ hw, map_neg, map_mul, hconj]
  have hcp : (1 - Complex.I) ^ (-s) = ((1 - Complex.I)^s)⁻¹ := Complex.cpow_neg _ _
  have h2s : (2*π:ℂ)^s = (2*π:ℂ)^(s-1) * (2*π) := by
    have : s = (s - 1) + 1 := by ring
    nth_rewrite 1 [this]
    rw [Complex.cpow_add _ _ h2pi, Complex.cpow_one]
  rw [hcp] at hfc
  have hdiv : (1 + Complex.I) ^ (-s) * (1 + Complex.exp (π * Complex.I * s))
      / (2 * Complex.cos (π * s / 2)) = ((1 - Complex.I)^s)⁻¹ := by
    rw [← hfc, mul_div_assoc, div_self hcos, mul_one]
  rw [h2s]
  generalize (starRingEnd ℂ) (∫ u in Ioi (0:ℝ), ((1+Complex.I)*u) ^ (-(1 - (starRingEnd ℂ) s))
          * Complex.exp (π*Complex.I*((1+Complex.I)*u)^2)
          / (2*Complex.I*Complex.sin (π*((1+Complex.I)*u))) * (1+Complex.I)) = cJ
  calc -((2*π:ℂ)^(s-1) * ((1 - Complex.I)^s)⁻¹) * ((2*π:ℂ) * cJ)
      = (2*π:ℂ)^(s-1) * (2*π) * ((1 - Complex.I)^s)⁻¹ * (-cJ) := by ring
    _ = (2*π:ℂ)^(s-1) * (2*π) * ((1 + Complex.I) ^ (-s) * (1 + Complex.exp (π * Complex.I * s))
          / (2 * Complex.cos (π * s / 2))) * (-cJ) := by rw [hdiv]
    _ = _ := by ring

end RS3

theorem sol : Statement := RS3.fold

end

end FoldPart

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H2_R1.H4 :=
  FoldPart.sol
