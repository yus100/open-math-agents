import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H2_R1
import Mathlib

/-! SHIFT, ANALYTIC, MELLIN and ZETASUM: the residue shift of Siegel's line integral from the line through `1/2`
to the line through `N + 1/2` (namespace `ShiftPart`), its holomorphy in the exponent (`AnalyticPart`), the
Mellin representation of the power with the order of integration exchanged (`MellinPart`), and the Mellin
transform of `1/(e^((1+i) r) - 1)` (`ZetaSumPart`). Each part is proved against a local copy of its statement. -/

namespace ShiftPart

section
open Real
/-- The statement proved in this part, as in the hypothesis it belongs to. -/
def Statement : Prop := ∀ (s : ℂ) (N : ℕ),
  ∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)
      * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
    = (∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
        * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
      + ∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-s)
end

section
/-
SHIFT: Siegel's line integral on the line through `N + 1/2` (direction `1+i`) equals the one on the
line through `1/2` plus the Dirichlet sum `∑ n ≤ N, n^(-s)`.

Proof: induction on `N`. One step is the strip lemma (one simple pole of `1/(2i sin πx)` between two
parallel lines of direction `1+i`) applied to `E x = x^(-s) e^{πi x²}`, which is holomorphic on the
strip (the strip avoids the negative real axis) and has Gaussian decay there, uniformly in the line.
The residue at `n` is `(-1)^n n^(-s) e^{πi n²} = n^(-s)`.
-/

/- ### The strip lemma for lines of direction 1+i and the kernel 1/(2i sin): with one simple pole
(RSS.strip_pole, used below) and without (RSS.strip_free, not used here) -/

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

open Real MeasureTheory

namespace RSShift

/- ### The line `x = c + (1+i) y` -/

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

/-- `|e^{πi x²}| = e^{-2π·Re x·Im x}`. -/
lemma norm_exp_pi_I_sq (x : ℂ) :
    ‖Complex.exp (π*Complex.I*x^2)‖ = Real.exp (-(2*π*x.re*x.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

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

/- ### The numerator `E x = x^(-s) e^{πi x²}` on the strip between the lines through `n ± 1/2` -/

lemma differentiableAt_E (s : ℂ) (x : ℂ) (hx : x ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun x : ℂ => x^(-s) * Complex.exp (π*Complex.I*x^2)) x := by
  refine DifferentiableAt.mul ?_ (by fun_prop)
  exact DifferentiableAt.cpow differentiableAt_id (differentiableAt_const _) hx

/-- Gaussian decay of the numerator, uniform over the lines through `c ∈ [c₀, c₁]`, `0 < c₀`. -/
lemma norm_E_le (s : ℂ) (c₀ c₁ : ℝ) (hc₀ : 0 < c₀) (c : ℝ) (hc : c ∈ Set.Icc c₀ c₁) (y : ℝ) :
    ‖((c:ℂ) + (1+Complex.I)*y)^(-s) * Complex.exp (π*Complex.I*((c:ℂ) + (1+Complex.I)*y)^2)‖
      ≤ Real.exp (|s.re| * (c₁ + 2/c₀) + π*|s.im| + (2*|s.re| + 2*π*c₁)^2/(4*π))
          * Real.exp (-π*y^2) := by
  obtain ⟨hc0, hc1⟩ := hc
  have hcpos : 0 < c := lt_of_lt_of_le hc₀ hc0
  have hcim : ((c:ℂ)).im = 0 := Complex.ofReal_im c
  have hcre : ((c:ℂ)).re = c := Complex.ofReal_re c
  have e1 := norm_cpow_line_le (c:ℂ) hcim (by rw [hcre]; exact hcpos) s y
  have e2 := norm_exp_pi_I_sq ((c:ℂ) + (1+Complex.I)*y)
  rw [line_re, line_im _ hcim, hcre] at e2
  rw [hcre] at e1
  rw [norm_mul, e2, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hpi := Real.pi_pos
  have hsre := abs_nonneg s.re
  have hy := abs_nonneg y
  have h2c : 2/c ≤ 2/c₀ := div_le_div_of_nonneg_left (by norm_num) hc₀ hc0
  have hA : |s.re| * (c + 2/c) ≤ |s.re| * (c₁ + 2/c₀) :=
    mul_le_mul_of_nonneg_left (by linarith) hsre
  have hcy : -(c*y) ≤ c₁*|y| := by
    have h1 : -(c*y) ≤ c*|y| := by nlinarith [neg_abs_le y]
    have h2 : c*|y| ≤ c₁*|y| := mul_le_mul_of_nonneg_right hc1 hy
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2*|s.re| + 2*π*c₁ := ⟨_, rfl⟩
  rw [← hB]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = B^2/(4*π) := ⟨_, rfl⟩
  rw [← hD]
  have hD' : 4*π*D = B^2 := by rw [hD]; field_simp
  have hq : B * |y| ≤ π*y^2 + D := by
    have hy2 : y^2 = |y|^2 := (sq_abs y).symm
    have h0 : 4*π*(π*y^2 - B*|y| + D) = (2*π*|y| - B)^2 := by
      linear_combination hD' + 4*π*π*hy2
    have h1 : 0 ≤ 4*π*(π*y^2 - B*|y| + D) := by
      rw [h0]; exact sq_nonneg _
    have h2 : 0 ≤ π*y^2 - B*|y| + D := by
      by_contra hneg
      push Not at hneg
      nlinarith
    linarith
  have hlin : 2*|s.re| * |y| + -(2*π*(c+y)*y) ≤ B * |y| - 2*π*y^2 := by
    rw [hB]
    nlinarith
  linarith

/-- `e^{πi n²} = (-1)^n`. -/
lemma exp_pi_I_nat_sq (n : ℕ) : Complex.exp (π*Complex.I*(n:ℂ)^2) = (-1)^n := by
  have h : (π*Complex.I*(n:ℂ)^2) = ((n^2 : ℕ):ℂ) * (π*Complex.I) := by push_cast; ring
  rw [h, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rcases Nat.even_or_odd n with hn | hn
  · rw [Even.neg_one_pow hn, Even.neg_one_pow (Nat.even_pow.mpr ⟨hn, by norm_num⟩)]
  · rw [Odd.neg_one_pow hn, Odd.neg_one_pow hn.pow]

/- ### One step and the induction -/

lemma step (s : ℂ) (N : ℕ) :
    (∫ y : ℝ, ((N:ℂ) + 1 + 1/2 + (1+Complex.I)*y)^(-s)
        * Complex.exp (π*Complex.I*((N:ℂ) + 1 + 1/2 + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1 + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
    - (∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)
        * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I))
    = ((N:ℂ) + 1)^(-s) := by
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h := RSS.strip_pole (H := fun x : ℂ => x^(-s) * Complex.exp (π*Complex.I*x^2))
    (c₁ := (N:ℝ) + 1/2) (c₂ := (N:ℝ) + 1 + 1/2) (n := N + 1)
    (C := Real.exp (|s.re| * ((N:ℝ) + 1 + 1/2 + 2/((N:ℝ) + 1/2)) + π*|s.im|
      + (2*|s.re| + 2*π*((N:ℝ) + 1 + 1/2))^2/(4*π))) (κ := π) (B := 0) Real.pi_pos
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith)
    (fun c hc y => differentiableAt_E s _
      (line_mem_slitPlane (c:ℂ) (Complex.ofReal_im _)
        (by rw [Complex.ofReal_re]; linarith [hc.1]) y))
    (fun c hc y => by
      have hb := norm_E_le s _ _ (by linarith) c hc y
      rw [zero_mul, add_zero]
      exact hb)
  push_cast at h
  have hexp := exp_pi_I_nat_sq (N + 1)
  push_cast at hexp
  rw [h, hexp]
  have hsq : ((-1:ℂ))^(N+1) * (-1)^(N+1) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination ((N:ℂ) + 1)^(-s) * hsq

theorem shift (s : ℂ) (N : ℕ) :
    ∫ y : ℝ, ((N:ℂ) + 1/2 + (1+Complex.I)*y)^(-s)
        * Complex.exp (π*Complex.I*((N:ℂ) + 1/2 + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((N:ℂ) + 1/2 + (1+Complex.I)*y))) * (1+Complex.I)
      = (∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
          * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
          / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
        + ∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ← ih]
    have h := step s N
    push_cast
    linear_combination h

end RSShift

theorem sol : Statement :=
  fun s N => RSShift.shift s N

end

end ShiftPart

namespace AnalyticPart

section
open Real
/-- The statement proved in this part, as in the hypothesis it belongs to. -/
def Statement : Prop := Differentiable ℂ (fun w : ℂ =>
  ∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-w)
      * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
end

section
/- ANALYTIC: Siegel's line integral over the line through 1/2 in direction 1+i is entire in the exponent.
Differentiation under the integral sign with a Gaussian dominating function: on the line the kernel
`exp(pi i x^2) / (2 i sin(pi x))` has norm at most `exp(-2 pi y^2 + pi |y|)`, and the power and its logarithm
grow at most like `exp(const * |y|)`, uniformly for the exponent in a ball. -/

open Real MeasureTheory

namespace RSA

/- The line `x = c + (1+i) y` -/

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

/-- `|sin(π(1/2+(1+i)y))|² = cos²(πy) + sinh²(πy)`. -/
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
    have : π*((1:ℝ)/2 + y) = π*y + π/2 := by ring
    rw [this, Real.sin_add_pi_div_two]
  have h2 : Real.cos (π*(1/2 + y)) = -Real.sin (π*y) := by
    have : π*((1:ℝ)/2 + y) = π*y + π/2 := by ring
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

lemma den_ne_zero (y : ℝ) :
    2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y)) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (sin_line_ne_zero y)

/-- `|1/(2i sin(πx))·(1+i)| ≤ √2/2` on the line through `1/2`. -/
lemma norm_inv_sin_line_le (y : ℝ) :
    ‖(1+Complex.I) / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y)))‖ ≤ √2/2 := by
  have h := one_le_norm_sin_line y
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

/-- The logarithm of the modulus on the line grows at most linearly. -/
lemma abs_log_norm_line_le (c : ℂ) (hc : c.im = 0) (hc0 : 0 < c.re) (y : ℝ) :
    |Real.log ‖c + (1+Complex.I)*y‖| ≤ c.re + 2/c.re + 2*|y| := by
  have hx := line_ne_zero c hc hc0 y
  have hxpos : 0 < ‖c + (1+Complex.I)*y‖ := norm_pos_iff.mpr hx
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
  rw [abs_le]; constructor
  · have : 0 < 2/c.re := by positivity
    linarith [abs_nonneg y]
  · have : 0 < 2/c.re := by positivity
    linarith

/-- Crude bound for the power on the line. -/
lemma norm_cpow_line_le (c : ℂ) (hc : c.im = 0) (hc0 : 0 < c.re) (s : ℂ) (y : ℝ) :
    ‖(c + (1+Complex.I)*y)^(-s)‖
      ≤ Real.exp (|s.re| * (c.re + 2/c.re) + π*|s.im| + 2*|s.re| *|y|) := by
  have hx := line_ne_zero c hc hc0 y
  have hxpos : 0 < ‖c + (1+Complex.I)*y‖ := norm_pos_iff.mpr hx
  rw [Complex.norm_cpow_of_ne_zero hx, Real.rpow_def_of_pos hxpos, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  simp only [Complex.neg_re, Complex.neg_im]
  have habs := abs_log_norm_line_le c hc hc0 y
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

/- Specialisation to the line through `1/2` -/

lemma half_im : ((1/2:ℂ)).im = 0 := by norm_num
lemma half_re : ((1/2:ℂ)).re = 1/2 := by norm_num
lemma half_re_pos : 0 < ((1/2:ℂ)).re := by rw [half_re]; norm_num

/-- The power on the line through `1/2`, for an exponent of modulus at most `M`. -/
lemma norm_cpow_half_le (M : ℝ) (w : ℂ) (hw : ‖w‖ ≤ M) (y : ℝ) :
    ‖((1/2:ℂ) + (1+Complex.I)*y)^(-w)‖ ≤ Real.exp (M * (9/2) + π*M + 2*M*|y|) := by
  refine (norm_cpow_line_le (1/2) half_im half_re_pos w y).trans ?_
  apply Real.exp_le_exp.mpr
  rw [half_re]
  have hre : |w.re| ≤ M := (Complex.abs_re_le_norm w).trans hw
  have him : |w.im| ≤ M := (Complex.abs_im_le_norm w).trans hw
  have hy := abs_nonneg y
  have h1 : |w.re| * ((1:ℝ)/2 + 2/(1/2)) ≤ M * (9/2) := by
    have : ((1:ℝ)/2 + 2/(1/2)) = 9/2 := by norm_num
    rw [this]; linarith
  have h2 : π*|w.im| ≤ π*M := mul_le_mul_of_nonneg_left him Real.pi_pos.le
  have h3 : 2*|w.re| *|y| ≤ 2*M*|y| := by
    apply mul_le_mul_of_nonneg_right _ hy; linarith
  linarith

/-- The logarithm on the line through `1/2`. -/
lemma norm_log_half_le (y : ℝ) :
    ‖Complex.log ((1/2:ℂ) + (1+Complex.I)*y)‖ ≤ Real.exp (9/2 + π + 2*|y|) := by
  have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log ((1/2:ℂ) + (1+Complex.I)*y))
  rw [Complex.log_re, Complex.log_im] at h1
  have h2 := abs_log_norm_line_le (1/2) half_im half_re_pos y
  rw [half_re] at h2
  have h3 := Complex.abs_arg_le_pi ((1/2:ℂ) + (1+Complex.I)*y)
  have h4 := Real.add_one_le_exp (9/2 + π + 2*|y|)
  have : ((1:ℝ)/2 + 2/(1/2)) = 9/2 := by norm_num
  linarith

/-- The kernel on the line through `1/2` has Gaussian decay. -/
lemma norm_kernel_half_le (y : ℝ) :
    ‖Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      * ((1+Complex.I) / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))))‖
      ≤ Real.exp (-(2*π)*y^2 + π*|y|) * (√2/2) := by
  rw [norm_mul, norm_exp_pi_I_sq, line_re, line_im _ half_im, half_re]
  have e3 := norm_inv_sin_line_le y
  have e4 : Real.exp (-(2*π*((1:ℝ)/2+y)*y)) ≤ Real.exp (-(2*π)*y^2 + π*|y|) := by
    apply Real.exp_le_exp.mpr
    have h : -(y) ≤ |y| := neg_le_abs y
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (by linarith : 0 ≤ |y| + y)]
  gcongr

lemma continuous_cpow_line (c : ℂ) (hc : c.im = 0) (hc0 : 0 < c.re) (s : ℂ) :
    Continuous (fun y : ℝ => (c + (1+Complex.I)*y)^(-s)) := by
  refine Continuous.cpow (by fun_prop) continuous_const (fun y => line_mem_slitPlane c hc hc0 y)

lemma continuous_log_line (c : ℂ) (hc : c.im = 0) (hc0 : 0 < c.re) :
    Continuous (fun y : ℝ => Complex.log (c + (1+Complex.I)*y)) := by
  refine Continuous.clog (by fun_prop) (fun y => line_mem_slitPlane c hc hc0 y)

/-- The integrand is continuous on the line. -/
lemma continuous_F (s : ℂ) :
    Continuous (fun y : ℝ => ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
      * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) := by
  have h1 := continuous_cpow_line (1/2) half_im half_re_pos s
  exact Continuous.mul (Continuous.div (h1.mul (by fun_prop)) (by fun_prop) (fun y => den_ne_zero y))
    continuous_const

/-- The derivative of the integrand in the exponent is continuous on the line. -/
lemma continuous_F' (s : ℂ) :
    Continuous (fun y : ℝ => ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
      * Complex.log ((1/2:ℂ) + (1+Complex.I)*y) * (-1)
      * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) := by
  have h1 := continuous_cpow_line (1/2) half_im half_re_pos s
  have h2 := continuous_log_line (1/2) half_im half_re_pos
  exact Continuous.mul (Continuous.div (((h1.mul h2).mul continuous_const).mul (by fun_prop))
    (by fun_prop) (fun y => den_ne_zero y)) continuous_const

/-- The integrand, for an exponent of modulus at most `M`. -/
lemma norm_F_le (M : ℝ) (w : ℂ) (hw : ‖w‖ ≤ M) (y : ℝ) :
    ‖((1/2:ℂ) + (1+Complex.I)*y)^(-w)
      * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)‖
      ≤ Real.exp (M * (9/2) + π*M) * (√2/2) * Real.exp (-(2*π)*y^2 + (2*M + π)*|y|) := by
  have hrw : ((1/2:ℂ) + (1+Complex.I)*y)^(-w)
      * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)
      = ((1/2:ℂ) + (1+Complex.I)*y)^(-w)
      * (Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      * ((1+Complex.I) / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))))) := by ring
  rw [hrw, norm_mul]
  have e1 := norm_cpow_half_le M w hw y
  have e2 := norm_kernel_half_le y
  calc ‖((1/2:ℂ) + (1+Complex.I)*y)^(-w)‖
        * ‖Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
          * ((1+Complex.I) / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))))‖
      ≤ Real.exp (M * (9/2) + π*M + 2*M*|y|) * (Real.exp (-(2*π)*y^2 + π*|y|) * (√2/2)) := by
        gcongr
    _ = Real.exp (M * (9/2) + π*M) * (√2/2) * Real.exp (-(2*π)*y^2 + (2*M + π)*|y|) := by
        have h1 : Real.exp (M * (9/2) + π*M + 2*M*|y|)
            = Real.exp (M * (9/2) + π*M) * Real.exp (2*M*|y|) := Real.exp_add _ _
        have h2 : Real.exp (-(2*π)*y^2 + (2*M + π)*|y|)
            = Real.exp (2*M*|y|) * Real.exp (-(2*π)*y^2 + π*|y|) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h1, h2]; ring

/-- The derivative of the integrand, for an exponent of modulus at most `M`. -/
lemma norm_F'_le (M : ℝ) (w : ℂ) (hw : ‖w‖ ≤ M) (y : ℝ) :
    ‖((1/2:ℂ) + (1+Complex.I)*y)^(-w)
      * Complex.log ((1/2:ℂ) + (1+Complex.I)*y) * (-1)
      * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)‖
      ≤ Real.exp (M * (9/2) + π*M + 9/2 + π) * (√2/2)
          * Real.exp (-(2*π)*y^2 + (2*M + 2 + π)*|y|) := by
  have hrw : ((1/2:ℂ) + (1+Complex.I)*y)^(-w)
      * Complex.log ((1/2:ℂ) + (1+Complex.I)*y) * (-1)
      * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)
      = -(((1/2:ℂ) + (1+Complex.I)*y)^(-w)
      * Complex.log ((1/2:ℂ) + (1+Complex.I)*y)
      * (Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      * ((1+Complex.I) / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y)))))) := by ring
  rw [hrw, norm_neg, norm_mul, norm_mul]
  have e1 := norm_cpow_half_le M w hw y
  have e2 := norm_kernel_half_le y
  have e3 := norm_log_half_le y
  calc ‖((1/2:ℂ) + (1+Complex.I)*y)^(-w)‖ * ‖Complex.log ((1/2:ℂ) + (1+Complex.I)*y)‖
        * ‖Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
          * ((1+Complex.I) / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))))‖
      ≤ Real.exp (M * (9/2) + π*M + 2*M*|y|) * Real.exp (9/2 + π + 2*|y|)
          * (Real.exp (-(2*π)*y^2 + π*|y|) * (√2/2)) := by
        gcongr
    _ = Real.exp (M * (9/2) + π*M + 9/2 + π) * (√2/2)
          * Real.exp (-(2*π)*y^2 + (2*M + 2 + π)*|y|) := by
        have h1 : Real.exp (M * (9/2) + π*M + 2*M*|y|)
            = Real.exp (M * (9/2) + π*M) * Real.exp (2*M*|y|) := Real.exp_add _ _
        have h2 : Real.exp (9/2 + π + 2*|y|) = Real.exp (9/2 + π) * Real.exp (2*|y|) := Real.exp_add _ _
        have h3 : Real.exp (M * (9/2) + π*M + 9/2 + π)
            = Real.exp (M * (9/2) + π*M) * Real.exp (9/2 + π) := by
          rw [← Real.exp_add]; congr 1; ring
        have h4 : Real.exp (-(2*π)*y^2 + (2*M + 2 + π)*|y|)
            = Real.exp (2*M*|y|) * Real.exp (2*|y|) * Real.exp (-(2*π)*y^2 + π*|y|) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [h1, h2, h3, h4]; ring

/-- The integrand is integrable for every exponent. -/
lemma integrable_F (s : ℂ) :
    Integrable (fun y : ℝ => ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
      * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) :=
  integrable_of_gauss_bound (continuous_F s) (Real.exp (‖s‖ * (9/2) + π*‖s‖) * (√2/2)) (2*π)
    (2*‖s‖ + π) (by positivity) (fun y => norm_F_le ‖s‖ s le_rfl y)

/-- Differentiation in the exponent, at a fixed point of the line. -/
lemma hasDerivAt_F (w : ℂ) (y : ℝ) :
    HasDerivAt (fun w : ℂ => ((1/2:ℂ) + (1+Complex.I)*y)^(-w)
        * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
      (((1/2:ℂ) + (1+Complex.I)*y)^(-w)
        * Complex.log ((1/2:ℂ) + (1+Complex.I)*y) * (-1)
        * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) w := by
  have h0 : HasDerivAt (fun w : ℂ => ((1/2:ℂ) + (1+Complex.I)*y)^(-w))
      (((1/2:ℂ) + (1+Complex.I)*y)^(-w) * Complex.log ((1/2:ℂ) + (1+Complex.I)*y) * (-1)) w :=
    (hasDerivAt_neg w).const_cpow (Or.inl (line_ne_zero (1/2) half_im half_re_pos y))
  exact ((h0.mul_const _).div_const _).mul_const _

end RSA

theorem sol : Statement := by
  intro w₀
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ)
    (F := fun (w : ℂ) (y : ℝ) => ((1/2:ℂ) + (1+Complex.I)*y)^(-w)
      * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
    (F' := fun (w : ℂ) (y : ℝ) => ((1/2:ℂ) + (1+Complex.I)*y)^(-w)
      * Complex.log ((1/2:ℂ) + (1+Complex.I)*y) * (-1)
      * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
    (x₀ := w₀)
    (bound := fun y : ℝ => Real.exp ((‖w₀‖ + 1) * (9/2) + π*(‖w₀‖ + 1) + 9/2 + π) * (√2/2)
          * Real.exp (-(2*π)*y^2 + (2*(‖w₀‖ + 1) + 2 + π)*|y|))
    (s := Metric.ball w₀ 1) (Metric.ball_mem_nhds w₀ one_pos)
    (Filter.Eventually.of_forall fun w => (RSA.continuous_F w).aestronglyMeasurable)
    (RSA.integrable_F w₀)
    (RSA.continuous_F' w₀).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y w hw => RSA.norm_F'_le (‖w₀‖ + 1) w (by
      have h1 : ‖w - w₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      have h2 : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by simpa using norm_add_le (w - w₀) w₀
      linarith) y)
    (RSA.integrable_gauss _ (2*π) _ (by positivity))
    (Filter.Eventually.of_forall fun y w _ => RSA.hasDerivAt_F w y)
  exact key.2.differentiableAt

end

end AnalyticPart

namespace MellinPart

section
open Real
/-- The statement proved in this part, as in the hypothesis it belongs to. -/
def Statement : Prop := ∀ s : ℂ, 0 < s.re →
  Complex.Gamma s * (∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
      * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
    = (1+Complex.I)^s * ∫ ρ in Set.Ioi (0:ℝ), (ρ:ℂ)^(s-1) *
        ∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
              - (1+Complex.I)*ρ*((1/2:ℂ) + (1+Complex.I)*y))
          / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)
end

section

namespace RS3

open Real MeasureTheory Set Filter Asymptotics Topology

/- Line lemmas shared by the steps of the Riemann-Siegel tree. -/

/- ### The line `x = c + (1+i) y` -/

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

/- The Gamma integral with a complex rate: the three lemmas `gint`, `inv_slit`, `gammaInt` are
adapted from proofs/Green65.green_65.variants.prime_minus_one.R1.H1.lean (Apache-2.0). -/

lemma gint (s c : ℂ) (hs : 0 < s.re) (hc : 0 < c.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) (Ioi 0) := by
  have hloc : LocallyIntegrableOn (fun t : ℝ => Complex.exp (-(c * t))) (Ioi 0) :=
    (Continuous.continuousOn (by fun_prop)).locallyIntegrableOn measurableSet_Ioi
  have hn : ∀ t : ℝ, ‖Complex.exp (-(c * t))‖ = Real.exp (-c.re * t) := by
    intro t; rw [Complex.norm_exp]; congr 1; simp
  have htop : (fun t : ℝ => Complex.exp (-(c * t))) =O[atTop] fun t => Real.exp (-c.re * t) := by
    apply isBigO_of_le; intro t; rw [hn, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbot : (fun t : ℝ => Complex.exp (-(c * t))) =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(0:ℝ))) := by
    apply IsBigO.of_bound 1
    apply eventually_nhdsWithin_of_forall
    intro t ht
    rw [hn, neg_zero, Real.rpow_zero, norm_one, one_mul, Real.exp_le_one_iff]
    have : 0 < t := ht
    nlinarith
  have := mellinConvergent_of_isBigO_rpow_exp hc hloc htop hbot hs
  simpa [MellinConvergent, smul_eq_mul] using this

lemma inv_slit (c : ℂ) (hc : 0 < c.re) : 1 / c ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, one_div, Complex.inv_re]
  left
  have : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
  exact div_pos hc (Complex.normSq_pos.mpr this)

lemma gammaInt (s c : ℂ) (hs : 0 < s.re) (hc : 0 < c.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))
      = (1 / c) ^ s * Complex.Gamma s := by
  let U : Set ℂ := {c | 0 < c.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let f : ℂ → ℂ := fun c => ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))
  let g : ℂ → ℂ := fun c => (1 / c) ^ s * Complex.Gamma s
  have hf : DifferentiableOn ℂ f U := by
    intro c0 hc0
    have hc0' : 0 < c0.re := hc0
    apply DifferentiableAt.differentiableWithinAt
    let δ : ℝ := c0.re / 2
    have hδ : 0 < δ := by positivity
    let S : Set ℂ := {c | δ < c.re}
    have hS : S ∈ 𝓝 c0 := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by show δ < c0.re; simp only [δ]; linarith)
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun c (t : ℝ) => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t)))
      (F' := fun c (t : ℝ) => (t : ℂ) ^ (s - 1) * (Complex.exp (-(c * t)) * -(1 * (t : ℂ))))
      (bound := fun (t : ℝ) => ‖(t : ℂ) ^ ((s + 1) - 1) * Complex.exp (-((δ : ℂ) * t))‖) hS
      (by
        filter_upwards [hS] with c hc
        exact (gint s c hs (lt_trans hδ hc)).aestronglyMeasurable)
      (gint s c0 hs hc0')
      (by
        apply Measurable.aestronglyMeasurable
        fun_prop)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht c hc
        have ht' : (0:ℝ) < t := ht
        have hc' : δ < c.re := hc
        have e1 : (t : ℂ) ^ ((s + 1) - 1) = (t : ℂ) ^ (s - 1) * t := by
          rw [show (s + 1) - 1 = (s - 1) + 1 by ring,
            Complex.cpow_add _ _ (by exact_mod_cast ht'.ne'), Complex.cpow_one]
        rw [e1]
        simp only [norm_mul, norm_neg, one_mul, Complex.norm_exp, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ht']
        have : (-(c * (t:ℂ))).re ≤ (-((δ:ℂ) * (t:ℂ))).re := by
          simp; nlinarith
        have := Real.exp_le_exp.mpr this
        have h0 : 0 ≤ ‖(t : ℂ) ^ (s - 1)‖ := norm_nonneg _
        have h1 := mul_le_mul_of_nonneg_left this (mul_nonneg h0 ht'.le)
        nlinarith [h1])
      (by
        have := (gint (s + 1) (δ : ℂ) (by simp; linarith) (by simpa using hδ))
        exact this.norm)
      (by
        filter_upwards with t c _
        exact (((hasDerivAt_id c).mul_const (t : ℂ)).neg.cexp).const_mul _)
    exact key.2.differentiableAt
  have hg : DifferentiableOn ℂ g U := by
    intro c hc
    have hc' : 0 < c.re := hc
    have hne : c ≠ 0 := by intro h; rw [h] at hc'; simp at hc'
    apply DifferentiableAt.differentiableWithinAt
    exact (((differentiableAt_const (1:ℂ)).div differentiableAt_id hne).cpow_const
      (inv_slit c hc')).mul_const _
  have hfreq : ∃ᶠ z in 𝓝[≠] (1:ℂ), f z = g z := by
    let u : ℕ → ℂ := fun n => ((1 + 1 / ((n:ℝ) + 1) : ℝ) : ℂ)
    have hu : Tendsto u atTop (𝓝[≠] (1:ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have : Tendsto (fun n : ℕ => (1 + 1 / ((n:ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at this
        have := (Complex.continuous_ofReal.tendsto 1).comp this
        simpa [u, Function.comp_def] using this
      · filter_upwards with n
        simp only [u, Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        have h2 : (1 + 1 / ((n:ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h
        have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
    apply hu.frequently
    apply Frequently.of_forall
    intro n
    have hr : (0:ℝ) < 1 + 1 / ((n:ℝ) + 1) := by positivity
    exact Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr
  have := hf.analyticOnNhd hU |>.eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U]) hfreq
  exact this hc

/-- A positive real factor comes out of a complex power. -/
lemma ofReal_mul_cpow (r : ℝ) (hr : 0 < r) (x : ℂ) (hx : x ≠ 0) (s : ℂ) :
    ((r:ℂ) * x) ^ s = (r:ℂ) ^ s * x ^ s := by
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hx), Complex.cpow_def_of_ne_zero hr0,
    Complex.cpow_def_of_ne_zero hx, Complex.log_ofReal_mul hr hx, ← Complex.exp_add,
    Complex.ofReal_log hr.le]
  ring_nf

lemma lineX_re (y : ℝ) : ((1+Complex.I) * ((1/2:ℂ) + (1+Complex.I)*y)).re = 1/2 := by
  simp [Complex.mul_re]

lemma one_add_I_ne_zero : (1 + Complex.I) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma arg_sum_mem (y : ℝ) :
    Complex.arg (1+Complex.I) + Complex.arg ((1/2:ℂ) + (1+Complex.I)*y) ∈ Set.Ioc (-π) π := by
  have h1 : 0 ≤ Complex.arg (1+Complex.I) := Complex.arg_nonneg_iff.mpr (by simp)
  have h2 : |Complex.arg (1+Complex.I)| < π/2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp))
  have h2' := (abs_lt.mp h2).2
  rcases lt_or_ge y 0 with hy | hy
  · have h3 : Complex.arg ((1/2:ℂ) + (1+Complex.I)*y) < 0 :=
      Complex.arg_neg_iff.mpr (by simpa using hy)
    have h4 := Complex.neg_pi_lt_arg ((1/2:ℂ) + (1+Complex.I)*y)
    constructor <;> linarith [Real.pi_pos]
  · have h3 : |Complex.arg ((1/2:ℂ) + (1+Complex.I)*y)| < π/2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp; linarith))
    have h3' := abs_lt.mp h3
    constructor <;> linarith [Real.pi_pos]

lemma mul_line_cpow (s : ℂ) (y : ℝ) :
    ((1+Complex.I) * ((1/2:ℂ) + (1+Complex.I)*y)) ^ s
      = (1+Complex.I) ^ s * ((1/2:ℂ) + (1+Complex.I)*y) ^ s := by
  have hx : (1/2:ℂ) + (1+Complex.I)*y ≠ 0 := line_ne_zero (1/2) (by simp) (by simp) y
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero one_add_I_ne_zero hx),
    Complex.cpow_def_of_ne_zero one_add_I_ne_zero, Complex.cpow_def_of_ne_zero hx,
    (Complex.log_mul_eq_add_log_iff one_add_I_ne_zero hx).mpr (arg_sum_mem y), ← Complex.exp_add]
  ring_nf

lemma gamma_line (s : ℂ) (hs : 0 < s.re) (y : ℝ) :
    Complex.Gamma s * ((1/2:ℂ) + (1+Complex.I)*y) ^ (-s)
      = (1+Complex.I) ^ s * ∫ ρ in Ioi (0:ℝ), (ρ:ℂ) ^ (s-1) *
          Complex.exp (-(((1+Complex.I) * ((1/2:ℂ) + (1+Complex.I)*y)) * ρ)) := by
  have hre : 0 < ((1+Complex.I) * ((1/2:ℂ) + (1+Complex.I)*y)).re := by
    rw [lineX_re]; norm_num
  have harg : ((1+Complex.I) * ((1/2:ℂ) + (1+Complex.I)*y)).arg ≠ π :=
    Complex.slitPlane_arg_ne_pi (by rw [Complex.mem_slitPlane_iff]; exact Or.inl hre)
  have h0 : (1+Complex.I) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => one_add_I_ne_zero h.1
  rw [gammaInt s _ hs hre, one_div ((1+Complex.I) * ((1/2:ℂ) + (1+Complex.I)*y)),
    Complex.inv_cpow _ _ harg, mul_line_cpow, Complex.cpow_neg, mul_inv]
  field_simp

lemma integrable_E : Integrable (fun y : ℝ =>
    Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
      / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) := by
  refine (integrable_F 0 0).congr (ae_of_all _ fun y => ?_)
  simp

theorem mellin : ∀ s : ℂ, 0 < s.re →
    Complex.Gamma s * (∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
        * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
      = (1+Complex.I)^s * ∫ ρ in Set.Ioi (0:ℝ), (ρ:ℂ)^(s-1) *
          ∫ y : ℝ, Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
                - (1+Complex.I)*ρ*((1/2:ℂ) + (1+Complex.I)*y))
            / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I) := by
  intro s hs
  have hG := gint s (1/2) hs (by norm_num)
  have hE := integrable_E
  have hprod := Integrable.mul_prod (μ := volume) (ν := volume.restrict (Ioi (0:ℝ))) hE.norm hG.norm
  have hmeas : AEStronglyMeasurable (Function.uncurry (fun (y ρ : ℝ) =>
      (ρ:ℂ)^(s-1) * Complex.exp (-(((1+Complex.I) * ((1/2:ℂ) + (1+Complex.I)*y)) * ρ))
        * (Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
          / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))))
      (volume.prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry
    fun_prop
  have hint : Integrable (Function.uncurry (fun (y ρ : ℝ) =>
      (ρ:ℂ)^(s-1) * Complex.exp (-(((1+Complex.I) * ((1/2:ℂ) + (1+Complex.I)*y)) * ρ))
        * (Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
          / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))))
      (volume.prod (volume.restrict (Ioi (0:ℝ)))) := by
    refine (integrable_norm_iff hmeas).mp (hprod.congr (ae_of_all _ fun z => ?_))
    simp only [Function.uncurry, norm_mul, Complex.norm_exp]
    have e1 : (-(((1+Complex.I) * ((1/2:ℂ) + (1+Complex.I)*z.1)) * (z.2:ℂ))).re = -(1/2 * z.2) := by
      rw [Complex.neg_re, Complex.re_mul_ofReal, lineX_re]
    have e2 : (-((1/2:ℂ) * (z.2:ℂ))).re = -(1/2 * z.2) := by simp
    rw [e1, e2]
    ring
  have hswap := integral_integral_swap hint
  calc Complex.Gamma s * (∫ y : ℝ, ((1/2:ℂ) + (1+Complex.I)*y)^(-s)
        * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I))
      = ∫ y : ℝ, Complex.Gamma s * (((1/2:ℂ) + (1+Complex.I)*y)^(-s)
        * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
        / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) :=
        (integral_const_mul _ _).symm
    _ = ∫ y : ℝ, (1+Complex.I)^s * ∫ ρ in Ioi (0:ℝ),
          (ρ:ℂ)^(s-1) * Complex.exp (-(((1+Complex.I) * ((1/2:ℂ) + (1+Complex.I)*y)) * ρ))
          * (Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
            / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only []
        rw [integral_mul_const, ← mul_assoc ((1+Complex.I)^s), ← gamma_line s hs y]
        ring
    _ = (1+Complex.I)^s * ∫ y : ℝ, ∫ ρ in Ioi (0:ℝ),
          (ρ:ℂ)^(s-1) * Complex.exp (-(((1+Complex.I) * ((1/2:ℂ) + (1+Complex.I)*y)) * ρ))
          * (Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
            / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) :=
        integral_const_mul _ _
    _ = (1+Complex.I)^s * ∫ ρ in Ioi (0:ℝ), ∫ y : ℝ,
          (ρ:ℂ)^(s-1) * Complex.exp (-(((1+Complex.I) * ((1/2:ℂ) + (1+Complex.I)*y)) * ρ))
          * (Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2)
            / (2*Complex.I*Complex.sin (π*((1/2:ℂ) + (1+Complex.I)*y))) * (1+Complex.I)) := by
        rw [hswap]
    _ = _ := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun ρ => ?_)
        simp only []
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only []
        have e : Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2
                - (1+Complex.I)*ρ*((1/2:ℂ) + (1+Complex.I)*y))
            = Complex.exp (-(((1+Complex.I) * ((1/2:ℂ) + (1+Complex.I)*y)) * ρ))
              * Complex.exp (π*Complex.I*((1/2:ℂ) + (1+Complex.I)*y)^2) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [e]
        ring

end RS3

theorem sol : Statement := RS3.mellin

end

end MellinPart

namespace ZetaSumPart

section
open Real
/-- The statement proved in this part, as in the hypothesis it belongs to. -/
def Statement : Prop := ∀ s : ℂ, 1 < s.re →
  MeasureTheory.IntegrableOn
    (fun ρ : ℝ => (ρ:ℂ)^(s-1) / (Complex.exp ((1+Complex.I)*ρ) - 1)) (Set.Ioi 0) ∧
  ∫ ρ in Set.Ioi (0:ℝ), (ρ:ℂ)^(s-1) / (Complex.exp ((1+Complex.I)*ρ) - 1)
    = Complex.Gamma s * (1+Complex.I)^(-s) * riemannZeta s
end

section

namespace RS3

open Real MeasureTheory Set Filter Asymptotics Topology

/- The Gamma integral with a complex rate: the three lemmas `gint`, `inv_slit`, `gammaInt` are
adapted from proofs/Green65.green_65.variants.prime_minus_one.R1.H1.lean (Apache-2.0). -/

lemma gint (s c : ℂ) (hs : 0 < s.re) (hc : 0 < c.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))) (Ioi 0) := by
  have hloc : LocallyIntegrableOn (fun t : ℝ => Complex.exp (-(c * t))) (Ioi 0) :=
    (Continuous.continuousOn (by fun_prop)).locallyIntegrableOn measurableSet_Ioi
  have hn : ∀ t : ℝ, ‖Complex.exp (-(c * t))‖ = Real.exp (-c.re * t) := by
    intro t; rw [Complex.norm_exp]; congr 1; simp
  have htop : (fun t : ℝ => Complex.exp (-(c * t))) =O[atTop] fun t => Real.exp (-c.re * t) := by
    apply isBigO_of_le; intro t; rw [hn, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbot : (fun t : ℝ => Complex.exp (-(c * t))) =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(0:ℝ))) := by
    apply IsBigO.of_bound 1
    apply eventually_nhdsWithin_of_forall
    intro t ht
    rw [hn, neg_zero, Real.rpow_zero, norm_one, one_mul, Real.exp_le_one_iff]
    have : 0 < t := ht
    nlinarith
  have := mellinConvergent_of_isBigO_rpow_exp hc hloc htop hbot hs
  simpa [MellinConvergent, smul_eq_mul] using this

lemma inv_slit (c : ℂ) (hc : 0 < c.re) : 1 / c ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, one_div, Complex.inv_re]
  left
  have : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
  exact div_pos hc (Complex.normSq_pos.mpr this)

lemma gammaInt (s c : ℂ) (hs : 0 < s.re) (hc : 0 < c.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))
      = (1 / c) ^ s * Complex.Gamma s := by
  let U : Set ℂ := {c | 0 < c.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let f : ℂ → ℂ := fun c => ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t))
  let g : ℂ → ℂ := fun c => (1 / c) ^ s * Complex.Gamma s
  have hf : DifferentiableOn ℂ f U := by
    intro c0 hc0
    have hc0' : 0 < c0.re := hc0
    apply DifferentiableAt.differentiableWithinAt
    let δ : ℝ := c0.re / 2
    have hδ : 0 < δ := by positivity
    let S : Set ℂ := {c | δ < c.re}
    have hS : S ∈ 𝓝 c0 := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by show δ < c0.re; simp only [δ]; linarith)
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun c (t : ℝ) => (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t)))
      (F' := fun c (t : ℝ) => (t : ℂ) ^ (s - 1) * (Complex.exp (-(c * t)) * -(1 * (t : ℂ))))
      (bound := fun (t : ℝ) => ‖(t : ℂ) ^ ((s + 1) - 1) * Complex.exp (-((δ : ℂ) * t))‖) hS
      (by
        filter_upwards [hS] with c hc
        exact (gint s c hs (lt_trans hδ hc)).aestronglyMeasurable)
      (gint s c0 hs hc0')
      (by
        apply Measurable.aestronglyMeasurable
        fun_prop)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht c hc
        have ht' : (0:ℝ) < t := ht
        have hc' : δ < c.re := hc
        have e1 : (t : ℂ) ^ ((s + 1) - 1) = (t : ℂ) ^ (s - 1) * t := by
          rw [show (s + 1) - 1 = (s - 1) + 1 by ring,
            Complex.cpow_add _ _ (by exact_mod_cast ht'.ne'), Complex.cpow_one]
        rw [e1]
        simp only [norm_mul, norm_neg, one_mul, Complex.norm_exp, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ht']
        have : (-(c * (t:ℂ))).re ≤ (-((δ:ℂ) * (t:ℂ))).re := by
          simp; nlinarith
        have := Real.exp_le_exp.mpr this
        have h0 : 0 ≤ ‖(t : ℂ) ^ (s - 1)‖ := norm_nonneg _
        have h1 := mul_le_mul_of_nonneg_left this (mul_nonneg h0 ht'.le)
        nlinarith [h1])
      (by
        have := (gint (s + 1) (δ : ℂ) (by simp; linarith) (by simpa using hδ))
        exact this.norm)
      (by
        filter_upwards with t c _
        exact (((hasDerivAt_id c).mul_const (t : ℂ)).neg.cexp).const_mul _)
    exact key.2.differentiableAt
  have hg : DifferentiableOn ℂ g U := by
    intro c hc
    have hc' : 0 < c.re := hc
    have hne : c ≠ 0 := by intro h; rw [h] at hc'; simp at hc'
    apply DifferentiableAt.differentiableWithinAt
    exact (((differentiableAt_const (1:ℂ)).div differentiableAt_id hne).cpow_const
      (inv_slit c hc')).mul_const _
  have hfreq : ∃ᶠ z in 𝓝[≠] (1:ℂ), f z = g z := by
    let u : ℕ → ℂ := fun n => ((1 + 1 / ((n:ℝ) + 1) : ℝ) : ℂ)
    have hu : Tendsto u atTop (𝓝[≠] (1:ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have : Tendsto (fun n : ℕ => (1 + 1 / ((n:ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at this
        have := (Complex.continuous_ofReal.tendsto 1).comp this
        simpa [u, Function.comp_def] using this
      · filter_upwards with n
        simp only [u, Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        have h2 : (1 + 1 / ((n:ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h
        have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
    apply hu.frequently
    apply Frequently.of_forall
    intro n
    have hr : (0:ℝ) < 1 + 1 / ((n:ℝ) + 1) := by positivity
    exact Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr
  have := hf.analyticOnNhd hU |>.eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U]) hfreq
  exact this hc

/-- A positive real factor comes out of a complex power. -/
lemma ofReal_mul_cpow (r : ℝ) (hr : 0 < r) (x : ℂ) (hx : x ≠ 0) (s : ℂ) :
    ((r:ℂ) * x) ^ s = (r:ℂ) ^ s * x ^ s := by
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hx), Complex.cpow_def_of_ne_zero hr0,
    Complex.cpow_def_of_ne_zero hx, Complex.log_ofReal_mul hr hx, ← Complex.exp_add,
    Complex.ofReal_log hr.le]
  ring_nf

theorem zetasum (s : ℂ) (hs : 1 < s.re) :
    IntegrableOn (fun ρ : ℝ => (ρ:ℂ)^(s-1) / (Complex.exp ((1+Complex.I)*ρ) - 1)) (Ioi 0) ∧
    ∫ ρ in Ioi (0:ℝ), (ρ:ℂ)^(s-1) / (Complex.exp ((1+Complex.I)*ρ) - 1)
      = Complex.Gamma s * (1+Complex.I)^(-s) * riemannZeta s := by
  have hs0 : 0 < s.re := by linarith
  have h1I : (1 + Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  -- the geometric series
  have hq : ∀ ρ : ℝ, 0 < ρ → ‖Complex.exp (-((1+Complex.I)*ρ))‖ < 1 := by
    intro ρ hρ
    rw [Complex.norm_exp]
    have : (-((1+Complex.I)*(ρ:ℂ))).re = -ρ := by simp
    rw [this]
    have h := Real.exp_lt_exp.mpr (neg_lt_zero.mpr hρ)
    rwa [Real.exp_zero] at h
  have hgeo : ∀ ρ : ℝ, 0 < ρ → HasSum
      (fun n : ℕ => (ρ:ℂ)^(s-1) * Complex.exp (-((((n+1 : ℕ):ℂ) * (1+Complex.I)) * ρ)))
      ((ρ:ℂ)^(s-1) / (Complex.exp ((1+Complex.I)*ρ) - 1)) := by
    intro ρ hρ
    have h1 := (hasSum_geometric_of_norm_lt_one (hq ρ hρ)).mul_left
      (Complex.exp (-((1+Complex.I)*ρ)))
    have hne : Complex.exp ((1+Complex.I)*ρ) - 1 ≠ 0 := by
      intro h
      have h2 : Complex.exp (-((1+Complex.I)*ρ)) = 1 := by
        rw [Complex.exp_neg, sub_eq_zero.mp h, inv_one]
      have := hq ρ hρ
      rw [h2, norm_one] at this
      exact lt_irrefl _ this
    have hne2 : 1 - Complex.exp (-((1+Complex.I)*ρ)) ≠ 0 := by
      intro h
      have := hq ρ hρ
      rw [← sub_eq_zero.mp h, norm_one] at this
      exact lt_irrefl _ this
    have e : Complex.exp (-((1+Complex.I)*ρ)) * (1 - Complex.exp (-((1+Complex.I)*ρ)))⁻¹
        = 1 / (Complex.exp ((1+Complex.I)*ρ) - 1) := by
      rw [Complex.exp_neg] at hne2 ⊢
      have hE : Complex.exp ((1+Complex.I)*ρ) ≠ 0 := Complex.exp_ne_zero _
      field_simp
    rw [e] at h1
    have h3 := h1.mul_left ((ρ:ℂ)^(s-1))
    rw [mul_one_div] at h3
    have hfun : (fun n : ℕ => (ρ:ℂ)^(s-1) * Complex.exp (-((((n+1 : ℕ):ℂ) * (1+Complex.I)) * ρ)))
        = (fun n : ℕ => (ρ:ℂ)^(s-1) * (Complex.exp (-((1+Complex.I)*ρ))
            * Complex.exp (-((1+Complex.I)*ρ)) ^ n)) := by
      funext n
      congr 1
      rw [← pow_succ', ← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    rw [hfun]
    exact h3
  -- integrals of the terms
  have hre : ∀ n : ℕ, 0 < (((n+1 : ℕ):ℂ) * (1+Complex.I)).re := by
    intro n; simp; positivity
  have hterm : ∀ n : ℕ,
      ∫ ρ in Ioi (0:ℝ), (ρ:ℂ)^(s-1) * Complex.exp (-((((n+1 : ℕ):ℂ) * (1+Complex.I)) * ρ))
        = Complex.Gamma s * (1+Complex.I)^(-s) * (1 / ((n:ℂ) + 1) ^ s) := by
    intro n
    rw [gammaInt s _ hs0 (hre n)]
    have hc : (((n+1 : ℕ):ℂ) * (1+Complex.I)) = (((n+1 : ℕ):ℝ):ℂ) * (1+Complex.I) := by
      push_cast; ring
    have harg : ((((n+1 : ℕ):ℝ):ℂ) * (1+Complex.I)).arg ≠ π := by
      apply Complex.slitPlane_arg_ne_pi
      rw [Complex.mem_slitPlane_iff]; left
      rw [← hc]; exact hre n
    have harg2 : (1+Complex.I).arg ≠ π := by
      apply Complex.slitPlane_arg_ne_pi
      rw [Complex.mem_slitPlane_iff]; left; simp
    rw [hc, one_div, Complex.inv_cpow _ _ harg,
      ofReal_mul_cpow _ (by positivity) _ h1I, Complex.cpow_neg]
    have e : ((((n+1 : ℕ):ℝ)):ℂ) = (n:ℂ) + 1 := by push_cast; ring
    rw [e, mul_inv]
    ring
  have hFint : ∀ n : ℕ, Integrable
      (fun ρ : ℝ => (ρ:ℂ)^(s-1) * Complex.exp (-((((n+1 : ℕ):ℂ) * (1+Complex.I)) * ρ)))
      (volume.restrict (Ioi 0)) := fun n => gint s _ hs0 (hre n)
  have hnorm : ∀ n : ℕ,
      ∫ ρ in Ioi (0:ℝ), ‖(ρ:ℂ)^(s-1) * Complex.exp (-((((n+1 : ℕ):ℂ) * (1+Complex.I)) * ρ))‖
        = (1 / ((n:ℝ) + 1)) ^ s.re * Real.Gamma s.re := by
    intro n
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 (by positivity : (0:ℝ) < (n:ℝ) + 1)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => ?_)
    have hρ' : (0:ℝ) < ρ := hρ
    simp only [norm_mul, Complex.norm_exp]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hρ']
    congr 2
    all_goals simp
  have hsum : Summable (fun n : ℕ =>
      ∫ ρ in Ioi (0:ℝ), ‖(ρ:ℂ)^(s-1) * Complex.exp (-((((n+1 : ℕ):ℂ) * (1+Complex.I)) * ρ))‖) := by
    simp only [hnorm]
    apply Summable.mul_right
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
    refine h.congr (fun n => ?_)
    rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
    push_cast; rfl
  have hH := hasSum_integral_of_summable_integral_norm hFint hsum
  have hcongr : ∫ ρ in Ioi (0:ℝ),
      ∑' n : ℕ, (ρ:ℂ)^(s-1) * Complex.exp (-((((n+1 : ℕ):ℂ) * (1+Complex.I)) * ρ))
      = ∫ ρ in Ioi (0:ℝ), (ρ:ℂ)^(s-1) / (Complex.exp ((1+Complex.I)*ρ) - 1) :=
    setIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => (hgeo ρ hρ).tsum_eq)
  refine ⟨?_, ?_⟩
  · -- integrability by a direct bound
    have hdom := (gint ((s.re - 1 : ℝ) : ℂ) (1/2) (by simpa using hs) (by norm_num)).norm
    refine Integrable.mono' hdom ?_ ?_
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hρ' : (0:ℝ) < ρ := hρ
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hρ',
        Complex.norm_cpow_eq_rpow_re_of_pos hρ', Complex.norm_exp]
      have e1 : (-((1/2:ℂ) * (ρ:ℂ))).re = -(ρ/2) := by simp; ring
      have e2 : (((s.re - 1 : ℝ) : ℂ) - 1).re = s.re - 2 := by simp; ring
      have e3 : (s - 1).re = s.re - 1 := by simp
      rw [e1, e2, e3]
      have hden : ρ * Real.exp (ρ/2) ≤ ‖Complex.exp ((1+Complex.I)*ρ) - 1‖ := by
        have h1 : ‖Complex.exp ((1+Complex.I)*ρ)‖ - ‖(1:ℂ)‖ ≤ ‖Complex.exp ((1+Complex.I)*ρ) - 1‖ :=
          norm_sub_norm_le _ _
        rw [Complex.norm_exp, norm_one] at h1
        have e : ((1+Complex.I)*(ρ:ℂ)).re = ρ := by simp
        rw [e] at h1
        have h2 : ρ/2 ≤ Real.sinh (ρ/2) := Real.self_le_sinh_iff.mpr (by positivity)
        rw [Real.sinh_eq] at h2
        have h3 : Real.exp ρ = Real.exp (ρ/2) * Real.exp (ρ/2) := by
          rw [← Real.exp_add]; ring_nf
        have h4 : Real.exp (ρ/2) * Real.exp (-(ρ/2)) = 1 := by
          rw [← Real.exp_add]; simp
        have h5 := Real.exp_pos (ρ/2)
        nlinarith [Real.exp_pos (-(ρ/2))]
      have hpos : 0 < ρ * Real.exp (ρ/2) := by positivity
      calc ρ ^ (s.re - 1) / ‖Complex.exp ((1+Complex.I)*ρ) - 1‖
          ≤ ρ ^ (s.re - 1) / (ρ * Real.exp (ρ/2)) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hρ'.le _) hpos hden
        _ = ρ ^ (s.re - 2) * Real.exp (-(ρ/2)) := by
            have e4 : ρ ^ (s.re - 2) = ρ ^ (s.re - 1) / ρ := by
              rw [show s.re - 2 = (s.re - 1) - 1 by ring, Real.rpow_sub_one hρ'.ne']
            rw [e4, Real.exp_neg]
            field_simp
  · rw [← hcongr, ← hH.tsum_eq]
    simp only [hterm]
    rw [tsum_mul_left, zeta_eq_tsum_one_div_nat_add_one_cpow hs]

end RS3

theorem sol : Statement := RS3.zetasum

end

end ZetaSumPart

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H2_R1.H3 :=
  ⟨ShiftPart.sol, AnalyticPart.sol, MellinPart.sol, ZetaSumPart.sol⟩
