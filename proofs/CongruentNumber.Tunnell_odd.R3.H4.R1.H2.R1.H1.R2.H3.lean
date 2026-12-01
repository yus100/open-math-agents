-- Adapted from proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H1.lean of this repository (pull request 8467); changed for the odd case.
-- Adapted from proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.lean of this repository (pull request 8470); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H1_R2
import Mathlib

/-! Rankin–Selberg evaluation of the level-32 theta-product moment. -/

section
/- Disk primitive and level-two Fricke transformation for the conductor-32 eta product. -/

namespace TunnellFricke

open Complex hiding eta
open Function ModularForm Set Filter Metric
open UpperHalfPlane hiding I
open scoped Real Topology

noncomputable def h (z : ℂ) := eta z ^2 * eta (2*z)^2
noncomputable def W (z : ℂ) := -1/(2*z)
noncomputable def disk (q : ℂ) := (∏' n : ℕ, (1-(q^4)^(n+1)))^2 *
  (∏' n : ℕ, (1-(q^8)^(n+1)))^2

lemma disk_hol : DifferentiableOn ℂ disk (ball 0 1) := by
  have hc (a : ℕ) (ha : 0<a) : MapsTo (fun q : ℂ => q^a) (ball 0 1) (ball 0 1) := by
    intro q hq
    simpa [mem_ball,norm_pow] using pow_lt_one₀ (norm_nonneg q) (by simpa using hq) ha.ne'
  have hf (a : ℕ) (ha : 0<a) := differentiableOn_tprod_one_sub_pow.comp
    (show DifferentiableOn ℂ (fun q : ℂ => q^a) (ball 0 1) by fun_prop) (hc a ha)
  exact ((hf 4 (by decide)).pow 2).mul ((hf 8 (by decide)).pow 2)

lemma disk_rot (q : ℂ) : disk (I*q) = disk q := by
  simp [disk,mul_pow,I_pow_four,show Complex.I^8=1 by rw [show 8=4*2 by decide,pow_mul,I_pow_four,one_pow]]

lemma present (z : ℂ) : h z = Periodic.qParam 4 z * disk (Periodic.qParam 4 z) := by
  have h1 : Periodic.qParam 1 z = Periodic.qParam 4 z ^4 := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul]; push_cast; congr 1; ring
  have h2 : Periodic.qParam 1 (2*z) = Periodic.qParam 4 z ^8 := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul]; push_cast; congr 1; ring
  have h0 : Periodic.qParam 24 z ^2 * Periodic.qParam 24 (2*z)^2 = Periodic.qParam 4 z := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul,← Complex.exp_add]; push_cast; congr 1; ring
  simp only [h,eta,eta_q,h1,h2,mul_pow,disk]
  linear_combination (∏' k : ℕ, (1-(Periodic.qParam 4 z ^ 4)^(k+1)))^2 *
    (∏' k : ℕ, (1-(Periodic.qParam 4 z ^ 8)^(k+1)))^2 * h0

lemma sq_csqrt (z : ℂ) (hz : z ≠ 0) : sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz,← exp_nat_mul]
  convert Complex.exp_log hz using 2 <;> ring

lemma eta_S_sq (z : ℂ) (hz : 0<z.im) : eta (-1/z)^2 = (-I)*z*eta z^2 := by
  have e : eta (-1/z) = (sqrt I)⁻¹*(sqrt z * eta z) := eta_comp_eq_csqrt_I_inv hz
  rw [e,mul_pow,mul_pow,inv_pow,sq_csqrt I I_ne_zero,sq_csqrt z (ne_zero (⟨z,hz⟩:ℍ)),inv_I]
  ring

lemma h_fricke (z : ℂ) (hz : 0<z.im) : h (W z) = -2*z^2*h z := by
  have hz' : 0<(2*z).im := by simpa [mul_im] using hz
  have hz0 := ne_zero (⟨z,hz⟩:ℍ)
  simp only [h,W,eta_S_sq _ hz',show 2*(-1/(2*z)) = -1/z by field_simp,eta_S_sq _ hz]
  linear_combination 2*z^2*eta z^2*eta (2*z)^2*I_sq

lemma W_mem {z : ℂ} (hz : 0<z.im) : 0<(W z).im := by
  have h2 : 0<(2*z).im := by simpa [mul_im] using hz
  simpa [W,neg_div] using (⟨2*z,h2⟩:ℍ).im_inv_neg_coe_pos

noncomputable def c : ℂ := 2*(Real.pi:ℂ)*I/4

lemma hasDeriv_q (z : ℂ) : HasDerivAt (Periodic.qParam 4) (c*Periodic.qParam 4 z) z := by
  have e : Periodic.qParam 4 = fun z => exp (c*z) := by
    ext z
    simp only [Periodic.qParam,c]
    push_cast
    congr 1
    ring
  rw [e]
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul c).cexp

lemma q_T (z : ℂ) : Periodic.qParam 4 (z+1) = I*Periodic.qParam 4 z := by
  simp only [Periodic.qParam]
  push_cast
  rw [show 2*(Real.pi:ℂ)*I*(z+1)/4 = Real.pi/2*I + 2*Real.pi*I*z/4 by ring,
    exp_add,exp_pi_div_two_mul_I]

theorem primitive :
    ∃ J : ℂ → ℂ, (∀ z, 0<z.im → HasDerivAt J (c*h z) z) ∧
      Tendsto J (comap Complex.im atTop) (𝓝 0) ∧
      (∀ z, 0<z.im → J (z+1) = I*J z) ∧
      ∃ C : ℂ, ∀ z, 0<z.im → J (W z) = C-J z := by
  obtain ⟨G,hG0,hG⟩ := disk_hol.isExactOn_ball.with_val_at 0 0
  let J (z : ℂ) := G (Periodic.qParam 4 z)
  have qmem {z : ℂ} (hz : 0<z.im) : Periodic.qParam 4 z ∈ ball 0 1 := by
    simpa using Periodic.norm_qParam_lt_one (by norm_num : (0:ℝ)<4) hz
  have hJ (z : ℂ) (hz : 0<z.im) : HasDerivAt J (c*h z) z := by
    rw [show c*h z = disk (Periodic.qParam 4 z)*(c*Periodic.qParam 4 z) by rw [present]; ring]
    exact (hG _ (qmem hz)).comp z (hasDeriv_q z)
  have h0 : Tendsto J (comap Complex.im atTop) (𝓝 0) := by
    have hh := (hG 0 (mem_ball_self (by norm_num))).continuousAt.tendsto
    rw [hG0] at hh
    exact hh.comp ((Periodic.qParam_tendsto (by norm_num : (0:ℝ)<4)).mono_right nhdsWithin_le_nhds)
  have hA {q : ℂ} (hq : q ∈ ball 0 1) : I*q ∈ ball 0 1 := by simpa [mem_ball] using hq
  have da {q : ℂ} (hq : q ∈ ball 0 1) : HasDerivAt (fun w => G (I*w)) (I*disk q) q := by
    simpa only [Function.comp_def,id_eq, mul_one,disk_rot, mul_comm (disk q) I] using (hG _ (hA hq)).comp q ((hasDerivAt_id q).const_mul I)
  have db {q : ℂ} (hq : q ∈ ball 0 1) : HasDerivAt (fun w => I*G w) (I*disk q) q := (hG _ hq).const_mul I
  have rot : (ball 0 1).EqOn (fun w => G (I*w)) (fun w => I*G w) := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℂ) 1).isPreconnected
      (fun q hq => (da hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (db hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (da hq).deriv.trans (db hq).deriv.symm) (x:=0) (by simp) ?_
    simp [hG0]
  refine ⟨J,hJ,h0,fun z hz => ?_,?_⟩
  · simpa [J,q_T] using rot (qmem hz)
  · have dW (z : ℂ) (hz : 0<z.im) : HasDerivAt W (1/(2*z^2)) z := by
      have hz0 := ne_zero (⟨z,hz⟩:ℍ)
      have hh := (hasDerivAt_const z (-1:ℂ)).div ((hasDerivAt_id z).const_mul 2) (mul_ne_zero two_ne_zero hz0)
      change HasDerivAt W ((0*(2*z)-(-1)*(2*1))/(2*z)^2) z at hh
      rwa [show (0*(2*z)-(-1)*(2*1))/(2*z)^2 = 1/(2*z^2) by field_simp; ring] at hh
    have da (z : ℂ) (hz : 0<z.im) : HasDerivAt (fun w => J (W w)) (-(c*h z)) z := by
      have hz0 := ne_zero (⟨z,hz⟩:ℍ)
      rw [show -(c*h z) = c*h (W z)*(1/(2*z^2)) by rw [h_fricke z hz]; field_simp]
      exact (hJ (W z) (W_mem hz)).comp z (dW z hz)
    have db (z : ℂ) (hz : 0<z.im) := (hJ z hz).neg
    obtain ⟨C,hC⟩ := isOpen_upperHalfPlaneSet.exists_eq_add_of_deriv_eq
      (convex_halfSpace_im_gt 0).isPreconnected
      (fun z hz => (da z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (db z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (da z hz).deriv.trans (db z hz).deriv.symm)
    exact ⟨C,fun z hz => by simpa [sub_eq_add_neg,add_comm] using hC hz⟩

end TunnellFricke
end

section
/-
# The base cusp form for the congruent-number curves

The twelfth power of the eta product is a product of two rational dilates of
the modular discriminant. Its multiplier therefore has finite image, and on
the kernel the eta product is a weight-two cusp form. Its period is one.
Uniform convergence of the truncated products on compact subsets of the disk
identifies the Fourier coefficients with the prescribed integer coefficients.
-/

namespace TunnellRoot

open Complex UpperHalfPlane Matrix MatrixGroups ModularForm
open scoped Manifold Topology

lemma pow_slash (f : ℍ → ℂ) (g : SL(2, ℤ)) (k n : ℕ) :
    (f ^ n) ∣[((n*k : ℕ) : ℤ)] g = (f ∣[(k:ℤ)] g) ^ n := by
  induction n with
  | zero =>
    ext z
    simp [SL_slash_apply]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.cast_add, mul_slash_SL2, ih, pow_succ]

lemma zero_of_twelfth_power {f : ℍ → ℂ} (h : IsZeroAtImInfty (f ^ 12)) : IsZeroAtImInfty f := by
  rw [isZeroAtImInfty_iff] at h ⊢
  intro ε hε
  obtain ⟨b,hb⟩ := h (ε^12) (by positivity)
  refine ⟨b, fun z hz => ?_⟩
  have ht := hb z hz
  simp only [Pi.pow_apply, norm_pow] at ht
  exact le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) hε.le ht

lemma constant_of_twelfth_power (q : ℍ → ℂ) (hq : Continuous q) (hp : ∀ z, q z ^ 12 = 1)
    (x y : ℍ) : q x = q y := by
  let Z := Polynomial.nthRootsFinset 12 (1:ℂ)
  apply isPreconnected_univ.constant_of_mapsTo (T := (Z : Set ℂ)) Z.finite_toSet.isDiscrete
    hq.continuousOn _ (Set.mem_univ x) (Set.mem_univ y)
  exact fun z _ => (Polynomial.mem_nthRootsFinset (by decide : 0 < 12) 1).mpr (hp z)

theorem exists_cusp_root {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (f : ℍ → ℂ) (hhol : MDiff f) (hf : ∀ z, f z ≠ 0)
    (hperiod : f ∣[(2 : ℤ)] ModularGroup.T = f)
    (F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) 24) (hpow : ⇑F = f ^ 12) :
    ∃ H : Subgroup SL(2, ℤ), H.FiniteIndex ∧ ModularGroup.T ∈ H ∧
      ∃ G : CuspForm (H : Subgroup (GL (Fin 2) ℝ)) 2, ⇑G = f := by
  classical
  let base : ℍ := UpperHalfPlane.I
  let ratio (g : Γ) (z : ℍ) := (f ∣[(2 : ℤ)] (g.val)) z / f z
  have hpowg (g : Γ) : (f ∣[(2 : ℤ)] (g.val)) ^ 12 = f^12 := by
    have hh : (f^12) ∣[(24:ℤ)] g.val = (f∣[(2:ℤ)]g.val)^12 := pow_slash f g.val 2 12
    rw [← hh, ← hpow]
    exact F.slash_action_eq' _ ⟨g.val,g.property,rfl⟩
  have hrpow (g : Γ) (z : ℍ) : ratio g z ^ 12 = 1 := by
    have ht := congrFun (hpowg g) z
    change ((f ∣[(2 : ℤ)] (g.val)) z)^12 = f z ^12 at ht
    dsimp only [ratio]
    rw [div_pow, ht, div_self (pow_ne_zero _ (hf z))]
  have hrc (g : Γ) (z : ℍ) : ratio g z = ratio g base := by
    apply constant_of_twelfth_power _ _ (hrpow g)
    exact (hhol.slash 2 (g.val : GL (Fin 2) ℝ)).continuous.div hhol.continuous hf
  have hslash (g : Γ) : f ∣[(2 : ℤ)] g.val = ratio g base • f := by
    funext z
    exact (div_eq_iff (hf z)).mp (hrc g z)
  let χ : Γ →* ℂ := {
    toFun := fun g => ratio g base
    map_one' := by simp [ratio, hf]
    map_mul' := by
      intro g h
      have heq : (f ∣[(2 : ℤ)] ((g*h).val)) = (ratio g base * ratio h base) • f := by
        rw [Subgroup.coe_mul, SlashAction.slash_mul, hslash g, SL_slash,
          smul_slash, ← SL_slash, hslash h]
        simp [σ, smul_smul]
      exact (div_eq_iff (hf base)).mpr (congrFun heq base) }
  let χ' : Γ →* rootsOfUnity 12 ℂ := χ.toHomUnits.codRestrict _ (fun g => by
    change χ.toHomUnits g ^ 12 = 1
    ext
    exact hrpow g base)
  let H := χ'.ker.map Γ.subtype
  have hH : H.FiniteIndex := by
    constructor
    rw [Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := χ'.ker)) (Subgroup.FiniteIndex.index_ne_zero (H := Γ))
  have hker (g : Γ) : g ∈ χ'.ker ↔ ratio g base = 1 := by
    change χ' g = 1 ↔ _
    simp only [Subtype.ext_iff, Units.ext_iff]
    rfl
  have hsH (γ : SL(2, ℤ)) (hγ : γ ∈ H) : f ∣[(2 : ℤ)] γ = f := by
    obtain ⟨g,hg,rfl⟩ := hγ
    change f ∣[(2:ℤ)] g.val = f
    rw [hslash g, hker g |>.mp hg, one_smul]
  have hT' : ModularGroup.T ∈ H := by
    refine ⟨⟨_,hT⟩, (hker _).mpr ?_, rfl⟩
    simp [ratio, hperiod, hf]
  refine ⟨H,hH,hT', { toFun := f, slash_action_eq' := ?_, holo' := hhol, zero_at_cusps' := ?_ }, rfl⟩
  · rintro _ ⟨γ,hγ,rfl⟩
    exact hsH γ hγ
  · intro c hc
    have hsub : (H : Subgroup (GL (Fin 2) ℝ)) ≤ (Γ : Subgroup (GL (Fin 2) ℝ)) := by
      apply Subgroup.map_mono
      rintro γ ⟨g,-,rfl⟩
      exact g.property
    have hcSL : IsCusp c 𝒮ℒ := hc.mono (Subgroup.map_le_range _ _)
    apply (OnePoint.isZeroAt_iff_forall_SL2Z hcSL).mpr
    intro γ hγ
    apply zero_of_twelfth_power
    have hh : (f^12) ∣[(24:ℤ)] γ = (f∣[(2:ℤ)]γ)^12 := pow_slash f γ 2 12
    rw [← hh, ← hpow]
    exact ((OnePoint.isZeroAt_iff_forall_SL2Z hcSL).mp (F.zero_at_cusps' (hc.mono hsub))) γ hγ

end TunnellRoot

namespace TunnellRoot

open Complex UpperHalfPlane Matrix MatrixGroups ModularForm
open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup ConjAct Pointwise
open scoped Manifold

noncomputable def dilation (d : ℕ) (hd : 0 < d) : GL (Fin 2) ℚ :=
  mkOfDetNeZero !![(d:ℚ), 0; 0, 1] (by simp [Matrix.det_fin_two, hd.ne'])

noncomputable def dilR (d : ℕ) (hd : 0 < d) : GL (Fin 2) ℝ :=
  (dilation d hd).map (Rat.castHom ℝ)

lemma val_dilR (d : ℕ) (hd : 0 < d) : ((dilR d hd : GL (Fin 2) ℝ) : Matrix _ _ _) =
    !![(d:ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilR, dilation, mkOfDetNeZero]

lemma det_dilR (d : ℕ) (hd : 0 < d) : (dilR d hd).det.val = d := by
  rw [val_det_apply, val_dilR, Matrix.det_fin_two]
  simp

lemma delta_dilate_slash (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    CuspForm.translate CuspForm.discriminant (dilR d hd) τ =
    ModularForm.eta ((d:ℂ) * (τ : ℂ)) ^ 24 * (d : ℂ)^11 := by
  let g := dilR d hd
  have hdet : g.det.val = (d : ℝ) := det_dilR d hd
  have hpos : 0 < g.det.val := hdet ▸ (by exact_mod_cast hd)
  have hz : ↑(g • τ) = (d : ℂ) * (τ : ℂ) := by
    simp [UpperHalfPlane.coe_smul_of_det_pos hpos, num, denom, g,
      val_dilR]
  change (⇑CuspForm.discriminant ∣[(12:ℤ)] g) τ = _
  simp only [slash_apply, σ, hdet,
    CuspForm.coe_discriminant, ModularForm.discriminant, hz]
  simp [denom, g, val_dilR]
  norm_num [hd]

noncomputable def dilConj (d : ℕ) (hd : 0 < d) : Subgroup (GL (Fin 2) ℝ) :=
  toConjAct (dilR d hd)⁻¹ • 𝒮ℒ

lemma arith_dilConj (d : ℕ) (hd : 0 < d) : (dilConj d hd).IsArithmetic := by
  simpa only [map_inv, dilConj, dilR] using Subgroup.IsArithmetic.conj 𝒮ℒ (dilation d hd)⁻¹

lemma T_mem_dilConj (d : ℕ) (hd : 0 < d) : mapGL ℝ ModularGroup.T ∈ dilConj d hd := by
  change _ ∈ toConjAct (dilR d hd)⁻¹ • 𝒮ℒ
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul]
  refine ⟨ModularGroup.T ^ (d:ℤ), ?_⟩
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply Units.ext
  change (mapGL ℝ (ModularGroup.T ^ (d:ℤ))).val * (dilR d hd).val = (dilR d hd).val * (mapGL ℝ ModularGroup.T).val
  simp only [val_dilR, mapGL_coe_matrix, map_apply_coe, ModularGroup.coe_T_zpow, ModularGroup.coe_T]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private def restrictCusp {H Γ : Subgroup (GL (Fin 2) ℝ)} (h : H ≤ Γ) {k : ℤ}
    (F : CuspForm Γ k) : CuspForm H k where
  toFun := F
  slash_action_eq' g hg := F.slash_action_eq' g (h hg)
  holo' := F.holo'
  zero_at_cusps' hc := F.zero_at_cusps' (hc.mono h)

theorem exists_eta_base_cusp (f : ℍ → ℂ) (hhol : MDiff f) (hf : ∀ z, f z ≠ 0)
    (hperiod : f ∣[(2:ℤ)] ModularGroup.T = f)
    (hpow : ∀ z : ℍ, f z ^ 12 =
      ModularForm.eta (4 * (z : ℂ))^24 * ModularForm.eta (8 * (z : ℂ))^24) :
    ∃ H : Subgroup (GL (Fin 2) ℝ), H.IsArithmetic ∧ H.strictWidthInfty = 1 ∧
      ∃ G : CuspForm H 2, ⇑G = f := by
  let A := dilConj 4 (by decide)
  let B := dilConj 8 (by decide)
  have : A.IsArithmetic := arith_dilConj _ _
  have : B.IsArithmetic := arith_dilConj _ _
  let Γ := (A ⊓ B).comap (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ)
  have : Γ.FiniteIndex := Subgroup.IsArithmetic.finiteIndex_comap _
  have hT : ModularGroup.T ∈ Γ := ⟨T_mem_dilConj _ _, T_mem_dilConj _ _⟩
  have hsub : (Γ : Subgroup (GL (Fin 2) ℝ)) ≤ A ⊓ B := Subgroup.map_comap_le _ _
  let Fa := restrictCusp (hsub.trans inf_le_left)
    (CuspForm.translate CuspForm.discriminant (dilR 4 (by decide)))
  let Fb := restrictCusp (hsub.trans inf_le_right)
    (CuspForm.translate CuspForm.discriminant (dilR 8 (by decide)))
  let F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) 24 :=
    (((4:ℝ)^11 * 8^11)⁻¹) • Fa.mulModularForm (CuspForm.toModularFormₗ Fb)
  have hF : ⇑F = f^12 := by
    funext τ
    change (((4:ℝ)^11 * 8^11)⁻¹) •
      (CuspForm.translate CuspForm.discriminant (dilR 4 (by decide)) τ *
       CuspForm.translate CuspForm.discriminant (dilR 8 (by decide)) τ) = f τ ^ 12
    rw [delta_dilate_slash, delta_dilate_slash, hpow]
    norm_num [Complex.real_smul]
    ring
  obtain ⟨H,hH,hHT,G,hG⟩ := exists_cusp_root hT f hhol hf hperiod F hF
  let : H.FiniteIndex := hH
  exact ⟨H, inferInstance, Subgroup.strictWidthInfty_eq_one_of_T_mem hHT, G, hG⟩

end TunnellRoot

namespace TunnellEtaUniform

open Filter Finset Polynomial
open scoped Topology

lemma eval_base_partial (D : ℕ) (q : ℂ) :
    (X * ∏ k ∈ Icc 1 D, ((1 - (X : ℂ[X])^(4*k))^2 * (1-X^(8*k))^2)).eval q =
      q * (∏ k ∈ range D, (1-(q^4)^(k+1)))^2 * (∏ k ∈ range D, (1-(q^8)^(k+1)))^2 := by
  simp only [eval_mul, eval_X, eval_prod, eval_pow, eval_sub, eval_one]
  induction D with
  | zero => simp
  | succ d ih =>
    rw [prod_Icc_succ_top (by omega : 1 ≤ d+1), prod_range_succ, prod_range_succ,
      ← mul_assoc, ih]
    simp only [← pow_mul]
    ring

theorem base_locallyUniform :
    TendstoLocallyUniformlyOn
      (fun (D : ℕ) (q : ℂ) =>
        (X * ∏ k ∈ Icc 1 D, ((1 - (X : ℂ[X])^(4*k))^2 * (1-X^(8*k))^2)).eval q)
      (fun q => q * (∏' k : ℕ, (1 - (q^4)^(k+1)))^2 * (∏' k : ℕ, (1 - (q^8)^(k+1)))^2)
      atTop (Metric.ball 0 1) := by
  let U := Metric.ball (0 : ℂ) 1
  let E (a : ℕ) (q : ℂ) : ℂ := ∏' k : ℕ, (1 - (q^a)^(k+1))
  let P (a D : ℕ) (q : ℂ) : ℂ := ∏ k ∈ range D, (1 - (q^a)^(k+1))
  have maps (a : ℕ) (ha : 0 < a) : Set.MapsTo (fun q : ℂ => q^a) U U := by
    intro q hq
    simp only [U, Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
    exact pow_lt_one₀ (norm_nonneg _) hq ha.ne'
  have h (a : ℕ) (ha : 0 < a) : TendstoLocallyUniformlyOn (P a) (E a) atTop U := by
    dsimp only [P, E]
    exact (ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.comp _ (maps a ha)
      (by fun_prop)).hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  have hc (a : ℕ) (ha : 0 < a) : ContinuousOn (E a) U := by
    dsimp only [E]
    exact ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn.comp (by fun_prop) (maps a ha)
  have hi : TendstoLocallyUniformlyOn (fun (_ : ℕ) (q : ℂ) => q) id atTop U := by
    intro u hu x _
    exact ⟨Set.univ, univ_mem, .of_forall fun _ y _ => refl_mem_uniformity hu⟩
  have hs (a : ℕ) (ha : 0 < a) := (h a ha).mul₀ (h a ha) (hc a ha) (hc a ha)
  have hu := (hi.mul₀ (hs 4 (by decide)) continuousOn_id ((hc 4 (by decide)).mul (hc 4 (by decide)))).mul₀
    (hs 8 (by decide)) (continuousOn_id.mul ((hc 4 (by decide)).mul (hc 4 (by decide))))
    ((hc 8 (by decide)).mul (hc 8 (by decide)))
  simp_rw [eval_base_partial]
  simp only [pow_two]
  exact hu

end TunnellEtaUniform

namespace TunnellTaylor

open Filter Polynomial Finset
open scoped Topology

lemma deriv_eval (p : ℂ[X]) :
    deriv (fun z => p.eval z) = fun z => p.derivative.eval z :=
  funext fun z => (p.hasDerivAt z).deriv

lemma taylor_of_convergent_polynomials (P : ℕ → ℂ[X]) (f : ℂ → ℂ)
    (h : TendstoLocallyUniformlyOn (fun D z => (P D).eval z) f atTop (Metric.ball 0 1))
    (m : ℕ) (b : ℂ) (hst : ∀ D ≥ m, (P D).coeff m = b) :
    (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 = b := by
  have iter (j : ℕ) : TendstoLocallyUniformlyOn
      (fun D z => (derivative^[j] (P D)).eval z) (iteratedDeriv j f)
      atTop (Metric.ball 0 1) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have h' := ih.deriv (Eventually.of_forall fun D => (derivative^[j] (P D)).differentiableOn)
        Metric.isOpen_ball
      simpa only [iteratedDeriv_succ, Function.comp_def, deriv_eval, Function.iterate_succ_apply'] using h'
  have ht := (iter m).tendsto_at (show (0 : ℂ) ∈ Metric.ball 0 1 by simp)
  have hconst : ∀ᶠ D in atTop, (derivative^[m] (P D)).eval 0 = (m.factorial : ℂ) * b := by
    filter_upwards [eventually_ge_atTop m] with D hD
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
    simp [hst D hD, mul_comm, Nat.descFactorial_self]
  have hev : iteratedDeriv m f 0 = (m.factorial : ℂ) * b :=
    tendsto_nhds_unique ht (tendsto_nhds_of_eventually_eq hconst)
  rw [hev]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m), one_mul]

lemma coeff_mul_one_sub_pow {R : Type*} [CommRing R] (p : R[X]) {m k : ℕ} (hk : m < k) :
    (p * (1 - X ^ k)).coeff m = p.coeff m := by
  simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg (by omega : ¬k ≤ m), sub_zero]

lemma base_stable {R : Type*} [CommRing R] (m D : ℕ) (hD : m ≤ D) :
    (X * ∏ k ∈ Icc 1 D, ((1 - (X : R[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m =
    (X * ∏ k ∈ Icc 1 m, ((1 - (X : R[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m := by
  induction D, hD using Nat.le_induction with
  | base => rfl
  | succ D hD ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ D+1)]
    simp only [pow_two, ← mul_assoc]
    rw [coeff_mul_one_sub_pow _ (by omega : m < 8*(D+1)),
      coeff_mul_one_sub_pow _ (by omega : m < 8*(D+1)),
      coeff_mul_one_sub_pow _ (by omega : m < 4*(D+1)),
      coeff_mul_one_sub_pow _ (by omega : m < 4*(D+1))]
    simpa only [pow_two, ← mul_assoc] using ih

lemma base_taylor (f : ℂ → ℂ)
    (h : TendstoLocallyUniformlyOn
      (fun (D : ℕ) (z : ℂ) => z * ∏ k ∈ Icc 1 D, ((1-z^(4*k))^2 * (1-z^(8*k))^2))
      f atTop (Metric.ball 0 1)) (m : ℕ) :
    (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 =
      (((X * ∏ k ∈ Icc 1 m, ((1-(X : ℤ[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m : ℤ) : ℂ) := by
  let P (D : ℕ) : ℤ[X] := X * ∏ k ∈ Icc 1 D, ((1-X^(4*k))^2 * (1-X^(8*k))^2)
  apply taylor_of_convergent_polynomials (fun D => (P D).map (Int.castRingHom ℂ))
  · simpa only [P, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_X] using h
  · intro D hD
    rw [Polynomial.coeff_map]
    exact congrArg (fun z : ℤ => (z : ℂ)) (base_stable (R := ℤ) m D hD)

end TunnellTaylor

namespace TunnellEtaValue
open UpperHalfPlane Function MatrixGroups ModularForm
open scoped Manifold Real Topology

noncomputable def etaValue (z : ℍ) : ℂ :=
  eta (4*(z:ℂ))^2 * eta (8*(z:ℂ))^2

noncomputable def diskValue (q : ℂ) : ℂ :=
  q * (∏' k : ℕ, (1-(q^4)^(k+1)))^2 * (∏' k : ℕ, (1-(q^8)^(k+1)))^2

lemma etaValue_hol : MDiff etaValue := by
  have h (a : ℕ) (ha : 0 < a) : MDiff (fun z : ℍ => eta ((a:ℂ)*z)) := by
    intro z
    have hz : (a:ℂ)*(z:ℂ) ∈ upperHalfPlaneSet := by
      change 0 < ((a:ℂ)*(z:ℂ)).im
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr ha : 0 < (a : ℝ)) z.im_pos
    exact (differentiableAt_eta_of_mem_upperHalfPlaneSet hz).mdifferentiableAt.comp z
      (mdifferentiableAt_const.mul (UpperHalfPlane.mdifferentiable_coe z))
  exact ((h 4 (by decide)).pow 2).mul ((h 8 (by decide)).pow 2)

lemma etaValue_ne (z : ℍ) : etaValue z ≠ 0 := by
  have h (a : ℕ) (ha : 0 < a) : eta ((a:ℂ)*z) ≠ 0 := by
    apply eta_ne_zero
    change 0 < ((a:ℂ)*(z:ℂ)).im
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr ha : 0 < (a:ℝ)) z.im_pos
  exact mul_ne_zero (pow_ne_zero 2 (h 4 (by decide))) (pow_ne_zero 2 (h 8 (by decide)))

lemma etaValue_pow (z : ℍ) :
    etaValue z ^ 12 = eta (4*(z:ℂ)) ^ 24 * eta (8*(z:ℂ)) ^ 24 := by
  simp only [etaValue, mul_pow, ← pow_mul]

lemma qparam_dilate (a : ℕ) (z : ℂ) :
    Periodic.qParam 1 ((a:ℂ)*z) = (Periodic.qParam 1 z)^a := by
  simp only [Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma etaValue_eq (z : ℍ) : etaValue z = diskValue (Periodic.qParam 1 z) := by
  have hlead : Periodic.qParam 24 (4*(z:ℂ))^2 * Periodic.qParam 24 (8*(z:ℂ))^2 =
      Periodic.qParam 1 z := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  unfold etaValue diskValue eta eta_q
  rw [show (4:ℂ) = (4:ℕ) by norm_num, qparam_dilate,
    show (8:ℂ) = (8:ℕ) by norm_num, qparam_dilate]
  rw [mul_pow, mul_pow]
  linear_combination (∏' k : ℕ, (1-(Periodic.qParam 1 z ^ 4)^(k+1)))^2 *
    (∏' k : ℕ, (1-(Periodic.qParam 1 z ^ 8)^(k+1)))^2 * hlead

lemma etaValue_period : etaValue ∣[(2:ℤ)] ModularGroup.T = etaValue := by
  funext z
  have hd : denom (ModularGroup.T : GL (Fin 2) ℝ) z = 1 := by
    simp [denom, Matrix.SpecialLinearGroup.map_apply_coe, ModularGroup.coe_T]
  rw [SL_slash_apply, hd, one_zpow, mul_one, modular_T_smul]
  simp only [etaValue_eq]
  have h : Periodic.qParam 1 (1+(z:ℂ)) = Periodic.qParam 1 z := by
    simp only [Periodic.qParam, Complex.ofReal_one, div_one, mul_add, mul_one, Complex.exp_add]
    rw [show 2*(Real.pi:ℂ)*Complex.I = (2*Real.pi:ℝ)*Complex.I by push_cast; rfl]
    simp
  change diskValue (Periodic.qParam 1 (1+(z:ℂ))) = _
  rw [h]

lemma cusp_disk_near_zero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hwidth : Γ.strictWidthInfty = 1) (G : CuspForm Γ 2) (hg : ⇑G = etaValue) :
    UpperHalfPlane.cuspFunction 1 G =ᶠ[𝓝 0] diskValue := by
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : 0 < (1:ℝ))] with q hq
  by_cases h0 : q=0
  · subst q
    rw [CuspFormClass.cuspFunction_apply_zero G one_pos (hwidth ▸ Γ.strictWidthInfty_mem_strictPeriods)]
    simp [diskValue]
  have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos (by simpa using hq : ‖q‖ < 1) h0
  let z : ℍ := ⟨Periodic.invQParam 1 q, him⟩
  have hqz : Periodic.qParam 1 (z:ℂ) = q := Periodic.qParam_right_inv one_ne_zero h0
  rw [← hqz, SlashInvariantFormClass.eq_cuspFunction G z
    (hwidth ▸ Γ.strictWidthInfty_mem_strictPeriods) one_ne_zero, hg, etaValue_eq]

end TunnellEtaValue

open UpperHalfPlane MatrixGroups
open TunnellEtaValue

theorem TunnellEtaValue.actual_form :
    ∃ (H : Subgroup (GL (Fin 2) ℝ)) (hH : H.IsArithmetic) (_ : H.strictWidthInfty = 1)
      (F : CuspForm H 2), (∀ z : ℍ, F z = TunnellFricke.h (4*(z:ℂ))) ∧
      ∀ m : ℕ, (qExpansion 1 F).coeff m = (((Polynomial.X *
        ∏ i ∈ Finset.Icc 1 m, ((1-(Polynomial.X:Polynomial ℤ)^(4*i))^2*(1-Polynomial.X^(8*i))^2)).coeff m:ℤ):ℂ) := by
  obtain ⟨H, hH, hw, G, hg⟩ := TunnellRoot.exists_eta_base_cusp etaValue
    etaValue_hol etaValue_ne etaValue_period etaValue_pow
  let _ := hH
  refine ⟨H, hH, hw, G, ?_, ?_⟩
  · intro z
    rw [hg]
    simp only [etaValue,TunnellFricke.h,show 2*(4*(z:ℂ)) = 8*z by ring]
  intro m
  rw [qExpansion_coeff, (cusp_disk_near_zero hw G hg).iteratedDeriv_eq]
  apply TunnellTaylor.base_taylor
  unfold diskValue
  convert TunnellEtaUniform.base_locallyUniform using 1
  funext D z
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]
end

section
/-
# The base curve and its eta product

The coefficients of η(4z)²η(8z)² are sums of primary Gaussian integers of
fixed norm. Finite Gaussian binomial identities prove the theta expansion,
including Jacobi's cubic identity by differentiation. Coprime factorization
and prime-power recurrences on the Gaussian integers give the Hecke relations.
For split primes the quartic Jacobi sum has norm p, and the rational subgroup
of order eight determines the primary generator giving the Frobenius trace.
-/

/- Primary generators in the Gaussian coefficient formula for η(4τ)²η(8τ)². -/

namespace TunnellGaussian

open GaussianInt

def Primary (z : GaussianInt) : Prop := (⟨2,2⟩ : GaussianInt) ∣ z-1

lemma primary_iff (z : GaussianInt) :
    Primary z ↔ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1 := by
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    have ha := congrArg Zsqrtd.re h
    have hb := congrArg Zsqrtd.im h
    change z.re - 1 = 2*u + -1*2*v at ha
    change z.im - 0 = 2*v + 2*u at hb
    omega
  · rintro ⟨h₁,h₂⟩
    refine ⟨⟨(z.re + z.im - 1)/4, (z.im - z.re + 1)/4⟩, ?_⟩
    ext
    · change z.re - 1 = 2*((z.re + z.im - 1)/4) + -1*2*((z.im - z.re + 1)/4)
      omega
    · change z.im - 0 = 2*((z.im - z.re + 1)/4) + 2*((z.re + z.im - 1)/4)
      omega

lemma primary_mul_iff {z w : GaussianInt} (hz : Primary z) : Primary (z*w) ↔ Primary w := by
  have h : (⟨2,2⟩ : GaussianInt) ∣ (z-1)*w := dvd_mul_of_dvd_left hz _
  unfold Primary
  rw [show z*w - 1 = (z-1)*w + (w-1) by ring, dvd_add_right h]

lemma primary_star {z : GaussianInt} (hz : Primary z) : Primary (star z) := by
  rw [primary_iff] at hz ⊢
  change (-z.im) % 2 = 0 ∧ (z.re - z.im) % 4 = 1
  omega

lemma norm_sq (z : GaussianInt) : z.norm = z.re^2 + z.im^2 := by rw [Zsqrtd.norm_def]; ring

lemma units_cases {u : GaussianInt} (hu : IsUnit u) :
    (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨
    (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
  have h := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mpr hu
  rw [norm_sq] at h
  have hr : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg (u.re+1), sq_nonneg (u.re-1), sq_nonneg u.im]
  have hi : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg (u.im+1), sq_nonneg (u.im-1), sq_nonneg u.re]
  obtain ⟨hr₁, hr₂⟩ := hr
  obtain ⟨hi₁, hi₂⟩ := hi
  interval_cases h₁ : u.re <;> interval_cases h₂ : u.im <;> simp_all

lemma primary_unit_eq_one {u : GaussianInt} (h : Primary u) (hu : IsUnit u) : u = 1 := by
  have h' := (primary_iff _).mp h
  rcases units_cases hu with h | h | h | h <;> rcases h with ⟨hr, hi⟩ <;> simp [hr,hi] at h'
  ext <;> assumption

lemma primary_associated_eq {z w : GaussianInt} (hz : Primary z) (hw : Primary w) (h : Associated z w) :
    z = w := by
  obtain ⟨u,rfl⟩ := h
  rw [primary_unit_eq_one ((primary_mul_iff hz).mp hw) u.isUnit, mul_one]

lemma square_mod_two (a : ℤ) : a^2 % 2 = a % 2 := by
  rw [sq, Int.mul_emod]
  rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with h | h <;> rw [h] <;> decide

lemma exists_primary_associate (z : GaussianInt) (ho : z.norm % 2 = 1) :
    ∃ w : GaussianInt, Primary w ∧ Associated w z := by
  rw [norm_sq, Int.add_emod, square_mod_two, square_mod_two] at ho
  have orient (v : GaussianInt) (hi : v.im % 2 = 0) (hr : v.re % 2 = 1) :
      ∃ w : GaussianInt, Primary w ∧ Associated w v := by
    by_cases hs : (v.re + v.im) % 4 = 1
    · exact ⟨v, (primary_iff _).mpr ⟨hi,hs⟩, Associated.refl _⟩
    · refine ⟨-v, (primary_iff _).mpr ?_, ?_⟩
      · change (-v.im)%2 = 0 ∧ (-v.re + -v.im)%4 = 1
        omega
      · simpa using associated_mul_unit_left v (-1) (isUnit_neg.mpr isUnit_one)
  by_cases he : z.im % 2 = 0
  · exact orient _ he (by omega)
  · let i : GaussianInt := ⟨0,1⟩
    have hu : IsUnit i := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) i).mp (by decide)
    obtain ⟨w,hw,hwz⟩ := orient (z*i)
      (by change (z.re * 1 + z.im * 0)%2 = 0; omega)
      (by change (z.re * 0 + -1*z.im*1)%2 = 1; omega)
    exact ⟨w,hw,hwz.trans (associated_mul_unit_left z i hu)⟩

lemma primary_odd_norm {z : GaussianInt} (h : Primary z) : z.norm % 2 = 1 := by
  rw [norm_sq, Int.add_emod, square_mod_two, square_mod_two]
  have := (primary_iff _).mp h
  omega

lemma coprime_of_norms {z w : GaussianInt} (hc : Nat.Coprime z.norm.natAbs w.norm.natAbs) :
    IsCoprime z w := by
  have h := hc.isCoprime.map (Int.castRingHom GaussianInt)
  have hz : z ∣ (z.norm.natAbs : GaussianInt) := by
    rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  have hw : w ∣ (w.norm.natAbs : GaussianInt) := by
    rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  apply IsCoprime.of_isCoprime_of_dvd_right _ hw
  apply IsCoprime.of_isCoprime_of_dvd_left _ hz
  simpa using h

lemma norm_dvd_sq {z : GaussianInt} {m : ℕ} (h : z ∣ (m : GaussianInt)) :
    z.norm.natAbs ∣ m^2 := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w.norm.natAbs, ?_⟩
  have he := congrArg (fun t : GaussianInt => t.norm.natAbs) hw
  simpa [sq, Int.natAbs_mul] using he

lemma scalar_split {a b m n : ℕ} (h : m.Coprime n) (ha : a ∣ m^2) (hb : b ∣ n^2)
    (he : a*b = m*n) : a = m := by
  apply Nat.dvd_antisymm
  · apply ((h.pow_left 2).coprime_dvd_left ha).dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_right _ _
  · apply ((h.pow_right 2).coprime_dvd_right hb).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_right _ _

lemma primary_factor {z : GaussianInt} {m n : ℕ} (hz : Primary z) (hc : m.Coprime n)
    (hn : z.norm.natAbs = m*n) :
    ∃ v w : GaussianInt, Primary v ∧ Primary w ∧ v.norm.natAbs = m ∧ w.norm.natAbs = n ∧ z = v*w := by
  have hd : z ∣ (m : GaussianInt)*(n : GaussianInt) := by
    rw [← Nat.cast_mul, ← hn, GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  obtain ⟨v,w,hv,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  simp only [Zsqrtd.norm_mul, Int.natAbs_mul] at hn
  have hvm := scalar_split hc (norm_dvd_sq hv) (norm_dvd_sq hw) hn
  have hwn := scalar_split hc.symm (norm_dvd_sq hw) (norm_dvd_sq hv)
    (by simpa only [mul_comm] using hn)
  have ho := primary_odd_norm hz
  rw [Zsqrtd.norm_mul, Int.mul_emod] at ho
  have hvodd : v.norm % 2 = 1 := by
    by_contra he
    have e : v.norm % 2 = 0 := by omega
    simp [e] at ho
  obtain ⟨t,ht,htv⟩ := exists_primary_associate v hvodd
  have htvn := Zsqrtd.norm_eq_of_associated (by decide : (-1:ℤ) ≤ 0) htv
  obtain ⟨u,hu⟩ := htv
  have he : v*w = t*(u*w) := by rw [← hu, mul_assoc]
  have hwu := (primary_mul_iff ht).mp (he ▸ hz)
  have hun := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) (u:GaussianInt)).mpr u.isUnit
  refine ⟨t, u*w, ht, hwu, by simpa only [htvn] using hvm, ?_, he⟩
  simpa only [Zsqrtd.norm_mul, hun, one_mul] using hwn

lemma primary_factor_unique {v w v' w' : GaussianInt} (hv : Primary v) (hv' : Primary v')
    (hc : Nat.Coprime v.norm.natAbs w.norm.natAbs) (hvm : v.norm.natAbs = v'.norm.natAbs)
    (hwn : w.norm.natAbs = w'.norm.natAbs) (he : v*w = v'*w') : v = v' ∧ w = w' := by
  have h₁ : v ∣ v' := (coprime_of_norms (hwn ▸ hc)).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right v w)
  have h₂ : v' ∣ v := (coprime_of_norms (hvm ▸ hc)).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right v' w')
  have h := primary_associated_eq hv hv' (associated_of_dvd_dvd h₁ h₂)
  subst v'
  have h0 : v ≠ 0 := by intro e; simp [e] at hv; have := primary_odd_norm hv; simp at this
  exact ⟨rfl,mul_left_cancel₀ h0 he⟩

lemma shell_finite (n : ℕ) :
    {z : GaussianInt | Primary z ∧ z.norm.natAbs = n}.Finite := by
  let box := Set.Icc (-((n:ℤ)+1)) ((n:ℤ)+1)
  have hf : box.Finite := Set.finite_Icc _ _
  apply ((hf.prod hf).image (fun ab : ℤ × ℤ => (⟨ab.1, ab.2⟩ : GaussianInt))).subset
  rintro ⟨a,b⟩ ⟨-, hn⟩
  have h := GaussianInt.abs_natCast_norm (⟨a,b⟩ : GaussianInt)
  rw [hn, norm_sq] at h
  change (n:ℤ) = a^2 + b^2 at h
  refine ⟨(a,b), ⟨?_,?_⟩,rfl⟩
  · constructor <;> nlinarith [sq_nonneg (a-1),sq_nonneg (a+1),sq_nonneg b,sq_nonneg a]
  · constructor <;> nlinarith [sq_nonneg (b-1),sq_nonneg (b+1),sq_nonneg b,sq_nonneg a]

noncomputable def shell (n : ℕ) : Finset GaussianInt := (shell_finite n).toFinset

lemma mem_shell {z : GaussianInt} {n : ℕ} : z ∈ shell n ↔ Primary z ∧ z.norm.natAbs = n :=
  (shell_finite n).mem_toFinset

noncomputable def mass (n : ℕ) : GaussianInt := ∑ z ∈ shell n, z

theorem mass_mul {m n : ℕ} (hc : m.Coprime n) : mass (m*n) = mass m * mass n := by
  classical
  unfold mass
  simp only [Finset.sum_mul, Finset.mul_sum]
  symm
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun p _ => p.1*p.2)
  · rintro ⟨v,w⟩ hvw
    obtain ⟨hv,hw⟩ := Finset.mem_product.mp hvw
    obtain ⟨hvp,hvn⟩ := mem_shell.mp hv
    obtain ⟨hwp,hwn⟩ := mem_shell.mp hw
    exact mem_shell.mpr ⟨(primary_mul_iff hvp).mpr hwp, by simp [hvn,hwn,Int.natAbs_mul,mul_comm]⟩
  · rintro ⟨v,w⟩ hvw ⟨v',w'⟩ hvw' he
    simp only [Finset.mem_product,mem_shell] at hvw hvw'
    have h := primary_factor_unique hvw.1.1 hvw'.1.1 (by simpa only [hvw.1.2,hvw.2.2] using hc.symm)
      (hvw.1.2.trans hvw'.1.2.symm) (hvw.2.2.trans hvw'.2.2.symm) he
    exact Prod.ext h.1 h.2
  · intro z hz
    obtain ⟨hP, hn⟩ := mem_shell.mp hz
    obtain ⟨v,w,hv,hw,hvm,hwn,he⟩ := primary_factor hP hc.symm (by simpa only [mul_comm] using hn)
    exact ⟨(v,w),Finset.mem_product.mpr ⟨mem_shell.mpr ⟨hv,hvm⟩,mem_shell.mpr ⟨hw,hwn⟩⟩,he.symm⟩
  · intro p _
    exact mul_comm _ _

theorem mass_real (n : ℕ) : (mass n).im = 0 := by
  have hs : star (mass n) = mass n := by
    unfold mass
    rw [star_sum]
    apply Finset.sum_bij (fun z _ => star z)
    · intro z hz
      obtain ⟨hP,hn⟩ := mem_shell.mp hz
      exact mem_shell.mpr ⟨primary_star hP, by simpa using hn⟩
    · intro _ _ _ _ h
      exact star_injective h
    · intro z hz
      obtain ⟨hP,hn⟩ := mem_shell.mp hz
      exact ⟨star z,mem_shell.mpr ⟨primary_star hP,by simpa using hn⟩,star_star _⟩
    · intro _ _; rfl
  have := congrArg Zsqrtd.im hs
  change -(mass n).im = (mass n).im at this
  omega

theorem coefficient_mul {m n : ℕ} (hc : m.Coprime n) :
    (mass (m*n)).re = (mass m).re * (mass n).re := by simp [mass_mul hc,mass_real]

end TunnellGaussian

namespace TunnellGaussian

open GaussianInt Finset

lemma norm_product (z : GaussianInt) : z * star z = (z.norm.natAbs : GaussianInt) := by
  rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]

lemma unit_of_norm_one {z : GaussianInt} (h : z.norm.natAbs = 1) : IsUnit z := by
  apply (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mp
  have h' := GaussianInt.abs_natCast_norm z
  simpa [h] using h'.symm

lemma norm_prime {z : GaussianInt} {p : ℕ} (hp : p.Prime) (h : z.norm.natAbs = p) : Prime z := by
  apply Irreducible.prime
  constructor
  · intro hu
    have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mpr hu
    simp [hn] at h
    exact hp.ne_one h.symm
  · intro a b hab
    rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul] at h
    rcases hp.eq_one_or_self_of_dvd _ (h ▸ dvd_mul_right _ _) with hh | hh
    · exact Or.inl (unit_of_norm_one hh)
    · exact Or.inr (unit_of_norm_one (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [hh] using h)))

lemma mem_shell_image {r : GaussianInt} {p n : ℕ} (hr : Primary r) (hrn : r.norm.natAbs = p)
    (hp : 0 < p) (z : GaussianInt) :
    z ∈ (shell n).image (r * ·) ↔ z ∈ shell (p*n) ∧ r ∣ z := by
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hw, hwn⟩ := mem_shell.mp hw
    exact ⟨mem_shell.mpr ⟨(primary_mul_iff hr).mpr hw, by simp [Int.natAbs_mul, hrn, hwn]⟩,
      dvd_mul_right _ _⟩
  · rintro ⟨hz, w, rfl⟩
    obtain ⟨hz, hn⟩ := mem_shell.mp hz
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul, hrn] at hn
    exact Finset.mem_image.mpr ⟨w, mem_shell.mpr ⟨(primary_mul_iff hr).mp hz,
      Nat.eq_of_mul_eq_mul_left hp hn⟩, rfl⟩

lemma shell_sum_image (r : GaussianInt) (hr : r ≠ 0) (n : ℕ) :
    ∑ z ∈ (shell n).image (r * ·), z = r * mass n := by
  rw [Finset.sum_image (by intro a _ b _ h; exact mul_left_cancel₀ hr h)]
  exact (Finset.mul_sum ..).symm

lemma norm_dvd_by_prime {p : ℕ} {r z : GaussianInt} (hr : Prime r) (hrp : r ∣ (p : GaussianInt))
    (hz : p ∣ z.norm.natAbs) : r ∣ z ∨ star r ∣ z := by
  have h : r ∣ z * star z := (norm_product z).symm ▸ hrp.trans (Nat.cast_dvd_cast hz)
  rcases hr.dvd_mul.mp h with h | h
  · exact Or.inl h
  · obtain ⟨a, ha⟩ := h
    right
    exact ⟨star a, by simpa [mul_comm] using congrArg star ha⟩

lemma split_recurrence {r : GaussianInt} {p : ℕ} (hp : p.Prime) (hr : r ∈ shell p)
    (hne : r ≠ star r) (hsm : mass p = r + star r) (k : ℕ) :
    mass (p^(k+2)) = mass p * mass (p^(k+1)) - (p : GaussianInt)*mass (p^k) := by
  classical
  obtain ⟨hP,hn⟩ := mem_shell.mp hr
  have hPs := primary_star hP
  have hns : (star r).norm.natAbs = p := by simpa using hn
  have hprime := norm_prime hp hn
  have hsprime := norm_prime hp hns
  have fact : r * star r = (p : GaussianInt) := by rw [norm_product,hn]
  have hno : ¬star r ∣ r := fun h => hne (primary_associated_eq hPs hP
    (hsprime.associated_of_dvd hprime h)).symm
  let B := (shell (p^(k+1))).image (r * ·)
  let C := (shell (p^(k+1))).image (star r * ·)
  have hmB (z : GaussianInt) : z ∈ B ↔ z ∈ shell (p^(k+2)) ∧ r ∣ z := by
    simpa only [B, pow_succ' p (k+1)] using mem_shell_image hP hn hp.pos z (n := p^(k+1))
  have hmC (z : GaussianInt) : z ∈ C ↔ z ∈ shell (p^(k+2)) ∧ star r ∣ z := by
    simpa only [C, pow_succ' p (k+1)] using mem_shell_image hPs hns hp.pos z (n := p^(k+1))
  have hUnion : B ∪ C = shell (p^(k+2)) := by
    ext z
    rw [mem_union,hmB,hmC]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hz
      have hnz := (mem_shell.mp hz).2
      rcases norm_dvd_by_prime hprime (fact ▸ dvd_mul_right r (star r)) (z := z)
          (by rw [hnz]; exact dvd_pow_self p (by omega)) with hv | hv
      · exact Or.inl ⟨hz,hv⟩
      · exact Or.inr ⟨hz,hv⟩
  have hInt : B ∩ C = (shell (p^k)).image ((p : GaussianInt) * ·) := by
    have hpP : Primary (p : GaussianInt) := fact ▸ (primary_mul_iff hP).mpr hPs
    have hpn : (p : GaussianInt).norm.natAbs = p^2 := by simp [sq, Int.natAbs_mul]
    ext z
    rw [mem_inter,hmB,hmC,mem_shell_image hpP hpn (pow_pos hp.pos 2), ← pow_add,
        add_comm 2 k]
    constructor
    · rintro ⟨⟨hz, a, rfl⟩, _, h⟩
      obtain ⟨w, rfl⟩ := (hsprime.dvd_mul.mp h).resolve_left hno
      exact ⟨hz, w, by rw [← fact, mul_assoc]⟩
    · rintro ⟨hz, h⟩
      rw [← fact] at h
      exact ⟨⟨hz,(dvd_mul_right _ _).trans h⟩,hz,(dvd_mul_left _ _).trans h⟩
  have eqn := Finset.sum_union_inter (s₁ := B) (s₂ := C) (f := fun z => z)
  rw [hUnion, hInt, shell_sum_image _ (Nat.cast_ne_zero.mpr hp.ne_zero)] at eqn
  change mass _ + _ = _ + _ at eqn
  dsimp only [B,C] at eqn
  rw [shell_sum_image _ hprime.ne_zero, shell_sum_image _ hsprime.ne_zero] at eqn
  rw [hsm, add_mul]
  exact eq_sub_of_add_eq eqn

lemma inert_recurrence (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (k : ℕ) :
    mass (p^(k+2)) = mass p * mass (p^(k+1)) - (p : GaussianInt)*mass (p^k) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hprime := (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr h3
  have hall (z : GaussianInt) (h : p ∣ z.norm.natAbs) : (p : GaussianInt) ∣ z := by
    rcases norm_dvd_by_prime hprime dvd_rfl h with h' | h'
    · exact h'
    · simpa using h'
  have hP : Primary (-(p : GaussianInt)) := by
    rw [primary_iff]
    change (-(0 : ℤ)) % 2 = 0 ∧ (-(p:ℤ) + -0) % 4 = 1
    omega
  have hN : (-(p : GaussianInt)).norm.natAbs = p^2 := by simp [sq, Int.natAbs_mul]
  have h0 : shell p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨_,hn⟩ := mem_shell.mp hz
    obtain ⟨a,ha⟩ := hall z (hn ▸ dvd_rfl)
    have h : p^2 ∣ p := by
      refine ⟨a.norm.natAbs, ?_⟩
      rw [ha] at hn
      simpa [sq, Int.natAbs_mul] using hn.symm
    have := Nat.le_of_dvd hp.pos h
    nlinarith [hp.two_le]
  have hi : shell (p^(k+2)) = (shell (p^k)).image ((-(p : GaussianInt)) * ·) := by
    ext z
    rw [mem_shell_image hP hN (pow_pos hp.pos 2), ← pow_add, add_comm 2 k]
    refine ⟨fun hz => ⟨hz,?_⟩, And.left⟩
    apply neg_dvd.mpr
    apply hall
    rw [(mem_shell.mp hz).2]
    exact dvd_pow_self p (by omega)
  have hem : mass p = 0 := by simp [mass,h0]
  have hmass : mass (p^(k+2)) = -(p : GaussianInt) * mass (p^k) := by
    unfold mass at *
    rw [hi, shell_sum_image _ (by exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))]
    rfl
  simp [hmass,hem]

lemma shell_split_prime {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ shell p) :
    shell p = {z, star z} := by
  have ⟨hzP,hn⟩ := mem_shell.mp hz
  have hstar : star z ∈ shell p := mem_shell.mpr ⟨primary_star hzP, by simpa using hn⟩
  ext w
  constructor
  · intro hw
    obtain ⟨hwP,hwn⟩ := mem_shell.mp hw
    have hwprim := norm_prime hp hwn
    have hzprim := norm_prime hp hn
    have hstprim := norm_prime hp (mem_shell.mp hstar).2
    have H : w ∣ z * star z := by
      rw [← Zsqrtd.norm_eq_mul_conj, ← GaussianInt.natCast_natAbs_norm, hn, ← hwn,
        GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
      exact dvd_mul_right _ _
    rcases hwprim.dvd_or_dvd H with h | h
    · have := primary_associated_eq hwP hzP (hwprim.associated_of_dvd hzprim h)
      simp [this]
    · have := primary_associated_eq hwP (primary_star hzP)
        (hwprim.associated_of_dvd hstprim h)
      simp [this]
  · simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> assumption

lemma distinct_star_of_prime {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hn : z.norm.natAbs = p) :
    z ≠ star z := by
  intro e
  have h := congrArg Zsqrtd.im e
  change z.im = -z.im at h
  have hi : z.im = 0 := by omega
  rw [norm_sq, hi, zero_pow (by decide : 2 ≠ 0), add_zero, Int.natAbs_pow] at hn
  exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (show (z.re.natAbs ^ 2).Prime by rwa [hn])

theorem mass_prime_power (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (k : ℕ) :
    mass (p^(k+2)) = mass p * mass (p^(k+1)) - (p : GaussianInt)*mass (p^k) := by
  by_cases h3 : p % 4 = 3
  · exact inert_recurrence p hp h3 k
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq h3
  let w : GaussianInt := ⟨a,b⟩
  have hw : w.norm = p := by
    rw [norm_sq]
    change (a : ℤ)^2 + (b : ℤ)^2 = p
    exact_mod_cast hab
  obtain ⟨r, hr, he⟩ := exists_primary_associate w (by
    rw [hw]; exact_mod_cast hp.eq_two_or_odd.resolve_left hodd)
  have hn : r.norm.natAbs = p := by
    rw [Zsqrtd.norm_eq_of_associated (by decide : (-1 : ℤ) ≤ 0) he,hw,Int.natAbs_natCast]
  have hr' := mem_shell.mpr (And.intro hr hn)
  have hne := distinct_star_of_prime hp hn
  apply split_recurrence hp hr' hne _ k
  simp [mass, shell_split_prime hp hr', hne]

theorem coefficient_prime_power (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (k : ℕ) :
    (mass (p^(k+2))).re =
      (mass p).re * (mass (p^(k+1))).re - (p : ℤ) * (mass (p^k)).re := by
  rw [mass_prime_power p hp hodd k]
  simp [mass_real]

end TunnellGaussian

/- The coefficients of the eta product vanish outside the class 1 modulo 4. -/

namespace TunnellInert

open Finset Polynomial

theorem eta_zero_of_mod_four {m : ℕ} (hm : m % 4 ≠ 1) :
    (X * ∏ k ∈ Icc 1 m, ((1 - (X : ℤ[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m = 0 := by
  cases m with
  | zero => simp
  | succ d =>
    let P : ℤ[X] := ∏ k ∈ Icc 1 (d+1), ((1-X^k)^2 * (1-X^(2*k))^2)
    have hP : (expand ℤ 4) P =
        ∏ k ∈ Icc 1 (d+1), ((1-(X : ℤ[X])^(4*k))^2 * (1-X^(8*k))^2) := by
      dsimp only [P]
      simp only [map_prod, map_mul, map_pow, map_sub, map_one, expand_X, ← pow_mul,
        ← Nat.mul_assoc]
    rw [← hP, Polynomial.coeff_X_mul, Polynomial.coeff_expand (by decide : 0 < 4)]
    exact if_neg (by omega)

end TunnellInert

/- No primary Gaussian integer has norm congruent to three modulo four. -/

namespace TunnellSplitMass

open Finset TunnellGaussian

lemma shell_mod_four {n : ℕ} (hn : n % 4 = 3) : shell n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hh := GaussianInt.abs_natCast_norm z
  rw [(mem_shell.mp hz).2, norm_sq] at hh
  have h : ((n : ℕ) : ZMod 4) = 3 := by
    apply ZMod.val_injective 4
    rw [ZMod.val_natCast, hn]
    decide
  have hx := congrArg (fun k : ℤ => (k : ZMod 4)) hh
  push_cast at hx
  rw [h] at hx
  have no_three : ∀ a b : ZMod 4, (3 : ZMod 4) ≠ a^2 + b^2 := by decide
  exact no_three _ _ hx

end TunnellSplitMass

/- Truncated unary theta identities imply the signed two-dimensional lattice expansion. -/

namespace TunnellJacobiFiniteBridge

open Polynomial Finset

def H1 : Prop := ∀ d : ℕ,
  (X : ℤ[X])^(d+1) ∣
    (∏ t ∈ Icc 1 d, (1-X^(8*t)))^3 -
    ∑ k ∈ range (d+1), C ((-1:ℤ)^k * (2*k+1)) * X^(8*(k+1).choose 2)

def H2 : Prop := ∀ d : ℕ,
  (X : ℤ[X])^(d+1) ∣
    (∏ t ∈ Icc 1 d, (1-X^(4*t)))^2 -
    (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), C (j.negOnePow:ℤ) * X^(4*j.natAbs^2)) *
    ∏ t ∈ Icc 1 d, (1-X^(8*t))

lemma exponent_eq (k : ℕ) : 1+8*(k+1).choose 2 = (2*k+1)^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

lemma unary_to_lattice (h₁ : H1) (h₂ : H2) (d : ℕ) :
    (X * ∏ t ∈ Icc 1 d, ((1-(X:ℤ[X])^(4*t))^2 * (1-X^(8*t))^2)).coeff d =
      ∑ k ∈ range (d+1), ∑ j ∈ Icc (-(d:ℤ)) (d:ℤ),
        if (2*k+1)^2 + 4*j.natAbs^2 = d then
            (((k:ℤ)+j).negOnePow : ℤ) * (2*k+1) else 0 := by
  let f (a : ℕ) : ℤ[X] := ∏ t ∈ Icc 1 d, (1-X^(a*t))
  let c (k : ℕ) : ℤ[X] := C ((-1:ℤ)^k*(2*k+1))*X^(8*(k+1).choose 2)
  let g (j : ℤ) : ℤ[X] := C (j.negOnePow:ℤ)*X^(4*j.natAbs^2)
  let S := ∑ k ∈ range (d+1), c k
  let T := ∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), g j
  have hc : X^(d+1) ∣ f 8 ^ 3 - S := h₁ d
  have ht : X^(d+1) ∣ f 4 ^ 2 - T * f 8 := h₂ d
  have hd : X^(d+1) ∣ X*f 4^2*f 8^2 - X*S*T := by
    have h := dvd_add (ht.mul_left (X * f 8 ^2)) (hc.mul_left (X*T))
    convert h using 1
    ring
  have he := X_pow_dvd_iff.1 hd d (by omega)
  rw [coeff_sub,sub_eq_zero] at he
  have hf : (∏ t ∈ Icc 1 d, ((1-(X:ℤ[X])^(4*t))^2 * (1-X^(8*t))^2)) =
      f 4^2 * f 8^2 := by simp only [f, prod_mul_distrib, prod_pow]
  rw [hf, ←mul_assoc, he]
  have hm (k : ℕ) (j : ℤ) : (X*c k*g j).coeff d =
    if (2*k+1)^2+4*j.natAbs^2=d then (((k:ℤ)+j).negOnePow:ℤ)*(2*k+1) else 0 := by
    have hp : X*c k*g j = C (((-1:ℤ)^k*(2*k+1))*(j.negOnePow:ℤ)) *
      X^(1+8*(k+1).choose 2+4*j.natAbs^2) := by
      simp only [c,g,map_mul,pow_add,pow_one]
      ring
    rw [hp,exponent_eq,coeff_C_mul_X_pow]
    simp only [Int.negOnePow_add, Units.val_mul, Int.coe_negOnePow_natCast]
    split_ifs <;> first | contradiction | (exfalso; solve_by_elim [Eq.symm]) | ring
  simp only [S,T,mul_sum,sum_mul,finsetSum_coeff,hm]
  exact Finset.sum_comm

end TunnellJacobiFiniteBridge

/- The signed lattice parametrization of the primary Gaussian integers of a fixed norm. -/

namespace TunnellEtaLattice

open Finset TunnellGaussian

def weight (k : ℕ) (j : ℤ) : ℤ := (Int.negOnePow ((k:ℤ)+j) : ℤ) * (2*(k:ℤ)+1)

def encode (k : ℕ) (j : ℤ) : GaussianInt := ⟨weight k j, 2*j⟩

lemma weight_cases (k : ℕ) (j : ℤ) :
    (weight k j = 2*(k:ℤ)+1 ∧ ((k:ℤ)+j)%2=0) ∨
    (weight k j = -(2*(k:ℤ)+1) ∧ ((k:ℤ)+j)%2=1) := by
  rcases Int.even_or_odd ((k:ℤ)+j) with h|h
  · left; rw [weight, Int.negOnePow_even _ h]; simp only [Units.val_one,one_mul,true_and]
    obtain ⟨v,hv⟩ := h; omega
  · right; rw [weight, Int.negOnePow_odd _ h]; simp only [Units.val_one,one_mul,Units.val_neg,neg_mul,true_and]
    obtain ⟨v,hv⟩ := h; omega

lemma primary_encode (k : ℕ) (j : ℤ) : Primary (encode k j) := by
  rw [primary_iff]
  change (2*j)%2=0 ∧ (weight k j+2*j)%4=1
  rcases weight_cases k j with ⟨h,he⟩|⟨h,he⟩ <;> omega

lemma norm_encode (k : ℕ) (j : ℤ) :
    (encode k j).norm = (2*(k:ℤ)+1)^2 + 4*j^2 := by
  rw [norm_sq]
  change (weight k j)^2+(2*j)^2 = _
  rcases weight_cases k j with ⟨h,-⟩|⟨h,-⟩ <;> rw [h] <;> ring

lemma abs_encode (k : ℕ) (j : ℤ) : (encode k j).re.natAbs = 2*k+1 := by
  change (weight k j).natAbs = _
  have hc : 2*(k:ℤ)+1 = ((2*k+1:ℕ):ℤ) := by push_cast; ring
  rcases weight_cases k j with ⟨h,-⟩|⟨h,-⟩ <;> rw [h,hc] <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

lemma encode_injective {k l : ℕ} {j h : ℤ} (e : encode k j = encode l h) : k=l ∧ j=h := by
  have a := congrArg (fun z : GaussianInt => z.re.natAbs) e
  simp only [abs_encode] at a
  have b := congrArg Zsqrtd.im e
  change 2*j=2*h at b
  omega

lemma encode_surjective {z : GaussianInt} (hz : Primary z) :
    ∃ k : ℕ, ∃ j : ℤ, encode k j = z := by
  obtain ⟨hi,hr⟩ := (primary_iff _).mp hz
  let k := z.re.natAbs/2
  let j := z.im/2
  have hj : 2*j = z.im := by dsimp [j]; omega
  have habs : z.re = (z.re.natAbs : ℤ) ∨ z.re = -(z.re.natAbs : ℤ) := Int.natAbs_eq z.re
  have hk : z.re.natAbs = 2*k+1 := by dsimp [k]; omega
  refine ⟨k,j, ?_⟩
  have hp := (primary_iff _).mp (primary_encode k j)
  change _ ∧ (weight k j + 2*j)%4=1 at hp
  ext
  · change weight k j = z.re
    rcases weight_cases k j with ⟨he,-⟩|⟨he,-⟩ <;> omega
  · exact hj

def indices (n : ℕ) : Finset (ℕ × ℤ) :=
  ((range (n+1)) ×ˢ (Icc (-(n:ℤ)) (n:ℤ))).filter (fun kj =>
    (2*(kj.1:ℤ)+1)^2+4*kj.2^2 = n)

lemma indices_iff (n k : ℕ) (j : ℤ) :
    (k,j) ∈ indices n ↔ (2*(k:ℤ)+1)^2+4*j^2 = n := by
  simp only [indices,mem_filter,mem_product,mem_range,mem_Icc]
  refine ⟨And.right, fun h => ⟨⟨?_,?_,?_⟩,h⟩⟩
  · have hk : (k:ℤ) ≤ n := by nlinarith [sq_nonneg (k:ℤ),sq_nonneg j]
    omega
  · nlinarith [sq_nonneg (2*(k:ℤ)+1),sq_nonneg (2*j+1)]
  · nlinarith [sq_nonneg (2*(k:ℤ)+1),sq_nonneg (2*j-1)]

theorem mass_eq_lattice (n : ℕ) :
    (mass n).re = ∑ kj ∈ indices n, weight kj.1 kj.2 := by
  let re : GaussianInt →+ ℤ := { toFun := Zsqrtd.re, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change re (∑ z ∈ shell n, z) = _
  rw [map_sum]
  symm
  apply sum_bij (fun kj _ => encode kj.1 kj.2)
  · rintro ⟨k,j⟩ h
    have hn := (indices_iff _ _ _).mp h
    exact mem_shell.mpr ⟨primary_encode k j, by simp [norm_encode,hn]⟩
  · rintro ⟨k,j⟩ _ ⟨l,h⟩ _ e
    exact Prod.ext (encode_injective e).1 (encode_injective e).2
  · intro z h
    obtain ⟨hz,hn⟩ := mem_shell.mp h
    obtain ⟨k,j,e⟩ := encode_surjective hz
    have h := GaussianInt.abs_natCast_norm z
    rw [hn, ← e, norm_encode] at h
    exact ⟨(k,j),(indices_iff _ _ _).mpr h.symm,e⟩
  · intro _ _; rfl

end TunnellEtaLattice

/- Finite Gaussian binomials and their stabilized coefficients. -/

namespace TunnellQBin

open Polynomial Finset

variable {R : Type*} [CommRing R]

def choose (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose q n (k+1) + q^(n-k)*choose q n k

def fac (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))

lemma choose_zero (q : R) (n : ℕ) : choose q n 0 = 1 := by cases n <;> rfl

lemma choose_above (q : R) {n k : ℕ} (h : n < k) : choose q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | rfl | omega
  | succ n ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [choose, ih (by omega), ih (by omega), mul_zero, add_zero]

lemma choose_self (q : R) (n : ℕ) : choose q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, choose_above _ (by omega), Nat.sub_self, pow_zero, one_mul, ih, zero_add]

lemma fac_succ (q : R) (n : ℕ) : fac q (n+1) = fac q n * (1-q^(n+1)) := prod_range_succ ..

theorem factorial_formula (q : R) (n k : ℕ) (hk : k ≤ n) :
    choose q n k * fac q k * fac q (n-k) = fac q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k=0 := Nat.eq_zero_of_le_zero hk
    simp [choose,fac]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [choose_zero,fac]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    by_cases h : l=n
    · subst l; simp [choose_self,fac]
    have hl : l+1 ≤ n := by omega
    have ha := ih (l+1) hl
    have hb := ih l (by omega)
    have step : n - l = n - (l+1) + 1 := by omega
    have ep : n-l + (l+1) = n+1 := by omega
    rw [choose, Nat.succ_sub_succ_eq_sub]
    calc
      _ = (choose q n (l+1)*fac q (l+1)*fac q (n-(l+1))) * (1-q^(n-l)) +
          q^(n-l) * (choose q n l*fac q l*fac q (n-l)) * (1-q^(l+1)) := by
          have hfac : fac q (n-l) = fac q (n-(l+1))*(1-q^(n-l)) := by
            simpa only [← step] using fac_succ q (n-(l+1))
          rw [hfac,fac_succ q l]
          ring
      _ = _ := by rw [ha,hb,fac_succ,← ep,pow_add]; ring

noncomputable def product (q : R) (n : ℕ) : R[X] :=
  ∏ i ∈ range n, (1 + C (q^i) * X)

lemma product_coeff (q : R) (n k : ℕ) :
    (product q n).coeff k = q^(k.choose 2)*choose q n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [product,choose,Polynomial.coeff_one]
  | succ n ih =>
    have e : product q (n+1) = product q n + C (q^n)*(product q n*X) := by
      rw [product,prod_range_succ]
      change product q n*(1+C (q^n)*X) = _
      ring
    rw [e,coeff_add,coeff_C_mul]
    cases k with
    | zero => simp [choose_zero,ih]
    | succ k =>
      rw [Polynomial.coeff_mul_X,ih,ih,choose]
      by_cases h : k ≤ n
      · have htri : (k+1).choose 2 = k.choose 2 + k := by rw [Nat.choose_succ_succ]; simp [add_comm]
        have hexp : n + k.choose 2 = (k+1).choose 2 + (n-k) := by omega
        rw [mul_add]
        congr 1
        rw [← mul_assoc,← pow_add,hexp,pow_add,mul_assoc]
      · rw [choose_above _ (by omega : n < k)]
        simp

theorem expansion (q : R) (n : ℕ) :
    (∏ j ∈ range n, (1 + C (q^j)*X)) =
      ∑ k ∈ range (n+1), C (q^(k.choose 2)*choose q n k) * X^k := by
  ext k
  change (product q n).coeff k = _
  rw [product_coeff, finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases hk : k < n+1
  · simp [hk]
  · simp [hk, choose_above q (show n < k by omega)]

lemma fac_unit (q : R) (hq : IsNilpotent q) (n : ℕ) : IsUnit (fac q n) := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [fac_succ]
    exact ih.mul ((hq.pow_of_pos (by omega : n+1 ≠ 0)).isUnit_one_sub)

lemma fac_stable (q : R) {d : ℕ} (hq : q^(d+1) = 0) {n : ℕ} (hn : d ≤ n) :
    fac q n = fac q d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,fac_succ,show d+k+1 = d+1+k by omega,pow_add,hq,zero_mul,
      sub_zero,mul_one,ih (by omega)]

theorem choose_stable (q : R) {d : ℕ} (hq : q^(d+1) = 0) (n k : ℕ)
    (hk : k ≤ n) (hd : d ≤ k) (ht : d ≤ n-k) : choose q n k * fac q d = 1 := by
  apply (fac_unit q ⟨_,hq⟩ d).mul_left_injective
  have h := factorial_formula q n k hk
  rw [fac_stable q hq hd,fac_stable q hq ht,fac_stable q hq (hd.trans hk)] at h
  simpa only [one_mul] using h

theorem map_choose {S : Type*} [CommRing S] (f : R →+* S) (q : R) (n k : ℕ) :
    f (choose q n k) = choose (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih => cases k <;> simp [choose,ih]

theorem expansion_eval (q t : R) (n : ℕ) :
    (∏ j ∈ range n, (1 + q^j*t)) =
      ∑ k ∈ range (n+1), (q^(k.choose 2)*choose q n k)*t^k := by
  have h := congrArg (Polynomial.evalRingHom t) (expansion q n)
  simpa only [map_prod,map_sum,map_add,map_one,map_mul,map_pow,coe_evalRingHom,eval_C,eval_X] using h

end TunnellQBin

/- A finite balanced specialization of the Gaussian binomial theorem. -/

namespace TunnellBalanced

open Finset
variable {K : Type*} [Field K]

private lemma normalizer (t : K) (N : ℕ) :
    ∏ i ∈ range N, (-t^(2*i+1)) = (-1 : K)^N * t^(N^2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, show (n+1)^2 = n^2 + (2*n+1) by ring, pow_add, pow_succ (-1 : K)]
    ring

private lemma product_side (t : K) (ht : t ≠ 0) (N : ℕ) :
    ((-1 : K)^N * t^(N^2)) *
        (∏ j ∈ range (2*N), (1+(t^2)^j * (-t^(1-2*(N:ℤ))))) =
      ∏ i ∈ range N, (1-t^(2*i+1))^2 := by
  let F (j : ℕ) := 1 - t^(2*(j:ℤ)+1-2*(N:ℤ))
  have he (j : ℕ) : 1+(t^2)^j*(-t^(1-2*(N:ℤ))) = F j := by
    dsimp [F]
    rw [← pow_mul, ← zpow_natCast t (2*j), mul_neg, ← zpow_add₀ ht, ← sub_eq_add_neg]
    congr 2
    push_cast
    ring
  have hs : (∏ j ∈ range (2*N), F j) =
      (∏ j ∈ range N, F (N-1-j)) * ∏ j ∈ range N, F (N+j) := by
    rw [Finset.prod_range_reflect, ←prod_range_add, two_mul]
  simp only [he]
  rw [hs, ←normalizer, ←mul_assoc, ←prod_mul_distrib, ←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hneg : (2*((N-1-i:ℕ):ℤ)+1-2*(N:ℤ)) = -((2*i+1:ℕ):ℤ) := by omega
  have hpos : (2*((N+i:ℕ):ℤ)+1-2*(N:ℤ)) = ((2*i+1:ℕ):ℤ) := by omega
  dsimp only [F]
  rw [hneg, hpos, zpow_neg, zpow_natCast]
  field_simp
  ring

private lemma triangular (k : ℕ) : 2*k.choose 2 + k = k^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private lemma power_side (t : K) (ht : t ≠ 0) (N k : ℕ) :
    t^(N^2) * (t^2)^k.choose 2 * (t^(1-2*(N:ℤ)))^k
      = t^(((k:ℤ)-(N:ℤ)).natAbs^2) := by
  rw [← pow_mul, ← zpow_natCast t (N^2), ← zpow_natCast t (2*k.choose 2),
      ← zpow_natCast (t^(1-2*(N:ℤ))) k, ← zpow_mul, ← zpow_add₀ ht, ← zpow_add₀ ht,
      ← zpow_natCast t (((k:ℤ)-(N:ℤ)).natAbs^2)]
  congr 1
  push_cast
  rw [sq_abs]
  have h : (2:ℤ)*(k.choose 2:ℕ) + (k:ℤ) = (k:ℤ)^2 := by exact_mod_cast triangular k
  linarith only [h]

private theorem balanced_field (t : K) (ht : t ≠ 0) (N : ℕ) :
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) *
        t ^ (((k:ℤ)-(N:ℤ)).natAbs ^ 2) * TunnellQBin.choose (t^2) (2*N) k := by
  rw [←product_side t ht N, TunnellQBin.expansion_eval, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hs : ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) =
      (-1:K)^k * (-1:K)^N := by
    rw [Int.negOnePow_sub, Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast,
      Int.cast_negOnePow_natCast]
  rw [hs, ← power_side t ht, neg_eq_neg_one_mul (t^(1-2*(N:ℤ))), mul_pow]
  ring

open Polynomial in
theorem balanced {R : Type*} [CommRing R] (t : R) (N : ℕ) :
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : R) *
        t ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * TunnellQBin.choose (t^2) (2*N) k := by
  let x : ℤ[X] := X
  let f := algebraMap ℤ[X] (FractionRing ℤ[X])
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hx : f x ≠ 0 := by
    rw [← map_zero f]
    exact fun h ↦ Polynomial.X_ne_zero (hf h)
  have hpoly : (∏ i ∈ range N, (1-x^(2*i+1))^2) =
      ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : ℤ[X]) *
        x ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * TunnellQBin.choose (x^2) (2*N) k := by
    apply hf
    simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
      TunnellQBin.map_choose] using balanced_field (f x) hx N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have hxt : g x = t := by simp [g,x]
  simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
    TunnellQBin.map_choose,hxt] using congrArg g hpoly

end TunnellBalanced

/- Finite Jacobi cubic identity by differentiating the Gaussian binomial theorem. -/

namespace TunnellCubicFinite

open Finset Polynomial TunnellQBin
open LaurentPolynomial hiding C

abbrev L := LaurentPolynomial ℤ
noncomputable abbrev q : L := T 1

lemma fac_ne (n : ℕ) : fac q n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj he
  have e : (1 : ℤ[X]) = X^(j+1) := by
    apply Polynomial.toLaurent_injective
    simpa only [map_one,map_pow,toLaurent_X,q] using sub_eq_zero.mp he
  have c := congrArg (fun p : ℤ[X] => p.coeff 0) e
  simp at c

lemma choose_symm (m k : ℕ) (hk : k ≤ m) :
    choose q m k = choose q m (m-k) := by
  have a := factorial_formula q m k hk
  have b := factorial_formula q m (m-k) (by omega)
  rw [Nat.sub_sub_self hk, mul_right_comm] at b
  exact mul_right_cancel₀ (fac_ne k) (mul_right_cancel₀ (fac_ne (m-k)) (a.trans b.symm))

lemma derivative_monom {S : Type*} [CommRing S] (t a : S) (k : ℕ) :
    t * (derivative (C a * X^k)).eval t = (k:S)*a*t^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_C_mul, derivative_X_pow_succ]
    simp only [eval_mul,eval_C,eval_pow,eval_X,pow_succ,Nat.cast_succ]
    ring

lemma weighted_expansion (n : ℕ) (t : L) :
    t * ((∏ j ∈ range n, (1 + C (q^j)*X)).derivative.eval t) =
      ∑ k ∈ range (n+1), (k:L)*(q^(k.choose 2)*choose q n k)*t^k := by
  rw [expansion, map_sum, eval_finsetSum, mul_sum]
  exact sum_congr rfl fun k _ => derivative_monom _ _ _

lemma reflected_fac (n : ℕ) :
    ∏ i ∈ range n, (1 - (T (-((i:ℤ)+1)) : L)) =
      (-1)^n * T (-((n+1).choose 2 : ℤ)) * fac q n := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [prod_range_succ, ih, fac_succ, pow_succ]
    have hp : (1 - (T (-((n:ℤ)+1)) : L)) =
      -T (-((n:ℤ)+1))*(1-q^(n+1)) := by
      simp only [q,T_pow,mul_one,Nat.cast_add,Nat.cast_one,mul_sub,neg_mul,← T_add,neg_add_cancel,T_zero]
      ring
    rw [hp]
    have he : ((n+1+1).choose 2 : ℤ) = ((n+1).choose 2 : ℤ) + (n+1:ℕ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
      ring
    have ht : (T (-((n+1+1).choose 2:ℤ)) : L) =
        T (-((n+1).choose 2:ℤ)) * T (-((n:ℤ)+1)) := by
      rw [← T_add,he,Nat.cast_add,Nat.cast_one]
      congr 1
      ring
    rw [ht]
    ring

lemma weighted_root (n : ℕ) :
    let t : L := -T (-(n:ℤ))
    t * ((∏ j ∈ range (2*n+1), (1 + C (q^j)*X)).derivative.eval t) =
      (-1)^(n+1) * T (-((n+1).choose 2 : ℤ)) * fac q n ^ 2 := by
  dsimp only
  let t : L := -T (-(n:ℤ))
  let f (j : ℕ) : L[X] := 1+C (q^j)*X
  change t*((∏ j ∈ range (2*n+1), f j).derivative.eval t) = _
  have ev (j : ℕ) : (f j).eval t = 1-T ((j:ℤ)-n) := by
    simp only [f,t,q,eval_add,eval_one,eval_mul,eval_C,eval_X,T_pow,mul_one,mul_neg,← T_add,sub_eq_add_neg]
  have ht : t*q^n = -1 := by
    simp only [t,q,T_pow,mul_one,neg_mul,← T_add,neg_add_cancel,T_zero]
  have center : (f n).eval t = 0 := by simp [ev]
  have dc : (f n).derivative.eval t = q^n := by simp [f]
  have left : ∏ j ∈ range n, (f j).eval t =
      (-1)^n*T (-((n+1).choose 2 : ℤ))*fac q n := by
    have hr := prod_range_reflect (fun j => (f j).eval t) n
    rw [← hr]
    convert reflected_fac n using 1
    apply prod_congr rfl
    intro i hi
    rw [ev]
    congr 2
    have := mem_range.mp hi
    omega
  have right : ∏ j ∈ range n, (f (n+1+j)).eval t = fac q n := by
    apply prod_congr rfl
    intro j _
    rw [ev]
    simp [q,T_pow]
    congr 1
    omega
  rw [show 2*n+1=n+1+n by omega, prod_range_add,prod_range_succ,derivative_mul,derivative_mul]
  simp only [eval_add,eval_mul,eval_prod,center,mul_zero,zero_mul,zero_add,add_zero,dc,left,right]
  calc _ = (t*q^n)*((-1)^n*T (-((n+1).choose 2 : ℤ)) * fac q n ^ 2) := by ring
       _ = _ := by rw [ht,pow_succ]; ring

lemma double_choose (m : ℕ) : 2*(m.choose 2 : ℤ) = (m:ℤ)*(m-1:ℤ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    nlinarith

noncomputable def weight (n r : ℕ) : L :=
  (-1)^(n+1)*T ((n+1).choose 2 : ℤ) *
    ((r:L)*(q^(r.choose 2)*choose q (2*n+1) r)*(-T (-(n:ℤ)))^r)

lemma weight_clean (n r : ℕ) : weight n r =
    (-1)^(n+1+r)*T (((n+1).choose 2 : ℤ) + (r.choose 2:ℤ) - (n:ℤ)*r) *
      (r:L) * choose q (2*n+1) r := by
  simp only [weight,q,neg_pow (T (-(n:ℤ)) : L),T_pow,mul_one,pow_add,sub_eq_add_neg,T_add,
    mul_neg, mul_comm (r:ℤ) (n:ℤ)]
  ring

lemma weight_pair (n k : ℕ) (hk : k ≤ n) :
    weight n (n-k) + weight n (n+1+k) =
      (-1)^k*(2*k+1:L)*q^((k+1).choose 2)*choose q (2*n+1) (n+1+k) := by
  have hc := choose_symm (2*n+1) (n-k) (by omega)
  rw [show 2*n+1-(n-k)=n+1+k by omega] at hc
  have hsub : ((n-k:ℕ):ℤ) = (n:ℤ)-k := Nat.cast_sub hk
  have eL : ((n+1).choose 2:ℤ) + ((n-k).choose 2:ℤ) - n*(n-k:ℕ) = ((k+1).choose 2:ℤ) := by
    have a := double_choose (n+1)
    have b := double_choose (n-k)
    have c := double_choose (k+1)
    rw [hsub] at b ⊢
    push_cast at a c
    nlinarith
  have eR : ((n+1).choose 2:ℤ) + ((n+1+k).choose 2:ℤ) - n*(n+1+k:ℕ) = ((k+1).choose 2:ℤ) := by
    have a := double_choose (n+1)
    have b := double_choose (n+1+k)
    have c := double_choose (k+1)
    push_cast at a b c ⊢
    nlinarith
  have sign (a b : ℕ) : (-1:L)^(a+a+b) = (-1)^b := by
    rw [← two_mul, pow_add,pow_mul]
    norm_num
  rw [weight_clean,weight_clean,eL,eR, hc,
    show n+1+(n-k)=(n-k)+(n-k)+(k+1) by omega, sign,
    show n+1+(n+1+k)=(n+1)+(n+1)+k by omega,sign,pow_succ]
  rw [show (q^((k+1).choose 2):L)=T ((k+1).choose 2:ℤ) by simp only [q,T_pow,mul_one]]
  rw [Nat.cast_sub hk]
  push_cast
  ring

theorem cubic_laurent (n : ℕ) : fac q n ^ 2 =
    ∑ k ∈ range (n+1), (-1)^k * (2*k+1:L) * q^((k+1).choose 2) *
      choose q (2*n+1) (n+1+k) := by
  have h := (weighted_root n).symm.trans (weighted_expansion (2*n+1) (-T (-(n:ℤ))))
  have h' := congrArg (fun u:L => (-1)^(n+1)*T ((n+1).choose 2:ℤ) * u) h
  rw [mul_sum] at h'
  change _ = ∑ r ∈ range (2*n+1+1), weight n r at h'
  have hunit (a:ℕ) (b:ℤ) : ((-1)^a * T b:L) * ((-1)^a * T (-b)*fac q n^2) = fac q n^2 := by
    calc _ = (-1)^(a+a) * (T b*T (-b)) * fac q n^2 := by rw [pow_add]; ring
         _ = _ := by rw [← two_mul,pow_mul,← T_add,add_neg_cancel,T_zero]; norm_num
  rw [hunit,show 2*n+1+1=(n+1)+(n+1) by omega,sum_range_add] at h'
  rw [h',← sum_range_reflect (weight n) (n+1), ←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  simpa only [Nat.add_sub_cancel] using weight_pair n k (by omega)

end TunnellCubicFinite

/- Specialize the finite Jacobi identity from the universal Laurent polynomial. -/

namespace TunnellCubicFinite

open Polynomial Finset TunnellQBin

theorem cubic {R : Type*} [CommRing R] (q : R) (N : ℕ) :
    fac q N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:R) *
      q^((k+1).choose 2) * TunnellQBin.choose q (2*N+1) (N+1+k) := by
  have hp : fac (X : ℤ[X]) N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:ℤ[X]) *
      X^((k+1).choose 2) * TunnellQBin.choose (X : ℤ[X]) (2*N+1) (N+1+k) := by
    apply Polynomial.toLaurent_injective
    simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
      map_neg, map_ofNat, map_natCast, map_choose, toLaurent_X] using cubic_laurent N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hx : g X = q := by simp [g]
  simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
    map_neg, map_ofNat, map_natCast, map_choose, hx] using congrArg g hp

end TunnellCubicFinite

/- Truncate the centered finite Jacobi identities at arbitrary degree. -/

namespace TunnellTruncated

open TunnellQBin Polynomial Finset

variable {R : Type*} [CommRing R]

lemma triangle_ge (k : ℕ) : k ≤ (k+1).choose 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ,Nat.choose_one_right]; omega

theorem cubic_stabilized (q : R) (d N : ℕ) (hN : 2*d ≤ N) (hq : q^(d+1)=0)
    (h : fac q N ^ 2 = ∑ k ∈ range (N+1),
      ((-1:R)^k * (2*(k:R)+1)) * q^((k+1).choose 2) * choose q (2*N+1) (N+1+k)) :
    fac q d ^ 3 = ∑ k ∈ range (d+1), ((-1:R)^k * (2*(k:R)+1)) * q^((k+1).choose 2) := by
  let f (k : ℕ) := ((-1:R)^k*(2*(k:R)+1))*q^((k+1).choose 2)
  change _ = ∑ k ∈ range (d+1), f k
  change fac q N ^ 2 = ∑ k ∈ range (N+1), f k * choose q (2*N+1) (N+1+k) at h
  have htail (k : ℕ) (hk : d < k) : f k = 0 := by
    have hpow := pow_eq_zero_of_le (show d+1 ≤ (k+1).choose 2 by have := triangle_ge k; omega) hq
    simp [f,hpow]
  have hs : ∑ k ∈ range (N+1), (f k * choose q (2*N+1) (N+1+k))*fac q d =
      ∑ k ∈ range (d+1), (f k * choose q (2*N+1) (N+1+k))*fac q d := by
    symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range,not_lt] at hk
    rw [htail k (by omega),zero_mul,zero_mul]
  rw [fac_stable q hq (n:=N) (by omega)] at h
  calc
    _ = (fac q d)^2 * fac q d := by ring
    _ = _ := by
      rw [h,sum_mul,hs]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      rw [mul_assoc,choose_stable q hq _ _ (by omega) (by omega) (by omega),mul_one]

lemma map_fac {S : Type*} [CommRing S] (f : R →+* S) (q : R) (n : ℕ) :
    f (fac q n) = fac (f q) n := by simp [fac]

lemma poly_fac (s n : ℕ) :
    fac ((X : ℤ[X])^s) n = ∏ t ∈ Icc 1 n, (1-X^(s*t)) := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [fac_succ,ih,prod_Icc_succ_top (by omega : 1 ≤ n+1),← pow_mul]

noncomputable def trunc (d : ℕ) := AdjoinRoot.mk ((X : ℤ[X])^(d+1))

lemma nilpotent_trunc (d : ℕ) : (trunc d X)^(d+1)=0 := by
  rw [← map_pow]
  exact AdjoinRoot.mk_self

lemma trunc_pow (d s : ℕ) (hs : s ≠ 0) : (trunc d (X^s))^(d+1)=0 := by
  rw [map_pow,← pow_mul,mul_comm,pow_mul,nilpotent_trunc,zero_pow hs]

theorem cubic_congruence
    (hc : ∀ N : ℕ, let q := (X:ℤ[X])^8
      fac q N ^ 2 = ∑ k ∈ range (N+1),
        ((-1:ℤ[X])^k * (2*(k:ℤ[X])+1)) * q^((k+1).choose 2) * choose q (2*N+1) (N+1+k)) :
    TunnellJacobiFiniteBridge.H1 := by
  intro d
  let t := trunc d
  let q := (X:ℤ[X])^8
  apply (AdjoinRoot.mk_eq_mk).mp
  change t _ = t _
  have he := congrArg t (hc (2*d))
  change t (fac q (2*d)^2) = t (∑ k ∈ range (2*d+1),
    ((-1:ℤ[X])^k * (2*(k:ℤ[X])+1)) * q^((k+1).choose 2)*choose q (2*(2*d)+1) (2*d+1+k)) at he
  simp only [map_pow,map_fac,map_sum,map_mul,map_add,map_neg,map_one,map_ofNat,map_natCast,map_choose] at he
  have hh := cubic_stabilized (t q) d (2*d) (by omega) (trunc_pow d 8 (by decide)) he
  rw [← poly_fac]
  simp only [map_pow,map_fac,map_sum,map_mul]
  apply hh.trans
  apply sum_congr rfl
  intro k _
  have hcst (a : ℤ) : t (C a) = (a : _) := by
    rw [show C a = (a : ℤ[X]) by simp, map_intCast]
  simp only [hcst]
  push_cast
  dsimp only [q]
  rw [map_pow,← pow_mul]

lemma fac_even_odd (t : R) (N : ℕ) :
    fac t (2*N) = fac (t^2) N * (∏ i ∈ range N, (1-t^(2*i+1))) := by
  induction N with
  | zero => simp [fac]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,fac_succ,fac_succ,ih,fac_succ,prod_range_succ,
      ← pow_mul,show 2*(n+1) = 2*n+1+1 by omega]
    ring

lemma centered_sum (N : ℕ) (f : ℤ → R) :
    ∑ k ∈ range (2*N+1), f ((k:ℤ)-(N:ℤ)) = ∑ j ∈ Icc (-(N:ℤ)) (N:ℤ), f j := by
  apply sum_bij (fun (k : ℕ) _ => (k:ℤ)-(N:ℤ))
  · intro k hk
    simp only [mem_range] at hk
    rw [mem_Icc]; omega
  · intro k _ l _ he; omega
  · intro j hj
    rw [mem_Icc] at hj
    refine ⟨(j+N).toNat,mem_range.mpr (by omega),by omega⟩
  · intro _ _; rfl

theorem theta_stabilized (t : R) (d N : ℕ) (hN : 2*d ≤ N) (ht : t^(d+1)=0)
    (h : (∏ i ∈ range N, (1-t^(2*i+1))^2) = ∑ k ∈ range (2*N+1),
      (((((k:ℤ)-(N:ℤ)).negOnePow : ℤ) : R) * t^(((k:ℤ)-(N:ℤ)).natAbs^2)) *
        choose (t^2) (2*N) k) :
    fac t d ^ 2 = (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ),
      ((j.negOnePow : ℤ) : R) * t^(j.natAbs^2)) * fac (t^2) d := by
  let f (j : ℤ) := ((j.negOnePow : ℤ) : R) * t^(j.natAbs^2)
  change fac t d ^ 2 = (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), f j) * fac (t^2) d
  have hq : (t^2)^(d+1)=0 := by rw [← pow_mul,mul_comm,pow_mul,ht,zero_pow (by decide : 2≠0)]
  have htail (j : ℤ) (hj : ¬ j ∈ Icc (-(d:ℤ)) (d:ℤ)) : f j = 0 := by
    have habs := Int.natAbs_eq j
    simp only [mem_Icc,not_and_or,not_le] at hj
    have hjd : d+1 ≤ j.natAbs := by omega
    have hd : d+1 ≤ j.natAbs^2 := by nlinarith [Nat.le_mul_self j.natAbs]
    simp [f,pow_eq_zero_of_le hd ht]
  have hside : fac t d ^ 2 = (∏ i ∈ range N, (1-t^(2*i+1))^2) * fac (t^2) d ^ 2 := by
    have hfac := fac_even_odd t N
    rw [fac_stable t ht (n:=2*N) (by omega),fac_stable (t^2) hq (n:=N) (by omega)] at hfac
    rw [hfac,prod_pow]; ring
  rw [hside,h,pow_two (fac (t^2) d),← mul_assoc]
  congr 1
  rw [sum_mul]
  calc
    _ = ∑ k ∈ range (2*N+1), f ((k:ℤ)-(N:ℤ)) := by
      apply sum_congr rfl
      intro k hk
      change f ((k:ℤ)-N) * _ * _ = _
      by_cases hj : ((k:ℤ)-N) ∈ Icc (-(d:ℤ)) (d:ℤ)
      · rw [mem_Icc] at hj
        rw [mul_assoc,choose_stable (t^2) hq _ _ (by omega) (by omega) (by omega),mul_one]
      · rw [htail _ hj,zero_mul,zero_mul]
    _ = _ := by
      rw [centered_sum]
      symm
      apply sum_subset (fun j hj => ?_) (fun j _ hj => htail j hj)
      simp only [mem_Icc] at hj ⊢
      omega

theorem theta_congruence
    (hc : ∀ (d N : ℕ), let t := trunc d (X^4)
      (∏ i ∈ range N, (1-t^(2*i+1))^2) = ∑ k ∈ range (2*N+1),
        (((((k:ℤ)-(N:ℤ)).negOnePow : ℤ) : _) * t^(((k:ℤ)-(N:ℤ)).natAbs^2)) *
          choose (t^2) (2*N) k) : TunnellJacobiFiniteBridge.H2 := by
  intro d
  apply (AdjoinRoot.mk_eq_mk).mp
  change trunc d _ = trunc d _
  have he := theta_stabilized (trunc d (X^4)) d (2*d) (by omega) (trunc_pow d 4 (by decide)) (hc d (2*d))
  rw [← poly_fac,← poly_fac]
  have hh : trunc d (X^8) = (trunc d (X^4))^2 := by rw [← map_pow,← pow_mul]
  simp only [map_pow,map_mul,map_sum,map_fac] at he ⊢
  rw [he]
  congr 1
  · apply sum_congr rfl
    intro j _
    have hC : trunc d (C (j.negOnePow : ℤ)) = ((j.negOnePow:ℤ) : _) := by
      rw [show C (j.negOnePow:ℤ) = ((j.negOnePow:ℤ):ℤ[X]) by simp, map_intCast]
    rw [hC,← pow_mul]
  · rw [← pow_mul]

end TunnellTruncated

/- The arithmetic of the base congruent-number cusp form. -/

namespace TunnellArithmetic

open Polynomial Finset TunnellGaussian TunnellEtaLattice

theorem eta_eq_mass (h₁ : TunnellJacobiFiniteBridge.H1) (h₂ : TunnellJacobiFiniteBridge.H2) (n : ℕ) :
    (X * ∏ i ∈ Icc 1 n, ((1-(X:ℤ[X])^(4*i))^2*(1-X^(8*i))^2)).coeff n = (mass n).re := by
  rw [TunnellJacobiFiniteBridge.unary_to_lattice h₁ h₂, mass_eq_lattice]
  unfold indices
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  have hsq : ((j.natAbs : ℤ)^2) = j^2 := by
    rcases Int.natAbs_eq j with h|h <;> nlinarith [congrArg (fun x : ℤ => x^2) h]
  have hiff : (2*k+1)^2+4*j.natAbs^2 = n ↔ (2*(k:ℤ)+1)^2+4*j^2 = n := by
    rw [← hsq]
    exact_mod_cast Iff.rfl
  simp only [hiff,weight]

end TunnellArithmetic

/- The absolutely convergent Gaussian lattice expansion of the twisted L-series. -/

namespace TunnellCMLSeries

open Finset TunnellGaussian

noncomputable def gaussianTerm (s : ℝ) (z : GaussianInt) : ℂ :=
  (z:ℂ) / (((z.norm.natAbs:ℝ)^s : ℝ):ℂ)

lemma norm_sq_real (z : GaussianInt) : (z.norm.natAbs:ℝ) = ‖(z:ℂ)‖^2 := by
  have h := congrArg Complex.re (GaussianInt.intCast_complex_norm z)
  simp only [Complex.intCast_re,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at h
  rw [GaussianInt.natCast_natAbs_norm]
  exact h

lemma norm_term (s : ℝ) (hs : 3/2 < s) (z : GaussianInt) :
    ‖gaussianTerm s z‖ = ‖(z:ℂ)‖^(-(2*s-1)) := by
  rw [gaussianTerm,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _),norm_sq_real]
  by_cases h : z=0
  · subst z; simp [Real.zero_rpow (by linarith : 1-2*s≠0)]
  have hz := norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr h)
  rw [← Real.rpow_natCast,← Real.rpow_mul hz.le,
    show -(2*s-1) = 1-(2:ℝ)*s by ring,Real.rpow_sub hz,Real.rpow_one]
  rfl

lemma summable_gaussianTerm (s : ℝ) (hs : 3/2 < s) : Summable (gaussianTerm s) := by
  let coords (z : GaussianInt) : Fin 2 → ℤ := ![z.re,z.im]
  have hi : Function.Injective coords := by
    intro z w h
    exact Zsqrtd.ext (congrFun h 0) (congrFun h 1)
  have h := (EisensteinSeries.summable_one_div_norm_rpow (show 2 < 2*s-1 by linarith)).comp_injective hi
  apply Summable.of_norm
  apply h.of_nonneg_of_le (fun z => norm_nonneg _)
  intro z
  rw [norm_term s hs]
  change _ ≤ ‖coords z‖^(-(2*s-1))
  have hc0 : coords 0 = 0 := by funext i; fin_cases i <;> rfl
  by_cases hz : z=0
  · subst z; rw [hc0]; simp
  have hpos : 0 < ‖coords z‖ := by
    apply norm_pos_iff.mpr
    exact fun he => hz (hi (he.trans hc0.symm))
  apply Real.rpow_le_rpow_of_nonpos hpos _ (by linarith)
  rw [EisensteinSeries.norm_eq_max_natAbs, Nat.cast_max,max_le_iff]
  constructor
  · have h := Complex.abs_re_le_norm (z:ℂ)
    simpa only [coords,Matrix.cons_val_zero,Nat.cast_max,← GaussianInt.intCast_re,
      Nat.cast_natAbs,Int.cast_abs] using h
  · have h := Complex.abs_im_le_norm (z:ℂ)
    simpa only [coords,Matrix.cons_val_one,Matrix.cons_val_zero,Nat.cast_max,← GaussianInt.intCast_im,
      Nat.cast_natAbs,Int.cast_abs] using h

noncomputable def twistSign (n m : ℕ) : ℤ := if Odd m then jacobiSym n m else 0

lemma norm_twist_le (n m : ℕ) : ‖((twistSign n m : ℤ):ℂ)‖ ≤ 1 := by
  unfold twistSign
  split
  · rcases jacobiSym.trichotomy (n:ℤ) m with h|h|h <;> simp [h]
  · simp

noncomputable def term (n : ℕ) (s : ℝ) (z : GaussianInt) : ℂ :=
  by classical exact if Primary z then (twistSign n z.norm.natAbs : ℂ) * gaussianTerm s z else 0

theorem summable_lattice (n : ℕ) (s : ℝ) (hs : 3/2<s) : Summable (term n s) := by
  classical
  apply Summable.of_norm
  apply (summable_gaussianTerm s hs).norm.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  unfold term
  split
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_twist_le _ _)
  · simp

noncomputable def shellEquiv : (Σ n : ℕ, ↥(shell n)) ≃ {z : GaussianInt // Primary z} where
  toFun x := ⟨x.2.val,(mem_shell.mp x.2.property).1⟩
  invFun z := ⟨z.val.norm.natAbs, z.val, mem_shell.mpr ⟨z.property,rfl⟩⟩
  left_inv := by rintro ⟨n,z,hz⟩; obtain rfl := (mem_shell.mp hz).2; rfl
  right_inv := by intro z; rfl

noncomputable def latticeValue (n : ℕ) (s : ℝ) : ℂ :=
  ∑' z : {z : GaussianInt // Primary z},
    (twistSign n z.val.norm.natAbs : ℂ) * gaussianTerm s z.val

theorem shell_expansion (n : ℕ) (s : ℝ) (hs : 3/2<s) :
    HasSum (fun m : ℕ => (twistSign n m : ℂ) * ((mass m).re : ℂ) / ((m:ℂ)^(s:ℂ)))
      (latticeValue n s) := by
  classical
  let f (z : {z : GaussianInt // Primary z}) : ℂ :=
    (twistSign n z.val.norm.natAbs : ℂ) * gaussianTerm s z.val
  have hf : Summable f := by
    simpa only [Function.comp_def,f,term,Subtype.property,if_true] using (summable_lattice n s hs).subtype Primary
  have hsum : HasSum (fun c => f (shellEquiv c)) (latticeValue n s) :=
    shellEquiv.hasSum_iff.mpr hf.hasSum
  apply hsum.sigma
  intro m
  convert hasSum_fintype (fun v : ↥(shell m) => f (shellEquiv ⟨m,v⟩)) using 1
  have cst (v : ↥(shell m)) : f (shellEquiv ⟨m,v⟩) =
      (twistSign n m : ℂ) * ((v.val : GaussianInt) : ℂ) / (m:ℂ)^(s:ℂ) := by
    change _ * (_ / _) = _
    dsimp [f,shellEquiv,gaussianTerm]
    rw [(mem_shell.mp v.property).2,Complex.ofReal_cpow (Nat.cast_nonneg m)]
    push_cast
    ring
  simp only [cst,← Finset.sum_div,← Finset.mul_sum]
  have hc := (map_sum GaussianInt.toComplex (fun z => z) (shell m))
  change (↑(mass m) : ℂ) = ∑ z ∈ shell m, (z : ℂ) at hc
  have hre : (↑(mass m) : ℂ) = ((mass m).re : ℂ) := by simp [GaussianInt.toComplex_def,mass_real]
  rw [← hre,hc,← Finset.sum_attach (shell m) (fun z => (z : ℂ))]
  rfl

end TunnellCMLSeries

/- Euler product of the Gaussian Hecke L-series for the congruent-number twists. -/

namespace TunnellCMLSeries

open TunnellGaussian OMA.R_CongruentNumber_Tunnell_odd_R3 Finset

lemma mass_one : mass 1 = 1 := by
  have e : shell 1 = {1} := by
    ext z
    rw [mem_shell,mem_singleton]
    constructor
    · rintro ⟨hz,hn⟩
      exact primary_unit_eq_one hz (Zsqrtd.norm_eq_one_iff.mp hn)
    · rintro rfl
      exact ⟨(primary_iff _).mpr (by decide),by simp⟩
  simp [mass,e]

lemma twistSign_one (n : ℕ) : twistSign n 1 = 1 := by simp [twistSign]

lemma twistSign_mul (n a b : ℕ) : twistSign n (a*b) = twistSign n a * twistSign n b := by
  by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [twistSign, Nat.odd_mul, ha, hb]
  exact jacobiSym.mul_right' _ (fun e => by simp [e] at ha) (fun e => by simp [e] at hb)

lemma twistSign_pow (n a k : ℕ) : twistSign n (a^k) = twistSign n a ^ k := by
  induction k with
  | zero => simp [twistSign_one]
  | succ k ih => rw [pow_succ,twistSign_mul,ih,pow_succ]

lemma twistSign_prime (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val ≠ 2) :
    twistSign n p.val = quadraticChar (ZMod p.val) (n : ZMod p.val) := by
  have ho : Odd p.val := Nat.odd_iff.mpr (p.property.eq_two_or_odd.resolve_left hp)
  dsimp only [twistSign]
  rw [if_pos ho, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
  simp

noncomputable def gaussCoeff (n m : ℕ) : ℂ := (twistSign n m:ℂ) * ((mass m).re : ℂ)

lemma gaussCoeff_rec (n : ℕ) (p : Nat.Primes) (hp : ¬ p.val ∣ 2*n) (k : ℕ) :
    gaussCoeff n (p.val^(k+2)) = gaussCoeff n p.val * gaussCoeff n (p.val^(k+1)) -
      (p.val : ℂ)*gaussCoeff n (p.val^k) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have hp2 : p.val ≠ 2 := fun h => hp (h ▸ dvd_mul_right _ _)
  have hpn : ¬ p.val ∣ n := fun h => hp (dvd_mul_of_dvd_right h 2)
  have hs : ((twistSign n p.val : ℤ):ℂ)^2 = 1 := by
    rw [twistSign_prime n p hp2]; exact_mod_cast quadraticChar_sq_one ((ZMod.natCast_eq_zero_iff n p.val).not.mpr hpn)
  simp only [gaussCoeff,twistSign_pow,Int.cast_pow,coefficient_prime_power p.val p.property hp2 k,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  linear_combination -((twistSign n p.val:ℂ)^k*p.val*((mass (p.val^k)).re:ℂ))*hs

end TunnellCMLSeries
end

section
/- The weight-one Eisenstein kernel with the integer Euler factor applied before summation. -/

namespace TunnellCMRegularized

open Complex Filter Set
open scoped Topology

noncomputable def kernel (s w : ℂ) := w * exp (-2*s*(Real.log ‖w‖ : ℂ))

lemma kernel_mul (s w u : ℂ) : kernel s (w*u) = kernel s w * kernel s u := by
  by_cases hw : w=0
  · simp [hw,kernel]
  by_cases hu : u=0
  · simp [hu,kernel]
  rw [kernel,kernel,kernel,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hu),
    ofReal_add,mul_add,exp_add]
  ring

lemma norm_kernel (s w : ℂ) (hw : w≠0) : ‖kernel s w‖ = ‖w‖^(1-2*s.re) := by
  have hp := norm_pos_iff.mpr hw
  rw [kernel,norm_mul,norm_exp,Real.rpow_def_of_pos hp]
  nth_rw 1 [← Real.exp_log hp]
  rw [← Real.exp_add]
  congr 1
  simp [Complex.mul_re]
  ring

lemma kernel_differentiable (w : ℂ) : Differentiable ℂ (kernel · w) := by
  unfold kernel
  fun_prop

lemma norm_log_error {u : ℂ} (hu : ‖u‖ ≤ 1/2) :
    |Real.log ‖1+u‖-u.re| ≤ ‖u‖^2 := by
  have hi : (1-‖u‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
    linarith
  calc
    _ ≤ ‖log (1+u)-u‖ := by simpa only [sub_re, log_re] using abs_re_le_norm (log (1+u)-u)
    _ ≤ ‖u‖^2 * (1-‖u‖)⁻¹ / 2 := norm_log_one_add_sub_self_le (by linarith)
    _ ≤ ‖u‖^2 * 2 / 2 := by gcongr
    _ = _ := by ring

noncomputable def linearPart (s u : ℂ) := u - 2*s*(u.re : ℂ)

lemma local_error {s u : ℂ} {R : ℝ} (hs : ‖s‖ ≤ R) (hu : ‖u‖ ≤ 1/2)
    (hsmall : 3*R*‖u‖ ≤ 1) :
    ‖kernel s (1+u) - 1 - linearPart s u‖ ≤ (9*R^2+8*R)*‖u‖^2 := by
  have hR := (norm_nonneg s).trans hs
  have hu0 := norm_nonneg u
  let A : ℂ := -2*s*(Real.log ‖1+u‖ : ℂ)
  let B : ℂ := -2*s*(u.re : ℂ)
  have ha : ‖A‖ ≤ 3*R*‖u‖ := by
    have hl : |Real.log ‖1+u‖| ≤ 3/2*‖u‖ :=
      by simpa only [log_re] using (abs_re_le_norm (log (1+u))).trans (norm_log_one_add_half_le_self hu)
    dsimp [A]
    simp only [norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ 2*R*(3/2*‖u‖) := by gcongr
      _ = _ := by ring
  have hAB : ‖A-B‖ ≤ 2*R*‖u‖^2 := by
    dsimp [A,B]
    rw [← mul_sub, ← ofReal_sub]
    simp only [norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
    gcongr
    exact norm_log_error hu
  have e : kernel s (1+u) - 1 - linearPart s u =
      (exp A-1-A) + (A-B) + u*(exp A-1) := by
    unfold kernel linearPart
    dsimp [A,B]
    ring
  rw [e]
  calc
    _ ≤ (‖exp A-1-A‖+‖A-B‖) + ‖u‖*‖exp A-1‖ := by
      rw [← norm_mul]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ((3*R*‖u‖)^2+2*R*‖u‖^2) + ‖u‖*(2*(3*R*‖u‖)) := by
      gcongr
      · exact (norm_exp_sub_one_sub_id_le (ha.trans hsmall)).trans (pow_le_pow_left₀ (norm_nonneg _) ha 2)
      · exact (norm_exp_sub_one_le (ha.trans hsmall)).trans (by gcongr)
    _ = _ := by ring

noncomputable def difference (a : ℕ) (z w s : ℂ) :=
  (a:ℂ)^2 * (kernel s (w+z)-kernel s w) -
    (a:ℂ) * (kernel s (w+(a:ℂ)*z)-kernel s w)

lemma linear_nat (a : ℕ) (s u : ℂ) :
    linearPart s ((a:ℂ)*u) = (a:ℂ)*linearPart s u := by
  simp [linearPart, Complex.mul_re]
  ring

lemma difference_bound {s z w : ℂ} (hw : w≠0) {R : ℝ} (hs : ‖s‖ ≤ R) (a : ℕ)
    (hu : ‖z/w‖ ≤ 1/2) (hv : ‖(a:ℂ)*(z/w)‖ ≤ 1/2)
    (hsu : 3*R*‖z/w‖ ≤ 1) (hsv : 3*R*‖(a:ℂ)*(z/w)‖ ≤ 1) :
    ‖difference a z w s‖ ≤ (((a:ℝ)^2+(a:ℝ)^3)*(9*R^2+8*R)*‖z‖^2) *
      ‖w‖^(-1-2*s.re) := by
  let u := z/w
  let err (v : ℂ) := kernel s (1+v) - 1 - linearPart s v
  have e : difference a z w s = kernel s w * ((a:ℂ)^2*err u-(a:ℂ)*err ((a:ℂ)*u)) := by
    have e₁ : w+z = w*(1+u) := by dsimp [u]; field_simp
    have e₂ : w+(a:ℂ)*z = w*(1+(a:ℂ)*u) := by dsimp [u]; field_simp
    unfold difference
    rw [e₁,e₂,kernel_mul,kernel_mul]
    dsimp [err]
    rw [linear_nat]
    ring
  have h₁ := local_error hs hu hsu
  have h₂ := local_error hs hv hsv
  rw [e,norm_mul,norm_kernel _ _ hw]
  calc
    _ ≤ ‖w‖^(1-2*s.re) * ((a:ℝ)^2 * ((9*R^2+8*R)*‖u‖^2) +
        (a:ℝ) * ((9*R^2+8*R)*‖(a:ℂ)*u‖^2)) := by
      gcongr
      apply (norm_sub_le _ _).trans
      simp only [norm_mul,norm_pow,Complex.norm_natCast]
      gcongr
      simpa only [norm_mul,Complex.norm_natCast] using h₂
    _ = _ := by
      have hp := norm_pos_iff.mpr hw
      have he : (-1-2*s.re)=(1-2*s.re)-2 := by ring
      simp only [u,norm_div,norm_mul,Complex.norm_natCast]
      rw [he,Real.rpow_sub hp (1-2*s.re) 2,Real.rpow_ofNat]
      ring

def domain : Set ℂ := {s | 3/4 < s.re}

lemma domain_open : IsOpen domain := isOpen_lt continuous_const continuous_re

theorem regularized_summable (L : PeriodPair) (a : ℕ) (z : ℂ) :
    SummableLocallyUniformlyOn (fun (w : L.lattice) => difference a z w) domain := by
  apply SummableLocallyUniformlyOn.of_locally_bounded_eventually domain_open
  intro K hK hc
  obtain ⟨R₀,hR₀⟩ := hc.exists_bound_of_continuousOn (continuous_id (X := ℂ)).continuousOn
  let R := max R₀ 1
  have hR : 0 ≤ R := le_trans (by norm_num : (0:ℝ)≤1) (le_max_right _ _)
  let C := ((a:ℝ)^2+(a:ℝ)^3)*(9*R^2+8*R)*‖z‖^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨fun w => C*‖(w:ℂ)‖^(-5/2:ℝ),
    (ZLattice.summable_norm_rpow L.lattice _ (by simp; norm_num)).mul_left _, ?_⟩
  have htop : Tendsto (fun w : L.lattice => ‖(w:ℂ)‖) cofinite atTop :=
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding L.isClosed_lattice.isClosedEmbedding_subtypeVal
  have ht : Tendsto (fun w : L.lattice => ‖z/(w:ℂ)‖) cofinite (𝓝 0) := by
    simp only [norm_div]
    exact tendsto_const_nhds.div_atTop htop
  have ht' : Tendsto (fun w : L.lattice => ‖(a:ℂ)*(z/(w:ℂ))‖) cofinite (𝓝 0) := by
    simpa only [norm_mul,mul_zero] using ht.const_mul ‖(a:ℂ)‖
  have hu := ht.eventually_le_const (by norm_num : (0:ℝ)<1/2)
  have hv := ht'.eventually_le_const (by norm_num : (0:ℝ)<1/2)
  have hsu : ∀ᶠ w : L.lattice in cofinite, 3*R*‖z/(w:ℂ)‖ ≤ 1 :=
    ((ht.const_mul (3*R)).eventually_le_const (by simp))
  have hsv : ∀ᶠ w : L.lattice in cofinite, 3*R*‖(a:ℂ)*(z/(w:ℂ))‖ ≤ 1 :=
    ((ht'.const_mul (3*R)).eventually_le_const (by simp))
  filter_upwards [hu,hv,hsu,hsv,htop.eventually_ge_atTop 1] with w h1 h2 h3 h4 hw
  intro s hs
  have hsR : ‖s‖ ≤ R := (hR₀ s hs).trans (le_max_left _ _)
  apply (difference_bound (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hw)) hsR a h1 h2 h3 h4).trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact Real.rpow_le_rpow_of_exponent_le hw (by have := hK hs; change 3/4 < s.re at this; linarith)

noncomputable def regularized (L : PeriodPair) (a : ℕ) (z s : ℂ) :=
  ∑' w : L.lattice, difference a z w s

theorem regularized_holomorphic (L : PeriodPair) (a : ℕ) (z : ℂ) :
    DifferentiableOn ℂ (regularized L a z) domain := by
  apply (regularized_summable L a z).differentiableOn domain_open
  intro w s _
  unfold difference kernel
  fun_prop

open scoped ComplexConjugate

lemma kernel_one (w : ℂ) : kernel 1 w = conj (w⁻¹) := by
  by_cases hw : w = 0
  · simp [hw,kernel]
  have hp := norm_pos_iff.mpr hw
  have e : (-2:ℂ)*1*(Real.log ‖w‖ : ℂ) = (↑(-2*Real.log ‖w‖ : ℝ):ℂ) := by push_cast; ring
  rw [kernel,e,← Complex.ofReal_exp,show (-2:ℝ)*Real.log ‖w‖ = -(Real.log ‖w‖ * 2) by ring,
    Real.exp_neg,Real.exp_mul,Real.exp_log hp,Real.rpow_ofNat,← normSq_eq_norm_sq,Complex.inv_def]
  simp

lemma shifted_summable (L : PeriodPair) (z s : ℂ) (hs : 3/2<s.re) :
    Summable (fun w : L.lattice => kernel s (w+z)) := by
  have he : 1-2*s.re < -2 := by linarith
  apply Summable.of_norm
  apply (ZLattice.summable_norm_sub_rpow L.lattice (1-2*s.re) (by simpa using he) (-z)).congr
  intro w
  simp only [sub_neg_eq_add]
  by_cases h : (w:ℂ)+z=0
  · rw [h]
    simp [kernel,Real.zero_rpow (show 1-2*s.re≠0 by linarith)]
  · exact (norm_kernel _ _ h).symm

lemma unshifted_zero (L : PeriodPair) (s : ℂ) : ∑' w : L.lattice, kernel s w = 0 := by
  have h := (Equiv.neg L.lattice).tsum_eq (fun w : L.lattice => kernel s w)
  simp only [Equiv.neg_apply,Submodule.coe_neg] at h
  have hneg (w : ℂ) : kernel s (-w) = -(kernel s w) := by simp [kernel]
  simp only [hneg,tsum_neg] at h
  linear_combination -h/2

lemma shifted_period (L : PeriodPair) (z s : ℂ) (l : L.lattice) :
    (∑' w : L.lattice, kernel s (w+(z+l))) = ∑' w : L.lattice, kernel s (w+z) := by
  convert (Equiv.addRight l).tsum_eq (fun w : L.lattice => kernel s (w+z)) using 2 with w
  congr 1
  simp [add_left_comm,add_comm,add_assoc]

theorem regularized_large (L : PeriodPair) (a : ℕ) (z s : ℂ) (hs : 3/2<s.re)
    (hz : ((a:ℂ)-1)*z ∈ L.lattice) :
    regularized L a z s = ((a:ℂ)^2-(a:ℂ)) * ∑' w : L.lattice, kernel s (w+z) := by
  let l : L.lattice := ⟨((a:ℂ)-1)*z,hz⟩
  have he : (a:ℂ)*z=z+l := by dsimp [l]; ring
  have h₀ : Summable fun w : L.lattice => kernel s w := by
    simpa using shifted_summable L 0 s hs
  have h := (((shifted_summable L z s hs).hasSum.sub h₀.hasSum).mul_left ((a:ℂ)^2)).sub
    (((shifted_summable L ((a:ℂ)*z) s hs).hasSum.sub h₀.hasSum).mul_left (a:ℂ))
  rw [show regularized L a z s = _ from h.tsum_eq,unshifted_zero,he,shifted_period]
  ring

end TunnellCMRegularized
end

section
/- The negative quadratic twist and the coefficients of the trivial class-character theta series. -/

namespace TunnellRankin
open Finset TunnellCMLSeries TunnellGaussian

def negWeight (d m : ℕ) : ℤ := if Odd m then jacobiSym (-((d:ℕ):ℤ)) m else 0

lemma negWeight_one (d : ℕ) : negWeight d 1=1 := by simp [negWeight]

lemma negWeight_mul (d a b : ℕ) : negWeight d (a*b)=negWeight d a*negWeight d b := by
  by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [negWeight,Nat.odd_mul,ha,hb]
  exact jacobiSym.mul_right' _ (fun h => by simp [h] at ha) (fun h => by simp [h] at hb)

lemma negWeight_pow (d a k : ℕ) : negWeight d (a^k)=(negWeight d a)^k := by
  induction k with
  | zero => simp [negWeight_one]
  | succ k ih => rw [pow_succ,negWeight_mul,ih,pow_succ]

lemma norm_weight (d m : ℕ) : ‖(negWeight d m:ℂ)‖≤1 := by
  unfold negWeight
  split
  · rcases jacobiSym.trichotomy (-((d:ℕ):ℤ)) m with h|h|h <;> rw [h] <;> norm_num
  · simp

lemma twist_by_negative (d m : ℕ) : gaussCoeff d m=(negWeight d m:ℂ)*gaussCoeff 1 m := by
  by_cases hm : Odd m
  · by_cases h : m%4=1
    · simp only [gaussCoeff,twistSign,negWeight,if_pos hm,Nat.cast_one,jacobiSym.one_left,
        Int.cast_one,one_mul]
      rw [show (-((d:ℕ):ℤ))=(-1)*((d:ℕ):ℤ) by ring,jacobiSym.mul_left,jacobiSym.at_neg_one hm,
        ZMod.χ₄_nat_one_mod_four h,one_mul]
    · have h3 : m%4=3 := by have := Nat.odd_iff.mp hm; omega
      simp [gaussCoeff,mass,TunnellSplitMass.shell_mod_four h3]
  · simp [gaussCoeff,twistSign,negWeight,hm]

def chi (d : ℕ) : ArithmeticFunction ℤ := ⟨negWeight d,by simp [negWeight]⟩

lemma chi_mult (d : ℕ) : (chi d).IsMultiplicative :=
  ⟨negWeight_one d,fun _ => negWeight_mul d _ _⟩

def idealCoeff (d m : ℕ) : ℤ := ∑ e∈m.divisors,negWeight d e

lemma idealCoeff_mul (d : ℕ) {a b : ℕ} (h : a.Coprime b) :
    idealCoeff d (a*b)=idealCoeff d a*idealCoeff d b := by
  let z := (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
  have he (m : ℕ) : (chi d*z) m = idealCoeff d m := by
    rw [show z=(ArithmeticFunction.zeta : ArithmeticFunction ℤ) by rfl,ArithmeticFunction.coe_mul_zeta_apply]
    rfl
  rw [←he,←he,←he]
  exact ((chi_mult d).mul ArithmeticFunction.isMultiplicative_zeta.natCast).map_mul_of_coprime h

lemma idealCoeff_one (d : ℕ) : idealCoeff d 1=1 := by simp [idealCoeff,negWeight_one]

lemma idealCoeff_prime_pow (d p k : ℕ) (hp : p.Prime) :
    idealCoeff d (p^k)=∑ j∈range (k+1),(negWeight d p)^j := by
  rw [idealCoeff,Nat.sum_divisors_prime_pow hp]
  simp_rw [negWeight_pow]

lemma norm_idealCoeff (d m : ℕ) : ‖(idealCoeff d m:ℂ)‖≤(m:ℝ) := by
  rw [idealCoeff,Int.cast_sum]
  calc
    _ ≤ ∑ e∈m.divisors,‖(negWeight d e:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _e∈m.divisors,(1:ℝ) := sum_le_sum (fun e _ => norm_weight d e)
    _ = m.divisors.card := by simp
    _ ≤ m := by
      exact_mod_cast (show m.divisors.card ≤ m by
        have h : m.divisors ⊆ Icc 1 m := by
          intro e he
          obtain ⟨hdiv,hm⟩ := Nat.mem_divisors.mp he
          exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hm),
            Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdiv⟩
        simpa using card_le_card h)

end TunnellRankin
end

section
/- Local Rankin–Selberg convolution for an unramified degree-two sequence and a binary ideal-count theta series. -/

namespace TunnellRankin
open Finset

lemma hecke_pair {R : Type*} [CommRing R] {b : ℕ → R} {a p : R} (h0 : b 0=1)
    (h1 : b 1=a) (hr : ∀ k, b (k+2)=a*b (k+1)-p*b k) (i j : ℕ) :
    b (i+1)*b (j+1) - p*b i*b j = b (i+j+2) := by
  induction i using Nat.twoStepInduction with
  | zero => simpa [h0,h1] using (hr j).symm
  | one =>
    rw [hr 0,h0,h1,show 1+j+2=(j+1)+2 by omega,hr (j+1),hr j]
    ring
  | more k h₁ h₂ =>
    rw [show k+2+1=(k+1)+2 by omega,hr (k+1),hr k,
      show k+2+j+2=(k+j+2)+2 by omega,hr (k+j+2)]
    rw [show k+j+2+1=k+1+j+2 by omega,←h₂,←h₁,show k+1+1=k+2 by omega,hr k]
    ring

def eulerConvolution {R : Type*} [CommRing R] (b : ℕ→R) (u : R) (k : ℕ) : R :=
  ∑ j∈range (k+1), u^j*b j*b (k-j)

lemma local_convolution {R : Type*} [CommRing R] {b : ℕ → R} {a p : R} (h0 : b 0=1)
    (h1 : b 1=a) (hr : ∀ k, b (k+2)=a*b (k+1)-p*b k) (u : R) (k : ℕ) :
    eulerConvolution b u (k+2) - p*u*eulerConvolution b u k =
      b (k+2)*∑ j∈range (k+3),u^j := by
  have shift (j : ℕ) (hj : j < k+1) :
      u^(j+1)*b (j+1)*b (k+2-(j+1)) - p*u*(u^j*b j*b (k-j)) = b (k+2)*u^(j+1) := by
    have hx := hecke_pair h0 h1 hr j (k-j)
    rw [show j+(k-j)+2=k+2 by omega] at hx
    rw [show k+2-(j+1)=k-j+1 by omega,pow_succ]
    linear_combination (u^j*u)*hx
  unfold eulerConvolution
  rw [sum_range_succ, sum_range_succ' (f:=fun j => u^j*b j*b (k+2-j)) (n:=k+1)]
  rw [sum_range_succ (f:=fun j => u^j) (n:=k+2), sum_range_succ' (f:=fun j => u^j) (n:=k+1)]
  simp only [pow_zero,h0,mul_one,one_mul,Nat.sub_zero,Nat.sub_self]
  rw [mul_sum]
  have hs := sum_congr (s₁:=range (k+1)) (s₂:=range (k+1)) rfl (fun j hj => shift j (mem_range.mp hj))
  rw [sum_sub_distrib] at hs
  rw [mul_add,mul_add,mul_sum]
  linear_combination hs

end TunnellRankin
end

section
/- The analytic Euler factor of the Rankin convolution, including all ramification signs. -/

namespace TunnellRankin
open Finset

theorem rankin_local_hasSum {b : ℕ→ℂ} {a p : ℂ} (h0 : b 0=1) (h1 : b 1=a)
    (hr : ∀ k, b (k+2)=a*b (k+1)-p*b k) (u T : ℂ) {F G : ℂ}
    (hf : HasSum (fun k : ℕ => b k*T^k) F) (hg : HasSum (fun k : ℕ => b k*(u*T)^k) G) :
    HasSum (fun k : ℕ => b k*(∑ j∈range (k+1),u^j)*T^k) ((1-p*u*T^2)*F*G) := by
  let H (k : ℕ) := eulerConvolution b u k*T^k
  let U (k : ℕ) := if 2≤k then H (k-2) else 0
  have hH : HasSum H (G*F) := by
    have h := hasSum_sum_range_mul_of_summable_norm hg.summable.norm hf.summable.norm
    rw [hg.tsum_eq,hf.tsum_eq] at h
    apply h.congr_fun
    intro k
    simp only [H,eulerConvolution,sum_mul]
    apply sum_congr rfl
    intro j hj
    have hj' : j+(k-j)=k := by have := mem_range.mp hj; omega
    rw [mul_pow,show T^k=T^j*T^(k-j) by rw [←pow_add,hj']]
    ring
  have hU : HasSum U (G*F) := by
    apply (hasSum_nat_add_iff' 2).mp
    simpa [U,sum_range_succ] using hH
  have hsub := hH.sub (hU.mul_left (p*u*T^2))
  rw [show G*F-(p*u*T^2)*(G*F)=(1-p*u*T^2)*F*G by ring] at hsub
  apply hsub.congr_fun
  intro k
  rcases k with _|(_|k)
  · simp [H,U,eulerConvolution,h0]
  · norm_num [H,U,eulerConvolution,h0,sum_range_succ] <;> ring_nf <;> tauto
  · change b (k+2)*(∑ j∈range (k+3),u^j)*T^(k+2) = H (k+2)-p*u*T^2*U (k+2)
    simp only [H,U,show 2≤k+2 by omega,if_true,show k+2-2=k by omega]
    rw [pow_add]
    linear_combination -(T^k*T^2)*local_convolution h0 h1 hr u k

end TunnellRankin
end

section
/- The complete Rankin–Selberg Euler product for the base congruent-number form
and the trivial quadratic ideal-class character of discriminant −4d. -/

namespace TunnellRankin
open Finset TunnellGaussian TunnellCMLSeries
open OMA.R_CongruentNumber_Tunnell_odd_R3

noncomputable def dir (f : ℕ→ℂ) (s : ℝ) (m : ℕ) : ℂ := f m/(m:ℂ)^(s:ℂ)
noncomputable def twistA (n : ℕ) := gaussCoeff n
noncomputable def rankinA (d m : ℕ) : ℂ := twistA 1 m*(idealCoeff d m:ℂ)
noncomputable def localSum (f : ℕ→ℂ) (s : ℝ) (p : Nat.Primes) : ℂ := ∑' k : ℕ, dir f s (p.val^k)

lemma twistA_one (n : ℕ) : twistA n 1=1 := by simp [twistA,gaussCoeff,mass_one,twistSign_one]
lemma twistA_mul (n : ℕ) {a b : ℕ} (h : a.Coprime b) : twistA n (a*b)=twistA n a*twistA n b := by
  simp only [twistA,gaussCoeff,twistSign_mul,coefficient_mul h,Int.cast_mul]
  ring

lemma euler {f : ℕ→ℂ} {s : ℝ} (hs : 0<s) (h1 : f 1=1)
    (hm : ∀ {a b : ℕ}, a.Coprime b → f (a*b)=f a*f b) (hf : Summable (dir f s)) :
    HasProd (localSum f s) (∑' k,dir f s k) := by
  apply EulerProduct.eulerProduct_hasProd
  · simp [dir,h1]
  · intro a b hc
    simp [dir,hm hc,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,div_mul_div_comm]
  · exact hf.norm
  · simp [dir,Complex.zero_cpow (by exact_mod_cast hs.ne' : (s:ℂ)≠0)]

lemma summable_rankin (d : ℕ) (s : ℝ) (hs : 5/2<s) : Summable (dir (rankinA d) s) := by
  have hf := (shell_expansion 1 (s-1) (by linarith)).summable.norm
  apply Summable.of_norm
  apply hf.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro m
  by_cases h : m=0
  · subst m
    rw [show dir (rankinA d) s 0=0 by simp [dir,Complex.zero_cpow (by exact_mod_cast (by linarith : s≠0) : (s:ℂ)≠0)],norm_zero]
    exact norm_nonneg _
  · have hp : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h
    change ‖twistA 1 m*(idealCoeff d m:ℂ)/(m:ℂ)^(s:ℂ)‖≤ ‖twistA 1 m/(m:ℂ)^((s-1:ℝ):ℂ)‖
    simp only [norm_div,norm_mul,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h),Complex.ofReal_re,
      Real.rpow_sub hp,Real.rpow_one]
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_idealCoeff d m) (norm_nonneg _)) (Real.rpow_nonneg hp.le _)

lemma local_hasSum {f : ℕ→ℂ} {s : ℝ} (hf : Summable (dir f s)) (p : Nat.Primes) :
    HasSum (fun k : ℕ => f (p.val^k)*((p.val:ℂ)^(-(s:ℂ)))^k) (localSum f s p) := by
  have h : Summable (fun k : ℕ => dir f s (p.val^k)) :=
    hf.comp_injective (Nat.pow_right_injective p.property.one_lt)
  apply h.hasSum.congr_fun
  intro k
  exact (weight_prime_power p s k _).symm

private lemma single_at_zero {f : ℕ→ℂ} (h0 : f 0=1) (h : ∀ k, k≠0 → f k=0) : HasSum f 1 :=
  h0 ▸ hasSum_single 0 h

lemma local_rankin (d : ℕ) (s : ℝ) (hs : 5/2<s) (p : Nat.Primes) :
    localSum (rankinA d) s p =
      (1-(p.val:ℂ)*(negWeight d p.val:ℂ)*((p.val:ℂ)^(-(s:ℂ)))^2) *
        localSum (twistA 1) s p * localSum (twistA d) s p := by
  let T := (p.val:ℂ)^(-(s:ℂ))
  let u : ℂ := negWeight d p.val
  let b (k : ℕ) := twistA 1 (p.val^k)
  have hf := local_hasSum (f:=twistA 1) (s:=s) (shell_expansion 1 s (by linarith)).summable p
  have hg := local_hasSum (f:=twistA d) (s:=s) (shell_expansion d s (by linarith)).summable p
  have hz := local_hasSum (summable_rankin d s hs) p
  have hg' : HasSum (fun k => b k*(u*T)^k) (localSum (twistA d) s p) := by
    apply hg.congr_fun
    intro k
    simp only [b,twistA,twist_by_negative d,negWeight_pow,Int.cast_pow,mul_pow,u,T]
    ring
  have hr : HasSum (fun k => b k*(∑ j∈range (k+1),u^j)*T^k) (localSum (rankinA d) s p) := by
    apply hz.congr_fun
    intro k
    simp only [rankinA,idealCoeff_prime_pow d _ _ p.property,Int.cast_sum,Int.cast_pow,u,b,T]
  by_cases hp : p.val=2
  · have hu : u=0 := by simp [u,hp,negWeight]
    have hb : ∀ k, 0<k → b k=0 := by
      intro k hk
      change (twistSign 1 (p.val^k):ℂ)*_=0
      rw [twistSign_pow,hp,show twistSign 1 2=0 by decide,zero_pow hk.ne',Int.cast_zero,zero_mul]
    have hb0 : b 0=1 := by simp [b,twistA_one]
    have f1 : localSum (twistA 1) s p=1 := by
      apply hf.unique
      change HasSum (fun k => b k*T^k) 1
      apply single_at_zero (by simp [hb0])
      exact fun k hk => by rw [hb k (Nat.pos_of_ne_zero hk),zero_mul]
    have g1 : localSum (twistA d) s p=1 := by
      apply hg'.unique
      apply single_at_zero (by simp [hb0])
      exact fun k hk => by rw [hb k (Nat.pos_of_ne_zero hk),zero_mul]
    have r1 : localSum (rankinA d) s p=1 := by
      apply hr.unique
      apply single_at_zero (by simp [hb0])
      exact fun k hk => by rw [hb k (Nat.pos_of_ne_zero hk),zero_mul,zero_mul]
    change _=(1-(p.val:ℂ)*u*T^2)*_*_
    simp [r1,f1,g1,hu]
  · have hpg : ¬p.val∣2*1 := by simpa [Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two] using hp
    have hb0 : b 0=1 := by simp [b,twistA_one]
    have hrec (k : ℕ) : b (k+2)=b 1*b (k+1)-(p.val:ℂ)*b k := by
      simpa only [b,twistA,pow_one] using gaussCoeff_rec 1 p hpg k
    exact hr.unique (rankin_local_hasSum hb0 rfl hrec u T hf hg')

end TunnellRankin
end

section
/- Factorization of the central Rankin convolution in the half-plane of absolute convergence. -/

namespace TunnellRankin
open TunnellCMLSeries

noncomputable def quadraticCoeff (d m : ℕ) : ℂ := negWeight d m

lemma summable_quadratic (d : ℕ) {s : ℝ} (hs : 1<s) : Summable (dir (quadraticCoeff d) s) := by
  apply Summable.of_norm
  apply (Real.summable_nat_rpow_inv.mpr hs).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro m
  by_cases hm : m=0
  · subst m
    simp [dir,quadraticCoeff,negWeight,Real.zero_rpow (by linarith : s≠0)]
  · rw [dir,norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm),Complex.ofReal_re]
    rw [←one_div]
    exact div_le_div_of_nonneg_right (norm_weight d m) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma quadratic_factor (d : ℕ) (s : ℝ) (hs : 5/2<s) (p : Nat.Primes) :
    localSum (quadraticCoeff d) (2*s-1) p *
      (1-(p.val:ℂ)*(negWeight d p.val:ℂ)*((p.val:ℂ)^(-(s:ℂ)))^2)=1 := by
  let u : ℂ := negWeight d p.val
  let q : ℂ := (p.val:ℂ)^(-((2*s-1:ℝ):ℂ))
  have he : q=(p.val:ℂ)*((p.val:ℂ)^(-(s:ℂ)))^2 := by
    dsimp [q]
    rw [show -((2*s-1:ℝ):ℂ)=1+(2:ℕ)*(-(s:ℂ)) by push_cast; ring,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr p.property.ne_zero),Complex.cpow_one,Complex.cpow_nat_mul]
  have hq : ‖q‖<1 := by
    dsimp only [q]
    rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re,Complex.ofReal_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
  have hnorm : ‖u*q‖<1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_weight d p.val)).trans_lt hq
  have hseries := local_hasSum (summable_quadratic d (s:=2*s-1) (by linarith)) p
  have hloc : localSum (quadraticCoeff d) (2*s-1) p=(1-u*q)⁻¹ := by
    apply hseries.unique
    apply (hasSum_geometric_of_norm_lt_one hnorm).congr_fun
    intro k
    simp only [quadraticCoeff,negWeight_pow,Int.cast_pow,mul_pow,u,q]
  rw [hloc,show (p.val:ℂ)*(negWeight d p.val:ℂ)*((p.val:ℂ)^(-(s:ℂ)))^2=u*q by rw [he]; ring]
  apply inv_mul_cancel₀
  intro h
  rw [←sub_eq_zero.mp h,norm_one] at hnorm
  exact (lt_irrefl _ hnorm)

theorem rankin_factorization (d : ℕ) (s : ℝ) (hs : 5/2<s) :
    latticeValue 1 s*latticeValue d s =
      (∑' m : ℕ, (negWeight d m:ℂ)/(m:ℂ)^((2*s-1:ℝ):ℂ))*
      ∑' m : ℕ, gaussCoeff 1 m*(idealCoeff d m:ℂ)/(m:ℂ)^(s:ℂ) := by
  have hbase (n : ℕ) : HasProd (localSum (twistA n) s) (latticeValue n s) := by
    have ha : HasSum (dir (twistA n) s) (latticeValue n s) := shell_expansion n s (by linarith)
    rw [←ha.tsum_eq]
    exact euler (by linarith) (twistA_one n) (twistA_mul n) ha.summable
  have hL := euler (f:=quadraticCoeff d) (s:=2*s-1) (by linarith) (by simp [quadraticCoeff,negWeight_one])
    (fun {a b} _ => by simp [quadraticCoeff,negWeight_mul]) (summable_quadratic d (by linarith))
  have hR := euler (f:=rankinA d) (s:=s) (by linarith) (by simp [rankinA,idealCoeff_one,twistA_one])
    (fun {a b} h => by simp only [rankinA,idealCoeff_mul d h,twistA_mul 1 h,Int.cast_mul]; ring)
    (summable_rankin d s hs)
  apply ((hbase 1).mul (hbase d)).unique
  apply (hL.mul hR).congr_fun
  intro p
  change _ = localSum (quadraticCoeff d) (2*s-1) p * localSum (rankinA d) s p
  rw [local_rankin d s hs p,←mul_assoc,←mul_assoc,quadratic_factor d s hs p,one_mul]

end TunnellRankin
end

section
/- Polarized Parseval on horizontal lines for the weight-two and weight-one factors. -/

namespace TunnellRankin
open AddCircle MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace

noncomputable def circleSeries (a : ℕ→ℂ) : C(AddCircle (1:ℝ),ℂ) := ∑' n : ℕ,a n • fourier (T:=1) (n:ℤ)

lemma circle_hasSum {a : ℕ→ℂ} (ha : Summable a) :
    HasSum (fun n : ℕ => a n • fourier (T:=1) (n:ℤ)) (circleSeries a) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa [norm_smul,fourier_norm] using ha.norm

lemma circle_parseval {a b : ℕ→ℂ} (ha : Summable a) (hb : Summable b) :
    HasSum (fun n : ℕ => a n*conj (b n)) (∫ x : AddCircle (1:ℝ),
      conj (circleSeries b x)*circleSeries a x ∂haarAddCircle) := by
  let μ := @haarAddCircle (1:ℝ) (by exact ⟨by norm_num⟩)
  let v (k : ℕ) : Lp ℂ 2 μ := fourierLp 2 (T:=1) (k:ℤ)
  let A := ContinuousMap.toLp 2 μ ℂ (circleSeries a)
  let B := ContinuousMap.toLp 2 μ ℂ (circleSeries b)
  have ha' : HasSum (fun n : ℕ => a n • v n) A := by
    simpa only [A,v,map_smul] using (circle_hasSum ha).mapL (ContinuousMap.toLp 2 μ ℂ)
  have hb' : HasSum (fun n : ℕ => b n • v n) B := by
    simpa only [B,v,map_smul] using (circle_hasSum hb).mapL (ContinuousMap.toLp 2 μ ℂ)
  have hi (k : ℕ) : inner ℂ (v k) B=b k := by
    have hh := hb'.mapL (innerSL ℂ (v k))
    simp only [innerSL_apply_apply,inner_smul_right] at hh
    apply hh.unique
    have vv (n : ℕ) : inner ℂ (v k) (v n) = if k=n then 1 else 0 := by
      simpa only [v,Nat.cast_inj] using (orthonormal_iff_ite.mp (orthonormal_fourier (T:=1)) (k:ℤ) (n:ℤ))
    simp only [vv,mul_ite,mul_one,mul_zero]
    simpa using (hasSum_single (f:=fun n => if k=n then b n else 0) k (by intro n hn; simp [Ne.symm hn]))
  have sum := ha'.mapL (innerSL ℂ B)
  simp only [innerSL_apply_apply] at sum
  rw [show inner ℂ B A = ∫ x : AddCircle (1:ℝ),conj (circleSeries b x)*circleSeries a x ∂haarAddCircle by
    simpa only [A,B,μ,RCLike.inner_apply,mul_comm] using
      ContinuousMap.inner_toLp μ (circleSeries b) (circleSeries a)] at sum
  apply sum.congr_fun
  intro n
  simp only [innerSL_apply_apply,inner_smul_right,←hi n]
  rw [inner_conj_symm]

end TunnellRankin
end

section
/- The archimedean unfolded Rankin period as a Mellin transform of the horizontal Fourier pairing. -/

namespace TunnellRankin
open Complex MeasureTheory Set AddCircle TunnellCMLSeries
open scoped ComplexConjugate

noncomputable def mode (a : ℕ→ℂ) (t : ℝ) (k : ℕ) : ℂ :=
  a k*(Real.exp (-(t/2)*k):ℝ)

lemma summable_mode {a : ℕ→ℂ} {C : ℝ} {k : ℕ} (h : ∀ m : ℕ, ‖a m‖≤C*(m:ℝ)^k)
    {t : ℝ} (ht : 0<t) : Summable (mode a t) := by
  apply ((Real.summable_pow_mul_exp_neg_nat_mul k (show 0<t/2 by linarith)).mul_left C).of_norm_bounded
  intro m
  rw [mode,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h m) (Real.exp_pos _).le

lemma base_growth : ∃ C : ℝ, ∀ m : ℕ, ‖twistA 1 m‖≤C*(m:ℝ)^3 := by
  have hf : Summable (dir (twistA 1) 3) := (shell_expansion 1 3 (by norm_num)).summable
  refine ⟨∑' m,‖dir (twistA 1) 3 m‖,fun m => ?_⟩
  by_cases h : m=0
  · subst m
    simp [twistA,gaussCoeff,twistSign]
  · have hterm : ‖dir (twistA 1) 3 m‖≤∑' n, ‖dir (twistA 1) 3 n‖ :=
      hf.norm.le_tsum m (fun _ _ => norm_nonneg _)
    rw [dir,norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h),Complex.ofReal_re,
      show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at hterm
    exact (div_le_iff₀ (by positivity : 0<(m:ℝ)^3)).mp hterm

/- The horizontal average at height t/(4π), with period one. -/
noncomputable def strip (d : ℕ) (t : ℝ) : ℂ :=
  ∫ x : AddCircle (1:ℝ), conj (circleSeries (mode (fun m => (idealCoeff d m:ℂ)) t) x)*
    circleSeries (mode (twistA 1) t) x ∂haarAddCircle

lemma strip_expansion (d : ℕ) {t : ℝ} (ht : 0<t) :
    HasSum (fun m : ℕ => rankinA d m*(Real.exp (-(m:ℝ)*t):ℝ)) (strip d t) := by
  obtain ⟨C,hC⟩ := base_growth
  have hc : Summable (mode (fun m => (idealCoeff d m:ℂ)) t) :=
    summable_mode (C:=1) (k:=1) (fun n => by simpa using norm_idealCoeff d n) ht
  apply (circle_parseval (summable_mode hC ht) hc).congr_fun
  intro m
  simp only [rankinA,mode,map_mul,Complex.conj_ofReal,map_intCast]
  rw [show -(m:ℝ)*t=-(t/2)*m+(-(t/2)*m) by ring,Real.exp_add,Complex.ofReal_mul]
  ring

theorem mellin_strip (d : ℕ) {s : ℝ} (hs : 5/2<s) :
    mellin (strip d) (s:ℂ) = Complex.Gamma s*∑' m, dir (rankinA d) s m := by
  have pos : ∀ m : ℕ, rankinA d m=0 ∨ 0<(m:ℝ) := by
    intro m
    by_cases h : m=0
    · subst m; simp [rankinA,idealCoeff]
    · exact Or.inr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
  have hsum : Summable (fun m : ℕ => ‖rankinA d m‖/(m:ℝ)^s) := by
    convert (summable_rankin d s hs).norm using 1
    ext m
    by_cases h : m=0
    · subst m; simp [dir,rankinA,idealCoeff]
    · rw [dir,norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h),Complex.ofReal_re]
  have hm := hasSum_mellin (s:=(s:ℂ)) pos (by simpa using (show 0<s by linarith))
    (fun _ ht => strip_expansion d ht) (by simpa using hsum)
  have hv := (summable_rankin d s hs).hasSum.mul_left (Complex.Gamma s)
  apply hm.unique
  apply hv.congr_fun
  intro m
  simp only [dir,Complex.ofReal_natCast,mul_div_assoc]

end TunnellRankin
end

section
/- Identification of the archimedean strip pairing with the eta newform and its binary theta partner. -/

namespace TunnellRankin
open Complex Set Function ModularForm TunnellCMLSeries MeasureTheory AddCircle
open UpperHalfPlane hiding I
open scoped ComplexConjugate

noncomputable def point (x t : ℝ) (ht : 0<t) : ℍ := ⟨(x:ℂ)+I*(t/(4*Real.pi):ℝ),by
  simp only [add_im,ofReal_im,I_mul_im,ofReal_re,zero_add]
  exact div_pos ht (by positivity)⟩

lemma mode_qParam (a : ℕ→ℂ) (x t : ℝ) (ht : 0<t) (m : ℕ) :
    mode a t m * fourier (T:=1) (m:ℤ) (x:AddCircle (1:ℝ)) =
      a m * Periodic.qParam 1 (point x t ht)^m := by
  rw [mode,fourier_coe_apply,Periodic.qParam,←exp_nat_mul,ofReal_exp,mul_assoc,←exp_add]
  congr 2
  change _ = (m:ℂ)*(2*↑Real.pi*I*((x:ℂ)+I*↑(t/(4*Real.pi):ℝ))/↑(1:ℝ))
  push_cast
  field_simp [Real.pi_ne_zero]
  ring_nf
  rw [I_sq]
  ring

lemma circle_eta (x t : ℝ) (ht : 0<t) :
    circleSeries (mode (twistA 1) t) (x : AddCircle (1:ℝ)) =
      TunnellFricke.h (4*(point x t ht:ℂ)) := by
  obtain ⟨H,hH,hw,F,hF,hfc⟩ := TunnellEtaValue.actual_form
  letI : H.IsArithmetic := hH
  have per : (1:ℝ)∈H.strictPeriods := hw ▸ H.strictWidthInfty_mem_strictPeriods
  have hb (m : ℕ) : (qExpansion 1 F).coeff m=twistA 1 m := by
    have he := TunnellArithmetic.eta_eq_mass
      (TunnellTruncated.cubic_congruence (fun N => TunnellCubicFinite.cubic _ N))
      (TunnellTruncated.theta_congruence (fun _ N => TunnellBalanced.balanced _ N)) m
    rw [hfc]
    by_cases ho : Odd m
    · simp [twistA,gaussCoeff,twistSign,ho,he]
    · have hmod : m%4 ≠ 1 := by have := Nat.odd_iff.not.mp ho; omega
      simp [twistA,gaussCoeff,twistSign,ho,TunnellInert.eta_zero_of_mod_four hmod]
  obtain ⟨C,hC⟩ := base_growth
  have ha := (circle_hasSum (summable_mode hC ht)).mapL (ContinuousMap.evalCLM ℂ (x:AddCircle (1:ℝ)))
  have hf := ModularForm.hasSum_qExpansion F one_pos per (point x t ht)
  simp only [hb,hF] at hf
  apply ha.unique
  apply hf.congr_fun
  intro m
  change mode (twistA 1) t m * fourier (T:=1) (m:ℤ) (x:AddCircle (1:ℝ)) = _
  exact mode_qParam _ _ _ _ _

/- All-divisor sums of the Jacobi symbol modulo d, and q-series with given coefficients. -/
def rAll (d m : ℕ) : ℤ := ∑ e∈m.divisors, jacobiSym e d

noncomputable def ser (a : ℕ→ℂ) (z : ℍ) : ℂ := ∑' m : ℕ, a m*Periodic.qParam 1 z^m

noncomputable def theta (d : ℕ) (z : ℍ) : ℂ :=
  ∑' m : ℕ,(idealCoeff d m:ℂ)*Periodic.qParam 1 z^m

end TunnellRankin
end

section
namespace TunnellTwistCharacter

def weight (n m : ℕ) : ℤ := if Odd m then jacobiSym n m else 0

lemma weight_mod (n m : ℕ) : weight n (m % (4*n)) = weight n m := by
  have he : Even (4*n) := Even.mul_right (by decide) _
  have h : Odd (m % (4*n)) ↔ Odd m := by
    simp only [Nat.odd_iff, Nat.mod_mod_of_dvd _ he.two_dvd]
  by_cases hm : Odd m
  · simpa [weight, h, hm] using (jacobiSym.mod_right' n hm).symm
  · simp [weight, h, hm]

lemma weight_zero_of_not_coprime (n m : ℕ) (h : ¬m.Coprime (4*n)) :
    weight n m = 0 := by
  by_cases hm : Odd m
  · letI : NeZero m := ⟨fun e => by simp [e] at hm⟩
    rw [weight, if_pos hm, jacobiSym.eq_zero_iff_not_coprime]
    intro h'
    apply h
    apply Nat.coprime_mul_iff_right.mpr
    constructor
    · exact hm.coprime_two_right.pow_right 2
    · apply Nat.Coprime.symm
      simpa [Nat.coprime_iff_gcd_eq_one, Int.gcd_eq_natAbs] using h'
  · simp [weight, hm]

end TunnellTwistCharacter
end

section
/- Jacobi characters of conductor d and 4d, for squarefree d congruent to one modulo four. -/

namespace TunnellTwistCharacter

lemma weight_three {n a : ℕ} (hn : n%4=3) (ha : Odd a) :
    weight n a = ZMod.χ₄ a * jacobiSym a n := by
  rw [weight,if_pos ha]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ha) with h|h
  · rw [← jacobiSym.quadratic_reciprocity_one_mod_four h (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_one_mod_four h,one_mul]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four hn h,ZMod.χ₄_nat_three_mod_four h]
    ring

lemma primitive_of_witness {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hw : ∀ p : ℕ, p.Prime → p ∣ N → ∃ a : ℕ, a ≡ 1 [MOD N/p] ∧ χ a = -1) :
    χ.IsPrimitive := by
  change χ.conductor = N
  by_contra h
  obtain ⟨q,heq⟩ := χ.conductor_dvd_level
  have hq : q ≠ 1 := by rintro rfl; simp_all
  obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd hq
  have hn : N = (χ.conductor*r)*p := heq.trans (by rw [hr]; ring)
  have hdiv : N/p = χ.conductor*r := (congrArg (· / p) hn).trans (Nat.mul_div_cancel _ hp.pos)
  obtain ⟨a,ha,hval⟩ := hw p hp (hn ▸ dvd_mul_left _ _)
  have hunit : IsUnit (a : ZMod N) := by
    by_contra hu
    rw [χ.map_nonunit hu] at hval
    norm_num at hval
  have hsmall : (a : ZMod χ.conductor) = 1 := by
    have h := ha.of_dvd (show χ.conductor ∣ N/p by rw [hdiv]; exact dvd_mul_right _ _)
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hc := ((ZMod.isUnit_iff_coprime a N).mp hunit).isCoprime
  have hv := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter χ.conductor_dvd_level hc
  rw [χ.changeLevel_primitiveCharacter] at hv
  simp only [Int.cast_natCast] at hv
  rw [hsmall,map_one,hval] at hv
  norm_num at hv

lemma jacobi_congr {a b d : ℕ} (h : a ≡ b [MOD d]) : jacobiSym a d = jacobiSym b d := by
  apply jacobiSym.mod_left'
  exact_mod_cast h

lemma jacobi_pred {n : ℕ} (hn : 0<n) (k : ℕ) (hk : 0<k) :
    jacobiSym ((k*n-1:ℕ):ℤ) n = jacobiSym (-1) n := by
  apply jacobiSym.mod_left'
  rw [Nat.cast_sub (Nat.mul_pos hk hn)]
  push_cast
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-k,by ring⟩

lemma nonresidue_witness {n : ℕ} (hn : Odd n) (hs : Squarefree n) (k : ℕ) (hk : k=1 ∨ k=4)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    ∃ a : ℕ, a ≡ 1 [MOD k*n/p] ∧ a ≡ 1 [MOD k] ∧ jacobiSym a n = -1 := by
  have ht : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hpn)
  have hk8 : p.Coprime k := by
    have hc := hp.coprime_iff_not_dvd.mpr (fun h => ht ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    rcases hk with rfl|rfl
    · exact Nat.coprime_one_right p
    · exact hc.pow_right 2
  obtain ⟨v,hv⟩ := hpn
  have hpv : p.Coprime v := Nat.coprime_of_squarefree_mul (hv ▸ hs)
  have hv0 : v ≠ 0 := by rintro rfl; simp_all
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using ht)
  obtain ⟨a,hab,ha1⟩ := Nat.chineseRemainder (Nat.coprime_mul_iff_right.mpr ⟨hk8,hpv⟩) b.val 1
  have htk : a ≡ 1 [MOD k] := ha1.of_dvd (dvd_mul_right ..)
  have hv1 : a ≡ 1 [MOD v] := ha1.of_dvd (dvd_mul_left ..)
  have hj : jacobiSym a p = -1 := by
    rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym]
    simpa only [ZMod.natCast_eq_natCast_iff, Int.cast_natCast,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hab,ZMod.natCast_zmod_val] using hb
  refine ⟨a, ?_, htk, ?_⟩
  · convert ha1 using 1
    rw [hv,show k*(p*v) = (k*v)*p by ring, Nat.mul_div_cancel _ hp.pos]
  · rw [hv,jacobiSym.mul_right' _ hp.ne_zero hv0,hj,jacobi_congr hv1]
    simp

noncomputable def oddCharacter (n : ℕ) [NeZero n] : DirichletCharacter ℂ n where
  toFun z := (jacobiSym z.val n : ℂ)
  map_one' := by
    rw [ZMod.val_one_eq_one_mod,jacobi_congr (Nat.mod_modEq 1 n)]
    simp
  map_mul' a b := by
    rw [ZMod.val_mul,jacobi_congr (Nat.mod_modEq _ n),Nat.cast_mul,jacobiSym.mul_left]
    push_cast
    rfl
  map_nonunit' a ha := by
    have h : ¬a.val.Coprime n := fun hc => ha (by
      simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr hc)
    have hz : jacobiSym a.val n = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime,Int.gcd_natCast_natCast]
      exact h
    rw [hz]
    norm_num

lemma oddCharacter_apply_nat (n : ℕ) [NeZero n] (m : ℕ) :
    oddCharacter n (m : ZMod n) = (jacobiSym m n : ℂ) := by
  change (jacobiSym (m : ZMod n).val n : ℂ) = _
  rw [ZMod.val_natCast,jacobi_congr (Nat.mod_modEq m n)]

lemma oddCharacter_quadratic (n : ℕ) [NeZero n] : (oddCharacter n).IsQuadratic := by
  intro a
  change (jacobiSym a.val n : ℂ) = 0 ∨ (jacobiSym a.val n : ℂ) = 1 ∨ (jacobiSym a.val n : ℂ) = -1
  exact_mod_cast jacobiSym.trichotomy a.val n

lemma oddCharacter_odd {n : ℕ} [NeZero n] (hn : n%4=3) : (oddCharacter n).Odd := by
  have hz : (-1 : ZMod n) = ((1*n-1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega)]
    simp
  change oddCharacter n (-1) = -1
  rw [hz,oddCharacter_apply_nat,jacobi_pred (by omega) 1 one_pos,
    jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_three_mod_four hn]
  norm_num

lemma oddCharacter_ne_one {n : ℕ} [NeZero n] (hn : n%4=3) : oddCharacter n≠1 := by
  intro h
  have e := oddCharacter_odd hn
  rw [DirichletCharacter.Odd,h,MulChar.one_apply (by simp)] at e
  norm_num at e

theorem oddCharacter_primitive {n : ℕ} [NeZero n] (hn : n%4=3) (hs : Squarefree n) :
    (oddCharacter n).IsPrimitive := by
  apply primitive_of_witness
  intro p hp hpn
  obtain ⟨a,ha,_,hj⟩ := nonresidue_witness (Nat.odd_iff.mpr (by omega)) hs 1 (Or.inl rfl) hp hpn
  refine ⟨a,by simpa only [one_mul] using ha,?_⟩
  rw [oddCharacter_apply_nat,hj]
  norm_num

lemma zmod_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) [NeZero N] (f : ℕ → M) :
    ∑ j : ZMod N, f j.val = ∑ j ∈ Finset.range N, f j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  exact (Finset.sum_range f).symm

end TunnellTwistCharacter
end

section
/- The distinguished continuation of the unfolded Rankin integral at its central point. -/

namespace TunnellRankin
open TunnellTwistCharacter TunnellCMLSeries Complex Set

lemma negWeight_decompose (d m : ℕ) : negWeight d m=ZMod.χ₄ m*weight d m := by
  by_cases h : Odd m
  · simp [negWeight,weight,h,jacobiSym.neg _ h]
  · simp [negWeight,weight,h]

lemma negWeight_mod (d m : ℕ) : negWeight d (m%(4*d)) = negWeight d m := by
  rw [negWeight_decompose,negWeight_decompose,weight_mod,ZMod.χ₄_nat_mod_four (m%(4*d)),
    Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),←ZMod.χ₄_nat_mod_four]

noncomputable def negCharacter (d : ℕ) (hd : 0<d) : DirichletCharacter ℂ (4*d) where
  toFun z := (negWeight d z.val:ℂ)
  map_one' := by rw [ZMod.val_one_eq_one_mod,negWeight_mod,negWeight_one]; norm_num
  map_mul' a b := by rw [ZMod.val_mul,negWeight_mod,negWeight_mul]; push_cast; rfl
  map_nonunit' a ha := by
    letI : NeZero (4*d) := ⟨by omega⟩
    have h : ¬a.val.Coprime (4*d) := fun hc => ha (by
      simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr hc)
    simp [negWeight_decompose,weight_zero_of_not_coprime d a.val h]

lemma negCharacter_nat {d : ℕ} (hd : 0<d) (j : ℕ) :
    negCharacter d hd (j:ZMod (4*d))=(negWeight d j:ℂ) := by
  change (negWeight d (j:ZMod (4*d)).val:ℂ)=_
  rw [ZMod.val_natCast,negWeight_mod]

/- For d congruent to three modulo four the negative twist is the Jacobi symbol modulo d on
odd arguments. -/
lemma negWeight_odd {d a : ℕ} (hd : d%4=3) (ha : Odd a) : negWeight d a=jacobiSym a d := by
  have h4 : ZMod.χ₄ a*ZMod.χ₄ a=1 := by
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ha) with h|h
    · rw [ZMod.χ₄_nat_one_mod_four h]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four h]; norm_num
  rw [negWeight_decompose,weight_three hd ha,←mul_assoc,h4,one_mul]

lemma negCharacter_odd {d : ℕ} (hd : d%8=3∧1<d) : (negCharacter d (by omega)).Odd := by
  letI : NeZero (4*d) := ⟨by omega⟩
  have hz : (-1:ZMod (4*d))=((4*d-1:ℕ):ZMod (4*d)) := by rw [Nat.cast_sub (by omega)]; simp
  change negCharacter d _ (-1) = -1
  rw [hz,negCharacter_nat,negWeight_odd (by omega) (Nat.odd_iff.mpr (by omega)),
    jacobi_pred (by omega) 4 (by norm_num),
    jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_three_mod_four (by omega)]
  norm_num

noncomputable def negativeL (d : ℕ) (hd : 0<d) (s : ℂ) : ℂ :=
  haveI : NeZero (4*d) := ⟨by omega⟩
  DirichletCharacter.LFunction (negCharacter d hd) s

lemma negative_lseries (d : ℕ) (hd : 0<d) (s : ℝ) (hs : 1<s) :
    negativeL d hd (s:ℂ)=∑' m,dir (quadraticCoeff d) s m := by
  letI : NeZero (4*d) := ⟨by omega⟩
  rw [negativeL,DirichletCharacter.LFunction_eq_LSeries _ (by simpa using hs),LSeries]
  congr 1
  funext m
  rw [LSeries.term_of_ne_zero' (by exact_mod_cast (by linarith : s≠0) : (s:ℂ)≠0),negCharacter_nat]
  rfl

noncomputable def continued (d : ℕ) (hd : 0<d) (F L : ℂ→ℂ) (s : ℂ) : ℂ :=
  Gamma s*F s*L s / negativeL d hd (2*s-1)

lemma continued_eq {d : ℕ} (hd : 0<d) (F L : ℂ→ℂ) (s : ℝ) (hs : 5/2<s)
    (hF : F s=latticeValue 1 s) (hL : L s=latticeValue d s) :
    continued d hd F L s=mellin (strip d) (s:ℂ) := by
  letI : NeZero (4*d) := ⟨by omega⟩
  have hχ := negative_lseries d hd (2*s-1) (by linarith)
  have hne := DirichletCharacter.LFunction_ne_zero_of_one_le_re (negCharacter d hd)
    (s:=((2*s-1:ℝ):ℂ)) (Or.inr (by exact_mod_cast (by linarith : 2*s-1≠1))) (by simpa using (show 1≤2*s-1 by linarith))
  change negativeL d hd _ =
    ∑' m : ℕ, (negWeight d m:ℂ)/(m:ℂ)^((2*s-1:ℝ):ℂ) at hχ
  change negativeL d hd ((2*s-1:ℝ):ℂ)≠0 at hne
  unfold continued
  rw [hF,hL,show (2:ℂ)*(s:ℂ)-1=((2*s-1:ℝ):ℂ) by push_cast; rfl,mellin_strip d hs]
  apply (div_eq_iff hne).mpr
  rw [mul_assoc,rankin_factorization d s hs,←hχ]
  change _=Complex.Gamma s*(∑' m : ℕ,gaussCoeff 1 m*(idealCoeff d m:ℂ)/(m:ℂ)^(s:ℂ))*negativeL d hd _
  ring

lemma continued_center {d : ℕ} (hd : d%8=3∧1<d) {F L : ℂ→ℂ}
    (hF : AnalyticAt ℂ F 1) (hL : AnalyticAt ℂ L 1) :
    AnalyticAt ℂ (continued d (by omega) F L) 1 ∧
      (continued d (by omega) F L 1)*negativeL d (by omega) 1 =
      F 1*L 1 := by
  letI : NeZero (4*d) := ⟨by omega⟩
  have hχ : negCharacter d (by omega)≠1 := by
    intro hz
    have eq := negCharacter_odd hd
    rw [DirichletCharacter.Odd,hz,MulChar.one_apply (by simp)] at eq
    norm_num at eq
  have hne := DirichletCharacter.LFunction_apply_one_ne_zero hχ
  change negativeL d (by omega) 1 ≠ 0 at hne
  have hg : AnalyticAt ℂ Complex.Gamma 1 := by
    let V := {s : ℂ | 0<s.re}
    have hV : DifferentiableOn ℂ Complex.Gamma V := by
      intro z hz
      apply (Complex.differentiableAt_Gamma z _).differentiableWithinAt
      intro n he
      change 0<z.re at hz
      rw [he,Complex.neg_re,Complex.natCast_re] at hz
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact hV.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (0:ℝ)<(1:ℂ).re))
  constructor
  · unfold continued
    apply AnalyticAt.div
    · exact (hg.mul hF).mul hL
    · unfold negativeL
      apply ((DirichletCharacter.differentiable_LFunction hχ).analyticAt _).comp
      fun_prop
    · simpa only [show (2:ℂ)*1-1=1 by norm_num] using hne
  · simp only [continued,show (2:ℂ)*1-1=1 by norm_num,Gamma_one,one_mul,div_mul_cancel₀ _ hne]

end TunnellRankin
end

section
/- A weight-one Eisenstein lattice sum for the Rankin integral. Its auxiliary finite
difference removes the convergence restriction at the central point. -/

namespace TunnellRankinEisenstein

open Complex TunnellCMRegularized TunnellRankin TunnellTwistCharacter Set Finset
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology

lemma negative_quadratic {d : ℕ} (hd : 0<d) : (negCharacter d hd).IsQuadratic := by
  intro r
  change (negWeight d r.val : ℂ)=0 ∨ (negWeight d r.val : ℂ)=1 ∨ (negWeight d r.val : ℂ)= -1
  by_cases h : Odd r.val
  · simp only [negWeight,if_pos h]
    exact_mod_cast jacobiSym.trichotomy (-((d:ℕ):ℤ)) r.val
  · simp [negWeight,h]

/- The physical lattice coordinates have horizontal period N and vertical period N·kz.
The conjugate periods allow the regularized holomorphic parameter s to retain the
denominator cz+t at s=1. -/
def periods (k : ℕ) [NeZero k] (z : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := (k:ℂ)*conj (z:ℂ)
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro x y h
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    have hk : (k:ℝ)≠0 := by exact_mod_cast NeZero.ne k
    simp [Complex.mul_im,Complex.mul_re,hk,z.im_pos.ne'] at hi
    simp_all

def aux (N : ℕ) := N+1

lemma aux_ne (N : ℕ) [NeZero N] : (aux N:ℂ)^2-(aux N:ℂ)≠0 := by
  have h : 0 < N := NeZero.pos N
  unfold aux
  push_cast
  have hn : (N:ℂ)≠0 := by exact_mod_cast h.ne'
  rw [show ((N:ℂ)+1)^2-((N:ℂ)+1)=(N:ℂ)*((N:ℂ)+1) by ring]
  exact mul_ne_zero hn (by exact_mod_cast Nat.succ_ne_zero N)

noncomputable def regular (N k : ℕ) [NeZero N] [NeZero k] (χ : ZMod N → ℂ) (z : ℍ) (s : ℂ) : ℂ :=
  (∑ r : ZMod N, χ r*regularized (periods k z) (aux N) ((r.val:ℂ)/N) s) /
    ((aux N:ℂ)^2-(aux N:ℂ))

theorem regular_analytic (N k : ℕ) [NeZero N] [NeZero k] (χ : ZMod N → ℂ) (z : ℍ) :
    AnalyticOnNhd ℂ (regular N k χ z) domain := by
  apply DifferentiableOn.analyticOnNhd _ domain_open
  apply DifferentiableOn.div_const
  apply DifferentiableOn.fun_sum
  intro r _
  exact (regularized_holomorphic _ _ _).const_mul _

theorem regular_large (N k : ℕ) [NeZero N] [NeZero k] (χ : ZMod N → ℂ) (z : ℍ)
    {s : ℂ} (hs : 3/2<s.re) :
    regular N k χ z s=∑ r : ZMod N, χ r * ∑' j:ℤ×ℤ,
      kernel s ((j.1:ℂ)+(j.2:ℂ)*((k:ℂ)*conj (z:ℂ))+(r.val:ℂ)/N) := by
  classical
  rw [regular,div_eq_iff (aux_ne N),sum_mul]
  apply sum_congr rfl
  intro r _
  have he : ((aux N:ℂ)-1)*((r.val:ℂ)/N)∈(periods k z).lattice := by
    apply PeriodPair.mem_lattice.mpr
    refine ⟨(r.val:ℤ),0,?_⟩
    simp only [periods,aux,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Int.cast_natCast,Int.cast_zero,zero_mul,mul_one,add_zero]
    have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
    field_simp [hN]
  rw [regularized_large _ _ _ _ hs he]
  have es := (periods k z).latticeEquivProd.symm.toEquiv.tsum_eq
    (fun w : (periods k z).lattice => kernel s ((w:ℂ)+(r.val:ℂ)/N))
  have eh (j : ℤ×ℤ) : ((periods k z).latticeEquivProd.symm.toEquiv j:ℂ)=
      (j.1:ℂ)+(j.2:ℂ)*((k:ℂ)*conj (z:ℂ)) := by
    change ((periods k z).latticeEquivProd.symm j:ℂ)=_
    rw [PeriodPair.latticeEquiv_symm_apply]
    simp [periods]
  rw [←es]
  simp only [eh]
  ring

end TunnellRankinEisenstein
end

section
/- Discrete Fourier transformation of the horizontal rows of the central Eisenstein series. -/
namespace TunnellRankinCotangent
open Complex Finset TunnellRankin UpperHalfPlane
open scoped Real
noncomputable section

def q (z : ℂ) := Complex.exp (2*Real.pi*Complex.I*z)

def row {N : ℕ} [NeZero N] (χ : ZMod N→ℂ) (z : ℂ) :=
  ∑ r : ZMod N,χ r*((Real.pi:ℂ)*Complex.cot (Real.pi*(z+(r.val:ℂ)/N)))

lemma exp_mul_char {N : ℕ} [NeZero N] (r : ZMod N) (k : ℕ) (z : ℂ) :
    (q (z+(r.val:ℂ)/N))^k = ZMod.stdAddChar (r*(k:ZMod N))*(q z)^k := by
  rw [show r*(k:ZMod N)=(((r.val:ℤ)*(k:ℤ):ℤ):ZMod N) by push_cast; simp,ZMod.stdAddChar_coe]
  simp only [q,←Complex.exp_nat_mul,Int.cast_mul,Int.cast_natCast,←Complex.exp_add]
  congr 1
  ring

lemma finite_dft {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic) (k : ℕ) :
    ∑ r : ZMod N,χ r*ZMod.stdAddChar (r*(k:ZMod N))=χ k*gaussSum χ ZMod.stdAddChar := by
  simpa only [ZMod.dft_apply,mul_neg,neg_neg,smul_eq_mul,hq.inv,mul_comm] using
    hχ.fourierTransform_eq_inv_mul_gaussSum (-(k:ZMod N))

lemma row_qExpansion {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hq : χ.IsQuadratic) (hnt : χ≠1) (z : ℍ) :
    row χ z = (-2*Real.pi*Complex.I*gaussSum χ ZMod.stdAddChar) * ∑' k : ℕ,χ k*(q z)^k := by
  classical
  let e (r : ZMod N) : ℍ := ⟨(z:ℂ)+(r.val:ℂ)/N,by
    change 0 < ((z:ℂ) + ((r.val:ℕ):ℂ)/(N:ℂ)).im
    simp only [Complex.add_im,Complex.div_im,Complex.natCast_im,mul_zero,zero_mul,sub_zero,zero_div,add_zero]
    exact z.im_pos⟩
  have es (r : ZMod N) : ‖q (e r)‖<1 := norm_exp_two_pi_I_lt_one _
  have eg (r : ZMod N) := (hasSum_geometric_of_norm_lt_one (es r)).summable
  have hgeom (r : ZMod N) : Summable (fun k : ℕ => χ r*(q (e r))^k) := (eg r).mul_left _
  have he (r : ZMod N) : (Real.pi:ℂ)*Complex.cot (Real.pi*(e r:ℂ)) =
      Real.pi*Complex.I-2*Real.pi*Complex.I*∑' k : ℕ,(q (e r))^k := pi_mul_cot_pi_q_exp _
  change ∑ r, χ r*((Real.pi:ℂ)*Complex.cot (Real.pi*(e r:ℂ))) = _
  simp only [he,mul_sub,sum_sub_distrib,←sum_mul,χ.sum_eq_zero_of_ne_one hnt,zero_mul,zero_sub]
  have e1 (r : ZMod N) : χ r*(2*Real.pi*Complex.I*∑' k : ℕ,q (e r)^k) =
      (2*Real.pi*Complex.I)*∑' k : ℕ,χ r*q (e r)^k := by rw [tsum_mul_left]; ring
  simp only [e1,←mul_sum]
  rw [←Summable.tsum_finsetSum (fun r _ => hgeom r)]
  have hk (k : ℕ) : ∑ r,χ r*q (e r)^k=gaussSum χ ZMod.stdAddChar*(χ (k:ZMod N)*(q z)^k) := by
    simp only [e,exp_mul_char,←mul_assoc,←sum_mul,finite_dft hχ hq]
    ring
  simp only [hk,tsum_mul_left]
  ring

end
end TunnellRankinCotangent
end

section
/- Evaluation of the horizontal fibers of the regularization at the critical point. -/
namespace TunnellRankinEisenstein
open Complex TunnellCMRegularized Finset Set TunnellRankinCotangent
open scoped ComplexConjugate Topology
noncomputable section

def cotValue (x : ℂ) : ℂ := Real.pi * cot (Real.pi * x)

lemma cotValue_add_nat (x : ℂ) (m : ℕ) : cotValue (x+m) = cotValue x := by
  have he (w : ℂ) : cot w = (tan w)⁻¹ := by simp [Complex.cot,Complex.tan]
  simp only [cotValue,he,show (Real.pi:ℂ)*(x+(m:ℂ))=Real.pi*x+(m:ℂ)*Real.pi by ring,
    Complex.tan_add_nat_mul_pi]

lemma cotPairs {x : ℂ} (hx : x=0 ∨ x∈integerComplement) :
    HasSum (fun n : ℕ+ => (x-(n.val:ℂ))⁻¹+(x+(n.val:ℂ))⁻¹) (cotValue x-x⁻¹) := by
  rcases hx with rfl | hx
  · simpa [cotValue,Complex.cot] using (hasSum_zero (ι:=ℕ+) (M:=ℂ))
  have hs : Summable (fun n : ℕ+ => (x-(n.val:ℂ))⁻¹+(x+(n.val:ℂ))⁻¹) := by
    rw [summable_pnat_iff_summable_succ (f:=fun n : ℕ => (x-(n:ℂ))⁻¹+(x+(n:ℂ))⁻¹)]
    simpa [cotTerm] using summable_cotTerm hx
  apply hs.hasSum_iff.mpr
  have h := cot_series_rep hx
  simp only [one_div] at h
  exact eq_sub_iff_add_eq.mpr (by simpa only [cotValue,add_comm] using h.symm)

def centralFiber (a : ℕ) (t x : ℂ) (j : ℤ) : ℂ :=
  (a:ℂ)^2 * ((t+x+j)⁻¹ - (t+j)⁻¹) -
    (a:ℂ) * ((t+(a:ℂ)*x+j)⁻¹ - (t+j)⁻¹)

lemma tsum_symmetric (F : ℤ→ℂ) (hF : Summable F) :
    ∑' j, F j = F 0 + ∑' n : ℕ+, (F (-(n.val:ℤ))+F (n.val:ℤ)) := by
  have hp : Summable (fun n : ℕ+ => F (n.val:ℤ)) := hF.comp_injective (Nat.cast_injective.comp PNat.coe_injective)
  have hn : Summable (fun n : ℕ+ => F (-(n.val:ℤ))) := hF.comp_injective (neg_injective.comp (Nat.cast_injective.comp PNat.coe_injective))
  rw [tsum_int_eq_zero_add_tsum_pnat hF, Summable.tsum_add hn hp]
  ring

lemma critical_fiber (a : ℕ) (t x : ℂ) (ht : t=0 ∨ t∈integerComplement)
    (hx : t+x=0 ∨ t+x∈integerComplement) (hax : t+(a:ℂ)*x=0 ∨ t+(a:ℂ)*x∈integerComplement)
    (hs : Summable (centralFiber a t x)) :
    ∑' j, centralFiber a t x j =
      (a:ℂ)^2*(cotValue (t+x)-cotValue t) -
        (a:ℂ)*(cotValue (t+(a:ℂ)*x)-cotValue t) := by
  have h := (((cotPairs hx).sub (cotPairs ht)).mul_left ((a:ℂ)^2)).sub
    (((cotPairs hax).sub (cotPairs ht)).mul_left (a:ℂ))
  rw [tsum_symmetric _ hs]
  have hh : (∑' n : ℕ+, (centralFiber a t x (-(n.val:ℤ))+centralFiber a t x (n.val:ℤ))) = _ :=
    (h.congr_fun (g:=fun n : ℕ+ => centralFiber a t x (-(n.val:ℤ))+centralFiber a t x (n.val:ℤ)) (by
      intro n
      simp only [centralFiber,Int.cast_neg,Int.cast_natCast,sub_eq_add_neg]
      <;> ring)).tsum_eq
  rw [hh]
  simp [centralFiber]
  ring

end
end TunnellRankinEisenstein
end

section
/- The cotangent value of the odd Hurwitz zeta function at s = 1. -/
namespace TunnellRankinEisenstein
open Complex TunnellCMRegularized Filter Set HurwitzZeta
open scoped Topology ComplexConjugate
noncomputable section

lemma horizontal_locally (a : ℕ) (z : ℂ) :
    SummableLocallyUniformlyOn (fun (w : ℤ) => difference a z w) domain := by
  apply SummableLocallyUniformlyOn.of_locally_bounded_eventually domain_open
  intro K hK hc
  obtain ⟨R₀,hR₀⟩ := hc.exists_bound_of_continuousOn (continuous_id (X := ℂ)).continuousOn
  let R := max R₀ 1
  have hR : 0 ≤ R := le_trans (by norm_num : (0:ℝ)≤1) (le_max_right _ _)
  let C := ((a:ℝ)^2+(a:ℝ)^3)*(9*R^2+8*R)*‖z‖^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨fun w => C*|(w:ℝ)|^(-5/2:ℝ),
    (by simpa only [neg_div] using (Real.summable_abs_int_rpow (b:=5/2) (by norm_num)).mul_left C), ?_⟩
  have htop : Tendsto (fun w : ℤ => ‖(w:ℂ)‖) cofinite atTop := by
    exact tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding Complex.isClosedEmbedding_intCast
  have ht : Tendsto (fun w : ℤ => ‖z/(w:ℂ)‖) cofinite (𝓝 0) := by
    simp only [norm_div]
    exact tendsto_const_nhds.div_atTop htop
  have ht' : Tendsto (fun w : ℤ => ‖(a:ℂ)*(z/(w:ℂ))‖) cofinite (𝓝 0) := by
    simpa only [norm_mul,mul_zero] using ht.const_mul ‖(a:ℂ)‖
  have hu := ht.eventually_le_const (by norm_num : (0:ℝ)<1/2)
  have hv := ht'.eventually_le_const (by norm_num : (0:ℝ)<1/2)
  have hsu : ∀ᶠ w : ℤ in cofinite, 3*R*‖z/(w:ℂ)‖ ≤ 1 :=
    ((ht.const_mul (3*R)).eventually_le_const (by simp))
  have hsv : ∀ᶠ w : ℤ in cofinite, 3*R*‖(a:ℂ)*(z/(w:ℂ))‖ ≤ 1 :=
    ((ht'.const_mul (3*R)).eventually_le_const (by simp))
  filter_upwards [hu,hv,hsu,hsv,htop.eventually_ge_atTop 1] with w h1 h2 h3 h4 hw
  intro s hs
  have hsR : ‖s‖ ≤ R := (hR₀ s hs).trans (le_max_left _ _)
  rw [← Complex.norm_intCast]
  apply (difference_bound (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hw)) hsR a h1 h2 h3 h4).trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact Real.rpow_le_rpow_of_exponent_le hw (by have := hK hs; change 3/4 < s.re at this; linarith)

def horizontal (a : ℕ) (z s : ℂ) := ∑' j : ℤ, difference a z j s

lemma horizontal_analytic (a : ℕ) (z : ℂ) : AnalyticOnNhd ℂ (horizontal a z) domain := by
  apply DifferentiableOn.analyticOnNhd _ domain_open
  apply (horizontal_locally a z).differentiableOn domain_open
  intro w s _
  unfold difference kernel
  fun_prop

lemma kernel_real (s : ℂ) (w : ℝ) :
    kernel s (w:ℂ)=(SignType.sign w:ℂ)/((|w|:ℝ):ℂ)^(2*s-1) := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have hp : 0 < -w := neg_pos.mpr hw
    rw [kernel,abs_of_neg hw,sign_neg hw,Complex.norm_real,Real.norm_eq_abs,abs_of_neg hw,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'),←Complex.ofReal_log hp.le,
      div_eq_mul_inv,←Complex.exp_neg]
    simp only [SignType.coe_neg,SignType.coe_one]
    rw [show -((Real.log (-w):ℂ)*(2*s-1)) = -2*s*(Real.log (-w):ℂ)+(Real.log (-w):ℂ) by ring,
      Complex.exp_add,←Complex.ofReal_exp,Real.exp_log hp]
    push_cast
    ring
  · simp [kernel]
  · rw [kernel,abs_of_pos hw,sign_pos hw,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'),←Complex.ofReal_log hw.le,
      div_eq_mul_inv,←Complex.exp_neg]
    simp only [SignType.coe_one]
    rw [show -((Real.log w:ℂ)*(2*s-1)) = -2*s*(Real.log w:ℂ)+(Real.log w:ℂ) by ring,
      Complex.exp_add,←Complex.ofReal_exp,Real.exp_log hw]
    ring

lemma shifted_hurwitz (x : ℝ) {s : ℂ} (hs : 1<s.re) :
    HasSum (fun j : ℤ => kernel s ((j:ℂ)+(x:ℂ))) (2*hurwitzZetaOdd x (2*s-1)) := by
  have h := (hasSum_int_hurwitzZetaOdd x (s:=2*s-1) (by simp [Complex.mul_re]; linarith)).mul_left (2:ℂ)
  apply h.congr_fun
  intro j
  rw [show (j:ℂ)+(x:ℂ)=((j+x:ℝ):ℂ) by push_cast; rfl,kernel_real]
  ring

end
end TunnellRankinEisenstein
end

section
/- The positive vertical rows of the central Rankin Eisenstein series recover the
quadratic ideal-counting theta series. -/
namespace TunnellRankinCotangent
open Complex Finset TunnellRankin TunnellTwistCharacter UpperHalfPlane
noncomputable section

lemma lambert (w : ℕ→ℤ) (hw : ∀ b, ‖(w b:ℂ)‖≤1) {r : ℂ} (hr : ‖r‖ < 1) :
    (∑' a : ℕ+, ∑' b : ℕ+, (w b : ℂ)*r^((a:ℕ)*(b:ℕ))) =
      ∑' m : ℕ, ((∑ e∈m.divisors, w e : ℤ) : ℂ)*r^m := by
  let F (x : ℕ+×ℕ+) := (w x.2:ℂ)*r^((x.1:ℕ)*(x.2:ℕ))
  have hsum : Summable F := by
    have h : Summable (fun x : ℕ+×ℕ+ => ‖r‖^((x.1:ℕ)*(x.2:ℕ))) := by
      simpa using (summable_prod_mul_pow 0 (r:=‖r‖) (by simpa using hr))
    apply h.of_norm_bounded
    intro x
    exact (norm_mul _ _).trans_le (by rw [norm_pow]; exact mul_le_of_le_one_left (by positivity) (hw _))
  change (∑' a : ℕ+, ∑' b : ℕ+, F (a,b)) = _
  have hS : Summable (fun x => F (sigmaAntidiagonalEquivProd x)) := sigmaAntidiagonalEquivProd.summable_iff.mpr hsum
  rw [← hsum.tsum_prod, ←sigmaAntidiagonalEquivProd.tsum_eq F, hS.tsum_sigma,
    ←tsum_pnat_eq_tsum_of_eq_zero (f:=fun m : ℕ => ((∑ e∈m.divisors, w e : ℤ):ℂ)*r^m) (by simp)]
  apply tsum_congr
  intro n
  rw [tsum_fintype]
  simp only [sigmaAntidiagonalEquivProd,F,Equiv.coe_fn_mk,divisorsAntidiagonalFactors,PNat.mk_coe,
    Nat.mem_divisorsAntidiagonal,Finset.univ_eq_attach,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_attach _ (fun p : ℕ×ℕ => (w p.2:ℂ)*r^(p.1*p.2)),
    Nat.sum_divisorsAntidiagonal' (fun x y => (w y:ℂ)*r^(x*y))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hi)]

def multiple (a : ℕ+) (z : ℍ) : ℍ :=
  ⟨(a.val:ℂ)*(z:ℂ), by simpa [Complex.mul_im] using z.im_pos⟩

lemma sum_positive_rows {d : ℕ} [NeZero d] (hd : d%8=3∧1<d) (hs : Squarefree d) (z : ℍ) :
    (∑' a : ℕ+, row (oddCharacter d) (multiple a z)) =
      (-2*Real.pi*Complex.I*gaussSum (oddCharacter d) ZMod.stdAddChar) * ser (fun m => (rAll d m:ℂ)) z := by
  have hw (b : ℕ) : ‖((jacobiSym b d:ℤ):ℂ)‖≤1 := by
    rcases jacobiSym.trichotomy (b:ℤ) d with h|h|h <;> rw [h] <;> norm_num
  have he (a : ℕ+) := row_qExpansion (oddCharacter_primitive (by omega) hs)
    (oddCharacter_quadratic d) (oddCharacter_ne_one (by omega)) (multiple a z)
  simp only [he,tsum_mul_left,oddCharacter_apply_nat]
  congr 1
  rw [ser,show Function.Periodic.qParam 1 z=q (z:ℂ) by simp [q,Function.Periodic.qParam]]
  refine Eq.trans ?_ (lambert (fun b => jacobiSym b d) hw (show ‖q z‖<1 from norm_exp_two_pi_I_lt_one _))
  apply tsum_congr
  intro a
  rw [←tsum_pnat_eq_tsum_of_eq_zero (f:=fun b : ℕ => (jacobiSym b d:ℂ)*q (multiple a z)^b)
    (by simp [jacobiSym.zero_left (show 1<d by omega)])]
  apply tsum_congr
  intro b
  congr 1
  change (exp (_*((a.val:ℂ)*(z:ℂ))))^b.val = (exp (_*(z:ℂ)))^(a.val*b.val)
  simp only [← Complex.exp_nat_mul,Nat.cast_mul]
  congr 1
  ring

end
end TunnellRankinCotangent
end

section
/- The explicit central specialization of the Rankin Eisenstein lattice. -/
namespace TunnellRankinEisenstein
open Complex TunnellCMRegularized TunnellRankin TunnellRankinCotangent Finset Set TunnellTwistCharacter
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology

noncomputable section

def coord (k : ℕ) (z : ℍ) (c : ℤ) : ℂ := (c:ℂ)*((k:ℂ)*(z:ℂ))
def offset {N : ℕ} (r : ZMod N) : ℂ := (r.val:ℂ)/N

def centralIndex (k : ℕ) [NeZero k] (z : ℍ) : ℤ×ℤ ≃ (periods k z).lattice :=
  (Equiv.prodComm ℤ ℤ).trans (periods k z).latticeEquivProd.symm.toEquiv

lemma centralIndex_val (k : ℕ) [NeZero k] (z : ℍ) (p : ℤ×ℤ) :
    (centralIndex k z p:ℂ)=(p.2:ℂ)+(p.1:ℂ)*((k:ℂ)*conj (z:ℂ)) := by
  change ((periods k z).latticeEquivProd.symm (p.2,p.1):ℂ)=_
  rw [PeriodPair.latticeEquiv_symm_apply]
  simp [periods]

lemma difference_index {N k : ℕ} [NeZero N] [NeZero k] (z : ℍ) (r : ZMod N) (p : ℤ×ℤ) :
    difference (aux N) (offset r) (centralIndex k z p) 1 =
      centralFiber (aux N) (coord k z p.1) (offset r) p.2 := by
  rw [centralIndex_val]
  simp only [difference,kernel_one,centralFiber,coord,offset,map_inv₀,map_add,map_mul,map_div₀,
    map_intCast,map_natCast,Complex.conj_conj]
  abel_nf

lemma indexed_hasSum {N k : ℕ} [NeZero N] [NeZero k] (z : ℍ) (r : ZMod N) :
    HasSum (fun p : ℤ×ℤ => centralFiber (aux N) (coord k z p.1) (offset r) p.2)
      (regularized (periods k z) (aux N) (offset r) 1) := by
  have h := (centralIndex k z).hasSum_iff.mpr
    ((regularized_summable (periods k z) (aux N) (offset r)).summable
      (show (1:ℂ)∈domain by norm_num [domain])).hasSum
  exact h.congr_fun (fun p => (difference_index z r p).symm)

lemma aux_offset {N : ℕ} [NeZero N] (r : ZMod N) :
    (aux N:ℂ)*offset r=offset r+(r.val:ℂ) := by
  have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  unfold aux offset
  push_cast
  field_simp [hN]
  ring

lemma coord_im {k : ℕ} [NeZero k] (z : ℍ) {c : ℤ} (hc : c≠0) :
    (coord k z c).im≠0 := by
  simp [coord,Complex.mul_im,hc,NeZero.ne k,z.im_pos.ne']

lemma offset_im {N : ℕ} (r : ZMod N) : (offset r).im=0 := by
  simp only [offset,Complex.div_im,Complex.natCast_im,mul_zero,zero_mul,sub_zero,zero_div]

lemma offset_mem {N : ℕ} [NeZero N] (r : ZMod N) (hr : r≠0) : offset r∈integerComplement := by
  rintro ⟨b,hb⟩
  have hN : (0:ℝ)<N := Nat.cast_pos.mpr (NeZero.pos N)
  unfold offset at hb
  have h : (b:ℝ)=(r.val:ℝ)/N := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_intCast,Complex.ofReal_div,Complex.ofReal_natCast] using hb
  have h1 : (0:ℝ)<(b:ℝ) := by rw [h]; exact div_pos (Nat.cast_pos.mpr (ZMod.val_pos.mpr hr)) hN
  have h2 : (b:ℝ)<1 := by rw [h,div_lt_one hN]; exact_mod_cast r.val_lt
  have e1 : 0<b := by exact_mod_cast h1
  have e2 : b<1 := by exact_mod_cast h2
  omega

lemma critical_fiber_row {N k : ℕ} [NeZero N] [NeZero k] (z : ℍ) (r : ZMod N) (c : ℤ) :
    ∑' j : ℤ, centralFiber (aux N) (coord k z c) (offset r) j =
      ((aux N:ℂ)^2-(aux N:ℂ))*(cotValue (coord k z c+offset r)-cotValue (coord k z c)) := by
  by_cases hr : r=0
  · subst r
    simp [offset,centralFiber]
  let t := coord k z c
  have ht : t=0 ∨ t∈integerComplement := by
    by_cases hc : c=0
    · simp [t,coord,hc]
    · right; rintro ⟨b,hb⟩
      exact coord_im z hc (by simpa using (congrArg Complex.im hb).symm)
  have hx : t+offset r∈integerComplement := by
    by_cases hc : c=0
    · simpa [t,coord,hc] using offset_mem r hr
    · rintro ⟨b,hb⟩; exact coord_im z hc (by simpa [t,offset_im] using (congrArg Complex.im hb).symm)
  have hx' : t+(aux N:ℂ)*offset r∈integerComplement := by
    rw [aux_offset,←add_assoc]
    simpa using (add_intCast_mem_integerComplement (r.val:ℤ)).mpr hx
  change (∑' j : ℤ, centralFiber (aux N) t (offset r) j) = _
  rw [critical_fiber _ _ _ ht (.inr hx) (.inr hx') ((indexed_hasSum z r).summable.prod_factor c),
    aux_offset,←add_assoc,cotValue_add_nat]
  ring

theorem regular_rows {N k : ℕ} [NeZero N] [NeZero k] {χ : DirichletCharacter ℂ N} (hnt : χ≠1) (z : ℍ) :
    HasSum (fun c : ℤ => row χ (coord k z c)) (regular N k χ z 1) := by
  classical
  let A := (aux N:ℂ)^2-(aux N:ℂ)
  have hA : A≠0 := aux_ne N
  have hh (r : ZMod N) := (indexed_hasSum (k:=k) z r).prod_fiberwise
    (fun c => ((indexed_hasSum (k:=k) z r).summable.prod_factor c).hasSum)
  have he := hasSum_sum (fun r (_ : r∈(univ:Finset (ZMod N))) => (hh r).mul_left (χ r))
  have h := he.mul_right A⁻¹
  change HasSum _ ((∑ r : ZMod N, χ r * regularized (periods k z) (aux N) (offset r) 1)*A⁻¹)
  apply h.congr_fun
  intro c
  simp only [critical_fiber_row]
  have h0 := χ.sum_eq_zero_of_ne_one hnt
  change (∑ r,χ r*cotValue (coord k z c+offset r))=
    (∑ r,χ r*(A*(cotValue (coord k z c+offset r)-cotValue (coord k z c))))*A⁻¹
  simp_rw [show ∀ b u v : ℂ,b*(A*(u-v))=A*(b*u-b*v) by intros; ring]
  rw [←mul_sum,sum_sub_distrib,←sum_mul,h0,zero_mul,sub_zero]
  field_simp
lemma row_neg {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.Odd) (x : ℂ) :
    row χ (-x)=row χ x := by
  classical
  have hc (y : ℂ) : cotValue (-y)= -cotValue y := by simp [cotValue,Complex.cot,div_neg]
  change (∑ r,χ r*cotValue (-x+offset r))=∑ r,χ r*cotValue (x+offset r)
  apply Fintype.sum_equiv (Equiv.neg _) _ _
  intro r
  simp only [Equiv.neg_apply,hχ.eval_neg]
  by_cases hr : r=0
  · subst r; simp [offset,hc]
  · haveI : NeZero r := ⟨hr⟩
    have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
    have he : x+offset (-r) = -(-x+offset r)+(1:ℕ) := by
      simp only [offset,ZMod.val_neg_of_ne_zero,Nat.cast_sub r.val_lt.le,Nat.cast_one]
      field_simp
      ring
    rw [he,cotValue_add_nat,hc,neg_mul_neg]

/- The normalized Eisenstein lattice specializes at the central point to the quadratic
ideal-counting theta series, with an explicit finite cotangent constant. -/
theorem regular_one {d k : ℕ} [NeZero d] [NeZero k] (hd : d%8=3∧1<d) (hs : Squarefree d) (z : ℍ) :
    let χ := oddCharacter d
    regular d k χ z 1 = row χ 0 +
      (-4*Real.pi*Complex.I*gaussSum χ ZMod.stdAddChar)*
        ser (fun m => (rAll d m:ℂ)) (multiple ⟨k,NeZero.pos k⟩ z) := by
  let χ := oddCharacter d
  have hodd : χ.Odd := oddCharacter_odd (by omega)
  have hnt : χ≠1 := oddCharacter_ne_one (by omega)
  have h := regular_rows (k:=k) hnt z
  have he : Function.Even (fun c : ℤ => row χ (coord k z c)) := by
    intro c
    simp only [coord,Int.cast_neg,neg_mul,row_neg hodd]
  change regular _ k χ z 1 = row χ 0 + (-4*Real.pi*Complex.I*gaussSum χ ZMod.stdAddChar)*
    ser (fun m => (rAll d m:ℂ)) (multiple (⟨k,NeZero.pos k⟩ : ℕ+) z)
  rw [←h.tsum_eq,tsum_int_eq_zero_add_two_mul_tsum_pnat he h.summable]
  have hz (n : ℕ+) : coord k z n.val=(multiple n (multiple ⟨k,NeZero.pos k⟩ z):ℂ) := by simp [coord,multiple]
  have hh : (∑' n : ℕ+,row χ (coord k z (n.val:ℤ))) = _ := (tsum_congr (fun n : ℕ+ => congrArg (row χ) (hz n))).trans (sum_positive_rows hd hs (multiple (⟨k,NeZero.pos k⟩ : ℕ+) z))
  rw [hh]
  simp only [coord,Int.cast_zero,zero_mul,χ]
  ring

end
end TunnellRankinEisenstein
end

section
/- The exact Dirichlet L-value of the constant term of the Rankin Eisenstein family. -/
namespace TunnellRankinEisenstein
open Complex TunnellCMRegularized TunnellRankinCotangent HurwitzZeta Filter Set Finset
open scoped ComplexConjugate Topology

noncomputable section

lemma horizontal_large {a : ℕ} {x : ℝ} {m : ℤ} (hx : (a:ℝ)*x=x+(m:ℝ)) {s : ℂ} (hs : 1<s.re) :
    horizontal a x s=((a:ℂ)^2-(a:ℂ))*(2*hurwitzZetaOdd x (2*s-1)) := by
  have hh := shifted_hurwitz x hs
  have h0 : HasSum (fun j : ℤ => kernel s j) 0 := by
    have hz : hurwitzZetaOdd 0 (2*s-1)=0 := by
      have h := hurwitzZetaOdd_neg 0 (2*s-1)
      simp only [neg_zero] at h
      linear_combination h/2
    simpa [hz] using shifted_hurwitz 0 hs
  have hax : (a:ℂ)*(x:ℂ)=(x:ℂ)+(m:ℂ) := by exact_mod_cast hx
  have hh' := (Equiv.addRight m).hasSum_iff.mpr hh
  have hm : HasSum (fun j : ℤ => kernel s ((j:ℂ)+(a:ℂ)*(x:ℂ))) (2*hurwitzZetaOdd x (2*s-1)) := by
    apply hh'.congr_fun
    intro j
    rw [hax]
    simp [add_comm,add_assoc,add_left_comm]
  have H := (((hh.sub h0).mul_left ((a:ℂ)^2)).sub ((hm.sub h0).mul_left (a:ℂ))).tsum_eq
  unfold horizontal
  simpa only [difference,sub_zero,sub_mul] using H

lemma horizontal_eq {a : ℕ} {x : ℝ} {m : ℤ} (hx : (a:ℝ)*x=x+(m:ℝ)) :
    horizontal a x 1=((a:ℂ)^2-(a:ℂ))*(2*hurwitzZetaOdd x 1) := by
  let G (s : ℂ) := ((a:ℂ)^2-(a:ℂ))*(2*hurwitzZetaOdd x (2*s-1))
  have hG : AnalyticOnNhd ℂ G domain := by
    apply analyticOnNhd_const.mul
    apply analyticOnNhd_const.mul
    intro s _
    exact ((differentiable_hurwitzZetaOdd x).analyticAt _).comp (by fun_prop)
  have he : EqOn (horizontal a x) G domain :=
    (horizontal_analytic _ _).eqOn_of_preconnected_of_eventuallyEq hG
      (convex_halfSpace_re_gt _).isPreconnected (by norm_num [domain] : (2:ℂ)∈domain) (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (1:ℝ)<(2:ℂ).re by norm_num)] with s hs
        exact horizontal_large hx hs)
  convert he (by norm_num [domain] : (1:ℂ)∈domain) using 1
  dsimp [G]
  norm_num

lemma cot_offset {N : ℕ} [NeZero N] (r : ZMod N) :
    cotValue (offset r)=2*hurwitzZetaOdd (ZMod.toAddCircle r) 1 := by
  let x : ℝ := (r.val:ℝ)/N
  have hx : (aux N:ℝ)*x=x+(r.val:ℤ) := by
    have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
    dsimp [aux,x]
    push_cast
    field_simp
    ring
  have H := horizontal_eq hx
  have he : (x:ℂ)=offset r := by simp only [x,offset,Complex.ofReal_div,Complex.ofReal_natCast]
  rw [he] at H
  have t := critical_fiber_row (k:=1) UpperHalfPlane.I r 0
  have h (j : ℤ) : difference (aux N) (offset r) j 1=centralFiber (aux N) 0 (offset r) j := by
    simpa [centralIndex_val,coord] using difference_index (k:=1) UpperHalfPlane.I r (0,j)
  simp only [horizontal,h] at H
  have h0 : cotValue 0=0 := by simp [cotValue,Complex.cot]
  simp only [coord,Int.cast_zero,zero_mul,zero_add,h0,sub_zero] at t
  rw [t] at H
  rw [ZMod.toAddCircle_apply]
  exact mul_left_cancel₀ (aux_ne N) H

lemma constant_L {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (ho : χ.Odd) :
    row χ 0=2*(N:ℂ)*χ.LFunction 1 := by
  have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  change (∑ r,χ r*cotValue (0+offset r))=_
  simp only [zero_add,cot_offset,DirichletCharacter.LFunction,ZMod.LFunction_def_odd ho.to_fun,
    Complex.cpow_neg_one]
  simp_rw [show ∀ a b : ℂ,a*(2*b)=2*(a*b) by intros; ring,←mul_sum]
  field_simp


end
end TunnellRankinEisenstein
end

section
/- Boundary values of the conductor-32 primitive at all rational cusps. -/

namespace TunnellFricke

open Complex Function Filter Set
open UpperHalfPlane hiding I
open scoped Topology

noncomputable def height (r : ℝ) (z : ℂ) : ℝ := z.im / normSq (z-r)

noncomputable def cusp (r : ℝ) : Filter ℂ := comap (height r) atTop

lemma eventually_upper (r : ℝ) : ∀ᶠ z in cusp r, 0<z.im := by
  filter_upwards [(tendsto_comap (f:=height r) (x:=atTop)).eventually (eventually_gt_atTop 0)] with z hz
  exact (div_pos_iff.mp hz).elim (fun h => h.1) (fun h => False.elim ((normSq_nonneg _).not_gt h.2))

lemma W_im (z : ℂ) : (W z).im = height 0 z / 2 := by
  simp [W,height,Complex.div_im,Complex.mul_im,Complex.normSq_mul,pow_two]
  ring

lemma height_add (r t : ℝ) (z : ℂ) : height (r+t) (z+t) = height r z := by
  simp [height,add_sub_add_right_eq_sub]

lemma height_W (r : ℝ) (hr : r≠0) (z : ℂ) (hz : 0<z.im) :
    height (-1/(2*r)) (W z) = 2*r^2*height r z := by
  have hz0 := ne_zero (⟨z,hz⟩:ℍ)
  have hrC : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have hz' : z-(r:ℂ)≠0 := by
    intro he
    have e := congrArg Complex.im (sub_eq_zero.mp he)
    simp at e
    linarith
  have dif : W z - ((-1/(2*r):ℝ):ℂ) = (z-r)/(2*z*r) := by
    unfold W
    push_cast
    field_simp
    ring
  rw [height,W_im,dif,normSq_div,height,height]
  simp only [ofReal_zero,sub_zero,map_mul,normSq_ofReal]
  field_simp [Complex.normSq_eq_zero.not.mpr hz0,Complex.normSq_eq_zero.not.mpr hz',hr]
  norm_num [normSq_apply]
  <;> ring

lemma move_W (r : ℝ) (hr : r≠0) : Tendsto W (cusp r) (cusp (-1/(2*r))) := by
  apply tendsto_comap_iff.mpr
  apply Tendsto.congr' _ (tendsto_comap (f:=height r) (x:=atTop) |>.const_mul_atTop (show 0<2*r^2 by positivity))
  filter_upwards [eventually_upper r] with z hz
  exact (height_W r hr z hz).symm

lemma move_add (r t : ℝ) : Tendsto (fun z : ℂ => z+t) (cusp r) (cusp (r+t)) := by
  apply tendsto_comap_iff.mpr
  exact tendsto_comap.congr (fun z => (height_add r t z).symm)

lemma move_zero : Tendsto W (cusp 0) (comap Complex.im atTop) := by
  apply tendsto_comap_iff.mpr
  exact ((tendsto_comap (f:=height 0) (x:=atTop)).atTop_mul_const (by norm_num : (0:ℝ)<2⁻¹)).congr (fun z => by simp [Function.comp_def,W_im,div_eq_mul_inv])

noncomputable def gi : GaussianInt := ⟨0,1⟩
lemma coe_gi : (gi:ℂ) = I := by simp [gi,GaussianInt.toComplex_def]

def Bound (J : ℂ → ℂ) (C : ℂ) (x : ℚ) (a : GaussianInt) : Prop :=
  Tendsto J (cusp x) (𝓝 ((a:ℂ)*C))

theorem cusp_rules {J : ℂ → ℂ} {C : ℂ}
    (h0 : Tendsto J (comap Complex.im atTop) (𝓝 0))
    (hT : ∀ z, 0<z.im → J (z+1) = I*J z)
    (hW : ∀ z, 0<z.im → J (W z) = C-J z) :
    Bound J C 0 1 ∧
    (∀ x a, Bound J C x a → Bound J C (x+1) (gi*a)) ∧
    (∀ x a, Bound J C x a → Bound J C (x-1) (-gi*a)) ∧
    (∀ x, x≠0 → ∀ a, Bound J C x a → Bound J C (-1/(2*x)) (1-a)) := by
  unfold Bound
  refine ⟨?_,?_,?_,?_⟩
  · simp only [map_one,one_mul,Rat.cast_zero]
    have ht := tendsto_const_nhds (x:=C) |>.sub (h0.comp move_zero)
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_upper 0] with z hz
    simp [Function.comp_def,hW z hz]
  · intro x a ha
    simp only [Rat.cast_add,Rat.cast_one,map_mul,coe_gi,mul_assoc]
    have ht := move_add ((x:ℝ)+1) (-1)
    simp only [add_neg_cancel_right] at ht
    apply (ha.comp ht |>.const_mul I).congr'
    filter_upwards [eventually_upper ((x:ℝ)+1)] with z hz
    have he := hT (z-1) (by simpa using hz)
    simpa [Function.comp_def,sub_eq_add_neg] using he.symm
  · intro x a ha
    simp only [Rat.cast_sub,Rat.cast_one,map_mul,map_neg,coe_gi,mul_assoc]
    have ht := move_add ((x:ℝ)-1) 1
    simp only [sub_add_cancel] at ht
    apply (ha.comp ht |>.const_mul (-I)).congr'
    filter_upwards [eventually_upper ((x:ℝ)-1)] with z hz
    change (-I)*J (z+(1:ℝ)) = J z
    simp [hT z hz,← mul_assoc]
  · intro x hx a ha
    have hr : (x:ℝ) ≠ 0 := by exact_mod_cast hx
    have ht := move_W (-1/(2*(x:ℝ))) (by positivity)
    rw [show -1 / (2 * (-1/(2*(x:ℝ)))) = x by field_simp] at ht
    simp only [Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,map_sub,map_one,sub_mul,one_mul]
    apply (tendsto_const_nhds (x:=C) |>.sub (ha.comp ht)).congr'
    filter_upwards [eventually_upper (-1/(2*(x:ℝ)))] with z hz
    simp [Function.comp_def,hW z hz]

end TunnellFricke
end

section
/- The normalized conductor-32 cusp symbol by the nearest-integer Euclidean algorithm. -/

namespace TunnellCuspEuclid

open TunnellFricke

def iunit : GaussianInt := ⟨0,1⟩

def rot (k : ℤ) : GaussianInt :=
  if k%4=0 then 1 else if k%4=1 then iunit else if k%4=2 then -1 else -iunit

lemma rot_succ (k : ℤ) : rot (k+1)=iunit*rot k := by
  unfold rot
  split_ifs <;> first | decide | omega

lemma rot_pred (k : ℤ) : rot (k-1)=(-iunit)*rot k := by
  unfold rot
  split_ifs <;> first | decide | omega

def symbolAux : ℕ → ℤ → ℕ → GaussianInt
  | 0, _, _ => 1
  | fuel+1, a, d =>
    let r := a.bmod d
    rot (a.bdiv d) * (if r=0 then 1 else if 2*r=-(d:ℤ) then 1-iunit else
      1-symbolAux fuel (if 0≤r then -(d:ℤ) else (d:ℤ)) (2*r.natAbs))

def symbol (a : ℤ) (d : ℕ) := symbolAux d a d

lemma symbol_rules (B : ℚ → GaussianInt → Prop) (h0 : B 0 1)
    (hp : ∀ x a, B x a → B (x+1) (iunit*a)) (hm : ∀ x a, B x a → B (x-1) (-iunit*a))
    (hw : ∀ x, x≠0 → ∀ a, B x a → B (-1/(2*x)) (1-a)) (a : ℤ) (d : ℕ) (hd : 0<d) :
    B ((a:ℚ)/d) (symbol a d) := by
  have ht (x : ℚ) (b : GaussianInt) (hb : B x b) (k : ℤ) : B (x+k) (rot k*b) := by
    induction k using Int.induction_on with
    | zero => simpa [rot] using hb
    | succ i ih => simpa [rot_succ,Int.cast_add,add_assoc,mul_assoc] using hp _ _ ih
    | pred i ih =>
      rw [rot_pred]
      simpa [Int.cast_sub,sub_eq_add_neg,add_assoc,mul_assoc] using hm _ _ ih
  suffices all : ∀ (fuel d : ℕ) (a : ℤ), 0<d → d≤fuel → B ((a:ℚ)/d) (symbolAux fuel a d) from all d d a hd le_rfl
  intro fuel
  induction fuel with
  | zero => intro d a hd h; omega
  | succ n ih =>
    intro d a hd hdn
    let r := a.bmod d
    have hr := (Int.bmod_eq_iff (a:=a) hd).mp (rfl : a.bmod d=r)
    have hdq : (d:ℚ) ≠ 0 := by positivity
    have eqr : (a:ℚ)/d = (r:ℚ)/d + (a.bdiv d:ℚ) := by
      field_simp
      exact_mod_cast (Int.bmod_add_bdiv a d).symm
    rw [eqr]
    unfold symbolAux
    apply ht
    change B ((r:ℚ)/d) (if r=0 then 1 else if 2*r=-(d:ℤ) then 1-iunit else _)
    by_cases h0r : r=0
    · simpa [h0r] using h0
    rw [if_neg h0r]
    by_cases he : 2*r=-(d:ℤ)
    · rw [if_pos he]
      have e : (r:ℚ)/d = -1/2 := by
        have hh : 2*(r:ℚ) = -(d:ℚ) := by exact_mod_cast he
        field_simp
        linarith
      rw [e]
      simpa using hw 1 one_ne_zero _ (by simpa using hp _ _ h0)
    · rw [if_neg he]
      have hsmall : 2*r.natAbs<d := by omega
      have hpos : 0<2*r.natAbs := by omega
      have hrq : (r:ℚ)≠0 := by exact_mod_cast h0r
      split_ifs with hsign
      · have ee : (r.natAbs:ℚ)=r := by
          have e : (r.natAbs:ℤ)=r := by omega
          simpa only [Int.cast_natCast] using congrArg (fun a:ℤ => (a:ℚ)) e
        have hh := ih _ (-(d:ℤ)) hpos (by omega)
        rw [Nat.cast_mul,Nat.cast_two,ee,Int.cast_neg,Int.cast_natCast] at hh
        convert hw _ (div_ne_zero (neg_ne_zero.mpr hdq) (mul_ne_zero (by norm_num) hrq)) _ hh using 1 <;> field_simp <;> ring
      · have ee : (r.natAbs:ℚ) = -r := by
          have e : (r.natAbs:ℤ) = -r := by omega
          simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun a:ℤ => (a:ℚ)) e
        have hh := ih _ (d:ℤ) hpos (by omega)
        rw [Nat.cast_mul,Nat.cast_two,ee,Int.cast_natCast] at hh
        convert hw _ (div_ne_zero hdq (mul_ne_zero (by norm_num) (neg_ne_zero.mpr hrq))) _ hh using 1 <;> field_simp <;> ring

open Complex Filter
open scoped Topology

theorem cusp_value {J : ℂ → ℂ} {C : ℂ}
    (h0 : Tendsto J (comap Complex.im atTop) (𝓝 0))
    (hT : ∀ z, 0<z.im → J (z+1) = I*J z)
    (hW : ∀ z, 0<z.im → J (W z) = C-J z) (a : ℤ) (d : ℕ) (hd : 0<d) :
    Bound J C ((a:ℚ)/d) (symbol a d) ∧ Bound J C (-((a:ℚ)/d)) (star (symbol a d)) := by
  obtain ⟨hz,hp,hm,hw⟩ := cusp_rules h0 hT hW
  have hi : star iunit = -iunit := rfl
  apply symbol_rules (fun x g => Bound J C x g ∧ Bound J C (-x) (star g)) _ _ _ _ a d hd
  · exact ⟨hz,by simpa using hz⟩
  · rintro x g ⟨hb,he⟩
    exact ⟨hp _ _ hb,by simpa only [neg_add_rev,neg_add,neg_one_mul,star_mul,hi,show gi=iunit from rfl,neg_neg,star_neg,mul_comm,add_comm,sub_eq_add_neg] using hm (-x) (star g) he⟩
  · rintro x g ⟨hb,he⟩
    exact ⟨hm _ _ hb,by simpa only [neg_add_rev,neg_add,neg_one_mul,star_mul,hi,show gi=iunit from rfl,neg_neg,star_neg,mul_comm,add_comm,sub_eq_add_neg] using hp (-x) (star g) he⟩
  · rintro x hx g ⟨hb,he⟩
    exact ⟨hw _ hx _ hb,by simpa [div_eq_mul_inv] using hw (-x) (neg_ne_zero.mpr hx) _ he⟩

end TunnellCuspEuclid
end

section
/- The integer bottom row and its residue-class parametrization in the weight-one
Rankin Eisenstein family. -/
namespace TunnellRankinEisenstein
open Complex TunnellCMRegularized Filter Set Finset
open UpperHalfPlane hiding I
open scoped Topology ComplexConjugate
noncomputable section

def combine (N : ℕ) [NeZero N] : ZMod N × (ℤ×ℤ) ≃ ℤ×ℤ :=
  (Equiv.prodAssoc _ _ _).symm.trans <|
    (((Equiv.prodComm _ _).trans <| ((Equiv.refl ℤ).prodCongr (ZMod.finEquiv N).symm.toEquiv).trans
      (Int.divModEquiv N).symm).prodCongr (Equiv.refl ℤ)).trans (Equiv.prodComm _ _)

lemma combine_apply (N : ℕ) [NeZero N] (r : ZMod N) (j c : ℤ) :
    combine N (r,j,c) = (c,j*(N:ℤ)+(r.val:ℤ)) := by
  change (c,(Int.divModEquiv N).symm (j,(ZMod.finEquiv N).symm r))=_
  rw [Int.divModEquiv_symm_apply]
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

def coordSum {N k : ℕ} [NeZero N] [NeZero k] (z : ℍ) (r : ZMod N) (s : ℂ) (p : ℤ×ℤ) :=
  kernel s ((p.1:ℂ)+(p.2:ℂ)*((k:ℂ)*conj (z:ℂ))+offset r)

lemma coordinate_summable {N k : ℕ} [NeZero N] [NeZero k] (z : ℍ) (r : ZMod N) {s : ℂ} (hs : 3/2<s.re) :
    Summable (coordSum (k:=k) z r s) := by
  let e := (periods k z).latticeEquivProd.symm.toEquiv
  have h := e.summable_iff.mpr (shifted_summable (periods k z) (offset r) s hs)
  apply h.congr
  intro p
  change kernel s (((periods k z).latticeEquivProd.symm p:ℂ)+offset r)=_
  rw [PeriodPair.latticeEquiv_symm_apply]
  simp [periods,coordSum]

def physicalTerm {N k : ℕ} (χ : DirichletCharacter ℂ N) (z : ℍ) (s : ℂ) (p : ℤ×ℤ) :=
  χ (p.2:ZMod N)*kernel s ((N:ℂ)*k*p.1*conj (z:ℂ)+(p.2:ℂ))

lemma physical_lattice {N k : ℕ} [NeZero N] [NeZero k] (χ : DirichletCharacter ℂ N) (z : ℍ)
    {s : ℂ} (hs : 3/2<s.re) : HasSum (physicalTerm (k:=k) χ z s)
      (kernel s (N:ℂ)*regular N k χ z s) := by
  let F (p : ZMod N × (ℤ×ℤ)) := kernel s (N:ℂ)*χ p.1*coordSum (k:=k) z p.1 s p.2
  have hsum : Summable F := by
    apply Summable.of_norm
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    exact ⟨fun r => (((coordinate_summable (k:=k) z r hs).mul_left (kernel s (N:ℂ)*χ r)).norm),(hasSum_fintype _).summable⟩
  apply (combine N).hasSum_iff.mp
  have hh : ∑' p,F p = kernel s (N:ℂ)*regular N k χ z s := by
    rw [hsum.tsum_prod,tsum_fintype,regular_large _ _ _ _ hs,mul_sum]
    apply sum_congr rfl
    intro r _
    simp [F,coordSum,offset,tsum_mul_left,mul_assoc]
  rw [←hh]
  apply hsum.hasSum.congr_fun
  rintro ⟨r,j,c⟩
  change physicalTerm (k:=k) χ z s (combine N (r,j,c))=_
  rw [combine_apply]
  have he : ((j*(N:ℤ)+(r.val:ℤ):ℤ):ZMod N)=r := by push_cast; simp
  simp only [physicalTerm,he,F,coordSum,offset,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [mul_comm (kernel s (N:ℂ)) (χ r),mul_assoc (χ r),←kernel_mul]
  congr 2
  have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  field_simp
  ring

end
end TunnellRankinEisenstein
end

section
/- The modular transformation of the actual regularized Eisenstein family. -/
namespace TunnellRankinEisenstein
open Complex TunnellCMRegularized Matrix MatrixGroups CongruenceSubgroup ModularGroup Set Filter
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology
noncomputable section

def rowMove (L a b c e : ℤ) (h : a*e-L*b*c=1) : (ℤ×ℤ) ≃ (ℤ×ℤ) where
  toFun p := (a*p.1+c*p.2,L*b*p.1+e*p.2)
  invFun p := (e*p.1-c*p.2,-L*b*p.1+a*p.2)
  left_inv p := by ext <;> dsimp <;> first | linear_combination p.1*h | linear_combination p.2*h
  right_inv p := by ext <;> dsimp <;> first | linear_combination p.1*h | linear_combination p.2*h

lemma height_kernel {y : ℝ} (hy : 0<y) {j : ℂ} (hj : j≠0) (s : ℂ) :
    ((y/‖j‖^2:ℝ):ℂ)^(s-1) = (y:ℂ)^(s-1)*(j*kernel s (conj j)) := by
  have hu := norm_pos_iff.mpr hj
  have hn : (‖j‖:ℂ)≠0 := ofReal_ne_zero.mpr hu.ne'
  rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg hy.le (sq_nonneg _) (s-1),
    kernel,Complex.norm_conj,←mul_assoc j,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  have h : ((‖j‖:ℂ)^2)^(s-1) = exp (((Real.log ‖j‖:ℝ):ℂ)*(2*(s-1))) := by
    rw [←Complex.ofReal_pow,Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_ne_zero 2 hu.ne')),
      ←Complex.ofReal_log (sq_nonneg _),Real.log_pow]
    push_cast
    congr 1
    ring
  rw [h,div_eq_mul_inv,←Complex.exp_neg]
  congr 1
  nth_rw 2 [←Real.exp_log hu]
  rw [Complex.ofReal_exp,←Complex.exp_nat_mul,←Complex.exp_add]
  congr 1
  ring

lemma scalar_reindex {α : Type*} (r : α ≃ α) (f g : α→ℂ) (a : ℂ)
    (h : ∀ x, a*f x=g (r x)) : a*(∑' x,f x)=∑' x,g x := by
  rw [← tsum_mul_left]
  exact (tsum_congr h).trans (r.tsum_eq g)

lemma scalar_action (u v J D K A B : ℂ) (h₁ : v=u*(J*K)) (h₂ : (D*K)*B=A) :
    D*(v*B) = J*(u*A) := by rw [h₁,←h₂]; ring

end
end TunnellRankinEisenstein
end

section
/- The physically normalized analytic Eisenstein family. -/
namespace TunnellRankinEisenstein
open Complex TunnellCMRegularized TunnellRankin TunnellRankinCotangent
open UpperHalfPlane hiding I

noncomputable section

def eisenstein {N k : ℕ} [NeZero N] [NeZero k] (χ : DirichletCharacter ℂ N) (z : ℍ) (s : ℂ) :=
    (z.im:ℂ)^(s-1) * kernel s (N:ℂ) * regular N k χ z s

lemma eisenstein_analytic {N k : ℕ} [NeZero N] [NeZero k] (χ : DirichletCharacter ℂ N) (z : ℍ) :
    AnalyticOnNhd ℂ (eisenstein (k:=k) χ z) domain := by
  intro s hs
  apply AnalyticAt.mul _ (regular_analytic N k χ z s hs)
  apply AnalyticAt.mul _ ((kernel_differentiable _).analyticAt _)
  have hp : (z.im:ℂ)≠0 := by exact_mod_cast z.im_pos.ne'
  apply Differentiable.analyticAt (f:=fun s : ℂ => (z.im:ℂ)^(s-1))
  exact (differentiable_id.sub_const 1).const_cpow (.inl hp)

end
end TunnellRankinEisenstein
end

section
namespace TunnellRankinEisenstein
open Complex TunnellCMRegularized Matrix MatrixGroups CongruenceSubgroup ModularGroup Set Filter
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology
noncomputable section

set_option maxHeartbeats 800000 in
lemma action_large {N k : ℕ} [NeZero N] [NeZero k] (χ : DirichletCharacter ℂ N) (z : ℍ)
    (g : SL(2,ℤ)) (hg : g∈Gamma0 (N*k)) {s : ℂ} (hs : 3/2<s.re) :
    χ (g 1 1:ZMod N)*eisenstein (k:=k) χ (g • z) s=denom g z*eisenstein (k:=k) χ z s := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  let a := g 0 0
  let b := g 0 1
  let e := g 1 1
  let L : ℤ := (N*k:ℕ)
  have hd : a*e-L*b*c=1 := by
    have H := g.property
    rw [Matrix.det_fin_two] at H
    dsimp [a,b,e,L]
    rw [hc,Nat.cast_mul] at H
    linear_combination H
  let R := rowMove L a b c e hd
  let J := denom g z
  have hJ : J≠0 := denom_ne_zero _ _
  have hHt : (((g • z).im:ℝ):ℂ)^(s-1) = (z.im:ℂ)^(s-1)*(J*kernel s (conj J)) := by
    rw [ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq]
    exact height_kernel z.im_pos hJ s
  have hR (p : ℤ×ℤ) :
      χ (e:ZMod N)*kernel s (conj J)*physicalTerm (k:=k) χ (g • z) s p =
        physicalTerm (k:=k) χ z s (R p) := by
    have he : ((R p).2:ZMod N) = (e:ZMod N)*(p.2:ZMod N) := by simp [R,rowMove,L]
    have H : (conj J)*((N:ℂ)*k*(p.1:ℂ)*conj ((g • z:ℍ):ℂ)+(p.2:ℂ)) =
        (N:ℂ)*k*((R p).1:ℂ)*conj (z:ℂ)+((R p).2:ℂ) := by
      have eJ : J=(g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ) := by simp [J,ModularGroup.denom_apply]
      have em : ((g • z:ℍ):ℂ)=((a:ℂ)*(z:ℂ)+(b:ℂ))/J := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply,eJ]
        simp [a,b]
      have hj' : conj J≠0 := by simpa using hJ
      rw [em,map_div₀]
      field_simp [hj']
      simp only [eJ,conj_ofReal,map_add,map_mul,map_intCast,map_natCast,R,rowMove,Equiv.coe_fn_mk,a,b,e,L,
        Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,hc]
      ring
    simp only [physicalTerm,he,map_mul]
    rw [←H,kernel_mul]
    ring
  have H := (physical_lattice (k:=k) χ (g • z) hs).tsum_eq
  have H' := (physical_lattice (k:=k) χ z hs).tsum_eq
  have hh := scalar_reindex R (physicalTerm (k:=k) χ (g • z) s) (physicalTerm (k:=k) χ z s)
    (χ (e:ZMod N)*kernel s (conj J)) hR
  have he := scalar_action ((z.im:ℂ)^(s-1)) ((((g • z).im:ℝ):ℂ)^(s-1)) J (χ (e:ZMod N))
    (kernel s (conj J)) (∑' p,physicalTerm (k:=k) χ z s p) (∑' p,physicalTerm (k:=k) χ (g • z) s p) hHt hh
  rw [H,H'] at he
  simpa only [eisenstein,mul_assoc] using he

theorem action {N k : ℕ} [NeZero N] [NeZero k] (χ : DirichletCharacter ℂ N) (z : ℍ)
    (g : SL(2,ℤ)) (hg : g∈Gamma0 (N*k)) :
    EqOn (fun s => χ (g 1 1:ZMod N)*eisenstein (k:=k) χ (g • z) s)
      (fun s => denom g z*eisenstein (k:=k) χ z s) domain := by
  apply (analyticOnNhd_const.mul (eisenstein_analytic _ _)).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const.mul (eisenstein_analytic _ _)) (convex_halfSpace_re_gt _).isPreconnected
    (z₀:=2) (by norm_num [domain])
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (3:ℝ)/2<(2:ℂ).re by norm_num)] with s hs
  exact action_large _ _ _ hg hs

end
end TunnellRankinEisenstein
end

section
/- The weight-one Eisenstein series of the Jacobi symbol modulo d with its class-number constant,
and the theta series of the order of conductor two. The two arithmetic inputs are the sign of
the Gauss sum and the class number formula in cotangent form. -/
namespace TunnellFullClassTheta
open Complex TunnellCMRegularized TunnellRankin TunnellRankinCotangent TunnellRankinEisenstein
open TunnellTwistCharacter Matrix MatrixGroups CongruenceSubgroup ModularGroup Set Filter
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology Classical
noncomputable section

/-- The points of the sphere of d with positive coordinates. -/
def massP (d : ℕ) : ℕ :=
  let b := Finset.Icc (-(d:ℤ)-1) ((d:ℤ)+1)
  let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(d:ℤ))
  (s.filter (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2)).card

def Inputs (d : ℕ) : Prop :=
  (∑ a∈Finset.range d, (jacobiSym a d:ℂ)*Complex.exp (2*Real.pi*Complex.I*a/d)=Complex.I*Real.sqrt d) ∧
  ∑ a∈Finset.range d, (jacobiSym a d:ℝ)*Real.cot (Real.pi*a/d)=2*Real.sqrt d*(massP d)/3

def thetaK (d : ℕ) (z : ℍ) : ℂ := (massP d:ℂ)/3+2*ser (fun m => (rAll d m:ℂ)) z

/-- The Eisenstein series at the multiple kz. -/
def dil (d k : ℕ) [NeZero k] (z : ℍ) : ℂ := thetaK d (multiple ⟨k,NeZero.pos k⟩ z)

def full (d : ℕ) (z : ℍ) : ℂ := dil d 1 z+2*dil d 4 z

def second (d : ℕ) (z : ℍ) : ℂ := dil d 16 z+2*dil d 32 z

variable {d : ℕ} (hsq : Squarefree d) (hd : d%8=3∧1<d) (hb : Inputs d)

include hd hb in
lemma gauss_value :
    haveI : NeZero d := ⟨by omega⟩
    gaussSum (oddCharacter d) ZMod.stdAddChar=I*(Real.sqrt d:ℂ) := by
  haveI : NeZero d := ⟨by omega⟩
  rw [←hb.1]
  unfold gaussSum
  refine Eq.trans ?_ (zmod_sum_range d (fun k : ℕ => (jacobiSym k d:ℂ)*Complex.exp (2*Real.pi*Complex.I*k/d)))
  apply Finset.sum_congr rfl
  intro j _
  have h := ZMod.stdAddChar_coe (N:=d) (j.val:ℤ)
  rw [Int.cast_natCast,ZMod.natCast_zmod_val] at h
  change oddCharacter d j*ZMod.stdAddChar j=(jacobiSym j.val d:ℂ)*Complex.exp (2*Real.pi*Complex.I*j.val/d)
  rw [h,Int.cast_natCast]
  rfl

include hd hb in
lemma row_zero :
    haveI : NeZero d := ⟨by omega⟩
    TunnellRankinCotangent.row (oddCharacter d) 0=2*Real.pi*(Real.sqrt d:ℂ)*((massP d:ℂ)/3) := by
  haveI : NeZero d := ⟨by omega⟩
  have h := congrArg (fun x : ℝ => (x:ℂ)) hb.2
  simp only [ofReal_sum,ofReal_mul,ofReal_intCast,ofReal_cot,ofReal_div,ofReal_natCast,ofReal_ofNat] at h
  have e (k : ℕ) : (jacobiSym k d:ℂ)*((Real.pi:ℂ)*Complex.cot (Real.pi*(0+(k:ℂ)/d))) =
      Real.pi*((jacobiSym k d:ℂ)*Complex.cot (Real.pi*k/d)) := by rw [zero_add,mul_div_assoc]; ring
  unfold TunnellRankinCotangent.row
  refine Eq.trans (zmod_sum_range d (fun k : ℕ => (jacobiSym k d:ℂ)*((Real.pi:ℂ)*Complex.cot (Real.pi*(0+(k:ℂ)/d))))) ?_
  simp only [e]
  rw [←Finset.mul_sum,h]
  ring

include hsq hd hb in
/- The Eisenstein family of the primitive character specializes to the series with the
class-number constant. -/
theorem dil_eisenstein (k : ℕ) [NeZero k] (z : ℍ) :
    haveI : NeZero d := ⟨by omega⟩
    eisenstein (k:=k) (oddCharacter d) z 1=(2*Real.pi/(Real.sqrt d:ℂ))*dil d k z := by
  haveI : NeZero d := ⟨by omega⟩
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hsq2 : (d:ℂ)=(Real.sqrt d:ℂ)^2 := by rw [←ofReal_pow,Real.sq_sqrt hd0.le]; simp
  have hne : (Real.sqrt d:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr hd0).ne'
  have hr := regular_one (k:=k) hd hsq z
  dsimp only at hr
  rw [eisenstein,sub_self,Complex.cpow_zero,one_mul,kernel_one,hr,row_zero hd hb,gauss_value hd hb,dil,thetaK]
  simp only [map_inv₀,map_pow,conj_ofReal,hsq2]
  have key : ∀ (s c S : ℂ), s≠0 →
      (s^2)⁻¹*(2*(Real.pi:ℂ)*s*c+(-4*(Real.pi:ℂ)*I*(I*s))*S) = 2*(Real.pi:ℂ)/s*(c+2*S) := by
    intro s c S hs
    have e : (-4*(Real.pi:ℂ)*I*(I*s)) = 4*Real.pi*s := by linear_combination (-4*(Real.pi:ℂ)*s)*I_sq
    rw [e]
    field_simp
    ring
  exact key _ _ _ hne

include hsq hd hb in
lemma dil_action (k : ℕ) [NeZero k] (z : ℍ) (g : SL(2,ℤ)) (hg : g∈Gamma0 (d*k)) :
    haveI : NeZero d := ⟨by omega⟩
    (oddCharacter d) (g 1 1:ZMod d)*dil d k (g • z)=denom g z*dil d k z := by
  haveI : NeZero d := ⟨by omega⟩
  have hh := action (k:=k) (oddCharacter d) z g hg (show (1:ℂ)∈domain by norm_num [domain])
  dsimp only at hh
  rw [dil_eisenstein hsq hd hb,dil_eisenstein hsq hd hb] at hh
  have hn : (2*Real.pi/(Real.sqrt d:ℂ))≠0 :=
    div_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      (by exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast (show 0<d by omega) : (0:ℝ)<d)).ne')
  apply mul_left_cancel₀ hn
  linear_combination hh

/- On integers the negative twist modulo 4d is the Jacobi symbol modulo d restricted to odd
arguments. -/
include hd in
lemma neg_int (n : ℤ) :
    haveI : NeZero d := ⟨by omega⟩
    negCharacter d (by omega) (n:ZMod (4*d)) = if Odd n then oddCharacter d (n:ZMod d) else 0 := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : NeZero (4*d) := ⟨by omega⟩
  let m := (n%((4*d:ℕ):ℤ)).toNat
  have hm : (m:ℤ)=n%((4*d:ℕ):ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (show 4*d≠0 by omega)))
  have e4 : (n:ZMod (4*d))=(m:ZMod (4*d)) := by
    rw [←Int.cast_natCast,hm,ZMod.intCast_mod]
  have e1 : (n:ZMod d)=(m:ZMod d) := by
    rw [←Int.cast_natCast (R:=ZMod d) m,hm]
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    refine ⟨-4*(n/((4*d:ℕ):ℤ)),?_⟩
    have h := Int.mul_ediv_add_emod n ((4*d:ℕ):ℤ)
    push_cast at h ⊢
    linear_combination h
  have ho : Odd n ↔ Odd m := by
    rw [←Int.odd_coe_nat,hm,Int.odd_iff,Int.odd_iff,
      Int.emod_emod_of_dvd n (⟨2*d,by push_cast; ring⟩ : (2:ℤ)∣((4*d:ℕ):ℤ))]
  rw [e4,e1,negCharacter_nat,oddCharacter_apply_nat]
  by_cases h : Odd m
  · rw [if_pos (ho.mpr h),negWeight_odd (by omega) h]
  · rw [if_neg (mt ho.mp h)]
    simp [negWeight,h]

include hd in
lemma neg_large (z : ℍ) {s : ℂ} (hs : 3/2<s.re) :
    haveI : NeZero d := ⟨by omega⟩
    haveI : NeZero (4*d) := ⟨by omega⟩
    eisenstein (k:=8) (negCharacter d (by omega)) z s =
      eisenstein (k:=32) (oddCharacter d) z s+kernel s 2*eisenstein (k:=16) (oddCharacter d) z s := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : NeZero (4*d) := ⟨by omega⟩
  let χ := oddCharacter d
  have h8 := physical_lattice (k:=8) (negCharacter d (by omega)) z hs
  have h32 := physical_lattice (k:=32) χ z hs
  have h16 := physical_lattice (k:=16) χ z hs
  let ι : ℤ×ℤ → ℤ×ℤ := fun p => (p.1,2*p.2)
  have hι : Function.Injective ι := by
    intro p q h
    simp only [ι,Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  let E (p : ℤ×ℤ) : ℂ := if Even p.2 then physicalTerm (k:=32) χ z s p else 0
  have hχ2 : χ ((2:ℤ):ZMod d)= -1 := by
    have h := oddCharacter_apply_nat d 2
    simp only [Nat.cast_ofNat] at h
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_mod_eight,hd.1] at h
    have h3 : ZMod.χ₈ ((3:ℕ):ZMod 8)= -1 := by decide
    rw [h3] at h
    simpa using h
  have hE : HasSum E ((-kernel s 2)*(kernel s (d:ℂ)*regular d 16 χ z s)) := by
    apply (hι.hasSum_iff (f:=E) ?_).mp
    · apply (h16.mul_left (-kernel s 2)).congr_fun
      intro p
      change E (p.1,2*p.2)= -kernel s 2*physicalTerm (k:=16) χ z s p
      have e : (d:ℂ)*((32:ℕ):ℂ)*((p.1:ℤ):ℂ)*conj (z:ℂ)+((2*p.2:ℤ):ℂ) =
          2*((d:ℂ)*((16:ℕ):ℂ)*((p.1:ℤ):ℂ)*conj (z:ℂ)+((p.2:ℤ):ℂ)) := by push_cast; ring
      simp only [E,if_pos (even_two_mul p.2),physicalTerm]
      rw [e,kernel_mul,show ((2*p.2:ℤ):ZMod d)=((2:ℤ):ZMod d)*((p.2:ℤ):ZMod d) by push_cast; rfl,
        map_mul,hχ2]
      ring
    · intro p hp
      by_cases he : Even p.2
      · exfalso
        apply hp
        obtain ⟨t,ht⟩ := he
        exact ⟨(p.1,t),Prod.ext rfl (by simp only [ι]; omega)⟩
      · simp only [E,if_neg he]
  have hp (p : ℤ×ℤ) : physicalTerm (k:=8) (negCharacter d (by omega)) z s p =
      physicalTerm (k:=32) χ z s p-E p := by
    have hk : ((4*d:ℕ):ℂ)*((8:ℕ):ℂ)*((p.1:ℤ):ℂ)*conj (z:ℂ)=(d:ℂ)*((32:ℕ):ℂ)*((p.1:ℤ):ℂ)*conj (z:ℂ) := by
      push_cast; ring
    simp only [physicalTerm,E,neg_int hd p.2,hk]
    by_cases h : Even p.2
    · rw [if_neg (Int.not_odd_iff_even.mpr h),if_pos h]; ring
    · rw [if_pos (Int.not_even_iff_odd.mp h),if_neg h]; ring
  have e := h8.unique ((h32.sub hE).congr_fun hp)
  simp only [eisenstein]
  linear_combination ((z.im:ℂ)^(s-1))*e

include hd in
lemma neg_one (z : ℍ) :
    haveI : NeZero d := ⟨by omega⟩
    haveI : NeZero (4*d) := ⟨by omega⟩
    eisenstein (k:=8) (negCharacter d (by omega)) z 1 =
      eisenstein (k:=32) (oddCharacter d) z 1+1/2*eisenstein (k:=16) (oddCharacter d) z 1 := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : NeZero (4*d) := ⟨by omega⟩
  have hk : AnalyticOnNhd ℂ (fun s => kernel s (2:ℂ)) domain :=
    fun s _ => (kernel_differentiable 2).analyticAt s
  have h := (eisenstein_analytic (k:=8) (negCharacter d (by omega)) z).eqOn_of_preconnected_of_eventuallyEq
    ((eisenstein_analytic (k:=32) (oddCharacter d) z).add (hk.mul (eisenstein_analytic (k:=16) (oddCharacter d) z)))
    (convex_halfSpace_re_gt _).isPreconnected (z₀:=2) (by norm_num [domain]) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (3:ℝ)/2<(2:ℂ).re by norm_num)] with s hs
      exact neg_large hd z hs) (show (1:ℂ)∈domain by norm_num [domain])
  have hk1 : kernel 1 (2:ℂ)=1/2 := by rw [kernel_one,map_inv₀,map_ofNat]; norm_num
  simpa only [Pi.add_apply,Pi.mul_apply,hk1] using h

include hsq hd hb in
/- The unfolding family specializes at the centre to the series at 16z and 32z. -/
theorem eisenstein_one (z : ℍ) :
    haveI : NeZero (4*d) := ⟨by omega⟩
    eisenstein (k:=8) (negCharacter d (by omega)) z 1=(Real.pi/(Real.sqrt d:ℂ))*second d z := by
  rw [neg_one hd z,dil_eisenstein hsq hd hb,dil_eisenstein hsq hd hb,second]
  ring

end
end TunnellFullClassTheta
end


section
/- Primitive bottom-row unfolding of the weight-one Eisenstein series. -/
namespace TunnellRankinEisenstein
open Complex TunnellCMRegularized EisensteinSeries Set Finset
open UpperHalfPlane hiding I
open scoped Topology ComplexConjugate
noncomputable section

abbrev Primitives := gammaSet 1 1 0

lemma factor_gcd (F : (Fin 2→ℤ)→ℂ) (C : ℕ→ℂ) (hC : C 0=0)
    (hm : ∀ (g : ℕ) (v : Fin 2→ℤ), F ((g:ℤ) • v) = C g * F v) (hS : Summable F) :
    ∑' v,F v = (∑' g,C g)*(∑' v : Primitives,F v) := by
  have H : Summable (fun p : (Σ g : ℕ, gammaSet 1 g 0) => F (gammaSetDivGcdSigmaEquiv.symm p)) :=
    gammaSetDivGcdSigmaEquiv.symm.summable_iff.mpr hS
  rw [← gammaSetDivGcdSigmaEquiv.symm.tsum_eq F,H.tsum_sigma,←tsum_mul_right]
  apply tsum_congr
  intro g
  simp only [gammaSetDivGcdSigmaEquiv_symm_eq]
  by_cases hg : g=0
  · subst g
    simp only [hC,zero_mul]
    have hh (v : gammaSet 1 0 0) : F v=0 := by
      calc
        F v=F ((0:ℤ) • divIntMap 0 v) := congrArg F (gammaSet_eq_gcd_mul_divIntMap v.property)
        _ = C 0 * F (divIntMap 0 v) := hm 0 _
        _ = 0 := by rw [hC,zero_mul]
    simp only [hh,tsum_zero]
  · haveI : NeZero g := ⟨hg⟩
    rw [← (gammaSetDivGcdEquiv g).tsum_eq (fun v : Primitives => F v),← tsum_mul_left]
    apply tsum_congr
    intro v
    calc
      F v = F ((g:ℤ) • divIntMap g v) := congrArg F (gammaSet_eq_gcd_mul_divIntMap v.property)
      _ = C g * F (gammaSetDivGcdEquiv g v) := hm _ _

def nativeTerm {N k : ℕ} (χ : DirichletCharacter ℂ N) (z : ℍ) (s : ℂ) (v : Fin 2→ℤ) :=
    physicalTerm (k:=k) χ z s (v 0,v 1)

lemma primitive_factor {N k : ℕ} [NeZero N] [NeZero k] (χ : DirichletCharacter ℂ N) (z : ℍ) {s : ℂ}
    (hs : 3/2<s.re) : eisenstein (k:=k) χ z s =
    (z.im:ℂ)^(s-1) * χ.LFunction (2*s-1) * ∑' v : Primitives, nativeTerm (k:=k) χ z s v := by
  let C (g : ℕ) := χ g * kernel s (g:ℂ)
  let F := nativeTerm (k:=k) χ z s
  have H : HasSum F (kernel s (N:ℂ)*regular N k χ z s) :=
    (finTwoArrowEquiv ℤ).hasSum_iff.mpr (physical_lattice χ z hs)
  have hm (g : ℕ) (v : Fin 2→ℤ) : F ((g:ℤ) • v) = C g*F v := by
    have he (i : Fin 2) : ((g:ℤ) • v) i=(g:ℤ)*v i := by simp [Pi.smul_apply]
    simp only [F,nativeTerm,physicalTerm,he,Int.cast_mul,Int.cast_natCast,
      map_mul,C]
    rw [show (N:ℂ)*k*((g:ℂ)*(v 0:ℂ))*conj (z:ℂ)+(g:ℂ)*(v 1:ℂ) =
      (g:ℂ)*((N:ℂ)*k*(v 0:ℂ)*conj (z:ℂ)+(v 1:ℂ)) by ring,kernel_mul]
    ring
  have h0 : C 0=0 := by simp [C,kernel]
  have hs' : 1<(2*s-1).re := by simp [Complex.mul_re]; linarith
  have hD : χ.LFunction (2*s-1)=∑' g,C g := by
    rw [χ.LFunction_eq_LSeries hs',LSeries]
    apply tsum_congr
    intro g
    rw [LSeries.term_of_ne_zero' (by intro h; rw [h] at hs'; norm_num at hs')]
    by_cases hg : g=0
    · subst g
      simp [C,kernel,Complex.zero_cpow (show 2*s-1≠0 by intro h; rw [h] at hs'; norm_num at hs')]
    · have hp : 0<(g:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hg)
      dsimp only [C]
      rw [←Complex.ofReal_natCast, kernel_real,
        sign_pos hp,SignType.coe_one,abs_of_pos hp,Complex.ofReal_natCast]
      ring
  rw [eisenstein,mul_assoc,←H.tsum_eq,factor_gcd F C h0 hm H.summable,←hD]
  dsimp [F]
  ring
end
end TunnellRankinEisenstein
end

section
/- Replacing primitive lattice parameters by actual bottom rows of Γ₀(Nk). -/
namespace TunnellRankinEisenstein
open Complex Matrix MatrixGroups ModularGroup CongruenceSubgroup EisensteinSeries TunnellCMRegularized Set
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

def Rows (L : ℕ) := {p : ℤ×ℤ // (L:ℤ)∣p.1 ∧ IsCoprime p.1 p.2}
def Active (N k : ℕ) (v : Primitives) := IsCoprime (((N*k:ℕ):ℤ)*(v.val 0)) (v.val 1)

def rowMap (N k : ℕ) (v : {v : Primitives // Active N k v}) : Rows (N*k) :=
  ⟨(((N*k:ℕ):ℤ)*(v.val.val 0),v.val.val 1),dvd_mul_right _ _,v.property⟩

lemma rowMap_bijective (N k : ℕ) [NeZero N] [NeZero k] : Function.Bijective (rowMap N k) := by
  have hL : ((N*k:ℕ):ℤ)≠0 := by exact_mod_cast mul_ne_zero (NeZero.ne N) (NeZero.ne k)
  constructor
  · intro v w h
    have h₀ := congrArg (fun x : Rows (N*k) => x.val.1) h
    have h₁ := congrArg (fun x : Rows (N*k) => x.val.2) h
    apply Subtype.ext; apply Subtype.ext
    funext i
    fin_cases i
    · exact mul_left_cancel₀ hL h₀
    · exact h₁
  · rintro ⟨⟨c,e⟩,⟨⟨b,hb⟩,hcop⟩⟩
    have hb' : c=((N*k:ℕ):ℤ)*b := hb
    subst c
    let v : Primitives := ⟨![b,e],(mem_gammaSet_one _).mpr (hcop.of_isCoprime_of_dvd_left (dvd_mul_left _ _))⟩
    exact ⟨⟨v,hcop⟩,rfl⟩

def rowTerm {N L : ℕ} (χ : DirichletCharacter ℂ N) (z : ℍ) (s : ℂ) (v : Rows L) :=
  χ (v.val.2:ZMod N)*kernel s ((v.val.1:ℂ)*conj (z:ℂ)+(v.val.2:ℂ))

lemma rows_sum {N k : ℕ} [NeZero N] [NeZero k] (hk : k∣N^2) (χ : DirichletCharacter ℂ N)
    (z : ℍ) (s : ℂ) :
    (∑' v : Primitives,nativeTerm (k:=k) χ z s v)=∑' v : Rows (N*k),rowTerm χ z s v := by
  let f := fun v : Primitives => nativeTerm (k:=k) χ z s v
  have ha (v : Primitives) (hv : f v≠0) : Active N k v := by
    have hχ : χ (v.val 1:ZMod N)≠0 := by intro h; exact hv (by simp [f,nativeTerm,physicalTerm,h])
    have hco := (ZMod.coe_int_isUnit_iff_isCoprime _ _).mp (by
      by_contra h; exact hχ (χ.map_nonunit h))
    have hp := (mem_gammaSet_one _).mp v.property
    exact (by
      change IsCoprime (((N*k:ℕ):ℤ)*(v.val 0)) (v.val 1)
      rw [Nat.cast_mul]; exact (hco.mul_left ((hco.pow_left (m:=2)).of_isCoprime_of_dvd_left (by exact_mod_cast hk))).mul_left hp)
  have e1 : (∑' w : {v : Primitives // Active N k v}, f w)=∑' v,f v :=
    Subtype.val_injective.tsum_eq (fun v hv => ⟨⟨v,ha v hv⟩,rfl⟩)
  change (∑' v,f v)=_
  rw [←e1,←(Equiv.ofBijective (rowMap N k) (rowMap_bijective N k)).tsum_eq (rowTerm χ z s)]
  apply tsum_congr
  rintro ⟨v,hv⟩
  simp [rowTerm,f,nativeTerm,physicalTerm,Equiv.ofBijective_apply,rowMap,mul_assoc]

def matrixRow {L : ℕ} (g : Gamma0 L) : Rows L :=
  ⟨(g.val 1 0,g.val 1 1),(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property),bottom_row_coprime g.val⟩

lemma matrixRow_surjective (L : ℕ) : Function.Surjective (matrixRow (L:=L)) := by
  rintro ⟨⟨c,e⟩,hL,h⟩
  obtain ⟨g,hc,he⟩ := h.exists_SL2_row 1
  have hg : g∈Gamma0 L := Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc.symm ▸ hL))
  exact ⟨⟨g,hg⟩,Subtype.ext (Prod.ext hc he)⟩

end
end TunnellRankinEisenstein
end

section
/- A reduction proof for Γ₀(2) in the coordinates (a,b,c,d) representing
the integer matrix with rows (a,b) and (2c,d). -/
namespace TunnellEtaLevel

lemma centered (b a : ℤ) (ha : a≠0) :
    ∃ n : ℤ, 2*(b+n*a).natAbs≤a.natAbs := by
  have pos : 0<a.natAbs := Int.natAbs_pos.mpr ha
  let r := b.bmod a.natAbs
  let q := b.bdiv a.natAbs
  have bound := (Int.bmod_eq_iff (a:=b) pos).mp (rfl : b.bmod a.natAbs=r)
  have he : r+(a.natAbs:ℤ)*q=b := by simpa [q,r,mul_comm] using Int.bmod_add_bdiv b a.natAbs
  by_cases h : 0≤a
  · have ee : (a.natAbs:ℤ)=a := by omega
    rw [ee] at he
    refine ⟨-q,?_⟩
    rw [show b+ -q*a=r by linear_combination -he]
    omega
  · have ee : (a.natAbs:ℤ)= -a := by omega
    rw [ee] at he
    refine ⟨q,?_⟩
    rw [show b+q*a=r by linear_combination -he]
    omega

theorem gamma_two_induction (P : ℤ→ℤ→ℤ→ℤ→Prop)
    (base : ∀ a b d, a*d=1 → P a b 0 d)
    (T : ∀ n a b c d, P (a+2*n*c) (b+n*d) c d → P a b c d)
    (U : ∀ n a b c d, P a b (c+n*a) (d+2*n*b) → P a b c d)
    {a b c d : ℤ} (det : a*d-2*b*c=1) : P a b c d := by
  suffices ∀ m : ℕ, ∀ a b c d : ℤ, a.natAbs=m → a*d-2*b*c=1 → P a b c d by exact this _ _ _ _ _ rfl det
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b c d hm det
    have ha : a≠0 := by
      intro h
      have he : 2*(b*c) = -1 := by rw [h] at det; linear_combination -det
      omega
    obtain ⟨n,hn⟩ := centered c a ha
    let r := c+n*a
    let e := d+2*n*b
    apply U n
    change P a b r e
    have det' : a*e-2*b*r=1 := by dsimp [e,r]; linear_combination det
    by_cases hr : r=0
    · subst_vars; rw [hr]; apply base; simpa [hr] using det'
    · obtain ⟨j,hj⟩ := centered a (2*r) (mul_ne_zero (by decide) hr)
      apply T j
      let u := a+2*j*r
      have hu : u.natAbs < m := by
        change 2*r.natAbs≤a.natAbs at hn
        rw [show a+j*(2*r)=u by dsimp [u]; ring,Int.natAbs_mul] at hj
        norm_num at hj
        omega
      apply ih _ hu _ _ _ _ rfl
      linear_combination det'

end TunnellEtaLevel
end

section
/- Translation and lower unipotent laws for the level-two eta product. -/
namespace TunnellEtaLevel
open Complex TunnellFricke Matrix MatrixGroups ModularGroup
open UpperHalfPlane hiding I
open scoped ModularForm
noncomputable section

lemma trans_one (z : ℂ) : h (z+1)=I*h z := by
  rw [present,q_T,disk_rot,present z,mul_assoc]

lemma trans (n : ℤ) (z : ℂ) : h (z+(n:ℂ))=I^n*h z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    simpa [zpow_add₀ I_ne_zero,add_assoc,mul_left_comm,mul_comm,mul_assoc] using
      (trans_one (z+k)).trans (congrArg (I*·) ih)
  | pred k ih =>
    let m : ℤ := -(k:ℤ)
    change h (z+(m:ℂ))=I^m*h z at ih
    change h (z+((m-1:ℤ):ℂ))=I^(m-1)*h z
    have he := trans_one (z+(m:ℂ)-1)
    rw [sub_add_cancel,ih] at he
    simp only [Int.cast_sub,Int.cast_one]
    rw [show z+((m:ℂ)-1)=z+(m:ℂ)-1 by ring]
    apply mul_left_cancel₀ I_ne_zero
    rw [←he,zpow_sub₀ I_ne_zero,zpow_one]
    field_simp

lemma lower (n : ℤ) (z : ℍ) :
    h ((z:ℂ)/(2*(n:ℂ)*z+1))=I^(-n)*(2*(n:ℂ)*z+1)^2*h z := by
  let w := W (z:ℂ) + ((-n:ℤ):ℂ)
  have hw : 0<w.im := by simpa [w] using W_mem z.im_pos
  have hw₀ := ne_zero (⟨w,hw⟩:ℍ)
  have hden : 2*(n:ℂ)*z+1≠0 := by
    have H := linear_ne_zero (cd:=![(2*(n:ℝ)),1]) z (by
      intro he; have hh := congrFun he 1; norm_num at hh)
    simpa using H
  have hW : W w=(z:ℂ)/(2*(n:ℂ)*z+1) := by
    rw [W,div_eq_div_iff (mul_ne_zero two_ne_zero hw₀) hden]
    dsimp [w,W]; push_cast; field_simp [z.ne_zero]; ring
  rw [←hW,h_fricke _ hw,show h w=I^(-n)*h (W z) from trans (-n) _,h_fricke _ z.im_pos]
  dsimp [w,W]; push_cast; field_simp [z.ne_zero]; ring

def mat (a b c d : ℤ) (hd : a*d-2*b*c=1) : SL(2,ℤ) :=
  ⟨!![a,b;2*c,d],by simp [Matrix.det_fin_two]; linear_combination hd⟩

def H (z : ℍ) := h (z:ℂ)

lemma slash_mat (a b c d : ℤ) (hd : a*d-2*b*c=1) (z : ℍ) :
    (H ∣[(2:ℤ)] (mat a b c d hd)) z =
      h (((a:ℂ)*z+b)/(2*(c:ℂ)*z+d))*(2*(c:ℂ)*z+d)^(-(2:ℤ)) := by
  rw [ModularForm.SL_slash_apply]
  unfold H
  rw [UpperHalfPlane.coe_specialLinearGroup_apply,ModularGroup.denom_apply]
  simp [mat]

lemma upper_slash (n : ℤ) : H ∣[(2:ℤ)] (mat 1 n 0 1 (by ring)) = I^n • H := by
  ext z : 1
  simp [slash_mat,trans,H]

lemma lower_slash (n : ℤ) : H ∣[(2:ℤ)] (mat 1 0 n 1 (by ring)) = I^(-n) • H := by
  ext z : 1
  rw [slash_mat]
  simp only [Int.cast_one,one_mul,Int.cast_zero,add_zero,lower,Pi.smul_apply,smul_eq_mul,H,
    _root_.zpow_neg,zpow_ofNat]
  have hden : 2*(n:ℂ)*z+1≠0 := by
    have HH := linear_ne_zero (cd:=![(2*(n:ℝ)),1]) z (by
      intro he; have hh := congrFun he 1; norm_num at hh)
    simpa using HH
  field_simp [hden]

lemma phase {u v : ℤ} (e : (u:ZMod 4)=(v:ZMod 4)) : I^u=I^v := by
  rw [I_zpow_eq_zpow_mod u,I_zpow_eq_zpow_mod v]
  exact congrArg (I^·) ((ZMod.intCast_eq_intCast_iff' u v 4).mp e)

set_option maxRecDepth 8000 in
lemma phase_upper (a b c d n : ℤ) (det : a*d-2*b*c=1) :
    I^((a+2*n*c)*(b+n*d-c))=I^n*I^(a*(b-c)) := by
  rw [←zpow_add₀ I_ne_zero]
  apply phase
  push_cast
  have t : ∀ a b c d n : ZMod 4, a*d-2*b*c=1 →
      (a+2*n*c)*(b+n*d-c)=n+a*(b-c) := by decide
  apply t a b c d n
  simpa using congrArg (fun x : ℤ => (x:ZMod 4)) det

set_option maxRecDepth 8000 in
lemma phase_lower (a b c d n : ℤ) (det : a*d-2*b*c=1) :
    I^(a*(b-(c+n*a)))=I^(-n)*I^(a*(b-c)) := by
  rw [←zpow_add₀ I_ne_zero]
  apply phase
  push_cast
  have t : ∀ a b c d n : ZMod 4, a*d-2*b*c=1 →
      a*(b-(c+n*a))= -n+a*(b-c) := by decide
  apply t a b c d n
  simpa using congrArg (fun x : ℤ => (x:ZMod 4)) det
end
end TunnellEtaLevel
end

section
/- The conductor-32 eta product transforms with trivial character on Γ₀(32). -/
namespace TunnellEtaLevel
open Complex TunnellFricke Matrix MatrixGroups ModularGroup CongruenceSubgroup TunnellEtaValue
open UpperHalfPlane hiding I
open scoped ModularForm
noncomputable section

lemma left_upper (a b c d n : ℤ) (hd : a*d-2*b*c=1) :
    mat 1 n 0 1 (by ring)*mat a b c d hd=
      mat (a+2*n*c) (b+n*d) c d (by linear_combination hd) := by
  apply Subtype.ext
  change !![(1:ℤ),n;0,1]*!![a,b;2*c,d]=!![a+2*n*c,b+n*d;2*c,d]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_two] <;> ring

lemma left_lower (a b c d n : ℤ) (hd : a*d-2*b*c=1) :
    mat 1 0 n 1 (by ring)*mat a b c d hd=
      mat a b (c+n*a) (d+2*n*b) (by linear_combination hd) := by
  apply Subtype.ext
  change !![(1:ℤ),0;2*n,1]*!![a,b;2*c,d]=!![a,b;2*(c+n*a),d+2*n*b]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_two] <;> ring

lemma cancel_phase (w : ℂ) (nw : w≠0) (f g : ℍ → ℂ) (e : w • f = w • g) : f=g := by
  ext z : 1
  exact mul_left_cancel₀ nw (congrFun e z)

lemma gamma_two (a b c d : ℤ) (hd : a*d-2*b*c=1) :
    H ∣[(2:ℤ)] (mat a b c d hd)= I^(a*(b-c)) • H := by
  let P (a b c d : ℤ) := ∀ hd : a*d-2*b*c=1,
    H ∣[(2:ℤ)] (mat a b c d hd)=I^(a*(b-c)) • H
  suffices P a b c d from this hd
  apply gamma_two_induction P _ _ _ hd
  · intro a b d e hd
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using upper_slash b
    · ext z : 1
      rw [slash_mat]
      simp [H,show -(z:ℂ)+(b:ℂ) = -(z+(-b:ℤ)) by push_cast; ring,trans]
      rw [show ((b:ℂ)+ -(z:ℂ)) / -1=(z:ℂ)+((-b:ℤ):ℂ) by push_cast; ring,trans,_root_.zpow_neg]
  · intro n a b c d ih hd
    have he := ih (by linear_combination hd)
    rw [←left_upper a b c d n hd,SlashAction.slash_mul,upper_slash,ModularForm.SL_smul_slash,phase_upper _ _ _ _ _ hd,mul_smul] at he
    exact cancel_phase _ (zpow_ne_zero _ I_ne_zero) _ _ he
  · intro n a b c d ih hd
    have he := ih (by linear_combination hd)
    rw [←left_lower a b c d n hd,SlashAction.slash_mul,lower_slash,ModularForm.SL_smul_slash,phase_lower _ _ _ _ _ hd,mul_smul] at he
    exact cancel_phase _ (zpow_ne_zero _ I_ne_zero) _ _ he

lemma physical (z : ℍ) : etaValue z = h (4*(z:ℂ)) := by
  simp [etaValue,h,show 2*(4*(z:ℂ))=8*z by ring]

theorem eta_level (g : SL(2,ℤ)) (hg : g∈Gamma0 32) (z : ℍ) :
    etaValue (g • z)=denom g z^2*etaValue z := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  let a := g 0 0
  let b := g 0 1
  let d := g 1 1
  have hdet : a*d-2*(4*b)*(4*c)=1 := by
    have e := g.property
    rw [Matrix.det_fin_two,hc] at e
    dsimp [a,b,d]; norm_num at e; linear_combination e
  let w : ℍ := ⟨4*(z:ℂ),by simpa [Complex.mul_im] using z.im_pos⟩
  have ee := congrFun (gamma_two a (4*b) (4*c) d hdet) w
  have ep : I^(a*(4*b-4*c))=1 := by
    rw [show a*(4*b-4*c)=4*(a*(b-c)) by ring,_root_.zpow_mul]
    simp [zpow_ofNat,I_pow_four]
  rw [slash_mat,ep,one_smul] at ee
  have hd : denom g z=2*((4*c:ℤ):ℂ)*(w:ℂ)+(d:ℂ) := by
    simp [ModularGroup.denom_apply,hc,w,d]; ring
  have he : 4*((g • z:ℍ):ℂ)=((a:ℂ)*(w:ℂ)+((4*b:ℤ):ℂ))/denom g z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [ModularGroup.denom_apply,a,b,w,mul_div_assoc',mul_add]; ring
  rw [physical,physical,he,hd]
  change h _ * _ = h (w:ℂ) at ee
  have hn := hd ▸ denom_ne_zero g z
  rw [_root_.zpow_neg,zpow_ofNat,←div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hn)] at ee
  simpa [mul_comm,w] using ee

/- An element of Γ₀(16) outside Γ₀(32) changes the sign of the eta product. -/
theorem eta_half (g : SL(2,ℤ)) (c : ℤ) (hc : g 1 0=16*c) (ho : Odd c) (z : ℍ) :
    etaValue (g • z)= -(denom g z^2*etaValue z) := by
  let a := g 0 0
  let b := g 0 1
  let d := g 1 1
  have hdet : a*d-2*(4*b)*(2*c)=1 := by
    have e := g.property
    rw [Matrix.det_fin_two,hc] at e
    dsimp [a,b,d]; linear_combination e
  let w : ℍ := ⟨4*(z:ℂ),by simpa [Complex.mul_im] using z.im_pos⟩
  have ee := congrFun (gamma_two a (4*b) (2*c) d hdet) w
  have ep : I^(a*(4*b-2*c))= -1 := by
    obtain ⟨c',rfl⟩ := ho
    have ha : Odd a := by
      rw [Int.odd_iff]
      by_contra hne
      obtain ⟨t,ht⟩ := Int.dvd_of_emod_eq_zero (show a%2=0 by omega)
      rw [ht] at hdet
      have h2 : (2:ℤ)∣1 := ⟨t*d-(4*b)*(2*(2*c'+1)),by linear_combination (-1:ℤ)*hdet⟩
      omega
    obtain ⟨a',ha'⟩ := ha
    rw [show a*(4*b-2*(2*c'+1))=4*(a*b-2*a'*c'-a'-c')+(-2) by rw [ha']; ring,
      zpow_add₀ I_ne_zero,_root_.zpow_mul]
    norm_num [zpow_ofNat,I_pow_four,_root_.zpow_neg,I_sq]
  rw [slash_mat,ep] at ee
  have hd : denom g z=2*((2*c:ℤ):ℂ)*(w:ℂ)+(d:ℂ) := by
    simp [ModularGroup.denom_apply,hc,w,d]; ring
  have he : 4*((g • z:ℍ):ℂ)=((a:ℂ)*(w:ℂ)+((4*b:ℤ):ℂ))/denom g z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [ModularGroup.denom_apply,a,b,w,mul_div_assoc',mul_add]; ring
  rw [physical,physical,he,hd]
  change h _ * _ = (-1:ℂ)*h (w:ℂ) at ee
  have hn := hd ▸ denom_ne_zero g z
  rw [_root_.zpow_neg,zpow_ofNat,←div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hn)] at ee
  simpa [mul_comm,w] using ee
end
end TunnellEtaLevel
end

section
/- Uniqueness of analytic continuation and the normalized central Mellin integral. -/

namespace TunnellMellin

open Filter Set Complex UpperHalfPlane MatrixGroups MeasureTheory
open scoped Topology ModularForm

theorem central_integral {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (F : CuspForm Γ 2) :
    ModularForm.L (by decide : (0:ℤ)<2) F 1 =
      (2*Real.pi:ℂ) * ∫ t in Ioi (0:ℝ), F (ofComplex (Complex.I*t)) := by
  rw [ModularForm.L,CuspForm.Λ_eq_mellin,Complex.Gammaℂ_one]
  simp [mellin, smul_eq_mul, mul_comm, div_eq_mul_inv]

end TunnellMellin
end

section
namespace TunnellBaseTranslations
open MatrixGroups UpperHalfPlane Finset

namespace TunnellTranslate

open Matrix MatrixGroups ConjAct Pointwise UpperHalfPlane ModularForm
open Matrix.GeneralLinearGroup

lemma rational_translation_map (r : ℚ) :
    (upperRightHom r).map (Rat.castHom ℝ) = upperRightHom (r : ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma translate_apply {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (F : CuspForm Γ k)
    (r : ℝ) (τ : ℍ) : (CuspForm.translate F (upperRightHom r)) τ = F (r +ᵥ τ) := by
  change (⇑F ∣[k] (upperRightHom r)) τ = _
  have hact : upperRightHom r • τ = r +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  simp_rw [slash_def, hact]
  simp [σ, denom, val_det_apply]

theorem exists_sum_rational_translates {ι : Type*} [Fintype ι]
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hwidth : Γ.strictWidthInfty = 1)
    {k : ℤ} (F : CuspForm Γ k) (r : ι → ℚ) (c : ι → ℂ) :
    ∃ H : Subgroup (GL (Fin 2) ℝ), H.IsArithmetic ∧ H.strictWidthInfty = 1 ∧
      ∃ G : CuspForm H k, ∀ τ : ℍ, G τ = ∑ i, c i * F ((r i : ℝ) +ᵥ τ) := by
  classical
  let T (i : ι) := upperRightHom (r i : ℝ)
  let C (i : ι) := (toConjAct (T i)⁻¹) • Γ
  have hC (i : ι) : (C i).IsArithmetic := by
    have h := Subgroup.IsArithmetic.conj Γ (upperRightHom (r i))⁻¹
    simpa only [map_inv, rational_translation_map, C, T] using h
  let H := 𝒮ℒ ⊓ Finset.univ.inf C
  have hH (s : Finset ι) : (𝒮ℒ ⊓ s.inf C).IsArithmetic := by
    induction s using Finset.induction_on with
    | empty => simpa using (inferInstance : Subgroup.IsArithmetic 𝒮ℒ)
    | insert i s hi ih =>
      rw [Finset.inf_insert, inf_left_comm]
      exact @Subgroup.IsArithmetic.inter _ _ (hC i) ih
  have harith : H.IsArithmetic := hH Finset.univ
  have hHC (i : ι) : H ≤ C i := inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
  have hunit : upperRightHom (1 : ℝ) ∈ Γ := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [hwidth, Subgroup.mem_strictPeriods_iff] at h
  have hcunit (i : ι) : upperRightHom (1 : ℝ) ∈ C i := by
    change upperRightHom 1 ∈ toConjAct (T i)⁻¹ • Γ
    rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul]
    have hcomm : T i * upperRightHom 1 = upperRightHom 1 * T i := by
      simp only [T, ← AddChar.map_add_eq_mul, add_comm]
    rwa [hcomm, mul_assoc, mul_inv_cancel, mul_one]
  have hperiods : H.strictPeriods = AddSubgroup.zmultiples 1 := by
    apply le_antisymm
    · rw [← Subgroup.strictPeriods_SL2Z]
      exact fun x hx => Subgroup.mem_strictPeriods_iff.mpr
        ((Subgroup.mem_strictPeriods_iff.mp hx).1)
    · apply AddSubgroup.zmultiples_le.mpr
      apply Subgroup.mem_strictPeriods_iff.mpr
      constructor
      · have h := (AddSubgroup.mem_zmultiples (1 : ℝ))
        rwa [← Subgroup.strictPeriods_SL2Z, Subgroup.mem_strictPeriods_iff] at h
      · simpa [Finset.inf_eq_iInf] using hcunit
  have hHW : H.strictWidthInfty = 1 := by
    rw [Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty, Eq.comm,
      AddSubgroup.zmultiples_eq_zmultiples_iff
        (not_isOfFinAddOrder_of_isAddTorsionFree one_ne_zero)] at hperiods
    grind [Subgroup.strictWidthInfty_nonneg]
  let restrictCusp {H Γ : Subgroup (GL (Fin 2) ℝ)} (h : H ≤ Γ) {k : ℤ} (F : CuspForm Γ k) :
      CuspForm H k := {
    toFun := F
    slash_action_eq' g hg := F.slash_action_eq' g (h hg)
    holo' := F.holo'
    zero_at_cusps' hc := F.zero_at_cusps' (hc.mono h) }
  let forms (i : ι) : CuspForm H k := restrictCusp (hHC i) (CuspForm.translate F (T i))
  refine ⟨H, harith, hHW, ∑ i, c i • forms i, ?_⟩
  intro τ
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => congrArg (c i * ·) (translate_apply F _ τ))

end TunnellTranslate

namespace TunnellTwistFourier
open UpperHalfPlane MatrixGroups
open scoped Real

lemma translated_qpow {N : ℕ} [NeZero N] (j : ZMod N) (z : ℍ) (m : ℕ) :
    Function.Periodic.qParam 1 (((-(j.val : ℝ) / (N : ℝ)) +ᵥ z : ℍ) : ℂ) ^ m =
      ZMod.stdAddChar (-(j * (m : ZMod N))) * Function.Periodic.qParam 1 (z : ℂ) ^ m := by
  have h := ZMod.stdAddChar_coe (N := N) (-((j.val : ℤ) * m))
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_one, div_one,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem twist_coefficients {N : ℕ} [NeZero N] (w : ZMod N → ℂ)
    {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ'.IsArithmetic]
    (hΓ : Γ.strictWidthInfty = 1) (hΓ' : Γ'.strictWidthInfty = 1)
    (F : CuspForm Γ 2) (G : CuspForm Γ' 2)
    (heq : ∀ z : ℍ, G z = ∑ j : ZMod N,
      (ZMod.dft.symm w) j * F ((-(j.val : ℝ) / (N : ℝ)) +ᵥ z)) (m : ℕ) :
    (qExpansion 1 G).coeff m = w (m : ZMod N) * (qExpansion 1 F).coeff m := by
  let c := ZMod.dft.symm w
  have hper : (1 : ℝ) ∈ Γ.strictPeriods := hΓ ▸ Γ.strictWidthInfty_mem_strictPeriods
  have hper' : (1 : ℝ) ∈ Γ'.strictPeriods := hΓ' ▸ Γ'.strictWidthInfty_mem_strictPeriods
  symm
  apply ModularFormClass.qExpansion_coeff_unique one_pos hper' _ m
  intro z
  rw [heq z]
  have hterm (j : ZMod N) := (ModularForm.hasSum_qExpansion F one_pos hper
    ((-(j.val : ℝ) / (N : ℝ)) +ᵥ z)).mul_left (c j)
  have hsum := hasSum_sum (s := Finset.univ) (fun j _ => hterm j)
  apply hsum.congr_fun
  intro k
  simp only [translated_qpow, smul_eq_mul]
  have heval : ∑ j : ZMod N, ZMod.stdAddChar (-(j * (k : ZMod N))) * c j = w k := by
    simpa only [ZMod.dft_apply, smul_eq_mul] using congrFun (ZMod.dft.apply_symm_apply w) (k : ZMod N)
  rw [← heval, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

end TunnellTwistFourier
end TunnellBaseTranslations

/- The central value of a twist as vertical integrals at rational cusps. -/

namespace TunnellModularSymbol

open TunnellBaseTranslations TunnellMellin
open MatrixGroups UpperHalfPlane MeasureTheory Set
open scoped ModularForm

lemma integrable_vertical {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (F : CuspForm Γ 2) :
    IntegrableOn (fun t : ℝ => F (ofComplex (Complex.I*t))) (Ioi 0) := by
  have h := ((CuspForm.isStrongFEPair (by decide : (0:ℤ)<2) F).hasMellin 1).1
  simpa [MellinConvergent, ModularForm.weakFEPair] using h

lemma integrable_translate {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hw : Γ.strictWidthInfty = 1) (F : CuspForm Γ 2) (r : ℚ) :
    IntegrableOn (fun t : ℝ => F ((r:ℝ)+ᵥ ofComplex (Complex.I*t))) (Ioi 0) := by
  obtain ⟨H, hH, _, G, heq⟩ := TunnellTranslate.exists_sum_rational_translates hw F
    (fun _ : Unit => r) (fun _ => 1)
  letI := hH
  simpa [heq] using integrable_vertical G

theorem twist_central_integral {N : ℕ} [NeZero N] (w : ZMod N → ℂ)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw : Γ.strictWidthInfty = 1)
    (F : CuspForm Γ 2) :
    ∃ (H : Subgroup (GL (Fin 2) ℝ)) (hH : H.IsArithmetic) (_ : H.strictWidthInfty = 1)
      (G : CuspForm H 2),
      (∀ m : ℕ, (qExpansion 1 G).coeff m = w m * (qExpansion 1 F).coeff m) ∧
      ModularForm.L (by decide : (0:ℤ)<2) G 1 =
        ∑ j : ZMod N, ZMod.dft.symm w j *
          ((2*Real.pi:ℂ) * ∫ t in Ioi (0:ℝ), F ((-(j.val:ℝ)/N)+ᵥ ofComplex (Complex.I*t))) := by
  obtain ⟨H,hH,hW,G,he⟩ := TunnellTranslate.exists_sum_rational_translates hw F
    (fun j : ZMod N => -(j.val:ℚ)/N) (ZMod.dft.symm w)
  letI := hH
  have he' (z : ℍ) : G z = ∑ j : ZMod N, ZMod.dft.symm w j * F ((-(j.val:ℝ)/N)+ᵥ z) := by
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_neg] using he z
  refine ⟨H,hH,hW,G,TunnellTwistFourier.twist_coefficients w hw hW F G he',?_⟩
  have hi (j : ZMod N) := (integrable_translate hw F (-(j.val:ℚ)/N)).const_mul (ZMod.dft.symm w j)
  rw [central_integral]
  simp_rw [he']
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · intro j _
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_neg] using hi j

lemma neg_one_sq {N : ℕ} (χ : DirichletCharacter ℂ N) : χ (-1) * χ (-1) = 1 := by
  rw [← map_mul]
  simp

theorem gauss_sq {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic) :
    gaussSum χ ZMod.stdAddChar ^ 2 = χ (-1) * (N:ℂ) := by
  have h (k : ZMod N) := hχ.fourierTransform_eq_inv_mul_gaussSum k
  simp only [hq.inv] at h
  have h' (k : ZMod N) : ZMod.dft (χ : ZMod N → ℂ) k =
      χ k * (χ (-1) * gaussSum χ ZMod.stdAddChar) := by
    rw [h,← neg_one_mul k,map_mul]
    ring
  have h2 := congrFun (ZMod.dft_dft (χ : ZMod N → ℂ)) 1
  rw [funext h', ZMod.dft_mul_const] at h2
  dsimp only at h2
  rw [h'] at h2
  simp only [map_one,one_mul,smul_eq_mul] at h2
  linear_combination h2 - gaussSum χ ZMod.stdAddChar ^ 2 * neg_one_sq χ

theorem primitive_weights {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic) (j : ZMod N) :
    (gaussSum χ ZMod.stdAddChar) * ZMod.dft.symm (χ : ZMod N → ℂ) j = χ (-1) * χ j := by
  rw [ZMod.invDFT_apply',hχ.fourierTransform_eq_inv_mul_gaussSum,neg_neg,hq.inv, smul_eq_mul]
  have h := gauss_sq hχ hq
  field_simp [NeZero.ne (N:ℂ)]
  linear_combination χ j * h

end TunnellModularSymbol
end

section
/- Normalize the modular-symbol formula for the primitive quadratic twists of odd conductor. -/

namespace TunnellModularSymbol

open MatrixGroups UpperHalfPlane MeasureTheory Set TunnellTwistCharacter
open scoped ModularForm

noncomputable def periodSymbol {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2) (r : ℝ) : ℂ :=
  (2*Real.pi:ℂ) * ∫ t in Ioi (0:ℝ), F (r +ᵥ ofComplex (Complex.I*t))

lemma reflected_symbol {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2)
    (hw : Γ.strictWidthInfty = 1) {N : ℕ} [NeZero N] (a : ZMod N) :
    periodSymbol F (-((-a).val:ℝ)/N) = periodSymbol F ((a.val:ℝ)/N) := by
  by_cases ha : a=0
  · simp [ha]
  have hN : (N:ℝ) ≠ 0 := NeZero.ne _
  have he : -((-a).val:ℝ)/N = -1 + (a.val:ℝ)/N := by
    rw [ZMod.neg_val,if_neg ha,Nat.cast_sub (ZMod.val_lt _).le]
    field_simp
    ring
  have hper : (-1:ℝ) ∈ Γ.strictPeriods :=
    Γ.strictPeriods.neg_mem (hw ▸ Γ.strictWidthInfty_mem_strictPeriods)
  simp only [he,periodSymbol, add_vadd, SlashInvariantForm.vAdd_apply_of_mem_strictPeriods F _ hper]

theorem scaled_twist_integral {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw : Γ.strictWidthInfty = 1)
    (F : CuspForm Γ 2) :
    ∃ (H : Subgroup (GL (Fin 2) ℝ)) (hH : H.IsArithmetic) (_ : H.strictWidthInfty = 1)
      (G : CuspForm H 2),
      (∀ m : ℕ, (qExpansion 1 G).coeff m = χ m * (qExpansion 1 F).coeff m) ∧
      gaussSum χ ZMod.stdAddChar * ModularForm.L (by decide : (0:ℤ)<2) G 1 =
        ∑ j : ZMod N, χ j * periodSymbol F ((j.val:ℝ)/N) ∧
      gaussSum χ ZMod.stdAddChar * ModularForm.L (by decide : (0:ℤ)<2) G 1 =
        χ (-1) * ∑ j : ZMod N, χ j * periodSymbol F (-(j.val:ℝ)/N) := by
  obtain ⟨H,hH,hW,G,hcf,hV⟩ := twist_central_integral (χ : ZMod N → ℂ) hw F
  have hneg (j : ZMod N) : χ (-j) = χ (-1) * χ j := by rw [← neg_one_mul j,map_mul]
  have h2 : gaussSum χ ZMod.stdAddChar * ModularForm.L (by decide : (0:ℤ)<2) G 1 =
      χ (-1) * ∑ j : ZMod N, χ j * periodSymbol F (-(j.val:ℝ)/N) := by
    rw [hV,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc,primitive_weights hχ hq,mul_assoc]
    rfl
  refine ⟨H,hH,hW,G,hcf,?_,h2⟩
  rw [h2,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.neg _)
  intro j
  have hr := reflected_symbol F hw (-j)
  rw [neg_neg] at hr
  rw [Equiv.neg_apply,← hr,hneg j]
  ring

theorem jacobi_twist_integral {n : ℕ} [NeZero n] (hn : n%4=3) (hs : Squarefree n)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw : Γ.strictWidthInfty = 1)
    (F : CuspForm Γ 2) (hF : ∀ m : ℕ, m%4≠1 → (qExpansion 1 F).coeff m = 0) :
    ∃ (H : Subgroup (GL (Fin 2) ℝ)) (hH : H.IsArithmetic) (_ : H.strictWidthInfty = 1)
      (G : CuspForm H 2),
      (∀ m : ℕ, (qExpansion 1 G).coeff m = (weight n m:ℂ) * (qExpansion 1 F).coeff m) ∧
      gaussSum (oddCharacter n) ZMod.stdAddChar * ModularForm.L (by decide : (0:ℤ)<2) G 1 =
        ∑ j : ZMod n, oddCharacter n j * periodSymbol F ((j.val:ℝ)/n) ∧
      gaussSum (oddCharacter n) ZMod.stdAddChar * ModularForm.L (by decide : (0:ℤ)<2) G 1 =
        -∑ j : ZMod n, oddCharacter n j * periodSymbol F (-(j.val:ℝ)/n) := by
  obtain ⟨H,hH,hW,G,hcf,hV,hV'⟩ := scaled_twist_integral (oddCharacter_primitive hn hs)
    (oddCharacter_quadratic n) hw F
  have ho : oddCharacter n (-1)= -1 := oddCharacter_odd hn
  rw [ho,neg_one_mul] at hV'
  refine ⟨H,hH,hW,G,fun m => ?_,hV,hV'⟩
  rw [hcf,oddCharacter_apply_nat]
  by_cases h1 : m%4=1
  · rw [weight,if_pos (Nat.odd_iff.mpr (by omega)),
      jacobiSym.quadratic_reciprocity_one_mod_four h1 (Nat.odd_iff.mpr (by omega))]
  · rw [hF m h1,mul_zero,mul_zero]

end TunnellModularSymbol
end

section
/- The actual paired vertical integrals are integral multiples of the base central value. -/

namespace TunnellFricke

open Complex Filter Set MeasureTheory TunnellModularSymbol
open UpperHalfPlane hiding I
open scoped Topology

noncomputable def path (r : ℝ) (t : ℂ) := 4*((r:ℂ)+I*t)

lemma path_im (r t : ℝ) : (path r t).im = 4*t := by simp [path,mul_im]

lemma tendsto_path_bottom (r : ℝ) :
    Tendsto (fun t : ℝ => path r t) (𝓝[>] 0) (cusp (4*r)) := by
  apply tendsto_comap_iff.mpr
  apply Tendsto.congr' _ (tendsto_inv_nhdsGT_zero |>.const_mul_atTop (by norm_num : (0:ℝ)<1/4))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (1/4)*t⁻¹ = height (4*r) (path r t)
  rw [height,path_im,show path r t-(↑(4*r):ℂ) = 4*I*t by simp [path,mul_add,mul_assoc]]
  simp only [map_mul,normSq_I,normSq_ofReal]
  norm_num [normSq_apply]
  have ht' : 0<t := ht
  field_simp <;> norm_num

lemma tendsto_path_top (r : ℝ) :
    Tendsto (fun t : ℝ => path r t) atTop (comap Complex.im atTop) := by
  apply tendsto_comap_iff.mpr
  simpa only [Function.comp_def,path_im,id_eq] using
    (tendsto_id (α:=ℝ) (x:=atTop)).const_mul_atTop (by norm_num : (0:ℝ)<4)

lemma path_deriv (r : ℝ) (z : ℂ) : HasDerivAt (path r) (4*I) z := by
  unfold path
  simpa using (((hasDerivAt_id z).const_mul I).const_add (r:ℂ)).const_mul 4

theorem symbol_eq_boundary {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hw : Γ.strictWidthInfty=1) (F : CuspForm Γ 2)
    (hF : ∀ z : ℍ, F z = h (4*(z:ℂ))) (r : ℚ) {J : ℂ → ℂ} {A : ℂ}
    (hJ : ∀ z, 0<z.im → HasDerivAt J (c*h z) z)
    (h0 : Tendsto J (comap Complex.im atTop) (𝓝 0))
    (hb : Tendsto J (cusp (4*(r:ℝ))) (𝓝 A)) : periodSymbol F r = A := by
  let f (t : ℝ) := F ((r:ℝ) +ᵥ ofComplex (I*t))
  let g (t : ℝ) := if t=0 then A else J (path r t)
  have hfall (t : ℝ) (ht : 0<t) : f t = h (path r t) := by
    unfold f
    rw [hF,coe_vadd,ofComplex_apply_of_im_pos (by simpa using ht)]
    rfl
  have hder (t : ℝ) (ht : 0<t) : HasDerivAt g (-(2*(Real.pi:ℂ))*f t) t := by
    have hd := (hJ (path r t) (by rw [path_im]; positivity)).comp (t:ℂ) (path_deriv r t) |>.comp_ofReal
    have hh : c*h (path r t)*(4*I) = -(2*(Real.pi:ℂ))*f t := by
      rw [hfall t ht,c]
      linear_combination (2*(Real.pi:ℂ)*h (path r t))*I_sq
    rw [hh] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht.ne'] with u hu
    simp [g,hu,Function.comp_def]
  have hg : ContinuousWithinAt g (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    change Tendsto g _ (𝓝 (g 0))
    simp only [g,if_pos rfl]
    apply (hb.comp (tendsto_path_bottom r)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [ne_of_gt (show 0<t from ht)]
  have hg' : Tendsto g atTop (𝓝 0) := by
    apply (h0.comp (tendsto_path_top r)).congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [g,ht.ne',Function.comp_def]
  have hi : IntegrableOn f (Ioi 0) := integrable_translate hw F r
  have e := integral_Ioi_of_hasDerivAt_of_tendsto hg hder (hi.const_mul (-(2*(Real.pi:ℂ)))) hg'
  rw [integral_const_mul,show g 0 = A by simp [g],zero_sub] at e
  change 2*(Real.pi:ℂ)*(∫ t in Ioi (0:ℝ), f t) = A
  linear_combination -e

end TunnellFricke
end

section
/- The base central value as one explicit eta integral. -/

namespace TunnellFricke

open MeasureTheory Set TunnellCMLSeries TunnellGaussian TunnellModularSymbol Finset
open UpperHalfPlane hiding I

noncomputable def baseConstant : ℂ :=
  (2*Real.pi:ℂ) * ∫ t in Ioi (0:ℝ), h (4*(Complex.I*t))

lemma zero_symbol {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2)
    (hF : ∀ z : ℍ, F z = h (4*(z:ℂ))) : periodSymbol F 0 = baseConstant := by
  unfold periodSymbol baseConstant
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [zero_vadd,hF,ofComplex_apply_of_im_pos (by simpa using ht : 0<(Complex.I*(t:ℂ)).im)]

end TunnellFricke
end

section
/- Finite, explicitly computable normalized rational-cusp evaluations of the quadratic twists. -/

namespace TunnellFiniteSymbols
open TunnellFricke TunnellCuspEuclid TunnellTwistCharacter TunnellModularSymbol
open TunnellCMLSeries UpperHalfPlane Finset
open Set Filter
open scoped Topology

/- The real Gaussian modular-symbol sum at the cusps 4j/n, with the conductor-32 winding symbol
normalized to one. -/
def winding (n : ℕ) : ℤ := ∑ j ∈ range n, jacobiSym j n * (symbol (4*(j:ℤ)) n).im

noncomputable def tau (n : ℕ) [NeZero n] : ℂ := gaussSum (oddCharacter n) ZMod.stdAddChar

lemma paired {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw : Γ.strictWidthInfty=1) (F : CuspForm Γ 2)
    (hF : ∀ z : ℍ, F z=h (4*(z:ℂ))) (n j : ℕ) (hn : 0<n) :
    periodSymbol F ((j:ℝ)/n) - periodSymbol F (-(j:ℝ)/n) =
      2*Complex.I*((symbol (4*(j:ℤ)) n).im:ℂ)*baseConstant := by
  obtain ⟨J,hJ,h0,hT,C,hW⟩ := primitive
  obtain ⟨hz,_,_,_⟩ := cusp_rules h0 hT hW
  have e0 := symbol_eq_boundary hw F hF 0 hJ h0 (A:=C) (by simpa [Bound] using hz)
  have hC : C=baseConstant := by simpa only [Rat.cast_zero,zero_symbol F hF] using e0.symm
  let r : ℚ := (j:ℚ)/n
  have he : 4*(r:ℝ)=((4*(j:ℤ):ℤ):ℝ)/n := by dsimp [r]; push_cast; ring
  obtain ⟨hp,hm⟩ := cusp_value h0 hT hW (4*(j:ℤ)) n hn
  have e1 := symbol_eq_boundary hw F hF r hJ h0 (A:=((symbol (4*(j:ℤ)) n:GaussianInt):ℂ)*C) (by
    simpa only [Bound,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,he] using hp)
  have e2 := symbol_eq_boundary hw F hF (-r) hJ h0 (A:=((star (symbol (4*(j:ℤ)) n):GaussianInt):ℂ)*C) (by
    simpa only [Bound,Rat.cast_neg,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,mul_neg,he] using hm)
  rw [hC] at e1 e2
  have hsum := congrArg₂ (·-·) e1 e2
  simp only [r,Rat.cast_neg,Rat.cast_div,Rat.cast_natCast,←neg_div,←sub_mul] at hsum
  rw [hsum]
  congr 1
  simp [GaussianInt.toComplex_def]
  ring

lemma base_support {H : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm H 2)
    (hfc : ∀ m : ℕ, (qExpansion 1 F).coeff m = (((Polynomial.X *
      ∏ i ∈ Finset.Icc 1 m, ((1-(Polynomial.X:Polynomial ℤ)^(4*i))^2*(1-Polynomial.X^(8*i))^2)).coeff m:ℤ):ℂ))
    (m : ℕ) (h : m%4≠1) : (qExpansion 1 F).coeff m = 0 := by
  rw [hfc,TunnellInert.eta_zero_of_mod_four h,Int.cast_zero]

/- The central value of the twist of the base form by the Jacobi symbol modulo n is the winding
number times the base central value, up to the Gauss sum. -/
lemma twist_sum (n : ℕ) [NeZero n] (hn : n%4=3) (hs : Squarefree n)
    {H : Subgroup (GL (Fin 2) ℝ)} [H.IsArithmetic] (hw : H.strictWidthInfty=1) (F : CuspForm H 2)
    (hF : ∀ z : ℍ, F z=h (4*(z:ℂ))) (hF0 : ∀ m : ℕ, m%4≠1 → (qExpansion 1 F).coeff m = 0) :
    ∃ (K : Subgroup (GL (Fin 2) ℝ)) (hK : K.IsArithmetic) (_ : K.strictWidthInfty = 1)
      (G : CuspForm K 2),
      (∀ m : ℕ, (qExpansion 1 G).coeff m = (weight n m:ℂ) * (qExpansion 1 F).coeff m) ∧
      tau n * ModularForm.L (by decide : (0:ℤ)<2) G 1 = Complex.I*(winding n:ℂ)*baseConstant := by
  obtain ⟨K,hK,kw,G,ht,hv,hv'⟩ := jacobi_twist_integral hn hs hw F hF0
  refine ⟨K,hK,kw,G,ht,?_⟩
  letI : K.IsArithmetic := hK
  let M := ModularForm.L (by decide : (0:ℤ)<2) G
  let χ := oddCharacter n
  let P (j : ZMod n) := periodSymbol F ((j.val:ℝ)/n)
  let Q (j : ZMod n) := periodSymbol F (-(j.val:ℝ)/n)
  have sum2 : (∑ j, χ j*P j) - ∑ j, χ j*Q j = 2*Complex.I*(winding n:ℂ)*baseConstant := by
    calc _ = ∑ j, χ j*(P j-Q j) := by simp [mul_sub,Finset.sum_sub_distrib]
         _ = ∑ j : ZMod n, (fun k : ℕ => (jacobiSym k n:ℂ)*
              (2*Complex.I*((symbol (4*(k:ℤ)) n).im:ℂ)*baseConstant)) j.val := by
           apply Finset.sum_congr rfl
           intro j _
           simp only [P,Q,paired hw F hF n _ (NeZero.pos n)]
           rfl
         _ = _ := by
           refine (zmod_sum_range n (fun k : ℕ => (jacobiSym k n:ℂ)*
              (2*Complex.I*((symbol (4*(k:ℤ)) n).im:ℂ)*baseConstant))).trans ?_
           unfold winding
           simp only [Int.cast_sum,Int.cast_mul,Finset.mul_sum,Finset.sum_mul]
           apply Finset.sum_congr rfl
           intro j _
           ring
  change gaussSum χ ZMod.stdAddChar * M 1 = _
  change gaussSum χ ZMod.stdAddChar * M 1 = ∑ j, χ j*P j at hv
  change gaussSum χ ZMod.stdAddChar * M 1 = -∑ j, χ j*Q j at hv'
  linear_combination hv/2 + hv'/2 + sum2/2

end TunnellFiniteSymbols
end

section
/- Eta quotients for the Fermat-quartic modular parameter. -/

namespace TunnellLambda
open Complex hiding eta
open ModularForm EisensteinSeries Set Function Filter
open UpperHalfPlane hiding I
open scoped Topology Real ComplexOrder

noncomputable def U (z : ℂ) : ℂ := 16*(eta (8*z)/eta (2*z))^8

lemma qParam_imag (h t : ℝ) : Periodic.qParam h (I*t) = (Real.exp (-2*Real.pi*t/h):ℝ) := by
  rw [Periodic.qParam,ofReal_exp]
  congr 1
  push_cast
  linear_combination (2*(Real.pi:ℂ)*t/h)*I_sq

noncomputable def etaR (t : ℝ) : ℝ := Real.exp (-2*Real.pi*t/24)*∏' n : ℕ, (1-Real.exp (-2*Real.pi*t)^(n+1))

lemma eta_imag (t : ℝ) : eta (I*t) = (etaR t:ℂ) := by
  have hh := (RCLike.isUniformEmbedding_ofReal (𝕜:=ℂ)).isClosedEmbedding.map_tprod
    (L:=SummationFilter.unconditional ℕ) (g:=Complex.ofRealHom.toMonoidHom) (fun n : ℕ => 1-Real.exp (-2*Real.pi*t)^(n+1))
  unfold eta etaR eta_q
  rw [qParam_imag,qParam_imag,ofReal_mul]
  simp only [RingHom.toMonoidHom_eq_coe,MonoidHom.coe_coe,ofRealHom_eq_coe] at hh
  simp only [ofReal_sub,ofReal_one,ofReal_pow] at hh
  simpa only [div_one] using congrArg (fun w : ℂ => (Real.exp (-2*Real.pi*t/24):ℂ)*w) hh.symm

lemma etaR_pos {t : ℝ} (ht : 0<t) : 0<etaR t := by
  have hq : Real.exp (-2*Real.pi*t)<1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos ht])
  have h0 : 0 ≤ etaR t := mul_nonneg (Real.exp_pos _).le (tprod_nonneg (fun n =>
    sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le hq.le)))
  apply lt_of_le_of_ne h0
  intro h
  have hn : eta (I*t) ≠ 0 := eta_ne_zero (show I*t∈upperHalfPlaneSet by change 0<(I*t).im; simpa [mul_im])
  exact hn (by rw [eta_imag,←h,ofReal_zero])

end TunnellLambda
end

section
/- Reality and positivity of the eta differential on the imaginary axis. -/

namespace TunnellFricke

open Complex hiding eta
open ModularForm Function MeasureTheory Set Filter
open scoped Topology

lemma eta_imag {t : ℝ} (ht : 0<t) : ∃ x : ℝ, 0<x ∧ eta (I*t) = x :=
  ⟨TunnellLambda.etaR t,TunnellLambda.etaR_pos ht,TunnellLambda.eta_imag t⟩

noncomputable def imaginaryValue (t : ℝ) := (h (4*(I*t))).re

lemma imaginary_cast {t : ℝ} (ht : 0<t) :
    0 < imaginaryValue t ∧ h (4*(I*t)) = (imaginaryValue t:ℂ) := by
  obtain ⟨a,ha,he⟩ := eta_imag (show 0<4*t by positivity)
  obtain ⟨b,hb,hf⟩ := eta_imag (show 0<8*t by positivity)
  have v : h (4*(I*t)) = ((a^2*b^2:ℝ):ℂ) := by
    rw [h,show 4*(I*(t:ℂ)) = I*((4*t:ℝ):ℂ) by push_cast; ring,
      show 2*(I*(((4*t:ℝ):ℂ))) = I*((8*t:ℝ):ℂ) by push_cast; ring,he,hf]
    push_cast
    rfl
  simp only [imaginaryValue,v,ofReal_re]
  exact ⟨by positivity,trivial⟩

lemma baseConstant_real : baseConstant = ((2*Real.pi*(∫ t in Ioi (0:ℝ), imaginaryValue t):ℝ):ℂ) := by
  unfold baseConstant
  push_cast
  rw [← integral_complex_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun t ht => (imaginary_cast ht).2

end TunnellFricke
end

section
/- The base central value is a positive real number. -/

namespace TunnellFiniteSymbols
open TunnellFricke TunnellModularSymbol TunnellTwistCharacter
open Set Filter MeasureTheory UpperHalfPlane
open scoped Topology

lemma base_ne_zero : baseConstant ≠ 0 := by
  rw [baseConstant_real,Complex.ofReal_ne_zero]
  apply (mul_pos (by positivity : 0<2*Real.pi) _).ne'
  obtain ⟨H,hH,hw,F,hF,_⟩ := TunnellEtaValue.actual_form
  letI : H.IsArithmetic := hH
  have hi : IntegrableOn imaginaryValue (Ioi (0:ℝ)) := by
    have hr := (integrable_vertical F).re
    apply hr.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change (F (ofComplex (Complex.I*t))).re = (h (4*(Complex.I*t))).re
    rw [hF,ofComplex_apply_of_im_pos (by simpa using (show 0<t from ht) : 0<(Complex.I*(t:ℂ)).im)]
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi).mpr
  · have hs : Function.support imaginaryValue ∩ Ioi (0:ℝ) = Ioi 0 :=
      inter_eq_right.mpr (fun _ ht => (imaginary_cast ht).1.ne')
    rw [hs,Real.volume_Ioi]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (imaginary_cast ht).1.le

end TunnellFiniteSymbols
end

section
/- Bounds for the regularized summand with a variable shortest-vector scale. -/
namespace TunnellRankinMajorant
open Complex TunnellCMRegularized
noncomputable section

lemma kernel_grid {K : ℕ} {s w : ℂ} {t : ℝ} (ht : 1≤t) (hs : 3/4<s.re)
    (hK : 2*s.re≤K) (hw : w≠0 → t⁻¹≤‖w‖) : ‖kernel s w‖≤t^K := by
  by_cases h0 : w=0
  · simp [h0,kernel,pow_nonneg (by linarith : 0≤t)]
  rw [norm_kernel _ _ h0]
  have hp := norm_pos_iff.mpr h0
  have ht' : 0<t := by linarith
  by_cases h : 1≤‖w‖
  · exact (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)).trans (one_le_pow₀ ht)
  · calc
      _ ≤ ‖w‖^(-(K:ℝ)) := Real.rpow_le_rpow_of_exponent_ge hp (le_of_not_ge h) (by linarith)
      _ ≤ (t⁻¹)^(-(K:ℝ)) := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr ht') (hw h0) (neg_nonpos.mpr (Nat.cast_nonneg _))
      _ = _ := by rw [Real.rpow_neg (inv_nonneg.mpr ht'.le),Real.rpow_natCast,inv_pow,inv_inv]

lemma difference_grid {K : ℕ} {s w z : ℂ} {t : ℝ} (ht : 1≤t) (hs : 3/4<s.re)
    (hK : 2*s.re≤K) (a : ℕ)
    (h₀ : w≠0 → t⁻¹≤‖w‖) (h₁ : w+z≠0 → t⁻¹≤‖w+z‖)
    (h₂ : w+(a:ℂ)*z≠0 → t⁻¹≤‖w+(a:ℂ)*z‖) :
    ‖difference a z w s‖≤(2*(a:ℝ)^2+2*a)*t^K := by
  have ha (u : ℂ) (hu : u≠0 → t⁻¹≤‖u‖) := kernel_grid ht hs hK hu
  unfold difference
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ (a:ℝ)^2*(t^K+t^K)+a*(t^K+t^K) := by
      apply add_le_add <;> apply mul_le_mul_of_nonneg_left _ (by positivity)
      · exact (norm_sub_le _ _).trans (add_le_add (ha _ h₁) (ha _ h₀))
      · exact (norm_sub_le _ _).trans (add_le_add (ha _ h₂) (ha _ h₀))
    _ = _ := by ring

lemma difference_tail {R : ℝ} (hR : 0≤R) (a : ℕ) (z : ℂ) :
    ∃ A C : ℝ, 1≤A ∧ 0≤C ∧ ∀ s w : ℂ, ‖s‖≤R → 3/4<s.re → A≤‖w‖ →
      ‖difference a z w s‖*(1+‖w‖)^(5/2:ℝ)≤C := by
  let M := max 1 (a:ℝ)
  let A := max 1 (max (2*M*‖z‖) (3*R*M*‖z‖))
  let C := ((a:ℝ)^2+(a:ℝ)^3)*(9*R^2+8*R)*‖z‖^2
  have hC : 0≤C := by dsimp [C]; positivity
  have hM : 1≤M := le_max_left _ _
  have ha : (a:ℝ)≤M := le_max_right _ _
  refine ⟨A,C*2^(5/2:ℝ),le_max_left _ _,by positivity,?_⟩
  intro s w hsr hs hw
  have h1 : 1≤‖w‖ := (le_max_left _ _).trans hw
  have hp : 0<‖w‖ := by linarith
  have h2 : 2*M*‖z‖≤‖w‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hw)
  have h3 : 3*R*M*‖z‖≤‖w‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hw)
  have hzf (b : ℝ) (hb : 0≤b) (he : b≤M) : b*(‖z‖/‖w‖)≤1/2 ∧ 3*R*(b*(‖z‖/‖w‖))≤1 := by
    constructor
    · rw [←mul_div_assoc,div_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg z)]
    · rw [←mul_assoc,←mul_div_assoc,div_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_right he (mul_nonneg hR (norm_nonneg z))]
  obtain ⟨hu,hsu⟩ := hzf 1 zero_le_one hM
  obtain ⟨hv,hsv⟩ := hzf _ (Nat.cast_nonneg a) ha
  simp only [one_mul] at hu hsu
  have e := difference_bound (s:=s) (z:=z) (w:=w) (norm_pos_iff.mp hp) hsr a
    (by simpa [norm_div] using hu) (by simpa [norm_mul,norm_div] using hv)
    (by simpa [norm_div] using hsu) (by simpa [norm_mul,norm_div] using hsv)
  have he : ‖difference a z w s‖ ≤ C*‖w‖^(-(5/2):ℝ) :=
    e.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) hC)
  have hh : (1+‖w‖)^(5/2:ℝ)≤(2*‖w‖)^(5/2:ℝ) := by gcongr <;> linarith
  apply (mul_le_mul he hh (by positivity) (by positivity)).trans
  rw [Real.mul_rpow (by norm_num) hp.le,Real.rpow_neg hp.le]
  have hn := (Real.rpow_pos_of_pos hp (5/2)).ne'
  field_simp <;> exact le_rfl

lemma summand_weight {K : ℕ} {R : ℝ} (hR : 0≤R) (a : ℕ) (z : ℂ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {s w : ℂ} {t u : ℝ}, 1≤t → 0≤u → ‖s‖≤R → 3/4<s.re → 2*s.re≤K →
      1+u≤t*(1+‖w‖) → (w≠0 → t⁻¹≤‖w‖) → (w+z≠0 → t⁻¹≤‖w+z‖) →
      (w+(a:ℂ)*z≠0 → t⁻¹≤‖w+(a:ℂ)*z‖) →
      ‖difference a z w s‖ ≤ C*t^(K+3)*(1+u)^(-(5/2):ℝ) := by
  obtain ⟨A,B,hA,hB,h⟩ := difference_tail hR a z
  let C := max B ((2*(a:ℝ)^2+2*a)*(1+A)^(5/2:ℝ))
  have hC : 0≤C := hB.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro s w t u ht hu hs hs' hK hw h₀ h₁ h₂
  have ht₀ : 0<t := by linarith
  have hm : ‖difference a z w s‖*(1+‖w‖)^(5/2:ℝ)≤C*t^K := by
    by_cases hw' : A≤‖w‖
    · exact (h _ _ hs hs' hw').trans ((le_max_left _ _).trans (le_mul_of_one_le_right hC (one_le_pow₀ ht)))
    · have e := difference_grid ht hs' hK a h₀ h₁ h₂
      have hh : (1+‖w‖)^(5/2:ℝ) ≤ (1+A)^(5/2:ℝ) := by gcongr; linarith
      calc
        _ ≤ ((2*(a:ℝ)^2+2*a)*t^K)*(1+A)^(5/2:ℝ) := mul_le_mul e hh (by positivity) (by positivity)
        _ = ((2*(a:ℝ)^2+2*a)*(1+A)^(5/2:ℝ))*t^K := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hcomp := Real.rpow_le_rpow (by positivity : 0≤1+u) hw (by norm_num : 0≤(5/2:ℝ))
  rw [Real.mul_rpow ht₀.le (by positivity)] at hcomp
  rw [Real.rpow_neg (by positivity : 0≤1+u),←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
  calc
    _ ≤ ‖difference a z w s‖*(t^(5/2:ℝ)*(1+‖w‖)^(5/2:ℝ)) := mul_le_mul_of_nonneg_left hcomp (norm_nonneg _)
    _ = (‖difference a z w s‖*(1+‖w‖)^(5/2:ℝ))*t^(5/2:ℝ) := by ring
    _ ≤ C*t^K*t^3 := mul_le_mul hm (by exact_mod_cast Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (5/2:ℝ)≤(3:ℕ))) (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; ring
end
end TunnellRankinMajorant
end

section
/- A single scale controls shortest shifted vectors and coordinate distortion on ℍ. -/
namespace TunnellRankinMajorant
open Complex TunnellRankinEisenstein TunnellCMRegularized
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

def vector (k : ℕ) (z : ℍ) (p : ℤ×ℤ) : ℂ := (p.1:ℂ)+(p.2:ℂ)*((k:ℂ)*conj (z:ℂ))

def scale (N k : ℕ) (z : ℍ) := ((N:ℝ)+2+k*|z.re|)*(1+1/z.im)

lemma scale_base (N k : ℕ) (z : ℍ) : 1≤ scale N k z ∧ (N:ℝ)≤ scale N k z ∧ 1≤ scale N k z*z.im := by
  let A : ℝ := N+2+k*|z.re|
  have hA : 1≤A := by dsimp [A]; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg z.re), Nat.cast_nonneg (α:=ℝ) N]
  have hn : (N:ℝ)≤A := by dsimp [A]; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg z.re), Nat.cast_nonneg (α:=ℝ) N]
  have h1 : 1≤1+1/z.im := by linarith [one_div_pos.mpr z.im_pos]
  change 1≤A*(1+1/z.im) ∧ (N:ℝ)≤A*(1+1/z.im) ∧ 1≤A*(1+1/z.im)*z.im
  have he : (1+1/z.im)*z.im=z.im+1 := by field_simp [z.im_ne_zero]
  rw [mul_assoc,he]
  exact ⟨one_le_mul_of_one_le_of_one_le hA h1,hn.trans (le_mul_of_one_le_right (by linarith) h1),
    one_le_mul_of_one_le_of_one_le hA (by linarith [z.im_pos])⟩

lemma im_vector (k : ℕ) (z : ℍ) (p : ℤ×ℤ) :
    |(vector k z p).im|=|(p.2:ℝ)| *(k:ℝ)*z.im := by
  simp [vector,Complex.mul_im,Complex.mul_re,abs_mul,abs_of_pos z.im_pos,mul_assoc]

lemma re_vector (k : ℕ) (z : ℍ) (p : ℤ×ℤ) :
    (vector k z p).re=(p.1:ℝ)+(p.2:ℝ)*(k:ℝ)*z.re := by
  simp [vector,Complex.mul_re,mul_assoc]

lemma distortion (N k : ℕ) [NeZero k] (z : ℍ) (p : ℤ×ℤ) :
    1+‖vector 1 UpperHalfPlane.I p‖≤ scale N k z*(1+‖vector k z p‖) := by
  let W := vector k z p
  let B := (1+1/z.im)
  have hB : 1≤B := by dsimp [B]; linarith [one_div_pos.mpr z.im_pos]
  have hk : 1≤(k:ℝ) := by exact_mod_cast NeZero.pos k
  have hbi := (im_vector k z p) ▸ abs_im_le_norm W
  have hB' : 1≤B*z.im := by
    have he : B*z.im=z.im+1 := by dsimp [B]; field_simp [z.im_ne_zero]
    rw [he]; linarith [z.im_pos]
  have hl : |(p.2:ℝ)|≤B*‖W‖ := calc
    _ ≤ |(p.2:ℝ)| *(k*(B*z.im)) := le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hk hB')
    _ = B*(|(p.2:ℝ)| *k*z.im) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbi (by linarith)
  have hj : |(p.1:ℝ)|≤‖W‖+k*|z.re| *|(p.2:ℝ)| := by
    rw [show (p.1:ℝ)=W.re-(p.2:ℝ)*k*z.re by rw [re_vector]; ring]
    apply (show |W.re-(p.2:ℝ)*k*z.re|≤|W.re|+|(p.2:ℝ)*k*z.re| by simpa using abs_sub_le W.re 0 ((p.2:ℝ)*k*z.re)).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)]
    linarith [abs_re_le_norm W,show |(p.2:ℝ)| *(k:ℝ)*|z.re|=k*|z.re| *|(p.2:ℝ)| by ring]
  have h0 : ‖vector 1 UpperHalfPlane.I p‖ ≤ |(p.1:ℝ)|+|(p.2:ℝ)| := by
    apply (norm_add_le _ _).trans
    simp [norm_mul,Complex.norm_intCast]
  have hm : k*|z.re| *|(p.2:ℝ)|≤k*|z.re| *(B*‖W‖) := mul_le_mul_of_nonneg_left hl (by positivity)
  have hS := (scale_base N k z).1
  change 1+_≤ scale N k z*(1+‖W‖)
  rw [mul_add,mul_one]
  apply add_le_add hS
  calc
    _ ≤ ‖W‖+k*|z.re| *(B*‖W‖)+B*‖W‖ := h0.trans (add_le_add (hj.trans (add_le_add le_rfl hm)) hl)
    _ ≤ _ := by
      change _≤((N:ℝ)+2+k*|z.re|)*B*‖W‖
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (mul_nonneg (by linarith : 0≤B) (norm_nonneg W)),
        mul_nonneg (sub_nonneg.mpr hB) (norm_nonneg W)]

lemma grid (N k : ℕ) [NeZero N] [NeZero k] (z : ℍ) (p : ℤ×ℤ) (m : ℤ)
    (hn : vector k z p+(m:ℂ)/N≠0) : (scale N k z)⁻¹≤‖vector k z p+(m:ℂ)/N‖ := by
  obtain ⟨h1,hN,hy⟩ := scale_base N k z
  have hp : 0<scale N k z := by linarith
  have npos : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have nC : (N:ℂ)≠0 := by exact_mod_cast (NeZero.ne N)
  by_cases h : p.2=0
  · let j := p.1*(N:ℤ)+m
    have he : vector k z p+(m:ℂ)/N=(j:ℂ)/N := by simp [vector,h,j,add_div,nC]
    have hj : j≠0 := by intro e; exact hn (by rw [he,e]; simp)
    have hJ : 1≤|(j:ℝ)| := by exact_mod_cast (show 1≤|j| from abs_pos.mpr hj)
    rw [he,norm_div,Complex.norm_intCast,Complex.norm_natCast,←one_div]
    exact div_le_div₀ (by positivity) hJ npos hN
  · have hz : (scale N k z)⁻¹≤z.im := by rw [←one_div,div_le_iff₀ hp]; linarith
    have hP : 1≤|(p.2:ℝ)| := by exact_mod_cast (show 1≤|p.2| from abs_pos.mpr h)
    have hk : 1≤(k:ℝ) := by exact_mod_cast NeZero.pos k
    have e : (vector k z p+(m:ℂ)/N).im=(vector k z p).im := by simp [Complex.div_im]
    apply hz.trans
    calc
      _ ≤ |(p.2:ℝ)| *(k:ℝ)*z.im := le_mul_of_one_le_left z.im_pos.le (one_le_mul_of_one_le_of_one_le hP hk)
      _ = |(vector k z p+(m:ℂ)/N).im| := by rw [e,im_vector]
      _ ≤ _ := abs_im_le_norm _
end
end TunnellRankinMajorant
end

section
/- A uniform polynomial growth bound for the actual continued lattice sum (uniform on |s| ≤ 12). -/
namespace TunnellRankinMajorant
open Complex TunnellRankinEisenstein TunnellCMRegularized Filter Finset
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

lemma period_vector (k : ℕ) [NeZero k] (z : ℍ) (p : ℤ×ℤ) :
    ((periods k z).latticeEquivProd.symm p:ℂ)=vector k z p := by
  rw [PeriodPair.latticeEquiv_symm_apply]
  simp [periods,vector]

lemma summable_fixed : Summable (fun p : ℤ×ℤ => (1+‖vector 1 UpperHalfPlane.I p‖)^(-(5/2):ℝ)) := by
  let L := periods 1 UpperHalfPlane.I
  have h := ZLattice.summable_norm_rpow L.lattice (-(5/2):ℝ) (by simp; norm_num)
  have h0 : Summable (fun w : L.lattice => if w=0 then (1:ℝ) else 0) := (hasSum_ite_eq 0 1).summable
  have ha : Summable (fun w : L.lattice => (1+‖(w:ℂ)‖)^(-(5/2):ℝ)) := by
    apply (h.add h0).of_nonneg_of_le (fun _ => by positivity)
    intro w
    by_cases e : w=0
    · subst w; norm_num
    · have hw : (w:ℂ)≠0 := fun hz => e (Subtype.ext hz)
      simpa [e] using Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hw) (show ‖(w:ℂ)‖≤1+‖(w:ℂ)‖ by linarith) (by norm_num : -(5/2:ℝ)≤0)
  have he := (L.latticeEquivProd.symm.toEquiv.summable_iff).mpr ha
  apply he.congr
  intro p
  change (1+‖((periods 1 UpperHalfPlane.I).latticeEquivProd.symm p:ℂ)‖)^(-(5/2):ℝ)=_
  rw [period_vector]

lemma periodized (k : ℕ) [NeZero k] (z : ℍ) (a : ℕ) (q s : ℂ) :
    regularized (periods k z) a q s=∑' p : ℤ×ℤ,difference a q (vector k z p) s := by
  unfold regularized
  rw [← (periods k z).latticeEquivProd.symm.toEquiv.tsum_eq (fun w : (periods k z).lattice => difference a q w s)]
  apply tsum_congr
  intro p
  rw [←period_vector]
  rfl

lemma shifted_bound (N k : ℕ) [NeZero N] [NeZero k] (a m : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (z : ℍ) {s : ℂ}, ‖s‖≤12 → 3/4<s.re →
      ‖regularized (periods k z) a ((m:ℂ)/N) s‖≤C*(scale N k z)^27 := by
  obtain ⟨D,hD,h⟩ := summand_weight (K:=24) (show (0:ℝ)≤12 by norm_num) a ((m:ℂ)/N)
  let W (p : ℤ×ℤ) := (1+‖vector 1 UpperHalfPlane.I p‖)^(-(5/2):ℝ)
  refine ⟨D*(∑' p,W p),mul_nonneg hD (tsum_nonneg fun _ => by dsimp [W]; positivity),?_⟩
  intro z s hs hDmn
  have tpos := (scale_base N k z).1
  have e (p : ℤ×ℤ) : ‖difference a ((m:ℂ)/N) (vector k z p) s‖≤D*scale N k z^27*W p := by
    apply h tpos (norm_nonneg _) hs hDmn (by norm_num; linarith [Complex.re_le_norm s]) (distortion _ _ _ _)
    · simpa using grid N k z p 0
    · simpa using grid N k z p (m:ℤ)
    · simpa [mul_div_assoc] using grid N k z p ((a:ℤ)*m)
  have hsum : Summable (fun p => D*scale N k z^27*W p) := summable_fixed.mul_left _
  rw [periodized]
  apply (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) e)).trans
  apply (Summable.tsum_le_tsum e (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) e) hsum).trans
  rw [tsum_mul_left]
  exact le_of_eq (by ring)

theorem regular_bound (N k : ℕ) [NeZero N] [NeZero k] (χ : ZMod N→ℂ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (z : ℍ) {s : ℂ}, ‖s‖≤12 → 3/4<s.re → ‖regular N k χ z s‖≤C*scale N k z^27 := by
  classical
  choose C hC hh using fun r : ZMod N => shifted_bound N k (aux N) r.val
  let A := ∑ r : ZMod N, ‖χ r‖*C r
  let B := ‖(aux N:ℂ)^2-(aux N:ℂ)‖
  have hA : 0≤A := sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (hC _)
  have hB : 0<B := norm_pos_iff.mpr (aux_ne N)
  refine ⟨A/B,div_nonneg hA hB.le,?_⟩
  intro z s hs hs'
  change ‖(∑ r : ZMod N, χ r*regularized (periods k z) (aux N) ((r.val:ℂ)/N) s) / _‖≤_
  rw [norm_div]
  change _/B≤_
  rw [div_le_iff₀ hB]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul]
  calc
    _ ≤ ∑ r : ZMod N, ‖χ r‖*(C r*scale N k z^27) :=
      sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hh r z hs hs') (norm_nonneg _)
    _ = A*scale N k z^27 := by simp [A,sum_mul,mul_assoc]
    _ = A/B*scale N k z^27*B := by field_simp
end
end TunnellRankinMajorant
end

section
/- Polynomial growth of the continued Eisenstein series, valid throughout the upper half-plane. -/
namespace TunnellRankinMajorant
open Complex Matrix MatrixGroups ModularGroup TunnellRankinEisenstein TunnellCMRegularized
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

def size (z : ℍ) := 1+‖(z:ℂ)‖+1/z.im

lemma size_one (z : ℍ) : 1≤ size z := by
  dsimp [size]; linarith [norm_nonneg (z:ℂ),one_div_pos.mpr z.im_pos]

lemma size_im (z : ℍ) : z.im≤ size z := by
  have e : z.im≤‖(z:ℂ)‖ := Complex.im_le_norm _
  dsimp [size]; linarith [one_div_pos.mpr z.im_pos]

lemma size_inv (z : ℍ) : 1/z.im≤ size z := by
  dsimp [size]; linarith [norm_nonneg (z:ℂ)]

lemma scale_le (N k : ℕ) (z : ℍ) : scale N k z≤((N:ℝ)+2+k)*size z^2 := by
  have h := size_one z
  have hr : |z.re|≤ size z := by
    have e : |z.re|≤‖(z:ℂ)‖ := abs_re_le_norm _
    dsimp [size]; linarith [one_div_pos.mpr z.im_pos]
  have h₁ : (N:ℝ)+2+k*|z.re|≤((N:ℝ)+2+k)*size z := by
    nlinarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) k),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sub_nonneg.mpr h)]
  have h₂ : 1+1/z.im≤ size z := by dsimp [size]; linarith [norm_nonneg (z:ℂ)]
  change _ * _ ≤ _
  calc
    _ ≤ (((N:ℝ)+2+k)*size z)*size z := mul_le_mul h₁ h₂ (by linarith [one_div_pos.mpr z.im_pos]) (by positivity)
    _ = _ := by ring

lemma height_power {s : ℂ} (hs : ‖s‖≤12) (hs' : 3/4<s.re) (z : ℍ) :
    ‖(z.im:ℂ)^(s-1)‖≤ size z^12 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos z.im_pos,Complex.sub_re,Complex.one_re]
  have h := size_one z
  by_cases hy : 1≤ z.im
  · have he : s.re-1≤(12:ℕ) := by norm_num; linarith [Complex.re_le_norm s]
    rw [←Real.rpow_natCast (size z)]
    exact (Real.rpow_le_rpow_of_exponent_le hy he).trans (Real.rpow_le_rpow z.im_pos.le (size_im z) (by positivity))
  · apply (Real.rpow_le_rpow_of_exponent_ge z.im_pos (le_of_not_ge hy) (show (-1:ℝ)≤ s.re-1 by linarith)).trans
    rw [Real.rpow_neg_one,←one_div]
    exact (size_inv z).trans (le_self_pow₀ h (by decide))

end
end TunnellRankinMajorant
end

section
namespace TunnellRankinMajorant
open Complex Matrix MatrixGroups ModularGroup TunnellRankinEisenstein TunnellCMRegularized
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

theorem eisenstein_bound {N k : ℕ} [NeZero N] [NeZero k] (χ : DirichletCharacter ℂ N) :
    ∃ C : ℝ, 0≤ C ∧ ∀ (z : ℍ) {s : ℂ}, ‖s‖≤12 → 3/4<s.re →
      ‖eisenstein (k:=k) χ z s‖≤ C*(size z)^66 := by
  obtain ⟨B,hB,hh⟩ := regular_bound N k χ
  refine ⟨B*((N:ℝ)+2+k)^27,by positivity,?_⟩
  intro z s hs hs'
  have h1 := size_one z
  have h2 := (scale_base N k z).1
  have hN : 1≤(N:ℝ) := by exact_mod_cast NeZero.pos N
  have hker : ‖kernel s (N:ℂ)‖≤1 := by
    rw [norm_kernel _ _ (by exact_mod_cast NeZero.ne N),Complex.norm_natCast]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  rw [eisenstein,norm_mul,norm_mul]
  calc
    _ ≤ (size z^12*1)*(B*scale N k z^27) := by
      apply mul_le_mul (mul_le_mul (height_power hs hs' z) hker (norm_nonneg _) (by positivity)) (hh z hs hs') (norm_nonneg _) (by positivity)
    _ ≤ size z^12*(B*(((N:ℝ)+2+k)*size z^2)^27) := by rw [mul_one]; gcongr; apply scale_le
    _ = _ := by
      let A : ℝ := N+2+k
      change size z^12*(B*(A*size z^2)^27)=B*A^27*(size z)^66
      rw [mul_pow]
      calc
        _ = B*A^27*((size z)^12*((size z)^2)^27) := by simp only [mul_left_comm,mul_comm,mul_assoc]
        _ = _ := by rw [←pow_mul,←pow_add]

end
end TunnellRankinMajorant
end

section
/- Polynomial distortion at each cusp and rapid decay of the actual conductor-32 newform. -/
namespace TunnellRankinMajorant
open Complex Matrix MatrixGroups ModularGroup Filter Asymptotics Set ConjAct ModularForm
open UpperHalfPlane hiding I
open scoped Pointwise ModularForm
noncomputable section

lemma fd_geometry (z : ℍ) (hz : z∈fd) : 1/2≤z.im ∧ ‖(z:ℂ)‖≤1+z.im := by
  constructor
  · nlinarith [three_le_four_mul_im_sq_of_mem_fd hz,z.im_pos]
  · apply (norm_le_abs_re_add_abs_im _).trans
    change |z.re|+|z.im|≤1+z.im
    rw [abs_of_pos z.im_pos]
    linarith [hz.2]

lemma denom_bounds (g : SL(2,ℤ)) (z : ℍ) (hz : z∈fd) :
    1/2≤‖denom g z‖ ∧ ‖denom g z‖≤ (|(g 1 0:ℝ)|+|(g 1 1:ℝ)|)*(1+z.im) := by
  obtain ⟨hI,hz'⟩ := fd_geometry z hz
  rw [ModularGroup.denom_apply]
  constructor
  · by_cases h : g 1 0=0
    · have e := g.det_coe
      rw [Matrix.det_fin_two,h] at e
      have hd := Int.eq_one_or_neg_one_of_mul_eq_one' (by simpa using e : g 0 0*g 1 1=1)
      rcases hd with ⟨_,ee⟩|⟨_,ee⟩ <;> rw [h,ee] <;> norm_num
    · have H : 1≤|(g 1 0:ℝ)| := by exact_mod_cast (show 1≤|g 1 0| from abs_pos.mpr h)
      apply (hI.trans (le_mul_of_one_le_left z.im_pos.le H)).trans
      apply le_trans _ (abs_im_le_norm _)
      simp [Complex.mul_im,abs_mul,abs_of_pos z.im_pos]
  · apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_intCast,Complex.norm_intCast]
    nlinarith [mul_le_mul_of_nonneg_left hz' (abs_nonneg (g 1 0:ℝ)),mul_nonneg (abs_nonneg (g 1 1:ℝ)) z.im_pos.le]

theorem cusp_size (g : SL(2,ℤ)) :
    ∃ C : ℝ, 1≤C ∧ ∀ (z : ℍ), z∈fd → size (g • z)≤C*(1+z.im)^2 := by
  let A := |(g 0 0:ℝ)|+|(g 0 1:ℝ)|
  let B := |(g 1 0:ℝ)|+|(g 1 1:ℝ)|
  have hA : 0≤A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hB : 0≤B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨1+2*A+2*B^2,by nlinarith [sq_nonneg B],?_⟩
  intro z hz
  let H := 1+z.im
  let J := denom g z
  have hH : 1≤H := by dsimp [H]; linarith [z.im_pos]
  obtain ⟨hI,hz'⟩ := fd_geometry z hz
  obtain ⟨hJ,hβ⟩ := denom_bounds g z hz
  have hj : 0<‖J‖ := norm_pos_iff.mpr (denom_ne_zero _ _)
  have hJ' : ‖J‖≤B*H := hβ
  have hα : ‖(g 0 0:ℂ)*(z:ℂ)+(g 0 1:ℂ)‖≤A*H := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul,Complex.norm_intCast]
    dsimp [A,H]
    nlinarith [mul_le_mul_of_nonneg_left hz' (abs_nonneg (g 0 0:ℝ)),mul_nonneg (abs_nonneg (g 0 1:ℝ)) z.im_pos.le]
  have hnorm : ‖((g • z:ℍ):ℂ)‖≤2*A*H := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change ‖((g 0 0:ℂ)*(z:ℂ)+(g 0 1:ℂ))/J‖≤_
    rw [norm_div,div_le_iff₀ hj]
    apply hα.trans
    change 1/2≤‖J‖ at hJ
    nlinarith [mul_nonneg (mul_nonneg hA (by linarith : 0≤H)) (sub_nonneg.mpr hJ)]
  have hinv : 1/(g • z).im≤2*B^2*H^2 := by
    rw [ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,one_div,inv_div,div_le_iff₀ z.im_pos]
    have hsq := pow_le_pow_left₀ (norm_nonneg J) hJ' 2
    change ‖J‖^2≤_
    nlinarith [mul_nonneg (sq_nonneg (B*H)) (sub_nonneg.mpr hI)]
  unfold size
  change _ ≤ (1+2*A+2*B^2)*H^2
  nlinarith [mul_nonneg (sub_nonneg.mpr hH) (by linarith : 0≤H),mul_nonneg hA (mul_nonneg (sub_nonneg.mpr hH) (by linarith : 0≤H))]

theorem eta_rapid (g : SL(2,ℤ)) (P : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (z : ℍ), z∈fd →
      ‖TunnellEtaValue.etaValue (g • z)‖*(1+z.im)^P≤C := by
  obtain ⟨Γ,hΓ,_,F,hF,_⟩ := TunnellEtaValue.actual_form
  letI : Γ.IsArithmetic := hΓ
  let J := (toConjAct (g:GL (Fin 2) ℝ)⁻¹) • Γ
  letI : J.IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl),map_inv,SpecialLinearGroup.map_mapGL]
      using! Subgroup.IsArithmetic.conj Γ (SpecialLinearGroup.mapGL ℚ g)⁻¹
  let f : CuspForm J 2 := CuspForm.translate F g
  obtain ⟨c,hc,hO⟩ := CuspFormClass.exp_decay_atImInfty' f
  have ho : (fun z : ℍ => f z)=O[atImInfty] fun z => z.im^(-((P+2:ℕ):ℝ)) :=
    hO.trans ((isLittleO_exp_neg_mul_rpow_atTop hc _).isBigO.comp_tendsto tendsto_comap)
  obtain ⟨C,hC⟩ := exists_bound_fundamental_domain_of_isBigO (ModularFormClass.continuous f) ho
  let B := |(g 1 0:ℝ)|+|(g 1 1:ℝ)|
  refine ⟨max 0 C*B^2*3^(P+2),by positivity,?_⟩
  intro z hz
  obtain ⟨hI,hzn⟩ := fd_geometry z hz
  have hH : 1+z.im ≤ 3*z.im := by linarith
  have hB : 0≤B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hj := (denom_bounds g z hz).2
  have he : TunnellEtaValue.etaValue (g • z)=f z*denom g z^2 := by
    change _=((F:ℍ→ℂ) ∣[(2:ℤ)] g) z*_
    rw [ModularForm.SL_slash_apply,TunnellEtaLevel.physical,←hF]
    rw [_root_.zpow_neg,zpow_ofNat]
    field_simp [denom_ne_zero g z]
  have hh (z : ℍ) (hz : z∈fd) : ‖f z‖*z.im^(P+2)≤ max 0 C := by
    have hu := hC z hz
    rw [Real.rpow_neg z.im_pos.le,Real.rpow_natCast,←div_eq_mul_inv,le_div_iff₀ (pow_pos z.im_pos _)] at hu
    exact hu.trans (le_max_right _ _)
  rw [he,norm_mul,norm_pow]
  calc
    _ ≤ ‖f z‖*(B*(1+z.im))^2*(1+z.im)^P := by gcongr
    _ = ‖f z‖*B^2*(1+z.im)^(P+2) := by rw [pow_add]; ring
    _ ≤ ‖f z‖*B^2*(3*z.im)^(P+2) := by gcongr
    _ = (‖f z‖*z.im^(P+2))*B^2*3^(P+2) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr; exact hh z hz
end
end TunnellRankinMajorant
end

section
namespace TunnellRankinMajorant
open Complex Matrix MatrixGroups ModularGroup TunnellRankinEisenstein TunnellCMRegularized
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

lemma vector_meas (k : ℕ) (p : ℤ×ℤ) : Measurable (fun z : ℍ => vector k z p) := by
  unfold vector
  fun_prop

lemma eisenstein_meas {N k : ℕ} [NeZero N] [NeZero k] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    Measurable (fun z : ℍ => eisenstein (k:=k) χ z s) := by
  have hk (f : ℍ→ℂ) (hf : Measurable f) : Measurable (fun z => kernel s (f z)) := by
    apply hf.mul
    apply Complex.continuous_exp.measurable.comp
    exact (Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp hf.norm)).const_mul _
  have hd (a : ℕ) (p : ℤ×ℤ) (u : ℂ) : Measurable (fun z : ℍ => difference a u (vector k z p) s) := by
    unfold difference
    apply Measurable.sub <;> apply Measurable.const_mul <;> apply Measurable.sub <;> apply hk
    · exact (vector_meas k p).add_const _
    · exact vector_meas k p
    · exact (vector_meas k p).add_const _
    · exact vector_meas k p
  simp only [eisenstein,regular,periodized]
  apply Measurable.mul
  · apply Measurable.mul_const
    apply Measurable.pow_const
    exact Complex.continuous_ofReal.measurable.comp UpperHalfPlane.continuous_im.measurable
  · apply Measurable.div_const
    apply Finset.measurable_sum
    intro r _
    exact (Measurable.tsum (fun p => hd _ p _)).const_mul _
end
end TunnellRankinMajorant
end

section
/- A locally holomorphic parameter under a dominated integral, via the Cauchy derivative bound. -/
namespace TunnellRankinParameter
open Complex Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma derivative_meas {F : ℂ→α→ℂ} (hF : ∀ s, Measurable (F s)) {s₀ : ℂ}
    (h : ∀ x, DifferentiableAt ℂ (F · x) s₀) :
    AEStronglyMeasurable (fun x => deriv (F · x) s₀) μ := by
  let hstep (n : ℕ) : ℂ := 1/((n:ℂ)+1)
  have hlim : Tendsto hstep atTop (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n => ?_⟩
    change 1/((n:ℂ)+1)≠0
    exact div_ne_zero one_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  let V (n : ℕ) (x : α) := (hstep n)⁻¹*(F (s₀+hstep n) x-F s₀ x)
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f:=V) (fun n => (((hF _).sub (hF _)).const_mul _).aestronglyMeasurable)
  exact Eventually.of_forall fun x => ((h x).hasDerivAt.tendsto_slope_zero.comp hlim)

theorem analytic_integral {U : Set ℂ} (hU : IsOpen U) {F : ℂ→α→ℂ}
    (hF : ∀ s, Measurable (F s)) (hd : ∀ x, AnalyticOnNhd ℂ (F · x) U)
    {B : α→ℝ} (hi : Integrable B μ) (hb : ∀ᵐ x ∂μ, ∀ s∈U,‖F s x‖≤B x) :
    AnalyticOnNhd ℂ (fun s => ∫ x,F s x ∂μ) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro s₀ hs
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU s₀ hs
  let r := ε/3
  have hr : 0<r := by dsimp [r]; linarith
  have hadd : r+r<ε := by dsimp [r]; linarith
  have sub {s : ℂ} (hs' : s∈ball s₀ r) : closedBall s r⊆U := by
    apply Set.Subset.trans _ hball
    apply Metric.closedBall_subset_ball'
    linarith [show dist s s₀<r from hs']
  have hca {s : ℂ} (hs' : s∈ball s₀ r) (x : α) :
      DiffContOnCl ℂ (F · x) (ball s r) := by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    exact ((hd x _ (sub hs' (closure_ball_subset_closedBall hw))).differentiableAt).differentiableWithinAt
  have hbound : ∀ᵐ x ∂μ, ∀ s∈ball s₀ r, ‖deriv (F · x) s‖≤B x/r := by
    filter_upwards [hb] with x hx
    intro s hs'
    exact norm_deriv_le_of_forall_mem_sphere_norm_le hr (hca hs' x)
      (fun w hw => hx _ (sub hs' (sphere_subset_closedBall hw)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (ball_mem_nhds s₀ hr)
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    (hi.mono' (hF s₀).aestronglyMeasurable (hb.mono fun x hx => hx _ hs))
    (derivative_meas hF (fun x => (hd x s₀ hs).differentiableAt)) hbound (hi.div_const _)
    (Eventually.of_forall fun x s hs' => (hd x s (sub hs' (mem_closedBall_self hr.le))).differentiableAt.hasDerivAt)).2.differentiableAt.differentiableWithinAt

end
end TunnellRankinParameter
end

section
/- The actual ℍ-integrands for unfolding, including their measures' weight-two factors. -/
namespace TunnellRankinIntegral
open Complex Matrix MatrixGroups ModularGroup CongruenceSubgroup TunnellCMRegularized
open TunnellRankin TunnellRankinEisenstein TunnellEtaValue TunnellTwistCharacter
open TunnellRankinCotangent TunnellFullClassTheta
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

lemma gamma_dvd {N L : ℕ} (h : N∣L) {g : SL(2,ℤ)} (hg : g∈Gamma0 L) : g∈Gamma0 N :=
  Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (dvd_trans (by exact_mod_cast h) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg))))

lemma char_square {N : ℕ} (χ : DirichletCharacter ℂ N) (hχ : χ.IsQuadratic)
    (g : SL(2,ℤ)) (hg : g∈Gamma0 N) : χ (g 1 1:ZMod N)^2 = 1 := by
  have e := g.property
  rw [Matrix.det_fin_two] at e
  have he := congrArg (fun a : ℤ => (a:ZMod N)) e
  simp [Gamma0_mem.mp hg] at he
  have nn : χ (g 1 1:ZMod N) ≠ 0 := by
    intro hz
    have hm := congrArg χ he
    simp [map_mul,hz] at hm
  rcases hχ (g 1 1:ZMod N) with hh|hh|hh <;> simp_all

variable {d : ℕ} (hsq : Squarefree d) (hd : d%8=3∧1<d) (hb : Inputs d)

include hsq hd hb in
lemma full_action_odd (z : ℍ) (g : SL(2,ℤ)) (hg : g∈Gamma0 (4*d)) :
    haveI : NeZero d := ⟨by omega⟩
    (oddCharacter d) (g 1 1:ZMod d)*full d (g • z)=denom g z*full d z := by
  haveI : NeZero d := ⟨by omega⟩
  have hgd : g∈Gamma0 d := gamma_dvd ⟨4,by ring⟩ hg
  have h1 := dil_action hsq hd hb 1 z g (by simpa using hgd)
  have h4 := dil_action hsq hd hb 4 z g (by rwa [mul_comm])
  unfold full
  linear_combination h1+2*h4

include hsq hd hb in
lemma full_action_one (z : ℍ) (g : SL(2,ℤ)) (hg : g∈Gamma0 (4*d)) :
    full d (g • z)=(negCharacter d (by omega)) (g 1 1:ZMod (4*d))*denom g z*full d z := by
  haveI : NeZero d := ⟨by omega⟩
  have hgd : g∈Gamma0 d := gamma_dvd ⟨4,by ring⟩ hg
  have h1 := dil_action hsq hd hb 1 z g (by simpa using hgd)
  have h4 := dil_action hsq hd hb 4 z g (by rwa [mul_comm])
  have hc := char_square (oddCharacter d) (oddCharacter_quadratic d) g hgd
  have ho : Odd (g 1 1) := by
    have e := g.property
    rw [Matrix.det_fin_two] at e
    have h10 : (4:ℤ)∣g 1 0 :=
      dvd_trans ⟨d,by push_cast; ring⟩ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg))
    obtain ⟨c,hc⟩ := h10
    rw [Int.odd_iff]
    by_contra hne
    obtain ⟨t,ht⟩ := Int.dvd_of_emod_eq_zero (show g 1 1%2=0 by omega)
    rw [hc,ht] at e
    have h2 : (2:ℤ)∣1 := ⟨g 0 0*t-2*g 0 1*c,by linear_combination (-1:ℤ)*e⟩
    omega
  rw [neg_int hd (g 1 1),if_pos ho]
  unfold full
  linear_combination (oddCharacter d) (g 1 1:ZMod d)*h1+2*(oddCharacter d) (g 1 1:ZMod d)*h4-
    (dil d 1 (g • z)+2*dil d 4 (g • z))*hc

lemma height_cancel (y : ℝ) {J : ℂ} (hn : J≠0) :
    (((y/‖J‖^2:ℝ):ℂ)^2*J^2)*(conj J)^2=(y:ℂ)^2 := by
  have hh : (‖J‖:ℂ)^2=J*conj J := by
    rw [mul_conj,normSq_eq_norm_sq,ofReal_pow]
  rw [ofReal_div,ofReal_pow,hh]
  field_simp [hn]

def stripIntegrand (θ : ℍ → ℂ) (s : ℂ) (z : ℍ) : ℂ :=
  (z.im:ℂ)^2*etaValue z*conj (θ z)*conj ((z.im:ℂ)^(conj s-1))

def integrand {N k : ℕ} [NeZero N] [NeZero k] (χ : DirichletCharacter ℂ N)
    (θ : ℍ → ℂ) (s : ℂ) (z : ℍ) : ℂ :=
  (z.im:ℂ)^2*etaValue z*conj (θ z)*conj (eisenstein (k:=k) χ z (conj s))

include hsq hd hb in
theorem strip_row (z : ℍ) (g : Gamma0 (4*d*8)) (s : ℂ) :
    stripIntegrand (full d) s (g.val • z) =
      stripIntegrand (full d) s z*
        conj (rowTerm (negCharacter d (by omega)) z (conj s) (matrixRow g)) := by
  let G := g.val
  have hg32 := gamma_dvd (by exact ⟨d,by ring⟩ : 32∣4*d*8) g.property
  have hgN := gamma_dvd (dvd_mul_right _ _) g.property
  let J := denom G z
  have hn : J≠0 := denom_ne_zero _ _
  have hJ : conj J=(G 1 0:ℂ)*conj (z:ℂ)+(G 1 1:ℂ) := by
    simp [J,ModularGroup.denom_apply]
  have HH := height_kernel z.im_pos hn (conj s)
  have HC := height_cancel z.im hn
  simp only [stripIntegrand,TunnellEtaLevel.eta_level _ hg32,
    full_action_one hsq hd hb z g.val hgN,ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq]
  change (((z.im/‖J‖^2:ℝ):ℂ)^2*(J^2*etaValue z)*conj ((negCharacter d (by omega)) (G 1 1:ZMod (4*d))*J*full d z))*
      conj ((((z.im/‖J‖^2:ℝ):ℂ))^(conj s-1))=_
  rw [HH]
  simp only [map_mul,rowTerm,matrixRow]
  rw [← hJ]
  linear_combination etaValue z*conj (full d z)*
    conj ((z.im:ℂ)^(conj s-1))*conj ((negCharacter d (by omega)) (G 1 1:ZMod (4*d)))*
    conj (kernel (conj s) (conj J))*HC

end
end TunnellRankinIntegral
end

section
/- The integrand is exactly the periodization of its strip kernel. -/
namespace TunnellRankinIntegral
open Complex Matrix MatrixGroups ModularGroup CongruenceSubgroup TunnellCMRegularized
open TunnellRankin TunnellRankinEisenstein TunnellEtaValue TunnellFullClassTheta
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

def liftRow {L : ℕ} (r : Rows L) := (matrixRow_surjective L r).choose

lemma liftRow_spec {L : ℕ} (r : Rows L) : matrixRow (liftRow r)=r :=
  (matrixRow_surjective L r).choose_spec

theorem periodization {d : ℕ} (hsq : Squarefree d) (hd : d%8=3∧1<d) (hb : Inputs d)
    (z : ℍ) (s : ℂ) (hs : 3/2<s.re) :
    haveI : NeZero (4*d) := ⟨by omega⟩
    integrand (k:=8) (negCharacter d (by omega)) (full d) s z =
      conj ((negCharacter d (by omega)).LFunction (2*conj s-1))*
      ∑' r : Rows (4*d*8),stripIntegrand (full d) s ((liftRow r).val • z) := by
  letI : NeZero (4*d) := ⟨by omega⟩
  have e (r : Rows (4*d*8)) := strip_row hsq hd hb z (liftRow r) s
  simp only [liftRow_spec] at e
  rw [integrand,primitive_factor _ _ (by simpa using hs),
    rows_sum (⟨2*d^2,by ring⟩ : 8∣(4*d)^2),tsum_congr e,tsum_mul_left]
  simp only [stripIntegrand,map_mul,Complex.conj_tsum]
  ring
end
end TunnellRankinIntegral
end

section
/- Integral coset and translation coordinates for the unfolding. -/
namespace TunnellRankinIntegral
open Matrix MatrixGroups ModularGroup CongruenceSubgroup TunnellRankinEisenstein
noncomputable section

lemma t_row (n : ℤ) (g : SL(2,ℤ)) (j : Fin 2) : (T^n*g).val 1 j=g.val 1 j := by
  change ((T^n).val*g.val) 1 j=_
  simp [coe_T_zpow,Matrix.mul_apply,Fin.sum_univ_two]

lemma trans_mat {g : SL(2,ℤ)} (hc : g 1 0=0) (he : g 1 1=1) : g=T^(g 0 1) := by
  have det := g.det_coe
  rw [Matrix.det_fin_two,hc,he] at det
  have ha : g 0 0=1 := by simpa using det
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha,hc,he,coe_T_zpow,show (1:Fin (0+2))=(1:Fin 2) from rfl]

lemma translation_of_row {g h : SL(2,ℤ)} (eq : ∀ j, g 1 j=h 1 j) : ∃ n : ℤ, g=T^n*h := by
  let m := g*h⁻¹
  have hc : m 1 0=0 := by
    change (g.val*(h⁻¹).val) 1 0=0
    rw [Matrix.mul_apply,Fin.sum_univ_two,SpecialLinearGroup.SL2_inv_expl]
    simp [Matrix.mul_apply,Fin.sum_univ_two,eq]; ring
  have he : m 1 1=1 := by
    have det := h.det_coe
    rw [Matrix.det_fin_two] at det
    change (g.val*(h⁻¹).val) 1 1=1
    rw [Matrix.mul_apply,Fin.sum_univ_two,SpecialLinearGroup.SL2_inv_expl]
    simp [Matrix.mul_apply,Fin.sum_univ_two,eq]; linear_combination det
  exact ⟨m 0 1,by rw [←trans_mat hc he]; simp [m]⟩

def translationRow {L : ℕ} (p : ℤ×Rows L) : Gamma0 L :=
  ⟨T^p.1*(liftRow p.2).val, Gamma0_mem.mpr (by rw [t_row]; exact Gamma0_mem.mp (liftRow p.2).property)⟩

lemma translationRow_row {L : ℕ} (p : ℤ×Rows L) : matrixRow (translationRow p)=p.2 := by
  rw [←liftRow_spec p.2]
  apply Subtype.ext; apply Prod.ext <;> exact t_row _ _ _

lemma translationRow_bijective (L : ℕ) : Function.Bijective (translationRow (L:=L)) := by
  constructor
  · rintro ⟨n,r⟩ ⟨m,t⟩ eq
    have e := congrArg matrixRow eq
    simp only [translationRow_row] at e
    change r=t at e
    subst t
    have eh := congrArg Subtype.val eq
    change T^n*(liftRow r).val=T^m*(liftRow r).val at eh
    have ee := congrArg (fun g : SL(2,ℤ) => g 0 1) (mul_right_cancel eh)
    simp [coe_T_zpow] at ee
    subst m; rfl
  · intro g
    let r := matrixRow g
    have e := liftRow_spec r
    have ej (j : Fin 2) : g.val 1 j=(liftRow r).val 1 j := by
      fin_cases j
      · exact congrArg (fun x : Rows L => x.val.1) e.symm
      · exact congrArg (fun x : Rows L => x.val.2) e.symm
    obtain ⟨n,hn⟩ := translation_of_row ej
    exact ⟨(n,r),Subtype.ext hn.symm⟩

abbrev Cosets (L : ℕ) := SL(2,ℤ) ⧸ Gamma0 L

def rep {L : ℕ} (q : Cosets L) : SL(2,ℤ) := q.out⁻¹

def cosetProd {L : ℕ} (p : Cosets L × Gamma0 L) : SL(2,ℤ) := p.2.val*rep p.1

lemma cosetProd_class {L : ℕ} (q : Cosets L) (g : Gamma0 L) :
    (QuotientGroup.mk (cosetProd (q,g))⁻¹:Cosets L)=q := by
  change QuotientGroup.mk ((g.val*q.out⁻¹)⁻¹)=q
  rw [_root_.mul_inv_rev,inv_inv,QuotientGroup.mk_mul_of_mem _ ((Gamma0 L).inv_mem g.property)]
  exact Quotient.out_eq' _

lemma cosetProd_bijective (L : ℕ) : Function.Bijective (cosetProd (L:=L)) := by
  constructor
  · rintro ⟨q,g⟩ ⟨w,h⟩ eq
    have e := congrArg (fun γ : SL(2,ℤ) => (QuotientGroup.mk γ⁻¹:Cosets L)) eq
    rw [cosetProd_class,cosetProd_class] at e
    subst w
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel eq))
  · intro g
    let q : Cosets L := QuotientGroup.mk g⁻¹
    have he : ((g⁻¹:SL(2,ℤ)):Cosets L)=((q.out:SL(2,ℤ)):Cosets L) := (Quotient.out_eq' q).symm
    have hh := QuotientGroup.eq.mp he
    rw [inv_inv] at hh
    exact ⟨(q,⟨g*q.out,hh⟩),by simp [cosetProd,rep]⟩

def tiles (L : ℕ) : Cosets L × (ℤ × Rows L) ≃ SL(2,ℤ) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (translationRow_bijective L))).trans
    (Equiv.ofBijective _ (cosetProd_bijective L))

lemma tiles_apply {L : ℕ} (q : Cosets L) (n : ℤ) (r : Rows L) :
    tiles L (q,n,r)=T^n*(liftRow r).val*rep q := rfl
end
end TunnellRankinIntegral
end

section
/- The open modular polygon tiles almost every point exactly twice when indexed by SL₂(ℤ). -/
namespace TunnellRankinDomain
open Complex Matrix MatrixGroups ModularGroup UpperHalfPlane Set MeasureTheory Metric
open scoped Pointwise Modular
noncomputable section

lemma vertical_null (r : ℝ) : volume {z : ℂ | z.re=r}=0 := by
  let s := ({r}:Set ℝ) ×ˢ (univ:Set ℝ)
  have e : ({z : ℂ | z.re=r}:Set ℂ) = measurableEquivRealProd ⁻¹' s := by ext; simp [s]
  rw [e,volume_preserving_equiv_real_prod.measure_preimage_equiv,Measure.volume_eq_prod]
  simp [s]

lemma boundary_null : volume (fd\fdo)=0 := by
  have h : volume (UpperHalfPlane.coe '' (fd\fdo))=0 := by
    apply measure_mono_null (t:=(sphere (0:ℂ) 1 ∪ {z : ℂ | z.re=1/2}) ∪ {z : ℂ | z.re= -(1/2)})
    · rintro _ ⟨z,⟨hz,hn⟩,rfl⟩
      change 1≤normSq (z:ℂ) ∧ |z.re|≤1/2 at hz
      change ¬(1<normSq (z:ℂ) ∧ |z.re|<1/2) at hn
      by_cases eq : ‖(z:ℂ)‖=1
      · exact Or.inl (Or.inl (by simpa using eq))
      have hnorm : 1<normSq (z:ℂ) := by
        rw [normSq_eq_norm_sq] at hz ⊢
        apply (one_lt_sq_iff₀ (norm_nonneg _)).mpr
        exact lt_of_le_of_ne ((one_le_sq_iff₀ (norm_nonneg _)).mp hz.1) (Ne.symm eq)
      have ha : |z.re|=1/2 := le_antisymm hz.2 (le_of_not_gt fun hh => hn ⟨hnorm,hh⟩)
      rcases abs_choice z.re with h|h
      · exact Or.inl (Or.inr (by change z.re=1/2; linarith))
      · exact Or.inr (by change z.re= -(1/2); linarith)
    · exact measure_union_null (measure_union_null (Measure.addHaar_sphere volume (0:ℂ) 1) (vertical_null _)) (vertical_null _)
  rw [UpperHalfPlane.volume_eq_lintegral,Measure.restrict_eq_zero.mpr h,lintegral_zero_measure]

lemma smul_null (g : SL(2,ℤ)) (s : Set ℍ) (hs : volume s=0) :
    volume ((g • ·) ⁻¹' s) = 0 :=
  measure_preimage_smul_null hs (g:GL (Fin 2) ℝ)

theorem ae_pair : ∀ᵐ z : ℍ, ∃ g : SL(2,ℤ),
    ∀ h : SL(2,ℤ), h • z∈fdo ↔ h=g ∨ h= -g := by
  letI : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2→Fin 2→ℤ))
  letI : Countable (SL(2,ℤ)) := Function.Injective.countable (f:=fun g : SL(2,ℤ) => g.val) Subtype.val_injective
  have he : ∀ᵐ z : ℍ, ∀ g : SL(2,ℤ), g • z∉fd\fdo := by
    apply ae_all_iff.mpr
    intro g
    apply ae_iff.mpr
    convert smul_null g _ boundary_null using 2
    ext z
    simp
  filter_upwards [he] with z hz
  obtain ⟨g,hg⟩ := exists_smul_mem_fd z
  have hg' : g • z∈fdo := by by_contra e; exact hz g ⟨hg,e⟩
  refine ⟨g,fun h => ⟨fun hh => ?_,?_⟩⟩
  · have H : (h*g⁻¹) • (g • z)∈fdo := by simpa [mul_smul] using hh
    rcases eq_one_or_neg_one_of_mem_fdo_mem_fdo hg' H with eq|eq
    · left; exact mul_inv_eq_one.mp eq
    · right
      calc
        h=(h*g⁻¹)*g := by simp
        _= -g := by rw [eq]; simp
  · rintro (rfl|rfl) <;> simpa only [SL_neg_smul] using hg'

end
end TunnellRankinDomain
end

section
/- Change of variables over the modular polygon, with the factor of two from the center. -/
namespace TunnellRankinDomain
open Complex Matrix MatrixGroups ModularGroup UpperHalfPlane Set MeasureTheory
open scoped Pointwise ENNReal
noncomputable section

local instance : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2→Fin 2→ℤ))
local instance : Countable (SL(2,ℤ)) := Function.Injective.countable (f:=fun g : SL(2,ℤ) => g.val) Subtype.val_injective

def mark : ℍ→ℝ≥0∞ := fdo.indicator (fun _ => 1)

lemma mark_meas : Measurable mark := measurable_const.indicator isOpen_fdo.measurableSet

lemma neg_distinct (g : SL(2,ℤ)) : g≠ -g := by
  intro eq
  have e := congrArg (·*g⁻¹) eq
  have h : (1:SL(2,ℤ))= -1 := by simpa using e
  have := congrArg (fun m : SL(2,ℤ) => m.val 0 0) h
  norm_num at this

lemma ae_mark : ∀ᵐ z : ℍ, ∑' g : SL(2,ℤ), mark (g⁻¹ • z)=2 := by
  classical
  filter_upwards [ae_pair] with z hz
  obtain ⟨w,hw⟩ := hz
  change (∑' g : SL(2,ℤ),mark (((Equiv.inv _) g) • z))=2
  rw [(Equiv.inv (SL(2,ℤ))).tsum_eq (fun g => mark (g • z))]
  have e : ∀ g : SL(2,ℤ), mark (g • z) = if g=w ∨ g= -w then 1 else 0 := by
    intro g
    change (if g • z ∈ fdo then 1 else 0)=_
    rw [hw]
    split_ifs <;> rfl
  simp_rw [e]
  rw [tsum_eq_sum (s:={w,-w}) (fun x hx => if_neg (by simpa using hx))]
  rw [Finset.sum_insert (by simpa using neg_distinct w),Finset.sum_singleton]
  norm_num

def pull (g : SL(2,ℤ)) (f : ℍ→ℝ≥0∞) (z : ℍ) := mark (g⁻¹ • z)*f z

lemma pull_meas (g : SL(2,ℤ)) {f : ℍ→ℝ≥0∞} (hf : Measurable f) : Measurable (pull g f) :=
  (mark_meas.comp (measurePreserving_smul ((g⁻¹:SL(2,ℤ)):GL (Fin 2) ℝ) volume).measurable).mul hf

lemma pull_eq (g : SL(2,ℤ)) {f : ℍ→ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in fdo, f (g • z)=∫⁻ z, pull g f z := by
  have h : MeasurePreserving (fun z : ℍ => g • z) := measurePreserving_smul (g:GL (Fin 2) ℝ) volume
  rw [←h.lintegral_comp (pull_meas g hf),←lintegral_indicator isOpen_fdo.measurableSet]
  apply lintegral_congr
  intro z
  by_cases hz : z∈fdo <;> simp [pull,mark,hz]

theorem tiles_integral {f : ℍ→ℝ≥0∞} (hf : Measurable f) :
    (∑' g : SL(2,ℤ),∫⁻ z in fdo,f (g • z))=2*∫⁻ z,f z := by
  simp_rw [pull_eq _ hf]
  rw [←lintegral_tsum (fun g => (pull_meas g hf).aemeasurable),←lintegral_const_mul _ hf]
  apply lintegral_congr_ae
  filter_upwards [ae_mark] with z hz
  change (∑' g : SL(2,ℤ),mark (g⁻¹ • z)*f z)=2*f z
  rw [ENNReal.tsum_mul_right,hz]
end
end TunnellRankinDomain
end

section
/- Tonelli unfolding over the width-one horizontal strip; the signed rows count both central lifts. -/
namespace TunnellRankinIntegral
open Complex Matrix MatrixGroups ModularGroup CongruenceSubgroup TunnellRankinEisenstein
open TunnellRankinDomain UpperHalfPlane MeasureTheory Set
open scoped Pointwise ENNReal
noncomputable section

def stripSet : Set ℍ := (fun z : ℍ => z.re) ⁻¹' Ico 0 1

lemma meas_strip : MeasurableSet stripSet := measurableSet_Ico.preimage continuous_re.measurable

lemma strip_at (n : ℤ) (z : ℍ) : T^n • z∈stripSet ↔ n= -⌊z.re⌋ := by
  change (T^n • z).re∈Ico 0 1 ↔ _
  rw [re_T_zpow_smul,←Int.floor_eq_zero_iff,Int.floor_add_intCast]
  omega

lemma partition (f : ℍ→ℝ≥0∞) (hp : ∀ (n : ℤ) z, f (T^n • z)=f z) (z : ℍ) :
    (∑' n : ℤ,stripSet.indicator f (T^n • z))=f z := by
  classical
  simp only [Set.indicator_apply,strip_at,hp]
  simp

theorem unfold_nonneg (L : ℕ) {f : ℍ→ℝ≥0∞} (hf : Measurable f)
    (hp : ∀ (n : ℤ) z, f (T^n • z)=f z) :
    (∑' (q : Cosets L) (r : Rows L), ∫⁻ z in fdo, f (((liftRow r).val*rep q) • z))=
      2*∫⁻ z in stripSet, f z := by
  let u := stripSet.indicator f
  have hu : Measurable u := hf.indicator meas_strip
  have hm (g : SL(2,ℤ)) : Measurable (fun z : ℍ => u (g • z)) :=
    hu.comp (measurePreserving_smul (g:GL (Fin 2) ℝ) volume).measurable
  have e (q : Cosets L) (r : Rows L) :
      (∑' n : ℤ, ∫⁻ z in fdo,u ((tiles L (q,n,r)) • z))=
        ∫⁻ z in fdo,f (((liftRow r).val*rep q) • z) := by
    rw [←lintegral_tsum (fun n => (hm (tiles L (q,n,r))).aemeasurable)]
    apply lintegral_congr
    intro z
    simp only [tiles_apply,mul_assoc,mul_smul]
    exact partition f hp _
  calc
    _ = ∑' (q : Cosets L) (r : Rows L) (n : ℤ),∫⁻ z in fdo,u ((tiles L (q,n,r)) • z) := by simp_rw [e]
    _ = ∑' (q : Cosets L) (n : ℤ) (r : Rows L),∫⁻ z in fdo,u ((tiles L (q,n,r)) • z) :=
      tsum_congr fun q => ENNReal.tsum_comm
    _ = ∑' p : Cosets L × (ℤ×Rows L),∫⁻ z in fdo,u ((tiles L p) • z) := by
      rw [ENNReal.tsum_prod']
      apply tsum_congr
      intro q
      rw [ENNReal.tsum_prod']
    _ = ∑' g : SL(2,ℤ), ∫⁻ z in fdo, u (g • z) :=
      (tiles L).tsum_eq (fun g : SL(2,ℤ) => ∫⁻ z in fdo,u (g • z))
    _ = _ := by rw [tiles_integral hu,lintegral_indicator meas_strip]
end
end TunnellRankinIntegral
end

section
/- Pushforward to the width-one strip and the complex-valued unfolding identity. -/
namespace TunnellRankinIntegral
open Complex Matrix MatrixGroups ModularGroup TunnellRankinEisenstein
open UpperHalfPlane MeasureTheory Set
open scoped ENNReal
noncomputable section

def wrap (z : ℍ) := T^(-⌊z.re⌋) • z

lemma wrap_meas : Measurable wrap := by
  apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
  have hI : Measurable (fun z : ℍ => -⌊z.re⌋) :=
    (Int.measurable_floor.comp UpperHalfPlane.continuous_re.measurable).neg
  have eq : UpperHalfPlane.coe ∘ wrap = fun z : ℍ => (z:ℂ)+((-⌊z.re⌋:ℤ):ℂ) := by
    funext z
    exact coe_T_zpow_smul_eq z
  rw [eq]
  exact UpperHalfPlane.measurable_coe.add ((measurable_of_countable (fun n : ℤ => (n:ℂ))).comp hI)

lemma wrap_shift (n : ℤ) (z : ℍ) : wrap (T^n • z)=wrap z := by
  simp only [wrap,re_T_zpow_smul,Int.floor_add_intCast,←mul_smul,←_root_.zpow_add]
  rw [show -(⌊z.re⌋+n)+n= -⌊z.re⌋ by omega]

lemma wrap_on {z : ℍ} (hz : z∈stripSet) : wrap z=z := by
  rw [wrap,Int.floor_eq_zero_iff.mpr hz,neg_zero,zpow_zero,one_smul]

def tileMatrix {L : ℕ} (p : Cosets L × Rows L) := (liftRow p.2).val*rep p.1

def tileMap {L : ℕ} (p : Cosets L × Rows L) (z : ℍ) := wrap (tileMatrix p • z)

lemma tileMap_meas {L : ℕ} (p : Cosets L × Rows L) : Measurable (tileMap p) :=
  wrap_meas.comp (measurePreserving_smul (tileMatrix p:GL (Fin 2) ℝ) volume).measurable

def tileMeasure {L : ℕ} (p : Cosets L × Rows L) : Measure ℍ :=
  (volume.restrict fdo).map (tileMap p)

lemma tileMeasure_sum (L : ℕ) : Measure.sum (tileMeasure (L:=L))=(2:ℝ≥0∞) • volume.restrict stripSet := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_sum_measure,ENNReal.tsum_prod',lintegral_smul_measure]
  have e (p : Cosets L × Rows L) : ∫⁻ z,f z ∂tileMeasure p=∫⁻ z in fdo, f (tileMap p z) :=
    lintegral_map hf (tileMap_meas p)
  simp_rw [e]
  change (∑' (q : Cosets L) (r : Rows L),∫⁻ z in fdo,(f ∘ wrap) (((liftRow r).val*rep q) • z))=2*∫⁻ z in stripSet,f z
  rw [unfold_nonneg L (hf.comp wrap_meas) (fun n z => congrArg f (wrap_shift n z))]
  congr 1
  exact setLIntegral_congr_fun meas_strip fun z hz => congrArg f (wrap_on hz)

theorem unfold_complex (L : ℕ) {f : ℍ→ℂ} (hf : Measurable f)
    (hi : IntegrableOn f stripSet) (hp : ∀ (n : ℤ) z, f (T^n • z)=f z) :
    HasSum (fun p : Cosets L × Rows L => ∫ z in fdo, f (tileMatrix p • z))
      (2*∫ z in stripSet,f z) := by
  have hsum : Integrable f (Measure.sum (tileMeasure (L:=L))) := by
    rw [tileMeasure_sum]
    exact hi.smul_measure (by norm_num)
  have e := hasSum_integral_measure hsum
  rw [tileMeasure_sum,integral_smul_measure] at e
  have ee : (2:ℝ≥0∞).toReal • (∫ z in stripSet,f z)=2*∫ z in stripSet,f z := by
    simp [Complex.real_smul]
  rw [ee] at e
  apply e.congr_fun
  intro p
  rw [tileMeasure,integral_map (tileMap_meas p).aemeasurable hf.stronglyMeasurable.aestronglyMeasurable]
  simp only [tileMap,wrap,hp]

end
end TunnellRankinIntegral
end

section
/- Remove the hyperbolic density on the horizontal strip and integrate in height. -/
namespace TunnellRankinIntegral
open Complex UpperHalfPlane MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

def rect : Set (ℝ×ℝ) := Ioi 0 ×ˢ Ico 0 1

def planeCoords : ℂ ≃ᵐ ℝ×ℝ := measurableEquivRealProd.trans MeasurableEquiv.prodComm

def coords (z : ℍ) : ℝ×ℝ := (z.im,z.re)

lemma plane_preserving : MeasurePreserving planeCoords := by
  have h : MeasurePreserving (Prod.swap : ℝ×ℝ→ℝ×ℝ) := by
    simpa only [Measure.volume_eq_prod] using (Measure.measurePreserving_swap (μ:=volume) (ν:=volume) :
      MeasurePreserving (Prod.swap : ℝ×ℝ→ℝ×ℝ) (volume.prod volume) (volume.prod volume))
  exact h.comp volume_preserving_equiv_real_prod

lemma coords_image : planeCoords '' (UpperHalfPlane.coe '' stripSet)=rect := by
  ext p
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z.im_pos,hz⟩
  · rintro ⟨hy,hx⟩
    let z : ℍ := ⟨⟨p.2,p.1⟩,hy⟩
    exact ⟨z,⟨z,hx,rfl⟩,Prod.ext rfl rfl⟩

lemma coords_embedding : MeasurableEmbedding coords :=
  planeCoords.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe

lemma coords_preserving : MeasurePreserving coords
    ((volume.comap UpperHalfPlane.coe).restrict stripSet) (volume.restrict rect) := by
  have hc : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe,UpperHalfPlane.measurableEmbedding_coe.map_comap _⟩
  have h := hc.restrict_image_emb UpperHalfPlane.measurableEmbedding_coe stripSet
  rw [Measure.restrict_restrict_of_subset (image_subset_range _ _)] at h
  have hh := plane_preserving.restrict_image_emb planeCoords.measurableEmbedding (UpperHalfPlane.coe '' stripSet)
  rw [coords_image] at hh
  exact hh.comp h

def density (z : ℍ) : ℝ≥0 := (1/⟨z.im,z.im_pos.le⟩)^2

lemma density_meas : Measurable density := by
  apply Measurable.pow_const
  apply Measurable.div measurable_const
  exact UpperHalfPlane.continuous_im.measurable.subtype_mk

lemma density_cancel (z : ℍ) (a : ℂ) : density z • ((z.im:ℂ)^2*a)=a := by
  change (((1/z.im)^2:ℝ):ℂ)*((z.im:ℂ)^2*a)=a
  have nz : (z.im:ℂ)≠0 := by exact_mod_cast z.im_ne_zero
  push_cast
  field_simp

lemma coords_integral (f : ℝ×ℝ→ℂ) :
    (∫ z in stripSet, (z.im:ℂ)^2*f (coords z))=∫ p in rect,f p := by
  rw [UpperHalfPlane.volume_def,restrict_withDensity meas_strip]
  change (∫ z,(z.im:ℂ)^2*f (coords z) ∂((volume.comap UpperHalfPlane.coe).restrict stripSet).withDensity (fun z => (density z:ℝ≥0∞)))=_
  rw [integral_withDensity_eq_integral_smul density_meas]
  simp_rw [density_cancel]
  exact coords_preserving.integral_comp coords_embedding f

lemma coords_integrable (f : ℝ×ℝ→ℂ) :
    IntegrableOn (fun z : ℍ => (z.im:ℂ)^2*f (coords z)) stripSet ↔ IntegrableOn f rect := by
  unfold IntegrableOn
  rw [UpperHalfPlane.volume_def,restrict_withDensity meas_strip]
  change Integrable _ (((volume.comap UpperHalfPlane.coe).restrict stripSet).withDensity (fun z => (density z:ℝ≥0∞))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul density_meas]
  simp_rw [density_cancel]
  exact coords_preserving.integrable_comp_emb coords_embedding

lemma strip_fubini (f : ℝ×ℝ→ℂ) (hi : IntegrableOn f rect) :
    (∫ z in stripSet, (z.im:ℂ)^2*f (coords z))=∫ y in Ioi (0:ℝ), ∫ x in Ico (0:ℝ) 1,f (y,x) := by
  rw [coords_integral,Measure.volume_eq_prod]
  apply setIntegral_prod
  change IntegrableOn f rect (volume.prod volume)
  exact hi
end
end TunnellRankinIntegral
end

section
/- Finiteness of the hyperbolic measure of the open modular polygon. -/
namespace TunnellRankinIntegral
open Complex Matrix MatrixGroups ModularGroup UpperHalfPlane MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

lemma coords_preserving_set (S : Set ℍ) : MeasurePreserving coords
    ((volume.comap UpperHalfPlane.coe).restrict S) (volume.restrict (coords '' S)) := by
  have hc : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe,UpperHalfPlane.measurableEmbedding_coe.map_comap _⟩
  have h := hc.restrict_image_emb UpperHalfPlane.measurableEmbedding_coe S
  rw [Measure.restrict_restrict_of_subset (image_subset_range _ _)] at h
  have hh := plane_preserving.restrict_image_emb planeCoords.measurableEmbedding (UpperHalfPlane.coe '' S)
  rw [Set.image_image] at hh
  exact hh.comp h

lemma fdo_finite : volume fdo < ∞ := by
  let S : Set (ℝ×ℝ) := Ioi (1/4) ×ˢ Icc (-1) 1
  have sub : coords '' fdo⊆S := by
    rintro _ ⟨z,hz,rfl⟩
    change z.im∈Ioi (1/4) ∧ z.re∈Icc (-1) 1
    have hh := three_lt_four_mul_im_sq_of_mem_fdo hz
    have he := abs_lt.mp hz.2
    exact ⟨by change (1:ℝ)/4<z.im; nlinarith [z.im_pos],by constructor <;> linarith⟩
  have hr : IntegrableOn (fun y : ℝ => y^(-2:ℝ)) (Ioi (1/4)) := integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hi : IntegrableOn (fun p : ℝ×ℝ => p.1^(-2:ℝ)) S := by
    unfold IntegrableOn S
    rw [Measure.volume_eq_prod,←Measure.prod_restrict]
    exact hr.comp_fst _
  have hc := (coords_preserving_set fdo).integrable_comp_emb (g:=fun p : ℝ×ℝ => p.1^(-2:ℝ)) coords_embedding
  have hf := (hc.mpr (hi.mono_set sub)).2
  rw [UpperHalfPlane.volume_def,withDensity_apply _ isOpen_fdo.measurableSet]
  change (∫⁻ z in fdo, (density z:ℝ≥0∞) ∂volume.comap UpperHalfPlane.coe)<⊤
  have he (z : ℍ) : (density z:ℝ≥0∞)=‖z.im^(-2:ℝ)‖ₑ := by
    rw [show (-2:ℝ)=-(2:ℕ) by norm_num,Real.rpow_neg z.im_pos.le,Real.rpow_natCast,
      Real.enorm_of_nonneg (by positivity)]
    rw [show (z.im^2)⁻¹=(density z:ℝ) by change (z.im^2)⁻¹=(1/z.im)^2; rw [one_div,inv_pow]]
    simp
  simp_rw [he]
  exact hf

end
end TunnellRankinIntegral
end

section
/- The horizontal integral contains the full ideal class theta; its constant contributes zero. -/
namespace TunnellRankinIntegral
open Complex AddCircle Set Function ModularForm TunnellRankin TunnellCMLSeries
open TunnellFullClassTheta TunnellEtaValue MeasureTheory TunnellRankinCotangent
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

lemma circle_mean {a : ℕ→ℂ} (ha : Summable a) :
    (∫ x : AddCircle (1:ℝ),circleSeries a x ∂haarAddCircle)=a 0 := by
  let u (n : ℕ) : ℂ := if n=0 then 1 else 0
  have hu : Summable u := (hasSum_ite_eq 0 (1:ℂ)).summable
  have hS : circleSeries u=1 := by
    unfold circleSeries
    rw [tsum_eq_single 0]
    · ext x
      simp [u,fourier_zero]
    · intro j hj
      ext x
      simp [u,hj]
  have eq := (circle_parseval ha hu).tsum_eq
  rw [hS] at eq
  have hh (n : ℕ) : a n*conj (u n)=if n=0 then a 0 else 0 := by
    by_cases e : n=0 <;> simp [u,e]
  simpa [hh] using eq.symm

def quarter (d m : ℕ) : ℤ := if 4∣m then rAll d (m/4) else 0

def fullCoeff (d m : ℕ) : ℂ := (rAll d m:ℂ)+2*(quarter d m:ℂ)

def tail (d : ℕ) (z : ℍ) : ℂ := ser (fullCoeff d) z

lemma norm_rAll (d m : ℕ) : ‖(rAll d m:ℂ)‖≤(m:ℝ) := by
  rw [rAll,Int.cast_sum]
  calc
    _ ≤ ∑ e∈m.divisors,‖((jacobiSym e d:ℤ):ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _e∈m.divisors,(1:ℝ) := Finset.sum_le_sum (fun e _ => by
        rcases jacobiSym.trichotomy (e:ℤ) d with h|h|h <;> rw [h] <;> norm_num)
    _ = m.divisors.card := by simp
    _ ≤ m := by
      exact_mod_cast (show m.divisors.card ≤ m by
        have h : m.divisors ⊆ Finset.Icc 1 m := by
          intro e he
          obtain ⟨hdiv,hm⟩ := Nat.mem_divisors.mp he
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hm),
            Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdiv⟩
        simpa using Finset.card_le_card h)

lemma norm_quarter (d m : ℕ) : ‖(quarter d m:ℂ)‖≤(m:ℝ) := by
  unfold quarter
  split
  · exact (norm_rAll d (m/4)).trans (by exact_mod_cast Nat.div_le_self m 4)
  · simp

lemma norm_fullCoeff (d m : ℕ) : ‖fullCoeff d m‖≤3*(m:ℝ)^1 := by
  have h1 := norm_rAll d m
  have h2 := norm_quarter d m
  have h := norm_add_le (rAll d m:ℂ) (2*(quarter d m:ℂ))
  rw [norm_mul,Complex.norm_two] at h
  unfold fullCoeff
  linarith

lemma fullCoeff_zero (d : ℕ) : fullCoeff d 0=0 := by
  simp [fullCoeff,quarter,rAll]

lemma coeff_pair {d : ℕ} (hd : d%4=3) (m : ℕ) : twistA 1 m*conj (fullCoeff d m)=rankinA d m := by
  unfold rankinA
  by_cases ho : Odd m
  · have h4 : ¬ 4∣m := fun ⟨c,hc⟩ => by rw [hc] at ho; exact (Nat.not_odd_iff_even.mpr ⟨2*c,by ring⟩) ho
    have e : rAll d m=idealCoeff d m := by
      unfold rAll idealCoeff
      apply Finset.sum_congr rfl
      intro e he
      rw [negWeight_odd hd (ho.of_dvd_nat (Nat.mem_divisors.mp he).1)]
    simp only [fullCoeff,quarter,if_neg h4,Int.cast_zero,mul_zero,add_zero,e,map_intCast]
  · have hz : twistA 1 m=0 := by simp [twistA,gaussCoeff,twistSign,ho]
    rw [hz,zero_mul,zero_mul]

lemma ser_hasSum {a : ℕ→ℂ} {C : ℝ} {k : ℕ} (hC : ∀ m : ℕ, ‖a m‖≤C*(m:ℝ)^k) (x t : ℝ) (ht : 0<t) :
    HasSum (fun m : ℕ => a m*Periodic.qParam 1 (point x t ht)^m)
      (circleSeries (mode a t) (x:AddCircle (1:ℝ))) := by
  have ha := (circle_hasSum (summable_mode hC ht)).mapL (ContinuousMap.evalCLM ℂ (x:AddCircle (1:ℝ)))
  apply ha.congr_fun
  intro m
  change a m*Periodic.qParam 1 (point x t ht)^m=mode a t m*fourier (T:=1) (m:ℤ) (x:AddCircle (1:ℝ))
  exact (mode_qParam a x t ht m).symm

lemma circle_tail (d : ℕ) (x t : ℝ) (ht : 0<t) :
    circleSeries (mode (fullCoeff d) t) (x:AddCircle (1:ℝ))=tail d (point x t ht) :=
  (ser_hasSum (norm_fullCoeff d) x t ht).tsum_eq.symm

lemma multiple_one (z : ℍ) : multiple ⟨1,NeZero.pos 1⟩ z=z := by
  ext; simp [multiple]

lemma full_expansion (d : ℕ) (x t : ℝ) (ht : 0<t) :
    full d (point x t ht)=(massP d:ℂ)+2*tail d (point x t ht) := by
  let z := point x t ht
  let q := Periodic.qParam 1 (z:ℂ)
  have h1 := ser_hasSum (a:=fun m => (rAll d m:ℂ)) (C:=1) (k:=1)
    (fun m => by simpa using norm_rAll d m) x t ht
  have h4 := ser_hasSum (a:=fun m => (quarter d m:ℂ)) (C:=1) (k:=1)
    (fun m => by simpa using norm_quarter d m) x t ht
  have hf := ser_hasSum (norm_fullCoeff d) x t ht
  have e1 : ser (fun m => (rAll d m:ℂ)) z=
      circleSeries (mode (fun m => (rAll d m:ℂ)) t) (x:AddCircle (1:ℝ)) := h1.tsum_eq
  have e4 : ser (fun m => (rAll d m:ℂ)) (multiple ⟨4,NeZero.pos 4⟩ z)=
      circleSeries (mode (fun m => (quarter d m:ℂ)) t) (x:AddCircle (1:ℝ)) := by
    have hι : Function.Injective (fun m : ℕ => 4*m) := mul_right_injective₀ (by norm_num)
    have hz : ∀ n : ℕ, n∉Set.range (fun m : ℕ => 4*m) → (quarter d n:ℂ)*q^n=0 := by
      intro n hn
      have h4n : ¬ 4∣n := fun ⟨c,hc⟩ => hn ⟨c,hc.symm⟩
      simp [quarter,h4n]
    have hh := (hι.hasSum_iff hz).mpr h4
    refine Eq.trans (tsum_congr fun m => ?_) hh.tsum_eq
    have hq : Periodic.qParam 1 ((multiple ⟨4,NeZero.pos 4⟩ z:ℍ):ℂ)=q^4 := qparam_dilate 4 (z:ℂ)
    have hm : quarter d (4*m)=rAll d m := by simp [quarter]
    simp only [Function.comp_apply,hm]
    rw [hq,pow_mul]
  have hsum := (h1.add (h4.mul_left 2)).unique
    (hf.congr_fun (fun m => by simp only [fullCoeff]; ring))
  rw [←circle_tail,←hsum]
  simp only [full,dil,thetaK,multiple_one]
  rw [e1,e4]
  ring

lemma ser_meas (a : ℕ→ℂ) : Measurable (ser a) := by
  apply Measurable.tsum
  intro n
  apply Measurable.const_mul
  exact ((Periodic.continuous_qParam (h:=1)).comp UpperHalfPlane.continuous_coe).measurable.pow_const n

lemma multiple_meas (a : ℕ+) : Measurable (multiple a) := by
  apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
  change Measurable (fun z : ℍ => (a.val:ℂ)*(z:ℂ))
  exact (continuous_const.mul UpperHalfPlane.continuous_coe).measurable

lemma dil_meas (d k : ℕ) [NeZero k] : Measurable (dil d k) := by
  unfold dil thetaK
  exact measurable_const.add (((ser_meas _).comp (multiple_meas _)).const_mul _)

lemma full_meas (d : ℕ) : Measurable (full d) := by
  unfold full
  exact (dil_meas d 1).add ((dil_meas d 4).const_mul _)

lemma horizontal_full {d : ℕ} (hd : d%8=3∧1<d) {t : ℝ} (ht : 0<t) :
    (∫ x : ℝ in 0..1, etaValue (point x t ht)*conj (full d (point x t ht)))=
      2*strip d t := by
  let A := circleSeries (mode (twistA 1) t)
  let B := circleSeries (mode (fullCoeff d) t)
  let H : ℂ := massP d
  let F (x : AddCircle (1:ℝ)) := A x*conj (H+2*B x)
  have e := fourierCoeff_eq_intervalIntegral F 0 0
  simp only [fourierCoeff,neg_zero,fourier_zero,one_smul,div_one,zero_add] at e
  have eH (x : ℝ) : F (x : AddCircle (1:ℝ))=etaValue (point x t ht)*conj (full d (point x t ht)) := by
    rw [TunnellEtaLevel.physical,full_expansion]
    simp only [F,A,B,H,circle_eta x t ht,circle_tail d x t ht]
  rw [←intervalIntegral.integral_congr (fun x _ => eH x),←e]
  change (∫ x : AddCircle (1:ℝ),F x ∂haarAddCircle)=_
  obtain ⟨C,hC⟩ := base_growth
  have hmean : ∫ x : AddCircle (1:ℝ),A x ∂haarAddCircle=0 := by
    simpa [A,mode,twistA,gaussCoeff,twistSign] using circle_mean (summable_mode hC ht)
  have ef (x : AddCircle (1:ℝ)) : F x=conj H*A x + 2*(conj (B x)*A x) := by
    simp only [F,map_add,map_mul,map_ofNat]; ring
  simp_rw [ef]
  rw [integral_add,integral_const_mul,integral_const_mul,hmean,mul_zero,zero_add]
  · congr 1
    refine (circle_parseval (summable_mode hC ht) (summable_mode (norm_fullCoeff d) ht)).unique
      ((strip_expansion d ht).congr_fun (fun m => ?_))
    rw [←coeff_pair (show d%4=3 by omega) m]
    simp only [mode,map_mul,Complex.conj_ofReal]
    rw [show -(m:ℝ)*t=-(t/2)*m+(-(t/2)*m) by ring,Real.exp_add,Complex.ofReal_mul]
    ring
  · exact A.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      |>.const_mul _
  · apply Integrable.const_mul
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (continuous_star.comp B.continuous).mul A.continuous
end
end TunnellRankinIntegral
end

section
/- Uniform-in-horizontal-coordinate decay for polynomially bounded Fourier coefficients. -/
namespace TunnellRankinIntegral
open Complex MeasureTheory TunnellRankin AddCircle
open scoped Nat
noncomputable section

lemma exp_neg_le_ratio {x : ℝ} (hx : 0<x) (m : ℕ) :
    Real.exp (-x) ≤ (m.factorial:ℝ)/x^m := by
  have h := Real.pow_div_factorial_le_exp x hx.le m
  have h0 : 0<(m.factorial:ℝ) := by positivity
  rw [Real.exp_neg,←one_div,div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx m),one_mul]
  simpa only [mul_comm] using (div_le_iff₀ h0).mp h

lemma coefficient_bound {k : ℕ} {a : ℕ→ℂ} {C : ℝ} (hC : 0≤C) (hz : a 0=0)
    (hg : ∀ m : ℕ, ‖a m‖≤C*(m:ℝ)^k) (n : ℕ) {y : ℝ} (hy : 0<y) :
    ‖mode a (4*y) n‖ ≤ (C*((k+2).factorial:ℝ)/y^(k+2)*Real.exp (-y))*((n:ℝ)^2)⁻¹ := by
  by_cases hn : n=0
  · subst n; simp [mode,hz]
  have hp : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hp1 : 1≤(n:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have he : Real.exp (-(4*y/2)*n) ≤ Real.exp (-(y*n))*Real.exp (-y) := by
    rw [←Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hp1)]
  rw [mode,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (C*(n:ℝ)^k)*(((k+2).factorial:ℝ)/(y*n)^(k+2)*Real.exp (-y)) := by
      exact mul_le_mul (hg n) (he.trans (mul_le_mul_of_nonneg_right (exp_neg_le_ratio (mul_pos hy hp) _) (Real.exp_pos _).le))
        (Real.exp_pos _).le (mul_nonneg hC (pow_nonneg hp.le _))
    _ = _ := by rw [mul_pow,pow_add (n:ℝ)]; field_simp [hp.ne',hy.ne'] <;> ring

theorem circle_bound {k : ℕ} {a : ℕ→ℂ} {C : ℝ} (hC : 0≤C) (hz : a 0=0)
    (hg : ∀ m : ℕ, ‖a m‖≤C*(m:ℝ)^k) :
    ∃ D : ℝ, 0≤D ∧ ∀ y : ℝ, 0<y → ∀ x : AddCircle (1:ℝ),
      ‖circleSeries (mode a (4*y)) x‖≤D/y^(k+2)*Real.exp (-y) := by
  let S := ∑' n : ℕ, ((n:ℝ)^2)⁻¹
  have hsum := Real.summable_nat_pow_inv.mpr (by decide : 1<2)
  have hS : 0≤S := tsum_nonneg (fun _ => by positivity)
  refine ⟨C*((k+2).factorial:ℝ)*S,by positivity,?_⟩
  intro y hy x
  let V := C*((k+2).factorial:ℝ)/y^(k+2)*Real.exp (-y)
  have ha := summable_mode hg (by positivity : 0<4*y)
  have hh (n : ℕ) : ‖mode a (4*y) n • fourier (T:=1) (n:ℤ)‖=‖mode a (4*y) n‖ := by
    rw [norm_smul,fourier_norm,mul_one]
  calc
    _ ≤ ‖circleSeries (mode a (4*y))‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ∑' n : ℕ,‖mode a (4*y) n • fourier (T:=1) (n:ℤ)‖ :=
      norm_tsum_le_tsum_norm (by simpa only [hh] using ha.norm)
    _ = ∑' n : ℕ,‖mode a (4*y) n‖ := tsum_congr hh
    _ ≤ ∑' n : ℕ,V*((n:ℝ)^2)⁻¹ := ha.norm.tsum_le_tsum (fun n => coefficient_bound hC hz hg n hy) (hsum.mul_left V)
    _ = _ := by rw [tsum_mul_left]; dsimp [V,S]; ring

end
end TunnellRankinIntegral
end

section
/- Horizontal Fourier bounds and measurable planar strip kernel in actual hyperbolic coordinates. -/
namespace TunnellRankinIntegral
open Complex AddCircle Set Function TunnellRankin TunnellCMLSeries
open TunnellFullClassTheta TunnellEtaValue MeasureTheory
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

def atXY (p : ℝ×ℝ) : ℍ := if hy : 0<p.1 then ⟨⟨p.2,p.1⟩,hy⟩ else UpperHalfPlane.I

lemma at_coords (z : ℍ) : atXY (coords z)=z := by
  ext; simp [atXY,coords,z.im_pos]; rfl

lemma at_point {y : ℝ} (hy : 0<y) (x : ℝ) : atXY (y,x)=point x (4*Real.pi*y) (by positivity) := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [atXY,hy,point,Complex.mul_re,Complex.mul_im] <;> field_simp [Real.pi_ne_zero]

lemma atXY_meas : Measurable atXY := by
  apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
  let f (p : ℝ×ℝ) : ℂ := ⟨p.2,p.1⟩
  have hf : Measurable f := planeCoords.symm.measurable
  have eq : UpperHalfPlane.coe ∘ atXY = {p : ℝ×ℝ | 0<p.1}.piecewise f (fun _ => (UpperHalfPlane.I:ℂ)) := by
    funext p; by_cases hy : 0<p.1 <;> simp [atXY,hy,f,Set.piecewise,Function.comp_def]
  rw [eq]
  exact hf.piecewise ((isOpen_lt continuous_const continuous_fst).measurableSet) measurable_const

def planeStrip (θ : ℍ→ℂ) (s : ℝ) (p : ℝ×ℝ) :=
  ((p.1^(s-1):ℝ):ℂ)*(etaValue (atXY p)*conj (θ (atXY p)))

lemma planeStrip_meas {θ : ℍ→ℂ} (hθ : Measurable θ) (s : ℝ) : Measurable (planeStrip θ s) := by
  apply Measurable.mul
  · exact Complex.continuous_ofReal.measurable.comp (measurable_fst.pow measurable_const)
  · exact (etaValue_hol.continuous.measurable.comp atXY_meas).mul (Complex.continuous_conj.measurable.comp (hθ.comp atXY_meas))

lemma planeStrip_eq (θ : ℍ→ℂ) (s : ℝ) (z : ℍ) :
    stripIntegrand θ (s:ℂ) z = (z.im:ℂ)^2*planeStrip θ s (coords z) := by
  have e := ofReal_cpow z.im_pos.le (s-1)
  push_cast at e
  simp only [stripIntegrand,planeStrip,at_coords,Complex.conj_ofReal,←e]
  dsimp [coords]
  ring

lemma stripBounds (d : ℕ) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ ∀ {y : ℝ}, 0<y → ∀ x : ℝ,
      ‖etaValue (atXY (y,x))‖ ≤ A/y^5*Real.exp (-Real.pi*y) ∧
      ‖tail d (atXY (y,x))‖ ≤ B/y^3*Real.exp (-Real.pi*y) := by
  obtain ⟨C,hC⟩ := base_growth
  have hC' : 0≤C := by have hh := hC 1; simpa using (norm_nonneg _).trans hh
  obtain ⟨A,hA,h₁⟩ := circle_bound hC' (by simp [twistA,gaussCoeff,twistSign]) hC
  obtain ⟨B,hB,h₂⟩ := circle_bound (a:=fullCoeff d) (k:=1) (C:=3) (by norm_num) (fullCoeff_zero d)
    (norm_fullCoeff d)
  refine ⟨A,B,hA,hB,fun {y} hy x => ?_⟩
  have ht : 0<4*Real.pi*y := by positivity
  rw [at_point hy,TunnellEtaLevel.physical,←circle_eta x _ ht,←circle_tail d x _ ht]
  have hp : y≤Real.pi*y := by nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hy.le]
  have he (k : ℕ) (D : ℝ) (hD : 0≤D) :
      D/(Real.pi*y)^k*Real.exp (-(Real.pi*y))≤D/y^k*Real.exp (-Real.pi*y) := by
    rw [neg_mul]
    gcongr
  rw [mul_assoc]
  exact ⟨(h₁ (Real.pi*y) (by positivity) x).trans (he 5 A hA),
    (h₂ (Real.pi*y) (by positivity) x).trans (he 3 B hB)⟩
end
end TunnellRankinIntegral
end

section
/- Absolute integrability on the unfolded strip and its Mellin value in the convergence half-plane. -/
namespace TunnellRankinIntegral
open Complex Set TunnellRankin TunnellCMLSeries TunnellFullClassTheta
open TunnellEtaValue MeasureTheory
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

lemma rpow_kernel {u : ℝ} (hu : -1<u) :
    IntegrableOn (fun y : ℝ => y^u*Real.exp (-Real.pi*y)) (Ioi 0) := by
  simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) hu (by norm_num) Real.pi_pos)

lemma on_rect {f : ℝ→ℝ} (h : IntegrableOn f (Ioi 0)) : IntegrableOn (fun p : ℝ×ℝ => f p.1) rect := by
  unfold IntegrableOn rect
  rw [Measure.volume_eq_prod,←Measure.prod_restrict]
  exact h.comp_fst _

lemma strip_compare {s y A B H : ℝ} (hy : 0<y) :
    y^(s-1)*(A/y^5*Real.exp (-Real.pi*y)*(H+2*(B/y^3)))=
      A*H*(y^(s-6)*Real.exp (-Real.pi*y))+2*A*B*(y^(s-9)*Real.exp (-Real.pi*y)) := by
  have h5 : y^(s-6)=y^(s-1)/y^5 := by
    rw [show s-6=(s-1)-(5:ℕ) by push_cast; ring,Real.rpow_sub hy,Real.rpow_natCast]
  have h8 : y^(s-9)=y^(s-1)/(y^5*y^3) := by
    rw [show s-9=(s-1)-(8:ℕ) by push_cast; ring,Real.rpow_sub hy,Real.rpow_natCast]
    ring
  rw [h5,h8]
  ring

variable {d : ℕ} (hq : Squarefree d) (hd : d%8=3∧1<d) (hb : Inputs d)

include hq hd hb in
theorem plane_integrable {s : ℝ} (hs : 8<s) :
    IntegrableOn (planeStrip (full d) s) rect := by
  let H : ℝ := massP d
  obtain ⟨A,B,hA,hB,h⟩ := stripBounds d
  let F (y : ℝ) := A*H*(y^(s-6)*Real.exp (-Real.pi*y))+2*A*B*(y^(s-9)*Real.exp (-Real.pi*y))
  have hf : IntegrableOn F (Ioi 0) :=
    ((rpow_kernel (u:=s-6) (by linarith)).const_mul (A*H)).add
      ((rpow_kernel (u:=s-9) (by linarith)).const_mul (2*A*B))
  apply (on_rect hf).mono' (planeStrip_meas (full_meas d) s).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ico : MeasurableSet rect)] with p hp
  rcases p with ⟨y,x⟩
  have hy : 0<y := hp.1
  obtain ⟨hf,ht⟩ := h hy x
  have exp_le : Real.exp (-Real.pi*y)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos hy])
  have Bbound : ‖tail d (atXY (y,x))‖≤B/y^3 := ht.trans (mul_le_of_le_one_right (by positivity) exp_le)
  have e : ‖full d (atXY (y,x))‖≤H+2*(B/y^3) := by
    rw [at_point hy,full_expansion,←at_point hy]
    apply (norm_add_le _ _).trans
    simp only [norm_natCast,norm_mul,norm_ofNat,H]
    gcongr
  have normp : ‖((y^(s-1):ℝ):ℂ)‖=y^(s-1) := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hy _)]
  simp only [planeStrip,norm_mul,Complex.norm_conj,normp,F]
  rw [←strip_compare hy]
  gcongr

include hq hd hb in
theorem strip_mellin {s : ℝ} (hs : 8<s) :
    (∫ z in stripSet, stripIntegrand (full d) (s:ℂ) z)=
      2*(4*(Real.pi:ℂ))^(-(s:ℂ))*mellin (strip d) (s:ℂ) := by
  let θ := full d
  rw [show stripIntegrand θ (s:ℂ)=fun z : ℍ => (z.im:ℂ)^2*planeStrip θ s (coords z) from funext (planeStrip_eq _ _)]
  rw [strip_fubini _ (plane_integrable hq hd hb hs)]
  have e (y : ℝ) (hy : 0<y) : (∫ x in Ico (0:ℝ) 1, planeStrip θ s (y,x)) =
      2*((y:ℂ)^((s:ℂ)-1)*strip d (4*Real.pi*y)) := by
    simp only [planeStrip,integral_const_mul,at_point hy]
    rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le (zero_le_one' ℝ),
      horizontal_full hd,Complex.ofReal_cpow hy.le]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e,integral_const_mul]
  have h := mellin_comp_mul_left (strip d) (s:ℂ) (show (0:ℝ)<4*Real.pi by positivity)
  simp only [mellin,smul_eq_mul] at h
  rw [h]
  push_cast
  simp only [mellin,smul_eq_mul]
  ring
end
end TunnellRankinIntegral
end

section
/- Unfolding the actual Petersson integral in the absolutely convergent right half-plane. -/
namespace TunnellRankinIntegral
open Complex Matrix MatrixGroups ModularGroup CongruenceSubgroup TunnellRankinEisenstein TunnellRankin
open TunnellFullClassTheta TunnellEtaValue Set MeasureTheory
open UpperHalfPlane hiding I
open scoped ComplexConjugate ENNReal
noncomputable section

lemma unfold_tsum (L : ℕ) {f : ℍ→ℂ} (hf : Measurable f)
    (hi : IntegrableOn f stripSet) (hp : ∀ (n : ℤ) z, f (T^n • z)=f z) :
    (∑' q : Cosets L,∫ z in fdo, ∑' r : Rows L,f (tileMatrix (q,r) • z))=
      2*∫ z in stripSet,f z := by
  letI : Countable (Rows L) := Function.Injective.countable (f:=fun r : Rows L => r.val) Subtype.val_injective
  have ha := unfold_complex L hf hi hp
  have en := unfold_nonneg L hf.enorm (fun n z => congrArg (‖·‖ₑ) (hp n z))
  have ht : (∑' (q : Cosets L) (r : Rows L), ∫⁻ z in fdo,‖f (tileMatrix (q,r) • z)‖ₑ)≠⊤ := by
    change (∑' (q : Cosets L) (r : Rows L), ∫⁻ z in fdo,‖f (((liftRow r).val*rep q) • z)‖ₑ)≠⊤
    rw [en]
    exact ENNReal.mul_ne_top (by norm_num) hi.2.ne
  have hh (q : Cosets L) : (∫ z in fdo, ∑' r : Rows L,f (tileMatrix (q,r) • z))=
      ∑' r : Rows L,∫ z in fdo,f (tileMatrix (q,r) • z) := by
    apply integral_tsum
    · intro r
      apply Measurable.aestronglyMeasurable
      exact hf.comp (measurePreserving_smul (tileMatrix (q,r):GL (Fin 2) ℝ) volume).measurable
    · exact ne_top_of_le_ne_top ht (ENNReal.le_tsum q)
  simp_rw [hh]
  rw [←ha.summable.tsum_prod]
  exact ha.tsum_eq

def petersson (L : ℕ) (F : ℍ→ℂ) : ℂ :=
  ∑' q : Cosets L, ∫ z in fdo,F (rep q • z)

variable {d : ℕ} (hsq : Squarefree d) (hd : d%8=3∧1<d) (hb : Inputs d)

include hsq hd hb in
lemma strip_trans (s : ℝ) (n : ℤ) (z : ℍ) :
    stripIntegrand (full d) (s:ℂ) (T^n • z)=stripIntegrand (full d) (s:ℂ) z := by
  have hg (L : ℕ) : (T^n:SL(2,ℤ))∈Gamma0 L := by rw [Gamma0_mem]; simp [coe_T_zpow]
  have hj : denom (T^n:SL(2,ℤ)) z=1 := by rw [ModularGroup.denom_apply]; simp [coe_T_zpow]
  have ht := full_action_one hsq hd hb z (T^n) (hg _)
  rw [hj] at ht
  have he : (T^n:SL(2,ℤ)) 1 1=1 := by simp [coe_T_zpow]
  rw [he,Int.cast_one,map_one,one_mul,one_mul] at ht
  simp only [stripIntegrand,im_T_zpow_smul,TunnellEtaLevel.eta_level _ (hg 32),hj,one_pow,one_mul,ht]

include hsq hd hb in
theorem petersson_large (s : ℝ) (hs : 8<s) :
    haveI : NeZero (4*d) := ⟨by omega⟩
    petersson (4*d*8) (integrand (k:=8) (negCharacter d (by omega)) (full d) (s:ℂ))=
      4*conj ((negCharacter d (by omega)).LFunction (2*(s:ℂ)-1))*
        (4*(Real.pi:ℂ))^(-(s:ℂ))*mellin (strip d) (s:ℂ) := by
  letI : NeZero (4*d) := ⟨by omega⟩
  let θ := full d
  let f := stripIntegrand θ (s:ℂ)
  have he : f=fun z : ℍ => (z.im:ℂ)^2*planeStrip θ s (coords z) := funext (planeStrip_eq _ _)
  have hf : Measurable f := by
    rw [he]
    exact ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).measurable.pow_const 2).mul
      ((planeStrip_meas (full_meas d) s).comp coords_embedding.measurable)
  have hi : IntegrableOn f stripSet := by rw [he,coords_integrable]; exact plane_integrable hsq hd hb hs
  have hright := unfold_tsum (4*d*8) hf hi (strip_trans hsq hd hb s)
  have ht := strip_mellin hsq hd hb hs
  change (∫ z in stripSet,f z)=_ at ht
  rw [ht] at hright
  have hp (q : Cosets (4*d*8)) (z : ℍ) :=
    periodization hsq hd hb (rep q • z) (s:ℂ) (by simpa using (show 3/2<s by linarith))
  simp only [Complex.conj_ofReal,←mul_smul] at hp
  unfold petersson
  simp_rw [hp,integral_const_mul]
  rw [tsum_mul_left]
  change _* (∑' q : Cosets (4*d*8),∫ z in fdo, ∑' r : Rows (4*d*8),f (tileMatrix (q,r) • z))=_
  rw [hright]
  ring
end
end TunnellRankinIntegral
end

section
/- Holomorphy of the actual, absolutely convergent Petersson integral across the central point. -/
namespace TunnellRankinIntegral
open Complex Matrix MatrixGroups ModularGroup Set MeasureTheory TunnellRankin TunnellRankinEisenstein
open TunnellFullClassTheta TunnellEtaValue TunnellRankinMajorant TunnellRankinCotangent
open TunnellCMRegularized Metric
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

def window : Set ℂ := {s | 3/4<s.re} ∩ ball 0 12
lemma window_open : IsOpen window := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball

variable {d : ℕ} (hsq : Squarefree d) (hd : d%8=3∧1<d) (hb : Inputs d)

include hsq hd hb in
lemma dil_growth (k : ℕ) [NeZero k] : ∃ C : ℝ, 0≤C ∧ ∀ w : ℍ, ‖dil d k w‖≤C*(size w)^66 := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨C,hC,hh⟩ := eisenstein_bound (k:=k) (TunnellTwistCharacter.oddCharacter d)
  let a : ℂ := 2*Real.pi/(Real.sqrt d:ℂ)
  have hv : (Real.sqrt d:ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast (show 0<d by omega) : (0:ℝ)<d)).ne'
  have ha : a≠0 := div_ne_zero (by exact_mod_cast (mul_ne_zero (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero)) hv
  refine ⟨C/‖a‖,by positivity,?_⟩
  intro w
  have e := hh w (s:=1) (by norm_num) (by norm_num)
  rw [dil_eisenstein hsq hd hb,norm_mul] at e
  change ‖a‖*‖dil d k w‖≤_ at e
  rw [div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr ha)]
  simpa only [mul_comm] using e

include hsq hd hb in
lemma full_growth : ∃ C : ℝ, 0≤C ∧ ∀ w : ℍ, ‖full d w‖≤C*(size w)^66 := by
  obtain ⟨C1,h1,e1⟩ := dil_growth hsq hd hb 1
  obtain ⟨C2,h2,e2⟩ := dil_growth hsq hd hb 4
  refine ⟨C1+2*C2,by positivity,fun w => ?_⟩
  unfold full
  calc _ ≤ ‖dil d 1 w‖+2*‖dil d 4 w‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_two])
    _ ≤ C1*size w^66+2*(C2*size w^66) :=
      add_le_add (e1 w) (mul_le_mul_of_nonneg_left (e2 w) (by norm_num))
    _ = _ := by ring

end
end TunnellRankinIntegral
end

section
namespace TunnellRankinIntegral
open Complex Matrix MatrixGroups ModularGroup Set MeasureTheory TunnellRankin TunnellRankinEisenstein
open TunnellFullClassTheta TunnellEtaValue TunnellRankinMajorant TunnellRankinCotangent
open TunnellCMRegularized Metric
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

lemma bounded_product {y t f g e D C X Y A : ℝ} (hy : 0≤y) (ht : 0≤t) (hf : 0≤f) (hg : 0≤g) (he : 0≤e)
    (hD : 0≤D) (hC : 0≤C) (hX : 0≤X)
    (hyd : y≤t) (hfd : g≤D*t^66) (hed : e≤C*t^66)
    (htd : t^134≤X^134*Y^268) (had : f*Y^268≤A) :
    y^2*f*g*e≤D*C*X^134*A := by
  calc
    _ ≤ t^2*f*(D*t^66)*(C*t^66) := by
      apply mul_le_mul _ hed he (mul_nonneg (mul_nonneg (sq_nonneg _) hf) (mul_nonneg hD (pow_nonneg ht _)))
      apply mul_le_mul _ hfd hg (mul_nonneg (sq_nonneg _) hf)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hyd 2) hf
    _ = D*C*f*t^134 := by ring
    _ ≤ D*C*f*(X^134*Y^268) := mul_le_mul_of_nonneg_left htd (by positivity)
    _ = D*C*X^134*(f*Y^268) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left had (mul_nonneg (mul_nonneg hD hC) (pow_nonneg hX _))

variable {d : ℕ} (hsq : Squarefree d) (hd : d%8=3∧1<d) (hb : Inputs d)

include hsq hd hb in
lemma integrand_growth (g : SL(2,ℤ)) :
    haveI : NeZero (4*d) := ⟨by omega⟩
    ∃ M : ℝ, 0≤M ∧ ∀ z∈fdo, ∀ s∈window,
      ‖integrand (k:=8) (negCharacter d (by omega)) (full d) s (g • z)‖≤M := by
  letI : NeZero (4*d) := ⟨by omega⟩
  obtain ⟨C,hC,hE⟩ := eisenstein_bound (k:=8) (negCharacter d (by omega))
  obtain ⟨D,hD,hF⟩ := full_growth hsq hd hb
  obtain ⟨T,hT,hG⟩ := cusp_size g
  obtain ⟨A,hA,hη⟩ := eta_rapid g 268
  have hT' : 0≤T := by linarith
  refine ⟨D*C*T^134*A,by positivity,?_⟩
  intro z hz s hs
  let w := g • z
  let Y := 1+z.im
  have hw := (size_one w)
  have hY : 0≤Y := by dsimp [Y]; linarith [z.im_pos]
  have hE' := hE w (s:=conj s) (by simpa using (mem_ball_zero_iff.mp hs.2).le) (by simpa using hs.1)
  have hF' := hF w
  have Tbound := pow_le_pow_left₀ (by linarith : 0≤ size w) (hG z (fdo_subset_fd hz)) 134
  change size w^134≤(T*Y^2)^134 at Tbound
  rw [mul_pow,←pow_mul] at Tbound
  have hb := hη z (fdo_subset_fd hz)
  change ‖etaValue w‖*Y^268≤A at hb
  simp only [integrand,norm_mul,Complex.norm_conj,norm_pow,Complex.norm_real,Real.norm_of_nonneg (g • z).im_pos.le]
  change w.im^2*‖etaValue w‖*_*_≤_
  exact bounded_product w.im_pos.le (by linarith) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hD hC hT' (size_im w) hF' hE' Tbound hb

end
end TunnellRankinIntegral
end

section
namespace TunnellRankinIntegral
open Complex Matrix MatrixGroups ModularGroup Set MeasureTheory TunnellRankin TunnellRankinEisenstein
open TunnellFullClassTheta TunnellEtaValue TunnellRankinMajorant TunnellRankinCotangent
open TunnellCMRegularized Metric
open UpperHalfPlane hiding I
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} (hsq : Squarefree d) (hd : d%8=3∧1<d) (hb : Inputs d)

include hsq hd hb in
lemma integrand_meas (s : ℂ) :
    haveI : NeZero (4*d) := ⟨by omega⟩
    Measurable (integrand (k:=8) (negCharacter d (by omega)) (full d) s) := by
  letI : NeZero (4*d) := ⟨by omega⟩
  apply Measurable.mul
  · apply Measurable.mul
    · exact ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).measurable.pow_const 2).mul etaValue_hol.continuous.measurable
    · exact Complex.continuous_conj.measurable.comp (full_meas d)
  · exact Complex.continuous_conj.measurable.comp (eisenstein_meas _ (conj s))

include hsq hd hb in
theorem petersson_analytic :
    haveI : NeZero (4*d) := ⟨by omega⟩
    AnalyticOnNhd ℂ (fun s => petersson (4*d*8) (integrand (k:=8) (negCharacter d (by omega))
      (full d) s)) window := by
  letI : NeZero (4*d) := ⟨by omega⟩
  letI : NeZero (4*d*8) := ⟨by omega⟩
  letI := Fintype.ofFinite (Cosets (4*d*8))
  let θ := full d
  let χ := negCharacter d (by omega)
  let F (s : ℂ) (z : ℍ) := integrand (k:=8) χ θ s z
  have hm (s : ℂ) : Measurable (F s) := integrand_meas hsq hd hb s
  have hdif (z : ℍ) : AnalyticOnNhd ℂ (fun s => F s z) window := by
    apply DifferentiableOn.analyticOnNhd _ window_open
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.const_mul
    have he := ((eisenstein_analytic (k:=8) χ z) (conj s) (by simpa [domain] using hs.1)).differentiableAt.conj_conj
    simpa only [Function.comp_def,Complex.conj_conj] using he
  simp only [petersson,tsum_fintype]
  apply Finset.analyticOnNhd_fun_sum
  intro q _
  let g := rep q
  obtain ⟨M,hM,hB⟩ := integrand_growth hsq hd hb g
  haveI : IsFiniteMeasure (volume.restrict fdo) := isFiniteMeasure_restrict.mpr fdo_finite.ne
  apply TunnellRankinParameter.analytic_integral (μ:=volume.restrict fdo) window_open
    (F:=fun s z => F s (g • z))
    (fun s => (hm s).comp (measurePreserving_smul (g:GL (Fin 2) ℝ) volume).measurable)
    (fun z => hdif (g • z)) (B:=fun _ => M) (integrable_const _)
  exact (ae_restrict_mem isOpen_fdo.measurableSet).mono fun z hz => hB z hz
end
end TunnellRankinIntegral
end

section
/- A distinguished polynomial representative of the positive square root of an odd N in the
cyclotomic field of order 4N. -/

namespace TunnellRootPolynomial
open Finset Polynomial Complex
open scoped Real

noncomputable def root (N : ℕ) := exp (2*(Real.pi:ℂ)*I/(4*N))
noncomputable def angle (N j : ℕ) := Real.pi * j/(2*N)
noncomputable def chord (N j : ℕ) := 2*Real.sin (angle N j)

noncomputable def chordPoly (N j : ℕ) : ℤ[X] := (X^(4*N-j)-X^j)*X^N
noncomputable def rootPoly (N : ℕ) : ℤ[X] := ∏ k ∈ range ((N-1)/2), chordPoly N (2*(k+1))

lemma primitive {N : ℕ} (hN : 0<N) : IsPrimitiveRoot (root N) (4*N) := by
  simpa [root] using Complex.isPrimitiveRoot_exp (4*N) (by omega)

lemma root_pow (N j : ℕ) : root N ^ j = exp ((angle N j:ℝ)*I) := by
  rw [root,←exp_nat_mul]; congr 1; unfold angle; push_cast; ring

lemma angle_half {N : ℕ} (hN : 0<N) : angle N N = Real.pi/2 := by
  have h : (N:ℝ) ≠ 0 := by positivity
  simp only [angle]; field_simp

lemma root_quarter {N : ℕ} (hN : 0<N) : root N^N=I := by
  rw [root_pow,angle_half hN,ofReal_div,ofReal_ofNat,exp_pi_div_two_mul_I]

lemma eval_chord {N : ℕ} (hN : 0<N) {j : ℕ} (hj : j≤4*N) :
    aeval (root N) (chordPoly N j) = (chord N j:ℂ) := by
  have hr : root N≠0 := exp_ne_zero _
  have hinv : root N ^ (4*N-j) = (root N^j)⁻¹ := by
    rw [←one_div]
    apply (eq_div_iff (pow_ne_zero j hr)).mpr
    rw [←pow_add,Nat.sub_add_cancel hj,(primitive hN).pow_eq_one]
  rw [chordPoly,map_mul,map_sub,map_pow,map_pow,map_pow,aeval_X,hinv,root_quarter hN,root_pow,←exp_neg]
  unfold chord
  push_cast
  rw [two_sin,neg_mul]

lemma chord_pos {N j : ℕ} (hj : 0<j) (hjN : j<2*N) : 0<chord N j := by
  have hN : 0<N := by omega
  apply mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by dsimp [angle]; positivity) _)
  dsimp [angle]
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<2*N)).mpr
  apply mul_lt_mul_of_pos_left _ Real.pi_pos
  exact_mod_cast hjN

lemma chord_reflect {N j : ℕ} (hN : 0<N) (hj : j≤2*N) : chord N (2*N-j)=chord N j := by
  have h : angle N (2*N-j) = Real.pi-angle N j := by
    simp only [angle,Nat.cast_sub hj,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  rw [chord,h,Real.sin_pi_sub,chord]

lemma norm_factor {N k : ℕ} (hk : 0<k) (hkN : k<N) :
    ‖1-(root N^4)^k‖ = chord N (2*k) := by
  rw [norm_sub_rev,←pow_mul,root_pow]
  rw [mul_comm _ I, norm_exp_I_mul_ofReal_sub_one]
  have hr : angle N (4*k)/2=angle N (2*k) := by unfold angle; push_cast; ring
  rw [hr,Real.norm_eq_abs]
  exact abs_of_nonneg (chord_pos (by omega) (by omega)).le

private lemma reflect_product (f : ℕ→ℝ) (m : ℕ) (hs : ∀ j < m, f (m+j)= f (m-1-j)) :
    ∏ j ∈ range (2*m), f j = (∏ j ∈ range m, f j)^2 := by
  rw [two_mul,prod_range_add]
  have he : (∏ j ∈ range m, f (m+j)) = ∏ j ∈ range m,f j :=
    (prod_congr rfl (fun j hj => hs j (mem_range.mp hj))).trans (prod_range_reflect f m)
  rw [he]; ring

lemma real_product {N : ℕ} (hodd : Odd N) :
    (∏ k ∈ range ((N-1)/2),chord N (2*(k+1)))^2 = (N:ℝ) := by
  obtain ⟨m,rfl⟩ := hodd
  have hm : (2*m+1-1)/2 = m := by omega
  have hp : IsPrimitiveRoot (root (2*m+1)^4) (2*m+1) :=
    (primitive (by omega)).pow (by omega) rfl
  have prodEq := congrArg norm hp.prod_one_sub_pow_eq_order
  simp only [norm_prod] at prodEq
  have hf : (∏ k ∈ range (2*m), ‖1-(root (2*m+1)^4)^(k+1)‖) =
      ∏ k∈range (2*m),chord (2*m+1) (2*(k+1)) :=
    prod_congr rfl (fun k hk => norm_factor (Nat.succ_pos _) (by have := mem_range.mp hk; omega))
  rw [hf,reflect_product (fun k => chord (2*m+1) (2*(k+1))) m] at prodEq
  · have hnorm : ‖(((2*m:ℕ):ℂ)+1)‖=((2*m+1:ℕ):ℝ) := by
      rw [show (((2*m:ℕ):ℂ)+1)=((2*m+1:ℕ):ℂ) by push_cast; ring,Complex.norm_natCast]
    rw [hm,prodEq,hnorm]
  · intro k hk
    have h : 2*(m+k+1)=2*(2*m+1)-2*(m-1-k+1) := by omega
    rw [h,chord_reflect (by omega) (by omega)]

theorem eval_rootPoly {N : ℕ} (hodd : Odd N) :
    aeval (root N) (rootPoly N) = (Real.sqrt N:ℂ) := by
  have hN : 0<N := hodd.pos
  have he : (∏ k∈range ((N-1)/2),aeval (root N) (chordPoly N (2*(k+1)))) =
      ((∏ k∈range ((N-1)/2),chord N (2*(k+1)):ℝ):ℂ) := by
    rw [ofReal_prod]
    exact prod_congr rfl (fun k hk => eval_chord hN (by have := mem_range.mp hk; omega))
  rw [rootPoly,map_prod,he,ofReal_inj]
  have hprod : 0≤∏ k∈range ((N-1)/2),chord N (2*(k+1)) :=
    prod_nonneg (fun k hk => (chord_pos (by omega) (by have := mem_range.mp hk; omega)).le)
  apply (sq_eq_sq₀ hprod (Real.sqrt_nonneg _)).mp
  rw [real_product hodd,Real.sq_sqrt (Nat.cast_nonneg N)]

end TunnellRootPolynomial
end

section
/- An integer polynomial test for the Gauss sign and a finite modular-symbol square identity. -/

namespace TunnellFiniteSymbols
open Finset Polynomial TunnellRootPolynomial TunnellTwistCharacter

noncomputable def chiPoly (N : ℕ) : ℤ[X] := ∑ j ∈ range N, C (jacobiSym j N)*X^(4*j)

lemma eval_chiPoly (N : ℕ) [NeZero N] : aeval (root N) (chiPoly N)=tau N := by
  have hg : tau N = ∑ j : ZMod N, (fun k : ℕ => (jacobiSym k N:ℂ)*root N^(4*k)) j.val := by
    unfold tau gaussSum
    apply sum_congr rfl
    intro j _
    change (jacobiSym j.val N:ℂ)*_= (jacobiSym j.val N:ℂ)*_
    congr 1
    have h := ZMod.stdAddChar_coe (N:=N) (j.val:ℤ)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val] at h
    rw [h,root_pow]
    congr 1
    simp only [angle,Nat.cast_mul,Nat.cast_ofNat,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_natCast,Complex.ofReal_ofNat,Int.cast_natCast]
    ring
  rw [hg]
  refine Eq.trans ?_ (zmod_sum_range N (fun k : ℕ => (jacobiSym k N:ℂ)*root N^(4*k))).symm
  unfold chiPoly
  simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X]
  rfl

/- The sign of the imaginary quadratic Gauss sum, using only division of integer polynomials. -/
noncomputable def epsilon (N : ℕ) : ℤ :=
  if (chiPoly N-X^N*rootPoly N) %ₘ cyclotomic (4*N) ℤ = 0 then 1 else -1

lemma sign_three {N : ℕ} [NeZero N] (hodd : Odd N) :
    (chiPoly N-X^N*rootPoly N) %ₘ cyclotomic (4*N) ℤ = 0 ↔
      tau N=Complex.I*(Real.sqrt N:ℂ) := by
  have hN : 0<N := hodd.pos
  rw [modByMonic_eq_zero_iff_dvd (cyclotomic.monic _ _),
    cyclotomic_eq_minpoly (primitive hN) (by omega),
    ←minpoly.isIntegrallyClosed_dvd_iff ((primitive hN).isIntegral (by omega)),
    map_sub,map_mul,map_pow,aeval_X,eval_chiPoly,eval_rootPoly hodd,root_quarter hN,sub_eq_zero]

lemma epsilon_one {N : ℕ} [NeZero N] (hodd : Odd N) (h : tau N=Complex.I*(Real.sqrt N:ℂ)) :
    epsilon N=1 := by
  simp [epsilon,(sign_three hodd).mpr h]

end TunnellFiniteSymbols
end

section
/- The normalized Rankin central period and the exact finite winding-square problem. -/

namespace TunnellRankin
open TunnellCMLSeries TunnellFricke TunnellFiniteSymbols TunnellModularSymbol
open TunnellTwistCharacter ModularForm UpperHalfPlane Set MeasureTheory

lemma modular_on_right {H : Subgroup (GL (Fin 2) ℝ)} [H.IsArithmetic] (hw : H.strictWidthInfty=1)
    (F : CuspForm H 2) (n : ℕ) (hc : ∀ m : ℕ, (qExpansion 1 F).coeff m=gaussCoeff n m)
    (s : ℝ) (hs : 2<s) : ModularForm.L (by decide : (0:ℤ)<2) F (s:ℂ)=latticeValue n s := by
  have ha := CuspForm.hasSum_L (by decide : (0:ℤ)<2) F (s:=(s:ℂ)) (by norm_num; linarith)
  apply HasSum.unique _ (shell_expansion n s (by linarith))
  simpa only [hw,Complex.ofReal_one,Complex.one_cpow,one_mul,hc,gaussCoeff] using ha

lemma continued_halfplane {d : ℕ} (hd : d%8=3∧1<d) {F L : ℂ→ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (hL : AnalyticOnNhd ℂ L univ) :
    AnalyticOnNhd ℂ (continued d (by omega) F L) {z : ℂ | 1≤z.re} := by
  letI : NeZero (4*d) := ⟨by omega⟩
  have hχ : negCharacter d (by omega)≠1 := by
    intro hz
    have eq := negCharacter_odd hd
    rw [DirichletCharacter.Odd,hz,MulChar.one_apply (by simp)] at eq
    norm_num at eq
  have hG : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0<z.re} := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z _).differentiableWithinAt
    intro n he
    change 0<z.re at hz
    rw [he,Complex.neg_re,Complex.natCast_re] at hz
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  intro z hz
  change 1≤z.re at hz
  have hg := hG.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by linarith : (0:ℝ)<z.re))
  unfold continued
  apply AnalyticAt.div
  · exact (hg.mul (hF z trivial)).mul (hL z trivial)
  · unfold negativeL
    apply ((DirichletCharacter.differentiable_LFunction hχ).analyticAt _).comp
    fun_prop
  · apply DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl hχ)
    norm_num [Complex.mul_re]
    linarith

/- An explicit continuation of the strip Mellin transform through its central point.
Its value, including the quadratic L-factor and the base periods, is the signed finite winding sum. -/
theorem normalized_mellin (d : ℕ) (hs : Squarefree d) (hd : d%8=3∧1<d)
    (hτ : haveI : NeZero d := ⟨by omega⟩; tau d=Complex.I*(Real.sqrt d:ℂ)) :
    ∃ M : ℂ→ℂ, AnalyticOnNhd ℂ M {z : ℂ | 1≤z.re} ∧
      (∀ s : ℝ, 5/2<s → M s=mellin (strip d) (s:ℂ)) ∧
      (Real.sqrt d:ℂ)*negativeL d (by omega) 1*M 1 =
      (winding d:ℤ)*baseConstant^2 := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨H,hH,hw,F,hF,hfc⟩ := TunnellEtaValue.actual_form
  letI : H.IsArithmetic := hH
  have hm (m : ℕ) := TunnellArithmetic.eta_eq_mass
    (TunnellTruncated.cubic_congruence (fun N => TunnellCubicFinite.cubic _ N))
    (TunnellTruncated.theta_congruence (fun _ N => TunnellBalanced.balanced _ N)) m
  have hf1 (m : ℕ) : (qExpansion 1 F).coeff m=gaussCoeff 1 m := by
    rw [hfc]
    by_cases ho : Odd m
    · simp [gaussCoeff,twistSign,ho,hm]
    · simp [gaussCoeff,twistSign,ho,TunnellInert.eta_zero_of_mod_four (by have := Nat.odd_iff.not.mp ho; omega : m%4≠1)]
  obtain ⟨K,hK,kw,G,ht,h⟩ := twist_sum d (by omega) hs hw F hF (base_support F hfc)
  letI : K.IsArithmetic := hK
  have hg1 (m : ℕ) : (qExpansion 1 G).coeff m=gaussCoeff d m := by
    rw [ht,hfc,hm]; rfl
  let L₁ := ModularForm.L (by decide : (0:ℤ)<2) F
  let L₂ := ModularForm.L (by decide : (0:ℤ)<2) G
  have hL₁ : AnalyticOnNhd ℂ L₁ univ := fun z _ => (CuspForm.differentiable_L (by decide : (0:ℤ)<2) F).analyticAt z
  have hL₂ : AnalyticOnNhd ℂ L₂ univ := fun z _ => (CuspForm.differentiable_L (by decide : (0:ℤ)<2) G).analyticAt z
  have hb : L₁ 1=baseConstant := by
    unfold L₁
    rw [←zero_symbol F hF,TunnellMellin.central_integral]
    simp [periodSymbol]
  change tau d*L₂ 1=_ at h
  rw [hτ] at h
  have h' : (Real.sqrt d:ℂ)*L₂ 1=(winding d:ℂ)*baseConstant :=
    mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h)
  obtain ⟨_,hv⟩ := continued_center hd (hL₁ 1 trivial) (hL₂ 1 trivial)
  refine ⟨continued d (by omega) L₁ L₂,continued_halfplane hd hL₁ hL₂,fun s hgt => continued_eq (by omega) _ _ s hgt
    (modular_on_right hw F _ hf1 s (by linarith)) (modular_on_right kw G _ hg1 s (by linarith)),?_⟩
  rw [hb] at hv
  linear_combination (Real.sqrt d:ℂ)*hv+baseConstant*h'

end TunnellRankin
end

section
/- The central Petersson integral and its exact finite winding normalization. -/
namespace TunnellRankinIntegral
open Complex Set Filter Metric TunnellRankin TunnellRankinEisenstein
open TunnellFullClassTheta TunnellRankinCotangent TunnellEtaValue
open TunnellFiniteSymbols TunnellFricke
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology
noncomputable section

lemma central_unique {F G : ℂ→ℂ} (hf : AnalyticOnNhd ℂ F window)
    (hg : AnalyticOnNhd ℂ G {s : ℂ | 1≤ s.re}) (he : ∀ s : ℝ, 8<s → F s=G s) : F 1=G 1 := by
  let U : Set ℂ := {s : ℂ | 1≤ s.re} ∩ ball 0 12
  have hc : Convex ℝ U := (convex_halfSpace_re_ge 1).inter (convex_ball (0:ℂ) _)
  have hsub : U⊆window := fun s hs => ⟨by have := hs.1; change 1≤ s.re at this; change 3/4 < s.re; linarith,hs.2⟩
  have hm : Tendsto ((↑):ℝ → ℂ) (𝓝[≠] (9:ℝ)) (𝓝[≠] (9:ℂ)) := by
    apply continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    intro x hx hy
    apply hx
    change (x:ℂ)=(9:ℂ) at hy
    exact_mod_cast hy
  apply (hf.mono hsub).eqOn_of_preconnected_of_frequently_eq (hg.mono inter_subset_left) hc.isPreconnected
    (z₀:=(9:ℂ)) (by norm_num [U,mem_ball_zero_iff])
  · apply hm.frequently
    apply Filter.Eventually.frequently
    filter_upwards [(eventually_gt_nhds (show (8:ℝ)<9 by norm_num)).filter_mono nhdsWithin_le_nhds] with s hs
    exact he s hs
  · norm_num [U,mem_ball_zero_iff]

lemma Lstar_analytic {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hn : χ≠1) :
    AnalyticOnNhd ℂ (fun s : ℂ => conj (χ.LFunction (2*conj s-1))) univ := by
  suffices H : Differentiable ℂ (fun s : ℂ => conj (χ.LFunction (2*conj s-1))) from fun s _ => H.analyticAt s
  intro s
  have h : DifferentiableAt ℂ (fun z : ℂ => χ.LFunction (2*z-1)) (conj s) :=
    (DirichletCharacter.differentiable_LFunction hn _).comp _ (by fun_prop)
  simpa only [Function.comp_def,Complex.conj_conj] using h.conj_conj

variable {d : ℕ} (hsq : Squarefree d) (hd : d%8=3∧1<d) (hb : Inputs d)

include hd in
lemma negative_real :
    haveI : NeZero (4*d) := ⟨by omega⟩
    conj ((negCharacter d (by omega)).LFunction 1)=(negCharacter d (by omega)).LFunction 1 := by
  letI : NeZero (4*d) := ⟨by omega⟩
  have hc := constant_L (negCharacter_odd hd)
  have hr : conj (row (negCharacter d (by omega)) 0)=row (negCharacter d (by omega)) 0 := by
    unfold row
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro r _
    have e : (Real.pi:ℂ)*(0+(r.val:ℂ)/((4*d:ℕ):ℂ))=((Real.pi*((r.val:ℝ)/((4*d:ℕ):ℝ)):ℝ):ℂ) := by
      push_cast; ring
    rw [e,←Complex.ofReal_cot,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
    congr 1
    rcases negative_quadratic (d:=d) (by omega) r with h|h|h <;> rw [h] <;> simp
  rw [hc] at hr
  have h4 : ((4*d:ℕ):ℂ)≠0 := by exact_mod_cast (show 4*d≠0 by omega)
  simp only [map_mul,map_ofNat,map_natCast] at hr
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero h4) hr

def thetaProduct (θ ψ : ℍ→ℂ) (z : ℍ) := (z.im:ℂ)^2*etaValue z*conj (θ z*ψ z)

/- The second theta factor of the published product, and its difference from the specialization
of the unfolding family. -/
def lower (d : ℕ) (z : ℍ) : ℂ := dil d 8 z+2*dil d 32 z
def gap (d : ℕ) (z : ℍ) : ℂ := dil d 8 z+(-1)*dil d 16 z

include hsq hd hb in
lemma integrand_one (z : ℍ) :
    haveI : NeZero (4*d) := ⟨by omega⟩
    integrand (k:=8) (negCharacter d (by omega)) (full d) 1 z=
      (Real.pi/(Real.sqrt d:ℂ))*thetaProduct (full d) (second d) z := by
  letI : NeZero (4*d) := ⟨by omega⟩
  let θ := full d
  let a : ℂ := Real.pi/(Real.sqrt d:ℂ)
  have ha : conj a=a := by simp [a]
  change integrand (k:=8) _ θ 1 z=a*thetaProduct θ (second d) z
  rw [integrand,map_one,eisenstein_one hsq hd hb]
  change _*conj (a*second d z)=a*_
  simp only [map_mul,ha,thetaProduct]
  ring

include hsq hd hb in
lemma central_product :
    haveI : NeZero (4*d) := ⟨by omega⟩
    petersson (4*d*8) (integrand (k:=8) (negCharacter d (by omega)) (full d) 1) =
      (Real.pi/(Real.sqrt d:ℂ))*petersson (4*d*8) (thetaProduct (full d) (second d)) := by
  letI : NeZero (4*d) := ⟨by omega⟩
  rw [show integrand (k:=8) (negCharacter d (by omega)) (full d) 1 = _ from
    funext (integrand_one hsq hd hb)]
  simp only [petersson,MeasureTheory.integral_const_mul,tsum_mul_left]

/- The Petersson pairing against the specialization of the unfolding family is the finite
winding number times the square of the base period, with denominator exactly π². -/
include hsq hd hb in
theorem central_second :
    (Real.pi:ℂ)^2*petersson (4*d*8) (thetaProduct (full d) (second d)) =
      (winding d:ℤ)*baseConstant^2 := by
  letI : NeZero (4*d) := ⟨by omega⟩
  haveI : NeZero d := ⟨by omega⟩
  let θ := full d
  let χ := negCharacter d (by omega)
  let a : ℂ := 4*Real.pi
  let P (s : ℂ) := petersson (4*d*8) (integrand (k:=8) χ θ s)
  obtain ⟨M,hM,hm,hv⟩ := normalized_mellin d hsq hd (gauss_value hd hb)
  let G (s : ℂ) := 4*conj (χ.LFunction (2*conj s-1))*a^(-s)*M s
  have hχ : χ≠1 := by
    intro e
    have hh := negCharacter_odd hd
    change χ _= -1 at hh
    rw [e,MulChar.one_apply (by simp)] at hh
    norm_num at hh
  have ha : a≠0 := by dsimp [a]; exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have hg : AnalyticOnNhd ℂ G {s : ℂ | 1≤ s.re} := by
    apply AnalyticOnNhd.mul _ hM
    apply AnalyticOnNhd.mul (analyticOnNhd_const.mul ((Lstar_analytic χ hχ).mono (subset_univ _)))
    exact fun s _ => (differentiable_id.neg.const_cpow (.inl ha)).analyticAt s
  have e := central_unique (petersson_analytic hsq hd hb) hg (by
    intro s hs
    dsimp only [G]
    rw [petersson_large hsq hd hb s hs,hm s (by linarith),Complex.conj_ofReal])
  change P 1=G 1 at e
  have eL := negative_real hd
  change conj (χ.LFunction 1)=χ.LFunction 1 at eL
  simp only [G,map_one,mul_one,show (2:ℂ)-1=1 by norm_num,eL,Complex.cpow_neg_one] at e
  change (Real.sqrt d:ℂ)*χ.LFunction 1*M 1=_ at hv
  have hh := central_product hsq hd hb
  change P 1=(Real.pi/(Real.sqrt d:ℂ))*_ at hh
  have s0 : (Real.sqrt d:ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast (show 0<d by omega) : (0:ℝ)<d)).ne'
  have pi0 : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  rw [hh] at e
  dsimp [a] at e
  field_simp [s0,pi0] at e
  rw [←hv]
  linear_combination e
end
end TunnellRankinIntegral
end

section
/- Regularity of theta products, the vanishing of the part of level 16d, and the central value
of the published product. -/
namespace TunnellRankinIntegral
open Complex Set Filter Metric TunnellRankin TunnellRankinEisenstein
open TunnellFullClassTheta TunnellRankinCotangent TunnellEtaValue TunnellRankinMajorant
open TunnellFiniteSymbols TunnellFricke TunnellTwistCharacter
open Matrix MatrixGroups ModularGroup CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology
noncomputable section

lemma thetaProduct_meas {θ ψ : ℍ→ℂ} (hθ : Measurable θ) (hψ : Measurable ψ) :
    Measurable (thetaProduct θ ψ) := by
  apply Measurable.mul
  · exact ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).measurable.pow_const 2).mul
      etaValue_hol.continuous.measurable
  · exact Complex.continuous_conj.measurable.comp (hθ.mul hψ)

lemma product_action {θ ψ : ℍ→ℂ} (g : SL(2,ℤ)) (z : ℍ) (ε : ℂ)
    (hη : etaValue (g • z)=ε*(denom g z^2*etaValue z))
    (hp : θ (g • z)*ψ (g • z)=denom g z^2*(θ z*ψ z)) :
    thetaProduct θ ψ (g • z)=ε*thetaProduct θ ψ z := by
  let J := denom g z
  have hn : J≠0 := denom_ne_zero _ _
  have HC := height_cancel z.im hn
  change ((g • z).im:ℂ)^2*etaValue (g • z)*conj (θ (g • z)*ψ (g • z))=
    ε*((z.im:ℂ)^2*etaValue z*conj (θ z*ψ z))
  rw [hp,hη,ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,map_mul,map_pow]
  linear_combination (ε*etaValue z*conj (θ z*ψ z))*HC

lemma product_growth {θ ψ : ℍ→ℂ} {D C : ℝ} (hD : 0≤D) (hC : 0≤C)
    (hF : ∀ w : ℍ, ‖θ w‖≤D*size w^66) (hE : ∀ w : ℍ, ‖ψ w‖≤C*size w^66) (g : SL(2,ℤ)) :
    ∃ M : ℝ, 0≤M ∧ ∀ z∈fdo, ‖thetaProduct θ ψ (g • z)‖≤M := by
  obtain ⟨T,hT,hG⟩ := cusp_size g
  obtain ⟨A,hA,hη⟩ := eta_rapid g 268
  have hT' : 0≤T := by linarith
  refine ⟨D*C*T^134*A,by positivity,?_⟩
  intro z hz
  let w := g • z
  let Y := 1+z.im
  have hw := (size_one w)
  have hY : 0≤Y := by dsimp [Y]; linarith [z.im_pos]
  have Tbound := pow_le_pow_left₀ (by linarith : 0≤ size w) (hG z (fdo_subset_fd hz)) 134
  change size w^134≤(T*Y^2)^134 at Tbound
  rw [mul_pow,←pow_mul] at Tbound
  have hb := hη z (fdo_subset_fd hz)
  change ‖etaValue w‖*Y^268≤A at hb
  simp only [thetaProduct,norm_mul,Complex.norm_conj,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (g • z).im_pos.le]
  rw [←mul_assoc]
  exact bounded_product w.im_pos.le (by linarith) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hD hC hT' (size_im w) (hF w) (hE w) Tbound hb

lemma product_integrable {θ ψ : ℍ→ℂ} (hθ : Measurable θ) (hψ : Measurable ψ) {D C : ℝ}
    (hD : 0≤D) (hC : 0≤C) (hF : ∀ w : ℍ, ‖θ w‖≤D*size w^66) (hE : ∀ w : ℍ, ‖ψ w‖≤C*size w^66)
    (g : SL(2,ℤ)) : IntegrableOn (fun z => thetaProduct θ ψ (g • z)) fdo := by
  obtain ⟨M,hM,hB⟩ := product_growth hD hC hF hE g
  apply Measure.integrableOn_of_bounded fdo_finite.ne
    ((thetaProduct_meas hθ hψ).comp
      (measurePreserving_smul (g:GL (Fin 2) ℝ) volume).measurable).aestronglyMeasurable (M:=M)
  filter_upwards [ae_restrict_mem isOpen_fdo.measurableSet] with z hz
  exact hB z hz

lemma petersson_add (L : ℕ) [NeZero L] {F G : ℍ→ℂ}
    (hF : ∀ g : SL(2,ℤ), IntegrableOn (fun z => F (g • z)) fdo)
    (hG : ∀ g : SL(2,ℤ), IntegrableOn (fun z => G (g • z)) fdo) :
    petersson L (fun z => F z+G z)=petersson L F+petersson L G := by
  letI := Fintype.ofFinite (Cosets L)
  simp only [petersson,tsum_fintype]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun q _ => integral_add (hF _) (hG _))

/- A function invariant under Γ₀(L) which changes sign under an element whose two-sided
products preserve Γ₀(L) has vanishing Petersson sum. -/
lemma petersson_odd {L : ℕ} (γ : SL(2,ℤ)) (hn : ∀ h∈Gamma0 L, γ*h*γ∈Gamma0 L)
    {F : ℍ→ℂ} (hF : ∀ h : SL(2,ℤ), h∈Gamma0 L → ∀ z, F (h • z)=F z)
    (hneg : ∀ z, F (γ • z)= -F z) : petersson L F=0 := by
  let σ (q : Cosets L) : Cosets L := QuotientGroup.mk (q.out*γ⁻¹)
  have hout (q : Cosets L) : ∃ h : Gamma0 L, (σ q).out=q.out*γ⁻¹*h :=
    QuotientGroup.mk_out_eq_mul _ _
  have hσ : Function.Involutive σ := by
    intro q
    obtain ⟨h,hh⟩ := hout q
    refine Eq.trans ?_ (QuotientGroup.out_eq' q)
    change (QuotientGroup.mk ((σ q).out*γ⁻¹) : Cosets L)=_
    rw [hh]
    apply QuotientGroup.eq.mpr
    have hm := hn _ (inv_mem h.property)
    convert hm using 1
    group
  let f (q : Cosets L) : ℂ := ∫ z in fdo, F (rep q • z)
  have hterm (q : Cosets L) : f (σ q)= -f q := by
    obtain ⟨h,hh⟩ := hout q
    dsimp only [f]
    rw [←integral_neg]
    congr 1
    funext z
    have e : rep (σ q)=(h.val)⁻¹*(γ*rep q) := by
      unfold rep; rw [hh]; simp [mul_assoc]
    rw [e,mul_smul,mul_smul,hF _ (inv_mem h.property),hneg]
  have h2 : petersson L F= -petersson L F :=
    calc petersson L F=∑' q, f (σ q) := (Equiv.tsum_eq (hσ.toPerm σ) f).symm
      _ = ∑' q, -f q := tsum_congr hterm
      _ = -petersson L F := tsum_neg
  linear_combination (1/2:ℂ)*h2

variable {d : ℕ} (hsq : Squarefree d) (hd : d%8=3∧1<d) (hb : Inputs d)

include hsq hd hb in
lemma pair_action (k : ℕ) [NeZero k] (z : ℍ) (g : SL(2,ℤ)) (h4 : g∈Gamma0 (4*d))
    (hk : g∈Gamma0 (d*k)) :
    full d (g • z)*dil d k (g • z)=denom g z^2*(full d z*dil d k z) := by
  haveI : NeZero d := ⟨by omega⟩
  have hgd : g∈Gamma0 d := gamma_dvd ⟨4,by ring⟩ h4
  have e1 := full_action_odd hsq hd hb z g h4
  have e2 := dil_action hsq hd hb k z g hk
  have hc := char_square (oddCharacter d) (oddCharacter_quadratic d) g hgd
  linear_combination ((oddCharacter d) (g 1 1:ZMod d)*dil d k (g • z))*e1+
    (denom g z*full d z)*e2-(full d (g • z)*dil d k (g • z))*hc

include hsq hd hb in
lemma lower_action (z : ℍ) (g : SL(2,ℤ)) (hg : g∈Gamma0 (4*d*8)) :
    full d (g • z)*lower d (g • z)=denom g z^2*(full d z*lower d z) := by
  have h4 := gamma_dvd (dvd_mul_right _ _) hg
  have e8 := pair_action hsq hd hb 8 z g h4 (gamma_dvd ⟨4,by ring⟩ hg)
  have e32 := pair_action hsq hd hb 32 z g h4 (gamma_dvd ⟨1,by ring⟩ hg)
  unfold lower
  linear_combination e8+2*e32

include hsq hd hb in
lemma gap_action (z : ℍ) (g : SL(2,ℤ)) (hg : g∈Gamma0 (d*16)) :
    full d (g • z)*gap d (g • z)=denom g z^2*(full d z*gap d z) := by
  have h4 : g∈Gamma0 (4*d) := gamma_dvd ⟨4,by ring⟩ hg
  have e8 := pair_action hsq hd hb 8 z g h4 (gamma_dvd ⟨2,by ring⟩ hg)
  have e16 := pair_action hsq hd hb 16 z g h4 hg
  unfold gap
  linear_combination e8-e16

include hsq hd hb in
lemma comb_growth (k l : ℕ) [NeZero k] [NeZero l] (c : ℂ) :
    ∃ C : ℝ, 0≤C ∧ ∀ w : ℍ, ‖dil d k w+c*dil d l w‖≤C*(size w)^66 := by
  obtain ⟨C1,h1,e1⟩ := dil_growth hsq hd hb k
  obtain ⟨C2,h2,e2⟩ := dil_growth hsq hd hb l
  refine ⟨C1+‖c‖*C2,by positivity,fun w => ?_⟩
  calc _ ≤ ‖dil d k w‖+‖c‖*‖dil d l w‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ C1*size w^66+‖c‖*(C2*size w^66) :=
      add_le_add (e1 w) (mul_le_mul_of_nonneg_left (e2 w) (norm_nonneg _))
    _ = _ := by ring

lemma comb_meas (d k l : ℕ) [NeZero k] [NeZero l] (c : ℂ) :
    Measurable (fun w : ℍ => dil d k w+c*dil d l w) :=
  (dil_meas d k).add ((dil_meas d l).const_mul c)

/- The theta pairing is measurable, invariant under Γ₀(32d) and integrable on every translate
of the modular polygon. -/
include hsq hd hb in
theorem theta_regular :
    let P := thetaProduct (full d) (lower d)
    Measurable P ∧ (∀ (g : Gamma0 (4*d*8)) (z : ℍ), P (g.val • z)=P z) ∧
    ∀ g : SL(2,ℤ), IntegrableOn (fun z => P (g • z)) fdo := by
  intro P
  obtain ⟨D,hD,hF⟩ := full_growth hsq hd hb
  obtain ⟨C,hC,hE⟩ := comb_growth hsq hd hb 8 32 2
  refine ⟨thetaProduct_meas (full_meas d) (comb_meas d 8 32 2),?_,
    product_integrable (full_meas d) (comb_meas d 8 32 2) hD hC hF hE⟩
  intro g z
  have h := product_action (θ:=full d) (ψ:=lower d) g.val z 1
    (by rw [one_mul]; exact TunnellEtaLevel.eta_level g.val (gamma_dvd ⟨d,by ring⟩ g.property) z)
    (lower_action hsq hd hb z g.val g.property)
  rwa [one_mul] at h

include hsq hd hb in
lemma gap_vanish : petersson (4*d*8) (thetaProduct (full d) (gap d))=0 := by
  let γ : SL(2,ℤ) := ⟨!![1,0;16*(d:ℤ),1],by simp [Matrix.det_fin_two]⟩
  have hγ : γ∈Gamma0 (d*16) := by
    rw [Gamma0_mem]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨1,by simp [γ]; ring⟩
  apply petersson_odd γ
  · intro h hh
    obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hh)
    push_cast at hc
    have e := h.property
    rw [Matrix.det_fin_two,hc] at e
    have ho : Odd (h 0 0*h 1 1) := ⟨h 0 1*(16*d*c),by linear_combination e⟩
    obtain ⟨t,ht⟩ := (Int.odd_mul.mp ho).1.add_odd (Int.odd_mul.mp ho).2
    have key : (γ*h*γ) 1 0=16*(d:ℤ)*(h 0 0+h 1 1)+h 1 0+256*(d:ℤ)^2*h 0 1 := by
      change ((γ.val*h.val)*γ.val) 1 0=_
      simp [γ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct]
      ring
    rw [Gamma0_mem]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    refine ⟨t+c+8*d*h 0 1,?_⟩
    rw [key,hc,ht]
    push_cast
    ring
  · intro h hh z
    have e := product_action (θ:=full d) (ψ:=gap d) h z 1
      (by rw [one_mul]; exact TunnellEtaLevel.eta_level h (gamma_dvd ⟨d,by ring⟩ hh) z)
      (gap_action hsq hd hb z h (gamma_dvd ⟨2,by ring⟩ hh))
    rwa [one_mul] at e
  · intro z
    have e := product_action (θ:=full d) (ψ:=gap d) γ z (-1)
      (by rw [neg_one_mul]
          exact TunnellEtaLevel.eta_half γ d (by simp [γ]) (by rw [Int.odd_iff]; omega) z)
      (gap_action hsq hd hb z γ hγ)
    rwa [neg_one_mul] at e

/- The weight-two Petersson pairing of the published product is the finite winding number
times the square of the base period, with denominator exactly π². -/
include hsq hd hb in
theorem central_winding :
    (Real.pi:ℂ)^2*petersson (4*d*8) (thetaProduct (full d) (lower d)) =
      (winding d:ℤ)*baseConstant^2 := by
  haveI : NeZero (4*d*8) := ⟨by omega⟩
  have hsplit : thetaProduct (full d) (lower d)=fun z =>
      thetaProduct (full d) (second d) z+thetaProduct (full d) (gap d) z := by
    funext z
    simp only [thetaProduct]
    rw [←mul_add,←map_add]
    congr 2
    simp only [lower,second,gap]
    ring
  obtain ⟨D,hD,hF⟩ := full_growth hsq hd hb
  obtain ⟨C,hC,hE⟩ := comb_growth hsq hd hb 16 32 2
  obtain ⟨C',hC',hE'⟩ := comb_growth hsq hd hb 8 16 (-1)
  rw [hsplit,petersson_add (4*d*8) (F:=thetaProduct (full d) (second d))
    (G:=thetaProduct (full d) (gap d))
    (product_integrable (ψ:=second d) (full_meas d) (comb_meas d 16 32 2) hD hC hF hE)
    (product_integrable (ψ:=gap d) (full_meas d) (comb_meas d 8 16 (-1)) hD hC' hF hE'),
    gap_vanish hsq hd hb,add_zero]
  exact central_second hsq hd hb
end
end TunnellRankinIntegral
end

section
/- Identification with the exact signed square asserted by the public reduction,
including its polynomial Gauss sign and its displayed Nat.rec cusp algorithm. -/
namespace TunnellPublicSignedSquare
open TunnellCuspEuclid TunnellFiniteSymbols TunnellTwistCharacter Finset
noncomputable section

def folded := Nat.rec (motive:=fun _ => ℤ → ℕ → GaussianInt) (fun _ _ => 1)
  (fun _ f a n => let r := a.bmod n
                  rot (a.bdiv n)*(if r=0 then 1 else if 2*r= -(n:ℤ) then 1-iunit else
                    1-f (if 0≤r then -(n:ℤ) else (n:ℤ)) (2*r.natAbs)))

lemma folded_step (n : ℕ) (a : ℤ) (d : ℕ) :
    folded (n+1) a d = let r := a.bmod d
      rot (a.bdiv d)*(if r=0 then 1 else if 2*r= -(d:ℤ) then 1-iunit else
        1-folded n (if 0≤r then -(d:ℤ) else (d:ℤ)) (2*r.natAbs)) := rfl

lemma folded_eq (n : ℕ) : folded n=symbolAux n := by
  induction n with
  | zero => rfl
  | succ n ih => funext a d; rw [folded_step,symbolAux,ih]

lemma im_sum (N : ℕ) (f : ℕ→ℤ) (g : ℕ→GaussianInt) :
    (∑ j∈range N, (f j:GaussianInt)*g j).im=∑ j∈range N, f j*(g j).im := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ,sum_range_succ,Zsqrtd.im_add,ih,Zsqrtd.im_smul]

end
end TunnellPublicSignedSquare
end

section
/- Identifying the published class number, theta series and Petersson moment. -/
namespace SignedSquarePublic
open Polynomial Finset MatrixGroups ModularGroup CongruenceSubgroup MeasureTheory
open TunnellFullClassTheta TunnellRankinIntegral TunnellRankinCotangent TunnellRankin
open scoped UpperHalfPlane Classical ComplexConjugate
noncomputable section
def seriesK (d : ℕ) (z : ℂ) := (massP d:ℂ)/3 + 2*∑' m : ℕ,
    (∑ e ∈ m.divisors, (jacobiSym e d:ℂ))*Function.Periodic.qParam 1 z^m
def series (d : ℕ) (z : ℂ) := seriesK d z+2*seriesK d (4*z)
def product (d : ℕ) (z : ℍ) := series d z*series d (8*(z:ℂ))
def pairing (F : ℍ→ℂ) (z : ℍ) := (z.im:ℂ)^2*(ModularForm.eta (4*(z:ℂ))^2*ModularForm.eta (8*(z:ℂ))^2)*conj (F z)
def moment (d : ℕ) := ∑' q : SL(2,ℤ) ⧸ Gamma0 (32*d), ∫ z in fdo, pairing (product d) (q.out⁻¹ • z)
def regular (d : ℕ) : Prop := Measurable (pairing (product d)) ∧
  (∀ (g : Gamma0 (32*d)) z, pairing (product d) (g.val • z)=pairing (product d) z) ∧
  ∀ q : SL(2,ℤ) ⧸ Gamma0 (32*d), IntegrableOn (fun z => pairing (product d) (q.out⁻¹ • z)) fdo

lemma seriesK_eq (d k : ℕ) [NeZero k] (z : ℍ) : seriesK d ((k:ℂ)*(z:ℂ))=dil d k z := by
  simp only [seriesK,dil,thetaK,ser,rAll,Int.cast_sum]
  rfl

lemma series_eq (d : ℕ) (z : ℍ) : series d z=full d z := by
  have h1 := seriesK_eq d 1 z
  have h4 := seriesK_eq d 4 z
  simp only [Nat.cast_one,one_mul,Nat.cast_ofNat] at h1 h4
  unfold series full
  rw [h1,h4]

lemma series_eight (d : ℕ) (z : ℍ) : series d (8*(z:ℂ))=lower d z := by
  have h8 := seriesK_eq d 8 z
  have h32 := seriesK_eq d 32 z
  simp only [Nat.cast_ofNat] at h8 h32
  unfold series lower
  rw [h8,show (4:ℂ)*(8*(z:ℂ))=32*(z:ℂ) by ring,h32]

theorem pairing_eq (d : ℕ) : pairing (product d)=thetaProduct (full d) (lower d) := by
  funext z
  unfold pairing product thetaProduct
  rw [series_eq,series_eight]; rfl

variable {d : ℕ} (hn : Squarefree d) (hd : d%8=3∧1<d) (hv : Inputs d)

include hn hd hv in
theorem public_rankin :
    regular d ∧ moment d=petersson (4*d*8) (thetaProduct (full d) (lower d)) := by
  have eq : 32*d=4*d*8 := by ring
  obtain ⟨r1,r2,r3⟩ := theta_regular hn hd hv
  unfold regular moment petersson
  rw [pairing_eq d]
  refine ⟨⟨r1,fun g z => r2 ⟨g.val,eq ▸ g.property⟩ z,fun q => r3 _⟩,?_⟩
  rw [eq]
  rfl

end
end SignedSquarePublic
end

section
/- Rankin's Petersson moment is the finite winding number times a fixed nonzero period,
and the theta pairing is regular at level 32d. -/
open TunnellFricke TunnellFiniteSymbols TunnellPublicSignedSquare TunnellTwistCharacter
open TunnellCuspEuclid SignedSquarePublic Finset TunnellFullClassTheta
noncomputable section

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H1_R2.H3 := by
  let W (d : ℕ) : ℤ := epsilon d*(∑ j∈range d, (jacobiSym j d:GaussianInt)*folded d (4*j) d).im
  change ∃ C : ℂ, C≠0 ∧ ∀ d : ℕ, Squarefree d → d%8=3 → 1<d →
    ∑ a∈range d, (jacobiSym a d:ℂ)*Complex.exp (2*Real.pi*Complex.I*a/d)=Complex.I*Real.sqrt d →
    ∑ a∈range d, (jacobiSym a d:ℝ)*Real.cot (Real.pi*a/d)=2*Real.sqrt d*(massP d)/3 →
    regular d ∧ moment d=(W d:ℂ)*C
  have hπ : (Real.pi:ℂ)^2≠0 := pow_ne_zero 2 (by exact_mod_cast Real.pi_ne_zero)
  refine ⟨baseConstant^2/(Real.pi:ℂ)^2,div_ne_zero (pow_ne_zero _ base_ne_zero) hπ,?_⟩
  intro d hs h8 h1 hg hc
  have hd : d%8=3∧1<d := ⟨h8,h1⟩
  have hb : Inputs d := ⟨hg,hc⟩
  haveI : NeZero d := ⟨by omega⟩
  have hw : W d=winding d := by
    dsimp only [W]
    rw [epsilon_one (Nat.odd_iff.mpr (by omega)) (gauss_value hd hb),one_mul,folded_eq,im_sum]
    rfl
  obtain ⟨hr,hm⟩ := public_rankin hs hd hb
  refine ⟨hr,?_⟩
  rw [hw,hm,mul_div_assoc']
  apply (eq_div_iff hπ).mpr
  linear_combination TunnellRankinIntegral.central_winding hs hd hb

end

end
