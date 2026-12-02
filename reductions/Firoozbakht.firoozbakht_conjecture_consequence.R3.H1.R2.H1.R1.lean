import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2
import Mathlib

/-! LOW, and Dusart's inequality under the Riemann hypothesis up to height 15000000, from the
explicit formula (H1), Rosser's zero count (H2), four finite computations (H3: B1, B2a, B2b, LOW)
and a zero-free region with the Brun-Titchmarsh bound (H4).

LOW is passed through. Given the Riemann hypothesis up to height 15000000 (ZA), `pa_psi_bound`
proves `x - x / log² x + 4 √x ≤ ψ(x)` for `x ≥ 10^8`, and `dusart_of_psi` turns that, with B1, B2a
and B2b, into Dusart's inequality by partial summation.

Blocks, in order: partial summation from the anchor at 10^8; smoothing lemmas; sums over the zeros;
the Brun-Titchmarsh bridge; the tail beyond `exp 10000`; nine rows from 10^8 to `exp 10000`; `main`.

The partial summation lemma `counting_from_theta` and the anchor lemmas are adapted from
reductions/Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.lean (Apache-2.0); see also
reductions/Firoozbakht.firoozbakht_conjecture_consequence.R2.lean (Apache-2.0). -/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2_H1_R1

open Real

/-- EF: the explicit formula for the integrated Chebyshev function, with the gamma part bounded. -/
def H1 : Prop := ∀ t : ℝ, 1 ≤ t →
  Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
      (((t : ℂ) - 1) / (2 - (ρ : ℂ)) - (t : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))
        + (t : ℂ) / (ρ : ℂ) - 1 / (1 + (ρ : ℂ)))) ∧
  ∃ g : ℝ, t - 3/2 ≤ g ∧ g ≤ t ∧
    ((∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * (t - n) : ℝ) : ℂ) =
      (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
          (((t : ℂ) - 1) / (2 - (ρ : ℂ)) - (t : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))
            + (t : ℂ) / (ρ : ℂ) - 1 / (1 + (ρ : ℂ))))
      + (g : ℂ) + ((t : ℂ) ^ 2 / 2 - 7 / 2 * t + 3)
      - ((t : ℂ) - 1) * (deriv riemannZeta 2 / riemannZeta 2)

/-- NT: Rosser's explicit zero count. -/
def H2 : Prop :=
  ∀ T : ℝ, 100 ≤ T →
    |(∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8)| <
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588

/-- The finite computations: B1 (Dusart's inequality below 10^8), B2a (a lower bound for the number
of primes up to 10^8), B2b (an upper bound for theta at 10^8) and LOW (sign data from 14 to 200). -/
def H3 : Prop := ((∀ n : ℕ, 5393 ≤ n → n < 100000000 → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting) ∧
 (5761455 ≤ Nat.primeCounting 100000000) ∧
 (Chebyshev.theta 100000000 ≤ 100050000) ∧
 (∃ τ : ℕ → ℚ, StrictMono τ ∧ τ 0 = 14 ∧ τ 79 = 200 ∧
 ∀ i : ℕ, i ≤ 79 →
 0 < (-1:ℝ)^(i+1) * (completedRiemannZeta (1/2 + ((τ i : ℚ) : ℝ) * Complex.I)).re)) ∧
  (∀ x ∈ ([(69133301/65536,0), (87105469/65536,1), (129579248/65536,1), (281331107/65536,0), (300790398/65536,0), (327050637/65536,1), (342702182/65536,0), (459085044/65536,0), (1123536353/65536,0), (1397553207/65536,0), (1442842539/65536,0), (2174444078/65536,0), (3340100132/65536,0), (3753487557/65536,0), (4137760980/65536,1), (4369815019/65536,0), (4701087896/65536,1), (5175693019/65536,0), (11340511992/65536,0), (11944496940/65536,0), (12928219121/65536,1), (14345845616/65536,1), (15336531657/65536,0), (17699392611/65536,0), (17904020094/65536,0), (19837767230/65536,0), (23833553621/65536,0), (26334209232/65536,0), (28943962788/65536,0), (29723251861/65536,0), (30174276844/65536,0), (33519363625/65536,1), (36381453443/65536,1), (39317888998/65536,1), (42288804199/65536,0), (43471241858/65536,1), (46661894387/65536,1), (51370990014/65536,0), (71713562846/65536,0), (98356801923/65536,0), (116607733318/65536,1), (128566820535/65536,0), (139238140956/65536,0), (141547776041/65536,1), (145368634861/65536,1), (153159454435/65536,0), (173734927542/65536,0), (243875898855/65536,0), (282907932640/65536,1), (317328186931/65536,0), (322862455311/65536,0), (429480431297/65536,1), (615002592015/65536,0), (747905162454/65536,1)] : List (ℚ × ℕ)),
 let t : ℝ := ((x.1 : ℚ) : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^x.2 *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
 - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
 / (96*π^2*a))))

/-- CR and BT: a zero-free region above height 10^6 and the Brun-Titchmarsh bound. -/
def H4 : Prop :=
  (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → 1000000 ≤ |ρ.im| →
    ρ.re ≤ 1 - 1 / (193/20 * log (|ρ.im| / 4))) ∧
  (∀ x t : ℕ, 2 ≤ t → ∀ z : ℝ, 1 < z →
    (Nat.primeCounting x : ℝ) - Nat.primeCounting (x - t) ≤
      z + (2 * t / Real.log z + 5 * z * (1 + Real.log z) ^ 3))

/- ## Partial summation from the anchor at 10^8

Below 10^8 Dusart's inequality is the finite hypothesis. From 10^8 on it follows from a lower bound
for theta: `psi_sub_theta_le` (`ψ(x) - θ(x) ≤ 4 √x`), `theta_lower`, Mathlib's
`π(x) = θ(x) / log x + ∫_2^x θ(t) / (t log² t) dt` at `10^8` and at `x`, and the anchor
`10^8 / (L - 1) + 50000 / L + 10^8 / L³ ≤ 5761455` with `L = log 10^8 ≥ 18.4198`. -/

/-- The prime powers above the first contribute at most `4 √x` to psi. With `y = x^(1/12)`
the bound is `log 4 · y^6 + 12 y^3 log y + 2 (log 4 + 4) y^4 ≤ 4 y^6`, true for `y ≥ 3`. -/
lemma psi_sub_theta_le {x : ℝ} (hx : 100000000 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 4*√x := by
  have x0 : 0 ≤ x := by linarith
  have x1 : 1 ≤ x := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ ((1:ℝ)/12) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := hy ▸ rpow_nonneg x0 _
  have y12 : y^12 = x := by
    rw [hy, ← rpow_natCast, ← rpow_mul x0]
    norm_num
  have y3 : 3 ≤ y := by
    by_contra! h
    have lt : y^12 < 3^12 := pow_lt_pow_left₀ h y0 (by norm_num)
    rw [y12] at lt
    norm_num at lt
    linarith
  have e2 : x ^ (2:ℝ)⁻¹ = y^6 := by
    rw [hy, ← rpow_natCast, ← rpow_mul x0]
    norm_num
  have e3 : x ^ (3:ℝ)⁻¹ = y^4 := by
    rw [hy, ← rpow_natCast, ← rpow_mul x0]
    norm_num
  have e5 : x ^ (5:ℝ)⁻¹ ≤ y^4 := by
    rw [← e3]
    exact rpow_le_rpow_of_exponent_le x1 (by norm_num)
  have sq : √x = y^6 := by
    rw [← y12, show y^12 = (y^6)^2 by ring, sqrt_sq (by positivity)]
  have sq6 : √(y^6) = y^3 := by
    rw [show y^6 = (y^3)^2 by ring, sqrt_sq (by positivity)]
  have y6 : 1 ≤ y^6 := one_le_pow₀ (by linarith)
  have key := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have p2 := Chebyshev.psi_le y6
  have p3 := Chebyshev.psi_le_const_mul_self (x := y^4) (by positivity)
  have p5 : Chebyshev.psi (x ^ (5:ℝ)⁻¹) ≤ (log 4 + 4) * y^4 := (Chebyshev.psi_mono e5).trans p3
  rw [e2, e3] at key
  rw [sq6, log_pow] at p2
  have ly : log y ≤ y - 1 := log_le_sub_one_of_pos (by linarith)
  have l4 : log 4 ≤ 1.39 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    have l2 := log_two_lt_d9
    norm_num at l2 ⊢
    linarith
  have y3pos : 0 ≤ y^3 := by positivity
  have y4pos : 0 ≤ y^4 := by positivity
  have y6pos : 0 ≤ y^6 := by positivity
  have a := mul_le_mul_of_nonneg_right l4 y6pos
  have b := mul_le_mul_of_nonneg_left ly y3pos
  have c := mul_le_mul_of_nonneg_right l4 y4pos
  have d : 0 ≤ y^4 * (y^2 - 9) := mul_nonneg y4pos (by nlinarith only [y3])
  rw [sq]
  push_cast at p2
  nlinarith only [key, p2, p3, p5, a, b, c, d, y3pos, y6pos]

/-- The lower bound for theta that the partial summation uses. -/
lemma theta_lower (psi : ∀ x : ℝ, 100000000 ≤ x → x - x/(log x)^2 + 4*√x ≤ Chebyshev.psi x)
    {x : ℝ} (hx : 100000000 ≤ x) :
    x - x/(log x)^2 ≤ Chebyshev.theta x := by
  have a := psi x hx
  have b := psi_sub_theta_le hx
  linarith only [a, b]

lemma ne_zero_of_log_pos {x : ℝ} (hx : 0 < log x) : x ≠ 0 := by
  rintro rfl
  simp at hx

/-- The derivative of the difference between the target and the main term from theta. -/
lemma hasDerivAt_gap {x : ℝ} (hx : 2 ≤ log x) :
    HasDerivAt (fun t : ℝ => t/(log t-1) - (t-t/(log t)^2)/log t)
      ((log x-2)/(log x-1)^2 - (1/log x-1/(log x)^2-1/(log x)^3+3/(log x)^4)) x := by
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = log x := ⟨_, rfl⟩
  rw [← hLdef] at hx ⊢
  have hL : 0 < L := by linarith
  have hL1 : 0 < L-1 := by linarith
  have hne : x ≠ 0 := ne_zero_of_log_pos (hLdef ▸ hL)
  have hlog : HasDerivAt log x⁻¹ x := hasDerivAt_log hne
  have hsub : HasDerivAt (fun t : ℝ => log t-1) x⁻¹ x := hlog.sub_const 1
  have htarget : HasDerivAt (fun t : ℝ => t/(log t-1)) ((1*(L-1)-x*x⁻¹)/(L-1)^2) x := by
    have h := (hasDerivAt_id' x).fun_div hsub (by rw [← hLdef]; exact hL1.ne')
    rw [← hLdef] at h
    exact h
  have hpow : HasDerivAt (fun t : ℝ => (log t)^2) (2*L*x⁻¹) x := by
    have h : HasDerivAt (fun t : ℝ => (log t)^2) (2*(log x)^1*x⁻¹) x := hlog.fun_pow 2
    rw [← hLdef, pow_one] at h
    exact h
  have hnum : HasDerivAt (fun t : ℝ => t-t/(log t)^2) (1-(1*L^2-x*(2*L*x⁻¹))/(L^2)^2) x := by
    have h := (hasDerivAt_id' x).fun_sub
      ((hasDerivAt_id' x).fun_div hpow (by rw [← hLdef]; exact pow_ne_zero 2 hL.ne'))
    rw [← hLdef] at h
    exact h
  have hbase : HasDerivAt (fun t : ℝ => (t-t/(log t)^2)/log t)
      (((1-(1*L^2-x*(2*L*x⁻¹))/(L^2)^2)*L-(x-x/L^2)*x⁻¹)/L^2) x := by
    have h := hnum.fun_div hlog (by rw [← hLdef]; exact hL.ne')
    rw [← hLdef] at h
    exact h
  have hval : (1*(L-1)-x*x⁻¹)/(L-1)^2 -
      ((1-(1*L^2-x*(2*L*x⁻¹))/(L^2)^2)*L-(x-x/L^2)*x⁻¹)/L^2 =
      (L-2)/(L-1)^2 - (1/L-1/L^2-1/L^3+3/L^4) := by
    field_simp
    ring
  rw [← hval]
  exact htarget.fun_sub hbase

/-- The derivative of the difference is at most the integrand that theta supplies. -/
lemma gap_rate_le {L : ℝ} (hL : 2 ≤ L) :
    (L-2)/(L-1)^2 - (1/L-1/L^2-1/L^3+3/L^4) ≤ 1/L^2 - 1/L^4 := by
  have h0 : 0 < L := by linarith
  have h1 : 0 < L-1 := by linarith
  have eq : 1/L^2 - 1/L^4 - ((L-2)/(L-1)^2 - (1/L-1/L^2-1/L^3+3/L^4)) =
      (4*L^2-5*L+2)/(L^4*(L-1)^2) := by
    field_simp
    ring
  have nonneg : 0 ≤ (4*L^2-5*L+2)/(L^4*(L-1)^2) :=
    div_nonneg (by nlinarith only [hL]) (by positivity)
  linarith only [eq, nonneg]

lemma continuousOn_gap_rate {A : ℝ} (hA : 0 < A) (hlogA : 2 ≤ log A) :
    ContinuousOn (fun x : ℝ =>
      (log x-2)/(log x-1)^2 - (1/log x-1/(log x)^2-1/(log x)^3+3/(log x)^4)) (Set.Ici A) := by
  intro x hx
  have hlogx : 2 ≤ log x := hlogA.trans (log_le_log hA hx)
  have hL : 0 < log x := by linarith
  have hL1 : 0 < log x-1 := by linarith
  have hlogc : ContinuousAt log x := continuousAt_log (ne_zero_of_log_pos hL)
  have h1 : ContinuousAt (fun t : ℝ => (log t-2)/(log t-1)^2) x :=
    (hlogc.sub continuousAt_const).div ((hlogc.sub continuousAt_const).pow 2)
      (pow_ne_zero 2 hL1.ne')
  have hinv (k : ℕ) (a : ℝ) : ContinuousAt (fun t : ℝ => a/(log t)^k) x :=
    continuousAt_const.div (hlogc.pow k) (pow_ne_zero k hL.ne')
  have h0 : ContinuousAt (fun t : ℝ => 1/log t) x := continuousAt_const.div hlogc hL.ne'
  exact (h1.sub (((h0.sub (hinv 2 1)).sub (hinv 3 1)).add (hinv 4 3))).continuousWithinAt

/-- Partial summation from the anchor `A`: a lower bound for theta beyond `A`, the prime count
and theta at `A`, and a bound for the derivative of the difference give the count bound. -/
lemma counting_from_theta {A x : ℝ} (hA : 2 ≤ A) (hlogA : 2 ≤ log A) (hx : A ≤ x)
    (hTheta : ∀ t : ℝ, A ≤ t → t - t/(log t)^2 ≤ Chebyshev.theta t)
    (hAnchor : A/(log A-1) - (A-A/(log A)^2)/log A + Chebyshev.theta A/log A ≤
      (Nat.primeCounting ⌊A⌋₊ : ℝ))
    (rate : ℝ → ℝ) (rateCont : ContinuousOn rate (Set.Ici A))
    (hRate : ∀ t : ℝ, A ≤ t →
      HasDerivAt (fun t : ℝ => t/(log t-1) - (t-t/(log t)^2)/log t) (rate t) t ∧
      rate t ≤ 1/(log t)^2 - 1/(log t)^4) :
    x/(log x-1) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  let weight := fun t : ℝ => Chebyshev.theta t/(t*log t^2)
  let target := fun t : ℝ => t/(log t-1)
  let base := fun t : ℝ => (t-t/(log t)^2)/log t
  have positive (t : ℝ) (ht : A ≤ t) : 0 < t ∧ 0 < log t := by
    have hAt := log_le_log (by linarith : 0 < A) ht
    exact ⟨by linarith, by linarith⟩
  have pointLo (t : ℝ) (ht : A ≤ t) : base t ≤ Chebyshev.theta t/log t :=
    div_le_div_of_nonneg_right (hTheta t ht) (positive t ht).2.le
  have integrableStart (t : ℝ) (ht : 2 ≤ t) :
      IntervalIntegrable weight MeasureTheory.volume 2 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq t)
  have intTail : IntervalIntegrable weight MeasureTheory.volume A x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).2
      ((Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
        (Set.Icc_subset_Icc_left hA))
  have subInterval : Set.Icc A x ⊆ Set.Ici A := fun t ht => ht.1
  have intRate : IntervalIntegrable rate MeasureTheory.volume A x :=
    (rateCont.mono subInterval).intervalIntegrable_of_Icc hx
  have rateBound (t : ℝ) (ht : t ∈ Set.Icc A x) : rate t ≤ weight t := by
    have ⟨hp, hl⟩ := positive t ht.1
    calc
      rate t ≤ 1/(log t)^2 - 1/(log t)^4 := (hRate t ht.1).2
      _ = (t-t/(log t)^2)/(t*log t^2) := by
        field_simp
      _ ≤ weight t := div_le_div_of_nonneg_right (hTheta t ht.1)
        (mul_nonneg hp.le (sq_nonneg (log t)))
  have integralRate : (∫ t in A..x, rate t) = target x - base x - (target A - base A) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ intRate
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact (hRate t ht.1).1
  have integralBound := intervalIntegral.integral_mono_on hx intRate intTail rateBound
  rw [integralRate] at integralBound
  have split := intervalIntegral.integral_add_adjacent_intervals
    (integrableStart A hA) intTail
  have piA := Chebyshev.primeCounting_eq_theta_div_log_add_integral hA
  have piX := Chebyshev.primeCounting_eq_theta_div_log_add_integral (hA.trans hx)
  change (Nat.primeCounting ⌊A⌋₊ : ℝ) = Chebyshev.theta A/log A +
    (∫ t in 2..A, weight t) at piA
  change (Nat.primeCounting ⌊x⌋₊ : ℝ) = Chebyshev.theta x/log x +
    (∫ t in 2..x, weight t) at piX
  change target A - base A + Chebyshev.theta A/log A ≤ _ at hAnchor
  change target x ≤ _
  linarith only [piX, piA, split, integralBound, hAnchor, pointLo x hx]

lemma log_anchor_lower : (18.4198 : ℝ) ≤ log 100000000 := by
  have nn : (2 : ℕ)^6803 ≤ (100000000 : ℕ)^256 := by decide +kernel
  have rr : (2 : ℝ)^6803 ≤ (100000000 : ℝ)^256 := by exact_mod_cast nn
  have logs := log_le_log (by positivity) rr
  simp only [log_pow, Nat.cast_ofNat] at logs
  linarith only [logs, log_two_gt_d9]

/-- The anchor: `10^8/(L-1) + 50000/L + 10^8/L^3 ≤ 5761455` for `L = log 10^8 ≥ 18.4198`. -/
lemma anchor_from_count (hcount : 5761455 ≤ Nat.primeCounting 100000000)
    (htheta : Chebyshev.theta 100000000 ≤ 100050000) :
    (100000000 : ℝ)/(log 100000000-1) -
        (100000000-100000000/(log 100000000)^2)/log 100000000 +
        Chebyshev.theta 100000000/log 100000000 ≤
      (Nat.primeCounting 100000000 : ℝ) := by
  have hbl := log_anchor_lower
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = log 100000000 := ⟨_, rfl⟩
  rw [← hLdef] at hbl ⊢
  have hb : (0 : ℝ) < 18.4198 := by norm_num
  have hL : 0 < L := hb.trans_le hbl
  have a1 : (100000000 : ℝ)/(L-1) ≤ 100000000/(18.4198-1) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hbl])
  have a2 : (50000 : ℝ)/L ≤ 50000/18.4198 :=
    div_le_div_of_nonneg_left (by norm_num) hb hbl
  have a3 : (100000000 : ℝ)/L^3 ≤ 100000000/18.4198^3 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hb 3) (pow_le_pow_left₀ hb.le hbl 3)
  have t1 : Chebyshev.theta 100000000/L ≤ 100050000/L :=
    div_le_div_of_nonneg_right htheta hL.le
  have eq : (100000000-100000000/L^2)/L = 100000000/L - 100000000/L^3 := by
    field_simp
  have eq2 : (100050000 : ℝ)/L = 100000000/L + 50000/L := by ring
  have v : (100000000 : ℝ)/(18.4198-1) + 50000/18.4198 + 100000000/18.4198^3 ≤ 5761455 := by
    norm_num
  have h : (5761455 : ℝ) ≤ (Nat.primeCounting 100000000 : ℝ) := by exact_mod_cast hcount
  rw [eq]
  linarith only [a1, a2, a3, t1, eq2, v, h]

/-- Dusart's inequality from the finite range B1, the anchor B2a and B2b, and the psi bound. -/
lemma dusart_of_psi
    (finite : ∀ n : ℕ, 5393 ≤ n → n < 100000000 → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting)
    (count : 5761455 ≤ Nat.primeCounting 100000000)
    (thetaAnchor : Chebyshev.theta 100000000 ≤ 100050000)
    (psi : ∀ x : ℝ, 100000000 ≤ x → x - x/(log x)^2 + 4*√x ≤ Chebyshev.psi x) :
    ∀ n : ℕ, 5393 ≤ n → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting := by
  intro n hn
  by_cases hsmall : n < 100000000
  · exact finite n hn hsmall
  · have hA : (2 : ℝ) ≤ 100000000 := by norm_num
    have hLogA : (2 : ℝ) ≤ log 100000000 :=
      (by norm_num : (2 : ℝ) ≤ 18.4198).trans log_anchor_lower
    have hLarge : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_not_lt hsmall
    have logLarge (t : ℝ) (ht : (100000000 : ℝ) ≤ t) : 2 ≤ log t :=
      hLogA.trans (log_le_log (by norm_num) ht)
    have anchor : (100000000 : ℝ)/(log 100000000-1) -
        (100000000-100000000/(log 100000000)^2)/log 100000000 +
        Chebyshev.theta 100000000/log 100000000 ≤
          (Nat.primeCounting ⌊(100000000 : ℝ)⌋₊ : ℝ) := by
      rw [show ⌊(100000000 : ℝ)⌋₊ = 100000000 by norm_num]
      exact anchor_from_count count thetaAnchor
    have result := counting_from_theta hA hLogA hLarge
      (fun t ht => theta_lower psi ht) anchor
      (fun t : ℝ => (log t-2)/(log t-1)^2 - (1/log t-1/(log t)^2-1/(log t)^3+3/(log t)^4))
      (continuousOn_gap_rate (by norm_num) hLogA)
      (fun t ht => ⟨hasDerivAt_gap (logLarge t ht), gap_rate_le (logLarge t ht)⟩)
    rw [Nat.floor_natCast] at result
    exact result


/- The smoothing inequality. `psi_smoothing` is the one-sided lemma `main` consumes:
a lower bound for psi from EF with m-fold averaging. `psi_smoothing_two_sided` is the form with the
window centred, given a growth bound for psi on the window. `sm_low_of_za` supplies the hypothesis
`hlow` from ZA. Everything else (`sm_*`) is internal. No definitions. -/

section Smoothing
open Finset

lemma sm_tsum_integral {ι : Type*} (f : ι → ℝ → ℝ) (B : ι → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hc : ∀ i, Continuous (f i)) (hB : ∀ i, ∀ u ∈ Set.Icc a b, |f i u| ≤ B i) (hs : Summable B) :
    IntervalIntegrable (fun u => ∑' i, f i u) MeasureTheory.volume a b ∧
      ∫ u in a..b, ∑' i, f i u = ∑' i, ∫ u in a..b, f i u := by
  have hcont : ContinuousOn (fun u => ∑' i, f i u) (Set.Icc a b) :=
    continuousOn_tsum (fun i => (hc i).continuousOn) hs (fun i u hu => by simpa using hB i u hu)
  refine ⟨hcont.intervalIntegrable_of_Icc hab, ?_⟩
  have hsc : (Function.support B).Countable := hs.countable_support
  have : Countable (Function.support B) := hsc.to_subtype
  have hz : ∀ i, i ∉ Function.support B → ∀ u ∈ Set.Icc a b, f i u = 0 := by
    intro i hi u hu
    have h1 := hB i u hu
    rw [Function.notMem_support.mp hi] at h1
    exact abs_nonpos_iff.mp h1
  have h1 : ∀ u ∈ Set.uIcc a b, ∑' i, f i u = ∑' i : Function.support B, f i u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    symm
    apply tsum_subtype_eq_of_support_subset (f := fun i => f i u)
    intro i hi
    by_contra hni
    exact hi (hz i hni u hu)
  have h2 : ∑' i, ∫ u in a..b, f i u = ∑' i : Function.support B, ∫ u in a..b, f i u := by
    symm
    apply tsum_subtype_eq_of_support_subset (f := fun i => ∫ u in a..b, f i u)
    intro i hi
    by_contra hni
    apply hi
    have : ∫ u in a..b, f i u = ∫ u in a..b, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      exact hz i hni u hu
    simpa using this
  rw [h2, intervalIntegral.integral_congr h1]
  symm
  apply HasSum.tsum_eq
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun (i : Function.support B) (_ : ℝ) => B i)
  · intro i
    exact (hc i).aestronglyMeasurable
  · intro i
    refine Filter.Eventually.of_forall (fun u hu => ?_)
    rw [Set.uIoc_of_le hab] at hu
    simpa using hB i u ⟨hu.1.le, hu.2⟩
  · exact Filter.Eventually.of_forall (fun u _ => hs.subtype _)
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall (fun u hu => ?_)
    rw [Set.uIoc_of_le hab] at hu
    have hu' : u ∈ Set.Icc a b := ⟨hu.1.le, hu.2⟩
    apply Summable.hasSum
    apply Summable.of_norm_bounded (hs.subtype (Function.support B))
    intro i
    simpa using hB i.1 u hu'

lemma sm_binom (k : ℕ) (P : ℕ → ℂ) :
    ∑ j ∈ range (k+1), (-1:ℂ)^j * (k.choose j) * (P j - P (j+1)) =
    ∑ j ∈ range (k+2), (-1:ℂ)^j * ((k+1).choose j) * P j := by
  have h1 : ∑ j ∈ range (k+2), (-1:ℂ)^j * (k.choose j) * P j
      = ∑ j ∈ range (k+1), (-1:ℂ)^j * (k.choose j) * P j := by
    rw [Finset.sum_range_succ _ (k+1)]; simp
  have h2 := Finset.sum_range_succ' (fun j => (-1:ℂ)^j * (k.choose j) * P j) (k+1)
  rw [h1] at h2
  calc ∑ j ∈ range (k+1), (-1:ℂ)^j * (k.choose j) * (P j - P (j+1))
      = ∑ j ∈ range (k+1), (-1:ℂ)^j * (k.choose j) * P j
        + ∑ j ∈ range (k+1), (-1:ℂ)^(j+1) * (k.choose j) * P (j+1) := by
        rw [← sum_add_distrib]; exact sum_congr rfl (fun j _ => by ring)
    _ = (∑ j ∈ range (k+1), (-1:ℂ)^(j+1) * (k.choose (j+1)) * P (j+1) + (-1:ℂ)^0 * (k.choose 0) * P 0)
        + ∑ j ∈ range (k+1), (-1:ℂ)^(j+1) * (k.choose j) * P (j+1) := by rw [h2]
    _ = ∑ j ∈ range (k+2), (-1:ℂ)^j * ((k+1).choose j) * P j := by
        rw [Finset.sum_range_succ' _ (k+1), add_right_comm, ← sum_add_distrib]
        congr 1
        · exact sum_congr rfl (fun j _ => by rw [Nat.choose_succ_succ]; push_cast; ring)
        · simp

lemma sm_tower (ρ : ℂ) (hρ : 0 < ρ.re) (h : ℝ) (hh : 0 < h) :
    ∃ G : ℕ → ℝ → ℂ,
      (∀ t : ℝ, G 0 t = (t:ℂ)^ρ / ρ) ∧
      (∀ k, Continuous (G k)) ∧
      (∀ (k : ℕ) (t : ℝ), ∫ u in (t-h)..t, G k u = h * G (k+1) t) ∧
      (∀ (k : ℕ) (t : ℝ), k * h ≤ t →
        ‖G k t‖ ≤ (2/h)^k * t^(ρ.re + k) / ∏ j ∈ range (k+1), ‖ρ + j‖) := by
  have hne : ∀ j : ℕ, ρ + j ≠ 0 := by
    intro j hj
    have := congrArg Complex.re hj
    simp at this
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hprod : ∀ k : ℕ, ∏ j ∈ range (k+1), (ρ + j) ≠ 0 := fun k =>
    Finset.prod_ne_zero_iff.mpr (fun j _ => hne j)
  have hcpow : ∀ (k : ℕ) (j : ℕ), Continuous (fun u : ℝ => (((u - j * h : ℝ)) : ℂ) ^ (ρ + k)) := by
    intro k j
    have h1 : Continuous (fun x : ℝ => (x : ℂ) ^ (ρ + k)) :=
      Complex.continuous_ofReal_cpow_const (by simp; positivity)
    exact h1.comp (by fun_prop)
  refine ⟨fun k t => ((h:ℂ)^k)⁻¹ * (∏ j ∈ range (k+1), (ρ + j))⁻¹ *
    ∑ j ∈ range (k+1), (-1:ℂ)^j * (k.choose j) * (((t - j * h : ℝ)) : ℂ) ^ (ρ + k), ?_, ?_, ?_, ?_⟩
  · intro t
    simp [div_eq_inv_mul]
  · intro k
    exact continuous_const.mul (continuous_finsetSum _ (fun j _ => continuous_const.mul (hcpow k j)))
  · intro k t
    have hint : ∀ j : ℕ, ∫ u in (t-h)..t, (((u - j * h : ℝ)) : ℂ) ^ (ρ + k)
        = ((((t - j * h : ℝ)) : ℂ) ^ (ρ + k + 1) - (((t - (j+1 : ℕ) * h : ℝ)) : ℂ) ^ (ρ + k + 1))
            / (ρ + k + 1) := by
      intro j
      rw [intervalIntegral.integral_comp_sub_right (fun v : ℝ => (v:ℂ) ^ (ρ + k)) (j * h)]
      rw [integral_cpow (Or.inl (by simp; linarith [Nat.cast_nonneg (α := ℝ) k]))]
      congr 3
      push_cast; ring
    simp only []
    have hsumint : ∫ u in (t-h)..t, ∑ j ∈ range (k+1),
          (-1:ℂ)^j * (k.choose j) * (((u - j * h : ℝ)) : ℂ) ^ (ρ + k)
        = ∑ j ∈ range (k+1), ∫ u in (t-h)..t,
          (-1:ℂ)^j * (k.choose j) * (((u - j * h : ℝ)) : ℂ) ^ (ρ + k) :=
      intervalIntegral.integral_finsetSum
        (fun j _ => (continuous_const.mul (hcpow k j)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, hsumint]
    simp only [intervalIntegral.integral_const_mul, hint]
    have hb := sm_binom k (fun j => (((t - j * h : ℝ)) : ℂ) ^ (ρ + k + 1))
    have hk1 : ρ + (k:ℂ) + 1 ≠ 0 := by
      have := hne (k+1); push_cast at this; rwa [add_assoc]
    have e1 : ∑ j ∈ range (k+1), (-1:ℂ)^j * (k.choose j) *
        (((((t - j * h : ℝ)) : ℂ) ^ (ρ + k + 1) - (((t - (j+1 : ℕ) * h : ℝ)) : ℂ) ^ (ρ + k + 1))
            / (ρ + k + 1))
        = (ρ + k + 1)⁻¹ * ∑ j ∈ range (k+2), (-1:ℂ)^j * ((k+1).choose j) *
            (((t - j * h : ℝ)) : ℂ) ^ (ρ + k + 1) := by
      rw [← hb, Finset.mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    rw [e1, Finset.prod_range_succ _ (k+1)]
    have hh0 : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hp := hprod k
    have e2 : ρ + ((k+1 : ℕ) : ℂ) = ρ + k + 1 := by push_cast; ring
    rw [e2]
    generalize (∑ j ∈ range (k+2), (-1:ℂ)^j * ((k+1).choose j) *
            (((t - j * h : ℝ)) : ℂ) ^ (ρ + k + 1)) = S
    generalize (∏ j ∈ range (k+1), (ρ + j)) = Pk at hp ⊢
    field_simp
    ring
  · intro k t hkt
    have hβ : 0 ≤ ρ.re + k := by positivity
    have hβ' : (ρ + (k:ℂ)).re ≠ 0 := by
      simp; have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have hterm : ∀ j ∈ range (k+1),
        ‖(-1:ℂ)^j * (k.choose j) * (((t - j * h : ℝ)) : ℂ) ^ (ρ + k)‖
          ≤ (k.choose j) * t ^ (ρ.re + k) := by
      intro j hj
      have hjk : (j:ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hs0 : 0 ≤ t - j * h := by nlinarith
      have hst : t - j * h ≤ t := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_nonneg hs0 hβ']
      have : (ρ + (k:ℂ)).re = ρ.re + k := by simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0 hst hβ) (Nat.cast_nonneg _)
    have hsum : ‖∑ j ∈ range (k+1), (-1:ℂ)^j * (k.choose j) * (((t - j * h : ℝ)) : ℂ) ^ (ρ + k)‖
        ≤ 2^k * t ^ (ρ.re + k) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
      rw [← Finset.sum_mul]
      congr 1
      have := Nat.sum_range_choose k
      exact_mod_cast this
    simp only []
    rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, norm_prod, Complex.norm_real,
      Real.norm_of_nonneg hh.le]
    have hP : 0 < ∏ j ∈ range (k+1), ‖ρ + j‖ :=
      Finset.prod_pos (fun j _ => norm_pos_iff.mpr (hne j))
    calc (h^k)⁻¹ * (∏ j ∈ range (k+1), ‖ρ + j‖)⁻¹ *
          ‖∑ j ∈ range (k+1), (-1:ℂ)^j * (k.choose j) * (((t - j * h : ℝ)) : ℂ) ^ (ρ + k)‖
        ≤ (h^k)⁻¹ * (∏ j ∈ range (k+1), ‖ρ + j‖)⁻¹ * (2^k * t ^ (ρ.re + k)) := by
          apply mul_le_mul_of_nonneg_left hsum; positivity
      _ = (2/h)^k * t^(ρ.re + k) / ∏ j ∈ range (k+1), ‖ρ + j‖ := by
          rw [div_pow]; field_simp

lemma sm_avg_bound (ρ : ℂ) (hρ : 0 < ρ.re) (h : ℝ) (hh : 0 < h) (G : ℕ → ℝ → ℂ)
    (h0 : ∀ t : ℝ, G 0 t = (t:ℂ)^ρ / ρ)
    (hint : ∀ (k : ℕ) (t : ℝ), ∫ u in (t-h)..t, G k u = h * G (k+1) t) :
    ∀ (k : ℕ) (t : ℝ), k * h ≤ t → ‖G k t‖ ≤ t^ρ.re / ‖ρ‖ := by
  intro k
  induction k with
  | zero =>
    intro t ht
    have ht0 : 0 ≤ t := by simpa using ht
    rw [h0, norm_div, Complex.norm_cpow_eq_rpow_re_of_nonneg ht0 hρ.ne']
  | succ k ih =>
    intro t ht
    push_cast at ht
    have hh0 : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hG : G (k+1) t = (h:ℂ)⁻¹ * ∫ u in (t-h)..t, G k u := by
      rw [hint]; field_simp
    have hb : ‖∫ u in (t-h)..t, G k u‖ ≤ (t^ρ.re / ‖ρ‖) * |t - (t-h)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      have hu1 : k * h ≤ u := by nlinarith [hu.1]
      have hu0 : 0 ≤ u := le_trans (by positivity) hu1
      refine (ih u hu1).trans ?_
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hu0 hu.2 hρ.le) (norm_nonneg _)
    rw [hG, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh.le]
    have e : |t - (t-h)| = h := by rw [sub_sub_cancel, abs_of_pos hh]
    rw [e] at hb
    calc h⁻¹ * ‖∫ u in (t-h)..t, G k u‖ ≤ h⁻¹ * (t^ρ.re / ‖ρ‖ * h) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hh.le)
      _ = t^ρ.re / ‖ρ‖ := by field_simp

lemma sm_prod_ge (ρ : ℂ) (hρ : 0 < ρ.re) (k : ℕ) (hk : 1 ≤ k) :
    ‖ρ * (ρ + 1)‖ ≤ ∏ j ∈ range (k+1), ‖ρ + j‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.prod_range_succ', Finset.prod_range_succ', norm_mul]
  have h1 : (1:ℝ) ≤ ∏ j ∈ range n, ‖ρ + ((j + 1 + 1 : ℕ) : ℂ)‖ := by
    calc (1:ℝ) = ∏ j ∈ range n, (1:ℝ) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun _ _ => zero_le_one)
        intro j _
        refine le_trans ?_ (Complex.re_le_norm _)
        simp only [Complex.add_re, Complex.natCast_re]
        push_cast
        have : (0:ℝ) ≤ j := Nat.cast_nonneg j
        linarith
  have e : ‖ρ + ((0 + 1 : ℕ) : ℂ)‖ = ‖ρ + 1‖ := by simp
  have e0 : ‖ρ + ((0 : ℕ) : ℂ)‖ = ‖ρ‖ := by simp
  rw [e, e0]
  have hn : 0 ≤ ‖ρ + 1‖ * ‖ρ‖ := by positivity
  nlinarith

lemma sm_induct {ι : Type*} (ρ : ι → ℂ) (w : ι → ℝ) (G : ι → ℕ → ℝ → ℂ) (h K : ℝ)
    (U : ℕ → ℝ → ℝ) (lo hi : ℝ) (hlo : 1 ≤ lo)
    (hh : 0 < h) (hw : ∀ i, 0 ≤ w i) (hρ0 : ∀ i, 0 < (ρ i).re) (hρ1 : ∀ i, (ρ i).re < 1)
    (hsum : Summable fun i => w i / ‖ρ i * (ρ i + 1)‖)
    (hGc : ∀ i k, Continuous (G i k))
    (hGint : ∀ i (k : ℕ) (t : ℝ), ∫ u in (t-h)..t, G i k u = h * G i (k+1) t)
    (hGb : ∀ i (k : ℕ) (t : ℝ), k * h ≤ t →
        ‖G i k t‖ ≤ (2/h)^k * t^((ρ i).re + k) / ∏ j ∈ range (k+1), ‖ρ i + j‖)
    (hU : ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, lo + (k + 1) * h ≤ t → t ≤ hi →
        IntervalIntegrable (U k) MeasureTheory.volume (t-h) t ∧
          ∫ u in (t-h)..t, U k u ≤ h * U (k+1) t)
    (hbase : ∀ t, lo + h ≤ t → t ≤ hi → t - h/2 - K - ∑' i, w i * (G i 1 t).re ≤ U 1 t) :
    ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, lo + k * h ≤ t → t ≤ hi →
      t - k * h/2 - K - ∑' i, w i * (G i k t).re ≤ U k t := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro t ht hthi
    simpa using hbase t (by simpa using ht) hthi
  | succ k hk ih =>
    intro t ht hthi
    push_cast at ht ⊢
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hkh : 0 ≤ k * h := by positivity
    have hT : 1 ≤ t := by nlinarith
    have hdom : ∀ i, ∀ u ∈ Set.Icc (t-h) t,
        ‖G i k u‖ ≤ (2/h)^k * t^(k+1) / ‖ρ i * (ρ i + 1)‖ := by
      intro i u hu
      have hu1 : 1 + k * h ≤ u := by linarith [hu.1]
      have hu0 : 0 ≤ u := by linarith
      have hρne : ρ i ≠ 0 := by
        intro h0; have := hρ0 i; rw [h0] at this; simp at this
      have hρ1ne : ρ i + 1 ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith [hρ0 i]
      have hpos : 0 < ‖ρ i * (ρ i + 1)‖ := norm_pos_iff.mpr (mul_ne_zero hρne hρ1ne)
      refine (hGb i k u (by linarith)).trans ?_
      apply div_le_div₀ (by positivity) _ hpos (sm_prod_ge (ρ i) (hρ0 i) k hk)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc u^((ρ i).re + k) ≤ t^((ρ i).re + k) :=
            Real.rpow_le_rpow hu0 hu.2 (by linarith [hρ0 i])
        _ ≤ t^(((k+1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith [hρ1 i])
        _ = t^(k+1) := Real.rpow_natCast t (k+1)
    have hBs : Summable (fun i => (2/h)^k * t^(k+1) * (w i / ‖ρ i * (ρ i + 1)‖)) :=
      hsum.mul_left _
    have hfB : ∀ i, ∀ u ∈ Set.Icc (t-h) t,
        |w i * (G i k u).re| ≤ (2/h)^k * t^(k+1) * (w i / ‖ρ i * (ρ i + 1)‖) := by
      intro i u hu
      rw [abs_mul, abs_of_nonneg (hw i)]
      calc w i * |(G i k u).re| ≤ w i * ‖G i k u‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (hw i)
        _ ≤ w i * ((2/h)^k * t^(k+1) / ‖ρ i * (ρ i + 1)‖) :=
            mul_le_mul_of_nonneg_left (hdom i u hu) (hw i)
        _ = (2/h)^k * t^(k+1) * (w i / ‖ρ i * (ρ i + 1)‖) := by ring
    obtain ⟨hint, hswap⟩ := sm_tsum_integral (fun i u => w i * (G i k u).re) _ (t-h) t
      (by linarith) (fun i => continuous_const.mul (Complex.continuous_re.comp (hGc i k))) hfB hBs
    have hterm : ∀ i, ∫ u in (t-h)..t, w i * (G i k u).re = h * (w i * (G i (k+1) t).re) := by
      intro i
      rw [intervalIntegral.integral_const_mul]
      have e : ∫ u in (t-h)..t, (G i k u).re = (∫ u in (t-h)..t, G i k u).re :=
        Complex.reCLM.intervalIntegral_comp_comm ((hGc i k).intervalIntegrable _ _)
      rw [e, hGint, Complex.re_ofReal_mul]; ring
    have hswap' : ∫ u in (t-h)..t, ∑' i, w i * (G i k u).re
        = h * ∑' i, w i * (G i (k+1) t).re := by
      rw [hswap, ← tsum_mul_left]; exact tsum_congr hterm
    have hpoly : ∫ u in (t-h)..t, (u - k * h/2 - K) = h * (t - h/2) - h * (k * h/2 + K) := by
      have e : ∀ u : ℝ, u - k * h/2 - K = u - (k * h/2 + K) := fun u => by ring
      simp only [e]
      have e1 : ∫ u in (t-h)..t, (u - (k * h/2 + K))
          = (∫ u in (t-h)..t, u) - ∫ _u in (t-h)..t, (k * h/2 + K) :=
        intervalIntegral.integral_sub (f := fun u => u) (g := fun _ => k * h/2 + K)
          (continuous_id.intervalIntegrable _ _) intervalIntegrable_const
      rw [e1, integral_id, intervalIntegral.integral_const]
      simp only [smul_eq_mul]; ring
    obtain ⟨hUi, hUle⟩ := hU k hk t ht hthi
    have hmono : ∫ u in (t-h)..t, ((u - k * h/2 - K) - ∑' i, w i * (G i k u).re)
        ≤ ∫ u in (t-h)..t, U k u := by
      apply intervalIntegral.integral_mono_on (by linarith)
      · exact (((continuous_id.sub continuous_const).sub continuous_const).intervalIntegrable
          _ _).sub hint
      · exact hUi
      · intro u hu
        exact ih u (by linarith [hu.1]) (by linarith [hu.2])
    have e2 : ∫ u in (t-h)..t, ((u - k * h/2 - K) - ∑' i, w i * (G i k u).re)
        = (∫ u in (t-h)..t, (u - k * h/2 - K)) - ∫ u in (t-h)..t, ∑' i, w i * (G i k u).re :=
      intervalIntegral.integral_sub (f := fun u => u - k * h/2 - K)
        (((continuous_id.sub continuous_const).sub continuous_const).intervalIntegrable _ _) hint
    rw [e2, hswap', hpoly] at hmono
    have h3 : h * (t - (k + 1) * h/2 - K - ∑' i, w i * (G i (k+1) t).re) ≤ h * U (k+1) t := by
      linarith
    exact le_of_mul_le_mul_left h3 hh

lemma sm_b_le (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hγ : 14 < |ρ.im|) :
    1 / ‖ρ * (ρ + 1)‖ ≤ 7/4 * ‖(((2:ℝ):ℂ) - 1) / (2 - ρ) - ((2:ℝ):ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))
      + ((2:ℝ):ℂ) / ρ - 1 / (1 + ρ)‖ := by
  have hρ : ρ ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hρ1 : ρ + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hρ1' : 1 + ρ ≠ 0 := by rwa [add_comm]
  have hρ2 : 2 - ρ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hz : ‖((2:ℝ):ℂ) ^ (ρ + 1)‖ = (2:ℝ) ^ (ρ.re + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]; simp
  have hz2 : (2:ℝ) ≤ ‖((2:ℝ):ℂ) ^ (ρ + 1)‖ := by
    rw [hz]
    calc (2:ℝ) = (2:ℝ) ^ (1:ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2:ℝ) ^ (ρ.re + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h14 : 14 < ‖2 - ρ‖ := by
    refine lt_of_lt_of_le hγ ?_
    have := Complex.abs_im_le_norm (2 - ρ)
    simpa using this
  have hc : ‖(6:ℂ) / (2 - ρ)‖ ≤ 3/7 := by
    rw [norm_div]
    have : ‖(6:ℂ)‖ = 6 := by simp
    rw [this, div_le_iff₀ (by linarith)]
    linarith
  have hid : (((2:ℝ):ℂ) - 1) / (2 - ρ) - ((2:ℝ):ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))
      + ((2:ℝ):ℂ) / ρ - 1 / (1 + ρ)
      = -(1 / (ρ * (ρ + 1))) * (1 + ((2:ℝ):ℂ) ^ (ρ + 1) - 6 / (2 - ρ)) := by
    generalize ((2:ℝ):ℂ) ^ (ρ + 1) = z
    push_cast
    field_simp
    ring
  have hlb : 4/7 ≤ ‖1 + ((2:ℝ):ℂ) ^ (ρ + 1) - 6 / (2 - ρ)‖ := by
    have e : ((2:ℝ):ℂ) ^ (ρ + 1) = (1 + ((2:ℝ):ℂ) ^ (ρ + 1) - 6 / (2 - ρ)) - 1 + 6 / (2 - ρ) := by
      ring
    have h3 : ‖((2:ℝ):ℂ) ^ (ρ + 1)‖ ≤ ‖1 + ((2:ℝ):ℂ) ^ (ρ + 1) - 6 / (2 - ρ)‖ + 1 + ‖(6:ℂ) / (2 - ρ)‖ := by
      calc ‖((2:ℝ):ℂ) ^ (ρ + 1)‖
          = ‖(1 + ((2:ℝ):ℂ) ^ (ρ + 1) - 6 / (2 - ρ)) - 1 + 6 / (2 - ρ)‖ := by rw [← e]
        _ ≤ ‖(1 + ((2:ℝ):ℂ) ^ (ρ + 1) - 6 / (2 - ρ)) - 1‖ + ‖(6:ℂ) / (2 - ρ)‖ := norm_add_le _ _
        _ ≤ ‖1 + ((2:ℝ):ℂ) ^ (ρ + 1) - 6 / (2 - ρ)‖ + ‖(1:ℂ)‖ + ‖(6:ℂ) / (2 - ρ)‖ := by
            gcongr; exact norm_sub_le _ _
        _ = _ := by simp
    linarith
  have hn : ‖-(1 / (ρ * (ρ + 1))) * (1 + ((2:ℝ):ℂ) ^ (ρ + 1) - 6 / (2 - ρ))‖
      = 1 / ‖ρ * (ρ + 1)‖ * ‖1 + ((2:ℝ):ℂ) ^ (ρ + 1) - 6 / (2 - ρ)‖ := by
    rw [norm_mul, norm_neg, norm_div, norm_one]
  rw [hid, hn]
  have hpos : 0 < ‖ρ * (ρ + 1)‖ := norm_pos_iff.mpr (mul_ne_zero hρ hρ1)
  have : 1 / ‖ρ * (ρ + 1)‖ * (4/7) ≤ 1 / ‖ρ * (ρ + 1)‖ * ‖1 + ((2:ℝ):ℂ) ^ (ρ + 1) - 6 / (2 - ρ)‖ :=
    mul_le_mul_of_nonneg_left hlb (by positivity)
  nlinarith [this]

lemma sm_comb (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (t h : ℝ) (G1 : ℂ)
    (hG : (h:ℂ) * G1 = ((t:ℂ) ^ (ρ + 1) - ((t - h : ℝ) : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1))) :
    (((t : ℂ) - 1) / (2 - ρ) - (t : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)) + (t : ℂ) / ρ - 1 / (1 + ρ))
      - ((((t - h : ℝ) : ℂ) - 1) / (2 - ρ) - ((t - h : ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))
          + ((t - h : ℝ) : ℂ) / ρ - 1 / (1 + ρ))
      - (h:ℂ) * (((((2:ℝ) : ℂ) - 1) / (2 - ρ) - ((2:ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))
          + ((2:ℝ) : ℂ) / ρ - 1 / (1 + ρ))
        - ((((1:ℝ) : ℂ) - 1) / (2 - ρ) - ((1:ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))
          + ((1:ℝ) : ℂ) / ρ - 1 / (1 + ρ)))
      = -((h:ℂ) * G1) + (h:ℂ) * ((((2:ℝ):ℂ) ^ (ρ + 1) - 1) / (ρ * (ρ + 1))) := by
  have hρ : ρ ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hρ1 : ρ + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hρ1' : 1 + ρ ≠ 0 := by rwa [add_comm]
  have hρ2 : 2 - ρ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have e1 : ((1:ℝ) : ℂ) ^ (ρ + 1) = 1 := by simp
  rw [hG, e1]
  generalize ((2:ℝ):ℂ) ^ (ρ + 1) = z2
  generalize (t:ℂ) ^ (ρ + 1) = zt
  generalize ((t - h : ℝ):ℂ) ^ (ρ + 1) = zs
  push_cast
  field_simp
  ring

lemma sm_re_ef (a : ℝ) (S L : ℂ) (g t : ℝ)
    (h : (a : ℂ) = S + (g:ℂ) + ((t:ℂ)^2/2 - 7/2 * t + 3) - ((t:ℂ) - 1) * L) :
    a = S.re + g + (t^2/2 - 7/2*t + 3) - (t - 1) * L.re := by
  have h' := congrArg Complex.re h
  have e1 : ((t:ℂ)^2/2 - 7/2*t + 3) = ((t^2/2 - 7/2*t + 3 : ℝ):ℂ) := by push_cast; ring
  have e2 : ((t:ℂ) - 1) = ((t - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2] at h'
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at h'
  exact h'

lemma sm_psi1_diff (t h : ℝ) (hh : 0 ≤ h) (hth : 0 ≤ t - h) :
    (∑ n ∈ range (⌊t⌋₊ + 1), ArithmeticFunction.vonMangoldt n * (t - n))
      - (∑ n ∈ range (⌊t - h⌋₊ + 1), ArithmeticFunction.vonMangoldt n * (t - h - n))
      ≤ h * Chebyshev.psi t := by
  have hsub : range (⌊t - h⌋₊ + 1) ⊆ range (⌊t⌋₊ + 1) :=
    range_mono (Nat.succ_le_succ (Nat.floor_le_floor (by linarith)))
  have h1 : ∑ n ∈ range (⌊t⌋₊ + 1), ArithmeticFunction.vonMangoldt n * (t - h - n)
      ≤ ∑ n ∈ range (⌊t - h⌋₊ + 1), ArithmeticFunction.vonMangoldt n * (t - h - n) := by
    rw [← Finset.sum_sdiff hsub]
    have : ∑ n ∈ range (⌊t⌋₊ + 1) \ range (⌊t - h⌋₊ + 1),
        ArithmeticFunction.vonMangoldt n * (t - h - n) ≤ 0 := by
      apply Finset.sum_nonpos
      intro n hn
      simp only [mem_sdiff, mem_range, not_lt] at hn
      have : t - h < n := (Nat.floor_lt hth).mp (Nat.lt_of_succ_le hn.2)
      exact mul_nonpos_of_nonneg_of_nonpos ArithmeticFunction.vonMangoldt_nonneg (by linarith)
    linarith
  have h2 : Chebyshev.psi t = ∑ n ∈ range (⌊t⌋₊ + 1), ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi_eq_sum_Icc]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n; simp
  rw [h2, Finset.mul_sum]
  calc (∑ n ∈ range (⌊t⌋₊ + 1), ArithmeticFunction.vonMangoldt n * (t - n))
      - (∑ n ∈ range (⌊t - h⌋₊ + 1), ArithmeticFunction.vonMangoldt n * (t - h - n))
      ≤ (∑ n ∈ range (⌊t⌋₊ + 1), ArithmeticFunction.vonMangoldt n * (t - n))
      - (∑ n ∈ range (⌊t⌋₊ + 1), ArithmeticFunction.vonMangoldt n * (t - h - n)) := by linarith
    _ = ∑ n ∈ range (⌊t⌋₊ + 1), h * ArithmeticFunction.vonMangoldt n := by
        rw [← sum_sub_distrib]; exact sum_congr rfl (fun n _ => by ring)

lemma sm_ind_int (n s t : ℝ) (hst : s ≤ t) :
    max (t - n) 0 - max (s - n) 0 ≤ ∫ u in s..t, (if n ≤ u then (1:ℝ) else 0) := by
  have hmono : Monotone (fun u : ℝ => if n ≤ u then (1:ℝ) else 0) := by
    intro a b hab
    by_cases ha : n ≤ a
    · simp [ha, ha.trans hab]
    · by_cases hb : n ≤ b <;> simp [ha, hb]
  have hnn : ∀ u : ℝ, (0:ℝ) ≤ (if n ≤ u then (1:ℝ) else 0) := by
    intro u; split_ifs <;> norm_num
  rcases le_or_gt n s with h1 | h1
  · have e : ∫ u in s..t, (if n ≤ u then (1:ℝ) else 0) = ∫ _u in s..t, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hst] at hu
      simp [h1.trans hu.1]
    rw [e, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · rcases le_or_gt n t with h2 | h2
    · have e : ∫ u in n..t, (if n ≤ u then (1:ℝ) else 0) = ∫ _u in n..t, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le h2] at hu
        simp [hu.1]
      have hle : ∫ u in n..t, (if n ≤ u then (1:ℝ) else 0)
          ≤ ∫ u in s..t, (if n ≤ u then (1:ℝ) else 0) :=
        intervalIntegral.integral_mono_interval h1.le h2 le_rfl
          (Filter.Eventually.of_forall hnn) (hmono.intervalIntegrable)
      rw [e, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
      rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      linarith
    · have h0 : 0 ≤ ∫ u in s..t, (if n ≤ u then (1:ℝ) else 0) :=
        intervalIntegral.integral_nonneg hst (fun u _ => hnn u)
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      linarith

/-- The difference of `ψ₁` is at most the integral of `ψ`. -/
lemma sm_psi1_int (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (∑ n ∈ range (⌊t⌋₊ + 1), ArithmeticFunction.vonMangoldt n * (t - n))
      - (∑ n ∈ range (⌊s⌋₊ + 1), ArithmeticFunction.vonMangoldt n * (s - n))
      ≤ ∫ u in s..t, Chebyshev.psi u := by
  have ht : 0 ≤ t := hs.trans hst
  have e1 : ∑ n ∈ range (⌊t⌋₊ + 1), ArithmeticFunction.vonMangoldt n * (t - n)
      = ∑ n ∈ range (⌊t⌋₊ + 1), ArithmeticFunction.vonMangoldt n * max (t - (n:ℝ)) 0 := by
    refine sum_congr rfl (fun n hn => ?_)
    have : (n:ℝ) ≤ t := (Nat.le_floor_iff ht).mp (Nat.lt_succ_iff.mp (mem_range.mp hn))
    rw [max_eq_left (by linarith)]
  have e2 : ∑ n ∈ range (⌊s⌋₊ + 1), ArithmeticFunction.vonMangoldt n * (s - n)
      = ∑ n ∈ range (⌊t⌋₊ + 1), ArithmeticFunction.vonMangoldt n * max (s - (n:ℝ)) 0 := by
    have hsub : range (⌊s⌋₊ + 1) ⊆ range (⌊t⌋₊ + 1) :=
      range_mono (Nat.succ_le_succ (Nat.floor_le_floor hst))
    have e3 : ∑ n ∈ range (⌊s⌋₊ + 1), ArithmeticFunction.vonMangoldt n * (s - n)
        = ∑ n ∈ range (⌊s⌋₊ + 1), ArithmeticFunction.vonMangoldt n * max (s - (n:ℝ)) 0 := by
      refine sum_congr rfl (fun n hn => ?_)
      have : (n:ℝ) ≤ s := (Nat.le_floor_iff hs).mp (Nat.lt_succ_iff.mp (mem_range.mp hn))
      rw [max_eq_left (by linarith)]
    rw [e3]
    refine Finset.sum_subset hsub (fun n _ hn => ?_)
    have : s < n := by
      have h := mt mem_range.mpr hn
      exact (Nat.floor_lt hs).mp (Nat.lt_of_succ_le (not_lt.mp h))
    rw [max_eq_right (by linarith), mul_zero]
  have e4 : ∫ u in s..t, Chebyshev.psi u
      = ∑ n ∈ range (⌊t⌋₊ + 1), ArithmeticFunction.vonMangoldt n *
          ∫ u in s..t, (if (n:ℝ) ≤ u then (1:ℝ) else 0) := by
    have hcongr : ∫ u in s..t, Chebyshev.psi u = ∫ u in s..t, ∑ n ∈ range (⌊t⌋₊ + 1),
        ArithmeticFunction.vonMangoldt n * (if (n:ℝ) ≤ u then (1:ℝ) else 0) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hst] at hu
      have hu0 : 0 ≤ u := hs.trans hu.1
      simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, Chebyshev.psi_eq_sum_Icc]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext n
      simp only [mem_Icc, zero_le, true_and, mem_filter, mem_range]
      constructor
      · intro h
        exact ⟨Nat.lt_succ_of_le (h.trans (Nat.floor_le_floor hu.2)), (Nat.le_floor_iff hu0).mp h⟩
      · intro h
        exact (Nat.le_floor_iff hu0).mpr h.2
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl (fun n _ => ?_)
      rw [intervalIntegral.integral_const_mul]
    · intro n _
      have hmono : Monotone (fun u : ℝ => if (n:ℝ) ≤ u then (1:ℝ) else 0) := by
        intro a b hab
        by_cases ha : (n:ℝ) ≤ a
        · simp [ha, ha.trans hab]
        · by_cases hb : (n:ℝ) ≤ b <;> simp [ha, hb]
      exact (hmono.intervalIntegrable).const_mul _
  rw [e1, e2, e4, ← sum_sub_distrib]
  refine sum_le_sum (fun n _ => ?_)
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (sm_ind_int n s t hst) ArithmeticFunction.vonMangoldt_nonneg

lemma sm_quad (A b C t h : ℝ) :
    ∫ u in (t-h)..t, (A * (u - b)^2 + C) = h * (A * ((t - h/2 - b)^2 + h^2/12) + C) := by
  have e := intervalIntegral.integral_comp_sub_right (fun v : ℝ => A * v^2 + C) b
    (a := t - h) (b := t)
  rw [e]
  have e1 : ∫ v in (t - h - b)..(t - b), (A * v^2 + C)
      = (∫ v in (t - h - b)..(t - b), A * v^2) + ∫ _v in (t - h - b)..(t - b), C :=
    intervalIntegral.integral_add (f := fun v => A * v^2) (g := fun _ => C)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _) intervalIntegrable_const
  rw [e1, intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const,
    smul_eq_mul]
  push_cast
  ring

/-- The upper functions of the two-sided smoothing: a quadratic averaged over a step. -/
lemma sm_U_step (P c e x₀ a h : ℝ) (k : ℕ) (t : ℝ) :
    IntervalIntegrable
      (fun u : ℝ => P + c * ((u - k * h/2 - x₀ + a)^2 + k * h^2/12) / (4 * a) + e)
      MeasureTheory.volume (t - h) t ∧
    ∫ u in (t-h)..t, (P + c * ((u - k * h/2 - x₀ + a)^2 + k * h^2/12) / (4 * a) + e)
      = h * (P + c * ((t - (k + 1 : ℕ) * h/2 - x₀ + a)^2 + (k + 1 : ℕ) * h^2/12) / (4 * a) + e) := by
  refine ⟨Continuous.intervalIntegrable (by fun_prop) _ _, ?_⟩
  have e1 : ∀ u : ℝ, P + c * ((u - k * h/2 - x₀ + a)^2 + k * h^2/12) / (4 * a) + e
      = c / (4 * a) * (u - (k * h/2 + x₀ - a))^2 + (P + c / (4 * a) * (k * h^2/12) + e) := by
    intro u; ring
  simp only [e1]
  rw [sm_quad]
  push_cast
  ring

lemma sm_hasSum_congr {ι : Type*} {f g : ι → ℂ} {a : ℂ} (h : HasSum f a)
    (hfg : ∀ i, f i = g i) : HasSum g a := by
  rwa [← funext hfg]

lemma sm_sum_b {ι : Type*} (ρ : ι → ℂ) (w : ι → ℕ)
    (hρ0 : ∀ i, 0 < (ρ i).re) (hρ1 : ∀ i, (ρ i).re < 1) (hlow : ∀ i, 14 < |(ρ i).im|)
    (hs2 : Summable (fun i => (w i : ℂ) *
        ((((2:ℝ) : ℂ) - 1) / (2 - ρ i) - ((2:ℝ) : ℂ) ^ (ρ i + 1) / (ρ i * (ρ i + 1))
          + ((2:ℝ) : ℂ) / ρ i - 1 / (1 + ρ i)))) :
    Summable (fun i => (w i : ℝ) / ‖ρ i * (ρ i + 1)‖) := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hs2.norm.mul_left (7/4))
  have h := sm_b_le (ρ i) (hρ0 i) (hρ1 i) (hlow i)
  calc (w i : ℝ) / ‖ρ i * (ρ i + 1)‖ = (w i : ℝ) * (1 / ‖ρ i * (ρ i + 1)‖) := by ring
    _ ≤ (w i : ℝ) * (7/4 * ‖(((2:ℝ):ℂ) - 1) / (2 - ρ i)
          - ((2:ℝ):ℂ) ^ (ρ i + 1) / (ρ i * (ρ i + 1)) + ((2:ℝ):ℂ) / ρ i - 1 / (1 + ρ i)‖) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by rw [norm_mul (w i : ℂ), Complex.norm_natCast]; ring

lemma sm_base {ι : Type*} (ρ : ι → ℂ) (w : ι → ℕ) (L : ℂ) (ψ₁ ψ : ℝ → ℝ) (G1 : ι → ℝ → ℂ)
    (h : ℝ) (hh : 0 < h)
    (hρ0 : ∀ i, 0 < (ρ i).re) (hρ1 : ∀ i, (ρ i).re < 1)
    (hEF : ∀ t : ℝ, 1 ≤ t →
      Summable (fun i => (w i : ℂ) *
        (((t : ℂ) - 1) / (2 - ρ i) - (t : ℂ) ^ (ρ i + 1) / (ρ i * (ρ i + 1))
          + (t : ℂ) / ρ i - 1 / (1 + ρ i))) ∧
      ∃ g : ℝ, t - 3/2 ≤ g ∧ g ≤ t ∧
        ((ψ₁ t : ℝ) : ℂ) = (∑' i, (w i : ℂ) *
          (((t : ℂ) - 1) / (2 - ρ i) - (t : ℂ) ^ (ρ i + 1) / (ρ i * (ρ i + 1))
            + (t : ℂ) / ρ i - 1 / (1 + ρ i)))
          + (g : ℂ) + ((t : ℂ) ^ 2 / 2 - 7 / 2 * t + 3) - ((t : ℂ) - 1) * L)
    (hψ1 : ∀ t : ℝ, 0 ≤ t - h → ψ₁ t - ψ₁ (t - h) ≤ h * ψ t)
    (h1 : ψ₁ 1 = 0) (h2 : ψ₁ 2 = 0)
    (hsb : Summable (fun i => (w i : ℝ) / ‖ρ i * (ρ i + 1)‖))
    (hG1 : ∀ i (t : ℝ), (h:ℂ) * G1 i t
      = ((t:ℂ) ^ (ρ i + 1) - ((t - h : ℝ) : ℂ) ^ (ρ i + 1)) / (ρ i * (ρ i + 1)))
    (t : ℝ) (ht : 1 + h ≤ t) :
    Summable (fun i => (w i : ℝ) * (G1 i t).re) ∧
    t - h/2 - (3 + 5 * ∑' i, (w i : ℝ) / ‖ρ i * (ρ i + 1)‖ + 3/(2*h))
      - ∑' i, (w i : ℝ) * (G1 i t).re ≤ ψ t := by
  have hpos : ∀ i, 0 < ‖ρ i * (ρ i + 1)‖ := by
    intro i
    have hρ : ρ i ≠ 0 := by intro h0; have := hρ0 i; rw [h0] at this; simp at this
    have hρ1' : ρ i + 1 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith [hρ0 i]
    exact norm_pos_iff.mpr (mul_ne_zero hρ hρ1')
  have hre0 : ∀ i, (ρ i + 1).re ≠ 0 := by
    intro i; simp; linarith [hρ0 i]
  have ht1 : 1 ≤ t := by linarith
  have hs1' : 1 ≤ t - h := by linarith
  -- summability of the two real families
  have hG1n : ∀ i, ‖G1 i t‖ ≤ 2 * t^2 / h * (1 / ‖ρ i * (ρ i + 1)‖) := by
    intro i
    have e : G1 i t = (h:ℂ)⁻¹ * (((t:ℂ) ^ (ρ i + 1) - ((t - h : ℝ) : ℂ) ^ (ρ i + 1))
        / (ρ i * (ρ i + 1))) := by
      rw [← hG1 i t]; have : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      field_simp
    have hb : ∀ s : ℝ, 0 ≤ s → s ≤ t → ‖(s:ℂ) ^ (ρ i + 1)‖ ≤ t^2 := by
      intro s hs0 hst
      rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hs0 (hre0 i)]
      have e2 : (ρ i + 1).re = (ρ i).re + 1 := by simp
      rw [e2]
      calc s ^ ((ρ i).re + 1) ≤ t ^ ((ρ i).re + 1) :=
            Real.rpow_le_rpow hs0 hst (by linarith [hρ0 i])
        _ ≤ t ^ ((2:ℕ):ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht1 (by push_cast; linarith [hρ1 i])
        _ = t^2 := Real.rpow_natCast t 2
    have hnum : ‖(t:ℂ) ^ (ρ i + 1) - ((t - h : ℝ) : ℂ) ^ (ρ i + 1)‖ ≤ 2 * t^2 := by
      refine (norm_sub_le _ _).trans ?_
      have := hb t (by linarith) le_rfl
      have := hb (t - h) (by linarith) (by linarith)
      linarith
    rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh.le, norm_div]
    calc h⁻¹ * (‖(t:ℂ) ^ (ρ i + 1) - ((t - h : ℝ) : ℂ) ^ (ρ i + 1)‖ / ‖ρ i * (ρ i + 1)‖)
        ≤ h⁻¹ * (2 * t^2 / ‖ρ i * (ρ i + 1)‖) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
          exact div_le_div_of_nonneg_right hnum (hpos i).le
      _ = 2 * t^2 / h * (1 / ‖ρ i * (ρ i + 1)‖) := by ring
  have hsG : Summable (fun i => (w i : ℝ) * (G1 i t).re) := by
    refine Summable.of_norm_bounded (hsb.mul_left (2 * t^2 / h)) (fun i => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (w i : ℝ) * |(G1 i t).re| ≤ (w i : ℝ) * ‖G1 i t‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
      _ ≤ (w i : ℝ) * (2 * t^2 / h * (1 / ‖ρ i * (ρ i + 1)‖)) :=
          mul_le_mul_of_nonneg_left (hG1n i) (Nat.cast_nonneg _)
      _ = 2 * t^2 / h * ((w i : ℝ) / ‖ρ i * (ρ i + 1)‖) := by ring
  have hcn : ∀ i, ‖(((2:ℝ):ℂ) ^ (ρ i + 1) - 1) / (ρ i * (ρ i + 1))‖
      ≤ 5 * (1 / ‖ρ i * (ρ i + 1)‖) := by
    intro i
    rw [norm_div]
    have hz : ‖((2:ℝ):ℂ) ^ (ρ i + 1)‖ ≤ 4 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      have e2 : (ρ i + 1).re = (ρ i).re + 1 := by simp
      rw [e2]
      calc (2:ℝ) ^ ((ρ i).re + 1) ≤ (2:ℝ) ^ ((2:ℕ):ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith [hρ1 i])
        _ = 4 := by rw [Real.rpow_natCast]; norm_num
    have hnum : ‖((2:ℝ):ℂ) ^ (ρ i + 1) - 1‖ ≤ 5 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]; linarith
    calc ‖((2:ℝ):ℂ) ^ (ρ i + 1) - 1‖ / ‖ρ i * (ρ i + 1)‖ ≤ 5 / ‖ρ i * (ρ i + 1)‖ :=
          div_le_div_of_nonneg_right hnum (hpos i).le
      _ = 5 * (1 / ‖ρ i * (ρ i + 1)‖) := by ring
  have hcabs : ∀ i, |(w i : ℝ) * ((((2:ℝ):ℂ) ^ (ρ i + 1) - 1) / (ρ i * (ρ i + 1))).re|
      ≤ 5 * ((w i : ℝ) / ‖ρ i * (ρ i + 1)‖) := by
    intro i
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (w i : ℝ) * |((((2:ℝ):ℂ) ^ (ρ i + 1) - 1) / (ρ i * (ρ i + 1))).re|
        ≤ (w i : ℝ) * ‖(((2:ℝ):ℂ) ^ (ρ i + 1) - 1) / (ρ i * (ρ i + 1))‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
      _ ≤ (w i : ℝ) * (5 * (1 / ‖ρ i * (ρ i + 1)‖)) :=
          mul_le_mul_of_nonneg_left (hcn i) (Nat.cast_nonneg _)
      _ = 5 * ((w i : ℝ) / ‖ρ i * (ρ i + 1)‖) := by ring
  have hsc : Summable (fun i => (w i : ℝ) *
      ((((2:ℝ):ℂ) ^ (ρ i + 1) - 1) / (ρ i * (ρ i + 1))).re) :=
    Summable.of_norm_bounded (hsb.mul_left 5) (fun i => by rw [Real.norm_eq_abs]; exact hcabs i)
  have hclow : -(5 * ∑' i, (w i : ℝ) / ‖ρ i * (ρ i + 1)‖)
      ≤ ∑' i, (w i : ℝ) * ((((2:ℝ):ℂ) ^ (ρ i + 1) - 1) / (ρ i * (ρ i + 1))).re := by
    rw [← tsum_mul_left, ← tsum_neg]
    exact (hsb.mul_left 5).neg.tsum_le_tsum (fun i => (abs_le.mp (hcabs i)).1) hsc
  refine ⟨hsG, ?_⟩
  obtain ⟨hst, gt, hgt1, hgt2, het⟩ := hEF t ht1
  obtain ⟨hss, gs, hgs1, hgs2, hes⟩ := hEF (t - h) hs1'
  obtain ⟨hs2, g2, hg21, hg22, he2⟩ := hEF 2 (by norm_num)
  obtain ⟨hs1, g1, hg11, hg12, he1⟩ := hEF 1 le_rfl
  have rt := sm_re_ef _ _ _ _ _ het
  have rs := sm_re_ef _ _ _ _ _ hes
  have r2 := sm_re_ef _ _ _ _ _ he2
  have r1 := sm_re_ef _ _ _ _ _ he1
  rw [h2] at r2
  rw [h1] at r1
  have hD := (hst.hasSum.sub hss.hasSum).sub ((hs2.hasSum.sub hs1.hasSum).mul_left (h:ℂ))
  have hD' := sm_hasSum_congr (g := fun i => (w i : ℂ) * (-((h:ℂ) * G1 i t)
      + (h:ℂ) * ((((2:ℝ):ℂ) ^ (ρ i + 1) - 1) / (ρ i * (ρ i + 1))))) hD (fun i => by
    rw [← sm_comb (ρ i) (hρ0 i) (hρ1 i) t h (G1 i t) (hG1 i t)]
    ring)
  have hR := Complex.reCLM.hasSum hD'
  simp only [Complex.reCLM_apply] at hR
  have hre : ∀ i, ((w i : ℂ) * (-((h:ℂ) * G1 i t)
      + (h:ℂ) * ((((2:ℝ):ℂ) ^ (ρ i + 1) - 1) / (ρ i * (ρ i + 1))))).re
      = -h * ((w i : ℝ) * (G1 i t).re)
        + h * ((w i : ℝ) * ((((2:ℝ):ℂ) ^ (ρ i + 1) - 1) / (ρ i * (ρ i + 1))).re) := by
    intro i
    have e : (w i : ℂ) = (((w i : ℝ)) : ℂ) := (Complex.ofReal_natCast _).symm
    rw [e, Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    ring
  simp only [hre] at hR
  have hsplit := (hsG.hasSum.mul_left (-h)).add (hsc.hasSum.mul_left h)
  have hDre := hR.unique hsplit
  simp only [Complex.sub_re, Complex.re_ofReal_mul] at hDre
  have key := hψ1 t (by linarith)
  have e3 : h * (3 / (2 * h)) = 3/2 := by field_simp
  have r2h : h * ((∑' i, (w i : ℂ) *
        ((((2:ℝ) : ℂ) - 1) / (2 - ρ i) - ((2:ℝ) : ℂ) ^ (ρ i + 1) / (ρ i * (ρ i + 1))
          + ((2:ℝ) : ℂ) / ρ i - 1 / (1 + ρ i))).re + g2 + ((2:ℝ)^2/2 - 7/2*2 + 3)
        - (2 - 1) * L.re) = 0 := by rw [← r2]; ring
  have r1h : h * ((∑' i, (w i : ℂ) *
        ((((1:ℝ) : ℂ) - 1) / (2 - ρ i) - ((1:ℝ) : ℂ) ^ (ρ i + 1) / (ρ i * (ρ i + 1))
          + ((1:ℝ) : ℂ) / ρ i - 1 / (1 + ρ i))).re + g1 + ((1:ℝ)^2/2 - 7/2*1 + 3)
        - (1 - 1) * L.re) = 0 := by rw [← r1]; ring
  have hm1 : h * (1 - 3/2) ≤ h * g1 := mul_le_mul_of_nonneg_left hg11 hh.le
  have hm2 : h * g2 ≤ h * 2 := mul_le_mul_of_nonneg_left hg22 hh.le
  have hm3 := mul_le_mul_of_nonneg_left hclow hh.le
  have hfin : h * (t - h/2 - (3 + 5 * ∑' i, (w i : ℝ) / ‖ρ i * (ρ i + 1)‖ + 3/(2*h))
      - ∑' i, (w i : ℝ) * (G1 i t).re) ≤ h * ψ t := by
    have e4 : h * (t - h/2 - (3 + 5 * ∑' i, (w i : ℝ) / ‖ρ i * (ρ i + 1)‖ + 3/(2*h))
      - ∑' i, (w i : ℝ) * (G1 i t).re)
      = h * t - h * h / 2 - 3 * h - 5 * (h * ∑' i, (w i : ℝ) / ‖ρ i * (ρ i + 1)‖)
        - h * (3 / (2*h)) - h * ∑' i, (w i : ℝ) * (G1 i t).re := by ring
    rw [e4, e3]
    nlinarith [key, rt, rs, r2h, r1h, hm1, hm2, hm3, hDre, hgt1, hgs2]
  exact le_of_mul_le_mul_left hfin hh

lemma sm_core_gen {ι : Type*} (ρ : ι → ℂ) (w : ι → ℕ) (L : ℂ) (ψ₁ : ℝ → ℝ) (U : ℕ → ℝ → ℝ)
    (hρ0 : ∀ i, 0 < (ρ i).re) (hρ1 : ∀ i, (ρ i).re < 1) (hlow : ∀ i, 14 < |(ρ i).im|)
    (hEF : ∀ t : ℝ, 1 ≤ t →
      Summable (fun i => (w i : ℂ) *
        (((t : ℂ) - 1) / (2 - ρ i) - (t : ℂ) ^ (ρ i + 1) / (ρ i * (ρ i + 1))
          + (t : ℂ) / ρ i - 1 / (1 + ρ i))) ∧
      ∃ g : ℝ, t - 3/2 ≤ g ∧ g ≤ t ∧
        ((ψ₁ t : ℝ) : ℂ) = (∑' i, (w i : ℂ) *
          (((t : ℂ) - 1) / (2 - ρ i) - (t : ℂ) ^ (ρ i + 1) / (ρ i * (ρ i + 1))
            + (t : ℂ) / ρ i - 1 / (1 + ρ i)))
          + (g : ℂ) + ((t : ℂ) ^ 2 / 2 - 7 / 2 * t + 3) - ((t : ℂ) - 1) * L)
    (h1 : ψ₁ 1 = 0) (h2 : ψ₁ 2 = 0)
    (m : ℕ) (hm : 1 ≤ m) (x δ : ℝ) (hx : 2 ≤ x) (hδ : 0 < δ) (hmδ : m * δ ≤ 1/2)
    (hU1 : ∀ t : ℝ, x - m * (δ * x) + δ * x ≤ t → t ≤ x →
      ψ₁ t - ψ₁ (t - δ * x) ≤ δ * x * U 1 t)
    (hU : ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, x - m * (δ * x) + (k + 1) * (δ * x) ≤ t → t ≤ x →
        IntervalIntegrable (U k) MeasureTheory.volume (t - δ * x) t ∧
          ∫ u in (t - δ * x)..t, U k u ≤ δ * x * U (k+1) t) :
    Summable (fun i => (w i : ℝ) / (ρ i).im ^ 2) ∧
    Summable (fun i => (w i : ℝ) * x ^ ((ρ i).re - 1) *
        min (1 / |(ρ i).im|) ((2/δ)^m / |(ρ i).im|^(m+1))) ∧
    x * (1 - m * δ / 2)
      - x * ∑' i, (w i : ℝ) * x ^ ((ρ i).re - 1) *
          min (1 / |(ρ i).im|) ((2/δ)^m / |(ρ i).im|^(m+1))
      - (3 + 5 * ∑' i, (w i : ℝ) / (ρ i).im ^ 2 + 3 / (2 * δ * x)) ≤ U m x := by
  have hx0 : 0 < x := by linarith
  have hh : 0 < δ * x := mul_pos hδ hx0
  have hw0 : ∀ i, (0:ℝ) ≤ w i := fun i => Nat.cast_nonneg _
  have hγ1 : ∀ i, 1 ≤ |(ρ i).im| := fun i => by linarith [hlow i]
  have hγ0 : ∀ i, 0 < |(ρ i).im| := fun i => by linarith [hlow i]
  have hρne : ∀ i, ρ i ≠ 0 := by
    intro i h0; have := hρ0 i; rw [h0] at this; simp at this
  have hρ1ne : ∀ i, ρ i + 1 ≠ 0 := by
    intro i h0; have := congrArg Complex.re h0; simp at this; linarith [hρ0 i]
  have hpos : ∀ i, 0 < ‖ρ i * (ρ i + 1)‖ := fun i =>
    norm_pos_iff.mpr (mul_ne_zero (hρne i) (hρ1ne i))
  have hnρ : ∀ i, |(ρ i).im| ≤ ‖ρ i‖ := fun i => Complex.abs_im_le_norm _
  have hnρj : ∀ i (j : ℕ), |(ρ i).im| ≤ ‖ρ i + j‖ := by
    intro i j
    have := Complex.abs_im_le_norm (ρ i + j)
    simpa using this
  -- comparison of ‖ρ(ρ+1)‖ with γ²
  have hlo : ∀ i, (ρ i).im ^ 2 ≤ ‖ρ i * (ρ i + 1)‖ := by
    intro i
    rw [norm_mul, ← sq_abs]
    have h1' := hnρ i
    have h2' : |(ρ i).im| ≤ ‖ρ i + 1‖ := by simpa using hnρj i 1
    nlinarith [hγ0 i]
  have hup : ∀ i, ‖ρ i * (ρ i + 1)‖ ≤ 2 * (ρ i).im ^ 2 := by
    intro i
    rw [norm_mul, ← sq_abs]
    have h1' : ‖ρ i‖ ≤ 1 + |(ρ i).im| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_pos (hρ0 i)]; linarith [hρ1 i]
    have h2' : ‖ρ i + 1‖ ≤ 2 + |(ρ i).im| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e : (ρ i + 1).re = (ρ i).re + 1 := by simp
      have e' : (ρ i + 1).im = (ρ i).im := by simp
      rw [e, e', abs_of_pos (by linarith [hρ0 i])]; linarith [hρ1 i]
    have h3 := hlow i
    have h4 : ‖ρ i‖ * ‖ρ i + 1‖ ≤ (1 + |(ρ i).im|) * (2 + |(ρ i).im|) :=
      mul_le_mul h1' h2' (norm_nonneg _) (by linarith)
    nlinarith
  have hγsq : ∀ i, 0 < (ρ i).im ^ 2 := fun i => by
    rw [← sq_abs]; exact pow_pos (hγ0 i) 2
  obtain ⟨hs2, -⟩ := hEF 2 (by norm_num)
  have hsb := sm_sum_b ρ w hρ0 hρ1 hlow hs2
  have hsγ : Summable (fun i => (w i : ℝ) / (ρ i).im ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => div_nonneg (hw0 i) (hγsq i).le) (fun i => ?_)
      (hsb.mul_left 2)
    rw [div_le_iff₀ (hγsq i)]
    calc (w i : ℝ) = (w i : ℝ) / ‖ρ i * (ρ i + 1)‖ * ‖ρ i * (ρ i + 1)‖ :=
          (div_mul_cancel₀ _ (hpos i).ne').symm
      _ ≤ (w i : ℝ) / ‖ρ i * (ρ i + 1)‖ * (2 * (ρ i).im ^ 2) :=
          mul_le_mul_of_nonneg_left (hup i) (div_nonneg (hw0 i) (hpos i).le)
      _ = 2 * ((w i : ℝ) / ‖ρ i * (ρ i + 1)‖) * (ρ i).im ^ 2 := by ring
  have hWle : ∑' i, (w i : ℝ) / ‖ρ i * (ρ i + 1)‖ ≤ ∑' i, (w i : ℝ) / (ρ i).im ^ 2 :=
    hsb.tsum_le_tsum (fun i => div_le_div_of_nonneg_left (hw0 i) (hγsq i) (hlo i)) hsγ
  -- the towers
  choose G hG0 hGc hGint hGb using fun i => sm_tower (ρ i) (hρ0 i) (δ * x) hh
  have hG1 : ∀ i (t : ℝ), ((δ * x : ℝ) : ℂ) * G i 1 t
      = ((t:ℂ) ^ (ρ i + 1) - ((t - δ * x : ℝ) : ℂ) ^ (ρ i + 1)) / (ρ i * (ρ i + 1)) := by
    intro i t
    have e := hGint i 0 t
    simp only [hG0, zero_add] at e
    rw [← e, intervalIntegral.integral_div, integral_cpow (Or.inl (by linarith [hρ0 i])),
      div_div, mul_comm (ρ i + 1)]
  have hmh : (m:ℝ) * (δ * x) ≤ x / 2 := by nlinarith
  have hlo : 1 ≤ x - m * (δ * x) := by linarith
  have hbase : ∀ t, x - m * (δ * x) + δ * x ≤ t → t ≤ x →
      t - δ * x / 2 - (3 + 5 * ∑' i, (w i : ℝ) / (ρ i).im ^ 2 + 3 / (2 * (δ * x)))
        - ∑' i, (w i : ℝ) * (G i 1 t).re ≤ U 1 t := by
    intro t ht hthi
    have h3 := (sm_base ρ w L ψ₁ (fun t => (ψ₁ t - ψ₁ (t - δ * x)) / (δ * x)) (fun i => G i 1)
      (δ * x) hh hρ0 hρ1 hEF
      (fun t _ => le_of_eq (mul_div_cancel₀ _ hh.ne').symm) h1 h2 hsb hG1 t (by linarith)).2
    have h4 : (ψ₁ t - ψ₁ (t - δ * x)) / (δ * x) ≤ U 1 t := by
      rw [div_le_iff₀ hh]
      linarith [hU1 t ht hthi]
    linarith
  have hind := sm_induct ρ (fun i => (w i : ℝ)) G (δ * x)
    (3 + 5 * ∑' i, (w i : ℝ) / (ρ i).im ^ 2 + 3 / (2 * (δ * x))) U (x - m * (δ * x)) x hlo
    hh hw0 hρ0 hρ1 hsb hGc hGint hGb hU hbase m hm x (by linarith) le_rfl
  -- weights
  have hxβ : ∀ i, 0 < x ^ (ρ i).re := fun i => Real.rpow_pos_of_pos hx0 _
  have hwt : ∀ i, ‖G i m x‖ ≤ x ^ (ρ i).re *
      min (1 / |(ρ i).im|) ((2/δ)^m / |(ρ i).im|^(m+1)) := by
    intro i
    rw [mul_min_of_nonneg _ _ (hxβ i).le]
    refine le_min ?_ ?_
    · refine (sm_avg_bound (ρ i) (hρ0 i) (δ * x) hh (G i) (hG0 i) (hGint i) m x
        (by linarith)).trans ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (hxβ i).le (hγ0 i) (hnρ i)
    · refine (hGb i m x (by linarith)).trans ?_
      have hprod : |(ρ i).im| ^ (m+1) ≤ ∏ j ∈ range (m+1), ‖ρ i + j‖ := by
        calc |(ρ i).im| ^ (m+1) = ∏ _j ∈ range (m+1), |(ρ i).im| := by simp
          _ ≤ _ := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hnρj i j)
      have hnum : (2 / (δ * x)) ^ m * x ^ ((ρ i).re + m) = x ^ (ρ i).re * (2/δ)^m := by
        rw [Real.rpow_add hx0, Real.rpow_natCast, div_pow, div_pow, mul_pow]
        field_simp
      rw [hnum, ← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (hγ0 i) _) hprod
  have hmin0 : ∀ i, 0 ≤ min (1 / |(ρ i).im|) ((2/δ)^m / |(ρ i).im|^(m+1)) := fun i =>
    le_min (by positivity) (by positivity)
  have hsT : Summable (fun i => (w i : ℝ) * x ^ ((ρ i).re - 1) *
        min (1 / |(ρ i).im|) ((2/δ)^m / |(ρ i).im|^(m+1))) := by
    refine Summable.of_nonneg_of_le
      (fun i => mul_nonneg (mul_nonneg (hw0 i) (Real.rpow_nonneg hx0.le _)) (hmin0 i))
      (fun i => ?_) (hsγ.mul_left ((2/δ)^m))
    have hx1 : x ^ ((ρ i).re - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hρ1 i])
    have hb : (2/δ)^m / |(ρ i).im|^(m+1) ≤ (2/δ)^m / (ρ i).im ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (hγsq i)
      rw [← sq_abs]
      exact pow_le_pow_right₀ (hγ1 i) (by omega)
    calc (w i : ℝ) * x ^ ((ρ i).re - 1) * min (1 / |(ρ i).im|) ((2/δ)^m / |(ρ i).im|^(m+1))
        ≤ (w i : ℝ) * 1 * ((2/δ)^m / (ρ i).im ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx1 (hw0 i)) ((min_le_right _ _).trans hb)
            (hmin0 i) (by simp)
      _ = (2/δ)^m * ((w i : ℝ) / (ρ i).im ^ 2) := by ring
  have hterm : ∀ i, |(w i : ℝ) * (G i m x).re| ≤ x * ((w i : ℝ) * x ^ ((ρ i).re - 1) *
        min (1 / |(ρ i).im|) ((2/δ)^m / |(ρ i).im|^(m+1))) := by
    intro i
    rw [abs_mul, abs_of_nonneg (hw0 i)]
    have e : x ^ (ρ i).re = x * x ^ ((ρ i).re - 1) := by
      rw [Real.rpow_sub_one hx0.ne']; field_simp
    calc (w i : ℝ) * |(G i m x).re| ≤ (w i : ℝ) * ‖G i m x‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (hw0 i)
      _ ≤ (w i : ℝ) * (x ^ (ρ i).re * min (1 / |(ρ i).im|) ((2/δ)^m / |(ρ i).im|^(m+1))) :=
          mul_le_mul_of_nonneg_left (hwt i) (hw0 i)
      _ = _ := by rw [e]; ring
  have hsGm : Summable (fun i => (w i : ℝ) * (G i m x).re) :=
    Summable.of_norm_bounded (hsT.mul_left x) (fun i => by rw [Real.norm_eq_abs]; exact hterm i)
  have hle : ∑' i, (w i : ℝ) * (G i m x).re ≤ x * ∑' i, (w i : ℝ) * x ^ ((ρ i).re - 1) *
        min (1 / |(ρ i).im|) ((2/δ)^m / |(ρ i).im|^(m+1)) := by
    rw [← tsum_mul_left]
    exact hsGm.tsum_le_tsum (fun i => (le_abs_self _).trans (hterm i)) (hsT.mul_left x)
  refine ⟨hsγ, hsT, ?_⟩
  have e1 : x * (1 - m * δ / 2) = x - m * (δ * x) / 2 := by ring
  have e2 : 3 / (2 * δ * x) = 3 / (2 * (δ * x)) := by rw [mul_assoc]
  rw [e1, e2]
  linarith

lemma sm_core {ι : Type*} (ρ : ι → ℂ) (w : ι → ℕ) (L : ℂ) (ψ₁ ψ : ℝ → ℝ)
    (hρ0 : ∀ i, 0 < (ρ i).re) (hρ1 : ∀ i, (ρ i).re < 1) (hlow : ∀ i, 14 < |(ρ i).im|)
    (hEF : ∀ t : ℝ, 1 ≤ t →
      Summable (fun i => (w i : ℂ) *
        (((t : ℂ) - 1) / (2 - ρ i) - (t : ℂ) ^ (ρ i + 1) / (ρ i * (ρ i + 1))
          + (t : ℂ) / ρ i - 1 / (1 + ρ i))) ∧
      ∃ g : ℝ, t - 3/2 ≤ g ∧ g ≤ t ∧
        ((ψ₁ t : ℝ) : ℂ) = (∑' i, (w i : ℂ) *
          (((t : ℂ) - 1) / (2 - ρ i) - (t : ℂ) ^ (ρ i + 1) / (ρ i * (ρ i + 1))
            + (t : ℂ) / ρ i - 1 / (1 + ρ i)))
          + (g : ℂ) + ((t : ℂ) ^ 2 / 2 - 7 / 2 * t + 3) - ((t : ℂ) - 1) * L)
    (hψ1 : ∀ t h : ℝ, 0 ≤ h → 0 ≤ t - h → ψ₁ t - ψ₁ (t - h) ≤ h * ψ t)
    (hψ : Monotone ψ) (h1 : ψ₁ 1 = 0) (h2 : ψ₁ 2 = 0)
    (m : ℕ) (hm : 1 ≤ m) (x δ : ℝ) (hx : 2 ≤ x) (hδ : 0 < δ) (hmδ : m * δ ≤ 1/2) :
    Summable (fun i => (w i : ℝ) / (ρ i).im ^ 2) ∧
    Summable (fun i => (w i : ℝ) * x ^ ((ρ i).re - 1) *
        min (1 / |(ρ i).im|) ((2/δ)^m / |(ρ i).im|^(m+1))) ∧
    x * (1 - m * δ / 2)
      - x * ∑' i, (w i : ℝ) * x ^ ((ρ i).re - 1) *
          min (1 / |(ρ i).im|) ((2/δ)^m / |(ρ i).im|^(m+1))
      - (3 + 5 * ∑' i, (w i : ℝ) / (ρ i).im ^ 2 + 3 / (2 * δ * x)) ≤ ψ x := by
  have hx0 : 0 < x := by linarith
  have hh : 0 < δ * x := mul_pos hδ hx0
  have hmh : (m:ℝ) * (δ * x) ≤ x / 2 := by nlinarith
  refine sm_core_gen ρ w L ψ₁ (fun _ => ψ) hρ0 hρ1 hlow hEF h1 h2 m hm x δ hx hδ hmδ ?_ ?_
  · intro t ht _
    exact hψ1 t (δ * x) hh.le (by linarith)
  · intro k _ t _ _
    refine ⟨hψ.intervalIntegrable, ?_⟩
    have h3 : ∫ u in (t - δ * x)..t, ψ u ≤ ∫ _u in (t - δ * x)..t, ψ t :=
      intervalIntegral.integral_mono_on (by linarith) hψ.intervalIntegrable
        intervalIntegrable_const (fun u hu => hψ hu.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h3
    exact h3

/-- The smoothed explicit formula as a lower bound for psi: from EF and the absence of zeros up to
height 14, with m-fold averaging over steps of relative length delta. -/
lemma psi_smoothing (ef : H1)
    (hlow : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 14 < |ρ.im|)
    (m : ℕ) (hm : 1 ≤ m) (x δ : ℝ) (hx : 2 ≤ x) (hδ : 0 < δ) (hmδ : m * δ ≤ 1/2) :
    Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2) ∧
    Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * x ^ ((ρ : ℂ).re - 1) *
          min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1))) ∧
    x * (1 - m * δ / 2)
      - x * ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * x ^ ((ρ : ℂ).re - 1) *
            min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1))
      - (3 + 5 * ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2 + 3 / (2 * δ * x))
      ≤ Chebyshev.psi x :=
  sm_core (ι := {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}) (fun ρ => (ρ : ℂ))
    (fun ρ => analyticOrderNatAt riemannZeta (ρ : ℂ)) (deriv riemannZeta 2 / riemannZeta 2)
    (fun t => ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * (t - n))
    Chebyshev.psi (fun ρ => ρ.2.2.1) (fun ρ => ρ.2.2.2) (fun ρ => hlow ρ ρ.2.1 ρ.2.2.1 ρ.2.2.2)
    ef (fun t h hh hth => sm_psi1_diff t h hh hth) Chebyshev.psi_mono
    (by simp [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) m hm x δ hx hδ hmδ

/-- Two-sided form: the same sum over zeros bounds psi at the centre of the averaging window from
below, given an upper bound `hbt` for the growth of psi on the window (Brun-Titchmarsh shape). -/
lemma psi_smoothing_two_sided (ef : H1)
    (hlow : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 14 < |ρ.im|)
    (m : ℕ) (hm : 1 ≤ m) (y δ c e : ℝ) (hy : 2 ≤ y) (hδ : 0 < δ) (hmδ : m * δ ≤ 1/2) (hc : 0 ≤ c)
    (hbt : ∀ u : ℝ, y * (1 - m * δ) ≤ u → u ≤ y →
      Chebyshev.psi u ≤ Chebyshev.psi (y * (1 - m * δ / 2))
        + c * max (u - y * (1 - m * δ / 2)) 0 + e) :
    y * (1 - m * δ / 2)
      - y * ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * y ^ ((ρ : ℂ).re - 1) *
            min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1))
      - (3 + 5 * ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2 + 3 / (2 * δ * y))
      - c * δ * y * √(m / 12) / 2 - e
      ≤ Chebyshev.psi (y * (1 - m * δ / 2)) := by
  have hy0 : 0 < y := by linarith
  have hh : 0 < δ * y := mul_pos hδ hy0
  have hsq : 0 < √((m:ℝ) / 12) := Real.sqrt_pos.mpr (by positivity)
  have hmh : (m:ℝ) * (δ * y) ≤ y / 2 := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = δ * y * √((m:ℝ) / 12) := ⟨_, rfl⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = y * (1 - m * δ / 2) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact mul_pos hh hsq
  have hasq : a ^ 2 = m * (δ * y) ^ 2 / 12 := by
    rw [ha, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [← hx₀] at hbt ⊢
  have hU1 : ∀ t : ℝ, y - m * (δ * y) + δ * y ≤ t → t ≤ y →
      (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * (t - n))
        - (∑ n ∈ Finset.range (⌊t - δ * y⌋₊ + 1),
            (ArithmeticFunction.vonMangoldt n : ℝ) * (t - δ * y - n))
        ≤ δ * y * (Chebyshev.psi x₀ + c * ((t - ((1:ℕ):ℝ) * (δ * y)/2 - x₀ + a)^2
            + ((1:ℕ):ℝ) * (δ * y)^2/12) / (4 * a) + e) := by
    intro t ht hty
    have h5 := sm_psi1_int (t - δ * y) t (by linarith) (by linarith)
    have hst := sm_U_step (Chebyshev.psi x₀) c e x₀ a (δ * y) 0 t
    have h6 : ∫ u in (t - δ * y)..t, Chebyshev.psi u
        ≤ ∫ u in (t - δ * y)..t, (Chebyshev.psi x₀ + c * ((u - ((0:ℕ):ℝ) * (δ * y)/2 - x₀ + a)^2
            + ((0:ℕ):ℝ) * (δ * y)^2/12) / (4 * a) + e) := by
      apply intervalIntegral.integral_mono_on (by linarith) Chebyshev.psi_mono.intervalIntegrable
        hst.1
      intro u hu
      have h7 := hbt u (by nlinarith [hu.1]) (by linarith [hu.2])
      have h8 : max (u - x₀) 0 ≤ (u - x₀ + a)^2 / (4 * a) := by
        apply max_le
        · rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (u - x₀ - a)]
        · positivity
      have h9 := mul_le_mul_of_nonneg_left h8 hc
      have e9 : c * ((u - ((0:ℕ):ℝ) * (δ * y)/2 - x₀ + a)^2 + ((0:ℕ):ℝ) * (δ * y)^2/12) / (4 * a)
          = c * ((u - x₀ + a)^2 / (4 * a)) := by push_cast; ring
      rw [e9]
      linarith
    rw [hst.2] at h6
    exact h5.trans h6
  have hU : ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, y - m * (δ * y) + (k + 1) * (δ * y) ≤ t → t ≤ y →
      IntervalIntegrable (fun u : ℝ => Chebyshev.psi x₀ + c * ((u - (k:ℝ) * (δ * y)/2 - x₀ + a)^2
            + (k:ℝ) * (δ * y)^2/12) / (4 * a) + e) MeasureTheory.volume (t - δ * y) t ∧
        ∫ u in (t - δ * y)..t, (Chebyshev.psi x₀ + c * ((u - (k:ℝ) * (δ * y)/2 - x₀ + a)^2
            + (k:ℝ) * (δ * y)^2/12) / (4 * a) + e)
          ≤ δ * y * (Chebyshev.psi x₀ + c * ((t - ((k+1 : ℕ):ℝ) * (δ * y)/2 - x₀ + a)^2
            + ((k+1 : ℕ):ℝ) * (δ * y)^2/12) / (4 * a) + e) := by
    intro k _ t _ _
    have hst := sm_U_step (Chebyshev.psi x₀) c e x₀ a (δ * y) k t
    exact ⟨hst.1, le_of_eq hst.2⟩
  have key := (sm_core_gen (ι := {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1})
    (fun ρ => (ρ : ℂ)) (fun ρ => analyticOrderNatAt riemannZeta (ρ : ℂ))
    (deriv riemannZeta 2 / riemannZeta 2)
    (fun t => ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * (t - n))
    (fun (k : ℕ) (u : ℝ) => Chebyshev.psi x₀ + c * ((u - (k:ℝ) * (δ * y)/2 - x₀ + a)^2
            + (k:ℝ) * (δ * y)^2/12) / (4 * a) + e)
    (fun ρ => ρ.2.2.1) (fun ρ => ρ.2.2.2) (fun ρ => hlow ρ ρ.2.1 ρ.2.2.1 ρ.2.2.2)
    ef (by simp [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
    m hm y δ hy hδ hmδ hU1 hU).2.2
  have hfin : c * ((y - (m:ℝ) * (δ * y)/2 - x₀ + a)^2 + (m:ℝ) * (δ * y)^2/12) / (4 * a)
      = c * δ * y * √((m:ℝ) / 12) / 2 := by
    have e1 : y - (m:ℝ) * (δ * y)/2 - x₀ + a = a := by rw [hx₀]; ring
    rw [e1, ← hasq]
    have e2 : c * (a^2 + a^2) / (4 * a) = c * a / 2 := by
      field_simp; ring
    rw [e2, ha]; ring
  rw [hfin, hx₀] at key
  rw [hx₀]
  linarith

/-- The hypothesis `hlow` of `psi_smoothing` from ZA; uses only that the height in ZA is at least 14. -/
lemma sm_low_of_za
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 14 < |ρ.im| := by
  intro ρ hz h0 h1
  rcases le_or_gt |ρ.im| 14 with h | h
  · exact absurd (za ρ hz h0 h1 (h.trans (by norm_num))).2 (not_lt.mpr h)
  · exact h

end Smoothing

/- ## Sums over the zeros of zeta

Lemmas that turn NT (`H2`), ZA and CR into bounds for sums over the nontrivial zeros. ZA and CR
enter as explicit hypotheses with their constants as parameters. Everything is proved from
Mathlib; no merged file is used.

* Zeros: `zero_strip`, `zero_conj`, `mult_conj`, `zero_one_sub`, `mult_one_sub`, `finite_zeros`,
  `count_bridge`, `tsum_zeros_conj`, `tsum_zeros_reflect`, `tsum_zeros_split_low`,
  `tsum_zeros_split_tail`.
* Partial summation: `sum_le_of_count_le` (abstract), `window_sum_le`, `tail_sum_le` (from NT).
* Closed forms: `integral_density`, `integral_inv_density_le`, `integral_rpow_density_le`,
  `integral_rpow_density_le_tail`, `antitoneOn_mul_rpow_neg`.
* Low zeros and the remainder: `low_count`, `low_sum_le`, `sum_inv_sq_le`.
* Powers of `x`: `pair_za`, `pow_le_cr`, `pair_cr`, `pair_trivial`, `tail_pair_le`. -/

/-- Abstract partial summation without derivatives: a weighted point set on `[T, U]` whose
counting function is at most `C + ∫ g`, summed against an antitone nonnegative `φ`. -/
lemma sum_le_of_count_le {ι : Type*} (S : Finset ι) (γ w : ι → ℝ) (T U C : ℝ) (g φ : ℝ → ℝ)
    (hTU : T ≤ U) (hw : ∀ i ∈ S, 0 ≤ w i) (hγ : ∀ i ∈ S, T ≤ γ i ∧ γ i ≤ U) (hC : 0 ≤ C)
    (hg : ContinuousOn g (Set.Icc T U)) (hg0 : ∀ t ∈ Set.Icc T U, 0 ≤ g t)
    (hcount : ∀ c ∈ Set.Icc T U, ∑ i ∈ S.filter (fun i => γ i ≤ c), w i ≤ C + ∫ t in T..c, g t)
    (hφ : AntitoneOn φ (Set.Icc T U)) (hφ0 : ∀ t ∈ Set.Icc T U, 0 ≤ φ t) :
    ∑ i ∈ S, w i * φ (γ i) ≤ C * φ T + ∫ t in T..U, φ t * g t := by
  classical
  induction' hn : S.card with n ih generalizing S T C
  · rw [Finset.card_eq_zero] at hn
    subst hn
    simp only [Finset.sum_empty]
    have h1 : 0 ≤ C * φ T := mul_nonneg hC (hφ0 T ⟨le_rfl, hTU⟩)
    have h2 : 0 ≤ ∫ t in T..U, φ t * g t :=
      intervalIntegral.integral_nonneg hTU (fun t ht => mul_nonneg (hφ0 t ht) (hg0 t ht))
    linarith
  · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image S γ hne
    obtain ⟨s, hs⟩ : ∃ s, s = γ i0 := ⟨_, rfl⟩
    have hsT : T ≤ s := hs ▸ (hγ i0 hi0).1
    have hsU : s ≤ U := hs ▸ (hγ i0 hi0).2
    have hsub : Set.Icc s U ⊆ Set.Icc T U := Set.Icc_subset_Icc_left hsT
    have hsub' : Set.Icc T s ⊆ Set.Icc T U := Set.Icc_subset_Icc_right hsU
    have gint : ∀ a b, T ≤ a → a ≤ b → b ≤ U →
        IntervalIntegrable g MeasureTheory.volume a b := by
      intro a b ha hab hb
      exact (hg.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
    have φgint : ∀ a b, T ≤ a → a ≤ b → b ≤ U →
        IntervalIntegrable (fun t => φ t * g t) MeasureTheory.volume a b := by
      intro a b ha hab hb
      have hφi : IntervalIntegrable φ MeasureTheory.volume a b :=
        AntitoneOn.intervalIntegrable
          (by rw [Set.uIcc_of_le hab]; exact hφ.mono (Set.Icc_subset_Icc ha hb))
      exact hφi.mul_continuousOn
        (by rw [Set.uIcc_of_le hab]; exact hg.mono (Set.Icc_subset_Icc ha hb))
    have hcs := hcount s ⟨hsT, hsU⟩
    have hw0 : w i0 ≤ ∑ i ∈ S.filter (fun i => γ i ≤ s), w i :=
      Finset.single_le_sum (f := w) (fun i hi => hw i (Finset.mem_of_mem_filter i hi))
        (Finset.mem_filter.mpr ⟨hi0, hs.ge⟩)
    have hC' : 0 ≤ C + (∫ t in T..s, g t) - w i0 := by linarith
    have key := ih (S.erase i0) s (C + (∫ t in T..s, g t) - w i0) hsU
      (fun i hi => hw i (Finset.mem_of_mem_erase hi))
      (fun i hi => ⟨hs ▸ hmin i (Finset.mem_of_mem_erase hi),
        (hγ i (Finset.mem_of_mem_erase hi)).2⟩)
      hC' (hg.mono hsub) (fun t ht => hg0 t (hsub ht))
      (by
        intro c hc
        have hcT : T ≤ c := hsT.trans hc.1
        have h1 := hcount c ⟨hcT, hc.2⟩
        have h2 : ∑ i ∈ (S.erase i0).filter (fun i => γ i ≤ c), w i =
            ∑ i ∈ S.filter (fun i => γ i ≤ c), w i - w i0 := by
          rw [Finset.filter_erase,
            Finset.sum_erase_eq_sub (Finset.mem_filter.mpr ⟨hi0, hs ▸ hc.1⟩)]
        have h3 := intervalIntegral.integral_add_adjacent_intervals
          (gint T s le_rfl hsT hsU) (gint s c hsT hc.1 hc.2)
        rw [h2]
        linarith)
      (hφ.mono hsub) (fun t ht => hφ0 t (hsub ht))
      (by rw [Finset.card_erase_of_mem hi0, hn]; rfl)
    rw [← Finset.add_sum_erase S _ hi0, ← hs]
    have hφs : φ s ≤ φ T := hφ ⟨le_rfl, hTU⟩ ⟨hsT, hsU⟩ hsT
    have h1 : φ s * (∫ t in T..s, g t) ≤ ∫ t in T..s, φ t * g t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hsT ((gint T s le_rfl hsT hsU).const_mul _)
        (φgint T s le_rfl hsT hsU)
      intro t ht
      exact mul_le_mul_of_nonneg_right (hφ (hsub' ht) ⟨hsT, hsU⟩ ht.2) (hg0 t (hsub' ht))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (φgint T s le_rfl hsT hsU) (φgint s U hsT hsU le_rfl)
    have h3 := mul_le_mul_of_nonneg_left hφs hC
    linarith

lemma cos_half_pi_ne_zero {s : ℂ} (hs : s.im ≠ 0 ∨ (0 < s.re ∧ s.re < 1)) :
    Complex.cos (π * s / 2) ≠ 0 := by
  intro hc
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hsk : s = 2 * (k : ℂ) + 1 := by
    field_simp at hk
    linear_combination hk
  rcases hs with him | ⟨h0, h1⟩
  · apply him
    rw [hsk]
    simp
  · have hre : s.re = 2 * (k : ℝ) + 1 := by
      rw [hsk]
      simp
    rw [hre] at h0 h1
    have a : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0
    have b : 2 * k + 1 < (1 : ℤ) := by exact_mod_cast h1
    omega

/-- The functional equation in the open critical strip. -/
lemma zeta_one_sub_eq {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta (1 - s) =
      2 * (2 * π) ^ (-s) * Complex.Gamma s * Complex.cos (π * s / 2) * riemannZeta s := by
  refine riemannZeta_one_sub (fun n e => ?_) (fun e => ?_)
  · rw [e] at h0
    simp at h0
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [e] at h1
    simp at h1

/-- Zeros off the real axis lie in the open critical strip. -/
lemma zero_strip {ρ : ℂ} (hz : riemannZeta ρ = 0) (him : ρ.im ≠ 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra h
    have hre : ρ.re ≤ 0 := not_lt.mp h
    have hs1 : (1 - ρ) ≠ 1 := by
      intro e
      apply him
      have := congrArg Complex.im e
      simpa using this
    have hsn : ∀ n : ℕ, (1 - ρ) ≠ -(n : ℂ) := by
      intro n e
      apply him
      have := congrArg Complex.im e
      simpa using this
    have fe := riemannZeta_one_sub hsn hs1
    rw [sub_sub_cancel, hz] at fe
    have h1 : riemannZeta (1 - ρ) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
    have h2 : Complex.Gamma (1 - ρ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have h3 : Complex.cos (π * (1 - ρ) / 2) ≠ 0 :=
      cos_half_pi_ne_zero (Or.inl (by simpa using him))
    have h4 : (2 * (π : ℂ)) ^ (-(1 - ρ)) ≠ 0 := by
      intro h
      rw [Complex.cpow_eq_zero_iff] at h
      exact (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)) h.1
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h4) h2) h3) h1) fe.symm
  · by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz

lemma zero_conj {ρ : ℂ} (hz : riemannZeta ρ = 0) : riemannZeta ((starRingEnd ℂ) ρ) = 0 := by
  rw [riemannZeta_conj, hz, map_zero]

lemma order_ne_top {ρ : ℂ} (h1 : ρ ≠ 1) : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  refine analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected h2 h1 ?_
  rw [(analyticOn_riemannZeta 2 h2).analyticOrderAt_eq_zero.mpr
    (riemannZeta_ne_zero_of_one_le_re (by simp))]
  simp

lemma mult_conj (ρ : ℂ) :
    analyticOrderNatAt riemannZeta ((starRingEnd ℂ) ρ) = analyticOrderNatAt riemannZeta ρ := by
  by_cases h1 : ρ = 1
  · rw [h1, map_one]
  have h1' : (starRingEnd ℂ) ρ ≠ 1 := by
    intro e
    apply h1
    have := congrArg (starRingEnd ℂ) e
    simpa using this
  have han : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ h1
  have han' : AnalyticAt ℂ riemannZeta ((starRingEnd ℂ) ρ) := analyticOn_riemannZeta _ h1'
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (order_ne_top h1)
  have ht : Filter.Tendsto (starRingEnd ℂ) (nhds ((starRingEnd ℂ) ρ)) (nhds ρ) := by
    have := Complex.continuous_conj.tendsto ((starRingEnd ℂ) ρ)
    simpa using this
  obtain ⟨g, hga, hg0, hgeq⟩ := han.analyticOrderAt_eq_natCast.mp hn.symm
  have key : analyticOrderAt riemannZeta ((starRingEnd ℂ) ρ) = n := by
    rw [han'.analyticOrderAt_eq_natCast]
    refine ⟨fun z => (starRingEnd ℂ) (g ((starRingEnd ℂ) z)), ?_, ?_, ?_⟩
    · rw [Complex.analyticAt_iff_eventually_differentiableAt] at hga ⊢
      filter_upwards [ht.eventually hga] with z hz
      have := hz.conj_conj
      simpa [Function.comp_def] using this
    · simpa using hg0
    · filter_upwards [ht.eventually hgeq] with z hz
      have := congrArg (starRingEnd ℂ) hz
      rw [← riemannZeta_conj] at this
      simpa using this
  unfold analyticOrderNatAt
  rw [key, ← hn]

lemma zero_one_sub {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    riemannZeta (1 - ρ) = 0 := by
  rw [zeta_one_sub_eq h0 h1, hz, mul_zero]

lemma mult_one_sub {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderNatAt riemannZeta (1 - ρ) = analyticOrderNatAt riemannZeta ρ := by
  have hρ1 : ρ ≠ 1 := fun e => by
    rw [e] at h1
    simp at h1
  have hcomp : analyticOrderAt (riemannZeta ∘ fun s : ℂ => 1 - s) ρ =
      analyticOrderAt riemannZeta (1 - ρ) :=
    analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp)
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hχd : DifferentiableOn ℂ
      (fun s : ℂ => 2 * (2 * π) ^ (-s) * Complex.Gamma s * Complex.cos (π * s / 2))
      {s : ℂ | 0 < s.re ∧ s.re < 1} := by
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    have d1 : DifferentiableAt ℂ (fun s : ℂ => (2 * (π : ℂ)) ^ (-s)) s :=
      (differentiableAt_id.neg).const_cpow
        (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)))
    have d2 : DifferentiableAt ℂ Complex.Gamma s := by
      refine Complex.differentiableAt_Gamma s (fun n e => ?_)
      have h := hs.1
      rw [e] at h
      simp at h
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have d3 : DifferentiableAt ℂ (fun s : ℂ => Complex.cos (π * s / 2)) s := by fun_prop
    exact (((differentiableAt_const _).mul d1).mul d2).mul d3
  have hχa : AnalyticAt ℂ
      (fun s : ℂ => 2 * (2 * π) ^ (-s) * Complex.Gamma s * Complex.cos (π * s / 2)) ρ :=
    hχd.analyticAt (hopen.mem_nhds ⟨h0, h1⟩)
  have hχ0 : 2 * (2 * (π : ℂ)) ^ (-ρ) * Complex.Gamma ρ * Complex.cos (π * ρ / 2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_)
      (Complex.Gamma_ne_zero_of_re_pos h0)) (cos_half_pi_ne_zero (Or.inr ⟨h0, h1⟩))
    intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)) h.1
  have heq : (riemannZeta ∘ fun s : ℂ => 1 - s) =ᶠ[nhds ρ]
      ((fun s : ℂ => 2 * (2 * π) ^ (-s) * Complex.Gamma s * Complex.cos (π * s / 2)) *
        riemannZeta) := by
    filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with s hs
    simp only [Function.comp, Pi.mul_apply]
    exact zeta_one_sub_eq hs.1 hs.2
  unfold analyticOrderNatAt
  rw [← hcomp, analyticOrderAt_congr heq,
    analyticOrderAt_mul hχa (analyticOn_riemannZeta ρ hρ1),
    hχa.analyticOrderAt_eq_zero.mpr hχ0, zero_add]

lemma finite_zeros (U : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ U}.Finite := by
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-U) U) :=
    isCompact_Icc.reProdIm isCompact_Icc
  refine hK.inter_riemannZetaZeros_finite.subset ?_
  rintro ρ ⟨hz, h0, h1, hU⟩
  exact ⟨Complex.mem_reProdIm.mpr ⟨⟨h0.le, h1.le⟩, abs_le.mp hU⟩, hz⟩

/-- Conjugate pairs: a sum over the zeros is unchanged when `Im ρ` is replaced by `-Im ρ`. -/
lemma tsum_zeros_conj (F : ℝ → ℝ → ℝ) :
    ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * F (ρ : ℂ).re (ρ : ℂ).im =
      ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * F (ρ : ℂ).re (-(ρ : ℂ).im) := by
  let e : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} ≃
      {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} :=
    { toFun := fun ρ => ⟨(starRingEnd ℂ) ρ.1, zero_conj ρ.2.1, by simpa using ρ.2.2.1,
        by simpa using ρ.2.2.2⟩
      invFun := fun ρ => ⟨(starRingEnd ℂ) ρ.1, zero_conj ρ.2.1, by simpa using ρ.2.2.1,
        by simpa using ρ.2.2.2⟩
      left_inv := fun ρ => Subtype.ext (by simp)
      right_inv := fun ρ => Subtype.ext (by simp) }
  have h := e.tsum_eq (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * F (ρ : ℂ).re (ρ : ℂ).im)
  rw [← h]
  refine tsum_congr (fun ρ => ?_)
  simp [e, mult_conj]

/-- Functional equation pairs: a sum over the zeros is unchanged when `Re ρ` is replaced by
`1 - Re ρ` (the zero `1 - conj ρ` has the same imaginary part and multiplicity). -/
lemma tsum_zeros_reflect (F : ℝ → ℝ → ℝ) :
    ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * F (ρ : ℂ).re (ρ : ℂ).im =
      ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * F (1 - (ρ : ℂ).re) (ρ : ℂ).im := by
  let e : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} ≃
      {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} :=
    { toFun := fun ρ => ⟨1 - (starRingEnd ℂ) ρ.1,
        zero_one_sub (zero_conj ρ.2.1) (by simpa using ρ.2.2.1) (by simpa using ρ.2.2.2),
        by simpa using ρ.2.2.2, by simpa using ρ.2.2.1⟩
      invFun := fun ρ => ⟨1 - (starRingEnd ℂ) ρ.1,
        zero_one_sub (zero_conj ρ.2.1) (by simpa using ρ.2.2.1) (by simpa using ρ.2.2.2),
        by simpa using ρ.2.2.2, by simpa using ρ.2.2.1⟩
      left_inv := fun ρ => Subtype.ext (by simp)
      right_inv := fun ρ => Subtype.ext (by simp) }
  have h := e.tsum_eq (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * F (ρ : ℂ).re (ρ : ℂ).im)
  rw [← h]
  refine tsum_congr (fun ρ => ?_)
  have hm : analyticOrderNatAt riemannZeta (1 - (starRingEnd ℂ) (ρ : ℂ)) =
      analyticOrderNatAt riemannZeta (ρ : ℂ) := by
    rw [mult_one_sub (by simpa using ρ.2.2.1) (by simpa using ρ.2.2.2), mult_conj]
  simp [e, hm]

/-- A function on the zeros that vanishes above some height is summable. -/
lemma summable_zeros_of_bounded
    (f : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} → ℝ) (U : ℝ)
    (hf : ∀ ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, U < |(ρ : ℂ).im| → f ρ = 0) :
    Summable f := by
  apply summable_of_hasFiniteSupport
  apply ((finite_zeros U).preimage Subtype.val_injective.injOn).subset
  intro ρ hρ
  refine ⟨ρ.2.1, ρ.2.2.1, ρ.2.2.2, ?_⟩
  by_contra h
  exact hρ (hf ρ (not_le.mp h))

/-- A sum over the zeros of a function that vanishes above height `U` is a finite sum. -/
lemma tsum_zeros_eq_sum (F : ℂ → ℝ) (U : ℝ) (hF : ∀ ρ : ℂ, U < |ρ.im| → F ρ = 0) :
    ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, F ρ =
      ∑ ρ ∈ (finite_zeros U).toFinset, F ρ := by
  have h1 : ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, F ρ =
      ∑' ρ : ℂ, Set.indicator {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} F ρ :=
    tsum_subtype {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} F
  rw [h1, tsum_eq_sum (s := (finite_zeros U).toFinset)]
  · refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    rw [Set.Finite.mem_toFinset] at hρ
    exact Set.indicator_of_mem
      (show ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} from
        ⟨hρ.1, hρ.2.1, hρ.2.2.1⟩) F
  · intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    by_cases hm : ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}
    · rw [Set.indicator_of_mem hm]
      apply hF
      by_contra hU
      exact hρ ⟨hm.1, hm.2.1, hm.2.2, not_lt.mp hU⟩
    · exact Set.indicator_of_notMem hm F

/-- Splitting a sum over the zeros at height `T`. -/
lemma tsum_zeros_split_low {f : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} → ℝ}
    (hf : Summable f) (T : ℝ) :
    ∑' ρ, f ρ = (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, if |(ρ : ℂ).im| ≤ T then f ρ else 0) +
      ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, if T < |(ρ : ℂ).im| then f ρ else 0 := by
  have h1 : Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      if |(ρ : ℂ).im| ≤ T then f ρ else 0) :=
    Summable.of_norm_bounded hf.abs (fun ρ => by split_ifs <;> simp)
  have h2 : Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      if T < |(ρ : ℂ).im| then f ρ else 0) :=
    Summable.of_norm_bounded hf.abs (fun ρ => by split_ifs <;> simp)
  rw [← h1.tsum_add h2]
  refine tsum_congr (fun ρ => ?_)
  by_cases h : |(ρ : ℂ).im| ≤ T
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

/-- The part of a summable family on the zeros above height `T` is summable. -/
lemma summable_zeros_tail {f : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} → ℝ}
    (hf : Summable f) (T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      if T < |(ρ : ℂ).im| then f ρ else 0) :=
  Summable.of_norm_bounded hf.abs (fun ρ => by split_ifs <;> simp)

/-- Splitting a tail of a sum over the zeros into a window and a later tail. Only the tail has
to be summable. -/
lemma tsum_zeros_split_tail {f : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} → ℝ}
    {T U : ℝ} (hTU : T ≤ U)
    (hf : Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      if T < |(ρ : ℂ).im| then f ρ else 0)) :
    (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, if T < |(ρ : ℂ).im| then f ρ else 0) =
      (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, if T < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ U then f ρ else 0) +
      ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, if U < |(ρ : ℂ).im| then f ρ else 0 := by
  have h1 : Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      if T < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ U then f ρ else 0) :=
    Summable.of_norm_bounded hf.abs (fun ρ => by
      by_cases a : T < |(ρ : ℂ).im|
      · by_cases b : |(ρ : ℂ).im| ≤ U
        · simp [a, b]
        · simp [a, b]
      · simp [a])
  have h2 : Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      if U < |(ρ : ℂ).im| then f ρ else 0) :=
    Summable.of_norm_bounded hf.abs (fun ρ => by
      by_cases b : U < |(ρ : ℂ).im|
      · simp [b, hTU.trans_lt b]
      · simp [b])
  rw [← h1.tsum_add h2]
  refine tsum_congr (fun ρ => ?_)
  by_cases h : U < |(ρ : ℂ).im|
  · simp [h, not_le.mpr h, hTU.trans_lt h]
  · simp [h, not_lt.mp h]

lemma two_pi_lt_seven : 2 * π < 7 := by
  have := pi_lt_d2
  linarith

lemma log_hundred_lower : (4.59 : ℝ) ≤ log 100 := by
  have rr : (2 : ℝ) ^ 106 ≤ (100 : ℝ) ^ 16 := by norm_num
  have logs := log_le_log (by positivity) rr
  simp only [log_pow, Nat.cast_ofNat] at logs
  linarith only [logs, log_two_gt_d9]

lemma log_ge_of_hundred_le {t : ℝ} (ht : 100 ≤ t) : 4.59 ≤ log t :=
  log_hundred_lower.trans (log_le_log (by norm_num) ht)

lemma log_div_two_pi_nonneg {t : ℝ} (ht : 100 ≤ t) : 0 ≤ log (t / (2 * π)) := by
  apply log_nonneg
  rw [le_div_iff₀ (by positivity)]
  linarith [two_pi_lt_seven]

/-- The derivative of Rosser's main term plus the error term is the density `g`. -/
lemma hasDerivAt_rosser {t : ℝ} (ht : 100 ≤ t) :
    HasDerivAt (fun t : ℝ => t / (2 * π) * log (t / (2 * π)) - t / (2 * π) +
        0.137 * log t + 0.443 * log (log t))
      (log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t)) t := by
  have ht0 : 0 < t := by linarith
  have hlt : 0 < log t := by linarith [log_ge_of_hundred_le ht]
  have hpi : 0 < 2 * π := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t / (2 * π)) (1 / (2 * π)) t :=
    (hasDerivAt_id' t).div_const _
  have h2 : HasDerivAt (fun t : ℝ => log (t / (2 * π))) ((1 / (2 * π)) / (t / (2 * π))) t :=
    h1.log (by positivity)
  have h3 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := hasDerivAt_log ht0.ne'
  have h4 : HasDerivAt (fun t : ℝ => log (log t)) (t⁻¹ / log t) t := h3.log hlt.ne'
  have key := (((h1.fun_mul h2).fun_sub h1).fun_add (h3.const_mul 0.137)).fun_add
    (h4.const_mul 0.443)
  refine key.congr_deriv ?_
  field_simp
  ring

lemma density_nonneg {t : ℝ} (ht : 100 ≤ t) :
    0 ≤ log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t) := by
  have ht0 : 0 < t := by linarith
  have hlt : 0 < log t := by linarith [log_ge_of_hundred_le ht]
  have h1 := log_div_two_pi_nonneg ht
  positivity

/-- For `t ≥ 100` the error part of the density is at most `0.234 / t`. -/
lemma density_le {t : ℝ} (ht : 100 ≤ t) :
    log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t) ≤
      log (t / (2 * π)) / (2 * π) + 0.234 / t := by
  have ht0 : 0 < t := by linarith
  have hl := log_ge_of_hundred_le ht
  have hlt : 0 < log t := by linarith
  have h : 0.443 / (t * log t) ≤ 0.097 / t := by
    rw [div_le_div_iff₀ (by positivity) ht0]
    nlinarith
  have e : (0.234 : ℝ) / t = 0.137 / t + 0.097 / t := by ring
  rw [e]
  linarith

lemma continuousOn_density {T U : ℝ} (hT : 100 ≤ T) :
    ContinuousOn (fun t : ℝ => log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t))
      (Set.Icc T U) := by
  intro t ht
  have h100 : 100 ≤ t := hT.trans ht.1
  have ht0 : 0 < t := by linarith
  have hlt : 0 < log t := by linarith [log_ge_of_hundred_le h100]
  have hpi : 0 < 2 * π := by positivity
  apply ContinuousAt.continuousWithinAt
  have hc : ContinuousAt log t := continuousAt_log ht0.ne'
  have h1 : ContinuousAt (fun t : ℝ => log (t / (2 * π))) t :=
    ContinuousAt.comp (g := log) (f := fun t : ℝ => t / (2 * π))
      (continuousAt_log (by positivity)) (continuousAt_id.div_const _)
  exact ((h1.div_const _).add (continuousAt_const.div continuousAt_id ht0.ne')).add
    (continuousAt_const.div (continuousAt_id.mul hc) (mul_pos ht0 hlt).ne')

/-- The density `g = M' + E'` of Rosser's bound integrates to `M + E`. -/
lemma integral_density {T U : ℝ} (hT : 100 ≤ T) (hTU : T ≤ U) :
    ∫ t in T..U, (log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t)) =
      (U / (2 * π) * log (U / (2 * π)) - U / (2 * π) + 0.137 * log U + 0.443 * log (log U)) -
      (T / (2 * π) * log (T / (2 * π)) - T / (2 * π) + 0.137 * log T + 0.443 * log (log T)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => t / (2 * π) * log (t / (2 * π)) - t / (2 * π) +
        0.137 * log t + 0.443 * log (log t)) (fun t ht => ?_)
    ((continuousOn_density hT).intervalIntegrable_of_Icc hTU)
  rw [Set.uIcc_of_le hTU] at ht
  exact hasDerivAt_rosser (hT.trans ht.1)

/-- An integral is at most the increment of a function whose derivative dominates the integrand. -/
lemma integral_le_of_le_deriv {f H H' : ℝ → ℝ} {T U : ℝ} (hTU : T ≤ U)
    (hf : ContinuousOn f (Set.Icc T U)) (hH' : ContinuousOn H' (Set.Icc T U))
    (hd : ∀ t ∈ Set.Icc T U, HasDerivAt H (H' t) t) (hle : ∀ t ∈ Set.Icc T U, f t ≤ H' t) :
    ∫ t in T..U, f t ≤ H U - H T := by
  have h1 : IntervalIntegrable f MeasureTheory.volume T U := hf.intervalIntegrable_of_Icc hTU
  have h2 : IntervalIntegrable H' MeasureTheory.volume T U := hH'.intervalIntegrable_of_Icc hTU
  have h3 : ∫ t in T..U, H' t = H U - H T :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd t (by rwa [Set.uIcc_of_le hTU] at ht)) h2
  rw [← h3]
  exact intervalIntegral.integral_mono_on hTU h1 h2 hle

/-- Closed form for the weight `c / t`. -/
lemma integral_inv_density_le {T U c : ℝ} (hT : 100 ≤ T) (hTU : T ≤ U) (hc : 0 ≤ c) :
    ∫ t in T..U, c / t * (log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t)) ≤
      c * ((log (U / (2 * π)) ^ 2 - log (T / (2 * π)) ^ 2) / (4 * π) + 0.234 * (1 / T - 1 / U)) := by
  have hpi : 0 < 2 * π := by positivity
  have hT0 : 0 < T := by linarith
  have hU0 : 0 < U := by linarith
  have key := integral_le_of_le_deriv (T := T) (U := U)
    (f := fun t : ℝ => c / t *
      (log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t)))
    (H := fun t : ℝ => c * (log (t / (2 * π)) ^ 2 / (4 * π) - 0.234 / t))
    (H' := fun t : ℝ => c / t * (log (t / (2 * π)) / (2 * π) + 0.234 / t)) hTU ?_ ?_ ?_ ?_
  · refine key.trans (le_of_eq ?_)
    field_simp
    ring
  · refine ContinuousOn.mul ?_ (continuousOn_density hT)
    exact continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1])
  · intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun t : ℝ => log (t / (2 * π))) t :=
      ContinuousAt.comp (g := log) (f := fun t : ℝ => t / (2 * π))
        (continuousAt_log (by positivity)) (continuousAt_id.div_const _)
    exact (continuousAt_const.div continuousAt_id ht0.ne').mul
      ((h1.div_const _).add (continuousAt_const.div continuousAt_id ht0.ne'))
  · intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 : HasDerivAt (fun t : ℝ => t / (2 * π)) (1 / (2 * π)) t :=
      (hasDerivAt_id' t).div_const _
    have h2 : HasDerivAt (fun t : ℝ => log (t / (2 * π))) ((1 / (2 * π)) / (t / (2 * π))) t :=
      h1.log (by positivity)
    have h3 : HasDerivAt (fun t : ℝ => (0.234 : ℝ) / t) (-(0.234 : ℝ) / t ^ 2) t := by
      have := (hasDerivAt_inv ht0.ne').const_mul (0.234 : ℝ)
      refine (this.congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun y => by simp [div_eq_mul_inv]))
      field_simp
    have key := (((h2.fun_pow 2).div_const (4 * π)).fun_sub h3).const_mul c
    refine key.congr_deriv ?_
    field_simp
    ring
  · intro t ht
    have h100 : 100 ≤ t := hT.trans ht.1
    have ht0 : 0 < t := by linarith
    exact mul_le_mul_of_nonneg_left (density_le h100) (by positivity)

/-- Closed form for the weight `c * t^(-(p+1))`, real `p > 0`. -/
lemma integral_rpow_density_le {T U c p : ℝ} (hT : 100 ≤ T) (hTU : T ≤ U) (hc : 0 ≤ c)
    (hp : 0 < p) :
    ∫ t in T..U, c * t ^ (-(p + 1)) *
        (log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t)) ≤
      c * (((log (T / (2 * π)) / p + 1 / p ^ 2) * T ^ (-p) -
            (log (U / (2 * π)) / p + 1 / p ^ 2) * U ^ (-p)) / (2 * π) +
          0.234 / (p + 1) * (T ^ (-(p + 1)) - U ^ (-(p + 1)))) := by
  have hpi : 0 < 2 * π := by positivity
  have hT0 : 0 < T := by linarith
  have hU0 : 0 < U := by linarith
  have key := integral_le_of_le_deriv (T := T) (U := U)
    (f := fun t : ℝ => c * t ^ (-(p + 1)) *
      (log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t)))
    (H := fun t : ℝ => c * (-((log (t / (2 * π)) / p + 1 / p ^ 2) * t ^ (-p)) / (2 * π) -
      0.234 / (p + 1) * t ^ (-(p + 1))))
    (H' := fun t : ℝ => c * t ^ (-(p + 1)) * (log (t / (2 * π)) / (2 * π) + 0.234 / t))
    hTU ?_ ?_ ?_ ?_
  · refine key.trans (le_of_eq ?_)
    ring
  · refine ContinuousOn.mul ?_ (continuousOn_density hT)
    exact continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (by linarith [ht.1])))
  · intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun t : ℝ => log (t / (2 * π))) t :=
      ContinuousAt.comp (g := log) (f := fun t : ℝ => t / (2 * π))
        (continuousAt_log (by positivity)) (continuousAt_id.div_const _)
    exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht0.ne'))).mul
      ((h1.div_const _).add (continuousAt_const.div continuousAt_id ht0.ne'))
  · intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 : HasDerivAt (fun t : ℝ => t / (2 * π)) (1 / (2 * π)) t :=
      (hasDerivAt_id' t).div_const _
    have h2 : HasDerivAt (fun t : ℝ => log (t / (2 * π))) ((1 / (2 * π)) / (t / (2 * π))) t :=
      h1.log (by positivity)
    have h3 : HasDerivAt (fun t : ℝ => t ^ (-p)) (-p * t ^ (-p - 1)) t :=
      hasDerivAt_rpow_const (Or.inl ht0.ne')
    have h4 : HasDerivAt (fun t : ℝ => t ^ (-(p + 1))) (-(p + 1) * t ^ (-(p + 1) - 1)) t :=
      hasDerivAt_rpow_const (Or.inl ht0.ne')
    have e1 : t ^ (-p - 1) = t ^ (-(p + 1)) := by
      congr 1
      ring
    have e2 : t ^ (-p) = t ^ (-(p + 1)) * t := by
      rw [← rpow_add_one ht0.ne']
      congr 1
      ring
    have e3 : t ^ (-(p + 1) - 1) = t ^ (-(p + 1)) / t := rpow_sub_one ht0.ne' _
    have key := ((((((h2.div_const p).add_const (1 / p ^ 2)).fun_mul h3).neg).div_const
      (2 * π)).fun_sub (h4.const_mul (0.234 / (p + 1)))).const_mul c
    refine key.congr_deriv ?_
    rw [e1, e2, e3]
    field_simp
    ring
  · intro t ht
    have h100 : 100 ≤ t := hT.trans ht.1
    have ht0 : 0 < t := by linarith
    exact mul_le_mul_of_nonneg_left (density_le h100)
      (mul_nonneg hc (rpow_nonneg ht0.le _))

/-- The same, uniformly in the upper end: the bound to use for a tail. -/
lemma integral_rpow_density_le_tail {T U c p : ℝ} (hT : 100 ≤ T) (hTU : T ≤ U) (hc : 0 ≤ c)
    (hp : 0 < p) :
    ∫ t in T..U, c * t ^ (-(p + 1)) *
        (log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t)) ≤
      c * ((log (T / (2 * π)) / p + 1 / p ^ 2) * T ^ (-p) / (2 * π) +
          0.234 / (p + 1) * T ^ (-(p + 1))) := by
  refine (integral_rpow_density_le hT hTU hc hp).trans ?_
  have hpi : 0 < 2 * π := by positivity
  have hU0 : 0 < U := by linarith
  have h1 : 0 ≤ (log (U / (2 * π)) / p + 1 / p ^ 2) * U ^ (-p) / (2 * π) := by
    have := log_div_two_pi_nonneg (hT.trans hTU)
    have := rpow_nonneg hU0.le (-p)
    positivity
  have h2 : 0 ≤ 0.234 / (p + 1) * U ^ (-(p + 1)) := by
    have := rpow_nonneg hU0.le (-(p + 1))
    positivity
  apply mul_le_mul_of_nonneg_left _ hc
  have e : ((log (T / (2 * π)) / p + 1 / p ^ 2) * T ^ (-p) -
      (log (U / (2 * π)) / p + 1 / p ^ 2) * U ^ (-p)) / (2 * π) =
      (log (T / (2 * π)) / p + 1 / p ^ 2) * T ^ (-p) / (2 * π) -
      (log (U / (2 * π)) / p + 1 / p ^ 2) * U ^ (-p) / (2 * π) := by ring
  rw [e]
  linarith

/-- The weights `c * t^(-q)`, `c ≥ 0`, `q ≥ 0`, are antitone and nonnegative on `[T, ∞)`, `T > 0`. -/
lemma antitoneOn_mul_rpow_neg {T c q : ℝ} (hT : 0 < T) (hc : 0 ≤ c) (hq : 0 ≤ q) :
    AntitoneOn (fun t : ℝ => c * t ^ (-q)) (Set.Ici T) ∧
      ∀ t ∈ Set.Ici T, 0 ≤ c * t ^ (-q) := by
  refine ⟨fun a ha b hb hab => ?_, fun t ht => ?_⟩
  · have ha0 : 0 < a := hT.trans_le ha
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ha0 hab (by linarith)) hc
  · have ht0 : 0 < t := hT.trans_le ht
    exact mul_nonneg hc (rpow_nonneg ht0.le _)

lemma rosser_error_nonneg {T : ℝ} (hT : 100 ≤ T) :
    0 ≤ 0.137 * log T + 0.443 * log (log T) + 1.588 := by
  have h := log_ge_of_hundred_le hT
  have h2 : 0 ≤ log (log T) := log_nonneg (by linarith)
  positivity

/-- NT's counting sum is a finite sum over the zeros of the strip up to any larger height. -/
lemma nt_count_eq {t U : ℝ} (htU : t ≤ U) :
    (∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) =
      ∑ ρ ∈ (finite_zeros U).toFinset,
        if 0 < ρ.im ∧ ρ.im ≤ t then (analyticOrderNatAt riemannZeta ρ : ℝ) else 0 := by
  refine tsum_eq_sum (fun ρ hρ => ?_)
  rw [Set.Finite.mem_toFinset] at hρ
  by_cases hc : 0 < ρ.im ∧ ρ.im ≤ t
  · rw [if_pos hc]
    by_contra hne
    have hne' : analyticOrderNatAt riemannZeta ρ ≠ 0 := by
      intro h0
      apply hne
      unfold analyticOrderNatAt at h0
      rw [h0]
      simp
    have hz := apply_eq_zero_of_analyticOrderNatAt_ne_zero hne'
    have hs := zero_strip hz hc.1.ne'
    exact hρ ⟨hz, hs.1, hs.2, by rw [abs_of_pos hc.1]; exact hc.2.trans htU⟩
  · rw [if_neg hc]

/-- One sign: the zeros with `T < Im ρ ≤ U`, weighted by an antitone `φ`, from NT. -/
lemma upper_window_sum_le (nt : H2) {T U : ℝ} (hT : 100 ≤ T) (hTU : T ≤ U) {φ : ℝ → ℝ}
    (hφ : AntitoneOn φ (Set.Icc T U)) (hφ0 : ∀ t ∈ Set.Icc T U, 0 ≤ φ t) :
    ∑ ρ ∈ (finite_zeros U).toFinset,
        (if T < ρ.im then (analyticOrderNatAt riemannZeta ρ : ℝ) * φ ρ.im else 0) ≤
      2 * (0.137 * log T + 0.443 * log (log T) + 1.588) * φ T +
        ∫ t in T..U, φ t * (log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t)) := by
  classical
  have hT0 : (0 : ℝ) < T := by linarith
  have key := sum_le_of_count_le ((finite_zeros U).toFinset.filter (fun ρ : ℂ => T < ρ.im))
    (fun ρ : ℂ => ρ.im) (fun ρ : ℂ => (analyticOrderNatAt riemannZeta ρ : ℝ)) T U
    (2 * (0.137 * log T + 0.443 * log (log T) + 1.588))
    (fun t : ℝ => log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t)) φ hTU
    (fun ρ _ => Nat.cast_nonneg _)
    (fun ρ hρ => by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
      exact ⟨hρ.2.le, (le_abs_self _).trans hρ.1.2.2.2⟩)
    (by have := rosser_error_nonneg hT; linarith)
    (continuousOn_density hT) (fun t ht => density_nonneg (hT.trans ht.1))
    (fun c hc => by
      rw [Finset.filter_filter, Finset.sum_filter, integral_density hT hc.1]
      have hN : ∀ ρ ∈ (finite_zeros U).toFinset,
          (if T < ρ.im ∧ ρ.im ≤ c then (analyticOrderNatAt riemannZeta ρ : ℝ) else 0) =
          (if 0 < ρ.im ∧ ρ.im ≤ c then (analyticOrderNatAt riemannZeta ρ : ℝ) else 0) -
          (if 0 < ρ.im ∧ ρ.im ≤ T then (analyticOrderNatAt riemannZeta ρ : ℝ) else 0) := by
        intro ρ _
        by_cases h1 : T < ρ.im
        · have h2 : ¬ (ρ.im ≤ T) := not_le.mpr h1
          have h3 : 0 < ρ.im := hT0.trans h1
          simp [h1, h2, h3]
        · have h2 : ρ.im ≤ T := not_lt.mp h1
          by_cases h3 : 0 < ρ.im
          · simp [h1, h2, h3, h2.trans hc.1]
          · simp [h1, h3]
      rw [Finset.sum_congr rfl hN, Finset.sum_sub_distrib, ← nt_count_eq hc.2, ← nt_count_eq hTU]
      have a := abs_lt.mp (nt c (hT.trans hc.1))
      have b := abs_lt.mp (nt T hT)
      linarith [a.2, b.1])
    hφ hφ0
  rw [Finset.sum_filter] at key
  exact key

/-- A finite sum over the zeros up to height `U` of a conjugation-invariant function is twice
the sum over the zeros with positive imaginary part. -/
lemma sum_zeros_two_sided (U : ℝ) (F : ℂ → ℝ) (hconj : ∀ ρ : ℂ, F ((starRingEnd ℂ) ρ) = F ρ)
    (h0 : ∀ ρ ∈ (finite_zeros U).toFinset, ρ.im = 0 → F ρ = 0) :
    ∑ ρ ∈ (finite_zeros U).toFinset, F ρ =
      2 * ∑ ρ ∈ (finite_zeros U).toFinset, (if 0 < ρ.im then F ρ else 0) := by
  have hneg : ∑ ρ ∈ (finite_zeros U).toFinset, (if ρ.im < 0 then F ρ else 0) =
      ∑ ρ ∈ (finite_zeros U).toFinset, (if 0 < ρ.im then F ρ else 0) := by
    have hmem : ∀ ρ ∈ (finite_zeros U).toFinset,
        (starRingEnd ℂ) ρ ∈ (finite_zeros U).toFinset := by
      intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ ⊢
      exact ⟨zero_conj hρ.1, by simpa using hρ.2.1, by simpa using hρ.2.2.1,
        by simpa using hρ.2.2.2⟩
    refine Finset.sum_nbij' (fun ρ => (starRingEnd ℂ) ρ) (fun ρ => (starRingEnd ℂ) ρ)
      hmem hmem (fun ρ _ => by simp) (fun ρ _ => by simp) (fun ρ _ => ?_)
    simp [hconj]
  have hsplit : ∀ ρ ∈ (finite_zeros U).toFinset,
      F ρ = (if 0 < ρ.im then F ρ else 0) + (if ρ.im < 0 then F ρ else 0) := by
    intro ρ hρ
    rcases lt_trichotomy ρ.im 0 with h | h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h, h0 ρ hρ h]
    · simp [h, not_lt.mpr h.le]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hneg]
  ring

/-- Window sum, no power of `x`: from NT, for `100 ≤ T ≤ U`, weight `w ≤ φ` on `(T, U]`,
`φ` antitone and nonnegative on `[T, U]`. Both signs of `Im ρ`. -/
lemma window_sum_le (nt : H2) {T U : ℝ} (hT : 100 ≤ T) (hTU : T ≤ U) {w φ : ℝ → ℝ}
    (hφ : AntitoneOn φ (Set.Icc T U)) (hφ0 : ∀ t ∈ Set.Icc T U, 0 ≤ φ t)
    (hw : ∀ t, T < t → t ≤ U → 0 ≤ w t ∧ w t ≤ φ t) :
    (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      if T < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ U then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im|
      else 0) ≤
      2 * (2 * (0.137 * log T + 0.443 * log (log T) + 1.588) * φ T +
        ∫ t in T..U, φ t * (log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t))) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have e1 : (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      if T < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ U then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im|
      else 0) =
      ∑ ρ ∈ (finite_zeros U).toFinset, (fun ρ : ℂ => if T < |ρ.im| ∧ |ρ.im| ≤ U then
        (analyticOrderNatAt riemannZeta ρ : ℝ) * w |ρ.im| else 0) ρ :=
    tsum_zeros_eq_sum (fun ρ : ℂ => if T < |ρ.im| ∧ |ρ.im| ≤ U then
        (analyticOrderNatAt riemannZeta ρ : ℝ) * w |ρ.im| else 0) U
      (fun ρ hρ => by simp [not_le.mpr hρ])
  rw [e1, sum_zeros_two_sided U _ (fun ρ => by simp [mult_conj])
    (fun ρ _ h => by simp [h, not_lt.mpr hT0.le])]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (fun ρ hρ => ?_)).trans
    (upper_window_sum_le nt hT hTU hφ hφ0)) (by norm_num)
  rw [Set.Finite.mem_toFinset] at hρ
  by_cases h1 : 0 < ρ.im
  · have habs : |ρ.im| = ρ.im := abs_of_pos h1
    have hU : ρ.im ≤ U := habs ▸ hρ.2.2.2
    by_cases h2 : T < ρ.im
    · have h3 := hw ρ.im h2 hU
      simp only [h1, h2, hU, habs, if_true, and_self]
      exact mul_le_mul_of_nonneg_left h3.2 (Nat.cast_nonneg _)
    · simp [h1, h2, habs]
  · have h2 : ¬ T < ρ.im := fun h => h1 (hT0.trans h)
    simp [h1, h2]

/-- Tail sum, no power of `x`: `B` bounds the integrals `∫_T^U φ g` uniformly in `U`. -/
lemma tail_sum_le (nt : H2) {T : ℝ} (hT : 100 ≤ T) {w φ : ℝ → ℝ}
    (hφ : AntitoneOn φ (Set.Ici T)) (hφ0 : ∀ t ∈ Set.Ici T, 0 ≤ φ t)
    (hw : ∀ t, T < t → 0 ≤ w t ∧ w t ≤ φ t) {B : ℝ}
    (hB : ∀ U, T ≤ U →
      ∫ t in T..U, φ t * (log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t)) ≤ B) :
    Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      if T < |(ρ : ℂ).im| then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im|
      else 0) ∧
    (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      if T < |(ρ : ℂ).im| then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im|
      else 0) ≤
      2 * (2 * (0.137 * log T + 0.443 * log (log T) + 1.588) * φ T + B) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hnn : (0 : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} → ℝ) ≤
      (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
        if T < |(ρ : ℂ).im| then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im|
        else 0) := by
    intro ρ
    by_cases h : T < |(ρ : ℂ).im|
    · simp only [Pi.zero_apply, h, if_true]
      exact mul_nonneg (Nat.cast_nonneg _) (hw _ h).1
    · simp [h]
  have hfin : ∀ s : Finset {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      ∑ ρ ∈ s, (if T < |(ρ : ℂ).im| then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im|
        else 0) ≤
      2 * (2 * (0.137 * log T + 0.443 * log (log T) + 1.588) * φ T + B) := by
    intro s
    obtain ⟨U, hU⟩ : ∃ U : ℝ, U = T + ∑ ρ ∈ s, |(ρ : ℂ).im| := ⟨_, rfl⟩
    have hTU : T ≤ U := by
      rw [hU]
      have : 0 ≤ ∑ ρ ∈ s, |(ρ : ℂ).im| := Finset.sum_nonneg (fun ρ _ => abs_nonneg _)
      linarith
    have hsU : ∀ ρ ∈ s, |(ρ : ℂ).im| ≤ U := by
      intro ρ hρ
      rw [hU]
      have := Finset.single_le_sum
        (f := fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} => |(ρ : ℂ).im|)
        (fun ρ _ => abs_nonneg _) hρ
      linarith
    have hwin := window_sum_le nt hT hTU (w := w) (hφ.mono Set.Icc_subset_Ici_self)
      (fun t ht => hφ0 t ht.1) (fun t ht _ => hw t ht)
    have hsum : Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
        if T < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ U then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im|
        else 0) :=
      summable_zeros_of_bounded _ U (fun ρ hρ => by simp [not_le.mpr hρ])
    have hle := hsum.sum_le_tsum s (fun ρ _ => by
      by_cases h : T < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ U
      · simp only [h, and_self, if_true]
        exact mul_nonneg (Nat.cast_nonneg _) (hw _ h.1).1
      · simp [h])
    have heq : ∑ ρ ∈ s, (if T < |(ρ : ℂ).im| then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im|
        else 0) =
        ∑ ρ ∈ s, (if T < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ U then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im|
        else 0) :=
      Finset.sum_congr rfl (fun ρ hρ => by simp [hsU ρ hρ])
    rw [heq]
    have hBU := hB U hTU
    linarith
  exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩

/-- NT's counting sum over all of `ℂ` is the count over the zero subtype. -/
lemma count_bridge (T : ℝ) :
    (∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) =
      ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        if 0 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) else 0 := by
  rw [nt_count_eq (le_abs_self T)]
  exact (tsum_zeros_eq_sum (fun ρ : ℂ => if 0 < ρ.im ∧ ρ.im ≤ T then
      (analyticOrderNatAt riemannZeta ρ : ℝ) else 0) |T| (fun ρ hρ => by
    have h : ¬ (0 < ρ.im ∧ ρ.im ≤ T) := by
      rintro ⟨h1, h2⟩
      rw [abs_of_pos h1] at hρ
      linarith [le_abs_self T]
    simp [h])).symm

/-- The pair bound below the height of ZA: `x^(β-1) + x^(-β) = 2 x^(-1/2)`. -/
lemma pair_za {A : ℝ}
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ A →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    {x : ℝ} {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hA : |ρ.im| ≤ A) :
    x ^ (ρ.re - 1) + x ^ (-ρ.re) = 2 * x ^ (-(1/2 : ℝ)) := by
  rw [(za ρ hz h0 h1 hA).1, show (1/2 - 1 : ℝ) = -(1/2) by norm_num]
  ring

/-- The single-zero bound from the zero-free region. -/
lemma pow_le_cr {B R c : ℝ}
    (cr : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → B ≤ |ρ.im| →
      ρ.re ≤ 1 - 1 / (R * log (|ρ.im| / c)))
    {x : ℝ} (hx : 1 ≤ x) {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (hB : B ≤ |ρ.im|) :
    x ^ (ρ.re - 1) ≤ exp (-log x / (R * log (|ρ.im| / c))) := by
  have hx0 : 0 < x := by linarith
  have hcr := cr ρ hz h0 hB
  rw [rpow_def_of_pos hx0, exp_le_exp]
  calc log x * (ρ.re - 1) ≤ log x * (-(1 / (R * log (|ρ.im| / c)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (log_nonneg hx)
    _ = -log x / (R * log (|ρ.im| / c)) := by ring

/-- The pair bound in the zero-free region: `x^(β-1) + x^(-β)` is at most the zero-free-region
factor plus `x^(-1/2)` (the region applies to `ρ` and to `1 - conj ρ`). -/
lemma pair_cr {B R c : ℝ}
    (cr : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → B ≤ |ρ.im| →
      ρ.re ≤ 1 - 1 / (R * log (|ρ.im| / c)))
    {x : ℝ} (hx : 1 ≤ x) {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hB : B ≤ |ρ.im|) :
    x ^ (ρ.re - 1) + x ^ (-ρ.re) ≤ exp (-log x / (R * log (|ρ.im| / c))) + x ^ (-(1/2 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hcr := cr ρ hz h0 hB
  have hz' : riemannZeta (1 - (starRingEnd ℂ) ρ) = 0 :=
    zero_one_sub (zero_conj hz) (by simpa using h0) (by simpa using h1)
  have hcr' := cr (1 - (starRingEnd ℂ) ρ) hz' (by simpa using h1) (by simpa using hB)
  have hre : (1 - (starRingEnd ℂ) ρ).re = 1 - ρ.re := by simp
  have him : |(1 - (starRingEnd ℂ) ρ).im| = |ρ.im| := by simp
  rw [hre, him] at hcr'
  have e : exp (-log x / (R * log (|ρ.im| / c))) = x ^ (-(1 / (R * log (|ρ.im| / c)))) := by
    rw [rpow_def_of_pos hx0]
    congr 1
    ring
  rw [e]
  have a1 : x ^ (ρ.re - 1) ≤ x ^ (-(1 / (R * log (|ρ.im| / c)))) :=
    rpow_le_rpow_of_exponent_le hx (by linarith)
  have a2 : x ^ (-ρ.re) ≤ x ^ (-(1 / (R * log (|ρ.im| / c)))) :=
    rpow_le_rpow_of_exponent_le hx (by linarith)
  rcases le_total (1/2 : ℝ) ρ.re with h | h
  · have a3 : x ^ (-ρ.re) ≤ x ^ (-(1/2 : ℝ)) := rpow_le_rpow_of_exponent_le hx (by linarith)
    linarith
  · have a3 : x ^ (ρ.re - 1) ≤ x ^ (-(1/2 : ℝ)) := rpow_le_rpow_of_exponent_le hx (by linarith)
    linarith

/-- The pair bound with no information on the zero: `x^(β-1) + x^(-β) ≤ 1 + x^(-1/2)`. -/
lemma pair_trivial {x : ℝ} (hx : 1 ≤ x) {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    x ^ (ρ.re - 1) + x ^ (-ρ.re) ≤ 1 + x ^ (-(1/2 : ℝ)) := by
  have a1 : x ^ (ρ.re - 1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have a2 : x ^ (-ρ.re) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  rcases le_total (1/2 : ℝ) ρ.re with h | h
  · have a3 : x ^ (-ρ.re) ≤ x ^ (-(1/2 : ℝ)) := rpow_le_rpow_of_exponent_le hx (by linarith)
    linarith
  · have a3 : x ^ (ρ.re - 1) ≤ x ^ (-(1/2 : ℝ)) := rpow_le_rpow_of_exponent_le hx (by linarith)
    linarith

/-- Reduction of a tail sum with the power of `x` to sums without it. Zeros are paired by the
functional equation; below `A` the pair contributes `2 x^(-1/2)` (ZA), above `A` at most
`x^(-1/2)` plus the zero-free-region factor (CR). -/
lemma tail_pair_le {A B R c : ℝ} (hBA : B ≤ A) (hR : 0 < R) (hc : 0 < c) (hcA : c ≤ A)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ A →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (cr : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → B ≤ |ρ.im| →
      ρ.re ≤ 1 - 1 / (R * log (|ρ.im| / c)))
    {x : ℝ} (hx : 1 ≤ x) {T : ℝ} (hTA : T ≤ A) {w : ℝ → ℝ} (hw : ∀ t, T < t → 0 ≤ w t)
    (hs : Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      if T < |(ρ : ℂ).im| then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im|
      else 0)) :
    (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      if T < |(ρ : ℂ).im| then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * x ^ ((ρ : ℂ).re - 1) * w |(ρ : ℂ).im|
      else 0) ≤
      x ^ (-(1/2 : ℝ)) * (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        if T < |(ρ : ℂ).im| then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im|
        else 0) +
      1 / 2 * ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        if A < |(ρ : ℂ).im| then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
            (exp (-log x / (R * log (|(ρ : ℂ).im| / c))) * w |(ρ : ℂ).im|)
        else 0 := by
  have hx0 : 0 < x := by linarith
  obtain ⟨a, ha⟩ : ∃ a : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} → ℝ, ∀ ρ, a ρ =
      if T < |(ρ : ℂ).im| then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * x ^ ((ρ : ℂ).re - 1) * w |(ρ : ℂ).im|
      else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} → ℝ, ∀ ρ, b ρ =
      if T < |(ρ : ℂ).im| then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * x ^ (-(ρ : ℂ).re) * w |(ρ : ℂ).im|
      else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} → ℝ, ∀ ρ, p ρ =
      if T < |(ρ : ℂ).im| then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im|
      else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} → ℝ, ∀ ρ, q ρ =
      if A < |(ρ : ℂ).im| then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (exp (-log x / (R * log (|(ρ : ℂ).im| / c))) * w |(ρ : ℂ).im|)
      else 0 := ⟨_, fun _ => rfl⟩
  have ea : (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      if T < |(ρ : ℂ).im| then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * x ^ ((ρ : ℂ).re - 1) * w |(ρ : ℂ).im|
      else 0) = ∑' ρ, a ρ := tsum_congr (fun ρ => (ha ρ).symm)
  have ep : (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      if T < |(ρ : ℂ).im| then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im|
      else 0) = ∑' ρ, p ρ := tsum_congr (fun ρ => (hp ρ).symm)
  have eq : (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      if A < |(ρ : ℂ).im| then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (exp (-log x / (R * log (|(ρ : ℂ).im| / c))) * w |(ρ : ℂ).im|)
      else 0) = ∑' ρ, q ρ := tsum_congr (fun ρ => (hq ρ).symm)
  rw [ea, ep, eq]
  have hps : Summable p := hs.congr (fun ρ => (hp ρ).symm)
  have hp0 : ∀ ρ, 0 ≤ p ρ := by
    intro ρ
    rw [hp]
    split_ifs with h
    · exact mul_nonneg (Nat.cast_nonneg _) (hw _ h)
    · exact le_rfl
  have ha0 : ∀ ρ, 0 ≤ a ρ := by
    intro ρ
    rw [ha]
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg hx0.le _)) (hw _ h)
    · exact le_rfl
  have hb0 : ∀ ρ, 0 ≤ b ρ := by
    intro ρ
    rw [hb]
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg hx0.le _)) (hw _ h)
    · exact le_rfl
  have hap : ∀ ρ, a ρ ≤ p ρ := by
    intro ρ
    rw [ha, hp]
    split_ifs with h
    · have h1 : x ^ ((ρ : ℂ).re - 1) ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos hx (by linarith [ρ.2.2.2])
      have h2 := mul_le_mul_of_nonneg_left h1
        (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta (ρ : ℂ)))
      have h3 := mul_le_mul_of_nonneg_right h2 (hw _ h)
      linarith
    · exact le_rfl
  have hbp : ∀ ρ, b ρ ≤ p ρ := by
    intro ρ
    rw [hb, hp]
    split_ifs with h
    · have h1 : x ^ (-(ρ : ℂ).re) ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos hx (by linarith [ρ.2.2.1])
      have h2 := mul_le_mul_of_nonneg_left h1
        (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta (ρ : ℂ)))
      have h3 := mul_le_mul_of_nonneg_right h2 (hw _ h)
      linarith
    · exact le_rfl
  have hexp : ∀ ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, A < |(ρ : ℂ).im| →
      exp (-log x / (R * log (|(ρ : ℂ).im| / c))) ≤ 1 := by
    intro ρ h
    rw [exp_le_one_iff]
    have h1 : 0 ≤ log (|(ρ : ℂ).im| / c) :=
      log_nonneg (by rw [le_div_iff₀ hc]; linarith)
    have h2 : 0 ≤ log x := log_nonneg hx
    have h3 : 0 ≤ log x / (R * log (|(ρ : ℂ).im| / c)) := by positivity
    rw [neg_div]
    linarith
  have hq0 : ∀ ρ, 0 ≤ q ρ := by
    intro ρ
    rw [hq]
    split_ifs with h
    · exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (exp_pos _).le (hw _ (hTA.trans_lt h)))
    · exact le_rfl
  have hqp : ∀ ρ, q ρ ≤ p ρ := by
    intro ρ
    by_cases h : A < |(ρ : ℂ).im|
    · have hT : T < |(ρ : ℂ).im| := hTA.trans_lt h
      rw [hq, hp, if_pos h, if_pos hT]
      have h1 := mul_le_mul_of_nonneg_right (hexp ρ h) (hw _ hT)
      have h2 := mul_le_mul_of_nonneg_left h1
        (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta (ρ : ℂ)))
      linarith
    · rw [hq, if_neg h]
      exact hp0 ρ
  have has : Summable a := Summable.of_nonneg_of_le ha0 hap hps
  have hbs : Summable b := Summable.of_nonneg_of_le hb0 hbp hps
  have hqs : Summable q := Summable.of_nonneg_of_le hq0 hqp hps
  have hab : ∑' ρ, a ρ = ∑' ρ, b ρ := by
    have hrefl := tsum_zeros_reflect (fun r t => if T < |t| then x ^ (r - 1) * w |t| else 0)
    have e1 : ∀ ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, a ρ =
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (fun r t => if T < |t| then x ^ (r - 1) * w |t| else 0) (ρ : ℂ).re (ρ : ℂ).im := by
      intro ρ
      rw [ha]
      simp only []
      split_ifs <;> ring
    have e2 : ∀ ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, b ρ =
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (fun r t => if T < |t| then x ^ (r - 1) * w |t| else 0) (1 - (ρ : ℂ).re)
            (ρ : ℂ).im := by
      intro ρ
      rw [hb]
      simp only []
      rw [show (1 - (ρ : ℂ).re - 1) = -(ρ : ℂ).re by ring]
      split_ifs <;> ring
    rw [tsum_congr e1, tsum_congr e2]
    exact hrefl
  have hpt : ∀ ρ, a ρ + b ρ ≤ 2 * x ^ (-(1/2 : ℝ)) * p ρ + q ρ := by
    intro ρ
    by_cases hT : T < |(ρ : ℂ).im|
    · have hmw : 0 ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im| :=
        mul_nonneg (Nat.cast_nonneg _) (hw _ hT)
      by_cases hA : A < |(ρ : ℂ).im|
      · simp only [ha, hb, hp, hq, if_pos hT, if_pos hA]
        have hpair := pair_cr cr hx ρ.2.1 ρ.2.2.1 ρ.2.2.2 (hBA.trans hA.le)
        have h1 := mul_le_mul_of_nonneg_left hpair hmw
        have h2 : 0 ≤ x ^ (-(1/2 : ℝ)) := rpow_nonneg hx0.le _
        nlinarith [mul_nonneg hmw h2]
      · simp only [ha, hb, hp, hq, if_pos hT, if_neg hA]
        have hpair := pair_za za (x := x) ρ.2.1 ρ.2.2.1 ρ.2.2.2 (not_lt.mp hA)
        have h1 : (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * x ^ ((ρ : ℂ).re - 1) *
            w |(ρ : ℂ).im| +
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * x ^ (-(ρ : ℂ).re) * w |(ρ : ℂ).im| =
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * w |(ρ : ℂ).im| *
              (x ^ ((ρ : ℂ).re - 1) + x ^ (-(ρ : ℂ).re)) := by ring
        rw [h1, hpair]
        linarith
    · have h1 : a ρ = 0 := by rw [ha, if_neg hT]
      have h2 : b ρ = 0 := by rw [hb, if_neg hT]
      have h3 : p ρ = 0 := by rw [hp, if_neg hT]
      rw [h1, h2, h3]
      linarith [hq0 ρ]
  have hsum : ∑' ρ, (a ρ + b ρ) ≤ ∑' ρ, (2 * x ^ (-(1/2 : ℝ)) * p ρ + q ρ) :=
    (has.add hbs).tsum_le_tsum hpt ((hps.mul_left _).add hqs)
  rw [has.tsum_add hbs, (hps.mul_left _).tsum_add hqs, tsum_mul_left, ← hab] at hsum
  linarith

lemma hundred_div_two_pi_le : 100 / (2 * π) ≤ 15.916 := by
  rw [div_le_iff₀ (by positivity)]
  have := pi_gt_d4
  linarith

lemma log_hundred_div_two_pi_le : log (100 / (2 * π)) ≤ 2.7675 := by
  have h1 : log (100 / (2 * π)) = log 16 + log (100 / (2 * π) / 16) := by
    rw [← log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have h2 : log (16 : ℝ) = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    norm_num
  have h3 : log (100 / (2 * π) / 16) ≤ 100 / (2 * π) / 16 - 1 :=
    log_le_sub_one_of_pos (by positivity)
  have h4 := hundred_div_two_pi_le
  have h5 := log_two_lt_d9
  rw [h1, h2]
  linarith

lemma log_hundred_le : log (100 : ℝ) ≤ 4.6334 := by
  have h1 : log (100 : ℝ) = log 128 + log (100 / 128) := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 : log (128 : ℝ) = 7 * log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, log_pow]
    norm_num
  have h3 : log (100 / 128 : ℝ) ≤ 100 / 128 - 1 := log_le_sub_one_of_pos (by norm_num)
  have h5 := log_two_lt_d9
  rw [h1, h2]
  linarith

lemma rosser_error_hundred_le : 0.137 * log 100 + 0.443 * log (log 100) + 1.588 ≤ 2.9072 := by
  have h1 := log_hundred_le
  have h0 := log_hundred_lower
  have h2 : log (log 100) ≤ log 4.6334 := log_le_log (by linarith) h1
  have h3 : log (4.6334 : ℝ) = log 4 + log (4.6334 / 4) := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have h5 : log (4.6334 / 4 : ℝ) ≤ 4.6334 / 4 - 1 := log_le_sub_one_of_pos (by norm_num)
  have h6 := log_two_lt_d9
  linarith

/-- From NT: at most 62 zeros, with multiplicity, up to height 100 (both signs). The hypothesis
`hreal` (no real zero in the strip) follows from ZA. -/
lemma low_count (nt : H2)
    (hreal : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ 0) :
    (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      if |(ρ : ℂ).im| ≤ 100 then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) else 0) ≤ 62 := by
  have e1 : (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      if |(ρ : ℂ).im| ≤ 100 then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) else 0) =
      ∑ ρ ∈ (finite_zeros 100).toFinset, (fun ρ : ℂ => if |ρ.im| ≤ 100 then
        (analyticOrderNatAt riemannZeta ρ : ℝ) else 0) ρ :=
    tsum_zeros_eq_sum (fun ρ : ℂ => if |ρ.im| ≤ 100 then
        (analyticOrderNatAt riemannZeta ρ : ℝ) else 0) 100
      (fun ρ hρ => by simp [not_le.mpr hρ])
  rw [e1, sum_zeros_two_sided 100 _ (fun ρ => by simp [mult_conj])
    (fun ρ hρ h => by
      rw [Set.Finite.mem_toFinset] at hρ
      exact absurd h (hreal ρ hρ.1 hρ.2.1 hρ.2.2.1))]
  have e2 : ∑ ρ ∈ (finite_zeros 100).toFinset,
      (if 0 < ρ.im then (fun ρ : ℂ => if |ρ.im| ≤ 100 then
        (analyticOrderNatAt riemannZeta ρ : ℝ) else 0) ρ else 0) =
      ∑ ρ ∈ (finite_zeros 100).toFinset,
        if 0 < ρ.im ∧ ρ.im ≤ 100 then (analyticOrderNatAt riemannZeta ρ : ℝ) else 0 := by
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    by_cases h : 0 < ρ.im
    · simp [h, abs_of_pos h]
    · simp [h]
  rw [e2]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ∑ ρ ∈ (finite_zeros 100).toFinset,
      if 0 < ρ.im ∧ ρ.im ≤ 100 then analyticOrderNatAt riemannZeta ρ else 0 := ⟨_, rfl⟩
  have hcast : (n : ℝ) = ∑ ρ ∈ (finite_zeros 100).toFinset,
      if 0 < ρ.im ∧ ρ.im ≤ 100 then (analyticOrderNatAt riemannZeta ρ : ℝ) else 0 := by
    rw [hn]
    push_cast
    rfl
  rw [← hcast]
  have hlt : (n : ℝ) < 32 := by
    rw [hcast, ← nt_count_eq le_rfl]
    have h1 := (abs_lt.mp (nt 100 le_rfl)).2
    have h2 := rosser_error_hundred_le
    have h3 := hundred_div_two_pi_le
    have h4 := log_hundred_div_two_pi_le
    have h5 : (0 : ℝ) < 100 / (2 * π) := by positivity
    have h6 : 100 / (2 * π) * log (100 / (2 * π)) ≤ 100 / (2 * π) * 2.7675 :=
      mul_le_mul_of_nonneg_left h4 h5.le
    nlinarith
  have hle : n ≤ 31 := by
    have : n < 32 := by exact_mod_cast hlt
    omega
  have hle' : (n : ℝ) ≤ 31 := by exact_mod_cast hle
  linarith

/-- Low zeros: from NT and ZA (height `A ≥ 100`), with weight `w ≤ φ`, `φ` antitone on `[14, 100]`. -/
lemma low_sum_le (nt : H2) {A : ℝ} (hA : 100 ≤ A)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ A →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    {x : ℝ} (hx : 0 < x) {w φ : ℝ → ℝ} (hφ : AntitoneOn φ (Set.Icc 14 100)) (hφ0 : 0 ≤ φ 14)
    (hw : ∀ t, 14 < t → t ≤ 100 → 0 ≤ w t ∧ w t ≤ φ t) :
    (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      if |(ρ : ℂ).im| ≤ 100 then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * x ^ ((ρ : ℂ).re - 1) * w |(ρ : ℂ).im|
      else 0) ≤ x ^ (-(1/2 : ℝ)) * (62 * φ 14) := by
  have hx12 : 0 ≤ x ^ (-(1/2 : ℝ)) := rpow_nonneg hx.le _
  have hreal : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ 0 := by
    intro ρ hz h0 h1 him
    have h := (za ρ hz h0 h1 (by rw [him, abs_zero]; linarith)).2
    rw [him, abs_zero] at h
    linarith
  have hcount := low_count nt hreal
  have hs1 : Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      if |(ρ : ℂ).im| ≤ 100 then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * x ^ ((ρ : ℂ).re - 1) * w |(ρ : ℂ).im|
      else 0) :=
    summable_zeros_of_bounded _ 100 (fun ρ hρ => by simp [not_le.mpr hρ])
  have hs2 : Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      if |(ρ : ℂ).im| ≤ 100 then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) else 0) :=
    summable_zeros_of_bounded _ 100 (fun ρ hρ => by simp [not_le.mpr hρ])
  have hpt : ∀ ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      (if |(ρ : ℂ).im| ≤ 100 then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * x ^ ((ρ : ℂ).re - 1) * w |(ρ : ℂ).im|
      else 0) ≤
      (if |(ρ : ℂ).im| ≤ 100 then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) else 0) *
        (x ^ (-(1/2 : ℝ)) * φ 14) := by
    intro ρ
    by_cases h : |(ρ : ℂ).im| ≤ 100
    · obtain ⟨hre, h14⟩ := za ρ ρ.2.1 ρ.2.2.1 ρ.2.2.2 (h.trans hA)
      simp only [h, if_true]
      rw [hre, show (1/2 - 1 : ℝ) = -(1/2) by norm_num, mul_assoc]
      have hwφ := (hw _ h14 h).2
      have hφ14 : φ |(ρ : ℂ).im| ≤ φ 14 := hφ ⟨le_rfl, by norm_num⟩ ⟨h14.le, h⟩ h14.le
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hwφ.trans hφ14) hx12) (Nat.cast_nonneg _)
    · simp [h]
  calc (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      if |(ρ : ℂ).im| ≤ 100 then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * x ^ ((ρ : ℂ).re - 1) * w |(ρ : ℂ).im|
      else 0)
      ≤ ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        (if |(ρ : ℂ).im| ≤ 100 then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) else 0) *
          (x ^ (-(1/2 : ℝ)) * φ 14) := hs1.tsum_le_tsum hpt (hs2.mul_right _)
    _ = (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        if |(ρ : ℂ).im| ≤ 100 then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) else 0) *
          (x ^ (-(1/2 : ℝ)) * φ 14) := tsum_mul_right
    _ ≤ 62 * (x ^ (-(1/2 : ℝ)) * φ 14) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg hx12 hφ0)
    _ = x ^ (-(1/2 : ℝ)) * (62 * φ 14) := by ring

/-- The sum of `mult / γ^2` over all zeros (the remainder of the smoothing lemma) is at most `2/5`. -/
lemma sum_inv_sq_le (nt : H2) {A : ℝ} (hA : 100 ≤ A)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ A →
      ρ.re = 1/2 ∧ 14 < |ρ.im|) :
    Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2) ∧
    (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2) ≤ 2 / 5 := by
  have hreal : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ 0 := by
    intro ρ hz h0 h1 him
    have h := (za ρ hz h0 h1 (by rw [him, abs_zero]; linarith)).2
    rw [him, abs_zero] at h
    linarith
  have hcount := low_count nt hreal
  have hanti := antitoneOn_mul_rpow_neg (T := 100) (c := 1) (q := 1 + 1)
    (by norm_num) (by norm_num) (by norm_num)
  have htail := tail_sum_le nt (T := 100) le_rfl (w := fun t : ℝ => 1 / t ^ 2)
    (φ := fun t : ℝ => 1 * t ^ (-((1 : ℝ) + 1))) hanti.1 hanti.2
    (fun t ht => ⟨by positivity, le_of_eq (by
      have ht0 : (0 : ℝ) < t := by linarith
      rw [one_mul, rpow_neg ht0.le, show ((1 : ℝ) + 1) = 2 by norm_num, rpow_two, one_div])⟩)
    (B := 1 * ((log (100 / (2 * π)) / 1 + 1 / (1 : ℝ) ^ 2) * (100 : ℝ) ^ (-(1 : ℝ)) / (2 * π) +
      0.234 / (1 + 1) * (100 : ℝ) ^ (-((1 : ℝ) + 1))))
    (fun U hU => integral_rpow_density_le_tail le_rfl hU (by norm_num) (by norm_num))
  obtain ⟨hts, htl⟩ := htail
  have hs2 : Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      if |(ρ : ℂ).im| ≤ 100 then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) else 0) :=
    summable_zeros_of_bounded _ 100 (fun ρ hρ => by simp [not_le.mpr hρ])
  have hs1 : Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      if |(ρ : ℂ).im| ≤ 100 then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2 else 0) :=
    summable_zeros_of_bounded _ 100 (fun ρ hρ => by simp [not_le.mpr hρ])
  have hsplit : ∀ ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      (if |(ρ : ℂ).im| ≤ 100 then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2 else 0) +
      (if 100 < |(ρ : ℂ).im| then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (fun t : ℝ => 1 / t ^ 2) |(ρ : ℂ).im|
      else 0) = (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2 := by
    intro ρ
    by_cases h : |(ρ : ℂ).im| ≤ 100
    · simp [h, not_lt.mpr h]
    · simp only [h, not_le.mp h, if_false, if_true, zero_add, sq_abs]
      ring
  have hlow : (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      if |(ρ : ℂ).im| ≤ 100 then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2 else 0) ≤ 62 / 196 := by
    have hpt : ∀ ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        (if |(ρ : ℂ).im| ≤ 100 then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2 else 0) ≤
        (if |(ρ : ℂ).im| ≤ 100 then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) else 0) *
          (1 / 196) := by
      intro ρ
      by_cases h : |(ρ : ℂ).im| ≤ 100
      · obtain ⟨_, h14⟩ := za ρ ρ.2.1 ρ.2.2.1 ρ.2.2.2 (h.trans hA)
        simp only [h, if_true]
        have hsq : (196 : ℝ) ≤ (ρ : ℂ).im ^ 2 := by
          rw [← sq_abs]
          nlinarith
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by norm_num) hsq) (Nat.cast_nonneg _)
      · simp [h]
    calc _ ≤ ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          (if |(ρ : ℂ).im| ≤ 100 then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) else 0) *
            (1 / 196) := hs1.tsum_le_tsum hpt (hs2.mul_right _)
      _ = (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          if |(ρ : ℂ).im| ≤ 100 then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) else 0) *
            (1 / 196) := tsum_mul_right
      _ ≤ 62 * (1 / 196) := mul_le_mul_of_nonneg_right hcount (by norm_num)
      _ = 62 / 196 := by ring
  refine ⟨(hs1.add hts).congr hsplit, ?_⟩
  rw [← tsum_congr hsplit, hs1.tsum_add hts]
  have h100a : (100 : ℝ) ^ (-(1 : ℝ)) = 1 / 100 := by
    rw [rpow_neg_one]
    norm_num
  have h100b : (100 : ℝ) ^ (-((1 : ℝ) + 1)) = 1 / 10000 := by
    rw [rpow_neg (by norm_num), show ((1 : ℝ) + 1) = 2 by norm_num, rpow_two]
    norm_num
  rw [h100a, h100b] at htl
  have hE := rosser_error_hundred_le
  have hL := log_hundred_div_two_pi_le
  have hL0 := log_div_two_pi_nonneg (t := 100) le_rfl
  have hpi : (6.283 : ℝ) ≤ 2 * π := by
    have := pi_gt_d4
    linarith
  have hB : (log (100 / (2 * π)) + 1) * (1 / 100) / (2 * π) ≤ 0.006 := by
    have h1 : (log (100 / (2 * π)) + 1) * (1 / 100) ≤ 0.037675 := by linarith
    have h2 : (0 : ℝ) ≤ (log (100 / (2 * π)) + 1) * (1 / 100) := by positivity
    calc _ ≤ (log (100 / (2 * π)) + 1) * (1 / 100) / 6.283 :=
          div_le_div_of_nonneg_left h2 (by norm_num) hpi
      _ ≤ 0.037675 / 6.283 := div_le_div_of_nonneg_right h1 (by norm_num)
      _ ≤ 0.006 := by norm_num
  norm_num at htl hlow ⊢
  linarith

/-- The zero sum of the smoothing lemma, reduced to the zero-free-region part. With `T₀ = 2/δ`:
low zeros give `62/14`, the window `(100, T₀]` with weight `1/γ` and the tail beyond `T₀` with
weight `T₀^m/γ^(m+1)` give the two brackets, all with the factor `x^(-1/2)`; what is left is the
sum over `|γ| > A` with the zero-free-region factor, one sign (the factor `1/2`). -/
lemma zero_sum_le (nt : H2) {A B R c : ℝ} (hA : 100 ≤ A) (hBA : B ≤ A) (hR : 0 < R)
    (hc : 0 < c) (hcA : c ≤ A)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ A →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (cr : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → B ≤ |ρ.im| →
      ρ.re ≤ 1 - 1 / (R * log (|ρ.im| / c)))
    {x δ : ℝ} {m : ℕ} (hx : 1 ≤ x) (hm : 1 ≤ m) (hδ : 0 < δ) (hδ100 : 100 ≤ 2 / δ)
    (hS : Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * x ^ ((ρ : ℂ).re - 1) *
        min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1)))) :
    (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * x ^ ((ρ : ℂ).re - 1) *
        min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1))) ≤
      x ^ (-(1/2 : ℝ)) * (62 / 14 +
        2 * (2 * (0.137 * log 100 + 0.443 * log (log 100) + 1.588) / 100 +
          ((log (2 / δ / (2 * π)) ^ 2 - log (100 / (2 * π)) ^ 2) / (4 * π) +
            0.234 * (1 / 100 - δ / 2))) +
        2 * (2 * (0.137 * log (2 / δ) + 0.443 * log (log (2 / δ)) + 1.588) * (δ / 2) +
          ((log (2 / δ / (2 * π)) / m + 1 / (m : ℝ) ^ 2) / (2 * π) +
            0.234 / ((m : ℝ) + 1) * (δ / 2)))) +
      1 / 2 * ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        if A < |(ρ : ℂ).im| then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
            (exp (-log x / (R * log (|(ρ : ℂ).im| / c))) *
              min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1)))
        else 0 := by
  have hx0 : 0 < x := by linarith
  have hT0pos : (0 : ℝ) < 2 / δ := by positivity
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hX : 0 ≤ x ^ (-(1/2 : ℝ)) := rpow_nonneg hx0.le _
  have hw0 : ∀ t : ℝ, 0 < t → 0 ≤ min (1 / t) ((2/δ)^m / t^(m+1)) :=
    fun t ht => le_min (by positivity) (by positivity)
  have hw2 : ∀ t : ℝ, 0 < t →
      min (1 / t) ((2/δ)^m / t^(m+1)) ≤ (2/δ)^m * t ^ (-((m : ℝ) + 1)) := by
    intro t ht
    refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [rpow_neg ht.le, ← Nat.cast_add_one, rpow_natCast, div_eq_mul_inv]
  have hinv : ∀ a b : ℝ, 0 < a → a ≤ b → AntitoneOn (fun t : ℝ => 1 / t) (Set.Icc a b) :=
    fun a b ha _ s hs t _ hst => one_div_le_one_div_of_le (ha.trans_le hs.1) hst
  -- the split at height 100 and the low zeros
  have hsplit := tsum_zeros_split_low hS 100
  have hlow := low_sum_le nt hA za hx0 (w := fun t : ℝ => min (1 / t) ((2/δ)^m / t^(m+1)))
    (φ := fun t : ℝ => 1 / t) (hinv 14 100 (by norm_num) (by norm_num)) (by norm_num)
    (fun t h14 _ => ⟨hw0 t (by linarith), min_le_left _ _⟩)
  -- summability of the sum without the power of `x`, and the pairing
  have hanti := antitoneOn_mul_rpow_neg (T := 100) (c := (2/δ)^m) (q := (m : ℝ) + 1)
    (by norm_num) (by positivity) (by positivity)
  have htail100 := tail_sum_le nt (T := 100) le_rfl
    (w := fun t : ℝ => min (1 / t) ((2/δ)^m / t^(m+1)))
    (φ := fun t : ℝ => (2/δ)^m * t ^ (-((m : ℝ) + 1))) hanti.1 hanti.2
    (fun t ht => ⟨hw0 t (by linarith), hw2 t (by linarith)⟩)
    (fun U hU => integral_rpow_density_le_tail le_rfl hU (by positivity) hmpos)
  have hpair := tail_pair_le hBA hR hc hcA za cr hx (T := 100) hA
    (w := fun t : ℝ => min (1 / t) ((2/δ)^m / t^(m+1))) (fun t ht => hw0 t (by linarith))
    htail100.1
  -- the sum without the power of `x`: window `(100, 2/δ]` and tail
  have hPsplit := tsum_zeros_split_tail
    (f := fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1))) hδ100 htail100.1
  have hwin := window_sum_le nt (T := 100) (U := 2 / δ) le_rfl hδ100
    (w := fun t : ℝ => min (1 / t) ((2/δ)^m / t^(m+1))) (φ := fun t : ℝ => 1 / t)
    (hinv 100 (2 / δ) (by norm_num) hδ100)
    (fun t ht => by have : (0 : ℝ) < t := by linarith [ht.1]
                    positivity)
    (fun t ht _ => ⟨hw0 t (by linarith), min_le_left _ _⟩)
  have hint1 := integral_inv_density_le (T := 100) (U := 2 / δ) (c := 1) le_rfl hδ100
    (by norm_num)
  have hanti2 := antitoneOn_mul_rpow_neg (T := 2 / δ) (c := (2/δ)^m) (q := (m : ℝ) + 1)
    hT0pos (by positivity) (by positivity)
  have htl := tail_sum_le nt (T := 2 / δ) hδ100
    (w := fun t : ℝ => min (1 / t) ((2/δ)^m / t^(m+1)))
    (φ := fun t : ℝ => (2/δ)^m * t ^ (-((m : ℝ) + 1))) hanti2.1 hanti2.2
    (fun t ht => ⟨hw0 t (by linarith), hw2 t (by linarith)⟩)
    (fun U hU => integral_rpow_density_le_tail hδ100 hU (by positivity) hmpos)
  have e1 : (2/δ)^m * (2/δ) ^ (-(m : ℝ)) = 1 := by
    rw [rpow_neg hT0pos.le, rpow_natCast]
    exact mul_inv_cancel₀ (by positivity)
  have e2 : (2/δ)^m * (2/δ) ^ (-((m : ℝ) + 1)) = δ / 2 := by
    rw [rpow_neg hT0pos.le, ← Nat.cast_add_one, rpow_natCast, pow_succ]
    field_simp
  have e3 : 1 / (2 / δ) = δ / 2 := by field_simp
  have hB : (2/δ)^m * ((log (2 / δ / (2 * π)) / m + 1 / (m : ℝ) ^ 2) * (2/δ) ^ (-(m : ℝ)) /
      (2 * π) + 0.234 / ((m : ℝ) + 1) * (2/δ) ^ (-((m : ℝ) + 1))) =
      (log (2 / δ / (2 * π)) / m + 1 / (m : ℝ) ^ 2) / (2 * π) +
        0.234 / ((m : ℝ) + 1) * (δ / 2) := by
    calc _ = (log (2 / δ / (2 * π)) / m + 1 / (m : ℝ) ^ 2) *
          ((2/δ)^m * (2/δ) ^ (-(m : ℝ))) / (2 * π) +
          0.234 / ((m : ℝ) + 1) * ((2/δ)^m * (2/δ) ^ (-((m : ℝ) + 1))) := by ring
      _ = _ := by rw [e1, e2]; ring
  obtain ⟨htl1, htl2⟩ := htl
  rw [hB, e2] at htl2
  rw [e3] at hint1
  have hP := hPsplit
  have hXP := mul_le_mul_of_nonneg_left
    (show (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        if 100 < |(ρ : ℂ).im| then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
            min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1))
        else 0) ≤
      2 * (2 * (0.137 * log 100 + 0.443 * log (log 100) + 1.588) / 100 +
          ((log (2 / δ / (2 * π)) ^ 2 - log (100 / (2 * π)) ^ 2) / (4 * π) +
            0.234 * (1 / 100 - δ / 2))) +
        2 * (2 * (0.137 * log (2 / δ) + 0.443 * log (log (2 / δ)) + 1.588) * (δ / 2) +
          ((log (2 / δ / (2 * π)) / m + 1 / (m : ℝ) ^ 2) / (2 * π) +
            0.234 / ((m : ℝ) + 1) * (δ / 2))) by
      rw [hP]
      linarith) hX
  rw [hsplit]
  linarith


/- ## The bridge from Brun-Titchmarsh to psi on short intervals

`psi_le_of_bt` bounds `ψ(u) - ψ(x₀)` for real `x₀ ≤ u` from the prime-count bound on natural
intervals, with the sieve level `z` free. `bt_bridge_row` is the row form with `z = x₀^(1-τ)`,
uniform in `x₀ ≥ exp b`. `hbt_of_bt` is the hypothesis `hbt` of the two-sided smoothing lemma.
Everything is proved from Mathlib and `psi_sub_theta_le` above. -/

/-- From Brun-Titchmarsh to psi on a real interval, sieve level `z` free: primes in `(x₀, u]`
weigh at most `log u` each, the floors cost three more integers, and the prime powers cost at
most `4 √u`. -/
lemma psi_le_of_bt
    (bt : ∀ x t : ℕ, 2 ≤ t → ∀ z : ℝ, 1 < z →
      (Nat.primeCounting x : ℝ) - Nat.primeCounting (x - t) ≤
        z + (2 * t / Real.log z + 5 * z * (1 + Real.log z) ^ 3))
    {z x₀ u : ℝ} (hz : 1 < z) (hxu : x₀ ≤ u) (hu : 100000000 ≤ u) :
    Chebyshev.psi u ≤ Chebyshev.psi x₀ +
      log u * (z + (2 * (u - x₀ + 3) / log z + 5 * z * (1 + log z) ^ 3)) + 4 * √u := by
  have hu0 : 0 ≤ u := by linarith
  have hlogu : 0 ≤ log u := log_nonneg (by linarith)
  have hlogz : 0 < log z := log_pos hz
  have hMN : ⌊x₀⌋₊ ≤ ⌊u⌋₊ := Nat.floor_le_floor hxu
  have h1 := psi_sub_theta_le hu
  have h2 := Chebyshev.theta_le_psi x₀
  have hsub : Nat.primesLE ⌊x₀⌋₊ ⊆ Nat.primesLE ⌊u⌋₊ := Nat.primesLE_mono hMN
  have h3 : Chebyshev.theta u - Chebyshev.theta x₀ ≤
      log u * ((Nat.primeCounting ⌊u⌋₊ : ℝ) - Nat.primeCounting ⌊x₀⌋₊) := by
    rw [Chebyshev.theta_eq_sum_primesLE u, Chebyshev.theta_eq_sum_primesLE x₀,
      ← Finset.sum_sdiff hsub]
    have hc : ((Nat.primesLE ⌊u⌋₊ \ Nat.primesLE ⌊x₀⌋₊).card : ℝ) =
        (Nat.primeCounting ⌊u⌋₊ : ℝ) - Nat.primeCounting ⌊x₀⌋₊ := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
        Nat.primesLE_card_eq_primeCounting, Nat.cast_sub (Nat.monotone_primeCounting hMN)]
    have hs : ∑ p ∈ Nat.primesLE ⌊u⌋₊ \ Nat.primesLE ⌊x₀⌋₊, log (p : ℝ) ≤
        (Nat.primesLE ⌊u⌋₊ \ Nat.primesLE ⌊x₀⌋₊).card • log u := by
      apply Finset.sum_le_card_nsmul
      intro p hp
      have hp' := (Finset.mem_sdiff.mp hp).1
      have hpN : p ≤ ⌊u⌋₊ := Nat.le_of_mem_primesLE hp'
      have hp0 : 0 < p := (Nat.prime_of_mem_primesLE hp').pos
      exact log_le_log (by exact_mod_cast hp0) ((Nat.cast_le.mpr hpN).trans (Nat.floor_le hu0))
    rw [nsmul_eq_mul, hc] at hs
    linarith [mul_comm (log u) ((Nat.primeCounting ⌊u⌋₊ : ℝ) - Nat.primeCounting ⌊x₀⌋₊)]
  have h4 : (Nat.primeCounting ⌊u⌋₊ : ℝ) - Nat.primeCounting ⌊x₀⌋₊ ≤
      z + (2 * (u - x₀ + 3) / log z + 5 * z * (1 + log z) ^ 3) := by
    have hb := bt ⌊u⌋₊ (max (⌊u⌋₊ - ⌊x₀⌋₊) 2) (le_max_right _ _) z hz
    have hmono : (Nat.primeCounting (⌊u⌋₊ - max (⌊u⌋₊ - ⌊x₀⌋₊) 2) : ℝ) ≤
        Nat.primeCounting ⌊x₀⌋₊ := by
      exact_mod_cast Nat.monotone_primeCounting (by omega)
    have ht : ((max (⌊u⌋₊ - ⌊x₀⌋₊) 2 : ℕ) : ℝ) ≤ u - x₀ + 3 := by
      have ht1 : max (⌊u⌋₊ - ⌊x₀⌋₊) 2 ≤ (⌊u⌋₊ - ⌊x₀⌋₊) + 2 := by omega
      have ht2 : ((max (⌊u⌋₊ - ⌊x₀⌋₊) 2 : ℕ) : ℝ) ≤ ((⌊u⌋₊ - ⌊x₀⌋₊ : ℕ) : ℝ) + 2 := by
        exact_mod_cast ht1
      rw [Nat.cast_sub hMN] at ht2
      have ha := Nat.floor_le hu0
      have hb' := Nat.lt_floor_add_one x₀
      linarith
    have hdiv : 2 * ((max (⌊u⌋₊ - ⌊x₀⌋₊) 2 : ℕ) : ℝ) / log z ≤ 2 * (u - x₀ + 3) / log z :=
      div_le_div_of_nonneg_right (by linarith) hlogz.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hlogu
  linarith

/-- The row form, with sieve level `z = x₀^(1-τ)`, uniform in `x₀ ≥ exp b`. -/
lemma bt_bridge_row
    (bt : ∀ x t : ℕ, 2 ≤ t → ∀ z : ℝ, 1 < z →
      (Nat.primeCounting x : ℝ) - Nat.primeCounting (x - t) ≤
        z + (2 * t / Real.log z + 5 * z * (1 + Real.log z) ^ 3))
    {τ b x₀ u : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/2) (hb : 100 ≤ b) (hτb : 5 ≤ τ * b)
    (hx : exp b ≤ x₀) (hxu : x₀ ≤ u) (hu : u ≤ (1 + 1/1000) * x₀) :
    Chebyshev.psi u ≤ Chebyshev.psi x₀ + 2 / (1 - τ) * (1 + 1 / (500 * b)) * (u - x₀)
      + x₀ * (8 * (1 + b) ^ 4 * exp (-(τ * b)) + 5 * exp (-(b / 2))) := by
  have hx0 : 0 < x₀ := (exp_pos b).trans_le hx
  have hb0 : 0 < b := by linarith
  have h1τ : 0 < 1 - τ := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = log x₀ := ⟨_, rfl⟩
  have hbL : b ≤ L := hL ▸ (le_log_iff_exp_le hx0).mpr hx
  have hL0 : 0 < L := by linarith
  have hx8 : (100000000 : ℝ) ≤ x₀ := by
    have h1 : (2 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    have h2 : (2 : ℝ) ^ 100 ≤ exp 1 ^ 100 := pow_le_pow_left₀ (by norm_num) h1 100
    rw [← exp_nat_mul] at h2
    have h3 : (100000000 : ℝ) ≤ 2 ^ 100 := by norm_num
    have h4 : exp ((100 : ℕ) * 1) ≤ exp b := exp_le_exp.mpr (by push_cast; linarith)
    exact h3.trans (h2.trans (h4.trans hx))
  have hx1 : 1 < x₀ := by linarith
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ, z = x₀ ^ (1 - τ) := ⟨_, rfl⟩
  have hz1 : 1 < z := hzdef ▸ one_lt_rpow hx1 h1τ
  have hz0 : 0 < z := by linarith
  have hlogz : log z = (1 - τ) * L := by rw [hzdef, log_rpow hx0, hL]
  have hzx : z = x₀ * exp (-(τ * L)) := by
    rw [hzdef, rpow_def_of_pos hx0, hL,
      show log x₀ * (1 - τ) = log x₀ + -(τ * log x₀) by ring, exp_add, exp_log hx0]
  have hu8 : (100000000 : ℝ) ≤ u := hx8.trans hxu
  have hu0 : 0 < u := by linarith
  have key := psi_le_of_bt bt hz1 hxu hu8
  rw [hlogz] at key
  have hlogu : log u ≤ L + 1/1000 := by
    have h1 : log u ≤ log ((1 + 1/1000) * x₀) := log_le_log hu0 hu
    rw [log_mul (by norm_num) hx0.ne', ← hL] at h1
    have h2 : log (1 + 1/1000 : ℝ) ≤ 1/1000 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1/1000 by norm_num)
      linarith
    linarith
  have hlogu0 : 0 ≤ log u := log_nonneg (by linarith)
  -- the main term
  have eA : log u * (2 * (u - x₀ + 3) / ((1 - τ) * L)) =
      2 / (1 - τ) * (log u / L) * (u - x₀) + 2 / (1 - τ) * (log u / L) * 3 := by
    field_simp
  have hr1 : log u / L ≤ 1 + 1 / (500 * b) := by
    rw [div_le_iff₀ hL0]
    have h : 1 / 500 ≤ 1 / (500 * b) * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hr0 : 0 ≤ log u / L := div_nonneg hlogu0 hL0.le
  have hc4 : 2 / (1 - τ) ≤ 4 := by
    rw [div_le_iff₀ h1τ]
    linarith
  have hc0 : 0 ≤ 2 / (1 - τ) := by positivity
  have hr2 : log u / L ≤ 1 + 1/50000 := by
    have h : 1 / (500 * b) ≤ 1 / 50000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hA : 2 / (1 - τ) * (log u / L) * (u - x₀) ≤
      2 / (1 - τ) * (1 + 1 / (500 * b)) * (u - x₀) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1 hc0) (by linarith)
  have hC1 : 2 / (1 - τ) * (log u / L) * 3 ≤ 12.1 := by
    have h := mul_le_mul hc4 hr2 hr0 (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  -- the sieve's second term
  have hB1 : z + 5 * z * (1 + (1 - τ) * L) ^ 3 ≤ 6 * z * (1 + L) ^ 3 := by
    have h1 : (1 + (1 - τ) * L) ^ 3 ≤ (1 + L) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    have h2 : (1 : ℝ) ≤ (1 + L) ^ 3 := one_le_pow₀ (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 5 * z)
    have h4 := mul_le_mul_of_nonneg_left h2 hz0.le
    linarith
  have hB2 : log u * (z + 5 * z * (1 + (1 - τ) * L) ^ 3) ≤ (1 + L) * (6 * z * (1 + L) ^ 3) :=
    mul_le_mul (by linarith) hB1 (by positivity) (by linarith)
  have hB3 : z * (1 + L) ^ 4 ≤ x₀ * ((1 + b) ^ 4 * exp (-(τ * b))) := by
    have hb1 : 0 < 1 + b := by linarith
    have hs : 1 + L ≤ (1 + b) * exp ((L - b) / (1 + b)) := by
      have h := add_one_le_exp ((L - b) / (1 + b))
      calc 1 + L = (1 + b) * ((L - b) / (1 + b) + 1) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h hb1.le
    have hp : (1 + L) ^ 4 ≤ (1 + b) ^ 4 * exp (4 * ((L - b) / (1 + b))) := by
      have h := pow_le_pow_left₀ (by linarith) hs 4
      rw [mul_pow, ← exp_nat_mul] at h
      simpa using h
    have he : exp (4 * ((L - b) / (1 + b))) * exp (-(τ * L)) ≤ exp (-(τ * b)) := by
      rw [← exp_add, exp_le_exp]
      have h : 4 * ((L - b) / (1 + b)) ≤ τ * (L - b) := by
        rw [← mul_div_assoc, div_le_iff₀ hb1]
        nlinarith
      linarith
    rw [hzx]
    calc x₀ * exp (-(τ * L)) * (1 + L) ^ 4
        ≤ x₀ * exp (-(τ * L)) * ((1 + b) ^ 4 * exp (4 * ((L - b) / (1 + b)))) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = x₀ * ((1 + b) ^ 4 * (exp (4 * ((L - b) / (1 + b))) * exp (-(τ * L)))) := by ring
      _ ≤ x₀ * ((1 + b) ^ 4 * exp (-(τ * b))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) hx0.le
  -- the leftovers
  have hsq : √u ≤ 1.001 * √x₀ := by
    have h1 : √u ≤ √((1 + 1/1000) * x₀) := sqrt_le_sqrt hu
    rw [sqrt_mul (by norm_num)] at h1
    have h2 : √(1 + 1/1000 : ℝ) ≤ 1.001 := by
      rw [sqrt_le_left (by norm_num)]
      norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 (sqrt_nonneg x₀)
    linarith
  have hsx : (10000 : ℝ) ≤ √x₀ := by
    have h : √(100000000 : ℝ) = 10000 := by
      rw [show (100000000 : ℝ) = 10000 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [← h]
    exact sqrt_le_sqrt hx8
  have hsxe : √x₀ ≤ x₀ * exp (-(b / 2)) := by
    have h1 : exp (b / 2) ≤ √x₀ := by
      rw [exp_half]
      exact sqrt_le_sqrt hx
    have h2 : exp (b / 2) * exp (-(b / 2)) = 1 := by
      rw [← exp_add]
      simp
    calc √x₀ = √x₀ * (exp (b / 2) * exp (-(b / 2))) := by rw [h2, mul_one]
      _ ≤ √x₀ * (√x₀ * exp (-(b / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (exp_pos _).le)
            (sqrt_nonneg _)
      _ = x₀ * exp (-(b / 2)) := by rw [← mul_assoc, mul_self_sqrt hx0.le]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = x₀ * ((1 + b) ^ 4 * exp (-(τ * b))) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = x₀ * exp (-(b / 2)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hgoal : x₀ * (8 * (1 + b) ^ 4 * exp (-(τ * b)) + 5 * exp (-(b / 2))) = 8 * P + 5 * Q := by
    rw [hP, hQ]
    ring
  rw [hgoal]
  rw [← hP] at hB3
  rw [← hQ] at hsxe
  have e0 : log u * (z + (2 * (u - x₀ + 3) / ((1 - τ) * L) + 5 * z * (1 + (1 - τ) * L) ^ 3)) =
      log u * (2 * (u - x₀ + 3) / ((1 - τ) * L)) +
        log u * (z + 5 * z * (1 + (1 - τ) * L) ^ 3) := by ring
  have hB4 : (1 + L) * (6 * z * (1 + L) ^ 3) = 6 * (z * (1 + L) ^ 4) := by ring
  rw [e0, eA] at key
  linarith

/-- The hypothesis `hbt` of the two-sided smoothing lemma, with
`c = 2/(1-τ)·(1 + 1/(500 b))` and `e = x₀·(8 (1+b)^4 e^(-τ b) + 5 e^(-b/2))`,
`x₀ = y (1 - m δ / 2)` the centre of the window. -/
lemma hbt_of_bt
    (bt : ∀ x t : ℕ, 2 ≤ t → ∀ z : ℝ, 1 < z →
      (Nat.primeCounting x : ℝ) - Nat.primeCounting (x - t) ≤
        z + (2 * t / Real.log z + 5 * z * (1 + Real.log z) ^ 3))
    {τ b y δ : ℝ} {m : ℕ} (hτ : 0 < τ) (hτ' : τ ≤ 1/2) (hb : 100 ≤ b) (hτb : 5 ≤ τ * b)
    (hδ : 0 ≤ δ) (hmδ : m * δ ≤ 1/1001) (hx : exp b ≤ y * (1 - m * δ / 2)) :
    0 ≤ 2 / (1 - τ) * (1 + 1 / (500 * b)) ∧
    ∀ u : ℝ, y * (1 - m * δ) ≤ u → u ≤ y →
      Chebyshev.psi u ≤ Chebyshev.psi (y * (1 - m * δ / 2)) +
        2 / (1 - τ) * (1 + 1 / (500 * b)) * max (u - y * (1 - m * δ / 2)) 0 +
        y * (1 - m * δ / 2) * (8 * (1 + b) ^ 4 * exp (-(τ * b)) + 5 * exp (-(b / 2))) := by
  have h1τ : 0 < 1 - τ := by linarith
  have hb0 : 0 < b := by linarith
  have hc : 0 ≤ 2 / (1 - τ) * (1 + 1 / (500 * b)) := by positivity
  refine ⟨hc, fun u _ hu2 => ?_⟩
  have hmδ0 : 0 ≤ (m : ℝ) * δ := by positivity
  have hfac : 0 < 1 - m * δ / 2 := by linarith
  have hx0' : 0 < y * (1 - m * δ / 2) := (exp_pos b).trans_le hx
  have hy0 : 0 < y := by
    by_contra hneg
    have h := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hfac.le
    linarith
  have hy : y ≤ (1 + 1/1000) * (y * (1 - m * δ / 2)) := by
    have h := mul_le_mul_of_nonneg_left hmδ hy0.le
    nlinarith
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = y * (1 - m * δ / 2) := ⟨_, rfl⟩
  rw [← hx₀] at hx hy ⊢
  have hx0 : 0 < x₀ := (exp_pos b).trans_le hx
  have hE : 0 ≤ x₀ * (8 * (1 + b) ^ 4 * exp (-(τ * b)) + 5 * exp (-(b / 2))) := by positivity
  rcases le_total u x₀ with h | h
  · rw [max_eq_right (by linarith), mul_zero]
    have := Chebyshev.psi_mono h
    linarith
  · rw [max_eq_left (by linarith)]
    exact bt_bridge_row bt hτ hτ' hb hτb hx h (hu2.trans hy)


/- ## The tail for large x, `x ≥ exp 10000`

`psi_tail` is the closed-form lemma `main` uses above the last row of the table. With `L = log x`,
`m = 2` and `δ = 1/(4 L^2)` (so the cutoff is `2/δ = 8 L^2`): the smoothing loss is `x/(4 L^2)`;
the zeros above `15000000` cost at most `x/(4 L^2)` (`pt_high_le`: the zero-free-region factor is at
most `exp (-2 √(L/R)) * |γ|/4`, the weight at most `(2/δ)^2/|γ|^3`, and the tail sum of `|γ|^(-2)`
is bounded by `tail_sum_le` and `integral_rpow_density_le_tail`); everything else carries a factor
`√x` and is far below `x/(2 L^2)`. All other `pt_*` lemmas are internal. No definitions. -/

/-- `100 (u - 4) ≤ exp u` for `u ≥ 5`. -/
lemma pt_exp_lower {u : ℝ} (hu : 5 ≤ u) : 100 * (u - 4) ≤ exp u := by
  have h5 : (100 : ℝ) ≤ exp 5 := by
    have h := Real.exp_one_gt_d9
    have h2 : exp 5 = exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc (100 : ℝ) ≤ 2.7 ^ 5 := by norm_num
      _ ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  have h1 : exp u = exp 5 * exp (u - 5) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : (u - 5) + 1 ≤ exp (u - 5) := Real.add_one_le_exp _
  rw [h1]
  calc 100 * (u - 4) ≤ exp 5 * (u - 4) := mul_le_mul_of_nonneg_right h5 (by linarith)
    _ ≤ exp 5 * exp (u - 5) := mul_le_mul_of_nonneg_left (by linarith) (exp_pos 5).le

/-- `(2 s)^12 ≤ exp (2 s)` for `s ≥ 32`. -/
lemma pt_exp_two_mul {s : ℝ} (hs : 32 ≤ s) : (2 * s) ^ 12 ≤ exp (2 * s) := by
  have h1 : exp (2 * s) = exp (s / 6) ^ 12 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 := pt_exp_lower (u := s / 6) (by linarith)
  rw [h1]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 12

/-- `(4 L)^6 ≤ exp (L / 2)` for `L ≥ 10000`. -/
lemma pt_exp_half {L : ℝ} (hL : 10000 ≤ L) : (4 * L) ^ 6 ≤ exp (L / 2) := by
  have h1 : exp (L / 2) = exp (L / 12) ^ 6 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 := pt_exp_lower (u := L / 12) (by linarith)
  rw [h1]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 6

/-- Tangent bound for the zero-free-region factor: `exp (-L/(R v)) ≤ exp (-2 √(L/R)) * exp v`. -/
lemma pt_tangent {L R v : ℝ} (hL : 0 ≤ L) (hR : 0 < R) (hv : 0 < v) :
    exp (-L / (R * v)) ≤ exp (-(2 * √(L / R))) * exp v := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs : √(L / R) ^ 2 = L / R := Real.sq_sqrt (div_nonneg hL hR.le)
  have h1 : -L / (R * v) = -(√(L / R) ^ 2 / v) := by rw [hs]; field_simp
  rw [h1]
  have h2 : 0 ≤ (√(L / R) - v) ^ 2 / v := by positivity
  have h3 : (√(L / R) - v) ^ 2 / v = √(L / R) ^ 2 / v - 2 * √(L / R) + v := by
    field_simp; ring
  linarith

/-- The weight of a zero above height 4, times the zero-free-region factor, is at most a multiple
of `t^(-2)`. -/
lemma pt_weight_le {L T t : ℝ} (hL : 0 ≤ L) (ht : 4 < t) :
    exp (-L / (193/20 * log (t / 4))) * min (1 / t) (T ^ 2 / t ^ (2 + 1))
      ≤ exp (-(2 * √(L / (193/20)))) * T ^ 2 / 4 * t ^ (-((1 : ℝ) + 1)) := by
  have ht0 : 0 < t := by linarith
  have hv : 0 < log (t / 4) := Real.log_pos (by linarith)
  have h1 := pt_tangent hL (by norm_num : (0 : ℝ) < 193/20) hv
  rw [Real.exp_log (by positivity)] at h1
  have h2 : min (1 / t) (T ^ 2 / t ^ (2 + 1)) ≤ T ^ 2 / t ^ (2 + 1) := min_le_right _ _
  have h3 : t ^ (-((1 : ℝ) + 1)) = (t ^ 2)⁻¹ := by
    rw [Real.rpow_neg ht0.le, show ((1 : ℝ) + 1) = 2 by norm_num, Real.rpow_two]
  have h4 : (0 : ℝ) ≤ T ^ 2 / t ^ (2 + 1) := by positivity
  calc exp (-L / (193/20 * log (t / 4))) * min (1 / t) (T ^ 2 / t ^ (2 + 1))
      ≤ (exp (-(2 * √(L / (193/20)))) * (t / 4)) * (T ^ 2 / t ^ (2 + 1)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = exp (-(2 * √(L / (193/20)))) * T ^ 2 / 4 * t ^ (-((1 : ℝ) + 1)) := by
        rw [h3]; field_simp; ring

/-- `log 15000000 ≤ 17`. -/
lemma pt_log_A : log (15000000 : ℝ) ≤ 17 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have h2 : exp 17 = exp 1 ^ 17 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (15000000 : ℝ) ≤ 2.7 ^ 17 := by norm_num
    _ ≤ exp 1 ^ 17 := pow_le_pow_left₀ (by norm_num) (by linarith) 17

/-- The numerical value of the tail bound at height `15000000` for the weight `t^(-2)`. -/
lemma pt_num :
    2 * (2 * (0.137 * log 15000000 + 0.443 * log (log 15000000) + 1.588) *
          (15000000 : ℝ) ^ (-((1 : ℝ) + 1)) +
        ((log (15000000 / (2 * π)) / 1 + 1 / (1 : ℝ) ^ 2) * (15000000 : ℝ) ^ (-(1 : ℝ)) / (2 * π) +
          0.234 / ((1 : ℝ) + 1) * (15000000 : ℝ) ^ (-((1 : ℝ) + 1)))) ≤ 8 / 15000000 := by
  have hlogA := pt_log_A
  have hlogA0 : 0 < log (15000000 : ℝ) := Real.log_pos (by norm_num)
  have hll : log (log (15000000 : ℝ)) ≤ 17 := by
    have := Real.log_le_sub_one_of_pos hlogA0
    linarith
  have hπ := Real.pi_gt_three
  have hl2 : log (15000000 / (2 * π)) ≤ 17 := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hlogA
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have ha1 : (15000000 : ℝ) ^ (-(1 : ℝ)) = 1 / 15000000 := by
    rw [Real.rpow_neg_one]; norm_num
  have ha2 : (15000000 : ℝ) ^ (-((1 : ℝ) + 1)) = 1 / 15000000 ^ 2 := by
    rw [Real.rpow_neg (by norm_num), show ((1 : ℝ) + 1) = 2 by norm_num, Real.rpow_two]
    norm_num
  rw [ha1, ha2]
  have hE : 0.137 * log 15000000 + 0.443 * log (log 15000000) + 1.588 ≤ 12 := by linarith
  have h1 : (log (15000000 / (2 * π)) / 1 + 1 / (1 : ℝ) ^ 2) * (1 / 15000000) / (2 * π)
      ≤ 3 / 15000000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : 2 * (0.137 * log 15000000 + 0.443 * log (log 15000000) + 1.588) *
      (1 / (15000000 : ℝ) ^ 2) ≤ 2 * 12 * (1 / (15000000 : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  norm_num at h1 h2 ⊢
  linarith

/-- The sum over the zeros above `15000000` with the zero-free-region factor and the weight of the
smoothing lemma for `m = 2` and cutoff `T`. -/
lemma pt_high_le (nt : H2) {L T : ℝ} (hL : 0 ≤ L) :
    (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        if 15000000 < |(ρ : ℂ).im| then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
            (exp (-L / (193/20 * log (|(ρ : ℂ).im| / 4))) *
              min (1 / |(ρ : ℂ).im|) (T ^ 2 / |(ρ : ℂ).im| ^ (2 + 1)))
        else 0) ≤ exp (-(2 * √(L / (193/20)))) * T ^ 2 / 4 * (8 / 15000000) := by
  have hc : 0 ≤ exp (-(2 * √(L / (193/20)))) * T ^ 2 / 4 := by positivity
  obtain ⟨hφ, hφ0⟩ := antitoneOn_mul_rpow_neg (T := 15000000)
    (c := exp (-(2 * √(L / (193/20)))) * T ^ 2 / 4) (q := (1 : ℝ) + 1) (by norm_num) hc
    (by norm_num)
  have key := (tail_sum_le nt (T := 15000000) (by norm_num)
    (w := fun t => exp (-L / (193/20 * log (t / 4))) * min (1 / t) (T ^ 2 / t ^ (2 + 1)))
    (φ := fun t => exp (-(2 * √(L / (193/20)))) * T ^ 2 / 4 * t ^ (-((1 : ℝ) + 1))) hφ hφ0
    (fun t ht => by
      have ht0 : 0 < t := by linarith
      exact ⟨by positivity, pt_weight_le hL (by linarith)⟩)
    (fun U hU => integral_rpow_density_le_tail (p := 1) (by norm_num) hU hc (by norm_num))).2
  refine key.trans ?_
  have h := mul_le_mul_of_nonneg_left pt_num hc
  refine le_trans (le_of_eq ?_) h
  ring

/-- The bracket of the zeros on the line, for the cutoff `2/δ = 8 L^2`, `m = 2`. -/
lemma pt_low_le {L δ : ℝ} (hL : 10000 ≤ L) (hT : 2 / δ = 8 * L ^ 2) :
    62 / 14 +
        2 * (2 * (0.137 * log 100 + 0.443 * log (log 100) + 1.588) / 100 +
          ((log (2 / δ / (2 * π)) ^ 2 - log (100 / (2 * π)) ^ 2) / (4 * π) +
            0.234 * (1 / 100 - δ / 2))) +
        2 * (2 * (0.137 * log (2 / δ) + 0.443 * log (log (2 / δ)) + 1.588) * (δ / 2) +
          ((log (2 / δ / (2 * π)) / ((2 : ℕ) : ℝ) + 1 / (((2 : ℕ) : ℝ)) ^ 2) / (2 * π) +
            0.234 / ((((2 : ℕ) : ℝ)) + 1) * (δ / 2))) ≤ 200 * L ^ 4 := by
  have hL2 : (100000000 : ℝ) ≤ L ^ 2 := by nlinarith
  have hL4 : (100000000 : ℝ) * L ^ 2 ≤ L ^ 4 := by nlinarith
  have hT0 : (0 : ℝ) < 8 * L ^ 2 := by positivity
  have hδ2 : δ / 2 = 1 / (8 * L ^ 2) := by
    have hδ0 : δ ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hT
      linarith
    have : δ = 2 / (8 * L ^ 2) := by
      rw [← hT]; field_simp
    rw [this]; field_simp
  rw [hT, hδ2]
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_le_four
  have hd0 : 0 ≤ 1 / (8 * L ^ 2) := by positivity
  have hd1 : 1 / (8 * L ^ 2) ≤ 1 := by
    rw [div_le_one hT0]; linarith
  -- the logarithms
  have hℓ0 : 0 ≤ log (8 * L ^ 2 / (2 * π)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hℓ1 : log (8 * L ^ 2 / (2 * π)) ≤ 8 * L ^ 2 := by
    refine le_trans (Real.log_le_log (by positivity) ?_) (Real.log_le_self hT0.le)
    exact div_le_self hT0.le (by linarith)
  have hd : log (8 * L ^ 2) ≤ 8 * L ^ 2 := Real.log_le_self hT0.le
  have hdpos : 0 < log (8 * L ^ 2) := Real.log_pos (by linarith)
  have hdd : log (log (8 * L ^ 2)) ≤ 8 * L ^ 2 :=
    (Real.log_le_self hdpos.le).trans hd
  have hE100 := rosser_error_hundred_le
  -- the pieces
  have p2 : (log (8 * L ^ 2 / (2 * π)) ^ 2 - log (100 / (2 * π)) ^ 2) / (4 * π) ≤ 64 * L ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : log (8 * L ^ 2 / (2 * π)) ^ 2 ≤ (8 * L ^ 2) ^ 2 := pow_le_pow_left₀ hℓ0 hℓ1 2
    have h2 : 0 ≤ log (100 / (2 * π)) ^ 2 := sq_nonneg _
    have h3 : (0 : ℝ) ≤ L ^ 4 := by positivity
    nlinarith
  have p4 : (0.137 * log (8 * L ^ 2) + 0.443 * log (log (8 * L ^ 2)) + 1.588) * (1 / (8 * L ^ 2))
      ≤ 1 := by
    rw [mul_one_div, div_le_one hT0]
    linarith
  have p5 : (log (8 * L ^ 2 / (2 * π)) / ((2 : ℕ) : ℝ) + 1 / (((2 : ℕ) : ℝ)) ^ 2) / (2 * π)
      ≤ 8 * L ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  push_cast at p5 ⊢
  nlinarith

/-- The zeros above the height of ZA cost at most `1/(4 L^2)`. -/
lemma pt_half_le {L δ : ℝ} (hL : 10000 ≤ L) (hT : 2 / δ = 8 * L ^ 2) :
    1 / 2 * (exp (-(2 * √(L / (193/20)))) * (2 / δ) ^ 2 / 4 * (8 / 15000000))
      ≤ 1 / (4 * L ^ 2) := by
  have hL2pos : (0 : ℝ) < L ^ 2 := by nlinarith
  have hs32 : 32 ≤ √(L / (193/20)) := by
    rw [Real.le_sqrt' (by norm_num)]
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have he := pt_exp_two_mul hs32
  have hsq : √(L / (193/20)) ^ 2 = L / (193/20) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by norm_num))
  have hE2 : exp (-(2 * √(L / (193/20)))) * L ^ 6 ≤ (193/20) ^ 6 / 4096 := by
    have h12 : (2 * √(L / (193/20))) ^ 12 = 4096 * L ^ 6 / (193/20) ^ 6 := by
      rw [mul_pow, show (12 : ℕ) = 2 * 6 by norm_num, pow_mul √(L / (193/20)), hsq, div_pow]
      ring
    rw [h12] at he
    have hinv : exp (-(2 * √(L / (193/20)))) * exp (2 * √(L / (193/20))) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos := exp_pos (-(2 * √(L / (193/20))))
    have h1 : exp (-(2 * √(L / (193/20)))) * (4096 * L ^ 6 / (193/20) ^ 6) ≤ 1 := by
      rw [← hinv]
      exact mul_le_mul_of_nonneg_left he hpos.le
    rw [le_div_iff₀ (by norm_num)]
    have h2 : exp (-(2 * √(L / (193/20)))) * (4096 * L ^ 6 / (193/20) ^ 6)
        = exp (-(2 * √(L / (193/20)))) * L ^ 6 * 4096 / (193/20) ^ 6 := by ring
    rw [h2, div_le_iff₀ (by norm_num)] at h1
    linarith
  rw [hT, le_div_iff₀ (by linarith)]
  have h3 : 1 / 2 * (exp (-(2 * √(L / (193/20)))) * (8 * L ^ 2) ^ 2 / 4 * (8 / 15000000))
      * (4 * L ^ 2)
      = exp (-(2 * √(L / (193/20)))) * L ^ 6 * (256 / 15000000) := by ring
  rw [h3]
  have h4 : ((193 : ℝ)/20) ^ 6 / 4096 * (256 / 15000000) ≤ 1 := by norm_num
  have h5 := mul_le_mul_of_nonneg_right hE2 (by norm_num : (0 : ℝ) ≤ 256 / 15000000)
  linarith

/-- The terms that carry a factor `√x` are far below `x/(2 L^2)`. -/
lemma pt_fin {L r : ℝ} (hL : 10000 ≤ L) (hr : (4 * L) ^ 6 ≤ r) :
    (r * (200 * L ^ 4) + 4 * r + 5 + 6 * L ^ 2) * (2 * L ^ 2) ≤ r * r := by
  have hL2 : (100000000 : ℝ) ≤ L ^ 2 := by nlinarith
  have hr1 : (1 : ℝ) ≤ r := by
    have : (1 : ℝ) ≤ (4 * L) ^ 6 := one_le_pow₀ (by linarith)
    linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hL4 : (100000000 : ℝ) * L ^ 2 ≤ L ^ 4 := by nlinarith
  have hL6 : (4 * L) ^ 6 = 4096 * L ^ 4 * L ^ 2 := by ring
  rw [hL6] at hr
  have e1 : (5 : ℝ) ≤ 5 * r := by linarith
  have e2 : 6 * L ^ 2 ≤ 6 * L ^ 2 * r := le_mul_of_one_le_right (by positivity) hr1
  have e3 : r * (200 * L ^ 4 + 9 + 6 * L ^ 2) ≤ r * (1024 * L ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hr0
  have e4 : (r * (200 * L ^ 4) + 4 * r + 5 + 6 * L ^ 2) ≤ r * (1024 * L ^ 4) := by
    have : r * (200 * L ^ 4 + 9 + 6 * L ^ 2)
        = r * (200 * L ^ 4) + 4 * r + 5 * r + 6 * L ^ 2 * r := by ring
    linarith
  calc (r * (200 * L ^ 4) + 4 * r + 5 + 6 * L ^ 2) * (2 * L ^ 2)
      ≤ r * (1024 * L ^ 4) * (2 * L ^ 2) :=
        mul_le_mul_of_nonneg_right e4 (by positivity)
    _ = r * (2048 * L ^ 4 * L ^ 2) := by ring
    _ ≤ r * r := mul_le_mul_of_nonneg_left (by linarith) hr0

/-- The arithmetic of the tail: the smoothing inequality `t`, the reduction `z` of the zero sum,
and the bounds for its parts give the claim. The sums are abstract reals here. -/
lemma pt_combine {x L δ S S2 LOW HIGH P : ℝ} (hx : exp 10000 ≤ x) (hLx : L = log x)
    (hδdef : δ = 1 / (4 * L ^ 2))
    (t : x * (1 - ((2 : ℕ) : ℝ) * δ / 2) - x * S - (3 + 5 * S2 + 3 / (2 * δ * x)) ≤ P)
    (z : S ≤ x ^ (-(1 / 2 : ℝ)) * LOW + 1 / 2 * HIGH) (s : S2 ≤ 2 / 5)
    (hlow : LOW ≤ 200 * L ^ 4)
    (hhigh : HIGH ≤ exp (-(2 * √(L / (193/20)))) * (2 / δ) ^ 2 / 4 * (8 / 15000000)) :
    x - x / L ^ 2 + 4 * √x ≤ P := by
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos _) hx
  have hL : 10000 ≤ L := by
    have := Real.log_le_log (exp_pos _) hx
    rw [Real.log_exp] at this
    rw [hLx]; exact this
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (10000 : ℝ)
    linarith
  have hL2pos : (0 : ℝ) < L ^ 2 := by nlinarith
  have hLne : L ≠ 0 := by
    intro h0; rw [h0] at hL; norm_num at hL
  have hT : 2 / δ = 8 * L ^ 2 := by rw [hδdef]; field_simp; ring
  have hhalf := pt_half_le hL hT
  -- everything in terms of `r = √x`
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = √x := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hrdef]; exact Real.sqrt_pos.mpr hx0
  have hxr : x = r * r := by rw [hrdef, Real.mul_self_sqrt hx0.le]
  have hxm : x ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, hrdef]
  have hr : (4 * L) ^ 6 ≤ r := by
    have := pt_exp_half hL
    rwa [hLx, Real.exp_half, Real.exp_log hx0, ← hrdef, ← hLx] at this
  rw [← hrdef]
  rw [hxm] at z
  -- the sum over the zeros, times `x`
  have hxr' : x * r⁻¹ = r := by rw [hxr]; field_simp
  have hxsum : x * (r⁻¹ * (200 * L ^ 4) + 1 / (4 * L ^ 2))
      = r * (200 * L ^ 4) + x / (4 * L ^ 2) := by
    rw [mul_add, ← mul_assoc, hxr']; ring
  have hh2 := (mul_le_mul_of_nonneg_left hhigh (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hhalf
  have hz1 := z.trans (add_le_add (mul_le_mul_of_nonneg_left hlow (inv_pos.mpr hr0).le) hh2)
  have hz2 := mul_le_mul_of_nonneg_left hz1 hx0.le
  rw [hxsum] at hz2
  -- the remaining terms
  have hrem : 3 / (2 * δ * x) ≤ 6 * L ^ 2 := by
    have h6 : 3 / (2 * δ * x) = 6 * L ^ 2 / x := by
      rw [hδdef]; field_simp; ring
    rw [h6, div_le_iff₀ hx0]
    exact le_mul_of_one_le_right (by positivity) hx1
  have hloss : x * (1 - ((2 : ℕ) : ℝ) * δ / 2) = x - x / (4 * L ^ 2) := by
    rw [hδdef]; push_cast; ring
  rw [hloss] at t
  have hfin : r * (200 * L ^ 4) + 4 * r + 5 + 6 * L ^ 2 ≤ x / (2 * L ^ 2) := by
    rw [le_div_iff₀ (by linarith), hxr]
    exact pt_fin hL hr
  have hsplit : x / L ^ 2 = x / (4 * L ^ 2) + x / (4 * L ^ 2) + x / (2 * L ^ 2) := by
    ring
  rw [hsplit]
  linarith

/-- The lower bound for `psi` above `exp 10000`. -/
lemma psi_tail (h1 : H1) (h2 : H2)
    (h3 : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (h4 : H4) {x : ℝ} (hx : exp 10000 ≤ x) :
    x - x / (log x) ^ 2 + 4 * √x ≤ Chebyshev.psi x := by
  have hL : 10000 ≤ log x := by
    have := Real.log_le_log (exp_pos _) hx
    rwa [Real.log_exp] at this
  have hx2 : 2 ≤ x := by
    have := Real.add_one_le_exp (10000 : ℝ)
    linarith
  have hL2 : (100000000 : ℝ) ≤ log x ^ 2 := by nlinarith
  have hL2pos : (0 : ℝ) < log x ^ 2 := by linarith
  -- the step `δ = 1/(4 L^2)`, so that the cutoff `2/δ` is `8 L^2`
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (4 * log x ^ 2) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact one_div_pos.mpr (by linarith)
  have hT : 2 / δ = 8 * log x ^ 2 := by rw [hδdef, div_div_eq_mul_div, div_one]; ring
  have hmδ : ((2 : ℕ) : ℝ) * δ ≤ 1 / 2 := by
    rw [hδdef]; push_cast
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hδ100 : 100 ≤ 2 / δ := by rw [hT]; linarith
  -- smoothing, and the reduction of the zero sum
  have h := psi_smoothing h1 (sm_low_of_za h3) 2 (by norm_num) x δ hx2 hδ hmδ
  have z := zero_sum_le h2 (A := 15000000) (B := 1000000) (R := 193/20) (c := 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3 h4.1 (by linarith : (1 : ℝ) ≤ x)
    (m := 2) (by norm_num) hδ hδ100 h.2.1
  exact pt_combine hx rfl hδdef h.2.2 z (sum_inv_sq_le h2 (A := 15000000) (by norm_num) h3).2
    (pt_low_le hL hT) (pt_high_le h2 (L := log x) (T := 2 / δ) (by linarith))

/- ## Rows from 10^8 to exp 10000 and the assembly

Each row proves the psi bound on one interval of log x from a smoothing lemma with one choice of
(m, δ), the zero sums above, and rational bounds for the few exponentials and logarithms involved. -/

section PsiAssembly

/-- Lower bound for `exp q` from `exp 1 > 2.7182818283` and the Taylor polynomial. -/
lemma pa_exp_lb (n : ℕ) {f q r : ℝ} (hq : (n : ℝ) + f ≤ q) (hf : 0 ≤ f)
    (hr : r ≤ 2.7182818283 ^ n * (1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24)) : r ≤ exp q := by
  have h1 : (2.7182818283 : ℝ) ^ n ≤ exp n := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
  have h2 : 1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24 ≤ exp f := by
    have := Real.sum_le_exp_of_nonneg hf 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith
  have h3 : (0 : ℝ) ≤ 1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24 := by positivity
  calc r ≤ 2.7182818283 ^ n * (1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24) := hr
    _ ≤ exp n * exp f := mul_le_mul h1 h2 h3 (exp_pos _).le
    _ = exp (n + f) := (Real.exp_add _ _).symm
    _ ≤ exp q := Real.exp_le_exp.mpr hq

/-- Upper bound for `exp (-q)`. -/
lemma pa_exp_neg_ub (n : ℕ) {f q r : ℝ} (hq : (n : ℝ) + f ≤ q) (hf : 0 ≤ f) (hr0 : 0 < r)
    (hr : 1 ≤ r * (2.7182818283 ^ n * (1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24))) :
    exp (-q) ≤ r := by
  have h := pa_exp_lb n hq hf (r := 1 / r) (by
    rw [div_le_iff₀ hr0]; linarith)
  rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) hr0]
  simpa using h

/-- The tangent bound for the zero-free factor: `L/(R v) + κ v ≥ c₂` when `c₂² R ≤ 4 κ b`, `b ≤ L`. -/
lemma pa_tangent {R b L κ c2 v : ℝ} (hR : 0 < R) (hb : 0 ≤ b) (hL : b ≤ L) (hκ : 0 ≤ κ)
    (hc2 : 0 ≤ c2) (hc : c2 ^ 2 * R ≤ 4 * κ * b) (hv : 0 < v) :
    -L / (R * v) ≤ -c2 + κ * v := by
  have hRv : 0 < R * v := mul_pos hR hv
  rw [div_le_iff₀ hRv]
  rcases hκ.eq_or_lt with h0 | hpos
  · subst h0
    have : c2 ^ 2 * R ≤ 0 := by simpa using hc
    have hc0 : c2 = 0 := by
      by_contra hne
      have : 0 < c2 ^ 2 * R := mul_pos (by positivity) hR
      linarith
    subst hc0
    simp
    linarith
  · have hsq : 0 ≤ R * (c2 - 2 * κ * v) ^ 2 := mul_nonneg hR.le (sq_nonneg _)
    have key : 0 ≤ 4 * κ * (L + (-c2 + κ * v) * (R * v)) := by nlinarith
    have : 0 ≤ L + (-c2 + κ * v) * (R * v) := by
      by_contra hneg
      push Not at hneg
      have : 4 * κ * (L + (-c2 + κ * v) * (R * v)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hneg
      linarith
    linarith

/-- Zeros above `A` when `2/δ ≤ A` is not needed: the zero-free factor is bounded by a power of the
ordinate, and the remaining sum is a tail of a pure power. -/
lemma pa_high_A (nt : H2) {A R s : ℝ} (hA : 100 ≤ A) (hR : 0 < R) (hs : 0 < s) (hsA : s ≤ A)
    {x b κ c2 δ : ℝ} {m : ℕ} (hδ : 0 < δ) (hx : exp b ≤ x) (hb : 0 ≤ b) (hκ : 0 ≤ κ)
    (hκm : κ < m) (hc2 : 0 ≤ c2) (hc : c2 ^ 2 * R ≤ 4 * κ * b) :
    (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      if A < |(ρ : ℂ).im| then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (exp (-log x / (R * log (|(ρ : ℂ).im| / s))) *
            min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1)))
      else 0) ≤
      2 * (2 * (0.137 * log A + 0.443 * log (log A) + 1.588) *
          (exp (-c2) * s ^ (-κ) * (2/δ)^m * A ^ (-((m - κ) + 1))) +
        exp (-c2) * s ^ (-κ) * (2/δ)^m *
          ((log (A / (2 * π)) / (m - κ) + 1 / (m - κ) ^ 2) * A ^ (-(m - κ)) / (2 * π) +
            0.234 / ((m - κ) + 1) * A ^ (-((m - κ) + 1)))) := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hp : (0 : ℝ) < m - κ := by linarith
  have hC : (0 : ℝ) ≤ exp (-c2) * s ^ (-κ) * (2/δ)^m := by positivity
  have hanti := antitoneOn_mul_rpow_neg (T := A) (c := exp (-c2) * s ^ (-κ) * (2/δ)^m)
    (q := (m - κ) + 1) hA0 hC (by linarith)
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos _) hx
  have hL : b ≤ log x := by
    have := Real.log_le_log (exp_pos b) hx
    rwa [Real.log_exp] at this
  have hw : ∀ t : ℝ, A < t →
      0 ≤ exp (-log x / (R * log (t / s))) * min (1 / t) ((2/δ)^m / t^(m+1)) ∧
      exp (-log x / (R * log (t / s))) * min (1 / t) ((2/δ)^m / t^(m+1)) ≤
        exp (-c2) * s ^ (-κ) * (2/δ)^m * t ^ (-((m - κ) + 1)) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hts : 1 < t / s := by rw [lt_div_iff₀ hs]; linarith
    have hv : 0 < log (t / s) := Real.log_pos hts
    have hmin0 : 0 ≤ min (1 / t) ((2/δ)^m / t^(m+1)) := le_min (by positivity) (by positivity)
    refine ⟨mul_nonneg (exp_pos _).le hmin0, ?_⟩
    have h1 : exp (-log x / (R * log (t / s))) ≤ exp (-c2) * (t / s) ^ κ := by
      rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.exp_le_exp]
      have := pa_tangent hR hb hL hκ hc2 hc hv
      linarith
    have h2 : min (1 / t) ((2/δ)^m / t^(m+1)) ≤ (2/δ)^m * t ^ (-((m : ℝ) + 1)) := by
      refine (min_le_right _ _).trans (le_of_eq ?_)
      rw [rpow_neg ht0.le, ← Nat.cast_add_one, rpow_natCast, div_eq_mul_inv]
    have h3 : exp (-c2) * (t / s) ^ κ * ((2/δ)^m * t ^ (-((m : ℝ) + 1))) =
        exp (-c2) * s ^ (-κ) * (2/δ)^m * t ^ (-((m - κ) + 1)) := by
      rw [Real.div_rpow ht0.le hs.le, rpow_neg hs.le,
        show (-((m : ℝ) - κ + 1)) = κ + (-((m : ℝ) + 1)) by ring, rpow_add ht0]
      field_simp
    calc exp (-log x / (R * log (t / s))) * min (1 / t) ((2/δ)^m / t^(m+1))
        ≤ (exp (-c2) * (t / s) ^ κ) * ((2/δ)^m * t ^ (-((m : ℝ) + 1))) :=
          mul_le_mul h1 h2 hmin0 (by positivity)
      _ = _ := h3
  have hB : ∀ U, A ≤ U →
      ∫ t in A..U, exp (-c2) * s ^ (-κ) * (2/δ)^m * t ^ (-((m - κ) + 1)) *
        (log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t)) ≤
      exp (-c2) * s ^ (-κ) * (2/δ)^m *
          ((log (A / (2 * π)) / (m - κ) + 1 / (m - κ) ^ 2) * A ^ (-(m - κ)) / (2 * π) +
            0.234 / ((m - κ) + 1) * A ^ (-((m - κ) + 1))) :=
    fun U hU => integral_rpow_density_le_tail hA hU hC hp
  have h := tail_sum_le nt hA
    (w := fun t => exp (-log x / (R * log (t / s))) * min (1 / t) ((2/δ)^m / t^(m+1)))
    (φ := fun t => exp (-c2) * s ^ (-κ) * (2/δ)^m * t ^ (-((m - κ) + 1)))
    hanti.1 hanti.2 hw hB
  exact h.2


lemma pa_two_pi_gt : (6.283184 : ℝ) < 2 * π := by
  have := Real.pi_gt_d6
  linarith

lemma pa_inv_two_pi_le : 1 / (2 * π) ≤ (0.15916 : ℝ) := by
  have h := pa_two_pi_gt
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma pa_inv_four_pi_le : 1 / (4 * π) ≤ (0.07958 : ℝ) := by
  have h := pa_two_pi_gt
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `log (T / (2π)) ≤ l` from a rational lower bound for `exp l`. -/
lemma pa_log_div_two_pi_le (n : ℕ) {f l T : ℝ} (hT : 0 < T) (hl : (n : ℝ) + f ≤ l) (hf : 0 ≤ f)
    (h : T ≤ 6.283184 * (2.7182818283 ^ n * (1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24))) :
    log (T / (2 * π)) ≤ l := by
  have h2 := pa_two_pi_gt
  have hpos : (0 : ℝ) < 2 * π := by positivity
  have hpoly : (0 : ℝ) < 2.7182818283 ^ n * (1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24) := by
    positivity
  have h3 : T / (2 * π) ≤ exp l := by
    refine pa_exp_lb n hl hf ?_
    rw [div_le_iff₀ hpos]
    nlinarith
  have := Real.log_le_log (by positivity) h3
  rwa [Real.log_exp] at this

/-- `log T ≤ l` from a rational lower bound for `exp l`. -/
lemma pa_log_le (n : ℕ) {f l T : ℝ} (hT : 0 < T) (hl : (n : ℝ) + f ≤ l) (hf : 0 ≤ f)
    (h : T ≤ 2.7182818283 ^ n * (1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24)) : log T ≤ l := by
  have := Real.log_le_log hT (pa_exp_lb n hl hf h)
  rwa [Real.log_exp] at this

lemma pa_log_hundred_div_two_pi_ge : (2.7672 : ℝ) ≤ log (100 / (2 * π)) := by
  have hpi := Real.pi_lt_d6
  have hpos : (0 : ℝ) < 2 * π := by positivity
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 : exp (2.7672 : ℝ) = exp 3 * exp (-(0.2328 : ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have h2 : exp (3 : ℝ) ≤ 2.7182818286 ^ 3 := by
    have : exp (3 : ℝ) = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 3
  have h3 : exp (-(0.2328 : ℝ)) ≤ 0.79232 :=
    pa_exp_neg_ub 0 (f := 0.2328) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h1, le_div_iff₀ hpos]
  have h4 : exp (3 : ℝ) * exp (-(0.2328 : ℝ)) ≤ 2.7182818286 ^ 3 * 0.79232 :=
    mul_le_mul h2 h3 (exp_pos _).le (by positivity)
  have h5 : (0 : ℝ) < exp 3 * exp (-(0.2328 : ℝ)) := by positivity
  nlinarith

/-- Rosser's error term is at most 7 up to height `10^10`. -/
lemma pa_rosser_error_le {T : ℝ} (hT : 100 ≤ T) (hT' : T ≤ 10 ^ 10) :
    0.137 * log T + 0.443 * log (log T) + 1.588 ≤ 7 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have h1 : log T ≤ 24 := by
    refine pa_log_le 24 (f := 0) hT0 (by norm_num) le_rfl ?_
    refine hT'.trans ?_
    norm_num
  have h0 : 4.59 ≤ log T := log_ge_of_hundred_le hT
  have h2 : log (log T) ≤ 3.3 := by
    refine pa_log_le 3 (f := 0.3) (by linarith) (by norm_num) (by norm_num) ?_
    refine h1.trans ?_
    norm_num
  linarith

/-- `y^(-1/2) ≤ r` for `y ≥ exp b`, from a bound for `exp (-(b/2))`. -/
lemma pa_rpow_neg_half_le {b y r : ℝ} (hy : exp b ≤ y) (hr : exp (-(b / 2)) ≤ r) :
    y ^ (-(1/2 : ℝ)) ≤ r := by
  have hy0 : 0 < y := lt_of_lt_of_le (exp_pos _) hy
  have hL : b ≤ log y := by
    have := Real.log_le_log (exp_pos b) hy
    rwa [Real.log_exp] at this
  rw [Real.rpow_def_of_pos hy0]
  refine le_trans (Real.exp_le_exp.mpr ?_) hr
  linarith

/-- The bracket `LOW` of `zero_sum_le` in rational form. -/
lemma pa_low_le {δ lT : ℝ} {m : ℕ} (hm : 1 ≤ m) (hδ : 0 < δ) (hδ100 : 100 ≤ 2 / δ)
    (hδ10 : 2 / δ ≤ 10 ^ 10) (hlT : log (2 / δ / (2 * π)) ≤ lT) :
    62 / 14 +
        2 * (2 * (0.137 * log 100 + 0.443 * log (log 100) + 1.588) / 100 +
          ((log (2 / δ / (2 * π)) ^ 2 - log (100 / (2 * π)) ^ 2) / (4 * π) +
            0.234 * (1 / 100 - δ / 2))) +
        2 * (2 * (0.137 * log (2 / δ) + 0.443 * log (log (2 / δ)) + 1.588) * (δ / 2) +
          ((log (2 / δ / (2 * π)) / m + 1 / (m : ℝ) ^ 2) / (2 * π) +
            0.234 / ((m : ℝ) + 1) * (δ / 2))) ≤
      62 / 14 + 2 * (2 * 2.9072 / 100 + ((lT ^ 2 - 2.7672 ^ 2) * 0.07958 + 0.00234)) +
        2 * (7 * δ + ((lT / m + 1 / (m : ℝ) ^ 2) * 0.15916 + 0.117 * δ / ((m : ℝ) + 1))) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hE100 := rosser_error_hundred_le
  have hET := pa_rosser_error_le hδ100 hδ10
  have hl100 := pa_log_hundred_div_two_pi_ge
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hmono : log (100 / (2 * π)) ≤ log (2 / δ / (2 * π)) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hδ100 (by positivity))
  set L := log (2 / δ / (2 * π)) with hLdef
  set l := log (100 / (2 * π)) with hldef
  have hL0 : 0 ≤ L := by linarith
  have hlT0 : 0 ≤ lT := by linarith
  have h1 : (L ^ 2 - l ^ 2) / (4 * π) ≤ (lT ^ 2 - 2.7672 ^ 2) * 0.07958 := by
    have ha : 0 ≤ L ^ 2 - l ^ 2 := by nlinarith
    have hb : L ^ 2 - l ^ 2 ≤ lT ^ 2 - 2.7672 ^ 2 := by nlinarith
    calc (L ^ 2 - l ^ 2) / (4 * π) = (L ^ 2 - l ^ 2) * (1 / (4 * π)) := by ring
      _ ≤ (L ^ 2 - l ^ 2) * 0.07958 := mul_le_mul_of_nonneg_left pa_inv_four_pi_le ha
      _ ≤ (lT ^ 2 - 2.7672 ^ 2) * 0.07958 := mul_le_mul_of_nonneg_right hb (by norm_num)
  have h2 : (L / m + 1 / (m : ℝ) ^ 2) / (2 * π) ≤ (lT / m + 1 / (m : ℝ) ^ 2) * 0.15916 := by
    have ha : 0 ≤ L / m + 1 / (m : ℝ) ^ 2 := by positivity
    have hb : L / m + 1 / (m : ℝ) ^ 2 ≤ lT / m + 1 / (m : ℝ) ^ 2 := by
      have : L / m ≤ lT / m := div_le_div_of_nonneg_right hlT hmpos.le
      linarith
    calc (L / m + 1 / (m : ℝ) ^ 2) / (2 * π) = (L / m + 1 / (m : ℝ) ^ 2) * (1 / (2 * π)) := by ring
      _ ≤ (L / m + 1 / (m : ℝ) ^ 2) * 0.15916 := mul_le_mul_of_nonneg_left pa_inv_two_pi_le ha
      _ ≤ (lT / m + 1 / (m : ℝ) ^ 2) * 0.15916 := mul_le_mul_of_nonneg_right hb (by norm_num)
  have h3 : 0.234 / ((m : ℝ) + 1) * (δ / 2) = 0.117 * δ / ((m : ℝ) + 1) := by ring
  have h4 : 2 * (0.137 * log (2 / δ) + 0.443 * log (log (2 / δ)) + 1.588) * (δ / 2) ≤ 7 * δ := by
    nlinarith
  have h5 : (0.234 : ℝ) * (1 / 100 - δ / 2) ≤ 0.00234 := by nlinarith
  rw [h3]
  linarith

/-- The right side of `pa_high_A` at `A = 15000000`, shift `4`, in rational form. -/
lemma pa_high_A_num {κ c2 δ e2 : ℝ} {m : ℕ} (hδ : 0 < δ) (hκ : 0 ≤ κ) (hκm : κ < m)
    (he2 : exp (-(c2 - κ * 15.1373)) ≤ e2) :
    1 / 2 * (2 * (2 * (0.137 * log (15000000 : ℝ) + 0.443 * log (log (15000000 : ℝ)) + 1.588) *
          (exp (-c2) * (4 : ℝ) ^ (-κ) * (2/δ)^m * (15000000 : ℝ) ^ (-((m - κ) + 1))) +
        exp (-c2) * (4 : ℝ) ^ (-κ) * (2/δ)^m *
          ((log (15000000 / (2 * π)) / (m - κ) + 1 / (m - κ) ^ 2) *
              (15000000 : ℝ) ^ (-(m - κ)) / (2 * π) +
            0.234 / ((m - κ) + 1) * (15000000 : ℝ) ^ (-((m - κ) + 1))))) ≤
      e2 * (2 / δ / 15000000) ^ m *
        (14 / 15000000 + (14.687 / (m - κ) + 1 / (m - κ) ^ 2) * 0.15916 +
          0.234 / (((m - κ) + 1) * 15000000)) := by
  have hp : (0 : ℝ) < m - κ := by linarith
  have hA0 : (0 : ℝ) < 15000000 := by norm_num
  have hEA : 0.137 * log (15000000 : ℝ) + 0.443 * log (log (15000000 : ℝ)) + 1.588 ≤ 7 :=
    pa_rosser_error_le (by norm_num) (by norm_num)
  have hEA0 : 0 ≤ 0.137 * log (15000000 : ℝ) + 0.443 * log (log (15000000 : ℝ)) + 1.588 :=
    rosser_error_nonneg (by norm_num)
  have hlA : log (15000000 / (2 * π)) ≤ 14.687 :=
    pa_log_div_two_pi_le 14 (f := 0.687) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlA0 : 0 ≤ log (15000000 / (2 * π)) := log_div_two_pi_nonneg (by norm_num)
  have hlA4 : log ((15000000 : ℝ) / 4) ≤ 15.1373 :=
    pa_log_le 15 (f := 0.1373) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpi : (0 : ℝ) < π := Real.pi_pos
  -- the common factor
  have hP1 : (15000000 : ℝ) ^ (-((m - κ) + 1)) = (15000000 : ℝ) ^ (-((m : ℝ) - κ)) / 15000000 := by
    rw [show (-(((m : ℝ) - κ) + 1)) = (-((m : ℝ) - κ)) - 1 by ring, rpow_sub_one hA0.ne']
  have hP2 : (15000000 : ℝ) ^ (-((m : ℝ) - κ)) = (15000000 : ℝ) ^ κ / (15000000 : ℝ) ^ m := by
    rw [show (-((m : ℝ) - κ)) = κ - m by ring, rpow_sub hA0, rpow_natCast]
  have hD : exp (-c2) * (4 : ℝ) ^ (-κ) * (2/δ)^m * (15000000 : ℝ) ^ (-((m : ℝ) - κ)) =
      exp (-c2) * ((15000000 : ℝ) / 4) ^ κ * (2 / δ / 15000000) ^ m := by
    have h1 : ((2 : ℝ) / δ / 15000000) ^ m = (2 / δ) ^ m / (15000000 : ℝ) ^ m := div_pow _ _ _
    rw [hP2, Real.div_rpow hA0.le (by norm_num), rpow_neg (by norm_num), h1]
    field_simp
  have hD2 : exp (-c2) * ((15000000 : ℝ) / 4) ^ κ ≤ e2 := by
    have h1 : exp (-c2) * ((15000000 : ℝ) / 4) ^ κ = exp (-c2 + log ((15000000 : ℝ) / 4) * κ) := by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    rw [h1]
    refine le_trans (Real.exp_le_exp.mpr ?_) he2
    nlinarith
  have hT : (0 : ℝ) ≤ (2 / δ / 15000000) ^ m := by positivity
  have hD3 : exp (-c2) * (4 : ℝ) ^ (-κ) * (2/δ)^m * (15000000 : ℝ) ^ (-((m : ℝ) - κ)) ≤
      e2 * (2 / δ / 15000000) ^ m := by
    rw [hD]
    exact mul_le_mul_of_nonneg_right hD2 hT
  have hD0 : 0 ≤ exp (-c2) * (4 : ℝ) ^ (-κ) * (2/δ)^m * (15000000 : ℝ) ^ (-((m : ℝ) - κ)) := by
    positivity
  set D := exp (-c2) * (4 : ℝ) ^ (-κ) * (2/δ)^m * (15000000 : ℝ) ^ (-((m : ℝ) - κ)) with hDdef
  set EA := 0.137 * log (15000000 : ℝ) + 0.443 * log (log (15000000 : ℝ)) + 1.588 with hEAdef
  set lA := log (15000000 / (2 * π)) with hlAdef
  have heq : 1 / 2 * (2 * (2 * EA *
          (exp (-c2) * (4 : ℝ) ^ (-κ) * (2/δ)^m * (15000000 : ℝ) ^ (-((m - κ) + 1))) +
        exp (-c2) * (4 : ℝ) ^ (-κ) * (2/δ)^m *
          ((lA / (m - κ) + 1 / (m - κ) ^ 2) * (15000000 : ℝ) ^ (-(m - κ)) / (2 * π) +
            0.234 / ((m - κ) + 1) * (15000000 : ℝ) ^ (-((m - κ) + 1))))) =
      D * (2 * EA / 15000000 + (lA / (m - κ) + 1 / (m - κ) ^ 2) * (1 / (2 * π)) +
        0.234 / (((m - κ) + 1) * 15000000)) := by
    rw [hP1, hDdef]
    field_simp
    ring
  rw [heq]
  have hbr : 2 * EA / 15000000 + (lA / (m - κ) + 1 / (m - κ) ^ 2) * (1 / (2 * π)) +
        0.234 / (((m - κ) + 1) * 15000000) ≤
      14 / 15000000 + (14.687 / (m - κ) + 1 / (m - κ) ^ 2) * 0.15916 +
          0.234 / (((m - κ) + 1) * 15000000) := by
    have ha : 0 ≤ lA / (m - κ) + 1 / (m - κ) ^ 2 :=
      add_nonneg (div_nonneg hlA0 hp.le) (by positivity)
    have hb : lA / (m - κ) + 1 / (m - κ) ^ 2 ≤ 14.687 / (m - κ) + 1 / (m - κ) ^ 2 := by
      have : lA / (m - κ) ≤ 14.687 / (m - κ) := div_le_div_of_nonneg_right hlA hp.le
      linarith
    have hc : (lA / (m - κ) + 1 / (m - κ) ^ 2) * (1 / (2 * π)) ≤
        (14.687 / (m - κ) + 1 / (m - κ) ^ 2) * 0.15916 :=
      mul_le_mul hb pa_inv_two_pi_le (by positivity)
        (add_nonneg (div_nonneg (by norm_num) hp.le) (by positivity))
    have hd : 2 * EA / 15000000 ≤ 14 / 15000000 := by
      rw [div_le_div_iff_of_pos_right hA0]; linarith
    linarith
  have hbr0 : 0 ≤ 2 * EA / 15000000 + (lA / (m - κ) + 1 / (m - κ) ^ 2) * (1 / (2 * π)) +
        0.234 / (((m - κ) + 1) * 15000000) :=
    add_nonneg (add_nonneg (div_nonneg (by linarith) hA0.le)
      (mul_nonneg (add_nonneg (div_nonneg hlA0 hp.le) (by positivity)) (by positivity)))
      (by positivity)
  have he20 : 0 ≤ e2 * (2 / δ / 15000000) ^ m := le_trans hD0 hD3
  exact mul_le_mul hD3 hbr hbr0 he20

/-- The zero sum of the smoothing lemma at `y ≥ exp b`, zeros above `15000000` by the tangent
bound: `rh·LOW + e2·(T₀/A)^m·HA`. -/
lemma pa_zero_A (nt : H2)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (cr : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → 1000000 ≤ |ρ.im| →
      ρ.re ≤ 1 - 1 / (193/20 * log (|ρ.im| / 4)))
    {b κ c2 δ lT rh e2 y : ℝ} {m : ℕ} (hm : 1 ≤ m) (hδ : 0 < δ) (hδ100 : 100 ≤ 2 / δ)
    (hδ10 : 2 / δ ≤ 10 ^ 10) (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hκm : κ < m) (hc2 : 0 ≤ c2)
    (hc : c2 ^ 2 * (193/20) ≤ 4 * κ * b) (hlT : log (2 / δ / (2 * π)) ≤ lT)
    (hrh : exp (-(b / 2)) ≤ rh) (he2 : exp (-(c2 - κ * 15.1373)) ≤ e2) (hy : exp b ≤ y)
    (hS : Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * y ^ ((ρ : ℂ).re - 1) *
        min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1)))) :
    (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * y ^ ((ρ : ℂ).re - 1) *
        min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1))) ≤
      rh * (62 / 14 + 2 * (2 * 2.9072 / 100 + ((lT ^ 2 - 2.7672 ^ 2) * 0.07958 + 0.00234)) +
        2 * (7 * δ + ((lT / m + 1 / (m : ℝ) ^ 2) * 0.15916 + 0.117 * δ / ((m : ℝ) + 1)))) +
      e2 * (2 / δ / 15000000) ^ m *
        (14 / 15000000 + (14.687 / (m - κ) + 1 / (m - κ) ^ 2) * 0.15916 +
          0.234 / (((m - κ) + 1) * 15000000)) := by
  have hy1 : 1 ≤ y := le_trans (Real.one_le_exp hb) hy
  have hy0 : 0 < y := by linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have z := zero_sum_le nt (A := 15000000) (B := 1000000) (R := 193/20) (c := 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) za cr hy1 hm hδ hδ100 hS
  have hh := pa_high_A nt (A := 15000000) (R := 193/20) (s := 4) (x := y) (m := m)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ hy hb hκ hκm hc2 hc
  have hnum := pa_high_A_num (m := m) (c2 := c2) hδ hκ hκm he2
  have hlow := pa_low_le hm hδ hδ100 hδ10 hlT
  have hrpow := pa_rpow_neg_half_le hy hrh
  have hr0 : 0 ≤ y ^ (-(1/2 : ℝ)) := rpow_nonneg hy0.le _
  have hlT1 : 2.7672 ≤ lT := by
    have h1 := pa_log_hundred_div_two_pi_ge
    have h2 : log (100 / (2 * π)) ≤ log (2 / δ / (2 * π)) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hδ100 (by positivity))
    linarith
  have hLOW0 : 0 ≤ 62 / 14 + 2 * (2 * 2.9072 / 100 + ((lT ^ 2 - 2.7672 ^ 2) * 0.07958 + 0.00234)) +
        2 * (7 * δ + ((lT / m + 1 / (m : ℝ) ^ 2) * 0.15916 + 0.117 * δ / ((m : ℝ) + 1))) := by
    have h1 : 0 ≤ lT ^ 2 - 2.7672 ^ 2 := by nlinarith
    have h2 : 0 ≤ lT / m := div_nonneg (by linarith) hmpos.le
    positivity
  have h1 := mul_le_mul_of_nonneg_left hlow hr0
  have h2 := mul_le_mul_of_nonneg_right hrpow hLOW0
  have h3 := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith

/-- A one-sided row: from `psi_smoothing` and a bound `Zb` for the zero sum. -/
lemma pa_row_one (ef : H1) (nt : H2)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    {b δ rh Zb x : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hδ : 0 < δ) (hmδ : m * δ ≤ 1/2) (hb : 1 ≤ b) (hrh : exp (-(b / 2)) ≤ rh)
    (hZ : ∀ y : ℝ, exp b ≤ y →
      Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * y ^ ((ρ : ℂ).re - 1) *
          min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1))) →
      (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * y ^ ((ρ : ℂ).re - 1) *
          min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1))) ≤ Zb)
    (hx : exp b ≤ x) :
    x * (1 - (m * δ / 2 + Zb + (5 + 3 / (2 * δ) * rh ^ 2) * rh ^ 2)) ≤ Chebyshev.psi x := by
  have hx2 : 2 ≤ x := by
    have h1 : exp 1 ≤ exp b := Real.exp_le_exp.mpr hb
    have h2 := Real.exp_one_gt_d9
    linarith
  have hx0 : 0 < x := by linarith
  have h := psi_smoothing ef (sm_low_of_za za) m hm x δ hx2 hδ hmδ
  have hZx := hZ x hx h.2.1
  have s := (sum_inv_sq_le nt (A := 15000000) (by norm_num) za).2
  have hu : 1 / x ≤ rh ^ 2 := by
    have h1 : 1 / x ≤ 1 / exp b := one_div_le_one_div_of_le (exp_pos _) hx
    have h2 : 1 / exp b = exp (-(b / 2)) * exp (-(b / 2)) := by
      rw [← Real.exp_add, one_div, ← Real.exp_neg]; ring_nf
    have h3 : exp (-(b / 2)) * exp (-(b / 2)) ≤ rh * rh :=
      mul_le_mul hrh hrh (exp_pos _).le (le_trans (exp_pos _).le hrh)
    rw [pow_two]; linarith
  have hu0 : 0 < 1 / x := by positivity
  have hxu : x * (1 / x) = 1 := by field_simp
  have hδ' : 0 < 3 / (2 * δ) := by positivity
  have e1 : (5 : ℝ) ≤ x * (5 * rh ^ 2) := by nlinarith
  have e2' : 3 / (2 * δ * x) ≤ x * (3 / (2 * δ) * rh ^ 2 * rh ^ 2) := by
    have h1 : 3 / (2 * δ * x) = x * (3 / (2 * δ) * ((1 / x) * (1 / x))) := by
      field_simp
    have h2 : (1 / x) * (1 / x) ≤ rh ^ 2 * rh ^ 2 := mul_le_mul hu hu hu0.le (by positivity)
    rw [h1]
    have h3 : 3 / (2 * δ) * ((1 / x) * (1 / x)) ≤ 3 / (2 * δ) * (rh ^ 2 * rh ^ 2) :=
      mul_le_mul_of_nonneg_left h2 hδ'.le
    have := mul_le_mul_of_nonneg_left h3 hx0.le
    linarith
  have hZx' := mul_le_mul_of_nonneg_left hZx hx0.le
  have t := h.2.2
  linarith [t, hZx', e1, e2', s]

/-- A two-sided row: from `psi_smoothing_two_sided`, the Brun-Titchmarsh bridge and a bound `Zb`
for the zero sum. -/
lemma pa_row_two (ef : H1) (nt : H2)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (bt : ∀ x t : ℕ, 2 ≤ t → ∀ z : ℝ, 1 < z →
      (Nat.primeCounting x : ℝ) - Nat.primeCounting (x - t) ≤
        z + (2 * t / Real.log z + 5 * z * (1 + Real.log z) ^ 3))
    {b δ rh Zb τ cb sm er x : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hδ : 0 < δ) (hmδ : m * δ ≤ 1/1001) (hb : 100 ≤ b) (hrh : exp (-(b / 2)) ≤ rh)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2) (hτb : 5 ≤ τ * b)
    (hcb : 2 / (1 - τ) * (1 + 1 / (500 * b)) ≤ cb) (hsm0 : 0 ≤ sm) (hsm : (m : ℝ) / 12 ≤ sm ^ 2)
    (her : 8 * (1 + b) ^ 4 * exp (-(τ * b)) + 5 * exp (-(b / 2)) ≤ er) (hZb : 0 ≤ Zb)
    (hZ : ∀ y : ℝ, exp b ≤ y →
      Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * y ^ ((ρ : ℂ).re - 1) *
          min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1))) →
      (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * y ^ ((ρ : ℂ).re - 1) *
          min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1))) ≤ Zb)
    (hx : exp b ≤ x) :
    x * (1 - ((1 + m * δ) * (Zb + cb * δ * sm / 2) + er + (5 + 3 / (2 * δ) * rh ^ 2) * rh ^ 2)) ≤
      Chebyshev.psi x := by
  have hx2 : 2 ≤ x := by
    have h1 : exp 1 ≤ exp b := Real.exp_le_exp.mpr (by linarith)
    have h2 := Real.exp_one_gt_d9
    linarith
  have hx0 : 0 < x := by linarith
  have hmδ0 : 0 ≤ (m : ℝ) * δ := by positivity
  have hden : 0 < 1 - (m : ℝ) * δ / 2 := by linarith
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = x / (1 - (m : ℝ) * δ / 2) := ⟨_, rfl⟩
  have hyx : y * (1 - (m : ℝ) * δ / 2) = x := by rw [hydef]; exact div_mul_cancel₀ x hden.ne'
  have hxy : x ≤ y := by
    rw [hydef, le_div_iff₀ hden]
    nlinarith
  have hy0 : 0 < y := by linarith
  have hyub : y ≤ x * (1 + m * δ) := by
    have h1 : y * (1 - (m : ℝ) * δ / 2) ≤ x * (1 + m * δ) * (1 - (m : ℝ) * δ / 2) := by
      have key : x * (1 + m * δ) * (1 - (m : ℝ) * δ / 2) =
          x + x * (((m : ℝ) * δ / 2) * (1 - (m : ℝ) * δ)) := by ring
      have hnn : 0 ≤ x * (((m : ℝ) * δ / 2) * (1 - (m : ℝ) * δ)) :=
        mul_nonneg hx0.le (mul_nonneg (by linarith) (by linarith))
      rw [hyx, key]; linarith
    exact le_of_mul_le_mul_right h1 hden
  have hxe : exp b ≤ y * (1 - (m : ℝ) * δ / 2) := by rw [hyx]; exact hx
  obtain ⟨hc, hbt⟩ := hbt_of_bt bt (m := m) hτ hτ' (by linarith) hτb hδ.le hmδ hxe
  have comp := psi_smoothing_two_sided ef (sm_low_of_za za) m hm y δ _ _ (by linarith) hδ
    (by linarith) hc hbt
  have h := psi_smoothing ef (sm_low_of_za za) m hm y δ (by linarith) hδ (by linarith)
  have hZy := hZ y (le_trans hx hxy) h.2.1
  have s := (sum_inv_sq_le nt (A := 15000000) (by norm_num) za).2
  rw [hyx] at comp
  have hu : 1 / x ≤ rh ^ 2 := by
    have h1 : 1 / x ≤ 1 / exp b := one_div_le_one_div_of_le (exp_pos _) hx
    have h2 : 1 / exp b = exp (-(b / 2)) * exp (-(b / 2)) := by
      rw [← Real.exp_add, one_div, ← Real.exp_neg]; ring_nf
    have h3 : exp (-(b / 2)) * exp (-(b / 2)) ≤ rh * rh :=
      mul_le_mul hrh hrh (exp_pos _).le (le_trans (exp_pos _).le hrh)
    rw [pow_two]; linarith
  have hu0 : 0 < 1 / x := by positivity
  have hxu : x * (1 / x) = 1 := by field_simp
  have hδ' : 0 < 3 / (2 * δ) := by positivity
  have e1 : (5 : ℝ) ≤ x * (5 * rh ^ 2) := by nlinarith
  have e2' : 3 / (2 * δ * y) ≤ x * (3 / (2 * δ) * rh ^ 2 * rh ^ 2) := by
    have h0 : 3 / (2 * δ * y) ≤ 3 / (2 * δ * x) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hxy (by positivity))
    have h1 : 3 / (2 * δ * x) = x * (3 / (2 * δ) * ((1 / x) * (1 / x))) := by
      field_simp
    have h2 : (1 / x) * (1 / x) ≤ rh ^ 2 * rh ^ 2 := mul_le_mul hu hu hu0.le (by positivity)
    have h3 : 3 / (2 * δ) * ((1 / x) * (1 / x)) ≤ 3 / (2 * δ) * (rh ^ 2 * rh ^ 2) :=
      mul_le_mul_of_nonneg_left h2 hδ'.le
    have := mul_le_mul_of_nonneg_left h3 hx0.le
    linarith
  -- the zero sum
  have z1 : y * (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * y ^ ((ρ : ℂ).re - 1) *
          min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1))) ≤ x * ((1 + m * δ) * Zb) := by
    have h1 := mul_le_mul_of_nonneg_left hZy hy0.le
    have h2 := mul_le_mul_of_nonneg_right hyub hZb
    linarith
  -- the Brun-Titchmarsh loss
  have hsq : √((m : ℝ) / 12) ≤ sm := by
    rw [show sm = √(sm ^ 2) from (Real.sqrt_sq hsm0).symm]
    exact Real.sqrt_le_sqrt hsm
  have hsq0 : 0 ≤ √((m : ℝ) / 12) := Real.sqrt_nonneg _
  have z2 : 2 / (1 - τ) * (1 + 1 / (500 * b)) * δ * y * √((m : ℝ) / 12) / 2 ≤
      x * ((1 + m * δ) * (cb * δ * sm / 2)) := by
    have hcb0 : 0 ≤ cb := le_trans hc hcb
    have h1 : 2 / (1 - τ) * (1 + 1 / (500 * b)) * √((m : ℝ) / 12) ≤ cb * sm :=
      mul_le_mul hcb hsq hsq0 hcb0
    have h2 : 0 ≤ cb * sm := mul_nonneg hcb0 hsm0
    have h3 : y * (2 / (1 - τ) * (1 + 1 / (500 * b)) * √((m : ℝ) / 12)) ≤
        x * (1 + m * δ) * (cb * sm) :=
      mul_le_mul hyub h1 (mul_nonneg hc hsq0) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ δ / 2)
    calc 2 / (1 - τ) * (1 + 1 / (500 * b)) * δ * y * √((m : ℝ) / 12) / 2
        = δ / 2 * (y * (2 / (1 - τ) * (1 + 1 / (500 * b)) * √((m : ℝ) / 12))) := by ring
      _ ≤ δ / 2 * (x * (1 + m * δ) * (cb * sm)) := h4
      _ = x * ((1 + m * δ) * (cb * δ * sm / 2)) := by ring
  have z3 : x * (8 * (1 + b) ^ 4 * exp (-(τ * b)) + 5 * exp (-(b / 2))) ≤ x * er :=
    mul_le_mul_of_nonneg_left her hx0.le
  linarith [comp, z1, z2, z3, e1, e2', s]

/-- Zeros above `15000000` when `2/δ ≥ 15000000`: the zero-free factor is at most
`exp (-c₂)·t/4` (tangent with `κ = 1`), which leaves a count up to `2/δ` and a tail beyond. -/
lemma pa_high_B (nt : H2) {x b c2 δ lT e2 : ℝ} {m : ℕ} (hm : 2 ≤ m) (hδ : 0 < δ)
    (hAT : 15000000 ≤ 2 / δ) (hδ10 : 2 / δ ≤ 10 ^ 10) (hx : exp b ≤ x) (hb : 0 ≤ b)
    (hc2 : 0 ≤ c2) (hc : c2 ^ 2 * (193/20) ≤ 4 * b) (hlT : log (2 / δ / (2 * π)) ≤ lT)
    (he2 : exp (-c2) ≤ e2) :
    1 / 2 * (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      if 15000000 < |(ρ : ℂ).im| then
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (exp (-log x / (193/20 * log (|(ρ : ℂ).im| / 4))) *
            min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1)))
      else 0) ≤
      e2 / 4 * (35 + 2 / δ * lT * 0.15916 +
        2 / δ * (lT / ((m : ℝ) - 1) + 1 / ((m : ℝ) - 1) ^ 2) * 0.15916 + 0.234 / m) := by
  have hT100 : (100 : ℝ) ≤ 2 / δ := by linarith
  have hT0 : (0 : ℝ) < 2 / δ := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmpos : (0 : ℝ) < m := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos _) hx
  have hL : b ≤ log x := by
    have := Real.log_le_log (exp_pos b) hx
    rwa [Real.log_exp] at this
  have hL0 : 0 ≤ log x := le_trans hb hL
  have hpi : (0 : ℝ) < π := Real.pi_pos
  -- pointwise bounds for the weight
  have hW0 : ∀ t : ℝ, 15000000 < t →
      0 ≤ exp (-log x / (193/20 * log (t / 4))) * min (1 / t) ((2/δ)^m / t^(m+1)) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    exact mul_nonneg (exp_pos _).le (le_min (by positivity) (by positivity))
  have hexp : ∀ t : ℝ, 15000000 < t →
      exp (-log x / (193/20 * log (t / 4))) ≤ exp (-c2) * (t / 4) := by
    intro t ht
    have hts : 1 < t / 4 := by rw [lt_div_iff₀ (by norm_num)]; linarith
    have hv : 0 < log (t / 4) := Real.log_pos hts
    have h1 := pa_tangent (R := 193/20) (κ := 1) (by norm_num) hb hL (by norm_num) hc2
      (by linarith) hv
    calc exp (-log x / (193/20 * log (t / 4))) ≤ exp (-c2 + 1 * log (t / 4)) :=
          Real.exp_le_exp.mpr h1
      _ = exp (-c2) * (t / 4) := by
          rw [Real.exp_add, one_mul, Real.exp_log (by positivity)]
  have hexp1 : ∀ t : ℝ, 15000000 < t → exp (-log x / (193/20 * log (t / 4))) ≤ 1 := by
    intro t ht
    have hts : 1 < t / 4 := by rw [lt_div_iff₀ (by norm_num)]; linarith
    have hv : 0 < log (t / 4) := Real.log_pos hts
    rw [← Real.exp_zero]
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ log x / (193/20 * log (t / 4)) := div_nonneg hL0 (by positivity)
    rw [neg_div]; linarith
  have hmin2 : ∀ t : ℝ, 0 < t →
      min (1 / t) ((2/δ)^m / t^(m+1)) ≤ (2/δ)^m * t ^ (-((m : ℝ) + 1)) := by
    intro t ht
    refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [rpow_neg ht.le, ← Nat.cast_add_one, rpow_natCast, div_eq_mul_inv]
  -- summability of the tail above A
  have hsum := (tail_sum_le nt (T := 15000000) (by norm_num)
    (w := fun t => exp (-log x / (193/20 * log (t / 4))) * min (1 / t) ((2/δ)^m / t^(m+1)))
    (φ := fun t => (2/δ)^m * t ^ (-((m : ℝ) + 1)))
    (antitoneOn_mul_rpow_neg (by norm_num) (by positivity) (by positivity)).1
    (antitoneOn_mul_rpow_neg (by norm_num) (by positivity) (by positivity)).2
    (fun t ht => ⟨hW0 t ht, by
      have ht0 : (0 : ℝ) < t := by linarith
      calc exp (-log x / (193/20 * log (t / 4))) * min (1 / t) ((2/δ)^m / t^(m+1))
          ≤ 1 * ((2/δ)^m * t ^ (-((m : ℝ) + 1))) :=
            mul_le_mul (hexp1 t ht) (hmin2 t ht0) (le_min (by positivity) (by positivity))
              (by norm_num)
        _ = _ := one_mul _⟩)
    (fun U hU => integral_rpow_density_le_tail (by norm_num) hU (by positivity) hmpos)).1
  have hsplit := tsum_zeros_split_tail
    (f := fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (exp (-log x / (193/20 * log (|(ρ : ℂ).im| / 4))) *
            min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1)))) hAT hsum
  -- the window (A, 2/δ]
  have hwin := window_sum_le nt (T := 15000000) (U := 2 / δ) (by norm_num) hAT
    (w := fun t => exp (-log x / (193/20 * log (t / 4))) * min (1 / t) ((2/δ)^m / t^(m+1)))
    (φ := fun _ => exp (-c2) / 4)
    (fun _ _ _ _ _ => le_rfl) (fun _ _ => by positivity)
    (fun t ht _ => ⟨hW0 t ht, by
      have ht0 : (0 : ℝ) < t := by linarith
      calc exp (-log x / (193/20 * log (t / 4))) * min (1 / t) ((2/δ)^m / t^(m+1))
          ≤ (exp (-c2) * (t / 4)) * (1 / t) :=
            mul_le_mul (hexp t ht) (min_le_left _ _) (le_min (by positivity) (by positivity))
              (by positivity)
        _ = exp (-c2) / 4 := by field_simp⟩)
  -- the tail beyond 2/δ
  have htail := (tail_sum_le nt (T := 2 / δ) hT100
    (w := fun t => exp (-log x / (193/20 * log (t / 4))) * min (1 / t) ((2/δ)^m / t^(m+1)))
    (φ := fun t => exp (-c2) / 4 * (2/δ)^m * t ^ (-(((m : ℝ) - 1) + 1)))
    (antitoneOn_mul_rpow_neg hT0 (by positivity) (by linarith)).1
    (antitoneOn_mul_rpow_neg hT0 (by positivity) (by linarith)).2
    (fun t ht => ⟨hW0 t (by linarith), by
      have ht0 : (0 : ℝ) < t := by linarith
      calc exp (-log x / (193/20 * log (t / 4))) * min (1 / t) ((2/δ)^m / t^(m+1))
          ≤ (exp (-c2) * (t / 4)) * ((2/δ)^m * t ^ (-((m : ℝ) + 1))) :=
            mul_le_mul (hexp t (by linarith)) (hmin2 t ht0)
              (le_min (by positivity) (by positivity)) (by positivity)
        _ = exp (-c2) / 4 * (2/δ)^m * t ^ (-(((m : ℝ) - 1) + 1)) := by
            rw [show (-(((m : ℝ) - 1) + 1)) = 1 + (-((m : ℝ) + 1)) by ring, rpow_add ht0,
              rpow_one]
            ring⟩)
    (fun U hU => integral_rpow_density_le_tail hT100 hU (by positivity) hm1)).2
  -- evaluate
  have hET := pa_rosser_error_le hT100 hδ10
  have hET0 : 0 ≤ 0.137 * log (2 / δ) + 0.443 * log (log (2 / δ)) + 1.588 :=
    rosser_error_nonneg hT100
  have hEA : 0.137 * log (15000000 : ℝ) + 0.443 * log (log (15000000 : ℝ)) + 1.588 ≤ 7 :=
    pa_rosser_error_le (by norm_num) (by norm_num)
  have hlT0 : 0 ≤ log (2 / δ / (2 * π)) := log_div_two_pi_nonneg hT100
  have hint : ∫ t in (15000000 : ℝ)..(2 / δ), exp (-c2) / 4 *
        (log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t)) ≤
      exp (-c2) / 4 * (2 / δ * lT * 0.15916 + 7) := by
    rw [intervalIntegral.integral_const_mul, integral_density (by norm_num) hAT]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hA1 : (2.7672 : ℝ) ≤ log (15000000 / (2 * π)) :=
      le_trans pa_log_hundred_div_two_pi_ge
        (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    have hA2 : (4.59 : ℝ) ≤ log (15000000 : ℝ) := log_ge_of_hundred_le (by norm_num)
    have hA3 : 0 ≤ log (log (15000000 : ℝ)) := Real.log_nonneg (by linarith)
    have hA4 : 0 ≤ (15000000 : ℝ) / (2 * π) * log (15000000 / (2 * π)) - 15000000 / (2 * π) := by
      have : (0 : ℝ) ≤ 15000000 / (2 * π) := by positivity
      nlinarith
    have hT1 : 2 / δ / (2 * π) * log (2 / δ / (2 * π)) ≤ 2 / δ * lT * 0.15916 := by
      have h1 : 2 / δ / (2 * π) = 2 / δ * (1 / (2 * π)) := by ring
      have h2 : 2 / δ * (1 / (2 * π)) ≤ 2 / δ * 0.15916 :=
        mul_le_mul_of_nonneg_left pa_inv_two_pi_le hT0.le
      rw [h1]
      calc 2 / δ * (1 / (2 * π)) * log (2 / δ * (1 / (2 * π)))
          ≤ 2 / δ * 0.15916 * lT := by
            rw [← h1]
            exact mul_le_mul (by rw [h1]; exact h2) hlT hlT0 (by positivity)
        _ = 2 / δ * lT * 0.15916 := by ring
    have hT2 : 0 ≤ 2 / δ / (2 * π) := by positivity
    linarith
  have hcT1 : exp (-c2) / 4 * (2/δ)^m * (2 / δ) ^ (-(((m : ℝ) - 1) + 1)) = exp (-c2) / 4 := by
    rw [show (-(((m : ℝ) - 1) + 1)) = -(m : ℝ) by ring, rpow_neg hT0.le, rpow_natCast]
    field_simp
  have hcT2 : exp (-c2) / 4 * (2/δ)^m * (2 / δ) ^ (-((m : ℝ) - 1)) = exp (-c2) / 4 * (2 / δ) := by
    rw [show (-((m : ℝ) - 1)) = 1 + -(m : ℝ) by ring, rpow_add hT0, rpow_one, rpow_neg hT0.le,
      rpow_natCast]
    field_simp
  have htail2 : 2 * (2 * (0.137 * log (2 / δ) + 0.443 * log (log (2 / δ)) + 1.588) *
          (exp (-c2) / 4 * (2/δ)^m * (2 / δ) ^ (-(((m : ℝ) - 1) + 1))) +
        exp (-c2) / 4 * (2/δ)^m *
          ((log (2 / δ / (2 * π)) / ((m : ℝ) - 1) + 1 / ((m : ℝ) - 1) ^ 2) *
              (2 / δ) ^ (-((m : ℝ) - 1)) / (2 * π) +
            0.234 / (((m : ℝ) - 1) + 1) * (2 / δ) ^ (-(((m : ℝ) - 1) + 1)))) ≤
      2 * (exp (-c2) / 4 * (14 +
        2 / δ * (lT / ((m : ℝ) - 1) + 1 / ((m : ℝ) - 1) ^ 2) * 0.15916 + 0.234 / m)) := by
    have e1 : exp (-c2) / 4 * (2/δ)^m *
          ((log (2 / δ / (2 * π)) / ((m : ℝ) - 1) + 1 / ((m : ℝ) - 1) ^ 2) *
              (2 / δ) ^ (-((m : ℝ) - 1)) / (2 * π) +
            0.234 / (((m : ℝ) - 1) + 1) * (2 / δ) ^ (-(((m : ℝ) - 1) + 1))) =
        (exp (-c2) / 4 * (2/δ)^m * (2 / δ) ^ (-((m : ℝ) - 1))) *
            ((log (2 / δ / (2 * π)) / ((m : ℝ) - 1) + 1 / ((m : ℝ) - 1) ^ 2) * (1 / (2 * π))) +
          (exp (-c2) / 4 * (2/δ)^m * (2 / δ) ^ (-(((m : ℝ) - 1) + 1))) * (0.234 / m) := by
      rw [show ((m : ℝ) - 1) + 1 = m by ring]
      ring
    rw [e1, hcT1, hcT2]
    have h1 : (log (2 / δ / (2 * π)) / ((m : ℝ) - 1) + 1 / ((m : ℝ) - 1) ^ 2) * (1 / (2 * π)) ≤
        (lT / ((m : ℝ) - 1) + 1 / ((m : ℝ) - 1) ^ 2) * 0.15916 := by
      have ha : log (2 / δ / (2 * π)) / ((m : ℝ) - 1) ≤ lT / ((m : ℝ) - 1) :=
        div_le_div_of_nonneg_right hlT hm1.le
      exact mul_le_mul (by linarith) pa_inv_two_pi_le (by positivity)
        (add_nonneg (div_nonneg (by linarith) hm1.le) (by positivity))
    have hq : 0 ≤ exp (-c2) / 4 := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hq hT0.le)
    have h3 := mul_le_mul_of_nonneg_left hET hq
    linarith
  have hwin2 : 2 * (2 * (0.137 * log (15000000 : ℝ) + 0.443 * log (log (15000000 : ℝ)) + 1.588) *
        (exp (-c2) / 4) +
      ∫ t in (15000000 : ℝ)..(2 / δ), exp (-c2) / 4 *
        (log (t / (2 * π)) / (2 * π) + 0.137 / t + 0.443 / (t * log t))) ≤
      2 * (exp (-c2) / 4 * (21 + 2 / δ * lT * 0.15916)) := by
    have hq : 0 ≤ exp (-c2) / 4 := by positivity
    have h3 := mul_le_mul_of_nonneg_left hEA hq
    linarith [hint]
  have hfin : exp (-c2) / 4 * (35 + 2 / δ * lT * 0.15916 +
        2 / δ * (lT / ((m : ℝ) - 1) + 1 / ((m : ℝ) - 1) ^ 2) * 0.15916 + 0.234 / m) ≤
      e2 / 4 * (35 + 2 / δ * lT * 0.15916 +
        2 / δ * (lT / ((m : ℝ) - 1) + 1 / ((m : ℝ) - 1) ^ 2) * 0.15916 + 0.234 / m) := by
    have hlT' : 0 ≤ lT := le_trans hlT0 hlT
    have : 0 ≤ lT / ((m : ℝ) - 1) := div_nonneg hlT' hm1.le
    refine mul_le_mul_of_nonneg_right (by linarith) ?_
    positivity
  rw [hsplit]
  linarith [hwin.trans hwin2, htail.trans htail2]

/-- The zero sum of the smoothing lemma at `y ≥ exp b` when `2/δ ≥ 15000000`:
`rh·LOW + (e2/4)·HB`. -/
lemma pa_zero_B (nt : H2)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (cr : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → 1000000 ≤ |ρ.im| →
      ρ.re ≤ 1 - 1 / (193/20 * log (|ρ.im| / 4)))
    {b c2 δ lT rh e2 y : ℝ} {m : ℕ} (hm : 2 ≤ m) (hδ : 0 < δ) (hAT : 15000000 ≤ 2 / δ)
    (hδ10 : 2 / δ ≤ 10 ^ 10) (hb : 0 ≤ b) (hc2 : 0 ≤ c2)
    (hc : c2 ^ 2 * (193/20) ≤ 4 * b) (hlT : log (2 / δ / (2 * π)) ≤ lT)
    (hrh : exp (-(b / 2)) ≤ rh) (he2 : exp (-c2) ≤ e2) (hy : exp b ≤ y)
    (hS : Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * y ^ ((ρ : ℂ).re - 1) *
        min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1)))) :
    (∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * y ^ ((ρ : ℂ).re - 1) *
        min (1 / |(ρ : ℂ).im|) ((2/δ)^m / |(ρ : ℂ).im|^(m+1))) ≤
      rh * (62 / 14 + 2 * (2 * 2.9072 / 100 + ((lT ^ 2 - 2.7672 ^ 2) * 0.07958 + 0.00234)) +
        2 * (7 * δ + ((lT / m + 1 / (m : ℝ) ^ 2) * 0.15916 + 0.117 * δ / ((m : ℝ) + 1)))) +
      e2 / 4 * (35 + 2 / δ * lT * 0.15916 +
        2 / δ * (lT / ((m : ℝ) - 1) + 1 / ((m : ℝ) - 1) ^ 2) * 0.15916 + 0.234 / m) := by
  have hm1 : 1 ≤ m := by omega
  have hδ100 : (100 : ℝ) ≤ 2 / δ := by linarith
  have hy1 : 1 ≤ y := le_trans (Real.one_le_exp hb) hy
  have hy0 : 0 < y := by linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have z := zero_sum_le nt (A := 15000000) (B := 1000000) (R := 193/20) (c := 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) za cr hy1 hm1 hδ hδ100 hS
  have hh := pa_high_B nt (x := y) (m := m) hm hδ hAT hδ10 hy hb hc2 hc hlT he2
  have hlow := pa_low_le hm1 hδ hδ100 hδ10 hlT
  have hrpow := pa_rpow_neg_half_le hy hrh
  have hr0 : 0 ≤ y ^ (-(1/2 : ℝ)) := rpow_nonneg hy0.le _
  have hlT1 : 2.7672 ≤ lT := by
    have h1 := pa_log_hundred_div_two_pi_ge
    have h2 : log (100 / (2 * π)) ≤ log (2 / δ / (2 * π)) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hδ100 (by positivity))
    linarith
  have hLOW0 : 0 ≤ 62 / 14 + 2 * (2 * 2.9072 / 100 + ((lT ^ 2 - 2.7672 ^ 2) * 0.07958 + 0.00234)) +
        2 * (7 * δ + ((lT / m + 1 / (m : ℝ) ^ 2) * 0.15916 + 0.117 * δ / ((m : ℝ) + 1))) := by
    have h1 : 0 ≤ lT ^ 2 - 2.7672 ^ 2 := by nlinarith
    have h2 : 0 ≤ lT / m := div_nonneg (by linarith) hmpos.le
    positivity
  have h1 := mul_le_mul_of_nonneg_left hlow hr0
  have h2 := mul_le_mul_of_nonneg_right hrpow hLOW0
  linarith

/-- Chaining: a row `ψ(x) ≥ x(1 - ε)` for `x ≥ exp b` gives PSI on `[exp b, exp b']` when
`ε + 4·exp(-b/2) ≤ 1/b'^2`. -/
lemma pa_chain {b b' ε rh x : ℝ} (hb : 0 < b) (hrh : exp (-(b / 2)) ≤ rh)
    (hε : ε + 4 * rh ≤ 1 / b' ^ 2) (hx : exp b ≤ x) (hx' : x ≤ exp b')
    (hrow : x * (1 - ε) ≤ Chebyshev.psi x) :
    x - x / (log x) ^ 2 + 4 * √x ≤ Chebyshev.psi x := by
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos _) hx
  have hL : b ≤ log x := by
    have := Real.log_le_log (exp_pos b) hx
    rwa [Real.log_exp] at this
  have hL' : log x ≤ b' := by
    have := Real.log_le_log hx0 hx'
    rwa [Real.log_exp] at this
  have hL0 : 0 < log x := by linarith
  have h1 : 1 / b' ^ 2 ≤ 1 / (log x) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hL0.le hL' 2)
  have h2 : √x = x * x ^ (-(1/2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    nth_rewrite 2 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]
    norm_num
  have h3 : x ^ (-(1/2 : ℝ)) ≤ rh := pa_rpow_neg_half_le hx hrh
  have h4 : x / (log x) ^ 2 = x * (1 / (log x) ^ 2) := by ring
  have h5 : x * (ε + 4 * rh) ≤ x * (1 / (log x) ^ 2) :=
    mul_le_mul_of_nonneg_left (hε.trans h1) hx0.le
  have h6 : x * x ^ (-(1/2 : ℝ)) ≤ x * rh := mul_le_mul_of_nonneg_left h3 hx0.le
  rw [h2, h4]
  linarith

lemma pa_exp_b0 : exp (921/50 : ℝ) ≤ 100000000 := by
  have h1 : exp (921/50 : ℝ) = exp 19 * exp (-(29/50 : ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have h2 : exp (19 : ℝ) ≤ 2.7182818286 ^ 19 := by
    have : exp (19 : ℝ) = exp 1 ^ 19 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 19
  have h3 : exp (-(29/50 : ℝ)) ≤ 0.56009 :=
    pa_exp_neg_ub 0 (f := 29/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h1]
  calc exp 19 * exp (-(29/50 : ℝ)) ≤ 2.7182818286 ^ 19 * 0.56009 :=
        mul_le_mul h2 h3 (exp_pos _).le (by positivity)
    _ ≤ 100000000 := by norm_num

/-- Row 1: `exp 921/50 ≤ x ≤ exp 2281/100`, `m = 2`, `2/δ = 7940`. -/
lemma pa_row_1 (ef : H1) (nt : H2)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (h4 : H4) {x : ℝ} (hx : exp (921 / 50 : ℝ) ≤ x) (hx' : x ≤ exp (2281 / 100 : ℝ)) :
    x - x / (log x) ^ 2 + 4 * √x ≤ Chebyshev.psi x := by
  have hrh : exp (-((921 / 50 : ℝ) / 2)) ≤ (2501 / 25000000 : ℝ) :=
    pa_exp_neg_ub 9 (f := (21 / 100 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlT : log (2 / (1 / 3970 : ℝ) / (2 * π)) ≤ (71419 / 10000 : ℝ) :=
    pa_log_div_two_pi_le 7 (f := (1419 / 10000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he2 : exp (-((0 : ℝ) - (0 : ℝ) * 15.1373)) ≤ (1 : ℝ) :=
    pa_exp_neg_ub 0 (f := (0 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrow := pa_row_one ef nt za (m := 2) (δ := (1 / 3970 : ℝ)) (b := (921 / 50 : ℝ)) (rh := (2501 / 25000000 : ℝ)) (Zb := (6339 / 5000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrh
    (fun y hy hS => (pa_zero_A nt za h4.1 (m := 2) (κ := (0 : ℝ)) (c2 := (0 : ℝ)) (lT := (71419 / 10000 : ℝ)) (e2 := (1 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hlT hrh he2 hy hS).trans (by norm_num)) hx
  exact pa_chain (ε := (7599 / 5000000 : ℝ)) (by norm_num) hrh (by norm_num) hx hx'
    (le_trans (mul_le_mul_of_nonneg_left (by norm_num) (le_trans (exp_pos _).le hx)) hrow)

/-- Row 2: `exp 2281/100 ≤ x ≤ exp 5877/100`, `m = 3`, `2/δ = 89100`. -/
lemma pa_row_2 (ef : H1) (nt : H2)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (h4 : H4) {x : ℝ} (hx : exp (2281 / 100 : ℝ) ≤ x) (hx' : x ≤ exp (5877 / 100 : ℝ)) :
    x - x / (log x) ^ 2 + 4 * √x ≤ Chebyshev.psi x := by
  have hrh : exp (-((2281 / 100 : ℝ) / 2)) ≤ (11141 / 1000000000 : ℝ) :=
    pa_exp_neg_ub 11 (f := (81 / 200 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlT : log (2 / (1 / 44550 : ℝ) / (2 * π)) ≤ (239 / 25 : ℝ) :=
    pa_log_div_two_pi_le 9 (f := (14 / 25 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he2 : exp (-((0 : ℝ) - (0 : ℝ) * 15.1373)) ≤ (1 : ℝ) :=
    pa_exp_neg_ub 0 (f := (0 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrow := pa_row_one ef nt za (m := 3) (δ := (1 / 44550 : ℝ)) (b := (2281 / 100 : ℝ)) (rh := (11141 / 1000000000 : ℝ)) (Zb := (1319 / 6250000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrh
    (fun y hy hS => (pa_zero_A nt za h4.1 (m := 3) (κ := (0 : ℝ)) (c2 := (0 : ℝ)) (lT := (239 / 25 : ℝ)) (e2 := (1 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hlT hrh he2 hy hS).trans (by norm_num)) hx
  exact pa_chain (ε := (3059 / 12500000 : ℝ)) (by norm_num) hrh (by norm_num) hx hx'
    (le_trans (mul_le_mul_of_nonneg_left (by norm_num) (le_trans (exp_pos _).le hx)) hrow)

/-- Row 3: `exp 5877/100 ≤ x ≤ exp 3058/5`, `m = 14`, `2/δ = 5620000`. -/
lemma pa_row_3 (ef : H1) (nt : H2)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (h4 : H4) {x : ℝ} (hx : exp (5877 / 100 : ℝ) ≤ x) (hx' : x ≤ exp (3058 / 5 : ℝ)) :
    x - x / (log x) ^ 2 + 4 * √x ≤ Chebyshev.psi x := by
  have hrh : exp (-((5877 / 100 : ℝ) / 2)) ≤ (1731 / 10000000000000000 : ℝ) :=
    pa_exp_neg_ub 29 (f := (77 / 200 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlT : log (2 / (1 / 2810000 : ℝ) / (2 * π)) ≤ (17131 / 1250 : ℝ) :=
    pa_log_div_two_pi_le 13 (f := (881 / 1250 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he2 : exp (-((0 : ℝ) - (0 : ℝ) * 15.1373)) ≤ (1 : ℝ) :=
    pa_exp_neg_ub 0 (f := (0 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrow := pa_row_one ef nt za (m := 14) (δ := (1 / 2810000 : ℝ)) (b := (5877 / 100 : ℝ)) (rh := (1731 / 10000000000000000 : ℝ)) (Zb := (9011 / 50000000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrh
    (fun y hy hS => (pa_zero_A nt za h4.1 (m := 14) (κ := (0 : ℝ)) (c2 := (0 : ℝ)) (lT := (17131 / 1250 : ℝ)) (e2 := (1 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hlT hrh he2 hy hS).trans (by norm_num)) hx
  exact pa_chain (ε := (13357 / 5000000000 : ℝ)) (by norm_num) hrh (by norm_num) hx hx'
    (le_trans (mul_le_mul_of_nonneg_left (by norm_num) (le_trans (exp_pos _).le hx)) hrow)

/-- Row 4: `exp 3058/5 ≤ x ≤ exp 1678`, `m = 28`, `2/δ = 10000000`, two-sided. -/
lemma pa_row_4 (ef : H1) (nt : H2)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (h4 : H4) {x : ℝ} (hx : exp (3058 / 5 : ℝ) ≤ x) (hx' : x ≤ exp (1678 : ℝ)) :
    x - x / (log x) ^ 2 + 4 * √x ≤ Chebyshev.psi x := by
  have hrh : exp (-((3058 / 5 : ℝ) / 2)) ≤ (93577 / 1000000000000000000 : ℝ) :=
    pa_exp_neg_ub 30 (f := (0 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlT : log (2 / (1 / 5000000 : ℝ) / (2 * π)) ≤ (35701 / 2500 : ℝ) :=
    pa_log_div_two_pi_le 14 (f := (701 / 2500 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he2 : exp (-((83 / 10 : ℝ) - (34 / 125 : ℝ) * 15.1373)) ≤ (763 / 50000 : ℝ) :=
    pa_exp_neg_ub 4 (f := (114159 / 625000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : exp (-((1 / 10 : ℝ) * (3058 / 5 : ℝ))) ≤ (11 / 4000000000000000000000000000 : ℝ) :=
    pa_exp_neg_ub 61 (f := (4 / 25 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have her : 8 * (1 + (3058 / 5 : ℝ)) ^ 4 * exp (-((1 / 10 : ℝ) * (3058 / 5 : ℝ))) + 5 * exp (-((3058 / 5 : ℝ) / 2)) ≤ (471 / 1000000000000000 : ℝ) :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num))
      (mul_le_mul_of_nonneg_left hrh (by norm_num))) (by norm_num)
  have hrow := pa_row_two ef nt za h4.2 (m := 28) (δ := (1 / 5000000 : ℝ)) (b := (3058 / 5 : ℝ)) (rh := (93577 / 1000000000000000000 : ℝ)) (Zb := (15137 / 1000000000000 : ℝ))
    (τ := (1 / 10 : ℝ)) (cb := (22223 / 10000 : ℝ)) (sm := (3819 / 2500 : ℝ)) (er := (471 / 1000000000000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) her (by norm_num)
    (fun y hy hS => (pa_zero_A nt za h4.1 (m := 28) (κ := (34 / 125 : ℝ)) (c2 := (83 / 10 : ℝ)) (lT := (35701 / 2500 : ℝ)) (e2 := (763 / 50000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hlT hrh he2 hy hS).trans (by norm_num)) hx
  exact pa_chain (ε := (17731 / 50000000000 : ℝ)) (by norm_num) hrh (by norm_num) hx hx'
    (le_trans (mul_le_mul_of_nonneg_left (by norm_num) (le_trans (exp_pos _).le hx)) hrow)

/-- Row 5: `exp 1678 ≤ x ≤ exp 2107`, `m = 12`, `2/δ = 10000000`, two-sided. -/
lemma pa_row_5 (ef : H1) (nt : H2)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (h4 : H4) {x : ℝ} (hx : exp (1678 : ℝ) ≤ x) (hx' : x ≤ exp (2107 : ℝ)) :
    x - x / (log x) ^ 2 + 4 * √x ≤ Chebyshev.psi x := by
  have hrh : exp (-((1678 : ℝ) / 2)) ≤ (93577 / 1000000000000000000 : ℝ) :=
    pa_exp_neg_ub 30 (f := (0 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlT : log (2 / (1 / 5000000 : ℝ) / (2 * π)) ≤ (35701 / 2500 : ℝ) :=
    pa_log_div_two_pi_le 14 (f := (701 / 2500 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he2 : exp (-((574 / 25 : ℝ) - (379 / 500 : ℝ) * 15.1373)) ≤ (257 / 25000000 : ℝ) :=
    pa_exp_neg_ub 11 (f := (2429633 / 5000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : exp (-((1 / 25 : ℝ) * (1678 : ℝ))) ≤ (709 / 100000000000000000000000000000000 : ℝ) :=
    pa_exp_neg_ub 67 (f := (3 / 25 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have her : 8 * (1 + (1678 : ℝ)) ^ 4 * exp (-((1 / 25 : ℝ) * (1678 : ℝ))) + 5 * exp (-((1678 : ℝ) / 2)) ≤ (469 / 1000000000000000 : ℝ) :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num))
      (mul_le_mul_of_nonneg_left hrh (by norm_num))) (by norm_num)
  have hrow := pa_row_two ef nt za h4.2 (m := 12) (δ := (1 / 5000000 : ℝ)) (b := (1678 : ℝ)) (rh := (93577 / 1000000000000000000 : ℝ)) (Zb := (16579 / 1000000000000 : ℝ))
    (τ := (1 / 25 : ℝ)) (cb := (10417 / 5000 : ℝ)) (sm := (1 : ℝ)) (er := (469 / 1000000000000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) her (by norm_num)
    (fun y hy hS => (pa_zero_A nt za h4.1 (m := 12) (κ := (379 / 500 : ℝ)) (c2 := (574 / 25 : ℝ)) (lT := (35701 / 2500 : ℝ)) (e2 := (257 / 25000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hlT hrh he2 hy hS).trans (by norm_num)) hx
  exact pa_chain (ε := (22493 / 100000000000 : ℝ)) (by norm_num) hrh (by norm_num) hx hx'
    (le_trans (mul_le_mul_of_nonneg_left (by norm_num) (le_trans (exp_pos _).le hx)) hrow)

/-- Row 6: `exp 2107 ≤ x ≤ exp 2428`, `m = 8`, `2/δ = 11200000`, two-sided. -/
lemma pa_row_6 (ef : H1) (nt : H2)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (h4 : H4) {x : ℝ} (hx : exp (2107 : ℝ) ≤ x) (hx' : x ≤ exp (2428 : ℝ)) :
    x - x / (log x) ^ 2 + 4 * √x ≤ Chebyshev.psi x := by
  have hrh : exp (-((2107 : ℝ) / 2)) ≤ (93577 / 1000000000000000000 : ℝ) :=
    pa_exp_neg_ub 30 (f := (0 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlT : log (2 / (1 / 5600000 : ℝ) / (2 * π)) ≤ (143937 / 10000 : ℝ) :=
    pa_log_div_two_pi_le 14 (f := (3937 / 10000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he2 : exp (-((573 / 20 : ℝ) - (47 / 50 : ℝ) * 15.1373)) ≤ (5459 / 10000000000 : ℝ) :=
    pa_exp_neg_ub 14 (f := (210469 / 500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : exp (-((1 / 25 : ℝ) * (2107 : ℝ))) ≤ (1 / 4000000000000000000000000000000000000 : ℝ) :=
    pa_exp_neg_ub 84 (f := (7 / 25 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have her : 8 * (1 + (2107 : ℝ)) ^ 4 * exp (-((1 / 25 : ℝ) * (2107 : ℝ))) + 5 * exp (-((2107 : ℝ) / 2)) ≤ (117 / 250000000000000 : ℝ) :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num))
      (mul_le_mul_of_nonneg_left hrh (by norm_num))) (by norm_num)
  have hrow := pa_row_two ef nt za h4.2 (m := 8) (δ := (1 / 5600000 : ℝ)) (b := (2107 : ℝ)) (rh := (93577 / 1000000000000000000 : ℝ)) (Zb := (8817 / 500000000000 : ℝ))
    (τ := (1 / 25 : ℝ)) (cb := (10417 / 5000 : ℝ)) (sm := (1633 / 2000 : ℝ)) (er := (117 / 250000000000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) her (by norm_num)
    (fun y hy hS => (pa_zero_A nt za h4.1 (m := 8) (κ := (47 / 50 : ℝ)) (c2 := (573 / 20 : ℝ)) (lT := (143937 / 10000 : ℝ)) (e2 := (5459 / 10000000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hlT hrh he2 hy hS).trans (by norm_num)) hx
  exact pa_chain (ε := (2119 / 12500000000 : ℝ)) (by norm_num) hrh (by norm_num) hx hx'
    (le_trans (mul_le_mul_of_nonneg_left (by norm_num) (le_trans (exp_pos _).le hx)) hrow)

/-- Row 7: `exp 2428 ≤ x ≤ exp 2884`, `m = 4`, `2/δ = 12600000`, two-sided. -/
lemma pa_row_7 (ef : H1) (nt : H2)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (h4 : H4) {x : ℝ} (hx : exp (2428 : ℝ) ≤ x) (hx' : x ≤ exp (2884 : ℝ)) :
    x - x / (log x) ^ 2 + 4 * √x ≤ Chebyshev.psi x := by
  have hrh : exp (-((2428 : ℝ) / 2)) ≤ (93577 / 1000000000000000000 : ℝ) :=
    pa_exp_neg_ub 30 (f := (0 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlT : log (2 / (1 / 6300000 : ℝ) / (2 * π)) ≤ (36279 / 2500 : ℝ) :=
    pa_log_div_two_pi_le 14 (f := (1279 / 2500 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he2 : exp (-((164 / 5 : ℝ) - (1069 / 1000 : ℝ) * 15.1373)) ≤ (1517 / 25000000000 : ℝ) :=
    pa_exp_neg_ub 16 (f := (6182263 / 10000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : exp (-((1 / 25 : ℝ) * (2428 : ℝ))) ≤ (663 / 1000000000000000000000000000000000000000000000 : ℝ) :=
    pa_exp_neg_ub 97 (f := (3 / 25 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have her : 8 * (1 + (2428 : ℝ)) ^ 4 * exp (-((1 / 25 : ℝ) * (2428 : ℝ))) + 5 * exp (-((2428 : ℝ) / 2)) ≤ (117 / 250000000000000 : ℝ) :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num))
      (mul_le_mul_of_nonneg_left hrh (by norm_num))) (by norm_num)
  have hrow := pa_row_two ef nt za h4.2 (m := 4) (δ := (1 / 6300000 : ℝ)) (b := (2428 : ℝ)) (rh := (93577 / 1000000000000000000 : ℝ)) (Zb := (12329 / 500000000000 : ℝ))
    (τ := (1 / 25 : ℝ)) (cb := (10417 / 5000 : ℝ)) (sm := (2887 / 5000 : ℝ)) (er := (117 / 250000000000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) her (by norm_num)
    (fun y hy hS => (pa_zero_A nt za h4.1 (m := 4) (κ := (1069 / 1000 : ℝ)) (c2 := (164 / 5 : ℝ)) (lT := (36279 / 2500 : ℝ)) (e2 := (1517 / 25000000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hlT hrh he2 hy hS).trans (by norm_num)) hx
  exact pa_chain (ε := (6007 / 50000000000 : ℝ)) (by norm_num) hrh (by norm_num) hx hx'
    (le_trans (mul_le_mul_of_nonneg_left (by norm_num) (le_trans (exp_pos _).le hx)) hrow)

/-- Row 8: `exp 2884 ≤ x ≤ exp 4031`, `m = 3`, `2/δ = 31600000`, two-sided. -/
lemma pa_row_8 (ef : H1) (nt : H2)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (h4 : H4) {x : ℝ} (hx : exp (2884 : ℝ) ≤ x) (hx' : x ≤ exp (4031 : ℝ)) :
    x - x / (log x) ^ 2 + 4 * √x ≤ Chebyshev.psi x := by
  have hrh : exp (-((2884 : ℝ) / 2)) ≤ (93577 / 1000000000000000000 : ℝ) :=
    pa_exp_neg_ub 30 (f := (0 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlT : log (2 / (1 / 15800000 : ℝ) / (2 * π)) ≤ (154309 / 10000 : ℝ) :=
    pa_log_div_two_pi_le 15 (f := (4309 / 10000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he2 : exp (-(3457 / 100 : ℝ)) ≤ (303 / 312500000000000000 : ℝ) :=
    pa_exp_neg_ub 34 (f := (57 / 100 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : exp (-((1 / 25 : ℝ) * (2884 : ℝ))) ≤ (397 / 50000000000000000000000000000000000000000000000000000 : ℝ) :=
    pa_exp_neg_ub 115 (f := (9 / 25 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have her : 8 * (1 + (2884 : ℝ)) ^ 4 * exp (-((1 / 25 : ℝ) * (2884 : ℝ))) + 5 * exp (-((2884 : ℝ) / 2)) ≤ (117 / 250000000000000 : ℝ) :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num))
      (mul_le_mul_of_nonneg_left hrh (by norm_num))) (by norm_num)
  have hrow := pa_row_two ef nt za h4.2 (m := 3) (δ := (1 / 15800000 : ℝ)) (b := (2884 : ℝ)) (rh := (93577 / 1000000000000000000 : ℝ)) (Zb := (1783 / 62500000000 : ℝ))
    (τ := (1 / 25 : ℝ)) (cb := (10417 / 5000 : ℝ)) (sm := (1 / 2 : ℝ)) (er := (117 / 250000000000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) her (by norm_num)
    (fun y hy hS => (pa_zero_B nt za h4.1 (m := 3) (c2 := (3457 / 100 : ℝ)) (lT := (154309 / 10000 : ℝ)) (e2 := (303 / 312500000000000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hlT hrh he2 hy hS).trans (by norm_num)) hx
  exact pa_chain (ε := (30747 / 500000000000 : ℝ)) (by norm_num) hrh (by norm_num) hx hx'
    (le_trans (mul_le_mul_of_nonneg_left (by norm_num) (le_trans (exp_pos _).le hx)) hrow)

/-- Row 9: `exp 4031 ≤ x ≤ exp 10000`, `m = 3`, `2/δ = 708000000`, two-sided. -/
lemma pa_row_9 (ef : H1) (nt : H2)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (h4 : H4) {x : ℝ} (hx : exp (4031 : ℝ) ≤ x) (hx' : x ≤ exp (10000 : ℝ)) :
    x - x / (log x) ^ 2 + 4 * √x ≤ Chebyshev.psi x := by
  have hrh : exp (-((4031 : ℝ) / 2)) ≤ (93577 / 1000000000000000000 : ℝ) :=
    pa_exp_neg_ub 30 (f := (0 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlT : log (2 / (1 / 354000000 : ℝ) / (2 * π)) ≤ (46351 / 2500 : ℝ) :=
    pa_log_div_two_pi_le 18 (f := (1351 / 2500 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he2 : exp (-(4087 / 100 : ℝ)) ≤ (223 / 125000000000000000000 : ℝ) :=
    pa_exp_neg_ub 40 (f := (87 / 100 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : exp (-((1 / 25 : ℝ) * (4031 : ℝ))) ≤ (943 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) :=
    pa_exp_neg_ub 161 (f := (6 / 25 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have her : 8 * (1 + (4031 : ℝ)) ^ 4 * exp (-((1 / 25 : ℝ) * (4031 : ℝ))) + 5 * exp (-((4031 : ℝ) / 2)) ≤ (117 / 250000000000000 : ℝ) :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num))
      (mul_le_mul_of_nonneg_left hrh (by norm_num))) (by norm_num)
  have hrow := pa_row_two ef nt za h4.2 (m := 3) (δ := (1 / 354000000 : ℝ)) (b := (4031 : ℝ)) (rh := (93577 / 1000000000000000000 : ℝ)) (Zb := (14159 / 10000000000000 : ℝ))
    (τ := (1 / 25 : ℝ)) (cb := (10417 / 5000 : ℝ)) (sm := (1 / 2 : ℝ)) (er := (117 / 250000000000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) her (by norm_num)
    (fun y hy hS => (pa_zero_B nt za h4.1 (m := 3) (c2 := (4087 / 100 : ℝ)) (lT := (46351 / 2500 : ℝ)) (e2 := (223 / 125000000000000000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hlT hrh he2 hy hS).trans (by norm_num)) hx
  exact pa_chain (ε := (28877 / 10000000000000 : ℝ)) (by norm_num) hrh (by norm_num) hx hx'
    (le_trans (mul_le_mul_of_nonneg_left (by norm_num) (le_trans (exp_pos _).le hx)) hrow)

/-- The psi bound beyond 10^8, from EF, NT, the Riemann hypothesis up to height 15000000 and
CR with BT: nine rows up to `exp 10000`, then `psi_tail`. -/
lemma pa_psi_bound (h1 : H1) (h2 : H2)
    (za : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
      ρ.re = 1/2 ∧ 14 < |ρ.im|)
    (h4 : H4) :
    ∀ x : ℝ, 100000000 ≤ x → x - x/(log x)^2 + 4*√x ≤ Chebyshev.psi x := by
  intro x hx
  have hx0 : exp (921 / 50 : ℝ) ≤ x := le_trans pa_exp_b0 hx
  rcases le_total x (exp (2281 / 100 : ℝ)) with g1 | g1
  · exact pa_row_1 h1 h2 za h4 hx0 g1
  rcases le_total x (exp (5877 / 100 : ℝ)) with g2 | g2
  · exact pa_row_2 h1 h2 za h4 g1 g2
  rcases le_total x (exp (3058 / 5 : ℝ)) with g3 | g3
  · exact pa_row_3 h1 h2 za h4 g2 g3
  rcases le_total x (exp (1678 : ℝ)) with g4 | g4
  · exact pa_row_4 h1 h2 za h4 g3 g4
  rcases le_total x (exp (2107 : ℝ)) with g5 | g5
  · exact pa_row_5 h1 h2 za h4 g4 g5
  rcases le_total x (exp (2428 : ℝ)) with g6 | g6
  · exact pa_row_6 h1 h2 za h4 g5 g6
  rcases le_total x (exp (2884 : ℝ)) with g7 | g7
  · exact pa_row_7 h1 h2 za h4 g6 g7
  rcases le_total x (exp (4031 : ℝ)) with g8 | g8
  · exact pa_row_8 h1 h2 za h4 g7 g8
  rcases le_total x (exp (10000 : ℝ)) with g9 | g9
  · exact pa_row_9 h1 h2 za h4 g8 g9
  exact psi_tail h1 h2 za h4 g9

theorem main_psi : H1 → H2 → ((∀ n : ℕ, 5393 ≤ n → n < 100000000 → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting) ∧
 (5761455 ≤ Nat.primeCounting 100000000) ∧
 (Chebyshev.theta 100000000 ≤ 100050000) ∧
 (∃ τ : ℕ → ℚ, StrictMono τ ∧ τ 0 = 14 ∧ τ 79 = 200 ∧
 ∀ i : ℕ, i ≤ 79 →
 0 < (-1:ℝ)^(i+1) * (completedRiemannZeta (1/2 + ((τ i : ℚ) : ℝ) * Complex.I)).re)) → H4 →
    ((∃ τ : ℕ → ℚ, StrictMono τ ∧ τ 0 = 14 ∧ τ 79 = 200 ∧
 ∀ i : ℕ, i ≤ 79 →
 0 < (-1:ℝ)^(i+1) * (completedRiemannZeta (1/2 + ((τ i : ℚ) : ℝ) * Complex.I)).re) ∧
 ((∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
 ρ.re = 1/2 ∧ 14 < |ρ.im|) →
 (∀ n : ℕ, 5393 ≤ n → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting))) := by
  intro h1 h2 h3 h4
  exact ⟨h3.2.2.2, fun za =>
    dusart_of_psi h3.1 h3.2.1 h3.2.2.1 (pa_psi_bound h1 h2 za h4)⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨h3a, h3b⟩ := h3
  exact And.intro (main_psi h1 h2 h3a h4) h3b

end PsiAssembly

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2_H1_R1
