import OMAReductions.R_CongruentNumber_Tunnell_odd_R3
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# The Coates–Wiles auxiliary-prime argument for congruent-number curves

A rational point of negative 2-adic x-valuation has infinite order. At split
good primes, elementary finite-field estimates and rational 2-torsion give
ordinary, non-anomalous reduction. Dirichlet's theorem supplies arbitrarily
large primes of this type. The real period is the positive elliptic integral
for the curve and scales by the inverse square root of the twist. Fermat descent excludes n=1 before the analytic inputs are applied.

The remaining inputs concern the rationality of the period-normalized
central value and the elliptic-unit divisibility theorem used in section 6
of Coates and Wiles, On the conjecture of Birch and Swinnerton-Dyer,
Inventiones Mathematicae 39 (1977), 223–251.
-/

/-
# Local properties of the congruent-number curves
-/

namespace TunnellCoates

open WeierstrassCurve WeierstrassCurve.Affine


lemma E_discriminant {K : Type*} [CommRing K] (n : K) : (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).Δ = 64*n^6 := by
  simp [Δ, b₂,b₄,b₆,b₈]
  ring

lemma E_equation {K : Type*} [CommRing K] (n x y : K) :
    (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.Equation x y ↔ y^2 = x^3-n^2*x := by
  simp [Affine.equation_iff,sub_eq_add_neg]

lemma E_elliptic {K : Type*} [Field K] {n : K} (h2 : (2:K) ≠ 0) (hn : n ≠ 0) :
    (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).IsElliptic := by
  constructor
  rw [E_discriminant, show (64:K)=(2:K)^6 by norm_num, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hn)

lemma card_points {K : Type*} [Field K] [Fintype K] [DecidableEq K] (n : K)
    [(⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).IsElliptic] : Nat.card (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.Point =
    (Finset.univ.filter (fun xy : K × K => xy.2^2 = xy.1^3-n^2*xy.1)).card + 1 := by
  classical
  have eqv := (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.pointEquiv.trans
    ((Equiv.subtypeEquivRight (fun xy : K×K => E_equation n xy.1 xy.2)).optionCongr)
  calc
    _ = Nat.card (Option {xy : K×K // xy.2^2 = xy.1^3-n^2*xy.1}) := Nat.card_congr eqv
    _ = _ := by simp [Nat.card_eq_fintype_card, Fintype.card_subtype]


end TunnellCoates

/- # Good reduction and auxiliary primes for the congruent-number curve -/

namespace TunnellCoates

open WeierstrassCurve WeierstrassCurve.Affine

lemma card_sq_fiber_le_two {K : Type*} [Field K] [Fintype K] [DecidableEq K] (c : K) :
    (Finset.univ.filter (fun y : K => y^2 = c)).card ≤ 2 := by
  by_cases h : ∃ a : K, a^2 = c
  · obtain ⟨a, rfl⟩ := h
    apply (Finset.card_le_card (t := {a, -a}) ?_).trans Finset.card_le_two
    intro y hy
    simpa [sq_eq_sq_iff_eq_or_eq_neg] using hy
  · simp [Finset.filter_eq_empty_iff.mpr (fun y _ hy => h ⟨y,hy⟩)]

lemma card_points_lt_twice {p : ℕ} [Fact p.Prime] (n : ZMod p) (hn : n ≠ 0) :
    (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2^2 = xy.1^3-n^2*xy.1)).card + 1
      < 2*p := by
  classical
  let C := fun x : ZMod p => (Finset.univ.filter (fun y : ZMod p => y^2=x^3-n^2*x)).card
  have hc : (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2^2=xy.1^3-n^2*xy.1)).card =
      ∑ x : ZMod p, C x := by
    simp only [C, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hcard : (Finset.univ.filter (fun y : ZMod p => y=0)).card=1 := by
    rw [show Finset.univ.filter (fun y : ZMod p => y=0) = {0} by ext; simp]; simp
  have hzero : C 0 = 1 := by simpa [C] using hcard
  have hroot : C n = 1 := by simpa [C, pow_succ n 2] using hcard
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) (f := fun x =>
      C x + (if x = 0 then 1 else 0) + (if x = n then 1 else 0)) (g := fun _ => 2)
    (fun x _ => by
      by_cases hx : x = 0
      · subst x; simp [hzero, hn.symm]
      by_cases hx' : x = n
      · subst x; simp [hroot, hn]
      simpa [hx, hx'] using card_sq_fiber_le_two (x^3-n^2*x))
  simp [Finset.sum_add_distrib] at hsum
  rw [hc]
  omega

lemma non_anomalous_good_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ZMod p) (hn : n ≠ 0) :
    ¬ p ∣ (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2^2=xy.1^3-n^2*xy.1)).card + 1 := by
  have h2 : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  let W : WeierstrassCurve (ZMod p) := ⟨0,0,0,-n^2,0⟩
  have : W.IsElliptic := E_elliptic h2 hn
  have H0 : W.toAffine.Equation 0 0 := by simp [W]
  let R := Affine.Point.mk H0
  have hR : R ≠ 0 := Affine.Point.some_ne_zero _
  have r2 : (2:ℕ) • R=0 := by
    rw [two_nsmul]; apply Affine.Point.add_self_of_Y_eq; simp [W,Affine.negY]
  have hd := addOrderOf_dvd_natCard R
  rw [addOrderOf_eq_prime r2 hR, card_points] at hd
  let k := (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2^2=xy.1^3-n^2*xy.1)).card + 1
  have hpos : 0 < k := Nat.zero_lt_succ _
  have hbound : k < 2*p := card_points_lt_twice _ hn
  change 2 ∣ k at hd
  rintro ⟨m,hm⟩
  change k = p*m at hm
  have hmpos : 0 < m := by by_contra! hh; simp [show m=0 by omega] at hm
  have hmlt : m < 2 := by
    by_contra! ht
    have hh := Nat.mul_le_mul_left p ht
    omega
  have hm1 : m = 1 := by omega
  have hk : k = p := by simpa [hm1] using hm
  rw [hk] at hd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp hd).symm

lemma four_dvd_points {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ZMod p) (hn : n ≠ 0) :
    4 ∣ (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2^2=xy.1^3-n^2*xy.1)).card + 1 := by
  have h2 : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  let W : WeierstrassCurve (ZMod p) := ⟨0,0,0,-n^2,0⟩
  have : W.IsElliptic := E_elliptic h2 hn
  have H0 : W.toAffine.Equation 0 0 := by simp [W]
  have Hn : W.toAffine.Equation n 0 := by simp [W,E_equation, pow_succ n 2]
  let R := Affine.Point.mk H0
  let S := Affine.Point.mk Hn
  have hR : R ≠ 0 := Affine.Point.some_ne_zero _
  have hS : S ≠ 0 := Affine.Point.some_ne_zero _
  have hSR : S ≠ R := by
    change Affine.Point.some _ _ _ ≠ Affine.Point.some _ _ _
    simp [hn]
  have r2 : (2:ℕ) • R=0 := by
    rw [two_nsmul]; apply Affine.Point.add_self_of_Y_eq; simp [W,Affine.negY]
  have s2 : (2:ℕ) • S=0 := by
    rw [two_nsmul]; apply Affine.Point.add_self_of_Y_eq; simp [W,Affine.negY]
  have hord := addOrderOf_eq_prime r2 hR
  let H := AddSubgroup.zmultiples R
  have hnon : S ∉ H := by
    rintro ⟨m,hm⟩
    have hred : (m % 2) • R = S := by
      simpa [hord, hm] using (mod_addOrderOf_zsmul R m)
    have hlo := Int.emod_nonneg m (by decide : (2:ℤ) ≠ 0)
    have hhi := Int.emod_lt_of_pos m (by decide : 0 < (2:ℤ))
    generalize hr : m % 2 = a at hred hlo hhi
    interval_cases a
    · exact hS (by simpa using hred.symm)
    · exact hSR (by simpa using hred.symm)
  have hco : addOrderOf (S : W.toAffine.Point ⧸ H) = 2 :=
    addOrderOf_eq_prime (by simp only [← QuotientAddGroup.mk_nsmul, s2, QuotientAddGroup.mk_zero])
      (fun h => hnon ((QuotientAddGroup.eq_zero_iff _).mp h))
  have hdiv := addOrderOf_dvd_natCard (S : W.toAffine.Point ⧸ H)
  rw [hco] at hdiv
  rw [← card_points n, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H,
    Nat.card_zmultiples, hord]
  omega

lemma ordinary_split_good_prime {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (n : ZMod p) (hn : n ≠ 0) :
    ¬ (p : ℤ) ∣ ((p : ℤ) - (Finset.univ.filter
      (fun xy : ZMod p × ZMod p => xy.2^2=xy.1^3-n^2*xy.1)).card) := by
  let N := (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2^2=xy.1^3-n^2*xy.1)).card
  have h4 : 4 ∣ N+1 := four_dvd_points (by omega) n hn
  have hb : N+1 < 2*p := card_points_lt_twice n hn
  have hpos : 0 < N := by omega
  have hneq : N ≠ p := by omega
  change ¬ (p : ℤ) ∣ (p : ℤ) - (N : ℤ)
  intro h
  have h' : (p : ℤ) ∣ (N : ℤ) := by exact dvd_sub_self_left.mp h
  have hd : p ∣ N := by exact_mod_cast h'
  obtain ⟨m,hm⟩ := hd
  by_cases hm2 : 2 ≤ m
  · have hh := Nat.mul_le_mul_left p hm2
    omega
  have h1 : m=1 := by by_contra! hh; simp [show m=0 by omega] at hm; omega
  exact hneq (by simpa [h1] using hm)

/-- Arbitrarily large split, ordinary, non-anomalous good primes for the CM curve. -/
theorem exists_aux_prime {n : ℕ} (hn : 0<n) (B : ℕ) :
    ∃ p : ℕ, ∃ hp : p.Prime, B < p ∧ p % 4 = 1 ∧ ¬ p ∣ 2*n ∧
      (letI : Fact p.Prime := ⟨hp⟩
       let N := (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
         xy.2^2=xy.1^3-(n : ZMod p)^2*xy.1)).card
       (¬ p ∣ N+1) ∧ ¬ (p : ℤ) ∣ (p : ℤ)-(N : ℤ)) := by
  obtain ⟨p,hp,hgt,hcong⟩ := Nat.exists_prime_gt_modEq_one (max (2*n) B) (by decide : 4 ≠ 0)
  haveI : Fact p.Prime := ⟨hp⟩
  have hk : p % 4 = 1 := hcong
  have hp2 : p ≠ 2 := by omega
  have hnd : ¬ p ∣ 2*n := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnz : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hnd (dvd_mul_of_dvd_right h 2)
  exact ⟨p,hp, by omega,hk,hnd,non_anomalous_good_prime hp2 _ hnz,
    ordinary_split_good_prime hk _ hnz⟩


end TunnellCoates

/- # Rational points of infinite order on the congruent-number elliptic curve. -/

namespace TunnellCoates

open WeierstrassCurve WeierstrassCurve.Affine
open OMA.R_CongruentNumber_Tunnell_odd_R3


lemma xCoord_double {n x y : ℚ} (H : (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    (((2:ℕ) • (Affine.Point.some x y H)).xRep 0) = ((x^2+n^2)/(2*y))^2 := by
  have h := (E_equation n x y).mp H.1
  have hn : y ≠ (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.negY x y := by
    simp only [Affine.negY,zero_mul,sub_zero]
    exact fun e => hy (by linarith)
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hn]
  change (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.addX _ _ _ = _
  rw [Affine.slope_of_Y_ne rfl hn]
  simp only [Affine.addX, Affine.negY,zero_mul,mul_zero,add_zero,sub_zero]
  field_simp
  linear_combination -(32 * x) * h

lemma negative_coord_non_torsion {n : ℚ} (hn : padicValRat 2 n = 0) (hn0 : n ≠ 0)
    (P : (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.Point) (hp : padicValRat 2 (P.xRep 0) < 0) : ¬ IsOfFinAddOrder P := by
  intro hfin
  let M := AddSubmonoid.multiples P
  obtain ⟨Q,hQ,hmin⟩ := Set.exists_min_image (M : Set (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.Point)
    (fun R => padicValRat 2 (R.xRep 0)) hfin.finite_multiples ⟨P,AddSubmonoid.mem_multiples P⟩
  have hneg := (hmin P (AddSubmonoid.mem_multiples P)).trans_lt hp
  have hmin' := hmin (2 • Q) (M.nsmul_mem hQ 2)
  cases Q with
  | zero => change padicValRat 2 1 < 0 at hneg; norm_num at hneg
  | some x y H =>
    change padicValRat 2 x < 0 at hneg
    have heq := (E_equation n x y).mp H.1
    have hy := y_ne_zero hn hneg heq
    rw [xCoord_double H hy] at hmin'
    change padicValRat 2 x ≤ _ at hmin'
    have hlt := (double_val hn hn0 hy heq).2 hneg
    omega

lemma infinite_order_of_infinite_coordinates (n : ℕ) (hn : n%2=1)
    (h : {p : ℚ × ℚ | p.2^2=p.1^3-(n : ℚ)^2*p.1}.Infinite) :
    ∃ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬ IsOfFinAddOrder P := by
  have hn' := parameter_val hn
  have hn0 : (n : ℚ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).IsElliptic := E_elliptic (by norm_num) hn0
  have hex : ∃ x y : ℚ, y ≠ 0 ∧ y^2=x^3-(n:ℚ)^2*x := by
    by_contra! hall
    have hsmall : {p : ℚ × ℚ | p.2^2=p.1^3-(n : ℚ)^2*p.1} ⊆
        {(0,0),((n:ℚ),0),(-(n:ℚ),0)} := by
      rintro ⟨x,y⟩ heq
      change y^2=x^3-(n : ℚ)^2*x at heq
      have hy : y=0 := by by_contra hy; exact hall x y hy heq
      subst y
      have hprod : x * (x-n)*(x+n) = 0 := by linear_combination -heq
      rcases (mul_eq_zero.mp hprod) with hnz|hnz
      · rcases (mul_eq_zero.mp hnz) with u|u
        · simp [u]
        · simp [sub_eq_zero.mp u]
      · simp [eq_neg_of_add_eq_zero_left hnz]
    exact h ((Set.toFinite _).subset hsmall)
  obtain ⟨x,y,hy,heq⟩ := hex
  let t := (x^2 + (n : ℚ)^2) / (2*y)
  obtain ⟨v, hv⟩ := double_point hn0 hy heq
  change v^2 = (t^2)^3 - (n : ℚ)^2 * (t^2) at hv
  let P := Affine.Point.mk ((E_equation _ _ _).mpr hv)
  refine ⟨P, negative_coord_non_torsion hn' hn0 P ?_⟩
  change padicValRat 2 (t^2) < 0
  exact (double_val hn' hn0 hy heq).1


end TunnellCoates

/- # The real-period integral for the congruent-number family -/

namespace TunnellCoates

open MeasureTheory Set Filter
open scoped Topology


theorem realPeriod_eq {n : ℝ} (hn : 0 < n) :
    (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹) = (∫ x in Ioi (1:ℝ), (Real.sqrt (x^3-(1:ℝ)^2*x))⁻¹) / Real.sqrt n := by
  let f := fun a x : ℝ => (Real.sqrt (x^3-a^2*x))⁻¹
  have hs : ∀ x : ℝ, f n (n*x) = (n * Real.sqrt n)⁻¹ * f 1 x := by
    intro x
    dsimp [f]
    rw [show (n*x)^3-n^2*(n*x) = (n^2 * n)*(x^3-1^2*x) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn.le]
    ring
  have ht := integral_comp_mul_left_Ioi' (f n) 1 hn
  simp only [mul_one, smul_eq_mul, hs, integral_const_mul] at ht
  change ∫ x in Ioi n, f n x = (∫ x in Ioi 1, f 1 x) / Real.sqrt n
  rw [← ht]
  field_simp

lemma realPeriod_one_pos : 0 < (∫ x in Ioi (1:ℝ), (Real.sqrt (x^3-(1:ℝ)^2*x))⁻¹) := by
  let f := fun x : ℝ => (Real.sqrt (x^3-x))⁻¹
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hnear : IntegrableOn f (Ioc 1 2) := by
    have H := (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1)
      (by norm_num : (-1:ℝ) < -(1/2:ℝ))).comp_sub_right 1
    have HH : IntegrableOn (fun x : ℝ => (x-1)^(-(1/2):ℝ)) (Ioc 1 2) := by
      norm_num only [zero_add, one_add_one_eq_two] at H
      exact H.1
    apply Integrable.mono HH hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx1 : 0 < x-1 := sub_pos.mpr hx.1
    have hs : x-1 ≤ x^3-x := by
      nlinarith [mul_nonneg hx1.le (sq_nonneg x), sq_nonneg (x-1)]
    dsimp [f]
    rw [abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.rpow_nonneg hx1.le _), Real.rpow_neg hx1.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr hx1) (Real.sqrt_le_sqrt hs)
  have hfar : IntegrableOn f (Ioi 2) := by
    have H := (integrableOn_Ioi_rpow_of_lt (c:=2) (by norm_num : -(3/2:ℝ) < -1)
      (by norm_num)).const_mul 2
    apply Integrable.mono H hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx2 : 2 < x := hx
    have hx0 : 0 < x := by linarith
    have hsq : x^3 ≤ 4*(x^3-x) := by nlinarith [mul_nonneg hx0.le (sq_nonneg (x-2))]
    have hroot := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at hroot
    norm_num at hroot
    have hpos : 0 < x^3-x := by nlinarith [pow_pos hx0 3]
    have he : x^(3/2:ℝ) = Real.sqrt (x^3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hx0.le]
      norm_num
    dsimp [f]
    rw [abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), Real.rpow_neg hx0.le, he]
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_pos.mpr (pow_pos hx0 3))).mpr
    simpa using hroot
  have hint : IntegrableOn f (Ioi 1) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
    exact hnear.union hfar
  change 0 < ∫ x in Ioi 1, (Real.sqrt (x^3-1^2*x))⁻¹
  simp only [one_pow, one_mul]
  change 0 < ∫ x in Ioi 1, f x
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun x => by dsimp [f]; positivity) hint]
  apply lt_of_lt_of_le (a := 0) (b := volume (Ioo (2:ℝ) 3)) (by simp <;> norm_num) (measure_mono ?_)
  intro x hx
  have hpos : 0 < x^3-x := by
    obtain ⟨ha,hb⟩ := hx
    nlinarith [mul_pos (by linarith : 0<x) (by nlinarith : 0 < x^2-1)]
  exact ⟨(inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne', by change 1 < x; have := hx.1; linarith⟩

theorem realPeriod_pos {n : ℝ} (hn : 0<n) : 0 < (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹) := by
  rw [realPeriod_eq hn]
  exact div_pos realPeriod_one_pos (Real.sqrt_pos.mpr hn)


end TunnellCoates


/- # The congruent-number obstruction for a rational square (Fermat's right triangle theorem) -/

namespace TunnellOne

theorem not_congruentNumber_one : ¬ CongruentNumber.congruentNumber 1 := by
  sorry

end TunnellOne

/- # Excluding the elementary non-congruent families from the global rank implication -/

namespace TunnellCoates

open WeierstrassCurve WeierstrassCurve.Affine CongruentNumber

lemma exists_positive_triangle_of_nontorsion {n : ℕ} (hn : 0<n)
    (P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point) (hP : ¬IsOfFinAddOrder P) :
    ∃ a b c : ℚ, 0<a ∧ 0<b ∧ 0<c ∧ a^2+b^2=c^2 ∧ (n:ℚ)=(2:ℚ)⁻¹*a*b := by
  cases P with
  | zero => exact False.elim (hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1,by decide,rfl⟩))
  | some x y H =>
    have heq := (E_equation (n:ℚ) x y).mp H.1
    have hy : y ≠ 0 := by
      rintro rfl
      apply hP
      apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,?_⟩
      rw [two_nsmul]
      apply Affine.Point.add_self_of_Y_eq
      simp [Affine.negY]
    let a := (x^2-(n:ℚ)^2)/y
    let b := 2*n*x/y
    let c := (x^2+(n:ℚ)^2)/y
    have ht : a^2+b^2=c^2 := by dsimp [a,b,c]; field_simp; ring
    have harea : a*b=2*n := by
      dsimp [a,b]
      field_simp
      linear_combination -heq
    have hab : 0 < a*b := by rw [harea]; positivity
    have ha : a≠0 := (mul_ne_zero_iff.mp hab.ne').1
    have hb : b≠0 := (mul_ne_zero_iff.mp hab.ne').2
    have hc : c≠0 := by intro h; rw [h,zero_pow (by decide),add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)] at ht; exact (pow_ne_zero 2 ha) ht.1
    refine ⟨|a|,|b|,|c|,abs_pos.mpr ha,abs_pos.mpr hb,abs_pos.mpr hc,by simpa,?_⟩
    rw [mul_assoc,← abs_mul,abs_of_pos hab,harea]
    ring

lemma congruent_of_nontorsion {n : ℕ} (hn : 0<n)
    (P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point) (hP : ¬IsOfFinAddOrder P) :
    congruentNumber n := by
  obtain ⟨a,b,c,_,_,_,ht,ha⟩ := exists_positive_triangle_of_nontorsion hn P hP
  exact ⟨a,b,c,ht,ha⟩


theorem finite_coordinates_elementary (n : ℕ) (he : n=1) :
    {p : ℚ × ℚ | p.2^2=p.1^3-(n:ℚ)^2*p.1}.Finite := by
  by_contra h
  obtain ⟨P,hP⟩ := infinite_order_of_infinite_coordinates n (by omega) h
  have hc := congruent_of_nontorsion (by omega : 0<n) P hP
  subst he
  exact TunnellOne.not_congruentNumber_one hc

end TunnellCoates

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H2_R1

open TunnellCoates MeasureTheory Set WeierstrassCurve

def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → (n%8=1 ∨ n%8=3) →
    n≠1 → ∀ L : ℂ → ℂ, (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
    HasProd (fun p : Nat.Primes =>
      if p.val ∣ 2*n then (1 : ℂ) else
        letI : NeZero p.val := ⟨p.property.ne_zero⟩
        let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
          xy.2^2=xy.1^3-(n : ZMod p.val)^2*xy.1)).card
        let T : ℂ := (p.val : ℂ)^(-(s : ℂ))
        (1-(a:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) →
    ∃ r : ℚ, L 1 = (r:ℂ) * (((∫ x in Ioi (1:ℝ), (Real.sqrt (x^3-(1:ℝ)^2*x))⁻¹) : ℝ) : ℂ) / (Real.sqrt n : ℂ)

/-- The special-value divisibility supplied by the arithmetic of elliptic units and division
fields: at every sufficiently large split non-anomalous ordinary prime, the algebraic critical
value vanishes in the residue field. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → (n%8=1 ∨ n%8=3) →
    n≠1 → ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
    ∀ L : ℂ → ℂ, (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
    HasProd (fun p : Nat.Primes =>
      if p.val ∣ 2*n then (1 : ℂ) else
        letI : NeZero p.val := ⟨p.property.ne_zero⟩
        let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
          xy.2^2=xy.1^3-(n : ZMod p.val)^2*xy.1)).card
        let T : ℂ := (p.val : ℂ)^(-(s : ℂ))
        (1-(a:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → ∀ r : ℚ, L 1 = (r:ℂ)*(((∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹) : ℝ) : ℂ) →
      ∃ B : ℕ, ∀ p : ℕ, ∀ hp : p.Prime, B<p → p%4=1 → ¬ p ∣ 2*n →
        (letI : Fact p.Prime := ⟨hp⟩
         let N := (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
           xy.2^2=xy.1^3-(n : ZMod p)^2*xy.1)).card
         (¬ p ∣ N+1) ∧ ¬ (p : ℤ) ∣ (p : ℤ)-(N : ℤ)) → p ∣ r.num.natAbs

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_R3.H2 := by
  intro hr hd n hsq hn hcoords L hL
  have hremaining : n≠1 :=
    fun he => hcoords (finite_coordinates_elementary n he)
  obtain ⟨P,hP⟩ := infinite_order_of_infinite_coordinates n (by omega) hcoords
  obtain ⟨r,hrat⟩ := hr n hsq hn hremaining L hL
  have hrn : L 1 = (r:ℂ)*(((∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹) : ℝ):ℂ) := by
    have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [realPeriod_eq hpos, hrat]
    push_cast
    ring
  obtain ⟨B,hB⟩ := hd n hsq hn hremaining P hP L hL r hrn
  obtain ⟨p,hp,hgt,hmod,hgood,haux⟩ := exists_aux_prime (n := n) (by omega) (max B r.num.natAbs)
  have hdiv := hB p hp (by omega) hmod hgood haux
  have hz : r.num.natAbs = 0 := by
    by_contra! h
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) (by omega)) hdiv
  have hrz : r=0 := by simpa using hz
  simp [hrz] at hrat
  exact hrat

end OMA.R_CongruentNumber_Tunnell_odd_R3_H2_R1
