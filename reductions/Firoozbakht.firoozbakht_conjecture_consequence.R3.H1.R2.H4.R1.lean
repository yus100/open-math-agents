import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2
import Mathlib

/-! The punctured block from 2573599/256 to 15000000 (indices 10126 to 32672085) from 4 punctured blocks. -/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2_H4_R1

open Real OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2 OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.Lane OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.Lane.Front

def H1 : Prop := ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 4973216 → τ i < τ (i+1)) ∧ τ 0 = 2573599/256 ∧
  τ 4973216 = 83906361/32 ∧
  ∀ i : ℕ, i < 4973216 →
    (let t : ℝ := (τ i : ℝ)
     let a : ℝ := √(t/(2*π))
     let p : ℝ := a - ⌊a⌋₊
     5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(10126+i) *
      (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
          cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
       + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
    ∨ (τ i, (10126+i) % 2) ∈ ([(1123536353/65536,0), (1397553207/65536,0), (1442842539/65536,0), (2174444078/65536,0), (3340100132/65536,0), (3753487557/65536,0), (4137760980/65536,1), (4369815019/65536,0), (4701087896/65536,1), (5175693019/65536,0), (11340511992/65536,0), (11944496940/65536,0), (12928219121/65536,1), (14345845616/65536,1), (15336531657/65536,0), (17699392611/65536,0), (17904020094/65536,0), (19837767230/65536,0), (23833553621/65536,0), (26334209232/65536,0), (28943962788/65536,0), (29723251861/65536,0), (30174276844/65536,0), (33519363625/65536,1), (36381453443/65536,1), (39317888998/65536,1), (42288804199/65536,0), (43471241858/65536,1), (46661894387/65536,1), (51370990014/65536,0), (71713562846/65536,0), (98356801923/65536,0), (116607733318/65536,1), (128566820535/65536,0), (139238140956/65536,0), (141547776041/65536,1), (145368634861/65536,1), (153159454435/65536,0)] : List (ℚ × ℕ))

def H2 : Prop := ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 9136647 → τ i < τ (i+1)) ∧ τ 0 = 83906361/32 ∧
  τ 9136647 = 879940299/128 ∧
  ∀ i : ℕ, i < 9136647 →
    (let t : ℝ := (τ i : ℝ)
     let a : ℝ := √(t/(2*π))
     let p : ℝ := a - ⌊a⌋₊
     5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(4983342+i) *
      (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
          cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
       + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
    ∨ (τ i, (4983342+i) % 2) ∈ ([(173734927542/65536,0), (243875898855/65536,0), (282907932640/65536,1), (317328186931/65536,0), (322862455311/65536,0), (429480431297/65536,1)] : List (ℚ × ℕ))

def H3 : Prop := ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 9215124 → τ i < τ (i+1)) ∧ τ 0 = 879940299/128 ∧
  τ 9215124 = 701722623/64 ∧
  ∀ i : ℕ, i < 9215124 →
    (let t : ℝ := (τ i : ℝ)
     let a : ℝ := √(t/(2*π))
     let p : ℝ := a - ⌊a⌋₊
     5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(14119989+i) *
      (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
          cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
       + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
    ∨ (τ i, (14119989+i) % 2) ∈ ([(615002592015/65536,0)] : List (ℚ × ℕ))

def H4 : Prop := ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 9336972 → τ i < τ (i+1)) ∧ τ 0 = 701722623/64 ∧
  τ 9336972 = 15000000 ∧
  ∀ i : ℕ, i < 9336972 →
    (let t : ℝ := (τ i : ℝ)
     let a : ℝ := √(t/(2*π))
     let p : ℝ := a - ⌊a⌋₊
     5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(23335113+i) *
      (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
          cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
       + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
    ∨ (τ i, (23335113+i) % 2) ∈ ([(747905162454/65536,1)] : List (ℚ × ℕ))

-- Front end, assembly: the block scalars.
namespace FrontAsm
open Finset
lemma sc_fl (a : ℕ) {d : ℕ} (hd : 0 < d) :
  ((a/d : ℕ) : ℝ) ≤ (a : ℝ)/d ∧ (a : ℝ)/d-1 < ((a/d : ℕ) : ℝ) := by
 have hd' : (0 : ℝ) < d := by exact_mod_cast hd
 refine ⟨Nat.cast_div_le, ?_⟩
 rw [div_sub_one hd'.ne', div_lt_iff₀ hd']
 have h := Nat.lt_mul_div_succ a hd
 have h' : (a : ℝ) < d*((a/d : ℕ)+1) := by exact_mod_cast h
 linarith only [h']
lemma sc_w {inv2pi : ℕ} (hI : |(inv2pi : ℝ)/2^128-1/(2*Real.pi)| ≤ 1/2^70) :
  0 < inv2pi ∧ |2*Real.pi*((inv2pi : ℝ)/2^128)-1| ≤ 8/2^70 := by
 have hp := Real.pi_gt_three
 have hp4 := Real.pi_lt_four
 have e : 2*Real.pi*((inv2pi : ℝ)/2^128)-1
   = 2*Real.pi*((inv2pi : ℝ)/2^128-1/(2*Real.pi)) := by field_simp
 have hw : |2*Real.pi*((inv2pi : ℝ)/2^128)-1| ≤ 8/2^70 := by
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2*Real.pi)]
  have := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 2*Real.pi)
  linarith only [this, hp4, (by positivity : (0 : ℝ) < 1/2^70)]
 refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, hw⟩
 rw [h0] at hw
 norm_num at hw
lemma sc_ratio {T v : ℝ} (hT : 0 ≤ T) (hv : |v-1| ≤ 1/2^65) : |T/v-T| ≤ T/2^60 := by
 obtain ⟨v1, v2⟩ := abs_le.mp hv
 have hv0 : 0 < v := by linarith only [v1, (by norm_num : (1 : ℝ)/2^65 < 1/2)]
 have m1 := mul_le_mul_of_nonneg_left v1 hT
 have m2 := mul_le_mul_of_nonneg_left v2 hT
 rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hv0, div_le_iff₀ hv0]
 constructor <;> nlinarith only [m1, m2, hT]
lemma sc_coef {inv2pi n1 d1 n2 d2 s : ℕ} {Q : ℝ}
  (hI : |(inv2pi : ℝ)/2^128-1/(2*Real.pi)| ≤ 1/2^70) (hs : 128 ≤ s)
  (h1 : 0 < d1) (h2 : 0 < d2) (hQ : (n1 : ℝ)/d1/2^s+(n2 : ℝ)/d2/2^s = Q) :
  |(((n1/d1+n2/d2)*inv2pi/2^s : ℕ) : ℝ)/2^128-Q/(2*Real.pi)|
   ≤ Q/2^70+3/2^128 := by
 obtain ⟨a1, a2⟩ := sc_fl n1 h1
 obtain ⟨b1, b2⟩ := sc_fl n2 h2
 obtain ⟨c1, c2⟩ := sc_fl ((n1/d1+n2/d2)*inv2pi) (by positivity : 0 < 2^s)
 rw [Nat.cast_pow, Nat.cast_ofNat] at c1 c2
 have hp := Real.pi_gt_three
 obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1/(2*Real.pi) := ⟨_, rfl⟩
 have hc6 : c ≤ 1/6 := by
  rw [hc, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hp]
 rw [div_eq_mul_one_div Q (2*Real.pi), ← hc]
 rw [← hc] at hI
 obtain ⟨i1, i2⟩ := abs_le.mp hI
 have hS : (0 : ℝ) < 2^s := by positivity
 have hS' : (2 : ℝ)^(128 : ℕ) ≤ 2^s := pow_le_pow_right₀ one_le_two hs
 have hI0 : 0 ≤ (inv2pi : ℝ)/2^128 := by positivity
 have hI1 : (inv2pi : ℝ)/2^128 ≤ 1 := by
  linarith only [i2, hc6, (by norm_num : (1 : ℝ)/2^70 ≤ 1/2)]
 obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((n1/d1+n2/d2 : ℕ) : ℝ)/2^s := ⟨_, rfl⟩
 have hXQ : X ≤ Q := by
  rw [hX, ← hQ, ← add_div]; push_cast
  exact div_le_div_of_nonneg_right (by linarith only [a1, b1]) hS.le
 have hQX : Q-2/2^s ≤ X := by
  rw [hX, ← hQ, ← add_div, ← sub_div]; push_cast
  exact div_le_div_of_nonneg_right (by linarith only [a2, b2]) hS.le
 have hX0 : 0 ≤ X := hX ▸ by positivity
 have e : (((n1/d1+n2/d2)*inv2pi : ℕ) : ℝ)/2^s/2^128 = X*((inv2pi : ℝ)/2^128) := by
  rw [hX]; push_cast; ring
 have u1 := div_le_div_of_nonneg_right c1 (by positivity : (0 : ℝ) ≤ 2^128)
 have u2 := div_le_div_of_nonneg_right c2.le (by positivity : (0 : ℝ) ≤ 2^128)
 rw [sub_div, e] at u2
 rw [e] at u1
 have t3 : 2/2^s ≤ 2/(2 : ℝ)^(128 : ℕ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hS'
 have m1 := mul_le_mul_of_nonneg_right hXQ hI0
 have m2 := mul_le_mul_of_nonneg_left i2 (hX0.trans hXQ)
 have m3 := mul_le_mul_of_nonneg_left i1 (hX0.trans hXQ)
 have m4 := mul_le_mul_of_nonneg_right hQX hI0
 have m5 := mul_le_mul_of_nonneg_left hI1 (by positivity : (0 : ℝ) ≤ 2/2^s)
 rw [abs_le]
 constructor
 ·
  linarith only [u2, m3, m4, m5, t3]
 ·
  linarith only [u1, m1, m2, (by positivity : (0 : ℝ) < 3/2^128)]
theorem sc_cg {x inv2pi KM : ℕ} (hI : |(inv2pi : ℝ)/2^128-1/(2*Real.pi)| ≤ 1/2^70)
  (hKM : KM ≤ 18)
  (hx : x = 23*2^(331-2*KM)/(10*(inv2pi*inv2pi))) :
  |(x : ℝ)/2^76-23/10*(2*Real.pi^2)/4^KM|
   ≤ 23/10*(2*Real.pi^2)/4^KM/2^60+1/2^76 := by
 obtain ⟨hpos, hw⟩ := sc_w hI
 have hi : (0 : ℝ) < inv2pi := by exact_mod_cast hpos
 have hp := Real.pi_pos
 obtain ⟨a1, a2⟩ := sc_fl (23*2^(331-2*KM)) (by positivity : 0 < 10*(inv2pi*inv2pi))
 rw [hx]
 obtain ⟨w, hwd⟩ : ∃ w : ℝ, w = 2*Real.pi*((inv2pi : ℝ)/2^128) := ⟨_, rfl⟩
 rw [← hwd] at hw
 obtain ⟨w1, w2⟩ := abs_le.mp hw
 obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 23/10*(2*Real.pi^2)/4^KM := ⟨_, rfl⟩
 have hP0 : 0 ≤ P := hP ▸ by positivity
 have hw0 : 0 < w := by linarith only [w1, (by norm_num : (8 : ℝ)/2^70 < 1/2)]
 have e : ((23*2^(331-2*KM) : ℕ) : ℝ)/((10*(inv2pi*inv2pi) : ℕ) : ℝ)/2^76 = P/w^2 := by
  have h4 : (2 : ℝ)^(331-2*KM)*4^KM = 2^331 := by
   rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
  rw [hP, hwd]; push_cast
  field_simp
  linear_combination h4
 have hr := abs_le.mp (sc_ratio hP0 (abs_le.mpr ⟨by nlinarith only [w1, w2], by nlinarith only [w1, w2]⟩ :
  |w^2-1| ≤ 1/2^65))
 have u1 := div_le_div_of_nonneg_right a1 (by positivity : (0 : ℝ) ≤ 2^76)
 have u2 := div_le_div_of_nonneg_right a2.le (by positivity : (0 : ℝ) ≤ 2^76)
 rw [sub_div, e] at u2
 rw [e] at u1
 rw [← hP, abs_le]
 constructor <;> linarith only [u1, u2, hr.1, hr.2]
theorem g0_real {inv2pi g0 : ℕ} (hI : |(inv2pi : ℝ)/2^128-1/(2*Real.pi)| ≤ 1/2^70)
  (h1 : g0*g0 ≤ inv2pi*10/2^32/23) (h2 : inv2pi*10/2^32/23 < (g0+1)*(g0+1)) :
  |(g0 : ℝ)-2^48/√(2*Real.pi*(23/10))| ≤ 2 := by
 have hp := Real.pi_gt_three
 have hp4 := Real.pi_lt_four
 obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1/(2*Real.pi) := ⟨_, rfl⟩
 have hc8 : 1/8 ≤ c := by
  rw [hc, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hp4]
 rw [← hc] at hI
 obtain ⟨i1, i2⟩ := abs_le.mp hI
 obtain ⟨a1, a2⟩ := sc_fl (inv2pi*10) (by positivity : 0 < 2^32)
 obtain ⟨b1, b2⟩ := sc_fl (inv2pi*10/2^32) (by norm_num : 0 < 23)
 obtain ⟨n, hn⟩ : ∃ n : ℕ, n = inv2pi*10/2^32/23 := ⟨_, rfl⟩
 rw [← hn] at h1 h2 b1 b2
 push_cast at a1 a2 b1 b2
 have r1 : (g0 : ℝ)^2 ≤ n := by rw [sq]; exact_mod_cast h1
 have r2 : (n : ℝ) < ((g0 : ℝ)+1)^2 := by rw [sq]; exact_mod_cast h2
 obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 2^48/√(2*Real.pi*(23/10)) := ⟨_, rfl⟩
 have hτ0 : 0 < τ := hτ ▸ by positivity
 have hτ2 : τ^2 = 2^96*(10/23)*c := by
  rw [hτ, div_pow, Real.sq_sqrt (by positivity), hc]; field_simp
 have nlo : τ^2-2^26 ≤ n := by linarith only [a2, b2, i1, hτ2]
 have nhi : (n : ℝ) ≤ τ^2+2^26 := by linarith only [a1, b1, i2, hτ2]
 have hτ45 : (2 : ℝ)^45 ≤ τ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero hτ0.le ?_
  rw [hτ2]; linarith only [hc8]
 rw [← hτ, abs_le]
 constructor
 ·
  have : τ-1 < (g0 : ℝ)+1 :=
   lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith only [r2, nlo, hτ45])
  linarith only [this]
 ·
  have : (g0 : ℝ) ≤ τ+1 :=
   le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by nlinarith only [r1, nhi, hτ45])
  linarith only [this]
theorem sc_c1 {x inv2pi hn logh fsh : ℕ} {H : ℝ}
  (hI : |(inv2pi : ℝ)/2^128-1/(2*Real.pi)| ≤ 1/2^70) (hH : H = (hn : ℝ)/2^logh)
  (hfsh : fsh ≤ 2^80)
  (hx : x = fsh*(hn*inv2pi/2^(50+logh))/2^30) :
  |(x : ℝ)/2^128-(fsh : ℝ)/2^80*H/(2*Real.pi)|
   ≤ H/2^70+2/2^78 := by
 obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1/(2*Real.pi) := ⟨_, rfl⟩
 rw [div_eq_mul_one_div _ (2*Real.pi), ← hc]
 rw [← hc] at hI
 obtain ⟨i1, i2⟩ := abs_le.mp hI
 obtain ⟨a1, a2⟩ := sc_fl (hn*inv2pi) (by positivity : 0 < 2^(50+logh))
 obtain ⟨b1, b2⟩ := sc_fl (fsh*(hn*inv2pi/2^(50+logh))) (by positivity : 0 < 2^30)
 rw [hx]
 obtain ⟨m, hm⟩ : ∃ m : ℕ, m = hn*inv2pi/2^(50+logh) := ⟨_, rfl⟩
 rw [← hm] at a1 a2 b1 b2 ⊢
 have hH0 : 0 ≤ H := hH ▸ by positivity
 obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (fsh : ℝ)/2^80 := ⟨_, rfl⟩
 have hF0 : 0 ≤ F := hF ▸ by positivity
 have hF1 : F ≤ 1 := by
  rw [hF, div_le_one (by positivity)]; exact_mod_cast hfsh
 have e : ((hn*inv2pi : ℕ) : ℝ)/((2^(50+logh) : ℕ) : ℝ)
   = H*((inv2pi : ℝ)/2^128)*2^78 := by
  rw [hH]; push_cast; rw [pow_add]; field_simp
 rw [e] at a1 a2
 have e2 : ((fsh*m : ℕ) : ℝ)/((2^30 : ℕ) : ℝ)/2^128 = F*(m : ℝ)/2^78 := by
  rw [hF]; push_cast; ring
 have u1 := div_le_div_of_nonneg_right b1 (by positivity : (0 : ℝ) ≤ 2^128)
 have u2 := div_le_div_of_nonneg_right b2.le (by positivity : (0 : ℝ) ≤ 2^128)
 rw [sub_div, e2] at u2
 rw [e2] at u1
 rw [← hF]
 have m1 := mul_le_mul_of_nonneg_left a1 hF0
 have m2 := mul_le_mul_of_nonneg_left a2.le hF0
 have m3 := mul_le_mul_of_nonneg_left i2 (mul_nonneg hF0 hH0)
 have m4 := mul_le_mul_of_nonneg_left i1 (mul_nonneg hF0 hH0)
 have m5 := mul_le_mul_of_nonneg_right hF1 (by positivity : (0 : ℝ) ≤ H/2^70)
 rw [abs_le]
 constructor
 ·
  linarith only [u2, m2, m4, m5, hF1]
 ·
  linarith only [u1, m1, m3, m5]
theorem sc_c2 {x inv2pi mc hn logh : ℕ} {tc H : ℝ}
  (hI : |(inv2pi : ℝ)/2^128-1/(2*Real.pi)| ≤ 1/2^70) (hmc : 1 ≤ mc)
  (htc : tc = (mc : ℝ)/2^logh) (hH : H = (hn : ℝ)/2^logh)
  (hx : x = (hn*hn*2^128/(4*(mc*2^logh))
    + hn*hn*2^(128+logh)/(48*(mc*(mc*mc))))*inv2pi/2^128) :
  |(x : ℝ)/2^128-(1/(2*tc)+1/(24*tc^3))*H^2/2/(2*Real.pi)|
   ≤ (1/(2*tc)+1/(24*tc^3))*H^2/2/2^70+3/2^128 := by
 have hm : (0 : ℝ) < mc := by exact_mod_cast hmc
 rw [hx]
 refine sc_coef hI le_rfl (by positivity) (by positivity) ?_
 rw [htc, hH]; push_cast; rw [pow_add]; field_simp; ring
theorem sc_c3 {x inv2pi mc hn logh : ℕ} {tc H : ℝ}
  (hI : |(inv2pi : ℝ)/2^128-1/(2*Real.pi)| ≤ 1/2^70) (hmc : 1 ≤ mc)
  (htc : tc = (mc : ℝ)/2^logh) (hH : H = (hn : ℝ)/2^logh)
  (hx : x = (hn*(hn*hn)*2^192/(12*(mc*mc*2^logh))
    + hn*(hn*hn)*2^(192+logh)/(48*(mc*mc*(mc*mc))))*inv2pi/2^192) :
  |(x : ℝ)/2^128
    - (1/(2*tc^2)+1/(8*tc^4))*H^3/6/(2*Real.pi)|
   ≤ (1/(2*tc^2)+1/(8*tc^4))*H^3/6/2^70+3/2^128 := by
 have hm : (0 : ℝ) < mc := by exact_mod_cast hmc
 rw [hx]
 refine sc_coef hI (by norm_num) (by positivity) (by positivity) ?_
 rw [htc, hH]; push_cast; rw [pow_add]; field_simp; ring
theorem sc_c4 {x inv2pi mc hn logh : ℕ} {tc H : ℝ}
  (hI : |(inv2pi : ℝ)/2^128-1/(2*Real.pi)| ≤ 1/2^70) (hmc : 1 ≤ mc)
  (htc : tc = (mc : ℝ)/2^logh) (hH : H = (hn : ℝ)/2^logh)
  (hx : x = (hn*hn*(hn*hn)*2^256/(24*(mc*(mc*mc)*2^logh))
    + hn*hn*(hn*hn)*2^(256+logh)/(48*(mc*(mc*mc*(mc*mc)))))*inv2pi/2^256) :
  |(x : ℝ)/2^128
    - (1/tc^3+1/(2*tc^5))*H^4/24/(2*Real.pi)|
   ≤ (1/tc^3+1/(2*tc^5))*H^4/24/2^70+3/2^128 := by
 have hm : (0 : ℝ) < mc := by exact_mod_cast hmc
 rw [hx]
 refine sc_coef hI (by norm_num) (by positivity) (by positivity) ?_
 rw [htc, hH]; push_cast; rw [pow_add]; field_simp; ring
theorem sc_c2pi {x inv2pi : ℕ} (hI : |(inv2pi : ℝ)/2^128-1/(2*Real.pi)| ≤ 1/2^70)
  (hx : x = 2^150/inv2pi) :
  |(x : ℝ)-2*Real.pi*2^22| ≤ 2 := by
 obtain ⟨hpos, hw⟩ := sc_w hI
 have hi : (0 : ℝ) < inv2pi := by exact_mod_cast hpos
 have hp4 := Real.pi_lt_four
 obtain ⟨a1, a2⟩ := sc_fl (2^150) hpos
 rw [hx]
 obtain ⟨w, hwd⟩ : ∃ w : ℝ, w = 2*Real.pi*((inv2pi : ℝ)/2^128) := ⟨_, rfl⟩
 rw [← hwd] at hw
 have hw0 : w ≠ 0 := fun h => by rw [h] at hw; norm_num at hw
 obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2*Real.pi*2^22 := ⟨_, rfl⟩
 have e : ((2^150 : ℕ) : ℝ)/(inv2pi : ℝ) = T/w := by
  rw [hT, hwd]; push_cast; field_simp; norm_num
 rw [e] at a1 a2
 rw [← hT]
 have hT0 : 0 ≤ T := hT ▸ by positivity
 have hT2 : T ≤ 2^25 := by rw [hT]; linarith only [hp4]
 have hr := abs_le.mp (sc_ratio hT0 (hw.trans (by norm_num)))
 rw [abs_le]
 constructor <;> linarith only [a1, a2, hr.1, hr.2, hT2]
end FrontAsm

-- Front end, assembly: record-free steps of the closing statement.
namespace FrontAsm
open Finset
theorem stg_cut {f : ℕ} {v : ℝ} (h : |(f : ℝ)-2^80*v| ≤ 1) : |((f/2^40 : ℕ) : ℝ)-2^40*v| ≤ 1 := by
 have e : (f : ℝ) = 2^40*(f/2^40 : ℕ)+(f%2^40 : ℕ) := by
  exact_mod_cast (Nat.div_add_mod f (2^40)).symm
 have h1 : ((f%2^40 : ℕ) : ℝ)+1 ≤ 2^40 := by exact_mod_cast Nat.mod_lt f (by simp)
 have h0 : (0 : ℝ) ≤ (f%2^40 : ℕ) := Nat.cast_nonneg _
 generalize ((f/2^40 : ℕ) : ℝ) = Q at *
 generalize ((f%2^40 : ℕ) : ℝ) = R at *
 rw [abs_le] at h ⊢
 norm_num at e h1 h ⊢
 constructor <;> linarith
theorem stg_ds {cD cS : ℕ → ℕ → ℕ → ℕ} {ds : ℕ}
  (cD_def : ∀ ds FS b, cD ds FS b = Nat.shiftRight (Nat.land (Nat.shiftRight ds (Nat.mul 192 b))
   79228162514264337593543950335) (Nat.sub 80 FS))
  (cS_def : ∀ ds FS b, cS ds FS b = Nat.shiftRight (Nat.land (Nat.shiftRight ds (Nat.add (Nat.mul 192 b) 96))
   79228162514264337593543950335) (Nat.sub 80 FS))
  (hds : ∀ b, 1 ≤ b → b ≤ 72 →
   |((ds/2^(192*b)%2^96 : ℕ) : ℝ)-2^80*(1-Real.cos (2*Real.pi/2^b))| ≤ 1 ∧
   |((ds/2^(192*b+96)%2^96 : ℕ) : ℝ)-2^80*Real.sin (2*Real.pi/2^b)| ≤ 1) :
  ∀ b, 2 ≤ b → b ≤ 19 →
   |(cD ds 40 b : ℝ)-2^40*(1-Real.cos (2*Real.pi/2^b))| ≤ 1 ∧
   |(cS ds 40 b : ℝ)-2^40*Real.sin (2*Real.pi/2^b)| ≤ 1 := by
 intro b h2 h19
 have e : ∀ x : ℕ, Nat.shiftRight (Nat.land x 79228162514264337593543950335) (Nat.sub 80 40)
   = x%2^96/2^40 := fun x => by
  show (x&&&(2^96-1))>>>40 = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
 have e1 : cD ds 40 b = ds/2^(192*b)%2^96/2^40 := by
  rw [cD_def, e]; show ds>>>(192*b)%2^96/2^40 = _
  rw [Nat.shiftRight_eq_div_pow]
 have e2 : cS ds 40 b = ds/2^(192*b+96)%2^96/2^40 := by
  rw [cS_def, e]; show ds>>>(192*b+96)%2^96/2^40 = _
  rw [Nat.shiftRight_eq_div_pow]
 obtain ⟨h, h'⟩ := hds b (by omega) (by omega)
 rw [e1, e2]
 exact ⟨stg_cut h, stg_cut h'⟩
theorem stg_cg {cg KM J : ℕ} (hKM7 : 7 ≤ KM) (hKM : KM ≤ 18) (hJM : 2*J ≤ 2^KM)
  (h : |(cg : ℝ)/2^76-23/10*(2*Real.pi^2)/4^KM|
   ≤ 23/10*(2*Real.pi^2)/4^KM/2^60+1/2^76) :
  cg*(J/2)^2 < 2^78 ∧ cg*J ≤ 2^78 ∧ 0 < cg ∧ 2*cg < 2^78 := by
 have hpi3 := Real.pi_gt_three
 have hpi := Real.pi_lt_d2
 obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2^KM := ⟨_, rfl⟩
 have hM7 : 2^7 ≤ M := by rw [hM]; exact Nat.pow_le_pow_right (by norm_num) hKM7
 have hM18 : M ≤ 2^18 := by rw [hM]; exact Nat.pow_le_pow_right (by norm_num) hKM
 have e4 : (4 : ℝ)^KM = (M : ℝ)*M := by
  rw [hM]; push_cast; rw [← mul_pow]; norm_num
 rw [e4] at h
 have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
 have hMr : (0 : ℝ) < (M : ℝ)*M := mul_pos hM0 hM0
 obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 23/10*(2*Real.pi^2) := ⟨_, rfl⟩
 rw [← hG] at h
 have hG1 : 41 ≤ G := by rw [hG]; nlinarith only [hpi3]
 have hG2 : G ≤ 46 := by rw [hG]; nlinarith only [hpi, hpi3]
 obtain ⟨ha, hb⟩ := abs_le.mp h
 have hMM : ((M*M : ℕ) : ℝ) ≤ 2^36 := by
  have : M*M ≤ 2^36 := by nlinarith only [hM18]
  exact_mod_cast this
 push_cast at hMM
 have hup : cg*(M*M) ≤ 47*2^76 := by
  have : (cg : ℝ)*((M : ℝ)*M) ≤ 47*2^76 := by
   have h1 : (cg : ℝ)/2^76 ≤ G/((M : ℝ)*M)*(1+1/2^60)+1/2^76 := by
    have : G/((M : ℝ)*M)/2^60 = G/((M : ℝ)*M)*(1/2^60) := by ring
    linarith only [hb, this]
   have h2 : (cg : ℝ)/2^76*((M : ℝ)*M) ≤ G*(1+1/2^60)+(M : ℝ)*M/2^76 := by
    have := mul_le_mul_of_nonneg_right h1 hMr.le
    have e : (G/((M : ℝ)*M)*(1+1/2^60)+1/2^76)*((M : ℝ)*M)
     = G*(1+1/2^60)+(M : ℝ)*M/2^76 := by field_simp
    linarith only [this, e]
   have e : (cg : ℝ)/2^76*((M : ℝ)*M) = (cg : ℝ)*((M : ℝ)*M)/2^76 := by ring
   rw [e, div_le_iff₀ (by positivity)] at h2
   nlinarith only [h2, hG2, hMM]
  exact_mod_cast this
 have hlow : 0 < cg := by
  rcases Nat.eq_zero_or_pos cg with h0 | h0
  ·
   exfalso
   rw [h0, Nat.cast_zero, zero_div] at ha
   have h1 : G/((M : ℝ)*M)*(1-1/2^60) ≤ 1/2^76 := by
    have : G/((M : ℝ)*M)/2^60 = G/((M : ℝ)*M)*(1/2^60) := by ring
    linarith only [ha, this]
   have h2 : 41/2^36 ≤ G/((M : ℝ)*M) := by
    rw [div_le_div_iff₀ (by norm_num) hMr]; nlinarith only [hG1, hMM]
   nlinarith only [h1, h2]
  ·
   exact h0
 have hJ4 : 4*(J/2) ≤ M := by rw [hM]; omega
 refine ⟨?_, ?_, hlow, ?_⟩
 ·
  have h1 : 16*(cg*(J/2)^2) ≤ cg*(M*M) := by
   have := Nat.mul_le_mul_left cg (Nat.mul_le_mul hJ4 hJ4)
   calc
    16*(cg*(J/2)^2) = cg*(4*(J/2)*(4*(J/2))) := by ring
    _ ≤ cg*(M*M) := this
  omega
 ·
  have h1 : cg*M*2^7 ≤ cg*(M*M) := by
   rw [mul_assoc]; exact Nat.mul_le_mul_left cg (Nat.mul_le_mul_left M hM7)
  have h2 : cg*J*2 ≤ cg*M := by
   rw [mul_assoc]; exact Nat.mul_le_mul_left cg (by rw [hM]; omega)
  omega
 ·
  have h1 : cg*2^14 ≤ cg*(M*M) :=
   Nat.mul_le_mul_left cg (by nlinarith only [hM7])
  omega
theorem stg_c3 {c3 : ℕ} {tc H : ℝ} (htc : 4/5 ≤ tc) (hH : 0 < H) (hH8 : H ≤ 8) (hD : 4*H < tc)
  (h : |(c3 : ℝ)/2^128-(1/(2*tc^2)+1/(8*tc^4))*H^3/6/(2*Real.pi)|
   ≤ (1/(2*tc^2)+1/(8*tc^4))*H^3/6/2^70+3/2^128) :
  c3 ≤ 2^128 := by
 have hpi3 := Real.pi_gt_three
 have htc0 : 0 < tc := by linarith only [htc]
 obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1/(2*tc^2)+1/(8*tc^4))*H^3 := ⟨_, rfl⟩
 rw [← hA] at h
 have hA0 : 0 ≤ A := by rw [hA]; positivity
 have hH3 : H^3 ≤ tc^2/2 := by nlinarith only [hH, hH8, hD, mul_pos hH hH, htc0]
 have hA1 : A ≤ 1 := by
  have e : A = H^3/(2*tc^2)+H^3/(8*tc^4) := by rw [hA]; ring
  have h1 : H^3/(2*tc^2) ≤ 1/4 := by
   rw [div_le_iff₀ (by positivity)]; linarith only [hH3]
  have h2 : H^3/(8*tc^4) ≤ 1/4 := by
   rw [div_le_iff₀ (by positivity)]
   have h2 : 16/25 ≤ tc^2 := by nlinarith only [htc]
   have : tc^2 ≤ 2*tc^4 := by nlinarith only [mul_nonneg (sq_nonneg tc) (sub_nonneg.mpr h2), sq_nonneg tc]
   linarith only [hH3, this, pow_nonneg htc0.le 4]
  linarith only [e, h1, h2]
 have h1 : A/6/(2*Real.pi) ≤ 1/36 := by
  rw [div_div, div_le_iff₀ (by positivity)]; nlinarith only [hA1, hpi3, hA0]
 have h2 : A/6/2^70 ≤ 1/2^70 := by
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hA1]
 have h3 : (c3 : ℝ)/2^128 ≤ 1 := by
  have := (abs_le.mp h).2
  norm_num at h2 ⊢
  linarith only [this, h1, h2]
 rw [div_le_one (by positivity)] at h3
 exact_mod_cast h3
theorem stg_block {mc hn logh J : ℕ} {tc H : ℝ} (htc : tc = (mc : ℝ)/2^logh) (hH : H = (hn : ℝ)/2^logh)
  (hhn : 1 ≤ hn) (hJ8 : 8 ≤ J) (hD : (J : ℝ)/2*H < tc) : 0 < H ∧ 4*H < tc ∧ 1 ≤ mc := by
 have hH0 : 0 < H := by rw [hH]; exact div_pos (by exact_mod_cast hhn) (by positivity)
 have hD4 : 4*H < tc := by
  have : (4 : ℝ) ≤ (J : ℝ)/2 := by
   have : (8 : ℝ) ≤ J := by exact_mod_cast hJ8
   linarith only [this]
  nlinarith only [hD, this, hH0]
 refine ⟨hH0, hD4, ?_⟩
 rcases Nat.eq_zero_or_pos mc with h | h
 ·
  exfalso; rw [htc, h] at hD4; norm_num at hD4; linarith only [hD4, hH0]
 ·
  exact h
theorem stg_et {d : ℕ → ℕ} {r : ℕ → ℝ}
  (hd : ∀ f < 51, d f ≤ 2^46 ∧ 0 < r f ∧ r f ≤ 1 ∧ |(d f : ℝ)-2^46*(1-r f)| ≤ 1 ∧
   |r f-Real.exp (-((2 : ℝ)^f/2^46))| ≤ 2^f*(3/2^160+1/2^(4*46))) :
  ∀ f < 51, d f ≤ 2^46 ∧ 0 < r f ∧ r f ≤ 1 ∧ |(d f : ℝ)-2^46*(1-r f)| ≤ 1 ∧
   |r f-Real.exp (-((2 : ℝ)^f/2^46))| ≤ 2^f/2^150 := fun f hf => by
 obtain ⟨a1, a2, a3, a4, a5⟩ := hd f hf
 refine ⟨a1, a2, a3, a4, a5.trans ?_⟩
 rw [div_eq_mul_one_div]
 exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
theorem stg_tab {a : ℕ → ℕ → ℕ → ℕ} {hb : ℝ → ℝ → ℝ → ℕ → ℝ}
  (h : ∀ q < 64, ∀ k < 4, ∀ i < 22, a q k i ≤ 2^39 ∧
   |(a q k i : ℝ)-2^40*hb (23/10) (1/64) ((i : ℝ)-10-(q : ℝ)/64) k| ≤ 20) :
  ∀ q < 2^6, ∀ kk < 4, ∀ i < 2*11, a q kk i ≤ 2^(40-1) ∧
   |(a q kk i : ℝ)-2^40*hb (23/10) (1/2^6) ((i : ℝ)-(((11 : ℕ) : ℝ)-1)-(q : ℝ)/2^6) kk|
    ≤ 20 := fun q hq kk hk i hi => by
 have h := h q hq kk hk i hi
 rw [show ((1 : ℝ)/2^6) = 1/64 by norm_num, show (((11 : ℕ) : ℝ)-1) = 10 by norm_num,
  show ((2 : ℝ)^6) = 64 by norm_num]
 exact h
theorem stg_wv {N : ℕ} {wv : ℕ → ℕ → ℕ} {pos : ℕ → ℕ} {gw : ℝ → ℝ → ℝ}
  (h : ∀ i < N, ∀ j < 2*11, wv i j ≤ 2^(40-1) ∧
   |(wv i j : ℝ)-2^40*gw (23/10) ((j : ℝ)-(((11 : ℕ) : ℝ)-1)-((pos i%2^32 : ℕ) : ℝ)/2^32)|
    ≤ 20+2^40*(3/(23/10)^2)/(384*2^(4*6)) / √(2*Real.pi*(23/10))+1
     + 2^(40+1)/2^(3*26-40)) :
  ∀ i < N, ∀ n < 22, wv i n ≤ 2^39 ∧
   |(wv i n : ℝ)-2^40*gw (23/10) ((n : ℝ)-10-((pos i%2^32 : ℕ) : ℝ)/2^32)|
    ≤ 2^40*(29/2^40+3/(23/10)^2/(384*2^24) / √(2*Real.pi*(23/10))) :=
 fun i hi n hn => by
  obtain ⟨u1, u2⟩ := h i hi n hn
  refine ⟨u1, ?_⟩
  rw [show (((11 : ℕ) : ℝ)-1) = 10 by norm_num] at u2
  refine u2.trans (le_of_eq ?_)
  generalize √(2*Real.pi*(23/10)) = R
  norm_num
  ring
theorem stg_hb (gw : ℝ → ℝ → ℝ) : ∃ hb : ℝ → ℝ → ℝ → ℕ → ℝ, ∀ (s h u : ℝ) (k : ℕ), hb s h u k =
 if k = 0 then gw s u else if k = 1 then gw s u*(1+u*h/(3*s))
 else if k = 2 then gw s (u-h)*(1-(u-h)*h/(3*s)) else gw s (u-h) := ⟨_, fun _ _ _ _ => rfl⟩
theorem stg_pk {A W J : ℕ} {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ} {f : ℕ → ℕ} (h : A = pack W J f) :
 ∃ g : ℕ → ℕ, A = pack W J g ∧ g = f := ⟨f, h, rfl⟩
theorem stg_anti {N : ℕ} {f : ℕ → ℕ} (h : ∀ i, i+1 < N → f (i+1) ≤ f i) : ∀ i < N, f i ≤ f 0 :=
 fun i => Nat.rec (fun _ => le_rfl) (fun i ih hi => (h i hi).trans (ih (by omega))) i
theorem stg_fit {MB : ℕ} (h : MB ≤ 2^18) :
  10*MB*2^42*2^32+2^94 < 2^96 ∧ 2*MB*2^42*2^32 ≤ 2^94 := by
 constructor <;> omega
theorem conv_lt {MB : ℕ} {a b p q : ℕ → ℕ} (hMB : MB ≤ 2^18) (ha : ∀ i < MB, a i ≤ 2*2^42)
  (hb : ∀ i < MB, b i ≤ 2*2^42) (hp : ∀ i < MB, p i ≤ 2*2^32) (hq : ∀ i < MB, q i ≤ 2*2^32) :
  ((∑ i ∈ range MB, (((a i : ℤ)-(2^42 : ℕ))*((p i : ℤ)-(2^32 : ℕ))
    + ((b i : ℤ)-(2^42 : ℕ))*((q i : ℤ)-(2^32 : ℕ))))+(2^94 : ℕ)).toNat < 2^95 := by
 have key : ∀ u v : ℕ, u ≤ 2*2^42 → v ≤ 2*2^32 →
   ((u : ℤ)-(2^42 : ℕ))*((v : ℤ)-(2^32 : ℕ)) ≤ 2^74 := fun u v hu hv => by
  zify at hu hv
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hu) (Int.natCast_nonneg v), mul_nonneg (Int.natCast_nonneg u) (sub_nonneg.2 hv)]
 have hs : (∑ i ∈ range MB, (((a i : ℤ)-(2^42 : ℕ))*((p i : ℤ)-(2^32 : ℕ))
   + ((b i : ℤ)-(2^42 : ℕ))*((q i : ℤ)-(2^32 : ℕ)))) ≤ (MB : ℤ)*2^75 := by
  have h := sum_le_card_nsmul (range MB) (fun i => (((a i : ℤ)-(2^42 : ℕ))*((p i : ℤ)-(2^32 : ℕ))
   + ((b i : ℤ)-(2^42 : ℕ))*((q i : ℤ)-(2^32 : ℕ)))) (2^75) (fun i hi => by
    have hi' := mem_range.mp hi
    have := key (a i) (p i) (ha i hi') (hp i hi')
    have := key (b i) (q i) (hb i hi') (hq i hi')
    linarith)
  rw [card_range, nsmul_eq_mul] at h
  exact h
 have hM : (MB : ℤ) ≤ 2^18 := by exact_mod_cast hMB
 rw [Int.toNat_lt' (by norm_num)]
 push_cast at hs ⊢
 linarith
theorem first_pos {N KM gr0 : ℕ} {H a : ℝ} (hN : 1 ≤ N) (hKM7 : 7 ≤ KM) (hKM : KM ≤ 18) (hH : 0 < H)
  (hlo : 1/2^40 ≤ H*(a-Real.log N)) (hhi : H*a ≤ 3*Real.pi/2) (hg : gr0 < 2^72)
  (hz : ∃ z : ℤ, |(gr0 : ℝ)/2^72+z-H*(a-Real.log ((0+1 : ℕ) : ℝ))/(2*Real.pi)| ≤ 1/2^64) :
  gr0/2^(40-KM)/2^32+22 ≤ 2^KM ∧ gr0/2^(40-KM)/2^32+23 < 2^18 := by
 have hpi3 := Real.pi_gt_three
 have hpi4 := Real.pi_le_four
 have hP : (0 : ℝ) < 2*Real.pi := by positivity
 have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
 obtain ⟨z, hz⟩ := hz
 rw [show Real.log ((0+1 : ℕ) : ℝ) = 0 by norm_num, sub_zero] at hz
 obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = H*a/(2*Real.pi) := ⟨_, rfl⟩
 rw [← hν] at hz
 have hν1 : ν ≤ 3/4 := by
  rw [hν, div_le_iff₀ hP]; linarith only [hhi]
 have hν0 : 1/2^43 ≤ ν := by
  rw [hν, le_div_iff₀ hP]
  have : H*(a-Real.log N) ≤ H*a := by nlinarith only [hH, hlN]
  nlinarith only [hlo, this, hpi4]
 have hg0 : (0 : ℝ) ≤ (gr0 : ℝ)/2^72 := by positivity
 have hg1 : (gr0 : ℝ)/2^72 < 1 := by
  rw [div_lt_one (by positivity)]; exact_mod_cast hg
 have hab := abs_le.mp hz
 have hz0 : z = 0 := by
  have h1 : (z : ℝ) < 1 := by linarith only [hab.2, hν1, hg0]
  have h2 : (-1 : ℝ) < z := by
   have : (1 : ℝ)/2^64 < 1/2^43 := by norm_num
   linarith only [hab.1, hν0, hg1, this]
  have h1' : z < 1 := by exact_mod_cast h1
  have h2' : -1 < z := by exact_mod_cast h2
  omega
 rw [hz0, Int.cast_zero, add_zero] at hab
 have hgr : gr0 ≤ 3*2^70+2^8 := by
  have : (gr0 : ℝ) ≤ ((3*2^70+2^8 : ℕ) : ℝ) := by
   push_cast
   have h := hab.2
   rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)] at h
   nlinarith only [h, hν1]
  exact_mod_cast this
 obtain ⟨k, rfl⟩ : ∃ k, KM = k+2 := ⟨KM-2, by omega⟩
 have e1 : 40-(k+2)+32 = 70-k := by omega
 rw [Nat.div_div_eq_div_mul, ← pow_add, e1]
 have hk1 : (2 : ℕ)^5 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
 have hk2 : (2 : ℕ)^k ≤ 2^16 := Nat.pow_le_pow_right (by norm_num) (by omega)
 have hk3 : (2 : ℕ)^54 ≤ 2^(70-k) := Nat.pow_le_pow_right (by norm_num) (by omega)
 have hk4 : (2 : ℕ)^k*2^(70-k) = 2^70 := by rw [← pow_add]; congr 1; omega
 have hq : gr0/2^(70-k) ≤ 3*2^k := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by positivity)]
  have : (3*2^k+1)*2^(70-k) = 3*2^70+2^(70-k) := by rw [add_mul, mul_assoc, hk4, one_mul]
  rw [this]; omega
 have e2 : (2 : ℕ)^(k+2) = 4*2^k := by rw [pow_add]; ring
 rw [e2]
 constructor <;> omega
end FrontAsm

-- Front end, analytic half: position.
namespace FrontAsm
theorem pos_real_exp_two : Real.exp 2 < 15/2 := by
 have h := Real.exp_one_lt_d9
 have h0 := Real.exp_pos 1
 rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
 nlinarith only [h, h0]
section
variable {th1 : ℝ → ℝ} (th1_def : ∀ u : ℝ, th1 u = Real.log (u/(2*Real.pi))/2-1/(48*u^2))
include th1_def
theorem block_facts {N J fsh : ℕ} {tc H : ℝ} (hN : 1 ≤ N) (hJ8 : 8 ≤ J) (hH : 0 < H)
  (hD : (J : ℝ)/2*H < tc) (hfsh : fsh ≤ 2^80)
  (hlo : 1/2^40 ≤ H*(th1 tc+(fsh : ℝ)/2^80-Real.log N))
  (hhi : H*(th1 tc+(fsh : ℝ)/2^80) ≤ 3*Real.pi/2) :
  4/5 ≤ tc ∧ (fsh : ℝ)/2^80*H ≤ 2*Real.pi := by
 have hpi3 := Real.pi_gt_three
 have hJ : (8 : ℝ) ≤ J := by exact_mod_cast hJ8
 have h4H : 4*H < tc := by nlinarith only [hD, hJ, hH]
 have htc0 : 0 < tc := by linarith only [h4H, hH]
 have hf0 : (0 : ℝ) ≤ (fsh : ℝ)/2^80 := by positivity
 have hf1 : (fsh : ℝ)/2^80 ≤ 1 := by
  rw [div_le_one (by positivity)]; exact_mod_cast hfsh
 have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
 have hX : 0 < th1 tc+(fsh : ℝ)/2^80-Real.log N :=
  (mul_pos_iff_of_pos_left hH).mp (lt_of_lt_of_le (by positivity) hlo)
 rw [th1_def] at hX hhi
 have hb0 : 0 ≤ 1/(48*tc^2) := by positivity
 have part1 : 4/5 ≤ tc := by
  by_contra hc
  push Not at hc
  have hx : tc/(2*Real.pi) < Real.exp (-2) := by
   have h1 : tc/(2*Real.pi) < 2/15 := by
    rw [div_lt_iff₀ (by positivity)]; linarith only [hc, hpi3]
   have h2 : (2 : ℝ)/15 < Real.exp (-2) := by
    rw [Real.exp_neg, show (2 : ℝ)/15 = (15/2)⁻¹ by norm_num]
    exact inv_strictAnti₀ (Real.exp_pos 2) pos_real_exp_two
   exact h1.trans h2
  have hl := (Real.log_lt_iff_lt_exp (by positivity)).mpr hx
  linarith only [hX, hl, hb0, hf1, hlogN]
 refine ⟨part1, ?_⟩
 have hlog : 1-2*Real.pi/tc ≤ Real.log (tc/(2*Real.pi)) := by
  have := Real.one_sub_inv_le_log_of_pos (show 0 < tc/(2*Real.pi) by positivity)
  rwa [inv_div] at this
 have hw : H*(Real.pi/tc-1/2+1/(48*tc^2)) ≤ Real.pi/2 := by
  rcases le_or_gt (Real.pi/tc-1/2+1/(48*tc^2)) 0 with h | h
  ·
   nlinarith only [h, hH, hpi3]
  ·
   have h1 : H*(Real.pi/tc-1/2+1/(48*tc^2))
     ≤ tc/4*(Real.pi/tc-1/2+1/(48*tc^2)) :=
    mul_le_mul_of_nonneg_right (by linarith only [h4H]) h.le
   have h2 : tc/4*(Real.pi/tc-1/2+1/(48*tc^2))
     = Real.pi/4-tc/8+1/(192*tc) := by field_simp; ring
   have h3 : 1/(192*tc) ≤ 5/768 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [part1]
   linarith only [h1, h2, h3, htc0, hpi3]
 have e : (fsh : ℝ)/2^80*H
   = H*(Real.log (tc/(2*Real.pi))/2-1/(48*tc^2)+(fsh : ℝ)/2^80)
    - H*(Real.log (tc/(2*Real.pi))/2-1/(48*tc^2)) := by ring
 have h5 : -(H*(Real.log (tc/(2*Real.pi))/2-1/(48*tc^2)))
   ≤ H*(Real.pi/tc-1/2+1/(48*tc^2)) := by
  have : -(Real.log (tc/(2*Real.pi))/2-1/(48*tc^2))
    ≤ Real.pi/tc-1/2+1/(48*tc^2) := by
   have e2 : 2*Real.pi/tc = 2*(Real.pi/tc) := by ring
   linarith only [hlog, e2]
  have := mul_le_mul_of_nonneg_left this hH.le
  linarith only [this]
 linarith only [e, hhi, h5, hw]
theorem pos_real {N KM fsh : ℕ} {gr : ℕ → ℕ} {tc H : ℝ} (hN : N ≤ 4096) (hKM : KM ≤ 18) (hH : 0 < H)
  (hfsh : fsh ≤ 2^80)
  (hlo : 1/2^40 ≤ H*(th1 tc+(fsh : ℝ)/2^80-Real.log N))
  (hhi : H*(th1 tc+(fsh : ℝ)/2^80) ≤ 3*Real.pi/2)
  (hseed : ∀ i < N, gr i < 2^72 ∧ ∃ z : ℤ, |(gr i : ℝ)/2^72+z
    - H*(th1 tc+(fsh : ℝ)/2^80-Real.log ((i+1 : ℕ) : ℝ))/(2*Real.pi)| ≤ 1/2^64) :
  ∀ i < N, |((gr i/2^(40-KM) : ℕ) : ℝ)/2^32
    - 2^KM*(H*(th1 tc+(fsh : ℝ)/2^80-Real.log ((i+1 : ℕ) : ℝ))/(2*Real.pi))|
   ≤ 1/2^32+2^KM/2^64 := by
 have hpi3 := Real.pi_gt_three
 have hpi4 := Real.pi_le_four
 have hP : (0 : ℝ) < 2*Real.pi := by positivity
 intro i hi
 obtain ⟨hg, z, hz⟩ := hseed i hi
 obtain ⟨p, hp⟩ : ∃ p : ℝ, p = H*(th1 tc+(fsh : ℝ)/2^80-Real.log ((i+1 : ℕ) : ℝ))
   / (2*Real.pi) := ⟨_, rfl⟩
 rw [← hp] at hz ⊢
 have hL0 : 0 ≤ Real.log ((i+1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos i)
 have hLN : Real.log ((i+1 : ℕ) : ℝ) ≤ Real.log N :=
  Real.log_le_log (by exact_mod_cast Nat.succ_pos i) (by exact_mod_cast hi)
 have m1 := mul_nonneg hH.le hL0
 have m2 := mul_le_mul_of_nonneg_left hLN hH.le
 have hp1 : 1/2^43 ≤ p := by
  rw [hp, le_div_iff₀ hP]
  have h1 : (1 : ℝ)/2^43*(2*Real.pi) ≤ 1/2^40 := by
   have h2 : (1 : ℝ)/2^43*(2*4) = 1/2^40 := by norm_num
   nlinarith only [h2, hpi4]
  nlinarith only [h1, hlo, m2]
 have hp2 : p ≤ 3/4 := by
  rw [hp, div_le_iff₀ hP]
  nlinarith only [hhi, m1]
 have hg0 : (0 : ℝ) ≤ (gr i : ℝ)/2^72 := by positivity
 have hg1 : (gr i : ℝ)/2^72 < 1 := by
  rw [div_lt_one (by positivity)]; exact_mod_cast hg
 obtain ⟨h1, h2⟩ := abs_le.mp hz
 have hz0 : z = 0 := by
  have a : (z : ℝ) < 1 := by
   have c1 : (1 : ℝ)/2^64 < 1/4 := by norm_num
   linarith only [h2, hp2, hg0, c1]
  have b : (-1 : ℝ) < (z : ℝ) := by
   have c2 : (1 : ℝ)/2^64 < 1/2^43 := by norm_num
   linarith only [h1, hp1, hg1, c2]
  have a' : z < 1 := by exact_mod_cast a
  have b' : -1 < z := by exact_mod_cast b
  omega
 rw [hz0, Int.cast_zero, add_zero] at h1 h2
 have hK : (0 : ℝ) < 2^KM := by positivity
 have hAK : (2 : ℝ)^(40-KM)*2^KM = 2^40 := by
  rw [← pow_add]; congr 1; omega
 have hr := Nat.mod_lt (gr i) (show 0 < 2^(40-KM) by positivity)
 have hgr : ((2^(40-KM) : ℕ) : ℝ)*((gr i/2^(40-KM) : ℕ) : ℝ)+((gr i%2^(40-KM) : ℕ) : ℝ)
   = (gr i : ℝ) := by exact_mod_cast Nat.div_add_mod (gr i) (2^(40-KM))
 have hr' : ((gr i%2^(40-KM) : ℕ) : ℝ) < 2^(40-KM) := by exact_mod_cast hr
 have hr0 : (0 : ℝ) ≤ ((gr i%2^(40-KM) : ℕ) : ℝ) := Nat.cast_nonneg _
 push_cast at hgr
 have e1 : (2 : ℝ)^KM*(gr i : ℝ)
   = 2^40*((gr i/2^(40-KM) : ℕ) : ℝ)+2^KM*((gr i%2^(40-KM) : ℕ) : ℝ) := by
  rw [← hgr]; linear_combination ((gr i/2^(40-KM) : ℕ) : ℝ)*hAK
 have hid : ((gr i/2^(40-KM) : ℕ) : ℝ)/2^32-2^KM*p
   = 2^KM*((gr i : ℝ)/2^72-p)-2^KM*((gr i%2^(40-KM) : ℕ) : ℝ)/2^72 := by
  linear_combination (-1/2^72 : ℝ)*e1
 have v1 : (2 : ℝ)^KM*((gr i%2^(40-KM) : ℕ) : ℝ) < 2^40 := by
  rw [← hAK, mul_comm]; exact mul_lt_mul_of_pos_right hr' hK
 have v0 : (0 : ℝ) ≤ 2^KM*((gr i%2^(40-KM) : ℕ) : ℝ) := mul_nonneg hK.le hr0
 have u1 := mul_le_mul_of_nonneg_left h1 hK.le
 have u2 := mul_le_mul_of_nonneg_left h2 hK.le
 rw [hid, abs_le]
 constructor <;> linarith only [u1, u2, v0, v1]
end
end FrontAsm

-- Front end, analytic half: N9.
namespace FrontAsm
lemma err_sum_c {E A W q T B m:ℝ}(hE0:0≤ E)(hE:E≤ 1/10^9)(hA0:0≤ A)(hA:A≤ 1/10^10)(hW0:58/10^11≤ W)(hW1:W≤ 1/10^8)(hq:q≤ 2/10^9)(hT:E+A≤ T+7/10^14)(hB:0≤ B)(hm:B≤ m+m/10^6):(1+q)*((E*(1+A)+A)*(1+1/1000+W)+W)≤ (1+1/1000)*(W+T)∧(1+q)*((E*(1+A)+A+1)*(15/2/2^40*(1+1/1000+W)))≤ (1+1/1000)*(15/2/2^40*(1+1/1000))∧(1+q)*((1+E)*B)≤ (1+1/1000)*m:=by
 have x1:=mul_le_mul hE hA hA0 (by norm_num)
 have z:=mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul hq hE hE0 (by norm_num),hq,hE]:(1+q)*(1+E)≤ 1+4/10^9) hB
 generalize he:E*(1+A)+A=e
 have e0:0≤ e:=by rw [← he];linarith only [hE0,hA0,mul_nonneg hE0 hA0]
 have e2:e≤ 12/10^10:=by rw [← he];linarith only [hE,hA,x1]
 have y1:=mul_le_mul_of_nonneg_right e2 (by linarith only [hW0]:0≤ W)
 have y2:=mul_le_mul_of_nonneg_right e2 (by linarith only [hW0]:0≤ 1+1/1000+W)
 have y3:=mul_le_mul hq (by linarith only [y2,hW1]:e*(1+1/1000+W)+W≤ 2/10^8) (by positivity) (by norm_num)
 have z3:=mul_le_mul (by linarith only [mul_le_mul hq e2 e0 (by norm_num),hq,e2]:(1+q)*(e+1)≤ 1+4/10^9) (by linarith only [hW1]:1+1/1000+W≤ 1+1/1000+1/10^8) (by linarith only [hW0]) (by norm_num)
 exact ⟨by linarith only [y1,y3,he,x1,hT,hW0],by linarith only [z3],by linarith only [z,hm,hB]⟩
theorem err_sum {As Nr MB KM γ Ea Eg εφ τ β:ℝ}(hAs:1≤ As)(hN1:1≤ Nr)(hN:Nr≤ 4096)(hKM7:7≤ KM)(hKM:KM≤ 18)(hMB:23≤ MB)(hMB' : MB≤ 2^(18:ℕ))(hγ0:0≤ γ)(hγ1:γ≤ 1)(hεφ:0≤ εφ)(hτ:0≤ τ)(hβ:0≤ β)(hEa:(1+1/1000)*(As*(22*(29/2^(40:ℕ)+3/(23/10)^(2:ℕ)/(384*2^(24:ℕ))/√(2*Real.pi*(23/10))))+Nr*(15/2/2^(40:ℕ))*(1+1/1000)+As*β+(MB*(√2/2^(40:ℕ)+3/2*(KM+1)/2^(50:ℕ))+As*(2*KM/2^(40:ℕ)))+As*(√2/2^(31:ℕ)+KM*(3/2/2^(50:ℕ)+2/2^(40:ℕ)))+(30/2^(42:ℕ)+√2/2^(32:ℕ)))≤ Ea)(hEg:(1+1/1000)*As*(2*Real.pi*εφ+((2*Real.pi/2^(18:ℕ))^(2:ℕ)/2+37/2^(40:ℕ))+τ)≤ Eg):(√2/2^(32:ℕ)+30/2^(42:ℕ))+(1+(37/2^(40:ℕ)+(2*Real.pi/2^(18:ℕ))^(2:ℕ)/2))*((√2/2^(31:ℕ)+KM*(3/2/2^(50:ℕ)+(2+1/500)/2^(40:ℕ)))*((1+KM*(2+1/500)/2^(40:ℕ))*((1+1/1000)*As+(As*(22*(29/2^(40:ℕ)+3/(23/10)^(2:ℕ)/(384*2^(24:ℕ))/√(2*Real.pi*(23/10))))+Nr*(15/2/2^(40:ℕ))*(1+1/1000+22*(29/2^(40:ℕ)+3/(23/10)^(2:ℕ)/(384*2^(24:ℕ))/√(2*Real.pi*(23/10))))))+MB*(√2/2^(40:ℕ)+(√2+KM*(3/2+(2+1/500)*(2*KM+2)/2^(40:ℕ)))/2^(50:ℕ)))+MB*(√2/2^(40:ℕ)+(√2+KM*(3/2+(2+1/500)*(2*KM+2)/2^(40:ℕ)))/2^(50:ℕ))+KM*(2+1/500)/2^(40:ℕ)*((1+1/1000)*As+(As*(22*(29/2^(40:ℕ)+3/(23/10)^(2:ℕ)/(384*2^24)/√(2*Real.pi*(23/10))))+Nr*(15/2/2^40)*(1+1/1000+22*(29/2^40+3/(23/10)^2/(384*2^24)/√(2*Real.pi*(23/10))))))+(As*(22*(29/2^40+3/(23/10)^2/(384*2^24)/√(2*Real.pi*(23/10))))+Nr*(15/2/2^40)*(1+1/1000+22*(29/2^40+3/(23/10)^2/(384*2^24)/√(2*Real.pi*(23/10)))))+As*β)+γ*As*((37/2^40+(2*Real.pi/2^18)^2/2)+2*Real.pi*εφ+τ)≤ Ea+Eg*γ:=by
 have hp1:=Real.pi_gt_d6
 have hp2:=Real.pi_lt_d6
 have hAs0:0≤ As:=by linarith only [hAs]
 generalize ha:√2=a at hEa ⊢
 have ha0:0≤ a:=ha ▸ Real.sqrt_nonneg 2
 have ha1:a≤ 3/2:=by rw [← ha,Real.sqrt_le_left (by norm_num)];norm_num
 generalize hW:22*(29/2^40+3/(23/10)^2/(384*2^24)/√(2*Real.pi*(23/10)))=W at hEa ⊢
 have hW0:58/10^11≤ W:=by
  have:0≤ 3/(23/10:ℝ)^2/(384*2^24)/√(2*Real.pi*(23/10)):=by positivity
  rw [← hW];linarith only [this]
 have hW1:W≤ 1/10^8:=by
  have:=div_le_div_of_nonneg_left (by positivity:(0:ℝ)≤ 3/(23/10)^2/(384*2^24)) one_pos
   ((Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith only [hp1]):1≤ √(2*Real.pi*(23/10)))
  rw [← hW];norm_num at this ⊢;linarith only [this]
 generalize hq:(2*Real.pi/2^18)^2/2=q at hEg ⊢
 have hq1:q≤ 1/10^9:=by
  rw [← hq,show (2*Real.pi/2^18)^2/2=Real.pi^2*(2/2^36) by ring]
  nlinarith only [hp2,Real.pi_pos]
 have hq0:0≤ q:=by rw [← hq];positivity
 generalize hP:2*Real.pi*εφ=P at hEg ⊢
 have hP0:0≤ P:=by rw [← hP];positivity
 have c:=err_sum_c (E:=a/2^31+KM*(3/2/2^50+(2+1/500)/2^40)) (A:=KM*(2+1/500)/2^40) (W:=W) (q:=37/2^40+q)
  (T:=2*KM/2^40+(a/2^31+KM*(3/2/2^50+2/2^40)))
  (B:=a/2^40+(a+KM*(3/2+(2+1/500)*(2*KM+2)/2^40))/2^50) (m:=a/2^40+3/2*(KM+1)/2^50)
  (by positivity) (by linarith only [ha1,hKM]) (by positivity) (by linarith only [hKM]) hW0 hW1
  (by linarith only [hq1]) (by linarith only [hKM]) (by positivity)
  (by nlinarith only [ha0,ha1,hKM,hKM7])
 have f1:=mul_le_mul_of_nonneg_left c.1 hAs0
 have f2:=mul_le_mul_of_nonneg_left c.2.2 (by linarith only [hMB]:0≤ MB)
 have f3:=mul_le_mul_of_nonneg_left c.2.1 (by linarith only [hN1]:0≤ Nr)
 have f4:=mul_le_mul_of_nonneg_left (by linarith only [hq1]:37/2^40+q≤ 1/1000) (mul_nonneg hAs0 hβ)
 have f5:0≤ γ*As*(37/2^40+q+P+τ):=by positivity
 linarith only [hEa,f1,f2,f3,f4,f5,mul_le_mul_of_nonneg_right hEg hγ0,ha0]
end FrontAsm

-- Front end, analytic half: N1.
namespace FrontAsm
open Finset
lemma conv_value_toNat {MB:ℕ}{f:ℕ → ℤ}(hMB:MB≤ 2^18)(hf:∀ i< MB,|f i| ≤ 2^75) :
  ((((∑ i ∈ range MB,f i)+(2^94:ℕ)).toNat:ℕ):ℝ)-2^94= ∑ i ∈ range MB,(f i:ℝ):=by
 have h:|∑ i ∈ range MB,f i| ≤ 2^93:=by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i hi => hf i (mem_range.1 hi)).trans ?_)
  have:(MB:ℤ)≤ 2^18:=by exact_mod_cast hMB
  rw [card_range,nsmul_eq_mul]
  linarith only [this]
 have h0:0≤ (∑ i ∈ range MB,f i)+((2^94:ℕ):ℤ):=by
  have:=(abs_le.1 h).1
  push_cast; linarith only [this]
 have e:((((∑ i ∈ range MB,f i)+(2^94:ℕ)).toNat:ℕ):ℝ)
   = (((∑ i ∈ range MB,f i)+((2^94:ℕ):ℤ):ℤ):ℝ):=by
  exact_mod_cast congrArg (Int.cast (R:=ℝ)) (Int.toNat_of_nonneg h0)
 rw [e]; push_cast; ring
lemma conv_value_abs {x y u v:ℤ}(hx:|x| ≤ 2^42)(hy:|y| ≤ 2^32)(hu:|u| ≤ 2^42)
  (hv:|v| ≤ 2^32):|x*y+u*v| ≤ 2^75:=by
 have h1:=mul_le_mul hx hy (abs_nonneg _) (by norm_num)
 have h2:=mul_le_mul hu hv (abs_nonneg _) (by norm_num)
 rw [← abs_mul] at h1 h2
 exact (abs_add_le _ _).trans (by norm_num at h1 h2 ⊢; linarith only [h1,h2])
lemma conv_value_mul (α β P Q:ℝ) :
  (((α*P-β*Q)/2^71:ℝ):ℂ)+(((α*Q+β*P)/2^71:ℝ):ℂ)*Complex.I
   = (((α/2^40:ℝ):ℂ)+((β/2^40:ℝ):ℂ)*Complex.I)
    * (((P/2^31:ℝ):ℂ)+((Q/2^31:ℝ):ℂ)*Complex.I):=by
 push_cast
 linear_combination (-((β:ℂ)*Q/2^71))*Complex.I_sq
theorem conv_value {MB j cx cy:ℕ}{a b p q:ℕ → ℕ}(hMB:MB≤ 2^18)
  (ha:∀ i< MB,a i≤ 2*2^42)(hb:∀ i< MB,b i≤ 2*2^42)
  (hp:∀ i< MB,p (j+MB-1-i)≤ 2*2^32)(hq:∀ i< MB,q (j+MB-1-i)≤ 2*2^32)
  (hcx:cx= ((∑ i ∈ range MB,(((a i:ℤ)-(2^42:ℕ))*((p (j+MB-1-i):ℤ)-(2^32:ℕ))
    + ((b i:ℤ)-(2^42:ℕ))*(((2*2^32-q (j+MB-1-i):ℕ):ℤ)-(2^32:ℕ))))
    + (2^94:ℕ)).toNat)
  (hcy:cy= ((∑ i ∈ range MB,(((a i:ℤ)-(2^42:ℕ))*((q (j+MB-1-i):ℤ)-(2^32:ℕ))
    + ((b i:ℤ)-(2^42:ℕ))*((p (j+MB-1-i):ℤ)-(2^32:ℕ))))
    + (2^94:ℕ)).toNat) :
  ((((cx:ℝ)-2^94)/2^71:ℝ):ℂ)+((((cy:ℝ)-2^94)/2^71:ℝ):ℂ)*Complex.I
   = ∑ i ∈ range MB,
     (((((a i:ℝ)-2^42)/2^40:ℝ):ℂ)+((((b i:ℝ)-2^42)/2^40:ℝ):ℂ)*Complex.I)
      * (((((p (j+MB-1-i):ℝ)-2^32)/2^31:ℝ):ℂ)
       + ((((q (j+MB-1-i):ℝ)-2^32)/2^31:ℝ):ℂ)*Complex.I):=by
 have ba:∀ {n:ℕ},n≤ 2*2^42 → |(n:ℤ)-(2^42:ℕ)| ≤ 2^42:=fun h =>
  abs_le.2 ⟨by push_cast; omega,by push_cast; omega⟩
 have bk:∀ {n:ℕ},n≤ 2*2^32 → |(n:ℤ)-(2^32:ℕ)| ≤ 2^32:=fun h =>
  abs_le.2 ⟨by push_cast; omega,by push_cast; omega⟩
 rw [hcx,hcy,
  conv_value_toNat hMB fun i hi => conv_value_abs (ba (ha i hi)) (bk (hp i hi)) (ba (hb i hi))
   (bk (Nat.sub_le _ _)),
  conv_value_toNat hMB fun i hi => conv_value_abs (ba (ha i hi)) (bk (hq i hi)) (ba (hb i hi))
   (bk (hp i hi)),
  sum_div,sum_div,Complex.ofReal_sum,Complex.ofReal_sum,sum_mul,← sum_add_distrib]
 refine sum_congr rfl fun i hi => ?_
 rw [← conv_value_mul,Nat.cast_sub (hq i (mem_range.1 hi))]
 push_cast
 ring
end FrontAsm

-- Front end, assembly: between the spreading and the transform.
namespace FrontAsm
open Finset
section
variable {gw : ℝ → ℝ → ℝ}
 (gw_def : ∀ s u : ℝ, gw s u = Real.exp (-u^2/(2*s)) / √(2*Real.pi*s))
include gw_def in
theorem spread_freq_c {P SF FA N l : ℕ} {s eW : ℝ} {x y pos : ℕ → ℕ} {wv : ℕ → ℕ → ℕ} {c : ℕ → ℂ}
  (hwv : ∀ i < N, ∀ j < 2*P,
   |(wv i j : ℝ)-2^FA*gw s ((j : ℝ)-((P : ℝ)-1)-((pos i%2^32 : ℕ) : ℝ)/2^32)| ≤ eW)
  (hx : ∀ i < N, ‖(((x i : ℝ)-2^(SF+1) : ℝ) : ℂ)+(((y i : ℝ)-2^(SF+1) : ℝ) : ℂ)*Complex.I
    - 2^SF*c i‖ ≤ 15/2) :
  ‖((((∑ i ∈ range N, if pos i/2^32 ≤ l ∧ l < pos i/2^32+2*P
       then x i*wv i (l-pos i/2^32) else 0 : ℕ) : ℝ)
     - 2^(SF+1)*((∑ i ∈ range N, if pos i/2^32 ≤ l ∧ l < pos i/2^32+2*P
       then wv i (l-pos i/2^32) else 0 : ℕ) : ℝ) : ℝ) : ℂ)
    + ((((∑ i ∈ range N, if pos i/2^32 ≤ l ∧ l < pos i/2^32+2*P
       then y i*wv i (l-pos i/2^32) else 0 : ℕ) : ℝ)
     - 2^(SF+1)*((∑ i ∈ range N, if pos i/2^32 ≤ l ∧ l < pos i/2^32+2*P
       then wv i (l-pos i/2^32) else 0 : ℕ) : ℝ) : ℝ) : ℂ)*Complex.I
    - 2^(SF+FA) * ∑ i ∈ range N, if pos i/2^32 ≤ l ∧ l < pos i/2^32+2*P
      then c i*(gw s ((l : ℝ)-((P : ℝ)-1)-(pos i : ℝ)/2^32) : ℂ) else 0‖
   ≤ ∑ i ∈ range N, if pos i/2^32 ≤ l ∧ l < pos i/2^32+2*P
     then ‖c i‖ * 2^SF*eW
      + 15/2*(2^FA*gw s ((l : ℝ)-((P : ℝ)-1)-(pos i : ℝ)/2^32)+eW)
     else 0 := by
 have h : ∀ i ∈ range N, ‖(if pos i/2^32 ≤ l ∧ l < pos i/2^32+2*P then
    2^SF*c i*(((wv i (l-pos i/2^32) : ℝ)-2^FA*gw s (l-((P : ℝ)-1)-(pos i : ℝ)/2^32) : ℝ) : ℂ)
    +((((x i : ℝ)-2^(SF+1) : ℝ) : ℂ)+(((y i : ℝ)-2^(SF+1) : ℝ) : ℂ)*Complex.I-2^SF*c i)
     *((wv i (l-pos i/2^32) : ℝ) : ℂ) else 0)‖ ≤ if pos i/2^32 ≤ l ∧ l < pos i/2^32+2*P then
    ‖c i‖*2^SF*eW+15/2*(2^FA*gw s (l-((P : ℝ)-1)-(pos i : ℝ)/2^32)+eW) else 0 := fun i hi => by
  have hi := mem_range.mp hi
  split_ifs with h
  ·
   have hw := hwv i hi (l-pos i/2^32) (by omega)
   have hG : 0 ≤ gw s (l-((P : ℝ)-1)-(pos i : ℝ)/2^32) := by rw [gw_def]; positivity
   rw [show ((l-pos i/2^32 : ℕ) : ℝ)-((P : ℝ)-1)-((pos i%2^32 : ℕ) : ℝ)/2^32
     = l-((P : ℝ)-1)-(pos i : ℝ)/2^32 by
    rw [Nat.cast_sub h.1, ← (by exact_mod_cast Nat.div_add_mod' (pos i) (2^32) :
     ((pos i/2^32 : ℕ) : ℝ)*2^32+((pos i%2^32 : ℕ) : ℝ) = pos i)]
    field_simp
    ring] at hw
   refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
   ·
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
     mul_comm ((2 : ℝ)^SF)]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
   ·
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (hx i hi) (by linarith only [(abs_le.mp hw).2]) (Nat.cast_nonneg _) (by norm_num)
  ·
   simp
 refine le_trans (le_of_eq ?_) ((norm_sum_le _ _).trans (sum_le_sum h))
 congr 1
 push_cast
 simp only [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
 exact sum_congr rfl fun i _ => by split_ifs <;> push_cast <;> ring
end
end FrontAsm

-- Front end, analytic half: the chirp sum.
namespace FrontAsm
open Finset
theorem kappa_index {KM MB j i : ℕ} (hKM : 5 ≤ KM) (hi : i < MB) (hMB : MB-1 ≤ 2^KM) :
  Complex.exp (((-(Real.pi*(((j+MB-1-i+2^KM-(MB-1))%2^KM : ℕ) : ℝ)^2/2^KM) : ℝ) : ℂ)
    * Complex.I)
   = Complex.exp (((-(Real.pi*((j : ℝ)-i)^2/2^KM) : ℝ) : ℂ)*Complex.I) := by
 obtain ⟨m, rfl⟩ : ∃ m, KM = m+1 := ⟨KM-1, by omega⟩
 have hi' : i ≤ j+2^(m+1) := by omega
 rw [show j+MB-1-i+2^(m+1)-(MB-1) = j+2^(m+1)-i by omega]
 obtain ⟨t, ht⟩ : ∃ t : ℕ, j+2^(m+1)-i = (j+2^(m+1)-i)%2^(m+1)+2^(m+1)*t := ⟨_, (Nat.mod_add_div _ _).symm⟩
 have hc : (((j+2^(m+1)-i)%2^(m+1) : ℕ) : ℝ) = (j : ℝ)-i+2^(m+1)*(1-t) := by
  have := congrArg (Nat.cast : ℕ → ℝ) ht
  rw [Nat.cast_sub hi'] at this
  push_cast at this
  linarith
 rw [Complex.exp_eq_exp_iff_exists_int, hc]
 refine ⟨-(((j : ℤ)-i)*(1-t)+(1-t)^2*2^m), ?_⟩
 push_cast
 field_simp
 ring
theorem chirp_sum (MB KM J j : ℕ) (bx : ℕ → ℂ) :
  ∑ l ∈ range MB, (Complex.exp (((Real.pi*((l : ℝ)^2-J*l)/2^KM : ℝ) : ℂ)*Complex.I)*bx l)
    * Complex.exp (((-(Real.pi*((j : ℝ)-l)^2/2^KM) : ℝ) : ℂ)*Complex.I)
   = Complex.exp (((-(Real.pi*(j : ℝ)^2/2^KM)
     + 2*Real.pi*10*((j : ℝ)-(J : ℝ)/2)/2^KM : ℝ) : ℂ)*Complex.I)
    * ∑ l ∈ range MB, bx l
     * Complex.exp (((2*Real.pi*((l : ℝ)-10)*((j : ℝ)-(J : ℝ)/2)/2^KM : ℝ) : ℂ)
      * Complex.I) := by
 rw [mul_sum]
 refine sum_congr rfl fun l _ => ?_
 rw [mul_right_comm, ← Complex.exp_add, mul_left_comm (Complex.exp _) (bx l), ← Complex.exp_add,
  mul_comm (bx l)]
 congr 2
 push_cast
 ring
end FrontAsm

-- Front end, assembly: the link to the seeds.
namespace FrontAsm
open Finset
theorem seeds_meet {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
  (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
  {th : ℝ → ℝ}
  (th_def : ∀ u : ℝ, th u = u/2*Real.log (u/(2*Real.pi))-u/2-Real.pi/8+1/(48*u))
  {th1 : ℝ → ℝ} (th1_def : ∀ u : ℝ, th1 u = Real.log (u/(2*Real.pi))/2-1/(48*u^2))
  {lane : ℕ → ℕ → ℕ} {X0 Y0 GR N fsh : ℕ} {tc H : ℝ}
  (hrows : X0 = ∑ j ∈ Finset.range N, lane X0 j*2^(192*j) ∧
   Y0 = ∑ j ∈ Finset.range N, lane Y0 j*2^(192*j) ∧
   GR = ∑ j ∈ Finset.range N, lane GR j*2^(192*j))
  (hspec : ∀ n : ℕ, 1 ≤ n → n ≤ N →
   |(lane X0 (n-1) : ℝ)-2^(40+1)-2^40 *
     (Real.cos (tc/2*Real.log (tc/(2*Real.pi))-tc/2-Real.pi/8+1/(48*tc)-tc*Real.log (n : ℝ)) / √(n : ℝ))| ≤ 5 ∧
   |(lane Y0 (n-1) : ℝ)-2^(40+1)-2^40 *
     (Real.sin (tc/2*Real.log (tc/(2*Real.pi))-tc/2-Real.pi/8+1/(48*tc)-tc*Real.log (n : ℝ)) / √(n : ℝ))| ≤ 5 ∧
   lane GR (n-1) < 2^72 ∧
   ∃ k : ℤ, |(lane GR (n-1) : ℝ)/2^72+k -
     H*(Real.log (tc/(2*Real.pi))/2-1/(48*tc^2)+(fsh : ℝ)/2^80-Real.log (n : ℝ)) /
      (2*Real.pi)|
    ≤ 1/2^64) :
  X0 = pack 192 N (fun j => lane X0 j) ∧ Y0 = pack 192 N (fun j => lane Y0 j) ∧
  GR = pack 192 N (fun j => lane GR j) ∧
  ∀ i < N,
   |(lane X0 i : ℝ)-2^41-2^40*(Real.cos (th tc-tc*Real.log ((i+1 : ℕ) : ℝ)) / √((i+1 : ℕ) : ℝ))| ≤ 5 ∧
   |(lane Y0 i : ℝ)-2^41-2^40*(Real.sin (th tc-tc*Real.log ((i+1 : ℕ) : ℝ)) / √((i+1 : ℕ) : ℝ))| ≤ 5 ∧
   lane GR i < 2^72 ∧
   ∃ z : ℤ, |(lane GR i : ℝ)/2^72+z
     - H*(th1 tc+(fsh : ℝ)/2^80-Real.log ((i+1 : ℕ) : ℝ))/(2*Real.pi)| ≤ 1/2^64 := by
 refine ⟨hrows.1.trans (pack_def 192 N _).symm, hrows.2.1.trans (pack_def 192 N _).symm,
  hrows.2.2.trans (pack_def 192 N _).symm, fun i hi => ?_⟩
 have h := hspec (i+1) (by omega) (by omega)
 rw [Nat.add_sub_cancel] at h
 rw [th_def, th1_def]
 norm_num only at h ⊢
 exact h
end FrontAsm

-- Lane-scope text of this file.
namespace Lane
open Finset
-- Back end, refinement: derivatives of the cubic exponential.
namespace BackRef
theorem ccub_hasDerivAt {f : ℝ → ℂ} {d : ℂ} (c0 c1 c2 c3 : ℂ) (s : ℝ)
  (hf : ∀ s : ℝ, f s = c0+c1*s+c2*s^2+c3*s^3) (hd : d = c1+2*c2*s+3*c3*s^2) :
  HasDerivAt f d s := by
 have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
 rw [funext hf, hd]
 exact ((((h.const_mul c1).const_add c0).fun_add ((h.fun_pow 2).const_mul c2)).fun_add
  ((h.fun_pow 3).const_mul c3)).congr_deriv (by norm_num; ring)
theorem gcubic_contDiff (lam mu nu : ℂ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
  (fun s : ℝ => Complex.exp (lam*s+mu*s^2+nu*s^3)) := by
 have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => (s : ℂ)) := Complex.ofRealCLM.contDiff
 exact (((contDiff_const.mul h).add (contDiff_const.mul (h.pow 2))).add
  (contDiff_const.mul (h.pow 3))).cexp
section
variable {c : ℝ}

theorem rec_bound {G : ℕ → ℝ → ℂ} {Q R : ℝ → ℂ} {c : ℂ} {B σ q2 : ℝ} {n m : ℕ} {s : ℝ} (hs : ‖Q s‖ ≤ B)
  (hs2 : ‖R s‖ ≤ q2) (hσ : n*q2*(B+σ)+n^2*(3 * ‖c‖) ≤ σ*(B+σ)^2) (hσ0 : 0 ≤ σ)
  (hX : 0 < B+σ) (hm : m ≤ n) (hd : ∀ k s, HasDerivAt (G k) (G (k+1) s) s) (hQ : ∀ s, HasDerivAt Q (R s) s)
  (hR : ∀ s, HasDerivAt R (6*c) s) (h1 : ∀ s, G 1 s = G 0 s*Q s) :
  ‖G m s‖ ≤ ‖G 0 s‖ * (B+σ)^m := by
 have e2 : ∀ s, G 2 s = G 1 s*Q s+G 0 s*R s := fun s =>
  (hd 1 s).unique (((hd 0 s).mul (hQ s)).congr_of_eventuallyEq (.of_forall h1))
 have e3 : ∀ m s, G (m+3) s = G (m+2) s*Q s+(m+2 : ℕ)*(G (m+1) s*R s)
   + (3*((m+2)*(m+1)) : ℕ)*(G m s*c) := fun m => by
  induction m with
  | zero =>
   intro s
   rw [(hd 2 s).unique ((((hd 1 s).mul (hQ s)).add ((hd 0 s).mul (hR s))).congr_of_eventuallyEq
    (.of_forall e2))]
   push_cast; ring
  | succ m ih =>
   intro s
   rw [(hd (m+3) s).unique (((((hd (m+2) s).mul (hQ s)).add (((hd (m+1) s).mul
    (hR s)).const_mul _)).add (((hd m s).mul_const c).const_mul _)).congr_of_eventuallyEq (.of_forall ih))]
   push_cast; ring
 have hv := norm_nonneg (G 0 s)
 have hB := (norm_nonneg _).trans hs
 have hq := (norm_nonneg _).trans hs2
 have K : ∀ k : ℝ, 0 ≤ k → k ≤ n → k*q2*(B+σ)+k^2*(3 * ‖c‖) ≤ σ*(B+σ)^2 :=
  fun k h0 h1 => le_trans (by gcongr) hσ
 induction m using Nat.strong_induction_on with
 | _ m ih =>
  rcases m with _ | _ | _ | m
  ·
   simp
  ·
   rw [h1, norm_mul, pow_one]; gcongr; linarith
  ·
   have hn : (2 : ℝ) ≤ n := by exact_mod_cast hm
   have := K 1 zero_le_one (by linarith)
   rw [e2]
   refine (norm_add_le_of_le (norm_mul_le_of_le (ih 1 (by omega) (by omega)) hs)
    (norm_mul_le_of_le le_rfl hs2)).trans (le_of_mul_le_mul_left ?_ hX)
   simp only [pow_succ, pow_zero, one_mul]
   nlinarith [mul_nonneg hv (sub_nonneg.2 this), mul_nonneg hv (norm_nonneg c)]
  ·
   have hn : (m : ℝ)+3 ≤ n := by exact_mod_cast hm
   have := K (m+2) (by positivity) (by linarith)
   have hw := mul_nonneg hv (pow_nonneg hX.le m)
   rw [e3]
   refine (norm_add₃_le.trans (add_le_add_three (norm_mul_le_of_le (ih (m+2) (by omega) (by omega)) hs)
    (norm_mul_le_of_le (Complex.norm_natCast _).le (norm_mul_le_of_le (ih (m+1) (by omega) (by omega)) hs2))
    (norm_mul_le_of_le (Complex.norm_natCast _).le
     (norm_mul_le_of_le (ih m (by omega) (by omega)) le_rfl)))).trans ?_
   push_cast [pow_succ]
   nlinarith [mul_nonneg hw (sub_nonneg.2 this), mul_nonneg hw (norm_nonneg c)]
end
theorem gcubic_bound {lam mu nu : ℂ} {B σ q2 : ℝ} (n : ℕ) (hσ0 : 0 ≤ σ) (hR : 0 < B+σ)
  (hσ : n*q2*(B+σ)+n^2*(3 * ‖nu‖) ≤ σ*(B+σ)^2)
  (m : ℕ) (hm : m ≤ n) (s : ℝ) (hs : ‖lam+2*mu*s+3*nu*s^2‖ ≤ B)
  (hs2 : ‖2*mu+6*nu*s‖ ≤ q2) :
  ‖iteratedDeriv m (fun s : ℝ => Complex.exp (lam*s+mu*s^2+nu*s^3)) s‖
   ≤ ‖Complex.exp (lam*s+mu*s^2+nu*s^3)‖ * (B+σ)^m := by
 have := rec_bound (G := fun k => iteratedDeriv k fun s : ℝ => Complex.exp (lam*s+mu*s^2+nu*s^3))
  (Q := fun s : ℝ => lam+2*mu*s+3*nu*s^2) (R := fun s : ℝ => 2*mu+6*nu*s) hs hs2 hσ hσ0 hR hm
  (fun k s => by
   rw [iteratedDeriv_succ]
   exact ((gcubic_contDiff lam mu nu).differentiable_iteratedDeriv k
    (by exact_mod_cast WithTop.coe_lt_top _) s).hasDerivAt)
  (fun s => ccub_hasDerivAt lam (2*mu) (3*nu) 0 s (fun _ => by ring) (by ring))
  (fun s => ccub_hasDerivAt (2*mu) (6*nu) 0 0 s (fun _ => by ring) (by ring))
  (fun s => by
   rw [iteratedDeriv_one, iteratedDeriv_zero]
   exact HasDerivAt.deriv (HasDerivAt.cexp (ccub_hasDerivAt 0 lam mu nu s (fun _ => by ring) (by ring))))
 rwa [iteratedDeriv_zero] at this
end BackRef
-- Back end, refinement: interpolation, the cubic model of the phase and the point statement.
namespace BackRef
theorem half_prod_eq (L:ℕ) :
  ∏ k∈ range L,((k:ℝ)+1/2)^2
   = ((2*L).factorial:ℝ)*(L.centralBinom:ℝ)/16^L:=by
 induction L with
 | zero=>simp
 | succ L ih =>
  have h:((L:ℝ)+1)*((L+1).centralBinom:ℝ)=2*(2*(L:ℝ)+1)*(L.centralBinom:ℝ):=by
   exact_mod_cast Nat.succ_mul_centralBinom_succ L
  have hc:((L+1).centralBinom:ℝ)=2*(2*(L:ℝ)+1)*(L.centralBinom:ℝ)/((L:ℝ)+1):=by
   rw[eq_div_iff (by positivity)];linarith
  rw[prod_range_succ,ih,hc,show 2*(L+1)=2*L+1+1 by ring,Nat.factorial_succ,
   Nat.factorial_succ,pow_succ]
  push_cast
  field_simp
  ring
theorem split_bound {n:ℕ} {w U V:ℕ→ ℂ} {Ud Vd:ℂ} {A ε Λ:ℝ}
  (hA:‖∑ q∈ range n,w q*V q-Vd‖≤ A) (hU:∀ q∈ range n,‖U q-V q‖≤ ε)
  (hd:‖Ud-Vd‖≤ ε) (hΛ:∑ q∈ range n,‖w q‖≤ Λ) (hε:0≤ ε) :
  ‖∑ q∈ range n,w q*U q-Ud‖≤ A+ ε*(Λ+1):=by
 rw[show ∑ q∈ range n,w q*U q-Ud
   = (∑ q∈ range n,w q*V q-Vd)+ ∑ q∈ range n,w q*(U q-V q)-(Ud-Vd) by
  simp only[mul_sub,sum_sub_distrib];ring]
 have h:‖∑ q∈ range n,w q*(U q-V q)‖≤ Λ* ε :=
  (norm_sum_le _ _).trans ((sum_le_sum fun q hq=>(norm_mul _ _).le.trans
   (mul_le_mul_of_nonneg_left (hU q hq) (norm_nonneg _))).trans
   ((sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hΛ hε)))
 exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA h)) hd)).trans
  (le_of_eq (by ring))
theorem exp_I_lip (x y:ℝ) :
  ‖Complex.exp ((x:ℂ)*Complex.I)-Complex.exp ((y:ℂ)*Complex.I)‖≤ |x-y|:=by
 have e:Complex.exp ((x:ℂ)*Complex.I)-Complex.exp ((y:ℂ)*Complex.I)
   = Complex.exp ((y:ℂ)*Complex.I)*(Complex.exp (Complex.I*((x-y:ℝ):ℂ))-1):=by
  rw[mul_sub,mul_one,←Complex.exp_add]
  congr 2
  push_cast
  ring
 rw[e,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
 exact Real.norm_exp_I_mul_ofReal_sub_one_le
theorem tap_err {p i:ℤ} {T κ:ℝ} {w:ℂ} (h1:|(p:ℝ)-T*w.re| ≤ κ) (h2:|(i:ℝ)-T*w.im| ≤ κ) :
  ‖(p:ℂ)+(i:ℂ)*Complex.I-(T:ℂ)*w‖≤3/2* κ:=by
 have e:(p:ℂ)+(i:ℂ)*Complex.I-(T:ℂ)*w
   = (((p:ℝ)-T*w.re:ℝ):ℂ)+(((i:ℝ)-T*w.im:ℝ):ℂ)*Complex.I:=by
  apply Complex.ext <;> simp
 rw[e]
 exact norm_real_pair_le h1 h2
theorem tay01 (a0 a1 a2 a3 x:ℝ) :
  HasDerivAt (fun y:ℝ=>a0+a1*y+a2*y^2/2+a3*y^3/6)
   (a1+a2*x+a3*x^2/2+0*x^3/6) x:=by
 have h:=hasDerivAt_id' x
 exact ((((hasDerivAt_const x a0).add (h.const_mul a1)).add (((h.fun_pow 2).const_mul a2).div_const 2)).add
  (((h.fun_pow 3).const_mul a3).div_const 6)).congr_deriv (by push_cast;ring)
section
variable {lagW : ℕ → (ℕ → ℝ) → ℝ → ℕ → ℝ}
 (lagW_def : ∀ (n : ℕ) (v : ℕ → ℝ) (x : ℝ) (i : ℕ), lagW n v x i = ∏ j ∈ (range n).erase i, (x-v j)/(v i-v j))

include lagW_def in
theorem lag_sum_one {L:ℕ} (hL:1≤ L) (d:ℝ) :
  ∑ q∈ range (2*L),lagW (2*L) (fun q=>(L:ℝ)-q) d q=1:=by
 have hv:Set.InjOn (fun q:ℕ=>(L:ℝ)-q) (range (2*L):Finset ℕ):=by
  intro q _ q' _ h
  have:(q:ℝ)= q':=by simpa using h
  exact_mod_cast this
 have h:=congrArg (Polynomial.eval d) (Lagrange.sum_basis hv ⟨0,mem_range.2 (by omega)⟩)
 rw[Polynomial.eval_finsetSum,Polynomial.eval_one] at h
 rw[←h]
 exact sum_congr rfl fun q _=>(eval_basis_eq lagW_def _ _ _ _).symm
include lagW_def in
theorem interp_gcubic {L : ℕ} (hL : 1 ≤ L) {lam mu nu : ℂ} {B σ q2 G d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1)
    (hB : ‖lam‖ + 2 * ‖mu‖ * L+3 * ‖nu‖ * L^2 ≤ B) (hq2 : 2 * ‖mu‖ + 6 * ‖nu‖ * L ≤ q2)
    (hσ0 : 0 ≤ σ) (hσ : 2*L*q2*(B+σ)+12*L^2 * ‖nu‖ ≤ σ*(B+σ)^2)
    (hG : ∀ s : ℝ, 1-(L : ℝ) ≤ s → s ≤ L →
      ‖Complex.exp (lam*s+mu*s^2+nu*s^3)‖ ≤ G) :
    ‖Complex.exp (lam*d+mu*d^2+nu*d^3)
       - ∑ q ∈ range (2*L),
        Complex.exp (lam*(((L : ℝ)-q : ℝ) : ℂ)+mu*(((L : ℝ)-q : ℝ) : ℂ)^2
          + nu*(((L : ℝ)-q : ℝ) : ℂ)^3)
         * (lagW (2*L) (fun q => (L : ℝ)-q) d q : ℂ)‖
      ≤ G*((B+σ)/2)^(2*L)*((L.centralBinom : ℝ)/4^L) := by
 have hL':(1:ℝ)≤ L:=by exact_mod_cast hL
 have hG0:0≤ G:=(norm_nonneg _).trans (hG 0 (by linarith) (by linarith))
 by_cases hR:0< B+ σ
 ·have hv:Set.InjOn (fun q:ℕ=>(L:ℝ)-q) (range (2*L):Finset ℕ):=by
   intro q _ q' _ h
   have:(q:ℝ)= q':=by simpa using h
   exact_mod_cast this
  have hM:∀ ξ:ℝ,1-(L:ℝ)≤ ξ→ ξ≤ L→‖iteratedDeriv (2*L)
    (fun s:ℝ=>Complex.exp (lam*s+mu*s^2+nu*s^3)) ξ‖≤ G*(B+ σ)^(2*L):=by
   intro ξ h2 h3
   have hξ:|ξ| ≤ L:=abs_le.mpr ⟨by linarith,h3⟩
   have hξ2:ξ^2≤(L:ℝ)^2:=by rw[←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
   have n1:‖(ξ:ℂ)‖= |ξ|:=Complex.norm_real ξ
   have b1:‖lam+2*mu* ξ+3*nu* ξ^2‖≤ B:=by
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_).trans hB)
    ·rw[norm_mul,norm_mul,n1,Complex.norm_ofNat]
     exact mul_le_mul_of_nonneg_left hξ (by positivity)
    ·rw[norm_mul,norm_mul,norm_pow,n1,Complex.norm_ofNat,sq_abs]
     exact mul_le_mul_of_nonneg_left hξ2 (by positivity)
   have b2:‖2*mu+6*nu* ξ‖≤ q2:=by
    refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans hq2)
    ·rw[norm_mul,Complex.norm_ofNat]
    ·rw[norm_mul,norm_mul,n1,Complex.norm_ofNat]
     exact mul_le_mul_of_nonneg_left hξ (by positivity)
   have h:=BackRef.gcubic_bound (2*L) hσ0 hR (by push_cast;linarith[hσ]) (2*L) le_rfl ξ b1 b2
   exact h.trans (mul_le_mul_of_nonneg_right (hG ξ h2 h3) (by positivity))
  have h:=lagrange_complex lagW_def hv (a:=1-(L:ℝ)) (b:=L) (x:=d)
   (fun q hq=>by
    have a:(q:ℝ)+1≤2*L:=by exact_mod_cast hq
    exact ⟨by linarith,by linarith[(Nat.cast_nonneg q:(0:ℝ)≤ q)]⟩)
   ⟨by linarith,h1.trans hL'⟩ (BackRef.gcubic_contDiff lam mu nu) hM
  refine h.trans ((mul_le_mul_of_nonneg_left (node_prod_le h0 h1) (by positivity)).trans
   (le_of_eq ?_))
  have hf:((2*L).factorial:ℝ)≠0:=by positivity
  have e16:(16:ℝ)^L=4^L*4^L:=by rw[←mul_pow];norm_num
  have e2:((B+ σ)/2)^(2*L)=(B+ σ)^(2*L)/4^L:=by
   rw[div_pow,pow_mul 2 2 L];norm_num
  rw[half_prod_eq,e16,e2]
  field_simp
 ·have a0:=norm_nonneg lam
  have a1:=mul_le_mul_of_nonneg_left hL' (by positivity:0≤2*‖mu‖)
  have a2:=mul_le_mul_of_nonneg_left (one_le_pow₀ hL':(1:ℝ)≤(L:ℝ)^2) (by positivity:0≤3*‖nu‖)
  have a3:=norm_nonneg mu
  have a4:=norm_nonneg nu
  have hB0:B+ σ=0:=by linarith[hσ0]
  have hl:lam=0:=norm_eq_zero.mp (by linarith[hσ0])
  have hm:mu=0:=norm_eq_zero.mp (by linarith[hσ0])
  have hn:nu=0:=norm_eq_zero.mp (by linarith[hσ0])
  have hs:=lag_sum_one lagW_def hL d
  simp only[hl,hm,hn,zero_mul,add_zero,Complex.exp_zero,one_mul]
  rw[←Complex.ofReal_sum,hs,Complex.ofReal_one,sub_self,norm_zero,hB0]
  exact mul_nonneg (mul_nonneg hG0 ((even_two_mul L).pow_nonneg _)) (by positivity)
end
section
variable {lagW : ℕ → (ℕ → ℝ) → ℝ → ℕ → ℝ}
 (lagW_def : ∀ (n : ℕ) (v : ℕ → ℝ) (x : ℝ) (i : ℕ), lagW n v x i = ∏ j ∈ (range n).erase i, (x-v j)/(v i-v j))
 {g : ℝ → ℝ}
 {a : ℝ}
 {c : ℝ}
 (g_def : ∀ x : ℝ, g x = Real.exp (-(a*(x-c)^2/2)))
 {th : ℝ → ℝ}
 {F : ℝ → ℂ}
 {N : ℕ}
 {T0 : ℝ}
 {H : ℝ}
 (F_def : ∀ x : ℝ, F x = (g x : ℂ) * ∑ n ∈ Icc 1 N, Complex.exp (((th (T0+x*H)-(T0+x*H)*Real.log n : ℝ) : ℂ)*Complex.I)/((√(n : ℝ) : ℝ) : ℂ))

include lagW_def g_def F_def in
theorem interp_true {L : ℕ} (hL : 1 ≤ L) (ha : 0 ≤ a) {j d θ₀ θ₁ θ₂ θ₃ δ B σ ρ Λ : ℝ}
    (h0 : 0 ≤ d) (h1 : d ≤ 1)
    (hph : ∀ s : ℝ, 1-(L : ℝ) ≤ s → s ≤ L →
      |th (T0+(j+s)*H)-(θ₀+θ₁*s+θ₂*s^2+θ₃*s^3)| ≤ δ)
    (hB : ∀ n ∈ Icc 1 N,
      |θ₁-H*Real.log n-Real.pi/2| + a * |j-c| + (a+2 * |θ₂|)*L+3 * |θ₃| * L^2 ≤ B)
    (hσ0 : 0 ≤ σ)
    (hσ : 2*L*(a+2 * |θ₂| + 6 * |θ₃| * L)*(B+σ)+12*L^2 * |θ₃| ≤ σ*(B+σ)^2)
    (hρ : ∀ s : ℝ, 1-(L : ℝ) ≤ s → s ≤ L → g (j+s) ≤ ρ*g (j+d))
    (hΛ : ∑ q ∈ range (2*L), |lagW (2*L) (fun q => (L : ℝ)-q) d q| ≤ Λ) :
    ‖∑ q ∈ range (2*L), ((lagW (2*L) (fun q => (L : ℝ)-q) d q : ℂ)
         * Complex.exp (((Real.pi/2*(d-((L : ℝ)-q)) : ℝ) : ℂ)*Complex.I))
        * F (j+((L : ℝ)-q))
       - F (j+d)‖
      ≤ (∑ n ∈ Icc 1 N, 1 / √(n : ℝ))*(ρ*g (j+d))
        * (((B+σ)/2)^(2*L)*((L.centralBinom : ℝ)/4^L)+δ*(Λ+1)) := by
 have hL':(1:ℝ)≤ L:=by exact_mod_cast hL
 have hg:∀ x:ℝ,0< g x:=fun x=>by rw[g_def];exact Real.exp_pos _
 have hd1:1-(L:ℝ)≤ d:=by linarith
 have hd2:d≤ L:=h1.trans hL'
 have hδ:0≤ δ:=(abs_nonneg _).trans (hph d hd1 hd2)
 have hρg:0≤ ρ*g (j+d):=(hg _).le.trans (hρ d hd1 hd2)
 have nI:∀ x:ℝ,‖(x:ℂ)*Complex.I‖= |x|:=fun x=>by
  rw[norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
 obtain ⟨w,hw⟩:∃ w:ℕ→ ℂ,∀ q,(lagW (2*L) (fun q=>(L:ℝ)-q) d q:ℂ)
   * Complex.exp (((Real.pi/2*(d-((L:ℝ)-q)):ℝ):ℂ)*Complex.I)= w q:=⟨_,fun _=>rfl⟩
 obtain ⟨Tm,hTm⟩:∃ Tm:ℕ→ ℝ→ ℂ,∀ n s,Tm n s=(g (j+s):ℂ)
   * Complex.exp (((th (T0+(j+s)*H)-(T0+(j+s)*H)*Real.log n:ℝ):ℂ)*Complex.I) :=
  ⟨_,fun _ _=>rfl⟩
 have hF:∀ s:ℝ,F (j+s)= ∑ n∈ Icc 1 N,((1/√(n:ℝ):ℝ):ℂ)*Tm n s:=fun s=>by
  rw[F_def,mul_sum]
  exact sum_congr rfl fun n _=>by rw[hTm];push_cast;ring
 have key:∀ n∈ Icc 1 N,‖∑ q∈ range (2*L),w q*Tm n ((L:ℝ)-q)-Tm n d‖
   ≤ ρ*g (j+d)*(((B+ σ)/2)^(2*L)*((L.centralBinom:ℝ)/4^L)+ δ*(Λ+1)):=by
  intro n hn
  obtain ⟨lam,hlam⟩:∃ lam:ℂ,lam=((θ₁-H*Real.log n-Real.pi/2:ℝ):ℂ)*Complex.I
    - ((a*(j-c):ℝ):ℂ):=⟨_,rfl⟩
  obtain ⟨mu,hmu⟩:∃ mu:ℂ,mu=(θ₂:ℂ)*Complex.I-((a/2:ℝ):ℂ):=⟨_,rfl⟩
  obtain ⟨nu,hnu⟩:∃ nu:ℂ,nu=(θ₃:ℂ)*Complex.I:=⟨_,rfl⟩
  obtain ⟨K,hK⟩:∃ K:ℂ,K=(g j:ℂ)
    * Complex.exp (((θ₀-(T0+j*H)*Real.log n:ℝ):ℂ)*Complex.I):=⟨_,rfl⟩
  obtain ⟨E,hE⟩:∃ E:ℝ→ ℂ,∀ s:ℝ,Complex.exp (lam*s+mu*s^2+nu*s^3)= E s :=
   ⟨_,fun _=>rfl⟩
  have hKn:‖K‖= g j:=by
   rw[hK,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_of_nonneg (hg j).le]
  have hV:∀ s:ℝ,K*Complex.exp (((Real.pi/2*s:ℝ):ℂ)*Complex.I)*E s
    = (g (j+s):ℂ)*Complex.exp (((θ₀+ θ₁*s+ θ₂*s^2+ θ₃*s^3
      - (T0+(j+s)*H)*Real.log n:ℝ):ℂ)*Complex.I):=fun s=>by
   rw[←hE,hK,g_def,g_def,Complex.ofReal_exp,Complex.ofReal_exp,←Complex.exp_add,
    ←Complex.exp_add,←Complex.exp_add,←Complex.exp_add,hlam,hmu,hnu]
   congr 1
   push_cast
   ring
  have hEn:∀ s:ℝ,‖E s‖= g (j+s)/g j:=fun s=>by
   have h:=congrArg norm (hV s)
   rw[norm_mul,norm_mul,hKn,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul,
    Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_of_nonneg (hg _).le] at h
   rw[eq_div_iff (hg j).ne',mul_comm]
   exact h
  have hU:∀ s:ℝ,1-(L:ℝ)≤ s→ s≤ L →
    ‖Tm n s-K*Complex.exp (((Real.pi/2*s:ℝ):ℂ)*Complex.I)*E s‖≤ ρ*g (j+d)* δ :=
   fun s h2 h3=>by
    rw[hV,hTm,←mul_sub,norm_mul,Complex.norm_of_nonneg (hg _).le]
    refine mul_le_mul (hρ s h2 h3) ((exp_I_lip _ _).trans ?_) (norm_nonneg _) hρg
    rw[sub_sub_sub_cancel_right]
    exact hph s h2 h3
  have nmu:‖mu‖≤ |θ₂| + a/2:=by
   rw[hmu]
   refine (norm_sub_le _ _).trans (add_le_add (nI _).le ?_)
   rw[Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have nnu:‖nu‖= |θ₃|:=by rw[hnu];exact nI _
  have hG:=interp_gcubic lagW_def hL (lam:=lam) (mu:=mu) (nu:=nu) (B:=B) (σ:=σ)
   (q2:=a+2* |θ₂| + 6* |θ₃| * L) (G:=ρ*g (j+d)/g j) h0 h1
   (by
    have h1:‖lam‖≤ |θ₁-H*Real.log n-Real.pi/2| + a* |j-c|:=by
     rw[hlam]
     refine (norm_sub_le _ _).trans (add_le_add (nI _).le ?_)
     rw[Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg ha]
    have h2:=mul_le_mul_of_nonneg_right nmu (Nat.cast_nonneg L)
    rw[nnu]
    linarith[hB n hn])
   (by rw[nnu];linarith) hσ0 (by rw[nnu];exact hσ)
   (fun s h2 h3=>by
    rw[hE,hEn]
    exact div_le_div_of_nonneg_right (hρ s h2 h3) (hg j).le)
  simp only[hE] at hG
  refine (split_bound (V:=fun q:ℕ=>K*Complex.exp (((Real.pi/2*((L:ℝ)-q):ℝ):ℂ)
    * Complex.I)*E ((L:ℝ)-q)) (Vd:=K*Complex.exp (((Real.pi/2*d:ℝ):ℂ)*Complex.I)*E d)
   (A:=ρ*g (j+d)*(((B+ σ)/2)^(2*L)*((L.centralBinom:ℝ)/4^L)))
   (ε:=ρ*g (j+d)* δ) (Λ:=Λ) ?_
   (fun q hq=>by
    have a1:(q:ℝ)+1≤2*L:=by exact_mod_cast mem_range.mp hq
    exact hU _ (by linarith) (by linarith[(Nat.cast_nonneg q:(0:ℝ)≤ q)]))
   (hU d hd1 hd2) ?_ (mul_nonneg hρg hδ)).trans (le_of_eq (by ring))
  ·rw[sum_congr rfl fun q _=>show w q*(K*Complex.exp (((Real.pi/2*((L:ℝ)-q):ℝ):ℂ)
     * Complex.I)*E ((L:ℝ)-q))= K*Complex.exp (((Real.pi/2*d:ℝ):ℂ)*Complex.I)
      * (E ((L:ℝ)-q)*(lagW (2*L) (fun q=>(L:ℝ)-q) d q:ℂ)) by
    rw[←hw,show Complex.exp (((Real.pi/2*d:ℝ):ℂ)*Complex.I)
     = Complex.exp (((Real.pi/2*(d-((L:ℝ)-q)):ℝ):ℂ)*Complex.I)
      * Complex.exp (((Real.pi/2*((L:ℝ)-q):ℝ):ℂ)*Complex.I) by
     rw[←Complex.exp_add];congr 1;push_cast;ring]
    ring,←mul_sum,←mul_sub,norm_mul,norm_mul,hKn,Complex.norm_exp_ofReal_mul_I,mul_one,
    norm_sub_rev]
   exact (le_div_iff₀' (hg j)).mp (hG.trans (le_of_eq (by
    rw[div_mul_eq_mul_div,div_mul_eq_mul_div,mul_assoc])))
  ·refine le_trans (le_of_eq (sum_congr rfl fun q _=>?_)) hΛ
   rw[←hw,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
 simp only[hw]
 rw[show ∑ q∈ range (2*L),w q*F (j+((L:ℝ)-q))-F (j+d)
   = ∑ n∈ Icc 1 N,((1/√(n:ℝ):ℝ):ℂ)
     * (∑ q∈ range (2*L),w q*Tm n ((L:ℝ)-q)-Tm n d) by
  simp only[hF,mul_sub,mul_sum,sum_sub_distrib]
  rw[sum_comm]
  exact congrArg (·-_) (sum_congr rfl fun n _=>sum_congr rfl fun q _=>by ring),
  sum_mul,sum_mul]
 refine (norm_sum_le _ _).trans (sum_le_sum fun n hn=>?_)
 rw[norm_mul,Complex.norm_of_nonneg (by positivity),mul_assoc]
 exact mul_le_mul_of_nonneg_left (key n hn) (by positivity)
include g_def F_def in
theorem F_norm_le (x:ℝ):‖F x‖≤ g x* ∑ n∈ Icc 1 N,1/√(n:ℝ):=by
 have hg:0< g x:=by rw[g_def];exact Real.exp_pos _
 rw[F_def,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
 refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun n _=>?_))) hg.le
 rw[norm_div,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
  abs_of_nonneg (Real.sqrt_nonneg _)]
end
section
variable {g : ℝ → ℝ}

theorem int01 {g g':ℝ→ ℝ} {b:ℝ} {n:ℕ} (hd:∀ x∈ Set.Icc (0:ℝ) 1,HasDerivAt g (g' x) x)
  (h0:g 0=0) (hb:∀ x∈ Set.Icc (0:ℝ) 1,|g' x| ≤ b*x^n) :
  ∀ x∈ Set.Icc (0:ℝ) 1,|g x| ≤ b/((n:ℝ)+1)*x^(n+1):=fun x hx =>
 image_norm_le_of_norm_deriv_right_le_deriv_boundary (f:=g) (f':=g')
  (B:=fun x=>b/((n:ℝ)+1)*x^(n+1)) (B':=fun x=>b*x^n)
  (fun x hx=>(hd x hx).continuousAt.continuousWithinAt)
  (fun x hx=>(hd x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt) (by simp[h0])
  (fun x=>((hasDerivAt_pow (n+1) x).const_mul _).congr_deriv (by
   have:((n:ℝ)+1)≠0:=by positivity
   rw[Nat.add_sub_cancel];push_cast;field_simp))
  (fun x hx=>hb x ⟨hx.1,hx.2.le⟩) hx
end
theorem taylor4 {f0 f1 f2 f3 f4:ℝ→ ℝ} {t u K:ℝ}
  (hd0:∀ s∈ Set.Icc (0:ℝ) 1,HasDerivAt f0 (f1 (t+s*u)) (t+s*u))
  (hd1:∀ s∈ Set.Icc (0:ℝ) 1,HasDerivAt f1 (f2 (t+s*u)) (t+s*u))
  (hd2:∀ s∈ Set.Icc (0:ℝ) 1,HasDerivAt f2 (f3 (t+s*u)) (t+s*u))
  (hd3:∀ s∈ Set.Icc (0:ℝ) 1,HasDerivAt f3 (f4 (t+s*u)) (t+s*u))
  (hb:∀ s∈ Set.Icc (0:ℝ) 1,|f4 (t+s*u)| ≤ K) :
  |f0 (t+u)-(f0 t+f1 t*u+f2 t/2*u^2+f3 t/6*u^3)| ≤ u^4*(K/24):=by
 have hc:∀ {f f':ℝ→ ℝ} (k:ℕ) {s:ℝ},HasDerivAt f (f' (t+s*u)) (t+s*u) →
   HasDerivAt (fun s:ℝ=>u^k*f (t+s*u)) (u^(k+1)*f' (t+s*u)) s :=
  fun k s h=>((h.comp s (by simpa using ((hasDerivAt_id' s).mul_const u).const_add t)).const_mul
   (u^k)).congr_deriv (by ring)
 have L3:=int01 (n:=0) (b:=u^4*K)
  (fun s hs=>(hc 3 (hd3 s hs)).sub (tay01 (u^3*f3 (t+0*u)) 0 0 0 s)) (by simp)
  (fun s hs=>by
   have h:=mul_le_mul_of_nonneg_left (hb s hs) (by positivity:0≤ u^4)
   show |u^(3+1)*f4 (t+s*u)-(0+0*s+0*s^2/2+0*s^3/6)| ≤ u^4*K*s^0
   rw[show u^(3+1)*f4 (t+s*u)-(0+0*s+0*s^2/2+0*s^3/6)
    = u^4*f4 (t+s*u) by ring,abs_mul,abs_of_nonneg (by positivity:0≤ u^4),
    pow_zero,mul_one]
   exact h)
 have L2:=int01 (fun s hs=>(hc 2 (hd2 s hs)).sub
  (tay01 (u^2*f2 (t+0*u)) (u^3*f3 (t+0*u)) 0 0 s)) (by simp) L3
 have L1:=int01 (fun s hs=>(hc 1 (hd1 s hs)).sub
  (tay01 (u^1*f1 (t+0*u)) (u^2*f2 (t+0*u)) (u^3*f3 (t+0*u)) 0 s)) (by simp) L2
 have L0:=int01 (fun s hs=>(hc 0 (hd0 s hs)).sub
  (tay01 (u^0*f0 (t+0*u)) (u^1*f1 (t+0*u)) (u^2*f2 (t+0*u))
   (u^3*f3 (t+0*u)) s)) (by simp) L1 1 (Set.right_mem_Icc.mpr zero_le_one)
 refine (le_of_eq (congrArg abs ?_)).trans (L0.trans (le_of_eq ?_))
 ·simp only[Pi.sub_apply,zero_mul,add_zero,one_mul,pow_zero,pow_one,one_pow,mul_one]
  ring
 ·push_cast
  ring
section
variable {c : ℝ}

theorem th_inv (c:ℝ) (hc:c≠0) (k:ℕ) {x:ℝ} (hx:x≠0) :
  HasDerivAt (fun y:ℝ=>1/(c*y^(k+1))) (-(((k:ℝ)+1)/(c*x^(k+2)))) x:=by
 have h:=(hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_pow (k+1) x).const_mul c)
  (mul_ne_zero hc (pow_ne_zero _ hx))
 exact h.congr_deriv (by
  simp only[Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  field_simp
  ring)
end
section
variable {th : ℝ → ℝ}
 (th_def : ∀ u : ℝ, th u = u/2*Real.log (u/(2*Real.pi))-u/2-Real.pi/8+1/(48*u))

include th_def in
theorem th_cubic {t tm u : ℝ} (htm : 0 < tm) (ht : tm ≤ t) (hu : tm ≤ t+u) :
    |th (t+u)-(th t+(Real.log (t/(2*Real.pi))/2-1/(48*t^2))*u
      + (1/(2*t)+1/(24*t^3))/2*u^2
      + (-(1/(2*t^2))-1/(8*t^4))/6*u^3)|
     ≤ u^4*(1/(24*tm^3)+1/(48*tm^5)) := by
 obtain rfl:th=_:=funext th_def
 have hpi:(2*Real.pi)≠0:=by positivity
 have hx:∀ s∈ Set.Icc (0:ℝ) 1,tm≤ t+s*u:=fun s hs=>by
  nlinarith[hs.1,hs.2]
 have hl:∀ x:ℝ,0< x →
   HasDerivAt (fun x:ℝ=>Real.log (x/(2*Real.pi))) (1/(2*Real.pi)/(x/(2*Real.pi))) x :=
  fun x hx=>((hasDerivAt_id' x).div_const (2*Real.pi)).log (by positivity)
 have h:=taylor4 (t:=t) (u:=u) (K:=1/tm^3+1/(2*tm^5))
  (f0:=fun u:ℝ=>u/2*Real.log (u/(2*Real.pi))-u/2-Real.pi/8+1/(48*u))
  (f1:=fun x:ℝ=>Real.log (x/(2*Real.pi))/2-1/(48*x^2))
  (f2:=fun x:ℝ=>1/(2*x)+1/(24*x^3))
  (f3:=fun x:ℝ=>-(1/(2*x^2))-1/(8*x^4))
  (f4:=fun x:ℝ=>1/x^3+1/(2*x^5))
  (fun s hs=>by
   have hx0:=htm.trans_le (hx s hs)
   have ha:HasDerivAt (fun x:ℝ=>x/2) (1/2) (t+s*u):=(hasDerivAt_id' (t+s*u)).div_const 2
   have hi:HasDerivAt (fun x:ℝ=>1/(48*x)) (-(1/(48*(t+s*u)^2))) (t+s*u):=by
    simpa using th_inv 48 (by norm_num) 0 hx0.ne'
   exact ((((ha.mul (hl _ hx0)).sub ha).sub_const (Real.pi/8)).add hi).congr_deriv
    (by field_simp;ring))
  (fun s hs=>by
   have hx0:=htm.trans_le (hx s hs)
   exact (((hl _ hx0).div_const 2).sub (th_inv 48 (by norm_num) 1 hx0.ne')).congr_deriv
    (by push_cast;field_simp;ring))
  (fun s hs=>by
   have hx0:=htm.trans_le (hx s hs)
   have hi:HasDerivAt (fun x:ℝ=>1/(2*x)) (-(1/(2*(t+s*u)^2))) (t+s*u):=by
    simpa using th_inv 2 (by norm_num) 0 hx0.ne'
   exact (hi.add (th_inv 24 (by norm_num) 2 hx0.ne')).congr_deriv (by push_cast;field_simp;ring))
  (fun s hs=>by
   have hx0:=htm.trans_le (hx s hs)
   exact ((th_inv 2 (by norm_num) 1 hx0.ne').neg.sub (th_inv 8 (by norm_num) 3 hx0.ne')).congr_deriv
    (by push_cast;field_simp;ring))
  (fun s hs=>by
   have hx0:=htm.trans_le (hx s hs)
   have h3:1/(t+s*u)^3≤1/tm^3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ htm.le (hx s hs) 3)
   have h5:1/(2*(t+s*u)^5)≤1/(2*tm^5) :=
    one_div_le_one_div_of_le (by positivity) (by linarith[pow_le_pow_left₀ htm.le (hx s hs) 5])
   rw[abs_of_nonneg (by positivity)]
   linarith)
 refine h.trans (le_of_eq ?_)
 field_simp
 ring
end
section
variable {lagW : ℕ → (ℕ → ℝ) → ℝ → ℕ → ℝ}
 (lagW_def : ∀ (n : ℕ) (v : ℕ → ℝ) (x : ℝ) (i : ℕ), lagW n v x i = ∏ j ∈ (range n).erase i, (x-v j)/(v i-v j))
 {g : ℝ → ℝ}
 {a : ℝ}
 {c : ℝ}
 (g_def : ∀ x : ℝ, g x = Real.exp (-(a*(x-c)^2/2)))
 {th : ℝ → ℝ}
 {F : ℝ → ℂ}
 {N : ℕ}
 {T0 : ℝ}
 {H : ℝ}
 (F_def : ∀ x : ℝ, F x = (g x : ℂ) * ∑ n ∈ Icc 1 N, Complex.exp (((th (T0+x*H)-(T0+x*H)*Real.log n : ℝ) : ℂ)*Complex.I)/((√(n : ℝ) : ℝ) : ℂ))

include lagW_def g_def F_def in
theorem refine_point {L : ℕ} (hL : 1 ≤ L) (ha : 0 ≤ a) {j : ℕ} {d θ₀ θ₁ θ₂ θ₃ δ B σ ρ Λ Λt : ℝ}
    (h0 : 0 ≤ d) (h1 : d ≤ 1) (hj : L ≤ j+1)
    (hph : ∀ s : ℝ, 1-(L : ℝ) ≤ s → s ≤ L →
      |th (T0+((j : ℝ)+s)*H)-(θ₀+θ₁*s+θ₂*s^2+θ₃*s^3)| ≤ δ)
    (hB : ∀ n ∈ Icc 1 N,
      |θ₁-H*Real.log n-Real.pi/2| + a * |(j : ℝ)-c| + (a+2 * |θ₂|)*L
       + 3 * |θ₃| * L^2 ≤ B)
    (hσ0 : 0 ≤ σ)
    (hσ : 2*L*(a+2 * |θ₂| + 6 * |θ₃| * L)*(B+σ)+12*L^2 * |θ₃| ≤ σ*(B+σ)^2)
    (hρ : ∀ s : ℝ, 1-(L : ℝ) ≤ s → s ≤ L → g ((j : ℝ)+s) ≤ ρ*g ((j : ℝ)+d))
    (hΛ : ∑ q ∈ range (2*L), |lagW (2*L) (fun q => (L : ℝ)-q) d q| ≤ Λ)
    {ξ η ρt ιt : ℕ → ℤ} {S T κ Ea Eg : ℝ} (hS : 0 < S) (hT : 0 < T) (hκ : 0 ≤ κ)
    (hEa : 0 ≤ Ea) (hEg : 0 ≤ Eg)
    (hlane : ∀ q < 2*L, ‖((ξ (j+L-q) : ℂ)+(η (j+L-q) : ℂ)*Complex.I)
       - (S : ℂ)*F ((j+L-q : ℕ) : ℝ)‖ ≤ S*(Ea+Eg*g ((j+L-q : ℕ) : ℝ)))
    (hρt : ∀ q < 2*L, |(ρt q : ℝ)-T*((lagW (2*L) (fun q => (L : ℝ)-q) d q : ℂ)
      * Complex.exp (((Real.pi/2*(d-((L : ℝ)-q)) : ℝ) : ℂ)*Complex.I)).re| ≤ κ)
    (hιt : ∀ q < 2*L, |(ιt q : ℝ)-T*((lagW (2*L) (fun q => (L : ℝ)-q) d q : ℂ)
      * Complex.exp (((Real.pi/2*(d-((L : ℝ)-q)) : ℝ) : ℂ)*Complex.I)).im| ≤ κ)
    (hΛt : ∑ q ∈ range (2*L), ‖(ρt q : ℂ)+(ιt q : ℂ)*Complex.I‖ ≤ T*Λt) :
    |((∑ q ∈ range (2*L), (ρt q*ξ (j+L-q)-ιt q*η (j+L-q)) : ℤ) : ℝ)
       - T*S*(g ((j : ℝ)+d) * ∑ n ∈ Icc 1 N,
         Real.cos (th (T0+((j : ℝ)+d)*H)-(T0+((j : ℝ)+d)*H)*Real.log n) / √(n : ℝ))|
      ≤ T*S*(Λt*Ea
        + (Λt*Eg+(∑ n ∈ Icc 1 N, 1 / √(n : ℝ))
          * (3*L*κ/T+((B+σ)/2)^(2*L)*((L.centralBinom : ℝ)/4^L)
           + δ*(Λ+1)))*(ρ*g ((j : ℝ)+d))) := by
 have hg:∀ x,0< g x:=fun x=>by rw[g_def];exact Real.exp_pos _
 have hAs:0≤ ∑ n∈ Icc 1 N,1/√(n:ℝ):=sum_nonneg fun n _=>by positivity
 have hk:∀ q∈ range (2*L),((j+L-q:ℕ):ℝ)=(j:ℝ)+((L:ℝ)-q):=fun q hq=>by
  rw[Nat.cast_sub (by have:=mem_range.mp hq;omega)];push_cast;ring
 have hgk:∀ q∈ range (2*L),g ((j+L-q:ℕ):ℝ)≤ ρ*g ((j:ℝ)+d):=fun q hq=>by
  have a1:(q:ℝ)+1≤2*L:=by exact_mod_cast mem_range.mp hq
  rw[hk q hq]
  exact hρ _ (by linarith) (by linarith[(Nat.cast_nonneg q:(0:ℝ)≤ q)])
 have hρg:0≤ ρ*g ((j:ℝ)+d):=(hg _).le.trans (hgk 0 (mem_range.mpr (by omega)))
 have hB3:=interp_true lagW_def g_def F_def hL ha (j:=(j:ℝ)) h0 h1 hph hB hσ0 hσ hρ hΛ
 obtain ⟨w,hw⟩:∃ w:ℕ→ ℂ,∀ q,(lagW (2*L) (fun q=>(L:ℝ)-q) d q:ℂ)
   * Complex.exp (((Real.pi/2*(d-((L:ℝ)-q)):ℝ):ℂ)*Complex.I)= w q:=⟨_,fun _=>rfl⟩
 obtain ⟨z,hz⟩:∃ z:ℕ→ ℂ,∀ q,(ρt q:ℂ)+(ιt q:ℂ)*Complex.I= z q:=⟨_,fun _=>rfl⟩
 obtain ⟨Z,hZ⟩:∃ Z:ℕ→ ℂ,∀ q,(ξ (j+L-q):ℂ)+(η (j+L-q):ℂ)*Complex.I= Z q :=
  ⟨_,fun _=>rfl⟩
 obtain ⟨Fk,hFk⟩:∃ Fk:ℕ→ ℂ,∀ q,F ((j+L-q:ℕ):ℝ)= Fk q:=⟨_,fun _=>rfl⟩
 simp only[hw] at hρt hιt hB3
 rw[←sum_congr rfl fun q hq=>show w q*Fk q=_ by rw[←hFk,hk q hq]] at hB3
 simp only[hz,hZ,hFk] at hlane hΛt
 rw[show ((∑ q∈ range (2*L),(ρt q* ξ (j+L-q)- ιt q* η (j+L-q)):ℤ):ℝ)
    - T*S*(g ((j:ℝ)+d)* ∑ n∈ Icc 1 N,
      Real.cos (th (T0+((j:ℝ)+d)*H)-(T0+((j:ℝ)+d)*H)*Real.log n)/√(n:ℝ))
   = (∑ q∈ range (2*L),z q*(Z q-(S:ℂ)*Fk q)
     + (S:ℂ)* ∑ q∈ range (2*L),(z q-(T:ℂ)*w q)*Fk q
     + ((T*S:ℝ):ℂ)*(∑ q∈ range (2*L),w q*Fk q-F ((j:ℝ)+d))).re by
  rw[show ∑ q∈ range (2*L),z q*(Z q-(S:ℂ)*Fk q)
     + (S:ℂ)* ∑ q∈ range (2*L),(z q-(T:ℂ)*w q)*Fk q
     + ((T*S:ℝ):ℂ)*(∑ q∈ range (2*L),w q*Fk q-F ((j:ℝ)+d))
    = ∑ q∈ range (2*L),z q*Z q-((T*S:ℝ):ℂ)*F ((j:ℝ)+d) by
   rw[mul_sum,mul_sub,mul_sum,←sum_add_distrib,←add_sub_assoc,←sum_add_distrib]
   exact congrArg (·-_) (sum_congr rfl fun q _=>by push_cast;ring),
   Complex.sub_re,Complex.re_ofReal_mul,Complex.re_sum,F_def,Complex.re_ofReal_mul,Complex.re_sum,
   Int.cast_sum]
  congr 1
  ·exact sum_congr rfl fun q _=>by rw[←hz,←hZ];simp
  ·congr 2
   exact sum_congr rfl fun n _=>by rw[Complex.div_ofReal_re,Complex.exp_ofReal_mul_I_re]]
 refine (Complex.abs_re_le_norm _).trans ((norm_add₃_le).trans ((add_le_add (add_le_add
  (?_:_≤ T* Λt*(S*(Ea+Eg*(ρ*g ((j:ℝ)+d)))))
  (?_:_≤ S*((2*L:ℕ)*(3/2* κ*(ρ*g ((j:ℝ)+d)* ∑ n∈ Icc 1 N,1/√(n:ℝ))))))
  (?_:_≤ T*S*((∑ n∈ Icc 1 N,1/√(n:ℝ))*(ρ*g ((j:ℝ)+d))
   * (((B+ σ)/2)^(2*L)*((L.centralBinom:ℝ)/4^L)+ δ*(Λ+1))))).trans (le_of_eq ?_)))
 ·exact (norm_sum_le _ _).trans ((sum_le_sum fun q hq=>(norm_mul _ _).le.trans
   (mul_le_mul_of_nonneg_left ((hlane q (mem_range.mp hq)).trans (mul_le_mul_of_nonneg_left
    (by linarith[mul_le_mul_of_nonneg_left (hgk q hq) hEg]) hS.le)) (norm_nonneg _))).trans
   ((sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hΛt
    (mul_nonneg hS.le (add_nonneg hEa (mul_nonneg hEg hρg))))))
 ·rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun q hq=>?_).trans
   (by rw[card_range,nsmul_eq_mul]))) hS.le
  rw[norm_mul,←hz,←hFk]
  exact mul_le_mul (tap_err (hρt q (mem_range.mp hq)) (hιt q (mem_range.mp hq)))
   ((F_norm_le g_def F_def _).trans (mul_le_mul_of_nonneg_right (hgk q hq) hAs))
   (norm_nonneg _) (by positivity)
 ·rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hT hS)]
  exact mul_le_mul_of_nonneg_left hB3 (mul_pos hT hS).le
 ·push_cast
  field_simp
  ring
end
end BackRef
-- Back end, refinement: the error of the refined value at a fine point.
namespace BackRef
section
variable {lagW : ℕ → (ℕ → ℝ) → ℝ → ℕ → ℝ}
 (lagW_def : ∀ (n : ℕ) (v : ℕ → ℝ) (x : ℝ) (i : ℕ), lagW n v x i = ∏ j ∈ (range n).erase i, (x-v j)/(v i-v j))
 {g : ℝ → ℝ}
 {a : ℝ}
 {c : ℝ}
 (g_def : ∀ x : ℝ, g x = Real.exp (-(a*(x-c)^2/2)))
 {th : ℝ → ℝ}
 (th_def : ∀ u : ℝ, th u = u/2*Real.log (u/(2*Real.pi))-u/2-Real.pi/8+1/(48*u))
 {F : ℝ → ℂ}
 {N : ℕ}
 {T0 : ℝ}
 {H : ℝ}
 (F_def : ∀ x : ℝ, F x = (g x : ℂ) * ∑ n ∈ Icc 1 N, Complex.exp (((th (T0+x*H)-(T0+x*H)*Real.log n : ℝ) : ℂ)*Complex.I)/((√(n : ℝ) : ℝ) : ℂ))

include lagW_def g_def th_def F_def in
theorem refine_bound {FP FT L RS J q Bc j : ℕ} {x y tr ti : ℕ → ℕ} {ξ η : ℕ → ℤ}
    {Ea Eg B0 B D c2 c3 σ δ ρ Λ E0 E1 lam : ℝ} (hL : 1 ≤ L) (hq : q ≤ RS) (hRS : 0 < RS)
    (hx : ∀ i < J, (x i : ℤ) = ξ i+Bc)
    (hy : ∀ i < J, (y i : ℤ) = η i+Bc)
    (hlane : ∀ i < J, ‖((ξ i : ℂ)+(η i : ℂ)*Complex.I)-(2 : ℂ)^FP*F (i : ℝ)‖ ≤ 2^FP*(Ea+Eg*g (i : ℝ)))
    (hEa : 0 ≤ Ea)
    (hEg : 0 ≤ Eg)
    (ha : 0 ≤ a)
    (hT0 : 0 < T0)
    (hH : 0 < H)
    (hN : 1 ≤ N)
    (hlo : Real.pi/2-B0 ≤ H*(Real.log (T0/(2*Real.pi))/2-1/(48*T0^2)-Real.log N))
    (hhi : H*(Real.log ((T0+J*H)/(2*Real.pi))/2) ≤ Real.pi/2+B0)
    (hD : c ≤ D ∧ (J : ℝ)-c ≤ D)
    (hc2 : H^2*(1/(2*T0)+1/(24*T0^3))/2 ≤ c2)
    (hc3 : H^3*(1/(2*T0^2)+1/(8*T0^4))/6 ≤ c3)
    (hB : B0+a*D+(a+2*c2)*L+3*c3*L^2 ≤ B)
    (hσ0 : 0 ≤ σ)
    (hσ : 2*L*(a+2*c2+6*c3*L)*(B+σ)+12*L^2*c3 ≤ σ*(B+σ)^2)
    (hδ : (L*H)^4*(1/(24*T0^3)+1/(48*T0^5)) ≤ δ)
    (hρ : Real.exp (a*L*D) ≤ ρ)
    (hlam : lam ≤ Λ*2^FT)
    (hE0 : (Λ+9*L/2^FT)*Ea ≤ E0)
    (hE1 : ((Λ+9*L/2^FT)*Eg+(∑ n ∈ Icc 1 N, 1 / √(n : ℝ))*(9*L/2^FT+((B+σ)/2)^(2*L)*((L.centralBinom : ℝ)/4^L)+δ*(Λ+L/2^FT+1)))*ρ ≤ E1)
    (hw : ∑ k ∈ range (2*L), |lagW (2*L) (fun q => (L : ℝ)-q) ((q : ℝ)/RS) k| ≤ (lam+L)/2^FT)
    (htap : ∀ k < 2*L,
      |(tr k : ℝ)-2^(FT+1)-2^FT*((lagW (2*L) (fun q => (L : ℝ)-q) ((q : ℝ)/RS) k : ℂ)
       * Complex.exp (((Real.pi/2*((q : ℝ)/RS-((L : ℝ)-k)) : ℝ) : ℂ)*Complex.I)).re| ≤ 3 ∧
      |(ti k : ℝ)-2^(FT+1)-2^FT*((lagW (2*L) (fun q => (L : ℝ)-q) ((q : ℝ)/RS) k : ℂ)
       * Complex.exp (((Real.pi/2*((q : ℝ)/RS-((L : ℝ)-k)) : ℝ) : ℂ)*Complex.I)).im| ≤ 3)
    (hnorm : ∑ k ∈ range (2*L), ‖((((tr k : ℤ)-2^(FT+1) : ℤ) : ℂ)
       + (((ti k : ℤ)-2^(FT+1) : ℤ) : ℂ)*Complex.I)‖ ≤ lam+8*L)
    (hj1 : L ≤ j+1) (hj2 : j+L < J) :
    |((∑ k ∈ range (2*L), (((tr k : ℤ)-2^(FT+1))*((x (j+L-k) : ℤ)-Bc)
        - ((ti k : ℤ)-2^(FT+1))*((y (j+L-k) : ℤ)-Bc)) : ℤ) : ℝ)
       - 2^(FP+FT)*(g ((j : ℝ)+(q : ℝ)/RS) * ∑ n ∈ Icc 1 N,
         Real.cos (th (T0+((j : ℝ)+(q : ℝ)/RS)*H)
          - (T0+((j : ℝ)+(q : ℝ)/RS)*H)*Real.log n) / √(n : ℝ))|
      ≤ 2^(FP+FT)*(E0+E1*g ((j : ℝ)+(q : ℝ)/RS)) := by
 obtain ⟨hD1,hD2⟩:=hD
 have hL0:(1:ℝ)≤ L:=by exact_mod_cast hL
 have hj0:(0:ℝ)≤ j:=Nat.cast_nonneg j
 have hjL:(L:ℝ)≤ j+1:=by exact_mod_cast hj1
 have hjJ:(j:ℝ)+L+1≤ J:=by exact_mod_cast hj2
 have hRS':(0:ℝ)< RS:=by exact_mod_cast hRS
 have hd0:(0:ℝ)≤(q:ℝ)/RS:=by positivity
 have hd1:(q:ℝ)/RS≤1:=(div_le_one hRS').mpr (by exact_mod_cast hq)
 have hpi:(0:ℝ)<2*Real.pi:=by positivity
 obtain ⟨t,ht⟩:∃ t:ℝ,t= T0+j*H:=⟨_,rfl⟩
 have htT:T0≤ t:=by rw[ht];nlinarith only[hj0,hH]
 have htJ:t≤ T0+J*H:=by rw[ht];nlinarith only[hjJ,hH,hL0]
 have ht0:0< t:=hT0.trans_le htT
 have hD0:0≤ D:=by linarith only[hD1,hD2,hjJ,hj0,hL0]
 obtain ⟨θ₁,hθ₁⟩:∃ θ₁:ℝ,θ₁=(Real.log (t/(2*Real.pi))/2-1/(48*t^2))*H:=⟨_,rfl⟩
 obtain ⟨θ₂,hθ₂⟩:∃ θ₂:ℝ,θ₂=(1/(2*t)+1/(24*t^3))/2*H^2:=⟨_,rfl⟩
 obtain ⟨θ₃,hθ₃⟩:∃ θ₃:ℝ,θ₃=(-(1/(2*t^2))-1/(8*t^4))/6*H^3:=⟨_,rfl⟩
 have iv:∀ (c:ℝ) (k:ℕ),0< c→1/(c*t^k)≤1/(c*T0^k):=fun c k hc =>
  one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0.le htT k) hc.le)
 have i1:1/(2*t)≤1/(2*T0):=by simpa using iv 2 1 (by norm_num)
 have a2:|θ₂| ≤ c2:=by
  rw[hθ₂,abs_of_nonneg (by positivity)]
  refine le_trans ?_ hc2
  have:=mul_le_mul_of_nonneg_left (add_le_add i1 (iv 24 3 (by norm_num))) (sq_nonneg H)
  linarith only[this]
 have a3:|θ₃| ≤ c3:=by
  have e:θ₃= -((1/(2*t^2)+1/(8*t^4))/6*H^3):=by rw[hθ₃];ring
  rw[e,abs_neg,abs_of_nonneg (by positivity)]
  refine le_trans ?_ hc3
  have:=mul_le_mul_of_nonneg_left (add_le_add (iv 2 2 (by norm_num)) (iv 8 4 (by norm_num))) (pow_nonneg hH.le 3)
  linarith only[this]
 have a1:∀ n∈ Icc 1 N,|θ₁-H*Real.log n-Real.pi/2| ≤ B0:=by
  intro n hn
  obtain ⟨hn1,hnN⟩:=mem_Icc.mp hn
  have hn1':(1:ℝ)≤ n:=by exact_mod_cast hn1
  have l1:Real.log (T0/(2*Real.pi))≤ Real.log (t/(2*Real.pi)) :=
   Real.log_le_log (by positivity) (div_le_div_of_nonneg_right htT hpi.le)
  have l2:Real.log (t/(2*Real.pi))≤ Real.log ((T0+J*H)/(2*Real.pi)) :=
   Real.log_le_log (by positivity) (div_le_div_of_nonneg_right htJ hpi.le)
  have l3:Real.log n≤ Real.log N:=Real.log_le_log (by linarith only[hn1']) (by exact_mod_cast hnN)
  have l4:0≤ Real.log n:=Real.log_nonneg hn1'
  have p:(0:ℝ)≤1/(48*t^2):=by positivity
  have lo:=mul_le_mul_of_nonneg_left (by linarith only[l1,iv 48 2 (by norm_num),l3] :
   Real.log (T0/(2*Real.pi))/2-1/(48*T0^2)-Real.log N
    ≤ Real.log (t/(2*Real.pi))/2-1/(48*t^2)-Real.log n) hH.le
  have hi:=mul_le_mul_of_nonneg_left (by linarith only[l2,p,l4] :
   Real.log (t/(2*Real.pi))/2-1/(48*t^2)-Real.log n
    ≤ Real.log ((T0+J*H)/(2*Real.pi))/2) hH.le
  rw[hθ₁,abs_le]
  constructor <;> linarith only[lo,hi,hlo,hhi]
 have hB0:0≤ B0:=by
  have:=abs_le.mp (a1 N (mem_Icc.mpr ⟨hN,le_rfl⟩))
  linarith only[this.1,this.2]
 have hc2':0≤ c2:=(abs_nonneg _).trans a2
 have hc3':0≤ c3:=(abs_nonneg _).trans a3
 have hBσ:0≤ B+ σ:=by
  have b1:=mul_nonneg ha hD0
  have b2:=mul_nonneg (by linarith only[ha,hc2']:0≤ a+2*c2) (Nat.cast_nonneg L)
  have b3:=mul_nonneg (mul_nonneg zero_le_three hc3') (sq_nonneg (L:ℝ))
  linarith only[b1,b2,b3,hB,hB0,hσ0]
 have hin:∀ s:ℝ,0≤(j:ℝ)+s→(j:ℝ)+s≤ J→ |(j:ℝ)+s-c| ≤ D:=fun s h1 h2 =>
  abs_le.mpr ⟨by linarith only[h1,hD1],by linarith only[h2,hD2]⟩
 have hρ':∀ s:ℝ,1-(L:ℝ)≤ s→ s≤ L→ g ((j:ℝ)+s)≤ ρ*g ((j:ℝ)+(q:ℝ)/RS):=by
  intro s hs1 hs2
  have u:=hin ((q:ℝ)/RS) (by linarith only[hj0,hd0]) (by linarith only[hjJ,hd1,hL0])
  have v:=hin s (by linarith only[hjL,hs1]) (by linarith only[hjJ,hs2])
  have w:|(q:ℝ)/RS-s| ≤ L:=abs_le.mpr ⟨by linarith only[hs2,hd0],by linarith only[hs1,hd1]⟩
  have k:((q:ℝ)/RS-s)*(((j:ℝ)+(q:ℝ)/RS-c)+((j:ℝ)+s-c))≤ L*(D+D) :=
   (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul w ((abs_add_le _ _).trans (add_le_add u v))
    (abs_nonneg _) (by linarith only[hL0])))
  rw[g_def,g_def]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hρ (Real.exp_pos _).le)
  rw[←Real.exp_add,Real.exp_le_exp]
  linarith only[mul_le_mul_of_nonneg_left k ha]
 have hph:∀ s:ℝ,1-(L:ℝ)≤ s→ s≤ L →
   |th (T0+((j:ℝ)+s)*H)-(th t+ θ₁*s+ θ₂*s^2+ θ₃*s^3)| ≤ δ:=by
  intro s hs1 hs2
  have h:=th_cubic th_def (t:=t) (tm:=T0) (u:=s*H) hT0 htT
   (by rw[ht];nlinarith only[hjL,hs1,hH])
  rw[show t+s*H= T0+((j:ℝ)+s)*H by rw[ht];ring] at h
  have h2:(s*H)^2≤((L:ℝ)*H)^2 :=
   sq_le_sq' (by nlinarith only[hs1,hH,hL0]) (by nlinarith only[hs2,hH])
  have h4:(s*H)^4≤((L:ℝ)*H)^4:=by
   have:=pow_le_pow_left₀ (sq_nonneg (s*H)) h2 2
   rwa[←pow_mul,←pow_mul] at this
  refine (le_of_eq (congrArg abs ?_)).trans (h.trans ((mul_le_mul_of_nonneg_right h4 (by positivity)).trans hδ))
  rw[hθ₁,hθ₂,hθ₃]
  ring
 have hδ0:0≤ δ:=le_trans (by positivity) hδ
 have key:=refine_point lagW_def g_def F_def hL ha (j:=j) hd0 hd1 hj1 hph
  (B:=B) (σ:=σ) (ρ:=ρ) (Λ:=(lam+L)/2^FT) (Λt:=(lam+8*L)/2^FT)
  (fun n hn=>by
   have b1:=mul_le_mul_of_nonneg_left (hin 0 (by linarith only[hj0]) (by linarith only[hjJ,hL0])) ha
   rw[add_zero] at b1
   have b2:=mul_le_mul_of_nonneg_right a2 (Nat.cast_nonneg L)
   have b3:=mul_le_mul_of_nonneg_right a3 (sq_nonneg (L:ℝ))
   linarith only[a1 n hn,b1,b2,b3,hB])
  hσ0
  (by
   have:=mul_le_mul_of_nonneg_right a3 (Nat.cast_nonneg L)
   have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith only[a2,this]:a+2* |θ₂| + 6* |θ₃| * L≤ a+2*c2+6*c3*L)
    (by positivity:(0:ℝ)≤2*L)) hBσ
   have h2:=mul_le_mul_of_nonneg_left a3 (by positivity:0≤12*(L:ℝ)^2)
   linarith only[h1,h2,hσ])
  hρ' hw (ξ:=ξ) (η:=η) (ρt:=fun k=>(tr k:ℤ)-2^(FT+1))
  (ιt:=fun k=>(ti k:ℤ)-2^(FT+1)) (S:=2^FP) (T:=2^FT) (κ:=3) (Ea:=Ea) (Eg:=Eg)
  (by positivity) (by positivity) (by norm_num) hEa hEg
  (fun k hk=>by
   have h:=hlane (j+L-k) (by omega)
   rwa[←Complex.ofReal_ofNat,←Complex.ofReal_pow] at h)
  (fun k hk=>by
   simp only[Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
   exact (htap k hk).1)
  (fun k hk=>by
   simp only[Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
   exact (htap k hk).2)
  (hnorm.trans (le_of_eq (by field_simp)))
 rw[sum_congr rfl fun k hk=>by
  have:=mem_range.mp hk
  rw[hx (j+L-k) (by omega),hy (j+L-k) (by omega),add_sub_cancel_right,add_sub_cancel_right],
  show (2:ℝ)^(FP+FT)=2^FT*2^FP by rw[pow_add,mul_comm]]
 refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
 have hAs:0≤ ∑ n∈ Icc 1 N,1/√(n:ℝ):=sum_nonneg fun n _=>by positivity
 have hg:0≤ g ((j:ℝ)+(q:ℝ)/RS):=by rw[g_def];exact (Real.exp_pos _).le
 have hρ0:0≤ ρ:=(Real.exp_pos _).le.trans hρ
 have hp:(0:ℝ)<2^FT:=by positivity
 have e1:lam/2^FT≤ Λ:=(div_le_iff₀ hp).mpr hlam
 have e2:(lam+8*L)/2^FT≤ Λ+9*L/2^FT:=by
  have:(8:ℝ)*L/2^FT≤9*L/2^FT:=div_le_div_of_nonneg_right (by linarith only[hL0]) hp.le
  rw[add_div];linarith only[e1,this]
 have e3:(lam+L)/2^FT+1≤ Λ+L/2^FT+1:=by rw[add_div];linarith only[e1]
 have f1:=mul_le_mul_of_nonneg_right e2 hEa
 have f2:=mul_le_mul_of_nonneg_right e2 hEg
 have f3:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 hδ0) hAs
 have f4:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
  rw[show (3:ℝ)*L*3/2^FT=9*L/2^FT by ring]
  linarith only[f2,f3] :
   (lam+8*L)/2^FT*Eg+(∑ n∈ Icc 1 N,1/√(n:ℝ))*(3*L*3/2^FT
     + ((B+ σ)/2)^(2*L)*((L.centralBinom:ℝ)/4^L)+ δ*((lam+L)/2^FT+1))
    ≤ (Λ+9*L/2^FT)*Eg+(∑ n∈ Icc 1 N,1/√(n:ℝ))*(9*L/2^FT
     + ((B+ σ)/2)^(2*L)*((L.centralBinom:ℝ)/4^L)+ δ*(Λ+L/2^FT+1))) hρ0) hg
 have f5:=mul_le_mul_of_nonneg_right hE1 hg
 linarith only[f1,f4,f5,hE0]
end
end BackRef
-- Back end, refinement: the lanes.
namespace BackRef
theorem prod_erase_dist {n i : ℕ} (hi : i < n) :
  ∏ j ∈ (range n).erase i, |(i : ℝ)-j| = ((i.factorial*(n-1-i).factorial : ℕ) : ℝ) := by
 obtain ⟨m, rfl⟩ : ∃ m, n = i+1+m := ⟨n-(i+1), by omega⟩
 induction m with
 | zero =>
  rw [add_zero, range_add_one, erase_insert (by simp)]
  have h : ∀ j ∈ range i, |(i : ℝ)-j| = ((i-1-j+1 : ℕ) : ℝ) := by
   intro j hj
   have := mem_range.mp hj
   rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast this.le)),
    show i-1-j+1 = i-j by omega, Nat.cast_sub this.le]
  rw [prod_congr rfl h, ← Nat.cast_prod, prod_range_reflect (fun j => j+1) i,
   prod_range_add_one_eq_factorial]
  simp
 | succ m ih =>
  rw [show i+1+(m+1) = (i+1+m)+1 by ring, range_add_one,
   erase_insert_of_ne (by omega), prod_insert (by simp), ih (by omega),
   abs_of_nonpos (by push_cast; linarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]),
   show i+1+m+1-1-i = (i+1+m-1-i)+1 by omega, Nat.factorial_succ]
  push_cast
  rw [show i+1+m-1-i = m by omega]
  ring
theorem fact_mid {L i : ℕ} (hL : 1 ≤ L) (hi : i < 2*L) :
  L.factorial*(L-1).factorial ≤ i.factorial*(2*L-1-i).factorial := by
 have h1 := Nat.choose_mul_factorial_mul_factorial (show i ≤ 2*L-1 by omega)
 have h2 := Nat.choose_mul_factorial_mul_factorial (show L-1 ≤ 2*L-1 by omega)
 have h3 : (2*L-1).choose i ≤ (2*L-1).choose (L-1) := by
  have := Nat.choose_le_middle i (2*L-1)
  rwa [show (2*L-1)/2 = L-1 by omega] at this
 rw [show 2*L-1-(L-1) = L by omega] at h2
 have h4 : 0 < (2*L-1).choose i := Nat.choose_pos (by omega)
 have h5 : (2*L-1).choose i*(L.factorial*(L-1).factorial)
   ≤ (2*L-1).choose i*(i.factorial*(2*L-1-i).factorial) := by
  calc
   (2*L-1).choose i*(L.factorial*(L-1).factorial)
    ≤ (2*L-1).choose (L-1)*(L.factorial*(L-1).factorial) := Nat.mul_le_mul_right _ h3
   _ = (2*L-1).choose i*(i.factorial*(2*L-1-i).factorial) := by
    rw [← mul_assoc, ← mul_assoc, h1, mul_right_comm, h2]
 exact Nat.le_of_mul_le_mul_left h5 h4
theorem half_prod_le' (m : ℕ) : ∏ k ∈ range m, ((k : ℝ)+3/2)^2
  ≤ (4/3-1/(3*((m : ℝ)+1)))*(((m+1).factorial*m.factorial : ℕ) : ℝ) := by
 induction m with
 | zero => norm_num
 | succ m ih =>
  rw [prod_range_succ, Nat.factorial_succ (m+1), Nat.factorial_succ m]
  rw [Nat.factorial_succ m] at ih
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hf : (0 : ℝ) < (((m+1)*m.factorial*m.factorial : ℕ) : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_right ih (sq_nonneg ((m : ℝ)+3/2))
  have h2 : (4/3-1/(3*((m : ℝ)+1)))*((m : ℝ)+3/2)^2
    ≤ (4/3-1/(3*(((m+1 : ℕ) : ℝ)+1)))*(((m : ℝ)+2)*((m : ℝ)+1)) := by
   push_cast
   rw [show (4 : ℝ)/3-1/(3*((m : ℝ)+1)) = (4*m+3)/(3*(m+1)) by field_simp; ring,
    show (4 : ℝ)/3-1/(3*((m : ℝ)+1+1)) = (4*m+7)/(3*(m+2)) by field_simp; ring,
    div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
   linarith only [hm, mul_nonneg hm hm, mul_nonneg (mul_nonneg hm hm) hm, mul_nonneg (mul_nonneg hm hm) (mul_nonneg hm hm)]
  have h3 := mul_le_mul_of_nonneg_right h2 hf.le
  refine h1.trans (le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq ?_)))
  push_cast; ring
theorem sgn_prod (m : ℕ) : ∀ n : ℕ, ∏ j ∈ range n, (if j < m then (-1 : ℝ) else 1) = (-1)^(min m n) := by
 intro n
 induction n with
 | zero => simp
 | succ n ih =>
  rw [prod_range_succ, ih]
  rcases Nat.lt_or_ge n m with h | h
  ·
   rw [if_pos h, Nat.min_eq_right h.le, Nat.min_eq_right (by omega), pow_succ]
  ·
   rw [if_neg (by omega), Nat.min_eq_left h, Nat.min_eq_left (by omega), mul_one]
-- One tap lane: the multiple `p·m` of a rounded magnitude by a table cosine, added to or taken from
-- `2^(FT+FC+1)` and cut by `2^FC`.
theorem tap_one {FT FC m p : ℕ} {lam P : ℝ} (hFT : 2 ≤ FT) (hFC : FT ≤ FC) (hl0 : 0 ≤ lam)
  (hl : lam ≤ 4/3) (hm : |(m : ℝ)-2^FT*lam| ≤ 1/2) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
  (hp : |(p : ℝ)-2^FC*P| ≤ 1) :
  p*m ≤ 2^(FT+FC+1) ∧
  (|(((2^(FT+FC+1)+p*m)/2^FC : ℕ) : ℝ)-2^(FT+1)-2^FT*(lam*P)| ≤ 3 ∧
   |(((2^(FT+FC+1)+p*m)/2^FC : ℕ) : ℝ)-2^(FT+1)| ≤ m*P+5/2) ∧
  |(((2^(FT+FC+1)-p*m)/2^FC : ℕ) : ℝ)-2^(FT+1)-2^FT*(lam * -P)| ≤ 3 ∧
   |(((2^(FT+FC+1)-p*m)/2^FC : ℕ) : ℝ)-2^(FT+1)| ≤ m*P+5/2 := by
 have hT : (4 : ℝ) ≤ 2^FT := by
  have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hFT
  norm_num at this; exact this
 have hTC : (2 : ℝ)^FT ≤ 2^FC := pow_le_pow_right₀ (by norm_num) hFC
 have hm' := abs_le.mp hm
 have hp' := abs_le.mp hp
 have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
 have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
 have hC : (0 : ℝ) < 2^FC := by positivity
 have hmb : (m : ℝ) ≤ 4/3*2^FT+1/2 := by
  linear_combination hm'.2+mul_le_mul_of_nonneg_left hl (pow_nonneg zero_le_two FT : (0 : ℝ) ≤ 2^FT)
 have hx : |(p : ℝ)*m-2^FC*(2^FT*(lam*P))| ≤ 2*2^FC := by
  have e : (p : ℝ)*m-2^FC*(2^FT*(lam*P))
    = ((p : ℝ)-2^FC*P)*m+2^FC*P*((m : ℝ)-2^FT*lam) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hm0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^FC*P)]
  have a1 : |(p : ℝ)-2^FC*P| * m ≤ 1*m := mul_le_mul_of_nonneg_right hp hm0
  have a2 : 2^FC*P * |(m : ℝ)-2^FT*lam| ≤ 2^FC*1*(1/2) :=
   mul_le_mul (mul_le_mul_of_nonneg_left hP1 hC.le) hm (abs_nonneg _) (by positivity)
  linear_combination a1+a2+hmb+(1/6 : ℝ)*hT+(3/2 : ℝ)*hTC
 have hx' := abs_le.mp hx
 have hlP : lam*P ≤ 4/3 := (mul_le_mul hl hP1 hP0 (by norm_num)).trans (mul_one _).le
 have hlP0 : 0 ≤ lam*P := mul_nonneg hl0 hP0
 have hc0 : ((2^(FT+FC+1) : ℕ) : ℝ) = 2*2^FC*2^FT := by push_cast; ring
 have hle : p*m ≤ 2^(FT+FC+1) := by
  have : (p : ℝ)*m ≤ ((2^(FT+FC+1) : ℕ) : ℝ) := by
   have a1 : (2 : ℝ)^FC*(2^FT*(lam*P)) ≤ 2^FC*(2^FT*(4/3)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlP (by positivity)) hC.le
   rw [hc0]
   linear_combination hx'.2+a1+(2/3 : ℝ)*mul_le_mul_of_nonneg_left hT hC.le+(2/3 : ℝ)*hC.le
  exact_mod_cast this
 have key : ∀ y : ℕ, |((y/2^FC : ℕ) : ℝ)-(y : ℝ)/2^FC| ≤ 1 := fun y => by
  have e : ((y/2^FC : ℕ) : ℝ) = ⌊(y : ℝ)/2^FC⌋₊ := by
   rw [← Nat.floor_div_eq_div (K := ℝ), Nat.cast_pow, Nat.cast_ofNat]
  rw [e, abs_le]
  exact ⟨by linear_combination (Nat.lt_floor_add_one ((y : ℝ)/2^FC)).le,
   by linear_combination Nat.floor_le (div_nonneg (Nat.cast_nonneg y) hC.le : (0 : ℝ) ≤ (y : ℝ)/2^FC)⟩
 have q1 : (p : ℝ)*m/2^FC ≤ 2^FT*(lam*P)+2 := by
  rw [div_le_iff₀ hC]; linear_combination hx'.2
 have q2 : 2^FT*(lam*P)-2 ≤ (p : ℝ)*m/2^FC := by
  rw [le_div_iff₀ hC]; linear_combination hx'.1
 have q3 : (p : ℝ)*m/2^FC ≤ m*P+3/2 := by
  have t1 := mul_le_mul_of_nonneg_right (show (p : ℝ) ≤ 2^FC*P+1 by linarith only [hp'.2]) hm0
  rw [div_le_iff₀ hC]; linear_combination t1+hmb+(1/6 : ℝ)*hT+(3/2 : ℝ)*hTC
 have q4 : (0 : ℝ) ≤ (p : ℝ)*m/2^FC := div_nonneg (mul_nonneg hp0 hm0) hC.le
 have k1 := abs_le.mp (key (2^(FT+FC+1)+p*m))
 have e1 : (((2^(FT+FC+1)+p*m : ℕ) : ℝ))/2^FC = 2^(FT+1)+(p : ℝ)*m/2^FC := by
  push_cast; field_simp; ring
 rw [e1] at k1
 have k2 := abs_le.mp (key (2^(FT+FC+1)-p*m))
 have e2 : (((2^(FT+FC+1)-p*m : ℕ) : ℝ))/2^FC = 2^(FT+1)-(p : ℝ)*m/2^FC := by
  rw [Nat.cast_sub hle]; push_cast; field_simp; ring
 rw [e2] at k2
 have hmP : (0 : ℝ) ≤ m*P := mul_nonneg hm0 hP0
 refine ⟨hle, ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
 ·
  linear_combination k1.1+q2
 ·
  linear_combination k1.2+q1
 ·
  linear_combination k1.1+q4+hmP
 ·
  linear_combination k1.2+q3
 ·
  linear_combination k2.1+q1
 ·
  linear_combination k2.2+q2
 ·
  linear_combination k2.1+q3
 ·
  linear_combination k2.2+q4+hmP
theorem fit {W FT L Bc : ℕ} (hW : 3 ≤ W) (hBc : 0 < Bc) (hfit : L*Bc*2^(FT+5) ≤ 2^(W-3)) :
  ∃ V E, E = 2^(W-3) ∧ 0 < E ∧ 4*(Bc*V) ≤ E ∧ V ≤ Bc*V ∧ 8*(L*Bc) ≤ Bc*V ∧
   2^(W-2) = 2*E ∧ 2^W = 8*E ∧ L*2^(FT+2) < 2^W-1 ∧
   ∀ t : ℕ → ℕ, (∀ q < 2*L, t q ≤ 2^(FT+2)) → ∑ q ∈ range (2*L), t q ≤ V := by
 have hE8 : 2^W = 8*2^(W-3) := by
  conv_lhs => rw [show W = W-3+3 by omega, pow_add]
  ring
 have hU : 4*(Bc*(L*2^(FT+3))) ≤ 2^(W-3) := le_trans (le_of_eq (by ring)) hfit
 have hVB : L*2^(FT+3) ≤ Bc*(L*2^(FT+3)) := Nat.le_mul_of_pos_left _ hBc
 have h8 : 8 ≤ 2^(FT+3) := (by norm_num : 8 = 2^3) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
 have hp : 0 < 2^(W-3) := by positivity
 refine ⟨L*2^(FT+3), _, rfl, hp, hU, hVB, ?_, ?_, hE8, ?_, fun t ht => ?_⟩
 ·
  calc
   8*(L*Bc) = Bc*(L*8) := by ring
   _ ≤ Bc*(L*2^(FT+3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h8)
 ·
  rw [show W-2 = W-3+1 by omega, pow_succ]; ring
 ·
  have : 2*(L*2^(FT+2)) = L*2^(FT+3) := by ring
  omega
 ·
  have := sum_le_sum (fun q hq => ht q (mem_range.mp hq))
  rw [sum_const, card_range, smul_eq_mul] at this
  exact this.trans (le_of_eq (by ring))
theorem comb_eq (n : ℕ) (tr ti u v : ℕ → ℕ) (T B : ℤ) :
  ∑ q ∈ range n, (((tr q : ℤ)-T)*((u q : ℤ)-B)-((ti q : ℤ)-T)*((v q : ℤ)-B))
   = ((∑ q ∈ range n, u q*tr q : ℕ) : ℤ)+T*((∑ q ∈ range n, v q : ℕ) : ℤ)
     + B*((∑ q ∈ range n, ti q : ℕ) : ℤ)
    - (((∑ q ∈ range n, v q*ti q : ℕ) : ℤ)+T*((∑ q ∈ range n, u q : ℕ) : ℤ)
     + B*((∑ q ∈ range n, tr q : ℕ) : ℤ)) := by
 push_cast
 simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
 exact sum_congr rfl (fun q _ => by ring)
theorem node_prod_le' {L : ℕ} (hL : 1 ≤ L) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
  ∏ q ∈ range (2*L), |d-((L : ℝ)-q)|
   ≤ 4/3*(d*(1-d))*((L.factorial*(L-1).factorial : ℕ) : ℝ) := by
 obtain ⟨M, rfl⟩ : ∃ M, L = M+1 := ⟨L-1, by omega⟩
 rw [two_mul, prod_range_add]
 have e1 : ∏ q ∈ range (M+1), |d-(((M+1 : ℕ) : ℝ)-q)| = ∏ k ∈ range (M+1), ((k : ℝ)+1-d) := by
  rw [← prod_range_reflect]
  refine prod_congr rfl (fun q hq => ?_)
  have hq' := mem_range.mp hq
  have hc : ((M+1-1-q : ℕ) : ℝ) = (M : ℝ)-q := by
   rw [Nat.add_sub_cancel, Nat.cast_sub (by omega)]
  rw [hc, abs_of_nonpos (by push_cast; linarith only [h1, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  push_cast; ring
 have e2 : ∏ q ∈ range (M+1), |d-(((M+1 : ℕ) : ℝ)-((M+1+q : ℕ) : ℝ))| = ∏ k ∈ range (M+1), (d+(k : ℝ)) := by
  refine prod_congr rfl (fun q _ => ?_)
  rw [show d-(((M+1 : ℕ) : ℝ)-((M+1+q : ℕ) : ℝ)) = d+q by push_cast; ring,
   abs_of_nonneg (by positivity)]
 rw [e1, e2, ← prod_mul_distrib, prod_range_succ', Nat.add_sub_cancel]
 have h2 : ∏ k ∈ range M, (((k+1 : ℕ) : ℝ)+1-d)*(d+((k+1 : ℕ) : ℝ))
   ≤ ∏ k ∈ range M, ((k : ℝ)+3/2)^2 := by
  refine prod_le_prod (fun k _ => mul_nonneg (by push_cast; linarith only [h1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
   (by positivity)) (fun k _ => ?_)
  push_cast
  linear_combination sq_nonneg (d-1/2)
 have h3 := half_prod_le' M
 have h4 : (4 : ℝ)/3-1/(3*((M : ℝ)+1)) ≤ 4/3 := by
  have : (0 : ℝ) ≤ 1/(3*((M : ℝ)+1)) := by positivity
  linarith only [this]
 have hf : (0 : ℝ) ≤ (((M+1).factorial*M.factorial : ℕ) : ℝ) := by positivity
 have hd : 0 ≤ d*(1-d) := mul_nonneg h0 (sub_nonneg.mpr h1)
 have h5 : ∏ k ∈ range M, (((k+1 : ℕ) : ℝ)+1-d)*(d+((k+1 : ℕ) : ℝ))
   ≤ 4/3*(((M+1).factorial*M.factorial : ℕ) : ℝ) :=
  h2.trans (h3.trans (mul_le_mul_of_nonneg_right h4 hf))
 have := mul_le_mul_of_nonneg_right h5 hd
 simp only [Nat.cast_zero, zero_add, add_zero]
 linarith only [this]
section
variable {lagW : ℕ → (ℕ → ℝ) → ℝ → ℕ → ℝ}
 (lagW_def : ∀ (n : ℕ) (v : ℕ → ℝ) (x : ℝ) (i : ℕ), lagW n v x i = ∏ j ∈ (range n).erase i, (x-v j)/(v i-v j))

include lagW_def in
theorem lag_abs {L : ℕ} (d : ℝ) {i : ℕ} (hi : i < 2*L) :
  |lagW (2*L) (fun q => (L : ℝ)-q) d i| * ((i.factorial*(2*L-1-i).factorial : ℕ) : ℝ)
   = ∏ j ∈ (range (2*L)).erase i, |d-((L : ℝ)-j)| := by
 rw [lagW_def, abs_prod, ← prod_erase_dist hi, ← prod_mul_distrib]
 refine prod_congr rfl (fun j hj => ?_)
 have hne : (i : ℝ)-j ≠ 0 := by
  have := (mem_erase.mp hj).1
  exact sub_ne_zero.mpr (by exact_mod_cast this.symm)
 rw [abs_div, show (L : ℝ)-i-((L : ℝ)-j) = -((i : ℝ)-j) by ring, abs_neg,
  div_mul_cancel₀ _ (abs_ne_zero.mpr hne)]
include lagW_def in
theorem lag_sign {L : ℕ} {d : ℝ} (h0 : 0 < d) (h1 : d < 1) {i : ℕ} (hi : i < 2*L) :
  lagW (2*L) (fun q => (L : ℝ)-q) d i
   = (-1)^(L+i+(if i < L then 1 else 0)) * |lagW (2*L) (fun q => (L : ℝ)-q) d i| := by
 have e : ∀ j ∈ (range (2*L)).erase i, (d-((L : ℝ)-j))/((L : ℝ)-i-((L : ℝ)-j))
   = ((if j < L then (-1 : ℝ) else 1)*(if j < i then (-1 : ℝ) else 1))
    * |(d-((L : ℝ)-j))/((L : ℝ)-i-((L : ℝ)-j))| := by
  intro j hj
  have hji := (mem_erase.mp hj).1
  rw [abs_div]
  have a1 : d-((L : ℝ)-j) = (if j < L then (-1 : ℝ) else 1) * |d-((L : ℝ)-j)| := by
   split_ifs with h
   ·
    have : (j : ℝ)+1 ≤ L := by exact_mod_cast h
    rw [abs_of_neg (by linarith only [this, h1])]; ring
   ·
    have : (L : ℝ) ≤ j := by exact_mod_cast not_lt.mp h
    rw [abs_of_pos (by linarith only [this, h0]), one_mul]
  have a2 : (L : ℝ)-i-((L : ℝ)-j) = (if j < i then (-1 : ℝ) else 1) * |(L : ℝ)-i-((L : ℝ)-j)| := by
   split_ifs with h
   ·
    have : (j : ℝ) < i := by exact_mod_cast h
    rw [abs_of_neg (by linarith only [this])]; ring
   ·
    have : (i : ℝ) < j := by exact_mod_cast lt_of_le_of_ne (not_lt.mp h) (Ne.symm hji)
    rw [abs_of_pos (by linarith only [this]), one_mul]
  have hinv : (if j < i then (-1 : ℝ) else 1)⁻¹ = if j < i then (-1 : ℝ) else 1 := by
   split_ifs <;> norm_num
  nth_rewrite 1 [a1, a2]
  rw [mul_div_mul_comm, div_eq_mul_inv (if j < L then (-1 : ℝ) else 1), hinv]
 have hs1 := prod_erase_mul (range (2*L)) (fun j => if j < L then (-1 : ℝ) else 1) (mem_range.mpr hi)
 have hs2 := prod_erase_mul (range (2*L)) (fun j => if j < i then (-1 : ℝ) else 1) (mem_range.mpr hi)
 rw [sgn_prod, Nat.min_eq_left (by omega)] at hs1 hs2
 rw [if_neg (lt_irrefl i), mul_one] at hs2
 conv_lhs => rw [lagW_def, prod_congr rfl e, prod_mul_distrib, prod_mul_distrib, hs2, ← abs_prod, ← lagW_def]
 congr 1
 rw [pow_add, pow_add, ← hs1]
 split_ifs <;> ring
include lagW_def in
theorem lag_le {L : ℕ} (hL : 1 ≤ L) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) {i : ℕ} (hi : i < 2*L) :
  |lagW (2*L) (fun q => (L : ℝ)-q) d i| ≤ 4/3 := by
 have hD : (0 : ℝ) < ((i.factorial*(2*L-1-i).factorial : ℕ) : ℝ) := by positivity
 have hmid : ((L.factorial*(L-1).factorial : ℕ) : ℝ) ≤ ((i.factorial*(2*L-1-i).factorial : ℕ) : ℝ) := by
  exact_mod_cast fact_mid hL hi
 have ha := lag_abs lagW_def (L := L) d hi
 have hp := node_prod_le' hL h0 h1
 rw [← prod_erase_mul _ _ (mem_range.mpr hi), ← ha] at hp
 have hk : d*(1-d) ≤ |d-((L : ℝ)-i)| := by
  rcases Nat.lt_or_ge i L with h | h
  ·
   have : (i : ℝ)+1 ≤ L := by exact_mod_cast h
   rw [abs_of_nonpos (by linarith only [this, h1])]
   linarith only [this, mul_le_of_le_one_left (sub_nonneg.mpr h1) h1]
  ·
   have : (L : ℝ) ≤ i := by exact_mod_cast h
   rw [abs_of_nonneg (by linarith only [this, h0])]
   linarith only [this, mul_le_of_le_one_right h0 (sub_le_self 1 h0)]
 have hd : 0 ≤ d*(1-d) := mul_nonneg h0 (sub_nonneg.mpr h1)
 rcases hd.eq_or_lt with hz | hpos
 ·
  have key : ∀ m < 2*L, |lagW (2*L) (fun q => (L : ℝ)-q) ((L : ℝ)-m) i| ≤ 1 := by
   intro m hm
   rw [lagW_def]
   by_cases h : m = i
   ·
    subst h
    rw [prod_congr rfl (fun j hj => div_self (sub_ne_zero.mpr (fun e => (mem_erase.mp hj).1
     (by exact_mod_cast (sub_right_injective e).symm))))]
    simp
   ·
    rw [prod_eq_zero (mem_erase.mpr ⟨h, mem_range.mpr hm⟩) (by simp)]; simp
  rcases mul_eq_zero.mp hz.symm with h | h
  ·
   have := key L (by omega)
   rw [sub_self, ← h] at this; linarith only [this]
  ·
   have := key (L-1) (by omega)
   rw [Nat.cast_sub hL, show (L : ℝ)-((L : ℝ)-((1 : ℕ) : ℝ)) = d by push_cast; linarith only [h]] at this
   linarith only [this]
 ·
  by_contra hc
  push Not at hc
  have hk0 : 0 < |d-((L : ℝ)-i)| := lt_of_lt_of_le hpos hk
  have e1 : 4/3*(d*(1-d))*((L.factorial*(L-1).factorial : ℕ) : ℝ)
    ≤ 4/3 * |d-((L : ℝ)-i)| * ((i.factorial*(2*L-1-i).factorial : ℕ) : ℝ) := by
   have := mul_le_mul hk hmid (by positivity) hk0.le
   linarith only [this]
  have e2 := mul_lt_mul_of_pos_right hc (mul_pos hD hk0)
  linarith only [e1, e2, hp]
include lagW_def in
theorem lag_num {L RS r : ℕ} (hRS : 0 < RS) {adk : ℕ → ℕ}
  (hadk : ∀ q < 2*L, (adk q : ℝ) = |(r : ℝ)-((L : ℝ)-q)*RS|) {i : ℕ} (hi : i < 2*L) :
  |lagW (2*L) (fun q => (L : ℝ)-q) ((r : ℝ)/RS) i|
    * ((adk i*(RS^(2*L-1)*((2*L-1-i).factorial*i.factorial)) : ℕ) : ℝ)
   = ((∏ q ∈ range (2*L), adk q : ℕ) : ℝ) := by
 have hR : (0 : ℝ) < RS := by exact_mod_cast hRS
 have h := lag_abs lagW_def (L := L) ((r : ℝ)/RS) hi
 have e : ∀ j ∈ (range (2*L)).erase i, |(r : ℝ)/RS-((L : ℝ)-j)| = (adk j : ℝ)/RS := by
  intro j hj
  rw [hadk j (mem_range.mp (mem_erase.mp hj).2), eq_div_iff hR.ne', ← abs_of_pos hR, ← abs_mul,
   abs_of_pos hR]
  congr 1; field_simp
 rw [prod_congr rfl e, prod_div_distrib, prod_const, card_erase_of_mem (mem_range.mpr hi), card_range] at h
 push_cast
 push_cast at h
 rw [← prod_erase_mul (range (2*L)) (fun q => (adk q : ℝ)) (mem_range.mpr hi)]
 have hp : (0 : ℝ) < (RS : ℝ)^(2*L-1) := by positivity
 rw [eq_div_iff hp.ne'] at h
 linear_combination (adk i : ℝ)*h
include lagW_def in
theorem wt_rot {L : ℕ} {d : ℝ} (h0 : 0 < d) (h1 : d < 1) {i : ℕ} (hi : i < 2*L) :
  (lagW (2*L) (fun q => (L : ℝ)-q) d i : ℂ)
    * Complex.exp (((Real.pi/2*(d-((L : ℝ)-i)) : ℝ) : ℂ)*Complex.I)
   = ((|lagW (2*L) (fun q => (L : ℝ)-q) d i| : ℝ) : ℂ)
    * ((Real.cos (Real.pi*d/2) : ℂ)+(Real.sin (Real.pi*d/2) : ℂ)*Complex.I)
    * Complex.I^((L+3*i+(if i < L then 2 else 0))%4) := by
 have hI : Complex.exp (((Real.pi/2 : ℝ) : ℂ)*Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I]; push_cast
  rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
 have hE : Complex.exp (((Real.pi/2*(d-((L : ℝ)-i)) : ℝ) : ℂ)*Complex.I)*Complex.I^L
   = ((Real.cos (Real.pi*d/2) : ℂ)+(Real.sin (Real.pi*d/2) : ℂ)*Complex.I)*Complex.I^i := by
  have hX : (Real.cos (Real.pi*d/2) : ℂ)+(Real.sin (Real.pi*d/2) : ℂ)*Complex.I
    = Complex.exp (((Real.pi*d/2 : ℝ) : ℂ)*Complex.I) := by
   rw [Complex.exp_mul_I]; push_cast; rfl
  have hp : ∀ n : ℕ, Complex.I^n = Complex.exp ((n : ℂ)*(((Real.pi/2 : ℝ) : ℂ)*Complex.I)) :=
   fun n => by rw [Complex.exp_nat_mul, hI]
  rw [hX, hp L, hp i, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring
 have h4 : Complex.I^L*Complex.I^(3*L) = 1 := by
  rw [← pow_add, show L+3*L = 4*L by ring, pow_mul, Complex.I_pow_four, one_pow]
 have key : Complex.exp (((Real.pi/2*(d-((L : ℝ)-i)) : ℝ) : ℂ)*Complex.I)
   = ((Real.cos (Real.pi*d/2) : ℂ)+(Real.sin (Real.pi*d/2) : ℂ)*Complex.I)
    * Complex.I^(i+3*L) := by
  rw [pow_add, ← mul_assoc, ← hE, mul_assoc, h4, mul_one]
 rw [key]
 nth_rewrite 1 [lag_sign lagW_def h0 h1 hi]
 have hs : ((-1 : ℝ) : ℂ) = Complex.I^2 := by rw [Complex.I_sq]; push_cast; rfl
 rw [Complex.ofReal_mul, Complex.ofReal_pow, hs, ← pow_mul]
 have e : Complex.I^(2*(L+i+if i < L then 1 else 0))*Complex.I^(i+3*L)
   = Complex.I^((L+3*i+(if i < L then 2 else 0))%4) := by
  rw [← pow_add, Complex.I_pow_eq_pow_mod]
  congr 1
  split_ifs <;> omega
 rw [← e]; ring
end
section
variable {a : ℝ}

theorem round_div (a : ℕ) {b : ℕ} (hb : 0 < b) :
  |(((a+b)/(2*b) : ℕ) : ℝ)-(a : ℝ)/(2*b)| ≤ 1/2 := by
 have hb' : (0 : ℝ) < b := by exact_mod_cast hb
 have e : (((a+b)/(2*b) : ℕ) : ℝ) = ⌊(a : ℝ)/(2*b)+1/2⌋₊ := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]; congr 2; push_cast; field_simp
 rw [e, abs_le]
 exact ⟨by linear_combination (Nat.lt_floor_add_one ((a : ℝ)/(2*b)+1/2)).le,
  by linear_combination Nat.floor_le (show (0 : ℝ) ≤ (a : ℝ)/(2*b)+1/2 by positivity)⟩
theorem rec_prod (a : ℕ) (f : ℕ → ℕ) : ∀ k : ℕ,
  (Nat.rec a (fun i ih => Nat.mul ih (f i)) k : ℕ) = a * ∏ i ∈ range k, f i := by
 intro k
 induction k with
 | zero => simp
 | succ k ih => rw [prod_range_succ, ← mul_assoc, ← ih]; rfl
end
section
variable {bb_adk : Nat → Nat → Nat → Nat → Nat}
 (bb_adk_def : ∀ (L RS r i : Nat), bb_adk L RS r i = Bool.rec (motive := fun _ => Nat) (Nat.add r (Nat.mul (Nat.sub i L) RS)) (Nat.sub (Nat.mul (Nat.sub L i) RS) r) (Nat.ble (Nat.succ i) L))

include bb_adk_def in
theorem adk_cast {L RS r : ℕ} (hr0 : 0 < r) (hr : r < RS) (i : ℕ) :
  (bb_adk L RS r i : ℝ) = |(r : ℝ)-((L : ℝ)-i)*RS| ∧ 0 < bb_adk L RS r i := by
 rw [bb_adk_def]
 rcases Nat.lt_or_ge i L with h | h
 ·
  rw [Nat.ble_eq_true_of_le h]
  have h1 : RS ≤ (L-i)*RS := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨?_, show 0 < (L-i)*RS-r by omega⟩
  show (((L-i)*RS-r : ℕ) : ℝ) = _
  have h2 : (r : ℝ) ≤ ((L : ℝ)-i)*RS := by
   have : (r : ℝ) ≤ (((L-i)*RS : ℕ) : ℝ) := by exact_mod_cast hr.le.trans h1
   rwa [Nat.cast_mul, Nat.cast_sub h.le] at this
  rw [Nat.cast_sub (hr.le.trans h1), Nat.cast_mul, Nat.cast_sub h.le, abs_of_nonpos (sub_nonpos.mpr h2)]; ring
 ·
  rw [show Nat.ble (Nat.succ i) L = false by rw [← Bool.not_eq_true, Nat.ble_eq]; omega]
  refine ⟨?_, show 0 < r+(i-L)*RS by omega⟩
  show ((r+(i-L)*RS : ℕ) : ℝ) = _
  have h2 : (0 : ℝ) ≤ ((i : ℝ)-L)*RS := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (Nat.cast_nonneg _)
  rw [abs_of_nonneg (by linarith only [h2, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)])]
  push_cast [Nat.cast_sub h]; ring
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {bb_adk : Nat → Nat → Nat → Nat → Nat}
 {bb_mag1 : Nat → Nat → Nat}
 {bb_magsLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_magsLoop_def : ∀ (W L RS r num : Nat), bb_magsLoop W L RS r num = Nat.rec (fun _ acc => acc) (fun i ih RD acc => ih (Nat.div (Nat.mul RD (Nat.sub (Nat.mul 2 L) i)) i) (Nat.add (Nat.shiftLeft acc W) (bb_mag1 num (Nat.mul (bb_adk L RS r i) RD)))))

include pack_def bb_magsLoop_def in
theorem magsLoop_pack (W L RS r num : ℕ) : ∀ m : ℕ, m+1 ≤ 2*L → ∀ acc : ℕ,
  bb_magsLoop W L RS r num (m+1) (RS^(2*L-1)*((2*L-1-m).factorial*m.factorial)) acc
   = acc*2^(W*(m+1))+pack W (m+1) (fun i =>
     bb_mag1 num (bb_adk L RS r i*(RS^(2*L-1)*((2*L-1-i).factorial*i.factorial)))) := by
 have step : ∀ m RD acc, bb_magsLoop W L RS r num (m+1) RD acc
   = bb_magsLoop W L RS r num m (RD*(2*L-m)/m)
     (acc*2^W+bb_mag1 num (bb_adk L RS r m*RD)) := by
  intro m RD acc
  rw [← Nat.shiftLeft_eq, bb_magsLoop_def]; rfl
 have zero : ∀ RD acc, bb_magsLoop W L RS r num 0 RD acc = acc := by
  intro RD acc
  exact congrFun (congrFun (congrFun (bb_magsLoop_def W L RS r num) 0) RD) acc
 intro m
 induction m with
 | zero =>
  intro _ acc
  rw [step, zero, pack_succ pack_def, pack_zero pack_def]; simp
 | succ m ih =>
  intro hm acc
  have e : RS^(2*L-1)*((2*L-1-(m+1)).factorial*(m+1).factorial)*(2*L-(m+1))/(m+1)
    = RS^(2*L-1)*((2*L-1-m).factorial*m.factorial) := by
   apply Nat.div_eq_of_eq_mul_right (show 0 < m+1 by omega)
   have : (2*L-1-m).factorial = (2*L-(m+1))*(2*L-1-(m+1)).factorial := by
    rw [show 2*L-1-m = (2*L-1-(m+1))+1 by omega, Nat.factorial_succ]
    congr 1; omega
   rw [this, Nat.factorial_succ]; ring
  rw [step, e, ih (by omega), pack_succ pack_def W (m+1)]
  ring
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {bb_lsum : Nat → Nat → Nat}
 (bb_lsum_def : ∀ (W T : Nat), bb_lsum W T = Nat.mod T (Nat.sub (Nat.shiftLeft 1 W) 1))

include pack_def bb_lsum_def in
theorem lsum_pack {W n : ℕ} {t : ℕ → ℕ} (h : ∑ q ∈ range n, t q < 2^W-1) :
  bb_lsum W (pack W n t) = ∑ q ∈ range n, t q := by
 rw [bb_lsum_def]
 show _%(Nat.shiftLeft 1 W-1) = _
 rw [fn_shl, one_mul, pack_mod pack_def, Nat.mod_eq_of_lt h]
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lagW : ℕ → (ℕ → ℝ) → ℝ → ℕ → ℝ}
 (lagW_def : ∀ (n : ℕ) (v : ℕ → ℝ) (x : ℝ) (i : ℕ), lagW n v x i = ∏ j ∈ (range n).erase i, (x-v j)/(v i-v j))
 {bb_lsum : Nat → Nat → Nat}
 (bb_lsum_def : ∀ (W T : Nat), bb_lsum W T = Nat.mod T (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_rd0 : Nat → Nat → Nat}
 (bb_rd0_def : ∀ (L RS : Nat), bb_rd0 L RS = Nat.rec (Nat.pow RS (Nat.sub (Nat.mul 2 L) 1)) (fun i ih => Nat.mul ih (Nat.succ i)) (Nat.sub (Nat.mul 2 L) 1))
 {bb_adk : Nat → Nat → Nat → Nat → Nat}
 (bb_adk_def : ∀ (L RS r i : Nat), bb_adk L RS r i = Bool.rec (motive := fun _ => Nat) (Nat.add r (Nat.mul (Nat.sub i L) RS)) (Nat.sub (Nat.mul (Nat.sub L i) RS) r) (Nat.ble (Nat.succ i) L))
 {bb_prd : Nat → Nat → Nat → Nat}
 (bb_prd_def : ∀ (L RS r : Nat), bb_prd L RS r = Nat.rec 1 (fun i ih => Nat.mul ih (bb_adk L RS r i)) (Nat.mul 2 L))
 {bb_mag1 : Nat → Nat → Nat}
 (bb_mag1_def : ∀ (num den : Nat), bb_mag1 num den = Nat.div (Nat.add num den) (Nat.mul 2 den))
 {bb_magsLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_magsLoop_def : ∀ (W L RS r num : Nat), bb_magsLoop W L RS r num = Nat.rec (fun _ acc => acc) (fun i ih RD acc => ih (Nat.div (Nat.mul RD (Nat.sub (Nat.mul 2 L) i)) i) (Nat.add (Nat.shiftLeft acc W) (bb_mag1 num (Nat.mul (bb_adk L RS r i) RD)))))
 {bb_mags : Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_mags_def : ∀ (W FT L RS r : Nat), bb_mags W FT L RS r = bb_magsLoop W L RS r (Nat.shiftLeft (bb_prd L RS r) (Nat.succ FT)) (Nat.mul 2 L) (bb_rd0 L RS) 0)

include pack_def lagW_def bb_lsum_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def in
theorem mags_lsum {W FT L RS r : ℕ} (hL : 1 ≤ L) (hr0 : 0 < r) (hr : r < RS)
  (hW : L*2^(FT+2) < 2^W-1) :
  ∃ mg : ℕ → ℕ, bb_mags W FT L RS r = pack W (2*L) mg ∧
   (∀ i < 2*L, |(mg i : ℝ)-2^FT*abs (lagW (2*L) (fun q => (L : ℝ)-q) ((r : ℝ)/RS) i)|
    ≤ 1/2 ∧ mg i ≤ 2^(FT+1)) ∧
   bb_lsum W (bb_mags W FT L RS r) = ∑ i ∈ range (2*L), mg i ∧
   ∑ q ∈ range (2*L), |lagW (2*L) (fun q => (L : ℝ)-q) ((r : ℝ)/RS) q|
    ≤ ((bb_lsum W (bb_mags W FT L RS r) : ℝ)+L)/2^FT := by
 have hRS : (0 : ℝ) < RS := by exact_mod_cast (show 0 < RS by omega)
 have hT : (0 : ℝ) < 2^FT := by positivity
 have h1T : (1 : ℝ) ≤ 2^FT := one_le_pow₀ (by norm_num)
 obtain ⟨nm, hnm⟩ : ∃ nm, nm = Nat.shiftLeft (bb_prd L RS r) (Nat.succ FT) := ⟨_, rfl⟩
 obtain ⟨dn, hdn⟩ : ∃ dn : ℕ → ℕ, ∀ i, dn i
   = bb_adk L RS r i*(RS^(2*L-1)*((2*L-1-i).factorial*i.factorial)) := ⟨_, fun _ => rfl⟩
 have e : bb_mags W FT L RS r = pack W (2*L) (fun i => bb_mag1 nm (dn i)) := by
  have h0 : bb_rd0 L RS = RS^(2*L-1)*((2*L-1-(2*L-1)).factorial*(2*L-1).factorial) := by
   rw [bb_rd0_def]
   show (Nat.rec (RS^(2*L-1)) (fun i ih => Nat.mul ih ((fun i => i+1) i)) (2*L-1) : ℕ) = _
   rw [rec_prod, prod_range_add_one_eq_factorial]; simp
  have := magsLoop_pack pack_def bb_magsLoop_def W L RS r nm (2*L-1) (by omega) 0
  rw [show 2*L-1+1 = 2*L by omega, zero_mul, zero_add] at this
  rw [bb_mags_def, ← hnm]
  show bb_magsLoop W L RS r nm (2*L) (bb_rd0 L RS) 0 = _
  rw [h0, this]
  exact pack_congr pack_def (fun i _ => by rw [hdn])
 have hmg : ∀ i < 2*L, |((bb_mag1 nm (dn i) : ℕ) : ℝ)
   - 2^FT*abs (lagW (2*L) (fun q => (L : ℝ)-q) ((r : ℝ)/RS) i)| ≤ 1/2 := fun i hi => by
  have hp : bb_prd L RS r = ∏ q ∈ range (2*L), bb_adk L RS r q := by
   rw [bb_prd_def]
   show (Nat.rec 1 (fun i ih => Nat.mul ih (bb_adk L RS r i)) (2*L) : ℕ) = _
   rw [rec_prod, one_mul]
  have hn := lag_num lagW_def (L := L) (r := r) (by omega : 0 < RS)
   (fun q _ => (adk_cast bb_adk_def hr0 hr q).1) hi
  have hden : 0 < dn i := hdn i ▸
   Nat.mul_pos (adk_cast bb_adk_def hr0 hr i).2 (Nat.mul_pos (Nat.pow_pos (by omega)) (by positivity))
  have hden' : (0 : ℝ) < dn i := by exact_mod_cast hden
  rw [← hp, ← hdn] at hn
  rw [bb_mag1_def, show (2 : ℝ)^FT * |lagW (2*L) (fun q => (L : ℝ)-q) ((r : ℝ)/RS) i|
    = (nm : ℝ)/(2*(dn i : ℝ)) by
   rw [hnm, fn_shl, Nat.cast_mul, ← hn, eq_div_iff (by positivity), Nat.succ_eq_add_one]
   push_cast; ring]
  exact round_div nm hden
 have hb : ∀ i < 2*L, bb_mag1 nm (dn i) ≤ 2^(FT+1) := fun i hi => by
  have h1 := (abs_le.mp (hmg i hi)).2
  have h2 := lag_le lagW_def hL (d := (r : ℝ)/RS) (by positivity)
   ((div_le_one hRS).mpr (by exact_mod_cast hr.le)) hi
  have : (bb_mag1 nm (dn i) : ℝ) ≤ ((2^(FT+1) : ℕ) : ℝ) := by
   push_cast; rw [pow_succ]; linarith only [h1, mul_le_mul_of_nonneg_left h2 hT.le, h1T]
  exact_mod_cast this
 have els := lsum_pack pack_def bb_lsum_def (W := W) (lt_of_le_of_lt (by
  have := sum_le_sum (fun i hi => hb i (mem_range.mp hi))
  rw [sum_const, card_range, smul_eq_mul] at this
  exact this.trans (le_of_eq (by ring))) hW)
 rw [← e] at els
 refine ⟨_, e, fun i hi => ⟨hmg i hi, hb i hi⟩, els, ?_⟩
 rw [le_div_iff₀ hT, sum_mul, els]
 have h4 := sum_le_sum (fun i (hi : i ∈ range (2*L)) =>
  show |lagW (2*L) (fun q => (L : ℝ)-q) ((r : ℝ)/RS) i| * 2^FT ≤ (bb_mag1 nm (dn i) : ℝ)+1/2 by
   linarith only [(abs_le.mp (hmg i (mem_range.mp hi))).1])
 rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h4
 push_cast at h4 ⊢
 linarith only [h4]
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bb_per4 : Nat → Nat → Nat → Nat}
 (bb_per4_def : ∀ (W L a : Nat), bb_per4 W L a = Nat.mod (Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 W) 1) (Nat.mul a W)) (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 4 W) (Nat.succ L))) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 W)) 1))) (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 L) W)))
 {bb_cls4 : Nat → Nat → Nat → Bool → Nat}
 (bb_cls4_def : ∀ (W L q : Nat) (hi : Bool), bb_cls4 W L q hi = Bool.rec (motive := fun _ => Nat) (Nat.land (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul L W)) 1)) (Nat.shiftLeft (Nat.shiftRight (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.mul L W)) (Nat.mul L W)) hi)
 {a : ℝ}

include pack_def ones_def bb_per4_def bb_cls4_def in
theorem mask_pack {W L q q' : ℕ} (hW : 0 < W) (hq : q < 4) (hq' : q' = (q+2)%4) {mg : ℕ → ℕ}
  (hmg : ∀ i < 2*L, mg i < 2^W) :
  Nat.land (pack W (2*L) mg) (Nat.add (bb_cls4 W L q true) (bb_cls4 W L q' false))
   = pack W (2*L) (fun i => if (L+3*i+(if i < L then 2 else 0))%4 = q then mg i else 0) := by
 subst hq'
 show pack W (2*L) mg&&&(bb_cls4 W L q true+bb_cls4 W L ((q+2)%4) false) = _
 have hM : 2^W-1 < 2^W := Nat.sub_lt (by positivity) one_pos
 have per : ∀ a < 4, bb_per4 W L a = pack W (2*L) (fun i => if i%4 = a then 2^W-1 else 0) := by
  intro a ha
  rw [bb_per4_def]
  show ((Nat.shiftLeft (Nat.shiftLeft 1 W-1) (a*W))*((Nat.shiftLeft 1 (4*W*(L+1))-1)
   / (Nat.shiftLeft 1 (4*W)-1)))%(Nat.shiftLeft 1 (2*L*W)) = _
  simp only [fn_shl, one_mul]
  rw [← ones_eq pack_def ones_def (by omega) (L+1), const_mul_ones pack_def ones_def]
  have h2 : pack (4*W) (L+1) (fun _ => (2^W-1)*2^(a*W))
    = pack W (4*(L+1)) (fun i => if i%4 = a then 2^W-1 else 0) := by
   rw [mul_comm 4 W, ← pack_regroup pack_def W 4 (L+1)]
   refine pack_congr pack_def (fun j _ => ?_)
   rw [pack_congr pack_def (y := fun k => if k = a then 2^W-1 else 0)
    (fun k hk => by rw [show (4*j+k)%4 = k by omega]), pack_def,
    sum_eq_single_of_mem a (mem_range.mpr ha) (fun b _ hb => by simp [hb]), if_pos rfl, mul_comm a W]
  rw [h2, show 4*(L+1) = 2*L+(2*L+4) by ring, show 2*L*W = W*(2*L) by ring,
   pack_mod_lanes pack_def (2*L+4) (fun j _ => by split_ifs <;> omega)]
 have hx : ∀ a, ∀ j < L, (if j%4 = a then 2^W-1 else 0) < 2^W := fun a j _ => by split_ifs <;> omega
 have ct : ∀ a < 4, bb_cls4 W L a true
   = pack W (2*L) (fun i => if i < L then 0 else if (L+(i-L))%4 = (L+4-a)%4 then 2^W-1 else 0) := by
  intro a _
  rw [bb_cls4_def]
  show Nat.shiftLeft (Nat.shiftRight (bb_per4 W L ((L+4-a)%4)) (L*W)) (L*W) = _
  rw [per _ (Nat.mod_lt _ (by norm_num)), fn_shl', fn_shr, mul_comm L W, two_mul, pack_shiftRight_lanes pack_def L (hx _), pack_shiftLeft pack_def]
 have cf : ∀ a < 4, bb_cls4 W L a false
   = pack W (2*L) (fun i => if i < L then (if i%4 = (L+4-a)%4 then 2^W-1 else 0) else 0) := by
  intro a _
  rw [bb_cls4_def]
  show Nat.land (bb_per4 W L ((L+4-a)%4)) (Nat.shiftLeft 1 (L*W)-1) = _
  rw [per _ (Nat.mod_lt _ (by norm_num)), fn_shl, one_mul, fn_land, Nat.and_two_pow_sub_one_eq_mod, mul_comm L W]
  conv_lhs => rw [two_mul, pack_mod_lanes pack_def L (hx _)]
  exact pack_extend pack_def (by omega) _
 have hand : ∀ x : ℕ, x < 2^W → x&&&(2^W-1) = x := fun x h => by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
 rw [ct q hq, cf _ (Nat.mod_lt _ (by norm_num)), pack_add pack_def, pack_land pack_def hmg
  (fun j _ => by split_ifs <;> omega)]
 refine pack_congr pack_def (fun i hi => ?_)
 by_cases h : i < L
 ·
  simp only [h, if_true, zero_add]
  by_cases h2 : i%4 = (L+4-(q+2)%4)%4
  ·
   rw [if_pos h2, if_pos (by omega), hand _ (hmg i hi)]
  ·
   rw [if_neg h2, if_neg (by omega), Nat.and_zero]
 ·
  simp only [h, if_false, add_zero]
  by_cases h2 : (L+(i-L))%4 = (L+4-q)%4
  ·
   rw [if_pos h2, if_pos (by omega), hand _ (hmg i hi)]
  ·
   rw [if_neg h2, if_neg (by omega), Nat.and_zero]
end
section
variable {c : ℝ}

theorem tap_lane {FT FC m c s k vR vI : ℕ} {lam C S : ℝ} (hFT : 2 ≤ FT) (hFC : FT ≤ FC) (hl0 : 0 ≤ lam)
  (hl : lam ≤ 4/3) (hm : |(m : ℝ)-2^FT*lam| ≤ 1/2) (hC0 : 0 ≤ C) (hS0 : 0 ≤ S)
  (hCS : C^2+S^2 = 1) (hc : |(c : ℝ)-2^FC*C| ≤ 1) (hs : |(s : ℝ)-2^FC*S| ≤ 1)
  (hk : k < 4)
  (hvR : vR = 2^(FT+FC+1)+c*(if k = 0 then m else 0)+s*(if k = 3 then m else 0)
   - (c*(if k = 2 then m else 0)+s*(if k = 1 then m else 0)))
  (hvI : vI = 2^(FT+FC+1)+s*(if k = 0 then m else 0)+c*(if k = 1 then m else 0)
   - (s*(if k = 2 then m else 0)+c*(if k = 3 then m else 0))) :
  (c*m ≤ 2^(FT+FC+1) ∧ s*m ≤ 2^(FT+FC+1)) ∧
  ((c*(if k = 2 then m else 0)+s*(if k = 1 then m else 0)
    ≤ 2^(FT+FC+1)+c*(if k = 0 then m else 0)+s*(if k = 3 then m else 0) ∧
   s*(if k = 2 then m else 0)+c*(if k = 3 then m else 0)
    ≤ 2^(FT+FC+1)+s*(if k = 0 then m else 0)+c*(if k = 1 then m else 0)) ∧
   vR/2^FC ≤ 2^(FT+2) ∧ vI/2^FC ≤ 2^(FT+2)) ∧
  |((vR/2^FC : ℕ) : ℝ)-2^(FT+1)
    - 2^FT*((lam : ℂ)*((C : ℂ)+S*Complex.I)*Complex.I^k).re| ≤ 3 ∧
  |((vI/2^FC : ℕ) : ℝ)-2^(FT+1)
    - 2^FT*((lam : ℂ)*((C : ℂ)+S*Complex.I)*Complex.I^k).im| ≤ 3 ∧
  ‖((((vR/2^FC : ℕ) : ℤ)-2^(FT+1) : ℤ) : ℂ)
    + ((((vI/2^FC : ℕ) : ℤ)-2^(FT+1) : ℤ) : ℂ)*Complex.I‖ ≤ (m : ℝ)+4 := by
 have hC1 : C ≤ 1 := (pow_le_pow_iff_left₀ hC0 zero_le_one two_ne_zero).mp (by linear_combination hCS+sq_nonneg S)
 have hS1 : S ≤ 1 := (pow_le_pow_iff_left₀ hS0 zero_le_one two_ne_zero).mp (by linear_combination hCS+sq_nonneg C)
 obtain ⟨hcK, ⟨c1, c2⟩, c3, c4⟩ := tap_one (m := m) hFT hFC hl0 hl hm hC0 hC1 hc
 obtain ⟨hsK, ⟨s1, s2⟩, s3, s4⟩ := tap_one (m := m) hFT hFC hl0 hl hm hS0 hS1 hs
 have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
 have reim : ∀ x y : ℝ, ((x : ℂ)+(y : ℂ)*Complex.I).re = x ∧ ((x : ℂ)+(y : ℂ)*Complex.I).im = y :=
  fun x y => by constructor <;> simp
 have nrm : ∀ (a b : ℕ) (P Q : ℝ), 0 ≤ P → 0 ≤ Q → P^2+Q^2 = 1 →
   |(a : ℝ)-2^(FT+1)| ≤ m*P+5/2 → |(b : ℝ)-2^(FT+1)| ≤ m*Q+5/2 →
   ‖(((a : ℤ)-2^(FT+1) : ℤ) : ℂ)+(((b : ℤ)-2^(FT+1) : ℤ) : ℂ)*Complex.I‖ ≤ (m : ℝ)+4 := by
  intro a b P Q hP hQ hPQ ha hb
  have e : ∀ n : ℕ, (((n : ℤ)-2^(FT+1) : ℤ) : ℂ) = (((n : ℝ)-2^(FT+1) : ℝ) : ℂ) := fun n => by
   push_cast; rfl
  rw [e, e, Complex.norm_add_mul_I, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have h1 : ((a : ℝ)-2^(FT+1))^2 ≤ (m*P+5/2)^2 := sq_le_sq' ha'.1 ha'.2
  have h2 : ((b : ℝ)-2^(FT+1))^2 ≤ (m*Q+5/2)^2 := sq_le_sq' hb'.1 hb'.2
  have h3 : P+Q ≤ 3/2 := (pow_le_pow_iff_left₀ (add_nonneg hP hQ) (by norm_num) two_ne_zero).mp
   (by linear_combination 2*hPQ+sq_nonneg (P-Q))
  linear_combination h1+h2+(m : ℝ)^2*hPQ+5*mul_le_mul_of_nonneg_left h3 hm0+(1/2 : ℝ)*hm0
 have R0 : (lam : ℂ)*((C : ℂ)+S*Complex.I)*Complex.I^0
   = ((lam*C : ℝ) : ℂ)+((lam*S : ℝ) : ℂ)*Complex.I := by push_cast; ring
 have R1 : (lam : ℂ)*((C : ℂ)+S*Complex.I)*Complex.I^1
   = ((lam * -S : ℝ) : ℂ)+((lam*C : ℝ) : ℂ)*Complex.I := by
  push_cast; linear_combination (lam : ℂ)*S*Complex.I_sq
 have R2 : (lam : ℂ)*((C : ℂ)+S*Complex.I)*Complex.I^2
   = ((lam * -C : ℝ) : ℂ)+((lam * -S : ℝ) : ℂ)*Complex.I := by
  push_cast; linear_combination (lam : ℂ)*(C+S*Complex.I)*Complex.I_sq
 have R3 : (lam : ℂ)*((C : ℂ)+S*Complex.I)*Complex.I^3
   = ((lam*S : ℝ) : ℂ)+((lam * -C : ℝ) : ℂ)*Complex.I := by
  push_cast
  linear_combination ((lam : ℂ)*C*Complex.I+lam*S*(Complex.I^2-1))*Complex.I_sq
 have hSC : S^2+C^2 = 1 := by linarith only [hCS]
 have h2K : 2^FC*2^(FT+2) = 2*2^(FT+FC+1) := by ring
 have hd : ∀ v, v ≤ 2*2^(FT+FC+1) → v/2^FC ≤ 2^(FT+2) := fun v hv =>
  Nat.div_le_of_le_mul (h2K ▸ hv)
 refine ⟨⟨hcK, hsK⟩, ?_⟩
 interval_cases k <;>
  simp +decide only [reduceIte, mul_zero, add_zero, zero_add, Nat.sub_zero] at hvR hvI ⊢ <;> subst hvR hvI
 ·
  rw [R0, (reim _ _).1, (reim _ _).2]
  exact ⟨⟨⟨Nat.zero_le _, Nat.zero_le _⟩, hd _ (by omega), hd _ (by omega)⟩, c1, s1, nrm _ _ C S hC0 hS0 hCS c2 s2⟩
 ·
  rw [R1, (reim _ _).1, (reim _ _).2]
  exact ⟨⟨⟨hsK, Nat.zero_le _⟩, hd _ (by omega), hd _ (by omega)⟩, s3, c1, nrm _ _ S C hS0 hC0 hSC s4 c2⟩
 ·
  rw [R2, (reim _ _).1, (reim _ _).2]
  exact ⟨⟨⟨hcK, hsK⟩, hd _ (by omega), hd _ (by omega)⟩, c3, s3, nrm _ _ C S hC0 hS0 hCS c4 s4⟩
 ·
  rw [R3, (reim _ _).1, (reim _ _).2]
  exact ⟨⟨⟨Nat.zero_le _, hcK⟩, hd _ (by omega), hd _ (by omega)⟩, s1, c3, nrm _ _ S C hS0 hC0 hSC s2 c4⟩
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bb_onesN : Nat → Nat → Nat}
 (bb_onesN_def : ∀ (W n : Nat), bb_onesN W n = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n W)) 1) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_cutN : Nat → Nat → Nat → Nat → Nat}
 (bb_cutN_def : ∀ (W n g V : Nat), bb_cutN W n g V = Nat.shiftRight (Nat.land V (Nat.mul (bb_onesN W n) (Nat.sub (Nat.shiftLeft 1 W) (Nat.shiftLeft 1 g)))) g)
 {bb_tapB : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapB_def : ∀ (W FT FC L p1 p2 A B C D : Nat), bb_tapB W FT FC L p1 p2 A B C D = bb_cutN W (Nat.mul 2 L) FC (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.shiftLeft 2 (Nat.add FT FC)) (bb_onesN W (Nat.mul 2 L))) (Nat.mul p1 A)) (Nat.mul p2 B)) (Nat.add (Nat.mul p1 C) (Nat.mul p2 D))))
 {g : ℝ → ℝ}
 {a : ℝ}
 {c : ℝ}

include pack_def ones_def bb_onesN_def bb_cutN_def bb_tapB_def in
theorem tapB_pack {W FT FC L p1 p2 : ℕ} (hW : 0 < W) (hFC : FC ≤ W) {a b c d : ℕ → ℕ}
  (hle : ∀ i < 2*L, p1*c i+p2*d i ≤ 2^(FT+FC+1)+p1*a i+p2*b i)
  (hlt : ∀ i < 2*L, 2^(FT+FC+1)+p1*a i+p2*b i < 2^W) :
  bb_tapB W FT FC L p1 p2 (pack W (2*L) a) (pack W (2*L) b) (pack W (2*L) c) (pack W (2*L) d)
   = pack W (2*L) (fun i => (2^(FT+FC+1)+p1*a i+p2*b i-(p1*c i+p2*d i))/2^FC) := by
 rw [bb_tapB_def, bb_cutN_def]
 show Nat.shiftRight (Nat.land ((Nat.shiftLeft 2 (FT+FC)*bb_onesN W (2*L)+p1*pack W (2*L) a
  + p2*pack W (2*L) b)-(p1*pack W (2*L) c+p2*pack W (2*L) d))
  (bb_onesN W (2*L)*(Nat.shiftLeft 1 W-Nat.shiftLeft 1 FC))) FC = _
 have hK : (ones W (2*L)*(2^W-2^FC))>>>FC = (2^(W-FC)-1)*ones W (2*L) := by
  have h2 : 2^W-2^FC = (2^(W-FC)-1)*2^FC := by
   rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hFC]
  rw [h2, Nat.shiftRight_eq_div_pow, mul_comm (ones W (2*L)), mul_right_comm,
   Nat.mul_div_cancel _ (by positivity)]
 rw [bb_onesN_eq pack_def ones_def bb_onesN_def hW, fn_shl, fn_shl, fn_shl, one_mul, one_mul,
  show 2*2^(FT+FC) = 2^(FT+FC+1) by ring, const_mul_ones pack_def ones_def]
 simp only [pack_mul pack_def, pack_add pack_def]
 rw [pack_sub pack_def hle, fn_shr, fn_land, Nat.shiftRight_and_distrib, hK]
 exact pack_shiftRight_mask pack_def ones_def hFC
  (fun j hj => lt_of_le_of_lt (Nat.sub_le _ _) (hlt j hj))
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {lagW : ℕ → (ℕ → ℝ) → ℝ → ℕ → ℝ}
 (lagW_def : ∀ (n : ℕ) (v : ℕ → ℝ) (x : ℝ) (i : ℕ), lagW n v x i = ∏ j ∈ (range n).erase i, (x-v j)/(v i-v j))
 {bb_onesN : Nat → Nat → Nat}
 (bb_onesN_def : ∀ (W n : Nat), bb_onesN W n = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n W)) 1) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_lsum : Nat → Nat → Nat}
 (bb_lsum_def : ∀ (W T : Nat), bb_lsum W T = Nat.mod T (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_cutN : Nat → Nat → Nat → Nat → Nat}
 (bb_cutN_def : ∀ (W n g V : Nat), bb_cutN W n g V = Nat.shiftRight (Nat.land V (Nat.mul (bb_onesN W n) (Nat.sub (Nat.shiftLeft 1 W) (Nat.shiftLeft 1 g)))) g)
 {bb_rd0 : Nat → Nat → Nat}
 (bb_rd0_def : ∀ (L RS : Nat), bb_rd0 L RS = Nat.rec (Nat.pow RS (Nat.sub (Nat.mul 2 L) 1)) (fun i ih => Nat.mul ih (Nat.succ i)) (Nat.sub (Nat.mul 2 L) 1))
 {bb_adk : Nat → Nat → Nat → Nat → Nat}
 (bb_adk_def : ∀ (L RS r i : Nat), bb_adk L RS r i = Bool.rec (motive := fun _ => Nat) (Nat.add r (Nat.mul (Nat.sub i L) RS)) (Nat.sub (Nat.mul (Nat.sub L i) RS) r) (Nat.ble (Nat.succ i) L))
 {bb_prd : Nat → Nat → Nat → Nat}
 (bb_prd_def : ∀ (L RS r : Nat), bb_prd L RS r = Nat.rec 1 (fun i ih => Nat.mul ih (bb_adk L RS r i)) (Nat.mul 2 L))
 {bb_mag1 : Nat → Nat → Nat}
 (bb_mag1_def : ∀ (num den : Nat), bb_mag1 num den = Nat.div (Nat.add num den) (Nat.mul 2 den))
 {bb_magsLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_magsLoop_def : ∀ (W L RS r num : Nat), bb_magsLoop W L RS r num = Nat.rec (fun _ acc => acc) (fun i ih RD acc => ih (Nat.div (Nat.mul RD (Nat.sub (Nat.mul 2 L) i)) i) (Nat.add (Nat.shiftLeft acc W) (bb_mag1 num (Nat.mul (bb_adk L RS r i) RD)))))
 {bb_mags : Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_mags_def : ∀ (W FT L RS r : Nat), bb_mags W FT L RS r = bb_magsLoop W L RS r (Nat.shiftLeft (bb_prd L RS r) (Nat.succ FT)) (Nat.mul 2 L) (bb_rd0 L RS) 0)
 {bb_per4 : Nat → Nat → Nat → Nat}
 (bb_per4_def : ∀ (W L a : Nat), bb_per4 W L a = Nat.mod (Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 W) 1) (Nat.mul a W)) (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 4 W) (Nat.succ L))) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 W)) 1))) (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 L) W)))
 {bb_cls4 : Nat → Nat → Nat → Bool → Nat}
 (bb_cls4_def : ∀ (W L q : Nat) (hi : Bool), bb_cls4 W L q hi = Bool.rec (motive := fun _ => Nat) (Nat.land (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul L W)) 1)) (Nat.shiftLeft (Nat.shiftRight (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.mul L W)) (Nat.mul L W)) hi)
 {bb_mCp : Nat → Nat → Nat}
 (bb_mCp_def : ∀ (W L : Nat), bb_mCp W L = Nat.add (bb_cls4 W L 0 true) (bb_cls4 W L 2 false))
 {bb_mCn : Nat → Nat → Nat}
 (bb_mCn_def : ∀ (W L : Nat), bb_mCn W L = Nat.add (bb_cls4 W L 2 true) (bb_cls4 W L 0 false))
 {bb_mSp : Nat → Nat → Nat}
 (bb_mSp_def : ∀ (W L : Nat), bb_mSp W L = Nat.add (bb_cls4 W L 3 true) (bb_cls4 W L 1 false))
 {bb_mSn : Nat → Nat → Nat}
 (bb_mSn_def : ∀ (W L : Nat), bb_mSn W L = Nat.add (bb_cls4 W L 1 true) (bb_cls4 W L 3 false))
 {bb_ctv : Nat → Nat → Nat}
 {bb_tapB : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapB_def : ∀ (W FT FC L p1 p2 A B C D : Nat), bb_tapB W FT FC L p1 p2 A B C D = bb_cutN W (Nat.mul 2 L) FC (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.shiftLeft 2 (Nat.add FT FC)) (bb_onesN W (Nat.mul 2 L))) (Nat.mul p1 A)) (Nat.mul p2 B)) (Nat.add (Nat.mul p1 C) (Nat.mul p2 D))))
 {bb_tapR : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapR_def : ∀ (W FT FC L RS ctab r : Nat), bb_tapR W FT FC L RS ctab r = bb_tapB W FT FC L (bb_ctv ctab r) (bb_ctv ctab (Nat.sub RS r)) (Nat.land (bb_mags W FT L RS r) (bb_mCp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mCn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSn W L)))
 {bb_tapI : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapI_def : ∀ (W FT FC L RS ctab r : Nat), bb_tapI W FT FC L RS ctab r = bb_tapB W FT FC L (bb_ctv ctab (Nat.sub RS r)) (bb_ctv ctab r) (Nat.land (bb_mags W FT L RS r) (bb_mCp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mCn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSp W L)))
 {g : ℝ → ℝ}
 {a : ℝ}

include pack_def ones_def lagW_def bb_onesN_def bb_lsum_def bb_cutN_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_tapB_def bb_tapR_def bb_tapI_def in
theorem taps_pack {W FT FC L RS ctab r : ℕ} (hL : 1 ≤ L) (hr0 : 0 < r) (hr : r < RS)
  (hFT : 2 ≤ FT) (hFC : FT ≤ FC) (hW : FT+FC+3 ≤ W) (hLW : L*2^(FT+2) < 2^W-1)
  (hct : ∀ r' ≤ RS, |(bb_ctv ctab r' : ℝ)-2^FC*Real.cos (Real.pi*r'/(2*RS))| ≤ 1) :
  ∃ tr ti : ℕ → ℕ, bb_tapR W FT FC L RS ctab r = pack W (2*L) tr ∧
   bb_tapI W FT FC L RS ctab r = pack W (2*L) ti ∧
   (∀ q < 2*L, tr q ≤ 2^(FT+2) ∧ ti q ≤ 2^(FT+2) ∧
    |(tr q : ℝ)-2^(FT+1)-2^FT*((lagW (2*L) (fun q => (L : ℝ)-q) ((r : ℝ)/RS) q : ℂ)
     * Complex.exp (((Real.pi/2*((r : ℝ)/RS-((L : ℝ)-q)) : ℝ) : ℂ)*Complex.I)).re| ≤ 3 ∧
    |(ti q : ℝ)-2^(FT+1)-2^FT*((lagW (2*L) (fun q => (L : ℝ)-q) ((r : ℝ)/RS) q : ℂ)
     * Complex.exp (((Real.pi/2*((r : ℝ)/RS-((L : ℝ)-q)) : ℝ) : ℂ)*Complex.I)).im| ≤ 3) ∧
   ∑ q ∈ range (2*L), ‖((((tr q : ℤ)-2^(FT+1) : ℤ) : ℂ)
     + (((ti q : ℤ)-2^(FT+1) : ℤ) : ℂ)*Complex.I)‖
    ≤ (bb_lsum W (bb_mags W FT L RS r) : ℝ)+8*L ∧
   ∑ q ∈ range (2*L), |lagW (2*L) (fun q => (L : ℝ)-q) ((r : ℝ)/RS) q|
    ≤ ((bb_lsum W (bb_mags W FT L RS r) : ℝ)+L)/2^FT := by
 obtain ⟨mg, e, hmg, els, hw⟩ := mags_lsum pack_def lagW_def bb_lsum_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def
  bb_magsLoop_def bb_mags_def (FT := FT) hL hr0 hr hLW
 have hRS : (0 : ℝ) < RS := by exact_mod_cast (show 0 < RS by omega)
 have hd0 : 0 < (r : ℝ)/RS := by positivity
 have hd1 : (r : ℝ)/RS < 1 := (div_lt_one hRS).mpr (by exact_mod_cast hr)
 have hpi := Real.pi_pos
 have hp0 := mul_pos hpi hd0
 have hp1 := mul_lt_mul_of_pos_left hd1 hpi
 have hC0 : 0 ≤ Real.cos (Real.pi*((r : ℝ)/RS)/2) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hp0, hpi], by linarith only [hp1]⟩
 have hS0 : 0 ≤ Real.sin (Real.pi*((r : ℝ)/RS)/2) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hp0]) (by linarith only [hp1, hpi])
 have hc : |(bb_ctv ctab r : ℝ)-2^FC*Real.cos (Real.pi*((r : ℝ)/RS)/2)| ≤ 1 := by
  have := hct r hr.le
  rwa [show Real.pi*(r : ℝ)/(2*RS) = Real.pi*((r : ℝ)/RS)/2 by
   rw [← mul_div_assoc, div_div, mul_comm (RS : ℝ) 2]] at this
 have hs : |(bb_ctv ctab (RS-r) : ℝ)-2^FC*Real.sin (Real.pi*((r : ℝ)/RS)/2)| ≤ 1 := by
  have := hct (RS-r) (Nat.sub_le _ _)
  rwa [Nat.cast_sub hr.le, show Real.pi*((RS : ℝ)-r)/(2*RS)
   = Real.pi/2-Real.pi*((r : ℝ)/RS)/2 by
    rw [mul_sub, sub_div, mul_div_mul_right _ _ hRS.ne', ← mul_div_assoc, div_div, mul_comm (RS : ℝ) 2],
   Real.cos_pi_div_two_sub] at this
 have hW0 : 0 < W := by omega
 have hmW : ∀ i < 2*L, mg i < 2^W := fun i hi =>
  lt_of_le_of_lt (hmg i hi).2 (Nat.pow_lt_pow_right (by norm_num) (by omega))
 have hmask := fun q q' (hq : q < 4) (hq' : q' = (q+2)%4) =>
  mask_pack pack_def ones_def bb_per4_def bb_cls4_def (L := L) hW0 hq hq' hmW
 have lane := fun i (hi : i < 2*L) => tap_lane (k := (L+3*i+(if i < L then 2 else 0))%4) hFT hFC
  (abs_nonneg _) (lag_le lagW_def hL hd0.le hd1.le hi) (hmg i hi).1 hC0 hS0 (Real.cos_sq_add_sin_sq _) hc hs
  (Nat.mod_lt _ (by norm_num)) rfl rfl
 have h4K : 4*2^(FT+FC+1) ≤ 2^W :=
  calc
   4*2^(FT+FC+1) = 2^(FT+FC+3) := by ring
   _ ≤ 2^W := Nat.pow_le_pow_right (by norm_num) hW
 have hite : ∀ (P : Prop) [Decidable P] (m : ℕ), (if P then m else 0) ≤ m := fun P _ m => by
  split_ifs <;> omega
 have hlt : ∀ (p1 p2 m x y : ℕ), p1*m ≤ 2^(FT+FC+1) → p2*m ≤ 2^(FT+FC+1) → x ≤ m → y ≤ m →
   2^(FT+FC+1)+p1*x+p2*y < 2^W := fun p1 p2 m x y h1 h2 hx hy => by
  have a1 := Nat.mul_le_mul_left p1 hx
  have a2 := Nat.mul_le_mul_left p2 hy
  have a3 : 0 < 2^(FT+FC+1) := by positivity
  omega
 refine ⟨_, _, ?_, ?_, fun q hq => ⟨(lane q hq).2.1.2.1, (lane q hq).2.1.2.2, ?_, ?_⟩, ?_, hw⟩
 ·
  rw [bb_tapR_def, e, bb_mCp_def, bb_mSp_def, bb_mCn_def, bb_mSn_def, hmask 0 2 (by norm_num) rfl,
   hmask 3 1 (by norm_num) rfl, hmask 2 0 (by norm_num) rfl, hmask 1 3 (by norm_num) rfl]
  exact tapB_pack pack_def ones_def bb_onesN_def bb_cutN_def bb_tapB_def hW0 (by omega)
   (fun i hi => (lane i hi).2.1.1.1)
   (fun i hi => hlt _ _ (mg i) _ _ (lane i hi).1.1 (lane i hi).1.2 (hite _ _) (hite _ _))
 ·
  rw [bb_tapI_def, e, bb_mCp_def, bb_mSp_def, bb_mCn_def, bb_mSn_def, hmask 0 2 (by norm_num) rfl,
   hmask 3 1 (by norm_num) rfl, hmask 2 0 (by norm_num) rfl, hmask 1 3 (by norm_num) rfl]
  exact tapB_pack pack_def ones_def bb_onesN_def bb_cutN_def bb_tapB_def hW0 (by omega)
   (fun i hi => (lane i hi).2.1.1.2)
   (fun i hi => hlt _ _ (mg i) _ _ (lane i hi).1.2 (lane i hi).1.1 (hite _ _) (hite _ _))
 ·
  rw [wt_rot lagW_def hd0 hd1 hq]; exact (lane q hq).2.2.1
 ·
  rw [wt_rot lagW_def hd0 hd1 hq]; exact (lane q hq).2.2.2.1
 ·
  refine (sum_le_sum (fun q hq => (lane q (mem_range.mp hq)).2.2.2.2)).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_range, els]
  push_cast; ring
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {conv : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ}
 (conv_def : ∀ (J M : ℕ) (x y : ℕ → ℕ) (p : ℕ), conv J M x y p = ∑ q ∈ range M, if q ≤ p ∧ p-q < J then x (p-q)*y q else 0)
 {bb_onesN : Nat → Nat → Nat}
 (bb_onesN_def : ∀ (W n : Nat), bb_onesN W n = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n W)) 1) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_lsum : Nat → Nat → Nat}
 (bb_lsum_def : ∀ (W T : Nat), bb_lsum W T = Nat.mod T (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_refRe : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_refRe_def : ∀ (W o2 Bc SX SY X Y TR TI : Nat), bb_refRe W o2 Bc SX SY X Y TR TI = Nat.sub (Nat.add (Nat.add (Nat.mul X TR) SY) (Nat.mul (Nat.sub (Nat.add (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.mul Bc (bb_lsum W TI))) (Nat.mul Bc (bb_lsum W TR))) o2)) (Nat.add (Nat.mul Y TI) SX))

include pack_def ones_def conv_def bb_onesN_def bb_lsum_def bb_refRe_def in
theorem refRe_pack {W FT L J Bc X Y TR TI o2 SX SY : ℕ} {x y tr ti : ℕ → ℕ} (hW : 3 ≤ W)
  (hBc : 0 < Bc) (hfit : L*Bc*2^(FT+5) ≤ 2^(W-3))
  (hX : X = pack W J x) (hY : Y = pack W J y)
  (hTR : TR = pack W (2*L) tr) (hTI : TI = pack W (2*L) ti)
  (hx : ∀ i < J, x i ≤ 2*Bc) (hy : ∀ i < J, y i ≤ 2*Bc)
  (htr : ∀ q < 2*L, tr q ≤ 2^(FT+2)) (hti : ∀ q < 2*L, ti q ≤ 2^(FT+2))
  (ho2 : o2 = bb_onesN W (Nat.add J (Nat.mul 2 L)))
  (hSX : SX = Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul X (bb_onesN W (Nat.mul 2 L))))
  (hSY : SY = Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul Y (bb_onesN W (Nat.mul 2 L)))) :
  ∃ d : ℕ → ℕ, bb_refRe W o2 Bc SX SY X Y TR TI = pack W (J+2*L) d ∧
   (∀ i < J+2*L, 2^(W-3) ≤ d i ∧ d i+(2^(W-2)+2^(W-3)) < 2^W) ∧
   ∀ j, L ≤ j+1 → j+L < J →
    (d (j+L) : ℤ) = 2^(W-2) + ∑ q ∈ range (2*L),
     (((tr q : ℤ)-2^(FT+1))*((x (j+L-q) : ℤ)-Bc)
      - ((ti q : ℤ)-2^(FT+1))*((y (j+L-q) : ℤ)-Bc)) := by
 have hW0 : 0 < W := by omega
 obtain ⟨V, E, hE, hEpos, hU, hVB, -, hE2, hE8, -, hsum⟩ := fit hW hBc hfit
 have hSr := hsum tr htr
 have hSi := hsum ti hti
 have hBr := Nat.mul_le_mul_left Bc hSr
 have hBi := Nat.mul_le_mul_left Bc hSi
 have hc1 : ∀ (u : ℕ → ℕ), (∀ i < J, u i ≤ 2*Bc) → ∀ p,
   2^(FT+1)*conv J (2*L) u (fun _ => 1) p ≤ Bc*V := fun u hu p => by
  have h1 := conv_le conv_def (M := 2*L) (fun _ => 1) hu p
  have h2 := hsum (fun _ => 2^(FT+2)) (fun _ _ => le_rfl)
  rw [sum_const, card_range, smul_eq_mul, mul_one] at h1
  rw [sum_const, card_range, smul_eq_mul] at h2
  calc
   2^(FT+1)*conv J (2*L) u (fun _ => 1) p ≤ 2^(FT+1)*(2*Bc*(2*L)) :=
     Nat.mul_le_mul_left _ h1
   _ = Bc*(2*L*2^(FT+2)) := by ring
   _ ≤ Bc*V := Nat.mul_le_mul_left _ h2
 have hc2 : ∀ (u t : ℕ → ℕ), (∀ i < J, u i ≤ 2*Bc) → ∑ q ∈ range (2*L), t q ≤ V → ∀ p,
   conv J (2*L) u t p ≤ 2*(Bc*V) := fun u t hu ht p => by
  refine (conv_le conv_def t hu p).trans ?_
  rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)
 subst hX hY hTR hTI ho2 hSX hSY
 refine ⟨fun p => conv J (2*L) x tr p+2^(FT+1)*conv J (2*L) y (fun _ => 1) p
   + (2^(W-2)+Bc * ∑ q ∈ range (2*L), ti q-Bc * ∑ q ∈ range (2*L), tr q)
  - (conv J (2*L) y ti p+2^(FT+1)*conv J (2*L) x (fun _ => 1) p), ?_, ?_, ?_⟩
 ·
  rw [bb_refRe_def, lsum_pack pack_def bb_lsum_def (by omega), lsum_pack pack_def bb_lsum_def (by omega)]
  show (pack W J x*pack W (2*L) tr+Nat.shiftLeft 2 FT*(pack W J y*bb_onesN W (2*L))
    + (Nat.shiftLeft 1 (W-2)+Bc*_-Bc*_)*bb_onesN W (J+2*L))
   - (pack W J y*pack W (2*L) ti+Nat.shiftLeft 2 FT*(pack W J x*bb_onesN W (2*L))) = _
  have m1 : ∀ u, pack W J u*ones W (2*L) = pack W (J+2*L) (conv J (2*L) u (fun _ => 1)) :=
   fun u => by rw [ones_def, pack_mul_pack pack_def conv_def]
  rw [bb_onesN_eq pack_def ones_def bb_onesN_def hW0, bb_onesN_eq pack_def ones_def bb_onesN_def hW0,
   fn_shl, fn_shl, one_mul, show 2*2^FT = 2^(FT+1) by ring, m1 x, m1 y,
   const_mul_ones pack_def ones_def, pack_mul_pack pack_def conv_def W J (2*L) x tr,
   pack_mul_pack pack_def conv_def W J (2*L) y ti, pack_mul pack_def, pack_mul pack_def,
   pack_add pack_def, pack_add pack_def, pack_add pack_def]
  refine pack_sub pack_def (fun p _ => ?_)
  have a1 := hc1 x hx p
  have a2 := hc2 y ti hy hSi p
  omega
 ·
  intro p _
  have a1 := hc1 x hx p
  have a2 := hc2 y ti hy hSi p
  have a3 := hc1 y hy p
  have a4 := hc2 x tr hx hSr p
  dsimp only
  constructor <;> omega
 ·
  intro j hj1 hj2
  have a1 := hc1 x hx (j+L)
  have a2 := hc2 y ti hy hSi (j+L)
  have e1 := conv_interior conv_def (M := 2*L) (J := J) x tr (p := j+L) (by omega) hj2
  have e2 := conv_interior conv_def (M := 2*L) (J := J) y ti (p := j+L) (by omega) hj2
  have e3 := conv_interior conv_def (M := 2*L) (J := J) x (fun _ => 1) (p := j+L) (by omega) hj2
  have e4 := conv_interior conv_def (M := 2*L) (J := J) y (fun _ => 1) (p := j+L) (by omega) hj2
  simp only [mul_one] at e3 e4
  have key := comb_eq (2*L) tr ti (fun q => x (j+L-q)) (fun q => y (j+L-q)) (2^(FT+1)) Bc
  dsimp only
  rw [key, ← e1, ← e2, ← e3, ← e4, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add,
   Nat.cast_sub (by omega)]
  push_cast; ring
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
 {conv : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ}
 (conv_def : ∀ (J M : ℕ) (x y : ℕ → ℕ) (p : ℕ), conv J M x y p = ∑ q ∈ range M, if q ≤ p ∧ p-q < J then x (p-q)*y q else 0)
 {bb_lsum : Nat → Nat → Nat}
 (bb_lsum_def : ∀ (W T : Nat), bb_lsum W T = Nat.mod T (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_lane : Nat → Nat → Nat → Nat}
 (bb_lane_def : ∀ (W V j : Nat), bb_lane W V j = Nat.land (Nat.shiftRight V (Nat.mul j W)) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_win : Nat → Nat → Nat → Nat → Nat}
 (bb_win_def : ∀ (W L V j : Nat), bb_win W L V j = Nat.land (Nat.shiftRight V (Nat.mul (Nat.sub (Nat.succ j) L) W)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 L) W)) 1))
 {bb_dotL : Nat → Nat → Nat → Nat → Nat}
 (bb_dotL_def : ∀ (W L A T : Nat), bb_dotL W L A T = bb_lane W (Nat.mul A T) (Nat.sub (Nat.mul 2 L) 1))
 {bb_spCmp : Nat → Bool → Nat → Nat → Nat → Nat → Bool}
 (bb_spCmp_def : ∀ (W : Nat) (sg : Bool) (s1 s2 tpl tnl : Nat), bb_spCmp W sg s1 s2 tpl tnl = Bool.rec (motive := fun _ => Bool) (Nat.ble (Nat.add s1 tnl) (Nat.add s2 (Nat.shiftLeft 1 (Nat.sub W 3)))) (Nat.ble (Nat.add s2 tpl) (Nat.add s1 (Nat.shiftLeft 1 (Nat.sub W 3)))) sg)
 {bb_spVal : Nat → Nat → Nat → Nat → Bool → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (bb_spVal_def : ∀ (W FT L Bc : Nat) (sg : Bool) (wx wy TR TI tpl tnl : Nat), bb_spVal W FT L Bc sg wx wy TR TI tpl tnl = bb_spCmp W sg (Nat.add (Nat.add (bb_dotL W L wx TR) (Nat.mul (Nat.shiftLeft 2 FT) (bb_lsum W wy))) (Nat.mul Bc (bb_lsum W TI))) (Nat.add (Nat.add (bb_dotL W L wy TI) (Nat.mul (Nat.shiftLeft 2 FT) (bb_lsum W wx))) (Nat.mul Bc (bb_lsum W TR))) tpl tnl)

include pack_def lane_def conv_def bb_lsum_def bb_lane_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def in
theorem spVal_iff {W FT L J Bc X Y TR TI j tpl tnl : ℕ} {sg : Bool} {x y tr ti : ℕ → ℕ} (hW : 3 ≤ W)
  (hL : 1 ≤ L) (hBc : 0 < Bc) (hfit : L*Bc*2^(FT+5) ≤ 2^(W-3))
  (hX : X = pack W J x) (hY : Y = pack W J y)
  (hTR : TR = pack W (2*L) tr) (hTI : TI = pack W (2*L) ti)
  (hx : ∀ i < J, x i ≤ 2*Bc) (hy : ∀ i < J, y i ≤ 2*Bc)
  (htr : ∀ q < 2*L, tr q ≤ 2^(FT+2)) (hti : ∀ q < 2*L, ti q ≤ 2^(FT+2))
  (hj1 : L ≤ j+1) (hj2 : j+L < J) :
  bb_spVal W FT L Bc sg (bb_win W L X j) (bb_win W L Y j) TR TI tpl tnl = true ↔
   (if sg = true then
    (tpl : ℤ) ≤ (∑ q ∈ range (2*L),
     (((tr q : ℤ)-2^(FT+1))*((x (j+L-q) : ℤ)-Bc)
      - ((ti q : ℤ)-2^(FT+1))*((y (j+L-q) : ℤ)-Bc)))+2^(W-3)
   else
    (∑ q ∈ range (2*L),
     (((tr q : ℤ)-2^(FT+1))*((x (j+L-q) : ℤ)-Bc)
      - ((ti q : ℤ)-2^(FT+1))*((y (j+L-q) : ℤ)-Bc)))+tnl ≤ 2^(W-3)) := by
 obtain ⟨V, E, hE, hEpos, hU, hVB, hBV, -, hE8, -, hsum⟩ := fit hW hBc hfit
 have hLB : Bc ≤ L*Bc := Nat.le_mul_of_pos_left Bc hL
 have hSr := hsum tr htr
 have hSi := hsum ti hti
 have hwin : ∀ u : ℕ → ℕ, (∀ i < J, u i ≤ 2*Bc) →
   bb_win W L (pack W J u) j = pack W (2*L) (fun k => u (j+1-L+k)) := fun u hu => by
  have hlt : ∀ i < J, u i < 2^W := fun i hi => by have := hu i hi; omega
  rw [bb_win_def]
  show Nat.land (Nat.shiftRight _ ((j+1-L)*W)) (Nat.shiftLeft 1 (2*L*W)-1) = _
  rw [fn_shl, one_mul, fn_shr, fn_land, Nat.and_two_pow_sub_one_eq_mod, mul_comm _ W, mul_comm _ W,
   show J = (j+1-L)+(2*L+(J-(j+1+L))) by omega,
   pack_shiftRight_lanes pack_def _ (fun i hi => hlt i (by omega)),
   pack_mod_lanes pack_def _ (fun i hi => hlt _ (by omega))]
 have hrefl : ∀ u : ℕ → ℕ, ∑ k ∈ range (2*L), u (j+1-L+k) = ∑ q ∈ range (2*L), u (j+L-q) :=
  fun u => by
   rw [← sum_range_reflect]
   exact sum_congr rfl (fun q hq => by
    have := mem_range.mp hq
    congr 1; omega)
 have hwsum : ∀ u : ℕ → ℕ, (∀ i < J, u i ≤ 2*Bc) → ∑ q ∈ range (2*L), u (j+L-q) ≤ 4*(L*Bc) :=
  fun u hu => by
   have := sum_le_sum (fun q (hq : q ∈ range (2*L)) => hu (j+L-q) (by omega))
   rw [sum_const, card_range, smul_eq_mul] at this
   exact this.trans (le_of_eq (by ring))
 have hdot : ∀ (u t : ℕ → ℕ), (∀ i < J, u i ≤ 2*Bc) → ∑ q ∈ range (2*L), t q ≤ V →
   bb_dotL W L (pack W (2*L) (fun k => u (j+1-L+k))) (pack W (2*L) t)
    = ∑ q ∈ range (2*L), u (j+L-q)*t q ∧
   ∑ q ∈ range (2*L), u (j+L-q)*t q ≤ 2*(Bc*V) := fun u t hu ht => by
  have hc : ∀ p, conv (2*L) (2*L) (fun k => u (j+1-L+k)) t p ≤ 2*(Bc*V) := fun p => by
   refine (conv_le conv_def t (fun k hk => hu _ (by omega)) p).trans ?_
   rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)
  have e1 := conv_interior conv_def (M := 2*L) (J := 2*L) (fun k => u (j+1-L+k)) t
   (p := 2*L-1) (by omega) (by omega)
  have e2 : ∑ q ∈ range (2*L), u (j+1-L+(2*L-1-q))*t q
    = ∑ q ∈ range (2*L), u (j+L-q)*t q := sum_congr rfl (fun q hq => by
   have := mem_range.mp hq
   congr 2; omega)
  rw [← e2, ← e1]
  refine ⟨?_, hc _⟩
  rw [bb_dotL_def, bb_lane_def]
  show Nat.land (Nat.shiftRight _ ((2*L-1)*W)) (Nat.shiftLeft 1 W-1) = _
  rw [fn_shl, one_mul, fn_shr, fn_land, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
   mul_comm _ W, ← lane_def, fn_mul, pack_mul_pack pack_def conv_def,
   lane_pack pack_def lane_def (fun p _ => by have := hc p; omega) (by omega)]
 subst hX hY hTR hTI
 obtain ⟨d1, b1⟩ := hdot x tr hx hSr
 obtain ⟨d2, b2⟩ := hdot y ti hy hSi
 have w1 := hwsum x hx
 have w2 := hwsum y hy
 have key := comb_eq (2*L) tr ti (fun q => x (j+L-q)) (fun q => y (j+L-q)) (2^(FT+1)) Bc
 rw [bb_spVal_def, hwin x hx, hwin y hy, d1, d2, lsum_pack pack_def bb_lsum_def (t := tr) (by omega),
  lsum_pack pack_def bb_lsum_def (t := ti) (by omega),
  lsum_pack pack_def bb_lsum_def (t := fun k => x (j+1-L+k)) (by rw [hrefl]; omega),
  lsum_pack pack_def bb_lsum_def (t := fun k => y (j+1-L+k)) (by rw [hrefl]; omega), hrefl, hrefl,
  bb_spCmp_def, key]
 have h2T : 2*2^FT = 2^(FT+1) := by ring
 cases sg <;>
 ·
  show Nat.ble _ _ = true ↔ _
  simp only [fn_add, fn_mul, fn_sub, fn_shl, one_mul, h2T, Nat.ble_eq, Bool.false_eq_true, reduceIte]
  rw [← Nat.cast_le (α := ℤ)]
  push_cast
  constructor <;> intro h <;> linarith only [h]
end
section
variable {g : ℝ → ℝ}
 {th : ℝ → ℝ}
 {F : ℝ → ℂ}
 {N : ℕ}
 {T0 : ℝ}
 {H : ℝ}
 (F_def : ∀ x : ℝ, F x = (g x : ℂ) * ∑ n ∈ Icc 1 N, Complex.exp (((th (T0+x*H)-(T0+x*H)*Real.log n : ℝ) : ℂ)*Complex.I)/((√(n : ℝ) : ℝ) : ℂ))

include F_def in
theorem front_lane {FP x y Bc : ℕ} {i gam t b Ea Eg : ℝ} (hb : (Bc : ℝ) = b) (hg : gam = g i)
  (ht : t = T0+i*H)
  (h : ‖(((x : ℝ)-b : ℝ) : ℂ)+(((y : ℝ)-b : ℝ) : ℂ)*Complex.I
     - 2^FP*((gam : ℂ)*Complex.exp (((th t : ℝ) : ℂ)*Complex.I)
      * ∑ n ∈ Icc 1 N, ((1 / √(n : ℝ) : ℝ) : ℂ)
       * Complex.exp (((-(t*Real.log n) : ℝ) : ℂ)*Complex.I))‖
    ≤ 2^FP*(Ea+Eg*gam)) :
  ‖((((x : ℤ)-Bc : ℤ) : ℂ)+(((y : ℤ)-Bc : ℤ) : ℂ)*Complex.I)-(2 : ℂ)^FP*F i‖
   ≤ 2^FP*(Ea+Eg*g i) := by
 subst hg ht hb
 have e1 : ∀ n ∈ Icc 1 N, Complex.exp (((th (T0+i*H) : ℝ) : ℂ)*Complex.I)
    * (((1 / √(n : ℝ) : ℝ) : ℂ)*Complex.exp (((-((T0+i*H)*Real.log n) : ℝ) : ℂ)*Complex.I))
   = Complex.exp (((th (T0+i*H)-(T0+i*H)*Real.log n : ℝ) : ℂ)*Complex.I)
    / ((√(n : ℝ) : ℝ) : ℂ) := fun n _ => by
  rw [show (((th (T0+i*H)-(T0+i*H)*Real.log n : ℝ) : ℂ)*Complex.I)
   = ((th (T0+i*H) : ℝ) : ℂ)*Complex.I+((-((T0+i*H)*Real.log n) : ℝ) : ℂ)*Complex.I by
    push_cast; ring, Complex.exp_add]
  push_cast; ring
 have e2 : (g i : ℂ)*Complex.exp (((th (T0+i*H) : ℝ) : ℂ)*Complex.I)
   * ∑ n ∈ Icc 1 N, ((1 / √(n : ℝ) : ℝ) : ℂ)
     * Complex.exp (((-((T0+i*H)*Real.log n) : ℝ) : ℂ)*Complex.I) = F i := by
  rw [F_def, mul_assoc, mul_sum, sum_congr rfl e1]
 have e3 : ((((x : ℤ)-Bc : ℤ) : ℂ)+(((y : ℤ)-Bc : ℤ) : ℂ)*Complex.I)
   = (((x : ℝ)-Bc : ℝ) : ℂ)+(((y : ℝ)-Bc : ℝ) : ℂ)*Complex.I := by push_cast; ring
 rw [e3, ← e2]; exact h
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {conv : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ}
 (conv_def : ∀ (J M : ℕ) (x y : ℕ → ℕ) (p : ℕ), conv J M x y p = ∑ q ∈ range M, if q ≤ p ∧ p-q < J then x (p-q)*y q else 0)
 {lagW : ℕ → (ℕ → ℝ) → ℝ → ℕ → ℝ}
 (lagW_def : ∀ (n : ℕ) (v : ℕ → ℝ) (x : ℝ) (i : ℕ), lagW n v x i = ∏ j ∈ (range n).erase i, (x-v j)/(v i-v j))
 {bb_onesN : Nat → Nat → Nat}
 (bb_onesN_def : ∀ (W n : Nat), bb_onesN W n = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n W)) 1) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_lsum : Nat → Nat → Nat}
 (bb_lsum_def : ∀ (W T : Nat), bb_lsum W T = Nat.mod T (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_cutN : Nat → Nat → Nat → Nat → Nat}
 (bb_cutN_def : ∀ (W n g V : Nat), bb_cutN W n g V = Nat.shiftRight (Nat.land V (Nat.mul (bb_onesN W n) (Nat.sub (Nat.shiftLeft 1 W) (Nat.shiftLeft 1 g)))) g)
 {bb_rd0 : Nat → Nat → Nat}
 (bb_rd0_def : ∀ (L RS : Nat), bb_rd0 L RS = Nat.rec (Nat.pow RS (Nat.sub (Nat.mul 2 L) 1)) (fun i ih => Nat.mul ih (Nat.succ i)) (Nat.sub (Nat.mul 2 L) 1))
 {bb_adk : Nat → Nat → Nat → Nat → Nat}
 (bb_adk_def : ∀ (L RS r i : Nat), bb_adk L RS r i = Bool.rec (motive := fun _ => Nat) (Nat.add r (Nat.mul (Nat.sub i L) RS)) (Nat.sub (Nat.mul (Nat.sub L i) RS) r) (Nat.ble (Nat.succ i) L))
 {bb_prd : Nat → Nat → Nat → Nat}
 (bb_prd_def : ∀ (L RS r : Nat), bb_prd L RS r = Nat.rec 1 (fun i ih => Nat.mul ih (bb_adk L RS r i)) (Nat.mul 2 L))
 {bb_mag1 : Nat → Nat → Nat}
 (bb_mag1_def : ∀ (num den : Nat), bb_mag1 num den = Nat.div (Nat.add num den) (Nat.mul 2 den))
 {bb_magsLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_magsLoop_def : ∀ (W L RS r num : Nat), bb_magsLoop W L RS r num = Nat.rec (fun _ acc => acc) (fun i ih RD acc => ih (Nat.div (Nat.mul RD (Nat.sub (Nat.mul 2 L) i)) i) (Nat.add (Nat.shiftLeft acc W) (bb_mag1 num (Nat.mul (bb_adk L RS r i) RD)))))
 {bb_mags : Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_mags_def : ∀ (W FT L RS r : Nat), bb_mags W FT L RS r = bb_magsLoop W L RS r (Nat.shiftLeft (bb_prd L RS r) (Nat.succ FT)) (Nat.mul 2 L) (bb_rd0 L RS) 0)
 {bb_per4 : Nat → Nat → Nat → Nat}
 (bb_per4_def : ∀ (W L a : Nat), bb_per4 W L a = Nat.mod (Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 W) 1) (Nat.mul a W)) (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 4 W) (Nat.succ L))) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 W)) 1))) (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 L) W)))
 {bb_cls4 : Nat → Nat → Nat → Bool → Nat}
 (bb_cls4_def : ∀ (W L q : Nat) (hi : Bool), bb_cls4 W L q hi = Bool.rec (motive := fun _ => Nat) (Nat.land (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul L W)) 1)) (Nat.shiftLeft (Nat.shiftRight (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.mul L W)) (Nat.mul L W)) hi)
 {bb_mCp : Nat → Nat → Nat}
 (bb_mCp_def : ∀ (W L : Nat), bb_mCp W L = Nat.add (bb_cls4 W L 0 true) (bb_cls4 W L 2 false))
 {bb_mCn : Nat → Nat → Nat}
 (bb_mCn_def : ∀ (W L : Nat), bb_mCn W L = Nat.add (bb_cls4 W L 2 true) (bb_cls4 W L 0 false))
 {bb_mSp : Nat → Nat → Nat}
 (bb_mSp_def : ∀ (W L : Nat), bb_mSp W L = Nat.add (bb_cls4 W L 3 true) (bb_cls4 W L 1 false))
 {bb_mSn : Nat → Nat → Nat}
 (bb_mSn_def : ∀ (W L : Nat), bb_mSn W L = Nat.add (bb_cls4 W L 1 true) (bb_cls4 W L 3 false))
 {bb_ctv : Nat → Nat → Nat}
 {bb_tapB : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapB_def : ∀ (W FT FC L p1 p2 A B C D : Nat), bb_tapB W FT FC L p1 p2 A B C D = bb_cutN W (Nat.mul 2 L) FC (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.shiftLeft 2 (Nat.add FT FC)) (bb_onesN W (Nat.mul 2 L))) (Nat.mul p1 A)) (Nat.mul p2 B)) (Nat.add (Nat.mul p1 C) (Nat.mul p2 D))))
 {bb_tapR : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapR_def : ∀ (W FT FC L RS ctab r : Nat), bb_tapR W FT FC L RS ctab r = bb_tapB W FT FC L (bb_ctv ctab r) (bb_ctv ctab (Nat.sub RS r)) (Nat.land (bb_mags W FT L RS r) (bb_mCp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mCn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSn W L)))
 {bb_tapI : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapI_def : ∀ (W FT FC L RS ctab r : Nat), bb_tapI W FT FC L RS ctab r = bb_tapB W FT FC L (bb_ctv ctab (Nat.sub RS r)) (bb_ctv ctab r) (Nat.land (bb_mags W FT L RS r) (bb_mCp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mCn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSp W L)))
 {bb_refRe : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_refRe_def : ∀ (W o2 Bc SX SY X Y TR TI : Nat), bb_refRe W o2 Bc SX SY X Y TR TI = Nat.sub (Nat.add (Nat.add (Nat.mul X TR) SY) (Nat.mul (Nat.sub (Nat.add (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.mul Bc (bb_lsum W TI))) (Nat.mul Bc (bb_lsum W TR))) o2)) (Nat.add (Nat.mul Y TI) SX))
 {bb_bulkD : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bulkD_def : ∀ (W FT FC L RS Bc ctab o2 SX SY X Y q : Nat), bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y q = bb_refRe W o2 Bc SX SY X Y (bb_tapR W FT FC L RS ctab q) (bb_tapI W FT FC L RS ctab q))
 {g : ℝ → ℝ}
 {a : ℝ}
 {c : ℝ}
 (g_def : ∀ x : ℝ, g x = Real.exp (-(a*(x-c)^2/2)))
 {th : ℝ → ℝ}
 (th_def : ∀ u : ℝ, th u = u/2*Real.log (u/(2*Real.pi))-u/2-Real.pi/8+1/(48*u))
 {F : ℝ → ℂ}
 {N : ℕ}
 {T0 : ℝ}
 {H : ℝ}
 (F_def : ∀ x : ℝ, F x = (g x : ℂ) * ∑ n ∈ Icc 1 N, Complex.exp (((th (T0+x*H)-(T0+x*H)*Real.log n : ℝ) : ℂ)*Complex.I)/((√(n : ℝ) : ℝ) : ℂ))

include pack_def ones_def conv_def lagW_def bb_onesN_def bb_lsum_def bb_cutN_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_tapB_def bb_tapR_def bb_tapI_def bb_refRe_def bb_bulkD_def g_def th_def F_def in
theorem bulk_lanes {W FP FT FC L RS J X Y ctab q Bc o2 SX SY : ℕ} {x y : ℕ → ℕ} {ξ η : ℕ → ℤ}
  {Ea Eg B0 B D c2 c3 σ δ ρ Λ E0 E1 : ℝ}
  (hW : 3 ≤ W) (hL : 1 ≤ L) (hq0 : 0 < q) (hq : q < RS) (hFT : 2 ≤ FT) (hFC : FT ≤ FC)
  (hWt : FT+FC+3 ≤ W) (hfit : L*Bc*2^(FT+5) ≤ 2^(W-3))
  (hBc : Bc = Nat.shiftLeft 1 (Nat.add FP 8))
  (ho2 : o2 = bb_onesN W (Nat.add J (Nat.mul 2 L)))
  (hSX : SX = Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul X (bb_onesN W (Nat.mul 2 L))))
  (hSY : SY = Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul Y (bb_onesN W (Nat.mul 2 L))))
  (hct : ∀ r' ≤ RS, |(bb_ctv ctab r' : ℝ)-2^FC*Real.cos (Real.pi*r'/(2*RS))| ≤ 1)
  (hX : X = pack W J x) (hY : Y = pack W J y)
  (hx : ∀ i < J, (x i : ℤ) = ξ i+Bc) (hy : ∀ i < J, (y i : ℤ) = η i+Bc)
  (hxb : ∀ i < J, x i ≤ 2*Bc) (hyb : ∀ i < J, y i ≤ 2*Bc)
  (hlane : ∀ i < J, ‖((ξ i : ℂ)+(η i : ℂ)*Complex.I)-(2 : ℂ)^FP*F (i : ℝ)‖
   ≤ 2^FP*(Ea+Eg*g (i : ℝ)))
  (hEa : 0 ≤ Ea) (hEg : 0 ≤ Eg) (ha : 0 ≤ a) (hT0 : 0 < T0) (hH : 0 < H) (hN : 1 ≤ N)
  (hlo : Real.pi/2-B0 ≤ H*(Real.log (T0/(2*Real.pi))/2-1/(48*T0^2)-Real.log N))
  (hhi : H*(Real.log ((T0+J*H)/(2*Real.pi))/2) ≤ Real.pi/2+B0)
  (hD : c ≤ D ∧ (J : ℝ)-c ≤ D)
  (hc2 : H^2*(1/(2*T0)+1/(24*T0^3))/2 ≤ c2)
  (hc3 : H^3*(1/(2*T0^2)+1/(8*T0^4))/6 ≤ c3)
  (hB : B0+a*D+(a+2*c2)*L+3*c3*L^2 ≤ B) (hσ0 : 0 ≤ σ)
  (hσ : 2*L*(a+2*c2+6*c3*L)*(B+σ)+12*L^2*c3 ≤ σ*(B+σ)^2)
  (hδ : (L*H)^4*(1/(24*T0^3)+1/(48*T0^5)) ≤ δ)
  (hρ : Real.exp (a*L*D) ≤ ρ)
  (hΛ : (bb_lsum W (bb_mags W FT L RS q) : ℝ) ≤ Λ*2^FT)
  (hE0 : (Λ+9*L/2^FT)*Ea ≤ E0)
  (hE1 : ((Λ+9*L/2^FT)*Eg+(∑ n ∈ Icc 1 N, 1 / √(n : ℝ))
    * (9*L/2^FT+((B+σ)/2)^(2*L)*((L.centralBinom : ℝ)/4^L)+δ*(Λ+L/2^FT+1)))*ρ
   ≤ E1) :
  ∃ d : ℕ → ℕ, bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y q = pack W (J+2*L) d ∧
   (∀ i < J+2*L, 2^(W-3) ≤ d i ∧ d i+(2^(W-2)+2^(W-3)) < 2^W) ∧
   ∀ j, L ≤ j+1 → j+L < J → ∃ u : ℤ, (d (j+L) : ℤ) = u+2^(W-2) ∧
    |(u : ℝ)-2^(FP+FT)*(g ((j : ℝ)+(q : ℝ)/RS) * ∑ n ∈ Icc 1 N,
      Real.cos (th (T0+((j : ℝ)+(q : ℝ)/RS)*H)
       - (T0+((j : ℝ)+(q : ℝ)/RS)*H)*Real.log n) / √(n : ℝ))|
     ≤ 2^(FP+FT)*(E0+E1*g ((j : ℝ)+(q : ℝ)/RS)) := by
 have hBcpos : 0 < Bc := by rw [hBc, fn_shl]; positivity
 obtain ⟨-, -, -, -, -, -, -, -, -, hLW, -⟩ := fit hW hBcpos hfit
 obtain ⟨tr, ti, eR, eI, htap, hnorm, hw⟩ := taps_pack pack_def ones_def lagW_def bb_onesN_def bb_lsum_def
  bb_cutN_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def
  bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_tapB_def bb_tapR_def bb_tapI_def hL hq0 hq hFT hFC hWt hLW hct
 have hrb := fun j (hj1 : L ≤ j+1) (hj2 : j+L < J) => refine_bound lagW_def g_def th_def F_def (FP := FP)
  (Bc := Bc) hL hq.le (by omega) hx hy hlane hEa hEg ha hT0 hH hN hlo hhi hD hc2 hc3 hB hσ0 hσ hδ hρ hΛ hE0 hE1 hw
  (fun k hk => (htap k hk).2.2) hnorm hj1 hj2
 obtain ⟨d, ed, hd, hdl⟩ := refRe_pack pack_def ones_def conv_def bb_onesN_def bb_lsum_def bb_refRe_def hW
  hBcpos hfit hX hY eR eI hxb hyb (fun k hk => (htap k hk).1) (fun k hk => (htap k hk).2.1) ho2 hSX hSY
 refine ⟨d, by rw [bb_bulkD_def]; exact ed, hd, fun j hj1 hj2 => ⟨_, ?_, hrb j hj1 hj2⟩⟩
 rw [hdl j hj1 hj2]; ring
end
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {conv : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ}
 (conv_def : ∀ (J M : ℕ) (x y : ℕ → ℕ) (p : ℕ), conv J M x y p = ∑ q ∈ range M, if q ≤ p ∧ p-q < J then x (p-q)*y q else 0)
 {lagW : ℕ → (ℕ → ℝ) → ℝ → ℕ → ℝ}
 (lagW_def : ∀ (n : ℕ) (v : ℕ → ℝ) (x : ℝ) (i : ℕ), lagW n v x i = ∏ j ∈ (range n).erase i, (x-v j)/(v i-v j))
 {bb_onesN : Nat → Nat → Nat}
 (bb_onesN_def : ∀ (W n : Nat), bb_onesN W n = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n W)) 1) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_lsum : Nat → Nat → Nat}
 (bb_lsum_def : ∀ (W T : Nat), bb_lsum W T = Nat.mod T (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_lane : Nat → Nat → Nat → Nat}
 (bb_lane_def : ∀ (W V j : Nat), bb_lane W V j = Nat.land (Nat.shiftRight V (Nat.mul j W)) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_cutN : Nat → Nat → Nat → Nat → Nat}
 (bb_cutN_def : ∀ (W n g V : Nat), bb_cutN W n g V = Nat.shiftRight (Nat.land V (Nat.mul (bb_onesN W n) (Nat.sub (Nat.shiftLeft 1 W) (Nat.shiftLeft 1 g)))) g)
 {bb_rd0 : Nat → Nat → Nat}
 (bb_rd0_def : ∀ (L RS : Nat), bb_rd0 L RS = Nat.rec (Nat.pow RS (Nat.sub (Nat.mul 2 L) 1)) (fun i ih => Nat.mul ih (Nat.succ i)) (Nat.sub (Nat.mul 2 L) 1))
 {bb_adk : Nat → Nat → Nat → Nat → Nat}
 (bb_adk_def : ∀ (L RS r i : Nat), bb_adk L RS r i = Bool.rec (motive := fun _ => Nat) (Nat.add r (Nat.mul (Nat.sub i L) RS)) (Nat.sub (Nat.mul (Nat.sub L i) RS) r) (Nat.ble (Nat.succ i) L))
 {bb_prd : Nat → Nat → Nat → Nat}
 (bb_prd_def : ∀ (L RS r : Nat), bb_prd L RS r = Nat.rec 1 (fun i ih => Nat.mul ih (bb_adk L RS r i)) (Nat.mul 2 L))
 {bb_mag1 : Nat → Nat → Nat}
 (bb_mag1_def : ∀ (num den : Nat), bb_mag1 num den = Nat.div (Nat.add num den) (Nat.mul 2 den))
 {bb_magsLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_magsLoop_def : ∀ (W L RS r num : Nat), bb_magsLoop W L RS r num = Nat.rec (fun _ acc => acc) (fun i ih RD acc => ih (Nat.div (Nat.mul RD (Nat.sub (Nat.mul 2 L) i)) i) (Nat.add (Nat.shiftLeft acc W) (bb_mag1 num (Nat.mul (bb_adk L RS r i) RD)))))
 {bb_mags : Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_mags_def : ∀ (W FT L RS r : Nat), bb_mags W FT L RS r = bb_magsLoop W L RS r (Nat.shiftLeft (bb_prd L RS r) (Nat.succ FT)) (Nat.mul 2 L) (bb_rd0 L RS) 0)
 {bb_per4 : Nat → Nat → Nat → Nat}
 (bb_per4_def : ∀ (W L a : Nat), bb_per4 W L a = Nat.mod (Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 W) 1) (Nat.mul a W)) (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 4 W) (Nat.succ L))) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 W)) 1))) (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 L) W)))
 {bb_cls4 : Nat → Nat → Nat → Bool → Nat}
 (bb_cls4_def : ∀ (W L q : Nat) (hi : Bool), bb_cls4 W L q hi = Bool.rec (motive := fun _ => Nat) (Nat.land (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul L W)) 1)) (Nat.shiftLeft (Nat.shiftRight (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.mul L W)) (Nat.mul L W)) hi)
 {bb_mCp : Nat → Nat → Nat}
 (bb_mCp_def : ∀ (W L : Nat), bb_mCp W L = Nat.add (bb_cls4 W L 0 true) (bb_cls4 W L 2 false))
 {bb_mCn : Nat → Nat → Nat}
 (bb_mCn_def : ∀ (W L : Nat), bb_mCn W L = Nat.add (bb_cls4 W L 2 true) (bb_cls4 W L 0 false))
 {bb_mSp : Nat → Nat → Nat}
 (bb_mSp_def : ∀ (W L : Nat), bb_mSp W L = Nat.add (bb_cls4 W L 3 true) (bb_cls4 W L 1 false))
 {bb_mSn : Nat → Nat → Nat}
 (bb_mSn_def : ∀ (W L : Nat), bb_mSn W L = Nat.add (bb_cls4 W L 1 true) (bb_cls4 W L 3 false))
 {bb_ctv : Nat → Nat → Nat}
 {bb_tapB : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapB_def : ∀ (W FT FC L p1 p2 A B C D : Nat), bb_tapB W FT FC L p1 p2 A B C D = bb_cutN W (Nat.mul 2 L) FC (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.shiftLeft 2 (Nat.add FT FC)) (bb_onesN W (Nat.mul 2 L))) (Nat.mul p1 A)) (Nat.mul p2 B)) (Nat.add (Nat.mul p1 C) (Nat.mul p2 D))))
 {bb_tapR : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapR_def : ∀ (W FT FC L RS ctab r : Nat), bb_tapR W FT FC L RS ctab r = bb_tapB W FT FC L (bb_ctv ctab r) (bb_ctv ctab (Nat.sub RS r)) (Nat.land (bb_mags W FT L RS r) (bb_mCp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mCn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSn W L)))
 {bb_tapI : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapI_def : ∀ (W FT FC L RS ctab r : Nat), bb_tapI W FT FC L RS ctab r = bb_tapB W FT FC L (bb_ctv ctab (Nat.sub RS r)) (bb_ctv ctab r) (Nat.land (bb_mags W FT L RS r) (bb_mCp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mCn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSp W L)))
 {bb_win : Nat → Nat → Nat → Nat → Nat}
 (bb_win_def : ∀ (W L V j : Nat), bb_win W L V j = Nat.land (Nat.shiftRight V (Nat.mul (Nat.sub (Nat.succ j) L) W)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 L) W)) 1))
 {bb_dotL : Nat → Nat → Nat → Nat → Nat}
 (bb_dotL_def : ∀ (W L A T : Nat), bb_dotL W L A T = bb_lane W (Nat.mul A T) (Nat.sub (Nat.mul 2 L) 1))
 {bb_spCmp : Nat → Bool → Nat → Nat → Nat → Nat → Bool}
 (bb_spCmp_def : ∀ (W : Nat) (sg : Bool) (s1 s2 tpl tnl : Nat), bb_spCmp W sg s1 s2 tpl tnl = Bool.rec (motive := fun _ => Bool) (Nat.ble (Nat.add s1 tnl) (Nat.add s2 (Nat.shiftLeft 1 (Nat.sub W 3)))) (Nat.ble (Nat.add s2 tpl) (Nat.add s1 (Nat.shiftLeft 1 (Nat.sub W 3)))) sg)
 {bb_spVal : Nat → Nat → Nat → Nat → Bool → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (bb_spVal_def : ∀ (W FT L Bc : Nat) (sg : Bool) (wx wy TR TI tpl tnl : Nat), bb_spVal W FT L Bc sg wx wy TR TI tpl tnl = bb_spCmp W sg (Nat.add (Nat.add (bb_dotL W L wx TR) (Nat.mul (Nat.shiftLeft 2 FT) (bb_lsum W wy))) (Nat.mul Bc (bb_lsum W TI))) (Nat.add (Nat.add (bb_dotL W L wy TI) (Nat.mul (Nat.shiftLeft 2 FT) (bb_lsum W wx))) (Nat.mul Bc (bb_lsum W TR))) tpl tnl)
 {g : ℝ → ℝ}
 {a : ℝ}
 {c : ℝ}
 (g_def : ∀ x : ℝ, g x = Real.exp (-(a*(x-c)^2/2)))
 {th : ℝ → ℝ}
 (th_def : ∀ u : ℝ, th u = u/2*Real.log (u/(2*Real.pi))-u/2-Real.pi/8+1/(48*u))
 {F : ℝ → ℂ}
 {N : ℕ}
 {T0 : ℝ}
 {H : ℝ}
 (F_def : ∀ x : ℝ, F x = (g x : ℂ) * ∑ n ∈ Icc 1 N, Complex.exp (((th (T0+x*H)-(T0+x*H)*Real.log n : ℝ) : ℂ)*Complex.I)/((√(n : ℝ) : ℝ) : ℂ))

include pack_def lane_def ones_def conv_def lagW_def bb_onesN_def bb_lsum_def bb_lane_def bb_cutN_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_tapB_def bb_tapR_def bb_tapI_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def g_def th_def F_def in
theorem sparse_value {W FP FT FC L RS J X Y ctab q Bc j tpl tnl : ℕ} {sg : Bool} {x y : ℕ → ℕ}
  {ξ η : ℕ → ℤ} {Ea Eg B0 B D c2 c3 σ δ ρ Λ E0 E1 : ℝ}
  (hW : 3 ≤ W) (hL : 1 ≤ L) (hq0 : 0 < q) (hq : q < RS) (hFT : 2 ≤ FT) (hFC : FT ≤ FC)
  (hWt : FT+FC+3 ≤ W) (hfit : L*Bc*2^(FT+5) ≤ 2^(W-3))
  (hBc : Bc = Nat.shiftLeft 1 (Nat.add FP 8))
  (hct : ∀ r' ≤ RS, |(bb_ctv ctab r' : ℝ)-2^FC*Real.cos (Real.pi*r'/(2*RS))| ≤ 1)
  (hX : X = pack W J x) (hY : Y = pack W J y)
  (hx : ∀ i < J, (x i : ℤ) = ξ i+Bc) (hy : ∀ i < J, (y i : ℤ) = η i+Bc)
  (hxb : ∀ i < J, x i ≤ 2*Bc) (hyb : ∀ i < J, y i ≤ 2*Bc)
  (hlane : ∀ i < J, ‖((ξ i : ℂ)+(η i : ℂ)*Complex.I)-(2 : ℂ)^FP*F (i : ℝ)‖
   ≤ 2^FP*(Ea+Eg*g (i : ℝ)))
  (hEa : 0 ≤ Ea) (hEg : 0 ≤ Eg) (ha : 0 ≤ a) (hT0 : 0 < T0) (hH : 0 < H) (hN : 1 ≤ N)
  (hlo : Real.pi/2-B0 ≤ H*(Real.log (T0/(2*Real.pi))/2-1/(48*T0^2)-Real.log N))
  (hhi : H*(Real.log ((T0+J*H)/(2*Real.pi))/2) ≤ Real.pi/2+B0)
  (hD : c ≤ D ∧ (J : ℝ)-c ≤ D)
  (hc2 : H^2*(1/(2*T0)+1/(24*T0^3))/2 ≤ c2)
  (hc3 : H^3*(1/(2*T0^2)+1/(8*T0^4))/6 ≤ c3)
  (hB : B0+a*D+(a+2*c2)*L+3*c3*L^2 ≤ B) (hσ0 : 0 ≤ σ)
  (hσ : 2*L*(a+2*c2+6*c3*L)*(B+σ)+12*L^2*c3 ≤ σ*(B+σ)^2)
  (hδ : (L*H)^4*(1/(24*T0^3)+1/(48*T0^5)) ≤ δ)
  (hρ : Real.exp (a*L*D) ≤ ρ)
  (hΛ : (bb_lsum W (bb_mags W FT L RS q) : ℝ) ≤ Λ*2^FT)
  (hE0 : (Λ+9*L/2^FT)*Ea ≤ E0)
  (hE1 : ((Λ+9*L/2^FT)*Eg+(∑ n ∈ Icc 1 N, 1 / √(n : ℝ))
    * (9*L/2^FT+((B+σ)/2)^(2*L)*((L.centralBinom : ℝ)/4^L)+δ*(Λ+L/2^FT+1)))*ρ
   ≤ E1)
  (hj1 : L ≤ j+1) (hj2 : j+L < J)
  (hsp : bb_spVal W FT L Bc sg (bb_win W L X j) (bb_win W L Y j) (bb_tapR W FT FC L RS ctab q)
   (bb_tapI W FT FC L RS ctab q) tpl tnl = true) :
  ∃ u : ℤ,
   |(u : ℝ)-2^(FP+FT)*(g ((j : ℝ)+(q : ℝ)/RS) * ∑ n ∈ Icc 1 N,
     Real.cos (th (T0+((j : ℝ)+(q : ℝ)/RS)*H)
      - (T0+((j : ℝ)+(q : ℝ)/RS)*H)*Real.log n) / √(n : ℝ))|
    ≤ 2^(FP+FT)*(E0+E1*g ((j : ℝ)+(q : ℝ)/RS)) ∧
   (if sg = true then (tpl : ℤ) ≤ u+2^(W-3) else u+tnl ≤ 2^(W-3)) := by
 have hBcpos : 0 < Bc := by rw [hBc, fn_shl]; positivity
 obtain ⟨-, -, -, -, -, -, -, -, -, hLW, -⟩ := fit hW hBcpos hfit
 obtain ⟨tr, ti, eR, eI, htap, hnorm, hw⟩ := taps_pack pack_def ones_def lagW_def bb_onesN_def bb_lsum_def
  bb_cutN_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def
  bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_tapB_def bb_tapR_def bb_tapI_def hL hq0 hq hFT hFC hWt hLW hct
 have hrb := fun j (hj1 : L ≤ j+1) (hj2 : j+L < J) => refine_bound lagW_def g_def th_def F_def (FP := FP)
  (Bc := Bc) hL hq.le (by omega) hx hy hlane hEa hEg ha hT0 hH hN hlo hhi hD hc2 hc3 hB hσ0 hσ hδ hρ hΛ hE0 hE1 hw
  (fun k hk => (htap k hk).2.2) hnorm hj1 hj2
 rw [spVal_iff pack_def lane_def conv_def bb_lsum_def bb_lane_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def
  hW hL hBcpos hfit hX hY eR eI hxb hyb (fun k hk => (htap k hk).1) (fun k hk => (htap k hk).2.1) hj1 hj2] at hsp
 exact ⟨_, hrb j hj1 hj2, hsp⟩
end
end BackRef
-- Back end: validity of the table of the correction function.
namespace BackVal
open Finset Real
lemma rec_sum (e : ℕ → ℕ) : ∀ n : ℕ,
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (Nat.shiftLeft (e k) (Nat.mul 128 k))) n
   = ∑ k ∈ range n, e k*2^(128*k)
 | 0 => rfl
 | n+1 => by
  rw [sum_range_succ, ← rec_sum e n, ← Nat.shiftLeft_eq]
  rfl
section
variable {c : ℝ}

lemma rec_and (c : ℕ → Bool) : ∀ n : ℕ,
  Nat.rec (motive := fun _ => Bool) true (fun k ih => and ih (c k)) n = true → ∀ k < n, c k = true
 | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
 | n+1, h, k, hk => by
  have h' := Bool.and_eq_true_iff.mp
   (show (Nat.rec (motive := fun _ => Bool) true (fun k ih => and ih (c k)) n && c n) = true from h)
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | rfl
  ·
   exact rec_and c n h'.1 k h1
  ·
   exact h'.2
end
section
variable {be_fld : Nat → Nat → Nat}
 (be_fld_def : ∀ (T i : Nat), be_fld T i = Nat.land (Nat.shiftRight T (Nat.mul 64 i)) 18446744073709551615)

include be_fld_def in
lemma tab_read {e : ℕ → ℕ} {n : ℕ} (hfit : ∀ k < n, e k < 2^(128 : ℕ)) {k : ℕ} (hk : k < n) :
  be_fld (∑ j ∈ range n, e j*2^(128*j)) (2*k) = e k%2^(64 : ℕ) ∧
   be_fld (∑ j ∈ range n, e j*2^(128*j)) (2*k+1) = e k/2^(64 : ℕ) := by
 have hy := Lane.lane_pack (pack := fun w J x => ∑ j ∈ range J, x j*2^(w*j)) (fun _ _ _ => rfl)
  (lane := fun w X j => X/2^(w*j)%2^w) (fun _ _ _ => rfl) hfit hk
 beta_reduce at hy
 rw [be_fld_def, be_fld_def]
 show (_>>>(64*(2*k)))&&&(2^64-1) = _ ∧ (_>>>(64*(2*k+1)))&&&(2^64-1) = _
 generalize ∑ j ∈ range n, e j*2^(128*j) = T at hy ⊢
 rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
  Nat.shiftRight_eq_div_pow, show 64*(2*k) = 128*k by ring,
  show 64*(2*k+1) = 128*k+64 by ring, pow_add, ← Nat.div_div_eq_div_mul, ← hy]
 generalize T/2^(128*k) = Y
 omega
end
section
variable {nx_fcos : ℕ → ℕ}
 {be_psiUn : Nat → Nat}
 (be_psiUn_def : ∀ (k : Nat), be_psiUn k = Nat.shiftLeft (Nat.mod (Nat.sub (Nat.add (Nat.mul k k) 8192) (Nat.add (Nat.mul 64 k) 256)) 4096) 84)
 {be_psiUd : Nat → Nat}
 (be_psiUd_def : ∀ (k : Nat), be_psiUd k = Nat.shiftLeft k 90)

include be_psiUn_def be_psiUd_def in
lemma tab_args
  (fcos_ok : ∀ u : ℕ, u < 79228162514264337593543950336 →
   |(nx_fcos u : ℝ)-281474976710656 *
    (1+Real.cos (2*Real.pi*(u/79228162514264337593543950336)))| ≤ 14500)
  {k : ℕ} (hk : k ≤ 32) :
  (∃ j : ℤ, (be_psiUn k : ℤ) = ((k : ℤ)^2-64*k-256+4096*j)*19342813113834066795298816) ∧
  be_psiUd k = k*1237940039285380274899124224 ∧
  |(nx_fcos (be_psiUn k) : ℝ)-281474976710656
   * (1+cos (2*π*((be_psiUn k : ℝ)/79228162514264337593543950336)))| ≤ 14500 ∧
  |(nx_fcos (be_psiUd k) : ℝ)-281474976710656
   * (1+cos (2*π*((be_psiUd k : ℝ)/79228162514264337593543950336)))| ≤ 14500 := by
 have hud : be_psiUd k = k*1237940039285380274899124224 := by
  rw [be_psiUd_def]; exact Nat.shiftLeft_eq k 90
 have hun : be_psiUn k = (k*k+8192-(64*k+256))%4096*19342813113834066795298816 := by
  rw [be_psiUn_def]; exact Nat.shiftLeft_eq _ 84
 have hn : k*k+8192-(64*k+256)+(64*k+256) = k*k+8192 :=
  Nat.sub_add_cancel (by nlinarith)
 have h1 := Nat.mod_add_div (k*k+8192-(64*k+256)) 4096
 have h3 := Nat.mod_lt (k*k+8192-(64*k+256)) (by norm_num : 0 < 4096)
 generalize k*k+8192-(64*k+256) = n at hun hn h1 h3
 refine ⟨⟨2-((n/4096 : ℕ) : ℤ), ?_⟩, hud, fcos_ok _ (by rw [hun]; omega), fcos_ok _ (by rw [hud]; omega)⟩
 rw [hun]
 zify at hn h1
 push_cast
 linear_combination 19342813113834066795298816*h1+19342813113834066795298816*hn
end
section
variable {nx_fcos : ℕ → ℕ}
 {be_fld : Nat → Nat → Nat}
 (be_fld_def : ∀ (T i : Nat), be_fld T i = Nat.land (Nat.shiftRight T (Nat.mul 64 i)) 18446744073709551615)
 {be_psiUn : Nat → Nat}
 (be_psiUn_def : ∀ (k : Nat), be_psiUn k = Nat.shiftLeft (Nat.mod (Nat.sub (Nat.add (Nat.mul k k) 8192) (Nat.add (Nat.mul 64 k) 256)) 4096) 84)
 {be_psiUd : Nat → Nat}
 (be_psiUd_def : ∀ (k : Nat), be_psiUd k = Nat.shiftLeft k 90)
 {be_psiE : Nat → Nat → Nat → Nat}
 (be_psiE_def : ∀ (k A C : Nat), be_psiE k A C = Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (Nat.add (Nat.div (Nat.shiftLeft (Nat.sub 281474976696156 A) 40) (Nat.sub 281474976725156 C)) (Nat.shiftLeft (Nat.succ (Nat.div (Nat.shiftLeft (Nat.sub 281474976725156 A) 40) (Nat.sub 281474976696156 C))) 64)) (Nat.add 549755813888 (Nat.shiftLeft 549755813888 64)) (Nat.beq k 16)) (Nat.add (Nat.div (Nat.shiftLeft (Nat.sub A 281474976725156) 40) (Nat.sub C 281474976696156)) (Nat.shiftLeft (Nat.succ (Nat.div (Nat.shiftLeft (Nat.sub A 281474976696156) 40) (Nat.sub C 281474976725156))) 64)) (Nat.ble (Nat.succ k) 16))
 {be_psiChk : Nat → Nat → Nat → Bool}
 (be_psiChk_def : ∀ (k A C : Nat), be_psiChk k A C = Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (and (Nat.ble (Nat.succ C) 281474976696156) (Nat.ble A 281474976696156)) true (Nat.beq k 16)) (and (Nat.ble 281474976725157 C) (Nat.ble 281474976725156 A)) (Nat.ble (Nat.succ k) 16))
 {be_psiTab : Nat}
 (be_psiTab_def : be_psiTab = Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (Nat.shiftLeft (be_psiE k (nx_fcos (be_psiUn k)) (nx_fcos (be_psiUd k))) (Nat.mul 128 k))) 33)
 {be_psiOK : Bool}
 (be_psiOK_def : be_psiOK = Nat.rec (motive := fun _ => Bool) true (fun k ih => and ih (be_psiChk k (nx_fcos (be_psiUn k)) (nx_fcos (be_psiUd k)))) 33)
 {be_psiIx : Nat → Nat}
 (be_psiIx_def : ∀ (k : Nat), be_psiIx k = Nat.sub k (Nat.mul 2 (Nat.sub k 32)))
 {be_psiL : Nat → Nat → Nat}
 (be_psiL_def : ∀ (T k : Nat), be_psiL T k = be_fld T (Nat.mul 2 (be_psiIx k)))
 {be_psiH : Nat → Nat → Nat}
 (be_psiH_def : ∀ (T k : Nat), be_psiH T k = be_fld T (Nat.succ (Nat.mul 2 (be_psiIx k))))

include be_fld_def be_psiUn_def be_psiUd_def be_psiE_def be_psiChk_def be_psiTab_def be_psiOK_def in
lemma tab_entry
  (fcos_ok : ∀ u : ℕ, u < 79228162514264337593543950336 →
   |(nx_fcos u : ℝ)-281474976710656 *
    (1+Real.cos (2*Real.pi*(u/79228162514264337593543950336)))| ≤ 14500)
  (hok : be_psiOK = true)
  (hfit : ∀ k < 33, be_psiE k (nx_fcos (be_psiUn k)) (nx_fcos (be_psiUd k)) < 2^(128 : ℕ)) {k : ℕ}
  (hk : k ≤ 32) :
  (k ≠ 16 → (be_fld be_psiTab (2*k) : ℝ)/2^(40 : ℕ)
    ≤ cos (2*π*(((k : ℝ)/64)^2-(k : ℝ)/64-1/16))/cos (2*π*((k : ℝ)/64)) ∧
   cos (2*π*(((k : ℝ)/64)^2-(k : ℝ)/64-1/16))/cos (2*π*((k : ℝ)/64))
    ≤ (be_fld be_psiTab (2*k+1) : ℝ)/2^(40 : ℕ)) ∧
  (k = 16 → (be_fld be_psiTab (2*k) : ℝ)/2^(40 : ℕ) ≤ 1/2 ∧
   1/2 ≤ (be_fld be_psiTab (2*k+1) : ℝ)/2^(40 : ℕ)) := by
 have hk' : k < 33 := by omega
 have hc : be_psiChk k (nx_fcos (be_psiUn k)) (nx_fcos (be_psiUd k)) = true :=
  rec_and (fun k => be_psiChk k (nx_fcos (be_psiUn k)) (nx_fcos (be_psiUd k))) 33
   (be_psiOK_def.symm.trans hok) k hk'
 have hT : be_psiTab = ∑ j ∈ range 33, be_psiE j (nx_fcos (be_psiUn j)) (nx_fcos (be_psiUd j))*2^(128*j) :=
  be_psiTab_def.trans (rec_sum (fun k => be_psiE k (nx_fcos (be_psiUn k)) (nx_fcos (be_psiUd k))) 33)
 obtain ⟨⟨j, hun⟩, hud, hA, hC⟩ := tab_args be_psiUn_def be_psiUd_def fcos_ok hk
 obtain ⟨hL, hH⟩ := tab_read be_fld_def (e := fun k => be_psiE k (nx_fcos (be_psiUn k)) (nx_fcos (be_psiUd k)))
  hfit hk'
 rw [hT, hL, hH]
 generalize nx_fcos (be_psiUn k) = A at hc hA ⊢
 generalize nx_fcos (be_psiUd k) = C at hc hC ⊢
 rw [be_psiChk_def] at hc
 have s40 : ∀ x : ℕ, Nat.shiftLeft x 40 = x*1099511627776 := fun x => Nat.shiftLeft_eq x 40
 have s64 : ∀ x : ℕ, Nat.shiftLeft x 64 = x*2^64 := fun x => Nat.shiftLeft_eq x 64
 have cast : ((1099511627776 : ℕ) : ℝ) = 2^(40 : ℕ) := by norm_num
 by_cases h1 : k+1 ≤ 16
 ·
  rw [Nat.ble_eq_true_of_le h1] at hc
  obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp
   (show (Nat.ble 281474976725157 C && Nat.ble 281474976725156 A) = true from hc)
  have c1 : 281474976725157 ≤ C := Nat.le_of_ble_eq_true c1
  have c2 : 281474976725156 ≤ A := Nat.le_of_ble_eq_true c2
  have hE : be_psiE k A C = (A-281474976725156)*1099511627776/(C-281474976696156)
    + ((A-281474976696156)*1099511627776/(C-281474976725156)+1)*2^64 := by
   rw [be_psiE_def, Nat.ble_eq_true_of_le h1]
   simp only [s40, s64]
   rfl
  rw [hE, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2^64)]
  refine ⟨fun _ => ?_, fun h => by omega⟩
  have n1 := Nat.div_mul_le_self ((A-281474976725156)*1099511627776) (C-281474976696156)
  have n2 := Nat.lt_mul_div_succ ((A-281474976696156)*1099511627776)
   (show 0 < C-281474976725156 by omega)
  have n3 := Nat.mod_le ((A-281474976725156)*1099511627776/(C-281474976696156)) (2^64)
  have n4 := Nat.le_add_left ((A-281474976696156)*1099511627776/(C-281474976725156)+1)
   ((A-281474976725156)*1099511627776/(C-281474976696156)/2^64)
  generalize (A-281474976725156)*1099511627776/(C-281474976696156)%2^64 = L at n3 ⊢
  generalize (A-281474976725156)*1099511627776/(C-281474976696156)/2^64
   + ((A-281474976696156)*1099511627776/(C-281474976725156)+1) = H at n4 ⊢
  have m1 : L*(C-281474976696156) ≤ (A-281474976725156)*1099511627776 :=
   (Nat.mul_le_mul_right _ n3).trans n1
  have m2 : (A-281474976696156)*1099511627776 ≤ H*(C-281474976725156) := by
   rw [mul_comm H]; exact n2.le.trans (Nat.mul_le_mul_left _ n4)
  zify [show 281474976696156 ≤ C by omega, show 281474976725156 ≤ C by omega, c2,
   show 281474976696156 ≤ A by omega] at m1 m2
  have r := PsiBound.Psi_grid_int_pos k _ _ j A C L H 1099511627776 hun hud hA hC (by norm_num)
   (show 281474976725156 < C from c1) (by exact_mod_cast m1) (by exact_mod_cast m2)
  rwa [cast] at r
 ·
  have hb : Nat.ble (Nat.succ k) 16 = false := by
   rw [Bool.eq_false_iff]; exact fun h => h1 (Nat.le_of_ble_eq_true h)
  rw [hb] at hc
  by_cases h16 : k = 16
  ·
   subst h16
   have hE : be_psiE 16 A C = 549755813888+549755813888*2^64 := by
    rw [be_psiE_def]; simp only [s64]; rfl
   rw [hE]
   refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
   norm_num
  ·
   have hq : Nat.beq k 16 = false := by
    rw [Bool.eq_false_iff]; exact fun h => h16 (Nat.eq_of_beq_eq_true h)
   rw [hq] at hc
   obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp
    (show (Nat.ble (Nat.succ C) 281474976696156 && Nat.ble A 281474976696156) = true from hc)
   have c1 : C+1 ≤ 281474976696156 := Nat.le_of_ble_eq_true c1
   have c2 : A ≤ 281474976696156 := Nat.le_of_ble_eq_true c2
   have hE : be_psiE k A C = (281474976696156-A)*1099511627776/(281474976725156-C)
     + ((281474976725156-A)*1099511627776/(281474976696156-C)+1)*2^64 := by
    rw [be_psiE_def, hb, hq]
    simp only [s40, s64]
    rfl
   rw [hE, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2^64)]
   refine ⟨fun _ => ?_, fun h => absurd h h16⟩
   have n1 := Nat.div_mul_le_self ((281474976696156-A)*1099511627776) (281474976725156-C)
   have n2 := Nat.lt_mul_div_succ ((281474976725156-A)*1099511627776)
    (show 0 < 281474976696156-C by omega)
   have n3 := Nat.mod_le ((281474976696156-A)*1099511627776/(281474976725156-C)) (2^64)
   have n4 := Nat.le_add_left ((281474976725156-A)*1099511627776/(281474976696156-C)+1)
    ((281474976696156-A)*1099511627776/(281474976725156-C)/2^64)
   generalize (281474976696156-A)*1099511627776/(281474976725156-C)%2^64 = L at n3 ⊢
   generalize (281474976696156-A)*1099511627776/(281474976725156-C)/2^64
    + ((281474976725156-A)*1099511627776/(281474976696156-C)+1) = H at n4 ⊢
   have m1 : L*(281474976725156-C) ≤ (281474976696156-A)*1099511627776 :=
    (Nat.mul_le_mul_right _ n3).trans n1
   have m2 : (281474976725156-A)*1099511627776 ≤ H*(281474976696156-C) := by
    rw [mul_comm H]; exact n2.le.trans (Nat.mul_le_mul_left _ n4)
   zify [show C ≤ 281474976725156 by omega, show C ≤ 281474976696156 by omega, c2,
    show A ≤ 281474976725156 by omega] at m1 m2
   have r := PsiBound.Psi_grid_int_neg k _ _ j A C L H 1099511627776 hun hud hA hC (by norm_num)
    (show C < 281474976696156 from c1) (by push_cast; linarith only [m1])
    (by push_cast; linarith only [m2])
   rwa [cast] at r
include be_fld_def be_psiUn_def be_psiUd_def be_psiE_def be_psiChk_def be_psiTab_def be_psiOK_def be_psiIx_def be_psiL_def be_psiH_def in
theorem psitab_valid
  (fcos_ok : ∀ u : ℕ, u < 79228162514264337593543950336 →
   |(nx_fcos u : ℝ)-281474976710656 *
    (1+Real.cos (2*Real.pi*(u/79228162514264337593543950336)))| ≤ 14500)
  (hok : be_psiOK = true)
  (hfit : ∀ k < 33, be_psiE k (nx_fcos (be_psiUn k)) (nx_fcos (be_psiUd k)) < 2^(128 : ℕ))
  {C : ℝ} {Q : ℕ} (hQ : Q = 16) (hC : C = 4*(Q : ℝ)) :
  ∀ i ≤ 4*Q, (i ≠ Q → i ≠ 3*Q →
    (be_psiL be_psiTab i : ℝ)/2^(40 : ℕ)
     ≤ cos (2*π*(((i : ℝ)/C)^2-((i : ℝ)/C)-1/16))/cos (2*π*((i : ℝ)/C)) ∧
    cos (2*π*(((i : ℝ)/C)^2-((i : ℝ)/C)-1/16))/cos (2*π*((i : ℝ)/C))
     ≤ (be_psiH be_psiTab i : ℝ)/2^(40 : ℕ)) ∧
   (i = Q ∨ i = 3*Q → (be_psiL be_psiTab i : ℝ)/2^(40 : ℕ) ≤ 1/2 ∧
    1/2 ≤ (be_psiH be_psiTab i : ℝ)/2^(40 : ℕ)) := by
 subst hQ
 obtain rfl : C = 64 := by rw [hC]; norm_num
 intro i hi
 rw [be_psiL_def, be_psiH_def, be_psiIx_def]
 by_cases h : i ≤ 32
 ·
  have e : Nat.sub i (Nat.mul 2 (Nat.sub i 32)) = i := by show i-2*(i-32) = i; omega
  rw [e]
  obtain ⟨t1, t2⟩ := tab_entry be_fld_def be_psiUn_def be_psiUd_def be_psiE_def be_psiChk_def
   be_psiTab_def be_psiOK_def fcos_ok hok hfit h
  exact ⟨fun n _ => t1 n, fun q => t2 (q.resolve_right (by omega))⟩
 ·
  have e : Nat.sub i (Nat.mul 2 (Nat.sub i 32)) = 64-i := by show i-2*(i-32) = 64-i; omega
  rw [e]
  obtain ⟨t1, t2⟩ := tab_entry be_fld_def be_psiUn_def be_psiUd_def be_psiE_def be_psiChk_def
   be_psiTab_def be_psiOK_def fcos_ok hok hfit (show 64-i ≤ 32 by omega)
  have ec : ((64-i : ℕ) : ℝ)/64 = 1-(i : ℝ)/64 := by
   rw [Nat.cast_sub (by omega : i ≤ 64)]; norm_num; ring
  rw [ec, PsiBound.Psi_symm] at t1
  exact ⟨fun _ n => t1 (by omega), fun q => t2 (by omega)⟩
end
end BackVal
-- Entry point: what its checks and allowances give.
namespace EntryCov
open Finset
open scoped Real
section
section
variable
 {bb_lsum : ℕ → ℕ → ℕ}
 {bb_mags : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {be_lamOK : Nat → Bool}
 (be_lamOK_def : ∀ (lam : Nat), be_lamOK lam = Nat.rec (motive := fun _ => Bool) true (fun r ih => and ih (Nat.ble (bb_lsum 96 (bb_mags 96 40 57 64 (Nat.succ r))) lam)) 63)
 {be_rho : Nat → Nat → Nat → Nat}
 (be_rho_def : ∀ (c J KM : Nat), be_rho c J KM = (fun x : Nat => Nat.succ (Nat.add (Nat.add (Nat.shiftLeft 1 40) x) (Nat.shiftRight (Nat.mul x x) 40))) (Nat.succ (Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul 46 c) J) 40) (Nat.shiftLeft 1 (Nat.mul 2 KM)))))
theorem pi_sq_lt_ten : π^(2 : ℕ) < 10 := by
 nlinarith only [Real.pi_lt_d2, Real.pi_pos]
lemma fl_lt (a : ℕ) {d : ℕ} (hd : 0 < d) : (a : ℝ)/d < ((a/d : ℕ) : ℝ)+1 := by
 rw [div_lt_iff₀ (by exact_mod_cast hd)]
 have h : (a : ℝ) < d*((a/d : ℕ)+1) := by exact_mod_cast Nat.lt_mul_div_succ a hd
 linarith only [h]
lemma exp_le_quad {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : Real.exp z ≤ 1+z+z^2 := by
 have h := Real.exp_bound' h0 h1 (n := 2) two_pos
 norm_num [sum_range_succ, Nat.factorial] at h
 nlinarith only [h, sq_nonneg z]
include be_rho_def in
theorem rho_sound {c J KM : ℕ} (hx : 46*c*J ≤ 2^(2*KM)) :
  Real.exp (23/10*(2*π/2^KM)^2*c*J/2) ≤ (be_rho c J KM : ℝ)/2^40 := by
 obtain ⟨x, hxd⟩ : ∃ x : ℕ, x = 46*c*J*2^40/2^(2*KM)+1 := ⟨_, rfl⟩
 have e : be_rho c J KM = 2^40+x+x*x/2^40+1 := by
  rw [be_rho_def, hxd]
  show 1<<<40+((46*c*J)<<<40/1<<<(2*KM)+1)
   + (((46*c*J)<<<40/1<<<(2*KM)+1)*((46*c*J)<<<40/1<<<(2*KM)+1))>>>40+1 = _
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul]
 have hM : (0 : ℝ) < 2^(2*KM) := by positivity
 obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 46*(c : ℝ)*J/2^(2*KM) := ⟨_, rfl⟩
 have hz0 : 0 ≤ z := hz ▸ by positivity
 have hz1 : z ≤ 1 := by
  rw [hz, div_le_one hM]; exact_mod_cast hx
 have hy : 23/10*(2*π/2^KM)^2*c*J/2 = π^2/10*z := by
  rw [hz, div_pow, ← pow_mul, mul_comm KM 2]; field_simp; ring
 have h1 := fl_lt (46*c*J*2^40) (by positivity : 0 < 2^(2*KM))
 have h2 := fl_lt (x*x) (by positivity : 0 < 2^40)
 have h3 : z*2^40 < x := by
  have : 46*(c : ℝ)*J*2^40/2^(2*KM) < x := by rw [hxd]; exact_mod_cast h1
  rw [hz, div_mul_eq_mul_div]; exact this
 have h4 := mul_le_mul_of_nonneg_right pi_sq_lt_ten.le hz0
 rw [hy, e, le_div_iff₀ (by positivity)]
 refine (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr (by linarith only [h4])).trans (exp_le_quad hz0 hz1))
  (by positivity)).trans ?_
 push_cast at h2 ⊢
 nlinarith only [h2, h3, hz0]
include be_rho_def in
theorem rho1_sound {J KM : ℕ} {ag ρ : ℝ} (hJM : 2*J ≤ 2^KM) (hKM7 : 7 ≤ KM)
  (hag : ag = 23/10*(2*π/2^KM)^2) (hρ' : ρ = (be_rho 1 J KM : ℝ)/2^40) :
  Real.exp (ag*J/2) ≤ ρ := by
 have h7 : 2^7 ≤ 2^KM := Nat.pow_le_pow_right two_pos hKM7
 have := rho_sound be_rho_def (c := 1) (J := J) (KM := KM) (by rw [two_mul, pow_add]; nlinarith only [hJM, h7])
 rw [hag, hρ']
 convert this using 2
 push_cast; ring
include be_rho_def in
theorem rho57_sound {J KM L : ℕ} {a D ρ : ℝ} (hJM : 2*J ≤ 2^KM) (hJ : 656 ≤ J)
  (ha : a = 23/10*(2*π/2^KM)^2) (hL : L = 57) (hD : D = (J : ℝ)/2)
  (hρ' : ρ = (be_rho 57 J KM : ℝ)/2^40) :
  Real.exp (a*L*D) ≤ ρ := by
 have := rho_sound be_rho_def (c := 57) (J := J) (KM := KM)
  (by rw [two_mul, pow_add]; nlinarith only [hJM, hJ, Nat.mul_le_mul hJM hJM])
 rw [ha, hρ', hL, hD]
 convert this using 2
 push_cast; ring
lemma rec_and {p : ℕ → Bool} : ∀ n : ℕ,
  Nat.rec (motive := fun _ => Bool) true (fun r ih => and ih (p r)) n = true → ∀ r < n, p r = true
 | 0, _, r, hr => absurd hr (Nat.not_lt_zero r)
 | n+1, h, r, hr => by
  have h' : (Nat.rec (motive := fun _ => Bool) true (fun r ih => and ih (p r)) n && p n) = true := h
  rw [Bool.and_eq_true] at h'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h1 | rfl
  ·
   exact rec_and n h'.1 r h1
  ·
   exact h'.2
include be_lamOK_def in
theorem lamOK_sound {lam W FT L RS : ℕ} {Λ : ℝ} (h : be_lamOK lam = true)
  (hW : W = 96) (hFT : FT = 40) (hL : L = 57) (hRS : RS = 64) (hΛ' : Λ = (lam : ℝ)/2^40) :
  ∀ q, 0 < q → q < RS → (bb_lsum W (bb_mags W FT L RS q) : ℝ) ≤ Λ*2^FT := by
 subst hW hFT hL hRS hΛ'
 intro q hq0 hq
 rw [be_lamOK_def] at h
 have h1 : Nat.ble (bb_lsum 96 (bb_mags 96 40 57 64 (Nat.succ (q-1)))) lam = true :=
  rec_and (p := fun r => Nat.ble (bb_lsum 96 (bb_mags 96 40 57 64 (Nat.succ r))) lam) 63 h (q-1) (by omega)
 rw [show Nat.succ (q-1) = q by omega] at h1
 rw [div_mul_cancel₀ _ (by positivity)]
 exact_mod_cast Nat.le_of_ble_eq_true h1
end
section
theorem chord_sound {KM : ℕ} {a eG : ℝ} (ha : a ≤ 23/10*(2*π/2^KM)^2) (heG : eG ≤ 105) :
  ((64 : ℕ) : ℝ)*(2^40*(a/8)+eG)
   ≤ ((Nat.add 6721 (Nat.div (Nat.shiftLeft 12 46) (Nat.shiftLeft 1 (Nat.mul 2 KM))) : ℕ) : ℝ) := by
 have e : Nat.add 6721 (Nat.div (Nat.shiftLeft 12 46) (Nat.shiftLeft 1 (Nat.mul 2 KM)))
   = 6721+12*2^46/4^KM := by
  show 6721+12<<<46/1<<<(2*KM) = _
  rw [Nat.shiftLeft_eq, Nat.one_shiftLeft, pow_mul]; norm_num
 have h4 : (0 : ℝ) < 4^KM := by positivity
 have hfl : ((12*2^46 : ℕ) : ℝ) < 4^KM*(((12*2^46/4^KM : ℕ) : ℝ)+1) := by
  exact_mod_cast Nat.lt_mul_div_succ (12*2^46) (by positivity : 0 < 4^KM)
 have hx : a*4^KM ≤ 46/5*π^2 := by
  have e2 : 23/10*(2*π/2^KM)^2*4^KM = 46/5*π^2 := by
   rw [div_pow, ← pow_mul, mul_comm KM 2, pow_mul]; field_simp; ring
  exact (mul_le_mul_of_nonneg_right ha h4.le).trans e2.le
 rw [e]; push_cast
 have h1 := pi_sq_lt_ten
 have h2 := mul_le_mul_of_nonneg_right heG h4.le
 refine le_of_mul_le_mul_right ?_ h4
 norm_num at hfl ⊢
 nlinarith only [hfl, h1, h2, hx, h4]
theorem hook_hE0 (eA : ℕ) : (2 : ℝ)^(32+40)*(((eA : ℝ)-2^36)/2^72) ≤ (eA : ℝ) := by
 rw [mul_div_cancel₀ _ (by positivity)]; linarith only [(by positivity : (0 : ℝ) < 2^36)]
theorem hook_hE1 (er : ℕ) : (281474976710656 : ℝ)*((er : ℝ)/2^40) ≤ ((Nat.mul 256 er : ℕ) : ℝ) := by
 have e : Nat.mul 256 er = 256*er := rfl
 rw [e]; push_cast; apply le_of_eq; ring
end
section
variable
 {bb_backOK : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → (ℕ → ℕ → Bool → ℕ → Bool) → Bool}
 {bf_c1Of : ℕ → ℕ → ℕ → ℕ → ℕ}
 {bf_c2Of : ℕ → ℕ → ℕ → ℕ → ℕ}
 {bf_c2piOf : ℕ → ℕ → ℕ → ℕ}
 {bf_c3Of : ℕ → ℕ → ℕ → ℕ → ℕ}
 {bf_c4Of : ℕ → ℕ → ℕ → ℕ → ℕ}
 {bf_cgOf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {bf_front : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool}
 {sc_cseeds : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ) × ℕ}
 {be_kkOf : Nat → Nat}
 {be_rlOf : Nat → Nat → Nat}
 {be_plOf : Nat → Nat}
 {be_dTab : Nat → Nat}
 {be_psiTab : Nat}
 {be_ctabOf : Nat → Nat}
 {be_rho : Nat → Nat → Nat → Nat}
 {be_eAbs : Nat → Nat → Nat → Nat}
 {be_er40 : Nat → Nat → Nat → Nat → Nat}
 {be_segTab : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 {be_hook : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Bool}
 {be_etC : Nat}
 {be_tq : Nat → Nat → Nat}
 {be_backE : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Nat → Nat → Bool}
 (be_backE_def : ∀ (ds lam ST N sh j0 J KM plist np posA posB n : Nat) (sA : Bool) (X Y G : Nat), be_backE ds lam ST N sh j0 J KM plist np posA posB n sA X Y G = bb_backOK 96 32 40 40 57 64 ST 6 J X Y G (be_ctabOf ds) (be_segTab N sh j0 J be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM)) (Nat.add 9903520314283042199192993792 (be_eAbs N lam KM)) plist np posA posB n (Nat.beq (Nat.mod N 2) 1) (Nat.beq (Nat.mod N 2) 0) sA (be_hook N sh j0 KM (be_eAbs N lam KM) (be_er40 N lam J KM) G))
 {be_frontE : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool}
 (be_frontE_def : ∀ (tab ds inv2pi ln2 ln2pi N J KM mc : Nat) (k : Nat → Nat → Nat → Bool), be_frontE tab ds inv2pi ln2 ln2pi N J KM mc k = Prod.rec (motive := fun _ => Bool) (fun xy GR => Prod.rec (motive := fun _ => Bool) (fun X0 Y0 => bf_front 96 40 40 50 40 31 50 40 42 32 0 78 18 30 52 46 48 40 30 26 6 11 6 ds be_etC (be_tq inv2pi 0) (be_tq inv2pi 1) (be_tq inv2pi 2) (be_tq inv2pi 3) X0 Y0 GR N J KM (bf_c1Of inv2pi 112 8 1180591620717411303424) (bf_c2Of inv2pi mc 112 8) (bf_c3Of inv2pi mc 112 8) (bf_c4Of inv2pi mc 112 8) (be_rlOf (bf_c4Of inv2pi mc 112 8) J) (be_plOf J) (bf_c2piOf inv2pi 52 30) (bf_cgOf inv2pi 23 10 46 30 KM) 12 36 k) xy) (sc_cseeds tab ds inv2pi ln2 ln2pi mc 112 8 N 40 (be_kkOf mc) 14 1180591620717411303424))
include be_frontE_def in
theorem frontE_front {tab ds inv2pi ln2 ln2pi N J KM mc : ℕ} {k : Nat → Nat → Nat → Bool}
  (h : be_frontE tab ds inv2pi ln2 ln2pi N J KM mc k = true) :
  bf_front 96 40 40 50 40 31 50 40 42 32 0 78 18 30 52 46 48 40 30 26 6 11 6
   ds be_etC (be_tq inv2pi 0) (be_tq inv2pi 1) (be_tq inv2pi 2) (be_tq inv2pi 3)
   (sc_cseeds tab ds inv2pi ln2 ln2pi mc 112 8 N 40 (be_kkOf mc) 14 1180591620717411303424).1.1
   (sc_cseeds tab ds inv2pi ln2 ln2pi mc 112 8 N 40 (be_kkOf mc) 14 1180591620717411303424).1.2
   (sc_cseeds tab ds inv2pi ln2 ln2pi mc 112 8 N 40 (be_kkOf mc) 14 1180591620717411303424).2 N J KM
   (bf_c1Of inv2pi 112 8 1180591620717411303424) (bf_c2Of inv2pi mc 112 8) (bf_c3Of inv2pi mc 112 8)
   (bf_c4Of inv2pi mc 112 8) (be_rlOf (bf_c4Of inv2pi mc 112 8) J) (be_plOf J)
   (bf_c2piOf inv2pi 52 30) (bf_cgOf inv2pi 23 10 46 30 KM) 12 36 k = true := by
 rw [be_frontE_def] at h
 exact h
include be_backE_def in
theorem backE_backOK {ds lam ST N sh j0 J KM plist np posA posB n X Y G : ℕ} {sA : Bool}
  (h : be_backE ds lam ST N sh j0 J KM plist np posA posB n sA X Y G = true) :
  bb_backOK 96 32 40 40 57 64 ST 6 J X Y G (be_ctabOf ds)
   (be_segTab N sh j0 J be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM))
   (Nat.add 9903520314283042199192993792 (be_eAbs N lam KM)) plist np posA posB n
   (Nat.beq (Nat.mod N 2) 1) (Nat.beq (Nat.mod N 2) 0) sA
   (be_hook N sh j0 KM (be_eAbs N lam KM) (be_er40 N lam J KM) G) = true := by
 rw [be_backE_def] at h
 exact h
end
section
variable
 {be_isqFrom : Nat → Nat → Nat → Nat}
 (be_isqFrom_def : ∀ (c q g : Nat), be_isqFrom c q g = (fun x : Nat => Bool.rec (motive := fun _ => Nat) (Nat.sub x 1) x (Nat.ble (Nat.mul x x) q)) (Nat.rec (motive := fun _ => Nat) g (fun _ x => Nat.div (Nat.add x (Nat.div q x)) 2) c))
 {be_isq : Nat → Nat}
 (be_isq_def : ∀ (q : Nat), be_isq q = be_isqFrom 7 q (Nat.shiftLeft 2 (Nat.div (Nat.log2 q) 2)))
 {be_sqUp : Nat → Nat}
 (be_sqUp_def : ∀ (N : Nat), be_sqUp N = Nat.succ (be_isq N))
 {be_eaF : Nat → Nat → Nat}
 (be_eaF_def : ∀ (N KM : Nat), be_eaF N KM = Nat.add (Nat.add (Nat.mul (Nat.mul 2 (be_sqUp N)) 8600000000000) (Nat.div (Nat.mul (Nat.mul (Nat.shiftLeft 1 (Nat.sub KM 1)) 51) (Nat.add 4294967296 (Nat.shiftLeft (Nat.add KM 2) 22))) 32)) (Nat.add (Nat.mul N 40000000000) 2199023255552))
 {be_eAbs : Nat → Nat → Nat → Nat}
 (be_eAbs_def : ∀ (N lam KM : Nat), be_eAbs N lam KM = Nat.add (Nat.succ (Nat.shiftRight (Nat.mul (Nat.add lam 513) (be_eaF N KM)) 40)) 68719476736)
lemma isqFrom_le {q g m : ℕ} (hq : q ≤ m) (hg : g ≤ m) (c : ℕ) :
  (fun x : Nat => Bool.rec (motive := fun _ => Nat) (Nat.sub x 1) x (Nat.ble (Nat.mul x x) q))
   (Nat.rec (motive := fun _ => Nat) g (fun _ x => Nat.div (Nat.add x (Nat.div q x)) 2) c) ≤ m := by
 have hx : Nat.rec (motive := fun _ => Nat) g (fun _ x => Nat.div (Nat.add x (Nat.div q x)) 2) c ≤ m := by
  induction c with
  | zero => exact hg
  | succ c ih =>
   show (_+q/_)/2 ≤ m
   have := Nat.div_le_self q (Nat.rec (motive := fun _ => Nat) g (fun _ x => Nat.div (Nat.add x (Nat.div q x)) 2) c)
   omega
 revert hx
 generalize Nat.rec (motive := fun _ => Nat) g (fun _ x => Nat.div (Nat.add x (Nat.div q x)) 2) c = x
 intro hx
 show Bool.rec (motive := fun _ => Nat) (x-1) x (Nat.ble (x*x) q) ≤ m
 cases Nat.ble (x*x) q
 ·
  show x-1 ≤ m; omega
 ·
  exact hx
include be_isqFrom_def be_isq_def be_sqUp_def be_eaF_def be_eAbs_def in
theorem eAbs_fit {N lam KM OFF Bm W : ℕ} (hN : N ≤ 1545) (hKM : KM ≤ 18) (hlam : lam ≤ 2^(42 : ℕ))
  (hOFF : OFF = Nat.add 9903520314283042199192993792 (be_eAbs N lam KM)) (hBm : Bm = 2^(70 : ℕ))
  (hW : W = 96) :
  Bm ≤ OFF ∧ OFF+Bm ≤ 2^(W-2) := by
 have hl : N.log2 ≤ 10 := by
  rcases Nat.eq_zero_or_pos N with rfl | h0
  ·
   simp
  ·
   exact Nat.lt_succ_iff.mp ((Nat.log2_lt h0.ne').mpr (by omega))
 have hg : Nat.shiftLeft 2 (Nat.div (Nat.log2 N) 2) ≤ 1545 := by
  show 2<<<(N.log2/2) ≤ 1545
  rw [Nat.shiftLeft_eq]
  have := Nat.pow_le_pow_right (two_pos : 0 < 2) (show N.log2/2 ≤ 5 by omega)
  omega
 have hs : be_sqUp N ≤ 1546 := by
  rw [be_sqUp_def, be_isq_def, be_isqFrom_def]
  exact Nat.succ_le_succ (isqFrom_le hN hg 7)
 obtain ⟨t, ht⟩ : ∃ t, t = 1<<<(KM-1)*51*(4294967296+(KM+2)<<<22)/32 := ⟨_, rfl⟩
 have ht' : t ≤ 914800000000000 := by
  rw [ht, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
  have h1 := Nat.pow_le_pow_right (two_pos : 0 < 2) (show KM-1 ≤ 17 by omega)
  exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl)
   (Nat.add_le_add le_rfl (Nat.mul_le_mul (show KM+2 ≤ 20 by omega) le_rfl)))).trans (by norm_num)
 have e : be_eaF N KM = 2*be_sqUp N*8600000000000+t+(N*40000000000+2199023255552) := by
  rw [be_eaF_def, ht]; rfl
 have hF : be_eaF N KM ≤ 2^55 := by rw [e]; norm_num; omega
 have e2 : be_eAbs N lam KM = (lam+513)*be_eaF N KM/2^40+1+68719476736 := by
  rw [be_eAbs_def, ← Nat.shiftRight_eq_div_pow]; rfl
 have hA : be_eAbs N lam KM ≤ 2^58 := by
  rw [e2]
  have := Nat.div_le_div_right (c := 2^40) (Nat.mul_le_mul (Nat.add_le_add_right hlam 513) hF)
  norm_num at this ⊢; omega
 subst hOFF hBm hW
 show 2^70 ≤ 9903520314283042199192993792+be_eAbs N lam KM
  ∧ 9903520314283042199192993792+be_eAbs N lam KM+2^70 ≤ 2^(96-2)
 norm_num at hA ⊢; omega
end
section
variable
 {be_fIdx : Nat → Nat → Nat → Nat}
 (be_fIdx_def : ∀ (p n sh : Nat), be_fIdx p n sh = Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul 2048 p) (Nat.mul n n)) 699999999999999999999) (Nat.mul sh 400000000000000000000)) 700000000000000000000)
 {be_fA : Nat → Nat → Nat}
 (be_fA_def : ∀ (N sh : Nat), be_fA N sh = be_fIdx 314159265358979323847 N sh)
 {be_fB : Nat → Nat → Nat}
 (be_fB_def : ∀ (N sh : Nat), be_fB N sh = be_fIdx 314159265358979323846 (Nat.succ N) sh)
 {be_j0Of : Nat → Nat → Nat}
 (be_j0Of_def : ∀ (N sh : Nat), be_j0Of N sh = Nat.sub (Nat.div (be_fA N sh) 64) 56)
 {be_jOf : Nat → Nat → Nat}
 (be_jOf_def : ∀ (N sh : Nat), be_jOf N sh = Nat.mul 2 (Nat.div (Nat.sub (Nat.add (Nat.div (Nat.sub (be_fB N sh) 1) 64) 59) (be_j0Of N sh)) 2))
 {be_posOf : Nat → Nat}
 (be_posOf_def : ∀ (f : Nat), be_posOf f = Nat.add (Nat.mul (Nat.div f 64) 96) (Nat.mod f 64))
 {be_rangeOK : Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (be_rangeOK_def : ∀ (N sh j0 posA posB n : Nat), be_rangeOK N sh j0 posA posB n = and (and (Nat.ble (be_posOf (Nat.sub (be_fA N sh) (Nat.mul 64 j0))) posA) (Nat.ble posB (be_posOf (Nat.sub (Nat.sub (be_fB N sh) 1) (Nat.mul 64 j0))))) (and (and (Nat.ble posA posB) (Nat.ble 1 n)) (and (Nat.ble (Nat.succ (Nat.mod posA 96)) 64) (Nat.ble (Nat.succ (Nat.mod posB 96)) 64))))
lemma pos_le {K p : ℕ} (h : K/64*96+K%64 ≤ p) (hp : p%96 < 64) : K ≤ p/96*64+p%96 := by
 rcases Nat.lt_or_ge (K/64) (p/96) with c | c <;> omega
lemma le_pos {G p : ℕ} (h : p ≤ G/64*96+G%64) (hp : p%96 < 64) : p/96*64+p%96 ≤ G := by
 rcases Nat.lt_or_ge (p/96) (G/64) with c | c <;> omega
include be_fIdx_def be_fA_def be_fB_def be_posOf_def be_rangeOK_def in
theorem range_sound {N sh j0 posA posB n : ℕ} (hsh : sh ≤ 6) (hN : 40 ≤ N) (hN' : N ≤ 1545)
  (hj0 : 64*j0 ≤ be_fA N sh) (h : be_rangeOK N sh j0 posA posB n = true) :
  posA ≤ posB ∧ 0 < n ∧ posA%96 < 64 ∧ posB%96 < 64 ∧
  2*(314159265358979323847/100000000000000000000 : ℝ)*(N : ℝ)^2
    ≤ ((112*j0+sh : ℕ) : ℝ)/256+7/1024*((posA/96*64+posA%96 : ℕ) : ℝ) ∧
  ((112*j0+sh : ℕ) : ℝ)/256+7/1024*((posB/96*64+posB%96 : ℕ) : ℝ)
    < 2*(314159265358979323846/100000000000000000000 : ℝ)*((N : ℝ)+1)^2 := by
 rw [be_rangeOK_def, be_posOf_def, be_posOf_def, be_fB_def, be_fA_def, be_fIdx_def, be_fIdx_def] at h
 rw [be_fA_def, be_fIdx_def] at hj0
 have hd : ∀ x y : ℕ, Nat.div x y = x/y := fun _ _ => rfl
 have hm : ∀ x y : ℕ, Nat.mod x y = x%y := fun _ _ => rfl
 simp only [Bool.and_eq_true, Nat.ble_eq, hd, hm, Nat.sub_eq, Nat.add_eq, Nat.mul_eq,
  Nat.succ_eq_add_one] at h hj0
 obtain ⟨⟨hA, hB⟩, ⟨hAB, hn⟩, hA', hB'⟩ := h
 have hA := pos_le hA hA'
 have hB := le_pos hB hB'
 obtain ⟨FA, hFA⟩ : ∃ FA : ℕ, FA = posA/96*64+posA%96 := ⟨_, rfl⟩
 obtain ⟨FB, hFB⟩ : ∃ FB : ℕ, FB = posB/96*64+posB%96 := ⟨_, rfl⟩
 rw [← hFA] at hA
 rw [← hFB] at hB
 rw [← hFA, ← hFB]
 have key : 2048*314159265358979323847*(N*N) ≤ (7*(64*j0+FA)+4*sh)*10^(20 : ℕ) ∧
   (7*(64*j0+FB)+4*sh)*10^(20 : ℕ) < 2048*314159265358979323846*((N+1)*(N+1)) := by
  have h1 : 1 ≤ N*N := by nlinarith only [hN]
  have h2 : N*N ≤ 1545*N := Nat.mul_le_mul_right N hN'
  have h3 : (N+1)*(N+1) = N*N+2*N+1 := by ring
  rw [h3] at hB ⊢
  generalize N*N = a at *
  omega
 have k1 : (2048*314159265358979323847*((N : ℝ)*N) : ℝ)
   ≤ (7*(64*(j0 : ℝ)+FA)+4*sh)*10^(20 : ℕ) := by exact_mod_cast key.1
 have k2 : (7*(64*(j0 : ℝ)+FB)+4*sh)*10^(20 : ℕ)
   < (2048*314159265358979323846*(((N : ℝ)+1)*(N+1)) : ℝ) := by exact_mod_cast key.2
 refine ⟨hAB, hn, hA', hB', ?_, ?_⟩ <;> · push_cast; norm_num at k1 k2 ⊢; linarith only [k1, k2]
include be_j0Of_def in
theorem j0Of_le (N sh : ℕ) : 64*be_j0Of N sh ≤ be_fA N sh := by
 rw [be_j0Of_def]
 have hd : ∀ x y : ℕ, Nat.div x y = x/y := fun _ _ => rfl
 simp only [hd, Nat.sub_eq]
 omega
theorem c4_size {N J c4 : ℕ} {tc H : ℝ} (hN : 40 ≤ N) (hN' : N ≤ 1545) (hH : H = 7/16)
  (htc : 2*π*(N : ℝ)^2 ≤ tc)
  (hJH : (J : ℝ)*H ≤ 2*π*(2*(N : ℝ)+1)+52)
  (hc4 : (c4 : ℝ)/2^128 ≤ (1/tc^3+1/(2*tc^5))*H^4/24/(2*π)
   + (1/tc^3+1/(2*tc^5))*H^4/24/2^70+3/2^128) :
  c4*(J/2)^4 < 2^(114 : ℕ) := by
 have hNr : (40 : ℝ) ≤ N := by exact_mod_cast hN
 have hNr' : (N : ℝ) ≤ 1545 := by exact_mod_cast hN'
 have hp := Real.pi_gt_three
 have hp' := Real.pi_lt_d2
 obtain ⟨x, hx⟩ : ∃ x : ℝ, x = N := ⟨_, rfl⟩
 rw [← hx] at hNr hNr' htc hJH
 obtain ⟨p, hpd⟩ : ∃ p : ℝ, p = 2*π*x^2 := ⟨_, rfl⟩
 rw [← hpd] at htc
 have hx2 : (1600 : ℝ) ≤ x^2 := by nlinarith only [hNr]
 have hp0 : 9600 ≤ p := by rw [hpd]; nlinarith only [hp, hx2]
 have ht0 : 0 < tc := by linarith only [htc, hp0]
 have s1 : 1/tc^3 ≤ 1/p^3 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith only [hp0]) htc 3)
 have s2 : 1/(2*tc^5) ≤ 1/10^6*(1/p^3) := by
  rw [one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h5 : p^5 ≤ tc^5 := pow_le_pow_left₀ (by linarith only [hp0]) htc 5
  have h6 : (10 : ℝ)^6 ≤ 2*p^2 := by nlinarith only [hp0]
  have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ p^3)
  linarith only [h5, h7, (by ring : 2*p^2*p^3 = 2*p^5)]
 have s3 : (1 : ℝ)/2^70 ≤ 1/10^6*(1/(2*π)) := by
  rw [one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  norm_num; linarith only [hp']
 have hc : (c4 : ℝ) ≤ 2^128*((1+1/10^6)^2*((7/16)^4/24)
   * (1/p^3*(1/(2*π))))+3 := by
  have h := mul_le_mul (show 1/tc^3+1/(2*tc^5) ≤ (1+1/10^6)*(1/p^3) by
   linarith only [s1, s2]) (show 1/(2*π)+1/2^70 ≤ (1+1/10^6)*(1/(2*π)) by
   linarith only [s3]) (by positivity) (by positivity)
  rw [show (1/tc^3+1/(2*tc^5))*H^4/24/(2*π)
    + (1/tc^3+1/(2*tc^5))*H^4/24/2^70
    = (1/tc^3+1/(2*tc^5))*(1/(2*π)+1/2^70)*((7/16)^4/24) by
   rw [hH]; ring, div_le_iff₀ (by positivity)] at hc4
  linarith only [hc4, mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (7/16)^4/24)]
 have hm : ((J/2 : ℕ) : ℝ) ≤ 538/105*(π*x) := by
  have h1 : ((J/2 : ℕ) : ℝ) ≤ (J : ℝ)/2 := Nat.cast_div_le
  rw [hH] at hJH
  linarith only [hp, hJH, h1, mul_le_mul_of_nonneg_left hNr Real.pi_pos.le]
 have hm4 : ((J/2 : ℕ) : ℝ)^4 ≤ (538/105*(π*x))^4 :=
  pow_le_pow_left₀ (Nat.cast_nonneg _) hm 4
 have hfin : (c4 : ℝ)*((J/2 : ℕ) : ℝ)^4 < 2^114 := by
  calc
   (c4 : ℝ)*((J/2 : ℕ) : ℝ)^4 ≤ _ := mul_le_mul hc hm4 (by positivity) (by positivity)
   _ = 2^128*((1+1/10^6)^2*((7/16)^4/24)*(538/105)^4/16)*(1/x^2)
      + 3*(538/105)^4*(π^4*x^4) := by
     rw [hpd]; field_simp; ring
   _ < 2^114 := by
     have u1 : 1/x^2 ≤ 1/1600 := one_div_le_one_div_of_le (by norm_num) hx2
     have u2 : π^4*x^4 ≤ 3.15^4*1545^4 :=
      mul_le_mul (pow_le_pow_left₀ (by linarith only [hp]) hp'.le 4) (pow_le_pow_left₀ (by linarith only [hx]) hNr' 4)
       (by positivity) (by positivity)
     norm_num at u1 u2 ⊢
     linarith only [u1, u2]
 exact_mod_cast hfin
include be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def in
lemma geom_nat {N sh : ℕ} (hN : 2 ≤ N) (hN' : N ≤ 2048) (hsh : sh ≤ 6) :
  64*be_j0Of N sh ≤ be_fA N sh ∧ 2 ∣ be_jOf N sh ∧
  2048*314159265358979323847*(N*N) ≤ (448*be_j0Of N sh+4*sh+25529)*10^(20 : ℕ) ∧
  (448*be_j0Of N sh+4*sh+25081)*10^(20 : ℕ) < 2048*314159265358979323847*(N*N) ∧
  2048*314159265358979323846*((N+1)*(N+1))+25536*10^(20 : ℕ)
   ≤ (448*(be_j0Of N sh+be_jOf N sh)+4*sh)*10^(20 : ℕ) ∧
  (448*(be_j0Of N sh+be_jOf N sh)+4*sh)*10^(20 : ℕ)
   < 2048*314159265358979323846*((N+1)*(N+1))+26432*10^(20 : ℕ) := by
 rw [be_jOf_def, be_j0Of_def, be_fB_def, be_fA_def, be_fIdx_def, be_fIdx_def]
 have hd : ∀ x y : ℕ, Nat.div x y = x/y := fun _ _ => rfl
 simp only [hd, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one]
 have h4 : 4 ≤ N*N := by nlinarith
 have hXY : N*N ≤ (N+1)*(N+1) := by nlinarith
 have hYX : 314159265358979323847*(N*N) ≤ 314159265358979323846*((N+1)*(N+1)) := by nlinarith
 generalize N*N = a at *
 generalize (N+1)*(N+1) = b at *
 omega
include be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def in
lemma geom_real {N sh : ℕ} (hN : 2 ≤ N) (hN' : N ≤ 2048) (hsh : sh ≤ 6) {T0 : ℝ}
  (hT0 : T0 = ((112*be_j0Of N sh+sh : ℕ) : ℝ)/256) :
  2*π*(N : ℝ)^2-2494/100 ≤ T0 ∧ T0 ≤ 2*π*(N : ℝ)^2-2449/100 ∧
  2*π*((N : ℝ)+1)^2+2493/100 ≤ T0+(be_jOf N sh : ℝ)*(7/16) ∧
  T0+(be_jOf N sh : ℝ)*(7/16) ≤ 2*π*((N : ℝ)+1)^2+2582/100 := by
 obtain ⟨-, -, h3, h4, h5, h6⟩ := geom_nat be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def hN hN' hsh
 have h3' : (2048*314159265358979323847*((N : ℝ)*N) : ℝ)
   ≤ (448*(be_j0Of N sh : ℝ)+4*sh+25529)*10^(20 : ℕ) := by exact_mod_cast h3
 have h4' : (448*(be_j0Of N sh : ℝ)+4*sh+25081)*10^(20 : ℕ)
   < (2048*314159265358979323847*((N : ℝ)*N) : ℝ) := by exact_mod_cast h4
 have h5' : (2048*314159265358979323846*(((N : ℝ)+1)*(N+1))+25536*10^(20 : ℕ) : ℝ)
   ≤ (448*((be_j0Of N sh : ℝ)+be_jOf N sh)+4*sh)*10^(20 : ℕ) := by exact_mod_cast h5
 have h6' : (448*((be_j0Of N sh : ℝ)+be_jOf N sh)+4*sh)*10^(20 : ℕ)
   < (2048*314159265358979323846*(((N : ℝ)+1)*(N+1))+26432*10^(20 : ℕ) : ℝ) := by
  exact_mod_cast h6
 have hlo := Real.pi_gt_d20
 have hhi := Real.pi_lt_d20
 have hn0 : (0 : ℝ) ≤ (N : ℝ)*N := by positivity
 have hn1 : (0 : ℝ) ≤ ((N : ℝ)+1)*(N+1) := by positivity
 have hnn : (N : ℝ)*N ≤ 4194304 := by
  have : (N : ℝ) ≤ 2048 := by exact_mod_cast hN'
  nlinarith only [this]
 have hnn1 : ((N : ℝ)+1)*(N+1) ≤ 4198401 := by
  have : (N : ℝ) ≤ 2048 := by exact_mod_cast hN'
  nlinarith only [this]
 have a1 := mul_le_mul_of_nonneg_right hhi.le hn0
 have a2 := mul_le_mul_of_nonneg_right hlo.le hn0
 have a3 := mul_le_mul_of_nonneg_right hhi.le hn1
 have a4 := mul_le_mul_of_nonneg_right hlo.le hn1
 rw [hT0]
 push_cast
 norm_num at h3' h4' h5' h6' a1 a2 a3 a4 ⊢
 refine ⟨by linarith only [h3', a1], by linarith only [hnn1, h4', a2], by linarith only [hnn1, h5', a3], by linarith only [h6', a4]⟩
lemma edge_lower {N : ℕ} (hN : 40 ≤ N) {T0 : ℝ}
  (h1 : 2*π*(N : ℝ)^2-2494/100 ≤ T0) :
  626/100*(N : ℝ)^2 ≤ T0 ∧
  -(1/(N : ℝ)^2) ≤ 7/16*(Real.log (T0/(2*π))/2-1/(48*T0^2)-Real.log N) := by
 have hNr : (40 : ℝ) ≤ N := by exact_mod_cast hN
 have hp := Real.pi_gt_d2
 have hn2 : (1600 : ℝ) ≤ (N : ℝ)^2 := by nlinarith only [hNr]
 have h6' : 626/100*(N : ℝ)^2 ≤ T0 := by nlinarith only [h1, hNr, hp]
 have h6 : 6*(N : ℝ)^2 ≤ T0 := by nlinarith only [h6']
 refine ⟨h6', ?_⟩
 have hT : 0 < T0 := by linarith only [hn2, h6']
 have hx : 0 < T0/(2*π*(N : ℝ)^2) := by positivity
 have hl := Real.one_sub_inv_le_log_of_pos hx
 have e : Real.log (T0/(2*π*(N : ℝ)^2)) = Real.log (T0/(2*π))-2*Real.log N := by
  rw [← div_div, Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
 have hu : 0 < 1/(N : ℝ)^2 := by positivity
 have hinv : (T0/(2*π*(N : ℝ)^2))⁻¹ ≤ 1+2494/600*(1/(N : ℝ)^2) := by
  rw [inv_div, div_le_iff₀ hT]
  have h7 : 2494/100 ≤ 2494/600*(1/(N : ℝ)^2)*T0 := by
   have : 2494/600*(1/(N : ℝ)^2)*T0 = 2494/600*(T0/(N : ℝ)^2) := by ring
   rw [this]
   have : 6 ≤ T0/(N : ℝ)^2 := by rw [le_div_iff₀ (by positivity)]; exact h6
   linarith only [this]
  linarith only [h1, h7]
 have hq : 1/(48*T0^2) ≤ 1/1000*(1/(N : ℝ)^2) := by
  rw [one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith only [hn2, h6']
 rw [e] at hl
 linarith only [hl, hu, hinv, hq]
lemma edge_upper {N : ℕ} (hN : 40 ≤ N) {E : ℝ} (h0 : 0 < E)
  (h1 : E ≤ 2*π*((N : ℝ)+1)^2+2582/100) :
  7/16*(Real.log (E/(2*π))/2) ≤ 7/16*Real.log ((N : ℝ)+1)+1/(N : ℝ)^2 := by
 have hNr : (40 : ℝ) ≤ N := by exact_mod_cast hN
 have hp := Real.pi_gt_three
 have hx : 0 < E/(2*π*((N : ℝ)+1)^2) := by positivity
 have hl := Real.log_le_sub_one_of_pos hx
 have hu : 0 < 1/(N : ℝ)^2 := by positivity
 have e : Real.log (E/(2*π*((N : ℝ)+1)^2))
   = Real.log (E/(2*π))-2*Real.log ((N : ℝ)+1) := by
  rw [← div_div, Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
 have hq : E/(2*π*((N : ℝ)+1)^2) ≤ 1+2582/600*(1/(N : ℝ)^2) := by
  rw [div_le_iff₀ (by positivity)]
  have h8 : 2582/100 ≤ 2582/600*(1/(N : ℝ)^2)*(2*π*((N : ℝ)+1)^2) := by
   have : 2582/600*(1/(N : ℝ)^2)*(2*π*((N : ℝ)+1)^2)
     = 2582/600*(2*π*((N : ℝ)+1)^2/(N : ℝ)^2) := by ring
   rw [this]
   have : 6 ≤ 2*π*((N : ℝ)+1)^2/(N : ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
   linarith
  linarith
 rw [e] at hl
 linarith
lemma inv_bounds {N : ℕ} (hN : 40 ≤ N) {T0 : ℝ} (h6 : 626/100*(N : ℝ)^2 ≤ T0) :
  (7/16 : ℝ)^2*(1/(2*T0)+1/(24*T0^3))/2 ≤ 1/(128*(N : ℝ)^2) ∧
  (7/16 : ℝ)^3*(1/(2*T0^2)+1/(8*T0^4))/6 ≤ 1/(5000*(N : ℝ)^4) ∧
  (((57 : ℕ) : ℝ)*(7/16))^4*(1/(24*T0^3)+1/(48*T0^5)) ≤ 66/(N : ℝ)^6 := by
 have hNr : (40 : ℝ) ≤ N := by exact_mod_cast hN
 have hn2 : (1600 : ℝ) ≤ (N : ℝ)^2 := by nlinarith only [hNr]
 have hT : 0 < T0 := by nlinarith only [h6, hn2]
 obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1/(N : ℝ)^2 := ⟨_, rfl⟩
 obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 1/T0 := ⟨_, rfl⟩
 have hu0 : 0 < u := by rw [hu]; positivity
 have hv0 : 0 < v := by rw [hv]; positivity
 have hu1 : u ≤ 1/1600 := by rw [hu]; exact one_div_le_one_div_of_le (by norm_num) hn2
 have hvu : v ≤ u*(100/626) := by
  rw [hv, hu, one_div_mul_eq_div, div_le_div_iff₀ hT (by positivity)]; linarith only [h6]
 have e1 : 1/(2*T0) = v/2 := by rw [hv]; field_simp
 have e2 : 1/(24*T0^3) = v^3/24 := by rw [hv]; field_simp
 have e3 : 1/(2*T0^2) = v^2/2 := by rw [hv]; field_simp
 have e4 : 1/(8*T0^4) = v^4/8 := by rw [hv]; field_simp
 have e5 : 1/(48*T0^5) = v^5/48 := by rw [hv]; field_simp
 have e6 : 1/(128*(N : ℝ)^2) = u/128 := by rw [hu]; field_simp
 have e7 : 1/(5000*(N : ℝ)^4) = u^2/5000 := by rw [hu]; field_simp
 have e8 : 66/(N : ℝ)^6 = 66*u^3 := by rw [hu]; field_simp
 have hv1 : v ≤ 1/9600 := by linarith only [hu1, hvu]
 have hv2 : v^2 ≤ u^2*(100/626)^2 := by
  have : v^2 ≤ (u*(100/626))^2 := pow_le_pow_left₀ hv0.le hvu 2
  linarith only [this, (by ring : (u*(100/626))^2 = u^2*(100/626)^2)]
 have hv3 : v^3 ≤ u^3*(100/626)^3 := by
  have : v^3 ≤ (u*(100/626))^3 := pow_le_pow_left₀ hv0.le hvu 3
  linarith only [this, (by ring : (u*(100/626))^3 = u^3*(100/626)^3)]
 have hv3' : v^3 ≤ v/1000 := by nlinarith only [hv0, hu1, hvu, mul_pos hv0 hv0]
 have hv4 : v^4 ≤ v^2/1000 := by nlinarith only [hv0, hv3', mul_pos hv0 hv0]
 have hv5 : v^5 ≤ v^3/1000 := by nlinarith only [hv3', mul_pos hv0 (mul_pos hv0 hv0)]
 rw [e1, e2, e3, e4, e5, e6, e7, e8]
 have hu2 : 0 < u^2 := by positivity
 have hu3 : 0 < u^3 := by positivity
 refine ⟨by norm_num; linarith only [hv0, hvu, hv3'], by norm_num; linarith only [hv2, hv4, hu2], by norm_num; linarith only [hv3, hv5, hu3]⟩
include be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def in
theorem geom_all {N sh J mc : ℕ} {T0 tc : ℝ} (hN : 40 ≤ N) (hN' : N ≤ 2048) (hsh : sh ≤ 6)
  (hJ : J = be_jOf N sh) (hmc : mc = (be_j0Of N sh+J/2)*112+sh)
  (hT0 : T0 = ((112*be_j0Of N sh+sh : ℕ) : ℝ)/256) (htc : tc = (mc : ℝ)/2^8) :
  64*be_j0Of N sh ≤ be_fA N sh ∧ 2 ∣ J ∧ tc = T0+(J : ℝ)/2*(7/16) ∧
  2*π*(N : ℝ)^2-2494/100 ≤ T0 ∧ T0 ≤ 2*π*(N : ℝ)^2-2449/100 ∧
  2*π*((N : ℝ)+1)^2+2493/100 ≤ T0+(J : ℝ)*(7/16) ∧
  T0+(J : ℝ)*(7/16) ≤ 2*π*((N : ℝ)+1)^2+2582/100 ∧
  626/100*(N : ℝ)^2 ≤ T0 ∧ 2*π*(N : ℝ)^2 ≤ tc ∧ tc ≤ 2*π*((N : ℝ)+1)^2 ∧
  28*N+127 ≤ J ∧ J ≤ 29*N+131 := by
 have h2 : 2 ≤ N := by omega
 obtain ⟨g1, g2, -⟩ := geom_nat be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def h2 hN' hsh
 obtain ⟨r1, r2, r3, r4⟩ := geom_real be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def h2 hN' hsh hT0
 rw [← hJ] at g2 r3 r4
 have hNr : (40 : ℝ) ≤ N := by exact_mod_cast hN
 have hp := Real.pi_gt_d2
 have hp' := Real.pi_lt_d2
 have hn2 : (1600 : ℝ) ≤ (N : ℝ)^2 := by nlinarith only [hNr]
 have htc' : tc = T0+(J : ℝ)/2*(7/16) := by
  have hd : ((J/2 : ℕ) : ℝ) = (J : ℝ)/2 := Nat.cast_div g2 (by norm_num)
  rw [htc, hT0, hmc]; push_cast; rw [hd]; ring
 have hJ1 : (28 : ℝ)*N+127 ≤ J := by nlinarith only [r2, r3, hp]
 have hJ2 : (J : ℝ) ≤ 29*N+131 := by nlinarith only [r1, r4, hp']
 refine ⟨g1, g2, htc', r1, r2, r3, r4, by nlinarith only [r3, hNr, hp, hJ2], by rw [htc']; nlinarith only [r3, hp, hJ2], by rw [htc']; nlinarith only [r2, r4, hNr, hp],
  by exact_mod_cast hJ1, by exact_mod_cast hJ2⟩
include be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def in
theorem geometry_refine_of {N sh J L : ℕ} {T0 H c B0 D c2 c3 δ : ℝ}
  (hN : 40 ≤ N) (hN' : N ≤ 2048) (hsh : sh ≤ 6) (hJ : J = be_jOf N sh)
  (hT0' : T0 = ((112*be_j0Of N sh+sh : ℕ) : ℝ)/256) (hH : H = 7/16)
  (hc : c = (J : ℝ)/2) (hL : L = 57)
  (hB0 : max (π/2) (7/16*Real.log ((N : ℝ)+1)-π/2)+1/(N : ℝ)^2 ≤ B0)
  (hD : D = (J : ℝ)/2)
  (hc2 : 1/(128*(N : ℝ)^2) ≤ c2) (hc3 : 1/(5000*(N : ℝ)^4) ≤ c3) (hδ : 66/(N : ℝ)^6 ≤ δ) :
  (0 < T0) ∧ (π/2-B0 ≤ H*(Real.log (T0/(2*π))/2-1/(48*T0^2)-Real.log N)) ∧ (H*(Real.log ((T0+J*H)/(2*π))/2) ≤ π/2+B0) ∧
  (c ≤ D ∧ (J : ℝ)-c ≤ D) ∧ (H^2*(1/(2*T0)+1/(24*T0^3))/2 ≤ c2) ∧ (H^3*(1/(2*T0^2)+1/(8*T0^4))/6 ≤ c3) ∧
  ((L*H)^4*(1/(24*T0^3)+1/(48*T0^5)) ≤ δ) := by
 obtain ⟨r1, -, -, r4⟩ :=
  geom_real be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def (by omega) hN' hsh hT0'
 rw [← hJ] at r4
 obtain ⟨h6, lo⟩ := edge_lower hN r1
 have hNr : (40 : ℝ) ≤ N := by exact_mod_cast hN
 have hT : 0 < T0 := by nlinarith only [h6, hNr]
 have hE : 0 < T0+(J : ℝ)*(7/16) := by positivity
 have up := edge_upper hN hE r4
 obtain ⟨i1, i2, i3⟩ := inv_bounds hN h6
 have m1 := le_max_left (π/2) (7/16*Real.log ((N : ℝ)+1)-π/2)
 have m2 := le_max_right (π/2) (7/16*Real.log ((N : ℝ)+1)-π/2)
 subst hH hL hc hD
 refine ⟨hT, by linarith only [hB0, lo, m1], by linarith only [hB0, up, m2], ⟨le_rfl, by linarith only []⟩, i1.trans hc2, i2.trans hc3, i3.trans hδ⟩
lemma band_le {N M : ℕ} {x B0 : ℝ} (hN : 40 ≤ N) (hN' : N ≤ M) (hx : 0 ≤ x)
  (hM : (M : ℝ)+1 ≤ 2.7182818283^7 * ∑ i ∈ Finset.range 5, x^i/(i.factorial : ℝ))
  (hB : 7/16*(7+x)-3.141592/2+1/1600 ≤ B0) (hB' : 3.1416/2+1/1600 ≤ B0) :
  max (π/2) (7/16*Real.log ((N : ℝ)+1)-π/2)+1/(N : ℝ)^2 ≤ B0 := by
 have hNr : (40 : ℝ) ≤ N := by exact_mod_cast hN
 have hNr' : (N : ℝ) ≤ M := by exact_mod_cast hN'
 have hu : 1/(N : ℝ)^2 ≤ 1/1600 := one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hNr])
 have hl : Real.log ((N : ℝ)+1) ≤ 7+x := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h1 : (2.7182818283 : ℝ)^7 ≤ Real.exp 1^7 :=
   pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 7
  rw [Real.exp_one_pow] at h1
  have h3 : Real.exp (7+x) = Real.exp ((7 : ℕ) : ℝ)*Real.exp x := by
   rw [← Real.exp_add]; norm_num
  rw [h3]
  calc
   (N : ℝ)+1 ≤ M+1 := by linarith only [hNr']
   _ ≤ _ := hM
   _ ≤ _ := mul_le_mul h1 (Real.sum_le_exp_of_nonneg hx 5)
    (Finset.sum_nonneg fun i _ => by positivity) (Real.exp_pos _).le
 have hp := Real.pi_gt_d6
 have hp' := Real.pi_lt_d4
 have hm : max (π/2) (7/16*Real.log ((N : ℝ)+1)-π/2) ≤ B0-1/1600 :=
  max_le (by linarith only [hB', hp']) (by linarith only [hB, hl, hp])
 linarith only [hu, hm]
lemma band_1545 {N : ℕ} (hN : 40 ≤ N) (hN' : N ≤ 1545) :
  max (π/2) (7/16*Real.log ((N : ℝ)+1)-π/2)+1/(N : ℝ)^2 ≤ 16427/10000 :=
 band_le hN hN' (x := 3436/10000) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  (by norm_num) (by norm_num)
include be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def in
theorem geometry {N sh : ℕ} (hN : 40 ≤ N) (hN' : N ≤ 1545) (hsh : sh ≤ 6) :
  2 ∣ be_jOf N sh ∧ 1200 ≤ be_jOf N sh ∧ be_jOf N sh ≤ 2^(17 : ℕ) ∧
  2*π*(N : ℝ)^2-25 ≤ ((112*be_j0Of N sh+sh : ℕ) : ℝ)/256 ∧
  ((112*be_j0Of N sh+sh : ℕ) : ℝ)/256 ≤ 2*π*(N : ℝ)^2-24 ∧
  ((112*be_j0Of N sh+sh : ℕ) : ℝ)/256+(be_jOf N sh : ℝ)*(7/16)
   ≤ 2*π*((N : ℝ)+1)^2+27 ∧
  (be_jOf N sh : ℝ)*(7/16) ≤ 2*π*(2*(N : ℝ)+1)+52 := by
 obtain ⟨-, g2, -, r1, r2, -, r4, -, -, -, j1, j2⟩ :=
  geom_all be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def hN (by omega : N ≤ 2048) hsh rfl rfl rfl rfl
 refine ⟨g2, by omega, by norm_num; omega, by linarith, by linarith, by linarith, by linarith⟩
include be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def in
theorem jOf_ge {N sh : ℕ} (hN : 40 ≤ N) (hN' : N ≤ 1545) (hsh : sh ≤ 6) : 1200 ≤ be_jOf N sh :=
 (geometry be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def hN hN' hsh).2.1
include be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def in
theorem tc_ge {N sh J mc : ℕ} {tc : ℝ} (hN : 40 ≤ N) (hN' : N ≤ 1545) (hsh : sh ≤ 6) (hJ : J = be_jOf N sh)
  (hmc : mc = (be_j0Of N sh+J/2)*112+sh) (htc : tc = (mc : ℝ)/2^8) :
  2*π*(N : ℝ)^2 ≤ tc :=
 (geom_all be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def hN (by omega) hsh hJ hmc rfl htc).2.2.2.2.2.2.2.2.1
include be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def in
theorem geometry_front {N sh J mc hn logh fsh : ℕ} {tc H : ℝ} {th1 : ℝ → ℝ}
  (th1_def : ∀ u : ℝ, th1 u = Real.log (u/(2*π))/2-1/(48*u^2))
  (hN : 40 ≤ N) (hN' : N ≤ 1545) (hsh : sh ≤ 6) (hJ : J = be_jOf N sh)
  (hmc : mc = (be_j0Of N sh+J/2)*112+sh) (hhn : hn = 112) (hlogh : logh = 8)
  (hfsh : fsh = 2^(70 : ℕ)) (htc : tc = (mc : ℝ)/2^logh) (hH : H = (hn : ℝ)/2^logh) :
  ((J : ℝ)/2*H < tc) ∧ (1/2^40 ≤ H*(th1 tc+(fsh : ℝ)/2^80-Real.log N)) ∧ (H*(th1 tc+(fsh : ℝ)/2^80) ≤ 3*π/2) := by
 subst hhn hlogh hfsh
 obtain ⟨-, -, e, -, -, -, -, h6, t1, t2, -, -⟩ :=
  geom_all be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def hN (by omega) hsh hJ hmc rfl htc
 have hNr : (40 : ℝ) ≤ N := by exact_mod_cast hN
 have hNr' : (N : ℝ) ≤ 1545 := by exact_mod_cast hN'
 have hp := Real.pi_gt_three
 have hn2 : (1600 : ℝ) ≤ (N : ℝ)^2 := by nlinarith only [hNr]
 have hH' : H = 7/16 := by rw [hH]; norm_num
 have htc0 : 9600 ≤ tc := by nlinarith only [t1, hNr, hp]
 have hf : ((2^(70 : ℕ) : ℕ) : ℝ)/2^80 = 1/2^10 := by norm_num
 have l1 : Real.log N ≤ Real.log (tc/(2*π))/2 := by
  have : Real.log ((N : ℝ)^2) ≤ Real.log (tc/(2*π)) :=
   Real.log_le_log (by positivity) (by rw [le_div_iff₀ (by positivity)]; linarith only [t1])
  rw [Real.log_pow] at this; push_cast at this; linarith only [this]
 have l2 : Real.log (tc/(2*π))/2 ≤ 8 := by
  have h1 : Real.log (tc/(2*π)) ≤ Real.log (((N : ℝ)+1)^2) :=
   Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith only [t2])
  have h2 : Real.log ((N : ℝ)+1) ≤ 8 := by
   rw [Real.log_le_iff_le_exp (by positivity)]
   have h3 : (2.7 : ℝ)^8 ≤ Real.exp 1^8 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 8
   rw [Real.exp_one_pow] at h3
   norm_num at h3
   linarith only [hNr', h3]
  rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1, h2]
 have q1 : 0 ≤ 1/(48*tc^2) := by positivity
 have q2 : 1/(48*tc^2) ≤ 1/2^11 := by
  apply one_div_le_one_div_of_le (by norm_num); nlinarith only [htc0]
 rw [th1_def, hf, hH']
 refine ⟨by rw [e]; linarith only [h6, hn2], ?_, ?_⟩
 ·
  norm_num at q2 ⊢; linarith only [l1, q2]
 ·
  linarith only [hp, l2, q1]
include be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def in
theorem geometry_refine {N sh J L : ℕ} {T0 H c B0 D c2 c3 δ : ℝ}
  (hN : 40 ≤ N) (hN' : N ≤ 1545) (hsh : sh ≤ 6) (hJ : J = be_jOf N sh)
  (hT0' : T0 = ((112*be_j0Of N sh+sh : ℕ) : ℝ)/256) (hH' : H = 7/16)
  (hc' : c = (J : ℝ)/2) (hL : L = 57) (hB0 : B0 = 16427/10000) (hD' : D = (J : ℝ)/2)
  (hc2' : c2 = 1/(128*(N : ℝ)^2)) (hc3' : c3 = 1/(5000*(N : ℝ)^4))
  (hδ' : δ = 66/(N : ℝ)^6) :
  (0 < T0) ∧ (π/2-B0 ≤ H*(Real.log (T0/(2*π))/2-1/(48*T0^2)-Real.log N)) ∧ (H*(Real.log ((T0+J*H)/(2*π))/2) ≤ π/2+B0) ∧
  (c ≤ D ∧ (J : ℝ)-c ≤ D) ∧ (H^2*(1/(2*T0)+1/(24*T0^3))/2 ≤ c2) ∧ (H^3*(1/(2*T0^2)+1/(8*T0^4))/6 ≤ c3) ∧
  ((L*H)^4*(1/(24*T0^3)+1/(48*T0^5)) ≤ δ) :=
 geometry_refine_of be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def hN (by omega) hsh hJ hT0' hH' hc' hL
  (hB0 ▸ band_1545 hN hN') hD' hc2'.ge hc3'.ge hδ'.ge
end
section
variable
 {be_sqUp : Nat → Nat}
 {be_sqOK : Nat → Bool}
 (be_sqOK_def : ∀ (N : Nat), be_sqOK N = Nat.ble N (Nat.mul (be_sqUp N) (be_sqUp N)))
 {be_eaF : Nat → Nat → Nat}
 {be_egF : Nat → Nat}
 {be_rho : Nat → Nat → Nat → Nat}
 {be_eAbs : Nat → Nat → Nat → Nat}
 (be_eAbs_def : ∀ (N lam KM : Nat), be_eAbs N lam KM = Nat.add (Nat.succ (Nat.shiftRight (Nat.mul (Nat.add lam 513) (be_eaF N KM)) 40)) 68719476736)
 {be_er40 : Nat → Nat → Nat → Nat → Nat}
 (be_er40_def : ∀ (N lam J KM : Nat), be_er40 N lam J KM = Nat.succ (Nat.shiftRight (Nat.mul (Nat.add (Nat.succ (Nat.shiftRight (Nat.mul (Nat.add lam 513) (be_egF N)) 40)) (Nat.mul (Nat.mul 2 (be_sqUp N)) (Nat.add 577 (Nat.div 4200000000000 (Nat.mul (Nat.mul N N) (Nat.mul N N)))))) (be_rho 57 J KM)) 40))
theorem sum_inv_sqrt_le (N : ℕ) : ∑ n ∈ Icc 1 N, 1 / √(n : ℝ) ≤ 2 * √(N : ℝ) := by
 induction N with
 | zero => simp
 | succ N ih =>
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), Nat.cast_succ]
  have hs : 0 < √((N : ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ)+1)
  have h2 := Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))
  have h3 : 1 / √((N : ℝ)+1) ≤ 2 * √((N : ℝ)+1)-2 * √(N : ℝ) := by
   rw [div_le_iff₀ hs]
   nlinarith only [h1, h2, sq_nonneg (√((N : ℝ)+1) - √(N : ℝ))]
  linarith only [ih, h3]
include be_sqOK_def in
theorem As_le_sqUp {N : ℕ} (hsq : be_sqOK N = true) :
  ∑ n ∈ Icc 1 N, 1 / √(n : ℝ) ≤ 2*(be_sqUp N : ℝ) := by
 rw [be_sqOK_def] at hsq
 have h : (N : ℝ) ≤ (be_sqUp N : ℝ)^2 := by
  have := Nat.le_of_ble_eq_true hsq
  rw [sq]; exact_mod_cast this
 have h2 : √(N : ℝ) ≤ (be_sqUp N : ℝ) := by
  rw [← Real.sqrt_sq (Nat.cast_nonneg (be_sqUp N))]; exact Real.sqrt_le_sqrt h
 linarith only [sum_inv_sqrt_le N, h2]
theorem band_term_le : ((1653/1000+1/500 : ℝ)/2)^(2*57)*(((57 : ℕ).centralBinom : ℝ)/4^57)
  ≤ 35/2^40 := by
 have h : (57 : ℕ).centralBinom = 1548655265692941410446222812934512 := by
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial]
 rw [h]
 norm_num
theorem shr40_le (m : ℕ) : (m : ℝ)/2^40 ≤ ((Nat.succ (Nat.shiftRight m 40) : ℕ) : ℝ) := by
 rw [div_le_iff₀ (by positivity)]
 have h : m < 2^40*(m/2^40+1) := Nat.lt_mul_div_succ m (by positivity)
 have h' : m ≤ Nat.succ (Nat.shiftRight m 40)*2^40 := by
  change m ≤ (m>>>40+1)*2^40
  rw [Nat.shiftRight_eq_div_pow]; linarith only [h]
 exact_mod_cast h'
include be_eAbs_def be_er40_def in
theorem allowance_refine_of {N J KM lam L FT : ℕ} {a D B0 B σ c2 c3 δ ρ Λ Ea Eg E0 E1 : ℝ}
  (hN : 40 ≤ N) (hsq : (∑ n ∈ Icc 1 N, 1 / √(n : ℝ)) ≤ 2*(be_sqUp N : ℝ)) (hJ : 1200 ≤ J) (hJM : 2*J ≤ 2^KM)
  (hlam : lam ≤ 2^(42 : ℕ))
  (ha : a = 23/10*(2*π/2^KM)^2) (hL : L = 57) (hFT : FT = 40)
  (hD' : D = (J : ℝ)/2) (hB0 : B0 = 16427/10000) (hB' : B = 1653/1000) (hσ' : σ = 1/500)
  (hc2' : c2 = 1/(128*(N : ℝ)^2)) (hc3' : c3 = 1/(5000*(N : ℝ)^4))
  (hδ' : δ = 66/(N : ℝ)^6) (hρ' : ρ = (be_rho 57 J KM : ℝ)/2^40)
  (hΛ' : Λ = (lam : ℝ)/2^40) (hEa' : Ea ≤ (be_eaF N KM : ℝ)/2^72)
  (hEg' : Eg ≤ (be_egF N : ℝ)/2^40)
  (hE0' : E0 = ((be_eAbs N lam KM : ℝ)-2^36)/2^72)
  (hE1' : E1 = (be_er40 N lam J KM : ℝ)/2^40) :
  (B0+a*D+(a+2*c2)*L+3*c3*L^2 ≤ B) ∧ (0 ≤ σ) ∧ (2*L*(a+2*c2+6*c3*L)*(B+σ)+12*L^2*c3 ≤ σ*(B+σ)^2) ∧
  ((Λ+9*L/2^FT)*Ea ≤ E0) ∧ (((Λ+9*L/2^FT)*Eg+(∑ n ∈ Icc 1 N, 1 / √(n : ℝ))*(9*L/2^FT+((B+σ)/2)^(2*L)*((L.centralBinom : ℝ)/4^L)+δ*(Λ+L/2^FT+1)))*ρ ≤ E1) := by
 subst hL hFT hB0 hB' hσ'
 have hn : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
 have hn2 : (1600 : ℝ) ≤ (N : ℝ)^2 := by nlinarith only [hn]
 have hn4 : (2560000 : ℝ) ≤ (N : ℝ)^4 := by nlinarith only [hn2]
 have hn0 : (0 : ℝ) < (N : ℝ) := by linarith only [hn]
 have hKM : 4096 ≤ 2^KM := by
  by_contra h
  have h11 : KM ≤ 11 := by
   by_contra h'
   exact h ((by norm_num : 4096 = 2^12).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h11
  omega
 obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2^KM := ⟨_, rfl⟩
 have hM1 : (4096 : ℝ) ≤ M := by rw [hM]; exact_mod_cast hKM
 have hM2 : 2*(J : ℝ) ≤ M := by rw [hM]; exact_mod_cast hJM
 have hM0 : 0 < M := by linarith only [hM1]
 have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
 have hpi := Real.pi_lt_d2
 have hpi0 := Real.pi_pos
 have hpi2 : π^2 ≤ 99225/10000 := by nlinarith only [hpi, hpi0]
 rw [← hM] at ha
 have ha0 : 0 ≤ a := by rw [ha]; positivity
 have haM : a*M^2 = 23/10*4*π^2 := by rw [ha]; field_simp; ring
 have ha1 : a ≤ 6/10^6 := by
  have : (4096 : ℝ)^2 ≤ M^2 := pow_le_pow_left₀ (by norm_num) hM1 2
  nlinarith only [haM, hpi2, this, ha0]
 have haD : a*D ≤ 56/10^4 := by
  rw [hD']
  have h1 : a*(J : ℝ) ≤ a*(M/2) := mul_le_mul_of_nonneg_left (by linarith only [hM2]) ha0
  have h2 : a*M*4096 ≤ a*M^2 := by
   rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hM1 (by positivity)
  linarith only [h1, h2, haM, hpi2]
 have hc2 : c2 ≤ 1/204800 := by
  rw [hc2']; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn2])
 have hc20 : 0 ≤ c2 := by rw [hc2']; positivity
 have hc3 : c3 ≤ 1/12800000000 := by
  rw [hc3']; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn4])
 have hc30 : 0 ≤ c3 := by rw [hc3']; positivity
 refine ⟨?_, by norm_num, ?_, ?_, ?_⟩
 ·
  push_cast
  linarith only [ha1, haD, hc2, hc3]
 ·
  push_cast
  linarith only [ha1, hc2, hc3, ha0, hc20, hc30]
 ·
  have hl : (0 : ℝ) ≤ Λ+9*((57 : ℕ) : ℝ)/2^40 := by rw [hΛ']; positivity
  have h1 := mul_le_mul_of_nonneg_left hEa' hl
  have h2 := shr40_le (Nat.mul (Nat.add lam 513) (be_eaF N KM))
  have h3 : ((be_eAbs N lam KM : ℕ) : ℝ)-2^36
    = ((Nat.succ (Nat.shiftRight (Nat.mul (Nat.add lam 513) (be_eaF N KM)) 40) : ℕ) : ℝ) := by
   rw [be_eAbs_def, Nat.add_eq, Nat.cast_add]; norm_num
  rw [hE0', h3]
  rw [hΛ'] at h1
  have e : ((lam : ℝ)/2^40+9*((57 : ℕ) : ℝ)/2^40)*((be_eaF N KM : ℝ)/2^72)
    = ((Nat.mul (Nat.add lam 513) (be_eaF N KM) : ℕ) : ℝ)/2^40/2^72 := by
   simp only [Nat.mul_eq, Nat.add_eq]; push_cast; ring
  rw [hΛ']
  exact h1.trans (e.le.trans (div_le_div_of_nonneg_right h2 (by positivity)))
 ·
  have hl : (0 : ℝ) ≤ Λ+9*((57 : ℕ) : ℝ)/2^40 := by rw [hΛ']; positivity
  have hlam' : Λ ≤ 4 := by
   rw [hΛ', div_le_iff₀ (by positivity)]
   have : (lam : ℝ) ≤ 2^(42 : ℕ) := by exact_mod_cast hlam
   linarith only [this]
  have hΛ0 : 0 ≤ Λ := by rw [hΛ']; positivity
  obtain ⟨Y1, hY1⟩ : ∃ Y1 : ℕ, Y1 = Nat.succ (Nat.shiftRight (Nat.mul (Nat.add lam 513) (be_egF N)) 40) :=
   ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Nat.div 4200000000000 (Nat.mul (Nat.mul N N) (Nat.mul N N)) := ⟨_, rfl⟩
  obtain ⟨As, hAs⟩ : ∃ As : ℝ, As = ∑ n ∈ Icc 1 N, 1 / √(n : ℝ) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = be_sqUp N := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = be_rho 57 J KM := ⟨_, rfl⟩
  have hAsS : As ≤ 2*(S : ℝ) := by rw [hAs, hS]; exact hsq
  have t1 : (Λ+9*((57 : ℕ) : ℝ)/2^40)*Eg ≤ (Y1 : ℝ)/2^40 := by
   have h1 := mul_le_mul_of_nonneg_left hEg' hl
   have h2 := shr40_le (Nat.mul (Nat.add lam 513) (be_egF N))
   rw [← hY1] at h2
   have e : (Λ+9*((57 : ℕ) : ℝ)/2^40)*((be_egF N : ℝ)/2^40)
     = ((Nat.mul (Nat.add lam 513) (be_egF N) : ℕ) : ℝ)/2^40/2^40 := by
    rw [hΛ']; simp only [Nat.mul_eq, Nat.add_eq]; push_cast; ring
   exact h1.trans (e.le.trans (div_le_div_of_nonneg_right h2 (by positivity)))
  have hq1 : (4200000000000 : ℝ) ≤ ((q : ℝ)+1)*(N : ℝ)^4 := by
   have hpos : 0 < Nat.mul (Nat.mul N N) (Nat.mul N N) := by
    have : 0 < N := by omega
    exact Nat.mul_pos (Nat.mul_pos this this) (Nat.mul_pos this this)
   have h := Nat.lt_mul_div_succ 4200000000000 hpos
   rw [show 4200000000000/Nat.mul (Nat.mul N N) (Nat.mul N N) = q from hq.symm] at h
   have h' : (4200000000000 : ℝ) ≤ ((Nat.mul (Nat.mul N N) (Nat.mul N N)*(q+1) : ℕ) : ℝ) := by
    exact_mod_cast h.le
   simp only [Nat.mul_eq] at h'
   push_cast at h'
   linarith only [h']
  have hband := band_term_le
  have hph : δ*(Λ+((57 : ℕ) : ℝ)/2^40+1) ≤ ((q : ℝ)+1)/2^40 := by
   have h5 : Λ+((57 : ℕ) : ℝ)/2^40+1 ≤ 331/66 := by push_cast; norm_num; linarith only [hlam']
   have hδ0 : 0 ≤ δ := by rw [hδ']; positivity
   have h1 := mul_le_mul_of_nonneg_left h5 hδ0
   have h2 : δ*(331/66) = 331/(N : ℝ)^6 := by rw [hδ']; ring
   have h3 : (331 : ℝ)/(N : ℝ)^6 ≤ ((q : ℝ)+1)/2^40 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (N : ℝ)^6 = (N : ℝ)^4*(N : ℝ)^2 := by ring
    have h4 : (4200000000000 : ℝ)*(N : ℝ)^2 ≤ ((q : ℝ)+1)*(N : ℝ)^4*(N : ℝ)^2 :=
     mul_le_mul_of_nonneg_right hq1 (by positivity)
    rw [e]
    linarith only [h4, hn2]
   linarith only [h1, h2, h3]
  have hph0 : 0 ≤ δ*(Λ+((57 : ℕ) : ℝ)/2^40+1) := by
   rw [hδ']; positivity
  obtain ⟨bd, hbd⟩ : ∃ bd : ℝ, bd = ((1653/1000+1/500 : ℝ)/2)^(2*57)
    * (((57 : ℕ).centralBinom : ℝ)/4^57) := ⟨_, rfl⟩
  rw [← hbd] at hband
  have hbd0 : 0 ≤ bd := by rw [hbd]; positivity
  obtain ⟨ph, hphd⟩ : ∃ ph : ℝ, ph = δ*(Λ+((57 : ℕ) : ℝ)/2^40+1) := ⟨_, rfl⟩
  rw [← hphd] at hph hph0
  have t2 : As*(9*((57 : ℕ) : ℝ)/2^40+bd+ph)
    ≤ ((Nat.mul (Nat.mul 2 S) (Nat.add 577 q) : ℕ) : ℝ)/2^40 := by
   have hin : 9*((57 : ℕ) : ℝ)/2^40+bd+ph ≤ (577+(q : ℝ))/2^40 := by
    push_cast; linarith only [hband, hph]
   have hin0 : 0 ≤ 9*((57 : ℕ) : ℝ)/2^40+bd+ph := by positivity
   have := mul_le_mul hAsS hin hin0 (by positivity)
   simp only [Nat.mul_eq, Nat.add_eq]; push_cast
   linarith only [this]
  have hρ0 : 0 ≤ ρ := by rw [hρ']; positivity
  have t3 := mul_le_mul_of_nonneg_right (add_le_add t1 t2) hρ0
  have h2 := shr40_le (Nat.mul (Nat.add Y1 (Nat.mul (Nat.mul 2 S) (Nat.add 577 q))) R)
  have e : ((Y1 : ℝ)/2^40+((Nat.mul (Nat.mul 2 S) (Nat.add 577 q) : ℕ) : ℝ)/2^40)*ρ
    = ((Nat.mul (Nat.add Y1 (Nat.mul (Nat.mul 2 S) (Nat.add 577 q))) R : ℕ) : ℝ)/2^40/2^40 := by
   rw [hρ', ← hR]; simp only [Nat.mul_eq, Nat.add_eq]; push_cast; ring
  rw [hE1', be_er40_def, ← hY1, ← hq, ← hS, ← hR, ← hAs, ← hbd, ← hphd]
  exact t3.trans (e.le.trans (div_le_div_of_nonneg_right h2 (by positivity)))
include be_sqOK_def be_eAbs_def be_er40_def in
theorem allowance_refine {N J KM lam L FT : ℕ} {a D B0 B σ c2 c3 δ ρ Λ Ea Eg E0 E1 : ℝ}
  (hN : 40 ≤ N) (hsq : be_sqOK N = true) (hJ : 1200 ≤ J) (hJM : 2*J ≤ 2^KM)
  (hlam : lam ≤ 2^(42 : ℕ))
  (ha : a = 23/10*(2*π/2^KM)^2) (hL : L = 57) (hFT : FT = 40)
  (hD' : D = (J : ℝ)/2) (hB0 : B0 = 16427/10000) (hB' : B = 1653/1000) (hσ' : σ = 1/500)
  (hc2' : c2 = 1/(128*(N : ℝ)^2)) (hc3' : c3 = 1/(5000*(N : ℝ)^4))
  (hδ' : δ = 66/(N : ℝ)^6) (hρ' : ρ = (be_rho 57 J KM : ℝ)/2^40)
  (hΛ' : Λ = (lam : ℝ)/2^40) (hEa' : Ea ≤ (be_eaF N KM : ℝ)/2^72)
  (hEg' : Eg ≤ (be_egF N : ℝ)/2^40)
  (hE0' : E0 = ((be_eAbs N lam KM : ℝ)-2^36)/2^72)
  (hE1' : E1 = (be_er40 N lam J KM : ℝ)/2^40) :
  (B0+a*D+(a+2*c2)*L+3*c3*L^2 ≤ B) ∧ (0 ≤ σ) ∧ (2*L*(a+2*c2+6*c3*L)*(B+σ)+12*L^2*c3 ≤ σ*(B+σ)^2) ∧
  ((Λ+9*L/2^FT)*Ea ≤ E0) ∧ (((Λ+9*L/2^FT)*Eg+(∑ n ∈ Icc 1 N, 1 / √(n : ℝ))*(9*L/2^FT+((B+σ)/2)^(2*L)*((L.centralBinom : ℝ)/4^L)+δ*(Λ+L/2^FT+1)))*ρ ≤ E1) :=
 allowance_refine_of be_eAbs_def be_er40_def hN (As_le_sqUp be_sqOK_def hsq) hJ hJM hlam ha hL hFT hD' hB0 hB'
  hσ' hc2' hc3' hδ' hρ' hΛ' hEa' hEg' hE0' hE1'
theorem allowance_thr {N KM lam OFF δ W μ : ℕ} {Sc E0 eG : ℝ} (hSc : Sc = 2^72) (hW : W = 96)
  (hOFF : OFF = Nat.add 9903520314283042199192993792 (be_eAbs N lam KM)) (hδ' : δ = 2^(36 : ℕ))
  (hE0' : E0 = ((be_eAbs N lam KM : ℝ)-2^36)/2^72) (hμ : μ ≤ 2^(29 : ℕ))
  (heG : eG ≤ 104) (heG0 : 0 ≤ eG) :
  (Sc*E0+δ ≤ (OFF : ℝ)-2^(W-3)) ∧ ((μ : ℝ)*(eG+1) ≤ δ) ∧ ((μ : ℝ)*(eG-1) ≤ δ) := by
 have hμ' : (μ : ℝ) ≤ 2^(29 : ℕ) := by exact_mod_cast hμ
 have hμ0 : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg μ
 have h1 : (μ : ℝ)*(eG+1) ≤ 2^(29 : ℕ)*105 :=
  mul_le_mul hμ' (by linarith only [heG]) (by linarith only [heG0]) (by positivity)
 have h2 : (μ : ℝ)*(eG-1) ≤ (μ : ℝ)*(eG+1) :=
  mul_le_mul_of_nonneg_left (by linarith only) hμ0
 subst hSc hW hOFF hδ' hE0'
 refine ⟨?_, ?_, ?_⟩
 ·
  rw [Nat.add_eq]; push_cast; norm_num; linarith only
 ·
  push_cast; norm_num at h1 ⊢; linarith only [h1]
 ·
  push_cast; norm_num at h1 ⊢; linarith only [h1, h2]
end
section
variable
 {be_sqUp : Nat → Nat}
 {be_eaF : Nat → Nat → Nat}
 (be_eaF_def : ∀ (N KM : Nat), be_eaF N KM = Nat.add (Nat.add (Nat.mul (Nat.mul 2 (be_sqUp N)) 8600000000000) (Nat.div (Nat.mul (Nat.mul (Nat.shiftLeft 1 (Nat.sub KM 1)) 51) (Nat.add 4294967296 (Nat.shiftLeft (Nat.add KM 2) 22))) 32)) (Nat.add (Nat.mul N 40000000000) 2199023255552))
 {be_egF : Nat → Nat}
 (be_egF_def : ∀ (N : Nat), be_egF N = Nat.mul (be_sqUp N) (Nat.add 8798 (Nat.div 660000000000 (Nat.mul N (Nat.mul N N)))))
lemma sum_inv_sqrt_le_front (N : ℕ) (hN : 1 ≤ N) :
  ∑ n ∈ Icc 1 N, 1 / √(n : ℝ) ≤ 2 * √(N : ℝ)-1 := by
 induction N, hN using Nat.le_induction with
 | base => norm_num
 | succ n hn ih =>
  rw [sum_Icc_succ_top (by omega)]
  have ha : (0 : ℝ) < √((n+1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hb : (0 : ℝ) ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have h1 : √((n+1 : ℕ) : ℝ)^2 = n+1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  have h2 : √(n : ℝ)^2 = n := Real.sq_sqrt (by positivity)
  have h3 : 1 / √((n+1 : ℕ) : ℝ) ≤ 2*(√((n+1 : ℕ) : ℝ) - √(n : ℝ)) := by
   rw [div_le_iff₀ ha]
   nlinarith [sq_nonneg (√((n+1 : ℕ) : ℝ) - √(n : ℝ))]
  linarith
lemma exp_neg_half_le (k : ℕ) : Real.exp (-((k : ℝ)*(1/2))) ≤ 1/(1648/1000 : ℝ)^k := by
 have h : (1648/1000 : ℝ) ≤ Real.exp (1/2) := by
  have h : Real.exp (1/2)^2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1/2 : ℝ), Real.exp_one_gt_d9]
 rw [Real.exp_neg, Real.exp_nat_mul, ← one_div]
 exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) h k)
lemma ea_core {As s n r r2 W X M F k d w x : ℝ} (h0 : 0 ≤ As) (hr : As ≤ 2*r) (hrn : r^2 = n)
  (hs : As ≤ 2*s) (hr2 : r2 ≤ 141422/100000) (hM : 0 ≤ M) (hd : 0 ≤ d) (hW : W ≤ w) (hX : X ≤ x)
  (hK : (1+1/1000)*(w+x+2*k/2^40
    + (141422/100000/2^31+k*(3/2/2^50+2/2^40))) ≤ 8600000000000/2^72+d)
  (hfin : d^2/(7700000000/2^72)+(1+1/1000)*(M*(141422/100000/2^40
    + 3/2*(k+1)/2^50)+(30/2^42+141422/100000/2^32))
    ≤ (F+2199023255552)/2^72) :
  (1+1/1000)*(As*W+n*(15/2/2^40)*(1+1/1000)+As*X
    + (M*(r2/2^40+3/2*(k+1)/2^50)+As*(2*k/2^40))
    + As*(r2/2^31+k*(3/2/2^50+2/2^40))+(30/2^42+r2/2^32))
   ≤ (2*s*8600000000000+F+(n*40000000000+2199023255552))/2^72 := by
 have a1 := mul_le_mul_of_nonneg_left hW h0
 have a2 := mul_le_mul_of_nonneg_left hX h0
 have a3 := mul_le_mul_of_nonneg_left hr2 h0
 have a4 := mul_le_mul_of_nonneg_left hr2 hM
 have a5 := mul_le_mul_of_nonneg_left hK h0
 have a6 := mul_le_mul_of_nonneg_right hr hd
 have a7 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 7700000000/2^72)
  (sq_nonneg (r-d/(7700000000/2^72)))
 rw [← hrn]
 linarith [sq_nonneg r]
lemma choose_sum4 (J : ℕ) :
  ∑ i ∈ range 4, (Nat.choose J i : ℝ) ≤ 1+J+(J : ℝ)^2/2+(J : ℝ)^3/6 := by
 have c2 := Nat.choose_le_pow_div (α := ℝ) 2 J
 have c3 := Nat.choose_le_pow_div (α := ℝ) 3 J
 simp only [sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
 norm_num [Nat.factorial] at c2 c3
 linarith
lemma choose_sum5 {J : ℕ} (hJ0 : (1000 : ℝ) ≤ J) :
  ∑ i ∈ range 5, (Nat.choose J i : ℝ) ≤ (J : ℝ)^4/16 := by
 have c4 := Nat.choose_le_pow_div (α := ℝ) 4 J
 have h4 := choose_sum4 J
 rw [sum_range_succ]
 norm_num [Nat.factorial] at c4
 have e3 : (J : ℝ)^3*1000 ≤ (J : ℝ)^4 := by
  rw [show (J : ℝ)^4 = (J : ℝ)^3*J by ring]; exact mul_le_mul_of_nonneg_left hJ0 (by positivity)
 have e2 : (J : ℝ)^2*1000 ≤ (J : ℝ)^3 := by
  rw [show (J : ℝ)^3 = (J : ℝ)^2*J by ring]; exact mul_le_mul_of_nonneg_left hJ0 (by positivity)
 have e1 : (J : ℝ)*1000 ≤ (J : ℝ)^2 := by
  rw [pow_two]; exact mul_le_mul_of_nonneg_left hJ0 (by positivity)
 linarith
lemma taylor_le {D t n a b : ℝ} (hn : 40 ≤ n) (hD0 : 0 ≤ D) (hD : D ≤ a*n) (hb : 6 ≤ b)
  (ht : b*n^2 ≤ t) :
  D^5*(1/(40*t^4)+1/(48*t^6)) ≤ a^5/(40*b^4)*(1+1/10^8)*(1/n^3) := by
 have hn2 : 1600 ≤ n^2 := by nlinarith
 have hu : 0 < b*n^2 := by nlinarith
 have ht0 : (9600 : ℝ) ≤ t := by nlinarith
 have e1 : 1/(40*t^4) ≤ 1/(40*(b*n^2)^4) :=
  one_div_le_one_div_of_le (by positivity) (by gcongr)
 have e2 : 1/(48*t^6) ≤ 1/(40*t^4)*(1/10^8) := by
  rw [one_div_mul_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  linarith [mul_le_mul_of_nonneg_left (show (10 : ℝ)^8 ≤ 48/40*t^2 by nlinarith only [ht0])
   (by positivity : (0 : ℝ) ≤ 40*t^4)]
 have e4 : 1/(40*t^4)+1/(48*t^6) ≤ 1/(40*(b*n^2)^4)*(1+1/10^8) := by
  linarith
 refine (mul_le_mul (pow_le_pow_left₀ hD0 hD 5) e4 (by positivity) (pow_nonneg (hD0.trans hD) 5)).trans
  (le_of_eq ?_)
 have : n ≠ 0 := by positivity
 have : b ≠ 0 := by positivity
 field_simp
lemma p3_le {J PL RL c4 : ℕ} {tc H n S : ℝ} (hn : n ≤ 1545) (hn0 : 40 ≤ n) (hH : H = 7/16)
  (hS : S ≤ (J : ℝ)^4/16) (hJa : (J : ℝ) ≤ 321/10*n) (hJm : (J : ℝ) ≤ 44511)
  (htc : 62/10*n^2 ≤ tc) (hPL : 77 ≤ PL)
  (hRL : RL = 40 ∨ 2^(126 : ℕ) ≤ c4*2^RL*(J/2)^4)
  (hc4 : (c4 : ℝ)/2^128 ≤ (1/tc^3+1/(2*tc^5))*H^4/24/(2*π)
   + (1/tc^3+1/(2*tc^5))*H^4/24/2^70+3/2^128) :
  S/2^(PL+RL) ≤ 1/10^12 := by
 have hJ0 : (0 : ℝ) ≤ J := by positivity
 have hP : (2 : ℝ)^77 ≤ 2^PL := pow_le_pow_right₀ (by norm_num) hPL
 have hJ4 := pow_le_pow_left₀ hJ0 hJm 4
 rw [pow_add, div_le_iff₀ (by positivity)]
 rcases hRL with h | h
 ·
  subst h
  have := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 2^40)
  linarith only [this, hS, hJ4]
 ·
  have hp := Real.pi_gt_d6
  obtain ⟨x, hx'⟩ : ∃ x : ℝ, x = (2 : ℝ)^RL := ⟨_, rfl⟩
  have hx : 0 ≤ x := by rw [hx']; positivity
  have h1 : (2 : ℝ)^126 ≤ (c4 : ℝ)*x*((J/2 : ℕ) : ℝ)^4 := by rw [hx']; exact_mod_cast h
  rw [← hx']
  have h3 : ((J/2 : ℕ) : ℝ)^4 ≤ ((J : ℝ)/2)^4 :=
   pow_le_pow_left₀ (by positivity) (by simpa using Nat.cast_div_le (α := ℝ) (m := J) (n := 2)) 4
  have hn2 : 1600 ≤ n^2 := by nlinarith only [hn0]
  have ht0 : (9000 : ℝ) ≤ tc := by linarith only [hn2, htc]
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1/tc^3+1/(2*tc^5) := ⟨_, rfl⟩
  rw [← hw] at hc4
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hw1 : w ≤ 1/(62/10*n^2)^3*(1+1/10^7) := by
   have e1 : 1/tc^3 ≤ 1/(62/10*n^2)^3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) htc 3)
   have e2 : 1/(2*tc^5) ≤ 1/tc^3*(1/10^7) := by
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    linarith only [mul_le_mul_of_nonneg_left (show (10 : ℝ)^7 ≤ 2*tc^2 by nlinarith only [ht0])
     (by positivity : (0 : ℝ) ≤ tc^3)]
   rw [hw]; linarith only [e1, e2]
  have hJw : (J : ℝ)^8*w ≤ 113*10^14 := by
   refine (mul_le_mul (pow_le_pow_left₀ hJ0 hJa 8) hw1 hw0 (by positivity)).trans ?_
   have : n ≠ 0 := by positivity
   rw [show (321/10*n)^8*(1/(62/10*n^2)^3*(1+1/10^7))
    = (321/10)^8/(62/10)^3*(1+1/10^7)*n^2 by field_simp]
   linarith only [pow_le_pow_left₀ (by linarith only [hn0] : (0 : ℝ) ≤ n) hn 2]
  have hκ : H^4/24/(2*π)+H^4/24/2^70 ≤ 243/10^6 := by
   have : (7/16 : ℝ)^4/24/(2*π) ≤ (7/16)^4/24/(2*3.141592) := by gcongr
   rw [hH]; norm_num at this ⊢; linarith only [this]
  have hc : (c4 : ℝ) ≤ 2^128*(w*(243/10^6))+3 := by
   rw [div_le_iff₀ (by positivity)] at hc4
   have := mul_le_mul_of_nonneg_left hκ hw0
   rw [show w*H^4/24/(2*π)+w*H^4/24/2^70
    = w*(H^4/24/(2*π)+H^4/24/2^70) by ring] at hc4
   linarith only [hc4, this]
  have k1 := mul_le_mul_of_nonneg_left
   (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hc hx) h3 (by positivity) (by positivity)))
   (pow_nonneg hJ0 4)
  have k2 := mul_le_mul_of_nonneg_left hJw hx
  have k3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ0 hJm 8) hx
  have k4 := mul_le_mul_of_nonneg_left hP hx
  linarith only [k1, k2, k3, k4, hS, hx]
lemma eg_core {As s p U V T X y fl u v x c : ℝ} (h0 : 0 ≤ As) (hs : As ≤ 2*s) (hp0 : 0 ≤ p)
  (hp : p ≤ 3.141593) (hu0 : 0 ≤ u) (hU : U ≤ u) (hV : V ≤ v) (hT : T ≤ c*y) (hX : X ≤ x) (hy : 0 ≤ y)
  (hfl : 660000000000*y-1 ≤ fl) (hβ : 0 ≤ 2*3.141593*u+v+x) (hc0 : 0 ≤ c)
  (n1 : (1+1/1000)*2*(2*3.141593*u+v+x) ≤ 8797/2^40)
  (n2 : (1+1/1000)*2*c ≤ 660000000000/2^40) :
  (1+1/1000)*As*(2*p*U+V+T+X) ≤ s*(8798+fl)/2^40 := by
 have a1 := mul_le_mul_of_nonneg_left hU hp0
 have a2 := mul_le_mul_of_nonneg_right hp hu0
 have hB : 2*p*U+V+T+X ≤ (2*3.141593*u+v+x)+c*y := by
  linarith
 have a3 := mul_le_mul_of_nonneg_left hB h0
 have a4 := mul_le_mul_of_nonneg_right hs (add_nonneg hβ (mul_nonneg hc0 hy))
 have hs0 : 0 ≤ s := by linarith
 have a5 := mul_le_mul_of_nonneg_left n1 hs0
 have a6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n2 hy) hs0
 have a7 := mul_le_mul_of_nonneg_left hfl hs0
 linarith
lemma floor_ge {N : ℕ} (hN : 1 ≤ N) :
  660000000000*(1/(N : ℝ)^3)-1 ≤ ((660000000000/(N*(N*N)) : ℕ) : ℝ) := by
 have hb : 0 < N*(N*N) := by positivity
 have h' : ((660000000000 : ℕ) : ℝ)
   < ((660000000000/(N*(N*N))*(N*(N*N))+N*(N*N) : ℕ) : ℝ) := by
  exact_mod_cast Nat.lt_div_mul_add (a := 660000000000) hb
 push_cast at h'
 have hN3 : (0 : ℝ) < (N : ℝ)^3 := by positivity
 rw [sub_le_iff_le_add, mul_one_div, div_le_iff₀ hN3]
 linarith
include be_eaF_def be_egF_def in
theorem allowance_front_min {N J KM MB PL RL c4 fsh : ℕ} {tc H As Ea Eg : ℝ} {th1 : ℝ → ℝ}
  (th1_def : ∀ u : ℝ, th1 u = Real.log (u/(2*π))/2-1/(48*u^2))
  (hN : 40 ≤ N) (hN' : N ≤ 1545) (hJ : 1024 ≤ J) (hJM : 2*J ≤ 2^KM) (hKM : KM ≤ 18)
  (hH : H = 7/16) (hfsh : fsh = 2^(70 : ℕ))
  (hT0 : 2*π*(N : ℝ)^2-25 ≤ tc-(J : ℝ)/2*H)
  (hT0' : tc-(J : ℝ)/2*H ≤ 2*π*(N : ℝ)^2-24)
  (hJH : (J : ℝ)*H ≤ 2*π*(2*(N : ℝ)+1)+52)
  (hPL : 77 ≤ PL) (hRL : RL = 40 ∨ 2^(126 : ℕ) ≤ c4*2^RL*(J/2)^4)
  (hc4 : (c4 : ℝ)/2^128 ≤ (1/tc^3+1/(2*tc^5))*H^4/24/(2*π)
   + (1/tc^3+1/(2*tc^5))*H^4/24/2^70+3/2^128)
  (hMB' : MB = 17*2^(KM-5)) (hAs : As = ∑ n ∈ Icc 1 N, 1 / √(n : ℝ))
  (hsq : As ≤ 2*(be_sqUp N : ℝ))
  (hEa' : Ea = (be_eaF N KM : ℝ)/2^72) (hEg' : Eg = (be_egF N : ℝ)/2^40) :
  (2^KM*(H*(th1 tc+(fsh : ℝ)/2^80)/(2*π))+23 ≤ MB) ∧ ((1+1/1000)*(As*(22*(29/2^40+3/(23/10)^2/(384*2^24) / √(2*π*(23/10))))+N*(15/2/2^40)*(1+1/1000)+As*(3*Real.exp (-(23/10*(2*π-π*J/2^KM)^2/2))+4*Real.exp (-(11^2/(2*(23/10)))) / √(2*π*(23/10)))+(MB*(√2/2^40+3/2*(KM+1)/2^50)+As*(2*KM/2^40))+As*(√2/2^31+KM*(3/2/2^50+2/2^40))+(30/2^42 + √2/2^32)) ≤ Ea) ∧ ((1+1/1000)*As*(2*π*(1/2^31+(∑ i ∈ range 4, (Nat.choose J i : ℝ))/2^78+(∑ i ∈ range 5, (Nat.choose J i : ℝ))/2^(PL+RL)+2/2^78+(((J : ℝ)/2*H)^2/tc+(J : ℝ)/2*H)/2^69+(J : ℝ)^4/2^127+J/2^77)+((2*π/2^18)^2/2+37/2^40)+((J : ℝ)/2*H)^5*(1/(40*(tc-(J : ℝ)/2*H)^4)+1/(48*(tc-(J : ℝ)/2*H)^6))+2*π*((J : ℝ)/2)*(1/2^(KM+32)+1/2^64)) ≤ Eg) := by
 have hKM7 : 7 ≤ KM := by
  by_contra h
  have : 2^KM ≤ 2^6 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
 have hp1 := Real.pi_gt_d6
 have hp2 := Real.pi_lt_d6
 have hNa : (40 : ℝ) ≤ N := by exact_mod_cast hN
 have hNb : (N : ℝ) ≤ 1545 := by exact_mod_cast hN'
 have hJr : (1024 : ℝ) ≤ J := by exact_mod_cast hJ
 have hM : (2*J : ℝ) ≤ 2^KM := by exact_mod_cast hJM
 have hα : (J : ℝ)/2^KM ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith only [hM]
 have h0 : 0 ≤ As := by rw [hAs]; exact sum_nonneg fun n _ => by positivity
 have hpN : π*N ≤ 3.141593*N := mul_le_mul_of_nonneg_right hp2.le (by positivity)
 have hpN' : 3.141592*(N : ℝ) ≤ π*N := mul_le_mul_of_nonneg_right hp1.le (by positivity)
 have hNsq : (1600 : ℝ) ≤ (N : ℝ)^2 := by nlinarith only [hNa]
 have hpN2 : 3.141592*(N : ℝ)^2 ≤ π*N^2 := mul_le_mul_of_nonneg_right hp1.le (by positivity)
 obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (J : ℝ)/2*H := ⟨_, rfl⟩
 rw [← hD] at hT0 hT0' ⊢
 have hJD : (J : ℝ) = 32/7*D := by rw [hD, hH]; ring
 have hD2 : D ≤ π*(2*N+1)+26 := by rw [hD]; linarith only [hJH]
 have e2 : ∀ a b : ℕ, Nat.div a b = a/b := fun _ _ => rfl
 refine ⟨?_, ?_, ?_⟩
 ·
  have hlog : Real.log (tc/(2*π)) ≤ 2*Real.log ((N : ℝ)+2) := by
   have e : Real.log (((N : ℝ)+2)^2) = 2*Real.log ((N : ℝ)+2) := by
    rw [Real.log_pow]; norm_num
   rw [← e]
   refine Real.log_le_log (by apply div_pos <;> linarith only [hT0, hJD, hJr, hpN2, hNsq, hp1]) ?_
   rw [div_le_iff₀ (by positivity)]; linarith only [hT0', hD2, hpN', hNa, hp1]
  have hlogN : Real.log ((N : ℝ)+2) ≤ 738/100 := by
   have h1 : Real.log ((N : ℝ)+2) ≤ Real.log (2^11*(1547/2048)) :=
    Real.log_le_log (by positivity) (by norm_num; linarith only [hNb])
   rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h1
   have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1547/2048)
   push_cast at h1; linarith only [h1, h3, Real.log_two_lt_d9]
  have hc : H*(th1 tc+(fsh : ℝ)/2^80)/(2*π) ≤ 51395/100000 := by
   have : (0 : ℝ) ≤ 1/(48*tc^2) := by positivity
   rw [hH, mul_div_assoc, th1_def, hfsh, show (((2^(70 : ℕ) : ℕ) : ℝ))/2^80 = 1/1024 by norm_num]
   have h2 : (7381/1000 : ℝ)/(2*π) ≤ 7381/1000/(2*3.141592) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hp1])
   linarith only [h2, div_le_div_of_nonneg_right (show Real.log (tc/(2*π))/2-1/(48*tc^2)
    + 1/1024 ≤ 7381/1000 by linarith only [hlog, hlogN, this]) (by positivity : (0 : ℝ) ≤ 2*π)]
  have e5 := pow_sub_mul_pow (2 : ℝ) (show 5 ≤ KM by omega)
  have e6 := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2^KM)
  rw [hMB']; push_cast; linarith only [e5, e6, hM, hJr]
 ·
  have hk : (KM : ℝ) ≤ 18 := by exact_mod_cast hKM
  have hr2 : √(2 : ℝ) ≤ 141422/100000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hR : (38014/10000 : ℝ) ≤ √(2*π*(23/10)) := by
   rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith only [hp1]
  have hA : Real.exp (-(23/10*(2*π-π*J/2^KM)^2/2)) ≤ 87/10^13 := by
   have h3 : (4712388/1000000 : ℝ) ≤ 2*π-π*J/2^KM := by
    rw [mul_div_assoc]; linarith only [mul_le_mul_of_nonneg_left hα Real.pi_pos.le, hp1]
   exact (Real.exp_le_exp.2 (by push_cast; linarith only [pow_le_pow_left₀ (by norm_num) h3 2])).trans
    ((exp_neg_half_le 51).trans (by norm_num))
  have hE : Real.exp (-(11^2/(2*(23/10)))) ≤ 523/10^14 :=
   (Real.exp_le_exp.2 (by norm_num)).trans ((exp_neg_half_le 52).trans (by norm_num))
  have e1 : ∀ a b : ℕ, Nat.shiftLeft a b = a*2^b := Nat.shiftLeft_eq
  rw [hEa', be_eaF_def, hMB']
  simp only [e1, e2, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, one_mul]
  push_cast
  exact ea_core (d := KM*(7000000000/2^72))
   (w := 22*(29/2^40+3/(23/10)^2/(384*2^24)/(38014/10000)))
   (x := 3*(87/10^13)+4*(523/10^14)/(38014/10000)) h0
   (by linarith only [hAs ▸ sum_inv_sqrt_le_front N (by omega)]) (Real.sq_sqrt (Nat.cast_nonneg N)) hsq hr2
   (by positivity) (by positivity) (by gcongr) (by gcongr) (by linarith only [hk])
   (by interval_cases KM <;> norm_num)
 ·
  have hJm : (J : ℝ) ≤ 44511 := by linarith only [hJD, hD2, hpN, hp2, hNb]
  have hJ0 : (0 : ℝ) ≤ J := by positivity
  have hD0 : 0 ≤ D := by linarith only [hJD, hJr]
  obtain ⟨t0, ht0d⟩ : ∃ t0 : ℝ, t0 = tc-D := ⟨_, rfl⟩
  rw [← ht0d] at hT0 ⊢
  have hP5 : D^2/tc ≤ D := by
   rw [div_le_iff₀ (by linarith only [hT0, ht0d, hD0, hpN2, hNsq]), pow_two]
   exact mul_le_mul_of_nonneg_left (by linarith only [hT0, ht0d, hpN2, hNsq]) hD0
  have hP3 := p3_le hNb hNa hH (choose_sum5 (by linarith only [hJr]))
   (by linarith only [hJD, hD2, hpN, hp2, hNa]) hJm (by linarith only [hT0, ht0d, hD0, hpN2, hNsq]) hPL hRL hc4
  rw [hEg', be_egF_def]
  simp only [e2, Nat.add_eq, Nat.mul_eq]
  push_cast
  exact eg_core (u := 1/2^31+(1+44511+44511^2/2+44511^3/6)/2^78+1/10^12
    + 2/2^78+2*9737/2^69+44511^4/2^127+44511/2^77)
   (v := (2*3.141593/2^18)^2/2+37/2^40) (x := 3.141593*(1/2/2^32+44511/2^64))
   h0 hsq Real.pi_pos.le hp2.le (by positivity)
   (by linarith only [choose_sum4 J, pow_le_pow_left₀ hJ0 hJm 2, pow_le_pow_left₀ hJ0 hJm 3,
    pow_le_pow_left₀ hJ0 hJm 4, hP5, hJm, hD2, hpN, hp2, hNb, hP3])
   (by gcongr)
   (taylor_le hNa hD0 (by linarith only [hD2, hpN, hp2, hNa] : D ≤ 7011726/1000000*N) (by norm_num)
    (by linarith only [hT0, hpN2, hNsq] : 6267559/1000000*(N : ℝ)^2 ≤ t0))
   (by
     rw [pow_add]
     exact le_of_eq_of_le (show _ = π*((J : ℝ)/2^KM/2^32+J/2^64) by field_simp)
      (mul_le_mul hp2.le (by gcongr) (by positivity) (by norm_num)))
   (by positivity) (floor_ge (by omega)) (by positivity) (by positivity) (by norm_num) (by norm_num)
include be_eaF_def be_egF_def in
theorem allowance_front {N J KM MB PL RL c4 fsh : ℕ} {tc H As Ea Eg : ℝ} {th1 : ℝ → ℝ}
  (th1_def : ∀ u : ℝ, th1 u = Real.log (u/(2*π))/2-1/(48*u^2))
  (hN : 40 ≤ N) (hN' : N ≤ 1545) (hJ : 1200 ≤ J) (hJ' : J ≤ 2^(17 : ℕ)) (hJM : 2*J ≤ 2^KM)
  (hKM4 : 2^KM < 4*J) (hKM : KM ≤ 18) (hH : H = 7/16) (hfsh : fsh = 2^(70 : ℕ))
  (hT0 : 2*π*(N : ℝ)^2-25 ≤ tc-(J : ℝ)/2*H)
  (hT0' : tc-(J : ℝ)/2*H ≤ 2*π*(N : ℝ)^2-24)
  (hJH : (J : ℝ)*H ≤ 2*π*(2*(N : ℝ)+1)+52)
  (hPL : 77 ≤ PL) (hRL : RL = 40 ∨ 2^(126 : ℕ) ≤ c4*2^RL*(J/2)^4)
  (hc4 : (c4 : ℝ)/2^128 ≤ (1/tc^3+1/(2*tc^5))*H^4/24/(2*π)
   + (1/tc^3+1/(2*tc^5))*H^4/24/2^70+3/2^128)
  (hMB' : MB = 17*2^(KM-5)) (hAs : As = ∑ n ∈ Icc 1 N, 1 / √(n : ℝ))
  (hsq : As ≤ 2*(be_sqUp N : ℝ))
  (hEa' : Ea = (be_eaF N KM : ℝ)/2^72) (hEg' : Eg = (be_egF N : ℝ)/2^40) :
  (2^KM*(H*(th1 tc+(fsh : ℝ)/2^80)/(2*π))+23 ≤ MB) ∧ ((1+1/1000)*(As*(22*(29/2^40+3/(23/10)^2/(384*2^24) / √(2*π*(23/10))))+N*(15/2/2^40)*(1+1/1000)+As*(3*Real.exp (-(23/10*(2*π-π*J/2^KM)^2/2))+4*Real.exp (-(11^2/(2*(23/10)))) / √(2*π*(23/10)))+(MB*(√2/2^40+3/2*(KM+1)/2^50)+As*(2*KM/2^40))+As*(√2/2^31+KM*(3/2/2^50+2/2^40))+(30/2^42 + √2/2^32)) ≤ Ea) ∧ ((1+1/1000)*As*(2*π*(1/2^31+(∑ i ∈ range 4, (Nat.choose J i : ℝ))/2^78+(∑ i ∈ range 5, (Nat.choose J i : ℝ))/2^(PL+RL)+2/2^78+(((J : ℝ)/2*H)^2/tc+(J : ℝ)/2*H)/2^69+(J : ℝ)^4/2^127+J/2^77)+((2*π/2^18)^2/2+37/2^40)+((J : ℝ)/2*H)^5*(1/(40*(tc-(J : ℝ)/2*H)^4)+1/(48*(tc-(J : ℝ)/2*H)^6))+2*π*((J : ℝ)/2)*(1/2^(KM+32)+1/2^64)) ≤ Eg) :=
 have _ := hJ'
 have _ := hKM4
 allowance_front_min be_eaF_def be_egF_def th1_def hN hN' (by omega) hJM hKM hH hfsh hT0 hT0' hJH hPL hRL
  hc4 hMB' hAs hsq hEa' hEg'
end
section
variable
 {be_nmin : Nat → Nat → Nat}
 (be_nmin_def : ∀ (a b : Nat), be_nmin a b = Bool.rec (motive := fun _ => Nat) b a (Nat.ble a b))
 {be_rlOf : Nat → Nat → Nat}
 (be_rlOf_def : ∀ (c4 J : Nat), be_rlOf c4 J = be_nmin 40 (Nat.sub 126 (Nat.log2 (Nat.mul c4 (Nat.mul (Nat.mul (Nat.div J 2) (Nat.div J 2)) (Nat.mul (Nat.div J 2) (Nat.div J 2)))))))
 {be_plOf : Nat → Nat}
 (be_plOf_def : ∀ (J : Nat), be_plOf J = be_nmin 78 (Nat.sub 94 (Nat.log2 J)))
include be_nmin_def in
lemma nmin_eq (a b : ℕ) : be_nmin a b = min a b := by
 rw [be_nmin_def]
 by_cases h : a ≤ b
 ·
  rw [Nat.ble_eq_true_of_le h, Nat.min_eq_left h]
 ·
  have : Nat.ble a b = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
  rw [this, Nat.min_eq_right (by omega)]
include be_nmin_def be_plOf_def in
theorem plOf_sound {J : ℕ} (hJ8 : 8 ≤ J) (hJ : J ≤ 2^(17 : ℕ)) :
  be_plOf J ≤ 78 ∧ 77 ≤ be_plOf J ∧ (J+1)*2^be_plOf J ≤ 2^96 := by
 have es : ∀ a b : ℕ, Nat.sub a b = a-b := fun _ _ => rfl
 rw [be_plOf_def, nmin_eq be_nmin_def, es]
 have h1 : J.log2 < 18 := (Nat.log2_lt (by omega)).2 (lt_of_le_of_lt hJ (by norm_num))
 have h2 : J < 2^(J.log2+1) := Nat.lt_log2_self
 refine ⟨min_le_left _ _, le_min (by norm_num) (by omega), ?_⟩
 calc
  (J+1)*2^min 78 (94-J.log2) ≤ 2^(J.log2+1)*2^(94-J.log2) :=
   Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _))
  _ = 2^95 := by rw [← pow_add]; congr 1; omega
  _ ≤ 2^96 := by norm_num
include be_nmin_def be_rlOf_def in
theorem rlOf_sound {c4 J k : ℕ} (hk : k ≤ 126) (hx : c4*(J/2)^4 < 2^k) :
  be_rlOf c4 J ≤ 40 ∧ min 40 (127-k) ≤ be_rlOf c4 J ∧
  c4*2^be_rlOf c4 J*(J/2)^4 < 2^127 ∧
  (be_rlOf c4 J = 40 ∨ 2^(126 : ℕ) ≤ c4*2^be_rlOf c4 J*(J/2)^4) := by
 have es : ∀ a b : ℕ, Nat.sub a b = a-b := fun _ _ => rfl
 have e : Nat.mul c4 (Nat.mul (Nat.mul (Nat.div J 2) (Nat.div J 2)) (Nat.mul (Nat.div J 2) (Nat.div J 2)))
   = c4*(J/2)^4 := by
  show c4*(J/2*(J/2)*(J/2*(J/2))) = _
  ring
 have e2 : ∀ r : ℕ, c4*2^r*(J/2)^4 = c4*(J/2)^4*2^r := fun r => by ring
 rw [be_rlOf_def, nmin_eq be_nmin_def, es, e, e2]
 obtain ⟨x, hx'⟩ : ∃ x, x = c4*(J/2)^4 := ⟨_, rfl⟩
 rw [← hx'] at hx ⊢
 rcases Nat.eq_zero_or_pos x with h0 | hpos
 ·
  subst h0
  simp
 ·
  have hl : x.log2 < k := (Nat.log2_lt hpos.ne').2 hx
  have h1 : 2^x.log2 ≤ x := Nat.log2_self_le hpos.ne'
  have h2 : x < 2^(x.log2+1) := Nat.lt_log2_self
  obtain ⟨l, hl'⟩ : ∃ l, l = x.log2 := ⟨_, rfl⟩
  rw [← hl'] at hl h1 h2 ⊢
  refine ⟨min_le_left _ _, le_min (min_le_left _ _) ((min_le_right _ _).trans (by omega)), ?_, ?_⟩
  ·
   calc
    x*2^min 40 (126-l) < 2^(l+1)*2^(126-l) :=
      Nat.mul_lt_mul_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _))
       (by positivity)
    _ = 2^127 := by rw [← pow_add]; congr 1; omega
  ·
   by_cases h40 : 40 ≤ 126-l
   ·
    exact Or.inl (min_eq_left h40)
   ·
    refine Or.inr ?_
    rw [min_eq_right (by omega)]
    calc
     2^126 = 2^l*2^(126-l) := by rw [← pow_add]; congr 1; omega
     _ ≤ x*2^(126-l) := Nat.mul_le_mul_right _ h1
end
section
variable
 {bb_lane : ℕ → ℕ → ℕ → ℕ}
 {nx_fin : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool}
 {sc_seedOK : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
 {bh_gLo : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat}
 (bh_gLo_def : ∀ (gl : Nat → Nat) (RS CH j q : Nat), bh_gLo gl RS CH j q = Nat.sub (Nat.add (Nat.mul (Nat.sub RS q) (gl j)) (Nat.mul q (gl (Nat.succ j)))) CH)
 {bh_gHi : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat}
 (bh_gHi_def : ∀ (gl : Nat → Nat) (RS CH j q : Nat), bh_gHi gl RS CH j q = Nat.add (Nat.add (Nat.mul (Nat.sub RS q) (gl j)) (Nat.mul q (gl (Nat.succ j)))) CH)
 {bh_sgL : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 {bh_sgH : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 {bh_sgChk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool}
 (bh_sgChk_def : ∀ (P K b A0 A1 glo ghi L H B u : Nat) (rest : Bool), bh_sgChk P K b A0 A1 glo ghi L H B u rest = and (Nat.ble (Nat.add (Nat.mul (Nat.add L A1) (Nat.mul P glo)) (Nat.mul K (Nat.add b A0))) (Nat.add (Nat.mul K u) (Nat.mul B (Nat.mul P glo)))) (and (Nat.ble (Nat.add (Nat.mul (Nat.add L A1) (Nat.mul P ghi)) (Nat.mul K (Nat.add b A0))) (Nat.add (Nat.mul K u) (Nat.mul B (Nat.mul P ghi)))) (and (Nat.ble (Nat.add (Nat.mul K (Nat.add u A0)) (Nat.mul (Nat.add B A1) (Nat.mul P glo))) (Nat.add (Nat.mul H (Nat.mul P glo)) (Nat.mul K b))) (and (Nat.ble (Nat.add (Nat.mul K (Nat.add u A0)) (Nat.mul (Nat.add B A1) (Nat.mul P ghi))) (Nat.add (Nat.mul H (Nat.mul P ghi)) (Nat.mul K b))) rest))))
 {bh_sgl : (Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool) → (Nat → Nat) → (Nat → Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Bool}
 (bh_sgl_def : ∀ (fin : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool) (gl : Nat → Nat) (Tf : Nat → Nat → Nat) (RS N DEN A0 A1 CH P K b B : Nat) (j q : Nat) (sg : Bool) (u : Nat), bh_sgl fin gl Tf RS N DEN A0 A1 CH P K b B j q sg u = (fun (glo ghi : Nat) => (fun (L H : Nat) => bh_sgChk P K b A0 A1 glo ghi L H B u (fin (Tf j q) DEN N L H B sg)) (bh_sgL P K b B A0 A1 glo ghi u) (bh_sgH P K b B A0 A1 glo ghi u)) (bh_gLo gl RS CH j q) (bh_gHi gl RS CH j q))
 {be_j0Of : Nat → Nat → Nat}
 {be_jOf : Nat → Nat → Nat}
 {be_kmOf : Nat → Nat}
 {be_kkOf : Nat → Nat}
 {be_shapeOK : Nat → Nat → Nat → Bool}
 (be_shapeOK_def : ∀ (N J KM : Nat), be_shapeOK N J KM = and (Nat.beq (Nat.mod J 2) 0) (and (and (Nat.ble 8 J) (Nat.ble 1024 J)) (and (Nat.ble J 131072) (and (Nat.ble (Nat.mul 2 J) (Nat.shiftLeft 1 KM)) (and (Nat.ble (Nat.succ (Nat.shiftLeft 1 KM)) (Nat.mul 4 J)) (and (Nat.ble 7 KM) (and (Nat.ble KM 18) (and (Nat.ble 40 N) (Nat.ble N 1545)))))))))
 {be_rangeOK : Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 {be_dTab : Nat → Nat}
 {be_dOK : Nat → Nat → Bool}
 {be_psiTab : Nat}
 {be_psiOK : Bool}
 {be_sqOK : Nat → Bool}
 {be_rho : Nat → Nat → Nat → Nat}
 {be_eAbs : Nat → Nat → Nat → Nat}
 {be_er40 : Nat → Nat → Nat → Nat → Nat}
 {be_segTab : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 {be_segChk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 {be_fitOK : Nat → Nat → Nat → Bool}
 {be_hook : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Bool}
 (be_hook_def : ∀ (N sh j0 KM eA er G : Nat), be_hook N sh j0 KM eA er G = bh_sgl nx_fin (bb_lane 96 G) (fun j q : Nat => Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add j0 j) 64) q) 7) (Nat.mul 4 sh)) 64 N 1024 eA (Nat.mul 256 er) (Nat.add 6721 (Nat.div (Nat.shiftLeft 12 46) (Nat.shiftLeft 1 (Nat.mul 2 KM)))) 4722366482869645213696 19807040628566084398385987584 19807040628566084398385987584 72057594037927936)
 {be_backE : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Nat → Nat → Bool}
 {be_frontE : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool}
 {be_blockK : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool}
 (be_blockK_def : ∀ (tab ds inv2pi ln2 ln2pi lam ST N sh j0 J KM mc plist np posA posB n : Nat) (sA : Bool), be_blockK tab ds inv2pi ln2 ln2pi lam ST N sh j0 J KM mc plist np posA posB n sA = and (and (Nat.ble sh 6) (and (and (be_shapeOK N J KM) (be_sqOK N)) (be_rangeOK N sh j0 posA posB n))) (and (sc_seedOK tab ln2 ln2pi mc 112 8 N 40 (be_kkOf mc) 14 1180591620717411303424) (and be_psiOK (and (be_dOK N (be_dTab N)) (and (be_segChk N sh j0 J (be_segTab N sh j0 J be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM)) be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM)) (and (be_fitOK (Nat.add 9903520314283042199192993792 (be_eAbs N lam KM)) (be_segTab N sh j0 J be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM)) posB) (be_frontE tab ds inv2pi ln2 ln2pi N J KM mc (be_backE ds lam ST N sh j0 J KM plist np posA posB n sA))))))))
 {be_blockJ : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool}
 (be_blockJ_def : ∀ (tab ds inv2pi ln2 ln2pi lam ST N sh j0 J plist np posA posB n : Nat) (sA : Bool), be_blockJ tab ds inv2pi ln2 ln2pi lam ST N sh j0 J plist np posA posB n sA = be_blockK tab ds inv2pi ln2 ln2pi lam ST N sh j0 J (be_kmOf J) (Nat.add (Nat.mul (Nat.add j0 (Nat.div J 2)) 112) sh) plist np posA posB n sA)
 {be_blockOK : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (be_blockOK_def : ∀ (tab ds inv2pi ln2 ln2pi lam ST N sh plist np posA posB n s : Nat), be_blockOK tab ds inv2pi ln2 ln2pi lam ST N sh plist np posA posB n s = be_blockJ tab ds inv2pi ln2 ln2pi lam ST N sh (be_j0Of N sh) (be_jOf N sh) plist np posA posB n (Nat.beq (Nat.mod s 2) 0))
include be_blockOK_def be_blockJ_def in
theorem blockOK_blockK {tab ds inv2pi ln2 ln2pi lam ST N sh plist np posA posB n s : ℕ} :
  be_blockOK tab ds inv2pi ln2 ln2pi lam ST N sh plist np posA posB n s
   = be_blockK tab ds inv2pi ln2 ln2pi lam ST N sh (be_j0Of N sh) (be_jOf N sh) (be_kmOf (be_jOf N sh))
    (Nat.add (Nat.mul (Nat.add (be_j0Of N sh) (Nat.div (be_jOf N sh) 2)) 112) sh)
    plist np posA posB n (Nat.beq (Nat.mod s 2) 0) ∧
  Nat.beq (Nat.mod s 2) 0 = decide (s%2 = 0) ∧
  Nat.add (Nat.mul (Nat.add (be_j0Of N sh) (Nat.div (be_jOf N sh) 2)) 112) sh
   = (be_j0Of N sh+be_jOf N sh/2)*112+sh := by
 refine ⟨?_, ?_, rfl⟩
 ·
  rw [be_blockOK_def, be_blockJ_def]
 ·
  show Nat.beq (s%2) 0 = decide (s%2 = 0)
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;> rw [h] <;> rfl
include be_blockK_def in
theorem blockK_parts {tab ds inv2pi ln2 ln2pi lam ST N sh j0 J KM mc plist np posA posB n : ℕ} {sA : Bool}
  (h : be_blockK tab ds inv2pi ln2 ln2pi lam ST N sh j0 J KM mc plist np posA posB n sA = true) :
  sh ≤ 6 ∧ be_shapeOK N J KM = true ∧ be_sqOK N = true ∧ be_rangeOK N sh j0 posA posB n = true ∧
  sc_seedOK tab ln2 ln2pi mc 112 8 N 40 (be_kkOf mc) 14 1180591620717411303424 = true ∧
  be_psiOK = true ∧ be_dOK N (be_dTab N) = true ∧
  be_segChk N sh j0 J
   (be_segTab N sh j0 J be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM))
   be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM) = true ∧
  be_fitOK (Nat.add 9903520314283042199192993792 (be_eAbs N lam KM))
   (be_segTab N sh j0 J be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM)) posB = true ∧
  be_frontE tab ds inv2pi ln2 ln2pi N J KM mc
   (be_backE ds lam ST N sh j0 J KM plist np posA posB n sA) = true := by
 rw [be_blockK_def] at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨h1, ⟨h2, h3⟩, h4⟩, h5, h6, h7, h8, h9, h10⟩ := h
 exact ⟨Nat.le_of_ble_eq_true h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
include be_shapeOK_def in
theorem shape_sound {N J KM : ℕ} (h : be_shapeOK N J KM = true) :
  2 ∣ J ∧ 8 ≤ J ∧ 1024 ≤ J ∧ J ≤ 2^(17 : ℕ) ∧ 2*J ≤ 2^KM ∧ 2^KM < 4*J ∧ 7 ≤ KM ∧
  KM ≤ 18 ∧ 40 ≤ N ∧ N ≤ 1545 := by
 have e : Nat.shiftLeft 1 KM = 2^KM := Nat.one_shiftLeft KM
 rw [be_shapeOK_def, e] at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨h1, ⟨h2, h2'⟩, h3, h4, h5, h6, h7, h8, h9⟩ := h
 exact ⟨Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h1), Nat.le_of_ble_eq_true h2,
  Nat.le_of_ble_eq_true h2', Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4,
  Nat.le_of_ble_eq_true h5, Nat.le_of_ble_eq_true h6, Nat.le_of_ble_eq_true h7,
  Nat.le_of_ble_eq_true h8, Nat.le_of_ble_eq_true h9⟩
theorem ds_divmod {cD cS : ℕ → ℕ → ℕ → ℕ}
  (cD_def : ∀ ds cw b : ℕ, cD ds cw b = (ds>>>(2*cw*b))&&&(1<<<cw-1))
  (cS_def : ∀ ds cw b : ℕ, cS ds cw b = (ds>>>(2*cw*b+cw))&&&(1<<<cw-1)) {ds : ℕ}
  (h : ∀ b, 1 ≤ b → b ≤ 72 →
   |(cD ds 96 b : ℝ)-2^80*(1-Real.cos (2*π/2^b))| ≤ 1 ∧
   |(cS ds 96 b : ℝ)-2^80*Real.sin (2*π/2^b)| ≤ 1 ∧
   cD ds 96 b ≤ 2^(80+1) ∧ cS ds 96 b ≤ 2^80) :
  ∀ b, 1 ≤ b → b ≤ 72 → |((ds/2^(192*b)%2^96 : ℕ) : ℝ)-2^80*(1-Real.cos (2*π/2^b))| ≤ 1 ∧ |((ds/2^(192*b+96)%2^96 : ℕ) : ℝ)-2^80*Real.sin (2*π/2^b)| ≤ 1 := by
 intro b hb1 hb2
 obtain ⟨h1, h2, -, -⟩ := h b hb1 hb2
 have eD : cD ds 96 b = ds/2^(192*b)%2^96 := by
  rw [cD_def, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
 have eS : cS ds 96 b = ds/2^(192*b+96)%2^96 := by
  rw [cS_def, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
 rw [← eD, ← eS]
 exact ⟨h1, h2⟩
include be_hook_def bh_sgl_def bh_sgChk_def bh_gLo_def bh_gHi_def in
theorem hook_single_def {N sh j0 KM eA er G RS DEN A0 A1 CH P K b : ℕ}
  {fin : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool} {single : ℕ → ℕ → Bool → ℕ → Bool} {gl : ℕ → ℕ}
  (hsingle : single = be_hook N sh j0 KM eA er G) (hfin : fin = nx_fin) (hgl : gl = bb_lane 96 G)
  (hRS : RS = 64) (hDEN : DEN = 1024) (hA0 : A0 = eA) (hA1 : A1 = Nat.mul 256 er)
  (hCH : CH = Nat.add 6721 (Nat.div (Nat.shiftLeft 12 46) (Nat.shiftLeft 1 (Nat.mul 2 KM))))
  (hP : P = 2^(72 : ℕ)) (hK : K = 2^(94 : ℕ)) (hb : b = 2^(94 : ℕ)) :
  ∃ (Lf Hf Bf : ℕ → ℕ → ℕ → ℕ) (Tf : ℕ → ℕ → ℕ),
   (∀ j q, Tf j q = ((j0+j)*64+q)*7+4*sh) ∧
   ∀ (j q : ℕ) (sg : Bool) (u : ℕ), single j q sg u = (Nat.ble ((Lf j q u+A1)*(P*((RS-q)*gl j+q*gl (j+1)-CH))+K*(b+A0)) (K*u+Bf j q u*(P*((RS-q)*gl j+q*gl (j+1)-CH))) && (Nat.ble ((Lf j q u+A1)*(P*((RS-q)*gl j+q*gl (j+1)+CH))+K*(b+A0)) (K*u+Bf j q u*(P*((RS-q)*gl j+q*gl (j+1)+CH))) && (Nat.ble (K*(u+A0)+(Bf j q u+A1)*(P*((RS-q)*gl j+q*gl (j+1)-CH))) (Hf j q u*(P*((RS-q)*gl j+q*gl (j+1)-CH))+K*b) && (Nat.ble (K*(u+A0)+(Bf j q u+A1)*(P*((RS-q)*gl j+q*gl (j+1)+CH))) (Hf j q u*(P*((RS-q)*gl j+q*gl (j+1)+CH))+K*b) && fin (Tf j q) DEN N (Lf j q u) (Hf j q u) (Bf j q u) sg)))) := by
 refine ⟨fun j q u => bh_sgL P K b (2^56) A0 A1 (bh_gLo gl RS CH j q) (bh_gHi gl RS CH j q) u,
  fun j q u => bh_sgH P K b (2^56) A0 A1 (bh_gLo gl RS CH j q) (bh_gHi gl RS CH j q) u,
  fun _ _ _ => 2^56, fun j q => ((j0+j)*64+q)*7+4*sh, fun _ _ => rfl, fun j q sg u => ?_⟩
 subst hsingle hfin hgl hRS hDEN hA0 hA1 hCH hP hK hb
 simp only [be_hook_def, bh_sgl_def, bh_sgChk_def, bh_gLo_def, bh_gHi_def]; rfl
end
end
end EntryCov
-- The number of terms on a block.
-- Seed facts (c) and (d) of the lane soundness layer: the linearised phase of the Riemann-Siegel
-- main sum on a block, and the constancy of the number of terms on a block.
-- theta(t) = t/2 log(t/(2 pi)) - t/2 - pi/8 + 1/(48 t),
-- theta'(t) = 1/2 log(t/(2 pi)) - 1/(48 t^2),  theta''(t) = 1/(2 t) + 1/(24 t^3).
-- The four statements asked for by the lane layer (work/lane-soundness/UnassignedFacts.lean), word for word:
-- SeedFacts.phase_linear    : |theta(t) - theta(tc) - theta'(tc)(t - tc)| <= (t - tc)^2 (1/(4 T0) + 1/(48 T0^3))
-- SeedFacts.phase_block     : fact (c) on a block t0 + j h, j < J, linearised at the centre t0 + (J/2) h
-- SeedFacts.floor_sqrt_eq   : floor(sqrt(t/(2 pi))) = N from 2 pi N^2 <= t < 2 pi (N+1)^2
-- SeedFacts.floor_sqrt_block: fact (d) from two rational inequalities with 3.141592 < pi < 3.141593
-- More general forms:
-- SeedFacts.theta_lin_bound : 0 <= theta(t) - theta(tc) - theta'(tc)(t - tc)
-- <= (1/(2 t0) + 1/(24 t0^3)) (t - tc)^2 / 2   for 0 < t0 <= tc, t0 <= t
-- SeedFacts.seed_phase      : fact (c) with any base point t0 + m h and errors e0, e1 allowed on psi0, psi1
-- SeedFacts.seed_phase_exact: fact (c) with psi0, psi1 the exact linearisation at t0 + m h
-- SeedFacts.seed_phase_term : the same bound with the term - t log n included (it does not depend on n)
-- SeedFacts.seed_floor      : fact (d) from any bounds plo <= pi <= phi and the end points of the block
-- SeedFacts.seed_floor_d20  : fact (d) with the 20-digit bounds for pi built in
-- No definitions; lemmas only.
namespace SeedFacts
open Real
section
variable {N : ℕ}

theorem floor_sqrt_eq {t : ℝ} {N : ℕ} (h1 : 2*Real.pi*(N : ℝ)^2 ≤ t)
  (h2 : t < 2*Real.pi*((N : ℝ)+1)^2) : ⌊√(t/(2*Real.pi))⌋₊ = N := by
 have hpi : 0 < 2*π := by positivity
 rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
 constructor
 ·
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hpi]
  linarith
 ·
  rw [Real.sqrt_lt' (by positivity)]
  rw [div_lt_iff₀ hpi]
  linarith
theorem floor_sqrt_block {t₀ t₁ t : ℝ} {N : ℕ} (h1 : 2*3.141593*(N : ℝ)^2 ≤ t₀)
  (h2 : t₁ < 2*3.141592*((N : ℝ)+1)^2) (ht₀ : t₀ ≤ t) (ht₁ : t ≤ t₁) :
  ⌊√(t/(2*Real.pi))⌋₊ = N := by
 have hlo := Real.pi_gt_d6
 have hhi := Real.pi_lt_d6
 have hN2 : 0 ≤ (N : ℝ)^2 := sq_nonneg _
 have hN12 : 0 ≤ ((N : ℝ)+1)^2 := sq_nonneg _
 apply floor_sqrt_eq
 ·
  have a1 : 2*π*(N : ℝ)^2 ≤ 2*3.141593*(N : ℝ)^2 := by
   have := mul_le_mul_of_nonneg_right hhi.le hN2
   linarith
  linarith
 ·
  have a1 : 2*3.141592*((N : ℝ)+1)^2 ≤ 2*π*((N : ℝ)+1)^2 := by
   have := mul_le_mul_of_nonneg_right hlo.le hN12
   linarith
  linarith
theorem seed_floor {N J : ℕ} {t₀ h plo phi : ℝ} (hh : 0 ≤ h) (hlo : plo ≤ π)
  (hhi : π ≤ phi) (h1 : 2*phi*(N : ℝ)^2 ≤ t₀)
  (h2 : t₀+J*h < 2*plo*((N : ℝ)+1)^2) :
  ∀ j : ℕ, j ≤ J → ⌊√((t₀+j*h)/(2*π))⌋₊ = N := by
 intro j hj
 have hjr : (j : ℝ) ≤ J := by exact_mod_cast hj
 have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
 have hN2 : 0 ≤ (N : ℝ)^2 := sq_nonneg _
 have hN12 : 0 ≤ ((N : ℝ)+1)^2 := sq_nonneg _
 apply floor_sqrt_eq
 ·
  have a1 : 2*π*(N : ℝ)^2 ≤ 2*phi*(N : ℝ)^2 := by
   have := mul_le_mul_of_nonneg_right hhi hN2
   linarith
  have a2 : 0 ≤ (j : ℝ)*h := mul_nonneg hj0 hh
  linarith
 ·
  have a1 : 2*plo*((N : ℝ)+1)^2 ≤ 2*π*((N : ℝ)+1)^2 := by
   have := mul_le_mul_of_nonneg_right hlo hN12
   linarith
  have a2 : (j : ℝ)*h ≤ J*h := mul_le_mul_of_nonneg_right hjr hh
  linarith
theorem seed_floor_d20 {N J : ℕ} {t₀ h : ℝ} (hh : 0 ≤ h)
  (h1 : 2*(314159265358979323847/100000000000000000000 : ℝ)*(N : ℝ)^2 ≤ t₀)
  (h2 : t₀+J*h < 2*(314159265358979323846/100000000000000000000 : ℝ)*((N : ℝ)+1)^2) :
  ∀ j : ℕ, j ≤ J → ⌊√((t₀+j*h)/(2*π))⌋₊ = N := by
 have hlo : (314159265358979323846/100000000000000000000 : ℝ) ≤ π := by
  have := Real.pi_gt_d20
  norm_num at this ⊢
  linarith
 have hhi : π ≤ (314159265358979323847/100000000000000000000 : ℝ) := by
  have := Real.pi_lt_d20
  norm_num at this ⊢
  linarith
 exact seed_floor hh hlo hhi h1 h2
end
end SeedFacts
-- Composition of a batch block: its back end, and the block from the entry point's check.
namespace Compose
open Finset Real
theorem neg_one_pow_of_even {i : ℕ} (h : i%2 = 0) : (-1 : ℝ)^i = 1 :=
 (Nat.even_iff.mpr h).neg_one_pow
theorem neg_one_pow_of_odd {i : ℕ} (h : i%2 = 1) : (-1 : ℝ)^i = -1 :=
 (Nat.odd_iff.mpr h).neg_one_pow
theorem test_P {W d tp : ℕ} {u : ℤ} (hW : 3 ≤ W) (hd : (d : ℤ) = u+2^(W-2))
  (hb : 2^(W-1) ≤ d+(2^(W-2)+2^(W-3))-tp) : (tp : ℤ)-2^(W-3) ≤ u := by
 have h1 : 2^(W-1) = 2*2^(W-2) := by rw [← pow_succ']; congr 1; omega
 have h2 : 2^(W-2) = 2*2^(W-3) := by rw [← pow_succ']; congr 1; omega
 have h2' : ((2 : ℤ)^(W-2)) = 2*2^(W-3) := by exact_mod_cast h2
 have h3 : ((2^(W-3) : ℕ) : ℤ) = 2^(W-3) := by push_cast; rfl
 have hz : 0 < 2^(W-3) := by positivity
 generalize (2 : ℤ)^(W-2) = y at hd h2'
 generalize (2 : ℤ)^(W-3) = z at h2' h3 ⊢
 omega
theorem test_Q {W d tn : ℕ} {u : ℤ} (hW : 3 ≤ W) (hd : (d : ℤ) = u+2^(W-2))
  (hb : 2^(W-1) ≤ 2^(W-1)+2^(W-2)+2^(W-3)-tn-d) : (tn : ℤ)-2^(W-3) ≤ -u := by
 have h1 : 2^(W-1) = 2*2^(W-2) := by rw [← pow_succ']; congr 1; omega
 have h2 : 2^(W-2) = 2*2^(W-3) := by rw [← pow_succ']; congr 1; omega
 have h2' : ((2 : ℤ)^(W-2)) = 2*2^(W-3) := by exact_mod_cast h2
 have h3 : ((2^(W-3) : ℕ) : ℤ) = 2^(W-3) := by push_cast; rfl
 have hz : 0 < 2^(W-3) := by positivity
 generalize (2 : ℤ)^(W-2) = y at hd h2'
 generalize (2 : ℤ)^(W-3) = z at h2' h3 ⊢
 omega
theorem lane_form {g th : ℝ → ℝ} {a c T0 H S E0 E1 u : ℝ} {t₀ h : ℚ} {RS j q N : ℕ}
  (g_def : ∀ x : ℝ, g x = Real.exp (-(a*(x-c)^2/2)))
  (th_def : ∀ u : ℝ, th u = u/2*Real.log (u/(2*Real.pi))-u/2-Real.pi/8+1/(48*u))
  (hRS : 0 < RS) (hT : T0 = (t₀ : ℝ)) (hH : H = (h : ℝ)*RS)
  (hb : |u-S*(g ((j : ℝ)+(q : ℝ)/RS) * ∑ n ∈ Icc 1 N,
    Real.cos (th (T0+((j : ℝ)+(q : ℝ)/RS)*H)
     - (T0+((j : ℝ)+(q : ℝ)/RS)*H)*Real.log n) / √(n : ℝ))|
   ≤ S*(E0+E1*g ((j : ℝ)+(q : ℝ)/RS))) :
  ∀ t : ℝ, t = ((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ) →
   |u-S*(Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2)) *
     ∑ n ∈ Icc 1 N, Real.cos (t/2*Real.log (t/(2*Real.pi))-t/2
      - Real.pi/8+1/(48*t)-t*Real.log n) / √(n : ℝ))|
    ≤ S*(E0+E1*Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2))) := by
 intro t ht
 have hR : (0 : ℝ) < RS := by exact_mod_cast hRS
 have e : T0+((j : ℝ)+(q : ℝ)/RS)*H = t := by
  rw [ht, hT, hH]; push_cast; field_simp
 rw [e, g_def, th_def] at hb
 exact hb
theorem hre_of_F {g th : ℝ → ℝ} {F : ℝ → ℂ} {N FP : ℕ} {T0 H i B : ℝ} {ξ η : ℤ}
  (F_def : ∀ x : ℝ, F x = (g x : ℂ) * ∑ n ∈ Icc 1 N,
   Complex.exp (((th (T0+x*H)-(T0+x*H)*Real.log n : ℝ) : ℂ)*Complex.I)/((√(n : ℝ) : ℝ) : ℂ))
  (h : ‖((ξ : ℂ)+(η : ℂ)*Complex.I)-(2 : ℂ)^FP*F i‖ ≤ B) :
  |(ξ : ℝ)-2^FP*(g i * ∑ n ∈ Icc 1 N,
    Real.cos (th (T0+i*H)-(T0+i*H)*Real.log n) / √(n : ℝ))| ≤ B := by
 refine le_trans ?_ h
 have e : ∀ n : ℕ, Complex.exp (((th (T0+i*H)-(T0+i*H)*Real.log n : ℝ) : ℂ)*Complex.I)
    / ((√(n : ℝ) : ℝ) : ℂ)
   = ((Real.cos (th (T0+i*H)-(T0+i*H)*Real.log n) / √(n : ℝ) : ℝ) : ℂ)
    + ((Real.sin (th (T0+i*H)-(T0+i*H)*Real.log n) / √(n : ℝ) : ℝ) : ℂ)*Complex.I := by
  intro n
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring
 have e2 : ((ξ : ℂ)+(η : ℂ)*Complex.I)-(2 : ℂ)^FP*F i
   = (((ξ : ℝ)-2^FP*(g i * ∑ n ∈ Icc 1 N,
     Real.cos (th (T0+i*H)-(T0+i*H)*Real.log n) / √(n : ℝ)) : ℝ) : ℂ)
    + (((η : ℝ)-2^FP*(g i * ∑ n ∈ Icc 1 N,
     Real.sin (th (T0+i*H)-(T0+i*H)*Real.log n) / √(n : ℝ)) : ℝ) : ℂ)*Complex.I := by
  rw [F_def, sum_congr rfl (fun n _ => e n), sum_add_distrib, ← sum_mul]
  push_cast
  ring
 rw [e2]
 have := Complex.abs_re_le_norm ((((ξ : ℝ)-2^FP*(g i * ∑ n ∈ Icc 1 N,
     Real.cos (th (T0+i*H)-(T0+i*H)*Real.log n) / √(n : ℝ)) : ℝ) : ℂ)
    + (((η : ℝ)-2^FP*(g i * ∑ n ∈ Icc 1 N,
     Real.sin (th (T0+i*H)-(T0+i*H)*Real.log n) / √(n : ℝ)) : ℝ) : ℂ)*Complex.I)
 rwa [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero] at this
theorem neg_one_pow_eq {i j : ℕ} (h : (i+j)%2 = 0) : (-1 : ℝ)^i = (-1)^j := by
 rcases Nat.mod_two_eq_zero_or_one i with a | a
 ·
  rw [neg_one_pow_of_even a, neg_one_pow_of_even (by omega)]
 ·
  rw [neg_one_pow_of_odd a, neg_one_pow_of_odd (by omega)]
theorem close_pts {C : ℚ → ℕ → Prop} {Q N : ℕ} {Cc : ℝ} {lo hi LO HI sa sb : ℕ → ℝ}
  (hC : ∀ (τ : ℚ) (i : ℕ), (5*(τ : ℝ)^(-(3/4 : ℝ)) < (-1 : ℝ)^i *
   (2 * ∑ n ∈ Icc 1 ⌊√((τ : ℝ)/(2*π))⌋₊, cos ((τ : ℝ)/2*log ((τ : ℝ)/(2*π))-(τ : ℝ)/2-π/8+1/(48*(τ : ℝ))-(τ : ℝ)*log n) / √(n : ℝ)
    + (-1)^(⌊√((τ : ℝ)/(2*π))⌋₊ + 1)*((τ : ℝ)/(2*π))^(-(1/4 : ℝ)) *
      (cos (2*π*((√((τ : ℝ)/(2*π)) - ⌊√((τ : ℝ)/(2*π))⌋₊)^2
        - (√((τ : ℝ)/(2*π)) - ⌊√((τ : ℝ)/(2*π))⌋₊)-1/16))
       / cos (2*π*(√((τ : ℝ)/(2*π))
        - ⌊√((τ : ℝ)/(2*π))⌋₊))))) → C τ i)
  (hcosq : ∀ τ : ℚ, 0 < τ → cos (2*π*(√((τ : ℝ)/(2*π)) - ⌊√((τ : ℝ)/(2*π))⌋₊)) ≠ 0)
  (hQ : 0 < Q) (hCc : Cc = 4*(Q : ℝ))
  (htab : ∀ i ≤ 4*Q, (i ≠ Q → i ≠ 3*Q →
     lo i ≤ cos (2*π*(((i : ℝ)/Cc)^2-((i : ℝ)/Cc)-1/16))/cos (2*π*((i : ℝ)/Cc)) ∧
     cos (2*π*(((i : ℝ)/Cc)^2-((i : ℝ)/Cc)-1/16))/cos (2*π*((i : ℝ)/Cc)) ≤ hi i) ∧
   (i = Q ∨ i = 3*Q → lo i ≤ 1/2 ∧ 1/2 ≤ hi i))
  (hLO : ∀ m : ℕ, m < 4*Q → ∀ i, m ≤ i+1 → i ≤ m+1 → LO m ≤ lo i)
  (hHI : ∀ m : ℕ, m < 4*Q → ∀ i, m ≤ i+1 → i ≤ m+1 → hi i ≤ HI m)
  (hsa : ∀ m : ℕ, m < 4*Q → ((m : ℝ)-1)/Cc ≤ sa m) (hsb : ∀ m : ℕ, m < 4*Q → sb m ≤ ((m : ℝ)+1)/Cc) :
  (∀ (τ : ℚ) (i m : ℕ), 0 < τ → m < 4*Q → ⌊√((τ : ℝ)/(2*π))⌋₊ = N →
   sa m ≤ √((τ : ℝ)/(2*π)) - ⌊√((τ : ℝ)/(2*π))⌋₊ →
   √((τ : ℝ)/(2*π)) - ⌊√((τ : ℝ)/(2*π))⌋₊ < sb m → (i+N)%2 = 1 →
   5*(τ : ℝ)^(-(3/4 : ℝ))-LO m*((τ : ℝ)/(2*π))^(-(1/4 : ℝ))
     < (-1 : ℝ)^i*(2 * ∑ n ∈ Icc 1 N, cos ((τ : ℝ)/2*log ((τ : ℝ)/(2*π))-(τ : ℝ)/2-π/8+1/(48*(τ : ℝ))-(τ : ℝ)*log n) / √(n : ℝ)) → C τ i) ∧
  (∀ (τ : ℚ) (i m : ℕ), 0 < τ → m < 4*Q → ⌊√((τ : ℝ)/(2*π))⌋₊ = N →
   sa m ≤ √((τ : ℝ)/(2*π)) - ⌊√((τ : ℝ)/(2*π))⌋₊ →
   √((τ : ℝ)/(2*π)) - ⌊√((τ : ℝ)/(2*π))⌋₊ < sb m → (i+N)%2 = 0 →
   5*(τ : ℝ)^(-(3/4 : ℝ))+HI m*((τ : ℝ)/(2*π))^(-(1/4 : ℝ))
     < (-1 : ℝ)^i*(2 * ∑ n ∈ Icc 1 N, cos ((τ : ℝ)/2*log ((τ : ℝ)/(2*π))-(τ : ℝ)/2-π/8+1/(48*(τ : ℝ))-(τ : ℝ)*log n) / √(n : ℝ)) → C τ i) := by
 have hps : ∀ (τ : ℚ) (m : ℕ), 0 < τ → m < 4*Q →
   sa m ≤ √((τ : ℝ)/(2*π)) - ⌊√((τ : ℝ)/(2*π))⌋₊ →
   √((τ : ℝ)/(2*π)) - ⌊√((τ : ℝ)/(2*π))⌋₊ < sb m → _ :=
  fun τ m hτ hm h1 h2 => BackThr.psi_seg hQ hCc hm htab (hLO m hm) (hHI m hm) (hcosq τ hτ)
   (sub_nonneg.mpr (Nat.floor_le (Real.sqrt_nonneg _))) ((hsa m hm).trans h1) (h2.le.trans (hsb m hm))
 constructor
 ·
  intro τ i m hτ hm hN h1 h2 hp hB
  refine hC τ i (PsiBound.rs_point_same_of_le (by exact_mod_cast hτ)
   (by rw [hN]; exact neg_one_pow_eq (by omega)) (hps τ m hτ hm h1 h2).1 hB ?_)
  rw [hN]
 ·
  intro τ i m hτ hm hN h1 h2 hp hB
  refine hC τ i (PsiBound.rs_point_opp_of_le (by exact_mod_cast hτ)
   (by rw [hN, pow_succ, mul_neg_one, neg_neg]; exact neg_one_pow_eq (by omega)) (hps τ m hτ hm h1 h2).2 hB ?_)
  rw [hN]
section
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bb_lane : Nat → Nat → Nat → Nat}
 (bb_lane_def : ∀ (W V j : Nat), bb_lane W V j = Nat.land (Nat.shiftRight V (Nat.mul j W)) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_bulk0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bulk0_def : ∀ (W FT L Bc oJ X : Nat), bb_bulk0 W FT L Bc oJ X = Nat.shiftLeft (Nat.add (Nat.shiftLeft X FT) (Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.shiftLeft Bc FT)) oJ)) (Nat.mul L W))
include pack_def lane_def bb_lane_def in
theorem bb_lane_pack {W J : ℕ} {x : ℕ → ℕ} (hx : ∀ j < J, x j < 2^W) {j : ℕ} (hj : j < J) :
  bb_lane W (pack W J x) j = x j := by
 rw [bb_lane_def]
 show (pack W J x>>>(j*W))&&&(1<<<W-1) = _
 rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, mul_comm j W,
  ← lane_def, Lane.lane_pack pack_def lane_def hx hj]
include pack_def ones_def bb_bulk0_def in
theorem bulk0_lanes {W FT L J Bc X : ℕ} {x : ℕ → ℕ} (hW : 3 ≤ W) (hX : X = pack W J x)
  (hx : ∀ j < J, x j ≤ 2*Bc) (hfit : Bc*2^FT ≤ 2^(W-3)) :
  ∃ d : ℕ → ℕ, bb_bulk0 W FT L Bc (ones W J) X = pack W (J+2*L) d ∧
   (∀ i < J+2*L, d i+(2^(W-2)+2^(W-3)) < 2^W) ∧
   ∀ j < J, (d (j+L) : ℤ) = 2^FT*((x j : ℤ)-Bc)+2^(W-2) := by
 have h0 : 2^W = 2*2^(W-1) := by rw [← pow_succ']; congr 1; omega
 have h1 : 2^(W-1) = 2*2^(W-2) := by rw [← pow_succ']; congr 1; omega
 have h2 : 2^(W-2) = 2*2^(W-3) := by rw [← pow_succ']; congr 1; omega
 have hz : 0 < 2^(W-3) := by positivity
 refine ⟨_, by rw [hX]; exact Lane.bulk0_pack pack_def ones_def bb_bulk0_def W FT L Bc J x, ?_, ?_⟩
 ·
  intro i hi
  split_ifs with ha hb
  ·
   omega
  ·
   have hxx : 2^FT*x (i-L) ≤ 2*(Bc*2^FT) := by
    calc
     2^FT*x (i-L) ≤ 2^FT*(2*Bc) := Nat.mul_le_mul_left _ (hx _ (by omega))
     _ = 2*(Bc*2^FT) := by ring
   omega
  ·
   omega
 ·
  intro j hj
  rw [if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel]
  push_cast [Nat.cast_sub (show Bc*2^FT ≤ 2^(W-2) by omega)]
  ring
end
theorem block_core
  {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bits : ℕ → ℕ → (ℕ → Bool) → ℕ}
 (bits_def : ∀ (w J : ℕ) (p : ℕ → Bool), bits w J p = pack w J (fun j => if p j then 1 else 0))
 {lastIs : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool}
 (lastIs_zero : ∀ (p q : ℕ → Bool), lastIs p q 0 = false)
 (lastIs_succ : ∀ (p q : ℕ → Bool) (j : ℕ), lastIs p q (j+1) = if p j then true else if q j then false else lastIs p q j)
 {altCount : (ℕ → Bool) → (ℕ → Bool) → ℕ → ℕ}
 (altCount_def : ∀ (p q : ℕ → Bool) (J : ℕ), altCount p q J = ((range J).filter (fun j => q j = true ∧ lastIs p q j = true)).card+((range J).filter (fun j => p j = true ∧ lastIs q p j = true)).card)
 {conv : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ}
 (conv_def : ∀ (J M : ℕ) (x y : ℕ → ℕ) (p : ℕ), conv J M x y p = ∑ q ∈ range M, if q ≤ p ∧ p-q < J then x (p-q)*y q else 0)
 {bb_onesN : Nat → Nat → Nat}
 (bb_onesN_def : ∀ (W n : Nat), bb_onesN W n = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n W)) 1) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_lsum : Nat → Nat → Nat}
 (bb_lsum_def : ∀ (W T : Nat), bb_lsum W T = Nat.mod T (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_lane : Nat → Nat → Nat → Nat}
 (bb_lane_def : ∀ (W V j : Nat), bb_lane W V j = Nat.land (Nat.shiftRight V (Nat.mul j W)) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_cutN : Nat → Nat → Nat → Nat → Nat}
 (bb_cutN_def : ∀ (W n g V : Nat), bb_cutN W n g V = Nat.shiftRight (Nat.land V (Nat.mul (bb_onesN W n) (Nat.sub (Nat.shiftLeft 1 W) (Nat.shiftLeft 1 g)))) g)
 {bb_force : Nat → (Nat → Bool) → Bool}
 (bb_force_def : ∀ (q : Nat) (g : Nat → Bool), bb_force q g = Nat.rec (motive := fun _ => Bool) (g 0) (fun m _ => g (Nat.succ m)) q)
 {bb_rd0 : Nat → Nat → Nat}
 (bb_rd0_def : ∀ (L RS : Nat), bb_rd0 L RS = Nat.rec (Nat.pow RS (Nat.sub (Nat.mul 2 L) 1)) (fun i ih => Nat.mul ih (Nat.succ i)) (Nat.sub (Nat.mul 2 L) 1))
 {bb_adk : Nat → Nat → Nat → Nat → Nat}
 (bb_adk_def : ∀ (L RS r i : Nat), bb_adk L RS r i = Bool.rec (motive := fun _ => Nat) (Nat.add r (Nat.mul (Nat.sub i L) RS)) (Nat.sub (Nat.mul (Nat.sub L i) RS) r) (Nat.ble (Nat.succ i) L))
 {bb_prd : Nat → Nat → Nat → Nat}
 (bb_prd_def : ∀ (L RS r : Nat), bb_prd L RS r = Nat.rec 1 (fun i ih => Nat.mul ih (bb_adk L RS r i)) (Nat.mul 2 L))
 {bb_mag1 : Nat → Nat → Nat}
 (bb_mag1_def : ∀ (num den : Nat), bb_mag1 num den = Nat.div (Nat.add num den) (Nat.mul 2 den))
 {bb_magsLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_magsLoop_def : ∀ (W L RS r num : Nat), bb_magsLoop W L RS r num = Nat.rec (fun _ acc => acc) (fun i ih RD acc => ih (Nat.div (Nat.mul RD (Nat.sub (Nat.mul 2 L) i)) i) (Nat.add (Nat.shiftLeft acc W) (bb_mag1 num (Nat.mul (bb_adk L RS r i) RD)))))
 {bb_mags : Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_mags_def : ∀ (W FT L RS r : Nat), bb_mags W FT L RS r = bb_magsLoop W L RS r (Nat.shiftLeft (bb_prd L RS r) (Nat.succ FT)) (Nat.mul 2 L) (bb_rd0 L RS) 0)
 {bb_per4 : Nat → Nat → Nat → Nat}
 (bb_per4_def : ∀ (W L a : Nat), bb_per4 W L a = Nat.mod (Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 W) 1) (Nat.mul a W)) (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 4 W) (Nat.succ L))) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 W)) 1))) (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 L) W)))
 {bb_cls4 : Nat → Nat → Nat → Bool → Nat}
 (bb_cls4_def : ∀ (W L q : Nat) (hi : Bool), bb_cls4 W L q hi = Bool.rec (motive := fun _ => Nat) (Nat.land (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul L W)) 1)) (Nat.shiftLeft (Nat.shiftRight (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.mul L W)) (Nat.mul L W)) hi)
 {bb_mCp : Nat → Nat → Nat}
 (bb_mCp_def : ∀ (W L : Nat), bb_mCp W L = Nat.add (bb_cls4 W L 0 true) (bb_cls4 W L 2 false))
 {bb_mCn : Nat → Nat → Nat}
 (bb_mCn_def : ∀ (W L : Nat), bb_mCn W L = Nat.add (bb_cls4 W L 2 true) (bb_cls4 W L 0 false))
 {bb_mSp : Nat → Nat → Nat}
 (bb_mSp_def : ∀ (W L : Nat), bb_mSp W L = Nat.add (bb_cls4 W L 3 true) (bb_cls4 W L 1 false))
 {bb_mSn : Nat → Nat → Nat}
 (bb_mSn_def : ∀ (W L : Nat), bb_mSn W L = Nat.add (bb_cls4 W L 1 true) (bb_cls4 W L 3 false))
 {bb_ctv : Nat → Nat → Nat}
 (bb_ctv_def : ∀ (ctab r : Nat), bb_ctv ctab r = Nat.land (Nat.shiftRight ctab (Nat.mul 64 r)) 18446744073709551615)
 {bb_tapB : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapB_def : ∀ (W FT FC L p1 p2 A B C D : Nat), bb_tapB W FT FC L p1 p2 A B C D = bb_cutN W (Nat.mul 2 L) FC (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.shiftLeft 2 (Nat.add FT FC)) (bb_onesN W (Nat.mul 2 L))) (Nat.mul p1 A)) (Nat.mul p2 B)) (Nat.add (Nat.mul p1 C) (Nat.mul p2 D))))
 {bb_tapR : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapR_def : ∀ (W FT FC L RS ctab r : Nat), bb_tapR W FT FC L RS ctab r = bb_tapB W FT FC L (bb_ctv ctab r) (bb_ctv ctab (Nat.sub RS r)) (Nat.land (bb_mags W FT L RS r) (bb_mCp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mCn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSn W L)))
 {bb_tapI : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapI_def : ∀ (W FT FC L RS ctab r : Nat), bb_tapI W FT FC L RS ctab r = bb_tapB W FT FC L (bb_ctv ctab (Nat.sub RS r)) (bb_ctv ctab r) (Nat.land (bb_mags W FT L RS r) (bb_mCp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mCn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSp W L)))
 {bb_refRe : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_refRe_def : ∀ (W o2 Bc SX SY X Y TR TI : Nat), bb_refRe W o2 Bc SX SY X Y TR TI = Nat.sub (Nat.add (Nat.add (Nat.mul X TR) SY) (Nat.mul (Nat.sub (Nat.add (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.mul Bc (bb_lsum W TI))) (Nat.mul Bc (bb_lsum W TR))) o2)) (Nat.add (Nat.mul Y TI) SX))
 {bb_bitP : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bitP_def : ∀ (W L oJ o2 D TPs : Nat), bb_bitP W L oJ o2 D TPs = Nat.land (Nat.shiftRight (Nat.sub (Nat.add D (Nat.mul (Nat.add (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.shiftLeft 1 (Nat.sub W 3))) o2)) TPs) (Nat.add (Nat.sub W 1) (Nat.mul L W))) oJ)
 {bb_bitQ : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bitQ_def : ∀ (W L oJ o2 D TNs : Nat), bb_bitQ W L oJ o2 D TNs = Nat.land (Nat.shiftRight (Nat.sub (Nat.sub (Nat.mul (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.sub W 1)) (Nat.shiftLeft 1 (Nat.sub W 2))) (Nat.shiftLeft 1 (Nat.sub W 3))) o2) TNs) D) (Nat.add (Nat.sub W 1) (Nat.mul L W))) oJ)
 {bb_sf : Nat → Nat → Nat → Nat}
 (bb_sf_def : ∀ (seg i f : Nat), bb_sf seg i f = Nat.land (Nat.shiftRight seg (Nat.add (Nat.mul 384 i) (Nat.mul 128 f))) 340282366920938463463374607431768211455)
 {bb_glow : Nat → Nat → Nat → Nat}
 (bb_glow_def : ∀ (W J G : Nat), bb_glow W J G = Nat.sub (Nat.add (Nat.land G (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.div J 2) W)) 1)) (Nat.land (Nat.shiftRight G W) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.sub J 1) W)) (Nat.shiftLeft 1 (Nat.mul (Nat.div J 2) W))))) (bb_onesN W (Nat.sub J 1)))
 {bb_had : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_had_def : ∀ (W seg f : Nat), bb_had W seg f = Nat.rec (fun i A => Nat.mul (bb_sf seg i f) A) (fun d ih i A => (fun (k : Nat) => Nat.add (ih (Nat.mul 2 i) (Nat.land A (Nat.sub (Nat.shiftLeft 1 k) 1))) (Nat.shiftLeft (ih (Nat.succ (Nat.mul 2 i)) (Nat.shiftRight A k)) k)) (Nat.mul (Nat.sub (bb_sf seg (Nat.shiftLeft (Nat.succ (Nat.mul 2 i)) d) 0) (bb_sf seg (Nat.shiftLeft i (Nat.succ d)) 0)) W)))
 {bb_thrV : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat}
 (bb_thrV_def : ∀ (W SQ seg f OFFv Glo : Nat) (neg : Bool), bb_thrV W SQ seg f OFFv Glo neg = Bool.rec (motive := fun _ => Nat) (Nat.add OFFv (bb_had W seg f SQ 0 Glo)) (Nat.sub OFFv (bb_had W seg f SQ 0 Glo)) neg)
 {bb_pj : Nat → Nat}
 (bb_pj_def : ∀ (e : Nat), bb_pj e = Nat.land e 1048575)
 {bb_pq : Nat → Nat}
 (bb_pq_def : ∀ (e : Nat), bb_pq e = Nat.land (Nat.shiftRight e 20) 63)
 {bb_ps : Nat → Nat}
 (bb_ps_def : ∀ (e : Nat), bb_ps e = Nat.land (Nat.shiftRight e 26) 1)
 {bb_pk : Nat → Nat}
 (bb_pk_def : ∀ (e : Nat), bb_pk e = Nat.land (Nat.shiftRight e 27) 1)
 {bb_win : Nat → Nat → Nat → Nat → Nat}
 (bb_win_def : ∀ (W L V j : Nat), bb_win W L V j = Nat.land (Nat.shiftRight V (Nat.mul (Nat.sub (Nat.succ j) L) W)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 L) W)) 1))
 {bb_dotL : Nat → Nat → Nat → Nat → Nat}
 (bb_dotL_def : ∀ (W L A T : Nat), bb_dotL W L A T = bb_lane W (Nat.mul A T) (Nat.sub (Nat.mul 2 L) 1))
 {bb_spCmp : Nat → Bool → Nat → Nat → Nat → Nat → Bool}
 (bb_spCmp_def : ∀ (W : Nat) (sg : Bool) (s1 s2 tpl tnl : Nat), bb_spCmp W sg s1 s2 tpl tnl = Bool.rec (motive := fun _ => Bool) (Nat.ble (Nat.add s1 tnl) (Nat.add s2 (Nat.shiftLeft 1 (Nat.sub W 3)))) (Nat.ble (Nat.add s2 tpl) (Nat.add s1 (Nat.shiftLeft 1 (Nat.sub W 3)))) sg)
 {bb_spVal : Nat → Nat → Nat → Nat → Bool → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (bb_spVal_def : ∀ (W FT L Bc : Nat) (sg : Bool) (wx wy TR TI tpl tnl : Nat), bb_spVal W FT L Bc sg wx wy TR TI tpl tnl = bb_spCmp W sg (Nat.add (Nat.add (bb_dotL W L wx TR) (Nat.mul (Nat.shiftLeft 2 FT) (bb_lsum W wy))) (Nat.mul Bc (bb_lsum W TI))) (Nat.add (Nat.add (bb_dotL W L wy TI) (Nat.mul (Nat.shiftLeft 2 FT) (bb_lsum W wx))) (Nat.mul Bc (bb_lsum W TR))) tpl tnl)
 {bb_sp1 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → (Nat → Nat → Bool → Nat → Bool) → Nat → Nat → Bool → ((Nat → Nat → Bool → Bool)) → Bool}
 (bb_sp1_def : ∀ (W FT FC L RS Bc ctab X Y TP TN e : Nat) (bulk : Nat → Nat) (single : Nat → Nat → Bool → Nat → Bool) (Pa Qa : Nat) (ok : Bool) (f : (Nat → Nat → Bool → Bool)), bb_sp1 W FT FC L RS Bc ctab X Y TP TN e bulk single Pa Qa ok f = bb_force (bb_pq e) (fun q => (fun (b : Bool) (pos : Nat) => Bool.rec (motive := fun _ => Bool) (f Pa (Nat.lor Qa pos) (and ok b)) (f (Nat.lor Pa pos) Qa (and ok b)) (Nat.beq (bb_ps e) 1)) (and (Nat.ble (Nat.succ q) RS) (Bool.rec (motive := fun _ => Bool) (and (Nat.ble 1 q) (bb_spVal W FT L Bc (Nat.beq (bb_ps e) 1) (bb_win W L X (bb_pj e)) (bb_win W L Y (bb_pj e)) (bb_tapR W FT FC L RS ctab q) (bb_tapI W FT FC L RS ctab q) (bb_lane W TP (bb_pj e)) (bb_lane W TN (bb_pj e)))) (single (bb_pj e) q (Nat.beq (bb_ps e) 1) (bb_lane W (bulk q) (Nat.add (bb_pj e) L))) (Nat.beq (bb_pk e) 1))) (Nat.shiftLeft 1 (Nat.add (Nat.mul (bb_pj e) W) q))))
 {bb_sps : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → (Nat → Nat → Bool → Nat → Bool) → Nat → Nat → Nat → Bool → (Nat → Nat → Bool → Bool) → Bool}
 (bb_sps_def : ∀ (W FT FC L RS Bc ctab X Y TP TN plist : Nat) (bulk : Nat → Nat) (single : Nat → Nat → Bool → Nat → Bool), bb_sps W FT FC L RS Bc ctab X Y TP TN plist bulk single = Nat.rec (fun Pa Qa ok f => f Pa Qa ok) (fun i ih Pa Qa ok f => bb_sp1 W FT FC L RS Bc ctab X Y TP TN (Nat.shiftRight plist (Nat.mul 32 i)) bulk single Pa Qa ok (fun P2 Q2 ok2 => ih P2 Q2 ok2 f)))
 {bb_pcL : Nat → Nat → Nat → Nat}
 (bb_pcL_def : ∀ (W oJ V : Nat), bb_pcL W oJ V = (fun (v1 : Nat) => (fun (v2 : Nat) => (fun (t : Nat) => Nat.add (Nat.land t 4294967295) (Nat.shiftRight t 32)) (bb_lsum W (Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.add v2 (Nat.shiftRight v2 4)) (Nat.mul oJ 0x0F0F0F0F0F0F0F0F)) 0x01010101) 24) (Nat.mul oJ 0xFF000000FF)))) (Nat.add (Nat.land v1 (Nat.mul oJ 0x3333333333333333)) (Nat.land (Nat.shiftRight v1 2) (Nat.mul oJ 0x3333333333333333)))) (Nat.sub V (Nat.land (Nat.shiftRight V 1) (Nat.mul oJ 0x5555555555555555))))
 {bb_altB : Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_altB_def : ∀ (W oJ P1 Q1 S : Nat), bb_altB W oJ P1 Q1 S = bb_pcL W oJ (Nat.add (Nat.sub Q1 (Nat.land (Nat.sub (Nat.add Q1 S) P1) Q1)) (Nat.sub P1 (Nat.land (Nat.sub (Nat.add P1 S) Q1) P1))))
 {bb_fin : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Nat → Bool → Bool}
 (bb_fin_def : ∀ (W L J oJ posA posB n : Nat) (sA : Bool) (P Q : Nat) (ok : Bool), bb_fin W L J oJ posA posB n sA P Q ok = and ok (and (Nat.beq (bb_altB W oJ (Nat.land P (Nat.sub (Nat.shiftLeft 2 posB) (Nat.shiftLeft 1 posA))) (Nat.land Q (Nat.sub (Nat.shiftLeft 2 posB) (Nat.shiftLeft 1 posA))) (Nat.shiftLeft 1 (Nat.mul J W))) n) (and (and (Nat.beq (Nat.land (Nat.shiftRight (Bool.rec (motive := fun _ => Nat) Q P sA) posA) 1) 1) (Nat.beq (Nat.land P Q) 0)) (and (Nat.ble (Nat.mul (Nat.sub L 1) W) posA) (Nat.ble (Nat.succ posB) (Nat.mul (Nat.sub J L) W))))))
 {bb_bulkD : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bulkD_def : ∀ (W FT FC L RS Bc ctab o2 SX SY X Y q : Nat), bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y q = bb_refRe W o2 Bc SX SY X Y (bb_tapR W FT FC L RS ctab q) (bb_tapI W FT FC L RS ctab q))
 {bb_offs : Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool}
 (bb_offs_def : ∀ (W L ST oJ o2 TPs TNs : Nat) (bulk : Nat → Nat), bb_offs W L ST oJ o2 TPs TNs bulk = Nat.rec (fun Pa Qa f => f Pa Qa) (fun r' ih Pa Qa f => bb_force (Nat.mul ST (Nat.succ r')) (fun q => ih (Nat.add Pa (Nat.shiftLeft (bb_bitP W L oJ o2 (bulk q) TPs) q)) (Nat.add Qa (Nat.shiftLeft (bb_bitQ W L oJ o2 (bulk q) TNs) q)) f)))
 {bb_bulk0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bulk0_def : ∀ (W FT L Bc oJ X : Nat), bb_bulk0 W FT L Bc oJ X = Nat.shiftLeft (Nat.add (Nat.shiftLeft X FT) (Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.shiftLeft Bc FT)) oJ)) (Nat.mul L W))
 {bb_stage : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → (Nat → Nat → Bool → Nat → Bool) → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (bb_stage_def : ∀ (W FT FC L J RS ST ctab Bc TP TN plist np posA posB n : Nat) (sA : Bool) (single : Nat → Nat → Bool → Nat → Bool) (oJ o2 SX SY X Y : Nat), bb_stage W FT FC L J RS ST ctab Bc TP TN plist np posA posB n sA single oJ o2 SX SY X Y = (fun (bulk : Nat → Nat) (TPs TNs : Nat) => bb_offs W L ST oJ o2 TPs TNs bulk (Nat.sub (Nat.div RS ST) 1) (bb_bitP W L oJ o2 (bb_bulk0 W FT L Bc oJ X) TPs) (bb_bitQ W L oJ o2 (bb_bulk0 W FT L Bc oJ X) TNs) (fun P Q => bb_sps W FT FC L RS Bc ctab X Y TP TN plist (fun q => Nat.rec (motive := fun _ => Nat) (bb_bulk0 W FT L Bc oJ X) (fun m _ => bulk (Nat.succ m)) q) single np P Q true (bb_fin W L J oJ posA posB n sA))) (bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y) (Nat.shiftLeft TP (Nat.mul L W)) (Nat.shiftLeft TN (Nat.mul L W)))
 {bb_backOK : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool → Bool → (Nat → Nat → Bool → Nat → Bool) → Bool}
 (bb_backOK_def : ∀ (W FP FT FC L RS ST SQ J : Nat) (X Y G ctab seg OFF plist np posA posB n : Nat) (nP nN sA : Bool) (single : Nat → Nat → Bool → Nat → Bool), bb_backOK W FP FT FC L RS ST SQ J X Y G ctab seg OFF plist np posA posB n nP nN sA single = (fun (oJ o2 Glo : Nat) => bb_stage W FT FC L J RS ST ctab (Nat.shiftLeft 1 (Nat.add FP 8)) (bb_thrV W SQ seg 1 (Nat.mul OFF oJ) Glo nP) (bb_thrV W SQ seg 2 (Nat.mul OFF oJ) Glo nN) plist np posA posB n sA single oJ o2 (Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul X (bb_onesN W (Nat.mul 2 L)))) (Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul Y (bb_onesN W (Nat.mul 2 L)))) X Y) (bb_onesN W J) (bb_onesN W (Nat.add J (Nat.mul 2 L))) (bb_glow W J G))
  {C : ℚ → ℕ → Prop} {t₀ h : ℚ}
  {W w8 FP FT FC L RS ST SQ J X Y G ctab seg OFF plist np posA posB n s₀ N FD Bm δ GM : ℕ}
  {nP nN sA : Bool} {single : ℕ → ℕ → Bool → ℕ → Bool} {Bc TP TN o2 SX SY : ℕ} {bk x gl μs μo : ℕ → ℕ}
  {a c eG E0 E1 ρ πl πu : ℝ} {sa sb LO HI cM cl ch τm : ℕ → ℝ}
  (hS : ∀ (τ : ℚ) (i m : ℕ), 0 < τ → m < 2^SQ → ⌊√((τ : ℝ)/(2*π))⌋₊ = N →
   sa m ≤ √((τ : ℝ)/(2*π)) - ⌊√((τ : ℝ)/(2*π))⌋₊ →
   √((τ : ℝ)/(2*π)) - ⌊√((τ : ℝ)/(2*π))⌋₊ < sb m → (i+N)%2 = 1 →
   5*(τ : ℝ)^(-(3/4 : ℝ))-LO m*((τ : ℝ)/(2*π))^(-(1/4 : ℝ))
    < (-1 : ℝ)^i*(2 * ∑ n ∈ Icc 1 N, cos ((τ : ℝ)/2*log ((τ : ℝ)/(2*π))-(τ : ℝ)/2-π/8+1/(48*(τ : ℝ))-(τ : ℝ)*log n) / √(n : ℝ)) → C τ i)
  (hO : ∀ (τ : ℚ) (i m : ℕ), 0 < τ → m < 2^SQ → ⌊√((τ : ℝ)/(2*π))⌋₊ = N →
   sa m ≤ √((τ : ℝ)/(2*π)) - ⌊√((τ : ℝ)/(2*π))⌋₊ →
   √((τ : ℝ)/(2*π)) - ⌊√((τ : ℝ)/(2*π))⌋₊ < sb m → (i+N)%2 = 0 →
   5*(τ : ℝ)^(-(3/4 : ℝ))+HI m*((τ : ℝ)/(2*π))^(-(1/4 : ℝ))
    < (-1 : ℝ)^i*(2 * ∑ n ∈ Icc 1 N, cos ((τ : ℝ)/2*log ((τ : ℝ)/(2*π))-(τ : ℝ)/2-π/8+1/(48*(τ : ℝ))-(τ : ℝ)*log n) / √(n : ℝ)) → C τ i)
  (hh : 0 < h) (hW : W = 8*w8) (hw8 : 8 ≤ w8) (hJ : J < 2^20)
  (hRS0 : 0 < RS) (hRS : RS ≤ 64) (hST : 0 < ST) (hAB : posA ≤ posB)
  (hsA : sA = decide (s₀%2 = 0)) (hBs : posB%W < RS)
  (hBc : Bc = Nat.shiftLeft 1 (Nat.add FP 8))
  (hTP : TP = bb_thrV W SQ seg 1 (Nat.mul OFF (ones W J)) (bb_glow W J G) nP)
  (hTN : TN = bb_thrV W SQ seg 2 (Nat.mul OFF (ones W J)) (bb_glow W J G) nN)
  (ho2 : o2 = bb_onesN W (Nat.add J (Nat.mul 2 L)))
  (hSX : SX = Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul X (bb_onesN W (Nat.mul 2 L))))
  (hSY : SY = Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul Y (bb_onesN W (Nat.mul 2 L))))
  (hbk0 : bk 0 = bb_bulk0 W FT L Bc (ones W J) X)
  (hbk : ∀ m, bk (m+1) = bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y (m+1))
  (hN1 : 1 ≤ N) (hAs : posA%W < RS) (hL : 1 ≤ L)
  (hfl : ∀ k : ℕ, k ≤ posB/W*RS+posB%W-(posA/W*RS+posA%W) →
   ⌊√((((t₀+h*((posA/W*RS+posA%W : ℕ) : ℚ) : ℚ) : ℝ)+k*(h : ℝ))/(2*π))⌋₊ = N)
  (hX : X = pack W J x) (hx : ∀ j < J, x j ≤ 2*Bc) (hfit : Bc*2^FT ≤ 2^(W-3))
  (hre : ∀ j < J, ∀ t : ℝ, t = ((t₀+h*((j*RS : ℕ) : ℚ) : ℚ) : ℝ) →
   |((x j : ℝ)-Bc)-2^FP*(Real.exp (-(a*((j : ℝ)-c)^2/2)) *
     ∑ n ∈ Icc 1 N, Real.cos (t/2*Real.log (t/(2*Real.pi))-t/2
      - Real.pi/8+1/(48*t)-t*Real.log n) / √(n : ℝ))|
    ≤ 2^FP*(E0+E1*Real.exp (-(a*((j : ℝ)-c)^2/2))))
  (hG : G = pack W J gl) (ha : 0 ≤ a) (hc : 2*c = J)
  (hgl : ∀ i < J, |(gl i : ℝ)-2^FD*Real.exp (-(a*((i : ℝ)-c)^2/2))| ≤ eG)
  (hgl1 : ∀ i < J, 1 ≤ gl i) (hGM : ∀ i < J, gl i ≤ GM) (hGW : GM < 2^W)
  (hρ : Real.exp (a*J/2) ≤ ρ)
  (hDq : ∀ q, 1 ≤ q → q < RS → ∃ d : ℕ → ℕ,
   bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y q = pack W (J+2*L) d ∧
   (∀ i < J+2*L, d i+(2^(W-2)+2^(W-3)) < 2^W) ∧
   ∀ j, L ≤ j+1 → j+L < J → ∀ t : ℝ, t = ((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ) →
   ∃ u : ℤ, (d (j+L) : ℤ) = u+2^(W-2) ∧
    |(u : ℝ)-2^(FP+FT)*(Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2)) *
     ∑ n ∈ Icc 1 N, Real.cos (t/2*Real.log (t/(2*Real.pi))-t/2
      - Real.pi/8+1/(48*t)-t*Real.log n) / √(n : ℝ))|
     ≤ 2^(FP+FT)*(E0+E1*Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2))))
  (hS' : ∀ j q sg, 1 ≤ q → q < RS → L ≤ j+1 → j+L < J →
   bb_spVal W FT L Bc sg (bb_win W L X j) (bb_win W L Y j) (bb_tapR W FT FC L RS ctab q)
    (bb_tapI W FT FC L RS ctab q) (bb_lane W TP j) (bb_lane W TN j) = true →
   ∀ t : ℝ, t = ((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ) →
   ∃ u : ℤ,
    |(u : ℝ)-2^(FP+FT)*(Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2)) *
     ∑ n ∈ Icc 1 N, Real.cos (t/2*Real.log (t/(2*Real.pi))-t/2
      - Real.pi/8+1/(48*t)-t*Real.log n) / √(n : ℝ))|
     ≤ 2^(FP+FT)*(E0+E1*Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2))) ∧
    (if sg = true then ((bb_lane W TP j : ℕ) : ℤ) ≤ u+2^(W-3)
     else u+((bb_lane W TN j : ℕ) : ℤ) ≤ 2^(W-3)))
  (hsingle : (L-1)*W ≤ posA → posB < (J-L)*W → (∀ j q, q < RS → L ≤ j+1 → j+L < J →
    ∀ t : ℝ, t = ((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ) →
    ∃ v : ℤ, (bb_lane W (bk q) (j+L) : ℤ) = v+2^(W-2) ∧
    |(v : ℝ)-2^(FP+FT)*(Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2)) *
     ∑ n ∈ Icc 1 N, Real.cos (t/2*Real.log (t/(2*Real.pi))-t/2
      - Real.pi/8+1/(48*t)-t*Real.log n) / √(n : ℝ))|
     ≤ 2^(FP+FT)*(E0+E1*Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2)))) →
   ∀ j q sg, q < RS → posA ≤ j*W+q → j*W+q ≤ posB →
    single j q sg (bb_lane W (bk q) (j+L)) = true →
    ∀ i, i%2 = (if sg = true then 0 else 1) → C (t₀+h*((j*RS+q : ℕ) : ℚ)) i)
  (hs0 : bb_sf seg 0 0 = 0) (hmono : ∀ k : ℕ, k < 2^SQ → bb_sf seg k 0 ≤ bb_sf seg (k+1) 0)
  (hlast : posB/W < bb_sf seg (2^SQ) 0)
  (hμB : ∀ k : ℕ, k < 2^SQ → bb_sf seg k 1*GM ≤ Bm ∧ bb_sf seg k 2*GM ≤ Bm)
  (hBmO : Bm ≤ OFF) (hOB : OFF+Bm ≤ 2^(W-2))
  (hsel : if N%2 = 1 then nP = true ∧ nN = false ∧ ∀ k : ℕ, k < 2^SQ → bb_sf seg k 1 = μs k ∧ bb_sf seg k 2 = μo k
   else nP = false ∧ nN = true ∧ ∀ k : ℕ, k < 2^SQ → bb_sf seg k 1 = μo k ∧ bb_sf seg k 2 = μs k)
  (hπl : πl ≤ π) (hπu : π ≤ πu) (hsb0 : ∀ k : ℕ, k < 2^SQ → 0 ≤ sb k)
  (hlow : ∀ k : ℕ, k < 2^SQ → sa k ≤ 0 ∨
   2*πu*((N : ℝ)+sa k)^2 ≤ (t₀ : ℝ)+(h : ℝ)*RS*(bb_sf seg k 0 : ℕ))
  (hupp : ∀ k : ℕ, k < 2^SQ → 1 ≤ sb k ∨
   (t₀ : ℝ)+(h : ℝ)*RS*(bb_sf seg (k+1) 0 : ℕ) ≤ 2*πl*((N : ℝ)+sb k)^2)
  (hLO0 : ∀ k : ℕ, k < 2^SQ → 0 < LO k) (hHI0 : ∀ k : ℕ, k < 2^SQ → 0 ≤ HI k)
  (hτ : ∀ k : ℕ, k < 2^SQ → 0 < τm k)
  (hτt : ∀ k : ℕ, k < 2^SQ → τm k ≤ (t₀ : ℝ)+(h : ℝ)*RS*(bb_sf seg k 0 : ℕ) ∨ τm k ≤ 2*πl*(N : ℝ)^2)
  (hcM : ∀ k : ℕ, k < 2^SQ → 0 < cM k) (h1 : ∀ k : ℕ, k < 2^SQ → 1 ≤ cM k^4*τm k^3)
  (h2l : ∀ k : ℕ, k < 2^SQ → cl k^2*((N : ℝ)+sb k) ≤ 1) (hch : ∀ k : ℕ, k < 2^SQ → 0 < ch k)
  (h2h : ∀ k : ℕ, k < 2^SQ → 1 ≤ ch k^2*((N : ℝ)+sa k))
  (hμs : ∀ k : ℕ, k < 2^SQ → 2*((μs k : ℝ)*2^FD) ≤ (LO k*cl k-5*cM k-2*E1)*2^(FP+FT))
  (hμo : ∀ k : ℕ, k < 2^SQ → (5*cM k+HI k*ch k+2*E1)*2^(FP+FT)*ρ < 2*((μo k : ℝ)*2^FD))
  (hδs : ∀ k : ℕ, k < 2^SQ → (μs k : ℝ)*(eG-1) ≤ δ) (hδo : ∀ k : ℕ, k < 2^SQ → (μo k : ℝ)*(eG+1) ≤ δ)
  (hE : 2^(FP+FT)*E0+δ ≤ (OFF : ℝ)-2^(W-3))
  (hok : bb_backOK W FP FT FC L RS ST SQ J X Y G ctab seg OFF plist np posA posB n nP nN sA
   single = true) :
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧
   τ 0 = t₀+h*((posA/W*RS+posA%W : ℕ) : ℚ) ∧
   τ n ≤ t₀+h*((posB/W*RS+posB%W : ℕ) : ℚ) ∧
   ∀ i : ℕ, i ≤ n → C (τ i) (s₀+i) := by
 obtain ⟨hA, hB, -⟩ := Lane.back_block pack_def lane_def ones_def bits_def lastIs_zero lastIs_succ altCount_def conv_def bb_onesN_def bb_lsum_def bb_lane_def bb_cutN_def bb_force_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_ctv_def bb_tapB_def bb_tapR_def bb_tapI_def bb_refRe_def bb_bitP_def bb_bitQ_def bb_sf_def bb_glow_def bb_had_def bb_thrV_def bb_pj_def bb_pq_def bb_ps_def bb_pk_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def bb_sp1_def bb_sps_def bb_pcL_def bb_altB_def bb_fin_def bb_bulkD_def bb_offs_def bb_bulk0_def bb_stage_def bb_backOK_def (C := fun _ _ => True) (t₀ := t₀) hh hW hw8 hJ hRS0 hRS hST
  hAB hsA hBs hBc hTP hTN ho2 hSX hSY hbk0 hbk (fun _ _ _ _ _ _ _ _ _ => trivial)
  (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial)
  (fun _ _ _ _ _ _ _ _ _ => trivial) hok
 have hW3 : 3 ≤ W := by omega
 have hRW : RS ≤ W := by omega
 have hJ0 : 0 < J := by
  rcases Nat.eq_zero_or_pos J with rfl | h
  ·
   simp at hB
  ·
   exact h
 have hpw : 2^(W-2) < 2^W := Nat.pow_lt_pow_right (by norm_num) (by omega)
 have h0 : 2^W = 2*2^(W-1) := by rw [← pow_succ']; congr 1; omega
 have h1' : 2^(W-1) = 2*2^(W-2) := by rw [← pow_succ']; congr 1; omega
 have h2' : 2^(W-2) = 2*2^(W-3) := by rw [← pow_succ']; congr 1; omega
 have hz : 0 < 2^(W-3) := by positivity
 have hGlo := BackThr.glow_pack pack_def bb_onesN_def bb_glow_def (by omega : 0 < W) hJ0 hG
  (fun j hj => ⟨hgl1 j hj, lt_of_le_of_lt (hGM j hj) hGW⟩)
 have hgloM : ∀ j < J, (fun j => if j+1 < J then (if j < J/2 then gl j else gl (j+1))-1 else 0) j
   ≤ GM := by
  intro j hj
  beta_reduce
  split_ifs with h1 h2
  ·
   exact le_trans (Nat.sub_le _ _) (hGM j hj)
  ·
   exact le_trans (Nat.sub_le _ _) (hGM (j+1) h1)
  ·
   exact Nat.zero_le _
 obtain ⟨tp, hTPp, -, htpB, -, htps⟩ := BackThr.thrV_pack pack_def ones_def bb_had_def bb_thrV_def (f := 1)
  (neg := nP) hGlo (fun j hj => lt_of_le_of_lt (hgloM j hj) hGW) hs0 hmono
  (fun k hk j hj => le_trans (Nat.mul_le_mul_left _ (hgloM j hj)) (hμB k hk).1) (by omega)
  (fun _ => hBmO)
 obtain ⟨tn, hTNp, -, htnB, -, htns⟩ := BackThr.thrV_pack pack_def ones_def bb_had_def bb_thrV_def (f := 2)
  (neg := nN) hGlo (fun j hj => lt_of_le_of_lt (hgloM j hj) hGW) hs0 hmono
  (fun k hk j hj => le_trans (Nat.mul_le_mul_left _ (hgloM j hj)) (hμB k hk).2) (by omega)
  (fun _ => hBmO)
 have hTP' := hTP.trans hTPp
 have hTN' := hTN.trans hTNp
 have htp2 : ∀ j < J, tp j ≤ 2^(W-2) := fun j hj => (htpB j hj).trans hOB
 have htn2 : ∀ j < J, tn j ≤ 2^(W-2) := fun j hj => (htnB j hj).trans hOB
 have hD : ∀ q < RS, ∃ d : ℕ → ℕ, bk q = pack W (J+2*L) d ∧
   (∀ i < J+2*L, d i+(2^(W-2)+2^(W-3)) < 2^W) ∧
   ∀ j, L ≤ j+1 → j+L < J → ∀ t : ℝ, t = ((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ) →
   ∃ u : ℤ, (d (j+L) : ℤ) = u+2^(W-2) ∧
    |(u : ℝ)-2^(FP+FT)*(Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2)) *
     ∑ n ∈ Icc 1 N, Real.cos (t/2*Real.log (t/(2*Real.pi))-t/2
      - Real.pi/8+1/(48*t)-t*Real.log n) / √(n : ℝ))|
     ≤ 2^(FP+FT)*(E0+E1*Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2))) := by
  intro q hq
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  ·
   obtain ⟨d, hd, hlt, hdj⟩ := bulk0_lanes pack_def ones_def bb_bulk0_def (L := L) hW3 hX hx hfit
   refine ⟨d, hbk0.trans hd, hlt, fun j _ hj2 t ht =>
    ⟨2^FT*((x j : ℤ)-Bc), hdj j (by omega), ?_⟩⟩
   have hr := hre j (by omega) t (by rw [ht, Nat.add_zero])
   simp only [Nat.cast_zero, zero_div, add_zero]
   exact Lane.scale_lane (xs := (x j : ℤ)-Bc) (by push_cast; exact hr)
  ·
   obtain ⟨m, rfl⟩ : ∃ m, q = m+1 := ⟨q-1, by omega⟩
   rw [hbk m]
   exact hDq (m+1) (by omega) hq
 have key : ∀ (j q : ℕ) (sg : Bool) (u : ℤ), q < RS → j+1 < J → posA ≤ W*j+q → W*j+q ≤ posB →
   |(u : ℝ)-2^(FP+FT)*(Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2)) *
    ∑ n ∈ Icc 1 N, cos (((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ)/2
      * log (((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ)/(2*π))
     - ((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ)/2-π/8
     + 1/(48*((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ))
     - ((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ)*log n) / √(n : ℝ))|
    ≤ 2^(FP+FT)*(E0+E1*Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2))) →
   (if sg = true then (tp j : ℤ)-2^(W-3) ≤ u else (tn j : ℤ)-2^(W-3) ≤ -u) →
   ∀ i, i%2 = (if sg = true then 0 else 1) → C (t₀+h*((j*RS+q : ℕ) : ℚ)) i := by
  intro j q sg u hq hj hpa hpb hu hbit i hi
  obtain ⟨kk, hkk, hτeq⟩ := Lane.decided_height t₀ h hRW hq hAs hBs hpa hpb
  have hN : ⌊√(((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ)/(2*π))⌋₊ = N := by
   have h0 := hfl kk hkk
   rw [hτeq]
   push_cast at h0 ⊢
   exact h0
  have hτr : (0 : ℝ) < ((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ) := by
   by_contra hc
   rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (by positivity)),
    Nat.floor_zero] at hN
   omega
  have hτpos : 0 < t₀+h*((j*RS+q : ℕ) : ℚ) := by exact_mod_cast hτr
  obtain ⟨k, hk, hs1, hs2⟩ := BackThr.seg_cover hs0
   (lt_of_le_of_lt ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega : j*W ≤ posB)) hlast)
  have hRSr : (0 : ℝ) < RS := by exact_mod_cast hRS0
  have hx' : ((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ)
    = (t₀ : ℝ)+(h : ℝ)*RS*((j : ℝ)+(q : ℝ)/RS) := by
   push_cast
   field_simp
  have hH : (0 : ℝ) < (h : ℝ)*RS := by
   have : (0 : ℝ) < h := by exact_mod_cast hh
   positivity
  have hjx : (j : ℝ) ≤ (j : ℝ)+(q : ℝ)/RS := le_add_of_nonneg_right (by positivity)
  have hxj : (j : ℝ)+(q : ℝ)/RS < j+1 := by
   have : (q : ℝ)/RS < 1 := by rw [div_lt_one hRSr]; exact_mod_cast hq
   linarith only [this]
  have hSc : (0 : ℝ) < 2^(FP+FT) := by positivity
  obtain ⟨hp1, hp2⟩ := BackThr.seg_frac hN hτr hπl hπu hH hx' hs1 (by omega : j+1 ≤ bb_sf seg (k+1) 0)
   hjx hxj (hsb0 k hk) (hlow k hk) (hupp k hk)
  have etp := htps j (by omega) k hk hs1 hs2
  have etn := htns j (by omega) k hk hs1 hs2
  rw [if_pos hj] at etp etn
  have hum : |((-u : ℤ) : ℝ)-2^(FP+FT)*(Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2)) *
    -(∑ n ∈ Icc 1 N, cos (((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ)/2
      * log (((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ)/(2*π))
     - ((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ)/2-π/8
     + 1/(48*((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ))
     - ((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ)*log n) / √(n : ℝ)))|
    ≤ 2^(FP+FT)*(E0+E1*Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2))) := by
   have e : ∀ g S : ℝ, ((-u : ℤ) : ℝ)-2^(FP+FT)*(g * -S) = -((u : ℝ)-2^(FP+FT)*(g*S)) :=
    fun g S => by push_cast; ring
   rw [e, abs_neg]; exact hu
  rcases Nat.mod_two_eq_zero_or_one N with hN2 | hN2
  ·
   rw [if_neg (by omega)] at hsel
   obtain ⟨hnP, hnN, hμ⟩ := hsel
   cases sg
   ·
    rw [if_neg Bool.false_ne_true] at hbit hi
    have hB := BackThr.thr_same hN hx' hH hjx hxj hs1 (by omega : j+1 ≤ bb_sf seg (k+1) 0) hπl
     (hsb0 k hk) (hupp k hk) (hLO0 k hk) (hτ k hk) (hτt k hk) (hcM k hk) (h1 k hk) (h2l k hk) hSc
     (hμs k hk) ha hc hj hgl hgl1 (hδs k hk) hE
     (by rw [etn, hnN, if_pos rfl, (hμ k hk).2]; ring) hum hbit
    exact hS _ i k hτpos hk hN hp1 hp2 (by omega)
     (by rw [neg_one_pow_of_odd hi]; linarith only [hB])
   ·
    rw [if_pos rfl] at hbit hi
    have hB := BackThr.thr_opp hN hx' hH hjx hxj hs1 (by omega : j+1 ≤ bb_sf seg (k+1) 0) hπl hπu
     (hlow k hk) (hHI0 k hk) (hτ k hk) (hτt k hk) (hcM k hk) (h1 k hk) (hch k hk) (h2h k hk) hSc hρ
     (hμo k hk) ha hc hj hgl hgl1 (hδo k hk) hE
     (by rw [etp, hnP, if_neg Bool.false_ne_true, (hμ k hk).1]; ring) hu hbit
    exact hO _ i k hτpos hk hN hp1 hp2 (by omega)
     (by rw [neg_one_pow_of_even hi]; linarith only [hB])
  ·
   rw [if_pos hN2] at hsel
   obtain ⟨hnP, hnN, hμ⟩ := hsel
   cases sg
   ·
    rw [if_neg Bool.false_ne_true] at hbit hi
    have hB := BackThr.thr_opp hN hx' hH hjx hxj hs1 (by omega : j+1 ≤ bb_sf seg (k+1) 0) hπl hπu
     (hlow k hk) (hHI0 k hk) (hτ k hk) (hτt k hk) (hcM k hk) (h1 k hk) (hch k hk) (h2h k hk) hSc hρ
     (hμo k hk) ha hc hj hgl hgl1 (hδo k hk) hE
     (by rw [etn, hnN, if_neg Bool.false_ne_true, (hμ k hk).2]; ring) hum hbit
    exact hO _ i k hτpos hk hN hp1 hp2 (by omega)
     (by rw [neg_one_pow_of_odd hi]; linarith only [hB])
   ·
    rw [if_pos rfl] at hbit hi
    have hB := BackThr.thr_same hN hx' hH hjx hxj hs1 (by omega : j+1 ≤ bb_sf seg (k+1) 0) hπl
     (hsb0 k hk) (hupp k hk) (hLO0 k hk) (hτ k hk) (hτt k hk) (hcM k hk) (h1 k hk) (h2l k hk) hSc
     (hμs k hk) ha hc hj hgl hgl1 (hδs k hk) hE
     (by rw [etp, hnP, if_pos rfl, (hμ k hk).1]; ring) hu hbit
    exact hS _ i k hτpos hk hN hp1 hp2 (by omega)
     (by rw [neg_one_pow_of_even hi]; linarith only [hB])
 have win : ∀ j q, q < RS → posA ≤ W*j+q → W*j+q ≤ posB → L ≤ j+1 ∧ j+L < J := by
  intro j q hq hpa hpb
  constructor
  ·
   have h1 : (L-1)*W < (j+1)*W := by
    rw [Nat.succ_mul, mul_comm j W]; omega
   have := Nat.lt_of_mul_lt_mul_right h1
   omega
  ·
   have h1 : j*W < (J-L)*W := by rw [mul_comm j W]; omega
   have := Nat.lt_of_mul_lt_mul_right h1
   omega
 have ho : o2 = ones W (J+2*L) := by
  rw [ho2]; exact Lane.bb_onesN_eq pack_def ones_def bb_onesN_def (by omega) _
 have hlane : ∀ j q, q < RS → L ≤ j+1 → j+L < J →
   ∀ t : ℝ, t = ((t₀+h*((j*RS+q : ℕ) : ℚ) : ℚ) : ℝ) →
   ∃ v : ℤ, (bb_lane W (bk q) (j+L) : ℤ) = v+2^(W-2) ∧
    |(v : ℝ)-2^(FP+FT)*(Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2)) *
     ∑ n ∈ Icc 1 N, Real.cos (t/2*Real.log (t/(2*Real.pi))-t/2
      - Real.pi/8+1/(48*t)-t*Real.log n) / √(n : ℝ))|
     ≤ 2^(FP+FT)*(E0+E1*Real.exp (-(a*((j : ℝ)+(q : ℝ)/RS-c)^2/2))) := by
  intro j q hq h1 h2 t ht
  obtain ⟨d, hbk', hlt, hv⟩ := hD q hq
  obtain ⟨u, hdu, hu⟩ := hv j h1 h2 t ht
  refine ⟨u, ?_, hu⟩
  rw [hbk', bb_lane_pack pack_def lane_def bb_lane_def (J := J+2*L) (x := d)
   (fun i hi => lt_of_le_of_lt (Nat.le_add_right _ _) (hlt i hi)) (by omega)]
  exact hdu
 refine (Lane.back_block pack_def lane_def ones_def bits_def lastIs_zero lastIs_succ altCount_def conv_def bb_onesN_def bb_lsum_def bb_lane_def bb_cutN_def bb_force_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_ctv_def bb_tapB_def bb_tapR_def bb_tapI_def bb_refRe_def bb_bitP_def bb_bitQ_def bb_sf_def bb_glow_def bb_had_def bb_thrV_def bb_pj_def bb_pq_def bb_ps_def bb_pk_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def bb_sp1_def bb_sps_def bb_pcL_def bb_altB_def bb_fin_def bb_bulkD_def bb_offs_def bb_bulk0_def bb_stage_def bb_backOK_def hh hW hw8 hJ hRS0 hRS hST hAB hsA hBs hBc hTP hTN ho2 hSX hSY hbk0 hbk
  ?_ ?_ ?_ (hsingle hA hB hlane) hok).2.2
 ·
  intro q hq j hj hpa hpb hbit i hi
  obtain ⟨d, hbk', hlt, hval⟩ := hD q hq
  obtain ⟨hw1, hw2⟩ := win j q hq hpa hpb
  obtain ⟨u, hdu, hu⟩ := hval j hw1 hw2 _ rfl
  rw [ho, Lane.bitP_lane pack_def lane_def ones_def bb_bitP_def (by omega) hbk' hTP'
   (fun j hj => by have := htp2 j hj; omega) hlt hj] at hbit
  exact key j q true u hq (by omega) hpa hpb hu
   (by rw [if_pos rfl]; exact test_P hW3 hdu (of_decide_eq_true hbit)) i (by rw [if_pos rfl]; exact hi)
 ·
  intro q hq j hj hpa hpb hbit i hi
  obtain ⟨d, hbk', hlt, hval⟩ := hD q hq
  obtain ⟨hw1, hw2⟩ := win j q hq hpa hpb
  obtain ⟨u, hdu, hu⟩ := hval j hw1 hw2 _ rfl
  rw [ho, Lane.bitQ_lane pack_def lane_def ones_def bb_bitQ_def hW3 hbk' hTN'
   (fun j hj => by have := htn2 j hj; have := hlt (j+L) (by omega); omega)
   (fun i hi => by have := hlt i hi; omega) hj] at hbit
  exact key j q false u hq (by omega) hpa hpb hu
   (by rw [if_neg Bool.false_ne_true]; exact test_Q hW3 hdu (of_decide_eq_true hbit)) i
   (by rw [if_neg Bool.false_ne_true]; exact hi)
 ·
  intro j q sg hq hq1 hpa hpb hsp i hi
  rw [mul_comm j W] at hpa hpb
  obtain ⟨hw1, hw2⟩ := win j q hq hpa hpb
  obtain ⟨u, hu, hcmp⟩ := hS' j q sg hq1 hq hw1 hw2 hsp _ rfl
  have hj : j < J := by omega
  have e1 : bb_lane W TP j = tp j := by
   rw [hTP']
   exact bb_lane_pack pack_def lane_def bb_lane_def (fun i hi => by have := htp2 i hi; omega) hj
  have e2 : bb_lane W TN j = tn j := by
   rw [hTN']
   exact bb_lane_pack pack_def lane_def bb_lane_def (fun i hi => by have := htn2 i hi; omega) hj
  rw [e1, e2] at hcmp
  refine key j q sg u hq (by omega) hpa hpb hu ?_ i hi
  cases sg
  ·
   rw [if_neg Bool.false_ne_true] at hcmp ⊢
   linarith only [hcmp]
  ·
   rw [if_pos rfl] at hcmp ⊢
   linarith only [hcmp]
theorem block_back
  {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bits : ℕ → ℕ → (ℕ → Bool) → ℕ}
 (bits_def : ∀ (w J : ℕ) (p : ℕ → Bool), bits w J p = pack w J (fun j => if p j then 1 else 0))
 {lastIs : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool}
 (lastIs_zero : ∀ (p q : ℕ → Bool), lastIs p q 0 = false)
 (lastIs_succ : ∀ (p q : ℕ → Bool) (j : ℕ), lastIs p q (j+1) = if p j then true else if q j then false else lastIs p q j)
 {altCount : (ℕ → Bool) → (ℕ → Bool) → ℕ → ℕ}
 (altCount_def : ∀ (p q : ℕ → Bool) (J : ℕ), altCount p q J = ((range J).filter (fun j => q j = true ∧ lastIs p q j = true)).card+((range J).filter (fun j => p j = true ∧ lastIs q p j = true)).card)
 {conv : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ}
 (conv_def : ∀ (J M : ℕ) (x y : ℕ → ℕ) (p : ℕ), conv J M x y p = ∑ q ∈ range M, if q ≤ p ∧ p-q < J then x (p-q)*y q else 0)
 {lagW : ℕ → (ℕ → ℝ) → ℝ → ℕ → ℝ}
 (lagW_def : ∀ (n : ℕ) (v : ℕ → ℝ) (x : ℝ) (i : ℕ), lagW n v x i = ∏ j ∈ (range n).erase i, (x-v j)/(v i-v j))
 {bb_onesN : Nat → Nat → Nat}
 (bb_onesN_def : ∀ (W n : Nat), bb_onesN W n = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n W)) 1) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_lsum : Nat → Nat → Nat}
 (bb_lsum_def : ∀ (W T : Nat), bb_lsum W T = Nat.mod T (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_lane : Nat → Nat → Nat → Nat}
 (bb_lane_def : ∀ (W V j : Nat), bb_lane W V j = Nat.land (Nat.shiftRight V (Nat.mul j W)) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_cutN : Nat → Nat → Nat → Nat → Nat}
 (bb_cutN_def : ∀ (W n g V : Nat), bb_cutN W n g V = Nat.shiftRight (Nat.land V (Nat.mul (bb_onesN W n) (Nat.sub (Nat.shiftLeft 1 W) (Nat.shiftLeft 1 g)))) g)
 {bb_force : Nat → (Nat → Bool) → Bool}
 (bb_force_def : ∀ (q : Nat) (g : Nat → Bool), bb_force q g = Nat.rec (motive := fun _ => Bool) (g 0) (fun m _ => g (Nat.succ m)) q)
 {bb_rd0 : Nat → Nat → Nat}
 (bb_rd0_def : ∀ (L RS : Nat), bb_rd0 L RS = Nat.rec (Nat.pow RS (Nat.sub (Nat.mul 2 L) 1)) (fun i ih => Nat.mul ih (Nat.succ i)) (Nat.sub (Nat.mul 2 L) 1))
 {bb_adk : Nat → Nat → Nat → Nat → Nat}
 (bb_adk_def : ∀ (L RS r i : Nat), bb_adk L RS r i = Bool.rec (motive := fun _ => Nat) (Nat.add r (Nat.mul (Nat.sub i L) RS)) (Nat.sub (Nat.mul (Nat.sub L i) RS) r) (Nat.ble (Nat.succ i) L))
 {bb_prd : Nat → Nat → Nat → Nat}
 (bb_prd_def : ∀ (L RS r : Nat), bb_prd L RS r = Nat.rec 1 (fun i ih => Nat.mul ih (bb_adk L RS r i)) (Nat.mul 2 L))
 {bb_mag1 : Nat → Nat → Nat}
 (bb_mag1_def : ∀ (num den : Nat), bb_mag1 num den = Nat.div (Nat.add num den) (Nat.mul 2 den))
 {bb_magsLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_magsLoop_def : ∀ (W L RS r num : Nat), bb_magsLoop W L RS r num = Nat.rec (fun _ acc => acc) (fun i ih RD acc => ih (Nat.div (Nat.mul RD (Nat.sub (Nat.mul 2 L) i)) i) (Nat.add (Nat.shiftLeft acc W) (bb_mag1 num (Nat.mul (bb_adk L RS r i) RD)))))
 {bb_mags : Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_mags_def : ∀ (W FT L RS r : Nat), bb_mags W FT L RS r = bb_magsLoop W L RS r (Nat.shiftLeft (bb_prd L RS r) (Nat.succ FT)) (Nat.mul 2 L) (bb_rd0 L RS) 0)
 {bb_per4 : Nat → Nat → Nat → Nat}
 (bb_per4_def : ∀ (W L a : Nat), bb_per4 W L a = Nat.mod (Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 W) 1) (Nat.mul a W)) (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 4 W) (Nat.succ L))) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 W)) 1))) (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 L) W)))
 {bb_cls4 : Nat → Nat → Nat → Bool → Nat}
 (bb_cls4_def : ∀ (W L q : Nat) (hi : Bool), bb_cls4 W L q hi = Bool.rec (motive := fun _ => Nat) (Nat.land (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul L W)) 1)) (Nat.shiftLeft (Nat.shiftRight (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.mul L W)) (Nat.mul L W)) hi)
 {bb_mCp : Nat → Nat → Nat}
 (bb_mCp_def : ∀ (W L : Nat), bb_mCp W L = Nat.add (bb_cls4 W L 0 true) (bb_cls4 W L 2 false))
 {bb_mCn : Nat → Nat → Nat}
 (bb_mCn_def : ∀ (W L : Nat), bb_mCn W L = Nat.add (bb_cls4 W L 2 true) (bb_cls4 W L 0 false))
 {bb_mSp : Nat → Nat → Nat}
 (bb_mSp_def : ∀ (W L : Nat), bb_mSp W L = Nat.add (bb_cls4 W L 3 true) (bb_cls4 W L 1 false))
 {bb_mSn : Nat → Nat → Nat}
 (bb_mSn_def : ∀ (W L : Nat), bb_mSn W L = Nat.add (bb_cls4 W L 1 true) (bb_cls4 W L 3 false))
 {bb_ctv : Nat → Nat → Nat}
 (bb_ctv_def : ∀ (ctab r : Nat), bb_ctv ctab r = Nat.land (Nat.shiftRight ctab (Nat.mul 64 r)) 18446744073709551615)
 {bb_tapB : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapB_def : ∀ (W FT FC L p1 p2 A B C D : Nat), bb_tapB W FT FC L p1 p2 A B C D = bb_cutN W (Nat.mul 2 L) FC (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.shiftLeft 2 (Nat.add FT FC)) (bb_onesN W (Nat.mul 2 L))) (Nat.mul p1 A)) (Nat.mul p2 B)) (Nat.add (Nat.mul p1 C) (Nat.mul p2 D))))
 {bb_tapR : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapR_def : ∀ (W FT FC L RS ctab r : Nat), bb_tapR W FT FC L RS ctab r = bb_tapB W FT FC L (bb_ctv ctab r) (bb_ctv ctab (Nat.sub RS r)) (Nat.land (bb_mags W FT L RS r) (bb_mCp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mCn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSn W L)))
 {bb_tapI : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapI_def : ∀ (W FT FC L RS ctab r : Nat), bb_tapI W FT FC L RS ctab r = bb_tapB W FT FC L (bb_ctv ctab (Nat.sub RS r)) (bb_ctv ctab r) (Nat.land (bb_mags W FT L RS r) (bb_mCp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mCn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSp W L)))
 {bb_refRe : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_refRe_def : ∀ (W o2 Bc SX SY X Y TR TI : Nat), bb_refRe W o2 Bc SX SY X Y TR TI = Nat.sub (Nat.add (Nat.add (Nat.mul X TR) SY) (Nat.mul (Nat.sub (Nat.add (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.mul Bc (bb_lsum W TI))) (Nat.mul Bc (bb_lsum W TR))) o2)) (Nat.add (Nat.mul Y TI) SX))
 {bb_bitP : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bitP_def : ∀ (W L oJ o2 D TPs : Nat), bb_bitP W L oJ o2 D TPs = Nat.land (Nat.shiftRight (Nat.sub (Nat.add D (Nat.mul (Nat.add (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.shiftLeft 1 (Nat.sub W 3))) o2)) TPs) (Nat.add (Nat.sub W 1) (Nat.mul L W))) oJ)
 {bb_bitQ : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bitQ_def : ∀ (W L oJ o2 D TNs : Nat), bb_bitQ W L oJ o2 D TNs = Nat.land (Nat.shiftRight (Nat.sub (Nat.sub (Nat.mul (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.sub W 1)) (Nat.shiftLeft 1 (Nat.sub W 2))) (Nat.shiftLeft 1 (Nat.sub W 3))) o2) TNs) D) (Nat.add (Nat.sub W 1) (Nat.mul L W))) oJ)
 {bb_sf : Nat → Nat → Nat → Nat}
 (bb_sf_def : ∀ (seg i f : Nat), bb_sf seg i f = Nat.land (Nat.shiftRight seg (Nat.add (Nat.mul 384 i) (Nat.mul 128 f))) 340282366920938463463374607431768211455)
 {bb_glow : Nat → Nat → Nat → Nat}
 (bb_glow_def : ∀ (W J G : Nat), bb_glow W J G = Nat.sub (Nat.add (Nat.land G (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.div J 2) W)) 1)) (Nat.land (Nat.shiftRight G W) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.sub J 1) W)) (Nat.shiftLeft 1 (Nat.mul (Nat.div J 2) W))))) (bb_onesN W (Nat.sub J 1)))
 {bb_had : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_had_def : ∀ (W seg f : Nat), bb_had W seg f = Nat.rec (fun i A => Nat.mul (bb_sf seg i f) A) (fun d ih i A => (fun (k : Nat) => Nat.add (ih (Nat.mul 2 i) (Nat.land A (Nat.sub (Nat.shiftLeft 1 k) 1))) (Nat.shiftLeft (ih (Nat.succ (Nat.mul 2 i)) (Nat.shiftRight A k)) k)) (Nat.mul (Nat.sub (bb_sf seg (Nat.shiftLeft (Nat.succ (Nat.mul 2 i)) d) 0) (bb_sf seg (Nat.shiftLeft i (Nat.succ d)) 0)) W)))
 {bb_thrV : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat}
 (bb_thrV_def : ∀ (W SQ seg f OFFv Glo : Nat) (neg : Bool), bb_thrV W SQ seg f OFFv Glo neg = Bool.rec (motive := fun _ => Nat) (Nat.add OFFv (bb_had W seg f SQ 0 Glo)) (Nat.sub OFFv (bb_had W seg f SQ 0 Glo)) neg)
 {bb_pj : Nat → Nat}
 (bb_pj_def : ∀ (e : Nat), bb_pj e = Nat.land e 1048575)
 {bb_pq : Nat → Nat}
 (bb_pq_def : ∀ (e : Nat), bb_pq e = Nat.land (Nat.shiftRight e 20) 63)
 {bb_ps : Nat → Nat}
 (bb_ps_def : ∀ (e : Nat), bb_ps e = Nat.land (Nat.shiftRight e 26) 1)
 {bb_pk : Nat → Nat}
 (bb_pk_def : ∀ (e : Nat), bb_pk e = Nat.land (Nat.shiftRight e 27) 1)
 {bb_win : Nat → Nat → Nat → Nat → Nat}
 (bb_win_def : ∀ (W L V j : Nat), bb_win W L V j = Nat.land (Nat.shiftRight V (Nat.mul (Nat.sub (Nat.succ j) L) W)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 L) W)) 1))
 {bb_dotL : Nat → Nat → Nat → Nat → Nat}
 (bb_dotL_def : ∀ (W L A T : Nat), bb_dotL W L A T = bb_lane W (Nat.mul A T) (Nat.sub (Nat.mul 2 L) 1))
 {bb_spCmp : Nat → Bool → Nat → Nat → Nat → Nat → Bool}
 (bb_spCmp_def : ∀ (W : Nat) (sg : Bool) (s1 s2 tpl tnl : Nat), bb_spCmp W sg s1 s2 tpl tnl = Bool.rec (motive := fun _ => Bool) (Nat.ble (Nat.add s1 tnl) (Nat.add s2 (Nat.shiftLeft 1 (Nat.sub W 3)))) (Nat.ble (Nat.add s2 tpl) (Nat.add s1 (Nat.shiftLeft 1 (Nat.sub W 3)))) sg)
 {bb_spVal : Nat → Nat → Nat → Nat → Bool → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (bb_spVal_def : ∀ (W FT L Bc : Nat) (sg : Bool) (wx wy TR TI tpl tnl : Nat), bb_spVal W FT L Bc sg wx wy TR TI tpl tnl = bb_spCmp W sg (Nat.add (Nat.add (bb_dotL W L wx TR) (Nat.mul (Nat.shiftLeft 2 FT) (bb_lsum W wy))) (Nat.mul Bc (bb_lsum W TI))) (Nat.add (Nat.add (bb_dotL W L wy TI) (Nat.mul (Nat.shiftLeft 2 FT) (bb_lsum W wx))) (Nat.mul Bc (bb_lsum W TR))) tpl tnl)
 {bb_sp1 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → (Nat → Nat → Bool → Nat → Bool) → Nat → Nat → Bool → ((Nat → Nat → Bool → Bool)) → Bool}
 (bb_sp1_def : ∀ (W FT FC L RS Bc ctab X Y TP TN e : Nat) (bulk : Nat → Nat) (single : Nat → Nat → Bool → Nat → Bool) (Pa Qa : Nat) (ok : Bool) (f : (Nat → Nat → Bool → Bool)), bb_sp1 W FT FC L RS Bc ctab X Y TP TN e bulk single Pa Qa ok f = bb_force (bb_pq e) (fun q => (fun (b : Bool) (pos : Nat) => Bool.rec (motive := fun _ => Bool) (f Pa (Nat.lor Qa pos) (and ok b)) (f (Nat.lor Pa pos) Qa (and ok b)) (Nat.beq (bb_ps e) 1)) (and (Nat.ble (Nat.succ q) RS) (Bool.rec (motive := fun _ => Bool) (and (Nat.ble 1 q) (bb_spVal W FT L Bc (Nat.beq (bb_ps e) 1) (bb_win W L X (bb_pj e)) (bb_win W L Y (bb_pj e)) (bb_tapR W FT FC L RS ctab q) (bb_tapI W FT FC L RS ctab q) (bb_lane W TP (bb_pj e)) (bb_lane W TN (bb_pj e)))) (single (bb_pj e) q (Nat.beq (bb_ps e) 1) (bb_lane W (bulk q) (Nat.add (bb_pj e) L))) (Nat.beq (bb_pk e) 1))) (Nat.shiftLeft 1 (Nat.add (Nat.mul (bb_pj e) W) q))))
 {bb_sps : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → (Nat → Nat → Bool → Nat → Bool) → Nat → Nat → Nat → Bool → (Nat → Nat → Bool → Bool) → Bool}
 (bb_sps_def : ∀ (W FT FC L RS Bc ctab X Y TP TN plist : Nat) (bulk : Nat → Nat) (single : Nat → Nat → Bool → Nat → Bool), bb_sps W FT FC L RS Bc ctab X Y TP TN plist bulk single = Nat.rec (fun Pa Qa ok f => f Pa Qa ok) (fun i ih Pa Qa ok f => bb_sp1 W FT FC L RS Bc ctab X Y TP TN (Nat.shiftRight plist (Nat.mul 32 i)) bulk single Pa Qa ok (fun P2 Q2 ok2 => ih P2 Q2 ok2 f)))
 {bb_pcL : Nat → Nat → Nat → Nat}
 (bb_pcL_def : ∀ (W oJ V : Nat), bb_pcL W oJ V = (fun (v1 : Nat) => (fun (v2 : Nat) => (fun (t : Nat) => Nat.add (Nat.land t 4294967295) (Nat.shiftRight t 32)) (bb_lsum W (Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.add v2 (Nat.shiftRight v2 4)) (Nat.mul oJ 0x0F0F0F0F0F0F0F0F)) 0x01010101) 24) (Nat.mul oJ 0xFF000000FF)))) (Nat.add (Nat.land v1 (Nat.mul oJ 0x3333333333333333)) (Nat.land (Nat.shiftRight v1 2) (Nat.mul oJ 0x3333333333333333)))) (Nat.sub V (Nat.land (Nat.shiftRight V 1) (Nat.mul oJ 0x5555555555555555))))
 {bb_altB : Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_altB_def : ∀ (W oJ P1 Q1 S : Nat), bb_altB W oJ P1 Q1 S = bb_pcL W oJ (Nat.add (Nat.sub Q1 (Nat.land (Nat.sub (Nat.add Q1 S) P1) Q1)) (Nat.sub P1 (Nat.land (Nat.sub (Nat.add P1 S) Q1) P1))))
 {bb_fin : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Nat → Bool → Bool}
 (bb_fin_def : ∀ (W L J oJ posA posB n : Nat) (sA : Bool) (P Q : Nat) (ok : Bool), bb_fin W L J oJ posA posB n sA P Q ok = and ok (and (Nat.beq (bb_altB W oJ (Nat.land P (Nat.sub (Nat.shiftLeft 2 posB) (Nat.shiftLeft 1 posA))) (Nat.land Q (Nat.sub (Nat.shiftLeft 2 posB) (Nat.shiftLeft 1 posA))) (Nat.shiftLeft 1 (Nat.mul J W))) n) (and (and (Nat.beq (Nat.land (Nat.shiftRight (Bool.rec (motive := fun _ => Nat) Q P sA) posA) 1) 1) (Nat.beq (Nat.land P Q) 0)) (and (Nat.ble (Nat.mul (Nat.sub L 1) W) posA) (Nat.ble (Nat.succ posB) (Nat.mul (Nat.sub J L) W))))))
 {bb_bulkD : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bulkD_def : ∀ (W FT FC L RS Bc ctab o2 SX SY X Y q : Nat), bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y q = bb_refRe W o2 Bc SX SY X Y (bb_tapR W FT FC L RS ctab q) (bb_tapI W FT FC L RS ctab q))
 {bb_offs : Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool}
 (bb_offs_def : ∀ (W L ST oJ o2 TPs TNs : Nat) (bulk : Nat → Nat), bb_offs W L ST oJ o2 TPs TNs bulk = Nat.rec (fun Pa Qa f => f Pa Qa) (fun r' ih Pa Qa f => bb_force (Nat.mul ST (Nat.succ r')) (fun q => ih (Nat.add Pa (Nat.shiftLeft (bb_bitP W L oJ o2 (bulk q) TPs) q)) (Nat.add Qa (Nat.shiftLeft (bb_bitQ W L oJ o2 (bulk q) TNs) q)) f)))
 {bb_bulk0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bulk0_def : ∀ (W FT L Bc oJ X : Nat), bb_bulk0 W FT L Bc oJ X = Nat.shiftLeft (Nat.add (Nat.shiftLeft X FT) (Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.shiftLeft Bc FT)) oJ)) (Nat.mul L W))
 {bb_stage : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → (Nat → Nat → Bool → Nat → Bool) → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (bb_stage_def : ∀ (W FT FC L J RS ST ctab Bc TP TN plist np posA posB n : Nat) (sA : Bool) (single : Nat → Nat → Bool → Nat → Bool) (oJ o2 SX SY X Y : Nat), bb_stage W FT FC L J RS ST ctab Bc TP TN plist np posA posB n sA single oJ o2 SX SY X Y = (fun (bulk : Nat → Nat) (TPs TNs : Nat) => bb_offs W L ST oJ o2 TPs TNs bulk (Nat.sub (Nat.div RS ST) 1) (bb_bitP W L oJ o2 (bb_bulk0 W FT L Bc oJ X) TPs) (bb_bitQ W L oJ o2 (bb_bulk0 W FT L Bc oJ X) TNs) (fun P Q => bb_sps W FT FC L RS Bc ctab X Y TP TN plist (fun q => Nat.rec (motive := fun _ => Nat) (bb_bulk0 W FT L Bc oJ X) (fun m _ => bulk (Nat.succ m)) q) single np P Q true (bb_fin W L J oJ posA posB n sA))) (bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y) (Nat.shiftLeft TP (Nat.mul L W)) (Nat.shiftLeft TN (Nat.mul L W)))
 {bb_backOK : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool → Bool → (Nat → Nat → Bool → Nat → Bool) → Bool}
 (bb_backOK_def : ∀ (W FP FT FC L RS ST SQ J : Nat) (X Y G ctab seg OFF plist np posA posB n : Nat) (nP nN sA : Bool) (single : Nat → Nat → Bool → Nat → Bool), bb_backOK W FP FT FC L RS ST SQ J X Y G ctab seg OFF plist np posA posB n nP nN sA single = (fun (oJ o2 Glo : Nat) => bb_stage W FT FC L J RS ST ctab (Nat.shiftLeft 1 (Nat.add FP 8)) (bb_thrV W SQ seg 1 (Nat.mul OFF oJ) Glo nP) (bb_thrV W SQ seg 2 (Nat.mul OFF oJ) Glo nN) plist np posA posB n sA single oJ o2 (Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul X (bb_onesN W (Nat.mul 2 L)))) (Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul Y (bb_onesN W (Nat.mul 2 L)))) X Y) (bb_onesN W J) (bb_onesN W (Nat.add J (Nat.mul 2 L))) (bb_glow W J G))
 {nx_fcos : ℕ → ℕ}
 {nx_fin : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool}
 {sc_seedOK : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
 {bh_gLo : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat}
 (bh_gLo_def : ∀ (gl : Nat → Nat) (RS CH j q : Nat), bh_gLo gl RS CH j q = Nat.sub (Nat.add (Nat.mul (Nat.sub RS q) (gl j)) (Nat.mul q (gl (Nat.succ j)))) CH)
 {bh_gHi : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat}
 (bh_gHi_def : ∀ (gl : Nat → Nat) (RS CH j q : Nat), bh_gHi gl RS CH j q = Nat.add (Nat.add (Nat.mul (Nat.sub RS q) (gl j)) (Nat.mul q (gl (Nat.succ j)))) CH)
 {bh_sgL : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 {bh_sgH : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 {bh_sgChk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool}
 (bh_sgChk_def : ∀ (P K b A0 A1 glo ghi L H B u : Nat) (rest : Bool), bh_sgChk P K b A0 A1 glo ghi L H B u rest = and (Nat.ble (Nat.add (Nat.mul (Nat.add L A1) (Nat.mul P glo)) (Nat.mul K (Nat.add b A0))) (Nat.add (Nat.mul K u) (Nat.mul B (Nat.mul P glo)))) (and (Nat.ble (Nat.add (Nat.mul (Nat.add L A1) (Nat.mul P ghi)) (Nat.mul K (Nat.add b A0))) (Nat.add (Nat.mul K u) (Nat.mul B (Nat.mul P ghi)))) (and (Nat.ble (Nat.add (Nat.mul K (Nat.add u A0)) (Nat.mul (Nat.add B A1) (Nat.mul P glo))) (Nat.add (Nat.mul H (Nat.mul P glo)) (Nat.mul K b))) (and (Nat.ble (Nat.add (Nat.mul K (Nat.add u A0)) (Nat.mul (Nat.add B A1) (Nat.mul P ghi))) (Nat.add (Nat.mul H (Nat.mul P ghi)) (Nat.mul K b))) rest))))
 {bh_sgl : (Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool) → (Nat → Nat) → (Nat → Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Bool}
 (bh_sgl_def : ∀ (fin : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool) (gl : Nat → Nat) (Tf : Nat → Nat → Nat) (RS N DEN A0 A1 CH P K b B : Nat) (j q : Nat) (sg : Bool) (u : Nat), bh_sgl fin gl Tf RS N DEN A0 A1 CH P K b B j q sg u = (fun (glo ghi : Nat) => (fun (L H : Nat) => bh_sgChk P K b A0 A1 glo ghi L H B u (fin (Tf j q) DEN N L H B sg)) (bh_sgL P K b B A0 A1 glo ghi u) (bh_sgH P K b B A0 A1 glo ghi u)) (bh_gLo gl RS CH j q) (bh_gHi gl RS CH j q))
 {be_nmin : Nat → Nat → Nat}
 (be_nmin_def : ∀ (a b : Nat), be_nmin a b = Bool.rec (motive := fun _ => Nat) b a (Nat.ble a b))
 {be_nmax : Nat → Nat → Nat}
 (be_nmax_def : ∀ (a b : Nat), be_nmax a b = Bool.rec (motive := fun _ => Nat) a b (Nat.ble a b))
 {be_fld : Nat → Nat → Nat}
 (be_fld_def : ∀ (T i : Nat), be_fld T i = Nat.land (Nat.shiftRight T (Nat.mul 64 i)) 18446744073709551615)
 {be_fIdx : Nat → Nat → Nat → Nat}
 (be_fIdx_def : ∀ (p n sh : Nat), be_fIdx p n sh = Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul 2048 p) (Nat.mul n n)) 699999999999999999999) (Nat.mul sh 400000000000000000000)) 700000000000000000000)
 {be_fA : Nat → Nat → Nat}
 (be_fA_def : ∀ (N sh : Nat), be_fA N sh = be_fIdx 314159265358979323847 N sh)
 {be_fB : Nat → Nat → Nat}
 (be_fB_def : ∀ (N sh : Nat), be_fB N sh = be_fIdx 314159265358979323846 (Nat.succ N) sh)
 {be_j0Of : Nat → Nat → Nat}
 (be_j0Of_def : ∀ (N sh : Nat), be_j0Of N sh = Nat.sub (Nat.div (be_fA N sh) 64) 56)
 {be_jOf : Nat → Nat → Nat}
 (be_jOf_def : ∀ (N sh : Nat), be_jOf N sh = Nat.mul 2 (Nat.div (Nat.sub (Nat.add (Nat.div (Nat.sub (be_fB N sh) 1) 64) 59) (be_j0Of N sh)) 2))
 {be_kkOf : Nat → Nat}
 {be_posOf : Nat → Nat}
 (be_posOf_def : ∀ (f : Nat), be_posOf f = Nat.add (Nat.mul (Nat.div f 64) 96) (Nat.mod f 64))
 {be_shapeOK : Nat → Nat → Nat → Bool}
 (be_shapeOK_def : ∀ (N J KM : Nat), be_shapeOK N J KM = and (Nat.beq (Nat.mod J 2) 0) (and (and (Nat.ble 8 J) (Nat.ble 1024 J)) (and (Nat.ble J 131072) (and (Nat.ble (Nat.mul 2 J) (Nat.shiftLeft 1 KM)) (and (Nat.ble (Nat.succ (Nat.shiftLeft 1 KM)) (Nat.mul 4 J)) (and (Nat.ble 7 KM) (and (Nat.ble KM 18) (and (Nat.ble 40 N) (Nat.ble N 1545)))))))))
 {be_rangeOK : Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (be_rangeOK_def : ∀ (N sh j0 posA posB n : Nat), be_rangeOK N sh j0 posA posB n = and (and (Nat.ble (be_posOf (Nat.sub (be_fA N sh) (Nat.mul 64 j0))) posA) (Nat.ble posB (be_posOf (Nat.sub (Nat.sub (be_fB N sh) 1) (Nat.mul 64 j0))))) (and (and (Nat.ble posA posB) (Nat.ble 1 n)) (and (Nat.ble (Nat.succ (Nat.mod posA 96)) 64) (Nat.ble (Nat.succ (Nat.mod posB 96)) 64))))
 {be_isqFrom : Nat → Nat → Nat → Nat}
 (be_isqFrom_def : ∀ (c q g : Nat), be_isqFrom c q g = (fun x : Nat => Bool.rec (motive := fun _ => Nat) (Nat.sub x 1) x (Nat.ble (Nat.mul x x) q)) (Nat.rec (motive := fun _ => Nat) g (fun _ x => Nat.div (Nat.add x (Nat.div q x)) 2) c))
 {be_isq : Nat → Nat}
 (be_isq_def : ∀ (q : Nat), be_isq q = be_isqFrom 7 q (Nat.shiftLeft 2 (Nat.div (Nat.log2 q) 2)))
 {be_dTab : Nat → Nat}
 {be_dOK : Nat → Nat → Bool}
 {be_psiUn : Nat → Nat}
 (be_psiUn_def : ∀ (k : Nat), be_psiUn k = Nat.shiftLeft (Nat.mod (Nat.sub (Nat.add (Nat.mul k k) 8192) (Nat.add (Nat.mul 64 k) 256)) 4096) 84)
 {be_psiUd : Nat → Nat}
 (be_psiUd_def : ∀ (k : Nat), be_psiUd k = Nat.shiftLeft k 90)
 {be_psiE : Nat → Nat → Nat → Nat}
 (be_psiE_def : ∀ (k A C : Nat), be_psiE k A C = Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (Nat.add (Nat.div (Nat.shiftLeft (Nat.sub 281474976696156 A) 40) (Nat.sub 281474976725156 C)) (Nat.shiftLeft (Nat.succ (Nat.div (Nat.shiftLeft (Nat.sub 281474976725156 A) 40) (Nat.sub 281474976696156 C))) 64)) (Nat.add 549755813888 (Nat.shiftLeft 549755813888 64)) (Nat.beq k 16)) (Nat.add (Nat.div (Nat.shiftLeft (Nat.sub A 281474976725156) 40) (Nat.sub C 281474976696156)) (Nat.shiftLeft (Nat.succ (Nat.div (Nat.shiftLeft (Nat.sub A 281474976696156) 40) (Nat.sub C 281474976725156))) 64)) (Nat.ble (Nat.succ k) 16))
 {be_psiChk : Nat → Nat → Nat → Bool}
 (be_psiChk_def : ∀ (k A C : Nat), be_psiChk k A C = Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (and (Nat.ble (Nat.succ C) 281474976696156) (Nat.ble A 281474976696156)) true (Nat.beq k 16)) (and (Nat.ble 281474976725157 C) (Nat.ble 281474976725156 A)) (Nat.ble (Nat.succ k) 16))
 {be_psiTab : Nat}
 (be_psiTab_def : be_psiTab = Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (Nat.shiftLeft (be_psiE k (nx_fcos (be_psiUn k)) (nx_fcos (be_psiUd k))) (Nat.mul 128 k))) 33)
 {be_psiOK : Bool}
 (be_psiOK_def : be_psiOK = Nat.rec (motive := fun _ => Bool) true (fun k ih => and ih (be_psiChk k (nx_fcos (be_psiUn k)) (nx_fcos (be_psiUd k)))) 33)
 {be_psiIx : Nat → Nat}
 (be_psiIx_def : ∀ (k : Nat), be_psiIx k = Nat.sub k (Nat.mul 2 (Nat.sub k 32)))
 {be_psiL : Nat → Nat → Nat}
 (be_psiL_def : ∀ (T k : Nat), be_psiL T k = be_fld T (Nat.mul 2 (be_psiIx k)))
 {be_psiH : Nat → Nat → Nat}
 (be_psiH_def : ∀ (T k : Nat), be_psiH T k = be_fld T (Nat.succ (Nat.mul 2 (be_psiIx k))))
 {be_ctabOf : Nat → Nat}
 {be_lamOK : Nat → Bool}
 (be_lamOK_def : ∀ (lam : Nat), be_lamOK lam = Nat.rec (motive := fun _ => Bool) true (fun r ih => and ih (Nat.ble (bb_lsum 96 (bb_mags 96 40 57 64 (Nat.succ r))) lam)) 63)
 {be_sqUp : Nat → Nat}
 (be_sqUp_def : ∀ (N : Nat), be_sqUp N = Nat.succ (be_isq N))
 {be_sqOK : Nat → Bool}
 (be_sqOK_def : ∀ (N : Nat), be_sqOK N = Nat.ble N (Nat.mul (be_sqUp N) (be_sqUp N)))
 {be_eaF : Nat → Nat → Nat}
 (be_eaF_def : ∀ (N KM : Nat), be_eaF N KM = Nat.add (Nat.add (Nat.mul (Nat.mul 2 (be_sqUp N)) 8600000000000) (Nat.div (Nat.mul (Nat.mul (Nat.shiftLeft 1 (Nat.sub KM 1)) 51) (Nat.add 4294967296 (Nat.shiftLeft (Nat.add KM 2) 22))) 32)) (Nat.add (Nat.mul N 40000000000) 2199023255552))
 {be_egF : Nat → Nat}
 {be_rho : Nat → Nat → Nat → Nat}
 (be_rho_def : ∀ (c J KM : Nat), be_rho c J KM = (fun x : Nat => Nat.succ (Nat.add (Nat.add (Nat.shiftLeft 1 40) x) (Nat.shiftRight (Nat.mul x x) 40))) (Nat.succ (Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul 46 c) J) 40) (Nat.shiftLeft 1 (Nat.mul 2 KM)))))
 {be_eAbs : Nat → Nat → Nat → Nat}
 (be_eAbs_def : ∀ (N lam KM : Nat), be_eAbs N lam KM = Nat.add (Nat.succ (Nat.shiftRight (Nat.mul (Nat.add lam 513) (be_eaF N KM)) 40)) 68719476736)
 {be_er40 : Nat → Nat → Nat → Nat → Nat}
 (be_er40_def : ∀ (N lam J KM : Nat), be_er40 N lam J KM = Nat.succ (Nat.shiftRight (Nat.mul (Nat.add (Nat.succ (Nat.shiftRight (Nat.mul (Nat.add lam 513) (be_egF N)) 40)) (Nat.mul (Nat.mul 2 (be_sqUp N)) (Nat.add 577 (Nat.div 4200000000000 (Nat.mul (Nat.mul N N) (Nat.mul N N)))))) (be_rho 57 J KM)) 40))
 {be_m40 : Nat → Nat}
 {be_segLo : Nat → Nat → Nat}
 (be_segLo_def : ∀ (PT m : Nat), be_segLo PT m = be_nmin (be_psiL PT (Nat.sub m 1)) (be_nmin (be_psiL PT m) (be_psiL PT (Nat.succ m))))
 {be_segHi : Nat → Nat → Nat}
 (be_segHi_def : ∀ (PT m : Nat), be_segHi PT m = be_nmax (be_psiH PT (Nat.sub m 1)) (be_nmax (be_psiH PT m) (be_psiH PT (Nat.succ m))))
 {be_segTab : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 {be_segChk2 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (be_segChk2_def : ∀ (N sh j0 m s0 s1 lo cl ch M ms mo er rh hiT : Nat), be_segChk2 N sh j0 m s0 s1 lo cl ch M ms mo er rh hiT = and (Nat.ble s0 s1) (and (or (Nat.beq m 0) (Nat.ble (Nat.mul 314159265358979323847 (Nat.mul (Nat.sub (Nat.add (Nat.mul 64 N) m) 1) (Nat.sub (Nat.add (Nat.mul 64 N) m) 1))) (Nat.mul (Nat.add (Nat.mul (Nat.add j0 s0) 112) sh) 800000000000000000000))) (and (or (Nat.beq m 63) (Nat.ble (Nat.mul (Nat.add (Nat.mul (Nat.add j0 s1) 112) sh) 800000000000000000000) (Nat.mul 314159265358979323846 (Nat.mul (Nat.succ (Nat.add (Nat.mul 64 N) m)) (Nat.succ (Nat.add (Nat.mul 64 N) m)))))) (and (Bool.rec (motive := fun _ => Bool) (Nat.ble (Nat.shiftLeft 625 184) (Nat.mul (Nat.mul (Nat.mul M M) (Nat.mul M M)) (Nat.mul (Nat.add (Nat.mul (Nat.add j0 s0) 112) sh) (Nat.mul (Nat.add (Nat.mul (Nat.add j0 s0) 112) sh) (Nat.add (Nat.mul (Nat.add j0 s0) 112) sh))))) (Nat.ble (Nat.mul (Nat.shiftLeft 625 160) 1000000000000000000000000000000000000000000000000000000000000) (Nat.mul (Nat.mul (Nat.mul M M) (Nat.mul M M)) (Nat.mul (Nat.mul 628318530717958647692 (Nat.mul N N)) (Nat.mul (Nat.mul 628318530717958647692 (Nat.mul N N)) (Nat.mul 628318530717958647692 (Nat.mul N N)))))) (Nat.beq m 0)) (and (Nat.ble (Nat.mul (Nat.mul cl cl) (Nat.succ (Nat.add (Nat.mul 64 N) m))) 77371252455336267181195264) (and (Nat.ble 77371252455336267181195264 (Nat.mul (Nat.mul ch ch) (Nat.add (Nat.mul 64 N) (Nat.sub m 1)))) (and (Nat.ble 1 lo) (and (Nat.ble (Nat.add (Nat.add (Nat.shiftLeft ms 9) M) (Nat.mul 2 er)) (Nat.shiftRight (Nat.mul cl lo) 40)) (and (Nat.ble (Nat.succ (Nat.mul (Nat.add (Nat.add M (Nat.succ hiT)) (Nat.mul 2 er)) rh)) (Nat.shiftLeft mo 49)) (and (Nat.ble ms 536870912) (Nat.ble mo 536870912)))))))))))
 {be_segChk1 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool}
 (be_segChk1_def : ∀ (N sh j0 seg PT DT er rh m : Nat) (odd : Bool), be_segChk1 N sh j0 seg PT DT er rh m odd = be_segChk2 N sh j0 m (bb_sf seg m 0) (bb_sf seg (Nat.succ m) 0) (be_segLo PT m) (be_fld DT (Nat.succ m)) (Nat.succ (be_fld DT (Nat.sub m 1))) (be_m40 (Nat.succ (be_fld DT (Nat.sub m 1)))) (Bool.rec (motive := fun _ => Nat) (bb_sf seg m 2) (bb_sf seg m 1) odd) (Bool.rec (motive := fun _ => Nat) (bb_sf seg m 1) (bb_sf seg m 2) odd) er rh (Nat.shiftRight (Nat.mul (Nat.succ (be_fld DT (Nat.sub m 1))) (be_segHi PT m)) 40))
 {be_segChk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (be_segChk_def : ∀ (N sh j0 J seg PT DT er rh : Nat), be_segChk N sh j0 J seg PT DT er rh = and (Nat.beq (bb_sf seg 0 0) 0) (and (Nat.beq (bb_sf seg 64 0) J) (Nat.rec (motive := fun _ => Bool) true (fun m ih => and ih (be_segChk1 N sh j0 seg PT DT er rh m (Nat.beq (Nat.mod N 2) 1))) 64)))
 {be_fitOK : Nat → Nat → Nat → Bool}
 (be_fitOK_def : ∀ (off seg posB : Nat), be_fitOK off seg posB = and (Nat.ble (Nat.add off 1180591620717411303424) 39614081257132168796771975168) (Nat.ble (Nat.succ (Nat.div posB 96)) (bb_sf seg 64 0)))
 {be_hook : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Bool}
 (be_hook_def : ∀ (N sh j0 KM eA er G : Nat), be_hook N sh j0 KM eA er G = bh_sgl nx_fin (bb_lane 96 G) (fun j q : Nat => Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add j0 j) 64) q) 7) (Nat.mul 4 sh)) 64 N 1024 eA (Nat.mul 256 er) (Nat.add 6721 (Nat.div (Nat.shiftLeft 12 46) (Nat.shiftLeft 1 (Nat.mul 2 KM)))) 4722366482869645213696 19807040628566084398385987584 19807040628566084398385987584 72057594037927936)
 {be_backE : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Nat → Nat → Bool}
 (be_backE_def : ∀ (ds lam ST N sh j0 J KM plist np posA posB n : Nat) (sA : Bool) (X Y G : Nat), be_backE ds lam ST N sh j0 J KM plist np posA posB n sA X Y G = bb_backOK 96 32 40 40 57 64 ST 6 J X Y G (be_ctabOf ds) (be_segTab N sh j0 J be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM)) (Nat.add 9903520314283042199192993792 (be_eAbs N lam KM)) plist np posA posB n (Nat.beq (Nat.mod N 2) 1) (Nat.beq (Nat.mod N 2) 0) sA (be_hook N sh j0 KM (be_eAbs N lam KM) (be_er40 N lam J KM) G))
 {be_frontE : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool}
 {be_blockK : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool}
 (be_blockK_def : ∀ (tab ds inv2pi ln2 ln2pi lam ST N sh j0 J KM mc plist np posA posB n : Nat) (sA : Bool), be_blockK tab ds inv2pi ln2 ln2pi lam ST N sh j0 J KM mc plist np posA posB n sA = and (and (Nat.ble sh 6) (and (and (be_shapeOK N J KM) (be_sqOK N)) (be_rangeOK N sh j0 posA posB n))) (and (sc_seedOK tab ln2 ln2pi mc 112 8 N 40 (be_kkOf mc) 14 1180591620717411303424) (and be_psiOK (and (be_dOK N (be_dTab N)) (and (be_segChk N sh j0 J (be_segTab N sh j0 J be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM)) be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM)) (and (be_fitOK (Nat.add 9903520314283042199192993792 (be_eAbs N lam KM)) (be_segTab N sh j0 J be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM)) posB) (be_frontE tab ds inv2pi ln2 ln2pi N J KM mc (be_backE ds lam ST N sh j0 J KM plist np posA posB n sA))))))))
  {tab ds inv2pi ln2 ln2pi lam ST N sh J KM mc plist np posA posB n s : ℕ} {sA : Bool}
  {x y gl : ℕ → ℕ} {T0 a c Ea Eg : ℝ} {g th : ℝ → ℝ}
  (hok : be_blockK tab ds inv2pi ln2 ln2pi lam ST N sh (be_j0Of N sh) J KM mc plist np posA posB n sA = true)
  (hk : be_backE ds lam ST N sh (be_j0Of N sh) J KM plist np posA posB n sA (pack 96 J x) (pack 96 J y)
   (pack 96 J gl) = true)
  (hJ : J = be_jOf N sh) (hsA : sA = decide (s%2 = 0))
  (hT0 : T0 = ((112*be_j0Of N sh+sh : ℕ) : ℝ)/256)
  (ha : a = 23/10*(2*Real.pi/2^KM)^2) (hc : c = (J : ℝ)/2)
  (g_def : ∀ x : ℝ, g x = Real.exp (-(a*(x-c)^2/2)))
  (th_def : ∀ u : ℝ, th u = u/2*Real.log (u/(2*Real.pi))-u/2-Real.pi/8+1/(48*u))
  (hEa : Ea = (be_eaF N KM : ℝ)/2^72) (hEg : Eg = (be_egF N : ℝ)/2^40)
  (hfr : ∀ j < J, x j ≤ 2^41 ∧ y j ≤ 2^41 ∧ gl j ≤ 2^40 ∧
   ‖(((x j : ℝ)-2^40 : ℝ) : ℂ)+(((y j : ℝ)-2^40 : ℝ) : ℂ)*Complex.I
      - 2^32*((g j : ℂ)*Complex.exp (((th (T0+(j : ℝ)*(7/16)) : ℝ) : ℂ)*Complex.I)
         * ∑ n ∈ Icc 1 N, ((1 / √(n : ℝ) : ℝ) : ℂ)
          * Complex.exp (((-((T0+(j : ℝ)*(7/16))*Real.log n) : ℝ) : ℂ)*Complex.I))‖
    ≤ 2^32*(Ea+Eg*g j) ∧
   |(gl j : ℝ)-2^40*g j| ≤ 65*g j+3)
  (hlamOK : be_lamOK lam = true) (hlam0 : 2^40 ≤ lam) (hlam : lam ≤ 2^42) (hST : 0 < ST)
  (hct : ∀ r' ≤ 64, |(bb_ctv (be_ctabOf ds) r' : ℝ)-2^40*Real.cos (Real.pi*r'/(2*(64 : ℕ)))| ≤ 1)
  (fcos_ok : ∀ u : ℕ, u < 79228162514264337593543950336 →
   |(nx_fcos u : ℝ)-281474976710656 *
    (1+Real.cos (2*Real.pi*(u/79228162514264337593543950336)))| ≤ 14500)
  (hfit : ∀ k < 33, be_psiE k (nx_fcos (be_psiUn k)) (nx_fcos (be_psiUd k)) < 2^(128 : ℕ))
  (hcosq : ∀ τ : ℚ, 0 < τ → Real.cos (2*Real.pi*(√((τ : ℝ)/(2*Real.pi)) - ⌊√((τ : ℝ)/(2*Real.pi))⌋₊)) ≠ 0)
  (fin_ok : ∀ {T D N L H B : ℕ} {sg : Bool} {sum : ℝ}, 0 < T → 0 < D →
   nx_fin T D N L H B sg = true → (L : ℝ)-B ≤ 281474976710656*sum →
   281474976710656*sum ≤ (H : ℝ)-B →
   ⌊√((T : ℝ)/D/(2*Real.pi))⌋₊ = N ∧
   5*((T : ℝ)/D)^(-(3/4 : ℝ)) < (if sg then 1 else -1) *
    (2*sum+(-1)^(N+1)*((T : ℝ)/D/(2*Real.pi))^(-(1/4 : ℝ)) *
      (Real.cos (2*Real.pi*((√((T : ℝ)/D/(2*Real.pi))-N)^2
         - (√((T : ℝ)/D/(2*Real.pi))-N)-1/16))
        / Real.cos (2*Real.pi*(√((T : ℝ)/D/(2*Real.pi))-N))))) :
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧
   τ 0 = ((112*be_j0Of N sh+sh : ℕ) : ℚ)/256+7/1024*((posA/96*64+posA%96 : ℕ) : ℚ) ∧
   τ n ≤ ((112*be_j0Of N sh+sh : ℕ) : ℚ)/256+7/1024*((posB/96*64+posB%96 : ℕ) : ℚ) ∧
   ∀ i : ℕ, i ≤ n →
    (let t : ℝ := (τ i : ℝ)
     let a : ℝ := √(t/(2*Real.pi))
     let p : ℝ := a - ⌊a⌋₊
     5*t^(-(3/4 : ℝ)) < (-1 : ℝ)^(s+i) *
      (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
         Real.cos (t/2*Real.log (t/(2*Real.pi))-t/2-Real.pi/8+1/(48*t)-t*Real.log n) / √n
       + (-1)^(⌊a⌋₊ + 1)*(t/(2*Real.pi))^(-(1/4 : ℝ)) *
         (Real.cos (2*Real.pi*(p^2-p-1/16))/Real.cos (2*Real.pi*p)))) := by
 obtain ⟨hsh, hshape, hsq, hrange, -, hpsi, -, hseg, hfitOK, -⟩ := EntryCov.blockK_parts be_blockK_def hok
 have hokB := EntryCov.backE_backOK be_backE_def hk
 obtain ⟨-, -, -, hJ17, hJM, -, hKM7, hKM18, hN40, hN1545⟩ := EntryCov.shape_sound be_shapeOK_def hshape
 obtain ⟨hAB, -, hAs, hBs, hrA, hrB⟩ := EntryCov.range_sound be_fIdx_def be_fA_def be_fB_def be_posOf_def be_rangeOK_def hsh hN40 hN1545 (EntryCov.j0Of_le be_j0Of_def N sh) hrange
 obtain ⟨hs0, -, hsegs⟩ := BackThr.segChk_all be_segChk1_def be_segChk_def hseg
 obtain ⟨hBmO, hOB⟩ := EntryCov.eAbs_fit be_isqFrom_def be_isq_def be_sqUp_def be_eaF_def be_eAbs_def hN1545 hKM18 hlam rfl rfl rfl
 have hT' : ∀ r : ℝ, ((((112*be_j0Of N sh+sh : ℕ) : ℚ)/256 : ℚ) : ℝ)+((7/1024 : ℚ) : ℝ)*((64 : ℕ) : ℝ)*r
   = (112*((be_j0Of N sh : ℕ) : ℝ)+sh)/256+7/16*r := by
  intro r; push_cast; ring
 have key := fun m hm => BackThr.segChk2_real be_segChk2_def (hsegs m hm)
 simp only [← hT', imp_and, forall_and] at key
 obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩ := key
 choose! τm k6a k6b k6c using k6
 obtain ⟨hS, hO⟩ := Compose.close_pts (N := N)
  (LO := fun m => (be_segLo be_psiTab m : ℝ)/2^(40 : ℕ)) (HI := fun m => (be_segHi be_psiTab m : ℝ)/2^(40 : ℕ))
  (sa := fun m => ((m-1 : ℕ) : ℝ)/64) (sb := fun m => ((m : ℝ)+1)/64)
  (fun τ i h => h) hcosq (by norm_num : 0 < 16) rfl (BackVal.psitab_valid be_fld_def be_psiUn_def be_psiUd_def be_psiE_def be_psiChk_def be_psiTab_def be_psiOK_def be_psiIx_def be_psiL_def be_psiH_def fcos_ok hpsi hfit rfl rfl)
  (fun m _ i h1 h2 => div_le_div_of_nonneg_right
   (by exact_mod_cast (BackThr.seg_psi be_nmin_def be_nmax_def be_segLo_def be_segHi_def (PT := be_psiTab) h1 h2).1) (by positivity))
  (fun m _ i h1 h2 => div_le_div_of_nonneg_right
   (by exact_mod_cast (BackThr.seg_psi be_nmin_def be_nmax_def be_segLo_def be_segHi_def (PT := be_psiTab) h1 h2).2) (by positivity))
  (fun m _ => by rcases m with _ | m <;> norm_num) (fun m _ => by norm_num)
 have ha0 : 0 ≤ a := by rw [ha]; positivity
 have hcJ : 2*c = J := by rw [hc]; ring
 have h1200 : 1200 ≤ J := hJ ▸ EntryCov.jOf_ge be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def hN40 hN1545 hsh
 obtain ⟨hpos, hglo, hghi, hgD, hgc2, hgc3, hgδ⟩ := EntryCov.geometry_refine be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def hN40 hN1545 hsh hJ hT0 rfl hc rfl
  rfl rfl rfl rfl rfl
 obtain ⟨haB, haσ0, haσ, haE0, haE1⟩ := EntryCov.allowance_refine be_sqOK_def be_eAbs_def be_er40_def hN40 hsq h1200 hJM hlam ha rfl rfl rfl rfl
  rfl rfl rfl rfl rfl rfl rfl hEa.le hEg.le rfl rfl
 have hρ57 := EntryCov.rho57_sound be_rho_def hJM (by omega) ha rfl rfl rfl
 have hΛ := EntryCov.lamOK_sound be_lamOK_def hlamOK rfl rfl rfl rfl rfl
 have hthr := fun (μ : ℕ) (hμ : μ ≤ 2^29) => EntryCov.allowance_thr (be_eAbs := be_eAbs) (N := N) (KM := KM)
  (lam := lam) (eG := 68) rfl rfl rfl rfl rfl hμ (by norm_num) (by norm_num)
 have hEa0 : 0 ≤ Ea := hEa ▸ div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
 have hEg0 : 0 ≤ Eg := hEg ▸ div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
 obtain ⟨F, F_def⟩ : ∃ F : ℝ → ℂ, ∀ x : ℝ, F x = (g x : ℂ) * ∑ n ∈ Icc 1 N,
   Complex.exp (((th (T0+x*(7/16))-(T0+x*(7/16))*Real.log n : ℝ) : ℂ)*Complex.I)
    / ((√(n : ℝ) : ℝ) : ℂ) := ⟨_, fun _ => rfl⟩
 have hlane := fun i hi => BackRef.front_lane F_def (Bc := 2^40) (by norm_num) rfl rfl (hfr i hi).2.2.2.1
 have hΛ1 : (1 : ℝ) ≤ (lam : ℝ)/2^40 := (one_le_div (by positivity)).mpr (by exact_mod_cast hlam0)
 have h9 : (0 : ℝ) ≤ 9*((57 : ℕ) : ℝ)/2^(40 : ℕ) := by positivity
 have hm : ∀ {e : ℝ}, 0 ≤ e → e ≤ ((lam : ℝ)/2^40+9*((57 : ℕ) : ℝ)/2^(40 : ℕ))*e :=
  fun he => le_mul_of_one_le_left he (by linarith only [hΛ1, h9])
 have hEaE0 := (hm hEa0).trans haE0
 have hEgE1 : Eg ≤ (be_er40 N lam J KM : ℝ)/2^40 := by
  refine (le_add_of_le_of_nonneg (hm hEg0) ?X).trans ((le_mul_of_one_le_right (add_nonneg (hEg0.trans (hm hEg0)) ?X)
   (le_trans (Real.one_le_exp (mul_nonneg (mul_nonneg ha0 (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (by norm_num)))) hρ57)).trans haE1)
  refine mul_nonneg (Finset.sum_nonneg (fun n _ => div_nonneg zero_le_one (Real.sqrt_nonneg _)))
   (add_nonneg (add_nonneg h9 (mul_nonneg (pow_nonneg (by norm_num) _)
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))))
    (mul_nonneg (div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) ?_))
  have : (0 : ℝ) ≤ ((57 : ℕ) : ℝ)/2^(40 : ℕ) := by positivity
  linarith only [hΛ1, this]
 have hT0q : T0 = ((((112*be_j0Of N sh+sh : ℕ) : ℚ)/256 : ℚ) : ℝ) := by rw [hT0]; push_cast; ring
 have hHq : (7/16 : ℝ) = ((7/1024 : ℚ) : ℝ)*((64 : ℕ) : ℝ) := by push_cast; norm_num
 have hfitB : 57*2^40*2^(40+5) ≤ 2^(96-3) := by norm_num
 have hxi : ∀ i < J, (x i : ℤ) = (fun i => (x i : ℤ)-(2^40 : ℕ)) i+(2^40 : ℕ) := fun i _ => by ring
 have hyi : ∀ i < J, (y i : ℤ) = (fun i => (y i : ℤ)-(2^40 : ℕ)) i+(2^40 : ℕ) := fun i _ => by ring
 have hxb : ∀ i < J, x i ≤ 2*2^40 := fun i hi => by have := (hfr i hi).1; omega
 have hyb : ∀ i < J, y i ≤ 2*2^40 := fun i hi => by have := (hfr i hi).2.1; omega
 have hgl : ∀ i < J, |(gl i : ℝ)-2^40*Real.exp (-(a*((i : ℝ)-c)^2/2))| ≤ 68 := fun i hi => by
  have h := (hfr i hi).2.2.2.2
  rw [g_def] at h
  linarith only [h, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ a*((i : ℝ)-c)^2/2))]
 have haJ : a*(J : ℝ)^2 ≤ 23/10*Real.pi^2 := by
  have hr : 2*(J : ℝ)/2^KM ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hJM)
  rw [ha, show 23/10*(2*Real.pi/2^KM)^2*(J : ℝ)^2
   = 23/10*Real.pi^2*(2*(J : ℝ)/2^KM)^2 by ring]
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (sq_nonneg _))
   (pow_le_one₀ (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)) hr)
 have hgl1 : ∀ i < J, 1 ≤ gl i := fun i hi => by
  have h1 := BackThr.gl_ge (FD := 40) ha0 hcJ hi hgl
  have h2 := BackThr.gauss_end_ge haJ
  exact_mod_cast (by linarith only [h1, h2] : (1 : ℝ) ≤ gl i)
 obtain ⟨Lf, Hf, Bf, Tf, hTf, hsd⟩ := EntryCov.hook_single_def bh_gLo_def bh_gHi_def bh_sgChk_def bh_sgl_def be_hook_def
  (single := be_hook N sh (be_j0Of N sh) KM (be_eAbs N lam KM) (be_er40 N lam J KM) (pack 96 J gl))
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
 have hmu : ∀ {v : ℕ}, v ≤ 2^29 → v*2^40 ≤ 2^70 := fun h => (Nat.mul_le_mul_right _ h).trans (by norm_num)
 have hpn : 0 < 112*be_j0Of N sh+sh := Nat.pos_of_ne_zero fun h => by simp [hT0, h] at hpos
 exact Compose.block_core pack_def lane_def ones_def bits_def lastIs_zero lastIs_succ altCount_def conv_def bb_onesN_def bb_lsum_def bb_lane_def bb_cutN_def bb_force_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_ctv_def bb_tapB_def bb_tapR_def bb_tapI_def bb_refRe_def bb_bitP_def bb_bitQ_def bb_sf_def bb_glow_def bb_had_def bb_thrV_def bb_pj_def bb_pq_def bb_ps_def bb_pk_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def bb_sp1_def bb_sps_def bb_pcL_def bb_altB_def bb_fin_def bb_bulkD_def bb_offs_def bb_bulk0_def bb_stage_def bb_backOK_def (t₀ := ((112*be_j0Of N sh+sh : ℕ) : ℚ)/256) (h := 7/1024) (W := 96) (w8 := 12)
  (FP := 32) (FT := 40) (FC := 40) (L := 57) (RS := 64) (SQ := 6) (FD := 40) (δ := 2^36) (Bc := 2^40)
  (x := x) (gl := gl) (a := a) (c := c) (eG := 68)
  (bk := fun q => if q = 0 then bb_bulk0 96 40 57 (2^40) (ones 96 J) (pack 96 J x)
   else bb_bulkD 96 40 40 57 64 (2^40) (be_ctabOf ds) (bb_onesN 96 (Nat.add J (Nat.mul 2 57)))
    (Nat.mul (Nat.shiftLeft 2 40) (Nat.mul (pack 96 J x) (bb_onesN 96 (Nat.mul 2 57))))
    (Nat.mul (Nat.shiftLeft 2 40) (Nat.mul (pack 96 J y) (bb_onesN 96 (Nat.mul 2 57))))
    (pack 96 J x) (pack 96 J y) q)
  hS hO (by norm_num) rfl (by norm_num) (lt_of_le_of_lt hJ17 (by norm_num)) (by norm_num) (by norm_num) hST hAB
  hsA hBs (by decide) rfl rfl rfl rfl rfl (if_pos rfl) (fun m => if_neg m.succ_ne_zero) (by omega) hAs
  (by norm_num)
  (SeedFacts.seed_floor_d20 (by norm_num) (by push_cast at hrA ⊢; linarith only [hrA])
   (by rw [Nat.cast_sub (by omega)]; push_cast at hrB ⊢; linarith only [hrB]))
  rfl hxb (by norm_num)
  (fun j hj tt htt => by
   have h := Compose.hre_of_F F_def (hlane j hj)
   rw [show T0+(j : ℝ)*(7/16) = tt by rw [htt, hT0]; push_cast; ring, g_def, th_def] at h
   exact le_trans (by push_cast at h ⊢; exact h) (mul_le_mul_of_nonneg_left
    (add_le_add hEaE0 (mul_le_mul_of_nonneg_right hEgE1 (Real.exp_nonneg _))) (by norm_num)))
  rfl ha0 hcJ hgl hgl1 (fun i hi => (hfr i hi).2.2.1) (by norm_num) (EntryCov.rho1_sound be_rho_def hJM hKM7 ha rfl)
  (fun q hq1 hq =>
   let ⟨d, hd, hdb, hdv⟩ := BackRef.bulk_lanes pack_def ones_def conv_def lagW_def bb_onesN_def bb_lsum_def bb_cutN_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_tapB_def bb_tapR_def bb_tapI_def bb_refRe_def bb_bulkD_def g_def th_def F_def (ξ := fun i => (x i : ℤ)-(2^40 : ℕ))
    (η := fun i => (y i : ℤ)-(2^40 : ℕ)) (by norm_num) (by norm_num) hq1 hq (by norm_num) (by norm_num)
    (by norm_num) hfitB (by decide) rfl rfl rfl hct rfl rfl hxi hyi hxb hyb hlane hEa0 hEg0 ha0 hpos
    (by norm_num) (by omega) hglo hghi hgD hgc2 hgc3 haB haσ0 haσ hgδ hρ57 (hΛ q hq1 hq) haE0 haE1
   ⟨d, hd, fun i hi => (hdb i hi).2, fun j h1 h2 tt htt => (hdv j h1 h2).imp fun u hu =>
    ⟨hu.1, Compose.lane_form g_def th_def (by norm_num) hT0q hHq hu.2 tt htt⟩⟩)
  (fun j q sg hq1 hq hj1 hj2 hsp tt htt => (BackRef.sparse_value pack_def lane_def ones_def conv_def lagW_def bb_onesN_def bb_lsum_def bb_lane_def bb_cutN_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_tapB_def bb_tapR_def bb_tapI_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def g_def th_def F_def (ξ := fun i => (x i : ℤ)-(2^40 : ℕ))
    (η := fun i => (y i : ℤ)-(2^40 : ℕ)) (by norm_num) (by norm_num) hq1 hq (by norm_num) (by norm_num)
    (by norm_num) hfitB (by decide) hct rfl rfl hxi hyi hxb hyb hlane hEa0 hEg0 ha0 hpos
    (by norm_num) (by omega) hglo hghi hgD hgc2 hgc3 haB haσ0 haσ hgδ hρ57 (hΛ q hq1 hq) haE0 haE1 hj1 hj2
    hsp).imp fun u hu => ⟨Compose.lane_form g_def th_def (by norm_num) hT0q hHq hu.1 tt htt, hu.2⟩)
  (fun hA hB hval => Single.hsi_single (fin := nx_fin) fin_ok (FD := 40) (eG := 68) hsd (fun τ i h => h) ha0
   (by norm_num) (by norm_num) (fun j q _ => ⟨by rw [hTf]; omega, by rw [hTf]; push_cast; ring⟩) (by norm_num)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA hB
   (fun i hi => by
    rw [Compose.bb_lane_pack pack_def lane_def bb_lane_def (fun k hk => lt_of_le_of_lt (hfr k hk).2.2.1 (by norm_num)) hi]
    exact hgl i hi)
   (EntryCov.chord_sound ha.le (by norm_num)) (EntryCov.hook_hE0 _) (EntryCov.hook_hE1 _) hval)
  hs0 k1 (BackThr.fit_sound be_fitOK_def hfitOK).2
  (fun k hk => by
   have h1 := k2 k hk
   have h2 := k3 k hk
   split_ifs at h1 h2
   exacts [⟨hmu h1, hmu h2⟩, ⟨hmu h2, hmu h1⟩])
  hBmO hOB
  (by
   rcases Nat.mod_two_eq_zero_or_one N with h | h
   ·
    rw [if_neg (by omega)]
    refine ⟨by show Nat.beq (N%2) 1 = false; rw [h]; rfl, by show Nat.beq (N%2) 0 = true; rw [h]; rfl,
      fun k _ => ?_⟩
    rw [if_neg (by omega), if_neg (by omega)]
    exact ⟨rfl, rfl⟩
   ·
    rw [if_pos h]
    refine ⟨by show Nat.beq (N%2) 1 = true; rw [h]; rfl, by show Nat.beq (N%2) 0 = false; rw [h]; rfl,
      fun k _ => ?_⟩
    rw [if_pos h, if_pos h]
    exact ⟨rfl, rfl⟩)
  (by have := Real.pi_gt_d20; norm_num at this ⊢; linarith only [this])
  (by have := Real.pi_lt_d20; norm_num at this ⊢; linarith only [this])
  (fun k _ => div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by norm_num)) k4 k5 k11
  (fun k _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) k6a k6b k7 k6c k8 k9 k10 k12 k13
  (fun k hk => (hthr _ (k2 k hk)).2.2) (fun k hk => (hthr _ (k3 k hk)).2.1) (hthr 0 (by norm_num)).1 hokB
theorem block_sound
  {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
 {lane : ℕ → ℕ → ℕ → ℕ}
 (lane_def : ∀ (w X j : ℕ), lane w X j = X/2^(w*j)%2^w)
 {ones : ℕ → ℕ → ℕ}
 (ones_def : ∀ (w J : ℕ), ones w J = pack w J (fun _ => 1))
 {bits : ℕ → ℕ → (ℕ → Bool) → ℕ}
 (bits_def : ∀ (w J : ℕ) (p : ℕ → Bool), bits w J p = pack w J (fun j => if p j then 1 else 0))
 {lastIs : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool}
 (lastIs_zero : ∀ (p q : ℕ → Bool), lastIs p q 0 = false)
 (lastIs_succ : ∀ (p q : ℕ → Bool) (j : ℕ), lastIs p q (j+1) = if p j then true else if q j then false else lastIs p q j)
 {altCount : (ℕ → Bool) → (ℕ → Bool) → ℕ → ℕ}
 (altCount_def : ∀ (p q : ℕ → Bool) (J : ℕ), altCount p q J = ((range J).filter (fun j => q j = true ∧ lastIs p q j = true)).card+((range J).filter (fun j => p j = true ∧ lastIs q p j = true)).card)
 {conv : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ}
 (conv_def : ∀ (J M : ℕ) (x y : ℕ → ℕ) (p : ℕ), conv J M x y p = ∑ q ∈ range M, if q ≤ p ∧ p-q < J then x (p-q)*y q else 0)
 {lagW : ℕ → (ℕ → ℝ) → ℝ → ℕ → ℝ}
 (lagW_def : ∀ (n : ℕ) (v : ℕ → ℝ) (x : ℝ) (i : ℕ), lagW n v x i = ∏ j ∈ (range n).erase i, (x-v j)/(v i-v j))
 {bb_onesN : Nat → Nat → Nat}
 (bb_onesN_def : ∀ (W n : Nat), bb_onesN W n = Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n W)) 1) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_lsum : Nat → Nat → Nat}
 (bb_lsum_def : ∀ (W T : Nat), bb_lsum W T = Nat.mod T (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_lane : Nat → Nat → Nat → Nat}
 (bb_lane_def : ∀ (W V j : Nat), bb_lane W V j = Nat.land (Nat.shiftRight V (Nat.mul j W)) (Nat.sub (Nat.shiftLeft 1 W) 1))
 {bb_cutN : Nat → Nat → Nat → Nat → Nat}
 (bb_cutN_def : ∀ (W n g V : Nat), bb_cutN W n g V = Nat.shiftRight (Nat.land V (Nat.mul (bb_onesN W n) (Nat.sub (Nat.shiftLeft 1 W) (Nat.shiftLeft 1 g)))) g)
 {bb_force : Nat → (Nat → Bool) → Bool}
 (bb_force_def : ∀ (q : Nat) (g : Nat → Bool), bb_force q g = Nat.rec (motive := fun _ => Bool) (g 0) (fun m _ => g (Nat.succ m)) q)
 {bb_rd0 : Nat → Nat → Nat}
 (bb_rd0_def : ∀ (L RS : Nat), bb_rd0 L RS = Nat.rec (Nat.pow RS (Nat.sub (Nat.mul 2 L) 1)) (fun i ih => Nat.mul ih (Nat.succ i)) (Nat.sub (Nat.mul 2 L) 1))
 {bb_adk : Nat → Nat → Nat → Nat → Nat}
 (bb_adk_def : ∀ (L RS r i : Nat), bb_adk L RS r i = Bool.rec (motive := fun _ => Nat) (Nat.add r (Nat.mul (Nat.sub i L) RS)) (Nat.sub (Nat.mul (Nat.sub L i) RS) r) (Nat.ble (Nat.succ i) L))
 {bb_prd : Nat → Nat → Nat → Nat}
 (bb_prd_def : ∀ (L RS r : Nat), bb_prd L RS r = Nat.rec 1 (fun i ih => Nat.mul ih (bb_adk L RS r i)) (Nat.mul 2 L))
 {bb_mag1 : Nat → Nat → Nat}
 (bb_mag1_def : ∀ (num den : Nat), bb_mag1 num den = Nat.div (Nat.add num den) (Nat.mul 2 den))
 {bb_magsLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_magsLoop_def : ∀ (W L RS r num : Nat), bb_magsLoop W L RS r num = Nat.rec (fun _ acc => acc) (fun i ih RD acc => ih (Nat.div (Nat.mul RD (Nat.sub (Nat.mul 2 L) i)) i) (Nat.add (Nat.shiftLeft acc W) (bb_mag1 num (Nat.mul (bb_adk L RS r i) RD)))))
 {bb_mags : Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_mags_def : ∀ (W FT L RS r : Nat), bb_mags W FT L RS r = bb_magsLoop W L RS r (Nat.shiftLeft (bb_prd L RS r) (Nat.succ FT)) (Nat.mul 2 L) (bb_rd0 L RS) 0)
 {bb_per4 : Nat → Nat → Nat → Nat}
 (bb_per4_def : ∀ (W L a : Nat), bb_per4 W L a = Nat.mod (Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 W) 1) (Nat.mul a W)) (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 4 W) (Nat.succ L))) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 W)) 1))) (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 L) W)))
 {bb_cls4 : Nat → Nat → Nat → Bool → Nat}
 (bb_cls4_def : ∀ (W L q : Nat) (hi : Bool), bb_cls4 W L q hi = Bool.rec (motive := fun _ => Nat) (Nat.land (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul L W)) 1)) (Nat.shiftLeft (Nat.shiftRight (bb_per4 W L (Nat.mod (Nat.sub (Nat.add L 4) q) 4)) (Nat.mul L W)) (Nat.mul L W)) hi)
 {bb_mCp : Nat → Nat → Nat}
 (bb_mCp_def : ∀ (W L : Nat), bb_mCp W L = Nat.add (bb_cls4 W L 0 true) (bb_cls4 W L 2 false))
 {bb_mCn : Nat → Nat → Nat}
 (bb_mCn_def : ∀ (W L : Nat), bb_mCn W L = Nat.add (bb_cls4 W L 2 true) (bb_cls4 W L 0 false))
 {bb_mSp : Nat → Nat → Nat}
 (bb_mSp_def : ∀ (W L : Nat), bb_mSp W L = Nat.add (bb_cls4 W L 3 true) (bb_cls4 W L 1 false))
 {bb_mSn : Nat → Nat → Nat}
 (bb_mSn_def : ∀ (W L : Nat), bb_mSn W L = Nat.add (bb_cls4 W L 1 true) (bb_cls4 W L 3 false))
 {bb_ctv : Nat → Nat → Nat}
 (bb_ctv_def : ∀ (ctab r : Nat), bb_ctv ctab r = Nat.land (Nat.shiftRight ctab (Nat.mul 64 r)) 18446744073709551615)
 {bb_tapB : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapB_def : ∀ (W FT FC L p1 p2 A B C D : Nat), bb_tapB W FT FC L p1 p2 A B C D = bb_cutN W (Nat.mul 2 L) FC (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.shiftLeft 2 (Nat.add FT FC)) (bb_onesN W (Nat.mul 2 L))) (Nat.mul p1 A)) (Nat.mul p2 B)) (Nat.add (Nat.mul p1 C) (Nat.mul p2 D))))
 {bb_tapR : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapR_def : ∀ (W FT FC L RS ctab r : Nat), bb_tapR W FT FC L RS ctab r = bb_tapB W FT FC L (bb_ctv ctab r) (bb_ctv ctab (Nat.sub RS r)) (Nat.land (bb_mags W FT L RS r) (bb_mCp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mCn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSn W L)))
 {bb_tapI : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_tapI_def : ∀ (W FT FC L RS ctab r : Nat), bb_tapI W FT FC L RS ctab r = bb_tapB W FT FC L (bb_ctv ctab (Nat.sub RS r)) (bb_ctv ctab r) (Nat.land (bb_mags W FT L RS r) (bb_mCp W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mCn W L)) (Nat.land (bb_mags W FT L RS r) (bb_mSp W L)))
 {bb_refRe : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_refRe_def : ∀ (W o2 Bc SX SY X Y TR TI : Nat), bb_refRe W o2 Bc SX SY X Y TR TI = Nat.sub (Nat.add (Nat.add (Nat.mul X TR) SY) (Nat.mul (Nat.sub (Nat.add (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.mul Bc (bb_lsum W TI))) (Nat.mul Bc (bb_lsum W TR))) o2)) (Nat.add (Nat.mul Y TI) SX))
 {bb_bitP : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bitP_def : ∀ (W L oJ o2 D TPs : Nat), bb_bitP W L oJ o2 D TPs = Nat.land (Nat.shiftRight (Nat.sub (Nat.add D (Nat.mul (Nat.add (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.shiftLeft 1 (Nat.sub W 3))) o2)) TPs) (Nat.add (Nat.sub W 1) (Nat.mul L W))) oJ)
 {bb_bitQ : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bitQ_def : ∀ (W L oJ o2 D TNs : Nat), bb_bitQ W L oJ o2 D TNs = Nat.land (Nat.shiftRight (Nat.sub (Nat.sub (Nat.mul (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.sub W 1)) (Nat.shiftLeft 1 (Nat.sub W 2))) (Nat.shiftLeft 1 (Nat.sub W 3))) o2) TNs) D) (Nat.add (Nat.sub W 1) (Nat.mul L W))) oJ)
 {bb_sf : Nat → Nat → Nat → Nat}
 (bb_sf_def : ∀ (seg i f : Nat), bb_sf seg i f = Nat.land (Nat.shiftRight seg (Nat.add (Nat.mul 384 i) (Nat.mul 128 f))) 340282366920938463463374607431768211455)
 {bb_glow : Nat → Nat → Nat → Nat}
 (bb_glow_def : ∀ (W J G : Nat), bb_glow W J G = Nat.sub (Nat.add (Nat.land G (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.div J 2) W)) 1)) (Nat.land (Nat.shiftRight G W) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.sub J 1) W)) (Nat.shiftLeft 1 (Nat.mul (Nat.div J 2) W))))) (bb_onesN W (Nat.sub J 1)))
 {bb_had : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_had_def : ∀ (W seg f : Nat), bb_had W seg f = Nat.rec (fun i A => Nat.mul (bb_sf seg i f) A) (fun d ih i A => (fun (k : Nat) => Nat.add (ih (Nat.mul 2 i) (Nat.land A (Nat.sub (Nat.shiftLeft 1 k) 1))) (Nat.shiftLeft (ih (Nat.succ (Nat.mul 2 i)) (Nat.shiftRight A k)) k)) (Nat.mul (Nat.sub (bb_sf seg (Nat.shiftLeft (Nat.succ (Nat.mul 2 i)) d) 0) (bb_sf seg (Nat.shiftLeft i (Nat.succ d)) 0)) W)))
 {bb_thrV : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat}
 (bb_thrV_def : ∀ (W SQ seg f OFFv Glo : Nat) (neg : Bool), bb_thrV W SQ seg f OFFv Glo neg = Bool.rec (motive := fun _ => Nat) (Nat.add OFFv (bb_had W seg f SQ 0 Glo)) (Nat.sub OFFv (bb_had W seg f SQ 0 Glo)) neg)
 {bb_pj : Nat → Nat}
 (bb_pj_def : ∀ (e : Nat), bb_pj e = Nat.land e 1048575)
 {bb_pq : Nat → Nat}
 (bb_pq_def : ∀ (e : Nat), bb_pq e = Nat.land (Nat.shiftRight e 20) 63)
 {bb_ps : Nat → Nat}
 (bb_ps_def : ∀ (e : Nat), bb_ps e = Nat.land (Nat.shiftRight e 26) 1)
 {bb_pk : Nat → Nat}
 (bb_pk_def : ∀ (e : Nat), bb_pk e = Nat.land (Nat.shiftRight e 27) 1)
 {bb_win : Nat → Nat → Nat → Nat → Nat}
 (bb_win_def : ∀ (W L V j : Nat), bb_win W L V j = Nat.land (Nat.shiftRight V (Nat.mul (Nat.sub (Nat.succ j) L) W)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 L) W)) 1))
 {bb_dotL : Nat → Nat → Nat → Nat → Nat}
 (bb_dotL_def : ∀ (W L A T : Nat), bb_dotL W L A T = bb_lane W (Nat.mul A T) (Nat.sub (Nat.mul 2 L) 1))
 {bb_spCmp : Nat → Bool → Nat → Nat → Nat → Nat → Bool}
 (bb_spCmp_def : ∀ (W : Nat) (sg : Bool) (s1 s2 tpl tnl : Nat), bb_spCmp W sg s1 s2 tpl tnl = Bool.rec (motive := fun _ => Bool) (Nat.ble (Nat.add s1 tnl) (Nat.add s2 (Nat.shiftLeft 1 (Nat.sub W 3)))) (Nat.ble (Nat.add s2 tpl) (Nat.add s1 (Nat.shiftLeft 1 (Nat.sub W 3)))) sg)
 {bb_spVal : Nat → Nat → Nat → Nat → Bool → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (bb_spVal_def : ∀ (W FT L Bc : Nat) (sg : Bool) (wx wy TR TI tpl tnl : Nat), bb_spVal W FT L Bc sg wx wy TR TI tpl tnl = bb_spCmp W sg (Nat.add (Nat.add (bb_dotL W L wx TR) (Nat.mul (Nat.shiftLeft 2 FT) (bb_lsum W wy))) (Nat.mul Bc (bb_lsum W TI))) (Nat.add (Nat.add (bb_dotL W L wy TI) (Nat.mul (Nat.shiftLeft 2 FT) (bb_lsum W wx))) (Nat.mul Bc (bb_lsum W TR))) tpl tnl)
 {bb_sp1 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → (Nat → Nat → Bool → Nat → Bool) → Nat → Nat → Bool → ((Nat → Nat → Bool → Bool)) → Bool}
 (bb_sp1_def : ∀ (W FT FC L RS Bc ctab X Y TP TN e : Nat) (bulk : Nat → Nat) (single : Nat → Nat → Bool → Nat → Bool) (Pa Qa : Nat) (ok : Bool) (f : (Nat → Nat → Bool → Bool)), bb_sp1 W FT FC L RS Bc ctab X Y TP TN e bulk single Pa Qa ok f = bb_force (bb_pq e) (fun q => (fun (b : Bool) (pos : Nat) => Bool.rec (motive := fun _ => Bool) (f Pa (Nat.lor Qa pos) (and ok b)) (f (Nat.lor Pa pos) Qa (and ok b)) (Nat.beq (bb_ps e) 1)) (and (Nat.ble (Nat.succ q) RS) (Bool.rec (motive := fun _ => Bool) (and (Nat.ble 1 q) (bb_spVal W FT L Bc (Nat.beq (bb_ps e) 1) (bb_win W L X (bb_pj e)) (bb_win W L Y (bb_pj e)) (bb_tapR W FT FC L RS ctab q) (bb_tapI W FT FC L RS ctab q) (bb_lane W TP (bb_pj e)) (bb_lane W TN (bb_pj e)))) (single (bb_pj e) q (Nat.beq (bb_ps e) 1) (bb_lane W (bulk q) (Nat.add (bb_pj e) L))) (Nat.beq (bb_pk e) 1))) (Nat.shiftLeft 1 (Nat.add (Nat.mul (bb_pj e) W) q))))
 {bb_sps : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → (Nat → Nat → Bool → Nat → Bool) → Nat → Nat → Nat → Bool → (Nat → Nat → Bool → Bool) → Bool}
 (bb_sps_def : ∀ (W FT FC L RS Bc ctab X Y TP TN plist : Nat) (bulk : Nat → Nat) (single : Nat → Nat → Bool → Nat → Bool), bb_sps W FT FC L RS Bc ctab X Y TP TN plist bulk single = Nat.rec (fun Pa Qa ok f => f Pa Qa ok) (fun i ih Pa Qa ok f => bb_sp1 W FT FC L RS Bc ctab X Y TP TN (Nat.shiftRight plist (Nat.mul 32 i)) bulk single Pa Qa ok (fun P2 Q2 ok2 => ih P2 Q2 ok2 f)))
 {bb_pcL : Nat → Nat → Nat → Nat}
 (bb_pcL_def : ∀ (W oJ V : Nat), bb_pcL W oJ V = (fun (v1 : Nat) => (fun (v2 : Nat) => (fun (t : Nat) => Nat.add (Nat.land t 4294967295) (Nat.shiftRight t 32)) (bb_lsum W (Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.add v2 (Nat.shiftRight v2 4)) (Nat.mul oJ 0x0F0F0F0F0F0F0F0F)) 0x01010101) 24) (Nat.mul oJ 0xFF000000FF)))) (Nat.add (Nat.land v1 (Nat.mul oJ 0x3333333333333333)) (Nat.land (Nat.shiftRight v1 2) (Nat.mul oJ 0x3333333333333333)))) (Nat.sub V (Nat.land (Nat.shiftRight V 1) (Nat.mul oJ 0x5555555555555555))))
 {bb_altB : Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_altB_def : ∀ (W oJ P1 Q1 S : Nat), bb_altB W oJ P1 Q1 S = bb_pcL W oJ (Nat.add (Nat.sub Q1 (Nat.land (Nat.sub (Nat.add Q1 S) P1) Q1)) (Nat.sub P1 (Nat.land (Nat.sub (Nat.add P1 S) Q1) P1))))
 {bb_fin : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Nat → Bool → Bool}
 (bb_fin_def : ∀ (W L J oJ posA posB n : Nat) (sA : Bool) (P Q : Nat) (ok : Bool), bb_fin W L J oJ posA posB n sA P Q ok = and ok (and (Nat.beq (bb_altB W oJ (Nat.land P (Nat.sub (Nat.shiftLeft 2 posB) (Nat.shiftLeft 1 posA))) (Nat.land Q (Nat.sub (Nat.shiftLeft 2 posB) (Nat.shiftLeft 1 posA))) (Nat.shiftLeft 1 (Nat.mul J W))) n) (and (and (Nat.beq (Nat.land (Nat.shiftRight (Bool.rec (motive := fun _ => Nat) Q P sA) posA) 1) 1) (Nat.beq (Nat.land P Q) 0)) (and (Nat.ble (Nat.mul (Nat.sub L 1) W) posA) (Nat.ble (Nat.succ posB) (Nat.mul (Nat.sub J L) W))))))
 {bb_bulkD : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bulkD_def : ∀ (W FT FC L RS Bc ctab o2 SX SY X Y q : Nat), bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y q = bb_refRe W o2 Bc SX SY X Y (bb_tapR W FT FC L RS ctab q) (bb_tapI W FT FC L RS ctab q))
 {bb_offs : Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool}
 (bb_offs_def : ∀ (W L ST oJ o2 TPs TNs : Nat) (bulk : Nat → Nat), bb_offs W L ST oJ o2 TPs TNs bulk = Nat.rec (fun Pa Qa f => f Pa Qa) (fun r' ih Pa Qa f => bb_force (Nat.mul ST (Nat.succ r')) (fun q => ih (Nat.add Pa (Nat.shiftLeft (bb_bitP W L oJ o2 (bulk q) TPs) q)) (Nat.add Qa (Nat.shiftLeft (bb_bitQ W L oJ o2 (bulk q) TNs) q)) f)))
 {bb_bulk0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 (bb_bulk0_def : ∀ (W FT L Bc oJ X : Nat), bb_bulk0 W FT L Bc oJ X = Nat.shiftLeft (Nat.add (Nat.shiftLeft X FT) (Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.sub W 2)) (Nat.shiftLeft Bc FT)) oJ)) (Nat.mul L W))
 {bb_stage : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → (Nat → Nat → Bool → Nat → Bool) → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (bb_stage_def : ∀ (W FT FC L J RS ST ctab Bc TP TN plist np posA posB n : Nat) (sA : Bool) (single : Nat → Nat → Bool → Nat → Bool) (oJ o2 SX SY X Y : Nat), bb_stage W FT FC L J RS ST ctab Bc TP TN plist np posA posB n sA single oJ o2 SX SY X Y = (fun (bulk : Nat → Nat) (TPs TNs : Nat) => bb_offs W L ST oJ o2 TPs TNs bulk (Nat.sub (Nat.div RS ST) 1) (bb_bitP W L oJ o2 (bb_bulk0 W FT L Bc oJ X) TPs) (bb_bitQ W L oJ o2 (bb_bulk0 W FT L Bc oJ X) TNs) (fun P Q => bb_sps W FT FC L RS Bc ctab X Y TP TN plist (fun q => Nat.rec (motive := fun _ => Nat) (bb_bulk0 W FT L Bc oJ X) (fun m _ => bulk (Nat.succ m)) q) single np P Q true (bb_fin W L J oJ posA posB n sA))) (bb_bulkD W FT FC L RS Bc ctab o2 SX SY X Y) (Nat.shiftLeft TP (Nat.mul L W)) (Nat.shiftLeft TN (Nat.mul L W)))
 {bb_backOK : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool → Bool → (Nat → Nat → Bool → Nat → Bool) → Bool}
 (bb_backOK_def : ∀ (W FP FT FC L RS ST SQ J : Nat) (X Y G ctab seg OFF plist np posA posB n : Nat) (nP nN sA : Bool) (single : Nat → Nat → Bool → Nat → Bool), bb_backOK W FP FT FC L RS ST SQ J X Y G ctab seg OFF plist np posA posB n nP nN sA single = (fun (oJ o2 Glo : Nat) => bb_stage W FT FC L J RS ST ctab (Nat.shiftLeft 1 (Nat.add FP 8)) (bb_thrV W SQ seg 1 (Nat.mul OFF oJ) Glo nP) (bb_thrV W SQ seg 2 (Nat.mul OFF oJ) Glo nN) plist np posA posB n sA single oJ o2 (Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul X (bb_onesN W (Nat.mul 2 L)))) (Nat.mul (Nat.shiftLeft 2 FT) (Nat.mul Y (bb_onesN W (Nat.mul 2 L)))) X Y) (bb_onesN W J) (bb_onesN W (Nat.add J (Nat.mul 2 L))) (bb_glow W J G))
 {bf_awOf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {bf_btOf : ℕ → ℕ → ℕ → ℕ}
 {bf_c1Of : ℕ → ℕ → ℕ → ℕ → ℕ}
 {bf_c2Of : ℕ → ℕ → ℕ → ℕ → ℕ}
 {bf_c2piOf : ℕ → ℕ → ℕ → ℕ}
 {bf_c3Of : ℕ → ℕ → ℕ → ℕ → ℕ}
 {bf_c4Of : ℕ → ℕ → ℕ → ℕ → ℕ}
 {bf_cgOf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {bf_expTab : ℕ → ℕ → ℕ → ℕ → ℕ}
 {bf_front : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool}
 {bf_g0Of : ℕ → ℕ → ℕ → ℕ → ℕ}
 {bf_wtab : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
 {nx_fcos : ℕ → ℕ}
 {nx_fin : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool}
 {sc_cseeds : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ) × ℕ}
 {sc_seedOK : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
 {bh_gLo : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat}
 (bh_gLo_def : ∀ (gl : Nat → Nat) (RS CH j q : Nat), bh_gLo gl RS CH j q = Nat.sub (Nat.add (Nat.mul (Nat.sub RS q) (gl j)) (Nat.mul q (gl (Nat.succ j)))) CH)
 {bh_gHi : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat}
 (bh_gHi_def : ∀ (gl : Nat → Nat) (RS CH j q : Nat), bh_gHi gl RS CH j q = Nat.add (Nat.add (Nat.mul (Nat.sub RS q) (gl j)) (Nat.mul q (gl (Nat.succ j)))) CH)
 {bh_sgL : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 {bh_sgH : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 {bh_sgChk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool}
 (bh_sgChk_def : ∀ (P K b A0 A1 glo ghi L H B u : Nat) (rest : Bool), bh_sgChk P K b A0 A1 glo ghi L H B u rest = and (Nat.ble (Nat.add (Nat.mul (Nat.add L A1) (Nat.mul P glo)) (Nat.mul K (Nat.add b A0))) (Nat.add (Nat.mul K u) (Nat.mul B (Nat.mul P glo)))) (and (Nat.ble (Nat.add (Nat.mul (Nat.add L A1) (Nat.mul P ghi)) (Nat.mul K (Nat.add b A0))) (Nat.add (Nat.mul K u) (Nat.mul B (Nat.mul P ghi)))) (and (Nat.ble (Nat.add (Nat.mul K (Nat.add u A0)) (Nat.mul (Nat.add B A1) (Nat.mul P glo))) (Nat.add (Nat.mul H (Nat.mul P glo)) (Nat.mul K b))) (and (Nat.ble (Nat.add (Nat.mul K (Nat.add u A0)) (Nat.mul (Nat.add B A1) (Nat.mul P ghi))) (Nat.add (Nat.mul H (Nat.mul P ghi)) (Nat.mul K b))) rest))))
 {bh_sgl : (Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool) → (Nat → Nat) → (Nat → Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Bool}
 (bh_sgl_def : ∀ (fin : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool) (gl : Nat → Nat) (Tf : Nat → Nat → Nat) (RS N DEN A0 A1 CH P K b B : Nat) (j q : Nat) (sg : Bool) (u : Nat), bh_sgl fin gl Tf RS N DEN A0 A1 CH P K b B j q sg u = (fun (glo ghi : Nat) => (fun (L H : Nat) => bh_sgChk P K b A0 A1 glo ghi L H B u (fin (Tf j q) DEN N L H B sg)) (bh_sgL P K b B A0 A1 glo ghi u) (bh_sgH P K b B A0 A1 glo ghi u)) (bh_gLo gl RS CH j q) (bh_gHi gl RS CH j q))
 {be_nmin : Nat → Nat → Nat}
 (be_nmin_def : ∀ (a b : Nat), be_nmin a b = Bool.rec (motive := fun _ => Nat) b a (Nat.ble a b))
 {be_nmax : Nat → Nat → Nat}
 (be_nmax_def : ∀ (a b : Nat), be_nmax a b = Bool.rec (motive := fun _ => Nat) a b (Nat.ble a b))
 {be_fld : Nat → Nat → Nat}
 (be_fld_def : ∀ (T i : Nat), be_fld T i = Nat.land (Nat.shiftRight T (Nat.mul 64 i)) 18446744073709551615)
 {be_fIdx : Nat → Nat → Nat → Nat}
 (be_fIdx_def : ∀ (p n sh : Nat), be_fIdx p n sh = Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul 2048 p) (Nat.mul n n)) 699999999999999999999) (Nat.mul sh 400000000000000000000)) 700000000000000000000)
 {be_fA : Nat → Nat → Nat}
 (be_fA_def : ∀ (N sh : Nat), be_fA N sh = be_fIdx 314159265358979323847 N sh)
 {be_fB : Nat → Nat → Nat}
 (be_fB_def : ∀ (N sh : Nat), be_fB N sh = be_fIdx 314159265358979323846 (Nat.succ N) sh)
 {be_j0Of : Nat → Nat → Nat}
 (be_j0Of_def : ∀ (N sh : Nat), be_j0Of N sh = Nat.sub (Nat.div (be_fA N sh) 64) 56)
 {be_jOf : Nat → Nat → Nat}
 (be_jOf_def : ∀ (N sh : Nat), be_jOf N sh = Nat.mul 2 (Nat.div (Nat.sub (Nat.add (Nat.div (Nat.sub (be_fB N sh) 1) 64) 59) (be_j0Of N sh)) 2))
 {be_kmOf : Nat → Nat}
 {be_kkOf : Nat → Nat}
 {be_rlOf : Nat → Nat → Nat}
 (be_rlOf_def : ∀ (c4 J : Nat), be_rlOf c4 J = be_nmin 40 (Nat.sub 126 (Nat.log2 (Nat.mul c4 (Nat.mul (Nat.mul (Nat.div J 2) (Nat.div J 2)) (Nat.mul (Nat.div J 2) (Nat.div J 2)))))))
 {be_plOf : Nat → Nat}
 (be_plOf_def : ∀ (J : Nat), be_plOf J = be_nmin 78 (Nat.sub 94 (Nat.log2 J)))
 {be_posOf : Nat → Nat}
 (be_posOf_def : ∀ (f : Nat), be_posOf f = Nat.add (Nat.mul (Nat.div f 64) 96) (Nat.mod f 64))
 {be_shapeOK : Nat → Nat → Nat → Bool}
 (be_shapeOK_def : ∀ (N J KM : Nat), be_shapeOK N J KM = and (Nat.beq (Nat.mod J 2) 0) (and (and (Nat.ble 8 J) (Nat.ble 1024 J)) (and (Nat.ble J 131072) (and (Nat.ble (Nat.mul 2 J) (Nat.shiftLeft 1 KM)) (and (Nat.ble (Nat.succ (Nat.shiftLeft 1 KM)) (Nat.mul 4 J)) (and (Nat.ble 7 KM) (and (Nat.ble KM 18) (and (Nat.ble 40 N) (Nat.ble N 1545)))))))))
 {be_rangeOK : Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (be_rangeOK_def : ∀ (N sh j0 posA posB n : Nat), be_rangeOK N sh j0 posA posB n = and (and (Nat.ble (be_posOf (Nat.sub (be_fA N sh) (Nat.mul 64 j0))) posA) (Nat.ble posB (be_posOf (Nat.sub (Nat.sub (be_fB N sh) 1) (Nat.mul 64 j0))))) (and (and (Nat.ble posA posB) (Nat.ble 1 n)) (and (Nat.ble (Nat.succ (Nat.mod posA 96)) 64) (Nat.ble (Nat.succ (Nat.mod posB 96)) 64))))
 {be_isqFrom : Nat → Nat → Nat → Nat}
 (be_isqFrom_def : ∀ (c q g : Nat), be_isqFrom c q g = (fun x : Nat => Bool.rec (motive := fun _ => Nat) (Nat.sub x 1) x (Nat.ble (Nat.mul x x) q)) (Nat.rec (motive := fun _ => Nat) g (fun _ x => Nat.div (Nat.add x (Nat.div q x)) 2) c))
 {be_isq : Nat → Nat}
 (be_isq_def : ∀ (q : Nat), be_isq q = be_isqFrom 7 q (Nat.shiftLeft 2 (Nat.div (Nat.log2 q) 2)))
 {be_dTab : Nat → Nat}
 {be_dOK : Nat → Nat → Bool}
 {be_psiUn : Nat → Nat}
 (be_psiUn_def : ∀ (k : Nat), be_psiUn k = Nat.shiftLeft (Nat.mod (Nat.sub (Nat.add (Nat.mul k k) 8192) (Nat.add (Nat.mul 64 k) 256)) 4096) 84)
 {be_psiUd : Nat → Nat}
 (be_psiUd_def : ∀ (k : Nat), be_psiUd k = Nat.shiftLeft k 90)
 {be_psiE : Nat → Nat → Nat → Nat}
 (be_psiE_def : ∀ (k A C : Nat), be_psiE k A C = Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (Nat.add (Nat.div (Nat.shiftLeft (Nat.sub 281474976696156 A) 40) (Nat.sub 281474976725156 C)) (Nat.shiftLeft (Nat.succ (Nat.div (Nat.shiftLeft (Nat.sub 281474976725156 A) 40) (Nat.sub 281474976696156 C))) 64)) (Nat.add 549755813888 (Nat.shiftLeft 549755813888 64)) (Nat.beq k 16)) (Nat.add (Nat.div (Nat.shiftLeft (Nat.sub A 281474976725156) 40) (Nat.sub C 281474976696156)) (Nat.shiftLeft (Nat.succ (Nat.div (Nat.shiftLeft (Nat.sub A 281474976696156) 40) (Nat.sub C 281474976725156))) 64)) (Nat.ble (Nat.succ k) 16))
 {be_psiChk : Nat → Nat → Nat → Bool}
 (be_psiChk_def : ∀ (k A C : Nat), be_psiChk k A C = Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (and (Nat.ble (Nat.succ C) 281474976696156) (Nat.ble A 281474976696156)) true (Nat.beq k 16)) (and (Nat.ble 281474976725157 C) (Nat.ble 281474976725156 A)) (Nat.ble (Nat.succ k) 16))
 {be_psiTab : Nat}
 (be_psiTab_def : be_psiTab = Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (Nat.shiftLeft (be_psiE k (nx_fcos (be_psiUn k)) (nx_fcos (be_psiUd k))) (Nat.mul 128 k))) 33)
 {be_psiOK : Bool}
 (be_psiOK_def : be_psiOK = Nat.rec (motive := fun _ => Bool) true (fun k ih => and ih (be_psiChk k (nx_fcos (be_psiUn k)) (nx_fcos (be_psiUd k)))) 33)
 {be_psiIx : Nat → Nat}
 (be_psiIx_def : ∀ (k : Nat), be_psiIx k = Nat.sub k (Nat.mul 2 (Nat.sub k 32)))
 {be_psiL : Nat → Nat → Nat}
 (be_psiL_def : ∀ (T k : Nat), be_psiL T k = be_fld T (Nat.mul 2 (be_psiIx k)))
 {be_psiH : Nat → Nat → Nat}
 (be_psiH_def : ∀ (T k : Nat), be_psiH T k = be_fld T (Nat.succ (Nat.mul 2 (be_psiIx k))))
 {be_ctabOf : Nat → Nat}
 {be_lamOK : Nat → Bool}
 (be_lamOK_def : ∀ (lam : Nat), be_lamOK lam = Nat.rec (motive := fun _ => Bool) true (fun r ih => and ih (Nat.ble (bb_lsum 96 (bb_mags 96 40 57 64 (Nat.succ r))) lam)) 63)
 {be_sqUp : Nat → Nat}
 (be_sqUp_def : ∀ (N : Nat), be_sqUp N = Nat.succ (be_isq N))
 {be_sqOK : Nat → Bool}
 (be_sqOK_def : ∀ (N : Nat), be_sqOK N = Nat.ble N (Nat.mul (be_sqUp N) (be_sqUp N)))
 {be_eaF : Nat → Nat → Nat}
 (be_eaF_def : ∀ (N KM : Nat), be_eaF N KM = Nat.add (Nat.add (Nat.mul (Nat.mul 2 (be_sqUp N)) 8600000000000) (Nat.div (Nat.mul (Nat.mul (Nat.shiftLeft 1 (Nat.sub KM 1)) 51) (Nat.add 4294967296 (Nat.shiftLeft (Nat.add KM 2) 22))) 32)) (Nat.add (Nat.mul N 40000000000) 2199023255552))
 {be_egF : Nat → Nat}
 (be_egF_def : ∀ (N : Nat), be_egF N = Nat.mul (be_sqUp N) (Nat.add 8798 (Nat.div 660000000000 (Nat.mul N (Nat.mul N N)))))
 {be_rho : Nat → Nat → Nat → Nat}
 (be_rho_def : ∀ (c J KM : Nat), be_rho c J KM = (fun x : Nat => Nat.succ (Nat.add (Nat.add (Nat.shiftLeft 1 40) x) (Nat.shiftRight (Nat.mul x x) 40))) (Nat.succ (Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul 46 c) J) 40) (Nat.shiftLeft 1 (Nat.mul 2 KM)))))
 {be_eAbs : Nat → Nat → Nat → Nat}
 (be_eAbs_def : ∀ (N lam KM : Nat), be_eAbs N lam KM = Nat.add (Nat.succ (Nat.shiftRight (Nat.mul (Nat.add lam 513) (be_eaF N KM)) 40)) 68719476736)
 {be_er40 : Nat → Nat → Nat → Nat → Nat}
 (be_er40_def : ∀ (N lam J KM : Nat), be_er40 N lam J KM = Nat.succ (Nat.shiftRight (Nat.mul (Nat.add (Nat.succ (Nat.shiftRight (Nat.mul (Nat.add lam 513) (be_egF N)) 40)) (Nat.mul (Nat.mul 2 (be_sqUp N)) (Nat.add 577 (Nat.div 4200000000000 (Nat.mul (Nat.mul N N) (Nat.mul N N)))))) (be_rho 57 J KM)) 40))
 {be_m40 : Nat → Nat}
 {be_segLo : Nat → Nat → Nat}
 (be_segLo_def : ∀ (PT m : Nat), be_segLo PT m = be_nmin (be_psiL PT (Nat.sub m 1)) (be_nmin (be_psiL PT m) (be_psiL PT (Nat.succ m))))
 {be_segHi : Nat → Nat → Nat}
 (be_segHi_def : ∀ (PT m : Nat), be_segHi PT m = be_nmax (be_psiH PT (Nat.sub m 1)) (be_nmax (be_psiH PT m) (be_psiH PT (Nat.succ m))))
 {be_segTab : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat}
 {be_segChk2 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (be_segChk2_def : ∀ (N sh j0 m s0 s1 lo cl ch M ms mo er rh hiT : Nat), be_segChk2 N sh j0 m s0 s1 lo cl ch M ms mo er rh hiT = and (Nat.ble s0 s1) (and (or (Nat.beq m 0) (Nat.ble (Nat.mul 314159265358979323847 (Nat.mul (Nat.sub (Nat.add (Nat.mul 64 N) m) 1) (Nat.sub (Nat.add (Nat.mul 64 N) m) 1))) (Nat.mul (Nat.add (Nat.mul (Nat.add j0 s0) 112) sh) 800000000000000000000))) (and (or (Nat.beq m 63) (Nat.ble (Nat.mul (Nat.add (Nat.mul (Nat.add j0 s1) 112) sh) 800000000000000000000) (Nat.mul 314159265358979323846 (Nat.mul (Nat.succ (Nat.add (Nat.mul 64 N) m)) (Nat.succ (Nat.add (Nat.mul 64 N) m)))))) (and (Bool.rec (motive := fun _ => Bool) (Nat.ble (Nat.shiftLeft 625 184) (Nat.mul (Nat.mul (Nat.mul M M) (Nat.mul M M)) (Nat.mul (Nat.add (Nat.mul (Nat.add j0 s0) 112) sh) (Nat.mul (Nat.add (Nat.mul (Nat.add j0 s0) 112) sh) (Nat.add (Nat.mul (Nat.add j0 s0) 112) sh))))) (Nat.ble (Nat.mul (Nat.shiftLeft 625 160) 1000000000000000000000000000000000000000000000000000000000000) (Nat.mul (Nat.mul (Nat.mul M M) (Nat.mul M M)) (Nat.mul (Nat.mul 628318530717958647692 (Nat.mul N N)) (Nat.mul (Nat.mul 628318530717958647692 (Nat.mul N N)) (Nat.mul 628318530717958647692 (Nat.mul N N)))))) (Nat.beq m 0)) (and (Nat.ble (Nat.mul (Nat.mul cl cl) (Nat.succ (Nat.add (Nat.mul 64 N) m))) 77371252455336267181195264) (and (Nat.ble 77371252455336267181195264 (Nat.mul (Nat.mul ch ch) (Nat.add (Nat.mul 64 N) (Nat.sub m 1)))) (and (Nat.ble 1 lo) (and (Nat.ble (Nat.add (Nat.add (Nat.shiftLeft ms 9) M) (Nat.mul 2 er)) (Nat.shiftRight (Nat.mul cl lo) 40)) (and (Nat.ble (Nat.succ (Nat.mul (Nat.add (Nat.add M (Nat.succ hiT)) (Nat.mul 2 er)) rh)) (Nat.shiftLeft mo 49)) (and (Nat.ble ms 536870912) (Nat.ble mo 536870912)))))))))))
 {be_segChk1 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool}
 (be_segChk1_def : ∀ (N sh j0 seg PT DT er rh m : Nat) (odd : Bool), be_segChk1 N sh j0 seg PT DT er rh m odd = be_segChk2 N sh j0 m (bb_sf seg m 0) (bb_sf seg (Nat.succ m) 0) (be_segLo PT m) (be_fld DT (Nat.succ m)) (Nat.succ (be_fld DT (Nat.sub m 1))) (be_m40 (Nat.succ (be_fld DT (Nat.sub m 1)))) (Bool.rec (motive := fun _ => Nat) (bb_sf seg m 2) (bb_sf seg m 1) odd) (Bool.rec (motive := fun _ => Nat) (bb_sf seg m 1) (bb_sf seg m 2) odd) er rh (Nat.shiftRight (Nat.mul (Nat.succ (be_fld DT (Nat.sub m 1))) (be_segHi PT m)) 40))
 {be_segChk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (be_segChk_def : ∀ (N sh j0 J seg PT DT er rh : Nat), be_segChk N sh j0 J seg PT DT er rh = and (Nat.beq (bb_sf seg 0 0) 0) (and (Nat.beq (bb_sf seg 64 0) J) (Nat.rec (motive := fun _ => Bool) true (fun m ih => and ih (be_segChk1 N sh j0 seg PT DT er rh m (Nat.beq (Nat.mod N 2) 1))) 64)))
 {be_fitOK : Nat → Nat → Nat → Bool}
 (be_fitOK_def : ∀ (off seg posB : Nat), be_fitOK off seg posB = and (Nat.ble (Nat.add off 1180591620717411303424) 39614081257132168796771975168) (Nat.ble (Nat.succ (Nat.div posB 96)) (bb_sf seg 64 0)))
 {be_hook : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Bool}
 (be_hook_def : ∀ (N sh j0 KM eA er G : Nat), be_hook N sh j0 KM eA er G = bh_sgl nx_fin (bb_lane 96 G) (fun j q : Nat => Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add j0 j) 64) q) 7) (Nat.mul 4 sh)) 64 N 1024 eA (Nat.mul 256 er) (Nat.add 6721 (Nat.div (Nat.shiftLeft 12 46) (Nat.shiftLeft 1 (Nat.mul 2 KM)))) 4722366482869645213696 19807040628566084398385987584 19807040628566084398385987584 72057594037927936)
 {be_etC : Nat}
 (be_etC_def : be_etC = bf_expTab 160 46 46 51)
 {be_tq : Nat → Nat → Nat}
 (be_tq_def : ∀ (inv2pi part : Nat), be_tq inv2pi part = bf_wtab 96 11 6 46 48 40 30 be_etC (bf_g0Of inv2pi 23 10 48) (bf_awOf 23 10 46 30 6) (bf_btOf 23 10 6) 51 part)
 {be_backE : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Nat → Nat → Nat → Bool}
 (be_backE_def : ∀ (ds lam ST N sh j0 J KM plist np posA posB n : Nat) (sA : Bool) (X Y G : Nat), be_backE ds lam ST N sh j0 J KM plist np posA posB n sA X Y G = bb_backOK 96 32 40 40 57 64 ST 6 J X Y G (be_ctabOf ds) (be_segTab N sh j0 J be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM)) (Nat.add 9903520314283042199192993792 (be_eAbs N lam KM)) plist np posA posB n (Nat.beq (Nat.mod N 2) 1) (Nat.beq (Nat.mod N 2) 0) sA (be_hook N sh j0 KM (be_eAbs N lam KM) (be_er40 N lam J KM) G))
 {be_frontE : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool}
 (be_frontE_def : ∀ (tab ds inv2pi ln2 ln2pi N J KM mc : Nat) (k : Nat → Nat → Nat → Bool), be_frontE tab ds inv2pi ln2 ln2pi N J KM mc k = Prod.rec (motive := fun _ => Bool) (fun xy GR => Prod.rec (motive := fun _ => Bool) (fun X0 Y0 => bf_front 96 40 40 50 40 31 50 40 42 32 0 78 18 30 52 46 48 40 30 26 6 11 6 ds be_etC (be_tq inv2pi 0) (be_tq inv2pi 1) (be_tq inv2pi 2) (be_tq inv2pi 3) X0 Y0 GR N J KM (bf_c1Of inv2pi 112 8 1180591620717411303424) (bf_c2Of inv2pi mc 112 8) (bf_c3Of inv2pi mc 112 8) (bf_c4Of inv2pi mc 112 8) (be_rlOf (bf_c4Of inv2pi mc 112 8) J) (be_plOf J) (bf_c2piOf inv2pi 52 30) (bf_cgOf inv2pi 23 10 46 30 KM) 12 36 k) xy) (sc_cseeds tab ds inv2pi ln2 ln2pi mc 112 8 N 40 (be_kkOf mc) 14 1180591620717411303424))
 {be_blockK : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool}
 (be_blockK_def : ∀ (tab ds inv2pi ln2 ln2pi lam ST N sh j0 J KM mc plist np posA posB n : Nat) (sA : Bool), be_blockK tab ds inv2pi ln2 ln2pi lam ST N sh j0 J KM mc plist np posA posB n sA = and (and (Nat.ble sh 6) (and (and (be_shapeOK N J KM) (be_sqOK N)) (be_rangeOK N sh j0 posA posB n))) (and (sc_seedOK tab ln2 ln2pi mc 112 8 N 40 (be_kkOf mc) 14 1180591620717411303424) (and be_psiOK (and (be_dOK N (be_dTab N)) (and (be_segChk N sh j0 J (be_segTab N sh j0 J be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM)) be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM)) (and (be_fitOK (Nat.add 9903520314283042199192993792 (be_eAbs N lam KM)) (be_segTab N sh j0 J be_psiTab (be_dTab N) (be_er40 N lam J KM) (be_rho 1 J KM)) posB) (be_frontE tab ds inv2pi ln2 ln2pi N J KM mc (be_backE ds lam ST N sh j0 J KM plist np posA posB n sA))))))))
 {be_blockJ : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool}
 (be_blockJ_def : ∀ (tab ds inv2pi ln2 ln2pi lam ST N sh j0 J plist np posA posB n : Nat) (sA : Bool), be_blockJ tab ds inv2pi ln2 ln2pi lam ST N sh j0 J plist np posA posB n sA = be_blockK tab ds inv2pi ln2 ln2pi lam ST N sh j0 J (be_kmOf J) (Nat.add (Nat.mul (Nat.add j0 (Nat.div J 2)) 112) sh) plist np posA posB n sA)
 {be_blockOK : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
 (be_blockOK_def : ∀ (tab ds inv2pi ln2 ln2pi lam ST N sh plist np posA posB n s : Nat), be_blockOK tab ds inv2pi ln2 ln2pi lam ST N sh plist np posA posB n s = be_blockJ tab ds inv2pi ln2 ln2pi lam ST N sh (be_j0Of N sh) (be_jOf N sh) plist np posA posB n (Nat.beq (Nat.mod s 2) 0))
  {tab ds inv2pi ln2 ln2pi lam ST N sh plist np posA posB n s NT : ℕ} {sl : ℕ → ℕ → ℕ}
  (hok : be_blockOK tab ds inv2pi ln2 ln2pi lam ST N sh plist np posA posB n s = true)
  (hNT : N ≤ NT)
  (hlamOK : be_lamOK lam = true) (hlam0 : 2 ^(40:ℕ) ≤ lam) (hlam : lam ≤ 2 ^(42:ℕ)) (hST : 0 < ST)
  (hct : ∀ r' ≤ 64, |(bb_ctv (be_ctabOf ds) r' : ℝ)-2 ^(40:ℕ)*Real.cos (Real.pi*r'/(2*(64 : ℕ)))| ≤ 1)
  (fcos_ok : ∀ u : ℕ, u < 79228162514264337593543950336 →
   |(nx_fcos u : ℝ)-281474976710656 *
    (1+Real.cos (2*Real.pi*(u/79228162514264337593543950336)))| ≤ 14500)
  (hfit : ∀ k < 33, be_psiE k (nx_fcos (be_psiUn k)) (nx_fcos (be_psiUd k)) < 2^(128 : ℕ))
  (hcosq : ∀ τ : ℚ, 0 < τ → Real.cos (2*Real.pi*(√((τ : ℝ)/(2*Real.pi)) - ⌊√((τ : ℝ)/(2*Real.pi))⌋₊)) ≠ 0)
  (fin_ok : ∀ {T D N L H B : ℕ} {sg : Bool} {sum : ℝ}, 0 < T → 0 < D →
   nx_fin T D N L H B sg = true → (L : ℝ)-B ≤ 281474976710656*sum →
   281474976710656*sum ≤ (H : ℝ)-B →
   ⌊√((T : ℝ)/D/(2*Real.pi))⌋₊ = N ∧
   5*((T : ℝ)/D)^(-(3/4 : ℝ)) < (if sg then 1 else -1) *
    (2*sum+(-1)^(N+1)*((T : ℝ)/D/(2*Real.pi))^(-(1/4 : ℝ)) *
      (Real.cos (2*Real.pi*((√((T : ℝ)/D/(2*Real.pi))-N) ^(2:ℕ)
         - (√((T : ℝ)/D/(2*Real.pi))-N)-1/16))
        / Real.cos (2*Real.pi*(√((T : ℝ)/D/(2*Real.pi))-N)))))
  (hI : |(inv2pi : ℝ)/2 ^(128:ℕ)-1/(2*Real.pi)| ≤ 1/2 ^(70:ℕ))
  (hds : ∀ b, 1 ≤ b → b ≤ 72 →
   |((ds/2^(192*b)%2 ^(96:ℕ) : ℕ) : ℝ)-2 ^(80:ℕ)*(1-Real.cos (2*Real.pi/2^b))| ≤ 1 ∧
   |((ds/2^(192*b+96)%2 ^(96:ℕ) : ℕ) : ℝ)-2 ^(80:ℕ)*Real.sin (2*Real.pi/2^b)| ≤ 1)
  (hg0 : |(bf_g0Of inv2pi 23 10 48 : ℝ)-2 ^(48:ℕ) / √(2*Real.pi*(23/10))| ≤ 2)
  (hc4r : ∀ (mc : ℕ) (tc H : ℝ), 1 ≤ mc → tc = (mc : ℝ)/2 ^(8:ℕ) → H = ((112 : ℕ) : ℝ)/2 ^(8:ℕ) →
   |(bf_c4Of inv2pi mc 112 8 : ℝ)/2 ^(128:ℕ)-(1/tc ^(3:ℕ)+1/(2*tc ^(5:ℕ)))*H ^(4:ℕ)/24/(2*Real.pi)| ≤ (1/tc ^(3:ℕ)+1/(2*tc ^(5:ℕ)))*H ^(4:ℕ)/24/2 ^(70:ℕ)+3/2 ^(128:ℕ))
  (hseeds : ∀ mc N X0 Y0 GR : ℕ, N ≤ NT →
   sc_seedOK tab ln2 ln2pi mc 112 8 N 40 (be_kkOf mc) 14 1180591620717411303424 = true →
   sc_cseeds tab ds inv2pi ln2 ln2pi mc 112 8 N 40 (be_kkOf mc) 14 1180591620717411303424 = ((X0, Y0), GR) →
   (X0 = ∑ j ∈ Finset.range N, sl X0 j*2^(192*j) ∧
    Y0 = ∑ j ∈ Finset.range N, sl Y0 j*2^(192*j) ∧
    GR = ∑ j ∈ Finset.range N, sl GR j*2^(192*j)) ∧
   ∀ n : ℕ, 1 ≤ n → n ≤ N →
    |(sl X0 (n-1) : ℝ)-2 ^(40+1:ℕ)-2 ^(40:ℕ) *
        (Real.cos ((mc : ℝ)/2 ^(8:ℕ)/2*Real.log ((mc : ℝ)/2 ^(8:ℕ)/(2*Real.pi))-(mc : ℝ)/2 ^(8:ℕ)/2
         - Real.pi/8+1/(48*((mc : ℝ)/2 ^(8:ℕ)))-(mc : ℝ)/2 ^(8:ℕ)*Real.log (n : ℝ)) / √(n : ℝ))| ≤ 5 ∧
    |(sl Y0 (n-1) : ℝ)-2 ^(40+1:ℕ)-2 ^(40:ℕ) *
        (Real.sin ((mc : ℝ)/2 ^(8:ℕ)/2*Real.log ((mc : ℝ)/2 ^(8:ℕ)/(2*Real.pi))-(mc : ℝ)/2 ^(8:ℕ)/2
         - Real.pi/8+1/(48*((mc : ℝ)/2 ^(8:ℕ)))-(mc : ℝ)/2 ^(8:ℕ)*Real.log (n : ℝ)) / √(n : ℝ))| ≤ 5 ∧
    sl GR (n-1) < 2 ^(72:ℕ) ∧
    ∃ k : ℤ, |(sl GR (n-1) : ℝ)/2 ^(72:ℕ)+k -
        ((112 : ℕ) : ℝ)/2 ^(8:ℕ)*(Real.log ((mc : ℝ)/2 ^(8:ℕ)/(2*Real.pi))/2-1/(48*((mc : ℝ)/2 ^(8:ℕ)) ^(2:ℕ))
         + ((1180591620717411303424 : ℕ) : ℝ)/2 ^(80:ℕ)-Real.log (n : ℝ))/(2*Real.pi)|
      ≤ 1/2 ^(64:ℕ))
  (hFS : ∀ (th th1 : ℝ → ℝ) (ds et g0 X0 Y0 GR N J KM RL PL mc hn logh fsh inv2pi MB : ℕ) (T x0 y0 gr : ℕ → ℕ) (k : Nat → Nat → Nat → Bool) (tc H As Ea Eg : ℝ) (t gam : ℕ → ℝ),
   (∀ u : ℝ, th u = u/2*Real.log (u/(2*Real.pi))-u/2-Real.pi/8+1/(48*u)) →
   (∀ u : ℝ, th1 u = Real.log (u/(2*Real.pi))/2-1/(48*u ^(2:ℕ))) →
   (tc = (mc : ℝ)/2^logh) →
   (H = (hn : ℝ)/2^logh) →
   (logh ≤ 8) →
   (1 ≤ hn) →
   (1 ≤ N) →
   (N ≤ 4096) →
   (2 ∣ J) →
   (8 ≤ J) →
   (2*J ≤ 2^KM) →
   (7 ≤ KM) →
   (KM ≤ 18) →
   ((J : ℝ)/2*H < tc) →
   (fsh ≤ 2 ^(80:ℕ)) →
   (1/2 ^(40:ℕ) ≤ H*(th1 tc+(fsh : ℝ)/2 ^(80:ℕ)-Real.log N)) →
   (H*(th1 tc+(fsh : ℝ)/2 ^(80:ℕ)) ≤ 3*Real.pi/2) →
   (2^KM*(H*(th1 tc+(fsh : ℝ)/2 ^(80:ℕ))/(2*Real.pi))+23 ≤ MB) →
   (PL ≤ 78) →
   ((J+1)*2^PL ≤ 2 ^(96:ℕ)) →
   (J ^(4:ℕ) ≤ 2^PL) →
   (78 ≤ PL+RL) →
   (RL ≤ 40) →
   (bf_c4Of inv2pi mc hn logh*2^RL*(J/2) ^(4:ℕ) < 2 ^(127:ℕ)) →
   (∀ j, t j = tc+((j : ℝ)-(J : ℝ)/2)*H) →
   (∀ j, gam j = Real.exp (-(23/10*(2*Real.pi*((j : ℝ)-(J : ℝ)/2)/2^KM) ^(2:ℕ)/2))) →
   (|(inv2pi : ℝ)/2 ^(128:ℕ)-1/(2*Real.pi)| ≤ 1/2 ^(70:ℕ)) →
   (∀ b, 1 ≤ b → b ≤ 72 → |((ds/2^(192*b)%2 ^(96:ℕ) : ℕ) : ℝ)-2 ^(80:ℕ)*(1-Real.cos (2*Real.pi/2^b))| ≤ 1 ∧ |((ds/2^(192*b+96)%2 ^(96:ℕ) : ℕ) : ℝ)-2 ^(80:ℕ)*Real.sin (2*Real.pi/2^b)| ≤ 1) →
   (et = bf_expTab 160 46 46 51) →
   (|(g0 : ℝ)-2 ^(48:ℕ) / √(2*Real.pi*(23/10))| ≤ 2) →
   (∀ part < 4, T part = bf_wtab 96 11 6 46 48 40 30 et g0 (bf_awOf 23 10 46 30 6) (bf_btOf 23 10 6) 51 part) →
   (X0 = pack 192 N x0) →
   (Y0 = pack 192 N y0) →
   (GR = pack 192 N gr) →
   (∀ i < N, |(x0 i : ℝ)-2 ^(41:ℕ)-2 ^(40:ℕ)*(Real.cos (th tc-tc*Real.log ((i+1 : ℕ) : ℝ)) / √((i+1 : ℕ) : ℝ))| ≤ 5 ∧ |(y0 i : ℝ)-2 ^(41:ℕ)-2 ^(40:ℕ)*(Real.sin (th tc-tc*Real.log ((i+1 : ℕ) : ℝ)) / √((i+1 : ℕ) : ℝ))| ≤ 5 ∧ gr i < 2 ^(72:ℕ) ∧ ∃ z : ℤ, |(gr i : ℝ)/2 ^(72:ℕ)+z-H*(th1 tc+(fsh : ℝ)/2 ^(80:ℕ)-Real.log ((i+1 : ℕ) : ℝ))/(2*Real.pi)| ≤ 1/2 ^(64:ℕ)) →
   (As = ∑ n ∈ Icc 1 N, 1 / √(n : ℝ)) →
   ((1+1/1000)*(As*(22*(29/2 ^(40:ℕ)+3/(23/10) ^(2:ℕ)/(384*2 ^(24:ℕ)) / √(2*Real.pi*(23/10))))+N*(15/2/2 ^(40:ℕ))*(1+1/1000)+As*(3*Real.exp (-(23/10*(2*Real.pi-Real.pi*J/2^KM) ^(2:ℕ)/2))+4*Real.exp (-(11 ^(2:ℕ)/(2*(23/10)))) / √(2*Real.pi*(23/10)))+(MB*(√2/2 ^(40:ℕ)+3/2*(KM+1)/2 ^(50:ℕ))+As*(2*KM/2 ^(40:ℕ)))+As*(√2/2 ^(31:ℕ)+KM*(3/2/2 ^(50:ℕ)+2/2 ^(40:ℕ)))+(30/2 ^(42:ℕ) + √2/2 ^(32:ℕ))) ≤ Ea) →
   ((1+1/1000)*As*(2*Real.pi*(1/2 ^(31:ℕ)+(∑ i ∈ range 4, (Nat.choose J i : ℝ))/2 ^(78:ℕ)+(∑ i ∈ range 5, (Nat.choose J i : ℝ))/2^(PL+RL)+2/2 ^(78:ℕ)+(((J : ℝ)/2*H) ^(2:ℕ)/tc+(J : ℝ)/2*H)/2 ^(69:ℕ)+(J : ℝ) ^(4:ℕ)/2 ^(127:ℕ)+J/2 ^(77:ℕ))+((2*Real.pi/2 ^(18:ℕ)) ^(2:ℕ)/2+37/2 ^(40:ℕ))+((J : ℝ)/2*H) ^(5:ℕ)*(1/(40*(tc-(J : ℝ)/2*H) ^(4:ℕ))+1/(48*(tc-(J : ℝ)/2*H) ^(6:ℕ)))+2*Real.pi*((J : ℝ)/2)*(1/2^(KM+32)+1/2 ^(64:ℕ))) ≤ Eg) →
   (bf_front 96 40 40 50 40 31 50 40 42 32 0 78 18 30 52 46 48 40 30 26 6 11 6 ds et (T 0) (T 1) (T 2) (T 3) X0 Y0 GR N J KM (bf_c1Of inv2pi hn logh fsh) (bf_c2Of inv2pi mc hn logh) (bf_c3Of inv2pi mc hn logh) (bf_c4Of inv2pi mc hn logh) RL PL (bf_c2piOf inv2pi 52 30) (bf_cgOf inv2pi 23 10 46 30 KM) 12 36 k = true) →
   ∃ x y g : ℕ → ℕ, k (pack 96 J x) (pack 96 J y) (pack 96 J g) = true ∧ ∀ j < J, x j ≤ 2 ^(41:ℕ) ∧ y j ≤ 2 ^(41:ℕ) ∧ g j ≤ 2 ^(40:ℕ) ∧ ‖(((x j : ℝ)-2 ^(40:ℕ) : ℝ) : ℂ)+(((y j : ℝ)-2 ^(40:ℕ) : ℝ) : ℂ)*Complex.I-2 ^(32:ℕ)*((gam j : ℂ)*Complex.exp (((th (t j) : ℝ) : ℂ)*Complex.I) * ∑ n ∈ Icc 1 N, ((1 / √(n : ℝ) : ℝ) : ℂ)*Complex.exp (((-(t j*Real.log n) : ℝ) : ℂ)*Complex.I))‖ ≤ 2 ^(32:ℕ)*(Ea+Eg*gam j) ∧ |(g j : ℝ)-2 ^(40:ℕ)*gam j| ≤ 65*gam j+3) :
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧
   τ 0 = ((112*be_j0Of N sh+sh : ℕ) : ℚ)/256+7/1024*((posA/96*64+posA%96 : ℕ) : ℚ) ∧
   τ n ≤ ((112*be_j0Of N sh+sh : ℕ) : ℚ)/256+7/1024*((posB/96*64+posB%96 : ℕ) : ℚ) ∧
   ∀ i : ℕ, i ≤ n →
    (let t : ℝ := (τ i : ℝ)
     let a : ℝ := √(t/(2*Real.pi))
     let p : ℝ := a - ⌊a⌋₊
     5*t^(-(3/4 : ℝ)) < (-1 : ℝ)^(s+i) *
      (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
         Real.cos (t/2*Real.log (t/(2*Real.pi))-t/2-Real.pi/8+1/(48*t)-t*Real.log n) / √n
       + (-1)^(⌊a⌋₊ + 1)*(t/(2*Real.pi))^(-(1/4 : ℝ)) *
         (Real.cos (2*Real.pi*(p ^(2:ℕ)-p-1/16))/Real.cos (2*Real.pi*p)))) := by
 obtain ⟨hK, hsA, hmcE⟩ := EntryCov.blockOK_blockK be_blockJ_def be_blockOK_def (tab := tab) (ds := ds) (inv2pi := inv2pi) (ln2 := ln2)
  (ln2pi := ln2pi) (lam := lam) (ST := ST) (N := N) (sh := sh) (plist := plist) (np := np) (posA := posA)
  (posB := posB) (n := n) (s := s)
 rw [hK] at hok
 generalize Nat.add (Nat.mul (Nat.add (be_j0Of N sh) (Nat.div (be_jOf N sh) 2)) 112) sh = mc at hok hmcE
 generalize hJD : be_jOf N sh = J at hok hmcE
 generalize be_kmOf J = KM at hok
 obtain ⟨hsh, hshape, hsq, -, hseed, -, -, -, -, hfrontE⟩ := EntryCov.blockK_parts be_blockK_def hok
 obtain ⟨hJ2, hJ8, -, hJ17, hJM, hKM4, hKM7, hKM18, hN40, hN1545⟩ := EntryCov.shape_sound be_shapeOK_def hshape
 obtain ⟨th, th_def⟩ : ∃ th : ℝ → ℝ, ∀ u : ℝ, th u = u/2*Real.log (u/(2*Real.pi))-u/2
   - Real.pi/8+1/(48*u) := ⟨_, fun _ => rfl⟩
 obtain ⟨th1, th1_def⟩ : ∃ th1 : ℝ → ℝ, ∀ u : ℝ, th1 u = Real.log (u/(2*Real.pi))/2-1/(48*u^2) :=
  ⟨_, fun _ => rfl⟩
 obtain ⟨g, g_def⟩ : ∃ g : ℝ → ℝ, ∀ x : ℝ, g x
   = Real.exp (-(23/10*(2*Real.pi/2^KM)^2*(x-(J : ℝ)/2)^2/2)) := ⟨_, fun _ => rfl⟩
 have hH : (7/16 : ℝ) = ((112 : ℕ) : ℝ)/2^8 := by norm_num
 have hJ : J = be_jOf N sh := hJD.symm
 obtain ⟨-, h1200, -, g4, g5, -, g7⟩ := EntryCov.geometry be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def hN40 hN1545 hsh
 rw [hJD] at h1200 g7
 have hT0tc : (mc : ℝ)/2^8-(J : ℝ)/2*(7/16) = ((112*be_j0Of N sh+sh : ℕ) : ℝ)/256 := by
  rw [hmcE]; push_cast [Nat.cast_div_charZero hJ2]; ring
 obtain ⟨hD, hlo, hhi⟩ := EntryCov.geometry_front be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def (H := 7/16) th1_def hN40 hN1545 hsh hJ hmcE rfl rfl rfl
  rfl hH
 obtain ⟨hPL, hPL77, hPLJ⟩ := EntryCov.plOf_sound be_nmin_def be_plOf_def hJ8 hJ17
 have hc4up := sub_le_iff_le_add'.mp (abs_le.mp (hc4r mc _ _ (by omega) rfl hH)).2
 rw [← add_assoc] at hc4up
 obtain ⟨hRL40, hRLmin, hc4lt, hRLalt⟩ := EntryCov.rlOf_sound be_nmin_def be_rlOf_def (k := 114) (by norm_num)
  (EntryCov.c4_size hN40 hN1545 rfl (EntryCov.tc_ge be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def hN40 hN1545 hsh hJ hmcE rfl) g7 hc4up)
 obtain ⟨hMB, hEa, hEg⟩ := EntryCov.allowance_front be_eaF_def be_egF_def th1_def hN40 hN1545 h1200 hJ17 hJM hKM4 hKM18 rfl rfl
  (hT0tc ▸ g4) (hT0tc ▸ g5) g7 hPL77 hRLalt hc4up rfl rfl (EntryCov.As_le_sqUp be_sqOK_def hsq) rfl rfl
 obtain ⟨hrows, hspec⟩ := hseeds mc N _ _ _ hNT hseed rfl
 obtain ⟨hX0, hY0, hGR, hsd⟩ := FrontAsm.seeds_meet pack_def th_def th1_def (H := 7/16) hrows
  (by rw [hH]; exact hspec)
 obtain ⟨x, y, gl, hk, hlanes⟩ := hFS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  (fun j => ((112*be_j0Of N sh+sh : ℕ) : ℝ)/256+(j : ℝ)*(7/16)) (fun j => g j)
  th_def th1_def rfl hH (by norm_num) (by norm_num) (by omega) (by omega) hJ2 hJ8 hJM hKM7 hKM18 hD
  (by norm_num) hlo hhi hMB hPL hPLJ
  (le_trans (Nat.pow_le_pow_left hJ17 4) (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hPL77)))
  (by omega) hRL40 hc4lt (fun j => by rw [← hT0tc]; ring) (fun j => by rw [g_def]; congr 1; ring) hI hds
  be_etC_def hg0 (fun part _ => be_tq_def inv2pi part) hX0 hY0 hGR hsd rfl hEa hEg (EntryCov.frontE_front be_frontE_def hfrontE)
 exact Compose.block_back pack_def lane_def ones_def bits_def lastIs_zero lastIs_succ altCount_def conv_def lagW_def bb_onesN_def bb_lsum_def bb_lane_def bb_cutN_def bb_force_def bb_rd0_def bb_adk_def bb_prd_def bb_mag1_def bb_magsLoop_def bb_mags_def bb_per4_def bb_cls4_def bb_mCp_def bb_mCn_def bb_mSp_def bb_mSn_def bb_ctv_def bb_tapB_def bb_tapR_def bb_tapI_def bb_refRe_def bb_bitP_def bb_bitQ_def bb_sf_def bb_glow_def bb_had_def bb_thrV_def bb_pj_def bb_pq_def bb_ps_def bb_pk_def bb_win_def bb_dotL_def bb_spCmp_def bb_spVal_def bb_sp1_def bb_sps_def bb_pcL_def bb_altB_def bb_fin_def bb_bulkD_def bb_offs_def bb_bulk0_def bb_stage_def bb_backOK_def bh_gLo_def bh_gHi_def bh_sgChk_def bh_sgl_def be_nmin_def be_nmax_def be_fld_def be_fIdx_def be_fA_def be_fB_def be_j0Of_def be_jOf_def be_posOf_def be_shapeOK_def be_rangeOK_def be_isqFrom_def be_isq_def be_psiUn_def be_psiUd_def be_psiE_def be_psiChk_def be_psiTab_def be_psiOK_def be_psiIx_def be_psiL_def be_psiH_def be_lamOK_def be_sqUp_def be_sqOK_def be_eaF_def be_rho_def be_eAbs_def be_er40_def be_segLo_def be_segHi_def be_segChk2_def be_segChk1_def be_segChk_def be_fitOK_def be_hook_def be_backE_def be_blockK_def hok hk hJ hsA rfl rfl rfl g_def th_def rfl rfl hlanes hlamOK hlam0 hlam hST hct
  fcos_ok hfit hcosq fin_ok
end Compose
end Lane

-- Back end: validity of the cosine table.
namespace BackVal
theorem cos_encl {RS Q : ℕ} {L U : ℕ → ℕ} (hRS : 0 < RS) (hpow : RS ∣ 2^RS)
  (h0 : L 0 ≤ Q ∧ Q ≤ U 0) (hR : L RS = 0)
  (hstep : ∀ r : ℕ, r < RS →
   (2*r ≤ RS →
    2*L r^(2 : ℕ) ≤ Q*(Q+L (2*r)) ∧ Q*(Q+U (2*r)) ≤ 2*U r^(2 : ℕ)) ∧
   (RS < 2*r →
    2*L r^(2 : ℕ)+Q*U (2*(RS-r)) ≤ Q*Q ∧
    Q*Q ≤ 2*U r^(2 : ℕ)+Q*L (2*(RS-r)))) :
  ∀ r, r ≤ RS →
   (L r : ℝ) ≤ Q*Real.cos (Real.pi*r/(2*RS)) ∧
   (Q : ℝ)*Real.cos (Real.pi*r/(2*RS)) ≤ U r := by
 have hRS' : (0 : ℝ) < RS := Nat.cast_pos.mpr hRS
 have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
 have a0 : (L 0 : ℝ) ≤ Q*Real.cos (Real.pi*(0 : ℕ)/(2*RS)) ∧
   (Q : ℝ)*Real.cos (Real.pi*(0 : ℕ)/(2*RS)) ≤ U 0 := by
  have e : Real.pi*((0 : ℕ) : ℝ)/(2*RS) = 0 := by simp
  rw [e, Real.cos_zero, mul_one]
  exact ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
 have aR : (L RS : ℝ) ≤ Q*Real.cos (Real.pi*RS/(2*RS)) ∧
   (Q : ℝ)*Real.cos (Real.pi*RS/(2*RS)) ≤ U RS := by
  have e : Real.pi*(RS : ℝ)/(2*RS) = Real.pi/2 := by field_simp
  rw [e, Real.cos_pi_div_two, mul_zero, hR]
  exact ⟨by simp, Nat.cast_nonneg _⟩
 have key : ∀ j r : ℕ, r ≤ RS → RS ∣ r*2^j →
   (L r : ℝ) ≤ Q*Real.cos (Real.pi*r/(2*RS)) ∧
   (Q : ℝ)*Real.cos (Real.pi*r/(2*RS)) ≤ U r := by
  intro j
  induction j with
  | zero =>
   intro r hr hd
   rw [pow_zero, mul_one] at hd
   rcases Nat.eq_zero_or_pos r with rfl | hpos
   ·
    exact a0
   ·
    rw [Nat.le_antisymm hr (Nat.le_of_dvd hpos hd)]; exact aR
  | succ j ih =>
   intro r hr hd
   rcases Nat.eq_zero_or_pos r with rfl | hpos
   ·
    exact a0
   rcases Nat.eq_or_lt_of_le hr with rfl | hlt
   ·
    exact aR
   obtain ⟨sA, sB⟩ := hstep r hlt
   have hr' : (r : ℝ) ≤ RS := by exact_mod_cast hr
   have hc := Real.cos_sq (Real.pi*r/(2*RS))
   have hpos' : 0 ≤ Real.cos (Real.pi*r/(2*RS)) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    ·
     have h0' : 0 ≤ Real.pi*r/(2*RS) := by positivity
     linarith only [h0', Real.pi_pos]
    ·
     rw [div_le_div_iff₀ (by positivity) (by norm_num)]
     linarith only [mul_le_mul_of_nonneg_left hr' Real.pi_pos.le]
   rcases Nat.lt_or_ge RS (2*r) with h2 | h2
   ·
    obtain ⟨s1, s2⟩ := sB h2
    have hd' : RS ∣ 2*(RS-r)*2^j := by
     have e : 2*(RS-r)*2^j = RS*2^(j+1)-r*2^(j+1) := by
      rw [← Nat.sub_mul, pow_succ]; ring
     rw [e]
     exact Nat.dvd_sub (Dvd.intro _ rfl) hd
    obtain ⟨h1, h2'⟩ := ih (2*(RS-r)) (by omega) hd'
    have e : 2*(Real.pi*r/(2*RS))
      = Real.pi-Real.pi*((2*(RS-r) : ℕ) : ℝ)/(2*RS) := by
     rw [Nat.cast_mul, Nat.cast_sub hr]; push_cast; field_simp; ring
    rw [e, Real.cos_pi_sub] at hc
    have s1' : (2 : ℝ)*(L r : ℝ)^(2 : ℕ)+Q*U (2*(RS-r)) ≤ Q*Q := by
     exact_mod_cast s1
    have s2' : (Q : ℝ)*Q ≤ 2*(U r : ℝ)^(2 : ℕ)+Q*L (2*(RS-r)) := by
     exact_mod_cast s2
    generalize Real.cos (Real.pi*r/(2*RS)) = c' at hc hpos' ⊢
    generalize Real.cos (Real.pi*((2*(RS-r) : ℕ) : ℝ)/(2*RS)) = c at hc h1 h2'
    have hq : ((Q : ℝ)*c')^(2 : ℕ) = Q*(Q-Q*c)/2 := by rw [mul_pow, hc]; ring
    have m1 := mul_le_mul_of_nonneg_left h1 hQ0
    have m2 := mul_le_mul_of_nonneg_left h2' hQ0
    constructor
    ·
     exact (abs_le_of_sq_le_sq' (by linarith only [s1', hq, m2]) (mul_nonneg hQ0 hpos')).2
    ·
     exact (abs_le_of_sq_le_sq' (by linarith only [s2', hq, m1]) (Nat.cast_nonneg _)).2
   ·
    obtain ⟨s1, s2⟩ := sA h2
    have hd' : RS ∣ 2*r*2^j := by
     have e : 2*r*2^j = r*2^(j+1) := by rw [pow_succ]; ring
     rw [e]; exact hd
    obtain ⟨h1, h2'⟩ := ih (2*r) h2 hd'
    have e : 2*(Real.pi*r/(2*RS)) = Real.pi*((2*r : ℕ) : ℝ)/(2*RS) := by
     push_cast; ring
    rw [e] at hc
    have s1' : (2 : ℝ)*(L r : ℝ)^(2 : ℕ) ≤ Q*(Q+L (2*r)) := by exact_mod_cast s1
    have s2' : (Q : ℝ)*(Q+U (2*r)) ≤ 2*(U r : ℝ)^(2 : ℕ) := by exact_mod_cast s2
    generalize Real.cos (Real.pi*r/(2*RS)) = c' at hc hpos' ⊢
    generalize Real.cos (Real.pi*((2*r : ℕ) : ℝ)/(2*RS)) = c at hc h1 h2'
    have hq : ((Q : ℝ)*c')^(2 : ℕ) = Q*(Q+Q*c)/2 := by rw [mul_pow, hc]; ring
    have m1 := mul_le_mul_of_nonneg_left h1 hQ0
    have m2 := mul_le_mul_of_nonneg_left h2' hQ0
    constructor
    ·
     exact (abs_le_of_sq_le_sq' (by linarith only [s1', hq, m1]) (mul_nonneg hQ0 hpos')).2
    ·
     exact (abs_le_of_sq_le_sq' (by linarith only [s2', hq, m2]) (Nat.cast_nonneg _)).2
 intro r hr
 exact key RS r hr (Dvd.dvd.mul_left hpow r)
theorem ctab_of {bb_ctv : Nat → Nat → Nat} {ctab RS FC Q : ℕ} {L U : ℕ → ℕ} (hQ : 0 < Q)
  (hRS : 0 < RS) (hpow : RS ∣ 2^RS) (h0 : L 0 ≤ Q ∧ Q ≤ U 0) (hR : L RS = 0)
  (hstep : ∀ r : ℕ, r < RS →
   (2*r ≤ RS →
    2*L r^(2 : ℕ) ≤ Q*(Q+L (2*r)) ∧ Q*(Q+U (2*r)) ≤ 2*U r^(2 : ℕ)) ∧
   (RS < 2*r →
    2*L r^(2 : ℕ)+Q*U (2*(RS-r)) ≤ Q*Q ∧
    Q*Q ≤ 2*U r^(2 : ℕ)+Q*L (2*(RS-r))))
  (hchk : ∀ r : ℕ, r < RS+1 →
   bb_ctv ctab r*Q ≤ 2^FC*L r+Q ∧ 2^FC*U r ≤ (bb_ctv ctab r+1)*Q) :
  ∀ r' ≤ RS, |(bb_ctv ctab r' : ℝ)-2^FC*Real.cos (Real.pi*r'/(2*RS))| ≤ 1 := by
 intro r hr
 obtain ⟨l, u⟩ := cos_encl hRS hpow h0 hR hstep r hr
 obtain ⟨c1, c2⟩ := hchk r (by omega)
 have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
 have hP : (0 : ℝ) ≤ 2^FC := by positivity
 have c1' : (bb_ctv ctab r : ℝ)*Q ≤ 2^FC*L r+Q := by exact_mod_cast c1
 have c2' : (2 : ℝ)^FC*U r ≤ ((bb_ctv ctab r : ℝ)+1)*Q := by exact_mod_cast c2
 have n1 := mul_le_mul_of_nonneg_left l hP
 have n2 := mul_le_mul_of_nonneg_left u hP
 rw [abs_le]
 constructor
 ·
  refine le_of_mul_le_mul_right ?_ hQ'
  linarith only [c2', n2]
 ·
  refine le_of_mul_le_mul_right ?_ hQ'
  linarith only [c1', n1]
section
variable {bb_ctv : Nat → Nat → Nat} {ctW : ℕ → ℕ → ℕ → ℕ × ℕ} {ctOK : ℕ → ℕ → ℕ → Bool}
 (ctOK_def : ∀ ctab RS FC : ℕ, ctOK ctab RS FC =
  (decide (0 < RS) && decide (2^RS%RS = 0) &&
   decide ((ctW (2^(128 : ℕ)) RS 0).1 ≤ 2^(128 : ℕ)) &&
   decide (2^(128 : ℕ) ≤ (ctW (2^(128 : ℕ)) RS 0).2) &&
   decide ((ctW (2^(128 : ℕ)) RS RS).1 = 0) &&
   decide (∀ r : ℕ, r < RS →
    (2*r ≤ RS →
     2*(ctW (2^(128 : ℕ)) RS r).1^(2 : ℕ)
      ≤ 2^(128 : ℕ)*(2^(128 : ℕ)+(ctW (2^(128 : ℕ)) RS (2*r)).1) ∧
     2^(128 : ℕ)*(2^(128 : ℕ)+(ctW (2^(128 : ℕ)) RS (2*r)).2)
      ≤ 2*(ctW (2^(128 : ℕ)) RS r).2^(2 : ℕ)) ∧
    (RS < 2*r →
     2*(ctW (2^(128 : ℕ)) RS r).1^(2 : ℕ)
       + 2^(128 : ℕ)*(ctW (2^(128 : ℕ)) RS (2*(RS-r))).2
      ≤ 2^(128 : ℕ)*2^(128 : ℕ) ∧
     2^(128 : ℕ)*2^(128 : ℕ)
      ≤ 2*(ctW (2^(128 : ℕ)) RS r).2^(2 : ℕ)
       + 2^(128 : ℕ)*(ctW (2^(128 : ℕ)) RS (2*(RS-r))).1)) &&
   decide (∀ r : ℕ, r < RS+1 →
    bb_ctv ctab r*2^(128 : ℕ) ≤ 2^FC*(ctW (2^(128 : ℕ)) RS r).1+2^(128 : ℕ) ∧
    2^FC*(ctW (2^(128 : ℕ)) RS r).2 ≤ (bb_ctv ctab r+1)*2^(128 : ℕ))))
include ctOK_def in
theorem ctab_valid {ctab RS FC : ℕ} (h : ctOK ctab RS FC = true) :
  ∀ r' ≤ RS, |(bb_ctv ctab r' : ℝ)-2^FC*Real.cos (Real.pi*r'/(2*RS))| ≤ 1 := by
 rw [ctOK_def] at h
 simp only [Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h
 exact ctab_of (L := fun r => (ctW (2^(128 : ℕ)) RS r).1) (U := fun r => (ctW (2^(128 : ℕ)) RS r).2)
  (Nat.two_pow_pos _) a1 (Nat.dvd_of_mod_eq_zero a2) ⟨a3, a4⟩ a5 a6 a7
end
end BackVal

-- The chain of a bulk leaf: pieces from blocks, the piece at a listed point.
lemma chain_n {Q : ℚ → ℕ → Prop} {L : List (ℚ × ℕ)} {a hB b : ℚ} {s n : ℕ} (hn : 0 < n)
  (hb : hB ≤ b)
  (h : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧ τ n ≤ hB ∧
   ∀ i : ℕ, i ≤ n → Q (τ i) (s+i)) :
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧ τ n = b ∧
   ∀ i : ℕ, i < n → Q (τ i) (s+i) ∨ (τ i, (s+i)%2) ∈ L := by
 obtain ⟨τ, hm, h0, hb0, hc⟩ := h
 refine ⟨fun i => if i < n then τ i else b, ?_, ?_, ?_, ?_⟩
 ·
  intro i hi
  by_cases h1 : i+1 < n
  ·
   simp only [hi, h1, if_true]
   exact hm i hi
  ·
   have h2 : i+1 = n := by omega
   simp only [hi, h1, if_true, if_false]
   have h3 := hm i hi
   rw [h2] at h3
   exact lt_of_lt_of_le h3 (hb0.trans hb)
 ·
  simp only [hn, if_true]
  exact h0
 ·
  simp only [lt_irrefl, if_false]
 ·
  intro i hi
  simp only [hi, if_true]
  exact Or.inl (hc i hi.le)
lemma chain_n1 {Q : ℚ → ℕ → Prop} {L : List (ℚ × ℕ)} {a hB b : ℚ} {s n : ℕ}
  (hb : hB < b)
  (h : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧ τ n ≤ hB ∧
   ∀ i : ℕ, i ≤ n → Q (τ i) (s+i)) :
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n+1 → τ i < τ (i+1)) ∧ τ 0 = a ∧ τ (n+1) = b ∧
   ∀ i : ℕ, i < n+1 → Q (τ i) (s+i) ∨ (τ i, (s+i)%2) ∈ L := by
 obtain ⟨τ, hm, h0, hb0, hc⟩ := h
 refine ⟨fun i => if i ≤ n then τ i else b, ?_, ?_, ?_, ?_⟩
 ·
  intro i hi
  by_cases h1 : i+1 ≤ n
  ·
   simp only [show i ≤ n by omega, h1, if_true]
   exact hm i (by omega)
  ·
   have h2 : i = n := by omega
   simp only [show i ≤ n by omega, h1, if_true, if_false]
   rw [h2]
   exact lt_of_le_of_lt hb0 hb
 ·
  simp only [Nat.zero_le, if_true]
  exact h0
 ·
  simp only [show ¬ (n+1 ≤ n) by omega, if_false]
 ·
  intro i hi
  simp only [show i ≤ n by omega, if_true]
  exact Or.inl (hc i (by omega))
lemma listed_point {Q : ℚ → ℕ → Prop} {x b : ℚ} {s p : ℕ} (hb : x < b) (hp : s%2 = p) :
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 1 → τ i < τ (i+1)) ∧ τ 0 = x ∧ τ 1 = b ∧
   ∀ i : ℕ, i < 1 → Q (τ i) (s+i) ∨ (τ i, (s+i)%2) ∈ [(x, p)] := by
 refine ⟨fun i => if i = 0 then x else b, ?_, ?_, ?_, ?_⟩
 ·
  intro i hi
  have h0 : i = 0 := by omega
  subst h0
  simpa using hb
 ·
  simp
 ·
  simp
 ·
  intro i hi
  have h0 : i = 0 := by omega
  subst h0
  right
  simp [hp]
lemma prs_n {a hB b : ℚ} {s n : ℕ} (hn : 0 < n) (hb : hB ≤ b)
  (h : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧
   τ (n) ≤ hB ∧
   ∀ i : ℕ, i ≤ n →
     (let t : ℝ := (τ i : ℝ)
      let a : ℝ := √(t/(2*π))
      let p : ℝ := a - ⌊a⌋₊
      5*t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
       (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
          cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n
        + (-1)^(⌊a⌋₊+1)*(t/(2*π))^(-(1/4:ℝ))*(cos (2*π*(p^2-p-1/16))/cos (2*π*p))))) :
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧
   τ (n) = b ∧
   ∀ i : ℕ, i < n →
     (let t : ℝ := (τ i : ℝ)
      let a : ℝ := √(t/(2*π))
      let p : ℝ := a - ⌊a⌋₊
      5*t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
       (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
          cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n
        + (-1)^(⌊a⌋₊+1)*(t/(2*π))^(-(1/4:ℝ))*(cos (2*π*(p^2-p-1/16))/cos (2*π*p))))
     ∨ (τ i, (s+i)%2) ∈ ([] : List (ℚ × ℕ)) :=
 chain_n (Q := fun q j =>
   (let t : ℝ := (q : ℝ)
    let a : ℝ := √(t/(2*π))
    let p : ℝ := a - ⌊a⌋₊
    5*t^(-(3/4:ℝ)) < (-1:ℝ)^j *
     (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
         cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n
      + (-1)^(⌊a⌋₊+1)*(t/(2*π))^(-(1/4:ℝ))*(cos (2*π*(p^2-p-1/16))/cos (2*π*p))))) hn hb h
lemma prs_n1 {a hB b : ℚ} {s n : ℕ} (hb : hB < b)
  (h : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧
   τ (n) ≤ hB ∧
   ∀ i : ℕ, i ≤ n →
     (let t : ℝ := (τ i : ℝ)
      let a : ℝ := √(t/(2*π))
      let p : ℝ := a - ⌊a⌋₊
      5*t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
       (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
          cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n
        + (-1)^(⌊a⌋₊+1)*(t/(2*π))^(-(1/4:ℝ))*(cos (2*π*(p^2-p-1/16))/cos (2*π*p))))) :
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n+1 → τ i < τ (i+1)) ∧ τ 0 = a ∧
   τ (n+1) = b ∧
   ∀ i : ℕ, i < n+1 →
     (let t : ℝ := (τ i : ℝ)
      let a : ℝ := √(t/(2*π))
      let p : ℝ := a - ⌊a⌋₊
      5*t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
       (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
          cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n
        + (-1)^(⌊a⌋₊+1)*(t/(2*π))^(-(1/4:ℝ))*(cos (2*π*(p^2-p-1/16))/cos (2*π*p))))
     ∨ (τ i, (s+i)%2) ∈ ([] : List (ℚ × ℕ)) :=
 chain_n1 (Q := fun q j =>
   (let t : ℝ := (q : ℝ)
    let a : ℝ := √(t/(2*π))
    let p : ℝ := a - ⌊a⌋₊
    5*t^(-(3/4:ℝ)) < (-1:ℝ)^j *
     (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
         cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n
      + (-1)^(⌊a⌋₊+1)*(t/(2*π))^(-(1/4:ℝ))*(cos (2*π*(p^2-p-1/16))/cos (2*π*p))))) hb h
lemma prs_listed {x b : ℚ} {s p : ℕ} (hb : x < b) (hp : s%2 = p) :
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 1 → τ i < τ (i+1)) ∧ τ 0 = x ∧
   τ (1) = b ∧
   ∀ i : ℕ, i < 1 →
     (let t : ℝ := (τ i : ℝ)
      let a : ℝ := √(t/(2*π))
      let p : ℝ := a - ⌊a⌋₊
      5*t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
       (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
          cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n
        + (-1)^(⌊a⌋₊+1)*(t/(2*π))^(-(1/4:ℝ))*(cos (2*π*(p^2-p-1/16))/cos (2*π*p))))
     ∨ (τ i, (s+i)%2) ∈ [(x, p)] :=
 listed_point (Q := fun q j =>
   (let t : ℝ := (q : ℝ)
    let a : ℝ := √(t/(2*π))
    let p : ℝ := a - ⌊a⌋₊
    5*t^(-(3/4:ℝ)) < (-1:ℝ)^j *
     (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
         cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n
      + (-1)^(⌊a⌋₊+1)*(t/(2*π))^(-(1/4:ℝ))*(cos (2*π*(p^2-p-1/16))/cos (2*π*p))))) hb hp
lemma prs_weaken {L L' : List (ℚ × ℕ)} {a b : ℚ} {s n : ℕ} (hL : ∀ x ∈ L, x ∈ L')
  (h : ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧
   τ (n) = b ∧
   ∀ i : ℕ, i < n →
     (let t : ℝ := (τ i : ℝ)
      let a : ℝ := √(t/(2*π))
      let p : ℝ := a - ⌊a⌋₊
      5*t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
       (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
          cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n
        + (-1)^(⌊a⌋₊+1)*(t/(2*π))^(-(1/4:ℝ))*(cos (2*π*(p^2-p-1/16))/cos (2*π*p))))
     ∨ (τ i, (s+i)%2) ∈ L) :
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧
   τ (n) = b ∧
   ∀ i : ℕ, i < n →
     (let t : ℝ := (τ i : ℝ)
      let a : ℝ := √(t/(2*π))
      let p : ℝ := a - ⌊a⌋₊
      5*t^(-(3/4:ℝ)) < (-1:ℝ)^(s+i) *
       (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
          cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n
        + (-1)^(⌊a⌋₊+1)*(t/(2*π))^(-(1/4:ℝ))*(cos (2*π*(p^2-p-1/16))/cos (2*π*p))))
     ∨ (τ i, (s+i)%2) ∈ L' :=
 OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.pblk_weaken (Q := fun q j =>
   (let t : ℝ := (q : ℝ)
    let a : ℝ := √(t/(2*π))
    let p : ℝ := a - ⌊a⌋₊
    5*t^(-(3/4:ℝ)) < (-1:ℝ)^j *
     (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
         cos (t/2*log (t/(2*π))-t/2-π/8+1/(48*t)-t*log n) / √n
      + (-1)^(⌊a⌋₊+1)*(t/(2*π))^(-(1/4:ℝ))*(cos (2*π*(p^2-p-1/16))/cos (2*π*p))))) hL h

-- The chain of a run of consecutive blocks.
lemma run_core {α : Type} {Q : ℚ → ℕ → Prop} {ok : α → Bool} {hA hB : α → ℚ} {tA tB sI nI : α → ℕ}
  {allB : List α → Bool} {runOK : List α → ℕ → ℕ → ℕ → ℕ → Bool → Bool} {U : ℕ} (hU : 0 < U)
  (allB_cons : ∀ (x : α) (l : List α), allB (x :: l) = and (ok x) (allB l))
  (runOK_nil : ∀ tE eE t e : ℕ, ∀ p : Bool, runOK [] tE eE t e p
   = or (and (Nat.beq eE e) (and p (Nat.ble t tE))) (and (Nat.beq eE (Nat.succ e)) (Nat.blt t tE)))
  (runOK_cons : ∀ (x : α) (l : List α) (tE eE t e : ℕ) (p : Bool), runOK (x :: l) tE eE t e p
   = and (or (and (Nat.beq (sI x) e) (and p (Nat.ble t (tA x)))) (and (Nat.beq (sI x) (Nat.succ e)) (Nat.blt t (tA x))))
     (runOK l tE eE (tB x) (Nat.add (sI x) (nI x)) (Nat.blt 0 (nI x))))
  (hblk : ∀ x : α, ok x = true → ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < nI x → τ i < τ (i+1)) ∧ τ 0 = hA x ∧
   τ (nI x) ≤ hB x ∧ ∀ i : ℕ, i ≤ nI x → Q (τ i) (sI x+i))
  (hAt : ∀ x : α, hA x = (tA x : ℚ)/U) (hBt : ∀ x : α, hB x = (tB x : ℚ)/U) {tE eE : ℕ} :
  ∀ (l : List α) (a : ℚ) (t s n : ℕ),
   (∃ τ : ℕ → ℚ, (∀ i : ℕ, i < n → τ i < τ (i+1)) ∧ τ 0 = a ∧ τ n ≤ (t : ℚ)/U ∧ ∀ i : ℕ, i ≤ n → Q (τ i) (s+i)) →
   allB l = true → runOK l tE eE t (s+n) (Nat.blt 0 n) = true →
   ∃ m : ℕ, s+m = eE ∧ ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < m → τ i < τ (i+1)) ∧ τ 0 = a ∧ τ m = (tE : ℚ)/U ∧
    ∀ i : ℕ, i < m → Q (τ i) (s+i) ∨ (τ i, (s+i)%2) ∈ ([] : List (ℚ × ℕ)) := by
 have hU' : (0 : ℚ) < U := by exact_mod_cast hU
 have key : ∀ {t u e f n : ℕ} {p : Bool}, p = Nat.blt 0 n →
   or (and (Nat.beq f e) (and p (Nat.ble t u))) (and (Nat.beq f (Nat.succ e)) (Nat.blt t u)) = true →
   (f = e ∧ 0 < n ∧ (t : ℚ)/U ≤ (u : ℚ)/U) ∨ (f = e+1 ∧ (t : ℚ)/U < (u : ℚ)/U) := by
  intro t u e f n p hp h
  subst hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  ·
   exact Or.inl ⟨Nat.eq_of_beq_eq_true h1, h2, div_le_div_of_nonneg_right (by exact_mod_cast h3) hU'.le⟩
  ·
   exact Or.inr ⟨Nat.eq_of_beq_eq_true h1, div_lt_div_of_pos_right (by exact_mod_cast h2) hU'⟩
 intro l
 induction l with
 | nil =>
  intro a t s n hb _ hr
  rw [runOK_nil] at hr
  rcases key rfl hr with ⟨h1, h2, h3⟩ | ⟨h1, h3⟩
  ·
   exact ⟨n, h1.symm, chain_n h2 h3 hb⟩
  ·
   exact ⟨n+1, h1.symm, chain_n1 h3 hb⟩
 | cons y l ih =>
  intro a t s n hb ha hr
  rw [allB_cons, Bool.and_eq_true] at ha
  rw [runOK_cons, Bool.and_eq_true] at hr
  obtain ⟨m', hm', hrest⟩ := ih (hA y) (tB y) (sI y) (nI y) (hBt y ▸ hblk y ha.1) ha.2 hr.2
  rcases key rfl hr.1 with ⟨h1, h2, h3⟩ | ⟨h1, h3⟩
  ·
   rw [← hAt y] at h3
   rw [h1] at hm' hrest
   exact ⟨n+m', by omega,
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.pblk_concat (L₁ := []) (L₂ := [])
     (chain_n h2 h3 hb) hrest⟩
  ·
   rw [← hAt y] at h3
   rw [h1] at hm' hrest
   exact ⟨n+1+m', by omega,
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.pblk_concat (L₁ := []) (L₂ := [])
     (chain_n1 h3 hb) hrest⟩
theorem run_chain {α : Type} {Q : ℚ → ℕ → Prop} {ok : α → Bool} {hA hB : α → ℚ} {tA tB sI nI : α → ℕ}
  {allB : List α → Bool} {runOK : List α → ℕ → ℕ → ℕ → ℕ → Bool → Bool} {U : ℕ} (hU : 0 < U)
  (allB_cons : ∀ (x : α) (l : List α), allB (x :: l) = and (ok x) (allB l))
  (runOK_nil : ∀ tE eE t e : ℕ, ∀ p : Bool, runOK [] tE eE t e p
   = or (and (Nat.beq eE e) (and p (Nat.ble t tE))) (and (Nat.beq eE (Nat.succ e)) (Nat.blt t tE)))
  (runOK_cons : ∀ (x : α) (l : List α) (tE eE t e : ℕ) (p : Bool), runOK (x :: l) tE eE t e p
   = and (or (and (Nat.beq (sI x) e) (and p (Nat.ble t (tA x)))) (and (Nat.beq (sI x) (Nat.succ e)) (Nat.blt t (tA x))))
    (runOK l tE eE (tB x) (Nat.add (sI x) (nI x)) (Nat.blt 0 (nI x))))
  (hblk : ∀ x : α, ok x = true → ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < nI x → τ i < τ (i+1)) ∧ τ 0 = hA x ∧
   τ (nI x) ≤ hB x ∧ ∀ i : ℕ, i ≤ nI x → Q (τ i) (sI x+i))
  (hAt : ∀ x : α, hA x = (tA x : ℚ)/U) (hBt : ∀ x : α, hB x = (tB x : ℚ)/U)
  {x : α} {l : List α} {tE eE m : ℕ} {b : ℚ}
  (hall : allB (x :: l) = true) (hrun : runOK (x :: l) tE eE 0 (sI x) true = true)
  (hb : b = (tE : ℚ)/U) (hm : sI x+m = eE) :
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < m → τ i < τ (i+1)) ∧ τ 0 = hA x ∧ τ m = b ∧
   ∀ i : ℕ, i < m → Q (τ i) (sI x+i) ∨ (τ i, (sI x+i)%2) ∈ ([] : List (ℚ × ℕ)) := by
 rw [allB_cons, Bool.and_eq_true] at hall
 rw [runOK_cons, Bool.and_eq_true] at hrun
 obtain ⟨m', hm', h⟩ := run_core hU allB_cons runOK_nil runOK_cons hblk hAt hBt l (hA x) (tB x) (sI x) (nI x)
  (hBt x ▸ hblk x hall.1) hall.2 hrun.2
 rw [show m = m' by omega, hb]
 exact h

-- Front end: the facts of the chirp transform.
namespace Front
section
open Finset Lane
section Packed
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
include pack_def
theorem sel_const (W J c : ℕ) (s : ℕ → Bool) :
  c*pack W J (fun j => if s j then 1 else 0) = pack W J (fun j => if s j then c else 0) := by
 rw [pack_mul pack_def]
 exact pack_congr pack_def (fun j _ => by split_ifs <;> simp)
theorem sel_high {W J f : ℕ} (hf : f ≤ W) {x : ℕ → ℕ} (s : ℕ → Bool) (hx : ∀ j < J, x j < 2^W) :
  (pack W J x&&&(pack W J (fun j => if s j then 1 else 0)*(2^W-2^f)))>>>f
   = pack W J (fun j => if s j then x j/2^f else 0) := by
 have hpf : 0 < 2^f := by positivity
 have hpw : 0 < 2^W := by positivity
 rw [mul_comm, sel_const pack_def, pack_land pack_def hx (fun j _ => by split_ifs <;> omega),
  pack_congr pack_def (y := fun j => 2^f*(if s j then x j/2^f else 0)) (fun j hj => by
   split_ifs
   ·
    rw [land_high_mask hf (hx j hj), mul_comm]
   ·
    rw [Nat.and_zero, mul_zero]),
  ← pack_mul pack_def, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ hpf]
theorem sel_full {W J : ℕ} {x : ℕ → ℕ} (s : ℕ → Bool) (hx : ∀ j < J, x j < 2^W) :
  pack W J x&&&(pack W J (fun j => if s j then 1 else 0)*(2^W-1))
   = pack W J (fun j => if s j then x j else 0) := by
 have hpw : 0 < 2^W := by positivity
 rw [mul_comm, sel_const pack_def, pack_land pack_def hx (fun j _ => by split_ifs <;> omega)]
 refine pack_congr pack_def (fun j hj => ?_)
 split_ifs
 ·
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hx j hj)]
 ·
  rw [Nat.and_zero]
theorem pack_sum (W J c : ℕ) (f : ℕ → ℕ → ℕ) :
  ∑ i ∈ range c, pack W J (f i) = pack W J (fun j => ∑ i ∈ range c, f i j) := by
 simp only [pack_def, sum_mul]
 exact sum_comm
theorem rot_pack {W FS J β om sm : ℕ} {u v : ℕ → ℕ} {s : ℕ → Bool} (hFS : FS ≤ W)
  (hv : ∀ j < J, v j ≤ 2*β)
  (hD : ∀ j < J, om*u j+sm*v j < 2^W)
  (hE : ∀ j < J, sm*u j+om*(2*β-v j) < 2^W)
  (hu' : ∀ j < J, s j = true → (om*u j+sm*v j)/2^FS ≤ u j+(om+sm)*(β/2^FS))
  (hv' : ∀ j < J, s j = true →
   (om+sm)*(β/2^FS) ≤ v j+(sm*u j+om*(2*β-v j))/2^FS) :
  pack W J u+(om+sm)*(β/2^FS)*pack W J (fun j => if s j then 1 else 0)
    - ((om*pack W J u+sm*pack W J v)
      &&& (pack W J (fun j => if s j then 1 else 0)*(2^W-2^FS)))>>>FS
   = pack W J (fun j => if s j then u j+(om+sm)*(β/2^FS)-(om*u j+sm*v j)/2^FS
     else u j) ∧
  pack W J v+((sm*pack W J u+om*(2*β*pack W J (fun _ => 1)-pack W J v))
      &&& (pack W J (fun j => if s j then 1 else 0)*(2^W-2^FS)))>>>FS
    - (om+sm)*(β/2^FS)*pack W J (fun j => if s j then 1 else 0)
   = pack W J (fun j => if s j then
     v j+(sm*u j+om*(2*β-v j))/2^FS-(om+sm)*(β/2^FS) else v j) := by
 have e2 : sm*pack W J u+om*(2*β*pack W J (fun _ => 1)-pack W J v)
   = pack W J (fun j => sm*u j+om*(2*β-v j)) := by
  rw [pack_mul pack_def W J (2*β) (fun _ => 1),
   pack_sub pack_def (fun j hj => by rw [mul_one]; exact hv j hj),
   pack_mul pack_def W J sm u, pack_mul pack_def W J om, pack_add pack_def]
  simp only [mul_one]
 constructor
 ·
  rw [pack_mul pack_def W J om u, pack_mul pack_def W J sm v, pack_add pack_def,
   sel_high pack_def hFS s hD, sel_const pack_def, pack_add pack_def,
   pack_sub pack_def (fun j hj => by split_ifs with h; exacts [hu' j hj h, Nat.zero_le _])]
  exact pack_congr pack_def (fun j _ => by split_ifs <;> simp)
 ·
  rw [e2, sel_high pack_def hFS s hE, sel_const pack_def, pack_add pack_def,
   pack_sub pack_def (fun j hj => by split_ifs with h; exacts [hv' j hj h, Nat.zero_le _])]
  exact pack_congr pack_def (fun j _ => by split_ifs <;> simp)
theorem neg_pack {W J β : ℕ} {u : ℕ → ℕ} {s : ℕ → Bool} (hu : ∀ j < J, u j ≤ 2*β)
  (hβ : 2*β < 2^W) :
  pack W J u+((pack W J (fun j => if s j then 1 else 0)*(2^W-1))&&&(2*β*pack W J (fun _ => 1)))
    - 2*(pack W J u&&&(pack W J (fun j => if s j then 1 else 0)*(2^W-1)))
   = pack W J (fun j => if s j then 2*β-u j else u j) := by
 have e0 : 2*β*pack W J (fun _ => 1) = pack W J (fun _ => 2*β) := by
  rw [pack_mul pack_def]; simp only [mul_one]
 rw [e0, Nat.and_comm, sel_full pack_def s (fun _ _ => hβ),
  sel_full pack_def s (fun j hj => lt_of_le_of_lt (hu j hj) hβ), pack_mul pack_def, pack_add pack_def,
  pack_sub pack_def (fun j hj => by have := hu j hj; split_ifs <;> omega)]
 refine pack_congr pack_def (fun j hj => ?_)
 have := hu j hj
 split_ifs <;> omega
theorem lowMul_pack {W J c : ℕ} {u : ℕ → ℕ} {bit : ℕ → ℕ → Bool} (hu : ∀ j < J, u j < 2^W) :
  ∑ i ∈ range c, ((pack W J u&&&(pack W J (fun j => if bit i j then 1 else 0)*(2^W-1)))<<<i)
   = pack W J (fun j => u j * ∑ i ∈ range c, if bit i j then 2^i else 0) := by
 rw [sum_congr rfl (fun i _ => by
  rw [sel_full pack_def (bit i) hu, Nat.shiftLeft_eq, mul_comm, pack_mul pack_def]),
  pack_sum pack_def]
 exact pack_congr pack_def (fun j _ => by
  rw [mul_sum]; exact sum_congr rfl (fun i _ => by split_ifs <;> simp [mul_comm]))
theorem lowRot_pack {W F2 J C cb : ℕ} {u v l : ℕ → ℕ} (hF : F2 ≤ W)
  (h1 : ∀ j < J, C*(v j*l j) < 2^W) (h2 : ∀ j < J, C*(u j*l j) < 2^W)
  (h3 : ∀ j < J, C*(v j*l j)/2^F2 ≤ u j+cb*l j)
  (h4 : ∀ j < J, cb*l j ≤ v j+C*(u j*l j)/2^F2) :
  pack W J u+cb*pack W J l
    - ((C*pack W J (fun j => v j*l j))&&&(pack W J (fun _ => 1)*(2^W-2^F2)))>>>F2
   = pack W J (fun j => u j+cb*l j-C*(v j*l j)/2^F2) ∧
  pack W J v+((C*pack W J (fun j => u j*l j))&&&(pack W J (fun _ => 1)*(2^W-2^F2)))>>>F2
    - cb*pack W J l
   = pack W J (fun j => v j+C*(u j*l j)/2^F2-cb*l j) := by
 have all : ∀ x : ℕ → ℕ, (∀ j < J, x j < 2^W) →
   (pack W J x&&&(pack W J (fun _ => 1)*(2^W-2^F2)))>>>F2
    = pack W J (fun j => x j/2^F2) :=
  fun x hx => by simpa using sel_high pack_def hF (fun _ => true) hx
 constructor
 ·
  rw [pack_mul pack_def W J C, all _ h1, pack_mul pack_def W J cb, pack_add pack_def,
   pack_sub pack_def h3]
 ·
  rw [pack_mul pack_def W J C, all _ h2, pack_mul pack_def W J cb, pack_add pack_def,
   pack_sub pack_def h4]
theorem repunit (W : ℕ) : ∀ MB : ℕ, (2^W-1)*pack W MB (fun _ => 1)+1 = 2^(MB*W) := by
 intro MB
 have h1 : 1 ≤ 2^W := Nat.one_le_two_pow
 induction MB with
 | zero => rw [pack_zero pack_def]; simp
 | succ MB ih =>
  have e : 2^(MB*W)+(2^W-1)*2^(W*MB) = ((2^W-1)+1)*2^(MB*W) := by
   rw [mul_comm W MB]; ring
  rw [pack_succ pack_def, one_mul, Nat.mul_add, add_right_comm, ih, e, Nat.sub_add_cancel h1,
   Nat.succ_mul, pow_add, mul_comm]
theorem win_pack {W MB n : ℕ} (hW : 0 < W) (s : ℕ → ℕ) :
  (pack W n s<<<(MB*W)-pack W n s)/(2^W-1)
   = pack W (n+MB) (fun p => ∑ i ∈ range MB, if i ≤ p ∧ p-i < n then s (p-i) else 0) := by
 have h2 : 1 < 2^W := Nat.one_lt_two_pow (by omega)
 have e : pack W n s<<<(MB*W)-pack W n s
   = (2^W-1)*(pack W n s*pack W MB (fun _ => 1)) := by
  rw [Nat.shiftLeft_eq, ← repunit pack_def W MB, Nat.mul_add, mul_one, Nat.add_sub_cancel]
  ring
 rw [e, Nat.mul_div_cancel_left _ (by omega),
  pack_mul_pack pack_def (conv := fun J M x y p =>
   ∑ q ∈ range M, if q ≤ p ∧ p-q < J then x (p-q)*y q else 0) (fun _ _ _ _ _ => rfl)]
 exact pack_congr pack_def (fun p _ => sum_congr rfl (fun i _ => by rw [mul_one]))
theorem outl_pack {W m J n : ℕ} {d : ℕ → ℕ} (hd : ∀ p < m+J+n, d p < 2^W) :
  (pack W (m+J+n) d>>>(m*W))&&&(2^(J*W)-1) = pack W J (fun j => d (m+j)) := by
 rw [add_assoc, mul_comm m W, pack_shiftRight_lanes pack_def (J+n) (fun j hj => hd j (by omega)),
  Nat.and_two_pow_sub_one_eq_mod, mul_comm J W,
  pack_mod_lanes pack_def n (fun j hj => hd (m+j) (by omega))]
theorem lanesum_mod {W n : ℕ} {a : ℕ → ℕ} (h : ∑ i ∈ range n, a i < 2^W-1) :
  pack W n a%(2^W-1) = ∑ i ∈ range n, a i := by
 rw [pack_mod pack_def, Nat.mod_eq_of_lt h]
end Packed
theorem conv_bias_aux (MB : ℕ) (a b P Q P2 Q2 : ℕ → ℤ) (bb bk bC : ℤ)
  (hr : ∑ i ∈ range MB, (P i+Q i) = ∑ i ∈ range MB, (P2 i+Q2 i)) :
  (∑ i ∈ range MB, ((a i+bb)*(P i+bk)+(b i+bb)*(Q i+bk)))
    + (bC+2*MB*bb*bk-bk*((∑ i ∈ range MB, (a i+bb)) + ∑ i ∈ range MB, (b i+bb)))
    - bb * ∑ i ∈ range MB, ((P2 i+bk)+(Q2 i+bk))
   = (∑ i ∈ range MB, (a i*P i+b i*Q i))+bC := by
 simp only [add_mul, mul_add, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_range,
  nsmul_eq_mul] at hr ⊢
 linear_combination bb*hr
theorem conv_bias (MB : ℕ) (j : ℕ) (a b p q : ℕ → ℤ) (bb bk bC : ℤ) :
  (∑ i ∈ range MB, ((a i+bb)*(p (j+MB-1-i)+bk)+(b i+bb)*(q (j+MB-1-i)+bk)))
    + (bC+2*MB*bb*bk-bk*((∑ i ∈ range MB, (a i+bb)) + ∑ i ∈ range MB, (b i+bb)))
    - bb * ∑ i ∈ range MB, ((p (j+i)+bk)+(q (j+i)+bk))
   = (∑ i ∈ range MB, (a i*p (j+MB-1-i)+b i*q (j+MB-1-i)))+bC := by
 refine conv_bias_aux MB a b (fun i => p (j+MB-1-i)) (fun i => q (j+MB-1-i))
  (fun i => p (j+i)) (fun i => q (j+i)) bb bk bC ?_
 rw [← sum_range_reflect (fun i => p (j+i)+q (j+i)) MB]
 refine sum_congr rfl (fun i hi => ?_)
 have := mem_range.mp hi
 have e : j+MB-1-i = j+(MB-1-i) := by omega
 rw [e]
theorem rot_lane {FS β om sm : ℕ} {x y : ℤ} (hβ : 2^FS ∣ β) (hx : 0 ≤ x+β) (hy : 0 ≤ y+β)
  (hy2 : y ≤ β) :
  (((x+β).toNat*om+(y+β).toNat*sm)/2^FS : ℕ)
    = (om*x+sm*y)/2^FS+((om+sm)*(β/2^FS) : ℕ) ∧
  ((sm*(x+β).toNat+om*(2*β-(y+β).toNat))/2^FS : ℕ)
    = (sm*x-om*y)/2^FS+((om+sm)*(β/2^FS) : ℕ) := by
 obtain ⟨k, rfl⟩ := hβ
 push_cast at hx hy hy2
 have hle : (y+2^FS*(k : ℤ)).toNat ≤ 2*(2^FS*k) :=
  Int.toNat_le.2 (by push_cast; linarith only [hy2])
 have key : ∀ A B : ℤ, A = B+((om : ℤ)+sm)*k*2^FS →
   A/2^FS = B/2^FS+((om : ℤ)+sm)*k := fun A B h => by
  rw [h, Int.add_mul_ediv_right _ _ (by positivity)]
 rw [Nat.mul_div_cancel_left k (by positivity)]
 constructor
 ·
  push_cast [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
  exact key _ _ (by ring)
 ·
  push_cast [Nat.cast_sub hle, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
  exact key _ _ (by ring)
end
section
open Finset Lane
theorem ec_div_floor (a : ℕ) {n : ℕ} (hn : 0 < n) :
  ((a/n : ℕ) : ℝ) ≤ (a : ℝ)/n ∧ (a : ℝ)/n < ((a/n : ℕ) : ℝ)+1 := by
 have hn' : (0 : ℝ) < n := mod_cast hn
 have h : (a : ℝ) < n*(((a/n : ℕ) : ℝ)+1) := mod_cast Nat.lt_mul_div_succ a hn
 exact ⟨Nat.cast_div_le, by rw [div_lt_iff₀ hn']; linarith only [h]⟩
theorem rc_win_prefix (x : ℕ → ℕ) (k d : ℕ) :
  ∑ i ∈ range (k+1+d), (if i ≤ k ∧ k-i < k+1+d then x (k-i) else 0)
   = ∑ i ∈ range (k+1), x i := by
 have h2 : ∑ i ∈ range d, (if k+1+i ≤ k ∧ k-(k+1+i) < k+1+d then x (k-(k+1+i)) else 0)
   = 0 := sum_eq_zero (fun i _ => if_neg (by omega))
 rw [sum_range_add, h2, add_zero, ← sum_range_reflect x (k+1)]
 exact sum_congr rfl (fun i hi => by
  have := mem_range.mp hi
  rw [if_pos (by omega), Nat.add_sub_cancel])
section Packed
variable {pack : ℕ → ℕ → (ℕ → ℕ) → ℕ}
 (pack_def : ∀ (w J : ℕ) (x : ℕ → ℕ), pack w J x = ∑ j ∈ range J, x j*2^(w*j))
include pack_def
theorem rc_pack_inj {w J : ℕ} {x y : ℕ → ℕ} (hx : ∀ j < J, x j < 2^w) (hy : ∀ j < J, y j < 2^w)
  (h : pack w J x = pack w J y) : ∀ j < J, x j = y j := by
 induction J generalizing x y with
 | zero => intro j hj; omega
 | succ J ih =>
  rw [pack_succ' pack_def, pack_succ' pack_def] at h
  have h0 : x 0 = y 0 := by
   have e := congrArg (· % 2^w) h
   simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx 0 (Nat.succ_pos J)),
    Nat.mod_eq_of_lt (hy 0 (Nat.succ_pos J))] using e
  rw [h0] at h
  have h' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^w) (Nat.add_left_cancel h)
  intro j hj
  cases j with
  | zero => exact h0
  | succ j =>
   exact ih (fun i hi => hx (i+1) (by omega)) (fun i hi => hy (i+1) (by omega)) h' j (by omega)
theorem inRange_iff {W J c ρ : ℕ} {u : ℕ → ℕ} (hc : 2^(ρ+1) ∣ c) (hcW : c+2^ρ ≤ 2^W)
  (hu : ∀ j < J, u j+2^ρ < 2^W) :
  (pack W J u+2^ρ*pack W J (fun _ => 1))&&&(pack W J (fun _ => 1)*(2^W-2*2^ρ))
    = c*pack W J (fun _ => 1)
   ↔ ∀ j < J, c ≤ u j+2^ρ ∧ u j < c+2^ρ := by
 have hp : 0 < 2^ρ := by positivity
 have hk : 0 < 2^(ρ+1) := by positivity
 have e2 : 2*2^ρ = 2^(ρ+1) := (pow_succ' 2 ρ).symm
 have hρ : ∀ j < J, ρ+1 ≤ W := fun j hj =>
  (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt (Nat.le_add_left _ _) (hu j hj))
 rw [pack_mul pack_def W J (2^ρ), pack_add pack_def, mul_comm (pack W J _), pack_mul pack_def W J (_-_),
  e2, pack_mul pack_def]
 simp only [mul_one]
 rw [pack_land pack_def hu (fun j _ => Nat.sub_lt (by positivity) hk),
  pack_congr pack_def (fun j hj => land_high_mask (hρ j hj) (hu j hj))]
 obtain ⟨m, rfl⟩ := hc
 have key : ∀ j, (u j+2^ρ)/2^(ρ+1)*2^(ρ+1) = 2^(ρ+1)*m ↔
   2^(ρ+1)*m ≤ u j+2^ρ ∧ u j < 2^(ρ+1)*m+2^ρ := by
  intro j
  rw [mul_comm, Nat.mul_left_cancel_iff hk, Nat.div_eq_iff hk, mul_comm m]
  omega
 constructor
 ·
  intro h j hj
  refine (key j).mp (rc_pack_inj pack_def (fun i hi => ?_) (fun i _ => ?_) h j hj)
  ·
   exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (hu i hi)
  ·
   omega
 ·
  intro h
  exact pack_congr pack_def (fun j hj => (key j).mpr (h j hj))
theorem excl_pack {W n : ℕ} (hW : 0 < W) {x : ℕ → ℕ} (hx : ∀ j < n, ∑ i ∈ range j, x i < 2^W) :
  (((pack W n x<<<(n*W)-pack W n x)/(2^W-1))<<<W)&&&(2^(n*W)-1)
   = pack W n (fun j => ∑ i ∈ range j, x i) := by
 have hs := pack_shiftLeft pack_def W (n+n) 1
  (fun p => ∑ i ∈ range n, if i ≤ p ∧ p-i < n then x (p-i) else 0)
 rw [mul_one] at hs
 have hg : ∀ j < n, (if j < 1 then 0
   else ∑ i ∈ range n, if i ≤ j-1 ∧ j-1-i < n then x (j-1-i) else 0)
    = ∑ i ∈ range j, x i := by
  intro j hj
  cases j with
  | zero => simp
  | succ k =>
   obtain ⟨d, hd⟩ : ∃ d, n = k+1+d := ⟨n-(k+1), by omega⟩
   rw [if_neg (by omega), Nat.add_sub_cancel, hd]
   exact rc_win_prefix x k d
 rw [win_pack pack_def hW x, hs, Nat.and_two_pow_sub_one_eq_mod, mul_comm n W,
  show 1+(n+n) = n+(n+1) by omega,
  pack_mod_lanes pack_def (n+1) (fun j hj => by rw [hg j hj]; exact hx j hj)]
 exact pack_congr pack_def hg
theorem expStep_pack {W FE2 J d : ℕ} {x : ℕ → ℕ} {s : ℕ → Bool} (hF : FE2 ≤ W)
  (hx : ∀ j < J, d*x j < 2^W) (hd : d ≤ 2^FE2) :
  pack W J x-((d*pack W J x)&&&(pack W J (fun j => if s j then 1 else 0)*(2^W-2^FE2)))>>>FE2
   = pack W J (fun j => if s j then x j-d*x j/2^FE2 else x j) := by
 rw [pack_mul pack_def, sel_high pack_def hF s hx, pack_sub pack_def (fun j _ => by
  split_ifs
  ·
   exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hd)
  ·
   exact Nat.zero_le _)]
 exact pack_congr pack_def (fun j _ => by split_ifs <;> simp)
end Packed
theorem bernstein_eval {EB FA : ℕ} (hF : FA ≤ 3*EB) {a : ℕ → ℕ} {u v : ℕ} (huv : u+v = 2^EB) :
  |(((∑ r ∈ range 4, a r*(Nat.choose 3 r*u^r*v^(3-r)/2^FA))/2^(3*EB-FA) : ℕ) : ℝ)
    - ∑ r ∈ range 4, (a r : ℝ)*(Nat.choose 3 r*((u : ℝ)/2^EB)^r*(1-(u : ℝ)/2^EB)^(3-r))|
   ≤ 1+(∑ r ∈ range 4, (a r : ℝ))/2^(3*EB-FA) := by
 have hE : (0 : ℝ) < 2^EB := by positivity
 have hG : (0 : ℝ) < 2^(3*EB-FA) := by positivity
 have hFA : (0 : ℝ) < 2^FA := by positivity
 have hv : 1-(u : ℝ)/2^EB = (v : ℝ)/2^EB := by
  have h : ((u+v : ℕ) : ℝ) = 2^EB := by rw [huv]; push_cast; rfl
  push_cast at h
  rw [eq_div_iff hE.ne', sub_mul, div_mul_cancel₀ _ hE.ne']
  linarith only [h]
 obtain ⟨t1, t2⟩ := ec_div_floor (∑ r ∈ range 4, a r*(Nat.choose 3 r*u^r*v^(3-r)/2^FA))
  (Nat.two_pow_pos (3*EB-FA))
 have hw := fun r : ℕ => ec_div_floor (Nat.choose 3 r*u^r*v^(3-r)) (Nat.two_pow_pos FA)
 have hT : ∑ r ∈ range 4, (a r : ℝ)*(Nat.choose 3 r*((u : ℝ)/2^EB)^r*(1-(u : ℝ)/2^EB)^(3-r))
   = (∑ r ∈ range 4, (a r : ℝ)*(((Nat.choose 3 r*u^r*v^(3-r) : ℕ) : ℝ)/((2^FA : ℕ) : ℝ)))
    / 2^(3*EB-FA) := by
  rw [sum_div]
  refine sum_congr rfl (fun r hr => ?_)
  have hr3 : r+(3-r) = 3 := by have := mem_range.mp hr; omega
  have hp : (2 : ℝ)^FA*2^(3*EB-FA) = (2^EB)^r*(2^EB)^(3-r) := by
   rw [← pow_add, ← pow_add, hr3, ← pow_mul, Nat.add_sub_cancel' hF, mul_comm]
  rw [hv, div_pow, div_pow, mul_assoc, div_mul_div_comm, ← hp]
  push_cast
  field_simp
 rw [hT]
 push_cast at t1 t2 hw ⊢
 have l1 : ∑ r ∈ range 4, (a r : ℝ)*((Nat.choose 3 r*u^r*v^(3-r)/2^FA : ℕ) : ℝ)
   ≤ ∑ r ∈ range 4, (a r : ℝ)*((Nat.choose 3 r*(u : ℝ)^r*(v : ℝ)^(3-r))/2^FA) :=
  sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hw r).1 (Nat.cast_nonneg _))
 have l2 : ∑ r ∈ range 4, (a r : ℝ)*((Nat.choose 3 r*(u : ℝ)^r*(v : ℝ)^(3-r))/2^FA)
    - ∑ r ∈ range 4, (a r : ℝ)
   ≤ ∑ r ∈ range 4, (a r : ℝ)*((Nat.choose 3 r*u^r*v^(3-r)/2^FA : ℕ) : ℝ) := by
  rw [← sum_sub_distrib]
  refine sum_le_sum (fun r _ => ?_)
  have := mul_le_mul_of_nonneg_left (hw r).2.le (Nat.cast_nonneg (a r) : (0 : ℝ) ≤ a r)
  linarith only [this]
 have d1 := div_le_div_of_nonneg_right l1 hG.le
 have d2 := div_le_div_of_nonneg_right l2 hG.le
 rw [sub_div] at d2
 rw [abs_le]
 constructor <;> linarith only [t1, t2, d1, d2]
end
section
open Complex (I)
open scoped Real Complex
open Finset
theorem norm_real_mul_cexp {r : ℝ} (y : ℝ) (hr : 0 ≤ r) :
  ‖(r : ℂ)*Complex.exp ((y : ℂ)*Complex.I)‖ = r := by
 rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr]
theorem gauss_core {s x₀ c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hx : c ≤ x₀) :
  Summable (fun n : ℕ => Real.exp (-(x₀+n)^2/(2*s))) ∧
  ∑' n : ℕ, Real.exp (-(x₀+n)^2/(2*s))
   ≤ Real.exp (-c^2/(2*s))*(1-Real.exp (-(2*c+1)/(2*s)))⁻¹ := by
 have hρ : rexp (-(2*c+1)/(2*s)) < 1 :=
  Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by linarith) (by linarith))
 have hg := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hρ).mul_left (rexp (-c^2/(2*s)))
 have hle : ∀ n : ℕ, rexp (-(x₀+n)^2/(2*s))
   ≤ rexp (-c^2/(2*s))*rexp (-(2*c+1)/(2*s))^n := fun n => by
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp,
   show -c^2/(2*s)+n*(-(2*c+1)/(2*s)) = -(c^2+n*(2*c+1))/(2*s) by ring]
  have h1 : (n : ℝ) ≤ (n : ℝ)^2 := mod_cast Nat.le_self_pow two_ne_zero n
  have h2 : (c+n)^2 ≤ (x₀+n)^2 :=
   pow_le_pow_left₀ (add_nonneg hc n.cast_nonneg) (by linarith) 2
  exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)
 have hsum := Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hle hg.summable
 exact ⟨hsum, hasSum_le hle hsum.hasSum hg⟩
theorem gauss_half {s x₀ c : ℝ} (hs : 0 < s) (hc : s ≤ c) (hx : c ≤ x₀) :
  Summable (fun n : ℕ => Real.exp (-(x₀+n)^2/(2*s))) ∧
  ∑' n : ℕ, Real.exp (-(x₀+n)^2/(2*s)) ≤ 2*Real.exp (-c^2/(2*s)) := by
 obtain ⟨h1, h2⟩ := gauss_core hs (hs.le.trans hc) hx
 refine ⟨h1, h2.trans ?_⟩
 have h3 : rexp (-(2*c+1)/(2*s)) ≤ 2⁻¹ := by
  have h4 : rexp (-(2*c+1)/(2*s)) ≤ rexp (-1) := by
   rw [Real.exp_le_exp, div_le_iff₀ (by linarith)]
   linarith
  have h5 : (2 : ℝ) ≤ rexp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_neg] at h4
  exact h4.trans (inv_anti₀ (by norm_num) h5)
 have h6 : (1-rexp (-(2*c+1)/(2*s)))⁻¹ ≤ 2 :=
  inv_le_of_inv_le₀ (by norm_num) (by linarith)
 nlinarith [Real.exp_pos (-c^2/(2*s))]
theorem gauss_tail_right {s δ c : ℝ} (hs : 0 < s) (hc : s ≤ c) :
  Summable (fun k : ℤ => if c ≤ (k : ℝ)-δ then Real.exp (-((k : ℝ)-δ)^2/(2*s)) else 0) ∧
  ∑' k : ℤ, (if c ≤ (k : ℝ)-δ then Real.exp (-((k : ℝ)-δ)^2/(2*s)) else 0)
   ≤ 2*Real.exp (-c^2/(2*s)) := by
 obtain ⟨h1, h2⟩ := gauss_half (x₀ := (⌈δ+c⌉ : ℝ)-δ) hs hc (by linarith [Int.le_ceil (δ+c)])
 obtain ⟨T, hT⟩ : ∃ T : ℤ → ℝ, T = fun k : ℤ =>
   if c ≤ (k : ℝ)-δ then rexp (-((k : ℝ)-δ)^2/(2*s)) else 0 := ⟨_, rfl⟩
 rw [← hT]
 have e1 : ∀ n : ℕ, (T ∘ ⇑(Equiv.addLeft ⌈δ+c⌉)) (n : ℤ)
   = rexp (-((⌈δ+c⌉ : ℝ)-δ+n)^2/(2*s)) := fun n => by
  have h := Int.le_ceil (δ+c)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [Function.comp_apply, Equiv.coe_addLeft, hT]
  push_cast
  rw [if_pos (by linarith)]
  congr 1
  ring
 have e2 : ∀ n : ℕ, (T ∘ ⇑(Equiv.addLeft ⌈δ+c⌉)) (-((n : ℤ)+1)) = 0 := fun n => by
  have h := Int.ceil_lt_add_one (δ+c)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [Function.comp_apply, Equiv.coe_addLeft, hT]
  push_cast
  rw [if_neg (by linarith)]
 have h3 := HasSum.of_nat_of_neg_add_one (f := T ∘ ⇑(Equiv.addLeft ⌈δ+c⌉))
  (by rw [funext e1]; exact h1.hasSum) (by rw [funext e2]; exact hasSum_zero)
 rw [add_zero, Equiv.hasSum_iff] at h3
 exact ⟨h3.summable, h3.tsum_eq.trans_le h2⟩
theorem gauss_summable {s : ℝ} (δ : ℝ) (hs : 0 < s) :
  Summable (fun k : ℤ => Real.exp (-((k : ℝ)-δ)^2/(2*s))) := by
 have h1 := (gauss_core (x₀ := (⌈δ⌉ : ℝ)-δ) hs le_rfl (by linarith [Int.le_ceil δ])).1
 have h2 := (gauss_core (x₀ := δ - ⌈δ⌉ + 1) hs le_rfl (by linarith [Int.ceil_lt_add_one δ])).1
 have h3 := Summable.of_nat_of_neg_add_one
  (f := (fun k : ℤ => rexp (-((k : ℝ)-δ)^2/(2*s))) ∘ ⇑(Equiv.addLeft ⌈δ⌉))
  (h1.congr fun n => by
   simp only [Function.comp_apply, Equiv.coe_addLeft]; push_cast; congr 1; ring)
  (h2.congr fun n => by
   simp only [Function.comp_apply, Equiv.coe_addLeft]; push_cast; congr 1; ring)
 exact (Equiv.addLeft ⌈δ⌉).summable_iff.mp h3
theorem alias_bound {s t : ℝ} (hs : 1 ≤ s) (ht : |t| ≤ Real.pi) (n : ℕ) :
  Real.exp (-(s*(2*Real.pi*(n+1)-t)^2/2))
   ≤ Real.exp (-(s*(2*Real.pi - |t|)^2/2))*(1/3)^n := by
 have hπ := Real.pi_gt_three
 have hn : (0 : ℝ) ≤ n := n.cast_nonneg
 have h1 : (2*π - |t| + 2*π*n)^2 ≤ (2*π*(n+1)-t)^2 :=
  pow_le_pow_left₀ (by nlinarith) (by linarith [le_abs_self t]) 2
 have h2 : 1 ≤ π*(2*π - |t|) := by nlinarith
 have h3 : (2*π - |t|)^2+4*n ≤ (2*π - |t| + 2*π*n)^2 := by
  nlinarith [mul_nonneg hn (sub_nonneg.2 h2), sq_nonneg (π*n)]
 have h4 : rexp (-2) ≤ 1/3 := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
 calc
  rexp (-(s*(2*π*(n+1)-t)^2/2))
   ≤ rexp (-(s*(2*π - |t|)^2/2)+n*(-2)) := by
    rw [Real.exp_le_exp]
    nlinarith [mul_nonneg hn (sub_nonneg.2 hs), mul_le_mul_of_nonneg_left (h3.trans h1) (by linarith : (0 : ℝ) ≤ s)]
  _ = rexp (-(s*(2*π - |t|)^2/2))*rexp (-2)^n := by
    rw [Real.exp_add, Real.exp_nat_mul]
  _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h4 n) (Real.exp_pos _).le
theorem gauss_poisson {s : ℝ} (δ θ : ℝ) (hs : 0 < s) :
  ∑' k : ℤ, ((Real.exp (-((k : ℝ)-δ)^2/(2*s)) / √(2*Real.pi*s) : ℝ) : ℂ)
     * Complex.exp (((θ*((k : ℝ)-δ) : ℝ) : ℂ)*Complex.I)
   = ∑' n : ℤ, ((Real.exp (-(s*(2*Real.pi*n-θ)^2/2)) : ℝ) : ℂ)
     * Complex.exp (((-(2*Real.pi*n*δ) : ℝ) : ℂ)*Complex.I) := by
 have hπ := Real.pi_pos
 have hsC : (s : ℂ) ≠ 0 := mod_cast hs.ne'
 have hπC : (π : ℂ) ≠ 0 := mod_cast hπ.ne'
 have hr : ((√(2*π*s) : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
 obtain ⟨a, ha⟩ : ∃ a : ℂ, a = (((2*π*s)⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
 obtain ⟨b, hb⟩ : ∃ b : ℂ, b = ((δ : ℂ)/s+θ*I)/(2*π) := ⟨_, rfl⟩
 have hP := Complex.tsum_exp_neg_quadratic (a := a) (by rw [ha, Complex.ofReal_re]; positivity) b
 have hsq : a^(1/2 : ℂ) = (((√(2*π*s))⁻¹ : ℝ) : ℂ) := by
  rw [ha, ← Real.sqrt_inv, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  norm_num
 have hL : ∀ k : ℤ, ((rexp (-((k : ℝ)-δ)^2/(2*s)) / √(2*π*s) : ℝ) : ℂ)
    * cexp (((θ*((k : ℝ)-δ) : ℝ) : ℂ)*I)
   = cexp (-((δ : ℂ)^2/(2*s))-θ*δ*I)/((√(2*π*s) : ℝ) : ℂ)
    * cexp (-π*a*k^2+2*π*b*k) := fun k => by
  rw [Complex.ofReal_div, Complex.ofReal_exp, div_mul_eq_mul_div, div_mul_eq_mul_div,
   ← Complex.exp_add, ← Complex.exp_add, ha, hb]
  congr 2
  push_cast
  field_simp
  ring
 have hR : ∀ n : ℤ,
   cexp (-((δ : ℂ)^2/(2*s))-θ*δ*I)/((√(2*π*s) : ℝ) : ℂ)
    * (1/a^(1/2 : ℂ)*cexp (-π/a*(n+I*b)^2))
   = ((rexp (-(s*(2*π*n-θ)^2/2)) : ℝ) : ℂ)
     * cexp (((-(2*π*n*δ) : ℝ) : ℂ)*I) := fun n => by
  have hIb : (n : ℂ)+I*b
    = ((n-θ/(2*π) : ℝ) : ℂ)+((δ/(2*π*s) : ℝ) : ℂ)*I := by
   rw [hb]
   push_cast
   linear_combination ((θ : ℂ)/(2*π))*Complex.I_sq
  have hsq2 : (((n-θ/(2*π) : ℝ) : ℂ)+((δ/(2*π*s) : ℝ) : ℂ)*I)^2
    = (((n-θ/(2*π))^2-(δ/(2*π*s))^2 : ℝ) : ℂ)
     + ((2*(n-θ/(2*π))*(δ/(2*π*s)) : ℝ) : ℂ)*I := by
   push_cast
   linear_combination ((δ : ℂ)/(2*π*s))^2*Complex.I_sq
  have hc : ∀ x y : ℂ, x/((√(2*π*s) : ℝ) : ℂ)*(((√(2*π*s) : ℝ) : ℂ)*y)
    = x*y := fun x y => by field_simp
  rw [hsq, hIb, hsq2, Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_inv, one_div, inv_inv,
   hc, ← Complex.exp_add, ha]
  congr 1
  push_cast
  field_simp
  ring
 rw [tsum_congr hL, tsum_mul_left, hP, ← tsum_mul_left, ← tsum_mul_left]
 exact tsum_congr hR
theorem gauss_sum {s δ θ : ℝ} (hs : 1 ≤ s) (hθ : |θ| ≤ Real.pi) :
  Summable (fun k : ℤ => Real.exp (-((k : ℝ)-δ)^2/(2*s))) ∧
  ‖(∑' k : ℤ, ((Real.exp (-((k : ℝ)-δ)^2/(2*s)) / √(2*Real.pi*s) : ℝ) : ℂ)
     * Complex.exp (((θ*((k : ℝ)-δ) : ℝ) : ℂ)*Complex.I))
    - ((Real.exp (-(s*θ^2/2)) : ℝ) : ℂ)‖
   ≤ 3*Real.exp (-(s*(2*Real.pi - |θ|)^2/2)) := by
 have hs0 : 0 < s := by linarith
 refine ⟨gauss_summable δ hs0, ?_⟩
 obtain ⟨R, hR⟩ : ∃ R : ℤ → ℂ, R = fun n : ℤ =>
   ((rexp (-(s*(2*π*n-θ)^2/2)) : ℝ) : ℂ)
    * cexp (((-(2*π*n*δ) : ℝ) : ℂ)*I) := ⟨_, rfl⟩
 have hp := gauss_poisson δ θ hs0
 rw [← hR] at hp
 have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num)).mul_left
  (rexp (-(s*(2*π - |θ|)^2/2)))
 have n1 : ∀ n : ℕ, ‖R ((n+1 : ℕ) : ℤ)‖
   ≤ rexp (-(s*(2*π - |θ|)^2/2))*(1/3)^n := fun n => by
  simp only [hR]
  rw [norm_real_mul_cexp _ (Real.exp_pos _).le]
  push_cast
  exact alias_bound hs hθ n
 have n2 : ∀ n : ℕ, ‖R (-((n : ℤ)+1))‖
   ≤ rexp (-(s*(2*π - |θ|)^2/2))*(1/3)^n := fun n => by
  have h := alias_bound hs (t := -θ) (by rwa [abs_neg]) n
  rw [abs_neg] at h
  simp only [hR]
  rw [norm_real_mul_cexp _ (Real.exp_pos _).le]
  push_cast
  rw [show (2*π*(-((n : ℝ)+1))-θ)^2 = (2*π*((n : ℝ)+1) - -θ)^2 by ring]
  exact h
 have h0 := (hasSum_nat_add_iff (f := fun n : ℕ => R (n : ℤ)) 1).mp
  (Summable.of_norm_bounded hg.summable n1).hasSum
 have hZ := HasSum.of_nat_of_neg_add_one (f := R) h0 (Summable.of_norm_bounded hg.summable n2).hasSum
 have e0 : R ((0 : ℕ) : ℤ) = ((rexp (-(s*θ^2/2)) : ℝ) : ℂ) := by simp [hR]
 rw [hp, hZ.tsum_eq, sum_range_one, e0,
  show ∀ A B G : ℂ, A+G+B-G = A+B from fun A B G => by ring]
 have b1 := tsum_of_norm_bounded hg n1
 have b2 := tsum_of_norm_bounded hg n2
 have b3 := norm_add_le (∑' n : ℕ, R ((n+1 : ℕ) : ℤ)) (∑' n : ℕ, R (-((n : ℤ)+1)))
 rw [show (1-1/3 : ℝ)⁻¹ = 3/2 by norm_num] at b1 b2
 linarith
theorem gauss_tail {s δ : ℝ} {P : ℕ} (hs : 1 ≤ s) (hP : s ≤ P) :
  ∑' k : ℤ, (if (P : ℝ) ≤ |(k : ℝ)-δ| then Real.exp (-((k : ℝ)-δ)^2/(2*s)) else 0)
   ≤ 4*Real.exp (-(P : ℝ)^2/(2*s)) := by
 have hs0 : 0 < s := by linarith
 obtain ⟨h1, h1'⟩ := gauss_tail_right (δ := δ) hs0 hP
 obtain ⟨h2, h2'⟩ := gauss_tail_right (δ := -δ) hs0 hP
 obtain ⟨T, hT⟩ : ∃ T : ℤ → ℝ, T = fun k : ℤ =>
   if (P : ℝ) ≤ (k : ℝ) - -δ then rexp (-((k : ℝ) - -δ)^2/(2*s)) else 0 := ⟨_, rfl⟩
 rw [← hT] at h2 h2'
 have heq : (fun k : ℤ => if (P : ℝ) ≤ |(k : ℝ)-δ| then rexp (-((k : ℝ)-δ)^2/(2*s)) else 0)
   = fun k : ℤ => (if (P : ℝ) ≤ (k : ℝ)-δ then rexp (-((k : ℝ)-δ)^2/(2*s)) else 0)
    + T (-k) := by
  funext k
  have hx : ((-k : ℤ) : ℝ) - -δ = -((k : ℝ)-δ) := by push_cast; ring
  simp only [hT, hx, neg_sq]
  by_cases ha : (P : ℝ) ≤ (k : ℝ)-δ
  ·
   rw [if_pos ha, if_pos (ha.trans (le_abs_self _)), if_neg (by linarith), add_zero]
  ·
   by_cases hb : (P : ℝ) ≤ -((k : ℝ)-δ)
   ·
    rw [if_neg ha, if_pos hb, if_pos (hb.trans (neg_le_abs _)), zero_add]
   ·
    rw [if_neg ha, if_neg hb, if_neg (by rw [le_abs]; tauto), add_zero]
 have h3 : Summable (fun k : ℤ => T (-k)) := h2.comp_injective neg_injective
 rw [heq, Summable.tsum_add h1 h3, tsum_comp_neg]
 linarith
theorem gauss_window {s pos θ : ℝ} {P : ℕ} (hs : 1 ≤ s) (hP : s ≤ P) (hP1 : 1 ≤ P) (hθ : |θ| ≤ Real.pi) :
  ‖(∑ i ∈ range (2*P),
     ((Real.exp (-((⌊pos⌋ : ℝ)-(P-1)+i-pos)^2/(2*s)) / √(2*Real.pi*s) : ℝ) : ℂ)
      * Complex.exp (((θ*((⌊pos⌋ : ℝ)-(P-1)+i-pos) : ℝ) : ℂ)*Complex.I))
    - ((Real.exp (-(s*θ^2/2)) : ℝ) : ℂ)‖
   ≤ 3*Real.exp (-(s*(2*Real.pi - |θ|)^2/2))
    + 4*Real.exp (-(P : ℝ)^2/(2*s)) / √(2*Real.pi*s) := by
 have hs0 : 0 < s := by linarith
 have hr : 0 < √(2*π*s) := Real.sqrt_pos.2 (by positivity)
 obtain ⟨hsum, hG⟩ := gauss_sum (δ := pos) hs hθ
 have hT := gauss_tail (δ := pos) hs hP
 have hTs : Summable (fun k : ℤ =>
   if (P : ℝ) ≤ |(k : ℝ)-pos| then rexp (-((k : ℝ)-pos)^2/(2*s)) else 0) :=
  Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
   (fun k => by split_ifs <;> first | exact le_rfl | positivity) hsum
 obtain ⟨G, hGd⟩ : ∃ G : ℤ → ℂ, G = fun k : ℤ =>
   ((rexp (-((k : ℝ)-pos)^2/(2*s)) / √(2*π*s) : ℝ) : ℂ)
    * cexp (((θ*((k : ℝ)-pos) : ℝ) : ℂ)*I) := ⟨_, rfl⟩
 rw [← hGd] at hG
 have hnorm : ∀ k : ℤ, ‖G k‖ = rexp (-((k : ℝ)-pos)^2/(2*s)) / √(2*π*s) :=
  fun k => by rw [hGd]; exact norm_real_mul_cexp _ (by positivity)
 have hL := (Summable.of_norm_bounded (hsum.div_const _) (fun k => (hnorm k).le)).hasSum
 obtain ⟨W, hWdef⟩ : ∃ W : Finset ℤ,
   W = (range (2*P)).image (fun i : ℕ => ⌊pos⌋ - ((P : ℤ)-1)+(i : ℤ)) := ⟨_, rfl⟩
 have hW : HasSum (fun k : ℤ => if k ∈ W then G k else 0) (∑ k ∈ W, if k ∈ W then G k else 0) :=
  hasSum_sum_of_ne_finset_zero (fun k hk => if_neg hk)
 rw [Finset.sum_congr rfl (fun k hk => if_pos hk)] at hW
 have hb := (hL.sub hW).norm_le_of_bounded (hTs.hasSum.div_const √(2*π*s)) (fun k => by
  by_cases hk : k ∈ W
  ·
   rw [if_pos hk, sub_self, norm_zero]
   split_ifs <;> positivity
  ·
   rw [if_neg hk, sub_zero, hnorm, if_pos]
   by_contra hlt
   rw [not_le, abs_lt] at hlt
   have h1 := Int.floor_le pos
   have h2 := Int.lt_floor_add_one pos
   have h3 : ⌊pos⌋ - (P : ℤ) < k := by rify; linarith
   have h4 : k < ⌊pos⌋ + 1+(P : ℤ) := by rify; linarith
   exact hk (hWdef ▸ Finset.mem_image.2 ⟨(k-(⌊pos⌋ - ((P : ℤ)-1))).toNat,
    mem_range.2 (by omega), by omega⟩))
 have hWsum : ∑ k ∈ W, G k = ∑ i ∈ range (2*P),
   ((rexp (-((⌊pos⌋ : ℝ)-(P-1)+i-pos)^2/(2*s)) / √(2*π*s) : ℝ) : ℂ)
    * cexp (((θ*((⌊pos⌋ : ℝ)-(P-1)+i-pos) : ℝ) : ℂ)*I) := by
  rw [hWdef, Finset.sum_image (fun i _ j _ h => by simpa using h), hGd]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  rfl
 rw [← hWsum]
 have h5 := norm_sub_le_norm_sub_add_norm_sub (∑ k ∈ W, G k) (∑' k : ℤ, G k)
  ((rexp (-(s*θ^2/2)) : ℝ) : ℂ)
 rw [norm_sub_rev (∑ k ∈ W, G k) (∑' k : ℤ, G k)] at h5
 have h6 := div_le_div_of_nonneg_right hT hr.le
 linarith
theorem spread_sum {s M y : ℝ} {P N : ℕ} {c : ℕ → ℂ} {pos : ℕ → ℝ} (hs : 1 ≤ s) (hP : s ≤ P)
  (hP1 : 1 ≤ P) (hM : 0 < M) (hy : 2 * |y| ≤ M) :
  ‖(∑ n ∈ Icc 1 N, c n * ∑ i ∈ range (2*P),
     ((Real.exp (-((⌊pos n⌋ : ℝ)-(P-1)+i-pos n)^2/(2*s)) / √(2*Real.pi*s) : ℝ) : ℂ)
      * Complex.exp (((2*Real.pi*((⌊pos n⌋ : ℝ)-(P-1)+i)*y/M : ℝ) : ℂ)*Complex.I))
    - ((Real.exp (-(s*(2*Real.pi*y/M)^2/2)) : ℝ) : ℂ)
      * ∑ n ∈ Icc 1 N, c n*Complex.exp (((2*Real.pi*pos n*y/M : ℝ) : ℂ)*Complex.I)‖
   ≤ (∑ n ∈ Icc 1 N, ‖c n‖)
     * (3*Real.exp (-(s*(2*Real.pi-2*Real.pi * |y| / M)^2/2))
      + 4*Real.exp (-(P : ℝ)^2/(2*s)) / √(2*Real.pi*s)) := by
 have hπ := Real.pi_pos
 have habs : |2*π*y/M| = 2*π * |y| / M := by
  rw [abs_div, abs_mul, abs_of_pos hM, abs_of_pos (by positivity : (0 : ℝ) < 2*π)]
 have hθ : |2*π*y/M| ≤ π := by
  rw [habs, div_le_iff₀ hM]
  nlinarith
 rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
 refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
 have h := gauss_window (pos := pos n) hs hP hP1 hθ
 rw [habs] at h
 have h' := mul_le_mul_of_nonneg_left h (norm_nonneg (c n*cexp (((2*π*pos n*y/M : ℝ) : ℂ)*I)))
 rw [← norm_mul, norm_mul (c n), Complex.norm_exp_ofReal_mul_I, mul_one] at h'
 refine le_of_eq_of_le (congrArg _ ?_) h'
 rw [mul_sub, mul_comm _ (c n*cexp _)]
 congr 1
 rw [mul_assoc (c n) (cexp _)]
 congr 1
 rw [mul_sum]
 refine sum_congr rfl (fun i _ => ?_)
 rw [mul_left_comm, ← Complex.exp_add]
 congr 2
 push_cast
 ring
end
section
open scoped Real
lemma tbl_rolle4 {g0 g1 g2 g3 g4 : ℝ → ℝ} (d0 : ∀ x, HasDerivAt g0 (g1 x) x)
  (d1 : ∀ x, HasDerivAt g1 (g2 x) x) (d2 : ∀ x, HasDerivAt g2 (g3 x) x)
  (d3 : ∀ x, HasDerivAt g3 (g4 x) x) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
  (z0 : g0 0 = 0) (zt : g0 t = 0) (z1 : g0 1 = 0) (y0 : g1 0 = 0) (y1 : g1 1 = 0) :
  ∃ ξ, g4 ξ = 0 := by
 obtain ⟨c1, a1, b1, e1⟩ := tbl_rolle d0 ht0 z0 zt
 obtain ⟨c2, a2, b2, e2⟩ := tbl_rolle d0 ht1 zt z1
 obtain ⟨p1, -, q1, r1⟩ := tbl_rolle d1 a1 y0 e1
 obtain ⟨p2, s2, q2, r2⟩ := tbl_rolle d1 (b1.trans a2) e1 e2
 obtain ⟨p3, s3, -, r3⟩ := tbl_rolle d1 b2 e2 y1
 obtain ⟨u1, -, v1, w1⟩ := tbl_rolle d2 (q1.trans s2) r1 r2
 obtain ⟨u2, x2, -, w2⟩ := tbl_rolle d2 (q2.trans s3) r2 r3
 obtain ⟨ξ, -, -, h⟩ := tbl_rolle d3 (v1.trans x2) w1 w2
 exact ⟨ξ, h⟩
lemma tbl_hermite {f f1 f2 f3 f4 : ℝ → ℝ} (h0 : ∀ x, HasDerivAt f (f1 x) x)
  (h1 : ∀ x, HasDerivAt f1 (f2 x) x) (h2 : ∀ x, HasDerivAt f2 (f3 x) x)
  (h3 : ∀ x, HasDerivAt f3 (f4 x) x) {M t : ℝ} (hM : ∀ ξ, |f4 ξ| ≤ M) (ht0 : 0 ≤ t)
  (ht1 : t ≤ 1) :
  |f t-((1-t)^3*f 0+3*(1-t)^2*t*(f 0+f1 0/3)
    + 3*(1-t)*t^2*(f 1-f1 1/3)+t^3*f 1)| ≤ M/384 := by
 have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
 rcases eq_or_lt_of_le ht0 with rfl | ht0
 ·
  norm_num; linarith
 rcases eq_or_lt_of_le ht1 with rfl | ht1
 ·
  norm_num; linarith
 have hd : 0 < t^2*(1-t)^2 := mul_pos (pow_pos ht0 2) (pow_pos (sub_pos.mpr ht1) 2)
 obtain ⟨K, hK⟩ : ∃ K : ℝ, K*(t^2*(1-t)^2) = f t-((1-t)^3*f 0
   + 3*(1-t)^2*t*(f 0+f1 0/3)+3*(1-t)*t^2*(f 1-f1 1/3)
   + t^3*f 1) := ⟨_, div_mul_cancel₀ _ hd.ne'⟩
 obtain ⟨ξ, hξ⟩ := tbl_rolle4
  (fun x => (h0 x).fun_sub (tbl_poly (f 0) (f1 0) (-3*f 0-2*f1 0+3*f 1-f1 1+K)
   (2*f 0+f1 0-2*f 1+f1 1-2*K) K x))
  (g2 := fun x => f2 x-(2*(-3*f 0-2*f1 0+3*f 1-f1 1+K)
   + 6*(2*f 0+f1 0-2*f 1+f1 1-2*K)*x+12*K*x^2+0*x^3+0*x^4))
  (g3 := fun x => f3 x-(6*(2*f 0+f1 0-2*f 1+f1 1-2*K)+24*K*x
   + 0*x^2+0*x^3+0*x^4))
  (g4 := fun x => f4 x-24*K)
  (fun x => ((h1 x).fun_sub (tbl_poly3 _ _ _ _ x)).congr_deriv (by ring))
  (fun x => ((h2 x).fun_sub (tbl_poly _ _ _ _ _ x)).congr_deriv (by ring))
  (fun x => ((h3 x).fun_sub (tbl_poly _ _ _ _ _ x)).congr_deriv (by ring))
  ht0 ht1 (by ring) (by linear_combination -hK) (by ring) (by ring) (by ring)
 have hK' : K = f4 ξ/24 := by linarith
 have hw : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
 have hw0 : 0 ≤ t*(1-t) := mul_nonneg ht0.le (sub_pos.mpr ht1).le
 have hq : t^2*(1-t)^2 ≤ 1/16 := by nlinarith [mul_le_mul hw hw hw0 (by norm_num)]
 rw [← hK, hK', abs_mul, abs_div, abs_of_pos hd, Nat.abs_ofNat]
 exact (mul_le_mul (by linarith [hM ξ]) hq hd.le (by positivity)).trans_eq
  (by ring : M/24*(1/16) = M/384)
lemma tbl_he4 {y : ℝ} (hy : 0 ≤ y) : |Real.exp (-y)*(4*y^2-12*y+3)| ≤ 3 := by
 have h := Real.sum_le_exp_of_nonneg hy 4
 simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
 norm_num at h
 have hp := Real.exp_pos y
 rw [Real.exp_neg, inv_mul_eq_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
 constructor
 ·
  nlinarith [sq_nonneg (y-9/11), sq_nonneg y, pow_nonneg hy 3]
 ·
  nlinarith [mul_nonneg hy (sq_nonneg (y-5/2))]
theorem gauss_hermite {s h u₀ t : ℝ} (hs : 0 < s) (hh : 0 ≤ h) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
  |Real.exp (-(u₀-t*h)^2/(2*s))
    - ((1-t)^3*Real.exp (-u₀^2/(2*s))
     + 3*(1-t)^2*t*(Real.exp (-u₀^2/(2*s))*(1+u₀*h/(3*s)))
     + 3*(1-t)*t^2*(Real.exp (-(u₀-h)^2/(2*s))*(1-(u₀-h)*h/(3*s)))
     + t^3*Real.exp (-(u₀-h)^2/(2*s)))|
   ≤ h^4*(3/s^2)/384 := by
 have hs0 := hs.ne'
 have hq : ∀ x : ℝ, HasDerivAt (fun τ : ℝ => u₀-τ*h) (-h) x := fun x => by
  simpa using ((hasDerivAt_id' x).mul_const h).const_sub u₀
 have d0 : ∀ x : ℝ, HasDerivAt (fun τ : ℝ => rexp (-(u₀-τ*h)^2/(2*s)))
   (rexp (-(u₀-x*h)^2/(2*s))*(h*(u₀-x*h)/s)) x := fun x => by
  refine (((hq x).fun_pow 2).fun_neg.div_const (2*s)).exp.congr_deriv ?_
  norm_num
  field_simp
 have key := tbl_hermite d0
  (f2 := fun τ => rexp (-(u₀-τ*h)^2/(2*s))
   * (h^2*(u₀-τ*h)^2/s^2-h^2/s))
  (f3 := fun τ => rexp (-(u₀-τ*h)^2/(2*s))
   * (h^3*(u₀-τ*h)^3/s^3-3*h^3*(u₀-τ*h)/s^2))
  (f4 := fun τ => rexp (-(u₀-τ*h)^2/(2*s))
   * (h^4*((u₀-τ*h)^4/s^4-6*(u₀-τ*h)^2/s^3+3/s^2)))
  (fun x => by
   refine ((d0 x).fun_mul (((hq x).const_mul h).div_const s)).congr_deriv ?_
   field_simp
   ring)
  (fun x => by
   refine ((d0 x).fun_mul (((((hq x).fun_pow 2).const_mul (h^2)).div_const (s^2)).sub_const
    (h^2/s))).congr_deriv ?_
   norm_num
   field_simp
   ring)
  (fun x => by
   refine ((d0 x).fun_mul (((((hq x).fun_pow 3).const_mul (h^3)).div_const (s^3)).fun_sub
    (((hq x).const_mul (3*h^3)).div_const (s^2)))).congr_deriv ?_
   norm_num
   field_simp
   ring)
  (M := h^4*(3/s^2)) (t := t)
  (fun ξ => by
   have hy : 0 ≤ (u₀-ξ*h)^2/(2*s) := by positivity
   have e : rexp (-(u₀-ξ*h)^2/(2*s))
     * (h^4*((u₀-ξ*h)^4/s^4-6*(u₀-ξ*h)^2/s^3+3/s^2))
     = h^4/s^2*(rexp (-((u₀-ξ*h)^2/(2*s)))
      * (4*((u₀-ξ*h)^2/(2*s))^2-12*((u₀-ξ*h)^2/(2*s))+3)) := by
    rw [neg_div]
    field_simp
    ring
   rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h^4/s^2)]
   exact (mul_le_mul_of_nonneg_left (tbl_he4 hy) (by positivity)).trans_eq (by ring))
  ht0 ht1
 simp only [zero_mul, one_mul, sub_zero] at key
 refine (congrArg abs ?_).trans_le key
 ring
end
section
open scoped Real
open Finset
theorem exp_step {F d x : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
  (hd : |(d : ℝ)-2^F*(1-Real.exp (-τ))| ≤ 1) :
  |((x-d*x/2^F : ℕ) : ℝ)-Real.exp (-τ)*x| ≤ 1+(x : ℝ)/2^F := by
 obtain ⟨h1, h2⟩ := ec_div_floor (d*x) (Nat.two_pow_pos F)
 obtain ⟨hd1, hd2⟩ := abs_le.mp hd
 have he := Real.exp_pos (-τ)
 obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (x : ℝ)/2^F := ⟨_, rfl⟩
 have hc0 : 0 ≤ c := by rw [hc]; positivity
 have hxc : (x : ℝ) = c*2^F := by rw [hc]; field_simp
 have hA : ((d*x : ℕ) : ℝ)/((2^F : ℕ) : ℝ) = d*c := by rw [hc]; push_cast; ring
 rw [hA] at h1 h2
 have k1 := mul_le_mul_of_nonneg_left hd2 hc0
 have k2 := mul_le_mul_of_nonneg_left hd1 hc0
 rw [← hc]
 rcases le_total (d*x/2^F) x with hle | hle
 ·
  rw [Nat.cast_sub hle, abs_le, hxc]
  constructor <;> linarith only [h1, h2, k1, k2, hc0]
 ·
  have hq : (x : ℝ) ≤ ((d*x/2^F : ℕ) : ℝ) := mod_cast hle
  rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, zero_sub, abs_neg,
   abs_of_nonneg (by positivity), hxc]
  rw [hxc] at hq
  linarith only [h1, hq, k1, hc0]
theorem exp_steps {F p : ℕ} {x d : ℕ → ℕ} {b : ℕ → Bool} {τ : ℕ → ℝ} (hτ : ∀ i < p, 0 ≤ τ i)
  (hd : ∀ i < p, |(d i : ℝ)-2^F*(1-Real.exp (-τ i))| ≤ 1)
  (hstep : ∀ i < p, x (i+1) = if b i then x i-d i*x i/2^F else x i) :
  |(x p : ℝ)-Real.exp (-∑ i ∈ range p, if b i then τ i else 0)*x 0|
   ≤ p*(1+(x 0 : ℝ)/2^F) := by
 have h2F : (0 : ℝ) < 2^F := by positivity
 have hc0 : (0 : ℝ) ≤ (x 0 : ℝ)/2^F := by positivity
 have key : ∀ q ≤ p, x q ≤ x 0 ∧
   |(x q : ℝ)-rexp (-∑ i ∈ range q, if b i then τ i else 0)*x 0|
    ≤ q*(1+(x 0 : ℝ)/2^F) := by
  intro q
  induction q with
  | zero => intro _; simp
  | succ q ih =>
   intro hq
   obtain ⟨h0, h1⟩ := ih (by omega)
   have hs := hstep q (by omega)
   rw [sum_range_succ]
   push_cast
   cases hb : b q with
   | false =>
    rw [hb] at hs
    simp only [Bool.false_eq_true, if_false, add_zero] at hs ⊢
    rw [hs]
    exact ⟨h0, by linarith only [h1, hc0]⟩
   | true =>
    rw [hb] at hs
    simp only [if_true] at hs ⊢
    have hst := exp_step (x := x q) (hτ q (by omega)) (hd q (by omega))
    rw [← hs] at hst
    have h0' : (x q : ℝ)/2^F ≤ (x 0 : ℝ)/2^F :=
     div_le_div_of_nonneg_right (mod_cast h0) h2F.le
    have e1 := Real.exp_pos (-τ q)
    have e2 : rexp (-τ q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hτ q (by omega)])
    refine ⟨by rw [hs]; exact (Nat.sub_le _ _).trans h0, ?_⟩
    rw [neg_add, Real.exp_add]
    obtain ⟨a1, a2⟩ := abs_le.mp hst
    obtain ⟨b1, b2⟩ := abs_le.mp h1
    have hB : (0 : ℝ) ≤ q*(1+(x 0 : ℝ)/2^F) := by positivity
    rw [abs_le]
    constructor <;> nlinarith only [a1, a2, b1, b2, e1, e2, h0', hB]
 exact (key p le_rfl).2
theorem ec_exp_neg_four {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
  |Real.exp (-t)-(1-t+t^2/2-t^3/6)| ≤ t^4 := by
 have hb := Real.exp_bound (x := -t) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 4)
  (by norm_num)
 rw [abs_neg, abs_of_nonneg h0] at hb
 have e : ∑ m ∈ range 4, (-t)^m/(m.factorial : ℝ) = 1-t+t^2/2-t^3/6 := by
  simp [sum_range_succ, Nat.factorial]
  ring
 rw [e] at hb
 refine hb.trans ?_
 have : 0 ≤ t^4 := by positivity
 norm_num [Nat.factorial]
 linarith only [this]
theorem exp_small {B g : ℕ} (hg : 1 ≤ g) (hB : 3*g ≤ B) :
  |((2^B-2^(B-g)+2^(B-2*g-1)-2^(B-3*g)/6 : ℕ) : ℝ)/2^B
    - Real.exp (-(1/2^g))| ≤ 2/2^B+1/2^(4*g) := by
 obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le' hg
 obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hB
 rw [show 3*(g'+1)+r-(g'+1) = 2*g'+2+r by omega,
  show 3*(g'+1)+r-2*(g'+1)-1 = g'+r by omega,
  show 3*(g'+1)+r-3*(g'+1) = r by omega]
 have hP : (0 : ℝ) < 2^g' := by positivity
 have hR : (0 : ℝ) < 2^r := by positivity
 obtain ⟨q1, q2⟩ := ec_div_floor (2^r) (by norm_num : 0 < 6)
 have l1 : 2^(2*g'+2+r) ≤ 2^(3*(g'+1)+r) :=
  Nat.pow_le_pow_right (by norm_num) (by omega)
 have l2 : 2^r/6 ≤ 2^(3*(g'+1)+r)-2^(2*g'+2+r)+2^(g'+r) :=
  (Nat.div_le_self _ _).trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans
   (Nat.le_add_left _ _))
 rw [Nat.cast_sub l2, Nat.cast_add, Nat.cast_sub l1]
 push_cast at q1 q2 ⊢
 have eT : (2 : ℝ)^(3*(g'+1)+r) = 8*(2^g')^3*2^r := by ring
 have eU : (2 : ℝ)^(g'+1) = 2*2^g' := by ring
 have eV : (2 : ℝ)^(4*(g'+1)) = 16*(2^g')^4 := by ring
 have eA : (2 : ℝ)^(2*g'+2+r) = 4*(2^g')^2*2^r := by ring
 have eB : (2 : ℝ)^(g'+r) = 2^g'*2^r := by ring
 have hP1 : (1 : ℝ) ≤ 2^g' := one_le_pow₀ (by norm_num)
 rw [eT, eU, eV, eA, eB]
 obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = 2^g' := ⟨_, rfl⟩
 obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = 2^r := ⟨_, rfl⟩
 obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((2^r/6 : ℕ) : ℝ) := ⟨_, rfl⟩
 rw [← hPd] at hP hP1 ⊢
 rw [← hRd] at hR q1 q2 ⊢
 rw [← hq] at q1 q2 ⊢
 obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1/(2*P) := ⟨_, rfl⟩
 have ht0 : 0 ≤ t := by rw [ht]; positivity
 have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith only [hP1]
 obtain ⟨b1, b2⟩ := abs_le.mp (ec_exp_neg_four ht0 ht1)
 have hval : (8*P^3*R-4*P^2*R+P*R-q)/(8*P^3*R)
   = 1-t+t^2/2-t^3/6+(R/6-q)/(8*P^3*R) := by
  rw [ht]
  field_simp
  ring
 have hfr1 : 0 ≤ (R/6-q)/(8*P^3*R) := div_nonneg (by linarith only [q1]) (by positivity)
 have hfr2 : (R/6-q)/(8*P^3*R) ≤ 1/(8*P^3*R) :=
  div_le_div_of_nonneg_right (by linarith only [q2]) (by positivity)
 have hr : t^4 = 1/(16*P^4) := by
  rw [ht]
  field_simp
  ring
 have h8 : (0 : ℝ) ≤ 1/(8*P^3*R) := by positivity
 rw [hval, ← ht, ← hr, abs_le, show (2 : ℝ)/(8*P^3*R) = 2*(1/(8*P^3*R)) by ring]
 constructor <;> linarith only [b1, b2, hfr1, hfr2, h8]
theorem ec_sq_step {a e b w δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (he0 : 0 < e) (he1 : e ≤ 1)
  (h : |a-e| ≤ b) (w1 : w ≤ a^2) (w2 : a^2-δ < w) : |w-e^2| ≤ 2*b+δ := by
 obtain ⟨c1, c2⟩ := abs_le.mp h
 have hb : 0 ≤ b := by linarith only [c1, c2]
 have m1 := mul_nonneg (by linarith only [c2] : 0 ≤ b-(a-e)) (by linarith only [ha0, he0] : 0 ≤ a+e)
 have m2 := mul_nonneg (by linarith only [c1] : 0 ≤ b+(a-e)) (by linarith only [ha0, he0] : 0 ≤ a+e)
 have m3 := mul_nonneg hb (by linarith only [ha1, he1] : 0 ≤ 2-(a+e))
 rw [abs_le]
 constructor <;> nlinarith only [m1, m2, m3, w1, w2]
theorem exp_squares {B n : ℕ} {v : ℕ → ℕ} {τ ε : ℝ} (hτ : 0 ≤ τ) (hv : v 0 ≤ 2^B)
  (h0 : |(v 0 : ℝ)/2^B-Real.exp (-τ)| ≤ ε)
  (hstep : ∀ f < n, v (f+1) = v f*v f/2^B) :
  ∀ f ≤ n, |(v f : ℝ)/2^B-Real.exp (-(2^f*τ))| ≤ 2^f*(ε+1/2^B) := by
 have hE : (0 : ℝ) < 2^B := by positivity
 have key : ∀ f ≤ n, v f ≤ 2^B ∧
   |(v f : ℝ)/2^B-rexp (-(2^f*τ))| ≤ 2^f*ε+(2^f-1)*(1/2^B) := by
  intro f
  induction f with
  | zero => intro _; exact ⟨hv, by simpa using h0⟩
  | succ f ih =>
   intro hf
   obtain ⟨h1, h2⟩ := ih (by omega)
   have hs := hstep f (by omega)
   obtain ⟨d1, d2⟩ := ec_div_floor (v f*v f) (Nat.two_pow_pos B)
   rw [← hs] at d1 d2
   push_cast at d1 d2
   have h1' : (v f : ℝ) ≤ 2^B := mod_cast h1
   refine ⟨by rw [hs]; exact Nat.div_le_of_le_mul (Nat.mul_le_mul h1 h1), ?_⟩
   have he : rexp (-(2^(f+1)*τ)) = rexp (-(2^f*τ))^2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
   have e1 : rexp (-(2^f*τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
   have hw : (v f : ℝ)*v f/2^B = ((v f : ℝ)/2^B)^2*2^B := by field_simp
   rw [hw] at d1 d2
   rw [he]
   refine (ec_sq_step (δ := 1/2^B) (by positivity) ((div_le_one hE).mpr h1') (Real.exp_pos _)
    e1 h2 ((div_le_iff₀ hE).mpr d1) ?_).trans_eq (by ring)
   rw [lt_div_iff₀ hE, sub_mul, one_div, inv_mul_cancel₀ hE.ne']
   linarith only [d2]
 intro f hf
 have h : (0 : ℝ) ≤ 1/2^B := by positivity
 exact (key f hf).2.trans (by linarith only [h])
theorem ec_neg_quarter_turn : Complex.exp (((-(Real.pi/2) : ℝ) : ℂ)*Complex.I) = -Complex.I := by
 rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
  Real.cos_pi_div_two, Real.sin_pi_div_two]
 simp
theorem chirp_quarter (k Q : ℕ) (hQ : 8 ∣ Q) (hQ0 : 0 < Q) :
  Complex.exp (((-(Real.pi*((k : ℝ)+Q)^2/(4*Q)) : ℝ) : ℂ)*Complex.I)
   = Complex.exp (((-(Real.pi*(k : ℝ)^2/(4*Q)) : ℝ) : ℂ)*Complex.I)*(-Complex.I)^k := by
 obtain ⟨q, rfl⟩ := hQ
 have hq : (q : ℂ) ≠ 0 := by
  have : q ≠ 0 := by omega
  exact_mod_cast this
 rw [← ec_neg_quarter_turn, ← Complex.exp_nat_mul, ← Complex.exp_add,
  Complex.exp_eq_exp_iff_exists_int]
 refine ⟨-(q : ℤ), ?_⟩
 push_cast
 field_simp
 ring
end
section
open Complex (I)
open scoped Complex
open Finset Lane
theorem step_gen {a b O a' b' x y : ℤ} {κ u : ℂ} {η : ℝ} (hO : 0 < O)
  (ha : |(a' : ℝ)-(a : ℝ)/O| ≤ 1) (hb : |(b' : ℝ)-(b : ℝ)/O| ≤ 1)
  (hκ : -(a : ℂ)+(b : ℂ)*Complex.I = κ*((x : ℂ)+(y : ℂ)*Complex.I))
  (hη : ‖κ/(O : ℂ)-(u-1)‖ ≤ η) :
  ‖(((x-a' : ℤ) : ℂ)+((y+b' : ℤ) : ℂ)*Complex.I)-u*((x : ℂ)+(y : ℂ)*Complex.I)‖
   ≤ 3/2+η * ‖(x : ℂ)+(y : ℂ)*Complex.I‖ := by
 rw [show (((x-a' : ℤ) : ℂ)+((y+b' : ℤ) : ℂ)*I)-u*((x : ℂ)+(y : ℂ)*I)
   = ((((-((a' : ℝ)-(a : ℝ)/O) : ℝ)) : ℂ)+((((b' : ℝ)-(b : ℝ)/O : ℝ)) : ℂ)*I)
    + (κ/(O : ℂ)-(u-1))*((x : ℂ)+(y : ℂ)*I) by
  rw [sub_mul, div_mul_eq_mul_div, ← hκ]; push_cast; ring]
 refine (norm_add_le _ _).trans ?_
 rw [norm_mul]
 linarith only [norm_real_pair_le (by rw [abs_neg]; exact ha) hb,
  mul_le_mul_of_nonneg_right hη (norm_nonneg ((x : ℂ)+(y : ℂ)*I))]
theorem exp_I_taylor (θ : ℝ) :
  ‖Complex.exp ((θ : ℂ)*Complex.I)-1-(θ : ℂ)*Complex.I‖ ≤ θ^(2 : ℕ)/2 := by
 have hd : ∀ t : ℝ, HasDerivAt
   (fun t : ℝ => cexp ((t : ℂ)*((θ : ℂ)*I))-1-(t : ℂ)*((θ : ℂ)*I))
   (cexp ((t : ℂ)*((θ : ℂ)*I))*((θ : ℂ)*I)-(θ : ℂ)*I) t := fun t => by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)*((θ : ℂ)*I)) ((θ : ℂ)*I) t := by
   simpa using (hasDerivAt_id t).ofReal_comp.mul_const ((θ : ℂ)*I)
  exact (h1.cexp.sub_const 1).sub h1
 have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
  (B := fun t => θ^(2 : ℕ)*t^(2 : ℕ)/2) (B' := fun t => θ^(2 : ℕ)*t)
  (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt) (by simp)
  (fun t => by
   simpa [mul_div_assoc, mul_div_cancel_left₀] using
    ((hasDerivAt_pow 2 t).const_mul (θ^(2 : ℕ))).div_const 2)
  (fun t ht => by
   have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t*θ)
   rw [show I*((t*θ : ℝ) : ℂ) = t*(θ*I) by push_cast; ring, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg ht.1] at h1
   rw [← sub_one_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
   have h3 : t * |θ| * |θ| = θ^(2 : ℕ)*t := by rw [mul_assoc, abs_mul_abs_self]; ring
   linarith only [mul_le_mul_of_nonneg_right h1 (abs_nonneg θ), h3]) (Set.right_mem_Icc.mpr zero_le_one)
 simpa using h
theorem rot_step_bound {FS : ℕ} {x y om sm : ℤ} {θ : ℝ}
  (hom : |(om : ℝ)-2^FS*(1-Real.cos θ)| ≤ 1) (hsm : |(sm : ℝ)-2^FS*Real.sin θ| ≤ 1) :
  ‖(((x-(om*x+sm*y)/2^FS : ℤ) : ℂ)+((y+(sm*x-om*y)/2^FS : ℤ) : ℂ)*Complex.I)
    - Complex.exp ((θ : ℂ)*Complex.I)*((x : ℂ)+(y : ℂ)*Complex.I)‖
   ≤ 3/2+2 * ‖(x : ℂ)+(y : ℂ)*Complex.I‖ / 2^FS := by
 have hO : (0 : ℤ) < 2^FS := by positivity
 have hP : (0 : ℝ) < 2^FS := by positivity
 have hκ : -(((om*x+sm*y : ℤ)) : ℂ)+(((sm*x-om*y : ℤ)) : ℂ)*I
   = (-(om : ℂ)+(sm : ℂ)*I)*((x : ℂ)+(y : ℂ)*I) := by
  push_cast
  linear_combination (-(sm : ℂ)*y)*Complex.I_sq
 have hη := norm_real_pair_le (p := -((om : ℝ)-2^FS*(1-Real.cos θ))/2^FS)
  (q := ((sm : ℝ)-2^FS*Real.sin θ)/2^FS) (r := 1/2^FS)
  (by rw [abs_div, abs_neg, abs_of_pos hP]; exact div_le_div_of_nonneg_right hom hP.le)
  (by rw [abs_div, abs_of_pos hP]; exact div_le_div_of_nonneg_right hsm hP.le)
 rw [show ((-((om : ℝ)-2^FS*(1-Real.cos θ))/2^FS : ℝ) : ℂ)
    + ((((sm : ℝ)-2^FS*Real.sin θ)/2^FS : ℝ) : ℂ)*I
   = (-(om : ℂ)+(sm : ℂ)*I)/(((2^FS : ℤ)) : ℂ)-(cexp ((θ : ℂ)*I)-1) by
  rw [Complex.exp_mul_I]; push_cast; field_simp; ring] at hη
 have h := step_gen (x := x) (y := y) hO (ediv_frac (om*x+sm*y) _ hO)
  (ediv_frac (sm*x-om*y) _ hO) hκ hη
 rw [mul_assoc, one_div_mul_eq_div] at h
 rw [mul_div_assoc]
 linarith only [h, div_nonneg (norm_nonneg ((x : ℂ)+(y : ℂ)*I)) hP.le]
theorem low_step_bound {F2 : ℕ} {x y C l : ℤ} {θ : ℝ} :
  ‖(((x-C*(y*l)/2^F2 : ℤ) : ℂ)+((y+C*(x*l)/2^F2 : ℤ) : ℂ)*Complex.I)
    - Complex.exp ((θ : ℂ)*Complex.I)*((x : ℂ)+(y : ℂ)*Complex.I)‖
   ≤ 3/2 + ‖(x : ℂ)+(y : ℂ)*Complex.I‖ * (θ^2/2 + |(C : ℝ)*l/2^F2-θ|) := by
 have hO : (0 : ℤ) < 2^F2 := by positivity
 have hκ : -(((C*(y*l) : ℤ)) : ℂ)+(((C*(x*l) : ℤ)) : ℂ)*I
   = ((C : ℂ)*l*I)*((x : ℂ)+(y : ℂ)*I) := by
  push_cast
  linear_combination (-(C : ℂ)*l*y)*Complex.I_sq
 have hη := (norm_sub_le ((((C : ℝ)*l/2^F2-θ : ℝ) : ℂ)*I)
  (cexp ((θ : ℂ)*I)-1-(θ : ℂ)*I)).trans (add_le_add (le_of_eq (by
   rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs])) (exp_I_taylor θ))
 rw [show ((((C : ℝ)*l/2^F2-θ : ℝ) : ℂ)*I)-(cexp ((θ : ℂ)*I)-1-(θ : ℂ)*I)
   = (C : ℂ)*l*I/(((2^F2 : ℤ)) : ℂ)-(cexp ((θ : ℂ)*I)-1) by push_cast; ring,
  add_comm] at hη
 rw [mul_comm ‖(x : ℂ)+(y : ℂ)*I‖]
 exact step_gen (x := x) (y := y) hO (ediv_frac (C*(y*l)) _ hO) (ediv_frac (C*(x*l)) _ hO) hκ hη
end
section
open Finset
theorem poly_hockey (l j : ℕ) : ∑ i ∈ range j, Nat.choose i l = Nat.choose j (l+1) := by
 induction j with
 | zero => simp
 | succ j ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]
theorem poly_prefix_step {m : ℕ} {a w : ℕ → ℕ} (k n : ℕ)
  (hw : ∀ i, w i ≡ ∑ l ∈ range n, a (k+1+l)*Nat.choose i l [MOD m]) (j : ℕ) :
  (a k + ∑ i ∈ range j, w i)%m = (∑ l ∈ range (n+1), a (k+l)*Nat.choose j l)%m := by
 have h : ∑ i ∈ range j, ∑ l ∈ range n, a (k+1+l)*Nat.choose i l
   = ∑ l ∈ range n, a (k+(l+1))*Nat.choose j (l+1) := by
  rw [sum_comm]
  exact sum_congr rfl fun l _ => by rw [← mul_sum, poly_hockey, add_assoc, add_comm 1 l]
 rw [sum_range_succ', ← h, add_comm (a k), add_zero, Nat.choose_zero_right, mul_one]
 exact (Nat.ModEq.sum fun i _ => hw i).add_right (a k)
theorem prefix_poly {m : ℕ} {a : ℕ → ℕ} {v : ℕ → ℕ → ℕ}
  (h4 : ∀ j, v 4 j = a 4)
  (hk : ∀ k < 4, ∀ j, v k j = (a k + ∑ i ∈ range j, v (k+1) i)%m) :
  ∀ j, v 0 j = (∑ k ∈ range 5, a k*Nat.choose j k)%m := by
 have s : ∀ k < 4, ∀ n, (∀ i, v (k+1) i ≡ ∑ l ∈ range n, a (k+1+l)*Nat.choose i l [MOD m]) →
   ∀ j, v k j = (∑ l ∈ range (n+1), a (k+l)*Nat.choose j l)%m :=
  fun k h n hw j => (hk k h j).trans (poly_prefix_step k n hw j)
 have e : ∀ {x y : ℕ}, x = y%m → x ≡ y [MOD m] := fun h => h ▸ Nat.mod_modEq _ _
 have h3 := s 3 (by norm_num) 1 fun i => by simp [h4, Nat.ModEq.refl]
 have h2 := s 2 (by norm_num) 2 fun i => e (h3 i)
 have h1 := s 1 (by norm_num) 3 fun i => e (h2 i)
 intro j
 simpa using s 0 (by norm_num) 4 (fun i => e (h1 i)) j
theorem newton_quartic (e : ℕ → ℤ) (h : ℤ) (j : ℕ) :
  ∑ r ∈ range 5, e r*((j : ℤ)-h)^r
   = ∑ k ∈ range 5, (Nat.choose j k : ℤ)
     * ∑ i ∈ range (k+1), (-1)^(k-i)*(Nat.choose k i : ℤ) * ∑ r ∈ range 5, e r*((i : ℤ)-h)^r := by
 have hz : ∀ k, 5 ≤ k → (fwdDiff (1 : ℤ))^[k] (fun x : ℤ => ∑ r ∈ range 5, e r*x^r) = 0 := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply, fwdDiff_iter_sum_mul_pow_eq_zero]
  ext y
  simp [fwdDiff_iter_eq_sum_shift]
 have hN := shift_eq_sum_fwdDiff_iter (1 : ℤ) (fun x : ℤ => ∑ r ∈ range 5, e r*x^r) j (-h)
 have h1 : ∑ k ∈ range (j+1),
    j.choose k • (fwdDiff (1 : ℤ))^[k] (fun x : ℤ => ∑ r ∈ range 5, e r*x^r) (-h)
   = ∑ k ∈ range 5,
    j.choose k • (fwdDiff (1 : ℤ))^[k] (fun x : ℤ => ∑ r ∈ range 5, e r*x^r) (-h) := by
  rw [sum_subset (range_mono (Nat.le_add_right (j+1) 5)) fun k _ hk => by
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk), zero_smul],
   ← sum_subset (range_mono (Nat.le_add_left 5 (j+1))) fun k _ hk => by
    rw [hz k (by simpa using hk), Pi.zero_apply, smul_zero]]
 rw [h1] at hN
 simp only [fwdDiff_iter_eq_sum_shift, smul_eq_mul, mul_one, nsmul_eq_mul, neg_add_eq_sub] at hN
 exact hN
theorem poly_lanes_close {SC PB m : ℕ} (hPB : PB ≤ SC) {D : ℕ → ℤ} (j : ℕ) :
  ∃ z : ℤ, |(((∑ k ∈ range m, (D k%2^SC/2^(SC-PB)).toNat*Nat.choose j k)%2^PB : ℕ) : ℝ)/2^PB
    + z-(((∑ k ∈ range m, (Nat.choose j k : ℤ)*D k : ℤ) : ℝ))/2^SC|
   ≤ (∑ k ∈ range m, (Nat.choose j k : ℝ))/2^PB := by
 obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ k ∈ range m, (D k%2^SC/2^(SC-PB)).toNat*Nat.choose j k :=
  ⟨_, rfl⟩
 obtain ⟨S, hS⟩ : ∃ S : ℤ, S = ∑ k ∈ range m, (Nat.choose j k : ℤ)*(D k%2^SC%2^(SC-PB)) :=
  ⟨_, rfl⟩
 have hq : (0 : ℤ) < 2^(SC-PB) := by positivity
 have hB : ∑ k ∈ range m, (Nat.choose j k : ℤ)*D k
   = 2^SC * ∑ k ∈ range m, (Nat.choose j k : ℤ)*(D k/2^SC)+2^(SC-PB)*(N : ℤ)+S := by
  rw [hN, hS]
  push_cast
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg (Int.emod_nonneg _ (by positivity)) hq.le)]
  linear_combination (Nat.choose j k : ℤ)*(-(Int.mul_ediv_add_emod (D k) (2^SC))
   - Int.mul_ediv_add_emod (D k%2^SC) (2^(SC-PB)))
 have hS0 : 0 ≤ S := hS ▸ sum_nonneg fun k _ =>
  mul_nonneg (Int.natCast_nonneg _) (Int.emod_nonneg _ hq.ne')
 have hS1 : S ≤ 2^(SC-PB) * ∑ k ∈ range m, (Nat.choose j k : ℤ) := by
  rw [hS, mul_sum]
  exact sum_le_sum fun k _ => by
   rw [mul_comm]
   exact mul_le_mul_of_nonneg_right (Int.emod_lt_of_pos _ hq).le (Int.natCast_nonneg _)
 rw [← hN, hB]
 have hNd := Nat.div_add_mod N (2^PB)
 generalize N/2^PB = n1 at hNd
 generalize N%2^PB = n0 at hNd ⊢
 generalize ∑ k ∈ range m, (Nat.choose j k : ℤ)*(D k/2^SC) = Z
 refine ⟨n1+Z, ?_⟩
 have hP : (0 : ℝ) < 2^PB := by positivity
 have hQ : (0 : ℝ) < 2^(SC-PB) := by positivity
 have hSC : (2 : ℝ)^SC = 2^PB*2^(SC-PB) := by rw [← pow_add, Nat.add_sub_cancel' hPB]
 have hNd' : (N : ℝ) = 2^PB*n1+n0 := mod_cast hNd.symm
 have hS0' : (0 : ℝ) ≤ S := mod_cast hS0
 have hS1' : (S : ℝ) ≤ 2^(SC-PB) * ∑ k ∈ range m, (Nat.choose j k : ℝ) := mod_cast hS1
 have key : (n0 : ℝ)/2^PB+((n1+Z : ℤ) : ℝ)
   - ((2^SC*Z+2^(SC-PB)*(N : ℤ)+S : ℤ) : ℝ)/2^SC = -(S/2^SC) := by
  push_cast
  rw [hNd', hSC]
  field_simp
  ring
 rw [key, abs_neg, abs_of_nonneg (by positivity), hSC, div_le_div_iff₀ (by positivity) hP]
 nlinarith only [hS1', hP, hQ, mul_le_mul_of_nonneg_left hS1' hP.le]
end
section
open scoped Real
open Set
lemma ph_abs_int {g g' : ℝ → ℝ} {tc X b : ℝ} {n : ℕ}
  (hd : ∀ x ∈ uIcc tc X, HasDerivAt g (g' x) x) (h0 : g tc = 0)
  (hb : ∀ x ∈ uIcc tc X, |g' x| ≤ b * |x-tc| ^ n) :
  ∀ x ∈ uIcc tc X, |g x| ≤ b/((n : ℝ)+1) * |x-tc| ^ (n+1) := by
 intro x hx
 have hm : ∀ s ∈ Icc (0 : ℝ) 1, tc+s*(x-tc) ∈ uIcc tc X := fun s hs =>
  uIcc_subset_uIcc left_mem_uIcc hx ((convex_uIcc tc x).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hs)
 have hφ : ∀ s ∈ Icc (0 : ℝ) 1,
   HasDerivAt (fun s => g (tc+s*(x-tc))) (g' (tc+s*(x-tc))*(x-tc)) s := fun s hs =>
  (hd _ (hm s hs)).comp s (by simpa using ((hasDerivAt_id' s).mul_const (x-tc)).const_add tc)
 have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
  (B := fun s => b/((n : ℝ)+1) * |x-tc| ^ (n+1)*s^(n+1))
  (B' := fun s => b * |x-tc| ^ (n+1)*s^n)
  (fun s hs => (hφ s hs).continuousAt.continuousWithinAt)
  (fun s hs => (hφ s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [h0])
  (fun s => ((hasDerivAt_pow (n+1) s).const_mul _).congr_deriv (by push_cast; field_simp))
  (fun s hs => by
   have := hb _ (hm s (Ico_subset_Icc_self hs))
   rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1, mul_pow] at this
   rw [Real.norm_eq_abs, abs_mul]
   exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans_eq (by ring)) (right_mem_Icc.2 zero_le_one)
 simpa using h
lemma ph_tay (a0 a1 a2 a3 a4 tc x : ℝ) :
  HasDerivAt (fun y : ℝ => a0+a1*(y-tc)+a2*(y-tc)^2/2+a3*(y-tc)^3/6
    + a4*(y-tc)^4/24)
   (a1+a2*(x-tc)+a3*(x-tc)^2/2+a4*(x-tc)^3/6+0*(x-tc)^4/24)
   x := by
 have h : HasDerivAt (fun y : ℝ => y-tc) 1 x := (hasDerivAt_id' x).sub_const tc
 have := ((((hasDerivAt_const x a0).add (h.const_mul a1)).add
  (((h.fun_pow 2).const_mul a2).div_const 2)).add
  (((h.fun_pow 3).const_mul a3).div_const 6)).add (((h.fun_pow 4).const_mul a4).div_const 24)
 exact this.congr_deriv (by push_cast; ring)
lemma ph_taylor5 {f0 f1 f2 f3 f4 f5 : ℝ → ℝ} {T tc t K : ℝ}
  (hd0 : ∀ x, T ≤ x → HasDerivAt f0 (f1 x) x) (hd1 : ∀ x, T ≤ x → HasDerivAt f1 (f2 x) x)
  (hd2 : ∀ x, T ≤ x → HasDerivAt f2 (f3 x) x) (hd3 : ∀ x, T ≤ x → HasDerivAt f3 (f4 x) x)
  (hd4 : ∀ x, T ≤ x → HasDerivAt f4 (f5 x) x) (hb : ∀ x, T ≤ x → |f5 x| ≤ K)
  (htc : T ≤ tc) (ht : T ≤ t) :
  |f0 t-(f0 tc+f1 tc*(t-tc)+f2 tc*(t-tc)^2/2+f3 tc*(t-tc)^3/6
   + f4 tc*(t-tc)^4/24)| ≤ |t-tc| ^ 5*(K/120) := by
 have hT : ∀ x ∈ uIcc tc t, T ≤ x := fun x hx => (le_min htc ht).trans hx.1
 have L4 := ph_abs_int (n := 0) (b := K)
  (fun x hx => (hd4 x (hT x hx)).sub (ph_tay (f4 tc) 0 0 0 0 tc x)) (by simp)
  (fun x hx => by simpa using hb x (hT x hx))
 have L3 := ph_abs_int
  (fun x hx => (hd3 x (hT x hx)).sub (ph_tay (f3 tc) (f4 tc) 0 0 0 tc x)) (by simp) L4
 have L2 := ph_abs_int
  (fun x hx => (hd2 x (hT x hx)).sub (ph_tay (f2 tc) (f3 tc) (f4 tc) 0 0 tc x)) (by simp) L3
 have L1 := ph_abs_int
  (fun x hx => (hd1 x (hT x hx)).sub (ph_tay (f1 tc) (f2 tc) (f3 tc) (f4 tc) 0 tc x))
  (by simp) L2
 have L0 := ph_abs_int
  (fun x hx => (hd0 x (hT x hx)).sub (ph_tay (f0 tc) (f1 tc) (f2 tc) (f3 tc) (f4 tc) tc x))
  (by simp) L1 t right_mem_uIcc
 refine L0.trans (le_of_eq ?_)
 push_cast
 ring
lemma ph_inv (c : ℝ) (hc : c ≠ 0) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
  HasDerivAt (fun y : ℝ => 1/(c*y^(k+1))) (-(((k : ℝ)+1)/(c*x^(k+2)))) x := by
 have h := (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_pow (k+1) x).const_mul c)
  (mul_ne_zero hc (pow_ne_zero _ hx))
 exact h.congr_deriv (by
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp
  ring)
lemma ph_inv1 (c : ℝ) (hc : c ≠ 0) {x : ℝ} (hx : x ≠ 0) :
  HasDerivAt (fun y : ℝ => 1/(c*y)) (-(1/(c*x^2))) x := by
 have h := (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).const_mul c) (mul_ne_zero hc hx)
 exact h.congr_deriv (by field_simp; ring)
theorem phase_quartic_abs {T₀ tc t : ℝ} (hT : 0 < T₀) (htc : T₀ ≤ tc) (ht : T₀ ≤ t) :
  |(t/2*Real.log (t/(2*Real.pi))-t/2-Real.pi/8+1/(48*t))
    - ((tc/2*Real.log (tc/(2*Real.pi))-tc/2-Real.pi/8+1/(48*tc))
     + (1/2*Real.log (tc/(2*Real.pi))-1/(48*tc^2))*(t-tc)
     + (1/(2*tc)+1/(24*tc^3))*(t-tc)^2/2
     + (-(1/(2*tc^2))-1/(8*tc^4))*(t-tc)^3/6
     + (1/tc^3+1/(2*tc^5))*(t-tc)^4/24)|
   ≤ |t-tc| ^ 5*(1/(40*T₀^4)+1/(48*T₀^6)) := by
 have hpi : (2*π) ≠ 0 := by positivity
 have hl : ∀ x : ℝ, 0 < x →
   HasDerivAt (fun x : ℝ => Real.log (x/(2*π))) (1/(2*π)/(x/(2*π))) x :=
  fun x hx => ((hasDerivAt_id' x).div_const (2*π)).log (by positivity)
 have h := ph_taylor5 (T := T₀) (tc := tc) (t := t) (K := 3/T₀^4+5/(2*T₀^6))
  (f0 := fun x : ℝ => x/2*Real.log (x/(2*π))-x/2-π/8+1/(48*x))
  (f1 := fun x : ℝ => 1/2*Real.log (x/(2*π))-1/(48*x^2))
  (f2 := fun x : ℝ => 1/(2*x)+1/(24*x^3))
  (f3 := fun x : ℝ => -(1/(2*x^2))-1/(8*x^4))
  (f4 := fun x : ℝ => 1/x^3+1/(2*x^5))
  (f5 := fun x : ℝ => -(3/x^4)-5/(2*x^6))
  (fun x hx => by
   have hx0 : 0 < x := hT.trans_le hx
   have ha : HasDerivAt (fun x : ℝ => x/2) (1/2) x := (hasDerivAt_id' x).div_const 2
   exact ((((ha.mul (hl x hx0)).sub ha).sub_const (π/8)).add
    (ph_inv1 48 (by norm_num) hx0.ne')).congr_deriv (by field_simp; ring))
  (fun x hx => by
   have hx0 : 0 < x := hT.trans_le hx
   exact (((hl x hx0).const_mul (1/2)).sub (ph_inv 48 (by norm_num) 1 hx0.ne')).congr_deriv
    (by push_cast; field_simp; ring))
  (fun x hx => by
   have hx0 : 0 < x := hT.trans_le hx
   exact ((ph_inv1 2 (by norm_num) hx0.ne').add (ph_inv 24 (by norm_num) 2 hx0.ne')).congr_deriv
    (by push_cast; field_simp; ring))
  (fun x hx => by
   have hx0 : 0 < x := hT.trans_le hx
   exact ((ph_inv 2 (by norm_num) 1 hx0.ne').neg.sub (ph_inv 8 (by norm_num) 3 hx0.ne')).congr_deriv
    (by push_cast; field_simp; ring))
  (fun x hx => by
   have hx0 : 0 < x := hT.trans_le hx
   exact (((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_pow 3 x) (pow_ne_zero _ hx0.ne')).add
    (ph_inv 2 (by norm_num) 4 hx0.ne')).congr_deriv (by push_cast; field_simp; ring))
  (fun x hx => by
   have hx0 : 0 < x := hT.trans_le hx
   have h4 : 3/x^4 ≤ 3/T₀^4 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hT.le hx 4)
   have h6 : 5/(2*x^6) ≤ 5/(2*T₀^6) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
     (by linarith only [pow_le_pow_left₀ hT.le hx 6])
   have p4 : 0 < 3/x^4 := by positivity
   have p6 : 0 < 5/(2*x^6) := by positivity
   rw [abs_le]
   constructor <;> linarith only [h4, h6, p4, p6])
  htc ht
 refine h.trans (le_of_eq ?_)
 field_simp
 ring
theorem phase_quartic_block {tc H y c₂ c₃ c₄ D : ℝ} (hH : 0 < H) (hD : 0 < tc-D) (hy : |y| * H ≤ D)
  (hc₂ : c₂ = (1/(2*tc)+1/(24*tc^3))*H^2/2)
  (hc₃ : c₃ = (1/(2*tc^2)+1/(8*tc^4))*H^3/6)
  (hc₄ : c₄ = (1/tc^3+1/(2*tc^5))*H^4/24) :
  |((tc+y*H)/2*Real.log ((tc+y*H)/(2*Real.pi))-(tc+y*H)/2-Real.pi/8
     + 1/(48*(tc+y*H)))
    - ((tc/2*Real.log (tc/(2*Real.pi))-tc/2-Real.pi/8+1/(48*tc))
     + (1/2*Real.log (tc/(2*Real.pi))-1/(48*tc^2))*H*y
     + c₂*y^2-c₃*y^3+c₄*y^4)|
   ≤ D^5*(1/(40*(tc-D)^4)+1/(48*(tc-D)^6)) := by
 have hyH : |y*H| ≤ D := by rwa [abs_mul, abs_of_pos hH]
 have hD0 : 0 ≤ D := (abs_nonneg _).trans hyH
 have h := phase_quartic_abs (tc := tc) (t := tc+y*H) hD (by linarith only [hD0])
  (by linarith only [neg_le_of_abs_le hyH])
 refine (le_of_eq (congrArg abs ?_)).trans (h.trans ?_)
 ·
  rw [hc₂, hc₃, hc₄]
  ring
 ·
  rw [show tc+y*H-tc = y*H by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hyH 5) (by positivity)
end
end Front

-- Front end, assembly: the model of the spreading and the weights' sum.
namespace FrontAsm
open Finset
theorem md_Icc {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
  ∑ n ∈ Icc 1 N, f n = ∑ i ∈ range N, f (i+1) := by
 induction N with
 | zero => simp
 | succ N ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]
theorem md_win {α : Type*} [AddCommMonoid α] (g : ℕ → α) {f w MB : ℕ} (h : f+w ≤ MB) :
  ∑ l ∈ range MB, (if f ≤ l ∧ l < f+w then g l else 0) = ∑ k ∈ range w, g (f+k) := by
 rw [← sum_filter, show (range MB).filter (fun l => f ≤ l ∧ l < f+w) = Ico f (f+w) by
  ext l; simp; omega, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
section
variable {gw : ℝ → ℝ → ℝ}
 (gw_def : ∀ s u : ℝ, gw s u = Real.exp (-u^2/(2*s)) / √(2*Real.pi*s))
include gw_def in
theorem spread_model {P N MB KM : ℕ} {s : ℝ} {c : ℕ → ℂ} {pos : ℕ → ℕ} (y : ℤ) (hs : 1 ≤ s) (hP : s ≤ P)
  (hP1 : 1 ≤ P) (hMB : ∀ i < N, pos i/2^32+2*P ≤ MB) (hy : 2 * |y| ≤ 2^KM) :
  ‖(∑ l ∈ range MB, (∑ i ∈ range N, if pos i/2^32 ≤ l ∧ l < pos i/2^32+2*P
      then c i*(gw s ((l : ℝ)-((P : ℝ)-1)-(pos i : ℝ)/2^32) : ℂ) else 0)
     * Complex.exp (((2*Real.pi*((l : ℝ)-((P : ℝ)-1))*y/2^KM : ℝ) : ℂ)*Complex.I))
    - ((Real.exp (-(s*(2*Real.pi*y/2^KM)^2/2)) : ℝ) : ℂ)
      * ∑ i ∈ range N, c i
       * Complex.exp (((2*Real.pi*((pos i : ℝ)/2^32)*y/2^KM : ℝ) : ℂ)*Complex.I)‖
   ≤ (∑ i ∈ range N, ‖c i‖)
     * (3*Real.exp (-(s*(2*Real.pi-2*Real.pi * |(y : ℝ)| / 2^KM)^2/2))
      + 4*Real.exp (-(P : ℝ)^2/(2*s)) / √(2*Real.pi*s)) := by
 have h := Front.spread_sum (s := s) (M := 2^KM) (y := y) (P := P) (N := N) (c := fun n => c (n-1))
  (pos := fun n => (pos (n-1) : ℝ)/2^32) hs hP hP1 (by positivity) (by exact_mod_cast hy)
 have hfl : ∀ i, ⌊(pos i : ℝ)/2^32⌋ = ((pos i/2^32 : ℕ) : ℤ) := fun i => by
  rw [← Int.natCast_floor_eq_floor (by positivity), ← Nat.floor_div_eq_div (K := ℝ)]
  norm_num
 simp only [md_Icc, Nat.add_sub_cancel, hfl, Int.cast_natCast] at h
 refine (le_of_eq ?_).trans h
 congr 2
 simp only [sum_mul, ite_mul, zero_mul]
 rw [sum_comm]
 refine sum_congr rfl fun i hi => ?_
 rw [md_win _ (hMB i (mem_range.mp hi)), mul_sum]
 refine sum_congr rfl fun k _ => ?_
 rw [gw_def, mul_assoc, Nat.cast_add, add_sub_right_comm]
include gw_def in
theorem weights_sum_le (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) :
  ∑ j ∈ range 22, gw (23/10) ((j : ℝ)-10-δ) ≤ 1+1/1000 := by
 have h := Front.gauss_window (s := 23/10) (pos := δ) (θ := 0) (P := 11) (by norm_num) (by norm_num)
  (by norm_num) (by simp [Real.pi_pos.le])
 have e : ∀ i : ℕ, (⌊δ⌋ : ℝ)-(((11 : ℕ) : ℝ)-1)+i-δ = i-10-δ := fun i => by
  rw [Int.floor_eq_zero_iff.2 ⟨h0, h1⟩]; push_cast; ring
 simp only [e, ← gw_def, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
  ← Complex.ofReal_sum] at h
 have h2 := (Complex.abs_re_le_norm _).trans h
 rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h2
 have k : ∀ x : ℝ, 13 ≤ x → Real.exp (-x) ≤ 1/8192 := fun x hx => by
  have := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp 1) 13
  rw [← Real.exp_nat_mul] at this
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num)
   (le_trans (by norm_num at this ⊢; linarith) (Real.exp_le_exp.2 hx))
 have hp := Real.pi_gt_three
 refine (sub_le_iff_le_add.1 (abs_le.1 h2).2).trans ?_
 calc
  _ ≤ 3*(1/8192 : ℝ)+4*(1/8192)/1+1 := by
    gcongr
    ·
     exact k _ (by rw [abs_zero]; nlinarith)
    ·
     rw [neg_div]; exact k _ (by norm_num)
    ·
     exact Real.one_le_sqrt.2 (by linarith)
    ·
     norm_num
  _ ≤ _ := by norm_num
end
end FrontAsm

-- Front end, analytic half: the frequency sum.
namespace FrontAsm
open Finset
theorem sum_reach {N MB n : ℕ} {p : ℕ → ℕ} (F : ℕ → ℕ → ℝ) (hp : ∀ i < N, p i+n ≤ MB) :
   ∑ l ∈ range MB, ∑ i ∈ range N, (if p i ≤ l ∧ l < p i+n then F i (l-p i) else 0)
    = ∑ i ∈ range N, ∑ j ∈ range n, F i j := by
 rw[sum_comm]
 exact sum_congr rfl fun i hi=>(md_win (fun l=>F i (l-p i)) (hp i (mem_range.mp hi))).trans
  (sum_congr rfl fun k _=>by rw[Nat.add_sub_cancel_left])
theorem fs_arg {pos l:ℕ} (h:pos/2^32≤ l) :
  (l:ℝ)-(((11:ℕ):ℝ)-1)-(pos:ℝ)/2^32
   = ((l-pos/2^32:ℕ):ℝ)-10-((pos%2^32:ℕ):ℝ)/2^32:=by
 have e:(pos:ℝ)=2^32*((pos/2^32:ℕ):ℝ)+((pos%2^32:ℕ):ℝ):=by
  exact_mod_cast (Nat.div_add_mod pos (2^32)).symm
 rw[Nat.cast_sub h,e]
 push_cast
 ring
theorem fs_reach {N MB:ℕ} {pos:ℕ→ ℕ} (φ:ℕ→ ℝ→ ℝ) (hMB:∀ i< N,pos i/2^32+22≤ MB) :
  ∑ l∈ range MB,∑ i∈ range N,(if pos i/2^32≤ l∧ l< pos i/2^32+2*11
    then φ i ((l:ℝ)-(((11:ℕ):ℝ)-1)-(pos i:ℝ)/2^32) else 0)
   = ∑ i∈ range N,∑ j∈ range 22,φ i ((j:ℝ)-10-((pos i%2^32:ℕ):ℝ)/2^32):=
 (sum_congr rfl fun l _=>sum_congr rfl fun i _=>by
  split_ifs with h
  ·rw[fs_arg h.1]
  ·rfl).trans
 (sum_reach (fun i j=>φ i ((j:ℝ)-10-((pos i%2^32:ℕ):ℝ)/2^32)) hMB)
section
variable {gw : ℝ → ℝ → ℝ}
 (gw_def : ∀ s u : ℝ, gw s u = Real.exp (-u^2/(2*s)) / √(2*Real.pi*s))
include gw_def
theorem fs_w (pos:ℕ) :
  ∑ j∈ range 22,gw (23/10) ((j:ℝ)-10-((pos%2^32:ℕ):ℝ)/2^32)≤1+1/1000:=
 weights_sum_le gw_def _ (by positivity)
  ((div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.mod_lt pos (by positivity)))
theorem freq_norm_sum {N MB : ℕ} {c : ℕ → ℂ} {pos : ℕ → ℕ} (hMB : ∀ i < N, pos i/2^32+22 ≤ MB) :
   ∑ l ∈ range MB, ‖∑ i ∈ range N, if pos i/2^32 ≤ l ∧ l < pos i/2^32+2*11
     then c i*(gw (23/10) ((l : ℝ)-(((11 : ℕ) : ℝ)-1)-(pos i : ℝ)/2^32) : ℂ) else 0‖
    ≤ (1+1/1000) * ∑ i ∈ range N, ‖c i‖ := by
 refine (sum_le_sum fun l _=>(norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _=>?_))).trans
  ((fs_reach (fun i u=>‖c i‖*gw (23/10) u) hMB).le.trans ?_)
 ·split_ifs
  ·rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by rw[gw_def];positivity)]
  ·rw[norm_zero]
 ·rw[mul_sum]
  refine sum_le_sum fun i _=>?_
  rw[←mul_sum,mul_comm]
  exact mul_le_mul_of_nonneg_right (fs_w gw_def _) (norm_nonneg _)
theorem freq_err_sum {N MB : ℕ} {c : ℕ → ℂ} {pos : ℕ → ℕ} {eW : ℝ} (heW : 0 ≤ eW)
    (hMB : ∀ i < N, pos i/2^32+22 ≤ MB) :
    ∑ l ∈ range MB, ∑ i ∈ range N, (if pos i/2^32 ≤ l ∧ l < pos i/2^32+2*11
      then ‖c i‖ * 2^40*eW
       + 15/2*(2^40*gw (23/10) ((l : ℝ)-(((11 : ℕ) : ℝ)-1)-(pos i : ℝ)/2^32)+eW)
      else 0)
     ≤ 22*2^40*eW * ∑ i ∈ range N, ‖c i‖ + N*(15/2*(2^40*(1+1/1000)+22*eW)) := by
 refine ((fs_reach (fun i u=>‖c i‖*2^40*eW+15/2*(2^40*gw (23/10) u+eW)) hMB).le.trans
  (sum_le_sum fun i _=>?_:_≤ ∑ i∈ range N,
   (22*2^40*eW*‖c i‖+15/2*(2^40*(1+1/1000)+22*eW)))).trans (le_of_eq ?_)
 ·simp only[sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]
  have:=fs_w gw_def (pos i)
  push_cast
  linarith only[this]
 ·rw[sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
end
end FrontAsm

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.H4 := by
  intro h1 h2 h3 h4
  exact (OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.prs_concat (OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.prs_concat (OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.prs_concat h1 h2) h3) h4)

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2_H4_R1
