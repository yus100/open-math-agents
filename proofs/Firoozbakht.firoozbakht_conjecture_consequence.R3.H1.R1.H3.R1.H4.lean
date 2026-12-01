import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H3_R1
import Mathlib

-- Step Firoozbakht.firoozbakht_conjecture_consequence.R3.H1.R1.H3.R1.H4 (TAIL): the sign data on the window from 15000000
-- to 15000040. 95 sample points on the grid 1/256 (the point 15000000 and one point after each of the 94 zeros in the
-- window), at each of which the first Riemann-Siegel approximant (1545 terms and the correction term) exceeds
-- 5 t^(-3/4) with the sign (-1)^(32672085 + i); and the rational sum of 15000040 - tau i is at least 1852.
-- Method: certified fixed-point arithmetic evaluated by the kernel. The fixed part of a point (theta, the correction
-- term, the margin) uses integer balls at scale 2^64; the main sum uses natural numbers, with phases in turns at scale
-- 2^96 from a checked table of -log n/(2 pi 1024) and a cosine at scale 2^48. The sample points were located by a
-- floating-point survey; nothing in the proof depends on it.


/-! Fixed-point real balls at an integer scale `S`, with kernel-computable operations and
soundness lemmas against Mathlib's real functions. -/

namespace Fx

/-- A real ball in fixed point: centre `c` and radius `r`, both in units of `1/S`. -/
structure Ball where
  c : ℤ
  r : ℤ
deriving DecidableEq

/-- `x` lies in the ball `b` at scale `S`: `|x * S - c| ≤ r`. -/
def Valid (S : ℤ) (b : Ball) (x : ℝ) : Prop := |x * (S : ℝ) - (b.c : ℝ)| ≤ (b.r : ℝ)

theorem Valid.lower {S : ℤ} {b : Ball} {x : ℝ} (h : Valid S b x) :
    ((b.c - b.r : ℤ) : ℝ) ≤ x * S := by
  have := (abs_le.mp h).1
  push_cast
  linarith

theorem Valid.upper {S : ℤ} {b : Ball} {x : ℝ} (h : Valid S b x) :
    x * S ≤ ((b.c + b.r : ℤ) : ℝ) := by
  have := (abs_le.mp h).2
  push_cast
  linarith

theorem Valid.r_nonneg {S : ℤ} {b : Ball} {x : ℝ} (h : Valid S b x) : 0 ≤ b.r := by
  have : (0 : ℝ) ≤ b.r := (abs_nonneg _).trans h
  exact_mod_cast this

theorem valid_of_bounds {S : ℤ} {b : Ball} {x : ℝ} (h1 : ((b.c - b.r : ℤ) : ℝ) ≤ x * S)
    (h2 : x * S ≤ ((b.c + b.r : ℤ) : ℝ)) : Valid S b x := by
  push_cast at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Floor division of integers, seen in the reals. -/
theorem ediv_le (a d : ℤ) (hd : 0 < d) : ((a / d : ℤ) : ℝ) ≤ (a : ℝ) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  exact_mod_cast Int.ediv_mul_le a hd.ne'

theorem lt_ediv_add_one (a d : ℤ) (hd : 0 < d) : (a : ℝ) / d < ((a / d : ℤ) : ℝ) + 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_lt_iff₀ hd']
  exact_mod_cast Int.lt_ediv_add_one_mul_self a hd

/-- The ball spanned by two integer bounds. -/
def ofBounds (lo hi : ℤ) : Ball := ⟨(lo + hi) / 2, (hi - lo) / 2 + 1⟩

theorem ofBounds_valid {S lo hi : ℤ} {x : ℝ} (h1 : (lo : ℝ) ≤ x * S) (h2 : x * S ≤ (hi : ℝ)) :
    Valid S (ofBounds lo hi) x := by
  have e1 : (lo + hi) / 2 - ((hi - lo) / 2 + 1) ≤ lo := by omega
  have e2 : hi ≤ (lo + hi) / 2 + ((hi - lo) / 2 + 1) := by omega
  have e1' : (((lo + hi) / 2 - ((hi - lo) / 2 + 1) : ℤ) : ℝ) ≤ lo := by exact_mod_cast e1
  have e2' : (hi : ℝ) ≤ (((lo + hi) / 2 + ((hi - lo) / 2 + 1) : ℤ) : ℝ) := by exact_mod_cast e2
  exact valid_of_bounds (e1'.trans h1) (h2.trans e2')

def add (a b : Ball) : Ball := ⟨a.c + b.c, a.r + b.r⟩
def neg (a : Ball) : Ball := ⟨-a.c, a.r⟩
def sub (a b : Ball) : Ball := ⟨a.c - b.c, a.r + b.r⟩
/-- Multiplication by an integer. -/
def smul (n : ℤ) (a : Ball) : Ball := ⟨n * a.c, (n.natAbs : ℤ) * a.r⟩
/-- Division by a positive integer. -/
def divNat (a : Ball) (d : ℤ) : Ball := ⟨a.c / d, a.r / d + 2⟩
def mul (S : ℤ) (a b : Ball) : Ball :=
  ⟨a.c * b.c / S, ((a.c.natAbs : ℤ) * b.r + (b.c.natAbs : ℤ) * a.r + a.r * b.r) / S + 2⟩
def ofInt (S n : ℤ) : Ball := ⟨n * S, 0⟩
/-- The rational `p / q`, `q > 0`. -/
def ofRat (S p q : ℤ) : Ball := ⟨p * S / q, 1⟩
/-- Widen the radius. -/
def widen (a : Ball) (e : ℤ) : Ball := ⟨a.c, a.r + e⟩

theorem add_valid {S : ℤ} {a b : Ball} {x y : ℝ} (ha : Valid S a x) (hb : Valid S b y) :
    Valid S (add a b) (x + y) := by
  unfold Valid at *
  simp only [add]
  push_cast
  have := abs_add_le (x * S - a.c) (y * S - b.c)
  rw [show (x + y) * (S : ℝ) - ((a.c : ℝ) + b.c) = (x * S - a.c) + (y * S - b.c) by ring]
  linarith

theorem neg_valid {S : ℤ} {a : Ball} {x : ℝ} (ha : Valid S a x) : Valid S (neg a) (-x) := by
  unfold Valid at *
  simp only [neg]
  push_cast
  rw [show -x * (S : ℝ) - -(a.c : ℝ) = -(x * S - a.c) by ring, abs_neg]
  exact ha

theorem sub_valid {S : ℤ} {a b : Ball} {x y : ℝ} (ha : Valid S a x) (hb : Valid S b y) :
    Valid S (sub a b) (x - y) := by
  have := add_valid ha (neg_valid hb)
  simpa [add, neg, sub, sub_eq_add_neg] using this

theorem smul_valid {S : ℤ} {a : Ball} {x : ℝ} (n : ℤ) (ha : Valid S a x) :
    Valid S (smul n a) (n * x) := by
  unfold Valid at *
  simp only [smul]
  push_cast
  rw [show (n : ℝ) * x * (S : ℝ) - (n : ℝ) * (a.c : ℝ) = n * (x * S - a.c) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem divNat_valid {S : ℤ} {a : Ball} {x : ℝ} (d : ℤ) (hd : 0 < d) (ha : Valid S a x) :
    Valid S (divNat a d) (x / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := ediv_le a.c d hd
  have h2 := lt_ediv_add_one a.c d hd
  have h3 := lt_ediv_add_one a.r d hd
  have hl := ha.lower
  have hu := ha.upper
  push_cast at hl hu
  have e : x / d * S = x * S / d := by ring
  apply valid_of_bounds
  · simp only [divNat]
    push_cast
    rw [e, le_div_iff₀ hd']
    have : ((a.c / d : ℤ) : ℝ) * d ≤ a.c := by rwa [le_div_iff₀ hd'] at h1
    have : (a.r : ℝ) < (((a.r / d : ℤ) : ℝ) + 1) * d := by rwa [div_lt_iff₀ hd'] at h3
    nlinarith
  · simp only [divNat]
    push_cast
    rw [e, div_le_iff₀ hd']
    have : (a.c : ℝ) < (((a.c / d : ℤ) : ℝ) + 1) * d := by rwa [div_lt_iff₀ hd'] at h2
    have : (a.r : ℝ) < (((a.r / d : ℤ) : ℝ) + 1) * d := by rwa [div_lt_iff₀ hd'] at h3
    nlinarith

theorem mul_valid {S : ℤ} (hS : 0 < S) {a b : Ball} {x y : ℝ} (ha : Valid S a x)
    (hb : Valid S b y) : Valid S (mul S a b) (x * y) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  set u : ℝ := x * S - a.c with hu
  set v : ℝ := y * S - b.c with hv
  have hu' : |u| ≤ a.r := ha
  have hv' : |v| ≤ b.r := hb
  have hra : (0 : ℝ) ≤ a.r := (abs_nonneg _).trans hu'
  have hrb : (0 : ℝ) ≤ b.r := (abs_nonneg _).trans hv'
  set e : ℤ := (a.c.natAbs : ℤ) * b.r + (b.c.natAbs : ℤ) * a.r + a.r * b.r with he
  have key : x * y * S = (a.c : ℝ) * b.c / S + ((a.c : ℝ) * v + b.c * u + u * v) / S := by
    rw [hu, hv]
    field_simp
    ring
  have hE : |(a.c : ℝ) * v + b.c * u + u * v| ≤ (e : ℝ) := by
    rw [he]
    push_cast
    have h1 : |(a.c : ℝ) * v| ≤ |(a.c : ℝ)| * b.r := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv' (abs_nonneg _)
    have h2 : |(b.c : ℝ) * u| ≤ |(b.c : ℝ)| * a.r := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu' (abs_nonneg _)
    have h3 : |u * v| ≤ (a.r : ℝ) * b.r := by
      rw [abs_mul]; exact mul_le_mul hu' hv' (abs_nonneg _) hra
    have := abs_add_le ((a.c : ℝ) * v + b.c * u) (u * v)
    have := abs_add_le ((a.c : ℝ) * v) ((b.c : ℝ) * u)
    linarith
  have hE' : |((a.c : ℝ) * v + b.c * u + u * v) / S| ≤ (e : ℝ) / S := by
    rw [abs_div, abs_of_pos hS']
    exact div_le_div_of_nonneg_right hE hS'.le
  have h1 := ediv_le (a.c * b.c) S hS
  have h2 := lt_ediv_add_one (a.c * b.c) S hS
  have h3 := lt_ediv_add_one e S hS
  push_cast at h1 h2
  have hE'' := abs_le.mp hE'
  apply valid_of_bounds
  · simp only [mul]
    rw [← he]
    push_cast
    rw [key]
    linarith [hE''.1]
  · simp only [mul]
    rw [← he]
    push_cast
    rw [key]
    linarith [hE''.2]

theorem ofInt_valid (S n : ℤ) : Valid S (ofInt S n) (n : ℝ) := by
  unfold Valid
  simp [ofInt]

theorem ofRat_valid {S : ℤ} (p q : ℤ) (hq : 0 < q) : Valid S (ofRat S p q) ((p : ℝ) / q) := by
  have h1 := ediv_le (p * S) q hq
  have h2 := lt_ediv_add_one (p * S) q hq
  push_cast at h1 h2
  have e : (p : ℝ) / q * S = (p : ℝ) * S / q := by ring
  apply valid_of_bounds
  · simp only [ofRat]
    push_cast
    rw [e]
    linarith
  · simp only [ofRat]
    push_cast
    rw [e]
    linarith

theorem widen_valid {S : ℤ} {a : Ball} {x y : ℝ} (e : ℤ) (ha : Valid S a x)
    (h : |y - x| * S ≤ (e : ℝ)) (hS : 0 < S) : Valid S (widen a e) y := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold Valid at *
  simp only [widen]
  push_cast
  have h1 : |(y - x) * (S : ℝ)| ≤ e := by rwa [abs_mul, abs_of_pos hS']
  have := abs_add_le ((y - x) * (S : ℝ)) (x * S - a.c)
  rw [show y * (S : ℝ) - a.c = (y - x) * S + (x * S - a.c) by ring]
  linarith

/-- Strict comparison of two balls. -/
theorem lt_of_valid {S : ℤ} (hS : 0 < S) {a b : Ball} {x y : ℝ} (ha : Valid S a x)
    (hb : Valid S b y) (h : a.c + a.r < b.c - b.r) : x < y := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h' : ((a.c + a.r : ℤ) : ℝ) < ((b.c - b.r : ℤ) : ℝ) := by exact_mod_cast h
  have := ha.upper
  have := hb.lower
  have : x * S < y * S := by linarith
  exact lt_of_mul_lt_mul_right this hS'.le

theorem le_of_valid {S : ℤ} (hS : 0 < S) {a b : Ball} {x y : ℝ} (ha : Valid S a x)
    (hb : Valid S b y) (h : a.c + a.r ≤ b.c - b.r) : x ≤ y := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h' : ((a.c + a.r : ℤ) : ℝ) ≤ ((b.c - b.r : ℤ) : ℝ) := by exact_mod_cast h
  have := ha.upper
  have := hb.lower
  have : x * S ≤ y * S := by linarith
  exact le_of_mul_le_mul_right this hS'

theorem pos_of_valid {S : ℤ} (hS : 0 < S) {a : Ball} {x : ℝ} (ha : Valid S a x)
    (h : 0 < a.c - a.r) : 0 < x := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h' : (0 : ℝ) < ((a.c - a.r : ℤ) : ℝ) := by exact_mod_cast h
  have := ha.lower
  have : 0 < x * S := by linarith
  exact pos_of_mul_pos_left this hS'.le

theorem neg_of_valid {S : ℤ} (hS : 0 < S) {a : Ball} {x : ℝ} (ha : Valid S a x)
    (h : a.c + a.r < 0) : x < 0 := by
  have := pos_of_valid hS (neg_valid ha) (by simp only [neg]; omega)
  linarith

end Fx


namespace Fx

/-! ### Square root -/

/-- Newton iteration for the integer square root, with fuel. Its result is only a candidate:
`sqrtB` checks it. -/
def isqrtAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, n, x => if (x + n / x) / 2 < x then isqrtAux f n ((x + n / x) / 2) else x

def isqrt (n : ℕ) : ℕ := isqrtAux 100 n (2 ^ (n.log2 / 2 + 1))

def sqrtB (S : ℤ) (a : Ball) : Ball :=
  ofBounds
    (if ((isqrt ((a.c - a.r) * S).toNat : ℕ) : ℤ) * (isqrt ((a.c - a.r) * S).toNat : ℕ)
        ≤ (a.c - a.r) * S then ((isqrt ((a.c - a.r) * S).toNat : ℕ) : ℤ) else 0)
    (if (a.c + a.r) * S
        ≤ (((isqrt ((a.c + a.r) * S).toNat : ℕ) : ℤ) + 1) * (((isqrt ((a.c + a.r) * S).toNat : ℕ) : ℤ) + 1)
      then ((isqrt ((a.c + a.r) * S).toNat : ℕ) : ℤ) + 1 else max S (a.c + a.r) + 1)

theorem sqrt_mul_scale (x : ℝ) {S : ℝ} (hS : 0 < S) : √x * S = √(x * (S * S)) := by
  rw [Real.sqrt_mul' x (mul_self_nonneg S), Real.sqrt_mul_self hS.le]

theorem sqrtB_valid {S : ℤ} (hS : 0 < S) {a : Ball} {x : ℝ} (ha : Valid S a x) :
    Valid S (sqrtB S a) (√x) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hl := ha.lower
  have hu := ha.upper
  unfold sqrtB
  apply ofBounds_valid
  · split_ifs with h
    · set A : ℕ := isqrt ((a.c - a.r) * S).toNat
      have h' : ((A : ℤ) : ℝ) * ((A : ℤ) : ℝ) ≤ ((a.c - a.r : ℤ) : ℝ) * S := by exact_mod_cast h
      have h2 : ((a.c - a.r : ℤ) : ℝ) * S ≤ x * (S * S) := by nlinarith
      have hA : (0 : ℝ) ≤ ((A : ℤ) : ℝ) := by positivity
      rw [sqrt_mul_scale x hS']
      apply Real.le_sqrt_of_sq_le
      nlinarith
    · simpa using mul_nonneg (Real.sqrt_nonneg x) hS'.le
  · split_ifs with h
    · set B : ℤ := ((isqrt ((a.c + a.r) * S).toNat : ℕ) : ℤ) + 1
      have hB : (0 : ℝ) ≤ (B : ℝ) := by
        have : (0 : ℤ) ≤ B := by positivity
        exact_mod_cast this
      have h' : ((a.c + a.r : ℤ) : ℝ) * S ≤ (B : ℝ) * (B : ℝ) := by exact_mod_cast h
      have h2 : x * (S * S) ≤ ((a.c + a.r : ℤ) : ℝ) * S := by nlinarith
      rw [sqrt_mul_scale x hS', Real.sqrt_le_left hB]
      nlinarith
    · have hm1 : (S : ℝ) ≤ ((max S (a.c + a.r) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
      have hm2 : ((a.c + a.r : ℤ) : ℝ) ≤ ((max S (a.c + a.r) : ℤ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      push_cast at hm1 hm2 hu ⊢
      rcases le_total x 1 with hx | hx
      · have : √x ≤ 1 := Real.sqrt_le_one.mpr hx
        nlinarith
      · have : √x ≤ x := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
        nlinarith

/-! ### Inverse -/

def invPos (S : ℤ) (a : Ball) : Ball := ofBounds (S * S / (a.c + a.r)) (S * S / (a.c - a.r) + 1)

def invB (S : ℤ) (a : Ball) : Ball :=
  if 0 < a.c - a.r then invPos S a
  else if a.c + a.r < 0 then neg (invPos S (neg a))
  else ⟨0, 0⟩

theorem invPos_valid {S : ℤ} (hS : 0 < S) {a : Ball} {x : ℝ} (ha : Valid S a x)
    (h : 0 < a.c - a.r) : Valid S (invPos S a) x⁻¹ := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hl := ha.lower
  have hu := ha.upper
  have hlo : (0 : ℝ) < ((a.c - a.r : ℤ) : ℝ) := by exact_mod_cast h
  have hx : 0 < x * S := by linarith
  have hhi : (0 : ℝ) < ((a.c + a.r : ℤ) : ℝ) := by linarith
  have hhi' : 0 < a.c + a.r := by exact_mod_cast hhi
  have hx0 : 0 < x := pos_of_mul_pos_left hx hS'.le
  have e : x⁻¹ * S = (S : ℝ) * S / (x * S) := by field_simp
  have h1 := ediv_le (S * S) (a.c + a.r) hhi'
  have h2 := lt_ediv_add_one (S * S) (a.c - a.r) h
  unfold invPos
  apply ofBounds_valid
  · rw [e]
    push_cast at h1 hu ⊢
    refine h1.trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hx hu
  · rw [e]
    push_cast at h2 hl hlo ⊢
    refine le_trans ?_ h2.le
    exact div_le_div_of_nonneg_left (by positivity) hlo hl

theorem invB_valid {S : ℤ} (hS : 0 < S) {a : Ball} {x : ℝ} (ha : Valid S a x)
    (h : 0 < a.c - a.r ∨ a.c + a.r < 0) : Valid S (invB S a) x⁻¹ := by
  unfold invB
  split_ifs with h1 h2
  · exact invPos_valid hS ha h1
  · have := neg_valid (invPos_valid hS (neg_valid ha) (by simp only [neg]; omega))
    rwa [inv_neg, neg_neg] at this
  · omega

theorem ne_zero_of_valid {S : ℤ} (hS : 0 < S) {a : Ball} {x : ℝ} (ha : Valid S a x)
    (h : 0 < a.c - a.r ∨ a.c + a.r < 0) : x ≠ 0 := by
  rcases h with h | h
  · exact (pos_of_valid hS ha h).ne'
  · exact (neg_of_valid hS ha h).ne

/-! ### The constant pi -/

def piB (S : ℤ) : Ball :=
  ⟨314159265358979323846 * S / 100000000000000000000, S / 100000000000000000000 + 2⟩

theorem piB_valid {S : ℤ} (hS : 0 < S) : Valid S (piB S) Real.pi := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have e1 := ediv_le (314159265358979323846 * S) 100000000000000000000 (by norm_num)
  have e2 := lt_ediv_add_one (314159265358979323846 * S) 100000000000000000000 (by norm_num)
  have e3 := lt_ediv_add_one S 100000000000000000000 (by norm_num)
  push_cast at e1 e2 e3
  apply valid_of_bounds
  · simp only [piB]
    push_cast
    nlinarith
  · simp only [piB]
    push_cast
    nlinarith

/-! ### Cosine -/

/-- Terms and partial sums of the cosine series in `w = z^2`: after `j` steps the triple is
the term `(-1)^j z^(2j)/(2j)!`, the sum of the terms up to `j`, and `(2j)!`. -/
def cosTaylor (S : ℤ) (w : Ball) : ℕ → Ball × Ball × ℤ
  | 0 => (ofInt S 1, ofInt S 1, 1)
  | j + 1 =>
    (neg (divNat (mul S (cosTaylor S w j).1 w) ((2 * (j : ℤ) + 1) * (2 * (j : ℤ) + 2))),
     add (cosTaylor S w j).2.1
       (neg (divNat (mul S (cosTaylor S w j).1 w) ((2 * (j : ℤ) + 1) * (2 * (j : ℤ) + 2)))),
     (cosTaylor S w j).2.2 * ((2 * (j : ℤ) + 1) * (2 * (j : ℤ) + 2)))

theorem cosTaylor_valid {S : ℤ} (hS : 0 < S) {w : Ball} {z : ℝ} (hw : Valid S w (z ^ 2))
    (j : ℕ) :
    Valid S (cosTaylor S w j).1 ((-1) ^ j * z ^ (2 * j) / (2 * j).factorial) ∧
    Valid S (cosTaylor S w j).2.1
      (∑ i ∈ Finset.range (j + 1), (-1) ^ i * z ^ (2 * i) / (2 * i).factorial) ∧
    (cosTaylor S w j).2.2 = ((2 * j).factorial : ℤ) := by
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simpa [cosTaylor] using ofInt_valid S 1
    · simpa [cosTaylor] using ofInt_valid S 1
    · simp [cosTaylor]
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hd : (0 : ℤ) < (2 * (j : ℤ) + 1) * (2 * (j : ℤ) + 2) := by positivity
    have ht := neg_valid (divNat_valid _ hd (mul_valid hS h1 hw))
    have hfac : ((2 * (j + 1)).factorial : ℝ) = (2 * j).factorial * ((2 * j + 1) * (2 * j + 2)) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have he : -((-1) ^ j * z ^ (2 * j) / (2 * j).factorial * z ^ 2 /
        (((2 * (j : ℤ) + 1) * (2 * (j : ℤ) + 2) : ℤ) : ℝ))
        = (-1) ^ (j + 1) * z ^ (2 * (j + 1)) / (2 * (j + 1)).factorial := by
      rw [hfac]
      have : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [he] at ht
    refine ⟨?_, ?_, ?_⟩
    · simpa only [cosTaylor] using ht
    · rw [Finset.sum_range_succ]
      simpa only [cosTaylor] using add_valid h2 ht
    · simp only [cosTaylor]
      rw [h3, show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring

theorem exp_sum_pair (z : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (2 * m), ((z : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) +
      (∑ k ∈ Finset.range (2 * m), (-(z : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) =
    2 * ((∑ i ∈ Finset.range m, (-1) ^ i * z ^ (2 * i) / (2 * i).factorial : ℝ) : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ (fun k => (-(z : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)),
      Finset.sum_range_succ (fun k => (-(z : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)),
      Finset.sum_range_succ (fun i => (-1) ^ i * z ^ (2 * i) / ((2 * i).factorial : ℝ))]
    have e1 : ((z : ℂ) * Complex.I) ^ (2 * m) = (-1) ^ m * (z : ℂ) ^ (2 * m) := by
      rw [mul_pow, pow_mul Complex.I, Complex.I_sq]; ring
    have e2 : (-(z : ℂ) * Complex.I) ^ (2 * m) = (-1) ^ m * (z : ℂ) ^ (2 * m) := by
      rw [neg_mul, Even.neg_pow (even_two_mul m), e1]
    have e3 : (-(z : ℂ) * Complex.I) ^ (2 * m + 1) = -((z : ℂ) * Complex.I) ^ (2 * m + 1) := by
      rw [neg_mul, Odd.neg_pow (odd_two_mul_add_one m)]
    rw [e1, e2, e3]
    push_cast
    push_cast at ih
    linear_combination ih

theorem cos_taylor_bound {z : ℝ} (hz : |z| ≤ 1) (m : ℕ) (hm : 0 < m) :
    |Real.cos z - ∑ i ∈ Finset.range m, (-1) ^ i * z ^ (2 * i) / (2 * i).factorial|
      ≤ 2 / (2 * m).factorial := by
  have hn : 0 < 2 * m := by omega
  have hw1 : ‖(z : ℂ) * Complex.I‖ ≤ 1 := by simpa using hz
  have hw2 : ‖-(z : ℂ) * Complex.I‖ ≤ 1 := by simpa using hz
  have b1 := Complex.exp_bound hw1 hn
  have b2 := Complex.exp_bound hw2 hn
  have hK : ((2 * m).succ : ℝ) * (((2 * m).factorial : ℝ) * ((2 * m : ℕ) : ℝ))⁻¹
      ≤ 2 / (2 * m).factorial := by
    have hf : (0 : ℝ) < (2 * m).factorial := by positivity
    have hm' : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hn
    rw [mul_inv, ← mul_assoc, div_eq_mul_inv, mul_comm _ ((2 * m).factorial : ℝ)⁻¹,
      mul_assoc, mul_comm (2 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hf.le)
    rw [Nat.succ_eq_add_one, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    push_cast
    push_cast at hm'
    linarith
  have hp1 : ‖(z : ℂ) * Complex.I‖ ^ (2 * m) ≤ 1 := pow_le_one₀ (norm_nonneg _) hw1
  have hp2 : ‖-(z : ℂ) * Complex.I‖ ^ (2 * m) ≤ 1 := pow_le_one₀ (norm_nonneg _) hw2
  have hK0 : (0 : ℝ) ≤ ((2 * m).succ : ℝ) * (((2 * m).factorial : ℝ) * ((2 * m : ℕ) : ℝ))⁻¹ := by
    positivity
  have c1 : ‖Complex.exp ((z : ℂ) * Complex.I) -
      ∑ k ∈ Finset.range (2 * m), ((z : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖
      ≤ 2 / (2 * m).factorial :=
    b1.trans ((mul_le_of_le_one_left hK0 hp1).trans hK)
  have c2 : ‖Complex.exp (-(z : ℂ) * Complex.I) -
      ∑ k ∈ Finset.range (2 * m), (-(z : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖
      ≤ 2 / (2 * m).factorial :=
    b2.trans ((mul_le_of_le_one_left hK0 hp2).trans hK)
  have hcos : ((Real.cos z - ∑ i ∈ Finset.range m, (-1) ^ i * z ^ (2 * i) / (2 * i).factorial : ℝ) : ℂ)
      = ((Complex.exp ((z : ℂ) * Complex.I) -
          ∑ k ∈ Finset.range (2 * m), ((z : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) +
        (Complex.exp (-(z : ℂ) * Complex.I) -
          ∑ k ∈ Finset.range (2 * m), (-(z : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))) / 2 := by
    have := exp_sum_pair z m
    rw [Complex.ofReal_sub, Complex.ofReal_cos, Complex.cos]
    linear_combination (1 / 2 : ℂ) * this
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcos, norm_div]
  have := norm_add_le
    (Complex.exp ((z : ℂ) * Complex.I) -
      ∑ k ∈ Finset.range (2 * m), ((z : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
    (Complex.exp (-(z : ℂ) * Complex.I) -
      ∑ k ∈ Finset.range (2 * m), (-(z : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
  rw [show ‖(2 : ℂ)‖ = 2 by simp, div_le_iff₀ (by norm_num)]
  linarith

/-- `c ↦ 2 c^2 - 1`, the cosine of the double angle. -/
def dbl (S : ℤ) (c : Ball) : Ball := sub (smul 2 (mul S c c)) (ofInt S 1)

theorem dbl_valid {S : ℤ} (hS : 0 < S) {c : Ball} {u : ℝ} (hc : Valid S c (Real.cos u)) :
    Valid S (dbl S c) (Real.cos (2 * u)) := by
  have := sub_valid (smul_valid 2 (mul_valid hS hc hc)) (ofInt_valid S 1)
  rw [Real.cos_two_mul]
  simpa [dbl, pow_two] using this

/-- Cosine of a ball. `tp` is a ball for `2 * pi`, `m` the number of series steps.
The argument is reduced modulo `2 * pi`, divided by 4, and the double-angle formula is
applied twice. If the reduced argument is not below 1 the trivial ball `[-1, 1]` is returned. -/
def cosB (S : ℤ) (tp : Ball) (m : ℕ) (a : Ball) : Ball :=
  if ((divNat (sub a (smul ((2 * a.c + tp.c) / (2 * tp.c)) tp)) 4).c.natAbs : ℤ) +
      (divNat (sub a (smul ((2 * a.c + tp.c) / (2 * tp.c)) tp)) 4).r ≤ S then
    dbl S (dbl S (widen
      (cosTaylor S (mul S (divNat (sub a (smul ((2 * a.c + tp.c) / (2 * tp.c)) tp)) 4)
        (divNat (sub a (smul ((2 * a.c + tp.c) / (2 * tp.c)) tp)) 4)) m).2.1
      (2 * S / ((cosTaylor S (mul S (divNat (sub a (smul ((2 * a.c + tp.c) / (2 * tp.c)) tp)) 4)
        (divNat (sub a (smul ((2 * a.c + tp.c) / (2 * tp.c)) tp)) 4)) m).2.2 *
          ((2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 2))) + 1)))
  else ⟨0, S⟩

theorem cosB_valid {S : ℤ} (hS : 0 < S) {tp : Ball} (htp : Valid S tp (2 * Real.pi)) (m : ℕ)
    {a : Ball} {x : ℝ} (ha : Valid S a x) : Valid S (cosB S tp m a) (Real.cos x) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold cosB
  set k : ℤ := (2 * a.c + tp.c) / (2 * tp.c) with hk
  set zb : Ball := divNat (sub a (smul k tp)) 4 with hzb
  have hz : Valid S zb ((x - k * (2 * Real.pi)) / (4 : ℤ)) :=
    divNat_valid 4 (by norm_num) (sub_valid ha (smul_valid k htp))
  set z : ℝ := (x - k * (2 * Real.pi)) / (4 : ℤ) with hzdef
  split_ifs with hsmall
  · have hz1 : |z| ≤ 1 := by
      have hl := hz.lower
      have hu := hz.upper
      have hs' : (((zb.c.natAbs : ℤ) + zb.r : ℤ) : ℝ) ≤ S := by exact_mod_cast hsmall
      push_cast at hl hu hs'
      rw [abs_le]
      have habs := abs_le.mp (le_refl |(zb.c : ℝ)|)
      constructor <;> nlinarith
    obtain ⟨-, h2, h3⟩ := cosTaylor_valid hS (mul_valid hS hz hz |> fun h => by
      rwa [← pow_two] at h) m
    have hb := cos_taylor_bound hz1 (m + 1) (Nat.succ_pos m)
    have hF : (cosTaylor S (mul S zb zb) m).2.2 * ((2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 2))
        = ((2 * (m + 1)).factorial : ℤ) := by
      rw [h3, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hF]
    have hFpos : (0 : ℤ) < ((2 * (m + 1)).factorial : ℤ) := by positivity
    have hw : Valid S (widen (cosTaylor S (mul S zb zb) m).2.1
        (2 * S / ((2 * (m + 1)).factorial : ℤ) + 1)) (Real.cos z) := by
      apply widen_valid _ h2 _ hS
      have e := lt_ediv_add_one (2 * S) ((2 * (m + 1)).factorial : ℤ) hFpos
      push_cast at e ⊢
      have : |Real.cos z - ∑ i ∈ Finset.range (m + 1), (-1) ^ i * z ^ (2 * i) / (2 * i).factorial| * S
          ≤ 2 / (2 * (m + 1)).factorial * S := mul_le_mul_of_nonneg_right hb hS'.le
      have e2 : (2 : ℝ) / (2 * (m + 1)).factorial * S = 2 * S / (2 * (m + 1)).factorial := by ring
      linarith
    have h4 := dbl_valid hS (dbl_valid hS hw)
    have e : 2 * (2 * z) = x - k * (2 * Real.pi) := by
      rw [hzdef]; push_cast; ring
    rw [e, Real.cos_sub_int_mul_two_pi] at h4
    exact h4
  · apply valid_of_bounds
    · push_cast
      have := Real.neg_one_le_cos x
      nlinarith
    · push_cast
      have := Real.cos_le_one x
      nlinarith

/-! ### Logarithm -/

/-- Powers and partial sums for `artanh`: after `k` steps the pair is `y^(2k+1)` and
`∑ i < k, y^(2i+1)/(2i+1)`. -/
def logSer (S : ℤ) (u w : Ball) : ℕ → Ball × Ball
  | 0 => (u, ofInt S 0)
  | k + 1 => (mul S (logSer S u w k).1 w,
      add (logSer S u w k).2 (divNat (logSer S u w k).1 (2 * (k : ℤ) + 1)))

theorem logSer_valid {S : ℤ} (hS : 0 < S) {u w : Ball} {y : ℝ} (hu : Valid S u y)
    (hw : Valid S w (y ^ 2)) (k : ℕ) :
    Valid S (logSer S u w k).1 (y ^ (2 * k + 1)) ∧
    Valid S (logSer S u w k).2 (∑ i ∈ Finset.range k, y ^ (2 * i + 1) / (2 * i + 1)) := by
  induction k with
  | zero =>
    refine ⟨by simpa [logSer] using hu, ?_⟩
    simpa [logSer] using ofInt_valid S 0
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · have := mul_valid hS h1 hw
      rw [show y ^ (2 * k + 1) * y ^ 2 = y ^ (2 * (k + 1) + 1) by ring] at this
      simpa only [logSer] using this
    · have hd : (0 : ℤ) < 2 * (k : ℤ) + 1 := by positivity
      have := add_valid h2 (divNat_valid _ hd h1)
      rw [Finset.sum_range_succ]
      simpa only [logSer, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_one] using this

/-- Logarithm of a ball inside `[1/2, 2]`, by the `artanh` series with `m` terms. -/
def logB (S : ℤ) (m : ℕ) (a : Ball) : Ball :=
  widen (smul 2 (logSer S (mul S (sub a (ofInt S 1)) (invB S (add a (ofInt S 1))))
      (mul S (mul S (sub a (ofInt S 1)) (invB S (add a (ofInt S 1))))
        (mul S (sub a (ofInt S 1)) (invB S (add a (ofInt S 1))))) m).2)
    (9 * S / (4 * ((3 ^ (2 * m + 1) : ℕ) : ℤ)) + 1)

theorem logB_valid {S : ℤ} (hS : 0 < S) (m : ℕ) {a : Ball} {x : ℝ} (ha : Valid S a x)
    (h1 : S ≤ 2 * (a.c - a.r)) (h2 : a.c + a.r ≤ 2 * S) :
    Valid S (logB S m a) (Real.log x) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hl := ha.lower
  have hu := ha.upper
  have h1' : (S : ℝ) ≤ 2 * ((a.c - a.r : ℤ) : ℝ) := by exact_mod_cast h1
  have h2' : ((a.c + a.r : ℤ) : ℝ) ≤ 2 * S := by exact_mod_cast h2
  have hx1 : 1 / 2 ≤ x := by nlinarith
  have hx2 : x ≤ 2 := by nlinarith
  have hx0 : 0 < x := by linarith
  set y : ℝ := (x - 1) * (x + 1)⁻¹ with hy
  have hinv : Valid S (invB S (add a (ofInt S 1))) (x + (1 : ℤ))⁻¹ := by
    apply invB_valid hS (add_valid ha (ofInt_valid S 1))
    left
    simp only [add, ofInt]
    omega
  have hub : Valid S (mul S (sub a (ofInt S 1)) (invB S (add a (ofInt S 1)))) y := by
    have := mul_valid hS (sub_valid ha (ofInt_valid S 1)) hinv
    simpa [hy] using this
  set u : Ball := mul S (sub a (ofInt S 1)) (invB S (add a (ofInt S 1))) with hudef
  have hw : Valid S (mul S u u) (y ^ 2) := by
    have := mul_valid hS hub hub
    rwa [← pow_two] at this
  have hs := (logSer_valid hS hub hw m).2
  have hy3 : |y| ≤ 1 / 3 := by
    rw [hy, abs_le]
    have hp : 0 < (x + 1)⁻¹ := by positivity
    have e : (x + 1) * (x + 1)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    constructor <;> nlinarith
  have hy1 : |y| < 1 := by linarith
  have hxy : (1 + y) / (1 - y) = x := by
    rw [hy]
    have : x + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hb := Real.sum_range_sub_log_div_le hy1 m
  rw [hxy] at hb
  have hy2 : y ^ 2 ≤ 1 / 9 := by
    have := abs_le.mp hy3
    nlinarith
  have htail : |y| ^ (2 * m + 1) / (1 - y ^ 2) ≤ 9 / 8 * (1 / 3) ^ (2 * m + 1) := by
    have hp : |y| ^ (2 * m + 1) ≤ (1 / 3 : ℝ) ^ (2 * m + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) hy3 _
    rw [div_le_iff₀ (by linarith)]
    have hpos : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (2 * m + 1) := by positivity
    nlinarith
  unfold logB
  apply widen_valid _ (smul_valid 2 hs) _ hS
  have e := lt_ediv_add_one (9 * S) (4 * ((3 ^ (2 * m + 1) : ℕ) : ℤ)) (by positivity)
  push_cast at e ⊢
  have habs : |Real.log x - 2 * ∑ i ∈ Finset.range m, y ^ (2 * i + 1) / (2 * i + 1)|
      ≤ 9 / 4 * (1 / 3) ^ (2 * m + 1) := by
    have : Real.log x - 2 * ∑ i ∈ Finset.range m, y ^ (2 * i + 1) / (2 * i + 1)
        = 2 * (1 / 2 * Real.log x - ∑ i ∈ Finset.range m, y ^ (2 * i + 1) / (2 * i + 1)) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have e2 : (9 : ℝ) / 4 * (1 / 3) ^ (2 * m + 1) * S = 9 * S / (4 * 3 ^ (2 * m + 1)) := by
    rw [one_div, inv_pow]
    field_simp
  have := mul_le_mul_of_nonneg_right habs hS'.le
  linarith

/-- Logarithm of a positive ball: split off the power of two below it. -/
def logPos (S : ℤ) (l2 : Ball) (m : ℕ) (a : Ball) : Ball :=
  add (smul ((a.c / S).toNat.log2 : ℕ) l2)
    (logB S m (divNat a ((2 ^ (a.c / S).toNat.log2 : ℕ) : ℤ)))

/-- The side condition of `logPos`: the reduced ball lies in `[1/2, 2]`. -/
def logPosOK (S : ℤ) (a : Ball) : Bool :=
  decide (S ≤ 2 * ((divNat a ((2 ^ (a.c / S).toNat.log2 : ℕ) : ℤ)).c
      - (divNat a ((2 ^ (a.c / S).toNat.log2 : ℕ) : ℤ)).r)) &&
    decide ((divNat a ((2 ^ (a.c / S).toNat.log2 : ℕ) : ℤ)).c
      + (divNat a ((2 ^ (a.c / S).toNat.log2 : ℕ) : ℤ)).r ≤ 2 * S)

theorem logPos_valid {S : ℤ} (hS : 0 < S) {l2 : Ball} (hl2 : Valid S l2 (Real.log 2)) (m : ℕ)
    {a : Ball} {x : ℝ} (ha : Valid S a x) (hok : logPosOK S a = true) :
    Valid S (logPos S l2 m a) (Real.log x) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold logPosOK at hok
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hok
  set e : ℕ := (a.c / S).toNat.log2 with he
  have hd : (0 : ℤ) < ((2 ^ e : ℕ) : ℤ) := by positivity
  have hb := divNat_valid _ hd ha
  have hlog := logB_valid hS m hb hok.1 hok.2
  have hpos : 0 < x / (((2 ^ e : ℕ) : ℤ) : ℝ) := by
    apply pos_of_valid hS hb
    omega
  have h2e : (0 : ℝ) < (((2 ^ e : ℕ) : ℤ) : ℝ) := by exact_mod_cast hd
  have hx : 0 < x := by
    have := mul_pos hpos h2e
    rwa [div_mul_cancel₀ _ h2e.ne'] at this
  have key : Real.log x = (e : ℕ) * Real.log 2 + Real.log (x / (((2 ^ e : ℕ) : ℤ) : ℝ)) := by
    rw [Real.log_div hx.ne' h2e.ne']
    push_cast
    rw [Real.log_pow]
    ring
  rw [key]
  unfold logPos
  have := add_valid (smul_valid (e : ℕ) hl2) hlog
  simpa using this

/-- A ball for `log 2`. -/
def log2B (S : ℤ) (m : ℕ) : Ball := logB S m (ofInt S 2)

theorem log2B_valid {S : ℤ} (hS : 0 < S) (m : ℕ) : Valid S (log2B S m) (Real.log 2) := by
  have := logB_valid hS m (ofInt_valid S 2) (by simp only [ofInt]; omega) (by simp only [ofInt]; omega)
  simpa [log2B] using this

end Fx


namespace Fx

/-! ### The Riemann-Siegel approximant at a rational point -/

/-- The statement proved at one point `t` with sign `σ`: the sign condition of SIGN. -/
def RSPoint (t σ : ℝ) : Prop :=
  Real.cos (2 * Real.pi * (√(t / (2 * Real.pi)) - ⌊√(t / (2 * Real.pi))⌋₊)) ≠ 0 ∧
  5 * t ^ (-(3 / 4 : ℝ)) < σ *
    (2 * ∑ n ∈ Finset.Icc 1 ⌊√(t / (2 * Real.pi))⌋₊,
        Real.cos (t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + 1 / (48 * t)
          - t * Real.log n) / √n
     + (-1) ^ (⌊√(t / (2 * Real.pi))⌋₊ + 1) * (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) *
        (Real.cos (2 * Real.pi * ((√(t / (2 * Real.pi)) - ⌊√(t / (2 * Real.pi))⌋₊) ^ 2
            - (√(t / (2 * Real.pi)) - ⌊√(t / (2 * Real.pi))⌋₊) - 1 / 16))
          / Real.cos (2 * Real.pi * (√(t / (2 * Real.pi)) - ⌊√(t / (2 * Real.pi))⌋₊))))

theorem rpow_neg_quarter {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 / 4 : ℝ)) = (√(√x))⁻¹ := by
  rw [Real.rpow_neg hx, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

theorem rpow_neg_three_quarters {t : ℝ} (ht : 0 < t) :
    t ^ (-(3 / 4 : ℝ)) = (√t * √(√t))⁻¹ := by
  rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le,
    ← Real.rpow_add ht]
  norm_num

/-- Table rows `(log n, 1/√n)` for `n = n₀, n₀ + 1, …`. -/
def TabValid (S : ℤ) : ℕ → List (Ball × Ball) → Prop
  | _, [] => True
  | n, e :: l => Valid S e.1 (Real.log n) ∧ Valid S e.2 (√(n : ℝ))⁻¹ ∧ TabValid S (n + 1) l

theorem TabValid.take {S : ℤ} : ∀ (k n : ℕ) (l : List (Ball × Ball)), TabValid S n l →
    TabValid S n (l.take k)
  | 0, _, _, _ => by simp [TabValid]
  | _ + 1, _, [], _ => by simp [TabValid]
  | k + 1, n, e :: l, h => by
    rw [List.take_succ_cons]
    exact ⟨h.1, h.2.1, TabValid.take k (n + 1) l h.2.2⟩

/-- The main sum over the table rows: `∑ cos(θ - t log n) / √n`. -/
def rsSum (S : ℤ) (tp : Ball) (m : ℕ) (th t : Ball) : List (Ball × Ball) → Ball
  | [] => ofInt S 0
  | e :: l => add (mul S (cosB S tp m (sub th (mul S t e.1))) e.2) (rsSum S tp m th t l)

theorem rsSum_valid {S : ℤ} (hS : 0 < S) {tp : Ball} (htp : Valid S tp (2 * Real.pi)) (m : ℕ)
    {th t : Ball} {θ tt : ℝ} (hth : Valid S th θ) (ht : Valid S t tt) :
    ∀ (l : List (Ball × Ball)) (n : ℕ), TabValid S n l →
      Valid S (rsSum S tp m th t l)
        (∑ i ∈ Finset.range l.length,
          Real.cos (θ - tt * Real.log ((n + i : ℕ) : ℝ)) / √((n + i : ℕ) : ℝ))
  | [], n, _ => by simpa [rsSum] using ofInt_valid S 0
  | e :: l, n, h => by
    have ih := rsSum_valid hS htp m hth ht l (n + 1) h.2.2
    have h0 := mul_valid hS (cosB_valid hS htp m (sub_valid hth (mul_valid hS ht h.1))) h.2.1
    have := add_valid h0 ih
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [rsSum]
    have e1 : ∀ i : ℕ, n + 1 + i = n + (i + 1) := fun i => by omega
    simp only [e1] at this
    rw [add_comm]
    simpa [div_eq_mul_inv] using this

theorem sum_range_eq_Icc (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, f (1 + i) = ∑ n ∈ Finset.Icc 1 N, f n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih, add_comm 1 N]

/-- All the balls computed at one point. -/
structure PointData where
  t : Ball
  x : Ball
  a : Ball
  N : ℕ
  p : Ball
  den : Ball
  rt : Ball
  rr : Ball
  bound : Ball
  v : Ball

def pointData (S : ℤ) (pi l2 : Ball) (m ml : ℕ) (tab : List (Ball × Ball)) (num den : ℤ) :
    PointData :=
  let t := ofRat S num den
  let tp := smul 2 pi
  let x := mul S t (invB S tp)
  let a := sqrtB S x
  let N := (a.c / S).toNat
  let p := sub a (ofInt S N)
  let dn := cosB S tp m (mul S tp p)
  let rt := sqrtB S a
  let st := sqrtB S t
  let rr := mul S st (sqrtB S st)
  let th := add (sub (sub (mul S (divNat t 2) (logPos S l2 ml x)) (divNat t 2)) (divNat pi 8))
    (ofRat S den (48 * num))
  let corr := mul S (invB S rt)
    (mul S (cosB S tp m (mul S tp (sub (sub (mul S p p) p) (ofRat S 1 16)))) (invB S dn))
  { t := t, x := x, a := a, N := N, p := p, den := dn, rt := rt, rr := rr,
    bound := smul 5 (invB S rr),
    v := add (smul 2 (rsSum S tp m th t (tab.take N)))
      (smul (if N % 2 = 0 then -1 else 1) corr) }

/-- The kernel check at one point; `sg = true` asks for a positive value. -/
def rsCheck (S : ℤ) (pi l2 : Ball) (m ml : ℕ) (tab : List (Ball × Ball)) (num den : ℤ)
    (sg : Bool) : Bool :=
  let d := pointData S pi l2 m ml tab num den
  decide (0 < pi.c - pi.r) &&
  decide (d.N ≤ tab.length) &&
  decide ((d.N : ℤ) * S ≤ d.a.c - d.a.r) &&
  decide (d.a.c + d.a.r < ((d.N : ℤ) + 1) * S) &&
  logPosOK S d.x &&
  (decide (0 < d.den.c - d.den.r) || decide (d.den.c + d.den.r < 0)) &&
  decide (0 < d.rt.c - d.rt.r) &&
  decide (0 < d.rr.c - d.rr.r) &&
  (if sg then decide (d.bound.c + d.bound.r < d.v.c - d.v.r)
    else decide (d.bound.c + d.bound.r < -d.v.c - d.v.r))

theorem rsCheck_sound {S : ℤ} (hS : 0 < S) {pi l2 : Ball} (hpi : Valid S pi Real.pi)
    (hl2 : Valid S l2 (Real.log 2)) (m ml : ℕ) {tab : List (Ball × Ball)}
    (htab : TabValid S 1 tab) {num den : ℤ} (hnum : 0 < num) (hden : 0 < den) (sg : Bool)
    (h : rsCheck S pi l2 m ml tab num den sg = true) :
    RSPoint ((num : ℝ) / den) (if sg then 1 else -1) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hnum' : (0 : ℝ) < num := by exact_mod_cast hnum
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  set t : ℝ := (num : ℝ) / den with ht
  have ht0 : 0 < t := div_pos hnum' hden'
  have hπ := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  set x : ℝ := t / (2 * Real.pi) with hx
  have hx0 : 0 < x := by positivity
  set a : ℝ := √x with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg x
  set d := pointData S pi l2 m ml tab num den with hd
  simp only [rsCheck, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  rw [← hd] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpipos, hN⟩, hfl1⟩, hfl2⟩, hlog⟩, hdn⟩, hrt⟩, hrr⟩, hfin⟩ := h
  set N : ℕ := d.N with hNdef
  -- the balls
  have htp : Valid S (smul 2 pi) (2 * Real.pi) := by
    simpa using smul_valid 2 hpi
  have htB : Valid S d.t t := ofRat_valid num den hden
  have htpinv : Valid S (invB S (smul 2 pi)) (2 * Real.pi)⁻¹ := by
    apply invB_valid hS htp
    left
    have hr := hpi.r_nonneg
    simp only [smul]
    have : ((2 : ℤ).natAbs : ℤ) = 2 := rfl
    rw [this]
    omega
  have hxB : Valid S d.x x := by
    have := mul_valid hS htB htpinv
    rwa [← div_eq_mul_inv] at this
  have haB : Valid S d.a a := sqrtB_valid hS hxB
  have hfloor : ⌊a⌋₊ = N := by
    rw [Nat.floor_eq_iff ha0]
    have h1 := haB.lower
    have h2 := haB.upper
    have h1' : (((N : ℤ) * S : ℤ) : ℝ) ≤ ((d.a.c - d.a.r : ℤ) : ℝ) := by exact_mod_cast hfl1
    have h2' : ((d.a.c + d.a.r : ℤ) : ℝ) < ((((N : ℤ) + 1) * S : ℤ) : ℝ) := by exact_mod_cast hfl2
    push_cast at h1 h2 h1' h2'
    constructor
    · exact le_of_mul_le_mul_right (by linarith) hS'
    · exact lt_of_mul_lt_mul_right (by linarith) hS'.le
  have hpB : Valid S d.p (a - N) := by
    have := sub_valid haB (ofInt_valid S (N : ℤ))
    rw [Int.cast_natCast] at this
    exact this
  have hdnB : Valid S d.den (Real.cos (2 * Real.pi * (a - N))) :=
    cosB_valid hS htp m (mul_valid hS htp hpB)
  have hdn0 : Real.cos (2 * Real.pi * (a - N)) ≠ 0 := ne_zero_of_valid hS hdnB hdn
  have hrtB : Valid S d.rt (√a) := sqrtB_valid hS haB
  have hrtinv : Valid S (invB S d.rt) (x ^ (-(1 / 4 : ℝ))) := by
    rw [rpow_neg_quarter hx0.le]
    exact invB_valid hS hrtB (Or.inl hrt)
  have hrrB : Valid S d.rr (√t * √(√t)) :=
    mul_valid hS (sqrtB_valid hS htB) (sqrtB_valid hS (sqrtB_valid hS htB))
  have hbound : Valid S d.bound (5 * t ^ (-(3 / 4 : ℝ))) := by
    rw [rpow_neg_three_quarters ht0]
    have := smul_valid 5 (invB_valid hS hrrB (Or.inl hrr))
    rw [Int.cast_ofNat] at this
    exact this
  set θ : ℝ := t / 2 * Real.log x - t / 2 - Real.pi / 8 + 1 / (48 * t) with hθ
  have hthB : Valid S (add (sub (sub (mul S (divNat d.t 2) (logPos S l2 ml d.x)) (divNat d.t 2))
      (divNat pi 8)) (ofRat S den (48 * num))) θ := by
    have h1 := divNat_valid 2 (by norm_num) htB
    have h2 := logPos_valid hS hl2 ml hxB hlog
    have h3 := divNat_valid 8 (by norm_num) hpi
    have h4 : Valid S (ofRat S den (48 * num)) (((den : ℝ)) / ((48 * num : ℤ) : ℝ)) :=
      ofRat_valid den (48 * num) (by positivity)
    have := add_valid (sub_valid (sub_valid (mul_valid hS h1 h2) h1) h3) h4
    have e : t / ((2 : ℤ) : ℝ) * Real.log x - t / ((2 : ℤ) : ℝ) - Real.pi / ((8 : ℤ) : ℝ)
        + (den : ℝ) / ((48 * num : ℤ) : ℝ) = θ := by
      rw [hθ, ht]
      push_cast
      field_simp
    rwa [e] at this
  have hlen : (tab.take N).length = N := by
    rw [List.length_take]
    exact min_eq_left hN
  have hsumB : Valid S (rsSum S (smul 2 pi) m
      (add (sub (sub (mul S (divNat d.t 2) (logPos S l2 ml d.x)) (divNat d.t 2))
      (divNat pi 8)) (ofRat S den (48 * num))) d.t (tab.take N))
      (∑ n ∈ Finset.Icc 1 N, Real.cos (θ - t * Real.log n) / √n) := by
    have := rsSum_valid hS htp m hthB htB (tab.take N) 1 (TabValid.take N 1 tab htab)
    rw [hlen] at this
    rw [← sum_range_eq_Icc (fun n => Real.cos (θ - t * Real.log n) / √n) N]
    exact this
  have hcorrB : Valid S (mul S (invB S d.rt)
      (mul S (cosB S (smul 2 pi) m (mul S (smul 2 pi)
        (sub (sub (mul S d.p d.p) d.p) (ofRat S 1 16)))) (invB S d.den)))
      (x ^ (-(1 / 4 : ℝ)) * (Real.cos (2 * Real.pi * ((a - N) ^ 2 - (a - N) - 1 / 16))
        / Real.cos (2 * Real.pi * (a - N)))) := by
    have h1 : Valid S (ofRat S 1 16) (((1 : ℤ) : ℝ) / ((16 : ℤ) : ℝ)) := ofRat_valid 1 16 (by norm_num)
    have h2 := sub_valid (sub_valid (mul_valid hS hpB hpB) hpB) h1
    have h3 := cosB_valid hS htp m (mul_valid hS htp h2)
    have h4 := invB_valid hS hdnB hdn
    have := mul_valid hS hrtinv (mul_valid hS h3 h4)
    have e : (a - N) * (a - N) - (a - N) - ((1 : ℤ) : ℝ) / ((16 : ℤ) : ℝ)
        = (a - N) ^ 2 - (a - N) - 1 / 16 := by
      push_cast; ring
    rw [e, ← div_eq_mul_inv] at this
    exact this
  have hsgn : (((if N % 2 = 0 then -1 else 1 : ℤ)) : ℝ) = (-1) ^ (N + 1) := by
    split_ifs with hpar
    · have : Odd (N + 1) := by
        rw [Nat.odd_iff]; omega
      rw [this.neg_one_pow]; norm_num
    · have : Even (N + 1) := by
        rw [Nat.even_iff]; omega
      rw [this.neg_one_pow]; norm_num
  have hvB : Valid S d.v
      (2 * ∑ n ∈ Finset.Icc 1 N, Real.cos (θ - t * Real.log n) / √n
        + (-1) ^ (N + 1) * (x ^ (-(1 / 4 : ℝ)) *
          (Real.cos (2 * Real.pi * ((a - N) ^ 2 - (a - N) - 1 / 16))
            / Real.cos (2 * Real.pi * (a - N))))) := by
    have := add_valid (smul_valid 2 hsumB) (smul_valid (if N % 2 = 0 then -1 else 1) hcorrB)
    rw [hsgn, Int.cast_ofNat] at this
    exact this
  unfold RSPoint
  rw [← hx, ← ha, hfloor]
  refine ⟨hdn0, ?_⟩
  rw [← hθ, mul_assoc ((-1 : ℝ) ^ (N + 1))]
  cases sg with
  | true =>
    simp only [if_true, one_mul, decide_eq_true_eq] at hfin ⊢
    exact lt_of_valid hS hbound hvB hfin
  | false =>
    simp only [Bool.false_eq_true, if_false, decide_eq_true_eq] at hfin ⊢
    have := lt_of_valid hS hbound (neg_valid hvB) (by simp only [neg]; exact hfin)
    rw [neg_one_mul]
    exact this

end Fx


namespace Fx

/-! ### Tables and lists of points -/

/-- The table row for `n`: balls for `log n` and `1/√n`. -/
def tabEntry (S : ℤ) (l2 : Ball) (ml : ℕ) (n : ℕ) : Ball × Ball :=
  (logPos S l2 ml (ofInt S n), invB S (sqrtB S (ofInt S n)))

/-- Check that a literal table is the computed one, with the side conditions of its rows. -/
def tabOK (S : ℤ) (l2 : Ball) (ml : ℕ) : ℕ → List (Ball × Ball) → Bool
  | _, [] => true
  | n, e :: l =>
    decide (e = tabEntry S l2 ml n) && logPosOK S (ofInt S n) &&
      decide (0 < (sqrtB S (ofInt S n)).c - (sqrtB S (ofInt S n)).r) && tabOK S l2 ml (n + 1) l

theorem tabOK_sound {S : ℤ} (hS : 0 < S) {l2 : Ball} (hl2 : Valid S l2 (Real.log 2)) (ml : ℕ) :
    ∀ (l : List (Ball × Ball)) (n : ℕ), tabOK S l2 ml n l = true → TabValid S n l
  | [], _, _ => trivial
  | e :: l, n, h => by
    simp only [tabOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨he, hlog⟩, hpos⟩, hrest⟩ := h
    have hn : Valid S (ofInt S (n : ℤ)) (n : ℝ) := by
      simpa using ofInt_valid S (n : ℤ)
    refine ⟨?_, ?_, tabOK_sound hS hl2 ml l (n + 1) hrest⟩
    · rw [he]
      exact logPos_valid hS hl2 ml hn hlog
    · rw [he]
      exact invB_valid hS (sqrtB_valid hS hn) (Or.inl hpos)

/-- Check the points of a list of numerators over the common denominator `den`; the sign
alternates with the running index `k`. -/
def checkList (S : ℤ) (pi l2 : Ball) (m ml : ℕ) (tab : List (Ball × Ball)) (den : ℤ) :
    ℕ → List ℤ → Bool
  | _, [] => true
  | k, n :: l =>
    decide (0 < n) && rsCheck S pi l2 m ml tab n den (decide (k % 2 = 0)) &&
      checkList S pi l2 m ml tab den (k + 1) l

/-- Every point of the list satisfies the sign condition, with sign `(-1)^(k + j)` at the
`j`-th entry. -/
def Good (den : ℤ) (k : ℕ) (l : List ℤ) : Prop :=
  ∀ j : ℕ, j < l.length → RSPoint (((l.getD j 0 : ℤ) : ℝ) / (den : ℝ)) ((-1) ^ (k + j))

theorem checkList_sound {S : ℤ} (hS : 0 < S) {pi l2 : Ball} (hpi : Valid S pi Real.pi)
    (hl2 : Valid S l2 (Real.log 2)) (m ml : ℕ) {tab : List (Ball × Ball)}
    (htab : TabValid S 1 tab) {den : ℤ} (hden : 0 < den) :
    ∀ (l : List ℤ) (k : ℕ), checkList S pi l2 m ml tab den k l = true → Good den k l
  | [], _, _ => fun j hj => by simp at hj
  | n :: l, k, h => by
    simp only [checkList, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, hc⟩, hrest⟩ := h
    have ih := checkList_sound hS hpi hl2 m ml htab hden l (k + 1) hrest
    intro j hj
    cases j with
    | zero =>
      have := rsCheck_sound hS hpi hl2 m ml htab hn hden _ hc
      have e : (if decide (k % 2 = 0) = true then (1 : ℝ) else -1) = (-1) ^ (k + 0) := by
        rw [add_zero]
        by_cases hk : k % 2 = 0
        · rw [if_pos (by simpa using hk), (Nat.even_iff.mpr hk).neg_one_pow]
        · rw [if_neg (by simpa using hk), (Nat.odd_iff.mpr (by omega)).neg_one_pow]
      rw [e] at this
      simpa using this
    | succ j =>
      have := ih j (by simpa using hj)
      rw [show k + 1 + j = k + (j + 1) by omega] at this
      simpa using this

theorem Good.append {den : ℤ} {k : ℕ} {l1 l2 : List ℤ} (h1 : Good den k l1)
    (h2 : Good den (k + l1.length) l2) : Good den k (l1 ++ l2) := by
  intro j hj
  by_cases hlt : j < l1.length
  · rw [List.getD_append _ _ _ _ hlt]
    exact h1 j hlt
  · have hge : l1.length ≤ j := Nat.le_of_not_lt hlt
    rw [List.getD_append_right _ _ _ _ hge]
    have := h2 (j - l1.length) (by rw [List.length_append] at hj; omega)
    rwa [show k + l1.length + (j - l1.length) = k + j by omega] at this

/-- Consecutive entries increase. -/
def incr : List ℤ → Bool
  | a :: b :: l => decide (a < b) && incr (b :: l)
  | _ => true

theorem incr_sound : ∀ (l : List ℤ), incr l = true →
    ∀ j : ℕ, j + 1 < l.length → l.getD j 0 < l.getD (j + 1) 0
  | [], _, j, hj => by simp at hj
  | [_], _, j, hj => by simp at hj
  | a :: b :: l, h, j, hj => by
    simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := incr_sound (b :: l) h.2 j (by simpa using hj)
      simpa using this

end Fx


/-! ### The natural-number path for the main sum

Scale `S = 2^48 = 281474976710656` for values and `M = 2^96 = 79228162514264337593543950336`
for phases in turns. Everything the kernel evaluates here is built from `Nat.add`, `Nat.sub`,
`Nat.mul`, `Nat.div`, `Nat.mod` applied directly, and `List.rec` / `Nat.rec`: the kernel
evaluates these about ten times faster than the same operations reached through type classes. -/

namespace Fx

/-- An eighth of the angle `2 π u / M`, in units of `1/S`: `u * round(π S / 4) / M`. -/
def fZ (u : ℕ) : ℕ := Nat.div (Nat.mul u 221069929750889) 79228162514264337593543950336
def fW (z : ℕ) : ℕ := Nat.div (Nat.mul z z) 281474976710656
/-- One Horner step `1 - w q / k`, with `kS = k * S`. -/
def fH (w q kS : ℕ) : ℕ := Nat.sub 281474976710656 (Nat.div (Nat.mul w q) kS)
/-- `S cos z` from `w = z^2`: the series up to `z^12`. -/
def fC (w : ℕ) : ℕ :=
  fH w (fH w (fH w (fH w (fH w (fH w 281474976710656 37154696925806592)
    25332747903959040) 15762598695796736) 8444249301319680) 3377699720527872) 562949953421312
/-- `2 d^2 / S`. -/
def fSq (d : ℕ) : ℕ := Nat.div (Nat.mul d d) 140737488355328
/-- `|b - S|`. -/
def fAbs (b : ℕ) : ℕ := Nat.add (Nat.sub b 281474976710656) (Nat.sub 281474976710656 b)
/-- `S (1 + cos (2 π u / M))` for `u < M`. -/
def fcos (u : ℕ) : ℕ := fSq (fAbs (fSq (fAbs (fSq (fC (fW (fZ u)))))))

theorem nat_div_bounds (a d : ℕ) (hd : 0 < d) :
    ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / d ∧ (a : ℝ) / d < ((a / d : ℕ) : ℝ) + 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · rw [le_div_iff₀ hd']
    exact_mod_cast Nat.div_mul_le_self a d
  · rw [div_lt_iff₀ hd']
    have h : a < a / d * d + d := Nat.lt_div_mul_add hd
    have h' : (a : ℝ) < ((a / d : ℕ) : ℝ) * d + d := by exact_mod_cast h
    linarith

/-- One Horner step in natural numbers against the real step `x ↦ 1 - w x / k`. -/
theorem fH_spec {S : ℕ} (hS : 0 < S) {W q k : ℕ} (hk : 0 < k) {w x ew ex : ℝ}
    (hW : |w * S - W| ≤ ew) (hq : |x * S - q| ≤ ex) (hWS : W ≤ S) (hqS : q ≤ S)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(1 - w * x / k) * S - ((S - W * q / (k * S) : ℕ) : ℝ)| ≤ (ew + ex) / k + 1 ∧
      S - W * q / (k * S) ≤ S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hew : 0 ≤ ew := (abs_nonneg _).trans hW
  have hex : 0 ≤ ex := (abs_nonneg _).trans hq
  have hWS' : (W : ℝ) ≤ S := by exact_mod_cast hWS
  have hF : W * q / (k * S) ≤ S := by
    apply Nat.div_le_of_le_mul
    calc W * q ≤ S * S := Nat.mul_le_mul hWS hqS
      _ ≤ k * S * S := by nlinarith
  refine ⟨?_, Nat.sub_le _ _⟩
  rw [Nat.cast_sub hF]
  obtain ⟨f1, f2⟩ := nat_div_bounds (W * q) (k * S) (by positivity)
  push_cast at f1 f2
  have h1 : |(W : ℝ) * q - (w * S) * (x * S)| ≤ S * ex + S * ew := by
    have e : (W : ℝ) * q - (w * S) * (x * S) = W * (q - x * S) + (x * S) * (W - w * S) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 : |(W : ℝ)| * |(q : ℝ) - x * S| ≤ S * ex := by
      apply mul_le_mul _ _ (abs_nonneg _) hS'.le
      · rw [abs_of_nonneg (by positivity)]; exact hWS'
      · rw [abs_sub_comm]; exact hq
    have a2 : |x * S| * |(W : ℝ) - w * S| ≤ S * ew := by
      apply mul_le_mul _ _ (abs_nonneg _) hS'.le
      · rw [abs_of_nonneg (by positivity)]; nlinarith
      · rw [abs_sub_comm]; exact hW
    linarith
  have h2 : |(W : ℝ) * q / (k * S) - w * x * S / k| ≤ (ew + ex) / k := by
    have e : (W : ℝ) * q / (k * S) - w * x * S / k = ((W : ℝ) * q - (w * S) * (x * S)) / (k * S) := by
      field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < k * S), div_le_div_iff₀ (by positivity) hk']
    nlinarith
  have h3 := abs_le.mp h2
  have e0 : (1 - w * x / (k : ℝ)) * S = S - w * x * S / k := by ring
  rw [e0, abs_le]
  constructor <;> linarith [h3.1, h3.2]

/-- `fH_spec` for the function `fH` itself (scale `2^48`). -/
theorem fH_spec' {W q k kS : ℕ} (hk : 0 < k) (hkS : kS = k * 281474976710656) {w x ew ex : ℝ}
    (hW : |w * (281474976710656 : ℕ) - W| ≤ ew) (hq : |x * (281474976710656 : ℕ) - q| ≤ ex)
    (hWS : W ≤ 281474976710656) (hqS : q ≤ 281474976710656) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(1 - w * x / k) * (281474976710656 : ℕ) - (fH W q kS : ℝ)| ≤ (ew + ex) / k + 1 ∧
      fH W q kS ≤ 281474976710656 := by
  subst hkS
  exact fH_spec (by norm_num) hk hW hq hWS hqS hx0 hx1

/-- Squaring with the factor `2 / S` in natural numbers. -/
theorem fSq_spec {S Sh : ℕ} (hS : S = 2 * Sh) (hSh : 0 < Sh) {d : ℕ} {δ e : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hd : |(d : ℝ) - S * δ| ≤ e) :
    |((d * d / Sh : ℕ) : ℝ) - S * (2 * δ ^ 2)| ≤ 4 * e + 2 * e ^ 2 / S + 1 := by
  have hSh' : (0 : ℝ) < Sh := by exact_mod_cast hSh
  have hSr : (S : ℝ) = 2 * Sh := by exact_mod_cast hS
  have hS' : (0 : ℝ) < S := by linarith
  have he : 0 ≤ e := (abs_nonneg _).trans hd
  obtain ⟨f1, f2⟩ := nat_div_bounds (d * d) Sh hSh
  push_cast at f1 f2
  have hd' := abs_le.mp hd
  have hdn : (0 : ℝ) ≤ d := by positivity
  have h1 : |(d : ℝ) * d - (S * δ) * (S * δ)| ≤ e * (2 * S + e) := by
    have e1 : (d : ℝ) * d - (S * δ) * (S * δ) = (d - S * δ) * (d + S * δ) := by ring
    rw [e1, abs_mul]
    apply mul_le_mul hd _ (abs_nonneg _) he
    rw [abs_of_nonneg (by positivity)]
    nlinarith [hd'.2]
  have h2 : |(d : ℝ) * d / Sh - S * (2 * δ ^ 2)| ≤ 4 * e + 2 * e ^ 2 / S := by
    have e2 : (d : ℝ) * d / Sh - S * (2 * δ ^ 2) = ((d : ℝ) * d - (S * δ) * (S * δ)) * (2 / S) := by
      rw [hSr]; field_simp
    have e3 : 4 * e + 2 * e ^ 2 / S = e * (2 * S + e) * (2 / (S : ℝ)) := by
      field_simp <;> ring
    rw [e2, e3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / S)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2]

theorem fAbs_cast (S b : ℕ) : (((b - S) + (S - b) : ℕ) : ℝ) = |(b : ℝ) - S| := by
  rcases le_total b S with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by
      have : (b : ℝ) ≤ S := by exact_mod_cast h
      linarith)]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by
      have : (S : ℝ) ≤ b := by exact_mod_cast h
      linarith)]

/-- The cosine series with the factor `|z|^(2m)` kept in the remainder. -/
theorem cos_taylor_bound' {z : ℝ} (hz : |z| ≤ 1) (m : ℕ) (hm : 0 < m) :
    |Real.cos z - ∑ i ∈ Finset.range m, (-1) ^ i * z ^ (2 * i) / (2 * i).factorial|
      ≤ |z| ^ (2 * m) * (2 / (2 * m).factorial) := by
  have hn : 0 < 2 * m := by omega
  have hw1 : ‖(z : ℂ) * Complex.I‖ ≤ 1 := by simpa using hz
  have hw2 : ‖-(z : ℂ) * Complex.I‖ ≤ 1 := by simpa using hz
  have n1 : ‖(z : ℂ) * Complex.I‖ = |z| := by simp
  have n2 : ‖-(z : ℂ) * Complex.I‖ = |z| := by simp
  have b1 := Complex.exp_bound hw1 hn
  have b2 := Complex.exp_bound hw2 hn
  rw [n1] at b1
  rw [n2] at b2
  have hK : ((2 * m).succ : ℝ) * (((2 * m).factorial : ℝ) * ((2 * m : ℕ) : ℝ))⁻¹
      ≤ 2 / (2 * m).factorial := by
    have hf : (0 : ℝ) < (2 * m).factorial := by positivity
    have hm' : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hn
    rw [mul_inv, ← mul_assoc, div_eq_mul_inv, mul_comm _ ((2 * m).factorial : ℝ)⁻¹,
      mul_assoc, mul_comm (2 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hf.le)
    rw [Nat.succ_eq_add_one, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    push_cast
    push_cast at hm'
    linarith
  have hp : (0 : ℝ) ≤ |z| ^ (2 * m) := by positivity
  have c1 := b1.trans (mul_le_mul_of_nonneg_left hK hp)
  have c2 := b2.trans (mul_le_mul_of_nonneg_left hK hp)
  have hcos : ((Real.cos z - ∑ i ∈ Finset.range m, (-1) ^ i * z ^ (2 * i) / (2 * i).factorial : ℝ) : ℂ)
      = ((Complex.exp ((z : ℂ) * Complex.I) -
          ∑ k ∈ Finset.range (2 * m), ((z : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) +
        (Complex.exp (-(z : ℂ) * Complex.I) -
          ∑ k ∈ Finset.range (2 * m), (-(z : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))) / 2 := by
    have := exp_sum_pair z m
    rw [Complex.ofReal_sub, Complex.ofReal_cos, Complex.cos]
    linear_combination (1 / 2 : ℂ) * this
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcos, norm_div]
  have := norm_add_le
    (Complex.exp ((z : ℂ) * Complex.I) -
      ∑ k ∈ Finset.range (2 * m), ((z : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
    (Complex.exp (-(z : ℂ) * Complex.I) -
      ∑ k ∈ Finset.range (2 * m), (-(z : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
  rw [show ‖(2 : ℂ)‖ = 2 by simp, div_le_iff₀ (by norm_num)]
  linarith

/-- The six Horner steps are the cosine polynomial of degree 12. -/
theorem horner_cos (z : ℝ) :
    1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * 1 / (132 : ℕ))
      / (90 : ℕ)) / (56 : ℕ)) / (30 : ℕ)) / (12 : ℕ)) / (2 : ℕ)
    = ∑ i ∈ Finset.range 7, (-1) ^ i * z ^ (2 * i) / (2 * i).factorial := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
/-- The natural-number cosine: `fcos u` is `S (1 + cos (2 π u / M))` within 14500 units. -/
theorem fcos_spec (u : ℕ) (hu : u < 79228162514264337593543950336) :
    |(fcos u : ℝ) - 281474976710656 *
      (1 + Real.cos (2 * Real.pi * (u / 79228162514264337593543950336)))| ≤ 14500 := by
  have hπ1 := Real.pi_gt_d20
  have hπ2 := Real.pi_lt_d20
  have hu' : (u : ℝ) < 79228162514264337593543950336 := by exact_mod_cast hu
  have hu0 : (0 : ℝ) ≤ u := by positivity
  set z : ℝ := Real.pi / 4 * (u / 79228162514264337593543950336) with hz
  have hz0 : 0 ≤ z := by positivity
  have hzq : z ≤ Real.pi / 4 := by
    rw [hz]
    have : (u : ℝ) / 79228162514264337593543950336 ≤ 1 := by
      rw [div_le_one (by norm_num)]; exact hu'.le
    nlinarith [Real.pi_pos]
  have hz1 : z ≤ 7854 / 10000 := by linarith
  -- Z
  have hZ1 : fZ u = u * 221069929750889 / 79228162514264337593543950336 := rfl
  obtain ⟨g1, g2⟩ := nat_div_bounds (u * 221069929750889) 79228162514264337593543950336 (by norm_num)
  rw [← hZ1] at g1 g2
  push_cast at g1 g2
  have hZ : |z * (281474976710656 : ℕ) - (fZ u : ℝ)| ≤ 2 := by
    have e : (u : ℝ) * 221069929750889 / 79228162514264337593543950336 - z * 281474976710656
        = (u / 79228162514264337593543950336) * (221069929750889 - Real.pi / 4 * 281474976710656) := by
      rw [hz]; ring
    have hc : |(221069929750889 : ℝ) - Real.pi / 4 * 281474976710656| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hr : |(u : ℝ) / 79228162514264337593543950336| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]; exact hu'.le
    have h1 : |(u : ℝ) * 221069929750889 / 79228162514264337593543950336 - z * 281474976710656| ≤ 1 := by
      rw [e, abs_mul]
      exact (mul_le_mul hr hc (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h1' := abs_le.mp h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [h1'.1, h1'.2]
  have hZS : fZ u ≤ 281474976710656 := by
    have : (fZ u : ℝ) ≤ 281474976710656 := by
      have := (abs_le.mp hZ).1
      push_cast at this
      nlinarith
    exact_mod_cast this
  -- W
  have hW1 : fW (fZ u) = fZ u * fZ u / 281474976710656 := rfl
  obtain ⟨g3, g4⟩ := nat_div_bounds (fZ u * fZ u) 281474976710656 (by norm_num)
  rw [← hW1] at g3 g4
  push_cast at g3 g4
  have hZS' : (fZ u : ℝ) ≤ 281474976710656 := by exact_mod_cast hZS
  have hZ0 : (0 : ℝ) ≤ (fZ u : ℝ) := by positivity
  have hW : |z ^ 2 * (281474976710656 : ℕ) - (fW (fZ u) : ℝ)| ≤ 5 := by
    have hZ' := abs_le.mp hZ
    push_cast at hZ' ⊢
    have hd : |(fZ u : ℝ) * fZ u - (z * 281474976710656) * (z * 281474976710656)|
        ≤ 2 * (2 * 281474976710656) := by
      have e : (fZ u : ℝ) * fZ u - (z * 281474976710656) * (z * 281474976710656)
          = (fZ u - z * 281474976710656) * (fZ u + z * 281474976710656) := by ring
      rw [e, abs_mul]
      apply mul_le_mul _ _ (abs_nonneg _) (by norm_num)
      · rw [abs_le]; constructor <;> linarith [hZ'.1, hZ'.2]
      · rw [abs_of_nonneg (by positivity)]; nlinarith
    have hd' := abs_le.mp hd
    rw [abs_le]
    constructor
    · have : z ^ 2 * 281474976710656
          = (z * 281474976710656) * (z * 281474976710656) / 281474976710656 := by
        field_simp
      rw [this]
      have : (fW (fZ u) : ℝ) ≤ ((fZ u : ℝ) * fZ u) / 281474976710656 := g3
      have : ((fZ u : ℝ) * fZ u) / 281474976710656
          - (z * 281474976710656) * (z * 281474976710656) / 281474976710656 ≤ 4 := by
        rw [← sub_div, div_le_iff₀ (by norm_num)]; linarith [hd'.2]
      linarith
    · have : z ^ 2 * 281474976710656
          = (z * 281474976710656) * (z * 281474976710656) / 281474976710656 := by
        field_simp
      rw [this]
      have : (z * 281474976710656) * (z * 281474976710656) / 281474976710656
          - ((fZ u : ℝ) * fZ u) / 281474976710656 ≤ 4 := by
        rw [← sub_div, div_le_iff₀ (by norm_num)]; linarith [hd'.1]
      linarith
  have hWS : fW (fZ u) ≤ 281474976710656 := by
    rw [hW1]
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul hZS hZS
  have hw0 : (0 : ℝ) ≤ z ^ 2 := by positivity
  have hw1 : z ^ 2 ≤ 1 := by nlinarith
  -- Horner steps
  have s0 : |(1 : ℝ) * (281474976710656 : ℕ) - ((281474976710656 : ℕ) : ℝ)| ≤ 0 := by simp
  obtain ⟨t6, l6⟩ := fH_spec' (k := 132) (kS := 37154696925806592) (by norm_num) (by norm_num)
    hW s0 hWS le_rfl zero_le_one le_rfl
  have x6a : (0 : ℝ) ≤ 1 - z ^ 2 * 1 / (132 : ℕ) := by push_cast; nlinarith
  have x6b : 1 - z ^ 2 * 1 / (132 : ℕ) ≤ (1 : ℝ) := by push_cast; nlinarith
  obtain ⟨t5, l5⟩ := fH_spec' (k := 90) (kS := 25332747903959040) (by norm_num) (by norm_num)
    hW t6 hWS l6 x6a x6b
  have x5a : (0 : ℝ) ≤ 1 - z ^ 2 * (1 - z ^ 2 * 1 / (132 : ℕ)) / (90 : ℕ) := by
    push_cast at x6a x6b ⊢; nlinarith
  have x5b : 1 - z ^ 2 * (1 - z ^ 2 * 1 / (132 : ℕ)) / (90 : ℕ) ≤ (1 : ℝ) := by
    push_cast at x6a x6b ⊢
    have : 0 ≤ z ^ 2 * (1 - z ^ 2 * 1 / 132) := mul_nonneg hw0 x6a
    linarith
  obtain ⟨t4, l4⟩ := fH_spec' (k := 56) (kS := 15762598695796736) (by norm_num) (by norm_num)
    hW t5 hWS l5 x5a x5b
  have x4a : (0 : ℝ) ≤ 1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * 1 / (132 : ℕ)) / (90 : ℕ)) / (56 : ℕ) := by
    push_cast at x5a x5b ⊢; nlinarith
  have x4b : 1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * 1 / (132 : ℕ)) / (90 : ℕ)) / (56 : ℕ) ≤ (1 : ℝ) := by
    push_cast at x5a x5b ⊢
    have : 0 ≤ z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * 1 / 132) / 90) := mul_nonneg hw0 x5a
    linarith
  obtain ⟨t3, l3⟩ := fH_spec' (k := 30) (kS := 8444249301319680) (by norm_num) (by norm_num)
    hW t4 hWS l4 x4a x4b
  have x3a : (0 : ℝ) ≤ 1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * 1 / (132 : ℕ)) / (90 : ℕ))
      / (56 : ℕ)) / (30 : ℕ) := by
    push_cast at x4a x4b ⊢; nlinarith
  have x3b : 1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * 1 / (132 : ℕ)) / (90 : ℕ))
      / (56 : ℕ)) / (30 : ℕ) ≤ (1 : ℝ) := by
    push_cast at x4a x4b ⊢
    have : 0 ≤ z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * 1 / 132) / 90) / 56) :=
      mul_nonneg hw0 x4a
    linarith
  obtain ⟨t2, l2⟩ := fH_spec' (k := 12) (kS := 3377699720527872) (by norm_num) (by norm_num)
    hW t3 hWS l3 x3a x3b
  have x2a : (0 : ℝ) ≤ 1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * 1 / (132 : ℕ))
      / (90 : ℕ)) / (56 : ℕ)) / (30 : ℕ)) / (12 : ℕ) := by
    push_cast at x3a x3b ⊢; nlinarith
  have x2b : 1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * 1 / (132 : ℕ))
      / (90 : ℕ)) / (56 : ℕ)) / (30 : ℕ)) / (12 : ℕ) ≤ (1 : ℝ) := by
    push_cast at x3a x3b ⊢
    have : 0 ≤ z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * (1 - z ^ 2 * 1 / 132) / 90) / 56) / 30) :=
      mul_nonneg hw0 x3a
    linarith
  obtain ⟨t1, l1⟩ := fH_spec' (k := 2) (kS := 562949953421312) (by norm_num) (by norm_num)
    hW t2 hWS l2 x2a x2b
  have hC1 : fC (fW (fZ u)) = fH (fW (fZ u)) (fH (fW (fZ u)) (fH (fW (fZ u)) (fH (fW (fZ u))
      (fH (fW (fZ u)) (fH (fW (fZ u)) 281474976710656 37154696925806592)
      25332747903959040) 15762598695796736) 8444249301319680) 3377699720527872)
      562949953421312 := rfl
  rw [← hC1, horner_cos] at t1
  rw [← hC1] at l1
  -- the series remainder
  have hzabs : |z| ≤ 1 := by rw [abs_of_nonneg hz0]; linarith
  have hrem := cos_taylor_bound' hzabs 7 (by norm_num)
  have hpow : |z| ^ (2 * 7) ≤ 34 / 1000 := by
    rw [abs_of_nonneg hz0]
    calc z ^ (2 * 7) ≤ (7854 / 10000 : ℝ) ^ (2 * 7) := pow_le_pow_left₀ hz0 hz1 _
      _ ≤ 34 / 1000 := by norm_num
  have hrem' : |Real.cos z - ∑ i ∈ Finset.range 7, (-1) ^ i * z ^ (2 * i) / (2 * i).factorial|
      ≤ 34 / 1000 * (2 / (2 * 7).factorial) :=
    hrem.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
  have hfac : ((2 * 7).factorial : ℝ) = 87178291200 := by
    have h14 : (2 * 7).factorial = 87178291200 := by rfl
    rw [h14]
    norm_num
  rw [hfac] at hrem'
  have hc : |(fC (fW (fZ u)) : ℝ) - (281474976710656 : ℕ) * Real.cos z| ≤ 225 := by
    have a1 := abs_le.mp t1
    have a2 := abs_le.mp hrem'
    push_cast at a1 ⊢
    rw [abs_le]
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]
  -- the three doublings
  have hzπ : z ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hcz0 : 0 ≤ Real.cos z := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hzπ
  have hcz1 : Real.cos z ≤ 1 := Real.cos_le_one z
  have hSh : (281474976710656 : ℕ) = 2 * 140737488355328 := by norm_num
  have d1 := fSq_spec hSh (by norm_num) hcz0 hcz1 hc
  have hb1 : fSq (fC (fW (fZ u))) = fC (fW (fZ u)) * fC (fW (fZ u)) / 140737488355328 := rfl
  rw [← hb1] at d1
  have e1 : (2 : ℝ) * Real.cos z ^ 2 = 1 + Real.cos (2 * z) := by rw [Real.cos_sq z]; ring
  rw [e1] at d1
  have d1' : |(fSq (fC (fW (fZ u))) : ℝ) - (281474976710656 : ℕ) * (1 + Real.cos (2 * z))| ≤ 902 := by
    refine d1.trans ?_
    push_cast
    norm_num
  -- second
  have hA2 : fAbs (fSq (fC (fW (fZ u))))
      = (fSq (fC (fW (fZ u))) - 281474976710656) + (281474976710656 - fSq (fC (fW (fZ u)))) := rfl
  have hd2 : |(fAbs (fSq (fC (fW (fZ u)))) : ℝ) - (281474976710656 : ℕ) * (|Real.cos (2 * z)|)| ≤ 902 := by
    rw [hA2, fAbs_cast]
    have : ((281474976710656 : ℕ) : ℝ) * |Real.cos (2 * z)|
        = |((281474976710656 : ℕ) : ℝ) * Real.cos (2 * z)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < ((281474976710656 : ℕ) : ℝ))]
    rw [this]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    have e : (fSq (fC (fW (fZ u))) : ℝ) - ((281474976710656 : ℕ) : ℝ)
        - ((281474976710656 : ℕ) : ℝ) * Real.cos (2 * z)
        = (fSq (fC (fW (fZ u))) : ℝ) - (281474976710656 : ℕ) * (1 + Real.cos (2 * z)) := by ring
    rw [e]
    exact d1'
  have d2 := fSq_spec hSh (by norm_num) (abs_nonneg _) (Real.abs_cos_le_one _) hd2
  have hb2 : fSq (fAbs (fSq (fC (fW (fZ u)))))
      = fAbs (fSq (fC (fW (fZ u)))) * fAbs (fSq (fC (fW (fZ u)))) / 140737488355328 := rfl
  rw [← hb2] at d2
  have e2 : (2 : ℝ) * |Real.cos (2 * z)| ^ 2 = 1 + Real.cos (2 * (2 * z)) := by
    rw [sq_abs, Real.cos_sq (2 * z)]; ring
  rw [e2] at d2
  have d2' : |(fSq (fAbs (fSq (fC (fW (fZ u))))) : ℝ)
      - (281474976710656 : ℕ) * (1 + Real.cos (2 * (2 * z)))| ≤ 3610 := by
    refine d2.trans ?_
    push_cast
    norm_num
  -- third
  have hA3 : fAbs (fSq (fAbs (fSq (fC (fW (fZ u))))))
      = (fSq (fAbs (fSq (fC (fW (fZ u))))) - 281474976710656)
        + (281474976710656 - fSq (fAbs (fSq (fC (fW (fZ u)))))) := rfl
  have hd3 : |(fAbs (fSq (fAbs (fSq (fC (fW (fZ u)))))) : ℝ)
      - (281474976710656 : ℕ) * (|Real.cos (2 * (2 * z))|)| ≤ 3610 := by
    rw [hA3, fAbs_cast]
    have : ((281474976710656 : ℕ) : ℝ) * |Real.cos (2 * (2 * z))|
        = |((281474976710656 : ℕ) : ℝ) * Real.cos (2 * (2 * z))| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < ((281474976710656 : ℕ) : ℝ))]
    rw [this]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    have e : (fSq (fAbs (fSq (fC (fW (fZ u))))) : ℝ) - ((281474976710656 : ℕ) : ℝ)
        - ((281474976710656 : ℕ) : ℝ) * Real.cos (2 * (2 * z))
        = (fSq (fAbs (fSq (fC (fW (fZ u))))) : ℝ)
          - (281474976710656 : ℕ) * (1 + Real.cos (2 * (2 * z))) := by ring
    rw [e]
    exact d2'
  have d3 := fSq_spec hSh (by norm_num) (abs_nonneg _) (Real.abs_cos_le_one _) hd3
  have hb3 : fcos u = fAbs (fSq (fAbs (fSq (fC (fW (fZ u))))))
      * fAbs (fSq (fAbs (fSq (fC (fW (fZ u)))))) / 140737488355328 := rfl
  rw [← hb3] at d3
  have e3 : (2 : ℝ) * |Real.cos (2 * (2 * z))| ^ 2 = 1 + Real.cos (2 * (2 * (2 * z))) := by
    rw [sq_abs, Real.cos_sq (2 * (2 * z))]; ring
  rw [e3] at d3
  have e8 : 2 * (2 * (2 * z)) = 2 * Real.pi * (u / 79228162514264337593543950336) := by
    rw [hz]; ring
  rw [e8] at d3
  refine (le_of_eq ?_).trans (d3.trans ?_)
  · push_cast; rfl
  · push_cast
    norm_num

end Fx


namespace Fx

/-! ### The main sum in natural numbers -/

/-- The phase modulus `2^96`. -/
def Mf : ℕ := 79228162514264337593543950336
/-- The value scale `2^48`. -/
def Sf : ℕ := 281474976710656

theorem Mf_pos : (0 : ℝ) < (Mf : ℝ) := by unfold Mf; norm_num
theorem Sf_pos : (0 : ℝ) < (Sf : ℝ) := by unfold Sf; norm_num

theorem fcos_spec' (u : ℕ) (hu : u < Mf) :
    |(fcos u : ℝ) - Sf * (1 + Real.cos (2 * Real.pi * (u / Mf)))| ≤ 14500 := by
  have h := fcos_spec u hu
  unfold Mf Sf
  push_cast
  exact h

/-- The sum over the first `k` rows `(B, w)` of a table: `(∑ fcos(u_n) w_n, ∑ w_n)` with
`u_n = (th + T B_n) mod M`. -/
noncomputable def fsum (th T : ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ × ℕ :=
  List.rec (fun _ => (0, 0))
    (fun e _ ih k => Nat.rec (0, 0)
      (fun k' _ =>
        (Nat.add (Nat.mul (fcos (Nat.mod (Nat.add th (Nat.mul T e.1))
            79228162514264337593543950336)) e.2) (ih k').1,
          Nat.add e.2 (ih k').2)) k) l

theorem fsum_nil (th T k : ℕ) : fsum th T [] k = (0, 0) := rfl
theorem fsum_zero (th T : ℕ) (e : ℕ × ℕ) (l : List (ℕ × ℕ)) : fsum th T (e :: l) 0 = (0, 0) := rfl
theorem fsum_succ (th T : ℕ) (e : ℕ × ℕ) (l : List (ℕ × ℕ)) (k : ℕ) :
    fsum th T (e :: l) (k + 1) =
      (fcos ((th + T * e.1) % Mf) * e.2 + (fsum th T l k).1, e.2 + (fsum th T l k).2) := rfl

/-- A table row for `n`: `e.1` is `-M log n / (2 π D)` modulo `M` within `ρ`, and `e.2` is
`S / √n` within 4. -/
def RowF (D ρ n : ℕ) (e : ℕ × ℕ) : Prop :=
  (∃ j : ℤ, |(e.1 : ℝ) + Mf * (Real.log n / (2 * Real.pi * D)) - j * Mf| ≤ ρ) ∧
  |(e.2 : ℝ) - Sf / √(n : ℝ)| ≤ 4

def TabF (D ρ : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | n, e :: l => RowF D ρ n e ∧ TabF D ρ (n + 1) l

theorem TabF.append {D ρ : ℕ} : ∀ (l1 l2 : List (ℕ × ℕ)) (n : ℕ), TabF D ρ n l1 →
    TabF D ρ (n + l1.length) l2 → TabF D ρ n (l1 ++ l2)
  | [], l2, n, _, h2 => by simpa using h2
  | e :: l1, l2, n, h1, h2 => by
    refine ⟨h1.1, TabF.append l1 l2 (n + 1) h1.2 ?_⟩
    rw [List.length_cons] at h2
    rwa [show n + 1 + l1.length = n + (l1.length + 1) by omega]

/-- `th` is the phase `y` (in turns) modulo 1 at scale `M`, within `eth`. -/
def PhaseF (th eth : ℕ) (y : ℝ) : Prop := ∃ j : ℤ, |(th : ℝ) - Mf * (y - j)| ≤ eth

/-- One term: the natural-number cosine of the reduced phase against the real cosine. -/
theorem fterm_spec {D ρ n : ℕ} (hD : 0 < D) {e : ℕ × ℕ} (he : RowF D ρ n e) {th eth : ℕ}
    {θ : ℝ} (hth : PhaseF th eth (θ / (2 * Real.pi))) (T : ℕ) :
    |(fcos ((th + T * e.1) % Mf) : ℝ) - Sf * (1 + Real.cos (θ - (T : ℝ) / D * Real.log n))|
      ≤ 14500 + Sf * (2 * Real.pi * ((eth + ρ * T) / Mf)) := by
  have hM := Mf_pos
  have hSf := Sf_pos
  have hπ := Real.pi_pos
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨j0, h0⟩ := hth
  obtain ⟨⟨j1, h1⟩, -⟩ := he
  set u : ℕ := (th + T * e.1) % Mf with hu
  have hMn : 0 < Mf := by unfold Mf; norm_num
  have hult : u < Mf := Nat.mod_lt _ hMn
  have hdm : Mf * ((th + T * e.1) / Mf) + u = th + T * e.1 := Nat.div_add_mod _ _
  set q : ℕ := (th + T * e.1) / Mf with hq
  have hdm' : (Mf : ℝ) * q + u = th + T * e.1 := by exact_mod_cast hdm
  set φ : ℝ := θ - (T : ℝ) / D * Real.log n with hφ
  -- the reduced phase
  set δ : ℝ := ((u : ℝ) - Mf * (φ / (2 * Real.pi) - ((j0 - T * j1 + q : ℤ) : ℝ))) / Mf with hδ
  have hδ1 : |δ| ≤ (eth + ρ * T) / Mf := by
    rw [hδ, abs_div, abs_of_pos hM]
    apply div_le_div_of_nonneg_right _ hM.le
    have e1 : (u : ℝ) - Mf * (φ / (2 * Real.pi) - ((j0 - T * j1 + q : ℤ) : ℝ))
        = ((th : ℝ) - Mf * (θ / (2 * Real.pi) - j0))
          + T * ((e.1 : ℝ) + Mf * (Real.log n / (2 * Real.pi * D)) - j1 * Mf) := by
      have : (u : ℝ) = th + T * e.1 - Mf * q := by linarith
      rw [this, hφ]
      push_cast
      field_simp
      ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (T : ℝ))]
    have : (T : ℝ) * |(e.1 : ℝ) + Mf * (Real.log n / (2 * Real.pi * D)) - j1 * Mf| ≤ T * ρ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hang : 2 * Real.pi * ((u : ℝ) / Mf)
      = φ + 2 * Real.pi * δ - ((j0 - T * j1 + q : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hδ]
    field_simp
    ring
  have hcos : |Real.cos (2 * Real.pi * ((u : ℝ) / Mf)) - Real.cos φ|
      ≤ 2 * Real.pi * ((eth + ρ * T) / Mf) := by
    rw [hang, Real.cos_sub_int_mul_two_pi]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [show φ + 2 * Real.pi * δ - φ = 2 * Real.pi * δ by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left hδ1 (by positivity)
  have hf := fcos_spec' u hult
  have a1 := abs_le.mp hf
  have a2 := abs_le.mp hcos
  rw [abs_le]
  constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]

/-- The sum of `k` terms. -/
theorem fsum_spec {D ρ : ℕ} (hD : 0 < D) {th eth : ℕ} {θ : ℝ}
    (hth : PhaseF th eth (θ / (2 * Real.pi))) (T : ℕ) {E : ℝ}
    (hE : 14500 + Sf * (2 * Real.pi * ((eth + ρ * T) / Mf)) ≤ E) :
    ∀ (l : List (ℕ × ℕ)) (n k : ℕ), TabF D ρ n l → k ≤ l.length →
      |((fsum th T l k).1 : ℝ) - Sf * Sf * ∑ i ∈ Finset.range k,
          (1 + Real.cos (θ - (T : ℝ) / D * Real.log ((n + i : ℕ) : ℝ))) / √((n + i : ℕ) : ℝ)|
        ≤ E * (fsum th T l k).2 + 8 * Sf * k ∧
      |((fsum th T l k).2 : ℝ) - Sf * ∑ i ∈ Finset.range k, 1 / √((n + i : ℕ) : ℝ)| ≤ 4 * k
  | [], n, k, _, hk => by
    have : k = 0 := by simpa using hk
    subst this
    simp [fsum_nil]
  | e :: l, n, 0, _, _ => by simp [fsum_zero]
  | e :: l, n, k + 1, h, hk => by
    have hSf := Sf_pos
    obtain ⟨ih1, ih2⟩ := fsum_spec hD hth T hE l (n + 1) k h.2 (by simpa using hk)
    have ht := (fterm_spec hD h.1 hth T).trans hE
    have hw := h.1.2
    rw [fsum_succ, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have e1 : ∀ i : ℕ, ((n + (i + 1) : ℕ) : ℝ) = ((n + 1 + i : ℕ) : ℝ) := fun i => by
      congr 1; omega
    simp only [e1]
    set c : ℝ := Real.cos (θ - (T : ℝ) / D * Real.log (n : ℝ)) with hc
    set s1 : ℝ := ∑ i ∈ Finset.range k,
      (1 + Real.cos (θ - (T : ℝ) / D * Real.log ((n + 1 + i : ℕ) : ℝ))) / √((n + 1 + i : ℕ) : ℝ)
    set s2 : ℝ := ∑ i ∈ Finset.range k, 1 / √((n + 1 + i : ℕ) : ℝ)
    set fc : ℕ := fcos ((th + T * e.1) % Mf)
    have hc1 : -1 ≤ c := Real.neg_one_le_cos _
    have hc2 : c ≤ 1 := Real.cos_le_one _
    have hw0 : (0 : ℝ) ≤ (e.2 : ℝ) := by positivity
    have hE0 : 0 ≤ E := (abs_nonneg _).trans ht
    have a1 := abs_le.mp ht
    have a2 := abs_le.mp hw
    have b1 := abs_le.mp ih1
    have b2 := abs_le.mp ih2
    -- the head term
    have hterm : |(fc : ℝ) * e.2 - Sf * Sf * ((1 + c) / √(n : ℝ))| ≤ E * e.2 + 8 * Sf := by
      have e2 : (fc : ℝ) * e.2 - Sf * Sf * ((1 + c) / √(n : ℝ))
          = ((fc : ℝ) - Sf * (1 + c)) * e.2 + Sf * (1 + c) * ((e.2 : ℝ) - Sf / √(n : ℝ)) := by ring
      rw [e2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ Sf * (1 + c))]
      have t1 : |(fc : ℝ) - Sf * (1 + c)| * e.2 ≤ E * e.2 := mul_le_mul_of_nonneg_right ht hw0
      have t2 : (Sf : ℝ) * (1 + c) * |(e.2 : ℝ) - Sf / √(n : ℝ)| ≤ Sf * 2 * 4 := by
        apply mul_le_mul _ hw (abs_nonneg _) (by positivity)
        nlinarith
      linarith
    have c1 := abs_le.mp hterm
    push_cast
    have x1 : (Sf : ℝ) * Sf * (s1 + (1 + c) / √(n : ℝ))
        = Sf * Sf * s1 + Sf * Sf * ((1 + c) / √(n : ℝ)) := by ring
    have x2 : (Sf : ℝ) * (s2 + 1 / √(n : ℝ)) = Sf * s2 + Sf / √(n : ℝ) := by ring
    have x3 : E * ((e.2 : ℝ) + ((fsum th T l k).2 : ℝ)) = E * e.2 + E * (fsum th T l k).2 := by ring
    have x4 : 8 * (Sf : ℝ) * ((k : ℝ) + 1) = 8 * Sf * k + 8 * Sf := by ring
    rw [x1, x2, x3, x4]
    constructor
    · rw [abs_le]
      constructor <;> linarith [c1.1, c1.2, b1.1, b1.2]
    · rw [abs_le]
      constructor <;> linarith [a2.1, a2.2, b2.1, b2.2]

/-- The ball, at scale `S = 2^48`, for the main sum over the first `k` rows. `eth` is the error
of the phase and `ρ` the tolerance of the table. -/
noncomputable def fsumBall (th eth T ρ : ℕ) (l : List (ℕ × ℕ)) (k : ℕ) : Ball :=
  ⟨Int.ofNat ((fsum th T l k).1 / Sf) - Int.ofNat (fsum th T l k).2,
    Int.ofNat ((14501 + 7 * Sf * (eth + ρ * T) / Mf) * (fsum th T l k).2 / Sf + 12 * k + 3)⟩

theorem fsumBall_valid {D ρ : ℕ} (hD : 0 < D) {th eth : ℕ} {θ : ℝ}
    (hth : PhaseF th eth (θ / (2 * Real.pi))) (T : ℕ) (l : List (ℕ × ℕ)) (n k : ℕ)
    (htab : TabF D ρ n l) (hk : k ≤ l.length) :
    Valid (Sf : ℤ) (fsumBall th eth T ρ l k)
      (∑ i ∈ Finset.range k,
        Real.cos (θ - (T : ℝ) / D * Real.log ((n + i : ℕ) : ℝ)) / √((n + i : ℕ) : ℝ)) := by
  have hSf := Sf_pos
  have hM := Mf_pos
  have hSfn : 0 < Sf := by unfold Sf; norm_num
  have hMn : 0 < Mf := by unfold Mf; norm_num
  set Ei : ℕ := 14501 + 7 * Sf * (eth + ρ * T) / Mf with hEi
  have hE : 14500 + (Sf : ℝ) * (2 * Real.pi * ((eth + ρ * T) / Mf)) ≤ (Ei : ℝ) := by
    obtain ⟨-, g⟩ := nat_div_bounds (7 * Sf * (eth + ρ * T)) Mf hMn
    push_cast at g
    rw [hEi]
    push_cast
    have hπ : Real.pi ≤ 3.5 := by linarith [Real.pi_lt_d20]
    have e : (Sf : ℝ) * (2 * Real.pi * ((eth + ρ * T) / Mf))
        = 2 * Real.pi * ((Sf : ℝ) * (eth + ρ * T) / Mf) := by ring
    have e' : (7 : ℝ) * Sf * (eth + ρ * T) / Mf = 7 * ((Sf : ℝ) * (eth + ρ * T) / Mf) := by ring
    have hpos : (0 : ℝ) ≤ (Sf : ℝ) * (eth + ρ * T) / Mf := by positivity
    rw [e]
    rw [e'] at g
    nlinarith
  obtain ⟨h1, h2⟩ := fsum_spec hD hth T hE l n k htab hk
  set acc : ℕ := (fsum th T l k).1
  set ws : ℕ := (fsum th T l k).2
  set s1 : ℝ := ∑ i ∈ Finset.range k,
    (1 + Real.cos (θ - (T : ℝ) / D * Real.log ((n + i : ℕ) : ℝ))) / √((n + i : ℕ) : ℝ)
  set s2 : ℝ := ∑ i ∈ Finset.range k, 1 / √((n + i : ℕ) : ℝ)
  have hsplit : ∑ i ∈ Finset.range k,
      Real.cos (θ - (T : ℝ) / D * Real.log ((n + i : ℕ) : ℝ)) / √((n + i : ℕ) : ℝ) = s1 - s2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsplit]
  obtain ⟨g1, g2⟩ := nat_div_bounds acc Sf hSfn
  obtain ⟨g3, g4⟩ := nat_div_bounds (Ei * ws) Sf hSfn
  push_cast at g3 g4
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have hacc1 : (acc : ℝ) / Sf - Sf * s1 ≤ (Ei : ℝ) * ws / Sf + 8 * k := by
    rw [div_sub' hSf.ne', div_le_iff₀ hSf]
    have : ((Ei : ℝ) * ws / Sf + 8 * k) * Sf = Ei * ws + 8 * Sf * k := by field_simp
    rw [this]
    linarith [a1.2]
  have hacc2 : -((Ei : ℝ) * ws / Sf + 8 * k) ≤ (acc : ℝ) / Sf - Sf * s1 := by
    rw [div_sub' hSf.ne', le_div_iff₀ hSf]
    have : -((Ei : ℝ) * ws / Sf + 8 * k) * Sf = -(Ei * ws + 8 * Sf * k) := by field_simp
    rw [this]
    linarith [a1.1]
  have hc : (((fsumBall th eth T ρ l k).c : ℤ) : ℝ) = ((acc / Sf : ℕ) : ℝ) - ws := by
    simp only [fsumBall, Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast]
    rfl
  have hr : (((fsumBall th eth T ρ l k).r : ℤ) : ℝ) = ((Ei * ws / Sf : ℕ) : ℝ) + 12 * k + 3 := by
    simp only [fsumBall, Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    rfl
  apply valid_of_bounds
  · rw [Int.cast_sub, hc, hr, Int.cast_natCast]
    linarith [a2.1, a2.2]
  · rw [Int.cast_add, hc, hr, Int.cast_natCast]
    linarith [a2.1, a2.2]

/-- A ball stays valid at a multiple of its scale. -/
theorem valid_rescale {S : ℤ} {b : Ball} {x : ℝ} (k : ℤ) (hk : 0 < k) (h : Valid S b x) :
    Valid (k * S) ⟨k * b.c, k * b.r⟩ x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold Valid at *
  push_cast
  rw [show x * ((k : ℝ) * S) - k * b.c = k * (x * S - b.c) by ring, abs_mul, abs_of_pos hk']
  exact mul_le_mul_of_nonneg_left h hk'.le

/-- The phase at scale `M` read off a ball for the phase in turns at scale `S`, `M = K S`. -/
theorem phase_of_valid {S : ℤ} (hS : 0 < S) (K : ℕ) (hK : (K : ℤ) * S = (Mf : ℤ)) {b : Ball}
    {y : ℝ} (h : Valid S b y) :
    PhaseF ((b.c % S).toNat * K) (b.r.toNat * K) y := by
  refine ⟨b.c / S, ?_⟩
  have hr := h.r_nonneg
  have hm : 0 ≤ b.c % S := Int.emod_nonneg _ hS.ne'
  have e1 : (((b.c % S).toNat : ℕ) : ℝ) = ((b.c % S : ℤ) : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg hm)
  have e2 : ((b.r.toNat : ℕ) : ℝ) = (b.r : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg hr)
  have e3 : ((b.c % S : ℤ) : ℝ) = b.c - S * ((b.c / S : ℤ) : ℝ) := by
    have := Int.emod_add_mul_ediv b.c S
    have h' : ((b.c % S : ℤ) : ℝ) + S * ((b.c / S : ℤ) : ℝ) = b.c := by exact_mod_cast this
    linarith
  have hKr : (K : ℝ) * S = (Mf : ℝ) := by exact_mod_cast hK
  push_cast
  rw [e1, e2, e3, ← hKr]
  have : ((b.c : ℝ) - S * ((b.c / S : ℤ) : ℝ)) * K - K * S * (y - ((b.c / S : ℤ) : ℝ))
      = -(K * (y * S - b.c)) := by ring
  rw [this, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg K)]
  rw [mul_comm (b.r : ℝ)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg K)

end Fx


namespace Fx

/-! ### Sine -/

/-- Sine of a ball: `sin x = cos (x - π / 2)`. `pi` is a ball for `π`. -/
def sinB (S : ℤ) (pi : Ball) (m : ℕ) (a : Ball) : Ball :=
  cosB S (smul 2 pi) m (sub a (divNat pi 2))

theorem sinB_valid {S : ℤ} (hS : 0 < S) {pi : Ball} (hpi : Valid S pi Real.pi) (m : ℕ)
    {a : Ball} {x : ℝ} (ha : Valid S a x) : Valid S (sinB S pi m a) (Real.sin x) := by
  have htp : Valid S (smul 2 pi) (2 * Real.pi) := by simpa using smul_valid 2 hpi
  have h := cosB_valid hS htp m (sub_valid ha (divNat_valid 2 (by norm_num) hpi))
  rw [show ((2 : ℤ) : ℝ) = 2 by norm_num, Real.cos_sub_pi_div_two] at h
  exact h

/-! ### A point of the approximant with the main sum supplied from outside -/

/-- The phase `θ(t)` of the statement. -/
noncomputable def thetaR (t : ℝ) : ℝ :=
  t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + 1 / (48 * t)

/-- Everything at one point except the main sum. -/
structure BaseData where
  t : Ball
  x : Ball
  a : Ball
  N : ℕ
  den : Ball
  rt : Ball
  rr : Ball
  bound : Ball
  th : Ball
  corr : Ball

def baseData (S : ℤ) (pi l2 : Ball) (m ml : ℕ) (num den : ℤ) : BaseData :=
  let t := ofRat S num den
  let tp := smul 2 pi
  let x := mul S t (invB S tp)
  let a := sqrtB S x
  let N := (a.c / S).toNat
  let p := sub a (ofInt S N)
  let dn := cosB S tp m (mul S tp p)
  let rt := sqrtB S a
  let st := sqrtB S t
  let rr := mul S st (sqrtB S st)
  { t := t, x := x, a := a, N := N, den := dn, rt := rt, rr := rr,
    bound := smul 5 (invB S rr),
    th := add (sub (sub (mul S (divNat t 2) (logPos S l2 ml x)) (divNat t 2)) (divNat pi 8))
      (ofRat S den (48 * num)),
    corr := mul S (invB S rt)
      (mul S (cosB S tp m (mul S tp (sub (sub (mul S p p) p) (ofRat S 1 16)))) (invB S dn)) }

/-- The side conditions of `baseData`. -/
def baseOK (S : ℤ) (pi : Ball) (d : BaseData) : Bool :=
  decide (0 < pi.c - pi.r) &&
  decide ((d.N : ℤ) * S ≤ d.a.c - d.a.r) &&
  decide (d.a.c + d.a.r < ((d.N : ℤ) + 1) * S) &&
  logPosOK S d.x &&
  (decide (0 < d.den.c - d.den.r) || decide (d.den.c + d.den.r < 0)) &&
  decide (0 < d.rt.c - d.rt.r) &&
  decide (0 < d.rr.c - d.rr.r)

/-- The final comparison, given a ball `sb` for the main sum. -/
def finishOK (d : BaseData) (sb : Ball) (sg : Bool) : Bool :=
  if sg then
    decide (d.bound.c + d.bound.r
      < (add (smul 2 sb) (smul (if d.N % 2 = 0 then -1 else 1) d.corr)).c
        - (add (smul 2 sb) (smul (if d.N % 2 = 0 then -1 else 1) d.corr)).r)
  else
    decide (d.bound.c + d.bound.r
      < -(add (smul 2 sb) (smul (if d.N % 2 = 0 then -1 else 1) d.corr)).c
        - (add (smul 2 sb) (smul (if d.N % 2 = 0 then -1 else 1) d.corr)).r)

/-- Soundness of `baseData`: the floor, the balls for `t` and `θ(t)`, and the sign condition
from any valid ball for the main sum. -/
theorem base_sound {S : ℤ} (hS : 0 < S) {pi l2 : Ball} (hpi : Valid S pi Real.pi)
    (hl2 : Valid S l2 (Real.log 2)) (m ml : ℕ) {num den : ℤ} (hnum : 0 < num) (hden : 0 < den)
    (hb : baseOK S pi (baseData S pi l2 m ml num den) = true) :
    Valid S (baseData S pi l2 m ml num den).t ((num : ℝ) / den) ∧
    Valid S (baseData S pi l2 m ml num den).th (thetaR ((num : ℝ) / den)) ∧
    ∀ (sb : Ball) (sg : Bool),
      Valid S sb (∑ n ∈ Finset.Icc 1 (baseData S pi l2 m ml num den).N,
        Real.cos (thetaR ((num : ℝ) / den) - (num : ℝ) / den * Real.log n) / √n) →
      finishOK (baseData S pi l2 m ml num den) sb sg = true →
      RSPoint ((num : ℝ) / den) (if sg then 1 else -1) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hnum' : (0 : ℝ) < num := by exact_mod_cast hnum
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  set t : ℝ := (num : ℝ) / den with ht
  have ht0 : 0 < t := div_pos hnum' hden'
  have hπ := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  set x : ℝ := t / (2 * Real.pi) with hx
  have hx0 : 0 < x := by positivity
  set a : ℝ := √x with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg x
  set d := baseData S pi l2 m ml num den with hd
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨hpipos, hfl1⟩, hfl2⟩, hlog⟩, hdn⟩, hrt⟩, hrr⟩ := hb
  set N : ℕ := d.N with hNdef
  have htp : Valid S (smul 2 pi) (2 * Real.pi) := by
    simpa using smul_valid 2 hpi
  have htB : Valid S d.t t := ofRat_valid num den hden
  have htpinv : Valid S (invB S (smul 2 pi)) (2 * Real.pi)⁻¹ := by
    apply invB_valid hS htp
    left
    have hr := hpi.r_nonneg
    simp only [smul]
    have : ((2 : ℤ).natAbs : ℤ) = 2 := rfl
    rw [this]
    omega
  have hxB : Valid S d.x x := by
    have := mul_valid hS htB htpinv
    rwa [← div_eq_mul_inv] at this
  have haB : Valid S d.a a := sqrtB_valid hS hxB
  have hfloor : ⌊a⌋₊ = N := by
    rw [Nat.floor_eq_iff ha0]
    have h1 := haB.lower
    have h2 := haB.upper
    have h1' : (((N : ℤ) * S : ℤ) : ℝ) ≤ ((d.a.c - d.a.r : ℤ) : ℝ) := by exact_mod_cast hfl1
    have h2' : ((d.a.c + d.a.r : ℤ) : ℝ) < ((((N : ℤ) + 1) * S : ℤ) : ℝ) := by exact_mod_cast hfl2
    push_cast at h1 h2 h1' h2'
    constructor
    · exact le_of_mul_le_mul_right (by linarith) hS'
    · exact lt_of_mul_lt_mul_right (by linarith) hS'.le
  have hpB : Valid S (sub d.a (ofInt S N)) (a - N) := by
    have := sub_valid haB (ofInt_valid S (N : ℤ))
    rw [Int.cast_natCast] at this
    exact this
  have hdnB : Valid S d.den (Real.cos (2 * Real.pi * (a - N))) :=
    cosB_valid hS htp m (mul_valid hS htp hpB)
  have hdn0 : Real.cos (2 * Real.pi * (a - N)) ≠ 0 := ne_zero_of_valid hS hdnB hdn
  have hrtB : Valid S d.rt (√a) := sqrtB_valid hS haB
  have hrtinv : Valid S (invB S d.rt) (x ^ (-(1 / 4 : ℝ))) := by
    rw [rpow_neg_quarter hx0.le]
    exact invB_valid hS hrtB (Or.inl hrt)
  have hrrB : Valid S d.rr (√t * √(√t)) :=
    mul_valid hS (sqrtB_valid hS htB) (sqrtB_valid hS (sqrtB_valid hS htB))
  have hbound : Valid S d.bound (5 * t ^ (-(3 / 4 : ℝ))) := by
    rw [rpow_neg_three_quarters ht0]
    have := smul_valid 5 (invB_valid hS hrrB (Or.inl hrr))
    rw [Int.cast_ofNat] at this
    exact this
  set θ : ℝ := t / 2 * Real.log x - t / 2 - Real.pi / 8 + 1 / (48 * t) with hθ
  have hθR : thetaR t = θ := rfl
  have hthB : Valid S d.th θ := by
    have h1 := divNat_valid 2 (by norm_num) htB
    have h2 := logPos_valid hS hl2 ml hxB hlog
    have h3 := divNat_valid 8 (by norm_num) hpi
    have h4 : Valid S (ofRat S den (48 * num)) (((den : ℝ)) / ((48 * num : ℤ) : ℝ)) :=
      ofRat_valid den (48 * num) (by positivity)
    have := add_valid (sub_valid (sub_valid (mul_valid hS h1 h2) h1) h3) h4
    have e : t / ((2 : ℤ) : ℝ) * Real.log x - t / ((2 : ℤ) : ℝ) - Real.pi / ((8 : ℤ) : ℝ)
        + (den : ℝ) / ((48 * num : ℤ) : ℝ) = θ := by
      rw [hθ, ht]
      push_cast
      field_simp
    rwa [e] at this
  have hcorrB : Valid S d.corr
      (x ^ (-(1 / 4 : ℝ)) * (Real.cos (2 * Real.pi * ((a - N) ^ 2 - (a - N) - 1 / 16))
        / Real.cos (2 * Real.pi * (a - N)))) := by
    have h1 : Valid S (ofRat S 1 16) (((1 : ℤ) : ℝ) / ((16 : ℤ) : ℝ)) := ofRat_valid 1 16 (by norm_num)
    have h2 := sub_valid (sub_valid (mul_valid hS hpB hpB) hpB) h1
    have h3 := cosB_valid hS htp m (mul_valid hS htp h2)
    have h4 := invB_valid hS hdnB hdn
    have := mul_valid hS hrtinv (mul_valid hS h3 h4)
    have e : (a - N) * (a - N) - (a - N) - ((1 : ℤ) : ℝ) / ((16 : ℤ) : ℝ)
        = (a - N) ^ 2 - (a - N) - 1 / 16 := by
      push_cast; ring
    rw [e, ← div_eq_mul_inv] at this
    exact this
  have hsgn : (((if N % 2 = 0 then -1 else 1 : ℤ)) : ℝ) = (-1) ^ (N + 1) := by
    split_ifs with hpar
    · have : Odd (N + 1) := by
        rw [Nat.odd_iff]; omega
      rw [this.neg_one_pow]; norm_num
    · have : Even (N + 1) := by
        rw [Nat.even_iff]; omega
      rw [this.neg_one_pow]; norm_num
  refine ⟨htB, hθR ▸ hthB, ?_⟩
  intro sb sg hsb hfin
  rw [hθR] at hsb
  have hvB : Valid S (add (smul 2 sb) (smul (if N % 2 = 0 then -1 else 1) d.corr))
      (2 * ∑ n ∈ Finset.Icc 1 N, Real.cos (θ - t * Real.log n) / √n
        + (-1) ^ (N + 1) * (x ^ (-(1 / 4 : ℝ)) *
          (Real.cos (2 * Real.pi * ((a - N) ^ 2 - (a - N) - 1 / 16))
            / Real.cos (2 * Real.pi * (a - N))))) := by
    have := add_valid (smul_valid 2 hsb) (smul_valid (if N % 2 = 0 then -1 else 1) hcorrB)
    rw [hsgn, Int.cast_ofNat] at this
    exact this
  unfold RSPoint
  rw [← hx, ← ha, hfloor]
  refine ⟨hdn0, ?_⟩
  rw [← hθ, mul_assoc ((-1 : ℝ) ^ (N + 1))]
  unfold finishOK at hfin
  rw [← hNdef] at hfin
  cases sg with
  | true =>
    simp only [if_true, one_mul, decide_eq_true_eq] at hfin ⊢
    exact lt_of_valid hS hbound hvB hfin
  | false =>
    simp only [Bool.false_eq_true, if_false, decide_eq_true_eq] at hfin ⊢
    have := lt_of_valid hS hbound (neg_valid hvB) (by simp only [neg]; exact hfin)
    rw [neg_one_mul]
    exact this

/-- The sign condition from any ball for the main sum at `t = num / den`. -/
theorem rsPoint_of_sum {S : ℤ} (hS : 0 < S) {pi l2 : Ball} (hpi : Valid S pi Real.pi)
    (hl2 : Valid S l2 (Real.log 2)) (m ml : ℕ) {num den : ℤ} (hnum : 0 < num) (hden : 0 < den)
    (hb : baseOK S pi (baseData S pi l2 m ml num den) = true) {sb : Ball} (sg : Bool)
    (hsb : Valid S sb (∑ n ∈ Finset.Icc 1 (baseData S pi l2 m ml num den).N,
      Real.cos (thetaR ((num : ℝ) / den) - (num : ℝ) / den * Real.log n) / √n))
    (hfin : finishOK (baseData S pi l2 m ml num den) sb sg = true) :
    RSPoint ((num : ℝ) / den) (if sg then 1 else -1) :=
  (base_sound hS hpi hl2 m ml hnum hden hb).2.2 sb sg hsb hfin

/-! ### The point check with the natural-number sum -/

/-- The phase `θ / (2 π)` in turns. -/
def turnsB (S : ℤ) (pi th : Ball) : Ball := mul S th (invB S (smul 2 pi))

/-- The kernel check at one point with the main sum in natural numbers. The scale must be
`2^64`; `L` is the length of the table. -/
noncomputable def rsCheckF (S : ℤ) (pi l2 : Ball) (m ml ρ L : ℕ) (tabF : List (ℕ × ℕ))
    (num den : ℤ) (sg : Bool) : Bool :=
  decide (S = 18446744073709551616) &&
  decide ((baseData S pi l2 m ml num den).N ≤ L) &&
  baseOK S pi (baseData S pi l2 m ml num den) &&
  finishOK (baseData S pi l2 m ml num den)
    ⟨65536 * (fsumBall
        (((turnsB S pi (baseData S pi l2 m ml num den).th).c % S).toNat * 4294967296)
        ((turnsB S pi (baseData S pi l2 m ml num den).th).r.toNat * 4294967296)
        num.toNat ρ tabF (baseData S pi l2 m ml num den).N).c,
      65536 * (fsumBall
        (((turnsB S pi (baseData S pi l2 m ml num den).th).c % S).toNat * 4294967296)
        ((turnsB S pi (baseData S pi l2 m ml num den).th).r.toNat * 4294967296)
        num.toNat ρ tabF (baseData S pi l2 m ml num den).N).r⟩ sg

theorem rsCheckF_sound {S : ℤ} {pi l2 : Ball} (hpi : Valid S pi Real.pi)
    (hl2 : Valid S l2 (Real.log 2)) (m ml : ℕ) {ρ L : ℕ} {tabF : List (ℕ × ℕ)}
    (hL : tabF.length = L) {num den : ℤ} (hnum : 0 < num) (hden : 0 < den)
    (htab : TabF den.toNat ρ 1 tabF) (sg : Bool)
    (h : rsCheckF S pi l2 m ml ρ L tabF num den sg = true) :
    RSPoint ((num : ℝ) / den) (if sg then 1 else -1) := by
  unfold rsCheckF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hSeq, hN⟩, hb⟩, hfin⟩ := h
  have hS : 0 < S := by rw [hSeq]; norm_num
  obtain ⟨-, hth, hrest⟩ := base_sound hS hpi hl2 m ml hnum hden hb
  have hpipos : 0 < pi.c - pi.r := by
    simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb.1.1.1.1.1.1
  have htp : Valid S (smul 2 pi) (2 * Real.pi) := by
    simpa using smul_valid 2 hpi
  have htpinv : Valid S (invB S (smul 2 pi)) (2 * Real.pi)⁻¹ := by
    apply invB_valid hS htp
    left
    have hr := hpi.r_nonneg
    simp only [smul]
    have : ((2 : ℤ).natAbs : ℤ) = 2 := rfl
    rw [this]
    omega
  have hturn : Valid S (turnsB S pi (baseData S pi l2 m ml num den).th)
      (thetaR ((num : ℝ) / den) / (2 * Real.pi)) := by
    have := mul_valid hS hth htpinv
    rwa [← div_eq_mul_inv] at this
  have hK : ((4294967296 : ℕ) : ℤ) * S = (Mf : ℤ) := by
    rw [hSeq]; unfold Mf; norm_num
  have hphase := phase_of_valid hS 4294967296 hK hturn
  have hD : 0 < den.toNat := by omega
  have hsum := fsumBall_valid hD hphase num.toNat tabF 1 (baseData S pi l2 m ml num den).N htab
    (by rw [hL]; exact hN)
  have hT : ((num.toNat : ℕ) : ℝ) = (num : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg hnum.le)
  have hDr : ((den.toNat : ℕ) : ℝ) = (den : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg hden.le)
  rw [hT, hDr, sum_range_eq_Icc (fun n => Real.cos (thetaR ((num : ℝ) / den)
    - (num : ℝ) / den * Real.log n) / √n)] at hsum
  have hres := valid_rescale 65536 (by norm_num) hsum
  have hSS : (65536 : ℤ) * (Sf : ℤ) = S := by
    rw [hSeq]; unfold Sf; norm_num
  rw [hSS] at hres
  exact hrest _ sg hres hfin

/-! ### Checking a table for the natural-number sum -/

/-- A ball at scale `M` for `log n / (2 π D)`. -/
def rowBall (D : ℕ) (pM l2M : Ball) (ml n : ℕ) : Ball :=
  mul (Mf : ℤ) (logPos (Mf : ℤ) l2M ml (ofInt (Mf : ℤ) n)) (invB (Mf : ℤ) (smul (2 * (D : ℤ)) pM))

def rowOK (D ρ : ℕ) (pM l2M : Ball) (ml n : ℕ) (e : ℕ × ℕ) : Bool :=
  logPosOK (Mf : ℤ) (ofInt (Mf : ℤ) n) &&
  decide (0 < pM.c - pM.r) &&
  (decide (|(e.1 : ℤ) + (rowBall D pM l2M ml n).c - (Mf : ℤ)| + (rowBall D pM l2M ml n).r ≤ (ρ : ℤ))
    || decide (|(e.1 : ℤ) + (rowBall D pM l2M ml n).c| + (rowBall D pM l2M ml n).r ≤ (ρ : ℤ))) &&
  decide (0 < (sqrtB (Sf : ℤ) (ofInt (Sf : ℤ) n)).c - (sqrtB (Sf : ℤ) (ofInt (Sf : ℤ) n)).r) &&
  decide (|(e.2 : ℤ) - (invB (Sf : ℤ) (sqrtB (Sf : ℤ) (ofInt (Sf : ℤ) n))).c|
    + (invB (Sf : ℤ) (sqrtB (Sf : ℤ) (ofInt (Sf : ℤ) n))).r ≤ 4)

def tabFOK (D ρ : ℕ) (pM l2M : Ball) (ml : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, e :: l => rowOK D ρ pM l2M ml n e && tabFOK D ρ pM l2M ml (n + 1) l

theorem rowOK_sound {D ρ : ℕ} (hD : 0 < D) {pM l2M : Ball} (hpM : Valid (Mf : ℤ) pM Real.pi)
    (hl2M : Valid (Mf : ℤ) l2M (Real.log 2)) (ml n : ℕ) (e : ℕ × ℕ)
    (h : rowOK D ρ pM l2M ml n e = true) : RowF D ρ n e := by
  have hMz : (0 : ℤ) < (Mf : ℤ) := by unfold Mf; norm_num
  have hSz : (0 : ℤ) < (Sf : ℤ) := by unfold Sf; norm_num
  have hM := Mf_pos
  have hSf := Sf_pos
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hπ := Real.pi_pos
  simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlog, hpos⟩, hrow⟩, hsq⟩, hw⟩ := h
  have hn : Valid (Mf : ℤ) (ofInt (Mf : ℤ) (n : ℤ)) (n : ℝ) := by
    simpa using ofInt_valid (Mf : ℤ) (n : ℤ)
  have hlg := logPos_valid hMz hl2M ml hn hlog
  have hden : Valid (Mf : ℤ) (smul (2 * (D : ℤ)) pM) (((2 * (D : ℤ) : ℤ) : ℝ) * Real.pi) :=
    smul_valid _ hpM
  have hinv : Valid (Mf : ℤ) (invB (Mf : ℤ) (smul (2 * (D : ℤ)) pM))
      ((((2 * (D : ℤ) : ℤ) : ℝ) * Real.pi)⁻¹) := by
    apply invB_valid hMz hden
    left
    have hr := hpM.r_nonneg
    simp only [smul]
    have hDz : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
    have e1 : (((2 * (D : ℤ)).natAbs : ℕ) : ℤ) = 2 * (D : ℤ) := by
      rw [Int.natCast_natAbs, abs_of_pos (by positivity)]
    rw [e1]
    nlinarith
  have hA : Valid (Mf : ℤ) (rowBall D pM l2M ml n) (Real.log n / (2 * Real.pi * D)) := by
    have := mul_valid hMz hlg hinv
    have e : Real.log (n : ℝ) * (((2 * (D : ℤ) : ℤ) : ℝ) * Real.pi)⁻¹
        = Real.log n / (2 * Real.pi * D) := by
      push_cast
      rw [div_eq_mul_inv]
      congr 2
      ring
    rw [e] at this
    exact this
  have hA' : |Real.log (n : ℝ) / (2 * Real.pi * D) * (Mf : ℝ)
      - ((rowBall D pM l2M ml n).c : ℝ)| ≤ ((rowBall D pM l2M ml n).r : ℝ) := by
    have := hA
    unfold Valid at this
    rwa [Int.cast_natCast] at this
  have hwB : Valid (Sf : ℤ) (invB (Sf : ℤ) (sqrtB (Sf : ℤ) (ofInt (Sf : ℤ) n))) (√(n : ℝ))⁻¹ := by
    have hn' : Valid (Sf : ℤ) (ofInt (Sf : ℤ) (n : ℤ)) (n : ℝ) := by
      simpa using ofInt_valid (Sf : ℤ) (n : ℤ)
    exact invB_valid hSz (sqrtB_valid hSz hn') (Or.inl hsq)
  have hwB' : |(√(n : ℝ))⁻¹ * (Sf : ℝ)
      - ((invB (Sf : ℤ) (sqrtB (Sf : ℤ) (ofInt (Sf : ℤ) n))).c : ℝ)|
      ≤ ((invB (Sf : ℤ) (sqrtB (Sf : ℤ) (ofInt (Sf : ℤ) n))).r : ℝ) := by
    have := hwB
    unfold Valid at this
    rwa [Int.cast_natCast] at this
  constructor
  · rcases hrow with hrow | hrow
    · refine ⟨1, ?_⟩
      have hr' : ((|(e.1 : ℤ) + (rowBall D pM l2M ml n).c - (Mf : ℤ)|
          + (rowBall D pM l2M ml n).r : ℤ) : ℝ) ≤ ((ρ : ℤ) : ℝ) := by exact_mod_cast hrow
      push_cast at hr'
      have a1 := abs_le.mp hA'
      have a2 := abs_le.mp (le_refl |(e.1 : ℝ) + ((rowBall D pM l2M ml n).c : ℝ) - (Mf : ℝ)|)
      rw [abs_le]
      push_cast
      constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]
    · refine ⟨0, ?_⟩
      have hr' : ((|(e.1 : ℤ) + (rowBall D pM l2M ml n).c|
          + (rowBall D pM l2M ml n).r : ℤ) : ℝ) ≤ ((ρ : ℤ) : ℝ) := by exact_mod_cast hrow
      push_cast at hr'
      have a1 := abs_le.mp hA'
      have a2 := abs_le.mp (le_refl |(e.1 : ℝ) + ((rowBall D pM l2M ml n).c : ℝ)|)
      rw [abs_le]
      push_cast
      constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]
  · have hw' : ((|(e.2 : ℤ) - (invB (Sf : ℤ) (sqrtB (Sf : ℤ) (ofInt (Sf : ℤ) n))).c|
        + (invB (Sf : ℤ) (sqrtB (Sf : ℤ) (ofInt (Sf : ℤ) n))).r : ℤ) : ℝ) ≤ ((4 : ℤ) : ℝ) := by
      exact_mod_cast hw
    push_cast at hw'
    have a1 := abs_le.mp hwB'
    have a2 := abs_le.mp (le_refl |(e.2 : ℝ)
      - ((invB (Sf : ℤ) (sqrtB (Sf : ℤ) (ofInt (Sf : ℤ) n))).c : ℝ)|)
    have e : (Sf : ℝ) / √(n : ℝ) = (√(n : ℝ))⁻¹ * Sf := by rw [div_eq_mul_inv, mul_comm]
    rw [e, abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem tabFOK_sound {D ρ : ℕ} (hD : 0 < D) {pM l2M : Ball} (hpM : Valid (Mf : ℤ) pM Real.pi)
    (hl2M : Valid (Mf : ℤ) l2M (Real.log 2)) (ml : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (n : ℕ), tabFOK D ρ pM l2M ml n l = true → TabF D ρ n l
  | [], _, _ => trivial
  | e :: l, n, h => by
    simp only [tabFOK, Bool.and_eq_true] at h
    exact ⟨rowOK_sound hD hpM hl2M ml n e h.1, tabFOK_sound hD hpM hl2M ml l (n + 1) h.2⟩

/-! ### Lists of points with the natural-number sum -/

noncomputable def checkListF (S : ℤ) (pi l2 : Ball) (m ml ρ L : ℕ) (tabF : List (ℕ × ℕ))
    (den : ℤ) : ℕ → List ℤ → Bool
  | _, [] => true
  | k, n :: l =>
    decide (0 < n) && rsCheckF S pi l2 m ml ρ L tabF n den (decide (k % 2 = 0)) &&
      checkListF S pi l2 m ml ρ L tabF den (k + 1) l

theorem checkListF_sound {S : ℤ} {pi l2 : Ball} (hpi : Valid S pi Real.pi)
    (hl2 : Valid S l2 (Real.log 2)) (m ml : ℕ) {ρ L : ℕ} {tabF : List (ℕ × ℕ)}
    (hL : tabF.length = L) {den : ℤ} (hden : 0 < den) (htab : TabF den.toNat ρ 1 tabF) :
    ∀ (l : List ℤ) (k : ℕ), checkListF S pi l2 m ml ρ L tabF den k l = true → Good den k l
  | [], _, _ => fun j hj => by simp at hj
  | n :: l, k, h => by
    simp only [checkListF, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, hc⟩, hrest⟩ := h
    have ih := checkListF_sound hpi hl2 m ml hL hden htab l (k + 1) hrest
    intro j hj
    cases j with
    | zero =>
      have := rsCheckF_sound hpi hl2 m ml hL hn hden htab _ hc
      have e : (if decide (k % 2 = 0) = true then (1 : ℝ) else -1) = (-1) ^ (k + 0) := by
        rw [add_zero]
        by_cases hk : k % 2 = 0
        · rw [if_pos (by simpa using hk), (Nat.even_iff.mpr hk).neg_one_pow]
        · rw [if_neg (by simpa using hk), (Nat.odd_iff.mpr (by omega)).neg_one_pow]
      rw [e] at this
      simpa using this
    | succ j =>
      have := ih j (by simpa using hj)
      rw [show k + 1 + j = k + (j + 1) by omega] at this
      simpa using this

end Fx


namespace Fx

/-! ### Data: scale 2^64 for the fixed part, the natural-number table for n ≤ 1546, points -/

def S0 : ℤ := 18446744073709551616
def pi0 : Ball := ⟨57952155664616982739, 2⟩
def l20 : Ball := ⟨12786308645202655646, 97⟩
def piM0 : Ball := ⟨248902613312231085230312514221, 792281627⟩
def l2M0 : Ball := ⟨54916777467707473351141471098, 141⟩

theorem S0_pos : 0 < S0 := by decide

theorem pi0_valid : Valid S0 pi0 Real.pi := by
  have h : pi0 = piB S0 := by decide +kernel
  rw [h]
  exact piB_valid S0_pos

theorem l20_valid : Valid S0 l20 (Real.log 2) := by
  have h : l20 = log2B S0 22 := by decide +kernel
  rw [h]
  exact log2B_valid S0_pos 22

theorem Mf_posZ : (0 : ℤ) < (Mf : ℤ) := by decide

theorem piM0_valid : Valid (Mf : ℤ) piM0 Real.pi := by
  have h : piM0 = piB (Mf : ℤ) := by decide +kernel
  rw [h]
  exact piB_valid Mf_posZ

theorem l2M0_valid : Valid (Mf : ℤ) l2M0 (Real.log 2) := by
  have h : l2M0 = log2B (Mf : ℤ) 33 := by decide +kernel
  rw [h]
  exact log2B_valid Mf_posZ 33

def tf0 : List (ℕ × ℕ) := [
  (0, 281474976710656), (79219627087904314875803115386, 199032864766430),
  (79214634183556034711295768653, 162509653574041),
  (79211091661544292158062280437, 140737488355328),
  (79208343867997158670768369483, 125879436378039),
  (79206098757196011993554933703, 114911678050481),
  (79204200543060667597245294854, 106387541237728),
  (79202556235184269440321445487, 99516432383215),
  (79201105852847731829047586970, 93824992236885),
  (79199808441637135953027534533, 89010203074852),
  (79198634790435924748793282187, 84867898693025),
  (79197563330835989275814098754, 81254826787020),
  (79196577683550441079688417950, 78067112406946),
  (79195665116700644879504459905, 75227351842961),
  (79194815537288855788520187799, 72676526478299),
  (79194020808824246722580610538, 70368744177664),
  (79193274276183516093278291768, 68267709408606),
  (79192570426487709111306752020, 66344288255477),
  (79191904641790625456230975451, 64574788348274),
  (79191273015277113235286699584, 62939718189020),
  (79190672212352364714997113171, 61422875572024),
  (79190099364075902031052447238, 60010666670891),
  (79189551984303412639102743009, 58691589840551),
  (79189027904475966558073263804, 57455839025240),
  (79188525221729979747992788629, 56294995342131),
  (79188042257190418361947583001, 55201784570604),
  (79187577522139428946799405286, 54169884524680),
  (79187129690340622161763624955, 53193770618864),
  (79186697575222036320548729262, 52268590988663),
  (79186280110928833070779352850, 51390064705889),
  (79185876336483934168940851212, 50554398205097),
  (79185485382464224004839775588, 49758216191608),
  (79185106459727621866545100504, 48998504155976),
  (79184738849823493375537456818, 48272560258898),
  (79184381896793488674469714001, 47577954833324),
  (79184035000127686393565917071, 46912496118443),
  (79183697608686039190585312870, 46274201123031),
  (79183369215430602738490140502, 45661270734751),
  (79183049352842138197440236267, 45072068363007),
  (79182737588917090517545864634, 44505101537426),
  (79182433523658927848778664675, 43959005990411),
  (79182136785992341997256278222, 43432531836956),
  (79181847031040591100372697821, 42924531532778),
  (79181563937715879313311612288, 42433949346512),
  (79181287206580552906272006116, 41959812126013),
  (79181016557943389921361908059, 41501221174873),
  (79180751730160639969585025355, 41057345084770),
  (79180492478115943840332428855, 40627413393510),
  (79180238571856997600946639373, 40210710958665),
  (79179989795369957030251953680, 39806572953286),
  (79179745945475213211030110085, 39414380404018),
  (79179506830830395644206748051, 39033556203473),
  (79179272271028345555570776845, 38663561538420),
  (79179042095779406229058570337, 38303892683494),
  (79178816144168745826017701334, 37954078117034),
  (79178594263980599444022790006, 37613675921480),
  (79178376311082322573982793768, 37282271435739),
  (79178162148862013602807894313, 36959475131150),
  (79177951647714210112125170093, 36644920686313),
  (79177744684568810353038517900, 36338263239150),
  (79177541142458932382908272341, 36039177797217),
  (79177340910123911451200016263, 35747357789629),
  (79177143881644061832748931488, 35462513745909),
  (79176949956104201287098940639, 35184372088832)]
def tf1 : List (ℕ × ℕ) := [
  (79176759037283262156912837097, 34912674029810),
  (79176571033367599148804265555, 34647174556688),
  (79176385856685855454410933945, 34387641504945),
  (79176203423463470657796621869, 34133854704303),
  (79176023653595109756854561326, 33885605193609),
  (79175846470433465956728879051, 33642694497631),
  (79175671800593043551772338666, 33404933960075),
  (79175499573767663675825082121, 33172144127738),
  (79175329722560557103572772383, 32944154181219),
  (79175162182326016472844477921, 32720801408085),
  (79174996891021676865744606946, 32501930714808),
  (79174833789070580020749305552, 32287394174137),
  (79174672819232254752494626706, 32077050604910),
  (79174513926482115479699401318, 31870765181586),
  (79174357057898543019637043157, 31668409071059),
  (79174202162557067799805029684, 31469859094510),
  (79174049191431126064551223603, 31274997412295),
  (79173898097298905131037829725, 31083711230040),
  (79173748834655834815179967870, 30895892524260),
  (79173601359632319279515443272, 30711437786012),
  (79173455629916337170502710914, 30530247781169),
  (79173311604680568382631862872, 30352227326083),
  (79173169244513733438300547579, 30177285077467),
  (79173028511355856595570777339, 30005333335445),
  (79172889368437186647838182485, 29836287858813),
  (79172751780220530188531171167, 29670067691617),
  (79172615712346771083389762469, 29506595000244),
  (79172481131583367203621073110, 29345794920276),
  (79172348005775631286692669529, 29187595412432),
  (79172216303800617251844190406, 29031927126957),
  (79172085995523446533455394598, 28878723275881),
  (79171957051755921122591593905, 28727919512620),
  (79171829444217281128783393925, 28579453818424),
  (79171703145496974883205804423, 28433266395204),
  (79171578129019318984296918821, 28289299564342),
  (79171454369009934312511118730, 28147497671066),
  (79171331840463851979884096645, 28007806994059),
  (79171210519115190493289275135, 27870175659947),
  (79171090381408312152638537536, 27734553562362),
  (79170971404470372926465913102, 27600892285302),
  (79170853566085185792221532318, 27469145030512),
  (79170736844668322837829941895, 27339266548640),
  (79170621219243386331451068870, 27211213073947),
  (79170506669419383511317735387, 27084942262340),
  (79170393175369144057326598240, 26960413132548),
  (79170280717808723108276866384, 26837586010238),
  (79170169277977736308337131187, 26716422474917),
  (79170058837620576726281955056, 26596885309432),
  (79169949378968466612055904112, 26478938451950),
  (79169840884722299856241958818, 26362546950249),
  (79169733338036233716327162155, 26247676918202),
  (79169626722501990885067059363, 26134295494332),
  (79169521022133835315192054584, 26022370802315),
  (79169416221354187394384335144, 25911871913335),
  (79169312304979846096979636286, 25802768810171),
  (79169209258208787635297682951, 25695032352945),
  (79169107066607511904042614038, 25588634246423),
  (79169005716098909665167437392, 25483547008800),
  (79168905192950624966530482992, 25379743941872),
  (79168805483763888733459181313, 25277199102548),
  (79168706575462800825217207776, 25175887275608),
  (79168608455284039115008096538, 25075783947654),
  (79168511110766975338678081028, 24976865282195),
  (79168414529744178569358105689, 24879108095804)]
def tf2 : List (ℕ × ℕ) := [
  (79168318700332288218124516138, 24782489835288),
  (79168223610923239439172002147, 24686988555834),
  (79168129250175824736424302703, 24592582900067),
  (79168035607007576431063430605, 24499252077988),
  (79167942670586955459932319969, 24406975847738),
  (79167850430325832736670098995, 24315734497158),
  (79167758875872250024023824433, 24225508826100),
  (79167667997103447940055786919, 24136280129449),
  (79167577784119149355721165049, 24048030180840),
  (79167488227235087039113726376, 23960741217011),
  (79167399316976764964967515276, 23874395922791),
  (79167311044073443238988044102, 23788977416662),
  (79167223399452337087336843672, 23704469236903),
  (79167136374233020834031503717, 23620855328258),
  (79167049959722028234937749801, 23538120029122),
  (79166964147407640958084247172, 23456248059221),
  (79166878928954857397773148409, 23375224507757),
  (79166794296200534385831937433, 23295034821995),
  (79166710241148694718698457690, 23215664796292),
  (79166626755965993755103642971, 23137100561515),
  (79166543832977338657083544091, 23059328574872),
  (79166461464661654148003771996, 22982335610096),
  (79166379643647788946233037622, 22906108748001),
  (79166298362710557303008470603, 22830635367375),
  (79166217614766910328781928401, 22755903136202),
  (79166137392872232034753791756, 22681900003196),
  (79166057690216755246165270359, 22608614189638),
  (79165978500122092761958566368, 22536034181504),
  (79165899816037879342306487620, 22464148721860),
  (79165821631538520301896208207, 22392946803536),
  (79165743940320042673322595161, 22322417662036),
  (79165666736197045082064194735, 22252550768713),
  (79165590013099742642804087527, 22183335824158),
  (79165513765071103346810388654, 22114762751826),
  (79165437986264072562168918836, 22046821691874),
  (79165362670938882413296994776, 21979502995205),
  (79165287813460442943769519651, 21912797217713),
  (79165213408295812097439132920, 21846695114715),
  (79165139450011741677490662862, 21781187635571),
  (79165065933272296561774608323, 21716265918478),
  (79164992852836544565832885565, 21651921285435),
  (79164920203556314452761875965, 21588145237370),
  (79164847980374019691734612085, 21524929449425),
  (79164776178320545664891027922, 21462265766389),
  (79164704792513198115652479222, 21400146198283),
  (79164633818153710720559712630, 21338562916077),
  (79164563250526309751694133147, 21277508247546),
  (79164493084995833877829942389, 21216974673256),
  (79164423317005907229876988410, 21156954822675),
  (79164353942077163930097347536, 21097441470401),
  (79164284955805522355188674786, 21038427532508),
  (79164216353860507470790336217, 20979906063007),
  (79164148131983619639441193998, 20921870250409),
  (79164080285986748365648927519, 20864313414397),
  (79164012811750629500660090658, 20807229002596),
  (79163945705223344485880238160, 20750610587437),
  (79163878962418860267809732017, 20694451863119),
  (79163812579415608568951834580, 20638746642660),
  (79163746552355103248527623619, 20583488855033),
  (79163680877440594534103355456, 20528672542385),
  (79163615550935758950500749805, 20474291857341),
  (79163550569163423815714559648, 20420341060385),
  (79163485928504325215095004924, 20366814517311),
  (79163421625395898404850758956, 20313706696755)]
def tf3 : List (ℕ × ℕ) := [
  (79163357656331099634072305080, 20261012167795),
  (79163294017857258411042558975, 20208725597615),
  (79163230706574959274664655414, 20156841749240),
  (79163167719136952165464969474, 20105355479333),
  (79163105052247090522888500519, 20054261736050),
  (79163042702659296266556083871, 20003555556964),
  (79162980667176550848857758131, 19953232067034),
  (79162918942649911594770283781, 19903286476643),
  (79162857525977552572162752261, 19853714079676),
  (79162796414103829262143261695, 19804510251663),
  (79162735604018366324250073781, 19755670447965),
  (79162675092755167775548440186, 19707190202009),
  (79162614877391748926003083821, 19659065123576),
  (79162554955048289434897702586, 19611290897128),
  (79162495322886806874606379643, 19563863280184),
  (79162435978110350208725078152, 19516778101737),
  (79162376917962212611480307302, 19470031260713),
  (79162318139725163074480697368, 19423618724471),
  (79162259640720696265298120233, 19377536527344),
  (79162201418308300120089106945, 19331780769210),
  (79162143469884740669524156983, 19286347614111),
  (79162085792883363613710233921, 19241233288900),
  (79162028384773412177597116968, 19196434081925),
  (79161971243059360793576900438, 19151946341747),
  (79161914365280264172642195731, 19107766475888),
  (79161857749009121339585763290, 19063890949615),
  (79161801391852254221324590700, 19020316284752),
  (79161745291448700390536031435, 18977039058517),
  (79161689445469619579422759382, 18934055902400),
  (79161633851617713590596296238, 18891363501058),
  (79161578507626659243804183184, 18848958591240),
  (79161523411260554008541120107, 18806837960740),
  (79161468560313373983496425263, 18764998447377),
  (79161413952608443894315069162, 18723436937995),
  (79161359585997918791302691287, 18682150367492),
  (79161305458362277138501123869, 18641135717870),
  (79161251567609824995014086313, 18600390017306),
  (79161197911676210998586327206, 18559910339254),
  (79161144488523951870246445022, 18519693801554),
  (79161091296141968167326224414, 18479737565575),
  (79161038332545130020379363905, 18440038835373),
  (79160985595773812597451219634, 18400594856868),
  (79160933083893461046809444502, 18361402917042),
  (79160880794994164676643500194, 18322460343157),
  (79160828727190240137388861473, 18283764501983),
  (79160776878619823379238801337, 18245312799061),
  (79160725247444470164082028143, 18207102677960),
  (79160673831848764917556848001, 18169131619575),
  (79160622630039937713150292197, 18131397141419),
  (79160571640247489186301779089, 18093896796948),
  (79160520860722823182303041920, 18056628174893),
  (79160470289738886947426602442, 18019588898608),
  (79160419925589818678171058519, 17982776625434),
  (79160369766590602248789648042, 17946189046076),
  (79160319811076728942375443065, 17909823883995),
  (79160270057403866015718346364, 17873678894814),
  (79160220503947531932931786186, 17837751865736),
  (79160171149102778107476372826, 17802040614970),
  (79160121991283876996689302586, 17766542991185),
  (79160073028924016397267261589, 17731256872955),
  (79160024260474999794352074860, 17696180168231),
  (79159975684406952620937246078, 17661310813823),
  (79159927299208034288254529231, 17626646774884),
  (79159879103384155851617270740, 17592186044416)]
def tf4 : List (ℕ × ℕ) := [
  (79159831095458703179895789176, 17557926642780),
  (79159783273972265500383681189, 17523866617219),
  (79159735637482369194286657389, 17490004041389),
  (79159688184563216721431167198, 17456337014905),
  (79159640913805430556052365896, 17422863662888),
  (79159593823815802018683467753, 17389582135530),
  (79159546913217044892234638009, 17356490607664),
  (79159500180647553713322595655, 17323587278344),
  (79159453624761166632795195991, 17290870370431),
  (79159407244226932742191485020, 17258338130192),
  (79159361037728883765590000802, 17225988826905),
  (79159315003965810018929264046, 17193820752472),
  (79159269141651040541437170529, 17161832221040),
  (79159223449512227306282989483, 17130021568630),
  (79159177926291133419969406170, 17098387152772),
  (79159132570743425222314951970, 17066927352152),
  (79159087381638468201141580785, 17035640566260),
  (79159042357759126637980330099, 17004525215050),
  (79158997497901566903242120480, 16973579738605),
  (79158952800875064321372891427, 16942802596805),
  (79158908265501813528524461411, 16912192269009),
  (79158863890616742247226680327, 16881747253738),
  (79158819675067328404444487846, 16851466068366),
  (79158775617713420521247209152, 16821347248815),
  (79158731717427061304108553128, 16791389349262),
  (79158687973092314369596008722, 16761590941842),
  (79158644383605094035899284497, 16731950616366),
  (79158600947872998116290668767, 16702466980037),
  (79158557664815143651207212914, 16673138657182),
  (79158514533362005517196914852, 16643964288975),
  (79158471552455257852480009193, 16614942533175),
  (79158428721047618240343412222, 16586072063869),
  (79158386038102694593012633200, 16557351571215),
  (79158343502594834680032313459, 16528779761193),
  (79158301113508978246535212241, 16500355355360),
  (79158258869840511668091102484, 16472077090610),
  (79158216770595125090102809703, 16443943718939),
  (79158174814788672000957622740, 16415954007212),
  (79158133001447031189349589240, 16388106736937),
  (79158091329605971037362808022, 16360400704043),
  (79158049798311016102048737138, 16332834718659),
  (79158008406617315939342709141, 16305407604901),
  (79157967153589516125247210623, 16278118200662),
  (79157926038301631430262937047, 16250965357404),
  (79157885059836921104074042340, 16223947939954),
  (79157844217287766228492202673, 16197064826308),
  (79157803509755549097635914962, 16170314907431),
  (79157762936350534585267635653, 16143697087069),
  (79157722496191753460132691488, 16117210281556),
  (79157682188406887611041093452, 16090853419633),
  (79157642012132157144307166559, 16064625442263),
  (79157601966512209317012956807, 16038525302455),
  (79157562050700009270390355853, 16012551965084),
  (79157522263856732528424435409, 15986704406723),
  (79157482605151659227567228171, 15960981615473),
  (79157443073762070044217731419, 15935382590793),
  (79157403668873143787370825212, 15909906343341),
  (79157364389677856624565652671, 15884551894811),
  (79157325235376882909973350634, 15859318277775),
  (79157286205178497584155373258, 15834204535530),
  (79157247298298480115697530171, 15809209721943),
  (79157208513960019955581760212, 15784332901304),
  (79157169851393623475798061114, 15759573148177),
  (79157131309837022364323359785, 15734929547255)]
def tf5 : List (ℕ × ℕ) := [
  (79157092888535083449202887187, 15710401193220),
  (79157054586739719925063252578, 15685987190600),
  (79157016403709803955965316883, 15661686653638),
  (79156978338711080629069553704, 15637498706148),
  (79156940391016083234137256243, 15613422481389),
  (79156902559904049844428083886, 15589457121935),
  (79156864844660841175078416556, 15565601779540),
  (79156827244578859695556159826, 15541855615020),
  (79156789758956969973286369873, 15518217798123),
  (79156752387100420226028684701, 15494687507411),
  (79156715128320765061062386356, 15471263930137),
  (79156677981935789379698297971, 15447946262130),
  (79156640947269433426088949504, 15424733707677),
  (79156604023651718959749827913, 15401625479409),
  (79156567210418676531635353091, 15378620798190),
  (79156530506912273844033773373, 15355718893006),
  (79156493912480345174955728531, 15332919000857),
  (79156457426476521848092050615, 15310220366648),
  (79156421048260163729807722428, 15287622243089),
  (79156384777196291735021041015, 15265123890585),
  (79156348612655521324190183064, 15242724577138),
  (79156312554013996973993777135, 15220423578250),
  (79156276600653327604647983891, 15198220176818),
  (79156240751960522947150192973, 15176113663042),
  (79156205007327930834078980472, 15154103334326),
  (79156169366153175397911644272, 15132188495189),
  (79156133827839096161144650142, 15110368457170),
  (79156098391793688002818877680, 15088642538734),
  (79156063057430041986360844670, 15067010065188),
  (79156027824166287033953298198, 15045470368592),
  (79155992691425532432943872901, 15024022787669),
  (79155957658635811160089107440, 15002666667723),
  (79155922725230024009713151447, 14981401360552),
  (79155887890645884512136153461, 14960226224371),
  (79155853154325864628996757813, 14939140623724),
  (79155818515717141212356512586, 14918143929407),
  (79155783974271543214731454603, 14897235518390),
  (79155749529445499637447839837, 14876414773738),
  (79155715180699988204965073229, 14855681084535),
  (79155680927500484753049501268, 14835033845809),
  (79155646769316913318918000566, 14814472458456),
  (79155612705623596921700359049, 14793996329169),
  (79155578735899209021794432355, 14773604870367),
  (79155544859626725647908092570, 14753297500122),
  (79155511076293378180797191529, 14733073642088),
  (79155477385390606782919255708, 14712932725437),
  (79155443786414014463428529710, 14692874184787),
  (79155410278863321768139403211, 14672897460138),
  (79155376862242322084282301308, 14653001996804),
  (79155343536058837550068897068, 14633187245350),
  (79155310299824675559272121363, 14613452661529),
  (79155277153055585851210999630, 14593797706216),
  (79155244095271218176710936070, 14574221845350),
  (79155211125995080530786788670, 14554724549871),
  (79155178244754497942969026092, 14535305295660),
  (79155145451080571816362520507, 14515963563478),
  (79155112744508139806693196877, 14496698838914),
  (79155080124575736232759914855, 14477510612319),
  (79155047590825553009867687683, 14458398378755),
  (79155015142803401097973724699, 14439361637940),
  (79154982780058672456429899345, 14420399894188),
  (79154950502144302497354169975, 14401512656359),
  (79154918308616733029809291394, 14382699437803),
  (79154886199035875687109924006, 14363959756310)]
def tf6 : List (ℕ × ℕ) := [
  (79154854172965075829719045852, 14345293134056),
  (79154822229971076916331470131, 14326699097551),
  (79154790369623985335876334455, 14308177177593),
  (79154758591497235693301724026, 14289726909212),
  (79154726895167556542133183132, 14271347831627),
  (79154695280214936556923820464, 14253039488192),
  (79154663746222591138837084441, 14234801426354),
  (79154632292776929447724134524, 14216633197602),
  (79154600919467521854176121020, 14198534357422),
  (79154569625887067805147665570, 14180504465251),
  (79154538411631364096861462303, 14162543084432),
  (79154507276299273548815248922, 14144649782171),
  (79154476219492694072821480091, 14126824129490),
  (79154445240816528131116923181, 14109065701189),
  (79154414339878652577684138286, 14091374075796),
  (79154383516289888877029448831, 14073748835533),
  (79154352769663973694762603178, 14056189566268),
  (79154322099617529854421917312, 14038695857478),
  (79154291505770037655085318827, 14021267302208),
  (79154260987743806544402426746, 14003903497030),
  (79154230545163947141775642750, 13986604042004),
  (79154200177658343606509238831, 13969368540643),
  (79154169884857626345834644722, 13952196599867),
  (79154139666395145057807605236, 13935087829974),
  (79154109521906942104158631536, 13918041844596),
  (79154079451031726208262248872, 13901058260668),
  (79154049453410846473472983365, 13884136698388),
  (79154019528688266717156867637, 13867276781181),
  (79153989676510540115826514612, 13850478135667),
  (79153959896526784156865544693, 13833740391624),
  (79153930188388655892404387016, 13817063181955),
  (79153900551750327490984243203, 13800446142651),
  (79153870986268462082719333593, 13783888912763),
  (79153841491602189893739472353, 13767391134364),
  (79153812067413084665765569313, 13750952452520),
  (79153782713365140356739862419, 13734572515256),
  (79153753429124748118500574048, 13718250973524),
  (79153724214360673547557285283, 13701987481175),
  (79153695068744034205088661989, 13685781694923),
  (79153665991948277402348271996, 13669633274320),
  (79153636983649158247727130061, 13653541881721),
  (79153608043524717951783322033, 13637507182259),
  (79153579171255262386609616860, 13621528843811),
  (79153550366523340895969398971, 13605606536973),
  (79153521629013725352689568118, 13589739935031),
  (79153492958413389459856282018, 13573928713930),
  (79153464354411488292415582015, 13558172552248),
  (79153435816699338075836065488, 13542471131170),
  (79153407344970396198544872646, 13526824134459),
  (79153378938920241454901360781, 13511231248429),
  (79153350598246554515524966726, 13495692161921),
  (79153322322649098621844928341, 13480206566274),
  (79153294111829700501789768124, 13464774155300),
  (79153265965492231503583755750, 13449394625261),
  (79153237883342588944665980396, 13434067674840),
  (79153209865088677672795196485, 13418793005119),
  (79153181910440391836450276006, 13403570319555),
  (79153154019109596861681924433, 13388399323952),
  (79153126190810111632616312677, 13373279726443),
  (79153098425257690872855461288, 13358211237458),
  (79153070722170007725062601632, 13343193569712),
  (79153043081266636526063348235, 13328226438170),
  (79153015502269035774835362408, 13313309560035),
  (79152987984900531290800285157, 13298442654716)]
def tf7 : List (ℕ × ℕ) := [
  (79152960528886299559872082204, 13283625443814),
  (79152933133953351265755590313, 13268857651095),
  (79152905799830515004027996526, 13254139002471),
  (79152878526248421176574234213, 13239469225975),
  (79152851312939486063984855939, 13224848051745),
  (79152824159637896073561856337, 13210275212000),
  (79152797066079592160614181615, 13195750441020),
  (79152770032002254420760288919, 13181273475124),
  (79152743057145286850990120945, 13166844052655),
  (79152716141249802277273251363, 13152461913952),
  (79152689284058607446533746718, 13138126801339),
  (79152662485316188280845492256, 13123838459101),
  (79152635744768695291734354154, 13109596633463),
  (79152609062163929152505610073, 13095401072577),
  (79152582437251326426546584872, 13081251526497),
  (79152555869781945449585389464, 13067147747166),
  (79152529359508452363917088676, 13053089488392),
  (79152502906185107302638528955, 13039076505835),
  (79152476509567750721962448896, 13025108556989),
  (79152450169413789879710384685, 13011185401158),
  (79152423885482185458112278463, 12997306799447),
  (79152397657533438329068609552, 12983472514739),
  (79152371485329576460058305937, 12969682311682),
  (79152345368634141958902665245, 12955935956668),
  (79152319307212178255622029673, 12942233217819),
  (79152293300830217419648026524, 12928573864970),
  (79152267349256267610679813744, 12914957669655),
  (79152241452259800661497966387, 12901384405085),
  (79152215609611739791074413478, 12887853846140),
  (79152189821084447446341193193, 12874365769346),
  (79152164086451713271004745505, 12860919952863),
  (79152138405488742199816013052, 12847516176472),
  (79152112777972142676729780485, 12834154221555),
  (79152087203679914995409457248, 12820833871084),
  (79152061682391439760555905844, 12807554909601),
  (79152036213887466468560944139, 12794317123212),
  (79152010797950102206007813071, 12781120299562),
  (79151985434362800464562206970, 12767964227831),
  (79151960122910350070818419210, 12754848698712),
  (79151934863378864229685767493, 12741773504400),
  (79151909655555769679920737153, 12728738438579),
  (79151884499229795960430223570, 12715743296407),
  (79151859394190964785990872226, 12702787874504),
  (79151834340230579531048813093, 12689871970936),
  (79151809337141214820283070694, 12676995385204),
  (79151784384716706224634608116, 12664157918230),
  (79151759482752140061521337967, 12651359372345),
  (79151734631043843297977511414, 12638599551274),
  (79151709829389373555473683184, 12625878260128),
  (79151685077587509215190951237, 12613195305385),
  (79151660375438239622540389708, 12600550494882),
  (79151635722742755389735537877, 12587943637804),
  (79151611119303438795242481179, 12575374544667),
  (79151586564923854278948467637, 12562843027309),
  (79151562059408739031906149144, 12550348898880),
  (79151537602563993679526426639, 12537891973827),
  (79151513194196673057108515791, 12525472067882),
  (79151488834114977076611239911, 12513088998055),
  (79151464522128241683584703881, 12500742582619),
  (79151440258046929903196411129, 12488432641097),
  (79151416041682622974300559381, 12476158994259),
  (79151391872848011570513694282, 12463921464100),
  (79151367751356887107274116901, 12451719873839),
  (79151343677024133133876435790, 12439554047902)]
def tf8 : List (ℕ × ℕ) := [
  (79151319649665716809486430401, 12427423811913),
  (79151295669098680462154954227, 12415328992686),
  (79151271735141133229862956682, 12403269418210),
  (79151247847612242782642846239, 12391244917644),
  (79151224006332227124834357206, 12379255321302),
  (79151200211122346476545822439, 12367300460647),
  (79151176461804895233404297539, 12355380168276),
  (79151152758203194003690332248, 12343494277917),
  (79151129100141581721965345077, 12331642624413),
  (79151105487445407838311530946, 12319825043717),
  (79151081919941024582316022102, 12308041372877),
  (79151058397455779300942632804, 12296291450034),
  (79151034919818006869445951464, 12284575114405),
  (79151011486857022174493803060, 12272892206280),
  (79150988098403112668675192644, 12261242567009),
  (79150964754287530995581760706, 12249626038994),
  (79150941454342487684661535682, 12238042465681),
  (79150918198401143915054361042, 12226491691549),
  (79150894986297604347628806727, 12214973562104),
  (79150871817866910024450650070, 12203487923869),
  (79150848692945031334923132289, 12192034624373),
  (79150825611368861047849165853, 12180613512148),
  (79150802572976207408675488017, 12169224436715),
  (79150779577605787301188429096, 12157867248579),
  (79150756625097219472940493103, 12146541799220),
  (79150733715291017823696335579, 12135247941083),
  (79150710848028584756195971224, 12123985527575),
  (79150688023152204588542154534, 12112754413050),
  (79150665240505037027527852455, 12101554452807),
  (79150642499931110702228571220, 12090385503078),
  (79150619801275316757193012315, 12079247421024),
  (79150597144383402504574117020, 12068140064725),
  (79150574529101965134551017386, 12057063293171),
  (79150551955278445483400745836, 12046016966259),
  (79150529422761121858586767926, 12035000944781),
  (79150506931399103920239495150, 12024015090420),
  (79150484481042326618411908975, 12013059265739),
  (79150462071541544185501285531, 12002133334178),
  (79150439702748324183235754377, 11991237160044),
  (79150417374515041603632056477, 11980370608506),
  (79150395086694873023338387675, 11969533545584),
  (79150372839141790810783626462, 11958725838147),
  (79150350631710557385561550334, 11947947353903),
  (79150328464256719529485845377, 11937197961395),
  (79150306336636602748758810524, 11926477529990),
  (79150284248707305686703652896, 11915785929876),
  (79150262200326694586517165436, 11905123032054),
  (79150240191353397803506374203, 11894488708331),
  (79150218221646800366279441936, 11883882831315),
  (79150196291067038586367718178, 11873305274407),
  (79150174399474994715762336131, 11862755911796),
  (79150152546732291651855173773, 11852234618452),
  (79150130732701287689280323258, 11841741270119),
  (79150108957245071318158449547, 11831275743311),
  (79150087220227456068252568122, 11820837915303),
  (79150065521512975398549833818, 11810427664129),
  (79150043860966877631789909718, 11800044868571),
  (79150022238455120933466377965, 11789689408157),
  (79150000653844368334833464647, 11779361163154),
  (79149979107001982799456079902, 11769060014561),
  (79149957597796022332846823241, 11758785844104),
  (79149936126095235134739174244, 11748538534233),
  (79149914691769054793551581302, 11738317968110),
  (79149893294687595522602577273, 11728124029611)]
def tf9 : List (ℕ × ℕ) := [
  (79149871934721647437642391943, 11717956603313),
  (79149850611742671875271798250, 11707815574496),
  (79149829325622796751824123397, 11697700829131),
  (79149808076234811962291478510, 11687612253878),
  (79149786863452164818881312388, 11677549736082),
  (79149765687148955528794377292, 11667513163762),
  (79149744547199932710820108696, 11657502425614),
  (79149723443480488950350267534, 11647517410998),
  (79149702375866656392416473730, 11637558009937),
  (79149681344235102372361974753, 11627624113111),
  (79149660348463125083762643585, 11617715611855),
  (79149639388428649283216787791, 11607832398146),
  (79149618464010222031627876327, 11597974364607),
  (79149597575087008471608754290, 11588141404497),
  (79149576721538787640640318836, 11578333411708),
  (79149555903245948319621973072, 11568550280758),
  (79149535120089484916455459560, 11558791906789),
  (79149514371950993384307902188, 11549058185563),
  (79149493658712667174204055433, 11539349013451),
  (79149472980257293221601874192, 11529664287436),
  (79149452336468247966609576448, 11520003905105),
  (79149431727229493407506375674, 11510367764644),
  (79149411152425573187233011065, 11500755764835),
  (79149390611941608712522102097, 11491167805048),
  (79149370105663295305342200418, 11481603785243),
  (79149349633476898386333207390, 11472063605959),
  (79149329195269249689914570578, 11462547168315),
  (79149308790927743510751367723, 11453054374001),
  (79149288420340332981267033185, 11443585125276),
  (79149268083395526379895080012, 11434139324967),
  (79149247779982383469765721579, 11424716876457),
  (79149227509990511867526800703, 11415317683688),
  (79149207273310063442001892097, 11405941651154),
  (79149187069831730742391856538, 11396588683898),
  (79149166899446743455729492969, 11387258687504),
  (79149146762046864893300258502, 11377951568101),
  (79149126657524388505745306639, 11368667232350),
  (79149106585772134426566331609, 11359405587446),
  (79149086546683446043754902138, 11350166541113),
  (79149066540152186599272121857, 11340950001598),
  (79149046566072735816107566530, 11331755877669),
  (79149026624339986552649520903, 11322584078613),
  (79149006714849341484101570882, 11313434514227),
  (79148986837496709810683600460, 11304307094819),
  (79148966992178503992358197959, 11295201731203),
  (79148947178791636509826393222, 11286118334695),
  (79148927397233516651539527004, 11277056817108),
  (79148907647402047326476896469, 11268017090752),
  (79148887929195621902441626922, 11258999068426),
  (79148868242513121069629990263, 11250002663419),
  (79148848587253909729232125619, 11241027789503),
  (79148828963317833906824817721, 11232074360930),
  (79148809370605217690319654302, 11223142292431),
  (79148789809016860192232515685, 11214231499210),
  (79148770278454032536042948158, 11205341896942),
  (79148750778818474866414538308, 11196473401768),
  (79148731310012393383049938549, 11187625930294),
  (79148711871938457397956695221, 11178799399586),
  (79148692464499796415902500174, 11169993727168),
  (79148673087599997237840925262, 11161208831018),
  (79148653741143101087091106987, 11152444629564),
  (79148634425033600758057226164, 11143701041681),
  (79148615139176437787275975300, 11134977986692),
  (79148595883476999646582524836, 11126275384357)]
def tf10 : List (ℕ × ℕ) := [
  (79148576657841116958187788911, 11117593154876),
  (79148557462175060731462052237, 11108931218887),
  (79148538296385539621222252488, 11100289497455),
  (79148519160379697207322417628, 11091667912079),
  (79148500054065109295348935285, 11083066384680),
  (79148480977349781238224481933, 11074484837606),
  (79148461930142145278526563746, 11065923193622),
  (79148442912351057911328718755, 11057381375913),
  (79148423923885797267374501945, 11048859308076),
  (79148404964656060516396421294, 11040356914121),
  (79148386034571961290394014048, 11031874118466),
  (79148367133544027126687248937, 11023410845937),
  (79148348261483196930563412016, 11014967021760),
  (79148329418300818457337581607, 11006542571562),
  (79148310603908645813648721849, 10998137421370),
  (79148291818218836977815324877, 10989751497603),
  (79148273061143951339076409016, 10981384727073),
  (79148254332596947255545534924, 10973037036983),
  (79148235632491179630707333569, 10964708354920),
  (79148216960740397508287849752, 10956398608857),
  (79148198317258741685331792684, 10948107727148),
  (79148179701960742343321551406, 10939835638527),
  (79148161114761316697174577699, 10931582272102),
  (79148142555575766661957463021, 10923347557358),
  (79148124024319776537156739116, 10915131424148),
  (79148105520909410708348114555, 10906933802695),
  (79148087045261111366107521935, 10898754623590),
  (79148068597291696242008992963, 10890593817786),
  (79148050176918356361556001501, 10882451316597),
  (79148031784058653813894518142, 10874327051697),
  (79148013418630519538157604192, 10866220955116),
  (79147995080552251126292938424, 10858132959239),
  (79147976769742510642226216762, 10850062996802),
  (79147958486120322457214893581, 10842011000890),
  (79147940229605071101248243579, 10833976904936),
  (79147922000116499130351215666, 10825960642718),
  (79147903797574705009651025097, 10817962148354),
  (79147885621900141012066887479, 10809981356306),
  (79147867473013611132484738443, 10802018201372),
  (79147849350836269017280206066, 10794072618685),
  (79147831255289615909054509603, 10786144543713),
  (79147813186295498606449348114, 10778233912253),
  (79147795143776107438908216258, 10770340660435),
  (79147777127653974256252942186, 10762464724712),
  (79147759137851970432945584195, 10754606041865),
  (79147741174293304886907148942, 10746764548994),
  (79147723236901522112765904629, 10738940183524),
  (79147705325600500229409358023, 10731132883195),
  (79147687440314449041715244459, 10723342586064),
  (79147669580967908116338145523, 10715569230504),
  (79147651747485744871429599911, 10707812755198),
  (79147633939793152680170809323, 10700073099142),
  (79147616157815648987998263339, 10692350201637),
  (79147598401479073443403815192, 10684644002292),
  (79147580670709586042191934423, 10676954441021),
  (79147562965433665285078042731, 10669281458038),
  (79147545285578106348513006107, 10661624993860),
  (79147527631070019268620009720, 10653984989301),
  (79147510001836827138131182222, 10646361385470),
  (79147492397806264316212463248, 10638754123773),
  (79147474818906374651066322208, 10631163145907),
  (79147457265065509715203037951, 10623588393862),
  (79147439736212327053272337986, 10616029809914),
  (79147422232275788442348272490, 10608487336628)]
def tf11 : List (ℕ × ℕ) := [
  (79147404753185158164561262818, 10600960916854),
  (79147387298870001291972316498, 10593450493724),
  (79147369869260181983585441163, 10585956010654),
  (79147352464285861794395318511, 10578477411338),
  (79147335083877497996368316410, 10571014639748),
  (79147317727965841911255922863, 10563567640134),
  (79147300396481937255140679790, 10556136357020),
  (79147283089357118494615677637, 10548720735200),
  (79147265806523009214499643885, 10541320719744),
  (79147248547911520496990619653, 10533936255987),
  (79147231313454849312162168948, 10526567289533),
  (79147214103085476919707004887, 10519213766254),
  (79147196916736167281833846459, 10511875632284),
  (79147179754339965487224238280, 10504552834020),
  (79147162615830196185956974467, 10497245318120),
  (79147145501140462035308666318, 10489953031503),
  (79147128410204642156339882054, 10482675921344),
  (79147111342956890601177165617, 10475413935075),
  (79147094299331634830902110514, 10468167020382),
  (79147077279263574203959524099, 10460935125204),
  (79147060282687678474997567555, 10453718197733),
  (79147043309539186304053597406, 10446516186407),
  (79147026359753603776000265633, 10439329039918),
  (79147009433266702930167257620, 10432156707199),
  (79146992530014520300054860237, 10424999137432),
  (79146975649933355463056356580, 10417856280041),
  (79146958792959769600107039253, 10410728084694),
  (79146941959030584065178420759, 10403614501298),
  (79146925148082878964536997658, 10396515480000),
  (79146908360053991745687694760, 10389430971184),
  (79146891594881515795922876836, 10382360925471),
  (79146874852503299050398568261, 10375305293718),
  (79146858132857442609660265796, 10368264027014),
  (79146841435882299366541466359, 10361237076680),
  (79146824761516472642358760380, 10354224394268),
  (79146808109698814832328062118, 10347225931559),
  (79146791480368426060127261382, 10340241640563),
  (79146774873464652841531286413, 10333271473516),
  (79146758288927086757046265446, 10326315382876),
  (79146741726695563133470164681, 10319373321330),
  (79146725186710159734307963237, 10312445241784),
  (79146708668911195458970101120, 10305531097364),
  (79146692173239229050683604503, 10298630841420),
  (79146675699635057813045953720, 10291744427516),
  (79146659248039716335152413388, 10284871809436),
  (79146642818394475225228191143, 10278012941178),
  (79146626410640839852697431604, 10271167776955),
  (79146610024720549098621685557, 10264336271192),
  (79146593660575574114441120903, 10257518378530),
  (79146577318148117088952361927, 10250714053815),
  (79146560997380610023457456769, 10243923252107),
  (79146544698215713515019079906, 10237145928671),
  (79146528420596315547757676890, 10230382038980),
  (79146512164465530292126852733, 10223631538715),
  (79146495929766696912103893177, 10216894383756),
  (79146479716443378380232889749, 10210170530192),
  (79146463524439360300458515076, 10203459934311),
  (79146447353698649738689064395, 10196762552602),
  (79146431204165474061027942758, 10190078341754),
  (79146415075784279779613335025, 10183407258655),
  (79146398968499731406006347548, 10176749260390),
  (79146382882256710312068456445, 10170104304239),
  (79146366817000313598269637708, 10163472347678),
  (79146350772675852969369089057, 10156853348378)]
def tf12 : List (ℕ × ℕ) := [
  (79146334749228853617410982592, 10150247264200),
  (79146318746605053111978210903, 10143654053200),
  (79146302764750400297647607493, 10137073673621),
  (79146286803611054198590635181, 10130506083898),
  (79146270863133382930264043641, 10123951242652),
  (79146254943263962618135499505, 10117409108694),
  (79146239043949576323389689505, 10110879641019),
  (79146223165137212975560889076, 10104362798808),
  (79146207306774066312038475706, 10097858541424),
  (79146191468807533824392348183, 10091366828415),
  (79146175651185215711465689790, 10084887619511),
  (79146159853854913839182985515, 10078420874620),
  (79146144076764630707021670517, 10071966553834),
  (79146128319862568421096249491, 10065524617419),
  (79146112583097127673804184213, 10059095025822),
  (79146096866416906729983299575, 10052677739666),
  (79146081169770700419530906767, 10046272719749),
  (79146065493107499136435286070, 10039879927043),
  (79146049836376487844170611034, 10033499322696),
  (79146034199527045087406830620, 10027130868025),
  (79146018582508742009986456326, 10020774524522),
  (79146002985271341379120627354, 10014430253848),
  (79145987407764796615757248630, 10008098017835),
  (79145971849939250831074413972, 10001777778482),
  (79145956311745035869052739955, 9995469497956), (79145940793132671355080645141, 9989173138592),
  (79145925294052863750547014308, 9982888662891), (79145909814456505413376088232, 9976616033517),
  (79145894354294673664459816450, 9970355213300), (79145878913518629859943303337, 9964106165232),
  (79145863492079818469319366787, 9957868852467), (79145848089929866159288613881, 9951643238322),
  (79145832707020580883341819119, 9945429286271), (79145817343303950977021768229, 9939226959952),
  (79145801998732144258822104234, 9933036223157), (79145786673257507136681082362, 9926857039838),
  (79145771366832563720028506674, 9920689374105), (79145756079410014937344483877, 9914533190220),
  (79145740810942737659188988845, 9908388452605), (79145725561383783826661591796, 9902255125832),
  (79145710330686379585251049057, 9896133174628), (79145695118803924424034807800, 9890022563872),
  (79145679925689990320188820176, 9883923258597), (79145664751298320888768403882, 9877835223982),
  (79145649595582830537721224486, 9871758425361), (79145634458497603628093809772, 9865692828214),
  (79145619339996893639393337982, 9859638398169), (79145604240035122340066770287, 9853595101004),
  (79145589158566878963059722936, 9847562902642), (79145574095546919386417796586, 9841541769152),
  (79145559050930165318893399102, 9835531666748), (79145544024671703490521413922, 9829532561788),
  (79145529016726784848127378678, 9823544420774), (79145514027050823755732148416, 9817567210351),
  (79145499055599397199817324348, 9811600897305), (79145484102328243999416032687, 9805645448564),
  (79145469167193264020993938797, 9799700831195), (79145454250150517398085679662, 9793767012406),
  (79145439351156223755652192545, 9787843959544), (79145424470166761439124709743, 9781931640092),
  (79145409607138666748101478567, 9776030021672), (79145394762028633174663552067, 9770139072043),
  (79145379934793510646276279728, 9764258759099), (79145365125390304773243408253, 9758389050868)]
def tf13 : List (ℕ × ℕ) := [
  (79145350333776176100680980805, 9752529915515), (79145335559908439364978498643, 9746681321337),
  (79145320803744562754715082009, 9740843236763), (79145306065242167175998637403, 9735015630356),
  (79145291344359025522196306163, 9729198470811), (79145276641053061948024734363, 9723391726951),
  (79145261955282351147968966745, 9717595367731), (79145247287005117638999027469, 9711809362236),
  (79145232636179735047553508189, 9706033679678), (79145218002764725400759739098, 9700268289398),
  (79145203386718758421860371444, 9694513160864), (79145188788000650829816450334, 9688768263672),
  (79145174206569365643057304711, 9683033567541), (79145159642384011487347827039, 9677309042319),
  (79145145095403841907743958557, 9671594657975), (79145130565588254684607437046, 9665890384605),
  (79145116052896791153651102814, 9660196192426), (79145101557289135529986295111, 9654512051780),
  (79145087078725114236144105543, 9648837933128), (79145072617164695234042487084, 9643173807055),
  (79145058172567987360871447272, 9637519644267), (79145043744895239668868781910, 9631875415587),
  (79145029334106840768959031231, 9626241091960), (79145014940163318178228564021, 9620616644450),
  (79145000563025337671209916631, 9615002044238), (79144986202653702634948733169, 9609397262622),
  (79144971859009353427826870513, 9603802271020), (79144957532053366742115447069, 9598217040963),
  (79144943221746954970231827510, 9592641544099), (79144928928051465574674747066, 9587075752192),
  (79144914650928380461611988272, 9581519637119), (79144900390339315358095230539, 9575973170873),
  (79144886146246019192876898369, 9570436325559), (79144871918610373480804037697, 9564909073394),
  (79144857707394391710764451516, 9559391386708), (79144843512560218737160525832, 9553883237944),
  (79144829334070130174886375008, 9548384599654), (79144815171886531797784131776, 9542895444501),
  (79144801025971958940555401559, 9537415745258), (79144786896289075904104093391, 9531945474808),
  (79144772782800675364287030558, 9526484606141), (79144758685469677784048933174, 9521033112358),
  (79144744604259130828918552294, 9515590966665), (79144730539132208785842920801, 9510158142376),
  (79144716490052211985336870291, 9504734612911), (79144702456982566226925145446, 9499320351798),
  (79144688439886822207854628020, 9493915332668), (79144674438728654955054361536, 9488519529258),
  (79144660453471863260321245177, 9483132915410), (79144646484080369118709441057, 9477755465068),
  (79144632530518217170101713244, 9472387152281), (79144618592749574143941089483, 9467027951200),
  (79144604670738728307101407557, 9461677836079), (79144590764450088914875477728, 9456336781272),
  (79144576873848185665059760621, 9451004761237), (79144562998897668155114626339, 9445681750529),
  (79144549139563305342379425546, 9440367723807), (79144535295809985007321766682, 9435062655828),
  (79144521467602713219800555454, 9429766521447), (79144507654906613808322513285, 9424479295620),
  (79144493857686927832272050470, 9419200953399), (79144480075909013057094527458, 9413931469936),
  (79144466309538343432413093933, 9408670820478), (79144452558540508573059450208, 9403418980370)]
def tf14 : List (ℕ × ℕ) := [
  (79144438822881213242999028940, 9398175925053), (79144425102526276842131247254, 9392941630063),
  (79144411397441632895945630139, 9387716071033), (79144397707593328548014755364, 9382499223689),
  (79144384032947524055305118276, 9377291063851), (79144370373470492286287161577, 9372091567436),
  (79144356729128618221825860656, 9366900710451), (79144343099888398458833399263, 9361718468998),
  (79144329485716440716665613145, 9356544819269), (79144315886579463346244020990, 9351379737551),
  (79144302302444294841885402347, 9346223200221), (79144288733277873355821021388, 9341075183746),
  (79144275179047246215387733278, 9335935664686), (79144261639719569442873346666, 9330804619691),
  (79144248115262107277998751276, 9325682025497), (79144234605642231703019453970, 9320567858935),
  (79144221110827421970429299721, 9315462096920), (79144207630785264133249285995, 9310364716458),
  (79144194165483450577884509805, 9305275694642), (79144180714889779559532416413, 9300195008653),
  (79144167278972154740125647221, 9295122635760), (79144153857698584728792911769, 9290058553316),
  (79144140451037182624821435148, 9285002738763), (79144127058956165563104657307, 9279955169627),
  (79144113681423854262058984876, 9274915823521), (79144100318408672573993519205, 9269884678142),
  (79144086969879147037916806280, 9264861711272), (79144073635803906434764775123, 9259846900777),
  (79144060316151681345034151164, 9254840224606), (79144047010891303708805749923, 9249841660793),
  (79144033719991706388142174169, 9244851187454), (79144020443421922731844554515, 9239868782787),
  (79144007181151086142553089211, 9234894425074), (79143993933148429646176253726, 9229928092677),
  (79143980699383285463633664488, 9224969764039), (79143967479825084584897694006, 9220019417686),
  (79143954274443356345319046488, 9215077032224), (79143941083207728004221613946, 9210142586338),
  (79143927906087924325752042766, 9205216058793), (79143914743053767161969549735, 9200297428434),
  (79143901594075175038161634618, 9195386674186), (79143888459122162740371443514, 9190483775051),
  (79143875338164840905122643529, 9185588710110), (79143862231173415611327774603, 9180701458521),
  (79143849138118187974366148805, 9175821999522), (79143836058969553742317470987, 9170950312425),
  (79143822993698002894337457348, 9166086376622), (79143809942274119241161830295, 9161230171578),
  (79143796904668580027725168951, 9156381676837), (79143783880852155537881194723, 9151540872017),
  (79143770870795708701211170642, 9146707736812), (79143757874470194701907191574, 9141882250992),
  (79143744891846660589717239997, 9137064394398), (79143731922896244892938978795, 9132254146950),
  (79143718967590177233449348488, 9127451488639), (79143706025899777943757131438, 9122656399530),
  (79143693097796457686065739922, 9117868859762), (79143680183251717073333578529, 9113088849547),
  (79143667282237146292319424071, 9108316349167), (79143654394724424728600358244, 9103551338980),
  (79143641520685320593549879430, 9098793799414), (79143628660091690553263910555, 9094043710967),
  (79143615812915479359422509567, 9089301054211), (79143602979128719482075178102, 9084565809787)]
def tf15 : List (ℕ × ℕ) := [
  (79143590158703530744337752089, 9079837958408), (79143577351612119958988945535, 9075117480856),
  (79143564557826780566954705504, 9070404357982), (79143551777319892277668622298, 9065698570709),
  (79143539010063920711296724227, 9061000100028), (79143526256031417042815070895, 9056308926998),
  (79143513515195017647928642925, 9051625032748), (79143500787527443750820109190, 9046948398474),
  (79143488073001501073717135200, 9042279005441), (79143475371590079488266978122, 9037616834982),
  (79143462683266152668707195097, 9032961868495), (79143450008002777746821372021, 9028314087447),
  (79143437345773094968668859794, 9023673473371), (79143424696550327353077584261, 9019040007868),
  (79143412060307780351889074560, 9014413672601), (79143399437018841511944932543, 9009794449304),
  (79143386826656980138804043140, 9005182319773), (79143374229195746962179902203, 9000577265869),
  (79143361644608773803087514337, 8995979269520), (79143349072869773242689388620, 8991388312717),
  (79143336513952538292830234873, 8986804377516), (79143323967830942068250037277, 8982227446036),
  (79143311434478937460465255714, 8977657500461), (79143298913870556813307978143, 8973094523038),
  (79143286405979911600112919666, 8968538496076), (79143273910781192102542235745, 8963989401948),
  (79143261428248667091038188190, 8959447223090), (79143248958356683506893773166, 8954911941998),
  (79143236501079666145931490494, 8950383541232), (79143224056392117343780503018, 8945862003413),
  (79143211624268616662742503697, 8941347311223), (79143199204683820580236676465, 8936839447407),
  (79143186797612462178814204672, 8932338394768), (79143174403029350837732848235, 8927844136172),
  (79143162020909371926082177277, 8923356654543), (79143149651227486497450116287, 8918875932868),
  (79143137293958730986121518425, 8914401954190), (79143124949078216904799554759, 8909934701615),
  (79143112616561130543840767821, 8905474158306), (79143100296382732671994702927, 8901020307485),
  (79143087988518358238639094320, 8896573132435), (79143075692943416077501646230, 8892132616495),
  (79143063409633388611859511525, 8887698743062), (79143051138563831561207632687, 8883271495593),
  (79143038879710373649387171408, 8878850857600), (79143026633048716314165314194, 8874436812655),
  (79143014398554633418257801960, 8870029344386), (79143002176203970961785591690, 8865628436477),
  (79142989965972646796157117910, 8861234072670), (79142977767836650339367680842, 8856846236762),
  (79142965581772042292707546847, 8852464912607), (79142953407754954358870404961, 8848090084116),
  (79142941245761588961453881111, 8843721735252), (79142929095768218965843868932, 8839359850037),
  (79142916957751187401474492927, 8835004412547), (79142904831686907185455576179, 8830655406911),
  (79142892717551860847559540745, 8826312817317), (79142880615322600256559724431, 8821976628002),
  (79142868524975746347912152726, 8817646823261), (79142856446487988852772859332, 8813323387442),
  (79142844379836086028342902970, 8809006304946), (79142832324996864389533281952, 8804695560227),
  (79142820281947218441942001380, 8800391137794), (79142808250664110416135600841, 8796093022208)]
def tf16 : List (ℕ × ℕ) := [
  (79142796231124570003227502968, 8791801198082), (79142784223305694091745595452, 8787515650083),
  (79142772227184646505781510771, 8783236362929), (79142760242738657744414119277, 8778963321390),
  (79142748269945024722399802208, 8774696510289), (79142736308781110512122121733, 8770435914500),
  (79142724359224344086793555297, 8766181518948), (79142712421252220064902011290, 8761933308609),
  (79142700494842298455894892426, 8757691268512), (79142688579972204407093522257, 8753455383732),
  (79142676676619627951830798789, 8749225639401), (79142664784762323758804987490, 8745002020695),
  (79142652904378110882642613773, 8740784512844), (79142641035444872515663462589, 8736573101126),
  (79142629177940555740840739864, 8732367770870), (79142617331843171285949497299, 8728168507452),
  (79142605497130793278896468458, 8723975296301), (79142593673781559004224510128, 8719788122892),
  (79142581861773668660784888609, 8715606972748), (79142570061085385120570695997, 8711431831444),
  (79142558271695033688704726449, 8707262684600), (79142546493581001864575187153, 8703099517886),
  (79142534726721739104112662987, 8698942317019), (79142522971095756583201797854, 8694791067765),
  (79142511226681626962221199326, 8690645755936), (79142499493457984151705116515, 8686506367391),
  (79142487771403523079120484107, 8682372888039), (79142476060496999456752968110, 8678245303832),
  (79142464360717229550695691217, 8674123600772), (79142452672043089950934357695, 8670007764905),
  (79142440994453517342522539379, 8665897782325), (79142429327927508277840925756, 8661793639172),
  (79142417672444118949934382141, 8657695321630), (79142406027982464966920700732, 8653602815932),
  (79142394394521721127464969764, 8649516108353), (79142382772041121197313526092, 8645435185215),
  (79142371160519957686881496405, 8641360032887), (79142359559937581629887971777, 8637290637778),
  (79142347970273402363032899504, 8633226986348), (79142336391506887306709815121, 8629169065096),
  (79142324823617561746748576129, 8625116860569), (79142313266585008617182297340, 8621070359356),
  (79142301720388868284032725776, 8617029548091), (79142290185008838330108330903, 8612994413453),
  (79142278660424673340809423417, 8608964942161), (79142267146616184690934653067, 8604941120982),
  (79142255643563240332483272920, 8600922936724), (79142244151245764583447594147, 8596910376236),
  (79142232669643737917590091797, 8592903426414), (79142221198737196755199658153, 8588902074194),
  (79142209738506233254821536114, 8584906306556), (79142198288930995105955500630, 8580916110520),
  (79142186849991685322716891546, 8576931473152), (79142175421668562038455136274, 8572952381556),
  (79142164003941938301324435484, 8568978822880), (79142152596792181870801319584, 8565010784315),
  (79142141200199715015143818028, 8561048253090), (79142129814145014309787017505, 8557091216478),
  (79142118438608610436669818883, 8553139661792), (79142107073571087984487736271, 8549193576386),
  (79142095719013085249866614877, 8545252947655), (79142084374915294039452177366, 8541317763036),
  (79142073041258459472910341205, 8537388010004), (79142061718023379786833282071, 8533463676076)]
def tf17 : List (ℕ × ℕ) := [
  (79142050405190906139546250672, 8529544748808), (79142039102741942416810182437, 8525631215797),
  (79142027810657445038415171357, 8521723064679), (79142016528918422765659910886, 8517820283130),
  (79142005257505936509712236162, 8513922858866), (79141993996401099140845932977, 8510030779641),
  (79141982745585075298549009846, 8506144033250), (79141971505039081202498660200, 8502262607525),
  (79141960274744384464398172213, 8498386490338), (79141949054682303900671074025, 8494515669600),
  (79141937844834209346007832138, 8490650133259), (79141926645181521467760450581, 8486789869302),
  (79141915455705711581180348027, 8482934865756), (79141904276388301465494919428, 8479085110683),
  (79141893107210863180818217900, 8475240592186), (79141881948155018885891221528, 8471401298402),
  (79141870799202440656647178529, 8467567217510), (79141859660334850305597552726, 8463738337722),
  (79141848531534019202034119625, 8459914647291), (79141837412781768093042791512, 8456096134504),
  (79141826304059966925324777900, 8452282787688), (79141815205350534667820715384, 8448474595205),
  (79141804116635439135133428496, 8444671545453), (79141793037896696811745010428, 8440873626869),
  (79141781969116372677023939680, 8437080827923), (79141770910276580031017975574, 8433293137125),
  (79141759861359480321028602331, 8429510543018), (79141748822347282968962817947, 8425733034183),
  (79141737793222245199458090479, 8421960599235), (79141726773966671868776330486, 8418193226826),
  (79141715764562915294462754387, 8414430905642), (79141704764993375085765539253, 8410673624408),
  (79141693775240497974812195208, 8406921371879), (79141682795286777648538606986, 8403174136849),
  (79141671825114754581366721490, 8399431908146), (79141660864707015868626883229, 8395694674631),
  (79141649914046195060720844409, 8391962425203), (79141638973114971998021501181, 8388235148792),
  (79141628041896072646505432046, 8384512834364), (79141617120372268934114338823, 8380795470921),
  (79141606208526378587841514752, 8377083047496), (79141595306341264971539488309, 8373375553158),
  (79141584413799836924445015193, 8369672977008), (79141573530885048600417614598, 8365975308183),
  (79141562657579899307887869387, 8362282535852), (79141551793867433350511733172, 8358594649218),
  (79141540939730739868527110433, 8354911637517), (79141530095152952680808998868, 8351233490019),
  (79141519260117250127619506000, 8347560196025), (79141508434606854914049074769, 8343891744872),
  (79141497618605033954145275376, 8340228125927), (79141486812095098215725543015, 8336569328591),
  (79141476015060402565870263354, 8332915342297), (79141465227484345617092629698, 8329266156512),
  (79141454449350369574181717662, 8325621760732), (79141443680641960081715244953, 8321982144487),
  (79141432921342646072238505459, 8318347297341), (79141422171435999615105988292, 8314717208887),
  (79141411430905635765982213747, 8311091868750), (79141400699735212416998339294, 8307471266588),
  (79141389977908430147561109711, 8303855392089), (79141379265409032075810746352, 8300244234975),
  (79141368562220803710724391251, 8296637784996), (79141357868327572804861742323, 8293036031935)]
def tf18 : List (ℕ × ℕ) := [
  (79141347183713209207749536389, 8289438965605), (79141336508361624719901556993, 8285846575852),
  (79141325842256772947470864169, 8282258852551), (79141315185382649157530963301, 8278675785608),
  (79141304537723290133982650100, 8275097364958), (79141293899262774034083288447, 8271523580570),
  (79141283269985220245595297456, 8267954422440), (79141272649874789244550643560, 8264389880596),
  (79141262038915682453628152772, 8260829945096), (79141251437092142101140477439, 8257274606027),
  (79141240844388451080627570897, 8253723853506), (79141230260788932811053542342, 8250177677680),
  (79141219686277951097603783051, 8246636068726), (79141209120839909993079273746, 8243099016850),
  (79141198564459253659885001449, 8239566512288), (79141188017120466232609432585, 8236038545305),
  (79141177478808071681192007381, 8232515106194), (79141166949506633674675638781, 8228996185278),
  (79141156429200755445541217130, 8225481772910), (79141145917875079654621139804, 8221971859469),
  (79141135415514288256588902758, 8218466435366), (79141124922103102366021808636, 8214965491039),
  (79141114437626282124033863648, 8211469016954), (79141103962068626565475952841, 8207977003606),
  (79141093495414973486700400721, 8204489441518), (79141083037650199313887041378, 8201006321241),
  (79141072588759218971927939336, 8197527633356), (79141062148726985753867919341, 8194053368468),
  (79141051717538491190898080115, 8190583517215), (79141041295178764922899483886, 8187118070257),
  (79141030881632874569534230083, 8183657018287), (79141020476885925601881138123, 8180200352021),
  (79141010080923061214613280620, 8176748062206), (79140999693729462198714624610, 8173300139615),
  (79140989315290346814733054592, 8169856575047), (79140978945590970666567067239, 8166417359329),
  (79140968584616626575783443601, 8162982483316), (79140958232352644456463220483, 8159551937889),
  (79140947888784391190573298407, 8156125713956), (79140937553897270503861039242, 8152703802450),
  (79140927227676722842269222093, 8149286194334), (79140916910108225248868741498, 8145872880595),
  (79140906601177291241306447289, 8142463852248), (79140896300869470689765540724, 8139059100331),
  (79140886009170349695435956603, 8135658615913), (79140875726065550469492176115, 8132262390085),
  (79140865451540731212575930091, 8128870413966), (79140855185581585994781267148, 8125482678702),
  (79140844928173844636139475956, 8122099175462), (79140834679303272587601365468, 8118719895442),
  (79140824438955670812514421495, 8115344829865), (79140814207116875668592372441, 8111973969977),
  (79140803983772758790374711344, 8108607307052), (79140793768909226972173735629, 8105244832386),
  (79140783562512222051506680098, 8101886537304), (79140773364567720793010532774, 8098532413154),
  (79140763175061734772837137143, 8095182451309), (79140752993980310263526198235, 8091836643168),
  (79140742821309528119353823740, 8088494980154), (79140732657035503662154245063, 8085157453716),
  (79140722501144386567612376797, 8081824055325), (79140712353622360752024886629, 8078494776479),
  (79140702214455644259527461066, 8075169608700), (79140692083630489149785965754, 8071848543534)]
def tf19 : List (ℕ × ℕ) := [
  (79140681961133181386149212357, 8068531572552), (79140671846950040724261057148, 8065218687349),
  (79140661741067420601129569517, 8061909879543), (79140651643471708024651021589, 8058605140778),
  (79140641554149323463586463039, 8055304462720), (79140631473086720737988658020, 8052007837060),
  (79140621400270386910077173823, 8048715255513), (79140611335686842175559423553, 8045426709816),
  (79140601279322639755395477666, 8042142191733), (79140591231164365788004471690, 8038861693048),
  (79140581191198639221910449852, 8035585205570), (79140571159412111708825496660, 8032312721132),
  (79140561135791467497168020712, 8029044231588), (79140551120323423326014067189, 8025779728818),
  (79140541112994728319479547543, 8022519204723), (79140531113792163881531286908, 8019262651227),
  (79140521122702543591224801682, 8016010060280), (79140511139712713098366731580, 8012761423850),
  (79140501164809550019599862212, 8009516733933), (79140491197979963834908685954, 8006275982542),
  (79140481239210895784543460489, 8003039161717), (79140471288489318766360735932, 7999806263520),
  (79140461345802237233578332928, 7996577280033), (79140451411136687092942765510, 7993352203362),
  (79140441484479735603307113815, 7990131025635), (79140431565818481274617363010, 7986913739004),
  (79140421655140053767305235963, 7983700335639), (79140411752431613792085558272, 7980490807737),
  (79140401857680353010156205333, 7977285147512), (79140391970873493933798692054, 7974083347203),
  (79140382091998289827377476748, 7970885399071), (79140372221042024608736061519, 7967691295397),
  (79140362357992012750987982256, 7964501028484), (79140352502835599184700791973, 7961314590657),
  (79140342655560159200471151910, 7958131974264), (79140332816153098351889155313, 7954953171670),
  (79140322984601852358890019304, 7951778175267), (79140313160893887011491290670, 7948606977464),
  (79140303345016698073913721733, 7945439570692), (79140293536957811189083982772, 7942275947405),
  (79140283736704781783517387630, 7939116100076), (79140273944245194972578819353, 7935960021200),
  (79140264159566665466120052740, 7932807703291), (79140254382656837474491680735, 7929659138887),
  (79140244613503384614927861539, 7926514320545), (79140234852094009818302113209, 7923373240841),
  (79140225098416445236252392365, 7920235892375), (79140215352458452148673703359, 7917102267765),
  (79140205614207820871576494007, 7913972359650), (79140195883652370665309103600, 7910846160689),
  (79140186160779949643142538517, 7907723663563), (79140176445578434680215860272, 7904604860972),
  (79140166738035731322840480305, 7901489745634), (79140157038139773698161665225, 7898378310292),
  (79140147345878524424175565551, 7895270547705), (79140137661239974520100090313, 7892166450652),
  (79140127984212143317097959060, 7889066011935), (79140118314783078369350272038, 7885969224372),
  (79140108652940855365478948378, 7882876080804), (79140098998673578040316391214, 7879786574088),
  (79140089351969378087020747640, 7876700697105), (79140079712816415069535140350, 7873618442753),
  (79140070081202876335389256720, 7870539803948), (79140060457116976928841689886, 7867464773627)]
def tf20 : List (ℕ × ℕ) := [
  (79140050840546959504361435176, 7864393344749), (79140041231481094240446953962, 7861325510286),
  (79140031629907678753781225667, 7858261263235), (79140022035815038013721217288, 7855200596610),
  (79140012449191524257120208323, 7852143503442), (79140002870025516903481417539, 7849089976784),
  (79139993298305422470441386435, 7846040009707), (79139983734019674489581582679, 7842993595300),
  (79139974177156733422566695124, 7839950726671), (79139964627705086577608100335, 7836911396948),
  (79139955085653248026250988771, 7833875599276), (79139945550989758520483646984, 7830843326819),
  (79139936023703185410167400332, 7827814572760), (79139926503782122560785728796, 7824789330300),
  (79139916991215190271511076535, 7821767592659), (79139907485991035193587883805, 7818749353074),
  (79139897988098330249030377816, 7815734604802), (79139888497525774549633666995, 7812723341116),
  (79139879014262093316296690963, 7809715555311), (79139869538296037798655586344, 7806711240695),
  (79139860069616385195026036263, 7803710390597), (79139850608211938572653179098, 7800712998364),
  (79139841154071526788267659713, 7797719057360), (79139831707184004408946413987, 7794728560967),
  (79139822267538251633276785042, 7791741502586), (79139812835123174212822577066, 7788757875632),
  (79139803409927703373890660110, 7785777673543), (79139793991940795739596746657, 7782800889770),
  (79139784581151433252228968137, 7779827517784), (79139775177548623095907886900, 7776857551072),
  (79139765781121397619541586441, 7773890983140), (79139756391858814260074489927, 7770927807510),
  (79139747009749955466028564259, 7767968017722), (79139737634783928621335574067, 7765011607332),
  (79139728266949865969459057156, 7762058569915), (79139718906236924537804699974, 7759108899062),
  (79139709552634286062417798713, 7756162588380), (79139700206131156912966498620, 7753219631496),
  (79139690866716768018009511069, 7750280022052), (79139681534380374790547014802, 7747343753705),
  (79139672209111257053853454636, 7744410820133), (79139662890898718967590957734, 7741481215027),
  (79139653579732088954202094323, 7738554932097), (79139644275600719625580716457, 7735631965069),
  (79139634978493987710019615138, 7732712307684), (79139625688401293979433742749, 7729795953702),
  (79139616405312063176857754364, 7726882896899), (79139607129215743944216628072, 7723973131065),
  (79139597860101808750368130994, 7721066650010), (79139588597959753819415904166, 7718163447557),
  (79139579342779099059291945890, 7715263517548), (79139570094549387990607279605, 7712366853838),
  (79139560853260187675769598698, 7709473450302), (79139551618901088648366686986, 7706583300829),
  (79139542391461704842814419949, 7703696399322), (79139533170931673524268158014, 7700812739704),
  (79139523957300655218796349443, 7697932315912), (79139514750558333643815166552, 7695055121898),
  (79139505550694415638783005150, 7692181151631), (79139496357698631096153683192, 7689310399095),
  (79139487171560732892587180724, 7686442858291), (79139477992270496820416769243, 7683578523234),
  (79139468819817721519371384589, 7680717387956), (79139459654192228408552103474, 7677859446503)]
def tf21 : List (ℕ × ℕ) := [
  (79139450495383861618661589675, 7675004692938), (79139441343382487924485381812, 7672153121340),
  (79139432198177996677623900521, 7669304725800), (79139423059760299739474058632, 7666459500428),
  (79139413928119331414459363781, 7663617439348), (79139404803245048383507408630, 7660778536699),
  (79139395685127429637773649598, 7657942786634), (79139386573756476412610380716, 7655110183324),
  (79139377469122212121779814843, 7652280720953), (79139368371214682291910190147, 7649454393721),
  (79139359280023954497193825316, 7646631195841), (79139350195540118294326052529, 7643811121544),
  (79139341117753285157683962766, 7640994165075), (79139332046653588414743903493, 7638180320691),
  (79139322982231183181736674256, 7635369582667), (79139313924476246299539371116, 7632561945292),
  (79139304873378976269802836285, 7629757402870), (79139295828929593191313674654, 7626955949718),
  (79139286791118338696589804281, 7624157580168), (79139277759935475888708513165, 7621362288569),
  (79139268735371289278365999932, 7618570069282), (79139259717416084721167381309, 7615780916683),
  (79139250706060189355146154427, 7612994825162), (79139241701293951538512107236, 7610211789125),
  (79139232703107740787626675405, 7607431802991), (79139223711491947715204749246, 7604654861192),
  (79139214726436983968741939262, 7601880958178), (79139205747933282169166313992, 7599110088409),
  (79139196775971295849713628854, 7596342246362), (79139187810541499395025069680, 7593577426526),
  (79139178851634387980466539627, 7590815623407), (79139169899240477511668523074, 7588056831521),
  (79139160953350304564285565035, 7585301045401), (79139152013954426323974409509, 7582548259592),
  (79139143081043420526589845038, 7579798468655), (79139134154607885398597310573, 7577051667163),
  (79139125234638439597701319569, 7574307849703), (79139116321125722153688764961, 7571567010876),
  (79139107414060392409486172471, 7568829145297), (79139098513433129962429974373, 7566094247595),
  (79139089619234634605748880558, 7563362312410), (79139080731455626270257428390, 7560633334399),
  (79139071850086844966259797498, 7557907308229), (79139062975119050725662980243, 7555184228585),
  (79139054106543023544298403189, 7552464090160), (79139045244349563324451099473, 7549746887666),
  (79139036388529489817595536484, 7547032615822), (79139027539073642567337207781, 7544321269367),
  (79139018695972880852559102649, 7541612843047), (79139009859218083630772171157, 7538907331627),
  (79139001028800149481668906992, 7536204729879), (79138992204709996550879174771, 7533505032594),
  (79138983386938562493927412879, 7530808234572), (79138974575476804420390347272, 7528114330628),
  (79138965770315698838254355970, 7525423315589), (79138956971446241598471628299, 7522735184296),
  (79138948178859447839714267212, 7520049931601), (79138939392546351933325487258, 7517367552372),
  (79138930612498007428467065014, 7514688041485), (79138921838705486997462203002, 7512011393835),
  (79138913071159882381332972274, 7509337604323), (79138904309852304335531503036, 7506666667869),
  (79138895554773882575864096780, 7503998579401), (79138886805915765724607437541, 7501333333861)]
def tf22 : List (ℕ × ℕ) := [
  (79138878063269121256816083954, 7498670926206), (79138869326825135446820427869, 7496011351401),
  (79138860596575013314914309302, 7493354604427), (79138851872509978574231481548, 7490700680276),
  (79138843154621273577810124254, 7488049573953), (79138834442900159265844606214, 7485401280476),
  (79138825737337915113123703643, 7482755794873), (79138817037925839076654483562, 7480113112186),
  (79138808344655247543471065854, 7477473227469), (79138799657517475278627481460, 7474836135788),
  (79138790976503875373373847989, 7472201832222), (79138782301605819193515087914, 7469570311862),
  (79138773632814696327951418299, 7466941569809), (79138764970121914537399844841, 7464315601179),
  (79138756313518899703295896736, 7461692401097), (79138747662997095776874842687, 7459071964703),
  (79138739018547964728431632061, 7456454287148), (79138730380162986496758808936, 7453839363593),
  (79138721747833658938761650473, 7451227189213), (79138713121551497779249784704, 7448617759195),
  (79138704501308036560904546484, 7446011068736), (79138695887094826594421333998, 7443407113045),
  (79138687278903436908826231795, 7440805887345), (79138678676725454201966169938, 7438207386869),
  (79138670080552482791171892416, 7435611606861), (79138661490376144564093011510, 7433018542577),
  (79138652906188078929704428340, 7430428189286), (79138644327979942769483403330, 7427840542268),
  (79138635755743410388756563822, 7425255596812), (79138627189470173468216139517, 7422673348222),
  (79138618629151941015604719926, 7420093791811), (79138610074780439317567831369, 7417516922904),
  (79138601526347411891673634554, 7414942736839), (79138592983844619438599047105, 7412371228964),
  (79138584447263839794481598802, 7409802394636), (79138575916596867883436330667, 7407236229228),
  (79138567391835515670237052346, 7404672728120), (79138558872971612113161275565, 7402111886706),
  (79138550359997003116998144746, 7399553700389), (79138541852903551486218689150, 7396998164585),
  (79138533351683136878307724161, 7394445274719), (79138524856327655757256732606, 7391895026230),
  (79138516366829021347217060202, 7389347414565), (79138507883179163586312762456, 7386802435184),
  (79138499405370029080612443518, 7384260083556), (79138490933393581058259430684, 7381720355163),
  (79138482467241799323759631388, 7379183245497), (79138474006906680212426422671, 7376648750061),
  (79138465552380236544981926231, 7374116864368), (79138457103654497582314025287, 7371587583942),
  (79138448660721508980388482539, 7369060904319), (79138440223573332745315521630, 7366536821044),
  (79138431792202047188570237527, 7364015329674), (79138423366599746882366204304, 7361496425776),
  (79138414946758542615181651821, 7358980104928), (79138406532670561347437585809, 7356466362719),
  (79138398124327946167327228849, 7353955194745), (79138389721722856246796162708, 7351446596619),
  (79138381324847466797672555469, 7348940563958), (79138372933693969027946859811, 7346437092394),
  (79138364548254570098200371726, 7343936177566), (79138356168521493078182041887, 7341437815127),
  (79138347794486976903532934740, 7338942000737), (79138339426143276332657733312, 7336448730069)]
def tf23 : List (ℕ × ℕ) := [
  (79138331063482661903742690543, 7333957998804), (79138322706497419891919430846, 7331469802634),
  (79138314355179852266574008386, 7328984137263), (79138306009522276648800631409, 7326500998402),
  (79138297669517026268999464751, 7324020381775), (79138289335156449924617925430, 7321542283114),
  (79138281006432911938034889011, 7319066698163), (79138272683338792114587227168, 7316593622675),
  (79138264365866485700738099636, 7314123052413), (79138256054008403342386426433, 7311654983150),
  (79138247747756971043316968987, 7309189410669), (79138239447104630123790451464, 7306726330764),
  (79138231152043837179273156284, 7304265739238), (79138222862567064039305430496, 7301807631903),
  (79138214578666797726508542308, 7299352004582), (79138206300335540415729329731, 7296898853108),
  (79138198027565809393322085904, 7294448173323), (79138189760350137016567128288, 7291999961080),
  (79138181498681070673225501501, 7289554212240), (79138173242551172741229266171, 7287110922675),
  (79138164991953020548506828715, 7284670088267), (79138156746879206332942769554, 7282231704905),
  (79138148507322337202471629770, 7279795768491), (79138140273275035095305118770, 7277362274936),
  (79138132044729936740292208025, 7274931220158), (79138123821679693617411578439, 7272502600087),
  (79138115604116971918395891424, 7270076410661), (79138107392034452507487356193, 7267652647830),
  (79138099185424830882324068272, 7265231307550), (79138090984280817134956596655, 7262812385789),
  (79138082788595135912994299496, 7260395878524), (79138074598360526380880850608, 7257981781739),
  (79138066413569742181298461486, 7255570091431), (79138058234215551396700285954, 7253160803604),
  (79138050060290736510970496900, 7250753914272), (79138041891788094371211526978, 7248349419457),
  (79138033728700436149657967460, 7245947315192), (79138025571020587305716621820, 7243547597519),
  (79138017418741387548132212907, 7241150262488), (79138009271855690797278244956, 7238755306159),
  (79138001130356365147572523917, 7236362724601), (79137992994236292830016841940, 7233972513892),
  (79137984863488370174860334108, 7231584670119), (79137976738105507574386017784, 7229199189378),
  (79137968618080629445820027209, 7226816067774), (79137960503406674194363058227, 7224435301421),
  (79137952394076594176343540249, 7222056886442), (79137944290083355662492054800, 7219680818970),
  (79137936191419938801336522198, 7217307095145), (79137928098079337582717680126, 7214935711117),
  (79137920010054559801424380026, 7212566663044), (79137911927338627020948229446, 7210199947094),
  (79137903849924574537357110634, 7207835559443), (79137895777805451343287107809, 7205473496277),
  (79137887710974320092052377698, 7203113753788), (79137879649424257061872500076, 7200756328179),
  (79137871593148352120216847127, 7198401215662), (79137863542139708688265512598, 7196048412457),
  (79137855496391443705486343784, 7193697914791), (79137847455896687594327621495, 7191349718902),
  (79137839420648584225025935218, 7189003821035), (79137831390640290880528802758, 7186660217445),
  (79137823365864978221531585705, 7184318904395), (79137815346315830251628254107, 7181979878155)]
def tf24 : List (ℕ × ℕ) := [
  (79137807331986044282575555771, 7179643135006), (79137799322868830899670147642, 7177308671236),
  (79137791318957413927238248718, 7174976483142), (79137783320245030394237375953, 7172646567028),
  (79137775326724930499969726618, 7170318919208), (79137767338390377579906772543, 7167993536005),
  (79137759355234648071624633666, 7165670413748), (79137751377251031480849800231, 7163349548776),
  (79137743404432830347614774999, 7161030937435), (79137735436773360212523208692, 7158714576081)]

def tfv0 : TabF 1024 2000000 (1) tf0 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf0 (1) (by decide +kernel)
def tfv1 : TabF 1024 2000000 (1 + tf0.length) tf1 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf1 (1 + tf0.length) (by decide +kernel)
def tfv2 : TabF 1024 2000000 (1 + tf0.length + tf1.length) tf2 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf2 (1 + tf0.length + tf1.length) (by decide +kernel)
def tfv3 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length) tf3 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf3 (1 + tf0.length + tf1.length + tf2.length) (by decide +kernel)
def tfv4 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length) tf4 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf4 (1 + tf0.length + tf1.length + tf2.length + tf3.length) (by decide +kernel)
def tfv5 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length) tf5 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf5 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length) (by decide +kernel)
def tfv6 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length) tf6 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf6 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length) (by decide +kernel)
def tfv7 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length) tf7 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf7 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length) (by decide +kernel)
def tfv8 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length) tf8 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf8 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length) (by decide +kernel)
def tfv9 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length) tf9 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf9 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length) (by decide +kernel)
def tfv10 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length) tf10 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf10 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length) (by decide +kernel)
def tfv11 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length) tf11 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf11 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length) (by decide +kernel)
def tfv12 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length) tf12 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf12 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length) (by decide +kernel)
def tfv13 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length) tf13 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf13 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length) (by decide +kernel)
def tfv14 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length) tf14 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf14 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length) (by decide +kernel)
def tfv15 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length) tf15 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf15 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length) (by decide +kernel)
def tfv16 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length) tf16 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf16 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length) (by decide +kernel)
def tfv17 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length) tf17 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf17 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length) (by decide +kernel)
def tfv18 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length + tf17.length) tf18 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf18 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length + tf17.length) (by decide +kernel)
def tfv19 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length + tf17.length + tf18.length) tf19 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf19 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length + tf17.length + tf18.length) (by decide +kernel)
def tfv20 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length + tf17.length + tf18.length + tf19.length) tf20 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf20 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length + tf17.length + tf18.length + tf19.length) (by decide +kernel)
def tfv21 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length + tf17.length + tf18.length + tf19.length + tf20.length) tf21 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf21 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length + tf17.length + tf18.length + tf19.length + tf20.length) (by decide +kernel)
def tfv22 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length + tf17.length + tf18.length + tf19.length + tf20.length + tf21.length) tf22 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf22 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length + tf17.length + tf18.length + tf19.length + tf20.length + tf21.length) (by decide +kernel)
def tfv23 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length + tf17.length + tf18.length + tf19.length + tf20.length + tf21.length + tf22.length) tf23 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf23 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length + tf17.length + tf18.length + tf19.length + tf20.length + tf21.length + tf22.length) (by decide +kernel)
def tfv24 : TabF 1024 2000000 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length + tf17.length + tf18.length + tf19.length + tf20.length + tf21.length + tf22.length + tf23.length) tf24 :=
  tabFOK_sound (by decide) piM0_valid l2M0_valid 33 tf24 (1 + tf0.length + tf1.length + tf2.length + tf3.length + tf4.length + tf5.length + tf6.length + tf7.length + tf8.length + tf9.length + tf10.length + tf11.length + tf12.length + tf13.length + tf14.length + tf15.length + tf16.length + tf17.length + tf18.length + tf19.length + tf20.length + tf21.length + tf22.length + tf23.length) (by decide +kernel)

def tabF0 : List (ℕ × ℕ) := tf0 ++ (tf1 ++ (tf2 ++ (tf3 ++ (tf4 ++ (tf5 ++ (tf6 ++ (tf7 ++ (tf8 ++ (tf9 ++ (tf10 ++ (tf11 ++ (tf12 ++ (tf13 ++ (tf14 ++ (tf15 ++ (tf16 ++ (tf17 ++ (tf18 ++ (tf19 ++ (tf20 ++ (tf21 ++ (tf22 ++ (tf23 ++ (tf24))))))))))))))))))))))))

theorem tabF0_valid : TabF 1024 2000000 1 tabF0 := TabF.append _ _ _ tfv0 (TabF.append _ _ _ tfv1 (TabF.append _ _ _ tfv2 (TabF.append _ _ _ tfv3 (TabF.append _ _ _ tfv4 (TabF.append _ _ _ tfv5 (TabF.append _ _ _ tfv6 (TabF.append _ _ _ tfv7 (TabF.append _ _ _ tfv8 (TabF.append _ _ _ tfv9 (TabF.append _ _ _ tfv10 (TabF.append _ _ _ tfv11 (TabF.append _ _ _ tfv12 (TabF.append _ _ _ tfv13 (TabF.append _ _ _ tfv14 (TabF.append _ _ _ tfv15 (TabF.append _ _ _ tfv16 (TabF.append _ _ _ tfv17 (TabF.append _ _ _ tfv18 (TabF.append _ _ _ tfv19 (TabF.append _ _ _ tfv20 (TabF.append _ _ _ tfv21 (TabF.append _ _ _ tfv22 (TabF.append _ _ _ tfv23 (tfv24))))))))))))))))))))))))

theorem tabF0_len : tabF0.length = 1546 := by decide +kernel

def c0 : List ℤ := [
  15360000000, 15360000176, 15360000628, 15360001196, 15360001552, 15360002024, 15360002528,
  15360003132]
def c1 : List ℤ := [
  15360003288, 15360003708, 15360004284, 15360004768, 15360004988, 15360005384, 15360005860,
  15360006260]
def c2 : List ℤ := [
  15360006672, 15360007036, 15360007480, 15360007748, 15360008748, 15360009100, 15360009440,
  15360009984]
def c3 : List ℤ := [
  15360010584, 15360010896, 15360011184, 15360011360, 15360012016, 15360012696, 15360012892,
  15360013448]
def c4 : List ℤ := [
  15360013872, 15360014104, 15360014832, 15360014972, 15360015464, 15360015964, 15360016444,
  15360016920]
def c5 : List ℤ := [
  15360017360, 15360017440, 15360018004, 15360018364, 15360019096, 15360019652, 15360020084,
  15360020540]
def c6 : List ℤ := [
  15360021028, 15360021308, 15360022040, 15360022164, 15360022568, 15360022784, 15360023464,
  15360023724]
def c7 : List ℤ := [
  15360024300, 15360024720, 15360025076, 15360025296, 15360026208, 15360026676, 15360026836,
  15360027176]
def c8 : List ℤ := [
  15360027796, 15360028284, 15360028788, 15360029480, 15360029672, 15360030092, 15360030324,
  15360030680]
def c9 : List ℤ := [
  15360031364, 15360031848, 15360032204, 15360032956, 15360033292, 15360033444, 15360033908,
  15360034212]
def c10 : List ℤ := [
  15360034708, 15360035140, 15360035536, 15360035856, 15360036360, 15360037356, 15360037500,
  15360037936]
def c11 : List ℤ := [
  15360038500, 15360038808, 15360039312, 15360039932, 15360040248, 15360040472, 15360040904]

def pts : List ℤ := c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11)))))))))))

def g0 : Good 1024 (32672085) c0 :=
  checkListF_sound pi0_valid l20_valid 8 20 tabF0_len (den := 1024) (by decide) tabF0_valid c0
    (32672085)
    (by decide +kernel)
def g1 : Good 1024 (32672085 + c0.length) c1 :=
  checkListF_sound pi0_valid l20_valid 8 20 tabF0_len (den := 1024) (by decide) tabF0_valid c1
    (32672085 + c0.length)
    (by decide +kernel)
def g2 : Good 1024 (32672085 + c0.length + c1.length) c2 :=
  checkListF_sound pi0_valid l20_valid 8 20 tabF0_len (den := 1024) (by decide) tabF0_valid c2
    (32672085 + c0.length + c1.length)
    (by decide +kernel)
def g3 : Good 1024 (32672085 + c0.length + c1.length + c2.length) c3 :=
  checkListF_sound pi0_valid l20_valid 8 20 tabF0_len (den := 1024) (by decide) tabF0_valid c3
    (32672085 + c0.length + c1.length + c2.length)
    (by decide +kernel)
def g4 : Good 1024 (32672085 + c0.length + c1.length + c2.length + c3.length) c4 :=
  checkListF_sound pi0_valid l20_valid 8 20 tabF0_len (den := 1024) (by decide) tabF0_valid c4
    (32672085 + c0.length + c1.length + c2.length + c3.length)
    (by decide +kernel)
def g5 : Good 1024 (32672085 + c0.length + c1.length + c2.length + c3.length + c4.length) c5 :=
  checkListF_sound pi0_valid l20_valid 8 20 tabF0_len (den := 1024) (by decide) tabF0_valid c5
    (32672085 + c0.length + c1.length + c2.length + c3.length + c4.length)
    (by decide +kernel)
def g6 : Good 1024 (32672085 + c0.length + c1.length + c2.length + c3.length + c4.length + c5.length) c6 :=
  checkListF_sound pi0_valid l20_valid 8 20 tabF0_len (den := 1024) (by decide) tabF0_valid c6
    (32672085 + c0.length + c1.length + c2.length + c3.length + c4.length + c5.length)
    (by decide +kernel)
def g7 : Good 1024 (32672085 + c0.length + c1.length + c2.length + c3.length + c4.length + c5.length + c6.length) c7 :=
  checkListF_sound pi0_valid l20_valid 8 20 tabF0_len (den := 1024) (by decide) tabF0_valid c7
    (32672085 + c0.length + c1.length + c2.length + c3.length + c4.length + c5.length + c6.length)
    (by decide +kernel)
def g8 : Good 1024 (32672085 + c0.length + c1.length + c2.length + c3.length + c4.length + c5.length + c6.length + c7.length) c8 :=
  checkListF_sound pi0_valid l20_valid 8 20 tabF0_len (den := 1024) (by decide) tabF0_valid c8
    (32672085 + c0.length + c1.length + c2.length + c3.length + c4.length + c5.length + c6.length + c7.length)
    (by decide +kernel)
def g9 : Good 1024 (32672085 + c0.length + c1.length + c2.length + c3.length + c4.length + c5.length + c6.length + c7.length + c8.length) c9 :=
  checkListF_sound pi0_valid l20_valid 8 20 tabF0_len (den := 1024) (by decide) tabF0_valid c9
    (32672085 + c0.length + c1.length + c2.length + c3.length + c4.length + c5.length + c6.length + c7.length + c8.length)
    (by decide +kernel)
def g10 : Good 1024 (32672085 + c0.length + c1.length + c2.length + c3.length + c4.length + c5.length + c6.length + c7.length + c8.length + c9.length) c10 :=
  checkListF_sound pi0_valid l20_valid 8 20 tabF0_len (den := 1024) (by decide) tabF0_valid c10
    (32672085 + c0.length + c1.length + c2.length + c3.length + c4.length + c5.length + c6.length + c7.length + c8.length + c9.length)
    (by decide +kernel)
def g11 : Good 1024 (32672085 + c0.length + c1.length + c2.length + c3.length + c4.length + c5.length + c6.length + c7.length + c8.length + c9.length + c10.length) c11 :=
  checkListF_sound pi0_valid l20_valid 8 20 tabF0_len (den := 1024) (by decide) tabF0_valid c11
    (32672085 + c0.length + c1.length + c2.length + c3.length + c4.length + c5.length + c6.length + c7.length + c8.length + c9.length + c10.length)
    (by decide +kernel)

theorem pts_good : Good 1024 32672085 pts := g0.append (g1.append (g2.append (g3.append (g4.append (g5.append (g6.append (g7.append (g8.append (g9.append (g10.append (g11)))))))))))

theorem pts_len : pts.length = 95 := by decide +kernel
theorem pts_incr : incr pts = true := by decide +kernel
theorem pts_first : pts.getD 0 0 = 15360000000 := by decide +kernel
theorem pts_last : pts.getD 94 0 = 15360040904 := by decide +kernel

/-- The sample points: the table up to index 94, continued by `i + 14999945`. -/
def tau (i : ℕ) : ℚ := if i < 95 then ((pts.getD i 0 : ℤ) : ℚ) / 1024 else (i : ℚ) + 14999945

theorem tau_strictMono : StrictMono tau := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold tau
  by_cases h1 : n + 1 < 95
  · rw [if_pos (by omega), if_pos h1]
    have h := incr_sound pts pts_incr n (by rw [pts_len]; exact h1)
    have h' : ((pts.getD n 0 : ℤ) : ℚ) < ((pts.getD (n + 1) 0 : ℤ) : ℚ) := by exact_mod_cast h
    exact div_lt_div_of_pos_right h' (by norm_num)
  · by_cases h2 : n < 95
    · have hn : n = 94 := by omega
      subst hn
      rw [if_pos (by norm_num), if_neg (by norm_num), pts_last]
      norm_num
    · rw [if_neg h2, if_neg (by omega)]
      push_cast
      linarith

theorem tau_incr : ∀ i : ℕ, i < 94 → tau i < tau (i + 1) := fun i _ => tau_strictMono (Nat.lt_succ_self i)

theorem tau_first : tau 0 = 15000000 := by
  unfold tau
  rw [if_pos (by norm_num), pts_first]
  norm_num

theorem tau_last : tau 94 = 15360040904/1024 := by
  unfold tau
  rw [if_pos (by norm_num), pts_last]
  norm_num

/-- The sign condition at every sample point, with running index `0 + i`. -/
theorem tau_good : ∀ i : ℕ, i ≤ 94 → RSPoint ((tau i : ℚ) : ℝ) ((-1) ^ (32672085 + i)) := by
  intro i hi
  have h := pts_good i (by rw [pts_len]; omega)
  have e : ((tau i : ℚ) : ℝ) = ((pts.getD i 0 : ℤ) : ℝ) / ((1024 : ℤ) : ℝ) := by
    unfold tau
    rw [if_pos (by omega)]
    push_cast
    rfl
  rw [← e] at h
  exact h

/-- Turing's sum over the 94 sample points after the first, in integers over 1024. -/
theorem tail_sum_int :
    (1852 * 1024 : ℤ) ≤ ∑ i ∈ Finset.Icc 1 94, (15360040960 - pts.getD i 0) := by decide +kernel

theorem tail_sum : (1852 : ℚ) ≤ ∑ i ∈ Finset.Icc 1 94, (15000040 - tau i) := by
  have h : ∑ i ∈ Finset.Icc 1 94, (15000040 - tau i)
      = ((∑ i ∈ Finset.Icc 1 94, (15360040960 - pts.getD i 0) : ℤ) : ℚ) / 1024 := by
    rw [Int.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    unfold tau
    rw [if_pos (by omega)]
    push_cast
    ring
  rw [h, le_div_iff₀ (by norm_num)]
  exact_mod_cast tail_sum_int

end Fx

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H3_R1.H4 := by
  refine ⟨94, Fx.tau, Fx.tau_incr, Fx.tau_first, ?_, fun i hi => (Fx.tau_good i hi).2, Fx.tail_sum⟩
  rw [Fx.tau_last]
  norm_num
