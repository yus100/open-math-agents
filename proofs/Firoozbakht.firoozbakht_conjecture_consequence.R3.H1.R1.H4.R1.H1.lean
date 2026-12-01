import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H4_R1
import Mathlib

/-!
The second-order Riemann-Siegel approximant at the 54 exception heights: at each listed
height `t ≥ 1000` the main sum with two correction terms beats `20 t^(-5/4)` with the listed sign.
Nothing here mentions zeta. The parts, in order:

1. Real balls `|x * S - c| ≤ r` on integers at a scale `S`, with sound `+ - * /`, square root,
   inverse, `π`, cosine and logarithm (namespace `Fx`).
2. The main sum over a table of `log n` and `1/√n`.
3. A ball for the third derivative of `Ψ q = cos (2π(q² - q - 1/16)) / cos (2πq)`, through its
   closed form (lemma `Psi3.iteratedDeriv_three_Psi_poly` of the reduction two levels up).
4. `Fx.rs2Check` and `Fx.rs2Check_sound`: the kernel check at one rational height and what it proves.
5. The data at scale 2^80 (`π`, `log 2`, the table for `n ≤ 1347`), checked against the
   functions that compute them, and one kernel check for each height.
-/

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

theorem rpow_neg_quarter {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 / 4 : ℝ)) = (√(√x))⁻¹ := by
  rw [Real.rpow_neg hx, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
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

end Fx

namespace Fx

/-! ### Tables in chunks -/

theorem TabValid.append {S : ℤ} : ∀ (l1 l2 : List (Ball × Ball)) (n k : ℕ),
    TabValid S n l1 → l1.length = k → TabValid S (n + k) l2 → TabValid S n (l1 ++ l2)
  | [], l2, n, k, _, hk, h2 => by
    simp only [List.length_nil] at hk
    subst hk
    simpa using h2
  | e :: l1, l2, n, k, h1, hk, h2 => by
    rw [List.length_cons] at hk
    refine ⟨h1.1, h1.2.1, TabValid.append l1 l2 (n + 1) l1.length h1.2.2 rfl ?_⟩
    rw [show n + 1 + l1.length = n + k by omega]
    exact h2

/-! ### The Riemann-Siegel approximant with two correction terms at a rational point -/

theorem rpow_neg_five_quarters {t : ℝ} (ht : 0 < t) :
    t ^ (-(5 / 4 : ℝ)) = (t * √(√t))⁻¹ := by
  rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
  congr 1
  nth_rewrite 2 [← Real.rpow_one t]
  rw [← Real.rpow_add ht]
  norm_num

/-- The sine of a ball, as the cosine of the ball moved by a quarter period. -/
def sinB (S : ℤ) (tp pi : Ball) (m : ℕ) (a : Ball) : Ball := cosB S tp m (sub a (divNat pi 2))

theorem sinB_valid {S : ℤ} (hS : 0 < S) {tp pi : Ball} (htp : Valid S tp (2 * Real.pi))
    (hpi : Valid S pi Real.pi) (m : ℕ) {a : Ball} {x : ℝ} (ha : Valid S a x) :
    Valid S (sinB S tp pi m a) (Real.sin x) := by
  have h := cosB_valid hS htp m (sub_valid ha (divNat_valid 2 (by norm_num) hpi))
  rw [show x - Real.pi / ((2 : ℤ) : ℝ) = x - Real.pi / 2 by norm_num, Real.cos_sub_pi_div_two] at h
  exact h

/-- The closed form of the third derivative of
`Ψ q = cos (2π(q² - q - 1/16)) / cos (2πq)` at `p`, from balls for `π`, `p`,
`u = cos (2π(p² - p - 1/16))`, `v = sin (2π(p² - p - 1/16))`, `c = cos (2πp)`, `s = sin (2πp)`
and `ic = 1/c`. -/
def psi3B (S : ℤ) (pi p u v c s ic : Ball) : Ball :=
  smul 8 (mul S (mul S (mul S pi pi)
    (add
      (mul S u (sub
        (mul S (mul S pi s)
          (add (mul S (mul S c c)
              (sub (ofInt S 5) (smul 3 (mul S (sub (smul 2 p) (ofInt S 1)) (sub (smul 2 p) (ofInt S 1))))))
            (smul 6 (mul S s s))))
        (smul 3 (mul S (mul S (mul S c c) c) (sub (smul 2 p) (ofInt S 1))))))
      (mul S (mul S v c) (sub
        (mul S (mul S pi (sub (smul 2 p) (ofInt S 1)))
          (sub (mul S (mul S c c)
              (sub (mul S (sub (smul 2 p) (ofInt S 1)) (sub (smul 2 p) (ofInt S 1))) (ofInt S 3)))
            (smul 6 (mul S s s))))
        (smul 3 (mul S c s))))))
    (mul S (mul S ic ic) (mul S ic ic)))

theorem psi3B_valid {S : ℤ} (hS : 0 < S) {pi p u v c s ic : Ball} {pp uu vv cc ss : ℝ}
    (hpi : Valid S pi Real.pi) (hp : Valid S p pp) (hu : Valid S u uu) (hv : Valid S v vv)
    (hc : Valid S c cc) (hs : Valid S s ss) (hic : Valid S ic cc⁻¹) (hc0 : cc ≠ 0) :
    Valid S (psi3B S pi p u v c s ic)
      (8*Real.pi^2*(uu*(Real.pi*ss*(cc^2*(5 - 3*(2*pp - 1)^2) + 6*ss^2) - 3*cc^3*(2*pp - 1))
          + vv*cc*(Real.pi*(2*pp - 1)*(cc^2*((2*pp - 1)^2 - 3) - 6*ss^2) - 3*cc*ss)) / cc ^ 4) := by
  have hd := sub_valid (smul_valid 2 hp) (ofInt_valid S 1)
  have hdd := mul_valid hS hd hd
  have hcc := mul_valid hS hc hc
  have hss := mul_valid hS hs hs
  have hA := sub_valid
    (mul_valid hS (mul_valid hS hpi hs)
      (add_valid (mul_valid hS hcc (sub_valid (ofInt_valid S 5) (smul_valid 3 hdd)))
        (smul_valid 6 hss)))
    (smul_valid 3 (mul_valid hS (mul_valid hS hcc hc) hd))
  have hB := sub_valid
    (mul_valid hS (mul_valid hS hpi hd)
      (sub_valid (mul_valid hS hcc (sub_valid hdd (ofInt_valid S 3))) (smul_valid 6 hss)))
    (smul_valid 3 (mul_valid hS hc hs))
  have hnum := add_valid (mul_valid hS hu hA) (mul_valid hS (mul_valid hS hv hc) hB)
  have hic2 := mul_valid hS hic hic
  have h := smul_valid 8 (mul_valid hS (mul_valid hS (mul_valid hS hpi hpi) hnum)
    (mul_valid hS hic2 hic2))
  unfold psi3B
  convert h using 1
  push_cast
  field_simp

/-- The balls computed at one point. -/
structure RS2Data where
  a : Ball
  N : ℕ
  x : Ball
  cv : Ball
  rt : Ball
  rr : Ball
  pa : Ball
  bound : Ball
  v : Ball

def rs2Data (S : ℤ) (pi l2 : Ball) (m ml : ℕ) (tab : List (Ball × Ball)) (num den : ℤ) :
    RS2Data :=
  let t := ofRat S num den
  let tp := smul 2 pi
  let x := mul S t (invB S tp)
  let a := sqrtB S x
  let N := (a.c / S).toNat
  let p := sub a (ofInt S N)
  let vv := mul S tp p
  let cv := cosB S tp m vv
  let sv := sinB S tp pi m vv
  let uu := mul S tp (sub (sub (mul S p p) p) (ofRat S 1 16))
  let cu := cosB S tp m uu
  let su := sinB S tp pi m uu
  let icv := invB S cv
  let rt := sqrtB S a
  let rr := mul S t (sqrtB S (sqrtB S t))
  let pa := mul S (mul S pi pi) a
  let th := add (sub (sub (mul S (divNat t 2) (logPos S l2 ml x)) (divNat t 2)) (divNat pi 8))
    (ofRat S den (48 * num))
  let corr := mul S (invB S rt)
    (sub (mul S cu icv) (divNat (mul S (psi3B S pi p cu su cv sv icv) (invB S pa)) 96))
  { a := a, N := N, x := x, cv := cv, rt := rt, rr := rr, pa := pa,
    bound := smul 20 (invB S rr),
    v := add (smul 2 (rsSum S tp m th t (tab.take N)))
      (smul (if N % 2 = 0 then -1 else 1) corr) }

/-- The kernel check at one point; `sg = true` asks for a positive value. -/
def rs2Check (S : ℤ) (pi l2 : Ball) (m ml : ℕ) (tab : List (Ball × Ball)) (num den : ℤ)
    (sg : Bool) : Bool :=
  decide (0 < pi.c - pi.r) &&
  decide (1000 * den ≤ num) &&
  decide ((rs2Data S pi l2 m ml tab num den).N ≤ tab.length) &&
  decide (((rs2Data S pi l2 m ml tab num den).N : ℤ) * S ≤
    (rs2Data S pi l2 m ml tab num den).a.c - (rs2Data S pi l2 m ml tab num den).a.r) &&
  decide ((rs2Data S pi l2 m ml tab num den).a.c + (rs2Data S pi l2 m ml tab num den).a.r <
    (((rs2Data S pi l2 m ml tab num den).N : ℤ) + 1) * S) &&
  logPosOK S (rs2Data S pi l2 m ml tab num den).x &&
  (decide (0 < (rs2Data S pi l2 m ml tab num den).cv.c - (rs2Data S pi l2 m ml tab num den).cv.r) ||
    decide ((rs2Data S pi l2 m ml tab num den).cv.c + (rs2Data S pi l2 m ml tab num den).cv.r < 0)) &&
  decide (0 < (rs2Data S pi l2 m ml tab num den).rt.c - (rs2Data S pi l2 m ml tab num den).rt.r) &&
  decide (0 < (rs2Data S pi l2 m ml tab num den).rr.c - (rs2Data S pi l2 m ml tab num den).rr.r) &&
  decide (0 < (rs2Data S pi l2 m ml tab num den).pa.c - (rs2Data S pi l2 m ml tab num den).pa.r) &&
  (if sg then decide ((rs2Data S pi l2 m ml tab num den).bound.c + (rs2Data S pi l2 m ml tab num den).bound.r <
      (rs2Data S pi l2 m ml tab num den).v.c - (rs2Data S pi l2 m ml tab num den).v.r)
    else decide ((rs2Data S pi l2 m ml tab num den).bound.c + (rs2Data S pi l2 m ml tab num den).bound.r <
      -(rs2Data S pi l2 m ml tab num den).v.c - (rs2Data S pi l2 m ml tab num den).v.r))

/-- The condition proved at one point `t` with sign `σ`: `t ≥ 1000` and the approximant with two
correction terms beats `20 t^(-5/4)`. -/
def RS2Point (t σ : ℝ) : Prop :=
  1000 ≤ t ∧ 20 * t ^ (-(5 / 4 : ℝ)) < σ *
    (2 * ∑ n ∈ Finset.Icc 1 ⌊√(t / (2 * Real.pi))⌋₊,
        Real.cos (t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + 1 / (48 * t)
          - t * Real.log n) / √n
     + (-1) ^ (⌊√(t / (2 * Real.pi))⌋₊ + 1) * (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) *
        (Real.cos (2 * Real.pi * ((√(t / (2 * Real.pi)) - ⌊√(t / (2 * Real.pi))⌋₊) ^ 2
            - (√(t / (2 * Real.pi)) - ⌊√(t / (2 * Real.pi))⌋₊) - 1 / 16))
          / Real.cos (2 * Real.pi * (√(t / (2 * Real.pi)) - ⌊√(t / (2 * Real.pi))⌋₊))
         - iteratedDeriv 3 (fun q : ℝ => Real.cos (2 * Real.pi * (q ^ 2 - q - 1 / 16))
              / Real.cos (2 * Real.pi * q))
             (√(t / (2 * Real.pi)) - ⌊√(t / (2 * Real.pi))⌋₊)
           / (96 * Real.pi ^ 2 * √(t / (2 * Real.pi)))))

theorem rs2Check_sound {S : ℤ} (hS : 0 < S) {pi l2 : Ball} (hpi : Valid S pi Real.pi)
    (hl2 : Valid S l2 (Real.log 2)) (m ml : ℕ) {tab : List (Ball × Ball)}
    (htab : TabValid S 1 tab) {num den : ℤ} (hden : 0 < den) (sg : Bool)
    (h : rs2Check S pi l2 m ml tab num den sg = true) :
    RS2Point ((num : ℝ) / den) (if sg then 1 else -1) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  set d := rs2Data S pi l2 m ml tab num den with hd
  simp only [rs2Check, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  rw [← hd] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpipos, h1000⟩, hN⟩, hfl1⟩, hfl2⟩, hlog⟩, hdn⟩, hrt⟩, hrr⟩, hpa⟩, hfin⟩ := h
  have hnum : 0 < num := by nlinarith
  have hnum' : (0 : ℝ) < num := by exact_mod_cast hnum
  set t : ℝ := (num : ℝ) / den with ht
  have ht0 : 0 < t := div_pos hnum' hden'
  have ht1000 : 1000 ≤ t := by
    rw [ht, le_div_iff₀ hden']
    exact_mod_cast h1000
  have hπ := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  set x : ℝ := t / (2 * Real.pi) with hx
  have hx0 : 0 < x := by positivity
  set a : ℝ := √x with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg x
  set N : ℕ := d.N with hNdef
  -- the balls
  have htp : Valid S (smul 2 pi) (2 * Real.pi) := by
    simpa using smul_valid 2 hpi
  have htB : Valid S (ofRat S num den) t := ofRat_valid num den hden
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
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hx0
  set p : ℝ := a - N with hp
  have hpB : Valid S (sub d.a (ofInt S N)) p := by
    have := sub_valid haB (ofInt_valid S (N : ℤ))
    rw [Int.cast_natCast] at this
    exact this
  have hvvB := mul_valid hS htp hpB
  have hcvB : Valid S d.cv (Real.cos (2 * Real.pi * p)) := cosB_valid hS htp m hvvB
  have hsvB := sinB_valid hS htp hpi m hvvB
  have hcv0 : Real.cos (2 * Real.pi * p) ≠ 0 := ne_zero_of_valid hS hcvB hdn
  have huuB : Valid S (mul S (smul 2 pi) (sub (sub (mul S (sub d.a (ofInt S N)) (sub d.a (ofInt S N)))
      (sub d.a (ofInt S N))) (ofRat S 1 16))) (2 * Real.pi * (p ^ 2 - p - 1 / 16)) := by
    have h1 : Valid S (ofRat S 1 16) (((1 : ℤ) : ℝ) / ((16 : ℤ) : ℝ)) := ofRat_valid 1 16 (by norm_num)
    have h2 := mul_valid hS htp (sub_valid (sub_valid (mul_valid hS hpB hpB) hpB) h1)
    have e : p * p - p - ((1 : ℤ) : ℝ) / ((16 : ℤ) : ℝ) = p ^ 2 - p - 1 / 16 := by
      push_cast; ring
    rwa [e] at h2
  have hcuB := cosB_valid hS htp m huuB
  have hsuB := sinB_valid hS htp hpi m huuB
  have hicvB := invB_valid hS hcvB hdn
  have hrtB : Valid S d.rt (√a) := sqrtB_valid hS haB
  have hrtinv : Valid S (invB S d.rt) (x ^ (-(1 / 4 : ℝ))) := by
    rw [rpow_neg_quarter hx0.le]
    exact invB_valid hS hrtB (Or.inl hrt)
  have hrrB : Valid S d.rr (t * √(√t)) :=
    mul_valid hS htB (sqrtB_valid hS (sqrtB_valid hS htB))
  have hbound : Valid S d.bound (20 * t ^ (-(5 / 4 : ℝ))) := by
    rw [rpow_neg_five_quarters ht0]
    have := smul_valid 20 (invB_valid hS hrrB (Or.inl hrr))
    rw [Int.cast_ofNat] at this
    exact this
  have hpaB : Valid S d.pa (Real.pi * Real.pi * a) := mul_valid hS (mul_valid hS hpi hpi) haB
  have hpainv := invB_valid hS hpaB (Or.inl hpa)
  set θ : ℝ := t / 2 * Real.log x - t / 2 - Real.pi / 8 + 1 / (48 * t) with hθ
  have hthB : Valid S (add (sub (sub (mul S (divNat (ofRat S num den) 2) (logPos S l2 ml d.x))
      (divNat (ofRat S num den) 2)) (divNat pi 8)) (ofRat S den (48 * num))) θ := by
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
  have hsumB := rsSum_valid hS htp m hthB htB (tab.take N) 1 (TabValid.take N 1 tab htab)
  rw [hlen, sum_range_eq_Icc (fun n => Real.cos (θ - t * Real.log n) / √n) N] at hsumB
  -- the second correction term
  have hpsi3 := OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1.Psi3.iteratedDeriv_three_Psi_poly p (Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16)))
    (Real.sin (2 * Real.pi * (p ^ 2 - p - 1 / 16))) (Real.cos (2 * Real.pi * p))
    (Real.sin (2 * Real.pi * p)) rfl rfl rfl rfl hcv0
  have hpsi3B := psi3B_valid hS hpi hpB hcuB hsuB hcvB hsvB hicvB hcv0
  rw [← hpsi3] at hpsi3B
  have hcorrB := mul_valid hS hrtinv (sub_valid (mul_valid hS hcuB hicvB)
    (divNat_valid 96 (by norm_num) (mul_valid hS hpsi3B hpainv)))
  have ecorr : ∀ X C I : ℝ, X * C⁻¹ - I * (Real.pi * Real.pi * a)⁻¹ / ((96 : ℤ) : ℝ)
      = X / C - I / (96 * Real.pi ^ 2 * a) := by
    intro X C I
    have ha' : a ≠ 0 := ha_pos.ne'
    push_cast
    field_simp
  rw [ecorr] at hcorrB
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
          (Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16)) / Real.cos (2 * Real.pi * p)
            - iteratedDeriv 3 (fun q : ℝ => Real.cos (2 * Real.pi * (q ^ 2 - q - 1 / 16))
                / Real.cos (2 * Real.pi * q)) p / (96 * Real.pi ^ 2 * a)))) := by
    have := add_valid (smul_valid 2 hsumB) (smul_valid (if N % 2 = 0 then -1 else 1) hcorrB)
    rw [hsgn, Int.cast_ofNat] at this
    exact this
  unfold RS2Point
  refine ⟨ht1000, ?_⟩
  rw [← hx, ← ha, hfloor, ← hp, ← hθ, mul_assoc ((-1 : ℝ) ^ (N + 1))]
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

open Real

def S0 : ℤ := 1208925819614629174706176
def pi0 : Ball := ⟨3797952473636338580784797, 12091⟩
def l20 : Ball := ⟨837963523372001241319884, 113⟩
set_option maxRecDepth 100000 in
def tabC0 : List (Ball × Ball) := [
(⟨0,111⟩,⟨1208925819614629174706176,2⟩),
(⟨837963523372001241319884,224⟩,⟨854839645001009215068542,2⟩),
(⟨1328140761516798092157936,224⟩,⟨697973647384795113131132,2⟩),
(⟨1675927046744002482639768,337⟩,⟨604462909807314587353088,2⟩),
(⟨1945691047408252574752570,337⟩,⟨540648062482591889331365,1⟩),
(⟨2166104284888799333477820,337⟩,⟨493541899155296796807347,2⟩),
(⟨2352461021843119862642254,339⟩,⟨456931010317891412331324,1⟩),
(⟨2513890570116003723959652,450⟩,⟨427419822500504607534270,1⟩),
(⟨2656281523033596184315876,450⟩,⟨402975273204876391568725,1⟩),
(⟨2783654570780253816072454,450⟩,⟨382295911216808977030050,1⟩),
(⟨2898877508017814924397378,450⟩,⟨364504849366781765579084,1⟩),
(⟨3004067808260800574797704,450⟩,⟨348986823692397556565566,2⟩),
(⟨3100833504239204766371680,450⟩,⟨335295694680990374306970,1⟩),
(⟨3190424545215121103962138,452⟩,⟨323099015930201332077926,2⟩),
(⟨3273831808925050666910516,454⟩,⟨312143304411174037301333,1⟩),
(⟨3351854093488004965279536,563⟩,⟨302231454903657293676544,2⟩),
(⟨3425144764106265386280334,563⟩,⟨293207579282795215820977,1⟩),
(⟨3494245046405597425635760,563⟩,⟨284946548333669738356180,1⟩),
(⟨3559608306194051070168810,563⟩,⟨277346604101960526012934,1⟩),
(⟨3621618094152255057392338,563⟩,⟨270324031241295944665682,1⟩),
(⟨3680601783359917954800190,563⟩,⟨263809241808122274581748,1⟩),
(⟨3736841031389816165717262,563⟩,⟨257743850762632419869598,1⟩),
(⟨3790579914889076358164562,563⟩,⟨252078458915413262441154,1⟩),
(⟨3842031331632801816117588,563⟩,⟨246770949577648398403673,1⟩),
(⟨3891382094816505149505150,563⟩,⟨241785163922925834941235,1⟩),
(⟨3938797027611206007691564,563⟩,⟨237089859411582507253187,1⟩),
(⟨3984422284550394276473820,567⟩,⟨232657882461598371043710,1⟩),
(⟨4028388068587122345282022,565⟩,⟨228465505158945706165662,1⟩),
(⟨4070810871151321129210782,567⟩,⟨224491888904308163110496,1⟩),
(⟨4111795332297051908230400,567⟩,⟨220718647251117934643123,1⟩),
(⟨4151435795728354620138848,567⟩,⟨217129486959851865331319,1⟩),
(⟨4189817616860006206599420,676⟩,⟨213709911250252303767135,1⟩),
(⟨4227018269534613016555314,676⟩,⟨210446972902835442749847,1⟩),
(⟨4263108287478266627600218,676⟩,⟨207329067606156761792141,1⟩),
(⟨4298152069251372437394830,676⟩,⟨204345760019692597640818,1⟩),
(⟨4332208569777598666955644,676⟩,⟨201487636602438195784362,1⟩),
(⟨4365331897104564988607660,676⟩,⟨198746180471944077451262,1⟩),
(⟨4397571829566052311488694,676⟩,⟨196113664499557025734274,1⟩),
(⟨4428974265756002858529618,676⟩,⟨193583059582192364233049,1⟩),
(⟨4459581617524256298712222,676⟩,⟨191147955608404488515025,1⟩),
(⟨4489433154438497677187964,676⟩,⟨188802493093483024912446,1⟩),
(⟨4518565306731919196120074,676⟩,⟨186541303822204922207266,1⟩),
(⟨4547011932599478028837904,676⟩,⟨184359459129403269077950,1⟩),
(⟨4574804554761817407037146,676⟩,⟨182252424683390882789542,1⟩),
(⟨4601972570441848759068454,676⟩,⟨180216020827530629777121,1⟩),
(⟨4628543438261077599484446,676⟩,⟨178246387690143235754923,1⟩),
(⟨4654542845034631420546384,676⟩,⟨176339954399673092049113,1⟩),
(⟨4679994855004803057437472,676⟩,⟨174493411846198778282783,1⟩),
(⟨4704922043686239725284516,676⟩,⟨172703688516375596386596,1⟩),
(⟨4729345618188506390825034,676⟩,⟨170967929000201843013708,1⟩),
(⟨4753285525623063478438274,676⟩,⟨169283474827360356307531,1⟩),
(⟨4776760550983207249011448,676⟩,⟨167647847340495187153485,1⟩),
(⟨4799788405700333329699894,676⟩,⟨166058732354396562351877,1⟩),
(⟨4822385807922395517793704,680⟩,⟨164513966385098932269115,1⟩),
(⟨4844568555426067499149952,680⟩,⟨163011524262489040312721,1⟩),
(⟨4866351591959123586601906,678⟩,⟨161549507965100666038962,1⟩),
(⟨4887749067710849162326756,680⟩,⟨160126136537095474957799,1⟩),
(⟨4908774394523322370530666,680⟩,⟨158739736965613368372254,2⟩),
(⟨4929440296383061919601400,680⟩,⟨157388735912228490086318,1⟩),
(⟨4949758855669053149550284,680⟩,⟨156071652205587018650666,1⟩),
(⟨4969741555578078069796572,678⟩,⟨154787090013776131861064,1⟩),
(⟨4989399319100355861458732,680⟩,⟨153533732624867296998060,1⟩),
(⟨5008742544876716046958138,678⟩,⟨152310336772630470777108,1⟩),
(⟨5027781140232007447919304,789⟩,⟨151115727451828646838272,2⟩),
(⟨5046524551647457341124252,789⟩,⟨149948793173941828016995,1⟩),
(⟨5064981792906614257875198,789⟩,⟨148808481619776557508230,2⟩),
(⟨5083161471124805679437114,789⟩,⟨147693795650310124810711,1⟩),
(⟨5101071810850267868920102,789⟩,⟨146603789641397607910488,1⟩),
(⟨5118720676405874450322498,789⟩,⟨145537566111719865804691,1⟩),
(⟨5136115592623373678714714,789⟩,⟨144494272616643524980810,1⟩),
(⟨5153263764106958957430418,789⟩,⟨143473098883561282676269,1⟩),
(⟨5170172093149599908275528,789⟩,⟨142473274166834869178090,1⟩),
(⟨5186847196413642591693220,789⟩,⟨141494064802718599354085,1⟩),
(⟨5203295420476566229927544,789⟩,⟨140534771946637045369741,1⟩),
(⟨5219522856333303241663086,789⟩,⟨139594729476959022626226,1⟩),
(⟨5235535352938053552808578,789⟩,⟨138673302050980263006467,1⟩),
(⟨5251338529860934787039634,789⟩,⟨137769883300223422799008,1⟩),
(⟨5266937789128004099849502,789⟩,⟨136883894153407688126610,1⟩),
(⟨5282338326307075257816956,789⟩,⟨136014781276549615587427,1⟩),
(⟨5297545140896257540032106,789⟩,⟨135162015620647972332841,1⟩),
(⟨5312563046067192368631756,789⟩,⟨134325091068292130522908,1⟩),
(⟨5327396677810498918507848,789⟩,⟨133503523171328151511279,1⟩),
(⟨5342050503526908285979288,789⟩,⟨132696847972429652012069,1⟩),
(⟨5356528830103920437439958,789⟩,⟨131904620904061137290874,1⟩),
(⟨5370835811514517961032912,789⟩,⟨131126415758897827236141,1⟩),
(⟨5384975455971479270157788,789⟩,⟨130361823726285208749055,1⟩),
(⟨5398951632668119221368718,789⟩,⟨129610452489789879290323,1⟩),
(⟨5412768078133818648357030,789⟩,⟨128871925381316209934799,1⟩),
(⟨5426428402230460832145322,789⟩,⟨128145880587645808475830,1⟩),
(⟨5439936093813850000388338,789⟩,⟨127431970405602992343350,1⟩),
(⟨5453294526082324629013938,789⟩,⟨126729860542363279501877,1⟩),
(⟨5466506961633078840804330,789⟩,⟨126039229457706631220577,1⟩),
(⟨5479576557245152712296782,789⟩,⟨125359767745275811611430,1⟩),
(⟨5492506368406632661866268,789⟩,⟨124691177550135409517382,1⟩),
(⟨5505299353602303644921388,789⟩,⟨124033172020141150039966,1⟩),
(⟨5517958378376804298757356,789⟩,⟨123385474788824199201836,1⟩),
(⟨5530486219187244305734644,789⟩,⟨122747819487673102208899,1⟩),
(⟨5542885567058240966604400,789⟩,⟨122119949285858459295505,1⟩),
(⟨5555159031051411108713258,789⟩,⟨121501616455593921859694,1⟩),
(⟨5567309141560507632144918,789⟩,⟨120892581961462917470617,1⟩),
(⟨5579338353442610589087194,789⟩,⟨120292615072164878483596,1⟩),
(⟨5591249048995064719758158,789⟩,⟨119701492993248725426648,1⟩),
(⟨5603043540787193437270336,789⟩,⟨119119000519505903674745,1⟩),
(⟨5614724074355208490331332,789⟩,⟨118544929705791253626593,1⟩),
(⟨5626292830768170529552774,789⟩,⟨117979079555128187513172,1⟩),
(⟨5637751929072334571019778,789⟩,⟨117421255723035749827957,1⟩),
(⟨5649103428620732274931554,793⟩,⟨116871270237089784077025,1⟩),
(⟨5660349331294396759113588,793⟩,⟨116328941230799185521855,1⟩),
(⟨5671491583621222370761242,793⟩,⟨115794092690941602266563,1⟩),
(⟨5682532078798068740469836,793⟩,⟨115266554217561420643283,1⟩),
(⟨5693472658621363080765604,793⟩,⟨114746160795886856484708,1⟩),
(⟨5704315115331124827921790,791⟩,⟨114232752579472853082831,1⟩),
(⟨5715061193373030320811112,791⟩,⟨113726174683922605425934,1⟩),
(⟨5725712591082850403646640,793⟩,⟨113226276990583202749942,1⟩),
(⟨5736270962297328932917140,791⟩,⟨112732913959650392863677,1⟩),
(⟨5746737917895323611850550,793⟩,⟨112245944452154081555248,1⟩),
(⟨5757115027272800950687560,793⟩,⟨111765231560330124768990,1⟩),
(⟨5767403819755063160921284,793⟩,⟨111290642445915465214431,1⟩),
(⟨5777605785949385248922590,793⟩,⟨110822048185932904669757,1⟩),
(⟨5787722379041054390870168,793⟩,⟨110359323625558967321561,1⟩),
(⟨5797755016035629848794760,791⟩,⟨109902347237693561336925,1⟩),
(⟨5807705078950079311116456,791⟩,⟨109451000988873634706189,1⟩),
(⟨5817573915955295769345910,791⟩,⟨109005170211194883674219,1⟩),
(⟨5827362842472357102778616,793⟩,⟨108564743479925932665659,1⟩),
(⟨5837073142224757724257728,791⟩,⟨108129612496518377866273,1⟩),
(⟨5846706068248717288278022,791⟩,⟨107699671976733777359308,1⟩),
(⟨5856262843863554975427320,791⟩,⟨107274819543625175061349,1⟩),
(⟨5865744663604008689239188,902⟩,⟨106854955625126151883567,1⟩),
(⟨5875152694116276120995848,902⟩,⟨106439983356014786593540,1⟩),
(⟨5884488075019458582444136,902⟩,⟨106029808484033355243846,1⟩),
(⟨5893751919733998339542668,902⟩,⟨105624339279957170259870,1⟩),
(⟨5902945316278615499195082,902⟩,⟨105223486451417721374923,1⟩),
(⟨5912069328037170932811066,902⟩,⟨104827163060296288614505,1⟩),
(⟨5921124994496806920756998,902⟩,⟨104435284443514505954540,1⟩),
(⟨5930113331958646851226390,902⟩,⟨104047768137058012433777,1⟩),
(⟨5939035334222269110239986,902⟩,⟨103664533803078380896070,1⟩),
(⟨5947891973245107982493414,902⟩,⟨103285503159927005187615,1⟩),
(⟨5956684199777875691642382,902⟩,⟨102910599914982593348372,1⟩),
(⟨5965412943977044407725082,902⟩,⟨102539749700141392989725,1⟩),
(⟨5974079115995374920034598,902⟩,⟨102172880009846298820409,1⟩),
(⟨5982683606551429512704320,902⟩,⟨101809920141537591873163,1⟩),
(⟨5991227287478960198750302,902⟩,⟨101450801138414263824293,1⟩),
(⟨5999711012257019690769060,902⟩,⟨101095455734400714225126,1⟩),
(⟨6008135616521601149595412,902⟩,⟨100743818301219097892181,1⟩),
(⟨6016501918559573703963356,902⟩,⟨100395824797472766774575,1⟩),
(⟨6024810719785643833013104,902⟩,⟨100051412719651116344455,1⟩),
(⟨6033062805203037817442448,902⟩,⟨99710521054970730447304,1⟩),
(⟨6041258943848567471247428,902⟩,⟨99373090235972038725631,1⟩),
(⟨6049399889222710149652410,902⟩,⟨99039062096794774034424,1⟩),
(⟨6057486379705304482982970,902⟩,⟨98708379831059359361469,1⟩),
(⟨6065519138957435310984330,902⟩,⟨98380987951284979220941,1⟩),
(⟨6073498876310054794128462,902⟩,⟨98056832249778512867137,1⟩),
(⟨6081426287139861570596212,902⟩,⟨97735859760931738606992,1⟩),
(⟨6089302053232936028359518,902⟩,⟨97418018724867271742858,1⟩),
(⟨6097126843136607194891418,902⟩,⟨97103258552376584220044,1⟩),
(⟨6104901312500005341169386,902⟩,⟨96791529791096182116524,1⟩),
(⟨6112626104403734085038762,902⟩,⟨96482784092870597239464,1⟩),
(⟨6120301849679076499136840,902⟩,⟨96176974182253290193876,1⟩),
(⟨6127929167217131421857830,902⟩,⟨95874053826098872682654,1⟩),
(⟨6135508664268258781351990,902⟩,⟨95573977804202244257512,1⟩),
(⟨6143040936732196220806818,902⟩,⟨95276701880942310532079,1⟩),
(⟨6150526569439193609951640,902⟩,⟨94982182777889912785393,1⟩),
(⟨6157966136422497097528896,902⟩,⟨94690378147341459281455,1⟩),
(⟨6165360201182500159827732,902⟩,⟨94401246546741512456223,1⟩),
(⟨6172709316942865591307894,902⟩,⟨94114747413959258946177,1⟩),
(⟨6180014026898909527299172,902⟩,⟨93830841043385376468256,1⟩),
(⟨6187274864458526350443274,902⟩,⟨93549488562817317697093,1⟩),
(⟨6194492353475921678759842,902⟩,⟨93270651911102461103633,1⟩),
(⟨6201667008478409532743364,902⟩,⟨92994293816509936515859,1⟩),
(⟨6208799334886519202352796,902⟩,⟨92720377775803222968220,1⟩),
(⟨6215889829227647254484688,902⟩,⟨92448868033986842004311,1⟩),
(⟨6222938979343480511477672,902⟩,⟨92179729564701634538975,1⟩),
(⟨6229947264591406666848804,902⟩,⟨91912928051244217006963,1⟩),
(⟨6236915156040120462688602,902⟩,⟨91648429868187265959802,1⟩),
(⟨6243843116659625012147410,902⟩,⟨91386202063578282466264,1⟩),
(⟨6250731601505819889676914,902⟩,⟨91126212341695441394771,1⟩),
(⟨6257581057899860011759338,902⟩,⟨90868429046340038513284,1⟩),
(⟨6264391925602462073465206,902⟩,⟨90612821144645912785278,1⟩),
(⟨6271164636983328374058854,902⟩,⟨90359358211387044576440,1⟩),
(⟨6277899617185851241708222,902⟩,⟨90108010413765314888560,1⟩),
(⟨6284597284287254937747970,902⟩,⟨89858748496661158250857,1⟩),
(⟨6291258049454325870333822,902⟩,⟨89611543768330554453018,1⟩),
(⟨6297882317094876161954512,902⟩,⟨89366368086532483715773,1⟩),
(⟨6304470485005080082124214,902⟩,⟨89123193845071617877461,1⟩),
(⟨6311022944512817563360238,902⟩,⟨88881993960741638344826,1⟩),
(⟨6317540080617153953616666,902⟩,⟨88642741860655161438066,1⟩),
(⟨6324022272124080310677720,902⟩,⟨88405411469946814792883,1⟩),
(⟨6330469891778633903186152,902⟩,⟨88169977199836546024556,1⟩),
(⟨6336883306393514139116078,902⟩,⟨87936413936040758193916,1⟩),
(⟨6343262876974304886241272,902⟩,⟨87704697027519356954340,1⟩),
(⟨6349608958841410071636286,902⟩,⟨87474802275547262748056,2⟩),
(⟨6355921901748805540077240,902⟩,⟨87246705923099389141391,1⟩),
(⟨6362202049999706406418204,902⟩,⟨87020384644538516365979,1⟩),
(⟨6368449742559245547054528,902⟩,⟨86795815535595898334245,1⟩),
(⟨6374665313164255433282194,902⟩,⟨86572976103634832738796,1⟩),
(⟨6380849090430242207924284,902⟩,⟨86351844258187798193298,1⟩),
(⟨6387001397955637739569990,902⟩,⟨86132398301758120547675,1⟩),
(⟨6393122554423412350033142,902⟩,⟨85914616920877473289866,1⟩),
(⟨6399212873700127994368904,902⟩,⟨85698479177410845065894,1⟩),
(⟨6405272664932508873464802,902⟩,⟨85483964500100921506854,1⟩)]
set_option maxRecDepth 100000 in
def tabC1 : List (Ball × Ball) := [
(⟨6411302232641603771595058,902⟩,⟨85271052676344129406336,2⟩),
(⟨6417301876814611830407078,902⟩,⟨85059723844190879471207,1⟩),
(⟨6423271892994440991853044,902⟩,⟨84849958484562819966392,1⟩),
(⟨6429212572367065961078042,902⟩,⟨84641737413680178153765,1⟩),
(⟨6435124201846750251940540,902⟩,⟨84435041775692520020860,1⟩),
(⟨6441007064159194678590220,902⟩,⟨84229853035506501913961,1⟩),
(⟨6446861437922672542480440,902⟩,⟨84026152971804420813718,1⟩),
(⟨6452687597727209731651216,902⟩,⟨83823923670247593576742,1⟩),
(⟨6458485814211865994566194,904⟩,⟨83623147516858809947846,1⟩),
(⟨6464256354140171770872658,902⟩,⟨83423807191578309936903,1⟩),
(⟨6469999480473773152986046,904⟩,⟨83225885661987933643708,1⟩),
(⟨6475715452444335812339662,902⟩,⟨83029366177198281175938,1⟩),
(⟨6481404525623757049588362,902⟩,⟨82834232261893902293421,1⟩),
(⟨6487066951992733516251438,906⟩,⟨82640467710531710163001,1⟩),
(⟨6492702980007730603590482,902⟩,⟨82448056581687981442552,1⟩),
(⟨6498312854666398000433472,906⟩,⟨82256983192549466134557,1⟩),
(⟨6503896817571474482781100,902⟩,⟨82067232113544285549169,1⟩),
(⟨6509455106993223612081126,906⟩,⟨81878788163108445569429,1⟩),
(⟨6514987957930440683851168,902⟩,⟨81691636402583935480107,1⟩),
(⟨6520495602170069981789720,906⟩,⟨81505762131244520156360,1⟩),
(⟨6525978268345470152652018,904⟩,⟨81321150881445465647372,1⟩),
(⟨6531436181993364322085488,906⟩,⟨81137788413893565360085,1⟩),
(⟨6536869565609510419508292,904⟩,⟨80955660713033956365372,1⟩),
(⟨6542278638703126069241674,904⟩,⟨80774753982550333019481,1⟩),
(⟨6547663617850101333821030,904⟩,⟨80595054640975278313745,1⟩),
(⟨6553024716745031562130996,904⟩,⟨80416549317407542322729,1⟩),
(⟨6558362146252101598226002,904⟩,⟨80239224847333201993690,1⟩),
(⟨6563676114454851644966524,906⟩,⟨80063068268547737478899,1⟩),
(⟨6568966826704854148541240,906⟩,⟨79888066817176157419565,1⟩),
(⟨6574234485669330174237024,904⟩,⟨79714207923788399200886,1⟩),
(⟨6579479291377732879197576,904⟩,⟨79541479209607320360249,1⟩),
(⟨6584701441267324853170434,906⟩,⟨79369868482806684186127,2⟩),
(⟨6589901130227775292223290,904⟩,⟨79199363734896626228784,1⟩),
(⟨6595078550644802192007444,906⟩,⟨79029953137194169084395,1⟩),
(⟨6600233892442883995298958,906⟩,⟨78861625037376430534763,1⟩),
(⟨6605367343127064402241168,906⟩,⟨78694367956114245043159,1⟩),
(⟨6610479087823873349974904,906⟩,⟨78528170583783990835358,1⟩),
(⟨6615569309321386490242474,906⟩,⟨78363021777255484441129,1⟩),
(⟨6620638188108444838197606,906⟩,⟨78198910556753871738112,1⟩),
(⟨6625685902413055632190052,906⟩,⟨78035826102793509325333,1⟩),
(⟨6630712628239994831902810,904⟩,⟨77873757753181892551582,1⟩),
(⟨6635718539407631090114644,904⟩,⟨77712695000091746824412,1⟩),
(⟨6640703807583990460789696,906⟩,⟨77552627487199457014570,1⟩),
(⟨6645668602322080552436340,904⟩,⟨77393545006888065930532,1⟩),
(⟨6650613091094492300037090,906⟩,⟨77235437497513127047337,1⟩),
(⟨6655537439327297010665794,904⟩,⟨77078295040729749008338,1⟩),
(⟨6660441810433255836540492,904⟩,⟨76922107858879219950145,1⟩),
(⟨6665326365844358344098500,906⟩,⟨76766866312433648499030,1⟩),
(⟨6670191265043706378137230,906⟩,⟨76612560897497105417471,1⟩),
(⟨6675036665596758965577612,904⟩,⟨76459182243361795406010,1⟩),
(⟨6679862723181953563434002,906⟩,⟨76306721110117832548701,1⟩),
(⟨6684669591620718529597906,904⟩,⟨76155168386315235388554,1⟩),
(⟨6689457422906891282561940,906⟩,⟨76004515086676798688251,1⟩),
(⟨6694226367235556216747204,904⟩,⟨75854752349860538624602,1⟩),
(⟨6698976573031316053190852,906⟩,⟨75705871436270446533927,1⟩),
(⟨6703708186976009930559072,1015⟩,⟨75557863725914323419136,2⟩),
(⟨6708421354035891178348190,1015⟩,⟨75410720716307503294753,1⟩),
(⟨6713116217488277362315732,1015⟩,⟨75264434020421308128891,1⟩),
(⟨6717792918947684851249918,1015⟩,⟨75118995364675110684569,1⟩),
(⟨6722451598391459823764020,1015⟩,⟨74974396586970914008497,1⟩),
(⟨6727092394184917313526658,1015⟩,⟨74830629634769387703498,1⟩),
(⟨6731715443105999580862552,1015⟩,⟨74687686563206331489476,1⟩),
(⟨6736320880369464797643636,1015⟩,⟨74545559533248565944161,2⟩),
(⟨6740908839650616740514966,1015⟩,⟨74404240809888278754114,1⟩),
(⟨6745479453108585904452468,1015⟩,⟨74263722760374882332682,1⟩),
(⟨6750032851409172174130950,1015⟩,⟨74123997852483465307311,1⟩),
(⟨6754569163747258924303266,1015⟩,⟨73985058652818946175373,1⟩),
(⟨6759088517868808162076882,1015⟩,⟨73846897825155062405355,1⟩),
(⟨6763591040092446073356918,1015⟩,⟨73709508128807352448018,1⟩),
(⟨6768076855330648092546274,1015⟩,⟨73572882417039311547707,1⟩),
(⟨6772546087110532378607674,1015⟩,⟨73437013635500924934119,1⟩),
(⟨6776998857594270351559870,1015⟩,⟨73301894820698803955244,1⟩),
(⟨6781435287599122721171876,1015⟩,⟨73167519098497172007614,1⟩),
(⟨6785855496617109223813298,1015⟩,⟨73033879682648967754164,1⟩),
(⟨6790259602834320073902532,1015⟩,⟨72900969873356353115816,1⟩),
(⟨6794647723149876932962266,1015⟩,⟨72768783055859932902345,1⟩),
(⟨6799019973194551001745652,1015⟩,⟨72637312699056011732292,1⟩),
(⟨6803376467349045649044966,1015⟩,⟨72506552354141232101064,1⟩),
(⟨6807717318761950804454720,1015⟩,⟨72376495653283955110439,1⟩),
(⟨6812042639367376161354482,1015⟩,⟨72247136308321762490405,1⟩),
(⟨6816352539902270060532438,1015⟩,⟨72118468109484475143659,1⟩),
(⟨6820647129923430754024204,1015⟩,⟨71990484924142099541776,1⟩),
(⟨6824926517824216582732572,1015⟩,⟨71863180695577128916692,1⟩),
(⟨6829190810850961440070186,1015⟩,⟨71736549441780641338134,1⟩),
(⟨6833440115119101737079324,1015⟩,⟨71610585254271651462358,1⟩),
(⟨6837674535629020932088944,1015⟩,⟨71485282296939186995257,1⟩),
(⟨6841894176281617539830218,1015⟩,⟨71360634804906574747919,1⟩),
(⟨6846099139893602390915296,1015⟩,⟨71236637083417434589045,1⟩),
(⟨6850289528212530772560672,1015⟩,⟨71113283506742892629775,1⟩),
(⟨6854465441931574945283240,1015⟩,⟨70990568517109537625283,1⟩),
(⟨6858626980704042397892586,1015⟩,⟨70868486623647656856553,1⟩),
(⟨6862774243157645074332988,1015⟩,⟨70747032401359299677042,1⟩),
(⟨6866907326908524680680032,1015⟩,⟨70626200490105728484116,1⟩),
(⟨6871026328575039058762332,1015⟩,⟨70505985593613828115335,1⟩),
(⟨6875131343791314494353972,1015⟩,⟨70386382478501055585775,1⟩),
(⟨6879222467220568712567312,1015⟩,⟨70267385973318522684870,1⟩),
(⟨6883299792568209200871196,1015⟩,⟨70148990967611814249949,1⟩),
(⟨6887363412594711390972294,1015⟩,⟨70031192410999154938242,1⟩),
(⟨6891413419128281124536242,1015⟩,⟨69913985312266547039181,1⟩),
(⟨6895449903077305724302854,1015⟩,⟨69797364738479511313113,1⟩),
(⟨6899472954442597891480164,1015⟩,⟨69681325814111072020057,1⟩),
(⟨6903482662329436552304214,1015⟩,⟨69565863720185636220993,1⟩),
(⟨6907479114959408681245126,1015⟩,⟨69450973693438426102720,1⟩),
(⟨6911462399682056035448346,1015⟩,⟨69336651025490131503233,1⟩),
(⟨6915432602986330644549150,1015⟩,⟨69222891062036458005499,1⟩),
(⟨6919389810511862811916096,1015⟩,⟨69109689202052253930713,1⟩),
(⟨6923334107060045297595734,1015⟩,⟨68997040897009907304659,1⟩),
(⟨6927265576604937269679402,1015⟩,⟨68884941650111711399504,1⟩),
(⟨6931184302303991529428276,1015⟩,⟨68773387015535904774779,1⟩),
(⟨6935090366508608436211302,1015⟩,⟨68662372597696098861812,1⟩),
(⟨6938983850774519881072532,1015⟩,⟨68551894050513813061637,1⟩),
(⟨6942864835872006582489270,1015⟩,⟨68441947076703844063305,1⟩),
(⟨6946733401795951904554348,1015⟩,⟨68332527427072202643343,1⟩),
(⟨6950589627775735326358646,1015⟩,⟨68223630899826357583371,1⟩),
(⟨6954433592284968621710712,1015⟩,⟨68115253339897532546939,1⟩),
(⟨6958265373051077740456724,1015⟩,⟨68007390638274807793713,1⟩),
(⟨6962085047064733316506192,1015⟩,⟨67900038731350784484176,1⟩),
(⟨6965892690589132663177714,1015⟩,⟨67793193600278575045892,1⟩),
(⟨6969688379169136053608168,1015⟩,⟨67686851270339888637795,1⟩),
(⟨6973472187640260022671874,1015⟩,⟨67581007810323986166420,1⟩),
(⟨6977244190137530367089498,1015⟩,⟨67475659331917284581885,1⟩),
(⟨6981004460104197462126702,1015⟩,⟨67370801989103395316008,1⟩),
(⟨6984753070300316456449150,1015⟩,⟨67266431977573386724271,1⟩),
(⟨6988490092811194851271524,1015⟩,⟨67162545534146065261454,1⟩),
(⟨6992215599055709915876832,1015⟩,⟨67059138936198074861394,1⟩),
(⟨6995929659794498338848780,1015⟩,⟨66956208501103618608318,1⟩),
(⟨6999632345138020462919174,1015⟩,⟨66853750585683611284054,1⟩),
(⟨7003323724554501401147616,1015⟩,⟨66751761585664075755639,1⟩),
(⟨7007003866877751283188638,1015⟩,⟨66650237935143600434866,1⟩),
(⟨7010672840314866832627778,1015⟩,⟨66549176106069679198262,1⟩),
(⟨7014330712453816429750898,1015⟩,⟨66448572607723759206174,1⟩),
(⟨7017977550270910768619056,1015⟩,⟨66348423986214826006034,1⟩),
(⟨7021613420138161172923540,1015⟩,⟨66248726823981359150420,1⟩),
(⟨7025238387830527591763158,1015⟩,⟨66149477739301495308204,1⟩),
(⟨7028852518533058254189692,1015⟩,⟨66050673385811239499538,1⟩),
(⟨7032455876847922920079726,1015⟩,⟨65952310452030568645437,1⟩),
(⟨7036048526801341624585070,1015⟩,⟨65854385660897275092873,1⟩),
(⟨7039630531850410774063248,1015⟩,⟨65756895769308401159118,1⟩),
(⟨7043201954889828412969052,1015⟩,⟨65659837567669119036984,1⟩),
(⟨7046762858258520443672680,1015⟩,⟨65563207879448913618070,1⟩),
(⟨7050313303746169544536224,1015⟩,⟨65467003560744928926320,1⟩),
(⟨7053853352599648495804572,1015⟩,⟨65371221499852341911424,1⟩),
(⟨7057383065529359587926770,1015⟩,⟨65275858616841630333046,1⟩),
(⟨7060902502715481752797556,1015⟩,⟨65180911863142604374527,1⟩),
(⟨7064411723814127025075072,1015⟩,⟨65086378221135074460742,1⟩),
(⟨7067910787963407908168688,1015⟩,⟨64992254703746030521052,1⟩),
(⟨7071399753789417187680764,1015⟩,⟨64898538354053210636780,1⟩),
(⟨7074878679412121704008486,1015⟩,⟨64805226244894939645161,1⟩),
(⟨7078347622451171565447156,1015⟩,⟨64712315478486120840045,1⟩),
(⟨7081806640031626253467294,1015⟩,⟨64619803186040266415585,1⟩),
(⟨7085255788789599042845500,1015⟩,⟨64527686527397454744349,1⟩),
(⟨7088695124877821130996798,1015⟩,⟨64435962690658104967399,1⟩),
(⟨7092124703971126843166774,1015⟩,⟨64344628891822461702504,1⟩),
(⟨7095544581271861253079222,1015⟩,⟨64253682374435684949333,1⟩),
(⟨7098954811515211532182996,1015⟩,⟨64163120409238442488669,1⟩),
(⟨7102355448974463314785090,1015⟩,⟨64072940293822904237915,1⟩),
(⟨7105746547466183341080534,1015⟩,⟨63983139352294040138763,1⟩),
(⟨7109128160355329615378738,1015⟩,⟨63893714934936125216334,1⟩),
(⟨7112500340560290292666776,1015⟩,⟨63804664417884357463579,1⟩),
(⟨7115863140557852483028106,1015⟩,⟨63715985202801496171675,1⟩),
(⟨7119216612388102140337626,1015⟩,⟨63627674716559430247693,1⟩),
(⟨7122560807659256179067854,1015⟩,⟨63539730410925587936305,1⟩),
(⟨7125895777552427940952700,1015⟩,⟨63452149762254101193739,1⟩),
(⟨7129221572826327111653706,1015⟩,⟨63364930271181639750938,1⟩),
(⟨7132538243821895166445794,1015⟩,⟨63278069462327831649882,1⟩),
(⟨7135845840466877403274396,1015⟩,⟨63191564884000188743432,1⟩),
(⟨7139144412280332601321484,1015⟩,⟨63105414107903457315953,1⟩),
(⟨7142434008377081323444098,1015⟩,⟨63019614728853315610288,1⟩),
(⟨7145714677472093861503844,1015⟩,⟨62934164364494341637482,1⟩),
(⟨7148986467884818804680122,1015⟩,⟨62849060655022176199863,1⟩),
(⟨7152249427543453192342148,1015⟩,⟨62764301262909807576727,1⟩),
(⟨7155503603989155194936550,1015⟩,⟨62679883872637905805715,1⟩),
(⟨7158749044380200248617610,1015⟩,⟨62595806190429135943036,1⟩),
(⟨7161985795496081551997604,1015⟩,⟨62512065943986381102755,1⟩),
(⟨7165213903741555816415668,1015⟩,⟨62428660882234807460266,1⟩),
(⟨7168433415150635144506036,1015⟩,⟨62345588775067704758691,1⟩),
(⟨7171644375390525895582470,1015⟩,⟨62262847413096037179974,1⟩),
(⟨7174846829765515380435962,1015⟩,⟨62180434607401640735755,1⟩),
(⟨7178040823220807212559776,1015⟩,⟨62098348189294004597328,1⟩),
(⟨7181226400346306127561156,1015⟩,⟨62016586010070575019983,1⟩),
(⟨7184403605380353067585260,1015⟩,⟨61935145940780521725382,1⟩),
(⟨7187572482213411312956170,1015⟩,⟨61854025871991907787095,1⟩),
(⟨7190733074391704428924770,1015⟩,⟨61773223713562205219624,1⟩),
(⟨7193885425120806781397124,1015⟩,⟨61692737394412099600918,1⟩),
(⟨7197029577269187361792212,1015⟩,⟨61612564862302528163028,1⟩),
(⟨7200165573371707647738088,1015⟩,⟨61532704083614896865911,1⟩),
(⟨7203293455633074213153786,1015⟩,⟨61453153043134423025983,1⟩),
(⟨7206413265931246788374412,1015⟩,⟨61373909743836551104449,1⟩),
(⟨7209525045820802458352332,1015⟩,⟨61294972206676390271288,1⟩),
(⟨7212628836536256674602078,1015⟩,⟨61216338470381123349550,1⟩),
(⟨7215724678995341744444904,1015⟩,⟨61138006591245337711914,1⟩),
(⟨7218812613802243449244168,1015⟩,⟨61059974642929229647752,1⟩),
(⟨7221892681250796431700608,1015⟩,⟨60982240716259634644750,1⟩),
(⟨7224964921327638980889874,1015⟩,⟨60904802919033836934976,1⟩),
(⟨7228029373715327832569532,1015⟩,⟨60827659375826112541614,1⟩),
(⟨7231086077795413591353026,1015⟩,⟨60750808227796960929847,1⟩),
(⟨7234135072651477370638740,1015⟩,⟨60674247632504981214112,1⟩),
(⟨7237176397072129235688788,1015⟩,⟨60597975763721349704498,1⟩),
(⟨7240210089553969024969012,1015⟩,⟨60521990811246856387919,1⟩),
(⟨7243236188304510114784686,1015⟩,⟨60446290980731458735308,1⟩)]
set_option maxRecDepth 100000 in
def tabC2 : List (Ball × Ball) := [
(⟨7246254731245066682370578,1015⟩,⟨60370874493496312004728,1⟩),
(⟨7249265756013605012914942,1015⟩,⟨60295739586358235972587,1⟩),
(⟨7252269299967559386510526,1015⟩,⟨60220884511456578771254,1⟩),
(⟨7255265400186613071726962,1015⟩,⟨60146307536082439241798,1⟩),
(⟨7258254093475444943384334,1015⟩,⟨60072006942510209925707,1⟩),
(⟨7261235416366442233172928,1015⟩,⟨59997981027831403519528,1⟩),
(⟨7264209405122379913005044,1015⟩,⟨59924228103790726301857,1⟩),
(⟨7267176095739067202397926,1015⟩,⟨59850746496624362713324,1⟩),
(⟨7270135523947961682767752,1015⟩,⟨59777534546900435927420,1⟩),
(⟨7273087725218751493260424,1015⟩,⟨59704590609361609893665,1⟩),
(⟨7276032734761906074651356,1015⟩,⟨59631913052769798964847,1⟩),
(⟨7278970587531195919910104,1015⟩,⟨59559500259752951837372,1⟩),
(⟨7281901318226181782243656,1015⟩,⟨59487350626653877138328,1⟩),
(⟨7284824961294673783800324,1015⟩,⟨59415462563381078584974,1⟩),
(⟨7287741550935160860731866,1017⟩,⟨59343834493261568222407,1⟩),
(⟨7290651121099210972971100,1015⟩,⟨59272464852895626813296,1⟩),
(⟨7293553705493842499883030,1015⟩,⟨59201352092013481010119,1⟩),
(⟨7296449337583867235886078,1017⟩,⟨59130494673333867485589,1⟩),
(⟨7299338050594205393213742,1015⟩,⟨59059891072424454731130,1⟩),
(⟨7302219877512173012192542,1015⟩,⟨58989539777564093756586,1⟩),
(⟨7305094851089742172747250,1015⟩,⟨58919439289606869437152,1⟩),
(⟨7307963003845774394305930,1017⟩,⟨58849588121847924755955,1⟩),
(⟨7310824368068227604862262,1017⟩,⟨58779984799891030683037,1⟩),
(⟨7313678975816337053659546,1015⟩,⟨58710627861517874913978,1⟩),
(⟨7316526858922770535785490,1015⟩,⟨58641515856559043164195,1⟩),
(⟨7319368048995758290908246,1015⟩,⟨58572647346766667178330,1⟩),
(⟨7322202577421197932438828,1019⟩,⟨58504020905688714068276,1⟩),
(⟨7325030475364734757571322,1019⟩,⟨58435635118544892038512,1⟩),
(⟨7327851773773817782927002,1019⟩,⟨58367488582104147993705,1⟩),
(⟨7330666503379731844910366,1015⟩,⟨58299579904563732951205,1⟩),
(⟨7333474694699606098370998,1019⟩,⟨58231907705429811600284,1⟩),
(⟨7336276378038399241753356,1019⟩,⟨58164470615399592760927,1⟩),
(⟨7339071583490861791605110,1015⟩,⟨58097267276244957897903,1⟩),
(⟨7341860340943475724100984,1015⟩,⟨58030296340697565240828,1⟩),
(⟨7344642680076371796121298,1019⟩,⟨57963556472335407448222,1⟩),
(⟨7347418630365224853401010,1019⟩,⟨57897046345470801133281,1⟩),
(⟨7350188221083127428333380,1019⟩,⟨57830764645039786941428,1⟩),
(⟨7352951481302441925171052,1015⟩,⟨57764710066492919234806,1⟩),
(⟨7355708439896631685614274,1019⟩,⟨57698881315687424796904,1⟩),
(⟨7358459125542071223109604,1019⟩,⟨57633277108780710321641,1⟩),
(⟨7361203566719835909600396,1017⟩,⟨57567896172125198795532,1⟩),
(⟨7363941791717471393971902,1017⟩,⟨57502737242164475219321,1⟩),
(⟨7366673828630743027016350,1017⟩,⟨57437799065330722446665,1⟩),
(⟨7369399705365365563405372,1019⟩,⟨57373080397943428242354,1⟩),
(⟨7372119449638713406897906,1019⟩,⟨57308580006109344981213,1⟩),
(⟨7374833088981511660828176,1017⟩,⟨57244296665623683721464,1⟩),
(⟨7377540650739508241810350,1019⟩,⟨57180229161872524692943,1⟩),
(⟨7380242162075127310561558,1017⟩,⟨57116376289736426541415,1⟩),
(⟨7382937649969104269782314,1019⟩,⟨57052736853495216965373,1⟩),
(⟨7385627141222102575140914,1017⟩,⟨56989309666733947671236,1⟩),
(⟨7388310662456312601585352,1019⟩,⟨56926093552249996856977,1⟩),
(⟨7390988240117032803450880,1017⟩,⟨56863087341961302712967,1⟩),
(⟨7393659900474233403142276,1017⟩,⟨56800289876815711702297,1⟩),
(⟨7396325669624102839545886,1017⟩,⟨56737700006701425651294,1⟩),
(⟨7398985573490577203766518,1017⟩,⟨56675316590358531944258,1⟩),
(⟨7401639637826852886286408,1019⟩,⟨56613138495291601374971,1⟩),
(⟨7404287888216882656207422,1019⟩,⟨56551164597683338461125,1⟩),
(⟨7406930350076855389861124,1019⟩,⟨56489393782309269276811,1⟩),
(⟨7409567048656659662754158,1019⟩,⟨56427824942453452102510,1⟩),
(⟨7412198009041331415556908,1017⟩,⟨56366456979825196431838,1⟩),
(⟨7414823256152485901640176,1017⟩,⟨56305288804476776109725,1⟩),
(⟨7417442814749734120517460,1017⟩,⟨56244319334722122607705,1⟩),
(⟨7420056709432083938457264,1017⟩,⟨56183547497056484668867,1⟩),
(⟨7422664964639326094490318,1019⟩,⟨56122972226077040777624,1⟩),
(⟨7425267604653405287049358,1017⟩,⟨56062592464404451128068,1⟩),
(⟨7427864653599776533543174,1017⟩,⟨56002407162605335979262,1⟩),
(⟨7430456135448746992280980,1017⟩,⟨55942415279115667496511,1⟩),
(⟨7433042074016803433327328,1019⟩,⟨55882615780165062384495,1⟩),
(⟨7435622492967925542079372,1017⟩,⟨55823007639701962821284,1⟩),
(⟨7438197415814885236618842,1019⟩,⟨55763589839319693401656,1⟩),
(⟨7440766865920532177196704,1017⟩,⟨55704361368183381993977,1⟩),
(⟨7443330866499065643561052,1019⟩,⟨55645321222957732607215,1⟩),
(⟨7445889440617292953235288,1017⟩,⟨55586468407735638553497,1⟩),
(⟨7448442611195874591294788,1019⟩,⟨55527801933967624377055,1⟩),
(⟨7450990401010556219673966,1017⟩,⟨55469320820392105202586,1⟩),
(⟨7453532832693387731562358,1019⟩,⟨55411024092966452334878,1⟩),
(⟨7456069928733929514015772,1019⟩,⟨55352910784798854117292,1⟩),
(⟨7458601711480446079517490,1019⟩,⟨55294979936080961229228,1⟩),
(⟨7461128203141087224873076,1019⟩,⟨55237230594021305772219,1⟩),
(⟨7463649425785056873509936,1019⟩,⟨55179661812779483660780,1⟩),
(⟨7466165401343769754979348,1019⟩,⟨55122272653401089997724,1⟩),
(⟨7468676151611996073222694,1017⟩,⟨55065062183753397274284,1⟩),
(⟨7471181698248994312964764,1017⟩,⟨55008029478461766393261,1⟩),
(⟨7473682062779632331434528,1017⟩,⟨54951173618846780668462,1⟩),
(⟨7476177266595496880487224,1017⟩,⟨54894493692862093106039,1⟩),
(⟨7478667330955991702109580,1019⟩,⟨54837988795032977423038,1⟩),
(⟨7481152276989424338233076,1017⟩,⟨54781658026395573405513,1⟩),
(⟨7483632125694081793756224,1017⟩,⟨54725500494436817353094,1⟩),
(⟨7486106897939295189686842,1019⟩,⟨54669515313035048498850,1⟩),
(⟨7488576614466493541356974,1019⟩,⟨54613701602401282432864,1⟩),
(⟨7491041295890246794737648,1017⟩,⟨54558058489021142694997,1⟩),
(⟨7493500962699298251985678,1017⟩,⟨54502585105597441837109,1⟩),
(⟨7495955635257586515491118,1017⟩,⟨54447280590993403387375,1⟩),
(⟨7498405333805257077860376,1017⟩,⟨54392144090176516279507,1⟩),
(⟨7500850078459663683465838,1017⟩,⟨54337174754163013437573,1⟩),
(⟨7503289889216359585418384,1019⟩,⟨54282371739962966332829,1⟩),
(⟨7505724785950078820072678,1019⟩,⟨54227734210525987452509,1⟩),
(⟨7508154788415707619457114,1019⟩,⟨54173261334687532742002,1⟩),
(⟨7510579916249246080329666,1017⟩,⟨54118952287115796201199,1⟩),
(⟨7513000188968760206897496,1017⟩,⟨54064806248259188933136,1⟩),
(⟨7515415625975324442601216,1019⟩,⟨54010822404294395058439,1⟩),
(⟨7517826246553954804753886,1019⟩,⟨53956999947074997022447,1⟩),
(⟨7520232069874532734239748,1017⟩,⟨53903338074080662933398,1⟩),
(⟨7522633114992719770917790,1017⟩,⟨53849835988366888679654,1⟩),
(⟨7525029400850863163839770,1017⟩,⟨53796492898515287681689,1⟩),
(⟨7527420946278892523881824,1019⟩,⟨53743308018584421240540,1⟩),
(⟨7529807769995207624901306,1019⟩,⟨53690280568061162548548,1⟩),
(⟨7532189890607557458067088,1017⟩,⟨53637409771812587530674,1⟩),
(⟨7534567326613910642571140,1017⟩,⟨53584694860038385785379,1⟩),
(⟨7536940096403317294510736,1019⟩,⟨53532135068223784993082,1⟩),
(⟨7539308218256762454335482,1017⟩,⟨53479729637092982257605,1⟩),
(⟨7541671710348011171878956,1128⟩,⟨53427477812563075941783,1⟩),
(⟨7544030590744445346642632,1128⟩,⟨53375378845698491652599,1⟩),
(⟨7546384877407892419668074,1128⟩,⟨53323431992665896123810,1⟩),
(⟨7548734588195446012022916,1128⟩,⟨53271636514689592835150,1⟩),
(⟨7551079740860278603635616,1128⟩,⟨53219991678007393296770,1⟩),
(⟨7553420353052446344943764,1128⟩,⟨53168496753826958015692,1⟩),
(⟨7555756442319686092569802,1128⟩,⟨53117151018282601247743,1⟩),
(⟨7558088026108204759006744,1128⟩,⟨53065953752392553723656,1⟩),
(⟨7560415121763461065083904,1128⟩,⟨53014904242016677621923,1⟩),
(⟨7562737746530939782788902,1128⟩,⟨52964001777814628143429,1⟩),
(⟨7565055917556918554846542,1128⟩,⟨52913245655204456124084,1⟩),
(⟨7567369651889227376297840,1128⟩,⟨52862635174321646201450,1⟩),
(⟨7569678966478000822182436,1128⟩,⟨52812169639978585129935,1⟩),
(⟨7571983878176423104305346,1128⟩,⟨52761848361624454916349,1⟩),
(⟨7574284403741466038963520,1128⟩,⟨52711670653305545523645,1⟩),
(⟨7576580559834620006419182,1128⟩,⟨52661635833625981965433,1⟩),
(⟨7578872363022617981834850,1128⟩,⟨52611743225708860687461,1⟩),
(⟨7581159829778152716329122,1128⟩,⟨52561992157157790204616,1⟩),
(⟨7583442976480587145772352,1128⟩,⟨52512381960018831033255,1⟩),
(⟨7585721819416658103917278,1128⟩,⟨52462911970742830028772,1⟩),
(⟨7587996374781173415450834,1128⟩,⟨52413581530148144307252,1⟩),
(⟨7590266658677702443559642,1128⟩,⟨52364389983383749997963,1⟩),
(⟨7592532687119260165623150,1128⟩,⟨52315336679892731140215,1⟩),
(⟨7594794476028984849684130,1128⟩,⟨52266420973376144103845,1⟩),
(⟨7597052041240809403396766,1128⟩,⟨52217642221757252977270,1⟩),
(⟨7599305398500126466216786,1128⟩,⟨52168999787146131430713,1⟩),
(⟨7601554563464447314676802,1128⟩,⟨52120493035804626624883,1⟩),
(⟨7603799551704054649681892,1128⟩,⟨52072121338111680797012,1⟩),
(⟨7606040378702649333866158,1128⟩,⟨52023884068529006216888,1⟩),
(⟨7608277059857991146169732,1128⟩,⟨51975780605567109265264,1⟩),
(⟨7610509610482533619927558,1128⟩,⟨51927810331751659445781,1⟩),
(⟨7612738045804053029905906,1128⟩,⟨51879972633590199199498,1⟩),
(⟨7614962380966271592879754,1128⟩,⟨51832266901539190448035,1⟩),
(⟨7617182631029474945513810,1128⟩,⟨51784692529971393847463,1⟩),
(⟨7619398810971123962491760,1128⟩,⟨51737248917143576790283,1⟩),
(⟨7621610935686460977031898,1128⟩,⟨51689935465164546247188,1⟩),
(⟨7623819019989110465133182,1128⟩,⟨51642751579963502593807,1⟩),
(⟨7626023078611674254112452,1128⟩,⟨51595696671258710620354,1⟩),
(⟨7628223126206321315222416,1128⟩,⟨51548770152526483973919,1⟩),
(⟨7630419177345372199379590,1128⟩,⟨51501971440970479334257,1⟩),
(⟨7632611246521878174282150,1128⟩,⟨51455299957491296674186,1⟩),
(⟨7634799348150195120459212,1128⟩,⟨51408755126656382005226,1⟩),
(⟨7636983496566552243065536,1128⟩,⟨51362336376670229057858,1⟩),
(⟨7639163706029615655518174,1128⟩,⟨51316043139344876393789,1⟩),
(⟨7641339990721046890364850,1128⟩,⟨51269874850070696494862,1⟩),
(⟨7643512364746056392077126,1128⟩,⟨51223830947787473419833,1⟩),
(⟨7645680842133952045774604,1128⟩,⟨51177910874955765666020,1⟩),
(⟨7647845436838682795209586,1128⟩,⟨51132114077528550918035,1⟩),
(⟨7650006162739377402674366,1128⟩,⟨51086440004923149410204,1⟩),
(⟨7652163033640878402835656,1128⟩,⟨51040888109993422673098,1⟩),
(⟨7654316063274271301852322,1128⟩,⟨50995457849002244477713,1⟩),
(⟨7656465265297409072493498,1128⟩,⟨50950148681594240833285,1⟩),
(⟨7658610653295431995344088,1128⟩,⟨50904960070768795936581,1⟩),
(⟨7660752240781282895563684,1128⟩,⟨50859891482853321011678,1⟩),
(⟨7662890041196217824052456,1128⟩,⟨50814942387476783019834,1⟩),
(⟨7665024067910312231274014,1128⟩,⟨50770112257543490259036,1⟩),
(⟨7667154334222962681390070,1128⟩,⟨50725400569207131912146,1⟩),
(⟨7669280853363384153774914,1128⟩,⟨50680806801845068641404,1⟩),
(⟨7671403638491102978399208,1128⟩,⟨50636330438032871365181,1⟩),
(⟨7673522702696445451002180,1128⟩,⟨50591970963519105390590,1⟩),
(⟨7675638059001022173408828,1128⟩,⟨50547727867200357112563,1⟩),
(⟨7677749720358208163794226,1128⟩,⟨50503600641096500526591,1⟩),
(⟨7679857699653618781150102,1128⟩,⟨50459588780326200838265,1⟩),
(⟨7681962009705581507669712,1128⟩,⟨50415691783082652488230,1⟩),
(⟨7684062663265603632235180,1128⟩,⟨50371909150609548946090,1⟩),
(⟨7686159673018835877667304,1128⟩,⟨50328240387177281661208,1⟩),
(⟨7688253051584532013880556,1128⟩,⟨50284685000059365592267,1⟩),
(⟨7690342811516504498576142,1128⟩,⟨50241242499509088770859,1⟩),
(⟨7692428965303576186603124,1128⟩,⟨50197912398736383387287,1⟩),
(⟨7694511525370028148621546,1128⟩,⟨50154694213884915919207,1⟩),
(⟨7696590504076043639212470,1128⟩,⟨50111587464009393855705,1⟩),
(⟨7698665913718148254097272,1128⟩,⟨50068591671053086600908,1⟩),
(⟨7700737766529646315652872,1128⟩,⟨50025706359825558172227,1⟩),
(⟨7702806074681053525440134,1128⟩,⟨49982931057980609338998,1⟩),
(⟨7704870850280525921999916,1128⟩,⟨49940265295994426877330,1⟩),
(⟨7706932105374285181714540,1128⟩,⟨49897708607143937646777,1⟩),
(⟨7708989851947040300082216,1128⟩,⟨49855260527485365223652,1⟩),
(⟨7711044101922405690307656,1128⟩,⟨49812920595832986854697,1⟩),
(⟨7713094867163315735673856,1128⟩,⟨49770688353738088523254,1⟩),
(⟨7715142159472435831727930,1128⟩,⟨49728563345468115948112,1⟩),
(⟨7717185990592569953887196,1128⟩,⟨49686545117986019362815,1⟩),
(⟨7719226372207064785651314,1128⟩,⟨49644633220929789950496,1⟩),
(⟨7721263315940210442191080,1128⟩,⟨49602827206592185836076,1⟩),
(⟨7723296833357637823675168,1128⟩,⟨49561126629900645564185,1⟩),
(⟨7725326935966712632292178,1128⟩,⟨49519531048397387017212,1⟩),
(⟨7727353635216926086526842,1128⟩,⟨49478040022219689753599,1⟩),
(⟨7729376942500282365856126,1128⟩,⟨49436653114080358771860,1⟩),
(⟨7731396869151682818642964,1128⟩,⟨49395369889248367730759,1⟩),
(⟨7733413426449306965622738,1128⟩,⟨49354189915529679680734,1⟩)]
set_option maxRecDepth 100000 in
def tabC3 : List (Ball × Ball) := [
(⟨7735426625614990330999982,1128⟩,⟨49313112763248243385934,1⟩),
(⟨7737436477814599132800048,1128⟩,⟨49272138005227163340152,1⟩),
(⟨7739442994158401863752996,1128⟩,⟨49231265216770041603570,1⟩),
(⟨7741446185701437793624098,1128⟩,⟨49190493975642489610470,1⟩),
(⟨7743446063443882423547334,1128⟩,⟨49149823862053808121033,1⟩),
(⟨7745442638331409922565010,1128⟩,⟨49109254458638833512940,1⟩),
(⟨7747435921255552576228172,1128⟩,⟨49068785350439948630822,1⟩),
(⟨7749425923054057276768230,1128⟩,⟨49028416124889256433568,1⟩),
(⟨7751412654511239084010978,1128⟩,⟨48988146371790914701200,1⟩),
(⟨7753396126358331885869034,1128⟩,⟨48947975683303630084402,1⟩),
(⟨7755376349273836186918062,1128⟩,⟨48907903653923309800881,1⟩),
(⟨7757353333883864053235980,1128⟩,⟨48867929880465869303496,1⟩),
(⟨7759327090762481241362124,1128⟩,⟨48828053962050194265655,1⟩),
(⟨7761297630432046538915618,1128⟩,⟨48788275500081255249627,1⟩),
(⟨7763264963363548344098480,1128⟩,⟨48748594098233373443409,1⟩),
(⟨7765229099976938510999286,1128⟩,⟨48709009362433635871429,1⟩),
(⟨7767190050641463487307652,1128⟩,⟨48669520900845458503756,1⟩),
(⟨7769147825675992770748160,1128⟩,⟨48630128323852295707626,1⟩),
(⟨7771102435349344710244560,1128⟩,⟨48590831244041494503940,1⟩),
(⟨7773053889880609677531186,1128⟩,⟨48551629276188292110022,1⟩),
(⟨7775002199439470634638380,1128⟩,⟨48512522037239955268230,1⟩),
(⟨7776947374146521122392416,1128⟩,⟨48473509146300059878162,1⟩),
(⟨7778889424073580694787582,1128⟩,⟨48434590224612909468012,1⟩),
(⟨7780828359244007823809154,1128⟩,⟨48395764895548091058262,1⟩),
(⟨7782764189633010299010300,1128⟩,⟨48357032784585166988247,1⟩),
(⟨7784696925167953145874232,1128⟩,⟨48318393519298501293287,1⟩),
(⟨7786626575728664086724136,1128⟩,⟨48279846729342219236954,1⟩),
(⟨7788553151147736567678530,1128⟩,⟨48241392046435298619732,1⟩),
(⟨7790476661210830374887998,1128⟩,⟨48203029104346791501761,1⟩),
(⟨7792397115656969863030596,1128⟩,⟨48164757538881174993603,1⟩),
(⟨7794314524178839818788546,1128⟩,⟨48126576987863829784941,1⟩),
(⟨7796228896423078981776608,1128⟩,⟨48088487091126645096938,1⟩),
(⟨7798140241990571245143986,1128⟩,⟨48050487490493748759554,1⟩),
(⟨7800048570436734557826076,1128⟩,⟨48012577829767361130485,1⟩),
(⟨7801953891271807550179894,1128⟩,⟨47974757754713771587551,1⟩),
(⟨7803856213961133904497598,1128⟩,⟨47937026913049436341327,1⟩),
(⟨7805755547925444491656196,1128⟩,⟨47899384954427196329567,1⟩),
(⟨7807651902541137294928052,1128⟩,⟨47861831530422613969540,1⟩),
(⟨7809545287140555141746296,1128⟩,⟨47824366294520427558756,1⟩),
(⟨7811435711012261263991758,1128⟩,⟨47786988902101122128756,1⟩),
(⟨7813323183401312707142994,1128⟩,⟨47749699010427615570617,1⟩),
(⟨7815207713509531608409382,1128⟩,⟨47712496278632058864642,1⟩),
(⟨7817089310495774363747732,1128⟩,⟨47675380367702749260311,1⟩),
(⟨7818967983476198703446586,1128⟩,⟨47638350940471155266039,1⟩),
(⟨7820843741524528695748422,1128⟩,⟨47601407661599052321520,1⟩),
(⟨7822716593672317697769034,1128⟩,⟨47564550197565768038561,1⟩),
(⟨7824586548909209272764632,1128⟩,⟨47527778216655535909203,1⟩),
(⟨7826453616183196092591408,1128⟩,⟨47491091388944956392696,1⟩),
(⟨7828317804400876843998782,1128⟩,⟨47454489386290564305468,1⟩),
(⟨7830179122427711157196716,1128⟩,⟨47417971882316501450637,1⟩),
(⟨7832037579088272574939038,1128⟩,⟨47381538552402293435906,1⟩),
(⟨7833893183166499580168664,1128⟩,⟨47345189073670729640727,1⟩),
(⟨7835745943405944700077066,1128⟩,⟨47308923124975845305610,1⟩),
(⟨7837595868510021704239058,1128⟩,⟨47272740386891004728193,1⟩),
(⟨7839442967142250914295244,1128⟩,⟨47236640541697084562356,1⟩),
(⟨7841287247926502642467500,1128⟩,⟨47200623273370756228111,1⟩),
(⟨7843128719447238776009098,1128⟩,⟨47164688267572866451361,1⟩),
(⟨7844967390249752524508522,1128⟩,⟨47128835211636914963777,1⟩),
(⟨7846803268840406346786460,1128⟩,⟨47093063794557628404101,1⟩),
(⟨7848636363686868073947662,1128⟩,⟨47057373706979629473088,1⟩),
(⟨7850466683218345244973898,1128⟩,⟨47021764641186200405027,1⟩),
(⟨7852294235825817671070782,1128⟩,⟨46986236291088139829437,1⟩),
(⟨7854119029862268244809958,1128⟩,⟨46950788352212712106998,1⟩),
(⟨7855941073642912009938940,1128⟩,⟨46915420521692688234128,1⟩),
(⟨7857760375445423507563646,1128⟩,⟨46880132498255477420836,1⟩),
(⟨7859576943510162414243424,1128⟩,⟨46844923982212348456580,1⟩),
(⟨7861390786040397487375346,1128⟩,⟨46809794675447739988784,1⟩),
(⟨7863201911202528833083042,1128⟩,⟨46774744281408658848546,1⟩),
(⟨7865010327126308511666230,1128⟩,⟨46739772505094165567734,1⟩),
(⟨7866816041905059495509576,1128⟩,⟨46704879053044946241270,1⟩),
(⟨7868619063595892994193954,1128⟩,⟨46670063633332969897868,1⟩),
(⟨7870419400219924161399610,1128⟩,⟨46635325955551230551816,1⟩),
(⟨7872217059762486198038738,1128⟩,⟨46600665730803573117641,1⟩),
(⟨7874012050173342865904954,1128⟩,⟨46566082671694602378572,1⟩),
(⟨7875804379366899425978970,1128⟩,⟨46531576492319674208742,1⟩),
(⟨7877594055222412015383132,1128⟩,⟨46497146908254968257929,1⟩),
(⟨7879381085584195476832718,1128⟩,⟨46462793636547641316411,1⟩),
(⟨7881165478261829654288936,1128⟩,⟨46428516395706060586157,1⟩),
(⟨7882947241030364168376902,1128⟩,⟨46394314905690116093160,1⟩),
(⟨7884726381630521684992564,1128⟩,⟨46360188887901611484110,1⟩),
(⟨7886502907768899690383942,1128⟩,⟨46326138065174732458985,1⟩),
(⟨7888276827118170785856108,1128⟩,⟨46292162161766592099362,1⟩),
(⟨7890048147317281515114038,1128⟩,⟨46258260903347852360355,1⟩),
(⟨7891816875971649737124456,1128⟩,⟨46224434016993421002155,1⟩),
(⟨7893583020653360557245994,1128⟩,⟨46190681231173223245061,1⟩),
(⟨7895346588901360829246654,1128⟩,⟨46157002275743047439703,1⟩),
(⟨7897107588221652240699178,1128⟩,⟨46123396881935464051937,1⟩),
(⟨7898866026087482994117440,1128⟩,⟨46089864782350817269487,1⟩),
(⟨7900621909939538096071572,1128⟩,⟨46056405710948288544986,1⟩),
(⟨7902375247186128266394956,1128⟩,⟨46023019403037031397500,1⟩),
(⟨7904126045203377479473854,1128⟩,⟨45989705595267376802000,1⟩),
(⟨7905874311335409149488572,1128⟩,⟨45956464025622108503481,1⟩),
(⟨7907620052894530971355516,1128⟩,⟨45923294433407807599669,1⟩),
(⟨7909363277161418429000648,1128⟩,⟨45890196559246265743270,1⟩),
(⟨7911103991385296982477664,1128⟩,⟨45857170145065966321800,1⟩),
(⟨7912842202784122945328370,1128⟩,⟨45824214934093632979901,1⟩),
(⟨7914577918544763063468302,1128⟩,⟨45791330670845844855899,1⟩),
(⟨7916311145823172806767040,1128⟩,⟨45758517101120717911139,1⟩),
(⟨7918041891744573384381224,1128⟩,⟨45725773971989651737248,1⟩),
(⟨7919770163403627494787178,1128⟩,⟨45693101031789141233132,1⟩),
(⟨7921495967864613821350968,1128⟩,⟨45660498030112652549959,1⟩),
(⟨7923219312161600284165384,1128⟩,⟨45627964717802562708870,1⟩),
(⟨7924940203298616058776476,1128⟩,⟨45595500846942162302458,1⟩),
(⟨7926658648249822372316682,1128⟩,⟨45563106170847720697385,1⟩),
(⟨7928374653959682087456898,1128⟩,⟨45530780444060613161651,1⟩),
(⟨7930088227343128084486658,1128⟩,⟨45498523422339509346214,1⟩),
(⟨7931799375285730451729448,1128⟩,⟨45466334862652622556660,1⟩),
(⟨7933508104643862494399106,1128⟩,⟨45434214523170019256642,1⟩),
(⟨7935214422244865571903492,1128⟩,⟨45402162163255988250681,1⟩),
(⟨7936918334887212773502880,1128⟩,⟨45370177543461468999793,1⟩),
(⟨7938619849340671442132834,1128⟩,⟨45338260425516538529142,1⟩),
(⟨7940318972346464556104974,1128⟩,⟨45306410572322956392639,1⟩),
(⟨7942015710617430978303406,1128⟩,⟨45274627747946767165028,1⟩),
(⟨7943710070838184582400418,1128⟩,⟨45242911717610959937570,1⟩),
(⟨7945402059665272265521634,1128⟩,⟨45211262247688184298915,1⟩),
(⟨7947091683727330856698622,1128⟩,⟨45179679105693522288220,1⟩),
(⟨7948778949625242930355542,1128⟩,⟨45148162060277315812897,1⟩),
(⟨7950463863932291533986660,1128⟩,⟨45116710881218049028708,1⟩),
(⟨7952146433194313839091624,1128⟩,⟨45085325339415285185152,1⟩),
(⟨7953826663929853724347990,1128⟩,⟨45054005206882657444280,1⟩),
(⟨7955504562630313299912598,1128⟩,⟨45022750256740913186173,1⟩),
(⟨7957180135760103381657510,1128⟩,⟨44991560263211011319396,1⟩),
(⟨7958853389756792924060750,1128⟩,⟨44960435001607272119732,1⟩),
(⟨7960524331031257420387738,1128⟩,⟨44929374248330579125428,1⟩),
(⟨7962192965967826278715934,1128⟩,⟨44898377780861632622099,1⟩),
(⟨7963859300924429182272584,1128⟩,⟨44867445377754254255213,1⟩),
(⟨7965523342232741442473940,1128⟩,⟨44836576818628742312902,1⟩),
(⟨7967185096198328352973590,1128⟩,⟨44805771884165277226509,1⟩),
(⟨7968844569100788552947634,1128⟩,⟨44775030356097376840969,1⟩),
(⟨7970501767193896407765678,1128⟩,⟨44744352017205401011720,1⟩),
(⟨7972156696705743415118244,1128⟩,⟨44713736651310105089372,1⟩),
(⟨7973809363838878644594280,1128⟩,⟨44683184043266241857886,1⟩),
(⟨7975459774770448218625816,1128⟩,⟨44652693978956211496443,1⟩),
(⟨7977107935652333842641368,1128⟩,⟨44622266245283759139574,1⟩),
(⟨7978753852611290392195028,1128⟩,⟨44591900630167719614476,1⟩),
(⟨7980397531749082564763982,1128⟩,⟨44561596922535808938730,1⟩),
(⟨7982038979142620603834500,1128⟩,⟨44531354912318462165866,1⟩),
(⟨7983678200844095102823728,1128⟩,⟨44501174390442717170426,1⟩),
(⟨7985315202881110896313318,1128⟩,⟨44471055148826143968328,1⟩),
(⟨7986949991256820046000006,1128⟩,⟨44440996980370819172413,1⟩),
(⟨7988582571950053928698430,1128⟩,⟨44410999678957345187121,1⟩),
(⟨7990212950915454433662032,1128⟩,⟨44381063039438913750253,1⟩),
(⟨7991841134083604276419490,1128⟩,⟨44351186857635413433708,1⟩),
(⟨7993467127361156436256434,1128⟩,⟨44321370930327580719033,1⟩),
(⟨7995090936630962724404982,1128⟩,⟨44291615055251194267466,1⟩),
(⟨7996712567752201489937494,1128⟩,⟨44261919031091312007991,1⟩),
(⟨7998332026560504470295168,1128⟩,⟨44232282657476550670689,1⟩),
(⟨7999949318868082793317488,1128⟩,⟨44202705734973407396441,1⟩),
(⟨8001564450463852137573816,1128⟩,⟨44173188065080623057683,1⟩),
(⟨8003177427113557057735552,1128⟩,⟨44143729450223586928624,1⟩),
(⟨8004788254559894481663820,1128⟩,⟨44114329693748782346906,1⟩),
(⟨8006396938522636385825920,1128⟩,⟨44084988599918273012278,1⟩),
(⟨8008003484698751655591934,1128⟩,⟨44055705973904229571382,1⟩),
(⟨8009607898762527136902354,1128⟩,⟨44026481621783496141248,1⟩),
(⟨8011210186365687885736914,1128⟩,⟨43997315350532196427532,1⟩),
(⟨8012810353137516621755846,1128⟩,⟨43968206968020379096958,1⟩),
(⟨8014408404684972392425138,1128⟩,⟨43939156283006702066788,1⟩),
(⟨8016004346592808453879660,1128⟩,⟨43910163105133155377510,1⟩),
(⟨8017598184423689374719884,1128⟩,⟨43881227244919822318179,1⟩),
(⟨8019189923718307368881040,1128⟩,⟨43852348513759678477170,1⟩),
(⟨8020779569995497863656990,1128⟩,⟨43823526723913428394289,1⟩),
(⟨8022367128752354308905144,1128⟩,⟨43794761688504379493393,1⟩),
(⟨8023952605464342233403498,1128⟩,⟨43766053221513352977815,1⟩),
(⟨8025536005585412554276054,1128⟩,⟨43737401137773631374028,2⟩),
(⟨8027117334548114145348792,1128⟩,⟨43708805252965942412047,1⟩),
(⟨8028696597763705670244654,1128⟩,⟨43680265383613478934134,1⟩),
(⟨8030273800622266685973078,1128⟩,⟨43651781347076954526376,1⟩),
(⟨8031848948492808022717008,1128⟩,⟨43623352961549694570695,1⟩),
(⟨8033422046723381445468436,1128⟩,⟨43594980046052762417811,1⟩),
(⟨8034993100641188603112096,1128⟩,⟨43566662420430120384569,1⟩),
(⟨8036562115552689270506132,1128⟩,⟨43538399905343825281959,1⟩),
(⟨8038129096743708889057972,1128⟩,⟨43510192322269258182989,1⟩),
(⟨8039694049479545411244224,1128⟩,⟨43482039493490388142401,1⟩),
(⟨8041256979005075454473670,1128⟩,⟨43453941242095069583018,1⟩),
(⟨8042817890544859769643994,1128⟩,⟨43425897391970373066263,1⟩),
(⟨8044376789303248029694296,1128⟩,⟨43397907767797949167122,1⟩),
(⟨8045933680464482943407858,1128⟩,⟨43369972195049425176526,1⟩),
(⟨8047488569192803699672216,1128⟩,⟨43342090499981834356804,1⟩),
(⟨8049041460632548747356780,1128⟩,⟨43314262509633077478492,1⟩),
(⟨8050592359908257915921962,1128⟩,⟨43286488051817416369398,1⟩),
(⟨8052141272124773881827804,1128⟩,⟨43258766955120999209416,1⟩),
(⟨8053688202367342985764788,1128⟩,⟨43231099048897417307129,1⟩),
(⟨8055233155701715405684604,1128⟩,⟨43203484163263293096774,1⟩),
(⟨8056776137174244690564052,1128⟩,⟨43175922129093899096649,1⟩),
(⟨8058317151811986659791344,1128⟩,⟨43148412778018807572503,1⟩),
(⟨8059856204622797673020492,1128⟩,⟨43120955942417570651920,1⟩),
(⟨8061393300595432275296300,1128⟩,⟨43093551455415430638094,1⟩),
(⟨8062928444699640222209758,1128⟩,⟨43066199150879060273837,1⟩),
(⟨8064461641886262889801584,1128⟩,⟨43038898863412332708980,1⟩),
(⟨8065992897087329073889416,1128⟩,⟨43011650428352120926703,1⟩),
(⟨8067522215216150183453366,1128⟩,⟨42984453681764126386646,1⟩),
(⟨8069049601167414832672910,1128⟩,⟨42957308460438736644933,1⟩),
(⟨8070575059817282836168254,1128⟩,⟨42930214601886911713515,1⟩),
(⟨8072098596023478611958624,1128⟩,⟨42903171944336098923504,1⟩),
(⟨8073620214625383996610408,1128⟩,⟨42876180326726176059349,1⟩),
(⟨8075139920444130477008672,1128⟩,⟨42849239588705422532947,1⟩),
(⟨8076657718282690843146610,1128⟩,⟨42822349570626518368923,1⟩),
(⟨8078173612925970266288896,1128⟩,⟨42795510113542570774480,1⟩),
(⟨8079687609140896806826722,1128⟩,⟨42768721059203168069342,1⟩),
(⟨8081199711676511356104570,1128⟩,⟨42741982250050460753427,1⟩)]
set_option maxRecDepth 100000 in
def tabC4 : List (Ball × Ball) := [
(⟨8082709925264057016461210,1128⟩,⟨42715293529215269491943,1⟩),
(⟨8084218254617067923690462,1128⟩,⟨42688654740513219799710,1⟩),
(⟨8085724704431457516090602,1128⟩,⟨42662065728440903208489,1⟩),
(⟨8087229279385606254234826,1128⟩,⟨42635526338172064703168,2⟩),
(⟨8088731984140448795559400,1128⟩,⟨42609036415553816214623,1⟩),
(⟨8090232823339560627830410,1128⟩,⟨42582595807102875959056,1⟩),
(⟨8091731801609244165514858,1128⟩,⟨42556204360001833415559,1⟩),
(⟨8093228923558614313046846,1128⟩,⟨42529861922095439735603,1⟩),
(⟨8094724193779683498945142,1128⟩,⟨42503568341886923380039,1⟩),
(⟨8096217616847446184704218,1128⟩,⟨42477323468534330781116,1⟩),
(⟨8097709197319962852346822,1128⟩,⟨42451127151846891828885,1⟩),
(⟨8099198939738443474492812,1128⟩,⟨42424979242281409983196,1⟩),
(⟨8100686848627330470765616,1128⟩,⟨42398879590938676814363,1⟩),
(⟨8102172928494381154324928,1128⟩,⟨42372828049559910777352,1⟩),
(⟨8103657183830749672281480,1128⟩,⟨42346824470523220026168,1⟩),
(⟨8105139619111068443717810,1128⟩,⟨42320868706840089076882,1⟩),
(⟨8106620238793529099006722,1128⟩,⟨42294960612151889129505,1⟩),
(⟨8108099047319962924087636,1128⟩,⟨42269100040726411860645,1⟩),
(⟨8109576049115920813329814,1128⟩,⟨42243286847454426500625,1⟩),
(⟨8111051248590752734580308,1128⟩,⟨42217520887846260010430,1⟩),
(⟨8112524650137686709963800,1128⟩,⟨42191802018028400175530,1⟩),
(⟨8113996258133907315971240,1128⟩,⟨42166130094740121435330,1⟩),
(⟨8115466076940633706343938,1128⟩,⟨42140504975330133268612,1⟩),
(⟨8116934110903197161229988,1128⟩,⟨42114926517753250956980,1⟩),
(⟨8118400364351118166060470,1128⟩,⟨42089394580567088549969,1⟩),
(⟨8119864841598183023563540,1128⟩,⟨42063909022928773857020,1⟩),
(⟨8121327546942520002305616,1128⟩,⟨42038469704591685293175,1⟩),
(⟨8122788484666675025120208,1128⟩,⟨42013076485902210406859,1⟩),
(⟨8124247659037686900756504,1128⟩,⟨41987729227796525919710,1⟩),
(⟨8125705074307162102051750,1130⟩,⟨41962427791797399109929,1⟩),
(⟨8127160734711349093903598,1128⟩,⟨41937172040011010372155,1⟩),
(⟨8128614644471212214290984,1128⟩,⟨41911961835123796788371,1⟩),
(⟨8130066807792505111564856,1130⟩,⟨41886797040399316545853,1⟩),
(⟨8131517228865843741202914,1128⟩,⟨41861677519675134039617,1⟩),
(⟨8132965911866778925195850,1130⟩,⟨41836603137359725498310,2⟩),
(⟨8134412860955868477205962,1130⟩,⟨41811573758429404973923,1⟩),
(⟨8135858080278748896612668,1130⟩,⟨41786589248425270537143,1⟩),
(⟨8137301573966206634533626,1128⟩,⟨41761649473450170521554,1⟩),
(⟨8138743346134248934884204,1130⟩,⟨41736754300165689661333,1⟩),
(⟨8140183400884174253512426,1128⟩,⟨41711903595789154968451,1⟩),
(⟨8141621742302642258421568,1128⟩,⟨41687097228090661196764,1⟩),
(⟨8143058374461743414067134,1128⟩,⟨41662335065390115741754,1⟩),
(⟨8144493301419068152690384,1128⟩,⟨41637616976554302826005,1⟩),
(⟨8145926527217775635625814,1130⟩,⟨41612942830993966821854,1⟩),
(⟨8147358055886662107495936,1130⟩,⟨41588312498660914563951,1⟩),
(⟨8148787891440228846182146,1130⟩,⟨41563725850045136505794,1⟩),
(⟨8150216037878749711437020,1128⟩,⟨41539182756171946575574,1⟩),
(⟨8151642499188338294979430,1128⟩,⟨41514683088599140587969,1⟩),
(⟨8153067279341014674890514,1130⟩,⟨41490226719414173069758,1⟩),
(⟨8154490382294771777105374,1128⟩,⟨41465813521231352358428,1⟩),
(⟨8155911811993641346772226,1130⟩,⟨41441443367189053834145,1⟩),
(⟨8157331572367759532228130,1128⟩,⟨41417116130946951146710,1⟩),
(⟨8158749667333432084317662,1130⟩,⟨41392831686683265300338,1⟩),
(⟨8160166100793199173758712,1132⟩,⟨41368589909092031460299,1⟩),
(⟨8161580876635899829237270,1132⟩,⟨41344390673380383346655,1⟩),
(⟨8162993998736735998891206,1132⟩,⟨41320233855265855081500,1⟩),
(⟨8164405470957336237821424,1128⟩,⟨41296119330973700357301,1⟩),
(⟨8165815297145819024246886,1132⟩,⟨41272046977234228795062,1⟩),
(⟨8167223481136855706899112,1132⟩,⟨41248016671280159362220,1⟩),
(⟨8168630026751733086230250,1128⟩,⟨41224028290843990721276,1⟩),
(⟨8170034937798415631988168,1128⟩,⟨41200081714155388381318,1⟩),
(⟨8171438218071607339690882,1132⟩,⟨41176176819938588525700,1⟩),
(⟨8172839871352813228512688,1132⟩,⟨41152313487409818390221,1⟩),
(⟨8174239901410400483073240,1132⟩,⟨41128491596274733067278,1⟩),
(⟨8175638311999659241601380,1128⟩,⟨41104711026725868612503,1⟩),
(⟨8177035106862863032924994,1128⟩,⟨41080971659440111331504,1⟩),
(⟨8178430289729328864718620,1132⟩,⟨41057273375576183125360,1⟩),
(⟨8179823864315476965420868,1128⟩,⟨41033616056772142774584,1⟩),
(⟨8181215834324890182214340,1132⟩,⟨41009999585142903042301,1⟩),
(⟨8182606203448373037441182,1132⟩,⟨40986423843277763478419,1⟩),
(⟨8183994975364010445808798,1132⟩,⟨40962888714237958807580,1⟩),
(⟨8185382153737226094720894,1132⟩,⟨40939394081554222784714,1⟩),
(⟨8186767742220840490050522,1132⟩,⟨40915939829224367402966,1⟩),
(⟨8188151744455128669653264,1132⟩,⟨40892525841710877339819,1⟩),
(⟨8189534164067877586899984,1128⟩,⟨40869152003938519528163,1⟩),
(⟨8190915004674443166490936,1128⟩,⟨40845818201291967740053,1⟩),
(⟨8192294269877807034794168,1132⟩,⟨40822524319613442071859,1⟩),
(⟨8193671963268632926934158,1132⟩,⟨40799270245200363220458,1⟩),
(⟨8195048088425322772837970,1132⟩,⟨40776055864803021441058,1⟩),
(⟨8196422648914072464429488,1132⟩,⟨40752881065622260078180,1⟩),
(⟨8197795648288927306144210,1132⟩,⟨40729745735307173562252,1⟩),
(⟨8199167090091837150920280,1130⟩,⟨40706649761952819765168,1⟩),
(⟨8200536977852711223804058,1130⟩,⟨40683593034097946609096,1⟩),
(⟨8201905315089472635291786,1130⟩,⟨40660575440722732823686,1⟩),
(⟨8203272105308112586511918,1130⟩,⟨40637596871246542747750,1⟩),
(⟨8204637352002744268336234,1130⟩,⟨40614657215525695072336,1⟩),
(⟨8206001058655656456491266,1130⟩,⟨40591756363851245423016,1⟩),
(⟨8207363228737366804725256,1132⟩,⟨40568894206946782680042,1⟩),
(⟨8208723865706674838069582,1130⟩,⟨40546070635966238935920,1⟩),
(⟨8210082973010714648217790,1132⟩,⟨40523285542491712990751,1⟩),
(⟨8211440554085007293029140,1130⟩,⟨40500538818531307286564,1⟩),
(⟨8212796612353512902148060,1130⟩,⟨40477830356516978182686,1⟩),
(⟨8214151151228682490715196,1132⟩,⟨40455160049302399475000,1⟩),
(⟨8215504174111509483130234,1132⟩,⟨40432527790160839062790,1⟩),
(⟨8216855684391580948811424,1132⟩,⟨40409933472783048667649,1⟩),
(⟨8218205685447128551881442,1130⟩,⟨40387376991275166509740,1⟩),
(⟨8219554180645079216694188,1132⟩,⟨40364858240156632847492,1⟩),
(⟨8220901173341105511102198,1132⟩,⟨40342377114358118287594,1⟩),
(⟨8222246666879675749349630,1132⟩,⟨40319933509219464772931,1⟩),
(⟨8223590664594103816460798,1130⟩,⟨40297527320487639156872,1⟩),
(⟨8224933169806598715980232,1130⟩,⟨40275158444314699273079,1⟩),
(⟨8226274185828313842905236,1132⟩,⟨40252826777255772410780,1⟩),
(⟨8227613715959395983638112,1132⟩,⟨40230532216267046106170,1⟩),
(⟨8228951763489034044770764,1130⟩,⟨40208274658703771161364,1⟩),
(⟨8230288331695507512500542,1130⟩,⟨40186054002318276803065,1⟩),
(⟨8231623423846234644462160,1130⟩,⟨40163870145257997893806,1⟩),
(⟨8232957043197820395746768,1130⟩,⟨40141722986063514109392,1⟩),
(⟨8234289192996104080865770,1130⟩,⟨40119612423666600996845,1⟩),
(⟨8235619876476206773403070,1132⟩,⟨40097538357388292827865,1⟩),
(⟨8236949096862578445086402,1130⟩,⟨40075500686936957163555,1⟩),
(⟨8238276857369044845994790,1130⟩,⟨40053499312406381046806,1⟩),
(⟨8239603161198854127606292,1132⟩,⟨40031534134273868739449,1⟩),
(⟨8240928011544723210376674,1132⟩,⟨40009605053398350921975,1⟩),
(⟨8242251411588883897527306,1132⟩,⟨39987711971018505274262,1⟩),
(⟨8243573364503128736707090,1130⟩,⟨39965854788750888356454,1⟩),
(⟨8244893873448856631181008,1132⟩,⟨39944033408588078709782,1⟩),
(⟨8246212941577118202184934,1132⟩,⟨39922247732896831097762,1⟩),
(⟨8247530572028660904074042,1132⟩,⟨39900497664416241808882,1⟩),
(⟨8248846767933973893879616,1132⟩,⟨39878783106255924942517,1⟩),
(⟨8250161532413332656876792,1130⟩,⟨39857103961894199600443,1⟩),
(⟨8251474868576843389753674,1132⟩,⟨39835460135176287906974,1⟩),
(⟨8252786779524487142960060,1130⟩,⟨39813851530312523781355,1⟩),
(⟨8254097268346163723802102,1132⟩,⟨39792278051876572386666,1⟩),
(⟨8255406338121735361837344,1130⟩,⟨39770739604803660180124,1⟩),
(⟨8256713991921070138112816,1132⟩,⟨39749236094388815490252,1⟩),
(⟨8258020232804085179777148,1130⟩,⟨39727767426285119547011,1⟩),
(⟨8259325063820789621586218,1132⟩,⟨39706333506501967891581,1⟩),
(⟨8260628488011327335810202,1132⟩,⟨39684934241403342093063,1⟩),
(⟨8261930508406019432038702,1132⟩,⟨39663569537706091699972,1⟩),
(⟨8263231128025406528369242,1130⟩,⟨39642239302478226354968,1⟩),
(⟨8264530349880290795453328,1132⟩,⟨39620943443137218001847,1⟩),
(⟨8265828176971777774863058,1130⟩,⟨39599681867448313114392,1⟩),
(⟨8267124612291317973230474,1132⟩,⟨39578454483522854877230,1⟩),
(⟨8268419658820748233600864,1130⟩,⟨39557261199816615249447,1⟩),
(⟨8269713319532332885430296,1130⟩,⟨39536101925128136842201,1⟩),
(⟨8271005597388804674647212,1132⟩,⟨39514976568597084542197,1⟩),
(⟨8272296495343405475187180,1132⟩,⟨39493885039702606813375,1⟩),
(⟨8273586016339926783399256,1130⟩,⟨39472827248261706609736,1⟩),
(⟨8274874163312749996712290,1132⟩,⟨39451803104427621832757,1⟩),
(⟨8276160939186886477938726,1132⟩,⟨39430812518688215267381,1⟩),
(⟨8277446346878017406583694,1132⟩,⟨39409855401864373931077,1⟩),
(⟨8278730389292533418516588,1130⟩,⟨39388931665108417771019,1⟩),
(⟨8280013069327574035352532,1130⟩,⟨39368041219902517644919,1⟩),
(⟨8281294389871066884880936,1132⟩,⟨39347183978057122521579,1⟩),
(⟨8282574353801766713868652,1130⟩,⟨39326359851709395837724,1⟩),
(⟨8283852963989294194555172,1130⟩,⟨39305568753321660948191,1⟩),
(⟨8285130223294174526147770,1130⟩,⟨39284810595679855607046,1⟩),
(⟨8286406134567875832614672,1132⟩,⟨39264085291891995417679,1⟩),
(⟨8287680700652847358064900,1130⟩,⟨39243392755386646190439,1⟩),
(⟨8288953924382557460993850,1130⟩,⟨39222732899911405146854,1⟩),
(⟨8290225808581531408664132,1130⟩,⟨39202105639531390909933,1⟩),
(⟨8291496356065388972882242,1132⟩,⟨39181510888627742220564,1⟩),
(⟨8292765569640881828421836,1132⟩,⟨39160948561896125320469,1⟩),
(⟨8294033452105930755335656,1132⟩,⟨39140418574345249942652,1⟩),
(⟨8295300006249662646388868,1132⟩,⟨39119920841295393850736,1⟩),
(⟨8296565234852447320837374,1132⟩,⟨39099455278376935869056,1⟩),
(⟨8297829140685934145766108,1132⟩,⟨39079021801528897345816,1⟩),
(⟨8299091726513088466192960,1132⟩,⟨39058620326997491992084,1⟩),
(⟨8300352995088227845135678,1130⟩,⟨39038250771334684039827,1⟩),
(⟨8301612949157058114829820,1132⟩,⟨39017913051396754662666,1⟩),
(⟨8302871591456709240277694,1132⟩,⟨38997607084342876603425,1⟩),
(⟨8304128924715770996299232,1132⟩,⟨38977332787633696953022,1⟩),
(⟨8305384951654328459247440,1132⟩,⟨38957090079029928025675,1⟩),
(⟨8306639674983997314542578,1130⟩,⟨38936878876590946275791,1⟩),
(⟨8307893097407958981170786,1130⟩,⟨38916699098673399202392,1⟩),
(⟨8309145221620995554284648,1130⟩,⟨38896550663929820187288,1⟩),
(⟨8310396050309524567034914,1132⟩,⟨38876433491307251213674,1⟩),
(⟨8311645586151633572754412,1130⟩,⟨38856347500045873412206,1⟩),
(⟨8312893831817114548607096,1132⟩,⟨38836292609677645382048,1⟩),
(⟨8314140789967498121807108,1130⟩,⟨38816268740024949234775,1⟩),
(⟨8315386463256087619504934,1130⟩,⟨38796275811199244309407,1⟩),
(⟨8316630854327992943429464,1132⟩,⟨38776313743599728507285,1⟩),
(⟨8317873965820164270367344,1132⟩,⟨38756382457912007195850,1⟩),
(⟨8319115800361425579552960,1130⟩,⟨38736481875106769630819,1⟩),
(⟨8320356360572508008034772,1130⟩,⟨38716611916438472846609,1⟩),
(⟨8321595649066083035076108,1130⟩,⟨38696772503444032965266,1⟩),
(⟨8322833668446795496640800,1132⟩,⟨38676963557941523874528,1⟩),
(⟨8324070421311296431006726,1132⟩,⟨38657185002028883226042,1⟩),
(⟨8325305910248275756542706,1132⟩,⟨38637436758082625705098,1⟩),
(⟨8326540137838494782676858,1132⟩,⟨38617718748756563523668,1⟩),
(⟨8327773106654818555077116,1130⟩,⟨38598030896980534088854,1⟩),
(⟨8329004819262248036057532,1130⟩,⟨38578373125959134799244,1⟩),
(⟨8330235278217952121216400,1132⟩,⟨38558745359170464922042,1⟩),
(⟨8331464486071299493305562,1130⟩,⟨38539147520364874504169,1⟩),
(⟨8332692445363890314322574,1132⟩,⟨38519579533563720270918,1⟩),
(⟨8333919158629587756811002,1130⟩,⟨38500041323058128466089,1⟩),
(⟨8335144628394549375346578,1130⟩,⟨38480532813407764587867,1⟩),
(⟨8336368857177258319180260,1130⟩,⟨38461053929439609975072,1⟩),
(⟨8337591847488554387002472,1132⟩,⟨38441604596246745198755,1⟩),
(⟨8338813601831664924785722,1130⟩,⟨38422184739187140214427,1⟩),
(⟨8340034122702235567656210,1132⟩,⟨38402794283882451230587,1⟩),
(⟨8341253412588360826738268,1132⟩,⟨38383433156216824249515,1⟩),
(⟨8342471473970614521908842,1132⟩,⟨38364101282335705236657,1⟩),
(⟨8343688309322080061392562,1132⟩,⟨38344798588644656875231,1⟩),
(⟨8344903921108380569121480,1132⟩,⟨38325525001808181863032,1⟩),
(⟨8346118311787708860776998,1132⟩,⟨38306280448748552708735,1⟩),
(⟨8347331483810857269425096,1130⟩,⟨38287064856644647985298,1⟩),
(⟨8348543439621247321649550,1130⟩,⟨38267878152930794998410,1⟩),
(⟨8349754181654959265081486,1132⟩,⟨38248720265295618828236,1⟩),
(⟨8350963712340761448217380,1130⟩,⟨38229591121680897703005,1⟩)]
set_option maxRecDepth 100000 in
def tabC5 : List (Ball × Ball) := [
(⟨8352172034100139553411320,1132⟩,⟨38210490650280424663339,1⟩),
(⟨8353379149347325683921100,1132⟩,⟨38191418779538875476490,1⟩),
(⟨8354585060489327305881740,1130⟩,⟨38172375438150682759964,1⟩),
(⟨8355789769925956046073770,1132⟩,⟨38153360555058916274350,1⟩),
(⟨8356993280049856346347632,1130⟩,⟨38134374059454169345410,1⟩),
(⟨8358195593246533975559632,1130⟩,⟨38115415880773451375843,1⟩),
(⟨8359396711894384399868708,1132⟩,⟨38096485948699086407392,1⟩),
(⟨8360596638364721012237674,1130⟩,⟨38077584193157617694277,1⟩),
(⟨8361795375021803221976530,1132⟩,⟨38058710544318718249209,1⟩),
(⟨8362992924222864405159654,1130⟩,⟨38039864932594107323554,1⟩),
(⟨8364189288318139716743012,1132⟩,⟨38021047288636472783465,1⟩),
(⟨8365384469650893765201708,1132⟩,⟨38002257543338399344125,1⟩),
(⟨8366578470557448150502640,1130⟩,⟨37983495627831302624484,1⟩),
(⟨8367771293367208866221190,1132⟩,⟨37964761473484368985180,1⟩),
(⟨8368962940402693566605620,1132⟩,⟨37946055011903501112599,1⟩),
(⟨8370153413979558699386972,1130⟩,⟨37927376174930269312301,1⟩),
(⟨8371342716406626505126994,1130⟩,⟨37908724894640868475311,1⟩),
(⟨8372530849985911883891024,1130⟩,⟨37890101103345080681050,1⟩),
(⟨8373717817012649130027572,1132⟩,⟨37871504733585243400937,1⟩),
(⟨8374903619775318535830620,1132⟩,⟨37852935718135223266963,1⟩),
(⟨8376088260555672864855718,1130⟩,⟨37834393989999395369804,1⟩),
(⟨8377271741628763695655366,1130⟩,⟨37815879482411628051291,1⟩),
(⟨8378454065262967636694164,1130⟩,⟨37797392128834273156326,1⟩),
(⟨8379635233720012413198840,1241⟩,⟨37778931862957161709568,2⟩),
(⟨8380815249255002826693118,1241⟩,⟨37760498618696604982489,1⟩),
(⟨8381994114116446587962516,1241⟩,⟨37742092330194400916647,1⟩),
(⟨8383171830546280024188638,1241⟩,⟨37723712931816845869252,1⟩),
(⟨8384348400779893660987958,1241⟩,⟨37705360358153751647376,1⟩),
(⟨8385523827046157680084708,1241⟩,⟨37687034544017467797392,1⟩),
(⟨8386698111567447253342800,1241⟩,⟨37668735424441909116460,1⟩),
(⟨8387871256559667753876574,1241⟩,⟨37650462934681588353143,1⟩),
(⟨8389043264232279844955500,1241⟩,⟨37632217010210654064445,1⟩),
(⟨8390214136788324447412814,1241⟩,⟨37613997586721933596839,1⟩),
(⟨8391383876424447586263648,1241⟩,⟨37595804600125981159039,1⟩),
(⟨8392552485330925117233018,1241⟩,⟨37577637986550130954559,1⟩),
(⟨8393719965691687333889686,1241⟩,⟨37559497682337555342284,1⟩),
(⟨8394886319684343456076910,1241⟩,⟨37541383624046327993544,1⟩),
(⟨8396051549480206000326628,1241⟩,⟨37523295748448492014382,1⟩),
(⟨8397215657244315032938882,1241⟩,⟨37505233992529133001961,1⟩),
(⟨8398378645135462306403788,1241⟩,⟨37487198293485457004248,1⟩),
(⟨8399540515306215279838706,1241⟩,⟨37469188588725873352372,1⟩),
(⟨8400701269902941024108786,1241⟩,⟨37451204815869082335225,1⟩),
(⟨8401860911065830012294664,1241⟩,⟨37433246912743167686155,1⟩),
(⟨8403019440928919796166426,1241⟩,⟨37415314817384693851749,1⟩),
(⟨8404176861620118569318766,1241⟩,⟨37397408468037808012987,1⟩),
(⟨8405333175261228617617724,1241⟩,⟨37379527803153346829203,1⟩),
(⟨8406488383967969657605094,1241⟩,⟨37361672761387947875531,1⟩),
(⟨8407642489850002063502320,1241⟩,⟨37343843281603165744738,1⟩),
(⟨8408795495010949983451268,1241⟩,⟨37326039302864592784500,1⟩),
(⟨8409947401548424345625230,1241⟩,⟨37308260764440984441453,1⟩),
(⟨8411098211554045754839070,1241⟩,⟨37290507605803389183499,1⟩),
(⟨8412247927113467280283404,1241⟩,⟨37272779766624282972080,1⟩),
(⟨8413396550306397135003438,1241⟩,⟨37255077186776708256330,1⟩),
(⟨8414544083206621247739066,1241⟩,⟨37237399806333417461203,1⟩),
(⟨8415690527882025727738622,1241⟩,⟨37219747565566020941897,1⟩),
(⟨8416835886394619223154734,1241⟩,⟨37202120404944139377057,1⟩),
(⟨8417980160800555173626590,1241⟩,⟨37184518265134560573474,1⟩),
(⟨8419123353150153957649006,1241⟩,⟨37166941087000400655153,1⟩),
(⟨8420265465487924935324714,1241⟩,⟨37149388811600269609852,1⟩),
(⟨8421406499852588387092236,1241⟩,⟨37131861380187441166341,1⟩),
(⟨8422546458277097349017976,1241⟩,⟨37114358734209026975870,1⟩),
(⟨8423685342788659345237162,1241⟩,⟨37096880815305155071477,1⟩),
(⟨8424823155408758018124362,1241⟩,⟨37079427565308152578976,1⟩),
(⟨8425959898153174656770718,1241⟩,⟨37061998926241732653655,1⟩),
(⟨8427095573032009624340932,1241⟩,⟨37044594840320185616868,1⟩),
(⟨8428230182049703684879526,1241⟩,⟨37027215249947574266929,1⟩),
(⟨8429363727205059230132024,1241⟩,⟨37009860097716933338849,1⟩),
(⟨8430496210491261406943034,1241⟩,⟨36992529326409473087686,1⟩),
(⟨8431627633895899145789532,1241⟩,⟨36975222878993786970402,1⟩),
(⟨8432757999400986091004014,1241⟩,⟨36957940698625063401338,1⟩),
(⟨8433887308982981433238470,1241⟩,⟨36940682728644301556585,1⟩),
(⟨8435015564612810644716650,1241⟩,⟨36923448912577531202677,1⟩),
(⟨8436142768255886117818444,1241⟩,⟨36906239194135036525233,1⟩),
(⟨8437268921872127707536670,1241⟩,⟨36889053517210583933335,1⟩),
(⟨8438394027415983178343058,1241⟩,⟨36871891825880653815590,1⟩),
(⟨8439518086836448555996686,1241⟩,⟨36854754064403676224009,1⟩),
(⟨8440641102077088384824712,1241⟩,⟨36837640177219270461980,1⟩),
(⟨8441763075076055891001776,1241⟩,⟨36820550108947488552799,1⟩),
(⟨8442884007766113052350970,1241⟩,⟨36803483804388062565369,1⟩),
(⟨8444003902074650575186042,1241⟩,⟨36786441208519655773853,1⟩),
(⟨8445122759923707778710946,1241⟩,⟨36769422266499117628225,1⟩),
(⟨8446240583229992387489616,1241⟩,⟨36752426923660742512806,1⟩),
(⟨8447357373904900232495564,1241⟩,⟨36735455125515532270059,1⟩),
(⟨8448473133854534861247442,1241⟩,⟨36718506817750462467059,1⟩),
(⟨8449587864979727057533678,1241⟩,⟨36701581946227752382202,1⟩),
(⟨8450701569176054271225790,1241⟩,⟨36684680456984138689886,1⟩),
(⟨8451814248333859958677046,1241⟩,⟨36667802296230152821054,1⟩),
(⟨8452925904338272834199638,1241⟩,⟨36650947410349401977622,1⟩),
(⟨8454036539069226033110636,1241⟩,⟨36634115745897853778975,1⟩),
(⟨8455146154401476186833694,1241⟩,⟨36617307249603124518887,1⟩),
(⟨8456254752204622410540334,1241⟩,⟨36600521868363771011330,1⟩),
(⟨8457362334343125203811644,1241⟩,⟨36583759549248586003807,1⟩),
(⟨8458468902676325264798042,1241⟩,⟨36567020239495897136998,1⟩),
(⟨8459574459058462218351782,1241⟩,⟨36550303886512869429640,1⟩),
(⟨8460679005338693258603730,1241⟩,⟨36533610437874811267703,1⟩),
(⟨8461782543361111706453066,1241⟩,⟨36516939841324483877082,1⟩),
(⟨8462885074964765482435454,1241⟩,⟨36500292044771414259159,1⟩),
(⟨8463986601983675495432336,1241⟩,⟨36483666996291211568729,1⟩),
(⟨8465087126246853947681020,1241⟩,⟨36467064644124886913923,1⟩),
(⟨8466186649578322556542300,1241⟩,⟨36450484936678176557908,1⟩),
(⟨8467285173797130693479426,1241⟩,⟨36433927822520868502273,1⟩),
(⟨8468382700717373440699474,1241⟩,⟨36417393250386132432149,1⟩),
(⟨8469479232148209565905110,1241⟩,⟨36400881169169853003255,1⟩),
(⟨8470574769893879415602034,1241⟩,⟨36384391527929966451172,1⟩),
(⟨8471669315753722727404588,1241⟩,⟨36367924275885800503325,1⟩),
(⟨8472762871522196361779096,1241⟩,⟨36351479362417417574228,1⟩),
(⟨8473855438988891953661784,1241⟩,⟨36335056737064961224739,1⟩),
(⟨8474947019938553484385420,1241⟩,⟨36318656349528005866146,1⟩),
(⟨8476037616151094774346004,1241⟩,⟨36302278149664909690078,1⟩),
(⟨8477127229401616896838058,1241⟩,⟨36285922087492170805347,1⟩),
(⟨8478215861460425513484574,1241⟩,⟨36269588113183786562938,1⟩),
(⟨8479303514093048131684734,1241⟩,⟨36253276177070616050532,1⟩),
(⟨8480390189060251284500086,1241⟩,⟨36236986229639745738023,1⟩),
(⟨8481475888118057633397010,1241⟩,⟨36220718221533858255658,1⟩),
(⟨8482560613017762994260868,1241⟩,⟨36204472103550604286519,1⟩),
(⟨8483644365505953287094488,1241⟩,⟨36188247826641977555219,1⟩),
(⟨8484727147324521409811136,1241⟩,⟨36172045341913692894780,1⟩),
(⟨8485808960210684036529470,1241⟩,⟨36155864600624567373791,1⟩),
(⟨8486889805896998340775542,1241⟩,⟨36139705554185904466076,1⟩),
(⟨8487969686111378643994250,1241⟩,⟨36123568154160881245202,1⟩),
(⟨8489048602577112989770210,1241⟩,⟨36107452352263938586289,1⟩),
(⟨8490126557012879644155540,1241⟩,⟨36091358100360174357687,1⟩),
(⟨8491203551132763522499444,1241⟩,⟨36075285350464739585225,1⟩),
(⟨8492279586646272543172206,1241⟩,⟨36059234054742237571829,1⟩),
(⟨8493354665258353908573602,1241⟩,⟨36043204165506125955424,1⟩),
(⟨8494428788669410313813382,1241⟩,⟨36027195635218121688169,1⟩),
(⟨8495501958575316083449078,1241⟩,⟨36011208416487608920164,1⟩),
(⟨8496574176667433236663972,1241⟩,⟨35995242462071049770888,1⟩),
(⟨8497645444632627481265700,1241⟩,⟨35979297724871397971735,1⟩),
(⟨8498715764153284136883568,1241⟩,⟨35963374157937515363149,1⟩),
(⟨8499785136907323987740398,1241⟩,⟨35947471714463591229916,1⟩),
(⟨8500853564568219065372340,1241⟩,⟨35931590347788564458346,1⟩),
(⟨8501921048805008361667718,1241⟩,⟨35915730011395548499124,1⟩),
(⟨8502987591282313472593898,1241⟩,⟨35899890658911259119769,1⟩),
(⟨8504053193660354172978576,1241⟩,⟨35884072244105444930704,1⟩),
(⟨8505117857594963922709954,1241⟩,⟨35868274720890320669067,1⟩),
(⟨8506181584737605304717714,1241⟩,⟨35852498043320003224505,1⟩),
(⟨8507244376735385395094798,1241⟩,⟨35836742165589950391269,1⟩),
(⟨8508306235231071065717454,1241⟩,⟨35821007042036402331063,1⟩),
(⟨8509367161863104219719092,1241⟩,⟨35805292627135825731179,1⟩),
(⟨8510427158265616960171154,1241⟩,⟨35789598875504360642560,1⟩),
(⟨8511486226068446692322064,1241⟩,⟨35773925741897269982544,1⟩),
(⟨8512544366897151159743198,1241⟩,⟨35758273181208391687116,1⟩),
(⟨8513601582373023414728712,1241⟩,⟨35742641148469593497628,1⟩),
(⟨8514657874113106723293810,1241⟩,⟨35727029598850230367014,1⟩),
(⟨8515713243730209405114110,1241⟩,⟨35711438487656604470648,1⟩),
(⟨8516767692832919608746506,1241⟩,⟨35695867770331427807075,1⟩),
(⟨8517821223025620022469986,1241⟩,⟨35680317402453287373959,1⟩),
(⟨8518873835908502521082706,1241⟩,⟨35664787339736112904662,1⟩),
(⟨8519925533077582748989596,1241⟩,⟨35649277538028647150984,1⟩),
(⟨8520976316124714639912782,1241⟩,⟨35633787953313918697690,1⟩),
(⟨8522026186637604873555064,1241⟩,⟨35618318541708717294522,1⟩),
(⟨8523075146199827269544608,1241⟩,⟨35602869259463071691508,1⟩),
(⟨8524123196390837118987188,1241⟩,⟨35587440062959729963465,1⟩),
(⟨8525170338785985453950148,1241⟩,⟨35572030908713642309688,1⟩),
(⟨8526216574956533255200440,1241⟩,⟨35556641753371446314887,1⟩),
(⟨8527261906469665598517006,1241⟩,⟨35541272553710954657572,1⟩),
(⟨8528306334888505739896026,1241⟩,⟨35525923266640645252111,1⟩),
(⟨8529349861772129139965386,1241⟩,⟨35510593849199153810841,1⟩),
(⟨8530392488675577427923008,1241⟩,⟨35495284258554768812641,1⟩),
(⟨8531434217149872305311722,1241⟩,⟨35479994452004928864513,1⟩),
(⟨8532475048742029389941430,1241⟩,⟨35464724386975722442767,1⟩),
(⟨8533514984995072000267478,1241⟩,⟨35449474021021390000520,1⟩),
(⟨8534554027448044880532354,1241⟩,⟨35434243311823828428276,1⟩),
(⟨8535592177636027866975858,1241⟩,⟨35419032217192097854477,1⟩),
(⟨8536629437090149495417156,1241⟩,⟨35403840695061930772953,1⟩),
(⟨8537665807337600550510270,1241⟩,⟨35388668703495243484335,1⟩),
(⟨8538701289901647556972756,1241⟩,⟨35373516200679649838521,1⟩),
(⟨8539735886301646213085532,1241⟩,⟨35358383144927977265426,1⟩),
(⟨8540769598053054766760018,1241⟩,⟨35343269494677785081282,1⟩),
(⟨8541802426667447334466992,1241⟩,⟨35328175208490885057858,1⟩),
(⟨8542834373652527163319800,1241⟩,⟨35313100245052864242058,1⟩),
(⟨8543865440512139836602836,1241⟩,⟨35298044563172610013400,1⟩),
(⟨8544895628746286423034424,1241⟩,⟨35283008121781837367014,1⟩),
(⟨8545924939851136570051532,1241⟩,⟨35267990879934618409822,1⟩),
(⟨8546953375319041541402100,1241⟩,⟨35252992796806914057667,1⟩),
(⟨8547980936638547199328938,1241⟩,⟨35238013831696107921249,1⟩),
(⟨8549007625294406931627540,1241⟩,⟨35223053944020542368768,1⟩),
(⟨8550033442767594523858546,1241⟩,⟨35208113093319056753290,1⟩),
(⟨8551058390535316976993740,1241⟩,⟨35193191239250527792887,1⟩),
(⟨8552082470071027270772994,1241⟩,⟨35178288341593412091727,1⟩),
(⟨8553105682844437073047814,1241⟩,⟨35163404360245290790311,1⟩),
(⟨8554128030321529395385618,1241⟩,⟨35148539255222416333178,1⟩),
(⟨8555149513964571195207080,1241⟩,⟨35133692986659261342435,1⟩),
(⟨8556170135232125924727472,1241⟩,⟨35118865514808069585568,1⟩),
(⟨8557189895579066026971198,1241⟩,⟨35104056800038409026054,1⟩),
(⟨8558208796456585379127146,1241⟩,⟨35089266802836726945355,1⟩),
(⟨8559226839312211683510964,1241⟩,⟨35074495483805907124974,1⟩),
(⟨8560244025589818806398752,1241⟩,⟨35059742803664829077298,1⟩),
(⟨8561260356729639064995052,1241⟩,⟨35045008723247929314038,1⟩),
(⟨8562275834168275462796678,1241⟩,⟨35030293203504764641139,1⟩),
(⟨8563290459338713873612062,1241⟩,⟨35015596205499577469121,1⟩),
(⟨8564304233670335174494586,1241⟩,⟨35000917690410863127851,1⟩),
(⟨8565317158588927327846726,1241⟩,⟨34986257619530939174837,1⟩),
(⟨8566329235516697412950182,1241⟩,⟨34971615954265516686209,1⟩),
(⟨8567340465872283607176010,1241⟩,⟨34956992656133273519590,1⟩),
(⟨8568350851070767117126948,1241⟩,⟨34942387686765429538168,1⟩),
(⟨8569360392523684059962848,1241⟩,⟨34927801007905323785304,1⟩),
(⟨8570369091639037295158618,1241⟩,⟨34913232581407993599124,1⟩),
(⟨8571376949821308206942622,1241⟩,⟨34898682369239755656556,1⟩)]
set_option maxRecDepth 100000 in
def tabC6 : List (Ball × Ball) := [
(⟨8572383968471468437661974,1241⟩,⟨34884150333477788936399,1⟩),
(⟨8573390148986991572319866,1241⟩,⟨34869636436309719591016,1⟩),
(⟨8574395492761864774528518,1241⟩,⟨34855140640033207716352,1⟩),
(⟨8575400001186600374119932,1241⟩,⟨34840662907055536010028,1⟩),
(⟨8576403675648247406655382,1241⟩,⟨34826203199893200307310,1⟩),
(⟨8577406517530403105072880,1241⟩,⟨34811761481171501984846,1⟩),
(⟨8578408528213224343710756,1241⟩,⟨34797337713624142222102,1⟩),
(⟨8579409709073439034943982,1241⟩,⟨34782931860092818110496,1⟩),
(⟨8580410061484357478668464,1241⟩,⟨34768543883526820600305,1⟩),
(⟨8581409586815883664867218,1241⟩,⟨34754173746982634275459,1⟩),
(⟨8582408286434526529491058,1241⟩,⟨34739821413623538946415,1⟩),
(⟨8583406161703411163884894,1241⟩,⟨34725486846719213051360,1⟩),
(⟨8584403213982289977989626,1241⟩,⟨34711170009645338856046,1⟩),
(⟨8585399444627553817548056,1241⟩,⟨34696870865883209442627,1⟩),
(⟨8586394854992243035542270,1241⟩,⟨34682589379019337477925,1⟩),
(⟨8587389446426058518088114,1241⟩,⟨34668325512745065751616,1⟩),
(⟨8588383220275372665011658,1241⟩,⟨34654079230856179474869,1⟩),
(⟨8589376177883240325330862,1241⟩,⟨34639850497252520330055,1⟩),
(⟨8590368320589409687864454,1241⟩,⟨34625639275937602262177,1⟩),
(⟨8591359649730333127188918,1241⟩,⟨34611445531018229002749,1⟩),
(⟨8592350166639178005162982,1241⟩,⟨34597269226704113316884,1⟩),
(⟨8593339872645837428237946,1241⟩,⟨34583110327307497964441,1⟩),
(⟨8594328769076940960770788,1241⟩,⟨34568968797242778366105,1⟩),
(⟨8595316857255865294555864,1241⟩,⟨34554844601026126965356,1⟩),
(⟨8596304138502744874789662,1241⟩,⟨34540737703275119277319,1⟩),
(⟨8597290614134482482682008,1241⟩,⟨34526648068708361615543,1⟩),
(⟨8598276285464759774925686,1241⟩,⟨34512575662145120487841,1⟩),
(⟨8599261153804047780235502,1241⟩,⟨34498520448504953652329,1⟩),
(⟨8600245220459617353166258,1241⟩,⟨34484482392807342824899,1⟩),
(⟨8601228486735549585418364,1241⟩,⟨34470461460171328029387,1⟩),
(⟨8602210953932746174838156,1241⟩,⟨34456457615815143581768,1⟩),
(⟨8603192623348939752319170,1241⟩,⟨34442470825055855699752,1⟩),
(⟨8604173496278704166809298,1241⟩,⟨34428501053309001729205,1⟩),
(⟨8605153574013464728627536,1241⟩,⟨34414548266088230978888,1⟩),
(⟨8606132857841508411293070,1241⟩,⟨34400612429004947155040,1⟩),
(⟨8607111349047994012068044,1241⟩,⟨34386693507767952387389,1⟩),
(⟨8608089048914962271414484,1241⟩,⟨34372791468183092838232,1⟩),
(⟨8609065958721345951564444,1241⟩,⟨34358906276152905886265,1⟩),
(⟨8610042079742979874401592,1241⟩,⟨34345037897676268876910,1⟩),
(⟨8611017413252610918851070,1241⟩,⟨34331186298848049430906,1⟩),
(⟨8611991960519907977973554,1241⟩,⟨34317351445858757303027,1⟩),
(⟨8612965722811471875958264,1241⟩,⟨34303533304994197782790,1⟩),
(⟨8613938701390845245208488,1241⟩,⟨34289731842635126629102,1⟩),
(⟨8614910897518522363712300,1241⟩,⟨34275947025256906530818,1⟩),
(⟨8615882312451958952889806,1241⟩,⟨34262178819429165085257,1⟩),
(⟨8616852947445581936107466,1241⟩,⟨34248427191815454286741,1⟩),
(⟨8617822803750799158048688,1241⟩,⟨34234692109172911517290,1⟩),
(⟨8618791882616009065129038,1241⟩,⟨34220973538351922031652,1⟩),
(⟨8619760185286610347143244,1241⟩,⟨34207271446295782928881,1⟩),
(⟨8620727713005011540330184,1241⟩,⟨34193585800040368602741,1⟩),
(⟨8621694467010640592040964,1241⟩,⟨34179916566713797663241,1⟩),
(⟨8622660448539954387194116,1241⟩,⟨34166263713536101321671,1⟩),
(⟨8623625658826448236701104,1241⟩,⟨34152627207818893231536,1⟩),
(⟨8624590099100665328044020,1241⟩,⟨34139007016965040777850,1⟩),
(⟨8625553770590206138186572,1241⟩,⟨34125403108468337807280,1⟩),
(⟨8626516674519737808998414,1241⟩,⟨34111815449913178791685,1⟩),
(⟨8627478812111003485371682,1241⟩,⟨34098244008974234417632,1⟩),
(⟨8628440184582831616207882,1241⟩,⟨34084688753416128594526,1⟩),
(⟨8629400793151145218452084,1241⟩,⟨34071149651093116874028,1⟩),
(⟨8630360639028971104350480,1241⟩,⟨34057626669948766273469,1⟩),
(⟨8631319723426449072106326,1241⟩,⟨34044119778015636496039,1⟩),
(⟨8632278047550841060108430,1241⟩,⟨34030628943414962540534,1⟩),
(⟨8633235612606540264905192,1241⟩,⟨34017154134356338693529,1⟩),
(⟨8634192419795080223096492,1241⟩,⟨34003695319137403896856,1⟩),
(⟨8635148470315143857314516,1241⟩,⟨33990252466143528483314,1⟩),
(⟨8636103765362572486463870,1241⟩,⟨33976825543847502273596,1⟩),
(⟨8637058306130374800390228,1241⟩,⟨33963414520809224027445,1⟩),
(⟨8638012093808735799145960,1241⟩,⟨33950019365675392242088,1⟩),
(⟨8638965129585025697020198,1241⟩,⟨33936640047179197291054,1⟩),
(⟨8639917414643808791499778,1241⟩,⟨33923276534140014896515,1⟩),
(⟨8640868950166852297326808,1241⟩,⟨33909928795463100928318,1⟩),
(⟨8641819737333135145817482,1241⟩,⟨33896596800139287522946,1⟩),
(⟨8642769777318856749605928,1241⟩,⟨33883280517244680515643,1⟩),
(⟨8643719071297445732976080,1241⟩,⟨33869979915940358179026,1⟩),
(⟨8644667620439568627943422,1241⟩,⟨33856694965472071261506,1⟩),
(⟨8645615425913138536247936,1241⟩,⟨33843425635169944318897,1⟩),
(⟨8646562488883323757418166,1241⟩,⟨33830171894448178332644,1⟩),
(⟨8647508810512556383066180,1241⟩,⟨33816933712804754608097,1⟩),
(⟨8648454391960540857571460,1241⟩,⟨33803711059821139946360,1⟩),
(⟨8649399234384262505311642,1241⟩,⟨33790503905161993083210,1⟩),
(⟨8650343338937996024596770,1241⟩,⟨33777312218574872388683,1⟩),
(⟨8651286706773313948462878,1241⟩,⟨33764135969889944820925,1⟩),
(⟨8652229339039095072480082,1241⟩,⟨33750975129019696127940,1⟩),
(⟨8653171236881532849729266,1241⟩,⟨33737829665958642290942,1⟩),
(⟨8654112401444143753100766,1241⟩,⟨33724699550783042203004,1⟩),
(⟨8655052833867775605067616,1241⟩,⟨33711584753650611576772,1⟩),
(⟨8655992535290615875084938,1241⟩,⟨33698485244800238075042,1⟩),
(⟨8656931506848199944766470,1241⟩,⟨33685400994551697658004,1⟩),
(⟨8657869749673419340988188,1241⟩,⟨33672331973305372141044,1⟩),
(⟨8658807264896529937068306,1241⟩,⟨33659278151541967956987,1⟩),
(⟨8659744053645160122172066,1241⟩,⟨33646239499822236116714,1⟩),
(⟨8660680117044318939088918,1241⟩,⟨33633215988786693362135,1⟩),
(⟨8661615456216404190528936,1241⟩,⟨33620207589155344505512,1⟩),
(⟨8662550072281210514084516,1241⟩,⟨33607214271727405949176,1⟩),
(⟨8663483966355937426002494,1241⟩,⟨33594236007381030379713,1⟩),
(⟨8664417139555197333911292,1241⟩,⟨33581272767073032630727,1⟩),
(⟨8665349592991023518646608,1241⟩,⟨33568324521838616708311,1⟩),
(⟨8666281327772878085318666,1241⟩,⟨33555391242791103973431,1⟩),
(⟨8667212345007659883763046,1241⟩,⟨33542472901121662475398,1⟩),
(⟨8668142645799712398516600,1241⟩,⟨33529569468099037430697,1⟩),
(⟨8669072231250831608458848,1241⟩,⟨33516680915069282841436,1⟩),
(⟨8670001102460273816258922,1241⟩,⟨33503807213455494247734,1⟩),
(⟨8670929260524763447766996,1241⟩,⟨33490948334757542608384,1⟩),
(⟨8671856706538500821488548,1241⟩,⟨33478104250551809304159,1⟩),
(⟨8672783441593169888279238,1241⟩,⟨33465274932490922258191,1⟩),
(⟨8673709466777945941396950,1241⟩,⟨33452460352303493167838,1⟩),
(⟨8674634783179503297047464,1241⟩,⟨33439660481793855842519,1⟩),
(⟨8675559391882022945558942,1241⟩,⟨33426875292841805642027,1⟩),
(⟨8676483293967200173319974,1241⟩,⟨33414104757402340009846,1⟩),
(⟨8677406490514252155615128,1241⟩,⟨33401348847505400096038,1⟩),
(⟨8678328982599925520491314,1241⟩,⟨33388607535255613464300,1⟩),
(⟨8679250771298503883787384,1241⟩,⟨33375880792832037877819,1⟩),
(⟨8680171857681815355458870,1241⟩,⟨33363168592487906158580,1⟩),
(⟨8681092242819240017328982,1241⟩,⟨33350470906550372114818,1⟩),
(⟨8682011927777717372396212,1241⟩,⟨33337787707420257531337,1⟩),
(⟨8682930913621753765828406,1241⟩,⟨33325118967571800217433,1⟩),
(⟨8683849201413429777772214,1241⟩,⟨33312464659552403107220,1⟩),
(⟨8684766792212407588106344,1241⟩,⟨33299824755982384407144,1⟩),
(⟨8685683687075938313266300,1241⟩,⟨33287199229554728785547,1⟩),
(⟨8686599887058869315267546,1241⟩,⟨33274588053034839599131,1⟩),
(⟨8687515393213651483053472,1241⟩,⟨33261991199260292151226,1⟩),
(⟨8688430206590346486293782,1241⟩,⟨33249408641140587976792,1⟩),
(⟨8689344328236634001758332,1241⟩,⟨33236840351656910149101,1⟩),
(⟨8690257759197818912390666,1241⟩,⟨33224286303861879603087,1⟩),
(⟨8691170500516838479205040,1241⟩,⟨33211746470879312470375,1⟩),
(⟨8692082553234269486129842,1241⟩,⟨33199220825903978421032,1⟩),
(⟨8692993918388335357919806,1241⟩,⟨33186709342201360007101,1⟩),
(⟨8693904597014913251258824,1241⟩,⟨33174211993107413003017,1⟩),
(⟨8694814590147541119174288,1241⟩,⟨33161728752028327738033,1⟩),
(⟨8695723898817424748883530,1241⟩,⟨33149259592440291415799,1⟩),
(⟨8696632524053444773192140,1241⟩,⟨33136804487889251416280,1⟩),
(⟨8697540466882163655563308,1241⟩,⟨33124363411990679575210,1⟩),
(⟨8698447728327832648976752,1241⟩,⟨33111936338429337436322,1⟩),
(⟨8699354309412398728695230,1241⟩,⟨33099523240959042471610,1⟩),
(⟨8700260211155511499055840,1241⟩,⟨33087124093402435264909,1⟩),
(⟨8701165434574530074402926,1241⟩,⟨33074738869650747654102,1⟩),
(⟨8702069980684529934278544,1241⟩,⟨33062367543663571827302,1⟩),
(⟨8702973850498309752986114,1241⟩,⟨33050010089468630368365,1⟩),
(⟨8703877045026398203642020,1241⟩,⟨33037666481161547247124,1⟩),
(⟨8704779565277060736829460,1241⟩,⟨33025336692905619749769,1⟩),
(⟨8705681412256306333968288,1241⟩,⟨33013020698931591344808,1⟩),
(⟨8706582586967894235513838,1241⟩,⟨33000718473537425480079,1⟩),
(⟨8707483090413340644097296,1241⟩,⟨32988429991088080306307,1⟩),
(⟨8708382923591925402719494,1241⟩,⟨32976155226015284322718,1⟩),
(⟨8709282087500698648109494,1241⟩,⟨32963894152817312940266,1⟩),
(⟨8710180583134487439358622,1241⟩,⟨32951646746058765958026,1⟩),
(⟨8711078411485902361940258,1241⟩,⟨32939412980370345948355,1⟩)]
def tab0 : List (Ball × Ball) := tabC0 ++ (tabC1 ++ (tabC2 ++ (tabC3 ++ (tabC4 ++ (tabC5 ++ (tabC6))))))

theorem S0_pos : 0 < S0 := by decide

theorem pi0_valid : Valid S0 pi0 Real.pi := by
  have h : pi0 = piB S0 := by decide +kernel
  rw [h]
  exact piB_valid S0_pos

theorem l20_valid : Valid S0 l20 (Real.log 2) := by
  have h : l20 = log2B S0 26 := by decide +kernel
  rw [h]
  exact log2B_valid S0_pos 26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tabCheck0 : tabOK S0 l20 26 1 tabC0 = true ∧ tabC0.length = 200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tabCheck1 : tabOK S0 l20 26 201 tabC1 = true ∧ tabC1.length = 200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tabCheck2 : tabOK S0 l20 26 401 tabC2 = true ∧ tabC2.length = 200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tabCheck3 : tabOK S0 l20 26 601 tabC3 = true ∧ tabC3.length = 200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tabCheck4 : tabOK S0 l20 26 801 tabC4 = true ∧ tabC4.length = 200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tabCheck5 : tabOK S0 l20 26 1001 tabC5 = true ∧ tabC5.length = 200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tabCheck6 : tabOK S0 l20 26 1201 tabC6 = true ∧ tabC6.length = 147 := by decide +kernel

theorem tab0_valid : TabValid S0 1 tab0 :=
  TabValid.append tabC0 _ 1 200
    (tabOK_sound S0_pos l20_valid 26 tabC0 1 tabCheck0.1) tabCheck0.2
    (TabValid.append tabC1 _ 201 200
    (tabOK_sound S0_pos l20_valid 26 tabC1 201 tabCheck1.1) tabCheck1.2
    (TabValid.append tabC2 _ 401 200
    (tabOK_sound S0_pos l20_valid 26 tabC2 401 tabCheck2.1) tabCheck2.2
    (TabValid.append tabC3 _ 601 200
    (tabOK_sound S0_pos l20_valid 26 tabC3 601 tabCheck3.1) tabCheck3.2
    (TabValid.append tabC4 _ 801 200
    (tabOK_sound S0_pos l20_valid 26 tabC4 801 tabCheck4.1) tabCheck4.2
    (TabValid.append tabC5 _ 1001 200
    (tabOK_sound S0_pos l20_valid 26 tabC5 1001 tabCheck5.1) tabCheck5.2
    (tabOK_sound S0_pos l20_valid 26 tabC6 1201 tabCheck6.1))))))

/-- The condition of EXC at one pair (height, parity). -/
def ExcAt (x : ℚ × ℕ) : Prop :=
  let t : ℝ := ((x.1 : ℚ) : ℝ)
  let a : ℝ := √(t/(2*π))
  let p : ℝ := a - ⌊a⌋₊
  1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^x.2 *
      (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
          cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
       + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
           - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
               / (96*π^2*a)))

theorem exc_of_check {q : ℚ} {par : ℕ} (num : ℤ) (sg : Bool)
    (hq : (q : ℝ) = (num : ℝ) / ((65536 : ℤ) : ℝ))
    (hpar : (-1 : ℝ) ^ par = if sg then 1 else -1)
    (hc : rs2Check S0 pi0 l20 8 26 tab0 num 65536 sg = true) : ExcAt (q, par) := by
  have h := rs2Check_sound S0_pos pi0_valid l20_valid 8 26 tab0_valid (by norm_num) sg hc
  unfold RS2Point at h
  rw [← hq, ← hpar] at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c0 : rs2Check S0 pi0 l20 8 26 tab0 69133301 65536 true = true := by decide +kernel
theorem pt0 : ExcAt (69133301/65536, 0) := exc_of_check 69133301 true (by norm_num) (by norm_num) c0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c1 : rs2Check S0 pi0 l20 8 26 tab0 87105469 65536 false = true := by decide +kernel
theorem pt1 : ExcAt (87105469/65536, 1) := exc_of_check 87105469 false (by norm_num) (by norm_num) c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c2 : rs2Check S0 pi0 l20 8 26 tab0 129579248 65536 false = true := by decide +kernel
theorem pt2 : ExcAt (129579248/65536, 1) := exc_of_check 129579248 false (by norm_num) (by norm_num) c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c3 : rs2Check S0 pi0 l20 8 26 tab0 281331107 65536 true = true := by decide +kernel
theorem pt3 : ExcAt (281331107/65536, 0) := exc_of_check 281331107 true (by norm_num) (by norm_num) c3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c4 : rs2Check S0 pi0 l20 8 26 tab0 300790398 65536 true = true := by decide +kernel
theorem pt4 : ExcAt (300790398/65536, 0) := exc_of_check 300790398 true (by norm_num) (by norm_num) c4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c5 : rs2Check S0 pi0 l20 8 26 tab0 327050637 65536 false = true := by decide +kernel
theorem pt5 : ExcAt (327050637/65536, 1) := exc_of_check 327050637 false (by norm_num) (by norm_num) c5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c6 : rs2Check S0 pi0 l20 8 26 tab0 342702182 65536 true = true := by decide +kernel
theorem pt6 : ExcAt (342702182/65536, 0) := exc_of_check 342702182 true (by norm_num) (by norm_num) c6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c7 : rs2Check S0 pi0 l20 8 26 tab0 459085044 65536 true = true := by decide +kernel
theorem pt7 : ExcAt (459085044/65536, 0) := exc_of_check 459085044 true (by norm_num) (by norm_num) c7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c8 : rs2Check S0 pi0 l20 8 26 tab0 1123536353 65536 true = true := by decide +kernel
theorem pt8 : ExcAt (1123536353/65536, 0) := exc_of_check 1123536353 true (by norm_num) (by norm_num) c8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c9 : rs2Check S0 pi0 l20 8 26 tab0 1397553207 65536 true = true := by decide +kernel
theorem pt9 : ExcAt (1397553207/65536, 0) := exc_of_check 1397553207 true (by norm_num) (by norm_num) c9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c10 : rs2Check S0 pi0 l20 8 26 tab0 1442842539 65536 true = true := by decide +kernel
theorem pt10 : ExcAt (1442842539/65536, 0) := exc_of_check 1442842539 true (by norm_num) (by norm_num) c10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c11 : rs2Check S0 pi0 l20 8 26 tab0 2174444078 65536 true = true := by decide +kernel
theorem pt11 : ExcAt (2174444078/65536, 0) := exc_of_check 2174444078 true (by norm_num) (by norm_num) c11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c12 : rs2Check S0 pi0 l20 8 26 tab0 3340100132 65536 true = true := by decide +kernel
theorem pt12 : ExcAt (3340100132/65536, 0) := exc_of_check 3340100132 true (by norm_num) (by norm_num) c12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c13 : rs2Check S0 pi0 l20 8 26 tab0 3753487557 65536 true = true := by decide +kernel
theorem pt13 : ExcAt (3753487557/65536, 0) := exc_of_check 3753487557 true (by norm_num) (by norm_num) c13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c14 : rs2Check S0 pi0 l20 8 26 tab0 4137760980 65536 false = true := by decide +kernel
theorem pt14 : ExcAt (4137760980/65536, 1) := exc_of_check 4137760980 false (by norm_num) (by norm_num) c14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c15 : rs2Check S0 pi0 l20 8 26 tab0 4369815019 65536 true = true := by decide +kernel
theorem pt15 : ExcAt (4369815019/65536, 0) := exc_of_check 4369815019 true (by norm_num) (by norm_num) c15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c16 : rs2Check S0 pi0 l20 8 26 tab0 4701087896 65536 false = true := by decide +kernel
theorem pt16 : ExcAt (4701087896/65536, 1) := exc_of_check 4701087896 false (by norm_num) (by norm_num) c16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c17 : rs2Check S0 pi0 l20 8 26 tab0 5175693019 65536 true = true := by decide +kernel
theorem pt17 : ExcAt (5175693019/65536, 0) := exc_of_check 5175693019 true (by norm_num) (by norm_num) c17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c18 : rs2Check S0 pi0 l20 8 26 tab0 11340511992 65536 true = true := by decide +kernel
theorem pt18 : ExcAt (11340511992/65536, 0) := exc_of_check 11340511992 true (by norm_num) (by norm_num) c18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c19 : rs2Check S0 pi0 l20 8 26 tab0 11944496940 65536 true = true := by decide +kernel
theorem pt19 : ExcAt (11944496940/65536, 0) := exc_of_check 11944496940 true (by norm_num) (by norm_num) c19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c20 : rs2Check S0 pi0 l20 8 26 tab0 12928219121 65536 false = true := by decide +kernel
theorem pt20 : ExcAt (12928219121/65536, 1) := exc_of_check 12928219121 false (by norm_num) (by norm_num) c20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c21 : rs2Check S0 pi0 l20 8 26 tab0 14345845616 65536 false = true := by decide +kernel
theorem pt21 : ExcAt (14345845616/65536, 1) := exc_of_check 14345845616 false (by norm_num) (by norm_num) c21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c22 : rs2Check S0 pi0 l20 8 26 tab0 15336531657 65536 true = true := by decide +kernel
theorem pt22 : ExcAt (15336531657/65536, 0) := exc_of_check 15336531657 true (by norm_num) (by norm_num) c22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c23 : rs2Check S0 pi0 l20 8 26 tab0 17699392611 65536 true = true := by decide +kernel
theorem pt23 : ExcAt (17699392611/65536, 0) := exc_of_check 17699392611 true (by norm_num) (by norm_num) c23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c24 : rs2Check S0 pi0 l20 8 26 tab0 17904020094 65536 true = true := by decide +kernel
theorem pt24 : ExcAt (17904020094/65536, 0) := exc_of_check 17904020094 true (by norm_num) (by norm_num) c24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c25 : rs2Check S0 pi0 l20 8 26 tab0 19837767230 65536 true = true := by decide +kernel
theorem pt25 : ExcAt (19837767230/65536, 0) := exc_of_check 19837767230 true (by norm_num) (by norm_num) c25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c26 : rs2Check S0 pi0 l20 8 26 tab0 23833553621 65536 true = true := by decide +kernel
theorem pt26 : ExcAt (23833553621/65536, 0) := exc_of_check 23833553621 true (by norm_num) (by norm_num) c26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c27 : rs2Check S0 pi0 l20 8 26 tab0 26334209232 65536 true = true := by decide +kernel
theorem pt27 : ExcAt (26334209232/65536, 0) := exc_of_check 26334209232 true (by norm_num) (by norm_num) c27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c28 : rs2Check S0 pi0 l20 8 26 tab0 28943962788 65536 true = true := by decide +kernel
theorem pt28 : ExcAt (28943962788/65536, 0) := exc_of_check 28943962788 true (by norm_num) (by norm_num) c28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c29 : rs2Check S0 pi0 l20 8 26 tab0 29723251861 65536 true = true := by decide +kernel
theorem pt29 : ExcAt (29723251861/65536, 0) := exc_of_check 29723251861 true (by norm_num) (by norm_num) c29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c30 : rs2Check S0 pi0 l20 8 26 tab0 30174276844 65536 true = true := by decide +kernel
theorem pt30 : ExcAt (30174276844/65536, 0) := exc_of_check 30174276844 true (by norm_num) (by norm_num) c30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c31 : rs2Check S0 pi0 l20 8 26 tab0 33519363625 65536 false = true := by decide +kernel
theorem pt31 : ExcAt (33519363625/65536, 1) := exc_of_check 33519363625 false (by norm_num) (by norm_num) c31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c32 : rs2Check S0 pi0 l20 8 26 tab0 36381453443 65536 false = true := by decide +kernel
theorem pt32 : ExcAt (36381453443/65536, 1) := exc_of_check 36381453443 false (by norm_num) (by norm_num) c32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c33 : rs2Check S0 pi0 l20 8 26 tab0 39317888998 65536 false = true := by decide +kernel
theorem pt33 : ExcAt (39317888998/65536, 1) := exc_of_check 39317888998 false (by norm_num) (by norm_num) c33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c34 : rs2Check S0 pi0 l20 8 26 tab0 42288804199 65536 true = true := by decide +kernel
theorem pt34 : ExcAt (42288804199/65536, 0) := exc_of_check 42288804199 true (by norm_num) (by norm_num) c34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c35 : rs2Check S0 pi0 l20 8 26 tab0 43471241858 65536 false = true := by decide +kernel
theorem pt35 : ExcAt (43471241858/65536, 1) := exc_of_check 43471241858 false (by norm_num) (by norm_num) c35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c36 : rs2Check S0 pi0 l20 8 26 tab0 46661894387 65536 false = true := by decide +kernel
theorem pt36 : ExcAt (46661894387/65536, 1) := exc_of_check 46661894387 false (by norm_num) (by norm_num) c36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c37 : rs2Check S0 pi0 l20 8 26 tab0 51370990014 65536 true = true := by decide +kernel
theorem pt37 : ExcAt (51370990014/65536, 0) := exc_of_check 51370990014 true (by norm_num) (by norm_num) c37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c38 : rs2Check S0 pi0 l20 8 26 tab0 71713562846 65536 true = true := by decide +kernel
theorem pt38 : ExcAt (71713562846/65536, 0) := exc_of_check 71713562846 true (by norm_num) (by norm_num) c38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c39 : rs2Check S0 pi0 l20 8 26 tab0 98356801923 65536 true = true := by decide +kernel
theorem pt39 : ExcAt (98356801923/65536, 0) := exc_of_check 98356801923 true (by norm_num) (by norm_num) c39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c40 : rs2Check S0 pi0 l20 8 26 tab0 116607733318 65536 false = true := by decide +kernel
theorem pt40 : ExcAt (116607733318/65536, 1) := exc_of_check 116607733318 false (by norm_num) (by norm_num) c40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c41 : rs2Check S0 pi0 l20 8 26 tab0 128566820535 65536 true = true := by decide +kernel
theorem pt41 : ExcAt (128566820535/65536, 0) := exc_of_check 128566820535 true (by norm_num) (by norm_num) c41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c42 : rs2Check S0 pi0 l20 8 26 tab0 139238140956 65536 true = true := by decide +kernel
theorem pt42 : ExcAt (139238140956/65536, 0) := exc_of_check 139238140956 true (by norm_num) (by norm_num) c42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c43 : rs2Check S0 pi0 l20 8 26 tab0 141547776041 65536 false = true := by decide +kernel
theorem pt43 : ExcAt (141547776041/65536, 1) := exc_of_check 141547776041 false (by norm_num) (by norm_num) c43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c44 : rs2Check S0 pi0 l20 8 26 tab0 145368634861 65536 false = true := by decide +kernel
theorem pt44 : ExcAt (145368634861/65536, 1) := exc_of_check 145368634861 false (by norm_num) (by norm_num) c44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c45 : rs2Check S0 pi0 l20 8 26 tab0 153159454435 65536 true = true := by decide +kernel
theorem pt45 : ExcAt (153159454435/65536, 0) := exc_of_check 153159454435 true (by norm_num) (by norm_num) c45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c46 : rs2Check S0 pi0 l20 8 26 tab0 173734927542 65536 true = true := by decide +kernel
theorem pt46 : ExcAt (173734927542/65536, 0) := exc_of_check 173734927542 true (by norm_num) (by norm_num) c46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c47 : rs2Check S0 pi0 l20 8 26 tab0 243875898855 65536 true = true := by decide +kernel
theorem pt47 : ExcAt (243875898855/65536, 0) := exc_of_check 243875898855 true (by norm_num) (by norm_num) c47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c48 : rs2Check S0 pi0 l20 8 26 tab0 282907932640 65536 false = true := by decide +kernel
theorem pt48 : ExcAt (282907932640/65536, 1) := exc_of_check 282907932640 false (by norm_num) (by norm_num) c48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c49 : rs2Check S0 pi0 l20 8 26 tab0 317328186931 65536 true = true := by decide +kernel
theorem pt49 : ExcAt (317328186931/65536, 0) := exc_of_check 317328186931 true (by norm_num) (by norm_num) c49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c50 : rs2Check S0 pi0 l20 8 26 tab0 322862455311 65536 true = true := by decide +kernel
theorem pt50 : ExcAt (322862455311/65536, 0) := exc_of_check 322862455311 true (by norm_num) (by norm_num) c50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c51 : rs2Check S0 pi0 l20 8 26 tab0 429480431297 65536 false = true := by decide +kernel
theorem pt51 : ExcAt (429480431297/65536, 1) := exc_of_check 429480431297 false (by norm_num) (by norm_num) c51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c52 : rs2Check S0 pi0 l20 8 26 tab0 615002592015 65536 true = true := by decide +kernel
theorem pt52 : ExcAt (615002592015/65536, 0) := exc_of_check 615002592015 true (by norm_num) (by norm_num) c52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c53 : rs2Check S0 pi0 l20 8 26 tab0 747905162454 65536 false = true := by decide +kernel
theorem pt53 : ExcAt (747905162454/65536, 1) := exc_of_check 747905162454 false (by norm_num) (by norm_num) c53

theorem exc_all : ∀ x ∈ ([(69133301/65536,0), (87105469/65536,1), (129579248/65536,1), (281331107/65536,0), (300790398/65536,0), (327050637/65536,1), (342702182/65536,0), (459085044/65536,0), (1123536353/65536,0), (1397553207/65536,0), (1442842539/65536,0), (2174444078/65536,0), (3340100132/65536,0), (3753487557/65536,0), (4137760980/65536,1), (4369815019/65536,0), (4701087896/65536,1), (5175693019/65536,0), (11340511992/65536,0), (11944496940/65536,0), (12928219121/65536,1), (14345845616/65536,1), (15336531657/65536,0), (17699392611/65536,0), (17904020094/65536,0), (19837767230/65536,0), (23833553621/65536,0), (26334209232/65536,0), (28943962788/65536,0), (29723251861/65536,0), (30174276844/65536,0), (33519363625/65536,1), (36381453443/65536,1), (39317888998/65536,1), (42288804199/65536,0), (43471241858/65536,1), (46661894387/65536,1), (51370990014/65536,0), (71713562846/65536,0), (98356801923/65536,0), (116607733318/65536,1), (128566820535/65536,0), (139238140956/65536,0), (141547776041/65536,1), (145368634861/65536,1), (153159454435/65536,0), (173734927542/65536,0), (243875898855/65536,0), (282907932640/65536,1), (317328186931/65536,0), (322862455311/65536,0), (429480431297/65536,1), (615002592015/65536,0), (747905162454/65536,1)] : List (ℚ × ℕ)), ExcAt x := by
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pt0
  · exact pt1
  · exact pt2
  · exact pt3
  · exact pt4
  · exact pt5
  · exact pt6
  · exact pt7
  · exact pt8
  · exact pt9
  · exact pt10
  · exact pt11
  · exact pt12
  · exact pt13
  · exact pt14
  · exact pt15
  · exact pt16
  · exact pt17
  · exact pt18
  · exact pt19
  · exact pt20
  · exact pt21
  · exact pt22
  · exact pt23
  · exact pt24
  · exact pt25
  · exact pt26
  · exact pt27
  · exact pt28
  · exact pt29
  · exact pt30
  · exact pt31
  · exact pt32
  · exact pt33
  · exact pt34
  · exact pt35
  · exact pt36
  · exact pt37
  · exact pt38
  · exact pt39
  · exact pt40
  · exact pt41
  · exact pt42
  · exact pt43
  · exact pt44
  · exact pt45
  · exact pt46
  · exact pt47
  · exact pt48
  · exact pt49
  · exact pt50
  · exact pt51
  · exact pt52
  · exact pt53

end Fx

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H4_R1.H1 :=
  Fx.exc_all
