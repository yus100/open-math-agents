import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2_H1_R1
import Mathlib

/-! Two leaves of the chain in one file, each unchanged: first `the exception points`, then `the finite computations`.
The last theorem joins their two statements. -/

section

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
  have hpsi3 := OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.Psi3.iteratedDeriv_three_Psi_poly p (Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16)))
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

end

section

/-! # Four finite statements from three computations

This file proves the one step `B1 ∧ B2a ∧ B2b ∧ LOW` from three kernel computations, each a
proof on its own:

* B1 (namespace `OMA.B1`): Dusart's inequality `n / (log n - 1) ≤ π(n)` for `5393 ≤ n < 10^8`;
* B2a: `5761455 ≤ π(10^8)`.  It has no computation of its own: the sieve of B1 ends with the
  invariant `OMA.B1.Good 50000000 5761455`, whose first component is this statement;
* B2b (namespace `OMA.FiroozB2b`): `θ(10^8) ≤ 100050000`;
* LOW (namespaces `SP`, `LZEM`, `LZ`): 79 sign changes of the completed zeta function on the
  critical line between 14 and 200.

Each part keeps its own header as a comment, with its sources, and its proofs as they were
checked alone.  The parts share no lemma.

Layout.  LOW comes first.  The kernel evaluations of the two sieves (B1, B2b) are the proof of
one theorem, `OMA.sieve_certificates`, placed after the definitions and lemmas of the two parts
and before the lemmas that use its components (`OMA.B1.g1`, `OMA.FiroozB2b.heavy`).  The memory
of one kernel evaluation is reused by the next inside one declaration; as separate theorems the
sieves kept their peaks side by side. -/


/- ==========================================================================================
   LOW
   ========================================================================================== -/

/-
79 sign changes of the completed zeta function on the critical line between 14 and 200.

At 80 rational heights `t` the kernel evaluates zeta at `1/2 + i t` in fixed-point ball
arithmetic and confirms the sign of `completedRiemannZeta (1/2 + i t)`. The parts, in order:

1. `stirling_phase`: the unit vector of `Gammaℝ (1/2 + i t)` is within `1/t^3` of
   `exp (i ϑ*(t))`, `ϑ*(t) = t/2 * log (t/(2π)) - t/2 - π/8 + 1/(48 t)`, for `t ≥ 10`.
2. `LZEM.zeta_em`: the Euler-Maclaurin formula for zeta with the B2 term and an explicit
   remainder, for `Re s > 0`, `Im s > 0`, by continuation from `Re s > 1`.
3. Ball arithmetic for complex numbers at scale 2^64, with exp and log. The ball arithmetic, the
   Taylor polynomial of exp and the log series are taken from
   proofs/oeis-a263979.R1.H2.R1.H1.lean (Apache-2.0), at scale 2^64 in place of 2^220.
4. `LZ.point_zeta`: what one kernel check proves about zeta at one height.
5. `LZ.sign_transfer`: from zeta with the Stirling phase to the completed zeta function.
6. The table of logarithms, the 80 heights and one kernel check for each.
-/

section

/-
Stirling phase lemma.

  stirling_phase : for t ≥ 10 the unit vector Gammaℝ(1/2+it)/|Gammaℝ(1/2+it)| is within 1/t^3 of
  exp(i (t/2 log(t/2π) - t/2 - π/8 + 1/(48 t))).

Method (no Binet integral):
  Lf w = (w - 1/2) log w - w + 1/(12 w) - 1/(360 w^3)   (Stirling approximant of log Γ - log √(2π))
  rr w = Lf (w+1) - Lf w - log w                          (defect of the functional equation)
  gamma_stirling : Γ(z) = √(2π) exp(Lf z + Σ_j rr(z+j))  for Re z > 0, given summability
     (recurrence Γ(w+1) = wΓ(w) pushed to infinity, Euler's limit GammaSeq and Stirling for n!)
  rr_bound       : |rr w| ≤ (43/100)/|w|^6 for Re w > 0, |w| ≥ 5   (log Taylor to order 6)
  rr_sum         : on z = 1/4 + iy, y ≥ 5 the series sums to at most (43/100)(π²/24)/y^4 + (43/100)/y^6
  Lf_im          : |Im Lf(1/4+iy) - (y log y - y - π/8 + 1/(96y))| ≤ (1/100)/y^3
Usable on their own: gamma_stirling, rr_bound, rr_sum, Lf_im, phase_of.
-/

open Complex Filter Topology

namespace SP

noncomputable def Lf (w : ℂ) : ℂ := (w - 1/2) * log w - w + 1/(12*w) - 1/(360*w^3)

noncomputable def rr (w : ℂ) : ℂ := Lf (w+1) - Lf w - log w

lemma exp_Lf_succ {w : ℂ} (hw : w ≠ 0) : exp (Lf (w+1)) = w * exp (rr w) * exp (Lf w) := by
  have : Lf (w+1) = log w + rr w + Lf w := by unfold rr; ring
  rw [this, exp_add, exp_add, exp_log hw]

lemma add_nat_ne_zero {z : ℂ} (hz : 0 < z.re) (n : ℕ) : z + n ≠ 0 := by
  intro h
  have h2 := congrArg re h
  simp at h2
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma shift_identity {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    exp (Lf (z + n)) * Gamma z =
      Gamma (z + n) * (exp (Lf z) * exp (∑ j ∈ Finset.range n, rr (z + j))) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    have hne : z + n ≠ 0 := add_nat_ne_zero hz n
    have e : z + ((n+1 : ℕ) : ℂ) = (z + n) + 1 := by push_cast; ring
    rw [e, exp_Lf_succ hne, Gamma_add_one _ hne, Finset.sum_range_succ, exp_add]
    linear_combination (((z + n) * exp (rr (z + n))) * ih)

lemma gamma_prod {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Gamma (z + ((n : ℕ) : ℂ)) = (∏ j ∈ Finset.range n, (z + j)) * Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : z + n ≠ 0 := add_nat_ne_zero hz n
    have e : z + ((n+1 : ℕ) : ℂ) = (z + n) + 1 := by push_cast; ring
    rw [e, Gamma_add_one _ hne, Finset.prod_range_succ, ih]
    ring

lemma factorial_stirling (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) =
      Real.sqrt 2 * Stirling.stirlingSeq n * Real.exp ((n + 1/2) * Real.log n - n) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : Real.exp ((n + 1/2) * Real.log n - n) = Real.sqrt n * (n / Real.exp 1) ^ n := by
    have h2 : ((n:ℝ) + 1/2) * Real.log n - n = Real.log n / 2 + (Real.log n - 1) * n := by ring
    rw [h2, Real.exp_add, ← Real.log_sqrt hn0.le, Real.exp_log (Real.sqrt_pos.mpr hn0),
        ← Real.rpow_natCast (n / Real.exp 1) n, Real.rpow_def_of_pos (by positivity),
        Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [h1, Stirling.stirlingSeq]
  have h3 : Real.sqrt (2 * n) = Real.sqrt 2 * Real.sqrt n := Real.sqrt_mul (by norm_num) _
  rw [h3]
  have h4 : Real.sqrt 2 ≠ 0 := by positivity
  have h5 : Real.sqrt n ≠ 0 := by positivity
  have h6 : ((n:ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  field_simp

lemma cpow_mul_factorial (z : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℂ) ^ z * (n.factorial : ℂ) =
      ((Real.sqrt 2 * Stirling.stirlingSeq n : ℝ) : ℂ) *
        exp ((z + n + 1/2) * (Real.log n : ℂ) - n) := by
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hf : (n.factorial : ℂ) = ((n.factorial : ℝ) : ℂ) := by push_cast; rfl
  rw [hf, factorial_stirling n hn, cpow_def_of_ne_zero hn0]
  push_cast
  have h : exp ((z + n + 1/2) * log (n:ℂ) - n) =
      exp (log (n:ℂ) * z) * exp (((n:ℂ) + 1/2) * log (n:ℂ) - n) := by
    rw [← exp_add]; congr 1; ring
  rw [h]; ring

lemma tendsto_log_term (z : ℂ) :
    Tendsto (fun n : ℕ => (z + n + 1/2) * log (1 + (z+1)/n) - (z+1)) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => ((n:ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have he' : Tendsto (fun n : ℕ => ((n:ℂ))⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨he, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]
    omega
  have hd : HasDerivAt (fun e : ℂ => log (1 + (z+1) * e)) (z+1) 0 := by
    have h1 : HasDerivAt (fun e : ℂ => 1 + (z+1) * e) (z+1) 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).const_mul (z+1)).const_add 1
    have h3 := h1.clog (by simp)
    simpa using h3
  have hs := hd.tendsto_slope_zero.comp he'
  have hc : Tendsto (fun n : ℕ => (z + 1/2) * log (1 + (z+1) * (n:ℂ)⁻¹)) atTop (𝓝 0) := by
    have hca : ContinuousAt (fun e : ℂ => (z + 1/2) * log (1 + (z+1) * e)) 0 := by
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.clog (by fun_prop) (by simp)
    have h4 := hca.tendsto.comp he
    simpa [Function.comp_def] using h4
  have h5 := (hc.add hs).sub_const (z+1)
  simp only [zero_add, sub_self] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [Function.comp, mul_zero, add_zero, log_one, sub_zero, inv_inv, smul_eq_mul,
    div_eq_mul_inv]
  ring

lemma tendsto_inv_shift (z : ℂ) :
    Tendsto (fun n : ℕ => (z + n + 1)⁻¹) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => ((n:ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hca : ContinuousAt (fun e : ℂ => e / (1 + (z+1) * e)) 0 := by
    apply ContinuousAt.div continuousAt_id (by fun_prop) (by simp)
  have h4 := hca.tendsto.comp he
  simp only [zero_div] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [Function.comp]
  have h : 1 + (z+1) * (n:ℂ)⁻¹ = (z + n + 1) / n := by
    field_simp
    ring
  rw [h, div_div_eq_mul_div, inv_mul_cancel₀ hn0, one_div]

lemma tendsto_corr (z : ℂ) :
    Tendsto (fun n : ℕ => 1/(12*(z + n + 1)) - 1/(360*(z+n+1)^3)) atTop (𝓝 0) := by
  have h := tendsto_inv_shift z
  have h2 := (h.div_const 12).sub ((h.pow 3).div_const 360)
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self] at h2
  refine h2.congr ?_
  intro n
  simp only [one_div, mul_inv_rev, inv_pow]
  ring

lemma alg1 (G S a b : ℂ) (hS : S ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    G / (S * a) * S * b = G / (a / b) := by
  field_simp

lemma alg2 (G G' e a b : ℂ) (he : e ≠ 0) (h : e * G = G' * (a * b)) :
    G' / e * a * b = G := by
  field_simp
  linear_combination -h

lemma stirling_limit {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => Gamma (z + ((n+1 : ℕ) : ℂ)) / exp (Lf (z + ((n+1:ℕ):ℂ)))) atTop
      (𝓝 ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) := by
  have hG : Tendsto (fun n : ℕ => Gamma z / GammaSeq z n) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := Gamma z)).div (GammaSeq_tendsto_Gamma z)
      (Gamma_ne_zero_of_re_pos hz)
    rwa [div_self (Gamma_ne_zero_of_re_pos hz)] at this
  have hS : Tendsto (fun n : ℕ => ((Real.sqrt 2 * Stirling.stirlingSeq n : ℝ) : ℂ)) atTop
      (𝓝 ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) := by
    have h1 := (Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (Real.sqrt 2))
    rw [← Real.sqrt_mul (by norm_num)] at h1
    exact (continuous_ofReal.tendsto _).comp h1
  have hE : Tendsto (fun n : ℕ => exp (-((z + n + 1/2) * log (1 + (z+1)/n) - (z+1))
      - (1/(12*(z + n + 1)) - 1/(360*(z+n+1)^3)))) atTop (𝓝 1) := by
    have h1 := ((tendsto_log_term z).neg.sub (tendsto_corr z))
    simp only [neg_zero, sub_zero] at h1
    have h2 := (continuous_exp.tendsto 0).comp h1
    simpa [Function.comp_def] using h2
  have hAll := (hG.mul hS).mul hE
  simp only [one_mul, mul_one] at hAll
  refine hAll.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hprod := gamma_prod hz (n+1)
  have hcf := cpow_mul_factorial z n hn
  have hcf0 : (n : ℂ) ^ z * (n.factorial : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · rw [cpow_def_of_ne_zero hn0]; exact exp_ne_zero _
    · exact_mod_cast Nat.factorial_ne_zero n
  have hx : (1 + (z+1)/n : ℂ) ≠ 0 := by
    intro h
    have h2 := congrArg re h
    have h3 : ((z+1)/(n:ℂ)).re = (z.re + 1)/n := by
      rw [← ofReal_natCast, div_ofReal_re]; simp
    simp only [add_re, one_re, zero_re, h3] at h2
    have : 0 < (z.re + 1)/n := by positivity
    linarith
  have hlog : log (z + ((n+1:ℕ):ℂ)) = (Real.log n : ℂ) + log (1 + (z+1)/n) := by
    rw [← log_ofReal_mul hnr hx]
    congr 1
    push_cast
    field_simp
    ring
  have hLf : Lf (z + ((n+1:ℕ):ℂ)) = ((z + n + 1/2) * (Real.log n : ℂ) - n)
      - (-((z + n + 1/2) * log (1 + (z+1)/n) - (z+1))
      - (1/(12*(z + n + 1)) - 1/(360*(z+n+1)^3))) := by
    unfold Lf
    rw [hlog]
    push_cast
    ring
  have h1 : Gamma z / GammaSeq z n =
      Gamma (z + ((n+1:ℕ):ℂ)) / ((n : ℂ) ^ z * (n.factorial : ℂ)) := by
    rw [hprod, GammaSeq, div_div_eq_mul_div, mul_comm]
  rw [h1, hLf, Complex.exp_sub ((z + n + 1/2) * (Real.log n : ℂ) - n) _, hcf]
  have hs0 : ((Real.sqrt 2 * Stirling.stirlingSeq n : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hcf
    exact hcf0 hcf
  exact alg1 _ _ _ _ hs0 (exp_ne_zero _) (exp_ne_zero _)

theorem gamma_stirling {z : ℂ} (hz : 0 < z.re) (hs : Summable (fun j : ℕ => rr (z + j))) :
    Gamma z = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * exp (Lf z + ∑' j : ℕ, rr (z + j)) := by
  have h1 : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n+1), rr (z + j)) atTop
      (𝓝 (∑' j : ℕ, rr (z + j))) :=
    (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have h2 := (continuous_exp.tendsto _).comp h1
  have h3 := ((stirling_limit hz).mul_const (exp (Lf z))).mul h2
  have h4 : Tendsto (fun _ : ℕ => Gamma z) atTop
      (𝓝 (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * exp (Lf z) * exp (∑' j : ℕ, rr (z + j)))) := by
    refine h3.congr ?_
    intro n
    exact alg2 _ _ _ _ _ (exp_ne_zero _) (shift_identity hz (n+1))
  rw [tendsto_nhds_unique tendsto_const_nhds h4, exp_add]; ring

lemma rr_eq {w : ℂ} (hre : 0 < w.re) :
    rr w = (w + 1/2) * (log (1 + 1/w) - logTaylor 7 (1/w))
      - (50*w^3 + 135*w^2 + 114*w + 30) / (360 * w^6 * (w+1)^3) := by
  have hw0 : w ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hw1 : w + 1 ≠ 0 := by
    intro h; have h2 := congrArg re h; simp at h2; linarith
  have hx : (1 + 1/w : ℂ) ≠ 0 := by
    have h1 : (1 + 1/w : ℂ) = (w+1)/w := by field_simp
    rw [h1]; exact div_ne_zero hw1 hw0
  have hlog : log (w + 1) = log w + log (1 + 1/w) := by
    have h1 : w + 1 = w * (1 + 1/w) := by field_simp
    have ha1 : |arg w| < Real.pi/2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hre2 : 0 < (1 + 1/w).re := by
      simp only [one_div, add_re, one_re, inv_re]
      have : 0 < w.re / normSq w := div_pos hre (normSq_pos.mpr hw0)
      linarith
    have ha2 : |arg (1+1/w)| < Real.pi/2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre2)
    rw [abs_lt] at ha1 ha2
    have h2 := Complex.log_mul hw0 hx ⟨by linarith, by linarith⟩
    rw [← h1] at h2
    exact h2
  have hT : logTaylor 7 (1/w) =
      1/w - (1/w)^2/2 + (1/w)^3/3 - (1/w)^4/4 + (1/w)^5/5 - (1/w)^6/6 := by
    simp [logTaylor, Finset.sum_range_succ]; ring
  unfold rr Lf
  rw [hlog, hT]
  field_simp
  ring

lemma rr_bound {w : ℂ} (hre : 0 < w.re) (hw : 5 ≤ ‖w‖) : ‖rr w‖ ≤ (43/100) / ‖w‖^6 := by
  have hnpos : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.mp hnpos
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ‖w‖⁻¹ := ⟨_, rfl⟩
  have hupos : 0 < u := by rw [hu]; positivity
  have hu5 : u ≤ 1/5 := by
    rw [hu, inv_le_comm₀ hnpos (by norm_num)]; norm_num; exact hw
  have hr : ‖w‖ = u⁻¹ := by rw [hu, inv_inv]
  have hz : ‖(1/w : ℂ)‖ = u := by rw [hu]; simp
  have hE := norm_log_sub_logTaylor_le 6 (z := 1/w) (by rw [hz]; linarith)
  have hE' : ‖log (1 + 1/w) - logTaylor 7 (1/w)‖ ≤ (5/28) * u^7 := by
    refine hE.trans ?_
    rw [hz]
    have h1 : (1 - u)⁻¹ ≤ 5/4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h2 : 0 ≤ u^7 := by positivity
    norm_num
    nlinarith
  have hw1 : ‖w‖ ≤ ‖w + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero]
    nlinarith
  have hhalf : ‖w + 1/2‖ ≤ u⁻¹ + 1/2 := by
    calc ‖w + 1/2‖ ≤ ‖w‖ + ‖(1/2:ℂ)‖ := norm_add_le _ _
      _ = u⁻¹ + 1/2 := by rw [hr]; norm_num
  have hpoly : ‖50*w^3 + 135*w^2 + 114*w + 30‖ ≤ 50*‖w‖^3 + 135*‖w‖^2 + 114*‖w‖ + 30 := by
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans ?_) (by norm_num)
    refine add_le_add ((norm_add_le _ _).trans ?_) (by simp)
    refine add_le_add (by simp) (by simp)
  have hden : 360 * ‖w‖^6 * ‖w‖^3 ≤ ‖(360 * w^6 * (w+1)^3 : ℂ)‖ := by
    simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    have : ‖w‖^3 ≤ ‖w+1‖^3 := pow_le_pow_left₀ hnpos.le hw1 3
    have h6 : 0 ≤ 360 * ‖w‖^6 := by positivity
    nlinarith
  have hfrac : ‖(50*w^3 + 135*w^2 + 114*w + 30) / (360 * w^6 * (w+1)^3)‖ ≤
      (50*u^6 + 135*u^7 + 114*u^8 + 30*u^9)/360 := by
    rw [norm_div]
    have h1 : ‖50*w^3 + 135*w^2 + 114*w + 30‖ / ‖(360 * w^6 * (w+1)^3 : ℂ)‖ ≤
        (50*‖w‖^3 + 135*‖w‖^2 + 114*‖w‖ + 30) / (360 * ‖w‖^6 * ‖w‖^3) :=
      div_le_div₀ (by positivity) hpoly (by positivity) hden
    refine h1.trans (le_of_eq ?_)
    rw [hr]
    field_simp
  rw [rr_eq hre]
  have hfinal : (43/100) / ‖w‖^6 = (43/100) * u^6 := by rw [hr]; field_simp
  rw [hfinal]
  calc ‖(w + 1/2) * (log (1 + 1/w) - logTaylor 7 (1/w))
        - (50*w^3 + 135*w^2 + 114*w + 30) / (360 * w^6 * (w+1)^3)‖
      ≤ ‖(w + 1/2) * (log (1 + 1/w) - logTaylor 7 (1/w))‖
        + ‖(50*w^3 + 135*w^2 + 114*w + 30) / (360 * w^6 * (w+1)^3)‖ := norm_sub_le _ _
    _ ≤ (u⁻¹ + 1/2) * ((5/28) * u^7) + (50*u^6 + 135*u^7 + 114*u^8 + 30*u^9)/360 := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul hhalf hE' (norm_nonneg _) (by positivity)) hfrac
    _ = u^6 * ((5/28) * (1 + u/2) + (50 + 135*u + 114*u^2 + 30*u^3)/360) := by
        field_simp
    _ ≤ u^6 * (43/100) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hu2 : u^2 ≤ 1/25 := by nlinarith
        have hu3 : u^3 ≤ 1/125 := by nlinarith
        linarith
    _ = (43/100) * u^6 := by ring

lemma norm_shift_lower {y : ℝ} (hy : 5 ≤ y) (j : ℕ) :
    y ≤ ‖((1/4:ℂ) + y * I) + j‖ ∧ 4 * y^4 * (j:ℝ)^2 ≤ ‖((1/4:ℂ) + y * I) + j‖^6 := by
  have hsq : ‖((1/4:ℂ) + y * I) + j‖^2 = (1/4 + j)^2 + y^2 := by
    rw [Complex.sq_norm, normSq_apply]; simp; ring
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hN : 0 ≤ ‖((1/4:ℂ) + y * I) + j‖ := norm_nonneg _
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ‖((1/4:ℂ) + y * I) + j‖ := ⟨_, rfl⟩
  rw [← hNdef] at hsq hN ⊢
  have h1 : y^2 + (j:ℝ)^2 ≤ N^2 := by rw [hsq]; nlinarith
  constructor
  · nlinarith
  · have h2 : (y^2 + (j:ℝ)^2)^3 ≤ (N^2)^3 := pow_le_pow_left₀ (by positivity) h1 3
    have h3 : 4 * y^4 * (j:ℝ)^2 ≤ (y^2 + (j:ℝ)^2)^3 := by
      have ha : 0 ≤ y^2 := by positivity
      have hb : 0 ≤ (j:ℝ)^2 := by positivity
      nlinarith [mul_nonneg ha (sq_nonneg (y^2 - (j:ℝ)^2/2)), mul_nonneg ha (mul_nonneg hb hb),
        mul_nonneg hb (mul_nonneg hb hb)]
    calc 4 * y^4 * (j:ℝ)^2 ≤ (y^2 + (j:ℝ)^2)^3 := h3
      _ ≤ (N^2)^3 := h2
      _ = N^6 := by ring

lemma rr_sum {y : ℝ} (hy : 5 ≤ y) :
    Summable (fun j : ℕ => rr (((1/4:ℂ) + y * I) + j)) ∧
    ‖∑' j : ℕ, rr (((1/4:ℂ) + y * I) + j)‖ ≤
      (43/100) / (4*y^4) * (Real.pi^2/6) + (43/100)/y^6 := by
  have hy0 : 0 < y := by linarith
  have hb : ∀ j : ℕ, ‖rr (((1/4:ℂ) + y * I) + j)‖ ≤
      (43/100) / (4*y^4) * (1/(j:ℝ)^2) + (if j = 0 then (43/100)/y^6 else 0) := by
    intro j
    obtain ⟨h1, h2⟩ := norm_shift_lower hy j
    have hre : 0 < (((1/4:ℂ) + y * I) + j).re := by
      simp
      positivity
    have h3 := rr_bound hre (by linarith)
    refine h3.trans ?_
    by_cases hj : j = 0
    · subst hj
      simp only [Nat.cast_zero, add_zero] at h1 ⊢
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, mul_zero,
        ↓reduceIte, zero_add]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_left₀ hy0.le h1 6
    · simp only [hj, ↓reduceIte, add_zero]
      have hjpos : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
      have h4 : (43/100) / (4*y^4) * (1/(j:ℝ)^2) = (43/100) / (4 * y^4 * (j:ℝ)^2) := by
        field_simp
      rw [h4]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
  have hg : HasSum (fun j : ℕ => (43/100) / (4*y^4) * (1/(j:ℝ)^2)
      + (if j = 0 then (43/100)/y^6 else 0))
      ((43/100) / (4*y^4) * (Real.pi^2/6) + (43/100)/y^6) :=
    (hasSum_zeta_two.mul_left _).add (hasSum_ite_eq 0 _)
  exact ⟨Summable.of_norm_bounded hg.summable hb, tsum_of_norm_bounded hg hb⟩

lemma arctan_bounds {v : ℝ} (hv : 0 < v) : v - v^3 ≤ Real.arctan v ∧ Real.arctan v ≤ v := by
  have h0 : 0 < Real.arctan v := Real.arctan_pos.mpr hv
  constructor
  · have h1 := (Real.sin_lt h0).le
    rw [Real.sin_arctan] at h1
    refine le_trans ?_ h1
    have h2 : Real.sqrt (1 + v^2) ≤ 1 + v^2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg v, sq_nonneg (v^2)]
    have h3 : 0 < Real.sqrt (1 + v^2) := by positivity
    rw [le_div_iff₀ h3]
    have h4 : v - v^3 ≤ v / (1 + v^2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg v, sq_nonneg (v^2), mul_pos hv (sq_pos_of_pos hv)]
    by_cases h5 : 0 ≤ v - v^3
    · calc (v - v^3) * Real.sqrt (1 + v^2) ≤ (v - v^3) * (1 + v^2) :=
          mul_le_mul_of_nonneg_left h2 h5
        _ ≤ v := by
          rw [le_div_iff₀ (by positivity)] at h4
          exact h4
    · rw [not_le] at h5
      nlinarith
  · have h1 := Real.le_tan h0.le (Real.arctan_lt_pi_div_two v)
    rwa [Real.tan_arctan] at h1

lemma log_bounds {u : ℝ} (hu : 0 < u) : u - u^2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u := by
  constructor
  · have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + u)
    refine le_trans ?_ h1
    have h2 : (1 + u)⁻¹ ≤ 1 - u + u^2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith [mul_pos hu (sq_pos_of_pos hu)]
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
    linarith

lemma Lf_im {y : ℝ} (hy : 5 ≤ y) :
    |(Lf ((1/4:ℂ) + y * I)).im - (y * Real.log y - y - Real.pi/8 + 1/(96*y))| ≤
      (1/100) / y^3 := by
  have hy0 : 0 < y := by linarith
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (1/4:ℂ) + y * I := ⟨_, rfl⟩
  rw [← hz]
  have hre : z.re = 1/4 := by rw [hz]; simp
  have him : z.im = y := by rw [hz]; simp
  have hns : normSq z = 1/16 + y^2 := by rw [normSq_apply, hre, him]; ring
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hre; simp at hre
  -- the argument
  have harg : arg z = Real.pi/2 - Real.arctan (1/(4*y)) := by
    have h1 : |arg z| < Real.pi/2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hre]; norm_num))
    rw [abs_lt] at h1
    have h2 := Real.arctan_tan h1.1 h1.2
    rw [tan_arg, hre, him] at h2
    have h3 : y / (1/4) = (1/(4*y))⁻¹ := by field_simp
    rw [h3, Real.arctan_inv_of_pos (by positivity)] at h2
    exact h2.symm
  -- the modulus
  have hlogre : (log z).re = Real.log y + Real.log (1 + 1/(16*y^2)) / 2 := by
    rw [log_re]
    have h1 : ‖z‖ = Real.sqrt (1/16 + y^2) := by
      rw [← hns, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [h1, Real.log_sqrt (by positivity)]
    have h2 : 1/16 + y^2 = y^2 * (1 + 1/(16*y^2)) := by field_simp; ring
    rw [h2, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hlogim : (log z).im = Real.pi/2 - Real.arctan (1/(4*y)) := by rw [log_im, harg]
  have hinv : (1/(12*z)).im = -(y / (12 * (1/16 + y^2))) := by
    rw [one_div, inv_im, map_mul, hns]
    simp only [mul_im, him]
    norm_num
    field_simp
    norm_num
  have hq : |(1/(360*z^3)).im| ≤ (1/360) / y^3 := by
    refine (abs_im_le_norm _).trans ?_
    rw [norm_div, norm_one, norm_mul, norm_pow, Complex.norm_ofNat]
    have h1 : y ≤ ‖z‖ := by
      have h2 : y^2 ≤ ‖z‖^2 := by rw [Complex.sq_norm, hns]; linarith
      exact le_of_sq_le_sq h2 (norm_nonneg _) |> fun h => by
        nlinarith [norm_nonneg z]
    have h3 : y^3 ≤ ‖z‖^3 := pow_le_pow_left₀ hy0.le h1 3
    rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hLf : (Lf z).im = y * Real.log y - y - Real.pi/8
      + (Real.arctan (1/(4*y)) / 4 + y * Real.log (1 + 1/(16*y^2)) / 2
          - y / (12 * (1/16 + y^2))) - (1/(360*z^3)).im := by
    unfold Lf
    simp only [sub_im, add_im, mul_im, hinv, hlogre, hlogim, hre, him, sub_re]
    norm_num
    ring
  rw [hLf]
  obtain ⟨hA1, hA2⟩ := arctan_bounds (v := 1/(4*y)) (by positivity)
  obtain ⟨hL1, hL2⟩ := log_bounds (u := 1/(16*y^2)) (by positivity)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1/y := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have e1 : 1/(4*y) = r/4 := by rw [hr]; field_simp
  have e2 : 1/(16*y^2) = r^2/16 := by rw [hr]; field_simp
  have e3 : 1/(96*y) = r/96 := by rw [hr]; field_simp
  have e4 : (1/360) / y^3 = r^3/360 := by rw [hr]; field_simp
  have e5 : (1/100) / y^3 = r^3/100 := by rw [hr]; field_simp
  have hyr : y * r = 1 := by rw [hr]; field_simp
  rw [e1] at hA1 hA2
  rw [e2] at hL1 hL2
  rw [e4] at hq
  rw [e1, e2, e3, e5]
  have hL1' : r/16 - r^3/256 ≤ y * Real.log (1 + r^2/16) := by
    have h := mul_le_mul_of_nonneg_left hL1 hy0.le
    have h2 : y * (r^2/16 - (r^2/16)^2) = r/16 - r^3/256 := by
      have : y * (r^2/16 - (r^2/16)^2) = (y*r) * (r/16 - r^3/256) := by ring
      rw [this, hyr, one_mul]
    linarith
  have hL2' : y * Real.log (1 + r^2/16) ≤ r/16 := by
    have h := mul_le_mul_of_nonneg_left hL2 hy0.le
    have h2 : y * (r^2/16) = r/16 := by
      have : y * (r^2/16) = (y*r) * (r/16) := by ring
      rw [this, hyr, one_mul]
    linarith
  have hF : y / (12 * (1/16 + y^2)) = r / (12 * (1 + r^2/16)) := by
    rw [hr]; field_simp; ring
  have hF1 : r/12 - r^3/192 ≤ r / (12 * (1 + r^2/16)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_pos hr0 (mul_pos hr0 hr0), mul_pos (mul_pos hr0 hr0) (mul_pos hr0 (mul_pos hr0 hr0))]
  have hF2 : r / (12 * (1 + r^2/16)) ≤ r/12 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hr0 (mul_pos hr0 hr0)]
  rw [hF]
  have hr3 : 0 < r^3 := by positivity
  rw [abs_le] at hq ⊢
  have hA1' : r/4 - r^3/64 ≤ Real.arctan (r/4) := by
    have : (r/4)^3 = r^3/64 := by ring
    linarith
  constructor <;> linarith [hq.1, hq.2]

lemma phase_of (c : ℝ) (hc : 0 < c) (W : ℂ) :
    ((c:ℂ) * exp W) / ((‖(c:ℂ) * exp W‖ : ℝ) : ℂ) = exp ((W.im : ℂ) * I) := by
  have h1 : ‖(c:ℂ) * exp W‖ = c * Real.exp W.re := by
    rw [norm_mul, norm_exp, Complex.norm_of_nonneg hc.le]
  have h2 : exp W = exp (W.re : ℂ) * exp ((W.im:ℂ) * I) := by
    rw [← exp_add, re_add_im]
  rw [h1, h2]
  push_cast
  have h3 : exp (W.re:ℂ) ≠ 0 := exp_ne_zero _
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

lemma final_numeric {y : ℝ} (hy : 5 ≤ y) :
    (1/100)/y^3 + ((43/100) / (4*y^4) * (Real.pi^2/6) + (43/100)/y^6) ≤ 1/(2*y)^3 := by
  have hy0 : 0 < y := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1/y := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr5 : r ≤ 1/5 := by
    rw [hr]; exact one_div_le_one_div_of_le (by norm_num) hy
  have e1 : (1/100)/y^3 = r^3/100 := by rw [hr]; field_simp
  have e2 : (43/100) / (4*y^4) = (43/400) * r^4 := by rw [hr]; field_simp; norm_num
  have e3 : (43/100)/y^6 = (43/100) * r^6 := by rw [hr]; field_simp
  have e4 : 1/(2*y)^3 = r^3/8 := by rw [hr]; field_simp; norm_num
  rw [e1, e2, e3, e4]
  have hpi : Real.pi^2/6 ≤ 10/6 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  have hr3 : 0 < r^3 := by positivity
  have h4 : r^4 ≤ r^3 * (1/5) := by
    have : r^4 = r^3 * r := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hr5 hr3.le
  have h3 : r^3 ≤ 1/125 := by
    have := pow_le_pow_left₀ hr0.le hr5 3
    norm_num at this ⊢
    exact this
  have h6 : r^6 ≤ r^3 * (1/125) := by
    have : r^6 = r^3 * r^3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h3 hr3.le
  have h7 : (43/400) * r^4 * (Real.pi^2/6) ≤ (43/400) * r^4 * (10/6) :=
    mul_le_mul_of_nonneg_left hpi (by positivity)
  linarith

end SP

open SP

theorem stirling_phase : ∀ t : ℝ, 10 ≤ t →
  ‖Complex.Gammaℝ (1/2 + t*Complex.I) / (‖Complex.Gammaℝ (1/2 + t*Complex.I)‖ : ℂ)
     - Complex.exp (((t/2*Real.log (t/(2*Real.pi)) - t/2 - Real.pi/8 + 1/(48*t) : ℝ) : ℂ) * Complex.I)‖ ≤ 1/t^3 := by
  intro t ht
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = t/2 := ⟨_, rfl⟩
  have hty : t = 2*y := by rw [hy]; ring
  have hy5 : 5 ≤ y := by rw [hy]; linarith
  have hy0 : 0 < y := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨hsum, hS⟩ := rr_sum hy5
  have hzre : 0 < ((1/4:ℂ) + y * I).re := by simp
  have hG := gamma_stirling hzre hsum
  obtain ⟨S, hSdef⟩ : ∃ S : ℂ, S = ∑' j : ℕ, rr (((1/4:ℂ) + y * I) + j) := ⟨_, rfl⟩
  rw [← hSdef] at hG hS
  obtain ⟨W, hW⟩ : ∃ W : ℂ, W = (Real.log Real.pi : ℂ) * (-((1/4:ℂ) + y * I))
      + (Lf ((1/4:ℂ) + y * I) + S) := ⟨_, rfl⟩
  have hGR : Gammaℝ (1/2 + t * I) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * exp W := by
    have e1 : (1/2 + (t:ℂ) * I) / 2 = (1/4:ℂ) + y * I := by rw [hy]; push_cast; ring
    have e2 : -(1/2 + (t:ℂ) * I) / 2 = -((1/4:ℂ) + y * I) := by rw [hy]; push_cast; ring
    have hpic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    rw [Gammaℝ_def, e1, e2, hG, cpow_def_of_ne_zero hpic, ← ofReal_log hpi.le, hW,
      Complex.exp_add ((Real.log Real.pi : ℂ) * _) _]
    ring
  rw [hGR, phase_of _ (by positivity) W]
  obtain ⟨T, hT⟩ : ∃ T : ℝ,
      T = t/2*Real.log (t/(2*Real.pi)) - t/2 - Real.pi/8 + 1/(48*t) := ⟨_, rfl⟩
  rw [← hT]
  have hdiff : ‖exp ((W.im:ℂ) * I) - exp ((T:ℂ) * I)‖ ≤ |W.im - T| := by
    have h1 : exp ((W.im:ℂ) * I) - exp ((T:ℂ) * I) =
        exp ((T:ℂ) * I) * (exp (I * ((W.im - T : ℝ):ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← exp_add]; congr 2; push_cast; ring
    rw [h1, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine hdiff.trans ?_
  have hWim : W.im = -(Real.log Real.pi * y) + (Lf ((1/4:ℂ) + y * I)).im + S.im := by
    rw [hW]; simp; ring
  have hTy : T = y * Real.log y - y - Real.pi/8 + 1/(96*y) - Real.log Real.pi * y := by
    rw [hT, hty]
    have h1 : 2*y/(2*Real.pi) = y/Real.pi := by field_simp
    rw [h1, Real.log_div hy0.ne' hpi.ne']
    field_simp; ring
  have hLf := Lf_im hy5
  have hSim : |S.im| ≤ ‖S‖ := abs_im_le_norm S
  have hfin := final_numeric hy5
  rw [← hty] at hfin
  calc |W.im - T| = |((Lf ((1/4:ℂ) + y * I)).im
        - (y * Real.log y - y - Real.pi/8 + 1/(96*y))) + S.im| := by
        rw [hWim, hTy]; congr 1; ring
    _ ≤ |(Lf ((1/4:ℂ) + y * I)).im - (y * Real.log y - y - Real.pi/8 + 1/(96*y))|
        + |S.im| := abs_add_le _ _
    _ ≤ (1/100)/y^3 + ((43/100) / (4*y^4) * (Real.pi^2/6) + (43/100)/y^6) :=
        add_le_add hLf (hSim.trans hS)
    _ ≤ 1/t^3 := hfin

end

namespace LZEM
open Complex Filter Set Topology Finset MeasureTheory
noncomputable section

/-- The Euler-Maclaurin tail of the Dirichlet series of zeta at a positive real `x`. -/
def tl (s : ℂ) (x : ℝ) : ℂ := (x:ℂ)^(1-s)/(s-1) + (x:ℂ)^(-s)/2 + s*(x:ℂ)^(-s-1)/12

/-- One panel: what `a^(-s)` lacks to equal the difference of two tails. -/
def gap (s : ℂ) (a : ℝ) : ℂ := (a:ℂ)^(-s) - (tl s a - tl s (a+1))

lemma kernel_bound (a x : ℝ) (h0 : a ≤ x) (h1 : x ≤ a+1) :
    |(x-a)^2*(a+1-x)^2/24| ≤ 1/384 := by
  have hu : 0 ≤ x - a := by linarith
  have hv : 0 ≤ a+1-x := by linarith
  have hp : 0 ≤ (x-a)*(a+1-x) := mul_nonneg hu hv
  have hq : (x-a)*(a+1-x) ≤ 1/4 := by nlinarith [sq_nonneg (2*x-2*a-1)]
  have e : (x-a)^2*(a+1-x)^2 = ((x-a)*(a+1-x))^2 := by ring
  rw [e, abs_of_nonneg (by positivity)]
  have h := pow_le_pow_left₀ hp hq 2
  norm_num at h
  linarith

theorem gap_eq_integral (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) (a : ℝ) (ha : 0 < a) :
    gap s a = -∫ x in a..a+1, (s*(s+1)*(s+2)*(s+3))*(x:ℂ)^(-s-4) *
      (((x-a)^2*(a+1-x)^2/24 : ℝ) : ℂ) := by
  have hpos : ∀ x ∈ uIcc a (a+1), 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact ha.trans_le hx.1
  have e0 : -s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have e1 : -s-1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have e2 : -s-2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have e3 : -s-3 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have e4 : 1-s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have e5 : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  have dP (x : ℝ) : HasDerivAt (fun x : ℝ => (x-a)^2*(a+1-x)^2/24)
      ((x-a)*(a+1-x)*(2*a+1-2*x)/12) x := by
    have h1 : HasDerivAt (fun x:ℝ => x - a) 1 x := (hasDerivAt_id' x).sub_const a
    have h2 : HasDerivAt (fun x:ℝ => a+1-x) (-1) x := (hasDerivAt_id' x).const_sub (a+1)
    have h := ((h1.pow 2).mul (h2.pow 2)).div_const 24
    have h' : HasDerivAt (fun x : ℝ => (x-a)^2*(a+1-x)^2/24) _ x := h
    exact h'.congr_deriv (by norm_num; ring)
  have dP1 (x : ℝ) : HasDerivAt (fun x : ℝ => (x-a)*(a+1-x)*(2*a+1-2*x)/12)
      (((a+1-x)^2 - 4*(x-a)*(a+1-x) + (x-a)^2)/12) x := by
    have h1 : HasDerivAt (fun x:ℝ => x - a) 1 x := (hasDerivAt_id' x).sub_const a
    have h2 : HasDerivAt (fun x:ℝ => a+1-x) (-1) x := (hasDerivAt_id' x).const_sub (a+1)
    have h3 : HasDerivAt (fun x:ℝ => 2*a+1-2*x) (-(2*1)) x :=
      ((hasDerivAt_id' x).const_mul 2).const_sub (2*a+1)
    have h := ((h1.mul h2).mul h3).div_const 12
    have h' : HasDerivAt (fun x : ℝ => (x-a)*(a+1-x)*(2*a+1-2*x)/12) _ x := h
    exact h'.congr_deriv (by simp only [Pi.mul_apply]; ring)
  have dP2 (x : ℝ) : HasDerivAt (fun x : ℝ => ((a+1-x)^2 - 4*(x-a)*(a+1-x) + (x-a)^2)/12)
      ((2*x-2*a-1)/2) x := by
    have h1 : HasDerivAt (fun x:ℝ => x - a) 1 x := (hasDerivAt_id' x).sub_const a
    have h2 : HasDerivAt (fun x:ℝ => a+1-x) (-1) x := (hasDerivAt_id' x).const_sub (a+1)
    have h := (((h2.pow 2).sub ((h1.const_mul 4).mul h2)).add (h1.pow 2)).div_const 12
    have h' : HasDerivAt (fun x : ℝ => ((a+1-x)^2 - 4*(x-a)*(a+1-x) + (x-a)^2)/12) _ x := h
    exact h'.congr_deriv (by norm_num; ring)
  have dP3 (x : ℝ) : HasDerivAt (fun x : ℝ => (2*x-2*a-1)/2) 1 x := by
    have h := ((((hasDerivAt_id' x).const_mul 2).sub_const (2*a)).sub_const 1).div_const 2
    have h' : HasDerivAt (fun x : ℝ => (2*x-2*a-1)/2) _ x := h
    exact h'.congr_deriv (by norm_num)
  have d0 (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x : ℝ => (x:ℂ)^(-s)) ((-s)*(x:ℂ)^(-s-1)) x :=
    hasDerivAt_ofReal_cpow_const hx.ne' e0
  have d1 (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x : ℝ => (-s)*(x:ℂ)^(-s-1))
      ((s*(s+1))*(x:ℂ)^(-s-2)) x := by
    have e := (hasDerivAt_ofReal_cpow_const hx.ne' e1).const_mul (-s)
    have he : (-s)*((-s-1)*(x:ℂ)^(-s-1-1)) = (s*(s+1))*(x:ℂ)^(-s-2) := by
      rw [show -s-1-1 = -s-2 by ring]; ring
    rwa [he] at e
  have d2 (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x : ℝ => (s*(s+1))*(x:ℂ)^(-s-2))
      ((-(s*(s+1)*(s+2)))*(x:ℂ)^(-s-3)) x := by
    have e := (hasDerivAt_ofReal_cpow_const hx.ne' e2).const_mul (s*(s+1))
    have he : (s*(s+1))*((-s-2)*(x:ℂ)^(-s-2-1)) = (-(s*(s+1)*(s+2)))*(x:ℂ)^(-s-3) := by
      rw [show -s-2-1 = -s-3 by ring]; ring
    rwa [he] at e
  have d3 (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x : ℝ => (-(s*(s+1)*(s+2)))*(x:ℂ)^(-s-3))
      ((s*(s+1)*(s+2)*(s+3))*(x:ℂ)^(-s-4)) x := by
    have e := (hasDerivAt_ofReal_cpow_const hx.ne' e3).const_mul (-(s*(s+1)*(s+2)))
    have he : (-(s*(s+1)*(s+2)))*((-s-3)*(x:ℂ)^(-s-3-1)) =
        (s*(s+1)*(s+2)*(s+3))*(x:ℂ)^(-s-4) := by
      rw [show -s-3-1 = -s-4 by ring]; ring
    rwa [he] at e
  have dF (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x : ℝ => -((x:ℂ)^(1-s)/(s-1)))
      ((x:ℂ)^(-s)) x := by
    have e := ((hasDerivAt_ofReal_cpow_const hx.ne' e4).div_const (s-1)).neg
    have he : -((1-s)*(x:ℂ)^(1-s-1)/(s-1)) = (x:ℂ)^(-s) := by
      rw [show 1-s-1 = -s by ring]; field_simp; ring
    rwa [he] at e
  have dΦ (x : ℝ) (hx : x ∈ uIcc a (a+1)) : HasDerivAt
      (fun x : ℝ => (-(s*(s+1)*(s+2)))*(x:ℂ)^(-s-3) * (((x-a)^2*(a+1-x)^2/24 : ℝ) : ℂ)
        - (s*(s+1))*(x:ℂ)^(-s-2) * (((x-a)*(a+1-x)*(2*a+1-2*x)/12 : ℝ) : ℂ)
        + (-s)*(x:ℂ)^(-s-1) * ((((a+1-x)^2 - 4*(x-a)*(a+1-x) + (x-a)^2)/12 : ℝ) : ℂ)
        - (x:ℂ)^(-s) * (((2*x-2*a-1)/2 : ℝ) : ℂ)
        + -((x:ℂ)^(1-s)/(s-1)))
      ((s*(s+1)*(s+2)*(s+3))*(x:ℂ)^(-s-4) * (((x-a)^2*(a+1-x)^2/24 : ℝ) : ℂ)) x := by
    have hx0 := hpos x hx
    have h := ((((d3 x hx0).mul (dP x).ofReal_comp).sub ((d2 x hx0).mul (dP1 x).ofReal_comp)).add
      ((d1 x hx0).mul (dP2 x).ofReal_comp)).sub ((d0 x hx0).mul (dP3 x).ofReal_comp) |>.add
        (dF x hx0)
    exact h.congr_deriv (by push_cast; ring)
  have hcont : ContinuousOn (fun x : ℝ => (s*(s+1)*(s+2)*(s+3))*(x:ℂ)^(-s-4) *
      (((x-a)^2*(a+1-x)^2/24 : ℝ) : ℂ)) (uIcc a (a+1)) := by
    apply ContinuousOn.mul
    · intro x hx
      exact ((Complex.continuousAt_ofReal_cpow_const x _ (.inr (hpos x hx).ne')).const_mul
        _).continuousWithinAt
    · exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt dΦ hcont.intervalIntegrable
  rw [hint]
  simp only [gap, tl]
  push_cast
  ring

theorem gap_norm_le (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) (a : ℝ) (ha : 0 < a) :
    ‖gap s a‖ ≤ ‖s*(s+1)*(s+2)*(s+3)‖/384 * ∫ x in a..a+1, x^(-s.re-4) := by
  have hpos : ∀ x ∈ uIcc a (a+1), 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact ha.trans_le hx.1
  have hg : ContinuousOn (fun x : ℝ => ‖s*(s+1)*(s+2)*(s+3)‖/384 * x^(-s.re-4))
      (uIcc a (a+1)) := fun x hx =>
    ((Real.continuousAt_rpow_const _ _ (.inl (hpos x hx).ne')).const_mul
      _).continuousWithinAt
  rw [gap_eq_integral s hs hs1 a ha, norm_neg, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ hg.intervalIntegrable
  filter_upwards with x hx
  have hx0 : 0 < x := ha.trans hx.1
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real,
    Real.norm_eq_abs]
  have hk := kernel_bound a x hx.1.le hx.2
  have e : (-s-4).re = -s.re-4 := by simp
  rw [e]
  have hC : 0 ≤ ‖s*(s+1)*(s+2)*(s+3)‖ * x^(-s.re-4) := by positivity
  calc ‖s*(s+1)*(s+2)*(s+3)‖ * x^(-s.re-4) * |(x-a)^2*(a+1-x)^2/24|
      ≤ ‖s*(s+1)*(s+2)*(s+3)‖ * x^(-s.re-4) * (1/384) := mul_le_mul_of_nonneg_left hk hC
    _ = _ := by ring

lemma int_rpow_eq (σ : ℝ) (hσ : 0 < σ) (a : ℝ) (ha : 0 < a) :
    ∫ x in a..a+1, x^(-σ-4) = (a^(-σ-3) - (a+1)^(-σ-3))/(σ+3) := by
  rw [integral_rpow (.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]
    intro hz; exact ha.not_ge hz.1⟩), show -σ-4+1 = -σ-3 by ring]
  have h3 : σ+3 ≠ 0 := by linarith
  have h3' : -σ-3 ≠ 0 := by linarith
  field_simp
  ring

lemma int_rpow_le (σ : ℝ) (hσ : 0 < σ) (a : ℝ) (ha : 0 < a) :
    ∫ x in a..a+1, x^(-σ-4) ≤ a^(-σ-4) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a+1)
    (C := a^(-σ-4)) (f := fun x : ℝ => x^(-σ-4)) (by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hx0 : 0 < x := ha.trans hx.1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      exact Real.rpow_le_rpow_of_nonpos ha hx.1.le (by linarith))
  rw [show |a+1-a| = 1 by norm_num, mul_one] at h
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)

theorem gap_sum (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun j : ℕ => ‖gap s ((N+j:ℕ):ℝ)‖) ∧
    ‖∑' j : ℕ, gap s ((N+j:ℕ):ℝ)‖ ≤
      ‖s*(s+1)*(s+2)*(s+3)‖/(384*(s.re+3)) * (N:ℝ)^(-s.re-3) := by
  let C := ‖s*(s+1)*(s+2)*(s+3)‖/(384*(s.re+3))
  let V (j : ℕ) : ℝ := C*((N+j:ℕ):ℝ)^(-s.re-3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hV (j : ℕ) : 0 ≤ V j := by dsimp [V]; positivity
  have one (j : ℕ) : ‖gap s ((N+j:ℕ):ℝ)‖ ≤ V j - V (j+1) := by
    have ha : (0:ℝ) < ((N+j:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < N+j)
    have h := gap_norm_le s hs hs1 _ ha
    rw [int_rpow_eq s.re hs _ ha] at h
    have e : (((N+j:ℕ):ℝ)+1) = ((N+(j+1):ℕ):ℝ) := by push_cast; ring
    rw [e] at h
    have h3 : s.re+3 ≠ 0 := by linarith
    convert h using 1
    dsimp [V, C]
    field_simp
  have blockBound (M : ℕ) : ∑ j ∈ range M, ‖gap s ((N+j:ℕ):ℝ)‖ ≤ V 0 := by
    calc
      _ ≤ ∑ j ∈ range M, (V j - V (j+1)) := sum_le_sum fun j _ => one j
      _ = V 0 - V M := by
        have eq := Finset.sum_range_sub V M
        rw [← neg_sub (V M), ← eq, ← Finset.sum_neg_distrib]
        apply sum_congr rfl
        intro k _
        abel
      _ ≤ _ := sub_le_self _ (hV _)
  have sm := summable_of_sum_range_le (fun j => norm_nonneg (gap s ((N+j:ℕ):ℝ))) blockBound
  refine ⟨sm, (norm_tsum_le_tsum_norm sm).trans ?_⟩
  simpa [V, C] using sm.tsum_le_of_sum_range_le blockBound

lemma cpow_tendsto (w : ℂ) (hw : w.re < 0) (N : ℕ) :
    Tendsto (fun M : ℕ => (((N+M:ℕ):ℝ):ℂ)^w) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h : Tendsto (fun M : ℕ => ((N+M:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun M => Nat.le_add_left M N) tendsto_id)
  have h' := (tendsto_rpow_neg_atTop (show 0 < -w.re by linarith)).comp h
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hp : (0:ℝ) < ((N+M:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < N+M)
  simp only [Function.comp]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp, neg_neg]

lemma gap_partial (s : ℂ) (N M : ℕ) :
    ∑ j ∈ range M, gap s ((N+j:ℕ):ℝ) =
      ∑ j ∈ range M, (((N+j:ℕ):ℝ):ℂ)^(-s) - (tl s (N:ℝ) - tl s ((N+M:ℕ):ℝ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    simp only [gap]
    have e : (((N+M:ℕ):ℝ)+1) = ((N+(M+1):ℕ):ℝ) := by push_cast; ring
    rw [e]
    ring

theorem zeta_em_right (s : ℂ) (hs : 1 < s.re) (m : ℕ) :
    riemannZeta s = ∑ n ∈ range m, ((n:ℂ)+1)^(-s) + tl s ((m+1:ℕ):ℝ)
      + ∑' j : ℕ, gap s (((m+1)+j:ℕ):ℝ) := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at hs
  let b : ℕ → ℂ := fun n => ((n:ℂ)+1)^(-s)
  have hb : Summable b := by
    have h := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.mpr hs)
    simpa [b, cpow_neg, one_div] using h
  have hval (j : ℕ) : b (j+m) = ((((m+1)+j:ℕ):ℝ):ℂ)^(-s) := by
    dsimp only [b]
    congr 1
    push_cast
    ring
  have hv : Summable (fun j => b (j+m)) := (summable_nat_add_iff m).2 hb
  have hz : riemannZeta s = ∑ n ∈ range m, b n + ∑' j, b (j+m) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simp_rw [one_div, ← cpow_neg]
    exact (hb.sum_add_tsum_nat_add m).symm
  have hsum := (gap_sum s (by linarith) hs1 (m+1) (by omega)).1.of_norm
  have htl : Tendsto (fun M : ℕ => tl s (((m+1)+M:ℕ):ℝ)) atTop (𝓝 0) := by
    have h1 := cpow_tendsto (1-s) (by simp; linarith) (m+1)
    have h2 := cpow_tendsto (-s) (by simp; linarith) (m+1)
    have h3 := cpow_tendsto (-s-1) (by simp; linarith) (m+1)
    have h := ((h1.div_const (s-1)).add (h2.div_const 2)).add ((h3.const_mul s).div_const 12)
    simpa [tl] using h
  have hlim : Tendsto (fun M : ℕ => ∑ j ∈ range M, b (j+m) - (tl s ((m+1:ℕ):ℝ)
      - tl s (((m+1)+M:ℕ):ℝ))) atTop (𝓝 (∑' j, b (j+m) - (tl s ((m+1:ℕ):ℝ) - 0))) :=
    hv.hasSum.tendsto_sum_nat.sub (tendsto_const_nhds.sub htl)
  have hts := tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat
    (hlim.congr (fun M => by
      rw [gap_partial]
      congr 1
      exact sum_congr rfl (fun j _ => hval j)))
  rw [hz, hts]
  ring

/-- The bounded quarter-plane on which the continuation is carried out. -/
def dom (R : ℝ) : Set ℂ := ({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}) ∩ Metric.ball 0 R

lemma dom_open (R : ℝ) : IsOpen (dom R) :=
  ((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_const continuous_im)).inter Metric.isOpen_ball

lemma dom_preconnected (R : ℝ) : IsPreconnected (dom R) :=
  (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).inter
    (convex_ball 0 R)).isPreconnected

lemma ne_one_of_dom {R : ℝ} {s : ℂ} (h : s ∈ dom R) : s ≠ 1 := by
  rintro rfl
  have := h.1.2
  simp at this

lemma tl_diff (a : ℝ) (ha : 0 < a) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun s => tl s a) s := by
  have ha' : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (a:ℂ)^(1-s)) s :=
    (differentiableAt_id.const_sub 1).const_cpow (.inl ha')
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (a:ℂ)^(-s)) s :=
    differentiableAt_id.neg.const_cpow (.inl ha')
  have h3 : DifferentiableAt ℂ (fun s : ℂ => (a:ℂ)^(-s-1)) s :=
    (differentiableAt_id.neg.sub_const 1).const_cpow (.inl ha')
  have h4 : DifferentiableAt ℂ (fun s : ℂ => s - 1) s := differentiableAt_id.sub_const 1
  exact ((h1.div h4 (sub_ne_zero.mpr hs)).add (h2.div_const 2)).add
    ((differentiableAt_id.mul h3).div_const 12)

lemma gap_diff (a : ℝ) (ha : 0 < a) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun s => gap s a) s := by
  have ha' : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (a:ℂ)^(-s)) s :=
    differentiableAt_id.neg.const_cpow (.inl ha')
  exact h2.sub ((tl_diff a ha hs).sub (tl_diff (a+1) (by linarith) hs))

lemma gap_uniform (R : ℝ) (N : ℕ) (hN : 1 ≤ N) (j : ℕ) (s : ℂ) (hs : s ∈ dom R) :
    ‖gap s ((N+j:ℕ):ℝ)‖ ≤ (R+3)^4/384 * ((j+N:ℕ):ℝ)^(-4:ℝ) := by
  have hre : 0 < s.re := hs.1.1
  have hR : ‖s‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hs.2
  have ha : (0:ℝ) < ((N+j:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < N+j)
  have ha1 : (1:ℝ) ≤ ((N+j:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ N+j)
  have h := gap_norm_le s hre (ne_one_of_dom hs) _ ha
  have hi := int_rpow_le s.re hre _ ha
  have hm : ((N+j:ℕ):ℝ)^(-s.re-4) ≤ ((N+j:ℕ):ℝ)^(-4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
  have hC : ‖s*(s+1)*(s+2)*(s+3)‖ ≤ (R+3)^4 := by
    have n0 := norm_nonneg s
    have n1 : ‖s+1‖ ≤ R+3 := (norm_add_le _ _).trans (by simp; linarith)
    have n2 : ‖s+2‖ ≤ R+3 := (norm_add_le _ _).trans (by simp; linarith)
    have n3 : ‖s+3‖ ≤ R+3 := (norm_add_le _ _).trans (by simp; linarith)
    have n4 : ‖s‖ ≤ R+3 := by linarith
    have hR3 : 0 ≤ R+3 := by linarith
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖s‖*‖s+1‖*‖s+2‖*‖s+3‖ ≤ (R+3)*(R+3)*(R+3)*(R+3) :=
          mul_le_mul (mul_le_mul (mul_le_mul n4 n1 (norm_nonneg _) hR3) n2 (norm_nonneg _)
            (mul_nonneg hR3 hR3)) n3 (norm_nonneg _) (mul_nonneg (mul_nonneg hR3 hR3) hR3)
      _ = (R+3)^4 := by ring
  rw [show ((j+N:ℕ):ℝ) = ((N+j:ℕ):ℝ) by push_cast; ring]
  calc ‖gap s ((N+j:ℕ):ℝ)‖ ≤ ‖s*(s+1)*(s+2)*(s+3)‖/384 * ∫ x in ((N+j:ℕ):ℝ)..((N+j:ℕ):ℝ)+1,
        x^(-s.re-4) := h
    _ ≤ (R+3)^4/384 * ((N+j:ℕ):ℝ)^(-4:ℝ) := by
      have hi' := hi.trans hm
      have h0 : 0 ≤ ∫ x in ((N+j:ℕ):ℝ)..((N+j:ℕ):ℝ)+1, x^(-s.re-4) := by
        apply intervalIntegral.integral_nonneg (by linarith)
        intro x hx
        exact Real.rpow_nonneg (ha.le.trans hx.1) _
      gcongr

theorem zeta_em (s : ℂ) (hre : 0 < s.re) (him : 0 < s.im) (m : ℕ) :
    ‖riemannZeta s - (∑ n ∈ range m, ((n:ℂ)+1)^(-s) + tl s ((m+1:ℕ):ℝ))‖ ≤
      ‖s*(s+1)*(s+2)*(s+3)‖/(384*(s.re+3)) * ((m+1:ℕ):ℝ)^(-s.re-3) := by
  set R : ℝ := ‖s‖ + 3 with hRdef
  have hsD : s ∈ dom R := by
    refine ⟨⟨hre, him⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hs1 : s ≠ 1 := ne_one_of_dom hsD
  let u : ℕ → ℝ := fun j => (R+3)^4/384 * ((j+(m+1):ℕ):ℝ)^(-4:ℝ)
  have hu : Summable u := by
    have h := (summable_nat_add_iff (m+1)).2 (Real.summable_nat_rpow.mpr (by norm_num : (-4:ℝ) < -1))
    exact h.mul_left _
  have hz : AnalyticOnNhd ℂ riemannZeta (dom R) :=
    (show DifferentiableOn ℂ riemannZeta (dom R) from fun _ h =>
      (differentiableAt_riemannZeta (ne_one_of_dom h)).differentiableWithinAt).analyticOnNhd
        (dom_open R)
  have hw := Complex.differentiableOn_tsum_of_summable_norm hu
    (fun j => (fun z hz => (gap_diff _ (by exact_mod_cast (by omega : 0 < (m+1)+j))
      (ne_one_of_dom hz)).differentiableWithinAt :
        DifferentiableOn ℂ (fun z => gap z (((m+1)+j:ℕ):ℝ)) (dom R)))
    (dom_open R) (fun j z hz => gap_uniform R (m+1) (by omega) j z hz)
  have hhead : DifferentiableOn ℂ (fun z : ℂ => ∑ n ∈ range m, ((n:ℂ)+1)^(-z)) (dom R) := by
    apply Differentiable.differentiableOn
    exact Differentiable.fun_sum (fun n _ => differentiable_id.neg.const_cpow
      (.inl (by exact_mod_cast (by omega : n+1 ≠ 0))))
  have htl : DifferentiableOn ℂ (fun z : ℂ => tl z ((m+1:ℕ):ℝ)) (dom R) := fun z hz =>
    (tl_diff _ (by exact_mod_cast (by omega : 0 < m+1)) (ne_one_of_dom hz)).differentiableWithinAt
  have hr := ((hhead.add htl).add hw).analyticOnNhd (dom_open R)
  let w : ℂ := ⟨2, 1⟩
  have hwD : w ∈ dom R := by
    refine ⟨⟨by norm_num [w], by norm_num [w]⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hi := Complex.sq_norm w
    norm_num [Complex.normSq_apply, w] at hi
    have := norm_nonneg s
    nlinarith [norm_nonneg w]
  have heq := hz.eqOn_of_preconnected_of_eventuallyEq hr (dom_preconnected R) hwD (by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1:ℝ) < w.re by norm_num [w])] with z hre'
    exact zeta_em_right z hre' m) hsD
  have hb := (gap_sum s hre hs1 (m+1) (by omega)).2
  have e : riemannZeta s - (∑ n ∈ range m, ((n:ℂ)+1)^(-s) + tl s ((m+1:ℕ):ℝ)) =
      ∑' j : ℕ, gap s (((m+1)+j:ℕ):ℝ) := by
    rw [heq]
    simp only [Pi.add_apply]
    ring
  rw [e]
  exact hb

end
end LZEM

section
namespace LZ

def S : ℤ := 2^64

structure Ball where
  x : ℤ
  y : ℤ
  r : ℤ
  deriving DecidableEq

def center (a : Ball) : ℂ := ⟨(a.x:ℝ),(a.y:ℝ)⟩

def L1 (z : ℂ) : ℝ := |z.re|+|z.im|

def Valid (a : Ball) (z : ℂ) : Prop := L1 ((S:ℂ)*z-center a) ≤ (a.r:ℝ)

def ceilDiv (a d : ℤ) : ℤ := -((-a)/d)

def add (a b : Ball) : Ball := ⟨a.x+b.x,a.y+b.y,a.r+b.r⟩
def neg (a : Ball) : Ball := ⟨-a.x,-a.y,a.r⟩
def scale (a : Ball) (n : ℤ) : Ball := ⟨a.x*n,a.y*n,a.r*|n|⟩
def divide (a : Ball) (n : ℤ) : Ball := ⟨a.x/n,a.y/n,ceilDiv a.r n+2⟩
def mul (a b : Ball) : Ball :=
  let e := (|a.x|+|a.y|)*b.r+(|b.x|+|b.y|)*a.r+a.r*b.r
  ⟨(a.x*b.x-a.y*b.y)/S,(a.x*b.y+a.y*b.x)/S,ceilDiv e S+2⟩

theorem S_pos : 0<S := by decide
theorem L1_nonneg (z : ℂ) : 0≤L1 z := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem L1_add (z w : ℂ) : L1 (z+w) ≤ L1 z + L1 w := by
  simp only [L1,Complex.add_re,Complex.add_im]
  linarith only [abs_add_le z.re w.re,abs_add_le z.im w.im]
@[simp] theorem L1_neg (z : ℂ) : L1 (-z)=L1 z := by simp [L1]
@[simp] theorem L1_zero : L1 0 = 0 := by simp [L1]
theorem L1_real_mul (t : ℝ) (z : ℂ) : L1 ((t:ℂ)*z) = |t| * L1 z := by
  simp [L1,Complex.mul_re,Complex.mul_im,abs_mul,mul_add]
theorem L1_mul (z w : ℂ) : L1 (z*w) ≤ L1 z*L1 w := by
  simp only [L1,Complex.mul_re,Complex.mul_im]
  have h₀ : |z.re*w.re-z.im*w.im| ≤ |z.re*w.re|+|z.im*w.im| := by
    simpa [sub_eq_add_neg] using abs_add_le (z.re*w.re) (-(z.im*w.im))
  have h := add_le_add h₀
    (abs_add_le (z.re*w.im) (z.im*w.re))
  simp only [abs_mul] at h
  nlinarith only [h]
theorem L1_center (a : Ball) : L1 (center a) = ((|a.x|+|a.y|:ℤ):ℝ) := by
  simp [L1,center]
theorem radius_nonneg {a : Ball} {z : ℂ} (ha : Valid a z) : 0≤a.r := by
  exact_mod_cast ((L1_nonneg _).trans ha)

theorem add_valid {a b : Ball} {z w : ℂ} (ha : Valid a z) (hb : Valid b w) :
    Valid (add a b) (z+w) := by
  have he : center (add a b) = center a + center b := by apply Complex.ext <;> simp [add,center]
  unfold Valid
  rw [he,show (S:ℂ)*(z+w)-(center a+center b) =
    ((S:ℂ)*z-center a)+((S:ℂ)*w-center b) by ring]
  simpa [add] using (L1_add _ _).trans (add_le_add ha hb)

theorem neg_valid {a : Ball} {z : ℂ} (ha : Valid a z) : Valid (neg a) (-z) := by
  have he : center (neg a) = -center a := by apply Complex.ext <;> simp [neg,center]
  unfold Valid
  rw [he,show (S:ℂ)*(-z)-(-center a) = -((S:ℂ)*z-center a) by ring,L1_neg]
  exact ha

theorem scale_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℤ) :
    Valid (scale a n) ((n:ℂ)*z) := by
  have he : center (scale a n) = ((n:ℝ):ℂ)*center a := by
    apply Complex.ext <;> simp [scale,center,Complex.mul_re,Complex.mul_im,mul_comm]
  unfold Valid
  rw [he,show (S:ℂ)*((n:ℂ)*z)-((n:ℝ):ℂ)*center a =
      ((n:ℝ):ℂ)*((S:ℂ)*z-center a) by push_cast; ring,L1_real_mul]
  simpa [scale,mul_comm] using mul_le_mul_of_nonneg_left ha (abs_nonneg (n:ℝ))

private theorem floor_bounds (a d : ℤ) (hd : 0<d) :
    0 ≤ (a:ℝ)/d-((a/d:ℤ):ℝ) ∧ (a:ℝ)/d-((a/d:ℤ):ℝ) ≤ 1 := by
  have h0 := Int.emod_nonneg a hd.ne'
  have h1 := Int.emod_lt_of_pos a hd
  have he := Int.emod_add_mul_ediv a d
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have he' : (a%d:ℤ) + (d:ℝ)*(a/d:ℤ) = (a:ℝ) := by exact_mod_cast he
  have h0' : (0:ℝ) ≤ (a%d:ℤ) := by exact_mod_cast h0
  have h1' : ((a%d:ℤ):ℝ) < d := by exact_mod_cast h1
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ hd').mpr
    linarith only [he',h0']
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hd').mpr
    linarith only [he',h1']

theorem ceilDiv_ge (a d : ℤ) (hd : 0<d) : (a:ℝ)/d ≤ (ceilDiv a d:ℝ) := by
  have h := (floor_bounds (-a) d hd).1
  simp only [Int.cast_neg,neg_div,ceilDiv] at h ⊢
  linarith

private theorem rounded_center (a b d : ℤ) (hd : 0<d) :
    L1 ((⟨(a:ℝ),(b:ℝ)⟩:ℂ)/(d:ℂ) - (⟨((a/d:ℤ):ℝ),((b/d:ℤ):ℝ)⟩:ℂ)) ≤ 2 := by
  have ha := floor_bounds a d hd
  have hb := floor_bounds b d hd
  have he : (d:ℂ) = ((d:ℝ):ℂ) := by simp
  rw [he]
  simp only [L1,Complex.sub_re,Complex.sub_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
    abs_of_nonneg ha.1,abs_of_nonneg hb.1]
  linarith only [ha.2,hb.2]

theorem L1_int_div (z : ℂ) (d : ℤ) (hd : 0<d) : L1 (z/(d:ℂ)) = L1 z / (d:ℝ) := by
  have he : (d:ℂ) = ((d:ℝ):ℂ) := by simp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [he]
  simp [L1,abs_div,abs_of_pos hd',add_div]

theorem divide_valid {a : Ball} {z : ℂ} (ha : Valid a z) (d : ℤ) (hd : 0<d) :
    Valid (divide a d) (z/(d:ℂ)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have herr := (div_le_div_iff_of_pos_right hd').2 ha
  have hrnd := rounded_center a.x a.y d hd
  change L1 (center a/(d:ℂ)-center (divide a d)) ≤ 2 at hrnd
  unfold Valid
  rw [show (S:ℂ)*(z/(d:ℂ))-center (divide a d) =
    ((S:ℂ)*z-center a)/(d:ℂ) + (center a/(d:ℂ)-center (divide a d)) by ring]
  refine (L1_add _ _).trans ?_
  rw [L1_int_div _ d hd]
  simpa [divide] using add_le_add (herr.trans (ceilDiv_ge a.r d hd)) hrnd

theorem mul_valid {a b : Ball} {z w : ℂ} (ha : Valid a z) (hb : Valid b w) :
    Valid (mul a b) (z*w) := by
  let u : ℂ := (S:ℂ)*z-center a
  let v : ℂ := (S:ℂ)*w-center b
  let e : ℤ := (|a.x|+|a.y|)*b.r+(|b.x|+|b.y|)*a.r+a.r*b.r
  have hrnd := rounded_center (a.x*b.x-a.y*b.y) (a.x*b.y+a.y*b.x) S S_pos
  have he : center a * center b = (⟨(a.x*b.x-a.y*b.y:ℤ),(a.x*b.y+a.y*b.x:ℤ)⟩:ℂ) := by
    apply Complex.ext <;> simp [center,Complex.mul_re,Complex.mul_im]
  rw [←he] at hrnd
  change L1 (center a*center b/(S:ℂ)-center (mul a b)) ≤ 2 at hrnd
  have hub : L1 (center a*v+center b*u+u*v) ≤ (e:ℝ) := by
    have h1 := (L1_mul (center a) v).trans (mul_le_mul_of_nonneg_left hb (L1_nonneg _))
    have h2 := (L1_mul (center b) u).trans (mul_le_mul_of_nonneg_left ha (L1_nonneg _))
    have h3 := (L1_mul u v).trans (mul_le_mul ha hb (L1_nonneg v) ((L1_nonneg _).trans ha))
    have h4 := (L1_add _ _).trans (add_le_add ((L1_add _ _).trans (add_le_add h1 h2)) h3)
    simpa [e,L1_center] using h4
  have hS : (0:ℝ)<S := by exact_mod_cast S_pos
  have hS' : (S:ℂ) ≠ 0 := by exact_mod_cast S_pos.ne'
  unfold Valid
  rw [show (S:ℂ)*(z*w)-center (mul a b) = (center a*v+center b*u+u*v)/(S:ℂ)
      +(center a*center b/(S:ℂ)-center (mul a b)) by dsimp [u,v]; field_simp; ring]
  refine (L1_add _ _).trans ?_
  rw [L1_int_div _ S S_pos]
  have h := (div_le_div_iff_of_pos_right hS).2 hub
  simpa [mul,e] using add_le_add (h.trans (ceilDiv_ge e S S_pos)) hrnd

def one : Ball := ⟨S,0,0⟩

theorem one_valid : Valid one 1 := by
  have he : center one = (S:ℂ) := by apply Complex.ext <;> simp [center,one]
  unfold Valid
  rw [he,mul_one,sub_self,L1_zero]
  simp [one]

def rat (q : ℚ) : Ball :=
  let w := (S:ℚ)*q
  let a := ⌊w⌋
  ⟨a,0,if w=(a:ℚ) then 0 else 1⟩

theorem rat_valid (q : ℚ) : Valid (rat q) (q:ℂ) := by
  let w : ℚ := (S:ℚ)*q
  have hlo := Int.floor_le w
  have hhi := Int.lt_floor_add_one w
  have hl : (⌊w⌋:ℝ) ≤ (S:ℝ)*(q:ℝ) := by exact_mod_cast hlo
  have hu : (S:ℝ)*(q:ℝ) < (⌊w⌋:ℝ)+1 := by exact_mod_cast hhi
  simp only [Valid,L1,rat,center,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im,Complex.ratCast_re,Complex.ratCast_im,
    mul_zero,zero_mul,sub_zero,add_zero,Int.cast_zero,abs_zero]
  change |(S:ℝ)*q - (⌊w⌋:ℝ)| ≤ ((if w=(⌊w⌋:ℚ) then 0 else 1 : ℤ):ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  split_ifs with he
  · have hr : (S:ℝ)*(q:ℝ) = (⌊w⌋:ℝ) := by exact_mod_cast he
    simp [hr]
  · simp only [Int.cast_one]
    linarith

def inflate (a : Ball) (r : ℤ) : Ball := ⟨a.x,a.y,a.r+r⟩

theorem inflate_valid {a : Ball} {z w : ℂ} (ha : Valid a z) (r : ℤ)
    (h : (S:ℝ)*L1 (w-z) ≤ (r:ℝ)) : Valid (inflate a r) w := by
  change L1 ((S:ℂ)*w-center a) ≤ ((a.r+r:ℤ):ℝ)
  have he : (S:ℂ)*w-center a = ((S:ℂ)*z-center a)+((S:ℝ):ℂ)*(w-z) := by push_cast; ring
  rw [he,Int.cast_add]
  refine (L1_add _ _).trans (add_le_add ha ?_)
  rw [L1_real_mul,abs_of_nonneg (by exact_mod_cast S_pos.le)]
  exact h

def withError (q e : ℚ) : Ball := inflate (rat q) ⌈(S:ℚ)*e⌉

theorem withError_valid (q e : ℚ) (z : ℂ) (hz : L1 (z-(q:ℂ)) ≤ (e:ℝ)) :
    Valid (withError q e) z := by
  apply inflate_valid (rat_valid q)
  refine (mul_le_mul_of_nonneg_left hz (by exact_mod_cast S_pos.le)).trans ?_
  exact_mod_cast Int.le_ceil ((S:ℚ)*e)

def powLoop (acc a : Ball) (n : ℕ) : Ball :=
  if hn : n=0 then acc else
    powLoop (if n%2=1 then mul acc a else acc) (mul a a) (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem powLoop_valid (n : ℕ) {acc a : Ball} {u z : ℂ} (hu : Valid acc u) (ha : Valid a z) :
    Valid (powLoop acc a n) (u * z^n) := by
  induction n using Nat.strong_induction_on generalizing acc a u z with
  | h n ih =>
    rw [powLoop]
    split_ifs with hn hp
    · subst n
      simpa using hu
    · have h := ih (n/2) (Nat.div_lt_self (by omega) (by decide))
        (mul_valid hu ha) (mul_valid ha ha)
      have he : u*z^n = (u*z)*(z*z)^(n/2) := by
        rw [← pow_two,← pow_mul]
        calc u*z^n = u*z^(2*(n/2)+1) := by congr 2; omega
             _ = _ := by rw [pow_succ]; ring
      rw [he]
      exact h
    · have h := ih (n/2) (Nat.div_lt_self (by omega) (by decide)) hu (mul_valid ha ha)
      have he : u*z^n = u*(z*z)^(n/2) := by
        rw [← pow_two,← pow_mul,show 2*(n/2)=n by omega]
      rw [he]
      exact h

def powNat (a : Ball) (n : ℕ) : Ball := powLoop one a n

theorem powNat_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℕ) :
    Valid (powNat a n) (z^n) := by simpa [powNat] using powLoop_valid n one_valid ha

/-- The signed endpoints can be certified directly from the integer real center. -/
theorem re_pos_of_valid {a : Ball} {z : ℂ} (ha : Valid a z) (h : a.r<a.x) : 0<z.re := by
  have hh : |(S:ℝ)*z.re-(a.x:ℝ)| ≤ (a.r:ℝ) := by
    have h' := (le_add_of_nonneg_right (abs_nonneg (((S:ℂ)*z-center a).im))).trans ha
    simpa [center,Complex.mul_re] using h'
  have hr : (a.r:ℝ)<a.x := by exact_mod_cast h
  have hS : (0:ℝ)<S := by exact_mod_cast S_pos
  exact pos_of_mul_pos_right (by linarith only [(abs_le.mp hh).1,hr] : 0<(S:ℝ)*z.re) hS.le

end LZ
end

section
namespace LZ
open Complex Finset

def oneBall : Ball := ⟨S,0,0⟩

theorem oneBall_valid : Valid oneBall 1 := by
  simp [Valid, L1, oneBall, center,Complex.sub_re,Complex.sub_im]

def expPartial (a : Ball) : ℕ → Ball × Ball
  | 0 => (oneBall,oneBall)
  | n+1 =>
    let old := expPartial a n
    let term := divide (mul old.1 a) ((n:ℤ)+1)
    (term,add old.2 term)

private theorem expPartial_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℕ) :
    Valid (expPartial a n).1 (z^n/n.factorial) ∧
    Valid (expPartial a n).2 (∑ k ∈ range (n+1), z^k/k.factorial) := by
  induction n with
  | zero => simpa [expPartial] using And.intro oneBall_valid oneBall_valid
  | succ n ih =>
    dsimp only [expPartial]
    have ht := divide_valid (mul_valid ih.1 ha) ((n:ℤ)+1) (by positivity)
    have he : (z^n/n.factorial)*z/((n:ℂ)+1) = z^(n+1)/(n+1).factorial := by
      push_cast
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
      field_simp
    push_cast at ht
    rw [he] at ht
    exact ⟨ht, by rw [sum_range_succ]; exact add_valid ih.2 ht⟩

/-- Rotate a real ball by i; projecting away its imaginary center preserves validity. -/
def imaginaryAxis (a : Ball) : Ball := ⟨0,a.x,a.r⟩

theorem imaginaryAxis_valid {a : Ball} {x : ℝ} (ha : Valid a (x:ℂ)) :
    Valid (imaginaryAxis a) (I*x) := by
  unfold Valid L1 at *
  simp only [imaginaryAxis,center,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,add_zero,zero_add,
    sub_zero,zero_sub,Int.cast_zero,abs_zero,abs_neg] at *
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans ha

def squareLoop (a : Ball) : ℕ → Ball
  | 0 => a
  | k+1 => let x := squareLoop a k; mul x x

theorem squareLoop_valid {a : Ball} {z : ℂ} (ha : Valid a z) (k : ℕ) :
    Valid (squareLoop a k) (z^(2^k:ℕ)) := by
  induction k with
  | zero => simpa [squareLoop] using ha
  | succ k ih =>
    simpa only [squareLoop,pow_succ 2 k,pow_mul,pow_two] using mul_valid ih ih

/-- A rational enclosure of log x on the dyadic unit interval. -/
def logSeries (n : ℕ) (x : ℚ) : ℚ :=
  2 * ∑ k ∈ range n, ((x-1)/(x+1))^(2*k+1) / (2*k+1)

def logError (n : ℕ) : ℚ := 2*(1/3)^(2*n+1)/(1-(1/3)^2)

theorem logSeries_enclosure (n : ℕ) (x : ℚ) (hx : 1 ≤ x) (hx' : x ≤ 2) :
    0 ≤ Real.log (x:ℝ) - (logSeries n x:ℝ) ∧
    Real.log (x:ℝ) - (logSeries n x:ℝ) ≤ (logError n:ℝ) := by
  have hxR : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hxR' : (x:ℝ) ≤ 2 := by exact_mod_cast hx'
  let u : ℝ := ((x:ℝ)-1)/((x:ℝ)+1)
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have hu : u ≤ 1/3 := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have h₁ : u < 1 := by linarith
  have hs : (1+u)/(1-u) = (x:ℝ) := by
    dsimp [u]
    field_simp
    ring
  have hlow := Real.sum_range_le_log_div hu₀ h₁ n
  have hhigh := Real.log_div_le_sum_range_add hu₀ h₁ n
  rw [hs] at hlow hhigh
  have he : u^(2*n+1)/(1-u^2) ≤ (logError n:ℝ)/2 := by
    have hsq : u^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hu₀ hu 2
    have hpos : 0 < 1-u^2 := by nlinarith only [hsq]
    simp only [logError]
    push_cast
    have hh : u^(2*n+1)/(1-u^2) ≤ (1/3:ℝ)^(2*n+1)/(1-(1/3:ℝ)^2) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hu₀ hu _) (by norm_num) (by linarith)
    exact hh.trans_eq (by ring)
  have hcast : (logSeries n x:ℝ) = 2 * ∑ k ∈ range n, u^(2*k+1)/(2*k+1) := by
    unfold logSeries u
    push_cast
    rfl
  rw [hcast]
  constructor <;> linarith only [hlow,hhigh,he]

end LZ
end

section
namespace LZ
open Complex Finset

lemma L1_ofReal (x : ℝ) : L1 (x:ℂ) = |x| := by simp [L1]

/-- Nine Taylor terms reach the scale 2^-64 when the argument is at most 1/64. -/
theorem exp_tail {z : ℂ} (hz : L1 z ≤ 1/64) :
    L1 (Complex.exp z - ∑ k ∈ range 9, z^k/k.factorial) ≤ (S:ℝ)⁻¹ := by
  have hzn : ‖z‖ ≤ 1/64 := (Complex.norm_le_abs_re_add_abs_im z).trans hz
  have he := Complex.exp_bound (hzn.trans (by norm_num)) (n:=9) (by decide)
  have hw2 : L1 (Complex.exp z - ∑ k ∈ range 9, z^k/k.factorial) ≤
      2*‖Complex.exp z - ∑ k ∈ range 9, z^k/k.factorial‖ := by
    have hr := Complex.abs_re_le_norm (Complex.exp z - ∑ k ∈ range 9, z^k/k.factorial)
    have hi := Complex.abs_im_le_norm (Complex.exp z - ∑ k ∈ range 9, z^k/k.factorial)
    unfold L1
    linarith only [hr,hi]
  have hp : ‖z‖^(9:ℕ) ≤ (1/64:ℝ)^(9:ℕ) := pow_le_pow_left₀ (norm_nonneg _) hzn 9
  have hK : ((Nat.succ 9 : ℕ) : ℝ) * ((Nat.factorial 9 : ℝ) * ((9:ℕ):ℝ))⁻¹ = 10/3265920 := by
    norm_num [Nat.factorial]
  rw [hK] at he
  refine hw2.trans ?_
  have h1 : ‖z‖^(9:ℕ) * (10/3265920) ≤ (1/64:ℝ)^(9:ℕ) * (10/3265920) :=
    mul_le_mul_of_nonneg_right hp (by norm_num)
  have h2 : 2*((1/64:ℝ)^(9:ℕ) * (10/3265920)) ≤ (S:ℝ)⁻¹ := by norm_num [S]
  linarith

def expSmall (a : Ball) : Ball := inflate (expPartial a 8).2 1

theorem L1_le_of_test {a : Ball} {z : ℂ} (ha : Valid a z)
    (ht : 64*(|a.x|+|a.y|+a.r) ≤ S) : L1 z ≤ 1/64 := by
  have hS : 0<(S:ℝ) := by exact_mod_cast S_pos
  have hh := (L1_add ((S:ℂ)*z-center a) (center a)).trans (add_le_add ha le_rfl)
  rw [sub_add_cancel,L1_center] at hh
  have hc : L1 ((S:ℂ)*z) = (S:ℝ)*L1 z := by
    rw [show (S:ℂ) = ((S:ℝ):ℂ) by simp,L1_real_mul,abs_of_pos hS]
  rw [hc] at hh
  have ht' : (((64*(|a.x|+|a.y|+a.r):ℤ):ℝ)) ≤ (S:ℝ) := by exact_mod_cast ht
  push_cast at ht' hh
  have h3 : (S:ℝ)*L1 z ≤ (S:ℝ)*(1/64) := by linarith only [hh,ht']
  exact le_of_mul_le_mul_left h3 hS

theorem expSmall_valid {a : Ball} {z : ℂ} (ha : Valid a z)
    (ht : 64*(|a.x|+|a.y|+a.r) ≤ S) : Valid (expSmall a) (Complex.exp z) := by
  have hp := (expPartial_valid ha 8).2
  have htail := exp_tail (L1_le_of_test ha ht)
  have hS : 0<(S:ℝ) := by exact_mod_cast S_pos
  have hh := (mul_le_mul_of_nonneg_left htail hS.le).trans_eq (mul_inv_cancel₀ hS.ne')
  exact inflate_valid hp 1 (by rw [Int.cast_one]; exact hh)

/-- The exponential of a ball of any size: divide by 2^k, sum nine Taylor terms, square k times. -/
def expK (k : ℕ) (a : Ball) : Ball := squareLoop (expSmall (divide a (2^k))) k

def expGuard (k : ℕ) (a : Ball) : Prop :=
  64*(|(divide a (2^k)).x|+|(divide a (2^k)).y|+(divide a (2^k)).r) ≤ S

instance (k : ℕ) (a : Ball) : Decidable (expGuard k a) := by unfold expGuard; infer_instance

theorem expK_valid {a : Ball} {z : ℂ} (ha : Valid a z) (k : ℕ) (hg : expGuard k a) :
    Valid (expK k a) (Complex.exp z) := by
  have hpos : (0:ℤ) < 2^k := by positivity
  have h := squareLoop_valid (expSmall_valid (divide_valid ha (2^k) hpos) hg) k
  rw [← Complex.exp_nat_mul] at h
  have e : ((2^k:ℕ):ℂ) * (z/((2^k:ℤ):ℂ)) = z := by
    push_cast
    field_simp
  rw [e] at h
  exact h

theorem withError_real (q e : ℚ) (x : ℝ) (h : |x - (q:ℝ)| ≤ (e:ℝ)) :
    Valid (withError q e) (x:ℂ) := by
  apply withError_valid
  have e1 : ((x:ℂ) - (q:ℂ)) = ((x - (q:ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [e1, L1_ofReal]
  exact h

def log14 (q : ℚ) : Ball := withError (logSeries 14 q) (logError 14)

theorem log14_valid (q : ℚ) (h0 : 1≤q) (h1 : q≤2) :
    Valid (log14 q) (Real.log (q:ℝ):ℂ) := by
  apply withError_real
  have h := logSeries_enclosure 14 q h0 h1
  rw [abs_of_nonneg h.1]
  exact h.2

/-- The logarithm of a rational `t ≥ 1`: `t = 2^k * m` with `1 ≤ m ≤ 2`. -/
def logQ (t : ℚ) : Ball :=
  add (scale (log14 2) ((⌊t⌋.toNat).log2 : ℕ)) (log14 (t/2^(⌊t⌋.toNat).log2))

def logQGuard (t : ℚ) : Prop := 1 ≤ t/2^(⌊t⌋.toNat).log2 ∧ t/2^(⌊t⌋.toNat).log2 ≤ 2

instance (t : ℚ) : Decidable (logQGuard t) := by unfold logQGuard; infer_instance

theorem logQ_valid (t : ℚ) (h : logQGuard t) : Valid (logQ t) (Real.log (t:ℝ):ℂ) := by
  obtain ⟨hm0, hm1⟩ := h
  have hv := add_valid
    (scale_valid (log14_valid 2 (by norm_num) (by norm_num)) (((⌊t⌋.toNat).log2 : ℕ) : ℤ))
    (log14_valid (t/2^(⌊t⌋.toNat).log2) hm0 hm1)
  have hp : 0<((t/2^(⌊t⌋.toNat).log2 : ℚ):ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ)<1) hm0)
  have he : (t:ℝ)=2^(⌊t⌋.toNat).log2*((t/2^(⌊t⌋.toNat).log2 : ℚ):ℝ) := by
    push_cast
    field_simp
  have hl : Real.log (t:ℝ) = ((⌊t⌋.toNat).log2 : ℝ) * Real.log 2
      + Real.log ((t/2^(⌊t⌋.toNat).log2 : ℚ):ℝ) := by
    nth_rw 1 [he]
    rw [Real.log_mul (by positivity) hp.ne', Real.log_pow]
  rw [hl]
  unfold logQ
  convert hv using 1
  push_cast
  ring

def xy (x y : ℚ) : Ball := add (rat x) (imaginaryAxis (rat y))

theorem xy_valid (x y : ℚ) : Valid (xy x y) (⟨(x:ℝ),(y:ℝ)⟩ : ℂ) := by
  have hy : Valid (rat y) ((y:ℝ):ℂ) := by simpa using rat_valid y
  have h := add_valid (rat_valid x) (imaginaryAxis_valid hy)
  unfold xy
  convert h using 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

def zero : Ball := ⟨0,0,0⟩

theorem zero_valid : Valid zero 0 := by simp [zero,Valid,L1,center]

def high (a : Ball) : ℤ := |a.x|+|a.y|+a.r

theorem norm_high {a : Ball} {z : ℂ} (ha : Valid a z) : (S:ℝ)*‖z‖ ≤ (high a:ℝ) := by
  have hS : (0:ℝ)<S := by exact_mod_cast S_pos
  have H : ‖(S:ℂ)*z-center a‖ ≤ (a.r:ℝ) := (Complex.norm_le_abs_re_add_abs_im _).trans ha
  have hg : ‖(S:ℂ)*z‖ = (S:ℝ)*‖z‖ := by rw [norm_mul,Complex.norm_intCast,abs_of_pos hS]
  have hB := norm_sub_norm_le ((S:ℂ)*z) (center a)
  rw [hg] at hB
  have hAB := Complex.norm_le_abs_re_add_abs_im (center a)
  change ‖center a‖ ≤ |(a.x:ℝ)|+|(a.y:ℝ)| at hAB
  simp only [high,Int.cast_add,Int.cast_abs]
  linarith only [H,hB,hAB]

theorem re_close {a : Ball} {z : ℂ} (ha : Valid a z) : |(S:ℝ)*z.re-(a.x:ℝ)| ≤ (a.r:ℝ) := by
  have h' := (le_add_of_nonneg_right (abs_nonneg (((S:ℂ)*z-center a).im))).trans ha
  simpa [center,Complex.mul_re] using h'

/-! The constants pi and log (2 pi). -/

def piBall : Ball := withError (3141592653589793238465/1000000000000000000000)
  (5/1000000000000000000000)

theorem piBall_valid : Valid piBall (Real.pi : ℂ) := by
  apply withError_real
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [abs_le]
  constructor
  · push_cast
    norm_num at h1 ⊢
    linarith
  · push_cast
    norm_num at h2 ⊢
    linarith

def piLo : ℚ := 314159265358979323846/200000000000000000000
def piHi : ℚ := 314159265358979323847/200000000000000000000

def log2piBall : Ball := add (scale (log14 2) 2)
  (withError (logSeries 14 piLo) (logSeries 14 piHi - logSeries 14 piLo + logError 14))

theorem log2piBall_valid : Valid log2piBall (Real.log (2*Real.pi) : ℂ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have ha0 : (1:ℚ) ≤ piLo := by norm_num [piLo]
  have ha1 : piLo ≤ 2 := by norm_num [piLo]
  have hb0 : (1:ℚ) ≤ piHi := by norm_num [piHi]
  have hb1 : piHi ≤ 2 := by norm_num [piHi]
  have la := logSeries_enclosure 14 piLo ha0 ha1
  have lb := logSeries_enclosure 14 piHi hb0 hb1
  have hlo : ((piLo:ℚ):ℝ) ≤ Real.pi/2 := by
    simp only [piLo]
    push_cast
    norm_num at h1 ⊢
    linarith
  have hhi : Real.pi/2 ≤ ((piHi:ℚ):ℝ) := by
    simp only [piHi]
    push_cast
    norm_num at h2 ⊢
    linarith
  have hpos : (0:ℝ) < ((piLo:ℚ):ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) ha0)
  have hpi2 : (0:ℝ) < Real.pi/2 := by positivity
  have m1 : Real.log ((piLo:ℚ):ℝ) ≤ Real.log (Real.pi/2) := Real.log_le_log hpos hlo
  have m2 : Real.log (Real.pi/2) ≤ Real.log ((piHi:ℚ):ℝ) := Real.log_le_log hpi2 hhi
  have hw : Valid (withError (logSeries 14 piLo)
      (logSeries 14 piHi - logSeries 14 piLo + logError 14)) (Real.log (Real.pi/2) : ℂ) := by
    apply withError_real
    rw [abs_le]
    push_cast
    constructor <;> linarith [la.1, la.2, lb.1, lb.2]
  have hv := add_valid (scale_valid (log14_valid 2 (by norm_num) (by norm_num)) 2) hw
  have hl : Real.log (2*Real.pi) = 2*Real.log 2 + Real.log (Real.pi/2) := by
    rw [show 2*Real.pi = 2^2*(Real.pi/2) by ring, Real.log_mul (by positivity) hpi2.ne',
      Real.log_pow]
    push_cast
    ring
  rw [hl]
  unfold log2piBall
  convert hv using 1
  push_cast
  ring

/-! The Stirling phase. -/

/-- The Stirling form of the Riemann-Siegel theta function. -/
noncomputable def thetaR (t : ℝ) : ℝ :=
  t/2*Real.log (t/(2*Real.pi)) - t/2 - Real.pi/8 + 1/(48*t)

def thetaBall (t : ℚ) : Ball :=
  add (add (mul (rat (t/2)) (add (logQ t) (neg log2piBall))) (rat (-t/2 + 1/(48*t))))
    (neg (divide piBall 8))

theorem thetaBall_valid (t : ℚ) (ht : 0 < t) (h : logQGuard t) :
    Valid (thetaBall t) ((thetaR (t:ℝ) : ℝ) : ℂ) := by
  have hv := add_valid (add_valid (mul_valid (rat_valid (t/2))
    (add_valid (logQ_valid t h) (neg_valid log2piBall_valid))) (rat_valid (-t/2 + 1/(48*t))))
    (neg_valid (divide_valid piBall_valid 8 (by decide)))
  have htr : (0:ℝ) < (t:ℝ) := by exact_mod_cast ht
  have hl : Real.log ((t:ℝ)/(2*Real.pi)) = Real.log (t:ℝ) - Real.log (2*Real.pi) :=
    Real.log_div htr.ne' (by positivity)
  unfold thetaBall
  convert hv using 1
  unfold thetaR
  rw [hl]
  push_cast
  ring

def phaseBall (k : ℕ) (t : ℚ) : Ball := expK k (imaginaryAxis (thetaBall t))

theorem phaseBall_valid (k : ℕ) (t : ℚ) (ht : 0 < t) (h : logQGuard t)
    (hg : expGuard k (imaginaryAxis (thetaBall t))) :
    Valid (phaseBall k t) (Complex.exp (((thetaR (t:ℝ) : ℝ) : ℂ) * I)) := by
  have hv := expK_valid (imaginaryAxis_valid (thetaBall_valid t ht h)) k hg
  rwa [mul_comm] at hv

/-! The Dirichlet terms and the Euler-Maclaurin tail. -/

/-- The point `1/2 + i t` on the critical line. -/
noncomputable def sC (t : ℝ) : ℂ := 1/2 + (t:ℂ)*I

def sNeg (t : ℚ) : Ball := xy (-1/2) (-t)

theorem sNeg_valid (t : ℚ) : Valid (sNeg t) (-(sC (t:ℝ))) := by
  have h := xy_valid (-1/2) (-t)
  unfold sNeg
  convert h using 1
  apply Complex.ext <;> simp [sC] <;> norm_num

def term (lg : ℕ → Ball) (k : ℕ) (t : ℚ) (n : ℕ) : Ball := expK k (mul (sNeg t) (lg n))

theorem term_valid (lg : ℕ → Ball) (k : ℕ) (t : ℚ) (n : ℕ) (hn : 1 ≤ n)
    (hl : Valid (lg n) (Real.log n : ℂ)) (hg : expGuard k (mul (sNeg t) (lg n))) :
    Valid (term lg k t n) ((n:ℂ)^(-(sC (t:ℝ)))) := by
  have hv := expK_valid (mul_valid (sNeg_valid t) hl) k hg
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log, mul_comm]
  exact hv

def headSum (lg : ℕ → Ball) (k : ℕ) (t : ℚ) : ℕ → Ball
  | 0 => zero
  | n+1 => add (headSum lg k t n) (term lg k t (n+1))

theorem headSum_valid (lg : ℕ → Ball) (k : ℕ) (t : ℚ) (M : ℕ)
    (hl : ∀ n, n < M → Valid (lg (n+1)) (Real.log ((n+1:ℕ):ℝ) : ℂ))
    (hg : ∀ n, n < M → expGuard k (mul (sNeg t) (lg (n+1)))) :
    Valid (headSum lg k t M) (∑ n ∈ range M, ((n:ℂ)+1)^(-(sC (t:ℝ)))) := by
  induction M with
  | zero => simpa [headSum] using zero_valid
  | succ M ih =>
    rw [sum_range_succ]
    have ht := term_valid lg k t (M+1) (by omega) (hl M (by omega)) (hg M (by omega))
    push_cast at ht
    exact add_valid (ih (fun n hn => hl n (by omega)) (fun n hn => hg n (by omega))) ht

def tailCoef (t : ℚ) (N : ℕ) : Ball :=
  xy (1/2 - (N:ℚ)/2/(1/4+t^2) + 1/(24*N)) (-(N:ℚ)*t/(1/4+t^2) + t/(12*N))

lemma tl_factor (s c x : ℂ) (hx : x ≠ 0) (hs1 : s - 1 ≠ 0)
    (key : c * ((s-1) * (12*x)) = 12*x*x + 6*x*(s-1) + s*(s-1)) :
    x/(s-1) + 1/2 + s/(12*x) = c := by
  field_simp
  linear_combination (-2 : ℂ) * key

theorem tl_eq (t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    LZEM.tl (sC t) ((N:ℕ):ℝ) = (N:ℂ)^(-(sC t)) *
      (⟨1/2 - (N:ℝ)/2/(1/4+t^2) + 1/(24*N), -(N:ℝ)*t/(1/4+t^2) + t/(12*N)⟩ : ℂ) := by
  have hx : (N:ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hq : (1/4 + t^2 : ℝ) ≠ 0 := by positivity
  have hs1 : sC t - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [sC] at this
    norm_num at this
  have key : (⟨1/2 - (N:ℝ)/2/(1/4+t^2) + 1/(24*N), -(N:ℝ)*t/(1/4+t^2) + t/(12*N)⟩ : ℂ)
      * ((sC t - 1) * (12*(N:ℂ))) = 12*(N:ℂ)*(N:ℂ) + 6*(N:ℂ)*(sC t - 1) + sC t*(sC t - 1) := by
    apply Complex.ext
    · simp [sC]
      field_simp
      ring
    · simp [sC]
      field_simp
      ring
  have hc := tl_factor (sC t) _ (N:ℂ) hx hs1 key
  have e1 : (N:ℂ)^(1-(sC t)) = (N:ℂ) * (N:ℂ)^(-(sC t)) := by
    rw [show (1:ℂ)-(sC t) = 1 + -(sC t) by ring, Complex.cpow_add _ _ hx, Complex.cpow_one]
  have e2 : (N:ℂ)^(-(sC t)-1) = (N:ℂ)^(-(sC t)) / (N:ℂ) := by
    rw [show -(sC t)-1 = -(sC t) + -1 by ring, Complex.cpow_add _ _ hx, Complex.cpow_neg_one]
    rfl
  unfold LZEM.tl
  rw [Complex.ofReal_natCast, e1, e2, ← hc]
  field_simp

def zetaApprox (lg : ℕ → Ball) (k : ℕ) (t : ℚ) (N : ℕ) : Ball :=
  add (headSum lg k t (N-1)) (mul (term lg k t N) (tailCoef t N))

/-- The Euler-Maclaurin approximation of zeta at `1/2 + i t` with `N` terms. -/
noncomputable def approxC (t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ range (N-1), ((n:ℂ)+1)^(-(sC t)) + LZEM.tl (sC t) ((N:ℕ):ℝ)

theorem zetaApprox_valid (lg : ℕ → Ball) (k : ℕ) (t : ℚ) (N : ℕ) (hN : 1 ≤ N)
    (hl : ∀ n, 1 ≤ n → n ≤ N → Valid (lg n) (Real.log (n:ℝ) : ℂ))
    (hg : ∀ n, n < N → expGuard k (mul (sNeg t) (lg (n+1)))) :
    Valid (zetaApprox lg k t N) (approxC (t:ℝ) N) := by
  have hh := headSum_valid lg k t (N-1) (fun n hn => hl (n+1) (by omega) (by omega))
    (fun n hn => hg n (by omega))
  have hNN : N - 1 + 1 = N := by omega
  have ht := term_valid lg k t N hN (hl N hN le_rfl) (by
    have := hg (N-1) (by omega)
    rwa [hNN] at this)
  have hc := xy_valid (1/2 - (N:ℚ)/2/(1/4+t^2) + 1/(24*N)) (-(N:ℚ)*t/(1/4+t^2) + t/(12*N))
  have hv := add_valid hh (mul_valid ht hc)
  have ec : (⟨1/2 - (N:ℝ)/2/(1/4+(t:ℝ)^2) + 1/(24*N),
      -(N:ℝ)*(t:ℝ)/(1/4+(t:ℝ)^2) + (t:ℝ)/(12*N)⟩ : ℂ) =
      ⟨((1/2 - (N:ℚ)/2/(1/4+t^2) + 1/(24*N) : ℚ) : ℝ),
        ((-(N:ℚ)*t/(1/4+t^2) + t/(12*N) : ℚ) : ℝ)⟩ := by
    apply Complex.ext
    · dsimp only
      push_cast
      ring
    · dsimp only
      push_cast
      ring
  unfold zetaApprox approxC tailCoef
  rw [tl_eq (t:ℝ) N hN, ec]
  exact hv

/-! The remainder in rational form. -/

def emErr (t : ℚ) (N : ℕ) : ℚ := (t+1)^4/1344/((N:ℚ)^3 * (Nat.sqrt N : ℚ))

lemma norm_shift (t : ℝ) (ht : 6 ≤ t) (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 3) :
    ‖sC t + (c:ℂ)‖ ≤ t+1 := by
  have hre : (sC t + (c:ℂ)).re = 1/2 + c := by simp [sC]
  have him : (sC t + (c:ℂ)).im = t := by simp [sC]
  rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith

theorem emErr_bound (t : ℚ) (ht : 6 ≤ t) (N : ℕ) (hN : 1 ≤ N) :
    ‖sC (t:ℝ)*(sC (t:ℝ)+1)*(sC (t:ℝ)+2)*(sC (t:ℝ)+3)‖/(384*((sC (t:ℝ)).re+3))
      * ((N:ℕ):ℝ)^(-(sC (t:ℝ)).re-3) ≤ ((emErr t N : ℚ) : ℝ) := by
  have htr : (6:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
  have hre : (sC (t:ℝ)).re = 1/2 := by simp [sC]
  have n0 : ‖sC (t:ℝ)‖ ≤ (t:ℝ)+1 := by
    have := norm_shift (t:ℝ) htr 0 le_rfl (by norm_num)
    simpa using this
  have n1 : ‖sC (t:ℝ)+1‖ ≤ (t:ℝ)+1 := by
    have := norm_shift (t:ℝ) htr 1 (by norm_num) (by norm_num)
    simpa using this
  have n2 : ‖sC (t:ℝ)+2‖ ≤ (t:ℝ)+1 := by
    have := norm_shift (t:ℝ) htr 2 (by norm_num) (by norm_num)
    simpa using this
  have n3 : ‖sC (t:ℝ)+3‖ ≤ (t:ℝ)+1 := by
    have := norm_shift (t:ℝ) htr 3 (by norm_num) (by norm_num)
    simpa using this
  have hT : (0:ℝ) ≤ (t:ℝ)+1 := by linarith
  have hC : ‖sC (t:ℝ)*(sC (t:ℝ)+1)*(sC (t:ℝ)+2)*(sC (t:ℝ)+3)‖ ≤ ((t:ℝ)+1)^4 := by
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖sC (t:ℝ)‖*‖sC (t:ℝ)+1‖*‖sC (t:ℝ)+2‖*‖sC (t:ℝ)+3‖
        ≤ ((t:ℝ)+1)*((t:ℝ)+1)*((t:ℝ)+1)*((t:ℝ)+1) :=
          mul_le_mul (mul_le_mul (mul_le_mul n0 n1 (norm_nonneg _) hT) n2 (norm_nonneg _)
            (mul_nonneg hT hT)) n3 (norm_nonneg _) (mul_nonneg (mul_nonneg hT hT) hT)
      _ = ((t:ℝ)+1)^4 := by ring
  have hNr : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hk1 : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.mpr (by omega)
  have hkr : (1:ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast hk1
  have hk : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have := Nat.sqrt_le' N
    have h2 : ((Nat.sqrt N ^ 2 : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast this
    push_cast at h2
    exact h2
  have hpow : ((N:ℕ):ℝ)^(-(sC (t:ℝ)).re-3) = ((N:ℝ)^3 * Real.sqrt (N:ℝ))⁻¹ := by
    rw [hre, show (-(1/2:ℝ)-3) = -(3 + 1/2) by ring, Real.rpow_neg hNpos.le,
      Real.rpow_add hNpos, Real.sqrt_eq_rpow]
    norm_num
  rw [hpow, hre]
  have hden : (0:ℝ) < (N:ℝ)^3 * (Nat.sqrt N : ℝ) := by positivity
  have hden2 : (N:ℝ)^3 * (Nat.sqrt N : ℝ) ≤ (N:ℝ)^3 * Real.sqrt (N:ℝ) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have hinv : ((N:ℝ)^3 * Real.sqrt (N:ℝ))⁻¹ ≤ ((N:ℝ)^3 * (Nat.sqrt N : ℝ))⁻¹ :=
    inv_anti₀ hden hden2
  have e : ((emErr t N : ℚ) : ℝ) = ((t:ℝ)+1)^4/(384*(1/2+3)) * ((N:ℝ)^3 * (Nat.sqrt N : ℝ))⁻¹ := by
    unfold emErr
    push_cast
    field_simp
    ring
  rw [e]
  have h384 : (0:ℝ) < 384*(1/2+3) := by norm_num
  calc ‖sC (t:ℝ)*(sC (t:ℝ)+1)*(sC (t:ℝ)+2)*(sC (t:ℝ)+3)‖/(384*(1/2+3))
        * ((N:ℝ)^3 * Real.sqrt (N:ℝ))⁻¹
      ≤ ((t:ℝ)+1)^4/(384*(1/2+3)) * ((N:ℝ)^3 * Real.sqrt (N:ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC h384.le) (by positivity)
    _ ≤ ((t:ℝ)+1)^4/(384*(1/2+3)) * ((N:ℝ)^3 * (Nat.sqrt N : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)

/-! One point. -/

def W (lg : ℕ → Ball) (k : ℕ) (t : ℚ) (N : ℕ) : Ball :=
  mul (phaseBall k t) (zetaApprox lg k t N)

def finalOK (w : Ball) (t : ℚ) (N : ℕ) (sg : ℤ) : Prop :=
  ((high w : ℤ) : ℚ) + (S:ℚ) * emErr t N < t^3 * (((sg * w.x - w.r : ℤ) : ℚ) - (S:ℚ) * emErr t N)

instance (w : Ball) (t : ℚ) (N : ℕ) (sg : ℤ) : Decidable (finalOK w t N sg) := by
  unfold finalOK; infer_instance

/-- Everything the kernel checks at one height `t` with `N` terms and `k` squarings. -/
def pointOK (lg : ℕ → Ball) (k : ℕ) (t : ℚ) (N : ℕ) (sg : ℤ) : Prop :=
  10 ≤ t ∧ 1 ≤ N ∧ logQGuard t ∧
  (∀ n < N, expGuard k (mul (sNeg t) (lg (n+1)))) ∧
  expGuard k (imaginaryAxis (thetaBall t)) ∧
  finalOK (W lg k t N) t N sg

instance (lg : ℕ → Ball) (k : ℕ) (t : ℚ) (N : ℕ) (sg : ℤ) : Decidable (pointOK lg k t N sg) := by
  unfold pointOK; infer_instance

theorem point_zeta (lg : ℕ → Ball) (k : ℕ) (t : ℚ) (N : ℕ) (sg : ℤ) (hsg : sg = 1 ∨ sg = -1)
    (hlg : ∀ n, 1 ≤ n → n ≤ N → Valid (lg n) (Real.log (n:ℝ) : ℂ))
    (h : pointOK lg k t N sg) :
    ‖riemannZeta (sC (t:ℝ))‖ / (t:ℝ)^3 <
      (sg:ℝ) * (Complex.exp (((thetaR (t:ℝ) : ℝ) : ℂ) * I) * riemannZeta (sC (t:ℝ))).re := by
  obtain ⟨ht10, hN, hq, hterm, hphase, hfinal⟩ := h
  have ht0 : (0:ℚ) < t := by linarith
  have htr : (0:ℝ) < (t:ℝ) := by exact_mod_cast ht0
  have ht3 : (0:ℝ) < (t:ℝ)^3 := by positivity
  have hS : (0:ℝ) < (S:ℝ) := by exact_mod_cast S_pos
  have hW : Valid (W lg k t N) (Complex.exp (((thetaR (t:ℝ) : ℝ) : ℂ) * I) * approxC (t:ℝ) N) :=
    mul_valid (phaseBall_valid k t ht0 hq hphase) (zetaApprox_valid lg k t N hN hlg hterm)
  have hre : 0 < (sC (t:ℝ)).re := by simp [sC]
  have him : 0 < (sC (t:ℝ)).im := by simpa [sC] using htr
  have hem := (LZEM.zeta_em (sC (t:ℝ)) hre him (N-1)).trans
    (emErr_bound t (by linarith) (N-1+1) (by omega))
  rw [show N - 1 + 1 = N by omega] at hem
  set ζ := riemannZeta (sC (t:ℝ)) with hζ
  set u := Complex.exp (((thetaR (t:ℝ) : ℝ) : ℂ) * I) with hu
  set A := approxC (t:ℝ) N with hA
  set e : ℝ := ((emErr t N : ℚ) : ℝ) with he
  have hd : ‖ζ - A‖ ≤ e := hem
  have hun : ‖u‖ = 1 := by rw [hu]; exact Complex.norm_exp_ofReal_mul_I _
  have hsplit : u * ζ = u * A + u * (ζ - A) := by ring
  have hud : ‖u * (ζ - A)‖ ≤ e := by rw [norm_mul, hun, one_mul]; exact hd
  have hnorm : (S:ℝ) * ‖ζ‖ ≤ (high (W lg k t N) : ℝ) + (S:ℝ) * e := by
    have h1 : ‖ζ‖ = ‖u * ζ‖ := by rw [norm_mul, hun, one_mul]
    have h2 : ‖u * ζ‖ ≤ ‖u * A‖ + e := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith)
    have h3 := norm_high hW
    rw [h1]
    nlinarith
  have hreal : (((sg * (W lg k t N).x - (W lg k t N).r : ℤ)) : ℝ) - (S:ℝ) * e ≤
      (S:ℝ) * ((sg:ℝ) * (u * ζ).re) := by
    have hc := abs_le.mp (re_close hW)
    have hre2 : |(u * (ζ - A)).re| ≤ e := (Complex.abs_re_le_norm _).trans hud
    have hre3 := abs_le.mp hre2
    have hx : (u * ζ).re = (u * A).re + (u * (ζ - A)).re := by rw [hsplit, Complex.add_re]
    rw [hx]
    push_cast
    rcases hsg with rfl | rfl
    · push_cast
      nlinarith [hc.1, hc.2, hre3.1, hre3.2]
    · push_cast
      nlinarith [hc.1, hc.2, hre3.1, hre3.2]
  have hf : ((high (W lg k t N) : ℤ) : ℝ) + (S:ℝ) * e <
      (t:ℝ)^3 * ((((sg * (W lg k t N).x - (W lg k t N).r : ℤ)) : ℝ) - (S:ℝ) * e) := by
    have := hfinal
    unfold finalOK at this
    rw [he]
    exact_mod_cast this
  rw [div_lt_iff₀ ht3]
  have h4 : (S:ℝ) * ‖ζ‖ < (S:ℝ) * ((sg:ℝ) * (u * ζ).re * (t:ℝ)^3) := by
    calc (S:ℝ) * ‖ζ‖ ≤ (high (W lg k t N) : ℝ) + (S:ℝ) * e := hnorm
      _ < (t:ℝ)^3 * ((((sg * (W lg k t N).x - (W lg k t N).r : ℤ)) : ℝ) - (S:ℝ) * e) := hf
      _ ≤ (t:ℝ)^3 * ((S:ℝ) * ((sg:ℝ) * (u * ζ).re)) := mul_le_mul_of_nonneg_left hreal ht3.le
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left h4 hS.le

end LZ
end

section
namespace LZ

lemma completed_eq (t : ℝ) :
    completedRiemannZeta (1/2 + t*Complex.I)
      = Complex.Gammaℝ (1/2 + t*Complex.I) * riemannZeta (1/2 + t*Complex.I) := by
  have hre : (1/2 + t*Complex.I : ℂ).re = 1/2 := by simp
  have hs : (1/2 + t*Complex.I : ℂ) ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hG : Complex.Gammaℝ (1/2 + t*Complex.I) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hre]; norm_num)
  have h := (eq_div_iff hG).mp (riemannZeta_def_of_ne_zero hs)
  rw [← h, mul_comm]

/-- From the sign of `Re (exp (i ϑ) ζ)` to the sign of the completed zeta function, given that
the unit vector of `Gammaℝ` is within `1/t^3` of `exp (i ϑ)`. -/
lemma sign_transfer (t : ℝ) (ht : 10 ≤ t) (σ : ℝ) (hσ : |σ| = 1) (ϑ : ℝ)
    (hph : ‖Complex.Gammaℝ (1/2 + t*Complex.I) / (‖Complex.Gammaℝ (1/2 + t*Complex.I)‖ : ℂ)
      - Complex.exp ((ϑ : ℂ) * Complex.I)‖ ≤ 1/t^3)
    (hz : ‖riemannZeta (1/2 + t*Complex.I)‖ / t^3 <
      σ * (Complex.exp ((ϑ : ℂ) * Complex.I) * riemannZeta (1/2 + t*Complex.I)).re) :
    0 < σ * (completedRiemannZeta (1/2 + t*Complex.I)).re := by
  set s : ℂ := 1/2 + t*Complex.I with hs
  set G : ℂ := Complex.Gammaℝ s with hG
  set ζ : ℂ := riemannZeta s with hζ
  set e : ℂ := Complex.exp ((ϑ : ℂ) * Complex.I) with he
  have hre : s.re = 1/2 := by simp [hs]
  have hG0 : G ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hre]; norm_num)
  have hg : 0 < ‖G‖ := norm_pos_iff.mpr hG0
  have hg' : (‖G‖ : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have ht3 : 0 < t^3 := by positivity
  set δ : ℂ := G / (‖G‖ : ℂ) - e with hδ
  have hsplit : completedRiemannZeta s = (‖G‖ : ℂ) * (e * ζ + δ * ζ) := by
    rw [hs, completed_eq t, ← hs, ← hG, ← hζ, hδ]
    field_simp
    ring
  have hδζ : |(δ * ζ).re| ≤ ‖ζ‖ / t^3 := by
    calc |(δ * ζ).re| ≤ ‖δ * ζ‖ := Complex.abs_re_le_norm _
      _ = ‖δ‖ * ‖ζ‖ := norm_mul _ _
      _ ≤ 1/t^3 * ‖ζ‖ := mul_le_mul_of_nonneg_right hph (norm_nonneg _)
      _ = ‖ζ‖ / t^3 := by ring
  have hσδ : -(‖ζ‖ / t^3) ≤ σ * (δ * ζ).re := by
    have h1 : |σ * (δ * ζ).re| ≤ ‖ζ‖ / t^3 := by rw [abs_mul, hσ, one_mul]; exact hδζ
    exact (abs_le.mp h1).1
  rw [hsplit, Complex.re_ofReal_mul, Complex.add_re]
  have hpos : 0 < σ * (e * ζ).re + σ * (δ * ζ).re := by linarith
  have h2 : σ * (‖G‖ * ((e * ζ).re + (δ * ζ).re)) = ‖G‖ * (σ * (e * ζ).re + σ * (δ * ζ).re) := by
    ring
  rw [h2]
  exact mul_pos hg hpos

end LZ
end

section
namespace LZ

/-- Balls for `log n`, `1 ≤ n ≤ 80`, checked below against `logQ`. -/
def logTable : List Ball := [
⟨0,0,604764⟩,
⟨12786308645202634971,0,1209529⟩,
⟨20265819725292918949,0,1209530⟩,
⟨25572617290405269942,0,1814294⟩,
⟨29688889273197171982,0,1814295⟩,
⟨33052128370495553920,0,1814295⟩,
⟨35895706510057329514,0,1814295⟩,
⟨38358925935607904913,0,2419059⟩,
⟨40531639450585817210,0,2419060⟩,
⟨42475197918399806953,0,2419060⟩,
⟨44233360412869428357,0,2419060⟩,
⟨45838437015698188891,0,2419060⟩,
⟨47314964359118663005,0,2419060⟩,
⟨48682015155259964485,0,2419060⟩,
⟨49954708998490089481,0,2419060⟩,
⟨51145234580810539884,0,3023824⟩,
⟨52263561464023742108,0,3023825⟩,
⟨53317948095788452181,0,3023825⟩,
⟨54315312289337854716,0,3023825⟩,
⟨55261506563602441924,0,3023825⟩,
⟨56161526235350227834,0,3023825⟩,
⟨57019669058072063328,0,3023825⟩,
⟨57839659345841536479,0,3023825⟩,
⟨58624745660900823862,0,3023825⟩,
⟨59377778546394343964,0,3023825⟩,
⟨60101273004321297976,0,3023825⟩,
⟨60797459175878736151,0,3023825⟩,
⟨61468323800462599456,0,3023825⟩,
⟨62115644396229792556,0,3023825⟩,
⟨62741017643692724452,0,3023825⟩,
⟨63345883113530713137,0,3023825⟩,
⟨63931543226013174855,0,3628589⟩,
⟨64499180138162326618,0,3628590⟩,
⟨65049870109226377079,0,3628590⟩,
⟨65584595783254480866,0,3628590⟩,
⟨66104256740991087152,0,3628590⟩,
⟨66609678605721408223,0,3628590⟩,
⟨67101620934540489687,0,3628590⟩,
⟨67580784084411561267,0,3628590⟩,
⟨68047815208805076895,0,3628590⟩,
⟨68503313513770918241,0,3628590⟩,
⟨68947834880552862805,0,3628590⟩,
⟨69381895944205799095,0,3628590⟩,
⟨69805977703274698299,0,3628590⟩,
⟨70220528723782989193,0,3628590⟩,
⟨70625967991044171450,0,3628590⟩,
⟨71022687454751962909,0,3628590⟩,
⟨71411054306103458833,0,3628590⟩,
⟨71791413020114638457,0,3628590⟩,
⟨72164087191596978935,0,3628590⟩,
⟨72529381189316661058,0,3628590⟩,
⟨72887581649523932947,0,3628590⟩,
⟨73238958827214455416,0,3628590⟩,
⟨73583767821081371122,0,3628590⟩,
⟨73922249686066600315,0,3628590⟩,
⟨74254632445665234427,0,3628590⟩,
⟨74581132014630773526,0,3628590⟩,
⟨74901953041432427527,0,3628590⟩,
⟨75217289678696519394,0,3628590⟩,
⟨75527326288895359423,0,3628590⟩,
⟨75832238091706407124,0,3628590⟩,
⟨76132191758733348108,0,3628590⟩,
⟨76427345960643135675,0,3628590⟩,
⟨76717851871215809826,0,4233354⟩,
⟨77003853632315814299,0,4233355⟩,
⟨77285488783364961589,0,4233355⟩,
⟨77562888658520470341,0,4233355⟩,
⟨77836178754429012050,0,4233355⟩,
⟨78105479071134434740,0,4233355⟩,
⟨78370904428457115837,0,4233355⟩,
⟨78632564759932721287,0,4233355⟩,
⟨78890565386193722123,0,4233355⟩,
⟨79145007269495154671,0,4233355⟩,
⟨79395987250924043194,0,4233355⟩,
⟨79643598271687242225,0,4233355⟩,
⟨79887929579743124658,0,4233355⟩,
⟨80129066922926737241,0,4233355⟩,
⟨80367092729614196238,0,4233355⟩,
⟨80602086277878831827,0,4233355⟩,
⟨80834123854007711866,0,4233355⟩
]
def lgT (n : ℕ) : Ball := logTable.getD (n-1) zero

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def logCheck0 : ∀ n < 40, lgT (n+1) = logQ ((n+1:ℕ):ℚ) ∧ logQGuard ((n+1:ℕ):ℚ) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def logCheck1 : ∀ n < 40, lgT (n+41) = logQ ((n+41:ℕ):ℚ) ∧ logQGuard ((n+41:ℕ):ℚ) := by decide +kernel

theorem lgT_valid (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 80) :
    Valid (lgT n) (Real.log (n:ℝ) : ℂ) := by
  have key : lgT n = logQ ((n:ℕ):ℚ) ∧ logQGuard ((n:ℕ):ℚ) := by
    by_cases b0 : n ≤ 40
    · have h := logCheck0 (n-1) (by omega)
      rwa [show n - 1 + 1 = n by omega] at h
    have h := logCheck1 (n-41) (by omega)
    rwa [show n - 41 + 41 = n by omega] at h
  rw [key.1]
  have h := logQ_valid _ key.2
  simpa using h

/-- The heights, each with the number of terms of its Euler-Maclaurin sum. -/
def pts : List (ℚ × ℕ) := [
  (14, 6), (18, 4), (23, 5), (28, 5), (32, 9), (35, 7), (39, 9), (42, 10),
  (46, 9), (49, 14), (52, 11), (55, 11), (58, 13), (60, 18), (63, 11), (66, 16),
  (68, 16), (71, 16), (74, 14), (153/2, 24), (78, 19), (81, 15), (84, 22), (86, 19),
  (88, 25), (91, 16), (187/2, 23), (191/2, 32), (97, 21), (100, 20), (102, 24), (209/2, 28),
  (213/2, 27), (109, 19), (223/2, 42), (113, 26), (115, 29), (118, 25), (120, 25), (122, 36),
  (247/2, 38), (126, 23), (257/2, 29), (261/2, 36), (132, 31), (134, 39), (136, 25), (139, 37),
  (281/2, 43), (142, 35), (145, 28), (293/2, 40), (149, 34), (301/2, 57), (152, 36), (155, 29),
  (157, 46), (158, 52), (160, 36), (162, 37), (164, 34), (166, 46), (168, 45), (339/2, 64),
  (172, 30), (174, 49), (351/2, 48), (355/2, 44), (179, 49), (181, 37), (183, 38), (741/4, 80),
  (373/2, 53), (188, 43), (191, 38), (385/2, 62), (194, 47), (196, 53), (395/2, 62), (200, 36)
]
def tauQ (i : ℕ) : ℚ := if i < 80 then (pts.getD i (0, 1)).1 else 121 + (i:ℚ)
def Nn (i : ℕ) : ℕ := (pts.getD i (0, 1)).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def monoCheck : ∀ i < 80, tauQ i < tauQ (i+1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def endsCheck : tauQ 0 = 14 ∧ tauQ 79 = 200 ∧ ∀ i < 80, Nn i ≤ 80 := by decide +kernel

theorem tau_mono : StrictMono tauQ := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases h : i < 80
  · exact monoCheck i h
  · have h1 : ¬ (i+1 < 80) := by omega
    simp only [tauQ, if_neg h, if_neg h1]
    push_cast
    linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c0 : pointOK lgT 16 (tauQ 0) (Nn 0) ((-1)^(0+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c1 : pointOK lgT 16 (tauQ 1) (Nn 1) ((-1)^(1+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c2 : pointOK lgT 16 (tauQ 2) (Nn 2) ((-1)^(2+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c3 : pointOK lgT 16 (tauQ 3) (Nn 3) ((-1)^(3+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c4 : pointOK lgT 16 (tauQ 4) (Nn 4) ((-1)^(4+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c5 : pointOK lgT 16 (tauQ 5) (Nn 5) ((-1)^(5+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c6 : pointOK lgT 16 (tauQ 6) (Nn 6) ((-1)^(6+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c7 : pointOK lgT 16 (tauQ 7) (Nn 7) ((-1)^(7+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c8 : pointOK lgT 16 (tauQ 8) (Nn 8) ((-1)^(8+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c9 : pointOK lgT 16 (tauQ 9) (Nn 9) ((-1)^(9+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c10 : pointOK lgT 16 (tauQ 10) (Nn 10) ((-1)^(10+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c11 : pointOK lgT 16 (tauQ 11) (Nn 11) ((-1)^(11+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c12 : pointOK lgT 16 (tauQ 12) (Nn 12) ((-1)^(12+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c13 : pointOK lgT 16 (tauQ 13) (Nn 13) ((-1)^(13+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c14 : pointOK lgT 16 (tauQ 14) (Nn 14) ((-1)^(14+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c15 : pointOK lgT 16 (tauQ 15) (Nn 15) ((-1)^(15+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c16 : pointOK lgT 16 (tauQ 16) (Nn 16) ((-1)^(16+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c17 : pointOK lgT 16 (tauQ 17) (Nn 17) ((-1)^(17+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c18 : pointOK lgT 16 (tauQ 18) (Nn 18) ((-1)^(18+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c19 : pointOK lgT 16 (tauQ 19) (Nn 19) ((-1)^(19+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c20 : pointOK lgT 16 (tauQ 20) (Nn 20) ((-1)^(20+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c21 : pointOK lgT 16 (tauQ 21) (Nn 21) ((-1)^(21+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c22 : pointOK lgT 16 (tauQ 22) (Nn 22) ((-1)^(22+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c23 : pointOK lgT 16 (tauQ 23) (Nn 23) ((-1)^(23+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c24 : pointOK lgT 16 (tauQ 24) (Nn 24) ((-1)^(24+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c25 : pointOK lgT 16 (tauQ 25) (Nn 25) ((-1)^(25+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c26 : pointOK lgT 16 (tauQ 26) (Nn 26) ((-1)^(26+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c27 : pointOK lgT 16 (tauQ 27) (Nn 27) ((-1)^(27+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c28 : pointOK lgT 16 (tauQ 28) (Nn 28) ((-1)^(28+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c29 : pointOK lgT 16 (tauQ 29) (Nn 29) ((-1)^(29+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c30 : pointOK lgT 16 (tauQ 30) (Nn 30) ((-1)^(30+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c31 : pointOK lgT 16 (tauQ 31) (Nn 31) ((-1)^(31+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c32 : pointOK lgT 16 (tauQ 32) (Nn 32) ((-1)^(32+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c33 : pointOK lgT 16 (tauQ 33) (Nn 33) ((-1)^(33+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c34 : pointOK lgT 16 (tauQ 34) (Nn 34) ((-1)^(34+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c35 : pointOK lgT 16 (tauQ 35) (Nn 35) ((-1)^(35+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c36 : pointOK lgT 16 (tauQ 36) (Nn 36) ((-1)^(36+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c37 : pointOK lgT 16 (tauQ 37) (Nn 37) ((-1)^(37+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c38 : pointOK lgT 16 (tauQ 38) (Nn 38) ((-1)^(38+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c39 : pointOK lgT 16 (tauQ 39) (Nn 39) ((-1)^(39+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c40 : pointOK lgT 16 (tauQ 40) (Nn 40) ((-1)^(40+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c41 : pointOK lgT 16 (tauQ 41) (Nn 41) ((-1)^(41+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c42 : pointOK lgT 16 (tauQ 42) (Nn 42) ((-1)^(42+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c43 : pointOK lgT 16 (tauQ 43) (Nn 43) ((-1)^(43+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c44 : pointOK lgT 16 (tauQ 44) (Nn 44) ((-1)^(44+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c45 : pointOK lgT 16 (tauQ 45) (Nn 45) ((-1)^(45+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c46 : pointOK lgT 16 (tauQ 46) (Nn 46) ((-1)^(46+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c47 : pointOK lgT 16 (tauQ 47) (Nn 47) ((-1)^(47+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c48 : pointOK lgT 16 (tauQ 48) (Nn 48) ((-1)^(48+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c49 : pointOK lgT 16 (tauQ 49) (Nn 49) ((-1)^(49+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c50 : pointOK lgT 16 (tauQ 50) (Nn 50) ((-1)^(50+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c51 : pointOK lgT 16 (tauQ 51) (Nn 51) ((-1)^(51+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c52 : pointOK lgT 16 (tauQ 52) (Nn 52) ((-1)^(52+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c53 : pointOK lgT 16 (tauQ 53) (Nn 53) ((-1)^(53+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c54 : pointOK lgT 16 (tauQ 54) (Nn 54) ((-1)^(54+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c55 : pointOK lgT 16 (tauQ 55) (Nn 55) ((-1)^(55+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c56 : pointOK lgT 16 (tauQ 56) (Nn 56) ((-1)^(56+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c57 : pointOK lgT 16 (tauQ 57) (Nn 57) ((-1)^(57+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c58 : pointOK lgT 16 (tauQ 58) (Nn 58) ((-1)^(58+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c59 : pointOK lgT 16 (tauQ 59) (Nn 59) ((-1)^(59+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c60 : pointOK lgT 16 (tauQ 60) (Nn 60) ((-1)^(60+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c61 : pointOK lgT 16 (tauQ 61) (Nn 61) ((-1)^(61+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c62 : pointOK lgT 16 (tauQ 62) (Nn 62) ((-1)^(62+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c63 : pointOK lgT 16 (tauQ 63) (Nn 63) ((-1)^(63+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c64 : pointOK lgT 16 (tauQ 64) (Nn 64) ((-1)^(64+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c65 : pointOK lgT 16 (tauQ 65) (Nn 65) ((-1)^(65+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c66 : pointOK lgT 16 (tauQ 66) (Nn 66) ((-1)^(66+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c67 : pointOK lgT 16 (tauQ 67) (Nn 67) ((-1)^(67+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c68 : pointOK lgT 16 (tauQ 68) (Nn 68) ((-1)^(68+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c69 : pointOK lgT 16 (tauQ 69) (Nn 69) ((-1)^(69+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c70 : pointOK lgT 16 (tauQ 70) (Nn 70) ((-1)^(70+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c71 : pointOK lgT 16 (tauQ 71) (Nn 71) ((-1)^(71+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c72 : pointOK lgT 16 (tauQ 72) (Nn 72) ((-1)^(72+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c73 : pointOK lgT 16 (tauQ 73) (Nn 73) ((-1)^(73+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c74 : pointOK lgT 16 (tauQ 74) (Nn 74) ((-1)^(74+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c75 : pointOK lgT 16 (tauQ 75) (Nn 75) ((-1)^(75+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c76 : pointOK lgT 16 (tauQ 76) (Nn 76) ((-1)^(76+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c77 : pointOK lgT 16 (tauQ 77) (Nn 77) ((-1)^(77+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c78 : pointOK lgT 16 (tauQ 78) (Nn 78) ((-1)^(78+1)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def c79 : pointOK lgT 16 (tauQ 79) (Nn 79) ((-1)^(79+1)) := by decide +kernel

theorem pointsBlock0 (i : ℕ) (h0 : 0 ≤ i) (h1 : i < 20) :
    pointOK lgT 16 (tauQ i) (Nn i) ((-1)^(i+1)) := by
  interval_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
theorem pointsBlock1 (i : ℕ) (h0 : 20 ≤ i) (h1 : i < 40) :
    pointOK lgT 16 (tauQ i) (Nn i) ((-1)^(i+1)) := by
  interval_cases i
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
theorem pointsBlock2 (i : ℕ) (h0 : 40 ≤ i) (h1 : i < 60) :
    pointOK lgT 16 (tauQ i) (Nn i) ((-1)^(i+1)) := by
  interval_cases i
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
theorem pointsBlock3 (i : ℕ) (h0 : 60 ≤ i) (h1 : i < 80) :
    pointOK lgT 16 (tauQ i) (Nn i) ((-1)^(i+1)) := by
  interval_cases i
  · exact c60
  · exact c61
  · exact c62
  · exact c63
  · exact c64
  · exact c65
  · exact c66
  · exact c67
  · exact c68
  · exact c69
  · exact c70
  · exact c71
  · exact c72
  · exact c73
  · exact c74
  · exact c75
  · exact c76
  · exact c77
  · exact c78
  · exact c79

theorem points_ok (i : ℕ) (hi : i < 80) : pointOK lgT 16 (tauQ i) (Nn i) ((-1)^(i+1)) := by
  by_cases b0 : i < 20
  · exact pointsBlock0 i (by omega) b0
  by_cases b1 : i < 40
  · exact pointsBlock1 i (by omega) b1
  by_cases b2 : i < 60
  · exact pointsBlock2 i (by omega) b2
  exact pointsBlock3 i (by omega) hi

theorem low_point (i : ℕ) (hi : i < 80) :
    0 < (-1:ℝ)^(i+1) * (completedRiemannZeta (1/2 + ((tauQ i : ℚ) : ℝ) * Complex.I)).re := by
  have hp := points_ok i hi
  have hN : Nn i ≤ 80 := endsCheck.2.2 i hi
  have hz := point_zeta lgT 16 (tauQ i) (Nn i) ((-1)^(i+1)) (neg_one_pow_eq_or ℤ (i+1))
    (fun n h1 h2 => lgT_valid n h1 (h2.trans hN)) hp
  have ht : (10:ℝ) ≤ ((tauQ i : ℚ):ℝ) := by exact_mod_cast hp.1
  have hph := stirling_phase _ ht
  have hσ : |((((-1:ℤ)^(i+1) : ℤ)) : ℝ)| = 1 := by
    push_cast
    simp
  have h := sign_transfer _ ht _ hσ (thetaR ((tauQ i : ℚ):ℝ)) hph hz
  have e : ((((-1:ℤ)^(i+1) : ℤ)) : ℝ) = (-1:ℝ)^(i+1) := by push_cast; rfl
  rw [e] at h
  exact h

theorem low_final : ∃ τ : ℕ → ℚ, StrictMono τ ∧ τ 0 = 14 ∧ τ 79 = 200 ∧
    ∀ i : ℕ, i ≤ 79 →
      0 < (-1:ℝ)^(i+1) * (completedRiemannZeta (1/2 + ((τ i : ℚ) : ℝ) * Complex.I)).re :=
  ⟨tauQ, tau_mono, endsCheck.1, endsCheck.2.1, fun i hi => low_point i (by omega)⟩

end LZ
end

/- ==========================================================================================
   B1: definitions and lemmas
   ========================================================================================== -/

/- # Dusart's inequality `n / (log n - 1) ≤ π(n)` for `5393 ≤ n < 10^8`

A segmented bit-mask sieve of the odd numbers is run in the kernel, one `decide +kernel` call
per segment, all inside one theorem so that the memory of one segment is reused by the next.
Bit `j` of a segment starting at index `a` stands for the odd number `2 * (a + j) + 1`; a bit
survives only if that number is prime, so counting surviving bits bounds the prime count from
below.  The bits are counted by pairwise field addition up to 32-bit fields, and a prefix of
fields is summed by reducing modulo `2 ^ 32 - 1`.  Since `x / (log x - 1)` is increasing in the
numerator and decreasing in the logarithm, one checkpoint count covers every `n` up to the next
checkpoint; below `16384` every odd number is its own checkpoint.  Logarithms are bounded below
by `2 ^ h ≤ lo ^ E` and `0.6931471 < log 2`.

The idea of sieving with bit masks of geometric sums, and of bounding logarithms through the bit
length of a power, is adapted from
proofs/Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H3.lean and
reductions/Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H2.R1.lean (Apache-2.0). -/

namespace OMA.B1

/- ### Definitions evaluated by the kernel -/

/-- Bits at the multiples of `d` below `d * K`, for `d ≥ 2`. -/
def geoMask (d K : ℕ) : ℕ := (1 <<< (d * K)) / ((1 <<< d) - 1)

/-- Product of the primes below 100. -/
def PP : ℕ := 2305567963945518424753102147331756070

/-- Offset of the first marked multiple of `d` in the segment starting at index `a`. -/
def shiftOf (a d : ℕ) : ℕ :=
  if a ≤ (3 * d - 1) / 2 then (3 * d - 1) / 2 - a else (d - (a + (d + 1) / 2) % d) % d

/-- Marks the indices `j` with `d ∣ 2 * (a + j) + 1` and `3 * d ≤ 2 * (a + j) + 1`. -/
def maskSeg (a L d : ℕ) : ℕ := geoMask d (L / d + 1) <<< shiftOf a d

/-- Union of the masks of the odd `d` from the given one on that are below 100 or have no prime
factor below 100. -/
def compLoop (a L : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | f+1, d, acc =>
    compLoop a L f (d + 2) (if d < 100 ∨ Nat.gcd d PP = 1 then acc ||| maskSeg a L d else acc)

/-- Bit `j < L` is set only if `2 * (a + j) + 1` is prime. -/
def sieveSeg (a L R : ℕ) : ℕ := ((1 <<< L) - 1) ^^^ (compLoop a L R 3 0 % (1 <<< L))

/-- Adds neighbouring `w`-bit fields into `2 * w`-bit fields. -/
def swarStep (w K x : ℕ) : ℕ :=
  (x &&& (((1 <<< (2 * w * K)) - 1) / ((1 <<< w) + 1))) +
    ((x >>> w) &&& (((1 <<< (2 * w * K)) - 1) / ((1 <<< w) + 1)))

/-- The number whose 32-bit fields hold the bit counts of the 32-bit fields of `x`. -/
def swar (F x : ℕ) : ℕ :=
  swarStep 16 F (swarStep 8 (2 * F) (swarStep 4 (4 * F) (swarStep 2 (8 * F)
    (swarStep 1 (16 * F) x))))

/-- Binary search for the bit length: adds to `r` a candidate for `log2 x`. -/
def flg : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => r
  | k+1, x, r => if x >>> (2 ^ k) = 0 then flg k x r else flg k (x >>> (2 ^ k)) (r + 2 ^ k)

/-- With `h` a checked lower bound for `log2 (lo ^ E)`: `hi ≤ C * (0.6931471 * h / E - 1)`. -/
def rowOK (E lo hi C : ℕ) : Bool :=
  decide (2 ^ flg 17 (lo ^ E) 0 ≤ lo ^ E) &&
    decide (hi * (10000000 * E) ≤ C * (6931471 * flg 17 (lo ^ E) 0 - 10000000 * E))

/-- Checkpoints every `m` fields: the count below field `m * j` covers the numbers up to the
next checkpoint. -/
def ckLoop (a m c0 Y : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | q+1, j =>
    rowOK 1024 (2 * (a + 32 * (m * j))) (2 * (a + 32 * (m * (j + 1))))
        (c0 + (Y % 2 ^ (32 * (m * j))) % 4294967295) &&
      ckLoop a m c0 Y q (j + 1)

/-- One segment of `m * q` fields starting at index `a`, with `c0 ≤ π(2 * a)` given and
`c1 ≤ π(2 * (a + 32 * (m * q)))` produced. -/
def segCheck (a m q R c0 c1 : ℕ) : Bool :=
  decide (1 ≤ a) && decide (2 * (a + 32 * (m * q)) < (2 * R + 3) ^ 2) &&
    decide (m * q ≤ 100000000) &&
    ckLoop a m c0 (swar (m * q) (sieveSeg a (32 * (m * q)) R)) q 0 &&
    decide (c1 ≤ c0 +
      (swar (m * q) (sieveSeg a (32 * (m * q)) R) % 2 ^ (32 * (m * q))) % 4294967295)

/-- Every index is a checkpoint; indices below 2696 (numbers below 5393) are only counted. -/
def lowLoop (S a c1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, c => decide (c1 ≤ c)
  | f+1, j, c =>
    (decide (a + j < 2696) ||
        rowOK 512 (2 * (a + j) + 1) (2 * (a + j) + 2) (c + (S >>> j) % 2)) &&
      lowLoop S a c1 f (j + 1) (c + (S >>> j) % 2)

def lowCheck (a L R c0 c1 : ℕ) : Bool :=
  decide (1 ≤ a) && decide (2 * (a + L) < (2 * R + 3) ^ 2) &&
    lowLoop (sieveSeg a L R) a c1 L 0 c0

/- ### The sieve leaves only primes -/

/-- `1 + Q + ... + Q ^ (K - 1)`. -/
def geo (Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | K+1 => 1 + Q * geo Q K

lemma geo_mul (c : ℕ) : ∀ K, geo (c + 1) K * c + 1 = (c + 1) ^ K
  | 0 => by simp [geo]
  | K+1 => by
    have ih := geo_mul c K
    calc geo (c + 1) (K + 1) * c + 1 = (c + 1) * (geo (c + 1) K * c + 1) := by
          rw [geo]; ring
      _ = (c + 1) ^ (K + 1) := by rw [ih]; ring

lemma geo_digit {Q b : ℕ} (hb : b < Q) : ∀ (K j : ℕ), j < K → (b * geo Q K / Q ^ j) % Q = b
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | K+1, 0, _ => by
    have : b * geo Q (K + 1) = b + Q * (b * geo Q K) := by rw [geo]; ring
    rw [this, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  | K+1, j+1, h => by
    have hQ : 0 < Q := by omega
    have : b * geo Q (K + 1) = b + Q * (b * geo Q K) := by rw [geo]; ring
    rw [this, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hQ,
      Nat.div_eq_of_lt hb, Nat.zero_add]
    exact geo_digit hb K j (by omega)

lemma geoMask_eq {d : ℕ} (hd : 2 ≤ d) (K : ℕ) : geoMask d K = geo (2 ^ d) K := by
  unfold geoMask
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul]
  have h4 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ d = c + 1 := ⟨2 ^ d - 1, by omega⟩
  rw [hc, Nat.add_sub_cancel, ← geo_mul c K, Nat.mul_comm, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt (by omega), Nat.add_zero]

lemma testBit_geoMask {d K n : ℕ} (hd : 2 ≤ d) (hdvd : d ∣ n) (hn : n < d * K) :
    (geoMask d K).testBit n = true := by
  obtain ⟨j, rfl⟩ := hdvd
  have hj : j < K := Nat.lt_of_mul_lt_mul_left hn
  have h4 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have h1 := geo_digit (Q := 2 ^ d) (b := 1) (by omega) K j hj
  rw [Nat.one_mul] at h1
  have h2 : (2:ℕ) ∣ 2 ^ d := dvd_pow_self 2 (by omega)
  rw [geoMask_eq hd, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, pow_mul,
    ← Nat.mod_mod_of_dvd _ h2, h1]

lemma coprime_PP {q : ℕ} (hq : q.Prime) (h : ¬ q < 100) : Nat.gcd q PP = 1 := by
  have hPP : PP = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89, 97].prod := by decide
  have hall : ∀ a ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89, 97], 0 < a ∧ a < 100 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hq).2 ?_
  intro hdvd
  rw [hPP] at hdvd
  obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).1 hdvd
  obtain ⟨h0, h1⟩ := hall a ha
  have := Nat.le_of_dvd h0 hqa
  omega

lemma testBit_maskSeg {a L d j : ℕ} (hd3 : 3 ≤ d) (hodd : d % 2 = 1) (hj : j < L)
    (hdvd : d ∣ 2 * (a + j) + 1) (h3 : 3 * d ≤ 2 * (a + j) + 1) :
    (maskSeg a L d).testBit j = true := by
  obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e + 1 := ⟨d / 2, by omega⟩
  have hLd : L < (2 * e + 1) * (L / (2 * e + 1) + 1) := Nat.lt_mul_div_succ L (by omega)
  have hcop : Nat.Coprime (2 * e + 1) 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)).symm
  have key : shiftOf a (2 * e + 1) ≤ j ∧ (2 * e + 1) ∣ j - shiftOf a (2 * e + 1) := by
    unfold shiftOf
    have e1 : (3 * (2 * e + 1) - 1) / 2 = 3 * e + 1 := by omega
    have e2 : (2 * e + 1 + 1) / 2 = e + 1 := by omega
    rw [e1, e2]
    split_ifs with hc
    · refine ⟨by omega, ?_⟩
      have h4 : 2 * (a + j) + 1 = 2 * (j - (3 * e + 1 - a)) + 3 * (2 * e + 1) := by omega
      rw [h4] at hdvd
      have h5 : (2 * e + 1) ∣ 2 * (j - (3 * e + 1 - a)) :=
        (Nat.dvd_add_left (dvd_mul_left _ 3)).1 hdvd
      exact hcop.dvd_of_dvd_mul_left h5
    · have hrlt : (a + (e + 1)) % (2 * e + 1) < 2 * e + 1 := Nat.mod_lt _ (by omega)
      have h4 : (2 * e + 1) ∣ 2 * (a + j + e + 1) := by
        have : 2 * (a + j + e + 1) = (2 * (a + j) + 1) + (2 * e + 1) := by ring
        rw [this]
        exact dvd_add hdvd (dvd_refl _)
      have h5 : (2 * e + 1) ∣ a + j + e + 1 := hcop.dvd_of_dvd_mul_left h4
      have h6 : (2 * e + 1) ∣ (a + (e + 1)) % (2 * e + 1) + j := by
        have h7 := Nat.div_add_mod (a + (e + 1)) (2 * e + 1)
        have h8 : a + j + e + 1 =
            (2 * e + 1) * ((a + (e + 1)) / (2 * e + 1)) + ((a + (e + 1)) % (2 * e + 1) + j) := by
          omega
        rw [h8] at h5
        exact (Nat.dvd_add_right (dvd_mul_right _ _)).1 h5
      generalize (a + (e + 1)) % (2 * e + 1) = r at hrlt h6
      by_cases hr0 : r = 0
      · subst hr0
        simpa using h6
      · have h9 : (2 * e + 1 - r) % (2 * e + 1) = 2 * e + 1 - r := Nat.mod_eq_of_lt (by omega)
        rw [h9]
        have h10 : 2 * e + 1 ≤ r + j := Nat.le_of_dvd (by omega) h6
        refine ⟨by omega, ?_⟩
        have h11 : j - (2 * e + 1 - r) = r + j - (2 * e + 1) := by omega
        rw [h11]
        exact Nat.dvd_sub h6 (dvd_refl _)
  unfold maskSeg
  rw [Nat.testBit_shiftLeft]
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨key.1, testBit_geoMask (by omega) key.2 (by omega)⟩

lemma compLoop_mono (a L j : ℕ) :
    ∀ (f d acc : ℕ), acc.testBit j = true → (compLoop a L f d acc).testBit j = true
  | 0, _, _, h => h
  | f+1, d, acc, h => by
    rw [compLoop]
    apply compLoop_mono a L j f
    split_ifs
    · rw [Nat.testBit_or, h, Bool.true_or]
    · exact h

lemma compLoop_hit (a L j : ℕ) :
    ∀ (f d acc k : ℕ), k < f → (d + 2 * k < 100 ∨ Nat.gcd (d + 2 * k) PP = 1) →
      (maskSeg a L (d + 2 * k)).testBit j = true → (compLoop a L f d acc).testBit j = true
  | 0, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | f+1, d, acc, 0, _, hc, hm => by
    rw [compLoop]
    apply compLoop_mono
    rw [Nat.mul_zero, Nat.add_zero] at hc hm
    rw [if_pos hc, Nat.testBit_or, hm, Bool.or_true]
  | f+1, d, acc, k+1, hk, hc, hm => by
    rw [compLoop]
    have e : d + 2 * (k + 1) = d + 2 + 2 * k := by ring
    rw [e] at hc hm
    exact compLoop_hit a L j f (d + 2) _ k (by omega) hc hm

lemma sieve_prime {a L R j : ℕ} (ha : 1 ≤ a) (hR : 2 * (a + L) < (2 * R + 3) ^ 2) (hj : j < L)
    (hb : (sieveSeg a L R).testBit j = true) : (2 * (a + j) + 1).Prime := by
  by_contra hnp
  have hcomp : (compLoop a L R 3 0).testBit j = true := by
    have hq : (2 * (a + j) + 1).minFac.Prime := Nat.minFac_prime (by omega)
    have hqd : (2 * (a + j) + 1).minFac ∣ 2 * (a + j) + 1 := Nat.minFac_dvd _
    have hqsq : (2 * (a + j) + 1).minFac ^ 2 ≤ 2 * (a + j) + 1 :=
      Nat.minFac_sq_le_self (by omega) hnp
    generalize (2 * (a + j) + 1).minFac = q at hq hqd hqsq
    have hq2 : q ≠ 2 := by
      intro h2
      rw [h2] at hqd
      omega
    have hodd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h | h
      · exact absurd h hq2
      · exact h
    have hq3 : 3 ≤ q := by
      have := hq.two_le
      omega
    have hqR : q < 2 * R + 3 := by
      by_contra hge
      have : (2 * R + 3) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (not_lt.mp hge) 2
      omega
    obtain ⟨k, hk⟩ : ∃ k, q = 3 + 2 * k := ⟨(q - 3) / 2, by omega⟩
    have h3q : 3 * q ≤ 2 * (a + j) + 1 := by nlinarith [hqsq]
    apply compLoop_hit a L j R 3 0 k (by omega)
    · rw [← hk]
      by_cases h100 : q < 100
      · exact Or.inl h100
      · exact Or.inr (coprime_PP hq h100)
    · rw [← hk]
      exact testBit_maskSeg hq3 hodd hj hqd h3q
  unfold sieveSeg at hb
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    hcomp] at hb
  simp [hj] at hb

/- ### Counting bits against the prime counting function -/

/-- Sum of the first `k` digits of `x` in base `B`. -/
def dsum (B x k : ℕ) : ℕ := ∑ j ∈ Finset.range k, (x / B ^ j) % B

lemma dsum_zero (B x : ℕ) : dsum B x 0 = 0 := by simp [dsum]

lemma dsum_succ (B x k : ℕ) : dsum B x (k + 1) = dsum B x k + (x / B ^ k) % B :=
  Finset.sum_range_succ _ _

lemma dsum_two_le (x : ℕ) : ∀ k, dsum 2 x k ≤ k
  | 0 => by simp [dsum]
  | k+1 => by
    rw [dsum_succ]
    have := dsum_two_le x k
    have : x / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega

lemma pc_succ (n : ℕ) :
    Nat.primeCounting (n + 1) = Nat.primeCounting n + if (n + 1).Prime then 1 else 0 := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]

lemma bit_le {a L R m : ℕ} (ha : 1 ≤ a) (hR : 2 * (a + L) < (2 * R + 3) ^ 2) (hm : m < L) :
    (sieveSeg a L R / 2 ^ m) % 2 ≤ if (2 * (a + m) + 1).Prime then 1 else 0 := by
  by_cases hb : (sieveSeg a L R).testBit m = true
  · rw [if_pos (sieve_prime ha hR hm hb)]
    have : sieveSeg a L R / 2 ^ m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega
  · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
    have : sieveSeg a L R / 2 ^ m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have h0 : sieveSeg a L R / 2 ^ m % 2 = 0 := by omega
    rw [h0]
    exact Nat.zero_le _

lemma count_le {a L R : ℕ} (ha : 1 ≤ a) (hR : 2 * (a + L) < (2 * R + 3) ^ 2) :
    ∀ m, m < L → Nat.primeCounting (2 * a) + dsum 2 (sieveSeg a L R) (m + 1) ≤
      Nat.primeCounting (2 * (a + m) + 1)
  | 0, h0 => by
    have hb := bit_le ha hR h0
    rw [dsum_succ, dsum_zero, Nat.zero_add, Nat.add_zero, pc_succ]
    rw [Nat.add_zero] at hb
    exact Nat.add_le_add_left hb _
  | m+1, hm => by
    have ih := count_le ha hR m (by omega)
    have hb := bit_le ha hR hm
    have e : 2 * (a + (m + 1)) + 1 = (2 * (a + m) + 1 + 1) + 1 := by ring
    have hmono : Nat.primeCounting (2 * (a + m) + 1) ≤ Nat.primeCounting (2 * (a + m) + 1 + 1) :=
      Nat.monotone_primeCounting (Nat.le_succ _)
    rw [dsum_succ, e, pc_succ, ← e]
    linarith

lemma count_le' {a L R : ℕ} (ha : 1 ≤ a) (hR : 2 * (a + L) < (2 * R + 3) ^ 2) (m : ℕ)
    (hm : m ≤ L) :
    Nat.primeCounting (2 * a) + dsum 2 (sieveSeg a L R) m ≤ Nat.primeCounting (2 * (a + m)) := by
  rcases m with _ | m
  · simp [dsum]
  · exact (count_le ha hR m (by omega)).trans (Nat.monotone_primeCounting (by omega))

/- ### Field addition and the prefix sums -/

lemma nocarry {B : ℕ} (hB : 0 < B) :
    ∀ (j E O : ℕ), (∀ i ≤ j, (E / B ^ i) % B + (O / B ^ i) % B < B) →
      ((E + O) / B ^ j) % B = (E / B ^ j) % B + (O / B ^ j) % B
  | 0, E, O, h => by
    have h0 := h 0 le_rfl
    simp only [pow_zero, Nat.div_one] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | j+1, E, O, h => by
    have h0 := h 0 (Nat.zero_le _)
    simp only [pow_zero, Nat.div_one] at h0
    have hdiv : (E + O) / B = E / B + O / B := by
      rw [Nat.add_div hB, if_neg (by omega), Nat.add_zero]
    have key := nocarry hB j (E / B) (O / B) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this)
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      hdiv]
    exact key

lemma mask_eq (w K : ℕ) :
    ((1 <<< (2 * w * K)) - 1) / ((1 <<< w) + 1) = (2 ^ w - 1) * geo (2 ^ (2 * w)) K := by
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ w = b + 1 := ⟨2 ^ w - 1, by have := Nat.one_le_two_pow (n := w); omega⟩
  have hsq : 2 ^ (2 * w) = b * (b + 2) + 1 := by
    rw [two_mul, pow_add, hb]; ring
  have h1 : 2 ^ (2 * w * K) = (b * (b + 2) + 1) ^ K := by rw [pow_mul, hsq]
  have h3 : (b * (b + 2) + 1) ^ K - 1 = geo (b * (b + 2) + 1) K * (b * (b + 2)) := by
    have := geo_mul (b * (b + 2)) K
    omega
  rw [h1, hsq, h3, hb, Nat.add_sub_cancel, show b + 1 + 1 = b + 2 by ring, ← Nat.mul_assoc,
    Nat.mul_div_cancel _ (by omega), Nat.mul_comm]

lemma mask_digit {w K j : ℕ} (hj : j < K) :
    ((((1 <<< (2 * w * K)) - 1) / ((1 <<< w) + 1)) / 2 ^ (2 * w * j)) % 2 ^ (2 * w) = 2 ^ w - 1 := by
  rw [mask_eq, show (2:ℕ) ^ (2 * w * j) = (2 ^ (2 * w)) ^ j from pow_mul 2 (2 * w) j]
  refine geo_digit ?_ K j hj
  have h1 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := Nat.one_le_two_pow (n := w)
  omega

lemma and_digit (x y s t : ℕ) :
    ((x &&& y) / 2 ^ s) % 2 ^ t = ((x / 2 ^ s) % 2 ^ t) &&& ((y / 2 ^ s) % 2 ^ t) := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

lemma swarStep_digit {w K j : ℕ} (hw : 0 < w) (hj : j < K) (x : ℕ) :
    (swarStep w K x / (2 ^ (2 * w)) ^ j) % 2 ^ (2 * w) =
      (x / (2 ^ w) ^ (2 * j)) % 2 ^ w + (x / (2 ^ w) ^ (2 * j + 1)) % 2 ^ w := by
  have hdv : (2:ℕ) ^ w ∣ 2 ^ (2 * w) := pow_dvd_pow 2 (by omega)
  have hE : ∀ i < K, ((x &&& (((1 <<< (2 * w * K)) - 1) / ((1 <<< w) + 1))) /
      (2 ^ (2 * w)) ^ i) % 2 ^ (2 * w) = (x / (2 ^ w) ^ (2 * i)) % 2 ^ w := by
    intro i hi
    rw [← pow_mul, and_digit, mask_digit hi, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ hdv, ← pow_mul, show w * (2 * i) = 2 * w * i by ring]
  have hO : ∀ i < K, (((x >>> w) &&& (((1 <<< (2 * w * K)) - 1) / ((1 <<< w) + 1))) /
      (2 ^ (2 * w)) ^ i) % 2 ^ (2 * w) = (x / (2 ^ w) ^ (2 * i + 1)) % 2 ^ w := by
    intro i hi
    rw [← pow_mul, and_digit, mask_digit hi, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ hdv, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
      ← pow_mul, show w * (2 * i + 1) = w + 2 * w * i by ring]
  have hsmall : ∀ u v : ℕ, u % 2 ^ w + v % 2 ^ w < 2 ^ (2 * w) := by
    intro u v
    have h1 : u % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have h2 : v % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have h3 : 2 ^ w * 2 ≤ 2 ^ (2 * w) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul_left _ (by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw)
    omega
  unfold swarStep
  rw [nocarry (by positivity) j _ _ (fun i hi => by
    rw [hE i (by omega), hO i (by omega)]
    exact hsmall _ _), hE j hj, hO j hj]

lemma swar_dsum {w K : ℕ} (hw : 0 < w) (x : ℕ) :
    ∀ k, k ≤ K → dsum (2 ^ (2 * w)) (swarStep w K x) k = dsum (2 ^ w) x (2 * k)
  | 0, _ => by simp [dsum]
  | k+1, hk => by
    have ih := swar_dsum (K := K) hw x k (by omega)
    rw [dsum_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, dsum_succ, dsum_succ, ih,
      swarStep_digit (j := k) hw (by omega), Nat.add_assoc]

lemma swar_count {F k : ℕ} (hk : k ≤ F) (S : ℕ) :
    dsum (2 ^ 32) (swar F S) k = dsum 2 S (32 * k) := by
  unfold swar
  rw [show (2:ℕ) ^ 32 = 2 ^ (2 * 16) by norm_num, swar_dsum (by norm_num) _ k hk,
    show (2:ℕ) ^ 16 = 2 ^ (2 * 8) by norm_num, swar_dsum (by norm_num) _ (2 * k) (by omega),
    show (2:ℕ) ^ 8 = 2 ^ (2 * 4) by norm_num, swar_dsum (by norm_num) _ (2 * (2 * k)) (by omega),
    show (2:ℕ) ^ 4 = 2 ^ (2 * 2) by norm_num,
    swar_dsum (by norm_num) _ (2 * (2 * (2 * k))) (by omega),
    show (2:ℕ) ^ 2 = 2 ^ (2 * 1) by norm_num,
    swar_dsum (by norm_num) _ (2 * (2 * (2 * (2 * k)))) (by omega), pow_one,
    show 2 * (2 * (2 * (2 * (2 * k)))) = 32 * k by ring]

lemma mod_trick {B : ℕ} (hB : 2 ≤ B) (x : ℕ) : ∀ k, x % B ^ k ≡ dsum B x k [MOD (B - 1)]
  | 0 => by simp [dsum, Nat.mod_one, Nat.ModEq]
  | k+1 => by
    have ih := mod_trick hB x k
    have hB1 : B ≡ 1 [MOD (B - 1)] := ((Nat.modEq_iff_dvd' (by omega)).2 (dvd_refl _)).symm
    have hpow : B ^ k ≡ 1 [MOD (B - 1)] := by simpa using hB1.pow k
    rw [Nat.mod_pow_succ, dsum_succ]
    have := Nat.ModEq.add ih (hpow.mul_right (x / B ^ k % B))
    simpa using this

lemma seg_count {F k : ℕ} (hk : k ≤ F) (hF : F ≤ 100000000) (S : ℕ) :
    (swar F S % 2 ^ (32 * k)) % 4294967295 = dsum 2 S (32 * k) := by
  have h := mod_trick (B := 2 ^ 32) (by norm_num) (swar F S) k
  rw [swar_count hk, ← pow_mul] at h
  have hle := dsum_two_le S (32 * k)
  have h2 : (swar F S % 2 ^ (32 * k)) % 4294967295 = dsum 2 S (32 * k) % 4294967295 := h
  rw [h2, Nat.mod_eq_of_lt (by omega)]

/- ### From an integer row to the real inequality -/

lemma row_sound {E lo hi C n : ℕ} (hE : 0 < E) (hlo : 0 < lo) (h : rowOK E lo hi C = true)
    (h1 : lo ≤ n) (h2 : n ≤ hi) : (n:ℝ) / (Real.log (n:ℝ) - 1) ≤ (C:ℝ) := by
  unfold rowOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpow, hineq⟩ := h
  generalize flg 17 (lo ^ E) 0 = t at hpow hineq
  have hv : 10000000 * E < 6931471 * t := by
    by_contra hc
    have h0 : 6931471 * t - 10000000 * E = 0 := by omega
    rw [h0, Nat.mul_zero] at hineq
    have : 0 < hi * (10000000 * E) := Nat.mul_pos (by omega) (by omega)
    omega
  have hlog2 : (0.6931471:ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hloR : (0:ℝ) < lo := by exact_mod_cast hlo
  have hEpos : (0:ℝ) < E := by exact_mod_cast hE
  have hpowR : (2:ℝ) ^ t ≤ (lo:ℝ) ^ E := by exact_mod_cast hpow
  have hl1 : (t:ℝ) * Real.log 2 ≤ E * Real.log lo := by
    have := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow, Real.log_pow] at this
  have hln : Real.log lo ≤ Real.log n := Real.log_le_log hloR (by exact_mod_cast h1)
  have hineqR : (hi:ℝ) * (10000000 * E) ≤ C * (6931471 * t - 10000000 * E) := by
    have h4 := (Nat.cast_le (α := ℝ)).2 hineq
    rw [Nat.cast_mul, Nat.cast_mul C, Nat.cast_sub hv.le] at h4
    push_cast at h4
    exact h4
  have hvR : (10000000:ℝ) * E < 6931471 * t := by exact_mod_cast hv
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have hL : (6931471:ℝ) * t ≤ 10000000 * E * Real.log n := by
    have a1 : (t:ℝ) * 0.6931471 ≤ t * Real.log 2 := mul_le_mul_of_nonneg_left hlog2.le ht0
    have a2 : (E:ℝ) * Real.log lo ≤ E * Real.log n := mul_le_mul_of_nonneg_left hln hEpos.le
    linarith
  have hpos : 0 < Real.log n - 1 := by nlinarith
  have hC : (0:ℝ) ≤ C := Nat.cast_nonneg _
  have hnhi : (n:ℝ) ≤ hi := by exact_mod_cast h2
  rw [div_le_iff₀ hpos]
  have hfin : (n:ℝ) * (10000000 * E) ≤ C * (Real.log n - 1) * (10000000 * E) := by
    calc (n:ℝ) * (10000000 * E) ≤ hi * (10000000 * E) :=
          mul_le_mul_of_nonneg_right hnhi (by positivity)
      _ ≤ C * (6931471 * t - 10000000 * E) := hineqR
      _ ≤ C * (10000000 * E * Real.log n - 10000000 * E) :=
          mul_le_mul_of_nonneg_left (by linarith) hC
      _ = C * (Real.log n - 1) * (10000000 * E) := by ring
  exact le_of_mul_le_mul_right hfin (by positivity)

/- ### The two loops -/

lemma ckLoop_sound (a m c0 Y : ℕ) :
    ∀ (q j : ℕ), ckLoop a m c0 Y q j = true → ∀ t, t < q →
      rowOK 1024 (2 * (a + 32 * (m * (j + t)))) (2 * (a + 32 * (m * (j + t + 1))))
        (c0 + (Y % 2 ^ (32 * (m * (j + t)))) % 4294967295) = true
  | 0, _, _, t, ht => absurd ht (Nat.not_lt_zero _)
  | q+1, j, h, t, ht => by
    rw [ckLoop, Bool.and_eq_true] at h
    rcases t with _ | t
    · exact h.1
    · have := ckLoop_sound a m c0 Y q (j + 1) h.2 t (by omega)
      rwa [show j + 1 + t = j + (t + 1) by omega] at this

lemma lowLoop_sound (S a c1 c0 : ℕ) :
    ∀ (f j : ℕ), lowLoop S a c1 f j (c0 + dsum 2 S j) = true →
      c1 ≤ c0 + dsum 2 S (j + f) ∧ ∀ t, t < f → (a + (j + t) < 2696 ∨
        rowOK 512 (2 * (a + (j + t)) + 1) (2 * (a + (j + t)) + 2)
          (c0 + dsum 2 S (j + t + 1)) = true)
  | 0, j, h => by
    rw [lowLoop, decide_eq_true_eq] at h
    exact ⟨h, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  | f+1, j, h => by
    rw [lowLoop] at h
    have e : c0 + dsum 2 S j + (S >>> j) % 2 = c0 + dsum 2 S (j + 1) := by
      rw [dsum_succ, Nat.shiftRight_eq_div_pow, Nat.add_assoc]
    rw [e] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hrow, hrest⟩ := h
    obtain ⟨ih1, ih2⟩ := lowLoop_sound S a c1 c0 f (j + 1) hrest
    refine ⟨by rwa [show j + (f + 1) = j + 1 + f by omega], ?_⟩
    intro t ht
    rcases t with _ | t
    · exact hrow
    · have := ih2 t (by omega)
      rwa [show j + 1 + t = j + (t + 1) by omega] at this

/- ### Chaining the segments -/

/-- Everything known after the segments below index `a`. -/
def Good (a c : ℕ) : Prop :=
  c ≤ Nat.primeCounting (2 * a) ∧
    ∀ n : ℕ, 5393 ≤ n → n ≤ 2 * a → (n:ℝ) / (Real.log (n:ℝ) - 1) ≤ (Nat.primeCounting n : ℝ)

lemma seg_step {a m q R c0 c1 b : ℕ} (hg : Good a c0) (h : segCheck a m q R c0 c1 = true)
    (hb : a + 32 * (m * q) = b) : Good b c1 := by
  subst hb
  unfold segCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha, hR⟩, hF⟩, hck⟩, hc1⟩ := h
  have hcnt : ∀ k ≤ m * q,
      c0 + (swar (m * q) (sieveSeg a (32 * (m * q)) R) % 2 ^ (32 * k)) % 4294967295 ≤
        Nat.primeCounting (2 * (a + 32 * k)) := by
    intro k hk
    rw [seg_count hk hF]
    have h1 := count_le' ha hR (32 * k) (by omega)
    have h2 := hg.1
    omega
  refine ⟨hc1.trans (hcnt (m * q) le_rfl), ?_⟩
  intro n hn5 hn
  by_cases hlow : n ≤ 2 * a
  · exact hg.2 n hn5 hlow
  · have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp at hn
        omega
      · exact h0
    have h1 : 64 * m * ((n - 2 * a - 1) / (64 * m)) ≤ n - 2 * a - 1 := Nat.mul_div_le _ _
    have h2 : n - 2 * a - 1 < 64 * m * ((n - 2 * a - 1) / (64 * m) + 1) :=
      Nat.lt_mul_div_succ _ (by omega)
    generalize (n - 2 * a - 1) / (64 * m) = j at h1 h2
    rw [Nat.mul_assoc] at h1 h2
    have hjq : j < q := by
      have : m * j < m * q := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hrow := ckLoop_sound a m c0 _ q 0 hck j hjq
    simp only [Nat.zero_add] at hrow
    have hreal := row_sound (by norm_num) (by omega) hrow (by omega) (by omega) (n := n)
    have hC := hcnt (m * j) (Nat.mul_le_mul_left _ hjq.le)
    have hmono : Nat.primeCounting (2 * (a + 32 * (m * j))) ≤ Nat.primeCounting n :=
      Nat.monotone_primeCounting (by omega)
    exact hreal.trans (by exact_mod_cast hC.trans hmono)

lemma low_step {a L R c0 c1 b : ℕ} (hg : Good a c0) (h : lowCheck a L R c0 c1 = true)
    (hb : a + L = b) : Good b c1 := by
  subst hb
  unfold lowCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hR⟩, hloop⟩ := h
  have hloop' : lowLoop (sieveSeg a L R) a c1 L 0 (c0 + dsum 2 (sieveSeg a L R) 0) = true := by
    rw [dsum_zero, Nat.add_zero]
    exact hloop
  obtain ⟨hc1, hrows⟩ := lowLoop_sound _ a c1 c0 L 0 hloop'
  rw [Nat.zero_add] at hc1
  refine ⟨?_, ?_⟩
  · have h1 := count_le' ha hR L le_rfl
    have h2 := hg.1
    omega
  · intro n hn5 hn
    by_cases hlow : n ≤ 2 * a
    · exact hg.2 n hn5 hlow
    · obtain ⟨t, ht⟩ : ∃ t, (n - 1) / 2 = a + t := ⟨(n - 1) / 2 - a, by omega⟩
      have htL : t < L := by omega
      have hrow := hrows t htL
      simp only [Nat.zero_add] at hrow
      rcases hrow with hsmall | hrow
      · omega
      · have hreal := row_sound (by norm_num) (by omega) hrow (by omega) (by omega) (n := n)
        have h1 := count_le ha hR t htL
        have h2 := hg.1
        have hmono : Nat.primeCounting (2 * (a + t) + 1) ≤ Nat.primeCounting n :=
          Nat.monotone_primeCounting (by omega)
        exact hreal.trans (by exact_mod_cast (by omega :
          c0 + dsum 2 (sieveSeg a L R) (t + 1) ≤ Nat.primeCounting n))

lemma good_start : Good 1 1 := by
  refine ⟨?_, fun n h1 h2 => by omega⟩
  rw [show (2 * 1 : ℕ) = 1 + 1 from rfl, pc_succ, if_pos Nat.prime_two]
  omega

/- ### The kernel certificates -/

end OMA.B1

/- ==========================================================================================
   B2b: definitions and lemmas
   ========================================================================================== -/

/-
B2b: `θ(10^8) ≤ 100050000`.

A segmented bit-mask sieve of `[0, 10^8]`, evaluated by the kernel: 96 segments of `2^20` integers, masks of the
multiples of each prime below 10001 built by doubling, then a bit-parallel count that leaves in each field of `2^17`
bits the number of primes of that block. Each block count is weighted by an integer `J` with
`(block end) ≤ (1 + 2^-13)^J`, checked by the kernel, so that `log p ≤ J / 2^13` for every prime `p` of the block.
The weighted counts add up to `819497790578`, and `819497790578 / 8192 < 100036352`.

Method after proofs/Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H3.lean (Apache-2.0), which sieves with
bit masks in the kernel; the text below is new.
-/

namespace OMA.FiroozB2b

/- Definitions evaluated by the kernel -/

def psPack : ℕ := 0x26f59bbe6dd9b566cb9b266c39ace6ad9a7e69b9a3e6839a0667b99be6699996659994e64b98fe63b98d6629989e615983e60b98165f997de5e197665cf97365bd96c65ab967e59d965e593963658195ce54f952e54394f6531949e519944e50794064fb93de4f5937e4dd93664d793364cb93164bb92d64af928649b921647f91f647991ae467917e44d910e44190f64299066417902e4058fe63f38fbe3e38f763d58f263c58efe3b18eb63a78e5638f8e0e36b8d8e3598d4e3518d163358cce32f8ca63278c2e3098c0e2f78bb62e58b862db8af62b78a8e29f8a762918a1e28589fe27589ce267898e24f892e23988c622b8896221886e20f882620387ee1f587c61e987961dd875e1c787061b586ce1af8686197865618585f6173857e15b856614f852614184d611384360ff83ee0ef83b60e7838e0c5830e0b982c60ab828608981f607781a6065818e05f814604d811e03380b6029809e01d806e0117ffdff37fadfe77f85fd37eedfb57ebdfa57e75f997e5df917e15f7b7dd5f677d45f4b7d25f397c6df0f7c35f017bf5ef77bbdee37b75ecb7b1dec57b05ebb7ab5ea17a55e8f7a25e7179b5e4f7935e4978f5e2f78ade25785de13782de077805df977d5de1776ddd77715db776cdda77695d9f7665d957625d8775f5d7b75d5d7175a5d637575d53752dd4174fdd3974d5d237485d1b7425cf973cdce17325cb772d5ca5728dc997235c8b7205c737155c4f712dc4570f5c3370b5c2b709dc19704dc096fddbef6f65bd76f45bc56efdba76e75b916e0db7f6dcdb6b6d95b596d55b4f6d1db416cedb376cc5b2f6c95b236c15aff6bedaf36b8dad76b55acf6b25ab96ac5aad6aadaa76a4da896a1da7d69eda6b69a5a516935a3f68d5a2f68b5a236885a176845a05680d9fd67b59db673d9c766d59b166ad9a9668d999665d9936605979656d951652594564cd931646d91563f58f563ad8e5637d8d9635d8d1631d8c162e58b362b58a7627589b623d88561fd87d61dd871619d8556135849610d83b60dd8356075813601d7ff5fd57f35fa57e15f557cb5f257bf5ee57b35e9579f5e6d7955e3577b5ddd7635d757415ccd7275c8d70f5c256f95bdd6ed5bad6e55b856db5b656d35b3d6c35af56b55abd6a95a7d6975a4d67559bd66d59a5655593d64558f563958cd625586d6195855613583d609581d5f7575d5cd57155c156ed5b5566d597564558f560d57f55f556b559d565557d549550d54154f553754ad529549551f545d511542d505539d4e353554cb52f54b752c54a1527d499523547551c546f51ad459513544550ed43350bd421506d3ff4fe53f34fb53eb4f7d3d94f553c34eed3af4e7d39d4e4d3914e2d3874e0537b4db53694d9d35d4d5d34f4d253454d0d3374cb53274c6530d4c1d2fd4b7d2d14b352c14afd2b94ad52b34abd2974a3d27d49e527349c525f494d247490523748c522b48a5223487d21d48351fb47d51ef479d1d747451c5470d1ab469d1a5468519b4635183460516f45a5163457d159451d14544e512d449d115442d10543f50f343c50e743250c142ed0b142bd0a5428d09d424d091421d08541ed07941cd069414503f40f503940ad025408501f403d0033ff4ffb3fbcfe93f64fd33f44fbb3ed4fb33eb4fa73e8cfa13e54f7f3dacf673d6cf593d4cf4f3d34f473d0cf313ca4f253c5cf0d3c2cf073be4eef3bb4edb3b54ed13b0ceb93adceb13a6ce953a3ce8739f4e7539c4e6b3974e59395ce4b38ece3538bce273884e1d385ce0937fcdfd37ccde73794ddb3754dd33734dc9371cdbd36dcdab368cd8d362cd873614d8135e4d693554d4f34fcd3d34b4d2b3484d1f344cd0f340cd0133eccf733c4ceb3394ce3331ccbb32e4cb532ccc9d3254c913224c8331dcc7331b4c61317cc5b3104c3130bcc253044c0b301cbfb2fd4be92f84bdd2f3cbcb2f0cbb92edcb9b2e64b932e34b892decb6f2d94b5d2d5cb512d1cb3f2cb4b292c8cb1b2c54b112c0caf32bc4aed2b9cae52b64acf2b04abd2ad4aab2aa4a9f2a64a972a4ca8b2a14a8129fca7b29d4a6f299ca632984a572924a3d28e4a312884a1f284c9fd27dc9f527bc9eb278c9d9271c9ad26a49a3266c98f262498525dc97125ac95f2564955253c94d252494324d492f24ac925248c91d241c90523e48f523bc8e923848dd236c8cb230c8bf22f48ad229489f226c88321c4869217c85d2164853214484120fc83320a4827208c821205480f20147f71fb47eb1f847db1f4c7cf1f347c91f0c7bb1ed479f1e7478d1e2c7791dcc76d1d847571d547511d3c74b1d147371c9c71f1c4c7091bf46fb1bdc6f11b7c6d91b4c6cd1b146bb1ae46ad1a8c6a11a746851a0c67f19e4665196c655194c64d1924647190463d18bc62b188c61f185c611183460717ec5f3179c5db17545d1173c5cb17245bf16cc5ad16ac5a7167c5991654593163c58115dc5651574557154452f14a4527146c5171454511142c509140c4ff13f44eb13844d5133c4cd131c4c112f44b112a44a31274493122c48111fc469118c45d115444f1124445110c43f10b4427109441b106440f10244070ff43fb0fd43f10f943df0f5c3d10f2c3c70ee43b30eb43a90e843970e3c38b0ddc3730dc436d0d7c35b0d643550d1c33d0cec3370cd432b0ca431d0c4c3050c042f90bd42ef0b9c2e30b742d70b3c2c50af42b30aac2a50a842950a4c28d0a1c2830a0427709ac269099425f0964257094424b090423b08e423308b4223087420b08241fd07dc1f307ac1e7077c1d3073c1cd07241c106ec1b706c41af06941a30664191063418505fc17b05d416f059c161057415b054414b04f413904dc133049411b0464115043c10d041c10103ec0f103bc0e903940e3037c0d3031c0c503040bf02d40b302b40a7028c09d025c095022c089020c07f01c406d01ac06701940610164053013c049011c04300f403b00d402f00ac029009401f0074017004c011003400b001c005000c002
def getP (i : ℕ) : ℕ := (psPack >>> (i * 14)) &&& 0x3fff

def rep (u p : ℕ) : ℕ → ℕ
  | 0 => u
  | t + 1 => rep u p t ||| (rep u p t <<< (p <<< t))

def pat (a len d : ℕ) : ℕ :=
  (rep 1 d (Nat.log2 (len / d + 1)) <<< (max 2 ((a + d - 1) / d) * d - a)) |||
    (rep 1 d (Nat.log2 (len / d + 1)) <<<
      ((len / d + 1 - (1 <<< Nat.log2 (len / d + 1))) * d + (max 2 ((a + d - 1) / d) * d - a)))

def orZ (l r : ℕ) : ℕ := if l = 0 then r else if r = 0 then l else l ||| r

def orTree (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, n => if n = 0 then 0 else f lo
  | fu + 1, lo, n =>
    if n = 0 then 0 else if n = 1 then f lo
    else orZ (orTree f fu lo (n / 2)) (orTree f fu (lo + n / 2) (n - n / 2))

def compMask (g : ℕ → ℕ) (a len lo n : ℕ) : ℕ :=
  orTree (fun i => if g i * g i < a + len then pat a len (g i) else 0) 20 lo n

def primeMask (g : ℕ → ℕ) (a len lo n : ℕ) : ℕ :=
  (2 ^ len - 1) ^^^ ((compMask g a len lo n ||| (if a = 0 then 3 else 0)) &&& (2 ^ len - 1))

def swStep (w t x : ℕ) : ℕ :=
  (x &&& rep (2 ^ w - 1) (2 * w) t) + ((x >>> w) &&& rep (2 ^ w - 1) (2 * w) t)

def sw (T : ℕ) : ℕ → ℕ
  | 0 => T
  | e + 1 => swStep (2 ^ e) (19 - e) (sw T e)

def fld (x w j : ℕ) : ℕ := (x >>> (j * w)) % 2 ^ w

def fsum (y w : ℕ) (wt : ℕ → ℕ) (b0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => fsum y w wt b0 i + fld y w i * wt (b0 + i)

def segLen (k : ℕ) : ℕ := min 1048576 (100000001 - k * 1048576)

def segVal (wt : ℕ → ℕ) (k : ℕ) : ℕ :=
  fsum (sw (primeMask getP (k * 1048576) (segLen k) 0 1229) 17) 131072 wt (k * 8) 8

def cnt (T a w : ℕ) : ℕ := ∑ i ∈ Finset.range w, if T.testBit (a + i) = true then 1 else 0

def F (wt : ℕ → ℕ) (n : ℕ) : ℕ := if n.Prime ∧ n ≤ 100000000 then wt (n / 131072) else 0

def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo f n + f n

/- Part 1: periodic bit patterns by doubling -/

lemma one_testBit (m : ℕ) : (1 : ℕ).testBit m = decide (m = 0) := by
  have h := Nat.testBit_two_pow_sub_one 1 m
  rw [show (2 : ℕ) ^ 1 - 1 = 1 from rfl] at h
  rw [h]
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; rfl
  · have h1 : ¬ m < 1 := by omega
    have h2 : ¬ m = 0 := by omega
    simp [h1, h2]

lemma rep_testBit (u p : ℕ) : ∀ t n, (rep u p t).testBit n = true ↔
    ∃ q, q < 2 ^ t ∧ q * p ≤ n ∧ u.testBit (n - q * p) = true := by
  intro t
  induction t with
  | zero =>
    intro n
    constructor
    · intro h
      refine ⟨0, by norm_num, by omega, ?_⟩
      rw [Nat.zero_mul, Nat.sub_zero]; exact h
    · rintro ⟨q, hq, _, h⟩
      have hq0 : q = 0 := by rw [pow_zero] at hq; omega
      subst hq0
      rw [Nat.zero_mul, Nat.sub_zero] at h; exact h
  | succ t ih =>
    intro n
    have hsh : p <<< t = 2 ^ t * p := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
    have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; omega
    rw [rep, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, ih, ih, hsh, hpow]
    constructor
    · rintro (⟨q, hq, hqn, h⟩ | ⟨hge, q, hq, hqn, h⟩)
      · exact ⟨q, by omega, hqn, h⟩
      · have hmul : (q + 2 ^ t) * p = q * p + 2 ^ t * p := Nat.add_mul _ _ _
        refine ⟨q + 2 ^ t, by omega, by omega, ?_⟩
        rw [hmul, show n - (q * p + 2 ^ t * p) = n - 2 ^ t * p - q * p by omega]; exact h
    · rintro ⟨q, hq, hqn, h⟩
      by_cases hlt : q < 2 ^ t
      · exact Or.inl ⟨q, hlt, hqn, h⟩
      · right
        have hmul : q * p = (q - 2 ^ t) * p + 2 ^ t * p := by
          rw [← Nat.add_mul]; congr 1; omega
        refine ⟨by omega, q - 2 ^ t, by omega, by omega, ?_⟩
        rw [show n - 2 ^ t * p - (q - 2 ^ t) * p = n - q * p by omega]; exact h

lemma gp_testBit {d : ℕ} (hd : 0 < d) (t n : ℕ) :
    (rep 1 d t).testBit n = true ↔ d ∣ n ∧ n < 2 ^ t * d := by
  rw [rep_testBit]
  constructor
  · rintro ⟨q, hq, hqn, h⟩
    rw [one_testBit, decide_eq_true_eq] at h
    have hn : n = q * d := by omega
    refine ⟨Dvd.intro_left q hn.symm, ?_⟩
    rw [hn]; exact (Nat.mul_lt_mul_right hd).mpr hq
  · rintro ⟨⟨c, hc⟩, hlt⟩
    have hn : n = c * d := by rw [hc, Nat.mul_comm]
    refine ⟨c, ?_, by omega, ?_⟩
    · rw [hn] at hlt; exact (Nat.mul_lt_mul_right hd).mp hlt
    · rw [one_testBit, decide_eq_true_eq]; omega

lemma mk_testBit {w : ℕ} (hw : 0 < w) (t n : ℕ) :
    (rep (2 ^ w - 1) (2 * w) t).testBit n = true ↔ n % (2 * w) < w ∧ n < 2 ^ t * (2 * w) := by
  have h2w : 0 < 2 * w := by omega
  rw [rep_testBit]
  constructor
  · rintro ⟨q, hq, hqn, h⟩
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
    have hn : n = (n - q * (2 * w)) + q * (2 * w) := by omega
    have hmod : n % (2 * w) = n - q * (2 * w) := by
      rw [hn, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨by omega, ?_⟩
    have h1 : (q + 1) * (2 * w) ≤ 2 ^ t * (2 * w) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (q + 1) * (2 * w) = q * (2 * w) + 2 * w := by rw [Nat.add_mul, Nat.one_mul]
    omega
  · rintro ⟨hmod, hlt⟩
    have hdm := Nat.div_add_mod n (2 * w)
    have hcomm : 2 * w * (n / (2 * w)) = n / (2 * w) * (2 * w) := Nat.mul_comm _ _
    refine ⟨n / (2 * w), ?_, by omega, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul h2w).mpr hlt
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; omega

lemma pat_testBit {a len d i : ℕ} (hd : 2 ≤ d) (hi : i < len) :
    (pat a len d).testBit i = true ↔ d ∣ a + i ∧ 2 * d ≤ a + i := by
  have hd0 : 0 < d := by omega
  unfold pat
  obtain ⟨k, hk⟩ : ∃ k, k = len / d + 1 := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = max 2 ((a + d - 1) / d) := ⟨_, rfl⟩
  rw [← hk, ← hm0]
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.log2 k := ⟨_, rfl⟩
  rw [← ht]
  have hk0 : k ≠ 0 := by rw [hk]; exact Nat.succ_ne_zero _
  have ht1 : 2 ^ t ≤ k := ht ▸ Nat.log2_self_le hk0
  have ht2 : k < 2 ^ t + 2 ^ t := by
    have h := @Nat.lt_log2_self k
    rw [← ht, pow_succ] at h; omega
  have hm2 : 2 ≤ m0 := hm0 ▸ le_max_left _ _
  have hma : a ≤ m0 * d := by
    have h1 : (a + d - 1) / d ≤ m0 := hm0 ▸ le_max_right _ _
    have h2 : a ≤ (a + d - 1) / d * d := by
      have h3 := Nat.div_add_mod (a + d - 1) d
      have h4 := Nat.mod_lt (a + d - 1) hd0
      have h5 : d * ((a + d - 1) / d) = (a + d - 1) / d * d := Nat.mul_comm _ _
      omega
    exact h2.trans (Nat.mul_le_mul_right d h1)
  have hlen : len < k * d := by
    have h3 := Nat.div_add_mod len d
    have h4 := Nat.mod_lt len hd0
    have h5 : k * d = d * (len / d) + d := by rw [hk, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have h1s : 1 <<< t = 2 ^ t := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h1s, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, gp_testBit hd0,
    gp_testBit hd0]
  obtain ⟨s, hs⟩ : ∃ s, s = m0 * d - a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = k - 2 ^ t := ⟨_, rfl⟩
  rw [← hs, ← hc]
  constructor
  · rintro (⟨hsi, ⟨e, he⟩, _⟩ | ⟨hsi, ⟨e, he⟩, _⟩)
    · have he' : i - s = e * d := by rw [he, Nat.mul_comm]
      have h1 : (m0 + e) * d = a + i := by rw [Nat.add_mul]; omega
      refine ⟨Dvd.intro_left _ h1, ?_⟩
      rw [← h1]; exact Nat.mul_le_mul_right d (by omega)
    · have he' : i - (c * d + s) = e * d := by rw [he, Nat.mul_comm]
      have h1 : (m0 + c + e) * d = a + i := by rw [Nat.add_mul, Nat.add_mul]; omega
      refine ⟨Dvd.intro_left _ h1, ?_⟩
      rw [← h1]; exact Nat.mul_le_mul_right d (by omega)
  · rintro ⟨⟨m, hm⟩, h2⟩
    have hm' : a + i = m * d := by rw [hm, Nat.mul_comm]
    have hm2' : 2 ≤ m := by
      by_contra hlt
      have h3 : m * d ≤ 1 * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hmq : (a + d - 1) / d ≤ m := by
      rw [Nat.div_le_iff_le_mul_add_pred hd0]; omega
    have hm0m : m0 ≤ m := hm0 ▸ max_le hm2' hmq
    obtain ⟨e, rfl⟩ : ∃ e, m = m0 + e := ⟨m - m0, by omega⟩
    rw [Nat.add_mul] at hm'
    have hek : e < k := by
      by_contra hge
      have h3 : k * d ≤ e * d := Nat.mul_le_mul_right d (by omega)
      omega
    by_cases he : e < 2 ^ t
    · left
      refine ⟨by omega, ⟨e, by rw [Nat.mul_comm d e]; omega⟩, ?_⟩
      have h3 : e * d < 2 ^ t * d := (Nat.mul_lt_mul_right hd0).mpr he
      omega
    · right
      have h4 : e * d = (e - c) * d + c * d := by rw [← Nat.add_mul]; congr 1; omega
      refine ⟨by omega, ⟨e - c, by rw [Nat.mul_comm d (e - c)]; omega⟩, ?_⟩
      have h3 : (e - c) * d < 2 ^ t * d := (Nat.mul_lt_mul_right hd0).mpr (by omega)
      omega

/- Part 2: balanced OR over an index range -/

lemma orZ_eq (l r : ℕ) : orZ l r = l ||| r := by
  unfold orZ
  split_ifs with h1 h2
  · rw [h1, Nat.zero_or]
  · rw [h2, Nat.or_zero]
  · rfl

lemma orTree_testBit (f : ℕ → ℕ) (i : ℕ) : ∀ fu lo n, n ≤ 2 ^ fu →
    ((orTree f fu lo n).testBit i = true ↔ ∃ j, lo ≤ j ∧ j < lo + n ∧ (f j).testBit i = true) := by
  intro fu
  induction fu with
  | zero =>
    intro lo n hn
    rw [pow_zero] at hn
    unfold orTree
    split_ifs with h0
    · subst h0
      rw [Nat.zero_testBit]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨j, h1, h2, _⟩; omega
    · constructor
      · intro h; exact ⟨lo, le_rfl, by omega, h⟩
      · rintro ⟨j, h1, h2, h⟩
        have hj : j = lo := by omega
        rw [hj] at h; exact h
  | succ fu ih =>
    intro lo n hn
    have hp : 2 ^ (fu + 1) = 2 ^ fu + 2 ^ fu := by rw [pow_succ]; omega
    unfold orTree
    split_ifs with h0 h1
    · subst h0
      rw [Nat.zero_testBit]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨j, h1, h2, _⟩; omega
    · constructor
      · intro h; exact ⟨lo, le_rfl, by omega, h⟩
      · rintro ⟨j, h2, h3, h⟩
        have hj : j = lo := by omega
        rw [hj] at h; exact h
    · rw [orZ_eq, Nat.testBit_lor, Bool.or_eq_true, ih lo (n / 2) (by omega),
        ih (lo + n / 2) (n - n / 2) (by omega)]
      constructor
      · rintro (⟨j, h2, h3, h⟩ | ⟨j, h2, h3, h⟩)
        · exact ⟨j, h2, by omega, h⟩
        · exact ⟨j, by omega, by omega, h⟩
      · rintro ⟨j, h2, h3, h⟩
        by_cases hj : j < lo + n / 2
        · exact Or.inl ⟨j, h2, hj, h⟩
        · exact Or.inr ⟨j, by omega, by omega, h⟩

/- Part 3: the sieve mask of a segment -/

lemma three_testBit (i : ℕ) : (3 : ℕ).testBit i = decide (i < 2) := by
  have h := Nat.testBit_two_pow_sub_one 2 i
  rw [show (2 : ℕ) ^ 2 - 1 = 3 from rfl] at h
  exact h

lemma primeMask_testBit (g : ℕ → ℕ) (a len lo n : ℕ) (hn : n ≤ 2 ^ 20) (ha : a = 0 ∨ 2 ≤ a)
    (hg : ∀ j, lo ≤ j → j < lo + n → 2 ≤ g j)
    (hc : ∀ q : ℕ, q.Prime → q * q < a + len → ∃ j, lo ≤ j ∧ j < lo + n ∧ g j = q) (i : ℕ) :
    (primeMask g a len lo n).testBit i = true ↔ i < len ∧ (a + i).Prime := by
  unfold primeMask
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < len
  swap
  · simp [hi]
  have hC : (compMask g a len lo n).testBit i = true ↔
      ∃ j, lo ≤ j ∧ j < lo + n ∧ g j * g j < a + len ∧ g j ∣ a + i ∧ 2 * g j ≤ a + i := by
    unfold compMask
    rw [orTree_testBit _ i 20 lo n hn]
    constructor
    · rintro ⟨j, h1, h2, h⟩
      by_cases hlt : g j * g j < a + len
      · rw [if_pos hlt, pat_testBit (hg j h1 h2) hi] at h
        exact ⟨j, h1, h2, hlt, h⟩
      · rw [if_neg hlt, Nat.zero_testBit] at h
        exact absurd h (by decide)
    · rintro ⟨j, h1, h2, hlt, h⟩
      refine ⟨j, h1, h2, ?_⟩
      rw [if_pos hlt, pat_testBit (hg j h1 h2) hi]
      exact h
  have hZ : (if a = 0 then 3 else 0 : ℕ).testBit i = true ↔ a = 0 ∧ i < 2 := by
    split_ifs with h0
    · rw [three_testBit, decide_eq_true_eq]; exact ⟨fun h => ⟨h0, h⟩, fun h => h.2⟩
    · rw [Nat.zero_testBit]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 h0⟩
  have hkey : ((compMask g a len lo n).testBit i || (if a = 0 then 3 else 0 : ℕ).testBit i) = false ↔
      (a + i).Prime := by
    rw [Bool.or_eq_false_iff, ← Bool.not_eq_true, ← Bool.not_eq_true, hC, hZ]
    constructor
    · rintro ⟨hnc, hnz⟩
      by_contra hnp
      have h2 : 2 ≤ a + i := by
        by_contra hlt
        exact hnz ⟨by omega, by omega⟩
      have hq : (a + i).minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd : (a + i).minFac ∣ a + i := Nat.minFac_dvd _
      have hsq : (a + i).minFac * (a + i).minFac ≤ a + i := by
        have h := Nat.minFac_sq_le_self (by omega : 0 < a + i) hnp
        rw [sq] at h; exact h
      obtain ⟨j, h3, h4, h5⟩ := hc _ hq (by omega)
      refine hnc ⟨j, h3, h4, by rw [h5]; omega, by rw [h5]; exact hdvd, ?_⟩
      rw [h5]
      have h6 := hq.two_le
      have h7 : 2 * (a + i).minFac ≤ (a + i).minFac * (a + i).minFac := Nat.mul_le_mul_right _ h6
      omega
    · intro hp
      refine ⟨?_, ?_⟩
      · rintro ⟨j, h1, h2, _, hdvd, h2d⟩
        have h3 := hg j h1 h2
        rcases (Nat.dvd_prime hp).mp hdvd with h4 | h4
        · omega
        · omega
      · rintro ⟨h0, h2⟩
        have := hp.two_le
        omega
  rw [decide_eq_true hi, Bool.and_true]
  constructor
  · intro h
    refine ⟨hi, hkey.mp ?_⟩
    revert h
    cases ((compMask g a len lo n).testBit i || (if a = 0 then 3 else 0 : ℕ).testBit i) <;> simp
  · rintro ⟨_, hp⟩
    rw [hkey.mpr hp]; rfl

/- Part 4: the primes below 10001, from a small run of the same sieve -/

theorem list_eq :
    orTree (fun j => 1 <<< getP j) 20 0 1229 = primeMask (fun j => j) 0 10001 2 99 := by
  decide +kernel

lemma shiftOne_testBit (m i : ℕ) : (1 <<< m).testBit i = true ↔ i = m := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, one_testBit, decide_eq_true_eq]
  omega

lemma small_spec (i : ℕ) :
    (primeMask (fun j => j) 0 10001 2 99).testBit i = true ↔ i < 10001 ∧ i.Prime := by
  have h := primeMask_testBit (fun j => j) 0 10001 2 99 (by norm_num) (Or.inl rfl)
    (fun j h1 _ => h1) (fun q hq hlt => ⟨q, hq.two_le, by nlinarith, rfl⟩) i
  rw [Nat.zero_add] at h
  exact h

lemma getP_spec (i : ℕ) : (∃ j, j < 1229 ∧ getP j = i) ↔ i < 10001 ∧ i.Prime := by
  rw [← small_spec, ← list_eq, orTree_testBit _ i 20 0 1229 (by norm_num)]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, Nat.zero_le _, by omega, (shiftOne_testBit _ _).mpr rfl⟩
  · rintro ⟨j, _, hj, h⟩
    exact ⟨j, by omega, ((shiftOne_testBit _ _).mp h).symm⟩

lemma seg_testBit {k : ℕ} (hk : k < 96) (i : ℕ) :
    (primeMask getP (k * 1048576) (segLen k) 0 1229).testBit i = true ↔
      i < 1048576 ∧ k * 1048576 + i ≤ 100000000 ∧ (k * 1048576 + i).Prime := by
  have hg : ∀ j, 0 ≤ j → j < 0 + 1229 → 2 ≤ getP j := fun j _ hj =>
    ((getP_spec _).mp ⟨j, by omega, rfl⟩).2.two_le
  have hc : ∀ q : ℕ, q.Prime → q * q < k * 1048576 + segLen k →
      ∃ j, 0 ≤ j ∧ j < 0 + 1229 ∧ getP j = q := by
    intro q hq hlt
    have hle : k * 1048576 + segLen k ≤ 100000001 := by unfold segLen; omega
    have hq' : q < 10001 := by nlinarith
    obtain ⟨j, hj, h⟩ := (getP_spec q).mpr ⟨hq', hq⟩
    exact ⟨j, Nat.zero_le _, by omega, h⟩
  rw [primeMask_testBit getP (k * 1048576) (segLen k) 0 1229 (by norm_num) (by omega) hg hc i]
  unfold segLen
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h3⟩

/- Part 5: bit-parallel counting -/

lemma cnt_le (T a w : ℕ) : cnt T a w ≤ w := by
  unfold cnt
  calc ∑ i ∈ Finset.range w, (if T.testBit (a + i) = true then 1 else 0)
      ≤ ∑ _i ∈ Finset.range w, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = w := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_one]

lemma cnt_add (T a u v : ℕ) : cnt T a (u + v) = cnt T a u + cnt T (a + u) v := by
  unfold cnt
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

lemma cnt_zero_of_lt {T a w M : ℕ} (hT : T < 2 ^ M) (ha : M ≤ a) : cnt T a w = 0 := by
  unfold cnt
  apply Finset.sum_eq_zero
  intro i _
  have h : T.testBit (a + i) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hT (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [h]; rfl

lemma fld_testBit (x w j i : ℕ) :
    (fld x w j).testBit i = (decide (i < w) && x.testBit (j * w + i)) := by
  unfold fld
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

lemma fld_zero (x w : ℕ) : fld x w 0 = x % 2 ^ w := by
  unfold fld
  rw [Nat.zero_mul, Nat.shiftRight_zero]

lemma fld_succ (x w j : ℕ) : fld x w (j + 1) = fld (x / 2 ^ w) w j := by
  unfold fld
  rw [show (j + 1) * w = w + j * w by ring, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x w]

lemma fld_add {p A B : ℕ} (h : ∀ j, fld A p j + fld B p j < 2 ^ p) (j : ℕ) :
    fld (A + B) p j = fld A p j + fld B p j := by
  induction j generalizing A B with
  | zero =>
    have h0 := h 0
    rw [fld_zero, fld_zero] at h0
    rw [fld_zero, fld_zero, fld_zero, Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ j ih =>
    have h0 := h 0
    rw [fld_zero, fld_zero] at h0
    have hdiv : (A + B) / 2 ^ p = A / 2 ^ p + B / 2 ^ p := by
      rw [Nat.add_div (Nat.two_pow_pos p), if_neg (by omega), Nat.add_zero]
    rw [fld_succ, fld_succ, fld_succ, hdiv]
    exact ih (fun j => by rw [← fld_succ, ← fld_succ]; exact h (j + 1))

lemma fld_one (T j : ℕ) : fld T 1 j = cnt T (j * 1) 1 := by
  unfold fld cnt
  rw [Finset.sum_range_one, Nat.add_zero, Nat.mul_one, pow_one, Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : T / 2 ^ j % 2 = 1
  · rw [if_pos (decide_eq_true h), h]
  · rw [if_neg (fun hd => h (of_decide_eq_true hd))]; omega

lemma fld_and_mask {w : ℕ} (hw : 0 < w) (t z j : ℕ) :
    fld (z &&& rep (2 ^ w - 1) (2 * w) t) (2 * w) j = if j < 2 ^ t then fld z w (2 * j) else 0 := by
  have hm := mk_testBit hw t
  apply Nat.eq_of_testBit_eq
  intro i
  rw [fld_testBit, Nat.testBit_and]
  by_cases hj : j < 2 ^ t
  · rw [if_pos hj, fld_testBit]
    by_cases hi : i < w
    · have h1 : (rep (2 ^ w - 1) (2 * w) t).testBit (j * (2 * w) + i) = true := by
        rw [hm]
        refine ⟨?_, ?_⟩
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; exact hi
        · have h2 : (j + 1) * (2 * w) ≤ 2 ^ t * (2 * w) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h2; omega
      rw [h1, Bool.and_true, decide_eq_true hi, decide_eq_true (by omega : i < 2 * w),
        show j * (2 * w) + i = 2 * j * w + i by ring]
    · rw [decide_eq_false hi, Bool.false_and]
      by_cases hi2 : i < 2 * w
      · have h1 : (rep (2 ^ w - 1) (2 * w) t).testBit (j * (2 * w) + i) = false := by
          rw [← Bool.not_eq_true, hm]
          rintro ⟨h, _⟩
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi2] at h
          omega
        rw [h1, Bool.and_false, Bool.and_false]
      · rw [decide_eq_false hi2, Bool.false_and]
  · rw [if_neg hj, Nat.zero_testBit]
    have h1 : (rep (2 ^ w - 1) (2 * w) t).testBit (j * (2 * w) + i) = false := by
      rw [← Bool.not_eq_true, hm]
      rintro ⟨_, h⟩
      have h2 : 2 ^ t * (2 * w) ≤ j * (2 * w) := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [h1, Bool.and_false, Bool.and_false]

lemma fld_shift (x w j : ℕ) : fld (x >>> w) w (2 * j) = fld x w (2 * j + 1) := by
  unfold fld
  rw [← Nat.shiftRight_add, show w + 2 * j * w = (2 * j + 1) * w by ring]

lemma swStep_fld {T x w t : ℕ} (hw : 0 < w) (hT : T < 2 ^ (2 ^ t * (2 * w)))
    (hx : ∀ j, fld x w j = cnt T (j * w) w) (j : ℕ) :
    fld (swStep w t x) (2 * w) j = cnt T (j * (2 * w)) (2 * w) := by
  have hA : ∀ j, fld (x &&& rep (2 ^ w - 1) (2 * w) t) (2 * w) j = cnt T (2 * j * w) w := by
    intro j
    rw [fld_and_mask hw]
    split_ifs with hj
    · exact hx _
    · have h2 : 2 ^ t * (2 * w) ≤ j * (2 * w) := Nat.mul_le_mul_right _ (by omega)
      exact (cnt_zero_of_lt hT (by rw [show 2 * j * w = j * (2 * w) by ring]; exact h2)).symm
  have hB : ∀ j, fld ((x >>> w) &&& rep (2 ^ w - 1) (2 * w) t) (2 * w) j =
      cnt T ((2 * j + 1) * w) w := by
    intro j
    rw [fld_and_mask hw]
    split_ifs with hj
    · rw [fld_shift]; exact hx _
    · have h2 : 2 ^ t * (2 * w) ≤ j * (2 * w) := Nat.mul_le_mul_right _ (by omega)
      exact (cnt_zero_of_lt hT (by
        rw [show (2 * j + 1) * w = j * (2 * w) + w by ring]; omega)).symm
  have hbound : ∀ j, fld (x &&& rep (2 ^ w - 1) (2 * w) t) (2 * w) j +
      fld ((x >>> w) &&& rep (2 ^ w - 1) (2 * w) t) (2 * w) j < 2 ^ (2 * w) := by
    intro j
    rw [hA, hB]
    have h1 := cnt_le T (2 * j * w) w
    have h2 := cnt_le T ((2 * j + 1) * w) w
    have h3 : 2 * w < 2 ^ (2 * w) := Nat.lt_two_pow_self
    omega
  unfold swStep
  rw [fld_add hbound, hA, hB, show j * (2 * w) = 2 * j * w by ring, two_mul w, cnt_add,
    show 2 * j * w + w = (2 * j + 1) * w by ring]

lemma sw_fld {T : ℕ} (hT : T < 2 ^ 1048576) :
    ∀ e, e ≤ 17 → ∀ j, fld (sw T e) (2 ^ e) j = cnt T (j * 2 ^ e) (2 ^ e)
  | 0, _, j => by
    rw [pow_zero]; exact fld_one T j
  | e + 1, he, j => by
    have ih := sw_fld hT e (by omega)
    have h2 : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ]; ring
    have h3 : 2 ^ (19 - e) * (2 * 2 ^ e) = 1048576 := by
      rw [← h2, ← pow_add, show 19 - e + (e + 1) = 20 by omega]; norm_num
    have hT' : T < 2 ^ (2 ^ (19 - e) * (2 * 2 ^ e)) := by rw [h3]; exact hT
    rw [show sw T (e + 1) = swStep (2 ^ e) (19 - e) (sw T e) from rfl, h2]
    exact swStep_fld (Nat.two_pow_pos e) hT' ih j

lemma fsum_eq (y w : ℕ) (wt : ℕ → ℕ) (b0 n : ℕ) :
    fsum y w wt b0 n = ∑ i ∈ Finset.range n, fld y w i * wt (b0 + i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fsum, ih, Finset.sum_range_succ]

/- Part 6: what a segment value is -/

lemma sum_blocks (f : ℕ → ℕ) (W c : ℕ) : ∀ m,
    ∑ i ∈ Finset.range m, ∑ n ∈ Finset.Ico ((c + i) * W) ((c + i + 1) * W), f n =
      ∑ n ∈ Finset.Ico (c * W) ((c + m) * W), f n
  | 0 => by rw [Finset.sum_range_zero, Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_blocks f W c m, ← Nat.add_assoc,
      Finset.sum_Ico_consecutive _ (Nat.mul_le_mul_right W (by omega))
        (Nat.mul_le_mul_right W (by omega))]

lemma block_eq {k i : ℕ} (hk : k < 96) (hi : i < 8) (wt : ℕ → ℕ) :
    cnt (primeMask getP (k * 1048576) (segLen k) 0 1229) (i * 131072) 131072 * wt (k * 8 + i) =
      ∑ n ∈ Finset.Ico ((k * 8 + i) * 131072) ((k * 8 + i + 1) * 131072), F wt n := by
  rw [Finset.sum_Ico_eq_sum_range,
    show (k * 8 + i + 1) * 131072 - (k * 8 + i) * 131072 = 131072 by omega, cnt, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  unfold F
  have hdiv : ((k * 8 + i) * 131072 + r) / 131072 = k * 8 + i := by omega
  have hidx : (k * 8 + i) * 131072 + r = k * 1048576 + (i * 131072 + r) := by omega
  rw [hdiv, hidx]
  by_cases hb : (primeMask getP (k * 1048576) (segLen k) 0 1229).testBit (i * 131072 + r) = true
  · have h := (seg_testBit hk _).mp hb
    rw [if_pos hb, Nat.one_mul, if_pos ⟨h.2.2, h.2.1⟩]
  · rw [if_neg hb, Nat.zero_mul, if_neg]
    rintro ⟨hp, hle⟩
    exact hb ((seg_testBit hk _).mpr ⟨by omega, hle, hp⟩)

lemma segVal_eq {k : ℕ} (hk : k < 96) (wt : ℕ → ℕ) :
    segVal wt k = ∑ n ∈ Finset.Ico (k * 1048576) ((k + 1) * 1048576), F wt n := by
  unfold segVal
  rw [fsum_eq]
  have hT : primeMask getP (k * 1048576) (segLen k) 0 1229 < 2 ^ 1048576 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [← Bool.not_eq_true, seg_testBit hk]
    rintro ⟨h, _⟩
    omega
  have hf := sw_fld hT 17 le_rfl
  rw [show (2 : ℕ) ^ 17 = 131072 by norm_num] at hf
  have h1 : ∀ i ∈ Finset.range 8,
      fld (sw (primeMask getP (k * 1048576) (segLen k) 0 1229) 17) 131072 i * wt (k * 8 + i) =
        ∑ n ∈ Finset.Ico ((k * 8 + i) * 131072) ((k * 8 + i + 1) * 131072), F wt n := by
    intro i hi
    rw [hf, block_eq hk (Finset.mem_range.mp hi)]
  rw [Finset.sum_congr rfl h1, sum_blocks (F wt) 131072 (k * 8) 8,
    show k * 8 * 131072 = k * 1048576 by omega,
    show (k * 8 + 8) * 131072 = (k + 1) * 1048576 by omega]

lemma total_eq (wt : ℕ → ℕ) :
    ∑ k ∈ Finset.range 96, segVal wt k =
      ∑ n ∈ Finset.range 100000001, if n.Prime then wt (n / 131072) else 0 := by
  rw [Finset.sum_congr rfl (fun k hk => segVal_eq (Finset.mem_range.mp hk) wt)]
  have h := sum_blocks (F wt) 1048576 0 96
  simp only [Nat.zero_add, Nat.zero_mul] at h
  rw [h, ← Finset.range_eq_Ico]
  symm
  calc ∑ n ∈ Finset.range 100000001, (if n.Prime then wt (n / 131072) else 0)
      = ∑ n ∈ Finset.range 100000001, F wt n := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [Finset.mem_range] at hn
        unfold F
        by_cases hp : n.Prime
        · rw [if_pos hp, if_pos ⟨hp, by omega⟩]
        · rw [if_neg hp, if_neg (fun h => hp h.1)]
    _ = ∑ n ∈ Finset.range (96 * 1048576), F wt n := by
        apply Finset.sum_subset
        · intro x hx
          rw [Finset.mem_range] at hx ⊢
          omega
        · intro n _ hn
          rw [Finset.mem_range] at hn
          unfold F
          rw [if_neg]
          rintro ⟨_, h⟩
          omega

lemma sumTo_eq (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, Finset.sum_range_succ]

theorem forall_lt_step {P : ℕ → Prop} {n : ℕ} (h : ∀ k < n, P k) (hn : P n) :
    ∀ k < n + 1, P k := by
  intro k hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | h1
  · exact h k h1
  · exact h1 ▸ hn

/- Part 7: rational upper bounds for the logarithm at the block ends.
`getJ i` is an integer with `(i+1) * 2^17 ≤ (1 + 2^-13) ^ getJ i`, so `log p ≤ getJ i / 2^13` for `p` in block `i`. -/

def jPack : ℕ := 0x24d81935da4d6b935824d569352e4d40934d64d2a9347e4d149342a4cff933d24ce99337a4cd3933224cbd932ca4ca7932724c919321a4c7b931c24c65931664c4e9310e4c38930b64c229305a4c0b930024bf592fa64bde92f4e4bc792ef24bb192e964b9a92e3e4b8392de24b6c92d864b5592d2a4b3e92cce4b2792c724b1092c124af992bb64ae292b5a4aca92afe4ab392a9e4a9b92a424a84929e24a6c929824a55929264a3d928c64a25928664a0d9280649f5927a649dd9274649c5926e649ad92686499592622497c925c2496492562494b924fe49339249e491a9243a4902923d648e99237648d09231248b7922ae489e9224a4885921e6486c9217e48539211a483a920b648209204e480791fea47ed91f8247d491f1e47ba91eb647a091e4e478691de6476c91d7e475291d16473891cae471e91c46470491bde46ea91b7246cf91b0a46b591a9e469a91a36467f919ca46659195e464a918f2462f9188646149181a45f9917ae45dd9174245c2916d245a791666458b915f645709158a45549151a4538914aa451c9143a4500913ca44e49135a44c8912ea44ac9127a448f91206447391196445691122443a910ae441d9103e440090fca43e390f5643c690ee243a990e6a438c90df6436e90d82435190d0a433390c96431690c1e42f890ba642da90b2e42bc90ab6429e90a3e4280909c642619094a4243908d24224908564206907da41e79075e41c8906e241a990666418a905ea416a9056e414b904ee412c90472410c903f240ec9037240cc902f240ac90272408c901f2406c90172404c900ee402b9006e400a8ffea3fea8ff663fc98fee23fa88fe5e3f878fdda3f658fd563f448fcce3f228fc463f008fbc23edf8fb3a3ebd8fab23e9a8fa263e788f99e3e568f9163e338f88a3e118f7fe3dee8f7723dcb8f6e63da78f65a3d848f5ca3d618f53e3d3d8f4ae3d198f41e3cf58f38e3cd18f2fe3cad8f26e3c898f1da3c648f14a3c3f8f0b63c1a8f0223bf58ef8e3bd08eef63bab8ee623b858edca3b5f8ed323b398ec9a3b138ec023aed8eb6a3ac78eace3aa08ea363a798e99a3a528e8fe3a2b8e85e3a048e7c239dc8e72239b48e682398c8e5e239648e542393c8e49e39138e3fe38ea8e35a38c18e2b638988e212386f8e16a38458e0c2381b8e01a37f18df7237c78deca379d8de1e37728dd7637478dcca371c8dc1a36f18db6e36c58dabe36998da0e366d8d95e36418d8ae36158d7fa35e88d74635bb8d692358d8d5de35608d52635328d46e35048d3b634d68d2fe34a78d24234798d18634498d0ca341a8d00a33ea8cf4e33bb8ce8a338a8cdca335a8cd0a33298cc4632f88cb7e32c78caba32958c9f232638c92a32318c86231fe8c79631cb8c6ca31988c5fa31658c52e31318c45e30fd8c38a30c88c2ba30938c1e6305e8c10e30288c03a2ff38bf622fbc8be862f868bdaa2f4f8bcce2f178bbf22ee08bb122ea88ba2e2e6f8b94e2e368b86a2dfd8b7822dc38b69a2d898b5b22d4f8b4c62d148b3da2cd88b2ea2c9c8b1fa2c608b10a2c248b0162be68af222ba98ae2a2b6b8ad322b2c8ac362aed8ab362aae8aa3a2a6e8a9362a2d8a83629ec8a72e29ab8a62a29698a51e29268a41228e38a306289f8a1f6285b8a0e2281689fce27d089eba278a89d9e274489c8226fd89b6626b589a46266c899222623897fa25d9896d2258f895a625448947a24f88934a24ab89216245e890de241088fa623c188e66237288d2a232188be622d088a9e227e88956222b8880a21d8886ba218388566212e8840e20d8882b2208188156202987ff21fd087e8e1f7687d221f1a87bb61ebe87a421e61878ca1e03877521da4875d21d448744e1ce2872c61c7f871361c1b86fa61bb686e0e1b5086c721ae886ad21a7f8692a1a158677e19a9865ca193c8641618cd86256185d8609217eb85ec6177885cf6170385b1e168c8594216138575a15998556e151d8537a149f8517e141f84f7a139d84d6e131984b5a12928493a120a84716117f844e610f2842aa1062840660fd083e1a0f3b83bbe0ea38395a0e08836ea0d6b8346e0cca831e60c2682f4e0b7f82caa0ad4829fa0a268273a09748246a08be82186080481e96074581b9206828187e05ba8155604ee81216041b80ec2034480b5a0266807d601838043e009980085ffa87fcb5feb07f8c1fdaf7f4b1fca77f081fb967ec29fa7c7e7adf9577e305f8277de2df6ec7d929f5a57d3f1f44f7ce7df2eb7c8cdf1767c2d9eff07bc99ee577b609eca77af1deae07a7cde8fe7a009e6fe797c5e4db78ef1e29278575e01b77b35dd7077011da87763ddd75375661d3c47474dcfc373635cb2e72279c5d670b25bf6a6ee95b75f6c9c1ac9a695d99c4163d1d7919
def getJ (i : ℕ) : ℕ := (jPack >>> (i * 18)) &&& 0x3ffff

def logChk : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 =>
    logChk lo n && decide ((lo + n + 1) * 131072 * 2 ^ (13 * getJ (lo + n)) ≤ 8193 ^ getJ (lo + n))

lemma logChk_spec (lo : ℕ) : ∀ n, logChk lo n = true → ∀ i, lo ≤ i → i < lo + n →
    (i + 1) * 131072 * 2 ^ (13 * getJ i) ≤ 8193 ^ getJ i
  | 0, _, i, h1, h2 => by omega
  | n + 1, h, i, h1, h2 => by
    rw [logChk, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hi : i < lo + n
    · exact logChk_spec lo n h.1 i h1 hi
    · have hi' : i = lo + n := by omega
      rw [hi']; exact h.2

def sPack : ℕ := 0xbc0769bb01feaa734002009bdf7b0200943ef401ffcf0082020149c13f02002e0cc901ff164e9a01ffc610640200b4c97f01ff0c5abb02001d440a01ffe13ace02003d38bd02005ec28301fec69d0901ff7c841e02006e21b1020192fbd301ffb299d002000e5a0301fecfb18501ffaa13d601ffdcf530020076bbd601ff74afa001ffa08521020168db5701ffe39a3302008ad44901ff19606a0200b9622a0200dc5c900200887b1901fead93fe0200e815d502004811ed01fee588100200b29c9c01ff933f8301ff6ebf9002013069e50200a8454f01ffd8ddc201fe9985e202001f4ae301fff006b1020004491c02010fafee02000c5cf501fe6d89c902001da3a90200cf3c410200af658001fff34ae401ffab66f201feb87ad102000b68ff0201696c4c0200c1b1270200484e1001ffe2b1e301ff81aad201fe9d95f002005c48db020053f7cb01fefa75ed02016a7e5301ffac2f2a020096e43102008069b201ff90877502005cbef701ffa355b801ffa319610200f66cd801ff87a30e01ffc3b955020019cbc70200e48e4c0200080b1901fff443fb0200613f8201ff77d4900200809802020053b03701ffe6767502003de54f01ffdaa9a4020092edab01fffbed6a020083bbae0200b6c50f02008eb4e9020174825b020af237f0
def segLit (k : ℕ) : ℕ := (sPack >>> (k * 40)) &&& 0xffffffffff

/- Part 8: the 96 segment values and the 763 logarithm checks, one kernel evaluation per segment and per
chunk of 109 blocks, all inside one theorem -/

end OMA.FiroozB2b

/- ==========================================================================================
   The kernel evaluations of B1 and B2b, in one theorem
   ========================================================================================== -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.sieve_certificates :
    (OMA.B1.Good 50000000 5761455) ∧
    ((∀ k < 96, OMA.FiroozB2b.segVal OMA.FiroozB2b.getJ k = OMA.FiroozB2b.segLit k) ∧
      (∀ c < 7, OMA.FiroozB2b.logChk (c * 109) 109 = true)) := by
  refine ⟨?_, ?_⟩
  · open OMA.B1 in
    have h := good_start
    have h : Good 1024 309 := low_step h (show lowCheck 1 1023 22 1 309 = true by decide +kernel) rfl
    have h : Good 2048 564 := low_step h (show lowCheck 1024 1024 31 309 564 = true by decide +kernel) rfl
    have h : Good 3072 801 := low_step h (show lowCheck 2048 1024 38 564 801 = true by decide +kernel) rfl
    have h : Good 4096 1028 := low_step h (show lowCheck 3072 1024 44 801 1028 = true by decide +kernel) rfl
    have h : Good 5120 1254 := low_step h (show lowCheck 4096 1024 50 1028 1254 = true by decide +kernel) rfl
    have h : Good 6144 1469 := low_step h (show lowCheck 5120 1024 54 1254 1469 = true by decide +kernel) rfl
    have h : Good 7168 1681 := low_step h (show lowCheck 6144 1024 59 1469 1681 = true by decide +kernel) rfl
    have h : Good 8192 1900 := low_step h (show lowCheck 7168 1024 63 1681 1900 = true by decide +kernel) rfl
    have h : Good 16384 3512 := seg_step h (show segCheck 8192 1 256 90 1900 3512 = true by decide +kernel) rfl
    have h : Good 32768 6542 := seg_step h (show segCheck 16384 2 256 127 3512 6542 = true by decide +kernel) rfl
    have h : Good 65536 12251 := seg_step h (show segCheck 32768 4 256 180 6542 12251 = true by decide +kernel) rfl
    have h : Good 131072 23000 := seg_step h (show segCheck 65536 8 256 255 12251 23000 = true by decide +kernel) rfl
    have h : Good 262144 43390 := seg_step h (show segCheck 131072 16 256 361 23000 43390 = true by decide +kernel) rfl
    have h : Good 524288 82025 := seg_step h (show segCheck 262144 32 256 511 43390 82025 = true by decide +kernel) rfl
    have h : Good 786432 119268 := seg_step h (show segCheck 524288 64 128 626 82025 119268 = true by decide +kernel) rfl
    have h : Good 1048576 155611 := seg_step h (show segCheck 786432 128 64 723 119268 155611 = true by decide +kernel) rfl
    have h : Good 1310720 191308 := seg_step h (show segCheck 1048576 128 64 809 155611 191308 = true by decide +kernel) rfl
    have h : Good 1572864 226549 := seg_step h (show segCheck 1310720 128 64 886 191308 226549 = true by decide +kernel) rfl
    have h : Good 1835008 261378 := seg_step h (show segCheck 1572864 256 32 957 226549 261378 = true by decide +kernel) rfl
    have h : Good 2097152 295947 := seg_step h (show segCheck 1835008 256 32 1023 261378 295947 = true by decide +kernel) rfl
    have h : Good 2359296 330177 := seg_step h (show segCheck 2097152 256 32 1085 295947 330177 = true by decide +kernel) rfl
    have h : Good 2621440 364195 := seg_step h (show segCheck 2359296 256 32 1144 330177 364195 = true by decide +kernel) rfl
    have h : Good 2883584 397906 := seg_step h (show segCheck 2621440 256 32 1200 364195 397906 = true by decide +kernel) rfl
    have h : Good 3145728 431502 := seg_step h (show segCheck 2883584 256 32 1253 397906 431502 = true by decide +kernel) rfl
    have h : Good 3407872 464881 := seg_step h (show segCheck 3145728 256 32 1304 431502 464881 = true by decide +kernel) rfl
    have h : Good 3670016 498177 := seg_step h (show segCheck 3407872 512 16 1354 464881 498177 = true by decide +kernel) rfl
    have h : Good 3932160 531252 := seg_step h (show segCheck 3670016 512 16 1401 498177 531252 = true by decide +kernel) rfl
    have h : Good 4194304 564163 := seg_step h (show segCheck 3932160 512 16 1447 531252 564163 = true by decide +kernel) rfl
    have h : Good 4456448 597016 := seg_step h (show segCheck 4194304 512 16 1492 564163 597016 = true by decide +kernel) rfl
    have h : Good 4718592 629686 := seg_step h (show segCheck 4456448 512 16 1535 597016 629686 = true by decide +kernel) rfl
    have h : Good 4980736 662226 := seg_step h (show segCheck 4718592 512 16 1577 629686 662226 = true by decide +kernel) rfl
    have h : Good 5242880 694716 := seg_step h (show segCheck 4980736 512 16 1618 662226 694716 = true by decide +kernel) rfl
    have h : Good 5505024 727128 := seg_step h (show segCheck 5242880 512 16 1658 694716 727128 = true by decide +kernel) rfl
    have h : Good 5767168 759401 := seg_step h (show segCheck 5505024 512 16 1697 727128 759401 = true by decide +kernel) rfl
    have h : Good 6029312 791652 := seg_step h (show segCheck 5767168 512 16 1735 759401 791652 = true by decide +kernel) rfl
    have h : Good 6291456 823749 := seg_step h (show segCheck 6029312 512 16 1773 791652 823749 = true by decide +kernel) rfl
    have h : Good 6553600 855732 := seg_step h (show segCheck 6291456 512 16 1809 823749 855732 = true by decide +kernel) rfl
    have h : Good 6815744 887642 := seg_step h (show segCheck 6553600 512 16 1845 855732 887642 = true by decide +kernel) rfl
    have h : Good 7077888 919552 := seg_step h (show segCheck 6815744 512 16 1880 887642 919552 = true by decide +kernel) rfl
    have h : Good 7340032 951351 := seg_step h (show segCheck 7077888 512 16 1915 919552 951351 = true by decide +kernel) rfl
    have h : Good 7602176 983029 := seg_step h (show segCheck 7340032 1024 8 1949 951351 983029 = true by decide +kernel) rfl
    have h : Good 7864320 1014733 := seg_step h (show segCheck 7602176 1024 8 1982 983029 1014733 = true by decide +kernel) rfl
    have h : Good 8126464 1046324 := seg_step h (show segCheck 7864320 1024 8 2015 1014733 1046324 = true by decide +kernel) rfl
    have h : Good 8388608 1077871 := seg_step h (show segCheck 8126464 1024 8 2047 1046324 1077871 = true by decide +kernel) rfl
    have h : Good 8650752 1109376 := seg_step h (show segCheck 8388608 1024 8 2079 1077871 1109376 = true by decide +kernel) rfl
    have h : Good 8912896 1140879 := seg_step h (show segCheck 8650752 1024 8 2110 1109376 1140879 = true by decide +kernel) rfl
    have h : Good 9175040 1172267 := seg_step h (show segCheck 8912896 1024 8 2141 1140879 1172267 = true by decide +kernel) rfl
    have h : Good 9437184 1203569 := seg_step h (show segCheck 9175040 1024 8 2171 1172267 1203569 = true by decide +kernel) rfl
    have h : Good 9699328 1234798 := seg_step h (show segCheck 9437184 1024 8 2201 1203569 1234798 = true by decide +kernel) rfl
    have h : Good 9961472 1266011 := seg_step h (show segCheck 9699328 1024 8 2231 1234798 1266011 = true by decide +kernel) rfl
    have h : Good 10223616 1297106 := seg_step h (show segCheck 9961472 1024 8 2260 1266011 1297106 = true by decide +kernel) rfl
    have h : Good 10485760 1328230 := seg_step h (show segCheck 10223616 1024 8 2289 1297106 1328230 = true by decide +kernel) rfl
    have h : Good 10747904 1359382 := seg_step h (show segCheck 10485760 1024 8 2317 1328230 1359382 = true by decide +kernel) rfl
    have h : Good 11010048 1390439 := seg_step h (show segCheck 10747904 1024 8 2345 1359382 1390439 = true by decide +kernel) rfl
    have h : Good 11272192 1421284 := seg_step h (show segCheck 11010048 1024 8 2373 1390439 1421284 = true by decide +kernel) rfl
    have h : Good 11534336 1452313 := seg_step h (show segCheck 11272192 1024 8 2400 1421284 1452313 = true by decide +kernel) rfl
    have h : Good 11796480 1483173 := seg_step h (show segCheck 11534336 1024 8 2428 1452313 1483173 = true by decide +kernel) rfl
    have h : Good 12058624 1514022 := seg_step h (show segCheck 11796480 1024 8 2454 1483173 1514022 = true by decide +kernel) rfl
    have h : Good 12320768 1544878 := seg_step h (show segCheck 12058624 1024 8 2481 1514022 1544878 = true by decide +kernel) rfl
    have h : Good 12582912 1575661 := seg_step h (show segCheck 12320768 1024 8 2507 1544878 1575661 = true by decide +kernel) rfl
    have h : Good 12845056 1606310 := seg_step h (show segCheck 12582912 1024 8 2533 1575661 1606310 = true by decide +kernel) rfl
    have h : Good 13107200 1637054 := seg_step h (show segCheck 12845056 1024 8 2559 1606310 1637054 = true by decide +kernel) rfl
    have h : Good 13369344 1667776 := seg_step h (show segCheck 13107200 1024 8 2584 1637054 1667776 = true by decide +kernel) rfl
    have h : Good 13631488 1698416 := seg_step h (show segCheck 13369344 1024 8 2610 1667776 1698416 = true by decide +kernel) rfl
    have h : Good 13893632 1729040 := seg_step h (show segCheck 13631488 1024 8 2635 1698416 1729040 = true by decide +kernel) rfl
    have h : Good 14155776 1759651 := seg_step h (show segCheck 13893632 1024 8 2659 1729040 1759651 = true by decide +kernel) rfl
    have h : Good 14417920 1790108 := seg_step h (show segCheck 14155776 1024 8 2684 1759651 1790108 = true by decide +kernel) rfl
    have h : Good 14680064 1820645 := seg_step h (show segCheck 14417920 1024 8 2708 1790108 1820645 = true by decide +kernel) rfl
    have h : Good 14942208 1851080 := seg_step h (show segCheck 14680064 1024 8 2732 1820645 1851080 = true by decide +kernel) rfl
    have h : Good 15204352 1881720 := seg_step h (show segCheck 14942208 1024 8 2756 1851080 1881720 = true by decide +kernel) rfl
    have h : Good 15466496 1912154 := seg_step h (show segCheck 15204352 1024 8 2780 1881720 1912154 = true by decide +kernel) rfl
    have h : Good 15728640 1942384 := seg_step h (show segCheck 15466496 2048 4 2803 1912154 1942384 = true by decide +kernel) rfl
    have h : Good 15990784 1972741 := seg_step h (show segCheck 15728640 2048 4 2827 1942384 1972741 = true by decide +kernel) rfl
    have h : Good 16252928 2003091 := seg_step h (show segCheck 15990784 2048 4 2850 1972741 2003091 = true by decide +kernel) rfl
    have h : Good 16515072 2033399 := seg_step h (show segCheck 16252928 2048 4 2873 2003091 2033399 = true by decide +kernel) rfl
    have h : Good 16777216 2063689 := seg_step h (show segCheck 16515072 2048 4 2895 2033399 2063689 = true by decide +kernel) rfl
    have h : Good 17039360 2093862 := seg_step h (show segCheck 16777216 2048 4 2918 2063689 2093862 = true by decide +kernel) rfl
    have h : Good 17301504 2123972 := seg_step h (show segCheck 17039360 2048 4 2940 2093862 2123972 = true by decide +kernel) rfl
    have h : Good 17563648 2154052 := seg_step h (show segCheck 17301504 2048 4 2962 2123972 2154052 = true by decide +kernel) rfl
    have h : Good 17825792 2184255 := seg_step h (show segCheck 17563648 2048 4 2984 2154052 2184255 = true by decide +kernel) rfl
    have h : Good 18087936 2214355 := seg_step h (show segCheck 17825792 2048 4 3006 2184255 2214355 = true by decide +kernel) rfl
    have h : Good 18350080 2244481 := seg_step h (show segCheck 18087936 2048 4 3028 2214355 2244481 = true by decide +kernel) rfl
    have h : Good 18612224 2274583 := seg_step h (show segCheck 18350080 2048 4 3050 2244481 2274583 = true by decide +kernel) rfl
    have h : Good 18874368 2304655 := seg_step h (show segCheck 18612224 2048 4 3071 2274583 2304655 = true by decide +kernel) rfl
    have h : Good 19136512 2334718 := seg_step h (show segCheck 18874368 2048 4 3092 2304655 2334718 = true by decide +kernel) rfl
    have h : Good 19398656 2364789 := seg_step h (show segCheck 19136512 2048 4 3113 2334718 2364789 = true by decide +kernel) rfl
    have h : Good 19660800 2394890 := seg_step h (show segCheck 19398656 2048 4 3134 2364789 2394890 = true by decide +kernel) rfl
    have h : Good 19922944 2424907 := seg_step h (show segCheck 19660800 2048 4 3155 2394890 2424907 = true by decide +kernel) rfl
    have h : Good 20185088 2454858 := seg_step h (show segCheck 19922944 2048 4 3176 2424907 2454858 = true by decide +kernel) rfl
    have h : Good 20447232 2484775 := seg_step h (show segCheck 20185088 2048 4 3196 2454858 2484775 = true by decide +kernel) rfl
    have h : Good 20709376 2514594 := seg_step h (show segCheck 20447232 2048 4 3217 2484775 2514594 = true by decide +kernel) rfl
    have h : Good 20971520 2544401 := seg_step h (show segCheck 20709376 2048 4 3237 2514594 2544401 = true by decide +kernel) rfl
    have h : Good 21233664 2574297 := seg_step h (show segCheck 20971520 2048 4 3257 2544401 2574297 = true by decide +kernel) rfl
    have h : Good 21495808 2604053 := seg_step h (show segCheck 21233664 2048 4 3277 2574297 2604053 = true by decide +kernel) rfl
    have h : Good 21757952 2633905 := seg_step h (show segCheck 21495808 2048 4 3297 2604053 2633905 = true by decide +kernel) rfl
    have h : Good 22020096 2663655 := seg_step h (show segCheck 21757952 2048 4 3317 2633905 2663655 = true by decide +kernel) rfl
    have h : Good 22282240 2693393 := seg_step h (show segCheck 22020096 2048 4 3337 2663655 2693393 = true by decide +kernel) rfl
    have h : Good 22544384 2723262 := seg_step h (show segCheck 22282240 2048 4 3356 2693393 2723262 = true by decide +kernel) rfl
    have h : Good 22806528 2753124 := seg_step h (show segCheck 22544384 2048 4 3376 2723262 2753124 = true by decide +kernel) rfl
    have h : Good 23068672 2782805 := seg_step h (show segCheck 22806528 2048 4 3395 2753124 2782805 = true by decide +kernel) rfl
    have h : Good 23330816 2812509 := seg_step h (show segCheck 23068672 2048 4 3414 2782805 2812509 = true by decide +kernel) rfl
    have h : Good 23592960 2842191 := seg_step h (show segCheck 23330816 2048 4 3434 2812509 2842191 = true by decide +kernel) rfl
    have h : Good 23855104 2871770 := seg_step h (show segCheck 23592960 2048 4 3453 2842191 2871770 = true by decide +kernel) rfl
    have h : Good 24117248 2901307 := seg_step h (show segCheck 23855104 2048 4 3472 2871770 2901307 = true by decide +kernel) rfl
    have h : Good 24379392 2930883 := seg_step h (show segCheck 24117248 2048 4 3490 2901307 2930883 = true by decide +kernel) rfl
    have h : Good 24641536 2960538 := seg_step h (show segCheck 24379392 2048 4 3509 2930883 2960538 = true by decide +kernel) rfl
    have h : Good 24903680 2990235 := seg_step h (show segCheck 24641536 2048 4 3528 2960538 2990235 = true by decide +kernel) rfl
    have h : Good 25165824 3019815 := seg_step h (show segCheck 24903680 2048 4 3546 2990235 3019815 = true by decide +kernel) rfl
    have h : Good 25427968 3049425 := seg_step h (show segCheck 25165824 2048 4 3565 3019815 3049425 = true by decide +kernel) rfl
    have h : Good 25690112 3078902 := seg_step h (show segCheck 25427968 2048 4 3583 3049425 3078902 = true by decide +kernel) rfl
    have h : Good 25952256 3108470 := seg_step h (show segCheck 25690112 2048 4 3601 3078902 3108470 = true by decide +kernel) rfl
    have h : Good 26214400 3137912 := seg_step h (show segCheck 25952256 2048 4 3619 3108470 3137912 = true by decide +kernel) rfl
    have h : Good 26476544 3167411 := seg_step h (show segCheck 26214400 2048 4 3637 3137912 3167411 = true by decide +kernel) rfl
    have h : Good 26738688 3196877 := seg_step h (show segCheck 26476544 2048 4 3655 3167411 3196877 = true by decide +kernel) rfl
    have h : Good 27000832 3226289 := seg_step h (show segCheck 26738688 2048 4 3673 3196877 3226289 = true by decide +kernel) rfl
    have h : Good 27262976 3255602 := seg_step h (show segCheck 27000832 2048 4 3691 3226289 3255602 = true by decide +kernel) rfl
    have h : Good 27525120 3285031 := seg_step h (show segCheck 27262976 2048 4 3709 3255602 3285031 = true by decide +kernel) rfl
    have h : Good 27787264 3314407 := seg_step h (show segCheck 27525120 2048 4 3726 3285031 3314407 = true by decide +kernel) rfl
    have h : Good 28049408 3343885 := seg_step h (show segCheck 27787264 2048 4 3744 3314407 3343885 = true by decide +kernel) rfl
    have h : Good 28311552 3373243 := seg_step h (show segCheck 28049408 2048 4 3761 3343885 3373243 = true by decide +kernel) rfl
    have h : Good 28573696 3402704 := seg_step h (show segCheck 28311552 2048 4 3779 3373243 3402704 = true by decide +kernel) rfl
    have h : Good 28835840 3432079 := seg_step h (show segCheck 28573696 2048 4 3796 3402704 3432079 = true by decide +kernel) rfl
    have h : Good 29097984 3461303 := seg_step h (show segCheck 28835840 2048 4 3813 3432079 3461303 = true by decide +kernel) rfl
    have h : Good 29360128 3490654 := seg_step h (show segCheck 29097984 2048 4 3830 3461303 3490654 = true by decide +kernel) rfl
    have h : Good 29622272 3519916 := seg_step h (show segCheck 29360128 2048 4 3848 3490654 3519916 = true by decide +kernel) rfl
    have h : Good 29884416 3549187 := seg_step h (show segCheck 29622272 2048 4 3865 3519916 3549187 = true by decide +kernel) rfl
    have h : Good 30146560 3578436 := seg_step h (show segCheck 29884416 2048 4 3881 3549187 3578436 = true by decide +kernel) rfl
    have h : Good 30408704 3607791 := seg_step h (show segCheck 30146560 2048 4 3898 3578436 3607791 = true by decide +kernel) rfl
    have h : Good 30670848 3636940 := seg_step h (show segCheck 30408704 2048 4 3915 3607791 3636940 = true by decide +kernel) rfl
    have h : Good 30932992 3666133 := seg_step h (show segCheck 30670848 2048 4 3932 3636940 3666133 = true by decide +kernel) rfl
    have h : Good 31195136 3695396 := seg_step h (show segCheck 30932992 2048 4 3948 3666133 3695396 = true by decide +kernel) rfl
    have h : Good 31457280 3724578 := seg_step h (show segCheck 31195136 2048 4 3965 3695396 3724578 = true by decide +kernel) rfl
    have h : Good 31719424 3753756 := seg_step h (show segCheck 31457280 2048 4 3981 3724578 3753756 = true by decide +kernel) rfl
    have h : Good 31981568 3783040 := seg_step h (show segCheck 31719424 2048 4 3998 3753756 3783040 = true by decide +kernel) rfl
    have h : Good 32243712 3812178 := seg_step h (show segCheck 31981568 2048 4 4014 3783040 3812178 = true by decide +kernel) rfl
    have h : Good 32505856 3841195 := seg_step h (show segCheck 32243712 2048 4 4030 3812178 3841195 = true by decide +kernel) rfl
    have h : Good 32768000 3870366 := seg_step h (show segCheck 32505856 2048 4 4047 3841195 3870366 = true by decide +kernel) rfl
    have h : Good 33030144 3899509 := seg_step h (show segCheck 32768000 2048 4 4063 3870366 3899509 = true by decide +kernel) rfl
    have h : Good 33292288 3928698 := seg_step h (show segCheck 33030144 2048 4 4079 3899509 3928698 = true by decide +kernel) rfl
    have h : Good 33554432 3957809 := seg_step h (show segCheck 33292288 2048 4 4095 3928698 3957809 = true by decide +kernel) rfl
    have h : Good 33816576 3986942 := seg_step h (show segCheck 33554432 2048 4 4111 3957809 3986942 = true by decide +kernel) rfl
    have h : Good 34078720 4016043 := seg_step h (show segCheck 33816576 2048 4 4127 3986942 4016043 = true by decide +kernel) rfl
    have h : Good 34340864 4045061 := seg_step h (show segCheck 34078720 4096 2 4143 4016043 4045061 = true by decide +kernel) rfl
    have h : Good 34603008 4074043 := seg_step h (show segCheck 34340864 4096 2 4159 4045061 4074043 = true by decide +kernel) rfl
    have h : Good 34865152 4103202 := seg_step h (show segCheck 34603008 4096 2 4174 4074043 4103202 = true by decide +kernel) rfl
    have h : Good 35127296 4132158 := seg_step h (show segCheck 34865152 4096 2 4190 4103202 4132158 = true by decide +kernel) rfl
    have h : Good 35389440 4161148 := seg_step h (show segCheck 35127296 4096 2 4206 4132158 4161148 = true by decide +kernel) rfl
    have h : Good 35651584 4190151 := seg_step h (show segCheck 35389440 4096 2 4221 4161148 4190151 = true by decide +kernel) rfl
    have h : Good 35913728 4219149 := seg_step h (show segCheck 35651584 4096 2 4237 4190151 4219149 = true by decide +kernel) rfl
    have h : Good 36175872 4248269 := seg_step h (show segCheck 35913728 4096 2 4252 4219149 4248269 = true by decide +kernel) rfl
    have h : Good 36438016 4277186 := seg_step h (show segCheck 36175872 4096 2 4267 4248269 4277186 = true by decide +kernel) rfl
    have h : Good 36700160 4306139 := seg_step h (show segCheck 36438016 4096 2 4283 4277186 4306139 = true by decide +kernel) rfl
    have h : Good 36962304 4335111 := seg_step h (show segCheck 36700160 4096 2 4298 4306139 4335111 = true by decide +kernel) rfl
    have h : Good 37224448 4363944 := seg_step h (show segCheck 36962304 4096 2 4313 4335111 4363944 = true by decide +kernel) rfl
    have h : Good 37486592 4392840 := seg_step h (show segCheck 37224448 4096 2 4328 4363944 4392840 = true by decide +kernel) rfl
    have h : Good 37748736 4421818 := seg_step h (show segCheck 37486592 4096 2 4343 4392840 4421818 = true by decide +kernel) rfl
    have h : Good 38010880 4450822 := seg_step h (show segCheck 37748736 4096 2 4359 4421818 4450822 = true by decide +kernel) rfl
    have h : Good 38273024 4479580 := seg_step h (show segCheck 38010880 4096 2 4374 4450822 4479580 = true by decide +kernel) rfl
    have h : Good 38535168 4508405 := seg_step h (show segCheck 38273024 4096 2 4388 4479580 4508405 = true by decide +kernel) rfl
    have h : Good 38797312 4537276 := seg_step h (show segCheck 38535168 4096 2 4403 4508405 4537276 = true by decide +kernel) rfl
    have h : Good 39059456 4566107 := seg_step h (show segCheck 38797312 4096 2 4418 4537276 4566107 = true by decide +kernel) rfl
    have h : Good 39321600 4594833 := seg_step h (show segCheck 39059456 4096 2 4433 4566107 4594833 = true by decide +kernel) rfl
    have h : Good 39583744 4623685 := seg_step h (show segCheck 39321600 4096 2 4448 4594833 4623685 = true by decide +kernel) rfl
    have h : Good 39845888 4652488 := seg_step h (show segCheck 39583744 4096 2 4463 4623685 4652488 = true by decide +kernel) rfl
    have h : Good 40108032 4681194 := seg_step h (show segCheck 39845888 4096 2 4477 4652488 4681194 = true by decide +kernel) rfl
    have h : Good 40370176 4710061 := seg_step h (show segCheck 40108032 4096 2 4492 4681194 4710061 = true by decide +kernel) rfl
    have h : Good 40632320 4739078 := seg_step h (show segCheck 40370176 4096 2 4506 4710061 4739078 = true by decide +kernel) rfl
    have h : Good 40894464 4767804 := seg_step h (show segCheck 40632320 4096 2 4521 4739078 4767804 = true by decide +kernel) rfl
    have h : Good 41156608 4796525 := seg_step h (show segCheck 40894464 4096 2 4535 4767804 4796525 = true by decide +kernel) rfl
    have h : Good 41418752 4825378 := seg_step h (show segCheck 41156608 4096 2 4550 4796525 4825378 = true by decide +kernel) rfl
    have h : Good 41680896 4854030 := seg_step h (show segCheck 41418752 4096 2 4564 4825378 4854030 = true by decide +kernel) rfl
    have h : Good 41943040 4882806 := seg_step h (show segCheck 41680896 4096 2 4578 4854030 4882806 = true by decide +kernel) rfl
    have h : Good 42205184 4911469 := seg_step h (show segCheck 41943040 4096 2 4593 4882806 4911469 = true by decide +kernel) rfl
    have h : Good 42467328 4940115 := seg_step h (show segCheck 42205184 4096 2 4607 4911469 4940115 = true by decide +kernel) rfl
    have h : Good 42729472 4968863 := seg_step h (show segCheck 42467328 4096 2 4621 4940115 4968863 = true by decide +kernel) rfl
    have h : Good 42991616 4997564 := seg_step h (show segCheck 42729472 4096 2 4635 4968863 4997564 = true by decide +kernel) rfl
    have h : Good 43253760 5026243 := seg_step h (show segCheck 42991616 4096 2 4649 4997564 5026243 = true by decide +kernel) rfl
    have h : Good 43515904 5054960 := seg_step h (show segCheck 43253760 4096 2 4664 5026243 5054960 = true by decide +kernel) rfl
    have h : Good 43778048 5083569 := seg_step h (show segCheck 43515904 4096 2 4678 5054960 5083569 = true by decide +kernel) rfl
    have h : Good 44040192 5112278 := seg_step h (show segCheck 43778048 4096 2 4692 5083569 5112278 = true by decide +kernel) rfl
    have h : Good 44302336 5140858 := seg_step h (show segCheck 44040192 4096 2 4706 5112278 5140858 = true by decide +kernel) rfl
    have h : Good 44564480 5169585 := seg_step h (show segCheck 44302336 4096 2 4719 5140858 5169585 = true by decide +kernel) rfl
    have h : Good 44826624 5198132 := seg_step h (show segCheck 44564480 4096 2 4733 5169585 5198132 = true by decide +kernel) rfl
    have h : Good 45088768 5226736 := seg_step h (show segCheck 44826624 4096 2 4747 5198132 5226736 = true by decide +kernel) rfl
    have h : Good 45350912 5255371 := seg_step h (show segCheck 45088768 4096 2 4761 5226736 5255371 = true by decide +kernel) rfl
    have h : Good 45613056 5284036 := seg_step h (show segCheck 45350912 4096 2 4775 5255371 5284036 = true by decide +kernel) rfl
    have h : Good 45875200 5312681 := seg_step h (show segCheck 45613056 4096 2 4788 5284036 5312681 = true by decide +kernel) rfl
    have h : Good 46137344 5341196 := seg_step h (show segCheck 45875200 4096 2 4802 5312681 5341196 = true by decide +kernel) rfl
    have h : Good 46399488 5369782 := seg_step h (show segCheck 46137344 4096 2 4816 5341196 5369782 = true by decide +kernel) rfl
    have h : Good 46661632 5398244 := seg_step h (show segCheck 46399488 4096 2 4829 5369782 5398244 = true by decide +kernel) rfl
    have h : Good 46923776 5426787 := seg_step h (show segCheck 46661632 4096 2 4843 5398244 5426787 = true by decide +kernel) rfl
    have h : Good 47185920 5455379 := seg_step h (show segCheck 46923776 4096 2 4856 5426787 5455379 = true by decide +kernel) rfl
    have h : Good 47448064 5484036 := seg_step h (show segCheck 47185920 4096 2 4870 5455379 5484036 = true by decide +kernel) rfl
    have h : Good 47710208 5512603 := seg_step h (show segCheck 47448064 4096 2 4883 5484036 5512603 = true by decide +kernel) rfl
    have h : Good 47972352 5541153 := seg_step h (show segCheck 47710208 4096 2 4897 5512603 5541153 = true by decide +kernel) rfl
    have h : Good 48234496 5569628 := seg_step h (show segCheck 47972352 4096 2 4910 5541153 5569628 = true by decide +kernel) rfl
    have h : Good 48496640 5598181 := seg_step h (show segCheck 48234496 4096 2 4923 5569628 5598181 = true by decide +kernel) rfl
    have h : Good 48758784 5626705 := seg_step h (show segCheck 48496640 4096 2 4937 5598181 5626705 = true by decide +kernel) rfl
    have h : Good 49020928 5655220 := seg_step h (show segCheck 48758784 4096 2 4950 5626705 5655220 = true by decide +kernel) rfl
    have h : Good 49283072 5683752 := seg_step h (show segCheck 49020928 4096 2 4963 5655220 5683752 = true by decide +kernel) rfl
    have h : Good 49545216 5712125 := seg_step h (show segCheck 49283072 4096 2 4976 5683752 5712125 = true by decide +kernel) rfl
    have h : Good 49807360 5740550 := seg_step h (show segCheck 49545216 4096 2 4989 5712125 5740550 = true by decide +kernel) rfl
    have h : Good 50000000 5761455 := seg_step h (show segCheck 49807360 3010 2 4999 5740550 5761455 = true by decide +kernel) rfl
    exact h
  · open OMA.FiroozB2b in
    have a0 : ∀ k < 0, segVal getJ k = segLit k := fun k hk => absurd hk (Nat.not_lt_zero k)
    have a1 : ∀ k < 1, segVal getJ k = segLit k := forall_lt_step a0 (by decide +kernel)
    have a2 : ∀ k < 2, segVal getJ k = segLit k := forall_lt_step a1 (by decide +kernel)
    have a3 : ∀ k < 3, segVal getJ k = segLit k := forall_lt_step a2 (by decide +kernel)
    have a4 : ∀ k < 4, segVal getJ k = segLit k := forall_lt_step a3 (by decide +kernel)
    have a5 : ∀ k < 5, segVal getJ k = segLit k := forall_lt_step a4 (by decide +kernel)
    have a6 : ∀ k < 6, segVal getJ k = segLit k := forall_lt_step a5 (by decide +kernel)
    have a7 : ∀ k < 7, segVal getJ k = segLit k := forall_lt_step a6 (by decide +kernel)
    have a8 : ∀ k < 8, segVal getJ k = segLit k := forall_lt_step a7 (by decide +kernel)
    have a9 : ∀ k < 9, segVal getJ k = segLit k := forall_lt_step a8 (by decide +kernel)
    have a10 : ∀ k < 10, segVal getJ k = segLit k := forall_lt_step a9 (by decide +kernel)
    have a11 : ∀ k < 11, segVal getJ k = segLit k := forall_lt_step a10 (by decide +kernel)
    have a12 : ∀ k < 12, segVal getJ k = segLit k := forall_lt_step a11 (by decide +kernel)
    have a13 : ∀ k < 13, segVal getJ k = segLit k := forall_lt_step a12 (by decide +kernel)
    have a14 : ∀ k < 14, segVal getJ k = segLit k := forall_lt_step a13 (by decide +kernel)
    have a15 : ∀ k < 15, segVal getJ k = segLit k := forall_lt_step a14 (by decide +kernel)
    have a16 : ∀ k < 16, segVal getJ k = segLit k := forall_lt_step a15 (by decide +kernel)
    have a17 : ∀ k < 17, segVal getJ k = segLit k := forall_lt_step a16 (by decide +kernel)
    have a18 : ∀ k < 18, segVal getJ k = segLit k := forall_lt_step a17 (by decide +kernel)
    have a19 : ∀ k < 19, segVal getJ k = segLit k := forall_lt_step a18 (by decide +kernel)
    have a20 : ∀ k < 20, segVal getJ k = segLit k := forall_lt_step a19 (by decide +kernel)
    have a21 : ∀ k < 21, segVal getJ k = segLit k := forall_lt_step a20 (by decide +kernel)
    have a22 : ∀ k < 22, segVal getJ k = segLit k := forall_lt_step a21 (by decide +kernel)
    have a23 : ∀ k < 23, segVal getJ k = segLit k := forall_lt_step a22 (by decide +kernel)
    have a24 : ∀ k < 24, segVal getJ k = segLit k := forall_lt_step a23 (by decide +kernel)
    have a25 : ∀ k < 25, segVal getJ k = segLit k := forall_lt_step a24 (by decide +kernel)
    have a26 : ∀ k < 26, segVal getJ k = segLit k := forall_lt_step a25 (by decide +kernel)
    have a27 : ∀ k < 27, segVal getJ k = segLit k := forall_lt_step a26 (by decide +kernel)
    have a28 : ∀ k < 28, segVal getJ k = segLit k := forall_lt_step a27 (by decide +kernel)
    have a29 : ∀ k < 29, segVal getJ k = segLit k := forall_lt_step a28 (by decide +kernel)
    have a30 : ∀ k < 30, segVal getJ k = segLit k := forall_lt_step a29 (by decide +kernel)
    have a31 : ∀ k < 31, segVal getJ k = segLit k := forall_lt_step a30 (by decide +kernel)
    have a32 : ∀ k < 32, segVal getJ k = segLit k := forall_lt_step a31 (by decide +kernel)
    have a33 : ∀ k < 33, segVal getJ k = segLit k := forall_lt_step a32 (by decide +kernel)
    have a34 : ∀ k < 34, segVal getJ k = segLit k := forall_lt_step a33 (by decide +kernel)
    have a35 : ∀ k < 35, segVal getJ k = segLit k := forall_lt_step a34 (by decide +kernel)
    have a36 : ∀ k < 36, segVal getJ k = segLit k := forall_lt_step a35 (by decide +kernel)
    have a37 : ∀ k < 37, segVal getJ k = segLit k := forall_lt_step a36 (by decide +kernel)
    have a38 : ∀ k < 38, segVal getJ k = segLit k := forall_lt_step a37 (by decide +kernel)
    have a39 : ∀ k < 39, segVal getJ k = segLit k := forall_lt_step a38 (by decide +kernel)
    have a40 : ∀ k < 40, segVal getJ k = segLit k := forall_lt_step a39 (by decide +kernel)
    have a41 : ∀ k < 41, segVal getJ k = segLit k := forall_lt_step a40 (by decide +kernel)
    have a42 : ∀ k < 42, segVal getJ k = segLit k := forall_lt_step a41 (by decide +kernel)
    have a43 : ∀ k < 43, segVal getJ k = segLit k := forall_lt_step a42 (by decide +kernel)
    have a44 : ∀ k < 44, segVal getJ k = segLit k := forall_lt_step a43 (by decide +kernel)
    have a45 : ∀ k < 45, segVal getJ k = segLit k := forall_lt_step a44 (by decide +kernel)
    have a46 : ∀ k < 46, segVal getJ k = segLit k := forall_lt_step a45 (by decide +kernel)
    have a47 : ∀ k < 47, segVal getJ k = segLit k := forall_lt_step a46 (by decide +kernel)
    have a48 : ∀ k < 48, segVal getJ k = segLit k := forall_lt_step a47 (by decide +kernel)
    have a49 : ∀ k < 49, segVal getJ k = segLit k := forall_lt_step a48 (by decide +kernel)
    have a50 : ∀ k < 50, segVal getJ k = segLit k := forall_lt_step a49 (by decide +kernel)
    have a51 : ∀ k < 51, segVal getJ k = segLit k := forall_lt_step a50 (by decide +kernel)
    have a52 : ∀ k < 52, segVal getJ k = segLit k := forall_lt_step a51 (by decide +kernel)
    have a53 : ∀ k < 53, segVal getJ k = segLit k := forall_lt_step a52 (by decide +kernel)
    have a54 : ∀ k < 54, segVal getJ k = segLit k := forall_lt_step a53 (by decide +kernel)
    have a55 : ∀ k < 55, segVal getJ k = segLit k := forall_lt_step a54 (by decide +kernel)
    have a56 : ∀ k < 56, segVal getJ k = segLit k := forall_lt_step a55 (by decide +kernel)
    have a57 : ∀ k < 57, segVal getJ k = segLit k := forall_lt_step a56 (by decide +kernel)
    have a58 : ∀ k < 58, segVal getJ k = segLit k := forall_lt_step a57 (by decide +kernel)
    have a59 : ∀ k < 59, segVal getJ k = segLit k := forall_lt_step a58 (by decide +kernel)
    have a60 : ∀ k < 60, segVal getJ k = segLit k := forall_lt_step a59 (by decide +kernel)
    have a61 : ∀ k < 61, segVal getJ k = segLit k := forall_lt_step a60 (by decide +kernel)
    have a62 : ∀ k < 62, segVal getJ k = segLit k := forall_lt_step a61 (by decide +kernel)
    have a63 : ∀ k < 63, segVal getJ k = segLit k := forall_lt_step a62 (by decide +kernel)
    have a64 : ∀ k < 64, segVal getJ k = segLit k := forall_lt_step a63 (by decide +kernel)
    have a65 : ∀ k < 65, segVal getJ k = segLit k := forall_lt_step a64 (by decide +kernel)
    have a66 : ∀ k < 66, segVal getJ k = segLit k := forall_lt_step a65 (by decide +kernel)
    have a67 : ∀ k < 67, segVal getJ k = segLit k := forall_lt_step a66 (by decide +kernel)
    have a68 : ∀ k < 68, segVal getJ k = segLit k := forall_lt_step a67 (by decide +kernel)
    have a69 : ∀ k < 69, segVal getJ k = segLit k := forall_lt_step a68 (by decide +kernel)
    have a70 : ∀ k < 70, segVal getJ k = segLit k := forall_lt_step a69 (by decide +kernel)
    have a71 : ∀ k < 71, segVal getJ k = segLit k := forall_lt_step a70 (by decide +kernel)
    have a72 : ∀ k < 72, segVal getJ k = segLit k := forall_lt_step a71 (by decide +kernel)
    have a73 : ∀ k < 73, segVal getJ k = segLit k := forall_lt_step a72 (by decide +kernel)
    have a74 : ∀ k < 74, segVal getJ k = segLit k := forall_lt_step a73 (by decide +kernel)
    have a75 : ∀ k < 75, segVal getJ k = segLit k := forall_lt_step a74 (by decide +kernel)
    have a76 : ∀ k < 76, segVal getJ k = segLit k := forall_lt_step a75 (by decide +kernel)
    have a77 : ∀ k < 77, segVal getJ k = segLit k := forall_lt_step a76 (by decide +kernel)
    have a78 : ∀ k < 78, segVal getJ k = segLit k := forall_lt_step a77 (by decide +kernel)
    have a79 : ∀ k < 79, segVal getJ k = segLit k := forall_lt_step a78 (by decide +kernel)
    have a80 : ∀ k < 80, segVal getJ k = segLit k := forall_lt_step a79 (by decide +kernel)
    have a81 : ∀ k < 81, segVal getJ k = segLit k := forall_lt_step a80 (by decide +kernel)
    have a82 : ∀ k < 82, segVal getJ k = segLit k := forall_lt_step a81 (by decide +kernel)
    have a83 : ∀ k < 83, segVal getJ k = segLit k := forall_lt_step a82 (by decide +kernel)
    have a84 : ∀ k < 84, segVal getJ k = segLit k := forall_lt_step a83 (by decide +kernel)
    have a85 : ∀ k < 85, segVal getJ k = segLit k := forall_lt_step a84 (by decide +kernel)
    have a86 : ∀ k < 86, segVal getJ k = segLit k := forall_lt_step a85 (by decide +kernel)
    have a87 : ∀ k < 87, segVal getJ k = segLit k := forall_lt_step a86 (by decide +kernel)
    have a88 : ∀ k < 88, segVal getJ k = segLit k := forall_lt_step a87 (by decide +kernel)
    have a89 : ∀ k < 89, segVal getJ k = segLit k := forall_lt_step a88 (by decide +kernel)
    have a90 : ∀ k < 90, segVal getJ k = segLit k := forall_lt_step a89 (by decide +kernel)
    have a91 : ∀ k < 91, segVal getJ k = segLit k := forall_lt_step a90 (by decide +kernel)
    have a92 : ∀ k < 92, segVal getJ k = segLit k := forall_lt_step a91 (by decide +kernel)
    have a93 : ∀ k < 93, segVal getJ k = segLit k := forall_lt_step a92 (by decide +kernel)
    have a94 : ∀ k < 94, segVal getJ k = segLit k := forall_lt_step a93 (by decide +kernel)
    have a95 : ∀ k < 95, segVal getJ k = segLit k := forall_lt_step a94 (by decide +kernel)
    have a96 : ∀ k < 96, segVal getJ k = segLit k := forall_lt_step a95 (by decide +kernel)
    have b0 : ∀ c < 0, logChk (c * 109) 109 = true := fun c hc => absurd hc (Nat.not_lt_zero c)
    have b1 : ∀ c < 1, logChk (c * 109) 109 = true := forall_lt_step b0 (by decide +kernel)
    have b2 : ∀ c < 2, logChk (c * 109) 109 = true := forall_lt_step b1 (by decide +kernel)
    have b3 : ∀ c < 3, logChk (c * 109) 109 = true := forall_lt_step b2 (by decide +kernel)
    have b4 : ∀ c < 4, logChk (c * 109) 109 = true := forall_lt_step b3 (by decide +kernel)
    have b5 : ∀ c < 5, logChk (c * 109) 109 = true := forall_lt_step b4 (by decide +kernel)
    have b6 : ∀ c < 6, logChk (c * 109) 109 = true := forall_lt_step b5 (by decide +kernel)
    have b7 : ∀ c < 7, logChk (c * 109) 109 = true := forall_lt_step b6 (by decide +kernel)
    exact ⟨a96, b7⟩

/- ==========================================================================================
   B1 and B2a: conclusion
   ========================================================================================== -/

namespace OMA.B1

theorem g1 : Good 50000000 5761455 := OMA.sieve_certificates.1

end OMA.B1

/-- B1, the first component of the step. -/
lemma OMA.B1.solution_B1 :
    ∀ n : ℕ, 5393 ≤ n → n < 100000000 → (n:ℝ) / (Real.log (n:ℝ) - 1) ≤ n.primeCounting := by
  intro n h1 h2
  exact OMA.B1.g1.2 n h1 (by omega)

/-- B2a, the second component of the step: the count the sieve of B1 reaches at `2 * 50000000`. -/
lemma OMA.B1.solution_B2a : 5761455 ≤ Nat.primeCounting 100000000 :=
  OMA.B1.g1.1

/- ==========================================================================================
   B2b: conclusion
   ========================================================================================== -/

namespace OMA.FiroozB2b

theorem heavy : (∀ k < 96, segVal getJ k = segLit k) ∧ (∀ c < 7, logChk (c * 109) 109 = true) :=
  OMA.sieve_certificates.2

theorem lit_sum : sumTo segLit 96 = 819497790578 := by decide +kernel

lemma log_le {p : ℕ} (hp : p.Prime) (hle : p ≤ 100000000) :
    Real.log (p : ℝ) ≤ (getJ (p / 131072) : ℝ) / 8192 := by
  have hc : p / 131072 / 109 < 7 := by omega
  have hchk := heavy.2 (p / 131072 / 109) hc
  have h := logChk_spec _ _ hchk (p / 131072) (by omega) (by omega)
  obtain ⟨J, hJ⟩ : ∃ J, J = getJ (p / 131072) := ⟨_, rfl⟩
  rw [← hJ] at h ⊢
  have h3 : p * 8192 ^ J ≤ 8193 ^ J := by
    calc p * 8192 ^ J ≤ (p / 131072 + 1) * 131072 * 8192 ^ J := Nat.mul_le_mul_right _ (by omega)
      _ = (p / 131072 + 1) * 131072 * 2 ^ (13 * J) := by
          rw [pow_mul, show (2 : ℕ) ^ 13 = 8192 by norm_num]
      _ ≤ 8193 ^ J := h
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1 : (p : ℝ) ≤ (8193 / 8192 : ℝ) ^ J := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast h3
  calc Real.log (p : ℝ) ≤ Real.log ((8193 / 8192 : ℝ) ^ J) := Real.log_le_log hpos h1
    _ = J * Real.log (8193 / 8192 : ℝ) := Real.log_pow _ _
    _ ≤ J * ((8193 / 8192 : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num)) (Nat.cast_nonneg J)
    _ = (J : ℝ) / 8192 := by ring

theorem theta_le : Chebyshev.theta 100000000 ≤ 100050000 := by
  have h1 : ∑ k ∈ Finset.range 96, segVal getJ k = 819497790578 := by
    rw [Finset.sum_congr rfl (fun k hk => heavy.1 k (Finset.mem_range.mp hk)), ← sumTo_eq, lit_sum]
  rw [total_eq] at h1
  have h2 : ∑ p ∈ (Finset.Ioc 0 100000000).filter Nat.Prime, getJ (p / 131072) = 819497790578 := by
    rw [Finset.sum_filter, ← h1]
    apply Finset.sum_subset
    · intro x hx
      rw [Finset.mem_Ioc] at hx
      rw [Finset.mem_range]
      omega
    · intro x hx hnx
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Ioc] at hnx
      have hx0 : x = 0 := by omega
      rw [hx0, if_neg Nat.not_prime_zero]
  have hfl : ⌊(100000000 : ℝ)⌋₊ = 100000000 := Nat.floor_ofNat _
  unfold Chebyshev.theta
  rw [hfl]
  calc ∑ p ∈ (Finset.Ioc 0 100000000).filter Nat.Prime, Real.log (p : ℝ)
      ≤ ∑ p ∈ (Finset.Ioc 0 100000000).filter Nat.Prime, (getJ (p / 131072) : ℝ) / 8192 :=
        Finset.sum_le_sum (fun p hp =>
          log_le (Finset.mem_filter.mp hp).2 (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
    _ = ((∑ p ∈ (Finset.Ioc 0 100000000).filter Nat.Prime, getJ (p / 131072) : ℕ) : ℝ) / 8192 := by
        rw [← Finset.sum_div, Nat.cast_sum]
    _ = (819497790578 : ℝ) / 8192 := by rw [h2]; norm_num
    _ ≤ 100050000 := by norm_num

end OMA.FiroozB2b

/-- B2b, the third component of the step. -/
lemma OMA.FiroozB2b.solution_B2b : Chebyshev.theta 100000000 ≤ 100050000 :=
  OMA.FiroozB2b.theta_le

/-- LOW, the fourth component of the step. -/
lemma LZ.solution_LOW : ∃ τ : ℕ → ℚ, StrictMono τ ∧ τ 0 = 14 ∧ τ 79 = 200 ∧
    ∀ i : ℕ, i ≤ 79 →
      0 < (-1:ℝ)^(i+1) * (completedRiemannZeta (1/2 + ((τ i : ℚ) : ℝ) * Complex.I)).re :=
  LZ.low_final

end

section
open Real

theorem OMA.FlatJoin.part_a : ((∀ n : ℕ, 5393 ≤ n → n < 100000000 → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting) ∧
 (5761455 ≤ Nat.primeCounting 100000000) ∧
 (Chebyshev.theta 100000000 ≤ 100050000) ∧
 (∃ τ : ℕ → ℚ, StrictMono τ ∧ τ 0 = 14 ∧ τ 79 = 200 ∧
 ∀ i : ℕ, i ≤ 79 →
 0 < (-1:ℝ)^(i+1) * (completedRiemannZeta (1/2 + ((τ i : ℚ) : ℝ) * Complex.I)).re)) :=
  And.intro OMA.B1.solution_B1 (And.intro OMA.B1.solution_B2a
    (And.intro OMA.FiroozB2b.solution_B2b LZ.solution_LOW))

theorem OMA.FlatJoin.part_b : (∀ x ∈ ([(69133301/65536,0), (87105469/65536,1), (129579248/65536,1), (281331107/65536,0), (300790398/65536,0), (327050637/65536,1), (342702182/65536,0), (459085044/65536,0), (1123536353/65536,0), (1397553207/65536,0), (1442842539/65536,0), (2174444078/65536,0), (3340100132/65536,0), (3753487557/65536,0), (4137760980/65536,1), (4369815019/65536,0), (4701087896/65536,1), (5175693019/65536,0), (11340511992/65536,0), (11944496940/65536,0), (12928219121/65536,1), (14345845616/65536,1), (15336531657/65536,0), (17699392611/65536,0), (17904020094/65536,0), (19837767230/65536,0), (23833553621/65536,0), (26334209232/65536,0), (28943962788/65536,0), (29723251861/65536,0), (30174276844/65536,0), (33519363625/65536,1), (36381453443/65536,1), (39317888998/65536,1), (42288804199/65536,0), (43471241858/65536,1), (46661894387/65536,1), (51370990014/65536,0), (71713562846/65536,0), (98356801923/65536,0), (116607733318/65536,1), (128566820535/65536,0), (139238140956/65536,0), (141547776041/65536,1), (145368634861/65536,1), (153159454435/65536,0), (173734927542/65536,0), (243875898855/65536,0), (282907932640/65536,1), (317328186931/65536,0), (322862455311/65536,0), (429480431297/65536,1), (615002592015/65536,0), (747905162454/65536,1)] : List (ℚ × ℕ)),
 let t : ℝ := ((x.1 : ℚ) : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 1000 ≤ t ∧ 20 * t^(-(5/4:ℝ)) < (-1:ℝ)^x.2 *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)
 - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q)) p
 / (96*π^2*a)))) :=
  Fx.exc_all

end

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2_H1_R1.H3 :=
  And.intro OMA.FlatJoin.part_a OMA.FlatJoin.part_b
