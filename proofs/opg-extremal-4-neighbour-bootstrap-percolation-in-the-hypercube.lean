import OMAStatements.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
import Mathlib

/-!
# The smallest percolating sets for the 4-neighbour bootstrap process in the hypercube

This file proves the statement `main` of the imported file: for every `d ≥ 4` with `d ≠ 5`,

  `m (hypercube d) 4 = (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1`,

that is, the least size of a set of vertices of the `d`-dimensional cube that infects the whole cube under
the 4-neighbour rule is `⌈d(d² + 3d + 14)/24⌉ + 1`. Both bounds are proved here, in this one file, directly
and not through any reduction.

## Papers (cited by title, year and arXiv number)

* [P1] Extremal bounds for bootstrap percolation in the hypercube (2015, arXiv:1506.04686).
* [P2] Lower bounds for graph bootstrap percolation via properties of polynomials (2017, arXiv:1708.04640).
* [P3] Optimal and near-optimal constructions for bootstrap percolation in hypercubes (2026,
  arXiv:2604.15534).

The statement proved here is the conjecture stated in the last section of [P3].

## What is from print

* The lower bound, for every `d ≥ 4`, is the theorem of [P1] (this file proves the inequality for every `d`).
  The proof here is its polynomial form, as in [P2], specialised to the cube and to threshold 4: put a
  polynomial of degree at most 3 at every vertex, such that neighbours in direction `i` agree at the point `i`;
  such a family that vanishes on a percolating set vanishes everywhere, and there are
  `4 + 3d + 2·C(d,2) + C(d,3)` linearly independent families (Parts 1 and 3).
* From [P3]: the process on labellings and the lifting lemma (a percolating labelling of `Q_k` with labels
  `0, …, r` and sets `S_1 ⊆ … ⊆ S_{r-1}` and `S_r` of `Q_n`, `S_i` percolating under the `i`-neighbour rule,
  give a percolating set of `Q_{k+n}`: put `S_i` into the fibre over every vertex of label `i`); the explicit
  percolating sets for `d ≤ 15` (used here: `d = 4, 6, 7, 8, 9, 11, 12, 13, 15`); the labellings of `Q_4` and
  `Q_12`, and the labelling of `Q_6` for threshold 3; the nested sets for thresholds 1, 2, 3. All data of [P3]
  that are used here are re-checked by the kernel in this file; nothing is taken from [P3] without proof.

## What is new

* Four labellings: a labelling of `Q_8` with one vertex of the top label, and labellings of `Q_9`, `Q_11`, `Q_13`
  whose top label fills an edge, a 3-dimensional face and a 5-dimensional face (they are the lists `l8`, `l9`,
  `l11`, `l13` of Part 5).
* The lifting lemma with a face as seed (Part 4, `lifting_seeded`, `seeded_lemma`): if the top label sits on a
  `j`-dimensional face of `Q_{j+k}`, the fibres over that face may together carry one percolating set of the
  subcube `Q_{j+n}` instead of one percolating set each.

Together they give the upper bound for `d ≡ 2 mod 6` (new from `d = 20` on) and for every odd `d ≥ 17`: the
cases left open in [P3]. Here `d ≡ 2 mod 6` comes from `d - 8` with the labelling of `Q_8`, and odd `d` from
`d - 8` with the labellings of `Q_9`, `Q_11`, `Q_13` (for `d - 8 ≡ 1, 3, 5 mod 6`). Every fibre used in a
lifting in this file has dimension divisible by 6.

## How the finite facts are checked

A set of vertices of `Q_d` is one natural number with `2 ^ d` bits: bit `x` stands for the vertex whose
coordinate `i` is bit `i` of `x`. One round of the process is a fixed sequence of shifts, `&&&` and `|||` on
such numbers. The model is proved sound in this file (every vertex it infects is infected by the process of
the statement), and the kernel evaluates it by `decide +kernel`. Nothing is evaluated natively; the proof rests
only on `propext`, `Classical.choice` and `Quot.sound`.

## Parts

1. The process on a finite graph; the neighbours of a vertex of the cube.
2. A bit model of the plain `r`-neighbour rule and its soundness.
3. The lower bound.
4. The process on labellings; the lifting lemma; the lifting lemma with a face as seed.
5. A bit model of the process on labellings and its soundness; the labellings.
6. Nested percolating sets in dimensions divisible by 6; the arithmetic; the induction over even `d`.
7. The explicit sets of dimensions 4, 6, 8, 12; the upper bound for even `d`.
8. The induction over odd `d`; the explicit sets of dimensions 7, 9, 11, 13, 15.
9. The upper bound for odd `d`.
10. The final combination.
-/

/-! ## Part 1. The process on a finite graph: closed sets, the number `m`; the neighbours of a vertex of the cube -/

namespace OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-! ### The process on a finite graph -/

section Process

variable {V : Type*} {G : SimpleGraph V} {r : ℕ} {A B : Set V}

/-- `infectStep` is extensive. -/
theorem subset_infectStep (G : SimpleGraph V) (r : ℕ) (A : Set V) : A ⊆ infectStep G r A :=
  fun _ hv => Or.inl hv

/-- `infectStep` is monotone. -/
theorem infectStep_mono [Finite V] (h : A ⊆ B) : infectStep G r A ⊆ infectStep G r B := by
  intro v hv
  rcases hv with hv | hv
  · exact Or.inl (h hv)
  · exact Or.inr (le_trans hv
      (Set.ncard_le_ncard (Set.inter_subset_inter_right _ h) (Set.toFinite _)))

/-- `infectIter` is monotone in the set. -/
theorem infectIter_mono_left [Finite V] (h : A ⊆ B) (n : ℕ) : infectIter G r A n ⊆ infectIter G r B n := by
  induction n with
  | zero => exact h
  | succ n ih => exact infectStep_mono ih

theorem infectIter_add (G : SimpleGraph V) (r : ℕ) (A : Set V) (n k : ℕ) :
    infectIter G r (infectIter G r A n) k = infectIter G r A (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (infectStep G r) ih

/-- A set is closed if one step of the process does not change it. -/
def Closed (G : SimpleGraph V) (r : ℕ) (B : Set V) : Prop := infectStep G r B = B

theorem closed_iff : Closed G r B ↔ ∀ v, r ≤ (G.neighborSet v ∩ B).ncard → v ∈ B := by
  unfold Closed
  constructor
  · intro h v hv
    rw [← h]
    exact Or.inr hv
  · intro h
    apply Set.Subset.antisymm
    · rintro v (hv | hv)
      · exact hv
      · exact h v hv
    · exact subset_infectStep G r B

/-- A closed set that contains `A` contains every iterate of `A`. -/
theorem Closed.infectIter_subset [Finite V] (hB : Closed G r B) (h : A ⊆ B) (n : ℕ) :
    infectIter G r A n ⊆ B := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have h1 : infectStep G r (infectIter G r A n) ⊆ infectStep G r B := infectStep_mono ih
    have h2 : infectStep G r B = B := hB
    rw [h2] at h1
    exact h1

/-- Percolation is monotone in the initial set. -/
theorem Percolates.mono [Finite V] (hA : Percolates G r A) (h : A ⊆ B) : Percolates G r B := fun v =>
  let ⟨n, hn⟩ := hA v
  ⟨n, infectIter_mono_left h n hn⟩

theorem percolates_univ (G : SimpleGraph V) (r : ℕ) : Percolates G r (Set.univ : Set V) :=
  fun v => ⟨0, Set.mem_univ v⟩

/-- If some iterate of `A` percolates then `A` percolates. -/
theorem percolates_of_infectIter (n : ℕ) (h : Percolates G r (infectIter G r A n)) :
    Percolates G r A := fun v =>
  let ⟨k, hk⟩ := h v
  ⟨n + k, infectIter_add G r A n k ▸ hk⟩

/-! ### The number `m G r` -/

theorem m_set_nonempty (G : SimpleGraph V) (r : ℕ) :
    {k : ℕ | ∃ A : Set V, A.ncard = k ∧ Percolates G r A}.Nonempty :=
  ⟨_, Set.univ, rfl, percolates_univ G r⟩

/-- Upper bound: a percolating set bounds `m` from above. -/
theorem m_le_ncard (h : Percolates G r A) : m G r ≤ A.ncard := by
  unfold m
  exact Nat.sInf_le ⟨A, rfl, h⟩

/-- Lower bound: if every percolating set has at least `k` elements then `k ≤ m`. -/
theorem le_m {k : ℕ} (h : ∀ A : Set V, Percolates G r A → k ≤ A.ncard) : k ≤ m G r := by
  unfold m
  apply le_csInf (m_set_nonempty G r)
  rintro _ ⟨A, rfl, hA⟩
  exact h A hA

end Process

/-! ### The hypercube -/

section Hypercube

variable {d : ℕ}

/-- Adjacency in `hypercube d`, unfolded (`SimpleGraph.fromRel` symmetrises and adds `u ≠ v`). -/
theorem hypercube_adj {u v : Fin d → Bool} :
    (hypercube d).Adj u v ↔ ∃ i : Fin d, u i ≠ v i ∧ ∀ j : Fin d, j ≠ i → u j = v j := by
  unfold hypercube
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | ⟨i, hi, hj⟩⟩
    · exact h
    · exact ⟨i, fun h => hi h.symm, fun j hj' => (hj j hj').symm⟩
  · rintro ⟨i, hi, hj⟩
    exact ⟨fun h => hi (congrFun h i), Or.inl ⟨i, hi, hj⟩⟩

/-- `v` is a neighbour of `u` iff `v` is `u` with one coordinate flipped. -/
theorem hypercube_adj_iff_update {u v : Fin d → Bool} :
    (hypercube d).Adj u v ↔ ∃ i : Fin d, v = Function.update u i (!u i) := by
  rw [hypercube_adj]
  constructor
  · rintro ⟨i, hi, hj⟩
    refine ⟨i, funext fun j => ?_⟩
    by_cases h : j = i
    · subst h
      rw [Function.update_self]
      cases hu : u j <;> cases hv : v j <;> simp_all
    · rw [Function.update_of_ne h]
      exact (hj j h).symm
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_, fun j hj => ?_⟩
    · rw [Function.update_self]
      cases u i <;> simp
    · rw [Function.update_of_ne hj]

/-- The neighbours of `u` are exactly the `d` vertices `Function.update u i (!u i)`. -/
theorem hypercube_neighborSet (u : Fin d → Bool) :
    (hypercube d).neighborSet u = Set.range (fun i : Fin d => Function.update u i (!u i)) := by
  ext v
  rw [SimpleGraph.mem_neighborSet, hypercube_adj_iff_update]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩

theorem update_not_injective (u : Fin d → Bool) :
    Function.Injective (fun i : Fin d => Function.update u i (!u i)) := by
  intro i j h
  by_contra hij
  have h1 : Function.update u i (!u i) i = Function.update u j (!u j) i := congrFun h i
  rw [Function.update_self, Function.update_of_ne hij] at h1
  cases hu : u i <;> simp [hu] at h1

/-- The number of neighbours of `u` in `A` is the number of coordinates whose flip lands in `A`. -/
theorem hypercube_neighborSet_inter_ncard (u : Fin d → Bool) (A : Set (Fin d → Bool))
    [DecidablePred (· ∈ A)] :
    ((hypercube d).neighborSet u ∩ A).ncard =
      (Finset.univ.filter (fun i : Fin d => Function.update u i (!u i) ∈ A)).card := by
  have h : (hypercube d).neighborSet u ∩ A =
      (fun i : Fin d => Function.update u i (!u i)) ''
        (Finset.univ.filter (fun i : Fin d => Function.update u i (!u i) ∈ A) : Finset (Fin d)) := by
    ext v
    rw [hypercube_neighborSet]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      exact ⟨i, by simpa using h, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨⟨i, rfl⟩, by simpa using h⟩
  rw [h, Set.ncard_image_of_injective _ (update_not_injective u), Set.ncard_coe_finset]

end Hypercube

end OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-! ## Part 2. A bit model of the plain `r`-neighbour rule on the cube and its soundness -/

namespace BitCube

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-! #### The model (definitions only; everything here is evaluated by the kernel) -/

/-- All `2 ^ d` vertices. -/
def full (d : ℕ) : ℕ := 2 ^ 2 ^ d - 1

/-- `dbl k w u`: `u` doubled `k` times, the copy shifted by `w`, `2w`, `4w`, … -/
def dbl : ℕ → ℕ → ℕ → ℕ
  | 0, _, u => u
  | k + 1, w, u => dbl k (2 * w) (u ||| (u <<< w))

/-- The vertices `x < 2 ^ d` whose bit `i` is 0 (for `i < d`). -/
def lo (d i : ℕ) : ℕ := dbl (d - (i + 1)) (2 ^ (i + 1)) (2 ^ 2 ^ i - 1)

/-- The vertices `x < 2 ^ d` whose bit `i` is 1 (for `i < d`). -/
def hi (d i : ℕ) : ℕ := lo d i <<< 2 ^ i

/-- The vertices whose neighbour in direction `i` is in `A`. -/
def nb (d i A : ℕ) : ℕ := ((A <<< 2 ^ i) &&& hi d i) ||| ((A >>> 2 ^ i) &&& lo d i)

/-- One update of the thermometer counters `c₁, c₂, …` (`c_k` = seen in at least `k` masks so far) with a new
mask `n`: `c₁ ← c₁ ∨ n`, `c_{k+1} ← c_{k+1} ∨ (c_k ∧ n)`. Call as `upd n n cs`. -/
def upd (n : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | p, c :: cs => (c ||| (p &&& n)) :: upd n c cs

/-- The counters after the directions `i - 1, …, 0`. -/
def countList (d A : ℕ) : ℕ → List ℕ → List ℕ
  | 0, cs => cs
  | i + 1, cs => countList d A i (upd (nb d i A) (nb d i A) cs)

/-- The vertices with at least `r` neighbours in `A`. -/
def atLeast (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => full d
  | r + 1, A => ((countList d A d (List.replicate (r + 1) 0))[r]?).getD 0

/-- One round of the `r`-neighbour process. -/
def step (d r A : ℕ) : ℕ := A ||| atLeast d r A

/-- At most `fuel` rounds (stops as soon as everything is infected). -/
def closeN (d r : ℕ) : ℕ → ℕ → ℕ
  | 0, A => A
  | k + 1, A => match A == full d with
    | true => A
    | false => closeN d r k (step d r A)

/-- The number coding the set of the listed vertices. -/
def maskOf (L : List ℕ) : ℕ := L.foldl (fun s v => s ||| (1 <<< v)) 0

/-! #### vertices as numbers -/

/-- Adding `2 ^ i` to a number whose bit `i` is clear flips bit `i` and nothing else. -/
theorem testBit_two_pow_add_of_not {i y : ℕ} (h : y.testBit i = false) (j : ℕ) :
    (2 ^ i + y).testBit j = (y.testBit j ^^ decide (i = j)) := by
  rcases lt_trichotomy j i with hj | hj | hj
  · rw [Nat.testBit_two_pow_add_gt hj]
    have : ¬ i = j := by omega
    simp [this]
  · subst hj
    rw [Nat.testBit_two_pow_add_eq, h]
    simp
  · have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := pow_succ' 2 i
    have hb0 : y % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hb : y % 2 ^ (i + 1) < 2 ^ i := by
      apply Nat.lt_pow_two_of_testBit
      intro k hk
      rw [Nat.testBit_mod_two_pow]
      rcases Nat.eq_or_lt_of_le hk with rfl | hk'
      · simp [h]
      · have : ¬ k < i + 1 := by omega
        simp [this]
    have hy : 2 ^ (i + 1) * (y / 2 ^ (i + 1)) + y % 2 ^ (i + 1) = y := Nat.div_add_mod y _
    have h1 : 2 ^ i + y = 2 ^ (i + 1) * (y / 2 ^ (i + 1)) + (2 ^ i + y % 2 ^ (i + 1)) := by omega
    have hb' : 2 ^ i + y % 2 ^ (i + 1) < 2 ^ (i + 1) := by omega
    have hji : ¬ j < i + 1 := by omega
    have hne : ¬ i = j := by omega
    have e1 := Nat.testBit_two_pow_mul_add (y / 2 ^ (i + 1)) hb' j
    have e2 := Nat.testBit_two_pow_mul_add (y / 2 ^ (i + 1)) hb0 j
    rw [if_neg hji] at e1 e2
    rw [hy] at e2
    rw [h1, e1, e2]
    simp [hne]

/-- A vertex as a number: coordinate `i` is bit `i`. (`code v = ∑ i, if v i then 2 ^ i else 0`.) -/
def code {d : ℕ} (v : Fin d → Bool) : ℕ := Nat.ofBits v

theorem code_lt {d : ℕ} (v : Fin d → Bool) : code v < 2 ^ d := Nat.ofBits_lt_two_pow v

theorem code_testBit {d : ℕ} (v : Fin d → Bool) (j : ℕ) :
    (code v).testBit j = if h : j < d then v ⟨j, h⟩ else false := Nat.testBit_ofBits v

theorem code_testBit_fin {d : ℕ} (v : Fin d → Bool) (i : Fin d) : (code v).testBit i = v i := by
  rw [code_testBit, dif_pos i.isLt]

theorem code_injective {d : ℕ} : Function.Injective (code (d := d)) := by
  intro u v h
  funext i
  rw [← code_testBit_fin u i, ← code_testBit_fin v i, h]

/-- Setting a clear coordinate adds `2 ^ i` to the code. -/
theorem code_update_true {d : ℕ} (v : Fin d → Bool) (i : Fin d) (h : v i = false) :
    code (Function.update v i true) = 2 ^ (i : ℕ) + code v := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hi : (code v).testBit i = false := by rw [code_testBit_fin]; exact h
  rw [testBit_two_pow_add_of_not hi, code_testBit, code_testBit]
  by_cases hj : j < d
  · rw [dif_pos hj, dif_pos hj]
    by_cases hij : (i : ℕ) = j
    · have he : (⟨j, hj⟩ : Fin d) = i := Fin.ext hij.symm
      rw [he, Function.update_self, h]
      simp [hij]
    · have hne : (⟨j, hj⟩ : Fin d) ≠ i := fun e => hij (by rw [← e])
      rw [Function.update_of_ne hne]
      simp [hij]
  · rw [dif_neg hj, dif_neg hj]
    have : ¬ (i : ℕ) = j := by have := i.isLt; omega
    simp [this]

/-- The set of vertices coded by the number `A`. -/
def decode (d A : ℕ) : Set (Fin d → Bool) := {v | A.testBit (code v) = true}

theorem full_testBit (d : ℕ) (v : Fin d → Bool) : (full d).testBit (code v) = true := by
  unfold full
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (code_lt v)

theorem decode_full (d : ℕ) : decode d (full d) = Set.univ :=
  Set.eq_univ_of_forall fun v => full_testBit d v

/-! #### lists of codes -/

theorem maskOf_testBit (L : List ℕ) (x : ℕ) : (maskOf L).testBit x = true ↔ x ∈ L := by
  have key : ∀ (L : List ℕ) (s : ℕ),
      (L.foldl (fun s v => s ||| (1 <<< v)) s).testBit x = true ↔ s.testBit x = true ∨ x ∈ L := by
    intro L
    induction L with
    | nil =>
      intro s
      simp
    | cons a L ih =>
      intro s
      rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
        Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, or_assoc]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h)
  rw [maskOf, key]
  simp

/-- The set of the vertices whose code is in the list. -/
def setOf (d : ℕ) (L : List ℕ) : Set (Fin d → Bool) := {v | code v ∈ L}

theorem decode_maskOf (d : ℕ) (L : List ℕ) : decode d (maskOf L) = setOf d L := by
  ext v
  exact maskOf_testBit L (code v)

theorem setOf_ncard_le (d : ℕ) (L : List ℕ) : (setOf d L).ncard ≤ L.length := by
  classical
  have h1 : (setOf d L).ncard ≤ ((L.toFinset : Finset ℕ) : Set ℕ).ncard := by
    refine Set.ncard_le_ncard_of_injOn code (fun v hv => ?_) code_injective.injOn
      (Finset.finite_toSet _)
    have : code v ∈ L := hv
    simpa using this
  rw [Set.ncard_coe_finset] at h1
  exact h1.trans (List.toFinset_card_le L)

/-! #### the neighbour masks -/

theorem dbl_testBit (i : ℕ) : ∀ (k j u x : ℕ), i < j →
    (∀ y, u.testBit y = true → y.testBit i = false) →
    (dbl k (2 ^ j) u).testBit x = true → x.testBit i = false := by
  intro k
  induction k with
  | zero =>
    intro j u x _ hm hx
    exact hm x hx
  | succ k ih =>
    intro j u x hj hm hx
    have h2 : 2 * 2 ^ j = 2 ^ (j + 1) := (pow_succ' 2 j).symm
    have hx' : (dbl k (2 * 2 ^ j) (u ||| (u <<< 2 ^ j))).testBit x = true := hx
    rw [h2] at hx'
    refine ih (j + 1) _ x (by omega) ?_ hx'
    intro y hy
    rw [Nat.testBit_or, Nat.testBit_shiftLeft] at hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy
    rcases hy with hy | ⟨hge, hy⟩
    · exact hm y hy
    · have h3 := hm _ hy
      have hy' : y = 2 ^ j + (y - 2 ^ j) := by omega
      rw [hy', Nat.testBit_two_pow_add_gt hj]
      exact h3

theorem lo_testBit {d i x : ℕ} (h : (lo d i).testBit x = true) : x.testBit i = false := by
  unfold lo at h
  refine dbl_testBit i _ (i + 1) _ x (Nat.lt_succ_self i) ?_ h
  intro y hy
  rw [Nat.testBit_two_pow_sub_one] at hy
  exact Nat.testBit_lt_two_pow (of_decide_eq_true hy)

theorem hi_testBit {d i x : ℕ} (h : (hi d i).testBit x = true) : x.testBit i = true := by
  unfold hi at h
  rw [Nat.testBit_shiftLeft] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hge, h⟩ := h
  have h3 := lo_testBit h
  have hx : x = 2 ^ i + (x - 2 ^ i) := by omega
  rw [hx, Nat.testBit_two_pow_add_eq, h3]
  rfl

/-- If bit `code v` of `nb d i A` is set, then the neighbour of `v` in direction `i` is in `A`. -/
theorem nb_sound {d : ℕ} (i : Fin d) (A : ℕ) (v : Fin d → Bool)
    (h : (nb d i A).testBit (code v) = true) :
    A.testBit (code (Function.update v i (!v i))) = true := by
  unfold nb at h
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hge, hS⟩, hm⟩ | ⟨hS, hm⟩
  · have hu : v i = true := by
      rw [← code_testBit_fin v i]
      exact hi_testBit hm
    have h1 : code v = 2 ^ (i : ℕ) + code (Function.update v i false) := by
      have h2 := code_update_true (Function.update v i false) i (Function.update_self i false v)
      rw [Function.update_idem, ← hu, Function.update_eq_self] at h2
      exact h2
    have h3 : code (Function.update v i false) = code v - 2 ^ (i : ℕ) := by omega
    rw [hu, Bool.not_true, h3]
    exact hS
  · have hu : v i = false := by
      rw [← code_testBit_fin v i]
      exact lo_testBit hm
    rw [hu, Bool.not_false, code_update_true v i hu]
    exact hS

/-! #### the threshold -/

theorem upd_sound (n x : ℕ) : ∀ (cs : List ℕ) (p o N N' : ℕ), N ≤ N' →
    (n.testBit x = true → N + 1 ≤ N') → (p.testBit x = true → o ≤ N) →
    (∀ k c, cs[k]? = some c → c.testBit x = true → o + k + 1 ≤ N) →
    ∀ k c, (upd n p cs)[k]? = some c → c.testBit x = true → o + k + 1 ≤ N' := by
  intro cs
  induction cs with
  | nil =>
    intro p o N N' _ _ _ _ k c hk
    simp [upd] at hk
  | cons a cs ih =>
    intro p o N N' hN hn hp hcs k c hk hc
    cases k with
    | zero =>
      have hk' : a ||| (p &&& n) = c := by simpa [upd] using hk
      subst hk'
      rw [Nat.testBit_or, Nat.testBit_and] at hc
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with hc | ⟨hc1, hc2⟩
      · have := hcs 0 a rfl hc
        omega
      · have := hp hc1
        have := hn hc2
        omega
    | succ k =>
      have hk' : (upd n a cs)[k]? = some c := by simpa [upd] using hk
      have h1 := ih a (o + 1) N N' hN hn
        (fun h => by have := hcs 0 a rfl h; omega)
        (fun k c hk hc => by have := hcs (k + 1) c (by simpa using hk) hc; omega) k c hk' hc
      omega

theorem countList_sound (d A x : ℕ) : ∀ (i : ℕ) (cs : List ℕ) (T : Finset (Fin d)), i ≤ d →
    (∀ j ∈ T, i ≤ (j : ℕ) ∧ (nb d j A).testBit x = true) →
    (∀ k c, cs[k]? = some c → c.testBit x = true → k + 1 ≤ T.card) →
    ∀ k c, (countList d A i cs)[k]? = some c → c.testBit x = true →
    ∃ T' : Finset (Fin d), (∀ j ∈ T', (nb d j A).testBit x = true) ∧ k + 1 ≤ T'.card := by
  intro i
  induction i with
  | zero =>
    intro cs T _ hT hcs k c hk hc
    exact ⟨T, fun j hj => (hT j hj).2, hcs k c hk hc⟩
  | succ i ih =>
    intro cs T hi hT hcs k c hk hc
    have hk' : (countList d A i (upd (nb d i A) (nb d i A) cs))[k]? = some c := hk
    by_cases hn : (nb d i A).testBit x = true
    · have hnot : (⟨i, hi⟩ : Fin d) ∉ T := fun hmem => by
        have h5 : i + 1 ≤ i := (hT _ hmem).1
        omega
      have hcard : (insert (⟨i, hi⟩ : Fin d) T).card = T.card + 1 :=
        Finset.card_insert_of_notMem hnot
      refine ih _ (insert ⟨i, hi⟩ T) (by omega) ?_ ?_ k c hk' hc
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨le_rfl, hn⟩
        · exact ⟨by have := (hT j hj).1; omega, (hT j hj).2⟩
      · intro k c hk hc
        have h1 := upd_sound (nb d i A) x cs (nb d i A) 0 T.card (T.card + 1) (by omega)
          (fun _ => le_rfl) (fun _ => Nat.zero_le _)
          (fun k c hk hc => by have := hcs k c hk hc; omega) k c hk hc
        omega
    · refine ih _ T (by omega) ?_ ?_ k c hk' hc
      · intro j hj
        exact ⟨by have := (hT j hj).1; omega, (hT j hj).2⟩
      · intro k c hk hc
        have h1 := upd_sound (nb d i A) x cs (nb d i A) 0 T.card T.card le_rfl
          (fun h => absurd h hn) (fun _ => Nat.zero_le _)
          (fun k c hk hc => by have := hcs k c hk hc; omega) k c hk hc
        omega

/-- A set bit of `atLeast d r A` has at least `r` directions whose neighbour mask has that bit. -/
theorem atLeast_directions (d r A x : ℕ) (h : (atLeast d r A).testBit x = true) :
    ∃ T : Finset (Fin d), (∀ j ∈ T, (nb d j A).testBit x = true) ∧ r ≤ T.card := by
  cases r with
  | zero => exact ⟨∅, by simp, Nat.zero_le _⟩
  | succ r =>
    have h' : (((countList d A d (List.replicate (r + 1) 0))[r]?).getD 0).testBit x = true := h
    cases hc : (countList d A d (List.replicate (r + 1) 0))[r]? with
    | none =>
      rw [hc] at h'
      simp at h'
    | some c =>
      rw [hc] at h'
      refine countList_sound d A x d _ ∅ le_rfl (by simp) (fun k c hk hc => ?_) r c hc h'
      have h0 : c = 0 := by
        rw [List.getElem?_replicate] at hk
        split at hk
        · exact (Option.some.inj hk).symm
        · exact absurd hk (by simp)
      subst h0
      simp at hc

/-- Soundness of the threshold: a vertex in `atLeast d r A` has at least `r` neighbours in `decode d A`. -/
theorem atLeast_sound (d r A : ℕ) (v : Fin d → Bool) (h : (atLeast d r A).testBit (code v) = true) :
    r ≤ ((hypercube d).neighborSet v ∩ decode d A).ncard := by
  classical
  obtain ⟨T, hT, hcard⟩ := atLeast_directions d r A (code v) h
  rw [hypercube_neighborSet_inter_ncard]
  refine le_trans hcard (Finset.card_le_card ?_)
  intro j hj
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ j, nb_sound j A v (hT j hj)⟩

/-! #### the plain process -/

/-- One round of the bit model infects only vertices that the real process infects. -/
theorem step_sound (d r A : ℕ) :
    decode d (step d r A) ⊆ infectStep (hypercube d) r (decode d A) := by
  intro v hv
  have hv' : (A ||| atLeast d r A).testBit (code v) = true := hv
  rw [Nat.testBit_or, Bool.or_eq_true] at hv'
  rcases hv' with h | h
  · exact Or.inl h
  · exact Or.inr (atLeast_sound d r A v h)

/-- Soundness of `closeN`. -/
theorem closeN_sound (d r : ℕ) : ∀ (k A : ℕ), closeN d r k A = full d →
    Percolates (hypercube d) r (decode d A) := by
  have hfull : ∀ A, A = full d → Percolates (hypercube d) r (decode d A) := by
    intro A hA
    rw [hA, decode_full]
    exact percolates_univ _ _
  intro k
  induction k with
  | zero =>
    intro A h
    exact hfull A h
  | succ k ih =>
    intro A h
    cases hS : (A == full d) with
    | true => exact hfull A (by simpa using hS)
    | false =>
      have h' : closeN d r k (step d r A) = full d := by
        unfold closeN at h
        rw [hS] at h
        exact h
      have h1 := ih _ h'
      exact percolates_of_infectIter 1 (h1.mono (step_sound d r A))

/-- The certificate theorem (every `d`, every `r`): if the bit model started from the listed codes ends with
everything, the listed vertices percolate in `hypercube d` under the `r`-neighbour rule. -/
theorem percolates_of_check {d r k : ℕ} {L : List ℕ} (h : closeN d r k (maskOf L) = full d) :
    Percolates (hypercube d) r (setOf d L) := by
  rw [← decode_maskOf]
  exact closeN_sound d r k _ h

/-! #### All thresholds of one mask in one pass -/

/-- Entry `k` of `thresholds d r A` (for `k < r`) codes vertices with at least `k + 1` neighbours in `A`. -/
def thresholds (d r A : ℕ) : List ℕ := countList d A d (List.replicate r 0)

theorem thresholds_directions (d r A x k c : ℕ) (hk : (thresholds d r A)[k]? = some c)
    (h : c.testBit x = true) :
    ∃ T : Finset (Fin d), (∀ j ∈ T, (nb d j A).testBit x = true) ∧ k + 1 ≤ T.card := by
  refine countList_sound d A x d _ ∅ le_rfl (by simp) (fun k c hk hc => ?_) k c hk h
  have h0 : c = 0 := by
    rw [List.getElem?_replicate] at hk
    split at hk
    · exact (Option.some.inj hk).symm
    · exact absurd hk (by simp)
  subst h0
  simp at hc

theorem thresholds_sound (d r A : ℕ) (v : Fin d → Bool) (k c : ℕ)
    (hk : (thresholds d r A)[k]? = some c) (h : c.testBit (code v) = true) :
    k + 1 ≤ ((hypercube d).neighborSet v ∩ decode d A).ncard := by
  classical
  obtain ⟨T, hT, hcard⟩ := thresholds_directions d r A (code v) k c hk h
  rw [hypercube_neighborSet_inter_ncard]
  refine le_trans hcard (Finset.card_le_card ?_)
  intro j hj
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ j, nb_sound j A v (hT j hj)⟩

end BitCube

/-! ## Part 3. The lower bound for every `d`: compatible families of cubic polynomials -/

namespace OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-! ### Compatible families of cubics -/

section Spline

variable {d : ℕ}

/-- The points `c_i = i`. -/
def pt {d : ℕ} (i : Fin d) : ℚ := ((i : ℕ) : ℚ)

theorem pt_injective {d : ℕ} : Function.Injective (pt (d := d)) := by
  intro i j h
  have h1 : ((i : ℕ) : ℚ) = ((j : ℕ) : ℚ) := h
  exact Fin.ext (Nat.cast_injective h1)

/-- A compatible family: a cubic at every vertex, neighbours in direction `i` agree at `pt i`. -/
def Compat {d : ℕ} (q : (Fin d → Bool) → Polynomial ℚ) : Prop :=
  (∀ v, (q v).natDegree ≤ 3) ∧
    ∀ (v : Fin d → Bool) (i : Fin d),
      (q v).eval (pt i) = (q (Function.update v i (!v i))).eval (pt i)

/-- A set on which a compatible family is determined. -/
def Determining {d : ℕ} (A : Set (Fin d → Bool)) : Prop :=
  ∀ q : (Fin d → Bool) → Polynomial ℚ, Compat q → (∀ v ∈ A, q v = 0) → ∀ v, q v = 0

/-- The zero set of a compatible family is closed under the 4-neighbour rule: a cubic with four roots is zero. -/
theorem Compat.closed_zeroSet {q : (Fin d → Bool) → Polynomial ℚ} (hq : Compat q) :
    Closed (hypercube d) 4 {v | q v = 0} := by
  classical
  rw [closed_iff]
  intro v hv
  rw [hypercube_neighborSet_inter_ncard] at hv
  show q v = 0
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (q v)
    ((Finset.univ.filter
      (fun i : Fin d => Function.update v i (!v i) ∈ {v | q v = 0})).image pt)
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_filter] at hi
    have h0 : q (Function.update v i (!v i)) = 0 := hi.2
    rw [hq.2 v i, h0]
    exact Polynomial.eval_zero
  · rw [Finset.card_image_of_injective _ pt_injective]
    exact lt_of_le_of_lt (hq.1 v) (lt_of_lt_of_le (by norm_num) hv)

/-- A compatible family that vanishes on a percolating set vanishes everywhere, that is, the
restriction of compatible families to a percolating set is injective. -/
theorem determining_of_percolates {A : Set (Fin d → Bool)}
    (hA : Percolates (hypercube d) 4 A) : Determining A := by
  intro q hq h0 v
  obtain ⟨n, hn⟩ := hA v
  exact hq.closed_zeroSet.infectIter_subset h0 n hn

end Spline

section Count

variable {d : ℕ}

/-- The index set: a set `S` of `k ≤ 3` directions and an exponent `t < 4 - k`. -/
abbrev CubIdx (d : ℕ) : Type :=
  Σ k : Fin 4, (Finset.powersetCard (k : ℕ) (Finset.univ : Finset (Fin d))) × Fin (4 - (k : ℕ))

/-- The set of directions of an index. -/
def cubS (x : CubIdx d) : Finset (Fin d) := x.2.1.1

/-- The exponent of an index. -/
def cubT (x : CubIdx d) : ℕ := (x.2.2 : ℕ)

theorem cubS_card (x : CubIdx d) : (cubS x).card = (x.1 : ℕ) :=
  (Finset.mem_powersetCard.1 x.2.1.2).2

theorem cubS_card_add (x : CubIdx d) : (cubS x).card + cubT x ≤ 3 := by
  have h1 := cubS_card x
  have h2 : cubT x < 4 - (x.1 : ℕ) := x.2.2.2
  have h3 : (x.1 : ℕ) < 4 := x.1.2
  omega

theorem cub_ext {x y : CubIdx d} (hS : cubS x = cubS y) (hT : cubT x = cubT y) : x = y := by
  have hx := cubS_card x
  have hy := cubS_card y
  obtain ⟨⟨k, hk⟩, ⟨S, hS'⟩, ⟨t, ht⟩⟩ := x
  obtain ⟨⟨k', hk'⟩, ⟨S', hS''⟩, ⟨t', ht'⟩⟩ := y
  simp only [cubS, cubT] at hS hT hx hy
  subst hS
  subst hT
  have hkk : k = k' := by omega
  subst hkk
  rfl

/-- The product `∏ i ∈ S, (X - c_i)`. -/
noncomputable def cubG (S : Finset (Fin d)) : Polynomial ℚ :=
  ∏ i ∈ S, (Polynomial.X - Polynomial.C (pt i))

theorem cubG_natDegree (S : Finset (Fin d)) : (cubG S).natDegree = S.card :=
  Polynomial.natDegree_finsetProd_X_sub_C_eq_card S pt

theorem cubG_ne_zero (S : Finset (Fin d)) : cubG S ≠ 0 :=
  (Polynomial.monic_prod_X_sub_C pt S).ne_zero

theorem cubG_eval_eq_zero {S : Finset (Fin d)} {i : Fin d} (hi : i ∈ S) : (cubG S).eval (pt i) = 0 := by
  unfold cubG
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hi (by simp)

/-- The generator with index `x`: at the vertex `v` it is `cubG S * X ^ t` if `S ⊆ supp v`, and `0` otherwise. -/
noncomputable def cubE (x : CubIdx d) (v : Fin d → Bool) : Polynomial ℚ :=
  if ∀ i ∈ cubS x, v i = true then cubG (cubS x) * Polynomial.X ^ cubT x else 0

theorem cubE_natDegree_le (x : CubIdx d) (v : Fin d → Bool) : (cubE x v).natDegree ≤ 3 := by
  unfold cubE
  split_ifs
  · calc (cubG (cubS x) * Polynomial.X ^ cubT x).natDegree
        ≤ (cubG (cubS x)).natDegree + (Polynomial.X ^ cubT x : Polynomial ℚ).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (cubS x).card + cubT x := by
          rw [cubG_natDegree]
          exact Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) _
      _ ≤ 3 := cubS_card_add x
  · simp

theorem cubE_eval_update (x : CubIdx d) (v : Fin d → Bool) (i : Fin d) :
    (cubE x v).eval (pt i) = (cubE x (Function.update v i (!v i))).eval (pt i) := by
  by_cases hi : i ∈ cubS x
  · have h : ∀ w : Fin d → Bool, (cubE x w).eval (pt i) = 0 := by
      intro w
      unfold cubE
      split_ifs
      · rw [Polynomial.eval_mul, cubG_eval_eq_zero hi, zero_mul]
      · exact Polynomial.eval_zero
    rw [h, h]
  · have hiff : (∀ j ∈ cubS x, Function.update v i (!v i) j = true) ↔ (∀ j ∈ cubS x, v j = true) := by
      constructor
      · intro h j hj
        have hne : j ≠ i := fun e => hi (e ▸ hj)
        have h1 := h j hj
        rwa [Function.update_of_ne hne] at h1
      · intro h j hj
        have hne : j ≠ i := fun e => hi (e ▸ hj)
        rw [Function.update_of_ne hne]
        exact h j hj
    unfold cubE
    rw [if_congr hiff rfl rfl]

/-- The family with parameters `b`. -/
noncomputable def cubFam (b : CubIdx d → ℚ) (v : Fin d → Bool) : Polynomial ℚ :=
  ∑ x : CubIdx d, Polynomial.C (b x) * cubE x v

theorem cubFam_compat (b : CubIdx d → ℚ) : Compat (cubFam b) := by
  constructor
  · intro v
    unfold cubFam
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro x _
    exact (Polynomial.natDegree_C_mul_le _ _).trans (cubE_natDegree_le x v)
  · intro v i
    unfold cubFam
    rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_mul, cubE_eval_update]

/-- Injectivity of `b ↦ cubFam b`: triangular in `S`. -/
theorem cubFam_eq_zero (b : CubIdx d → ℚ) (h : ∀ v, cubFam b v = 0) : ∀ x, b x = 0 := by
  classical
  have key : ∀ S : Finset (Fin d), ∀ x : CubIdx d, cubS x = S → b x = 0 := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro x0 hx0
      have h0 := h (fun i => decide (i ∈ S))
      have h1 : ∀ x : CubIdx d, Polynomial.C (b x) * cubE x (fun i => decide (i ∈ S)) =
          cubG S * (if cubS x = S then Polynomial.C (b x) * Polynomial.X ^ cubT x else 0) := by
        intro x
        by_cases hx : cubS x = S
        · have hc : ∀ i ∈ cubS x, (fun i => decide (i ∈ S)) i = true := by
            intro i hi
            rw [hx] at hi
            simpa using hi
          rw [if_pos hx]
          unfold cubE
          rw [if_pos hc, hx]
          ring
        · rw [if_neg hx, mul_zero]
          by_cases hsub : cubS x ⊆ S
          · have hb : b x = 0 := ih (cubS x) (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hx⟩) x rfl
            rw [hb, Polynomial.C_0, zero_mul]
          · have hc : ¬ ∀ i ∈ cubS x, (fun i => decide (i ∈ S)) i = true := by
              intro hall
              apply hsub
              intro i hi
              simpa using hall i hi
            unfold cubE
            rw [if_neg hc, mul_zero]
      unfold cubFam at h0
      rw [Finset.sum_congr rfl (fun x _ => h1 x), ← Finset.mul_sum] at h0
      have h2 : (∑ x : CubIdx d,
          if cubS x = S then Polynomial.C (b x) * Polynomial.X ^ cubT x else 0) = 0 := by
        rcases mul_eq_zero.1 h0 with hg | hs
        · exact absurd hg (cubG_ne_zero S)
        · exact hs
      have h3 := congrArg (fun p : Polynomial ℚ => p.coeff (cubT x0)) h2
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at h3
      rw [Finset.sum_eq_single x0] at h3
      · rw [if_pos hx0, Polynomial.coeff_C_mul_X_pow, if_pos rfl] at h3
        exact h3
      · intro x _ hne
        by_cases hx : cubS x = S
        · have ht : cubT x0 ≠ cubT x := fun e => hne (cub_ext (hx.trans hx0.symm) e.symm)
          rw [if_pos hx, Polynomial.coeff_C_mul_X_pow, if_neg ht]
        · rw [if_neg hx, Polynomial.coeff_zero]
      · intro hnot
        exact absurd (Finset.mem_univ x0) hnot
  intro x
  exact key (cubS x) x rfl

/-- The number of indices. -/
theorem card_cubIdx (d : ℕ) : Fintype.card (CubIdx d) = 4 + 3 * d + 2 * d.choose 2 + d.choose 3 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  rw [Fin.sum_univ_four]
  simp
  ring

/-- The counting inequality: an injective linear map `ℚ^I → ℚ^(A × 4)`. -/
theorem card_cubIdx_le_of_determining {A : Set (Fin d → Bool)} (hA : Determining A) :
    Fintype.card (CubIdx d) ≤ 4 * A.ncard := by
  classical
  have : Fintype ↥A := Fintype.ofFinite _
  let L : (CubIdx d → ℚ) →ₗ[ℚ] (↥A × Fin 4 → ℚ) :=
    { toFun := fun b p => (cubFam b p.1.1).coeff (p.2 : ℕ)
      map_add' := by
        intro b c
        funext p
        simp [cubFam, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r b
        funext p
        simp [cubFam, Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun b hb => ?_
    have hz : ∀ v ∈ A, cubFam b v = 0 := by
      intro v hv
      ext n
      rw [Polynomial.coeff_zero]
      by_cases hn : n < 4
      · exact congrFun hb (⟨v, hv⟩, ⟨n, hn⟩)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt ((cubFam_compat b).1 v) (by omega))
    have hall := hA (cubFam b) (cubFam_compat b) hz
    funext x
    exact cubFam_eq_zero b hall x
  have hcard := card_le_of_injective ℚ L hinj
  rw [Fintype.card_prod, Fintype.card_fin] at hcard
  have hA' : Fintype.card ↥A = A.ncard := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_coe_set_eq A
  rw [hA'] at hcard
  omega

/-- A determining set has at least `⌈d (d² + 3 d + 14) / 24⌉ + 1` elements. -/
theorem ncard_ge_of_determining {d : ℕ} {A : Set (Fin d → Bool)} (hA : Determining A) :
    (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 ≤ A.ncard := by
  have h := card_cubIdx_le_of_determining hA
  rw [card_cubIdx] at h
  have h2 : ∀ n : ℕ, 2 * n.choose 2 + n = n ^ 2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      nlinarith [ih]
  have h3 : ∀ n : ℕ, 6 * n.choose 3 + 3 * n ^ 2 = n ^ 3 + 2 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.choose_succ_succ']
      nlinarith [ih, h2 n]
  have h6 : 6 * (4 + 3 * d + 2 * d.choose 2 + d.choose 3) = d ^ 3 + 3 * d ^ 2 + 14 * d + 24 := by
    nlinarith [h2 d, h3 d]
  have e : d * (d ^ 2 + 3 * d + 14) = d ^ 3 + 3 * d ^ 2 + 14 * d := by ring
  rw [e]
  omega

end Count

/-- The lower bound, for every `d`. -/
theorem lower (d : ℕ) : (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 ≤ m (hypercube d) 4 :=
  le_m fun _ hA => ncard_ge_of_determining (determining_of_percolates hA)

end OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-! ## Part 4. The process on labellings, the lifting lemma for a product of two graphs and for the cube, the lifting lemma with a face as seed -/

namespace OMA.Boot

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

variable {V : Type*} [Fintype V] {W : Type*} [Fintype W]

/-! ### closed sets -/

/-- `C` is closed under the `r`-neighbour rule of `G`. -/
def RClosed (G : SimpleGraph V) (r : ℕ) (C : Set V) : Prop :=
  ∀ v, r ≤ (G.neighborSet v ∩ C).ncard → v ∈ C

theorem infectIter_succ (G : SimpleGraph V) (r : ℕ) (A : Set V) (n : ℕ) :
    infectIter G r A (n + 1) = infectStep G r (infectIter G r A n) := rfl

theorem infectIter_subset_of_closed {G : SimpleGraph V} {r : ℕ} {A C : Set V}
    (hA : A ⊆ C) (hC : RClosed G r C) : ∀ n, infectIter G r A n ⊆ C := by
  intro n
  induction n with
  | zero => exact hA
  | succ n ih =>
    rw [infectIter_succ]
    intro v hv
    rcases hv with hv | hv
    · exact ih hv
    · exact hC v (le_trans hv (Set.ncard_le_ncard (Set.inter_subset_inter_right _ ih)))

theorem Percolates.eq_univ_of_closed {G : SimpleGraph V} {r : ℕ} {A C : Set V}
    (h : Percolates G r A) (hA : A ⊆ C) (hC : RClosed G r C) : C = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  obtain ⟨n, hn⟩ := h v
  exact infectIter_subset_of_closed hA hC n hn

theorem infectIter_mono (G : SimpleGraph V) (r : ℕ) (A : Set V) : Monotone (infectIter G r A) :=
  monotone_nat_of_le_succ (fun n => by
    rw [infectIter_succ]
    exact Set.subset_union_left)

theorem percolates_of_forall_closed {G : SimpleGraph V} {r : ℕ} {A : Set V}
    (h : ∀ C, A ⊆ C → RClosed G r C → C = Set.univ) : Percolates G r A := by
  classical
  have key : RClosed G r (⋃ n, infectIter G r A n) := by
    intro v hv
    have hex : ∀ w, ∃ n, w ∈ (⋃ n, infectIter G r A n) → w ∈ infectIter G r A n := by
      intro w
      by_cases hw : w ∈ ⋃ n, infectIter G r A n
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hw
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h' => absurd h' hw⟩
    choose f hf using hex
    refine Set.mem_iUnion.2 ⟨Finset.univ.sup f + 1, ?_⟩
    rw [infectIter_succ]
    right
    refine le_trans hv (Set.ncard_le_ncard ?_)
    intro w hw
    exact ⟨hw.1, infectIter_mono G r A (Finset.le_sup (Finset.mem_univ w)) (hf w hw.2)⟩
  have huniv := h _ (Set.subset_iUnion (infectIter G r A) 0) key
  intro v
  exact Set.mem_iUnion.1 (huniv ▸ Set.mem_univ v)

theorem percolates_zero (G : SimpleGraph V) (A : Set V) : Percolates G 0 A :=
  percolates_of_forall_closed (fun _ _ hC => Set.eq_univ_of_forall (fun v => hC v (Nat.zero_le _)))

theorem m_le_of_percolates {G : SimpleGraph V} {r : ℕ} {A : Set V} (h : Percolates G r A) :
    m G r ≤ A.ncard :=
  Nat.sInf_le ⟨A, rfl, h⟩

/-- Percolation is carried along a graph isomorphism. -/
theorem Percolates.map_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') {r : ℕ} {A : Set V}
    (h : Percolates G r A) : Percolates G' r (e '' A) := by
  apply percolates_of_forall_closed
  intro C hA hC
  have hpre : (e ⁻¹' C) = Set.univ := by
    apply Percolates.eq_univ_of_closed h
    · intro a ha
      exact hA ⟨a, ha, rfl⟩
    · intro v hv
      apply hC
      refine le_trans hv ?_
      rw [← Set.ncard_image_of_injective _ e.injective]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨w, ⟨hw, hwC⟩, rfl⟩
      exact ⟨e.map_adj_iff.2 hw, hwC⟩
  ext w
  simp only [Set.mem_univ, iff_true]
  have : e.symm w ∈ e ⁻¹' C := hpre ▸ Set.mem_univ _
  simpa using this

/-! ### the box product, fibre by fibre -/

/-- A vertex `(x, y)` of `G □ H` has, inside `C`, at least its `G`-neighbours `(x', y)` in `C` plus its
`H`-neighbours `(x, y')` in `C`. -/
theorem boxProd_ncard_ge (G : SimpleGraph V) (H : SimpleGraph W) (C : Set (V × W)) (x : V) (y : W) :
    (G.neighborSet x ∩ {x' | (x', y) ∈ C}).ncard + (H.neighborSet y ∩ {y' | (x, y') ∈ C}).ncard
      ≤ ((G □ H).neighborSet (x, y) ∩ C).ncard := by
  have h1 : ((fun x' : V => (x', y)) '' (G.neighborSet x ∩ {x' | (x', y) ∈ C})).ncard
      = (G.neighborSet x ∩ {x' | (x', y) ∈ C}).ncard :=
    Set.ncard_image_of_injective _ (fun a b hab => congrArg Prod.fst hab)
  have h2 : ((fun y' : W => (x, y')) '' (H.neighborSet y ∩ {y' | (x, y') ∈ C})).ncard
      = (H.neighborSet y ∩ {y' | (x, y') ∈ C}).ncard :=
    Set.ncard_image_of_injective _ (fun a b hab => congrArg Prod.snd hab)
  have hdisj : Disjoint ((fun x' : V => (x', y)) '' (G.neighborSet x ∩ {x' | (x', y) ∈ C}))
      ((fun y' : W => (x, y')) '' (H.neighborSet y ∩ {y' | (x, y') ∈ C})) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x', ⟨hx', _⟩, rfl⟩ ⟨y', _, hEq⟩
    have hxx : x = x' := congrArg Prod.fst hEq
    subst hxx
    exact G.irrefl hx'
  rw [← h1, ← h2, ← Set.ncard_union_eq hdisj]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ (⟨x', ⟨hx', hC⟩, rfl⟩ | ⟨y', ⟨hy', hC⟩, rfl⟩)
  · exact ⟨SimpleGraph.boxProd_adj_left.2 hx', hC⟩
  · exact ⟨SimpleGraph.boxProd_adj_right.2 hy', hC⟩

/-! ### the layered form of Definition 2.1 of [P3] -/

/-- A family of layers `X 0 ⊇ X 1 ⊇ …` that is closed under the two rules of Definition 2.1 of [P3]:
Promotion (each layer is closed under the `r`-neighbour rule) and Completion (a vertex of `X i` with
at least `r - i` neighbours in `X r` is in `X r`). -/
def MetaClosed (G : SimpleGraph V) (r : ℕ) (X : ℕ → Set V) : Prop :=
  (∀ i j, i ≤ j → X j ⊆ X i) ∧
  (∀ j v, r ≤ (G.neighborSet v ∩ X j).ncard → v ∈ X j) ∧
  (∀ i v, v ∈ X i → r ≤ i + (G.neighborSet v ∩ X r).ncard → v ∈ X r)

/-- The labelling `ℓ` percolates in the `r`-process on labellings (layered form): every closed
family that contains the layers `{v | j ≤ ℓ v}` of `ℓ` has `X r = univ`. -/
def MetaPercolates (G : SimpleGraph V) (r : ℕ) (ℓ : V → ℕ) : Prop :=
  ∀ X : ℕ → Set V, (∀ v j, j ≤ ℓ v → v ∈ X j) → MetaClosed G r X → X r = Set.univ

/-! ### Lemma 2.2 of [P3] for a box product -/

/-- A fibre of an `r`-closed set of `G □ H` that contains an `i`-percolating set of `H` and has at least
`r - i` full neighbouring fibres is full. -/
theorem fibre_full {G : SimpleGraph V} {H : SimpleGraph W} {r : ℕ} {C : Set (V × W)}
    (hC : RClosed (G □ H) r C) {x : V} {i : ℕ} {U : Set W} (hU : Percolates H i U)
    (hsub : ∀ y, y ∈ U → (x, y) ∈ C)
    (hcount : r ≤ i + (G.neighborSet x ∩ {x' | ∀ y, (x', y) ∈ C}).ncard) : ∀ y, (x, y) ∈ C := by
  have hfull : {y | (x, y) ∈ C} = Set.univ := by
    apply Percolates.eq_univ_of_closed hU hsub
    intro y hy
    apply hC
    calc r ≤ i + (G.neighborSet x ∩ {x' | ∀ y, (x', y) ∈ C}).ncard := hcount
      _ ≤ (H.neighborSet y ∩ {y' | (x, y') ∈ C}).ncard + (G.neighborSet x ∩ {x' | (x', y) ∈ C}).ncard := by
          refine add_le_add hy (Set.ncard_le_ncard ?_)
          intro x' hx'
          exact ⟨hx'.1, hx'.2 y⟩
      _ = (G.neighborSet x ∩ {x' | (x', y) ∈ C}).ncard + (H.neighborSet y ∩ {y' | (x, y') ∈ C}).ncard :=
          add_comm _ _
      _ ≤ ((G □ H).neighborSet (x, y) ∩ C).ncard := boxProd_ncard_ge G H C x y
  intro y
  have hy : y ∈ {y | (x, y) ∈ C} := hfull ▸ Set.mem_univ y
  exact hy

/-- A set that lies in `r` neighbouring fibres of an `r`-closed set of `G □ H` lies in the fibre. -/
theorem fibre_promote {G : SimpleGraph V} {H : SimpleGraph W} {r : ℕ} {C : Set (V × W)}
    (hC : RClosed (G □ H) r C) {x : V} {U : Set W}
    (h : r ≤ (G.neighborSet x ∩ {x' | ∀ y, y ∈ U → (x', y) ∈ C}).ncard) : ∀ y, y ∈ U → (x, y) ∈ C := by
  intro y hy
  apply hC
  calc r ≤ (G.neighborSet x ∩ {x' | ∀ y, y ∈ U → (x', y) ∈ C}).ncard := h
    _ ≤ (G.neighborSet x ∩ {x' | (x', y) ∈ C}).ncard := by
        refine Set.ncard_le_ncard ?_
        intro x' hx'
        exact ⟨hx'.1, hx'.2 y hy⟩
    _ ≤ ((G □ H).neighborSet (x, y) ∩ C).ncard :=
        le_trans (Nat.le_add_right _ _) (boxProd_ncard_ge G H C x y)

/-- **The seeded lifting (general form of Lemma 2.2 of [P3]), for a box product of finite graphs.**
`ℓ` percolates on `G` in the `r`-process on labellings; `S i` percolates in `H` under the `i`-neighbour rule
for `i < r`, and `S` is monotone on `{0, …, r - 1}`. Let `A₀ ⊆ V(G) × V(H)` be such that
* (`hlow`) the fibre of `A₀` over every `x` of label `ℓ x < r` contains `S (ℓ x)`, and
* (`hseed`) every `r`-closed set of `G □ H` that contains `A₀` contains the whole fibre over every `x` of
  label at least `r`.
Then `A₀` percolates in `G □ H` under the `r`-neighbour rule. No bound on the labels is needed. -/
theorem lifting_seeded (G : SimpleGraph V) (H : SimpleGraph W) (r : ℕ) (ℓ : V → ℕ) (S : ℕ → Set W)
    (A₀ : Set (V × W))
    (hℓ : MetaPercolates G r ℓ)
    (hS : ∀ i, i < r → Percolates H i (S i))
    (hnest : ∀ i j, i ≤ j → j < r → S i ⊆ S j)
    (hlow : ∀ x, ℓ x < r → ∀ y, y ∈ S (ℓ x) → (x, y) ∈ A₀)
    (hseed : ∀ C, A₀ ⊆ C → RClosed (G □ H) r C → ∀ x, r ≤ ℓ x → ∀ y, (x, y) ∈ C) :
    Percolates (G □ H) r A₀ := by
  apply percolates_of_forall_closed
  intro C hA hC
  -- what the fibre over a vertex of label `i` must contain
  let T : ℕ → Set W := fun i => if r ≤ i then Set.univ else S i
  have Tmono : ∀ i j, i ≤ j → T i ⊆ T j := by
    intro i j hij
    by_cases hj : r ≤ j
    · simp only [T, if_pos hj]
      exact Set.subset_univ _
    · have hi : ¬ r ≤ i := fun h => hj (h.trans hij)
      simp only [T, if_neg hj, if_neg hi]
      exact hnest i j hij (not_le.1 hj)
  have hTr : T r = Set.univ := by simp [T]
  have init : ∀ x y, y ∈ T (ℓ x) → (x, y) ∈ C := by
    intro x y hy
    by_cases hx : r ≤ ℓ x
    · exact hseed C hA hC x hx y
    · simp only [T, if_neg hx] at hy
      exact hA (hlow x (not_le.1 hx) y hy)
  have hX := hℓ (fun j => {x | ∀ y, y ∈ T j → (x, y) ∈ C})
    (fun v j hj y hy => init v y (Tmono j _ hj hy))
    ⟨fun i j hij x hx y hy => hx y (Tmono i j hij hy), fun j x h => fibre_promote hC h, by
      intro i x hx hcount
      have hfull : ∀ y, (x, y) ∈ C := by
        by_cases hi : r ≤ i
        · have hTi : T i = Set.univ := by simp only [T, if_pos hi]
          exact fun y => hx y (hTi ▸ Set.mem_univ y)
        · have hTi : T i = S i := by simp only [T, if_neg hi]
          refine fibre_full hC (hS i (not_le.1 hi)) (fun y hy => hx y (hTi ▸ hy)) (le_trans hcount ?_)
          refine Nat.add_le_add_left (Set.ncard_le_ncard ?_) _
          intro x' hx'
          have hx2 : ∀ y, y ∈ T r → (x', y) ∈ C := hx'.2
          exact ⟨hx'.1, fun y => hx2 y (hTr ▸ Set.mem_univ y)⟩
      exact fun y _ => hfull y⟩
  apply Set.eq_univ_of_forall
  rintro ⟨x, y⟩
  have hx : x ∈ {x | ∀ y, y ∈ T r → (x, y) ∈ C} := hX ▸ Set.mem_univ x
  exact hx y (hTr ▸ Set.mem_univ y)

/-- **Lemma 2.2 of [P3], for a box product of finite graphs.** `ℓ` a percolating labelling of `G` with
labels at most `r`; `S i` percolates in `H` under the `i`-neighbour rule for `i ≤ r`; `S` is monotone
on `{0, …, r - 1}`. Then the set that has `S (ℓ x)` in the fibre over `x` percolates in `G □ H` under the
`r`-neighbour rule. (Take `S 0 = ∅` for the paper's statement.) -/
theorem lifting_boxProd (G : SimpleGraph V) (H : SimpleGraph W) (r : ℕ) (ℓ : V → ℕ) (S : ℕ → Set W)
    (hℓ : MetaPercolates G r ℓ) (hr : ∀ x, ℓ x ≤ r)
    (hS : ∀ i, i ≤ r → Percolates H i (S i))
    (hnest : ∀ i j, i ≤ j → j < r → S i ⊆ S j) :
    Percolates (G □ H) r {p : V × W | p.2 ∈ S (ℓ p.1)} := by
  refine lifting_seeded G H r ℓ S _ hℓ (fun i hi => hS i (le_of_lt hi)) hnest (fun x _ y hy => hy) ?_
  intro C hA hC x hx y
  have hxr : ℓ x = r := le_antisymm (hr x) hx
  refine fibre_full hC (hS r le_rfl) (fun y hy => hA ?_) (Nat.le_add_right _ _) y
  show y ∈ S (ℓ x)
  rw [hxr]
  exact hy

/-- The cardinality of the lifted set: at most `∑_{i=1}^{r} |ℓ⁻¹(i)| · |S i|` when `S 0 = ∅`. -/
theorem lifted_ncard_le (r : ℕ) (ℓ : V → ℕ) (S : ℕ → Set W) (hr : ∀ x, ℓ x ≤ r) (h0 : S 0 = ∅) :
    {p : V × W | p.2 ∈ S (ℓ p.1)}.ncard ≤ ∑ i ∈ Finset.Icc 1 r, {x | ℓ x = i}.ncard * (S i).ncard := by
  have hsub : {p : V × W | p.2 ∈ S (ℓ p.1)} ⊆ ⋃ i : Finset.Icc 1 r, {x | ℓ x = (i : ℕ)} ×ˢ S i := by
    rintro ⟨x, y⟩ hp
    have hp' : y ∈ S (ℓ x) := hp
    have h1 : 1 ≤ ℓ x := by
      rcases Nat.eq_zero_or_pos (ℓ x) with h | h
      · rw [h, h0] at hp'
        exact absurd hp' (Set.notMem_empty y)
      · exact h
    exact Set.mem_iUnion.2 ⟨⟨ℓ x, Finset.mem_Icc.2 ⟨h1, hr x⟩⟩, rfl, hp'⟩
  refine le_trans (Set.ncard_le_ncard hsub) (le_trans (Set.ncard_iUnion_le_of_fintype _) ?_)
  rw [← Finset.sum_coe_sort (Finset.Icc 1 r) (fun i => {x | ℓ x = i}.ncard * (S i).ncard)]
  exact Finset.sum_le_sum (fun i _ => le_of_eq Set.ncard_prod)

theorem hypercube_adj {d : ℕ} {u v : Fin d → Bool} : (hypercube d).Adj u v ↔ DiffOne u v := by
  unfold hypercube
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | ⟨i, hi, hj⟩⟩
    · exact h
    · exact ⟨i, fun h => hi h.symm, fun j hj' => (hj j hj').symm⟩
  · rintro ⟨i, hi, hj⟩
    exact ⟨fun h => hi (h ▸ rfl), Or.inl ⟨i, hi, hj⟩⟩

theorem diffOne_append {k n : ℕ} (x x' : Fin k → Bool) (y y' : Fin n → Bool) :
    DiffOne (Fin.append x y) (Fin.append x' y') ↔ (DiffOne x x' ∧ y = y') ∨ (DiffOne y y' ∧ x = x') := by
  constructor
  · rintro ⟨i, hi, hj⟩
    induction i using Fin.addCases with
    | left i =>
      left
      refine ⟨⟨i, by simpa using hi, fun j hji => ?_⟩, ?_⟩
      · have := hj (Fin.castAdd n j) (fun h => hji (Fin.castAdd_injective k n h))
        simpa using this
      · funext j
        have := hj (Fin.natAdd k j) (by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega)
        simpa using this
    | right i =>
      right
      refine ⟨⟨i, by simpa using hi, fun j hji => ?_⟩, ?_⟩
      · have := hj (Fin.natAdd k j) (fun h => hji (Fin.natAdd_injective n k h))
        simpa using this
      · funext j
        have := hj (Fin.castAdd n j) (by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega)
        simpa using this
  · rintro (⟨⟨i, hi, hj⟩, rfl⟩ | ⟨⟨i, hi, hj⟩, rfl⟩)
    · refine ⟨Fin.castAdd n i, by simpa using hi, fun j hji => ?_⟩
      induction j using Fin.addCases with
      | left j =>
        have : j ≠ i := fun h => hji (h ▸ rfl)
        simpa using hj j this
      | right j => simp
    · refine ⟨Fin.natAdd k i, by simpa using hi, fun j hji => ?_⟩
      induction j using Fin.addCases with
      | left j => simp
      | right j =>
        have : j ≠ i := fun h => hji (h ▸ rfl)
        simpa using hj j this

/-- `Q_k □ Q_n ≃ Q_{k+n}`: the first `k` coordinates come from the first factor. -/
def cubeIso (k n : ℕ) : (hypercube k).boxProd (hypercube n) ≃g hypercube (k + n) where
  toEquiv := Fin.appendEquiv k n
  map_rel_iff' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩
    show (hypercube (k + n)).Adj (Fin.append x y) (Fin.append x' y') ↔ _
    rw [hypercube_adj, diffOne_append, SimpleGraph.boxProd_adj, hypercube_adj, hypercube_adj]

/-- The first `k` coordinates of a vertex of `Q_{k+n}`. -/
def headPart (k n : ℕ) (v : Fin (k + n) → Bool) : Fin k → Bool := fun i => v (Fin.castAdd n i)

/-- The last `n` coordinates of a vertex of `Q_{k+n}`. -/
def tailPart (k n : ℕ) (v : Fin (k + n) → Bool) : Fin n → Bool := fun i => v (Fin.natAdd k i)

/-- The set `A₀` of Lemma 2.2 of [P3]: over each vertex `x` of `Q_k` of label `i ≥ 1` a copy of `S i`. -/
def liftSet (k n : ℕ) (ℓ : (Fin k → Bool) → ℕ) (S : ℕ → Set (Fin n → Bool)) : Set (Fin (k + n) → Bool) :=
  {v | 1 ≤ ℓ (headPart k n v) ∧ tailPart k n v ∈ S (ℓ (headPart k n v))}

theorem liftSet_eq_image (k n : ℕ) (ℓ : (Fin k → Bool) → ℕ) (S : ℕ → Set (Fin n → Bool)) :
    liftSet k n ℓ S = cubeIso k n ''
      {p : (Fin k → Bool) × (Fin n → Bool) | p.2 ∈ (fun i => if i = 0 then ∅ else S i) (ℓ p.1)} := by
  ext v
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(headPart k n v, tailPart k n v), ?_, (Fin.appendEquiv k n).apply_symm_apply v⟩
    show tailPart k n v ∈ (if ℓ (headPart k n v) = 0 then ∅ else S (ℓ (headPart k n v)))
    rw [if_neg (by omega)]
    exact h2
  · rintro ⟨⟨x, y⟩, hp, rfl⟩
    have hx : headPart k n (cubeIso k n (x, y)) = x := by
      funext i
      show Fin.append x y (Fin.castAdd n i) = x i
      simp
    have hy : tailPart k n (cubeIso k n (x, y)) = y := by
      funext i
      show Fin.append x y (Fin.natAdd k i) = y i
      simp
    have hp' : y ∈ (if ℓ x = 0 then ∅ else S (ℓ x)) := hp
    show 1 ≤ ℓ (headPart k n _) ∧ tailPart k n _ ∈ S (ℓ (headPart k n _))
    rw [hx, hy]
    by_cases h0 : ℓ x = 0
    · rw [if_pos h0] at hp'
      exact absurd hp' (Set.notMem_empty y)
    · rw [if_neg h0] at hp'
      exact ⟨Nat.one_le_iff_ne_zero.2 h0, hp'⟩

/-- **Lemma 2.2 of [P3] for `hypercube` and `Percolates`.**
`ℓ` a labelling of `Q_k` with labels in `{0, …, r}` that percolates in the `r`-process on labellings;
`S 1 ⊆ … ⊆ S (r - 1)` and `S r` subsets of `Q_n`, `S i` percolating under the `i`-neighbour rule.
Then `A₀ = ⋃_i ⋃_{x : ℓ x = i} (x, S i)` percolates in `Q_{k+n}` under the `r`-neighbour rule.
(The paper's hypotheses `r ≥ 2`, `k ≥ 1`, `d ≥ r + k` are not needed.) -/
theorem lemma_2_2 (r k n : ℕ) (ℓ : (Fin k → Bool) → ℕ) (S : ℕ → Set (Fin n → Bool))
    (hℓ : MetaPercolates (hypercube k) r ℓ) (hr : ∀ x, ℓ x ≤ r)
    (hS : ∀ i, 1 ≤ i → i ≤ r → Percolates (hypercube n) i (S i))
    (hnest : ∀ i j, 1 ≤ i → i ≤ j → j < r → S i ⊆ S j) :
    Percolates (hypercube (k + n)) r (liftSet k n ℓ S) := by
  rw [liftSet_eq_image]
  apply Percolates.map_iso
  refine lifting_boxProd (hypercube k) (hypercube n) r ℓ (fun i => if i = 0 then ∅ else S i) hℓ hr ?_ ?_
  · intro i hi
    by_cases h0 : i = 0
    · subst h0
      exact percolates_zero _ _
    · simp only [if_neg h0]
      exact hS i (Nat.one_le_iff_ne_zero.2 h0) hi
  · intro i j hij hj
    by_cases h0 : i = 0
    · simp [h0]
    · have hj0 : j ≠ 0 := by omega
      simp only [if_neg h0, if_neg hj0]
      exact hnest i j (Nat.one_le_iff_ne_zero.2 h0) hij hj

/-- The size of the set of Lemma 2.2 of [P3]: `|A₀| ≤ ∑_{i=1}^{r} |ℓ⁻¹(i)| · |S i|`. -/
theorem liftSet_ncard_le (r k n : ℕ) (ℓ : (Fin k → Bool) → ℕ) (S : ℕ → Set (Fin n → Bool))
    (hr : ∀ x, ℓ x ≤ r) :
    (liftSet k n ℓ S).ncard ≤ ∑ i ∈ Finset.Icc 1 r, {x | ℓ x = i}.ncard * (S i).ncard := by
  rw [liftSet_eq_image, Set.ncard_image_of_injective _ (cubeIso k n).injective]
  refine le_trans (lifted_ncard_le r ℓ (fun i => if i = 0 then ∅ else S i) hr (by simp)) ?_
  refine Finset.sum_le_sum (fun i hi => ?_)
  have h0 : i ≠ 0 := by
    have := (Finset.mem_Icc.1 hi).1
    omega
  simp only [if_neg h0]
  exact le_rfl

/-- The lifted set grows with the labelling and with the sets. -/
theorem liftSet_mono (k n : ℕ) (ℓ ℓ' : (Fin k → Bool) → ℕ) (S S' : ℕ → Set (Fin n → Bool))
    (h : ∀ x, 1 ≤ ℓ x → 1 ≤ ℓ' x ∧ S (ℓ x) ⊆ S' (ℓ' x)) : liftSet k n ℓ S ⊆ liftSet k n ℓ' S' := by
  rintro v ⟨h1, h2⟩
  exact ⟨(h _ h1).1, (h _ h1).2 h2⟩

/-- Cardinality of a lifted set whose labels are restricted to a finite set `I` of labels. -/
theorem lifted_ncard_le_finset (I : Finset ℕ) (ℓ : V → ℕ) (S : ℕ → Set W) :
    {p : V × W | ℓ p.1 ∈ I ∧ p.2 ∈ S (ℓ p.1)}.ncard ≤ ∑ i ∈ I, {x | ℓ x = i}.ncard * (S i).ncard := by
  have hsub : {p : V × W | ℓ p.1 ∈ I ∧ p.2 ∈ S (ℓ p.1)} ⊆ ⋃ i : I, {x | ℓ x = (i : ℕ)} ×ˢ S i := by
    rintro ⟨x, y⟩ ⟨h1, h2⟩
    exact Set.mem_iUnion.2 ⟨⟨ℓ x, h1⟩, rfl, h2⟩
  refine le_trans (Set.ncard_le_ncard hsub) (le_trans (Set.ncard_iUnion_le_of_fintype _) ?_)
  rw [← Finset.sum_coe_sort I (fun i => {x | ℓ x = i}.ncard * (S i).ncard)]
  exact Finset.sum_le_sum (fun i _ => le_of_eq Set.ncard_prod)

/-- If `A` percolates in `G` and `f` is an injective map that preserves adjacency into `G'`, then every
`r`-closed set of `G'` that contains `f '' A` contains the whole image of `f`. -/
theorem Percolates.mem_of_closed_of_hom {G : SimpleGraph V} {G' : SimpleGraph W} (f : V → W)
    (hinj : Function.Injective f) (hadj : ∀ u v, G.Adj u v → G'.Adj (f u) (f v)) {r : ℕ} {A : Set V}
    (h : Percolates G r A) {C : Set W} (hA : f '' A ⊆ C) (hC : RClosed G' r C) (v : V) : f v ∈ C := by
  have hpre : (f ⁻¹' C) = Set.univ := by
    apply Percolates.eq_univ_of_closed h
    · intro a ha
      exact hA ⟨a, ha, rfl⟩
    · intro u hu
      apply hC
      refine le_trans hu ?_
      rw [← Set.ncard_image_of_injective _ hinj]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨w, ⟨hw, hwC⟩, rfl⟩
      exact ⟨hadj u w hw, hwC⟩
  have hv : v ∈ f ⁻¹' C := hpre ▸ Set.mem_univ v
  exact hv

theorem append_head_tail (k n : ℕ) (v : Fin (k + n) → Bool) :
    Fin.append (headPart k n v) (tailPart k n v) = v :=
  (Fin.appendEquiv k n).apply_symm_apply v

theorem headPart_append (k n : ℕ) (x : Fin k → Bool) (y : Fin n → Bool) :
    headPart k n (Fin.append x y) = x := by
  funext i
  simp [headPart]

theorem tailPart_append (k n : ℕ) (x : Fin k → Bool) (y : Fin n → Bool) :
    tailPart k n (Fin.append x y) = y := by
  funext i
  simp [tailPart]

theorem liftSet_eq_image' (k n : ℕ) (ℓ : (Fin k → Bool) → ℕ) (S : ℕ → Set (Fin n → Bool)) :
    liftSet k n ℓ S = cubeIso k n ''
      {p : (Fin k → Bool) × (Fin n → Bool) | 1 ≤ ℓ p.1 ∧ p.2 ∈ S (ℓ p.1)} := by
  ext v
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(headPart k n v, tailPart k n v), ⟨h1, h2⟩, append_head_tail k n v⟩
  · rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, rfl⟩
    show 1 ≤ ℓ (headPart k n (Fin.append x y)) ∧
      tailPart k n (Fin.append x y) ∈ S (ℓ (headPart k n (Fin.append x y)))
    rw [headPart_append, tailPart_append]
    exact ⟨h1, h2⟩

/-- The vertex `(a, y)` of `Q_j □ Q_n = Q_{j+n}` as the vertex `((a, 0), y)` of `Q_{j+k} □ Q_n`. -/
def seedProd (j k n : ℕ) (v : Fin (j + n) → Bool) : (Fin (j + k) → Bool) × (Fin n → Bool) :=
  (Fin.append (headPart j n v) (fun _ => false), tailPart j n v)

/-- The coordinate embedding `Q_{j+n} → Q_{j+k+n}`: coordinates `0 … j-1` stay, `k` zero coordinates are
inserted after them, the last `n` coordinates stay last. -/
def seedEmb (j k n : ℕ) (v : Fin (j + n) → Bool) : Fin (j + k + n) → Bool :=
  Fin.append (Fin.append (headPart j n v) (fun _ => false)) (tailPart j n v)

theorem seedProd_injective (j k n : ℕ) : Function.Injective (seedProd j k n) := by
  intro v v' h
  have h1 : headPart j n v = headPart j n v' := by
    have h' := congrArg (fun p : (Fin (j + k) → Bool) × (Fin n → Bool) => headPart j k p.1) h
    simpa [seedProd, headPart_append] using h'
  have h2 : tailPart j n v = tailPart j n v' := congrArg Prod.snd h
  rw [← append_head_tail j n v, ← append_head_tail j n v', h1, h2]

theorem seedProd_adj (j k n : ℕ) {v v' : Fin (j + n) → Bool} (h : (hypercube (j + n)).Adj v v') :
    ((hypercube (j + k)).boxProd (hypercube n)).Adj (seedProd j k n v) (seedProd j k n v') := by
  rw [hypercube_adj] at h
  have key : DiffOne (Fin.append (headPart j n v) (tailPart j n v))
      (Fin.append (headPart j n v') (tailPart j n v')) := by
    rw [append_head_tail, append_head_tail]
    exact h
  rw [diffOne_append] at key
  rw [SimpleGraph.boxProd_adj]
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨?_, h2⟩
    show (hypercube (j + k)).Adj (Fin.append (headPart j n v) (fun _ => false))
      (Fin.append (headPart j n v') (fun _ => false))
    rw [hypercube_adj, diffOne_append]
    exact Or.inl ⟨h1, rfl⟩
  · right
    refine ⟨hypercube_adj.2 h1, ?_⟩
    show Fin.append (headPart j n v) (fun _ => false) = Fin.append (headPart j n v') (fun _ => false)
    rw [h2]

/-- The face-seeded set in `Q_{j+k+n}`: the copy of `A' ⊆ Q_{j+n}` in the subcube over the face
`Φ = {x ∈ Q_{j+k} : the last k coordinates of x are 0}`, and over each vertex `x` of `Q_{j+k}` of label
`1 ≤ ℓ x < r` a copy of `S (ℓ x)`. -/
def seedSet (r j k n : ℕ) (ℓ : (Fin (j + k) → Bool) → ℕ) (A' : Set (Fin (j + n) → Bool))
    (S : ℕ → Set (Fin n → Bool)) : Set (Fin (j + k + n) → Bool) :=
  seedEmb j k n '' A' ∪ liftSet (j + k) n ℓ (fun i => if i < r then S i else ∅)

/-- **The lifting lemma with a face as seed, for `hypercube` and `Percolates`.** `ℓ` a labelling of `Q_{j+k}`
that percolates in the `r`-process on labellings and has label `≥ r` only on the face `Φ` where the last
`k` coordinates are `0`; `A'` percolates in `Q_{j+n}` under the `r`-neighbour rule; `S 1 ⊆ … ⊆ S (r-1)`
subsets of `Q_n`, `S i` percolating under the `i`-neighbour rule. Then `seedSet` percolates in `Q_{j+k+n}`
under the `r`-neighbour rule. For `j = 0` this is Lemma 2.2 of [P3] with one vertex of label `r`. -/
theorem seeded_lemma (r j k n : ℕ) (ℓ : (Fin (j + k) → Bool) → ℕ) (A' : Set (Fin (j + n) → Bool))
    (S : ℕ → Set (Fin n → Bool))
    (hℓ : MetaPercolates (hypercube (j + k)) r ℓ)
    (hface : ∀ x, r ≤ ℓ x → tailPart j k x = fun _ => false)
    (hA' : Percolates (hypercube (j + n)) r A')
    (hS : ∀ i, 1 ≤ i → i < r → Percolates (hypercube n) i (S i))
    (hnest : ∀ i i', 1 ≤ i → i ≤ i' → i' < r → S i ⊆ S i') :
    Percolates (hypercube (j + k + n)) r (seedSet r j k n ℓ A' S) := by
  have himg : seedSet r j k n ℓ A' S = cubeIso (j + k) n '' (seedProd j k n '' A' ∪
      {p : (Fin (j + k) → Bool) × (Fin n → Bool) |
        1 ≤ ℓ p.1 ∧ p.2 ∈ (fun i => if i < r then S i else ∅) (ℓ p.1)}) := by
    have h2 := liftSet_eq_image' (j + k) n ℓ (fun i => if i < r then S i else ∅)
    unfold seedSet
    rw [h2, Set.image_union, Set.image_image]
    rfl
  rw [himg]
  apply Percolates.map_iso
  refine lifting_seeded (hypercube (j + k)) (hypercube n) r ℓ (fun i => if i = 0 then ∅ else S i) _
    hℓ ?_ ?_ ?_ ?_
  · intro i hi
    by_cases h0 : i = 0
    · subst h0
      exact percolates_zero _ _
    · simp only [if_neg h0]
      exact hS i (Nat.one_le_iff_ne_zero.2 h0) hi
  · intro i i' hii' hi'
    by_cases h0 : i = 0
    · simp [h0]
    · have hi0 : i' ≠ 0 := by omega
      simp only [if_neg h0, if_neg hi0]
      exact hnest i i' (Nat.one_le_iff_ne_zero.2 h0) hii' hi'
  · intro x hx y hy
    right
    have h0 : ℓ x ≠ 0 := by
      intro h0
      simp only [h0, if_true] at hy
      exact hy
    simp only [if_neg h0] at hy
    show 1 ≤ ℓ x ∧ y ∈ (if ℓ x < r then S (ℓ x) else ∅)
    rw [if_pos hx]
    exact ⟨Nat.one_le_iff_ne_zero.2 h0, hy⟩
  · intro C hA hC x hx y
    have hmem := Percolates.mem_of_closed_of_hom (seedProd j k n) (seedProd_injective j k n)
      (fun u v h => seedProd_adj j k n h) hA' (C := C) (fun p hp => hA (Or.inl hp)) hC
      (Fin.append (headPart j k x) y)
    have hx' : Fin.append (headPart j k x) (fun _ => false) = x := by
      have h := append_head_tail j k x
      rw [hface x hx] at h
      exact h
    have hxy : seedProd j k n (Fin.append (headPart j k x) y) = (x, y) := by
      unfold seedProd
      rw [headPart_append, tailPart_append, hx']
    rw [hxy] at hmem
    exact hmem

/-- The size of the face-seeded set: `|A'| + ∑_{i=1}^{r-1} |ℓ⁻¹(i)| · |S i|` at most. -/
theorem seedSet_ncard_le (r j k n : ℕ) (ℓ : (Fin (j + k) → Bool) → ℕ) (A' : Set (Fin (j + n) → Bool))
    (S : ℕ → Set (Fin n → Bool)) :
    (seedSet r j k n ℓ A' S).ncard ≤
      A'.ncard + ∑ i ∈ Finset.Ico 1 r, {x | ℓ x = i}.ncard * (S i).ncard := by
  refine le_trans (Set.ncard_union_le _ _) (add_le_add (Set.ncard_image_le (Set.toFinite _)) ?_)
  rw [liftSet_eq_image', Set.ncard_image_of_injective _ (cubeIso (j + k) n).injective]
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
    (lifted_ncard_le_finset (Finset.Ico 1 r) ℓ S)
  rintro ⟨x, y⟩ ⟨h1, h2⟩
  have h2' : y ∈ (if ℓ x < r then S (ℓ x) else ∅) := h2
  by_cases hx : ℓ x < r
  · rw [if_pos hx] at h2'
    exact ⟨Finset.mem_Ico.2 ⟨h1, hx⟩, h2'⟩
  · rw [if_neg hx] at h2'
    exact absurd h2' (Set.notMem_empty y)

end OMA.Boot

/-! ## Part 5. A bit model of the process on labellings and its soundness; the labellings, checked by the kernel -/

namespace MetaBit

open BitCube OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube OMA.Boot

/-! #### The model (definitions only; everything here is evaluated by the kernel) -/

/-- `⋁ (X_i &&& c_i)` over two lists in parallel. -/
def compl : List ℕ → List ℕ → ℕ
  | X :: Xs, c :: cs => (X &&& c) ||| compl Xs cs
  | _, _ => 0

/-- One round on the layers `[X_1, …, X_r]`. `thresholds d r top = [c_1, …, c_r]`, `c_j` = at least `j`
neighbours in the top layer; Completion pairs `X_i` (`X_0` = everything) with `c_{r-i}`. -/
def round (d r : ℕ) (Xs : List ℕ) : List ℕ :=
  let top := Xs.getLastD 0
  let top' := top ||| compl (full d :: Xs) (thresholds d r top).reverse
  Xs.map (fun X => X ||| top' ||| atLeast d r X)

def iter (d r : ℕ) : ℕ → List ℕ → List ℕ
  | 0, Xs => Xs
  | n + 1, Xs => iter d r n (round d r Xs)

/-- The layers of the labelling `Ls = [L_1, …, L_r]`: layer `j` = codes of label at least `j`. -/
def layers : List (List ℕ) → List ℕ
  | [] => []
  | L :: Ls => (maskOf L ||| (layers Ls).headD 0) :: layers Ls

/-- `true` iff `Ls` has `r` entries and after `fuel` rounds the top layer is the whole cube. -/
def checkLab (d r fuel : ℕ) (Ls : List (List ℕ)) : Bool :=
  (Ls.length == r) && ((iter d r fuel (layers Ls)).getLastD 0 == full d)

/-- The same check from an arbitrary initial state `Xs = [X_1, …, X_r]` (general in the initial layers). -/
def checkState (d r fuel : ℕ) (Xs : List ℕ) : Bool :=
  (Xs.length == r) && ((iter d r fuel Xs).getLastD 0 == full d)

/-- The label of the code `c`: the largest `i` with `c ∈ L_i`, and `0` if there is none. -/
def labelCode : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | L :: Ls, c => if labelCode Ls c = 0 then (if c ∈ L then 1 else 0) else labelCode Ls c + 1

/-- The labelling of `Q_d` given by `Ls`. -/
def labelOf (d : ℕ) (Ls : List (List ℕ)) (u : Fin d → Bool) : ℕ := labelCode Ls (code u)

/-! #### The labelling coded by `Ls` -/

theorem labelCode_le (c : ℕ) : ∀ Ls : List (List ℕ), labelCode Ls c ≤ Ls.length := by
  intro Ls
  induction Ls with
  | nil => exact le_rfl
  | cons L Ls ih =>
    have h2 : (L :: Ls).length = Ls.length + 1 := rfl
    unfold labelCode
    split
    · split <;> omega
    · omega

/-- A code of label `i + 1` is listed in `L_{i+1} = Ls[i]`. -/
theorem mem_of_labelCode_eq (c : ℕ) : ∀ (Ls : List (List ℕ)) (i : ℕ), labelCode Ls c = i + 1 →
    c ∈ Ls.getD i [] := by
  intro Ls
  induction Ls with
  | nil =>
    intro i h
    have h0 : labelCode [] c = 0 := rfl
    omega
  | cons L Ls ih =>
    intro i h
    unfold labelCode at h
    split at h
    · split at h
      · rename_i hc
        have hi : i = 0 := by omega
        subst hi
        simpa using hc
      · omega
    · cases i with
      | zero => omega
      | succ i =>
        have h1 : labelCode Ls c = i + 1 := by omega
        simpa using ih i h1

/-- A code listed in `Ls[q]` has label at least `q + 1`. -/
theorem le_labelCode (c : ℕ) : ∀ (Ls : List (List ℕ)) (q : ℕ) (L : List ℕ), Ls[q]? = some L → c ∈ L →
    q + 1 ≤ labelCode Ls c := by
  intro Ls
  induction Ls with
  | nil =>
    intro q L hq _
    simp at hq
  | cons L0 Ls ih =>
    intro q L hq hc
    unfold labelCode
    cases q with
    | zero =>
      have h0 : L0 = L := by simpa using hq
      subst h0
      split
      · omega
      · omega
    | succ q =>
      have hq' : Ls[q]? = some L := by simpa using hq
      have h1 := ih q L hq' hc
      split
      · omega
      · omega

/-- A code of positive label is listed somewhere. -/
theorem mem_flatten_of_labelCode (c : ℕ) (Ls : List (List ℕ)) (h : labelCode Ls c ≠ 0) :
    c ∈ Ls.flatten := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h
  have h1 := mem_of_labelCode_eq c Ls i hi
  rw [List.mem_flatten]
  refine ⟨Ls.getD i [], ?_, h1⟩
  rw [List.getD_eq_getElem?_getD] at h1 ⊢
  cases hL : Ls[i]? with
  | none =>
    rw [hL] at h1
    simp at h1
  | some L =>
    simpa using List.mem_of_getElem? hL

theorem labelOf_le (d : ℕ) (Ls : List (List ℕ)) (u : Fin d → Bool) : labelOf d Ls u ≤ Ls.length :=
  labelCode_le (code u) Ls

/-- **The count lemma**: at most `|L_{i+1}|` vertices have label `i + 1`. -/
theorem labelOf_ncard_le (d : ℕ) (Ls : List (List ℕ)) (i : ℕ) :
    {u : Fin d → Bool | labelOf d Ls u = i + 1}.ncard ≤ (Ls.getD i []).length := by
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (setOf_ncard_le d (Ls.getD i []))
  intro u hu
  exact mem_of_labelCode_eq (code u) Ls i hu

/-- Comparison of two labellings, decided on the listed codes. -/
theorem labelOf_le_labelOf {d : ℕ} {Ls Ls' : List (List ℕ)}
    (h : Ls.flatten.all (fun c => decide (labelCode Ls c ≤ labelCode Ls' c)) = true) (u : Fin d → Bool) :
    labelOf d Ls u ≤ labelOf d Ls' u := by
  by_cases h0 : labelCode Ls (code u) = 0
  · show labelCode Ls (code u) ≤ _
    rw [h0]
    exact Nat.zero_le _
  · have hmem := mem_flatten_of_labelCode (code u) Ls h0
    rw [List.all_eq_true] at h
    exact of_decide_eq_true (h _ hmem)

/-- For the face-seeded lifting: if every code of the top label is below `2 ^ j`, the vertices of label
`≥ r` lie on the face where the last `k` coordinates vanish. (`1 ≤ r` is needed: for `r = 0` every vertex
has label `≥ r`.) -/
theorem labelOf_face {j k r : ℕ} {Ls : List (List ℕ)} (hr : 1 ≤ r) (hlen : Ls.length = r)
    (h : (Ls.getD (r - 1) []).all (fun c => decide (c < 2 ^ j)) = true) :
    ∀ x : Fin (j + k) → Bool, r ≤ labelOf (j + k) Ls x → tailPart j k x = fun _ => false := by
  intro x hx
  have h1 : labelCode Ls (code x) = (r - 1) + 1 := by
    have := labelCode_le (code x) Ls
    have hx' : r ≤ labelCode Ls (code x) := hx
    omega
  have hmem := mem_of_labelCode_eq (code x) Ls (r - 1) h1
  rw [List.all_eq_true] at h
  have hlt : code x < 2 ^ j := of_decide_eq_true (h _ hmem)
  funext i
  show x (Fin.natAdd j i) = false
  rw [← code_testBit_fin x (Fin.natAdd j i)]
  apply Nat.testBit_lt_two_pow
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by simp))

/-! #### Soundness: bit lemmas -/

theorem compl_testBit (x : ℕ) : ∀ (Zs cs : List ℕ), (compl Zs cs).testBit x = true →
    ∃ p Z c : ℕ, Zs[p]? = some Z ∧ cs[p]? = some c ∧ Z.testBit x = true ∧ c.testBit x = true := by
  intro Zs
  induction Zs with
  | nil =>
    intro cs h
    simp [compl] at h
  | cons Z Zs ih =>
    intro cs h
    cases cs with
    | nil => simp [compl] at h
    | cons c cs =>
      have h' : ((Z &&& c) ||| compl Zs cs).testBit x = true := h
      rw [Nat.testBit_or, Nat.testBit_and] at h'
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
      rcases h' with ⟨h1, h2⟩ | h'
      · exact ⟨0, Z, c, rfl, rfl, h1, h2⟩
      · obtain ⟨p, Z', c', hZ, hc, h1, h2⟩ := ih cs h'
        exact ⟨p + 1, Z', c', by simpa using hZ, by simpa using hc, h1, h2⟩

/-- A set bit of the last entry of a list (default `0`) is a set bit of the entry `length - 1`. -/
theorem getLastD_testBit (Xs : List ℕ) (x : ℕ) (h : (Xs.getLastD 0).testBit x = true) :
    ∃ Z, Xs[Xs.length - 1]? = some Z ∧ Z.testBit x = true := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?] at h
  cases hZ : Xs[Xs.length - 1]? with
  | none =>
    rw [hZ] at h
    simp at h
  | some Z =>
    rw [hZ] at h
    exact ⟨Z, rfl, by simpa using h⟩

theorem upd_length (n : ℕ) : ∀ (cs : List ℕ) (p : ℕ), (upd n p cs).length = cs.length := by
  intro cs
  induction cs with
  | nil =>
    intro p
    rfl
  | cons c cs ih =>
    intro p
    show ((c ||| (p &&& n)) :: upd n c cs).length = (c :: cs).length
    rw [List.length_cons, List.length_cons, ih]

theorem countList_length (d A : ℕ) : ∀ (i : ℕ) (cs : List ℕ), (countList d A i cs).length = cs.length := by
  intro i
  induction i with
  | zero =>
    intro cs
    rfl
  | succ i ih =>
    intro cs
    show (countList d A i (upd (nb d i A) (nb d i A) cs)).length = cs.length
    rw [ih, upd_length]

theorem thresholds_length (d r A : ℕ) : (thresholds d r A).length = r := by
  unfold thresholds
  rw [countList_length, List.length_replicate]

/-! #### Soundness: the process -/

/-- The invariant: the state has `r` layers and layer `p + 1` lies in `X (p + 1)`. -/
def Inv (d r : ℕ) (X : ℕ → Set (Fin d → Bool)) (Xs : List ℕ) : Prop :=
  Xs.length = r ∧
    ∀ (p Z : ℕ), Xs[p]? = some Z → ∀ v : Fin d → Bool, Z.testBit (code v) = true → v ∈ X (p + 1)

/-- Under the invariant the top layer lies in `X r`. -/
theorem Inv.top {d r : ℕ} {X : ℕ → Set (Fin d → Bool)} {Xs : List ℕ} (hZ : Inv d r X Xs)
    (v : Fin d → Bool) (h : (Xs.getLastD 0).testBit (code v) = true) : v ∈ X r := by
  obtain ⟨Z, hZ1, hZ2⟩ := getLastD_testBit Xs (code v) h
  have hlt : Xs.length - 1 < Xs.length := (List.getElem?_eq_some_iff.1 hZ1).1
  have h1 := hZ.2 _ Z hZ1 v hZ2
  have h2 : Xs.length - 1 + 1 = r := by
    have := hZ.1
    omega
  rw [h2] at h1
  exact h1

theorem round_sound {d r : ℕ} {X : ℕ → Set (Fin d → Bool)} (hX : MetaClosed (hypercube d) r X)
    {Xs : List ℕ} (hZ : Inv d r X Xs) : Inv d r X (round d r Xs) := by
  obtain ⟨hanti, hprom, hcomp⟩ := hX
  have hround : round d r Xs = Xs.map (fun Y => Y ||| (Xs.getLastD 0 |||
      compl (full d :: Xs) (thresholds d r (Xs.getLastD 0)).reverse) ||| atLeast d r Y) := rfl
  have hTop : decode d (Xs.getLastD 0) ⊆ X r := fun w hw => hZ.top w hw
  have hcard : ∀ v : Fin d → Bool, ((hypercube d).neighborSet v ∩ decode d (Xs.getLastD 0)).ncard ≤
      ((hypercube d).neighborSet v ∩ X r).ncard := fun v =>
    Set.ncard_le_ncard (Set.inter_subset_inter_right _ hTop) (Set.toFinite _)
  -- the new top layer lies in `X r`
  have hTop' : ∀ v : Fin d → Bool, (Xs.getLastD 0 |||
      compl (full d :: Xs) (thresholds d r (Xs.getLastD 0)).reverse).testBit (code v) = true →
      v ∈ X r := by
    intro v hv
    rw [Nat.testBit_or, Bool.or_eq_true] at hv
    rcases hv with h | h
    · exact hTop h
    · obtain ⟨q, Z, c, hq, hc, h1, h2⟩ := compl_testBit (code v) _ _ h
      have hqr : q < r := by
        have := (List.getElem?_eq_some_iff.1 hc).1
        rw [List.length_reverse, thresholds_length] at this
        exact this
      rw [List.getElem?_reverse (by rw [thresholds_length]; exact hqr), thresholds_length] at hc
      have hcnt := thresholds_sound d r (Xs.getLastD 0) v _ c hc h2
      have hle := hcard v
      cases q with
      | zero => exact hprom r v (by omega)
      | succ q =>
        have hq' : Xs[q]? = some Z := by simpa using hq
        exact hcomp (q + 1) v (hZ.2 q Z hq' v h1) (by omega)
  refine ⟨by rw [hround, List.length_map]; exact hZ.1, ?_⟩
  intro p W hp v hv
  rw [hround, List.getElem?_map] at hp
  cases hY : Xs[p]? with
  | none =>
    rw [hY] at hp
    simp at hp
  | some Y =>
    rw [hY] at hp
    have h0 : Y ||| (Xs.getLastD 0 |||
        compl (full d :: Xs) (thresholds d r (Xs.getLastD 0)).reverse) ||| atLeast d r Y = W := by
      simpa using hp
    subst h0
    have hpr : p + 1 ≤ r := by
      have := (List.getElem?_eq_some_iff.1 hY).1
      have := hZ.1
      omega
    have hYX : decode d Y ⊆ X (p + 1) := fun w hw => hZ.2 p Y hY w hw
    rw [Nat.testBit_or, Nat.testBit_or (x := Y)] at hv
    simp only [Bool.or_eq_true] at hv
    rcases hv with (h | h) | h
    · exact hYX h
    · exact hanti (p + 1) r hpr (hTop' v h)
    · exact hprom (p + 1) v (le_trans (atLeast_sound d r Y v h)
        (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hYX) (Set.toFinite _)))

theorem iter_sound {d r : ℕ} {X : ℕ → Set (Fin d → Bool)} (hX : MetaClosed (hypercube d) r X) :
    ∀ (n : ℕ) (Xs : List ℕ), Inv d r X Xs → Inv d r X (iter d r n Xs) := by
  intro n
  induction n with
  | zero =>
    intro Xs hZ
    exact hZ
  | succ n ih =>
    intro Xs hZ
    exact ih _ (round_sound hX hZ)

theorem layers_length : ∀ Ls : List (List ℕ), (layers Ls).length = Ls.length := by
  intro Ls
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
    show ((maskOf L ||| (layers Ls).headD 0) :: layers Ls).length = (L :: Ls).length
    rw [List.length_cons, List.length_cons, ih]

/-- A code in layer `p + 1` of the initial state has label at least `p + 1`. -/
theorem layers_testBit (c : ℕ) : ∀ (Ls : List (List ℕ)) (p Z : ℕ), (layers Ls)[p]? = some Z →
    Z.testBit c = true → p + 1 ≤ labelCode Ls c := by
  intro Ls
  induction Ls with
  | nil =>
    intro p Z hp _
    simp [layers] at hp
  | cons L Ls ih =>
    intro p Z hp hZ
    have hp' : ((maskOf L ||| (layers Ls).headD 0) :: layers Ls)[p]? = some Z := hp
    cases p with
    | zero =>
      have h0 : maskOf L ||| (layers Ls).headD 0 = Z := by simpa using hp'
      subst h0
      rw [Nat.testBit_or, Bool.or_eq_true] at hZ
      rcases hZ with h | h
      · exact le_labelCode c (L :: Ls) 0 L rfl ((maskOf_testBit L c).1 h)
      · rw [List.headD_eq_head?_getD, List.head?_eq_getElem?] at h
        cases hW : (layers Ls)[0]? with
        | none =>
          rw [hW] at h
          simp at h
        | some W =>
          rw [hW] at h
          have h1 := ih 0 W hW (by simpa using h)
          unfold labelCode
          split
          · omega
          · omega
    | succ p =>
      have hp'' : (layers Ls)[p]? = some Z := by simpa using hp'
      have h1 := ih p Z hp'' hZ
      unfold labelCode
      split
      · omega
      · omega

/-- **Soundness, general initial state** `Xs = [X_1, …, X_r]`: if every vertex in the layer `X_{p+1}` has
label at least `p + 1` and the model ends with the top layer full, then `ℓ` percolates in the `r`-process
on labellings. -/
theorem metaPercolates_of_checkState {d r fuel : ℕ} {ℓ : (Fin d → Bool) → ℕ} {Xs : List ℕ}
    (hXs : ∀ (p Z : ℕ), Xs[p]? = some Z → ∀ v : Fin d → Bool, Z.testBit (code v) = true → p + 1 ≤ ℓ v)
    (h : checkState d r fuel Xs = true) : MetaPercolates (hypercube d) r ℓ := by
  unfold checkState at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hlen, hfull⟩ := h
  have hlen' : Xs.length = r := by simpa using hlen
  have hfull' : (iter d r fuel Xs).getLastD 0 = full d := by simpa using hfull
  intro X hℓ hX
  have hInv : Inv d r X Xs := ⟨hlen', fun p Z hp v hv => hℓ v _ (hXs p Z hp v hv)⟩
  have hfin := iter_sound hX fuel Xs hInv
  exact Set.eq_univ_of_forall fun v => hfin.top v (hfull' ▸ full_testBit d v)

/-- **The certificate theorem (every `d`, every `r`).** If the bit model started from the labelling
`Ls = [L_1, …, L_r]` ends with the top layer full, the labelling percolates in the `r`-process on labellings
(the layered form of Definition 2.1 of [P3]). -/
theorem metaPercolates_of_check {d r fuel : ℕ} {Ls : List (List ℕ)} (h : checkLab d r fuel Ls = true) :
    MetaPercolates (hypercube d) r (labelOf d Ls) := by
  refine metaPercolates_of_checkState (fuel := fuel) (Xs := layers Ls)
    (fun p Z hp v hv => layers_testBit (code v) Ls p Z hp hv) ?_
  unfold checkLab at h
  unfold checkState
  rw [layers_length]
  exact h

end MetaBit

namespace MetaBit

open BitCube OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube OMA.Boot

/-- `Q_6`, `r = 1`: the vertex `0` has label 1 (reproduces `S_1 = {0}`); 6 rounds. -/
def lam1 : List (List ℕ) := [
  [0]]

theorem check_lam1 : checkLab 6 1 6 lam1 = true := by decide +kernel

/-- `Q_6`, `r = 2`: `0` has label 2 and `e₁+e₂, e₃+e₄, e₅+e₆` have label 1 (reproduces `S_2`); 7 rounds. -/
def lam2 : List (List ℕ) := [
  [3, 12, 48],
  [0]]

theorem check_lam2 : checkLab 6 2 7 lam2 = true := by decide +kernel

/-- [P3], proof of Lemma 3.1: the labelling `ℓ₀⁶` of `Q_6` for the 3-process, counts
`(1, 4, 5)` of the labels `(3, 2, 1)`; 12 rounds. -/
def l6 : List (List ℕ) := [
  [12, 26, 45, 59, 62],
  [0, 5, 40, 48],
  [3]]

theorem check_l6 : checkLab 6 3 12 l6 = true := by decide +kernel

/-- [P3], Lemma 5.1: the labelling `ℓ₀⁴` of `Q_4`, counts `(1, 3, 3, 1)` of the labels `(4, 3, 2, 1)`; 7 rounds. -/
def l4 : List (List ℕ) := [
  [12],
  [0, 9, 10],
  [3, 5, 15],
  [6]]

theorem check_l4 : checkLab 4 4 7 l4 = true := by decide +kernel

/-- New: a labelling `ℓ₀⁸` of `Q_8`, counts
`(1, 6, 14, 14)` of the labels `(4, 3, 2, 1)`; 35 rounds. -/
def l8 : List (List ℕ) := [
  [27, 53, 54, 85, 90, 95, 129, 141, 144, 149, 150, 187, 212, 242],
  [40, 45, 57, 75, 92, 108, 111, 125, 126, 136, 169, 170, 238, 249],
  [65, 68, 72, 99, 113, 225],
  [0]]

theorem check_l8 : checkLab 8 4 35 l8 = true := by decide +kernel

/-- [P3], Lemma 5.2: the labelling `ℓ₀¹²` of `Q_12`, counts `(1, 9, 33, 55)` of the labels `(4, 3, 2, 1)`; 57 rounds. -/
def l12 : List (List ℕ) := [
  [25, 98, 149, 311, 337, 407, 541, 578, 651, 779, 978, 1037, 1061, 1098, 1191, 1303, 1318, 1546, 1560, 1638,
   2062, 2064, 2132, 2188, 2226, 2287, 2309, 2335, 2337, 2350, 2352, 2376, 2405, 2513, 2611, 2665, 2751, 2843,
   2889, 2959, 2967, 3102, 3138, 3145, 3164, 3173, 3309, 3335, 3393, 3506, 3679, 3751, 3855, 3915, 4071],
  [43, 83, 135, 257, 275, 513, 1043, 1059, 2051, 2071, 2086, 2089, 2130, 2145, 2163, 2215, 2338, 2375, 2379,
   2443, 2565, 2577, 2599, 2689, 2707, 2947, 3073, 3087, 3143, 3203, 3330, 3586, 3595],
  [129, 130, 2074, 2090, 2176, 2247, 2499, 2755, 3082],
  [0]]

theorem check_l12 : checkLab 12 4 57 l12 = true := by decide +kernel

/-- New: a face-seeded labelling of `Q_9`: label 4 exactly on the edge
`{0, 1}` (the codes `< 2 ^ 1`), counts `(6, 18, 21)` of the labels `(3, 2, 1)`; 55 rounds. -/
def l9 : List (List ℕ) := [
  [10, 51, 106, 116, 125, 126, 144, 156, 184, 198, 201, 213, 259, 326, 348, 354, 366, 398, 439, 449, 458],
  [43, 45, 53, 57, 80, 101, 192, 264, 272, 297, 306, 338, 353, 359, 363, 402, 452, 485],
  [36, 96, 288, 418, 424, 432],
  [0, 1]]

theorem check_l9 : checkLab 9 4 55 l9 = true := by decide +kernel

/-- New: a face-seeded labelling of `Q_11`: label 4 exactly on the 3-face
`{0, …, 7}` (the codes `< 2 ^ 3`), counts `(6, 26, 41)` of the labels `(3, 2, 1)`; 88 rounds. -/
def l11 : List (List ℕ) := [
  [53, 79, 106, 202, 246, 268, 272, 346, 354, 459, 553, 568, 613, 623, 645, 652, 660, 666, 669, 711, 715, 849,
   940, 987, 990, 1044, 1179, 1382, 1484, 1545, 1672, 1680, 1738, 1777, 1842, 1844, 1851, 1854, 1871, 1881, 2000],
  [320, 360, 456, 523, 526, 547, 550, 579, 582, 600, 736, 795, 798, 864, 888, 907, 910, 1000, 1008, 1088, 1352,
   1360, 1803, 1806, 1904, 1992],
  [520, 544, 576, 792, 904, 1800],
  [0, 1, 2, 3, 4, 5, 6, 7]]

theorem check_l11 : checkLab 11 4 88 l11 = true := by decide +kernel

/-- New: a face-seeded labelling of `Q_13`: label 4 exactly on the 5-face
`{0, …, 31}` (the codes `< 2 ^ 5`), counts `(6, 34, 69)` of the labels `(3, 2, 1)`; 115 rounds. -/
def l13 : List (List ℕ) := [
  [101, 185, 196, 326, 338, 368, 385, 423, 486, 549, 636, 832, 866, 902, 1118, 1256, 1317, 1545, 1614, 1688,
   1848, 2008, 2121, 2240, 2260, 2273, 2656, 3079, 3082, 3138, 3150, 3432, 3483, 3595, 3607, 3714, 3768, 3864,
   3873, 3906, 3920, 3996, 4233, 4289, 4323, 4400, 4456, 4512, 4632, 4702, 4712, 4882, 4934, 5149, 5272, 5312,
   5448, 5552, 5609, 5724, 5742, 5829, 6153, 6339, 6572, 7241, 7761, 7992, 8178],
  [99, 102, 163, 166, 291, 294, 1072, 1096, 1160, 1320, 1360, 1424, 1472, 1539, 1542, 1632, 1800, 1808, 1920,
   2563, 2566, 3200, 3336, 3344, 3392, 3616, 4224, 4611, 4614, 5128, 5136, 5216, 5408, 7168],
  [96, 160, 288, 1536, 2560, 4608],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
   29, 30, 31]]

theorem check_l13 : checkLab 13 4 115 l13 = true := by decide +kernel

/-! #### The labelling facts in the shape of the consumers -/

/-- The hypothesis `lab6` of `H2_of_certificates`: three labellings of `Q_6`, pointwise nested. -/
theorem lab6 : ∃ l1 l2 l3 : (Fin 6 → Bool) → ℕ,
    MetaPercolates (hypercube 6) 1 l1 ∧ MetaPercolates (hypercube 6) 2 l2 ∧
    MetaPercolates (hypercube 6) 3 l3 ∧
    (∀ x, l1 x ≤ 1) ∧ (∀ x, l2 x ≤ 2) ∧ (∀ x, l3 x ≤ 3) ∧
    (∀ x, l1 x ≤ l2 x) ∧ (∀ x, l2 x ≤ l3 x) ∧
    {x | l1 x = 1}.ncard ≤ 1 ∧
    {x | l2 x = 1}.ncard ≤ 3 ∧ {x | l2 x = 2}.ncard ≤ 1 ∧
    {x | l3 x = 1}.ncard ≤ 5 ∧ {x | l3 x = 2}.ncard ≤ 4 ∧ {x | l3 x = 3}.ncard ≤ 1 :=
  ⟨labelOf 6 lam1, labelOf 6 lam2, labelOf 6 l6,
    metaPercolates_of_check check_lam1, metaPercolates_of_check check_lam2, metaPercolates_of_check check_l6,
    labelOf_le 6 lam1, labelOf_le 6 lam2, labelOf_le 6 l6,
    labelOf_le_labelOf (by decide), labelOf_le_labelOf (by decide),
    labelOf_ncard_le 6 lam1 0, labelOf_ncard_le 6 lam2 0, labelOf_ncard_le 6 lam2 1,
    labelOf_ncard_le 6 l6 0, labelOf_ncard_le 6 l6 1, labelOf_ncard_le 6 l6 2⟩

/-- The hypothesis `lab4` of `H2_of_certificates`. -/
theorem lab4 : ∃ ℓ : (Fin 4 → Bool) → ℕ, MetaPercolates (hypercube 4) 4 ℓ ∧ (∀ x, ℓ x ≤ 4) ∧
    {x | ℓ x = 1}.ncard ≤ 1 ∧ {x | ℓ x = 2}.ncard ≤ 3 ∧ {x | ℓ x = 3}.ncard ≤ 3 ∧
    {x | ℓ x = 4}.ncard ≤ 1 :=
  ⟨labelOf 4 l4, metaPercolates_of_check check_l4, labelOf_le 4 l4, labelOf_ncard_le 4 l4 0,
    labelOf_ncard_le 4 l4 1, labelOf_ncard_le 4 l4 2, labelOf_ncard_le 4 l4 3⟩

/-- The hypothesis `lab8` of `H2_of_certificates`. -/
theorem lab8 : ∃ ℓ : (Fin 8 → Bool) → ℕ, MetaPercolates (hypercube 8) 4 ℓ ∧ (∀ x, ℓ x ≤ 4) ∧
    {x | ℓ x = 1}.ncard ≤ 14 ∧ {x | ℓ x = 2}.ncard ≤ 14 ∧ {x | ℓ x = 3}.ncard ≤ 6 ∧
    {x | ℓ x = 4}.ncard ≤ 1 :=
  ⟨labelOf 8 l8, metaPercolates_of_check check_l8, labelOf_le 8 l8, labelOf_ncard_le 8 l8 0,
    labelOf_ncard_le 8 l8 1, labelOf_ncard_le 8 l8 2, labelOf_ncard_le 8 l8 3⟩

/-- The hypothesis `lab12` of `H2_of_certificates`. -/
theorem lab12 : ∃ ℓ : (Fin 12 → Bool) → ℕ, MetaPercolates (hypercube 12) 4 ℓ ∧ (∀ x, ℓ x ≤ 4) ∧
    {x | ℓ x = 1}.ncard ≤ 55 ∧ {x | ℓ x = 2}.ncard ≤ 33 ∧ {x | ℓ x = 3}.ncard ≤ 9 ∧
    {x | ℓ x = 4}.ncard ≤ 1 :=
  ⟨labelOf 12 l12, metaPercolates_of_check check_l12, labelOf_le 12 l12, labelOf_ncard_le 12 l12 0,
    labelOf_ncard_le 12 l12 1, labelOf_ncard_le 12 l12 2, labelOf_ncard_le 12 l12 3⟩

/-- Face-seeded, `Q_{1+8}`: label `≥ 4` only on the face where the last 8 coordinates vanish (an edge). -/
theorem lab9 : ∃ ℓ : (Fin (1 + 8) → Bool) → ℕ, MetaPercolates (hypercube (1 + 8)) 4 ℓ ∧ (∀ x, ℓ x ≤ 4) ∧
    (∀ x, 4 ≤ ℓ x → tailPart 1 8 x = fun _ => false) ∧
    {x | ℓ x = 1}.ncard ≤ 21 ∧ {x | ℓ x = 2}.ncard ≤ 18 ∧ {x | ℓ x = 3}.ncard ≤ 6 :=
  ⟨labelOf (1 + 8) l9, metaPercolates_of_check check_l9, labelOf_le (1 + 8) l9,
    labelOf_face (by norm_num) rfl (by decide), labelOf_ncard_le (1 + 8) l9 0,
    labelOf_ncard_le (1 + 8) l9 1, labelOf_ncard_le (1 + 8) l9 2⟩

/-- Face-seeded, `Q_{3+8}`: label `≥ 4` only on the face where the last 8 coordinates vanish (a 3-face). -/
theorem lab11 : ∃ ℓ : (Fin (3 + 8) → Bool) → ℕ, MetaPercolates (hypercube (3 + 8)) 4 ℓ ∧ (∀ x, ℓ x ≤ 4) ∧
    (∀ x, 4 ≤ ℓ x → tailPart 3 8 x = fun _ => false) ∧
    {x | ℓ x = 1}.ncard ≤ 41 ∧ {x | ℓ x = 2}.ncard ≤ 26 ∧ {x | ℓ x = 3}.ncard ≤ 6 :=
  ⟨labelOf (3 + 8) l11, metaPercolates_of_check check_l11, labelOf_le (3 + 8) l11,
    labelOf_face (by norm_num) rfl (by decide), labelOf_ncard_le (3 + 8) l11 0,
    labelOf_ncard_le (3 + 8) l11 1, labelOf_ncard_le (3 + 8) l11 2⟩

/-- Face-seeded, `Q_{5+8}`: label `≥ 4` only on the face where the last 8 coordinates vanish (a 5-face). -/
theorem lab13 : ∃ ℓ : (Fin (5 + 8) → Bool) → ℕ, MetaPercolates (hypercube (5 + 8)) 4 ℓ ∧ (∀ x, ℓ x ≤ 4) ∧
    (∀ x, 4 ≤ ℓ x → tailPart 5 8 x = fun _ => false) ∧
    {x | ℓ x = 1}.ncard ≤ 69 ∧ {x | ℓ x = 2}.ncard ≤ 34 ∧ {x | ℓ x = 3}.ncard ≤ 6 :=
  ⟨labelOf (5 + 8) l13, metaPercolates_of_check check_l13, labelOf_le (5 + 8) l13,
    labelOf_face (by norm_num) rfl (by decide), labelOf_ncard_le (5 + 8) l13 0,
    labelOf_ncard_le (5 + 8) l13 1, labelOf_ncard_le (5 + 8) l13 2⟩

end MetaBit

/-! ## Part 6. Nested percolating sets in dimensions divisible by 6; the arithmetic; the induction over even `d` -/

namespace OMA.Boot

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-! ### the arithmetic -/

/-- The right side of the statement. -/
def T (d : ℕ) : ℕ := (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1

/-- The size of the 2-neighbour set in `Q_n`, `n` even. -/
def f2 (n : ℕ) : ℕ := n / 2 + 1

/-- The size of the 3-neighbour set in `Q_n`, `n ≡ 0 mod 6`. -/
def f3 (n : ℕ) : ℕ := n * (n + 3) / 6 + 1

theorem T_four : T 4 = 8 := by norm_num [T]

theorem T_six_val : T 6 = 18 := by norm_num [T]

theorem T_eight : T 8 = 35 := by norm_num [T]

theorem T_twelve : T 12 = 98 := by norm_num [T]

theorem f2_six (t : ℕ) : f2 (6 * t) = 3 * t + 1 := by
  unfold f2
  omega

theorem f3_six (t : ℕ) : f3 (6 * t) = 6 * t ^ 2 + 3 * t + 1 := by
  unfold f3
  have h : 6 * t * (6 * t + 3) = 6 * (6 * t ^ 2 + 3 * t) := by ring
  rw [h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 6)]

/-- `t (18 t² + 9 t + 7)` is even. -/
theorem exists_half (t : ℕ) : ∃ k, t * (18 * t ^ 2 + 9 * t + 7) = 2 * k := by
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · exact ⟨s * (18 * (2 * s) ^ 2 + 9 * (2 * s) + 7), by ring⟩
  · exact ⟨(2 * s + 1) * (36 * s ^ 2 + 45 * s + 17), by ring⟩

theorem T_six (t k : ℕ) (hk : t * (18 * t ^ 2 + 9 * t + 7) = 2 * k) : T (6 * t) = k + 1 := by
  unfold T
  have h : 6 * t * ((6 * t) ^ 2 + 3 * (6 * t) + 14) = 12 * (t * (18 * t ^ 2 + 9 * t + 7)) := by ring
  rw [h, hk]
  omega

theorem T_four_add (t k : ℕ) (hk : t * (18 * t ^ 2 + 9 * t + 7) = 2 * k) :
    T (4 + 6 * t) = k + (18 * t ^ 2 + 18 * t + 7) + 1 := by
  unfold T
  have h : (4 + 6 * t) * ((4 + 6 * t) ^ 2 + 3 * (4 + 6 * t) + 14)
      = 12 * (t * (18 * t ^ 2 + 9 * t + 7)) + 24 * (18 * t ^ 2 + 18 * t + 7) := by ring
  rw [h, hk]
  generalize 18 * t ^ 2 + 18 * t + 7 = c
  omega

theorem T_eight_add (t k : ℕ) (hk : t * (18 * t ^ 2 + 9 * t + 7) = 2 * k) :
    T (8 + 6 * t) = k + (36 * t ^ 2 + 60 * t + 34) + 1 := by
  unfold T
  have h : (8 + 6 * t) * ((8 + 6 * t) ^ 2 + 3 * (8 + 6 * t) + 14)
      = 12 * (t * (18 * t ^ 2 + 9 * t + 7)) + 24 * (36 * t ^ 2 + 60 * t + 34) := by ring
  rw [h, hk]
  generalize 36 * t ^ 2 + 60 * t + 34 = c
  omega

theorem T_twelve_add (t k : ℕ) (hk : t * (18 * t ^ 2 + 9 * t + 7) = 2 * k) :
    T (12 + 6 * t) = k + (54 * t ^ 2 + 126 * t + 97) + 1 := by
  unfold T
  have h : (12 + 6 * t) * ((12 + 6 * t) ^ 2 + 3 * (12 + 6 * t) + 14)
      = 12 * (t * (18 * t ^ 2 + 9 * t + 7)) + 24 * (54 * t ^ 2 + 126 * t + 97) := by ring
  rw [h, hk]
  generalize 54 * t ^ 2 + 126 * t + 97 = c
  omega

/-- `T(n + 4) = T(n) + 3 f₃(n) + 3 f₂(n) + 1` for `n = 6 t`. -/
theorem T_four_add_eq (t : ℕ) :
    T (4 + 6 * t) = T (6 * t) + 3 * f3 (6 * t) + 3 * f2 (6 * t) + 1 := by
  obtain ⟨k, hk⟩ := exists_half t
  rw [T_four_add t k hk, T_six t k hk, f3_six, f2_six]
  ring

/-- `T(n + 8) = T(n) + 6 f₃(n) + 14 f₂(n) + 14` for `n = 6 t`. -/
theorem T_eight_add_eq (t : ℕ) :
    T (8 + 6 * t) = T (6 * t) + 6 * f3 (6 * t) + 14 * f2 (6 * t) + 14 := by
  obtain ⟨k, hk⟩ := exists_half t
  rw [T_eight_add t k hk, T_six t k hk, f3_six, f2_six]
  ring

/-- `T(n + 12) = T(n) + 9 f₃(n) + 33 f₂(n) + 55` for `n = 6 t`. -/
theorem T_twelve_add_eq (t : ℕ) :
    T (12 + 6 * t) = T (6 * t) + 9 * f3 (6 * t) + 33 * f2 (6 * t) + 55 := by
  obtain ⟨k, hk⟩ := exists_half t
  rw [T_twelve_add t k hk, T_six t k hk, f3_six, f2_six]
  ring

/-- The cardinality bounds of the nested sets, in the form in which they are carried through the
induction, give `a2 ≤ f₂(n)` and `a3 ≤ f₃(n)`. -/
theorem le_f2_f3 (t a2 a3 : ℕ) (h2 : 2 * a2 ≤ 6 * t + 2) (h3 : 6 * a3 ≤ 6 * t * (6 * t + 3) + 6) :
    a2 ≤ f2 (6 * t) ∧ a3 ≤ f3 (6 * t) := by
  rw [f2_six, f3_six]
  have h : 6 * t * (6 * t + 3) = 6 * (6 * t ^ 2 + 3 * t) := by ring
  rw [h] at h3
  generalize 6 * t ^ 2 + 3 * t = c at h3 ⊢
  omega

/-- The count of Lemma 2.2 of [P3] for a labelling with `c1, c2, c3, 1` vertices of labels `1, 2, 3, 4`. -/
theorem count_le (c1 c2 c3 a1 a2 a3 a4 F2 F3 Tn : ℕ) (h1 : a1 ≤ 1) (h2 : a2 ≤ F2) (h3 : a3 ≤ F3)
    (h4 : a4 ≤ Tn) : c1 * a1 + c2 * a2 + c3 * a3 + a4 ≤ Tn + c3 * F3 + c2 * F2 + c1 := by
  have e1 : c1 * a1 ≤ c1 * 1 := Nat.mul_le_mul_left c1 h1
  have e2 : c2 * a2 ≤ c2 * F2 := Nat.mul_le_mul_left c2 h2
  have e3 : c3 * a3 ≤ c3 * F3 := Nat.mul_le_mul_left c3 h3
  omega

theorem step_bound_four (n a1 a2 a3 a4 : ℕ) (hn : n % 6 = 0) (h1 : a1 ≤ 1) (h2 : 2 * a2 ≤ n + 2)
    (h3 : 6 * a3 ≤ n * (n + 3) + 6) (h4 : a4 ≤ T n) : 1 * a1 + 3 * a2 + 3 * a3 + a4 ≤ T (4 + n) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 6 * t := ⟨n / 6, by omega⟩
  obtain ⟨g2, g3⟩ := le_f2_f3 t a2 a3 h2 h3
  rw [T_four_add_eq]
  exact count_le 1 3 3 a1 a2 a3 a4 _ _ _ h1 g2 g3 h4

theorem step_bound_eight (n a1 a2 a3 a4 : ℕ) (hn : n % 6 = 0) (h1 : a1 ≤ 1) (h2 : 2 * a2 ≤ n + 2)
    (h3 : 6 * a3 ≤ n * (n + 3) + 6) (h4 : a4 ≤ T n) : 14 * a1 + 14 * a2 + 6 * a3 + a4 ≤ T (8 + n) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 6 * t := ⟨n / 6, by omega⟩
  obtain ⟨g2, g3⟩ := le_f2_f3 t a2 a3 h2 h3
  rw [T_eight_add_eq]
  exact count_le 14 14 6 a1 a2 a3 a4 _ _ _ h1 g2 g3 h4

theorem step_bound_twelve (n a1 a2 a3 a4 : ℕ) (hn : n % 6 = 0) (h1 : a1 ≤ 1) (h2 : 2 * a2 ≤ n + 2)
    (h3 : 6 * a3 ≤ n * (n + 3) + 6) (h4 : a4 ≤ T n) : 55 * a1 + 33 * a2 + 9 * a3 + a4 ≤ T (12 + n) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 6 * t := ⟨n / 6, by omega⟩
  obtain ⟨g2, g3⟩ := le_f2_f3 t a2 a3 h2 h3
  rw [T_twelve_add_eq]
  exact count_le 55 33 9 a1 a2 a3 a4 _ _ _ h1 g2 g3 h4

/-! ### the sums of the count of Lemma 2.2 of [P3], written out -/

theorem sum_Icc_one_one (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 1, f i = f 1 := by
  simp

theorem sum_Icc_one_two (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 2, f i = f 1 + f 2 := by
  have h := Finset.sum_Icc_succ_top (show 1 ≤ 1 + 1 by omega) f
  rw [sum_Icc_one_one] at h
  exact h

theorem sum_Icc_one_three (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 3, f i = f 1 + f 2 + f 3 := by
  have h := Finset.sum_Icc_succ_top (show 1 ≤ 2 + 1 by omega) f
  rw [sum_Icc_one_two] at h
  exact h

theorem sum_Icc_one_four (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 4, f i = f 1 + f 2 + f 3 + f 4 := by
  have h := Finset.sum_Icc_succ_top (show 1 ≤ 3 + 1 by omega) f
  rw [sum_Icc_one_three] at h
  exact h

/-! ### nested sets in `Q_n`, `n ≡ 0 mod 6`, `n ≥ 6` -/

/-- Nested sets `S 1 ⊆ S 2 ⊆ S 3` of `Q_n`, `S i` percolating under the `i`-neighbour rule, of sizes at
most `1`, `n / 2 + 1`, `n (n + 3) / 6 + 1` (written without division). -/
def NestedProp (n : ℕ) : Prop :=
  ∃ S : ℕ → Set (Fin n → Bool),
    (∀ i, 1 ≤ i → i ≤ 3 → Percolates (hypercube n) i (S i)) ∧ S 1 ⊆ S 2 ∧ S 2 ⊆ S 3 ∧
    (S 1).ncard ≤ 1 ∧ 2 * (S 2).ncard ≤ n + 2 ∧ 6 * (S 3).ncard ≤ n * (n + 3) + 6

/-- Three labellings of `Q_6`, pointwise nested, percolating in the 1-, 2-, 3-process on labellings, with
`1`; `3, 1`; `5, 4, 1` vertices of labels `1`; `1, 2`; `1, 2, 3`. -/
def Lab6 : Prop :=
  ∃ l1 l2 l3 : (Fin 6 → Bool) → ℕ,
    MetaPercolates (hypercube 6) 1 l1 ∧ MetaPercolates (hypercube 6) 2 l2 ∧
    MetaPercolates (hypercube 6) 3 l3 ∧
    (∀ x, l1 x ≤ 1) ∧ (∀ x, l2 x ≤ 2) ∧ (∀ x, l3 x ≤ 3) ∧
    (∀ x, l1 x ≤ l2 x) ∧ (∀ x, l2 x ≤ l3 x) ∧
    {x | l1 x = 1}.ncard ≤ 1 ∧
    {x | l2 x = 1}.ncard ≤ 3 ∧ {x | l2 x = 2}.ncard ≤ 1 ∧
    {x | l3 x = 1}.ncard ≤ 5 ∧ {x | l3 x = 2}.ncard ≤ 4 ∧ {x | l3 x = 3}.ncard ≤ 1

theorem nested_mono {n : ℕ} {S : ℕ → Set (Fin n → Bool)} (s12 : S 1 ⊆ S 2) (s23 : S 2 ⊆ S 3) :
    ∀ i j, 1 ≤ i → i ≤ j → j ≤ 3 → S i ⊆ S j := by
  intro i j hi hij hj
  have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
    first
      | exact subset_rfl
      | exact s12
      | exact s23
      | exact s12.trans s23
      | omega

/-- `NestedProp n` from three explicit sets. -/
theorem nestedProp_of_sets (n : ℕ) (A1 A2 A3 : Set (Fin n → Bool))
    (h1 : Percolates (hypercube n) 1 A1) (h2 : Percolates (hypercube n) 2 A2)
    (h3 : Percolates (hypercube n) 3 A3) (h12 : A1 ⊆ A2) (h23 : A2 ⊆ A3)
    (c1 : A1.ncard ≤ 1) (c2 : 2 * A2.ncard ≤ n + 2) (c3 : 6 * A3.ncard ≤ n * (n + 3) + 6) :
    NestedProp n := by
  refine ⟨fun i => if i = 1 then A1 else if i = 2 then A2 else A3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hi3
    have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl
    · simpa using h1
    · simpa using h2
    · simpa using h3
  · simpa using h12
  · simpa using h23
  · simpa using c1
  · simpa using c2
  · simpa using c3

/-- The step `n → 6 + n`: Lemma 2.2 of [P3] for `r = 1, 2, 3` with the three labellings of `Q_6`. -/
theorem nested_step (hL : Lab6) (n : ℕ) (hN : NestedProp n) : NestedProp (6 + n) := by
  obtain ⟨l1, l2, l3, p1, p2, p3, b1, b2, b3, h12, h23, c11, c21, c22, c31, c32, c33⟩ := hL
  obtain ⟨S, hS, s12, s23, a1, a2, a3⟩ := hN
  have mono := nested_mono s12 s23
  have P1 : Percolates (hypercube (6 + n)) 1 (liftSet 6 n l1 S) :=
    lemma_2_2 1 6 n l1 S p1 b1 (fun i hi1 hi => hS i hi1 (by omega))
      (fun i j hi hij hj => mono i j hi hij (by omega))
  have P2 : Percolates (hypercube (6 + n)) 2 (liftSet 6 n l2 S) :=
    lemma_2_2 2 6 n l2 S p2 b2 (fun i hi1 hi => hS i hi1 (by omega))
      (fun i j hi hij hj => mono i j hi hij (by omega))
  have P3 : Percolates (hypercube (6 + n)) 3 (liftSet 6 n l3 S) :=
    lemma_2_2 3 6 n l3 S p3 b3 (fun i hi1 hi => hS i hi1 (by omega))
      (fun i j hi hij hj => mono i j hi hij (by omega))
  have N12 : liftSet 6 n l1 S ⊆ liftSet 6 n l2 S :=
    liftSet_mono 6 n l1 l2 S S (fun x hx =>
      ⟨hx.trans (h12 x), mono _ _ hx (h12 x) ((b2 x).trans (by omega))⟩)
  have N23 : liftSet 6 n l2 S ⊆ liftSet 6 n l3 S :=
    liftSet_mono 6 n l2 l3 S S (fun x hx => ⟨hx.trans (h23 x), mono _ _ hx (h23 x) (b3 x)⟩)
  have C1 : (liftSet 6 n l1 S).ncard ≤ 1 := by
    have h := liftSet_ncard_le 1 6 n l1 S b1
    rw [sum_Icc_one_one] at h
    have e1 : {x | l1 x = 1}.ncard * (S 1).ncard ≤ 1 * 1 := Nat.mul_le_mul c11 a1
    omega
  have C2 : 2 * (liftSet 6 n l2 S).ncard ≤ 6 + n + 2 := by
    have h := liftSet_ncard_le 2 6 n l2 S b2
    rw [sum_Icc_one_two] at h
    have e1 : {x | l2 x = 1}.ncard * (S 1).ncard ≤ 3 * 1 := Nat.mul_le_mul c21 a1
    have e2 : {x | l2 x = 2}.ncard * (S 2).ncard ≤ 1 * (S 2).ncard :=
      Nat.mul_le_mul_right (S 2).ncard c22
    omega
  have C3 : 6 * (liftSet 6 n l3 S).ncard ≤ (6 + n) * (6 + n + 3) + 6 := by
    have h := liftSet_ncard_le 3 6 n l3 S b3
    rw [sum_Icc_one_three] at h
    have e1 : {x | l3 x = 1}.ncard * (S 1).ncard ≤ 5 * 1 := Nat.mul_le_mul c31 a1
    have e2 : {x | l3 x = 2}.ncard * (S 2).ncard ≤ 4 * (S 2).ncard :=
      Nat.mul_le_mul_right (S 2).ncard c32
    have e3 : {x | l3 x = 3}.ncard * (S 3).ncard ≤ 1 * (S 3).ncard :=
      Nat.mul_le_mul_right (S 3).ncard c33
    have e : (6 + n) * (6 + n + 3) = n * (n + 3) + 12 * n + 54 := by ring
    rw [e]
    omega
  exact nestedProp_of_sets (6 + n) _ _ _ P1 P2 P3 N12 N23 C1 C2 C3

theorem nested_six_mul (hL : Lab6) (h6 : NestedProp 6) : ∀ t : ℕ, NestedProp (6 * (t + 1)) := by
  intro t
  induction t with
  | zero => exact h6
  | succ t ih =>
    have h := nested_step hL _ ih
    have e : 6 + 6 * (t + 1) = 6 * (t + 1 + 1) := by ring
    rw [e] at h
    exact h

/-- **Nested sets** ([P3], Lemma 3.1, for `n ≡ 0 mod 6`). -/
theorem nested (hL : Lab6) (h6 : NestedProp 6) (n : ℕ) (hn : n % 6 = 0) (h : 6 ≤ n) :
    NestedProp n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 6 * (t + 1) := ⟨n / 6 - 1, by omega⟩
  exact nested_six_mul hL h6 t

/-! ### the induction over even `d` -/

/-- A percolating set of `Q_d` for the 4-neighbour rule with at most `T d` vertices. -/
def UpperProp (d : ℕ) : Prop :=
  ∃ A : Set (Fin d → Bool), Percolates (hypercube d) 4 A ∧ A.ncard ≤ T d

/-- A labelling of `Q_k`, percolating in the 4-process on labellings, with at most `c1, c2, c3, 1`
vertices of labels `1, 2, 3, 4`. -/
def Lab4 (k c1 c2 c3 : ℕ) : Prop :=
  ∃ ℓ : (Fin k → Bool) → ℕ, MetaPercolates (hypercube k) 4 ℓ ∧ (∀ x, ℓ x ≤ 4) ∧
    {x | ℓ x = 1}.ncard ≤ c1 ∧ {x | ℓ x = 2}.ncard ≤ c2 ∧ {x | ℓ x = 3}.ncard ≤ c3 ∧
    {x | ℓ x = 4}.ncard ≤ 1

/-- One application of Lemma 2.2 of [P3] with `r = 4`. -/
theorem upper_step (k n c1 c2 c3 : ℕ) (hL : Lab4 k c1 c2 c3) (hN : NestedProp n) (hU : UpperProp n)
    (har : ∀ a1 a2 a3 a4 : ℕ, a1 ≤ 1 → 2 * a2 ≤ n + 2 → 6 * a3 ≤ n * (n + 3) + 6 → a4 ≤ T n →
      c1 * a1 + c2 * a2 + c3 * a3 + a4 ≤ T (k + n)) :
    UpperProp (k + n) := by
  obtain ⟨ℓ, hp, hb, d1, d2, d3, d4⟩ := hL
  obtain ⟨S, hS, s12, s23, a1, a2, a3⟩ := hN
  obtain ⟨A, hA, a4⟩ := hU
  have mono := nested_mono s12 s23
  have E : ∀ i, i ≠ 4 → (if i = 4 then A else S i) = S i := fun i hi => if_neg hi
  have E4 : (if 4 = 4 then A else S 4) = A := if_pos rfl
  refine ⟨liftSet k n ℓ (fun i => if i = 4 then A else S i),
    lemma_2_2 4 k n ℓ (fun i => if i = 4 then A else S i) hp hb ?_ ?_, ?_⟩
  · intro i hi1 hi4
    by_cases h : i = 4
    · subst h
      rw [E4]
      exact hA
    · rw [E i h]
      exact hS i hi1 (by omega)
  · intro i j hi hij hj
    rw [E i (by omega), E j (by omega)]
    exact mono i j hi hij (by omega)
  · have h := liftSet_ncard_le 4 k n ℓ (fun i => if i = 4 then A else S i) hb
    rw [sum_Icc_one_four] at h
    rw [E 1 (by omega), E 2 (by omega), E 3 (by omega), E4] at h
    have q1 : {x | ℓ x = 1}.ncard * (S 1).ncard ≤ c1 * (S 1).ncard :=
      Nat.mul_le_mul_right (S 1).ncard d1
    have q2 : {x | ℓ x = 2}.ncard * (S 2).ncard ≤ c2 * (S 2).ncard :=
      Nat.mul_le_mul_right (S 2).ncard d2
    have q3 : {x | ℓ x = 3}.ncard * (S 3).ncard ≤ c3 * (S 3).ncard :=
      Nat.mul_le_mul_right (S 3).ncard d3
    have q4 : {x | ℓ x = 4}.ncard * A.ncard ≤ 1 * A.ncard :=
      Nat.mul_le_mul_right A.ncard d4
    have q := har _ _ _ _ a1 a2 a3 a4
    omega

/-- **Upper bound for every even `d ≥ 4`**, from the nine finite facts (in the internal form). -/
theorem upper_even (L4 : Lab4 4 1 3 3) (L8 : Lab4 8 14 14 6) (L12 : Lab4 12 55 33 9) (L6 : Lab6)
    (N6 : NestedProp 6) (B4 : UpperProp 4) (B6 : UpperProp 6) (B8 : UpperProp 8)
    (B12 : UpperProp 12) : ∀ d : ℕ, 4 ≤ d → Even d → UpperProp d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro h4 he
    have hpar : d % 2 = 0 := Nat.even_iff.1 he
    by_cases c4 : d = 4
    · subst c4
      exact B4
    by_cases c6 : d = 6
    · subst c6
      exact B6
    by_cases c8 : d = 8
    · subst c8
      exact B8
    by_cases c12 : d = 12
    · subst c12
      exact B12
    have hmod : d % 6 = 4 ∨ d % 6 = 2 ∨ d % 6 = 0 := by omega
    rcases hmod with h | h | h
    · obtain ⟨n, rfl⟩ : ∃ n, d = 4 + n := ⟨d - 4, by omega⟩
      have hn6 : n % 6 = 0 := by omega
      exact upper_step 4 n 1 3 3 L4 (nested L6 N6 n hn6 (by omega))
        (ih n (by omega) (by omega) (Nat.even_iff.2 (by omega)))
        (fun a1 a2 a3 a4 h1 h2 h3 h4 => step_bound_four n a1 a2 a3 a4 hn6 h1 h2 h3 h4)
    · obtain ⟨n, rfl⟩ : ∃ n, d = 8 + n := ⟨d - 8, by omega⟩
      have hn6 : n % 6 = 0 := by omega
      exact upper_step 8 n 14 14 6 L8 (nested L6 N6 n hn6 (by omega))
        (ih n (by omega) (by omega) (Nat.even_iff.2 (by omega)))
        (fun a1 a2 a3 a4 h1 h2 h3 h4 => step_bound_eight n a1 a2 a3 a4 hn6 h1 h2 h3 h4)
    · obtain ⟨n, rfl⟩ : ∃ n, d = 12 + n := ⟨d - 12, by omega⟩
      have hn6 : n % 6 = 0 := by omega
      exact upper_step 12 n 55 33 9 L12 (nested L6 N6 n hn6 (by omega))
        (ih n (by omega) (by omega) (Nat.even_iff.2 (by omega)))
        (fun a1 a2 a3 a4 h1 h2 h3 h4 => step_bound_twelve n a1 a2 a3 a4 hn6 h1 h2 h3 h4)

theorem H2_of_certificates
    (set4 : ∃ A : Set (Fin 4 → Bool), Percolates (hypercube 4) 4 A ∧ A.ncard ≤ 8)
    (set6 : ∃ A : Set (Fin 6 → Bool), Percolates (hypercube 6) 4 A ∧ A.ncard ≤ 18)
    (set8 : ∃ A : Set (Fin 8 → Bool), Percolates (hypercube 8) 4 A ∧ A.ncard ≤ 35)
    (set12 : ∃ A : Set (Fin 12 → Bool), Percolates (hypercube 12) 4 A ∧ A.ncard ≤ 98)
    (nested6 : ∃ S1 S2 S3 : Set (Fin 6 → Bool),
      Percolates (hypercube 6) 1 S1 ∧ Percolates (hypercube 6) 2 S2 ∧ Percolates (hypercube 6) 3 S3 ∧
      S1 ⊆ S2 ∧ S2 ⊆ S3 ∧ S1.ncard ≤ 1 ∧ S2.ncard ≤ 4 ∧ S3.ncard ≤ 10)
    (lab6 : ∃ l1 l2 l3 : (Fin 6 → Bool) → ℕ,
      MetaPercolates (hypercube 6) 1 l1 ∧ MetaPercolates (hypercube 6) 2 l2 ∧
      MetaPercolates (hypercube 6) 3 l3 ∧
      (∀ x, l1 x ≤ 1) ∧ (∀ x, l2 x ≤ 2) ∧ (∀ x, l3 x ≤ 3) ∧
      (∀ x, l1 x ≤ l2 x) ∧ (∀ x, l2 x ≤ l3 x) ∧
      {x | l1 x = 1}.ncard ≤ 1 ∧
      {x | l2 x = 1}.ncard ≤ 3 ∧ {x | l2 x = 2}.ncard ≤ 1 ∧
      {x | l3 x = 1}.ncard ≤ 5 ∧ {x | l3 x = 2}.ncard ≤ 4 ∧ {x | l3 x = 3}.ncard ≤ 1)
    (lab4 : ∃ ℓ : (Fin 4 → Bool) → ℕ, MetaPercolates (hypercube 4) 4 ℓ ∧ (∀ x, ℓ x ≤ 4) ∧
      {x | ℓ x = 1}.ncard ≤ 1 ∧ {x | ℓ x = 2}.ncard ≤ 3 ∧ {x | ℓ x = 3}.ncard ≤ 3 ∧
      {x | ℓ x = 4}.ncard ≤ 1)
    (lab8 : ∃ ℓ : (Fin 8 → Bool) → ℕ, MetaPercolates (hypercube 8) 4 ℓ ∧ (∀ x, ℓ x ≤ 4) ∧
      {x | ℓ x = 1}.ncard ≤ 14 ∧ {x | ℓ x = 2}.ncard ≤ 14 ∧ {x | ℓ x = 3}.ncard ≤ 6 ∧
      {x | ℓ x = 4}.ncard ≤ 1)
    (lab12 : ∃ ℓ : (Fin 12 → Bool) → ℕ, MetaPercolates (hypercube 12) 4 ℓ ∧ (∀ x, ℓ x ≤ 4) ∧
      {x | ℓ x = 1}.ncard ≤ 55 ∧ {x | ℓ x = 2}.ncard ≤ 33 ∧ {x | ℓ x = 3}.ncard ≤ 9 ∧
      {x | ℓ x = 4}.ncard ≤ 1) :
    ∀ d : ℕ, 4 ≤ d → Even d →
      m (hypercube d) 4 ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 := by
  have B4 : UpperProp 4 := by
    obtain ⟨A, hA, hc⟩ := set4
    exact ⟨A, hA, T_four ▸ hc⟩
  have B6 : UpperProp 6 := by
    obtain ⟨A, hA, hc⟩ := set6
    exact ⟨A, hA, T_six_val ▸ hc⟩
  have B8 : UpperProp 8 := by
    obtain ⟨A, hA, hc⟩ := set8
    exact ⟨A, hA, T_eight ▸ hc⟩
  have B12 : UpperProp 12 := by
    obtain ⟨A, hA, hc⟩ := set12
    exact ⟨A, hA, T_twelve ▸ hc⟩
  have N6 : NestedProp 6 := by
    obtain ⟨S1, S2, S3, h1, h2, h3, h12, h23, c1, c2, c3⟩ := nested6
    exact nestedProp_of_sets 6 S1 S2 S3 h1 h2 h3 h12 h23 c1 (by omega) (by omega)
  intro d h4 he
  obtain ⟨A, hA, hc⟩ := upper_even lab4 lab8 lab12 lab6 N6 B4 B6 B8 B12 d h4 he
  exact (m_le_of_percolates hA).trans hc

end OMA.Boot

/-! ## Part 7. The explicit sets of dimensions 4, 6, 8, 12 and the upper bound for every even `d ≥ 4` -/

namespace OMA.BootH2

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube OMA.Boot

def S4_4 : List ℕ := [
  0, 3, 5, 6, 9, 10, 12, 15]

theorem set4 : ∃ A : Set (Fin 4 → Bool), Percolates (hypercube 4) 4 A ∧ A.ncard ≤ 8 :=
  ⟨BitCube.setOf 4 S4_4, BitCube.percolates_of_check (k := 1) (by decide +kernel),
    (BitCube.setOf_ncard_le 4 S4_4).trans (by decide +kernel)⟩

def S4_6 : List ℕ := [
  33, 17, 48, 8, 57, 20, 45, 29, 3, 18, 43, 27, 58, 6, 55, 15, 46, 30]

theorem set6 : ∃ A : Set (Fin 6 → Bool), Percolates (hypercube 6) 4 A ∧ A.ncard ≤ 18 :=
  ⟨BitCube.setOf 6 S4_6, BitCube.percolates_of_check (k := 6) (by decide +kernel),
    (BitCube.setOf_ncard_le 6 S4_6).trans (by decide +kernel)⟩

def S4_8 : List ℕ := [
  193, 32, 97, 145, 112, 200, 41, 104, 24, 248, 133, 37, 229, 117, 244, 13, 236, 156, 124, 2, 131, 227, 146,
  211, 115, 242, 74, 107, 218, 59, 134, 38, 167, 182, 223]

theorem set8 : ∃ A : Set (Fin 8 → Bool), Percolates (hypercube 8) 4 A ∧ A.ncard ≤ 35 :=
  ⟨BitCube.setOf 8 S4_8, BitCube.percolates_of_check (k := 43) (by decide +kernel),
    (BitCube.setOf_ncard_le 8 S4_8).trans (by decide +kernel)⟩

def S4_12 : List ℕ := [
  1030, 1540, 3842, 2119, 33, 2087, 2084, 1568, 2341, 3364, 3367, 3872, 3878, 1190, 3239, 1187, 2720, 1698,
  1700, 934, 2918, 3937, 1552, 1812, 1684, 1872, 1489, 3632, 3382, 1840, 3889, 2164, 3700, 3697, 2932, 1549,
  3599, 1550, 1676, 1679, 1609, 3661, 3116, 555, 3119, 1578, 3630, 2607, 3624, 1832, 1199, 681, 1707, 1710,
  941, 2159, 3182, 2669, 3689, 4073, 2588, 2586, 2845, 1183, 1178, 3229, 1693, 1691, 2461, 1437, 3997, 95,
  1624, 3805, 988, 1081, 3128, 1082, 2622, 2365, 2873, 1214, 701, 2745, 1721, 1724, 3005, 4025, 3196, 2684,
  1657, 1660, 1912, 2300, 763, 3833, 3071, 2041]

theorem set12 : ∃ A : Set (Fin 12 → Bool), Percolates (hypercube 12) 4 A ∧ A.ncard ≤ 98 :=
  ⟨BitCube.setOf 12 S4_12, BitCube.percolates_of_check (k := 125) (by decide +kernel),
    (BitCube.setOf_ncard_le 12 S4_12).trans (by decide +kernel)⟩

def S1_6 : List ℕ := [0]

def S2_6 : List ℕ := [0, 3, 12, 48]

def S3_6 : List ℕ := [0, 3, 12, 48, 51, 43, 46, 53, 5, 24]

theorem nested6 : ∃ S1 S2 S3 : Set (Fin 6 → Bool),
    Percolates (hypercube 6) 1 S1 ∧ Percolates (hypercube 6) 2 S2 ∧ Percolates (hypercube 6) 3 S3 ∧
    S1 ⊆ S2 ∧ S2 ⊆ S3 ∧ S1.ncard ≤ 1 ∧ S2.ncard ≤ 4 ∧ S3.ncard ≤ 10 :=
  ⟨BitCube.setOf 6 S1_6, BitCube.setOf 6 S2_6, BitCube.setOf 6 S3_6,
    BitCube.percolates_of_check (k := 6) (by decide +kernel),
    BitCube.percolates_of_check (k := 6) (by decide +kernel),
    BitCube.percolates_of_check (k := 12) (by decide +kernel),
    fun v hv => (by decide : ∀ x ∈ S1_6, x ∈ S2_6) (BitCube.code v) hv,
    fun v hv => (by decide : ∀ x ∈ S2_6, x ∈ S3_6) (BitCube.code v) hv,
    (BitCube.setOf_ncard_le 6 S1_6).trans (by decide),
    (BitCube.setOf_ncard_le 6 S2_6).trans (by decide),
    (BitCube.setOf_ncard_le 6 S3_6).trans (by decide)⟩

theorem upper_even_all : ∀ d : ℕ, 4 ≤ d → Even d →
    m (hypercube d) 4 ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 :=
  H2_of_certificates set4 set6 set8 set12 nested6 MetaBit.lab6 MetaBit.lab4 MetaBit.lab8 MetaBit.lab12

end OMA.BootH2

/-! ## Part 8. The induction over odd `d` from `d - 8`; the explicit sets of dimensions 7, 9, 11, 13, 15 -/

namespace OMA.BootOdd

open BitCube OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube OMA.Boot

/-- A face-seeded labelling of `Q_{j+8}`: it percolates in the 4-process on labellings, the vertices of label at
least 4 lie on the face where the last 8 coordinates are 0, and there are at most `c1, c2, c3` vertices of labels
`1, 2, 3`. (The bound `ℓ x ≤ 4` is not used.) -/
def SeedLab (j c1 c2 c3 : ℕ) : Prop :=
  ∃ ℓ : (Fin (j + 8) → Bool) → ℕ, MetaPercolates (hypercube (j + 8)) 4 ℓ ∧ (∀ x, ℓ x ≤ 4) ∧
    (∀ x, 4 ≤ ℓ x → tailPart j 8 x = fun _ => false) ∧
    {x | ℓ x = 1}.ncard ≤ c1 ∧ {x | ℓ x = 2}.ncard ≤ c2 ∧ {x | ℓ x = 3}.ncard ≤ c3

theorem sum_Ico_one_four (f : ℕ → ℕ) : ∑ i ∈ Finset.Ico 1 4, f i = f 1 + f 2 + f 3 := by
  have h : Finset.Ico 1 4 = {1, 2, 3} := by decide
  rw [h]
  simp [add_assoc]

/-- If the numerators differ by `24 D`, the values of `T` differ by `D`. -/
theorem T_step (a b D : ℕ) (h : b * (b ^ 2 + 3 * b + 14) = a * (a ^ 2 + 3 * a + 14) + 24 * D) :
    T b = T a + D := by
  unfold T
  rw [h]
  omega

theorem T_seed_one (t : ℕ) :
    T (1 + 8 + 6 * t) = T (1 + 6 * t) + (6 * (6 * t ^ 2 + 3 * t + 1) + 18 * (3 * t + 1) + 21) :=
  T_step _ _ _ (by ring)

theorem T_seed_three (t : ℕ) :
    T (3 + 8 + 6 * t) = T (3 + 6 * t) + (6 * (6 * t ^ 2 + 3 * t + 1) + 26 * (3 * t + 1) + 41) :=
  T_step _ _ _ (by ring)

theorem T_seed_five (t : ℕ) :
    T (5 + 8 + 6 * t) = T (5 + 6 * t) + (6 * (6 * t ^ 2 + 3 * t + 1) + 34 * (3 * t + 1) + 69) :=
  T_step _ _ _ (by ring)

/-- One application of the face-seeded lifting with `r = 4`, `k = 8`, fibre `Q_{6t}`. -/
theorem seeded_step (j c1 c2 c3 t : ℕ) (hL : SeedLab j c1 c2 c3) (hN : NestedProp (6 * t))
    (hU : UpperProp (j + 6 * t))
    (hT : T (j + 8 + 6 * t) =
      T (j + 6 * t) + (c3 * (6 * t ^ 2 + 3 * t + 1) + c2 * (3 * t + 1) + c1)) :
    UpperProp (j + 8 + 6 * t) := by
  obtain ⟨ℓ, hℓ, -, hface, h1, h2, h3⟩ := hL
  obtain ⟨S, hS, s12, s23, n1, n2, n3⟩ := hN
  obtain ⟨A', hA', hc⟩ := hU
  refine ⟨seedSet 4 j 8 (6 * t) ℓ A' S,
    seeded_lemma 4 j 8 (6 * t) ℓ A' S hℓ hface hA' (fun i hi hi4 => hS i hi (by omega))
      (fun i i' hi hii hi' => nested_mono s12 s23 i i' hi hii (by omega)), ?_⟩
  refine le_trans (seedSet_ncard_le 4 j 8 (6 * t) ℓ A' S) ?_
  rw [sum_Ico_one_four, hT]
  have b2 : (S 2).ncard ≤ 3 * t + 1 := by omega
  have b3 : (S 3).ncard ≤ 6 * t ^ 2 + 3 * t + 1 := by
    have e : 6 * t * (6 * t + 3) = 36 * t ^ 2 + 18 * t := by ring
    omega
  have e1 : {x | ℓ x = 1}.ncard * (S 1).ncard ≤ c1 * 1 := Nat.mul_le_mul h1 n1
  have e2 : {x | ℓ x = 2}.ncard * (S 2).ncard ≤ c2 * (3 * t + 1) := Nat.mul_le_mul h2 b2
  have e3 : {x | ℓ x = 3}.ncard * (S 3).ncard ≤ c3 * (6 * t ^ 2 + 3 * t + 1) := Nat.mul_le_mul h3 b3
  omega

/-- **Every odd `d ≥ 7`**, from the three face-seeded labellings, the nested sets and the five base cases. -/
theorem upper_odd (L9 : SeedLab 1 21 18 6) (L11 : SeedLab 3 41 26 6) (L13 : SeedLab 5 69 34 6)
    (L6 : Lab6) (N6 : NestedProp 6)
    (B7 : UpperProp 7) (B9 : UpperProp 9) (B11 : UpperProp 11) (B13 : UpperProp 13)
    (B15 : UpperProp 15) : ∀ d : ℕ, 7 ≤ d → d % 2 = 1 → UpperProp d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro h7 hodd
    by_cases h15 : d ≤ 15
    · have hd : d = 7 ∨ d = 9 ∨ d = 11 ∨ d = 13 ∨ d = 15 := by omega
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> assumption
    · have hmod : d % 6 = 1 ∨ d % 6 = 3 ∨ d % 6 = 5 := by omega
      rcases hmod with h | h | h
      · obtain ⟨t, rfl, ht⟩ : ∃ t, d = 5 + 8 + 6 * t ∧ 1 ≤ t := ⟨(d - 13) / 6, by omega, by omega⟩
        exact seeded_step 5 69 34 6 t L13 (nested L6 N6 (6 * t) (by omega) (by omega))
          (ih (5 + 6 * t) (by omega) (by omega) (by omega)) (T_seed_five t)
      · obtain ⟨t, rfl, ht⟩ : ∃ t, d = 1 + 8 + 6 * t ∧ 1 ≤ t := ⟨(d - 9) / 6, by omega, by omega⟩
        exact seeded_step 1 21 18 6 t L9 (nested L6 N6 (6 * t) (by omega) (by omega))
          (ih (1 + 6 * t) (by omega) (by omega) (by omega)) (T_seed_one t)
      · obtain ⟨t, rfl, ht⟩ : ∃ t, d = 3 + 8 + 6 * t ∧ 1 ≤ t := ⟨(d - 11) / 6, by omega, by omega⟩
        exact seeded_step 3 41 26 6 t L11 (nested L6 N6 (6 * t) (by omega) (by omega))
          (ih (3 + 6 * t) (by omega) (by omega) (by omega)) (T_seed_three t)

/-! #### The data: base cases and the fibre -/

def S4_7 : List ℕ := [
  32, 112, 104, 88, 84, 76, 44, 50, 42, 26, 118, 14, 110, 97, 121, 69, 37, 21, 93, 35, 19, 115, 75, 59, 103,
  31]

theorem base7 : UpperProp 7 :=
  ⟨setOf 7 S4_7, percolates_of_check (k := 23) (by decide +kernel),
    (setOf_ncard_le 7 S4_7).trans (by decide +kernel)⟩

def S4_9 : List ℕ := [
  3, 384, 33, 418, 18, 401, 80, 83, 178, 113, 266, 136, 328, 43, 40, 170, 425, 105, 362, 27, 153, 410, 90,
  472, 58, 313, 440, 248, 505, 6, 132, 135, 39, 292, 485, 20, 406, 343, 54, 53, 12, 45, 172, 364, 92, 222, 382]

theorem base9 : UpperProp 9 :=
  ⟨setOf 9 S4_9, percolates_of_check (k := 61) (by decide +kernel),
    (setOf_ncard_le 9 S4_9).trans (by decide +kernel)⟩

def S4_11 : List ℕ := [
  259, 1155, 643, 385, 835, 706, 35, 803, 161, 1699, 419, 611, 354, 864, 1251, 736, 1248, 689, 1712, 690,
  1906, 1779, 779, 649, 1675, 904, 1930, 1610, 459, 553, 1578, 810, 171, 680, 107, 616, 234, 747, 1769, 1002,
  2027, 27, 536, 1179, 667, 410, 921, 986, 56, 1722, 954, 634, 583, 837, 1221, 453, 806, 805, 1189, 612, 356,
  231, 742, 1767, 1109, 565, 1332, 1719, 631, 2039, 1806, 78, 621, 366, 876, 2029, 285, 574]

theorem base11 : UpperProp 11 :=
  ⟨setOf 11 S4_11, percolates_of_check (k := 119) (by decide +kernel),
    (setOf_ncard_le 11 S4_11).trans (by decide +kernel)⟩

def S4_13 : List ℕ := [
  3588, 132, 6277, 5252, 1668, 7055, 7041, 4171, 331, 4431, 6477, 4941, 6985, 6991, 207, 4293, 4297, 192,
  2245, 708, 4806, 2763, 1740, 6601, 6604, 6688, 294, 4398, 2348, 4389, 160, 4260, 2220, 6316, 1196, 3238,
  676, 6824, 6820, 3744, 423, 4521, 6573, 6568, 5548, 3500, 5541, 937, 5024, 2984, 7075, 1957, 6049, 7082,
  5036, 7590, 4207, 4717, 4710, 1639, 366, 6508, 6505, 5477, 3430, 5484, 5478, 4972, 237, 748, 4836, 6887,
  495, 4589, 484, 4590, 1509, 1504, 1003, 5095, 7150, 3482, 1950, 3999, 1114, 4443, 212, 2012, 4927, 184, 181,
  1214, 4796, 2744, 2489, 1456, 1468, 3508, 3505, 952, 945, 7102, 114, 3189, 4735, 379, 6526, 894, 252, 4341,
  3498, 760, 1788, 938, 509, 496, 4596, 6655, 1524, 6574, 6133, 934]

theorem base13 : UpperProp 13 :=
  ⟨setOf 13 S4_13, percolates_of_check (k := 159) (by decide +kernel),
    (setOf_ncard_le 13 S4_13).trans (by decide +kernel)⟩

def S4_15 : List ℕ := [
  8, 28, 8228, 18, 4138, 20500, 4100, 24611, 2054, 18434, 10292, 2104, 2084, 22562, 1076, 17444, 9264, 1051,
  5140, 5156, 3120, 559, 523, 516, 16908, 8724, 20992, 25097, 2562, 8208, 6656, 17920, 22036, 308, 16668,
  8476, 16648, 8496, 4384, 16642, 12544, 8466, 2322, 16656, 10496, 10520, 3328, 17158, 8960, 4864, 11010,
  11036, 1792, 14088, 8248, 157, 16512, 8367, 184, 4237, 20613, 12426, 28833, 20624, 2194, 10370, 26770, 6328,
  20637, 1172, 17552, 9360, 17538, 13440, 3200, 648, 17053, 25251, 12931, 12971, 2688, 12961, 2721, 18075,
  11904, 392, 16824, 8578, 25021, 22937, 9645, 13712, 3501, 19858, 9120, 25525, 27538, 7040, 10112, 86, 74,
  16450, 24682, 8274, 107, 20544, 4176, 4212, 18513, 2128, 26742, 6264, 26706, 1104, 5241, 5237, 13428, 16418,
  21584, 19544, 7248, 7292, 16963, 8768, 16403, 1600, 16496, 8568, 2429, 10620, 16456, 9595, 11632, 88, 205,
  212, 249, 16632, 16637, 16579, 219, 198, 24828, 20696, 24774, 4303, 2290, 18673, 6384, 6336, 192, 1227,
  1275, 8260, 5368, 5357, 13512, 25796, 100, 11456, 735, 17151, 706, 280, 715, 21184, 2805, 16468, 1738,
  18114, 16592, 2241, 15, 14591, 24816, 13813, 28141, 24030, 28642]

theorem base15 : UpperProp 15 :=
  ⟨setOf 15 S4_15, percolates_of_check (k := 280) (by decide +kernel),
    (setOf_ncard_le 15 S4_15).trans (by decide +kernel)⟩

def S1_6 : List ℕ := [0]

def S2_6 : List ℕ := [0, 3, 12, 48]

def S3_6 : List ℕ := [0, 3, 12, 48, 51, 43, 46, 53, 5, 24]

/-- The fibre `Q_6`: the sets `S₁ ⊆ S₂ ⊆ S₃` of [P3] (proof of Lemma 3.1, case `d = 6`). -/
theorem nestedProp_six : NestedProp 6 :=
  nestedProp_of_sets 6 (setOf 6 S1_6) (setOf 6 S2_6) (setOf 6 S3_6)
    (percolates_of_check (k := 64) (by decide +kernel))
    (percolates_of_check (k := 64) (by decide +kernel))
    (percolates_of_check (k := 64) (by decide +kernel))
    (fun v hv => (by decide : ∀ x ∈ S1_6, x ∈ S2_6) (code v) hv)
    (fun v hv => (by decide : ∀ x ∈ S2_6, x ∈ S3_6) (code v) hv)
    ((setOf_ncard_le 6 S1_6).trans (by decide))
    (by have h := setOf_ncard_le 6 S2_6; have e : S2_6.length = 4 := rfl; omega)
    (by have h := setOf_ncard_le 6 S3_6; have e : S3_6.length = 10 := rfl; omega)

/-- **Every odd `d ≥ 7`, given the three face-seeded labellings** (of `Q_9`, `Q_11`, `Q_13`) and the three
labellings of `Q_6` (`Lab6`). -/
theorem upper_odd_all (L6 : Lab6) (L9 : SeedLab 1 21 18 6) (L11 : SeedLab 3 41 26 6)
    (L13 : SeedLab 5 69 34 6) : ∀ d : ℕ, 7 ≤ d → d % 2 = 1 →
      m (hypercube d) 4 ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 := by
  intro d h7 hodd
  obtain ⟨A, hA, hc⟩ := upper_odd L9 L11 L13 L6 nestedProp_six base7 base9 base11 base13
    base15 d h7 hodd
  exact le_trans (m_le_ncard hA) hc

/-- The upper bound for `d ≡ 1, 3 mod 6`, `d ≥ 7`, given the labellings. -/
theorem H3_of_labellings (L6 : Lab6) (L9 : SeedLab 1 21 18 6) (L11 : SeedLab 3 41 26 6)
    (L13 : SeedLab 5 69 34 6) : ∀ d : ℕ, 7 ≤ d → (d % 6 = 1 ∨ d % 6 = 3) →
      m (hypercube d) 4 ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 :=
  fun d h7 h => upper_odd_all L6 L9 L11 L13 d h7 (by omega)

/-- The upper bound for `d ≡ 5 mod 6`, `d ≥ 11`, given the labellings. -/
theorem H4_of_labellings (L6 : Lab6) (L9 : SeedLab 1 21 18 6) (L11 : SeedLab 3 41 26 6)
    (L13 : SeedLab 5 69 34 6) : ∀ d : ℕ, 11 ≤ d → d % 6 = 5 →
      m (hypercube d) 4 ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 :=
  fun d h11 h => upper_odd_all L6 L9 L11 L13 d (by omega) (by omega)

end OMA.BootOdd

/-! ## Part 9. The upper bound for every odd `d ≥ 7` -/

namespace OMA.BootRoot

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-- The upper bound for `d ≡ 1, 3 mod 6`, `d ≥ 7`. -/
theorem H3 : ∀ d : ℕ, 7 ≤ d → (d % 6 = 1 ∨ d % 6 = 3) →
    m (hypercube d) 4 ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 :=
  OMA.BootOdd.H3_of_labellings MetaBit.lab6 MetaBit.lab9 MetaBit.lab11 MetaBit.lab13

/-- The upper bound for `d ≡ 5 mod 6`, `d ≥ 11`. -/
theorem H4 : ∀ d : ℕ, 11 ≤ d → d % 6 = 5 →
    m (hypercube d) 4 ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 :=
  OMA.BootOdd.H4_of_labellings MetaBit.lab6 MetaBit.lab9 MetaBit.lab11 MetaBit.lab13

/-- The upper bound for every odd `d ≥ 7`. -/
theorem upper_odd : ∀ d : ℕ, 7 ≤ d → Odd d →
    m (hypercube d) 4 ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 := by
  intro d h7 ho
  have h2 : d % 2 = 1 := Nat.odd_iff.1 ho
  have h6 : d % 6 = 1 ∨ d % 6 = 3 ∨ d % 6 = 5 := by omega
  rcases h6 with h | h | h
  · exact H3 d h7 (Or.inl h)
  · exact H3 d h7 (Or.inr h)
  · exact H4 d (by omega) h

end OMA.BootRoot

/-! ## Part 10. The final combination -/

namespace OMA.BootRoot

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-- The statement from the upper bound for odd `d ≥ 7`. -/
theorem main_of_odd
    (hodd : ∀ d : ℕ, 7 ≤ d → Odd d → m (hypercube d) 4 ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1) :
    ∀ d : ℕ, 4 ≤ d → d ≠ 5 → m (hypercube d) 4 = (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 := by
  intro d h4 h5
  refine le_antisymm ?_ (lower d)
  rcases Nat.even_or_odd d with he | ho
  · exact OMA.BootH2.upper_even_all d h4 he
  · have h7 : 7 ≤ d := by
      obtain ⟨k, hk⟩ := ho
      omega
    exact hodd d h7 ho

/-- **The statement**: `m(Q_d; 4) = ⌈d(d² + 3d + 14)/24⌉ + 1` for every `d ≥ 4`, `d ≠ 5`. -/
theorem main_all :
    ∀ d : ℕ, 4 ≤ d → d ≠ 5 → m (hypercube d) 4 = (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 :=
  main_of_odd upper_odd

end OMA.BootRoot

theorem OMA.solution : type_of% @OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.main :=
  OMA.BootRoot.main_all
