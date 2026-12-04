import OMAStatements.S_oeis_a394410
import Mathlib

-- Problem: A394410: a(1) = 1, a(2) = 3, a(n) = (a(n-1)^2 + a(n-2)^2)/2. Conjecture of Thomas Ordowski (via A056826):
-- if a(n) is prime, then (a(n)^a(n) + 1)/(a(n) + 1) is prime.
-- This file DISPROVES it: a(10) is prime (62 digits) and (a(10)^a(10) + 1)/(a(10) + 1) has a proper divisor of 72
-- digits. It is the counterexample to the same conjecture stated for A056826 (there the term is b(9)).
-- Credit: @yus100
-- Earlier public work on this problem: the conjecture is T. Ordowski's (OEIS A056826, comment of Jul 29 2013),
-- where the entry also records that b(9) is prime. On the registry, other authors' public notes report searches for
-- a factor of (p^p+1)/(p+1), p = b(9), without success (q up to 2*10^9*p + 1), state the plan to refute the
-- conjecture at the ninth term by a factor, and claim Lean results on the primality of the ninth term and on the
-- arithmetic progression in which any prime divisor lies; for this row (the same conjecture, where the term is
-- a(10) = b(9)) reductions are on main with six steps in three layers, all open. No factor and no disproof was
-- public where we could read (the entry through the OEIS mirror; the registry as read for us on Dec 4 2026, 01:03
-- to 01:06 UTC). The factor q = 4*17726798566*p + 1 was found by our own search on Dec 4 2026, 00:42 UTC. The
-- primality of p is proved here by a Pratt certificate through Mathlib's Lucas test.

/-!
# A counterexample to Ordowski's conjecture, in the form of A394410

The term `a 10` of the sequence is the prime

  `P = 10432944231518126190458416657023933731548823182242327927044209`,

and `(P ^ P + 1) / (P + 1)` is divisible by

  `Q = 4 * 17726798566 * P + 1 = 739770803369733965424101213113449529200394830983843421446516146879217177`,

so it is not prime. The file proves, in this order:

* `powMod_eq`: `powMod a m f e = a ^ e % m` for `e < 2 ^ f`, where `powMod` is binary powering with a fuel argument;
  the kernel evaluates it on literals (`decide +kernel`), so no power is ever written out.
* `pratt`: Lucas' test (`lucas_primality` of Mathlib) for a number `n` with witness `a` and the complete list `L` of
  the prime powers of `n - 1`; the numerical conditions are the Boolean `prattCheck`.
* `prime_1013`, ..., `prime_P`: the 19 numbers of a Pratt chain for `P`, in increasing order; the prime
  factors below 1000 are checked by `norm_num`.
* `not_prime_quot`: if `1 < q`, `q` is coprime to `p + 1`, `p ^ p % q = q - 1` and `(p + 1) q < p ^ 3` for an odd
  `p ≥ 3`, then `(p ^ p + 1) / (p + 1)` is not prime. Indeed `p + 1` divides `p ^ p + 1`, so `q` divides the quotient;
  were the quotient prime it would equal `q`, and then `p ^ p + 1 = (p + 1) q < p ^ 3 ≤ p ^ p`.
* `a_ten`: the value of the sequence, and the disproof.

The primality of `Q` is not used.
-/

namespace OMA.A394410

/-- `powMod a m f e = a ^ e % m` when `e < 2 ^ f`: binary powering with fuel `f`, evaluated by the kernel. -/
def powMod (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then powMod a m f (e / 2) * powMod a m f (e / 2) % m
    else powMod a m f (e / 2) * powMod a m f (e / 2) % m * a % m

theorem powMod_eq (a m : ℕ) : ∀ f e : ℕ, e < 2 ^ f → powMod a m f e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this
    simp [powMod]
  | succ f ih =>
    intro e he
    unfold powMod
    by_cases h0 : e = 0
    · subst h0
      simp
    · rw [if_neg h0]
      have hlt : e / 2 < 2 ^ f := by
        rw [pow_succ] at he
        omega
      rw [ih _ hlt]
      by_cases h2 : e % 2 = 0
      · rw [if_pos h2]
        have he2 : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he2, pow_add]
        exact (Nat.mul_mod _ _ _).symm
      · rw [if_neg h2]
        have he2 : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [he2, pow_succ, pow_add]
        rw [Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)) a m, Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m]
        simp [Nat.mul_mod]

theorem pow_mod_of {a m f e r : ℕ} (hf : e < 2 ^ f) (h : powMod a m f e = r) : a ^ e % m = r := by
  rw [← powMod_eq a m f e hf]
  exact h

/-! ### Pratt certificates -/

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | x :: L => x.1.Prime ∧ AllPrime L

theorem allPrime_mem : ∀ {L : List (ℕ × ℕ)}, AllPrime L → ∀ x ∈ L, x.1.Prime
  | [], _, x, hx => by simp at hx
  | y :: L, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact h.1
    · exact allPrime_mem h.2 x hx'

/-- A prime dividing a product of prime powers is one of the primes. -/
theorem prime_dvd_list {q : ℕ} (hq : q.Prime) :
    ∀ L : List (ℕ × ℕ), AllPrime L → q ∣ (L.map fun x => x.1 ^ x.2).prod → ∃ x ∈ L, q = x.1
  | [], _, h => by
    have h1 : q = 1 := by simpa using h
    exact absurd h1 hq.one_lt.ne'
  | x :: L, hp, h => by
    rw [List.map_cons, List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h2
    · exact ⟨x, List.mem_cons_self, (Nat.prime_dvd_prime_iff_eq hq hp.1).1 (hq.dvd_of_dvd_pow h1)⟩
    · obtain ⟨y, hy, e⟩ := prime_dvd_list hq L hp.2 h2
      exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

/-- The decidable part of a Pratt certificate for `n`: witness `a`, fuel `f`, and the list `L` of the prime powers
whose product is `n - 1`. -/
def prattCheck (n a f : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  decide (1 < n) && decide (n < 2 ^ f) && decide ((L.map fun x => x.1 ^ x.2).prod = n - 1) &&
    decide (powMod a n f (n - 1) = 1) && L.all fun x => decide (powMod a n f ((n - 1) / x.1) ≠ 1)

/-- Lucas' test in Pratt's form (Mathlib's `lucas_primality`). -/
theorem pratt (n a f : ℕ) (L : List (ℕ × ℕ)) (hL : AllPrime L) (h : prattCheck n a f L = true) : n.Prime := by
  simp only [prattCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hn, hf⟩, hprod⟩, h1⟩, hd⟩ := h
  have hlt : ∀ e : ℕ, e ≤ n - 1 → e < 2 ^ f := fun e he => by omega
  have key : ∀ e : ℕ, ((a : ZMod n)) ^ e = ((a ^ e % n : ℕ) : ZMod n) := fun e => by
    rw [ZMod.natCast_mod, Nat.cast_pow]
  apply lucas_primality n (a : ZMod n)
  · rw [key, pow_mod_of (hlt _ le_rfl) h1, Nat.cast_one]
  · intro q hq hqd
    rw [← hprod] at hqd
    obtain ⟨x, hx, rfl⟩ := prime_dvd_list hq L hL hqd
    intro hone
    rw [key] at hone
    have h2 : a ^ ((n - 1) / x.1) % n % n = 1 % n := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).1
      rw [hone, Nat.cast_one]
    rw [Nat.mod_mod, Nat.mod_eq_of_lt hn] at h2
    exact hd x hx ((powMod_eq a n f _ (hlt _ (Nat.div_le_self _ _))).trans h2)

/-! ### The quotient is not prime -/

/-- If `q > 1` is coprime to `p + 1`, `p ^ p ≡ -1 (mod q)` and `(p + 1) q < p ^ 3`, then `(p ^ p + 1) / (p + 1)`
is not prime: `q` divides it and is neither `1` nor the quotient itself. -/
theorem not_prime_quot (p q f : ℕ) (hp : 3 ≤ p) (hodd : p % 2 = 1) (hq : 1 < q) (hf : p < 2 ^ f)
    (hpow : powMod p q f p = q - 1) (hcop : Nat.Coprime q (p + 1)) (hlt : (p + 1) * q < p ^ 3) :
    ¬ ((p ^ p + 1) / (p + 1)).Prime := by
  intro hN
  have hdvd : p + 1 ∣ p ^ p + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow p 1 (Nat.odd_iff.2 hodd)
    rwa [one_pow] at h
  have hpp : p ^ p % q = q - 1 := pow_mod_of hf hpow
  have hq2 : q ∣ p ^ p + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hpp, Nat.mod_eq_of_lt hq, Nat.sub_add_cancel (le_of_lt hq), Nat.mod_self]
  have hmul : (p + 1) * ((p ^ p + 1) / (p + 1)) = p ^ p + 1 := Nat.mul_div_cancel' hdvd
  have hqN : q ∣ (p ^ p + 1) / (p + 1) := by
    rw [← hmul] at hq2
    exact hcop.dvd_of_dvd_mul_left hq2
  rcases (Nat.dvd_prime hN).1 hqN with h1 | h2
  · omega
  · rw [← h2] at hmul
    have h3 : p ^ 3 ≤ p ^ p := Nat.pow_le_pow_right (by omega) hp
    have h4 : p ^ p + 1 < p ^ 3 := by
      rw [← hmul]
      exact hlt
    omega

/-! ### The Pratt chain of `P` -/

/-- The term of the sequence at which the conjecture fails. -/
def P : ℕ := 10432944231518126190458416657023933731548823182242327927044209

/-- A divisor of `(P ^ P + 1) / (P + 1)`: `Q = 4 * 17726798566 * P + 1`. -/
def Q : ℕ := 739770803369733965424101213113449529200394830983843421446516146879217177

theorem prime_1013 : Nat.Prime 1013 :=
  pratt 1013 3 11 [(2, 2), (11, 1), (23, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro (by norm_num) trivial)))
    (by decide +kernel)

theorem prime_1913 : Nat.Prime 1913 :=
  pratt 1913 3 12 [(2, 3), (239, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) trivial))
    (by decide +kernel)

theorem prime_2347 : Nat.Prime 2347 :=
  pratt 2347 3 13 [(2, 1), (3, 1), (17, 1), (23, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro (by norm_num) (And.intro (by norm_num) trivial))))
    (by decide +kernel)

theorem prime_9973 : Nat.Prime 9973 :=
  pratt 9973 11 15 [(2, 2), (3, 2), (277, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro (by norm_num) trivial)))
    (by decide +kernel)

theorem prime_12941 : Nat.Prime 12941 :=
  pratt 12941 2 15 [(2, 2), (5, 1), (647, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro (by norm_num) trivial)))
    (by decide +kernel)

theorem prime_22921 : Nat.Prime 22921 :=
  pratt 22921 7 16 [(2, 3), (3, 1), (5, 1), (191, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro (by norm_num) (And.intro (by norm_num) trivial))))
    (by decide +kernel)

theorem prime_30391 : Nat.Prime 30391 :=
  pratt 30391 3 16 [(2, 1), (3, 1), (5, 1), (1013, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro (by norm_num) (And.intro prime_1013 trivial))))
    (by decide +kernel)

theorem prime_1558409 : Nat.Prime 1558409 :=
  pratt 1558409 3 22 [(2, 3), (83, 1), (2347, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro prime_2347 trivial)))
    (by decide +kernel)

theorem prime_1941151 : Nat.Prime 1941151 :=
  pratt 1941151 3 22 [(2, 1), (3, 1), (5, 2), (12941, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro (by norm_num) (And.intro prime_12941 trivial))))
    (by decide +kernel)

theorem prime_3116819 : Nat.Prime 3116819 :=
  pratt 3116819 2 23 [(2, 1), (1558409, 1)]
    (And.intro Nat.prime_two (And.intro prime_1558409 trivial))
    (by decide +kernel)

theorem prime_11646907 : Nat.Prime 11646907 :=
  pratt 11646907 2 25 [(2, 1), (3, 1), (1941151, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro prime_1941151 trivial)))
    (by decide +kernel)

theorem prime_19616587 : Nat.Prime 19616587 :=
  pratt 19616587 2 26 [(2, 1), (3, 1), (11, 1), (29, 1), (37, 1), (277, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro (by norm_num) (And.intro (by norm_num) (And.intro
      (by norm_num) (And.intro (by norm_num) trivial))))))
    (by decide +kernel)

theorem prime_25929540419 : Nat.Prime 25929540419 :=
  pratt 25929540419 2 36 [(2, 1), (223, 1), (1913, 1), (30391, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro prime_1913 (And.intro prime_30391 trivial))))
    (by decide +kernel)

theorem prime_518590808381 : Nat.Prime 518590808381 :=
  pratt 518590808381 2 40 [(2, 2), (5, 1), (25929540419, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro prime_25929540419 trivial)))
    (by decide +kernel)

theorem prime_186239092314521 : Nat.Prime 186239092314521 :=
  pratt 186239092314521 15 49 [(2, 3), (5, 1), (7, 1), (41, 1), (827, 1), (19616587, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro (by norm_num) (And.intro (by norm_num) (And.intro
      (by norm_num) (And.intro prime_19616587 trivial))))))
    (by decide +kernel)

theorem prime_24467076893433443 : Nat.Prime 24467076893433443 :=
  pratt 24467076893433443 2 56 [(2, 1), (337, 1), (3116819, 1), (11646907, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro prime_3116819 (And.intro prime_11646907 trivial))))
    (by decide +kernel)

theorem prime_26003074547138051063 : Nat.Prime 26003074547138051063 :=
  pratt 26003074547138051063 5 66 [(2, 1), (7, 1), (9973, 1), (186239092314521, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro prime_9973 (And.intro prime_186239092314521
      trivial))))
    (by decide +kernel)

theorem prime_4669516433332080193964896543490122829 : Nat.Prime 4669516433332080193964896543490122829 :=
  pratt 4669516433332080193964896543490122829 2 123 [(2, 2), (7, 1), (83, 1), (149, 1), (518590808381, 1),
      (26003074547138051063, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro (by norm_num) (And.intro (by norm_num) (And.intro
      prime_518590808381 (And.intro prime_26003074547138051063 trivial))))))
    (by decide +kernel)

theorem prime_P : Nat.Prime P :=
  pratt P 7 204 [(2, 4), (3, 1), (83, 1), (22921, 1), (24467076893433443, 1),
      (4669516433332080193964896543490122829, 1)]
    (And.intro Nat.prime_two (And.intro (by norm_num) (And.intro (by norm_num) (And.intro prime_22921 (And.intro
      prime_24467076893433443 (And.intro prime_4669516433332080193964896543490122829 trivial))))))
    (by decide +kernel)

/-! ### The counterexample -/

theorem a_ten : OMA.S_oeis_a394410.a 10 = P := by decide +kernel

theorem not_prime_N : ¬ ((P ^ P + 1) / (P + 1)).Prime :=
  not_prime_quot P Q 204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A394410

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394410.main) := by
  intro h
  have hn := h 10 (by norm_num)
  rw [OMA.A394410.a_ten] at hn
  exact OMA.A394410.not_prime_N (hn OMA.A394410.prime_P)
