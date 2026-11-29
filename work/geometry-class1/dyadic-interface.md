---
cursor:
  subagentId: "bc-27b4fe89-376d-5b98-8146-5d68610c78b8"
---

# geometry₁: interface for the structural count (`geom_height`)

From bc-27b4fe89 for bc-a3163677 (through bc-f51faa76). State: branch `cursor/tunnell-odd-geometry-class1-78b8`,
commit a670f7fc92; `master.lean` and `order.txt` in this folder are that commit's
`work/geometry-class1/master.lean` (445 KB, 105 sections, all compiling as a chain through `TunnellJoinedGeometric`;
tools `split.py`, `b.sh`, `sec.py`, `rep.py` in the same directory of the branch: `./b.sh <Section>` splits the
master into the lake library `Geo1` and builds the chain up to that section).

## What is already done in the dyadic block (do not redo)

- `TunnellTwoProjection.admits`, `filt`, `admits_iff` (criterion at 2), `TunnellTwoPrime` (prime above 2, `K2`).
- `TunnellToricLocalSign` (trimmed to `rotate`, `rotate_eq`, `lift4`, `shift4`, `redVec`, `redH`, `red_rot`,
  `redH_shift`, `red4`, `odd_units`, `smul_rotate`), `TunnellQuaternionToricSum` (`LocalGenerator`,
  `local_generator_exists`), `TunnellRamifiedTwoTable` (`V`, `four`, plus `four_int`, `bar`, `hmul_assoc`, `bar_mul`,
  `one_mul4`, `mul_one4` and generic `nr_prod`, `nr_bar` over any commutative ring), `TunnellDyadicOne` (your file).
- `TunnellRamifiedTwoOrder.unit_criterion`, `TunnellTwoProjectionTransport.pair_criterion` (below).
- `TunnellSphereFacts` (the lead's file, namespace `TunnellSphere`, with my `isRep`, `representatives`).
- `TunnellNormBalance`: `frame_step`, `tau`, `parity8`, `tau_step`, `tau_balance` (the genus balance, proved).

## What is wanted: the section `/- TunnellJoinedGeometric -/`

Replace the stub that is now in the master (same definitions, `geom_height` by `sorry`). Keep the definitions and
the statement of `geom_height` literally; everything else in the section is yours. It must import nothing but
the chain up to `TunnellNormBalance`. Rules of the checker apply (no `attribute`, `notation`, `macro`,
`native_decide`, double quotes; `set_option` only `maxHeartbeats`/`maxRecDepth`/`synthInstance.*` with `in`).
Write `a ≤ b` with spaces: `≤m`, `≤i` are tokens.

```lean
/- TunnellJoinedGeometric -/
section
namespace TunnellBrandt
open TunnellHurwitzFour Finset
noncomputable def normShell (m : ℕ) : Finset (H ℤ) :=
  let I := Icc (-(2*(m:ℤ))) (2*m)
  (I ×ˢ (I ×ˢ (I ×ˢ I))).filter (fun q => nr q=(m:ℤ))
lemma mem_normShell {m : ℕ} (q : H ℤ) : q∈normShell m ↔ nr q=(m:ℤ)      -- proved in the stub
end TunnellBrandt
namespace TunnellBrandtDoubleCoset
open TunnellBrandt TunnellHurwitzFour TunnellTwoProjectionTransport TunnellDyadicOne Finset
noncomputable section
def indicator (s x t : H4) : ℕ := if prod (prod (bar s) x) t∈orderUnits then 1 else 0
def raw (m : ℕ) (s t : H4) := ∑ q∈normShell m,indicator s (modFour q) t
end
end TunnellBrandtDoubleCoset
namespace TunnellDyadicGluing
open TunnellHurwitzFour TunnellToricSign TunnellToric TunnellShell TunnellToricClass TunnellBrandt TunnellBrandtDoubleCoset
open TunnellTwoProjection TunnellTwoProjectionTransport TunnellHurwitz TunnellDyadicOne
noncomputable section
open scoped Classical
def geom (d m : ℕ) (s t : Triple) := ((normShell m).filter fun q => admits d t s (hamZ q)).card
def U0 (m : ℕ) : ℚ := ((normShell m).card:ℚ)/24
def V0 (m : ℕ) : ℚ := ((raw m (rep 0) (rep 0):ℚ)-(raw m (rep 0) (rep 1):ℚ))/2
theorem geom_height (d : ℕ) (hsq : Squarefree d) (h8 : d%8=1) (h1 : 1<d) {m : ℕ} (hm : Odd m) :
    (∑ a : ↥(representatives d), ∑ b : ↥(representatives d), (geom d m a.val b.val:ℚ)) =
    (Fintype.card ↥(representatives d):ℚ)^2*U0 m+((∑ w∈representatives d, TunnellSphere.Phi w:ℤ):ℚ)^2*V0 m
end
end TunnellDyadicGluing
end
```

`rep`, `cl`, `orderUnits` are those of `TunnellDyadicOne`. I consume only `normShell`, `mem_normShell`, `geom`, `U0`,
`V0`, `geom_height` (then `phi_sum` turns ΣΦ into P/4, so U = U0/4 and V = V0/16 in H2).

## Definitions and statements it rests on (exact text in the master)

```lean
-- TunnellToric (section TunnellToricPeriod)
def isRep (v : Triple) : Prop := Odd v.1 ∧ 0<v.1 ∧ (0<v.2.1 ∨ (v.2.1=0 ∧ 0<v.2.2))
noncomputable def representatives (n : ℕ) : Finset Triple := (shell n).filter isRep
-- TunnellTwoProjection
def filt (d : ℕ) (v w : Triple) (q : Q) := (d:Q)*q+(TunnellHurwitz.pure) w*q*(TunnellHurwitz.pure) v
def admits (d : ℕ) (v w : Triple) (q : Q) := ∃ x∈J v w, ∃ y∈K2 v w, (d:Q)*q=x+2*y
theorem admits_iff {d : ℕ} {v w : Triple} (hv : v∈shell d) (hw : w∈shell d)
    (hd : d%4=1) {q : Q} (hq : q∈O) : admits d v w q ↔ ∃ b∈O, (1+(TunnellHurwitz.pure) w)*filt d v w q=8*b
-- TunnellToricSign
def LocalGenerator (v w : Triple) (q : H ℤ) : Prop :=
  Odd (nr q) ∧ TunnellHurwitz.pure w*hamZ q=hamZ q*TunnellHurwitz.pure v
lemma local_generator_exists {n : ℕ} (hn : n%4=1 ∧ 1<n) {v w : Triple} (hv : v∈shell n) (hw : w∈shell n) :
    ∃ q, LocalGenerator v w q
lemma smul_rotate {v w : Triple} {q : H ℤ}
    (h : TunnellHurwitz.pure w * hamZ q = hamZ q * TunnellHurwitz.pure v) : rotate q v=(nr q) • w
-- TunnellTwoProjectionTransport
theorem pair_criterion {d : ℕ} (hd : d%8=1) {v s t : Triple} (hv : v∈shell d) (hs : s∈shell d) (ht : t∈shell d)
    (hx : Odd v.1) (hy : (4:ℤ)∣v.2.1) (hz : (4:ℤ)∣v.2.2) {a b : H ℤ} (ha : LocalGenerator v s a) (hb : LocalGenerator v t b)
    {q : H ℤ} (hq : Odd (nr q)) :
    admits d t s (hamZ q) ↔ modFour (prod (prod (bar a) q) b)∈TunnellDyadicOne.orderUnits
-- TunnellNormBalance (the genus balance, proved: take it as given)
def tau (w : Triple) : ℤ := if (4:ℤ)∣w.2.1 then 1 else -1
lemma parity8 {d : ℕ} (h8 : d%8=1) {w : Triple} (hw : w∈shell d) (ho : Odd w.1) :
    w.2.1%4=0 ∧ w.2.2%4=0 ∨ w.2.1%4=2 ∧ w.2.2%4=2
theorem tau_balance {d : ℕ} (hs : Squarefree d) (h8 : d%8=1) (h1 : 1<d) : ∑ w∈representatives d, tau w=0
-- TunnellSphere (lead's file): Phi, odd_sum, parity; TunnellThreeSquares.shell_nonempty (d) (hd : d%4=1)
-- from the even file, still in the master before this section: TunnellHurwitzFour.global_iff, global_units_card,
-- TunnellToric.norm_ham, TunnellRamifiedTwoOrder.ham_injective, TunnellTwoProjectionTransport.ham_bar
```

## Plan of proof (as I would have done it; change freely)

1. Port from the even `TunnellBrandtDoubleCoset` (lines 8080 to 8236): `red_bar`, `iso` (with your `coset_action`),
   `bcancel`, `bar_bar`, `sum_unit`, `global_prod`, `global_right`, `raw_reps`
   (`raw m s t = raw m (rep (cl s)) (rep (cl t))` from `orbit_rep`).
2. `raw_symm : raw m s t = raw m t s` (reindex q ↦ bar q; `order_bar`, `bar_mul`, `bar_bar`).
3. `average_table (i j) (x∈units) : ∑ h∈globalUnits, indicator (rep i) (prod h x) (rep j) = if cl (prod x (rep j))=i then 4 else 0`
   (even `average_table` with `orbit_rep`, `coset_action`, `global_right`, then `stabilizer`). Hence
   `6*raw m (rep i) (rep j) = #{q∈normShell m : cl (prod (modFour q) (rep j))=i}` and the column sums
   `∑ i, 6*raw m (rep i) (rep j) = (normShell m).card`.
4. Norm condition: `raw m (rep i) (rep j)=0` unless `nr (rep i)*(m:ZMod 4)*nr (rep j)=1` (`order_nr`, `nr_prod`, `nr_bar`).
5. Algebra: for symmetric B with column sums n, the zero pattern of 4 (blocks {0,1}, {2,3}; equal blocks when
   m ≡ 1, different when m ≡ 3 mod 4) and a class map c with Σψ(c) = 0, Σφ′(c) = 0:
   Σ_{a,b} B(c a)(c b) = (card)²·n/4 + (B 0 0 − B 0 1)/2·(Σφ(c))².
   (Substitute B₁₀ = B₀₁, B₀₀ = B₁₁ = n − B₀₁, B₂₂ = B₃₃ = n − B₂₃, w₃ = w₂, w₀ = 2w₂ − w₁, then `ring`.)
6. `geom d m s t = raw m (modFour a) (modFour b)` by `pair_criterion` (as the even `geom_entry`), for an aligned
   base v: `tau_balance` and non-emptiness give a representative with 4 ∣ v₂, hence 4 ∣ v₃ (`parity8`).
7. With c a := cl (modFour (g a)), g a a local generator from v to a: ψ(c a) = tau a (`cl_norm`, `norm_class`),
   φ(c a) = Φ(a)·Φ(v) (`class_of_point`, `Phi_eq`, `base_table`), φ′(c a) = −Φ′(a)·Φ(v)·χ(v₁)
   (`class_of_point`; χ(nr g) = −1 where Φ′ ≠ 0), and ΣΦ′ = 0 by `TunnellSphere.odd_sum` applied to
   `fun w => Phi' (redVec w)` (symmetries from `Phi'_eq`).
