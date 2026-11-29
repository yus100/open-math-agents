---
cursor:
  subagentId: "bc-27b4fe89-376d-5b98-8146-5d68610c78b8"
---

# geometry₁ (`O.H4.R1.H1.R1.H2`): port map and section status

Owner: bc-27b4fe89. Branch: `cursor/tunnell-odd-geometry-class1-78b8` (fork, based on
`cursor/tunnell-odd-central-value-efdc` at 97ae83eb1e). Template: the even proof
`proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean` (line numbers below refer to it).
Working modules: `.oma/formal-conjectures/Geo1/` on the VM, committed under `work/geometry-class1/` on the branch,
copied here as they compile (see "Status" at the end).

## Three findings that change the plan

1. **U and V need not be σ/4 and a_f/8.** The frozen H2 only asks `∃ U V`. I take
   `U m = #{q Hurwitz, norm m}/96` and `V m = γ(m)/32`, where `γ(m) = raw_m(r₀,r₀) − raw_m(r₀,r₁)` is a
   difference of two raw coset counts. Then the geometry step needs only the *structure* of the count
   (it depends on the double cosets only; a norm condition; symmetry under conjugation; each row sums to
   #S_m/6), not the values 24σ(m) and 24a_f(m). Consequence: the whole eta/four-squares machinery of the even
   file drops out (`TunnellCMLComplete` 354 lines, `TunnellJacobiOdd/Two/FourSquares` 290, `TunnellTriangular`,
   `TunnellQuaternionTheta`, the eta part of `TunnellQuaternion` in `TunnellJoinedGeometric` about 400,
   `TunnellQuaternionUnits/Residue/Classes` 190, the weight part of `TunnellShell`, `TunnellTestVector` 127):
   about 1500 lines, 85 KB. The 512 KiB cap is then not a concern, and no split is needed.
   Derivation: with B(i,j) the count from class i to class j, (a) B(i,j) = 0 unless ψⱼ = ψᵢχ₋₄(m);
   (b) Σⱼ B(i,j) = #S_m/6; (c) B symmetric. So B = (#S/24)(1+ψᵢψⱼχ₋₄(m)) + (γ/2)φᵢφⱼ + (γ′/2)φ′ᵢφ′ⱼ + δ(φᵢφ′ⱼ+φ′ᵢφⱼ)
   and Σ over pairs of classes = H²·#S/24 + (γ/2)(Σφ)², because Σψ = 0 and Σφ′ = 0.
2. **Criterion for the class-1 gluing lattice** (checked, `numerics/chk1.py`: summed over pairs of
   representatives it gives H²σ(m) + (P²/8)a_f(m) for N = 17, 33, 41, 57, 65, m ≤ 13):
   `admits N v w q ⟺ (1 + x_w)·(N·q + x_w·q·x_v) ∈ 8O`, where `admits` now means
   N·q = x + 2y with x ∈ J v w and y ∈ 𝔓_w·J(−v) w (𝔓 = (2, 1+√−N), the prime above 2). The even criterion was
   `2d·q + x_w q x_v ∈ 8O`. For an aligned base point (v₁ odd, 4 ∣ v₂, 4 ∣ v₃) the table modulo 8 gives
   `q.2.2.1 ≡ 0 ∧ q.2.2.2 ≡ 0 mod 4` (checked over all of (ℤ/8)⁴, `numerics/chk2.py`), i.e. unit group
   {(A,B,0,0), A+B odd} as in the brief; 4 double cosets of 48 elements, norms 1, 3, 1, 3 modulo 4.
3. **The 2-torsion of the class group is not indexed by the divisors of N.** Even case: classes of
   ram(a), a ∣ d, are exactly the 2^t ambiguous classes, and the 2^t orders glue(a) match them. Class 1: ram(a)
   and ram(N/a) are in the same class, so the divisors of N give a subgroup of index 2, each class twice; the
   other coset is 𝔓 times it. The traced theta sums over the 2^t orders glue(a), a ∣ N, so the count of a pair
   (A,B) is Σ_{a∣N} geom(B·ram a, A·ram a). This equals the sum over the full 2-torsion fibre because
   geom(B𝔓, A𝔓) = geom(B, A) (the uniformizer normalises both O and the level order; proof: q ↦ ḡqh/2 with
   g, h intertwiners of norm 2, using the even file's `half_integral`). New lemma `twist_invariant`; the
   equivalence `ambigEquiv` becomes a ↦ cls(𝔓^{ε(a)}·ram a) with ε(a) = [p₀ ∣ a] for a fixed prime p₀ ∣ N.

No hypothesis is missing in H2 (point 3 of the lead's note): N > 1 gives a prime p₀ ∣ N, units ±1, free
involution on the sphere, nontrivial genus character.

## Statements wanted from the dyadic module (bc-a3163677)

Vocabulary of the even file: `H R`, `prod`, `nr`, `bar`, `modFour`, `units`, `globalUnits`, `V x y z = (-z,x-z,y-z,2z)`,
`rotate`, `redVec`, `normShell`. Only finite tables are needed; **the eigen-identities (values σ, a_f) are not**.

- S1 `orderUnits := {(A,B,0,0) : A+B odd}`; closed under `prod`, `bar`, inverses; `nr u = 1` on it.
- S2 kernel: for x : ZMod 8 odd, k l : ZMod 2, q : H (ZMod 8), with v := V x (4k) (4l):
  `prod ((1,0,0,0)+v) (q + prod (prod v q) v) = 0 ↔ four q.2.2.1 = 0 ∧ four q.2.2.2 = 0`; and for t ∈ units,
  `t.2.2.1 = 0 ∧ t.2.2.2 = 0 ↔ t ∈ orderUnits`.
- S3 double cosets: `cl : H4 → Fin 4`, `rep : Fin 4 → H4` with
  `∀ s ∈ units, ∃ a ∈ globalUnits, ∃ u ∈ orderUnits, prod (prod a (rep (cl s))) u = s`;
  `∀ s ∈ units, cl s ∈ {0,1} ↔ nr s = 1`; each class has 48 elements (or: Σ_{t∈units} [x·t ∈ orderUnits] = 8).
- S4 class of a sphere point: for v = (x, 4k, 4l), x odd, q : H ℤ of odd norm with first coordinate of
  w := rotate q v odd: `cl (modFour q)` as an explicit function of `redVec w` (mod 8), in the form
  φ(modFour q) = ±Φ(w), φ′(modFour q) = ±Φ′(w) with signs depending on v only, where
  Φ(w) = (−1)^{(w₂+w₃)/4} if 4 ∣ w₂, w₃ and 0 otherwise, Φ′ supported on w₂ ≡ w₃ ≡ 2 mod 4 with
  Φ′(w₁,w₂,−w₃) = −Φ′(w); Φ, Φ′ invariant under odd scalars and under the sign changes (w₁,−w₂,−w₃), (−w₁,w₂,−w₃).
  Also: for v, w with first coordinate odd and N ≡ 1 mod 8, q of odd norm with rotate q v = nr q • w:
  (4 ∣ w₂ ↔ 4 ∣ v₂) ↔ nr q ≡ 1 mod 4.
If the module is late I do S1 to S4 myself (they are `decide` tables); tell me which of them it already has.

## Sections

Legend: U = unchanged text (shareable verbatim); T = only the hypothesis `n%4=2` threaded as `n%4=1`
(shareable once invertibility replaces it, see below); D = dictionary change (2d → N, 4 → 8, modulus d → N);
N = new mathematics; X = dropped.

| even section (line) | class 1 | note |
|---|---|---|
| IdealHNF (21) | U | no parity used |
| IdealInverse (192) | T* | `primitive_coeffs`, `times_conj`: the only place where parity gives I·conj I = (norm); p = 2 case becomes b²+1 ≢ 0 mod 4 |
| HurwitzFour (295) | U/N | coordinates, `prod`, `units`, `globalUnits`, `modFour`, `box` kept; `orderUnits`, orbits → N (4 double cosets) |
| HurwitzOrder (491), HurwitzEmbeddings (748), ToricIntertwiners (930) | U | |
| Shell (594) | U/X | `Triple`, `shell`, `rot` kept; weights and `b` dropped |
| HurwitzOptimal (822) | T* | `optimal` needs n ≢ 3 mod 4 (class 3: false, see their brief) |
| QuaternionSplit/Line/Lift/Model/Orbit (981–1457), ShellFibers, QuaternionIncidence, ToricOddLocal (1499) | U | odd primes only |
| ToricTwoLocal (1602) | N small | odd-norm intertwiner: uniformizer 1+√−N, norm 2·odd |
| IdealGroupoid (1678) | T | |
| TestVector (1768) | X | replaced by Σ_reps Φ = P/4 (elementary) |
| ToricOrbits (1895) | U | |
| ToricPeriod (1974) | N | representatives v₁ odd, v₁>0, (v₂>0 ∨ (v₂=0 ∧ v₃>0)); one odd coordinate; h = 2·#reps |
| ToricIdealClass (2090), IdealTorsor (2242), EmbeddedIdeals (2378) | T | |
| QuadraticIdealNorm (2499), IdealDivisorCount (2572) | T, U | |
| CMLComplete (2636) | X | |
| RankinCoeff/Roots/HNF/IdealCount (2990–3268) | D | character (−N/·) on odd m; 2 is ramified: x² ≡ −N mod 4 has no root |
| IdealGenerators, IdealRepresentations, ClassThetaCount (3272–3488) | T | units ±1 for N ≥ 2 |
| IdealTheta (3492) | U | |
| IdealThetaExpansion … IntertwinerTheta (3568–3918) | T/D | |
| CMGluing (3922) | U | |
| ProperClassGroup (3993) | T | |
| AmbiguousClass (4077) | N small | stable HNF: b = 0, a ∣ N, or a = 2b (the 𝔓 family) |
| GenusCharacter (4160) | T | plus N: the character χ₋₄ of the valence (for ψ) |
| Selling (4251) | U | |
| ThreeSquares (4485) | N small | auxiliary prime p ≡ 2N−1 mod 4N; works for N ≡ 1 mod 4 |
| GenusPrimes (4577) | D | q ≡ 1 or 3 mod 4 according to ∏ε; gives a split prime ≡ 3 mod 4 for the ψ balance |
| RamifiedClasses (4652), GenusMap (4728), PrincipalGenus (4798) | D/N | 𝔓; cover by ram a and 𝔓·ram a; bound 2^t by a ↔ N/a |
| PairComponents (4866), AntiGenus (4923) | U | |
| ReferenceGenus (4996) | N small | reference ideal 𝔓·C₀, characters (−2/p) |
| RamifiedPlane, OddDiscriminant, RamifiedLines, AllRamifiedLines (5041–5217) | U | |
| RamifiedSwitch (5220), SwitchComponents (5316) | T/D | |
| FilteredGlue (5400) | N small | `binary v = J v v ⊔ 2·𝔓·J v (−v)` |
| IdealGluings (5472) | T/D | |
| TwoProjection (5554) | N | criterion of finding 2 |
| OddGlueCoordinates (5617) | D | 4 → 8 |
| GlueMaximal (5694), BinaryPairModel (5815), FramedGlue (5908) | D/N small | `pairL` with 𝔓 |
| IdealFormBasis (5769), GluePacket (5987) | U | |
| IntegralPacket (6074), GlueIsometry (6150), GlueNorms (6238), GeometricPacket (6278) | D | value = valence + 8·valence |
| QuaternionUnits, QuaternionResidue, QuaternionClasses, JacobiOdd/Two/FourSquares (6388–7105) | X | finding 1 |
| ToricLocalSign (6530), QuaternionToricSum (7109), RamifiedTwoTable/Order (7173, 7213) | N | S2, S4; aligned base point from the ψ balance |
| TwoProjectionTransport (7308) | D | same transport, prefactor (1+x) commutes through |
| JoinedGeometric (7387): Triangular, QuaternionTheta, eta | X | |
| JoinedGeometric: Brandt, BrandtDoubleCoset, DyadicGluing | N | structural count (finding 1), `geom_height` |
| GeometricCoefficient (8291) | D | |
| RamifiedFrameFiber (8364), LineCoefficient (8448) | N small | finding 3 |
| UniformBasis (8527), TraceChoices (8621) | D | compatibility with (−2/p) |
| RectangularClasses … DensityTrace (8711–9147) | D | form coefficient N, modulus N, κ = 8 |
| OddTraceHeight … PublicGeometric (9150–9579) | D | witnesses of finding 1 |

### Shareable with class 3 (order of conductor 2)

- Verbatim (U): IdealHNF, HurwitzOrder, HurwitzEmbeddings, ToricIntertwiners, the Quaternion* local sections at
  odd p, ToricOrbits, IdealTheta, CMGluing, Selling, PairComponents, AntiGenus, RamifiedPlane, OddDiscriminant,
  RamifiedLines, AllRamifiedLines, IdealFormBasis, GluePacket, RankOnePacket, PlaneDensity.
- After replacing the parity hypothesis by invertibility (T): everything that uses `h2` only through
  `norm_conjugate` (I·conj I = (norm I)). In my port `h2 : n%4=1` is used directly only in `primitive_coeffs`
  (T*), `optimal` (T*), `odd_intertwiner`, `parity_type`, `stable_hnf`, the Rankin root counts at 2 and the
  three-squares/genus primes; I keep it as one named hypothesis so that the uses are easy to find. I do not
  restate the layer for a general invertibility predicate (it would change the type of every ideal argument).
- Class-specific: everything marked N.

## Status

Updated Nov 29, 11:45 AM PT. **Done: the step proof passes the official check.**
Branch `cursor/tunnell-odd-geometry-class1-78b8`, commit 879b024b34:
`proofs/CongruentNumber.Tunnell_odd.R3.H4.R1.H1.R1.H2.lean`, 472,135 bytes (cap 524,288), no `sorry`.
`OMA_FC=$PWD/.oma/formal-conjectures tools/check.sh proofs/CongruentNumber.Tunnell_odd.R3.H4.R1.H1.R1.H2.lean /tmp/verdict.json`
gives `"verdict": "accepted"`, reason `kernel accepted; axioms within propext, Classical.choice, Quot.sound`;
wall time 117 to 134 s on 8 cores (three runs); peak resident memory of the `lean` process 12.6 GB, of which
5.9 GB anonymous and 6.7 GB file-backed (the mapped Mathlib oleans).
In this folder: `master.lean` (identical to the proof file; one `/- Section -/` marker per section),
`order.txt`, `dyadic-interface.md`, `TunnellJoinedGeometric.lean` (bc-a3163677), `DyadicOne.lean`,
`SphereFacts.lean`, `numerics/`. On the branch: `work/geometry-class1/` (master, `split.py`, `b.sh`, `sec.py`, `rep.py`).

| block | sections | state |
|---|---|---|
| ideal layer | IdealHNF … IdealDivisorCount, Rankin*, IdealGenerators … IntertwinerTheta, CMGluing, ProperClassGroup | compile |
| genus theory | AmbiguousClass, GenusCharacter, Selling, ThreeSquares, GenusPrimes, RamifiedClasses (with 𝔓 and `ramK`), GenusMap, PrincipalGenus | compile |
| local at odd p | Quaternion*, ToricOddLocal, PairComponents, AntiGenus, RamifiedPlane, OddDiscriminant, RamifiedLines, AllRamifiedLines, RamifiedSwitch, SwitchComponents | compile |
| prime above 2 | TwoPrime (`P2`, `K2`, `mem_K2`), TwoProjection (criterion `admits_iff`) | compile |
| gluing | FilteredGlue, IdealGluings, OddGlueCoordinates, GlueMaximal, IdealFormBasis, BinaryPairModel, FramedGlue, GluePacket, IntegralPacket, GlueIsometry, GlueNorms, GeometricPacket | compile (factor 8) |
| dyadic | ToricLocalSign (trimmed), QuaternionToricSum, RamifiedTwoTable, DyadicOne (bc-a3163677), RamifiedTwoOrder (`unit_criterion`), TwoProjectionTransport (`pair_criterion`) | compile |
| sphere and balance | SphereFacts (lead), NormBalance (`frame_step`, `tau_balance`) | compile |
| structural count | JoinedGeometric (`normShell`, `raw`, `geom`, `U0`, `V0`, `geom_height`) | compile (section by bc-a3163677) |
| trace tail | GeometricCoefficient (with `twist_geom`: twist by 𝔓 preserves the count), RamifiedFrameFiber (`ambigEquiv` over the full 2-torsion), LineCoefficient, ReferenceGenus (characters (−2/p)), UniformBasis, TraceChoices, Rectangular*, LineIntegral, AnalyticLine, *Density*, OddTraceHeight, TraceDegree, TraceSeries, TraceHeight | compile |
| public | SignedFinite (`shellPeriod` = 4ΣΦ), WindingTraceSource, PublicMoment (h = 2·#representatives, θ), PublicRectangle, PublicGeometric (`result` with U = U0/4, V = V0/16) | compile |

Dropped from the even file: CMLComplete, TestVector, QuaternionUnits/Residue/Classes, Jacobi*, WaldspurgerLocal, the
eta part of JoinedGeometric, the even `orderUnits`/orbit tables of HurwitzFour, the weights of Shell.

Sections a class-3 port can take verbatim from `master.lean`: those marked U in the table above; they are
unchanged from the even file except for `(2*d)` → `d` where the even file had it.
