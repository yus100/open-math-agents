import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2

/-!
# No centraliser of order `8`: reduction to the two cases with `3` dividing the order

`main : H1 → H2 → H3` of `R2`. Parts, in order: Prelude, MC, Counting, BR, Roots, Top, Counting2, CaseQ, Mod, IrrS, PG, ModTools, QR, M4, Block, M8, M8TwoC5, M8Two, Cfg, NC, O1, Red.

The file has no definitions. The module configuration and the two M4 situations are the components
`Cfg.1`, `Cfg.2.1`, `Cfg.2.2` of a predicate variable `Cfg`, with the instance `Cfg_def : Fact …` stating
their defining equivalences (`ModCfg.out`, `ModCfg.intro`, `M4Base.*`, `M4Cfg.*` unfold them); `cfg_exists`
provides such predicates, and `main` instantiates the lemmas with them.
-/

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R1

open ConjugacyClassSizes
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2

variable {Cfg : ((H : Type) → [Group H] → (V : Type) → [CommGroup V] → (H →* MulAut V) → H → Prop) ×
    ((H : Type) → [Group H] → (V : Type) → [CommGroup V] → (H →* MulAut V) → H → H → Prop) ×
    ((H : Type) → [Group H] → (V : Type) → [CommGroup V] → (H →* MulAut V) → H → H → Prop)}
  [Cfg_def : Fact ((∀ (H : Type) [Group H] (V : Type) [CommGroup V] (act : H →* MulAut V) (x : H),
      Cfg.1 H V act x ↔ (Function.Injective act ∧ (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) → IsConj r₉ (r₉ ^ k₉)) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3) ∧
      (∀ v : V, v ^ 5 = 1) ∧ Nontrivial V ∧
      x ≠ 1 ∧ x ^ 8 = 1 ∧ (∀ v : V, act x v = v → v = 1) ∧
      Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 8 ∧
      (∀ (h : H) (v : V), act h v = v → ∀ k : ℕ, k.Coprime (orderOf h) → ∀ l : ℕ, l.Coprime 5 →
      ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l) ∧
      (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f → ∀ q₁ q₂ q₃ : Q,
      orderOf q₁ = 4 → orderOf q₂ = 4 → orderOf q₃ = 4 →
      Nat.card (Subgroup.centralizer ({q₁} : Set Q)) = 4 →
      Nat.card (Subgroup.centralizer ({q₂} : Set Q)) = 4 →
      Nat.card (Subgroup.centralizer ({q₃} : Set Q)) = 4 →
      ¬ IsConj q₁ q₂ → ¬ IsConj q₁ q₃ → ¬ IsConj q₂ q₃ → False) ∧
      (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f →
      16 * Nat.card {q : Q // 4 ∣ orderOf q} < 11 * Nat.card Q))) ∧
    (∀ (H : Type) [Group H] (V : Type) [CommGroup V] (act : H →* MulAut V) (x s : H),
      Cfg.2.1 H V act x s ↔ (Cfg.1 H V act x ∧ orderOf x = 4 ∧ Nat.card (Subgroup.centralizer ({x} : Set H)) = 8 ∧ s ∈ Subgroup.centralizer ({x} : Set H) ∧ s ∉ Subgroup.zpowers x ∧ s ^ 2 = 1)) ∧
    (∀ (H : Type) [Group H] (V : Type) [CommGroup V] (act : H →* MulAut V) (x s : H),
      Cfg.2.2 H V act x s ↔ (Cfg.2.1 H V act x s ∧ IsPGroup 2 H ∧ (∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W → act h w ∈ W) → W = ⊥ ∨ W = ⊤))))]

-- ===== Prelude =====

section Rationality
theorem isRational_of_ah {G : Type*} [Group G] [Fintype G]
  (h : HasDistinctConjClassSizes G) : (∀ (r₉ : G) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)) :=
 fun x _ hk => isConj_pow_of_coprime h x hk
theorem isConj_inv_of_rational {Q : Type*} [Group Q] [Finite Q]
  (hr : (∀ (r₉ : Q) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) (x : Q) : IsConj x x⁻¹ := by
 by_cases hx : x = 1
 ·subst hx; simp
 have hpos : 0 < orderOf x := orderOf_pos x
 have hne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx
 have hcop : (orderOf x - 1).Coprime (orderOf x) := by
  rw [Nat.coprime_comm]; have heq : orderOf x = (orderOf x - 1) + 1 := by omega
  conv_lhs => rw [heq]
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
 have hpow : x ^ (orderOf x - 1) = x⁻¹ := by
  apply mul_right_cancel (b := x)
  rw [<- pow_succ, show orderOf x - 1 + 1 = orderOf x by omega, pow_orderOf_eq_one,
   inv_mul_cancel]
 exact hpow ▸ hr x (orderOf x - 1) hcop
theorem isRational_quotient {Q : Type*} [Group Q] [Finite Q]
  (hr : (∀ (r₉ : Q) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) (K : Subgroup Q) [K.Normal] : (∀ (r₉ : (Q ⧸ K)) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)) := by
 classical
 intro q k hk; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K q; let f := QuotientGroup.mk' K
 let d := orderOf (f x); let n := orderOf x; have hd_pos : 0 < d := orderOf_pos (f x)
 have hn_pos : 0 < n := orderOf_pos x; have hdn : d ∣ n := orderOf_map_dvd f x
 let S := n.primeFactors.filter (fun p => ¬ p ∣ d)
 let m := ∏ p ∈ S, p
 have hcop_dm : d.Coprime m := by
  refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
  have hpf := (Finset.mem_filter.mp hp).1; have hnd := (Finset.mem_filter.mp hp).2
  exact (Nat.prime_of_mem_primeFactors hpf).coprime_iff_not_dvd.mpr hnd |>.symm
 let r := Nat.chineseRemainder hcop_dm k 1; have hr_mod_d : r.1 ≡ k [MOD d] := r.2.1
 have hr_mod_m : r.1 ≡ 1 [MOD m] := r.2.2
 have hcop_rn : r.1.Coprime n := by
  rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpr : p ∣ r.1 := hpd.trans (Nat.gcd_dvd_left _ _)
  have hpn : p ∣ n := hpd.trans (Nat.gcd_dvd_right _ _); by_cases hpd' : p ∣ d
  ·have hpk : p ∣ k := (Nat.ModEq.dvd_iff (hr_mod_d.of_dvd hpd') dvd_rfl).mp hpr
   have hgd : p ∣ k.gcd d := Nat.dvd_gcd hpk hpd'; rw [hk] at hgd; exact hp.not_dvd_one hgd
  ·have hpS : p ∈ S := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn_pos.ne'⟩, hpd'⟩
   have hpm : p ∣ m := Finset.dvd_prod_of_mem id hpS
   have hp1 : p ∣ 1 := (Nat.ModEq.dvd_iff (hr_mod_m.of_dvd hpm) dvd_rfl).mp hpr
   exact hp.not_dvd_one hp1
 have hconj := f.map_isConj (hr x r.1 hcop_rn); rw [map_pow] at hconj
 have hpow : (f x) ^ r.1 = (f x) ^ k := pow_eq_pow_iff_modEq.mpr hr_mod_d; exact hpow ▸ hconj
theorem isConj_of_zpowers_eq_of_rational {Q : Type*} [Group Q] [Finite Q]
  (hr : (∀ (r₉ : Q) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) {x y : Q} (hxy : Subgroup.zpowers x = Subgroup.zpowers y) :
  IsConj x y := by
 have hyx : y ∈ Subgroup.zpowers x := hxy ▸ Subgroup.mem_zpowers y
 have hxy' : x ∈ Subgroup.zpowers y := hxy.symm ▸ Subgroup.mem_zpowers x; obtain ⟨i, hi⟩ := hyx
 have hpos : 0 < orderOf x := orderOf_pos x
 let k : ℕ := (i % (orderOf x : ℤ)).toNat
 have hk_eq : x ^ k = y := by
  rw [<- hi, <- zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))]
  exact zpow_eq_zpow_iff_modEq.mpr (Int.mod_modEq i (orderOf x))
 obtain ⟨j, hj⟩ := hxy'; have hposy : 0 < orderOf y := orderOf_pos y
 let l : ℕ := (j % (orderOf y : ℤ)).toNat
 have hl_eq : y ^ l = x := by
  rw [<- hj, <- zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg j (by omega))]
  exact zpow_eq_zpow_iff_modEq.mpr (Int.mod_modEq j (orderOf y))
 have hkl : x ^ (k * l) = x ^ 1 := by
  rw [pow_mul, hk_eq, hl_eq, pow_one]
 have hmod : k * l ≡ 1 [MOD orderOf x] := pow_eq_pow_iff_modEq.mp hkl
 have hcop : k.Coprime (orderOf x) := by
  rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.dvd_one.mp
  have h1 : Nat.gcd k (orderOf x) ∣ k * l :=
   (Nat.gcd_dvd_left k (orderOf x)).trans (dvd_mul_right k l)
  exact (Nat.ModEq.dvd_iff (hmod.of_dvd (Nat.gcd_dvd_right k (orderOf x))) dvd_rfl).mp h1
 exact hk_eq ▸ hr x k hcop
theorem normalizer_zpowers_surjective_of_rational {Q : Type*} [Group Q] [Finite Q]
  (hr : (∀ (r₉ : Q) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) (x : Q) :
  Function.Surjective (Subgroup.zpowers x).normalizerMonoidHom := by
 let A := Subgroup.zpowers x; let a : A := ⟨x, Subgroup.mem_zpowers x⟩
 have gen (y : A) : ∃ i : ℤ, a ^ i = y := by
  obtain ⟨i, hi⟩ := y.2; exact ⟨i, Subtype.ext hi⟩
 intro e; let z : Q := e a
 have hgen : Subgroup.zpowers z = A := by
  refine le_antisymm (Subgroup.zpowers_le.mpr (e a).2) ?_; intro y hy
  obtain ⟨i, hi⟩ := gen (e.symm ⟨y, hy⟩)
  exact ⟨i, congrArg Subtype.val (show (e a) ^ i = ⟨y, hy⟩ by
   rw [<- map_zpow, hi, e.apply_symm_apply])⟩
 obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_of_zpowers_eq_of_rational hr hgen.symm)
 have hgN : g ∈ Subgroup.normalizer (A : Set Q) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  change (Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom = A; rw [MonoidHom.map_zpowers]
  change Subgroup.zpowers (g * x * g⁻¹) = A; rwa [hg]
 refine ⟨⟨g, hgN⟩, ?_⟩; apply MulEquiv.ext; intro y; obtain ⟨i, rfl⟩ := gen y; simp only [map_zpow]
 exact congrArg (fun b : A => b ^ i) (Subtype.ext hg)
theorem orderOf_mul_totient_dvd_card_of_rational {Q : Type*} [Group Q] [Finite Q]
  (hr : (∀ (r₉ : Q) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) (x : Q) :
  orderOf x * (orderOf x).totient ∣ Nat.card Q := by
 let A := Subgroup.zpowers x; let N := Subgroup.normalizer (A : Set Q)
 let f := A.normalizerMonoidHom
 have hker : A.subgroupOf N ≤ f.ker := by
  change A.subgroupOf N ≤ A.normalizerMonoidHom.ker; rw [Subgroup.normalizerMonoidHom_ker]
  intro y hy; exact A.le_centralizer hy
 have hi : f.ker.index = (orderOf x).totient := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (normalizer_zpowers_surjective_of_rational hr x),
   Subgroup.card_top, IsCyclic.card_mulAut, Nat.card_zpowers]
 have htot : (orderOf x).totient ∣ A.index := by
  rw [<- hi]
  exact (Subgroup.index_dvd_of_le hker).trans (Subgroup.relIndex_dvd_index_of_le A.le_normalizer)
 rw [<- A.card_mul_index, Nat.card_zpowers]; exact Nat.mul_dvd_mul_left _ htot
theorem card_sylow_two_le_eight_of_cyclic_index_two_of_rational {Q : Type*} [Group Q]
  [Finite Q] (hr : (∀ (r₉ : Q) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) (P : Sylow 2 Q) (A : Subgroup P) [IsCyclic A]
  (hi : A.index = 2) : Nat.card P ≤ 8 := by
 have hpc := A.card_mul_index; rw [hi] at hpc
 obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
 obtain ⟨n, hn⟩ := (P.isPGroup'.to_subgroup A).exists_card_eq; obtain _ | n := n
 ·rw [<- hpc, hn]; decide
 have hd := orderOf_mul_totient_dvd_card_of_rational hr ((x : P) : Q)
 rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hx, hn, Nat.totient_prime_pow_succ Nat.prime_two,
  show 2 - 1 = 1 by rfl, Nat.mul_one, <- pow_add] at hd
 have h := Nat.le_of_dvd (Nat.card_pos (α := P)) (P.pow_dvd_card_of_pow_dvd_card hd)
 rw [<- hpc, hn, <- pow_succ] at h
 have hle : n + 1 + n ≤ n + 1 + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
 have : n ≤ 1 := by omega
 interval_cases n <;> rw [<- hpc, hn] <;> decide
theorem center_card_two_of_small_centralizer_aux {P : Type*} [Group P] [Fintype P]
  (hp : IsPGroup 2 P) {x : P} (hP : 4 < Nat.card P)
  (hc : Nat.card (Subgroup.centralizer ({x} : Set P)) ≤ 4) :
  Nat.card (Subgroup.center P) = 2 := by
 let C := Subgroup.centralizer ({x} : Set P)
 have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
 have htwo := (Subgroup.center P).one_lt_card_iff_ne_bot.mpr hp.bot_lt_center.ne'
 have hle : Subgroup.center P ≤ C := Subgroup.center_le_centralizer _
 have hlt : Nat.card (Subgroup.center P) < 4 := by
  by_contra! hZ; have heq := Subgroup.eq_of_le_of_card_ge hle (hc.trans hZ)
  have hx : x ∈ Subgroup.center P := heq ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have htop : C = ⊤ := Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hx)
  change Nat.card C ≤ 4 at hc; rw [htop, Subgroup.card_top] at hc; omega
 rcases (hp.to_subgroup (Subgroup.center P)).card_eq_or_dvd with h | h <;> omega
theorem lift_order_through_center_two_aux {P : Type*} [Group P] [Fintype P]
  (hZ : Nat.card (Subgroup.center P) = 2) (a : P) {d : ℕ} (hd : 0 < d)
  (hq : orderOf (QuotientGroup.mk' (Subgroup.center P) a) = 4 * d)
  (hN : (Subgroup.zpowers (QuotientGroup.mk' (Subgroup.center P) a)).Normal) :
  orderOf a = 8 * d := by
 let Z := Subgroup.center P; let f := QuotientGroup.mk' Z
 have hs (z : P) (hz : z ∈ Z) : z ^ 2 = 1 := by
  have he := pow_card_eq_one' (x := (⟨z, hz⟩ : Z)); change Nat.card Z = 2 at hZ; rw [hZ] at he
  exact congrArg Subtype.val he
 let w := a ^ (2 * d)
 have hw : f w ≠ 1 := by
  intro hw; change f (a ^ (2 * d)) = 1 at hw; rw [map_pow] at hw
  have hdiv := orderOf_dvd_of_pow_eq_one hw; rw [show orderOf (f a) = 4 * d from hq] at hdiv
  have := Nat.le_of_dvd (by omega : 0 < 2 * d) hdiv
  omega
 have hn : a ^ (4 * d) ≠ 1 := by
  intro ha; have hw1 : w ≠ 1 := fun h => hw (h ▸ f.map_one)
  have hww : w ^ 2 = 1 := by
   change (a ^ (2 * d)) ^ 2 = 1; rw [<- pow_mul, show 2 * d * 2 = 4 * d by omega, ha]
  have hw2 : orderOf w = 2 := ((Nat.dvd_prime Nat.prime_two).mp
   (orderOf_dvd_of_pow_eq_one hww)).resolve_left (fun h => hw1 (orderOf_eq_one_iff.mp h))
  have hZmem : w ∈ Z := by
   apply Subgroup.mem_center_iff.mpr; intro g
   have hmem := hN.conj_mem (f a) (Subgroup.mem_zpowers _) (f g); obtain ⟨j, hj⟩ := hmem
   change f a ^ j = f g * f a * (f g)⁻¹ at hj; let z := (a ^ j)⁻¹ * (g * a * g⁻¹)
   have hz : z ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
    change f ((a ^ j)⁻¹ * (g * a * g⁻¹)) = 1
    simp only [map_mul, map_inv, map_zpow, hj, inv_mul_cancel])
   have hact : g * a * g⁻¹ = a ^ j * z := by dsimp [z]; group
   have hcomm : Commute (a ^ j) z := Subgroup.mem_center_iff.mp hz _
   have he : g * w * g⁻¹ = w ^ j := by
    change g * a ^ (2 * d) * g⁻¹ = (a ^ (2 * d)) ^ j
    rw [<- conj_pow, hact, hcomm.mul_pow, pow_mul z, hs z hz, one_pow, mul_one]
    rw [<- zpow_natCast (a ^ j), <- zpow_mul, <- zpow_natCast a, <- zpow_mul, mul_comm]
   have he' : g * w * g⁻¹ ≠ 1 := by
    intro hh; apply hw1
    calc w = g⁻¹ * (g * w * g⁻¹) * g := by group
     _ = 1 := by rw [hh]; group
   have hh := eq_one_or_eq_of_mem_of_card_eq_two
    (Nat.card_zpowers (a := w) |>.trans hw2) (Subgroup.mem_zpowers w) hw1
    (show g * w * g⁻¹ ∈ Subgroup.zpowers w from ⟨j, he.symm⟩)
   exact mul_inv_eq_iff_eq_mul.mp (hh.resolve_left he')
  exact hw ((QuotientGroup.eq_one_iff _).mpr hZmem)
 have ham : a ^ (4 * d) ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
  change f (a ^ (4 * d)) = 1; rw [map_pow, <- hq]
  exact pow_orderOf_eq_one _)
 have hal : orderOf a ∣ (4 * d) * 2 := orderOf_dvd_of_pow_eq_one (by
  rw [pow_mul]; exact hs _ ham)
 have hqa := orderOf_map_dvd f a; rw [show orderOf (f a) = 4 * d from hq] at hqa
 obtain ⟨r, hr⟩ := hqa; rw [hr] at hal
 have hr2 := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 4 * d) hal
 rcases (Nat.dvd_prime Nat.prime_two).mp hr2 with h | h
 ·rw [h, mul_one] at hr
  exact False.elim (hn (hr ▸ pow_orderOf_eq_one a))
 ·rw [hr, h]; omega
theorem exists_order_four_of_card_eight_aux {P : Type*} [Group P] [Fintype P]
  (hP : Nat.card P = 8) {x : P} (hc : Nat.card (Subgroup.centralizer ({x} : Set P)) ≤ 4) :
  ∃ a : P, orderOf a = 4 := by
 have hex : ∃ y : P, y ^ 2 ≠ 1 := by
  by_contra! hinv
  have hr (y : P) : y⁻¹ = y := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hinv y)
  have htop : Subgroup.centralizer ({x} : Set P) = ⊤ := top_unique fun y _ =>
   Subgroup.mem_centralizer_singleton_iff.mpr (by
    have he := hr (x * y)
    rwa [mul_inv_rev, hr y, hr x] at he)
  rw [htop, Subgroup.card_top, hP] at hc; omega
 obtain ⟨y, hy⟩ := hex; have hd := orderOf_dvd_natCard y; rw [hP] at hd
 obtain ⟨i, hil, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 3)).mp hd; interval_cases i
 ·have := pow_orderOf_eq_one y
  simp only [hi, pow_zero, pow_one] at this; exact False.elim (hy (by simp [this]))
 ·exact False.elim (hy (by simpa only [hi, pow_one] using pow_orderOf_eq_one y))
 ·exact ⟨y, hi⟩
 ·exact ⟨y ^ 2, by rw [orderOf_pow, hi]; decide⟩
theorem exists_half_order_of_small_centralizer_aux (n : ℕ) :
  ∀ {P : Type*} [Group P] [Fintype P], IsPGroup 2 P -> Nat.card P = 2 ^ (n + 3) →
   ∀ x : P, Nat.card (Subgroup.centralizer ({x} : Set P)) ≤ 4 →
    ∃ a : P, orderOf a = 2 ^ (n + 2) := by
 induction n with
 | zero =>
  intro P _ _ _ hP x hc; exact exists_order_four_of_card_eight_aux hP hc
 | succ n ih =>
  intro P _ _ hp hP x hc
  classical
  let Z := Subgroup.center P; let f := QuotientGroup.mk' Z
  have hPgt : 4 < Nat.card P := by
   rw [hP]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 2 < n + 1 + 3)
  have hZ : Nat.card Z = 2 := center_card_two_of_small_centralizer_aux hp hPgt hc
  let : Fintype (P ⧸ Z) := Fintype.ofFinite _
  have hqcard : Nat.card (P ⧸ Z) = 2 ^ (n + 3) := by
   have he := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
   rw [hP, hZ, show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ] at he
   omega
  obtain ⟨q, hq⟩ := ih (hp.to_quotient Z) hqcard (f x) ((card_centralizer_quotient_le Z x).trans hc)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Z q
  have hA : (Subgroup.zpowers (f a)).index = 2 := by
   have he := (Subgroup.zpowers (f a)).card_mul_index
   rw [Nat.card_zpowers, hq, hqcard, show n + 3 = (n + 2) + 1 by omega, pow_succ] at he
   exact Nat.eq_of_mul_eq_mul_left (by positivity) he
  have h4d : orderOf (f a) = 4 * 2 ^ n := by rw [hq, pow_add]; ring
  refine ⟨a, ?_⟩
  have ha := lift_order_through_center_two_aux hZ a (by positivity : 0 < 2 ^ n) h4d
   (Subgroup.normal_of_index_eq_two hA)
  rw [ha, show n + 1 + 2 = n + 3 by omega, pow_add]; ring
theorem card_sylow_two_le_eight_of_small_centralizer_of_rational {Q : Type*} [Group Q]
  [Fintype Q] (hr : (∀ (r₉ : Q) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) (P : Sylow 2 Q) (x : P)
  (hc : Nat.card (Subgroup.centralizer ({x} : Set P)) ≤ 4) : Nat.card P ≤ 8 := by
 classical
 obtain ⟨n, hn⟩ := P.isPGroup'.exists_card_eq; rcases n with _ | _ | _ | n
 ·rw [hn]; decide
 ·rw [hn]; decide
 ·rw [hn]; decide
 obtain ⟨a, ha⟩ := exists_half_order_of_small_centralizer_aux n P.isPGroup' hn x hc
 have hA : (Subgroup.zpowers a).index = 2 := by
  have he := (Subgroup.zpowers a).card_mul_index
  rw [Nat.card_zpowers, ha, hn, show n + 3 = (n + 2) + 1 by omega, pow_succ] at he
  exact Nat.eq_of_mul_eq_mul_left (by positivity) he
 exact card_sylow_two_le_eight_of_cyclic_index_two_of_rational hr P _ hA
end Rationality

section GroupTools
theorem sup_eq_mul_of_normal {G : Type*} [Group G] (H K : Subgroup G) [H.Normal]
  {x : G} (hx : x ∈ H ⊔ K) : ∃ h ∈ H, ∃ k ∈ K, x = h * k := by
 let S : Subgroup G :=
  {carrier := {g | ∃ h ∈ H, ∃ k ∈ K, g = h * k}
   one_mem' := ⟨1, H.one_mem, 1, K.one_mem, by simp⟩
   mul_mem' := by
    rintro _ _ ⟨h1, hh1, k1, hk1, rfl⟩ ⟨h2, hh2, k2, hk2, rfl⟩
    refine ⟨h1 * (k1 * h2 * k1⁻¹), H.mul_mem hh1 (Subgroup.Normal.conj_mem ‹_› h2 hh2 k1),
     k1 * k2, K.mul_mem hk1 hk2, ?_⟩
    group
   inv_mem' := by
    rintro _ ⟨h, hh, k, hk, rfl⟩; refine ⟨k⁻¹ * h⁻¹ * k, ?_, k⁻¹, K.inv_mem hk, by group⟩
    simpa [inv_inv] using Subgroup.Normal.conj_mem ‹_› h⁻¹ (H.inv_mem hh) k⁻¹ }
 have hle : H ⊔ K ≤ S := sup_le (fun h hh => ⟨h, hh, 1, K.one_mem, by simp⟩)
  (fun k hk => ⟨1, H.one_mem, k, hk, by simp⟩)
 exact hle hx
theorem normal_sup_of_normal {G : Type*} [Group G] (H K : Subgroup G)
  [hH : H.Normal] [hK : K.Normal] : (H ⊔ K).Normal := by
 constructor; intro x hx g; obtain ⟨h, hh, k, hk, rfl⟩ := sup_eq_mul_of_normal H K hx
 have heq : g * (h * k) * g⁻¹ = (g * h * g⁻¹) * (g * k * g⁻¹) := by group
 rw [heq]
 exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (hH.conj_mem h hh g))
  (Subgroup.mem_sup_right (hK.conj_mem k hk g))
theorem card_sup_dvd_mul_of_normal {G : Type*} [Group G] [Finite G]
  (H K : Subgroup G) [H.Normal] :
  Nat.card (H ⊔ K : Subgroup G) ∣ Nat.card H * Nat.card K := by
 classical
 let M := H ⊔ K; let Hm : Subgroup M := H.subgroupOf M
 have : Hm.Normal := Subgroup.normal_subgroupOf; let q := QuotientGroup.mk' Hm
 let φ : K →* M ⧸ Hm := q.comp (Subgroup.inclusion (le_sup_right : K ≤ M))
 have hsurj : Function.Surjective φ := by
  intro y; obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective Hm y
  obtain ⟨h, hh, k, hk, hmk⟩ := sup_eq_mul_of_normal H K m.2; refine ⟨⟨k, hk⟩, ?_⟩
  change q ⟨k, Subgroup.mem_sup_right hk⟩ = q m; apply eq_of_inv_mul_eq_one
  rw [<- map_inv, <- map_mul]
  have hinv : (⟨k, Subgroup.mem_sup_right hk⟩ : M)⁻¹ * m = ⟨k⁻¹ * (h * k), by
   rw [<- hmk]; exact M.mul_mem (M.inv_mem (Subgroup.mem_sup_right hk)) m.2⟩ :=
   Subtype.ext (by simp [hmk])
  rw [hinv]; apply (QuotientGroup.eq_one_iff _).mpr; change k⁻¹ * (h * k) ∈ H
  have hconj : k⁻¹ * (h * k) = k⁻¹ * h * (k⁻¹)⁻¹ := by group
  rw [hconj]; exact Subgroup.Normal.conj_mem ‹_› h hh k⁻¹
 have hdK : Nat.card (M ⧸ Hm) ∣ Nat.card K := by
  have h1 := φ.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top] at h1
  exact ⟨Nat.card φ.ker, by rw [mul_comm, h1]⟩
 have hHcard : Nat.card Hm = Nat.card H := by
  apply Nat.card_congr
  exact
   {toFun := fun x => ⟨x.1.1, x.2⟩
    invFun := fun x => ⟨⟨x.1, Subgroup.mem_sup_left x.2⟩, x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
 have hM := Subgroup.card_eq_card_quotient_mul_card_subgroup Hm; rw [hHcard] at hM
 rw [hM, mul_comm]; exact Nat.mul_dvd_mul_left _ hdK
theorem isPGroup_sup_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
  {H K : Subgroup G} [H.Normal] (hH : IsPGroup p H) (hK : IsPGroup p K) :
  IsPGroup p (H ⊔ K : Subgroup G) := by
 obtain ⟨a, ha⟩ := hH.exists_card_eq; obtain ⟨b, hb⟩ := hK.exists_card_eq
 have hd := card_sup_dvd_mul_of_normal H K; rw [ha, hb, <- pow_add] at hd
 obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp hd; exact IsPGroup.of_card hk
theorem not_dvd_sup_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
  {H K : Subgroup G} [H.Normal] (hH : ¬ p ∣ Nat.card H) (hK : ¬ p ∣ Nat.card K) :
  ¬ p ∣ Nat.card (H ⊔ K : Subgroup G) := by
 intro hd; have hm := hd.trans (card_sup_dvd_mul_of_normal H K)
 rcases hp.dvd_mul.mp hm with h1 | h2
 ·exact hH h1
 ·exact hK h2
theorem normalPCore_spec {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
  ((sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup p N₉} : Subgroup G)).Normal ∧ IsPGroup p ((sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup p N₉} : Subgroup G)) := by
 classical
 let S : Finset (Subgroup G) := Set.Finite.toFinset (Set.toFinite {N : Subgroup G | N.Normal ∧ IsPGroup p N})
 have hS : (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup p N₉} : Subgroup G) = S.sup id := by
  change sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N} = S.sup id; rw [Finset.sup_id_eq_sSup]
  congr 1; ext N; simp [S]
 rw [hS]
 have hmem : ∀ N ∈ S, N.Normal ∧ IsPGroup p N := fun N hN => by
  simpa [S] using hN
 refine Finset.induction_on S ?_ ?_ hmem
 ·intro _
  simp only [Finset.sup_empty]; exact ⟨inferInstance, IsPGroup.of_bot⟩
 ·intro A T hAT ih hmem'
  rw [Finset.sup_insert, id_eq]; have hA := hmem' A (Finset.mem_insert_self A T)
  have hT := ih (fun N hN => hmem' N (Finset.mem_insert_of_mem hN))
  have : A.Normal := hA.1; have : (T.sup id).Normal := hT.1
  exact ⟨normal_sup_of_normal A (T.sup id), isPGroup_sup_of_normal hA.2 hT.2⟩
theorem normalPCore_normal {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
  ((sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup p N₉} : Subgroup G)).Normal := (normalPCore_spec p).1
theorem normalPCore_isPGroup {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
  IsPGroup p ((sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup p N₉} : Subgroup G)) := (normalPCore_spec p).2
theorem le_normalPCore {G : Type*} [Group G] {p : ℕ} {N : Subgroup G}
  (hN : N.Normal) (hpN : IsPGroup p N) : N ≤ (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup p N₉} : Subgroup G) :=
 le_sSup ⟨hN, hpN⟩
theorem normalPCore_quotient_eq_bot {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
  haveI := normalPCore_normal (G := G) p
  (sSup {N₉ : Subgroup (G ⧸ (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup p N₉} : Subgroup G)) | N₉.Normal ∧ IsPGroup p N₉} : Subgroup (G ⧸ (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup p N₉} : Subgroup G))) = ⊥ := by
 classical
 let M := (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup p N₉} : Subgroup G)
 have : M.Normal := normalPCore_normal p; let q := QuotientGroup.mk' M
 let Pbar := (sSup {N₉ : Subgroup (G ⧸ M) | N₉.Normal ∧ IsPGroup p N₉} : Subgroup (G ⧸ M))
 have : Pbar.Normal := normalPCore_normal p; have hPbar : IsPGroup p Pbar := normalPCore_isPGroup p
 let Ptilde := Pbar.comap q; have hPtilde_n : Ptilde.Normal := inferInstance
 have hPtilde_p : IsPGroup p Ptilde := by
  have hMp : IsPGroup p M := normalPCore_isPGroup p; obtain ⟨a, ha⟩ := hMp.exists_card_eq
  obtain ⟨b, hb⟩ := hPbar.exists_card_eq; let Msub : Subgroup Ptilde := M.subgroupOf Ptilde
  have : Msub.Normal := Subgroup.normal_subgroupOf
  have hMsub_card : Nat.card Msub = Nat.card M := by
   apply Nat.card_congr
   exact
    {toFun := fun x => ⟨x.1.1, x.2⟩
     invFun := fun x => ⟨⟨x.1, by
      change q x.1 ∈ Pbar; have hq1 : q x.1 = 1 := (QuotientGroup.eq_one_iff x.1).mpr x.2
      rw [hq1]; exact Pbar.one_mem⟩, x.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }
  let φ : Ptilde →* Pbar :=
   {toFun := fun x => ⟨q x.1, x.2⟩
    map_one' := Subtype.ext (map_one q)
    map_mul' := fun x y => Subtype.ext (map_mul q x.1 y.1) }
  have hsurj : Function.Surjective φ := by
   intro y; obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M y.1
   refine ⟨⟨g, ?_⟩, Subtype.ext hg⟩; change q g ∈ Pbar; rw [show q g = y.1 from hg]
   exact y.2
  have hker : φ.ker = Msub := by
   ext x; rw [MonoidHom.mem_ker, Subtype.ext_iff]; exact QuotientGroup.eq_one_iff x.1
  have hcard : Nat.card Ptilde = p ^ (a + b) := by
   have h1 := φ.ker.card_mul_index
   rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
    hker, hMsub_card, ha, hb, <- pow_add] at h1
   exact h1.symm
  exact IsPGroup.of_card hcard
 have hle : Ptilde ≤ M := le_normalPCore hPtilde_n hPtilde_p; apply eq_bot_iff.mpr; intro y hy
 obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M y
 exact (QuotientGroup.eq_one_iff g).mpr (hle hy)
theorem normalPPrimeCore_spec {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
  ((sSup {N₉ : Subgroup G | N₉.Normal ∧ ¬ p ∣ Nat.card N₉} : Subgroup G)).Normal ∧ ¬ p ∣ Nat.card ((sSup {N₉ : Subgroup G | N₉.Normal ∧ ¬ p ∣ Nat.card N₉} : Subgroup G)) := by
 classical
 let S : Finset (Subgroup G) :=
  Set.Finite.toFinset (Set.toFinite {N : Subgroup G | N.Normal ∧ ¬ p ∣ Nat.card N})
 have hS : (sSup {N₉ : Subgroup G | N₉.Normal ∧ ¬ p ∣ Nat.card N₉} : Subgroup G) = S.sup id := by
  change sSup {N : Subgroup G | N.Normal ∧ ¬ p ∣ Nat.card N} = S.sup id
  rw [Finset.sup_id_eq_sSup]; congr 1; ext N; simp [S]
 rw [hS]
 have hmem : ∀ N ∈ S, N.Normal ∧ ¬ p ∣ Nat.card N := fun N hN => by
  simpa [S] using hN
 refine Finset.induction_on S ?_ ?_ hmem
 ·intro _
  simp only [Finset.sup_empty]
  exact ⟨inferInstance, by rw [Subgroup.card_bot]; exact hp.not_dvd_one⟩
 ·intro A T hAT ih hmem'
  rw [Finset.sup_insert, id_eq]; have hA := hmem' A (Finset.mem_insert_self A T)
  have hT := ih (fun N hN => hmem' N (Finset.mem_insert_of_mem hN))
  have : A.Normal := hA.1; have : (T.sup id).Normal := hT.1
  exact ⟨normal_sup_of_normal A (T.sup id), not_dvd_sup_of_normal hp hA.2 hT.2⟩
theorem normalPPrimeCore_normal {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
  ((sSup {N₉ : Subgroup G | N₉.Normal ∧ ¬ p ∣ Nat.card N₉} : Subgroup G)).Normal := (normalPPrimeCore_spec hp).1
theorem not_dvd_normalPPrimeCore {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
  ¬ p ∣ Nat.card ((sSup {N₉ : Subgroup G | N₉.Normal ∧ ¬ p ∣ Nat.card N₉} : Subgroup G)) := (normalPPrimeCore_spec hp).2
theorem le_normalPPrimeCore {G : Type*} [Group G] {p : ℕ} {N : Subgroup G}
  (hN : N.Normal) (hnd : ¬ p ∣ Nat.card N) : N ≤ (sSup {N₉ : Subgroup G | N₉.Normal ∧ ¬ p ∣ Nat.card N₉} : Subgroup G) :=
 le_sSup ⟨hN, hnd⟩
theorem inv_of_fpf_involution {K : Type*} [Group K] [Finite K]
  (a : MulAut K) (ha2 : ∀ k : K, a (a k) = k) (hfpf : ∀ k : K, a k = k -> k = 1) :
  (∀ k : K, a k = k⁻¹) ∧ (∀ x y : K, x * y = y * x) := by
 let φ : K -> K := fun u => u⁻¹ * a u
 have hinj : Function.Injective φ := by
  intro u v huv
  have h1 : v * u⁻¹ = a (v * u⁻¹) := by
   rw [map_mul, map_inv]; have h2 : u⁻¹ * a u = v⁻¹ * a v := huv
   calc v * u⁻¹ = v * (u⁻¹ * a u) * (a u)⁻¹ := by group
    _ = v * (v⁻¹ * a v) * (a u)⁻¹ := by rw [h2]
    _ = a v * (a u)⁻¹ := by group
  have h2 : v * u⁻¹ = 1 := hfpf _ h1.symm; exact (mul_inv_eq_one.mp h2).symm
 have hsurj : Function.Surjective φ := Finite.injective_iff_surjective.mp hinj
 have hinv : ∀ k : K, a k = k⁻¹ := by
  intro k; obtain ⟨u, rfl⟩ := hsurj k; change a (u⁻¹ * a u) = (u⁻¹ * a u)⁻¹
  rw [map_mul, map_inv, ha2, mul_inv_rev, inv_inv]
 refine ⟨hinv, fun x y => ?_⟩
 have h1 : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
  rw [<- hinv (x * y), map_mul, hinv x, hinv y]
 rw [mul_inv_rev] at h1; have h2 := congrArg Inv.inv h1; simpa [mul_inv_rev] using h2
theorem exists_derivedSeries_eq_bot {G : Type*} [Group G] [Finite G]
  [Group.IsSolvable G] : ∃ n, derivedSeries G n = ⊥ := by
 have hanti (k : ℕ) : derivedSeries G (k + 1) ≤ derivedSeries G k := by
  rw [derivedSeries_succ]
  exact Subgroup.commutator_le.mpr fun a ha b hb =>
   (derivedSeries G k).mul_mem
    ((derivedSeries G k).mul_mem ((derivedSeries G k).mul_mem ha hb) ((derivedSeries G k).inv_mem ha))
    ((derivedSeries G k).inv_mem hb)
 have hmono : ∀ a b, a ≤ b -> derivedSeries G b ≤ derivedSeries G a := by
  intro a b hab
  induction hab with
  | refl => exact le_refl _
  | @step m _ ih => exact (hanti m).trans ih
 by_contra! hall
 have hstrict : ∀ k, Nat.card (derivedSeries G (k + 1)) < Nat.card (derivedSeries G k) := by
  intro k; have hle := Subgroup.card_le_of_le (hanti k); refine lt_of_le_of_ne hle fun heq => ?_
  have hstab : derivedSeries G (k + 1) = derivedSeries G k :=
   Subgroup.eq_of_le_of_card_ge (hanti k) heq.ge
  have hconst : ∀ m, derivedSeries G (k + m) = derivedSeries G k := by
   intro m
   induction m with
   | zero => simp
   | succ m ih =>
    rw [Nat.add_succ, derivedSeries_succ, ih, <- derivedSeries_succ, hstab]
  have : Nontrivial (derivedSeries G k) := (derivedSeries G k).nontrivial_iff_ne_bot.mpr (hall k)
  obtain ⟨x, hx1⟩ := exists_ne (1 : derivedSeries G k)
  apply not_isSolvable_of_mem_derivedSeries (fun h => hx1 (Subtype.ext h)) _ inferInstance
  intro m; by_cases hmk : m ≤ k
  ·exact hmono m k hmk x.2
  ·have : m = k + (m - k) := by omega
   rw [this, hconst (m - k)]; exact x.2
 have hdec : ∀ k, Nat.card (derivedSeries G k) + k ≤ Nat.card G := by
  intro k
  induction k with
  | zero => simp [derivedSeries_zero]
  | succ k ih =>
   have := hstrict k; omega
 have hbad := hdec (Nat.card G)
 have hpos : 0 < Nat.card (derivedSeries G (Nat.card G)) := Nat.card_pos; omega
theorem exists_abelian_normal_nontrivial_of_solvable {G : Type*} [Group G] [Finite G]
  [Group.IsSolvable G] [Nontrivial G] :
  ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A ≠ ⊥ := by
 classical
 have hex : ∃ n, derivedSeries G n ≠ ⊥ ∧ derivedSeries G (n + 1) = ⊥ := by
  by_contra! hall
  have hne : ∀ k, derivedSeries G k ≠ ⊥ := fun k => by
   induction k with
   | zero =>
    rw [derivedSeries_zero]; intro htop; obtain ⟨x, hx⟩ := exists_ne (1 : G)
    exact hx (by simpa [htop] using Subgroup.mem_top x)
   | succ k ih => exact hall k ih
  obtain ⟨m, hm⟩ := exists_derivedSeries_eq_bot (G := G); exact hne m hm
 obtain ⟨n, hne, hbot⟩ := hex; refine ⟨derivedSeries G n, derivedSeries_normal G n, ?_, hne⟩
 exact Subgroup.commutator_self_eq_bot_iff.mp hbot
theorem normal_centralizer_of_normal {G : Type*} [Group G] (H : Subgroup G) [hH : H.Normal] :
  (Subgroup.centralizer (H : Set G)).Normal := by
 constructor; intro c hc g; rw [Subgroup.mem_centralizer_iff]; intro h hh
 have h1 := Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * h * g) (by
  simpa [inv_inv] using hH.conj_mem h hh g⁻¹)
 calc h * (g * c * g⁻¹) = g * ((g⁻¹ * h * g) * c) * g⁻¹ := by group
  _ = g * (c * (g⁻¹ * h * g)) * g⁻¹ := by rw [h1]
  _ = g * c * g⁻¹ * h := by group
end GroupTools

-- ===== MC =====

section MC
theorem centralizer_le_of_normal_abelian_sylow {Q : Type*} [Group Q] [Finite Q] {p : ℕ}
  (hp : p.Prime) (V : Subgroup Q) [hVn : V.Normal] (hVc : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a)
  (hVp : IsPGroup p V) (hVi : ¬ p ∣ V.index) (hO : (sSup {N₉ : Subgroup Q | N₉.Normal ∧ ¬ p ∣ Nat.card N₉} : Subgroup Q) = ⊥) :
  Subgroup.centralizer (V : Set Q) ≤ V := by
 classical
 let : Fact p.Prime := ⟨hp⟩; let C := Subgroup.centralizer (V : Set Q)
 have hCn : C.Normal := normal_centralizer_of_normal V
 have hVC : V ≤ C := by
  intro s hs; rw [Subgroup.mem_centralizer_iff]; intro t ht; exact hVc t ht s hs
 let VC : Subgroup C := V.subgroupOf C
 have hVC_Z : VC ≤ Subgroup.center C := by
  intro s hs; apply Subgroup.mem_center_iff.mpr; intro c
  exact Subtype.ext (Subgroup.mem_centralizer_iff.mp c.2 s.1 hs).symm
 have hVC_n : VC.Normal := ⟨fun s hs c => by
  have hcs := Subgroup.mem_center_iff.mp (hVC_Z hs) c
  rwa [hcs, mul_inv_cancel_right]⟩
 have hVCcard : Nat.card VC = Nat.card V := by
  apply Nat.card_congr
  exact
   {toFun := fun x => ⟨x.1.1, x.2⟩
    invFun := fun x => ⟨⟨x.1, hVC x.2⟩, x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
 have hnd_idx : ¬ p ∣ VC.index := fun h =>
  hVi (h.trans (Subgroup.relIndex_dvd_index_of_normal V C))
 obtain ⟨k, hk⟩ := hVp.exists_card_eq
 have hcop : (Nat.card VC).Coprime VC.index := by
  rw [hVCcard, hk]; exact Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hnd_idx)
 obtain ⟨B, hB⟩ := Subgroup.exists_right_complement'_of_coprime (N := VC) hcop
 have hBcard : Nat.card B = VC.index := hB.symm.index_eq_card.symm
 have hBnd : ¬ p ∣ Nat.card B := hBcard ▸ hnd_idx
 have hBchar : ∀ c : C, c ∈ B ↔ c ^ Nat.card B = 1 := by
  intro c; constructor
  ·intro hc
   exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨c, hc⟩ : B)))
  ·intro hc
   obtain ⟨⟨r, s⟩, hrs⟩ := hB.2 c; change r.1 * s.1 = c at hrs
   have hcomm : Commute r.1 s.1 := (Subgroup.mem_center_iff.mp (hVC_Z r.2) s.1).symm
   have hspow : s.1 ^ Nat.card B = 1 := congrArg Subtype.val (pow_card_eq_one' (x := s))
   have hrpow : r.1 ^ Nat.card B = 1 := by
    have h1 : (r.1 * s.1) ^ Nat.card B = 1 := hrs.symm ▸ hc
    rw [hcomm.mul_pow, hspow, mul_one] at h1; exact h1
   have hrR : r.1 ^ Nat.card VC = 1 := congrArg Subtype.val (pow_card_eq_one' (x := r))
   have hr1 : r.1 = 1 := by
    have hd1 : orderOf r.1 ∣ Nat.card VC := orderOf_dvd_of_pow_eq_one hrR
    have hd2 : orderOf r.1 ∣ Nat.card B := orderOf_dvd_of_pow_eq_one hrpow
    have hd0 : orderOf r.1 ∣ Nat.gcd (Nat.card VC) (Nat.card B) := Nat.dvd_gcd hd1 hd2
    rw [hBcard, show Nat.gcd (Nat.card VC) VC.index = 1 from hcop] at hd0
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd0)
   rw [<- hrs, hr1, one_mul]; exact s.2
 let BM : Subgroup Q := B.map C.subtype
 have hBMn : BM.Normal := by
  constructor; rintro _ ⟨b, hb, rfl⟩ g; refine ⟨⟨g * b.1 * g⁻¹, hCn.conj_mem b.1 b.2 g⟩, ?_, rfl⟩
  change (⟨g * b.1 * g⁻¹, hCn.conj_mem b.1 b.2 g⟩ : C) ∈ B; rw [hBchar]; apply Subtype.ext
  change (g * b.1 * g⁻¹) ^ Nat.card B = 1
  rw [conj_pow, show b.1 ^ Nat.card B = 1 from congrArg Subtype.val ((hBchar b).mp hb),
   mul_one, mul_inv_cancel]
 have hBMcard : Nat.card BM = Nat.card B :=
  Nat.card_congr (Subgroup.equivMapOfInjective B C.subtype Subtype.val_injective).symm.toEquiv
 have hBMnd : ¬ p ∣ Nat.card BM := by rwa [hBMcard]
 have hBMbot : BM = ⊥ := le_bot_iff.mp ((le_normalPPrimeCore hBMn hBMnd).trans_eq hO)
 have hB1 : Nat.card B = 1 := by rw [<- hBMcard, hBMbot, Subgroup.card_bot]
 have hVCtop : VC = ⊤ := Subgroup.index_eq_one.mp (hBcard.symm.trans hB1); intro c hc
 have hmem : (⟨c, hc⟩ : C) ∈ VC := by rw [hVCtop]; exact Subgroup.mem_top _
 exact hmem
theorem exists_normal_maximal_five_dvd_index {G : Type*} [Group G] [Finite G]
  (h5 : 5 ∣ Nat.card G) :
  ∃ L : Subgroup G, L.Normal ∧ 5 ∣ L.index ∧
   ∀ M : Subgroup G, M.Normal -> L ≤ M -> 5 ∣ M.index -> M ≤ L := by
 classical
 have hex : ∃ n, ∃ L : Subgroup G, L.Normal ∧ 5 ∣ L.index ∧ L.index = n :=
  ⟨_, ⊥, inferInstance, by rw [Subgroup.index_bot]; exact h5, rfl⟩
 obtain ⟨L, hLn, hL5, hLi⟩ := Nat.find_spec hex; refine ⟨L, hLn, hL5, fun M hM hLM hM5 => ?_⟩
 have hle : L.index ≤ M.index := hLi.le.trans (Nat.find_min' hex ⟨M, hM, hM5, rfl⟩)
 have hdvd : M.index ∣ L.index := Subgroup.index_dvd_of_le hLM
 have hLpos : L.index ≠ 0 := Subgroup.index_ne_zero_of_finite
 have heq : M.index = L.index :=
  le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hLpos) hdvd) hle
 have hcard : Nat.card M = Nat.card L := by
  have h1 := M.card_mul_index; have h2 := L.card_mul_index; rw [heq] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hLpos) (h1.trans h2.symm)
 exact (Subgroup.eq_of_le_of_card_ge hLM hcard.le).ge
theorem exists_self_centralizing_five_subgroup_of_minimal {Q : Type*} [Group Q] [Finite Q]
  [Group.IsSolvable Q] (h5 : 5 ∣ Nat.card Q)
  (hmin : ∀ M : Subgroup Q, M.Normal -> M ≠ ⊥ -> ¬ 5 ∣ M.index) :
  ∃ V : Subgroup Q, V.Normal ∧ V ≠ ⊥ ∧ (∀ a ∈ V, ∀ b ∈ V, a * b = b * a) ∧
   (∀ a ∈ V, a ^ 5 = 1) ∧ Subgroup.centralizer (V : Set Q) ≤ V ∧ ¬ 5 ∣ V.index := by
 classical
 have hp5 : Nat.Prime 5 := by decide
 let : Fact (Nat.Prime 5) := ⟨hp5⟩
 have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by
  have := Nat.le_of_dvd Nat.card_pos h5
  omega)
 obtain ⟨A, hAn, hAc, hAne⟩ := exists_abelian_normal_nontrivial_of_solvable (G := Q)
 have hAcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := fun a ha b hb =>
  congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : A) ⟨b, hb⟩)
 have h5A : 5 ∣ Nat.card A := by
  have h5' : 5 ∣ Nat.card A * A.index := by rw [A.card_mul_index]; exact h5
  exact (hp5.dvd_mul.mp h5').resolve_right (hmin A hAn hAne)
 let V : Subgroup Q :=
  {carrier := {a | a ∈ A ∧ a ^ 5 = 1}
   one_mem' := ⟨A.one_mem, one_pow 5⟩
   mul_mem' := fun {a b} ha hb => ⟨A.mul_mem ha.1 hb.1, by
    rw [(show Commute a b from hAcomm a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
   inv_mem' := fun {a} ha => ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
 have hVn : V.Normal := ⟨fun a ha g => ⟨hAn.conj_mem a ha.1 g, by
  rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩⟩
 have hVc : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a := fun a ha b hb => hAcomm a ha.1 b hb.1
 have hV5 : ∀ a ∈ V, a ^ 5 = 1 := fun a ha => ha.2
 have hVne : V ≠ ⊥ := by
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := A) 5 h5A; intro hb
  have hz5 : z ^ 5 = 1 := hz ▸ pow_orderOf_eq_one z
  have hzV : (z : Q) ∈ V := ⟨z.2, congrArg Subtype.val hz5⟩; rw [hb] at hzV
  have hz1 : z = 1 := Subtype.ext (Subgroup.mem_bot.mp hzV); rw [hz1, orderOf_one] at hz; omega
 have hVi : ¬ 5 ∣ V.index := hmin V hVn hVne
 have hVp : IsPGroup 5 V := fun g => ⟨1, by
  have h : g ^ 5 = 1 := Subtype.ext (hV5 g.1 g.2)
  simpa using h⟩
 have hO : (sSup {N₉ : Subgroup Q | N₉.Normal ∧ ¬ 5 ∣ Nat.card N₉} : Subgroup Q) = ⊥ := by
  by_contra hne; have hi := hmin _ (normalPPrimeCore_normal hp5) hne
  have hc := not_dvd_normalPPrimeCore (G := Q) hp5
  have h5' : 5 ∣ Nat.card ((sSup {N₉ : Subgroup Q | N₉.Normal ∧ ¬ 5 ∣ Nat.card N₉} : Subgroup Q)) * ((sSup {N₉ : Subgroup Q | N₉.Normal ∧ ¬ 5 ∣ Nat.card N₉} : Subgroup Q)).index := by
   rw [((sSup {N₉ : Subgroup Q | N₉.Normal ∧ ¬ 5 ∣ Nat.card N₉} : Subgroup Q)).card_mul_index]; exact h5
  rcases hp5.dvd_mul.mp h5' with h | h
  ·exact hc h
  ·exact hi h
 exact ⟨V, hVn, hVne, hVc, hV5,
  centralizer_le_of_normal_abelian_sylow (hVn := hVn) hp5 V hVc hVp hVi hO, hVi⟩
theorem exists_quotient_with_self_centralizing_five_subgroup {G : Type*} [Group G] [Finite G]
  [Group.IsSolvable G] (h5 : 5 ∣ Nat.card G) :
  ∃ (L : Subgroup G) (_ : L.Normal) (V : Subgroup (G ⧸ L)), V.Normal ∧ V ≠ ⊥ ∧
   (∀ a ∈ V, ∀ b ∈ V, a * b = b * a) ∧ (∀ a ∈ V, a ^ 5 = 1) ∧
   Subgroup.centralizer (V : Set (G ⧸ L)) ≤ V ∧ ¬ 5 ∣ V.index := by
 classical
 obtain ⟨L, hLn, hL5, hmax⟩ := exists_normal_maximal_five_dvd_index h5
 let q := QuotientGroup.mk' L; have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective L
 have h5Q : 5 ∣ Nat.card (G ⧸ L) := hL5
 have hmin : ∀ M : Subgroup (G ⧸ L), M.Normal -> M ≠ ⊥ -> ¬ 5 ∣ M.index := by
  intro M hM hne hd; apply hne; have hcn : (M.comap q).Normal := hM.comap q
  have hle : L ≤ M.comap q := by
   intro g hg; have h1 : q g = 1 := (QuotientGroup.eq_one_iff g).mpr hg; change q g ∈ M; rw [h1]
   exact M.one_mem
  have hidx : (M.comap q).index = M.index := Subgroup.index_comap_of_surjective M hsurj
  have hback := hmax (M.comap q) hcn hle (by rw [hidx]; exact hd)
  rw [eq_bot_iff]; intro y hy; obtain ⟨g, rfl⟩ := hsurj y
  exact (QuotientGroup.eq_one_iff g).mpr (hback hy)
 obtain ⟨V, hVn, hVne, hVc, hV5, hVC, hVi⟩ :=
  exists_self_centralizing_five_subgroup_of_minimal h5Q hmin
 exact ⟨L, hLn, V, hVn, hVne, hVc, hV5, hVC, hVi⟩
end MC

-- ===== Counting =====

section Counting
theorem orderOf_dvd_card_centralizer {G : Type*} [Group G] (g : G) :
  orderOf g ∣ Nat.card (Subgroup.centralizer ({g} : Set G)) := by
 rw [<- Nat.card_zpowers]
 exact Subgroup.card_dvd_of_le
  (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
theorem card_centralizer_ne_four_of_sixteen_dvd {G : Type*} [Group G] [Fintype G]
  (h : HasDistinctConjClassSizes G) (h16 : 16 ∣ Nat.card G) (x : G) :
  Nat.card (Subgroup.centralizer ({x} : Set G)) ≠ 4 := by
 intro hc; obtain ⟨P, hP⟩ := exists_sylow_two_card_le_eight_of_centralizer_four h hc
 have h1 : 2 ^ 4 ∣ Nat.card P := P.pow_dvd_card_of_pow_dvd_card (by
  rw [show (2 : ℕ) ^ 4 = 16 from rfl]
  exact h16)
 have h2 := Nat.le_of_dvd Nat.card_pos h1; norm_num at h2; omega
theorem card_preimage_of_surjective {G : Type*} [Group G] {Q : Type*} [Group Q] (f : G →* Q)
  (hf : Function.Surjective f) (T : Set Q) :
  Nat.card (f ⁻¹' T) = Nat.card f.ker * Nat.card T := by
 let e := QuotientGroup.quotientKerEquivOfSurjective f hf
 have h1 : f ⁻¹' T = QuotientGroup.mk ⁻¹' (e ⁻¹' T) := by
  ext x; rfl
 rw [h1, QuotientGroup.card_preimage_mk]; congr 1
 exact Nat.card_congr (e.toEquiv.subtypeEquiv (fun _ => Iff.rfl))
theorem card_lt_of_centralizer_proper_multiples {G : Type*} [Group G] [Fintype G]
  (h : HasDistinctConjClassSizes G) (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c)
  (S : Finset G) {d : ℕ} (hd : 0 < d)
  (hS : ∀ g ∈ S, d ∣ Nat.card (Subgroup.centralizer ({g} : Set G)) ∧
   Nat.card (Subgroup.centralizer ({g} : Set G)) ≠ d) :
  4 * d * S.card < 11 * Nat.card G := by
 classical
 obtain ⟨a, b, c, hn⟩ := hs; set n := Nat.card G with hndef; have hn0 : n ≠ 0 := Nat.card_pos.ne'
 have hnq : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
 have hdq : (0 : ℚ) < d := by exact_mod_cast hd
 let κ : G -> ℕ := fun g => Nat.card (Subgroup.centralizer ({g} : Set G))
 have hκdvd : ∀ g, κ g ∣ n := fun g => Subgroup.card_subgroup_dvd_card _
 have hκpos : ∀ g, 0 < κ g := fun g => Nat.card_pos
 let t := S.image κ
 have hfib : ∀ k ∈ t, ((S.filter (fun g => κ g = k)).card : ℚ) ≤ (n : ℚ) * ((1 : ℚ) / k) := by
  intro k hk; obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hk
  have hcls := conjClassCard_mk_mul_card_centralizer g₀
  have hle : (S.filter (fun g => κ g = κ g₀)).card ≤ conjClassCard (ConjClasses.mk g₀) := by
   rw [conjClassCard, <- Nat.card_eq_finsetCard]
   refine Nat.card_le_card_of_injective
    (fun x => ⟨x.1, ConjClasses.mem_carrier_iff_mk_eq.mpr (ConjClasses.mk_eq_mk_iff_isConj.mpr
     (isConj_of_card_centralizer_eq h (Finset.mem_filter.mp x.2).2))⟩) ?_
   intro x y hxy; simp only [Subtype.mk.injEq] at hxy; exact Subtype.ext hxy
  have hκq : (0 : ℚ) < κ g₀ := by exact_mod_cast hκpos g₀
  rw [mul_one_div, le_div_iff₀ hκq]
  have hmul : (S.filter (fun g => κ g = κ g₀)).card * κ g₀ ≤ n :=
   (Nat.mul_le_mul_right _ hle).trans hcls.le
  exact_mod_cast hmul
 have hinj : Set.InjOn (fun k : ℕ => k / d) (t : Set ℕ) := by
  intro k₁ hk₁ k₂ hk₂ e; obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hk₁)
  obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hk₂)
  obtain ⟨m₁, e₁⟩ := (hS g₁ hg₁).1; obtain ⟨m₂, e₂⟩ := (hS g₂ hg₂).1
  change κ g₁ / d = κ g₂ / d at e; change κ g₁ = d * m₁ at e₁; change κ g₂ = d * m₂ at e₂
  rw [e₁, e₂, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd] at e; rw [e₁, e₂, e]
 have hsub : t.image (fun k : ℕ => k / d) ⊆ n.divisors.erase 1 := by
  intro m hm; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hk; obtain ⟨m, e⟩ := (hS g hg).1
  change κ g = d * m at e
  rw [e, Nat.mul_div_cancel_left _ hd, Finset.mem_erase, Nat.mem_divisors]
  refine ⟨?_, (Dvd.intro_left d e.symm).trans (hκdvd g), hn0⟩; rintro rfl
  exact (hS g hg).2 (e.trans (mul_one d))
 have hsum : ∑ k ∈ t, (1 : ℚ) / k =
   ∑ m ∈ t.image (fun k : ℕ => k / d), (1 : ℚ) / d * ((1 : ℚ) / m) := by
  rw [Finset.sum_image hinj]; apply Finset.sum_congr rfl; intro k hk
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hk; obtain ⟨m, e⟩ := (hS g hg).1
  change κ g = d * m at e; rw [e, Nat.mul_div_cancel_left _ hd, Nat.cast_mul, one_div_mul_one_div]
 have hσ : (ArithmeticFunction.sigma 1 n : ℚ) / n < 15 / 4 := by
  rw [div_lt_div_iff₀ hnq (by norm_num)]
  have hb := sigma_bound a b c; rw [<- hn] at hb
  have h' : ((4 * ArithmeticFunction.sigma 1 n : ℕ) : ℚ) < ((15 * n : ℕ) : ℚ) := by
   exact_mod_cast hb
  push_cast at h'; linarith
 have herase : ∑ m ∈ n.divisors.erase 1, (1 : ℚ) / m =
   (ArithmeticFunction.sigma 1 n : ℚ) / n - 1 := by
  rw [Finset.sum_erase_eq_sub (Nat.mem_divisors.mpr ⟨one_dvd _, hn0⟩), sum_inv_divisors n hn0]
  simp
 have hbound : ∑ k ∈ t, (1 : ℚ) / k ≤ (1 : ℚ) / d * ((ArithmeticFunction.sigma 1 n : ℚ) / n - 1) := by
  rw [hsum, <- Finset.mul_sum, <- herase]
  exact mul_le_mul_of_nonneg_left
   (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)
 have hcard : (S.card : ℚ) ≤ (n : ℚ) * ∑ k ∈ t, (1 : ℚ) / k := by
  rw [Finset.card_eq_sum_card_fiberwise (f := κ) (s := S) (t := t)
   (fun x hx => Finset.mem_coe.mpr (Finset.mem_image_of_mem κ (Finset.mem_coe.mp hx))),
   Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum hfib
 have hfinal : (4 : ℚ) * d * S.card < 11 * n := by
  have h1 : (S.card : ℚ) ≤ (n : ℚ) * ((1 : ℚ) / d * ((ArithmeticFunction.sigma 1 n : ℚ) / n - 1)) :=
   hcard.trans (mul_le_mul_of_nonneg_left hbound hnq.le)
  have h2 : (d : ℚ) * S.card ≤ (n : ℚ) * ((ArithmeticFunction.sigma 1 n : ℚ) / n - 1) := by
   have h3 := mul_le_mul_of_nonneg_left h1 hdq.le
   have h4 : (d : ℚ) * ((n : ℚ) * ((1 : ℚ) / d * ((ArithmeticFunction.sigma 1 n : ℚ) / n - 1))) =
     (n : ℚ) * ((ArithmeticFunction.sigma 1 n : ℚ) / n - 1) := by
    field_simp
   rw [h4] at h3; exact h3
  have h5 : (n : ℚ) * ((ArithmeticFunction.sigma 1 n : ℚ) / n - 1) < (n : ℚ) * (15 / 4 - 1) :=
   mul_lt_mul_of_pos_left (by linarith) hnq
  linarith
 exact_mod_cast hfinal
theorem card_orderOf_dvd_four_lt {G : Type} [Group G] [Fintype G]
  (h : HasDistinctConjClassSizes G) (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c)
  (h16 : 16 ∣ Nat.card G) {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f) :
  16 * Nat.card {q : Q // 4 ∣ orderOf q} < 11 * Nat.card Q := by
 classical
 let S : Finset G := Finset.univ.filter (fun g => 4 ∣ orderOf (f g))
 have hS := card_lt_of_centralizer_proper_multiples h hs S (d := 4) (by norm_num) (by
  intro g hg; have hg' : 4 ∣ orderOf (f g) := (Finset.mem_filter.mp hg).2
  exact ⟨hg'.trans ((orderOf_map_dvd f g).trans (orderOf_dvd_card_centralizer g)),
   card_centralizer_ne_four_of_sixteen_dvd h h16 g⟩)
 have hcard : S.card = Nat.card f.ker * Nat.card {q : Q // 4 ∣ orderOf q} := by
  exact (Nat.subtype_card S (fun x => by simp [S])).symm.trans
   (card_preimage_of_surjective f hf {q : Q | 4 ∣ orderOf q})
 have hG : Nat.card G = Nat.card f.ker * Nat.card Q := by
  have h1 := card_preimage_of_surjective f hf (Set.univ : Set Q)
  rw [Set.preimage_univ, Nat.card_congr (Equiv.Set.univ G), Nat.card_congr (Equiv.Set.univ Q)] at h1
  exact h1
 rw [hcard, hG] at hS; have hk : 0 < Nat.card f.ker := Nat.card_pos
 refine lt_of_mul_lt_mul_left (a := Nat.card f.ker) ?_ (Nat.zero_le _); linarith
theorem false_of_three_self_centralizing_order_four {G : Type} [Group G] [Fintype G]
  (h : HasDistinctConjClassSizes G) (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c)
  (h16 : 16 ∣ Nat.card G) {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
  {q₁ q₂ q₃ : Q} (h₁ : orderOf q₁ = 4) (h₂ : orderOf q₂ = 4) (h₃ : orderOf q₃ = 4)
  (c₁ : Nat.card (Subgroup.centralizer ({q₁} : Set Q)) = 4)
  (c₂ : Nat.card (Subgroup.centralizer ({q₂} : Set Q)) = 4)
  (c₃ : Nat.card (Subgroup.centralizer ({q₃} : Set Q)) = 4)
  (n₁₂ : ¬ IsConj q₁ q₂) (n₁₃ : ¬ IsConj q₁ q₃) (n₂₃ : ¬ IsConj q₂ q₃) : False := by
 classical
 have hfin : Finite Q := Finite.of_surjective f hf; have hfint : Fintype Q := Fintype.ofFinite Q
 have hT3 := card_orderOf_dvd_four_lt h hs h16 f hf
 let cls : Q -> Finset Q := fun q => Finset.univ.filter (fun y => IsConj q y)
 have hcls : ∀ q : Q, Nat.card (Subgroup.centralizer ({q} : Set Q)) = 4 →
   4 * (cls q).card = Nat.card Q := by
  intro q hq; have e := conjClassCard_mk_mul_card_centralizer q; rw [hq] at e
  have e' : conjClassCard (ConjClasses.mk q) = (cls q).card := by
   rw [conjClassCard]; refine Nat.subtype_card (cls q) (fun y => ?_)
   simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
   rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
   exact ⟨IsConj.symm, IsConj.symm⟩
  omega
 have hsub : ∀ q : Q, orderOf q = 4 →
   cls q ⊆ Finset.univ.filter (fun y : Q => 4 ∣ orderOf y) := by
  intro q hq y hy; obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hy).2; rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩; rw [<- SemiconjBy.orderOf_eq _ hu, hq]
 have hdis : ∀ q q' : Q, ¬ IsConj q q' -> Disjoint (cls q) (cls q') := by
  intro q q' hn; rw [Finset.disjoint_left]; intro y hy hy'
  exact hn ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hy').2.symm)
 have hcard : Nat.card {q : Q // 4 ∣ orderOf q} =
   (Finset.univ.filter (fun y : Q => 4 ∣ orderOf y)).card :=
  Nat.subtype_card _ (fun y => by simp)
 have hunion : (cls q₁ ∪ cls q₂ ∪ cls q₃).card ≤
   (Finset.univ.filter (fun y : Q => 4 ∣ orderOf y)).card :=
  Finset.card_le_card (Finset.union_subset (Finset.union_subset (hsub q₁ h₁) (hsub q₂ h₂))
   (hsub q₃ h₃))
 rw [Finset.card_union_of_disjoint
   (Finset.disjoint_union_left.mpr ⟨hdis q₁ q₃ n₁₃, hdis q₂ q₃ n₂₃⟩),
  Finset.card_union_of_disjoint (hdis q₁ q₂ n₁₂)] at hunion
 have e₁ := hcls q₁ c₁; have e₂ := hcls q₂ c₂; have e₃ := hcls q₃ c₃; omega
end Counting

-- ===== BR =====

theorem ModCfg.out {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) : Function.Injective act ∧ (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)) ∧
   (∀ p : ℕ, p.Prime -> p ∣ Nat.card H -> p = 2 ∨ p = 3) ∧
   (∀ v : V, v ^ 5 = 1) ∧ Nontrivial V ∧
   x ≠ 1 ∧ x ^ 8 = 1 ∧ (∀ v : V, act x v = v -> v = 1) ∧
   Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 8 ∧
   (∀ (h : H) (v : V), act h v = v -> ∀ k : ℕ, k.Coprime (orderOf h) -> ∀ l : ℕ, l.Coprime 5 →
   ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l) ∧
   (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f -> ∀ q₁ q₂ q₃ : Q,
   orderOf q₁ = 4 -> orderOf q₂ = 4 -> orderOf q₃ = 4 →
   Nat.card (Subgroup.centralizer ({q₁} : Set Q)) = 4 →
   Nat.card (Subgroup.centralizer ({q₂} : Set Q)) = 4 →
   Nat.card (Subgroup.centralizer ({q₃} : Set Q)) = 4 →
   ¬ IsConj q₁ q₂ -> ¬ IsConj q₁ q₃ -> ¬ IsConj q₂ q₃ -> False) ∧
   (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f →
   16 * Nat.card {q : Q // 4 ∣ orderOf q} < 11 * Nat.card Q) :=
 (Cfg_def.out.1 H V act x).mp hcfg
theorem ModCfg.intro {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x : H} (hcfg : Function.Injective act ∧ (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)) ∧
   (∀ p : ℕ, p.Prime -> p ∣ Nat.card H -> p = 2 ∨ p = 3) ∧
   (∀ v : V, v ^ 5 = 1) ∧ Nontrivial V ∧
   x ≠ 1 ∧ x ^ 8 = 1 ∧ (∀ v : V, act x v = v -> v = 1) ∧
   Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 8 ∧
   (∀ (h : H) (v : V), act h v = v -> ∀ k : ℕ, k.Coprime (orderOf h) -> ∀ l : ℕ, l.Coprime 5 →
   ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l) ∧
   (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f -> ∀ q₁ q₂ q₃ : Q,
   orderOf q₁ = 4 -> orderOf q₂ = 4 -> orderOf q₃ = 4 →
   Nat.card (Subgroup.centralizer ({q₁} : Set Q)) = 4 →
   Nat.card (Subgroup.centralizer ({q₂} : Set Q)) = 4 →
   Nat.card (Subgroup.centralizer ({q₃} : Set Q)) = 4 →
   ¬ IsConj q₁ q₂ -> ¬ IsConj q₁ q₃ -> ¬ IsConj q₂ q₃ -> False) ∧
   (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f →
   16 * Nat.card {q : Q // 4 ∣ orderOf q} < 11 * Nat.card Q)) : Cfg.1 H V act x :=
 (Cfg_def.out.1 H V act x).mpr hcfg
theorem pow_eq_pow_of_modEq_of_pow_eq_one {Q : Type*} [Group Q] {z : Q} {n : ℕ}
  (hz : z ^ n = 1) {i j : ℕ} (hij : i ≡ j [MOD n]) : z ^ i = z ^ j :=
 pow_eq_pow_iff_modEq.mpr (hij.of_dvd (orderOf_dvd_of_pow_eq_one hz))
theorem eq_one_of_pow_five_of_pow_eight {Q : Type*} [Monoid Q] {z : Q} (h5 : z ^ 5 = 1)
  (h8 : z ^ 8 = 1) : z = 1 := by
 have hd : orderOf z ∣ Nat.gcd 5 8 :=
  Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h5) (orderOf_dvd_of_pow_eq_one h8)
 rw [show Nat.gcd 5 8 = 1 by norm_num] at hd
 exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
theorem exists_conj_pow_pair_of_rational {Q : Type*} [Group Q] [Finite Q] (hr : (∀ (r₉ : Q) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)))
  {a v : Q} (hav : Commute a v) {n m : ℕ} (han : a ^ n = 1) (hvm : v ^ m = 1)
  (hnm : n.Coprime m) {k l : ℕ} (hk : k.Coprime n) (hl : l.Coprime m) :
  ∃ g : Q, g * a * g⁻¹ = a ^ k ∧ g * v * g⁻¹ = v ^ l := by
 let e := Nat.chineseRemainder hnm k l; have he1 : e.1 ≡ k [MOD n] := e.2.1
 have he2 : e.1 ≡ l [MOD m] := e.2.2; let ia := Nat.chineseRemainder hnm 1 0
 let iv := Nat.chineseRemainder hnm 0 1
 have hwn : (a * v) ^ (n * m) = 1 := by
  rw [hav.mul_pow, pow_mul, han, one_pow, mul_comm n m, pow_mul, hvm, one_pow, one_mul]
 have hcop : e.1.Coprime (orderOf (a * v)) := by
  have h1 : e.1.Coprime n := he1.gcd_eq.trans hk; have h2 : e.1.Coprime m := he2.gcd_eq.trans hl
  exact (h1.mul_right h2).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hwn)
 obtain ⟨g, hg⟩ := isConj_iff.mp (hr (a * v) e.1 hcop)
 have hwpow (i : ℕ) : g * (a * v) ^ i * g⁻¹ = a ^ (e.1 * i) * v ^ (e.1 * i) := by
  rw [<- conj_pow, hg, <- pow_mul, hav.mul_pow]
 refine ⟨g, ?_, ?_⟩
 ·have h1 : (a * v) ^ ia.1 = a := by
   rw [hav.mul_pow, pow_eq_pow_of_modEq_of_pow_eq_one han ia.2.1,
    pow_eq_pow_of_modEq_of_pow_eq_one hvm ia.2.2, pow_one, pow_zero, mul_one]
  have h2 : e.1 * ia.1 ≡ k [MOD n] := by
   have h := he1.mul ia.2.1; rwa [mul_one] at h
  have h3 : e.1 * ia.1 ≡ 0 [MOD m] := by
   have h := Nat.ModEq.mul_left e.1 ia.2.2; rwa [mul_zero] at h
  calc g * a * g⁻¹ = g * (a * v) ^ ia.1 * g⁻¹ := by rw [h1]
   _ = a ^ (e.1 * ia.1) * v ^ (e.1 * ia.1) := hwpow _
   _ = a ^ k := by
    rw [pow_eq_pow_of_modEq_of_pow_eq_one han h2, pow_eq_pow_of_modEq_of_pow_eq_one hvm h3,
     pow_zero, mul_one]
 ·have h1 : (a * v) ^ iv.1 = v := by
   rw [hav.mul_pow, pow_eq_pow_of_modEq_of_pow_eq_one han iv.2.1,
    pow_eq_pow_of_modEq_of_pow_eq_one hvm iv.2.2, pow_one, pow_zero, one_mul]
  have h2 : e.1 * iv.1 ≡ 0 [MOD n] := by
   have h := Nat.ModEq.mul_left e.1 iv.2.1; rwa [mul_zero] at h
  have h3 : e.1 * iv.1 ≡ l [MOD m] := by
   have h := he2.mul iv.2.2; rwa [mul_one] at h
  calc g * v * g⁻¹ = g * (a * v) ^ iv.1 * g⁻¹ := by rw [h1]
   _ = a ^ (e.1 * iv.1) * v ^ (e.1 * iv.1) := hwpow _
   _ = v ^ l := by
    rw [pow_eq_pow_of_modEq_of_pow_eq_one han h2, pow_eq_pow_of_modEq_of_pow_eq_one hvm h3,
     pow_zero, one_mul]
theorem exists_lift_pow_eq_one {Q : Type*} [Group Q] (N : Subgroup Q) [N.Normal] {m : ℕ}
  (hN : ∀ a ∈ N, a ^ m = 1) (q : Q ⧸ N) {n : ℕ} (hq : q ^ n = 1) (hnm : n.Coprime m) :
  ∃ a : Q, QuotientGroup.mk' N a = q ∧ a ^ n = 1 := by
 obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N q; let c := Nat.chineseRemainder hnm 1 0
 have hbn : b ^ n ∈ N := (QuotientGroup.eq_one_iff _).mp (by
  change QuotientGroup.mk' N (b ^ n) = 1; rw [map_pow]
  exact hq)
 refine ⟨b ^ c.1, ?_, ?_⟩
 ·rw [map_pow, pow_eq_pow_of_modEq_of_pow_eq_one hq c.2.1, pow_one]
 ·rw [<- pow_mul, mul_comm, pow_mul, pow_eq_pow_of_modEq_of_pow_eq_one (hN _ hbn) c.2.2,
   pow_zero]
theorem exists_modCfg_of_self_centralizing_five_subgroup {Q : Type} [Group Q] [Finite Q]
  (hr : (∀ (r₉ : Q) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)))
  (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card Q -> p = 2 ∨ p = 3 ∨ p = 5)
  (V : Subgroup Q) [V.Normal] (hne : V ≠ ⊥) (hcomm : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a)
  (hexp : ∀ a ∈ V, a ^ 5 = 1) (hcent : Subgroup.centralizer (V : Set Q) ≤ V)
  (hidx : ¬ 5 ∣ V.index) {x : Q} (hx8 : x ^ 8 = 1)
  (hc : Nat.card (Subgroup.centralizer ({x} : Set Q)) ≤ 8)
  (hT2 : ∀ (Q' : Type) [Group Q'] (f : Q →* Q'), Function.Surjective f -> ∀ q₁ q₂ q₃ : Q',
   orderOf q₁ = 4 -> orderOf q₂ = 4 -> orderOf q₃ = 4 →
   Nat.card (Subgroup.centralizer ({q₁} : Set Q')) = 4 →
   Nat.card (Subgroup.centralizer ({q₂} : Set Q')) = 4 →
   Nat.card (Subgroup.centralizer ({q₃} : Set Q')) = 4 →
   ¬ IsConj q₁ q₂ -> ¬ IsConj q₁ q₃ -> ¬ IsConj q₂ q₃ -> False)
  (hT3 : ∀ (Q' : Type) [Group Q'] (f : Q →* Q'), Function.Surjective f →
   16 * Nat.card {q : Q' // 4 ∣ orderOf q} < 11 * Nat.card Q') :
  letI : CommGroup V := ({ (inferInstance : Group V) with mul_comm := fun a b => Subtype.ext (hcomm a.1 a.2 b.1 b.2) } : CommGroup V)
  ∃ act : Q ⧸ V →* MulAut V, Cfg.1 (Q ⧸ V) V act (QuotientGroup.mk' V x) := by
 classical
 let : CommGroup V := ({ (inferInstance : Group V) with mul_comm := fun a b => Subtype.ext (hcomm a.1 a.2 b.1 b.2) } : CommGroup V)
 let : Fintype Q := Fintype.ofFinite Q; have hp5 : Nat.Prime 5 := by norm_num
 have : Fact (Nat.Prime 5) := ⟨hp5⟩; let f := QuotientGroup.mk' V
 let act : Q ⧸ V →* MulAut V := QuotientGroup.lift V (MulAut.conjNormal (H := V)) (by
  intro a ha; rw [MonoidHom.mem_ker]; ext w; change a * w.1 * a⁻¹ = w.1
  rw [hcomm a ha w.1 w.2, mul_inv_cancel_right])
 have hact (q : Q) (w : V) : ((act (f q) w : V) : Q) = q * w.1 * q⁻¹ := rfl
 obtain ⟨v₀, hv₀⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp hne
 have ho5 : orderOf (v₀ : Q) = 5 :=
  orderOf_eq_prime (hexp v₀.1 v₀.2) (fun e => hv₀ (Subtype.ext e))
 have h20 : 20 ≤ Nat.card Q := by
  have hd := orderOf_mul_totient_dvd_card_of_rational hr (v₀ : Q)
  rw [ho5, Nat.totient_prime hp5] at hd; have := Nat.le_of_dvd Nat.card_pos hd; omega
 have hx1 : x ≠ 1 := by
  intro he
  have htop : Subgroup.centralizer ({x} : Set Q) = ⊤ := by
   rw [he]
   exact Subgroup.centralizer_eq_top_iff_subset.mpr
    (Set.singleton_subset_iff.mpr (Subgroup.one_mem _))
  rw [htop, Subgroup.card_top] at hc; omega
 have hxV : x ∉ V := fun hm => hx1 (eq_one_of_pow_five_of_pow_eight (hexp x hm) hx8)
 have hn5 (q : Q ⧸ V) : (orderOf q).Coprime 5 := by
  rw [Nat.coprime_comm]; refine (Nat.Prime.coprime_iff_not_dvd hp5).mpr (fun hd => hidx ?_)
  rw [Subgroup.index_eq_card]; exact hd.trans (orderOf_dvd_natCard q)
 refine ⟨act, ?_⟩
 refine ModCfg.intro ⟨?_, isRational_quotient hr V, ?_, ?_, V.nontrivial_iff_ne_bot.mpr hne, ?_, ?_, ?_,
  (card_centralizer_quotient_le V x).trans hc, ?_, ?_, ?_⟩
 ·
  rw [injective_iff_map_eq_one]; intro q he; obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective V q
  refine (QuotientGroup.eq_one_iff q).mpr (hcent ?_); rw [Subgroup.mem_centralizer_iff]
  intro w hw
  have h1 : ((act (f q) ⟨w, hw⟩ : V) : Q) = w := by
   rw [show act (f q) = 1 from he]
   rfl
  rw [hact] at h1; exact (mul_inv_eq_iff_eq_mul.mp h1).symm
 ·
  intro p hp hd; rcases hprimes p hp (hd.trans V.card_quotient_dvd_card) with h2 | h3 | h5
  ·exact Or.inl h2
  ·exact Or.inr h3
  ·subst h5
   exact absurd (by rw [Subgroup.index_eq_card]; exact hd) hidx
 ·
  intro v; exact Subtype.ext (hexp v.1 v.2)
 ·
  exact fun e => hxV ((QuotientGroup.eq_one_iff x).mp e)
 ·
  rw [<- map_pow, hx8, map_one]
 ·
  intro v hfix; by_contra hv1
  have hov : orderOf (v : Q) = 5 :=
   orderOf_eq_prime (hexp v.1 v.2) (fun e => hv1 (Subtype.ext e))
  have hconj : x * v.1 * x⁻¹ = v.1 := (hact x v).symm.trans (congrArg Subtype.val hfix)
  have hmem : v.1 ∈ Subgroup.centralizer ({x} : Set Q) :=
   Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hconj).symm
  have h5c : 5 ∣ Nat.card (Subgroup.centralizer ({x} : Set Q)) := by
   have hd := orderOf_dvd_natCard (⟨v.1, hmem⟩ : Subgroup.centralizer ({x} : Set Q))
   rwa [Subgroup.orderOf_mk, hov] at hd
  have hcpos : 0 < Nat.card (Subgroup.centralizer ({x} : Set Q)) := Nat.card_pos
  have hc5 : Nat.card (Subgroup.centralizer ({x} : Set Q)) = 5 := by
   obtain ⟨m, hm⟩ := h5c; omega
  have hx5 : x ^ 5 = 1 :=
   orderOf_dvd_iff_pow_eq_one.mp (hc5 ▸ orderOf_dvd_card_centralizer x)
  exact hx1 (eq_one_of_pow_five_of_pow_eight hx5 hx8)
 ·
  intro q v hfix k hk l hl
  obtain ⟨a, rfl, han⟩ :=
   exists_lift_pow_eq_one V hexp q (pow_orderOf_eq_one q) (hn5 q)
  have hconj : a * v.1 * a⁻¹ = v.1 := (hact a v).symm.trans (congrArg Subtype.val hfix)
  have hav : Commute a v.1 := mul_inv_eq_iff_eq_mul.mp hconj
  obtain ⟨g, hg1, hg2⟩ :=
   exists_conj_pow_pair_of_rational hr hav han (hexp v.1 v.2) (hn5 _) hk hl
  refine ⟨f g, ?_, ?_⟩
  ·change f g * f a * (f g)⁻¹ = f a ^ k
   rw [<- map_inv, <- map_mul, <- map_mul, hg1, map_pow]
  ·apply Subtype.ext
   rw [hact, hg2]; rfl
 ·
  intro Q' _ φ hφ; exact hT2 Q' (φ.comp f) (hφ.comp (QuotientGroup.mk'_surjective V))
 ·
  intro Q' _ φ hφ; exact hT3 Q' (φ.comp f) (hφ.comp (QuotientGroup.mk'_surjective V))
/-- **BR, with the quotient map.** From an element `x` with centraliser of order `8` in the
ah-group `G` to a module configuration on a quotient `H` of `G`, at the image of `x`. -/
theorem exists_modCfg_surjective {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]
  (h : HasDistinctConjClassSizes G)
  (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) (h3600 : 3600 ∣ Nat.card G) {x : G}
  (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 8) :
  ∃ (H : Type) (_ : Group H) (_ : Finite H) (_ : Group.IsSolvable H) (V : Type) (_ : CommGroup V)
   (_ : Finite V) (act : H →* MulAut V) (π : G →* H),
   Function.Surjective π ∧ Cfg.1 H V act (π x) := by
 classical
 have h16 : 16 ∣ Nat.card G := Dvd.dvd.trans (by norm_num) h3600
 have h5 : 5 ∣ Nat.card G := Dvd.dvd.trans (by norm_num) h3600
 obtain ⟨L, hLn, V, hVn, hVne, hVcomm, hVexp, hVcent, hVidx⟩ :=
  exists_quotient_with_self_centralizing_five_subgroup (G := G) h5
 let π := QuotientGroup.mk' L; have hπ : Function.Surjective π := QuotientGroup.mk'_surjective L
 have hx8 : x ^ 8 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hc ▸ orderOf_dvd_card_centralizer x)
 have hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card (G ⧸ L) -> p = 2 ∨ p = 3 ∨ p = 5 := by
  intro p hp hd; obtain ⟨a, b, c, hn⟩ := hs; by_contra hne
  exact not_dvd_smooth hp (fun e => hne (Or.inl e)) (fun e => hne (Or.inr (Or.inl e)))
   (fun e => hne (Or.inr (Or.inr e))) a b c (hn ▸ hd.trans L.card_quotient_dvd_card)
 obtain ⟨act, hcfg⟩ := exists_modCfg_of_self_centralizing_five_subgroup (Cfg := Cfg)
  (isRational_quotient (isRational_of_ah h) L) hprimes V hVne hVcomm hVexp hVcent hVidx
  (x := π x) (by rw [<- map_pow, hx8, map_one]) (hc ▸ card_centralizer_quotient_le L x)
  (fun Q' _ φ hφ q₁ q₂ q₃ h₁ h₂ h₃ c₁ c₂ c₃ n₁₂ n₁₃ n₂₃ =>
   false_of_three_self_centralizing_order_four h hs h16 (φ.comp π) (hφ.comp hπ)
    h₁ h₂ h₃ c₁ c₂ c₃ n₁₂ n₁₃ n₂₃)
  (fun Q' _ φ hφ => card_orderOf_dvd_four_lt h hs h16 (φ.comp π) (hφ.comp hπ))
 exact ⟨(G ⧸ L) ⧸ V, inferInstance, inferInstance, inferInstance, V, ({ (inferInstance : Group V) with mul_comm := fun a b => Subtype.ext (hVcomm a.1 a.2 b.1 b.2) } : CommGroup V),
  inferInstance, act, (QuotientGroup.mk' V).comp π,
  (QuotientGroup.mk'_surjective V).comp hπ, hcfg⟩
-- ===== Roots =====

section Roots
theorem card_eq_card_ker_mul_card_of_surjective {G : Type*} [Group G] {Q : Type*} [Group Q]
  (f : G →* Q) (hf : Function.Surjective f) : Nat.card G = Nat.card f.ker * Nat.card Q := by
 have h1 := card_preimage_of_surjective f hf (Set.univ : Set Q)
 rw [Set.preimage_univ, Nat.card_congr (Equiv.Set.univ G), Nat.card_congr (Equiv.Set.univ Q)]
  at h1
 exact h1
theorem isConj_of_isConj_map_of_card_centralizer_eq {G : Type*} [Group G] [Finite G] {Q : Type*}
  [Group Q] (f : G →* Q) (hf : Function.Surjective f) {x : G}
  (he : Nat.card (Subgroup.centralizer ({f x} : Set Q)) =
   Nat.card (Subgroup.centralizer ({x} : Set G)))
  {g : G} (hg : IsConj (f g) (f x)) : IsConj g x := by
 let S := (ConjClasses.mk x).carrier; let T := (ConjClasses.mk (f x)).carrier
 have hsub : S ⊆ f ⁻¹' T := fun _ ha => f.map_isConj ha
 have hcard : Nat.card (f ⁻¹' T) = Nat.card S := by
  rw [card_preimage_of_surjective f hf T]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Subgroup.centralizer ({x} : Set G)))
  calc
   Nat.card f.ker * Nat.card T * Nat.card (Subgroup.centralizer ({x} : Set G)) =
     Nat.card f.ker * (conjClassCard (ConjClasses.mk (f x)) *
      Nat.card (Subgroup.centralizer ({f x} : Set Q))) := by rw [he, <- mul_assoc]; rfl
   _ = Nat.card G := by
    rw [conjClassCard_mk_mul_card_centralizer, <- card_eq_card_ker_mul_card_of_surjective f hf]
   _ = _ := (conjClassCard_mk_mul_card_centralizer x).symm
 have hsame : S = f ⁻¹' T := Set.eq_of_subset_of_ncard_le hsub (by
  simpa only [<- Nat.card_coe_set_eq] using hcard.le)
 have hgS : g ∈ S := hsame ▸ (show g ∈ f ⁻¹' T from hg.symm)
 exact (show IsConj x g from hgS).symm
theorem ne_one_of_card_centralizer_eq_eight {G : Type*} [Group G]
  (h16 : 16 ∣ Nat.card G) {x : G}
  (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 8) : x ≠ 1 := by
 rintro rfl
 have htop : Subgroup.centralizer ({(1 : G)} : Set G) = ⊤ := by
  rw [Subgroup.centralizer_eq_top_iff_subset]; simp
 rw [htop, Subgroup.card_top] at hc; rw [hc] at h16; omega
theorem isConj_of_pow_isConj {G : Type} [Group G] [Fintype G]
  (h : HasDistinctConjClassSizes G) (h16 : 16 ∣ Nat.card G) {x : G}
  (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 8) (g : G) (k : ℕ)
  (hg : IsConj (g ^ k) x) : IsConj g x := by
 obtain ⟨c, hcx⟩ := isConj_iff.mp hg; have hpow : (c * g * c⁻¹) ^ k = x := by rw [conj_pow, hcx]
 have hle : Subgroup.centralizer ({c * g * c⁻¹} : Set G) ≤ Subgroup.centralizer ({x} : Set G) := by
  intro z hz
  rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
  rw [<- hpow]; exact (Commute.pow_right (show Commute z (c * g * c⁻¹) from hz) k).eq
 have hdvd : Nat.card (Subgroup.centralizer ({c * g * c⁻¹} : Set G)) ∣ 8 :=
  hc ▸ Subgroup.card_dvd_of_le hle
 have hne4 := card_centralizer_ne_four_of_sixteen_dvd h h16 (c * g * c⁻¹)
 have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
  have h1 := Nat.le_of_dvd Nat.card_pos h16
  omega)
 have hne2 : Nat.card (Subgroup.centralizer ({c * g * c⁻¹} : Set G)) ≠ 2 := by
  intro h2; obtain ⟨e⟩ := nonempty_mulEquiv_perm_three_of_card_centralizer_eq_two h h2
  rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin] at h16; exact absurd h16 (by decide)
 have hne1 : Nat.card (Subgroup.centralizer ({c * g * c⁻¹} : Set G)) ≠ 1 := by
  intro h1; have hb := Subgroup.card_eq_one.mp h1
  have hmem : c * g * c⁻¹ ∈ Subgroup.centralizer ({c * g * c⁻¹} : Set G) :=
   Subgroup.mem_centralizer_singleton_iff.mpr rfl
  rw [hb, Subgroup.mem_bot] at hmem; rw [hmem, one_pow] at hpow
  exact ne_one_of_card_centralizer_eq_eight h16 hc hpow.symm
 have key : ∀ m ≤ 8, m ∣ 8 -> m ≠ 1 -> m ≠ 2 -> m ≠ 4 -> m = 8 := by decide
 have h8 : Nat.card (Subgroup.centralizer ({c * g * c⁻¹} : Set G)) = 8 :=
  key _ (Nat.le_of_dvd (by norm_num) hdvd) hdvd hne1 hne2 hne4
 exact (isConj_iff.mpr ⟨c, rfl⟩ : IsConj g (c * g * c⁻¹)).trans
  (isConj_of_card_centralizer_eq h (h8.trans hc.symm))
theorem isConj_of_isConj_map {G : Type} [Group G] [Fintype G] {x : G}
  (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 8)
  {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
  (hq : Nat.card (Subgroup.centralizer ({f x} : Set Q)) = 8) (g : G)
  (hg : IsConj (f g) (f x)) : IsConj g x :=
 isConj_of_isConj_map_of_card_centralizer_eq f hf (hq.trans hc.symm) hg
theorem isConj_of_pow_isConj_map {G : Type} [Group G] [Fintype G]
  (h : HasDistinctConjClassSizes G) (h16 : 16 ∣ Nat.card G) {x : G}
  (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 8)
  {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
  (hq : Nat.card (Subgroup.centralizer ({f x} : Set Q)) = 8) (q : Q) (k : ℕ)
  (hqk : IsConj (q ^ k) (f x)) : IsConj q (f x) := by
 obtain ⟨g, rfl⟩ := hf q; rw [<- map_pow] at hqk
 exact f.map_isConj (isConj_of_pow_isConj h h16 hc g k (isConj_of_isConj_map hc f hf hq _ hqk))
end Roots

-- ===== Top =====

section Top
end Top

-- ===== Counting2 =====

section Counting2
end Counting2

-- ===== CaseQ =====

section CaseQ
theorem centralizer_normalPCore_two_le_of_two_three {G : Type*} [Group G] [Finite G]
  [Group.IsSolvable G]
  (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card G -> p = 2 ∨ p = 3)
  (hO3 : (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup G) = ⊥) :
  Subgroup.centralizer (((sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup G) : Subgroup G) : Set G) ≤ (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup G) := by
 classical
 let F := (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup G)
 have : F.Normal := normalPCore_normal 2; let C := Subgroup.centralizer (F : Set G)
 have : C.Normal := normal_centralizer_of_normal F; by_contra hnot; let qF := QuotientGroup.mk' F
 let Cbar := C.map qF
 have : Cbar.Normal := Subgroup.Normal.map ‹_› qF (QuotientGroup.mk'_surjective F)
 have hCbar_ne : Cbar ≠ ⊥ := by
  intro hbot; apply hnot; intro c hc
  have h1 : qF c = 1 := by
   have : qF c ∈ Cbar := ⟨c, hc, rfl⟩; rwa [hbot] at this
  exact (QuotientGroup.eq_one_iff c).mp h1
 have : Nontrivial Cbar := Cbar.nontrivial_iff_ne_bot.mpr hCbar_ne
 obtain ⟨A0, _, hA0c, hA0ne⟩ : ∃ A0 : Subgroup Cbar, A0.Characteristic ∧ IsMulCommutative A0 ∧ A0 ≠ ⊥ := by
  have hex : ∃ n, derivedSeries Cbar n ≠ ⊥ ∧ derivedSeries Cbar (n + 1) = ⊥ := by
   by_contra! hall
   have hne : ∀ k, derivedSeries Cbar k ≠ ⊥ := fun k => by
    induction k with
    | zero =>
     rw [derivedSeries_zero]; intro htop; obtain ⟨x, hx⟩ := exists_ne (1 : Cbar)
     exact hx (by simpa [htop] using Subgroup.mem_top x)
    | succ k ih => exact hall k ih
   obtain ⟨m, hm⟩ := exists_derivedSeries_eq_bot (G := Cbar); exact hne m hm
  obtain ⟨n, hne, hbot⟩ := hex; refine ⟨derivedSeries Cbar n, inferInstance, ?_, hne⟩
  exact Subgroup.commutator_self_eq_bot_iff.mp hbot
 let Abar : Subgroup (G ⧸ F) := A0.map Cbar.subtype; have : Abar.Normal := inferInstance
 have : IsMulCommutative Abar := inferInstanceAs (IsMulCommutative (A0.map Cbar.subtype))
 have hAbar_ne : Abar ≠ ⊥ := by
  intro hb; apply hA0ne; rw [eq_bot_iff]; intro x hx; have : (x : G ⧸ F) ∈ Abar := ⟨x, hx, rfl⟩
  rw [hb] at this; exact Subtype.ext this
 have hAbar_gt1 : 1 < Nat.card Abar := Abar.one_lt_card_iff_ne_bot.mpr hAbar_ne
 obtain ⟨p, hp, hpA⟩ := Nat.exists_prime_and_dvd hAbar_gt1.ne'; let : Fact p.Prime := ⟨hp⟩
 obtain ⟨a0, ha0⟩ := exists_prime_orderOf_dvd_card' (G := Abar) p hpA
 have hp_a0 : IsPGroup p (Subgroup.zpowers a0) :=
  IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha0, pow_one])
 obtain ⟨Pp, hPp⟩ := hp_a0.exists_le_sylow
 have hPp_char : (Pp : Subgroup Abar).Characteristic :=
  Pp.characteristic_of_normal (Subgroup.normal_of_isMulCommutative _)
 let Pbar : Subgroup (G ⧸ F) := (Pp : Subgroup Abar).map Abar.subtype
 have : Pbar.Normal := inferInstance
 have hPbar_p : IsPGroup p Pbar := Pp.isPGroup'.map Abar.subtype
 have hPbar_ne : Pbar ≠ ⊥ := by
  intro hb; have hmem : (a0 : G ⧸ F) ∈ Pbar := ⟨a0, hPp (Subgroup.mem_zpowers a0), rfl⟩
  rw [hb] at hmem; have h1 : a0 = 1 := Subtype.ext hmem; rw [h1, orderOf_one] at ha0
  exact hp.ne_one ha0.symm
 have hPbar_leC : Pbar ≤ Cbar := by
  rintro _ ⟨a, _, rfl⟩; obtain ⟨c, _, hc⟩ := a.2; change (a : G ⧸ F) ∈ Cbar; rw [<- hc]; exact c.2
 let D : Subgroup G := Pbar.comap qF ⊓ C; have : D.Normal := Subgroup.normal_inf_normal _ _
 have hDmap : D.map qF = Pbar := by
  apply le_antisymm
  ·rintro _ ⟨d, hd, rfl⟩; exact hd.1
  ·intro y hy
   obtain ⟨c, hcC, rfl⟩ := hPbar_leC hy; exact ⟨c, ⟨hy, hcC⟩, rfl⟩
 let KDF : Subgroup D := F.subgroupOf D
 have hKDF_Z : KDF ≤ Subgroup.center D := by
  intro d hd; apply Subgroup.mem_center_iff.mpr; intro e
  exact Subtype.ext (Subgroup.mem_centralizer_iff.mp e.2.2 d.1 hd).symm
 have hKDF_comm : ∀ a ∈ KDF, ∀ b ∈ KDF, a * b = b * a := fun a ha b _ =>
  (Subgroup.mem_center_iff.mp (hKDF_Z ha) b).symm
 let R : Subgroup D :=
  {carrier := {d | d ∈ KDF ∧ (orderOf d).Coprime p}
   one_mem' := ⟨KDF.one_mem, by simp⟩
   mul_mem' := fun {a b} ha hb => by
    refine ⟨KDF.mul_mem ha.1 hb.1, ?_⟩; have hcomm : Commute a b := hKDF_comm a ha.1 b hb.1
    exact (ha.2.mul_left hb.2).coprime_dvd_left (hcomm.orderOf_mul_dvd_mul_orderOf)
   inv_mem' := fun {a} ha => ⟨KDF.inv_mem ha.1, by rw [orderOf_inv]; exact ha.2⟩ }
 have hRZ : R ≤ Subgroup.center D := fun r hr => hKDF_Z hr.1
 have hRn : R.Normal := ⟨fun r hr d => by
  have hdr := Subgroup.mem_center_iff.mp (hRZ hr) d
  rwa [hdr, mul_inv_cancel_right]⟩
 have hRcop : (Nat.card R).Coprime p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; intro hpR
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := R) p hpR
  have hcop_r : (orderOf (r : D)).Coprime p := r.2.2; rw [Subgroup.orderOf_coe, hr] at hcop_r
  have hp1 : p = 1 := by simpa [Nat.Coprime] using hcop_r
  exact hp.ne_one hp1
 have hDR_p : IsPGroup p (D ⧸ R) := by
  rw [IsPGroup.iff_orderOf]; intro y; obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective R y
  have hqd : qF d.1 ∈ Pbar := d.2.1; obtain ⟨k, hk⟩ := hPbar_p.exists_card_eq
  have hd_pk : d ^ p ^ k ∈ KDF := by
   change (d ^ p ^ k).1 ∈ F; rw [Subgroup.coe_pow]; apply (QuotientGroup.eq_one_iff _).mp
   change qF (d.1 ^ p ^ k) = 1; rw [map_pow, <- hk]
   exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨qF d.1, hqd⟩ : Pbar)))
  let w : D := d ^ p ^ k; let r := (orderOf w).factorization p
  have hpr_dvd : p ^ r ∣ orderOf w := Nat.ordProj_dvd (orderOf w) p; let m := orderOf w / p ^ r
  have hm_cop : m.Coprime p := by
   rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
   exact Nat.not_dvd_ordCompl hp (orderOf_pos w).ne'
  have hwm : orderOf (w ^ p ^ r) = m := by
   rw [orderOf_pow_of_dvd (pow_ne_zero r hp.ne_zero) hpr_dvd]
  have hwR : w ^ p ^ r ∈ R := ⟨KDF.pow_mem hd_pk _, hwm.symm ▸ hm_cop⟩
  have hpow1 : (QuotientGroup.mk' R d) ^ p ^ (k + r) = 1 := by
   have h1 : (QuotientGroup.mk' R d) ^ p ^ (k + r) = QuotientGroup.mk' R (w ^ p ^ r) := by
    rw [pow_add, pow_mul, <- map_pow, <- map_pow]
   rw [h1]; exact (QuotientGroup.eq_one_iff _).mpr hwR
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow1); exact ⟨e, he⟩
 have hRidx_cop : (Nat.card R).Coprime R.index := by
  obtain ⟨e, he⟩ := hDR_p.exists_card_eq; change (Nat.card R).Coprime (Nat.card (D ⧸ R)); rw [he]
  exact hRcop.pow_right e
 obtain ⟨S, hS⟩ := Subgroup.exists_right_complement'_of_coprime (N := R) hRidx_cop
 have hScard : Nat.card S = R.index := hS.symm.index_eq_card.symm
 have hSp : IsPGroup p S := by
  obtain ⟨e, he⟩ := hDR_p.exists_card_eq; exact IsPGroup.of_card (hScard.trans he)
 have hSchar : ∀ d : D, d ∈ S ↔ d ^ Nat.card S = 1 := by
  intro d; constructor
  ·intro hd
   exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨d, hd⟩ : S)))
  ·intro hd
   obtain ⟨⟨r, s⟩, hrs⟩ := hS.2 d; change r.1 * s.1 = d at hrs
   have hcomm : Commute r.1 s.1 := (Subgroup.mem_center_iff.mp (hRZ r.2) s.1).symm
   have hspow : s.1 ^ Nat.card S = 1 := congrArg Subtype.val (pow_card_eq_one' (x := s))
   have hrpow : r.1 ^ Nat.card S = 1 := by
    have h1 : (r.1 * s.1) ^ Nat.card S = 1 := hrs.symm ▸ hd
    rw [hcomm.mul_pow, hspow, mul_one] at h1; exact h1
   have hrR : r.1 ^ Nat.card R = 1 := congrArg Subtype.val (pow_card_eq_one' (x := r))
   have hr1 : r.1 = 1 := by
    have hd1 : orderOf r.1 ∣ Nat.card R := orderOf_dvd_of_pow_eq_one hrR
    have hd2 : orderOf r.1 ∣ Nat.card S := orderOf_dvd_of_pow_eq_one hrpow
    have hd0 : orderOf r.1 ∣ Nat.gcd (Nat.card R) (Nat.card S) := Nat.dvd_gcd hd1 hd2
    rw [hScard, show Nat.gcd (Nat.card R) R.index = 1 from hRidx_cop] at hd0
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd0)
   rw [<- hrs, hr1, one_mul]; exact s.2
 let SG : Subgroup G := S.map D.subtype
 have hSGn : SG.Normal := by
  constructor; rintro _ ⟨s, hs, rfl⟩ g
  refine ⟨⟨g * s.1 * g⁻¹, Subgroup.Normal.conj_mem ‹D.Normal› s.1 s.2 g⟩, ?_, rfl⟩
  change (⟨g * s.1 * g⁻¹, Subgroup.Normal.conj_mem ‹D.Normal› s.1 s.2 g⟩ : D) ∈ S; rw [hSchar]
  apply Subtype.ext; change (g * s.1 * g⁻¹) ^ Nat.card S = 1
  rw [conj_pow, show s.1 ^ Nat.card S = 1 from congrArg Subtype.val ((hSchar s).mp hs),
   mul_one, mul_inv_cancel]
 have hSGp : IsPGroup p SG := hSp.map D.subtype
 have hpG : p ∣ Nat.card G :=
  hpA.trans (Abar.card_subgroup_dvd_card.trans F.card_quotient_dvd_card)
 have hSG_leF : SG ≤ F := by
  rcases hprimes p hp hpG with rfl | rfl
  ·exact le_normalPCore hSGn hSGp
  ·have hle := le_normalPCore hSGn hSGp
   rw [hO3] at hle; exact le_trans hle bot_le
 have hD_leF : D ≤ F := by
  intro d hd; obtain ⟨⟨r, s⟩, hrs⟩ := hS.2 ⟨d, hd⟩
  have hval : r.1.1 * s.1.1 = d := congrArg Subtype.val hrs; rw [<- hval]
  exact F.mul_mem r.2.1 (hSG_leF ⟨s.1, s.2, rfl⟩)
 apply hPbar_ne; rw [<- hDmap, eq_bot_iff]; rintro _ ⟨d, hd, rfl⟩
 exact (QuotientGroup.eq_one_iff d).mpr (hD_leF hd)
theorem card_le_of_cyclic_normal_of_centralizer_le {G : Type*} [Group G] [Finite G]
  (D : Subgroup G) [hD : D.Normal] [IsCyclic D]
  (hCD : Subgroup.centralizer (D : Set G) ≤ D) :
  Nat.card G ≤ Nat.card D * (Nat.card D).totient := by
 let ψ : G →* MulAut D :=
  {toFun := fun g => MulAut.conjNormal (H := D) g
   map_one' := map_one _
   map_mul' := fun g1 g2 => map_mul _ g1 g2 }
 have hker : ψ.ker = Subgroup.centralizer (D : Set G) := by
  ext g; constructor
  ·intro hg
   rw [Subgroup.mem_centralizer_iff]; intro s hs
   have h1 : MulAut.conjNormal (H := D) g ⟨s, hs⟩ = ⟨s, hs⟩ := by
    change ψ g ⟨s, hs⟩ = ⟨s, hs⟩; rw [MonoidHom.mem_ker.mp hg]; rfl
   exact (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val h1)).symm
  ·intro hg
   apply MonoidHom.mem_ker.mpr; ext s; change g * s.1 * g⁻¹ = s.1
   exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hg s.1 s.2).symm
 have haut : Nat.card (MulAut D) = (Nat.card D).totient := by rw [IsCyclic.card_mulAut]
 have hidx : (Subgroup.centralizer (D : Set G)).index ∣ (Nat.card D).totient := by
  rw [<- hker, Subgroup.index_ker, <- haut]; exact ψ.range.card_subgroup_dvd_card
 have hpos : 0 < (Nat.card D).totient := Nat.totient_pos.mpr Nat.card_pos
 have hile := Nat.le_of_dvd hpos hidx; have hcle := Subgroup.card_le_of_le hCD
 rw [<- (Subgroup.centralizer (D : Set G)).card_mul_index]; exact Nat.mul_le_mul hcle hile
theorem exists_pow_lt_orderOf_of_mem_zpowers {G : Type*} [Group G] {x y : G}
  (hpos : 0 < orderOf x) (hy : y ∈ Subgroup.zpowers x) :
  ∃ n : ℕ, n < orderOf x ∧ x ^ n = y := by
 obtain ⟨i, hi⟩ := hy; have hi' : x ^ i = y := hi
 have h0 : 0 ≤ i % (orderOf x : ℤ) := Int.emod_nonneg i (by omega)
 have h1 : i % (orderOf x : ℤ) < (orderOf x : ℤ) := Int.emod_lt_of_pos i (by omega)
 refine ⟨(i % (orderOf x : ℤ)).toNat, by omega, ?_⟩
 rw [<- hi', <- zpow_natCast, Int.toNat_of_nonneg h0]
 exact zpow_eq_zpow_iff_modEq.mpr (Int.mod_modEq i (orderOf x))
theorem conj_eq_inv_of_card_eight {T : Type*} [Group T] [Finite T] (hT : Nat.card T = 8)
  {x q : T} (hx : orderOf x = 4) (hnc : q * x ≠ x * q) :
  (Subgroup.zpowers x).index = 2 ∧ ∀ a ∈ Subgroup.zpowers x, q * a * q⁻¹ = a⁻¹ := by
 have hidx : (Subgroup.zpowers x).index = 2 := by
  have h := (Subgroup.zpowers x).card_mul_index; rw [Nat.card_zpowers, hx, hT] at h; omega
 have hn : (Subgroup.zpowers x).Normal := Subgroup.normal_of_index_eq_two hidx
 have hx4 : x ^ 4 = 1 := hx ▸ pow_orderOf_eq_one x
 have hmem : q * x * q⁻¹ ∈ Subgroup.zpowers x := hn.conj_mem x (Subgroup.mem_zpowers x) q
 have ho : orderOf (q * x * q⁻¹) = 4 := ((MulAut.conj q).orderOf_eq x).trans hx
 have hconj : q * x * q⁻¹ = x⁻¹ := by
  obtain ⟨n, hn4, hn⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hx]; decide) hmem
  rw [hx] at hn4; interval_cases n
  ·rw [<- hn, pow_zero, orderOf_one] at ho
   omega
  ·exfalso
   apply hnc; rw [pow_one] at hn; exact mul_inv_eq_iff_eq_mul.mp hn.symm
  ·exfalso
   have h2 : (x ^ 2) ^ 2 = 1 := by rw [<- pow_mul]; exact hx4
   have hd := orderOf_dvd_of_pow_eq_one h2; rw [hn, ho] at hd; omega
  ·rw [<- hn]
   exact eq_inv_of_mul_eq_one_left (by rw [<- pow_succ]; exact hx4)
 refine ⟨hidx, fun a ha => ?_⟩
 obtain ⟨k, hk⟩ := ha; have hk' : x ^ k = a := hk; rw [<- hk', <- conj_zpow, hconj, inv_zpow]
theorem quaternion_of_card_eight {T : Type*} [Group T] [Finite T] (hT : Nat.card T = 8)
  {x q : T} (hx : orderOf x = 4) (hq : orderOf q = 4) (hnc : q * x ≠ x * q) :
  orderOf (x * q) = 4 ∧ ∀ g : T, orderOf g = 2 -> g = x ^ 2 := by
 obtain ⟨hidx, hinv⟩ := conj_eq_inv_of_card_eight hT hx hnc
 have hx4 : x ^ 4 = 1 := hx ▸ pow_orderOf_eq_one x
 have hq4 : q ^ 4 = 1 := hq ▸ pow_orderOf_eq_one q
 have hq2 : q ^ 2 ≠ 1 := fun h => by
  have hd := orderOf_dvd_of_pow_eq_one h; rw [hq] at hd; omega
 have hqA : q ∉ Subgroup.zpowers x := by
  intro hmem; obtain ⟨k, hk⟩ := hmem; have hk' : x ^ k = q := hk
  have hc : Commute (x ^ k) x := (Commute.refl x).zpow_left k; rw [hk'] at hc; exact hnc hc.eq
 have hsq : ∀ a ∈ Subgroup.zpowers x, (a * q) ^ 2 = q ^ 2 := by
  intro a ha; have h := hinv a ha
  calc (a * q) ^ 2 = a * (q * a * q⁻¹) * q ^ 2 := by rw [pow_two, pow_two]; group
   _ = q ^ 2 := by rw [h, mul_inv_cancel, one_mul]
 refine ⟨?_, ?_⟩
 ·have h2 : (x * q) ^ 2 ≠ 1 := by
   rw [hsq x (Subgroup.mem_zpowers x)]; exact hq2
  have h4 : (x * q) ^ 4 = 1 := by
   calc (x * q) ^ 4 = ((x * q) ^ 2) ^ 2 := pow_mul _ 2 2
    _ = (q ^ 2) ^ 2 := by rw [hsq x (Subgroup.mem_zpowers x)]
    _ = q ^ 4 := (pow_mul _ 2 2).symm
    _ = 1 := hq4
  exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
 ·intro g hg
  have hg2 : g ^ 2 = 1 := hg ▸ pow_orderOf_eq_one g; by_cases hgA : g ∈ Subgroup.zpowers x
  ·obtain ⟨n, hn4, hn⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hx]; decide) hgA
   rw [hx] at hn4; interval_cases n
   ·rw [<- hn, pow_zero, orderOf_one] at hg
    omega
   ·rw [<- hn, pow_one, hx] at hg
    omega
   ·exact hn.symm
   ·exfalso
    rw [<- hn, <- pow_mul] at hg2; have hd := orderOf_dvd_of_pow_eq_one hg2; rw [hx] at hd; omega
  ·exfalso
   have hmem : g * q⁻¹ ∈ Subgroup.zpowers x := by
    rw [Subgroup.mul_mem_iff_of_index_two hidx]; constructor
    ·intro h
     exact absurd h hgA
    ·intro h
     exact absurd (inv_mem_iff.mp h) hqA
   have h := hsq (g * q⁻¹) hmem; rw [inv_mul_cancel_right, hg2] at h; exact hq2 h.symm
theorem card_eq_eight_of_rational_of_unique_involution {G : Type*} [Group G] [Finite G]
  [Group.IsSolvable G] (hr : (∀ (r₉ : G) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)))
  (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card G -> p = 2 ∨ p = 3)
  (hO3 : (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup G) = ⊥) (h16 : ¬ 16 ∣ Nat.card G) (S : Subgroup G)
  (hS : Nat.card S = 8) {z : G} (huniq : ∀ g ∈ S, orderOf g = 2 -> g = z) :
  Nat.card G = 8 := by
 classical
 let D := (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup G)
 have hDn : D.Normal := normalPCore_normal 2; have hDp : IsPGroup 2 D := normalPCore_isPGroup 2
 have hCD : Subgroup.centralizer (D : Set G) ≤ D :=
  centralizer_normalPCore_two_le_of_two_three hprimes hO3
 obtain ⟨k, hk⟩ := hDp.exists_card_eq
 have h8G : 8 ∣ Nat.card G := by
  rw [<- hS]; exact S.card_subgroup_dvd_card
 have hk3 : k ≤ 3 := by
  by_contra hlt; apply h16; have h1 : 2 ^ 4 ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
  have h2 : 2 ^ k ∣ Nat.card G := by
   rw [<- hk]; exact D.card_subgroup_dvd_card
  exact h1.trans h2
 have hDS : D ≤ S := by
  have hsup : Nat.card (D ⊔ S : Subgroup G) ∣ 2 ^ (k + 3) := by
   have h := card_sup_dvd_mul_of_normal D S; rw [hk, hS] at h; rw [pow_add]; exact h
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hsup
  have hm3 : m ≤ 3 := by
   by_contra hlt; apply h16; have h1 : 2 ^ 4 ∣ 2 ^ m := pow_dvd_pow 2 (by omega)
   have h2 : 2 ^ m ∣ Nat.card G := by
    rw [<- hm]; exact (D ⊔ S).card_subgroup_dvd_card
   exact h1.trans h2
  have hle : Nat.card (D ⊔ S : Subgroup G) ≤ Nat.card S := by
   rw [hm, hS]; exact Nat.pow_le_pow_right (by decide) hm3
  have heq : S = D ⊔ S := Subgroup.eq_of_le_of_card_ge le_sup_right hle
  exact le_sup_left.trans heq.ge
 have hbound : IsCyclic D -> Nat.card G ≤ Nat.card D * (Nat.card D).totient := fun _ =>
  card_le_of_cyclic_normal_of_centralizer_le D hCD
 have hpos : 0 < Nat.card G := Nat.card_pos; interval_cases k
 ·have hk1 : Nat.card D = 1 := hk
  have hsub : Subsingleton D := (Nat.card_eq_one_iff_unique.mp hk1).1
  have hb := hbound inferInstance; rw [hk1, Nat.totient_one] at hb; omega
 ·have hk2 : Nat.card D = 2 := hk
  have hb := hbound (isCyclic_of_prime_card (p := 2) hk2); rw [hk2, Nat.totient_two] at hb; omega
 ·have hk4 : Nat.card D = 4 := hk
  have hex : ∃ d : D, orderOf d = 4 := by
   by_contra hno
   have hall : ∀ d : D, d = 1 ∨ (d : G) = z := by
    intro d; have hd := orderOf_dvd_natCard d; rw [hk4] at hd
    obtain ⟨i, hi, ho⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp hd; interval_cases i
    ·left
     have ho' : orderOf d = 1 := ho; exact orderOf_eq_one_iff.mp ho'
    ·right
     have ho' : orderOf d = 2 := ho
     exact huniq d.1 (hDS d.2) ((Subgroup.orderOf_coe d).trans ho')
    ·have ho' : orderOf d = 4 := ho
     exact absurd ⟨d, ho'⟩ hno
   have hsub : (D : Set G) ⊆ {1, z} := fun g hg => by
    rcases hall ⟨g, hg⟩ with h | h
    ·left
     exact congrArg Subtype.val h
    ·right
     exact h
   have h1 : Nat.card D = (D : Set G).ncard := Nat.card_coe_set_eq (D : Set G)
   have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
   have h3 := Set.ncard_insert_le (1 : G) ({z} : Set G); rw [Set.ncard_singleton] at h3; omega
  obtain ⟨d, hd⟩ := hex; have hb := hbound (isCyclic_of_orderOf_eq_card d (hd.trans hk4.symm))
  rw [hk4, show Nat.totient 4 = 2 by decide] at hb
  omega
 ·have hk8 : Nat.card D = 8 := hk
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup D; rw [hk8] at hcard
  have hq1 : Nat.card (G ⧸ D) = 1 := by
   by_contra hne; have hqpos : 0 < Nat.card (G ⧸ D) := Nat.card_pos
   have : Nontrivial (G ⧸ D) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
   have h2 : 2 ∣ Nat.card (G ⧸ D) := two_dvd_card_of_all_real
    (fun y => isConj_inv_of_rational (isRational_quotient hr D) y)
   omega
  omega
theorem exists_quaternion_quotient {H : Type} [Group H] [Finite H] [Group.IsSolvable H]
  (hr : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card H -> p = 2 ∨ p = 3)
  {x q : H} (hx : orderOf x = 4)
  (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 4)
  (P : Sylow 2 H) (hP : Nat.card P = 8) (hxP : x ∈ P) (hqP : q ∈ P) (hq : orderOf q = 4)
  (hqx : q ∉ Subgroup.zpowers x) :
  ∃ (Q : Type) (_ : Group Q) (f : H →* Q), Function.Surjective f ∧ Nat.card Q = 8 ∧
   ∃ i j : Q, orderOf i = 4 ∧ orderOf j = 4 ∧ i * j ≠ j * i ∧ orderOf (i * j) = 4 := by
 classical
 let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 let K := (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)
 have hKn : K.Normal := normalPCore_normal 3; have hKp : IsPGroup 3 K := normalPCore_isPGroup 3
 let π := QuotientGroup.mk' K; have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective K
 let T : Subgroup H := (P : Subgroup H); have hT : Nat.card T = 8 := hP; let xT : T := ⟨x, hxP⟩
 let qT : T := ⟨q, hqP⟩; have hxT : orderOf xT = 4 := (Subgroup.orderOf_mk _ _).trans hx
 have hqT : orderOf qT = 4 := (Subgroup.orderOf_mk _ _).trans hq
 have hncH : q * x ≠ x * q := by
  intro h
  have hmem : q ∈ Subgroup.centralizer ({x} : Set H) :=
   Subgroup.mem_centralizer_singleton_iff.mpr h
  have hle : Subgroup.zpowers x ≤ Subgroup.centralizer ({x} : Set H) :=
   Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have heq := Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, hx]; exact hc.le)
  apply hqx; rw [heq]; exact hmem
 have hnc : qT * xT ≠ xT * qT := fun h => hncH (congrArg Subtype.val h)
 obtain ⟨hxq, huT⟩ := quaternion_of_card_eight hT hxT hqT hnc
 let φ : T →* H ⧸ K := π.comp T.subtype
 have hφ : Function.Injective φ := by
  rw [injective_iff_map_eq_one]; intro t ht
  have htK : (t : H) ∈ K := (QuotientGroup.eq_one_iff (t : H)).mp ht
  have h1 : orderOf (t : H) ∣ 8 := by
   have h := orderOf_dvd_natCard t; rwa [hT, <- Subgroup.orderOf_coe] at h
  obtain ⟨a, ha⟩ := hKp.exists_card_eq
  have h2 : orderOf (t : H) ∣ 3 ^ a := by
   have h := orderOf_dvd_natCard (⟨(t : H), htK⟩ : K); rwa [Subgroup.orderOf_mk, ha] at h
  have hd0 := Nat.dvd_gcd h1 h2
  have hcop : Nat.Coprime 8 (3 ^ a) := Nat.Coprime.pow_right a (by decide)
  rw [show Nat.gcd 8 (3 ^ a) = 1 from hcop] at hd0
  exact Subtype.ext (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd0))
 have hrb : (∀ (r₉ : (H ⧸ K)) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)) := isRational_quotient hr K
 have hprimesb : ∀ p : ℕ, p.Prime -> p ∣ Nat.card (H ⧸ K) -> p = 2 ∨ p = 3 := fun p hp hd =>
  hprimes p hp (hd.trans K.card_quotient_dvd_card)
 have hO3 : (sSup {N₉ : Subgroup (H ⧸ K) | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup (H ⧸ K)) = ⊥ := normalPCore_quotient_eq_bot 3
 have h16 : ¬ 16 ∣ Nat.card (H ⧸ K) := by
  intro h; have h16H : 16 ∣ Nat.card H := h.trans K.card_quotient_dvd_card
  have hd : 16 ∣ Nat.card T := P.pow_dvd_card_of_pow_dvd_card (n := 4) h16H; rw [hT] at hd; omega
 have hScard : Nat.card φ.range = 8 := by
  rw [<- hT]; exact Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv.symm
 have huniq : ∀ g ∈ φ.range, orderOf g = 2 -> g = φ (xT ^ 2) := by
  rintro _ ⟨t, rfl⟩ ht; rw [orderOf_injective φ hφ t] at ht; exact congrArg φ (huT t ht)
 have hcard : Nat.card (H ⧸ K) = 8 :=
  card_eq_eight_of_rational_of_unique_involution hrb hprimesb hO3 h16 φ.range hScard huniq
 refine ⟨H ⧸ K, inferInstance, π, hsurj, hcard, φ xT, φ qT, ?_, ?_, ?_, ?_⟩
 ·rw [orderOf_injective φ hφ]
  exact hxT
 ·rw [orderOf_injective φ hφ]
  exact hqT
 ·intro h
  rw [<- map_mul, <- map_mul] at h; exact hnc (hφ h).symm
 ·rw [<- map_mul, orderOf_injective φ hφ]
  exact hxq
end CaseQ

-- ===== Mod =====

section ModActionTools
variable {H V : Type*} [Group H] [CommGroup V]

theorem act_mul_apply (act : H →* MulAut V) (a b : H) (v : V) :
  act (a * b) v = act a (act b v) := by
 rw [map_mul, MulAut.mul_apply]
theorem act_one_apply (act : H →* MulAut V) (v : V) : act 1 v = v := by
 rw [map_one, MulAut.one_apply]
theorem act_conj_apply (act : H →* MulAut V) (k g : H) (v : V) :
  act (k * g * k⁻¹) (act k v) = act k (act g v) := by
 rw [<- act_mul_apply, inv_mul_cancel_right, act_mul_apply]
theorem act_pow_eq (act : H →* MulAut V) {g : H} {v : V} {n : ℕ} (hg : act g v = v ^ n)
  (j : ℕ) : act (g ^ j) v = v ^ (n ^ j) := by
 induction j with
 | zero => rw [pow_zero, act_one_apply, pow_zero, pow_one]
 | succ j ih => rw [pow_succ, act_mul_apply, hg, map_pow, ih, <- pow_mul, <- pow_succ]
theorem act_pow_eq_inv_of_odd (act : H →* MulAut V) {a : H} {v : V} (ha : act a v = v⁻¹)
  {m : ℕ} (hm : ¬ 2 ∣ m) : act (a ^ m) v = v⁻¹ := by
 obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
 have h2 : act (a ^ 2) v = v := by
  rw [pow_two, act_mul_apply, ha, map_inv, ha, inv_inv]
 have ht : act ((a ^ 2) ^ t) v = v := by
  induction t with
  | zero => rw [pow_zero, act_one_apply]
  | succ t ih =>
   rw [pow_succ, act_mul_apply, h2]; exact ih (by omega)
 rw [pow_succ, pow_mul, act_mul_apply, ha, map_inv, ht]
theorem pow_eq_pow_of_mod_five {v : V} (hv5 : v ^ 5 = 1) {a b : ℕ} (hab : a % 5 = b % 5) :
  v ^ a = v ^ b := by
 have key : ∀ c : ℕ, v ^ c = v ^ (c % 5) := by
  intro c
  calc v ^ c = v ^ (5 * (c / 5) + c % 5) := by rw [Nat.div_add_mod]
   _ = v ^ (c % 5) := by rw [pow_add, pow_mul, hv5, one_pow, one_mul]
 rw [key a, key b, hab]
theorem eq_one_of_inv_eq_self_of_pow_five {v : V} (hv5 : v ^ 5 = 1) (hv : v⁻¹ = v) : v = 1 := by
 have h2 : v ^ 2 = 1 := by
  rw [pow_two]; nth_rewrite 1 [<- hv]; exact inv_mul_cancel v
 calc v = v ^ 1 := (pow_one v).symm
  _ = v ^ 6 := pow_eq_pow_of_mod_five hv5 rfl
  _ = (v ^ 2) ^ 3 := by rw [<- pow_mul]
  _ = 1 := by rw [h2, one_pow]
theorem act_eq_inv_of_sq_eq_one (act : H →* MulAut V) {t : H} (ht : t ^ 2 = 1)
  (hfix : ∀ v : V, act t v = v -> v = 1) (v : V) : act t v = v⁻¹ := by
 have h : act t (v * act t v) = v * act t v := by
  rw [map_mul, <- act_mul_apply, <- pow_two, ht, act_one_apply, mul_comm]
 exact eq_inv_of_mul_eq_one_right (hfix _ h)
theorem four_dvd_orderOf_of_act_eq_sq (act : H →* MulAut V) {g : H} {v : V} (hv5 : v ^ 5 = 1)
  (hv : v ≠ 1) (hg : act g v = v ^ 2) : 4 ∣ orderOf g := by
 let : Fact (Nat.Prime 5) := ⟨by decide⟩
 have ho : orderOf v = 5 := orderOf_eq_prime hv5 hv
 have he : v ^ (2 ^ orderOf g) = v ^ 1 := by
  rw [<- act_pow_eq act hg, pow_orderOf_eq_one, act_one_apply, pow_one]
 have hm := pow_eq_pow_iff_modEq.mp he; rw [ho] at hm
 let u := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)
 have hou : orderOf u = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
 have hu : u ^ orderOf g = 1 := by
  apply Units.ext; change (2 : ZMod 5) ^ orderOf g = 1
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
   ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hm)
 have hd := orderOf_dvd_of_pow_eq_one hu; rwa [hou] at hd
theorem exists_two_power_element_of_act_eq_sq [Finite H] (act : H →* MulAut V) {g₁ : H} {v : V}
  (hv5 : v ^ 5 = 1) (hg₁ : act g₁ v = v ^ 2) :
  ∃ (g : H) (a n : ℕ), orderOf g = 2 ^ a ∧ act g v = v ^ n ∧ act (g ^ 2) v = v⁻¹ := by
 have hpos : 0 < orderOf g₁ := orderOf_pos g₁
 have hmdvd : orderOf g₁ / 2 ^ (orderOf g₁).factorization 2 ∣ orderOf g₁ :=
  Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ 2)
 have hmodd : ¬ 2 ∣ orderOf g₁ / 2 ^ (orderOf g₁).factorization 2 :=
  Nat.not_dvd_ordCompl Nat.prime_two hpos.ne'
 have hm0 : orderOf g₁ / 2 ^ (orderOf g₁).factorization 2 ≠ 0 := fun h =>
  hmodd (h ▸ dvd_zero 2)
 refine ⟨g₁ ^ (orderOf g₁ / 2 ^ (orderOf g₁).factorization 2), (orderOf g₁).factorization 2,
  2 ^ (orderOf g₁ / 2 ^ (orderOf g₁).factorization 2), ?_, act_pow_eq act hg₁ _, ?_⟩
 ·rw [orderOf_pow_of_dvd hm0 hmdvd]
  exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hm0)
   (Nat.ordProj_mul_ordCompl_eq_self _ 2).symm
 ·have h2 : act (g₁ ^ 2) v = v⁻¹ := by
   rw [act_pow_eq act hg₁ 2]; exact eq_inv_of_mul_eq_one_left (by rw [<- pow_succ]; exact hv5)
  rw [<- pow_mul, mul_comm, pow_mul]; exact act_pow_eq_inv_of_odd act h2 hmodd
end ModActionTools

section ModGroupTools
theorem eq_pow_of_mem_zpowers_of_orderOf_eq_four {G : Type*} [Group G] {g y : G}
  (hg : orderOf g = 4) (hy : y ∈ Subgroup.zpowers g) :
  y = 1 ∨ y = g ∨ y = g ^ 2 ∨ y = g ^ 3 := by
 obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hy
 have hpos : (0 : ℤ) < orderOf g := by rw [hg]; norm_num
 obtain ⟨k, hk4, hk⟩ : ∃ k : ℕ, k < 4 ∧ g ^ k = y := by
  refine ⟨(i % (orderOf g : ℤ)).toNat, ?_, ?_⟩
  ·have h1 := Int.emod_lt_of_pos i hpos
   have h2 := Int.emod_nonneg i hpos.ne'
   rw [hg] at h1 h2 ⊢
   omega
  ·rw [<- hi, <- zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg i hpos.ne')]
   exact zpow_eq_zpow_iff_modEq.mpr (Int.mod_modEq i (orderOf g))
 rw [<- hk]; interval_cases k
 ·exact Or.inl (pow_zero g)
 ·exact Or.inr (Or.inl (pow_one g))
 ·exact Or.inr (Or.inr (Or.inl rfl))
 ·exact Or.inr (Or.inr (Or.inr rfl))
theorem orderOf_eq_four_of_dvd_eight {G : Type*} [Group G] {a : G} (hd : orderOf a ∣ 8)
  (h8 : orderOf a ≠ 8) (h2 : a ^ 2 ≠ 1) : orderOf a = 4 := by
 have hn2 : ¬ orderOf a ∣ 2 := fun hh => h2 (orderOf_dvd_iff_pow_eq_one.mp hh)
 have hle := Nat.le_of_dvd (by decide : 0 < 8) hd
 have hpos : 0 < orderOf a := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hd; omega)
 interval_cases n : orderOf a <;> omega
theorem exists_conj_mem_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
  (P : Sylow p G) {g : G} (hg : IsPGroup p (Subgroup.zpowers g)) : ∃ k : G, k * g * k⁻¹ ∈ P := by
 obtain ⟨P', hP'⟩ := hg.exists_le_sylow; obtain ⟨k, hk⟩ := MulAction.exists_smul_eq G P' P
 refine ⟨k, ?_⟩
 have hmem : k * g * k⁻¹ ∈ ((k • P' : Sylow p G) : Set G) := by
  rw [Sylow.coe_smul]; exact ⟨g, hP' (Subgroup.mem_zpowers g), rfl⟩
 rwa [hk] at hmem
theorem card_centralizer_eq_four_of_card_eq_eight {Q : Type*} [Group Q] [Finite Q]
  (hQ : Nat.card Q = 8) {x y : Q} (hx : orderOf x = 4) (hxy : x * y ≠ y * x) :
  Nat.card (Subgroup.centralizer ({x} : Set Q)) = 4 := by
 obtain ⟨m, hm⟩ : 4 ∣ Nat.card (Subgroup.centralizer ({x} : Set Q)) := by
  rw [<- hx, <- Nat.card_zpowers]
  exact Subgroup.card_dvd_of_le
   (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
 have h2 : Nat.card (Subgroup.centralizer ({x} : Set Q)) ≤ 8 :=
  hQ ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)
 have h3 : Nat.card (Subgroup.centralizer ({x} : Set Q)) ≠ 8 := by
  intro h8
  have htop : Subgroup.centralizer ({x} : Set Q) = ⊤ :=
   Subgroup.eq_top_of_card_eq _ (h8.trans hQ.symm)
  have hy : y ∈ Subgroup.centralizer ({x} : Set Q) := htop ▸ Subgroup.mem_top y
  exact hxy (Subgroup.mem_centralizer_singleton_iff.mp hy).symm
 have h4 : 0 < Nat.card (Subgroup.centralizer ({x} : Set Q)) := Nat.card_pos; omega
theorem centralizer_eq_zpowers_of_card_eq_eight {Q : Type*} [Group Q] [Finite Q]
  (hQ : Nat.card Q = 8) {x y : Q} (hx : orderOf x = 4) (hxy : x * y ≠ y * x) :
  Subgroup.centralizer ({x} : Set Q) = Subgroup.zpowers x :=
 (Subgroup.eq_of_le_of_card_ge
  (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  (by rw [card_centralizer_eq_four_of_card_eq_eight hQ hx hxy, Nat.card_zpowers, hx])).symm
theorem not_isConj_of_card_eq_eight {Q : Type*} [Group Q] [Finite Q]
  (hQ : Nat.card Q = 8) {x y : Q} (hx : orderOf x = 4) (hxy : x * y ≠ y * x) : ¬ IsConj x y := by
 intro hc
 have hidx : (Subgroup.zpowers x).index = 2 := by
  have e := (Subgroup.zpowers x).card_mul_index; rw [Nat.card_zpowers, hx, hQ] at e; omega
 have hnorm : (Subgroup.zpowers x).Normal := Subgroup.normal_of_index_eq_two hidx
 obtain ⟨c, hc⟩ := isConj_iff.mp hc
 have hy : y ∈ Subgroup.zpowers x := hc ▸ hnorm.conj_mem x (Subgroup.mem_zpowers x) c
 have hy' : y ∈ Subgroup.centralizer ({x} : Set Q) :=
  (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)) hy
 exact hxy (Subgroup.mem_centralizer_singleton_iff.mp hy').symm
theorem quaternion_three_classes {Q : Type*} [Group Q] [Finite Q] (hQ : Nat.card Q = 8)
  {i j : Q} (hi : orderOf i = 4) (hj : orderOf j = 4) (hij : i * j ≠ j * i)
  (hk : orderOf (i * j) = 4) :
  Nat.card (Subgroup.centralizer ({i} : Set Q)) = 4 ∧
  Nat.card (Subgroup.centralizer ({j} : Set Q)) = 4 ∧
  Nat.card (Subgroup.centralizer ({i * j} : Set Q)) = 4 ∧
  ¬ IsConj i j ∧ ¬ IsConj i (i * j) ∧ ¬ IsConj j (i * j) := by
 have hji : j * i ≠ i * j := fun e => hij e.symm
 have hki : (i * j) * i ≠ i * (i * j) := fun e =>
  hij (mul_left_cancel ((mul_assoc i j i).symm.trans e)).symm
 have hkj : (i * j) * j ≠ j * (i * j) := fun e =>
  hij (mul_right_cancel (e.trans (mul_assoc j i j).symm))
 exact ⟨card_centralizer_eq_four_of_card_eq_eight hQ hi hij,
  card_centralizer_eq_four_of_card_eq_eight hQ hj hji,
  card_centralizer_eq_four_of_card_eq_eight hQ hk hki,
  not_isConj_of_card_eq_eight hQ hi hij,
  fun c => not_isConj_of_card_eq_eight hQ hk hki c.symm,
  fun c => not_isConj_of_card_eq_eight hQ hk hkj c.symm⟩
theorem false_of_quaternion_quotient {H : Type} [Group H]
  (hT2 : ∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f -> ∀ q₁ q₂ q₃ : Q,
   orderOf q₁ = 4 -> orderOf q₂ = 4 -> orderOf q₃ = 4 →
   Nat.card (Subgroup.centralizer ({q₁} : Set Q)) = 4 →
   Nat.card (Subgroup.centralizer ({q₂} : Set Q)) = 4 →
   Nat.card (Subgroup.centralizer ({q₃} : Set Q)) = 4 →
   ¬ IsConj q₁ q₂ -> ¬ IsConj q₁ q₃ -> ¬ IsConj q₂ q₃ -> False)
  {Q : Type} [Group Q] (f : H →* Q) (hf : Function.Surjective f) (hQ : Nat.card Q = 8)
  {i j : Q} (hi : orderOf i = 4) (hj : orderOf j = 4) (hij : i * j ≠ j * i)
  (hk : orderOf (i * j) = 4) : False := by
 have hfin : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ]; decide)
 obtain ⟨c1, c2, c3, n12, n13, n23⟩ := quaternion_three_classes hQ hi hj hij hk
 exact hT2 Q f hf i j (i * j) hi hj hk c1 c2 c3 n12 n13 n23
theorem sq_eq_of_central_involution_of_card_eq_eight {Q : Type*} [Group Q] [Finite Q]
  (hQ : Nat.card Q = 8) {g c x : Q} (hg : orderOf g = 4) (hgc : g * c ≠ c * g)
  (hxc : ∀ h : Q, x * h = h * x) (hx : orderOf x = 2) : g ^ 2 = x := by
 have hmem : x ∈ Subgroup.zpowers g := by
  rw [<- centralizer_eq_zpowers_of_card_eq_eight hQ hg hgc]
  exact Subgroup.mem_centralizer_singleton_iff.mpr (hxc g)
 have hx2 : x ^ 2 = 1 := hx ▸ pow_orderOf_eq_one x
 have hg4 : g ^ 4 = 1 := hg ▸ pow_orderOf_eq_one g
 have hg2 : g ^ 2 ≠ 1 := fun h => by
  have hd := orderOf_dvd_of_pow_eq_one h; rw [hg] at hd; omega
 rcases eq_pow_of_mem_zpowers_of_orderOf_eq_four hg hmem with h | h | h | h
 ·rw [h, orderOf_one] at hx
  omega
 ·rw [h, hg] at hx
  omega
 ·exact h.symm
 ·exfalso
  apply hg2; rw [h, <- pow_mul] at hx2
  calc g ^ 2 = g ^ 4 * g ^ 2 := by rw [hg4, one_mul]
   _ = g ^ (3 * 2) := by rw [<- pow_add]
   _ = 1 := hx2
theorem exists_sylow_two_card_eight_of_self_centralizing_four {H : Type*} [Group H] [Finite H]
  (hr : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) {x : H} (hx : orderOf x = 4)
  (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 4) :
  ∃ P : Sylow 2 H, x ∈ P ∧ Nat.card P = 8 ∧ ∀ y ∈ P, orderOf y ∣ 8 ∧ orderOf y ≠ 8 := by
 classical
 let : Fintype H := Fintype.ofFinite H
 have h8 : 8 ∣ Nat.card H := by
  have h := orderOf_mul_totient_dvd_card_of_rational hr x
  rw [hx, show Nat.totient 4 = 2 by decide] at h
  exact h
 have hpx : IsPGroup 2 (Subgroup.zpowers x) :=
  IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers, hx]; rfl)
 obtain ⟨P, hPx⟩ := hpx.exists_le_sylow
 have hxP : x ∈ (P : Subgroup H) := hPx (Subgroup.mem_zpowers x); let tP : P := ⟨x, hxP⟩
 have hctP : Nat.card (Subgroup.centralizer ({tP} : Set P)) ≤ 4 := by
  let emb : Subgroup.centralizer ({tP} : Set P) -> Subgroup.centralizer ({x} : Set H) :=
   fun u => ⟨u.1.1, Subgroup.mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp u.2))⟩
  have hinj : Function.Injective emb := fun a b he => by
   have hval : (emb a).1 = (emb b).1 := congrArg Subtype.val he
   exact Subtype.ext (Subtype.ext hval)
  exact (Nat.card_le_card_of_injective emb hinj).trans hc.le
 have hPle : Nat.card (P : Subgroup H) ≤ 8 :=
  card_sylow_two_le_eight_of_small_centralizer_of_rational hr P tP hctP
 have hP8 : Nat.card (P : Subgroup H) = 8 := by
  have hd : 2 ^ 3 ∣ Nat.card (P : Subgroup H) := P.pow_dvd_card_of_pow_dvd_card (n := 3) h8
  have hl := Nat.le_of_dvd Nat.card_pos hd; omega
 refine ⟨P, hxP, hP8, fun y hy => ⟨?_, ?_⟩⟩
 ·have h := orderOf_dvd_natCard (⟨y, hy⟩ : (P : Subgroup H))
  rwa [Subgroup.orderOf_mk, hP8] at h
 ·intro hy8
  have hzy : Subgroup.zpowers y = (P : Subgroup H) :=
   Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hy)
    (by rw [Nat.card_zpowers, hy8, hP8])
  have hxy : x ∈ Subgroup.zpowers y := by
   rw [hzy]; exact hxP
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hxy
  have hmem : y ∈ Subgroup.centralizer ({x} : Set H) := by
   apply Subgroup.mem_centralizer_singleton_iff.mpr; rw [<- hi]
   exact (Commute.refl y).zpow_right i
  have hd := orderOf_dvd_natCard (⟨y, hmem⟩ : Subgroup.centralizer ({x} : Set H))
  rw [Subgroup.orderOf_mk, hy8, hc] at hd; omega
end ModGroupTools

section ModStabilizer
variable {H V : Type*} [Group H] [CommGroup V]

theorem eq_one_of_act_eq_self_of_self_centralizing [Finite H] (act : H →* MulAut V)
  (hRAT : ∀ (h : H) (v : V), act h v = v -> ∀ k : ℕ, k.Coprime (orderOf h) -> ∀ l : ℕ,
   l.Coprime 5 -> ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l)
  {y : H} (hy : orderOf y = 4) (hcy : ∀ h : H, y * h = h * y -> h ∈ Subgroup.zpowers y)
  {w : V} {n : ℕ} (hyw : act y w = w ^ n) (hy2 : act (y ^ 2) w ≠ w) :
  ∀ s : H, act s w = w -> s = 1 := by
 classical
 have hy4 : y ^ 4 = 1 := hy ▸ pow_orderOf_eq_one y
 have hwn : (w ^ n) ^ (n ^ 3) = w := by
  have h := act_pow_eq act hyw 4
  rw [hy4, act_one_apply, show n ^ 4 = n ^ 3 * n from pow_succ n 3, pow_mul'] at h
  exact h.symm
 have hnorm : ∀ s : H, act s w = w -> act (y * s * y⁻¹) w = w := by
  intro s hs
  have h1 : act (y * s * y⁻¹) (w ^ n) = w ^ n := by
   rw [<- hyw, act_conj_apply, hs]
  calc act (y * s * y⁻¹) w = act (y * s * y⁻¹) ((w ^ n) ^ (n ^ 3)) := by rw [hwn]
   _ = (w ^ n) ^ (n ^ 3) := by rw [map_pow, h1]
   _ = w := hwn
 have hfix : ∀ s : H, act s w = w -> y * s = s * y -> s = 1 := by
  intro s hs hsy
  rcases eq_pow_of_mem_zpowers_of_orderOf_eq_four hy (hcy s hsy) with h | h | h | h
  ·exact h
  ·exfalso
   apply hy2; rw [h] at hs; rw [pow_two, act_mul_apply, hs, hs]
  ·exfalso
   rw [h] at hs; exact hy2 hs
  ·exfalso
   apply hy2; rw [h] at hs
   have h6 : y ^ 3 * y ^ 3 = y ^ 2 := by
    rw [<- pow_add, show 3 + 3 = 4 + 2 from rfl, pow_add, hy4, one_mul]
   rw [<- h6, act_mul_apply, hs, hs]
 let S : Subgroup H := (Subgroup.comap act (MulAction.stabilizer (MulAut _) w))
 have hodd : ¬ 2 ∣ Nat.card S := by
  let : Fintype S := Fintype.ofFinite S
  let f : Function.End S := fun s => ⟨y * s.1 * y⁻¹, hnorm s.1 s.2⟩
  have hf : f ^ 2 ^ 2 = 1 := by
   rw [pow_two 2, pow_mul, pow_two, pow_two]; funext s; apply Subtype.ext
   change y * (y * (y * (y * (s : H) * y⁻¹) * y⁻¹) * y⁻¹) * y⁻¹ = s
   have h4' : y * y * y * y = 1 := by
    rw [<- hy4, pow_succ, pow_succ, pow_succ, pow_one]
   calc y * (y * (y * (y * (s : H) * y⁻¹) * y⁻¹) * y⁻¹) * y⁻¹
     = (y * y * y * y) * (s : H) * (y * y * y * y)⁻¹ := by group
    _ = s := by rw [h4', one_mul, inv_one, mul_one]
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 2) hf
  rw [<- Nat.card_eq_fintype_card, <- Nat.card_eq_fintype_card] at hmod
  have hfp : Nat.card (Function.fixedPoints f) = 1 := by
   rw [Nat.card_eq_one_iff_exists]
   refine ⟨⟨1, Subtype.ext (by
    change y * ((1 : S) : H) * y⁻¹ = ((1 : S) : H)
    rw [Subgroup.coe_one, mul_one, mul_inv_cancel])⟩, fun z => ?_⟩
   have hz : y * (z.1 : H) * y⁻¹ = (z.1 : H) := congrArg Subtype.val z.2
   have h1 : (z.1 : H) = 1 := hfix _ z.1.2 (mul_inv_eq_iff_eq_mul.mp hz)
   exact Subtype.ext (Subtype.ext h1)
  rw [hfp] at hmod; unfold Nat.ModEq at hmod; omega
 have hoddS : ∀ s : H, act s w = w -> Odd (orderOf s) := by
  intro s hs
  have hd : orderOf s ∣ Nat.card S := by
   have h := orderOf_dvd_natCard (⟨s, hs⟩ : S); rw [<- Subgroup.orderOf_coe] at h; exact h
  exact (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hodd)).of_dvd_nat hd
 intro s hs; have hpos : 0 < orderOf s := orderOf_pos s
 have hcop : (orderOf s - 1).Coprime (orderOf s) := by
  rw [Nat.coprime_comm]; have heq : orderOf s = (orderOf s - 1) + 1 := by omega
  conv_lhs => rw [heq]
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
 have hpow : s ^ (orderOf s - 1) = s⁻¹ := by
  apply mul_right_cancel (b := s)
  rw [<- pow_succ, show orderOf s - 1 + 1 = orderOf s by omega, pow_orderOf_eq_one,
   inv_mul_cancel]
 obtain ⟨g, hg, hgw⟩ := hRAT s w hs (orderOf s - 1) hcop 1 (by decide)
 rw [pow_one] at hgw; exact eq_one_of_odd_of_conj_eq_inv (hoddS g hgw) (hoddS s hs) (hg.trans hpow)
end ModStabilizer

theorem not_modCfg_of_orderOf_eq_two {H : Type} [Group H] [Finite H] {V : Type} [CommGroup V]
  [Finite V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) (hx : orderOf x = 2) :
  False := by
 classical
 obtain ⟨hinj, hr, -, h5, hV, -, -, hfpf, hc8, hRAT, hT2, -⟩ := ModCfg.out hcfg
 have hx2 : x ^ 2 = 1 := hx ▸ pow_orderOf_eq_one x
 have hxx : x * x = 1 := by rw [<- pow_two]; exact hx2
 have hxinv : ∀ v : V, act x v = v⁻¹ := act_eq_inv_of_sq_eq_one act hx2 hfpf
 have hxc : ∀ h : H, x * h = h * x := by
  intro h; apply hinj; apply MulEquiv.ext; intro v
  rw [act_mul_apply, act_mul_apply, hxinv, hxinv, map_inv]
 have hcard : Nat.card H ≤ 8 := by
  have htop : Subgroup.centralizer ({x} : Set H) = ⊤ :=
   top_unique fun h _ => Subgroup.mem_centralizer_singleton_iff.mpr (hxc h).symm
  rw [htop, Subgroup.card_top] at hc8; exact hc8
 have hno8 : ∀ a : H, orderOf a ≠ 8 := by
  intro a ha; have h := orderOf_mul_totient_dvd_card_of_rational hr a
  rw [ha, show Nat.totient 8 = 4 by decide] at h
  have hle := Nat.le_of_dvd Nat.card_pos h; omega
 have key : ∀ a : H, 4 ∣ orderOf a -> orderOf a = 4 := by
  intro a ha; have hle := Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard a); have h8 := hno8 a
  have hpos := orderOf_pos a; obtain ⟨m, hm⟩ := ha; omega
 have hsq : ∀ v : V, ∃ g : H, act g v = v ^ 2 := by
  intro v
  obtain ⟨g, -, hg⟩ := hRAT 1 v (act_one_apply act v) 1 (Nat.coprime_one_left _) 2 (by decide)
  exact ⟨g, hg⟩
 obtain ⟨v, hv⟩ := exists_ne (1 : V); obtain ⟨g, hgv⟩ := hsq v
 have hog : orderOf g = 4 := key g (four_dvd_orderOf_of_act_eq_sq act (h5 v) hv hgv)
 have hH8 : Nat.card H = 8 := by
  have h := orderOf_mul_totient_dvd_card_of_rational hr g
  rw [hog, show Nat.totient 4 = 2 by decide] at h
  have hle := Nat.le_of_dvd Nat.card_pos h; omega
 obtain ⟨c, hcg⟩ := isConj_iff.mp (isConj_inv_of_rational hr g)
 have hgc : g * c ≠ c * g := by
  intro h; have h1 := hcg; rw [<- h, mul_inv_cancel_right] at h1
  have h2 : g ^ 2 = 1 := by
   rw [pow_two]; nth_rewrite 2 [h1]; exact mul_inv_cancel g
  have hd := orderOf_dvd_of_pow_eq_one h2; rw [hog] at hd; omega
 have hCg := centralizer_eq_zpowers_of_card_eq_eight hH8 hog hgc
 have hginv : act g⁻¹ v = v ^ 3 := by
  have h1 : (act g⁻¹ v) ^ 2 = v := by
   rw [<- map_pow, <- hgv, <- act_mul_apply, inv_mul_cancel, act_one_apply]
  calc act g⁻¹ v = (act g⁻¹ v) ^ 1 := (pow_one _).symm
   _ = (act g⁻¹ v) ^ 6 := pow_eq_pow_of_mod_five (h5 _) rfl
   _ = ((act g⁻¹ v) ^ 2) ^ 3 := by rw [<- pow_mul]
   _ = v ^ 3 := by rw [h1]
 have hcg' : g * c = c * g⁻¹ := by
  have h1 : c * g⁻¹ * c⁻¹ = g := by
   have h2 : c * g⁻¹ * c⁻¹ = (c * g * c⁻¹)⁻¹ := by group
   rw [h2, hcg, inv_inv]
  exact (mul_inv_eq_iff_eq_mul.mp h1).symm
 obtain ⟨w, hw⟩ : ∃ w : V, w = act c v := ⟨_, rfl⟩
 have hgw : act g w = w ^ 3 := by
  rw [hw, <- act_mul_apply, hcg', act_mul_apply, hginv, map_pow]
 have hw1 : w ≠ 1 := by
  intro h; rw [hw] at h; exact hv ((map_eq_one_iff (act c) (MulEquiv.injective _)).mp h)
 have hcancel : ∀ z : V, z ^ 3 = z ^ 2 -> z = 1 := by
  intro z hz; exact mul_left_cancel (a := z ^ 2) (by rw [mul_one, <- pow_succ]; exact hz)
 have hu1 : v * w ≠ 1 := by
  intro h
  have h1 : v ^ 2 * w ^ 3 = 1 := by
   rw [<- hgv, <- hgw, <- map_mul, h, map_one]
  have h2 : v ^ 2 * w ^ 2 = 1 := by
   rw [<- mul_pow, h, one_pow]
  exact hw1 (hcancel w (mul_left_cancel (h1.trans h2.symm)))
 obtain ⟨g', hg'u⟩ := hsq (v * w)
 have hog' : orderOf g' = 4 := key g' (four_dvd_orderOf_of_act_eq_sq act (h5 _) hu1 hg'u)
 have hg'2 : g' ^ 2 ≠ 1 := fun h => by
  have hd := orderOf_dvd_of_pow_eq_one h; rw [hog'] at hd; omega
 have hg4 : g ^ 4 = 1 := hog ▸ pow_orderOf_eq_one g
 have hgg' : g * g' ≠ g' * g := by
  intro hcomm
  have hmem : g' ∈ Subgroup.zpowers g := by
   rw [<- hCg]; exact Subgroup.mem_centralizer_singleton_iff.mpr hcomm.symm
  rcases eq_pow_of_mem_zpowers_of_orderOf_eq_four hog hmem with h | h | h | h
  ·rw [h, orderOf_one] at hog'
   omega
  ·rw [h, map_mul, hgv, hgw, mul_pow] at hg'u
   exact hw1 (hcancel w (mul_left_cancel hg'u))
  ·apply hg'2
   rw [h, <- pow_mul]; exact hg4
  ·rw [h, map_mul, act_pow_eq act hgv 3, act_pow_eq act hgw 3, mul_pow,
    pow_eq_pow_of_mod_five (h5 v) (show 2 ^ 3 % 5 = 3 % 5 from rfl),
    pow_eq_pow_of_mod_five (h5 w) (show 3 ^ 3 % 5 = 2 % 5 from rfl)] at hg'u
   exact hv (hcancel v (mul_right_cancel hg'u))
 have hgx : g ^ 2 = x := sq_eq_of_central_involution_of_card_eq_eight hH8 hog hgg' hxc hx
 have hg'x : g' ^ 2 = x :=
  sq_eq_of_central_involution_of_card_eq_eight hH8 hog' (fun e => hgg' e.symm) hxc hx
 have hginv2 : g⁻¹ = x * g := inv_eq_of_mul_eq_one_right (by
  rw [<- mul_assoc, <- hxc g, mul_assoc, <- pow_two, hgx, hxx])
 have hg'inv2 : g'⁻¹ = x * g' := inv_eq_of_mul_eq_one_right (by
  rw [<- mul_assoc, <- hxc g', mul_assoc, <- pow_two, hg'x, hxx])
 have hprod2 : (g * g') ^ 2 ≠ 1 := by
  intro h; apply hgg'
  have h1 : (g * g')⁻¹ = g * g' := inv_eq_of_mul_eq_one_left (by rw [<- pow_two]; exact h)
  have hc1 : g' * x = x * g' := (hxc g').symm
  calc g * g' = (g * g')⁻¹ := h1.symm
   _ = x * g' * (x * g) := by rw [mul_inv_rev, hginv2, hg'inv2]
   _ = x * (g' * x) * g := by simp only [mul_assoc]
   _ = x * (x * g') * g := by rw [hc1]
   _ = (x * x) * (g' * g) := by simp only [mul_assoc]
   _ = g' * g := by rw [hxx, one_mul]
 have hprod : orderOf (g * g') = 4 :=
  orderOf_eq_four_of_dvd_eight (hH8 ▸ orderOf_dvd_natCard (g * g')) (hno8 _) hprod2
 exact false_of_quaternion_quotient hT2 (MonoidHom.id H) Function.surjective_id hH8 hog hog'
  hgg' hprod
theorem not_modCfg_of_orderOf_eq_four_of_card_centralizer_eq_four {H : Type} [Group H] [Finite H]
  [Group.IsSolvable H] {V : Type} [CommGroup V] [Finite V] {act : H →* MulAut V} {x : H}
  (hcfg : Cfg.1 H V act x) (hx : orderOf x = 4)
  (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 4) : False := by
 classical
 obtain ⟨hinj, hr, hprimes, h5, hV, -, -, -, -, hRAT, hT2, -⟩ := ModCfg.out hcfg
 have hx4 : x ^ 4 = 1 := hx ▸ pow_orderOf_eq_one x
 have hCx : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x :=
  (Subgroup.eq_of_le_of_card_ge
   (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
   (by rw [hc, Nat.card_zpowers, hx])).symm
 obtain ⟨P, hxP, hP8, hPord⟩ := exists_sylow_two_card_eight_of_self_centralizing_four hr hx hc
 have step2 : ∀ v : V, v ≠ 1 -> ∃ y ∈ P, orderOf y = 4 ∧ ∃ (k : H) (n : ℕ),
   act y (act k v) = (act k v) ^ n ∧ act (y ^ 2) (act k v) ≠ act k v := by
  intro v hv
  obtain ⟨g₁, -, hg₁⟩ := hRAT 1 v (act_one_apply act v) 1 (Nat.coprime_one_left _) 2 (by decide)
  obtain ⟨g, a, n, hga, hgn, hg2⟩ := exists_two_power_element_of_act_eq_sq act (h5 v) hg₁
  obtain ⟨k, hk⟩ := exists_conj_mem_sylow P
   (IsPGroup.of_card (n := a) (by rw [Nat.card_zpowers, hga]) :
    IsPGroup 2 (Subgroup.zpowers g))
  have hkv : act k v ≠ 1 := fun h => hv ((map_eq_one_iff (act k) (MulEquiv.injective _)).mp h)
  have hy2 : act ((k * g * k⁻¹) ^ 2) (act k v) = (act k v)⁻¹ := by
   rw [conj_pow, act_conj_apply, hg2, map_inv]
  have hne : act ((k * g * k⁻¹) ^ 2) (act k v) ≠ act k v := by
   rw [hy2]; exact fun h => hkv (eq_one_of_inv_eq_self_of_pow_five (h5 _) h)
  refine ⟨k * g * k⁻¹, hk, ?_, k, n, ?_, hne⟩
  ·refine orderOf_eq_four_of_dvd_eight (hPord _ hk).1 (hPord _ hk).2 (fun h => hne ?_)
   rw [h, act_one_apply]
  ·rw [act_conj_apply, hgn, map_pow]
 by_cases hQ : ∃ q ∈ P, orderOf q = 4 ∧ q ∉ Subgroup.zpowers x
 ·
  obtain ⟨q, hqP, hq4, hqx⟩ := hQ
  obtain ⟨Q, instQ, f, hf, hQ, i, j, hi, hj, hij, hk⟩ :=
   exists_quaternion_quotient hr hprimes hx hc P hP8 hxP hqP hq4 hqx
  exact false_of_quaternion_quotient hT2 f hf hQ hi hj hij hk
 ·
  have hD : ∀ y ∈ P, orderOf y = 4 -> y ∈ Subgroup.zpowers x := fun y hy h4 =>
   by_contra fun h => hQ ⟨y, hy, h4, h⟩
  have hstab : ∀ v : V, v ≠ 1 -> ∀ s : H, act s v = v -> s = 1 := by
   intro v hv s hs; obtain ⟨y, hyP, hy4, k, n, hyw, hy2w⟩ := step2 v hv
   have hyx : y ∈ Subgroup.zpowers x := hD y hyP hy4
   have hzy : Subgroup.zpowers y = Subgroup.zpowers x :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hyx)
     (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy4])
   have hcy : ∀ h : H, y * h = h * y -> h ∈ Subgroup.zpowers y := by
    intro h hh
    have hxy : x ∈ Subgroup.zpowers y := by
     rw [hzy]; exact Subgroup.mem_zpowers x
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hxy; rw [hzy, <- hCx]
    apply Subgroup.mem_centralizer_singleton_iff.mpr; rw [<- hi]
    exact (Commute.zpow_right (show Commute h y from hh.symm) i)
   have h1 := eq_one_of_act_eq_self_of_self_centralizing act hRAT hy4 hcy hyw hy2w
    (k * s * k⁻¹) (by rw [act_conj_apply, hs])
   exact conj_eq_one_iff.mp h1
  obtain ⟨s, hsP, hsx⟩ : ∃ s ∈ P, s ∉ Subgroup.zpowers x := by
   by_contra hall
   have hle : (P : Subgroup H) ≤ Subgroup.zpowers x := fun s hs =>
    by_contra fun h => hall ⟨s, hs, h⟩
   have hcard := Subgroup.card_le_of_le hle; rw [Nat.card_zpowers, hx] at hcard
   have hP8' : Nat.card (P : Subgroup H) = 8 := hP8; omega
  have hs1 : s ≠ 1 := fun h => hsx (h ▸ Subgroup.one_mem _)
  have hs2 : orderOf s = 2 := by
   have hd := (hPord s hsP).1; have h8 := (hPord s hsP).2
   have h4 : orderOf s ≠ 4 := fun h => hsx (hD s hsP h)
   have h1 : orderOf s ≠ 1 := fun h => hs1 (orderOf_eq_one_iff.mp h)
   have hle := Nat.le_of_dvd (by decide : 0 < 8) hd
   have hpos := orderOf_pos s; interval_cases m : orderOf s <;> omega
  have hfree : ∀ t : H, t ≠ 1 -> ∀ v : V, act t v = v -> v = 1 := by
   intro t ht v htv; by_contra hv; exact ht (hstab v hv t htv)
  have hx21 : x ^ 2 ≠ 1 := fun h => by
   have hd := orderOf_dvd_of_pow_eq_one h; rw [hx] at hd; omega
  have hsinv : ∀ v : V, act s v = v⁻¹ :=
   act_eq_inv_of_sq_eq_one act (hs2 ▸ pow_orderOf_eq_one s) (hfree s hs1)
  have hxinv : ∀ v : V, act (x ^ 2) v = v⁻¹ :=
   act_eq_inv_of_sq_eq_one act (by rw [<- pow_mul]; exact hx4) (hfree _ hx21)
  have hsx2 : s = x ^ 2 := by
   apply hinj; apply MulEquiv.ext; intro v; rw [hsinv, hxinv]
  exact hsx (hsx2 ▸ Subgroup.npow_mem_zpowers x 2)
-- ===== IrrS =====

theorem exists_modEq_coprime {d n k : ℕ} (hn : 0 < n) (hk : k.Coprime d) :
  ∃ r : ℕ, r ≡ k [MOD d] ∧ r.Coprime n := by
 classical
 have hcop : d.Coprime (∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ d), p) := by
  refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
  have hpf := (Finset.mem_filter.mp hp).1; have hnd := (Finset.mem_filter.mp hp).2
  exact ((Nat.prime_of_mem_primeFactors hpf).coprime_iff_not_dvd.mpr hnd).symm
 refine ⟨(Nat.chineseRemainder hcop k 1).1, (Nat.chineseRemainder hcop k 1).2.1, ?_⟩
 have h1 := (Nat.chineseRemainder hcop k 1).2.2; rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
 obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
 have hpr : p ∣ (Nat.chineseRemainder hcop k 1).1 := hpd.trans (Nat.gcd_dvd_left _ _)
 have hpn : p ∣ n := hpd.trans (Nat.gcd_dvd_right _ _); by_cases hpd' : p ∣ d
 ·have hpk : p ∣ k :=
   (Nat.ModEq.dvd_iff ((Nat.chineseRemainder hcop k 1).2.1.of_dvd hpd') dvd_rfl).mp hpr
  have hgd : p ∣ k.gcd d := Nat.dvd_gcd hpk hpd'; rw [hk] at hgd; exact hp.not_dvd_one hgd
 ·have hpS : p ∈ n.primeFactors.filter (fun p => ¬ p ∣ d) := Finset.mem_filter.mpr
   ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩, hpd'⟩
  have hpm : p ∣ ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ d), p :=
   Finset.dvd_prod_of_mem id hpS
  exact hp.not_dvd_one ((Nat.ModEq.dvd_iff (h1.of_dvd hpm) dvd_rfl).mp hpr)
theorem exists_invariantAct {H : Type*} [Group H] {V : Type*} [CommGroup V] (act : H →* MulAut V)
  (W : Subgroup V) (hW : ∀ (h : H) (w : V), w ∈ W -> act h w ∈ W) :
  ∃ ρ : H →* MulAut W, ∀ (h : H) (w : W), ((ρ h w : W) : V) = act h (w : V) :=
 ⟨{ toFun := fun h =>
   {toFun := fun w => ⟨act h (w : V), hW h w w.2⟩,
    invFun := fun w => ⟨act h⁻¹ (w : V), hW h⁻¹ w w.2⟩,
    left_inv := fun w => Subtype.ext (by
     change act h⁻¹ (act h (w : V)) = (w : V)
     rw [<- MulAut.mul_apply, <- map_mul, inv_mul_cancel, map_one, MulAut.one_apply]),
    right_inv := fun w => Subtype.ext (by
     change act h (act h⁻¹ (w : V)) = (w : V)
     rw [<- MulAut.mul_apply, <- map_mul, mul_inv_cancel, map_one, MulAut.one_apply]),
    map_mul' := fun a b => Subtype.ext (map_mul (act h) (a : V) (b : V)) },
     map_one' := MulEquiv.ext (fun w => Subtype.ext (by
   change act 1 (w : V) = (w : V)
   rw [map_one, MulAut.one_apply])),
     map_mul' := fun a b => MulEquiv.ext (fun w => Subtype.ext (by
   change act (a * b) (w : V) = act a (act b (w : V))
   rw [map_mul, MulAut.mul_apply])) }, fun _ _ => rfl⟩
/-- **Reduction to an irreducible module.** From a module configuration one obtains a module
configuration on a quotient `H'` of `H`, at the image of `x`, whose module has no proper nontrivial
invariant subgroup: a minimal nontrivial invariant subgroup of `V`, acted on by the quotient of `H`
by the kernel of its action there. -/
theorem exists_modCfg_irreducible_surjective {H : Type} [Group H] [Finite H] [Group.IsSolvable H]
  {V : Type} [CommGroup V] [Finite V] {act : H →* MulAut V} {x : H}
  (hcfg : Cfg.1 H V act x) :
  ∃ (H' : Type) (_ : Group H') (_ : Finite H') (_ : Group.IsSolvable H') (V' : Type)
   (_ : CommGroup V') (_ : Finite V') (act' : H' →* MulAut V') (f : H →* H'),
   Function.Surjective f ∧ Cfg.1 H' V' act' (f x) ∧
   ∀ W : Subgroup V', (∀ (h : H') (w : V'), w ∈ W -> act' h w ∈ W) -> W = ⊥ ∨ W = ⊤ := by
 classical
 let : Fintype H := Fintype.ofFinite H; have hM := hcfg
 obtain ⟨-, hr, hprimes, h5, hnt, -, hx8, hfpf, hc8, hRAT, hT2, hT3⟩ := ModCfg.out hM
 -- a minimal nontrivial invariant subgroup
 have hex : ∃ n : ℕ, ∃ W : Subgroup V, W ≠ ⊥ ∧
   (∀ (h : H) (w : V), w ∈ W -> act h w ∈ W) ∧ Nat.card W = n := by
  obtain ⟨v, hv⟩ := exists_ne (1 : V)
  refine ⟨_, ⊤, fun h => hv ?_, fun _ _ _ => Subgroup.mem_top _, rfl⟩
  have hm : v ∈ (⊤ : Subgroup V) := Subgroup.mem_top v; rw [h] at hm; exact Subgroup.mem_bot.mp hm
 obtain ⟨W, hWne, hWinv, hWcard⟩ := Nat.find_spec hex
 have hWmin : ∀ W' : Subgroup V, W' ≠ ⊥ -> (∀ (h : H) (w : V), w ∈ W' -> act h w ∈ W') →
   W' ≤ W -> W' = W := by
  intro W' hne hinv hle; apply Subgroup.eq_of_le_of_card_ge hle; rw [hWcard]
  exact Nat.find_min' hex ⟨W', hne, hinv, rfl⟩
 obtain ⟨w₀, hw₀⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp hWne
 obtain ⟨ρ, hρ⟩ := exists_invariantAct act W hWinv
 have hπ : Function.Surjective (QuotientGroup.mk' ρ.ker) := QuotientGroup.mk'_surjective _
 have hact' : ∀ (h : H) (w : W),
   ((QuotientGroup.kerLift ρ (QuotientGroup.mk' ρ.ker h) w : W) : V) = act h (w : V) :=
  fun h w => hρ h w
 refine ⟨H ⧸ ρ.ker, inferInstance, inferInstance, inferInstance, W, inferInstance, inferInstance,
  QuotientGroup.kerLift ρ, QuotientGroup.mk' ρ.ker, hπ, ?_, ?_⟩
 ·refine ModCfg.intro ⟨QuotientGroup.kerLift_injective _, isRational_quotient hr _, ?_,
   fun w => Subtype.ext (h5 w), W.nontrivial_iff_ne_bot.mpr hWne, ?_, ?_, ?_,
   (card_centralizer_quotient_le _ x).trans hc8, ?_, ?_, ?_⟩
  ·intro p hp hd
   exact hprimes p hp (hd.trans (Subgroup.card_quotient_dvd_card _))
  ·intro e
   have h1 : act x (w₀ : V) = (w₀ : V) := by
    rw [<- hact' x w₀, e, map_one]; rfl
   exact hw₀ (Subtype.ext (hfpf _ h1))
  ·rw [<- map_pow, hx8, map_one]
  ·intro w hw
   exact Subtype.ext (hfpf _ ((hact' x w).symm.trans (congrArg Subtype.val hw)))
  ·intro q w hfix k hk l hl
   obtain ⟨h, rfl⟩ := hπ q; obtain ⟨r, hrk, hrn⟩ := exists_modEq_coprime (orderOf_pos h) hk
   have hfix' : act h (w : V) = (w : V) :=
    (hact' h w).symm.trans (congrArg Subtype.val hfix)
   obtain ⟨g, hg, hgw⟩ := hRAT h (w : V) hfix' r hrn l hl
   refine ⟨QuotientGroup.mk' _ g, ?_, Subtype.ext ?_⟩
   ·rw [<- map_inv, <- map_mul, <- map_mul, hg, map_pow]
    exact pow_eq_pow_iff_modEq.mpr hrk
   ·exact (hact' g w).trans hgw
  ·intro Q _ f hf
   exact hT2 Q (f.comp (QuotientGroup.mk' _)) (hf.comp hπ)
  ·intro Q _ f hf
   exact hT3 Q (f.comp (QuotientGroup.mk' _)) (hf.comp hπ)
 ·intro W' hW'
  by_cases hb : W' = ⊥
  ·exact Or.inl hb
  ·right
   have hmapne : W'.map W.subtype ≠ ⊥ := fun h =>
    hb ((Subgroup.map_eq_bot_iff_of_injective W' W.subtype_injective).mp h)
   have hmapinv : ∀ (h : H) (w : V), w ∈ W'.map W.subtype -> act h w ∈ W'.map W.subtype := by
    intro h w hw; obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hw
    exact Subgroup.mem_map.mpr ⟨_, hW' (QuotientGroup.mk' _ h) u hu, hact' h u⟩
   have hle : W'.map W.subtype ≤ W := by
    intro w hw; obtain ⟨u, -, rfl⟩ := Subgroup.mem_map.mp hw; exact u.2
   have he := hWmin _ hmapne hmapinv hle; rw [eq_top_iff]; intro u _
   have hu : (u : V) ∈ W'.map W.subtype := by
    rw [he]; exact u.2
   obtain ⟨u', hu', hu'e⟩ := Subgroup.mem_map.mp hu; have hu'u : u' = u := Subtype.ext hu'e
   exact hu'u ▸ hu'
-- ===== PG =====

universe u
section TG0
private theorem two_dvd_of_eight_dvd_five_pow_sub_one {m : ℕ} (h : 8 ∣ 5 ^ m - 1) : 2 ∣ m := by
 by_contra hm
 obtain ⟨r, hr⟩ : Odd m := Nat.not_even_iff_odd.mp (fun he => hm (even_iff_two_dvd.mp he))
 have h8 : 5 ^ m % 8 = 5 := by
  rw [hr, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
 have hpos : 1 ≤ 5 ^ m := Nat.one_le_pow _ _ (by norm_num)
 omega
/-- TG0 (i): `5 ^ k - 1` is not a power of `2` for `k ≥ 2`. -/
theorem five_pow_sub_one_ne_two_pow {k j : ℕ} (hk : 2 ≤ k) : 5 ^ k - 1 ≠ 2 ^ j := by
 intro h; have hpos : 1 ≤ 5 ^ k := Nat.one_le_pow _ _ (by norm_num)
 rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
 ·have h3 : 5 ^ k % 3 = 1 := by
   rw [hr, <- two_mul, pow_mul, Nat.pow_mod]; norm_num
  have hd : 3 ∣ 2 ^ j := by
   rw [<- h]; omega
  have h2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd; omega
 ·have h8 : 5 ^ k % 8 = 5 := by
   rw [hr, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  have hge : 5 ^ 3 ≤ 5 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at hge; rcases Nat.lt_or_ge j 3 with hj | hj
  ·have hle : 2 ^ j ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
   norm_num at hle; omega
  ·have hd : 2 ^ 3 ∣ 2 ^ j := Nat.pow_dvd_pow 2 hj
   norm_num at hd; omega
/-- TG0 (ii): if `2 ^ e ∣ 5 ^ m - 1` with `e ≥ 3` and `m ≥ 1`, then `2 ^ (e - 2) ∣ m`. -/
theorem two_pow_dvd_of_two_pow_dvd_five_pow_sub_one {e m : ℕ} (he : 3 ≤ e) (hm : 1 ≤ m)
  (h : 2 ^ e ∣ 5 ^ m - 1) : 2 ^ (e - 2) ∣ m := by
 induction e, he using Nat.le_induction generalizing m with
 | base =>
  norm_num at h ⊢
  exact two_dvd_of_eight_dvd_five_pow_sub_one h
 | succ e he ih =>
  have h8 : 8 ∣ 5 ^ m - 1 :=
   Dvd.dvd.trans (show 8 ∣ 2 ^ (e + 1) from (show (8 : ℕ) = 2 ^ 3 by norm_num) ▸
    Nat.pow_dvd_pow 2 (by omega)) h
  obtain ⟨k, hk⟩ := two_dvd_of_eight_dvd_five_pow_sub_one h8; have hk1 : 1 ≤ k := by omega
  have ha1 : 1 ≤ 5 ^ k := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨b, hb⟩ : ∃ b, 5 ^ k = b + 1 := ⟨5 ^ k - 1, by omega⟩
  have hsq : (b + 1) ^ 2 = b * (b + 2) + 1 := by ring
  have hfac : 5 ^ m - 1 = b * (b + 2) := by
   rw [hk, pow_mul', hb, hsq]; omega
  have h4 : 5 ^ k % 4 = 1 := by
   rw [Nat.pow_mod]; norm_num
  obtain ⟨c, hc⟩ : ∃ c, b + 2 = 2 * c := ⟨(b + 2) / 2, by omega⟩
  have hcodd : ¬ 2 ∣ c := by omega
  rw [hfac, hc, pow_succ] at h
  have h' : 2 ^ e ∣ b * c := by
   have h2 : 2 ^ e * 2 ∣ b * c * 2 := by
    rw [show b * c * 2 = b * (2 * c) by ring]
    exact h
   exact Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2
  have hcop : Nat.Coprime (2 ^ e) c :=
   Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hcodd)
  have hb' : 2 ^ e ∣ 5 ^ k - 1 := by
   rw [hb, Nat.add_sub_cancel]; exact hcop.dvd_of_dvd_mul_right h'
  have hk2 := ih hk1 hb'; rw [hk, show e + 1 - 2 = (e - 2) + 1 by omega, pow_succ, mul_comm]
  exact Nat.mul_dvd_mul_left 2 hk2
/-- TG0 (iii). -/
theorem eleven_mul_two_pow_le {e : ℕ} (he : 4 ≤ e) : 11 * 2 ^ (2 * e - 1) ≤ 16 * 5 ^ 2 ^ (e - 2) := by
 have hN : e ≤ 2 ^ (e - 2) := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
   have h2 : 2 ^ (n + 1 - 2) = 2 * 2 ^ (n - 2) := by
    rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ, mul_comm]
   omega
 have h1 : 2 ^ (2 * e) ≤ 5 ^ 2 ^ (e - 2) := by
  calc 2 ^ (2 * e) ≤ 2 ^ (2 * 2 ^ (e - 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
   _ = 4 ^ 2 ^ (e - 2) := by rw [pow_mul]; norm_num
   _ ≤ 5 ^ 2 ^ (e - 2) := Nat.pow_le_pow_left (by norm_num) _
 have h2 : 2 ^ (2 * e - 1) ≤ 2 ^ (2 * e) := Nat.pow_le_pow_right (by norm_num) (by omega)
 omega
end TG0

section PGroups
variable {H : Type*} [Group H] [Finite H]

/-- A nontrivial normal subgroup of a finite `p`-group contains a nontrivial central element. -/
theorem exists_mem_center_ne_one_of_normal {p : ℕ} [Fact p.Prime] (hH : IsPGroup p H)
  {N : Subgroup H} [N.Normal] (hN : N ≠ ⊥) : ∃ c ∈ N, c ∈ Subgroup.center H ∧ c ≠ 1 := by
 have hG : IsPGroup p (ConjAct H) := hH.of_equiv ConjAct.toConjAct
 have hNnt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN
 have hdvd : p ∣ Nat.card N := by
  obtain ⟨n, hn0, hn⟩ := (IsPGroup.nontrivial_iff_card (hH.to_subgroup N)).mp hNnt; rw [hn]
  exact dvd_pow_self p hn0.ne'
 have h1 : (1 : N) ∈ MulAction.fixedPoints (ConjAct H) N := fun g => smul_one g
 obtain ⟨b, hb, hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hdvd h1
 refine ⟨b.1, b.2, ?_, fun e => hne (Subtype.ext e.symm)⟩
 rw [Subgroup.mem_center_iff]; intro g; have h2 := congrArg Subtype.val (hb (ConjAct.toConjAct g))
 rw [ConjAct.Subgroup.val_conj_smul, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct] at h2
 exact mul_inv_eq_iff_eq_mul.mp h2
/-- A nontrivial normal subgroup of a finite `p`-group contains a central element of order `p`. -/
theorem exists_mem_center_orderOf_eq_of_normal {p : ℕ} [Fact p.Prime] (hH : IsPGroup p H)
  {N : Subgroup H} [N.Normal] (hN : N ≠ ⊥) :
  ∃ c ∈ N, c ∈ Subgroup.center H ∧ orderOf c = p := by
 obtain ⟨c, hcN, hcZ, hc1⟩ := exists_mem_center_ne_one_of_normal hH hN
 have hp : p.Prime := Fact.out; obtain ⟨k, hk⟩ := hH c
 obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hk)
 have hj0 : j ≠ 0 := by
  rintro rfl; exact hc1 (orderOf_eq_one_iff.mp (by rw [hj, pow_zero]))
 have hpd : p ∣ orderOf c := by
  rw [hj]; exact dvd_pow_self p hj0
 have ho0 : orderOf c ≠ 0 := by
  rw [hj]; exact pow_ne_zero j hp.ne_zero
 exact ⟨c ^ (orderOf c / p), N.pow_mem hcN _, (Subgroup.center H).pow_mem hcZ _,
  orderOf_pow_orderOf_div ho0 hpd⟩
/-- In a finite `p`-group, if `M < N` are normal subgroups then some element of `N` outside `M` is central
modulo `M`.  With `M = center H`, `N = ⊤` this gives an element of the second centre outside the centre. -/
theorem exists_mem_not_mem_commutator_mem_of_normal_lt {p : ℕ} [Fact p.Prime] (hH : IsPGroup p H)
  {M N : Subgroup H} [M.Normal] [N.Normal] (hMN : M < N) :
  ∃ e ∈ N, e ∉ M ∧ ∀ h : H, h * e * h⁻¹ * e⁻¹ ∈ M := by
 have hsurj : Function.Surjective (QuotientGroup.mk' M) := QuotientGroup.mk'_surjective M
 have hQ : IsPGroup p (H ⧸ M) := hH.to_quotient M
 have hNn : (N.map (QuotientGroup.mk' M)).Normal := Subgroup.Normal.map inferInstance _ hsurj
 have hNb : N.map (QuotientGroup.mk' M) ≠ ⊥ := by
  intro hb; apply not_le_of_gt hMN; intro n hn
  have h1 : QuotientGroup.mk' M n ∈ N.map (QuotientGroup.mk' M) := Subgroup.mem_map_of_mem _ hn
  rw [hb, Subgroup.mem_bot] at h1; exact (QuotientGroup.eq_one_iff n).mp h1
 obtain ⟨c, hcN, hcZ, hc1⟩ := exists_mem_center_ne_one_of_normal hQ hNb
 obtain ⟨e, heN, rfl⟩ := Subgroup.mem_map.mp hcN
 refine ⟨e, heN, fun heM => hc1 ((QuotientGroup.eq_one_iff e).mpr heM), fun h => ?_⟩
 apply (QuotientGroup.eq_one_iff _).mp
 have h2 := Subgroup.mem_center_iff.mp hcZ (QuotientGroup.mk' M h)
 change QuotientGroup.mk' M (h * e * h⁻¹ * e⁻¹) = 1
 rw [map_mul, map_mul, map_mul, map_inv, map_inv, h2, mul_inv_cancel_right, mul_inv_cancel]
private theorem card_le_two_aux : ∀ (n : ℕ) (S : Type u) [Group S] [Finite S], Nat.card S = n →
  IsPGroup 2 S -> (commutator S).index ≤ 2 -> Nat.card S ≤ 2 := by
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro S _ _ hn hS h; by_cases hbot : commutator S = ⊥
  ·rw [hbot, Subgroup.index_bot] at h
   exact h
  exfalso; obtain ⟨c, hcD, hcZ, hc2⟩ := exists_mem_center_orderOf_eq_of_normal hS hbot
  have hKle : Subgroup.zpowers c ≤ Subgroup.center S := Subgroup.zpowers_le.mpr hcZ
  have hKn : (Subgroup.zpowers c).Normal := ⟨fun x hx g => by
   rw [Subgroup.mem_center_iff.mp (hKle hx) g, mul_inv_cancel_right]
   exact hx⟩
  have hKcard : Nat.card (Subgroup.zpowers c) = 2 := by rw [Nat.card_zpowers, hc2]
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers c)
  rw [hKcard, hn] at hcard; have hQ : IsPGroup 2 (S ⧸ Subgroup.zpowers c) := hS.to_quotient _
  have hsurj : Function.Surjective (QuotientGroup.mk' (Subgroup.zpowers c)) :=
   QuotientGroup.mk'_surjective _
  have hmap : commutator (S ⧸ Subgroup.zpowers c) =
    (commutator S).map (QuotientGroup.mk' (Subgroup.zpowers c)) := by
   rw [commutator_def, commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective _ hsurj]
  have hidx : (commutator (S ⧸ Subgroup.zpowers c)).index ≤ 2 := by
   rw [hmap, Subgroup.index_map_eq _ hsurj (by
    rw [QuotientGroup.ker_mk']
    exact Subgroup.zpowers_le.mpr hcD)]
   exact h
  have hQle : Nat.card (S ⧸ Subgroup.zpowers c) ≤ 2 :=
   ih (Nat.card (S ⧸ Subgroup.zpowers c)) (by
    have hpos : 0 < Nat.card (S ⧸ Subgroup.zpowers c) := Nat.card_pos
    omega) (S ⧸ Subgroup.zpowers c) rfl hQ hidx
  have hcyc : IsCyclic (S ⧸ Subgroup.zpowers c) := by
   have hpos : 0 < Nat.card (S ⧸ Subgroup.zpowers c) := Nat.card_pos
   rcases (by omega : Nat.card (S ⧸ Subgroup.zpowers c) = 1 ∨
     Nat.card (S ⧸ Subgroup.zpowers c) = 2) with h1 | h2
   ·have hsub : Subsingleton (S ⧸ Subgroup.zpowers c) :=
     (Nat.card_eq_one_iff_unique.mp h1).1
    exact isCyclic_of_subsingleton
   ·exact isCyclic_of_prime_card h2
  have hcomm : ∀ a b : S, a * b = b * a := fun a b =>
   (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
    (QuotientGroup.mk' (Subgroup.zpowers c)) (by
     rw [QuotientGroup.ker_mk']
     exact hKle)).is_comm.comm a b
  apply hbot; rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]; intro a _
  rw [Subgroup.mem_centralizer_iff]; intro b _; exact hcomm b a
/-- TG2a: a finite 2-group whose commutator subgroup has index at most `2` has order at most `2`. -/
theorem card_le_two_of_index_commutator_le_two {S : Type*} [Group S] [Finite S] (hS : IsPGroup 2 S)
  (h : (commutator S).index ≤ 2) : Nat.card S ≤ 2 :=
 card_le_two_aux (Nat.card S) S rfl hS h
/-- An abelian normal subgroup lies in a maximal abelian normal subgroup. -/
theorem exists_maximal_abelian_normal_ge {F : Subgroup H} (hFn : F.Normal)
  (hFc : ∀ a ∈ F, ∀ b ∈ F, a * b = b * a) :
  ∃ B : Subgroup H, B.Normal ∧ F ≤ B ∧ (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) ∧
   ∀ B' : Subgroup H, B'.Normal -> (∀ a ∈ B', ∀ b ∈ B', a * b = b * a) -> B ≤ B' -> B' = B := by
 have key : ∀ (d : ℕ) (F : Subgroup H), F.Normal -> (∀ a ∈ F, ∀ b ∈ F, a * b = b * a) →
   Nat.card H - Nat.card F ≤ d →
   ∃ B : Subgroup H, B.Normal ∧ F ≤ B ∧ (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) ∧
    ∀ B' : Subgroup H, B'.Normal -> (∀ a ∈ B', ∀ b ∈ B', a * b = b * a) -> B ≤ B' -> B' = B := by
  intro d
  induction d with
  | zero =>
   intro F hFn hFc hd; have htop : F = ⊤ := Subgroup.eq_top_of_le_card _ (by omega)
   refine ⟨F, hFn, le_refl F, hFc, fun B' _ _ hle => ?_⟩
   rw [htop] at hle ⊢
   exact top_le_iff.mp hle
  | succ d ih =>
   intro F hFn hFc hd
   by_cases hmax : ∀ B' : Subgroup H, B'.Normal -> (∀ a ∈ B', ∀ b ∈ B', a * b = b * a) →
     F ≤ B' -> B' = F
   ·exact ⟨F, hFn, le_refl F, hFc, hmax⟩
   ·push Not at hmax
    obtain ⟨B', hB'n, hB'c, hle, hne⟩ := hmax
    have hlt : Nat.card F < Nat.card B' := by
     by_contra hge; exact hne (Subgroup.eq_of_le_of_card_ge hle (by omega)).symm
    have hB'le : Nat.card B' ≤ Nat.card H :=
     Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card B')
    obtain ⟨B, hBn, hB'B, hBc, hBmax⟩ := ih B' hB'n hB'c (by omega)
    exact ⟨B, hBn, hle.trans hB'B, hBc, hBmax⟩
 exact key _ F hFn hFc (le_refl _)
/-- In a finite `p`-group a maximal abelian normal subgroup is its own centraliser. -/
theorem centralizer_eq_of_maximal_abelian_normal {p : ℕ} [Fact p.Prime] (hH : IsPGroup p H)
  {B : Subgroup H} (hBn : B.Normal) (hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
  (hmax : ∀ B' : Subgroup H, B'.Normal -> (∀ a ∈ B', ∀ b ∈ B', a * b = b * a) -> B ≤ B' -> B' = B) :
  Subgroup.centralizer (B : Set H) = B := by
 have hBC : B ≤ Subgroup.centralizer (B : Set H) := fun a ha =>
  Subgroup.mem_centralizer_iff.mpr (fun b hb => hBc b hb a ha)
 by_contra hne
 have hlt : B < Subgroup.centralizer (B : Set H) := lt_of_le_of_ne hBC (fun e => hne e.symm)
 have hCn : (Subgroup.centralizer (B : Set H)).Normal := normal_centralizer_of_normal B
 obtain ⟨t, htC, htB, ht⟩ := exists_mem_not_mem_commutator_mem_of_normal_lt hH hlt
 have htcomm : ∀ b ∈ B, Commute b t := fun b hb => Subgroup.mem_centralizer_iff.mp htC b hb
 -- the preimage of the cyclic group generated by the image of `t` in `H ⧸ B`
 have hcen : QuotientGroup.mk' B t ∈ Subgroup.center (H ⧸ B) := by
  rw [Subgroup.mem_center_iff]; intro q; obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective B q
  have h1 : QuotientGroup.mk' B (h * t * h⁻¹ * t⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (ht h)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1; have h2 := mul_inv_eq_one.mp h1
  exact mul_inv_eq_iff_eq_mul.mp h2
 have hZle : Subgroup.zpowers (QuotientGroup.mk' B t) ≤ Subgroup.center (H ⧸ B) :=
  Subgroup.zpowers_le.mpr hcen
 have hZn : (Subgroup.zpowers (QuotientGroup.mk' B t)).Normal := ⟨fun x hx g => by
  rw [Subgroup.mem_center_iff.mp (hZle hx) g, mul_inv_cancel_right]
  exact hx⟩
 have hB'n : ((Subgroup.zpowers (QuotientGroup.mk' B t)).comap (QuotientGroup.mk' B)).Normal :=
  hZn.comap _
 have hrepr : ∀ y ∈ (Subgroup.zpowers (QuotientGroup.mk' B t)).comap (QuotientGroup.mk' B),
   ∃ b ∈ B, ∃ i : ℤ, y = b * t ^ i := by
  intro y hy; obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (Subgroup.mem_comap.mp hy)
  refine ⟨y * (t ^ i)⁻¹, ?_, i, by rw [inv_mul_cancel_right]⟩
  apply (QuotientGroup.eq_one_iff _).mp; change QuotientGroup.mk' B (y * (t ^ i)⁻¹) = 1
  rw [map_mul, map_inv, map_zpow, hi, mul_inv_cancel]
 have hB'c : ∀ a ∈ (Subgroup.zpowers (QuotientGroup.mk' B t)).comap (QuotientGroup.mk' B),
   ∀ b ∈ (Subgroup.zpowers (QuotientGroup.mk' B t)).comap (QuotientGroup.mk' B),
   a * b = b * a := by
  intro y hy y' hy'; obtain ⟨b, hb, i, rfl⟩ := hrepr y hy
  obtain ⟨b', hb', j, rfl⟩ := hrepr y' hy'; have h1 : Commute b b' := hBc b hb b' hb'
  have h2 : Commute b (t ^ j) := (htcomm b hb).zpow_right j
  have h3 : Commute (t ^ i) b' := ((htcomm b' hb').zpow_right i).symm
  have h4 : Commute (t ^ i) (t ^ j) := (Commute.refl t).zpow_zpow i j
  exact ((h1.mul_right h2).mul_left (h3.mul_right h4)).eq
 have hle : B ≤ (Subgroup.zpowers (QuotientGroup.mk' B t)).comap (QuotientGroup.mk' B) := by
  intro b hb; have h1 : QuotientGroup.mk' B b = 1 := (QuotientGroup.eq_one_iff b).mpr hb
  rw [Subgroup.mem_comap, h1]; exact Subgroup.one_mem _
 have heq := hmax _ hB'n hB'c hle
 have htmem : t ∈ (Subgroup.zpowers (QuotientGroup.mk' B t)).comap (QuotientGroup.mk' B) :=
  Subgroup.mem_comap.mpr (Subgroup.mem_zpowers _)
 rw [heq] at htmem; exact htB htmem
/-- In a finite `p`-group every abelian normal subgroup lies in a self-centralising abelian normal subgroup. -/
theorem exists_abelian_normal_self_centralizing_ge {p : ℕ} [Fact p.Prime] (hH : IsPGroup p H)
  {F : Subgroup H} (hFn : F.Normal) (hFc : ∀ a ∈ F, ∀ b ∈ F, a * b = b * a) :
  ∃ B : Subgroup H, B.Normal ∧ F ≤ B ∧ (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) ∧
   Subgroup.centralizer (B : Set H) = B := by
 obtain ⟨B, hBn, hFB, hBc, hmax⟩ := exists_maximal_abelian_normal_ge hFn hFc
 exact ⟨B, hBn, hFB, hBc, centralizer_eq_of_maximal_abelian_normal hH hBn hBc hmax⟩
/-- A finite abelian 2-group with at most one involution is cyclic. -/
theorem exists_zpowers_eq_of_unique_involution {B : Subgroup H} (hB : IsPGroup 2 B)
  (hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) {z : H}
  (hz : ∀ t ∈ B, t ^ 2 = 1 -> t = 1 ∨ t = z) : ∃ c : H, B = Subgroup.zpowers c := by
 classical
 -- orders of elements of `B` are powers of two
 have hpow : ∀ a ∈ B, ∃ k : ℕ, orderOf a = 2 ^ k := by
  intro a ha; obtain ⟨k, hk⟩ := hB ⟨a, ha⟩
  have hk' : a ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk')
  exact ⟨j, hj⟩
 -- an element of maximal order
 obtain ⟨c, hcB, hcmax⟩ := Set.exists_max_image (B : Set H) orderOf (Set.toFinite _) ⟨1, B.one_mem⟩
 refine ⟨c, le_antisymm ?_ (Subgroup.zpowers_le.mpr hcB)⟩
 have key : ∀ (n : ℕ) (a : H), a ∈ B -> orderOf a = n -> a ∈ Subgroup.zpowers c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
   intro a ha hn; by_cases ha1 : a = 1
   ·rw [ha1]
    exact Subgroup.one_mem _
   obtain ⟨k, hk⟩ := hpow a ha; obtain ⟨e, he⟩ := hpow c hcB
   have hk0 : k ≠ 0 := by
    rintro rfl; exact ha1 (orderOf_eq_one_iff.mp (by rw [hk, pow_zero]))
   have h2a : 2 ∣ orderOf a := by
    rw [hk]; exact dvd_pow_self 2 hk0
   have hle : orderOf a ≤ orderOf c := hcmax a ha; have hapos : 0 < orderOf a := orderOf_pos a
   have he0 : e ≠ 0 := by
    rintro rfl; rw [pow_zero] at he; have h3 := Nat.le_of_dvd hapos h2a; omega
   have h2c : 2 ∣ orderOf c := by
    rw [he]; exact dvd_pow_self 2 he0
   -- the square of `a` has smaller order
   have hsq : orderOf (a ^ 2) = orderOf a / 2 := orderOf_pow_of_dvd (by norm_num) h2a
   have hsqmem : a ^ 2 ∈ Subgroup.zpowers c :=
    ih (orderOf a / 2) (by omega) (a ^ 2) (B.pow_mem ha 2) hsq
   rw [mem_zpowers_iff_mem_range_orderOf] at hsqmem
   obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hsqmem; have hj' : c ^ j = a ^ 2 := hj
   -- `j` is even
   have hjeven : 2 ∣ j := by
    by_contra hodd
    have hcop : Nat.Coprime (orderOf c) j := by
     rw [he]
     exact Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd)
    have h3 : orderOf (c ^ j) = orderOf c := hcop.orderOf_pow; rw [hj', hsq] at h3; omega
   obtain ⟨r, hr⟩ := hjeven
   -- the involution of `⟨c⟩`
   have hwB : c ^ (orderOf c / 2) ∈ B := B.pow_mem hcB _
   have hw2 : (c ^ (orderOf c / 2)) ^ 2 = 1 := by
    rw [<- pow_mul, Nat.div_mul_cancel h2c, pow_orderOf_eq_one]
   have hw1 : c ^ (orderOf c / 2) ≠ 1 := by
    intro e1; have h3 := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one e1)
    have hcpos : 0 < orderOf c := orderOf_pos c; omega
   -- `t = a * (c ^ r)⁻¹` squares to one
   have hcrB : c ^ r ∈ B := B.pow_mem hcB r
   have htB : a * (c ^ r)⁻¹ ∈ B := B.mul_mem ha (B.inv_mem hcrB)
   have hcomm : Commute a (c ^ r)⁻¹ := hBc a ha _ (B.inv_mem hcrB)
   have ht2 : (a * (c ^ r)⁻¹) ^ 2 = 1 := by
    rw [hcomm.mul_pow, inv_pow, <- pow_mul, mul_comm r 2, <- hr, hj', mul_inv_cancel]
   have hamem : a = a * (c ^ r)⁻¹ * c ^ r := by rw [inv_mul_cancel_right]
   rw [hamem]; refine Subgroup.mul_mem _ ?_ (Subgroup.pow_mem _ (Subgroup.mem_zpowers c) r)
   by_cases ht1 : a * (c ^ r)⁻¹ = 1
   ·rw [ht1]
    exact Subgroup.one_mem _
   ·have e1 : a * (c ^ r)⁻¹ = z := (hz _ htB ht2).resolve_left ht1
    have e2 : c ^ (orderOf c / 2) = z := (hz _ hwB hw2).resolve_left hw1; rw [e1, <- e2]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers c) _
 intro a ha; exact key (orderOf a) a ha rfl
/-- For a cyclic normal subgroup `⟨c⟩` of order `2 ^ e`, the index of its centraliser divides `2 ^ (e - 1)`. -/
theorem index_centralizer_dvd_of_cyclic_normal {c : H} (hn : (Subgroup.zpowers c).Normal) {e : ℕ}
  (he : 1 ≤ e) (hc : orderOf c = 2 ^ e) :
  (Subgroup.centralizer (Subgroup.zpowers c : Set H)).index ∣ 2 ^ (e - 1) := by
 have hnorm : Subgroup.normalizer (Subgroup.zpowers c : Set H) = ⊤ :=
  Subgroup.normalizer_eq_top_iff.mpr hn
 have hidx : (Subgroup.zpowers c).normalizerMonoidHom.ker.index =
   (Subgroup.centralizer (Subgroup.zpowers c : Set H)).index := by
  rw [Subgroup.normalizerMonoidHom_ker]
  change (Subgroup.centralizer (Subgroup.zpowers c : Set H)).relIndex
   (Subgroup.normalizer (Subgroup.zpowers c : Set H)) = _
  rw [hnorm, Subgroup.relIndex_top_right]
 rw [<- hidx, Subgroup.index_ker]
 have hcard : Nat.card (MulAut (Subgroup.zpowers c)) = 2 ^ (e - 1) := by
  rw [IsCyclic.card_mulAut, Nat.card_zpowers, hc, Nat.totient_prime_pow Nat.prime_two (by omega)]
  norm_num
 rw [<- hcard]; exact Subgroup.card_subgroup_dvd_card _
/-- For a cyclic normal subgroup `⟨c⟩` of order `2 ^ e`: `|H : C_H(⟨c⟩)| ≤ 2 ^ (e - 1)`. -/
theorem index_centralizer_le_of_cyclic_normal {c : H} (hn : (Subgroup.zpowers c).Normal) {e : ℕ}
  (he : 1 ≤ e) (hc : orderOf c = 2 ^ e) :
  (Subgroup.centralizer (Subgroup.zpowers c : Set H)).index ≤ 2 ^ (e - 1) :=
 Nat.le_of_dvd (by positivity) (index_centralizer_dvd_of_cyclic_normal hn he hc)
/-- A group with a self-centralising cyclic normal subgroup of order `2 ^ e` has order at most
`2 ^ (2 e - 1)`. -/
theorem card_le_of_cyclic_normal_self_centralizing {c : H} (hn : (Subgroup.zpowers c).Normal)
  (hcent : Subgroup.centralizer (Subgroup.zpowers c : Set H) = Subgroup.zpowers c) {e : ℕ}
  (he : 1 ≤ e) (hc : orderOf c = 2 ^ e) : Nat.card H ≤ 2 ^ (2 * e - 1) := by
 have hidx := index_centralizer_le_of_cyclic_normal hn he hc
 have hcard := (Subgroup.centralizer (Subgroup.zpowers c : Set H)).card_mul_index
 rw [hcent, Nat.card_zpowers, hc] at hcard; rw [hcent] at hidx
 have hpow : 2 ^ (2 * e - 1) = 2 ^ e * 2 ^ (e - 1) := by
  rw [<- pow_add]; congr 1; omega
 rw [<- hcard, hpow]; exact Nat.mul_le_mul_left _ hidx
end PGroups

-- ===== ModTools =====

section ModTools
theorem act_inv_apply_eq {H : Type*} [Group H] {V : Type*} [CommGroup V] {act : H →* MulAut V}
  {g : H} {v w : V} (h : act g v = w) : act g⁻¹ w = v := by
 rw [<- h, <- act_mul_apply, inv_mul_cancel, act_one_apply]
theorem mem_stab {H : Type*} [Group H] {V : Type*} [CommGroup V] {act : H →* MulAut V} {v : V}
  {s : H} : s ∈ (Subgroup.comap act (MulAction.stabilizer (MulAut _) v)) ↔ act s v = v := Iff.rfl
theorem ModCfg.injective {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V}
  {x : H} (hcfg : Cfg.1 H V act x) : Function.Injective act := by
 obtain ⟨hinj, -, -, -, -, -, -, -, -, -, -, -⟩ := ModCfg.out hcfg; exact hinj
theorem ModCfg.isRational {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V}
  {x : H} (hcfg : Cfg.1 H V act x) : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)) := by
 obtain ⟨-, hr, -, -, -, -, -, -, -, -, -, -⟩ := ModCfg.out hcfg; exact hr
theorem ModCfg.pow_five {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V}
  {x : H} (hcfg : Cfg.1 H V act x) (v : V) : v ^ 5 = 1 := by
 obtain ⟨-, -, -, h5, -, -, -, -, -, -, -, -⟩ := ModCfg.out hcfg; exact h5 v
theorem ModCfg.eq_one_of_act_eq {H : Type} [Group H] {V : Type} [CommGroup V]
  {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) {v : V} (hv : act x v = v) :
  v = 1 := by
 obtain ⟨-, -, -, -, -, -, -, hfpf, -, -, -, -⟩ := ModCfg.out hcfg; exact hfpf v hv
theorem ModCfg.exists_conj_pow_act_pow {H : Type} [Group H] {V : Type} [CommGroup V]
  {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) {h : H} {v : V}
  (hv : act h v = v) {k : ℕ} (hk : k.Coprime (orderOf h)) {l : ℕ} (hl : l.Coprime 5) :
  ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l := by
 obtain ⟨-, -, -, -, -, -, -, -, -, hR, -, -⟩ := ModCfg.out hcfg; exact hR h v hv k hk l hl
theorem isRational_stab {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V}
  {x : H} (hcfg : Cfg.1 H V act x) (v : V) : (∀ (r₉ : ((Subgroup.comap act (MulAction.stabilizer (MulAut _) v)))) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)) := by
 intro s k hk
 obtain ⟨g, hg, hgv⟩ := ModCfg.exists_conj_pow_act_pow hcfg (h := (s : H)) (v := v) s.2
  (k := k) (by rwa [Subgroup.orderOf_coe]) (l := 1) (by decide)
 rw [pow_one] at hgv; exact isConj_iff.mpr ⟨⟨g, hgv⟩, Subtype.ext hg⟩
theorem act_sq_eq_inv_of_act_eq_sq {H : Type*} [Group H] {V : Type*} [CommGroup V]
  {act : H →* MulAut V} {g : H} {v : V} (h5 : v ^ 5 = 1) (hg : act g v = v ^ 2) :
  act (g ^ 2) v = v⁻¹ := by
 rw [act_pow_eq act hg]; exact eq_inv_of_mul_eq_one_left (by rw [<- pow_succ]; exact h5)
theorem act_inv_eq_cube_of_act_eq_sq {H : Type*} [Group H] {V : Type*} [CommGroup V]
  {act : H →* MulAut V} {g : H} {v : V} (h5 : v ^ 5 = 1) (hg : act g v = v ^ 2) :
  act g⁻¹ v = v ^ 3 := by
 apply act_inv_apply_eq; rw [map_pow, hg, <- pow_mul]
 exact (pow_succ v 5).trans (by rw [h5, one_mul])
theorem inv_mul_mul_mem_stab {H : Type*} [Group H] {V : Type*} [CommGroup V] {act : H →* MulAut V}
  {g : H} {v : V} {n : ℕ} (hg : act g v = v ^ n) {s : H} (hs : s ∈ (Subgroup.comap act (MulAction.stabilizer (MulAut _) v))) :
  g⁻¹ * s * g ∈ (Subgroup.comap act (MulAction.stabilizer (MulAut _) v)) := by
 change act (g⁻¹ * s * g) v = v
 rw [act_mul_apply, act_mul_apply, hg, map_pow, show act s v = v from hs, <- hg]
 exact act_inv_apply_eq rfl
theorem conj_mem_stab_of_act_eq_sq {H : Type*} [Group H] {V : Type*} [CommGroup V]
  {act : H →* MulAut V} {g : H} {v : V} (h5 : v ^ 5 = 1) (hg : act g v = v ^ 2) {s : H}
  (hs : s ∈ (Subgroup.comap act (MulAction.stabilizer (MulAut _) v))) : g * s * g⁻¹ ∈ (Subgroup.comap act (MulAction.stabilizer (MulAut _) v)) := by
 have h := inv_mul_mul_mem_stab (act_inv_eq_cube_of_act_eq_sq h5 hg) hs; rwa [inv_inv] at h
theorem exists_mem_stab_mul_commute {H : Type} [Group H] {V : Type} [CommGroup V]
  {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) {g : H} {v : V}
  (hg : act g v = v ^ 2) {s : H} (hs : s ∈ (Subgroup.comap act (MulAction.stabilizer (MulAut _) v))) :
  ∃ s' ∈ (Subgroup.comap act (MulAction.stabilizer (MulAut _) v)), (s' * g) * s = s * (s' * g) := by
 obtain ⟨c, hc, hcv⟩ := ModCfg.exists_conj_pow_act_pow hcfg hs (k := 1) (Nat.coprime_one_left _)
  (l := 2) (by decide)
 rw [pow_one] at hc; refine ⟨c * g⁻¹, ?_, ?_⟩
 ·change act (c * g⁻¹) v = v
  rw [act_mul_apply, act_inv_eq_cube_of_act_eq_sq (ModCfg.pow_five hcfg v) hg, map_pow, hcv,
   <- pow_mul]
  exact (pow_succ v 5).trans (by rw [ModCfg.pow_five hcfg v, one_mul])
 ·rw [inv_mul_cancel_right]
  exact mul_inv_eq_iff_eq_mul.mp hc
theorem isConj_conj_of_act_eq_sq {H : Type} [Group H] {V : Type} [CommGroup V]
  {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) {g : H} {v : V}
  (hg : act g v = v ^ 2) (s : (Subgroup.comap act (MulAction.stabilizer (MulAut _) v))) :
  IsConj s (⟨g * s * g⁻¹, conj_mem_stab_of_act_eq_sq (ModCfg.pow_five hcfg v) hg s.2⟩ :
   (Subgroup.comap act (MulAction.stabilizer (MulAut _) v))) := by
 obtain ⟨s', hs', hcomm⟩ := exists_mem_stab_mul_commute hcfg hg s.2
 refine isConj_iff.mpr ⟨(⟨s', hs'⟩ : (Subgroup.comap act (MulAction.stabilizer (MulAut _) v)))⁻¹, Subtype.ext ?_⟩
 change s'⁻¹ * (s : H) * s'⁻¹⁻¹ = g * (s : H) * g⁻¹
 calc s'⁻¹ * (s : H) * s'⁻¹⁻¹ = s'⁻¹ * ((s : H) * (s' * g)) * g⁻¹ := by group
  _ = s'⁻¹ * ((s' * g) * (s : H)) * g⁻¹ := by rw [hcomm]
  _ = g * (s : H) * g⁻¹ := by group
theorem not_two_dvd_card_of_fixedPointFree {G : Type*} [Group G] [Finite G] (S : Subgroup G)
  {g : G} (hg : ∃ a : ℕ, orderOf g = 2 ^ a) (hnorm : ∀ s ∈ S, g * s * g⁻¹ ∈ S)
  (hfix : ∀ s ∈ S, g * s = s * g -> s = 1) : ¬ 2 ∣ Nat.card S := by
 classical
 obtain ⟨a, ha⟩ := hg; let f : Function.End S := fun s => ⟨g * s.1 * g⁻¹, hnorm s.1 s.2⟩
 have hiter : ∀ (n : ℕ) (s : S), ((f ^ n) s : G) = g ^ n * s.1 * (g ^ n)⁻¹ := by
  intro n
  induction n with
  | zero =>
   intro s; change (s : G) = g ^ 0 * s.1 * (g ^ 0)⁻¹; rw [pow_zero, one_mul, inv_one, mul_one]
  | succ n ih =>
   intro s; rw [pow_succ f]; change ((f ^ n) (f s) : G) = _; rw [ih]
   change g ^ n * (g * s.1 * g⁻¹) * (g ^ n)⁻¹ = _; rw [pow_succ g]; group
 have hf : f ^ 2 ^ a = 1 := by
  apply funext; intro s; apply Subtype.ext
  rw [hiter, <- ha, pow_orderOf_eq_one, one_mul, inv_one, mul_one]; rfl
 let : Fintype S := Fintype.ofFinite S
 have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := a) hf
 rw [<- Nat.card_eq_fintype_card, <- Nat.card_eq_fintype_card] at hmod
 have hkey : ∀ s : S, f s = s -> s = 1 := by
  intro s hs; have hs' : g * s.1 * g⁻¹ = s.1 := congrArg Subtype.val hs
  exact Subtype.ext (hfix s.1 s.2 (mul_inv_eq_iff_eq_mul.mp hs'))
 have hfp : Nat.card (Function.fixedPoints f) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun p q => Subtype.ext ((hkey p.1 p.2).trans (hkey q.1 q.2).symm)⟩, ⟨⟨1, ?_⟩⟩⟩
  apply Subtype.ext; change g * 1 * g⁻¹ = 1; rw [mul_one, mul_inv_cancel]
 rw [hfp] at hmod; intro h2; have h1 : Nat.card S % 2 = 1 % 2 := hmod; omega
theorem eq_one_of_rational_of_odd {Q : Type*} [Group Q] [Finite Q] (hr : (∀ (r₉ : Q) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)))
  (hodd : ¬ 2 ∣ Nat.card Q) (q : Q) : q = 1 := by
 by_contra hq; have : Nontrivial Q := ⟨⟨q, 1, hq⟩⟩
 exact hodd (two_dvd_card_of_all_real (fun y => isConj_inv_of_rational hr y))
theorem stab_eq_bot_of_centralizer_inf_eq_bot {H : Type} [Group H] [Finite H] {V : Type}
  [CommGroup V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) {g : H} {v : V}
  (hg2 : ∃ a : ℕ, orderOf g = 2 ^ a) (hg : act g v = v ^ 2)
  (hbot : (Subgroup.comap act (MulAction.stabilizer (MulAut _) v)) ⊓ Subgroup.centralizer ({g} : Set H) = ⊥) : (Subgroup.comap act (MulAction.stabilizer (MulAut _) v)) = ⊥ := by
 have hodd : ¬ 2 ∣ Nat.card ((Subgroup.comap act (MulAction.stabilizer (MulAut _) v))) :=
  not_two_dvd_card_of_fixedPointFree ((Subgroup.comap act (MulAction.stabilizer (MulAut _) v))) hg2
   (fun s hs => conj_mem_stab_of_act_eq_sq (ModCfg.pow_five hcfg v) hg hs)
   (fun s hs hcomm => by
    have hmem : s ∈ (Subgroup.comap act (MulAction.stabilizer (MulAut _) v)) ⊓ Subgroup.centralizer ({g} : Set H) :=
     ⟨hs, Subgroup.mem_centralizer_singleton_iff.mpr hcomm.symm⟩
    rw [hbot] at hmem
    exact Subgroup.mem_bot.mp hmem)
 rw [Subgroup.eq_bot_iff_forall]; intro s hs
 exact congrArg Subtype.val
  (eq_one_of_rational_of_odd (isRational_stab hcfg v) hodd (⟨s, hs⟩ : (Subgroup.comap act (MulAction.stabilizer (MulAut _) v))))
end ModTools

-- ===== QR =====

section QR
/-- **(Q1), general form.** In a rational group let `u` of 3-power order and `c` of 2-power
order commute. For odd `k` and `l` prime to `3`, one element conjugates `c` to `c ^ k` and `u`
to `u ^ l`. -/
theorem exists_conj_pow_pair_two_three {H : Type*} [Group H] [Finite H] (hr : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)))
  {u c : H} (huc : Commute u c) {a b : ℕ} (hu : u ^ 3 ^ a = 1) (hc : c ^ 2 ^ b = 1) {k l : ℕ}
  (hk : Odd k) (hl : ¬ 3 ∣ l) : ∃ g : H, g * c * g⁻¹ = c ^ k ∧ g * u * g⁻¹ = u ^ l :=
 exists_conj_pow_pair_of_rational hr huc.symm hc hu
  (Nat.Coprime.pow b a (by decide))
  (Nat.Coprime.pow_right b
   ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hk.not_two_dvd_nat).symm)
  (Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hl).symm)
/-- **(Q1), first form.** In a rational group let `u` of 3-power order and `c` of 2-power order
commute. For odd `k` some element commuting with `u` conjugates `c` to `c ^ k`. -/
theorem exists_commute_conj_pow_of_rational {H : Type*} [Group H] [Finite H]
  (hr : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) {u c : H} (huc : Commute u c) {a b : ℕ} (hu : u ^ 3 ^ a = 1)
  (hc : c ^ 2 ^ b = 1) {k : ℕ} (hk : Odd k) : ∃ g : H, g * u = u * g ∧ g * c * g⁻¹ = c ^ k := by
 obtain ⟨g, hg1, hg2⟩ := exists_conj_pow_pair_two_three hr huc hu hc hk
  (show ¬ 3 ∣ 1 by decide)
 rw [pow_one] at hg2; exact ⟨g, mul_inv_eq_iff_eq_mul.mp hg2, hg1⟩
/-- **(Q1), second form.** In a rational group let `u` of 3-power order and `c` of 2-power order
commute. Some element commuting with `c` inverts `u`. -/
theorem exists_commute_conj_inv_of_rational {H : Type*} [Group H] [Finite H]
  (hr : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) {u c : H} (huc : Commute u c) {a b : ℕ} (hu : u ^ 3 ^ a = 1)
  (hc : c ^ 2 ^ b = 1) : ∃ g : H, g * c = c * g ∧ g * u * g⁻¹ = u⁻¹ := by
 obtain ⟨n, hn⟩ : ∃ n : ℕ, 3 ^ a = n + 1 :=
  Nat.exists_eq_succ_of_ne_zero (pow_ne_zero a (by decide))
 have hcop : n.Coprime (3 ^ a) := by
  rw [hn]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
 obtain ⟨g, hg1, hg2⟩ := exists_conj_pow_pair_of_rational hr huc.symm hc hu
  (Nat.Coprime.pow b a (by decide)) (Nat.coprime_one_left _) hcop
 rw [pow_one] at hg1; refine ⟨g, mul_inv_eq_iff_eq_mul.mp hg1, hg2.trans ?_⟩
 exact eq_inv_of_mul_eq_one_left (by rw [<- pow_succ, <- hn, hu])
/-- **(Q3).** Let `x` have 2-power order with `|C_H(x)| = o(x)`, and let `K` be a subgroup
normalised by `x` (for instance a normal subgroup) with `K ∩ ⟨x⟩ = 1`. Then `K` has odd
order. -/
theorem not_two_dvd_card_of_inf_zpowers_eq_bot {H : Type*} [Group H] [Finite H] {x : H}
  (hx2 : ∃ a : ℕ, orderOf x = 2 ^ a)
  (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = orderOf x) (K : Subgroup H)
  (hK : ∀ s ∈ K, x * s * x⁻¹ ∈ K) (hint : K ⊓ Subgroup.zpowers x = ⊥) :
  ¬ 2 ∣ Nat.card K := by
 have hCx : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x :=
  (Subgroup.eq_of_le_of_card_ge
   (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
   (by rw [Nat.card_zpowers, hc])).symm
 apply not_two_dvd_card_of_fixedPointFree K hx2 hK; intro s hs hxs
 have hmem : s ∈ K ⊓ Subgroup.zpowers x :=
  ⟨hs, by rw [<- hCx]; exact Subgroup.mem_centralizer_singleton_iff.mpr hxs.symm⟩
 rw [hint] at hmem; exact Subgroup.mem_bot.mp hmem
/-- **(Q3) for a normal subgroup.** -/
theorem not_two_dvd_card_normal_of_inf_zpowers_eq_bot {H : Type*} [Group H] [Finite H] {x : H}
  (hx2 : ∃ a : ℕ, orderOf x = 2 ^ a)
  (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = orderOf x) (K : Subgroup H)
  [K.Normal] (hint : K ⊓ Subgroup.zpowers x = ⊥) : ¬ 2 ∣ Nat.card K :=
 not_two_dvd_card_of_inf_zpowers_eq_bot hx2 hc K
  (fun s hs => Subgroup.Normal.conj_mem inferInstance s hs x) hint
/-- **(Q3), corollary.** In a module configuration with `x` of order eight, every subgroup of
even order normalised by `x` (in particular every normal subgroup of even order) contains
`x ^ 4`. -/
theorem ModCfg.pow_four_mem_of_two_dvd_card {H : Type} [Group H] [Finite H] {V : Type}
  [CommGroup V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8)
  (K : Subgroup H) (hK : ∀ s ∈ K, x * s * x⁻¹ ∈ K) (h2 : 2 ∣ Nat.card K) : x ^ 4 ∈ K := by
 obtain ⟨-, -, -, -, -, -, -, -, hc8, -, -, -⟩ := ModCfg.out hcfg
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hmodeq : ∀ {i j : ℕ}, i ≡ j [MOD 8] -> x ^ i = x ^ j := fun h =>
  pow_eq_pow_of_modEq_of_pow_eq_one hx8 h
 have hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = orderOf x := by
  apply le_antisymm (hc8.trans hx.ge)
  have h := Subgroup.card_le_of_le
   (Subgroup.zpowers_le.mpr (show x ∈ Subgroup.centralizer ({x} : Set H) from
    Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  rwa [Nat.card_zpowers] at h
 by_contra ht; refine not_two_dvd_card_of_inf_zpowers_eq_bot ⟨3, hx⟩ hc K hK ?_ h2
 rw [Subgroup.eq_bot_iff_forall]; rintro s ⟨hsK, hsx⟩; by_contra hs1
 obtain ⟨i, hi8, hi⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hx]; decide) hsx
 rw [hx] at hi8
 have hk : ∃ k : ℕ, x ^ 4 = s ^ k := by
  interval_cases i
  ·exact absurd (by rw [<- hi, pow_zero]) hs1
  ·exact ⟨4, by rw [<- hi, <- pow_mul]⟩
  ·exact ⟨2, by rw [<- hi, <- pow_mul]⟩
  ·exact ⟨4, by rw [<- hi, <- pow_mul]; exact hmodeq (by decide)⟩
  ·exact ⟨1, by rw [<- hi, pow_one]⟩
  ·exact ⟨4, by rw [<- hi, <- pow_mul]; exact hmodeq (by decide)⟩
  ·exact ⟨2, by rw [<- hi, <- pow_mul]; exact hmodeq (by decide)⟩
  ·exact ⟨4, by rw [<- hi, <- pow_mul]; exact hmodeq (by decide)⟩
 obtain ⟨k, hk⟩ := hk; exact ht (hk ▸ K.pow_mem hsK k)
/-- **(Irr-1).** On a faithful irreducible module a central involution acts as inversion. -/
theorem act_eq_inv_of_central_involution {H : Type*} [Group H] {V : Type*} [CommGroup V]
  {act : H →* MulAut V} (hinj : Function.Injective act)
  (hirr : ∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W -> act h w ∈ W) -> W = ⊥ ∨ W = ⊤)
  {z : H} (hz1 : z ≠ 1) (hz2 : z ^ 2 = 1) (hzc : ∀ g : H, g * z = z * g) (v : V) :
  act z v = v⁻¹ := by
 let F : Subgroup V :=
  {carrier := {v | act z v = v}
   one_mem' := map_one (act z)
   mul_mem' := fun {u w} hu hw => by
    change act z (u * w) = u * w
    rw [map_mul, show act z u = u from hu, show act z w = w from hw]
   inv_mem' := fun {u} hu => by
    change act z u⁻¹ = u⁻¹
    rw [map_inv, show act z u = u from hu] }
 have hFinv : ∀ (h : H) (w : V), w ∈ F -> act h w ∈ F := by
  intro h w hw; change act z (act h w) = act h w
  rw [<- act_mul_apply, <- hzc h, act_mul_apply, show act z w = w from hw]
 have hmem : v * act z v ∈ F := by
  change act z (v * act z v) = v * act z v
  rw [map_mul, <- act_mul_apply, <- pow_two, hz2, act_one_apply, mul_comm]
 rcases hirr F hFinv with hF | hF
 ·rw [hF] at hmem
  exact eq_inv_of_mul_eq_one_right (Subgroup.mem_bot.mp hmem)
 ·exfalso
  apply hz1; apply hinj; apply MulEquiv.ext; intro w
  have hw : w ∈ F := by
   rw [hF]; exact Subgroup.mem_top w
  rw [map_one, MulAut.one_apply]; exact hw
/-- **(Irr-1), uniqueness.** A group with a faithful irreducible module has at most one central
involution. -/
theorem eq_of_central_involutions {H : Type*} [Group H] {V : Type*} [CommGroup V]
  {act : H →* MulAut V} (hinj : Function.Injective act)
  (hirr : ∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W -> act h w ∈ W) -> W = ⊥ ∨ W = ⊤)
  {z z' : H} (hz1 : z ≠ 1) (hz2 : z ^ 2 = 1) (hzc : ∀ g : H, g * z = z * g) (hz'1 : z' ≠ 1)
  (hz'2 : z' ^ 2 = 1) (hz'c : ∀ g : H, g * z' = z' * g) : z = z' := by
 apply hinj; apply MulEquiv.ext; intro v
 rw [act_eq_inv_of_central_involution hinj hirr hz1 hz2 hzc,
  act_eq_inv_of_central_involution hinj hirr hz'1 hz'2 hz'c]
/-- **(Irr-1) for `x ^ 4`.** In a module configuration on an irreducible module with `x` of
order eight, if `x ^ 4` is central then it acts as inversion. -/
theorem ModCfg.act_pow_four_eq_inv_of_central {H : Type} [Group H] {V : Type} [CommGroup V]
  {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x)
  (hirr : ∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W -> act h w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (hx : orderOf x = 8) (hc : ∀ g : H, g * x ^ 4 = x ^ 4 * g) (v : V) :
  act (x ^ 4) v = v⁻¹ := by
 refine act_eq_inv_of_central_involution (ModCfg.injective hcfg) hirr (fun h => ?_) ?_ hc v
 ·have hd := orderOf_dvd_of_pow_eq_one h
  rw [hx] at hd; omega
 ·have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
  rw [<- pow_mul]; exact hx8
/-- **(Irr-2), generation.** On an irreducible module the translates of a nontrivial subgroup
`W` generate `V`. -/
theorem closure_translates_eq_top {H : Type*} [Group H] {V : Type*} [CommGroup V]
  {act : H →* MulAut V}
  (hirr : ∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W -> act h w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (W : Subgroup V) (hW : W ≠ ⊥) :
  Subgroup.closure {u : V | ∃ h : H, ∃ w ∈ W, u = act h w} = ⊤ := by
 have hinv : ∀ (g : H) (u : V), u ∈ Subgroup.closure {u : V | ∃ h : H, ∃ w ∈ W, u = act h w} →
   act g u ∈ Subgroup.closure {u : V | ∃ h : H, ∃ w ∈ W, u = act h w} := by
  intro g u hu
  refine Subgroup.closure_induction
   (p := fun u _ => act g u ∈ Subgroup.closure {u : V | ∃ h : H, ∃ w ∈ W, u = act h w})
   ?_ ?_ ?_ ?_ hu
  ·rintro _ ⟨h, w, hw, rfl⟩
   exact Subgroup.subset_closure ⟨g * h, w, hw, (act_mul_apply act g h w).symm⟩
  ·rw [map_one]
   exact Subgroup.one_mem _
  ·intro a b _ _ ha hb
   rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  ·intro a _ ha
   rw [map_inv]; exact Subgroup.inv_mem _ ha
 rcases hirr _ hinv with h | h
 ·exfalso
  apply hW; rw [Subgroup.eq_bot_iff_forall]; intro w hw
  have hm : w ∈ Subgroup.closure {u : V | ∃ h : H, ∃ w ∈ W, u = act h w} :=
   Subgroup.subset_closure ⟨1, w, hw, (act_one_apply act w).symm⟩
  rw [h] at hm; exact Subgroup.mem_bot.mp hm
 ·exact h
/-- **(Irr-2), block dichotomy.** Let `N` be a normal subgroup of `H` and `W` a minimal
nontrivial `N`-invariant subgroup of `V`. Then every `g ∈ H` either maps `W` into itself or
maps no nontrivial element of `W` into `W`. -/
theorem act_mem_or_disjoint_of_minimal {H : Type*} [Group H] {V : Type*} [CommGroup V]
  {act : H →* MulAut V} (N : Subgroup H) [N.Normal] (W : Subgroup V)
  (hNW : ∀ n ∈ N, ∀ w ∈ W, act n w ∈ W)
  (hmin : ∀ W' : Subgroup V, W' ≤ W -> W' ≠ ⊥ -> (∀ n ∈ N, ∀ w ∈ W', act n w ∈ W') -> W' = W)
  (g : H) : (∀ w ∈ W, act g w ∈ W) ∨ (∀ w ∈ W, act g w ∈ W -> w = 1) := by
 let W' : Subgroup V :=
  {carrier := {w | w ∈ W ∧ act g w ∈ W}
   one_mem' := ⟨W.one_mem, by rw [map_one]; exact W.one_mem⟩
   mul_mem' := fun {a b} ha hb =>
    ⟨W.mul_mem ha.1 hb.1, by rw [map_mul]; exact W.mul_mem ha.2 hb.2⟩
   inv_mem' := fun {a} ha => ⟨W.inv_mem ha.1, by rw [map_inv]; exact W.inv_mem ha.2⟩ }
 have hle : W' ≤ W := fun w hw => hw.1
 have hN : ∀ n ∈ N, ∀ w ∈ W', act n w ∈ W' := by
  intro n hn w hw; refine ⟨hNW n hn w hw.1, ?_⟩; have e : g * n = (g * n * g⁻¹) * g := by group
  rw [<- act_mul_apply, e, act_mul_apply]
  exact hNW _ (Subgroup.Normal.conj_mem inferInstance n hn g) _ hw.2
 by_cases hb : W' = ⊥
 ·right
  intro w hw hgw; have hm : w ∈ W' := ⟨hw, hgw⟩; rw [hb] at hm; exact Subgroup.mem_bot.mp hm
 ·left
  intro w hw
  have hm : w ∈ W' := by
   rw [hmin W' hle hb hN]; exact hw
  exact hm.2
/-- **(Irr-2), two blocks.** On an irreducible module let `W` be a nontrivial subgroup of `V`
preserved by a subgroup `H₁` of index two, and `x ∉ H₁`. Then `V = W · x W`. -/
theorem exists_mul_act_of_index_two {H : Type*} [Group H] {V : Type*} [CommGroup V]
  {act : H →* MulAut V}
  (hirr : ∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W -> act h w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (W : Subgroup V) (hW : W ≠ ⊥) (H₁ : Subgroup H) (hidx : H₁.index = 2) {x : H}
  (hxH : x ∉ H₁) (hinv : ∀ h ∈ H₁, ∀ w ∈ W, act h w ∈ W) (v : V) :
  ∃ a ∈ W, ∃ b ∈ W, v = a * act x b := by
 have hH₁n : H₁.Normal := Subgroup.normal_of_index_eq_two hidx
 have hxi : x⁻¹ ∉ H₁ := fun h => hxH (inv_mem_iff.mp h)
 let U : Subgroup V :=
  {carrier := {v | ∃ a ∈ W, ∃ b ∈ W, v = a * act x b}
   one_mem' := ⟨1, W.one_mem, 1, W.one_mem, by rw [map_one, one_mul]⟩
   mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    exact ⟨a * a', W.mul_mem ha ha', b * b', W.mul_mem hb hb',
     by rw [map_mul, mul_mul_mul_comm]⟩
   inv_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨a⁻¹, W.inv_mem ha, b⁻¹, W.inv_mem hb, by rw [map_inv, mul_inv]⟩ }
 have hUinv : ∀ (g : H) (u : V), u ∈ U -> act g u ∈ U := by
  rintro g _ ⟨a, ha, b, hb, rfl⟩; by_cases hg : g ∈ H₁
  ·refine ⟨act g a, hinv g hg a ha, act (x⁻¹ * g * x) b,
    hinv _ (by simpa [inv_inv] using hH₁n.conj_mem g hg x⁻¹) b hb, ?_⟩
   have e : x * (x⁻¹ * g * x) = g * x := by group
   rw [map_mul, <- act_mul_apply act x, e, act_mul_apply]
  ·have h1 : g * x ∈ H₁ := (Subgroup.mul_mem_iff_of_index_two hidx).mpr
    ⟨fun h => absurd h hg, fun h => absurd h hxH⟩
   have h2 : x⁻¹ * g ∈ H₁ := (Subgroup.mul_mem_iff_of_index_two hidx).mpr
    ⟨fun h => absurd h hxi, fun h => absurd h hg⟩
   refine ⟨act (g * x) b, hinv _ h1 b hb, act (x⁻¹ * g) a, hinv _ h2 a ha, ?_⟩
   rw [map_mul, <- act_mul_apply act x, mul_inv_cancel_left, act_mul_apply, mul_comm]
 rcases hirr U hUinv with h | h
 ·exfalso
  apply hW; rw [Subgroup.eq_bot_iff_forall]; intro w hw
  have hm : w ∈ U := ⟨w, hw, 1, W.one_mem, by rw [map_one, mul_one]⟩
  rw [h] at hm; exact Subgroup.mem_bot.mp hm
 ·have hm : v ∈ U := by
   rw [h]; exact Subgroup.mem_top v
  exact hm
/-- **(Irr-2), the setting of Theorem A.** On an irreducible module let `N` be a normal
subgroup, `W` a minimal nontrivial `N`-invariant subgroup of `V` preserved by a subgroup `H₁` of
index two, and `x ∉ H₁` an element that does not preserve `W`. Then `W ∩ x W = 1` and
`V = W · x W`: the hypotheses `hdisj` and `hsum` of `false_of_split_index_two`. -/
theorem block_setting_of_index_two {H : Type*} [Group H] {V : Type*} [CommGroup V]
  {act : H →* MulAut V}
  (hirr : ∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W -> act h w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (N : Subgroup H) [N.Normal] (W : Subgroup V) (hW : W ≠ ⊥)
  (hNW : ∀ n ∈ N, ∀ w ∈ W, act n w ∈ W)
  (hmin : ∀ W' : Subgroup V, W' ≤ W -> W' ≠ ⊥ -> (∀ n ∈ N, ∀ w ∈ W', act n w ∈ W') -> W' = W)
  (H₁ : Subgroup H) (hidx : H₁.index = 2) {x : H} (hxH : x ∉ H₁)
  (hinv : ∀ h ∈ H₁, ∀ w ∈ W, act h w ∈ W) (hxW : ∃ w ∈ W, act x w ∉ W) :
  (∀ v ∈ W, act x v ∈ W -> v = 1) ∧ ∀ v : V, ∃ a ∈ W, ∃ b ∈ W, v = a * act x b := by
 refine ⟨?_, exists_mul_act_of_index_two hirr W hW H₁ hidx hxH hinv⟩
 rcases act_mem_or_disjoint_of_minimal N W hNW hmin x with h | h
 ·obtain ⟨w, hw, hxw⟩ := hxW
  exact absurd (h w hw) hxw
 ·exact h
end QR

-- ===== M4 =====

section M4
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

theorem eq_one_of_pow_eq_pow_of_pow_five {V : Type*} [CommGroup V] {v : V} (h5 : v ^ 5 = 1)
  {m n : ℕ} (hmn : m % 5 ≠ n % 5) (h : v ^ m = v ^ n) : v = 1 := by
 by_contra hv; have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 have ho : orderOf v = 5 := orderOf_eq_prime h5 hv; have hm := pow_eq_pow_iff_modEq.mp h
 rw [ho] at hm; exact hmn hm
theorem pow_six_eq_self {V : Type*} [CommGroup V] {v : V} (h5 : v ^ 5 = 1) : v ^ 6 = v := by
 rw [pow_succ, h5, one_mul]
theorem inv_eq_pow_four {V : Type*} [CommGroup V] {v : V} (h5 : v ^ 5 = 1) : v⁻¹ = v ^ 4 :=
 inv_eq_of_mul_eq_one_left (by rw [<- pow_succ]; exact h5)
theorem pow2_congr {V : Type*} [CommGroup V] {p q : V} (hp : p ^ 5 = 1) (hq : q ^ 5 = 1)
  {i j i' j' : ℕ} (hi : i ≡ i' [MOD 5]) (hj : j ≡ j' [MOD 5]) :
  p ^ i * q ^ j = p ^ i' * q ^ j' :=
 congrArg₂ (· * ·) (pow_eq_pow_of_modEq_of_pow_eq_one hp hi)
  (pow_eq_pow_of_modEq_of_pow_eq_one hq hj)
theorem eq_of_mul_eq_mul_of_disjoint {V : Type*} [CommGroup V] (U₁ U₂ : Subgroup V)
  (hd : ∀ v ∈ U₁, v ∈ U₂ -> v = 1) {a a' c c' : V} (ha : a ∈ U₁) (ha' : a' ∈ U₁) (hc : c ∈ U₂)
  (hc' : c' ∈ U₂) (h : a * c = a' * c') : a = a' ∧ c = c' := by
 have h1 : a'⁻¹ * a = c' * c⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, <- mul_assoc, <- h, mul_assoc, mul_inv_cancel, mul_one]
 have h2 : a'⁻¹ * a = 1 := hd _ (U₁.mul_mem (U₁.inv_mem ha') ha)
  (by rw [h1]; exact U₂.mul_mem hc' (U₂.inv_mem hc))
 refine ⟨(inv_mul_eq_one.mp h2).symm, ?_⟩; rw [h2] at h1; exact (mul_inv_eq_one.mp h1.symm).symm
theorem exists_fixed_inverted_decomposition (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1)
  {f : H} (hf : f * f = 1) (v : V) : ∃ a c : V, act f a = a ∧ act f c = c⁻¹ ∧ v = a * c := by
 have aff : act f (act f v) = v := by rw [<- act_mul_apply, hf, act_one_apply]
 refine ⟨(v * act f v) ^ 3, (v * (act f v)⁻¹) ^ 3, ?_, ?_, ?_⟩
 ·rw [map_pow, map_mul, aff, mul_comm]
 ·rw [map_pow, map_mul, map_inv, aff, <- inv_pow, mul_inv_rev, inv_inv]
 ·rw [<- mul_pow, mul_mul_mul_comm, mul_inv_cancel, mul_one, <- pow_two, <- pow_mul]
  exact (pow_six_eq_self (h5 v)).symm
theorem exists_two_three_decomposition {V : Type*} [CommGroup V] (h5 : ∀ v : V, v ^ 5 = 1)
  {e : MulAut V} (he : ∀ v : V, e (e v) = v⁻¹) (v : V) :
  ∃ p q : V, e p = p ^ 2 ∧ e q = q ^ 3 ∧ v = p * q := by
 have he' : ∀ v : V, e (e v) = v ^ 4 := fun v => (he v).trans (inv_eq_pow_four (h5 v))
 refine ⟨v ^ 3 * e v ^ 4, e v * v ^ 3, ?_, ?_, ?_⟩
 ·rw [map_mul, map_pow, map_pow, he', <- pow_mul, mul_pow, <- pow_mul, <- pow_mul, mul_comm]
  exact pow2_congr (h5 _) (h5 _) (by decide) (by decide)
 ·rw [map_mul, map_pow, he', mul_pow, <- pow_mul, mul_comm]
  exact pow2_congr (h5 _) (h5 _) (by decide) (by decide)
 ·symm
  calc v ^ 3 * e v ^ 4 * (e v * v ^ 3) = (v ^ 3 * v ^ 3) * (e v ^ 4 * e v) := by ac_rfl
   _ = v := by
    rw [<- pow_add, <- pow_succ, h5 (e v), mul_one]; exact pow_six_eq_self (h5 v)
theorem act_inv_eq_sq_of_act_eq_cube {H : Type*} [Group H] {V : Type*} [CommGroup V]
  {act : H →* MulAut V} {g : H} {v : V} (h5 : v ^ 5 = 1) (hg : act g v = v ^ 3) :
  act g⁻¹ v = v ^ 2 := by
 have h1 : act g⁻¹ (v ^ 3) = v := act_inv_apply_eq hg; rw [map_pow] at h1
 calc act g⁻¹ v = (act g⁻¹ v) ^ 6 := (pow_six_eq_self (by rw [<- map_pow, h5, map_one])).symm
  _ = v ^ 2 := by rw [show 6 = 3 * 2 from rfl, pow_mul, h1]
theorem act_eq_cube_of_act_inv_eq_sq {H : Type*} [Group H] {V : Type*} [CommGroup V]
  {act : H →* MulAut V} {g : H} {v : V} (h5 : v ^ 5 = 1) (hg : act g⁻¹ v = v ^ 2) :
  act g v = v ^ 3 := by
 have h1 := act_inv_eq_cube_of_act_eq_sq h5 hg; rwa [inv_inv] at h1
theorem ModCfg.exists_act_eq_pow {u : H} (hcfg : Cfg.1 H V act u) (v : V) {l : ℕ}
  (hl : l.Coprime 5) : ∃ g : H, act g v = v ^ l := by
 obtain ⟨g, -, hg⟩ := ModCfg.exists_conj_pow_act_pow hcfg (h := 1) (v := v) (act_one_apply act v)
  (k := 1) (Nat.coprime_one_left _) hl
 exact ⟨g, hg⟩
theorem M4Base.cfg (h : Cfg.2.1 H V act x s) : Cfg.1 H V act x :=
 ((Cfg_def.out.2.1 H V act x s).mp h).1
theorem M4Base.hx (h : Cfg.2.1 H V act x s) : orderOf x = 4 :=
 ((Cfg_def.out.2.1 H V act x s).mp h).2.1
theorem M4Base.hc (h : Cfg.2.1 H V act x s) : Nat.card (Subgroup.centralizer ({x} : Set H)) = 8 :=
 ((Cfg_def.out.2.1 H V act x s).mp h).2.2.1
theorem M4Base.hs (h : Cfg.2.1 H V act x s) : s ∈ Subgroup.centralizer ({x} : Set H) :=
 ((Cfg_def.out.2.1 H V act x s).mp h).2.2.2.1
theorem M4Base.hsx (h : Cfg.2.1 H V act x s) : s ∉ Subgroup.zpowers x :=
 ((Cfg_def.out.2.1 H V act x s).mp h).2.2.2.2.1
theorem M4Base.hs2 (h : Cfg.2.1 H V act x s) : s ^ 2 = 1 :=
 ((Cfg_def.out.2.1 H V act x s).mp h).2.2.2.2.2
theorem M4Base.intro (hcfg : Cfg.1 H V act x) (hx : orderOf x = 4)
  (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 8)
  (hs : s ∈ Subgroup.centralizer ({x} : Set H)) (hsx : s ∉ Subgroup.zpowers x)
  (hs2 : s ^ 2 = 1) : Cfg.2.1 H V act x s :=
 (Cfg_def.out.2.1 H V act x s).mpr ⟨hcfg, hx, hc, hs, hsx, hs2⟩
theorem M4Cfg.toM4Base (h : Cfg.2.2 H V act x s) : Cfg.2.1 H V act x s :=
 ((Cfg_def.out.2.2 H V act x s).mp h).1
theorem M4Cfg.pgroup (h : Cfg.2.2 H V act x s) : IsPGroup 2 H :=
 ((Cfg_def.out.2.2 H V act x s).mp h).2.1
theorem M4Cfg.irr (h : Cfg.2.2 H V act x s) : (∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W -> act h w ∈ W) -> W = ⊥ ∨ W = ⊤) :=
 ((Cfg_def.out.2.2 H V act x s).mp h).2.2
theorem M4Cfg.intro (hb : Cfg.2.1 H V act x s) (hp : IsPGroup 2 H) (hirr : (∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W -> act h w ∈ W) -> W = ⊥ ∨ W = ⊤)) :
  Cfg.2.2 H V act x s :=
 (Cfg_def.out.2.2 H V act x s).mpr ⟨hb, hp, hirr⟩
theorem M4Base.pow_four (h : Cfg.2.1 H V act x s) : x ^ 4 = 1 := M4Base.hx h ▸ pow_orderOf_eq_one x
theorem M4Base.pow_eq (h : Cfg.2.1 H V act x s) {i j : ℕ} (hij : i ≡ j [MOD 4]) : x ^ i = x ^ j :=
 pow_eq_pow_of_modEq_of_pow_eq_one (M4Base.pow_four h) hij
theorem M4Base.sq_ne_one (h : Cfg.2.1 H V act x s) : x ^ 2 ≠ 1 := fun e => by
 have hd := orderOf_dvd_of_pow_eq_one e; rw [M4Base.hx h] at hd; omega
theorem M4Base.sq_mul_sq (h : Cfg.2.1 H V act x s) : x ^ 2 * x ^ 2 = 1 := by
 rw [<- pow_add]; exact M4Base.pow_four h
theorem M4Base.s_comm (h : Cfg.2.1 H V act x s) : s * x = x * s :=
 Subgroup.mem_centralizer_singleton_iff.mp (M4Base.hs h)
theorem M4Base.s_comm_pow (h : Cfg.2.1 H V act x s) (i : ℕ) : s * x ^ i = x ^ i * s :=
 ((show Commute s x from M4Base.s_comm h).pow_right i).eq
theorem M4Base.s_ne_one (h : Cfg.2.1 H V act x s) : s ≠ 1 := fun e =>
 (M4Base.hsx h) (e ▸ Subgroup.one_mem _)
theorem M4Base.s_mul_s (h : Cfg.2.1 H V act x s) : s * s = 1 := by
 rw [<- pow_two]; exact M4Base.hs2 h
theorem M4Base.s_inv (h : Cfg.2.1 H V act x s) : s⁻¹ = s := inv_eq_of_mul_eq_one_left (M4Base.s_mul_s h)
theorem M4Base.fpf (h : Cfg.2.1 H V act x s) {v : V} (hv : act x v = v) : v = 1 :=
 (ModCfg.eq_one_of_act_eq (M4Base.cfg h)) hv
theorem M4Base.pow_mul_s_sq (h : Cfg.2.1 H V act x s) (i : ℕ) :
  (x ^ i * s) * (x ^ i * s) = x ^ i * x ^ i := by
 rw [mul_assoc, <- mul_assoc s, M4Base.s_comm_pow h, mul_assoc, M4Base.s_mul_s h, mul_one]
theorem M4Base.mem_centralizer_cases [Finite H] (h : Cfg.2.1 H V act x s) {a : H}
  (ha : a * x = x * a) : ∃ i : ℕ, i < 4 ∧ (a = x ^ i ∨ a = x ^ i * s) := by
 have hxC : x ∈ Subgroup.centralizer ({x} : Set H) :=
  Subgroup.mem_centralizer_singleton_iff.mpr rfl
 have haC : a ∈ Subgroup.centralizer ({x} : Set H) :=
  Subgroup.mem_centralizer_singleton_iff.mpr ha
 have hidx : (Subgroup.zpowers
   (⟨x, hxC⟩ : Subgroup.centralizer ({x} : Set H))).index = 2 := by
  have e := (Subgroup.zpowers (⟨x, hxC⟩ : Subgroup.centralizer ({x} : Set H))).card_mul_index
  rw [Nat.card_zpowers, Subgroup.orderOf_mk, M4Base.hx h, M4Base.hc h] at e; omega
 have hmem : ∀ c : Subgroup.centralizer ({x} : Set H),
   c ∈ Subgroup.zpowers (⟨x, hxC⟩ : Subgroup.centralizer ({x} : Set H)) →
   (c : H) ∈ Subgroup.zpowers x := by
  rintro c ⟨i, hi⟩; exact ⟨i, by simpa using congrArg Subtype.val hi⟩
 have key : a ∈ Subgroup.zpowers x ∨ a * s ∈ Subgroup.zpowers x := by
  by_cases h1 : (⟨a, haC⟩ : Subgroup.centralizer ({x} : Set H)) ∈
    Subgroup.zpowers (⟨x, hxC⟩ : Subgroup.centralizer ({x} : Set H))
  ·exact Or.inl (hmem _ h1)
  ·right
   have h2 : (⟨s, M4Base.hs h⟩ : Subgroup.centralizer ({x} : Set H)) ∉
     Subgroup.zpowers (⟨x, hxC⟩ : Subgroup.centralizer ({x} : Set H)) :=
    fun h2 => M4Base.hsx h (hmem _ h2)
   exact hmem _ ((Subgroup.mul_mem_iff_of_index_two hidx).mpr
    ⟨fun e => absurd e h1, fun e => absurd e h2⟩)
 rcases key with hk | hk
 ·obtain ⟨i, hi, hie⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [M4Base.hx h]; decide) hk
  rw [M4Base.hx h] at hi; exact ⟨i, hi, Or.inl hie.symm⟩
 ·obtain ⟨i, hi, hie⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [M4Base.hx h]; decide) hk
  rw [M4Base.hx h] at hi; refine ⟨i, hi, Or.inr ?_⟩
  rw [hie, mul_assoc, M4Base.s_mul_s h, mul_one]
theorem centralizer_singleton_inv_eq {H : Type*} [Group H] (x : H) :
  Subgroup.centralizer ({x⁻¹} : Set H) = Subgroup.centralizer ({x} : Set H) := by
 ext g; rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
 constructor
 ·intro e
  calc g * x = x * (x⁻¹ * g) * x := by group
   _ = x * (g * x⁻¹) * x := by rw [e]
   _ = x * g := by group
 ·intro e
  calc g * x⁻¹ = x⁻¹ * (x * g) * x⁻¹ := by group
   _ = x⁻¹ * (g * x) * x⁻¹ := by rw [e]
   _ = x⁻¹ * g := by group
theorem modCfg_inv (hcfg : Cfg.1 H V act x) : Cfg.1 H V act x⁻¹ := by
 obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := ModCfg.out hcfg
 refine ModCfg.intro ⟨h1, h2, h3, h4, h5, inv_ne_one.mpr h6, by rw [inv_pow, h7, inv_one], ?_, ?_, h10, h11,
  h12⟩
 ·intro v hv
  apply h8; have h := congrArg (act x) hv
  rw [<- act_mul_apply, mul_inv_cancel, act_one_apply] at h; exact h.symm
 ·rwa [centralizer_singleton_inv_eq]
theorem M4Base.inv (h : Cfg.2.1 H V act x s) : Cfg.2.1 H V act x⁻¹ s :=
 M4Base.intro (modCfg_inv (M4Base.cfg h)) (by rw [orderOf_inv]; exact M4Base.hx h)
  (by rw [centralizer_singleton_inv_eq]; exact M4Base.hc h)
  (by rw [centralizer_singleton_inv_eq]; exact M4Base.hs h)
  (by rw [Subgroup.zpowers_inv]; exact M4Base.hsx h) (M4Base.hs2 h)
theorem M4Base.swap (h : Cfg.2.1 H V act x s) : Cfg.2.1 H V act x (x ^ 2 * s) := by
 refine M4Base.intro (M4Base.cfg h) (M4Base.hx h) (M4Base.hc h) ?_ ?_ ?_
 ·exact Subgroup.mul_mem _
   (Subgroup.pow_mem _ (Subgroup.mem_centralizer_singleton_iff.mpr rfl) 2) (M4Base.hs h)
 ·intro hm
  apply M4Base.hsx h
  have h1 := Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers x 2)) hm
  rwa [inv_mul_cancel_left] at h1
 ·rw [pow_two, M4Base.pow_mul_s_sq h]
  exact M4Base.sq_mul_sq h
theorem M4Cfg.inv (h : Cfg.2.2 H V act x s) : Cfg.2.2 H V act x⁻¹ s :=
 M4Cfg.intro (M4Base.inv (M4Cfg.toM4Base h)) (M4Cfg.pgroup h) (M4Cfg.irr h)
theorem M4Cfg.swap (h : Cfg.2.2 H V act x s) : Cfg.2.2 H V act x (x ^ 2 * s) :=
 M4Cfg.intro (M4Base.swap (M4Cfg.toM4Base h)) (M4Cfg.pgroup h) (M4Cfg.irr h)
theorem M4Base.act_x_eq_inv_of_act_sq_eq (h : Cfg.2.1 H V act x s) {v : V}
  (hv : act (x ^ 2) v = v) : act x v = v⁻¹ := by
 have hfix : act x (v * act x v) = v * act x v := by
  rw [map_mul, <- act_mul_apply, <- pow_two, hv, mul_comm]
 exact eq_inv_of_mul_eq_one_right (M4Base.fpf h hfix)
theorem M4Cfg.central_inv [Finite H] (h : Cfg.2.2 H V act x s) {t : H} (ht1 : t ≠ 1)
  (htc : ∀ g : H, g * t = t * g) : t ^ 2 = 1 ∧ ∀ v : V, act t v = v⁻¹ := by
 obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_inv_of_rational (ModCfg.isRational (M4Base.cfg (M4Cfg.toM4Base h))) t)
 have h1 : t⁻¹ = t := by rw [<- hg, htc g, mul_inv_cancel_right]
 have h2 : t ^ 2 = 1 := by
  rw [pow_two]
  calc t * t = t⁻¹ * t := by rw [h1]
   _ = 1 := inv_mul_cancel t
 exact ⟨h2, act_eq_inv_of_central_involution (ModCfg.injective (M4Base.cfg (M4Cfg.toM4Base h))) (M4Cfg.irr h) ht1 h2 htc⟩
theorem M4Cfg.false_of_s_central [Finite H] (h : Cfg.2.2 H V act x s)
  (hsc : ∀ g : H, g * s = s * g) : False := by
 have hinj := ModCfg.injective (M4Base.cfg (M4Cfg.toM4Base h))
 have h5 := ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h))
 have hsx := M4Base.s_comm (M4Cfg.toM4Base h)
 obtain ⟨-, hsinv⟩ := M4Cfg.central_inv h (M4Base.s_ne_one (M4Cfg.toM4Base h)) hsc
 have hcen : ∀ t : H, (∀ g : H, g * t = t * g) -> t = 1 ∨ t = s := by
  intro t ht; by_cases ht1 : t = 1
  ·exact Or.inl ht1
  ·obtain ⟨ht2, -⟩ := M4Cfg.central_inv h ht1 ht
   exact Or.inr (eq_of_central_involutions hinj (M4Cfg.irr h) ht1 ht2 ht (M4Base.s_ne_one (M4Cfg.toM4Base h)) (M4Base.hs2 (M4Cfg.toM4Base h)) hsc)
 have hzs : x ^ 2 ≠ s := fun e => M4Base.hsx (M4Cfg.toM4Base h) (e ▸ Subgroup.npow_mem_zpowers x 2)
 have hznc : ¬ ∀ g : H, g * x ^ 2 = x ^ 2 * g := fun hc => by
  rcases hcen _ hc with e | e
  ·exact M4Base.sq_ne_one (M4Cfg.toM4Base h) e
  ·exact hzs e
 obtain ⟨v₀, hv₀1, hv₀⟩ : ∃ v₀ : V, v₀ ≠ 1 ∧ act x v₀ = v₀⁻¹ := by
  by_contra hno; apply hzs; apply hinj; apply MulEquiv.ext; intro v; rw [hsinv]
  have hfix : act (x ^ 2) (v * act (x ^ 2) v) = v * act (x ^ 2) v := by
   rw [map_mul, <- act_mul_apply, M4Base.sq_mul_sq (M4Cfg.toM4Base h), act_one_apply, mul_comm]
  have h1 : v * act (x ^ 2) v = 1 := by
   by_contra hne; exact hno ⟨_, hne, M4Base.act_x_eq_inv_of_act_sq_eq (M4Cfg.toM4Base h) hfix⟩
  exact eq_inv_of_mul_eq_one_right h1
 have hxs_fix : act (x * s) v₀ = v₀ := by
  rw [act_mul_apply, hsinv, map_inv, hv₀, inv_inv]
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hlt : Subgroup.center H < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  have hxc : x ∈ Subgroup.center H := htop ▸ Subgroup.mem_top x
  rcases hcen x (fun g => Subgroup.mem_center_iff.mp hxc g) with e | e
  ·exact M4Base.sq_ne_one (M4Cfg.toM4Base h) (by rw [e, one_pow])
  ·apply M4Base.hsx (M4Cfg.toM4Base h)
   rw [<- e]; exact Subgroup.mem_zpowers x
 obtain ⟨t, -, htnc, htQ⟩ := exists_mem_not_mem_commutator_mem_of_normal_lt (M4Cfg.pgroup h) hlt
 have hQ : ∀ g : H, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = s * t := by
  intro g; rcases hcen _ (fun k => Subgroup.mem_center_iff.mp (htQ g) k) with e | e
  ·exact Or.inl (mul_inv_eq_one.mp e)
  ·exact Or.inr (mul_inv_eq_iff_eq_mul.mp e)
 by_cases htx : t * x = x * t
 swap
 ·have h1 : x * t * x⁻¹ = s * t := by
   rcases hQ x with e | e
   ·exact absurd (mul_inv_eq_iff_eq_mul.mp e).symm htx
   ·exact e
  have h2 : x * t = t * (x * s) := by
   have h3 := mul_inv_eq_iff_eq_mul.mp h1; rw [h3, <- hsc t, mul_assoc, hsx]
  have h3 : act x (act t v₀) = act t v₀ := by
   rw [<- act_mul_apply, h2, act_mul_apply, hxs_fix]
  have h4 := M4Base.fpf (M4Cfg.toM4Base h) h3
  exact hv₀1 ((act t).injective (h4.trans (map_one (act t)).symm))
 have hsq : ∀ u : H, (∀ g : H, g * u * g⁻¹ = u ∨ g * u * g⁻¹ = s * u) -> u ^ 2 = x ^ 2 →
   False := by
  intro u hu hu2; apply hznc; intro g
  have hsu : (s * u) ^ 2 = u ^ 2 := by
   rw [(show Commute s u from (hsc u).symm).mul_pow, M4Base.hs2 (M4Cfg.toM4Base h), one_mul]
  have h1 : g * x ^ 2 * g⁻¹ = x ^ 2 := by
   rw [<- hu2, <- conj_pow]; rcases hu g with e | e
   ·rw [e]
   ·rw [e, hsu]
  exact mul_inv_eq_iff_eq_mul.mp h1
 obtain ⟨i, hi, hQi, hnci⟩ : ∃ i : ℕ, i < 4 ∧
   (∀ g : H, g * x ^ i * g⁻¹ = x ^ i ∨ g * x ^ i * g⁻¹ = s * x ^ i) ∧
   ¬ ∀ g : H, g * x ^ i = x ^ i * g := by
  obtain ⟨i, hi, e | e⟩ := M4Base.mem_centralizer_cases (M4Cfg.toM4Base h) htx
  ·refine ⟨i, hi, e ▸ hQ, fun hc => htnc (Subgroup.mem_center_iff.mpr ?_)⟩
   rw [e]; exact hc
  ·refine ⟨i, hi, fun g => ?_, fun hc => htnc (Subgroup.mem_center_iff.mpr fun g => ?_)⟩
   ·have h1 : g * x ^ i * g⁻¹ = g * t * g⁻¹ * s := by
     rw [e]
     calc g * x ^ i * g⁻¹ = g * x ^ i * (s * s) * g⁻¹ := by rw [M4Base.s_mul_s (M4Cfg.toM4Base h), mul_one]
      _ = g * (x ^ i * s) * (s * g⁻¹) := by simp only [mul_assoc]
      _ = g * (x ^ i * s) * g⁻¹ * s := by rw [<- hsc g⁻¹]; simp only [mul_assoc]
    have h2 : t * s = x ^ i := by rw [e, mul_assoc, M4Base.s_mul_s (M4Cfg.toM4Base h), mul_one]
    rcases hQ g with e' | e'
    ·exact Or.inl (by rw [h1, e', h2])
    ·exact Or.inr (by rw [h1, e', mul_assoc, h2])
   ·rw [e, <- mul_assoc, hc g, mul_assoc, hsc g, mul_assoc]
 have hz2 : ∀ g : H, g * x ^ 2 * g⁻¹ = x ^ 2 ∨ g * x ^ 2 * g⁻¹ = s * x ^ 2 := by
  interval_cases i
  ·exact absurd (fun g => by rw [pow_zero, mul_one, one_mul]) hnci
  ·exact (hsq _ hQi (by rw [pow_one])).elim
  ·exact hQi
  ·exact (hsq _ hQi (by rw [<- pow_mul]; exact M4Base.pow_eq (M4Cfg.toM4Base h) (by decide))).elim
 obtain ⟨τ, hτ⟩ : ∃ τ : H, τ * x ^ 2 * τ⁻¹ = s * x ^ 2 := by
  by_contra hno; apply hznc; intro g; rcases hz2 g with e | e
  ·exact mul_inv_eq_iff_eq_mul.mp e
  ·exact absurd ⟨g, e⟩ hno
 obtain ⟨x', hx'⟩ : ∃ x' : H, x' = τ * x * τ⁻¹ := ⟨_, rfl⟩
 have hx'2 : x' * x' = s * x ^ 2 := by
  rw [hx', <- hτ, <- pow_two, conj_pow]
 have hx'z : x' * x ^ 2 = x ^ 2 * x' := by
  have h1 : x' * (s * x ^ 2) = (s * x ^ 2) * x' := by
   rw [<- hx'2]; exact (mul_assoc _ _ _).symm
  have h2 : s * (x' * x ^ 2) = s * (x ^ 2 * x') := by
   rw [<- mul_assoc, <- hsc, mul_assoc, h1, mul_assoc]
  exact mul_left_cancel h2
 have hF2 : ∀ v : V, act (x ^ 2) v = v⁻¹ -> act x' v = v⁻¹ := by
  intro v hv
  have h1 : act (x ^ 2) (act τ⁻¹ v) = act τ⁻¹ v := by
   have e : x ^ 2 * τ⁻¹ = τ⁻¹ * (τ * x ^ 2 * τ⁻¹) := by group
   rw [<- act_mul_apply, e, hτ, act_mul_apply, act_mul_apply, hv, hsinv, inv_inv]
  have h2 := M4Base.act_x_eq_inv_of_act_sq_eq (M4Cfg.toM4Base h) h1
  rw [hx', act_mul_apply, act_mul_apply, h2, map_inv, <- act_mul_apply, mul_inv_cancel,
   act_one_apply]
 have hcomm : x * x' = x' * x := by
  apply hinj; apply MulEquiv.ext; intro v
  obtain ⟨a, c, ha, hc, rfl⟩ := exists_fixed_inverted_decomposition act h5 (M4Base.sq_mul_sq (M4Cfg.toM4Base h)) v
  have hxx2 : x * x ^ 2 = x ^ 2 * x := by rw [<- pow_succ, <- pow_succ']
  have h1 : act (x * x') a = act (x' * x) a := by
   have h2 : act (x ^ 2) (act x' a) = act x' a := by
    rw [<- act_mul_apply, <- hx'z, act_mul_apply, ha]
   rw [act_mul_apply, act_mul_apply, M4Base.act_x_eq_inv_of_act_sq_eq (M4Cfg.toM4Base h) h2,
    (M4Base.act_x_eq_inv_of_act_sq_eq (M4Cfg.toM4Base h)) ha, map_inv]
  have h2 : act (x * x') c = act (x' * x) c := by
   have h3 : act (x ^ 2) (act x c) = (act x c)⁻¹ := by
    rw [<- act_mul_apply, <- hxx2, act_mul_apply, hc, map_inv]
   rw [act_mul_apply, act_mul_apply, hF2 c hc, hF2 _ h3, map_inv]
  rw [map_mul (act (x * x')), map_mul (act (x' * x)), h1, h2]
 apply M4Base.hsx (M4Cfg.toM4Base h)
 have hmem : x' * x' ∈ Subgroup.zpowers x := by
  obtain ⟨i, -, e | e⟩ := M4Base.mem_centralizer_cases (M4Cfg.toM4Base h) hcomm.symm
  ·rw [e]
   exact Subgroup.mul_mem _ (Subgroup.npow_mem_zpowers x i) (Subgroup.npow_mem_zpowers x i)
  ·rw [e, M4Base.pow_mul_s_sq (M4Cfg.toM4Base h)]
   exact Subgroup.mul_mem _ (Subgroup.npow_mem_zpowers x i) (Subgroup.npow_mem_zpowers x i)
 rw [hx'2] at hmem
 have h1 := Subgroup.mul_mem _ hmem (Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers x 2))
 rwa [mul_inv_cancel_right] at h1
theorem M4Cfg.sq_central [Finite H] (h : Cfg.2.2 H V act x s) (g : H) :
  g * x ^ 2 = x ^ 2 * g := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have : Nontrivial H := ⟨⟨x ^ 2, 1, M4Base.sq_ne_one (M4Cfg.toM4Base h)⟩⟩
 have := (M4Cfg.pgroup h).center_nontrivial; obtain ⟨ζ, hζ1⟩ := exists_ne (1 : Subgroup.center H)
 have hζ1' : (ζ : H) ≠ 1 := fun e => hζ1 (Subtype.ext e)
 have hζc : ∀ g : H, g * (ζ : H) = (ζ : H) * g := fun g => Subgroup.mem_center_iff.mp ζ.2 g
 obtain ⟨hζ2, -⟩ := M4Cfg.central_inv h hζ1' hζc; rw [pow_two] at hζ2
 obtain ⟨i, hi, e | e⟩ := M4Base.mem_centralizer_cases (M4Cfg.toM4Base h) (hζc x).symm
 ·rw [e] at hζ2 hζ1' hζc
  interval_cases i
  ·exact absurd (pow_zero x) hζ1'
  ·rw [pow_one, <- pow_two] at hζ2
   exact absurd hζ2 (M4Base.sq_ne_one (M4Cfg.toM4Base h))
  ·exact hζc g
  ·rw [<- pow_add, M4Base.pow_eq (M4Cfg.toM4Base h) (show 3 + 3 ≡ 2 [MOD 4] by decide)] at hζ2
   exact absurd hζ2 (M4Base.sq_ne_one (M4Cfg.toM4Base h))
 ·rw [e] at hζ2 hζc
  rw [M4Base.pow_mul_s_sq (M4Cfg.toM4Base h)] at hζ2; interval_cases i
  ·rw [pow_zero, one_mul] at hζc
   exact (M4Cfg.false_of_s_central h hζc).elim
  ·rw [pow_one, <- pow_two] at hζ2
   exact absurd hζ2 (M4Base.sq_ne_one (M4Cfg.toM4Base h))
  ·exact (M4Cfg.false_of_s_central (M4Cfg.swap h) hζc).elim
  ·rw [<- pow_add, M4Base.pow_eq (M4Cfg.toM4Base h) (show 3 + 3 ≡ 2 [MOD 4] by decide)] at hζ2
   exact absurd hζ2 (M4Base.sq_ne_one (M4Cfg.toM4Base h))
theorem M4Cfg.act_sq [Finite H] (h : Cfg.2.2 H V act x s) (v : V) : act (x ^ 2) v = v⁻¹ :=
 (M4Cfg.central_inv h (M4Base.sq_ne_one (M4Cfg.toM4Base h)) (M4Cfg.sq_central h)).2 v
theorem M4Cfg.eq_one_or_eq_sq_of_central [Finite H] (h : Cfg.2.2 H V act x s) {t : H}
  (ht : ∀ g : H, g * t = t * g) : t = 1 ∨ t = x ^ 2 := by
 by_cases ht1 : t = 1
 ·exact Or.inl ht1
 ·obtain ⟨ht2, -⟩ := M4Cfg.central_inv h ht1 ht
  exact Or.inr (eq_of_central_involutions (ModCfg.injective (M4Base.cfg (M4Cfg.toM4Base h))) (M4Cfg.irr h) ht1 ht2 ht (M4Base.sq_ne_one (M4Cfg.toM4Base h))
   (by rw [<- pow_mul]; exact M4Base.pow_four (M4Cfg.toM4Base h)) (M4Cfg.sq_central h))
theorem M4Cfg.act_act [Finite H] (h : Cfg.2.2 H V act x s) (v : V) : act x (act x v) = v⁻¹ := by
 rw [<- act_mul_apply, <- pow_two, M4Cfg.act_sq h]
theorem M4Cfg.x_inv [Finite H] (h : Cfg.2.2 H V act x s) : x⁻¹ = x * x ^ 2 :=
 inv_eq_of_mul_eq_one_left (by rw [<- pow_succ', <- pow_succ]; exact M4Base.pow_four (M4Cfg.toM4Base h))
theorem eq_one_or_eq_of_act_eq_of_commute_cases [Finite H] {u : H} (hcfg : Cfg.1 H V act u)
  (hH : IsPGroup 2 H) {g : H} {w : V} (hg : act g w = w ^ 2) {σ : H} (hσ1 : σ ≠ 1)
  (hσ : act σ w = w) (hcomm : ∀ t : H, act t w = w -> t * g = g * t -> t = 1 ∨ t = σ) {t : H}
  (ht : act t w = w) : t = 1 ∨ t = σ := by
 classical
 by_contra hne; have ht1 : t ≠ 1 := fun e => hne (Or.inl e)
 have htσ : t ≠ σ := fun e => hne (Or.inr e)
 let : Fintype ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w))) := Fintype.ofFinite _
 let : Fintype (commutator ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w)))) := Fintype.ofFinite _
 have hmemc : ∀ a : (Subgroup.comap act (MulAction.stabilizer (MulAut _) w)),
   a⁻¹ * (⟨g * a * g⁻¹, conj_mem_stab_of_act_eq_sq (ModCfg.pow_five hcfg w) hg a.2⟩ : (Subgroup.comap act (MulAction.stabilizer (MulAut _) w))) ∈
    commutator ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w))) := by
  intro a; obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_conj_of_act_eq_sq hcfg hg a)
  have hm := Subgroup.commutator_mem_commutator (g₁ := a⁻¹) (g₂ := c)
   (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [commutatorElement_def, inv_inv] at hm; rw [<- hc]
  have e : a⁻¹ * (c * a * c⁻¹) = a⁻¹ * c * a * c⁻¹ := by simp only [mul_assoc]
  rw [e]; exact hm
 have hfib : ∀ b ∈ (Finset.univ : Finset ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w)))).image
   (fun a => (⟨_, hmemc a⟩ : commutator ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w))))),
   ((Finset.univ : Finset ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w)))).filter
    fun a => (⟨_, hmemc a⟩ : commutator ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w)))) = b).card ≤ 2 := by
  intro b hb; obtain ⟨a₀, -, ha₀⟩ := Finset.mem_image.mp hb
  have hsub : ((Finset.univ : Finset ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w)))).filter
    fun a => (⟨_, hmemc a⟩ : commutator ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w)))) = b) ⊆
    {a₀, (⟨σ, mem_stab.mpr hσ⟩ : (Subgroup.comap act (MulAction.stabilizer (MulAut _) w))) * a₀} := by
   intro a ha
   have hab : (⟨_, hmemc a⟩ : commutator ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w)))) = ⟨_, hmemc a₀⟩ :=
    (Finset.mem_filter.mp ha).2.trans ha₀.symm
   have e : (a : H)⁻¹ * (g * a * g⁻¹) = (a₀ : H)⁻¹ * (g * a₀ * g⁻¹) :=
    congrArg (fun c : commutator ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w))) => ((c : (Subgroup.comap act (MulAction.stabilizer (MulAut _) w))) : H)) hab
   have hcm : ((a : H) * (a₀ : H)⁻¹) * g = g * ((a : H) * (a₀ : H)⁻¹) := by
    calc ((a : H) * (a₀ : H)⁻¹) * g
      = (a : H) * ((a₀ : H)⁻¹ * (g * a₀ * g⁻¹)) * (g * (a₀ : H)⁻¹) := by group
     _ = (a : H) * ((a : H)⁻¹ * (g * a * g⁻¹)) * (g * (a₀ : H)⁻¹) := by rw [e]
     _ = g * ((a : H) * (a₀ : H)⁻¹) := by group
   have hfix : act ((a : H) * (a₀ : H)⁻¹) w = w :=
    mem_stab.mp (((Subgroup.comap act (MulAction.stabilizer (MulAut _) w))).mul_mem a.2 (((Subgroup.comap act (MulAction.stabilizer (MulAut _) w))).inv_mem a₀.2))
   rcases hcomm _ hfix hcm with e1 | e1
   ·rw [Finset.mem_insert]
    exact Or.inl (Subtype.ext (mul_inv_eq_one.mp e1))
   ·rw [Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr (Subtype.ext (mul_inv_eq_iff_eq_mul.mp e1))
  exact (Finset.card_le_card hsub).trans Finset.card_le_two
 have h1 := Finset.card_le_mul_card_image (Finset.univ : Finset ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w)))) 2 hfib
 have h2 : Nat.card ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w))) ≤ 2 * Nat.card (commutator ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w)))) := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, <- Finset.card_univ]
  exact h1.trans (Nat.mul_le_mul_left 2 (Finset.card_le_univ _))
 have h3 : (commutator ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w)))).index ≤ 2 := by
  have h4 := (commutator ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w)))).card_mul_index
  have hpos : 0 < Nat.card (commutator ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w)))) := Nat.card_pos
  exact Nat.le_of_mul_le_mul_left (by rw [h4, mul_comm]; exact h2) hpos
 have h5 := card_le_two_of_index_commutator_le_two (hH.to_subgroup ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w)))) h3
 have h6 : ({1, ⟨σ, mem_stab.mpr hσ⟩, ⟨t, mem_stab.mpr ht⟩} : Finset ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w)))).card = 3 := by
  rw [Finset.card_eq_three]
  exact ⟨1, ⟨σ, mem_stab.mpr hσ⟩, ⟨t, mem_stab.mpr ht⟩,
   fun e => hσ1 (congrArg Subtype.val e).symm, fun e => ht1 (congrArg Subtype.val e).symm,
   fun e => htσ (congrArg Subtype.val e).symm, rfl⟩
 have h7 := Finset.card_le_univ
  ({1, ⟨σ, mem_stab.mpr hσ⟩, ⟨t, mem_stab.mpr ht⟩} : Finset ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w))))
 rw [h6, <- Nat.card_eq_fintype_card] at h7; omega
theorem M4Cfg.eq_one_or_eq_s_of_act_eq [Finite H] (h : Cfg.2.2 H V act x s) {w : V} (hw1 : w ≠ 1)
  (hxw : act x w = w ^ 2) (hsw : act s w = w) {t : H} (ht : act t w = w) : t = 1 ∨ t = s := by
 have h5 := ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h))
 have key : ∀ i : ℕ, i < 4 -> w ^ 2 ^ i = w -> i = 0 := by
  intro i hi e; by_contra hi0
  have hmod : 2 ^ i % 5 ≠ 1 % 5 := by
   interval_cases i <;> first | exact absurd rfl hi0 | decide
  exact hw1 (eq_one_of_pow_eq_pow_of_pow_five (h5 w) hmod (e.trans (pow_one w).symm))
 refine eq_one_or_eq_of_act_eq_of_commute_cases (M4Base.cfg (M4Cfg.toM4Base h)) (M4Cfg.pgroup h) hxw (M4Base.s_ne_one (M4Cfg.toM4Base h)) hsw ?_ ht
 intro t' ht' hcm; obtain ⟨i, hi, e | e⟩ := M4Base.mem_centralizer_cases (M4Cfg.toM4Base h) hcm
 ·left
  have h1 : act (x ^ i) w = w ^ 2 ^ i := act_pow_eq act hxw i; rw [<- e, ht'] at h1
  rw [e, key i hi h1.symm, pow_zero]
 ·right
  have h1 : act (x ^ i) w = w ^ 2 ^ i := act_pow_eq act hxw i
  have h2 : act t' w = act (x ^ i) w := by rw [e, act_mul_apply, hsw]
  rw [h2] at ht'; rw [e, key i hi (h1.symm.trans ht'), pow_zero, one_mul]
theorem M4Cfg.eq_x_or_eq_xs_of_act_eq_sq [Finite H] (h : Cfg.2.2 H V act x s) {w : V}
  (hw1 : w ≠ 1) (hxw : act x w = w ^ 2) (hsw : act s w = w) {g : H} (hg : act g w = w ^ 2) :
  g = x ∨ g = x * s := by
 have h5 := ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h))
 have h1 : act (x⁻¹ * g) w = w := by
  rw [act_mul_apply, hg, map_pow, act_inv_eq_cube_of_act_eq_sq (h5 w) hxw, <- pow_mul]
  exact pow_six_eq_self (h5 w)
 rcases M4Cfg.eq_one_or_eq_s_of_act_eq h hw1 hxw hsw h1 with e | e
 ·exact Or.inl (inv_mul_eq_one.mp e).symm
 ·exact Or.inr (inv_mul_eq_iff_eq_mul.mp e)
theorem M4Cfg.exists_eigen_neg [Finite H] (h : Cfg.2.2 H V act x s) :
  ∃ w : V, w ≠ 1 ∧ act x w = w ^ 2 ∧ act s w = w⁻¹ := by
 by_contra hno; have hinj := ModCfg.injective (M4Base.cfg (M4Cfg.toM4Base h))
 have h5 := ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h))
 have hss : ∀ v : V, act s (act s v) = v := fun v => by
  rw [<- act_mul_apply, M4Base.s_mul_s (M4Cfg.toM4Base h), act_one_apply]
 have hV2 : ∀ v : V, act x v = v ^ 2 -> act s v = v := by
  intro v hv; by_contra hne; apply hno
  refine ⟨v * (act s v)⁻¹, fun e => hne (mul_inv_eq_one.mp e).symm, ?_, ?_⟩
  ·rw [map_mul, map_inv, hv, <- act_mul_apply, <- M4Base.s_comm (M4Cfg.toM4Base h), act_mul_apply, hv, map_pow,
    mul_pow, inv_pow]
  ·rw [map_mul, map_inv, hss, mul_inv_rev, inv_inv]
 obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_inv_of_rational (ModCfg.isRational (M4Base.cfg (M4Cfg.toM4Base h))) x)
 obtain ⟨s', hs'⟩ : ∃ s' : H, s' = g * s * g⁻¹ := ⟨_, rfl⟩
 have hV3 : ∀ y : V, act x y = y ^ 3 -> act s' y = y := by
  intro y hy
  have h1 : act x (act g⁻¹ y) = (act g⁻¹ y) ^ 2 := by
   have e : x * g⁻¹ = g⁻¹ * (g * x * g⁻¹) := by group
   rw [<- act_mul_apply, e, hg, act_mul_apply, act_inv_eq_sq_of_act_eq_cube (h5 y) hy, map_pow]
  have h2 := hV2 _ h1
  rw [hs', act_mul_apply, act_mul_apply, h2, <- act_mul_apply, mul_inv_cancel, act_one_apply]
 have hs'x : s' * x = x * s' := by
  have e1 : s' * x⁻¹ = x⁻¹ * s' := by
   rw [hs', <- hg]
   calc g * s * g⁻¹ * (g * x * g⁻¹) = g * (s * x) * g⁻¹ := by group
    _ = g * (x * s) * g⁻¹ := by rw [M4Base.s_comm (M4Cfg.toM4Base h)]
    _ = g * x * g⁻¹ * (g * s * g⁻¹) := by group
  calc s' * x = x * (x⁻¹ * s') * x := by group
   _ = x * (s' * x⁻¹) * x := by rw [e1]
   _ = x * s' := by group
 have hs'2 : s' * s' = 1 := by
  rw [hs', <- pow_two, conj_pow, M4Base.hs2 (M4Cfg.toM4Base h), mul_one, mul_inv_cancel]
 have hs'1 : s' ≠ 1 := fun e => M4Base.s_ne_one (M4Cfg.toM4Base h) (conj_eq_one_iff.mp (hs'.symm.trans e))
 have hdec : ∀ v : V, ∃ p q : V, act x p = p ^ 2 ∧ act x q = q ^ 3 ∧ v = p * q := fun v =>
  exists_two_three_decomposition h5 (e := act x) (M4Cfg.act_act h) v
 obtain ⟨i, hi, e | e⟩ := M4Base.mem_centralizer_cases (M4Cfg.toM4Base h) hs'x
 ·rw [e, <- pow_add] at hs'2
  interval_cases i
  ·exact hs'1 (by rw [e, pow_zero])
  ·exact M4Base.sq_ne_one (M4Cfg.toM4Base h) hs'2
  ·apply M4Base.hsx (M4Cfg.toM4Base h)
   have h1 : s = x ^ 2 := by
    have h2 : g * s * g⁻¹ = x ^ 2 := hs'.symm.trans e
    calc s = g⁻¹ * (g * s * g⁻¹) * g := by group
     _ = g⁻¹ * (x ^ 2 * g) := by rw [h2, mul_assoc]
     _ = x ^ 2 := by rw [<- M4Cfg.sq_central h g, inv_mul_cancel_left]
   rw [h1]; exact Subgroup.npow_mem_zpowers x 2
  ·exact M4Base.sq_ne_one (M4Cfg.toM4Base h) ((M4Base.pow_eq (M4Cfg.toM4Base h) (show 2 ≡ 3 + 3 [MOD 4] by decide)).trans hs'2)
 ·rw [e, M4Base.pow_mul_s_sq (M4Cfg.toM4Base h), <- pow_add] at hs'2
  interval_cases i
  ·rw [pow_zero, one_mul] at e
   apply M4Base.s_ne_one (M4Cfg.toM4Base h); apply hinj; apply MulEquiv.ext; intro v
   obtain ⟨p, q, hp, hq, rfl⟩ := hdec v
   rw [map_one, MulAut.one_apply, map_mul, hV2 p hp, <- e, hV3 q hq]
  ·exact M4Base.sq_ne_one (M4Cfg.toM4Base h) hs'2
  ·have hV3' : ∀ y : V, act x y = y ^ 3 -> act s y = y⁻¹ := by
    intro y hy; have h1 := hV3 y hy; rw [e, act_mul_apply, M4Cfg.act_sq h] at h1
    exact inv_eq_iff_eq_inv.mp h1
   have hsc : ∀ v : V, act (x * s) v = v ^ 2 := by
    intro v; obtain ⟨p, q, hp, hq, rfl⟩ := hdec v
    rw [act_mul_apply, map_mul, hV2 p hp, hV3' q hq, map_mul, hp, map_inv, hq, mul_pow]; congr 1
    exact inv_eq_of_mul_eq_one_right (by rw [<- pow_add]; exact h5 q)
   have hcen : ∀ k : H, k * (x * s) = (x * s) * k := by
    intro k; apply hinj; apply MulEquiv.ext; intro v
    rw [act_mul_apply act k, act_mul_apply act (x * s) k, hsc, hsc, map_pow]
   rcases M4Cfg.eq_one_or_eq_sq_of_central h hcen with e1 | e1
   ·apply M4Base.hsx (M4Cfg.toM4Base h)
    rw [eq_inv_of_mul_eq_one_right e1]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers x)
   ·apply M4Base.hsx (M4Cfg.toM4Base h)
    have h1 : s = x := by
     have h2 : x * s = x * x := by rw [e1, pow_two]
     exact mul_left_cancel h2
    rw [h1]; exact Subgroup.mem_zpowers x
  ·exact M4Base.sq_ne_one (M4Cfg.toM4Base h) ((M4Base.pow_eq (M4Cfg.toM4Base h) (show 2 ≡ 3 + 3 [MOD 4] by decide)).trans hs'2)
theorem M4Cfg.exists_eigen_pos [Finite H] (h : Cfg.2.2 H V act x s) :
  ∃ w : V, w ≠ 1 ∧ act x w = w ^ 2 ∧ act s w = w := by
 obtain ⟨w, hw1, hxw, hsw⟩ := M4Cfg.exists_eigen_neg (M4Cfg.swap h); refine ⟨w, hw1, hxw, ?_⟩
 rw [act_mul_apply, M4Cfg.act_sq h] at hsw; exact inv_injective hsw
theorem M4Cfg.exists_joint_eigenvectors [Finite H] (h : Cfg.2.2 H V act x s) :
  ∃ w₁ w₂ y₁ y₂ : V, w₁ ≠ 1 ∧ w₂ ≠ 1 ∧ y₁ ≠ 1 ∧ y₂ ≠ 1 ∧
   act x w₁ = w₁ ^ 2 ∧ act s w₁ = w₁ ∧ act x w₂ = w₂ ^ 2 ∧ act s w₂ = w₂⁻¹ ∧
   act x y₁ = y₁ ^ 3 ∧ act s y₁ = y₁ ∧ act x y₂ = y₂ ^ 3 ∧ act s y₂ = y₂⁻¹ := by
 have h5 := ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h))
 obtain ⟨w₁, hw₁, hxw₁, hsw₁⟩ := M4Cfg.exists_eigen_pos h
 obtain ⟨w₂, hw₂, hxw₂, hsw₂⟩ := M4Cfg.exists_eigen_neg h
 obtain ⟨y₁, hy₁, hxy₁, hsy₁⟩ := M4Cfg.exists_eigen_pos (M4Cfg.inv h)
 obtain ⟨y₂, hy₂, hxy₂, hsy₂⟩ := M4Cfg.exists_eigen_neg (M4Cfg.inv h)
 exact ⟨w₁, w₂, y₁, y₂, hw₁, hw₂, hy₁, hy₂, hxw₁, hsw₁, hxw₂, hsw₂,
  act_eq_cube_of_act_inv_eq_sq (h5 y₁) hxy₁, hsy₁,
  act_eq_cube_of_act_inv_eq_sq (h5 y₂) hxy₂, hsy₂⟩
theorem card_lt_card_sq_of_modCfg [Finite H] [Finite V] {u : H} (hcfg : Cfg.1 H V act u)
  (hH : IsPGroup 2 H) : 256 * Nat.card V < 121 * Nat.card H ^ 2 := by
 classical
 let : Fintype H := Fintype.ofFinite H; let : Fintype V := Fintype.ofFinite V
 have h5 := ModCfg.pow_five hcfg; have hr := ModCfg.isRational hcfg; have hcfg' := hcfg
 obtain ⟨-, -, -, -, hnt, -, -, -, -, -, -, hT3⟩ := ModCfg.out hcfg'
 have hT3' := hT3 H (MonoidHom.id H) Function.surjective_id
 have hK : ∀ g : H, Nat.card (((act g).toMonoidHom.eqLocus (powMonoidHom 2))) * Nat.card (((act g).toMonoidHom.eqLocus (powMonoidHom 2))) ≤ Nat.card V := by
  intro g
  have hcop : (3 : ℕ).Coprime (orderOf g) := by
   obtain ⟨k, hk⟩ := hH g
   exact (Nat.Coprime.pow_right k (by decide : Nat.Coprime 3 2)).coprime_dvd_right
    (orderOf_dvd_of_pow_eq_one hk)
  obtain ⟨c, hc⟩ := isConj_iff.mp (hr g 3 hcop)
  have h1 : Nat.card (((act g).toMonoidHom.eqLocus (powMonoidHom 2))) ≤ Nat.card (((act g).toMonoidHom.eqLocus (powMonoidHom 3))) := by
   refine Nat.card_le_card_of_injective
    (fun v => (⟨act c⁻¹ (v : V), ?_⟩ : ((act g).toMonoidHom.eqLocus (powMonoidHom 3)))) ?_
   ·have hv : act g (v : V) = (v : V) ^ 2 := v.2
    have e : g * c⁻¹ = c⁻¹ * (c * g * c⁻¹) := by group
    change act g (act c⁻¹ (v : V)) = (act c⁻¹ (v : V)) ^ 3
    rw [<- act_mul_apply, e, hc, act_mul_apply, act_pow_eq act hv 3, map_pow]
    exact pow_eq_pow_of_mod_five (h5 _) (by decide)
   ·intro a b hab
    exact Subtype.ext ((act c⁻¹).injective (congrArg Subtype.val hab))
  have h2 : Nat.card (((act g).toMonoidHom.eqLocus (powMonoidHom 2))) * Nat.card (((act g).toMonoidHom.eqLocus (powMonoidHom 3))) ≤ Nat.card V := by
   rw [<- Nat.card_prod]
   refine Nat.card_le_card_of_injective
    (fun p : ((act g).toMonoidHom.eqLocus (powMonoidHom 2)) × ((act g).toMonoidHom.eqLocus (powMonoidHom 3)) => (p.1 : V) * (p.2 : V)) ?_
   rintro ⟨a, b⟩ ⟨a', b'⟩ hab
   obtain ⟨e1, e2⟩ := eq_of_mul_eq_mul_of_disjoint (((act g).toMonoidHom.eqLocus (powMonoidHom 2))) (((act g).toMonoidHom.eqLocus (powMonoidHom 3)))
    (fun v hv2 hv3 => eq_one_of_pow_eq_pow_of_pow_five (h5 v) (m := 2) (n := 3) (by decide)
     (hv2.symm.trans hv3)) a.2 a'.2 b.2 b'.2 hab
   exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
  exact (Nat.mul_le_mul_left _ h1).trans h2
 obtain ⟨r, hrdef⟩ : ∃ r : ℕ, r = Nat.sqrt (Nat.card V) := ⟨_, rfl⟩
 have hV5 : 5 ≤ Nat.card V := by
  have : Nontrivial V := hnt; obtain ⟨v, hv⟩ := exists_ne (1 : V)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ho : orderOf v = 5 := orderOf_eq_prime (h5 v) hv
  exact ho ▸ Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard v)
 have hr2 : 2 ≤ r := by
  rw [hrdef]; exact Nat.le_sqrt.mpr (by omega)
 have hlt : Nat.card V < (r + 1) * (r + 1) := by
  rw [hrdef]; exact Nat.sqrt_lt.mp (Nat.lt_succ_self _)
 have hcov : (Finset.univ.filter fun v : V => v ≠ 1) ⊆
   (Finset.univ.filter fun g : H => ∃ v : V, v ≠ 1 ∧ act g v = v ^ 2).biUnion
    fun g => (Finset.univ.filter fun v : V => v ∈ ((act g).toMonoidHom.eqLocus (powMonoidHom 2))).erase 1 := by
  intro v hv; have hv1 : v ≠ 1 := (Finset.mem_filter.mp hv).2
  obtain ⟨g, hg⟩ := ModCfg.exists_act_eq_pow hcfg v (l := 2) (by decide)
  exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv1, hg⟩,
   Finset.mem_erase.mpr ⟨hv1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩⟩
 have hpiece : ∀ g ∈ (Finset.univ.filter fun g : H => ∃ v : V, v ≠ 1 ∧ act g v = v ^ 2),
   ((Finset.univ.filter fun v : V => v ∈ ((act g).toMonoidHom.eqLocus (powMonoidHom 2))).erase 1).card ≤ r - 1 := by
  intro g _; let : Fintype (((act g).toMonoidHom.eqLocus (powMonoidHom 2))) := Fintype.ofFinite _
  rw [Finset.card_erase_of_mem
   (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (((act g).toMonoidHom.eqLocus (powMonoidHom 2))).one_mem⟩)]
  have h1 : Nat.card (((act g).toMonoidHom.eqLocus (powMonoidHom 2))) =
    (Finset.univ.filter fun v : V => v ∈ ((act g).toMonoidHom.eqLocus (powMonoidHom 2))).card := by
   rw [Nat.card_eq_fintype_card]
   exact Fintype.card_of_subtype _ (fun v => ⟨fun hv => (Finset.mem_filter.mp hv).2,
    fun hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩)
  rw [<- h1]
  have h2 : Nat.card (((act g).toMonoidHom.eqLocus (powMonoidHom 2))) ≤ r := by
   rw [hrdef]; exact Nat.le_sqrt.mpr (hK g)
  exact Nat.sub_le_sub_right h2 1
 have hc1 : (Finset.univ.filter fun v : V => v ≠ 1).card = Nat.card V - 1 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
   Nat.card_eq_fintype_card]
 have h1 : Nat.card V - 1 ≤
   (Finset.univ.filter fun g : H => ∃ v : V, v ≠ 1 ∧ act g v = v ^ 2).card * (r - 1) := by
  rw [<- hc1]
  exact (Finset.card_le_card hcov).trans (Finset.card_biUnion_le_card_mul _ _ _ hpiece)
 have hD4 : (Finset.univ.filter fun g : H => ∃ v : V, v ≠ 1 ∧ act g v = v ^ 2).card ≤
   Nat.card {g : H // 4 ∣ orderOf g} := by
  have h2 : Nat.card {g : H // 4 ∣ orderOf g} =
    (Finset.univ.filter fun g : H => 4 ∣ orderOf g).card := by
   rw [Nat.card_eq_fintype_card]
   exact Fintype.card_of_subtype _ (fun v => ⟨fun hv => (Finset.mem_filter.mp hv).2,
    fun hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩)
  rw [h2]; apply Finset.card_le_card; intro g hg
  obtain ⟨v, hv1, hgv⟩ := (Finset.mem_filter.mp hg).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
   four_dvd_orderOf_of_act_eq_sq act (h5 v) hv1 hgv⟩
 obtain ⟨d, hd⟩ : ∃ d : ℕ,
   d = (Finset.univ.filter fun g : H => ∃ v : V, v ≠ 1 ∧ act g v = v ^ 2).card := ⟨_, rfl⟩
 rw [<- hd] at h1 hD4
 have hDr : r + 1 ≤ d := by
  by_contra hcon; have hdr : d ≤ r := by omega
  obtain ⟨a, ha⟩ : ∃ a : ℕ, r = a + 1 := ⟨r - 1, by omega⟩
  have hrr : r * r ≤ Nat.card V := by
   rw [hrdef]; exact Nat.sqrt_le (Nat.card V)
  rw [ha] at hrr hdr h1; rw [Nat.add_sub_cancel] at h1
  have h2 : d * a ≤ (a + 1) * a := Nat.mul_le_mul_right a hdr
  have h3 : Nat.card V ≤ d * a + 1 := Nat.sub_le_iff_le_add.mp h1; nlinarith
 have h16 : 16 * d < 11 * Nat.card H := lt_of_le_of_lt (Nat.mul_le_mul_left 16 hD4) hT3'
 calc 256 * Nat.card V < 256 * ((r + 1) * (r + 1)) := Nat.mul_lt_mul_of_pos_left hlt (by norm_num)
  _ ≤ 256 * (d * d) := Nat.mul_le_mul_left 256 (Nat.mul_le_mul hDr hDr)
  _ = (16 * d) * (16 * d) := by ring
  _ < (11 * Nat.card H) * (11 * Nat.card H) := Nat.mul_self_lt_mul_self h16
  _ = 121 * Nat.card H ^ 2 := by ring
theorem M4Base.sq_inv (h : Cfg.2.1 H V act x s) : (x ^ 2)⁻¹ = x ^ 2 :=
 inv_eq_of_mul_eq_one_left (M4Base.sq_mul_sq h)
theorem eq_zero_of_pow_two_pow_eq_self {V : Type*} [CommGroup V] {w : V} (h5 : w ^ 5 = 1)
  (hw1 : w ≠ 1) {i : ℕ} (hi : i < 4) (e : w ^ 2 ^ i = w) : i = 0 := by
 by_contra hi0
 have hmod : 2 ^ i % 5 ≠ 1 % 5 := by
  interval_cases i <;> first | exact absurd rfl hi0 | decide
 exact hw1 (eq_one_of_pow_eq_pow_of_pow_five h5 hmod (e.trans (pow_one w).symm))
theorem act_conj_eq_pow (act : H →* MulAut V) {g k : H} {v : V} {n : ℕ} (hv : act g v = v ^ n) :
  act (k * g * k⁻¹) (act k v) = (act k v) ^ n := by
 rw [act_conj_apply, hv, map_pow]
theorem act_mem_eigen_of_conj (act : H →* MulAut V) {f f' g : H} {n : ℕ} {v : V}
  (hc : g * f * g⁻¹ = f') (hv : v ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom n))) : act g v ∈ ((act f').toMonoidHom.eqLocus (powMonoidHom n)) := by
 rw [<- hc]; exact act_conj_eq_pow act hv
theorem ModCfg.exists_act_eq_of_act_eq_sq {u : H} (hcfg : Cfg.1 H V act u) {g : H} {u₁ u₂ : V}
  (hg : act g u₁ = u₂ ^ 2) : ∃ k : H, act k u₁ = u₂ := by
 obtain ⟨g₃, hg₃⟩ := ModCfg.exists_act_eq_pow hcfg u₁ (l := 3) (by decide)
 refine ⟨g * g₃, ?_⟩; rw [act_mul_apply, hg₃, map_pow, hg, <- pow_mul]
 exact pow_six_eq_self (ModCfg.pow_five hcfg u₂)
theorem ModCfg.exists_double_blocks {u : H} (hcfg : Cfg.1 H V act u) (P : H -> Prop)
  (U₁ U₂ : Subgroup V) (hd : ∀ v ∈ U₁, v ∈ U₂ -> v = 1)
  (hin : ∀ g : H, P g -> (∀ v ∈ U₁, act g v ∈ U₁) ∧ (∀ v ∈ U₂, act g v ∈ U₂))
  (hout : ∀ g : H, ¬ P g -> (∀ v ∈ U₁, act g v ∈ U₂) ∧ (∀ v ∈ U₂, act g v ∈ U₁))
  {u₁ u₂ : V} (h₁ : u₁ ∈ U₁) (h₂ : u₂ ∈ U₂) :
  (∃ g : H, P g ∧ act g u₁ = u₁ ^ 2 ∧ act g u₂ = u₂ ^ 2) ∨
  (∃ g : H, ¬ P g ∧ act g u₁ = u₂ ^ 2 ∧ act g u₂ = u₁ ^ 2) := by
 obtain ⟨g, hg⟩ := ModCfg.exists_act_eq_pow hcfg (u₁ * u₂) (l := 2) (by decide)
 rw [map_mul, mul_pow] at hg; by_cases hP : P g
 ·left
  obtain ⟨e1, e2⟩ := eq_of_mul_eq_mul_of_disjoint U₁ U₂ hd ((hin g hP).1 _ h₁)
   (U₁.pow_mem h₁ 2) ((hin g hP).2 _ h₂) (U₂.pow_mem h₂ 2) hg
  exact ⟨g, hP, e1, e2⟩
 ·right
  have hg' : act g u₂ * act g u₁ = u₁ ^ 2 * u₂ ^ 2 := by
   rw [mul_comm]; exact hg
  obtain ⟨e1, e2⟩ := eq_of_mul_eq_mul_of_disjoint U₁ U₂ hd ((hout g hP).2 _ h₂)
   (U₁.pow_mem h₁ 2) ((hout g hP).1 _ h₁) (U₂.pow_mem h₂ 2) hg'
  exact ⟨g, hP, e2, e1⟩
theorem M4Cfg.eq_one_of_mem_eigen_s [Finite H] (h : Cfg.2.2 H V act x s) {v : V}
  (hv1 : v ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 1))) (hv2 : v ∈ ((act (x ^ 2 * s)).toMonoidHom.eqLocus (powMonoidHom 1))) : v = 1 := by
 have e1 : act s v = v := hv1.trans (pow_one v)
 have e2 : act (x ^ 2 * s) v = v := hv2.trans (pow_one v)
 rw [act_mul_apply, e1, M4Cfg.act_sq h] at e2
 exact eq_one_of_inv_eq_self_of_pow_five (ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h)) v) e2
theorem M4Cfg.generic [Finite H] (h : Cfg.2.2 H V act x s) {w₁ w₂ : V} (hw₁ : w₁ ≠ 1)
  (hw₂ : w₂ ≠ 1) (hxw₁ : act x w₁ = w₁ ^ 2) (hsw₁ : act s w₁ = w₁) (hxw₂ : act x w₂ = w₂ ^ 2)
  (hsw₂ : act s w₂ = w₂⁻¹) :
  (∀ t : H, act t (w₁ * w₂) = w₁ * w₂ -> t = 1) ∧
  (∀ g : H, act g (w₁ * w₂) = (w₁ * w₂) ^ 2 -> g = x) := by
 have h5 := ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h))
 have hxw : act x (w₁ * w₂) = (w₁ * w₂) ^ 2 := by rw [map_mul, hxw₁, hxw₂, mul_pow]
 have hA : w₁ ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) := hsw₁.trans (pow_one w₁).symm
 have hB : w₂ ∈ ((act (x ^ 2 * s)).toMonoidHom.eqLocus (powMonoidHom 1)) := by
  change act (x ^ 2 * s) w₂ = w₂ ^ 1; rw [act_mul_apply, hsw₂, M4Cfg.act_sq h, inv_inv, pow_one]
 have hBi : w₂⁻¹ ∈ ((act (x ^ 2 * s)).toMonoidHom.eqLocus (powMonoidHom 1)) := Subgroup.inv_mem _ hB
 have hbot : (Subgroup.comap act (MulAction.stabilizer (MulAut _) (w₁ * w₂))) ⊓ Subgroup.centralizer ({x} : Set H) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; rintro t ⟨ht, htc⟩
  have ht' : act t (w₁ * w₂) = w₁ * w₂ := mem_stab.mp ht
  obtain ⟨i, hi, e | e⟩ := M4Base.mem_centralizer_cases (M4Cfg.toM4Base h) (Subgroup.mem_centralizer_singleton_iff.mp htc)
  ·rw [e, map_mul, act_pow_eq act hxw₁ i, act_pow_eq act hxw₂ i] at ht'
   obtain ⟨e1, -⟩ := eq_of_mul_eq_mul_of_disjoint _ _
    (fun v hv1 hv2 => M4Cfg.eq_one_of_mem_eigen_s h hv1 hv2) (Subgroup.pow_mem _ hA _) hA
    (Subgroup.pow_mem _ hB _) hB ht'
   rw [e, eq_zero_of_pow_two_pow_eq_self (h5 w₁) hw₁ hi e1, pow_zero]
  ·exfalso
   have hxw₂' : act x w₂⁻¹ = w₂⁻¹ ^ 2 := by rw [map_inv, hxw₂, inv_pow]
   rw [e, act_mul_apply, map_mul, hsw₁, hsw₂, map_mul, act_pow_eq act hxw₁ i,
    act_pow_eq act hxw₂' i] at ht'
   obtain ⟨e1, e2⟩ := eq_of_mul_eq_mul_of_disjoint _ _
    (fun v hv1 hv2 => M4Cfg.eq_one_of_mem_eigen_s h hv1 hv2) (Subgroup.pow_mem _ hA _) hA
    (Subgroup.pow_mem _ hBi _) hB ht'
   rw [eq_zero_of_pow_two_pow_eq_self (h5 w₁) hw₁ hi e1, pow_zero, pow_one] at e2
   exact hw₂ (eq_one_of_inv_eq_self_of_pow_five (h5 w₂) e2)
 have hstab := stab_eq_bot_of_centralizer_inf_eq_bot (M4Base.cfg (M4Cfg.toM4Base h)) ⟨2, M4Base.hx (M4Cfg.toM4Base h)⟩ hxw hbot
 have hfix : ∀ t : H, act t (w₁ * w₂) = w₁ * w₂ -> t = 1 := by
  intro t ht
  have hm : t ∈ (Subgroup.comap act (MulAction.stabilizer (MulAut _) (w₁ * w₂))) := mem_stab.mpr ht
  rw [hstab] at hm; exact Subgroup.mem_bot.mp hm
 refine ⟨hfix, fun g hg => ?_⟩
 have h1 : act (x⁻¹ * g) (w₁ * w₂) = w₁ * w₂ := by
  rw [act_mul_apply, hg, map_pow, act_inv_eq_cube_of_act_eq_sq (h5 _) hxw, <- pow_mul]
  exact pow_six_eq_self (h5 _)
 exact (inv_mul_eq_one.mp (hfix _ h1)).symm
theorem M4Cfg.exists_normal_four_cases [Finite H] (h : Cfg.2.2 H V act x s) :
  (∀ g : H, g * s * g⁻¹ = s ∨ g * s * g⁻¹ = x ^ 2 * s) ∨
  (∀ g : H, g * (x * s) * g⁻¹ = x * s ∨ g * (x * s) * g⁻¹ = (x * s)⁻¹) ∨
  (∀ g : H, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹) ∨
  (∃ f : H, f ^ 2 = 1 ∧ x * f * x⁻¹ = f * x ^ 2 ∧
   ∀ g : H, g * f * g⁻¹ = f ∨ g * f * g⁻¹ = f * x ^ 2) ∨
  (∃ f : H, f ^ 2 = x ^ 2 ∧ x * f * x⁻¹ = f⁻¹ ∧
   (∀ g : H, g * f * g⁻¹ = f ∨ g * f * g⁻¹ = f⁻¹) ∧
   ∀ e : H, e ^ 2 = 1 -> (∀ g : H, g * e * g⁻¹ = e ∨ g * e * g⁻¹ = e * x ^ 2) →
    e = 1 ∨ e = x ^ 2) := by
 have hzc := M4Cfg.sq_central h; have hzz := M4Base.sq_mul_sq (M4Cfg.toM4Base h)
 have hPmul : ∀ a b : H, (∀ g : H, g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * x ^ 2) →
   (∀ g : H, g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * x ^ 2) →
   ∀ g : H, g * (a * b) * g⁻¹ = a * b ∨ g * (a * b) * g⁻¹ = a * b * x ^ 2 := by
  intro a b ha hb g; have e : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
  rw [e]; rcases ha g with e1 | e1 <;> rcases hb g with e2 | e2 <;> rw [e1, e2]
  ·exact Or.inl rfl
  ·exact Or.inr (mul_assoc _ _ _).symm
  ·right
   rw [mul_assoc, <- hzc b, <- mul_assoc]
  ·left
   calc a * x ^ 2 * (b * x ^ 2) = a * (x ^ 2 * b) * x ^ 2 := by simp only [mul_assoc]
    _ = a * (b * x ^ 2) * x ^ 2 := by rw [hzc b]
    _ = a * b * (x ^ 2 * x ^ 2) := by simp only [mul_assoc]
    _ = a * b := by rw [hzz, mul_one]
 have hPinv : ∀ a : H, (∀ g : H, g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * x ^ 2) →
   ∀ g : H, g * a⁻¹ * g⁻¹ = a⁻¹ ∨ g * a⁻¹ * g⁻¹ = a⁻¹ * x ^ 2 := by
  intro a ha g; have e : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
  rw [e]; rcases ha g with e1 | e1 <;> rw [e1]
  ·exact Or.inl rfl
  ·right
   rw [mul_inv_rev, M4Base.sq_inv (M4Cfg.toM4Base h), <- hzc a⁻¹]
 have hPz : ∀ g : H, g * x ^ 2 * g⁻¹ = x ^ 2 ∨ g * x ^ 2 * g⁻¹ = x ^ 2 * x ^ 2 := fun g =>
  Or.inl (by rw [hzc g, mul_inv_cancel_right])
 have hcase1 : ∀ t : H, (∀ g : H, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t * x ^ 2) →
   t * x = x * t -> t ≠ 1 -> t ≠ x ^ 2 →
   (∀ g : H, g * s * g⁻¹ = s ∨ g * s * g⁻¹ = x ^ 2 * s) ∨
   (∀ g : H, g * (x * s) * g⁻¹ = x * s ∨ g * (x * s) * g⁻¹ = (x * s)⁻¹) ∨
   (∀ g : H, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹) := by
  intro t hP htx ht1 htz
  have hX0c : (∀ g : H, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * x ^ 2) →
    ∀ g : H, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹ := fun hx g => by
   rw [M4Cfg.x_inv h]; exact hx g
  have hX0a : (∀ g : H, g * s * g⁻¹ = s ∨ g * s * g⁻¹ = s * x ^ 2) →
    ∀ g : H, g * s * g⁻¹ = s ∨ g * s * g⁻¹ = x ^ 2 * s := fun hs g => by
   rw [<- hzc s]; exact hs g
  have hxsinv : (x * s)⁻¹ = x * s * x ^ 2 := by
   apply inv_eq_of_mul_eq_one_right; have e := M4Base.pow_mul_s_sq (M4Cfg.toM4Base h) 1
   rw [pow_one] at e; rw [<- mul_assoc, e, <- pow_two, hzz]
  have hX0b : (∀ g : H, g * (x * s) * g⁻¹ = x * s ∨ g * (x * s) * g⁻¹ = x * s * x ^ 2) →
    ∀ g : H, g * (x * s) * g⁻¹ = x * s ∨ g * (x * s) * g⁻¹ = (x * s)⁻¹ := fun hxs g => by
   rw [hxsinv]; exact hxs g
  obtain ⟨i, hi, e | e⟩ := M4Base.mem_centralizer_cases (M4Cfg.toM4Base h) htx
  ·rw [e] at hP ht1 htz
   interval_cases i
   ·exact absurd (pow_zero x) ht1
   ·rw [pow_one] at hP
    exact Or.inr (Or.inr (hX0c hP))
   ·exact absurd rfl htz
   ·have e3 : x ^ 3 = x⁻¹ := by rw [M4Cfg.x_inv h, <- pow_succ']
    rw [e3] at hP; have hP' := hPinv _ hP; rw [inv_inv] at hP'; exact Or.inr (Or.inr (hX0c hP'))
  ·rw [e] at hP
   interval_cases i
   ·rw [pow_zero, one_mul] at hP
    exact Or.inl (hX0a hP)
   ·rw [pow_one] at hP
    exact Or.inr (Or.inl (hX0b hP))
   ·have hP' := hPmul _ _ hPz hP
    rw [<- mul_assoc, hzz, one_mul] at hP'; exact Or.inl (hX0a hP')
   ·have hP' := hPmul _ _ hPz hP
    rw [<- mul_assoc, <- pow_add, M4Base.pow_eq (M4Cfg.toM4Base h) (show 2 + 3 ≡ 1 [MOD 4] by decide), pow_one] at hP'
    exact Or.inr (Or.inl (hX0b hP'))
 by_cases hex : ∃ t : H, (∀ g : H, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t * x ^ 2) ∧
   t * x = x * t ∧ t ≠ 1 ∧ t ≠ x ^ 2
 ·obtain ⟨t, hP, htx, ht1, htz⟩ := hex
  rcases hcase1 t hP htx ht1 htz with h1 | h1 | h1
  ·exact Or.inl h1
  ·exact Or.inr (Or.inl h1)
  ·exact Or.inr (Or.inr (Or.inl h1))
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hlt : Subgroup.center H < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  have hxc : x ∈ Subgroup.center H := htop ▸ Subgroup.mem_top x
  rcases M4Cfg.eq_one_or_eq_sq_of_central h (fun g => Subgroup.mem_center_iff.mp hxc g) with e | e
  ·exact M4Base.sq_ne_one (M4Cfg.toM4Base h) (by rw [e, one_pow])
  ·have h1 : x * 1 = x * x := by rw [mul_one, <- pow_two, <- e]
   exact M4Base.sq_ne_one (M4Cfg.toM4Base h) (by rw [<- mul_left_cancel h1, one_pow])
 obtain ⟨f, -, hfnc, hfQ⟩ := exists_mem_not_mem_commutator_mem_of_normal_lt (M4Cfg.pgroup h) hlt
 have hPf : ∀ g : H, g * f * g⁻¹ = f ∨ g * f * g⁻¹ = f * x ^ 2 := by
  intro g
  rcases M4Cfg.eq_one_or_eq_sq_of_central h (fun k => Subgroup.mem_center_iff.mp (hfQ g) k) with e | e
  ·exact Or.inl (mul_inv_eq_one.mp e)
  ·right
   rw [hzc f]; exact mul_inv_eq_iff_eq_mul.mp e
 have hf1 : f ≠ 1 := fun e => hfnc (e ▸ Subgroup.one_mem _)
 have hfz : f ≠ x ^ 2 := fun e => hfnc (Subgroup.mem_center_iff.mpr (e ▸ hzc))
 have hxf : x * f * x⁻¹ = f * x ^ 2 := by
  rcases hPf x with e | e
  ·exact absurd ⟨f, hPf, (mul_inv_eq_iff_eq_mul.mp e).symm, hf1, hfz⟩ hex
  ·exact e
 have hffc : ∀ g : H, g * (f * f) = (f * f) * g := by
  intro g; have e : g * (f * f) * g⁻¹ = (g * f * g⁻¹) * (g * f * g⁻¹) := by group
  apply mul_inv_eq_iff_eq_mul.mp; rw [e]; rcases hPf g with e1 | e1 <;> rw [e1]
  calc f * x ^ 2 * (f * x ^ 2) = f * (x ^ 2 * f) * x ^ 2 := by simp only [mul_assoc]
   _ = f * (f * x ^ 2) * x ^ 2 := by rw [hzc f]
   _ = f * f * (x ^ 2 * x ^ 2) := by simp only [mul_assoc]
   _ = f * f := by rw [hzz, mul_one]
 rcases M4Cfg.eq_one_or_eq_sq_of_central h hffc with e | e
 ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f, by rw [pow_two]; exact e, hxf, hPf⟩)))
 ·have hfinv : f⁻¹ = f * x ^ 2 :=
   inv_eq_of_mul_eq_one_right (by rw [<- mul_assoc, e, hzz])
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨f, by rw [pow_two]; exact e, by rw [hfinv]; exact hxf,
   fun g => by rw [hfinv]; exact hPf g, ?_⟩)))
  intro e' he'2 hPe'; by_contra hne; have he'1 : e' ≠ 1 := fun e1 => hne (Or.inl e1)
  have he'z : e' ≠ x ^ 2 := fun e1 => hne (Or.inr e1)
  have hxe' : x * e' * x⁻¹ = e' * x ^ 2 := by
   rcases hPe' x with e1 | e1
   ·exact absurd ⟨e', hPe', (mul_inv_eq_iff_eq_mul.mp e1).symm, he'1, he'z⟩ hex
   ·exact e1
  have htx : (f⁻¹ * e') * x = x * (f⁻¹ * e') := by
   have e1 : x * (f⁻¹ * e') * x⁻¹ = (x * f * x⁻¹)⁻¹ * (x * e' * x⁻¹) := by group
   rw [hxf, hxe', mul_inv_rev, M4Base.sq_inv (M4Cfg.toM4Base h)] at e1
   have e2 : x * (f⁻¹ * e') * x⁻¹ = f⁻¹ * e' := by
    rw [e1]
    calc x ^ 2 * f⁻¹ * (e' * x ^ 2) = x ^ 2 * (f⁻¹ * e') * x ^ 2 := by simp only [mul_assoc]
     _ = f⁻¹ * e' * (x ^ 2 * x ^ 2) := by rw [<- hzc (f⁻¹ * e'), mul_assoc]
     _ = f⁻¹ * e' := by rw [hzz, mul_one]
   exact (mul_inv_eq_iff_eq_mul.mp e2).symm
  have hcl : f⁻¹ * e' = 1 ∨ f⁻¹ * e' = x ^ 2 := by
   by_contra hcon
   exact hex ⟨f⁻¹ * e', hPmul _ _ (hPinv _ hPf) hPe', htx, fun e1 => hcon (Or.inl e1),
    fun e1 => hcon (Or.inr e1)⟩
  have he'sq : e' * e' = x ^ 2 := by
   rcases hcl with e1 | e1
   ·rw [<- inv_mul_eq_one.mp e1]
    exact e
   ·have e2 : e' = f * x ^ 2 := inv_mul_eq_iff_eq_mul.mp e1
    rw [e2]
    calc f * x ^ 2 * (f * x ^ 2) = f * (x ^ 2 * f) * x ^ 2 := by simp only [mul_assoc]
     _ = f * (f * x ^ 2) * x ^ 2 := by rw [hzc f]
     _ = f * f * (x ^ 2 * x ^ 2) := by simp only [mul_assoc]
     _ = x ^ 2 := by rw [hzz, mul_one, e]
  rw [pow_two, he'sq] at he'2; exact M4Base.sq_ne_one (M4Cfg.toM4Base h) he'2
theorem M4Cfg.blocks_mul_sq [Finite H] (h : Cfg.2.2 H V act x s) {f : H}
  (hn : ∀ g : H, g * f * g⁻¹ = f ∨ g * f * g⁻¹ = f * x ^ 2) :
  (∀ v ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom 1)), v ∈ ((act (f * x ^ 2)).toMonoidHom.eqLocus (powMonoidHom 1)) -> v = 1) ∧
  (∀ g : H, g * f * g⁻¹ = f -> (∀ v ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom 1)), act g v ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom 1))) ∧
   (∀ v ∈ ((act (f * x ^ 2)).toMonoidHom.eqLocus (powMonoidHom 1)), act g v ∈ ((act (f * x ^ 2)).toMonoidHom.eqLocus (powMonoidHom 1)))) ∧
  (∀ g : H, ¬ g * f * g⁻¹ = f →
   (∀ v ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom 1)), act g v ∈ ((act (f * x ^ 2)).toMonoidHom.eqLocus (powMonoidHom 1))) ∧
   (∀ v ∈ ((act (f * x ^ 2)).toMonoidHom.eqLocus (powMonoidHom 1)), act g v ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom 1)))) := by
 have hzc := M4Cfg.sq_central h
 have hc : ∀ g : H, g * (f * x ^ 2) * g⁻¹ = g * f * g⁻¹ * x ^ 2 := by
  intro g
  calc g * (f * x ^ 2) * g⁻¹ = g * f * (x ^ 2 * g⁻¹) := by simp only [mul_assoc]
   _ = g * f * (g⁻¹ * x ^ 2) := by rw [hzc g⁻¹]
   _ = g * f * g⁻¹ * x ^ 2 := by simp only [mul_assoc]
 refine ⟨?_, ?_, ?_⟩
 ·intro v hv1 hv2
  have e1 : act f v = v := hv1.trans (pow_one v)
  have e2 : act (f * x ^ 2) v = v := hv2.trans (pow_one v)
  rw [act_mul_apply, M4Cfg.act_sq h, map_inv, e1] at e2
  exact eq_one_of_inv_eq_self_of_pow_five (ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h)) v) e2
 ·intro g hP
  exact ⟨fun v hv => act_mem_eigen_of_conj act hP hv,
   fun v hv => act_mem_eigen_of_conj act (by rw [hc, hP]) hv⟩
 ·intro g hP
  have e : g * f * g⁻¹ = f * x ^ 2 := (hn g).resolve_left hP
  exact ⟨fun v hv => act_mem_eigen_of_conj act e hv,
   fun v hv => act_mem_eigen_of_conj act
    (by rw [hc, e, mul_assoc, M4Base.sq_mul_sq (M4Cfg.toM4Base h), mul_one]) hv⟩
theorem M4Cfg.blocks_inv (h : Cfg.2.2 H V act x s) {f : H}
  (hn : ∀ g : H, g * f * g⁻¹ = f ∨ g * f * g⁻¹ = f⁻¹) :
  (∀ v ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom 2)), v ∈ ((act f⁻¹).toMonoidHom.eqLocus (powMonoidHom 2)) -> v = 1) ∧
  (∀ g : H, g * f * g⁻¹ = f -> (∀ v ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom 2)), act g v ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom 2))) ∧
   (∀ v ∈ ((act f⁻¹).toMonoidHom.eqLocus (powMonoidHom 2)), act g v ∈ ((act f⁻¹).toMonoidHom.eqLocus (powMonoidHom 2)))) ∧
  (∀ g : H, ¬ g * f * g⁻¹ = f →
   (∀ v ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom 2)), act g v ∈ ((act f⁻¹).toMonoidHom.eqLocus (powMonoidHom 2))) ∧
   (∀ v ∈ ((act f⁻¹).toMonoidHom.eqLocus (powMonoidHom 2)), act g v ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom 2)))) := by
 have hc : ∀ g : H, g * f⁻¹ * g⁻¹ = (g * f * g⁻¹)⁻¹ := fun g => by group
 refine ⟨?_, ?_, ?_⟩
 ·intro v hv1 hv2
  have e2 := act_eq_cube_of_act_inv_eq_sq (ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h)) v) hv2
  exact eq_one_of_pow_eq_pow_of_pow_five (ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h)) v) (m := 2) (n := 3) (by decide)
   (hv1.symm.trans e2)
 ·intro g hP
  exact ⟨fun v hv => act_mem_eigen_of_conj act hP hv,
   fun v hv => act_mem_eigen_of_conj act (by rw [hc, hP]) hv⟩
 ·intro g hP
  have e : g * f * g⁻¹ = f⁻¹ := (hn g).resolve_left hP
  exact ⟨fun v hv => act_mem_eigen_of_conj act e hv,
   fun v hv => act_mem_eigen_of_conj act (by rw [hc, e, inv_inv]) hv⟩
theorem M4Cfg.false_of_normal_x [Finite H] [Finite V] (h : Cfg.2.2 H V act x s)
  (hn : ∀ g : H, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹) : False := by
 have h5 := ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h))
 obtain ⟨g₀, hg₀⟩ := isConj_iff.mp (isConj_inv_of_rational (ModCfg.isRational (M4Base.cfg (M4Cfg.toM4Base h))) x)
 have hxx : x⁻¹ ≠ x := fun e => M4Base.sq_ne_one (M4Cfg.toM4Base h) (by
  rw [pow_two]
  calc x * x = x⁻¹ * x := by rw [e]
   _ = 1 := inv_mul_cancel x)
 have hmem : ∀ c : H, c ∈ Subgroup.centralizer ({x} : Set H) ↔ c * x * c⁻¹ = x := fun c =>
  Subgroup.mem_centralizer_singleton_iff.trans mul_inv_eq_iff_eq_mul.symm
 have hidx : (Subgroup.centralizer ({x} : Set H)).index = 2 := by
  rw [Subgroup.index_eq_two_iff]; refine ⟨g₀, fun b => ?_⟩
  have e : (b * g₀) * x * (b * g₀)⁻¹ = (b * x * b⁻¹)⁻¹ := by
   calc (b * g₀) * x * (b * g₀)⁻¹ = b * (g₀ * x * g₀⁻¹) * b⁻¹ := by group
    _ = b * x⁻¹ * b⁻¹ := by rw [hg₀]
    _ = (b * x * b⁻¹)⁻¹ := by group
  rcases hn b with e1 | e1
  ·refine Or.inr ⟨(hmem b).mpr e1, fun hbg => ?_⟩
   rw [hmem, e, e1] at hbg; exact hxx hbg
  ·refine Or.inl ⟨?_, fun hb => ?_⟩
   ·rw [hmem, e, e1, inv_inv]
   ·rw [hmem, e1] at hb
    exact hxx hb
 have hH16 : Nat.card H = 16 := by
  have e := (Subgroup.centralizer ({x} : Set H)).card_mul_index
  rw [hidx, M4Base.hc (M4Cfg.toM4Base h)] at e; omega
 obtain ⟨w₁, w₂, y₁, -, hw₁, hw₂, hy₁, -, hxw₁, hsw₁, hxw₂, hsw₂, hxy₁, -, -, -⟩ :=
  (M4Cfg.exists_joint_eigenvectors h)
 have hV : 125 ≤ Nat.card V := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ho : ∀ v : V, v ≠ 1 -> Nat.card (Subgroup.zpowers v) = 5 := fun v hv => by
   rw [Nat.card_zpowers, orderOf_eq_prime (h5 v) hv]
  have hA2 : Subgroup.zpowers w₁ ≤ ((act x).toMonoidHom.eqLocus (powMonoidHom 2)) := Subgroup.zpowers_le.mpr hxw₁
  have hA1 : Subgroup.zpowers w₁ ≤ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) :=
   Subgroup.zpowers_le.mpr (hsw₁.trans (pow_one w₁).symm)
  have hB2 : Subgroup.zpowers w₂ ≤ ((act x).toMonoidHom.eqLocus (powMonoidHom 2)) := Subgroup.zpowers_le.mpr hxw₂
  have hB1 : Subgroup.zpowers w₂ ≤ ((act (x ^ 2 * s)).toMonoidHom.eqLocus (powMonoidHom 1)) := by
   refine Subgroup.zpowers_le.mpr ?_; change act (x ^ 2 * s) w₂ = w₂ ^ 1
   rw [act_mul_apply, hsw₂, M4Cfg.act_sq h, inv_inv, pow_one]
  have hC3 : Subgroup.zpowers y₁ ≤ ((act x).toMonoidHom.eqLocus (powMonoidHom 3)) := Subgroup.zpowers_le.mpr hxy₁
  have hinj : Function.Injective
    (fun p : (Subgroup.zpowers w₁ × Subgroup.zpowers w₂) × Subgroup.zpowers y₁ =>
     (p.1.1 : V) * (p.1.2 : V) * (p.2 : V)) := by
   rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ hab
   obtain ⟨e1, e2⟩ := eq_of_mul_eq_mul_of_disjoint (((act x).toMonoidHom.eqLocus (powMonoidHom 2))) (((act x).toMonoidHom.eqLocus (powMonoidHom 3)))
    (fun v hv2 hv3 => eq_one_of_pow_eq_pow_of_pow_five (h5 v) (m := 2) (n := 3) (by decide)
     (hv2.symm.trans hv3))
    (Subgroup.mul_mem _ (hA2 a.2) (hB2 b.2)) (Subgroup.mul_mem _ (hA2 a'.2) (hB2 b'.2))
    (hC3 c.2) (hC3 c'.2) hab
   obtain ⟨e3, e4⟩ := eq_of_mul_eq_mul_of_disjoint _ _
    (fun v hv1 hv2 => M4Cfg.eq_one_of_mem_eigen_s h hv1 hv2) (hA1 a.2) (hA1 a'.2) (hB1 b.2)
    (hB1 b'.2) e1
   exact Prod.ext (Prod.ext (Subtype.ext e3) (Subtype.ext e4)) (Subtype.ext e2)
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_prod, ho w₁ hw₁, ho w₂ hw₂, ho y₁ hy₁] at hle; exact hle
 have hlt := card_lt_card_sq_of_modCfg (M4Base.cfg (M4Cfg.toM4Base h)) (M4Cfg.pgroup h)
 rw [hH16] at hlt; omega
theorem M4Cfg.false_of_twisted_involution [Finite H] (h : Cfg.2.2 H V act x s) {f : H}
  (hf : f ^ 2 = 1) (hxf : x * f * x⁻¹ = f * x ^ 2)
  (hn : ∀ g : H, g * f * g⁻¹ = f ∨ g * f * g⁻¹ = f * x ^ 2) : False := by
 have h5 := ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h))
 obtain ⟨hd, hin, hout⟩ := M4Cfg.blocks_mul_sq h hn
 have hff : f * f = 1 := by
  rw [<- pow_two]; exact hf
 have hfinv : f⁻¹ = f := inv_eq_of_mul_eq_one_left hff
 have hxP : ¬ x * f * x⁻¹ = f := by
  rw [hxf]; intro e
  exact M4Base.sq_ne_one (M4Cfg.toM4Base h) (mul_left_cancel (a := f) (by rw [e, mul_one]))
 obtain ⟨w₁, w₂, -, -, hw₁, hw₂, -, -, hxw₁, hsw₁, hxw₂, hsw₂, -, -, -, -⟩ :=
  (M4Cfg.exists_joint_eigenvectors h)
 obtain ⟨hgen1, hgen2⟩ := M4Cfg.generic h hw₁ hw₂ hxw₁ hsw₁ hxw₂ hsw₂
 have hxw : act x (w₁ * w₂) = (w₁ * w₂) ^ 2 := by rw [map_mul, hxw₁, hxw₂, mul_pow]
 obtain ⟨r, r', hr, hr', hwr⟩ := exists_fixed_inverted_decomposition act h5 hff (w₁ * w₂)
 have hrU : r ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom 1)) := hr.trans (pow_one r).symm
 have hr'U : r' ∈ ((act (f * x ^ 2)).toMonoidHom.eqLocus (powMonoidHom 1)) := by
  change act (f * x ^ 2) r' = r' ^ 1
  rw [act_mul_apply, M4Cfg.act_sq h, map_inv, hr', inv_inv, pow_one]
 have hxr : act x r = r' ^ 2 := by
  have e : act x r' * act x r = r ^ 2 * r' ^ 2 := by
   rw [mul_comm, <- map_mul, <- hwr, hxw, hwr, mul_pow]
  exact (eq_of_mul_eq_mul_of_disjoint _ _ hd ((hout x hxP).2 _ hr'U) (Subgroup.pow_mem _ hrU 2)
   ((hout x hxP).1 _ hrU) (Subgroup.pow_mem _ hr'U 2) e).2
 obtain ⟨q, hq⟩ : ∃ q : V, q = act x r := ⟨_, rfl⟩
 have hqU : q ∈ ((act (f * x ^ 2)).toMonoidHom.eqLocus (powMonoidHom 1)) := by
  rw [hq]; exact (hout x hxP).1 _ hrU
 have hr5 := h5 r; have hq5 := h5 q
 have hw : w₁ * w₂ = r ^ 1 * q ^ 3 := by
  rw [hwr, pow_one, hq, hxr, <- pow_mul]; exact congrArg (r * ·) (pow_six_eq_self (h5 r')).symm
 have hx_q : act x q = r ^ 4 := by rw [hq, M4Cfg.act_act h, inv_eq_pow_four hr5]
 have hxi_q : act x⁻¹ q = r := act_inv_apply_eq hq.symm
 have hxi_r : act x⁻¹ r = q ^ 4 := by
  apply act_inv_apply_eq; rw [map_pow, hx_q, <- pow_mul]
  exact (pow_eq_pow_of_mod_five hr5 (a := 4 * 4) (b := 1) (by decide)).trans (pow_one r)
 have hwinv : (r ^ 1 * q ^ 3)⁻¹ = r ^ 4 * q ^ 2 := by
  apply inv_eq_of_mul_eq_one_right; rw [mul_mul_mul_comm, <- pow_add, <- pow_add]
  exact (pow2_congr hr5 hq5 (i' := 0) (j' := 0) (by decide) (by decide)).trans
   (by rw [pow_zero, pow_zero, one_mul])
 rcases ModCfg.exists_double_blocks (M4Base.cfg (M4Cfg.toM4Base h)) (fun g => g * f * g⁻¹ = f) _ _ hd hin hout hrU hqU with
  ⟨g, hP, hg1, hg2⟩ | ⟨g, hP, hg1, hg2⟩
 ·have e : act g (w₁ * w₂) = (w₁ * w₂) ^ 2 := by
   rw [hw, map_mul, map_pow, map_pow, hg1, hg2, mul_pow, <- pow_mul, <- pow_mul, <- pow_mul,
    <- pow_mul]
  rw [hgen2 g e] at hP; exact hxP hP
 have hgf : g * f * g⁻¹ = f * x ^ 2 := (hn g).resolve_left hP
 obtain ⟨k, hk⟩ : ∃ k : H, k = x⁻¹ * g := ⟨_, rfl⟩
 have hk_r : act k r = r ^ 2 := by rw [hk, act_mul_apply, hg1, map_pow, hxi_q]
 have hk_q : act k q = q ^ 3 := by
  rw [hk, act_mul_apply, hg2, map_pow, hxi_r, <- pow_mul]
  exact pow_eq_pow_of_mod_five hq5 (by decide)
 have hk_mono : ∀ a b : ℕ, act k (r ^ a * q ^ b) = r ^ (2 * a) * q ^ (3 * b) := by
  intro a b; rw [map_mul, map_pow, map_pow, hk_r, hk_q, <- pow_mul, <- pow_mul]
 have hkf : k * f = f * k := by
  have e : k * f * k⁻¹ = f := by
   rw [hk]
   calc (x⁻¹ * g) * f * (x⁻¹ * g)⁻¹ = x⁻¹ * (g * f * g⁻¹) * x := by group
    _ = x⁻¹ * (x * f * x⁻¹) * x := by rw [hgf, hxf]
    _ = f := by group
  exact mul_inv_eq_iff_eq_mul.mp e
 have hkk : k * k = x ^ 2 := by
  have e : act ((x ^ 2)⁻¹ * (k * k)) (w₁ * w₂) = w₁ * w₂ := by
   rw [M4Base.sq_inv (M4Cfg.toM4Base h), act_mul_apply, M4Cfg.act_sq h, hw, act_mul_apply, hk_mono, hk_mono,
    inv_eq_iff_eq_inv, hwinv]
   exact pow2_congr hr5 hq5 (by decide) (by decide)
  exact (inv_mul_eq_one.mp (hgen1 _ e)).symm
 have hk'k : x * k * x⁻¹ * k = 1 := by
  apply hgen1
  have e1 : act (x * k * x⁻¹) r = r ^ 3 := by
   rw [act_mul_apply, act_mul_apply, hxi_r, map_pow, hk_q, <- pow_mul, map_pow, hx_q,
    <- pow_mul]
   exact pow_eq_pow_of_mod_five hr5 (by decide)
  have e2 : act (x * k * x⁻¹) q = q ^ 2 := by
   rw [act_mul_apply, act_mul_apply, hxi_q, hk_r, map_pow, <- hq]
  rw [hw, act_mul_apply, hk_mono, map_mul, map_pow, map_pow, e1, e2, <- pow_mul, <- pow_mul]
  exact pow2_congr hr5 hq5 (by decide) (by decide)
 have hkx : k * x * k⁻¹ = x⁻¹ := by
  have e1 : x * k * x⁻¹ = k⁻¹ := mul_eq_one_iff_eq_inv.mp hk'k
  have e2 : x * k⁻¹ = k * x := by
   calc x * k⁻¹ = (x * k * x⁻¹)⁻¹ * x := by group
    _ = k * x := by rw [e1, inv_inv]
  calc k * x * k⁻¹ = x * k⁻¹ * k⁻¹ := by rw [e2]
   _ = x * (k * k)⁻¹ := by group
   _ = x⁻¹ := by rw [hkk, M4Base.sq_inv (M4Cfg.toM4Base h), M4Cfg.x_inv h]
 have hfx : f * x * f⁻¹ = x⁻¹ := by
  have e : x * f = f * x ^ 2 * x := mul_inv_eq_iff_eq_mul.mp hxf; rw [hfinv]
  calc f * x * f = f * (x * f) := mul_assoc _ _ _
   _ = (f * f) * (x ^ 2 * x) := by rw [e]; simp only [mul_assoc]
   _ = x⁻¹ := by rw [hff, one_mul, M4Cfg.x_inv h, <- pow_succ, <- pow_succ']
 have hfkx : (f * k) * x = x * (f * k) := by
  have e : (f * k) * x * (f * k)⁻¹ = x := by
   calc (f * k) * x * (f * k)⁻¹ = f * (k * x * k⁻¹) * f⁻¹ := by group
    _ = (f * x * f⁻¹)⁻¹ := by rw [hkx]; group
    _ = x := by rw [hfx, inv_inv]
  exact mul_inv_eq_iff_eq_mul.mp e
 have hfk2 : (f * k) * (f * k) = x ^ 2 := by
  calc (f * k) * (f * k) = f * (k * f) * k := by simp only [mul_assoc]
   _ = (f * f) * (k * k) := by rw [hkf]; simp only [mul_assoc]
   _ = x ^ 2 := by rw [hff, one_mul, hkk]
 have hfk_r : act (f * k) r = r ^ 2 := by rw [act_mul_apply, hk_r, map_pow, hr]
 have hfkf : (f * k) * f = f * (f * k) := by rw [mul_assoc, hkf]
 obtain ⟨i, hi, e | e⟩ := M4Base.mem_centralizer_cases (M4Cfg.toM4Base h) hfkx
 ·
  rw [e, <- pow_add] at hfk2; rw [e] at hfkf
  have hxfc : x * f = f * x -> False := fun e1 => hxP (by rw [e1, mul_inv_cancel_right])
  interval_cases i
  ·exact M4Base.sq_ne_one (M4Cfg.toM4Base h) (hfk2.symm.trans (pow_zero x))
  ·rw [pow_one] at hfkf
   exact hxfc hfkf
  ·apply M4Base.sq_ne_one (M4Cfg.toM4Base h)
   have e1 : x ^ 2 * x ^ 2 = x ^ 2 * 1 := by rw [<- pow_add, hfk2, mul_one]
   exact mul_left_cancel e1
  ·apply hxfc
   have e3 : x ^ 3 = x⁻¹ := by rw [M4Cfg.x_inv h, <- pow_succ']
   rw [e3] at hfkf
   calc x * f = x * (f * x⁻¹) * x := by group
    _ = x * (x⁻¹ * f) * x := by rw [hfkf]
    _ = f * x := by group
 ·rw [e, M4Base.pow_mul_s_sq (M4Cfg.toM4Base h), <- pow_add] at hfk2
  rw [e] at hfk_r; interval_cases i
  ·exact M4Base.sq_ne_one (M4Cfg.toM4Base h) (hfk2.symm.trans (pow_zero x))
  ·
   rw [pow_one] at hfk_r
   have hs_q : act s q = r ^ 2 := by
    rw [hq, <- act_mul_apply, M4Base.s_comm (M4Cfg.toM4Base h), hfk_r]
   have hs_r : act s r = q ^ 3 := by
    have e1 : act (x⁻¹ * (x * s)) r = q ^ 3 := by
     rw [act_mul_apply, hfk_r, map_pow, hxi_r, <- pow_mul]
     exact pow_eq_pow_of_mod_five hq5 (by decide)
    rwa [inv_mul_cancel_left] at e1
   apply M4Base.s_ne_one (M4Cfg.toM4Base h); apply hgen1
   rw [hw, map_mul, map_pow, map_pow, hs_r, hs_q, <- pow_mul, <- pow_mul, mul_comm]
   exact pow2_congr hr5 hq5 (by decide) (by decide)
  ·apply M4Base.sq_ne_one (M4Cfg.toM4Base h)
   have e1 : x ^ 2 * x ^ 2 = x ^ 2 * 1 := by rw [<- pow_add, hfk2, mul_one]
   exact mul_left_cancel e1
  ·
   have hs_r : act s r = q ^ 2 := by
    have e1 : act (x * (x ^ 3 * s)) r = q ^ 2 := by
     rw [act_mul_apply, hfk_r, map_pow, <- hq]
    rwa [<- mul_assoc, <- pow_succ', M4Base.pow_four (M4Cfg.toM4Base h), one_mul] at e1
   have hs_q : act s q = r ^ 3 := by
    rw [hq, <- act_mul_apply, M4Base.s_comm (M4Cfg.toM4Base h), act_mul_apply, hs_r, map_pow, hx_q, <- pow_mul]
    exact pow_eq_pow_of_mod_five hr5 (by decide)
   apply M4Base.s_ne_one (M4Cfg.toM4Base (M4Cfg.swap h)); apply hgen1
   rw [act_mul_apply, M4Cfg.act_sq h, hw, map_mul, map_pow, map_pow, hs_r, hs_q, <- pow_mul,
    <- pow_mul, mul_comm, inv_eq_iff_eq_inv, hwinv]
   exact pow2_congr hr5 hq5 (by decide) (by decide)
theorem card_eq_card_orbit_mul_two (act : H →* MulAut V) (K : Subgroup H) {w : V} {σ : H}
  (hσK : σ ∈ K) (hσ1 : σ ≠ 1) (hσ : act σ w = w)
  (hstab : ∀ t ∈ K, act t w = w -> t = 1 ∨ t = σ) (p : V -> Prop)
  (hp : ∀ g ∈ K, p (act g w)) (hsurj : ∀ v : V, p v -> ∃ g ∈ K, act g w = v) :
  Nat.card K = Nat.card {v : V // p v} * 2 := by
 choose G hGK hG using hsurj
 have hfix : ∀ c : Bool, act (cond c σ 1) w = w := by
  intro c
  cases c
  ·exact act_one_apply act w
  ·exact hσ
 have hcK : ∀ c : Bool, cond c σ 1 ∈ K := by
  intro c
  cases c
  ·exact K.one_mem
  ·exact hσK
 have hb : Function.Bijective (fun q : {v : V // p v} × Bool =>
   (⟨G q.1.1 q.1.2 * cond q.2 σ 1, K.mul_mem (hGK _ _) (hcK _)⟩ : K)) := by
  constructor
  ·rintro ⟨⟨v, hv⟩, b⟩ ⟨⟨v', hv'⟩, b'⟩ hq
   have hq' : G v hv * cond b σ 1 = G v' hv' * cond b' σ 1 := congrArg Subtype.val hq
   have hvv : v = v' := by
    calc v = act (G v hv) w := (hG v hv).symm
     _ = act (G v hv) (act (cond b σ 1) w) := by rw [hfix]
     _ = act (G v hv * cond b σ 1) w := (act_mul_apply act _ _ _).symm
     _ = act (G v' hv' * cond b' σ 1) w := by rw [hq']
     _ = act (G v' hv') (act (cond b' σ 1) w) := act_mul_apply act _ _ _
     _ = act (G v' hv') w := by rw [hfix]
     _ = v' := hG v' hv'
   subst hvv; have hbb : cond b σ 1 = cond b' σ 1 := mul_left_cancel hq'
   have hb' : b = b' := by
    cases b <;> cases b'
    ·rfl
    ·exact absurd hbb.symm hσ1
    ·exact absurd hbb hσ1
    ·rfl
   exact Prod.ext rfl hb'
  ·rintro ⟨g, hg⟩
   have hpg := hp g hg
   have hfx : act ((G _ hpg)⁻¹ * g) w = w := by
    rw [act_mul_apply]; exact act_inv_apply_eq (hG _ hpg)
   rcases hstab _ (K.mul_mem (K.inv_mem (hGK _ hpg)) hg) hfx with e | e
   ·refine ⟨(⟨_, hpg⟩, false), Subtype.ext ?_⟩
    change G (act g w) hpg * 1 = g; rw [mul_one]; exact inv_mul_eq_one.mp e
   ·refine ⟨(⟨_, hpg⟩, true), Subtype.ext ?_⟩
    change G (act g w) hpg * σ = g; exact (inv_mul_eq_iff_eq_mul.mp e).symm
 have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
 have hc := Nat.card_congr (Equiv.ofBijective _ hb); rw [Nat.card_prod, hbool] at hc; exact hc.symm
theorem card_subtype_mem_ne_one {V : Type*} [CommGroup V] [Finite V] (U : Subgroup V) :
  Nat.card {v : V // v ∈ U ∧ v ≠ 1} + 1 = Nat.card U := by
 have h1 := Set.ncard_insert_of_notMem (a := (1 : V)) (s := {v : V | v ∈ U ∧ v ≠ 1})
  (fun hm => hm.2 rfl)
 have hs : insert (1 : V) {v : V | v ∈ U ∧ v ≠ 1} = (U : Set V) := by
  ext v; constructor
  ·rintro (rfl | hv)
   ·exact U.one_mem
   ·exact hv.1
  ·intro hv
   by_cases hv1 : v = 1
   ·exact Or.inl hv1
   ·exact Or.inr ⟨hv, hv1⟩
 rw [hs] at h1; exact h1.symm
theorem exists_card_eq_five_pow [Finite V] (h5 : ∀ v : V, v ^ 5 = 1) (U : Subgroup V) :
  ∃ k : ℕ, Nat.card U = 5 ^ k := by
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 have hU : IsPGroup 5 U := fun u => ⟨1, Subtype.ext (by
  rw [Subgroup.coe_pow, pow_one]
  exact h5 _)⟩
 exact IsPGroup.iff_card.mp hU
theorem five_le_card_of_mem {V : Type*} [CommGroup V] [Finite V] (h5 : ∀ v : V, v ^ 5 = 1)
  (U : Subgroup V) {a : V} (ha : a ∈ U) (ha1 : a ≠ 1) : 5 ≤ Nat.card U := by
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 have h1 := Subgroup.card_le_of_le (Subgroup.zpowers_le.mpr ha)
 rwa [Nat.card_zpowers, orderOf_eq_prime (h5 a) ha1] at h1
theorem twenty_five_le_card [Finite V] (h5 : ∀ v : V, v ^ 5 = 1) (U : Subgroup V) {e : MulAut V}
  {a b : V} (ha : a ∈ U) (hb : b ∈ U) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hea : e a = a ^ 2)
  (heb : e b = b ^ 3) : 25 ≤ Nat.card U := by
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 have ho : ∀ v : V, v ≠ 1 -> Nat.card (Subgroup.zpowers v) = 5 := fun v hv => by
  rw [Nat.card_zpowers, orderOf_eq_prime (h5 v) hv]
 have hA : Subgroup.zpowers a ≤ (e.toMonoidHom.eqLocus (powMonoidHom 2)) := Subgroup.zpowers_le.mpr hea
 have hB : Subgroup.zpowers b ≤ (e.toMonoidHom.eqLocus (powMonoidHom 3)) := Subgroup.zpowers_le.mpr heb
 have hAU : Subgroup.zpowers a ≤ U := Subgroup.zpowers_le.mpr ha
 have hBU : Subgroup.zpowers b ≤ U := Subgroup.zpowers_le.mpr hb
 have hinj : Function.Injective (fun p : Subgroup.zpowers a × Subgroup.zpowers b =>
   (⟨(p.1 : V) * (p.2 : V), U.mul_mem (hAU p.1.2) (hBU p.2.2)⟩ : U)) := by
  rintro ⟨c, d⟩ ⟨c', d'⟩ hcd
  have hcd' : (c : V) * (d : V) = (c' : V) * (d' : V) := congrArg Subtype.val hcd
  obtain ⟨e1, e2⟩ := eq_of_mul_eq_mul_of_disjoint ((e.toMonoidHom.eqLocus (powMonoidHom 2))) ((e.toMonoidHom.eqLocus (powMonoidHom 3)))
   (fun v hv2 hv3 => eq_one_of_pow_eq_pow_of_pow_five (h5 v) (m := 2) (n := 3) (by decide)
    (hv2.symm.trans hv3)) (hA c.2) (hA c'.2) (hB d.2) (hB d'.2) hcd'
  exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
 have hle := Nat.card_le_card_of_injective _ hinj; rwa [Nat.card_prod, ho a ha1, ho b hb1] at hle
theorem false_of_two_pow_eq_five_pow {M N m k : ℕ} (hM : M = 2 ^ m) (hN : N = 5 ^ k)
  (h25 : 25 ≤ N) (h : M = (N - 1) * 2) : False := by
 have hk2 : 2 ≤ k := by
  by_contra hcon; have hk1 : k ≤ 1 := by omega
  have h1 : 5 ^ k ≤ 5 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk1
  rw [pow_one] at h1; omega
 rcases m with _ | j
 ·rw [pow_zero] at hM
  omega
 ·rw [pow_succ] at hM
  have h1 : N - 1 = 2 ^ j := Nat.eq_of_mul_eq_mul_right (by norm_num) (h.symm.trans hM)
  rw [hN] at h1; exact five_pow_sub_one_ne_two_pow hk2 h1
theorem M4Cfg.false_of_normal_xs [Finite H] [Finite V] (h : Cfg.2.2 H V act x s)
  (hn : ∀ g : H, g * (x * s) * g⁻¹ = x * s ∨ g * (x * s) * g⁻¹ = (x * s)⁻¹) : False := by
 have h5 := ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h))
 obtain ⟨hd, hin, hout⟩ := M4Cfg.blocks_inv h hn
 obtain ⟨w₁, w₂, y₁, y₂, hw₁, hw₂, hy₁, hy₂, hxw₁, hsw₁, hxw₂, hsw₂, hxy₁, hsy₁, hxy₂, hsy₂⟩ :=
  (M4Cfg.exists_joint_eigenvectors h)
 have hfinv : (x * s)⁻¹ = x⁻¹ * s := by rw [mul_inv_rev, M4Base.s_inv (M4Cfg.toM4Base h), M4Base.s_comm (M4Cfg.toM4Base (M4Cfg.inv h))]
 have hfinv' : x * (x ^ 2 * s) = (x * s)⁻¹ := by rw [hfinv, <- mul_assoc, <- M4Cfg.x_inv h]
 have hw₁U : w₁ ∈ ((act (x * s)).toMonoidHom.eqLocus (powMonoidHom 2)) := by
  change act (x * s) w₁ = w₁ ^ 2; rw [act_mul_apply, hsw₁, hxw₁]
 have hy₂U : y₂ ∈ ((act (x * s)).toMonoidHom.eqLocus (powMonoidHom 2)) := by
  change act (x * s) y₂ = y₂ ^ 2; rw [act_mul_apply, hsy₂, map_inv, hxy₂]
  exact inv_eq_of_mul_eq_one_right (by rw [<- pow_add]; exact h5 y₂)
 have hw₂U : w₂ ∈ ((act (x * s)⁻¹).toMonoidHom.eqLocus (powMonoidHom 2)) := by
  apply act_inv_eq_sq_of_act_eq_cube (h5 w₂); rw [act_mul_apply, hsw₂, map_inv, hxw₂]
  exact inv_eq_of_mul_eq_one_right (by rw [<- pow_add]; exact h5 w₂)
 have hy₁f : act (x * s) y₁ = y₁ ^ 3 := by rw [act_mul_apply, hsy₁, hxy₁]
 have hy₁U : y₁ ∈ ((act (x * s)⁻¹).toMonoidHom.eqLocus (powMonoidHom 2)) := act_inv_eq_sq_of_act_eq_cube (h5 y₁) hy₁f
 have hU₁f : ∀ u ∈ ((act (x * s)).toMonoidHom.eqLocus (powMonoidHom 2)), act (x * s)⁻¹ u = u ^ 3 := fun u hu =>
  act_inv_eq_cube_of_act_eq_sq (h5 u) hu
 have hne23 : ∀ u : V, u ≠ 1 -> u ^ 3 ≠ u ^ 2 := fun u hu e =>
  hu (eq_one_of_pow_eq_pow_of_pow_five (h5 u) (m := 3) (n := 2) (by decide) e)
 have hsw₂' : act (x ^ 2 * s) w₂ = w₂ := by rw [act_mul_apply, hsw₂, M4Cfg.act_sq h, inv_inv]
 have h2 : ∀ u ∈ ((act (x * s)).toMonoidHom.eqLocus (powMonoidHom 2)), u ≠ 1 -> ¬ act x u = u ^ 3 -> ∃ k : H, act k y₁ = u := by
  intro u hu hu1 hnx
  rcases ModCfg.exists_double_blocks (M4Base.cfg (M4Cfg.toM4Base h)) (fun g => g * (x * s) * g⁻¹ = x * s) _ _ hd hin hout hu
   hy₁U with ⟨g, -, hg1, hg2⟩ | ⟨g, -, -, hg2⟩
  ·exfalso
   rcases M4Cfg.eq_x_or_eq_xs_of_act_eq_sq (M4Cfg.inv h) hy₁ (act_inv_eq_sq_of_act_eq_cube (h5 y₁) hxy₁)
    hsy₁ hg2 with e | e
   ·rw [e] at hg1
    exact hnx (act_eq_cube_of_act_inv_eq_sq (h5 u) hg1)
   ·rw [e, <- hfinv, hU₁f u hu] at hg1
    exact hne23 u hu1 hg1
  ·exact ModCfg.exists_act_eq_of_act_eq_sq (M4Base.cfg (M4Cfg.toM4Base h)) hg2
 have h3 : ∀ u ∈ ((act (x * s)).toMonoidHom.eqLocus (powMonoidHom 2)), u ≠ 1 -> ¬ act x u = u ^ 2 -> ∃ k : H, act k w₂ = u := by
  intro u hu hu1 hnx
  rcases ModCfg.exists_double_blocks (M4Base.cfg (M4Cfg.toM4Base h)) (fun g => g * (x * s) * g⁻¹ = x * s) _ _ hd hin hout hu
   hw₂U with ⟨g, -, hg1, hg2⟩ | ⟨g, -, -, hg2⟩
  ·exfalso
   rcases M4Cfg.eq_x_or_eq_xs_of_act_eq_sq (M4Cfg.swap h) hw₂ hxw₂ hsw₂' hg2 with e | e
   ·rw [e] at hg1
    exact hnx hg1
   ·rw [e, hfinv', hU₁f u hu] at hg1
    exact hne23 u hu1 hg1
  ·exact ModCfg.exists_act_eq_of_act_eq_sq (M4Base.cfg (M4Cfg.toM4Base h)) hg2
 obtain ⟨k₁, hk₁⟩ : ∃ k : H, act k w₁ = y₁ := by
  rcases ModCfg.exists_double_blocks (M4Base.cfg (M4Cfg.toM4Base h)) (fun g => g * (x * s) * g⁻¹ = x * s) _ _ hd hin hout hw₁U
   hy₁U with ⟨g, -, hg1, hg2⟩ | ⟨g, -, hg1, -⟩
  ·exfalso
   rcases M4Cfg.eq_x_or_eq_xs_of_act_eq_sq h hw₁ hxw₁ hsw₁ hg1 with e | e
   ·rw [e, hxy₁] at hg2
    exact hne23 y₁ hy₁ hg2
   ·rw [e, hy₁f] at hg2
    exact hne23 y₁ hy₁ hg2
  ·exact ModCfg.exists_act_eq_of_act_eq_sq (M4Base.cfg (M4Cfg.toM4Base h)) hg1
 have hu₀U : w₁ * y₂ ∈ ((act (x * s)).toMonoidHom.eqLocus (powMonoidHom 2)) := Subgroup.mul_mem _ hw₁U hy₂U
 have hxu₀ : act x (w₁ * y₂) = w₁ ^ 2 * y₂ ^ 3 := by rw [map_mul, hxw₁, hxy₂]
 have hu₀3 : ¬ act x (w₁ * y₂) = (w₁ * y₂) ^ 3 := by
  rw [hxu₀, mul_pow]; intro e; exact hne23 w₁ hw₁ (mul_right_cancel e).symm
 have hu₀2 : ¬ act x (w₁ * y₂) = (w₁ * y₂) ^ 2 := by
  rw [hxu₀, mul_pow]; intro e; exact hne23 y₂ hy₂ (mul_left_cancel e)
 have hu₀1 : w₁ * y₂ ≠ 1 := fun e => hu₀2 (by rw [e, map_one, one_pow])
 obtain ⟨k₂, hk₂⟩ := h2 _ hu₀U hu₀1 hu₀3; obtain ⟨k₃, hk₃⟩ := h3 _ hu₀U hu₀1 hu₀2
 have hw₁w₂ : act (k₃⁻¹ * (k₂ * k₁)) w₁ = w₂ := by
  rw [act_mul_apply, act_mul_apply, hk₁, hk₂]; exact act_inv_apply_eq hk₃
 have horb : ∀ u ∈ ((act (x * s)).toMonoidHom.eqLocus (powMonoidHom 2)), u ≠ 1 -> ∃ k : H, act k w₁ = u := by
  intro u hu hu1; by_cases hx3 : act x u = u ^ 3
  ·have hx2 : ¬ act x u = u ^ 2 := fun e => hne23 u hu1 (hx3.symm.trans e)
   obtain ⟨k, hk⟩ := h3 u hu hu1 hx2
   exact ⟨k * (k₃⁻¹ * (k₂ * k₁)), by rw [act_mul_apply, hw₁w₂, hk]⟩
  ·obtain ⟨k, hk⟩ := h2 u hu hu1 hx3
   exact ⟨k * k₁, by rw [act_mul_apply, hk₁, hk]⟩
 have hmemK : ∀ g : H, g ∈ Subgroup.centralizer ({x * s} : Set H) ↔
   g * (x * s) * g⁻¹ = x * s := fun g =>
  Subgroup.mem_centralizer_singleton_iff.trans mul_inv_eq_iff_eq_mul.symm
 have hcount := card_eq_card_orbit_mul_two act (Subgroup.centralizer ({x * s} : Set H))
  (w := w₁) (σ := s)
  (Subgroup.mem_centralizer_singleton_iff.mpr (by rw [<- mul_assoc, M4Base.s_comm (M4Cfg.toM4Base h)]))
  (M4Base.s_ne_one (M4Cfg.toM4Base h)) hsw₁ (fun t _ ht => M4Cfg.eq_one_or_eq_s_of_act_eq h hw₁ hxw₁ hsw₁ ht)
  (fun v => v ∈ ((act (x * s)).toMonoidHom.eqLocus (powMonoidHom 2)) ∧ v ≠ 1)
  (fun g hg => ⟨(hin g ((hmemK g).mp hg)).1 _ hw₁U, fun e =>
   hw₁ ((act g).injective (e.trans (map_one (act g)).symm))⟩)
  (fun v hv => by
   obtain ⟨k, hk⟩ := horb v hv.1 hv.2; refine ⟨k, (hmemK k).mpr ?_, hk⟩; by_contra hP
   have hv2 := (hout k hP).1 _ hw₁U; rw [hk] at hv2
   exact hv.2 (hd v hv.1 hv2))
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp
  ((M4Cfg.pgroup h).to_subgroup (Subgroup.centralizer ({x * s} : Set H)))
 obtain ⟨k, hk⟩ := exists_card_eq_five_pow h5 (((act (x * s)).toMonoidHom.eqLocus (powMonoidHom 2)))
 have h25 := twenty_five_le_card h5 (((act (x * s)).toMonoidHom.eqLocus (powMonoidHom 2))) (e := act x) hw₁U hy₂U hw₁ hy₂
  hxw₁ hxy₂
 have hc1 := card_subtype_mem_ne_one (((act (x * s)).toMonoidHom.eqLocus (powMonoidHom 2)))
 refine false_of_two_pow_eq_five_pow hm hk h25 ?_; rw [hcount]; omega
theorem M4Cfg.false_of_normal_s [Finite H] [Finite V] (h : Cfg.2.2 H V act x s)
  (hn : ∀ g : H, g * s * g⁻¹ = s ∨ g * s * g⁻¹ = x ^ 2 * s) : False := by
 have h5 := ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h))
 have hn' : ∀ g : H, g * s * g⁻¹ = s ∨ g * s * g⁻¹ = s * x ^ 2 := fun g => by
  rw [M4Cfg.sq_central h s]; exact hn g
 obtain ⟨hd, hin, hout⟩ := M4Cfg.blocks_mul_sq h hn'
 obtain ⟨w₁, w₂, y₁, -, hw₁, hw₂, hy₁, -, hxw₁, hsw₁, hxw₂, hsw₂, hxy₁, hsy₁, -, -⟩ :=
  (M4Cfg.exists_joint_eigenvectors h)
 have hne23 : ∀ u : V, u ≠ 1 -> u ^ 3 ≠ u ^ 2 := fun u hu e =>
  hu (eq_one_of_pow_eq_pow_of_pow_five (h5 u) (m := 3) (n := 2) (by decide) e)
 have hsw₂' : act (x ^ 2 * s) w₂ = w₂ := by rw [act_mul_apply, hsw₂, M4Cfg.act_sq h, inv_inv]
 have hw₂U : w₂ ∈ ((act (s * x ^ 2)).toMonoidHom.eqLocus (powMonoidHom 1)) := by
  change act (s * x ^ 2) w₂ = w₂ ^ 1; rw [M4Cfg.sq_central h s, hsw₂', pow_one]
 have hw₁U : w₁ ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) := hsw₁.trans (pow_one w₁).symm
 have hy₁U : y₁ ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) := hsy₁.trans (pow_one y₁).symm
 have hmemK : ∀ g : H, g ∈ Subgroup.centralizer ({s} : Set H) ↔ g * s * g⁻¹ = s := fun g =>
  Subgroup.mem_centralizer_singleton_iff.trans mul_inv_eq_iff_eq_mul.symm
 have hsK : s ∈ Subgroup.centralizer ({s} : Set H) :=
  Subgroup.mem_centralizer_singleton_iff.mpr rfl
 have hF1 : ∀ r ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)), ¬ act x r = r ^ 2 -> ¬ act x r = r ^ 3 →
   ∃ k : H, ¬ k * s * k⁻¹ = s ∧ act k w₂ = r := by
  intro r hr hr2 hr3; have hr1 : r ≠ 1 := fun e => hr2 (by rw [e, map_one, one_pow])
  have hsr : act s r = r := hr.trans (pow_one r)
  have hkey : ∃ k : H, act k w₂ = r := by
   rcases ModCfg.exists_double_blocks (M4Base.cfg (M4Cfg.toM4Base h)) (fun g => g * s * g⁻¹ = s) _ _ hd hin hout hr hw₂U with
    ⟨g, -, hg1, hg2⟩ | ⟨g, -, -, hg2⟩
   ·exfalso
    rcases M4Cfg.eq_x_or_eq_xs_of_act_eq_sq (M4Cfg.swap h) hw₂ hxw₂ hsw₂' hg2 with e | e
    ·rw [e] at hg1
     exact hr2 hg1
    ·rw [e, <- mul_assoc, <- M4Cfg.x_inv h, act_mul_apply, hsr] at hg1
     exact hr3 (act_eq_cube_of_act_inv_eq_sq (h5 r) hg1)
   ·exact ModCfg.exists_act_eq_of_act_eq_sq (M4Base.cfg (M4Cfg.toM4Base h)) hg2
  obtain ⟨k, hk⟩ := hkey; refine ⟨k, fun hP => hr1 (hd r hr ?_), hk⟩
  rw [<- hk]; exact (hin k hP).2 _ hw₂U
 have hstab : ∀ r ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)), ¬ act x r = r ^ 2 -> ¬ act x r = r ^ 3 →
   ∀ t : H, act t r = r -> t = 1 ∨ t = s := by
  intro r hr hr2 hr3 t ht; obtain ⟨k, hkP, hk⟩ := hF1 r hr hr2 hr3
  have hks : k * s * k⁻¹ = s * x ^ 2 := (hn' k).resolve_left hkP
  have hfix : act (k⁻¹ * t * k) w₂ = w₂ := by
   rw [act_mul_apply, act_mul_apply, hk, ht]; exact act_inv_apply_eq hk
  rcases M4Cfg.eq_one_or_eq_s_of_act_eq (M4Cfg.swap h) hw₂ hxw₂ hsw₂' hfix with e | e
  ·left
   calc t = k * (k⁻¹ * t * k) * k⁻¹ := by group
    _ = 1 := by rw [e, mul_one, mul_inv_cancel]
  ·right
   calc t = k * (k⁻¹ * t * k) * k⁻¹ := by group
    _ = k * (x ^ 2 * s) * k⁻¹ := by rw [e]
    _ = x ^ 2 * (k * s * k⁻¹) := by
     rw [<- mul_assoc, M4Cfg.sq_central h k]; simp only [mul_assoc]
    _ = s := by rw [hks, M4Cfg.sq_central h s, <- mul_assoc, M4Base.sq_mul_sq (M4Cfg.toM4Base h), one_mul]
 have hxr₀ : act x (w₁ * y₁) = w₁ ^ 2 * y₁ ^ 3 := by rw [map_mul, hxw₁, hxy₁]
 have hr₀U : w₁ * y₁ ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) := Subgroup.mul_mem _ hw₁U hy₁U
 have hr₀2 : ¬ act x (w₁ * y₁) = (w₁ * y₁) ^ 2 := by
  rw [hxr₀, mul_pow]; intro e; exact hne23 y₁ hy₁ (mul_left_cancel e)
 have hr₀3 : ¬ act x (w₁ * y₁) = (w₁ * y₁) ^ 3 := by
  rw [hxr₀, mul_pow]; intro e; exact hne23 w₁ hw₁ (mul_right_cancel e).symm
 have hr₀1 : w₁ * y₁ ≠ 1 := fun e => hr₀2 (by rw [e, map_one, one_pow])
 obtain ⟨k₀, -, hk₀⟩ := hF1 _ hr₀U hr₀2 hr₀3
 have hN : ∀ r ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)), ¬ act x r = r ^ 2 -> ¬ act x r = r ^ 3 →
   ∃ g ∈ Subgroup.centralizer ({s} : Set H), act g (w₁ * y₁) = r := by
  intro r hr hr2 hr3; have hr1 : r ≠ 1 := fun e => hr2 (by rw [e, map_one, one_pow])
  obtain ⟨k, -, hk⟩ := hF1 r hr hr2 hr3
  have hg : act (k * k₀⁻¹) (w₁ * y₁) = r := by
   rw [act_mul_apply, act_inv_apply_eq hk₀, hk]
  refine ⟨k * k₀⁻¹, (hmemK _).mpr ?_, hg⟩; by_contra hP; have hv2 := (hout _ hP).1 _ hr₀U
  rw [hg] at hv2; exact hr1 (hd r hr hv2)
 have hcount := card_eq_card_orbit_mul_two act (Subgroup.centralizer ({s} : Set H))
  (w := w₁ * y₁) (σ := s) hsK (M4Base.s_ne_one (M4Cfg.toM4Base h)) (hr₀U.trans (pow_one _))
  (fun t _ ht => hstab _ hr₀U hr₀2 hr₀3 t ht)
  (fun v => ∃ g ∈ Subgroup.centralizer ({s} : Set H), act g (w₁ * y₁) = v)
  (fun g hg => ⟨g, hg, rfl⟩) (fun v hv => hv)
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp
  ((M4Cfg.pgroup h).to_subgroup (Subgroup.centralizer ({s} : Set H)))
 by_cases hall : ∀ v ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)), v ≠ 1 →
   ∃ g ∈ Subgroup.centralizer ({s} : Set H), act g (w₁ * y₁) = v
 ·
  have hcount' := card_eq_card_orbit_mul_two act (Subgroup.centralizer ({s} : Set H))
   (w := w₁ * y₁) (σ := s) hsK (M4Base.s_ne_one (M4Cfg.toM4Base h)) (hr₀U.trans (pow_one _))
   (fun t _ ht => hstab _ hr₀U hr₀2 hr₀3 t ht) (fun v => v ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) ∧ v ≠ 1)
   (fun g hg => ⟨(hin g ((hmemK g).mp hg)).1 _ hr₀U, fun e =>
    hr₀1 ((act g).injective (e.trans (map_one (act g)).symm))⟩)
   (fun v hv => hall v hv.1 hv.2)
  obtain ⟨k, hk⟩ := exists_card_eq_five_pow h5 (((act s).toMonoidHom.eqLocus (powMonoidHom 1)))
  have h25 := twenty_five_le_card h5 (((act s).toMonoidHom.eqLocus (powMonoidHom 1))) (e := act x) hw₁U hy₁U hw₁ hy₁ hxw₁
   hxy₁
  have hc1 := card_subtype_mem_ne_one (((act s).toMonoidHom.eqLocus (powMonoidHom 1)))
  refine false_of_two_pow_eq_five_pow hm hk h25 ?_; rw [hcount']; omega
 have hall' : ∃ e : V, e ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) ∧ e ≠ 1 ∧
   ¬ ∃ g ∈ Subgroup.centralizer ({s} : Set H), act g (w₁ * y₁) = e := by
  by_contra hcon; apply hall; intro v hv hv1; by_contra hv2; exact hcon ⟨v, hv, hv1, hv2⟩
 obtain ⟨e, heU, he1, heO⟩ := hall'; have hse : act s e = e := heU.trans (pow_one e)
 have heig : ∀ v ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)),
   (¬ ∃ g ∈ Subgroup.centralizer ({s} : Set H), act g (w₁ * y₁) = v) →
   act x v = v ^ 2 ∨ act x v = v ^ 3 := by
  intro v hv hvO; by_contra hcon
  exact hvO (hN v hv (fun e2 => hcon (Or.inl e2)) (fun e3 => hcon (Or.inr e3)))
 have hstabe : ∀ t : H, act t e = e -> t = 1 ∨ t = s := by
  intro t ht; rcases heig e heU heO with e2 | e3
  ·exact M4Cfg.eq_one_or_eq_s_of_act_eq h he1 e2 hse ht
  ·exact M4Cfg.eq_one_or_eq_s_of_act_eq (M4Cfg.inv h) he1 (act_inv_eq_sq_of_act_eq_cube (h5 e) e3) hse ht
 have hcount₂ := card_eq_card_orbit_mul_two act (Subgroup.centralizer ({s} : Set H))
  (w := e) (σ := s) hsK (M4Base.s_ne_one (M4Cfg.toM4Base h)) hse (fun t _ ht => hstabe t ht)
  (fun v => ∃ g ∈ Subgroup.centralizer ({s} : Set H), act g e = v)
  (fun g hg => ⟨g, hg, rfl⟩) (fun v hv => hv)
 have hsub : {v : V | ∃ g ∈ Subgroup.centralizer ({s} : Set H), act g e = v} ⊆
   ((((act x).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) : Subgroup V) : Set V) ∪
    ((((act x).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) : Subgroup V) : Set V) := by
  rintro v ⟨g, hg, rfl⟩
  have hvU : act g e ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) := (hin g ((hmemK g).mp hg)).1 _ heU
  have hvO : ¬ ∃ g' ∈ Subgroup.centralizer ({s} : Set H), act g' (w₁ * y₁) = act g e := by
   rintro ⟨g', hg', hg'e⟩
   exact heO ⟨g⁻¹ * g', Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hg', by
    rw [act_mul_apply, hg'e]
    exact act_inv_apply_eq rfl⟩
  rcases heig _ hvU hvO with e2 | e3
  ·exact Or.inl ⟨e2, hvU⟩
  ·exact Or.inr ⟨e3, hvU⟩
 have hup : Nat.card {v : V // ∃ g ∈ Subgroup.centralizer ({s} : Set H), act g e = v} ≤
   Nat.card (((act x).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) : Subgroup V) +
    Nat.card (((act x).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) : Subgroup V) :=
  (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
 have hlow : Nat.card {v : V // v ∈ (((act x).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) : Subgroup V) ∧ v ≠ 1} *
   Nat.card {v : V // v ∈ (((act x).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) : Subgroup V) ∧ v ≠ 1} ≤
   Nat.card {v : V // ∃ g ∈ Subgroup.centralizer ({s} : Set H), act g (w₁ * y₁) = v} := by
  rw [<- Nat.card_prod]
  have hmem : ∀ p : {v : V // v ∈ (((act x).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) : Subgroup V) ∧ v ≠ 1} ×
    {v : V // v ∈ (((act x).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) : Subgroup V) ∧ v ≠ 1},
    ∃ g ∈ Subgroup.centralizer ({s} : Set H), act g (w₁ * y₁) = (p.1 : V) * (p.2 : V) := by
   rintro ⟨⟨a, ⟨ha2, ha1⟩, hane⟩, ⟨b, ⟨hb3, hb1⟩, hbne⟩⟩; have hxa : act x a = a ^ 2 := ha2
   have hxb : act x b = b ^ 3 := hb3; refine hN (a * b) (Subgroup.mul_mem _ ha1 hb1) ?_ ?_
   ·rw [map_mul, hxa, hxb, mul_pow]
    intro e2; exact hne23 b hbne (mul_left_cancel e2)
   ·rw [map_mul, hxa, hxb, mul_pow]
    intro e3; exact hne23 a hane (mul_right_cancel e3).symm
  refine Nat.card_le_card_of_injective (fun p => ⟨(p.1 : V) * (p.2 : V), hmem p⟩) ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩ hab
  have hab' : (a : V) * (b : V) = (a' : V) * (b' : V) := congrArg Subtype.val hab
  obtain ⟨e1, e2⟩ := eq_of_mul_eq_mul_of_disjoint (((act x).toMonoidHom.eqLocus (powMonoidHom 2))) (((act x).toMonoidHom.eqLocus (powMonoidHom 3)))
   (fun v hv2 hv3 => eq_one_of_pow_eq_pow_of_pow_five (h5 v) (m := 2) (n := 3) (by decide)
    (hv2.symm.trans hv3)) (Subgroup.mem_inf.mp a.2.1).1 (Subgroup.mem_inf.mp a'.2.1).1
   (Subgroup.mem_inf.mp b.2.1).1 (Subgroup.mem_inf.mp b'.2.1).1 hab'
  exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
 have hcA := card_subtype_mem_ne_one (((act x).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) : Subgroup V)
 have hcB := card_subtype_mem_ne_one (((act x).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) : Subgroup V)
 have hA5 := five_le_card_of_mem h5 (((act x).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) : Subgroup V)
  (a := w₁) ⟨hxw₁, hw₁U⟩ hw₁
 have hB5 := five_le_card_of_mem h5 (((act x).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) : Subgroup V)
  (a := y₁) ⟨hxy₁, hy₁U⟩ hy₁
 obtain ⟨a, ha⟩ : ∃ a : ℕ, a =
   Nat.card {v : V // v ∈ (((act x).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) : Subgroup V) ∧ v ≠ 1} := ⟨_, rfl⟩
 obtain ⟨b, hb⟩ : ∃ b : ℕ, b =
   Nat.card {v : V // v ∈ (((act x).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ ((act s).toMonoidHom.eqLocus (powMonoidHom 1)) : Subgroup V) ∧ v ≠ 1} := ⟨_, rfl⟩
 rw [<- ha, <- hb] at hlow; rw [<- ha] at hcA; rw [<- hb] at hcB
 have h4a : 4 * b ≤ a * b := Nat.mul_le_mul_right b (by omega)
 have h4b : a * 4 ≤ a * b := Nat.mul_le_mul_left a (by omega)
 omega
theorem card_dvd_card_of_free (act : H →* MulAut V) (K : Subgroup H) (p : V -> Prop)
  (hp : ∀ g ∈ K, ∀ v : V, p v -> p (act g v))
  (hfree : ∀ g ∈ K, ∀ v : V, p v -> act g v = v -> g = 1) :
  Nat.card K ∣ Nat.card {v : V // p v} := by
 let inst : MulAction K {v : V // p v} :=
  {smul := fun g v => ⟨act (g : H) (v : V), hp g g.2 v v.2⟩
   one_smul := fun v => Subtype.ext (act_one_apply act (v : V))
   mul_smul := fun a b v => Subtype.ext (act_mul_apply act (a : H) (b : H) (v : V)) }
 have hstab : ∀ b : {v : V // p v}, MulAction.stabilizer K b = ⊥ := by
  intro b; rw [Subgroup.eq_bot_iff_forall]; intro g hg; have hg' : g • b = b := hg
  exact Subtype.ext (hfree g g.2 b b.2 (congrArg Subtype.val hg'))
 have hc := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hstab); rw [Nat.card_prod] at hc
 exact Dvd.intro_left _ hc.symm
theorem act_pow_eq_self (act : H →* MulAut V) {g : H} {v : V} (hg : act g v = v) (n : ℕ) :
  act (g ^ n) v = v := by
 induction n with
 | zero => rw [pow_zero, act_one_apply]
 | succ n ih => rw [pow_succ, act_mul_apply, hg, ih]
theorem M4Cfg.false_of_twisted_four [Finite H] [Finite V] (h : Cfg.2.2 H V act x s) {f : H}
  (hf : f ^ 2 = x ^ 2) (hxf : x * f * x⁻¹ = f⁻¹)
  (hn : ∀ g : H, g * f * g⁻¹ = f ∨ g * f * g⁻¹ = f⁻¹)
  (hno : ∀ e : H, e ^ 2 = 1 -> (∀ g : H, g * e * g⁻¹ = e ∨ g * e * g⁻¹ = e * x ^ 2) →
   e = 1 ∨ e = x ^ 2) : False := by
 have h5 := ModCfg.pow_five (M4Base.cfg (M4Cfg.toM4Base h)); have hzc := M4Cfg.sq_central h
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; obtain ⟨hd, hin, hout⟩ := M4Cfg.blocks_inv h hn
 have hff : f * f = x ^ 2 := by
  rw [<- pow_two]; exact hf
 have hf1 : f ≠ 1 := fun e => M4Base.sq_ne_one (M4Cfg.toM4Base h) (by rw [<- hf, e, one_pow])
 have hfinv : f⁻¹ ≠ f := fun e => M4Base.sq_ne_one (M4Cfg.toM4Base h) (by
  rw [<- hff]
  calc f * f = f⁻¹ * f := by rw [e]
   _ = 1 := inv_mul_cancel f)
 have hxP : ¬ x * f * x⁻¹ = f := by
  rw [hxf]; exact hfinv
 have hFn : (Subgroup.zpowers f).Normal := by
  refine ⟨fun n hn' g => ?_⟩
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn'; rw [<- conj_zpow]
  rcases hn g with e1 | e1 <;> rw [e1]
  ·exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers f) i
  ·exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers f)) i
 have hFc : ∀ a ∈ Subgroup.zpowers f, ∀ b ∈ Subgroup.zpowers f, a * b = b * a := by
  intro a ha b hb; obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb; exact ((Commute.refl f).zpow_zpow i j).eq
 obtain ⟨B, hBn, hFB, hBc, hBcent⟩ :=
  exists_abelian_normal_self_centralizing_ge (M4Cfg.pgroup h) hFn hFc
 have hfB : f ∈ B := hFB (Subgroup.mem_zpowers f)
 have hzB : x ^ 2 ∈ B := by
  rw [<- hf]; exact B.pow_mem hfB 2
 have hinvol : ∀ t ∈ B, t ^ 2 = 1 -> t = 1 ∨ t = x ^ 2 := by
  intro t ht ht2; by_contra hne
  let M : Subgroup H :=
   {carrier := {t | t = 1 ∨ t = x ^ 2}
    one_mem' := Or.inl rfl
    mul_mem' := by
     rintro a b (rfl | rfl) (rfl | rfl)
     ·exact Or.inl (one_mul 1)
     ·exact Or.inr (one_mul _)
     ·exact Or.inr (mul_one _)
     ·exact Or.inl (M4Base.sq_mul_sq (M4Cfg.toM4Base h))
    inv_mem' := by
     rintro a (rfl | rfl)
     ·exact Or.inl inv_one
     ·exact Or.inr (M4Base.sq_inv (M4Cfg.toM4Base h)) }
  let Ω : Subgroup H :=
   {carrier := {t | t ∈ B ∧ t ^ 2 = 1}
    one_mem' := ⟨B.one_mem, one_pow 2⟩
    mul_mem' := fun {a b} ha hb => ⟨B.mul_mem ha.1 hb.1, by
     rw [(show Commute a b from hBc a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
    inv_mem' := fun {a} ha => ⟨B.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hMn : M.Normal := ⟨fun n hn' g => by
   rcases hn' with rfl | rfl
   ·exact Or.inl (by rw [mul_one, mul_inv_cancel])
   ·exact Or.inr (by rw [hzc g, mul_inv_cancel_right])⟩
  have hΩn : Ω.Normal := ⟨fun n hn' g =>
   ⟨hBn.conj_mem n hn'.1 g, by rw [conj_pow, hn'.2, mul_one, mul_inv_cancel]⟩⟩
  have hle : M ≤ Ω := by
   rintro a (rfl | rfl)
   ·exact ⟨B.one_mem, one_pow 2⟩
   ·exact ⟨hzB, by rw [<- pow_mul]; exact M4Base.pow_four (M4Cfg.toM4Base h)⟩
  have htΩ : t ∈ Ω := ⟨ht, ht2⟩; have htM : t ∉ M := hne
  have hlt : M < Ω := SetLike.lt_iff_le_and_exists.mpr ⟨hle, t, htΩ, htM⟩
  obtain ⟨e, heΩ, heM, heQ⟩ := exists_mem_not_mem_commutator_mem_of_normal_lt (M4Cfg.pgroup h) hlt
  apply heM; refine hno e heΩ.2 (fun g => ?_)
  rcases heQ g with e1 | e1
  ·exact Or.inl (mul_inv_eq_one.mp e1)
  ·right
   rw [hzc e]; exact mul_inv_eq_iff_eq_mul.mp e1
 obtain ⟨c, hBc'⟩ := exists_zpowers_eq_of_unique_involution ((M4Cfg.pgroup h).to_subgroup B) hBc hinvol
 obtain ⟨e, he⟩ : ∃ e : ℕ, orderOf c = 2 ^ e := by
  obtain ⟨k, hk⟩ := M4Cfg.pgroup h c
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk)
  exact ⟨e, he⟩
 have hcardB : Nat.card B = 2 ^ e := by rw [hBc', Nat.card_zpowers, he]
 have he1 : 1 ≤ e := by
  by_contra hcon; have e0 : e = 0 := by omega
  rw [e0, pow_zero] at hcardB; rw [Subgroup.eq_bot_of_card_eq B hcardB] at hfB
  exact hf1 (Subgroup.mem_bot.mp hfB)
 have hHle : Nat.card H ≤ 2 ^ (2 * e - 1) := by
  rw [hBc'] at hBn hBcent; exact card_le_of_cyclic_normal_self_centralizing hBn hBcent he1 he
 have hH16 : 16 ≤ Nat.card H := by
  have hmul := (Subgroup.centralizer ({x} : Set H)).card_mul_index
  rw [M4Base.hc (M4Cfg.toM4Base h)] at hmul
  have hi0 : (Subgroup.centralizer ({x} : Set H)).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hi1 : (Subgroup.centralizer ({x} : Set H)).index ≠ 1 := by
   intro e1; have htop := Subgroup.index_eq_one.mp e1
   have hxc : ∀ g : H, g * x = x * g := fun g =>
    Subgroup.mem_centralizer_singleton_iff.mp (htop ▸ Subgroup.mem_top g)
   rcases M4Cfg.eq_one_or_eq_sq_of_central h hxc with e2 | e2
   ·exact M4Base.sq_ne_one (M4Cfg.toM4Base h) (by rw [e2, one_pow])
   ·have h1 : x * 1 = x * x := by rw [mul_one, <- pow_two, <- e2]
    exact M4Base.sq_ne_one (M4Cfg.toM4Base h) (by rw [<- mul_left_cancel h1, one_pow])
  have hi2 : 2 ≤ (Subgroup.centralizer ({x} : Set H)).index := by omega
  have h16 := Nat.mul_le_mul_left 8 hi2; omega
 have he3 : 3 ≤ e := by
  by_contra hcon; have he2 : e ≤ 2 := by omega
  have h1 : 2 ^ (2 * e - 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at h1; omega
 obtain ⟨m, hm⟩ := exists_card_eq_five_pow h5 (((act f).toMonoidHom.eqLocus (powMonoidHom 2)))
 have hUV : Nat.card (((act f).toMonoidHom.eqLocus (powMonoidHom 2))) * Nat.card (((act f).toMonoidHom.eqLocus (powMonoidHom 2))) ≤ Nat.card V := by
  have h1 : Nat.card (((act f).toMonoidHom.eqLocus (powMonoidHom 2))) ≤ Nat.card (((act f⁻¹).toMonoidHom.eqLocus (powMonoidHom 2))) :=
   Nat.card_le_card_of_injective
    (fun v => (⟨act x (v : V), (hout x hxP).1 _ v.2⟩ : ((act f⁻¹).toMonoidHom.eqLocus (powMonoidHom 2))))
    (fun a b hab => Subtype.ext ((act x).injective (congrArg Subtype.val hab)))
  have h2 : Nat.card (((act f).toMonoidHom.eqLocus (powMonoidHom 2))) * Nat.card (((act f⁻¹).toMonoidHom.eqLocus (powMonoidHom 2))) ≤ Nat.card V := by
   rw [<- Nat.card_prod]
   refine Nat.card_le_card_of_injective
    (fun p : ((act f).toMonoidHom.eqLocus (powMonoidHom 2)) × ((act f⁻¹).toMonoidHom.eqLocus (powMonoidHom 2)) => (p.1 : V) * (p.2 : V)) ?_
   rintro ⟨a, b⟩ ⟨a', b'⟩ hab
   obtain ⟨e1, e2⟩ := eq_of_mul_eq_mul_of_disjoint _ _ hd a.2 a'.2 b.2 b'.2 hab
   exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
  exact (Nat.mul_le_mul_left _ h1).trans h2
 have hm1 : 1 ≤ m := by
  have hex : ∃ a : V, a ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom 2)) ∧ a ≠ 1 := by
   obtain ⟨w, hw1, -, -⟩ := M4Cfg.exists_eigen_pos h
   have hfe : ∀ v : V, act f (act f v) = v⁻¹ := fun v => by
    rw [<- act_mul_apply, hff, M4Cfg.act_sq h]
   obtain ⟨p, q, hp, hq, hpq⟩ := exists_two_three_decomposition h5 (e := act f) hfe w
   by_cases hp1 : p = 1
   ·refine ⟨act x q, (hout x hxP).2 _ (act_inv_eq_sq_of_act_eq_cube (h5 q) hq), fun e1 => ?_⟩
    have hq1 : q = 1 := (act x).injective (e1.trans (map_one (act x)).symm)
    exact hw1 (by rw [hpq, hp1, hq1, one_mul])
   ·exact ⟨p, hp, hp1⟩
  obtain ⟨a, ha, ha1⟩ := hex
  have h5le := five_le_card_of_mem h5 (((act f).toMonoidHom.eqLocus (powMonoidHom 2))) ha ha1
  by_contra hcon; have m0 : m = 0 := by omega
  rw [hm, m0, pow_zero] at h5le; omega
 have hdvd : 2 ^ e ∣ 5 ^ m - 1 := by
  have hfree := card_dvd_card_of_free act B (fun v => v ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom 2)) ∧ v ≠ 1)
   (fun g hg v hv => ⟨(hin g (by rw [hBc g hg f hfB, mul_inv_cancel_right])).1 _ hv.1,
    fun e1 => hv.2 ((act g).injective (e1.trans (map_one (act g)).symm))⟩)
   (fun g hg v hv hgv => by
    by_contra hg1; obtain ⟨k, hk⟩ := M4Cfg.pgroup h g
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk)
    have hj1 : 1 ≤ j := by
     by_contra hcon; have j0 : j = 0 := by omega
     rw [j0, pow_zero] at hj; exact hg1 (orderOf_eq_one_iff.mp hj)
    have ht2 : (g ^ 2 ^ (j - 1)) ^ 2 = 1 := by
     rw [<- pow_mul, <- pow_succ, Nat.sub_add_cancel hj1, <- hj]; exact pow_orderOf_eq_one g
    have ht1 : g ^ 2 ^ (j - 1) ≠ 1 := by
     intro e1; have hdv := orderOf_dvd_of_pow_eq_one e1; rw [hj] at hdv
     have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hdv
     omega
    have htz : g ^ 2 ^ (j - 1) = x ^ 2 :=
     (hinvol _ (B.pow_mem hg _) ht2).resolve_left ht1
    have hfix := act_pow_eq_self act hgv (2 ^ (j - 1)); rw [htz, M4Cfg.act_sq h] at hfix
    exact hv.2 (eq_one_of_inv_eq_self_of_pow_five (h5 v) hfix))
  have hc1 := card_subtype_mem_ne_one (((act f).toMonoidHom.eqLocus (powMonoidHom 2)))
  rw [hcardB] at hfree
  have hc2 : Nat.card {v : V // v ∈ ((act f).toMonoidHom.eqLocus (powMonoidHom 2)) ∧ v ≠ 1} = 5 ^ m - 1 := by omega
  rw [hc2] at hfree; exact hfree
 have hdm := two_pow_dvd_of_two_pow_dvd_five_pow_sub_one he3 hm1 hdvd
 have hmge : 2 ^ (e - 2) ≤ m := Nat.le_of_dvd (by omega) hdm
 have hlt := card_lt_card_sq_of_modCfg (M4Base.cfg (M4Cfg.toM4Base h)) (M4Cfg.pgroup h)
 rw [hm] at hUV
 have key : 16 * 5 ^ m < 11 * 2 ^ (2 * e - 1) := by
  by_contra hcon; have hge : 11 * 2 ^ (2 * e - 1) ≤ 16 * 5 ^ m := not_lt.mp hcon
  have h1 := Nat.mul_le_mul hHle hHle; have h2 := Nat.mul_le_mul hge hge; nlinarith
 rcases Nat.lt_or_ge e 4 with he4 | he4
 ·have e3 : e = 3 := by omega
  rw [e3] at key hmge
  have h25 : 5 ^ 2 ≤ 5 ^ m := Nat.pow_le_pow_right (by norm_num) (by simpa using hmge)
  norm_num at key h25; omega
 ·have h1 := eleven_mul_two_pow_le he4
  have h2 : 5 ^ 2 ^ (e - 2) ≤ 5 ^ m := Nat.pow_le_pow_right (by norm_num) hmge
  omega
/-- **M4 for 2-groups, irreducible case.** No module configuration on an irreducible module
with `H` a 2-group, `x` of order four whose centraliser has order eight and contains an
involution `s` outside `⟨x⟩`. -/
theorem false_of_modCfg_two_group_of_irreducible {H : Type} [Group H] [Finite H] {V : Type}
  [CommGroup V] [Finite V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x)
  (hH : IsPGroup 2 H)
  (hirr : ∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W -> act h w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (hx : orderOf x = 4) (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 8) (s : H)
  (hs : s ∈ Subgroup.centralizer ({x} : Set H)) (hsx : s ∉ Subgroup.zpowers x)
  (hs2 : s ^ 2 = 1) : False := by
 have h : Cfg.2.2 H V act x s := M4Cfg.intro (M4Base.intro hcfg hx hc hs hsx hs2) hH hirr
 rcases M4Cfg.exists_normal_four_cases h with h1 | h1 | h1 | ⟨f, hf, hxf, hn⟩ | ⟨f, hf, hxf, hn, hno⟩
 ·exact M4Cfg.false_of_normal_s h h1
 ·exact M4Cfg.false_of_normal_xs h h1
 ·exact M4Cfg.false_of_normal_x h h1
 ·exact M4Cfg.false_of_twisted_involution h hf hxf hn
 ·exact M4Cfg.false_of_twisted_four h hf hxf hn hno
end M4

-- ===== Block =====

section Block
theorem ModCfg.card_four_dvd_orderOf_lt {H : Type} [Group H] {V : Type} [CommGroup V]
  {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) :
  16 * Nat.card {h : H // 4 ∣ orderOf h} < 11 * Nat.card H := by
 obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hT3⟩ := ModCfg.out hcfg
 exact hT3 H (MonoidHom.id H) Function.surjective_id
theorem conj_pow_eq_pow_pow {G : Type*} [Group G] {g u : G} {k : ℕ} (h : g * u * g⁻¹ = u ^ k)
  (m : ℕ) : g ^ m * u * (g ^ m)⁻¹ = u ^ (k ^ m) := by
 induction m with
 | zero => simp
 | succ m ih =>
  calc g ^ (m + 1) * u * (g ^ (m + 1))⁻¹ = g ^ m * (g * u * g⁻¹) * (g ^ m)⁻¹ := by
        rw [pow_succ]; group
   _ = (g ^ m * u * (g ^ m)⁻¹) ^ k := by rw [h, conj_pow]
   _ = u ^ (k ^ (m + 1)) := by rw [ih, <- pow_mul, pow_succ]
end Block

-- ===== M8 =====

section M8
theorem card_mul_card_le_of_coset_key {H : Type*} [Group H] [Finite H] (Q : Subgroup H) (z : H)
  (key : ∀ h : H, ∃ q₀ ∈ Q, ∀ q ∈ Q, ¬ 4 ∣ orderOf (h * q) -> q₀ * q = 1 ∨ q₀ * q = z) :
  Nat.card Q * Nat.card {h : H // ¬ 4 ∣ orderOf h} ≤ 2 * Nat.card H := by
 classical
 choose q₀ hq₀ hq₀' using key
 let ψ : {h : H // ¬ 4 ∣ orderOf h} × Q -> H × Bool := fun p =>
  (p.1.1 * (p.2 : H)⁻¹, decide (q₀ (p.1.1 * (p.2 : H)⁻¹) * (p.2 : H) = 1))
 have hψ : Function.Injective ψ := by
  rintro ⟨⟨b, hb⟩, ⟨q, hq⟩⟩ ⟨⟨b', hb'⟩, ⟨q', hq'⟩⟩ he
  have h1 : b * q⁻¹ = b' * q'⁻¹ := congrArg Prod.fst he
  have h2 : decide (q₀ (b * q⁻¹) * q = 1) = decide (q₀ (b' * q'⁻¹) * q' = 1) :=
   congrArg Prod.snd he
  have hq1 := hq₀' (b * q⁻¹) q hq (by rw [inv_mul_cancel_right]; exact hb)
  have hq2 := hq₀' (b' * q'⁻¹) q' hq' (by rw [inv_mul_cancel_right]; exact hb')
  rw [<- h1] at hq2 h2; rw [decide_eq_decide] at h2
  have hqq : q = q' := by
   rcases hq1 with e1 | e1
   ·exact mul_left_cancel (e1.trans (h2.mp e1).symm)
   ·rcases hq2 with e2 | e2
    ·exact mul_left_cancel ((h2.mpr e2).trans e2.symm)
    ·exact mul_left_cancel (e1.trans e2.symm)
  subst hqq; have hbb : b = b' := mul_right_cancel h1; subst hbb; rfl
 have hcard := Nat.card_le_card_of_injective ψ hψ
 rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  at hcard
 calc Nat.card Q * Nat.card {h : H // ¬ 4 ∣ orderOf h}
   = Nat.card {h : H // ¬ 4 ∣ orderOf h} * Nat.card Q := mul_comm _ _
  _ ≤ Nat.card H * 2 := hcard
  _ = 2 * Nat.card H := mul_comm _ _
theorem exists_sylow_quaternion_of_self_centralizing_four {H : Type*} [Group H] [Finite H]
  {V : Type*} [CommGroup V] (act : H →* MulAut V) (hinj : Function.Injective act)
  (hr : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) (h5 : ∀ v : V, v ^ 5 = 1)
  (hRAT : ∀ (h : H) (v : V), act h v = v -> ∀ k : ℕ, k.Coprime (orderOf h) -> ∀ l : ℕ,
   l.Coprime 5 -> ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l)
  {x : H} (hx : orderOf x = 4)
  (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 4) :
  ∃ (P : Sylow 2 H) (q : H), x ∈ P ∧ Nat.card P = 8 ∧ q ∈ P ∧ orderOf q = 4 ∧
   q ∉ Subgroup.zpowers x := by
 classical
 have hx4 : x ^ 4 = 1 := hx ▸ pow_orderOf_eq_one x
 have hCx : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x :=
  (Subgroup.eq_of_le_of_card_ge
   (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
   (by rw [hc, Nat.card_zpowers, hx])).symm
 obtain ⟨P, hxP, hP8, hPord⟩ := exists_sylow_two_card_eight_of_self_centralizing_four hr hx hc
 have step2 : ∀ v : V, v ≠ 1 -> ∃ y ∈ P, orderOf y = 4 ∧ ∃ (k : H) (n : ℕ),
   act y (act k v) = (act k v) ^ n ∧ act (y ^ 2) (act k v) ≠ act k v := by
  intro v hv
  obtain ⟨g₁, -, hg₁⟩ := hRAT 1 v (act_one_apply act v) 1 (Nat.coprime_one_left _) 2 (by decide)
  obtain ⟨g, a, n, hga, hgn, hg2⟩ := exists_two_power_element_of_act_eq_sq act (h5 v) hg₁
  obtain ⟨k, hk⟩ := exists_conj_mem_sylow P
   (IsPGroup.of_card (n := a) (by rw [Nat.card_zpowers, hga]) :
    IsPGroup 2 (Subgroup.zpowers g))
  have hkv : act k v ≠ 1 := fun h => hv ((map_eq_one_iff (act k) (MulEquiv.injective _)).mp h)
  have hy2 : act ((k * g * k⁻¹) ^ 2) (act k v) = (act k v)⁻¹ := by
   rw [conj_pow, act_conj_apply, hg2, map_inv]
  have hne : act ((k * g * k⁻¹) ^ 2) (act k v) ≠ act k v := by
   rw [hy2]; exact fun h => hkv (eq_one_of_inv_eq_self_of_pow_five (h5 _) h)
  refine ⟨k * g * k⁻¹, hk, ?_, k, n, ?_, hne⟩
  ·refine orderOf_eq_four_of_dvd_eight (hPord _ hk).1 (hPord _ hk).2 (fun h => hne ?_)
   rw [h, act_one_apply]
  ·rw [act_conj_apply, hgn, map_pow]
 by_cases hQ : ∃ q ∈ P, orderOf q = 4 ∧ q ∉ Subgroup.zpowers x
 ·obtain ⟨q, hqP, hq4, hqx⟩ := hQ
  exact ⟨P, q, hxP, hP8, hqP, hq4, hqx⟩
 ·exfalso
  have hD : ∀ y ∈ P, orderOf y = 4 -> y ∈ Subgroup.zpowers x := fun y hy h4 =>
   by_contra fun h => hQ ⟨y, hy, h4, h⟩
  have hstab : ∀ v : V, v ≠ 1 -> ∀ s : H, act s v = v -> s = 1 := by
   intro v hv s hs; obtain ⟨y, hyP, hy4, k, n, hyw, hy2w⟩ := step2 v hv
   have hyx : y ∈ Subgroup.zpowers x := hD y hyP hy4
   have hzy : Subgroup.zpowers y = Subgroup.zpowers x :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hyx)
     (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy4])
   have hcy : ∀ h : H, y * h = h * y -> h ∈ Subgroup.zpowers y := by
    intro h hh
    have hxy : x ∈ Subgroup.zpowers y := by
     rw [hzy]; exact Subgroup.mem_zpowers x
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hxy; rw [hzy, <- hCx]
    apply Subgroup.mem_centralizer_singleton_iff.mpr; rw [<- hi]
    exact (Commute.zpow_right (show Commute h y from hh.symm) i)
   have h1 := eq_one_of_act_eq_self_of_self_centralizing act hRAT hy4 hcy hyw hy2w
    (k * s * k⁻¹) (by rw [act_conj_apply, hs])
   exact conj_eq_one_iff.mp h1
  obtain ⟨s, hsP, hsx⟩ : ∃ s ∈ P, s ∉ Subgroup.zpowers x := by
   by_contra hall
   have hle : (P : Subgroup H) ≤ Subgroup.zpowers x := fun s hs =>
    by_contra fun h => hall ⟨s, hs, h⟩
   have hcard := Subgroup.card_le_of_le hle; rw [Nat.card_zpowers, hx] at hcard
   have hP8' : Nat.card (P : Subgroup H) = 8 := hP8; omega
  have hs1 : s ≠ 1 := fun h => hsx (h ▸ Subgroup.one_mem _)
  have hs2 : orderOf s = 2 := by
   have hd := (hPord s hsP).1; have h8 := (hPord s hsP).2
   have h4 : orderOf s ≠ 4 := fun h => hsx (hD s hsP h)
   have h1 : orderOf s ≠ 1 := fun h => hs1 (orderOf_eq_one_iff.mp h)
   have hle := Nat.le_of_dvd (by decide : 0 < 8) hd
   have hpos := orderOf_pos s; interval_cases m : orderOf s <;> omega
  have hfree : ∀ t : H, t ≠ 1 -> ∀ v : V, act t v = v -> v = 1 := by
   intro t ht v htv; by_contra hv; exact ht (hstab v hv t htv)
  have hx21 : x ^ 2 ≠ 1 := fun h => by
   have hd := orderOf_dvd_of_pow_eq_one h; rw [hx] at hd; omega
  have hsinv : ∀ v : V, act s v = v⁻¹ :=
   act_eq_inv_of_sq_eq_one act (hs2 ▸ pow_orderOf_eq_one s) (hfree s hs1)
  have hxinv : ∀ v : V, act (x ^ 2) v = v⁻¹ :=
   act_eq_inv_of_sq_eq_one act (by rw [<- pow_mul]; exact hx4) (hfree _ hx21)
  have hsx2 : s = x ^ 2 := by
   apply hinj; apply MulEquiv.ext; intro v; rw [hsinv, hxinv]
  exact hsx (hsx2 ▸ Subgroup.npow_mem_zpowers x 2)
theorem card_mul_card_not_four_dvd_orderOf_le_of_commuting {H : Type*} [Group H] [Finite H]
  (K₁ K₂ : Subgroup H) (hcomm : ∀ a ∈ K₁, ∀ b ∈ K₂, a * b = b * a)
  (hint : ∀ h : H, h ∈ K₁ -> h ∈ K₂ -> h = 1)
  (hdec : ∀ h : H, ∃ b ∈ K₂, ∃ r : ℕ, ∀ q ∈ K₂, ∃ a ∈ K₁, (h * q) ^ r = a * (b * q))
  {Q' : Type*} [Group Q'] (f : K₂ →* Q') (P : Subgroup K₂) (z : K₂)
  (hfinj : ∀ p ∈ P, ∀ p' ∈ P, f p = f p' -> p = p')
  (hfsurj : ∀ k : K₂, ∃ p ∈ P, f p = f k)
  (hquat : ∀ p ∈ P, ¬ 4 ∣ orderOf p -> p = 1 ∨ p = z) :
  Nat.card P * Nat.card {h : H // ¬ 4 ∣ orderOf h} ≤ 2 * Nat.card H := by
 have hpow : ∀ a ∈ K₁, ∀ b ∈ K₂, ∀ m : ℕ, (a * b) ^ m = 1 -> b ^ m = 1 := by
  intro a ha b hb m hm; rw [(show Commute a b from hcomm a ha b hb).mul_pow] at hm
  have h1 : b ^ m = (a ^ m)⁻¹ := eq_inv_of_mul_eq_one_right hm
  exact hint _ (by rw [h1]; exact K₁.inv_mem (K₁.pow_mem ha m)) (K₂.pow_mem hb m)
 have hford : ∀ p ∈ P, orderOf (f p) = orderOf p := by
  intro p hp
  have h := orderOf_injective (f.comp P.subtype)
   (fun a b he => Subtype.ext (hfinj a a.2 b b.2 he)) ⟨p, hp⟩
  rw [Subgroup.orderOf_mk] at h; exact h
 have key : ∀ h : H, ∃ q₀ ∈ P.map K₂.subtype, ∀ q ∈ P.map K₂.subtype,
   ¬ 4 ∣ orderOf (h * q) -> q₀ * q = 1 ∨ q₀ * q = (z : H) := by
  intro h; obtain ⟨b, hb, r, hbr⟩ := hdec h; obtain ⟨p₀, hp₀, hfp₀⟩ := hfsurj ⟨b, hb⟩
  refine ⟨(p₀ : H), ⟨p₀, hp₀, rfl⟩, ?_⟩; rintro _ ⟨p, hp, rfl⟩ hnd
  obtain ⟨a, ha, he⟩ := hbr (p : H) p.2
  have h1 : (b * (p : H)) ^ orderOf (h * (p : H)) = 1 := by
   apply hpow a ha (b * (p : H)) (K₂.mul_mem hb p.2)
   rw [<- he, <- pow_mul, mul_comm r, pow_mul, pow_orderOf_eq_one, one_pow]
  have hd1 : orderOf ((⟨b, hb⟩ : K₂) * p) ∣ orderOf (h * (p : H)) := by
   rw [<- Subgroup.orderOf_coe]; exact orderOf_dvd_of_pow_eq_one h1
  have hd2 : orderOf (p₀ * p) ∣ orderOf ((⟨b, hb⟩ : K₂) * p) := by
   rw [<- hford (p₀ * p) (P.mul_mem hp₀ hp), map_mul, hfp₀, <- map_mul]; exact orderOf_map_dvd f _
  rcases hquat (p₀ * p) (P.mul_mem hp₀ hp) (fun h4 => hnd (h4.trans (hd2.trans hd1)))
   with h' | h'
  ·exact Or.inl (congrArg Subtype.val h')
  ·exact Or.inr (congrArg Subtype.val h')
 have hcount := card_mul_card_le_of_coset_key (P.map K₂.subtype) (z : H) key
 have hcard : Nat.card (P.map K₂.subtype) = Nat.card P :=
  Nat.card_congr (Subgroup.equivMapOfInjective P K₂.subtype Subtype.val_injective).symm.toEquiv
 rw [hcard] at hcount; exact hcount
theorem false_of_split_index_two {H : Type} [Group H] [Finite H] [Group.IsSolvable H]
  {V : Type} [CommGroup V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x)
  (hx : orderOf x = 8) (H₁ : Subgroup H) (hidx : H₁.index = 2) (hxH : x ∉ H₁)
  (V₁ : Subgroup V) (hinv : ∀ h ∈ H₁, ∀ v ∈ V₁, act h v ∈ V₁)
  (hdisj : ∀ v ∈ V₁, act x v ∈ V₁ -> v = 1)
  (hsum : ∀ v : V, ∃ a ∈ V₁, ∃ b ∈ V₁, v = a * act x b)
  (hsplit : ∀ h ∈ H₁, ∃ k₁ ∈ H₁, ∃ k₂ ∈ H₁, (∀ v ∈ V₁, act k₁ v = v) ∧
   (∀ v ∈ V₁, act k₂ (act x v) = act x v) ∧ h = k₁ * k₂) : False := by
 classical
 have hinjact := ModCfg.injective hcfg; have hr := ModCfg.isRational hcfg
 have h5 := ModCfg.pow_five hcfg; have hT3 := ModCfg.card_four_dvd_orderOf_lt hcfg
 have hcfg' := hcfg
 obtain ⟨-, -, hprimes, -, hnt, -, -, hfpf, hc8, hRAT, -, -⟩ := ModCfg.out hcfg'
 have hH₁n : H₁.Normal := Subgroup.normal_of_index_eq_two hidx
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hxx : x * x ∈ H₁ := (Subgroup.mul_mem_iff_of_index_two hidx).mpr Iff.rfl
 have hxi : x⁻¹ ∉ H₁ := fun h => hxH (inv_mem_iff.mp h)
 have hout : ∀ g : H, g ∉ H₁ -> x⁻¹ * g ∈ H₁ := fun g hg =>
  (Subgroup.mul_mem_iff_of_index_two hidx).mpr
   ⟨fun h => absurd h hxi, fun h => absurd h hg⟩
 let K₁ : Subgroup H :=
  {carrier := {h | h ∈ H₁ ∧ ∀ v ∈ V₁, act h v = v}
   one_mem' := ⟨H₁.one_mem, fun v _ => act_one_apply act v⟩
   mul_mem' := fun {a b} ha hb => ⟨H₁.mul_mem ha.1 hb.1, fun v hv => by
    rw [act_mul_apply, hb.2 v hv, ha.2 v hv]⟩
   inv_mem' := fun {a} ha => ⟨H₁.inv_mem ha.1, fun v hv => act_inv_apply_eq (ha.2 v hv)⟩ }
 let K₂ : Subgroup H :=
  {carrier := {h | h ∈ H₁ ∧ ∀ v ∈ V₁, act h (act x v) = act x v}
   one_mem' := ⟨H₁.one_mem, fun v _ => act_one_apply act _⟩
   mul_mem' := fun {a b} ha hb => ⟨H₁.mul_mem ha.1 hb.1, fun v hv => by
    rw [act_mul_apply, hb.2 v hv, ha.2 v hv]⟩
   inv_mem' := fun {a} ha => ⟨H₁.inv_mem ha.1, fun v hv => act_inv_apply_eq (ha.2 v hv)⟩ }
 have hswapV : ∀ g : H, g ∉ H₁ -> ∀ v ∈ V₁, ∃ v' ∈ V₁, act g v = act x v' := by
  intro g hg v hv; refine ⟨act (x⁻¹ * g) v, hinv _ (hout g hg) v hv, ?_⟩
  rw [<- act_mul_apply, mul_inv_cancel_left]
 have hH₁V₂ : ∀ h ∈ H₁, ∀ v ∈ V₁, ∃ v' ∈ V₁, act h (act x v) = act x v' := by
  intro h hh v hv
  refine ⟨act (x⁻¹ * h * x) v,
   hinv _ (by simpa [inv_inv] using hH₁n.conj_mem h hh x⁻¹) v hv, ?_⟩
  have e : x * (x⁻¹ * h * x) = h * x := by group
  rw [<- act_mul_apply, <- act_mul_apply, e]
 have hx2V : ∀ v ∈ V₁, act x (act x v) ∈ V₁ := fun v hv => by
  rw [<- act_mul_apply]; exact hinv _ hxx v hv
 have : Nontrivial V := hnt
 obtain ⟨v₁, hv₁, hv₁1⟩ : ∃ v ∈ V₁, v ≠ 1 := by
  obtain ⟨v, hv⟩ := exists_ne (1 : V); obtain ⟨a, ha, b, hb, hab⟩ := hsum v; by_cases ha1 : a = 1
  ·refine ⟨b, hb, fun hb1 => hv ?_⟩
   rw [hab, ha1, hb1, map_one, one_mul]
  ·exact ⟨a, ha, ha1⟩
 have hmemH₁ : ∀ g : H, ∀ v ∈ V₁, v ≠ 1 -> act g v ∈ V₁ -> g ∈ H₁ := by
  intro g v hv hv1 hgv; by_contra hg; obtain ⟨v', hv', he⟩ := hswapV g hg v hv; rw [he] at hgv
  have h1 := hdisj v' hv' hgv; rw [h1, map_one] at he
  exact hv1 ((act g).injective (he.trans (map_one (act g)).symm))
 have hmemH₁' : ∀ g : H, ∀ v ∈ V₁, v ≠ 1 -> ∀ v'' ∈ V₁, act g (act x v) = act x v'' →
   g ∈ H₁ := by
  intro g v hv hv1 v'' hv'' hgv; by_contra hg; obtain ⟨v', hv', he⟩ := hH₁V₂ _ (hout g hg) v hv
  have h2 : act g (act x v) = act x (act x v') := by
   rw [<- he, <- act_mul_apply act x, mul_inv_cancel_left]
  have h3 : act x v'' ∈ V₁ := by
   rw [<- hgv, h2]; exact hx2V v' hv'
  have h4 := hdisj v'' hv'' h3; rw [h4, map_one] at hgv
  have h5' : act x v = 1 := (act g).injective (hgv.trans (map_one (act g)).symm)
  exact hv1 ((act x).injective (h5'.trans (map_one (act x)).symm))
 have hint : ∀ h : H, h ∈ K₁ -> h ∈ K₂ -> h = 1 := by
  intro h h1 h2; apply hinjact; apply MulEquiv.ext; intro v; obtain ⟨a, ha, b, hb, rfl⟩ := hsum v
  rw [map_one, MulAut.one_apply, map_mul, h1.2 a ha, h2.2 b hb]
 have hcomm : ∀ a ∈ K₁, ∀ b ∈ K₂, a * b = b * a := by
  intro a ha b hb; apply hinjact; apply MulEquiv.ext; intro v
  obtain ⟨u, hu, w, hw, rfl⟩ := hsum v; obtain ⟨w', hw', hw'e⟩ := hH₁V₂ a ha.1 w hw
  rw [act_mul_apply, act_mul_apply, map_mul, map_mul, map_mul, map_mul,
   ha.2 u hu, hb.2 w hw, ha.2 _ (hinv b hb.1 u hu), hw'e, hb.2 w' hw']
 have huniq : ∀ a ∈ K₁, ∀ b ∈ K₂, ∀ a' ∈ K₁, ∀ b' ∈ K₂, a * b = a' * b' →
   a = a' ∧ b = b' := by
  intro a ha b hb a' ha' b' hb' he
  have h1 : a'⁻¹ * a = b' * b⁻¹ := by
   calc a'⁻¹ * a = a'⁻¹ * (a * b) * b⁻¹ := by group
    _ = a'⁻¹ * (a' * b') * b⁻¹ := by rw [he]
    _ = b' * b⁻¹ := by group
  have h2 : a'⁻¹ * a = 1 := hint _ (K₁.mul_mem (K₁.inv_mem ha') ha)
   (by rw [h1]; exact K₂.mul_mem hb' (K₂.inv_mem hb))
  refine ⟨(inv_mul_eq_one.mp h2).symm, ?_⟩; rw [h2] at h1; exact (mul_inv_eq_one.mp h1.symm).symm
 have hconjK : ∀ g : H, g ∉ H₁ -> ∀ k ∈ K₂, g⁻¹ * k * g ∈ K₁ := by
  intro g hg k hk; refine ⟨by simpa [inv_inv] using hH₁n.conj_mem k hk.1 g⁻¹, fun v hv => ?_⟩
  obtain ⟨v', hv', he⟩ := hswapV g hg v hv
  rw [act_mul_apply, act_mul_apply, he, hk.2 v' hv', <- he]; exact act_inv_apply_eq rfl
 have hsplit' : ∀ g ∈ H₁, ∃ g₁ ∈ K₁, ∃ g₂ ∈ K₂, g = g₁ * g₂ := by
  intro g hg; obtain ⟨g₁, hg₁H, g₂, hg₂H, h1, h2, he⟩ := hsplit g hg
  exact ⟨g₁, ⟨hg₁H, h1⟩, g₂, ⟨hg₂H, h2⟩, he⟩
 have hconj₂ : ∀ g₁ ∈ K₁, ∀ g₂ ∈ K₂, ∀ k ∈ K₂,
   g₁ * g₂ * k * (g₁ * g₂)⁻¹ = g₂ * k * g₂⁻¹ := by
  intro g₁ hg₁ g₂ hg₂ k hk
  have hc : g₁ * (g₂ * k * g₂⁻¹) = (g₂ * k * g₂⁻¹) * g₁ :=
   hcomm g₁ hg₁ _ (K₂.mul_mem (K₂.mul_mem hg₂ hk) (K₂.inv_mem hg₂))
  calc g₁ * g₂ * k * (g₁ * g₂)⁻¹ = g₁ * (g₂ * k * g₂⁻¹) * g₁⁻¹ := by group
   _ = g₂ * k * g₂⁻¹ := by rw [hc, mul_inv_cancel_right]
 obtain ⟨k₁, hk₁, ū, hū, hxxe⟩ := hsplit' (x * x) hxx
 have hx2e : x ^ 2 = k₁ * ū := by
  rw [pow_two]; exact hxxe
 have hk₁ū : Commute k₁ ū := hcomm k₁ hk₁ ū hū
 have hūact : ∀ v ∈ V₁, act ū v = act x (act x v) := by
  intro v hv; rw [<- act_mul_apply, hxxe, act_mul_apply, hk₁.2 _ (hinv ū hū.1 v hv)]
 have hūfpf : ∀ v ∈ V₁, act ū v = v -> v = 1 := by
  intro v hv he; rw [hūact v hv] at he
  have hfix : act x (v * act x v) = v * act x v := by rw [map_mul, he, mul_comm]
  have h2 : act x v = v⁻¹ := eq_inv_of_mul_eq_one_right (hfpf _ hfix)
  exact hdisj v hv (by rw [h2]; exact V₁.inv_mem hv)
 have hpowK₂ : ∀ a ∈ K₁, ∀ b ∈ K₂, ∀ m : ℕ, (a * b) ^ m = 1 -> b ^ m = 1 := by
  intro a ha b hb m hm; rw [(show Commute a b from hcomm a ha b hb).mul_pow] at hm
  have h1 : b ^ m = (a ^ m)⁻¹ := eq_inv_of_mul_eq_one_right hm
  exact hint _ (by rw [h1]; exact K₁.inv_mem (K₁.pow_mem ha m)) (K₂.pow_mem hb m)
 have hū4 : ū ^ 4 = 1 := by
  apply hpowK₂ k₁ hk₁ ū hū 4; rw [<- hx2e, <- pow_mul]; exact hx8
 have hū2 : ū ^ 2 ≠ 1 := by
  intro h
  have hx4 : x ^ 4 = k₁ ^ 2 := by
   calc x ^ 4 = (x ^ 2) ^ 2 := pow_mul x 2 2
    _ = k₁ ^ 2 * ū ^ 2 := by rw [hx2e, hk₁ū.mul_pow]
    _ = k₁ ^ 2 := by rw [h, mul_one]
  have hfixV₁ : ∀ v ∈ V₁, act (x ^ 4) v = v := fun v hv => by
   rw [hx4]; exact (K₁.pow_mem hk₁ 2).2 v hv
  have h1 : x ^ 4 = 1 := by
   apply hinjact; apply MulEquiv.ext; intro v; obtain ⟨a, ha, b, hb, rfl⟩ := hsum v
   have hcomm4 : act (x ^ 4) (act x b) = act x (act (x ^ 4) b) := by
    rw [<- act_mul_apply, <- act_mul_apply, <- pow_succ, <- pow_succ']
   rw [map_one, MulAut.one_apply, map_mul, hfixV₁ a ha, hcomm4, hfixV₁ b hb]
  have hd := orderOf_dvd_of_pow_eq_one h1; rw [hx] at hd; omega
 have hūo : orderOf ū = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) hū2 hū4
 have hCx : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x :=
  (Subgroup.eq_of_le_of_card_ge
   (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
   (by rw [Nat.card_zpowers, hx]; exact hc8)).symm
 have hcentū : ∀ c ∈ K₂, c * ū = ū * c -> c ∈ Subgroup.zpowers ū := by
  intro c hc hcū; have hc'' : x * c * x⁻¹ ∈ K₁ := by simpa [inv_inv] using hconjK x⁻¹ hxi c hc
  have hx2c : x ^ 2 * c = c * x ^ 2 := by
   calc x ^ 2 * c = k₁ * (ū * c) := by rw [hx2e, mul_assoc]
    _ = k₁ * (c * ū) := by rw [hcū]
    _ = c * k₁ * ū := by rw [<- mul_assoc, hcomm k₁ hk₁ c hc]
    _ = c * x ^ 2 := by rw [hx2e, mul_assoc]
  have hh : x * (x * c * x⁻¹ * c) * x⁻¹ = x * c * x⁻¹ * c := by
   calc x * (x * c * x⁻¹ * c) * x⁻¹ = (x ^ 2 * c) * (x ^ 2)⁻¹ * (x * c * x⁻¹) := by
         rw [pow_two]; group
    _ = c * (x * c * x⁻¹) := by rw [hx2c, mul_inv_cancel_right]
    _ = x * c * x⁻¹ * c := (hcomm _ hc'' c hc).symm
  have hmem : x * c * x⁻¹ * c ∈ Subgroup.zpowers x := by
   rw [<- hCx]
   exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hh).symm
  obtain ⟨i, -, hie⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hx]; decide) hmem
  have hprodH : x * c * x⁻¹ * c ∈ H₁ := H₁.mul_mem hc''.1 hc.1
  rcases Nat.even_or_odd' i with ⟨j, hj | hj⟩
  ·rw [hj, pow_mul, hx2e, hk₁ū.mul_pow] at hie
   obtain ⟨-, h2⟩ := huniq _ (K₁.pow_mem hk₁ j) _ (K₂.pow_mem hū j) _ hc'' _ hc hie; rw [<- h2]
   exact Subgroup.npow_mem_zpowers ū j
  ·exfalso
   apply hxH
   have h1 : (x ^ 2) ^ j * x ∈ H₁ := by
    rw [<- pow_mul, <- pow_succ, <- hj, hie]; exact hprodH
   have h2 : (x ^ 2) ^ j ∈ H₁ := by
    rw [pow_two]; exact H₁.pow_mem hxx j
   have h3 := H₁.mul_mem (H₁.inv_mem h2) h1; rwa [inv_mul_cancel_left] at h3
 have hcentK : Subgroup.centralizer ({(⟨ū, hū⟩ : K₂)} : Set K₂) =
   Subgroup.zpowers (⟨ū, hū⟩ : K₂) := by
  apply le_antisymm
  ·intro c hc
   have hc' : (c : H) * ū = ū * (c : H) :=
    congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp hc)
   obtain ⟨n, hn⟩ := hcentū c.1 c.2 hc'; have hn' : ū ^ n = (c : H) := hn
   refine Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext ?_⟩; rw [Subgroup.coe_zpow]; exact hn'
  ·exact Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
 have hūKo : orderOf (⟨ū, hū⟩ : K₂) = 4 := (Subgroup.orderOf_mk _ _).trans hūo
 have hūKc : Nat.card (Subgroup.centralizer ({(⟨ū, hū⟩ : K₂)} : Set K₂)) = 4 := by
  rw [hcentK, Nat.card_zpowers, hūKo]
 have hK₂V₁ : ∀ k ∈ K₂, ∀ v ∈ V₁, act k v ∈ V₁ := fun k hk v hv => hinv k hk.1 v hv
 have hinj₂ : Function.Injective (({ toFun := fun k => { toFun := fun w => ⟨act k.1 w.1, hK₂V₁ k.1 k.2 w.1 w.2⟩, invFun := fun w => ⟨act k.1⁻¹ w.1, hK₂V₁ _ (K₂.inv_mem k.2) w.1 w.2⟩, left_inv := fun w => Subtype.ext (by change act k.1⁻¹ (act k.1 w.1) = w.1; exact act_inv_apply_eq rfl), right_inv := fun w => Subtype.ext (by change act k.1 (act k.1⁻¹ w.1) = w.1; rw [<- act_mul_apply, mul_inv_cancel, act_one_apply]), map_mul' := fun a b => Subtype.ext (map_mul (act k.1) a.1 b.1) }, map_one' := (by apply MulEquiv.ext; intro w; apply Subtype.ext; change act (1 : K₂).1 w.1 = w.1; rw [Subgroup.coe_one, act_one_apply]), map_mul' := fun a b => (by apply MulEquiv.ext; intro w; apply Subtype.ext; change act (a * b : K₂).1 w.1 = act a.1 (act b.1 w.1); rw [Subgroup.coe_mul, act_mul_apply]) } : K₂ →* MulAut V₁)) := by
  rw [injective_iff_map_eq_one]; intro k hk
  have h1 : (k : H) ∈ K₁ := ⟨k.2.1, fun v hv => by
   have h := congrArg (fun e : MulAut V₁ => ((e ⟨v, hv⟩ : V₁) : V)) hk
   exact h⟩
  exact Subtype.ext (hint _ h1 k.2)
 have hr₂ : (∀ (r₉ : K₂) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)) := by
  intro k m hm; have hfixk : act (k : H) (act x v₁) = act x v₁ := k.2.2 v₁ hv₁
  obtain ⟨g, hg, hgv⟩ := hRAT (k : H) (act x v₁) hfixk m
   (by rwa [Subgroup.orderOf_coe]) 1 (by decide)
  rw [pow_one] at hgv; have hgH : g ∈ H₁ := hmemH₁' g v₁ hv₁ hv₁1 v₁ hv₁ hgv
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hsplit' g hgH; rw [hconj₂ g₁ hg₁ g₂ hg₂ _ k.2] at hg
  exact isConj_iff.mpr ⟨⟨g₂, hg₂⟩, Subtype.ext hg⟩
 have hprimes₂ : ∀ p : ℕ, p.Prime -> p ∣ Nat.card K₂ -> p = 2 ∨ p = 3 := fun p hp hd =>
  hprimes p hp (hd.trans K₂.card_subgroup_dvd_card)
 have h5₂ : ∀ u : V₁, u ^ 5 = 1 := fun u => Subtype.ext (h5 u)
 have hRAT₂ : ∀ (k : K₂) (v : V₁), ({ toFun := fun k => { toFun := fun w => ⟨act k.1 w.1, hK₂V₁ k.1 k.2 w.1 w.2⟩, invFun := fun w => ⟨act k.1⁻¹ w.1, hK₂V₁ _ (K₂.inv_mem k.2) w.1 w.2⟩, left_inv := fun w => Subtype.ext (by change act k.1⁻¹ (act k.1 w.1) = w.1; exact act_inv_apply_eq rfl), right_inv := fun w => Subtype.ext (by change act k.1 (act k.1⁻¹ w.1) = w.1; rw [<- act_mul_apply, mul_inv_cancel, act_one_apply]), map_mul' := fun a b => Subtype.ext (map_mul (act k.1) a.1 b.1) }, map_one' := (by apply MulEquiv.ext; intro w; apply Subtype.ext; change act (1 : K₂).1 w.1 = w.1; rw [Subgroup.coe_one, act_one_apply]), map_mul' := fun a b => (by apply MulEquiv.ext; intro w; apply Subtype.ext; change act (a * b : K₂).1 w.1 = act a.1 (act b.1 w.1); rw [Subgroup.coe_mul, act_mul_apply]) } : K₂ →* MulAut V₁) k v = v -> ∀ m : ℕ,
   m.Coprime (orderOf k) -> ∀ l : ℕ, l.Coprime 5 →
   ∃ g : K₂, g * k * g⁻¹ = k ^ m ∧ ({ toFun := fun k => { toFun := fun w => ⟨act k.1 w.1, hK₂V₁ k.1 k.2 w.1 w.2⟩, invFun := fun w => ⟨act k.1⁻¹ w.1, hK₂V₁ _ (K₂.inv_mem k.2) w.1 w.2⟩, left_inv := fun w => Subtype.ext (by change act k.1⁻¹ (act k.1 w.1) = w.1; exact act_inv_apply_eq rfl), right_inv := fun w => Subtype.ext (by change act k.1 (act k.1⁻¹ w.1) = w.1; rw [<- act_mul_apply, mul_inv_cancel, act_one_apply]), map_mul' := fun a b => Subtype.ext (map_mul (act k.1) a.1 b.1) }, map_one' := (by apply MulEquiv.ext; intro w; apply Subtype.ext; change act (1 : K₂).1 w.1 = w.1; rw [Subgroup.coe_one, act_one_apply]), map_mul' := fun a b => (by apply MulEquiv.ext; intro w; apply Subtype.ext; change act (a * b : K₂).1 w.1 = act a.1 (act b.1 w.1); rw [Subgroup.coe_mul, act_mul_apply]) } : K₂ →* MulAut V₁) g v = v ^ l := by
  intro k v hkv m hm l hl; by_cases hv1 : v = 1
  ·obtain ⟨g, hg⟩ := isConj_iff.mp (hr₂ k m hm)
   exact ⟨g, hg, by rw [hv1, map_one, one_pow]⟩
  ·have hv1' : (v : V) ≠ 1 := fun h => hv1 (Subtype.ext h)
   have hkv' : act (k : H) (v : V) = (v : V) := congrArg Subtype.val hkv
   obtain ⟨g, hg, hgv⟩ := hRAT (k : H) (v : V) hkv' m (by rwa [Subgroup.orderOf_coe]) l hl
   have hgH : g ∈ H₁ := hmemH₁ g v v.2 hv1' (by rw [hgv]; exact V₁.pow_mem v.2 l)
   obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hsplit' g hgH; rw [hconj₂ g₁ hg₁ g₂ hg₂ _ k.2] at hg
   refine ⟨⟨g₂, hg₂⟩, Subtype.ext hg, Subtype.ext ?_⟩; change act g₂ (v : V) = (v : V) ^ l
   rw [<- hgv, act_mul_apply, hg₁.2 _ (hK₂V₁ g₂ hg₂ v v.2)]
 obtain ⟨P, q, hūP, hP8, hqP, hq4, hqū⟩ :=
  exists_sylow_quaternion_of_self_centralizing_four (({ toFun := fun k => { toFun := fun w => ⟨act k.1 w.1, hK₂V₁ k.1 k.2 w.1 w.2⟩, invFun := fun w => ⟨act k.1⁻¹ w.1, hK₂V₁ _ (K₂.inv_mem k.2) w.1 w.2⟩, left_inv := fun w => Subtype.ext (by change act k.1⁻¹ (act k.1 w.1) = w.1; exact act_inv_apply_eq rfl), right_inv := fun w => Subtype.ext (by change act k.1 (act k.1⁻¹ w.1) = w.1; rw [<- act_mul_apply, mul_inv_cancel, act_one_apply]), map_mul' := fun a b => Subtype.ext (map_mul (act k.1) a.1 b.1) }, map_one' := (by apply MulEquiv.ext; intro w; apply Subtype.ext; change act (1 : K₂).1 w.1 = w.1; rw [Subgroup.coe_one, act_one_apply]), map_mul' := fun a b => (by apply MulEquiv.ext; intro w; apply Subtype.ext; change act (a * b : K₂).1 w.1 = act a.1 (act b.1 w.1); rw [Subgroup.coe_mul, act_mul_apply]) } : K₂ →* MulAut V₁)) hinj₂ hr₂
   h5₂ hRAT₂ hūKo hūKc
 obtain ⟨Q', instQ, f, hf, hQ'8, -⟩ :=
  exists_quaternion_quotient hr₂ hprimes₂ hūKo hūKc P hP8 hūP hqP hq4 hqū
 have hP8' : Nat.card (P : Subgroup K₂) = 8 := hP8
 have hnc : (⟨q, hqP⟩ : (P : Subgroup K₂)) * ⟨⟨ū, hū⟩, hūP⟩ ≠ ⟨⟨ū, hū⟩, hūP⟩ * ⟨q, hqP⟩ := by
  intro h; have h' : q * (⟨ū, hū⟩ : K₂) = ⟨ū, hū⟩ * q := congrArg Subtype.val h; apply hqū
  rw [<- hcentK]; exact Subgroup.mem_centralizer_singleton_iff.mpr h'
 obtain ⟨-, huniqP⟩ := quaternion_of_card_eight hP8' ((Subgroup.orderOf_mk _ _).trans hūKo)
  ((Subgroup.orderOf_mk _ _).trans hq4) hnc
 have hquatP : ∀ p ∈ (P : Subgroup K₂), ¬ 4 ∣ orderOf p →
   p = 1 ∨ p = (⟨ū, hū⟩ : K₂) ^ 2 := by
  intro p hp hnd; have hd := orderOf_dvd_natCard (⟨p, hp⟩ : (P : Subgroup K₂)); rw [hP8'] at hd
  obtain ⟨k, hk, ho⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 3)).mp hd
  rw [Subgroup.orderOf_mk] at ho; interval_cases k
  ·left
   have ho' : orderOf p = 1 := ho; exact orderOf_eq_one_iff.mp ho'
  ·right
   have ho' : orderOf (⟨p, hp⟩ : (P : Subgroup K₂)) = 2 := (Subgroup.orderOf_mk _ _).trans ho
   exact congrArg Subtype.val (huniqP _ ho')
  ·exact absurd (ho ▸ (dvd_refl 4 : (4 : ℕ) ∣ 2 ^ 2)) hnd
  ·exact absurd (ho ▸ (⟨2, rfl⟩ : (4 : ℕ) ∣ 2 ^ 3)) hnd
 have hker : Nat.card f.ker * 8 = Nat.card K₂ := by
  have h := f.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top, hQ'8] at h; exact h
 have h16 : ¬ 16 ∣ Nat.card K₂ := fun h => by
  have hd : 16 ∣ Nat.card (P : Subgroup K₂) := P.pow_dvd_card_of_pow_dvd_card (n := 4) h
  rw [hP8'] at hd; omega
 have hkerodd : ¬ 2 ∣ Nat.card f.ker := fun h => by omega
 have hfP : ∀ p ∈ (P : Subgroup K₂), f p = 1 -> p = 1 := by
  intro p hp hfp
  have hd1 : orderOf p ∣ 8 := by
   have h := orderOf_dvd_natCard (⟨p, hp⟩ : (P : Subgroup K₂))
   rwa [Subgroup.orderOf_mk, hP8'] at h
  have hd2 : orderOf p ∣ Nat.card f.ker := by
   have h := orderOf_dvd_natCard (⟨p, MonoidHom.mem_ker.mpr hfp⟩ : f.ker)
   rwa [Subgroup.orderOf_mk] at h
  obtain ⟨k, -, ho⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 3)).mp hd1
  have hk0 : k = 0 := by
   by_contra hne
   exact hkerodd ((show 2 ∣ orderOf p by rw [ho]; exact dvd_pow_self 2 hne).trans hd2)
  rw [hk0, pow_zero] at ho; exact orderOf_eq_one_iff.mp ho
 have hfinj : ∀ p ∈ (P : Subgroup K₂), ∀ p' ∈ (P : Subgroup K₂), f p = f p' -> p = p' := by
  intro p hp p' hp' he
  have h1 := hfP (p⁻¹ * p') (Subgroup.mul_mem _ (Subgroup.inv_mem _ hp) hp')
   (by rw [map_mul, map_inv, he, inv_mul_cancel])
  exact inv_mul_eq_one.mp h1
 have hQfin : Finite Q' := Finite.of_surjective f hf
 have hfsurj : ∀ k : K₂, ∃ p ∈ (P : Subgroup K₂), f p = f k := by
  have hbij : Function.Bijective (fun p : (P : Subgroup K₂) => f (p : K₂)) :=
   (Nat.bijective_iff_injective_and_card _).mpr
    ⟨fun a b he => Subtype.ext (hfinj a a.2 b b.2 he), by rw [hP8', hQ'8]⟩
  intro k; obtain ⟨p, hp⟩ := hbij.2 (f k); exact ⟨p, p.2, hp⟩
 have hdec : ∀ h : H, ∃ b ∈ K₂, ∃ r : ℕ, ∀ q ∈ K₂, ∃ a ∈ K₁, (h * q) ^ r = a * (b * q) := by
  intro h; by_cases hh : h ∈ H₁
  ·obtain ⟨a, ha, b, hb, rfl⟩ := hsplit' h hh
   exact ⟨b, hb, 1, fun q _ => ⟨a, ha, by rw [pow_one, mul_assoc]⟩⟩
  ·have hhh : h * h ∈ H₁ := (Subgroup.mul_mem_iff_of_index_two hidx).mpr Iff.rfl
   obtain ⟨a, ha, b, hb, he⟩ := hsplit' (h * h) hhh
   refine ⟨b, hb, 2, fun q hq => ⟨a * (h⁻¹ * q * h), K₁.mul_mem ha (hconjK h hh q hq), ?_⟩⟩
   have hcb := hcomm _ (hconjK h hh q hq) b hb
   calc (h * q) ^ 2 = (h * h) * (h⁻¹ * q * h) * q := by
         rw [pow_two]; group
    _ = a * (b * (h⁻¹ * q * h)) * q := by rw [he, mul_assoc a b]
    _ = a * ((h⁻¹ * q * h) * b) * q := by rw [hcb]
    _ = a * (h⁻¹ * q * h) * (b * q) := by group
 have hcount := card_mul_card_not_four_dvd_orderOf_le_of_commuting K₁ K₂ hcomm hint hdec f
  (P : Subgroup K₂) ((⟨ū, hū⟩ : K₂) ^ 2) hfinj hfsurj hquatP
 rw [hP8'] at hcount
 have h3 : Nat.card {h : H // 4 ∣ orderOf h} + Nat.card {h : H // ¬ 4 ∣ orderOf h} =
   Nat.card H := by
  rw [<- Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl fun h : H => 4 ∣ orderOf h)
 omega
theorem exists_involution_conj_pow_five {H : Type*} [Group H] {x : H} (hx : orderOf x = 8)
  (hC : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x) (h5 : IsConj x (x ^ 5)) :
  ∃ b : H, b ≠ 1 ∧ b ^ 2 = 1 ∧ b * x * b⁻¹ = x ^ 5 ∧ x * b * x⁻¹ = b * x ^ 4 ∧
   ∀ g : H, g ^ 2 = 1 -> g * x * g⁻¹ = x ^ 5 -> g = b ∨ g = b * x ^ 4 := by
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hmodeq : ∀ {i j : ℕ}, i ≡ j [MOD 8] -> x ^ i = x ^ j := fun h =>
  pow_eq_pow_of_modEq_of_pow_eq_one hx8 h
 have hx4 : x ^ 4 ≠ 1 := fun h => by
  have hd := orderOf_dvd_of_pow_eq_one h; rw [hx] at hd; omega
 obtain ⟨g, hg⟩ := isConj_iff.mp h5
 have hgpow : ∀ n : ℕ, g * x ^ n * g⁻¹ = x ^ (5 * n) := fun n => by
  rw [<- conj_pow, hg, <- pow_mul]
 have hg2 : g ^ 2 * x = x * g ^ 2 := by
  have h := conj_pow_eq_pow_pow hg 2; rw [hmodeq (show 5 ^ 2 ≡ 1 [MOD 8] by decide), pow_one] at h
  exact mul_inv_eq_iff_eq_mul.mp h
 have hmem : g ^ 2 ∈ Subgroup.zpowers x := by
  rw [<- hC]; exact Subgroup.mem_centralizer_singleton_iff.mpr hg2
 obtain ⟨i, hi8, hi⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hx]; decide) hmem
 rw [hx] at hi8
 have h5i : x ^ (5 * i) = x ^ i := by
  rw [<- hgpow i, hi]; exact mul_inv_eq_iff_eq_mul.mpr ((pow_succ' g 2).symm.trans (pow_succ g 2))
 have hmod := pow_eq_pow_iff_modEq.mp h5i; rw [hx] at hmod
 obtain ⟨j, hj⟩ : ∃ j, i = 2 * j := by
  interval_cases i
  ·exact ⟨0, rfl⟩
  ·exact absurd hmod (by decide)
  ·exact ⟨1, rfl⟩
  ·exact absurd hmod (by decide)
  ·exact ⟨2, rfl⟩
  ·exact absurd hmod (by decide)
  ·exact ⟨3, rfl⟩
  ·exact absurd hmod (by decide)
 have hb2 : (g * x ^ j) ^ 2 = 1 := by
  calc (g * x ^ j) ^ 2 = (g * x ^ j * g⁻¹) * g ^ 2 * x ^ j := by
        rw [pow_two, pow_two]; group
   _ = x ^ (5 * j) * x ^ (2 * j) * x ^ j := by rw [hgpow j, <- hi, hj]
   _ = 1 := by
    rw [<- pow_add, <- pow_add, show 5 * j + 2 * j + j = 8 * j by ring, pow_mul, hx8, one_pow]
 have hbx : g * x ^ j * x * (g * x ^ j)⁻¹ = x ^ 5 := by
  calc g * x ^ j * x * (g * x ^ j)⁻¹ = g * x * g⁻¹ := by group
   _ = x ^ 5 := hg
 obtain ⟨b, hbdef⟩ : ∃ b, b = g * x ^ j := ⟨_, rfl⟩; rw [<- hbdef] at hb2 hbx
 have hb1 : b ≠ 1 := by
  intro h; rw [h, one_mul, inv_one, mul_one] at hbx
  exact hx4 (mul_left_cancel (a := x) (by rw [<- pow_succ', mul_one]; exact hbx.symm))
 have hbb : b * b = 1 := by
  rw [<- pow_two]; exact hb2
 have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_left hbb
 have hxb : x * b * x⁻¹ = b * x ^ 4 := by
  have h2 : x * b = b * x ^ 5 := by
   calc x * b = b * (b * x * b⁻¹) := by rw [hbinv, <- mul_assoc, <- mul_assoc, hbb, one_mul]
    _ = b * x ^ 5 := by rw [hbx]
  exact mul_inv_eq_iff_eq_mul.mpr (by rw [mul_assoc, <- pow_succ]; exact h2)
 refine ⟨b, hb1, hb2, hbx, hxb, ?_⟩; intro g' hg'2 hg'x
 have h1 : g' * x = x ^ 5 * g' := mul_inv_eq_iff_eq_mul.mp hg'x
 have h2 : b * x ^ 5 = x * b := by
  have h : (b * x * b⁻¹) ^ 5 = b * x ^ 5 * b⁻¹ := conj_pow
  rw [hbx, <- pow_mul, hmodeq (show 5 * 5 ≡ 1 [MOD 8] by decide), pow_one] at h
  exact mul_inv_eq_iff_eq_mul.mp h.symm
 have hc : (b * g') * x = x * (b * g') := by
  calc b * g' * x = b * (g' * x) := mul_assoc _ _ _
   _ = b * x ^ 5 * g' := by rw [h1, mul_assoc]
   _ = x * (b * g') := by rw [h2, mul_assoc]
 have hmem' : b * g' ∈ Subgroup.zpowers x := by
  rw [<- hC]; exact Subgroup.mem_centralizer_singleton_iff.mpr hc
 obtain ⟨k, hk8, hk⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hx]; decide) hmem'
 rw [hx] at hk8; have hg'e : g' = b * x ^ k := by rw [hk, <- mul_assoc, hbb, one_mul]
 have h6 : x ^ (6 * k) = 1 := by
  have h : (b * x ^ k) ^ 2 = x ^ (6 * k) := by
   calc (b * x ^ k) ^ 2 = (b * x ^ k * b⁻¹) * (b * b) * x ^ k := by
         rw [pow_two]; group
    _ = x ^ (5 * k) * x ^ k := by rw [<- conj_pow, hbx, <- pow_mul, hbb, mul_one]
    _ = x ^ (6 * k) := by
     rw [<- pow_add]; congr 1; ring
  rw [<- h, <- hg'e]; exact hg'2
 have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h6; rw [hx] at hdvd; interval_cases k
 ·left
  rw [hg'e, pow_zero, mul_one]
 ·exact absurd hdvd (by decide)
 ·exact absurd hdvd (by decide)
 ·exact absurd hdvd (by decide)
 ·right
  exact hg'e
 ·exact absurd hdvd (by decide)
 ·exact absurd hdvd (by decide)
 ·exact absurd hdvd (by decide)
theorem not_two_dvd_card_of_conj_invariant {H : Type*} [Group H] [Finite H] {x : H}
  (hx : orderOf x = 8) (hC : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x)
  (D : Subgroup H) (hD : ∀ d ∈ D, x * d * x⁻¹ ∈ D) (ht : x ^ 4 ∉ D) : ¬ 2 ∣ Nat.card D := by
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hmodeq : ∀ {i j : ℕ}, i ≡ j [MOD 8] -> x ^ i = x ^ j := fun h =>
  pow_eq_pow_of_modEq_of_pow_eq_one hx8 h
 apply not_two_dvd_card_of_fixedPointFree D ⟨3, hx.trans (by norm_num)⟩ hD
 intro s hs hxs
 have hmem : s ∈ Subgroup.zpowers x := by
  rw [<- hC]; exact Subgroup.mem_centralizer_singleton_iff.mpr hxs.symm
 obtain ⟨i, hi8, hi⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hx]; decide) hmem
 rw [hx] at hi8
 have key : ∀ m : ℕ, i * m ≡ 4 [MOD 8] -> False := fun m hm => ht (by
  have h : x ^ 4 = s ^ m := by
   rw [<- hi, <- pow_mul]; exact (hmodeq hm).symm
  rw [h]
  exact D.pow_mem hs m)
 interval_cases i
 ·rw [<- hi, pow_zero]
 ·exact (key 4 (by decide)).elim
 ·exact (key 2 (by decide)).elim
 ·exact (key 4 (by decide)).elim
 ·exact (key 1 (by decide)).elim
 ·exact (key 4 (by decide)).elim
 ·exact (key 2 (by decide)).elim
 ·exact (key 4 (by decide)).elim
theorem mul_mul_mul_inv_inv_eq {V : Type*} [CommGroup V] (a b c : V) :
  (a * b * c) * (a * b⁻¹ * c⁻¹) = a * a := by
 calc (a * b * c) * (a * b⁻¹ * c⁻¹) = (a * a) * (b * b⁻¹) * (c * c⁻¹) := by ac_rfl
  _ = a * a := by rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
theorem mul_mul_mul_inv_eq {V : Type*} [CommGroup V] (b c : V) :
  (b * c) * (b * c⁻¹) = b * b := by
 calc (b * c) * (b * c⁻¹) = (b * b) * (c * c⁻¹) := by ac_rfl
  _ = b * b := by rw [mul_inv_cancel, mul_one]
theorem act_pow_four_eq_inv_of_normal_four {H : Type} [Group H] [Finite H] {V : Type}
  [CommGroup V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8)
  {b : H} (hb : b ^ 2 = 1) (hbx : b * x * b⁻¹ = x ^ 5)
  (hE : ∀ g : H,
   (g * x ^ 4 * g⁻¹ = x ^ 4 ∨ g * x ^ 4 * g⁻¹ = b ∨ g * x ^ 4 * g⁻¹ = b * x ^ 4) ∧
   (g * b * g⁻¹ = x ^ 4 ∨ g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * x ^ 4)) :
  ∀ v : V, act (x ^ 4) v = v⁻¹ := by
 classical
 have hinjact := ModCfg.injective hcfg; have h5 := ModCfg.pow_five hcfg; have hcfg' := hcfg
 obtain ⟨-, -, -, -, -, -, -, -, hc8, hRAT, -, -⟩ := ModCfg.out hcfg'
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hmodeq : ∀ {i j : ℕ}, i ≡ j [MOD 8] -> x ^ i = x ^ j := fun h =>
  pow_eq_pow_of_modEq_of_pow_eq_one hx8 h
 have hmod5 : ∀ (w : V) {i j : ℕ}, i ≡ j [MOD 5] -> w ^ i = w ^ j := fun w _ _ h =>
  pow_eq_pow_of_modEq_of_pow_eq_one (h5 w) h
 have hCx : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x :=
  (Subgroup.eq_of_le_of_card_ge
   (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
   (by rw [Nat.card_zpowers, hx]; exact hc8)).symm
 have hx4ne : x ^ 4 ≠ 1 := fun h => by
  have hd := orderOf_dvd_of_pow_eq_one h; rw [hx] at hd; omega
 have hbxe : b * x = x * (b * x ^ 4) := by
  have h := conj_pow (a := b) (b := x) (i := 4)
  rw [hbx, <- pow_mul, hmodeq (show 5 * 4 ≡ 4 [MOD 8] by decide)] at h
  have hb4 : b * x ^ 4 = x ^ 4 * b := mul_inv_eq_iff_eq_mul.mp h.symm
  calc b * x = x ^ 5 * b := mul_inv_eq_iff_eq_mul.mp hbx
   _ = x * (x ^ 4 * b) := by rw [show x ^ 5 = x * x ^ 4 from pow_succ' x 4, mul_assoc]
   _ = x * (b * x ^ 4) := by rw [hb4]
 have hby : b * x ^ 2 = x ^ 2 * b := by
  have h := conj_pow (a := b) (b := x) (i := 2)
  rw [hbx, <- pow_mul, hmodeq (show 5 * 2 ≡ 2 [MOD 8] by decide)] at h
  exact mul_inv_eq_iff_eq_mul.mp h.symm
 obtain ⟨t, htdef⟩ : ∃ t, t = x ^ 4 := ⟨_, rfl⟩
 rw [<- htdef] at hE hbxe ⊢
 have ht1 : t ≠ 1 := htdef ▸ hx4ne
 have ht2 : t * t = 1 := by
  rw [htdef, <- pow_add]; exact hx8
 have hbb : b * b = 1 := by
  rw [<- pow_two]; exact hb
 have hxt : x * t = t * x := by rw [htdef, <- pow_succ', <- pow_succ]
 have hyt : x ^ 2 * t = t * x ^ 2 := by rw [htdef, <- pow_add, <- pow_add]
 have hyy : x ^ 2 * x ^ 2 = t := by rw [htdef, <- pow_add]
 have hbt : b * t = t * b := by
  have h := conj_pow (a := b) (b := x) (i := 4)
  rw [hbx, <- pow_mul, hmodeq (show 5 * 4 ≡ 4 [MOD 8] by decide), <- htdef] at h
  exact mul_inv_eq_iff_eq_mul.mp h.symm
 have hbnet : b ≠ t := by
  intro h; rw [h, htdef] at hbx; have h1 : x ^ 4 * x * (x ^ 4)⁻¹ = x := by group
  rw [h1] at hbx
  exact hx4ne (mul_left_cancel (a := x) (by rw [<- pow_succ', mul_one]; exact hbx.symm))
 have att : ∀ w : V, act t (act t w) = w := fun w => by
  rw [<- act_mul_apply, ht2, act_one_apply]
 have abb : ∀ w : V, act b (act b w) = w := fun w => by
  rw [<- act_mul_apply, hbb, act_one_apply]
 have atx : ∀ w : V, act t (act x w) = act x (act t w) := fun w => by
  rw [<- act_mul_apply, <- act_mul_apply, hxt]
 have aty : ∀ w : V, act t (act (x ^ 2) w) = act (x ^ 2) (act t w) := fun w => by
  rw [<- act_mul_apply, <- act_mul_apply, hyt]
 have atb : ∀ w : V, act t (act b w) = act b (act t w) := fun w => by
  rw [<- act_mul_apply, <- act_mul_apply, hbt]
 have aby : ∀ w : V, act b (act (x ^ 2) w) = act (x ^ 2) (act b w) := fun w => by
  rw [<- act_mul_apply, <- act_mul_apply, hby]
 have ayx : ∀ w : V, act (x ^ 2) (act x w) = act x (act (x ^ 2) w) := fun w => by
  rw [<- act_mul_apply, <- act_mul_apply, <- pow_succ, <- pow_succ']
 have abx : ∀ w : V, act b (act x w) = act x (act b (act t w)) := fun w => by
  rw [<- act_mul_apply, hbxe, act_mul_apply, act_mul_apply]
 have ayy : ∀ w : V, act (x ^ 2) (act (x ^ 2) w) = act t w := fun w => by
  rw [<- act_mul_apply, hyy]
 have hinv_one : ∀ w : V, w⁻¹ = w -> w = 1 := fun w h =>
  eq_one_of_inv_eq_self_of_pow_five (h5 w) h
 have hsq_one : ∀ w : V, w * w = 1 -> w = 1 := fun w h =>
  hinv_one w (inv_eq_of_mul_eq_one_left h)
 suffices hU : ∀ u : V, act t u = u -> u = 1 by
  intro v; have hfix : act t (v * act t v) = v * act t v := by rw [map_mul, att, mul_comm]
  exact eq_inv_of_mul_eq_one_right (hU _ hfix)
 intro u hu; by_contra hu1
 obtain ⟨w, hw1, hwt⟩ : ∃ w : V, w ≠ 1 ∧ act t w = w⁻¹ := by
  have hex : ∃ w₀ : V, act t w₀ ≠ w₀ := by
   by_contra hall
   have hall' : ∀ v : V, act t v = v := fun v => by
    by_contra h; exact hall ⟨v, h⟩
   apply ht1; apply hinjact; apply MulEquiv.ext; intro v; rw [hall' v, map_one, MulAut.one_apply]
  obtain ⟨w₀, hw₀⟩ := hex; refine ⟨w₀ * (act t w₀)⁻¹, fun h => hw₀ (mul_inv_eq_one.mp h).symm, ?_⟩
  rw [map_mul, map_inv, att, mul_inv_rev, inv_inv, mul_comm]
 obtain ⟨v', n, hv'1, hv't, hv'y, hn⟩ : ∃ (v' : V) (n : ℕ), v' ≠ 1 ∧ act t v' = v'⁻¹ ∧
   act (x ^ 2) v' = v' ^ n ∧ (n = 2 ∨ n = 3) := by
  obtain ⟨q, hq⟩ : ∃ q, act (x ^ 2) w = q := ⟨_, rfl⟩
  have hqy : act (x ^ 2) q = w ^ 4 := by
   rw [<- hq, ayy, hwt]; exact (eq_inv_of_mul_eq_one_left (by rw [<- pow_succ]; exact h5 w)).symm
  have hqt : act t q = q⁻¹ := by rw [<- hq, aty, hwt, map_inv]
  by_cases hp : q * w ^ 2 = 1
  ·refine ⟨q * w ^ 3, 3, ?_, ?_, ?_, Or.inr rfl⟩
   ·intro h3
    apply hw1; have h23 : q * w ^ 2 = q * w ^ 3 := hp.trans h3.symm
    have h' : w ^ 2 * 1 = w ^ 2 * w := by
     rw [mul_one, <- pow_succ]; exact mul_left_cancel h23
    exact (mul_left_cancel h').symm
   ·rw [map_mul, map_pow, hqt, hwt, inv_pow, mul_inv]
   ·rw [map_mul, map_pow (act (x ^ 2)), hqy, hq, mul_pow, <- pow_mul, mul_comm]
    exact congrArg₂ (· * ·) rfl (hmod5 w (by decide))
  ·refine ⟨q * w ^ 2, 2, hp, ?_, ?_, Or.inl rfl⟩
   ·rw [map_mul, map_pow, hqt, hwt, inv_pow, mul_inv]
   ·rw [map_mul, map_pow (act (x ^ 2)), hqy, hq, mul_pow, <- pow_mul, mul_comm]
 obtain ⟨v, hv1, hvt, hvy, hvb⟩ : ∃ v : V, v ≠ 1 ∧ act t v = v⁻¹ ∧ act (x ^ 2) v = v ^ n ∧
   act b v = v := by
  by_cases hc : v' * act b v' = 1
  ·have hbv' : act b v' = v'⁻¹ := eq_inv_of_mul_eq_one_right hc
   refine ⟨act x v', fun h => hv'1 ((act x).injective (h.trans (map_one (act x)).symm)),
    ?_, ?_, ?_⟩
   ·rw [atx, hv't, map_inv]
   ·rw [ayx, hv'y, map_pow]
   ·rw [abx, hv't, map_inv, hbv', inv_inv]
  ·refine ⟨v' * act b v', hc, ?_, ?_, ?_⟩
   ·rw [map_mul, atb, hv't, map_inv, mul_inv]
   ·rw [map_mul, <- aby, hv'y, map_pow, mul_pow]
   ·rw [map_mul, abb, mul_comm]
 obtain ⟨xv, hxvdef⟩ : ∃ xv, xv = act x v := ⟨_, rfl⟩
 have hxvt : act t xv = xv⁻¹ := by rw [hxvdef, atx, hvt, map_inv]
 have hxvb : act b xv = xv⁻¹ := by rw [hxvdef, abx, hvt, map_inv, hvb, map_inv]
 have hDodd : ¬ 2 ∣ Nat.card ((Subgroup.comap act (MulAction.stabilizer (MulAut _) v)) ⊓ (Subgroup.comap act (MulAction.stabilizer (MulAut _) xv)) : Subgroup H) := by
  apply not_two_dvd_card_of_conj_invariant hx hCx
  ·intro d hd
   have hdv : act d v = v := hd.1; have hdxv : act d xv = xv := hd.2
   have hxxv : act x (xv ^ (5 - n)) = v := by
    rw [map_pow, hxvdef, <- act_mul_apply, <- pow_two, hvy, <- pow_mul]; rcases hn with rfl | rfl
    ·exact (hmod5 v (show 2 * (5 - 2) ≡ 1 [MOD 5] by decide)).trans (pow_one v)
    ·exact (hmod5 v (show 3 * (5 - 3) ≡ 1 [MOD 5] by decide)).trans (pow_one v)
   constructor
   ·change act (x * d * x⁻¹) v = v
    have h1 : act (x * d * x⁻¹) (act x (xv ^ (5 - n))) = act x (xv ^ (5 - n)) := by
     rw [act_conj_apply, map_pow, hdxv]
    rwa [hxxv] at h1
   ·change act (x * d * x⁻¹) xv = xv
    rw [hxvdef, act_conj_apply, hdv]
  ·intro ht
   have h1 : act (x ^ 4) v = v := ht.1; rw [<- htdef, hvt] at h1; exact hv1 (hinv_one v h1)
 obtain ⟨g, -, hg⟩ := hRAT 1 (u * v * xv) (act_one_apply act _) 1 (Nat.coprime_one_left _) 2
  (by decide)
 have hz : act (g ^ 6) (u * v * xv) = (u * v * xv)⁻¹ := by
  rw [act_pow_eq act hg 6]
  have h4 : (u * v * xv) ^ 4 = (u * v * xv)⁻¹ :=
   eq_inv_of_mul_eq_one_left (by rw [<- pow_succ]; exact h5 _)
  rw [<- h4]; exact hmod5 _ (by decide)
 have hc2 : ∀ e : H, g * (g * e * g⁻¹) * g⁻¹ = e -> g ^ 6 * e = e * g ^ 6 := by
  intro e h
  have h1 : g ^ 2 * e * (g ^ 2)⁻¹ = e := by
   calc g ^ 2 * e * (g ^ 2)⁻¹ = g * (g * e * g⁻¹) * g⁻¹ := by
         rw [pow_two]; group
    _ = e := h
  have h2 : Commute (g ^ 2) e := mul_inv_eq_iff_eq_mul.mp h1; have h3 := h2.pow_left 3
  rw [<- pow_mul] at h3; exact h3.eq
 have hc3 : ∀ e : H, g * (g * (g * e * g⁻¹) * g⁻¹) * g⁻¹ = e -> g ^ 6 * e = e * g ^ 6 := by
  intro e h
  have h1 : g ^ 3 * e * (g ^ 3)⁻¹ = e := by
   calc g ^ 3 * e * (g ^ 3)⁻¹ = g * (g * (g * e * g⁻¹) * g⁻¹) * g⁻¹ := by
         rw [pow_succ, pow_two]; group
    _ = e := h
  have h2 : Commute (g ^ 3) e := mul_inv_eq_iff_eq_mul.mp h1; have h3 := h2.pow_left 2
  rw [<- pow_mul] at h3; exact h3.eq
 have hprod : g * (b * t) * g⁻¹ = (g * b * g⁻¹) * (g * t * g⁻¹) := by group
 have r1 : b * t * t = b := by rw [mul_assoc, ht2, mul_one]
 have r2 : b * t * b = t := by rw [hbt, mul_assoc, hbb, mul_one]
 have r3 : t * (b * t) = b := by rw [hbt, <- mul_assoc, ht2, one_mul]
 have r4 : b * (b * t) = t := by rw [<- mul_assoc, hbb, one_mul]
 have hcancel : ∀ e e' : H, g * e * g⁻¹ = g * e' * g⁻¹ -> e = e' := fun e e' h =>
  mul_left_cancel (mul_right_cancel h)
 obtain ⟨hzt, hzb⟩ : g ^ 6 * t = t * g ^ 6 ∧ g ^ 6 * b = b * g ^ 6 := by
  obtain ⟨hct, hcb⟩ := hE g; rcases hct with hct | hct | hct <;> rcases hcb with hcb | hcb | hcb
  ·exact absurd (hcancel _ _ (hcb.trans hct.symm)) hbnet
  ·exact ⟨hc2 t (by rw [hct, hct]), hc2 b (by rw [hcb, hcb])⟩
  ·exact ⟨hc2 t (by rw [hct, hct]), hc2 b (by rw [hcb, hprod, hcb, hct, r1])⟩
  ·exact ⟨hc2 t (by rw [hct, hcb]), hc2 b (by rw [hcb, hct])⟩
  ·exact absurd (hcancel _ _ (hcb.trans hct.symm)) hbnet
  ·exact ⟨hc3 t (by rw [hct, hcb, hprod, hcb, hct, r2]),
    hc3 b (by rw [hcb, hprod, hcb, hct, r2, hct])⟩
  ·exact ⟨hc3 t (by rw [hct, hprod, hcb, hct, r3, hcb]),
    hc3 b (by rw [hcb, hct, hprod, hcb, hct, r3])⟩
  ·exact ⟨hc2 t (by rw [hct, hprod, hcb, hct, r4]), hc2 b (by rw [hcb, hcb])⟩
  ·exact absurd (hcancel _ _ (hcb.trans hct.symm)) hbnet
 obtain ⟨z, hzdef⟩ : ∃ z, z = g ^ 6 := ⟨_, rfl⟩; rw [<- hzdef] at hz hzt hzb
 have azt : ∀ w : V, act t (act z w) = act z (act t w) := fun w => by
  rw [<- act_mul_apply, <- act_mul_apply, hzt]
 have azb : ∀ w : V, act b (act z w) = act z (act b w) := fun w => by
  rw [<- act_mul_apply, <- act_mul_apply, hzb]
 have hA : act t (act z u * u) = act z u * u := by rw [map_mul, azt, hu]
 have hB : act t (act z v * v) = (act z v * v)⁻¹ := by
  rw [map_mul, azt, hvt, map_inv, mul_inv]
 have hB' : act b (act z v * v) = act z v * v := by rw [map_mul, azb, hvb]
 have hC : act t (act z xv * xv) = (act z xv * xv)⁻¹ := by
  rw [map_mul, azt, hxvt, map_inv, mul_inv]
 have hC' : act b (act z xv * xv) = (act z xv * xv)⁻¹ := by
  rw [map_mul, azb, hxvb, map_inv, mul_inv]
 have hABC : (act z u * u) * (act z v * v) * (act z xv * xv) = 1 := by
  have h1 : (act z u * u) * (act z v * v) * (act z xv * xv) =
    act z (u * v * xv) * (u * v * xv) := by
   rw [map_mul, map_mul]; ac_rfl
  rw [h1, hz, inv_mul_cancel]
 have hA1 : act z u * u = 1 := by
  apply hsq_one; have h1 := congrArg (act t) hABC
  rw [map_mul, map_mul, hA, hB, hC, map_one] at h1
  calc (act z u * u) * (act z u * u)
    = ((act z u * u) * (act z v * v) * (act z xv * xv)) *
     ((act z u * u) * (act z v * v)⁻¹ * (act z xv * xv)⁻¹) :=
     (mul_mul_mul_inv_inv_eq _ _ _).symm
   _ = 1 := by rw [hABC, h1, one_mul]
 have hBC : (act z v * v) * (act z xv * xv) = 1 := by
  rw [hA1, one_mul] at hABC; exact hABC
 have hB1 : act z v * v = 1 := by
  apply hsq_one; have h1 := congrArg (act b) hBC; rw [map_mul, hB', hC', map_one] at h1
  calc (act z v * v) * (act z v * v)
    = ((act z v * v) * (act z xv * xv)) * ((act z v * v) * (act z xv * xv)⁻¹) :=
     (mul_mul_mul_inv_eq _ _).symm
   _ = 1 := by rw [hBC, h1, one_mul]
 have hC1 : act z xv * xv = 1 := by
  rw [hB1, one_mul] at hBC; exact hBC
 have hzu : act z u = u⁻¹ := eq_inv_of_mul_eq_one_left hA1
 have hzv : act z v = v⁻¹ := eq_inv_of_mul_eq_one_left hB1
 have hzxv : act z xv = xv⁻¹ := eq_inv_of_mul_eq_one_left hC1
 have htzmem : t * z ∈ ((Subgroup.comap act (MulAction.stabilizer (MulAut _) v)) ⊓ (Subgroup.comap act (MulAction.stabilizer (MulAut _) xv)) : Subgroup H) := by
  constructor
  ·change act (t * z) v = v
   rw [act_mul_apply, hzv, map_inv, hvt, inv_inv]
  ·change act (t * z) xv = xv
   rw [act_mul_apply, hzxv, map_inv, hxvt, inv_inv]
 have htzu : act (t * z) u = u⁻¹ := by rw [act_mul_apply, hzu, map_inv, hu]
 have hodd : ¬ 2 ∣ orderOf (t * z) := fun h => by
  have hd := orderOf_dvd_natCard
   (⟨t * z, htzmem⟩ : ((Subgroup.comap act (MulAction.stabilizer (MulAut _) v)) ⊓ (Subgroup.comap act (MulAction.stabilizer (MulAut _) xv)) : Subgroup H))
  rw [Subgroup.orderOf_mk] at hd; exact hDodd (h.trans hd)
 have hsq : act ((t * z) ^ 2) u = u ^ 1 := by
  rw [pow_two, act_mul_apply, htzu, map_inv, htzu, inv_inv, pow_one]
 obtain ⟨m, hm⟩ : ∃ m, orderOf (t * z) = 2 * m + 1 := ⟨orderOf (t * z) / 2, by omega⟩
 have htz : ((t * z) ^ 2) ^ (m + 1) = t * z := by
  rw [<- pow_mul, show 2 * (m + 1) = orderOf (t * z) + 1 by omega, pow_succ,
   pow_orderOf_eq_one, one_mul]
 have hfixu : act (t * z) u = u := by
  have h := act_pow_eq act hsq (m + 1); rw [htz, one_pow, pow_one] at h; exact h
 rw [htzu] at hfixu; exact hu1 (hinv_one u hfixu)
theorem index_two_setting_of_normal_four {H : Type} [Group H] [Finite H] {V : Type}
  [CommGroup V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8)
  {b : H} (hb : b ^ 2 = 1) (hbx : b * x * b⁻¹ = x ^ 5)
  (hE : ∀ g : H,
   (g * x ^ 4 * g⁻¹ = x ^ 4 ∨ g * x ^ 4 * g⁻¹ = b ∨ g * x ^ 4 * g⁻¹ = b * x ^ 4) ∧
   (g * b * g⁻¹ = x ^ 4 ∨ g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * x ^ 4)) :
  (∀ v : V, act (x ^ 4) v = v⁻¹) ∧
  (Subgroup.centralizer ({b} : Set H)).index = 2 ∧
  x ∉ Subgroup.centralizer ({b} : Set H) ∧
  (∀ h ∈ Subgroup.centralizer ({b} : Set H), ∀ v : V, act b v = v →
   act b (act h v) = act h v) ∧
  (∀ v : V, act b v = v -> act b (act x v) = (act x v)⁻¹) ∧
  (∀ v : V, act b v = v⁻¹ -> ∃ c : V, act b c = c ∧ v = act x c) ∧
  (∀ v : V, ∃ a c : V, act b a = a ∧ act b c = c ∧ v = a * act x c) := by
 have hneg := act_pow_four_eq_inv_of_normal_four hcfg hx hb hbx hE
 have hinjact := ModCfg.injective hcfg; have h5 := ModCfg.pow_five hcfg
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hmodeq : ∀ {i j : ℕ}, i ≡ j [MOD 8] -> x ^ i = x ^ j := fun h =>
  pow_eq_pow_of_modEq_of_pow_eq_one hx8 h
 have hx4ne : x ^ 4 ≠ 1 := fun h => by
  have hd := orderOf_dvd_of_pow_eq_one h; rw [hx] at hd; omega
 have hbb : b * b = 1 := by
  rw [<- pow_two]; exact hb
 have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_left hbb
 have hxb : x * b * x⁻¹ = b * x ^ 4 := by
  have h2 : x * b = b * x ^ 5 := by
   calc x * b = b * (b * x * b⁻¹) := by rw [hbinv, <- mul_assoc, <- mul_assoc, hbb, one_mul]
    _ = b * x ^ 5 := by rw [hbx]
  exact mul_inv_eq_iff_eq_mul.mpr (by rw [mul_assoc, <- pow_succ]; exact h2)
 have hbxe : b * x = x * (b * x ^ 4) := by
  have h := conj_pow (a := b) (b := x) (i := 4)
  rw [hbx, <- pow_mul, hmodeq (show 5 * 4 ≡ 4 [MOD 8] by decide)] at h
  have hb4 : b * x ^ 4 = x ^ 4 * b := mul_inv_eq_iff_eq_mul.mp h.symm
  calc b * x = x ^ 5 * b := mul_inv_eq_iff_eq_mul.mp hbx
   _ = x * (x ^ 4 * b) := by rw [show x ^ 5 = x * x ^ 4 from pow_succ' x 4, mul_assoc]
   _ = x * (b * x ^ 4) := by rw [hb4]
 have hbnet : b ≠ x ^ 4 := by
  intro h; rw [h] at hbx; have h1 : x ^ 4 * x * (x ^ 4)⁻¹ = x := by group
  rw [h1] at hbx
  exact hx4ne (mul_left_cancel (a := x) (by rw [<- pow_succ', mul_one]; exact hbx.symm))
 have hcent : ∀ g : H, g * x ^ 4 * g⁻¹ = x ^ 4 := by
  intro g; apply hinjact; apply MulEquiv.ext; intro v
  rw [act_mul_apply, act_mul_apply, hneg, map_inv, <- act_mul_apply, mul_inv_cancel,
   act_one_apply, hneg]
 have hconjb : ∀ g : H, g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * x ^ 4 := by
  intro g; rcases (hE g).2 with h | h | h
  ·exfalso
   apply hbnet; have h1 := hcent g⁻¹; rw [inv_inv] at h1
   calc b = g⁻¹ * (g * b * g⁻¹) * g := by group
    _ = x ^ 4 := by rw [h, h1]
  ·exact Or.inl h
  ·exact Or.inr h
 have hconjgx : ∀ g : H, (g * x) * b * (g * x)⁻¹ = (g * b * g⁻¹) * x ^ 4 := by
  intro g
  calc (g * x) * b * (g * x)⁻¹ = g * (x * b * x⁻¹) * g⁻¹ := by group
   _ = g * (b * x ^ 4) * g⁻¹ := by rw [hxb]
   _ = (g * b * g⁻¹) * (g * x ^ 4 * g⁻¹) := by group
   _ = (g * b * g⁻¹) * x ^ 4 := by rw [hcent g]
 have hbt_ne : b * x ^ 4 ≠ b := fun h => hx4ne (mul_left_cancel (a := b) (by rw [h, mul_one]))
 have hmemC : ∀ g : H, g ∈ Subgroup.centralizer ({b} : Set H) ↔ g * b * g⁻¹ = b := fun g =>
  Subgroup.mem_centralizer_singleton_iff.trans mul_inv_eq_iff_eq_mul.symm
 have hxC : x ∉ Subgroup.centralizer ({b} : Set H) := by
  intro h; rw [hmemC, hxb] at h; exact hbt_ne h
 refine ⟨hneg, ?_, hxC, ?_, ?_, ?_, ?_⟩
 ·rw [Subgroup.index_eq_two_iff]
  refine ⟨x, fun g => ?_⟩
  rcases hconjb g with h | h
  ·refine Or.inr ⟨(hmemC g).mpr h, fun hgx => ?_⟩
   rw [hmemC, hconjgx, h] at hgx; exact hbt_ne hgx
  ·refine Or.inl ⟨?_, fun hg => ?_⟩
   ·rw [hmemC, hconjgx, h, mul_assoc, <- pow_add]
    rw [hx8, mul_one]
   ·rw [hmemC, h] at hg
    exact hbt_ne hg
 ·intro h hh v hv
  have hh' : h * b = b * h := Subgroup.mem_centralizer_singleton_iff.mp hh
  rw [<- act_mul_apply, <- hh', act_mul_apply, hv]
 ·intro v hv
  rw [<- act_mul_apply, hbxe, act_mul_apply, act_mul_apply, hneg, map_inv, hv, map_inv]
 ·intro v hv
  have e : b * x⁻¹ = x⁻¹ * (b * x ^ 4) := by
   rw [<- hxb]; group
  refine ⟨act x⁻¹ v, ?_, ?_⟩
  ·rw [<- act_mul_apply, e, act_mul_apply, act_mul_apply, hneg, map_inv (act b), hv, inv_inv]
  ·rw [<- act_mul_apply, mul_inv_cancel, act_one_apply]
 ·intro v
  have abb : act b (act b v) = v := by rw [<- act_mul_apply, hbb, act_one_apply]
  have ha : act b ((v * act b v) ^ 3) = (v * act b v) ^ 3 := by
   rw [map_pow, map_mul, abb, mul_comm]
  have hm : act b ((v * (act b v)⁻¹) ^ 3) = ((v * (act b v)⁻¹) ^ 3)⁻¹ := by
   rw [map_pow, map_mul, map_inv, abb, <- inv_pow, mul_inv_rev, inv_inv]
  have e : b * x⁻¹ = x⁻¹ * (b * x ^ 4) := by
   rw [<- hxb]; group
  refine ⟨(v * act b v) ^ 3, act x⁻¹ ((v * (act b v)⁻¹) ^ 3), ha, ?_, ?_⟩
  ·rw [<- act_mul_apply, e, act_mul_apply, act_mul_apply, hneg, map_inv (act b), hm, inv_inv]
  ·rw [<- act_mul_apply, mul_inv_cancel, act_one_apply, <- mul_pow, mul_mul_mul_inv_eq,
    <- pow_two, <- pow_mul]
   exact ((pow_succ v 5).trans (by rw [h5 v, one_mul])).symm
theorem ModCfg.centralizer_eq_zpowers {H : Type} [Group H] {V : Type} [CommGroup V]
  {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) [Finite H] (hx : orderOf x = 8) :
  Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x := by
 obtain ⟨-, -, -, -, -, -, -, -, hc8, -, -, -⟩ := ModCfg.out hcfg
 exact (Subgroup.eq_of_le_of_card_ge
  (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  (by rw [Nat.card_zpowers, hx]; exact hc8)).symm
theorem eq_or_eq_mul_pow_four_of_conj_eq {H : Type*} [Group H] {x : H} (hx : orderOf x = 8)
  (hC : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x) {b : H} (hb : b ^ 2 = 1)
  (hbx : b * x * b⁻¹ = x ^ 5) {e : H} (he : e ^ 2 = 1) (he1 : e ≠ 1) (he4 : e ≠ x ^ 4)
  (hxe : x * e * x⁻¹ = e ∨ x * e * x⁻¹ = e * x ^ 4) : e = b ∨ e = b * x ^ 4 := by
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 obtain ⟨b₀, -, -, -, -, huniq⟩ :=
  exists_involution_conj_pow_five hx hC (isConj_iff.mpr ⟨b, hbx⟩)
 rcases hxe with h | h
 ·exfalso
  have hmem : e ∈ Subgroup.zpowers x := by
   rw [<- hC]; exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h).symm
  obtain ⟨i, hi8, hi⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hx]; decide) hmem
  rw [hx] at hi8; have h2i : x ^ (i * 2) = 1 := by rw [pow_mul, hi, he]
  have hd := orderOf_dvd_of_pow_eq_one h2i; rw [hx] at hd; have hi04 : i = 0 ∨ i = 4 := by omega
  rcases hi04 with rfl | rfl
  ·exact he1 (by rw [<- hi, pow_zero])
  ·exact he4 hi.symm
 ·have h1 : x * e = e * x ^ 5 := by
   rw [pow_succ, <- mul_assoc]; exact mul_inv_eq_iff_eq_mul.mp h
  have hee : e * e = 1 := by
   rw [<- pow_two]; exact he
  have einv : e⁻¹ = e := inv_eq_of_mul_eq_one_left hee
  have hex : e * x * e⁻¹ = x ^ 5 := by
   rw [einv]
   calc e * x * e = e * (x * e) := mul_assoc _ _ _
    _ = e * (e * x ^ 5) := by rw [h1]
    _ = x ^ 5 := by rw [<- mul_assoc, hee, one_mul]
  have h44 : x ^ 4 * x ^ 4 = 1 := by rw [<- pow_add]; exact hx8
  rcases huniq b hb hbx with hb0 | hb0
  ·rw [hb0]
   exact huniq e he hex
  ·have hb0' : b₀ = b * x ^ 4 := by rw [hb0, mul_assoc, h44, mul_one]
   rcases huniq e he hex with h' | h'
   ·exact Or.inr (h'.trans hb0')
   ·exact Or.inl (h'.trans hb0.symm)
theorem normal_four_of_isPGroup_two {H : Type*} [Group H] [Finite H] (hP : IsPGroup 2 H) {x : H}
  (hx : orderOf x = 8) (hC : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x)
  {b : H} (hb : b ^ 2 = 1) (hbx : b * x * b⁻¹ = x ^ 5) (g : H) :
  (g * x ^ 4 * g⁻¹ = x ^ 4 ∨ g * x ^ 4 * g⁻¹ = b ∨ g * x ^ 4 * g⁻¹ = b * x ^ 4) ∧
  (g * b * g⁻¹ = x ^ 4 ∨ g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * x ^ 4) := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hmodeq : ∀ {i j : ℕ}, i ≡ j [MOD 8] -> x ^ i = x ^ j := fun h =>
  pow_eq_pow_of_modEq_of_pow_eq_one hx8 h
 have hx4ne : x ^ 4 ≠ 1 := fun h => by
  have hd := orderOf_dvd_of_pow_eq_one h; rw [hx] at hd; omega
 have h44 : x ^ 4 * x ^ 4 = 1 := by rw [<- pow_add]; exact hx8
 have hbb : b * b = 1 := by
  rw [<- pow_two]; exact hb
 have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_left hbb
 have hxb : x * b * x⁻¹ = b * x ^ 4 := by
  have h2 : x * b = b * x ^ 5 := by
   calc x * b = b * (b * x * b⁻¹) := by rw [hbinv, <- mul_assoc, <- mul_assoc, hbb, one_mul]
    _ = b * x ^ 5 := by rw [hbx]
  exact mul_inv_eq_iff_eq_mul.mpr (by rw [mul_assoc, <- pow_succ]; exact h2)
 have hbnet : b ≠ x ^ 4 := by
  intro h; have hbx' := hbx; rw [h] at hbx'; have h1 : x ^ 4 * x * (x ^ 4)⁻¹ = x := by group
  rw [h1] at hbx'
  exact hx4ne (mul_left_cancel (a := x) (by rw [<- pow_succ', mul_one]; exact hbx'.symm))
 have hb1 : b ≠ 1 := by
  intro h; have hbx' := hbx; rw [h, one_mul, inv_one, mul_one] at hbx'
  exact hx4ne (mul_left_cancel (a := x) (by rw [<- pow_succ', mul_one]; exact hbx'.symm))
 have hcen : ∀ g : H, g * x ^ 4 = x ^ 4 * g := by
  have : Nontrivial H := ⟨⟨x ^ 4, 1, hx4ne⟩⟩; have := hP.center_nontrivial
  obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center H)
  have hz1' : (z : H) ≠ 1 := fun h => hz1 (Subtype.ext h)
  have hzc := Subgroup.mem_center_iff.mp z.2
  have hmem : (z : H) ∈ Subgroup.zpowers x := by
   rw [<- hC]; exact Subgroup.mem_centralizer_singleton_iff.mpr (hzc x).symm
  obtain ⟨i, hi8, hi⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hx]; decide) hmem
  rw [hx] at hi8
  have hk : ∃ k : ℕ, x ^ 4 = (z : H) ^ k := by
   interval_cases i
   ·exact absurd (by rw [<- hi, pow_zero]) hz1'
   ·exact ⟨4, by rw [<- hi, <- pow_mul]⟩
   ·exact ⟨2, by rw [<- hi, <- pow_mul]⟩
   ·exact ⟨4, by rw [<- hi, <- pow_mul]; exact hmodeq (by decide)⟩
   ·exact ⟨1, by rw [<- hi, pow_one]⟩
   ·exact ⟨4, by rw [<- hi, <- pow_mul]; exact hmodeq (by decide)⟩
   ·exact ⟨2, by rw [<- hi, <- pow_mul]; exact hmodeq (by decide)⟩
   ·exact ⟨4, by rw [<- hi, <- pow_mul]; exact hmodeq (by decide)⟩
  obtain ⟨k, hk⟩ := hk; intro g; rw [hk]
  exact Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ z.2 k) g
 have hconj_t : ∀ g c : H, g * (c * x ^ 4) * g⁻¹ = g * c * g⁻¹ * x ^ 4 := by
  intro g c
  calc g * (c * x ^ 4) * g⁻¹ = g * c * (x ^ 4 * g⁻¹) := by simp only [mul_assoc]
   _ = g * c * (g⁻¹ * x ^ 4) := by rw [hcen g⁻¹]
   _ = g * c * g⁻¹ * x ^ 4 := by simp only [mul_assoc]
 let R : Subgroup H :=
  {carrier := {g | g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * x ^ 4}
   one_mem' := Or.inl (by rw [one_mul, inv_one, mul_one])
   mul_mem' := fun {g h} hg hh => by
    have e : g * h * b * (g * h)⁻¹ = g * (h * b * h⁻¹) * g⁻¹ := by group
    change g * h * b * (g * h)⁻¹ = b ∨ g * h * b * (g * h)⁻¹ = b * x ^ 4; rcases hh with hh | hh
    ·rw [e, hh]
     exact hg
    ·rw [e, hh, hconj_t]
     rcases hg with hg | hg
     ·exact Or.inr (by rw [hg])
     ·exact Or.inl (by rw [hg, mul_assoc, h44, mul_one])
   inv_mem' := fun {g} hg => by
    change g⁻¹ * b * g⁻¹⁻¹ = b ∨ g⁻¹ * b * g⁻¹⁻¹ = b * x ^ 4; rcases hg with hg | hg
    ·refine Or.inl ?_
     calc g⁻¹ * b * g⁻¹⁻¹ = g⁻¹ * (g * b * g⁻¹) * g⁻¹⁻¹ := by rw [hg]
      _ = b := by group
    ·refine Or.inr ?_
     calc g⁻¹ * b * g⁻¹⁻¹ = g⁻¹ * (g * b * g⁻¹ * x ^ 4) * g⁻¹⁻¹ := by
           rw [hg, mul_assoc b, h44, mul_one]
      _ = g⁻¹ * (g * b * g⁻¹) * g⁻¹⁻¹ * x ^ 4 := hconj_t _ _
      _ = b * x ^ 4 := by
        congr 1
        group }
 have hmemR : ∀ g : H, g ∈ R ↔ (g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * x ^ 4) := fun g => Iff.rfl
 have hxR : x ∈ R := (hmemR x).mpr (Or.inr hxb)
 have hR : R = ⊤ := by
  by_contra hne; have := hP.isNilpotent
  have hlt := Group.normalizerCondition_of_isNilpotent R (lt_top_iff_ne_top.mpr hne)
  obtain ⟨g, hgN, hgR⟩ := SetLike.exists_of_lt hlt; apply hgR
  rw [Subgroup.mem_normalizer_iff] at hgN
  have hw : g⁻¹ * x * g ∈ R := by
   rw [hgN]; have e : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
   rw [e]; exact hxR
  rw [hmemR] at hw ⊢
  have e1 : x * (g * b * g⁻¹) * x⁻¹ = g * (g⁻¹ * x * g * b * (g⁻¹ * x * g)⁻¹) * g⁻¹ := by group
  have he2 : (g * b * g⁻¹) ^ 2 = 1 := by
   rw [pow_two]
   calc g * b * g⁻¹ * (g * b * g⁻¹) = g * (b * b) * g⁻¹ := by group
    _ = 1 := by rw [hbb, mul_one, mul_inv_cancel]
  have hback : ∀ c : H, g * b * g⁻¹ = c -> b = g⁻¹ * c * g := by
   intro c hc; rw [<- hc]; group
  have he1 : g * b * g⁻¹ ≠ 1 := by
   intro h; apply hb1; rw [hback 1 h, mul_one, inv_mul_cancel]
  have he4 : g * b * g⁻¹ ≠ x ^ 4 := by
   intro h; apply hbnet; rw [hback _ h, mul_assoc, <- hcen g, inv_mul_cancel_left]
  refine eq_or_eq_mul_pow_four_of_conj_eq hx hC hb hbx he2 he1 he4 ?_; rcases hw with hw | hw
  ·exact Or.inl (by rw [e1, hw])
  ·exact Or.inr (by rw [e1, hw, hconj_t])
 have hgR : g ∈ R := hR ▸ Subgroup.mem_top g
 refine ⟨Or.inl (by rw [hcen g, mul_inv_cancel_right]), ?_⟩
 rcases (hmemR g).mp hgR with h | h
 ·exact Or.inr (Or.inl h)
 ·exact Or.inr (Or.inr h)
theorem inverts_of_fixed_point_free {H : Type*} [Group H] [Finite H] (H₁ N : Subgroup H)
  [H₁.Normal] [N.Normal] {x : H} (hx2 : x * x ∈ N)
  (hΦ : ∀ h ∈ H₁, h⁻¹ * (x⁻¹ * h * x) ∈ N -> h ∈ N) :
  (∀ a ∈ H₁, a * (x⁻¹ * a * x) ∈ N) ∧ ∀ a ∈ H₁, ∀ b ∈ H₁, a * b * a⁻¹ * b⁻¹ ∈ N := by
 have hsurj : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
 have hAn : (H₁.map (QuotientGroup.mk' N)).Normal :=
  Subgroup.Normal.map inferInstance _ hsurj
 have hc : QuotientGroup.mk' N x * QuotientGroup.mk' N x = 1 := by
  rw [<- map_mul]; exact (QuotientGroup.eq_one_iff _).mpr hx2
 have hcinv : (QuotientGroup.mk' N x)⁻¹ = QuotientGroup.mk' N x := inv_eq_of_mul_eq_one_left hc
 have hmem : ∀ a ∈ H₁, QuotientGroup.mk' N a ∈ H₁.map (QuotientGroup.mk' N) := fun a ha =>
  Subgroup.mem_map_of_mem _ ha
 have key := inv_of_fpf_involution
  (MulAut.conjNormal (QuotientGroup.mk' N x) : MulAut (H₁.map (QuotientGroup.mk' N)))
  (fun k => Subtype.ext (by
   rw [MulAut.conjNormal_apply, MulAut.conjNormal_apply, hcinv]
   calc QuotientGroup.mk' N x * (QuotientGroup.mk' N x * (k : H ⧸ N) * QuotientGroup.mk' N x)
      * QuotientGroup.mk' N x
     = (QuotientGroup.mk' N x * QuotientGroup.mk' N x) * (k : H ⧸ N)
      * (QuotientGroup.mk' N x * QuotientGroup.mk' N x) := by simp only [mul_assoc]
    _ = (k : H ⧸ N) := by rw [hc, one_mul, mul_one]))
  (fun k hk => by
   obtain ⟨h, hh, hhk⟩ := Subgroup.mem_map.mp k.2
   have hk' : QuotientGroup.mk' N x * (k : H ⧸ N) * QuotientGroup.mk' N x = (k : H ⧸ N) := by
    have h1 := congrArg Subtype.val hk; rwa [MulAut.conjNormal_apply, hcinv] at h1
   have h2 : QuotientGroup.mk' N (h⁻¹ * (x⁻¹ * h * x)) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hcinv, hhk, hk', inv_mul_cancel]
   have h3 : h ∈ N := hΦ h hh ((QuotientGroup.eq_one_iff _).mp h2); apply Subtype.ext; rw [<- hhk]
   exact (QuotientGroup.eq_one_iff _).mpr h3)
 obtain ⟨hinv, hcomm⟩ := key; refine ⟨fun a ha => ?_, fun a ha b hb => ?_⟩
 ·have h1 := congrArg Subtype.val (hinv ⟨_, hmem a ha⟩)
  rw [MulAut.conjNormal_apply, hcinv] at h1
  have h1' : QuotientGroup.mk' N x * QuotientGroup.mk' N a * QuotientGroup.mk' N x =
    (QuotientGroup.mk' N a)⁻¹ := h1
  apply (QuotientGroup.eq_one_iff _).mp; change QuotientGroup.mk' N (a * (x⁻¹ * a * x)) = 1
  rw [map_mul, map_mul, map_mul, map_inv, hcinv, h1', mul_inv_cancel]
 ·have h1 := congrArg Subtype.val (hcomm ⟨_, hmem a ha⟩ ⟨_, hmem b hb⟩)
  have h1' : QuotientGroup.mk' N a * QuotientGroup.mk' N b =
    QuotientGroup.mk' N b * QuotientGroup.mk' N a := h1
  apply (QuotientGroup.eq_one_iff _).mp; change QuotientGroup.mk' N (a * b * a⁻¹ * b⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, h1', mul_inv_cancel_right, mul_inv_cancel]
theorem exists_mul_mem_commute_sq_of_self_centralizing {G : Type*} [Group G] [Finite G]
  (K : Subgroup G) [K.Normal] {u : G} (huK : u ∈ K) (hu4 : u ^ 4 = 1) (hu2 : u ^ 2 ≠ 1)
  (hcent : ∀ c ∈ K, c * u = u * c -> c ∈ Subgroup.zpowers u) (g : G) :
  ∃ k ∈ K, (g * k) * u ^ 2 = u ^ 2 * (g * k) := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have huo : orderOf u = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) hu2 hu4
 have hu1 : u ≠ 1 := fun h => hu2 (by rw [h, one_pow])
 have hmod : ∀ {i j : ℕ}, i ≡ j [MOD 4] -> u ^ i = u ^ j := fun h =>
  pow_eq_pow_of_modEq_of_pow_eq_one hu4 h
 have hS : IsPGroup 2 (Subgroup.zpowers (⟨u, huK⟩ : K)) := by
  apply IsPGroup.of_card (n := 2); rw [Nat.card_zpowers, Subgroup.orderOf_mk, huo]; norm_num
 obtain ⟨P, hSP⟩ := hS.exists_le_sylow
 have huP : (⟨u, huK⟩ : K) ∈ P := hSP (Subgroup.mem_zpowers _)
 have hne : (⟨⟨u, huK⟩, huP⟩ : (P : Subgroup K)) ≠ 1 := fun h =>
  hu1 (congrArg (fun p : (P : Subgroup K) => ((p : K) : G)) h)
 have : Nontrivial (P : Subgroup K) := ⟨⟨_, 1, hne⟩⟩; have := P.isPGroup'.center_nontrivial
 obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center (P : Subgroup K))
 have hzc := Subgroup.mem_center_iff.mp z.2
 have hz1' : (((z : (P : Subgroup K)) : K) : G) ≠ 1 := fun h =>
  hz1 (Subtype.ext (Subtype.ext (Subtype.ext h)))
 have hzu : (((z : (P : Subgroup K)) : K) : G) * u = u * (((z : (P : Subgroup K)) : K) : G) :=
  (congrArg (fun p : (P : Subgroup K) => ((p : K) : G)) (hzc ⟨⟨u, huK⟩, huP⟩)).symm
 have hzmem := hcent _ ((z : (P : Subgroup K)) : K).2 hzu
 obtain ⟨i, hi4, hi⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [huo]; decide) hzmem
 rw [huo] at hi4
 have hk : ∃ j : ℕ, u ^ 2 = (((z : (P : Subgroup K)) : K) : G) ^ j := by
  interval_cases i
  ·exact absurd (by rw [<- hi, pow_zero]) hz1'
  ·exact ⟨2, by rw [<- hi, pow_one]⟩
  ·exact ⟨1, by rw [<- hi, pow_one]⟩
  ·exact ⟨2, by rw [<- hi, <- pow_mul]; exact hmod (by decide)⟩
 obtain ⟨j, hj⟩ := hk
 have hcenP : ∀ p : K, p ∈ P -> (p : G) * u ^ 2 = u ^ 2 * (p : G) := by
  intro p hp
  have h1 : (p : G) * (((z : (P : Subgroup K)) : K) : G) =
    (((z : (P : Subgroup K)) : K) : G) * (p : G) :=
   congrArg (fun p : (P : Subgroup K) => ((p : K) : G)) (hzc ⟨p, hp⟩)
  rw [hj]; exact (Commute.pow_right (show Commute (p : G) _ from h1) j).eq
 have hF := Sylow.normalizer_sup_eq_top P
 have hg : g⁻¹ ∈ K ⊔ Subgroup.normalizer ((P : Subgroup K).map K.subtype : Set G) := by
  rw [sup_comm, hF]; exact Subgroup.mem_top _
 obtain ⟨k, hkK, m, hm, hgk⟩ := sup_eq_mul_of_normal K _ hg
 have hn : g * k ∈ Subgroup.normalizer ((P : Subgroup K).map K.subtype : Set G) := by
  have e : g * k = m⁻¹ := by
   rw [<- inv_inv g, hgk]; group
  rw [e]; exact Subgroup.inv_mem _ hm
 refine ⟨k, hkK, ?_⟩
 have huP' : u ∈ (P : Subgroup K).map K.subtype := Subgroup.mem_map.mpr ⟨⟨u, huK⟩, huP, rfl⟩
 have hw : (g * k)⁻¹ * u * (g * k) ∈ (P : Subgroup K).map K.subtype := by
  rw [Subgroup.mem_normalizer_iff.mp hn]
  have e : g * k * ((g * k)⁻¹ * u * (g * k)) * (g * k)⁻¹ = u := by group
  rw [e]; exact huP'
 obtain ⟨p, hp, hpw⟩ := Subgroup.mem_map.mp hw
 have hpw' : (p : G) = (g * k)⁻¹ * u * (g * k) := hpw
 have hwc : (g * k)⁻¹ * u * (g * k) * u ^ 2 = u ^ 2 * ((g * k)⁻¹ * u * (g * k)) := by
  rw [<- hpw']; exact hcenP p hp
 have hec : (g * k) * u ^ 2 * (g * k)⁻¹ * u = u * ((g * k) * u ^ 2 * (g * k)⁻¹) := by
  calc (g * k) * u ^ 2 * (g * k)⁻¹ * u
    = (g * k) * (u ^ 2 * ((g * k)⁻¹ * u * (g * k))) * (g * k)⁻¹ := by group
   _ = (g * k) * ((g * k)⁻¹ * u * (g * k) * u ^ 2) * (g * k)⁻¹ := by rw [hwc]
   _ = u * ((g * k) * u ^ 2 * (g * k)⁻¹) := by group
 have heK : (g * k) * u ^ 2 * (g * k)⁻¹ ∈ K :=
  Subgroup.Normal.conj_mem inferInstance _ (K.pow_mem huK 2) _
 obtain ⟨i, hi4, hi⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [huo]; decide)
  (hcent _ heK hec)
 rw [huo] at hi4
 have he2 : ((g * k) * u ^ 2 * (g * k)⁻¹) ^ 2 = 1 := by
  rw [conj_pow, <- pow_mul, hu4, mul_one, mul_inv_cancel]
 have he1 : (g * k) * u ^ 2 * (g * k)⁻¹ ≠ 1 := fun h => hu2 (conj_eq_one_iff.mp h)
 have he : (g * k) * u ^ 2 * (g * k)⁻¹ = u ^ 2 := by
  interval_cases i
  ·exact absurd (by rw [<- hi, pow_zero]) he1
  ·rw [<- hi, pow_one] at he2
   exact absurd he2 hu2
  ·exact hi.symm
  ·rw [<- hi, <- pow_mul, hmod (show 3 * 2 ≡ 2 [MOD 4] by decide)] at he2
   exact absurd he2 hu2
 exact mul_inv_eq_iff_eq_mul.mp he
theorem false_of_fixed_point_free_index_two {H : Type} [Group H] [Finite H]
  [Group.IsSolvable H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x : H}
  (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8) (H₁ : Subgroup H) (hidx : H₁.index = 2)
  (hxH : x ∉ H₁) (V₁ : Subgroup V) (hinv : ∀ h ∈ H₁, ∀ v ∈ V₁, act h v ∈ V₁)
  (hdisj : ∀ v ∈ V₁, act x v ∈ V₁ -> v = 1)
  (hsum : ∀ v : V, ∃ a ∈ V₁, ∃ b ∈ V₁, v = a * act x b)
  (hΦ : ∀ h ∈ H₁,
   (∃ k₁ ∈ H₁, ∃ k₂ ∈ H₁, (∀ v ∈ V₁, act k₁ v = v) ∧
    (∀ v ∈ V₁, act k₂ (act x v) = act x v) ∧ h⁻¹ * (x⁻¹ * h * x) = k₁ * k₂) →
   ∃ k₁ ∈ H₁, ∃ k₂ ∈ H₁, (∀ v ∈ V₁, act k₁ v = v) ∧
    (∀ v ∈ V₁, act k₂ (act x v) = act x v) ∧ h = k₁ * k₂) : False := by
 classical
 have hinjact := ModCfg.injective hcfg; have hr := ModCfg.isRational hcfg
 have hCx := ModCfg.centralizer_eq_zpowers hcfg hx
 have hH₁n : H₁.Normal := Subgroup.normal_of_index_eq_two hidx
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hxx : x * x ∈ H₁ := (Subgroup.mul_mem_iff_of_index_two hidx).mpr Iff.rfl
 have hxi : x⁻¹ ∉ H₁ := fun h => hxH (inv_mem_iff.mp h)
 have hout : ∀ g : H, g ∉ H₁ -> x⁻¹ * g ∈ H₁ := fun g hg =>
  (Subgroup.mul_mem_iff_of_index_two hidx).mpr
   ⟨fun h => absurd h hxi, fun h => absurd h hg⟩
 let K₁ : Subgroup H :=
  {carrier := {h | h ∈ H₁ ∧ ∀ v ∈ V₁, act h v = v}
   one_mem' := ⟨H₁.one_mem, fun v _ => act_one_apply act v⟩
   mul_mem' := fun {a b} ha hb => ⟨H₁.mul_mem ha.1 hb.1, fun v hv => by
    rw [act_mul_apply, hb.2 v hv, ha.2 v hv]⟩
   inv_mem' := fun {a} ha => ⟨H₁.inv_mem ha.1, fun v hv => act_inv_apply_eq (ha.2 v hv)⟩ }
 let K₂ : Subgroup H :=
  {carrier := {h | h ∈ H₁ ∧ ∀ v ∈ V₁, act h (act x v) = act x v}
   one_mem' := ⟨H₁.one_mem, fun v _ => act_one_apply act _⟩
   mul_mem' := fun {a b} ha hb => ⟨H₁.mul_mem ha.1 hb.1, fun v hv => by
    rw [act_mul_apply, hb.2 v hv, ha.2 v hv]⟩
   inv_mem' := fun {a} ha => ⟨H₁.inv_mem ha.1, fun v hv => act_inv_apply_eq (ha.2 v hv)⟩ }
 have hswapV : ∀ g : H, g ∉ H₁ -> ∀ v ∈ V₁, ∃ v' ∈ V₁, act g v = act x v' := by
  intro g hg v hv; refine ⟨act (x⁻¹ * g) v, hinv _ (hout g hg) v hv, ?_⟩
  rw [<- act_mul_apply, mul_inv_cancel_left]
 have hH₁V₂ : ∀ h ∈ H₁, ∀ v ∈ V₁, ∃ v' ∈ V₁, act h (act x v) = act x v' := by
  intro h hh v hv
  refine ⟨act (x⁻¹ * h * x) v,
   hinv _ (by simpa [inv_inv] using hH₁n.conj_mem h hh x⁻¹) v hv, ?_⟩
  have e : x * (x⁻¹ * h * x) = h * x := by group
  rw [<- act_mul_apply, <- act_mul_apply, e]
 have hint : ∀ h : H, h ∈ K₁ -> h ∈ K₂ -> h = 1 := by
  intro h h1 h2; apply hinjact; apply MulEquiv.ext; intro v; obtain ⟨a, ha, b, hb, rfl⟩ := hsum v
  rw [map_one, MulAut.one_apply, map_mul, h1.2 a ha, h2.2 b hb]
 have hcomm : ∀ a ∈ K₁, ∀ b ∈ K₂, a * b = b * a := by
  intro a ha b hb; apply hinjact; apply MulEquiv.ext; intro v
  obtain ⟨u, hu, w, hw, rfl⟩ := hsum v; obtain ⟨w', hw', hw'e⟩ := hH₁V₂ a ha.1 w hw
  rw [act_mul_apply, act_mul_apply, map_mul, map_mul, map_mul, map_mul,
   ha.2 u hu, hb.2 w hw, ha.2 _ (hinv b hb.1 u hu), hw'e, hb.2 w' hw']
 have huniq : ∀ a ∈ K₁, ∀ b ∈ K₂, ∀ a' ∈ K₁, ∀ b' ∈ K₂, a * b = a' * b' →
   a = a' ∧ b = b' := by
  intro a ha b hb a' ha' b' hb' he
  have h1 : a'⁻¹ * a = b' * b⁻¹ := by
   calc a'⁻¹ * a = a'⁻¹ * (a * b) * b⁻¹ := by group
    _ = a'⁻¹ * (a' * b') * b⁻¹ := by rw [he]
    _ = b' * b⁻¹ := by group
  have h2 : a'⁻¹ * a = 1 := hint _ (K₁.mul_mem (K₁.inv_mem ha') ha)
   (by rw [h1]; exact K₂.mul_mem hb' (K₂.inv_mem hb))
  refine ⟨(inv_mul_eq_one.mp h2).symm, ?_⟩; rw [h2] at h1; exact (mul_inv_eq_one.mp h1.symm).symm
 have hconjK : ∀ g : H, g ∉ H₁ -> ∀ k ∈ K₂, g⁻¹ * k * g ∈ K₁ := by
  intro g hg k hk; refine ⟨by simpa [inv_inv] using hH₁n.conj_mem k hk.1 g⁻¹, fun v hv => ?_⟩
  obtain ⟨v', hv', he⟩ := hswapV g hg v hv
  rw [act_mul_apply, act_mul_apply, he, hk.2 v' hv', <- he]; exact act_inv_apply_eq rfl
 have hconjK' : ∀ g : H, g ∉ H₁ -> ∀ k ∈ K₁, g⁻¹ * k * g ∈ K₂ := by
  intro g hg k hk; refine ⟨by simpa [inv_inv] using hH₁n.conj_mem k hk.1 g⁻¹, fun v hv => ?_⟩
  have hgx : g * x ∈ H₁ := (Subgroup.mul_mem_iff_of_index_two hidx).mpr
   ⟨fun h => absurd h hg, fun h => absurd h hxH⟩
  rw [act_mul_apply, act_mul_apply, <- act_mul_apply act g x, hk.2 _ (hinv _ hgx v hv),
   act_mul_apply]
  exact act_inv_apply_eq rfl
 have hnormK₁ : ∀ g ∈ H₁, ∀ k ∈ K₁, g * k * g⁻¹ ∈ K₁ := by
  intro g hg k hk; refine ⟨hH₁n.conj_mem k hk.1 g, fun v hv => ?_⟩
  rw [act_mul_apply, act_mul_apply, hk.2 _ (hinv _ (H₁.inv_mem hg) v hv), <- act_mul_apply,
   mul_inv_cancel, act_one_apply]
 have hnormK₂ : ∀ g ∈ H₁, ∀ k ∈ K₂, g * k * g⁻¹ ∈ K₂ := by
  intro g hg k hk; refine ⟨hH₁n.conj_mem k hk.1 g, fun v hv => ?_⟩
  obtain ⟨v', hv', he⟩ := hH₁V₂ g⁻¹ (H₁.inv_mem hg) v hv
  rw [act_mul_apply, act_mul_apply, he, hk.2 v' hv', <- he, <- act_mul_apply,
   mul_inv_cancel, act_one_apply]
 let N : Subgroup H :=
  {carrier := {h | ∃ a ∈ K₁, ∃ b ∈ K₂, h = a * b}
   one_mem' := ⟨1, K₁.one_mem, 1, K₂.one_mem, (one_mul 1).symm⟩
   mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    refine ⟨a * a', K₁.mul_mem ha ha', b * b', K₂.mul_mem hb hb', ?_⟩
    calc a * b * (a' * b') = a * (b * a') * b' := by group
     _ = a * (a' * b) * b' := by rw [hcomm a' ha' b hb]
     _ = a * a' * (b * b') := by group
   inv_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩; refine ⟨a⁻¹, K₁.inv_mem ha, b⁻¹, K₂.inv_mem hb, ?_⟩
    rw [mul_inv_rev]
    exact (hcomm _ (K₁.inv_mem ha) _ (K₂.inv_mem hb)).symm }
 have hmemN : ∀ h : H, h ∈ N ↔ ∃ a ∈ K₁, ∃ b ∈ K₂, h = a * b := fun h => Iff.rfl
 have hK₁N : ∀ k ∈ K₁, k ∈ N := fun k hk =>
  (hmemN k).mpr ⟨k, hk, 1, K₂.one_mem, (mul_one k).symm⟩
 have hK₂N : ∀ k ∈ K₂, k ∈ N := fun k hk =>
  (hmemN k).mpr ⟨1, K₁.one_mem, k, hk, (one_mul k).symm⟩
 have hNn : N.Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := (hmemN n).mp hn; by_cases hg : g ∈ H₁
  ·exact (hmemN _).mpr ⟨g * a * g⁻¹, hnormK₁ g hg a ha, g * b * g⁻¹, hnormK₂ g hg b hb,
    by group⟩
  ·have hgi : g⁻¹ ∉ H₁ := fun h => hg (inv_mem_iff.mp h)
   have h1 : g * b * g⁻¹ ∈ K₁ := by simpa [inv_inv] using hconjK g⁻¹ hgi b hb
   have h2 : g * a * g⁻¹ ∈ K₂ := by simpa [inv_inv] using hconjK' g⁻¹ hgi a ha
   refine (hmemN _).mpr ⟨g * b * g⁻¹, h1, g * a * g⁻¹, h2, ?_⟩; rw [hcomm _ h1 _ h2]; group
 have hΦ' : ∀ h ∈ H₁, h⁻¹ * (x⁻¹ * h * x) ∈ N -> h ∈ N := by
  intro h hh hmem; obtain ⟨a, ha, b, hb, he⟩ := (hmemN _).mp hmem
  obtain ⟨k₁, hk₁, k₂, hk₂, f1, f2, e⟩ := hΦ h hh ⟨a, ha.1, b, hb.1, ha.2, hb.2, he⟩
  exact (hmemN h).mpr ⟨k₁, ⟨hk₁, f1⟩, k₂, ⟨hk₂, f2⟩, e⟩
 have hxxN : x * x ∈ N := by
  apply hΦ' _ hxx; have e : (x * x)⁻¹ * (x⁻¹ * (x * x) * x) = 1 := by group
  rw [e]; exact N.one_mem
 obtain ⟨k₁, hk₁, ū, hū, hxxe⟩ := (hmemN _).mp hxxN
 have hx2e : x ^ 2 = k₁ * ū := by
  rw [pow_two]; exact hxxe
 have hk₁ū : Commute k₁ ū := hcomm k₁ hk₁ ū hū
 have hpowK₂ : ∀ a ∈ K₁, ∀ b ∈ K₂, ∀ m : ℕ, (a * b) ^ m = 1 -> b ^ m = 1 := by
  intro a ha b hb m hm; rw [(show Commute a b from hcomm a ha b hb).mul_pow] at hm
  have h1 : b ^ m = (a ^ m)⁻¹ := eq_inv_of_mul_eq_one_right hm
  exact hint _ (by rw [h1]; exact K₁.inv_mem (K₁.pow_mem ha m)) (K₂.pow_mem hb m)
 have hū4 : ū ^ 4 = 1 := by
  apply hpowK₂ k₁ hk₁ ū hū 4; rw [<- hx2e, <- pow_mul]; exact hx8
 have hū2 : ū ^ 2 ≠ 1 := by
  intro h
  have hx4 : x ^ 4 = k₁ ^ 2 := by
   calc x ^ 4 = (x ^ 2) ^ 2 := pow_mul x 2 2
    _ = k₁ ^ 2 * ū ^ 2 := by rw [hx2e, hk₁ū.mul_pow]
    _ = k₁ ^ 2 := by rw [h, mul_one]
  have hfixV₁ : ∀ v ∈ V₁, act (x ^ 4) v = v := fun v hv => by
   rw [hx4]; exact (K₁.pow_mem hk₁ 2).2 v hv
  have h1 : x ^ 4 = 1 := by
   apply hinjact; apply MulEquiv.ext; intro v; obtain ⟨a, ha, b, hb, rfl⟩ := hsum v
   have hcomm4 : act (x ^ 4) (act x b) = act x (act (x ^ 4) b) := by
    rw [<- act_mul_apply, <- act_mul_apply, <- pow_succ, <- pow_succ']
   rw [map_one, MulAut.one_apply, map_mul, hfixV₁ a ha, hcomm4, hfixV₁ b hb]
  have hd := orderOf_dvd_of_pow_eq_one h1; rw [hx] at hd; omega
 have hε2 : ū ^ 2 * ū ^ 2 = 1 := by
  rw [<- pow_add]; exact hū4
 have hεinv : (ū ^ 2)⁻¹ = ū ^ 2 := inv_eq_of_mul_eq_one_left hε2
 have hcentū : ∀ c ∈ K₂, c * ū = ū * c -> c ∈ Subgroup.zpowers ū := by
  intro c hc hcū; have hc'' : x * c * x⁻¹ ∈ K₁ := by simpa [inv_inv] using hconjK x⁻¹ hxi c hc
  have hx2c : x ^ 2 * c = c * x ^ 2 := by
   calc x ^ 2 * c = k₁ * (ū * c) := by rw [hx2e, mul_assoc]
    _ = k₁ * (c * ū) := by rw [hcū]
    _ = c * k₁ * ū := by rw [<- mul_assoc, hcomm k₁ hk₁ c hc]
    _ = c * x ^ 2 := by rw [hx2e, mul_assoc]
  have hh : x * (x * c * x⁻¹ * c) * x⁻¹ = x * c * x⁻¹ * c := by
   calc x * (x * c * x⁻¹ * c) * x⁻¹ = (x ^ 2 * c) * (x ^ 2)⁻¹ * (x * c * x⁻¹) := by
         rw [pow_two]; group
    _ = c * (x * c * x⁻¹) := by rw [hx2c, mul_inv_cancel_right]
    _ = x * c * x⁻¹ * c := (hcomm _ hc'' c hc).symm
  have hmem : x * c * x⁻¹ * c ∈ Subgroup.zpowers x := by
   rw [<- hCx]
   exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hh).symm
  obtain ⟨i, -, hie⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hx]; decide) hmem
  have hprodH : x * c * x⁻¹ * c ∈ H₁ := H₁.mul_mem hc''.1 hc.1
  rcases Nat.even_or_odd' i with ⟨j, hj | hj⟩
  ·rw [hj, pow_mul, hx2e, hk₁ū.mul_pow] at hie
   obtain ⟨-, h2⟩ := huniq _ (K₁.pow_mem hk₁ j) _ (K₂.pow_mem hū j) _ hc'' _ hc hie; rw [<- h2]
   exact Subgroup.npow_mem_zpowers ū j
  ·exfalso
   apply hxH
   have h1 : (x ^ 2) ^ j * x ∈ H₁ := by
    rw [<- pow_mul, <- pow_succ, <- hj, hie]; exact hprodH
   have h2 : (x ^ 2) ^ j ∈ H₁ := by
    rw [pow_two]; exact H₁.pow_mem hxx j
   have h3 := H₁.mul_mem (H₁.inv_mem h2) h1; rwa [inv_mul_cancel_left] at h3
 obtain ⟨hθ, hab⟩ := inverts_of_fixed_point_free H₁ N hxxN hΦ'
 have hsq : ∀ a ∈ H₁, a * a ∈ N -> a ∈ N := by
  intro a ha haa; apply hΦ' a ha
  have e : a⁻¹ * (x⁻¹ * a * x) = (a * a)⁻¹ * (a * (x⁻¹ * a * x)) := by group
  rw [e]; exact N.mul_mem (N.inv_mem haa) (hθ a ha)
 have hsqpow : ∀ a ∈ H₁, ∀ n : ℕ, a ^ 2 ^ n ∈ N -> a ∈ N := by
  intro a ha n
  induction n with
  | zero =>
   intro h; rwa [pow_zero, pow_one] at h
  | succ n ih =>
   intro h; apply ih; apply hsq _ (H₁.pow_mem ha _); rwa [<- pow_add, <- two_mul, <- pow_succ']
 have hpowV : ∀ a ∈ H₁, ∀ b ∈ H₁, (∀ v ∈ V₁, act a v = act b v) -> ∀ j : ℕ, ∀ v ∈ V₁,
   act (a ^ j) v = act (b ^ j) v := by
  intro a _ b hb hab' j
  induction j with
  | zero =>
   intro v _; rw [pow_zero, pow_zero]
  | succ j ih =>
   intro v hv; rw [pow_succ, pow_succ, act_mul_apply, act_mul_apply, hab' v hv]
   exact ih _ (hinv b hb v hv)
 have hK₂n : (K₂.subgroupOf H₁).Normal := ⟨fun n hn g => by
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  exact hnormK₂ g g.2 n hn⟩
 have hall : ∀ h ∈ H₁, h ∈ N := by
  intro h₀ hh₀; by_contra hh₀N
  obtain ⟨k, hk, hke⟩ := exists_mul_mem_commute_sq_of_self_centralizing (K₂.subgroupOf H₁)
   (u := (⟨ū, hū.1⟩ : H₁)) (Subgroup.mem_subgroupOf.mpr hū) (Subtype.ext hū4)
   (fun h => hū2 (congrArg Subtype.val h))
   (fun c hc hcu => by
    obtain ⟨n, hn⟩ := hcentū (c : H) (Subgroup.mem_subgroupOf.mp hc)
     (congrArg Subtype.val hcu)
    have hn' : ū ^ n = (c : H) := hn; refine Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext ?_⟩
    rw [Subgroup.coe_zpow]
    exact hn')
   (⟨h₀, hh₀⟩ : H₁)
  have hkK : (k : H) ∈ K₂ := Subgroup.mem_subgroupOf.mp hk
  have hmε : h₀ * (k : H) * ū ^ 2 = ū ^ 2 * (h₀ * (k : H)) := congrArg Subtype.val hke
  have hmH : h₀ * (k : H) ∈ H₁ := H₁.mul_mem hh₀ k.2
  have hmN : h₀ * (k : H) ∉ N := fun h => hh₀N (by
   have h' := N.mul_mem h (N.inv_mem (hK₂N _ hkK))
   rwa [mul_inv_cancel_right] at h')
  obtain ⟨a, r, hr', ho⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos (h₀ * (k : H))).ne'
  obtain ⟨y, hy, hyN, hyr, hyε⟩ : ∃ y ∈ H₁, y ∉ N ∧ y ^ r = 1 ∧ Commute (ū ^ 2) y :=
   ⟨(h₀ * (k : H)) ^ 2 ^ a, H₁.pow_mem hmH _, fun h => hmN (hsqpow _ hmH a h),
    by rw [<- pow_mul, <- ho, pow_orderOf_eq_one],
    (Commute.pow_right (show Commute (ū ^ 2) (h₀ * (k : H)) from hmε.symm) _)⟩
  have hεr : (ū ^ 2) ^ r = ū ^ 2 := by
   obtain ⟨j, hj⟩ := hr'; rw [hj, pow_succ, pow_mul, pow_two (ū ^ 2), hε2, one_pow, one_mul]
  obtain ⟨n₁, hn₁, n₂, hn₂, hn⟩ := (hmemN _).mp (hθ y hy)
  have hc₁' : x * (n₂⁻¹ * ū ^ 2) * x⁻¹ ∈ K₁ := by
   simpa [inv_inv] using hconjK x⁻¹ hxi _ (K₂.mul_mem (K₂.inv_mem hn₂) (K₂.pow_mem hū 2))
  have hconj : x⁻¹ * (y * (x * (n₂⁻¹ * ū ^ 2) * x⁻¹)) * x = y⁻¹ * (n₁ * ū ^ 2) := by
   calc x⁻¹ * (y * (x * (n₂⁻¹ * ū ^ 2) * x⁻¹)) * x
     = y⁻¹ * (y * (x⁻¹ * y * x)) * (n₂⁻¹ * ū ^ 2) := by group
    _ = y⁻¹ * (n₁ * n₂) * (n₂⁻¹ * ū ^ 2) := by rw [hn]
    _ = y⁻¹ * (n₁ * ū ^ 2) := by group
  obtain ⟨c₁, hc₁, hc₁e⟩ : ∃ c₁ ∈ K₁, x⁻¹ * (y * c₁) * x = y⁻¹ * (n₁ * ū ^ 2) :=
   ⟨_, hc₁', hconj⟩
  have hhH : y * c₁ ∈ H₁ := H₁.mul_mem hy hc₁.1
  have hhr : ∀ v ∈ V₁, act ((y * c₁) ^ r) v = v := fun v hv => by
   rw [hpowV _ hhH y hy (fun w hw => by rw [act_mul_apply, hc₁.2 w hw]) r v hv, hyr,
    act_one_apply]
  obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_inv_of_rational hr (y * c₁)); by_cases hgH : g ∈ H₁
  ·
   apply hyN; apply hsq y hy
   have e : y * y = (y * g * y⁻¹ * g⁻¹) * (g * (y * c₁) * g⁻¹ * (y * c₁)) *
     (c₁⁻¹ * (y⁻¹ * (g * c₁⁻¹ * g⁻¹) * y⁻¹⁻¹)) := by group
   rw [e, hg, inv_mul_cancel, mul_one]
   exact N.mul_mem (hab y hy g hgH) (N.mul_mem (N.inv_mem (hK₁N _ hc₁))
    (hNn.conj_mem _ (hNn.conj_mem _ (N.inv_mem (hK₁N _ hc₁)) g) y⁻¹))
  ·
   have ha' : g⁻¹ * x ∈ H₁ := (Subgroup.mul_mem_iff_of_index_two hidx).mpr
    ⟨fun h => absurd (inv_mem_iff.mp h) hgH, fun h => absurd h hxH⟩
   have hw : (x⁻¹ * (y * c₁) * x)⁻¹ = ū ^ 2 * n₁⁻¹ * y := by
    rw [hc₁e, mul_inv_rev, mul_inv_rev, inv_inv, hεinv, mul_assoc]
   have hee : y * c₁ = (g⁻¹ * x) * (ū ^ 2 * n₁⁻¹ * y) * (g⁻¹ * x)⁻¹ := by
    rw [<- hw]
    calc y * c₁ = g⁻¹ * (g * (y * c₁) * g⁻¹) * g := by group
     _ = g⁻¹ * (y * c₁)⁻¹ * g := by rw [hg]
     _ = (g⁻¹ * x) * (x⁻¹ * (y * c₁) * x)⁻¹ * (g⁻¹ * x)⁻¹ := by group
   have hwH : ū ^ 2 * n₁⁻¹ * y ∈ H₁ :=
    H₁.mul_mem (H₁.mul_mem (H₁.pow_mem hū.1 2) (H₁.inv_mem hn₁.1)) hy
   have hεyH : ū ^ 2 * y ∈ H₁ := H₁.mul_mem (H₁.pow_mem hū.1 2) hy
   have hwr : ∀ u ∈ V₁, act ((ū ^ 2 * n₁⁻¹ * y) ^ r) u = act (ū ^ 2) u := fun u hu => by
    rw [hpowV _ hwH _ hεyH (fun w hw' => by
     rw [act_mul_apply, act_mul_apply, act_mul_apply,
      (K₁.inv_mem hn₁).2 _ (hinv y hy w hw')]) r u hu, hyε.mul_pow, hyr, mul_one, hεr]
   have hεK₁ : ū ^ 2 ∈ K₁ := by
    refine ⟨H₁.pow_mem hū.1 2, fun u hu => ?_⟩
    have h1 := hhr _ (hinv _ ha' u hu)
    rw [hee, conj_pow, act_mul_apply, act_mul_apply, act_inv_apply_eq rfl, hwr u hu] at h1
    exact (act (g⁻¹ * x)).injective h1
   exact hū2 (hint _ hεK₁ (K₂.pow_mem hū 2))
 exact false_of_split_index_two hcfg hx H₁ hidx hxH V₁ hinv hdisj hsum (fun h hh => by
  obtain ⟨a, ha, b, hb, e⟩ := (hmemN h).mp (hall h hh)
  exact ⟨a, ha.1, b, hb.1, ha.2, hb.2, e⟩)
theorem false_of_normal_four_of_fixed_point_free {H : Type} [Group H] [Finite H]
  [Group.IsSolvable H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x : H}
  (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8) {b : H} (hb : b ^ 2 = 1)
  (hbx : b * x * b⁻¹ = x ^ 5)
  (hE : ∀ g : H,
   (g * x ^ 4 * g⁻¹ = x ^ 4 ∨ g * x ^ 4 * g⁻¹ = b ∨ g * x ^ 4 * g⁻¹ = b * x ^ 4) ∧
   (g * b * g⁻¹ = x ^ 4 ∨ g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * x ^ 4))
  (hΦ : ∀ h : H, h * b = b * h →
   (∃ k₁ k₂ : H, k₁ * b = b * k₁ ∧ k₂ * b = b * k₂ ∧
    (∀ v : V, act b v = v -> act k₁ v = v) ∧ (∀ v : V, act b v = v⁻¹ -> act k₂ v = v) ∧
    h⁻¹ * (x⁻¹ * h * x) = k₁ * k₂) →
   ∃ k₁ k₂ : H, k₁ * b = b * k₁ ∧ k₂ * b = b * k₂ ∧
    (∀ v : V, act b v = v -> act k₁ v = v) ∧ (∀ v : V, act b v = v⁻¹ -> act k₂ v = v) ∧
    h = k₁ * k₂) : False := by
 obtain ⟨-, hidx, hxC, hinv, hxV, hVm, hsum⟩ :=
  index_two_setting_of_normal_four hcfg hx hb hbx hE
 have h5 := ModCfg.pow_five hcfg
 let V₁ : Subgroup V :=
  {carrier := {v | act b v = v}
   one_mem' := map_one (act b)
   mul_mem' := fun {u w} hu hw => by
    change act b (u * w) = u * w
    rw [map_mul, show act b u = u from hu, show act b w = w from hw]
   inv_mem' := fun {u} hu => by
    change act b u⁻¹ = u⁻¹
    rw [map_inv, show act b u = u from hu] }
 refine false_of_fixed_point_free_index_two hcfg hx (Subgroup.centralizer ({b} : Set H)) hidx
  hxC V₁ (fun h hh v hv => hinv h hh v hv) ?_ ?_ ?_
 ·intro v hv hxv
  have h1 : act b (act x v) = act x v := hxv; rw [hxV v hv] at h1
  have h2 : act x v = 1 := eq_one_of_inv_eq_self_of_pow_five (h5 _) h1
  exact (act x).injective (h2.trans (map_one (act x)).symm)
 ·intro v
  obtain ⟨a, c, ha, hc, he⟩ := hsum v; exact ⟨a, ha, c, hc, he⟩
 ·rintro h hh ⟨k₁, hk₁, k₂, hk₂, hk₁V, hk₂V, he⟩
  obtain ⟨k₁', k₂', hk₁', hk₂', hk₁V', hk₂V', he'⟩ :=
   hΦ h (Subgroup.mem_centralizer_singleton_iff.mp hh)
    ⟨k₁, k₂, Subgroup.mem_centralizer_singleton_iff.mp hk₁,
     Subgroup.mem_centralizer_singleton_iff.mp hk₂, fun v hv => hk₁V v hv,
     fun v hv => by
      obtain ⟨c, hc, rfl⟩ := hVm v hv
      exact hk₂V c hc, he⟩
  exact ⟨k₁', Subgroup.mem_centralizer_singleton_iff.mpr hk₁', k₂',
   Subgroup.mem_centralizer_singleton_iff.mpr hk₂', fun v hv => hk₁V' v hv,
   fun v hv => hk₂V' _ (hxV v hv), he'⟩
theorem false_of_orderOf_eq_eight_of_links_fixed_point_free {H : Type} [Group H] [Finite H]
  [Group.IsSolvable H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x : H}
  (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8)
  (hG2 : ∀ b : H, b ^ 2 = 1 -> b * x * b⁻¹ = x ^ 5 -> ∀ g : H,
   (g * x ^ 4 * g⁻¹ = x ^ 4 ∨ g * x ^ 4 * g⁻¹ = b ∨ g * x ^ 4 * g⁻¹ = b * x ^ 4) ∧
   (g * b * g⁻¹ = x ^ 4 ∨ g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * x ^ 4))
  (hG3 : ∀ b : H, b ^ 2 = 1 -> b * x * b⁻¹ = x ^ 5 →
   (∀ g : H,
    (g * x ^ 4 * g⁻¹ = x ^ 4 ∨ g * x ^ 4 * g⁻¹ = b ∨ g * x ^ 4 * g⁻¹ = b * x ^ 4) ∧
    (g * b * g⁻¹ = x ^ 4 ∨ g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * x ^ 4)) →
   (∀ v : V, act (x ^ 4) v = v⁻¹) →
   (Subgroup.centralizer ({b} : Set H)).index = 2 →
   ∀ h : H, h * b = b * h →
    (∃ k₁ k₂ : H, k₁ * b = b * k₁ ∧ k₂ * b = b * k₂ ∧
     (∀ v : V, act b v = v -> act k₁ v = v) ∧ (∀ v : V, act b v = v⁻¹ -> act k₂ v = v) ∧
     h⁻¹ * (x⁻¹ * h * x) = k₁ * k₂) →
    ∃ k₁ k₂ : H, k₁ * b = b * k₁ ∧ k₂ * b = b * k₂ ∧
     (∀ v : V, act b v = v -> act k₁ v = v) ∧ (∀ v : V, act b v = v⁻¹ -> act k₂ v = v) ∧
     h = k₁ * k₂) : False := by
 obtain ⟨b, -, hb, hbx, -, -⟩ :=
  exists_involution_conj_pow_five hx (ModCfg.centralizer_eq_zpowers hcfg hx)
   (ModCfg.isRational hcfg x 5 (by rw [hx]; decide))
 have hE := hG2 b hb hbx
 obtain ⟨hneg, hidx, -, -, -, -, -⟩ := index_two_setting_of_normal_four hcfg hx hb hbx hE
 exact false_of_normal_four_of_fixed_point_free hcfg hx hb hbx hE (hG3 b hb hbx hE hneg hidx)
theorem false_of_orderOf_eq_eight_of_not_three_dvd_of_fixed_point_free {H : Type} [Group H]
  [Finite H] [Group.IsSolvable H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x : H}
  (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8) (h3 : ¬ 3 ∣ Nat.card H)
  (hG3 : ∀ b : H, b ^ 2 = 1 -> b * x * b⁻¹ = x ^ 5 →
   (∀ g : H,
    (g * x ^ 4 * g⁻¹ = x ^ 4 ∨ g * x ^ 4 * g⁻¹ = b ∨ g * x ^ 4 * g⁻¹ = b * x ^ 4) ∧
    (g * b * g⁻¹ = x ^ 4 ∨ g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * x ^ 4)) →
   (∀ v : V, act (x ^ 4) v = v⁻¹) →
   (Subgroup.centralizer ({b} : Set H)).index = 2 →
   ∀ h : H, h * b = b * h →
    (∃ k₁ k₂ : H, k₁ * b = b * k₁ ∧ k₂ * b = b * k₂ ∧
     (∀ v : V, act b v = v -> act k₁ v = v) ∧ (∀ v : V, act b v = v⁻¹ -> act k₂ v = v) ∧
     h⁻¹ * (x⁻¹ * h * x) = k₁ * k₂) →
    ∃ k₁ k₂ : H, k₁ * b = b * k₁ ∧ k₂ * b = b * k₂ ∧
     (∀ v : V, act b v = v -> act k₁ v = v) ∧ (∀ v : V, act b v = v⁻¹ -> act k₂ v = v) ∧
     h = k₁ * k₂) : False := by
 have hprimes := (ModCfg.out hcfg).2.2.1
 have hP : IsPGroup 2 H := by
  refine IsPGroup.of_card (n := (Nat.card H).primeFactorsList.length)
   (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_)
  intro d hd hdvd; rcases hprimes d hd hdvd with h | h
  ·exact h
  ·exact absurd (h ▸ hdvd) h3
 exact false_of_orderOf_eq_eight_of_links_fixed_point_free hcfg hx
  (fun b hb hbx => normal_four_of_isPGroup_two hP hx (ModCfg.centralizer_eq_zpowers hcfg hx) hb hbx)
  hG3
theorem exists_commuting_scalar_of_not_commute {H : Type} [Group H] {V : Type} [CommGroup V]
  {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8) {b : H}
  (hb : b ^ 2 = 1) (hbx : b * x * b⁻¹ = x ^ 5) (hneg : ∀ v : V, act (x ^ 4) v = v⁻¹)
  (hidx : (Subgroup.centralizer ({b} : Set H)).index = 2) {e : H} (he : e * b ≠ b * e) :
  (∀ v : V, act b v = v -> act b (act e v) = (act e v)⁻¹) ∧
  (∀ v : V, act b v = v⁻¹ -> act b (act e v) = act e v) ∧
  (∀ v : V, act b v = v -> act (e * e) v = v -> ∀ l : ℕ, l.Coprime 5 →
   ∃ g : H, g * b = b * g ∧ g * e = e * g ∧ act g v = v ^ l) ∧
  (∀ g : H, g * b = b * g -> g * e = e * g -> (∀ v : V, act b v = v -> act g v = v) -> g = 1) := by
 have hinjact := ModCfg.injective hcfg; have h5 := ModCfg.pow_five hcfg; have hcfg' := hcfg
 obtain ⟨-, -, -, -, -, -, -, -, -, hRAT, -, -⟩ := ModCfg.out hcfg'
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have h44 : x ^ 4 * x ^ 4 = 1 := by
  rw [<- pow_add]; exact hx8
 have hx4ne : x ^ 4 ≠ 1 := fun h => by
  have hd := orderOf_dvd_of_pow_eq_one h; rw [hx] at hd; omega
 have hbb : b * b = 1 := by
  rw [<- pow_two]; exact hb
 have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_left hbb
 have hxb : x * b * x⁻¹ = b * x ^ 4 := by
  have h2 : x * b = b * x ^ 5 := by
   calc x * b = b * (b * x * b⁻¹) := by rw [hbinv, <- mul_assoc, <- mul_assoc, hbb, one_mul]
    _ = b * x ^ 5 := by rw [hbx]
  exact mul_inv_eq_iff_eq_mul.mpr (by rw [mul_assoc, <- pow_succ]; exact h2)
 have hcent : ∀ g : H, g * x ^ 4 = x ^ 4 * g := by
  intro g; apply hinjact; apply MulEquiv.ext; intro v
  rw [act_mul_apply, act_mul_apply, hneg, hneg, map_inv]
 have hmemC : ∀ g : H, g ∈ Subgroup.centralizer ({b} : Set H) ↔ g * b = b * g := fun g =>
  Subgroup.mem_centralizer_singleton_iff
 have heC : e ∉ Subgroup.centralizer ({b} : Set H) := fun h => he ((hmemC e).mp h)
 have hxiC : x⁻¹ ∉ Subgroup.centralizer ({b} : Set H) := by
  intro h; have h1 := (hmemC x).mp (inv_mem_iff.mp h)
  have h2 : b * x ^ 4 = b := by rw [<- hxb, h1, mul_inv_cancel_right]
  exact hx4ne (mul_left_cancel (a := b) (by rw [h2, mul_one]))
 have hcb : e * x⁻¹ * b = b * (e * x⁻¹) :=
  (hmemC _).mp ((Subgroup.mul_mem_iff_of_index_two hidx).mpr
   ⟨fun h => absurd h heC, fun h => absurd h hxiC⟩)
 have h1 : e * b * e⁻¹ = b * x ^ 4 := by
  calc e * b * e⁻¹ = (e * x⁻¹) * (x * b * x⁻¹) * (e * x⁻¹)⁻¹ := by group
   _ = (e * x⁻¹) * (b * x ^ 4) * (e * x⁻¹)⁻¹ := by rw [hxb]
   _ = ((e * x⁻¹) * b) * (x ^ 4 * (e * x⁻¹)⁻¹) := by simp only [mul_assoc]
   _ = (b * (e * x⁻¹)) * ((e * x⁻¹)⁻¹ * x ^ 4) := by rw [hcb, hcent]
   _ = b * x ^ 4 := by rw [mul_assoc, mul_inv_cancel_left]
 have heb : b * e = e * (b * x ^ 4) := by
  have h2 : e * b = b * x ^ 4 * e := mul_inv_eq_iff_eq_mul.mp h1
  calc b * e = b * (e * x ^ 4) * x ^ 4 := by rw [mul_assoc, mul_assoc, h44, mul_one]
   _ = b * (x ^ 4 * e) * x ^ 4 := by rw [hcent e]
   _ = (b * x ^ 4 * e) * x ^ 4 := by simp only [mul_assoc]
   _ = e * b * x ^ 4 := by rw [<- h2]
   _ = e * (b * x ^ 4) := mul_assoc _ _ _
 have hswap₁ : ∀ v : V, act b v = v -> act b (act e v) = (act e v)⁻¹ := by
  intro v hv; rw [<- act_mul_apply, heb, act_mul_apply, act_mul_apply, hneg, map_inv, hv, map_inv]
 have hswap₂ : ∀ v : V, act b v = v⁻¹ -> act b (act e v) = act e v := by
  intro v hv; rw [<- act_mul_apply, heb, act_mul_apply, act_mul_apply, hneg, map_inv, hv, inv_inv]
 have h6 : ∀ u : V, u = (u * u) ^ 3 := fun u => by
  rw [<- pow_two, <- pow_mul]; exact ((pow_succ u 5).trans (by rw [h5 u, one_mul])).symm
 refine ⟨hswap₁, hswap₂, ?_, ?_⟩
 ·intro v hv hev l hl
  have hfix : act e (v * act e v) = v * act e v := by
   rw [map_mul, <- act_mul_apply act e e, hev, mul_comm]
  obtain ⟨g, hg, hgw⟩ := hRAT e _ hfix 1 (Nat.coprime_one_left _) l hl; rw [pow_one] at hg
  have hge : g * e = e * g := mul_inv_eq_iff_eq_mul.mp hg
  obtain ⟨g', hg'b, hg'e, hg'w⟩ : ∃ g' : H, g' * b = b * g' ∧ g' * e = e * g' ∧
    act g' (v * act e v) = (v * act e v) ^ l := by
   by_cases hgC : g ∈ Subgroup.centralizer ({b} : Set H)
   ·exact ⟨g, (hmemC g).mp hgC, hge, hgw⟩
   ·refine ⟨g * e, (hmemC _).mp ((Subgroup.mul_mem_iff_of_index_two hidx).mpr
     ⟨fun h => absurd h hgC, fun h => absurd h heC⟩), ?_, ?_⟩
    ·rw [<- mul_assoc e, <- hge]
    ·rw [act_mul_apply, hfix]
     exact hgw
  refine ⟨g', hg'b, hg'e, ?_⟩
  have hA : act b (act g' v) = act g' v := by
   rw [<- act_mul_apply, <- hg'b, act_mul_apply, hv]
  have hB : act b (act g' (act e v)) = (act g' (act e v))⁻¹ := by
   rw [<- act_mul_apply, <- hg'b, act_mul_apply, hswap₁ v hv, map_inv]
  have h2 : act g' v * act g' (act e v) = v ^ l * (act e v) ^ l := by
   rw [<- map_mul, hg'w, mul_pow]
  have h3 := congrArg (act b) h2
  rw [map_mul, map_mul, hA, hB, map_pow, map_pow, hv, hswap₁ v hv, inv_pow] at h3
  have hsq : act g' v * act g' v = v ^ l * v ^ l := by
   rw [<- mul_mul_mul_inv_eq (act g' v) (act g' (act e v)), h2, h3, mul_mul_mul_inv_eq]
  exact (h6 _).trans ((congrArg (· ^ 3) hsq).trans (h6 _).symm)
 ·intro g hgb hge hgV
  have hgV' : ∀ v : V, act b v = v⁻¹ -> act g v = v := by
   intro v hv; have h2 := hgV _ (hswap₂ v hv); rw [<- act_mul_apply, hge, act_mul_apply] at h2
   exact (act e).injective h2
  apply hinjact; apply MulEquiv.ext; intro v
  have abb : act b (act b v) = v := by rw [<- act_mul_apply, hbb, act_one_apply]
  have ha : act b ((v * act b v) ^ 3) = (v * act b v) ^ 3 := by
   rw [map_pow, map_mul, abb, mul_comm]
  have hm : act b ((v * (act b v)⁻¹) ^ 3) = ((v * (act b v)⁻¹) ^ 3)⁻¹ := by
   rw [map_pow, map_mul, map_inv, abb, <- inv_pow, mul_inv_rev, inv_inv]
  have hv6 : v = (v * act b v) ^ 3 * (v * (act b v)⁻¹) ^ 3 := by
   rw [<- mul_pow, mul_mul_mul_inv_eq, <- pow_two, <- pow_mul]
   exact ((pow_succ v 5).trans (by rw [h5 v, one_mul])).symm
  rw [map_one, MulAut.one_apply]
  calc act g v = act g ((v * act b v) ^ 3 * (v * (act b v)⁻¹) ^ 3) := by rw [<- hv6]
   _ = (v * act b v) ^ 3 * (v * (act b v)⁻¹) ^ 3 := by rw [map_mul, hgV _ ha, hgV' _ hm]
   _ = v := hv6.symm
theorem exists_involution_not_commute {H : Type*} [Group H] {x : H} (hx : orderOf x = 8)
  (hC : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x) (h3 : IsConj x (x ^ 3))
  {b : H} (hb : b ^ 2 = 1) (hbx : b * x * b⁻¹ = x ^ 5)
  (hidx : (Subgroup.centralizer ({b} : Set H)).index = 2) :
  ∃ e : H, e ^ 2 = 1 ∧ e * b ≠ b * e ∧ (e * x * e⁻¹ = x ^ 3 ∨ e * x * e⁻¹ = x⁻¹) := by
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hmodeq : ∀ {i j : ℕ}, i ≡ j [MOD 8] -> x ^ i = x ^ j := fun h =>
  pow_eq_pow_of_modEq_of_pow_eq_one hx8 h
 have hx4ne : x ^ 4 ≠ 1 := fun h => by
  have hd := orderOf_dvd_of_pow_eq_one h; rw [hx] at hd; omega
 have hbb : b * b = 1 := by
  rw [<- pow_two]; exact hb
 have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_left hbb
 have hxb : x * b * x⁻¹ = b * x ^ 4 := by
  have h2 : x * b = b * x ^ 5 := by
   calc x * b = b * (b * x * b⁻¹) := by rw [hbinv, <- mul_assoc, <- mul_assoc, hbb, one_mul]
    _ = b * x ^ 5 := by rw [hbx]
  exact mul_inv_eq_iff_eq_mul.mpr (by rw [mul_assoc, <- pow_succ]; exact h2)
 have hmemC : ∀ g : H, g ∈ Subgroup.centralizer ({b} : Set H) ↔ g * b = b * g := fun g =>
  Subgroup.mem_centralizer_singleton_iff
 have hxC : x ∉ Subgroup.centralizer ({b} : Set H) := by
  intro h; have h1 := (hmemC x).mp h
  have h2 : b * x ^ 4 = b := by rw [<- hxb, h1, mul_inv_cancel_right]
  exact hx4ne (mul_left_cancel (a := b) (by rw [h2, mul_one]))
 obtain ⟨g, hg⟩ := isConj_iff.mp h3
 obtain ⟨m, hmb, hm⟩ : ∃ m : H, m * b = b * m ∧ m * x * m⁻¹ = x ^ 3 := by
  by_cases hgC : g ∈ Subgroup.centralizer ({b} : Set H)
  ·exact ⟨g, (hmemC g).mp hgC, hg⟩
  ·refine ⟨g * x, (hmemC _).mp ((Subgroup.mul_mem_iff_of_index_two hidx).mpr
    ⟨fun h => absurd h hgC, fun h => absurd h hxC⟩), ?_⟩
   rw [<- hg]; group
 have hmx : m * x = x ^ 3 * m := mul_inv_eq_iff_eq_mul.mp hm
 have hxm : x * m = m * x ^ 3 := by
  have h : (m * x * m⁻¹) ^ 3 = m * x ^ 3 * m⁻¹ := conj_pow
  rw [hm, <- pow_mul, hmodeq (show 3 * 3 ≡ 1 [MOD 8] by decide), pow_one] at h
  exact eq_mul_inv_iff_mul_eq.mp h
 have hm2 : m ^ 2 * x = x * m ^ 2 := by
  calc m ^ 2 * x = m * (m * x) := by rw [pow_two, mul_assoc]
   _ = m * x ^ 3 * m := by rw [hmx, mul_assoc]
   _ = x * m ^ 2 := by rw [<- hxm, mul_assoc, <- pow_two]
 have hmem : m ^ 2 ∈ Subgroup.zpowers x := by
  rw [<- hC]; exact Subgroup.mem_centralizer_singleton_iff.mpr hm2
 obtain ⟨i, hi8, hi⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hx]; decide) hmem
 rw [hx] at hi8
 have h3i : x ^ (3 * i) = x ^ i := by
  have h : (m * x * m⁻¹) ^ i = m * x ^ i * m⁻¹ := conj_pow; rw [hm, <- pow_mul, hi] at h
  rw [h, hi]; exact mul_inv_eq_iff_eq_mul.mpr ((pow_succ' m 2).symm.trans (pow_succ m 2))
 have hmod := pow_eq_pow_iff_modEq.mp h3i; rw [hx] at hmod
 have hmm : m * m = 1 ∨ m * m = x ^ 4 := by
  rw [<- pow_two, <- hi]; interval_cases i
  ·exact Or.inl (pow_zero x)
  ·exact absurd hmod (by decide)
  ·exact absurd hmod (by decide)
  ·exact absurd hmod (by decide)
  ·exact Or.inr rfl
  ·exact absurd hmod (by decide)
  ·exact absurd hmod (by decide)
  ·exact absurd hmod (by decide)
 rcases hmm with hmm | hmm
 ·
  refine ⟨m * b * x, ?_, fun h => hxC ((hmemC x).mpr ?_), Or.inr ?_⟩
  ·have hb3 : b * x ^ 3 * b = x ^ 7 := by
    have h : (b * x * b⁻¹) ^ 3 = b * x ^ 3 * b⁻¹ := conj_pow
    rw [hbx, <- pow_mul, hbinv, hmodeq (show 5 * 3 ≡ 7 [MOD 8] by decide)] at h
    exact h.symm
   calc (m * b * x) ^ 2 = m * b * (x * m) * b * x := by
         rw [pow_two]; simp only [mul_assoc]
    _ = m * (b * m) * x ^ 3 * b * x := by rw [hxm]; simp only [mul_assoc]
    _ = (m * m) * (b * x ^ 3 * b) * x := by rw [<- hmb]; simp only [mul_assoc]
    _ = 1 := by rw [hmm, one_mul, hb3, <- pow_succ]; exact hx8
  ·have h1 : (m * b)⁻¹ * (m * b * x * b) = x * b := by group
   have h2 : (m * b)⁻¹ * (b * (m * b * x)) = b * x := by
    rw [<- mul_assoc b, <- mul_assoc b, <- hmb]; group
   rw [<- h1, <- h2, h]
  ·calc m * b * x * x * (m * b * x)⁻¹ = m * (b * x * b⁻¹) * m⁻¹ := by group
    _ = (m * x * m⁻¹) ^ 5 := by rw [hbx, conj_pow]
    _ = x⁻¹ := by
     rw [hm, <- pow_mul, hmodeq (show 3 * 5 ≡ 7 [MOD 8] by decide)]
     exact eq_inv_of_mul_eq_one_left (by rw [<- pow_succ]; exact hx8)
 ·
  refine ⟨m * x, ?_, fun h => hxC ((hmemC x).mpr ?_), Or.inl ?_⟩
  ·calc (m * x) ^ 2 = m * (x * m) * x := by
         rw [pow_two]; simp only [mul_assoc]
    _ = (m * m) * (x ^ 3 * x) := by rw [hxm]; simp only [mul_assoc]
    _ = 1 := by rw [hmm, <- pow_succ, <- pow_add]; exact hx8
  ·have h1 : m⁻¹ * (m * x * b) = x * b := by group
   have h2 : m⁻¹ * (b * (m * x)) = b * x := by
    rw [<- mul_assoc b, <- hmb]; group
   rw [<- h1, <- h2, h]
  ·rw [<- hm]
   group
theorem exists_involution_with_eigenvector_property {H : Type} [Group H] [Finite H] {V : Type}
  [CommGroup V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8)
  {b : H} (hb : b ^ 2 = 1) (hbx : b * x * b⁻¹ = x ^ 5) (hneg : ∀ v : V, act (x ^ 4) v = v⁻¹)
  (hidx : (Subgroup.centralizer ({b} : Set H)).index = 2) :
  ∃ e : H, e ^ 2 = 1 ∧ e * b ≠ b * e ∧ (e * x * e⁻¹ = x ^ 3 ∨ e * x * e⁻¹ = x⁻¹) ∧
   (∀ v : V, act b v = v -> act b (act e v) = (act e v)⁻¹) ∧
   (∀ v : V, act b v = v -> ∀ l : ℕ, l.Coprime 5 →
    ∃ g : H, g * b = b * g ∧ g * e = e * g ∧ act g v = v ^ l) ∧
   (∀ g : H, g * b = b * g -> g * e = e * g -> (∀ v : V, act b v = v -> act g v = v) →
    g = 1) := by
 obtain ⟨e, he2, heb, hex⟩ := exists_involution_not_commute hx (ModCfg.centralizer_eq_zpowers hcfg hx)
  (ModCfg.isRational hcfg x 3 (by rw [hx]; decide)) hb hbx hidx
 obtain ⟨h1, -, h3, h4⟩ := exists_commuting_scalar_of_not_commute hcfg hx hb hbx hneg hidx heb
 refine ⟨e, he2, heb, hex, h1, fun v hv l hl => h3 v hv ?_ l hl, h4⟩
 rw [<- pow_two, he2, act_one_apply]
end M8

-- ===== M8TwoC5 =====

section M8TwoC5
theorem two_three_components {V : Type*} [CommGroup V] (h5 : ∀ v : V, v ^ 5 = 1) (e : MulAut V)
  {v : V} (hv : e (e v) = v⁻¹) :
  e (v ^ 3 * e v ^ 4) = (v ^ 3 * e v ^ 4) ^ 2 ∧ e (e v * v ^ 3) = (e v * v ^ 3) ^ 3 ∧
   v = (v ^ 3 * e v ^ 4) * (e v * v ^ 3) := by
 have hv' : e (e v) = v ^ 4 := hv.trans (inv_eq_pow_four (h5 v)); refine ⟨?_, ?_, ?_⟩
 ·rw [map_mul, map_pow, map_pow, hv', <- pow_mul, mul_pow, <- pow_mul, <- pow_mul, mul_comm]
  exact pow2_congr (h5 _) (h5 _) (by decide) (by decide)
 ·rw [map_mul, map_pow, hv', mul_pow, <- pow_mul, mul_comm]
  exact pow2_congr (h5 _) (h5 _) (by decide) (by decide)
 ·symm
  calc v ^ 3 * e v ^ 4 * (e v * v ^ 3) = (v ^ 3 * v ^ 3) * (e v ^ 4 * e v) := by ac_rfl
   _ = v := by
    rw [<- pow_add, <- pow_succ, h5 (e v), mul_one]; exact pow_six_eq_self (h5 v)
theorem exists_orbit_eq_of_free_card_eight {H V : Type*} [Group H] [Finite H] [CommGroup V]
  [Finite V] (act : H →* MulAut V) (H₁ Ψ : Subgroup H) (hH₁ : IsPGroup 2 H₁) (hle : Ψ ≤ H₁)
  (V₁ : Subgroup V) (hinv : ∀ g ∈ H₁, ∀ v ∈ V₁, act g v ∈ V₁) (hV : Nat.card V₁ = 25)
  (hΨ : Nat.card Ψ = 8) (hfree : ∀ g ∈ Ψ, ∀ v ∈ V₁, v ≠ 1 -> act g v = v -> g = 1) :
  ∃ v₀ ∈ V₁, v₀ ≠ 1 ∧ ∀ h ∈ H₁, ∃ ψ ∈ Ψ, act h v₀ = act ψ v₀ := by
 classical
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; by_contra hno
 let inst : MulAction H₁ {v : V // v ∈ V₁ ∧ v ≠ 1} :=
  {smul := fun g v => ⟨act (g : H) (v : V), hinv g g.2 v v.2.1, fun e =>
    v.2.2 ((act (g : H)).injective (e.trans (map_one _).symm))⟩
   one_smul := fun v => Subtype.ext (act_one_apply act (v : V))
   mul_smul := fun a b v => Subtype.ext (act_mul_apply act (a : H) (b : H) (v : V)) }
 have h16 : ∀ x : {v : V // v ∈ V₁ ∧ v ≠ 1}, 16 ∣ Nat.card (MulAction.orbit H₁ x) := by
  intro x; obtain ⟨n, hn⟩ := hH₁.card_orbit x
  have hinj : Function.Injective (fun ψ : Ψ =>
    (⟨(⟨(ψ : H), hle ψ.2⟩ : H₁) • x, MulAction.mem_orbit x _⟩ : MulAction.orbit H₁ x)) := by
   intro ψ ψ' he
   have he' : act (ψ : H) (x : V) = act (ψ' : H) (x : V) :=
    congrArg (fun o : MulAction.orbit H₁ x => ((o : {v : V // v ∈ V₁ ∧ v ≠ 1}) : V)) he
   have hfx : act ((ψ' : H)⁻¹ * (ψ : H)) (x : V) = (x : V) := by
    rw [act_mul_apply, he']; exact act_inv_apply_eq rfl
   have h1 := hfree _ (Ψ.mul_mem (Ψ.inv_mem ψ'.2) ψ.2) (x : V) x.2.1 x.2.2 hfx
   exact Subtype.ext (inv_mul_eq_one.mp h1).symm
  have hge : 8 ≤ 2 ^ n := by
   rw [<- hn, <- hΨ]; exact Nat.card_le_card_of_injective _ hinj
  have hne : 2 ^ n ≠ 8 := by
   intro e8; apply hno; refine ⟨(x : V), x.2.1, x.2.2, fun h hh => ?_⟩
   have hbij := (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [hΨ, hn, e8]⟩
   obtain ⟨ψ, hψ⟩ := hbij.2 ⟨(⟨h, hh⟩ : H₁) • x, MulAction.mem_orbit x _⟩
   exact ⟨ψ, ψ.2, (congrArg
    (fun o : MulAction.orbit H₁ x => ((o : {v : V // v ∈ V₁ ∧ v ≠ 1}) : V)) hψ).symm⟩
  have hn3 : 3 ≤ n := by
   by_contra hcon; have hn2 : n ≤ 2 := by omega
   have h1 : 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hn2
   norm_num at h1; omega
  have hn4 : 4 ≤ n := by
   by_contra hcon; have e3 : n = 3 := by omega
   exact hne (by rw [e3]; norm_num)
  rw [hn]; exact (show (16 : ℕ) = 2 ^ 4 by norm_num) ▸ pow_dvd_pow 2 hn4
 let : Fintype (Quotient (MulAction.orbitRel H₁ {v : V // v ∈ V₁ ∧ v ≠ 1})) := Fintype.ofFinite _
 have hcard := Nat.card_congr (MulAction.selfEquivSigmaOrbits H₁ {v : V // v ∈ V₁ ∧ v ≠ 1})
 rw [Nat.card_sigma] at hcard
 have hdvd : 16 ∣ Nat.card {v : V // v ∈ V₁ ∧ v ≠ 1} := by
  rw [hcard]; exact Finset.dvd_sum (fun ω _ => h16 _)
 have h24 := card_subtype_mem_ne_one V₁; rw [hV] at h24; omega
theorem exists_mem_act_eq_of_free_card_eight {H V : Type*} [Group H] [Finite H] [CommGroup V]
  [Finite V] (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1) (H₁ Ψ : Subgroup H)
  (hH₁ : IsPGroup 2 H₁) (hle : Ψ ≤ H₁) (V₁ : Subgroup V)
  (hinv : ∀ g ∈ H₁, ∀ v ∈ V₁, act g v ∈ V₁) (hV : Nat.card V₁ = 25) (hΨ : Nat.card Ψ = 8)
  (hfree : ∀ g ∈ Ψ, ∀ v ∈ V₁, v ≠ 1 -> act g v = v -> g = 1)
  (hdbl : ∀ v ∈ V₁, ∃ g ∈ Ψ, act g v = v ^ 2)
  (hsc : ∀ h ∈ H₁, ¬ ∀ v ∈ V₁, act h v = v ^ 2) (h : H) (hh : h ∈ H₁) :
  ∃ ψ ∈ Ψ, ∀ v ∈ V₁, act h v = act ψ v := by
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 obtain ⟨v₀, hv₀, hv₀1, horb⟩ :=
  exists_orbit_eq_of_free_card_eight act H₁ Ψ hH₁ hle V₁ hinv hV hΨ hfree
 have hov₀ : orderOf v₀ = 5 := orderOf_eq_prime (h5 v₀) hv₀1; obtain ⟨w, hw, hwv⟩ := hdbl v₀ hv₀
 have hwH : w ∈ H₁ := hle hw
 have hw4 : w ^ 4 = 1 := by
  apply hfree _ (Ψ.pow_mem hw 4) v₀ hv₀ hv₀1; rw [act_pow_eq act hwv 4]
  exact (pow_eq_pow_of_mod_five (h5 v₀) (show 2 ^ 4 % 5 = 1 % 5 by decide)).trans (pow_one v₀)
 have hw2 : w ^ 2 ≠ 1 := by
  intro e; have h1 := act_pow_eq act hwv 2; rw [e, act_one_apply] at h1
  exact hv₀1 (eq_one_of_pow_eq_pow_of_pow_five (h5 v₀) (m := 1) (n := 2 ^ 2) (by decide)
   ((pow_one v₀).trans h1))
 have hw22 : w ^ 2 * w ^ 2 = 1 := by
  rw [<- pow_add]; exact hw4
 have how : orderOf w = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) hw2 hw4
 have hw3inv : (w ^ 3)⁻¹ = w := inv_eq_of_mul_eq_one_left (by rw [<- pow_succ']; exact hw4)
 have hz : ∀ v ∈ V₁, act (w ^ 2) v = v⁻¹ := by
  intro v hv
  have hfix : act (w ^ 2) (v * act (w ^ 2) v) = v * act (w ^ 2) v := by
   rw [map_mul, <- act_mul_apply, hw22, act_one_apply, mul_comm]
  by_contra hne; have hu1 : v * act (w ^ 2) v ≠ 1 := fun e => hne (eq_inv_of_mul_eq_one_right e)
  exact hw2 (hfree _ (Ψ.pow_mem hw 2) _
   (V₁.mul_mem hv (hinv _ (H₁.pow_mem hwH 2) v hv)) hu1 hfix)
 have hww : ∀ v ∈ V₁, act w (act w v) = v⁻¹ := fun v hv => by
  rw [<- act_mul_apply, <- pow_two]; exact hz v hv
 have hE₂le : ((act w).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ V₁ ≤ V₁ := inf_le_right
 have hv₀E : v₀ ∈ ((act w).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ V₁ := ⟨hwv, hv₀⟩
 have hcard₂ : Nat.card (((act w).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ V₁ : Subgroup V) = 5 := by
  have hdvd := Subgroup.card_dvd_of_le hE₂le; rw [hV] at hdvd
  have h5le := five_le_card_of_mem h5 _ hv₀E hv₀1
  have hne25 : Nat.card (((act w).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ V₁ : Subgroup V) ≠ 25 := by
   intro e25; have heq := Subgroup.eq_of_le_of_card_ge hE₂le (by rw [hV, e25])
   apply hsc w hwH; intro v hv
   have hvE : v ∈ ((act w).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ V₁ := by
    rw [heq]; exact hv
   exact hvE.1
  obtain ⟨k, hk, hkc⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp
   ((show (25 : ℕ) = 5 ^ 2 by norm_num) ▸ hdvd)
  interval_cases k
  ·rw [hkc] at h5le
   norm_num at h5le
  ·rw [hkc]
   norm_num
  ·exact absurd (by rw [hkc]; norm_num) hne25
 have heq₂ : Subgroup.zpowers v₀ = ((act w).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ V₁ :=
  Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hv₀E)
   (by rw [hcard₂, Nat.card_zpowers, hov₀])
 have hE₂ : ∀ u ∈ V₁, act w u = u ^ 2 -> ∃ m : ℕ, m < 5 ∧ v₀ ^ m = u := by
  intro u hu hwu
  have hmem : u ∈ Subgroup.zpowers v₀ := by
   rw [heq₂]; exact ⟨hwu, hu⟩
  have h1 := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hov₀]; decide) hmem
  rwa [hov₀] at h1
 obtain ⟨W', hW'⟩ : ∃ W' : Subgroup Ψ, W' = Subgroup.zpowers (⟨w, hw⟩ : Ψ) := ⟨_, rfl⟩
 have hcardW : Nat.card W' = 4 := by rw [hW', Nat.card_zpowers, Subgroup.orderOf_mk, how]
 have hidx : W'.index = 2 := by
  have e := W'.card_mul_index; rw [hcardW, hΨ] at e; omega
 have hmemW : ∀ ψ : Ψ, ψ ∈ W' ↔ (ψ : H) ∈ Subgroup.zpowers w := by
  intro ψ; rw [hW']; constructor
  ·rintro ⟨k, hk⟩
   exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  ·rintro ⟨k, hk⟩
   exact ⟨k, Subtype.ext (by simpa using hk)⟩
 have hpowW : ∀ (ψ : Ψ) (j : ℕ), (ψ : H) = w ^ j -> ψ ∈ W' := fun ψ j e =>
  (hmemW ψ).mpr (e ▸ Subgroup.npow_mem_zpowers w j)
 have hout : ∀ q : Ψ, q ∉ W' -> act w (act (q : H) v₀) = (act (q : H) v₀) ^ 3 := by
  intro q hq
  have hqne : ∀ j : ℕ, act (q : H) v₀ = v₀ ^ 2 ^ j -> False := by
   intro j he
   have hfx : act ((w ^ j)⁻¹ * (q : H)) v₀ = v₀ := by
    rw [act_mul_apply, he]; exact act_inv_apply_eq (act_pow_eq act hwv j)
   have h1 := hfree _ (Ψ.mul_mem (Ψ.inv_mem (Ψ.pow_mem hw j)) q.2) v₀ hv₀ hv₀1 hfx
   exact hq (hpowW q j (inv_mul_eq_one.mp h1).symm)
  have hn := Subgroup.normal_of_index_eq_two hidx
  have hconj : (q : H) * w * (q : H)⁻¹ ∈ Subgroup.zpowers w :=
   (hmemW _).mp (hn.conj_mem ⟨w, hw⟩ (by rw [hW']; exact Subgroup.mem_zpowers _) q)
  obtain ⟨n, hn4, hne⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [how]; decide) hconj
  rw [how] at hn4
  have hy2 : act ((q : H) * w * (q : H)⁻¹) (act (q : H) v₀) = (act (q : H) v₀) ^ 2 := by
   rw [act_conj_apply, hwv, map_pow]
  rw [<- hne] at hy2; interval_cases n
  ·exfalso
   rw [pow_zero] at hne; have hw1 : w = 1 := conj_eq_one_iff.mp hne.symm
   exact hw2 (by rw [hw1, one_pow])
  ·exfalso
   rw [pow_one] at hy2; obtain ⟨m, hm5, hm⟩ := hE₂ _ (hinv _ (hle q.2) v₀ hv₀) hy2
   interval_cases m
   ·rw [pow_zero] at hm
    exact hv₀1 ((act (q : H)).injective (hm.symm.trans (map_one _).symm))
   ·exact hqne 0 (hm.symm.trans (pow_eq_pow_of_mod_five (h5 v₀) (by decide)))
   ·exact hqne 1 (hm.symm.trans (pow_eq_pow_of_mod_five (h5 v₀) (by decide)))
   ·exact hqne 3 (hm.symm.trans (pow_eq_pow_of_mod_five (h5 v₀) (by decide)))
   ·exact hqne 2 (hm.symm.trans (pow_eq_pow_of_mod_five (h5 v₀) (by decide)))
  ·exfalso
   have h1 : ((q : H) * w * (q : H)⁻¹) ^ 2 = 1 := by rw [<- hne, <- pow_mul]; exact hw4
   rw [conj_pow] at h1; exact hw2 (conj_eq_one_iff.mp h1)
  ·have h1 := act_inv_eq_cube_of_act_eq_sq (h5 _) hy2
   rwa [hw3inv] at h1
 obtain ⟨q₂, hq₂⟩ : ∃ q₂ : Ψ, q₂ ∉ W' := by
  by_contra hall
  have htop : W' = ⊤ := eq_top_iff.mpr (fun q _ => by_contra fun hq => hall ⟨q, hq⟩)
  rw [htop, Subgroup.index_top] at hidx; omega
 have hq₂i : q₂⁻¹ ∉ W' := fun hm => hq₂ (inv_mem_iff.mp hm)
 have hq₂H : (q₂ : H) ∈ H₁ := hle q₂.2
 obtain ⟨y₀, hy₀⟩ : ∃ y₀ : V, y₀ = act (q₂ : H) v₀ := ⟨_, rfl⟩
 have hy₀V : y₀ ∈ V₁ := by
  rw [hy₀]; exact hinv _ hq₂H v₀ hv₀
 have hy₀1 : y₀ ≠ 1 := fun e =>
  hv₀1 ((act (q₂ : H)).injective ((hy₀.symm.trans e).trans (map_one _).symm))
 have hwy : act w y₀ = y₀ ^ 3 := by
  rw [hy₀]; exact hout q₂ hq₂
 have hoy₀ : orderOf y₀ = 5 := orderOf_eq_prime (h5 y₀) hy₀1
 have hne23 : ∀ u : V, u ≠ 1 -> u ^ 2 ≠ u ^ 3 := fun u hu e =>
  hu (eq_one_of_pow_eq_pow_of_pow_five (h5 u) (m := 2) (n := 3) (by decide) e)
 have hy₀E : y₀ ∈ ((act w).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ V₁ := ⟨hwy, hy₀V⟩
 have hcard₃ : Nat.card (((act w).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ V₁ : Subgroup V) ≤ 5 := by
  have hinj : Function.Injective
    (fun p : (((act w).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ V₁ : Subgroup V) × (((act w).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ V₁ : Subgroup V) =>
     (⟨(p.1 : V) * (p.2 : V), V₁.mul_mem p.1.2.2 p.2.2.2⟩ : V₁)) := by
   rintro ⟨a, b⟩ ⟨a', b'⟩ hab
   have hab' : (a : V) * (b : V) = (a' : V) * (b' : V) := congrArg Subtype.val hab
   obtain ⟨e1, e2⟩ := eq_of_mul_eq_mul_of_disjoint (((act w).toMonoidHom.eqLocus (powMonoidHom 2))) (((act w).toMonoidHom.eqLocus (powMonoidHom 3)))
    (fun v hv2 hv3 => eq_one_of_pow_eq_pow_of_pow_five (h5 v) (m := 2) (n := 3) (by decide)
     (hv2.symm.trans hv3)) a.2.1 a'.2.1 b.2.1 b'.2.1 hab'
   exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
  have hle' := Nat.card_le_card_of_injective _ hinj; rw [Nat.card_prod, hcard₂, hV] at hle'; omega
 have heq₃ : Subgroup.zpowers y₀ = ((act w).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ V₁ :=
  Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hy₀E)
   (by rw [Nat.card_zpowers, hoy₀]; exact hcard₃)
 have hE₃ : ∀ u ∈ V₁, act w u = u ^ 3 -> ∃ m : ℕ, m < 5 ∧ y₀ ^ m = u := by
  intro u hu hwu
  have hmem : u ∈ Subgroup.zpowers y₀ := by
   rw [heq₃]; exact ⟨hwu, hu⟩
  have h1 := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hoy₀]; decide) hmem
  rwa [hoy₀] at h1
 have hdec : ∀ v ∈ V₁, ∃ i j : ℕ, v = v₀ ^ i * y₀ ^ j := by
  intro v hv; obtain ⟨hp, hq, hpq⟩ := two_three_components h5 (act w) (hww v hv)
  have hwvV : act w v ∈ V₁ := hinv w hwH v hv
  obtain ⟨i, -, hi⟩ := hE₂ _ (V₁.mul_mem (V₁.pow_mem hv 3) (V₁.pow_mem hwvV 4)) hp
  obtain ⟨j, -, hj⟩ := hE₃ _ (V₁.mul_mem hwvV (V₁.pow_mem hv 3)) hq
  exact ⟨i, j, by rw [hi, hj]; exact hpq⟩
 have hscal : ∀ (g : H) (β : ℕ), act g v₀ = v₀ ^ β -> act g y₀ = y₀ ^ β →
   ∀ v ∈ V₁, act g v = v ^ β := by
  intro g β h1 h2 v hv; obtain ⟨i, j, rfl⟩ := hdec v hv
  rw [map_mul, map_pow, map_pow, h1, h2, mul_pow, <- pow_mul, <- pow_mul, <- pow_mul, <- pow_mul,
   mul_comm β i, mul_comm β j]
 obtain ⟨ψ, hψ, hψv⟩ := horb h hh; obtain ⟨s, hs⟩ : ∃ s : H, s = ψ⁻¹ * h := ⟨_, rfl⟩
 have hsH : s ∈ H₁ := by
  rw [hs]; exact H₁.mul_mem (H₁.inv_mem (hle hψ)) hh
 have hs0 : act s v₀ = v₀ := by
  rw [hs, act_mul_apply, hψv]; exact act_inv_apply_eq rfl
 suffices hstriv : ∀ v ∈ V₁, act s v = v by
  refine ⟨ψ, hψ, fun v hv => ?_⟩
  have h1 := congrArg (act ψ) (hstriv v hv); rw [hs, <- act_mul_apply, mul_inv_cancel_left] at h1
  exact h1
 obtain ⟨β, hβ5, hβ⟩ : ∃ β : ℕ, β < 5 ∧ y₀ ^ β = act s y₀ := by
  obtain ⟨ψ', hψ', hψ'v⟩ := horb (s * (q₂ : H)) (H₁.mul_mem hsH hq₂H)
  rw [act_mul_apply, <- hy₀] at hψ'v
  have hψ'W : (⟨ψ', hψ'⟩ : Ψ) ∉ W' := by
   intro hm
   obtain ⟨n, -, hn⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [how]; decide)
    ((hmemW _).mp hm)
   have hn' : w ^ n = ψ' := hn; rw [<- hn', act_pow_eq act hwv n] at hψ'v
   have hy : y₀ = v₀ ^ 2 ^ n := by
    apply (act s).injective; rw [hψ'v, map_pow, hs0]
   have hwy2 : act w y₀ = y₀ ^ 2 := by rw [hy, map_pow, hwv, <- pow_mul, <- pow_mul, mul_comm]
   exact hne23 y₀ hy₀1 (hwy2.symm.trans hwy)
  have h3 := hout ⟨ψ', hψ'⟩ hψ'W; have h3' : act w (act ψ' v₀) = (act ψ' v₀) ^ 3 := h3
  rw [<- hψ'v] at h3'; exact hE₃ _ (hinv s hsH y₀ hy₀V) h3'
 obtain ⟨u, hu⟩ : ∃ u : V, u = act (q₂ : H)⁻¹ v₀ := ⟨_, rfl⟩
 have hsu : act s u = u ^ β := by
  have h3 : act w u = u ^ 3 := by
   rw [hu]; exact hout q₂⁻¹ hq₂i
  have huV : u ∈ V₁ := by
   rw [hu]; exact hinv _ (H₁.inv_mem hq₂H) v₀ hv₀
  obtain ⟨m, -, hm⟩ := hE₃ u huV h3; rw [<- hm, map_pow, <- hβ, <- pow_mul, <- pow_mul, mul_comm]
 have hqu : act (q₂ : H) u = v₀ := by
  rw [hu, <- act_mul_apply, mul_inv_cancel, act_one_apply]
 have hqy : act (q₂ : H)⁻¹ y₀ = v₀ := by
  rw [hy₀]; exact act_inv_apply_eq rfl
 have hc0 : act (s * ((q₂ : H) * s * (q₂ : H)⁻¹)) v₀ = v₀ ^ β := by
  rw [act_mul_apply, act_mul_apply, act_mul_apply, <- hu, hsu, map_pow, hqu, map_pow, hs0]
 have hc1 : act (s * ((q₂ : H) * s * (q₂ : H)⁻¹)) y₀ = y₀ ^ β := by
  rw [act_mul_apply, act_mul_apply, act_mul_apply, hqy, hs0, <- hy₀, hβ]
 have hcH : s * ((q₂ : H) * s * (q₂ : H)⁻¹) ∈ H₁ :=
  H₁.mul_mem hsH (H₁.mul_mem (H₁.mul_mem hq₂H hsH) (H₁.inv_mem hq₂H))
 interval_cases β
 ·exfalso
  rw [pow_zero] at hβ; exact hy₀1 ((act s).injective (hβ.symm.trans (map_one _).symm))
 ·intro v hv
  have h1 := hscal s 1 (hs0.trans (pow_one v₀).symm) hβ.symm v hv; rwa [pow_one] at h1
 ·exact (hsc _ hcH (hscal _ 2 hc0 hc1)).elim
 ·exfalso
  refine hsc _ (H₁.pow_mem hcH 3) (fun v hv => ?_)
  rw [act_pow_eq act (hscal _ 3 hc0 hc1 v hv) 3]; exact pow_eq_pow_of_mod_five (h5 v) (by decide)
 ·exfalso
  refine hsc (s * w) (H₁.mul_mem hsH hwH) (hscal _ 2 ?_ ?_)
  ·rw [act_mul_apply, hwv, map_pow, hs0]
  ·rw [act_mul_apply, hwy, map_pow, <- hβ, <- pow_mul]
   exact pow_eq_pow_of_mod_five (h5 y₀) (by decide)
end M8TwoC5

-- ===== M8Two =====

section M8Two
theorem exists_fixed_mul_inverted {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
  (h5 : ∀ v : V, v ^ 5 = 1) {b : H} (hbb : b * b = 1) (v : V) :
  ∃ a c : V, act b a = a ∧ act b c = c⁻¹ ∧ v = a * c := by
 have hbbv : act b (act b v) = v := by rw [<- act_mul_apply, hbb, act_one_apply]
 refine ⟨(v * act b v) ^ 3, (v * (act b v)⁻¹) ^ 3, ?_, ?_, ?_⟩
 ·rw [map_pow, map_mul, hbbv, mul_comm]
 ·rw [map_pow, map_mul, map_inv, hbbv, <- inv_pow, mul_inv, inv_inv, mul_comm]
 ·rw [<- mul_pow, show v * act b v * (v * (act b v)⁻¹) = v ^ 2 by
   rw [mul_mul_mul_comm, mul_inv_cancel, mul_one, pow_two], <- pow_mul]
  exact ((pow_eq_pow_of_mod_five (h5 v) (show (2 * 3) % 5 = 1 % 5 by decide)).trans
   (pow_one v)).symm
theorem mem_zpowers_of_pow_orderOf_eq_one {G : Type*} [Group G] [Finite G] {r a b : G}
  (ha : a ∈ Subgroup.zpowers r) (hb : b ∈ Subgroup.zpowers r) (hab : b ^ orderOf a = 1) :
  b ∈ Subgroup.zpowers a := by
 classical
 have : Fintype (Subgroup.zpowers r) := Fintype.ofFinite _
 have ho : orderOf (⟨a, ha⟩ : Subgroup.zpowers r) = orderOf a := Subgroup.orderOf_mk a ha
 have hle := IsCyclic.card_pow_eq_one_le (α := Subgroup.zpowers r) (orderOf_pos a)
 have hsub : (Finset.range (orderOf a)).image (fun i => (⟨a, ha⟩ : Subgroup.zpowers r) ^ i) ⊆
   Finset.univ.filter (fun c : Subgroup.zpowers r => c ^ orderOf a = 1) := by
  intro c hc; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [<- pow_mul, mul_comm, pow_mul, <- ho, pow_orderOf_eq_one, one_pow]
 have hcard : ((Finset.range (orderOf a)).image
   (fun i => (⟨a, ha⟩ : Subgroup.zpowers r) ^ i)).card = orderOf a := by
  rw [Finset.card_image_of_injOn, Finset.card_range]; rw [Finset.coe_range, <- ho]
  exact pow_injOn_Iio_orderOf
 have heq := Finset.eq_of_subset_of_card_le hsub (hle.trans hcard.ge)
 have hbS : (⟨b, hb⟩ : Subgroup.zpowers r) ∈
   Finset.univ.filter (fun c : Subgroup.zpowers r => c ^ orderOf a = 1) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ((Subgroup.coe_pow _ _ _).trans hab)⟩
 rw [<- heq] at hbS; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hbS
 have h1 : a ^ i = b := (Subgroup.coe_pow _ _ _).symm.trans (congrArg Subtype.val hi)
 exact h1 ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers a) i
theorem conj_eq_or_eq_inv_of_mem_zpowers {G : Type*} [Group G] [Finite G] {g w : G}
  (how : orderOf w = 4) (hz : g * (w * w) = w * w * g)
  (h : g * w * g⁻¹ ∈ Subgroup.zpowers w) : g * w * g⁻¹ = w ∨ g * w * g⁻¹ = w⁻¹ := by
 classical
 have hw1 : w ≠ 1 := fun h0 => by
  rw [h0, orderOf_one] at how; omega
 rw [mem_zpowers_iff_mem_range_orderOf, how] at h; obtain ⟨i, hi, hgi⟩ := Finset.mem_image.mp h
 have hgi' : w ^ i = g * w * g⁻¹ := hgi; have hi4 := Finset.mem_range.mp hi; interval_cases i
 ·rw [pow_zero] at hgi'
  exact absurd (conj_eq_one_iff.mp hgi'.symm) hw1
 ·exact Or.inl (hgi'.symm.trans (pow_one w))
 ·exfalso
  have h1 : g * w = w * w * g := by rw [<- pow_two, hgi', inv_mul_cancel_right]
  rw [<- hz] at h1
  exact hw1 (mul_left_cancel (a := w) (by rw [mul_one]; exact (mul_left_cancel h1).symm))
 ·refine Or.inr (hgi'.symm.trans (eq_inv_of_mul_eq_one_left ?_))
  have h4 : w ^ 4 = 1 := how ▸ pow_orderOf_eq_one w; rw [<- pow_succ]; exact h4
theorem mem_normalizer_of_conj_mem {G : Type*} [Group G] [Finite G] {K : Subgroup G} {g : G}
  (h1 : ∀ k ∈ K, g * k * g⁻¹ ∈ K) : g ∈ Subgroup.normalizer (K : Set G) := by
 have h2 : ∀ n : ℕ, ∀ k ∈ K, g ^ n * k * (g ^ n)⁻¹ ∈ K := by
  intro n
  induction n with
  | zero => intro k hk; rwa [pow_zero, one_mul, inv_one, mul_one]
  | succ n ih =>
   intro k hk; have h3 := h1 _ (ih k hk)
   have h4 : g * (g ^ n * k * (g ^ n)⁻¹) * g⁻¹ = g ^ (n + 1) * k * (g ^ (n + 1))⁻¹ := by
    rw [pow_succ']; group
   rwa [h4] at h3
 refine (Subgroup.le_normalizer_iff.mpr (fun p hp k hk => ?_)) (Subgroup.mem_zpowers g)
 obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hp)
 exact h2 n k hk
theorem mem_normalizer_zpowers_of_conj_mem {G : Type*} [Group G] [Finite G] {g w : G}
  (h : g * w * g⁻¹ ∈ Subgroup.zpowers w) :
  g ∈ Subgroup.normalizer (Subgroup.zpowers w : Set G) :=
 mem_normalizer_of_conj_mem fun k hk => by
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk; rw [<- conj_zpow]
  exact Subgroup.zpow_mem _ h j
theorem exists_conj_le_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
  (P : Sylow p G) {S : Subgroup G} (hS : IsPGroup p S) : ∃ k : G, ∀ s ∈ S, k * s * k⁻¹ ∈ P := by
 obtain ⟨P', hP'⟩ := hS.exists_le_sylow; obtain ⟨k, hk⟩ := MulAction.exists_smul_eq G P' P
 refine ⟨k, fun s hs => ?_⟩
 have hmem : k * s * k⁻¹ ∈ ((k • P' : Sylow p G) : Set G) := by
  rw [Sylow.coe_smul]; exact ⟨s, hP' hs, rfl⟩
 rwa [hk] at hmem
theorem isPGroup_zpowers_of_pow_eq_one {G : Type*} [Group G] {g : G} {k : ℕ}
  (h : g ^ 2 ^ k = 1) : IsPGroup 2 (Subgroup.zpowers g) :=
 IsPGroup.of_card_dvd_pow (n := k) (by
  rw [Nat.card_zpowers]
  exact orderOf_dvd_of_pow_eq_one h)
theorem central_of_act_eq_inv {P W : Type*} [Group P] [CommGroup W] (act : P →* MulAut W)
  (hfaith : ∀ g : P, (∀ v : W, act g v = v) -> g = 1) {z : P}
  (hzv : ∀ v : W, act z v = v⁻¹) : (∀ g : P, g * z = z * g) ∧ z * z = 1 := by
 have hext : ∀ {p q : P}, (∀ v : W, act p v = act q v) -> p = q := fun {p q} hpq =>
  inv_mul_eq_one.mp (hfaith _ (fun v => by
   rw [act_mul_apply, <- hpq v]
   exact act_inv_apply_eq rfl))
 exact ⟨fun g => hext (fun v => by rw [act_mul_apply, act_mul_apply, hzv, hzv, map_inv]),
  hext (fun v => by rw [act_mul_apply, hzv, hzv, inv_inv, act_one_apply])⟩
theorem eq_one_of_act_eq_of_mem_zpowers {P W : Type*} [Group P] [Finite P] [CommGroup W]
  (act : P →* MulAut W) (h5 : ∀ v : W, v ^ 5 = 1) (hP : IsPGroup 2 P) {c₀ z c : P}
  (hz : z ∈ Subgroup.zpowers c₀) (hzz : z * z = 1) (hzv : ∀ v : W, act z v = v⁻¹)
  (hc : c ∈ Subgroup.zpowers c₀) (hc1 : c ≠ 1) {v : W} (hv : act c v = v) : v = 1 := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf.mp hP) c
 obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by
  rcases j with _ | j
  ·rw [pow_zero] at hj
   exact absurd (orderOf_eq_one_iff.mp hj) hc1
  ·rfl⟩
 have hzc : z ^ orderOf c = 1 := by rw [hj, pow_succ', pow_mul, pow_two, hzz, one_pow]
 have hmem := mem_zpowers_of_pow_orderOf_eq_one hc hz hzc
 obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hmem)
 have h1 : act z v = v := by
  rw [<- hn]; exact ((Subgroup.comap act (MulAction.stabilizer (MulAut _) v))).pow_mem hv n
 rw [hzv] at h1; exact eq_one_of_inv_eq_self_of_pow_five (h5 v) h1
theorem card_eq_eight_of_index_two_cyclic {P W : Type*} [Group P] [Finite P] [CommGroup W]
  [Finite W] [Nontrivial W] (act : P →* MulAut W) (h5 : ∀ v : W, v ^ 5 = 1) (hP : IsPGroup 2 P)
  (hfaith : ∀ g : P, (∀ v : W, act g v = v) -> g = 1)
  (hdbl : ∀ v : W, ∃ g : P, act g v = v ^ 2) {c₀ w₀ : P}
  (hidx : (Subgroup.zpowers c₀).index = 2) (hw₀ : w₀ ∈ Subgroup.zpowers c₀)
  (hzv : ∀ v : W, act (w₀ * w₀) v = v⁻¹)
  (hinv : ∀ s : P, s ∉ Subgroup.zpowers c₀ -> s * w₀ * s⁻¹ = w₀⁻¹) :
  Nat.card P = 8 ∧ Nat.card W = 25 ∧ ∀ (g : P) (v : W), v ≠ 1 -> act g v = v -> g = 1 := by
 classical
 have : Fintype P := Fintype.ofFinite P; have : Fintype W := Fintype.ofFinite W
 have : Fact (Nat.Prime 5) := ⟨by decide⟩
 obtain ⟨hzc, hzz⟩ := central_of_act_eq_inv act hfaith hzv
 have hneinv : ∀ v : W, v ≠ 1 -> v⁻¹ ≠ v := fun v hv h =>
  hv (eq_one_of_inv_eq_self_of_pow_five (h5 v) h)
 obtain ⟨v₀, hv₀⟩ := exists_ne (1 : W)
 have hz1 : w₀ * w₀ ≠ 1 := fun h => hneinv v₀ hv₀ (by rw [<- hzv v₀, h, act_one_apply])
 have how : orderOf w₀ = 4 := orderOf_eq_prime_pow (p := 2) (n := 1)
  (by rw [pow_one, pow_two]; exact hz1) (by
   change w₀ ^ (2 * 2) = 1
   rw [pow_mul, pow_two w₀, pow_two, hzz])
 have hzC : w₀ * w₀ ∈ Subgroup.zpowers c₀ := Subgroup.mul_mem _ hw₀ hw₀
 have hfreeC : ∀ c ∈ Subgroup.zpowers c₀, c ≠ 1 -> ∀ v : W, act c v = v -> v = 1 :=
  fun c hc hc1 v hv => eq_one_of_act_eq_of_mem_zpowers act h5 hP hzC hzz hzv hc hc1 hv
 have hI2 : ∀ {s s' : P}, s ∉ Subgroup.zpowers c₀ -> s' ∉ Subgroup.zpowers c₀ →
   s * s' ∈ Subgroup.zpowers c₀ := fun hs hs' =>
  (Subgroup.mul_mem_iff_of_index_two hidx).mpr ⟨fun h => absurd h hs, fun h => absurd h hs'⟩
 obtain ⟨g₀, hg₀⟩ : ∃ g₀ : P, g₀ ∉ Subgroup.zpowers c₀ := by
  by_contra hall
  push Not at hall
  rw [(Subgroup.eq_top_iff' _).mpr hall, Subgroup.index_top] at hidx; omega
 have hcomm : ∀ c ∈ Subgroup.zpowers c₀, c * w₀ = w₀ * c := by
  intro c hc; obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw₀; exact ((Commute.refl c₀).zpow_zpow i j).eq
 have hT : ∀ (s : P) (v : W), v ≠ 1 -> act s v = v ^ 2 -> s * s = w₀ * w₀ := by
  intro s v hv hs
  have hs2 : act (s * s) v = v⁻¹ := by
   rw [<- pow_two]; exact act_sq_eq_inv_of_act_eq_sq (h5 v) hs
  have hssC : s * s ∈ Subgroup.zpowers c₀ := by
   by_cases h : s ∈ Subgroup.zpowers c₀
   ·exact Subgroup.mul_mem _ h h
   ·exact hI2 h h
  have h1 : w₀ * w₀ * (s * s) = 1 := by
   by_contra hne
   exact hv (hfreeC _ (Subgroup.mul_mem _ hzC hssC) hne v
    (by rw [act_mul_apply, hs2, hzv, inv_inv]))
  calc s * s = w₀ * w₀ * (w₀ * w₀) * (s * s) := by rw [hzz, one_mul]
   _ = w₀ * w₀ := by rw [mul_assoc, h1, mul_one]
 have hconj : ∀ s : P, s * s = w₀ * w₀ -> ∃ g : P, g * s * g⁻¹ = s⁻¹ := by
  intro s hs; by_cases hsC : s ∈ Subgroup.zpowers c₀
  ·have hs4 : s ^ orderOf w₀ = 1 := by
    rw [how, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two s, hs, pow_two, hzz]
   obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp
    (mem_zpowers_of_pow_orderOf_eq_one hw₀ hsC hs4)
   exact ⟨g₀, by rw [<- conj_zpow, hinv g₀ hg₀, inv_zpow]⟩
  ·refine ⟨w₀, ?_⟩
   have hsinv : s⁻¹ = w₀ * w₀ * s := by
    apply inv_eq_of_mul_eq_one_right; rw [<- mul_assoc, hzc s, mul_assoc, hs, hzz]
   have h2 : s * w₀⁻¹ = w₀ * s := by
    calc s * w₀⁻¹ = (s * w₀ * s⁻¹)⁻¹ * s := by group
     _ = w₀ * s := by rw [hinv s hsC, inv_inv]
   rw [hsinv, mul_assoc, h2, <- mul_assoc]
 obtain ⟨F, hFmem⟩ : ∃ F : P -> Finset W, ∀ s v, v ∈ F s ↔ act s v = v ^ 2 :=
  ⟨fun s => Finset.univ.filter (fun v => act s v = v ^ 2), fun s v => by
   simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
 obtain ⟨T, hTmem⟩ : ∃ T : Finset P, ∀ s, s ∈ T ↔ s * s = w₀ * w₀ :=
  ⟨Finset.univ.filter (fun s => s * s = w₀ * w₀), fun s => by
   simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
 obtain ⟨A, hAmem, hAcard⟩ : ∃ A : Finset P, (∀ g, g ∈ A ↔ g ∈ Subgroup.zpowers c₀) ∧
   Nat.card (Subgroup.zpowers c₀) = A.card :=
  ⟨Finset.univ.filter (fun g => g ∈ Subgroup.zpowers c₀), fun g => by
   simp only [Finset.mem_filter, Finset.mem_univ, true_and], by
   rw [Nat.card_eq_fintype_card, Fintype.card_subtype]⟩
 have h1F : ∀ s : P, (1 : W) ∈ F s := fun s => (hFmem s 1).mpr (by rw [map_one, one_pow])
 have hFsq : ∀ s : P, s * s = w₀ * w₀ -> (F s).card * (F s).card ≤ Fintype.card W := by
  intro s hs; obtain ⟨g, hg⟩ := hconj s hs
  have h1 : (F s).card ≤ (Finset.univ.filter (fun v : W => act s v = v ^ 3)).card := by
   refine Finset.card_le_card_of_injOn (fun v => act g v) (fun v hv => ?_)
    (fun a _ b _ h => MulEquiv.injective _ h)
   have h2 : act s⁻¹ (act g v) = (act g v) ^ 2 := by
    rw [<- hg, act_conj_apply, (hFmem s v).mp hv, map_pow]
   have h3 := act_inv_eq_cube_of_act_eq_sq (h5 _) h2; rw [inv_inv] at h3
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
  have h2 : (F s).card * (Finset.univ.filter (fun v : W => act s v = v ^ 3)).card ≤
    Fintype.card W := by
   rw [<- Finset.card_product]
   refine (Finset.card_le_card_of_injOn (fun p : W × W => p.1 * p.2)
    (fun _ _ => Finset.mem_univ _) ?_).trans_eq Finset.card_univ
   rintro ⟨a, c⟩ hac ⟨a', c'⟩ hac' heq; have heq' : a * c = a' * c' := heq
   obtain ⟨ha, hc⟩ := Finset.mem_product.mp hac; obtain ⟨ha', hc'⟩ := Finset.mem_product.mp hac'
   have ha2 : act s a = a ^ 2 := (hFmem s a).mp ha
   have hc3 : act s c = c ^ 3 := (Finset.mem_filter.mp hc).2
   have ha2' : act s a' = a' ^ 2 := (hFmem s a').mp ha'
   have hc3' : act s c' = c' ^ 3 := (Finset.mem_filter.mp hc').2
   have e1 : a ^ 2 * c ^ 3 = a' ^ 2 * c' ^ 3 := by
    have h3 := congrArg (act s) heq'; rwa [map_mul, map_mul, ha2, hc3, ha2', hc3'] at h3
   have e2 : a ^ 2 * c ^ 2 = a' ^ 2 * c' ^ 2 := by rw [<- mul_pow, <- mul_pow, heq']
   have ec : c = c' := by
    apply mul_left_cancel (a := a ^ 2 * c ^ 2)
    calc a ^ 2 * c ^ 2 * c = a ^ 2 * c ^ 3 := by rw [mul_assoc, <- pow_succ]
     _ = a' ^ 2 * c' ^ 3 := e1
     _ = a' ^ 2 * c' ^ 2 * c' := by rw [mul_assoc, <- pow_succ]
     _ = a ^ 2 * c ^ 2 * c' := by rw [e2]
   have ea : a = a' := by
    rw [ec] at heq'; exact mul_right_cancel heq'
   rw [ea, ec]
  exact (Nat.mul_le_mul_left _ h1).trans h2
 obtain ⟨u, hu1, hu⟩ : ∃ u : W, u ≠ 1 ∧ act w₀ u = u ^ 2 := by
  obtain ⟨ha, hc, hac⟩ := two_three_components h5 (act w₀) (v := v₀)
   (by rw [<- act_mul_apply]; exact hzv v₀)
  by_cases ha1 : v₀ ^ 3 * (act w₀ v₀) ^ 4 = 1
  ·have hc1 : act w₀ v₀ * v₀ ^ 3 ≠ 1 := fun h0 => hv₀ (by rw [hac, ha1, h0, one_mul])
   have h1 : act w₀⁻¹ (act g₀ (act w₀ v₀ * v₀ ^ 3)) = (act g₀ (act w₀ v₀ * v₀ ^ 3)) ^ 3 := by
    rw [<- hinv g₀ hg₀, act_conj_apply, hc, map_pow]
   have h2 := act_inv_apply_eq h1; rw [inv_inv, map_pow] at h2
   refine ⟨act g₀ (act w₀ v₀ * v₀ ^ 3),
    fun h0 => hc1 ((map_eq_one_iff (act g₀) (MulEquiv.injective _)).mp h0), ?_⟩
   calc act w₀ (act g₀ (act w₀ v₀ * v₀ ^ 3))
     = (act w₀ (act g₀ (act w₀ v₀ * v₀ ^ 3))) ^ 6 := (pow_six_eq_self (h5 _)).symm
    _ = ((act w₀ (act g₀ (act w₀ v₀ * v₀ ^ 3))) ^ 3) ^ 2 := by rw [<- pow_mul]
    _ = (act g₀ (act w₀ v₀ * v₀ ^ 3)) ^ 2 := by rw [h2]
  ·exact ⟨_, ha1, ha⟩
 have hPcard : Fintype.card P = 2 * A.card := by
  have h1 := (Subgroup.zpowers c₀).card_mul_index
  rw [hidx, hAcard, Nat.card_eq_fintype_card] at h1; omega
 have hAc : Aᶜ.card = A.card := by
  rw [Finset.card_compl, hPcard]; omega
 have hCe : A.card + 1 ≤ (F w₀).card := by
  have h1 : A.card ≤ ((F w₀).erase 1).card := by
   refine Finset.card_le_card_of_injOn (fun c => act c u) (fun c hc => ?_) ?_
   ·have hcC : c ∈ Subgroup.zpowers c₀ := (hAmem c).mp hc
    refine Finset.mem_erase.mpr ⟨fun h0 => hu1 ((map_eq_one_iff (act c)
     (MulEquiv.injective _)).mp h0), (hFmem _ _).mpr ?_⟩
    rw [<- act_mul_apply, <- hcomm c hcC, act_mul_apply, hu, map_pow]
   ·intro c hc c' hc' h
    have h' : act c u = act c' u := h; by_contra hne
    have h2 : act (c⁻¹ * c') u = u := by
     rw [act_mul_apply, <- h']; exact act_inv_apply_eq rfl
    exact hu1 (hfreeC _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ ((hAmem c).mp hc))
     ((hAmem c').mp hc')) (fun h0 => hne (inv_mul_eq_one.mp h0)) u h2)
  rw [Finset.card_erase_of_mem (h1F w₀)] at h1
  have hpos : 0 < (F w₀).card := Finset.card_pos.mpr ⟨1, h1F w₀⟩; omega
 have hw4 : w₀ ^ 4 = 1 := how ▸ pow_orderOf_eq_one w₀
 have hTsub : T ⊆ {w₀, w₀⁻¹} ∪ Aᶜ := by
  intro s hs; have hss : s * s = w₀ * w₀ := (hTmem s).mp hs
  by_cases hsC : s ∈ Subgroup.zpowers c₀
  ·refine Finset.mem_union_left _ ?_
   have hs4 : s ^ orderOf w₀ = 1 := by
    rw [how, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two s, hss, pow_two, hzz]
   have hmem := mem_zpowers_of_pow_orderOf_eq_one hw₀ hsC hs4
   rw [mem_zpowers_iff_mem_range_orderOf, how] at hmem
   obtain ⟨i, hi, hsi⟩ := Finset.mem_image.mp hmem; have hsi' : w₀ ^ i = s := hsi
   have hi4 := Finset.mem_range.mp hi; interval_cases i
   ·rw [pow_zero] at hsi'
    rw [<- hsi', one_mul] at hss; exact absurd hss.symm hz1
   ·rw [pow_one] at hsi'
    rw [<- hsi']; exact Finset.mem_insert_self _ _
   ·rw [pow_two] at hsi'
    rw [<- hsi', hzz] at hss; exact absurd hss.symm hz1
   ·exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hsi'.symm.trans
     (eq_inv_of_mul_eq_one_left (by rw [<- pow_succ]; exact hw4))))
  ·exact Finset.mem_union_right _ (Finset.mem_compl.mpr (fun h => hsC ((hAmem s).mp h)))
 have hABcard : (({w₀, w₀⁻¹} : Finset P) ∪ Aᶜ).card ≤ 2 + A.card :=
  (Finset.card_union_le _ _).trans (by
   rw [hAc]
   exact Nat.add_le_add_right Finset.card_le_two _)
 have hTle : T.card ≤ 2 + A.card := (Finset.card_le_card hTsub).trans hABcard
 have hFM : ∀ s : P, s * s = w₀ * w₀ -> (F s).card ≤ Nat.sqrt (Fintype.card W) := fun s hs =>
  Nat.le_sqrt.mpr (hFsq s hs)
 have hcover : Fintype.card W - 1 ≤ T.card * (Nat.sqrt (Fintype.card W) - 1) := by
  have h1 : (Finset.univ.erase (1 : W)) ⊆ T.biUnion (fun s => (F s).erase 1) := by
   intro v hv; have hv1 : v ≠ 1 := (Finset.mem_erase.mp hv).1; obtain ⟨s, hs⟩ := hdbl v
   exact Finset.mem_biUnion.mpr ⟨s, (hTmem s).mpr (hT s v hv1 hs),
    Finset.mem_erase.mpr ⟨hv1, (hFmem s v).mpr hs⟩⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h2
  refine h2.trans (Finset.card_biUnion_le_card_mul _ _ _ (fun s hs => ?_))
  rw [Finset.card_erase_of_mem (h1F s)]; exact Nat.sub_le_sub_right (hFM s ((hTmem s).mp hs)) 1
 have hMM := Nat.sqrt_le (Fintype.card W)
 have heM : (F w₀).card ≤ Nat.sqrt (Fintype.card W) := hFM w₀ rfl
 have hApos : 0 < A.card := Finset.card_pos.mpr ⟨1, (hAmem 1).mpr (Subgroup.one_mem _)⟩
 obtain ⟨M', hM'⟩ : ∃ M', Nat.sqrt (Fintype.card W) = M' + 1 :=
  ⟨Nat.sqrt (Fintype.card W) - 1, by omega⟩
 rw [hM'] at hMM hcover heM; rw [Nat.add_sub_cancel] at hcover
 have hexp : (M' + 1) * (M' + 1) = (M' + 2) * M' + 1 := by ring
 have hQpos : 0 < Fintype.card W := Fintype.card_pos
 have h4 : M' + 2 ≤ T.card :=
  Nat.le_of_mul_le_mul_right (show (M' + 2) * M' ≤ T.card * M' by omega) (by omega)
 have hTeq : T.card = 2 + A.card := by omega
 have hAM : A.card = M' := by omega
 have hQ : Fintype.card W = (M' + 1) * (M' + 1) := by
  have h5' : T.card * M' = (M' + 2) * M' := by rw [hTeq, hAM, add_comm]
  omega
 obtain ⟨n, hn⟩ := (show IsPGroup 5 W from fun v => ⟨1, by rw [pow_one]; exact h5 v⟩).exists_card_eq
 rw [Nat.card_eq_fintype_card, hQ] at hn
 obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp (show M' + 1 ∣ 5 ^ n from ⟨M' + 1, hn.symm⟩)
 obtain ⟨j, hj⟩ := (hP.to_subgroup (Subgroup.zpowers c₀)).exists_card_eq; rw [hAcard, hAM] at hj
 have hk1 : k = 1 := by
  by_contra hne; rcases Nat.lt_or_ge k 2 with hlt | hge
  ·have hk0 : k = 0 := by omega
   rw [hk0, pow_zero] at hk; omega
  ·exact five_pow_sub_one_ne_two_pow (j := j) hge (by rw [<- hk, <- hj, Nat.add_sub_cancel])
 rw [hk1, pow_one] at hk; have hM4 : M' = 4 := by omega
 refine ⟨by rw [Nat.card_eq_fintype_card, hPcard]; omega,
  by rw [Nat.card_eq_fintype_card, hQ, hM4], fun g v hv hgv => ?_⟩
 by_cases hgC : g ∈ Subgroup.zpowers c₀
 ·by_contra hne
  exact hv (hfreeC g hgC hne v hgv)
 ·exfalso
  have hTeq' : T = {w₀, w₀⁻¹} ∪ Aᶜ :=
   Finset.eq_of_subset_of_card_le hTsub (by rw [hTeq]; exact hABcard)
  have hgT : g ∈ T := by
   rw [hTeq']
   exact Finset.mem_union_right _ (Finset.mem_compl.mpr (fun h => hgC ((hAmem g).mp h)))
  have h1 : act (g * g) v = v := by rw [act_mul_apply, hgv, hgv]
  rw [(hTmem g).mp hgT, hzv] at h1; exact hneinv v hv h1
theorem exists_cyclic_index_two_of_cyclic_centralizer {P : Type*} [Group P] [Finite P]
  (hP : IsPGroup 2 P) {w r : P} (how : orderOf w = 4) (hzc : ∀ g : P, g * (w * w) = w * w * g)
  (hcyc : ∀ g : P, g * w = w * g -> g ∈ Subgroup.zpowers r) :
  ∃ c₀ w₀ : P, w₀ ∈ Subgroup.zpowers c₀ ∧ w₀ * w₀ = w * w ∧ ((∀ g : P, g ∈ Subgroup.zpowers c₀) ∨
   ((Subgroup.zpowers c₀).index = 2 ∧ ∀ s : P, s ∉ Subgroup.zpowers c₀ -> s * w₀ * s⁻¹ = w₀⁻¹)) := by
 classical
 have : Fintype P := Fintype.ofFinite P; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hw4 : w ^ 4 = 1 := how ▸ pow_orderOf_eq_one w
 have hzz : w * w * (w * w) = 1 := by
  rw [<- pow_two, <- pow_two, <- pow_mul]; exact hw4
 have hz1 : w * w ≠ 1 := fun h => by
  have hd := orderOf_dvd_of_pow_eq_one ((pow_two w).trans h); rw [how] at hd; omega
 have hwr : w ∈ Subgroup.zpowers r := hcyc w rfl
 have hzr : w * w ∈ Subgroup.zpowers r := Subgroup.mul_mem _ hwr hwr
 have hCw : ∀ g ∈ Subgroup.zpowers r, g * w = w * g := by
  intro g hg; obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hwr; rw [<- hj]
  exact ((Commute.refl r).zpow_zpow i j).eq
 by_cases hcen : ∀ g : P, g * w = w * g
 ·exact ⟨r, w, hwr, rfl, Or.inl fun g => hcyc g (hcen g)⟩
 ·
  push Not at hcen
  obtain ⟨g₁, hg₁⟩ := hcen; have hg₁r : g₁ ∉ Subgroup.zpowers r := fun h => hg₁ (hCw g₁ h)
  by_cases hr4 : r ^ 4 = 1
  ·
   have hcent : Nat.card (Subgroup.centralizer ({w} : Set P)) ≤ 4 := by
    have hle : Subgroup.centralizer ({w} : Set P) ≤ Subgroup.zpowers r := fun g hg =>
     hcyc g (Subgroup.mem_centralizer_singleton_iff.mp hg)
    refine (Subgroup.card_le_of_le hle).trans ?_; rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hr4)
   obtain ⟨k, hk⟩ := hP.exists_card_eq
   have hk3 : 3 ≤ k := by
    by_contra hlt; have hk2 : k ≤ 2 := by omega
    have h2k : 2 ^ k ≤ 4 := (Nat.pow_le_pow_right (by norm_num) hk2).trans (by norm_num)
    have hdvd := orderOf_dvd_natCard w; rw [how] at hdvd
    have hpos : 0 < Nat.card P := Nat.card_pos
    have hP4 : Nat.card P = 4 := by
     obtain ⟨d, hd⟩ := hdvd; omega
    have htop : Subgroup.zpowers w = ⊤ :=
     Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, how, hP4])
    exact hg₁r (Subgroup.zpowers_le.mpr hwr (htop ▸ Subgroup.mem_top g₁))
   obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
   obtain ⟨c₀, hc₀⟩ := exists_half_order_of_small_centralizer_aux n hP hk w hcent
   have hidx : (Subgroup.zpowers c₀).index = 2 := by
    have h1 := (Subgroup.zpowers c₀).card_mul_index
    rw [Nat.card_zpowers, hc₀, hk,
     show (2 : ℕ) ^ (n + 3) = 2 ^ (n + 2) * 2 from pow_succ 2 (n + 2)] at h1
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
   have hnorm : (Subgroup.zpowers c₀).Normal := Subgroup.normal_of_index_eq_two hidx
   have hc₀1 : Subgroup.zpowers c₀ ≠ ⊥ := by
    intro h0
    have h1 : Nat.card (Subgroup.zpowers c₀) = 1 := by
     rw [h0]; exact Subgroup.card_bot
    rw [Nat.card_zpowers, hc₀] at h1; have h2 := Nat.one_lt_two_pow (show n + 2 ≠ 0 by omega)
    omega
   obtain ⟨c, hcC, hccen, hco⟩ := exists_mem_center_orderOf_eq_of_normal hP hc₀1
   have hcr : c ∈ Subgroup.zpowers r := hcyc c ((Subgroup.mem_center_iff.mp hccen) w).symm
   have hzC : w * w ∈ Subgroup.zpowers c₀ := Subgroup.zpowers_le.mpr hcC
    (mem_zpowers_of_pow_orderOf_eq_one hcr hzr (by rw [hco, pow_two, hzz]))
   obtain ⟨w₀, hw₀C, hw₀z⟩ : ∃ w₀ ∈ Subgroup.zpowers c₀, w₀ * w₀ = w * w := by
    refine ⟨c₀ ^ 2 ^ n, Subgroup.pow_mem _ (Subgroup.mem_zpowers c₀) _, ?_⟩
    have hpow : c₀ ^ 2 ^ n * c₀ ^ 2 ^ n = c₀ ^ 2 ^ (n + 1) := by
     rw [<- pow_add, <- two_mul, <- pow_succ']
    have hne : c₀ ^ 2 ^ (n + 1) ≠ 1 := fun h0 => by
     have hd := orderOf_dvd_of_pow_eq_one h0; rw [hc₀] at hd
     have h1 := Nat.le_of_dvd (by positivity) hd
     have h2 : 2 ^ (n + 1) < 2 ^ (n + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
     omega
    have hc₀pow : c₀ ^ 2 ^ (n + 2) = 1 := hc₀ ▸ pow_orderOf_eq_one c₀
    have hsq : (c₀ ^ 2 ^ (n + 1)) ^ 2 = 1 := by
     rw [<- pow_mul, <- pow_succ]; exact hc₀pow
    have ho : orderOf (c₀ ^ 2 ^ (n + 1)) = 2 := orderOf_eq_prime hsq hne
    have hmem := mem_zpowers_of_pow_orderOf_eq_one
     (Subgroup.pow_mem _ (Subgroup.mem_zpowers c₀) (2 ^ (n + 1))) hzC
     (by rw [ho, pow_two, hzz])
    rw [mem_zpowers_iff_mem_range_orderOf, ho] at hmem
    obtain ⟨i, hi, hzi⟩ := Finset.mem_image.mp hmem
    have hzi' : (c₀ ^ 2 ^ (n + 1)) ^ i = w * w := hzi; have hi2 := Finset.mem_range.mp hi
    interval_cases i
    ·rw [pow_zero] at hzi'
     exact absurd hzi'.symm hz1
    ·rw [hpow, <- hzi', pow_one]
   have how₀ : orderOf w₀ = 4 := orderOf_eq_prime_pow (p := 2) (n := 1)
    (by rw [pow_one, pow_two, hw₀z]; exact hz1) (by
     change w₀ ^ (2 * 2) = 1
     rw [pow_mul, pow_two w₀, hw₀z, pow_two, hzz])
   have hcommC : ∀ c ∈ Subgroup.zpowers c₀, c * w₀ = w₀ * c := by
    intro c hc; obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw₀C
    exact ((Commute.refl c₀).zpow_zpow i j).eq
   have hinv : ∀ s : P, s ∉ Subgroup.zpowers c₀ -> s * w₀ * s⁻¹ = w₀⁻¹ := by
    intro s hs; have hconjC : s * w₀ * s⁻¹ ∈ Subgroup.zpowers c₀ := hnorm.conj_mem w₀ hw₀C s
    have hpow : (s * w₀ * s⁻¹) ^ orderOf w₀ = 1 := by
     rw [conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
    rcases conj_eq_or_eq_inv_of_mem_zpowers how₀ (by rw [hw₀z]; exact hzc s)
     (mem_zpowers_of_pow_orderOf_eq_one hw₀C hconjC hpow) with h | h
    ·exfalso
     have hsw : s * w₀ = w₀ * s := mul_inv_eq_iff_eq_mul.mp h
     have hcen₀ : ∀ g : P, g * w₀ = w₀ * g := by
      intro g; by_cases hg : g ∈ Subgroup.zpowers c₀
      ·exact hcommC g hg
      ·have h1 := hcommC _ ((Subgroup.mul_mem_iff_of_index_two hidx).mpr
        ⟨fun h => absurd h hg, fun h => absurd h hs⟩)
       apply mul_right_cancel (b := s); rw [mul_assoc, <- hsw, <- mul_assoc, h1, mul_assoc]
     have hw₀r : w₀ ∈ Subgroup.zpowers r := hcyc w₀ (hcen₀ w).symm
     obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp
      (mem_zpowers_of_pow_orderOf_eq_one hw₀r hwr (by rw [how₀]; exact hw4))
     apply hg₁; rw [<- hi]; exact ((show Commute g₁ w₀ from hcen₀ g₁).zpow_right i).eq
    ·exact h
   exact ⟨c₀, w₀, hw₀C, hw₀z, Or.inr ⟨hidx, hinv⟩⟩
  ·
   have hcondP : NormalizerCondition P := by
    have := hP.isNilpotent; exact Group.normalizerCondition_of_isNilpotent
   have hNtop : Subgroup.normalizer (Subgroup.zpowers w : Set P) = ⊤ := by
    refine (normalizerCondition_iff_only_full_group_self_normalizing.mp hcondP) _
     (le_antisymm ?_ Subgroup.le_normalizer)
    intro n hn
    have hrN : r ∈ Subgroup.normalizer (Subgroup.zpowers w : Set P) :=
     mem_normalizer_zpowers_of_conj_mem (by
      rw [hCw r (Subgroup.mem_zpowers r), mul_inv_cancel_right]
      exact Subgroup.mem_zpowers w)
    have hgN := (Subgroup.mem_normalizer_iff.mp hn r).mp hrN
    have hgw := (Subgroup.mem_normalizer_iff.mp hgN w).mp (Subgroup.mem_zpowers w)
    rcases conj_eq_or_eq_inv_of_mem_zpowers how (hzc _) hgw with h | h
    ·obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.mp (hcyc _ (mul_inv_eq_iff_eq_mul.mp h))
     obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hwr
     apply mem_normalizer_zpowers_of_conj_mem
     have h1 : n * w * n⁻¹ = w ^ c := by
      calc n * w * n⁻¹ = n * r ^ a * n⁻¹ := by rw [ha]
       _ = (n * r * n⁻¹) ^ a := conj_zpow.symm
       _ = (r ^ c) ^ a := by rw [hc]
       _ = (r ^ a) ^ c := by rw [<- zpow_mul, <- zpow_mul, mul_comm]
       _ = w ^ c := by rw [ha]
     rw [h1]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers w) c
    ·exfalso
     obtain ⟨g, hgdef⟩ : ∃ g : P, g = n * r * n⁻¹ := ⟨_, rfl⟩; rw [<- hgdef] at h
     have hggw : g * g * w = w * (g * g) := by
      calc g * g * w = g * (g * w * g⁻¹) * g := by group
       _ = g * w⁻¹ * g := by rw [h]
       _ = (g * w * g⁻¹)⁻¹ * g * g := by group
       _ = w * g * g := by rw [h, inv_inv]
       _ = w * (g * g) := mul_assoc _ _ _
     have hggr : g * g ∈ Subgroup.zpowers r := hcyc _ hggw
     have hgg2 : (g * g) ^ 2 ≠ 1 := by
      intro h0; rw [hgdef, <- pow_two, <- pow_mul, conj_pow] at h0
      exact hr4 (conj_eq_one_iff.mp h0)
     obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf.mp hP) (g * g)
     have hj2 : 2 ≤ j := by
      by_contra hlt
      have hd : orderOf (g * g) ∣ 2 := by
       rw [hj]; exact (pow_dvd_pow 2 (show j ≤ 1 by omega)).trans (by norm_num)
      exact hgg2 (orderOf_dvd_iff_pow_eq_one.mp hd)
     obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
     have hwj : w ^ orderOf (g * g) = 1 := by
      rw [hj, pow_add, mul_comm, pow_mul]; change (w ^ 4) ^ 2 ^ j' = 1; rw [hw4, one_pow]
     obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp
      (mem_zpowers_of_pow_orderOf_eq_one hggr hwr hwj)
     have hgw' : g * w = w * g := by
      rw [<- hi]; exact (((Commute.refl g).mul_right (Commute.refl g)).zpow_right i).eq
     rw [hgw', mul_inv_cancel_right] at h; exact hz1 (mul_eq_one_iff_eq_inv.mpr h)
   have hinv : ∀ s : P, s ∉ Subgroup.zpowers r -> s * w * s⁻¹ = w⁻¹ := by
    intro s hs
    have hsN : s ∈ Subgroup.normalizer (Subgroup.zpowers w : Set P) := by
     rw [hNtop]; exact Subgroup.mem_top s
    rcases conj_eq_or_eq_inv_of_mem_zpowers how (hzc s)
     ((Subgroup.mem_normalizer_iff.mp hsN w).mp (Subgroup.mem_zpowers w)) with h | h
    ·exact absurd (hcyc s (mul_inv_eq_iff_eq_mul.mp h)) hs
    ·exact h
   have hidx : (Subgroup.zpowers r).index = 2 := Subgroup.index_eq_two_iff.mpr ⟨g₁, fun b => by
    by_cases hb : b ∈ Subgroup.zpowers r
    ·exact Or.inr ⟨hb, fun h => hg₁r ((Subgroup.mul_mem_cancel_left _ hb).mp h)⟩
    ·refine Or.inl ⟨hcyc _ ?_, hb⟩
     calc b * g₁ * w = b * (g₁ * w * g₁⁻¹) * g₁ := by group
      _ = b * w⁻¹ * g₁ := by rw [hinv g₁ hg₁r]
      _ = (b * w * b⁻¹)⁻¹ * b * g₁ := by group
      _ = w * b * g₁ := by rw [hinv b hb, inv_inv]
      _ = w * (b * g₁) := mul_assoc _ _ _⟩
   exact ⟨r, w, hwr, rfl, Or.inr ⟨hidx, hinv⟩⟩
theorem scalar_or_card_eq_eight_of_cyclic_centralizer_aux {P W : Type*} [Group P] [Finite P]
  [CommGroup W] [Finite W] (act : P →* MulAut W) (h5 : ∀ v : W, v ^ 5 = 1) (hP : IsPGroup 2 P)
  (hfaith : ∀ g : P, (∀ v : W, act g v = v) -> g = 1)
  (hdbl : ∀ v : W, ∃ g : P, act g v = v ^ 2) {w r : P}
  (hw2 : ∀ v : W, act (w * w) v = v⁻¹)
  (hcyc : ∀ g : P, g * w = w * g -> g ∈ Subgroup.zpowers r) :
  (∀ v : W, act w v = v ^ 2) ∨ (∀ v : W, act w v = v ^ 3) ∨
   (Nat.card P = 8 ∧ Nat.card W = 25 ∧ ∀ (g : P) (v : W), v ≠ 1 -> act g v = v -> g = 1) := by
 classical
 have : Fintype P := Fintype.ofFinite P; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 rcases subsingleton_or_nontrivial W with hsub | hnt
 ·exact Or.inl (fun v => Subsingleton.elim _ _)
 obtain ⟨hzc, hzz⟩ := central_of_act_eq_inv act hfaith hw2; obtain ⟨v₀, hv₀⟩ := exists_ne (1 : W)
 have hz1 : w * w ≠ 1 := fun h =>
  hv₀ (eq_one_of_inv_eq_self_of_pow_five (h5 v₀) (by rw [<- hw2 v₀, h, act_one_apply]))
 have how : orderOf w = 4 := orderOf_eq_prime_pow (p := 2) (n := 1)
  (by rw [pow_one, pow_two]; exact hz1) (by
   change w ^ (2 * 2) = 1
   rw [pow_mul, pow_two w, pow_two, hzz])
 have hw4 : w ^ 4 = 1 := how ▸ pow_orderOf_eq_one w
 obtain ⟨c₀, w₀, hw₀C, hw₀z, hall | ⟨hidx, hinv⟩⟩ :=
  exists_cyclic_index_two_of_cyclic_centralizer hP how hzc hcyc
 ·have hwr : w ∈ Subgroup.zpowers c₀ := hall w
  have hzr : w * w ∈ Subgroup.zpowers c₀ := Subgroup.mul_mem _ hwr hwr
  have hv23 : ∀ v : W, act w v = v ^ 2 ∨ act w v = v ^ 3 := by
   intro v; by_cases hv : v = 1
   ·exact Or.inl (by rw [hv, map_one, one_pow])
   obtain ⟨s, hs⟩ := hdbl v
   have hs2 : act (s * s) v = v⁻¹ := by
    rw [<- pow_two]; exact act_sq_eq_inv_of_act_eq_sq (h5 v) hs
   have h1 : w * w * (s * s) = 1 := by
    by_contra hne
    exact hv (eq_one_of_act_eq_of_mem_zpowers act h5 hP hzr hzz hw2 (hall _) hne
     (by rw [act_mul_apply, hs2, hw2, inv_inv]))
   have hss : s * s = w * w := by
    calc s * s = w * w * (w * w) * (s * s) := by rw [hzz, one_mul]
     _ = w * w := by rw [mul_assoc, h1, mul_one]
   have hs4 : s ^ orderOf w = 1 := by
    rw [how, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two s, hss, pow_two, hzz]
   have hmem := mem_zpowers_of_pow_orderOf_eq_one hwr (hall s) hs4
   rw [mem_zpowers_iff_mem_range_orderOf, how] at hmem
   obtain ⟨i, hi, hsi⟩ := Finset.mem_image.mp hmem; have hsi' : w ^ i = s := hsi
   have hi4 := Finset.mem_range.mp hi; interval_cases i
   ·exfalso
    rw [pow_zero] at hsi'; rw [<- hsi', act_one_apply] at hs
    exact hv (mul_left_cancel (a := v) (by rw [mul_one, <- pow_two]; exact hs.symm))
   ·rw [pow_one] at hsi'
    rw [hsi']; exact Or.inl hs
   ·exfalso
    rw [pow_two] at hsi'; rw [<- hsi', hw2] at hs
    have h3 : v ^ 3 = 1 := by rw [pow_succ, <- hs, inv_mul_cancel]
    exact hv (by
     rw [<- pow_six_eq_self (h5 v), show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3, one_pow])
   ·have hw3 : w ^ 3 = w⁻¹ := eq_inv_of_mul_eq_one_left (by rw [<- pow_succ]; exact hw4)
    rw [<- hsi', hw3] at hs; have h3 := act_inv_eq_cube_of_act_eq_sq (h5 v) hs
    rw [inv_inv] at h3; exact Or.inr h3
  by_cases h2 : ∀ v : W, act w v = v ^ 2
  ·exact Or.inl h2
  by_cases h3 : ∀ v : W, act w v = v ^ 3
  ·exact Or.inr (Or.inl h3)
  exfalso
  push Not at h2 h3
  obtain ⟨a, ha⟩ := h2; obtain ⟨c, hc⟩ := h3; have ha3 := (hv23 a).resolve_left ha
  have hc2 := (hv23 c).resolve_right hc; rcases hv23 (a * c) with h | h
  ·rw [map_mul, ha3, hc2, mul_pow] at h
   have h1 : a ^ 2 * a = a ^ 2 * 1 := by
    rw [<- pow_succ, mul_one]; exact mul_right_cancel h
   exact ha (by rw [mul_left_cancel h1, map_one, one_pow])
  ·rw [map_mul, ha3, hc2, mul_pow] at h
   have h1 : c ^ 2 * c = c ^ 2 * 1 := by
    rw [<- pow_succ, mul_one]; exact (mul_left_cancel h).symm
   exact hc (by rw [mul_left_cancel h1, map_one, one_pow])
 ·exact Or.inr (Or.inr (card_eq_eight_of_index_two_cyclic act h5 hP hfaith hdbl hidx hw₀C
   (fun v => by rw [hw₀z]; exact hw2 v) hinv))
theorem scalar_or_card_eq_eight_of_cyclic_centralizer {H V : Type*} [Group H] [Finite H]
  [CommGroup V] [Finite V] (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1) (Ψ : Subgroup H)
  (hΨ : IsPGroup 2 Ψ) (V₁ : Subgroup V) (hinv : ∀ g ∈ Ψ, ∀ v ∈ V₁, act g v ∈ V₁)
  (hfaith : ∀ g ∈ Ψ, (∀ v ∈ V₁, act g v = v) -> g = 1)
  (hdbl : ∀ v ∈ V₁, ∃ g ∈ Ψ, act g v = v ^ 2)
  {w : H} (hw : w ∈ Ψ) (hw2 : ∀ v ∈ V₁, act (w * w) v = v⁻¹)
  (hcyc : ∃ r ∈ Ψ, ∀ g ∈ Ψ, g * w = w * g -> g ∈ Subgroup.zpowers r) :
  (∀ v ∈ V₁, act w v = v ^ 2) ∨ (∀ v ∈ V₁, act w v = v ^ 3) ∨
   (Nat.card Ψ = 8 ∧ Nat.card V₁ = 25 ∧ ∀ g ∈ Ψ, ∀ v ∈ V₁, v ≠ 1 -> act g v = v -> g = 1) := by
 obtain ⟨r, hr, hcyc⟩ := hcyc
 rcases scalar_or_card_eq_eight_of_cyclic_centralizer_aux (({ toFun := fun k => { toFun := fun w => ⟨act k.1 w.1, hinv k.1 k.2 w.1 w.2⟩, invFun := fun w => ⟨act k.1⁻¹ w.1, hinv _ (Ψ.inv_mem k.2) w.1 w.2⟩, left_inv := fun w => Subtype.ext (by change act k.1⁻¹ (act k.1 w.1) = w.1; exact act_inv_apply_eq rfl), right_inv := fun w => Subtype.ext (by change act k.1 (act k.1⁻¹ w.1) = w.1; rw [<- act_mul_apply, mul_inv_cancel, act_one_apply]), map_mul' := fun a b => Subtype.ext (map_mul (act k.1) a.1 b.1) }, map_one' := (by apply MulEquiv.ext; intro w; apply Subtype.ext; change act (1 : Ψ).1 w.1 = w.1; rw [Subgroup.coe_one, act_one_apply]), map_mul' := fun a b => (by apply MulEquiv.ext; intro w; apply Subtype.ext; change act (a * b : Ψ).1 w.1 = act a.1 (act b.1 w.1); rw [Subgroup.coe_mul, act_mul_apply]) } : Ψ →* MulAut V₁))
  (fun v => Subtype.ext ((Subgroup.coe_pow _ _ _).trans (h5 _))) hΨ
  (fun g hg => Subtype.ext (hfaith g g.2 (fun v hv => congrArg Subtype.val (hg ⟨v, hv⟩))))
  (fun v => by
   obtain ⟨g, hg, hgv⟩ := hdbl v v.2
   exact ⟨⟨g, hg⟩, Subtype.ext hgv⟩)
  (w := ⟨w, hw⟩) (r := ⟨r, hr⟩) (fun v => Subtype.ext (hw2 v v.2))
  (fun g hgw => by
   obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hcyc g g.2 (congrArg Subtype.val hgw))
   exact Subgroup.mem_zpowers_iff.mpr ⟨i, Subtype.ext ((Subgroup.coe_zpow _ _ _).trans hi)⟩)
  with h | h | ⟨h8, h25, hfree⟩
 ·exact Or.inl (fun v hv => congrArg Subtype.val (h ⟨v, hv⟩))
 ·exact Or.inr (Or.inl (fun v hv => congrArg Subtype.val (h ⟨v, hv⟩)))
 ·exact Or.inr (Or.inr ⟨h8, h25, fun g hg v hv hv1 hgv => congrArg Subtype.val
   (hfree ⟨g, hg⟩ ⟨v, hv⟩ (fun h0 => hv1 (congrArg Subtype.val h0)) (Subtype.ext hgv))⟩)
theorem relations_of_involutions {H : Type*} [Group H] {x b e : H} (hx8 : x ^ 8 = 1)
  (hb : b ^ 2 = 1) (hbx : b * x * b⁻¹ = x ^ 5) (he : e ^ 2 = 1)
  (hebt : e * b * e⁻¹ = b * x ^ 4) (hex : e * x * e⁻¹ = x ^ 3 ∨ e * x * e⁻¹ = x⁻¹) :
  ∃ k j : ℕ, (k = 3 ∨ k = 7) ∧ (j = 2 ∨ j = 6) ∧
   (∀ n : ℕ, b * x ^ n = x ^ (5 * n) * b) ∧ (∀ n : ℕ, e * x ^ n = x ^ (k * n) * e) ∧
   x ^ 2 * b * b = b * (x ^ 2 * b) ∧ x ^ 2 * b * e = e * (x ^ 2 * b) ∧
   x ^ 2 * b * (x ^ 2 * b) = x ^ 4 ∧ e * x ^ 7 * b = b * (e * x ^ 7) ∧
   e * x ^ 7 * e = e * x ^ j * (e * x ^ 7) ∧
   e * x ^ 7 * (x ^ 2 * b) = x ^ 6 * b * (e * x ^ 7) ∧
   (e * x ^ 7 * (e * x ^ 7) = 1 ∨ e * x ^ 7 * (e * x ^ 7) = x ^ 4) := by
 have hmodeq : ∀ {i j : ℕ}, i ≡ j [MOD 8] -> x ^ i = x ^ j := fun hij =>
  pow_eq_pow_of_modEq_of_pow_eq_one hx8 hij
 have hbb : b * b = 1 := by rw [<- pow_two]; exact hb
 have hee : e * e = 1 := by rw [<- pow_two]; exact he
 have heinv : e⁻¹ = e := inv_eq_of_mul_eq_one_left hee
 have hbpow : ∀ n : ℕ, b * x ^ n = x ^ (5 * n) * b := fun n =>
  mul_inv_eq_iff_eq_mul.mp (by rw [<- conj_pow, hbx, <- pow_mul])
 have hby : b * x ^ 2 = x ^ 2 * b :=
  (hbpow 2).trans (by rw [hmodeq (show 5 * 2 ≡ 2 [MOD 8] by decide)])
 have hb4 : b * x ^ 4 = x ^ 4 * b :=
  (hbpow 4).trans (by rw [hmodeq (show 5 * 4 ≡ 4 [MOD 8] by decide)])
 have heb' : e * b = b * x ^ 4 * e := mul_inv_eq_iff_eq_mul.mp hebt
 obtain ⟨k, hk, hek⟩ : ∃ k : ℕ, (k = 3 ∨ k = 7) ∧ e * x * e⁻¹ = x ^ k := by
  rcases hex with h1 | h1
  ·exact ⟨3, Or.inl rfl, h1⟩
  ·refine ⟨7, Or.inr rfl, h1.trans ?_⟩
   exact inv_eq_of_mul_eq_one_left (by rw [<- pow_succ]; exact hx8)
 have hepow : ∀ n : ℕ, e * x ^ n = x ^ (k * n) * e := fun n =>
  mul_inv_eq_iff_eq_mul.mp (by rw [<- conj_pow, hek, <- pow_mul])
 have he4 : e * x ^ 4 = x ^ 4 * e := by
  rw [hepow 4]; rcases hk with rfl | rfl
  ·rw [hmodeq (show 3 * 4 ≡ 4 [MOD 8] by decide)]
  ·rw [hmodeq (show 7 * 4 ≡ 4 [MOD 8] by decide)]
 have hey : e * x ^ 2 = x ^ 6 * e := by
  rw [hepow 2]; rcases hk with rfl | rfl
  ·rfl
  ·rw [hmodeq (show 7 * 2 ≡ 6 [MOD 8] by decide)]
 have hwb : x ^ 2 * b * b = b * (x ^ 2 * b) := by rw [<- mul_assoc, hby]
 have hwe : x ^ 2 * b * e = e * (x ^ 2 * b) := by
  symm
  calc e * (x ^ 2 * b) = x ^ 6 * (e * b) := by rw [<- mul_assoc, hey, mul_assoc]
   _ = x ^ 6 * (x ^ 4 * b * e) := by rw [heb', hb4]
   _ = x ^ (6 + 4) * b * e := by rw [pow_add]; simp only [mul_assoc]
   _ = x ^ 2 * b * e := by rw [hmodeq (show 6 + 4 ≡ 2 [MOD 8] by decide)]
 have hww : x ^ 2 * b * (x ^ 2 * b) = x ^ 4 := by
  rw [mul_assoc, <- mul_assoc b, hby, mul_assoc, hbb, mul_one, <- pow_add]
 have hmb : e * x ^ 7 * b = b * (e * x ^ 7) := by
  have h1 : x ^ 7 * b = b * x ^ 3 := by
   rw [hbpow 3, hmodeq (show 5 * 3 ≡ 7 [MOD 8] by decide)]
  calc e * x ^ 7 * b = e * b * x ^ 3 := by rw [mul_assoc, h1, mul_assoc]
   _ = b * (x ^ 4 * e) * x ^ 3 := by rw [heb']; simp only [mul_assoc]
   _ = b * (e * x ^ 4) * x ^ 3 := by rw [he4]
   _ = b * (e * x ^ (4 + 3)) := by rw [pow_add]; simp only [mul_assoc]
 have hme : e * x ^ 7 * e = e * x ^ (7 + k) * (e * x ^ 7) := by
  have h2 : x ^ k * e = e * x := by
   rw [<- hek, heinv]
   calc e * x * e * e = e * x * (e * e) := by group
    _ = e * x := by rw [hee, mul_one]
  calc e * x ^ 7 * e = e * x ^ 7 * (e * x) * x ^ 7 := by
        rw [mul_assoc (e * x ^ 7) (e * x), mul_assoc e x, <- pow_succ', hx8, mul_one]
   _ = e * x ^ 7 * (x ^ k * e) * x ^ 7 := by rw [h2]
   _ = e * x ^ (7 + k) * (e * x ^ 7) := by rw [pow_add]; simp only [mul_assoc]
 have hmw : e * x ^ 7 * (x ^ 2 * b) = x ^ (k * (7 + 2) + 4) * b * e := by
  calc e * x ^ 7 * (x ^ 2 * b) = e * x ^ (7 + 2) * b := by rw [pow_add]; simp only [mul_assoc]
   _ = x ^ (k * (7 + 2)) * (e * b) := by rw [hepow, mul_assoc]
   _ = x ^ (k * (7 + 2)) * (x ^ 4 * b * e) := by rw [heb', hb4]
   _ = x ^ (k * (7 + 2) + 4) * b * e := by rw [pow_add]; simp only [mul_assoc]
 have hmw' : x ^ 6 * b * (e * x ^ 7) = x ^ (6 + 5 * (k * 7)) * b * e := by
  calc x ^ 6 * b * (e * x ^ 7) = x ^ 6 * b * (x ^ (k * 7) * e) := by rw [hepow]
   _ = x ^ 6 * (b * x ^ (k * 7)) * e := by simp only [mul_assoc]
   _ = x ^ 6 * (x ^ (5 * (k * 7)) * b) * e := by rw [hbpow]
   _ = x ^ (6 + 5 * (k * 7)) * b * e := by rw [pow_add]; simp only [mul_assoc]
 have hmm : e * x ^ 7 * (e * x ^ 7) = x ^ (k * 7 + 7) := by
  calc e * x ^ 7 * (e * x ^ 7) = x ^ (k * 7) * e * (e * x ^ 7) :=
     congrArg (· * (e * x ^ 7)) (hepow 7)
   _ = x ^ (k * 7) * (e * e) * x ^ 7 := by simp only [mul_assoc]
   _ = x ^ (k * 7 + 7) := by rw [hee, mul_one, pow_add]
 rcases hk with rfl | rfl
 ·exact ⟨3, 2, Or.inl rfl, Or.inl rfl, hbpow, hepow, hwb, hwe, hww, hmb,
   by rw [hme, hmodeq (show 7 + 3 ≡ 2 [MOD 8] by decide)],
   by rw [hmw, hmw', hmodeq (show 3 * (7 + 2) + 4 ≡ 6 + 5 * (3 * 7) [MOD 8] by decide)],
   Or.inr (by rw [hmm, hmodeq (show 3 * 7 + 7 ≡ 4 [MOD 8] by decide)])⟩
 ·exact ⟨7, 6, Or.inr rfl, Or.inr rfl, hbpow, hepow, hwb, hwe, hww, hmb,
   by rw [hme, hmodeq (show 7 + 7 ≡ 6 [MOD 8] by decide)],
   by rw [hmw, hmw', hmodeq (show 7 * (7 + 2) + 4 ≡ 6 + 5 * (7 * 7) [MOD 8] by decide)],
   Or.inl (by rw [hmm, hmodeq (show 7 * 7 + 7 ≡ 0 [MOD 8] by decide), pow_zero])⟩
theorem exists_zpowers_of_small_centralizer_coset {P : Type*} [Group P] [Finite P]
  (hP : IsPGroup 2 P) (R : Subgroup P) {m w t : P} (hcov : ∀ g : P, g ∈ R ∨ g * m ∈ R)
  (hw : w ∈ R) (hwc : ∀ r ∈ R, r * w = w * r) (how : orderOf w = 4) (hmw : m * w ≠ w * m)
  (hm : ∀ r ∈ R, r * m = m * r -> r = 1 ∨ r = t) :
  ∃ r ∈ R, ∀ g ∈ R, g ∈ Subgroup.zpowers r := by
 classical
 have : Fintype P := Fintype.ofFinite P; have hmR : m ∉ R := fun h => hmw (hwc m h)
 have hidx : R.index = 2 := Subgroup.index_eq_two_iff.mpr ⟨m, fun g => by
  by_cases hg : g ∈ R
  ·exact Or.inr ⟨hg, fun h => hmR ((Subgroup.mul_mem_cancel_left R hg).mp h)⟩
  ·exact Or.inl ⟨(hcov g).resolve_left hg, hg⟩⟩
 have hdone : ∀ c ∈ R, orderOf c = Nat.card R -> ∃ r ∈ R, ∀ g ∈ R, g ∈ Subgroup.zpowers r :=
  fun c hc hoc => ⟨c, hc, fun g hg => by
   have h1 : Subgroup.zpowers c = R := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr hc) (by rw [Nat.card_zpowers, hoc])
   rw [h1]
   exact hg⟩
 have hcard := R.card_mul_index; rw [hidx] at hcard; obtain ⟨k, hk⟩ := hP.exists_card_eq
 have h4 : 4 ∣ Nat.card R := by
  have h1 := orderOf_dvd_natCard (⟨w, hw⟩ : R); rwa [Subgroup.orderOf_mk, how] at h1
 have hk3 : 3 ≤ k := by
  by_contra hlt; have hk2 : k ≤ 2 := by omega
  obtain ⟨d, hd⟩ := h4
  have h2k : 2 ^ k ≤ 4 := (Nat.pow_le_pow_right (by norm_num) hk2).trans (by norm_num)
  have hpos : 0 < Nat.card R := Nat.card_pos; omega
 obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
 have hR : Nat.card R = 2 ^ (n + 2) := by
  have h1 : (2 : ℕ) ^ (n + 3) = 2 ^ (n + 2) * 2 := pow_succ 2 (n + 2); omega
 have hcent : Nat.card (Subgroup.centralizer ({m} : Set P)) ≤ 4 := by
  have hsub : (Subgroup.centralizer ({m} : Set P) : Set P) ⊆
    (({1, t, m⁻¹, t * m⁻¹} : Finset P) : Set P) := by
   intro g hg; have hgm : g * m = m * g := Subgroup.mem_centralizer_singleton_iff.mp hg
   simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
   rcases hcov g with h | h
   ·rcases hm g h hgm with h1 | h1
    ·exact Or.inl h1
    ·exact Or.inr (Or.inl h1)
   ·rcases hm (g * m) h (by rw [<- mul_assoc, <- hgm]) with h1 | h1
    ·exact Or.inr (Or.inr (Or.inl (eq_inv_of_mul_eq_one_left h1)))
    ·exact Or.inr (Or.inr (Or.inr (eq_mul_inv_of_mul_eq h1)))
  calc Nat.card (Subgroup.centralizer ({m} : Set P))
    = (Subgroup.centralizer ({m} : Set P) : Set P).ncard := (Nat.card_coe_set_eq _)
   _ ≤ (({1, t, m⁻¹, t * m⁻¹} : Finset P) : Set P).ncard :=
     Set.ncard_le_ncard hsub (Finset.finite_toSet _)
   _ = ({1, t, m⁻¹, t * m⁻¹} : Finset P).card := Set.ncard_coe_finset _
   _ ≤ 4 := Finset.card_le_four
 obtain ⟨c, hc⟩ := exists_half_order_of_small_centralizer_aux n hP hk m hcent; by_cases hcR : c ∈ R
 ·exact hdone c hcR (by rw [hc, hR])
 rcases Nat.eq_zero_or_pos n with rfl | hn
 ·exact hdone w hw (by rw [how, hR]; norm_num)
 exfalso; have hcm : c * m ∈ R := (hcov c).resolve_left hcR
 have hwc' : w ∉ Subgroup.zpowers c := by
  intro hmem; obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have h1 : c * w = w * c := by
   rw [<- hi]; exact ((Commute.refl c).zpow_right i).eq
  have h2 := hwc _ hcm; rw [mul_assoc, <- mul_assoc w, <- h1, mul_assoc] at h2
  exact hmw (mul_left_cancel h2)
 have hZidx : (Subgroup.zpowers c).index = 2 := by
  have h1 := (Subgroup.zpowers c).card_mul_index
  rw [Nat.card_zpowers, hc, hk, show (2 : ℕ) ^ (n + 3) = 2 ^ (n + 2) * 2 from pow_succ 2 (n + 2)]
   at h1
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
 have hc2R : c * c ∈ R := (Subgroup.mul_mem_iff_of_index_two hidx).mpr Iff.rfl
 have hc2m : Commute (c * c) m := by
  have key : ∀ u : P, u ∈ Subgroup.zpowers c -> Commute (c * c) u := by
   intro u hu; obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
   exact ((Commute.refl c).zpow_right i).mul_left ((Commute.refl c).zpow_right i)
  by_cases hmc : m ∈ Subgroup.zpowers c
  ·exact key m hmc
  ·have h1 : m * w ∈ Subgroup.zpowers c := (Subgroup.mul_mem_iff_of_index_two hZidx).mpr
    ⟨fun h => absurd h hmc, fun h => absurd h hwc'⟩
   have h2 := (key _ h1).eq; have h3 := hwc _ hc2R; apply mul_right_cancel (b := w)
   rw [mul_assoc, h2, mul_assoc, mul_assoc, <- h3]
 have hc4 : c ^ 4 = 1 := by
  have e4 : c ^ 4 = c * c * (c * c) := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
  rcases hm _ hc2R hc2m.eq with h1 | h1
  ·rw [e4, h1, mul_one]
  ·rcases hm _ (R.mul_mem hc2R hc2R) (hc2m.mul_left hc2m).eq with h2 | h2
   ·rw [e4, h2]
   ·have h3 : c * c = 1 := mul_left_cancel (a := c * c) (by rw [h2, mul_one, h1])
    rw [e4, h3, mul_one]
 have hd := orderOf_dvd_of_pow_eq_one hc4; rw [hc] at hd
 have h8 : 8 ≤ 2 ^ (n + 2) := by
  calc 8 = 2 ^ 3 := by norm_num
   _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
 have := Nat.le_of_dvd (by norm_num) hd
 omega
theorem exists_zpowers_of_isPGroup_of_commute_three {H : Type*} [Group H] [Finite H] {x : H}
  (hx : orderOf x = 8) (hC : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x)
  {b e : H} (hb : b ^ 2 = 1) (hbx : b * x * b⁻¹ = x ^ 5) (he : e ^ 2 = 1)
  (hebt : e * b * e⁻¹ = b * x ^ 4) (hex : e * x * e⁻¹ = x ^ 3 ∨ e * x * e⁻¹ = x⁻¹)
  {S : Subgroup H} (hS : IsPGroup 2 S)
  (hSR : ∀ g ∈ S, g * b = b * g ∧ g * e = e * g ∧ g * (x ^ 2 * b) = (x ^ 2 * b) * g) :
  ∃ r : H, r * b = b * r ∧ r * e = e * r ∧ ∀ g ∈ S, g ∈ Subgroup.zpowers r := by
 classical
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hmodeq : ∀ {i j : ℕ}, i ≡ j [MOD 8] -> x ^ i = x ^ j := fun hij =>
  pow_eq_pow_of_modEq_of_pow_eq_one hx8 hij
 have hx4ne : x ^ 4 ≠ 1 := fun h0 => by
  have hd := orderOf_dvd_of_pow_eq_one h0; rw [hx] at hd; omega
 obtain ⟨k, j, hk, hj, hbpow, hepow, hwb, hwe, hww, hmb, hme, hmw, hmm⟩ :=
  relations_of_involutions hx8 hb hbx he hebt hex
 have hbb : b * b = 1 := by rw [<- pow_two]; exact hb
 have hx4b : x ^ 4 * b = b * x ^ 4 := by
  rw [hbpow 4, hmodeq (show 5 * 4 ≡ 4 [MOD 8] by decide)]
 have hx4e : x ^ 4 * e = e * x ^ 4 := by
  rw [hepow 4]; rcases hk with rfl | rfl
  ·rw [hmodeq (show 3 * 4 ≡ 4 [MOD 8] by decide)]
  ·rw [hmodeq (show 7 * 4 ≡ 4 [MOD 8] by decide)]
 let R : Subgroup H := Subgroup.centralizer ({b} : Set H) ⊓ Subgroup.centralizer ({e} : Set H) ⊓
  Subgroup.centralizer ({x ^ 2 * b} : Set H)
 have hRmem : ∀ g : H, g ∈ R ↔
   g * b = b * g ∧ g * e = e * g ∧ g * (x ^ 2 * b) = (x ^ 2 * b) * g := fun g => by
  rw [Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
   Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff, and_assoc]
 have hx4R : x ^ 4 ∈ R := (hRmem _).mpr ⟨hx4b, hx4e, by rw [<- hww, mul_assoc]⟩
 have hwR : x ^ 2 * b ∈ R := (hRmem _).mpr ⟨hwb, hwe, rfl⟩
 have hRy : ∀ g ∈ R, ∀ n : ℕ, g * x ^ (2 * n) = x ^ (2 * n) * g := by
  intro g hg n; obtain ⟨hgb, -, hgw⟩ := (hRmem g).mp hg
  have h1 : g * x ^ 2 = x ^ 2 * g := by
   calc g * x ^ 2 = g * (x ^ 2 * b) * b := by rw [mul_assoc, mul_assoc, hbb, mul_one]
    _ = x ^ 2 * b * (g * b) := by rw [hgw, mul_assoc]
    _ = x ^ 2 * (b * b) * g := by rw [hgb]; simp only [mul_assoc]
    _ = x ^ 2 * g := by rw [hbb, mul_one]
  rw [pow_mul]; exact ((show Commute g (x ^ 2) from h1).pow_right n).eq
 have hconjR : ∀ g ∈ R, (e * x ^ 7)⁻¹ * g * (e * x ^ 7) ∈ R := by
  intro g hg; obtain ⟨hgb, hge, hgw⟩ := (hRmem g).mp hg
  have key : ∀ u u' : H, e * x ^ 7 * u = u' * (e * x ^ 7) -> g * u' = u' * g →
    (e * x ^ 7)⁻¹ * g * (e * x ^ 7) * u = u * ((e * x ^ 7)⁻¹ * g * (e * x ^ 7)) := by
   intro u u' h1 h2
   have h3 : u = (e * x ^ 7)⁻¹ * u' * (e * x ^ 7) := by
    rw [mul_assoc, <- h1, inv_mul_cancel_left]
   subst h3
   calc (e * x ^ 7)⁻¹ * g * (e * x ^ 7) * ((e * x ^ 7)⁻¹ * u' * (e * x ^ 7))
     = (e * x ^ 7)⁻¹ * (g * u') * (e * x ^ 7) := by group
    _ = (e * x ^ 7)⁻¹ * (u' * g) * (e * x ^ 7) := by rw [h2]
    _ = _ := by group
  have h6 := hRy g hg 3
  refine (hRmem _).mpr ⟨key b b hmb hgb, key e (e * x ^ j) hme ?_, key (x ^ 2 * b) (x ^ 6 * b) hmw ?_⟩
  ·have hxj : g * x ^ j = x ^ j * g := by
    rcases hj with rfl | rfl
    ·exact hRy g hg 1
    ·exact h6
   rw [<- mul_assoc, hge, mul_assoc, hxj, mul_assoc]
  ·rw [<- mul_assoc, h6, mul_assoc, hgb, mul_assoc]
 have hmmR : e * x ^ 7 * (e * x ^ 7) ∈ R := by
  rcases hmm with h | h
  ·rw [h]
   exact R.one_mem
  ·rw [h]
   exact hx4R
 have hconjR' : ∀ g ∈ R, e * x ^ 7 * g * (e * x ^ 7)⁻¹ ∈ R := by
  intro g hg; have h1 := R.mul_mem (R.mul_mem hmmR (hconjR g hg)) (R.inv_mem hmmR)
  have h2 : e * x ^ 7 * (e * x ^ 7) * ((e * x ^ 7)⁻¹ * g * (e * x ^ 7)) *
    (e * x ^ 7 * (e * x ^ 7))⁻¹ = e * x ^ 7 * g * (e * x ^ 7)⁻¹ := by group
  rwa [h2] at h1
 let G : Subgroup H :=
  {carrier := {g | g ∈ R ∨ g * (e * x ^ 7) ∈ R}
   one_mem' := Or.inl R.one_mem
   mul_mem' := by
    rintro p q (hp | hp) (hq | hq)
    ·exact Or.inl (R.mul_mem hp hq)
    ·exact Or.inr (by rw [mul_assoc]; exact R.mul_mem hp hq)
    ·refine Or.inr ?_
     have h1 := R.mul_mem hp (hconjR q hq)
     have h2 : p * (e * x ^ 7) * ((e * x ^ 7)⁻¹ * q * (e * x ^ 7)) = p * q * (e * x ^ 7) := by
      group
     rwa [h2] at h1
    ·refine Or.inl ?_
     have h1 := R.mul_mem (R.mul_mem hp (hconjR _ hq)) (R.inv_mem hmmR)
     have h2 : p * (e * x ^ 7) * ((e * x ^ 7)⁻¹ * (q * (e * x ^ 7)) * (e * x ^ 7)) *
       (e * x ^ 7 * (e * x ^ 7))⁻¹ = p * q := by group
     rwa [h2] at h1
   inv_mem' := by
    rintro p (hp | hp)
    ·exact Or.inl (R.inv_mem hp)
    ·refine Or.inr ?_
     have h1 := R.mul_mem (hconjR' _ (R.inv_mem hp)) hmmR
     have h2 : e * x ^ 7 * (p * (e * x ^ 7))⁻¹ * (e * x ^ 7)⁻¹ * (e * x ^ 7 * (e * x ^ 7)) =
       p⁻¹ * (e * x ^ 7) := by group
     rwa [h2] at h1 }
 have hmG : e * x ^ 7 ∈ G := Or.inr hmmR
 have how : orderOf (x ^ 2 * b) = 4 :=
  orderOf_eq_prime_pow (p := 2) (n := 1)
   (by rw [pow_one, pow_two (x ^ 2 * b), hww]; exact hx4ne) (by
    change (x ^ 2 * b) ^ (2 * 2) = 1; rw [pow_mul, pow_two (x ^ 2 * b), hww, <- pow_mul]
    exact hx8)
 have hne : e * x ^ 7 * (x ^ 2 * b) ≠ x ^ 2 * b * (e * x ^ 7) := by
  intro h0; rw [hmw] at h0; have h1 : x ^ 6 = x ^ 2 := mul_right_cancel (mul_right_cancel h0)
  have h2 := pow_eq_pow_iff_modEq.mp h1; rw [hx] at h2; exact absurd h2 (by decide)
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hCm : ∀ r ∈ R, r * (e * x ^ 7) = e * x ^ 7 * r -> r = 1 ∨ r = x ^ 4 := by
  intro r hr hrm'; obtain ⟨-, hre, -⟩ := (hRmem r).mp hr
  have h7 : r * x ^ 7 = x ^ 7 * r := by
   apply mul_left_cancel (a := e)
   calc e * (r * x ^ 7) = r * e * x ^ 7 := by rw [hre, mul_assoc]
    _ = r * (e * x ^ 7) := mul_assoc _ _ _
    _ = e * x ^ 7 * r := hrm'
    _ = e * (x ^ 7 * r) := mul_assoc _ _ _
  have h1 := ((show Commute r (x ^ 7) from h7).pow_right 7).eq
  rw [<- pow_mul, hmodeq (show 7 * 7 ≡ 1 [MOD 8] by decide), pow_one] at h1
  have hmem : r ∈ Subgroup.zpowers x := by
   rw [<- hC]; exact Subgroup.mem_centralizer_singleton_iff.mpr h1
  rw [mem_zpowers_iff_mem_range_orderOf, hx] at hmem
  obtain ⟨i, hi, hri⟩ := Finset.mem_image.mp hmem; have hri' : x ^ i = r := hri
  have hcomm : x ^ i = x ^ (k * i) := by
   apply mul_right_cancel (b := e); rw [<- hepow, hri', hre]
  have hmod := pow_eq_pow_iff_modEq.mp hcomm; rw [hx] at hmod; have hi8 := Finset.mem_range.mp hi
  have hi04 : i = 0 ∨ i = 4 := by
   rcases hk with rfl | rfl <;> interval_cases i <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hmod (by decide)
  rcases hi04 with rfl | rfl
  ·exact Or.inl (hri'.symm.trans (pow_zero x))
  ·exact Or.inr hri'.symm
 have hmR : e * x ^ 7 ∉ R := fun h => hne ((hRmem _).mp h).2.2
 have hidx : (R.subgroupOf G).index = 2 :=
  Subgroup.index_eq_two_iff.mpr ⟨⟨e * x ^ 7, hmG⟩, fun g => by
   by_cases hg : (g : H) ∈ R
   ·exact Or.inr ⟨hg, fun h => hmR ((Subgroup.mul_mem_cancel_left R hg).mp h)⟩
   ·exact Or.inl ⟨g.2.resolve_left hg, hg⟩⟩
 have hnorm := Subgroup.normal_of_index_eq_two hidx
 obtain ⟨m', hm'⟩ : ∃ m' : G, (m' : H) = e * x ^ 7 := ⟨⟨_, hmG⟩, rfl⟩
 obtain ⟨w', hw'⟩ : ∃ w' : G, (w' : H) = x ^ 2 * b := ⟨⟨_, Or.inl hwR⟩, rfl⟩
 have hw4 : w' ^ 2 ^ 2 = 1 := Subtype.ext (by
  rw [Subgroup.coe_pow, hw']
  exact orderOf_dvd_iff_pow_eq_one.mp (how ▸ dvd_refl 4))
 have hm4 : m' ^ 2 ^ 2 = 1 := Subtype.ext (by
  rw [Subgroup.coe_pow, hm']; change (e * x ^ 7) ^ (2 * 2) = 1; rw [pow_mul, pow_two (e * x ^ 7)]
  rcases hmm with h | h
  ·rw [h, one_pow]
  ·rw [h, <- pow_mul]
   exact hx8)
 have hmwm : m' * w' * m'⁻¹ = w' ^ 3 := Subtype.ext (by
  rw [Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hm', hw', hmw,
   mul_inv_cancel_right, pow_succ (x ^ 2 * b), pow_two (x ^ 2 * b), hww, <- mul_assoc,
   <- pow_add])
 obtain ⟨Q, hQ⟩ := ((isPGroup_zpowers_of_pow_eq_one hm4).to_sup_of_normal_right'
  (isPGroup_zpowers_of_pow_eq_one hw4) (Subgroup.zpowers_le.mpr
   (mem_normalizer_zpowers_of_conj_mem (hmwm ▸ Subgroup.pow_mem _
    (Subgroup.mem_zpowers w') 3)))).exists_le_sylow
 have hmQ : m' ∈ Q := hQ (Subgroup.mem_sup_left (Subgroup.mem_zpowers m'))
 have hwQ : w' ∈ Q := hQ (Subgroup.mem_sup_right (Subgroup.mem_zpowers w'))
 obtain ⟨c, hc⟩ := exists_conj_le_sylow Q (hS.comap_subtype (K := G))
 obtain ⟨r, hr, hgen⟩ := exists_zpowers_of_small_centralizer_coset Q.isPGroup'
  ((R.subgroupOf G).subgroupOf Q) (m := ⟨m', hmQ⟩) (w := ⟨w', hwQ⟩)
  (t := ⟨w', hwQ⟩ * ⟨w', hwQ⟩) (fun q => by
   by_cases hq : (q : G) ∈ R.subgroupOf G
   ·exact Or.inl hq
   ·exact Or.inr ((Subgroup.mul_mem_iff_of_index_two hidx).mpr
     ⟨fun h => absurd h hq, fun h => absurd (hm' ▸ h : e * x ^ 7 ∈ R) hmR⟩))
  (show (w' : H) ∈ R from hw'.symm ▸ hwR)
  (fun r hr => Subtype.ext (Subtype.ext (by
   have h := ((hRmem _).mp hr).2.2
   rwa [<- hw'] at h)))
  ((Subgroup.orderOf_coe _).symm.trans ((Subgroup.orderOf_coe _).symm.trans (hw'.symm ▸ how)))
  (fun h0 => hne (by
   have h1 : (m' : H) * w' = w' * m' := congrArg (fun q : Q => ((q : G) : H)) h0
   rwa [hm', hw'] at h1))
  (fun r hr hrm => by
   have h1 : ((r : G) : H) * m' = m' * r := congrArg (fun q : Q => ((q : G) : H)) hrm
   rw [hm'] at h1; rcases hCm _ hr h1 with h | h
   ·exact Or.inl (Subtype.ext (Subtype.ext h))
   ·exact Or.inr (Subtype.ext (Subtype.ext (h.trans (by
     change x ^ 4 = (w' : H) * w'
     rw [hw', hww])))))
 have hr₁ : ((c⁻¹ * (r : G) * c : G) : H) ∈ R := by
  have h := hnorm.conj_mem _ hr c⁻¹; rwa [inv_inv] at h
 obtain ⟨hrb, hre, -⟩ := (hRmem _).mp hr₁; refine ⟨_, hrb, hre, fun g hg => ?_⟩
 obtain ⟨g', hg'⟩ : ∃ g' : G, (g' : H) = g := ⟨⟨g, Or.inl ((hRmem g).mpr (hSR g hg))⟩, rfl⟩
 have hgS : (g' : H) ∈ S := hg'.symm ▸ hg
 obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨c * g' * c⁻¹, hc g' hgS⟩
  (hnorm.conj_mem g' (hg'.symm ▸ (hRmem g).mpr (hSR g hg) : (g' : H) ∈ R) c))
 have h2 : (r : G) ^ i = c * g' * c⁻¹ := by rw [<- Subgroup.coe_zpow, hi]
 have h3 := conj_zpow (i := i) (a := c⁻¹) (b := (r : G)); rw [inv_inv, h2] at h3
 exact Subgroup.mem_zpowers_iff.mpr ⟨i, by
  rw [<- Subgroup.coe_zpow, h3, <- hg']
  group⟩
theorem exists_zpowers_of_commute_three {H : Type*} [Group H] [Finite H] (hP : IsPGroup 2 H)
  {x : H} (hx : orderOf x = 8) (hC : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x)
  {b e : H} (hb : b ^ 2 = 1) (hbx : b * x * b⁻¹ = x ^ 5) (he : e ^ 2 = 1)
  (hebt : e * b * e⁻¹ = b * x ^ 4) (hex : e * x * e⁻¹ = x ^ 3 ∨ e * x * e⁻¹ = x⁻¹) :
  ∃ r : H, r * b = b * r ∧ r * e = e * r ∧
   ∀ g : H, g * b = b * g -> g * e = e * g -> g * (x ^ 2 * b) = (x ^ 2 * b) * g →
    g ∈ Subgroup.zpowers r := by
 obtain ⟨r, hrb, hre, hr⟩ := exists_zpowers_of_isPGroup_of_commute_three hx hC hb hbx he hebt hex
  (S := Subgroup.centralizer ({b} : Set H) ⊓ Subgroup.centralizer ({e} : Set H) ⊓
   Subgroup.centralizer ({x ^ 2 * b} : Set H)) (hP.to_subgroup _) (fun g hg => by
    rwa [Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
     Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
     and_assoc] at hg)
 exact ⟨r, hrb, hre, fun g hgb hge hgw => hr g (by
  rw [Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
   Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  exact ⟨⟨hgb, hge⟩, hgw⟩)⟩
theorem not_act_eq_sq_on_fixed {H : Type} [Group H] [Finite H] {V : Type} [CommGroup V]
  {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8) {b : H}
  (hb : b ^ 2 = 1) (hbx : b * x * b⁻¹ = x ^ 5) (hneg : ∀ v : V, act (x ^ 4) v = v⁻¹)
  (hidx : (Subgroup.centralizer ({b} : Set H)).index = 2) {h : H}
  (hsc : ∀ v : V, act b v = v -> act h v = v ^ 2) : False := by
 have hinj := ModCfg.injective hcfg; have h5 := ModCfg.pow_five hcfg
 have hext : ∀ {p q : H}, (∀ v : V, act p v = act q v) -> p = q := fun hpq =>
  hinj (MulEquiv.ext hpq)
 have hbb : b * b = 1 := by rw [<- pow_two]; exact hb
 have hnt : Nontrivial V := (ModCfg.out hcfg).2.2.2.2.1
 obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_inv_of_rational (ModCfg.isRational hcfg) h)
 by_cases hgb : g * b = b * g
 ·have hV1 : ∀ v : V, act b v = v -> v = 1 := by
   intro v hv
   have hgv : act b (act g v) = act g v := by rw [<- act_mul_apply, <- hgb, act_mul_apply, hv]
   have h1 : act (g * h * g⁻¹) (act g v) = (act g v) ^ 2 := by
    rw [act_conj_apply, hsc v hv, map_pow]
   rw [hg, act_inv_eq_cube_of_act_eq_sq (h5 _) (hsc _ hgv)] at h1
   have h2 : act g v = 1 := mul_left_cancel (a := (act g v) ^ 2) (by
    rw [<- pow_succ, mul_one]
    exact h1)
   exact (map_eq_one_iff (act g) (MulEquiv.injective _)).mp h2
  have hbt : b = x ^ 4 := hext (fun v => by
   obtain ⟨a, c, ha, hc, rfl⟩ := exists_fixed_mul_inverted act h5 hbb v
   rw [hV1 a ha, one_mul, hc, hneg])
  have h1 : x ^ 4 * x = x ^ 5 * x ^ 4 := by
   rw [hbt] at hbx; exact mul_inv_eq_iff_eq_mul.mp hbx
  have h2 : x ^ 4 = 1 := mul_left_cancel (a := x ^ 5) (by
   rw [mul_one, <- h1, <- pow_succ])
  have hd := orderOf_dvd_of_pow_eq_one h2; rw [hx] at hd; omega
 ·have hginvb : g⁻¹ * b ≠ b * g⁻¹ := fun h0 => hgb (by
   have h1 : g⁻¹⁻¹ * b = b * g⁻¹⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, <- h0, inv_mul_cancel_left]
   rwa [inv_inv] at h1)
  obtain ⟨-, hg2, -, -⟩ :=
   exists_commuting_scalar_of_not_commute hcfg hx hb hbx hneg hidx hginvb
  have hV2 : ∀ c : V, act b c = c⁻¹ -> act h c = c ^ 3 := by
   intro c hc
   have h1 : act h⁻¹ c = c ^ 2 := by
    rw [<- hg, act_mul_apply, act_mul_apply, hsc _ (hg2 c hc), map_pow, <- act_mul_apply,
     mul_inv_cancel, act_one_apply]
   have h2 := act_inv_eq_cube_of_act_eq_sq (h5 c) h1; rwa [inv_inv] at h2
  have hsq : ∀ v : V, act (h * b) v = v ^ 2 := by
   intro v; obtain ⟨a, c, ha, hc, rfl⟩ := exists_fixed_mul_inverted act h5 hbb v
   rw [act_mul_apply, map_mul, ha, hc, map_mul, hsc a ha, map_inv, hV2 c hc, mul_pow]; congr 1
   exact inv_eq_of_mul_eq_one_left (by rw [<- pow_add]; exact h5 c)
  obtain ⟨g', hg'⟩ := isConj_iff.mp (isConj_inv_of_rational (ModCfg.isRational hcfg) (h * b))
  have hcen : g' * (h * b) * g'⁻¹ = h * b := hext (fun v => by
   rw [act_mul_apply, act_mul_apply, hsq, map_pow, <- act_mul_apply, mul_inv_cancel,
    act_one_apply, hsq])
  rw [hcen] at hg'; obtain ⟨v, hv⟩ := exists_ne (1 : V); apply hv
  have h1 : act (h * b)⁻¹ v = v ^ 3 := act_inv_eq_cube_of_act_eq_sq (h5 v) (hsq v)
  rw [<- hg', hsq] at h1
  exact mul_left_cancel (a := v ^ 2) (by
   rw [<- pow_succ, mul_one]
   exact h1.symm)
theorem exists_mul_of_commute_of_isPGroup_two {H : Type} [Group H] [Finite H] {V : Type}
  [CommGroup V] [Finite V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x)
  (hx : orderOf x = 8) (hP : IsPGroup 2 H) {b : H} (hb : b ^ 2 = 1)
  (hbx : b * x * b⁻¹ = x ^ 5)
  (hE : ∀ g : H,
   (g * x ^ 4 * g⁻¹ = x ^ 4 ∨ g * x ^ 4 * g⁻¹ = b ∨ g * x ^ 4 * g⁻¹ = b * x ^ 4) ∧
   (g * b * g⁻¹ = x ^ 4 ∨ g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * x ^ 4))
  (hneg : ∀ v : V, act (x ^ 4) v = v⁻¹)
  (hidx : (Subgroup.centralizer ({b} : Set H)).index = 2) (h : H) (hh : h * b = b * h) :
  ∃ k₁ k₂ : H, k₁ * b = b * k₁ ∧ k₂ * b = b * k₂ ∧
   (∀ v : V, act b v = v -> act k₁ v = v) ∧ (∀ v : V, act b v = v⁻¹ -> act k₂ v = v) ∧
   h = k₁ * k₂ := by
 have hinj := ModCfg.injective hcfg; have h5 := ModCfg.pow_five hcfg
 have hC := ModCfg.centralizer_eq_zpowers hcfg hx
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hmodeq : ∀ {i j : ℕ}, i ≡ j [MOD 8] -> x ^ i = x ^ j := fun hij =>
  pow_eq_pow_of_modEq_of_pow_eq_one hx8 hij
 have hext : ∀ {p q : H}, (∀ v : V, act p v = act q v) -> p = q := fun hpq =>
  hinj (MulEquiv.ext hpq)
 have hbb : b * b = 1 := by rw [<- pow_two]; exact hb
 have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_left hbb
 have hinvb : ∀ g : H, g * b = b * g -> g⁻¹ * b = b * g⁻¹ := fun g hg => by
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, <- hg, inv_mul_cancel_left]
 have hmulb : ∀ p q : H, p * b = b * p -> q * b = b * q -> p * q * b = b * (p * q) :=
  fun p q hp hq => by rw [mul_assoc, hq, <- mul_assoc, hp, mul_assoc]
 have ht : ∀ g : H, g * x ^ 4 = x ^ 4 * g := fun g => hext (fun v => by
  rw [act_mul_apply, act_mul_apply, hneg, hneg, map_inv])
 have hneinv : ∀ v : V, v ≠ 1 -> v⁻¹ ≠ v := fun v hv hvv =>
  hv (eq_one_of_inv_eq_self_of_pow_five (h5 v) hvv)
 have hbpow : ∀ n : ℕ, b * x ^ n = x ^ (5 * n) * b := fun n =>
  mul_inv_eq_iff_eq_mul.mp (by rw [<- conj_pow, hbx, <- pow_mul])
 have hby : b * x ^ 2 = x ^ 2 * b := (hbpow 2).trans (by rw [hmodeq (show 5 * 2 ≡ 2 [MOD 8] by decide)])
 obtain ⟨e, he2, heb, hex, -, heig, hfaith⟩ :=
  exists_involution_with_eigenvector_property hcfg hx hb hbx hneg hidx
 obtain ⟨hs1, hs2, -, -⟩ := exists_commuting_scalar_of_not_commute hcfg hx hb hbx hneg hidx heb
 have hee : e * e = 1 := by rw [<- pow_two]; exact he2
 have heinv : e⁻¹ = e := inv_eq_of_mul_eq_one_left hee
 have hebt : e * b * e⁻¹ = b * x ^ 4 := by
  rcases (hE e).2 with h1 | h1 | h1
  ·exfalso
   have h2 : b = x ^ 4 := by
    have h3 : e * b = x ^ 4 * e := mul_inv_eq_iff_eq_mul.mp h1; rw [<- ht e] at h3
    exact mul_left_cancel h3
   have h4 := hbpow 1; rw [pow_one, h2, <- pow_succ, <- pow_add] at h4
   have h6 : x ^ 1 = 1 := by
    have h7 : x ^ (4 + 1) = x ^ (4 + 1) * x ^ 4 := by
     rw [<- pow_add]; exact h4.trans (hmodeq (by decide))
    have h8 : x ^ 4 = 1 := by
     have h9 := mul_left_cancel (a := x ^ (4 + 1)) (b := 1) (c := x ^ 4) (by rw [mul_one]; exact h7)
     exact h9.symm
    have hd := orderOf_dvd_of_pow_eq_one h8; rw [hx] at hd; omega
   have hd := orderOf_dvd_of_pow_eq_one h6; rw [hx] at hd; omega
  ·exact absurd (mul_inv_eq_iff_eq_mul.mp h1) heb
  ·exact h1
 obtain ⟨-, j, -, hj, -, -, hwb, hwe, hww, hmb, hme, -, -⟩ :=
  relations_of_involutions hx8 hb hbx he2 hebt hex
 have hΨmem : ∀ g : H, g ∈ Subgroup.centralizer ({b} : Set H) ⊓ Subgroup.centralizer ({e} : Set H) ↔
   g * b = b * g ∧ g * e = e * g := fun g => by
  rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
   Subgroup.mem_centralizer_singleton_iff]
 have hpres : ∀ g : H, g * b = b * g -> ∀ v : V, act b v = v -> act b (act g v) = act g v :=
  fun g hg v hv => by rw [<- act_mul_apply, <- hg, act_mul_apply, hv]
 have hpres' : ∀ g : H, g * b = b * g -> ∀ v : V, act b v = v⁻¹ -> act b (act g v) = (act g v)⁻¹ :=
  fun g hg v hv => by rw [<- act_mul_apply, <- hg, act_mul_apply, hv, map_inv]
 have hC4 : ∀ g : H, ¬ ∀ v : V, act b v = v -> act g v = v ^ 2 := fun g hsc =>
  not_act_eq_sq_on_fixed hcfg hx hb hbx hneg hidx hsc
 obtain ⟨r, hrb, hre, hr⟩ := exists_zpowers_of_commute_three hP hx hC hb hbx he2 hebt hex
 have hK := scalar_or_card_eq_eight_of_cyclic_centralizer act h5
  (Subgroup.centralizer ({b} : Set H) ⊓ Subgroup.centralizer ({e} : Set H)) (hP.to_subgroup _)
  (((act b).toMonoidHom.eqLocus (MonoidHom.id _))) (fun g hg v hv => hpres g ((hΨmem g).mp hg).1 v hv)
  (fun g hg hgv => hfaith g ((hΨmem g).mp hg).1 ((hΨmem g).mp hg).2 hgv)
  (fun v hv => by
   obtain ⟨g, hgb, hge, hgv⟩ := heig v hv 2 (by decide)
   exact ⟨g, (hΨmem g).mpr ⟨hgb, hge⟩, hgv⟩)
  (w := x ^ 2 * b) ((hΨmem _).mpr ⟨hwb, hwe⟩)
  (fun v _ => by rw [hww]; exact hneg v)
  ⟨r, (hΨmem r).mpr ⟨hrb, hre⟩, fun g hg hgw => hr g ((hΨmem g).mp hg).1 ((hΨmem g).mp hg).2 hgw⟩
 obtain ⟨hΨ8, hV25, hfree⟩ : Nat.card (Subgroup.centralizer ({b} : Set H) ⊓
   Subgroup.centralizer ({e} : Set H) : Subgroup H) = 8 ∧ Nat.card (((act b).toMonoidHom.eqLocus (MonoidHom.id _))) = 25 ∧
   ∀ g ∈ Subgroup.centralizer ({b} : Set H) ⊓ Subgroup.centralizer ({e} : Set H),
    ∀ v ∈ ((act b).toMonoidHom.eqLocus (MonoidHom.id _)), v ≠ 1 -> act g v = v -> g = 1 := by
  rcases hK with h2 | h3 | h8
  ·exact absurd h2 (hC4 _)
  ·exfalso
   refine hC4 (x ^ 2 * b)⁻¹ (fun v hv => ?_)
   apply act_inv_apply_eq; rw [map_pow, h3 v hv, <- pow_mul]
   exact (pow_eq_pow_of_mod_five (h5 v) (show (3 * 2) % 5 = 1 % 5 by decide)).trans (pow_one v)
  ·exact h8
 have hcov : ∀ g : H, g * b = b * g -> ∃ ψ : H, ψ * b = b * ψ ∧ ψ * e = e * ψ ∧
   ∀ v : V, act b v = v -> act g v = act ψ v := by
  intro g hg
  obtain ⟨ψ, hψ, hψv⟩ := exists_mem_act_eq_of_free_card_eight act h5
   (Subgroup.centralizer ({b} : Set H))
   (Subgroup.centralizer ({b} : Set H) ⊓ Subgroup.centralizer ({e} : Set H))
   (hP.to_subgroup _) inf_le_left (((act b).toMonoidHom.eqLocus (MonoidHom.id _)))
   (fun g hg v hv => hpres g (Subgroup.mem_centralizer_singleton_iff.mp hg) v hv) hV25 hΨ8
   hfree
   (fun v hv => by
    obtain ⟨g, hgb, hge, hgv⟩ := heig v hv 2 (by decide)
    exact ⟨g, (hΨmem g).mpr ⟨hgb, hge⟩, hgv⟩)
   (fun g _ hsc => hC4 g hsc) g
   (Subgroup.mem_centralizer_singleton_iff.mpr hg)
  exact ⟨ψ, ((hΨmem ψ).mp hψ).1, ((hΨmem ψ).mp hψ).2, hψv⟩
 have hfree1 : ∀ ψ : H, ψ * b = b * ψ -> ψ * e = e * ψ -> ∀ v : V, act b v = v -> v ≠ 1 →
   act ψ v = v -> ψ = 1 := fun ψ h1 h2 v hv hv1 hψv =>
  hfree ψ ((hΨmem ψ).mpr ⟨h1, h2⟩) v hv hv1 hψv
 have hfree2 : ∀ ψ : H, ψ * b = b * ψ -> ψ * e = e * ψ -> ∀ v : V, act b v = v⁻¹ -> v ≠ 1 →
   act ψ v = v -> ψ = 1 := fun ψ h1 h2 v hv hv1 hψv =>
  hfree1 ψ h1 h2 (act e v) (hs2 v hv) (fun h0 => hv1 ((map_eq_one_iff (act e)
   (MulEquiv.injective _)).mp h0)) (by rw [<- act_mul_apply, h2, act_mul_apply, hψv])
 obtain ⟨v₁, hv₁, hv₁1⟩ : ∃ v₁ : V, act b v₁ = v₁ ∧ v₁ ≠ 1 := by
  have hnt : Nontrivial (((act b).toMonoidHom.eqLocus (MonoidHom.id _))) := Finite.one_lt_card_iff_nontrivial.mp (by
   rw [hV25]
   norm_num)
  obtain ⟨u, hu⟩ := exists_ne (1 : ((act b).toMonoidHom.eqLocus (MonoidHom.id _)))
  exact ⟨u.1, u.2, fun h0 => hu (Subtype.ext h0)⟩
 have hconj : ∀ g : H, g * b = b * g -> (e * g * e) * b = b * (e * g * e) := by
  intro g hg; have h1 : e * b * e = b * x ^ 4 := by rw [<- hebt, heinv]
  have hL : e * g * e * b = e * b * (x ^ 4 * g) * e := by
   calc e * g * e * b = e * g * (e * b * e) * e := by
         rw [show e * g * (e * b * e) * e = e * g * e * b * (e * e) by group, hee, mul_one]
    _ = e * g * (b * x ^ 4) * e := by rw [h1]
    _ = e * (g * b) * x ^ 4 * e := by simp only [mul_assoc]
    _ = e * (b * g) * x ^ 4 * e := by rw [hg]
    _ = e * b * (g * x ^ 4) * e := by simp only [mul_assoc]
    _ = e * b * (x ^ 4 * g) * e := by rw [ht g]
  have hR : b * (e * g * e) = e * b * (x ^ 4 * g) * e := by
   calc b * (e * g * e) = e * (e * b * e) * g * e := by
         rw [show e * (e * b * e) * g * e = e * e * b * (e * g * e) by group, hee, one_mul]
    _ = e * (b * x ^ 4) * g * e := by rw [h1]
    _ = e * b * (x ^ 4 * g) * e := by simp only [mul_assoc]
  exact hL.trans hR.symm
 have hetriv : ∀ g : H, (∀ v : V, act b v = v -> act g v = v) →
   ∀ v : V, act b v = v⁻¹ -> act (e * g * e) v = v := by
  intro g hg v hv
  rw [act_mul_apply, act_mul_apply, hg _ (hs2 v hv), <- act_mul_apply, hee, act_one_apply]
 obtain ⟨κ, hκb, hκ2, hκ1⟩ : ∃ κ : H, κ * b = b * κ ∧ (∀ v : V, act b v = v⁻¹ -> act κ v = v) ∧
   ∀ v : V, act b v = v -> act κ v = act (x ^ 2) v := by
  obtain ⟨ψ, hψb, hψe, hψv⟩ := hcov (e * x ^ 7) hmb
  have hψinvb : ψ⁻¹ * b = b * ψ⁻¹ := hinvb ψ hψb
  have hk₁b : ψ⁻¹ * (e * x ^ 7) * b = b * (ψ⁻¹ * (e * x ^ 7)) := hmulb _ _ hψinvb hmb
  have hk₁v : ∀ v : V, act b v = v -> act (ψ⁻¹ * (e * x ^ 7)) v = v := fun v hv => by
   rw [act_mul_apply, hψv v hv]; exact act_inv_apply_eq rfl
  have hxjb : x ^ j * b = b * x ^ j := by
   rcases hj with rfl | rfl
   ·exact hby.symm
   ·rw [hbpow 6, hmodeq (show 5 * 6 ≡ 6 [MOD 8] by decide)]
  have hkey : x ^ j * (ψ * (ψ⁻¹ * (e * x ^ 7)) * ψ⁻¹) =
    ψ * (e * (ψ⁻¹ * (e * x ^ 7)) * e) * ψ⁻¹ := by
   apply mul_right_cancel (b := ψ); apply mul_left_cancel (a := e)
   calc e * (x ^ j * (ψ * (ψ⁻¹ * (e * x ^ 7)) * ψ⁻¹) * ψ) = e * x ^ j * (e * x ^ 7) := by group
    _ = e * x ^ 7 * e := hme.symm
    _ = ψ * e * (e * (ψ⁻¹ * (e * x ^ 7)) * e) := by
      rw [show ψ * e * (e * (ψ⁻¹ * (e * x ^ 7)) * e) = ψ * (e * e) * ψ⁻¹ * (e * x ^ 7) * e by
       group, hee, mul_one, mul_inv_cancel, one_mul]
    _ = e * (ψ * (e * (ψ⁻¹ * (e * x ^ 7)) * e) * ψ⁻¹ * ψ) := by rw [hψe]; group
  have hk₂b : x ^ j * (ψ * (ψ⁻¹ * (e * x ^ 7)) * ψ⁻¹) * b =
    b * (x ^ j * (ψ * (ψ⁻¹ * (e * x ^ 7)) * ψ⁻¹)) :=
   hmulb _ _ hxjb (hmulb _ _ (hmulb _ _ hψb hk₁b) hψinvb)
  have hk₂2 : ∀ v : V, act b v = v⁻¹ →
    act (x ^ j * (ψ * (ψ⁻¹ * (e * x ^ 7)) * ψ⁻¹)) v = v := fun v hv => by
   have hv' : act b (act ψ⁻¹ v) = (act ψ⁻¹ v)⁻¹ := hpres' _ hψinvb v hv
   rw [hkey, act_mul_apply, act_mul_apply, hetriv _ hk₁v _ hv', <- act_mul_apply, mul_inv_cancel,
    act_one_apply]
  have hk₂1 : ∀ v : V, act b v = v →
    act (x ^ j * (ψ * (ψ⁻¹ * (e * x ^ 7)) * ψ⁻¹)) v = act (x ^ j) v := fun v hv => by
   have hv' : act b (act ψ⁻¹ v) = act ψ⁻¹ v := hpres _ hψinvb v hv
   rw [act_mul_apply, act_mul_apply, act_mul_apply, hk₁v _ hv', <- act_mul_apply act ψ ψ⁻¹,
    mul_inv_cancel, act_one_apply]
  rcases hj with rfl | rfl
  ·exact ⟨_, hk₂b, hk₂2, hk₂1⟩
  ·refine ⟨(x ^ 6 * (ψ * (ψ⁻¹ * (e * x ^ 7)) * ψ⁻¹))⁻¹, hinvb _ hk₂b, fun v hv => ?_,
    fun v hv => ?_⟩
   ·exact act_inv_apply_eq (hk₂2 v hv)
   ·apply act_inv_apply_eq
    rw [hk₂1 _ (hpres _ hby.symm v hv), <- act_mul_apply, <- pow_add, hx8, act_one_apply]
 have hwact : ∀ v : V, act b v = v -> act (x ^ 2 * b) v = act (x ^ 2) v := fun v hv => by
  rw [act_mul_apply, hv]
 have hκpow : ∀ (n : ℕ) (v : V), act b v = v -> act (κ ^ n) v = act ((x ^ 2 * b) ^ n) v := by
  intro n
  induction n with
  | zero => intro v _; rw [pow_zero, pow_zero]
  | succ n ih =>
   intro v hv; rw [pow_succ, pow_succ, act_mul_apply, act_mul_apply, hκ1 v hv, <- hwact v hv]
   exact ih _ (hpres _ hwb v hv)
 have hcov2 : ∀ ψ : H, ψ * b = b * ψ -> ψ * e = e * ψ -> ∃ k₂ : H, k₂ * b = b * k₂ ∧
   (∀ v : V, act b v = v⁻¹ -> act k₂ v = v) ∧ ∀ v : V, act b v = v -> act k₂ v = act ψ v := by
  classical
  have hx4ne : x ^ 4 ≠ 1 := fun h0 => by
   have hd := orderOf_dvd_of_pow_eq_one h0; rw [hx] at hd; omega
  have hext2 : ∀ {p q : H}, (∀ v : V, act b v = v -> act p v = act q v) →
    (∀ v : V, act b v = v⁻¹ -> act p v = act q v) -> p = q := fun h1 h2 => hext (fun v => by
   obtain ⟨a, c, ha, hc, rfl⟩ := exists_fixed_mul_inverted act h5 hbb v
   rw [map_mul, map_mul, h1 a ha, h2 c hc])
  have hκ2pow : ∀ (n : ℕ) (v : V), act b v = v⁻¹ -> act (κ ^ n) v = v := by
   intro n
   induction n with
   | zero => intro v _; rw [pow_zero, act_one_apply]
   | succ n ih => intro v hv; rw [pow_succ, act_mul_apply, hκ2 v hv, ih v hv]
  have hκpowb : ∀ n : ℕ, κ ^ n * b = b * κ ^ n := fun n =>
   (Commute.pow_left (show Commute κ b from hκb) n).eq
  have hw4 : (x ^ 2 * b) ^ 4 = 1 := by
   rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two (x ^ 2 * b), hww, <- pow_mul]
   exact hx8
  have hw2 : (x ^ 2 * b) ^ 2 = x ^ 4 := by rw [pow_two, hww]
  have hκ4 : κ ^ 4 = 1 := hext2 (fun v hv => by rw [hκpow 4 v hv, hw4])
   (fun v hv => by rw [hκ2pow 4 v hv, act_one_apply])
  have hκ2ne : κ ^ 2 ≠ 1 := fun h0 => by
   have h1 := hκpow 2 v₁ hv₁; rw [h0, hw2, act_one_apply, hneg] at h1
   exact hneinv v₁ hv₁1 h1.symm
  have hoκ : orderOf κ = 2 ^ (1 + 1) :=
   orderOf_eq_prime_pow (by rw [pow_one]; exact hκ2ne) (by
    rw [show 2 ^ (1 + 1) = 4 from rfl]
    exact hκ4)
  have hv₂ : act b (act e v₁) = (act e v₁)⁻¹ := hs1 v₁ hv₁
  have hv₂1 : act e v₁ ≠ 1 := fun h0 =>
   hv₁1 ((map_eq_one_iff (act e) (MulEquiv.injective _)).mp h0)
  obtain ⟨g, hg, hgv⟩ := ModCfg.exists_conj_pow_act_pow hcfg (hκ2 _ hv₂) (k := 3)
   (by rw [hoκ]; decide) (l := 1) (by decide)
  rw [pow_one] at hgv
  have hgb : g * b = b * g := by
   by_contra hgb
   obtain ⟨hg1, -, -, -⟩ :=
    exists_commuting_scalar_of_not_commute hcfg hx hb hbx hneg hidx hgb
   have h1 : act (g * κ * g⁻¹) (act g v₁) = act g (act (x ^ 2) v₁) := by
    rw [act_conj_apply, hκ1 v₁ hv₁]
   rw [hg, hκ2pow 3 _ (hg1 v₁ hv₁)] at h1
   have h2 : act (x ^ 2) v₁ = v₁ := ((MulEquiv.injective (act g)) h1).symm
   have h3 : act (x ^ 4) v₁ = v₁ := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, act_mul_apply, h2, h2]
   rw [hneg] at h3; exact hneinv v₁ hv₁1 h3
  have hg2 : ∀ v : V, act b v = v⁻¹ -> act g v = v := by
   obtain ⟨ψ', hψ'b, hψ'e, hψ'v⟩ := hcov (e * g * e) (hconj g hgb)
   have h1 : ∀ v : V, act b v = v⁻¹ -> act g v = act ψ' v := by
    intro v hv; have h2 : act (e * g * e) (act e v) = act ψ' (act e v) := hψ'v _ (hs2 v hv)
    rw [act_mul_apply, act_mul_apply, <- act_mul_apply act e e, hee, act_one_apply,
     <- act_mul_apply act ψ' e, hψ'e, act_mul_apply] at h2
    exact (MulEquiv.injective (act e)) h2
   have h3 : ψ' = 1 := hfree2 ψ' hψ'b hψ'e _ hv₂ hv₂1 (by rw [<- h1 _ hv₂, hgv])
   intro v hv; rw [h1 v hv, h3, act_one_apply]
  obtain ⟨ψg, hψgb, hψge, hψgv⟩ := hcov g hgb
  have hψginv : ∀ v : V, act b v = v -> act g⁻¹ v = act ψg⁻¹ v := fun v hv => by
   apply act_inv_apply_eq
   rw [hψgv _ (hpres _ (hinvb ψg hψgb) v hv), <- act_mul_apply, mul_inv_cancel, act_one_apply]
  have hinve : ∀ p : H, p * e = e * p -> p⁻¹ * e = e * p⁻¹ := fun p hp => by
   rw [eq_mul_inv_iff_mul_eq, mul_assoc, <- hp, inv_mul_cancel_left]
  have hmule : ∀ p q : H, p * e = e * p -> q * e = e * q -> p * q * e = e * (p * q) :=
   fun p q hp hq => by rw [mul_assoc, hq, <- mul_assoc, hp, mul_assoc]
  have hwpowb : ∀ n : ℕ, (x ^ 2 * b) ^ n * b = b * (x ^ 2 * b) ^ n := fun n =>
   (Commute.pow_left (show Commute (x ^ 2 * b) b from hwb) n).eq
  have hwpowe : ∀ n : ℕ, (x ^ 2 * b) ^ n * e = e * (x ^ 2 * b) ^ n := fun n =>
   (Commute.pow_left (show Commute (x ^ 2 * b) e from hwe) n).eq
  have hψgw : ψg * (x ^ 2 * b) * ψg⁻¹ = (x ^ 2 * b) ^ 3 := by
   have h1 : ((x ^ 2 * b) ^ 3)⁻¹ * (ψg * (x ^ 2 * b) * ψg⁻¹) = 1 := by
    refine hfaith _ (hmulb _ _ (hinvb _ (hwpowb 3)) (hmulb _ _ (hmulb _ _ hψgb hwb)
     (hinvb _ hψgb))) (hmule _ _ (hinve _ (hwpowe 3)) (hmule _ _ (hmule _ _ hψge hwe)
     (hinve _ hψge))) (fun v hv => ?_)
    have hu : act b (act ψg⁻¹ v) = act ψg⁻¹ v := hpres _ (hinvb ψg hψgb) v hv
    have h2 : act (g * κ * g⁻¹) v = act (ψg * (x ^ 2 * b) * ψg⁻¹) v := by
     rw [act_mul_apply, act_mul_apply, hψginv v hv, hκ1 _ hu, <- hwact _ hu,
      hψgv _ (hpres _ hwb _ hu), <- act_mul_apply, <- act_mul_apply]
    rw [act_mul_apply, <- h2, hg, hκpow 3 v hv]; exact act_inv_apply_eq rfl
   exact (inv_mul_eq_one.mp h1).symm
  have how : orderOf (x ^ 2 * b) = 2 ^ (1 + 1) :=
   orderOf_eq_prime_pow (by rw [pow_one, hw2]; exact hx4ne) (by
    rw [show 2 ^ (1 + 1) = 4 from rfl]
    exact hw4)
  have hwmem : x ^ 2 * b ∈
    Subgroup.centralizer ({b} : Set H) ⊓ Subgroup.centralizer ({e} : Set H) :=
   (hΨmem _).mpr ⟨hwb, hwe⟩
  have hidx2 : ((Subgroup.zpowers (x ^ 2 * b)).subgroupOf
    (Subgroup.centralizer ({b} : Set H) ⊓ Subgroup.centralizer ({e} : Set H))).index = 2 := by
   have h1 := ((Subgroup.zpowers (x ^ 2 * b)).subgroupOf
    (Subgroup.centralizer ({b} : Set H) ⊓ Subgroup.centralizer ({e} : Set H))).card_mul_index
   rw [hΨ8, Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (Subgroup.zpowers_le.mpr hwmem)).toEquiv, Nat.card_zpowers, how] at h1
   norm_num at h1; omega
  have hψgw' : ψg ∉ Subgroup.zpowers (x ^ 2 * b) := by
   intro hmem; obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hmem
   have hc : Commute ψg (x ^ 2 * b) := by
    rw [<- hi]; exact (Commute.refl _).zpow_left i
   have h1 : x ^ 2 * b = (x ^ 2 * b) ^ 3 := by rw [<- hψgw, hc.eq, mul_inv_cancel_right]
   have h2 : (x ^ 2 * b) ^ 2 = 1 := mul_left_cancel (a := x ^ 2 * b) (by
    rw [mul_one, <- pow_succ']
    exact h1.symm)
   rw [hw2] at h2; exact hx4ne h2
  intro ψ hψb hψe; by_cases hψw : ψ ∈ Subgroup.zpowers (x ^ 2 * b)
  ·rw [mem_zpowers_iff_mem_range_orderOf] at hψw
   obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hψw; have hi' : (x ^ 2 * b) ^ i = ψ := hi
   exact ⟨κ ^ i, hκpowb i, hκ2pow i, fun v hv => by rw [hκpow i v hv, hi']⟩
  ·have h1 : ψ * ψg⁻¹ ∈ Subgroup.zpowers (x ^ 2 * b) := by
    have h2 := Subgroup.mul_mem_iff_of_index_two hidx2 (a := ⟨ψ, (hΨmem ψ).mpr ⟨hψb, hψe⟩⟩)
     (b := ⟨ψg, (hΨmem ψg).mpr ⟨hψgb, hψge⟩⟩⁻¹)
    simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, inv_mem_iff] at h2
    exact h2.mpr ⟨fun h0 => absurd h0 hψw, fun h0 => absurd h0 hψgw'⟩
   rw [mem_zpowers_iff_mem_range_orderOf] at h1; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h1
   have hi' : (x ^ 2 * b) ^ i = ψ * ψg⁻¹ := hi
   refine ⟨κ ^ i * g, hmulb _ _ (hκpowb i) hgb, fun v hv => ?_, fun v hv => ?_⟩
   ·rw [act_mul_apply, hg2 v hv, hκ2pow i v hv]
   ·rw [act_mul_apply, hκpow i _ (hpres g hgb v hv), hψgv v hv, hi', <- act_mul_apply,
     inv_mul_cancel_right]
 obtain ⟨ψ, hψb, hψe, hψv⟩ := hcov h hh; obtain ⟨k₂, hk₂b, hk₂2, hk₂1⟩ := hcov2 ψ hψb hψe
 have hk₂invb : k₂⁻¹ * b = b * k₂⁻¹ := hinvb k₂ hk₂b
 refine ⟨h * k₂⁻¹, k₂, ?_, hk₂b, fun v hv => ?_, hk₂2, by rw [inv_mul_cancel_right]⟩
 ·rw [mul_assoc, hk₂invb, <- mul_assoc, hh, mul_assoc]
 ·have hv' : act b (act k₂⁻¹ v) = act k₂⁻¹ v := hpres _ hk₂invb v hv
  rw [act_mul_apply, hψv _ hv', <- hk₂1 _ hv', <- act_mul_apply, mul_inv_cancel, act_one_apply]
/-- **M8 for 2-groups.** -/
theorem false_of_modCfg_orderOf_eq_eight_of_isPGroup {H : Type} [Group H] [Finite H]
  [Group.IsSolvable H] {V : Type} [CommGroup V] [Finite V] {act : H →* MulAut V} {x : H}
  (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8) (h3 : ¬ 3 ∣ Nat.card H) : False := by
 have hP : IsPGroup 2 H := by
  refine IsPGroup.of_card (n := (Nat.card H).primeFactorsList.length)
   (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_)
  intro d hd hdvd; rcases (ModCfg.out hcfg).2.2.1 d hd hdvd with h | h
  ·exact h
  ·exact absurd (h ▸ hdvd) h3
 exact false_of_orderOf_eq_eight_of_not_three_dvd_of_fixed_point_free hcfg hx h3
  (fun b hb hbx hE hneg hidx h hh _ =>
   exists_mul_of_commute_of_isPGroup_two hcfg hx hP hb hbx hE hneg hidx h hh)
end M8Two

-- ===== NC =====

section NC
/-- **P0.** Let `H` be a rational `{2,3}`-group and `x` an element outside the commutator
subgroup with centraliser of order at most eight. If `x` lies in a normal 2-subgroup of `H`,
then `H` is a 2-group. -/
theorem isPGroup_two_of_mem_normal_two_subgroup {H : Type*} [Group H] [Finite H]
  (h23 : ∀ p : ℕ, p.Prime -> p ∣ Nat.card H -> p = 2 ∨ p = 3) (hr : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) {x : H}
  (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 8) (hx' : x ∉ commutator H)
  (M : Subgroup H) [M.Normal] (hM : IsPGroup 2 M) (hxM : x ∈ M) : IsPGroup 2 H := by
 classical
 let : Fintype H := Fintype.ofFinite H; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 suffices h3 : ¬ 3 ∣ Nat.card H by
  refine IsPGroup.of_card (n := (Nat.card H).primeFactorsList.length)
   (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_)
  intro d hd hdvd; rcases h23 d hd hdvd with h | h
  ·exact h
  ·exact absurd (h ▸ hdvd) h3
 intro h3; obtain ⟨N, hNdef⟩ : ∃ N : Subgroup H, N = M ⊓ commutator H := ⟨_, rfl⟩
 have hNn : N.Normal := by
  rw [hNdef]
  infer_instance
 have hNM : N ≤ M := by
  rw [hNdef]; exact inf_le_left
 have hxN : x ∉ N := fun h => hx' (by
  rw [hNdef] at h
  exact h.2)
 have hx1 : QuotientGroup.mk' N x ≠ 1 := fun e => hxN ((QuotientGroup.eq_one_iff x).mp e)
 -- the image of `x` is central
 have hxc : ∀ q : H ⧸ N, q * QuotientGroup.mk' N x = QuotientGroup.mk' N x * q := by
  intro q; obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N q; rw [<- map_mul, <- map_mul]
  apply QuotientGroup.eq.mpr; rw [hNdef]
  have e : (h * x)⁻¹ * (x * h) = x⁻¹ * h⁻¹ * x⁻¹⁻¹ * h⁻¹⁻¹ := by group
  refine ⟨?_, ?_⟩
  ·have e' : (h * x)⁻¹ * (x * h) = x⁻¹ * (h⁻¹ * x * h⁻¹⁻¹) := by group
   rw [e']; exact M.mul_mem (M.inv_mem hxM) (Subgroup.Normal.conj_mem inferInstance x hxM h⁻¹)
  ·have hm := Subgroup.commutator_mem_commutator (g₁ := x⁻¹) (g₂ := h⁻¹)
    (Subgroup.mem_top _) (Subgroup.mem_top _)
   rw [commutatorElement_def] at hm; rw [e]; exact hm
 have hcard8 : Nat.card (H ⧸ N) ≤ 8 := by
  have htop : Subgroup.centralizer ({QuotientGroup.mk' N x} : Set (H ⧸ N)) = ⊤ :=
   Subgroup.centralizer_eq_top_iff_subset.mpr
    (Set.singleton_subset_iff.mpr (Subgroup.mem_center_iff.mpr hxc))
  have h1 := (card_centralizer_quotient_le N x).trans hc; rwa [htop, Subgroup.card_top] at h1
 -- `3` divides the order of the quotient
 have h3q : 3 ∣ Nat.card (H ⧸ N) := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hM.to_le hNM)
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N; rw [hmul, hn] at h3
  exact (Nat.Coprime.pow_right n (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_right h3
 obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 3 h3q
 -- an involution in the central cyclic group generated by the image of `x`
 obtain ⟨a, ha⟩ : ∃ a : ℕ, orderOf (QuotientGroup.mk' N x) = 2 ^ a := by
  obtain ⟨k, hk⟩ := hM ⟨x, hxM⟩; have hk' : x ^ 2 ^ k = 1 := congrArg Subtype.val hk
  have hd : orderOf (QuotientGroup.mk' N x) ∣ 2 ^ k :=
   orderOf_dvd_of_pow_eq_one (by rw [<- map_pow, hk', map_one])
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd; exact ⟨a, ha⟩
 have ha1 : 1 ≤ a := by
  by_contra hcon; have a0 : a = 0 := by omega
  rw [a0, pow_zero] at ha; exact hx1 (orderOf_eq_one_iff.mp ha)
 obtain ⟨t, ht⟩ : ∃ t : H ⧸ N, t = QuotientGroup.mk' N x ^ 2 ^ (a - 1) := ⟨_, rfl⟩
 have ht2 : orderOf t = 2 := by
  refine orderOf_eq_prime ?_ ?_
  ·rw [ht, <- pow_mul, <- pow_succ, Nat.sub_add_cancel ha1, <- ha]
   exact pow_orderOf_eq_one _
  ·intro e
   rw [ht] at e; have hd := orderOf_dvd_of_pow_eq_one e; rw [ha] at hd
   have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hd
   omega
 have hyt : Commute y t := by
  rw [ht]; exact (show Commute y (QuotientGroup.mk' N x) from hxc y).pow_right _
 have ho : orderOf (y * t) = 3 * 2 := by
  rw [hyt.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hy, ht2]; decide), hy, ht2]
 have hdvd := orderOf_mul_totient_dvd_card_of_rational (isRational_quotient hr N) (y * t)
 rw [ho, show Nat.totient (3 * 2) = 2 by decide] at hdvd
 have hle := Nat.le_of_dvd Nat.card_pos hdvd; omega
/-- **NC4.** Let `x` be an element outside the commutator subgroup with centraliser of order at
most eight. Every normal subgroup containing `x` has index at most four. -/
theorem index_le_four_of_mem_normal {H : Type*} [Group H] [Finite H] {x : H}
  (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 8) (hx : x ∉ commutator H)
  (N : Subgroup H) [N.Normal] (hxN : x ∈ N) : N.index ≤ 4 := by
 -- the conjugates of `x` lie in one coset of `K = N ⊓ H'`
 have hmemK : ∀ g : H, g * x * g⁻¹ * x⁻¹ ∈ N ⊓ commutator H := by
  intro g; refine ⟨N.mul_mem (Subgroup.Normal.conj_mem inferInstance x hxN g) (N.inv_mem hxN), ?_⟩
  have hm := Subgroup.commutator_mem_commutator (g₁ := g) (g₂ := x)
   (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [commutatorElement_def] at hm; exact hm
 have hconj : ∀ a b : H, a⁻¹ * b ∈ Subgroup.centralizer ({x} : Set H) →
   a * x * a⁻¹ = b * x * b⁻¹ := by
  intro a b hab
  have hcm : (a⁻¹ * b) * x = x * (a⁻¹ * b) := Subgroup.mem_centralizer_singleton_iff.mp hab
  calc a * x * a⁻¹ = a * (x * (a⁻¹ * b)) * b⁻¹ := by group
   _ = a * ((a⁻¹ * b) * x) * b⁻¹ := by rw [hcm]
   _ = b * x * b⁻¹ := by group
 have hidx : (Subgroup.centralizer ({x} : Set H)).index ≤
   Nat.card (N ⊓ commutator H : Subgroup H) := by
  refine Nat.card_le_card_of_injective
   (Quotient.lift (fun g : H => (⟨g * x * g⁻¹ * x⁻¹, hmemK g⟩ : (N ⊓ commutator H : Subgroup H)))
    (fun a b hab => Subtype.ext
     (congrArg (fun t => t * x⁻¹) (hconj a b (QuotientGroup.leftRel_apply.mp hab))))) ?_
  rintro ⟨a⟩ ⟨b⟩ hab; have h1 : a * x * a⁻¹ * x⁻¹ = b * x * b⁻¹ * x⁻¹ := congrArg Subtype.val hab
  have h2 : a * x * a⁻¹ = b * x * b⁻¹ := mul_right_cancel h1; apply Quotient.sound
  apply QuotientGroup.leftRel_apply.mpr; apply Subgroup.mem_centralizer_singleton_iff.mpr
  calc a⁻¹ * b * x = a⁻¹ * (b * x * b⁻¹) * b := by group
   _ = a⁻¹ * (a * x * a⁻¹) * b := by rw [h2]
   _ = x * (a⁻¹ * b) := by group
 -- `K` is a proper subgroup of `N`
 have hKN : (N ⊓ commutator H : Subgroup H) ≤ N := inf_le_left
 have hK2 : Nat.card (N ⊓ commutator H : Subgroup H) * 2 ≤ Nat.card N := by
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hKN; have hpos : 0 < Nat.card N := Nat.card_pos
  have hm1 : m ≠ 1 := by
   intro e; rw [e, mul_one] at hm; have heq := Subgroup.eq_of_le_of_card_ge hKN hm.le
   have hxK : x ∈ (N ⊓ commutator H : Subgroup H) := by
    rw [heq]; exact hxN
   exact hx hxK.2
  have hm0 : m ≠ 0 := by
   intro e; rw [e, mul_zero] at hm; omega
  rw [hm]; exact Nat.mul_le_mul_left _ (by omega)
 have hH := (Subgroup.centralizer ({x} : Set H)).card_mul_index; have hN := N.card_mul_index
 have h1 : Nat.card H ≤ 8 * Nat.card (N ⊓ commutator H : Subgroup H) := by
  rw [<- hH]; exact Nat.mul_le_mul hc hidx
 have hpos : 0 < Nat.card N := Nat.card_pos
 have h2 : Nat.card N * N.index ≤ Nat.card N * 4 := by
  rw [hN]; omega
 exact Nat.le_of_mul_le_mul_left h2 hpos
end NC

-- ===== O1 =====

section O1
end O1

-- ===== Red =====

theorem isRational_of_surjective {G : Type*} [Group G] [Finite G] (hr : (∀ (r₉ : G) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)))
  {H : Type*} [Group H] (π : G →* H) (hπ : Function.Surjective π) : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)) := by
 intro q k hk; have hrq := isRational_quotient hr π.ker; obtain ⟨g, rfl⟩ := hπ q
 have ho : orderOf (QuotientGroup.mk' π.ker g) = orderOf (π g) :=
  (orderOf_injective (QuotientGroup.kerLift π) (QuotientGroup.kerLift_injective π)
   (QuotientGroup.mk' π.ker g)).symm
 have hc := hrq (QuotientGroup.mk' π.ker g) k (by rw [ho]; exact hk)
 have hc' := (QuotientGroup.kerLift π).map_isConj hc; rw [map_pow] at hc'; exact hc'
theorem card_centralizer_map_le {G : Type*} [Group G] [Finite G] {H : Type*} [Group H]
  (π : G →* H) (hπ : Function.Surjective π) (x : G) :
  Nat.card (Subgroup.centralizer ({π x} : Set H)) ≤
   Nat.card (Subgroup.centralizer ({x} : Set G)) := by
 let : Fintype G := Fintype.ofFinite G; refine le_trans ?_ (card_centralizer_quotient_le π.ker x)
 have hinj := QuotientGroup.kerLift_injective π
 have hmem : ∀ c : Subgroup.centralizer ({π x} : Set H), ∃ c' : G ⧸ π.ker,
   QuotientGroup.kerLift π c' = c ∧
    c' ∈ Subgroup.centralizer ({QuotientGroup.mk' π.ker x} : Set (G ⧸ π.ker)) := by
  intro c; obtain ⟨g, hg⟩ := hπ c; refine ⟨QuotientGroup.mk' π.ker g, hg, ?_⟩
  rw [Subgroup.mem_centralizer_singleton_iff]; apply hinj; rw [map_mul, map_mul]
  change π g * π x = π x * π g; rw [hg]; exact Subgroup.mem_centralizer_singleton_iff.mp c.2
 have hf : Function.Injective (fun c : Subgroup.centralizer ({π x} : Set H) =>
   (⟨(hmem c).choose, (hmem c).choose_spec.2⟩ :
    Subgroup.centralizer ({QuotientGroup.mk' π.ker x} : Set (G ⧸ π.ker)))) := by
  intro c d hcd; have h1 : (hmem c).choose = (hmem d).choose := congrArg Subtype.val hcd
  apply Subtype.ext; rw [<- (hmem c).choose_spec.1, <- (hmem d).choose_spec.1, h1]
 exact Nat.card_le_card_of_injective _ hf
/-- **The configuration, rebuilt from the hypotheses of the two steps.** Let `x` have a
centraliser of order `8` in the ah-group `G` and let `π : G → H` be surjective onto a
`{2,3}`-group `H` that acts faithfully on an abelian group `V` of exponent five such that `π x`
is nontrivial and fixes no nontrivial vector and the vector clause holds. Then `(H, V, π x)` is a
module configuration. -/
theorem modCfg_of_surjective {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]
  (h : HasDistinctConjClassSizes G)
  (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) (h3600 : 3600 ∣ Nat.card G) (x : G)
  (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 8)
  (H : Type) [Group H] [Finite H] (π : G →* H) (hπ : Function.Surjective π)
  (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card H -> p = 2 ∨ p = 3)
  (V : Type) [CommGroup V] [Finite V] (act : H →* MulAut V) (hinj : Function.Injective act)
  (h5 : ∀ v : V, v ^ 5 = 1) (hfpf : ∀ v : V, act (π x) v = v -> v = 1)
  (hRAT : ∀ (h : H) (v : V), act h v = v -> ∀ k : ℕ, k.Coprime (orderOf h) -> ∀ l : ℕ,
   l.Coprime 5 -> ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l)
  (hx1 : π x ≠ 1) : Cfg.1 H V act (π x) := by
 have h16 : 16 ∣ Nat.card G := Dvd.dvd.trans (by norm_num) h3600
 have hx8 : x ^ 8 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hc ▸ orderOf_dvd_card_centralizer x)
 have hnt : Nontrivial V := by
  by_contra hn; have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hn; apply hx1
  apply hinj; apply MulEquiv.ext; intro v; exact Subsingleton.elim _ _
 exact ModCfg.intro ⟨hinj, isRational_of_surjective (isRational_of_ah h) π hπ, hprimes, h5, hnt, hx1,
  by rw [<- map_pow, hx8, map_one], hfpf, hc ▸ card_centralizer_map_le π hπ x, hRAT,
  fun Q' _ φ hφ q₁ q₂ q₃ h₁ h₂ h₃ c₁ c₂ c₃ n₁₂ n₁₃ n₂₃ =>
   false_of_three_self_centralizing_order_four h hs h16 (φ.comp π) (hφ.comp hπ)
    h₁ h₂ h₃ c₁ c₂ c₃ n₁₂ n₁₃ n₂₃,
  fun Q' _ φ hφ => card_orderOf_dvd_four_lt h hs h16 (φ.comp π) (hφ.comp hπ)⟩
theorem isPGroup_two_of_not_three_dvd {H : Type*} [Group H] [Finite H]
  (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card H -> p = 2 ∨ p = 3) (h3 : ¬ 3 ∣ Nat.card H) :
  IsPGroup 2 H := by
 refine IsPGroup.of_card (n := (Nat.card H).primeFactorsList.length)
  (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_)
 intro d hd hdvd; rcases hprimes d hd hdvd with h | h
 ·exact h
 ·exact absurd (h ▸ hdvd) h3
/-- **M8 for 2-groups.** No module configuration with `H` a 2-group and `x` of order eight. -/
theorem false_of_modCfg_orderOf_eq_eight_of_isPGroup_two {H : Type} [Group H] [Finite H]
  {V : Type} [CommGroup V] [Finite V] {act : H →* MulAut V} {x : H}
  (hcfg : Cfg.1 H V act x) (hH : IsPGroup 2 H) (hx : orderOf x = 8) : False := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have hnil : Group.IsNilpotent H := hH.isNilpotent
 have hsol : Group.IsSolvable H := inferInstance
 refine false_of_modCfg_orderOf_eq_eight_of_isPGroup hcfg hx (fun h3 => ?_)
 obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 h3; obtain ⟨k, hk⟩ := hH g
 have hd : 3 ∣ 2 ^ k := hg ▸ orderOf_dvd_of_pow_eq_one hk
 exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd) (by norm_num)
theorem exists_pow_eq_of_mem_zpowers' {Q : Type*} [Group Q] [Finite Q] {q x : Q}
  (hx : x ∈ Subgroup.zpowers q) : ∃ k : ℕ, k < orderOf q ∧ q ^ k = x :=
 exists_pow_lt_orderOf_of_mem_zpowers (orderOf_pos q) hx
theorem false_of_root_of_mem_centralizer_orderOf_eq_eight {H : Type*} [Group H] [Finite H] {x : H}
  (hroot : ∀ (q : H) (k : ℕ), IsConj (q ^ k) x -> IsConj q x) (hx : orderOf x = 4)
  (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 8) {q : H}
  (hq : q ∈ Subgroup.centralizer ({x} : Set H)) (hq8 : orderOf q = 8) : False := by
 have heq : Subgroup.zpowers q = Subgroup.centralizer ({x} : Set H) :=
  Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hq)
   (by rw [Nat.card_zpowers, hq8, hc])
 have hxq : x ∈ Subgroup.zpowers q := by
  rw [heq]; exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
 obtain ⟨k, hk, hkx⟩ := exists_pow_eq_of_mem_zpowers' hxq; rw [hq8] at hk
 have ho : 8 / Nat.gcd 8 k = 4 := by
  have h1 := hx; rw [<- hkx, orderOf_pow, hq8] at h1; exact h1
 have key : ∀ k < 8, 8 / Nat.gcd 8 k = 4 -> k = 2 ∨ k = 6 := by decide
 have hsq (r : H) (hr : r ^ 2 = x) (hor : orderOf r = 8) : False := by
  have hconj : IsConj r x := by
   refine hroot r 2 ?_; rw [hr]
  obtain ⟨u, hu⟩ := hconj; have he : orderOf r = orderOf x := SemiconjBy.orderOf_eq _ hu; omega
 rcases key k hk ho with rfl | rfl
 ·exact hsq q hkx hq8
 ·refine hsq (q ^ 3) (by rw [<- pow_mul]; exact hkx) ?_
  rw [orderOf_pow, hq8]; decide
theorem exists_involution_mem_centralizer_not_mem_zpowers' {H : Type*} [Group H] [Finite H]
  {x : H} (hx : orderOf x = 4) (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 8)
  (hno : ∀ q ∈ Subgroup.centralizer ({x} : Set H), orderOf q ≠ 8) :
  ∃ s ∈ Subgroup.centralizer ({x} : Set H), s ∉ Subgroup.zpowers x ∧ s ^ 2 = 1 := by
 have hxC : x ∈ Subgroup.centralizer ({x} : Set H) :=
  Subgroup.mem_centralizer_singleton_iff.mpr rfl
 obtain ⟨c, hcC, hcx⟩ : ∃ c ∈ Subgroup.centralizer ({x} : Set H), c ∉ Subgroup.zpowers x := by
  by_contra hall
  have hCle : Subgroup.centralizer ({x} : Set H) ≤ Subgroup.zpowers x :=
   fun c hcC => by_contra fun hn => hall ⟨c, hcC, hn⟩
  have hle := Subgroup.card_le_of_le hCle; rw [Nat.card_zpowers, hx, hc] at hle; omega
 have hcomm : Commute c x := Subgroup.mem_centralizer_singleton_iff.mp hcC
 have hc1 : c ≠ 1 := fun e => hcx (e ▸ Subgroup.one_mem _)
 have hod : orderOf c ∣ 8 := by
  have hd := orderOf_dvd_natCard (⟨c, hcC⟩ : Subgroup.centralizer ({x} : Set H))
  rwa [Subgroup.orderOf_mk, hc] at hd
 have key : ∀ m ≤ 8, m ∣ 8 -> m ≠ 1 -> m ≠ 8 -> m = 2 ∨ m = 4 := by decide
 rcases key _ (Nat.le_of_dvd (by norm_num) hod) hod (fun e => hc1 (orderOf_eq_one_iff.mp e))
  (hno c hcC) with h2 | h4
 ·exact ⟨c, hcC, hcx, by rw [<- h2]; exact pow_orderOf_eq_one c⟩
 ·have hidx : (Subgroup.zpowers
    (⟨x, hxC⟩ : Subgroup.centralizer ({x} : Set H))).index = 2 := by
   have e := (Subgroup.zpowers (⟨x, hxC⟩ : Subgroup.centralizer ({x} : Set H))).card_mul_index
   rw [Nat.card_zpowers, Subgroup.orderOf_mk, hx, hc] at e; omega
  have hsq : c ^ 2 ∈ Subgroup.zpowers x := by
   obtain ⟨i, hi⟩ := Subgroup.sq_mem_of_index_two hidx
    (⟨c, hcC⟩ : Subgroup.centralizer ({x} : Set H))
   exact ⟨i, by simpa using congrArg Subtype.val hi⟩
  obtain ⟨k, hk, hkx⟩ := exists_pow_eq_of_mem_zpowers' hsq; rw [hx] at hk
  have ho : 4 / Nat.gcd 4 k = 2 := by
   have h1 : orderOf (c ^ 2) = 2 := by
    rw [orderOf_pow, h4]; decide
   rw [<- hkx, orderOf_pow, hx] at h1; exact h1
  have key2 : ∀ k < 4, 4 / Nat.gcd 4 k = 2 -> k = 2 := by decide
  have hk2 := key2 k hk ho; subst hk2
  refine ⟨c * x⁻¹, Subgroup.mul_mem _ hcC (Subgroup.inv_mem _ hxC), ?_, ?_⟩
  ·intro hm
   apply hcx; have hmul := (Subgroup.zpowers x).mul_mem hm (Subgroup.mem_zpowers x)
   rwa [inv_mul_cancel_right] at hmul
  ·rw [hcomm.inv_right.mul_pow, <- hkx, inv_pow, mul_inv_cancel]
/-- **M8 with `3` dividing the order.** Let `x` have a centraliser of order `8` in a minimal
counterexample `G`, and let `π : G → H` be surjective onto a `{2,3}`-group `H` acting faithfully
and irreducibly on an abelian group `V` of exponent five, with the vector clause, such that `π x`
fixes no nontrivial vector and has order eight. Then `3` does not divide the order of `H`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
    ConjugacyClassSizes.HasDistinctConjClassSizes (G := G) →
    (∀ (K : Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
      Nat.card K < Nat.card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G := K) →
      Nonempty (K ≃* Equiv.Perm (Fin 3))) →
    (∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) → 3600 ∣ Nat.card G →
    ∀ x : G, Nat.card (Subgroup.centralizer ({x} : Set G)) = 8 →
    ∀ (H : Type) [Group H] [Finite H] (π : G →* H), Function.Surjective π →
      (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3) →
    ∀ (V : Type) [CommGroup V] [Finite V] (act : H →* MulAut V), Function.Injective act →
      (∀ v : V, v ^ 5 = 1) → (∀ v : V, act (π x) v = v → v = 1) →
      (∀ (h : H) (v : V), act h v = v → ∀ k : ℕ, k.Coprime (orderOf h) → ∀ l : ℕ, l.Coprime 5 →
        ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l) →
      (∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W → act h w ∈ W) → W = ⊥ ∨ W = ⊤) →
      orderOf (π x) = 8 → ¬ 3 ∣ Nat.card H

/-- **M4 with `3` dividing the order.** The same situation with `π x` of order four whose
centraliser has order eight and contains an involution `s` outside `⟨π x⟩`. Then `3` does not
divide the order of `H`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
    ConjugacyClassSizes.HasDistinctConjClassSizes (G := G) →
    (∀ (K : Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
      Nat.card K < Nat.card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G := K) →
      Nonempty (K ≃* Equiv.Perm (Fin 3))) →
    (∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) → 3600 ∣ Nat.card G →
    ∀ x : G, Nat.card (Subgroup.centralizer ({x} : Set G)) = 8 →
    ∀ (H : Type) [Group H] [Finite H] (π : G →* H), Function.Surjective π →
      (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3) →
    ∀ (V : Type) [CommGroup V] [Finite V] (act : H →* MulAut V), Function.Injective act →
      (∀ v : V, v ^ 5 = 1) → (∀ v : V, act (π x) v = v → v = 1) →
      (∀ (h : H) (v : V), act h v = v → ∀ k : ℕ, k.Coprime (orderOf h) → ∀ l : ℕ, l.Coprime 5 →
        ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l) →
      (∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W → act h w ∈ W) → W = ⊥ ∨ W = ⊤) →
      orderOf (π x) = 4 → Nat.card (Subgroup.centralizer ({π x} : Set H)) = 8 →
      ∀ s : H, s ∈ Subgroup.centralizer ({π x} : Set H) → s ∉ Subgroup.zpowers (π x) →
        s ^ 2 = 1 → ¬ 3 ∣ Nat.card H

/-- Predicates with the defining equivalences of `Cfg` exist: the configurations themselves. Use it as
`obtain ⟨C, hC⟩ := cfg_exists; have : Fact _ := ⟨hC⟩` and pass `(Cfg := C)` to the first lemma. -/
theorem cfg_exists : ∃ C : ((H : Type) → [Group H] → (V : Type) → [CommGroup V] → (H →* MulAut V) → H → Prop) × ((H : Type) → [Group H] → (V : Type) → [CommGroup V] → (H →* MulAut V) → H → H → Prop) × ((H : Type) → [Group H] → (V : Type) → [CommGroup V] → (H →* MulAut V) → H → H → Prop),
    (∀ (H : Type) [Group H] (V : Type) [CommGroup V] (act : H →* MulAut V) (x : H),
      C.1 H V act x ↔ (Function.Injective act ∧ (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) → IsConj r₉ (r₉ ^ k₉)) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3) ∧
      (∀ v : V, v ^ 5 = 1) ∧ Nontrivial V ∧
      x ≠ 1 ∧ x ^ 8 = 1 ∧ (∀ v : V, act x v = v → v = 1) ∧
      Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 8 ∧
      (∀ (h : H) (v : V), act h v = v → ∀ k : ℕ, k.Coprime (orderOf h) → ∀ l : ℕ, l.Coprime 5 →
      ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l) ∧
      (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f → ∀ q₁ q₂ q₃ : Q,
      orderOf q₁ = 4 → orderOf q₂ = 4 → orderOf q₃ = 4 →
      Nat.card (Subgroup.centralizer ({q₁} : Set Q)) = 4 →
      Nat.card (Subgroup.centralizer ({q₂} : Set Q)) = 4 →
      Nat.card (Subgroup.centralizer ({q₃} : Set Q)) = 4 →
      ¬ IsConj q₁ q₂ → ¬ IsConj q₁ q₃ → ¬ IsConj q₂ q₃ → False) ∧
      (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f →
      16 * Nat.card {q : Q // 4 ∣ orderOf q} < 11 * Nat.card Q))) ∧
    (∀ (H : Type) [Group H] (V : Type) [CommGroup V] (act : H →* MulAut V) (x s : H),
      C.2.1 H V act x s ↔ (C.1 H V act x ∧ orderOf x = 4 ∧ Nat.card (Subgroup.centralizer ({x} : Set H)) = 8 ∧ s ∈ Subgroup.centralizer ({x} : Set H) ∧ s ∉ Subgroup.zpowers x ∧ s ^ 2 = 1)) ∧
    (∀ (H : Type) [Group H] (V : Type) [CommGroup V] (act : H →* MulAut V) (x s : H),
      C.2.2 H V act x s ↔ (C.2.1 H V act x s ∧ IsPGroup 2 H ∧ (∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W → act h w ∈ W) → W = ⊥ ∨ W = ⊤))) :=
  ⟨⟨fun (H : Type) [Group H] (V : Type) [CommGroup V] (act : H →* MulAut V) (x : H) => Function.Injective act ∧ (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) → IsConj r₉ (r₉ ^ k₉)) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3) ∧
      (∀ v : V, v ^ 5 = 1) ∧ Nontrivial V ∧
      x ≠ 1 ∧ x ^ 8 = 1 ∧ (∀ v : V, act x v = v → v = 1) ∧
      Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 8 ∧
      (∀ (h : H) (v : V), act h v = v → ∀ k : ℕ, k.Coprime (orderOf h) → ∀ l : ℕ, l.Coprime 5 →
      ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l) ∧
      (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f → ∀ q₁ q₂ q₃ : Q,
      orderOf q₁ = 4 → orderOf q₂ = 4 → orderOf q₃ = 4 →
      Nat.card (Subgroup.centralizer ({q₁} : Set Q)) = 4 →
      Nat.card (Subgroup.centralizer ({q₂} : Set Q)) = 4 →
      Nat.card (Subgroup.centralizer ({q₃} : Set Q)) = 4 →
      ¬ IsConj q₁ q₂ → ¬ IsConj q₁ q₃ → ¬ IsConj q₂ q₃ → False) ∧
      (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f →
      16 * Nat.card {q : Q // 4 ∣ orderOf q} < 11 * Nat.card Q),
    fun (H : Type) [Group H] (V : Type) [CommGroup V] (act : H →* MulAut V) (x s : H) => (Function.Injective act ∧ (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) → IsConj r₉ (r₉ ^ k₉)) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3) ∧
      (∀ v : V, v ^ 5 = 1) ∧ Nontrivial V ∧
      x ≠ 1 ∧ x ^ 8 = 1 ∧ (∀ v : V, act x v = v → v = 1) ∧
      Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 8 ∧
      (∀ (h : H) (v : V), act h v = v → ∀ k : ℕ, k.Coprime (orderOf h) → ∀ l : ℕ, l.Coprime 5 →
      ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l) ∧
      (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f → ∀ q₁ q₂ q₃ : Q,
      orderOf q₁ = 4 → orderOf q₂ = 4 → orderOf q₃ = 4 →
      Nat.card (Subgroup.centralizer ({q₁} : Set Q)) = 4 →
      Nat.card (Subgroup.centralizer ({q₂} : Set Q)) = 4 →
      Nat.card (Subgroup.centralizer ({q₃} : Set Q)) = 4 →
      ¬ IsConj q₁ q₂ → ¬ IsConj q₁ q₃ → ¬ IsConj q₂ q₃ → False) ∧
      (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f →
      16 * Nat.card {q : Q // 4 ∣ orderOf q} < 11 * Nat.card Q)) ∧ orderOf x = 4 ∧ Nat.card (Subgroup.centralizer ({x} : Set H)) = 8 ∧ s ∈ Subgroup.centralizer ({x} : Set H) ∧ s ∉ Subgroup.zpowers x ∧ s ^ 2 = 1,
    fun (H : Type) [Group H] (V : Type) [CommGroup V] (act : H →* MulAut V) (x s : H) => ((Function.Injective act ∧ (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) → IsConj r₉ (r₉ ^ k₉)) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3) ∧
      (∀ v : V, v ^ 5 = 1) ∧ Nontrivial V ∧
      x ≠ 1 ∧ x ^ 8 = 1 ∧ (∀ v : V, act x v = v → v = 1) ∧
      Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 8 ∧
      (∀ (h : H) (v : V), act h v = v → ∀ k : ℕ, k.Coprime (orderOf h) → ∀ l : ℕ, l.Coprime 5 →
      ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l) ∧
      (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f → ∀ q₁ q₂ q₃ : Q,
      orderOf q₁ = 4 → orderOf q₂ = 4 → orderOf q₃ = 4 →
      Nat.card (Subgroup.centralizer ({q₁} : Set Q)) = 4 →
      Nat.card (Subgroup.centralizer ({q₂} : Set Q)) = 4 →
      Nat.card (Subgroup.centralizer ({q₃} : Set Q)) = 4 →
      ¬ IsConj q₁ q₂ → ¬ IsConj q₁ q₃ → ¬ IsConj q₂ q₃ → False) ∧
      (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f →
      16 * Nat.card {q : Q // 4 ∣ orderOf q} < 11 * Nat.card Q)) ∧ orderOf x = 4 ∧ Nat.card (Subgroup.centralizer ({x} : Set H)) = 8 ∧ s ∈ Subgroup.centralizer ({x} : Set H) ∧ s ∉ Subgroup.zpowers x ∧ s ^ 2 = 1) ∧ IsPGroup 2 H ∧ (∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W → act h w ∈ W) → W = ⊥ ∨ W = ⊤)⟩,
    fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem main : H1 → H2 → OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.H3 := by
  intro h1 h2 G _ _ _ _ h ih hs h3600 x hc
  obtain ⟨C₀, hC₀⟩ := cfg_exists
  have : Fact _ := ⟨hC₀⟩
  have h16 : 16 ∣ Nat.card G := Dvd.dvd.trans (by norm_num) h3600
  obtain ⟨H₀, _, _, _, V₀, _, _, act₀, π₀, hπ₀, hcfg₀⟩ := exists_modCfg_surjective (Cfg := C₀) h hs h3600 hc
  obtain ⟨H, _, _, _, V, _, _, act, f, hf, hcfg, hirr⟩ :=
    exists_modCfg_irreducible_surjective hcfg₀
  have hπ : Function.Surjective (f.comp π₀) := hf.comp hπ₀
  have hM := hcfg
  obtain ⟨hinj, -, hprimes, h5, -, hy1, hy8, hfpf, -, hRAT, -, -⟩ := ModCfg.out hM
  have hod : orderOf (f (π₀ x)) ∣ 8 := orderOf_dvd_of_pow_eq_one hy8
  have key : ∀ m ≤ 8, m ∣ 8 → m ≠ 1 → m = 2 ∨ m = 4 ∨ m = 8 := by decide
  rcases key _ (Nat.le_of_dvd (by norm_num) hod) hod (fun e => hy1 (orderOf_eq_one_iff.mp e))
    with o2 | o4 | o8
  · exact not_modCfg_of_orderOf_eq_two hcfg o2
  · have hd := orderOf_dvd_card_centralizer (f (π₀ x))
    rw [o4] at hd
    have hpos : 0 < Nat.card (Subgroup.centralizer ({f (π₀ x)} : Set H)) := Nat.card_pos
    have hc48 : Nat.card (Subgroup.centralizer ({f (π₀ x)} : Set H)) = 4 ∨
        Nat.card (Subgroup.centralizer ({f (π₀ x)} : Set H)) = 8 := by
      have hcle := card_centralizer_map_le (f.comp π₀) hπ x
      rw [hc] at hcle
      obtain ⟨m, hm⟩ := hd
      have hcle' : Nat.card (Subgroup.centralizer ({f (π₀ x)} : Set H)) ≤ 8 := hcle
      omega
    rcases hc48 with hc4 | hc8
    · exact not_modCfg_of_orderOf_eq_four_of_card_centralizer_eq_four hcfg o4 hc4
    · by_cases hex : ∃ q ∈ Subgroup.centralizer ({f (π₀ x)} : Set H), orderOf q = 8
      · obtain ⟨q, hq, hq8⟩ := hex
        exact false_of_root_of_mem_centralizer_orderOf_eq_eight
          (fun q k hqk => isConj_of_pow_isConj_map h h16 hc (f.comp π₀) hπ hc8 q k hqk)
          o4 hc8 hq hq8
      · obtain ⟨s, hsC, hsx, hs2⟩ := exists_involution_mem_centralizer_not_mem_zpowers' o4 hc8
          (fun q hq e => hex ⟨q, hq, e⟩)
        have h3 : ¬ 3 ∣ Nat.card H := h2 G h ih hs h3600 x hc H (f.comp π₀) hπ hprimes V act
          hinj h5 hfpf hRAT hirr o4 hc8 s hsC hsx hs2
        exact false_of_modCfg_two_group_of_irreducible hcfg
          (isPGroup_two_of_not_three_dvd hprimes h3) hirr o4 hc8 s hsC hsx hs2
  · have h3 : ¬ 3 ∣ Nat.card H := h1 G h ih hs h3600 x hc H (f.comp π₀) hπ hprimes V act hinj
      h5 hfpf hRAT hirr o8
    exact false_of_modCfg_orderOf_eq_eight_of_isPGroup hcfg o8 h3

end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R1
