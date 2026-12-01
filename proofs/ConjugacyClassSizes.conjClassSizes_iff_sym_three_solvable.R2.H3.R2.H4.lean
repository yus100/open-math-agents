import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2

/-!
# Step `H4` of the reduction `R2.H3.R2`

We prove `OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.H4`. Parts, in order: Prelude, FlatDefs, MC, Counting, BR, Cfg, NC, CaseQ, Mod, ModTools, QR, Block, M8, PG, O8a, O8b, O8f, O8s, O8s2, O8s3, FlatStep4.

The file continues the module of `R2.H3.R2` in its namespace: the lemmas on module configurations are stated
for the predicate variable `Cfg` (components `Cfg.1`, `Cfg.2.1`, `Cfg.2.2`) with the instance `Cfg_def`, as
there.

Reuse: `centralizer_fitting_le_of_two_three_five`, `centralizer_fitting_le_of_three_eq_bot` are adapted from
proofs/ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H2.lean (#67224). Each such block is
marked below.
-/

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2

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
end Rationality

section GroupTools
-- adapted from proofs/ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H2.lean (#67224)
theorem centralizer_fitting_le_of_two_three_five {G : Type*} [Group G] [Finite G]
  [Group.IsSolvable G]
  (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card G -> p = 2 ∨ p = 3 ∨ p = 5)
  (hO2 : (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup G) = ⊥) :
  Subgroup.centralizer (((sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup G) ⊔ (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 5 N₉} : Subgroup G) : Subgroup G) : Set G) ≤
   (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup G) ⊔ (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 5 N₉} : Subgroup G) := by
 classical
 let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; let : Fact (Nat.Prime 5) := ⟨by decide⟩
 let U := (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup G)
 let V := (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 5 N₉} : Subgroup G)
 have : U.Normal := normalPCore_normal 3; have : V.Normal := normalPCore_normal 5; let F := U ⊔ V
 have : F.Normal := normal_sup_of_normal U V; let C := Subgroup.centralizer (F : Set G)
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
  rcases hprimes p hp hpG with rfl | rfl | rfl
  ·have hle := le_normalPCore hSGn hSGp
   rw [hO2] at hle; exact le_trans hle bot_le
  ·exact (le_normalPCore hSGn hSGp).trans le_sup_left
  ·exact (le_normalPCore hSGn hSGp).trans le_sup_right
 have hD_leF : D ≤ F := by
  intro d hd; obtain ⟨⟨r, s⟩, hrs⟩ := hS.2 ⟨d, hd⟩
  have hval : r.1.1 * s.1.1 = d := congrArg Subtype.val hrs; rw [<- hval]
  exact F.mul_mem r.2.1 (hSG_leF ⟨s.1, s.2, rfl⟩)
 apply hPbar_ne; rw [<- hDmap, eq_bot_iff]; rintro _ ⟨d, hd, rfl⟩
 exact (QuotientGroup.eq_one_iff d).mpr (hD_leF hd)
end GroupTools

-- ===== Mod =====

section ModActionTools
variable {H V : Type*} [Group H] [CommGroup V]

end ModActionTools

section ModGroupTools
end ModGroupTools

section ModStabilizer
variable {H V : Type*} [Group H] [CommGroup V]

end ModStabilizer

-- ===== PG =====

universe u
section TG0
end TG0

section PGroups
variable {H : Type*} [Group H] [Finite H]

end PGroups

-- ===== O8a =====

section O8a
structure GCfg (H : Type) [Group H] (x : H) : Prop where
 rat : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))
 primes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card H -> p = 2 ∨ p = 3
 cent : Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 8
 comm : ∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f -> f x ≠ 1 →
  f x ∉ commutator Q
theorem GCfg.quotient {H : Type} [Group H] [Finite H] {x : H} (h : GCfg H x) (N : Subgroup H)
  [N.Normal] : GCfg (H ⧸ N) (QuotientGroup.mk' N x) := by
 classical
 let : Fintype H := Fintype.ofFinite H
 exact ⟨isRational_quotient h.rat N,
  fun p hp hd => h.primes p hp (hd.trans (Subgroup.card_quotient_dvd_card N)),
  (card_centralizer_quotient_le N x).trans h.cent,
  fun Q _ f hf hne => h.comm Q (f.comp (QuotientGroup.mk' N))
   (hf.comp (QuotientGroup.mk'_surjective N)) hne⟩
theorem GCfg.centralizer_eq_zpowers {H : Type} [Group H] [Finite H] {x : H} (h : GCfg H x)
  (hx : orderOf x = 8) : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x :=
 (Subgroup.eq_of_le_of_card_ge
  (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  (by rw [Nat.card_zpowers, hx]; exact h.cent)).symm
theorem sq_conj {G : Type*} [Group G] (g e : G) :
  g ^ 2 * e * (g ^ 2)⁻¹ = g * (g * e * g⁻¹) * g⁻¹ := by
 rw [pow_two, mul_inv_rev]; simp only [mul_assoc]
theorem eq_one_or_eq_pow_four_of_mem_zpowers {H : Type*} [Group H] {x w : H} (hx : orderOf x = 8)
  (hw : w ∈ Subgroup.zpowers x) (hw2 : w ^ 2 = 1) : w = 1 ∨ w = x ^ 4 := by
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hfin : IsOfFinOrder x := orderOf_pos_iff.mp (by rw [hx]; norm_num)
 obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hfin.mem_powers_iff_mem_zpowers.mpr hw)
 rw [<- pow_mul] at hw2; have h8 := orderOf_dvd_of_pow_eq_one hw2; rw [hx] at h8
 obtain ⟨m, hm⟩ : 4 ∣ n := by omega
 rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
 ·left
  rw [hm, hk, show 4 * (k + k) = 8 * k by ring, pow_mul, hx8, one_pow]
 ·right
  rw [hm, hk, show 4 * (2 * k + 1) = 8 * k + 4 by ring, pow_add, pow_mul, hx8, one_pow, one_mul]
end O8a

-- ===== O8b =====

section O8b
structure O8Cfg (H : Type) [Group H] (x a : H) : Prop where
 gc : GCfg H x
 ord : orderOf x = 8
 central : ∀ g : H, g * x ^ 4 = x ^ 4 * g
 core : (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H) = ⊥
 sq : a ^ 2 = 1
 conj : a * x * a⁻¹ = x ^ 5
-- adapted from proofs/ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H2.lean (#67224)
theorem centralizer_fitting_le_of_three_eq_bot {G : Type*} [Group G] [Finite G]
  [Group.IsSolvable G]
  (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card G -> p = 2 ∨ p = 3 ∨ p = 5)
  (hO3 : (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup G) = ⊥) :
  Subgroup.centralizer (((sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup G) ⊔ (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 5 N₉} : Subgroup G) : Subgroup G) : Set G) ≤
   (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup G) ⊔ (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 5 N₉} : Subgroup G) := by
 classical
 let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; let : Fact (Nat.Prime 5) := ⟨by decide⟩
 let U := (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup G)
 let V := (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 5 N₉} : Subgroup G)
 have : U.Normal := normalPCore_normal 2; have : V.Normal := normalPCore_normal 5; let F := U ⊔ V
 have : F.Normal := normal_sup_of_normal U V; let C := Subgroup.centralizer (F : Set G)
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
  rcases hprimes p hp hpG with rfl | rfl | rfl
  ·exact (le_normalPCore hSGn hSGp).trans le_sup_left
  ·have hle := le_normalPCore hSGn hSGp
   rw [hO3] at hle; exact le_trans hle bot_le
  ·exact (le_normalPCore hSGn hSGp).trans le_sup_right
 have hD_leF : D ≤ F := by
  intro d hd; obtain ⟨⟨r, s⟩, hrs⟩ := hS.2 ⟨d, hd⟩
  have hval : r.1.1 * s.1.1 = d := congrArg Subtype.val hrs; rw [<- hval]
  exact F.mul_mem r.2.1 (hSG_leF ⟨s.1, s.2, rfl⟩)
 apply hPbar_ne; rw [<- hDmap, eq_bot_iff]; rintro _ ⟨d, hd, rfl⟩
 exact (QuotientGroup.eq_one_iff d).mpr (hD_leF hd)
variable {H : Type} [Group H] {x a : H}

theorem O8Cfg.pow_eight (hc : O8Cfg H x a) : x ^ 8 = 1 := hc.ord ▸ pow_orderOf_eq_one x
theorem O8Cfg.x_ne_one (hc : O8Cfg H x a) : x ≠ 1 := fun e => by
 have h := hc.ord; rw [e, orderOf_one] at h; omega
theorem O8Cfg.t_mul_t (hc : O8Cfg H x a) : x ^ 4 * x ^ 4 = 1 := by
 rw [<- pow_add]; exact hc.pow_eight
theorem O8Cfg.t_ne_one (hc : O8Cfg H x a) : x ^ 4 ≠ 1 := fun e => by
 have hd := orderOf_dvd_of_pow_eq_one e; rw [hc.ord] at hd; omega
theorem O8Cfg.a_inv (hc : O8Cfg H x a) : a⁻¹ = a :=
 inv_eq_of_mul_eq_one_left (by rw [<- pow_two]; exact hc.sq)
theorem O8Cfg.a_ne_t (hc : O8Cfg H x a) : a ≠ x ^ 4 := fun e => by
 have h := hc.conj; rw [e, (Commute.pow_left (Commute.refl x) 4).eq, mul_inv_cancel_right] at h
 have h4 : x ^ 4 * x = 1 * x := by rw [<- pow_succ, one_mul, <- h]
 exact hc.t_ne_one (mul_right_cancel h4)
theorem exists_subgroup_union_coset {G : Type*} [Group G] (R : Subgroup G) {z : G}
    (hzz : z * z = 1) (hR : ∀ r ∈ R, z * r * z⁻¹ ∈ R) :
    ∃ N : Subgroup G, ∀ g : G, g ∈ N ↔ g ∈ R ∨ z * g ∈ R := by
  have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_left hzz
  refine ⟨{ carrier := {g | g ∈ R ∨ z * g ∈ R}
            one_mem' := Or.inl R.one_mem
            mul_mem' := ?_
            inv_mem' := ?_ }, fun g => Iff.rfl⟩
  · rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (R.mul_mem ha hb)
    · right
      have e : z * (a * b) = (z * a * z⁻¹) * (z * b) := by group
      rw [e]; exact R.mul_mem (hR a ha) hb
    · right
      rw [<- mul_assoc]; exact R.mul_mem ha hb
    · left
      have e : a * b = (z * (z * a) * z⁻¹) * (z * b) := by
        rw [hzinv]
        calc a * b = (z * z) * a * ((z * z) * b) := by rw [hzz, one_mul, one_mul]
          _ = z * (z * a) * z * (z * b) := by simp only [mul_assoc]
      rw [e]; exact R.mul_mem (hR _ ha) hb
  · rintro a (ha | ha)
    · exact Or.inl (R.inv_mem ha)
    · right
      have e : z * a⁻¹ = z * (z * a)⁻¹ * z⁻¹ * (z * z) := by group
      rw [e, hzz, mul_one]; exact hR _ (R.inv_mem ha)
theorem conj_eq_of_central {G : Type*} [Group G] {t e g : G} (ht : ∀ g : G, g * t = t * g)
  (h : g * e * g⁻¹ = t) : e = t := by
 have e1 : e = g⁻¹ * (g * e * g⁻¹) * g := by group
 rw [e1, h, mul_assoc, <- ht g, inv_mul_cancel_left]
theorem O8Cfg.centralizer_eq [Finite H] (hc : O8Cfg H x a) :
  Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x :=
 hc.gc.centralizer_eq_zpowers hc.ord
theorem O8Cfg.x_conj_a (hc : O8Cfg H x a) : x * a * x⁻¹ = a * x ^ 4 := by
 have e : x * a * x⁻¹ = a * (a⁻¹ * x * a⁻¹⁻¹) * x⁻¹ := by group
 rw [e, hc.a_inv, hc.conj, mul_assoc, pow_succ, mul_inv_cancel_right]
theorem O8Cfg.eq_of_conj_x [Finite H] (hc : O8Cfg H x a) {e : H} (he : e ^ 2 = 1) (he1 : e ≠ 1)
  (he4 : e ≠ x ^ 4) (hxe : x * e * x⁻¹ = e ∨ x * e * x⁻¹ = e * x ^ 4) :
  e = a ∨ e = a * x ^ 4 :=
 eq_or_eq_mul_pow_four_of_conj_eq hc.ord hc.centralizer_eq hc.sq hc.conj he he1 he4 hxe
theorem O8Cfg.mem_zpowers_of_conj_x [Finite H] (hc : O8Cfg H x a) {m : H}
  (hxm : x * m * x⁻¹ = m ∨ x * m * x⁻¹ = m * x ^ 4) :
  m ∈ Subgroup.zpowers x ∨ a * m ∈ Subgroup.zpowers x := by
 rw [<- hc.centralizer_eq, Subgroup.mem_centralizer_singleton_iff,
  Subgroup.mem_centralizer_singleton_iff]
 rcases hxm with h | h
 ·exact Or.inl (mul_inv_eq_iff_eq_mul.mp h).symm
 ·right
  apply (mul_inv_eq_iff_eq_mul.mp _).symm
  have e : x * (a * m) * x⁻¹ = (x * a * x⁻¹) * (x * m * x⁻¹) := by group
  rw [e, hc.x_conj_a, h, mul_assoc, <- mul_assoc (x ^ 4), <- hc.central m, mul_assoc m,
   hc.t_mul_t, mul_one]
theorem O8Cfg.mem_of_centralizes [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a) {g : H}
  (hg : ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), g * o = o * g) : g ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 have h5 : (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 5 N₉} : Subgroup H) = ⊥ := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (normalPCore_isPGroup (G := H) 5)
  have hdvd := Subgroup.card_subgroup_dvd_card ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 5 N₉} : Subgroup H))
  rw [hn] at hdvd; rcases Nat.eq_zero_or_pos n with h0 | h0
  ·rw [h0, pow_zero] at hn
   exact Subgroup.eq_bot_of_card_eq _ hn
  ·exfalso
   have h5d : 5 ∣ Nat.card H := (dvd_pow_self 5 h0.ne').trans hdvd
   rcases hc.gc.primes 5 (by norm_num) h5d with h' | h' <;> omega
 have h1 := centralizer_fitting_le_of_three_eq_bot (G := H)
  (fun p hp hd => (hc.gc.primes p hp hd).elim Or.inl (fun h => Or.inr (Or.inl h))) hc.core
 rw [h5, sup_bot_eq] at h1
 exact h1 (Subgroup.mem_centralizer_iff.mpr (fun o ho => (hg o ho).symm))
theorem O8Cfg.t_mem [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a) :
  x ^ 4 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have hx8 := hc.pow_eight
 have hcard : Nat.card (Subgroup.centralizer ({x} : Set H)) = orderOf x := by
  rw [hc.centralizer_eq, Nat.card_zpowers]
 by_contra ht
 have hint : (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ⊓ Subgroup.zpowers x = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; rintro s ⟨hsK, hsx⟩; by_contra hs1
  obtain ⟨i, hi8, hi⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hc.ord]; decide) hsx
  rw [hc.ord] at hi8
  have hk : ∃ k : ℕ, x ^ 4 = s ^ k := by
   have h4 : ∀ j : ℕ, x ^ (8 * j + 4) = x ^ 4 := fun j => by
    rw [pow_add, pow_mul, hx8, one_pow, one_mul]
   interval_cases i
   ·exact absurd (by rw [<- hi, pow_zero]) hs1
   ·exact ⟨4, by rw [<- hi, <- pow_mul]⟩
   ·exact ⟨2, by rw [<- hi, <- pow_mul]⟩
   ·exact ⟨4, by rw [<- hi, <- pow_mul]; exact (h4 1).symm⟩
   ·exact ⟨1, by rw [<- hi, pow_one]⟩
   ·exact ⟨4, by rw [<- hi, <- pow_mul]; exact (h4 2).symm⟩
   ·exact ⟨2, by rw [<- hi, <- pow_mul]; exact (h4 1).symm⟩
   ·exact ⟨4, by rw [<- hi, <- pow_mul]; exact (h4 3).symm⟩
  obtain ⟨k, hk⟩ := hk; exact ht (hk ▸ Subgroup.pow_mem _ hsK k)
 have hodd := not_two_dvd_card_normal_of_inf_zpowers_eq_bot ⟨3, hc.ord⟩ hcard ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  hint
 obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (normalPCore_isPGroup (G := H) 2)
 rcases Nat.eq_zero_or_pos n with h0 | h0
 ·rw [h0, pow_zero] at hn
  have hbot := Subgroup.eq_bot_of_card_eq _ hn
  have hxO : x ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := hc.mem_of_centralizes (fun o ho => by
   rw [hbot] at ho
   rw [Subgroup.mem_bot.mp ho, mul_one, one_mul])
  rw [hbot] at hxO; exact hc.x_ne_one (Subgroup.mem_bot.mp hxO)
 ·exact hodd (hn ▸ dvd_pow_self 2 h0.ne')
theorem O8Cfg.conj_a_of_mem [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a) {o : H}
  (ho : o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) : o * a * o⁻¹ = a ∨ o * a * o⁻¹ = a * x ^ 4 := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have haa : a * a = 1 := by
  rw [<- pow_two]; exact hc.sq
 obtain ⟨S, hS⟩ := exists_subgroup_union_coset (Subgroup.zpowers x) haa (fun r hr => by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hr; rw [<- conj_zpow, hc.conj]
  exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) 5) k)
 have hpow8 : ∀ r ∈ Subgroup.zpowers x, r ^ 2 ^ 3 = 1 := by
  intro r hr; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hr
  rw [<- zpow_natCast, <- zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  exact (congrArg (· ^ k) hc.pow_eight).trans (one_zpow k)
 have hSp : IsPGroup 2 S := by
  rintro ⟨g, hg⟩; rcases (hS g).mp hg with h | h
  ·exact ⟨3, Subtype.ext (hpow8 g h)⟩
  ·refine ⟨4, Subtype.ext ?_⟩
   have h2 : g ^ 2 ∈ Subgroup.zpowers x := by
    have e : g ^ 2 = (a * (a * g) * a⁻¹) * (a * g) := by
     rw [pow_two, hc.a_inv]
     calc g * g = (a * a) * g * ((a * a) * g) := by rw [haa, one_mul]
      _ = a * (a * g) * a * (a * g) := by simp only [mul_assoc]
    rw [e]; refine Subgroup.mul_mem _ ?_ h; obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [<- hk, <- conj_zpow, hc.conj]
    exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) 5) k
   change g ^ 2 ^ 4 = 1; rw [show (2 : ℕ) ^ 4 = 2 * 2 ^ 3 from rfl, pow_mul]
   exact hpow8 _ h2
 obtain ⟨P, hSP⟩ := hSp.exists_le_sylow
 have hOP : (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ≤ P := by
  have h1 := P.is_maximal' (isPGroup_sup_of_normal (normalPCore_isPGroup (G := H) 2) P.isPGroup')
   le_sup_right
  exact h1 ▸ le_sup_left
 have hxP : x ∈ (P : Subgroup H) := hSP ((hS x).mpr (Or.inl (Subgroup.mem_zpowers x)))
 have haP : a ∈ (P : Subgroup H) := hSP ((hS a).mpr (Or.inr (by rw [haa]; exact Subgroup.one_mem _)))
 have hC' : Subgroup.centralizer ({(⟨x, hxP⟩ : (P : Subgroup H))} : Set (P : Subgroup H)) =
   Subgroup.zpowers (⟨x, hxP⟩ : (P : Subgroup H)) := by
  apply le_antisymm
  ·intro g hg
   have h1 : (g : H) ∈ Subgroup.zpowers x := by
    rw [<- hc.centralizer_eq]
    exact Subgroup.mem_centralizer_singleton_iff.mpr
     (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp hg))
   obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h1
   exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by rw [Subgroup.coe_zpow]; exact hk)⟩
  ·exact Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
 have h6 := (normal_four_of_isPGroup_two (H := (P : Subgroup H)) P.isPGroup'
  (x := ⟨x, hxP⟩) (by rw [Subgroup.orderOf_mk]; exact hc.ord) hC' (b := ⟨a, haP⟩)
  (Subtype.ext hc.sq) (Subtype.ext hc.conj) ⟨o, hOP ho⟩).2
 rcases h6 with h | h | h
 ·exact absurd (conj_eq_of_central hc.central (congrArg Subtype.val h)) hc.a_ne_t
 ·exact Or.inl (congrArg Subtype.val h)
 ·exact Or.inr (congrArg Subtype.val h)
theorem O8Cfg.a_mem [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a) : a ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
  have hOp : IsPGroup 2 ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) := normalPCore_isPGroup 2
  have htt := hc.t_mul_t
  have hct : ∀ g o : H, g * (o * x ^ 4) * g⁻¹ = g * o * g⁻¹ * x ^ 4 := fun g o => by
    have e : g * (o * x ^ 4) * g⁻¹ = g * o * (x ^ 4 * g⁻¹) := by simp only [mul_assoc]
    rw [e, <- hc.central g⁻¹]; simp only [mul_assoc]
  obtain ⟨J, hJ⟩ : ∃ J : Subgroup H, ∀ h : H, h ∈ J ↔
      ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), h * o * h⁻¹ = o ∨ h * o * h⁻¹ = o * x ^ 4 := by
    refine ⟨{ carrier := {h | ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), h * o * h⁻¹ = o ∨ h * o * h⁻¹ = o * x ^ 4}
              one_mem' := fun o _ => Or.inl (by group)
              mul_mem' := ?_
              inv_mem' := ?_ }, fun h => Iff.rfl⟩
    · intro h₁ h₂ hh₁ hh₂ o ho
      have e : h₁ * h₂ * o * (h₁ * h₂)⁻¹ = h₁ * (h₂ * o * h₂⁻¹) * h₁⁻¹ := by group
      rw [e]; rcases hh₂ o ho with h | h <;> rcases hh₁ o ho with h' | h'
      · exact Or.inl (by rw [h, h'])
      · exact Or.inr (by rw [h, h'])
      · exact Or.inr (by rw [h, hct, h'])
      · exact Or.inl (by rw [h, hct, h', mul_assoc, htt, mul_one])
    · intro h hh o ho
      have ho' : h⁻¹ * o * h⁻¹⁻¹ ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := hOn.conj_mem o ho h⁻¹
      have e : h * (h⁻¹ * o * h⁻¹⁻¹) * h⁻¹ = o := by group
      rcases hh _ ho' with h' | h'
      · exact Or.inl (e.symm.trans h').symm
      · right
        rw [e] at h'
        calc h⁻¹ * o * h⁻¹⁻¹ = h⁻¹ * o * h⁻¹⁻¹ * x ^ 4 * x ^ 4 := by
              rw [mul_assoc _ (x ^ 4), htt, mul_one]
          _ = o * x ^ 4 := by rw [<- h']
  have hJn : J.Normal := by
    refine ⟨fun h hh g => (hJ _).mpr (fun o ho => ?_)⟩
    have ho' : g⁻¹ * o * g⁻¹⁻¹ ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := hOn.conj_mem o ho g⁻¹
    have e : g * h * g⁻¹ * o * (g * h * g⁻¹)⁻¹ = g * (h * (g⁻¹ * o * g⁻¹⁻¹) * h⁻¹) * g⁻¹ := by
      group
    have e2 : g * (g⁻¹ * o * g⁻¹⁻¹) * g⁻¹ = o := by group
    rw [e]; rcases (hJ h).mp hh _ ho' with h' | h'
    · exact Or.inl (by rw [h', e2])
    · exact Or.inr (by rw [h', hct, e2])
  have hJp : IsPGroup 2 J := by
    rintro ⟨h, hh⟩
    have hsq : h ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := hc.mem_of_centralizes (fun o ho => by
      apply mul_inv_eq_iff_eq_mul.mp; rw [sq_conj]; rcases (hJ h).mp hh o ho with h' | h'
      · rw [h', h']
      · rw [h', hct, h', mul_assoc, htt, mul_one])
    obtain ⟨k, hk⟩ := hOp ⟨h ^ 2, hsq⟩; refine ⟨k + 1, Subtype.ext ?_⟩; change h ^ 2 ^ (k + 1) = 1
    rw [pow_succ', pow_mul]; exact congrArg Subtype.val hk
  apply le_normalPCore hJn hJp; apply (hJ a).mpr; intro o ho; have ha := hc.a_inv
  rcases hc.conj_a_of_mem ho with h | h
  · left
    have h1 : o * a = a * o := mul_inv_eq_iff_eq_mul.mp h; rw [<- h1, mul_inv_cancel_right]
  · right
    have h1 : o * a = a * x ^ 4 * o := mul_inv_eq_iff_eq_mul.mp h
    have h2 : a * o = o * a * x ^ 4 := by
      rw [h1, mul_assoc (a * x ^ 4), hc.central o, <- mul_assoc, mul_assoc a, htt, mul_one]
    rw [h2, mul_assoc (o * a), <- hc.central a⁻¹, <- mul_assoc, mul_inv_cancel_right]
theorem two_mul_card_le_of_lt {G : Type*} [Group G] [Finite G] {K L : Subgroup G} (h : K < L) :
  2 * Nat.card K ≤ Nat.card L := by
 obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le h.le; have hL : 0 < Nat.card L := Nat.card_pos
 have hm1 : m ≠ 1 := by
  intro e; rw [e, mul_one] at hm; exact absurd (Subgroup.eq_of_le_of_card_ge h.le hm.le) h.ne
 have hm0 : m ≠ 0 := by
  rintro rfl; omega
 rw [hm, mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
theorem card_le_two_mul_of_coset {G : Type*} [Group G] [Finite G] {K L : Subgroup G} (k : G)
  (h : ∀ g ∈ L, g ∈ K ∨ k * g ∈ K) : Nat.card L ≤ 2 * Nat.card K := by
 classical
 have hinj : Function.Injective (fun g : L => if hg : (g : G) ∈ K then (Sum.inl ⟨g, hg⟩ : K ⊕ K)
   else Sum.inr ⟨k * g, (h g g.2).resolve_left hg⟩) := by
  intro g₁ g₂ he; by_cases h1 : (g₁ : G) ∈ K <;> by_cases h2 : (g₂ : G) ∈ K
  ·simp only [dif_pos h1, dif_pos h2] at he
   exact Subtype.ext (Subtype.mk.inj (Sum.inl.inj he))
  ·simp only [dif_pos h1, dif_neg h2] at he
   exact absurd he Sum.inl_ne_inr
  ·simp only [dif_neg h1, dif_pos h2] at he
   exact absurd he Sum.inr_ne_inl
  ·simp only [dif_neg h1, dif_neg h2] at he
   exact Subtype.ext (mul_left_cancel (Subtype.mk.inj (Sum.inr.inj he)))
 have h1 := Nat.card_le_card_of_injective _ hinj; rwa [Nat.card_sum, <- two_mul] at h1
theorem mem_normalizer_of_forall_conj_mem {G : Type*} [Group G] [Finite G] {K : Subgroup G}
  {g : G} (h1 : ∀ k ∈ K, g * k * g⁻¹ ∈ K) : g ∈ Subgroup.normalizer (K : Set G) := by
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
theorem exists_isPGroup_two_of_normalizes {H : Type*} [Group H] [Finite H] {D B : Subgroup H}
  (hD : IsPGroup 2 D) {x : H} {n : ℕ} (hx : x ^ 2 ^ n = 1) (hxD : ∀ d ∈ D, x * d * x⁻¹ ∈ D)
  (hxB : ∀ b ∈ B, x * b * x⁻¹ ∈ B) (hDB : ∀ d ∈ D, ∀ b ∈ B, d * b * d⁻¹ ∈ B) :
  ∃ P : Subgroup H, IsPGroup 2 P ∧ D ≤ P ∧ x ∈ P ∧ (∀ g ∈ P, ∀ d ∈ D, g * d * g⁻¹ ∈ D) ∧
   ∀ g ∈ P, ∀ b ∈ B, g * b * g⁻¹ ∈ B := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨L, hL⟩ : ∃ L : Subgroup H,
   L = Subgroup.normalizer (D : Set H) ⊓ Subgroup.normalizer (B : Set H) := ⟨_, rfl⟩
 have hDL : D ≤ L := fun d hd => by
  rw [hL]; exact ⟨Subgroup.le_normalizer hd, mem_normalizer_of_forall_conj_mem (hDB d hd)⟩
 have hxL : x ∈ L := by
  rw [hL]; exact ⟨mem_normalizer_of_forall_conj_mem hxD, mem_normalizer_of_forall_conj_mem hxB⟩
 have hLD : L ≤ Subgroup.normalizer (D : Set H) := by
  rw [hL]; exact inf_le_left
 have hLB : L ≤ Subgroup.normalizer (B : Set H) := by
  rw [hL]; exact inf_le_right
 have hn : (D.subgroupOf L).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hLD
 have hK : IsPGroup 2 (Subgroup.zpowers (⟨x, hxL⟩ : L)) :=
  IsPGroup.of_card_dvd_pow (n := n) (by
   rw [Nat.card_zpowers]
   exact orderOf_dvd_of_pow_eq_one (Subtype.ext hx))
 have hP := isPGroup_sup_of_normal (H := D.subgroupOf L) hD.comap_subtype hK
 refine ⟨(D.subgroupOf L ⊔ Subgroup.zpowers (⟨x, hxL⟩ : L)).map L.subtype, hP.map _,
  fun d hd => ⟨⟨d, hDL hd⟩, Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.mpr hd), rfl⟩,
  ⟨⟨x, hxL⟩, Subgroup.mem_sup_right (Subgroup.mem_zpowers _), rfl⟩, ?_, ?_⟩
 ·rintro _ ⟨l, -, rfl⟩ d hd
  exact (Subgroup.mem_normalizer_iff.mp (hLD l.2) d).mp hd
 ·rintro _ ⟨l, -, rfl⟩ b hb
  exact (Subgroup.mem_normalizer_iff.mp (hLB l.2) b).mp hb
theorem exists_mem_not_mem_mod_fixed {H : Type*} [Group H] [Finite H] {G M N : Subgroup H}
  (hG : IsPGroup 2 G) (hMN : M < N) (hNG : N ≤ G)
  (hM : ∀ g ∈ G, ∀ m ∈ M, g * m * g⁻¹ ∈ M) (hN : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) :
  ∃ e ∈ N, e ∉ M ∧ ∀ g ∈ G, g * e * g⁻¹ * e⁻¹ ∈ M := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hMn : (M.subgroupOf G).Normal := ⟨fun n hn g => by
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  exact hM g g.2 n hn⟩
 have hNn : (N.subgroupOf G).Normal := ⟨fun n hn g => by
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  exact hN g g.2 n hn⟩
 obtain ⟨hle, n, hnN, hnM⟩ := SetLike.lt_iff_le_and_exists.mp hMN
 have hlt : M.subgroupOf G < N.subgroupOf G :=
  SetLike.lt_iff_le_and_exists.mpr ⟨fun g hg =>
   Subgroup.mem_subgroupOf.mpr (hle (Subgroup.mem_subgroupOf.mp hg)), ⟨n, hNG hnN⟩,
   Subgroup.mem_subgroupOf.mpr hnN, fun h => hnM (Subgroup.mem_subgroupOf.mp h)⟩
 obtain ⟨e, heN, heM, hcomm⟩ := exists_mem_not_mem_commutator_mem_of_normal_lt hG hlt
 exact ⟨e, Subgroup.mem_subgroupOf.mp heN, fun h => heM (Subgroup.mem_subgroupOf.mpr h),
  fun g hg => Subgroup.mem_subgroupOf.mp (hcomm ⟨g, hg⟩)⟩
theorem card_le_sixteen_of_centralizes_eight {H : Type*} [Group H] [Finite H] {x : H}
    (hx : orderOf x = 8) (hC : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x)
    (B D : Subgroup H) (hB : Nat.card B = 8) (hB2 : ∀ b ∈ B, b ^ 2 = 1) (ht : x ^ 4 ∈ B)
    (hxB : ∀ b ∈ B, x * b * x⁻¹ ∈ B) (hBD : B ≤ D) (hD : IsPGroup 2 D)
    (hDB : ∀ d ∈ D, ∀ b ∈ B, d * b = b * d) (hxD : ∀ d ∈ D, x * d * x⁻¹ ∈ D) :
    Nat.card D ≤ 16 := by
  classical
  have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
  have htt : x ^ 4 * x ^ 4 = 1 := by
    rw [<- pow_add]; exact hx8
  have ht1 : x ^ 4 ≠ 1 := fun e => by
    have hd := orderOf_dvd_of_pow_eq_one e; rw [hx] at hd; omega
  have hBc : ∀ b ∈ B, ∀ c ∈ B, b * c = c * b := fun b hb c hc => hDB b (hBD hb) c hc
  have hinv : ∀ b ∈ B, b⁻¹ = b := fun b hb =>
    inv_eq_of_mul_eq_one_left (by rw [<- pow_two]; exact hB2 b hb)
  have hbb : ∀ b ∈ B, b * b = 1 := fun b hb => by
    rw [<- pow_two]; exact hB2 b hb
  have hyB : ∀ b ∈ B, x ^ 2 * b * (x ^ 2)⁻¹ ∈ B := fun b hb => by
    rw [sq_conj]; exact hxB _ (hxB b hb)
  have hyy : ∀ b ∈ B, x ^ 2 * (x ^ 2 * b * (x ^ 2)⁻¹) * (x ^ 2)⁻¹ = b := by
    intro b hb
    have e : x ^ 2 * (x ^ 2 * b * (x ^ 2)⁻¹) * (x ^ 2)⁻¹ = x ^ 4 * b * (x ^ 4)⁻¹ := by
      rw [show x ^ 4 = x ^ 2 * x ^ 2 by rw [<- pow_add]]
      group
    rw [e]; exact mul_inv_eq_iff_eq_mul.mpr (hBc _ ht b hb)
  obtain ⟨Nf, hNf⟩ : ∃ Nf : H -> H, ∀ b : H, Nf b = b * (x * b * x⁻¹) := ⟨_, fun _ => rfl⟩
  have hNB : ∀ b ∈ B, Nf b ∈ B := fun b hb => by
    rw [hNf]; exact B.mul_mem hb (hxB b hb)
  have hNone : Nf 1 = 1 := by
    rw [hNf]; group
  have hNmul : ∀ b ∈ B, ∀ c ∈ B, Nf (b * c) = Nf b * Nf c := by
    intro b hb c hc; rw [hNf, hNf, hNf]
    have e : x * (b * c) * x⁻¹ = (x * b * x⁻¹) * (x * c * x⁻¹) := by group
    rw [e, mul_assoc b, <- mul_assoc c, hBc c hc _ (hxB b hb)]; simp only [mul_assoc]
  have hfix : ∀ b ∈ B, x * b * x⁻¹ = b -> b = 1 ∨ b = x ^ 4 := by
    intro b hb h; refine eq_one_or_eq_pow_four_of_mem_zpowers hx ?_ (hB2 b hb); rw [<- hC]
    exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h).symm
  have hN1 : ∀ b ∈ B, Nf b = 1 -> b = 1 ∨ b = x ^ 4 := by
    intro b hb h; rw [hNf] at h; exact hfix b hb ((eq_inv_of_mul_eq_one_right h).trans (hinv b hb))
  have hNt : Nf (x ^ 4) = 1 := by
    rw [hNf, (Commute.pow_right (Commute.refl x) 4).eq, mul_inv_cancel_right, htt]
  have hNN : ∀ b ∈ B, Nf (Nf b) = b * (x ^ 2 * b * (x ^ 2)⁻¹) := by
    intro b hb; have hb1 := hxB b hb
    rw [hNf b, hNmul b hb _ hb1, hNf b, hNf (x * b * x⁻¹), sq_conj, mul_assoc b,
      <- mul_assoc (x * b * x⁻¹), hbb _ hb1, one_mul]
  have hN3 : ∀ b ∈ B, Nf (Nf (Nf b)) = 1 ∨ Nf (Nf (Nf b)) = x ^ 4 := by
    intro b hb; have hu : Nf (Nf b) ∈ B := hNB _ (hNB b hb)
    have huy : x ^ 2 * Nf (Nf b) * (x ^ 2)⁻¹ = Nf (Nf b) := by
      rw [hNN b hb]
      have e : x ^ 2 * (b * (x ^ 2 * b * (x ^ 2)⁻¹)) * (x ^ 2)⁻¹ = (x ^ 2 * b * (x ^ 2)⁻¹) *
          (x ^ 2 * (x ^ 2 * b * (x ^ 2)⁻¹) * (x ^ 2)⁻¹) := by group
      rw [e, hyy b hb]; exact hBc _ (hyB b hb) b hb
    refine hfix _ (hNB _ hu) ?_; rw [hNf (Nf (Nf b))]
    have e : x * (Nf (Nf b) * (x * Nf (Nf b) * x⁻¹)) * x⁻¹ = (x * Nf (Nf b) * x⁻¹) *
        (x * (x * Nf (Nf b) * x⁻¹) * x⁻¹) := by group
    rw [e, <- sq_conj, huy]; exact hBc _ (hxB _ hu) _ hu
  have hpre : ∀ S : Subgroup H, ∃ S' : Subgroup H, ∀ b : H, b ∈ S' ↔ b ∈ B ∧ Nf b ∈ S := by
    intro S
    refine ⟨{ carrier := {b | b ∈ B ∧ Nf b ∈ S}
              one_mem' := ⟨B.one_mem, by rw [hNone]; exact S.one_mem⟩
              mul_mem' := ?_
              inv_mem' := ?_ }, fun b => Iff.rfl⟩
    · rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
      exact ⟨B.mul_mem ha hb, (hNmul a ha b hb) ▸ S.mul_mem ha' hb'⟩
    · rintro a ⟨ha, ha'⟩
      rw [hinv a ha]; exact ⟨ha, ha'⟩
  obtain ⟨S₁, hS₁⟩ := hpre ⊥; obtain ⟨S₂, hS₂⟩ := hpre S₁; obtain ⟨S₃, hS₃⟩ := hpre S₂
  have hS₁' : ∀ b : H, b ∈ S₁ ↔ b ∈ B ∧ Nf b = 1 := fun b => by
    rw [hS₁, Subgroup.mem_bot]
  have h12 : S₁ ≤ S₂ := fun b hb =>
    (hS₂ b).mpr ⟨((hS₁' b).mp hb).1, ((hS₁' b).mp hb).2 ▸ S₁.one_mem⟩
  have h23 : S₂ ≤ S₃ := fun b hb =>
    (hS₃ b).mpr ⟨((hS₂ b).mp hb).1, h12 ((hS₂ b).mp hb).2⟩
  have htS₁ : x ^ 4 ∈ S₁ := (hS₁' _).mpr ⟨ht, hNt⟩
  have hS₁two : ∀ b ∈ S₁, b = 1 ∨ b = x ^ 4 := fun b hb =>
    hN1 b ((hS₁' b).mp hb).1 ((hS₁' b).mp hb).2
  have hS₁card : Nat.card S₁ ≤ 2 := by
    have hle : S₁ ≤ Subgroup.zpowers (x ^ 4) := by
      intro b hb; rcases hS₁two b hb with h | h
      · rw [h]
        exact Subgroup.one_mem _
      · rw [h]
        exact Subgroup.mem_zpowers _
    have h2 := Subgroup.card_le_of_le hle; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rwa [Nat.card_zpowers, orderOf_eq_prime (by rw [pow_two]; exact htt) ht1] at h2
  have hB4 : ∀ b ∈ B, Nf (Nf (Nf b)) ∈ S₁ := by
    intro b hb; rcases hN3 b hb with h | h
    · rw [h]
      exact S₁.one_mem
    · rw [h]
      exact htS₁
  have hBS₃' : ∀ b ∈ B, Nf (Nf b) ∈ S₂ := fun b hb =>
    (hS₂ _).mpr ⟨hNB _ (hNB b hb), hB4 b hb⟩
  have hBcard : ¬ Nat.card B ≤ 4 := by
    rw [hB]; omega
  by_cases c1 : S₂ ≤ S₁
  · exfalso
    have hle : B ≤ S₁ := fun b hb =>
      c1 ((hS₂ b).mpr ⟨hb, c1 ((hS₂ _).mpr ⟨hNB b hb, c1 (hBS₃' b hb)⟩)⟩)
    have h1 := Subgroup.card_le_of_le hle; omega
  by_cases c2 : S₃ ≤ S₂
  · exfalso
    have hle : B ≤ S₂ := fun b hb => c2 ((hS₃ b).mpr ⟨hb, c2 ((hS₃ _).mpr ⟨hNB b hb, hBS₃' b hb⟩)⟩)
    have hNtt : ∀ b ∈ B, b ∉ S₁ -> Nf b = x ^ 4 := by
      intro b hb hb1; rcases hS₁two _ ((hS₂ b).mp (hle hb)).2 with h | h
      · exact absurd ((hS₁' b).mpr ⟨hb, h⟩) hb1
      · exact h
    by_cases c3 : B ≤ S₁
    · have h1 := Subgroup.card_le_of_le c3
      omega
    · obtain ⟨b₁, hb₁, hb₁'⟩ := SetLike.not_le_iff_exists.mp c3
      have h1 := card_le_two_mul_of_coset (K := S₁) (L := B) b₁ (fun b hb => by
        by_cases hb1 : b ∈ S₁
        · exact Or.inl hb1
        · right
          apply (hS₁' _).mpr; refine ⟨B.mul_mem hb₁ hb, ?_⟩
          rw [hNmul b₁ hb₁ b hb, hNtt b₁ hb₁ hb₁', hNtt b hb hb1, htt])
      omega
  have hS₃le : S₃ ≤ B := fun b hb => ((hS₃ b).mp hb).1
  have hBS₃ : B ≤ S₃ := by
    by_contra hcon
    have h3 := two_mul_card_le_of_lt (lt_of_le_of_ne hS₃le (fun e => hcon (e ▸ le_refl _)))
    have h2 := two_mul_card_le_of_lt (lt_of_le_not_ge h23 c2)
    have h1 := two_mul_card_le_of_lt (lt_of_le_not_ge h12 c1)
    have h0 : 1 < Nat.card S₁ := (Subgroup.one_lt_card_iff_ne_bot S₁).mpr (fun e => by
      rw [e] at htS₁
      exact ht1 (Subgroup.mem_bot.mp htS₁))
    omega
  obtain ⟨b₃, hb₃, hb₃'⟩ := SetLike.not_le_iff_exists.mp c2; have hb₃B : b₃ ∈ B := hS₃le hb₃
  have hNNcases : ∀ b ∈ B, Nf (Nf b) = 1 ∨ Nf (Nf b) = x ^ 4 := fun b hb =>
    hS₁two _ ((hS₂ _).mp ((hS₃ b).mp (hBS₃ hb)).2).2
  have hS₂iff : ∀ b ∈ B, b ∈ S₂ ↔ Nf (Nf b) = 1 := fun b hb => by
    rw [hS₂, hS₁']; exact ⟨fun h => h.2.2, fun h => ⟨hb, hNB b hb, h⟩⟩
  have hNNt : ∀ b ∈ B, b ∉ S₂ -> Nf (Nf b) = x ^ 4 := fun b hb hb2 =>
    (hNNcases b hb).resolve_left (fun h => hb2 ((hS₂iff b hb).mpr h))
  have ha₁ : Nf (Nf b₃) = x ^ 4 := hNNt b₃ hb₃B hb₃'
  have hS₂im : ∀ s ∈ S₂, ∃ b ∈ B, Nf b = s := by
    intro s hs; have hsB := ((hS₂ s).mp hs).1; rcases hS₁two _ ((hS₂ s).mp hs).2 with h | h
    · rcases hN1 s hsB h with h' | h'
      · exact ⟨1, B.one_mem, by rw [h', hNone]⟩
      · exact ⟨Nf b₃, hNB _ hb₃B, by rw [h', ha₁]⟩
    · have h1 : Nf (s * Nf b₃) = 1 := by rw [hNmul s hsB _ (hNB _ hb₃B), h, ha₁, htt]
      rcases hN1 _ (B.mul_mem hsB (hNB _ hb₃B)) h1 with h' | h'
      · refine ⟨b₃, hb₃B, ?_⟩
        rw [<- hinv _ (hNB _ hb₃B)]; exact (eq_inv_of_mul_eq_one_left h').symm
      · refine ⟨Nf b₃ * b₃, B.mul_mem (hNB _ hb₃B) hb₃B, ?_⟩
        rw [hNmul _ (hNB _ hb₃B) _ hb₃B, ha₁, <- h', mul_assoc, hbb _ (hNB _ hb₃B), mul_one]
  have hS₂idx : ∀ β ∈ B, β ∉ S₂ -> ∀ β' ∈ B, β' ∉ S₂ -> β * β' ∈ S₂ := by
    intro β hβ hβ' γ' hγ hγ'; apply (hS₂iff _ (B.mul_mem hβ hγ)).mpr
    rw [hNmul β hβ γ' hγ, hNmul _ (hNB β hβ) _ (hNB γ' hγ), hNNt β hβ hβ', hNNt γ' hγ hγ', htt]
  obtain ⟨γ, hγ⟩ : ∃ γ : H -> H, ∀ k : H, γ k = k⁻¹ * (x * k * x⁻¹) := ⟨_, fun _ => rfl⟩
  have hγone : γ 1 = 1 := by
    rw [hγ]; group
  have hγmul : ∀ k ∈ D, ∀ k' ∈ D, γ k ∈ B -> γ (k * k') = γ k * γ k' := by
    intro k _ k' hk' hB'
    have e : (k * k')⁻¹ * (x * (k * k') * x⁻¹) = k'⁻¹ * (k⁻¹ * (x * k * x⁻¹)) * (x * k' * x⁻¹) := by
      group
    rw [hγ (k * k'), e, <- hγ k, hDB k'⁻¹ (D.inv_mem hk') _ hB', mul_assoc, <- hγ k']
  have hγinv : ∀ k ∈ D, γ k ∈ B -> γ k⁻¹ = γ k := by
    intro k hk hB'; have h1 := hγmul k hk k⁻¹ (D.inv_mem hk) hB'; rw [mul_inv_cancel, hγone] at h1
    rw [<- hinv _ hB']; exact (eq_inv_of_mul_eq_one_right h1.symm)
  have hγB : ∀ b ∈ B, γ b = Nf b := fun b hb => by rw [hγ, hNf, hinv b hb]
  have hmod : ∀ q r : ℕ, x ^ (8 * q + r) = x ^ r := fun q r => by
    rw [pow_add, pow_mul, hx8, one_pow, one_mul]
  have hno1 : ¬ x * b₃ = b₃ * x := by
    intro h; rcases hfix b₃ hb₃B (mul_inv_eq_iff_eq_mul.mpr h) with h' | h'
    · exact hb₃' (h' ▸ S₂.one_mem)
    · exact hb₃' (h' ▸ h12 htS₁)
  have hno2 : ¬ x ^ 2 * b₃ = b₃ * x ^ 2 := by
    intro h; apply hb₃'; apply (hS₂iff b₃ hb₃B).mpr
    rw [hNN b₃ hb₃B, mul_inv_eq_iff_eq_mul.mpr h, hbb b₃ hb₃B]
  have hγ1 : ∀ k ∈ D, γ k = 1 -> k = 1 ∨ k = x ^ 4 := by
    intro k hk h; rw [hγ] at h
    have hxk : x * k * x⁻¹ = k := by
      have h1 := eq_inv_of_mul_eq_one_right h; rwa [inv_inv] at h1
    have hkz : k ∈ Subgroup.zpowers x := by
      rw [<- hC]
      exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hxk).symm
    obtain ⟨i, hi8, hi⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hx]; decide) hkz
    rw [hx] at hi8
    have hk3 : ∀ j : ℕ, (x ^ i) ^ j * b₃ = b₃ * (x ^ i) ^ j := fun j =>
      (Commute.pow_left (show Commute (x ^ i) b₃ from hi ▸ hDB k hk b₃ hb₃B) j).eq
    interval_cases i
    · exact Or.inl (by rw [<- hi, pow_zero])
    · exact absurd (by simpa using hk3 1) hno1
    · exact absurd (by simpa using hk3 1) hno2
    · exact absurd (by have h3 := hk3 3; rwa [<- pow_mul, hmod 1 1, pow_one] at h3) hno1
    · exact Or.inr hi.symm
    · exact absurd (by have h3 := hk3 5; rwa [<- pow_mul, hmod 3 1, pow_one] at h3) hno1
    · exact absurd (by have h3 := hk3 3; rwa [<- pow_mul, hmod 2 2] at h3) hno2
    · exact absurd (by have h3 := hk3 7; rwa [<- pow_mul, hmod 6 1, pow_one] at h3) hno1
  obtain ⟨Gs, hGs⟩ : ∃ Gs : Subgroup H, ∀ k : H, k ∈ Gs ↔ k ∈ D ∧ γ k ∈ B := by
    refine ⟨{ carrier := {k | k ∈ D ∧ γ k ∈ B}
              one_mem' := ⟨D.one_mem, by rw [hγone]; exact B.one_mem⟩
              mul_mem' := ?_
              inv_mem' := ?_ }, fun k => Iff.rfl⟩
    · rintro k k' ⟨hk, hk'⟩ ⟨hl, hl'⟩
      exact ⟨D.mul_mem hk hl, (hγmul k hk k' hl hk') ▸ B.mul_mem hk' hl'⟩
    · rintro k ⟨hk, hk'⟩
      exact ⟨D.inv_mem hk, (hγinv k hk hk').symm ▸ hk'⟩
  have hBG : B ≤ Gs := fun b hb => (hGs b).mpr ⟨hBD hb, (hγB b hb).symm ▸ hNB b hb⟩
  have hGD : Gs ≤ D := fun k hk => ((hGs k).mp hk).1
  have key1 : ∀ k ∈ Gs, k ∉ B -> γ k ∉ S₂ := by
    intro k hk hkB hS; obtain ⟨hkD, hkγ⟩ := (hGs k).mp hk; obtain ⟨b₁, hb₁, e⟩ := hS₂im _ hS
    have h1 : γ (k * b₁) = 1 := by
      rw [hγmul k hkD b₁ (hBD hb₁) hkγ, hγB b₁ hb₁, e, hbb _ hkγ]
    have h2 : k * b₁ ∈ B := by
      rcases hγ1 _ (D.mul_mem hkD (hBD hb₁)) h1 with h | h
      · rw [h]
        exact B.one_mem
      · rw [h]
        exact ht
    exact hkB ((B.mul_mem_cancel_right hb₁).mp h2)
  have stepG : ∀ k ∈ Gs, k ∉ B -> ∀ k' ∈ Gs, k' ∉ B -> k⁻¹ * k' ∈ B := by
    intro k hk hkB k' hk' hkB'; obtain ⟨hkD, hkγ⟩ := (hGs k).mp hk
    obtain ⟨hkD', hkγ'⟩ := (hGs k').mp hk'; have hi := hγinv k hkD hkγ
    have h0 : γ (k⁻¹ * k') = γ k * γ k' := by
      rw [hγmul k⁻¹ (D.inv_mem hkD) k' hkD' (hi.symm ▸ hkγ), hi]
    obtain ⟨b₁, hb₁, e⟩ := hS₂im _ (hS₂idx _ hkγ (key1 k hk hkB) _ hkγ' (key1 k' hk' hkB'))
    have h1 : γ (k⁻¹ * k' * b₁) = 1 := by
      rw [hγmul _ (D.mul_mem (D.inv_mem hkD) hkD') b₁ (hBD hb₁) (h0.symm ▸ B.mul_mem hkγ hkγ'),
        h0, hγB b₁ hb₁, e, hbb _ (B.mul_mem hkγ hkγ')]
    have h2 : k⁻¹ * k' * b₁ ∈ B := by
      rcases hγ1 _ (D.mul_mem (D.mul_mem (D.inv_mem hkD) hkD') (hBD hb₁)) h1 with h | h
      · rw [h]
        exact B.one_mem
      · rw [h]
        exact ht
    exact (B.mul_mem_cancel_right hb₁).mp h2
  by_cases hDG : ∀ d ∈ D, γ d ∈ B
  · by_cases hDB' : D ≤ B
    · have h1 := Subgroup.card_le_of_le hDB'
      omega
    · obtain ⟨e, he, heB⟩ := SetLike.not_le_iff_exists.mp hDB'
      have h1 := card_le_two_mul_of_coset (K := B) (L := D) e⁻¹ (fun d hd => by
        by_cases hdB : d ∈ B
        · exact Or.inl hdB
        · exact Or.inr (stepG e ((hGs e).mpr ⟨he, hDG e he⟩) heB d ((hGs d).mpr ⟨hd, hDG d hd⟩)
            hdB))
      omega
  · exfalso
    push Not at hDG
    obtain ⟨d₀, hd₀, hd₀'⟩ := hDG
    obtain ⟨P, hP2, hDP, hxP, hPD, hPB⟩ := exists_isPGroup_two_of_normalizes hD
      (show x ^ 2 ^ 3 = 1 from hx8) hxD hxB
      (fun d hd b hb => (mul_inv_eq_iff_eq_mul.mpr (hDB d hd b hb)).symm ▸ hb)
    have hBltD : B < D := lt_of_le_of_ne hBD (fun e => hd₀' ((hγB d₀ (e ▸ hd₀)).symm ▸
      hNB d₀ (e ▸ hd₀)))
    obtain ⟨e, heD, heB, hefix⟩ := exists_mem_not_mem_mod_fixed hP2 hBltD hDP hPB hPD
    have heG : e ∈ Gs := by
      apply (hGs e).mpr; refine ⟨heD, ?_⟩; have hc := hefix x hxP
      have e1 : γ e = e⁻¹ * (x * e * x⁻¹ * e⁻¹) * e := by
        rw [hγ]; group
      rw [e1, hDB e⁻¹ (D.inv_mem heD) _ hc, inv_mul_cancel_right]; exact hc
    have hPG : ∀ g ∈ P, ∀ k ∈ Gs, g * k * g⁻¹ ∈ Gs := by
      intro g hg k hk; by_cases hkB : k ∈ B
      · exact hBG (hPB g hg k hkB)
      · have e1 : g * k * g⁻¹ = (g * e * g⁻¹ * e⁻¹) * e * (g * (e⁻¹ * k) * g⁻¹) := by group
        rw [e1]
        exact Gs.mul_mem (Gs.mul_mem (hBG (hefix g hg)) heG)
          (hBG (hPB g hg _ (stepG e heG heB k hk hkB)))
    have hGltD : Gs < D := lt_of_le_of_ne hGD (fun e' => hd₀' ((hGs d₀).mp (e' ▸ hd₀)).2)
    obtain ⟨e₂, he₂D, he₂G, he₂fix⟩ := exists_mem_not_mem_mod_fixed hP2 hGltD hDP hPG hPD
    have hg₁ : γ e₂ ∈ Gs := by
      have h1 := hPG e₂⁻¹ (hDP (D.inv_mem he₂D)) _ (he₂fix x hxP)
      have e1 : γ e₂ = e₂⁻¹ * (x * e₂ * x⁻¹ * e₂⁻¹) * e₂⁻¹⁻¹ := by
        rw [hγ]; group
      rw [e1]; exact h1
    have hg₁B : γ e₂ ∉ B := fun h => he₂G ((hGs e₂).mpr ⟨he₂D, h⟩)
    obtain ⟨hg₁D, hb₀⟩ := (hGs _).mp hg₁; have hb₀' := key1 _ hg₁ hg₁B
    have hsq : γ e₂ * γ e₂ ∈ S₁ := by
      have h1 : γ (γ e₂ * γ e₂) = 1 := by rw [hγmul _ hg₁D _ hg₁D hb₀, hbb _ hb₀]
      rcases hγ1 _ (D.mul_mem hg₁D hg₁D) h1 with h | h
      · rw [h]
        exact S₁.one_mem
      · rw [h]
        exact htS₁
    have hβB : γ e₂ * γ e₂ * γ (γ e₂) ∈ B := B.mul_mem ((hS₁' _).mp hsq).1 hb₀
    have hβ' : γ e₂ * γ e₂ * γ (γ e₂) ∉ S₂ := fun h =>
      hb₀' ((S₂.mul_mem_cancel_left (h12 hsq)).mp h)
    have hxe : x * e₂ * x⁻¹ = e₂ * γ e₂ := by
      rw [hγ e₂, mul_inv_cancel_left]
    have hxg : x * γ e₂ * x⁻¹ = γ e₂ * γ (γ e₂) := by
      rw [hγ (γ e₂), mul_inv_cancel_left]
    have hy : x ^ 2 * e₂ * (x ^ 2)⁻¹ = e₂ * (γ e₂ * γ e₂ * γ (γ e₂)) := by
      have e1 : x * (e₂ * γ e₂) * x⁻¹ = (x * e₂ * x⁻¹) * (x * γ e₂ * x⁻¹) := by group
      rw [sq_conj, hxe, e1, hxe, hxg]; simp only [mul_assoc]
    have h4 : x ^ 2 * (x ^ 2 * e₂ * (x ^ 2)⁻¹) * (x ^ 2)⁻¹ = e₂ := by
      have e1 : x ^ 2 * (x ^ 2 * e₂ * (x ^ 2)⁻¹) * (x ^ 2)⁻¹ = x ^ 4 * e₂ * (x ^ 4)⁻¹ := by
        rw [show x ^ 4 = x ^ 2 * x ^ 2 by rw [<- pow_add]]
        group
      rw [e1]; exact mul_inv_eq_iff_eq_mul.mpr (hDB e₂ he₂D _ ht).symm
    have h5 : γ e₂ * γ e₂ * γ (γ e₂) * (x ^ 2 * (γ e₂ * γ e₂ * γ (γ e₂)) * (x ^ 2)⁻¹) = 1 := by
      have e1 : x ^ 2 * (e₂ * (γ e₂ * γ e₂ * γ (γ e₂))) * (x ^ 2)⁻¹ = (x ^ 2 * e₂ * (x ^ 2)⁻¹) *
          (x ^ 2 * (γ e₂ * γ e₂ * γ (γ e₂)) * (x ^ 2)⁻¹) := by group
      rw [hy, e1, hy, mul_assoc] at h4; exact mul_left_cancel (h4.trans (mul_one e₂).symm)
    exact hβ' ((hS₂iff _ hβB).mpr ((hNN _ hβB).trans h5))
end O8b

-- ===== O8f =====

section O8f
theorem normalClosure_singleton_induction {G : Type*} [Group G] {a : G} {P : G -> Prop} (h1 : P 1)
  (hc : ∀ g : G, P (g * a * g⁻¹)) (hmul : ∀ m n : G, P m -> P n -> P (m * n))
  (hinv : ∀ m : G, P m -> P m⁻¹) {m : G} (hm : m ∈ Subgroup.normalClosure ({a} : Set G)) :
  P m := by
 refine Subgroup.closure_induction (p := fun m _ => P m) ?_ h1 (fun m n _ _ => hmul m n)
  (fun m _ => hinv m) hm
 intro y hy; obtain ⟨b, hb, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hy
 rw [Set.mem_singleton_iff] at hb; subst hb; obtain ⟨g, rfl⟩ := isConj_iff.mp hconj; exact hc g
theorem mem_zpowers_iff_of_mul_self {G : Type*} [Group G] {t : G} (ht : t * t = 1) (g : G) :
  g ∈ Subgroup.zpowers t ↔ g = 1 ∨ g = t := by
 constructor
 ·intro hg
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have h2 : t ^ (2 : ℤ) = 1 := by
   rw [zpow_ofNat, pow_two]; exact ht
  rcases Int.even_or_odd' k with ⟨j, hj | hj⟩
  ·exact Or.inl (by rw [hj, zpow_mul, h2, one_zpow])
  ·exact Or.inr (by rw [hj, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one])
 ·rintro (h | h)
  ·rw [h]
   exact Subgroup.one_mem _
  ·rw [h]
   exact Subgroup.mem_zpowers t
variable {H : Type} [Group H] {x a : H}

theorem O8Cfg.central_of_mem (hc : O8Cfg H x a) {z : H} (hz : z ∈ Subgroup.zpowers (x ^ 4))
  (g : H) : g * z = z * g := by
 rcases (mem_zpowers_iff_of_mul_self hc.t_mul_t z).mp hz with h | h
 ·rw [h, mul_one, one_mul]
 ·rw [h]
  exact hc.central g
theorem O8Cfg.conj_of_mem (hc : O8Cfg H x a) {z : H} (hz : z ∈ Subgroup.zpowers (x ^ 4))
  (g : H) : g * z * g⁻¹ = z := by
 rw [hc.central_of_mem hz g, mul_inv_cancel_right]
theorem O8Cfg.normalClosure_facts [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a) {m : H}
  (hm : m ∈ Subgroup.normalClosure ({a} : Set H)) :
  m ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧ (∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * m * o⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)) ∧
   m ^ 2 ∈ Subgroup.zpowers (x ^ 4) := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 refine normalClosure_singleton_induction (P := fun m => m ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧
  (∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * m * o⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)) ∧
   m ^ 2 ∈ Subgroup.zpowers (x ^ 4)) ?_ ?_ ?_ ?_ hm
 ·exact ⟨Subgroup.one_mem _, fun o _ => by
   rw [mul_one, mul_inv_cancel, inv_one, mul_one]
   exact Subgroup.one_mem _, by
   rw [one_pow]
   exact Subgroup.one_mem _⟩
 ·intro g
  refine ⟨hOn.conj_mem a hc.a_mem g, fun o ho => ?_, ?_⟩
  ·have ho' : g⁻¹ * o * g⁻¹⁻¹ ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := hOn.conj_mem o ho g⁻¹
   have hz : (g⁻¹ * o * g⁻¹⁻¹) * a * (g⁻¹ * o * g⁻¹⁻¹)⁻¹ * a⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
    rcases hc.conj_a_of_mem ho' with h | h
    ·rw [h, mul_inv_cancel]
     exact Subgroup.one_mem _
    ·rw [h, mul_assoc, <- hc.central a⁻¹, <- mul_assoc, mul_inv_cancel, one_mul]
     exact Subgroup.mem_zpowers _
   have e : o * (g * a * g⁻¹) * o⁻¹ * (g * a * g⁻¹)⁻¹ =
     g * ((g⁻¹ * o * g⁻¹⁻¹) * a * (g⁻¹ * o * g⁻¹⁻¹)⁻¹ * a⁻¹) * g⁻¹ := by group
   rw [e, hc.conj_of_mem hz]; exact hz
  ·rw [conj_pow, hc.sq, mul_one, mul_inv_cancel]
   exact Subgroup.one_mem _
 ·rintro m n ⟨hm, hm', hm2⟩ ⟨hn, hn', hn2⟩
  refine ⟨Subgroup.mul_mem _ hm hn, fun o ho => ?_, ?_⟩
  ·have e : o * (m * n) * o⁻¹ * (m * n)⁻¹ =
     (o * m * o⁻¹ * m⁻¹) * (m * (o * n * o⁻¹ * n⁻¹) * m⁻¹) := by group
   rw [e, hc.conj_of_mem (hn' o ho)]; exact Subgroup.mul_mem _ (hm' o ho) (hn' o ho)
  ·have e : (m * n) ^ 2 = (m * (n * m * n⁻¹ * m⁻¹) * m⁻¹) * m ^ 2 * n ^ 2 := by
    rw [pow_two, pow_two, pow_two]; group
   rw [e, hc.conj_of_mem (hm' n hn)]
   exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hm' n hn) hm2) hn2
 ·rintro m ⟨hm, hm', hm2⟩
  refine ⟨Subgroup.inv_mem _ hm, fun o ho => ?_, ?_⟩
  ·have e : o * m⁻¹ * o⁻¹ * m⁻¹⁻¹ = (m⁻¹ * (o * m * o⁻¹ * m⁻¹) * m⁻¹⁻¹)⁻¹ := by group
   rw [e, hc.conj_of_mem (hm' o ho)]; exact Subgroup.inv_mem _ (hm' o ho)
  ·rw [inv_pow]
   exact Subgroup.inv_mem _ hm2
theorem O8Cfg.a_ne_one (hc : O8Cfg H x a) : a ≠ 1 := fun e => by
 have h := hc.conj; rw [e, one_mul, inv_one, mul_one] at h
 have h4 : x ^ 4 * x = 1 * x := by rw [<- pow_succ, one_mul, <- h]
 exact hc.t_ne_one (mul_right_cancel h4)
theorem exists_subgroup_union_coset_of_mul_self_mem {G : Type*} [Group G] (R : Subgroup G) {z : G}
    (hzz : z * z ∈ R) (hR : ∀ r ∈ R, z * r * z⁻¹ ∈ R) (hR' : ∀ r ∈ R, z⁻¹ * r * z ∈ R) :
    ∃ N : Subgroup G, ∀ g : G, g ∈ N ↔ g ∈ R ∨ z * g ∈ R := by
  refine ⟨{ carrier := {g | g ∈ R ∨ z * g ∈ R}
            one_mem' := Or.inl R.one_mem
            mul_mem' := ?_
            inv_mem' := ?_ }, fun g => Iff.rfl⟩
  · rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (R.mul_mem ha hb)
    · right
      have e : z * (a * b) = (z * a * z⁻¹) * (z * b) := by group
      rw [e]; exact R.mul_mem (hR a ha) hb
    · right
      rw [<- mul_assoc]; exact R.mul_mem ha hb
    · left
      have e : a * b = (z⁻¹ * (z * a) * z) * (z * z)⁻¹ * (z * b) := by group
      rw [e]; exact R.mul_mem (R.mul_mem (hR' _ ha) (R.inv_mem hzz)) hb
  · rintro a (ha | ha)
    · exact Or.inl (R.inv_mem ha)
    · right
      have e : z * a⁻¹ = (z * (z * a)⁻¹ * z⁻¹) * (z * z) := by group
      rw [e]; exact R.mul_mem (hR _ (R.inv_mem ha)) hzz
end O8f

-- ===== O8s =====

section O8s
theorem card_modEq_card_fixed_of_pow_three {G : Type*} [Group G] {u : G} (hu : u ^ 3 = 1)
  (V C : Subgroup G) [Finite V] (hV : ∀ v ∈ V, u * v * u⁻¹ ∈ V)
  (hC : ∀ v : G, v ∈ C ↔ v ∈ V ∧ u * v * u⁻¹ = v) : Nat.card V ≡ Nat.card C [MOD 3] := by
 have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; let _ : Fintype V := Fintype.ofFinite V
 let _ : DecidableEq V := Classical.decEq V
 obtain ⟨f, hf⟩ : ∃ f : Function.End V, ∀ v : V, ((f v : V) : G) = u * v * u⁻¹ :=
  ⟨fun v => ⟨u * v * u⁻¹, hV v v.2⟩, fun _ => rfl⟩
 have hf3 : f ^ 3 ^ 1 = 1 := by
  rw [pow_one, pow_succ, pow_succ, pow_one]; funext v; apply Subtype.ext
  change ((f (f (f v)) : V) : G) = v; rw [hf, hf, hf]
  have e : u * (u * (u * (v : G) * u⁻¹) * u⁻¹) * u⁻¹ = (u * u * u) * v * (u * u * u)⁻¹ := by
   group
  have hu' : u * u * u = 1 := by rw [<- hu, pow_succ, pow_succ, pow_one]
  rw [e, hu', one_mul, inv_one, mul_one]
 have h1 := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) hf3
 rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at h1
 have e : Nat.card C = Nat.card (Function.fixedPoints f) := by
  refine Nat.card_congr ⟨fun c => ⟨⟨c, ((hC c).mp c.2).1⟩, ?_⟩, fun v => ⟨v.1, ?_⟩, ?_, ?_⟩
  ·apply Subtype.ext
   rw [hf]; exact ((hC c).mp c.2).2
  ·refine (hC _).mpr ⟨v.1.2, ?_⟩
   have h2 : f v.1 = v.1 := v.2; rw [<- hf, h2]
  ·intro c
   rfl
  ·intro v
   rfl
 rw [e]; exact h1
theorem isPGroup_two_of_no_three {G : Type*} [Group G] [Finite G]
  (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card G -> p = 2 ∨ p = 3) (K : Subgroup G)
  (h : ∀ u ∈ K, u ^ 3 = 1 -> u = 1) : IsPGroup 2 K := by
 have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 refine IsPGroup.of_card (n := (Nat.card K).primeFactorsList.length)
  (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_)
 intro d hd hdvd; rcases hprimes d hd (hdvd.trans (Subgroup.card_subgroup_dvd_card K)) with h2 | h3
 ·exact h2
 ·exfalso
  rw [h3] at hdvd; obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 3 hdvd
  have hu3 : (u : G) ^ 3 = 1 := by
   have h' := pow_orderOf_eq_one u; rw [hu] at h'; exact congrArg Subtype.val h'
  have hu1 : u = 1 := Subtype.ext (h u u.2 hu3); rw [hu1, orderOf_one] at hu; omega
theorem exists_fixed_of_conj_mul {Q : Type*} [Group Q] [Finite Q] [Group.IsSolvable Q]
  (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card Q -> p = 2 ∨ p = 3)
  (hO : (sSup {N₉ : Subgroup Q | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup Q) = ⊥) {ρ z c : Q} (hρ : ρ ^ 2 = 1) (hz : z ^ 2 = 1) (hz1 : z ≠ 1)
  (hc : c * ρ * c⁻¹ = z * ρ) :
  ∃ r ∈ (sSup {N₉ : Subgroup Q | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup Q), r ≠ 1 ∧ r ^ 3 = 1 ∧ ρ * r = r * ρ := by
 classical
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 obtain ⟨R, hRdef⟩ : ∃ R : Subgroup Q, R = (sSup {N₉ : Subgroup Q | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup Q) := ⟨_, rfl⟩
 rw [<- hRdef]; have hRn : R.Normal := hRdef ▸ normalPCore_normal 3
 have hR3 : ∀ r ∈ R, ∃ k : ℕ, r ^ 3 ^ k = 1 := by
  intro r hr; have hp : IsPGroup 3 R := hRdef ▸ normalPCore_isPGroup 3
  obtain ⟨k, hk⟩ := hp ⟨r, hr⟩; exact ⟨k, congrArg Subtype.val hk⟩
 have h5 : (sSup {N₉ : Subgroup Q | N₉.Normal ∧ IsPGroup 5 N₉} : Subgroup Q) = ⊥ := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (normalPCore_isPGroup (G := Q) 5)
  have hdvd := Subgroup.card_subgroup_dvd_card ((sSup {N₉ : Subgroup Q | N₉.Normal ∧ IsPGroup 5 N₉} : Subgroup Q))
  rw [hn] at hdvd; rcases Nat.eq_zero_or_pos n with h0 | h0
  ·rw [h0, pow_zero] at hn
   exact Subgroup.eq_bot_of_card_eq _ hn
  ·exfalso
   have h5d : 5 ∣ Nat.card Q := (dvd_pow_self 5 h0.ne').trans hdvd
   rcases hprimes 5 (by norm_num) h5d with h' | h' <;> omega
 have hcent : Subgroup.centralizer (R : Set Q) ≤ R := by
  have h1 := centralizer_fitting_le_of_two_three_five (G := Q)
   (fun p hp hd => (hprimes p hp hd).elim Or.inl (fun h => Or.inr (Or.inl h))) hO
  rw [h5, sup_bot_eq, <- hRdef] at h1; exact h1
 have hρρ : ρ * ρ = 1 := by
  rw [<- pow_two]; exact hρ
 have hρinv : ρ⁻¹ = ρ := inv_eq_of_mul_eq_one_left hρρ; by_contra hcon
 have hfpf : ∀ r ∈ R, ρ * r = r * ρ -> r = 1 := by
  intro r hr hρr; by_contra hr1; obtain ⟨k, hk⟩ := hR3 r hr
  have hex : ∃ k : ℕ, r ^ 3 ^ k = 1 := ⟨k, hk⟩
  have hmin := Nat.find_min hex (m := Nat.find hex - 1); have hspec := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
   rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
   ·rw [h0, pow_zero, pow_one] at hspec
    exact absurd hspec hr1
   ·exact h0
  refine hcon ⟨r ^ 3 ^ (Nat.find hex - 1), R.pow_mem hr _, hmin (by omega), ?_,
   ((show Commute ρ r from hρr).pow_right _).eq⟩
  rw [<- pow_mul, <- pow_succ, Nat.sub_add_cancel hpos]; exact hspec
 have hinv : ∀ s ∈ R, ρ * s * ρ⁻¹ = s⁻¹ := by
  have hinj : Function.Injective (fun s : R => (⟨(s : Q)⁻¹ * (ρ * s * ρ⁻¹),
    R.mul_mem (R.inv_mem s.2) (hRn.conj_mem s s.2 ρ)⟩ : R)) := by
   intro s s' he
   have he' : (s : Q)⁻¹ * (ρ * s * ρ⁻¹) = (s' : Q)⁻¹ * (ρ * s' * ρ⁻¹) := congrArg Subtype.val he
   have h1 : ρ * ((s' : Q) * (s : Q)⁻¹) * ρ⁻¹ = (s' : Q) * (s : Q)⁻¹ := by
    have e : ρ * ((s' : Q) * (s : Q)⁻¹) * ρ⁻¹ =
      (s' : Q) * ((s' : Q)⁻¹ * (ρ * s' * ρ⁻¹)) * ((s : Q)⁻¹ * (ρ * s * ρ⁻¹))⁻¹ * (s : Q)⁻¹ := by
     group
    rw [e, he']; group
   have h2 := hfpf _ (R.mul_mem s'.2 (R.inv_mem s.2)) (mul_inv_eq_iff_eq_mul.mp h1)
   exact Subtype.ext (mul_inv_eq_one.mp h2).symm
  intro s hs; obtain ⟨s₀, hs₀⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨s, hs⟩
  have hs₀' : (s₀ : Q)⁻¹ * (ρ * s₀ * ρ⁻¹) = s := congrArg Subtype.val hs₀; rw [<- hs₀', hρinv]
  calc ρ * ((s₀ : Q)⁻¹ * (ρ * s₀ * ρ)) * ρ = ρ * (s₀ : Q)⁻¹ * (ρ * s₀ * (ρ * ρ)) := by
        simp only [mul_assoc]
   _ = ((s₀ : Q)⁻¹ * (ρ * s₀ * ρ))⁻¹ := by
     rw [hρρ, mul_one, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, hρinv]
     simp only [mul_assoc]
 have hinv' : ∀ s ∈ R, (z * ρ) * s * (z * ρ)⁻¹ = s⁻¹ := by
  intro s hs
  have e : (c * ρ * c⁻¹) * s * (c * ρ * c⁻¹)⁻¹ = c * (ρ * (c⁻¹ * s * c⁻¹⁻¹) * ρ⁻¹) * c⁻¹ := by
   group
  rw [<- hc, e, hinv _ (hRn.conj_mem s hs c⁻¹)]; group
 have hzR : z ∈ R := by
  apply hcent; rw [Subgroup.mem_centralizer_iff]; intro s hs
  have e : z * s * z⁻¹ = (z * ρ) * (ρ * s⁻¹ * ρ⁻¹)⁻¹ * (z * ρ)⁻¹ := by
   have e' : (z * ρ) * (ρ * s⁻¹ * ρ⁻¹)⁻¹ * (z * ρ)⁻¹ = z * (ρ * ρ) * s * (ρ * ρ)⁻¹ * z⁻¹ := by
    group
   rw [e', hρρ, mul_one, inv_one, mul_one]
  have h1 : ρ * s⁻¹ * ρ⁻¹ = s := by rw [hinv _ (R.inv_mem hs), inv_inv]
  rw [h1, hinv' _ (R.inv_mem hs), inv_inv] at e; exact (mul_inv_eq_iff_eq_mul.mp e).symm
 obtain ⟨k, hk⟩ := hR3 z hzR
 exact hz1 (Subgroup.mem_bot.mp (mem_of_sq_mem_of_pow_three hk ⊥
  (by rw [hz]; exact Subgroup.one_mem _)))
variable {H : Type} [Group H] {x a : H}

theorem O8Cfg.mem_pow_four_of_mem [Finite H] (hc : O8Cfg H x a) (hy : x ^ 2 ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  {g : H} (hg : g ∈ Subgroup.zpowers x) (hgO : g ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) :
  g ∈ Subgroup.zpowers (x ^ 4) := by
 have hpos : 0 < orderOf x := by
  rw [hc.ord]; decide
 have key : ∀ i j : ℕ, i * j % 8 = 2 -> x ^ i ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) -> False := by
  intro i j h hO; have h1 := Subgroup.pow_mem _ hO j
  rw [<- pow_mul, <- pow_mod_orderOf, hc.ord, h] at h1; exact hy h1
 obtain ⟨i, hi, rfl⟩ := exists_pow_lt_orderOf_of_mem_zpowers hpos hg; rw [hc.ord] at hi
 interval_cases i
 ·rw [pow_zero]
  exact Subgroup.one_mem _
 ·exact (key 1 2 rfl hgO).elim
 ·exact (key 2 1 rfl hgO).elim
 ·exact (key 3 6 rfl hgO).elim
 ·exact Subgroup.mem_zpowers _
 ·exact (key 5 2 rfl hgO).elim
 ·exact (key 6 3 rfl hgO).elim
 ·exact (key 7 6 rfl hgO).elim
theorem O8Cfg.mem_four_of_fixed [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  (hy : x ^ 2 ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) {o : H} (ho : o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  (hxo : x * o * x⁻¹ * o⁻¹ ∈ Subgroup.zpowers (x ^ 4)) :
  o ∈ Subgroup.zpowers (x ^ 4) ∨ a * o ∈ Subgroup.zpowers (x ^ 4) := by
 have hxo' : x * o * x⁻¹ = o ∨ x * o * x⁻¹ = o * x ^ 4 := by
  rcases (mem_zpowers_iff_of_mul_self hc.t_mul_t _).mp hxo with h | h
  ·exact Or.inl (mul_inv_eq_one.mp h)
  ·right
   rw [mul_inv_eq_iff_eq_mul.mp h]; exact (hc.central o).symm
 rcases hc.mem_zpowers_of_conj_x hxo' with h | h
 ·exact Or.inl (hc.mem_pow_four_of_mem hy h ho)
 ·exact Or.inr (hc.mem_pow_four_of_mem hy h (Subgroup.mul_mem _ hc.a_mem ho))
theorem O8Cfg.a_mem_of_normal [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  (hy : x ^ 2 ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (N : Subgroup H) (hN : N.Normal) (hNO : N ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  (hNZ : ¬ N ≤ Subgroup.zpowers (x ^ 4)) : a ∈ N := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 obtain ⟨P, hP2, hOP, hxP, -, -⟩ := exists_isPGroup_two_of_normalizes
  (D := (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (B := (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (normalPCore_isPGroup 2) (x := x) (n := 3)
  hc.pow_eight (fun d hd => hOn.conj_mem d hd x) (fun d hd => hOn.conj_mem d hd x)
  (fun d _ b hb => hOn.conj_mem b hb d)
 have hlt : N ⊓ Subgroup.zpowers (x ^ 4) < N :=
  lt_of_le_of_ne inf_le_left (fun e => hNZ (e ▸ inf_le_right))
 obtain ⟨e, heN, heZ, he⟩ := exists_mem_not_mem_mod_fixed hP2 hlt (hNO.trans hOP)
  (fun g _ m hm => ⟨hN.conj_mem m hm.1 g, by
   rw [hc.conj_of_mem hm.2]
   exact hm.2⟩) (fun g _ n hn => hN.conj_mem n hn g)
 have hxe := he x hxP; rcases hc.mem_four_of_fixed hy (hNO heN) hxe.2 with h | h
 ·exact absurd ⟨heN, h⟩ heZ
 ·have e1 : e = a⁻¹ * (a * e) := by group
  have e2 : x * (a⁻¹ * (a * e)) * x⁻¹ * (a⁻¹ * (a * e))⁻¹ =
    (x * a * x⁻¹)⁻¹ * (x * (a * e) * x⁻¹) * (a * e)⁻¹ * a := by group
  have ht : x ^ 4 ∈ N := by
   have h1 := hxe.1
   rw [e1, e2, hc.x_conj_a, hc.conj_of_mem h, mul_inv_cancel_right, mul_inv_rev,
    inv_mul_cancel_right] at h1
   have h2 := N.inv_mem h1; rwa [inv_inv] at h2
  have e3 : a = (a * e) * e⁻¹ := by group
  rw [e3]; refine N.mul_mem ?_ (N.inv_mem heN)
  rcases (mem_zpowers_iff_of_mul_self hc.t_mul_t _).mp h with h' | h'
  ·rw [h']
   exact N.one_mem
  ·rw [h']
   exact ht
theorem O8Cfg.facts_of_inverts [Finite H] (hc : O8Cfg H x a) {ρ : H} (hρ : ρ * x * ρ⁻¹ = x⁻¹) :
  ρ ^ 2 ∈ Subgroup.zpowers (x ^ 4) ∧ (ρ * a * ρ⁻¹ = a ∨ ρ * a * ρ⁻¹ = a * x ^ 4) ∧
   x * ρ * x⁻¹ = x ^ 2 * ρ ∧ (ρ * x) * x * (ρ * x)⁻¹ = x⁻¹ := by
 have hpos : 0 < orderOf x := by
  rw [hc.ord]; decide
 have htt := hc.t_mul_t; have htinv : (x ^ 4)⁻¹ = x ^ 4 := inv_eq_of_mul_eq_one_left htt
 have hρ' : ρ⁻¹ * x * ρ = x⁻¹ := by
  have h1 : ρ⁻¹ * x⁻¹ * ρ = x := by
   rw [<- hρ]; group
  have e : ρ⁻¹ * x * ρ = (ρ⁻¹ * x⁻¹ * ρ)⁻¹ := by group
  rw [e, h1]
 have hρi : ρ * x⁻¹ * ρ⁻¹ = x := by
  have e : ρ * x⁻¹ * ρ⁻¹ = (ρ * x * ρ⁻¹)⁻¹ := by group
  rw [e, hρ, inv_inv]
 refine ⟨?_, ?_, ?_, ?_⟩
 ·have hcomm : ρ ^ 2 * x = x * ρ ^ 2 := by
   apply mul_inv_eq_iff_eq_mul.mp; rw [sq_conj, hρ, hρi]
  have hmem : ρ ^ 2 ∈ Subgroup.zpowers x := by
   rw [<- hc.centralizer_eq]; exact Subgroup.mem_centralizer_singleton_iff.mpr hcomm
  obtain ⟨i, hi, hi'⟩ := exists_pow_lt_orderOf_of_mem_zpowers hpos hmem; rw [hc.ord] at hi
  have h1 : ρ * x ^ i * ρ⁻¹ = x ^ i := by
   rw [hi', pow_two]; group
  rw [<- conj_pow, hρ, inv_pow] at h1
  have h2 : x ^ (2 * i) = 1 := by
   rw [two_mul, pow_add]; nth_rewrite 1 [<- h1]; exact inv_mul_cancel _
  have h3 := orderOf_dvd_of_pow_eq_one h2; rw [hc.ord] at h3; rw [<- hi']
  have h4 : i = 0 ∨ i = 4 := by omega
  rcases h4 with h | h
  ·rw [h, pow_zero]
   exact Subgroup.one_mem _
  ·rw [h]
   exact Subgroup.mem_zpowers _
 ·refine hc.eq_of_conj_x (by rw [conj_pow, hc.sq, mul_one, mul_inv_cancel])
   (fun h => hc.a_ne_one (conj_eq_one_iff.mp h))
   (fun h => hc.a_ne_t (conj_eq_of_central hc.central h)) (Or.inr ?_)
  have h1 : x⁻¹ * a * x = a * x ^ 4 := by
   have e : x⁻¹ * a * x = x⁻¹ * (x * a * x⁻¹) * x⁻¹⁻¹ * (x⁻¹ * (x ^ 4)⁻¹ * x⁻¹⁻¹) := by
    rw [hc.x_conj_a]; group
   rw [e, hc.conj_of_mem (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)), htinv]; group
  have e : x * (ρ * a * ρ⁻¹) * x⁻¹ = ρ * ((ρ⁻¹ * x * ρ) * a * (ρ⁻¹ * x * ρ)⁻¹) * ρ⁻¹ := by
   group
  rw [e, hρ', inv_inv, h1]
  have e' : ρ * (a * x ^ 4) * ρ⁻¹ = (ρ * a * ρ⁻¹) * (ρ * x ^ 4 * ρ⁻¹) := by group
  rw [e', hc.conj_of_mem (Subgroup.mem_zpowers _)]
 ·have e : x * ρ * x⁻¹ = x * (ρ * x⁻¹ * ρ⁻¹) * ρ := by group
  rw [e, hρi, pow_two]
 ·have e : (ρ * x) * x * (ρ * x)⁻¹ = ρ * x * ρ⁻¹ := by group
  rw [e, hρ]
theorem O8Cfg.exists_pair [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  (hy : x ^ 2 ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) {ρ : H} (hρ : ρ * x * ρ⁻¹ = x⁻¹) :
  ∃ u g : H, u ^ 3 = 1 ∧ u ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧ g * u = u * g ∧ ρ⁻¹ * g ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧
   g ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
 classical
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨O, hOdef⟩ : ∃ O : Subgroup H, O = (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := ⟨_, rfl⟩
 rw [<- hOdef]; rw [<- hOdef] at hy; have hOn : O.Normal := hOdef ▸ normalPCore_normal 2
 have hOp : IsPGroup 2 O := hOdef ▸ normalPCore_isPGroup 2
 have hObot : (sSup {N₉ : Subgroup (H ⧸ O) | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup (H ⧸ O)) = ⊥ := by
  subst hOdef; exact normalPCore_quotient_eq_bot 2
 have htO : x ^ 4 ∈ O := hOdef ▸ hc.t_mem; obtain ⟨hρ2, -, hxρ, -⟩ := hc.facts_of_inverts hρ
 have hρ2O : ρ ^ 2 ∈ O := (Subgroup.zpowers_le.mpr htO) hρ2
 have hmk1 : ∀ g : H, g ∈ O -> QuotientGroup.mk' O g = 1 := fun g hg =>
  (QuotientGroup.eq_one_iff g).mpr hg
 obtain ⟨r, -, hr1, hr3, hρr⟩ := exists_fixed_of_conj_mul (Q := H ⧸ O)
  (hc.gc.quotient O).primes hObot (ρ := QuotientGroup.mk' O ρ) (z := QuotientGroup.mk' O (x ^ 2))
  (c := QuotientGroup.mk' O x) (by rw [<- map_pow]; exact hmk1 _ hρ2O)
  (by rw [<- map_pow, <- pow_mul]; exact hmk1 _ htO)
  (fun h => hy ((QuotientGroup.eq_one_iff _).mp h))
  (by rw [<- map_inv, <- map_mul, <- map_mul, <- map_mul, hxρ])
 obtain ⟨u₀, hu₀⟩ := QuotientGroup.mk'_surjective O r
 obtain ⟨e, he⟩ : ∃ e : H, e = ρ * u₀ := ⟨_, rfl⟩
 have hcm : Commute (QuotientGroup.mk' O ρ) r := hρr
 have hρ2' : QuotientGroup.mk' O ρ ^ 2 = 1 := by
  rw [<- map_pow]; exact hmk1 _ hρ2O
 have hmke : ∀ n : ℕ, QuotientGroup.mk' O (e ^ n) = QuotientGroup.mk' O ρ ^ n * r ^ n := by
  intro n; rw [map_pow, he, map_mul, hu₀, hcm.mul_pow]
 have he6 : e ^ 6 ∈ O := by
  apply (QuotientGroup.eq_one_iff _).mp; change QuotientGroup.mk' O (e ^ 6) = 1
  rw [hmke, show 6 = 2 * 3 from rfl, pow_mul, hρ2', one_pow, one_mul,
   show 2 * 3 = 3 * 2 from rfl, pow_mul, hr3, one_pow]
 obtain ⟨k, hk⟩ := hOp ⟨e ^ 6, he6⟩; have hk' : (e ^ 6) ^ 2 ^ k = 1 := congrArg Subtype.val hk
 refine ⟨e ^ 2 ^ (k + 2), e ^ 3, ?_, ?_, ((Commute.refl e).pow_pow 3 (2 ^ (k + 2))).eq, ?_, ?_⟩
 ·rw [<- pow_mul, show 2 ^ (k + 2) * 3 = 6 * 2 ^ k * 2 by rw [pow_add]; ring, pow_mul, pow_mul,
   hk', one_pow]
 ·intro h
  have h1 := hmk1 _ h
  rw [hmke, show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by rw [pow_succ]; ring, pow_mul, hρ2', one_pow,
   one_mul, <- pow_succ'] at h1
  have h2 := orderOf_dvd_of_pow_eq_one h1; have h3 : orderOf r = 3 := orderOf_eq_prime hr3 hr1
  rw [h3] at h2; have h4 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2; omega
 ·apply QuotientGroup.eq.mp
  change QuotientGroup.mk' O ρ = QuotientGroup.mk' O (e ^ 3)
  rw [hmke, hr3, mul_one, pow_succ, hρ2', one_mul]
 ·rw [<- pow_mul]
  exact he6
theorem delta_mul_mem {G : Type*} [Group G] {M Z : Subgroup G} (hMn : M.Normal)
  (hκ : ∀ m ∈ M, ∀ n ∈ M, n * m * n⁻¹ * m⁻¹ ∈ Z) (c : G) {m n : G} (hm : m ∈ M) (hn : n ∈ M) :
  (m * n)⁻¹ * (c * (m * n) * c⁻¹) * (m⁻¹ * (c * m * c⁻¹) * (n⁻¹ * (c * n * c⁻¹)))⁻¹ ∈ Z := by
 have e : (m * n)⁻¹ * (c * (m * n) * c⁻¹) * (m⁻¹ * (c * m * c⁻¹) * (n⁻¹ * (c * n * c⁻¹)))⁻¹ =
   n⁻¹ * (m⁻¹ * (c * m * c⁻¹)) * n⁻¹⁻¹ * (m⁻¹ * (c * m * c⁻¹))⁻¹ := by group
 rw [e]; exact hκ _ (M.mul_mem (M.inv_mem hm) (hMn.conj_mem m hm c)) _ (M.inv_mem hn)
theorem delta_inv_mem {G : Type*} [Group G] {M Z : Subgroup G} (hMn : M.Normal)
  (hκ : ∀ m ∈ M, ∀ n ∈ M, n * m * n⁻¹ * m⁻¹ ∈ Z) (c : G) {m : G} (hm : m ∈ M) :
  m⁻¹⁻¹ * (c * m⁻¹ * c⁻¹) * (m⁻¹ * (c * m * c⁻¹)) ∈ Z := by
 have e : m⁻¹⁻¹ * (c * m⁻¹ * c⁻¹) * (m⁻¹ * (c * m * c⁻¹)) =
   m * (c * m⁻¹ * c⁻¹) * m⁻¹ * (c * m⁻¹ * c⁻¹)⁻¹ := by group
 rw [e]; exact hκ _ (hMn.conj_mem _ (M.inv_mem hm) c) _ hm
theorem delta_delta_mem {G : Type*} [Group G] {M Z : Subgroup G} (hMn : M.Normal)
  (hsq : ∀ m ∈ M, m ^ 2 ∈ Z) (c : G) {m : G} (hm : m ∈ M) :
  (m⁻¹ * (c * m * c⁻¹))⁻¹ * (c * (m⁻¹ * (c * m * c⁻¹)) * c⁻¹) *
   (m⁻¹ * (c ^ 2 * m * (c ^ 2)⁻¹))⁻¹ ∈ Z := by
 have e : (m⁻¹ * (c * m * c⁻¹))⁻¹ * (c * (m⁻¹ * (c * m * c⁻¹)) * c⁻¹) *
   (m⁻¹ * (c ^ 2 * m * (c ^ 2)⁻¹))⁻¹ = (c * m⁻¹ * c⁻¹ * m) * (c * m⁻¹ * c⁻¹ * m) := by group
 rw [e, <- pow_two]; exact hsq _ (M.mul_mem (hMn.conj_mem _ (M.inv_mem hm) c) hm)
theorem exists_delta_preimage {G : Type*} [Group G] {M Z : Subgroup G} (hMn : M.Normal)
    (hκ : ∀ m ∈ M, ∀ n ∈ M, n * m * n⁻¹ * m⁻¹ ∈ Z) (c : G) (K : Subgroup G) (hZK : Z ≤ K) :
    ∃ D : Subgroup G, ∀ m : G, m ∈ D ↔ m ∈ M ∧ m⁻¹ * (c * m * c⁻¹) ∈ K := by
  refine ⟨{ carrier := {m | m ∈ M ∧ m⁻¹ * (c * m * c⁻¹) ∈ K}
            one_mem' := ⟨M.one_mem, by
              rw [inv_one, one_mul, mul_one, mul_inv_cancel]
              exact K.one_mem⟩
            mul_mem' := ?_
            inv_mem' := ?_ }, fun m => Iff.rfl⟩
  · rintro m n ⟨hm, hm'⟩ ⟨hn, hn'⟩
    exact ⟨M.mul_mem hm hn, (K.mul_mem_cancel_right (K.inv_mem (K.mul_mem hm' hn'))).mp
      (hZK (delta_mul_mem hMn hκ c hm hn))⟩
  · rintro m ⟨hm, hm'⟩
    exact ⟨M.inv_mem hm, (K.mul_mem_cancel_right hm').mp (hZK (delta_inv_mem hMn hκ c hm))⟩
theorem card_le_two_mul_of_idx {G : Type*} [Group G] [Finite G] {K L : Subgroup G}
  (h : ∀ m ∈ L, ∀ n ∈ L, m ∉ K -> n ∉ K -> m * n ∈ K) : Nat.card L ≤ 2 * Nat.card K := by
 classical
 by_cases hLK : ∃ k ∈ L, k ∉ K
 ·obtain ⟨k, hk, hk'⟩ := hLK
  exact card_le_two_mul_of_coset k (fun g hg => by
   by_cases hg' : g ∈ K
   ·exact Or.inl hg'
   ·exact Or.inr (h k hk g hg hk' hg'))
 ·exact card_le_two_mul_of_coset 1 (fun g hg =>
   Or.inl (by_contra fun h' => hLK ⟨g, hg, h'⟩))
theorem aux_surj {G : Type*} [Group G] (k d d₁ e d' : G) :
  k * d'⁻¹ = d₁⁻¹ * (d₁ * k * d⁻¹) * d₁⁻¹⁻¹ * (e * d₁)⁻¹ * (d' * (e * d)⁻¹)⁻¹ := by group
theorem O8Cfg.closure_facts [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a) {M : Subgroup H}
  (hM : M = Subgroup.normalClosure ({a} : Set H)) :
  M.Normal ∧ a ∈ M ∧ Subgroup.zpowers (x ^ 4) ≤ M ∧ (∀ m ∈ M, m ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) ∧
   (∀ m ∈ M, ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * m * o⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)) ∧
   ∀ m ∈ M, m ^ 2 ∈ Subgroup.zpowers (x ^ 4) := by
 have hMn : M.Normal := hM ▸ Subgroup.normalClosure_normal
 have haM : a ∈ M := hM ▸ Subgroup.subset_normalClosure (Set.mem_singleton a)
 have haa : a * a = 1 := by
  rw [<- pow_two]; exact hc.sq
 have htM : x ^ 4 ∈ M := by
  have e : x ^ 4 = a * (x * a * x⁻¹) := by rw [hc.x_conj_a, <- mul_assoc, haa, one_mul]
  rw [e]; exact M.mul_mem haM (hMn.conj_mem a haM x)
 exact ⟨hMn, haM, Subgroup.zpowers_le.mpr htM,
  fun m hm => (hc.normalClosure_facts (hM ▸ hm)).1,
  fun m hm => (hc.normalClosure_facts (hM ▸ hm)).2.1,
  fun m hm => (hc.normalClosure_facts (hM ▸ hm)).2.2⟩
structure SCh (H : Type) [Group H] (x a : H) (M D₁ D₂ D₃ : Subgroup H) : Prop where
 cl : M = Subgroup.normalClosure ({a} : Set H)
 mem₁ : ∀ m : H, m ∈ D₁ ↔ m ∈ M ∧ m⁻¹ * (x * m * x⁻¹) ∈ Subgroup.zpowers (x ^ 4)
 mem₂ : ∀ m : H, m ∈ D₂ ↔ m ∈ M ∧ m⁻¹ * (x * m * x⁻¹) ∈ D₁
 mem₃ : ∀ m : H, m ∈ D₃ ↔ m ∈ M ∧ m⁻¹ * (x * m * x⁻¹) ∈ D₂
 top : ∀ m ∈ M, m⁻¹ * (x * m * x⁻¹) ∈ D₃
 four : ∀ m : H, m ∈ D₁ ↔ m ∈ Subgroup.zpowers (x ^ 4) ∨ a * m ∈ Subgroup.zpowers (x ^ 4)
 idx₁ : ∀ m ∈ D₂, ∀ n ∈ D₂, m ∉ D₁ -> n ∉ D₁ -> m * n ∈ D₁
 idx₂ : ∀ m ∈ D₃, ∀ n ∈ D₃, m ∉ D₂ -> n ∉ D₂ -> m * n ∈ D₂
 idx₃ : ∀ m ∈ M, ∀ n ∈ M, m ∉ D₃ -> n ∉ D₃ -> m * n ∈ D₃
theorem O8Cfg.exists_chain [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  (hy : x ^ 2 ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) {M : Subgroup H}
  (hM : M = Subgroup.normalClosure ({a} : Set H)) :
  ∃ D₁ D₂ D₃ : Subgroup H, SCh H x a M D₁ D₂ D₃ := by
 obtain ⟨hMn, haM, hZM, hMO, hcomm, hsq⟩ := hc.closure_facts hM
 have hκ : ∀ m ∈ M, ∀ n ∈ M, n * m * n⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) :=
  fun m hm n hn => hcomm m hm n (hMO n hn)
 have hδM : ∀ m ∈ M, m⁻¹ * (x * m * x⁻¹) ∈ M := fun m hm =>
  M.mul_mem (M.inv_mem hm) (hMn.conj_mem m hm x)
 have haa : a * a = 1 := by
  rw [<- pow_two]; exact hc.sq
 have hpre : ∀ D K : Subgroup H, (∀ m : H, m ∈ D ↔ m ∈ M ∧ m⁻¹ * (x * m * x⁻¹) ∈ K) →
   Subgroup.zpowers (x ^ 4) ≤ D := by
  intro D K hD z hz; refine (hD z).mpr ⟨hZM hz, ?_⟩; rw [hc.conj_of_mem hz, inv_mul_cancel]
  exact K.one_mem
 have hstep : ∀ K₀ K D₀ D : Subgroup H, Subgroup.zpowers (x ^ 4) ≤ K₀ →
   (∀ m : H, m ∈ D₀ ↔ m ∈ M ∧ m⁻¹ * (x * m * x⁻¹) ∈ K₀) →
   (∀ m : H, m ∈ D ↔ m ∈ M ∧ m⁻¹ * (x * m * x⁻¹) ∈ K) →
   (∀ k ∈ K, ∀ k' ∈ K, k ∉ K₀ -> k' ∉ K₀ -> k * k' ∈ K₀) →
   ∀ m ∈ D, ∀ n ∈ D, m ∉ D₀ -> n ∉ D₀ -> m * n ∈ D₀ := by
  intro K₀ K D₀ D hZ hD₀ hD hidx m hm n hn hm' hn'; obtain ⟨hmM, hmK⟩ := (hD m).mp hm
  obtain ⟨hnM, hnK⟩ := (hD n).mp hn
  have h1 := hidx _ hmK _ hnK (fun h => hm' ((hD₀ m).mpr ⟨hmM, h⟩))
   (fun h => hn' ((hD₀ n).mpr ⟨hnM, h⟩))
  exact (hD₀ _).mpr ⟨M.mul_mem hmM hnM, (K₀.mul_mem_cancel_right (K₀.inv_mem h1)).mp
   (hZ (delta_mul_mem hMn hκ x hmM hnM))⟩
 obtain ⟨D₁, hD₁⟩ := exists_delta_preimage hMn hκ x (Subgroup.zpowers (x ^ 4)) le_rfl
 have hZ₁ := hpre D₁ _ hD₁; obtain ⟨D₂, hD₂⟩ := exists_delta_preimage hMn hκ x D₁ hZ₁
 have hZ₂ := hpre D₂ _ hD₂; obtain ⟨D₃, hD₃⟩ := exists_delta_preimage hMn hκ x D₂ hZ₂
 have hZ₃ := hpre D₃ _ hD₃; obtain ⟨D₄, hD₄⟩ := exists_delta_preimage hMn hκ x D₃ hZ₃
 have haD₁ : a ∈ D₁ := by
  refine (hD₁ a).mpr ⟨haM, ?_⟩; rw [hc.x_conj_a, inv_mul_cancel_left]
  exact Subgroup.mem_zpowers _
 have hfour : ∀ m : H, m ∈ D₁ ↔
   m ∈ Subgroup.zpowers (x ^ 4) ∨ a * m ∈ Subgroup.zpowers (x ^ 4) := by
  intro m; constructor
  ·intro hm
   obtain ⟨hmM, hmZ⟩ := (hD₁ m).mp hm; refine hc.mem_four_of_fixed hy (hMO m hmM) ?_
   have e : x * m * x⁻¹ * m⁻¹ = m * (m⁻¹ * (x * m * x⁻¹)) * m⁻¹ := by group
   rw [e, hc.conj_of_mem hmZ]; exact hmZ
  ·rintro (h | h)
   ·exact hZ₁ h
   ·exact (D₁.mul_mem_cancel_left haD₁).mp (hZ₁ h)
 have hidx₀ : ∀ k ∈ D₁, ∀ k' ∈ D₁, k ∉ Subgroup.zpowers (x ^ 4) →
   k' ∉ Subgroup.zpowers (x ^ 4) -> k * k' ∈ Subgroup.zpowers (x ^ 4) := by
  intro k hk k' hk' hkZ hk'Z; have h1 := ((hfour k).mp hk).resolve_left hkZ
  have h2 := ((hfour k').mp hk').resolve_left hk'Z
  have e : k * k' = (a⁻¹ * (a * k) * a⁻¹⁻¹) * (a⁻¹ * a⁻¹) * (a * k') := by group
  rw [e, hc.conj_of_mem h1, hc.a_inv, haa, mul_one]; exact Subgroup.mul_mem _ h1 h2
 have hidx₁ := hstep _ _ _ _ le_rfl hD₁ hD₂ hidx₀; have hidx₂ := hstep _ _ _ _ hZ₁ hD₂ hD₃ hidx₁
 have hidx₃ := hstep _ _ _ _ hZ₂ hD₃ hD₄ hidx₂
 have hy2 : ∀ m ∈ M, (m⁻¹ * (x ^ 2 * m * (x ^ 2)⁻¹))⁻¹ *
   (x ^ 2 * (m⁻¹ * (x ^ 2 * m * (x ^ 2)⁻¹)) * (x ^ 2)⁻¹) ∈ Subgroup.zpowers (x ^ 4) := by
  intro m hm; have h := delta_delta_mem hMn hsq (x ^ 2) hm
  have e : m⁻¹ * ((x ^ 2) ^ 2 * m * ((x ^ 2) ^ 2)⁻¹) = 1 := by
   rw [<- pow_mul, show 2 * 2 = 4 from rfl, <- hc.central m, mul_inv_cancel_right,
    inv_mul_cancel]
  rw [e, inv_one, mul_one] at h; exact h
 have hcongr : ∀ w z : H, z ∈ Subgroup.zpowers (x ^ 4) →
   (z * w)⁻¹ * (x ^ 2 * (z * w) * (x ^ 2)⁻¹) = w⁻¹ * (x ^ 2 * w * (x ^ 2)⁻¹) := by
  intro w z hz
  have e : (z * w)⁻¹ * (x ^ 2 * (z * w) * (x ^ 2)⁻¹) =
    w⁻¹ * (z⁻¹ * (x ^ 2 * z * (x ^ 2)⁻¹)) * (x ^ 2 * w * (x ^ 2)⁻¹) := by group
  rw [e, hc.conj_of_mem hz, inv_mul_cancel, mul_one]
 have hδ4 : ∀ m ∈ M, ∀ n : H, n = (m⁻¹ * (x * m * x⁻¹))⁻¹ * (x * (m⁻¹ * (x * m * x⁻¹)) * x⁻¹) →
   (n⁻¹ * (x * n * x⁻¹))⁻¹ * (x * (n⁻¹ * (x * n * x⁻¹)) * x⁻¹) ∈ Subgroup.zpowers (x ^ 4) := by
  intro m hm n hn; have hnM : n ∈ M := hn ▸ hδM _ (hδM m hm)
  have h1 := delta_delta_mem hMn hsq x hm; rw [<- hn] at h1
  have h2 := delta_delta_mem hMn hsq x hnM
  have e : n = (n * (m⁻¹ * (x ^ 2 * m * (x ^ 2)⁻¹))⁻¹) * (m⁻¹ * (x ^ 2 * m * (x ^ 2)⁻¹)) :=
   (inv_mul_cancel_right _ _).symm
  have h3 : n⁻¹ * (x ^ 2 * n * (x ^ 2)⁻¹) ∈ Subgroup.zpowers (x ^ 4) := by
   rw [e, hcongr _ _ h1]; exact hy2 m hm
  exact (Subgroup.mul_mem_cancel_right _ (Subgroup.inv_mem _ h3)).mp h2
 have htop : ∀ m ∈ M, m⁻¹ * (x * m * x⁻¹) ∈ D₃ := by
  intro m hm; have h1 := hδM m hm; have h2 := hδM _ h1; have h3 := hδM _ h2
  exact (hD₃ _).mpr ⟨h1, (hD₂ _).mpr ⟨h2, (hD₁ _).mpr ⟨h3, hδ4 m hm _ rfl⟩⟩⟩
 exact ⟨D₁, D₂, D₃, hM, hD₁, hD₂, hD₃, htop, hfour, hidx₁, hidx₂,
  fun m hm n hn hm' hn' => hidx₃ m ((hD₄ m).mpr ⟨hm, htop m hm⟩) n
   ((hD₄ n).mpr ⟨hn, htop n hn⟩) hm' hn'⟩
theorem SCh.le (hc : O8Cfg H x a) {M D₁ D₂ D₃ : Subgroup H} (hs : SCh H x a M D₁ D₂ D₃) :
  Subgroup.zpowers (x ^ 4) ≤ D₁ ∧ D₁ ≤ D₂ ∧ D₂ ≤ D₃ ∧ D₃ ≤ M ∧ a ∈ D₁ ∧
   a ∉ Subgroup.zpowers (x ^ 4) := by
 have hZ₁ : Subgroup.zpowers (x ^ 4) ≤ D₁ := fun z hz => (hs.four z).mpr (Or.inl hz)
 have h12 : D₁ ≤ D₂ := fun m hm =>
  (hs.mem₂ m).mpr ⟨((hs.mem₁ m).mp hm).1, hZ₁ ((hs.mem₁ m).mp hm).2⟩
 refine ⟨hZ₁, h12, fun m hm => (hs.mem₃ m).mpr ⟨((hs.mem₂ m).mp hm).1,
  h12 ((hs.mem₂ m).mp hm).2⟩, fun m hm => ((hs.mem₃ m).mp hm).1, (hs.four a).mpr (Or.inr ?_),
  fun h => ?_⟩
 ·rw [<- pow_two, hc.sq]
  exact Subgroup.one_mem _
 ·rcases (mem_zpowers_iff_of_mul_self hc.t_mul_t a).mp h with h | h
  ·exact hc.a_ne_one h
  ·exact hc.a_ne_t h
theorem SCh.cases [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a) {M D₁ D₂ D₃ : Subgroup H}
  (hs : SCh H x a M D₁ D₂ D₃) :
  (¬ M ≤ D₁ -> Nat.card D₂ = 8) ∧
   (M ≤ D₂ ∨ ((Nat.card M = 16 ∨ Nat.card M = 32) ∧ (Nat.card M = 32 →
    (∃ m ∈ M, m ∉ D₃) ∧ ∀ k ∈ D₃, ∃ m ∈ M,
     k * (m⁻¹ * (x * m * x⁻¹))⁻¹ ∈ Subgroup.zpowers (x ^ 4)))) := by
 classical
 obtain ⟨hMn, haM, hZM, hMO, hcomm, hsq⟩ := hc.closure_facts hs.cl
 obtain ⟨hZ₁, h12, h23, h3M, haD₁, haZ⟩ := hs.le hc
 have hκ : ∀ m ∈ M, ∀ n ∈ M, n * m * n⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) :=
  fun m hm n hn => hcomm m hm n (hMO n hn)
 have hZ2 : Nat.card (Subgroup.zpowers (x ^ 4)) = 2 := by
  rw [Nat.card_zpowers]; exact orderOf_eq_prime (by rw [pow_two]; exact hc.t_mul_t) hc.t_ne_one
 have hD₁4 : Nat.card D₁ = 4 := by
  have h1 := card_le_two_mul_of_coset (K := Subgroup.zpowers (x ^ 4)) (L := D₁) a
   (fun g hg => (hs.four g).mp hg)
  have h2 := two_mul_card_le_of_lt (lt_of_le_of_ne hZ₁ (fun e => haZ (e ▸ haD₁)))
  omega
 have c2 := card_le_two_mul_of_idx hs.idx₁; have c3 := card_le_two_mul_of_idx hs.idx₂
 have c4 := card_le_two_mul_of_idx hs.idx₃
 have hsurj : ∀ (K₀ K : Subgroup H) (m₁ : H), m₁ ∈ M -> m₁⁻¹ * (x * m₁ * x⁻¹) ∈ K →
   m₁⁻¹ * (x * m₁ * x⁻¹) ∉ K₀ -> (∀ k ∈ K, ∀ k' ∈ K, k ∉ K₀ -> k' ∉ K₀ -> k * k' ∈ K₀) →
   (∀ k ∈ K₀, ∃ m ∈ M, k * (m⁻¹ * (x * m * x⁻¹))⁻¹ ∈ Subgroup.zpowers (x ^ 4)) →
   ∀ k ∈ K, ∃ m ∈ M, k * (m⁻¹ * (x * m * x⁻¹))⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
  intro K₀ K m₁ hm₁ hm₁K hm₁K₀ hidx hIH k hk; by_cases hk' : k ∈ K₀
  ·exact hIH k hk'
  ·obtain ⟨m, hm, hz⟩ := hIH _ (hidx _ hm₁K k hk hm₁K₀ hk')
   refine ⟨m₁⁻¹ * m, M.mul_mem (M.inv_mem hm₁) hm, ?_⟩
   rw [aux_surj k (m⁻¹ * (x * m * x⁻¹)) (m₁⁻¹ * (x * m₁ * x⁻¹))
    (m₁⁻¹⁻¹ * (x * m₁⁻¹ * x⁻¹)) _, hc.conj_of_mem hz]
   exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hz
    (Subgroup.inv_mem _ (delta_inv_mem hMn hκ x hm₁)))
    (Subgroup.inv_mem _ (delta_mul_mem hMn hκ x (M.inv_mem hm₁) hm))
 have hstab : D₃ ≤ D₂ -> M ≤ D₂ := fun h m hm =>
  h ((hs.mem₃ m).mpr ⟨hm, h (hs.top m hm)⟩)
 by_cases hM2 : M ≤ D₂
 ·refine ⟨fun hM1 => ?_, Or.inl hM2⟩
  obtain ⟨m, hm, hm'⟩ := SetLike.not_le_iff_exists.mp hM1
  have h2 := two_mul_card_le_of_lt (lt_of_le_of_ne h12 (fun e => hm' (e ▸ hM2 hm)))
  omega
 ·obtain ⟨m₃, hm₃, hm₃'⟩ := SetLike.not_le_iff_exists.mp (fun h => hM2 (hstab h))
  obtain ⟨hm₃M, hm₂⟩ := (hs.mem₃ m₃).mp hm₃
  have hm₂' : m₃⁻¹ * (x * m₃ * x⁻¹) ∉ D₁ := fun h => hm₃' ((hs.mem₂ m₃).mpr ⟨hm₃M, h⟩)
  have l12 := two_mul_card_le_of_lt (lt_of_le_of_ne h12 (fun e => hm₂' (e ▸ hm₂)))
  have l23 := two_mul_card_le_of_lt (lt_of_le_of_ne h23 (fun e => hm₃' (e ▸ hm₃)))
  refine ⟨fun _ => by omega, Or.inr ?_⟩
  by_cases hM3 : M ≤ D₃
  ·have e : Nat.card M = Nat.card D₃ := by rw [le_antisymm hM3 h3M]
   exact ⟨Or.inl (by omega), fun h => by omega⟩
  ·obtain ⟨m₄, hm₄, hm₄'⟩ := SetLike.not_le_iff_exists.mp hM3
   have l34 := two_mul_card_le_of_lt (lt_of_le_of_ne h3M (fun e => hm₄' (e ▸ hm₄)))
   refine ⟨Or.inr (by omega), fun _ => ⟨⟨m₄, hm₄, hm₄'⟩, ?_⟩⟩
   obtain ⟨hm₂M, hm₁⟩ := (hs.mem₂ _).mp hm₂
   have hm₁' : (m₃⁻¹ * (x * m₃ * x⁻¹))⁻¹ * (x * (m₃⁻¹ * (x * m₃ * x⁻¹)) * x⁻¹) ∉
     Subgroup.zpowers (x ^ 4) := fun h => hm₂' ((hs.mem₁ _).mpr ⟨hm₂M, h⟩)
   have s₁ := hsurj _ D₁ _ hm₂M hm₁ hm₁' (fun k hk k' hk' hkZ hk'Z => by
    have h1 := ((hs.four k).mp hk).resolve_left hkZ
    have h2 := ((hs.four k').mp hk').resolve_left hk'Z
    have e : k * k' = (a⁻¹ * (a * k) * a⁻¹⁻¹) * (a⁻¹ * a⁻¹) * (a * k') := by group
    rw [e, hc.conj_of_mem h1, hc.a_inv, <- pow_two, hc.sq, mul_one]
    exact Subgroup.mul_mem _ h1 h2) (fun k hk => ⟨1, M.one_mem, by
    rw [inv_one, one_mul, mul_one, mul_inv_cancel, inv_one, mul_one]
    exact hk⟩)
   have s₂ := hsurj _ D₂ _ hm₃M hm₂ hm₂' hs.idx₁ s₁
   exact hsurj _ D₃ _ hm₄ (hs.top m₄ hm₄)
    (fun h => hm₄' ((hs.mem₃ m₄).mpr ⟨hm₄, h⟩)) hs.idx₂ s₂
theorem SCh.sq_fixes [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a) {M D₁ D₂ D₃ : Subgroup H}
  (hs : SCh H x a M D₁ D₂ D₃) {m : H} (hm : m ∈ D₂) :
  x ^ 2 * m * (x ^ 2)⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
 obtain ⟨hMn, haM, hZM, hMO, hcomm, hsq⟩ := hc.closure_facts hs.cl
 obtain ⟨hmM, hm₁⟩ := (hs.mem₂ m).mp hm; have h1 := delta_delta_mem hMn hsq x hmM
 have h2 := ((hs.mem₁ _).mp hm₁).2
 have h3 : m⁻¹ * (x ^ 2 * m * (x ^ 2)⁻¹) ∈ Subgroup.zpowers (x ^ 4) := by
  have h4 := (Subgroup.mul_mem_cancel_left _ h2).mp h1; have h5 := Subgroup.inv_mem _ h4
  rwa [inv_inv] at h5
 have e : x ^ 2 * m * (x ^ 2)⁻¹ * m⁻¹ = m * (m⁻¹ * (x ^ 2 * m * (x ^ 2)⁻¹)) * m⁻¹ := by group
 rw [e, hc.conj_of_mem h3]; exact h3
theorem eq_one_of_pow_three_of_pow_two {G : Type*} [Group G] {d : G} (h3 : d ^ 3 = 1) {k : ℕ}
  (h2 : d ^ 2 ^ k = 1) : d = 1 := by
 have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h3) (orderOf_dvd_of_pow_eq_one h2)
 have hcop : Nat.gcd 3 (2 ^ k) = 1 := Nat.Coprime.pow_right k (by decide)
 rw [hcop] at h; exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h)
theorem commutator_pow_three {G : Type*} [Group G] {u o : G} (hu : u ^ 3 = 1)
  (hd : u * (u * o * u⁻¹ * o⁻¹) * u⁻¹ = u * o * u⁻¹ * o⁻¹) : (u * o * u⁻¹ * o⁻¹) ^ 3 = 1 := by
 have hu' : u * u * u = 1 := by rw [<- hu, pow_succ, pow_succ, pow_one]
 have e : (u * u * u) * o * (u * u * u)⁻¹ = (u * (u * (u * o * u⁻¹ * o⁻¹) * u⁻¹) * u⁻¹) *
   (u * (u * o * u⁻¹ * o⁻¹) * u⁻¹) * (u * o * u⁻¹ * o⁻¹) * o := by group
 rw [hd, hd, hu', one_mul, inv_one, mul_one] at e
 have e' : 1 * o = (u * o * u⁻¹ * o⁻¹) * (u * o * u⁻¹ * o⁻¹) * (u * o * u⁻¹ * o⁻¹) * o := by
  rw [one_mul]; exact e
 rw [pow_succ, pow_succ, pow_one]; exact (mul_right_cancel e').symm
theorem commute_of_a_central {M : Subgroup H} (hM : M = Subgroup.normalClosure ({a} : Set H))
  (ha : ∀ m ∈ M, a * m = m * a) : ∀ m ∈ M, ∀ n ∈ M, m * n = n * m := by
 have hMn : M.Normal := hM ▸ Subgroup.normalClosure_normal; intro m hm; rw [hM] at hm
 refine normalClosure_singleton_induction (P := fun m => ∀ n ∈ M, m * n = n * m)
  (fun n _ => by rw [one_mul, mul_one]) (fun g n hn => ?_)
  (fun m m' h h' n hn => ((show Commute m n from h n hn).mul_left
   (show Commute m' n from h' n hn)).eq)
  (fun m h n hn => ((show Commute m n from h n hn).inv_left).eq) hm
 have h1 : Commute a (g⁻¹ * n * g⁻¹⁻¹) := ha _ (hMn.conj_mem n hn g⁻¹)
 have h2 := (Commute.conj_iff g).mpr h1; have e : g * (g⁻¹ * n * g⁻¹⁻¹) * g⁻¹ = n := by group
 rw [e] at h2; exact h2.eq
theorem O8Cfg.le_of_centralizes_closure [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  (hy : x ^ 2 ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) {M : Subgroup H}
  (hM : M = Subgroup.normalClosure ({a} : Set H))
  (hnab : ¬ ∀ m ∈ M, ∀ n ∈ M, m * n = n * m) (N : Subgroup H) (hN : N.Normal)
  (hNO : N ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hNM : ∀ d ∈ N, ∀ m ∈ M, d * m = m * d) :
  N ≤ Subgroup.zpowers (x ^ 4) := by
 by_contra h; exact hnab (commute_of_a_central hM (hNM a (hc.a_mem_of_normal hy N hN hNO h)))
theorem O8Cfg.eq_one_of_centralizes [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  {M : Subgroup H} (hM : M = Subgroup.normalClosure ({a} : Set H)) {u : H} (hu : u ^ 3 = 1)
  (huM : ∀ m ∈ M, u * m * u⁻¹ = m)
  (huC : ∀ d ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), (∀ m ∈ M, d * m = m * d) -> u * d * u⁻¹ = d) : u = 1 := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have hMn : M.Normal := hM ▸ Subgroup.normalClosure_normal
 have huM' : ∀ m ∈ M, u⁻¹ * m * u⁻¹⁻¹ = m := by
  intro m hm; have e : u⁻¹ * (u * m * u⁻¹) * u⁻¹⁻¹ = m := by group
  rw [huM m hm] at e; exact e
 have hpow : ∀ d ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), d ^ 3 = 1 -> d = 1 := by
  intro d hd h3; obtain ⟨k, hk⟩ := (normalPCore_isPGroup (G := H) 2) ⟨d, hd⟩
  exact eq_one_of_pow_three_of_pow_two h3 (congrArg Subtype.val hk)
 have huO : ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), u * o = o * u := by
  intro o ho
  have hdO : u * o * u⁻¹ * o⁻¹ ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
   Subgroup.mul_mem _ (hOn.conj_mem o ho u) (Subgroup.inv_mem _ ho)
  have hdM : ∀ m ∈ M, (u * o * u⁻¹ * o⁻¹) * m = m * (u * o * u⁻¹ * o⁻¹) := by
   intro m hm; apply mul_inv_eq_iff_eq_mul.mp
   have e : (u * o * u⁻¹ * o⁻¹) * m * (u * o * u⁻¹ * o⁻¹)⁻¹ =
     u * (o * (u⁻¹ * (o⁻¹ * m * o⁻¹⁻¹) * u⁻¹⁻¹) * o⁻¹) * u⁻¹ := by group
   have e2 : o * (o⁻¹ * m * o⁻¹⁻¹) * o⁻¹ = m := by group
   rw [e, huM' _ (hMn.conj_mem m hm o⁻¹), e2, huM m hm]
  have h1 := hpow _ hdO (commutator_pow_three hu (huC _ hdO hdM))
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)
 obtain ⟨k, hk⟩ := (normalPCore_isPGroup (G := H) 2) ⟨u, hc.mem_of_centralizes huO⟩
 exact eq_one_of_pow_three_of_pow_two hu (congrArg Subtype.val hk)
theorem SCh.abelian_facts [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  {M D₁ D₂ D₃ : Subgroup H} (hs : SCh H x a M D₁ D₂ D₃)
  (hab : ∀ m ∈ M, ∀ n ∈ M, m * n = n * m) (hM1 : ¬ M ≤ D₁) :
  Nat.card M ≤ 16 ∧ ∀ u : H, u ^ 3 = 1 -> (∀ m ∈ M, u * m * u⁻¹ = m) →
   ∀ d ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), (∀ m ∈ M, d * m = m * d) -> u * d * u⁻¹ = d := by
 classical
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 obtain ⟨hMn, haM, hZM, hMO, hcomm, hsq⟩ := hc.closure_facts hs.cl
 obtain ⟨hZ₁, h12, h23, h3M, haD₁, haZ⟩ := hs.le hc; have h2M : D₂ ≤ M := h23.trans h3M
 have hD₂8 := (hs.cases hc).1 hM1
 have hsq1 : ∀ m ∈ M, m ^ 2 = 1 := by
  intro m hm
  have key : m ∈ M ∧ m ^ 2 = 1 := by
   have hm' := hm; rw [hs.cl] at hm'
   exact normalClosure_singleton_induction (P := fun m => m ∈ M ∧ m ^ 2 = 1)
    ⟨M.one_mem, one_pow 2⟩
    (fun g => ⟨hMn.conj_mem a haM g, by rw [conj_pow, hc.sq, mul_one, mul_inv_cancel]⟩)
    (fun m n hm hn => ⟨M.mul_mem hm.1 hn.1, by
     rw [(show Commute m n from hab m hm.1 n hn.1).mul_pow, hm.2, hn.2, one_mul]⟩)
    (fun m hm => ⟨M.inv_mem hm.1, by rw [inv_pow, hm.2, inv_one]⟩) hm'
  exact key.2
 have hxD₂ : ∀ b ∈ D₂, x * b * x⁻¹ ∈ D₂ := by
  intro b hb; have e : x * b * x⁻¹ = b * (b⁻¹ * (x * b * x⁻¹)) := by group
  rw [e]; exact D₂.mul_mem hb (h12 ((hs.mem₂ b).mp hb).2)
 have hxD₂' : ∀ b ∈ D₂, x⁻¹ * b * x ∈ D₂ := by
  intro b hb
  have h1 := (Subgroup.mem_normalizer_iff.mp
   (mem_normalizer_of_forall_conj_mem hxD₂)) (x⁻¹ * b * x)
  refine h1.mpr ?_; have e : x * (x⁻¹ * b * x) * x⁻¹ = b := by group
  rw [e]; exact hb
 obtain ⟨D, hD⟩ : ∃ D : Subgroup H,
   D = (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ⊓ Subgroup.centralizer (D₂ : Set H) := ⟨_, rfl⟩
 have hDmem : ∀ d : H, d ∈ D ↔ d ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧ ∀ b ∈ D₂, b * d = d * b := by
  intro d; rw [hD, Subgroup.mem_inf, Subgroup.mem_centralizer_iff]; rfl
 have hDp : IsPGroup 2 D := (normalPCore_isPGroup 2).to_le (hD ▸ inf_le_left)
 have hMD : M ≤ D := fun m hm => (hDmem m).mpr ⟨hMO m hm, fun b hb => hab b (h2M hb) m hm⟩
 have hD16 : Nat.card D ≤ 16 := by
  refine card_le_sixteen_of_centralizes_eight hc.ord hc.centralizer_eq D₂ D hD₂8
   (fun b hb => hsq1 b (h2M hb)) (hZ₁.trans h12 (Subgroup.mem_zpowers _)) hxD₂
   (h2M.trans hMD) hDp (fun d hd b hb => (((hDmem d).mp hd).2 b hb).symm) (fun d hd => ?_)
  refine (hDmem _).mpr ⟨hOn.conj_mem d ((hDmem d).mp hd).1 x, fun b hb => ?_⟩
  have h1 : Commute (x⁻¹ * b * x) d := ((hDmem d).mp hd).2 _ (hxD₂' b hb)
  have h2 := (Commute.conj_iff x).mpr h1; have e : x * (x⁻¹ * b * x) * x⁻¹ = b := by group
  rw [e] at h2; exact h2.eq
 refine ⟨(Subgroup.card_le_of_le hMD).trans hD16, fun u hu huM d hdO hdM => ?_⟩
 have huD : ∀ v ∈ D, u * v * u⁻¹ ∈ D := by
  intro v hv; refine (hDmem _).mpr ⟨hOn.conj_mem v ((hDmem v).mp hv).1 u, fun b hb => ?_⟩
  have h1 : Commute b v := ((hDmem v).mp hv).2 b hb; have h2 := (Commute.conj_iff u).mpr h1
  rw [huM b (h2M hb)] at h2; exact h2.eq
 obtain ⟨C, hC⟩ : ∃ C : Subgroup H, C = D ⊓ Subgroup.centralizer ({u} : Set H) := ⟨_, rfl⟩
 have hCmem : ∀ v : H, v ∈ C ↔ v ∈ D ∧ u * v * u⁻¹ = v := by
  intro v
  rw [hC, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, mul_inv_eq_iff_eq_mul]
  exact and_congr_right (fun _ => eq_comm)
 have hCD : C ≤ D := hC ▸ inf_le_left
 have hMC : M ≤ C := fun m hm => (hCmem m).mpr ⟨hMD hm, huM m hm⟩
 have hmod := card_modEq_card_fixed_of_pow_three hu D C huD hCmem
 have hpow : ∀ n : ℕ, (∃ k : ℕ, n = 2 ^ k) -> 8 ≤ n -> n ≤ 16 -> n = 8 ∨ n = 16 := by
  rintro n ⟨k, rfl⟩ h8 h16
  have hk5 : k < 5 := by
   by_contra h; have h' := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_of_not_lt h)
   norm_num at h'; omega
  interval_cases k <;> omega
 have c1 := Subgroup.card_le_of_le (h2M.trans hMC); have c2 := Subgroup.card_le_of_le hCD
 have hDc := hpow _ (IsPGroup.iff_card.mp hDp) (by omega) hD16
 have hCc := hpow _ (IsPGroup.iff_card.mp (hDp.to_le hCD)) (by omega) (by omega)
 have hcard : Nat.card D ≤ Nat.card C := by
  unfold Nat.ModEq at hmod; omega
 have hCeq : C = D := Subgroup.eq_of_le_of_card_ge hCD hcard
 have hdD : d ∈ D := (hDmem d).mpr ⟨hdO, fun b hb => (hdM b (h2M hb)).symm⟩
 rw [<- hCeq] at hdD; exact ((hCmem d).mp hdD).2
theorem SCh.eq_one_of_centralizes [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  (hy : x ^ 2 ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) {M D₁ D₂ D₃ : Subgroup H} (hs : SCh H x a M D₁ D₂ D₃)
  (hM1 : ¬ M ≤ D₁) {u : H} (hu : u ^ 3 = 1) (huM : ∀ m ∈ M, u * m * u⁻¹ = m) : u = 1 := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 obtain ⟨hMn, -, -, -, -, -⟩ := hc.closure_facts hs.cl
 by_cases hab : ∀ m ∈ M, ∀ n ∈ M, m * n = n * m
 ·exact hc.eq_one_of_centralizes hs.cl hu huM ((hs.abelian_facts hc hab hM1).2 u hu huM)
 ·refine hc.eq_one_of_centralizes hs.cl hu huM (fun d hdO hdM => ?_)
  have hle := hc.le_of_centralizes_closure hy hs.cl hab
   ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ⊓ Subgroup.centralizer (M : Set H)) inferInstance inf_le_left
   (fun d hd m hm => ((Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp hd).2) m hm).symm)
  exact hc.conj_of_mem (hle (Subgroup.mem_inf.mpr ⟨hdO,
   Subgroup.mem_centralizer_iff.mpr (fun m hm => (hdM m hm).symm)⟩)) u
theorem SCh.mem_core_of_fixes [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
    (hy : x ^ 2 ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) {M D₁ D₂ D₃ : Subgroup H} (hs : SCh H x a M D₁ D₂ D₃)
    (hM1 : ¬ M ≤ D₁) {h : H} (hh : ∀ m ∈ M, h * m * h⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)) :
    h ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
  obtain ⟨hMn, -, -, -, -, -⟩ := hc.closure_facts hs.cl
  obtain ⟨N, hN⟩ : ∃ N : Subgroup H, ∀ h : H, h ∈ N ↔
      ∀ m ∈ M, h * m * h⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
    refine ⟨{ carrier := {h | ∀ m ∈ M, h * m * h⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)}
              one_mem' := fun m _ => by
                rw [one_mul, inv_one, mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
              mul_mem' := ?_
              inv_mem' := ?_ }, fun h => Iff.rfl⟩
    · intro h k hh hk m hm
      have e : (h * k) * m * (h * k)⁻¹ * m⁻¹ =
          (h * (k * m * k⁻¹ * m⁻¹) * h⁻¹) * (h * m * h⁻¹ * m⁻¹) := by group
      rw [e, hc.conj_of_mem (hk m hm)]; exact Subgroup.mul_mem _ (hk m hm) (hh m hm)
    · intro h hh m hm
      have e : h⁻¹ * m * h⁻¹⁻¹ * m⁻¹ = h⁻¹ * (h * m * h⁻¹ * m⁻¹)⁻¹ * h⁻¹⁻¹ := by group
      rw [e, hc.conj_of_mem (Subgroup.inv_mem _ (hh m hm))]; exact Subgroup.inv_mem _ (hh m hm)
  have hNn : N.Normal := by
    refine ⟨fun k hk g => (hN _).mpr (fun m hm => ?_)⟩
    have h1 := (hN k).mp hk _ (hMn.conj_mem m hm g⁻¹)
    have e : (g * k * g⁻¹) * m * (g * k * g⁻¹)⁻¹ * m⁻¹ =
        g * (k * (g⁻¹ * m * g⁻¹⁻¹) * k⁻¹ * (g⁻¹ * m * g⁻¹⁻¹)⁻¹) * g⁻¹ := by group
    rw [e, hc.conj_of_mem h1]; exact h1
  have hNp : IsPGroup 2 N := by
    refine isPGroup_two_of_no_three hc.gc.primes N (fun u hu hu3 => ?_)
    refine hs.eq_one_of_centralizes hc hy hM1 hu3 (fun m hm => ?_)
    have hz := (hN u).mp hu m hm; have h3 := commutator_pow_three hu3 (hc.conj_of_mem hz u)
    have h2 : (u * m * u⁻¹ * m⁻¹) ^ 2 ^ 1 = 1 := by
      rw [pow_one, pow_two]; rcases (mem_zpowers_iff_of_mul_self hc.t_mul_t _).mp hz with h' | h'
      · rw [h', one_mul]
      · rw [h']
        exact hc.t_mul_t
    exact mul_inv_eq_one.mp (eq_one_of_pow_three_of_pow_two h3 h2)
  exact le_normalPCore hNn hNp ((hN h).mpr hh)
end O8s

-- ===== O8s2 =====

section O8s2
theorem conj_conj_of_commute {G : Type*} [Group G] {k u : G} (h : k * u = u * k) (m : G) :
  k * (u * m * u⁻¹) * k⁻¹ = u * (k * m * k⁻¹) * u⁻¹ := by
 calc k * (u * m * u⁻¹) * k⁻¹ = (k * u) * m * (k * u)⁻¹ := by group
  _ = (u * k) * m * (u * k)⁻¹ := by rw [h]
  _ = u * (k * m * k⁻¹) * u⁻¹ := by group
theorem exists_fixed_mod {G : Type*} [Group G] (Z M : Subgroup G) (hZ : Z.Normal) (k : G) :
    ∃ F : Subgroup G, ∀ m : G, m ∈ F ↔ m ∈ M ∧ k * m * k⁻¹ * m⁻¹ ∈ Z :=
  ⟨{ carrier := {m | m ∈ M ∧ k * m * k⁻¹ * m⁻¹ ∈ Z}
     one_mem' := ⟨M.one_mem, by
       have e : k * 1 * k⁻¹ * (1 : G)⁻¹ = 1 := by group
       rw [e]
       exact Z.one_mem⟩
     mul_mem' := fun {a b} ha hb => ⟨M.mul_mem ha.1 hb.1, by
       have e : k * (a * b) * k⁻¹ * (a * b)⁻¹ =
           (k * a * k⁻¹ * a⁻¹) * (a * (k * b * k⁻¹ * b⁻¹) * a⁻¹) := by group
       rw [e]
       exact Z.mul_mem ha.2 (hZ.conj_mem _ hb.2 a)⟩
     inv_mem' := fun {a} ha => ⟨M.inv_mem ha.1, by
       have e : k * a⁻¹ * k⁻¹ * a⁻¹⁻¹ = a⁻¹ * (k * a * k⁻¹ * a⁻¹)⁻¹ * a⁻¹⁻¹ := by group
       rw [e]
       exact hZ.conj_mem _ (Z.inv_mem ha.2) a⁻¹⟩ }, fun _ => Iff.rfl⟩
theorem conj_mem_of_fixed_mod {G : Type*} [Group G] {Z M F : Subgroup G} (hZ : Z.Normal)
  (hM : M.Normal) {k u : G} (hF : ∀ m : G, m ∈ F ↔ m ∈ M ∧ k * m * k⁻¹ * m⁻¹ ∈ Z)
  (hku : k * u = u * k) : ∀ s ∈ F, u * s * u⁻¹ ∈ F := by
 intro s hs; obtain ⟨hsM, hsZ⟩ := (hF s).mp hs; refine (hF _).mpr ⟨hM.conj_mem s hsM u, ?_⟩
 have e : k * (u * s * u⁻¹) * k⁻¹ * (u * s * u⁻¹)⁻¹ = u * (k * s * k⁻¹ * s⁻¹) * u⁻¹ := by
  rw [conj_conj_of_commute hku]; group
 rw [e]; exact hZ.conj_mem _ hsZ u
theorem mem_or_mul_mem_of_card_le {G : Type*} [Group G] [Finite G] {K Q : Subgroup G}
  (hKQ : K ≤ Q) (hcard : Nat.card Q ≤ 2 * Nat.card K) {c : G} (hcQ : c ∈ Q) (hcK : c ∉ K)
  (hcc : c * c ∈ K) (hc : ∀ r ∈ K, c * r * c⁻¹ ∈ K) (hc' : ∀ r ∈ K, c⁻¹ * r * c ∈ K) :
  ∀ q ∈ Q, q ∈ K ∨ c * q ∈ K := by
 obtain ⟨N, hN⟩ := exists_subgroup_union_coset_of_mul_self_mem K hcc hc hc'
 have hKN : K < N := by
  refine lt_of_le_of_ne (fun r hr => (hN r).mpr (Or.inl hr)) (fun e => hcK ?_)
  have h1 : c⁻¹ ∈ N := (hN _).mpr (Or.inr (by rw [mul_inv_cancel]; exact K.one_mem))
  rw [<- e] at h1; exact inv_mem_iff.mp h1
 have hNQ : N ≤ Q := by
  intro r hr; rcases (hN r).mp hr with h | h
  ·exact hKQ h
  ·have h1 := Q.mul_mem (Q.inv_mem hcQ) (hKQ h)
   rwa [inv_mul_cancel_left] at h1
 have h1 := two_mul_card_le_of_lt hKN
 have h2 : N = Q := Subgroup.eq_of_le_of_card_ge hNQ (by omega)
 intro q hq; rw [<- h2] at hq; exact (hN q).mp hq
theorem eq_of_dvd_thirty_two {d : ℕ} (hd : d ∣ 32) :
  d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16 ∨ d = 32 := by
 have h1 := Nat.le_of_dvd (by norm_num) hd
 interval_cases d <;> omega
structure PairCfg (H : Type) [Group H] (t : H) (O M : Subgroup H) (u g : H) : Prop where
 tt : t * t = 1
 t1 : t ≠ 1
 tc : ∀ k : H, k * t = t * k
 On : O.Normal
 O2 : IsPGroup 2 O
 Mn : M.Normal
 MO : M ≤ O
 tM : t ∈ M
 comm : ∀ m ∈ M, ∀ o ∈ O, o * m * o⁻¹ * m⁻¹ ∈ Subgroup.zpowers t
 sq : ∀ m ∈ M, m * m ∈ Subgroup.zpowers t
 ker : ∀ k : H, (∀ m ∈ M, k * m * k⁻¹ * m⁻¹ ∈ Subgroup.zpowers t) -> k ∈ O
 u3 : u ^ 3 = 1
 uO : u ∉ O
 gu : g * u = u * g
 gg : g * g ∈ O
 gO : g ∉ O
variable {H : Type} [Group H] {t u g : H} {O M : Subgroup H}

theorem PairCfg.commute (h : PairCfg H t O M u g) {z : H} (hz : z ∈ Subgroup.zpowers t)
  (k : H) : Commute z k := by
 obtain ⟨i, rfl⟩ := hz; exact Commute.zpow_left (h.tc k).symm i
theorem PairCfg.zn (h : PairCfg H t O M u g) : (Subgroup.zpowers t).Normal :=
 ⟨fun z hz k => by
  rw [(h.commute hz k).symm.eq, mul_inv_cancel_right]
  exact hz⟩
theorem PairCfg.zmem (h : PairCfg H t O M u g) (z : H) :
  z ∈ Subgroup.zpowers t ↔ z = 1 ∨ z = t :=
 mem_zpowers_iff_of_mul_self h.tt z
theorem PairCfg.z_mul_self (h : PairCfg H t O M u g) {z : H} (hz : z ∈ Subgroup.zpowers t) :
  z * z = 1 := by
 rcases (h.zmem z).mp hz with e | e
 ·rw [e, mul_one]
 ·rw [e, h.tt]
theorem PairCfg.card_z (h : PairCfg H t O M u g) : Nat.card (Subgroup.zpowers t) = 2 := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; rw [Nat.card_zpowers]
 exact orderOf_eq_prime (by rw [pow_two]; exact h.tt) h.t1
theorem PairCfg.z_le (h : PairCfg H t O M u g) : Subgroup.zpowers t ≤ M :=
 Subgroup.zpowers_le.mpr h.tM
theorem PairCfg.uuu (h : PairCfg H t O M u g) : u * u * u = 1 := by
 rw [<- h.u3, pow_succ, pow_two]
theorem PairCfg.conj_eq_of_mem (h : PairCfg H t O M u g) {m : H}
  (hm : u * m * u⁻¹ * m⁻¹ ∈ Subgroup.zpowers t) : u * m * u⁻¹ = m := by
 rcases (h.zmem _).mp hm with h1 | h1
 ·exact mul_inv_eq_one.mp h1
 ·have e1 : u * m * u⁻¹ = t * m := mul_inv_eq_iff_eq_mul.mp h1
  have e2 : u * (t * m) * u⁻¹ = m := by
   calc u * (t * m) * u⁻¹ = (u * t) * m * u⁻¹ := by group
    _ = t * (u * m * u⁻¹) := by rw [h.tc u]; group
    _ = m := by rw [e1, <- mul_assoc, h.tt, one_mul]
  have e3 : m = t * m := by
   calc m = (u * u * u) * m * (u * u * u)⁻¹ := by rw [h.uuu]; group
    _ = u * (u * (u * m * u⁻¹) * u⁻¹) * u⁻¹ := by group
    _ = t * m := by rw [e1, e2, e1]
  rw [e1, <- e3]
theorem PairCfg.mul_self_of_mul_mem (h : PairCfg H t O M u g) {b y s : H} (hb : b * b = s)
  (hz : b * y ∈ Subgroup.zpowers t) : y * y = s⁻¹ := by
 have hc : (b * y) * b⁻¹ = b⁻¹ * (b * y) := (h.commute hz b⁻¹).eq
 calc y * y = b⁻¹ * ((b * y) * b⁻¹) * (b * y) := by group
  _ = b⁻¹ * (b⁻¹ * (b * y)) * (b * y) := by rw [hc]
  _ = (b * b)⁻¹ * ((b * y) * (b * y)) := by group
  _ = s⁻¹ := by rw [hb, h.z_mul_self hz, mul_one]
theorem PairCfg.comm_comm_mem (h : PairCfg H t O M u g) {m : H} (hm : m ∈ M) :
  g * (g * m * g⁻¹ * m⁻¹) * g⁻¹ * (g * m * g⁻¹ * m⁻¹)⁻¹ ∈ Subgroup.zpowers t := by
 have e : g * (g * m * g⁻¹ * m⁻¹) * g⁻¹ * (g * m * g⁻¹ * m⁻¹)⁻¹ =
   ((g * g) * m * (g * g)⁻¹ * m⁻¹) * ((m * (g * m * g⁻¹)⁻¹) * (m * (g * m * g⁻¹)⁻¹)) := by
  group
 rw [e]
 exact Subgroup.mul_mem _ (h.comm m hm _ h.gg)
  (h.sq _ (M.mul_mem hm (M.inv_mem (h.Mn.conj_mem m hm g))))
theorem PairCfg.conj_commute (h : PairCfg H t O M u g) {d b c : H}
  (hd : d * c * d⁻¹ * c⁻¹ ∈ Subgroup.zpowers t) (hb : c * b = b * c) :
  c * (d * b * d⁻¹) = d * b * d⁻¹ * c := by
 have hz : d⁻¹ * c * d * c⁻¹ ∈ Subgroup.zpowers t := by
  have e : d⁻¹ * c * d * c⁻¹ = d⁻¹ * (d * c * d⁻¹ * c⁻¹)⁻¹ * d⁻¹⁻¹ := by group
  rw [e]; exact h.zn.conj_mem _ (Subgroup.inv_mem _ hd) d⁻¹
 have h1 : (d⁻¹ * c * d * c⁻¹) * c * b = b * ((d⁻¹ * c * d * c⁻¹) * c) :=
  ((h.commute hz b).mul_left hb).eq
 calc c * (d * b * d⁻¹) = d * ((d⁻¹ * c * d * c⁻¹) * c * b) * d⁻¹ := by group
  _ = d * (b * ((d⁻¹ * c * d * c⁻¹) * c)) * d⁻¹ := by rw [h1]
  _ = d * b * d⁻¹ * c := by group
theorem PairCfg.exists_subgroups [Finite H] (h : PairCfg H t O M u g) :
    ∃ Q F : Subgroup H, (∀ m : H, m ∈ Q ↔ m ∈ M ∧ u * m * u⁻¹ = m) ∧
      (∀ m : H, m ∈ F ↔ m ∈ M ∧ g * m * g⁻¹ * m⁻¹ ∈ Subgroup.zpowers t) ∧
      Subgroup.zpowers t ≤ Q ∧ Subgroup.zpowers t ≤ F ∧
      (∀ k : H, k * u = u * k -> ∀ q ∈ Q, k * q * k⁻¹ ∈ Q) ∧
      (∀ S : Subgroup H, S ≤ M -> (∀ s ∈ S, u * s * u⁻¹ ∈ S) →
        Nat.card S % 3 = Nat.card (S ⊓ Q : Subgroup H) % 3) ∧
      (∀ s ∈ F, u * s * u⁻¹ ∈ F) ∧ ¬ F ≤ Q ∧ ¬ M ≤ F ∧ ¬ M ≤ Q := by
  have hZn := h.zn; obtain ⟨Q, hQ'⟩ := exists_fixed_mod ⊥ M inferInstance u
  obtain ⟨F, hF⟩ := exists_fixed_mod (Subgroup.zpowers t) M hZn g
  have hQ : ∀ m : H, m ∈ Q ↔ m ∈ M ∧ u * m * u⁻¹ = m := fun m => by
    rw [hQ', Subgroup.mem_bot, mul_inv_eq_one]
  have hMQ : ¬ M ≤ Q := fun hle => h.uO (h.ker u (fun m hm => by
    rw [((hQ m).mp (hle hm)).2, mul_inv_cancel]
    exact Subgroup.one_mem _))
  refine ⟨Q, F, hQ, hF, ?_, ?_, ?_, ?_, conj_mem_of_fixed_mod hZn h.Mn hF h.gu, ?_,
    fun hle => h.gO (h.ker g (fun m hm => ((hF m).mp (hle hm)).2)), hMQ⟩
  · intro z hz
    refine (hQ z).mpr ⟨h.z_le hz, ?_⟩; rw [(h.commute hz u).symm.eq, mul_inv_cancel_right]
  · intro z hz
    refine (hF z).mpr ⟨h.z_le hz, ?_⟩
    rw [(h.commute hz g).symm.eq, mul_inv_cancel_right, mul_inv_cancel]; exact Subgroup.one_mem _
  · intro k hk q hq
    obtain ⟨hqM, hqu⟩ := (hQ q).mp hq; refine (hQ _).mpr ⟨h.Mn.conj_mem q hqM k, ?_⟩
    rw [<- conj_conj_of_commute hk, hqu]
  · intro S hSM hS
    exact card_modEq_card_fixed_of_pow_three h.u3 S (S ⊓ Q) hS (fun v => by
      rw [Subgroup.mem_inf, hQ]
      exact ⟨fun hv => ⟨hv.1, hv.2.2⟩, fun hv => ⟨hv.1, hSM hv.1, hv.2⟩⟩)
  · intro hle
    apply hMQ; intro m hm; have hm' : g * m * g⁻¹ ∈ M := h.Mn.conj_mem m hm g
    have hφ : g * m * g⁻¹ * m⁻¹ ∈ F :=
      (hF _).mpr ⟨M.mul_mem hm' (M.inv_mem hm), h.comm_comm_mem hm⟩
    have h1 : u * (g * m * g⁻¹ * m⁻¹) * u⁻¹ = g * m * g⁻¹ * m⁻¹ := ((hQ _).mp (hle hφ)).2
    have e2 : g * (u * m * u⁻¹) * g⁻¹ = g * m * g⁻¹ * m⁻¹ * (u * m * u⁻¹) := by
      rw [conj_conj_of_commute h.gu]
      calc u * (g * m * g⁻¹) * u⁻¹ = (u * (g * m * g⁻¹ * m⁻¹) * u⁻¹) * (u * m * u⁻¹) := by
            group
        _ = g * m * g⁻¹ * m⁻¹ * (u * m * u⁻¹) := by rw [h1]
    obtain ⟨p, hp⟩ : ∃ p : H, p = m⁻¹ * (u * m * u⁻¹) := ⟨_, rfl⟩
    have hpM : p ∈ M := hp ▸ M.mul_mem (M.inv_mem hm) (h.Mn.conj_mem m hm u)
    have hpF : p ∈ F := by
      refine (hF _).mpr ⟨hpM, ?_⟩
      have e : g * p * g⁻¹ * p⁻¹ = 1 := by
        calc g * p * g⁻¹ * p⁻¹ =
            (g * m * g⁻¹)⁻¹ * (g * (u * m * u⁻¹) * g⁻¹) * (u * m * u⁻¹)⁻¹ * m := by
              rw [hp]; group
          _ = 1 := by
              rw [e2]; group
      rw [e]; exact Subgroup.one_mem _
    have h2 : u * p * u⁻¹ = p := ((hQ _).mp (hle hpF)).2
    have e1 : u * m * u⁻¹ = m * p := by
      rw [hp]; group
    have e4 : u * (m * p) * u⁻¹ = m * p * p := by
      calc u * (m * p) * u⁻¹ = (u * m * u⁻¹) * (u * p * u⁻¹) := by group
        _ = m * p * p := by rw [e1, h2]
    have e3 : m = m * (p * p * p) := by
      calc m = (u * u * u) * m * (u * u * u)⁻¹ := by rw [h.uuu]; group
        _ = u * (u * (u * m * u⁻¹) * u⁻¹) * u⁻¹ := by group
        _ = u * (m * p * p) * u⁻¹ := by rw [e1, e4]
        _ = (u * (m * p) * u⁻¹) * (u * p * u⁻¹) := by group
        _ = m * (p * p * p) := by rw [e4, h2]; group
    have hp3 : p * p * p = 1 := by
      have := mul_left_cancel (e3.symm.trans (mul_one m).symm); exact this
    have hpz : p ∈ Subgroup.zpowers t := by
      have h3 : p⁻¹ = p * p := inv_eq_of_mul_eq_one_left hp3
      have h4 := Subgroup.inv_mem _ (h.sq p hpM); rw [<- h3, inv_inv] at h4; exact h4
    have hp1 : p = 1 := by
      have h3 := h.z_mul_self hpz; rw [h3, one_mul] at hp3; exact hp3
    refine (hQ m).mpr ⟨hm, ?_⟩; rw [e1, hp1, mul_one]
theorem PairCfg.false_of_card_sixteen [Finite H] (h : PairCfg H t O M u g)
  (hcard : Nat.card M = 16) : False := by
 have hZn := h.zn
 obtain ⟨Q, F, hQ, hF, hZQ, hZF, hQk, hT1, hFu, hFQ, hMF, hMQ⟩ := h.exists_subgroups
 have hQM : Q ≤ M := fun m hm => ((hQ m).mp hm).1
 have hFM : F ≤ M := fun m hm => ((hF m).mp hm).1
 have c1 := hT1 M le_rfl (fun s hs => h.Mn.conj_mem s hs u)
 rw [inf_eq_right.mpr hQM, hcard] at c1; have c2 := Subgroup.card_dvd_of_le hZQ
 have c3 := Subgroup.card_dvd_of_le hQM
 have c4 : Nat.card Q ≠ Nat.card M := fun e => hMQ (Subgroup.eq_of_le_of_card_ge hQM e.ge).ge
 rw [h.card_z] at c2; rw [hcard] at c3 c4
 have hQ4 : Nat.card Q = 4 := by
  rcases eq_of_dvd_thirty_two (c3.trans (by norm_num)) with e | e | e | e | e | e <;> omega
 obtain ⟨c, hcQ, hcZ⟩ : ∃ c ∈ Q, c ∉ Subgroup.zpowers t := by
  by_contra hno
  push Not at hno
  have h1 := Subgroup.card_le_of_le (show Q ≤ Subgroup.zpowers t from hno)
  rw [hQ4, h.card_z] at h1; omega
 have hQe := mem_or_mul_mem_of_card_le hZQ (by rw [hQ4, h.card_z]) hcQ hcZ (h.sq c (hQM hcQ))
  (fun r hr => hZn.conj_mem r hr c) (fun r hr => by
   have h1 := hZn.conj_mem r hr c⁻¹
   rwa [inv_inv] at h1)
 have hQF : Q ≤ F := by
  intro q hq; rcases hQe q hq with h1 | h1
  ·exact hZF h1
  ·rcases hQe _ (hQk g h.gu q hq) with h2 | h2
   ·have h3 := hZn.conj_mem _ h2 g⁻¹
    rw [show g⁻¹ * (g * q * g⁻¹) * g⁻¹⁻¹ = q by group] at h3
    exact hZF h3
   ·refine (hF q).mpr ⟨hQM hq, ?_⟩
    have e : g * q * g⁻¹ * q⁻¹ = c⁻¹ * ((c * (g * q * g⁻¹)) * (c * q)⁻¹) * c⁻¹⁻¹ := by group
    rw [e]; exact hZn.conj_mem _ (Subgroup.mul_mem _ h2 (Subgroup.inv_mem _ h1)) c⁻¹
 have c5 := hT1 F hFM hFu; rw [inf_eq_right.mpr hQF, hQ4] at c5
 have c6 := Subgroup.card_dvd_of_le hQF; have c7 := Subgroup.card_dvd_of_le hFM; rw [hQ4] at c6
 rw [hcard] at c7
 have hF4 : Nat.card F = 4 ∨ Nat.card F = 16 := by
  rcases eq_of_dvd_thirty_two (c7.trans (by norm_num)) with e | e | e | e | e | e <;> omega
 rcases hF4 with e | e
 ·exact hFQ (Subgroup.eq_of_le_of_card_ge hQF (by omega)).ge
 ·exact hMF (Subgroup.eq_of_le_of_card_ge hFM (by omega)).ge
theorem PairCfg.false_of_card_two [Finite H] (h : PairCfg H t O M u g) (hcard : Nat.card M = 32)
  (hQ2 : ∀ m ∈ M, u * m * u⁻¹ = m -> m ∈ Subgroup.zpowers t) {a n : H} (haM : a ∈ M)
  (ha2 : a * a = 1) (haZ : a ∉ Subgroup.zpowers t)
  (hga : g * a * g⁻¹ * a⁻¹ ∈ Subgroup.zpowers t) (hnM : n ∈ M) (hn2 : n * n = t)
  (hgn : g * n * g⁻¹ * n⁻¹ ∈ Subgroup.zpowers t) : False := by
 have hZn := h.zn
 obtain ⟨Q, F, hQ, hF, hZQ, hZF, hQk, hT1, hFu, hFQ, hMF, hMQ⟩ := h.exists_subgroups
 have hFM : F ≤ M := fun m hm => ((hF m).mp hm).1
 have hFQZ : (F ⊓ Q : Subgroup H) = Subgroup.zpowers t :=
  le_antisymm (fun m hm => hQ2 m ((hQ m).mp hm.2).1 ((hQ m).mp hm.2).2) (le_inf hZF hZQ)
 have c1 := hT1 F hFM hFu; rw [hFQZ, h.card_z] at c1; have haF : a ∈ F := (hF a).mpr ⟨haM, hga⟩
 have hnF : n ∈ F := (hF n).mpr ⟨hnM, hgn⟩
 obtain ⟨a', ha'⟩ : ∃ a' : H, a' = u * a * u⁻¹ := ⟨_, rfl⟩
 have ha'M : a' ∈ M := ha' ▸ h.Mn.conj_mem a haM u; have ha'F : a' ∈ F := ha' ▸ hFu a haF
 have ha'2 : a' * a' = 1 := by
  rw [ha']
  calc u * a * u⁻¹ * (u * a * u⁻¹) = u * (a * a) * u⁻¹ := by group
   _ = 1 := by rw [ha2]; group
 obtain ⟨K₁, hK₁⟩ := exists_subgroup_union_coset_of_mul_self_mem (Subgroup.zpowers t) (z := a)
  (by rw [ha2]; exact Subgroup.one_mem _) (fun r hr => hZn.conj_mem r hr a) (fun r hr => by
   have h1 := hZn.conj_mem r hr a⁻¹
   rwa [inv_inv] at h1)
 have haK₁ : a ∈ K₁ := (hK₁ a).mpr (Or.inr (by rw [ha2]; exact Subgroup.one_mem _))
 have hZK₁ : Subgroup.zpowers t < K₁ :=
  lt_of_le_of_ne (fun r hr => (hK₁ r).mpr (Or.inl hr)) (fun e => haZ (by rw [e]; exact haK₁))
 have hK₁F : K₁ ≤ F := by
  intro r hr; rcases (hK₁ r).mp hr with h1 | h1
  ·exact hZF h1
  ·have h2 := F.mul_mem (F.inv_mem haF) (hZF h1)
   rwa [inv_mul_cancel_left] at h2
 have hK₁M : K₁ ≤ M := hK₁F.trans hFM
 have hconj : ∀ o ∈ O, ∀ r ∈ K₁, o * r * o⁻¹ ∈ K₁ := by
  intro o ho r hr; have e : o * r * o⁻¹ = (o * r * o⁻¹ * r⁻¹) * r := by group
  rw [e]; exact K₁.mul_mem (hZK₁.le (h.comm r (hK₁M hr) o ho)) hr
 obtain ⟨K₂, hK₂⟩ := exists_subgroup_union_coset_of_mul_self_mem K₁ (z := a')
  (by rw [ha'2]; exact K₁.one_mem) (hconj a' (h.MO ha'M)) (fun r hr => by
   have h1 := hconj a'⁻¹ (O.inv_mem (h.MO ha'M)) r hr
   rwa [inv_inv] at h1)
 have ha'K₁ : a' ∉ K₁ := by
  intro hmem; apply haZ; rcases (hK₁ a').mp hmem with h1 | h1
  ·have h2 := hZn.conj_mem _ h1 u⁻¹
   rwa [ha', show u⁻¹ * (u * a * u⁻¹) * u⁻¹⁻¹ = a by group] at h2
  ·refine hQ2 a haM (h.conj_eq_of_mem ?_)
   have e : u * a * u⁻¹ * a⁻¹ = (a⁻¹ * (a * a') * a⁻¹⁻¹) * (a * a)⁻¹ := by
    rw [ha']; group
   rw [e, ha2, inv_one, mul_one]; exact hZn.conj_mem _ h1 a⁻¹
 have ha'K₂ : a' ∈ K₂ := (hK₂ a').mpr (Or.inr (by rw [ha'2]; exact K₁.one_mem))
 have hK₁K₂ : K₁ < K₂ :=
  lt_of_le_of_ne (fun r hr => (hK₂ r).mpr (Or.inl hr)) (fun e => ha'K₁ (by rw [e]; exact ha'K₂))
 have hK₂F : K₂ ≤ F := by
  intro r hr; rcases (hK₂ r).mp hr with h1 | h1
  ·exact hK₁F h1
  ·have h2 := F.mul_mem (F.inv_mem ha'F) (hK₁F h1)
   rwa [inv_mul_cancel_left] at h2
 obtain ⟨a'', ha''⟩ : ∃ a'' : H, a'' = u * a' * u⁻¹ := ⟨_, rfl⟩
 have ha''M : a'' ∈ M := ha'' ▸ h.Mn.conj_mem a' ha'M u
 have ha''2 : a'' * a'' = 1 := by
  rw [ha'']
  calc u * a' * u⁻¹ * (u * a' * u⁻¹) = u * (a' * a') * u⁻¹ := by group
   _ = 1 := by rw [ha'2]; group
 have hNz : a * a' * a'' ∈ Subgroup.zpowers t := by
  have hNM : a * a' * a'' ∈ M := M.mul_mem (M.mul_mem haM ha'M) ha''M
  refine hQ2 _ hNM (h.conj_eq_of_mem ?_)
  have e1 : u * a'' * u⁻¹ = a := by
   rw [ha'', ha']
   calc u * (u * (u * a * u⁻¹) * u⁻¹) * u⁻¹ = (u * u * u) * a * (u * u * u)⁻¹ := by group
    _ = a := by rw [h.uuu]; group
  have e : u * (a * a' * a'') * u⁻¹ * (a * a' * a'')⁻¹ =
    a⁻¹ * (a * a' * a'') * a⁻¹⁻¹ * (a * a' * a'')⁻¹ := by
   calc u * (a * a' * a'') * u⁻¹ * (a * a' * a'')⁻¹ =
     (u * a * u⁻¹) * (u * a' * u⁻¹) * (u * a'' * u⁻¹) * (a * a' * a'')⁻¹ := by group
    _ = a' * a'' * a * (a * a' * a'')⁻¹ := by rw [e1, <- ha', <- ha'']
    _ = a⁻¹ * (a * a' * a'') * a⁻¹⁻¹ * (a * a' * a'')⁻¹ := by group
  rw [e]; exact h.comm _ hNM a⁻¹ (O.inv_mem (h.MO haM))
 have hnK₂ : n ∉ K₂ := by
  intro hmem
  have key : ∀ b : H, b * b = 1 -> b * n ∈ Subgroup.zpowers t -> False := fun b hb hz => by
   have h1 := h.mul_self_of_mul_mem hb hz; rw [hn2, inv_one] at h1; exact h.t1 h1
  rcases (hK₂ n).mp hmem with h1 | h1
  ·rcases (hK₁ n).mp h1 with h2 | h2
   ·exact key 1 (mul_one 1) (by rwa [one_mul])
   ·exact key a ha2 h2
  ·rcases (hK₁ _).mp h1 with h2 | h2
   ·exact key a' ha'2 h2
   ·refine key (a * a') ?_ (by rwa [mul_assoc])
    have h3 : a'' * (a * a') ∈ Subgroup.zpowers t := by
     have h4 := hZn.conj_mem _ hNz a''
     rwa [show a'' * (a * a' * a'') * a''⁻¹ = a'' * (a * a') by group] at h4
    have h5 := h.mul_self_of_mul_mem ha''2 h3; rwa [inv_one] at h5
 have hK₂ltF : K₂ < F := lt_of_le_of_ne hK₂F (fun e => hnK₂ (by rw [e]; exact hnF))
 have d1 := two_mul_card_le_of_lt hZK₁; have d2 := two_mul_card_le_of_lt hK₁K₂
 have d3 := two_mul_card_le_of_lt hK₂ltF; rw [h.card_z] at d1
 have c2 := Subgroup.card_dvd_of_le hFM; rw [hcard] at c2
 have hF32 : Nat.card F = 32 := by
  rcases eq_of_dvd_thirty_two c2 with e | e | e | e | e | e <;> omega
 exact hMF (Subgroup.eq_of_le_of_card_ge hFM (by omega)).ge
theorem PairCfg.false_of_card_eight [Finite H] (h : PairCfg H t O M u g) (hr : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)))
  (hcard : Nat.card M = 32) (hOM : O ≤ M)
  (hZM : ∀ m ∈ M, (∀ n ∈ M, m * n = n * m) -> m ∈ Subgroup.zpowers t) {c₀ : H} (hc₀M : c₀ ∈ M)
  (hc₀u : u * c₀ * u⁻¹ = c₀) (hc₀Z : c₀ ∉ Subgroup.zpowers t) : False := by
 have hZn := h.zn
 obtain ⟨Q, F, hQ, hF, hZQ, hZF, hQk, hT1, hFu, hFQ, hMF, hMQ⟩ := h.exists_subgroups
 have hQM : Q ≤ M := fun m hm => ((hQ m).mp hm).1
 have hFM : F ≤ M := fun m hm => ((hF m).mp hm).1
 have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_left h.tt
 have c1 := hT1 M le_rfl (fun s hs => h.Mn.conj_mem s hs u)
 rw [inf_eq_right.mpr hQM, hcard] at c1
 have hZltQ : Subgroup.zpowers t < Q :=
  lt_of_le_of_ne hZQ (fun e => hc₀Z (by rw [e]; exact (hQ c₀).mpr ⟨hc₀M, hc₀u⟩))
 have c2 := two_mul_card_le_of_lt hZltQ; rw [h.card_z] at c2
 have c3 := Subgroup.card_dvd_of_le hQM; rw [hcard] at c3
 have c4 : Nat.card Q ≠ 32 := fun e => hMQ (Subgroup.eq_of_le_of_card_ge hQM (by omega)).ge
 have hQ8 : Nat.card Q = 8 := by
  rcases eq_of_dvd_thirty_two c3 with e | e | e | e | e | e <;> omega
 obtain ⟨w, hwQ, hwF⟩ : ∃ w ∈ Q, w ∉ F := by
  by_contra hno
  push Not at hno
  have hQF : Q ≤ F := hno; have c5 := hT1 F hFM hFu; rw [inf_eq_right.mpr hQF, hQ8] at c5
  have c6 := Subgroup.card_dvd_of_le hQF; have c7 := Subgroup.card_dvd_of_le hFM; rw [hQ8] at c6
  rw [hcard] at c7
  have hF8 : Nat.card F = 8 ∨ Nat.card F = 32 := by
   rcases eq_of_dvd_thirty_two c7 with e | e | e | e | e | e <;> omega
  rcases hF8 with e | e
  ·exact hFQ (Subgroup.eq_of_le_of_card_ge hQF (by omega)).ge
  ·exact hMF (Subgroup.eq_of_le_of_card_ge hFM (by omega)).ge
 have hwM := hQM hwQ; obtain ⟨n, hn⟩ : ∃ n : H, n = g * w * g⁻¹ * w⁻¹ := ⟨_, rfl⟩
 have hnQ : n ∈ Q := hn ▸ Q.mul_mem (hQk g h.gu w hwQ) (Q.inv_mem hwQ); have hnM := hQM hnQ
 have hnZ : n ∉ Subgroup.zpowers t := fun hz => hwF ((hF w).mpr ⟨hwM, hn ▸ hz⟩)
 have hnF : n ∈ F := (hF n).mpr ⟨hnM, by rw [hn]; exact h.comm_comm_mem hwM⟩
 obtain ⟨K, hKdef⟩ : ∃ K : Subgroup H, K = F ⊓ Q := ⟨_, rfl⟩
 have hZK : Subgroup.zpowers t ≤ K := hKdef ▸ le_inf hZF hZQ
 have hKQ : K ≤ Q := hKdef ▸ inf_le_right; have hKF : K ≤ F := hKdef ▸ inf_le_left
 have hnK : n ∈ K := by
  rw [hKdef]; exact ⟨hnF, hnQ⟩
 have hwK : w ∉ K := fun hm => hwF (hKF hm)
 have hZltK : Subgroup.zpowers t < K :=
  lt_of_le_of_ne hZK (fun e => hnZ (by rw [e]; exact hnK))
 have hKltQ : K < Q := lt_of_le_of_ne hKQ (fun e => hwK (by rw [e]; exact hwQ))
 have d1 := two_mul_card_le_of_lt hZltK; have d2 := two_mul_card_le_of_lt hKltQ
 rw [h.card_z] at d1; rw [hQ8] at d2; have hK4 : Nat.card K = 4 := by omega
 have hKe := mem_or_mul_mem_of_card_le hZK (by rw [hK4, h.card_z]) hnK hnZ (h.sq n hnM)
  (fun r hr => hZn.conj_mem r hr n) (fun r hr => by
   have h1 := hZn.conj_mem r hr n⁻¹
   rwa [inv_inv] at h1)
 have hOK : ∀ o ∈ O, ∀ r ∈ K, o * r * o⁻¹ ∈ K := by
  intro o ho r hr; have e : o * r * o⁻¹ = (o * r * o⁻¹ * r⁻¹) * r := by group
  rw [e]; exact K.mul_mem (hZK (h.comm r (hQM (hKQ hr)) o ho)) hr
 have hQe := mem_or_mul_mem_of_card_le hKQ (by rw [hQ8, hK4]) hwQ hwK (hZK (h.sq w hwM))
  (hOK w (h.MO hwM)) (fun r hr => by
   have h1 := hOK w⁻¹ (O.inv_mem (h.MO hwM)) r hr
   rwa [inv_inv] at h1)
 have hQle : ∀ S : Subgroup H, Subgroup.zpowers t ≤ S -> n ∈ S -> w ∈ S -> Q ≤ S := by
  intro S hZS hnS hwS c hc
  have hKS : ∀ r ∈ K, r ∈ S := by
   intro r hr; rcases hKe r hr with h1 | h1
   ·exact hZS h1
   ·have h2 := S.mul_mem (S.inv_mem hnS) (hZS h1)
    rwa [inv_mul_cancel_left] at h2
  rcases hQe c hc with h1 | h1
  ·exact hKS c h1
  ·have h2 := S.mul_mem (S.inv_mem hwS) (hKS _ h1)
   rwa [inv_mul_cancel_left] at h2
 have hgw : g * w * g⁻¹ = n * w := by
  rw [hn]; group
 have hwn : w * n * w⁻¹ = n⁻¹ := by
  have e : (n * w) * (n * w) = w * w := by
   rw [<- hgw]
   calc g * w * g⁻¹ * (g * w * g⁻¹) = g * (w * w) * g⁻¹ := by group
    _ = w * w := by rw [(h.commute (h.sq w hwM) g).symm.eq, mul_inv_cancel_right]
  calc w * n * w⁻¹ = n⁻¹ * ((n * w) * (n * w)) * w⁻¹ * w⁻¹ := by group
   _ = n⁻¹ := by rw [e]; group
 have hnn : n * n = t := by
  rcases (h.zmem _).mp (h.sq n hnM) with e | e
  ·exfalso
   rw [inv_eq_of_mul_eq_one_left e] at hwn
   obtain ⟨C, hC⟩ := exists_fixed_mod ⊥ M inferInstance n
   have hC' : ∀ m : H, m ∈ C ↔ m ∈ M ∧ n * m * n⁻¹ = m := fun m => by
    rw [hC, Subgroup.mem_bot, mul_inv_eq_one]
   have hCM : C ≤ M := fun m hm => ((hC m).mp hm).1
   have hnu : n * u = u * n := (mul_inv_eq_iff_eq_mul.mp ((hQ n).mp hnQ).2).symm
   have hQC : Q ≤ C := hQle C
    (fun z hz => (hC' z).mpr ⟨h.z_le hz, by
     rw [(h.commute hz n).symm.eq, mul_inv_cancel_right]⟩)
    ((hC' n).mpr ⟨hnM, by group⟩)
    ((hC' w).mpr ⟨hwM, by rw [<- mul_inv_eq_iff_eq_mul.mp hwn, mul_inv_cancel_right]⟩)
   have c5 := hT1 C hCM (conj_mem_of_fixed_mod inferInstance h.Mn hC hnu)
   rw [inf_eq_right.mpr hQC, hQ8] at c5; have c6 := Subgroup.card_dvd_of_le hQC
   have c7 := Subgroup.card_dvd_of_le hCM; rw [hQ8] at c6; rw [hcard] at c7
   have hC32 : Nat.card C = 32 := by
    by_contra hne
    obtain ⟨m₀, hm₀M, hm₀C⟩ : ∃ m₀ ∈ M, m₀ ∉ C := by
     by_contra hno
     push Not at hno
     have h1 := Subgroup.card_le_of_le (show M ≤ C from hno)
     have h2 := Subgroup.card_le_of_le hCM; rw [hcard] at h1 h2; omega
    have hcov : ∀ m ∈ M, m ∈ C ∨ m₀ * m ∈ C := by
     intro m hm; by_cases hmC : m ∈ C
     ·exact Or.inl hmC
     ·right
      have key : ∀ m' ∈ M, m' ∉ C -> n * m' * n⁻¹ * m'⁻¹ = t := by
       intro m' hm' hm'C; rcases (h.zmem _).mp (h.comm m' hm' n (h.MO hnM)) with e1 | e1
       ·exact absurd ((hC m').mpr ⟨hm', by rw [e1]; exact Subgroup.one_mem _⟩) hm'C
       ·exact e1
      refine (hC _).mpr ⟨M.mul_mem hm₀M hm, ?_⟩
      have e3 : n * (m₀ * m) * n⁻¹ * (m₀ * m)⁻¹ =
        (n * m₀ * n⁻¹ * m₀⁻¹) * (m₀ * (n * m * n⁻¹ * m⁻¹) * m₀⁻¹) := by group
      rw [e3, key m hm hmC, key m₀ hm₀M hm₀C, h.tc m₀, mul_inv_cancel_right, h.tt]
      exact Subgroup.one_mem _
    have c8 := card_le_two_mul_of_coset m₀ hcov; rw [hcard] at c8
    rcases eq_of_dvd_thirty_two c7 with e' | e' | e' | e' | e' | e' <;> omega
   have hMC : M ≤ C := (Subgroup.eq_of_le_of_card_ge hCM (by omega)).ge
   exact hnZ (hZM n hnM (fun m hm => mul_inv_eq_iff_eq_mul.mp ((hC' m).mp (hMC hm)).2))
  ·exact e
 have hninv : n⁻¹ = n * t := inv_eq_of_mul_eq_one_right (by rw [<- mul_assoc, hnn, h.tt])
 have hwnc : ¬ w * n = n * w := by
  intro hc; have h1 : w * n * w⁻¹ = n := by rw [hc, mul_inv_cancel_right]
  rw [hwn, hninv] at h1; exact h.t1 (mul_left_cancel (h1.trans (mul_one n).symm))
 have hggK : g * g ∈ K := by
  rw [hKdef]; have hggM := hOM h.gg; refine ⟨(hF _).mpr ⟨hggM, ?_⟩, (hQ _).mpr ⟨hggM, ?_⟩⟩
  ·have e : g * (g * g) * g⁻¹ * (g * g)⁻¹ = 1 := by group
   rw [e]; exact Subgroup.one_mem _
  ·rw [((show Commute g u from h.gu).mul_left h.gu).symm.eq, mul_inv_cancel_right]
 obtain ⟨r, hru, hrr, hrM⟩ : ∃ r : H, r * u = u * r ∧ n * (r * r) ∈ Subgroup.zpowers t ∧
   ∀ m ∈ M, (r * m * r⁻¹ * m⁻¹) * (g * m * g⁻¹ * m⁻¹)⁻¹ ∈ Subgroup.zpowers t := by
  rcases hKe _ hggK with h1 | h1
  ·refine ⟨g * w, ?_, ?_, ?_⟩
   ·have hwu : w * u = u * w := (mul_inv_eq_iff_eq_mul.mp ((hQ w).mp hwQ).2).symm
    rw [mul_assoc, hwu, <- mul_assoc, h.gu, mul_assoc]
   ·have e : n * (g * w * (g * w)) = (n * n) * (w * (g * g) * w⁻¹) * (w * w) := by
     calc n * (g * w * (g * w)) = n * (g * w * g⁻¹) * (g * g) * w := by group
      _ = n * (n * w) * (g * g) * w := by rw [hgw]
      _ = (n * n) * (w * (g * g) * w⁻¹) * (w * w) := by group
    rw [e, hnn]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_zpowers t)
     (hZn.conj_mem _ h1 w)) (h.sq w hwM)
   ·intro m hm
    have e : (g * w * m * (g * w)⁻¹ * m⁻¹) * (g * m * g⁻¹ * m⁻¹)⁻¹ =
      g * (w * m * w⁻¹ * m⁻¹) * g⁻¹ := by group
    rw [e]; exact hZn.conj_mem _ (h.comm m hm w (h.MO hwM)) g
  ·refine ⟨g, h.gu, h1, fun m hm => ?_⟩
   rw [mul_inv_cancel]; exact Subgroup.one_mem _
 have hr4 : (r * r) * (r * r) = t := by rw [h.mul_self_of_mul_mem hnn hrr, htinv]
 have hr8 : r ^ 2 ^ 3 = 1 := by
  rw [show (2 : ℕ) ^ 3 = 2 * 2 * 2 from rfl, pow_mul, pow_mul, pow_two, pow_two, pow_two, hr4,
   h.tt]
 have hr5 : r ^ 5 = r * t := by
  rw [show 5 = 1 + 2 * 2 from rfl, pow_add, pow_one, pow_mul, pow_two, pow_two, hr4]
 have hrn : r * n * r⁻¹ * n⁻¹ ∈ Subgroup.zpowers t := by
  have h1 := Subgroup.mul_mem _ (hrM n hnM) ((hF n).mp hnF).2; rwa [inv_mul_cancel_right] at h1
 have hrw : r * w * r⁻¹ * w⁻¹ * n⁻¹ ∈ Subgroup.zpowers t := by
  have h1 := hrM w hwM; rwa [<- hn] at h1
 obtain ⟨h₀, hh₀u, hh₀r⟩ := exists_commute_conj_pow_of_rational hr
  (show Commute u r from hru.symm) (a := 1) (by rw [pow_one]; exact h.u3) hr8 (k := 5)
  ⟨2, rfl⟩
 rw [hr5] at hh₀r
 have hh₀rr : h₀ * (r * r) * h₀⁻¹ = r * r := by
  calc h₀ * (r * r) * h₀⁻¹ = (h₀ * r * h₀⁻¹) * (h₀ * r * h₀⁻¹) := by group
   _ = r * (t * r) * t := by rw [hh₀r]; group
   _ = r * (r * t) * t := by rw [<- h.tc r]
   _ = r * r * (t * t) := by group
   _ = r * r := by rw [h.tt, mul_one]
 have hh₀n : h₀ * n * h₀⁻¹ = n := by
  calc h₀ * n * h₀⁻¹ = (h₀ * (n * (r * r)) * h₀⁻¹) * (h₀ * (r * r) * h₀⁻¹)⁻¹ := by group
   _ = (n * (r * r)) * (r * r)⁻¹ := by
     rw [hh₀rr, (h.commute hrr h₀).symm.eq, mul_inv_cancel_right]
   _ = n := by group
 obtain ⟨k₀, hk₀u, hk₀r, hk₀n, hk₀w⟩ : ∃ k₀ : H, k₀ * u = u * k₀ ∧ k₀ * r * k₀⁻¹ = r * t ∧
   k₀ * n * k₀⁻¹ * n⁻¹ ∈ Subgroup.zpowers t ∧ k₀ * w * k₀⁻¹ * w⁻¹ ∈ Subgroup.zpowers t := by
  rcases hQe _ (hQk h₀ hh₀u w hwQ) with h1 | h1
  ·exfalso
   apply hwK; rcases hKe _ h1 with h2 | h2
   ·have h3 := hZn.conj_mem _ h2 h₀⁻¹
    rw [show h₀⁻¹ * (h₀ * w * h₀⁻¹) * h₀⁻¹⁻¹ = w by group] at h3
    exact hZK h3
   ·have h3 := hZn.conj_mem _ h2 h₀⁻¹
    have e : h₀⁻¹ * (n * (h₀ * w * h₀⁻¹)) * h₀⁻¹⁻¹ = n * w := by
     calc h₀⁻¹ * (n * (h₀ * w * h₀⁻¹)) * h₀⁻¹⁻¹ = h₀⁻¹ * (h₀ * n * h₀⁻¹) * h₀ * w := by
           rw [hh₀n]; group
      _ = n * w := by group
    rw [e] at h3; have h4 := K.mul_mem (K.inv_mem hnK) (hZK h3); rwa [inv_mul_cancel_left] at h4
  ·rcases hKe _ h1 with h2 | h2
   ·refine ⟨h₀, hh₀u, hh₀r, ?_, ?_⟩
    ·rw [hh₀n, mul_inv_cancel]
     exact Subgroup.one_mem _
    ·have e : h₀ * w * h₀⁻¹ * w⁻¹ = (w⁻¹ * (w * (h₀ * w * h₀⁻¹)) * w⁻¹⁻¹) * (w * w)⁻¹ := by
      group
     rw [e]; exact Subgroup.mul_mem _ (hZn.conj_mem _ h2 w⁻¹) (Subgroup.inv_mem _ (h.sq w hwM))
   ·refine ⟨r * h₀, ?_, ?_, ?_, ?_⟩
    ·rw [mul_assoc, hh₀u, <- mul_assoc, hru, mul_assoc]
    ·calc r * h₀ * r * (r * h₀)⁻¹ = r * (h₀ * r * h₀⁻¹) * r⁻¹ := by group
      _ = r * (t * r) * r⁻¹ := by rw [hh₀r, h.tc r]
      _ = r * t := by group
    ·have e : r * h₀ * n * (r * h₀)⁻¹ * n⁻¹ = r * (h₀ * n * h₀⁻¹) * r⁻¹ * n⁻¹ := by group
     rw [e, hh₀n]; exact hrn
    ·have e : r * h₀ * w * (r * h₀)⁻¹ * w⁻¹ =
       (w⁻¹ * (n⁻¹ * (r * w * r⁻¹ * w⁻¹ * n⁻¹)⁻¹ * n⁻¹⁻¹) * w⁻¹⁻¹) *
        (w⁻¹ * (n * n)⁻¹ * w⁻¹⁻¹) *
        (w⁻¹ * ((r * n * r⁻¹ * n⁻¹)⁻¹ * (r * (n * (w * (h₀ * w * h₀⁻¹))) * r⁻¹)) *
         w⁻¹⁻¹) * (w * w)⁻¹ := by group
     rw [e]
     refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_)
      (Subgroup.inv_mem _ (h.sq w hwM))
     ·exact hZn.conj_mem _ (hZn.conj_mem _ (Subgroup.inv_mem _ hrw) n⁻¹) w⁻¹
     ·rw [hnn]
      exact hZn.conj_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers t)) w⁻¹
     ·exact hZn.conj_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hrn)
       (hZn.conj_mem _ h2 r)) w⁻¹
 obtain ⟨l, m', hm', hom⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos k₀).ne'
 obtain ⟨k, hk⟩ : ∃ k : H, k = k₀ ^ m' := ⟨_, rfl⟩
 have hk2 : k ^ 2 ^ l = 1 := by rw [hk, <- pow_mul, mul_comm, <- hom, pow_orderOf_eq_one]
 have hku : k * u = u * k := hk ▸ (Commute.pow_left (show Commute k₀ u from hk₀u) m').eq
 have hpowfix : ∀ c : H, k₀ * c * k₀⁻¹ * c⁻¹ ∈ Subgroup.zpowers t -> ∀ j : ℕ,
   k₀ ^ j * c * (k₀ ^ j)⁻¹ * c⁻¹ ∈ Subgroup.zpowers t := by
  intro c hc j
  induction j with
  | zero =>
   rw [pow_zero, one_mul, inv_one, mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
  | succ j ih =>
   have e : k₀ ^ (j + 1) * c * (k₀ ^ (j + 1))⁻¹ * c⁻¹ =
     (k₀ * (k₀ ^ j * c * (k₀ ^ j)⁻¹ * c⁻¹) * k₀⁻¹) * (k₀ * c * k₀⁻¹ * c⁻¹) := by
    rw [pow_succ']; group
   rw [e]; exact Subgroup.mul_mem _ (hZn.conj_mem _ ih k₀) hc
 have hkn : k * n * k⁻¹ * n⁻¹ ∈ Subgroup.zpowers t := hk ▸ hpowfix n hk₀n m'
 have hkw : k * w * k⁻¹ * w⁻¹ ∈ Subgroup.zpowers t := hk ▸ hpowfix w hk₀w m'
 have hkr : k * r * k⁻¹ = r * t := by
  have hpow : ∀ j : ℕ, k₀ ^ j * r * (k₀ ^ j)⁻¹ = r * t ^ j := by
   intro j
   induction j with
   | zero => simp
   | succ j ih =>
    calc k₀ ^ (j + 1) * r * (k₀ ^ (j + 1))⁻¹ = k₀ * (k₀ ^ j * r * (k₀ ^ j)⁻¹) * k₀⁻¹ := by
          rw [pow_succ']; group
     _ = (k₀ * r * k₀⁻¹) * (k₀ * t ^ j * k₀⁻¹) := by
       rw [ih]; group
     _ = r * t ^ (j + 1) := by
       rw [hk₀r, (Commute.pow_right (show Commute k₀ t from h.tc k₀) j).eq,
        mul_inv_cancel_right, mul_assoc, <- pow_succ']
  obtain ⟨i, hi⟩ := hm'; rw [hk, hpow, hi, pow_succ, pow_mul, pow_two, h.tt, one_pow, one_mul]
 obtain ⟨N, hNdef⟩ : ∃ N : Subgroup H,
   N = M ⊓ Subgroup.centralizer {n} ⊓ Subgroup.centralizer {w} := ⟨_, rfl⟩
 have hN : ∀ m : H, m ∈ N ↔ m ∈ M ∧ n * m = m * n ∧ w * m = m * w := fun m => by
  rw [hNdef, Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
   Subgroup.mem_centralizer_singleton_iff, and_assoc, eq_comm (a := m * n), eq_comm (a := m * w)]
 have hZN : Subgroup.zpowers t ≤ N := fun z hz =>
  (hN z).mpr ⟨h.z_le hz, (h.commute hz n).symm.eq, (h.commute hz w).symm.eq⟩
 have hNconj : ∀ d : H, d * n * d⁻¹ * n⁻¹ ∈ Subgroup.zpowers t →
   d * w * d⁻¹ * w⁻¹ ∈ Subgroup.zpowers t -> ∀ b ∈ N, d * b * d⁻¹ ∈ N := by
  intro d hdn hdw b hb; obtain ⟨hbM, hbn, hbw⟩ := (hN b).mp hb
  exact (hN _).mpr ⟨h.Mn.conj_mem b hbM d, h.conj_commute hdn hbn, h.conj_commute hdw hbw⟩
 have hnwn : n * w * n⁻¹ = t * w := by
  calc n * w * n⁻¹ = n * (w * n * w⁻¹)⁻¹ * w := by group
   _ = t * w := by rw [hwn, inv_inv, hnn]
 have hwnw : w * n * w⁻¹ = t * n := by rw [hwn, hninv, h.tc n]
 obtain ⟨m₀, hm₀M, hm₀Q⟩ : ∃ m₀ ∈ M, m₀ ∉ Q := by
  by_contra hno
  push Not at hno
  exact hMQ hno
 obtain ⟨m₁, hm₁M, hm₁Q, hm₁n⟩ : ∃ m₁ ∈ M, m₁ ∉ Q ∧ n * m₁ = m₁ * n := by
  rcases (h.zmem _).mp (h.comm n hnM m₀ (h.MO hm₀M)) with e | e
  ·exact ⟨m₀, hm₀M, hm₀Q, (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)).symm⟩
  ·refine ⟨w * m₀, M.mul_mem hwM hm₀M, fun hq => hm₀Q ?_, ?_⟩
   ·have h1 := Q.mul_mem (Q.inv_mem hwQ) hq
    rwa [inv_mul_cancel_left] at h1
   ·have e1 : m₀ * n * m₀⁻¹ = t * n := mul_inv_eq_iff_eq_mul.mp e
    have e2 : (w * m₀) * n * (w * m₀)⁻¹ = n := by
     calc (w * m₀) * n * (w * m₀)⁻¹ = w * (m₀ * n * m₀⁻¹) * w⁻¹ := by group
      _ = (w * t) * n * w⁻¹ := by rw [e1]; group
      _ = t * (w * n * w⁻¹) := by rw [h.tc w]; group
      _ = n := by rw [hwnw, <- mul_assoc, h.tt, one_mul]
    exact (mul_inv_eq_iff_eq_mul.mp e2).symm
 obtain ⟨p, hpM, hpQ, hpn, hpw⟩ : ∃ p ∈ M, p ∉ Q ∧ n * p = p * n ∧ w * p = p * w := by
  rcases (h.zmem _).mp (h.comm w hwM m₁ (h.MO hm₁M)) with e | e
  ·exact ⟨m₁, hm₁M, hm₁Q, hm₁n, (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)).symm⟩
  ·refine ⟨n * m₁, M.mul_mem hnM hm₁M, fun hq => hm₁Q ?_, ?_, ?_⟩
   ·have h1 := Q.mul_mem (Q.inv_mem hnQ) hq
    rwa [inv_mul_cancel_left] at h1
   ·rw [mul_assoc, <- hm₁n]
   ·have e1 : m₁ * w * m₁⁻¹ = t * w := mul_inv_eq_iff_eq_mul.mp e
    have e2 : (n * m₁) * w * (n * m₁)⁻¹ = w := by
     calc (n * m₁) * w * (n * m₁)⁻¹ = n * (m₁ * w * m₁⁻¹) * n⁻¹ := by group
      _ = (n * t) * w * n⁻¹ := by rw [e1]; group
      _ = t * (n * w * n⁻¹) := by rw [h.tc n]; group
      _ = w := by rw [hnwn, <- mul_assoc, h.tt, one_mul]
    exact (mul_inv_eq_iff_eq_mul.mp e2).symm
 have hpN : p ∈ N := (hN p).mpr ⟨hpM, hpn, hpw⟩
 have hZltN : Subgroup.zpowers t < N :=
  lt_of_le_of_ne hZN (fun e => hpQ (hZQ (by rw [e]; exact hpN)))
 obtain ⟨P, hP2, hOP, hkP, -, hPN⟩ := exists_isPGroup_two_of_normalizes h.O2 hk2
  (fun d hd => h.On.conj_mem d hd k) (hNconj k hkn hkw)
  (fun d hd => hNconj d (h.comm n hnM d hd) (h.comm w hwM d hd))
 obtain ⟨e, heN, heZ, heP⟩ := exists_mem_not_mem_mod_fixed hP2 hZltN
  (fun m hm => hOP (h.MO ((hN m).mp hm).1)) (fun q _ m hm => hZn.conj_mem m hm q) hPN
 have heQ : e ∉ Q := by
  intro heQ; obtain ⟨-, hen, hew⟩ := (hN e).mp heN; apply hwnc; rcases hQe e heQ with h1 | h1
  ·rcases hKe e h1 with h2 | h2
   ·exact absurd h2 heZ
   ·have hc : Commute w ((n * e) * e⁻¹) :=
     (h.commute h2 w).symm.mul_right (Commute.inv_right hew)
    rw [mul_inv_cancel_right] at hc; exact hc.eq
  ·rcases hKe _ h1 with h2 | h2
   ·have hc : Commute n ((w * e) * e⁻¹) :=
     (h.commute h2 n).symm.mul_right (Commute.inv_right hen)
    rw [mul_inv_cancel_right] at hc; exact hc.eq.symm
   ·have hc : Commute n (n⁻¹ * (n * (w * e)) * e⁻¹) :=
     ((Commute.inv_right (Commute.refl n)).mul_right (h.commute h2 n).symm).mul_right
      (Commute.inv_right hen)
    rw [show n⁻¹ * (n * (w * e)) * e⁻¹ = w by group] at hc
    exact hc.eq.symm
 obtain ⟨Fk, hFk⟩ := exists_fixed_mod (Subgroup.zpowers t) M hZn k
 have hFkM : Fk ≤ M := fun m hm => ((hFk m).mp hm).1
 have hQFk : Q ≤ Fk := hQle Fk
  (fun z hz => (hFk z).mpr ⟨h.z_le hz, by
   rw [(h.commute hz k).symm.eq, mul_inv_cancel_right, mul_inv_cancel]
   exact Subgroup.one_mem _⟩)
  ((hFk n).mpr ⟨hnM, hkn⟩) ((hFk w).mpr ⟨hwM, hkw⟩)
 have heFk : e ∈ Fk := (hFk e).mpr ⟨((hN e).mp heN).1, heP k hkP⟩
 have hQltFk : Q < Fk := lt_of_le_of_ne hQFk (fun e' => heQ (by rw [e']; exact heFk))
 have c8 := hT1 Fk hFkM (conj_mem_of_fixed_mod hZn h.Mn hFk hku)
 rw [inf_eq_right.mpr hQFk, hQ8] at c8; have c9 := two_mul_card_le_of_lt hQltFk
 have c10 := Subgroup.card_dvd_of_le hFkM; rw [hQ8] at c9; rw [hcard] at c10
 have hFk32 : Nat.card Fk = 32 := by
  rcases eq_of_dvd_thirty_two c10 with e' | e' | e' | e' | e' | e' <;> omega
 have hMFk : M ≤ Fk := (Subgroup.eq_of_le_of_card_ge hFkM (by omega)).ge
 have hkM : k ∈ M := hOM (h.ker k (fun m hm => ((hFk m).mp (hMFk hm)).2))
 have hkQ : k ∈ Q := (hQ k).mpr ⟨hkM, by rw [<- hku, mul_inv_cancel_right]⟩
 have hkF : k ∈ F := by
  refine (hF k).mpr ⟨hkM, ?_⟩
  have h1 : r * k * r⁻¹ * k⁻¹ ∈ Subgroup.zpowers t := by
   have e1 : r * k * r⁻¹ * k⁻¹ = r * (k * r * k⁻¹)⁻¹ := by group
   rw [e1, hkr, h.tc r, mul_inv_rev, mul_inv_cancel_left]
   exact Subgroup.inv_mem _ (Subgroup.mem_zpowers t)
  have h2 := Subgroup.mul_mem _ (Subgroup.inv_mem _ (hrM k hkM)) h1
  rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right] at h2
 have hkc : k * r = r * k := by
  rcases hKe k (hKdef ▸ ⟨hkF, hkQ⟩) with h1 | h1
  ·exact (h.commute h1 r).eq
  ·have hc : Commute ((r * r) * (n * (r * r))⁻¹ * (n * k)) r :=
    (((Commute.refl r).mul_left (Commute.refl r)).mul_left
     (Commute.inv_left (h.commute hrr r))).mul_left (h.commute h1 r)
   rw [show (r * r) * (n * (r * r))⁻¹ * (n * k) = k by group] at hc
   exact hc.eq
 have h3 : r * t = r := by rw [<- hkr, hkc, mul_inv_cancel_right]
 exact h.t1 (mul_left_cancel (h3.trans (mul_one r).symm))
variable {x a : H}

theorem O8Cfg.false_of_pair [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  (hy : x ^ 2 ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) {ρ u g : H} (hρ : ρ * x * ρ⁻¹ = x⁻¹)
  (hcard : Nat.card (Subgroup.normalClosure ({a} : Set H)) = 16 ∨
   Nat.card (Subgroup.normalClosure ({a} : Set H)) = 32)
  (hN : ∀ h : H, (∀ m ∈ Subgroup.normalClosure ({a} : Set H),
   h * m * h⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)) -> h ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  (h32 : Nat.card (Subgroup.normalClosure ({a} : Set H)) = 32 →
   (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ≤ Subgroup.normalClosure ({a} : Set H) ∧
   (∀ m ∈ Subgroup.normalClosure ({a} : Set H),
    (∀ n ∈ Subgroup.normalClosure ({a} : Set H), m * n = n * m) →
     m ∈ Subgroup.zpowers (x ^ 4)) ∧
   ∃ n ∈ Subgroup.normalClosure ({a} : Set H), n ^ 2 = x ^ 4 ∧
    ρ * n * ρ⁻¹ * n⁻¹ ∈ Subgroup.zpowers (x ^ 4))
  (hu : u ^ 3 = 1) (huO : u ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hgu : g * u = u * g)
  (hρg : ρ⁻¹ * g ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hg2 : g ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) : False := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨M, hM⟩ : ∃ M : Subgroup H, M = Subgroup.normalClosure ({a} : Set H) := ⟨_, rfl⟩
 rw [<- hM] at hcard hN h32; have hMn : M.Normal := hM ▸ Subgroup.normalClosure_normal
 have haM : a ∈ M := hM ▸ Subgroup.subset_normalClosure (Set.mem_singleton a)
 have hfacts : ∀ m ∈ M, m ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧
   (∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * m * o⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)) ∧
   m ^ 2 ∈ Subgroup.zpowers (x ^ 4) := fun m hm => hc.normalClosure_facts (hM ▸ hm)
 obtain ⟨-, hρa, hxρ, -⟩ := hc.facts_of_inverts hρ
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have hgO : g ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
  intro hg
  have hρO : ρ ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
   have h1 := Subgroup.mul_mem _ hg (Subgroup.inv_mem _ hρg)
   rwa [show g * (ρ⁻¹ * g)⁻¹ = ρ by group] at h1
  apply hy; have h1 := Subgroup.mul_mem _ (hOn.conj_mem ρ hρO x) (Subgroup.inv_mem _ hρO)
  rwa [hxρ, mul_inv_cancel_right] at h1
 have hcfg : PairCfg H (x ^ 4) ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) M u g :=
  {tt := hc.t_mul_t
   t1 := hc.t_ne_one
   tc := hc.central
   On := hOn
   O2 := normalPCore_isPGroup 2
   Mn := hMn
   MO := fun m hm => (hfacts m hm).1
   tM := by
    have h1 := M.mul_mem (M.inv_mem haM) (hMn.conj_mem a haM x)
    rwa [hc.x_conj_a, inv_mul_cancel_left] at h1
   comm := fun m hm o ho => (hfacts m hm).2.1 o ho
   sq := fun m hm => by
    have h1 := (hfacts m hm).2.2; rwa [pow_two] at h1
   ker := hN
   u3 := hu
   uO := huO
   gu := hgu
   gg := by rwa [pow_two] at hg2
   gO := hgO }
 have hgρ : ∀ m ∈ M, ρ * m * ρ⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) →
   g * m * g⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
  intro m hm h1
  have e : g * m * g⁻¹ * m⁻¹ =
    (ρ * ((ρ⁻¹ * g) * m * (ρ⁻¹ * g)⁻¹ * m⁻¹) * ρ⁻¹) * (ρ * m * ρ⁻¹ * m⁻¹) := by group
  rw [e]; exact Subgroup.mul_mem _ (hcfg.zn.conj_mem _ ((hfacts m hm).2.1 _ hρg) ρ) h1
 rcases hcard with h16 | h32'
 ·exact hcfg.false_of_card_sixteen h16
 ·obtain ⟨hOM, hZM, n, hnM, hn2, hρn⟩ := h32 h32'
  by_cases hQ2 : ∀ m ∈ M, u * m * u⁻¹ = m -> m ∈ Subgroup.zpowers (x ^ 4)
  ·refine hcfg.false_of_card_two h32' hQ2 haM (by rw [<- pow_two]; exact hc.sq) ?_
    (hgρ a haM ?_) hnM (by rw [<- pow_two]; exact hn2) (hgρ n hnM hρn)
   ·intro hz
    rcases (hcfg.zmem a).mp hz with e | e
    ·exact hc.a_ne_one e
    ·exact hc.a_ne_t e
   ·rcases hρa with e | e
    ·rw [e, mul_inv_cancel]
     exact Subgroup.one_mem _
    ·rw [e, hc.conj_of_mem (Subgroup.mem_zpowers _) a]
     exact Subgroup.mem_zpowers _
  ·push Not at hQ2
   obtain ⟨c₀, hc₀M, hc₀u, hc₀Z⟩ := hQ2
   exact hcfg.false_of_card_eight hc.gc.rat h32' hOM hZM hc₀M hc₀u hc₀Z
end O8s2

-- ===== O8s3 =====

section O8s3
theorem aux_prod {G : Type*} [Group G] {M Z : Subgroup G}
  (hκ : ∀ m ∈ M, ∀ n ∈ M, n * m * n⁻¹ * m⁻¹ ∈ Z) (hsq : ∀ m ∈ M, m ^ 2 ∈ Z)
  (hZ : ∀ z ∈ Z, ∀ g : G, g * z * g⁻¹ = z) {p₀ p₁ p₂ p₃ : G} (h0 : p₀ ∈ M) (h1 : p₁ ∈ M)
  (h2 : p₂ ∈ M) (hprod : p₀ * p₁ * p₂ * p₃ = 1) : p₂⁻¹ * p₀ * p₁⁻¹ * p₃ ∈ Z := by
 have h3 : p₃ = (p₀ * p₁ * p₂)⁻¹ := eq_inv_of_mul_eq_one_right hprod
 have hq : p₁⁻¹ * p₂⁻¹ * p₁⁻¹ ∈ M :=
  M.mul_mem (M.mul_mem (M.inv_mem h1) (M.inv_mem h2)) (M.inv_mem h1)
 have e : p₂⁻¹ * p₀ * p₁⁻¹ * (p₀ * p₁ * p₂)⁻¹ =
   p₂⁻¹ * (p₀ * (p₁⁻¹ * p₂⁻¹ * p₁⁻¹) * p₀⁻¹ * (p₁⁻¹ * p₂⁻¹ * p₁⁻¹)⁻¹) * p₂⁻¹⁻¹ *
    ((p₂⁻¹ * p₁⁻¹) * (p₂⁻¹ * p₁⁻¹)) := by group
 rw [h3, e, hZ _ (hκ _ hq _ h0), <- pow_two]
 exact Z.mul_mem (hκ _ hq _ h0) (hsq _ (M.mul_mem (M.inv_mem h2) (M.inv_mem h1)))
theorem aux_tel {G : Type*} [Group G] (x e : G) :
  (e⁻¹ * (x * e * x⁻¹)) * (x * (e⁻¹ * (x * e * x⁻¹)) * x⁻¹) *
   (x ^ 2 * (e⁻¹ * (x * e * x⁻¹)) * (x ^ 2)⁻¹) * (x ^ 3 * (e⁻¹ * (x * e * x⁻¹)) * (x ^ 3)⁻¹) =
   e⁻¹ * (x ^ 4 * e * (x ^ 4)⁻¹) := by
 have h2 : x ^ 2 = x * x := pow_two x; have h3 : x ^ 3 = x * x * x := by rw [pow_succ, h2]
 have h4 : x ^ 4 = x * x * x * x := by rw [pow_succ, h3]
 rw [h2, h3, h4]; group
variable {H : Type} [Group H] {x a : H}

theorem SCh.core_le [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  (hy : x ^ 2 ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) {M D₁ D₂ D₃ : Subgroup H} (hs : SCh H x a M D₁ D₂ D₃)
  (hsurj : ∀ k ∈ D₃, ∃ m ∈ M, k * (m⁻¹ * (x * m * x⁻¹))⁻¹ ∈ Subgroup.zpowers (x ^ 4)) :
  (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ≤ M := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 obtain ⟨hMn, haM, hZM, hMO, hcomm, hsq⟩ := hc.closure_facts hs.cl
 obtain ⟨hZ₁, h12, h23, h3M, haD₁, haZ⟩ := hs.le hc
 have hκ : ∀ m ∈ M, ∀ n ∈ M, n * m * n⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) :=
  fun m hm n hn => hcomm m hm n (hMO n hn)
 by_contra hle
 obtain ⟨P, hP2, hOP, hxP, -, -⟩ := exists_isPGroup_two_of_normalizes
  (D := (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (B := (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (normalPCore_isPGroup 2) (x := x) (n := 3)
  hc.pow_eight (fun d hd => hOn.conj_mem d hd x) (fun d hd => hOn.conj_mem d hd x)
  (fun d _ b hb => hOn.conj_mem b hb d)
 have hlt : M < (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
  lt_of_le_of_ne (fun m hm => hMO m hm) (fun e => hle (le_of_eq e.symm))
 obtain ⟨e, heO, heM, he⟩ := exists_mem_not_mem_mod_fixed hP2 hlt hOP
  (fun g _ m hm => hMn.conj_mem m hm g) (fun g _ n hn => hOn.conj_mem n hn g)
 have hxe := he x hxP; obtain ⟨m₀, hm₀def⟩ : ∃ m₀ : H, m₀ = e⁻¹ * (x * e * x⁻¹) := ⟨_, rfl⟩
 have hm₀ : m₀ ∈ M := by
  have e1 : m₀ = e⁻¹ * (x * e * x⁻¹ * e⁻¹) * e⁻¹⁻¹ := by
   rw [hm₀def]; group
  rw [e1]; exact hMn.conj_mem _ hxe e⁻¹
 have hprod : m₀ * (x * m₀ * x⁻¹) * (x ^ 2 * m₀ * (x ^ 2)⁻¹) * (x ^ 3 * m₀ * (x ^ 3)⁻¹) = 1 := by
  rw [hm₀def, aux_tel, <- hc.central e, mul_inv_cancel_right, inv_mul_cancel]
 have hδy : m₀⁻¹ * (x ^ 2 * m₀ * (x ^ 2)⁻¹) ∈ D₁ := by
  refine (hs.mem₁ _).mpr ⟨M.mul_mem (M.inv_mem hm₀) (hMn.conj_mem m₀ hm₀ (x ^ 2)), ?_⟩
  have e1 : (m₀⁻¹ * (x ^ 2 * m₀ * (x ^ 2)⁻¹))⁻¹ *
    (x * (m₀⁻¹ * (x ^ 2 * m₀ * (x ^ 2)⁻¹)) * x⁻¹) =
    (x ^ 2 * m₀ * (x ^ 2)⁻¹)⁻¹ * m₀ * (x * m₀ * x⁻¹)⁻¹ * (x ^ 3 * m₀ * (x ^ 3)⁻¹) := by group
  rw [e1]
  exact aux_prod hκ hsq (fun z hz g => hc.conj_of_mem hz g) hm₀ (hMn.conj_mem m₀ hm₀ x)
   (hMn.conj_mem m₀ hm₀ (x ^ 2)) hprod
 have hδM : m₀⁻¹ * (x * m₀ * x⁻¹) ∈ M := M.mul_mem (M.inv_mem hm₀) (hMn.conj_mem m₀ hm₀ x)
 have h2 : (m₀⁻¹ * (x * m₀ * x⁻¹))⁻¹ * (x * (m₀⁻¹ * (x * m₀ * x⁻¹)) * x⁻¹) ∈ D₁ :=
  (D₁.mul_mem_cancel_right (D₁.inv_mem hδy)).mp (hZ₁ (delta_delta_mem hMn hsq x hm₀))
 obtain ⟨m, hm, hz⟩ := hsurj m₀ ((hs.mem₃ _).mpr ⟨hm₀, (hs.mem₂ _).mpr ⟨hδM, h2⟩⟩)
 have hfix : x * (e * m⁻¹) * x⁻¹ * (e * m⁻¹)⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
  have e1 : x * (e * m⁻¹) * x⁻¹ * (e * m⁻¹)⁻¹ =
    e * (e⁻¹ * (x * e * x⁻¹) * (m⁻¹ * (x * m * x⁻¹))⁻¹) * e⁻¹ := by group
  rw [e1, <- hm₀def, hc.conj_of_mem hz]; exact hz
 rcases hc.mem_four_of_fixed hy (Subgroup.mul_mem _ heO (Subgroup.inv_mem _ (hMO m hm)))
  hfix with h | h
 ·exact heM ((M.mul_mem_cancel_right (M.inv_mem hm)).mp (hZM h))
 ·exact heM ((M.mul_mem_cancel_right (M.inv_mem hm)).mp
   ((M.mul_mem_cancel_left haM).mp (hZM h)))
theorem SCh.exists_sq [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  {M D₁ D₂ D₃ : Subgroup H} (hs : SCh H x a M D₁ D₂ D₃) (hm₄ : ∃ m ∈ M, m ∉ D₃)
  (hsurj : ∀ k ∈ D₃, ∃ m ∈ M, k * (m⁻¹ * (x * m * x⁻¹))⁻¹ ∈ Subgroup.zpowers (x ^ 4))
  (hcen : ∀ m ∈ M, (∀ n ∈ M, m * n = n * m) -> m ∈ Subgroup.zpowers (x ^ 4)) {b : H}
  (hb : b * x * b⁻¹ = x⁻¹) :
  ∃ ρ n : H, ρ * x * ρ⁻¹ = x⁻¹ ∧ n ∈ M ∧ n ^ 2 = x ^ 4 ∧
   ρ * n * ρ⁻¹ * n⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
 classical
 obtain ⟨hMn, haM, hZM, hMO, hcomm, hsq⟩ := hc.closure_facts hs.cl
 obtain ⟨hZ₁, h12, h23, h3M, haD₁, haZ⟩ := hs.le hc
 have hκ : ∀ m ∈ M, ∀ n ∈ M, n * m * n⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) :=
  fun m hm n hn => hcomm m hm n (hMO n hn)
 have htt := hc.t_mul_t; have htne := hc.t_ne_one; have hZt := mem_zpowers_iff_of_mul_self htt
 have haa : a * a = 1 := by
  rw [<- pow_two]; exact hc.sq
 have hzc : ∀ z ∈ Subgroup.zpowers (x ^ 4), ∀ w : H, Commute w z :=
  fun z hz w => hc.central_of_mem hz w
 have hzz : ∀ z ∈ Subgroup.zpowers (x ^ 4), z * z = 1 := by
  intro z hz; rcases (hZt z).mp hz with h | h
  ·rw [h, one_mul]
  ·rw [h, htt]
 have hδM : ∀ m ∈ M, m⁻¹ * (x * m * x⁻¹) ∈ M := fun m hm =>
  M.mul_mem (M.inv_mem hm) (hMn.conj_mem m hm x)
 have hxa' : x⁻¹ * a * x = a * x ^ 4 := by
  have e : x⁻¹ * a * x = x⁻¹ * (x * a * x⁻¹) * x⁻¹⁻¹ * (x⁻¹ * (x ^ 4)⁻¹ * x⁻¹⁻¹) := by
   rw [hc.x_conj_a]; group
  rw [e, hc.conj_of_mem (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)),
   inv_eq_of_mul_eq_one_left htt]
  group
 have haδ : ∀ m ∈ M, Commute a (m⁻¹ * (x * m * x⁻¹)) := by
  intro m hm; have hz := hcomm m hm a hc.a_mem
  have hx : a * (x * m * x⁻¹) * a⁻¹ * (x * m * x⁻¹)⁻¹ = a * m * a⁻¹ * m⁻¹ := by
   have e : a * (x * m * x⁻¹) * a⁻¹ * (x * m * x⁻¹)⁻¹ =
     x * ((x⁻¹ * a * x) * m * (x⁻¹ * a * x)⁻¹ * m⁻¹) * x⁻¹ := by group
   have e' : (a * x ^ 4) * m * (a * x ^ 4)⁻¹ * m⁻¹ =
     a * (x ^ 4 * m * (x ^ 4)⁻¹) * a⁻¹ * m⁻¹ := by group
   rw [e, hxa', e', <- hc.central m, mul_inv_cancel_right, hc.conj_of_mem hz]
  apply mul_inv_eq_iff_eq_mul.mp
  have e : a * (m⁻¹ * (x * m * x⁻¹)) * a⁻¹ =
    m⁻¹ * (a * m * a⁻¹ * m⁻¹)⁻¹ * (a * (x * m * x⁻¹) * a⁻¹ * (x * m * x⁻¹)⁻¹) *
     (x * m * x⁻¹) := by group
  rw [e, hx, inv_mul_cancel_right]
 have haD₃ : ∀ k ∈ D₃, Commute a k := by
  intro k hk; obtain ⟨m, hm, hz⟩ := hsurj k hk
  have e : k = (k * (m⁻¹ * (x * m * x⁻¹))⁻¹) * (m⁻¹ * (x * m * x⁻¹)) :=
   (inv_mul_cancel_right _ _).symm
  rw [e]; exact (hzc _ hz a).mul_right (haδ m hm)
 obtain ⟨m₄, hm₄M, hm₄'⟩ := hm₄
 have ham₄ : a * m₄ * a⁻¹ * m₄⁻¹ = x ^ 4 := by
  refine ((hZt _).mp (hcomm m₄ hm₄M a hc.a_mem)).resolve_left (fun h => haZ ?_)
  have h1 : Commute a m₄ := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)
  refine hcen a haM (fun g hg => ?_)
  by_cases hg3 : g ∈ D₃
  ·exact (haD₃ g hg3).eq
  ·have h2 := haD₃ _ (hs.idx₃ m₄ hm₄M g hg hm₄' hg3)
   have h3 := h1.inv_right.mul_right h2; rw [inv_mul_cancel_left] at h3; exact h3.eq
 obtain ⟨m₃, hm₃def⟩ : ∃ m₃ : H, m₃ = m₄⁻¹ * (x * m₄ * x⁻¹) := ⟨_, rfl⟩
 obtain ⟨n, hndef⟩ : ∃ n : H, n = m₃⁻¹ * (x * m₃ * x⁻¹) := ⟨_, rfl⟩
 obtain ⟨α, hαdef⟩ : ∃ α : H, α = n⁻¹ * (x * n * x⁻¹) := ⟨_, rfl⟩
 have hm₃3 : m₃ ∈ D₃ := hm₃def ▸ hs.top m₄ hm₄M; have hm₃M : m₃ ∈ M := h3M hm₃3
 have hm₃2 : m₃ ∉ D₂ := fun h => hm₄' ((hs.mem₃ m₄).mpr ⟨hm₄M, hm₃def ▸ h⟩)
 have hn2 : n ∈ D₂ := hndef ▸ ((hs.mem₃ m₃).mp hm₃3).2; have hnM : n ∈ M := h3M (h23 hn2)
 have hn1 : n ∉ D₁ := fun h => hm₃2 ((hs.mem₂ m₃).mpr ⟨hm₃M, hndef ▸ h⟩)
 have hα1 : α ∈ D₁ := hαdef ▸ ((hs.mem₂ n).mp hn2).2; have hαM : α ∈ M := h3M (h23 (h12 hα1))
 have hαZ : α ∉ Subgroup.zpowers (x ^ 4) := fun h => hn1 ((hs.mem₁ n).mpr ⟨hnM, hαdef ▸ h⟩)
 have haα : a * α ∈ Subgroup.zpowers (x ^ 4) := ((hs.four α).mp hα1).resolve_left hαZ
 have hxm₄ : x * m₄ * x⁻¹ = m₄ * m₃ := by rw [hm₃def, mul_inv_cancel_left]
 have hxm₃ : x * m₃ * x⁻¹ = m₃ * n := by rw [hndef, mul_inv_cancel_left]
 have hxn : x * n * x⁻¹ = n * α := by rw [hαdef, mul_inv_cancel_left]
 have B1 : ∀ u ∈ M, ∀ u' ∈ M, ∀ v ∈ M, (u * u') * v * (u * u')⁻¹ * v⁻¹ =
   (u * v * u⁻¹ * v⁻¹) * (u' * v * u'⁻¹ * v⁻¹) := by
  intro u hu u' hu' v hv
  have e : (u * u') * v * (u * u')⁻¹ * v⁻¹ =
    (u * (u' * v * u'⁻¹ * v⁻¹) * u⁻¹) * (u * v * u⁻¹ * v⁻¹) := by group
  rw [e, hc.conj_of_mem (hκ v hv u' hu')]; exact (hzc _ (hκ v hv u hu) _).eq
 have B2 : ∀ u ∈ M, ∀ v ∈ M, ∀ v' ∈ M, u * (v * v') * u⁻¹ * (v * v')⁻¹ =
   (u * v * u⁻¹ * v⁻¹) * (u * v' * u⁻¹ * v'⁻¹) := by
  intro u hu v hv v' hv'
  have e : u * (v * v') * u⁻¹ * (v * v')⁻¹ =
    (u * v * u⁻¹ * v⁻¹) * (v * (u * v' * u⁻¹ * v'⁻¹) * v⁻¹) := by group
  rw [e, hc.conj_of_mem (hκ v' hv' u hu)]
 have B3 : ∀ u ∈ M, ∀ v ∈ M, (x * u * x⁻¹) * (x * v * x⁻¹) * (x * u * x⁻¹)⁻¹ * (x * v * x⁻¹)⁻¹ =
   u * v * u⁻¹ * v⁻¹ := by
  intro u hu v hv
  have e : (x * u * x⁻¹) * (x * v * x⁻¹) * (x * u * x⁻¹)⁻¹ * (x * v * x⁻¹)⁻¹ =
    x * (u * v * u⁻¹ * v⁻¹) * x⁻¹ := by group
  rw [e, hc.conj_of_mem (hκ v hv u hu)]
 have B4 : ∀ u ∈ M, ∀ v ∈ M, u⁻¹ * v * u⁻¹⁻¹ * v⁻¹ = u * v * u⁻¹ * v⁻¹ := by
  intro u hu v hv; have hz := hκ v hv u hu
  have e : u⁻¹ * v * u⁻¹⁻¹ * v⁻¹ = u⁻¹ * (u * v * u⁻¹ * v⁻¹)⁻¹ * u⁻¹⁻¹ := by group
  rw [e, hc.conj_of_mem (Subgroup.inv_mem _ hz)]; exact inv_eq_of_mul_eq_one_left (hzz _ hz)
 have B5 : ∀ u ∈ M, ∀ v ∈ M, u * v⁻¹ * u⁻¹ * v⁻¹⁻¹ = u * v * u⁻¹ * v⁻¹ := by
  intro u hu v hv; have hz := hκ v hv u hu
  have e : u * v⁻¹ * u⁻¹ * v⁻¹⁻¹ = v⁻¹ * (u * v * u⁻¹ * v⁻¹)⁻¹ * v⁻¹⁻¹ := by group
  rw [e, hc.conj_of_mem (Subgroup.inv_mem _ hz)]; exact inv_eq_of_mul_eq_one_left (hzz _ hz)
 have hxM : ∀ m ∈ M, x * m * x⁻¹ ∈ M := fun m hm => hMn.conj_mem m hm x
 have hI : α * m₄ * α⁻¹ * m₄⁻¹ = (x * n * x⁻¹) * m₃ * (x * n * x⁻¹)⁻¹ * m₃⁻¹ := by
  have l : α * m₄ * α⁻¹ * m₄⁻¹ =
    (n * m₄ * n⁻¹ * m₄⁻¹) * ((x * n * x⁻¹) * m₄ * (x * n * x⁻¹)⁻¹ * m₄⁻¹) := by
   rw [hαdef, B1 _ (M.inv_mem hnM) _ (hxM n hnM) _ hm₄M, B4 n hnM m₄ hm₄M]
  have r : (x * n * x⁻¹) * m₃ * (x * n * x⁻¹)⁻¹ * m₃⁻¹ =
    ((x * n * x⁻¹) * m₄ * (x * n * x⁻¹)⁻¹ * m₄⁻¹) * (n * m₄ * n⁻¹ * m₄⁻¹) := by
   rw [hm₃def, B2 _ (hxM n hnM) _ (M.inv_mem hm₄M) _ (hxM m₄ hm₄M),
    B5 _ (hxM n hnM) m₄ hm₄M, B3 n hnM m₄ hm₄M]
  rw [l, r]; exact (hzc _ (hκ m₄ hm₄M _ (hxM n hnM)) _).eq
 have hαa : α = a⁻¹ * (a * α) := by rw [inv_mul_cancel_left]
 have hl : α * m₄ * α⁻¹ * m₄⁻¹ = x ^ 4 := by
  have e : (a⁻¹ * (a * α)) * m₄ * (a⁻¹ * (a * α))⁻¹ * m₄⁻¹ =
    a⁻¹ * ((a * α) * m₄ * (a * α)⁻¹ * m₄⁻¹) * a⁻¹⁻¹ * (a⁻¹ * m₄ * a⁻¹⁻¹ * m₄⁻¹) := by group
  have e' : (a * α) * m₄ * (a * α)⁻¹ * m₄⁻¹ = 1 := by
   rw [<- (hzc _ haα m₄).eq, mul_inv_cancel_right, mul_inv_cancel]
  rw [hαa, e, e', mul_one, mul_inv_cancel, one_mul, B4 a haM m₄ hm₄M, ham₄]
 have hαm₃ : Commute α m₃ := by
  rw [hαa]; exact ((haD₃ m₃ hm₃3).inv_left).mul_left (hzc _ haα m₃).symm
 have hnm₃ : n * m₃ * n⁻¹ * m₃⁻¹ = x ^ 4 := by
  have h1 := hI; rw [hl, hxn, B1 n hnM α hαM m₃ hm₃M] at h1
  have e' : α * m₃ * α⁻¹ * m₃⁻¹ = 1 := by rw [hαm₃.eq, mul_inv_cancel_right, mul_inv_cancel]
  rw [e', mul_one] at h1; exact h1.symm
 have hnsq : n ^ 2 = x ^ 4 := by
  have h1 : (x * m₃ * x⁻¹) ^ 2 = m₃ ^ 2 := by
   rw [conj_pow, hc.conj_of_mem (hsq m₃ hm₃M)]
  have e : (m₃ * n) ^ 2 = m₃ ^ 2 * (m₃⁻¹ * (n * m₃ * n⁻¹ * m₃⁻¹) * m₃⁻¹⁻¹) * n ^ 2 := by
   rw [pow_two, pow_two, pow_two]; group
  rw [hxm₃, e, hnm₃, hc.conj_of_mem (Subgroup.mem_zpowers _), mul_assoc] at h1
  have h2 : x ^ 4 * n ^ 2 = 1 := mul_left_cancel (h1.trans (mul_one _).symm)
  exact (eq_inv_of_mul_eq_one_right h2).trans (inv_eq_of_mul_eq_one_left htt)
 have hnormA : ∀ g : H, (g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * x ^ 4) →
   ∀ d ∈ D₁, g * d * g⁻¹ ∈ D₁ := by
  intro g hg d hd
  have hga : g * a * g⁻¹ ∈ D₁ := by
   rcases hg with h | h
   ·rw [h]
    exact haD₁
   ·rw [h]
    exact D₁.mul_mem haD₁ (hZ₁ (Subgroup.mem_zpowers _))
  rcases (hs.four d).mp hd with h | h
  ·rw [hc.conj_of_mem h]
   exact hd
  ·have e : g * d * g⁻¹ = (g * a * g⁻¹)⁻¹ * (g * (a * d) * g⁻¹) := by group
   rw [e, hc.conj_of_mem h]; exact D₁.mul_mem (D₁.inv_mem hga) (hZ₁ h)
 have hb' : b⁻¹ * x * b = x⁻¹ := by
  have h1 : b⁻¹ * x⁻¹ * b = x := by
   rw [<- hb]; group
  have e : b⁻¹ * x * b = (b⁻¹ * x⁻¹ * b)⁻¹ := by group
  rw [e, h1]
 have hbi : b⁻¹ * x * b⁻¹⁻¹ = x⁻¹ := by rw [inv_inv, hb']
 have hbx : (b * x⁻¹) * x * (b * x⁻¹)⁻¹ = x⁻¹ := by
  have e : (b * x⁻¹) * x * (b * x⁻¹)⁻¹ = b * x * b⁻¹ := by group
  rw [e, hb]
 have hbn2 : b * n * b⁻¹ ∈ D₂ := by
  refine (hs.mem₂ _).mpr ⟨hMn.conj_mem n hnM b, ?_⟩
  have e : (b * n * b⁻¹)⁻¹ * (x * (b * n * b⁻¹) * x⁻¹) =
    b * n⁻¹ * (b⁻¹ * x * b) * n * (b⁻¹ * x * b)⁻¹ * b⁻¹ := by group
  have e' : b * n⁻¹ * x⁻¹ * n * x⁻¹⁻¹ * b⁻¹ =
    (b * x⁻¹) * (n⁻¹ * (x * n * x⁻¹))⁻¹ * (b * x⁻¹)⁻¹ := by group
  rw [e, hb', e', <- hαdef]; exact hnormA _ (hc.facts_of_inverts hbx).2.1 _ (D₁.inv_mem hα1)
 have hw : b * n * b⁻¹ * n⁻¹ ∈ D₁ := by
  by_cases h : b * n * b⁻¹ ∈ D₁
  ·exfalso
   apply hn1; have h1 := hnormA _ (hc.facts_of_inverts hbi).2.1 _ h
   have e : b⁻¹ * (b * n * b⁻¹) * b⁻¹⁻¹ = n := by group
   rwa [e] at h1
  ·exact hs.idx₁ _ hbn2 _ (D₂.inv_mem hn2) h (fun h' => hn1 (by
    have h2 := D₁.inv_mem h'
    rwa [inv_inv] at h2))
 rcases (hs.four _).mp hw with h | h
 ·exact ⟨b, n, hb, hnM, hnsq, h⟩
 ·refine ⟨b * x, n, (hc.facts_of_inverts hb).2.2.2, hnM, hnsq, ?_⟩
  have hβ1 : b * α * b⁻¹ ∈ D₁ := hnormA _ (hc.facts_of_inverts hb).2.1 _ hα1
  have hβZ : b * α * b⁻¹ ∉ Subgroup.zpowers (x ^ 4) := by
   intro h'; apply hαZ; have e : α = b⁻¹ * (b * α * b⁻¹) * b⁻¹⁻¹ := by group
   rw [e, hc.conj_of_mem h']; exact h'
  have haβ := ((hs.four _).mp hβ1).resolve_left hβZ
  have hnβ : n * (b * α * b⁻¹) * n⁻¹ = b * α * b⁻¹ := by
   have e : b * α * b⁻¹ = a⁻¹ * (a * (b * α * b⁻¹)) := by rw [inv_mul_cancel_left]
   have h1 : Commute n (b * α * b⁻¹) := by
    rw [e]; exact ((haD₃ n (h23 hn2)).symm.inv_right).mul_right (hzc _ haβ n)
   rw [h1.eq, mul_inv_cancel_right]
  have e : (b * x) * n * (b * x)⁻¹ * n⁻¹ =
    (b * n * b⁻¹ * n⁻¹) * (n * (b * (n⁻¹ * (x * n * x⁻¹)) * b⁻¹) * n⁻¹) := by group
  have e2 : (b * n * b⁻¹ * n⁻¹) * (b * α * b⁻¹) =
    (a⁻¹ * (a * (b * n * b⁻¹ * n⁻¹)) * a⁻¹⁻¹) * (a⁻¹ * a⁻¹) * (a * (b * α * b⁻¹)) := by group
  rw [e, <- hαdef, hnβ, e2, hc.conj_of_mem h, hc.a_inv, haa, mul_one]
  exact Subgroup.mul_mem _ h haβ
theorem O8Cfg.normal_four_of_sq_not_mem [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  (hy : x ^ 2 ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (g : H) : g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * x ^ 4 := by
 classical
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 by_contra hg
 obtain ⟨D₁, D₂, D₃, hs⟩ := hc.exists_chain hy (M := Subgroup.normalClosure ({a} : Set H)) rfl
 obtain ⟨hMn, haM, hZM, hMO, hcomm, hsq⟩ := hc.closure_facts hs.cl
 have hM1 : ¬ Subgroup.normalClosure ({a} : Set H) ≤ D₁ := by
  intro h; apply hg; rcases (hs.four _).mp (h (hMn.conj_mem a haM g)) with h' | h'
  ·rcases (mem_zpowers_iff_of_mul_self hc.t_mul_t _).mp h' with h'' | h''
   ·exact absurd (conj_eq_one_iff.mp h'') hc.a_ne_one
   ·exact absurd (conj_eq_of_central hc.central h'') hc.a_ne_t
  ·have e : g * a * g⁻¹ = a⁻¹ * (a * (g * a * g⁻¹)) := by rw [inv_mul_cancel_left]
   rcases (mem_zpowers_iff_of_mul_self hc.t_mul_t _).mp h' with h'' | h''
   ·exact Or.inl (by rw [e, h'', mul_one, hc.a_inv])
   ·exact Or.inr (by rw [e, h'', hc.a_inv])
 have hN : ∀ h : H, (∀ m ∈ Subgroup.normalClosure ({a} : Set H),
   h * m * h⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)) -> h ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
  fun h hh => hs.mem_core_of_fixes hc hy hM1 hh
 rcases (hs.cases hc).2 with hM2 | ⟨hcard, h32⟩
 ·exact hy (hN _ (fun m hm => hs.sq_fixes hc (hM2 hm)))
 ·obtain ⟨b, hb⟩ := isConj_iff.mp (isConj_inv_of_rational hc.gc.rat x)
  by_cases h : Nat.card (Subgroup.normalClosure ({a} : Set H)) = 32
  ·obtain ⟨hm₄, hsurj⟩ := h32 h
   have hOM := hs.core_le hc hy hsurj
   have hnab : ¬ ∀ m ∈ Subgroup.normalClosure ({a} : Set H),
     ∀ n ∈ Subgroup.normalClosure ({a} : Set H), m * n = n * m := by
    intro hab; have h1 := (hs.abelian_facts hc hab hM1).1; omega
   have hcen : ∀ m ∈ Subgroup.normalClosure ({a} : Set H),
     (∀ n ∈ Subgroup.normalClosure ({a} : Set H), m * n = n * m) →
      m ∈ Subgroup.zpowers (x ^ 4) := by
    intro m hm hmc
    have hle := hc.le_of_centralizes_closure hy hs.cl hnab
     (Subgroup.normalClosure ({a} : Set H) ⊓
      Subgroup.centralizer ((Subgroup.normalClosure ({a} : Set H) : Subgroup H) : Set H))
     inferInstance (fun d hd => hMO d (Subgroup.mem_inf.mp hd).1)
     (fun d hd m hm =>
      ((Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp hd).2) m hm).symm)
    exact hle (Subgroup.mem_inf.mpr ⟨hm,
     Subgroup.mem_centralizer_iff.mpr (fun n hn => (hmc n hn).symm)⟩)
   obtain ⟨ρ, n, hρ, hnM, hn2, hρn⟩ := hs.exists_sq hc hm₄ hsurj hcen hb
   obtain ⟨u, g', hu, huO, hgu, hρg, hg2⟩ := hc.exists_pair hy hρ
   exact hc.false_of_pair hy hρ hcard hN (fun _ => ⟨hOM, hcen, n, hnM, hn2, hρn⟩) hu huO hgu
    hρg hg2
  ·obtain ⟨u, g', hu, huO, hgu, hρg, hg2⟩ := hc.exists_pair hy hb
   exact hc.false_of_pair hy hb hcard hN (fun h' => absurd h' h) hu huO hgu hρg hg2
end O8s3

-- ===== FlatStep4 =====

/-- `FlatH4` holds: `O8s.lean`, `O8s2.lean`, `O8s3.lean`. -/
theorem flatStep4 : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.H4 := by
 intro K _ _ _ y b hrat hprimes hcent hcomm hord hcen hcore hb hby hy g
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 have hc : O8Cfg K y b := ⟨⟨hrat, hprimes, hcent, hcomm⟩, hord, hcen,
  hcore _ (normalPCore_normal 3) (normalPCore_isPGroup 3), hb, hby⟩
 exact hc.normal_four_of_sq_not_mem
  (fun h => hy ⟨_, normalPCore_normal 2, normalPCore_isPGroup 2, h⟩) g
end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.H4 :=
  OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.flatStep4
