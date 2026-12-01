import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2

/-!
# Step `H3` of the reduction `R2.H3.R2`

We prove `OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.H3`. Parts, in order: Prelude, FlatDefs, MC, Counting, BR, Cfg, NC, CaseQ, Mod, ModTools, QR, Block, M8, PG, O8a, O8b, M4, Three, M4Three, O8c, O8g, O8f, O8e, O8eA, O8eB, O8eC, O8e2a, O8e2b, O8e2c, O8e2d, O8e2, FlatStep3.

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
theorem GCfg.not_mem_commutator {H : Type} [Group H] {x : H} (h : GCfg H x) (hx1 : x ≠ 1) :
  x ∉ commutator H :=
 h.comm H (MonoidHom.id H) Function.surjective_id hx1
theorem GCfg.index_le_four {H : Type} [Group H] [Finite H] {x : H} (h : GCfg H x) (hx1 : x ≠ 1)
  (N : Subgroup H) [N.Normal] (hxN : x ∈ N) : N.index ≤ 4 :=
 index_le_four_of_mem_normal h.cent (h.not_mem_commutator hx1) N hxN
theorem GCfg.isPGroup_two {H : Type} [Group H] [Finite H] {x : H} (h : GCfg H x) (hx1 : x ≠ 1)
  (M : Subgroup H) [M.Normal] (hM : IsPGroup 2 M) (hxM : x ∈ M) : IsPGroup 2 H :=
 isPGroup_two_of_mem_normal_two_subgroup h.primes h.rat h.cent (h.not_mem_commutator hx1) M hM hxM
theorem GCfg.centralizer_eq_zpowers {H : Type} [Group H] [Finite H] {x : H} (h : GCfg H x)
  (hx : orderOf x = 8) : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x :=
 (Subgroup.eq_of_le_of_card_ge
  (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  (by rw [Nat.card_zpowers, hx]; exact h.cent)).symm
theorem exists_mem_not_mem_of_not_le_two {G : Type*} [Group G] {R A B : Subgroup G}
  (hA : ¬ R ≤ A) (hB : ¬ R ≤ B) : ∃ g ∈ R, g ∉ A ∧ g ∉ B := by
 obtain ⟨a, haR, haA⟩ := SetLike.not_le_iff_exists.mp hA
 obtain ⟨b, hbR, hbB⟩ := SetLike.not_le_iff_exists.mp hB; by_cases h1 : a ∈ B
 ·by_cases h2 : b ∈ A
  ·refine ⟨a * b, R.mul_mem haR hbR, fun h => haA ?_, fun h => hbB ?_⟩
   ·exact (A.mul_mem_cancel_right h2).mp h
   ·exact (B.mul_mem_cancel_left h1).mp h
  ·exact ⟨b, hbR, h2, hbB⟩
 ·exact ⟨a, haR, haA, h1⟩
theorem exists_mem_not_mem_of_not_le_three {G : Type*} [Group G] {R A B C : Subgroup G}
  (hsq : ∀ b ∈ R, ∀ K : Subgroup G, b ^ 2 ∈ K -> b ∈ K)
  (hA : ¬ R ≤ A) (hB : ¬ R ≤ B) (hC : ¬ R ≤ C) : ∃ g ∈ R, g ∉ A ∧ g ∉ B ∧ g ∉ C := by
 obtain ⟨a, haR, haB, haC⟩ := exists_mem_not_mem_of_not_le_two hB hC
 obtain ⟨b, hbR, hbA, hbC⟩ := exists_mem_not_mem_of_not_le_two hA hC; by_cases ha : a ∈ A
 ·by_cases hb : b ∈ B
  ·by_cases h1 : a * b ∈ C
   ·have hb2A : b ^ 2 ∉ A := fun h => hbA (hsq b hbR A h)
    refine ⟨a * b ^ 2, R.mul_mem haR (R.pow_mem hbR 2),
     fun h => hb2A ((A.mul_mem_cancel_left ha).mp h),
     fun h => haB ((B.mul_mem_cancel_right (B.pow_mem hb 2)).mp h), fun h => hbC ?_⟩
    have e : b = (a * b)⁻¹ * (a * b ^ 2) := by group
    rw [e]; exact C.mul_mem (C.inv_mem h1) h
   ·exact ⟨a * b, R.mul_mem haR hbR, fun h => hbA ((A.mul_mem_cancel_left ha).mp h),
     fun h => haB ((B.mul_mem_cancel_right hb).mp h), h1⟩
  ·exact ⟨b, hbR, hbA, hb, hbC⟩
 ·exact ⟨a, haR, ha, haB, haC⟩
theorem exists_lt_inv_mul_mem_of_index_le_four {G : Type*} [Group G] [Finite G] (N : Subgroup G)
  (hN : N.index ≤ 4) (f : Fin 5 -> G) : ∃ i j : Fin 5, i < j ∧ (f i)⁻¹ * f j ∈ N := by
 by_contra hcon
 push Not at hcon
 have hinj : Function.Injective (fun i => (f i : G ⧸ N)) := by
  intro i j h; by_contra hij; have h1 : (f i)⁻¹ * f j ∈ N := QuotientGroup.eq.mp h
  rcases lt_or_gt_of_ne hij with h2 | h2
  ·exact hcon i j h2 h1
  ·apply hcon j i h2
   have h3 := N.inv_mem h1; rwa [mul_inv_rev, inv_inv] at h3
 have h5 := Nat.card_le_card_of_injective _ hinj; rw [Nat.card_fin] at h5
 have h4 : Nat.card (G ⧸ N) ≤ 4 := hN; omega
theorem sq_conj {G : Type*} [Group G] (g e : G) :
  g ^ 2 * e * (g ^ 2)⁻¹ = g * (g * e * g⁻¹) * g⁻¹ := by
 rw [pow_two, mul_inv_rev]; simp only [mul_assoc]
theorem eq_one_of_eq_inv_of_pow_three {A : Type*} [Group A] {r : A} (h3 : r ^ 3 = 1)
  (h : r = r⁻¹) : r = 1 := by
 have h2 : r * r = 1 := by
  nth_rewrite 2 [h]; exact mul_inv_cancel r
 calc r = r ^ 3 * (r * r)⁻¹ := by group
  _ = 1 := by rw [h3, h2, inv_one, mul_one]
theorem eq_of_sq_eq_of_pow_three {A : Type*} [Group A] {r s : A} (hr : r ^ 3 = 1) (hs : s ^ 3 = 1)
  (h : r ^ 2 = s ^ 2) : r = s := by
 have e : ∀ u : A, u ^ 3 = 1 -> u = (u ^ 2) ^ 2 := by
  intro u hu; rw [<- pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, hu, one_mul]
 rw [e r hr, e s hs, h]
theorem fixes_or_inverts_all_of_cover {A : Type*} [CommGroup A] (h3 : ∀ r : A, r ^ 3 = 1)
  (α β : A →* A) (hα : ∀ r, α (α r) = r) (hαβ : ∀ r, α (β r) = β (α r))
  (hcov : ∀ r, α r = r ∨ α r = r⁻¹ ∨ β r = r ∨ β r = r⁻¹) :
  (∀ r, α r = r) ∨ (∀ r, α r = r⁻¹) ∨ (∀ r, β r = r) ∨ (∀ r, β r = r⁻¹) := by
 have hinv1 : ∀ r : A, r = r⁻¹ -> r = 1 := fun r h => eq_one_of_eq_inv_of_pow_three (h3 r) h
 have hsq : ∀ r s : A, r ^ 2 = s ^ 2 -> r = s := fun r s h =>
  eq_of_sq_eq_of_pow_three (h3 r) (h3 s) h
 by_cases hA1 : ∀ r, α r = r
 ·exact Or.inl hA1
 by_cases hA2 : ∀ r, α r = r⁻¹
 ·exact Or.inr (Or.inl hA2)
 right; right
 push Not at hA1 hA2
 obtain ⟨r₁, hr₁⟩ := hA1; obtain ⟨r₂, hr₂⟩ := hA2
 have key : ∀ a₁ a₂ : A, α a₁ = a₁ -> a₁ ≠ 1 -> α a₂ = a₂⁻¹ -> a₂ ≠ 1 →
   (β a₁ = a₁ ∧ β a₂ = a₂) ∨ (β a₁ = a₁⁻¹ ∧ β a₂ = a₂⁻¹) := by
  intro a₁ a₂ h1 h1n h2 h2n
  have sub : ∀ c : A, α c = c⁻¹ -> c ≠ 1 →
    β a₁ * β c = a₁ * c ∨ β a₁ * β c = a₁⁻¹ * c⁻¹ := by
   intro c hc hcn; have e1 : α (a₁ * c) = a₁ * c⁻¹ := by rw [map_mul, h1, hc]
   rcases hcov (a₁ * c) with h | h | h | h
   ·exfalso
    rw [e1] at h; exact hcn (hinv1 c (mul_left_cancel h).symm)
   ·exfalso
    rw [e1, mul_inv] at h; exact h1n (hinv1 a₁ (mul_right_cancel h))
   ·left
    rw [<- map_mul]; exact h
   ·right
    rw [<- map_mul, h, mul_inv]
  have h2' : α a₂⁻¹ = a₂⁻¹⁻¹ := by rw [map_inv, h2]
  have h2n' : a₂⁻¹ ≠ 1 := fun h => h2n (inv_eq_one.mp h)
  have hprod : ∀ u v : A, β a₁ * β a₂ = u -> β a₁ * β a₂⁻¹ = v -> β a₁ ^ 2 = u * v := by
   intro u v hu hv; rw [<- hu, <- hv, map_inv, mul_mul_mul_comm, mul_inv_cancel, mul_one, pow_two]
  rcases sub a₂ h2 h2n with hp | hp <;> rcases sub a₂⁻¹ h2' h2n' with hm | hm
  ·left
   have e : β a₁ ^ 2 = a₁ ^ 2 := by
    rw [hprod _ _ hp hm, mul_mul_mul_comm, mul_inv_cancel, mul_one, pow_two]
   have e1 := hsq _ _ e; rw [e1] at hp; exact ⟨e1, mul_left_cancel hp⟩
  ·exfalso
   have e : β a₁ ^ 2 = a₂ ^ 2 := by
    rw [hprod _ _ hp hm, inv_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul, pow_two]
   have e1 := hsq _ _ e
   have e2 : α a₂ = a₂ := by
    rw [<- e1, hαβ, h1]
   rw [h2] at e2; exact h2n (hinv1 a₂ e2.symm)
  ·exfalso
   have e : β a₁ ^ 2 = a₂⁻¹ ^ 2 := by
    rw [hprod _ _ hp hm, mul_mul_mul_comm, inv_mul_cancel, one_mul, pow_two]
   have e1 := hsq _ _ e
   have e2 : α a₂⁻¹ = a₂⁻¹ := by
    rw [<- e1, hαβ, h1]
   rw [map_inv, h2, inv_inv] at e2; exact h2n (hinv1 a₂ e2)
  ·right
   have e : β a₁ ^ 2 = a₁⁻¹ ^ 2 := by
    rw [hprod _ _ hp hm, inv_inv, mul_mul_mul_comm, inv_mul_cancel, mul_one, pow_two]
   have e1 := hsq _ _ e; rw [e1] at hp; exact ⟨e1, mul_left_cancel hp⟩
 have hfix : ∀ r : A, α (r * α r) = r * α r := by
  intro r; rw [map_mul, hα, mul_comm]
 have hinvt : ∀ r : A, α (r * (α r)⁻¹) = (r * (α r)⁻¹)⁻¹ := by
  intro r; rw [map_mul, map_inv, hα, mul_inv, inv_inv, mul_comm]
 have hdec : ∀ r : A, r ^ 2 = (r * α r) * (r * (α r)⁻¹) := by
  intro r; rw [mul_mul_mul_comm, mul_inv_cancel, mul_one, pow_two]
 obtain ⟨a₁, ha₁, ha₁n⟩ : ∃ a₁ : A, α a₁ = a₁ ∧ a₁ ≠ 1 :=
  ⟨r₂ * α r₂, hfix r₂, fun h => hr₂ (eq_inv_of_mul_eq_one_right h)⟩
 obtain ⟨a₂, ha₂, ha₂n⟩ : ∃ a₂ : A, α a₂ = a₂⁻¹ ∧ a₂ ≠ 1 :=
  ⟨r₁ * (α r₁)⁻¹, hinvt r₁, fun h => hr₁ (mul_inv_eq_one.mp h).symm⟩
 rcases key a₁ a₂ ha₁ ha₁n ha₂ ha₂n with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
 ·left
  intro r
  have hp : β (r * α r) = r * α r := by
   by_cases h1 : r * α r = 1
   ·rw [h1, map_one]
   ·rcases key (r * α r) a₂ (hfix r) h1 ha₂ ha₂n with ⟨h, -⟩ | ⟨-, h⟩
    ·exact h
    ·exfalso
     rw [hb2] at h; exact ha₂n (hinv1 a₂ h)
  have hm : β (r * (α r)⁻¹) = r * (α r)⁻¹ := by
   by_cases h1 : r * (α r)⁻¹ = 1
   ·rw [h1, map_one]
   ·rcases key a₁ (r * (α r)⁻¹) ha₁ ha₁n (hinvt r) h1 with ⟨-, h⟩ | ⟨h, -⟩
    ·exact h
    ·exfalso
     rw [hb1] at h; exact ha₁n (hinv1 a₁ h)
  apply hsq; rw [<- map_pow, hdec r, map_mul, hp, hm]
 ·right
  intro r
  have hp : β (r * α r) = (r * α r)⁻¹ := by
   by_cases h1 : r * α r = 1
   ·rw [h1, map_one, inv_one]
   ·rcases key (r * α r) a₂ (hfix r) h1 ha₂ ha₂n with ⟨-, h⟩ | ⟨h, -⟩
    ·exfalso
     rw [hb2] at h; exact ha₂n (hinv1 a₂ h.symm)
    ·exact h
  have hm : β (r * (α r)⁻¹) = (r * (α r)⁻¹)⁻¹ := by
   by_cases h1 : r * (α r)⁻¹ = 1
   ·rw [h1, map_one, inv_one]
   ·rcases key a₁ (r * (α r)⁻¹) ha₁ ha₁n (hinvt r) h1 with ⟨h, -⟩ | ⟨-, h⟩
    ·exfalso
     rw [hb1] at h; exact ha₁n (hinv1 a₁ h.symm)
    ·exact h
  apply hsq; rw [<- map_pow, hdec r, map_mul, hp, hm, <- mul_inv, inv_pow, hdec r]
theorem commutator_mem_of_index_le_four {G : Type*} [Group G] [Finite G] (N : Subgroup G)
  [N.Normal] (hN : N.index ≤ 4) (g k : G) : g * k * g⁻¹ * k⁻¹ ∈ N := by
 have hcomm : ∀ a b : G ⧸ N, a * b = b * a := by
  have hc : Nat.card (G ⧸ N) ≤ 4 := hN; have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
  have hcases : Nat.card (G ⧸ N) = 1 ∨ Nat.card (G ⧸ N) = 2 ∨ Nat.card (G ⧸ N) = 3 ∨
    Nat.card (G ⧸ N) = 2 ^ 2 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  ·have hs : Subsingleton (G ⧸ N) := (Nat.card_eq_one_iff_unique.mp h1).1
   intro a b; exact Subsingleton.elim _ _
  ·have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
   have hcyc : IsCyclic (G ⧸ N) := isCyclic_of_prime_card h2
   exact fun a b => (IsCyclic.commGroup (α := G ⧸ N)).mul_comm a b
  ·have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
   have hcyc : IsCyclic (G ⧸ N) := isCyclic_of_prime_card h3
   exact fun a b => (IsCyclic.commGroup (α := G ⧸ N)).mul_comm a b
  ·have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
   have hmc : IsMulCommutative (G ⧸ N) := IsPGroup.isMulCommutative_of_card_eq_prime_sq h4
   exact fun a b => hmc.is_comm.comm a b
 apply (QuotientGroup.eq_one_iff _).mp
 have e : ((g * k * g⁻¹ * k⁻¹ : G) : G ⧸ N) = (g : G ⧸ N) * (k : G ⧸ N) * (g : G ⧸ N)⁻¹ *
   (k : G ⧸ N)⁻¹ := rfl
 rw [e, hcomm (g : G ⧸ N) (k : G ⧸ N), mul_inv_cancel_right, mul_inv_cancel]
structure QStr (Q : Type*) [Group Q] (z : Q) (R : Subgroup Q) : Prop where
 normal : R.Normal
 ne_bot : R ≠ ⊥
 cent : Subgroup.centralizer (R : Set Q) ≤ R
 inv : ∀ r ∈ R, z * r * z⁻¹ = r⁻¹
 comm : ∀ r ∈ R, ∀ s ∈ R, r * s = s * r
 exp : ∀ r ∈ R, r ^ 3 = 1
 sq : ∀ g : Q, g ^ 2 ∈ R
 commutator : ∀ g k : Q, g * k * g⁻¹ * k⁻¹ ∈ R
 idx : ∃ N : Subgroup Q, N.index ≤ 4 ∧ ∀ g : Q, g ∈ N ↔ g ∈ R ∨ z * g ∈ R
 zsq : z ^ 2 = 1
 znot : z ∉ R
theorem GCfg.qStr {Q : Type} [Group Q] [Finite Q] [Group.IsSolvable Q] {z : Q} (h : GCfg Q z)
    (hO : (sSup {N₉ : Subgroup Q | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup Q) = ⊥) (hz1 : z ≠ 1) (hz2 : z ^ 2 = 1) : QStr Q z ((sSup {N₉ : Subgroup Q | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup Q)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨R, hRdef⟩ : ∃ R : Subgroup Q, R = (sSup {N₉ : Subgroup Q | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup Q) := ⟨_, rfl⟩
  rw [<- hRdef]; have hRn : R.Normal := hRdef ▸ normalPCore_normal 3
  have hR3 : ∀ r ∈ R, ∃ k : ℕ, r ^ 3 ^ k = 1 := by
    intro r hr; have hp : IsPGroup 3 R := hRdef ▸ normalPCore_isPGroup 3
    obtain ⟨k, hk⟩ := hp ⟨r, hr⟩; exact ⟨k, congrArg Subtype.val hk⟩
  have hzz : z * z = 1 := by
    rw [<- pow_two]; exact hz2
  have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_left hzz
  have h5 : (sSup {N₉ : Subgroup Q | N₉.Normal ∧ IsPGroup 5 N₉} : Subgroup Q) = ⊥ := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (normalPCore_isPGroup (G := Q) 5)
    have hdvd := Subgroup.card_subgroup_dvd_card ((sSup {N₉ : Subgroup Q | N₉.Normal ∧ IsPGroup 5 N₉} : Subgroup Q))
    rw [hn] at hdvd; rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, pow_zero] at hn
      exact Subgroup.eq_bot_of_card_eq _ hn
    · exfalso
      have h5d : 5 ∣ Nat.card Q := (dvd_pow_self 5 h0.ne').trans hdvd
      rcases h.primes 5 (by norm_num) h5d with h' | h' <;> omega
  have hcent : Subgroup.centralizer (R : Set Q) ≤ R := by
    have h1 := centralizer_fitting_le_of_two_three_five (G := Q)
      (fun p hp hd => (h.primes p hp hd).elim Or.inl (fun h => Or.inr (Or.inl h))) hO
    rw [h5, sup_bot_eq, <- hRdef] at h1; exact h1
  have hRne : R ≠ ⊥ := by
    intro hb
    have hzc : z ∈ Subgroup.centralizer (R : Set Q) := by
      rw [Subgroup.mem_centralizer_iff]; intro r hr
      have hr1 : r = 1 := by
        have hr' : r ∈ (⊥ : Subgroup Q) := hb ▸ hr; exact Subgroup.mem_bot.mp hr'
      rw [hr1, one_mul, mul_one]
    have hz' := hcent hzc; rw [hb] at hz'; exact hz1 (Subgroup.mem_bot.mp hz')
  have hznot : z ∉ R := by
    intro hz; obtain ⟨k, hk⟩ := hR3 z hz
    have hmem := mem_of_sq_mem_of_pow_three hk ⊥ (by rw [hz2]; exact Subgroup.one_mem _)
    exact hz1 (Subgroup.mem_bot.mp hmem)
  have hfpf : ∀ r ∈ R, z * r = r * z -> r = 1 := by
    intro r hr hzr; by_contra hr1; obtain ⟨k, hk⟩ := hR3 r hr
    obtain ⟨d, hd3, hdz⟩ : ∃ d : Q, orderOf d = 3 ∧ z * d = d * z := by
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hk)
      have hj1 : j ≠ 0 := by
        rintro rfl; rw [pow_zero] at hj; exact hr1 (orderOf_eq_one_iff.mp hj)
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj1; refine ⟨r ^ 3 ^ i, ?_, ?_⟩
      · apply orderOf_eq_prime
        · rw [<- pow_mul, <- pow_succ, <- hj]
          exact pow_orderOf_eq_one r
        · intro e
          have hd := orderOf_dvd_of_pow_eq_one e; rw [hj] at hd
          have hle := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 3)).mp hd
          omega
      · exact (Commute.pow_right (show Commute z r from hzr) _).eq
    have hd3' : d ^ 3 = 1 := hd3 ▸ pow_orderOf_eq_one d
    have hzo : orderOf z = 2 := orderOf_eq_prime hz2 hz1; have hcomm : Commute z d := hdz
    have ho : orderOf (z * d) = 6 := by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hzo, hd3]; decide), hzo, hd3]
    have hw3 : (z * d) ^ 3 = z := by
      rw [hcomm.mul_pow, hd3', mul_one, pow_succ, hz2, one_mul]
    have hwC : z * d ∈ Subgroup.centralizer ({z} : Set Q) :=
      Subgroup.mem_centralizer_singleton_iff.mpr (by rw [mul_assoc, <- hdz])
    have hle : Subgroup.zpowers (z * d) ≤ Subgroup.centralizer ({z} : Set Q) :=
      Subgroup.zpowers_le.mpr hwC
    have hcard6 : Nat.card (Subgroup.zpowers (z * d)) = 6 := by
      rw [Nat.card_zpowers, ho]
    have hdvd := Subgroup.card_dvd_of_le hle; rw [hcard6] at hdvd; have hc := h.cent
    have hpos : 0 < Nat.card (Subgroup.centralizer ({z} : Set Q)) := Nat.card_pos
    have hC6 : Nat.card (Subgroup.centralizer ({z} : Set Q)) = 6 := by
      obtain ⟨m, hm⟩ := hdvd; omega
    have hCeq : Subgroup.zpowers (z * d) = Subgroup.centralizer ({z} : Set Q) :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hcard6, hC6])
    obtain ⟨g, hg⟩ := isConj_iff.mp (h.rat (z * d) 5 (by rw [ho]; decide))
    have hgz : g * z * g⁻¹ = z := by
      have e : g * (z * d) ^ 3 * g⁻¹ = ((z * d) ^ 3) ^ 5 := by
        rw [<- conj_pow, hg, <- pow_mul, <- pow_mul]
      rw [hw3] at e; rw [e, show 5 = 2 * 2 + 1 from rfl, pow_succ, pow_mul, hz2, one_pow, one_mul]
    have hgC : g ∈ Subgroup.zpowers (z * d) := by
      rw [hCeq]; exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hgz)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgC
    have hcm : (z * d) ^ n * (z * d) * ((z * d) ^ n)⁻¹ = z * d :=
      mul_inv_eq_iff_eq_mul.mpr (Commute.zpow_left (Commute.refl (z * d)) n).eq
    rw [hcm] at hg
    have h4 : (z * d) ^ 4 = 1 := by
      have e : (z * d) ^ 4 * (z * d) = 1 * (z * d) := by
        rw [<- pow_succ, one_mul]; exact hg.symm
      exact mul_right_cancel e
    have h64 := orderOf_dvd_of_pow_eq_one h4; rw [ho] at h64; omega
  obtain ⟨hinv, hab⟩ : (∀ r ∈ R, z * r * z⁻¹ = r⁻¹) ∧ (∀ r ∈ R, ∀ s ∈ R, r * s = s * r) := by
    obtain ⟨h1, h2⟩ := inv_of_fpf_involution (MulAut.conjNormal (H := R) z)
      (fun k => by
        apply Subtype.ext; rw [MulAut.conjNormal_apply, MulAut.conjNormal_apply, hzinv]
        calc z * (z * (k : Q) * z) * z = (z * z) * (k : Q) * (z * z) := by group
          _ = (k : Q) := by rw [hzz, one_mul, mul_one])
      (fun k hk => by
        have e := congrArg Subtype.val hk; rw [MulAut.conjNormal_apply] at e
        exact Subtype.ext (hfpf k k.2 (mul_inv_eq_iff_eq_mul.mp e)))
    refine ⟨fun r hr => ?_, fun r hr s hs => congrArg Subtype.val (h2 ⟨r, hr⟩ ⟨s, hs⟩)⟩
    have e := congrArg Subtype.val (h1 ⟨r, hr⟩); rw [MulAut.conjNormal_apply] at e; exact e
  have hconjz : ∀ g : Q, g * z * g⁻¹ * z ∈ R := by
    intro g; apply hcent; rw [Subgroup.mem_centralizer_iff]; intro r hr
    have hr' : g⁻¹ * r⁻¹ * g ∈ R := by
      have h1 := hRn.conj_mem r⁻¹ (R.inv_mem hr) g⁻¹; rwa [inv_inv] at h1
    have e1 := hinv r hr; have e2 := hinv _ hr'
    have e3 : (g * z * g⁻¹ * z) * r * (g * z * g⁻¹ * z)⁻¹ = r := by
      calc (g * z * g⁻¹ * z) * r * (g * z * g⁻¹ * z)⁻¹
          = g * z * g⁻¹ * (z * r * z⁻¹) * g * z⁻¹ * g⁻¹ := by group
        _ = g * (z * (g⁻¹ * r⁻¹ * g) * z⁻¹) * g⁻¹ := by
            rw [e1]; group
        _ = r := by
            rw [e2]; group
    exact (mul_inv_eq_iff_eq_mul.mp e3).symm
  obtain ⟨N, hNmem⟩ : ∃ N : Subgroup Q, ∀ g : Q, g ∈ N ↔ g ∈ R ∨ z * g ∈ R := by
    refine ⟨{ carrier := {g | g ∈ R ∨ z * g ∈ R}
              one_mem' := Or.inl R.one_mem
              mul_mem' := ?_
              inv_mem' := ?_ }, fun g => Iff.rfl⟩
    · rintro a b (ha | ha) (hb | hb)
      · exact Or.inl (R.mul_mem ha hb)
      · right
        have e : z * (a * b) = (z * a * z⁻¹) * (z * b) := by group
        rw [e]; exact R.mul_mem (hRn.conj_mem a ha z) hb
      · right
        rw [<- mul_assoc]; exact R.mul_mem ha hb
      · left
        have e : a * b = (z⁻¹ * (z * a) * z⁻¹⁻¹) * ((z * z)⁻¹ * (z * b)) := by group
        rw [e, hzz, inv_one, one_mul]; exact R.mul_mem (hRn.conj_mem (z * a) ha z⁻¹) hb
    · rintro a (ha | ha)
      · exact Or.inl (R.inv_mem ha)
      · right
        have e : z * a⁻¹ = z * (z * a)⁻¹ * z⁻¹ * (z * z) := by group
        rw [e, hzz, mul_one]; exact hRn.conj_mem _ (R.inv_mem ha) z
  have hNn : N.Normal := by
    refine ⟨fun a ha g => ?_⟩
    rw [hNmem] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (hRn.conj_mem a ha g)
    · right
      have e : z * (g * a * g⁻¹) = (z * z) * ((g * z * g⁻¹ * z)⁻¹ * (g * (z * a) * g⁻¹)) := by
        group
      rw [e, hzz, one_mul]; exact R.mul_mem (R.inv_mem (hconjz g)) (hRn.conj_mem _ ha g)
  have hzN : z ∈ N := (hNmem z).mpr (Or.inr (by rw [hzz]; exact R.one_mem))
  have hN4 : N.index ≤ 4 := h.index_le_four hz1 N hzN
  have hcommR : ∀ g k : Q, g * k * g⁻¹ * k⁻¹ ∈ R := by
    intro g k; rcases (hNmem _).mp (commutator_mem_of_index_le_four N hN4 g k) with hc | hc
    · exact hc
    · exfalso
      have hne : QuotientGroup.mk' R z ≠ 1 := fun e => hznot ((QuotientGroup.eq_one_iff z).mp e)
      refine h.comm (Q ⧸ R) (QuotientGroup.mk' R) (QuotientGroup.mk'_surjective R) hne ?_
      have hm := Subgroup.commutator_mem_commutator (g₁ := QuotientGroup.mk' R g)
        (g₂ := QuotientGroup.mk' R k) (Subgroup.mem_top _) (Subgroup.mem_top _)
      rw [commutatorElement_def] at hm
      have e1 : QuotientGroup.mk' R z * QuotientGroup.mk' R (g * k * g⁻¹ * k⁻¹) = 1 := by
        rw [<- map_mul]; exact (QuotientGroup.eq_one_iff _).mpr hc
      have e2 : QuotientGroup.mk' R z = (QuotientGroup.mk' R (g * k * g⁻¹ * k⁻¹))⁻¹ :=
        eq_inv_of_mul_eq_one_left e1
      rw [e2]; apply Subgroup.inv_mem; rw [map_mul, map_mul, map_mul, map_inv, map_inv]; exact hm
  have hsqR : ∀ g : Q, g ^ 2 ∈ R := by
    intro g; obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_inv_of_rational h.rat g); have h1 := hcommR c g
    rw [hc] at h1; have e : g ^ 2 = (g⁻¹ * g⁻¹)⁻¹ := by group
    rw [e]; exact R.inv_mem h1
  have hexp : ∀ r ∈ R, r ^ 3 = 1 := by
    intro r hr; obtain ⟨k, hk⟩ := hR3 r hr; have hdk := orderOf_dvd_of_pow_eq_one hk
    obtain ⟨g, hg⟩ := isConj_iff.mp (h.rat r 4
      (Nat.Coprime.coprime_dvd_right hdk (Nat.Coprime.pow_right k (by decide))))
    have e1 : g ^ 2 * r * (g ^ 2)⁻¹ = r ^ 16 := by
      calc g ^ 2 * r * (g ^ 2)⁻¹ = g * (g * r * g⁻¹) * g⁻¹ := by
            rw [pow_two]; group
        _ = (g * r * g⁻¹) ^ 4 := by rw [hg, <- conj_pow, hg]
        _ = r ^ 16 := by rw [hg, <- pow_mul]
    have e2 : g ^ 2 * r * (g ^ 2)⁻¹ = r := mul_inv_eq_iff_eq_mul.mpr (hab _ (hsqR g) r hr)
    have h15 : r ^ 15 = 1 := by
      have e : r ^ 15 * r = 1 * r := by
        rw [<- pow_succ, one_mul, <- e1, e2]
      exact mul_right_cancel e
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdk
    have hd15 := orderOf_dvd_of_pow_eq_one h15; rw [hj] at hd15
    have hj1 : j ≤ 1 := by
      by_contra hcon; have h9 : 3 ^ 2 ∣ 15 := (pow_dvd_pow 3 (by omega : 2 ≤ j)).trans hd15
      omega
    apply orderOf_dvd_iff_pow_eq_one.mp; rw [hj]; exact pow_dvd_pow 3 hj1
  exact ⟨hRn, hRne, hcent, hinv, hab, hexp, hsqR, hcommR, ⟨N, hN4, hNmem⟩, hz2, hznot⟩
theorem mem_or_inv_mul_mem_of_index_le_four {G : Type*} [Group G] [Finite G] (N : Subgroup G)
    (hN : N.index ≤ 4) (a b c d : G) :
    a ∈ N ∨ b ∈ N ∨ c ∈ N ∨ d ∈ N ∨ a⁻¹ * b ∈ N ∨ a⁻¹ * c ∈ N ∨ a⁻¹ * d ∈ N ∨ b⁻¹ * c ∈ N ∨
      b⁻¹ * d ∈ N ∨ c⁻¹ * d ∈ N := by
  obtain ⟨i, j, hij, h⟩ := exists_lt_inv_mul_mem_of_index_le_four N hN ![1, a, b, c, d]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (simp at h
       simp [h])
theorem exists_subgroup_inverted {Q : Type*} [Group Q] (R : Subgroup Q)
    (hab : ∀ r ∈ R, ∀ s ∈ R, r * s = s * r) (g : Q) :
    ∃ I : Subgroup Q, ∀ r : Q, r ∈ I ↔ r ∈ R ∧ g * r * g⁻¹ = r⁻¹ := by
  refine ⟨{ carrier := {r | r ∈ R ∧ g * r * g⁻¹ = r⁻¹}
            one_mem' := ⟨R.one_mem, by group⟩
            mul_mem' := ?_
            inv_mem' := ?_ }, fun r => Iff.rfl⟩
  · rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨R.mul_mem ha hb, ?_⟩
    have e : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
    rw [e, ha', hb', <- mul_inv_rev, hab b hb a ha]
  · rintro a ⟨ha, ha'⟩
    refine ⟨R.inv_mem ha, ?_⟩; have e : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
    rw [e, ha']
theorem exists_subgroup_fixed {Q : Type*} [Group Q] (R : Subgroup Q) (g : Q) :
    ∃ C : Subgroup Q, ∀ r : Q, r ∈ C ↔ r ∈ R ∧ g * r * g⁻¹ = r := by
  refine ⟨{ carrier := {r | r ∈ R ∧ g * r * g⁻¹ = r}
            one_mem' := ⟨R.one_mem, by group⟩
            mul_mem' := ?_
            inv_mem' := ?_ }, fun r => Iff.rfl⟩
  · rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨R.mul_mem ha hb, ?_⟩
    have e : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
    rw [e, ha', hb']
  · rintro a ⟨ha, ha'⟩
    refine ⟨R.inv_mem ha, ?_⟩; have e : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
    rw [e, ha']
theorem QStr.z_mul_z {Q : Type*} [Group Q] {z : Q} {R : Subgroup Q} (hs : QStr Q z R) :
  z * z = 1 := by
 rw [<- pow_two]; exact hs.zsq
theorem QStr.z_inv {Q : Type*} [Group Q] {z : Q} {R : Subgroup Q} (hs : QStr Q z R) : z⁻¹ = z :=
 inv_eq_of_mul_eq_one_left hs.z_mul_z
theorem QStr.mem_of_fixes {Q : Type*} [Group Q] {z : Q} {R : Subgroup Q} (hs : QStr Q z R) {g : Q}
  (hg : ∀ r ∈ R, g * r * g⁻¹ = r) : g ∈ R := by
 apply hs.cent; rw [Subgroup.mem_centralizer_iff]; intro r hr
 exact (mul_inv_eq_iff_eq_mul.mp (hg r hr)).symm
theorem QStr.mul_mem_of_inverts {Q : Type*} [Group Q] {z : Q} {R : Subgroup Q} (hs : QStr Q z R)
  {g : Q} (hg : ∀ r ∈ R, g * r * g⁻¹ = r⁻¹) : g * z ∈ R := by
 apply hs.mem_of_fixes; intro r hr
 have e : g * z * r * (g * z)⁻¹ = g * (z * r * z⁻¹) * g⁻¹ := by group
 have e2 : g * r⁻¹ * g⁻¹ = (g * r * g⁻¹)⁻¹ := by group
 rw [e, hs.inv r hr, e2, hg r hr, inv_inv]
theorem QStr.eq_one_of_inverted {Q : Type*} [Group Q] {z : Q} {R : Subgroup Q} (hs : QStr Q z R)
  {g r : Q} (hg : g ∈ R) (hr : r ∈ R) (h : g * r * g⁻¹ = r⁻¹) : r = 1 := by
 apply eq_one_of_eq_inv_of_pow_three (hs.exp r hr); rw [<- h]
 exact (mul_inv_eq_iff_eq_mul.mpr (hs.comm g hg r hr)).symm
theorem QStr.conj_eq_of_mem {Q : Type*} [Group Q] {z : Q} {R : Subgroup Q} (hs : QStr Q z R)
  {g g' r : Q} (hr : r ∈ R) (h : g⁻¹ * g' ∈ R) : g' * r * g'⁻¹ = g * r * g⁻¹ := by
 have e : g' * r * g'⁻¹ = g * ((g⁻¹ * g') * r * (g⁻¹ * g')⁻¹) * g⁻¹ := by group
 rw [e, mul_inv_eq_iff_eq_mul.mpr (hs.comm _ h r hr)]
theorem QStr.conj_eq_inv_of_mem {Q : Type*} [Group Q] {z : Q} {R : Subgroup Q} (hs : QStr Q z R)
  {g g' r : Q} (hr : r ∈ R) (h : z * (g⁻¹ * g') ∈ R) : g' * r * g'⁻¹ = (g * r * g⁻¹)⁻¹ := by
 have e : g' * r * g'⁻¹ =
   g * (z⁻¹ * ((z * (g⁻¹ * g')) * r * (z * (g⁻¹ * g'))⁻¹) * z⁻¹⁻¹) * g⁻¹ := by group
 have e2 : g * r⁻¹ * g⁻¹ = (g * r * g⁻¹)⁻¹ := by group
 have hi := hs.inv r hr; rw [hs.z_inv] at hi
 rw [e, mul_inv_eq_iff_eq_mul.mpr (hs.comm _ h r hr), hs.z_inv, hs.z_inv, hi, e2]
theorem QStr.exists_not_inverted {Q : Type*} [Group Q] [Finite Q] {z : Q} {R : Subgroup Q}
  (hs : QStr Q z R) (Q₁ : Subgroup Q) (hR : R ≤ Q₁) (hz : z ∉ Q₁) :
  ∃ r ∈ R, ∀ g ∈ Q₁, g * r * g⁻¹ ≠ r⁻¹ := by
 by_contra hcon
 push Not at hcon
 choose I hI using fun g => exists_subgroup_inverted R hs.comm g
 obtain ⟨N, hN4, hNmem⟩ := hs.idx
 have hprop : ∀ g ∈ Q₁, ¬ R ≤ I g := by
  intro g hg hle
  have h1 : g * z ∈ R := hs.mul_mem_of_inverts (fun r hr => ((hI g r).mp (hle hr)).2)
  exact hz ((Q₁.mul_mem_cancel_left hg).mp (hR h1))
 have hsq : ∀ b ∈ R, ∀ K : Subgroup Q, b ^ 2 ∈ K -> b ∈ K := fun b hb K h =>
  mem_of_sq_mem_of_pow_three (k := 1) (by rw [pow_one]; exact hs.exp b hb) K h
 obtain ⟨r₁, hr₁, hr₁n⟩ : ∃ r ∈ R, r ≠ 1 := by
  by_contra hc
  push Not at hc
  exact hs.ne_bot ((Subgroup.eq_bot_iff_forall R).mpr hc)
 obtain ⟨h₁, hh₁, e₁⟩ := hcon r₁ hr₁
 obtain ⟨r₂, hr₂, hr₂1⟩ := SetLike.not_le_iff_exists.mp (hprop h₁ hh₁)
 obtain ⟨h₂, hh₂, e₂⟩ := hcon r₂ hr₂
 obtain ⟨r₃, hr₃, hr₃1, hr₃2⟩ := exists_mem_not_mem_of_not_le_two (hprop h₁ hh₁) (hprop h₂ hh₂)
 obtain ⟨h₃, hh₃, e₃⟩ := hcon r₃ hr₃
 obtain ⟨r₄, hr₄, hr₄1, hr₄2, hr₄3⟩ :=
  exists_mem_not_mem_of_not_le_three hsq (hprop h₁ hh₁) (hprop h₂ hh₂) (hprop h₃ hh₃)
 obtain ⟨h₄, hh₄, e₄⟩ := hcon r₄ hr₄
 have hne : ∀ r : Q, r ∉ I h₁ -> r ≠ 1 := fun r hr e => hr (e ▸ (I h₁).one_mem)
 have hNR : ∀ g ∈ Q₁, g ∈ N -> g ∈ R := by
  intro g hg hgN; rcases (hNmem g).mp hgN with h | h
  ·exact h
  ·exact absurd ((Q₁.mul_mem_cancel_right hg).mp (hR h)) hz
 have caseA : ∀ g ∈ Q₁, ∀ r ∈ R, g * r * g⁻¹ = r⁻¹ -> r ≠ 1 -> g ∈ N -> False :=
  fun g hg r hr e hr1 hgN => hr1 (hs.eq_one_of_inverted (hNR g hg hgN) hr e)
 have caseB : ∀ g ∈ Q₁, ∀ g' ∈ Q₁, ∀ r ∈ R, g' * r * g'⁻¹ = r⁻¹ -> r ∉ I g -> g⁻¹ * g' ∈ N →
   False := by
  intro g hg g' hg' r hr e hnr hN; have h1 := hNR _ (Q₁.mul_mem (Q₁.inv_mem hg) hg') hN
  exact hnr ((hI g r).mpr ⟨hr, (hs.conj_eq_of_mem hr h1).symm.trans e⟩)
 rcases mem_or_inv_mul_mem_of_index_le_four N hN4 h₁ h₂ h₃ h₄ with
  h | h | h | h | h | h | h | h | h | h
 ·exact caseA h₁ hh₁ r₁ hr₁ e₁ hr₁n h
 ·exact caseA h₂ hh₂ r₂ hr₂ e₂ (hne r₂ hr₂1) h
 ·exact caseA h₃ hh₃ r₃ hr₃ e₃ (hne r₃ hr₃1) h
 ·exact caseA h₄ hh₄ r₄ hr₄ e₄ (hne r₄ hr₄1) h
 ·exact caseB h₁ hh₁ h₂ hh₂ r₂ hr₂ e₂ hr₂1 h
 ·exact caseB h₁ hh₁ h₃ hh₃ r₃ hr₃ e₃ hr₃1 h
 ·exact caseB h₁ hh₁ h₄ hh₄ r₄ hr₄ e₄ hr₄1 h
 ·exact caseB h₂ hh₂ h₃ hh₃ r₃ hr₃ e₃ hr₃2 h
 ·exact caseB h₂ hh₂ h₄ hh₄ r₄ hr₄ e₄ hr₄2 h
 ·exact caseB h₃ hh₃ h₄ hh₄ r₄ hr₄ e₄ hr₄3 h
theorem fixes_or_inverts_all_of_cover_of_comm {A : Type*} [Group A]
  (hc : ∀ a b : A, a * b = b * a) (h3 : ∀ r : A, r ^ 3 = 1)
  (α β : A →* A) (hα : ∀ r, α (α r) = r) (hαβ : ∀ r, α (β r) = β (α r))
  (hcov : ∀ r, α r = r ∨ α r = r⁻¹ ∨ β r = r ∨ β r = r⁻¹) :
  (∀ r, α r = r) ∨ (∀ r, α r = r⁻¹) ∨ (∀ r, β r = r) ∨ (∀ r, β r = r⁻¹) := by
 let : CommGroup A := { (inferInstance : Group A) with mul_comm := hc }
 exact fixes_or_inverts_all_of_cover h3 α β hα hαβ hcov
theorem inv_mul_mem_of_three_outside {G : Type*} [Group G] [Finite G] (N Q₁ : Subgroup G)
  (hN : N.index ≤ 4) (hle : N ≤ Q₁) (hidx : ∀ g k : G, g ∉ Q₁ -> k ∉ Q₁ -> g⁻¹ * k ∈ Q₁)
  {g₁ g₂ g : G} (h1 : g₁ ∉ Q₁) (h2 : g₂ ∉ Q₁) (h3 : g ∉ Q₁) :
  g₁⁻¹ * g₂ ∈ N ∨ g₁⁻¹ * g ∈ N ∨ g₂⁻¹ * g ∈ N := by
 have ha : g₁⁻¹ * g₂ ∈ Q₁ := hidx _ _ h1 h2; have hb : g₁⁻¹ * g ∈ Q₁ := hidx _ _ h1 h3
 rcases mem_or_inv_mul_mem_of_index_le_four N hN (g₁⁻¹ * g₂) (g₁⁻¹ * g) g₁ g₂ with
  h | h | h | h | h | h | h | h | h | h
 ·exact Or.inl h
 ·exact Or.inr (Or.inl h)
 ·exact absurd (hle h) h1
 ·exact absurd (hle h) h2
 ·right
  right; have e : (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * g) = g₂⁻¹ * g := by group
  rwa [e] at h
 ·exact absurd ((Q₁.mul_mem_cancel_left (Q₁.inv_mem ha)).mp (hle h)) h1
 ·exact absurd ((Q₁.mul_mem_cancel_left (Q₁.inv_mem ha)).mp (hle h)) h2
 ·exact absurd ((Q₁.mul_mem_cancel_left (Q₁.inv_mem hb)).mp (hle h)) h1
 ·exact absurd ((Q₁.mul_mem_cancel_left (Q₁.inv_mem hb)).mp (hle h)) h2
 ·exact Or.inl h
theorem QStr.exists_not_fixed {Q : Type*} [Group Q] [Finite Q] {z : Q} {R : Subgroup Q}
  (hs : QStr Q z R) (Q₁ : Subgroup Q) (hR : R ≤ Q₁) (hz : z ∈ Q₁)
  (hidx : ∀ g k : Q, g ∉ Q₁ -> k ∉ Q₁ -> g⁻¹ * k ∈ Q₁) :
  ∃ r ∈ R, ∀ g : Q, g ∉ Q₁ -> g * r * g⁻¹ ≠ r := by
 by_contra hcon
 push Not at hcon
 obtain ⟨N, hN4, hNmem⟩ := hs.idx; have hRn := hs.normal
 have hNle : N ≤ Q₁ := by
  intro g hg; rcases (hNmem g).mp hg with h | h
  ·exact hR h
  ·exact (Q₁.mul_mem_cancel_left hz).mp (hR h)
 have hnf : ∀ g : Q, g ∉ Q₁ -> ¬ ∀ r ∈ R, g * r * g⁻¹ = r :=
  fun g hg h => hg (hR (hs.mem_of_fixes h))
 have hni : ∀ g : Q, g ∉ Q₁ -> ¬ ∀ r ∈ R, g * r * g⁻¹ = r⁻¹ :=
  fun g hg h => hg ((Q₁.mul_mem_cancel_right hz).mp (hR (hs.mul_mem_of_inverts h)))
 obtain ⟨g₁, hg₁, -⟩ := hcon 1 R.one_mem
 choose C hC using fun g => exists_subgroup_fixed R g
 choose I hI using fun g => exists_subgroup_inverted R hs.comm g
 have hC1 : ¬ R ≤ C g₁ := fun hle => hnf g₁ hg₁ (fun r hr => ((hC g₁ r).mp (hle hr)).2)
 have hI1 : ¬ R ≤ I g₁ := fun hle => hni g₁ hg₁ (fun r hr => ((hI g₁ r).mp (hle hr)).2)
 obtain ⟨r₂, hr₂, hr₂C, hr₂I⟩ := exists_mem_not_mem_of_not_le_two hC1 hI1
 obtain ⟨g₂, hg₂, e₂⟩ := hcon r₂ hr₂
 have hT : ∀ g g' r : Q, r ∈ R -> g⁻¹ * g' ∈ N -> g' * r * g'⁻¹ = r →
   g * r * g⁻¹ = r ∨ g * r * g⁻¹ = r⁻¹ := by
  intro g g' r hr hN e; rcases (hNmem _).mp hN with h | h
  ·left
   rw [<- hs.conj_eq_of_mem hr h]; exact e
  ·right
   have e1 := hs.conj_eq_inv_of_mem hr h; rw [e] at e1; exact inv_eq_iff_eq_inv.mp e1.symm
 have hcov : ∀ r ∈ R, g₁ * r * g₁⁻¹ = r ∨ g₁ * r * g₁⁻¹ = r⁻¹ ∨ g₂ * r * g₂⁻¹ = r ∨
   g₂ * r * g₂⁻¹ = r⁻¹ := by
  intro r hr; obtain ⟨g, hg, e⟩ := hcon r hr
  rcases inv_mul_mem_of_three_outside N Q₁ hN4 hNle hidx hg₁ hg₂ hg with h | h | h
  ·exfalso
   rcases hT g₁ g₂ r₂ hr₂ h e₂ with h' | h'
   ·exact hr₂C ((hC g₁ r₂).mpr ⟨hr₂, h'⟩)
   ·exact hr₂I ((hI g₁ r₂).mpr ⟨hr₂, h'⟩)
  ·rcases hT g₁ g r hr h e with h' | h'
   ·exact Or.inl h'
   ·exact Or.inr (Or.inl h')
  ·rcases hT g₂ g r hr h e with h' | h'
   ·exact Or.inr (Or.inr (Or.inl h'))
   ·exact Or.inr (Or.inr (Or.inr h'))
 obtain ⟨α, hα⟩ : ∃ α : R →* R, ∀ r : R, (α r : Q) = g₁ * r * g₁⁻¹ :=
  ⟨(MulAut.conjNormal (H := R) g₁).toMonoidHom, fun r => MulAut.conjNormal_apply g₁ r⟩
 obtain ⟨β, hβ⟩ : ∃ β : R →* R, ∀ r : R, (β r : Q) = g₂ * r * g₂⁻¹ :=
  ⟨(MulAut.conjNormal (H := R) g₂).toMonoidHom, fun r => MulAut.conjNormal_apply g₂ r⟩
 have key := fixes_or_inverts_all_of_cover_of_comm (A := R)
  (fun a b => Subtype.ext (hs.comm a.1 a.2 b.1 b.2))
  (fun r => Subtype.ext (hs.exp r.1 r.2)) α β
  (fun r => by
   apply Subtype.ext; rw [hα, hα]
   have e : g₁ * (g₁ * (r : Q) * g₁⁻¹) * g₁⁻¹ = g₁ ^ 2 * (r : Q) * (g₁ ^ 2)⁻¹ := by
    rw [pow_two]; group
   rw [e]
   exact mul_inv_eq_iff_eq_mul.mpr (hs.comm _ (hs.sq g₁) _ r.2))
  (fun r => by
   apply Subtype.ext; rw [hα, hβ, hβ, hα]
   have hsR : g₂ * (g₁ * (r : Q) * g₁⁻¹) * g₂⁻¹ ∈ R :=
    hRn.conj_mem _ (hRn.conj_mem _ r.2 g₁) g₂
   have e : g₁ * (g₂ * (r : Q) * g₂⁻¹) * g₁⁻¹ = (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) *
     (g₂ * (g₁ * (r : Q) * g₁⁻¹) * g₂⁻¹) * (g₁ * g₂ * g₁⁻¹ * g₂⁻¹)⁻¹ := by group
   rw [e]
   exact mul_inv_eq_iff_eq_mul.mpr (hs.comm _ (hs.commutator g₁ g₂) _ hsR))
  (fun r => by
   rcases hcov r.1 r.2 with h | h | h | h
   ·exact Or.inl (Subtype.ext ((hα r).trans h))
   ·exact Or.inr (Or.inl (Subtype.ext ((hα r).trans h)))
   ·exact Or.inr (Or.inr (Or.inl (Subtype.ext ((hβ r).trans h))))
   ·exact Or.inr (Or.inr (Or.inr (Subtype.ext ((hβ r).trans h)))))
 rcases key with h | h | h | h
 ·exact hnf g₁ hg₁ (fun r hr => (hα ⟨r, hr⟩).symm.trans (congrArg Subtype.val (h ⟨r, hr⟩)))
 ·exact hni g₁ hg₁ (fun r hr => (hα ⟨r, hr⟩).symm.trans (congrArg Subtype.val (h ⟨r, hr⟩)))
 ·exact hnf g₂ hg₂ (fun r hr => (hβ ⟨r, hr⟩).symm.trans (congrArg Subtype.val (h ⟨r, hr⟩)))
 ·exact hni g₂ hg₂ (fun r hr => (hβ ⟨r, hr⟩).symm.trans (congrArg Subtype.val (h ⟨r, hr⟩)))
theorem GCfg.qStr_quotient {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {x : H}
  (h : GCfg H x) (N : Subgroup H) [N.Normal] (hN : (sSup {N₉ : Subgroup (H ⧸ N) | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup (H ⧸ N)) = ⊥)
  (hx2 : x ^ 2 ∈ N) (hx : x ∉ N) :
  QStr (H ⧸ N) (QuotientGroup.mk' N x) ((sSup {N₉ : Subgroup (H ⧸ N) | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup (H ⧸ N))) :=
 (h.quotient N).qStr hN (fun e => hx ((QuotientGroup.eq_one_iff x).mp e))
  (by rw [<- map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hx2)
theorem exists_lift_of_pow_three {H : Type*} [Group H] [Finite H] (O : Subgroup H) [O.Normal]
  (hO : IsPGroup 2 O) (H₁ : Subgroup H) (hOH₁ : O ≤ H₁) (hsq : ∀ g : H, g ^ 2 ∈ H₁) :
  (∀ g : H, QuotientGroup.mk' O g ∈ H₁.map (QuotientGroup.mk' O) ↔ g ∈ H₁) ∧
  ∀ r : H ⧸ O, r ^ 3 = 1 -> r ∈ H₁.map (QuotientGroup.mk' O) ∧
   ∃ u : H, QuotientGroup.mk' O u = r ∧ u ^ 3 = 1 ∧ u ∈ H₁ := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 refine ⟨fun g => ⟨fun hg => ?_, fun hg => Subgroup.mem_map_of_mem _ hg⟩, fun r hr => ?_⟩
 ·obtain ⟨k, hk, hkg⟩ := Subgroup.mem_map.mp hg
  have h1 : k⁻¹ * g ∈ O := QuotientGroup.eq.mp hkg
  exact (H₁.mul_mem_cancel_left (H₁.inv_mem hk)).mp (hOH₁ h1)
 ·obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hO
  have hexp : ∀ a ∈ O, a ^ Nat.card O = 1 := fun a ha =>
   congrArg Subtype.val (pow_card_eq_one' (G := O) (x := ⟨a, ha⟩))
  obtain ⟨u, hur, hu3⟩ := exists_lift_pow_eq_one O hexp r hr
   (by rw [hn]; exact Nat.Coprime.pow_right n (by decide))
  have huH₁ : u ∈ H₁ := by
   have e : u = (u ^ 2) ^ 2 := by
    rw [<- pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, hu3, one_mul]
   rw [e]; exact hsq _
  exact ⟨hur ▸ Subgroup.mem_map_of_mem _ huH₁, u, hur, hu3, huH₁⟩
theorem GCfg.commute_of_class_le_two {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {x : H}
  (h : GCfg H x) (hx2 : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) {e e' : H} {b : ℕ} (he : e ^ 2 ^ b = 1)
  (hO : ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * e = e * o)
  (hcl : ∀ g : H, g * e * g⁻¹ = e ∨ g * e * g⁻¹ = e') : x * e = e * x := by
 classical
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; by_contra hxe
 obtain ⟨O, hOdef⟩ : ∃ O : Subgroup H, O = (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := ⟨_, rfl⟩
 rw [<- hOdef] at hx2 hO; have hOn : O.Normal := hOdef ▸ normalPCore_normal 2
 have hOp : IsPGroup 2 O := hOdef ▸ normalPCore_isPGroup 2
 have hObot : (sSup {N₉ : Subgroup (H ⧸ O) | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup (H ⧸ O)) = ⊥ := by
  subst hOdef; exact normalPCore_quotient_eq_bot 2
 have hxO : x ∉ O := fun hx => hxe (hO x hx)
 have hs := h.qStr_quotient O hObot hx2 hxO
 have hxc : x * e * x⁻¹ = e' :=
  (hcl x).resolve_left (fun h' => hxe (mul_inv_eq_iff_eq_mul.mp h'))
 have hne : e' ≠ e := fun h' => hxe (mul_inv_eq_iff_eq_mul.mp (hxc.trans h'))
 have hsq : ∀ g : H, g ^ 2 * e = e * g ^ 2 := by
  intro g; rcases hcl g with h1 | h1
  ·exact (Commute.pow_left (show Commute g e from mul_inv_eq_iff_eq_mul.mp h1) 2).eq
  ·have e0 : g * e' * g⁻¹ = (g * x) * e * (g * x)⁻¹ := by
    rw [<- hxc]; group
   have h2 : g * e' * g⁻¹ = e := by
    rcases hcl (g * x) with h3 | h3
    ·rw [e0, h3]
    ·exfalso
     have e1 : g * e' * g⁻¹ = g * e * g⁻¹ := (e0.trans h3).trans h1.symm
     exact hne (mul_left_cancel (mul_right_cancel e1))
   apply mul_inv_eq_iff_eq_mul.mp; rw [sq_conj, h1, h2]
 obtain ⟨H₁, hH₁⟩ : ∃ H₁ : Subgroup H, H₁ = Subgroup.centralizer ({e} : Set H) := ⟨_, rfl⟩
 have hmemH₁ : ∀ g : H, g ∈ H₁ ↔ g * e = e * g := by
  intro g; rw [hH₁]; exact Subgroup.mem_centralizer_singleton_iff
 obtain ⟨hmap, hlift⟩ := exists_lift_of_pow_three O hOp H₁
  (fun o ho => (hmemH₁ o).mpr (hO o ho)) (fun g => (hmemH₁ _).mpr (hsq g))
 have hz : QuotientGroup.mk' O x ∉ H₁.map (QuotientGroup.mk' O) :=
  fun hx => hxe ((hmemH₁ x).mp ((hmap x).mp hx))
 obtain ⟨r, hr, hrn⟩ := hs.exists_not_inverted _ (fun r hr => (hlift r (hs.exp r hr)).1) hz
 obtain ⟨-, u, hur, hu3, huH₁⟩ := hlift r (hs.exp r hr)
 obtain ⟨g, hge, hgu⟩ := exists_commute_conj_inv_of_rational h.rat
  (show Commute u e from (hmemH₁ u).mp huH₁) (a := 1) (by rw [pow_one]; exact hu3) he
 refine hrn (QuotientGroup.mk' O g) ((hmap g).mpr ((hmemH₁ g).mpr hge)) ?_
 rw [<- hur, <- map_inv, <- map_mul, <- map_mul, hgu, map_inv]
theorem GCfg.false_of_orderOf_four_of_class {H : Type} [Group H] [Finite H] [Group.IsSolvable H]
  {x : H} (h : GCfg H x) (hx1 : x ≠ 1) (hx2 : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) {e : H}
  (he : orderOf e = 4) (hO : ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * e = e * o)
  (hcl : ∀ g : H, g * e * g⁻¹ = e ∨ g * e * g⁻¹ = e⁻¹) (hxe : x * e = e * x) : False := by
 classical
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨O, hOdef⟩ : ∃ O : Subgroup H, O = (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := ⟨_, rfl⟩
 rw [<- hOdef] at hx2 hO; have hOn : O.Normal := hOdef ▸ normalPCore_normal 2
 have hOp : IsPGroup 2 O := hOdef ▸ normalPCore_isPGroup 2
 have hObot : (sSup {N₉ : Subgroup (H ⧸ O) | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup (H ⧸ O)) = ⊥ := by
  subst hOdef; exact normalPCore_quotient_eq_bot 2
 have he4 : e ^ 4 = 1 := he ▸ pow_orderOf_eq_one e
 have he2 : e ^ 2 ≠ 1 := fun h' => by
  have hd := orderOf_dvd_of_pow_eq_one h'; rw [he] at hd; omega
 have hne : e⁻¹ ≠ e := fun h' => he2 (by
  rw [pow_two]; nth_rewrite 1 [<- h']
  exact inv_mul_cancel e)
 have he3 : e ^ 3 = e⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [<- pow_succ]; exact he4
 by_cases hxO : x ∈ O
 ·
  have hP := h.isPGroup_two hx1 O hOp hxO
  obtain ⟨g₀, hg₀⟩ := isConj_iff.mp (isConj_inv_of_rational h.rat e)
  have hg₀O : g₀ ∈ O := by
   rw [hOdef]
   exact le_normalPCore (N := ⊤) inferInstance (hP.to_subgroup ⊤) (Subgroup.mem_top g₀)
  exact hne (hg₀.symm.trans (mul_inv_eq_iff_eq_mul.mpr (hO g₀ hg₀O)))
 ·have hs := h.qStr_quotient O hObot hx2 hxO
  have hsq : ∀ g : H, g ^ 2 * e = e * g ^ 2 := by
   intro g; rcases hcl g with h1 | h1
   ·exact (Commute.pow_left (show Commute g e from mul_inv_eq_iff_eq_mul.mp h1) 2).eq
   ·apply mul_inv_eq_iff_eq_mul.mp
    have e1 : g * e⁻¹ * g⁻¹ = (g * e * g⁻¹)⁻¹ := by group
    rw [sq_conj, h1, e1, h1, inv_inv]
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : Subgroup H, H₁ = Subgroup.centralizer ({e} : Set H) := ⟨_, rfl⟩
  have hmemH₁ : ∀ g : H, g ∈ H₁ ↔ g * e = e * g := by
   intro g; rw [hH₁]; exact Subgroup.mem_centralizer_singleton_iff
  obtain ⟨hmap, hlift⟩ := exists_lift_of_pow_three O hOp H₁
   (fun o ho => (hmemH₁ o).mpr (hO o ho)) (fun g => (hmemH₁ _).mpr (hsq g))
  have hout : ∀ g : H, g ∉ H₁ -> g * e * g⁻¹ = e⁻¹ := fun g hg =>
   (hcl g).resolve_left (fun h' => hg ((hmemH₁ g).mpr (mul_inv_eq_iff_eq_mul.mp h')))
  have hidx : ∀ q k : H ⧸ O, q ∉ H₁.map (QuotientGroup.mk' O) →
    k ∉ H₁.map (QuotientGroup.mk' O) -> q⁻¹ * k ∈ H₁.map (QuotientGroup.mk' O) := by
   intro q k hq hk; obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective O q
   obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective O k
   have ha := hout a (fun h' => hq ((hmap a).mpr h'))
   have hc := hout c (fun h' => hk ((hmap c).mpr h'))
   rw [<- map_inv, <- map_mul]; apply (hmap _).mpr; apply (hmemH₁ _).mpr
   apply mul_inv_eq_iff_eq_mul.mp
   calc a⁻¹ * c * e * (a⁻¹ * c)⁻¹ = a⁻¹ * (c * e * c⁻¹) * a := by group
    _ = a⁻¹ * (a * e * a⁻¹) * a := by rw [hc, ha]
    _ = e := by group
  obtain ⟨r, hr, hrn⟩ := hs.exists_not_fixed _ (fun r hr => (hlift r (hs.exp r hr)).1)
   ((hmap x).mpr ((hmemH₁ x).mpr hxe)) hidx
  obtain ⟨-, u, hur, hu3, huH₁⟩ := hlift r (hs.exp r hr)
  obtain ⟨g, hgu, hge⟩ := exists_commute_conj_pow_of_rational h.rat
   (show Commute u e from (hmemH₁ u).mp huH₁) (a := 1) (b := 2) (by rw [pow_one]; exact hu3)
   he4 (k := 3) ⟨1, rfl⟩
  have hgH₁ : g ∉ H₁ := by
   intro hg; rw [mul_inv_eq_iff_eq_mul.mpr ((hmemH₁ g).mp hg), he3] at hge; exact hne hge.symm
  refine hrn (QuotientGroup.mk' O g) (fun h' => hgH₁ ((hmap g).mp h')) ?_
  rw [<- hur, <- map_inv, <- map_mul, <- map_mul, mul_inv_eq_iff_eq_mul.mpr hgu]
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
def Dbl (H : Type) [Group H] (t : H) : Prop :=
 ∀ N : Subgroup H, N.Normal -> IsPGroup 2 N -> t ∈ N -> ∀ e₁ e₂ : H, e₁ ∈ N -> e₂ ∈ N →
  e₁ ^ 2 = 1 -> e₂ ^ 2 = 1 -> e₁ * e₂ = e₂ * e₁ -> e₁ ≠ t →
  ∃ (F : Subgroup H) (g : H), F ≤ N ∧ t ∉ F ∧ e₁ ∈ F ∧ (e₂ ∈ F ∨ e₂ * t ∈ F) ∧
   (∃ k : ℕ, g ^ 2 ^ k = 1) ∧ (∀ f ∈ F, g * f * g⁻¹ ∈ F) ∧ g ^ 2 ∉ F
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
theorem O8Cfg.normal_four_of_isPGroup [Finite H] (hc : O8Cfg H x a) (hP : IsPGroup 2 H) (g : H) :
  g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * x ^ 4 := by
 rcases (normal_four_of_isPGroup_two hP hc.ord hc.centralizer_eq hc.sq hc.conj g).2 with h | h
 ·exact absurd (conj_eq_of_central hc.central h) hc.a_ne_t
 ·exact h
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

-- ===== M4 =====

section M4
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end M4

-- ===== Three =====

section Three
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end Three

-- ===== M4Three =====

section GroupLemmas
end GroupLemmas

section M4Three
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end M4Three

section Tools3
theorem eq_one_of_pow_two_pow_of_pow_three_pow {G : Type*} [Group G] {c : G} {m k : ℕ}
  (h2 : c ^ 2 ^ m = 1) (h3 : c ^ 3 ^ k = 1) : c = 1 := by
 have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h3)
 have hcop : Nat.gcd (2 ^ m) (3 ^ k) = 1 :=
  Nat.Coprime.pow m k (by decide : Nat.Coprime 2 3)
 rw [hcop] at hd; exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
theorem eq_one_of_conj_eq_mul_of_pow_three {G : Type*} [Group G] {u d c : G} (hu : u ^ 3 = 1)
  (h : u * d * u⁻¹ = d * c) (hc : u * c = c * u) {k : ℕ} (hck : c ^ 2 ^ k = 1) : c = 1 := by
 have hc' : u * c * u⁻¹ = c := by rw [hc, mul_inv_cancel_right]
 have h1 : u * (u * (u * d * u⁻¹) * u⁻¹) * u⁻¹ = d * c ^ 3 := by
  have e1 : u * (d * c) * u⁻¹ = (u * d * u⁻¹) * (u * c * u⁻¹) := by group
  have e2 : u * (d * c * c) * u⁻¹ = (u * d * u⁻¹) * (u * c * u⁻¹) * (u * c * u⁻¹) := by group
  rw [h, e1, h, hc', e2, h, hc', pow_succ, pow_two]; simp only [mul_assoc]
 have h2 : u * (u * (u * d * u⁻¹) * u⁻¹) * u⁻¹ = d := by
  have e : u * (u * (u * d * u⁻¹) * u⁻¹) * u⁻¹ = u ^ 3 * d * (u ^ 3)⁻¹ := by
   rw [pow_succ, pow_two]; group
  rw [e, hu, one_mul, inv_one, mul_one]
 have h3 : c ^ 3 ^ 1 = 1 := by
  rw [pow_one]; exact mul_eq_left.mp (h1.symm.trans h2)
 exact eq_one_of_pow_two_pow_of_pow_three_pow hck h3
theorem eq_top_of_sylow_two_le_of_three_mem {H : Type*} [Group H] [Finite H]
  (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card H -> p = 2 ∨ p = 3) (C : Subgroup H)
  (P : Sylow 2 H) (hP : (P : Subgroup H) ≤ C)
  (hT : ∀ w : H, (∃ k : ℕ, w ^ 3 ^ k = 1) -> w ∈ C) : C = ⊤ := by
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 obtain ⟨Y⟩ : Nonempty (Sylow 3 H) := inferInstance
 have hY : (Y : Subgroup H) ≤ C := by
  intro y hy; obtain ⟨k, hk⟩ := Y.isPGroup' ⟨y, hy⟩
  exact hT y ⟨k, by simpa using congrArg Subtype.val hk⟩
 rw [<- Subgroup.index_eq_one]; by_contra hne; obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
 rcases hprimes q hq (hqd.trans C.index_dvd_card) with e | e
 ·rw [e] at hqd
  exact P.not_dvd_index (hqd.trans (Subgroup.index_dvd_of_le hP))
 ·rw [e] at hqd
  exact Y.not_dvd_index (hqd.trans (Subgroup.index_dvd_of_le hY))
theorem GCfg.three_elements {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {x : H}
  (h : GCfg H x) (hx2 : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hx : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) :
  (∀ w : H, (∃ k : ℕ, w ^ 3 ^ k = 1) -> w ^ 3 = 1) ∧
  (∀ u : H, u ^ 3 = 1 -> x * u * x⁻¹ * u ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) ∧
  (∀ u u' : H, u ^ 3 = 1 -> u' ^ 3 = 1 -> u * u' * u⁻¹ * u'⁻¹ ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) ∧
  (∀ g : H, ∃ u : H, u ^ 3 = 1 ∧ u⁻¹ * (g * x * g⁻¹ * x⁻¹) ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) := by
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 haveI hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have hO2 : IsPGroup 2 ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) := normalPCore_isPGroup 2
 have hQ := GCfg.qStr_quotient h ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (normalPCore_quotient_eq_bot 2) hx2 hx
 have hmk : ∀ g : H, QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) g = 1 -> g ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
  fun g e => (QuotientGroup.eq_one_iff g).mp e
 have hR : ∀ w : H, (∃ k : ℕ, w ^ 3 ^ k = 1) →
   QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) w ∈ (sSup {N₉ : Subgroup (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))) := by
  rintro w ⟨k, hk⟩; refine mem_of_sq_mem_of_pow_three (k := k) ?_ _ (QStr.sq hQ _)
  rw [<- map_pow, hk, map_one]
 have h1 : ∀ w : H, (∃ k : ℕ, w ^ 3 ^ k = 1) -> w ^ 3 = 1 := by
  rintro w ⟨k, hk⟩
  have e1 : QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (w ^ 3) = 1 := by
   rw [map_pow]; exact QStr.exp hQ _ (hR w ⟨k, hk⟩)
  obtain ⟨m, hm⟩ := hO2 ⟨w ^ 3, hmk _ e1⟩
  have hm' : (w ^ 3) ^ 2 ^ m = 1 := by simpa using congrArg Subtype.val hm
  have h3 : (w ^ 3) ^ 3 ^ k = 1 := by rw [<- pow_mul, mul_comm, pow_mul, hk, one_pow]
  exact eq_one_of_pow_two_pow_of_pow_three_pow hm' h3
 refine ⟨h1, ?_, ?_, ?_⟩
 ·intro u hu
  apply hmk; have e := QStr.inv hQ _ (hR u ⟨1, by rw [pow_one]; exact hu⟩)
  rw [map_mul, map_mul, map_mul, map_inv, e, inv_mul_cancel]
 ·intro u u' hu hu'
  apply hmk
  have e := QStr.comm hQ _ (hR u ⟨1, by rw [pow_one]; exact hu⟩) _
   (hR u' ⟨1, by rw [pow_one]; exact hu'⟩)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, e, mul_inv_cancel_right, mul_inv_cancel]
 ·intro g
  have hc := QStr.commutator hQ (QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) g)
   (QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) x)
  have h3 := QStr.exp hQ _ hc
  obtain ⟨-, hlift⟩ := exists_lift_of_pow_three ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) hO2 ⊤ le_top
   (fun _ => Subgroup.mem_top _)
  obtain ⟨-, u, hu, hu3, -⟩ := hlift _ h3; refine ⟨u, hu3, hmk _ ?_⟩
  rw [map_mul, map_inv, hu, map_mul, map_mul, map_mul, map_inv, map_inv, inv_mul_cancel]
end Tools3

-- ===== O8c =====

section O8c
theorem inv_mul_mem_of_card_le_two_mul {G : Type*} [Group G] [Finite G] {M B : Subgroup G}
  (hMB : M ≤ B) (hcard : Nat.card B ≤ 2 * Nat.card M) {b b' : G} (hb : b ∈ B) (hb' : b' ∈ B)
  (hbM : b ∉ M) (hb'M : b' ∉ M) : b⁻¹ * b' ∈ M := by
 have h1 := (M.subgroupOf B).card_mul_index
 rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMB).toEquiv] at h1
 have hpos : 0 < Nat.card M := Nat.card_pos
 have hne1 : (M.subgroupOf B).index ≠ 1 := fun e =>
  hbM (Subgroup.subgroupOf_eq_top.mp (Subgroup.index_eq_one.mp e) hb)
 have hne0 : (M.subgroupOf B).index ≠ 0 := Subgroup.index_ne_zero_of_finite
 have hle : (M.subgroupOf B).index ≤ 2 := by
  refine Nat.le_of_mul_le_mul_left ?_ hpos; rw [h1, mul_comm]; exact hcard
 have hidx : (M.subgroupOf B).index = 2 := by omega
 have h2 := Subgroup.mul_mem_iff_of_index_two hidx (a := (⟨b⁻¹, B.inv_mem hb⟩ : B))
  (b := (⟨b', hb'⟩ : B))
 exact Subgroup.mem_subgroupOf.mp (h2.mpr ⟨fun h => absurd (M.inv_mem_iff.mp
  (Subgroup.mem_subgroupOf.mp h)) hbM, fun h => absurd (Subgroup.mem_subgroupOf.mp h) hb'M⟩)
theorem conj_mul_of_central {G : Type*} [Group G] {t : G} (ht : ∀ g : G, g * t = t * g)
  (g m : G) : g * (m * t) * g⁻¹ = g * m * g⁻¹ * t := by
 calc g * (m * t) * g⁻¹ = g * m * (t * g⁻¹) := by group
  _ = g * m * (g⁻¹ * t) := by rw [<- ht g⁻¹]
  _ = g * m * g⁻¹ * t := by group
theorem conj_mul_mul {G : Type*} [Group G] (c p q : G) :
  c * (p * q) * c⁻¹ = c * p * c⁻¹ * (c * q * c⁻¹) := by group
theorem eq_one_or_eq_of_mem_zpowers_of_sq {G : Type*} [Group G] {t w : G} (ht : t * t = 1)
  (hw : w ∈ Subgroup.zpowers t) : w = 1 ∨ w = t := by
 obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
 have h2 : t ^ (2 : ℤ) = 1 := by
  rw [zpow_ofNat, pow_two]; exact ht
 rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
 ·left
  rw [zpow_mul, h2, one_zpow]
 ·right
  rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
theorem mul_comm_of_sq_eq_one {G : Type*} [Group G] {b c : G} (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
  (hbc : (b * c) ^ 2 = 1) : b * c = c * b := by
 have h1 : b * c * (b * c) = 1 := by rw [<- pow_two]; exact hbc
 have hb' : b * b = 1 := by rw [<- pow_two]; exact hb
 have hc' : c * c = 1 := by rw [<- pow_two]; exact hc
 calc b * c = b * c * (b * b) := by rw [hb', mul_one]
  _ = b * c * (b * c) * (c * b) := by
   simp only [mul_assoc]; rw [<- mul_assoc c c, hc', one_mul]
  _ = c * b := by rw [h1, one_mul]
theorem mem_eight_cases {G : Type*} [Group G] [Finite G] {B : Subgroup G} (hB : Nat.card B = 8)
    (hB2 : ∀ b ∈ B, b ^ 2 = 1) {t e f : G} (ht : t ∈ B) (he : e ∈ B) (hf : f ∈ B) (ht1 : t ≠ 1)
    (he1 : e ≠ 1) (het : e ≠ t) (hf1 : f ≠ 1) (hft : f ≠ t) (hfe : f ≠ e) (hfte : f ≠ t * e)
    {b : G} (hb : b ∈ B) :
    b = 1 ∨ b = t ∨ b = e ∨ b = t * e ∨ b = f ∨ b = t * f ∨ b = e * f ∨ b = t * (e * f) := by
  have hcomm : ∀ {p q : G}, p ∈ B -> q ∈ B -> p * q = q * p := fun hp hq =>
    mul_comm_of_sq_eq_one (hB2 _ hp) (hB2 _ hq) (hB2 _ (B.mul_mem hp hq))
  have htt : t * t = 1 := by rw [<- pow_two]; exact hB2 t ht
  have hee : e * e = 1 := by rw [<- pow_two]; exact hB2 e he
  have hff : f * f = 1 := by rw [<- pow_two]; exact hB2 f hf
  have htt' : ∀ z : G, t * (t * z) = z := fun z => by rw [<- mul_assoc, htt, one_mul]
  have hee' : ∀ z : G, e * (e * z) = z := fun z => by rw [<- mul_assoc, hee, one_mul]
  have het' : e * t = t * e := hcomm he ht
  have het'' : ∀ z : G, e * (t * z) = t * (e * z) := fun z => by
    rw [<- mul_assoc, het', mul_assoc]
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_left htt
  have hei : e⁻¹ = e := inv_eq_of_mul_eq_one_left hee
  obtain ⟨M, hM⟩ : ∃ M : Subgroup G, ∀ m : G, m ∈ M ↔ m = 1 ∨ m = t ∨ m = e ∨ m = t * e :=
    ⟨{ carrier := {m | m = 1 ∨ m = t ∨ m = e ∨ m = t * e}
       one_mem' := Or.inl rfl
       mul_mem' := by
         rintro m m' (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
           simp only [Set.mem_ofPred_eq, mul_assoc, mul_one, one_mul, htt, hee, htt', hee', het',
             het'', true_or, or_true]
       inv_mem' := by
         rintro m (rfl | rfl | rfl | rfl) <;>
           simp only [Set.mem_ofPred_eq, inv_one, mul_inv_rev, hti, hei, het', true_or, or_true] },
      fun m => Iff.rfl⟩
  have hMB : M ≤ B := by
    intro m hm; rcases (hM m).mp hm with rfl | rfl | rfl | rfl
    · exact B.one_mem
    · exact ht
    · exact he
    · exact B.mul_mem ht he
  have htM : Subgroup.zpowers t ≤ M := Subgroup.zpowers_le.mpr ((hM t).mpr (Or.inr (Or.inl rfl)))
  have hct : Nat.card (Subgroup.zpowers t) = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (hB2 t ht) ht1
  have hd1 := Subgroup.card_dvd_of_le htM; have hd2 := Subgroup.card_dvd_of_le hMB; rw [hct] at hd1
  rw [hB] at hd2
  have hfM : f ∉ M := fun h => by
    rcases (hM f).mp h with h | h | h | h
    exacts [hf1 h, hft h, hfe h, hfte h]
  have hn8 : Nat.card M ≠ 8 := fun h =>
    hfM (Subgroup.eq_of_le_of_card_ge hMB (by rw [h, hB]) ▸ hf)
  have hn2 : Nat.card M ≠ 2 := fun h => by
    have heq := Subgroup.eq_of_le_of_card_ge htM (by rw [h, hct])
    have hez : e ∈ Subgroup.zpowers t := heq ▸ (hM e).mpr (Or.inr (Or.inr (Or.inl rfl)))
    rcases eq_one_or_eq_of_mem_zpowers_of_sq htt hez with h | h
    exacts [he1 h, het h]
  have hc4 : Nat.card M = 4 := by
    have hle := Nat.le_of_dvd (by norm_num) hd2
    obtain ⟨j, hj⟩ := hd1; obtain ⟨i, hi⟩ := hd2; have hpos : 0 < Nat.card M := Nat.card_pos
    interval_cases hM' : Nat.card M <;> omega
  by_cases hbM : b ∈ M
  · rcases (hM b).mp hbM with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have h1 := inv_mul_mem_of_card_le_two_mul hMB (by rw [hB, hc4]) hb hf hbM hfM
    have hbf : ∀ m : G, b⁻¹ * f = m -> b = f * m⁻¹ := fun m h => by
      rw [<- h]; group
    have hft' : f * t = t * f := hcomm hf ht; have hfe' : f * e = e * f := hcomm hf he
    rcases (hM _).mp h1 with h | h | h | h
    · right; right; right; right; left
      rw [hbf _ h, inv_one, mul_one]
    · right; right; right; right; right; left
      rw [hbf _ h, hti, hft']
    · right; right; right; right; right; right; left
      rw [hbf _ h, hei, hfe']
    · right; right; right; right; right; right; right
      rw [hbf _ h, mul_inv_rev, hti, hei, <- mul_assoc, hfe', mul_assoc, hft', <- mul_assoc, het',
        mul_assoc]
structure N8 (H : Type) [Group H] (x a : H) (B : Subgroup H) : Prop where
 cfg : O8Cfg H x a
 sqO : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)
 xO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)
 normal : B.Normal
 card : Nat.card B = 8
 sq : ∀ b ∈ B, b ^ 2 = 1
 t_mem : x ^ 4 ∈ B
variable {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {x a : H} {B : Subgroup H}

theorem N8.comm (h : N8 H x a B) {p q : H} (hp : p ∈ B) (hq : q ∈ B) : p * q = q * p :=
 mul_comm_of_sq_eq_one (h.sq _ hp) (h.sq _ hq) (h.sq _ (B.mul_mem hp hq))
theorem N8.conj_mem (h : N8 H x a B) (g : H) {b : H} (hb : b ∈ B) : g * b * g⁻¹ ∈ B :=
 h.normal.conj_mem b hb g
theorem N8.le_centralizer (h : N8 H x a B) : B ≤ Subgroup.centralizer (B : Set H) :=
 fun _ hb => Subgroup.mem_centralizer_iff.mpr fun _ hc => h.comm hc hb
theorem N8.eq_one_of_pow_three (h : N8 H x a B) {u : H} (hu : u ^ 3 = 1)
  (huB : ∀ b ∈ B, u * b = b * u) : u = 1 := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have hO2 : IsPGroup 2 ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) := normalPCore_isPGroup 2
 have hBn := h.normal
 have hKn : (Subgroup.centralizer (B : Set H)).Normal := normal_centralizer_of_normal B
 have hBO : B ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
  le_normalPCore h.normal (IsPGroup.of_card (n := 3) (by rw [h.card]; norm_num))
 obtain ⟨D, hD⟩ : ∃ D : Subgroup H, D = Subgroup.centralizer (B : Set H) ⊓ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
  ⟨_, rfl⟩
 have hDc : ∀ d ∈ D, ∀ b ∈ B, d * b = b * d := fun d hd b hb =>
  (Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp (hD ▸ hd)).1 b hb).symm
 have hDO : D ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := hD ▸ inf_le_right
 have hDn : ∀ (g : H), ∀ d ∈ D, g * d * g⁻¹ ∈ D := fun g d hd => by
  rw [hD] at hd ⊢
  exact ⟨hKn.conj_mem d hd.1 g, hOn.conj_mem d hd.2 g⟩
 have hBD : B ≤ D := hD ▸ le_inf h.le_centralizer hBO
 have hcard := card_le_sixteen_of_centralizes_eight h.cfg.ord h.cfg.centralizer_eq B D h.card
  h.sq h.t_mem (fun b hb => h.conj_mem x hb) hBD (hO2.to_le hDO) hDc (hDn x)
 have huD : ∀ d ∈ D, u * d = d * u := by
  intro d hd; by_cases hdB : d ∈ B
  ·exact huB d hdB
  ·have h2 : u * d * u⁻¹ ∉ B := fun hm => hdB (by
    have h3 := h.conj_mem u⁻¹ hm
    rwa [show u⁻¹ * (u * d * u⁻¹) * u⁻¹⁻¹ = d by group] at h3)
   have h3 := inv_mul_mem_of_card_le_two_mul hBD (by rw [h.card]; omega) hd (hDn u d hd) hdB h2
   have hc := eq_one_of_conj_eq_mul_of_pow_three hu (d := d) (c := d⁻¹ * (u * d * u⁻¹))
    (by group) (huB _ h3) (k := 1) (by rw [pow_one]; exact h.sq _ h3)
   have h4 : u * d * u⁻¹ = d := by
    calc u * d * u⁻¹ = d * (d⁻¹ * (u * d * u⁻¹)) := by group
     _ = d := by rw [hc, mul_one]
   exact mul_inv_eq_iff_eq_mul.mp h4
 have huO : ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), u * o = o * u := by
  intro o ho
  have hcO : o⁻¹ * (u * o * u⁻¹) ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
   Subgroup.mul_mem _ (Subgroup.inv_mem _ ho) (hOn.conj_mem o ho u)
  have hcD : o⁻¹ * (u * o * u⁻¹) ∈ D := by
   rw [hD]; refine ⟨Subgroup.mem_centralizer_iff.mpr fun b hb => ?_, hcO⟩
   have hub : u⁻¹ * b * u = b := by rw [mul_assoc, <- huB b hb, inv_mul_cancel_left]
   have hb' := h.conj_mem o hb
   calc b * (o⁻¹ * (u * o * u⁻¹)) = o⁻¹ * ((o * b * o⁻¹) * u) * o * u⁻¹ := by group
    _ = o⁻¹ * (u * (o * b * o⁻¹)) * o * u⁻¹ := by rw [huB _ hb']
    _ = o⁻¹ * u * o * (u⁻¹ * b * u) * u⁻¹ := by rw [hub]; group
    _ = o⁻¹ * (u * o * u⁻¹) * b := by group
  obtain ⟨k, hk⟩ := hO2 ⟨_, hcO⟩
  have hc := eq_one_of_conj_eq_mul_of_pow_three hu (d := o) (c := o⁻¹ * (u * o * u⁻¹))
   (by group) (huD _ hcD) (k := k) (by simpa using congrArg Subtype.val hk)
  have h4 : u * o * u⁻¹ = o := by
   calc u * o * u⁻¹ = o * (o⁻¹ * (u * o * u⁻¹)) := by group
    _ = o := by rw [hc, mul_one]
  exact mul_inv_eq_iff_eq_mul.mp h4
 obtain ⟨k, hk⟩ := hO2 ⟨u, h.cfg.mem_of_centralizes huO⟩
 exact eq_one_of_pow_two_pow_of_pow_three_pow (m := k) (k := 1)
  (by simpa using congrArg Subtype.val hk) (by rw [pow_one]; exact hu)
theorem N8.centralizer_facts (h : N8 H x a B) :
  IsPGroup 2 (Subgroup.centralizer (B : Set H)) ∧
   Nat.card (Subgroup.centralizer (B : Set H)) ≤ 16 := by
 have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; have hBn := h.normal
 have hKn : (Subgroup.centralizer (B : Set H)).Normal := normal_centralizer_of_normal B
 have h3 : ¬ 3 ∣ Nat.card (Subgroup.centralizer (B : Set H)) := fun hd => by
  obtain ⟨⟨u, huK⟩, hu⟩ := exists_prime_orderOf_dvd_card'
   (G := Subgroup.centralizer (B : Set H)) 3 hd
  have hu' : orderOf u = 3 := by rwa [Subgroup.orderOf_mk] at hu
  have h1 := h.eq_one_of_pow_three (hu' ▸ pow_orderOf_eq_one u)
   (fun b hb => (Subgroup.mem_centralizer_iff.mp huK b hb).symm)
  rw [h1, orderOf_one] at hu'; omega
 have hK2 : IsPGroup 2 (Subgroup.centralizer (B : Set H)) := by
  refine IsPGroup.of_card
   (n := (Nat.card (Subgroup.centralizer (B : Set H))).primeFactorsList.length)
   (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_)
  intro d hd hdvd
  rcases h.cfg.gc.primes d hd (hdvd.trans (Subgroup.card_subgroup_dvd_card _)) with e | e
  ·exact e
  ·exact absurd (e ▸ hdvd) h3
 exact ⟨hK2, card_le_sixteen_of_centralizes_eight h.cfg.ord h.cfg.centralizer_eq B _ h.card
  h.sq h.t_mem (fun b hb => h.conj_mem x hb) h.le_centralizer hK2
  (fun d hd b hb => (Subgroup.mem_centralizer_iff.mp hd b hb).symm)
  (fun d hd => hKn.conj_mem d hd x)⟩
theorem N8.inv_mul_mem (h : N8 H x a B) {k k' : H} (hk : k ∈ Subgroup.centralizer (B : Set H))
  (hk' : k' ∈ Subgroup.centralizer (B : Set H)) (hkB : k ∉ B) (hk'B : k' ∉ B) : k⁻¹ * k' ∈ B :=
 inv_mul_mem_of_card_le_two_mul h.le_centralizer
  (by rw [h.card]; exact h.centralizer_facts.2) hk hk' hkB hk'B
theorem N8.centralizer_comm (h : N8 H x a B) {k k' : H}
  (hk : k ∈ Subgroup.centralizer (B : Set H)) (hk' : k' ∈ Subgroup.centralizer (B : Set H)) :
  k * k' = k' * k := by
 by_cases hkB : k ∈ B
 ·exact Subgroup.mem_centralizer_iff.mp hk' k hkB
 by_cases hk'B : k' ∈ B
 ·exact (Subgroup.mem_centralizer_iff.mp hk k' hk'B).symm
 have h1 := h.inv_mul_mem hk hk' hkB hk'B; have h2 := Subgroup.mem_centralizer_iff.mp hk _ h1
 calc k * k' = k * (k * (k⁻¹ * k')) := by group
  _ = k * (k⁻¹ * k' * k) := by rw [h2]
  _ = k' * k := by group
theorem N8.mem_and_exists_three (h : N8 H x a B) :
    a ∈ B ∧ ((∀ g : H, g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * x ^ 4) ∨
      ∃ u : H, u ^ 3 = 1 ∧ u * a * u⁻¹ ≠ a ∧ u * a * u⁻¹ ≠ a * x ^ 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have hBn := h.normal; have hc := h.cfg
  have htt := hc.t_mul_t; have hcen := hc.central
  have hB2 : IsPGroup 2 B := IsPGroup.of_card (n := 3) (by rw [h.card]; norm_num)
  have hX2 : IsPGroup 2 (Subgroup.zpowers x) :=
    IsPGroup.of_card (n := 3) (by rw [Nat.card_zpowers, hc.ord]; norm_num)
  obtain ⟨P, hP⟩ := (isPGroup_sup_of_normal hB2 hX2).exists_le_sylow
  have hBP : B ≤ P := le_sup_left.trans hP
  have hxP : x ∈ (P : Subgroup H) := hP (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
  have hz : ∀ m ∈ Subgroup.zpowers (x ^ 4), m = 1 ∨ m = x ^ 4 := fun m hm =>
    eq_one_or_eq_of_mem_zpowers_of_sq htt hm
  have hzB : Subgroup.zpowers (x ^ 4) ≤ B := Subgroup.zpowers_le.mpr h.t_mem
  have hlt : Subgroup.zpowers (x ^ 4) < B := lt_of_le_of_ne hzB (fun e => by
    have h1 := h.card
    rw [<- e, Nat.card_zpowers, orderOf_eq_prime (by rw [pow_two]; exact htt) hc.t_ne_one] at h1
    omega)
  obtain ⟨e, heB, hez, hfix⟩ := exists_mem_not_mem_mod_fixed P.isPGroup' hlt hBP
    (fun g _ m hm => by
      rcases hz m hm with rfl | rfl
      · rw [mul_one, mul_inv_cancel]
        exact Subgroup.one_mem _
      · rw [hcen g, mul_inv_cancel_right]
        exact hm)
    (fun g _ n hn => h.conj_mem g hn)
  have he1 : e ≠ 1 := fun e1 => hez (e1 ▸ Subgroup.one_mem _)
  have he4 : e ≠ x ^ 4 := fun e1 => hez (e1 ▸ Subgroup.mem_zpowers _)
  have hfix' : ∀ g ∈ (P : Subgroup H), g * e * g⁻¹ = e ∨ g * e * g⁻¹ = e * x ^ 4 := by
    intro g hg; rcases hz _ (hfix g hg) with h1 | h1
    · exact Or.inl (mul_inv_eq_one.mp h1)
    · right
      calc g * e * g⁻¹ = (g * e * g⁻¹ * e⁻¹) * e := by group
        _ = x ^ 4 * e := by rw [h1]
        _ = e * x ^ 4 := (hcen e).symm
  have hea := hc.eq_of_conj_x (h.sq e heB) he1 he4 (hfix' x hxP)
  have haB : a ∈ B := by
    rcases hea with rfl | rfl
    · exact heB
    · have h1 := B.mul_mem heB h.t_mem
      rwa [mul_assoc, htt, mul_one] at h1
  have hPa : ∀ g ∈ (P : Subgroup H), g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * x ^ 4 := by
    intro g hg; rcases hea with rfl | rfl
    · exact hfix' g hg
    · have e1 := conj_mul_of_central hcen g a
      rcases hfix' g hg with h1 | h1
      · exact Or.inl (mul_right_cancel (e1.symm.trans h1))
      · exact Or.inr (mul_right_cancel (e1.symm.trans h1))
  refine ⟨haB, ?_⟩
  obtain ⟨C, hC⟩ : ∃ C : Subgroup H, ∀ g : H, g ∈ C ↔ g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * x ^ 4 :=
    ⟨{ carrier := {g | g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * x ^ 4}
       one_mem' := Or.inl (by group)
       mul_mem' := by
         intro g₁ g₂ h1 h2
         have e1 : g₁ * g₂ * a * (g₁ * g₂)⁻¹ = g₁ * (g₂ * a * g₂⁻¹) * g₁⁻¹ := by group
         have e2 := conj_mul_of_central hcen g₁ a; change _ = _ ∨ _ = _
         rcases h2 with h2 | h2 <;> rcases h1 with h1 | h1
         · exact Or.inl (by rw [e1, h2, h1])
         · exact Or.inr (by rw [e1, h2, h1])
         · exact Or.inr (by rw [e1, h2, e2, h1])
         · exact Or.inl (by rw [e1, h2, e2, h1, mul_assoc, htt, mul_one])
       inv_mem' := by
         intro g h1; change _ = _ ∨ _ = _; have e4 : g⁻¹ * (g * a * g⁻¹) * g⁻¹⁻¹ = a := by group
         rcases h1 with h1 | h1
         · left
           rw [h1] at e4; exact e4
         · right
           rw [h1, conj_mul_of_central hcen g⁻¹ a] at e4
           calc g⁻¹ * a * g⁻¹⁻¹ = g⁻¹ * a * g⁻¹⁻¹ * (x ^ 4 * x ^ 4) := by rw [htt, mul_one]
             _ = g⁻¹ * a * g⁻¹⁻¹ * x ^ 4 * x ^ 4 := by simp only [mul_assoc]
             _ = a * x ^ 4 := by rw [e4] },
      fun g => Iff.rfl⟩
  by_cases hT : ∀ w : H, (∃ k : ℕ, w ^ 3 ^ k = 1) -> w ∈ C
  · left
    have htop := eq_top_of_sylow_two_le_of_three_mem hc.gc.primes C P
      (fun g hg => (hC g).mpr (hPa g hg)) hT
    exact fun g => (hC g).mp (htop ▸ Subgroup.mem_top g)
  · right
    obtain ⟨w, hw⟩ := not_forall.mp hT; obtain ⟨hw3, hwC⟩ := Classical.not_imp.mp hw
    refine ⟨w, (hc.gc.three_elements h.sqO h.xO).1 w hw3, fun e1 => hwC ((hC w).mpr (Or.inl e1)),
      fun e1 => hwC ((hC w).mpr (Or.inr e1))⟩
theorem N8.sq_mem (h : N8 H x a B) {k : H} (hk : k ∈ Subgroup.centralizer (B : Set H)) :
  k * k ∈ B := by
 by_cases hkB : k ∈ B
 ·exact B.mul_mem hkB hkB
 ·have h1 := h.inv_mul_mem (Subgroup.inv_mem _ hk) hk (fun hm => hkB (B.inv_mem_iff.mp hm)) hkB
  rwa [inv_inv] at h1
structure N8F (H : Type) [Group H] (x a : H) (B : Subgroup H) (u e f : H) : Prop where
 base : N8 H x a B
 u3 : u ^ 3 = 1
 e_mem : e ∈ B
 e_ne : e ≠ 1 ∧ e ≠ x ^ 4
 conj_e : u * e * u⁻¹ = f
 conj_f : u * f * u⁻¹ = e * f
 f_ne : f ≠ e ∧ f ≠ x ^ 4 * e
variable {u e f : H}

theorem N8F.f_mem (h : N8F H x a B u e f) : f ∈ B := h.conj_e ▸ h.base.conj_mem u h.e_mem
theorem N8F.rules (h : N8F H x a B u e f) :
  (x ^ 4 * x ^ 4 = 1 ∧ ∀ z : H, x ^ 4 * (x ^ 4 * z) = z) ∧
  (e * e = 1 ∧ ∀ z : H, e * (e * z) = z) ∧ (f * f = 1 ∧ ∀ z : H, f * (f * z) = z) ∧
  (e * x ^ 4 = x ^ 4 * e ∧ ∀ z : H, e * (x ^ 4 * z) = x ^ 4 * (e * z)) ∧
  (f * x ^ 4 = x ^ 4 * f ∧ ∀ z : H, f * (x ^ 4 * z) = x ^ 4 * (f * z)) ∧
  (f * e = e * f ∧ ∀ z : H, f * (e * z) = e * (f * z)) := by
 have hsq : ∀ {p : H}, p ∈ B -> p * p = 1 ∧ ∀ z : H, p * (p * z) = z := fun {p} hp => by
  have h1 : p * p = 1 := by rw [<- pow_two]; exact h.base.sq _ hp
  exact ⟨h1, fun z => by rw [<- mul_assoc, h1, one_mul]⟩
 have hco : ∀ {p q : H}, p ∈ B -> q ∈ B -> p * q = q * p ∧ ∀ z : H, p * (q * z) = q * (p * z) :=
  fun hp hq => ⟨h.base.comm hp hq, fun z => by
   rw [<- mul_assoc, h.base.comm hp hq, mul_assoc]⟩
 exact ⟨hsq h.base.t_mem, hsq h.e_mem, hsq h.f_mem, hco h.e_mem h.base.t_mem,
  hco h.f_mem h.base.t_mem, hco h.f_mem h.e_mem⟩
theorem N8F.conj_t (h : N8F H x a B u e f) (c : H) : c * x ^ 4 * c⁻¹ = x ^ 4 := by
 rw [h.base.cfg.central c, mul_inv_cancel_right]
theorem N8F.f_ne' (h : N8F H x a B u e f) : f ≠ 1 ∧ f ≠ x ^ 4 := by
 have h1 : u⁻¹ * f * u⁻¹⁻¹ = e := by rw [<- h.conj_e]; group
 refine ⟨fun e1 => h.e_ne.1 ?_, fun e1 => h.e_ne.2 ?_⟩
 ·rw [<- h1, e1]
  group
 ·rw [<- h1, e1, h.conj_t]
theorem N8F.cases (h : N8F H x a B u e f) {b : H} (hb : b ∈ B) :
  b = 1 ∨ b = x ^ 4 ∨ b = e ∨ b = x ^ 4 * e ∨ b = f ∨ b = x ^ 4 * f ∨ b = e * f ∨
   b = x ^ 4 * (e * f) :=
 mem_eight_cases h.base.card h.base.sq h.base.t_mem h.e_mem h.f_mem h.base.cfg.t_ne_one
  h.e_ne.1 h.e_ne.2 h.f_ne'.1 h.f_ne'.2 h.f_ne.1 h.f_ne.2 hb
theorem N8F.conj_u (h : N8F H x a B u e f) :
  u * (e * f) * u⁻¹ = e ∧ u⁻¹ * e * u⁻¹⁻¹ = e * f ∧ u⁻¹ * f * u⁻¹⁻¹ = e ∧
   u⁻¹ * (e * f) * u⁻¹⁻¹ = f := by
 obtain ⟨-, -, ⟨ff, ff'⟩, -, -, ⟨fe, fe'⟩⟩ := h.rules
 have h1 : u * (e * f) * u⁻¹ = e := by
  rw [conj_mul_mul, h.conj_e, h.conj_f, fe', ff, mul_one]
 have h2 : u⁻¹ * f * u⁻¹⁻¹ = e := by rw [<- h.conj_e]; group
 have h3 : u⁻¹ * (e * f) * u⁻¹⁻¹ = f := by rw [<- h.conj_f]; group
 refine ⟨h1, ?_, h2, h3⟩; have h4 : u⁻¹ * (u * (e * f) * u⁻¹) * u⁻¹⁻¹ = e * f := by group
 rw [h1] at h4; exact h4
theorem N8F.mem_centralizer (h : N8F H x a B u e f) {c : H} (hce : c * e * c⁻¹ = e)
  (hcf : c * f * c⁻¹ = f) : c ∈ Subgroup.centralizer (B : Set H) := by
 refine Subgroup.mem_centralizer_iff.mpr fun b hb => ?_
 have hct := h.conj_t c
 have h1 : c * b * c⁻¹ = b := by
  rcases h.cases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·rw [mul_one, mul_inv_cancel]
  ·exact hct
  ·exact hce
  ·rw [conj_mul_mul, hct, hce]
  ·exact hcf
  ·rw [conj_mul_mul, hct, hcf]
  ·rw [conj_mul_mul, hce, hcf]
  ·rw [conj_mul_mul, conj_mul_mul, hct, hce, hcf]
 exact (mul_inv_eq_iff_eq_mul.mp h1).symm
theorem N8F.exists_conj_e (h : N8F H x a B u e f) (g : H) :
  ∃ v : H, (v = 1 ∨ v = u ∨ v = u⁻¹) ∧
   (v * (g * e * g⁻¹) * v⁻¹ = e ∨ v * (g * e * g⁻¹) * v⁻¹ = x ^ 4 * e) := by
 obtain ⟨hu1, -, hu3, -⟩ := h.conj_u
 have hback : ∀ b : H, g * e * g⁻¹ = b -> e = g⁻¹ * b * g⁻¹⁻¹ := fun b hb => by
  rw [<- hb]; group
 rcases h.cases (h.base.conj_mem g h.e_mem) with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1
 ·exact absurd ((hback _ e1).trans (by group)) h.e_ne.1
 ·exact absurd ((hback _ e1).trans (h.conj_t g⁻¹)) h.e_ne.2
 ·exact ⟨1, Or.inl rfl, Or.inl (by rw [e1]; group)⟩
 ·exact ⟨1, Or.inl rfl, Or.inr (by rw [e1]; group)⟩
 ·exact ⟨u⁻¹, Or.inr (Or.inr rfl), Or.inl (by rw [e1, hu3])⟩
 ·exact ⟨u⁻¹, Or.inr (Or.inr rfl), Or.inr (by rw [e1, conj_mul_mul, h.conj_t, hu3])⟩
 ·exact ⟨u, Or.inr (Or.inl rfl), Or.inl (by rw [e1, hu1])⟩
 ·exact ⟨u, Or.inr (Or.inl rfl), Or.inr (by rw [e1, conj_mul_mul, h.conj_t, hu1])⟩
theorem N8F.mem_centralizer_of_commute (h : N8F H x a B u e f) {c : H} (hcu : c * u = u * c)
  (hce : c * e * c⁻¹ = e ∨ c * e * c⁻¹ = x ^ 4 * e) :
  c ∈ Subgroup.centralizer (B : Set H) := by
 obtain ⟨⟨tt, tt'⟩, ⟨ee, ee'⟩, ⟨ff, ff'⟩, ⟨et, et'⟩, ⟨ft, ft'⟩, ⟨fe, fe'⟩⟩ := h.rules
 have hcu' : ∀ b : H, c * (u * b * u⁻¹) * c⁻¹ = u * (c * b * c⁻¹) * u⁻¹ := fun b => by
  calc c * (u * b * u⁻¹) * c⁻¹ = (c * u) * b * (c * u)⁻¹ := by group
   _ = u * (c * b * c⁻¹) * u⁻¹ := by rw [hcu]; group
 have hf := hcu' e; rw [h.conj_e] at hf; have hef := hcu' f; rw [h.conj_f] at hef
 rcases hce with hce | hce
 ·rw [hce, h.conj_e] at hf
  exact h.mem_centralizer hce hf
 ·exfalso
  rw [hce, conj_mul_mul, h.conj_t, h.conj_e] at hf
  rw [conj_mul_mul, hce, hf, conj_mul_mul, h.conj_t, h.conj_f] at hef
  have h1 : x ^ 4 * e * (x ^ 4 * f) = e * f := by
   simp only [mul_assoc, tt, tt', ee, ee', ff, ff', et, et', ft, ft', fe, fe']
  rw [h1] at hef; exact h.base.cfg.t_ne_one (mul_eq_right.mp hef.symm)
theorem N8F.commute_of_commute (h : N8F H x a B u e f) {g κ : H} (hgu : g * u = u * g)
  (hκ : κ ∈ Subgroup.centralizer (B : Set H)) (hκu : κ * u = u * κ) : g * κ = κ * g := by
 obtain ⟨v, hv, hve⟩ := h.exists_conj_e g
 have hvu : v * u = u * v := by
  rcases hv with rfl | rfl | rfl
  ·rw [one_mul, mul_one]
  ·rfl
  ·rw [inv_mul_cancel, mul_inv_cancel]
 have hvκ : v * κ = κ * v := by
  rcases hv with rfl | rfl | rfl
  ·rw [one_mul, mul_one]
  ·exact hκu.symm
  ·calc u⁻¹ * κ = u⁻¹ * (κ * u) * u⁻¹ := by group
    _ = u⁻¹ * (u * κ) * u⁻¹ := by rw [hκu]
    _ = κ * u⁻¹ := by group
 have e1 : ∀ b : H, v * (g * b * g⁻¹) * v⁻¹ = v * g * b * (v * g)⁻¹ := fun b => by group
 rw [e1] at hve
 have hK := h.mem_centralizer_of_commute
  (show v * g * u = u * (v * g) by rw [mul_assoc, hgu, <- mul_assoc, hvu, mul_assoc]) hve
 have h2 := h.base.centralizer_comm hK hκ
 calc g * κ = v⁻¹ * (v * g * κ) := by group
  _ = v⁻¹ * (κ * (v * g)) := by rw [h2]
  _ = v⁻¹ * (κ * v) * g := by group
  _ = κ * g := by rw [<- hvκ]; group
theorem N8F.centralizer_sq (h : N8F H x a B u e f) {k : H}
  (hk : k ∈ Subgroup.centralizer (B : Set H)) : k * k = 1 := by
 by_contra hk2; have hN := h.base; have hc := hN.cfg; have hBn := hN.normal
 have hKn : (Subgroup.centralizer (B : Set H)).Normal := normal_centralizer_of_normal B
 have hkB : k ∉ B := fun hm => hk2 (by rw [<- pow_two]; exact hN.sq k hm)
 have hkb : ∀ β ∈ B, β * k = k * β := fun β hβ => Subgroup.mem_centralizer_iff.mp hk β hβ
 have hsq : ∀ β ∈ B, k * β * (k * β) = k * k := fun β hβ => by
  have hββ : β * β = 1 := by rw [<- pow_two]; exact hN.sq β hβ
  calc k * β * (k * β) = k * (β * k) * β := by group
   _ = k * (k * β) * β := by rw [hkb β hβ]
   _ = k * k * (β * β) := by group
   _ = k * k := by rw [hββ, mul_one]
 have hconj : ∀ g : H, ∃ β ∈ B, g * k * g⁻¹ = k * β := fun g => by
  have h1 : g * k * g⁻¹ ∉ B := fun hm => hkB (by
   have h2 := hN.conj_mem g⁻¹ hm
   rwa [show g⁻¹ * (g * k * g⁻¹) * g⁻¹⁻¹ = k by group] at h2)
  exact ⟨k⁻¹ * (g * k * g⁻¹), hN.inv_mul_mem hk (hKn.conj_mem k hk g) hkB h1, by group⟩
 have hcen : ∀ g : H, g * (k * k) = k * k * g := fun g => by
  obtain ⟨β, hβ, e1⟩ := hconj g
  have e2 : g * (k * k) * g⁻¹ = g * k * g⁻¹ * (g * k * g⁻¹) := by group
  rw [e1, hsq β hβ] at e2; exact mul_inv_eq_iff_eq_mul.mp e2
 have hkt : k * k = x ^ 4 := by
  have hm : k * k ∈ Subgroup.zpowers x := by
   rw [<- hc.centralizer_eq]; exact Subgroup.mem_centralizer_singleton_iff.mpr (hcen x).symm
  rcases eq_one_or_eq_pow_four_of_mem_zpowers hc.ord hm (hN.sq _ (hN.sq_mem hk)) with e1 | e1
  ·exact absurd e1 hk2
  ·exact e1
 obtain ⟨k₁, hk₁⟩ : ∃ k₁ : H, k₁ = u * k * u⁻¹ := ⟨_, rfl⟩
 obtain ⟨k₂, hk₂⟩ : ∃ k₂ : H, k₂ = u * k₁ * u⁻¹ := ⟨_, rfl⟩
 have hk₁K : k₁ ∈ Subgroup.centralizer (B : Set H) := hk₁ ▸ hKn.conj_mem k hk u
 have hk₂K : k₂ ∈ Subgroup.centralizer (B : Set H) := hk₂ ▸ hKn.conj_mem k₁ hk₁K u
 have huuu : u * u * u = 1 := by
  have h3 := h.u3; rwa [pow_succ, pow_two] at h3
 have hu3 : u * k₂ * u⁻¹ = k := by
  rw [hk₂, hk₁]
  calc u * (u * (u * k * u⁻¹) * u⁻¹) * u⁻¹ = (u * u * u) * k * (u * u * u)⁻¹ := by group
   _ = k := by rw [huuu, one_mul, inv_one, mul_one]
 obtain ⟨β₁, hβ₁, hkβ₁⟩ := hconj u; rw [<- hk₁] at hkβ₁
 have hβB : k₁ * k₂ ∈ B := by
  have h1 : k₂ = k * β₁ * (u * β₁ * u⁻¹) := by
   rw [hk₂, hkβ₁, conj_mul_mul, <- hk₁, hkβ₁]
  rw [hkβ₁, h1]
  have h2 : k * β₁ * (k * β₁ * (u * β₁ * u⁻¹)) = k * β₁ * (k * β₁) * (u * β₁ * u⁻¹) := by group
  rw [h2, hsq β₁ hβ₁]; exact B.mul_mem (hN.sq_mem hk) (hN.conj_mem u hβ₁)
 obtain ⟨g₀, hg₀⟩ : ∃ g₀ : H, g₀ = k * (k₁ * k₂) := ⟨_, rfl⟩
 have hg₀K : g₀ ∈ Subgroup.centralizer (B : Set H) :=
  hg₀ ▸ Subgroup.mul_mem _ hk (Subgroup.mul_mem _ hk₁K hk₂K)
 have hg₀2 : g₀ * g₀ = x ^ 4 := by rw [hg₀, hsq _ hβB, hkt]
 have hug₀ : u * g₀ = g₀ * u := by
  have h1 : u * g₀ * u⁻¹ = g₀ := by
   rw [hg₀, conj_mul_mul, conj_mul_mul, <- hk₁, <- hk₂, hu3, <- mul_assoc]
   exact hN.centralizer_comm (Subgroup.mul_mem _ hk₁K hk₂K) hk
  exact mul_inv_eq_iff_eq_mul.mp h1
 obtain ⟨g, hgu, hgc⟩ := exists_commute_conj_pow_of_rational hc.gc.rat
  (show Commute u g₀ from hug₀) (a := 1) (b := 2) (by rw [pow_one]; exact h.u3)
  (show g₀ ^ 2 ^ 2 = 1 by
   rw [show (2 : ℕ) ^ 2 = 2 * 2 by norm_num, pow_mul, pow_two, pow_two, hg₀2, hc.t_mul_t])
  (k := 3) (by decide)
 have h1 := h.commute_of_commute hgu hg₀K hug₀.symm
 rw [h1, mul_inv_cancel_right, pow_succ, pow_two, hg₀2] at hgc
 exact hc.t_ne_one (mul_eq_right.mp hgc.symm)
theorem N8F.fix_of_invert (h : N8F H x a B u e f) {c : H} (hcu : c * u * c⁻¹ = u⁻¹)
  (hce : c * e * c⁻¹ = e ∨ c * e * c⁻¹ = x ^ 4 * e) :
  c * e * c⁻¹ = e ∧ c * f * c⁻¹ = e * f := by
 obtain ⟨⟨tt, tt'⟩, ⟨ee, ee'⟩, ⟨ff, ff'⟩, ⟨et, et'⟩, ⟨ft, ft'⟩, ⟨fe, fe'⟩⟩ := h.rules
 obtain ⟨-, hu2, hu3, hu4⟩ := h.conj_u
 have hcu' : ∀ b : H, c * (u * b * u⁻¹) * c⁻¹ = u⁻¹ * (c * b * c⁻¹) * u⁻¹⁻¹ := fun b => by
  calc c * (u * b * u⁻¹) * c⁻¹ = (c * u * c⁻¹) * (c * b * c⁻¹) * (c * u * c⁻¹)⁻¹ := by group
   _ = u⁻¹ * (c * b * c⁻¹) * u⁻¹⁻¹ := by rw [hcu]
 have hf := hcu' e; rw [h.conj_e] at hf; have hef := hcu' f; rw [h.conj_f] at hef
 rcases hce with hce | hce
 ·rw [hce, hu2] at hf
  exact ⟨hce, hf⟩
 ·exfalso
  rw [hce, conj_mul_mul, h.conj_t, hu2] at hf
  rw [conj_mul_mul, hce, hf, conj_mul_mul, h.conj_t, hu4] at hef
  have h1 : x ^ 4 * e * (x ^ 4 * (e * f)) = f := by
   simp only [mul_assoc, tt, tt', ee, ee', ff, ff', et, et', ft, ft', fe, fe']
  rw [h1] at hef; exact h.base.cfg.t_ne_one (mul_eq_right.mp hef.symm)
theorem N8F.false_of_fix (h : N8F H x a B u e f) {g : H} (hge : g * e * g⁻¹ = e)
    (hgf : g * f * g⁻¹ = e * f) (hg1 : g * g ≠ 1) (hg2 : g * g ≠ e) : False := by
  obtain ⟨⟨tt, tt'⟩, ⟨ee, ee'⟩, ⟨ff, ff'⟩, ⟨et, et'⟩, ⟨ft, ft'⟩, ⟨fe, fe'⟩⟩ := h.rules
  have hN := h.base; have hc := hN.cfg; have hBn := hN.normal
  have hKn : (Subgroup.centralizer (B : Set H)).Normal := normal_centralizer_of_normal B
  have hKB : ∀ {k b : H}, k ∈ Subgroup.centralizer (B : Set H) -> b ∈ B -> b * k = k * b :=
    fun hk hb => Subgroup.mem_centralizer_iff.mp hk _ hb
  have hKinv : ∀ {k : H}, k ∈ Subgroup.centralizer (B : Set H) -> k⁻¹ = k := fun hk =>
    inv_eq_of_mul_eq_one_left (h.centralizer_sq hk)
  have hBinv : ∀ {b : H}, b ∈ B -> b⁻¹ = b := fun hb =>
    inv_eq_of_mul_eq_one_left (by rw [<- pow_two]; exact hN.sq _ hb)
  have hgt := h.conj_t g; have hgef : g * (e * f) * g⁻¹ = f := by rw [conj_mul_mul, hge, hgf, ee']
  have hie : g⁻¹ * e * g⁻¹⁻¹ = e := by
    have e1 : g⁻¹ * (g * e * g⁻¹) * g⁻¹⁻¹ = e := by group
    rwa [hge] at e1
  have hif : g⁻¹ * f * g⁻¹⁻¹ = e * f := by
    have e1 : g⁻¹ * (g * (e * f) * g⁻¹) * g⁻¹⁻¹ = e * f := by group
    rwa [hgef] at e1
  have hief : g⁻¹ * (e * f) * g⁻¹⁻¹ = f := by
    have e1 : g⁻¹ * (g * f * g⁻¹) * g⁻¹⁻¹ = f := by group
    rwa [hgf] at e1
  obtain ⟨s, hs⟩ : ∃ s : H, s = g * g := ⟨_, rfl⟩; rw [<- hs] at hg1 hg2
  have hsK : s ∈ Subgroup.centralizer (B : Set H) := by
    refine h.mem_centralizer ?_ ?_
    · rw [hs, show g * g * e * (g * g)⁻¹ = g * (g * e * g⁻¹) * g⁻¹ by group, hge, hge]
    · rw [hs, show g * g * f * (g * g)⁻¹ = g * (g * f * g⁻¹) * g⁻¹ by group, hgf, hgef]
  have hsi : g⁻¹ * g⁻¹ = s := by
    rw [<- hKinv hsK, hs]; group
  have hDB : ∀ b ∈ B, b * (g * b * g⁻¹) = 1 ∨ b * (g * b * g⁻¹) = e := by
    intro b hb
    rcases h.cases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [conj_mul_mul, hgt, hge, hgf, mul_one, mul_inv_cancel] <;>
      simp only [mul_assoc, tt, tt', ee, ee', ff, ff', et, et', ft, ft', fe, fe', mul_one,
        true_or, or_true]
  have hD : ∀ k ∈ Subgroup.centralizer (B : Set H), k * (g * k * g⁻¹) = 1 ∨
      k * (g * k * g⁻¹) = e := by
    intro k hk; by_cases hkB : k ∈ B
    · exact hDB k hkB
    obtain ⟨k₁, hk₁⟩ : ∃ k₁ : H, k₁ = u * k * u⁻¹ := ⟨_, rfl⟩
    obtain ⟨k₂, hk₂⟩ : ∃ k₂ : H, k₂ = u * k₁ * u⁻¹ := ⟨_, rfl⟩
    have hk₁K : k₁ ∈ Subgroup.centralizer (B : Set H) := hk₁ ▸ hKn.conj_mem k hk u
    have hk₂K : k₂ ∈ Subgroup.centralizer (B : Set H) := hk₂ ▸ hKn.conj_mem k₁ hk₁K u
    have hnotB : ∀ m : H, m ∉ B -> u * m * u⁻¹ ∉ B := fun m hm hmem => hm (by
      have h2 := hN.conj_mem u⁻¹ hmem
      rwa [show u⁻¹ * (u * m * u⁻¹) * u⁻¹⁻¹ = m by group] at h2)
    have hk₁B : k₁ ∉ B := hk₁ ▸ hnotB k hkB; have hk₂B : k₂ ∉ B := hk₂ ▸ hnotB k₁ hk₁B
    have huuu : u * u * u = 1 := by
      have h3 := h.u3; rwa [pow_succ, pow_two] at h3
    have hu3 : u * k₂ * u⁻¹ = k := by
      rw [hk₂, hk₁]
      calc u * (u * (u * k * u⁻¹) * u⁻¹) * u⁻¹ = (u * u * u) * k * (u * u * u)⁻¹ := by group
        _ = k := by rw [huuu, one_mul, inv_one, mul_one]
    obtain ⟨β, hβ⟩ : ∃ β : H, β = k₁ * k₂ := ⟨_, rfl⟩
    have hβB : β ∈ B := by
      have h1 := hN.inv_mul_mem hk₁K hk₂K hk₁B hk₂B; rwa [hKinv hk₁K, <- hβ] at h1
    have hββ : β * β = 1 := by rw [<- pow_two]; exact hN.sq β hβB
    obtain ⟨ρ, hρ⟩ : ∃ ρ : H, ρ = k * β := ⟨_, rfl⟩
    have hρK : ρ ∈ Subgroup.centralizer (B : Set H) :=
      hρ ▸ Subgroup.mul_mem _ hk (hN.le_centralizer hβB)
    have huρ : u * ρ = ρ * u := by
      have h1 : u * ρ * u⁻¹ = ρ := by
        rw [hρ, hβ, conj_mul_mul, conj_mul_mul, <- hk₁, <- hk₂, hu3, <- mul_assoc]
        exact hN.centralizer_comm (Subgroup.mul_mem _ hk₁K hk₂K) hk
      exact mul_inv_eq_iff_eq_mul.mp h1
    obtain ⟨g', hg'ρ, hg'u⟩ := exists_commute_conj_inv_of_rational hc.gc.rat
      (show Commute u ρ from huρ) (a := 1) (b := 1) (by rw [pow_one]; exact h.u3)
      (by rw [pow_one, pow_two]; exact h.centralizer_sq hρK)
    obtain ⟨v, hv, hve⟩ := h.exists_conj_e g'
    have hvu : v * u⁻¹ * v⁻¹ = u⁻¹ := by
      rcases hv with rfl | rfl | rfl <;> group
    have hvρ : v * ρ = ρ * v := by
      rcases hv with rfl | rfl | rfl
      · rw [one_mul, mul_one]
      · exact huρ
      · calc u⁻¹ * ρ = u⁻¹ * (ρ * u) * u⁻¹ := by group
          _ = u⁻¹ * (u * ρ) * u⁻¹ := by rw [huρ]
          _ = ρ * u⁻¹ := by group
    rw [show ∀ b : H, v * (g' * b * g'⁻¹) * v⁻¹ = v * g' * b * (v * g')⁻¹ from fun b => by group]
      at hve
    obtain ⟨hce, hcf⟩ := h.fix_of_invert (c := v * g') (by
      rw [show v * g' * u * (v * g')⁻¹ = v * (g' * u * g'⁻¹) * v⁻¹ by group, hg'u, hvu]) hve
    have hcρ : v * g' * ρ = ρ * (v * g') := by
      rw [mul_assoc, hg'ρ, <- mul_assoc, hvρ, mul_assoc]
    have hκK : g⁻¹ * (v * g') ∈ Subgroup.centralizer (B : Set H) := by
      refine h.mem_centralizer ?_ ?_
      · rw [show g⁻¹ * (v * g') * e * (g⁻¹ * (v * g'))⁻¹ =
          g⁻¹ * (v * g' * e * (v * g')⁻¹) * g⁻¹⁻¹ by group, hce, hie]
      · rw [show g⁻¹ * (v * g') * f * (g⁻¹ * (v * g'))⁻¹ =
          g⁻¹ * (v * g' * f * (v * g')⁻¹) * g⁻¹⁻¹ by group, hcf, hief]
    have hκρ := hN.centralizer_comm hκK hρK
    have hgρ : g * ρ * g⁻¹ = ρ := by
      calc g * ρ * g⁻¹ = g * (ρ * (g⁻¹ * (v * g'))) * (v * g')⁻¹ := by group
        _ = g * (g⁻¹ * (v * g') * ρ) * (v * g')⁻¹ := by rw [hκρ]
        _ = v * g' * ρ * (v * g')⁻¹ := by group
        _ = ρ := by rw [hcρ, mul_inv_cancel_right]
    have hkρ : k = ρ * β := by rw [hρ, mul_assoc, hββ, mul_one]
    have e1 : k * (g * k * g⁻¹) = β * (g * β * g⁻¹) := by
      rw [hkρ, conj_mul_mul, hgρ]
      calc ρ * β * (ρ * (g * β * g⁻¹)) = ρ * (β * ρ) * (g * β * g⁻¹) := by group
        _ = ρ * (ρ * β) * (g * β * g⁻¹) := by rw [hKB hρK hβB]
        _ = ρ * ρ * (β * (g * β * g⁻¹)) := by group
        _ = β * (g * β * g⁻¹) := by rw [h.centralizer_sq hρK, one_mul]
    rw [e1]; exact hDB β hβB
  have hR5 : ∀ c : H, g⁻¹ * (c * g * c⁻¹) ∈ Subgroup.centralizer (B : Set H) →
      c * e * c⁻¹ = e ∧ (c * f * c⁻¹ = f ∨ c * f * c⁻¹ = e * f ∨ c * f * c⁻¹ = x ^ 4 * f ∨
        c * f * c⁻¹ = x ^ 4 * (e * f)) ∧
      (c * f * c⁻¹ = f ∨ c * f * c⁻¹ = e * f →
        g⁻¹ * (c * g * c⁻¹) = 1 ∨ g⁻¹ * (c * g * c⁻¹) = e) := by
    intro c hκ
    have hstar : ∀ b ∈ B, c * (g * b * g⁻¹) * c⁻¹ = g * (c * b * c⁻¹) * g⁻¹ := by
      intro b hb; have hκb := hKB hκ (hN.conj_mem c hb)
      calc c * (g * b * g⁻¹) * c⁻¹
          = g * ((g⁻¹ * (c * g * c⁻¹)) * (c * b * c⁻¹) * (g⁻¹ * (c * g * c⁻¹))⁻¹) * g⁻¹ := by
            group
        _ = g * (c * b * c⁻¹) * g⁻¹ := by rw [<- hκb, mul_inv_cancel_right]
    have hφB := hN.conj_mem c h.f_mem; have hεB := hN.conj_mem c h.e_mem; have h1 := hstar f h.f_mem
    rw [hgf, conj_mul_mul] at h1
    have hε : c * e * c⁻¹ = e := by
      have h2 : c * e * c⁻¹ = c * f * c⁻¹ * (g * (c * f * c⁻¹) * g⁻¹) := by
        rw [<- h1, hN.comm hεB hφB, <- mul_assoc]
        have h3 : c * f * c⁻¹ * (c * f * c⁻¹) = 1 := by rw [<- pow_two]; exact hN.sq _ hφB
        rw [h3, one_mul]
      rcases hDB _ hφB with h3 | h3
      · exfalso
        rw [h3] at h2; apply h.e_ne.1
        calc e = c⁻¹ * (c * e * c⁻¹) * c⁻¹⁻¹ := by group
          _ = 1 := by rw [h2]; group
      · rw [h2, h3]
    rw [hε] at h1
    have hbad : ∀ b : H, g * b * g⁻¹ = b -> c * f * c⁻¹ = b -> False := fun b hb hcb => by
      rw [hcb, hb] at h1; exact h.e_ne.1 (mul_eq_right.mp h1)
    have hφ : c * f * c⁻¹ = f ∨ c * f * c⁻¹ = e * f ∨ c * f * c⁻¹ = x ^ 4 * f ∨
        c * f * c⁻¹ = x ^ 4 * (e * f) := by
      rcases h.cases hφB with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1
      · exact (hbad 1 (by group) e1).elim
      · exact (hbad _ hgt e1).elim
      · exact (hbad _ hge e1).elim
      · exact (hbad _ (by rw [conj_mul_mul, hgt, hge]) e1).elim
      · exact Or.inl e1
      · exact Or.inr (Or.inr (Or.inl e1))
      · exact Or.inr (Or.inl e1)
      · exact Or.inr (Or.inr (Or.inr e1))
    refine ⟨hε, hφ, ?_⟩; rintro (hcf | hcf)
    · have hcK := h.mem_centralizer hε hcf
      have h2 := hD (g⁻¹ * c * g) (by
        have h3 := hKn.conj_mem c hcK g⁻¹
        rwa [inv_inv] at h3)
      have e2 : g⁻¹ * (c * g * c⁻¹) = g⁻¹ * c * g * c := by
        rw [hKinv hcK]; simp only [mul_assoc]
      have e3 : g⁻¹ * c * g * (g * (g⁻¹ * c * g) * g⁻¹) = g⁻¹ * c * g * c := by group
      rw [e2, <- e3]; exact h2
    · have hcK : g⁻¹ * c ∈ Subgroup.centralizer (B : Set H) := by
        refine h.mem_centralizer ?_ ?_
        · rw [show g⁻¹ * c * e * (g⁻¹ * c)⁻¹ = g⁻¹ * (c * e * c⁻¹) * g⁻¹⁻¹ by group, hε, hie]
        · rw [show g⁻¹ * c * f * (g⁻¹ * c)⁻¹ = g⁻¹ * (c * f * c⁻¹) * g⁻¹⁻¹ by group, hcf, hief]
      have h2 := hD _ hcK
      have e2 : g⁻¹ * (c * g * c⁻¹) = (g⁻¹ * c) * (g * (g⁻¹ * c)⁻¹ * g⁻¹) := by group
      rw [e2, hKinv hcK]; exact h2
  obtain ⟨c, hcg⟩ := isConj_iff.mp (isConj_inv_of_rational hc.gc.rat g)
  obtain ⟨hcε, hcφ, hcκ⟩ := hR5 c (by rw [hcg, hsi]; exact hsK)
  rw [hcg, hsi] at hcκ
  obtain ⟨h', hh'e, hh'f, hh'g⟩ : ∃ h' : H, h' * e * h'⁻¹ = e ∧ h' * f * h'⁻¹ = x ^ 4 * f ∧
      h' * g * h'⁻¹ = g⁻¹ := by
    rcases hcφ with e1 | e1 | e1 | e1
    · rcases hcκ (Or.inl e1) with e2 | e2
      exacts [absurd e2 hg1, absurd e2 hg2]
    · rcases hcκ (Or.inr e1) with e2 | e2
      exacts [absurd e2 hg1, absurd e2 hg2]
    · exact ⟨c, hcε, e1, hcg⟩
    · refine ⟨c * g, ?_, ?_, ?_⟩
      · rw [show c * g * e * (c * g)⁻¹ = c * (g * e * g⁻¹) * c⁻¹ by group, hge, hcε]
      · rw [show c * g * f * (c * g)⁻¹ = c * (g * f * g⁻¹) * c⁻¹ by group, hgf, conj_mul_mul,
          hcε, e1]
        simp only [mul_assoc, tt, tt', ee, ee', ff, ff', et, et', ft, ft', fe, fe']
      · rw [show c * g * g * (c * g)⁻¹ = c * g * c⁻¹ by group, hcg]
  have hi'g : h'⁻¹ * g * h'⁻¹⁻¹ = g⁻¹ := by
    have e1 : h' * g⁻¹ * h'⁻¹ = g := by rw [<- conj_inv, hh'g, inv_inv]
    calc h'⁻¹ * g * h'⁻¹⁻¹ = h'⁻¹ * (h' * g⁻¹ * h'⁻¹) * h'⁻¹⁻¹ := by rw [e1]
      _ = g⁻¹ := by group
  have hi'e : h'⁻¹ * e * h'⁻¹⁻¹ = e := by
    have e1 : h'⁻¹ * (h' * e * h'⁻¹) * h'⁻¹⁻¹ = e := by group
    rwa [hh'e] at e1
  have hi'f : h'⁻¹ * (x ^ 4 * f) * h'⁻¹⁻¹ = f := by
    have e1 : h'⁻¹ * (h' * f * h'⁻¹) * h'⁻¹⁻¹ = f := by group
    rwa [hh'f] at e1
  have hi'f' : h'⁻¹ * f * h'⁻¹⁻¹ = x ^ 4 * f := by
    have e1 := hi'f; rw [conj_mul_mul, h.conj_t] at e1
    calc h'⁻¹ * f * h'⁻¹⁻¹ = x ^ 4 * (x ^ 4 * (h'⁻¹ * f * h'⁻¹⁻¹)) := (tt' _).symm
      _ = x ^ 4 * f := by rw [e1]
  have hh's : h' * s * h'⁻¹ = s := by
    rw [hs, conj_mul_mul, hh'g, hsi, hs]
  have hss := h.centralizer_sq hsK
  have hR6 : ∀ c : H, g⁻¹ * (c * g * c⁻¹) ∈ Subgroup.centralizer (B : Set H) →
      (c * f * c⁻¹ = x ^ 4 * f ∨ c * f * c⁻¹ = x ^ 4 * (e * f)) →
      g⁻¹ * (c * g * c⁻¹) = s ∨ g⁻¹ * (c * g * c⁻¹) = s * e := by
    intro c hκ hcf; obtain ⟨hε, -, -⟩ := hR5 c hκ
    have e1 : g⁻¹ * (h'⁻¹ * c * g * (h'⁻¹ * c)⁻¹) =
        s * (h'⁻¹ * (g⁻¹ * (c * g * c⁻¹)) * h'⁻¹⁻¹) := by
      calc g⁻¹ * (h'⁻¹ * c * g * (h'⁻¹ * c)⁻¹)
          = g⁻¹ * (h'⁻¹ * g * h'⁻¹⁻¹) * (h'⁻¹ * (g⁻¹ * (c * g * c⁻¹)) * h'⁻¹⁻¹) := by group
        _ = s * (h'⁻¹ * (g⁻¹ * (c * g * c⁻¹)) * h'⁻¹⁻¹) := by rw [hi'g, hsi]
    have hκ'' : g⁻¹ * (h'⁻¹ * c * g * (h'⁻¹ * c)⁻¹) ∈ Subgroup.centralizer (B : Set H) := by
      rw [e1]; exact Subgroup.mul_mem _ hsK (hKn.conj_mem _ hκ _)
    have hc''e : h'⁻¹ * c * e * (h'⁻¹ * c)⁻¹ = e := by
      rw [show h'⁻¹ * c * e * (h'⁻¹ * c)⁻¹ = h'⁻¹ * (c * e * c⁻¹) * h'⁻¹⁻¹ by group, hε, hi'e]
    have hc''f : h'⁻¹ * c * f * (h'⁻¹ * c)⁻¹ = f ∨ h'⁻¹ * c * f * (h'⁻¹ * c)⁻¹ = e * f := by
      rw [show h'⁻¹ * c * f * (h'⁻¹ * c)⁻¹ = h'⁻¹ * (c * f * c⁻¹) * h'⁻¹⁻¹ by group]
      rcases hcf with e2 | e2
      · exact Or.inl (by rw [e2, hi'f])
      · right
        rw [e2, conj_mul_mul, conj_mul_mul, h.conj_t, hi'e, hi'f']
        simp only [mul_assoc, tt, tt', ee, ee', ff, ff', et, et', ft, ft', fe, fe']
    have h2 := (hR5 _ hκ'').2.2 hc''f; rw [e1] at h2
    have hY : ∀ m : H, s * (h'⁻¹ * (g⁻¹ * (c * g * c⁻¹)) * h'⁻¹⁻¹) = m →
        g⁻¹ * (c * g * c⁻¹) = h' * (s * m) * h'⁻¹ := fun m hm => by
      rw [<- hm, <- mul_assoc s, hss, one_mul]; group
    rcases h2 with h2 | h2
    · left
      rw [hY _ h2, mul_one, hh's]
    · right
      rw [hY _ h2, conj_mul_mul, hh's, hh'e]
  obtain ⟨c', hc'⟩ := isConj_iff.mp (isConj_inv_of_rational hc.gc.rat (g * f))
  have hφ'B := hN.conj_mem c' h.f_mem
  have hc'g : c' * g * c'⁻¹ = f * g⁻¹ * (c' * f * c'⁻¹) := by
    rw [conj_mul_mul, mul_inv_rev, hBinv h.f_mem] at hc'
    calc c' * g * c'⁻¹ = c' * g * c'⁻¹ * (c' * f * c'⁻¹) * (c' * f * c'⁻¹)⁻¹ := by group
      _ = f * g⁻¹ * (c' * f * c'⁻¹) := by rw [hc', hBinv hφ'B]
  have hκ' : g⁻¹ * (c' * g * c'⁻¹) = e * f * s * (c' * f * c'⁻¹) := by
    rw [hc'g, show g⁻¹ * (f * g⁻¹ * (c' * f * c'⁻¹)) =
      g⁻¹ * f * g⁻¹⁻¹ * (g⁻¹ * g⁻¹) * (c' * f * c'⁻¹) by group, hif, hsi]
  have hκ'K : g⁻¹ * (c' * g * c'⁻¹) ∈ Subgroup.centralizer (B : Set H) := by
    rw [hκ']
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hN.le_centralizer (B.mul_mem h.e_mem h.f_mem))
      hsK) (hN.le_centralizer hφ'B)
  have ts : x ^ 4 * s = s * x ^ 4 := hKB hsK hN.t_mem; have es : e * s = s * e := hKB hsK h.e_mem
  have fs : f * s = s * f := hKB hsK h.f_mem
  have ts' : ∀ z : H, x ^ 4 * (s * z) = s * (x ^ 4 * z) := fun z => by
    rw [<- mul_assoc, ts, mul_assoc]
  have es' : ∀ z : H, e * (s * z) = s * (e * z) := fun z => by rw [<- mul_assoc, es, mul_assoc]
  have fs' : ∀ z : H, f * (s * z) = s * (f * z) := fun z => by rw [<- mul_assoc, fs, mul_assoc]
  have hti : (x ^ 4)⁻¹ = x ^ 4 := hBinv hN.t_mem; obtain ⟨-, hφ', hκ1⟩ := hR5 c' hκ'K
  have hκ2 := hR6 c' hκ'K; rw [hκ'] at hκ1 hκ2; rcases hφ' with e1 | e1 | e1 | e1
  · have h2 := hκ1 (Or.inl e1)
    rw [e1] at h2
    simp only [mul_assoc, tt, tt', ee, ee', ff, ff', et, et', ft, ft', fe, fe', ts, ts', es, es',
      fs, fs', mul_one] at h2
    rcases h2 with h2 | h2
    · exact hg2 ((eq_inv_of_mul_eq_one_left h2).trans (hBinv h.e_mem))
    · exact hg1 (mul_eq_right.mp h2)
  · have h2 := hκ1 (Or.inr e1)
    rw [e1] at h2
    simp only [mul_assoc, tt, tt', ee, ee', ff, ff', et, et', ft, ft', fe, fe', ts, ts', es, es',
      fs, fs', mul_one] at h2
    rcases h2 with h2 | h2
    exacts [hg1 h2, hg2 h2]
  · have h2 := hκ2 (Or.inl e1)
    rw [e1] at h2
    simp only [mul_assoc, tt, tt', ee, ee', ff, ff', et, et', ft, ft', fe, fe', ts, ts', es, es',
      fs, fs', mul_one] at h2
    rcases h2 with h2 | h2
    · exact h.e_ne.2 ((eq_inv_of_mul_eq_one_right (mul_eq_left.mp h2)).trans hti)
    · exact hc.t_ne_one (mul_eq_right.mp (mul_left_cancel h2))
  · have h2 := hκ2 (Or.inr e1)
    rw [e1] at h2
    simp only [mul_assoc, tt, tt', ee, ee', ff, ff', et, et', ft, ft', fe, fe', ts, ts', es, es',
      fs, fs', mul_one] at h2
    rcases h2 with h2 | h2
    · exact hc.t_ne_one (mul_eq_left.mp h2)
    · exact h.e_ne.2 (mul_left_cancel h2).symm
theorem commute_of_cube_commute {G : Type*} [Group G] {g e : G} {n : ℕ} (h2 : g ^ 2 ^ n = 1)
  (h3 : g * g * g * e = e * (g * g * g)) : g * e = e * g := by
 have hcop : Nat.Coprime 3 (orderOf g) :=
  Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one h2)
   (Nat.Coprime.pow_right n (by decide))
 obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
 have h3' : Commute (g ^ 3) e := by
  rw [pow_succ, pow_two]; exact h3
 have h4 := h3'.pow_left m; rw [hm] at h4; exact h4
theorem N8F.false_of_normalizes (h : N8F H x a B u e f) (F : Subgroup H) (hFB : F ≤ B)
  (htF : x ^ 4 ∉ F) (heF : e ∈ F) (hfF : f ∈ F) {g : H} {n : ℕ} (hgn : g ^ 2 ^ n = 1)
  (hgF : ∀ m ∈ F, g * m * g⁻¹ ∈ F) (hg2 : g ^ 2 ∉ F) : False := by
 obtain ⟨⟨tt, tt'⟩, ⟨ee, ee'⟩, ⟨ff, ff'⟩, ⟨et, et'⟩, ⟨ft, ft'⟩, ⟨fe, fe'⟩⟩ := h.rules
 obtain ⟨hu1, hu2, hu3, hu4⟩ := h.conj_u; rw [pow_two] at hg2
 have hefF : e * f ∈ F := F.mul_mem heF hfF
 have hFmem : ∀ m ∈ F, m = 1 ∨ m = e ∨ m = f ∨ m = e * f := by
  intro m hm; rcases h.cases (hFB hm) with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1
  ·exact Or.inl e1
  ·exact absurd (e1 ▸ hm) htF
  ·exact Or.inr (Or.inl e1)
  ·exact absurd (by
    have h1 := F.mul_mem hm heF
    rwa [e1, mul_assoc, ee, mul_one] at h1) htF
  ·exact Or.inr (Or.inr (Or.inl e1))
  ·exact absurd (by
    have h1 := F.mul_mem hm hfF
    rwa [e1, mul_assoc, ff, mul_one] at h1) htF
  ·exact Or.inr (Or.inr (Or.inr e1))
  ·exact absurd (by
    have h1 := F.mul_mem hm hefF; rw [e1] at h1
    simp only [mul_assoc, tt, tt', ee, ee', ff, ff', et, et', ft, ft', fe, fe', mul_one]
     at h1
    exact h1) htF
 have hinj : ∀ m m' : H, g * m * g⁻¹ = g * m' * g⁻¹ -> m = m' := fun _ _ e1 =>
  mul_left_cancel (mul_right_cancel e1)
 have hne1 : ∀ m : H, m ≠ 1 -> g * m * g⁻¹ ≠ 1 := fun m hm e1 =>
  hm (hinj m 1 (e1.trans (by group)))
 have hfe1 : f ≠ e := h.f_ne.1; have hef1 : e * f ≠ e := fun e1 => h.f_ne'.1 (mul_eq_left.mp e1)
 have hcyc : ∀ p q : H, g * e * g⁻¹ = p -> g * p * g⁻¹ = q -> g * q * g⁻¹ = e -> p ≠ e -> False :=
  fun p q h1 h2 h3 hp => by
   have h4 : g * g * g * e * (g * g * g)⁻¹ = e := by
    rw [show g * g * g * e * (g * g * g)⁻¹ = g * (g * (g * e * g⁻¹) * g⁻¹) * g⁻¹ by group, h1,
     h2, h3]
   have h5 := commute_of_cube_commute hgn (mul_inv_eq_iff_eq_mul.mp h4)
   exact hp (h1.symm.trans (by rw [h5, mul_inv_cancel_right]))
 have hfin : ∀ g₁ : H, g₁ * e * g₁⁻¹ = e -> g₁ * f * g₁⁻¹ = e * f -> g₁ * g₁ ∉ F -> False :=
  fun g₁ h1 h2 h3 =>
   h.false_of_fix h1 h2 (fun e1 => h3 (e1 ▸ F.one_mem)) (fun e1 => h3 (e1 ▸ heF))
 rcases hFmem _ (hgF e heF) with hge | hge | hge | hge
 ·exact hne1 e h.e_ne.1 hge
 ·rcases hFmem _ (hgF f hfF) with hgf | hgf | hgf | hgf
  ·exact hne1 f h.f_ne'.1 hgf
  ·exact hfe1 (hinj f e (hgf.trans hge.symm))
  ·have hK := h.mem_centralizer hge hgf
   exact hg2 (h.centralizer_sq hK ▸ F.one_mem)
  ·exact hfin g hge hgf hg2
 ·rcases hFmem _ (hgF f hfF) with hgf | hgf | hgf | hgf
  ·exact hne1 f h.f_ne'.1 hgf
  ·have hgef : g * (e * f) * g⁻¹ = e * f := by rw [conj_mul_mul, hge, hgf, fe]
   refine hfin (u * g * u⁻¹) ?_ ?_ ?_
   ·rw [show u * g * u⁻¹ * e * (u * g * u⁻¹)⁻¹ = u * (g * (u⁻¹ * e * u⁻¹⁻¹) * g⁻¹) * u⁻¹
     by group, hu2, hgef, hu1]
   ·rw [show u * g * u⁻¹ * f * (u * g * u⁻¹)⁻¹ = u * (g * (u⁻¹ * f * u⁻¹⁻¹) * g⁻¹) * u⁻¹
     by group, hu3, hge, h.conj_f]
   ·intro hm
    rcases hFmem _ hm with e1 | e1 | e1 | e1
    ·apply hg2
     rw [show g * g = u⁻¹ * (u * g * u⁻¹ * (u * g * u⁻¹)) * u⁻¹⁻¹ by group, e1]
     simp only [mul_one, mul_inv_cancel, inv_mul_cancel, inv_inv, F.one_mem]
    ·apply hg2
     rw [show g * g = u⁻¹ * (u * g * u⁻¹ * (u * g * u⁻¹)) * u⁻¹⁻¹ by group, e1, hu2]
     exact hefF
    ·apply hg2
     rw [show g * g = u⁻¹ * (u * g * u⁻¹ * (u * g * u⁻¹)) * u⁻¹⁻¹ by group, e1, hu3]
     exact heF
    ·apply hg2
     rw [show g * g = u⁻¹ * (u * g * u⁻¹ * (u * g * u⁻¹)) * u⁻¹⁻¹ by group, e1, hu4]
     exact hfF
  ·exact hfe1 (hinj f e (hgf.trans hge.symm))
  ·exact hcyc f (e * f) hge hgf (by rw [conj_mul_mul, hge, hgf, fe', ff, mul_one]) hfe1
 ·rcases hFmem _ (hgF f hfF) with hgf | hgf | hgf | hgf
  ·exact hne1 f h.f_ne'.1 hgf
  ·exact hcyc (e * f) f hge (by rw [conj_mul_mul, hge, hgf, mul_assoc, fe, ee'])
    hgf hef1
  ·have hgef : g * (e * f) * g⁻¹ = e := by rw [conj_mul_mul, hge, hgf, mul_assoc, ff, mul_one]
   have hu2' : u⁻¹ * e * u = e * f := by rw [<- hu2, inv_inv]
   have hu3' : u⁻¹ * f * u = e := by rw [<- hu3, inv_inv]
   refine hfin (u⁻¹ * g * u) ?_ ?_ ?_
   ·rw [show u⁻¹ * g * u * e * (u⁻¹ * g * u)⁻¹ = u⁻¹ * (g * (u * e * u⁻¹) * g⁻¹) * u by group,
     h.conj_e, hgf, hu3']
   ·rw [show u⁻¹ * g * u * f * (u⁻¹ * g * u)⁻¹ = u⁻¹ * (g * (u * f * u⁻¹) * g⁻¹) * u by group,
     h.conj_f, hgef, hu2']
   ·intro hm
    rcases hFmem _ hm with e1 | e1 | e1 | e1
    ·apply hg2
     rw [show g * g = u * (u⁻¹ * g * u * (u⁻¹ * g * u)) * u⁻¹ by group, e1]
     simp only [mul_one, mul_inv_cancel, F.one_mem]
    ·apply hg2
     rw [show g * g = u * (u⁻¹ * g * u * (u⁻¹ * g * u)) * u⁻¹ by group, e1, h.conj_e]
     exact hfF
    ·apply hg2
     rw [show g * g = u * (u⁻¹ * g * u * (u⁻¹ * g * u)) * u⁻¹ by group, e1, h.conj_f]
     exact hefF
    ·apply hg2
     rw [show g * g = u * (u⁻¹ * g * u * (u⁻¹ * g * u)) * u⁻¹ by group, e1, hu1]
     exact heF
  ·exact hfe1 (hinj f e (hgf.trans hge.symm))
theorem N8.exists_frame (h : N8 H x a B) (haB : a ∈ B) {u : H} (hu3 : u ^ 3 = 1)
  (hua : u * a * u⁻¹ ≠ a) (huat : u * a * u⁻¹ ≠ a * x ^ 4) :
  ∃ e f : H, (e = a ∨ e = a * x ^ 4) ∧ N8F H x a B u e f := by
 have hc := h.cfg; have hcen := hc.central; have htt := hc.t_mul_t
 have htt' : ∀ z : H, x ^ 4 * (x ^ 4 * z) = z := fun z => by rw [<- mul_assoc, htt, one_mul]
 have hct : ∀ c : H, c * x ^ 4 * c⁻¹ = x ^ 4 := fun c => by rw [hcen c, mul_inv_cancel_right]
 have hax : a ≠ 1 ∧ a ≠ x ^ 4 := by
  have h5 : a * x * a⁻¹ ≠ x := fun e1 => by
   rw [hc.conj, pow_succ] at e1; exact hc.t_ne_one (mul_eq_right.mp e1)
  exact ⟨fun e1 => h5 (by rw [e1]; group),
   fun e1 => h5 (by rw [e1, <- hcen x, mul_inv_cancel_right])⟩
 obtain ⟨a₁, ha₁⟩ : ∃ a₁ : H, a₁ = u * a * u⁻¹ := ⟨_, rfl⟩
 obtain ⟨a₂, ha₂⟩ : ∃ a₂ : H, a₂ = u * a₁ * u⁻¹ := ⟨_, rfl⟩
 rw [<- ha₁] at hua huat
 have ha₁B : a₁ ∈ B := ha₁ ▸ h.conj_mem u haB; have ha₂B : a₂ ∈ B := ha₂ ▸ h.conj_mem u ha₁B
 have hback : u⁻¹ * a₁ * u⁻¹⁻¹ = a := by rw [ha₁]; group
 have hback₂ : u⁻¹ * a₂ * u⁻¹⁻¹ = a₁ := by rw [ha₂]; group
 have ha₁1 : a₁ ≠ 1 := fun e1 => hax.1 (by rw [<- hback, e1]; group)
 have ha₁t : a₁ ≠ x ^ 4 := fun e1 => hax.2 (by rw [<- hback, e1, hct])
 have huat' : a₁ ≠ x ^ 4 * a := fun e1 => huat (e1.trans (hcen a).symm)
 have huuu : u * u * u = 1 := by rwa [pow_succ, pow_two] at hu3
 have hfwd : u * a₂ * u⁻¹ = a := by
  rw [ha₂, ha₁]
  calc u * (u * (u * a * u⁻¹) * u⁻¹) * u⁻¹ = (u * u * u) * a * (u * u * u)⁻¹ := by group
   _ = a := by rw [huuu, one_mul, inv_one, mul_one]
 rcases mem_eight_cases h.card h.sq h.t_mem haB ha₁B hc.t_ne_one hax.1 hax.2 ha₁1 ha₁t hua huat'
  ha₂B with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1
 ·exact absurd (by rw [<- hback₂, e1]; group) ha₁1
 ·exact absurd (by rw [<- hback₂, e1, hct]) ha₁t
 ·rw [e1, <- ha₁] at hfwd
  exact absurd hfwd hua
 ·rw [e1, conj_mul_mul, hct, <- ha₁] at hfwd
  exact absurd ((htt' a₁).symm.trans (by rw [hfwd])) huat'
 ·rw [e1] at hback₂
  exact absurd (hback₂.symm.trans hback) hua
 ·rw [e1, conj_mul_mul, hct, hback] at hback₂
  exact absurd hback₂.symm huat'
 ·exact ⟨a, a₁, Or.inl rfl, h, hu3, haB, hax, ha₁.symm, ha₂.symm.trans e1, hua, huat'⟩
 ·have hti : (x ^ 4)⁻¹ = x ^ 4 := inv_eq_of_mul_eq_one_left htt
  refine ⟨a * x ^ 4, a₁ * x ^ 4, Or.inr rfl, h, hu3, B.mul_mem haB h.t_mem, ⟨fun e2 => ?_,
   fun e2 => hax.1 (mul_eq_right.mp e2)⟩, ?_, ?_, fun e2 => hua (mul_right_cancel e2),
   fun e2 => ?_⟩
  ·exact hax.2 ((eq_inv_of_mul_eq_one_left e2).trans hti)
  ·rw [conj_mul_of_central hcen, <- ha₁]
  ·rw [conj_mul_of_central hcen, <- ha₂, e1, <- hcen (a * a₁), mul_assoc, htt, mul_one,
    mul_assoc a, <- mul_assoc (x ^ 4), <- hcen a₁, mul_assoc a₁, htt, mul_one]
  ·rw [hcen a, htt'] at e2
   apply huat
   calc a₁ = a₁ * (x ^ 4 * x ^ 4) := by rw [htt, mul_one]
    _ = a * x ^ 4 := by rw [<- mul_assoc, e2]
theorem N8F.twist (h : N8F H x a B u e f) (hea : e = a ∨ e = a * x ^ 4) :
  N8F H x a B (x ^ 2 * u * (x ^ 2)⁻¹) e (x ^ 4 * f) := by
 obtain ⟨⟨tt, tt'⟩, ⟨ee, ee'⟩, ⟨ff, ff'⟩, ⟨et, et'⟩, ⟨ft, ft'⟩, ⟨fe, fe'⟩⟩ := h.rules
 have hc := h.base.cfg; have hcen := hc.central; have hct := h.conj_t
 have hxe : x * e * x⁻¹ = x ^ 4 * e := by
  rcases hea with e1 | e1
  ·rw [e1, hc.x_conj_a, hcen a]
  ·rw [e1, conj_mul_of_central hcen, hc.x_conj_a, mul_assoc, tt, mul_one, hcen a, tt']
 have hxie : x⁻¹ * e * x⁻¹⁻¹ = x ^ 4 * e := by
  have e1 : x * (x ^ 4 * e) * x⁻¹ = e := by rw [conj_mul_mul, hct, hxe, tt']
  rw [<- e1]; nth_rewrite 2 [e1]; group
 have hfa : f ≠ a ∧ f ≠ a * x ^ 4 := by
  rcases hea with e1 | e1
  ·exact ⟨e1 ▸ h.f_ne.1, fun e2 => h.f_ne.2 (by rw [e2, e1, hcen a])⟩
  ·exact ⟨fun e2 => h.f_ne.2 (by rw [e2, e1, hcen a, tt']), e1 ▸ h.f_ne.1⟩
 have hxf : x * f * x⁻¹ = e * f ∨ x * f * x⁻¹ = x ^ 4 * (e * f) := by
  have hback : ∀ b : H, x * f * x⁻¹ = b -> f = x⁻¹ * b * x⁻¹⁻¹ := fun b hb => by
   rw [<- hb]; group
  rcases h.cases (h.base.conj_mem x h.f_mem) with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1
  ·exact absurd ((hback _ e1).trans (by group)) h.f_ne'.1
  ·exact absurd ((hback _ e1).trans (hct _)) h.f_ne'.2
  ·exact absurd ((hback _ e1).trans hxie) h.f_ne.2
  ·exact absurd ((hback _ e1).trans (by rw [conj_mul_mul, hct, hxie, tt'])) h.f_ne.1
  ·rcases hc.eq_of_conj_x (h.base.sq f h.f_mem) h.f_ne'.1 h.f_ne'.2 (Or.inl e1) with e2 | e2
   exacts [absurd e2 hfa.1, absurd e2 hfa.2]
  ·rcases hc.eq_of_conj_x (h.base.sq f h.f_mem) h.f_ne'.1 h.f_ne'.2
    (Or.inr (e1.trans (hcen f).symm)) with e2 | e2
   exacts [absurd e2 hfa.1, absurd e2 hfa.2]
  ·exact Or.inl e1
  ·exact Or.inr e1
 obtain ⟨y, hy⟩ : ∃ y : H, y = x ^ 2 := ⟨_, rfl⟩; rw [<- hy]
 have hye : y * e * y⁻¹ = e := by rw [hy, sq_conj, hxe, conj_mul_mul, hct, hxe, tt']
 have hyf : y * f * y⁻¹ = x ^ 4 * f := by
  rw [hy, sq_conj]; rcases hxf with e1 | e1
  ·rw [e1, conj_mul_mul, hxe, e1]
   simp only [mul_assoc, tt, tt', ee, ee', ff, ff', et, et', ft, ft', fe, fe']
  ·rw [e1, conj_mul_mul, conj_mul_mul, hct, hxe, e1]
   simp only [mul_assoc, tt, tt', ee, ee', ff, ff', et, et', ft, ft', fe, fe']
 have hyie : y⁻¹ * e * y⁻¹⁻¹ = e := by
  have e1 : y⁻¹ * (y * e * y⁻¹) * y⁻¹⁻¹ = e := by group
  rwa [hye] at e1
 have hyif : y⁻¹ * (x ^ 4 * f) * y⁻¹⁻¹ = f := by
  have e1 : y⁻¹ * (y * f * y⁻¹) * y⁻¹⁻¹ = f := by group
  rwa [hyf] at e1
 refine ⟨h.base, by rw [conj_pow, h.u3, mul_one, mul_inv_cancel], h.e_mem, h.e_ne, ?_, ?_,
  fun e1 => h.f_ne.2 ?_, fun e1 => h.f_ne.1 (mul_left_cancel e1)⟩
 ·rw [show y * u * y⁻¹ * e * (y * u * y⁻¹)⁻¹ = y * (u * (y⁻¹ * e * y⁻¹⁻¹) * u⁻¹) * y⁻¹ by group,
   hyie, h.conj_e, hyf]
 ·rw [show y * u * y⁻¹ * (x ^ 4 * f) * (y * u * y⁻¹)⁻¹ =
   y * (u * (y⁻¹ * (x ^ 4 * f) * y⁻¹⁻¹) * u⁻¹) * y⁻¹ by group, hyif, h.conj_f, conj_mul_mul,
   hye, hyf]
 ·rw [<- e1, tt']
theorem O8Cfg.normal_four_of_normal_eight (hc : O8Cfg H x a) (hd : Dbl H (x ^ 4))
  (hy : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hxO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (B : Subgroup H) (hBn : B.Normal)
  (hB : Nat.card B = 8) (hB2 : ∀ b ∈ B, b ^ 2 = 1) (ht : x ^ 4 ∈ B) (g : H) :
  g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * x ^ 4 := by
 have hN : N8 H x a B := ⟨hc, hy, hxO, hBn, hB, hB2, ht⟩
 obtain ⟨haB, hall | ⟨u, hu3, hua, huat⟩⟩ := hN.mem_and_exists_three
 ·exact hall g
 exfalso
 obtain ⟨e, f, hea, hF⟩ := hN.exists_frame haB hu3 hua huat
 obtain ⟨F, g', hFB, htF, heF, hfF, ⟨n, hgn⟩, hgF, hg2⟩ := hd B hBn
  (IsPGroup.of_card (n := 3) (by rw [hB]; norm_num)) ht e f hF.e_mem hF.f_mem
  (hB2 e hF.e_mem) (hB2 f hF.f_mem) (hN.comm hF.e_mem hF.f_mem) hF.e_ne.2
 rcases hfF with hfF | hfF
 ·exact hF.false_of_normalizes F hFB htF heF hfF hgn hgF hg2
 ·rw [hc.central f] at hfF
  exact (hF.twist hea).false_of_normalizes F hFB htF heF hfF hgn hgF hg2
end O8c

-- ===== O8g =====

section O8g
theorem mem_zpowers_four_cases {G : Type*} [Group G] {i t w : G} (hii : i * i = t)
  (htt : t * t = 1) (hw : w ∈ Subgroup.zpowers i) : w = 1 ∨ w = i ∨ w = t ∨ w = t * i := by
 obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
 have h2 : i ^ (2 : ℤ) = t := by rw [zpow_ofNat, pow_two, hii]
 have h4 : i ^ (4 : ℤ) = 1 := by
  rw [show (4 : ℤ) = 2 + 2 by norm_num, zpow_add, h2, htt]
 have h0 := Int.emod_nonneg k (by norm_num : (4 : ℤ) ≠ 0)
 have h1 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 4)
 rw [<- Int.mul_ediv_add_emod k 4, zpow_add, zpow_mul, h4, one_zpow, one_mul]; interval_cases k % 4
 ·exact Or.inl (zpow_zero i)
 ·exact Or.inr (Or.inl (zpow_one i))
 ·exact Or.inr (Or.inr (Or.inl h2))
 ·exact Or.inr (Or.inr (Or.inr (by
   rw [show (3 : ℤ) = 2 + 1 by norm_num, zpow_add, h2, zpow_one])))
theorem exists_eq_inv_mul_conj {G : Type*} [Group G] [Finite G] {D D₁ : Subgroup G} {x t : G}
    (hlt : D₁ < D) (ht : t ∈ D) (hmap : ∀ p ∈ D, p⁻¹ * (x * p * x⁻¹) ∈ D₁)
    (hfix : ∀ p ∈ D, x * p * x⁻¹ = p -> p = 1 ∨ p = t) {e : G} (he : e ∈ D₁) :
    ∃ p ∈ D, e = p⁻¹ * (x * p * x⁻¹) := by
  classical
  have : Fintype D := Fintype.ofFinite D; have : Fintype D₁ := Fintype.ofFinite D₁
  obtain ⟨f, hf⟩ : ∃ f : D -> D₁, ∀ p : D, (f p : G) = (p : G)⁻¹ * (x * p * x⁻¹) :=
    ⟨fun p => ⟨_, hmap p p.2⟩, fun _ => rfl⟩
  have hfib : ∀ b ∈ Finset.univ.image f, (Finset.univ.filter fun p => f p = b).card ≤ 2 := by
    intro b hb; obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hb
    refine (Finset.card_le_card (t := {p, ⟨t * p, D.mul_mem ht p.2⟩}) ?_).trans Finset.card_le_two
    intro p' hp'
    have h1 : (p' : G)⁻¹ * (x * p' * x⁻¹) = (p : G)⁻¹ * (x * p * x⁻¹) := by
      rw [<- hf, <- hf, (Finset.mem_filter.mp hp').2]
    have h2 : x * (p' * (p : G)⁻¹) * x⁻¹ = p' * (p : G)⁻¹ := by
      calc x * (p' * (p : G)⁻¹) * x⁻¹
          = p' * ((p' : G)⁻¹ * (x * p' * x⁻¹)) * ((p : G)⁻¹ * (x * p * x⁻¹))⁻¹ * (p : G)⁻¹ := by
            group
        _ = p' * (p : G)⁻¹ := by rw [h1]; group
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hfix _ (D.mul_mem p'.2 (D.inv_mem p.2)) h2 with h3 | h3
    · exact Or.inl (Subtype.ext (mul_inv_eq_one.mp h3))
    · exact Or.inr (Subtype.ext (mul_inv_eq_iff_eq_mul.mp h3))
  have h1 := Finset.card_le_mul_card_image (Finset.univ : Finset D) 2 hfib
  have h2 := two_mul_card_le_of_lt hlt
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h2; rw [Finset.card_univ] at h1
  have h3 : (Finset.univ.image f).card = Fintype.card D₁ :=
    le_antisymm (Finset.card_le_univ _) (by omega)
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp
    (Finset.eq_univ_of_card _ h3 ▸ Finset.mem_univ (⟨e, he⟩ : D₁))
  exact ⟨p, p.2, by rw [<- hf, hp]⟩
theorem commute_inv_mul_of_conj_eq {G : Type*} [Group G] {g q z : G}
  (h : g * z * g⁻¹ = q * z * q⁻¹) : q⁻¹ * g * z = z * (q⁻¹ * g) := by
 calc q⁻¹ * g * z = q⁻¹ * (g * z * g⁻¹) * g := by group
  _ = q⁻¹ * (q * z * q⁻¹) * g := by rw [h]
  _ = z * (q⁻¹ * g) := by group
theorem conj_eq_of_pow_three {G : Type*} [Group G] {w c : G} (hw : w ^ 3 = 1)
  (h : w * c * w⁻¹ = c ∨ w * c * w⁻¹ = c⁻¹) : w * c * w⁻¹ = c := by
 rcases h with h | h
 ·exact h
 ·have h' : w * c⁻¹ * w⁻¹ = c := by
   calc w * c⁻¹ * w⁻¹ = (w * c * w⁻¹)⁻¹ := by group
    _ = c := by rw [h, inv_inv]
  have hwww : w * w * w = 1 := by rwa [pow_succ, pow_two] at hw
  have h3 : w * (w * (w * c * w⁻¹) * w⁻¹) * w⁻¹ = c := by
   calc w * (w * (w * c * w⁻¹) * w⁻¹) * w⁻¹ = w * w * w * c * (w * w * w)⁻¹ := by group
    _ = c := by rw [hwww, one_mul, inv_one, mul_one]
  rw [h, h', h] at h3; rw [h, h3]
variable {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {x a c : H} {Q : Subgroup H}
  {u i j : H}

theorem O8Cfg.mem_zpowers_cases (hc : O8Cfg H x a) {K : Subgroup H} (hxK : x ∉ K) {p : H}
  (hp : p ∈ Subgroup.zpowers x) (hpK : p ∈ K) :
  p = 1 ∨ p = x ^ 2 ∨ p = x ^ 4 ∨ p = x ^ 4 * x ^ 2 := by
 have hfin : IsOfFinOrder x := orderOf_pos_iff.mp (by rw [hc.ord]; norm_num)
 obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hfin.mem_powers_iff_mem_zpowers.mpr hp)
 rw [<- pow_mod_orderOf, hc.ord] at hpK ⊢
 have hn : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
 have hodd : ∀ k m : ℕ, x ^ k ∈ K -> k * m % 8 = 1 -> False := fun k m hk hkm => hxK (by
  have h1 := K.pow_mem hk m
  rwa [<- pow_mul, <- pow_mod_orderOf, hc.ord, hkm, pow_one] at h1)
 interval_cases n % 8
 ·exact Or.inl (pow_zero x)
 ·exact (hodd 1 1 hpK rfl).elim
 ·exact Or.inr (Or.inl rfl)
 ·exact (hodd 3 3 hpK rfl).elim
 ·exact Or.inr (Or.inr (Or.inl rfl))
 ·exact (hodd 5 5 hpK rfl).elim
 ·exact Or.inr (Or.inr (Or.inr (by rw [<- pow_add])))
 ·exact (hodd 7 7 hpK rfl).elim
theorem O8Cfg.c_facts (hc : O8Cfg H x a) (hy : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  (hcy : c = x ^ 2 ∨ c = x ^ 2 * a) :
  c * c = x ^ 4 ∧ c * a = a * c ∧ c ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧ a * x ^ 2 = x ^ 2 * a := by
 have hx8 := hc.pow_eight; have haa : a * a = 1 := by rw [<- pow_two]; exact hc.sq
 have hyy : x ^ 2 * x ^ 2 = x ^ 4 := by rw [<- pow_add]
 have hay : a * x ^ 2 = x ^ 2 * a := by
  have h1 : a * x ^ 2 * a⁻¹ = x ^ 2 := by
   rw [<- conj_pow, hc.conj, <- pow_mul, show 5 * 2 = 8 + 2 by norm_num, pow_add, hx8, one_mul]
  exact mul_inv_eq_iff_eq_mul.mp h1
 rcases hcy with rfl | rfl
 ·exact ⟨hyy, hay.symm, hy, hay⟩
 ·refine ⟨?_, ?_, Subgroup.mul_mem _ hy hc.a_mem, hay⟩
  ·rw [mul_assoc, <- mul_assoc a, hay, mul_assoc, haa, mul_one, hyy]
  ·rw [mul_assoc, haa, mul_one, <- mul_assoc, hay, mul_assoc, haa, mul_one]
structure ZQ (H : Type) [Group H] (x a c : H) (Q : Subgroup H) (u i j : H) : Prop where
 cfg : O8Cfg H x a
 sqO : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)
 xO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)
 normal : Q.Normal
 le : Q ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)
 c_eq : c = x ^ 2 ∨ c = x ^ 2 * a
 cls : ∀ g : H, g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹
 comm : ∀ q ∈ Q, c * q = q * c
 i_eq : i = c⁻¹ * a
 i_mem : i ∈ Q
 mem : ∀ q ∈ Q, q = 1 ∨ q = x ^ 4 ∨ q = i ∨ q = x ^ 4 * i ∨ q = j ∨ q = x ^ 4 * j ∨
  q = i * j ∨ q = x ^ 4 * (i * j)
 ji : j * i = x ^ 4 * (i * j)
 u3 : u ^ 3 = 1
 conj_i : u * i * u⁻¹ = j
 conj_j : u * j * u⁻¹ = i * j
theorem ZQ.c_rules (h : ZQ H x a c Q u i j) :
  c * c = x ^ 4 ∧ c⁻¹ = x ^ 4 * c ∧ c * a = a * c ∧ c ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
 obtain ⟨h1, h2, h3, -⟩ := h.cfg.c_facts h.sqO h.c_eq
 refine ⟨h1, inv_eq_of_mul_eq_one_left ?_, h2, h3⟩; rw [mul_assoc, h1, h.cfg.t_mul_t]
theorem ZQ.rules (h : ZQ H x a c Q u i j) :
  (x ^ 4 * x ^ 4 = 1 ∧ ∀ z : H, x ^ 4 * (x ^ 4 * z) = z) ∧
  (i * i = x ^ 4 ∧ ∀ z : H, i * (i * z) = x ^ 4 * z) ∧
  (j * j = x ^ 4 ∧ ∀ z : H, j * (j * z) = x ^ 4 * z) ∧
  (i * x ^ 4 = x ^ 4 * i ∧ ∀ z : H, i * (x ^ 4 * z) = x ^ 4 * (i * z)) ∧
  (j * x ^ 4 = x ^ 4 * j ∧ ∀ z : H, j * (x ^ 4 * z) = x ^ 4 * (j * z)) ∧
  (j * i = x ^ 4 * (i * j) ∧ ∀ z : H, j * (i * z) = x ^ 4 * (i * (j * z))) := by
 have hcen := h.cfg.central; have htt := h.cfg.t_mul_t; obtain ⟨hcc, -, hca, -⟩ := h.c_rules
 have haa : a * a = 1 := by rw [<- pow_two]; exact h.cfg.sq
 have hac : a * c⁻¹ = c⁻¹ * a := (Commute.inv_right (show Commute a c from hca.symm)).eq
 have hii : i * i = x ^ 4 := by
  rw [h.i_eq]
  calc c⁻¹ * a * (c⁻¹ * a) = c⁻¹ * (a * c⁻¹) * a := by group
   _ = (c * c)⁻¹ * (a * a) := by rw [hac]; group
   _ = x ^ 4 := by rw [hcc, haa, mul_one]; exact inv_eq_of_mul_eq_one_left htt
 have hjj : j * j = x ^ 4 := by
  rw [<- h.conj_i]
  calc u * i * u⁻¹ * (u * i * u⁻¹) = u * (i * i) * u⁻¹ := by group
   _ = x ^ 4 := by rw [hii, hcen u, mul_inv_cancel_right]
 exact ⟨⟨htt, fun z => by rw [<- mul_assoc, htt, one_mul]⟩,
  ⟨hii, fun z => by rw [<- mul_assoc, hii]⟩, ⟨hjj, fun z => by rw [<- mul_assoc, hjj]⟩,
  ⟨hcen i, fun z => by rw [<- mul_assoc, hcen i, mul_assoc]⟩,
  ⟨hcen j, fun z => by rw [<- mul_assoc, hcen j, mul_assoc]⟩,
  ⟨h.ji, fun z => by rw [<- mul_assoc, h.ji, mul_assoc, mul_assoc]⟩⟩
theorem ZQ.inv (h : ZQ H x a c Q u i j) :
  i⁻¹ = x ^ 4 * i ∧ j⁻¹ = x ^ 4 * j ∧ (i * j)⁻¹ = x ^ 4 * (i * j) ∧ (x ^ 4)⁻¹ = x ^ 4 := by
 have hr := h.rules
 refine ⟨inv_eq_of_mul_eq_one_left ?_, inv_eq_of_mul_eq_one_left ?_,
  inv_eq_of_mul_eq_one_left ?_, inv_eq_of_mul_eq_one_left hr.1.1⟩ <;>
 simp only [mul_assoc, hr]
theorem ZQ.conj_t (h : ZQ H x a c Q u i j) (g : H) : g * x ^ 4 * g⁻¹ = x ^ 4 := by
 rw [h.cfg.central g, mul_inv_cancel_right]
theorem ZQ.j_mem (h : ZQ H x a c Q u i j) : j ∈ Q :=
 h.conj_i ▸ h.normal.conj_mem i h.i_mem u
theorem ZQ.not_comm (h : ZQ H x a c Q u i j) : i * j ≠ j * i := fun e =>
 h.cfg.t_ne_one (mul_eq_right.mp (h.ji.symm.trans e.symm))
theorem ZQ.conj_u (h : ZQ H x a c Q u i j) :
  u * (i * j) * u⁻¹ = i ∧ u⁻¹ * i * u⁻¹⁻¹ = i * j ∧ u⁻¹ * j * u⁻¹⁻¹ = i ∧
   u⁻¹ * (i * j) * u⁻¹⁻¹ = j := by
 have hr := h.rules
 have h1 : u * (i * j) * u⁻¹ = i := by
  rw [conj_mul_mul u i j, h.conj_i, h.conj_j]; simp only [mul_assoc, hr]
 have hback : ∀ p q : H, u * p * u⁻¹ = q -> u⁻¹ * q * u⁻¹⁻¹ = p := fun p q e => by
  rw [<- e]; group
 exact ⟨h1, hback _ _ h1, hback _ _ h.conj_i, hback _ _ h.conj_j⟩
theorem ZQ.mem_centralizer (h : ZQ H x a c Q u i j) {d : H} (hi : d * i = i * d)
  (hj : d * j = j * d) : d ∈ Subgroup.centralizer (Q : Set H) := by
 have ht : Commute d (x ^ 4) := h.cfg.central d; have hi' : Commute d i := hi
 have hj' : Commute d j := hj; refine Subgroup.mem_centralizer_iff.mpr fun q hq => ?_
 rcases h.mem q hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 exacts [(Commute.one_left d).eq, ht.symm.eq, hi'.symm.eq, (ht.mul_right hi').symm.eq,
  hj'.symm.eq, (ht.mul_right hj').symm.eq, (hi'.mul_right hj').symm.eq,
  (ht.mul_right (hi'.mul_right hj')).symm.eq]
theorem ZQ.exists_mul_mem (h : ZQ H x a c Q u i j) {g : H}
  (hgi : g * i * g⁻¹ = i ∨ g * i * g⁻¹ = x ^ 4 * i)
  (hgj : g * j * g⁻¹ = j ∨ g * j * g⁻¹ = x ^ 4 * j) :
  ∃ q ∈ Q, q⁻¹ * g ∈ Subgroup.centralizer (Q : Set H) := by
 have hr := h.rules; obtain ⟨hi, hj, hk, -⟩ := h.inv; have hiQ := h.i_mem; have hjQ := h.j_mem
 rcases hgi with e1 | e1 <;> rcases hgj with e2 | e2
 ·exact ⟨1, Q.one_mem, h.mem_centralizer (commute_inv_mul_of_conj_eq (by rw [e1]; group))
   (commute_inv_mul_of_conj_eq (by rw [e2]; group))⟩
 ·refine ⟨i, hiQ, h.mem_centralizer (commute_inv_mul_of_conj_eq (by rw [e1]; group))
   (commute_inv_mul_of_conj_eq ?_)⟩
  rw [e2, hi]; simp only [mul_assoc, hr]
 ·refine ⟨j, hjQ, h.mem_centralizer (commute_inv_mul_of_conj_eq ?_)
   (commute_inv_mul_of_conj_eq (by rw [e2]; group))⟩
  rw [e1, hj]; simp only [mul_assoc, hr, mul_one]
 ·refine ⟨i * j, Q.mul_mem hiQ hjQ, h.mem_centralizer (commute_inv_mul_of_conj_eq ?_)
   (commute_inv_mul_of_conj_eq ?_)⟩
  ·rw [e1, hk]
   simp only [mul_assoc, hr]
  ·rw [e2, hk]
   simp only [mul_assoc, hr]
theorem ZQ.conj_of_mem (h : ZQ H x a c Q u i j) {o : H} (ho : o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) :
  (o * i * o⁻¹ = i ∨ o * i * o⁻¹ = x ^ 4 * i) ∧
   (o * j * o⁻¹ = j ∨ o * j * o⁻¹ = x ^ 4 * j) := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have hcen := h.cfg.central; have htt := h.cfg.t_mul_t; obtain ⟨-, hci, -, -⟩ := h.c_rules
 have hi : ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * i * o⁻¹ = i ∨ o * i * o⁻¹ = x ^ 4 * i := by
  intro o ho
  have e : o * i * o⁻¹ = (o * c * o⁻¹)⁻¹ * (o * a * o⁻¹) := by
   rw [h.i_eq]; group
  rw [e]
  rcases h.cls o with e1 | e1 <;> rcases h.cfg.conj_a_of_mem ho with e2 | e2 <;> rw [e1, e2]
  ·exact Or.inl h.i_eq.symm
  ·right
   rw [h.i_eq, <- mul_assoc, hcen]
  ·right
   rw [h.i_eq, inv_inv, hci, <- mul_assoc, <- mul_assoc, htt, one_mul]
  ·left
   rw [h.i_eq, inv_inv, hci, <- mul_assoc, hcen, mul_assoc]
 refine ⟨hi o ho, ?_⟩
 have ho' : u⁻¹ * o * u ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by simpa using hOn.conj_mem o ho u⁻¹
 have e : o * j * o⁻¹ = u * ((u⁻¹ * o * u) * i * (u⁻¹ * o * u)⁻¹) * u⁻¹ := by
  rw [<- h.conj_i]; group
 rw [e]; rcases hi _ ho' with e1 | e1 <;> rw [e1]
 ·exact Or.inl h.conj_i
 ·right
  rw [conj_mul_mul u, h.conj_t, h.conj_i]
theorem ZQ.conj_x (h : ZQ H x a c Q u i j) :
  (x * i * x⁻¹ = i ∨ x * i * x⁻¹ = x ^ 4 * i) ∧
   (x * j * x⁻¹ = i * j ∨ x * j * x⁻¹ = x ^ 4 * (i * j)) := by
 have hr := h.rules; have hcen := h.cfg.central; have hct := h.conj_t
 obtain ⟨-, -, -, hay⟩ := h.cfg.c_facts h.sqO h.c_eq
 have hxy : x * (x ^ 2)⁻¹ * x⁻¹ = (x ^ 2)⁻¹ := by
  rw [((Commute.refl x).pow_right 2).inv_right.eq, mul_inv_cancel_right]
 have hi : x * i * x⁻¹ = i ∨ x * i * x⁻¹ = x ^ 4 * i := by
  rcases h.c_eq with e | e
  ·right
   rw [h.i_eq, e, conj_mul_mul x, hxy, h.cfg.x_conj_a, <- mul_assoc, hcen]
  ·left
   have e1 : i = (x ^ 2)⁻¹ := by
    rw [h.i_eq, e, mul_inv_rev, mul_assoc,
     <- (Commute.inv_right (show Commute a (x ^ 2) from hay)).eq, inv_mul_cancel_left]
   rw [e1]; exact hxy
 refine ⟨hi, ?_⟩; obtain ⟨o, ho⟩ : ∃ o : H, o = x * u * x⁻¹ * u := ⟨_, rfl⟩
 have hoO : o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
  ho ▸ (h.cfg.gc.three_elements h.sqO h.xO).2.1 u h.u3
 have e : x * j * x⁻¹ = o * (u⁻¹ * (x * i * x⁻¹) * u⁻¹⁻¹) * o⁻¹ := by
  rw [<- h.conj_i, ho]; group
 obtain ⟨hoi, hoj⟩ := h.conj_of_mem hoO; obtain ⟨-, hu2, -, -⟩ := h.conj_u; rw [e]
 rcases hi with e1 | e1 <;> rcases hoi with e2 | e2 <;> rcases hoj with e3 | e3 <;>
  simp only [e1, e2, e3, conj_mul_mul, hct, hu2] <;>
  simp only [mul_assoc, hr, true_or, or_true]
theorem ZQ.exists_inverting (h : ZQ H x a c Q u i j) :
  ∃ p ∈ Subgroup.centralizer (Q : Set H), p ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧ p * c * p⁻¹ = c⁻¹ := by
 obtain ⟨hcc, -, -, -⟩ := h.c_rules; by_contra hcon
 push Not at hcon
 have hO : ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * c = c * o := by
  intro o ho; by_contra hne
  have e1 : o * c * o⁻¹ = c⁻¹ :=
   (h.cls o).resolve_left fun e => hne (mul_inv_eq_iff_eq_mul.mp e)
  obtain ⟨hoi, hoj⟩ := h.conj_of_mem ho; obtain ⟨q, hq, hd⟩ := h.exists_mul_mem hoi hoj
  refine hcon _ hd (Subgroup.mul_mem _ (Subgroup.inv_mem _ (h.le hq)) ho) ?_
  calc q⁻¹ * o * c * (q⁻¹ * o)⁻¹ = q⁻¹ * (o * c * o⁻¹) * q := by group
   _ = c⁻¹ := by
    rw [e1, mul_assoc, (Commute.inv_left (show Commute c q from h.comm q hq)).eq,
     inv_mul_cancel_left]
 have hc4 : c ^ 2 ^ 2 = 1 := by
  rw [show 2 ^ 2 = 2 + 2 by norm_num, pow_add, pow_two, hcc, h.cfg.t_mul_t]
 have hord : orderOf c = 4 := orderOf_eq_prime_pow (p := 2) (n := 1)
  (by rw [pow_one, pow_two, hcc]; exact h.cfg.t_ne_one) hc4
 exact h.cfg.gc.false_of_orderOf_four_of_class h.cfg.x_ne_one h.sqO hord hO h.cls
  (h.cfg.gc.commute_of_class_le_two h.sqO hc4 hO h.cls)
theorem ZQ.commute_three_c (h : ZQ H x a c Q u i j) {w : H} (hw : w ^ 3 = 1) : w * c = c * w :=
 mul_inv_eq_iff_eq_mul.mp (conj_eq_of_pow_three hw (h.cls w))
theorem ZQ.commute_three (h : ZQ H x a c Q u i j)
  (h1 : ∀ w : H, w ^ 3 = 1 -> ∀ e ∈ Subgroup.centralizer (Q : Set H), e ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) →
   e * c = c * e -> w * e = e * w) {w : H} (hw : w ^ 3 = 1) {p : H}
  (hp : p ∈ Subgroup.centralizer (Q : Set H)) (hpO : p ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) : w * p = p * w := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have hQn := h.normal
 have hCn : (Subgroup.centralizer (Q : Set H)).Normal := normal_centralizer_of_normal Q
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have hO2 : IsPGroup 2 ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) := normalPCore_isPGroup 2
 by_cases hpc : p * c = c * p
 ·exact h1 w hw p hp hpO hpc
 have hwc := h.commute_three_c hw
 have e1 : p * c * p⁻¹ = c⁻¹ := (h.cls p).resolve_left fun e => hpc (mul_inv_eq_iff_eq_mul.mp e)
 obtain ⟨m, hm⟩ : ∃ m : H, m = p⁻¹ * (w * p * w⁻¹) := ⟨_, rfl⟩
 have hmC : m ∈ Subgroup.centralizer (Q : Set H) :=
  hm ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ hp) (hCn.conj_mem p hp w)
 have hmO : m ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
  hm ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ hpO) (hOn.conj_mem p hpO w)
 have hmc : m * c = c * m := by
  have e2 : m * c * m⁻¹ = c := by
   calc m * c * m⁻¹ = p⁻¹ * (w * (p * (w⁻¹ * c * w) * p⁻¹) * w⁻¹) * p := by rw [hm]; group
    _ = p⁻¹ * (w * (p * c * p⁻¹) * w⁻¹) * p := by
     rw [show w⁻¹ * c * w = c by rw [mul_assoc, <- hwc, inv_mul_cancel_left]]
    _ = p⁻¹ * (w * c * w⁻¹)⁻¹ * p := by rw [e1]; group
    _ = p⁻¹ * (p * c * p⁻¹) * p := by rw [mul_inv_eq_iff_eq_mul.mpr hwc, e1]
    _ = c := by group
  exact mul_inv_eq_iff_eq_mul.mp e2
 obtain ⟨k, hk⟩ := hO2 ⟨m, hmO⟩
 have hm1 := eq_one_of_conj_eq_mul_of_pow_three hw (d := p) (c := m) (by rw [hm]; group)
  (h1 w hw m hmC hmO hmc) (k := k) (by simpa using congrArg Subtype.val hk)
 have h4 : w * p * w⁻¹ = p := by
  calc w * p * w⁻¹ = p * m := by rw [hm]; group
   _ = p := by rw [hm1, mul_one]
 exact mul_inv_eq_iff_eq_mul.mp h4
theorem ZQ.centralizer_le (h : ZQ H x a c Q u i j)
  (h3 : ∀ w : H, w ^ 3 = 1 -> ∀ p ∈ Subgroup.centralizer (Q : Set H), p ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) →
   w * p = p * w) : Subgroup.centralizer (Q : Set H) ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 have hQn := h.normal
 have hCn : (Subgroup.centralizer (Q : Set H)).Normal := normal_centralizer_of_normal Q
 have hO2 : IsPGroup 2 ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) := normalPCore_isPGroup 2
 have hn3 : ¬ 3 ∣ Nat.card (Subgroup.centralizer (Q : Set H)) := fun hd => by
  obtain ⟨⟨w, hwC⟩, hw⟩ := exists_prime_orderOf_dvd_card'
   (G := Subgroup.centralizer (Q : Set H)) 3 hd
  have hw' : orderOf w = 3 := by rwa [Subgroup.orderOf_mk] at hw
  have hw3 : w ^ 3 = 1 := hw' ▸ pow_orderOf_eq_one w
  have hwO : ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), w * o = o * w := by
   intro o ho; obtain ⟨hoi, hoj⟩ := h.conj_of_mem ho
   obtain ⟨q, hq, hd⟩ := h.exists_mul_mem hoi hoj
   have e1 := h3 w hw3 _ hd (Subgroup.mul_mem _ (Subgroup.inv_mem _ (h.le hq)) ho)
   have e2 : w * q = q * w := (Subgroup.mem_centralizer_iff.mp hwC q hq).symm
   calc w * o = w * q * (q⁻¹ * o) := by group
    _ = q * (w * (q⁻¹ * o)) := by rw [e2, mul_assoc]
    _ = q * (q⁻¹ * o * w) := by rw [e1]
    _ = o * w := by group
  obtain ⟨k, hk⟩ := hO2 ⟨w, h.cfg.mem_of_centralizes hwO⟩
  have h1 := eq_one_of_pow_two_pow_of_pow_three_pow (m := k) (k := 1)
   (by simpa using congrArg Subtype.val hk) (by rw [pow_one]; exact hw3)
  rw [h1, orderOf_one] at hw'; omega
 refine le_normalPCore hCn (IsPGroup.of_card
  (n := (Nat.card (Subgroup.centralizer (Q : Set H))).primeFactorsList.length)
  (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_))
 intro d hd hdvd
 rcases h.cfg.gc.primes d hd (hdvd.trans (Subgroup.card_subgroup_dvd_card _)) with e | e
 ·exact e
 ·exact absurd (e ▸ hdvd) hn3
theorem ZQ.exists_conj (h : ZQ H x a c Q u i j)
  (hCO : Subgroup.centralizer (Q : Set H) ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  (hu : ∀ p ∈ Subgroup.centralizer (Q : Set H), u * p = p * u) {p : H}
  (hp : p ∈ Subgroup.centralizer (Q : Set H)) :
  ∃ d ∈ Subgroup.centralizer (Q : Set H), x * p * x⁻¹ = d * p * d⁻¹ := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have hr := h.rules; have hQn := h.normal
 have hCn : (Subgroup.centralizer (Q : Set H)).Normal := normal_centralizer_of_normal Q
 have hO2 : IsPGroup 2 ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) := normalPCore_isPGroup 2
 have hct := h.conj_t; have hcen := h.cfg.central; obtain ⟨hu1, hu2, hu3, -⟩ := h.conj_u
 obtain ⟨k, hk⟩ := hO2 ⟨p, hCO hp⟩
 obtain ⟨g, hgp, hgu⟩ := exists_commute_conj_inv_of_rational h.cfg.gc.rat (u := u) (c := p)
  (hu p hp) (a := 1) (b := k) (by rw [pow_one]; exact h.u3)
  (by simpa using congrArg Subtype.val hk)
 obtain ⟨g', hg'p, hg'u, hg'i⟩ : ∃ g' : H, g' * p = p * g' ∧ g' * u * g'⁻¹ = u⁻¹ ∧
   (g' * i * g'⁻¹ = i ∨ g' * i * g'⁻¹ = x ^ 4 * i) := by
  have key : ∀ v : H, v * p = p * v -> v * u = u * v -> ∀ z : H, (z = i ∨ z = x ^ 4 * i) →
    v * (g * i * g⁻¹) * v⁻¹ = z -> ∃ g' : H, g' * p = p * g' ∧ g' * u * g'⁻¹ = u⁻¹ ∧
     (g' * i * g'⁻¹ = i ∨ g' * i * g'⁻¹ = x ^ 4 * i) := by
   intro v hvp hvu z hz hv
   refine ⟨v * g, by rw [mul_assoc, hgp, <- mul_assoc, hvp, mul_assoc], ?_, ?_⟩
   ·calc v * g * u * (v * g)⁻¹ = v * (g * u * g⁻¹) * v⁻¹ := by group
     _ = u⁻¹ := by
      rw [hgu, (show Commute v u from hvu).inv_right.eq, mul_inv_cancel_right]
   ·have e : v * g * i * (v * g)⁻¹ = z := by
     rw [<- hv]; group
    rw [e]; exact hz
  have hup : u⁻¹ * p = p * u⁻¹ := (show Commute u p from hu p hp).inv_left.eq
  have huu : u⁻¹ * u = u * u⁻¹ := by rw [inv_mul_cancel, mul_inv_cancel]
  have h11 : (1 : H) * p = p * 1 := by rw [one_mul, mul_one]
  have h1u : (1 : H) * u = u * 1 := by rw [one_mul, mul_one]
  rcases h.mem _ (hQn.conj_mem i h.i_mem g) with e | e | e | e | e | e | e | e
  ·exact absurd (by rw [<- hr.2.1.1, conj_eq_one_iff.mp e, mul_one]) h.cfg.t_ne_one
  ·exact absurd (by rw [<- hr.2.1.1, conj_eq_of_central hcen e, hr.1.1]) h.cfg.t_ne_one
  ·exact key 1 h11 h1u i (Or.inl rfl) (by rw [e, one_mul, inv_one, mul_one])
  ·exact key 1 h11 h1u _ (Or.inr rfl) (by rw [e, one_mul, inv_one, mul_one])
  ·exact key u⁻¹ hup huu i (Or.inl rfl) (by rw [e, hu3])
  ·exact key u⁻¹ hup huu _ (Or.inr rfl) (by rw [e, conj_mul_mul u⁻¹, hct, hu3])
  ·exact key u (hu p hp) rfl i (Or.inl rfl) (by rw [e, hu1])
  ·exact key u (hu p hp) rfl _ (Or.inr rfl) (by rw [e, conj_mul_mul u, hct, hu1])
 have hg'j : g' * j * g'⁻¹ = i * j ∨ g' * j * g'⁻¹ = x ^ 4 * (i * j) := by
  have e : g' * j * g'⁻¹ = u⁻¹ * (g' * i * g'⁻¹) * u⁻¹⁻¹ := by
   calc g' * j * g'⁻¹ = g' * u * g'⁻¹ * (g' * i * g'⁻¹) * (g' * u * g'⁻¹)⁻¹ := by
         rw [<- h.conj_i]; group
    _ = u⁻¹ * (g' * i * g'⁻¹) * u⁻¹⁻¹ := by rw [hg'u]
  rw [e]; rcases hg'i with e1 | e1 <;> rw [e1]
  ·exact Or.inl hu2
  ·right
   rw [conj_mul_mul u⁻¹, hct, hu2]
 obtain ⟨hxi, hxj⟩ := h.conj_x
 have hi' : x * g' * i * (x * g')⁻¹ = i ∨ x * g' * i * (x * g')⁻¹ = x ^ 4 * i := by
  rw [show x * g' * i * (x * g')⁻¹ = x * (g' * i * g'⁻¹) * x⁻¹ by group]
  rcases hg'i with e1 | e1 <;> rcases hxi with e2 | e2 <;>
   simp only [e1, e2, conj_mul_mul, hct] <;> simp only [mul_assoc, hr, true_or, or_true]
 have hj' : x * g' * j * (x * g')⁻¹ = j ∨ x * g' * j * (x * g')⁻¹ = x ^ 4 * j := by
  rw [show x * g' * j * (x * g')⁻¹ = x * (g' * j * g'⁻¹) * x⁻¹ by group]
  rcases hg'j with e1 | e1 <;> rcases hxi with e2 | e2 <;> rcases hxj with e3 | e3 <;>
   simp only [e1, e2, e3, conj_mul_mul, hct] <;> simp only [mul_assoc, hr, true_or, or_true]
 obtain ⟨q, hq, hd⟩ := h.exists_mul_mem hi' hj'; refine ⟨q⁻¹ * (x * g'), hd, ?_⟩
 have hqd := Subgroup.mem_centralizer_iff.mp (hCn.conj_mem p hp (q⁻¹ * (x * g'))) q hq
 calc x * p * x⁻¹ = x * (g' * p * g'⁻¹) * x⁻¹ := by rw [mul_inv_eq_iff_eq_mul.mpr hg'p]
  _ = q * (q⁻¹ * (x * g') * p * (q⁻¹ * (x * g'))⁻¹) * q⁻¹ := by group
  _ = q⁻¹ * (x * g') * p * (q⁻¹ * (x * g'))⁻¹ := by rw [hqd, mul_inv_cancel_right]
theorem ZQ.false_of_sq (h : ZQ H x a c Q u i j) (hcy : c = x ^ 2) : False := by
 subst hcy; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have hc := h.cfg; have hcen := hc.central
 have htt := hc.t_mul_t; obtain ⟨hcc, hci, hca, hcO⟩ := h.c_rules; have hQn := h.normal
 have hCn : (Subgroup.centralizer (Q : Set H)).Normal := normal_centralizer_of_normal Q
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have hO2 : IsPGroup 2 ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) := normalPCore_isPGroup 2
 have hxc : Commute x (x ^ 2) := (Commute.refl x).pow_right 2
 have hcC : x ^ 2 ∈ Subgroup.centralizer (Q : Set H) :=
  Subgroup.mem_centralizer_iff.mpr fun q hq => (h.comm q hq).symm
 have hMc : ∀ e : H, (e = 1 ∨ e = x ^ 2 ∨ e = x ^ 4 ∨ e = x ^ 4 * x ^ 2) →
   e ∈ Subgroup.zpowers (x ^ 2) := by
  have h2 := Subgroup.mem_zpowers (x ^ 2)
  have h4 : x ^ 4 ∈ Subgroup.zpowers (x ^ 2) := hcc ▸ Subgroup.mul_mem _ h2 h2
  rintro e (rfl | rfl | rfl | rfl)
  exacts [Subgroup.one_mem _, h2, h4, Subgroup.mul_mem _ h4 h2]
 have hA : ∀ e ∈ Subgroup.centralizer (Q : Set H), e ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) →
   e * x ^ 2 = x ^ 2 * e -> e = 1 ∨ e = x ^ 2 ∨ e = x ^ 4 ∨ e = x ^ 4 * x ^ 2 := by
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : Subgroup H, D₀ = Subgroup.centralizer (Q : Set H) ⊓
    (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ⊓ Subgroup.centralizer {x ^ 2} := ⟨_, rfl⟩
  have hmem : ∀ e : H, e ∈ D₀ ↔ (e ∈ Subgroup.centralizer (Q : Set H) ∧
    e ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) ∧ e * x ^ 2 = x ^ 2 * e := fun e => by
   rw [hD₀, Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  suffices hle : D₀ ≤ Subgroup.zpowers (x ^ 2) by
   intro e heC heO hec
   exact mem_zpowers_four_cases hcc htt (hle ((hmem e).mpr ⟨⟨heC, heO⟩, hec⟩))
  by_contra hle
  have hM : Subgroup.zpowers (x ^ 2) ≤ D₀ :=
   Subgroup.zpowers_le.mpr ((hmem _).mpr ⟨⟨hcC, hcO⟩, rfl⟩)
  have hlt : Subgroup.zpowers (x ^ 2) < D₀ := lt_of_le_of_ne hM fun e => hle e.ge
  have hD2 : IsPGroup 2 D₀ := hO2.to_le fun e he => ((hmem e).mp he).1.2
  have hfixM : ∀ g : H, g * x ^ 2 = x ^ 2 * g -> ∀ b ∈ Subgroup.zpowers (x ^ 2),
    g * b * g⁻¹ = b := by
   intro g hg b hb; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
   rw [((show Commute g (x ^ 2) from hg).zpow_right k).eq, mul_inv_cancel_right]
  have hxZ : x ∈ Subgroup.centralizer ({x ^ 2} : Set H) :=
   Subgroup.mem_centralizer_singleton_iff.mpr hxc.eq
  have hxD : ∀ d ∈ D₀, x * d * x⁻¹ ∈ D₀ := by
   intro d hd
   rw [hD₀] at hd ⊢
   exact ⟨⟨hCn.conj_mem d hd.1.1 x, hOn.conj_mem d hd.1.2 x⟩,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hxZ hd.2) (Subgroup.inv_mem _ hxZ)⟩
  obtain ⟨P, hP, hDP, hxP, hPD, hPB⟩ := exists_isPGroup_two_of_normalizes hD2 (x := x)
   (B := Subgroup.zpowers (x ^ 2)) (n := 3)
   (by rw [show 2 ^ 3 = 8 by norm_num]; exact hc.pow_eight) hxD
   (fun b hb => by rw [hfixM x hxc.eq b hb]; exact hb)
   (fun d hd b hb => by rw [hfixM d ((hmem d).mp hd).2 b hb]; exact hb)
  obtain ⟨s, hsD, hsM, hfix⟩ := exists_mem_not_mem_mod_fixed hP hlt hDP hPB hPD
  obtain ⟨⟨hsC, hsO⟩, hsc⟩ := (hmem s).mp hsD
  obtain ⟨z, hz⟩ : ∃ z : H, z = x * s * x⁻¹ * s⁻¹ := ⟨_, rfl⟩
  have hzM : z ∈ Subgroup.zpowers (x ^ 2) := hz ▸ hfix x hxP
  have hzx : z ∈ Subgroup.zpowers x :=
   Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) 2) hzM
  have hxz : x * z * x⁻¹ = z := hfixM x hxc.eq z hzM
  have hxs : x * s * x⁻¹ = z * s := by
   rw [hz]; group
  have hzz : z * z = 1 := by
   have e1 : x ^ 2 * s * (x ^ 2)⁻¹ = z * z * s := by
    rw [sq_conj, hxs, conj_mul_mul x, hxz, hxs, mul_assoc]
   have e2 : x ^ 2 * s * (x ^ 2)⁻¹ = s := by rw [<- hsc, mul_inv_cancel_right]
   exact mul_eq_right.mp (e1.symm.trans e2)
  have hxs' : x * s * x⁻¹ = s ∨ x * s * x⁻¹ = s * x ^ 4 := by
   rcases eq_one_or_eq_pow_four_of_mem_zpowers hc.ord hzx (by rw [pow_two]; exact hzz)
    with e | e
   ·left
    rw [hxs, e, one_mul]
   ·right
    rw [hxs, e, hcen]
  rcases hc.mem_zpowers_of_conj_x hxs' with e | e
  ·exact hsM (hMc s (hc.mem_zpowers_cases h.xO e hsO))
  ·have h1 := hMc _ (hc.mem_zpowers_cases h.xO e (Subgroup.mul_mem _ hc.a_mem hsO))
   have haC : a ∈ Subgroup.centralizer (Q : Set H) := by
    have h2 := Subgroup.mul_mem _ (((hmem _).mp (hM h1)).1.1) (Subgroup.inv_mem _ hsC)
    rwa [mul_inv_cancel_right] at h2
   have haj : Commute a j :=
    (show Commute j a from Subgroup.mem_centralizer_iff.mp haC j h.j_mem).symm
   have hcj : Commute (x ^ 2)⁻¹ j := (show Commute (x ^ 2) j from h.comm j h.j_mem).inv_left
   exact h.not_comm (by rw [h.i_eq]; exact (hcj.mul_left haj).eq)
 have h1 : ∀ w : H, w ^ 3 = 1 -> ∀ e ∈ Subgroup.centralizer (Q : Set H), e ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) →
   e * x ^ 2 = x ^ 2 * e -> w * e = e * w := by
  intro w hw e heC heO hec; have hwc : Commute w (x ^ 2) := h.commute_three_c hw
  have hwt : Commute w (x ^ 4) := hcen w; rcases hA e heC heO hec with rfl | rfl | rfl | rfl
  exacts [(Commute.one_right w).eq, hwc.eq, hwt.eq, (hwt.mul_right hwc).eq]
 have h3 : ∀ w : H, w ^ 3 = 1 -> ∀ p ∈ Subgroup.centralizer (Q : Set H), p ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) →
   w * p = p * w := fun w hw p hp hpO => h.commute_three h1 hw hp hpO
 have hCO := h.centralizer_le h3; obtain ⟨p₀, hp₀, hp₀O, hp₀c⟩ := h.exists_inverting
 obtain ⟨d, hd, hxp⟩ := h.exists_conj hCO (fun p hp => h3 u h.u3 p hp (hCO hp)) hp₀
 have hne : ¬ p₀ * x ^ 2 = x ^ 2 * p₀ := fun e => by
  rw [mul_inv_eq_iff_eq_mul.mpr e] at hp₀c
  exact hc.t_ne_one (hcc.symm.trans (mul_eq_one_iff_eq_inv.mpr hp₀c))
 have hyp : x ^ 2 * p₀ = x ^ 4 * (p₀ * x ^ 2) := by
  have e1 : p₀ * x ^ 2 = x ^ 4 * x ^ 2 * p₀ := by
   rw [<- hci]; exact mul_inv_eq_iff_eq_mul.mp hp₀c
  rw [e1, <- mul_assoc, <- mul_assoc, htt, one_mul]
 have key : ∀ e : H, (e = 1 ∨ e = x ^ 2 ∨ e = x ^ 4 ∨ e = x ^ 4 * x ^ 2) →
   e * p₀ * e⁻¹ = p₀ ∨ e * p₀ * e⁻¹ = x ^ 4 * p₀ := by
  have e2 : x ^ 2 * p₀ * (x ^ 2)⁻¹ = x ^ 4 * p₀ := by
   rw [hyp, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  rintro e (rfl | rfl | rfl | rfl)
  ·left
   rw [one_mul, inv_one, mul_one]
  ·exact Or.inr e2
  ·left
   rw [<- hcen, mul_inv_cancel_right]
  ·right
   rw [show x ^ 4 * x ^ 2 * p₀ * (x ^ 4 * x ^ 2)⁻¹ =
    x ^ 4 * (x ^ 2 * p₀ * (x ^ 2)⁻¹) * (x ^ 4)⁻¹ by group, e2, <- hcen (x ^ 4 * p₀),
    mul_inv_cancel_right]
 have hx : x * p₀ * x⁻¹ = p₀ ∨ x * p₀ * x⁻¹ = p₀ * x ^ 4 := by
  rw [hxp]
  have key' : d * p₀ * d⁻¹ = p₀ ∨ d * p₀ * d⁻¹ = x ^ 4 * p₀ := by
   by_cases hdc : d * x ^ 2 = x ^ 2 * d
   ·exact key d (hA d hd (hCO hd) hdc)
   ·have e1 : d * x ^ 2 * d⁻¹ = (x ^ 2)⁻¹ :=
     (h.cls d).resolve_left fun e => hdc (mul_inv_eq_iff_eq_mul.mp e)
    have e2 : p₀⁻¹ * d * x ^ 2 = x ^ 2 * (p₀⁻¹ * d) := by
     have e3 : p₀⁻¹ * d * x ^ 2 * (p₀⁻¹ * d)⁻¹ = x ^ 2 := by
      calc p₀⁻¹ * d * x ^ 2 * (p₀⁻¹ * d)⁻¹ = p₀⁻¹ * (d * x ^ 2 * d⁻¹) * p₀ := by group
       _ = p₀⁻¹ * (p₀ * x ^ 2 * p₀⁻¹) * p₀ := by rw [e1, hp₀c]
       _ = x ^ 2 := by group
     exact mul_inv_eq_iff_eq_mul.mp e3
    have e4 : d * p₀ * d⁻¹ = p₀ * (p₀⁻¹ * d * p₀ * (p₀⁻¹ * d)⁻¹) * p₀⁻¹ := by group
    rw [e4]
    rcases key _ (hA _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hp₀) hd)
     (Subgroup.mul_mem _ (Subgroup.inv_mem _ hp₀O) (hCO hd)) e2) with e5 | e5 <;> rw [e5]
    ·left
     rw [mul_inv_cancel_right]
    ·right
     rw [<- mul_assoc, hcen p₀, mul_inv_cancel_right]
  rcases key' with e | e
  ·exact Or.inl e
  ·exact Or.inr (e.trans (hcen p₀).symm)
 rcases hc.mem_zpowers_of_conj_x hx with e | e
 ·obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp e
  exact hne (hk ▸ hxc.zpow_left k).eq
 ·obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp e
  have h5 : Commute (a * p₀) (x ^ 2) := hk ▸ hxc.zpow_left k
  have h7 : Commute (a⁻¹ * (a * p₀)) (x ^ 2) :=
   (show Commute a (x ^ 2) from hca.symm).inv_left.mul_left h5
  rw [inv_mul_cancel_left] at h7; exact hne h7.eq
theorem ZQ.false_of_sq_mul (h : ZQ H x a c Q u i j) (hcy : c = x ^ 2 * a) : False := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have hc := h.cfg; have hcen := hc.central
 have htt := hc.t_mul_t; have ht1 := hc.t_ne_one; have hct := h.conj_t
 obtain ⟨hcc, hci, -, -⟩ := h.c_rules; obtain ⟨-, -, -, hay⟩ := hc.c_facts h.sqO h.c_eq
 have hQn := h.normal
 have hCn : (Subgroup.centralizer (Q : Set H)).Normal := normal_centralizer_of_normal Q
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have hO2 : IsPGroup 2 ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) := normalPCore_isPGroup 2
 have haa : a * a = 1 := by rw [<- pow_two]; exact hc.sq
 have hi : i = (x ^ 2)⁻¹ := by
  rw [h.i_eq, hcy, mul_inv_rev, mul_assoc,
   <- (Commute.inv_right (show Commute a (x ^ 2) from hay)).eq, inv_mul_cancel_left]
 have hyQ : x ^ 2 ∈ Q := by
  have h1 := Q.inv_mem h.i_mem; rwa [hi, inv_inv] at h1
 have hyC : x ^ 2 ∉ Subgroup.centralizer (Q : Set H) := fun hC => h.not_comm (by
  have h1 := Subgroup.mem_centralizer_iff.mp (Subgroup.inv_mem _ hC) j h.j_mem; rw [hi]
  exact h1.symm)
 have htC : x ^ 4 ∈ Subgroup.centralizer (Q : Set H) :=
  Subgroup.mem_centralizer_iff.mpr fun q _ => hcen q
 obtain ⟨D, hD⟩ : ∃ D : Subgroup H, D = Subgroup.centralizer (Q : Set H) ⊓ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
  ⟨_, rfl⟩
 obtain ⟨D₁, hD₁⟩ : ∃ D₁ : Subgroup H, D₁ = D ⊓ Subgroup.centralizer {c} := ⟨_, rfl⟩
 have hDm : ∀ p : H, p ∈ D ↔ p ∈ Subgroup.centralizer (Q : Set H) ∧ p ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
  fun p => by rw [hD, Subgroup.mem_inf]
 have hD₁m : ∀ p : H, p ∈ D₁ ↔ p ∈ D ∧ p * c = c * p := fun p => by
  rw [hD₁, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
 have hDn : ∀ g : H, ∀ p ∈ D, g * p * g⁻¹ ∈ D := fun g p hp =>
  (hDm _).mpr ⟨hCn.conj_mem p ((hDm p).mp hp).1 g, hOn.conj_mem p ((hDm p).mp hp).2 g⟩
 have hD₁D : D₁ ≤ D := hD₁ ▸ inf_le_left
 have hD₁c : ∀ e ∈ D₁, e * c = c * e := fun e he => ((hD₁m e).mp he).2
 have hD₁i : ∀ e ∈ D, e * c = c * e -> e ∈ D₁ := fun e he hec => (hD₁m e).mpr ⟨he, hec⟩
 have htD : x ^ 4 ∈ D := (hDm _).mpr ⟨htC, hc.t_mem⟩
 have hxx : ∀ p ∈ D, x * (x * p * x⁻¹) * x⁻¹ = p := fun p hp => by
  rw [<- sq_conj, Subgroup.mem_centralizer_iff.mp ((hDm p).mp hp).1 _ hyQ, mul_inv_cancel_right]
 have hcases : ∀ z ∈ D, (z = 1 ∨ z = x ^ 2 ∨ z = x ^ 4 ∨ z = x ^ 4 * x ^ 2) →
   z = 1 ∨ z = x ^ 4 := by
  rintro z hz (e | e | e | e)
  ·exact Or.inl e
  ·exact absurd ((hDm _).mp (e ▸ hz)).1 hyC
  ·exact Or.inr e
  ·refine absurd ?_ hyC
   have h1 := Subgroup.mul_mem _ htC ((hDm _).mp (e ▸ hz)).1
   rwa [<- mul_assoc, htt, one_mul] at h1
 have hF : ∀ p ∈ D, x * p * x⁻¹ = p -> p = 1 ∨ p = x ^ 4 := by
  intro p hp hxp
  have h1 : p ∈ Subgroup.zpowers x := by
   rw [<- hc.centralizer_eq]
   exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hxp).symm
  exact hcases p hp (hc.mem_zpowers_cases h.xO h1 ((hDm p).mp hp).2)
 have hG0 : ∀ e ∈ D, e * e = x ^ 4 -> x * e * x⁻¹ = e⁻¹ -> e = c ∨ e = c⁻¹ := by
  intro e he hee hxe; have heO := ((hDm e).mp he).2
  have hinv : e⁻¹ = e * x ^ 4 :=
   inv_eq_of_mul_eq_one_left (by rw [hcen e, mul_assoc, hee, htt])
  rcases hc.mem_zpowers_of_conj_x (Or.inr (hxe.trans hinv)) with h1 | h1
  ·rcases hcases e he (hc.mem_zpowers_cases h.xO h1 heO) with e1 | e1
   ·exact absurd (by rw [<- hee, e1, mul_one]) ht1
   ·exact absurd (by rw [<- hee, e1, htt]) ht1
  ·have hea : ∀ z : H, a * e = z -> e = a * z := fun z hz => by
    rw [<- hz, <- mul_assoc, haa, one_mul]
   rcases hc.mem_zpowers_cases h.xO h1 (Subgroup.mul_mem _ hc.a_mem heO)
    with e1 | e1 | e1 | e1
   ·exact absurd (by rw [<- hee, hea _ e1, mul_one, haa]) ht1
   ·left
    rw [hea _ e1, hay, hcy]
   ·exact absurd (by
     rw [<- hee, hea _ e1, (show Commute (x ^ 4) a from (hcen a).symm).mul_mul_mul_comm,
      haa, htt, mul_one]) ht1
   ·right
    rw [hea _ e1, hci, hcy, <- mul_assoc, hcen a, mul_assoc, hay]
 have hG : ∀ n : ℕ, ∀ e ∈ D, x * e * x⁻¹ = e⁻¹ -> e ^ 2 ^ n = 1 →
   e = 1 ∨ e = x ^ 4 ∨ ∃ m : ℕ, e ^ m = c := by
  intro n
  induction n with
  | zero =>
   intro e _ _ he; exact Or.inl (by simpa using he)
  | succ n ih =>
   intro e he hxe hen
   have hsq : x * (e * e) * x⁻¹ = (e * e)⁻¹ := by rw [conj_mul_mul x, hxe, mul_inv_rev]
   rcases ih (e * e) (D.mul_mem he he) hsq
    (by rw [<- pow_two, <- pow_mul, <- pow_succ']; exact hen) with e1 | e1 | ⟨m, e1⟩
   ·rcases hF e he (hxe.trans (inv_eq_of_mul_eq_one_left e1)) with e2 | e2
    exacts [Or.inl e2, Or.inr (Or.inl e2)]
   ·rcases hG0 e he e1 hxe with e2 | e2
    ·exact Or.inr (Or.inr ⟨1, by rw [pow_one, e2]⟩)
    ·refine Or.inr (Or.inr ⟨3, ?_⟩)
     rw [e2, inv_pow]
     exact inv_eq_of_mul_eq_one_right (by
      rw [<- pow_succ, show 3 + 1 = 2 + 2 by norm_num, pow_add, pow_two, hcc, htt])
   ·exact Or.inr (Or.inr ⟨2 * m, by rw [pow_mul, pow_two, e1]⟩)
 have hGc : ∀ e ∈ D, x * e * x⁻¹ = e⁻¹ -> e * c = c * e := by
  intro e he hxe; obtain ⟨k, hk⟩ := hO2 ⟨e, ((hDm e).mp he).2⟩
  rcases hG k e he hxe (by simpa using congrArg Subtype.val hk) with e1 | e1 | ⟨m, e1⟩
  ·rw [e1, one_mul, mul_one]
  ·rw [e1]
   exact (hcen c).symm
  ·rw [<- e1]
   exact (pow_succ' e m).symm.trans (pow_succ e m)
 have hκ : ∀ p ∈ D, x * (p⁻¹ * (x * p * x⁻¹)) * x⁻¹ = (p⁻¹ * (x * p * x⁻¹))⁻¹ :=
  fun p hp => by
   rw [conj_mul_mul x, hxx p hp]; group
 obtain ⟨p₀, hp₀, hp₀O, hp₀c⟩ := h.exists_inverting; have hp₀D : p₀ ∈ D := (hDm p₀).mpr ⟨hp₀, hp₀O⟩
 have hp₀n : ¬ p₀ * c = c * p₀ := fun e => ht1 (hcc.symm.trans
  (mul_eq_one_iff_eq_inv.mpr ((mul_inv_eq_iff_eq_mul.mpr e).symm.trans hp₀c)))
 have hlt : D₁ < D := lt_of_le_of_ne hD₁D fun e => hp₀n (hD₁c p₀ (e ▸ hp₀D))
 have hmap : ∀ p ∈ D, p⁻¹ * (x * p * x⁻¹) ∈ D₁ := fun p hp =>
  hD₁i _ (D.mul_mem (D.inv_mem hp) (hDn x p hp))
   (hGc _ (D.mul_mem (D.inv_mem hp) (hDn x p hp)) (hκ p hp))
 have hinv : ∀ e ∈ D₁, x * e * x⁻¹ = e⁻¹ := by
  intro e he; obtain ⟨p, hp, rfl⟩ := exists_eq_inv_mul_conj hlt htD hmap hF he; exact hκ p hp
 have hab : ∀ e ∈ D₁, ∀ e' ∈ D₁, e * e' = e' * e := by
  intro e he e' he'; have h1 := hinv _ (D₁.mul_mem he he')
  rw [conj_mul_mul x, hinv e he, hinv e' he', mul_inv_rev] at h1
  simpa only [mul_inv_rev, inv_inv] using (congrArg Inv.inv h1).symm
 have hsq1 : ∀ e ∈ D₁, e * e = 1 -> e = 1 ∨ e = x ^ 4 := fun e he hee =>
  hF e (hD₁D he) ((hinv e he).trans (inv_eq_of_mul_eq_one_left hee))
 have h1 : ∀ w : H, w ^ 3 = 1 -> ∀ e ∈ Subgroup.centralizer (Q : Set H), e ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) →
   e * c = c * e -> w * e = e * w := by
  intro w hw; have hwc : Commute w c := h.commute_three_c hw
  have hwD₁ : ∀ e ∈ D₁, w * e * w⁻¹ ∈ D₁ := fun e he => hD₁i _ (hDn w e (hD₁D he))
   ((hwc.mul_left (show Commute e c from hD₁c e he)).mul_left hwc.inv_left).eq
  have key : ∀ n : ℕ, ∀ e ∈ D₁, e ^ 2 ^ n = 1 -> w * e = e * w := by
   intro n
   induction n with
   | zero =>
    intro e _ he; rw [show e = 1 by simpa using he, mul_one, one_mul]
   | succ n ih =>
    intro e he hen
    have ih' := ih (e * e) (D₁.mul_mem he he)
     (by rw [<- pow_two, <- pow_mul, <- pow_succ']; exact hen)
    obtain ⟨m, hm⟩ : ∃ m : H, m = e⁻¹ * (w * e * w⁻¹) := ⟨_, rfl⟩
    have hmD : m ∈ D₁ := hm ▸ D₁.mul_mem (D₁.inv_mem he) (hwD₁ e he)
    have hmm : m * m = 1 := by
     calc m * m = e⁻¹ * (w * e * w⁻¹ * e⁻¹) * (w * e * w⁻¹) := by rw [hm]; group
      _ = e⁻¹ * (e⁻¹ * (w * e * w⁻¹)) * (w * e * w⁻¹) := by
       rw [hab _ (hwD₁ e he) _ (D₁.inv_mem he)]
      _ = (e * e)⁻¹ * (w * (e * e) * w⁻¹) := by group
      _ = 1 := by rw [mul_inv_eq_iff_eq_mul.mpr ih', inv_mul_cancel]
    have hwm : w * m = m * w := by
     rcases hsq1 m hmD hmm with e1 | e1
     ·rw [e1, mul_one, one_mul]
     ·rw [e1]
      exact hcen w
    have hm1 := eq_one_of_conj_eq_mul_of_pow_three hw (d := e) (c := m)
     (by rw [hm]; group) hwm (k := 1) (by rw [pow_one, pow_two]; exact hmm)
    have h4 : w * e * w⁻¹ = e := by
     calc w * e * w⁻¹ = e * m := by rw [hm]; group
      _ = e := by rw [hm1, mul_one]
    exact mul_inv_eq_iff_eq_mul.mp h4
  intro e heC heO hec; obtain ⟨k, hk⟩ := hO2 ⟨e, heO⟩
  exact key k e (hD₁i e ((hDm e).mpr ⟨heC, heO⟩) hec) (by simpa using congrArg Subtype.val hk)
 have h3 : ∀ w : H, w ^ 3 = 1 -> ∀ p ∈ Subgroup.centralizer (Q : Set H), p ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) →
   w * p = p * w := fun w hw p hp hpO => h.commute_three h1 hw hp hpO
 have hCO := h.centralizer_le h3
 have hex : ∀ p ∈ D, ∃ d ∈ D, x * p * x⁻¹ = d * p * d⁻¹ := fun p hp => by
  obtain ⟨d, hd, e⟩ := h.exists_conj hCO (fun p hp => h3 u h.u3 p hp (hCO hp))
   ((hDm p).mp hp).1
  exact ⟨d, (hDm d).mpr ⟨hd, hCO hd⟩, e⟩
 have hcos : ∀ d ∈ D, d ∉ D₁ -> p₀⁻¹ * d ∈ D₁ := by
  intro d hd hd1
  have e1 : d * c * d⁻¹ = c⁻¹ :=
   (h.cls d).resolve_left fun e => hd1 (hD₁i d hd (mul_inv_eq_iff_eq_mul.mp e))
  refine hD₁i _ (D.mul_mem (D.inv_mem hp₀D) hd) (mul_inv_eq_iff_eq_mul.mp ?_)
  calc p₀⁻¹ * d * c * (p₀⁻¹ * d)⁻¹ = p₀⁻¹ * (d * c * d⁻¹) * p₀ := by group
   _ = p₀⁻¹ * (p₀ * c * p₀⁻¹) * p₀ := by rw [e1, hp₀c]
   _ = c := by group
 have hinvp : ∀ e ∈ D₁, p₀ * e * p₀⁻¹ = e⁻¹ := by
  intro e he; obtain ⟨d, hd, hxe⟩ := hex e (hD₁D he); rw [hinv e he] at hxe; by_cases hd1 : d ∈ D₁
  ·have e1 : e⁻¹ = e := by rw [hxe, hab d hd1 e he, mul_inv_cancel_right]
   rcases hsq1 e he (mul_eq_one_iff_eq_inv.mpr e1.symm) with e2 | e2
   ·rw [e2, mul_one, mul_inv_cancel, inv_one]
   ·rw [e2, hct, inv_eq_of_mul_eq_one_left htt]
  ·have e1 := hab _ (hcos d hd hd1) e he
   rw [hxe]
   calc p₀ * e * p₀⁻¹ = p₀ * (e * (p₀⁻¹ * d)) * (p₀⁻¹ * d)⁻¹ * p₀⁻¹ := by group
    _ = p₀ * (p₀⁻¹ * d * e) * (p₀⁻¹ * d)⁻¹ * p₀⁻¹ := by rw [e1]
    _ = d * e * d⁻¹ := by group
 have hDc : ∀ p : H, (p = 1 ∨ p = x ^ 4) -> p * c = c * p := by
  rintro p (rfl | rfl)
  ·rw [one_mul, mul_one]
  ·exact (hcen c).symm
 obtain ⟨d, hd, hxp⟩ := hex p₀ hp₀D; by_cases hd1 : d ∈ D₁
 ·have e1 : p₀ * d⁻¹ * p₀⁻¹ = d := by rw [hinvp _ (D₁.inv_mem hd1), inv_inv]
  have e2 : x * (p₀ * d⁻¹) * x⁻¹ = p₀ * d⁻¹ := by
   rw [conj_mul_mul x, hxp, hinv _ (D₁.inv_mem hd1), inv_inv, inv_mul_cancel_right,
    (mul_inv_eq_iff_eq_mul.mp e1).symm]
  have h6 : Commute (p₀ * d⁻¹ * d) c := (show Commute (p₀ * d⁻¹) c from
   hDc _ (hF _ (D.mul_mem hp₀D (D.inv_mem (hD₁D hd1))) e2)).mul_left (hD₁c d hd1)
  rw [inv_mul_cancel_right] at h6; exact hp₀n h6.eq
 ·have he' := hcos d hd hd1
  have e1 : p₀ * (p₀⁻¹ * d)⁻¹ * p₀⁻¹ = p₀⁻¹ * d := by
   rw [hinvp _ (D₁.inv_mem he'), inv_inv]
  have e2 : x * d * x⁻¹ = d := by
   calc x * d * x⁻¹ = x * p₀ * x⁻¹ * (x * (p₀⁻¹ * d) * x⁻¹) := by group
    _ = d * p₀ * d⁻¹ * (p₀⁻¹ * d)⁻¹ := by rw [hxp, hinv _ he']
    _ = p₀ * (p₀⁻¹ * d) * (p₀ * (p₀⁻¹ * d)⁻¹ * p₀⁻¹) * (p₀⁻¹ * d)⁻¹ := by group
    _ = d := by rw [e1]; group
  exact hd1 (hD₁i d hd (hDc d (hF d hd e2)))
theorem O8Cfg.exists_zq (hc : O8Cfg H x a) (hy : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  (hxO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hQn : Q.Normal) (hQ : Nat.card Q = 8)
  (hQO : Q ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hcy : c = x ^ 2 ∨ c = x ^ 2 * a)
  (hccl : ∀ g : H, g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹) (hcQ : ∀ q ∈ Q, c * q = q * c)
  (haQ : c⁻¹ * a ∈ Q) (hQinv : ∀ q ∈ Q, q ^ 2 = 1 -> q = 1 ∨ q = x ^ 4) {q₀ : H}
  (hu : u ^ 3 = 1) (hq₀ : q₀ ∈ Q) (huq : u * q₀ * u⁻¹ ≠ q₀) :
  ∃ u' j : H, ZQ H x a c Q u' (c⁻¹ * a) j := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hO2 : IsPGroup 2 ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) := normalPCore_isPGroup 2
 have hcen := hc.central; have tt := hc.t_mul_t; have ht1 := hc.t_ne_one
 have tt' : ∀ z : H, x ^ 4 * (x ^ 4 * z) = z := fun z => by rw [<- mul_assoc, tt, one_mul]
 have hct : ∀ g : H, g * x ^ 4 * g⁻¹ = x ^ 4 := fun g => by
  rw [hcen g, mul_inv_cancel_right]
 obtain ⟨hcc, hca, -, -⟩ := hc.c_facts hy hcy
 have haa : a * a = 1 := by rw [<- pow_two]; exact hc.sq
 have hac : a * c⁻¹ = c⁻¹ * a := (Commute.inv_right (show Commute a c from hca.symm)).eq
 obtain ⟨i, hi⟩ : ∃ i : H, i = c⁻¹ * a := ⟨_, rfl⟩
 rw [<- hi] at haQ ⊢
 have ii : i * i = x ^ 4 := by
  rw [hi]
  calc c⁻¹ * a * (c⁻¹ * a) = c⁻¹ * (a * c⁻¹) * a := by group
   _ = (c * c)⁻¹ * (a * a) := by rw [hac]; group
   _ = x ^ 4 := by rw [hcc, haa, mul_one]; exact inv_eq_of_mul_eq_one_left tt
 have ii' : ∀ z : H, i * (i * z) = x ^ 4 * z := fun z => by rw [<- mul_assoc, ii]
 have it : i * x ^ 4 = x ^ 4 * i := hcen i
 have it' : ∀ z : H, i * (x ^ 4 * z) = x ^ 4 * (i * z) := fun z => by
  rw [<- mul_assoc, it, mul_assoc]
 have hinv2 : ∀ q ∈ Q, q * q = 1 -> q = 1 ∨ q = x ^ 4 := fun q hq e =>
  hQinv q hq (by rw [pow_two]; exact e)
 have hi1 : i ≠ 1 := fun e => ht1 (by rw [<- ii, e, mul_one])
 have hi4 : i ≠ x ^ 4 := fun e => ht1 (by rw [<- ii, e, tt])
 have hord : orderOf i = 4 := orderOf_eq_prime_pow (p := 2) (n := 1)
  (by rw [pow_one, pow_two, ii]; exact ht1)
  (by rw [show 2 ^ (1 + 1) = 2 + 2 by norm_num, pow_add, pow_two, ii, tt])
 have hKQ : Subgroup.zpowers i ≤ Q := Subgroup.zpowers_le.mpr haQ
 have hKc : ∀ w ∈ Subgroup.zpowers i, w = 1 ∨ w = i ∨ w = x ^ 4 ∨ w = x ^ 4 * i :=
  fun w hw => mem_zpowers_four_cases ii tt hw
 have hiK := Subgroup.mem_zpowers i
 have htK : x ^ 4 ∈ Subgroup.zpowers i := ii ▸ Subgroup.mul_mem _ hiK hiK
 have hcos : ∀ q ∈ Q, ∀ q' ∈ Q, q ∉ Subgroup.zpowers i -> q' ∉ Subgroup.zpowers i →
   q⁻¹ * q' ∈ Subgroup.zpowers i := fun q hq q' hq' h1 h2 =>
  inv_mul_mem_of_card_le_two_mul hKQ (by rw [hQ, Nat.card_zpowers, hord]) hq hq' h1 h2
 obtain ⟨j, hj⟩ : ∃ j : H, j = u * i * u⁻¹ := ⟨_, rfl⟩
 have hjQ : j ∈ Q := hj ▸ hQn.conj_mem i haQ u
 have huuu : u * u * u = 1 := by rwa [pow_succ, pow_two] at hu
 have hu3 : ∀ z : H, u * (u * (u * z * u⁻¹) * u⁻¹) * u⁻¹ = z := fun z => by
  calc u * (u * (u * z * u⁻¹) * u⁻¹) * u⁻¹ = u * u * u * z * (u * u * u)⁻¹ := by group
   _ = z := by rw [huuu, one_mul, inv_one, mul_one]
 have hjK : j ∉ Subgroup.zpowers i := by
  intro hjK; rcases hKc j hjK with e | e | e | e
  ·exact hi1 (conj_eq_one_iff.mp (hj.symm.trans e))
  ·have hui : u * i * u⁻¹ = i := hj.symm.trans e
   have hfixK : ∀ w ∈ Subgroup.zpowers i, u * w * u⁻¹ = w := by
    intro w hw; rcases hKc w hw with rfl | rfl | rfl | rfl
    ·rw [mul_one, mul_inv_cancel]
    ·exact hui
    ·exact hct u
    ·rw [conj_mul_mul u, hct, hui]
   have hq₀K : q₀ ∉ Subgroup.zpowers i := fun hk => huq (hfixK q₀ hk)
   have hq₁K : u * q₀ * u⁻¹ ∉ Subgroup.zpowers i := fun hk =>
    huq (mul_left_cancel (mul_right_cancel (hfixK _ hk)))
   have hm := hcos q₀ hq₀ _ (hQn.conj_mem q₀ hq₀ u) hq₀K hq₁K
   obtain ⟨k, hk⟩ := hO2 ⟨_, hQO (hKQ hm)⟩
   have h1 := eq_one_of_conj_eq_mul_of_pow_three hu (d := q₀)
    (c := q₀⁻¹ * (u * q₀ * u⁻¹)) (by group) (mul_inv_eq_iff_eq_mul.mp (hfixK _ hm))
    (k := k) (by simpa using congrArg Subtype.val hk)
   exact huq (by
    calc u * q₀ * u⁻¹ = q₀ * (q₀⁻¹ * (u * q₀ * u⁻¹)) := by group
     _ = q₀ := by rw [h1, mul_one])
  ·exact hi4 (conj_eq_of_central hcen (hj.symm.trans e))
  ·have e' : u * i * u⁻¹ = x ^ 4 * i := hj.symm.trans e
   have e2 : u * (x ^ 4 * i) * u⁻¹ = i := by rw [conj_mul_mul u, hct, e', tt']
   have h1 := hu3 i; rw [e', e2, e'] at h1; exact ht1 (mul_eq_right.mp h1)
 have jj : j * j = x ^ 4 := by
  rw [hj]
  calc u * i * u⁻¹ * (u * i * u⁻¹) = u * (i * i) * u⁻¹ := by group
   _ = x ^ 4 := by rw [ii, hct]
 have jj' : ∀ z : H, j * (j * z) = x ^ 4 * z := fun z => by rw [<- mul_assoc, jj]
 have jt : j * x ^ 4 = x ^ 4 * j := hcen j
 have jt' : ∀ z : H, j * (x ^ 4 * z) = x ^ 4 * (j * z) := fun z => by
  rw [<- mul_assoc, jt, mul_assoc]
 have ji : j * i = x ^ 4 * (i * j) := by
  have h1 : i * j * i⁻¹ ∉ Subgroup.zpowers i := fun hk => hjK (by
   have h2 := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hiK) hk) hiK
   rwa [show i⁻¹ * (i * j * i⁻¹) * i = j by group] at h2)
  have hm := hcos j hjQ _ (hQn.conj_mem j hjQ i) hjK h1
  have hconj : ∀ m : H, j⁻¹ * (i * j * i⁻¹) = m -> i * j = j * m * i := fun m e => by
   rw [<- e]; group
  rcases hKc _ hm with e | e | e | e
  ·have e1 : i * j = j * i := by rw [hconj _ e, mul_one]
   have e2 : i * j * (i * j) = 1 := by
    calc i * j * (i * j) = i * (j * i) * j := by group
     _ = i * i * (j * j) := by rw [<- e1]; group
     _ = 1 := by rw [ii, jj, tt]
   have h3 : i * j ∈ Subgroup.zpowers i := by
    rcases hinv2 _ (Q.mul_mem haQ hjQ) e2 with e3 | e3 <;> rw [e3]
    exacts [Subgroup.one_mem _, htK]
   have h4 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hiK) h3; rw [inv_mul_cancel_left] at h4
   exact absurd h4 hjK
  ·have e1 : i * j = x ^ 4 * j := by rw [hconj _ e, mul_assoc, ii, jt]
   exact absurd (mul_right_cancel e1) hi4
  ·rw [hconj _ e, jt, mul_assoc, tt']
  ·have e1 : i * j = j := by rw [hconj _ e, mul_assoc, mul_assoc, ii, tt, mul_one]
   exact absurd (mul_eq_right.mp e1) hi1
 have ji' : ∀ z : H, j * (i * z) = x ^ 4 * (i * (j * z)) := fun z => by
  rw [<- mul_assoc, ji, mul_assoc, mul_assoc]
 have hmem : ∀ q ∈ Q, q = 1 ∨ q = x ^ 4 ∨ q = i ∨ q = x ^ 4 * i ∨ q = j ∨ q = x ^ 4 * j ∨
   q = i * j ∨ q = x ^ 4 * (i * j) := by
  intro q hq; by_cases hqK : q ∈ Subgroup.zpowers i
  ·rcases hKc q hqK with e | e | e | e <;> simp only [e, true_or, or_true]
  ·have hq' : ∀ m : H, j⁻¹ * q = m -> q = j * m := fun m e => by
    rw [<- e]; group
   rcases hKc _ (hcos j hjQ q hq hjK hqK) with e | e | e | e <;>
    simp only [hq' _ e, mul_one, ji, jt, jt', tt', true_or, or_true]
 have huj : u * (u * j * u⁻¹) * u⁻¹ = i := by
  rw [hj]; exact hu3 i
 rcases hmem _ (hQn.conj_mem j hjQ u) with e | e | e | e | e | e | e | e
 ·exact absurd ((conj_eq_one_iff.mp e).symm ▸ Subgroup.one_mem _) hjK
 ·exact absurd ((conj_eq_of_central hcen e).symm ▸ htK) hjK
 ·rw [e] at huj
  exact absurd ((hj.trans huj).symm ▸ hiK) hjK
 ·rw [e, conj_mul_mul u, hct, <- hj] at huj
  refine absurd ?_ hjK; rw [show j = x ^ 4 * i by rw [<- huj, tt']]
  exact Subgroup.mul_mem _ htK hiK
 ·refine absurd ?_ hjK
  rw [show j = i by
   calc j = u⁻¹ * (u * j * u⁻¹) * u⁻¹⁻¹ := by group
    _ = i := by rw [e, hj]; group]
  exact hiK
 ·have e2 : u * (x ^ 4 * j) * u⁻¹ = j := by rw [conj_mul_mul u, hct, e, tt']
  have h1 := hu3 j; rw [e, e2, e] at h1; exact absurd (mul_eq_right.mp h1) ht1
 ·exact ⟨u, j, ⟨hc, hy, hxO, hQn, hQO, hcy, hccl, hcQ, hi, haQ, hmem, ji, hu, hj.symm, e⟩⟩
 ·have e2 : u * (x ^ 4 * (i * j)) * u⁻¹ = i := by rw [<- e]; exact huj
  refine ⟨u⁻¹, x ^ 4 * (i * j), ⟨hc, hy, hxO, hQn, hQO, hcy, hccl, hcQ, hi, haQ, ?_, ?_,
   by rw [inv_pow, hu, inv_one], ?_, ?_⟩⟩
  ·intro q hq
   rcases hmem q hq with e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 <;>
    simp only [e3, it', ii', tt', true_or, or_true]
  ·simp only [mul_assoc, tt', ii', it', ji]
  ·calc u⁻¹ * i * u⁻¹⁻¹ = u⁻¹ * (u * (x ^ 4 * (i * j)) * u⁻¹) * u⁻¹⁻¹ := by rw [e2]
    _ = x ^ 4 * (i * j) := by group
  ·calc u⁻¹ * (x ^ 4 * (i * j)) * u⁻¹⁻¹ = u⁻¹ * (u * j * u⁻¹) * u⁻¹⁻¹ := by rw [e]
    _ = j := by group
    _ = i * (x ^ 4 * (i * j)) := by rw [it', ii', tt']
theorem O8Cfg.false_of_central_product (hc : O8Cfg H x a) (hy : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  (hxO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (c : H) (Q : Subgroup H) (hQn : Q.Normal) (hQ : Nat.card Q = 8)
  (hQO : Q ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hcy : c = x ^ 2 ∨ c = x ^ 2 * a)
  (hccl : ∀ g : H, g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹) (hcQ : ∀ q ∈ Q, c * q = q * c)
  (haQ : c⁻¹ * a ∈ Q) (htQ : x ^ 4 ∈ Q) (hQinv : ∀ q ∈ Q, q ^ 2 = 1 -> q = 1 ∨ q = x ^ 4)
  (u q₀ : H) (hu : u ^ 3 = 1) (hq₀ : q₀ ∈ Q) (huq : u * q₀ * u⁻¹ ≠ q₀) : False := by
 have _ := htQ
 obtain ⟨u', j, h⟩ := hc.exists_zq hy hxO hQn hQ hQO hcy hccl hcQ haQ hQinv hu hq₀ huq
 rcases hcy with e | e
 ·exact h.false_of_sq e
 ·exact h.false_of_sq_mul e
end O8g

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
theorem O8Cfg.mem_of_fixed [Finite H] (hc : O8Cfg H x a) {m : H}
  (hm2 : m ^ 2 ∈ Subgroup.zpowers (x ^ 4))
  (hxm : x * m * x⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)) :
  m ∈ Subgroup.zpowers (x ^ 2) ∨ a * m ∈ Subgroup.zpowers (x ^ 2) := by
 have hpos : 0 < orderOf x := by
  rw [hc.ord]; decide
 have heven : ∀ i : ℕ, x ^ i ∈ Subgroup.zpowers (x ^ 4) -> 4 ∣ i := by
  intro i hi; rcases (mem_zpowers_iff_of_mul_self hc.t_mul_t _).mp hi with h | h
  ·have hd := orderOf_dvd_of_pow_eq_one h
   rw [hc.ord] at hd; omega
  ·have h' := pow_eq_pow_iff_modEq.mp h
   rw [hc.ord] at h'; unfold Nat.ModEq at h'; omega
 have hmem : ∀ i : ℕ, 2 ∣ i -> x ^ i ∈ Subgroup.zpowers (x ^ 2) := by
  rintro i ⟨j, rfl⟩; rw [pow_mul]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) j
 have hxm' : x * m * x⁻¹ = m ∨ x * m * x⁻¹ = m * x ^ 4 := by
  rcases (mem_zpowers_iff_of_mul_self hc.t_mul_t _).mp hxm with h | h
  ·exact Or.inl (mul_inv_eq_one.mp h)
  ·right
   rw [mul_inv_eq_iff_eq_mul.mp h]; exact (hc.central m).symm
 rcases hc.mem_zpowers_of_conj_x hxm' with h | h
 ·left
  obtain ⟨i, -, rfl⟩ := exists_pow_lt_orderOf_of_mem_zpowers hpos h; rw [<- pow_mul] at hm2
  have h4 := heven _ hm2; exact hmem i (by omega)
 ·right
  obtain ⟨i, -, hi⟩ := exists_pow_lt_orderOf_of_mem_zpowers hpos h
  have hm : m = a * x ^ i := by
   rw [hi, <- mul_assoc, <- pow_two, hc.sq, one_mul]
  have e : m ^ 2 = x ^ (6 * i) := by
   have e1 : a * x ^ i * a⁻¹ = x ^ (5 * i) := by
    rw [<- conj_pow, hc.conj, <- pow_mul]
   have e2 : a * x ^ i * (a * x ^ i) = (a * x ^ i * a⁻¹) * x ^ i := by
    rw [hc.a_inv]; simp only [mul_assoc]
   rw [hm, pow_two, e2, e1, <- pow_add]; congr 1; omega
  rw [e] at hm2; have h4 := heven _ hm2; rw [<- hi]; exact hmem i (by omega)
theorem O8Cfg.a_ne_one (hc : O8Cfg H x a) : a ≠ 1 := fun e => by
 have h := hc.conj; rw [e, one_mul, inv_one, mul_one] at h
 have h4 : x ^ 4 * x = 1 * x := by rw [<- pow_succ, one_mul, <- h]
 exact hc.t_ne_one (mul_right_cancel h4)
theorem O8Cfg.exists_four (hc : O8Cfg H x a) :
  ∃ A : Subgroup H, (∀ g : H, g ∈ A ↔ g = 1 ∨ g = x ^ 4 ∨ g = a ∨ g = a * x ^ 4) ∧
   ∀ g ∈ A, g ∈ Subgroup.zpowers (x ^ 4) ∨ a * g ∈ Subgroup.zpowers (x ^ 4) := by
 have htt := hc.t_mul_t
 have haa : a * a = 1 := by
  rw [<- pow_two]; exact hc.sq
 obtain ⟨A, hA⟩ := exists_subgroup_union_coset (Subgroup.zpowers (x ^ 4)) haa (fun r hr => by
  rw [hc.conj_of_mem hr]
  exact hr)
 refine ⟨A, fun g => ?_, fun g hg => (hA g).mp hg⟩
 rw [hA, mem_zpowers_iff_of_mul_self htt, mem_zpowers_iff_of_mul_self htt]; constructor
 ·rintro ((h | h) | (h | h))
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr (Or.inl ((eq_inv_of_mul_eq_one_right h).trans hc.a_inv)))
  ·right
   right; right; have e : g = a⁻¹ * (a * g) := by group
   rw [e, h, hc.a_inv]
 ·rintro (h | h | h | h)
  ·exact Or.inl (Or.inl h)
  ·exact Or.inl (Or.inr h)
  ·exact Or.inr (Or.inl (by rw [h, haa]))
  ·exact Or.inr (Or.inr (by rw [h, <- mul_assoc, haa, one_mul]))
theorem O8Cfg.exists_normal_eight_of_commute [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  (hy : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (_hxO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  (hab : ∀ g : H, a * (g * a * g⁻¹) = g * a * g⁻¹ * a)
  (hnn : ¬ ∀ g : H, g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * x ^ 4) :
  ∃ B : Subgroup H, B.Normal ∧ Nat.card B = 8 ∧ (∀ b ∈ B, b ^ 2 = 1) ∧ x ^ 4 ∈ B := by
 classical
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨M, hM⟩ : ∃ M : Subgroup H, M = Subgroup.normalClosure ({a} : Set H) := ⟨_, rfl⟩
 have hMn : M.Normal := hM ▸ Subgroup.normalClosure_normal
 have haM : a ∈ M := hM ▸ Subgroup.subset_normalClosure (Set.mem_singleton a)
 have hconjM : ∀ g : H, g * a * g⁻¹ ∈ M := fun g => hMn.conj_mem a haM g
 have htt := hc.t_mul_t
 have haa : a * a = 1 := by
  rw [<- pow_two]; exact hc.sq
 have h1 : ∀ m ∈ M, ∀ g : H, Commute m (g * a * g⁻¹) := by
  intro m hm; rw [hM] at hm
  refine normalClosure_singleton_induction (P := fun m => ∀ g : H, Commute m (g * a * g⁻¹))
   (fun g => Commute.one_left _) ?_ (fun m n hm hn g => (hm g).mul_left (hn g))
   (fun m hm g => (hm g).inv_left) hm
  intro h g; have e := hab (h⁻¹ * g)
  change h * a * h⁻¹ * (g * a * g⁻¹) = g * a * g⁻¹ * (h * a * h⁻¹)
  calc h * a * h⁻¹ * (g * a * g⁻¹) = h * (a * (h⁻¹ * g * a * (h⁻¹ * g)⁻¹)) * h⁻¹ := by group
   _ = h * ((h⁻¹ * g * a * (h⁻¹ * g)⁻¹) * a) * h⁻¹ := by rw [e]
   _ = g * a * g⁻¹ * (h * a * h⁻¹) := by group
 have h2 : ∀ m ∈ M, ∀ n ∈ M, Commute m n := by
  intro m hm n hn; rw [hM] at hn
  exact normalClosure_singleton_induction (P := fun n => Commute m n) (Commute.one_right _)
   (h1 m hm) (fun _ _ h h' => h.mul_right h') (fun _ h => h.inv_right) hn
 have h3 : ∀ m ∈ M, m ^ 2 = 1 := by
  intro m hm
  have key : m ∈ M ∧ m ^ 2 = 1 := by
   rw [hM] at hm
   exact normalClosure_singleton_induction (P := fun m => m ∈ M ∧ m ^ 2 = 1)
    ⟨M.one_mem, one_pow 2⟩
    (fun g => ⟨hconjM g, by rw [conj_pow, hc.sq, mul_one, mul_inv_cancel]⟩)
    (fun m n hm hn => ⟨M.mul_mem hm.1 hn.1, by
     rw [(h2 m hm.1 n hn.1).mul_pow, hm.2, hn.2, one_mul]⟩)
    (fun m hm => ⟨M.inv_mem hm.1, by rw [inv_pow, hm.2, inv_one]⟩) hm
  exact key.2
 have hinvM : ∀ m ∈ M, m⁻¹ = m := fun m hm =>
  inv_eq_of_mul_eq_one_left (by rw [<- pow_two]; exact h3 m hm)
 have htM : x ^ 4 ∈ M := by
  have e : x ^ 4 = a * (x * a * x⁻¹) := by rw [hc.x_conj_a, <- mul_assoc, haa, one_mul]
  rw [e]; exact M.mul_mem haM (hconjM x)
 have hν : ∀ m ∈ M, m * (x * m * x⁻¹) = 1 ∨ m * (x * m * x⁻¹) = x ^ 4 ∨
   m * (x * m * x⁻¹) = a ∨ m * (x * m * x⁻¹) = a * x ^ 4 := by
  intro m hm; have hxm : x * m * x⁻¹ ∈ M := hMn.conj_mem m hm x; have hνM := M.mul_mem hm hxm
  have hz := (hc.normalClosure_facts (hM ▸ hm)).2.1 _ hy
  have hfix : x * (m * (x * m * x⁻¹)) * x⁻¹ = m * (x * m * x⁻¹) ∨
    x * (m * (x * m * x⁻¹)) * x⁻¹ = m * (x * m * x⁻¹) * x ^ 4 := by
   have e : x * (m * (x * m * x⁻¹)) * x⁻¹ =
     (x ^ 2 * m * (x ^ 2)⁻¹ * m⁻¹) * (m * (x * m * x⁻¹)) := by
    rw [sq_conj]
    have hc1 : Commute (x * m * x⁻¹) (x * (x * m * x⁻¹) * x⁻¹) :=
     h2 _ hxm _ (hMn.conj_mem _ hxm x)
    calc x * (m * (x * m * x⁻¹)) * x⁻¹ = (x * m * x⁻¹) * (x * (x * m * x⁻¹) * x⁻¹) := by group
     _ = (x * (x * m * x⁻¹) * x⁻¹) * (x * m * x⁻¹) := hc1.eq
     _ = x * (x * m * x⁻¹) * x⁻¹ * m⁻¹ * (m * (x * m * x⁻¹)) := by group
   rcases (mem_zpowers_iff_of_mul_self htt _).mp hz with h | h
   ·left
    rw [e, h, one_mul]
   ·right
    rw [e, h]; exact (hc.central _).symm
  by_cases hν1 : m * (x * m * x⁻¹) = 1
  ·exact Or.inl hν1
  by_cases hνt : m * (x * m * x⁻¹) = x ^ 4
  ·exact Or.inr (Or.inl hνt)
  ·exact Or.inr (Or.inr (hc.eq_of_conj_x (h3 _ hνM) hν1 hνt hfix))
 have hA : ∀ m ∈ M, (m * (x * m * x⁻¹) = 1 ∨ m * (x * m * x⁻¹) = x ^ 4) →
   m = 1 ∨ m = x ^ 4 ∨ m = a ∨ m = a * x ^ 4 := by
  intro m hm h
  have hfix : x * m * x⁻¹ = m ∨ x * m * x⁻¹ = m * x ^ 4 := by
   rcases h with h | h
   ·exact Or.inl ((eq_inv_of_mul_eq_one_right h).trans (hinvM m hm))
   ·right
    have e : x * m * x⁻¹ = m⁻¹ * (m * (x * m * x⁻¹)) := by group
    rw [e, h, hinvM m hm]
  by_cases h1 : m = 1
  ·exact Or.inl h1
  by_cases ht : m = x ^ 4
  ·exact Or.inr (Or.inl ht)
  ·exact Or.inr (Or.inr (hc.eq_of_conj_x (h3 m hm) h1 ht hfix))
 have hνmul : ∀ m ∈ M, ∀ n ∈ M, (m * n) * (x * (m * n) * x⁻¹) =
   (m * (x * m * x⁻¹)) * (n * (x * n * x⁻¹)) := by
  intro m hm n hn; have hc1 : Commute n (x * m * x⁻¹) := h2 n hn _ (hMn.conj_mem m hm x)
  calc (m * n) * (x * (m * n) * x⁻¹) = m * (n * (x * m * x⁻¹)) * (x * n * x⁻¹) := by group
   _ = m * ((x * m * x⁻¹) * n) * (x * n * x⁻¹) := by rw [hc1.eq]
   _ = (m * (x * m * x⁻¹)) * (n * (x * n * x⁻¹)) := by group
 have hνa : ∀ m ∈ M, ¬ (m = 1 ∨ m = x ^ 4 ∨ m = a ∨ m = a * x ^ 4) →
   m * (x * m * x⁻¹) = a ∨ m * (x * m * x⁻¹) = a * x ^ 4 := by
  intro m hm hmA; rcases hν m hm with h | h | h | h
  ·exact absurd (hA m hm (Or.inl h)) hmA
  ·exact absurd (hA m hm (Or.inr h)) hmA
  ·exact Or.inl h
  ·exact Or.inr h
 have hat : Commute a (x ^ 4) := hc.central a
 have hprod : ∀ m ∈ M, ∀ n ∈ M, ¬ (m = 1 ∨ m = x ^ 4 ∨ m = a ∨ m = a * x ^ 4) →
   ¬ (n = 1 ∨ n = x ^ 4 ∨ n = a ∨ n = a * x ^ 4) →
   m * n = 1 ∨ m * n = x ^ 4 ∨ m * n = a ∨ m * n = a * x ^ 4 := by
  intro m hm n hn hmA hnA; apply hA _ (M.mul_mem hm hn); rw [hνmul m hm n hn]
  rcases hνa m hm hmA with h | h <;> rcases hνa n hn hnA with h' | h' <;> rw [h, h']
  ·exact Or.inl haa
  ·exact Or.inr (by rw [<- mul_assoc, haa, one_mul])
  ·exact Or.inr (by rw [hat.eq, mul_assoc, haa, mul_one])
  ·exact Or.inl (by rw [<- pow_two, hat.mul_pow, hc.sq, one_mul, pow_two, htt])
 obtain ⟨A, hAmem, hAcos⟩ := hc.exists_four
 have hZ2 : Nat.card (Subgroup.zpowers (x ^ 4)) = 2 := by
  rw [Nat.card_zpowers]; exact orderOf_eq_prime (by rw [pow_two]; exact htt) hc.t_ne_one
 have hZA : Subgroup.zpowers (x ^ 4) < A := by
  refine lt_of_le_of_ne (fun g hg => ?_) (fun e => ?_)
  ·rcases (mem_zpowers_iff_of_mul_self htt g).mp hg with h | h
   ·exact (hAmem g).mpr (Or.inl h)
   ·exact (hAmem g).mpr (Or.inr (Or.inl h))
  ·have h1 : a ∈ Subgroup.zpowers (x ^ 4) := e ▸ (hAmem a).mpr (Or.inr (Or.inr (Or.inl rfl)))
   rcases (mem_zpowers_iff_of_mul_self htt a).mp h1 with h | h
   ·exact hc.a_ne_one h
   ·exact hc.a_ne_t h
 have hA4 : Nat.card A = 4 := by
  have h1 := card_le_two_mul_of_coset (K := Subgroup.zpowers (x ^ 4)) (L := A) a hAcos
  have h2 := two_mul_card_le_of_lt hZA; omega
 obtain ⟨g₁, hg₁⟩ : ∃ g₁ : H, ¬ (g₁ * a * g₁⁻¹ = a ∨ g₁ * a * g₁⁻¹ = a * x ^ 4) := by
  by_contra h
  push Not at h
  exact hnn h
 have hbA : ¬ (g₁ * a * g₁⁻¹ = 1 ∨ g₁ * a * g₁⁻¹ = x ^ 4 ∨ g₁ * a * g₁⁻¹ = a ∨
   g₁ * a * g₁⁻¹ = a * x ^ 4) := by
  rintro (h | h | h | h)
  ·exact hc.a_ne_one (conj_eq_one_iff.mp h)
  ·exact hc.a_ne_t (conj_eq_of_central hc.central h)
  ·exact hg₁ (Or.inl h)
  ·exact hg₁ (Or.inr h)
 have hAM : A < M := by
  refine lt_of_le_of_ne (fun g hg => ?_) (fun e => hbA ((hAmem _).mp (e ▸ hconjM g₁)))
  rcases (hAmem g).mp hg with h | h | h | h
  ·exact h ▸ M.one_mem
  ·exact h ▸ htM
  ·exact h ▸ haM
  ·exact h ▸ M.mul_mem haM htM
 have h8 := two_mul_card_le_of_lt hAM
 have h8' := card_le_two_mul_of_coset (K := A) (L := M) (g₁ * a * g₁⁻¹) (fun m hm => by
  by_cases h : m ∈ A
  ·exact Or.inl h
  ·exact Or.inr ((hAmem _).mpr (hprod _ (hconjM g₁) m hm hbA (fun h' => h ((hAmem m).mpr h')))))
 exact ⟨M, hMn, by omega, h3, htM⟩
theorem card_le_four_mul_of_cosets {G : Type*} [Group G] [Finite G] {K L : Subgroup G}
  (k₁ k₂ k₃ : G) (h : ∀ g ∈ L, g ∈ K ∨ k₁ * g ∈ K ∨ k₂ * g ∈ K ∨ k₃ * g ∈ K) :
  Nat.card L ≤ 4 * Nat.card K := by
 classical
 have hinj : Function.Injective (fun g : L =>
   if h0 : (g : G) ∈ K then (Sum.inl (Sum.inl ⟨g, h0⟩) : (K ⊕ K) ⊕ (K ⊕ K))
   else if h1 : k₁ * (g : G) ∈ K then Sum.inl (Sum.inr ⟨k₁ * g, h1⟩)
   else if h2 : k₂ * (g : G) ∈ K then Sum.inr (Sum.inl ⟨k₂ * g, h2⟩)
   else Sum.inr (Sum.inr ⟨k₃ * g,
    ((h g g.2).resolve_left h0).resolve_left h1 |>.resolve_left h2⟩)) := by
  intro g₁ g₂ he; simp only at he
  split_ifs at he with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 <;>
   first
   | exact Subtype.ext (Subtype.mk.inj (Sum.inl.inj (Sum.inl.inj he)))
   | exact Subtype.ext (mul_left_cancel (Subtype.mk.inj (Sum.inr.inj (Sum.inl.inj he))))
   | exact Subtype.ext (mul_left_cancel (Subtype.mk.inj (Sum.inl.inj (Sum.inr.inj he))))
   | exact Subtype.ext (mul_left_cancel (Subtype.mk.inj (Sum.inr.inj (Sum.inr.inj he))))
   | exact absurd he (by simp)
 have h1 := Nat.card_le_card_of_injective _ hinj; rw [Nat.card_sum, Nat.card_sum] at h1; omega
theorem mem_zpowers_pow_four_or {g : H} (hg : g ∈ Subgroup.zpowers (x ^ 2)) :
  g ∈ Subgroup.zpowers (x ^ 4) ∨ g * x ^ 2 ∈ Subgroup.zpowers (x ^ 4) := by
 obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
 have h4 : (x ^ 2) ^ (2 : ℤ) = x ^ 4 := by
  rw [zpow_ofNat, <- pow_mul]
 rcases Int.even_or_odd' k with ⟨j, hj | hj⟩
 ·left
  rw [hj, zpow_mul, h4]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) j
 ·right
  have e : (x ^ 2) ^ (2 * j + 1) * x ^ 2 = (x ^ 4) ^ (j + 1) := by
   rw [zpow_add, zpow_mul, h4, zpow_one, mul_assoc, <- pow_add, zpow_add, zpow_one]
  rw [hj, e]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
theorem O8Cfg.nu_fixed [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  (hy : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) {m : H} (hm : m ∈ Subgroup.normalClosure ({a} : Set H)) :
  x * (m * (x * m * x⁻¹)) * x⁻¹ * (m * (x * m * x⁻¹))⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
 have hp : x * m * x⁻¹ ∈ Subgroup.normalClosure ({a} : Set H) :=
  Subgroup.normalClosure_normal.conj_mem m hm x
 have e : x * (m * (x * m * x⁻¹)) * x⁻¹ * (m * (x * m * x⁻¹))⁻¹ =
   ((x * m * x⁻¹) * (x * (x * m * x⁻¹) * x⁻¹ * m⁻¹) * (x * m * x⁻¹)⁻¹) *
    ((x * m * x⁻¹) * m * (x * m * x⁻¹)⁻¹ * m⁻¹) := by group
 have h1 : x * (x * m * x⁻¹) * x⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
  rw [<- sq_conj]; exact (hc.normalClosure_facts hm).2.1 _ hy
 rw [e, hc.conj_of_mem h1]
 exact Subgroup.mul_mem _ h1 ((hc.normalClosure_facts hm).2.1 _ (hc.normalClosure_facts hp).1)
theorem O8Cfg.card_normalClosure_le [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
    (hy : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) :
    Nat.card (Subgroup.normalClosure ({a} : Set H)) ≤ 32 ∧
      (x ^ 2 ∉ Subgroup.normalClosure ({a} : Set H) →
        Nat.card (Subgroup.normalClosure ({a} : Set H)) ≤ 8) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨M, hM⟩ : ∃ M : Subgroup H, M = Subgroup.normalClosure ({a} : Set H) := ⟨_, rfl⟩; rw [<- hM]
  have hMn : M.Normal := hM ▸ Subgroup.normalClosure_normal
  have haM : a ∈ M := hM ▸ Subgroup.subset_normalClosure (Set.mem_singleton a)
  have hf : ∀ m ∈ M, m ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧
      (∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * m * o⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)) ∧
      m ^ 2 ∈ Subgroup.zpowers (x ^ 4) := fun m hm => hc.normalClosure_facts (hM ▸ hm)
  have htt := hc.t_mul_t
  have haa : a * a = 1 := by
    rw [<- pow_two]; exact hc.sq
  have htM : x ^ 4 ∈ M := by
    have e : x ^ 4 = a * (x * a * x⁻¹) := by rw [hc.x_conj_a, <- mul_assoc, haa, one_mul]
    rw [e]; exact M.mul_mem haM (hMn.conj_mem a haM x)
  have hZM : Subgroup.zpowers (x ^ 4) ≤ M := Subgroup.zpowers_le.mpr htM
  have hay : a * x ^ 2 = x ^ 2 * a := by
    have e : a * x ^ 2 * a⁻¹ = x ^ 2 := by
      rw [<- conj_pow, hc.conj, <- pow_mul, show 5 * 2 = 8 + 2 from rfl, pow_add, hc.pow_eight,
        one_mul]
    exact mul_inv_eq_iff_eq_mul.mp e
  obtain ⟨ν, hν⟩ : ∃ ν : H -> H, ∀ m : H, ν m = m * (x * m * x⁻¹) := ⟨_, fun _ => rfl⟩
  have hνM : ∀ m ∈ M, ν m ∈ M := fun m hm => by
    rw [hν]; exact M.mul_mem hm (hMn.conj_mem m hm x)
  have hνfix : ∀ m ∈ M, x * ν m * x⁻¹ * (ν m)⁻¹ ∈ Subgroup.zpowers (x ^ 4) := fun m hm => by
    rw [hν]; exact hc.nu_fixed hy (hM ▸ hm)
  have hνmul : ∀ m ∈ M, ∀ n ∈ M, ν (m * n) * (ν m * ν n)⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
    intro m hm n hn; have hp : x * m * x⁻¹ ∈ M := hMn.conj_mem m hm x
    have e : (m * n) * (x * (m * n) * x⁻¹) * ((m * (x * m * x⁻¹)) * (n * (x * n * x⁻¹)))⁻¹ =
        m * (n * (x * m * x⁻¹) * n⁻¹ * (x * m * x⁻¹)⁻¹) * m⁻¹ := by group
    rw [hν, hν, hν, e, hc.conj_of_mem ((hf _ hp).2.1 n (hf n hn).1)]
    exact (hf _ hp).2.1 n (hf n hn).1
  obtain ⟨K, hK⟩ : ∃ K : Subgroup H, ∀ m : H, m ∈ K ↔
      m ∈ M ∧ x * m * x⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
    refine ⟨{ carrier := {m | m ∈ M ∧ x * m * x⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)}
              one_mem' := ⟨M.one_mem, by
                rw [mul_one, mul_inv_cancel, inv_one, mul_one]
                exact Subgroup.one_mem _⟩
              mul_mem' := ?_
              inv_mem' := ?_ }, fun m => Iff.rfl⟩
    · rintro m n ⟨hm, hm'⟩ ⟨hn, hn'⟩
      refine ⟨M.mul_mem hm hn, ?_⟩
      have e : x * (m * n) * x⁻¹ * (m * n)⁻¹ =
          (x * m * x⁻¹ * m⁻¹) * (m * (x * n * x⁻¹ * n⁻¹) * m⁻¹) := by group
      rw [e, hc.conj_of_mem hn']; exact Subgroup.mul_mem _ hm' hn'
    · rintro m ⟨hm, hm'⟩
      refine ⟨M.inv_mem hm, ?_⟩
      have e : x * m⁻¹ * x⁻¹ * m⁻¹⁻¹ = (m⁻¹ * (x * m * x⁻¹ * m⁻¹) * m⁻¹⁻¹)⁻¹ := by group
      rw [e, hc.conj_of_mem hm']; exact Subgroup.inv_mem _ hm'
  have hKF : ∀ k ∈ K, k ∈ Subgroup.zpowers (x ^ 2) ∨ a * k ∈ Subgroup.zpowers (x ^ 2) :=
    fun k hk => hc.mem_of_fixed (hf k ((hK k).mp hk).1).2.2 ((hK k).mp hk).2
  have hy4 : Nat.card (Subgroup.zpowers (x ^ 2)) = 4 := by
    rw [Nat.card_zpowers]; refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
    · rw [pow_one, <- pow_mul]
      exact hc.t_ne_one
    · rw [<- pow_mul]
      exact hc.pow_eight
  have hK8 : Nat.card K ≤ 8 := by
    have h1 := card_le_two_mul_of_coset (K := Subgroup.zpowers (x ^ 2)) (L := K) a hKF; omega
  have hνK : ∀ m ∈ M, ν m ∈ Subgroup.zpowers (x ^ 4) -> m ∈ K := by
    intro m hm h; refine (hK m).mpr ⟨hm, ?_⟩
    have e : x * m * x⁻¹ * m⁻¹ = (m⁻¹ * (m * (x * m * x⁻¹)) * m⁻¹⁻¹) * (m ^ 2)⁻¹ := by
      rw [pow_two]; group
    rw [hν] at h; rw [e, hc.conj_of_mem h]
    exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ (hf m hm).2.2)
  have key : ∀ k ∈ M, ∀ m ∈ M, ∀ f : H, f ^ 2 ∈ Subgroup.zpowers (x ^ 4) →
      ν k * f ∈ Subgroup.zpowers (x ^ 4) -> ν m * f ∈ Subgroup.zpowers (x ^ 4) -> k * m ∈ K := by
    intro k hk m hm f hf2 h1 h2; apply hνK _ (M.mul_mem hk hm)
    have e : ν (k * m) = (ν (k * m) * (ν k * ν m)⁻¹) *
        ((ν k * f) * (f⁻¹ * (ν m * f) * f⁻¹⁻¹) * (f ^ 2)⁻¹) := by
      rw [pow_two]; group
    rw [e, hc.conj_of_mem h2]
    exact Subgroup.mul_mem _ (hνmul k hk m hm)
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) (Subgroup.inv_mem _ hf2))
  have hrep : ∀ f : H, f ^ 2 ∈ Subgroup.zpowers (x ^ 4) →
      ∃ k : H, ∀ m ∈ M, ν m * f ∈ Subgroup.zpowers (x ^ 4) -> k * m ∈ K := by
    intro f hf2; by_cases h : ∃ k ∈ M, ν k * f ∈ Subgroup.zpowers (x ^ 4)
    · obtain ⟨k, hk, hk'⟩ := h
      exact ⟨k, fun m hm hm' => key k hk m hm f hf2 hk' hm'⟩
    · exact ⟨1, fun m hm hm' => absurd ⟨m, hm, hm'⟩ h⟩
  have hy2 : (x ^ 2) ^ 2 ∈ Subgroup.zpowers (x ^ 4) := by
    rw [<- pow_mul]; exact Subgroup.mem_zpowers _
  have ha2 : a ^ 2 ∈ Subgroup.zpowers (x ^ 4) := by
    rw [hc.sq]; exact Subgroup.one_mem _
  have hay2 : (a * x ^ 2) ^ 2 ∈ Subgroup.zpowers (x ^ 4) := by
    rw [(show Commute a (x ^ 2) from hay).mul_pow, hc.sq, one_mul]
    exact hy2
  have hclass : ∀ m ∈ M, ν m ∈ Subgroup.zpowers (x ^ 4) ∨ ν m * x ^ 2 ∈ Subgroup.zpowers (x ^ 4) ∨
      ν m * a ∈ Subgroup.zpowers (x ^ 4) ∨ ν m * (a * x ^ 2) ∈ Subgroup.zpowers (x ^ 4) := by
    intro m hm; rcases hc.mem_of_fixed (hf _ (hνM m hm)).2.2 (hνfix m hm) with h | h
    · rcases mem_zpowers_pow_four_or h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · have hco : ν m * a = a * ν m * ((a * ν m)⁻¹ * (ν m * a)) := by group
      have hz : (a * ν m)⁻¹ * (ν m * a) ∈ Subgroup.zpowers (x ^ 4) := by
        have e : (a * ν m)⁻¹ * (ν m * a) = (ν m)⁻¹ * (a * ν m * a⁻¹ * (ν m)⁻¹) * (ν m)⁻¹⁻¹ := by
          have e1 : (a * ν m)⁻¹ * (ν m * a) = (ν m)⁻¹ * a⁻¹ * ν m * a := by group
          have e2 : (ν m)⁻¹ * (a * ν m * a⁻¹ * (ν m)⁻¹) * (ν m)⁻¹⁻¹ = (ν m)⁻¹ * a * ν m * a⁻¹ := by
            group
          rw [e1, e2, hc.a_inv]
        rw [e, hc.conj_of_mem ((hf _ (hνM m hm)).2.1 a hc.a_mem)]
        exact (hf _ (hνM m hm)).2.1 a hc.a_mem
      rcases mem_zpowers_pow_four_or h with h' | h'
      · right
        right; left; rw [hco]; exact Subgroup.mul_mem _ h' hz
      · right
        right; right
        have e : ν m * (a * x ^ 2) = (a * ν m * x ^ 2) *
            ((x ^ 2)⁻¹ * ((a * ν m)⁻¹ * (ν m * a)) * (x ^ 2)⁻¹⁻¹) := by group
        rw [e, hc.conj_of_mem hz]; exact Subgroup.mul_mem _ h' hz
  obtain ⟨k₁, hk₁⟩ := hrep (x ^ 2) hy2; obtain ⟨k₂, hk₂⟩ := hrep a ha2
  obtain ⟨k₃, hk₃⟩ := hrep (a * x ^ 2) hay2; refine ⟨?_, fun hyM => ?_⟩
  · have h1 := card_le_four_mul_of_cosets (K := K) (L := M) k₁ k₂ k₃ (fun m hm => by
      rcases hclass m hm with h | h | h | h
      · exact Or.inl (hνK m hm h)
      · exact Or.inr (Or.inl (hk₁ m hm h))
      · exact Or.inr (Or.inr (Or.inl (hk₂ m hm h)))
      · exact Or.inr (Or.inr (Or.inr (hk₃ m hm h))))
    omega
  · have hno1 : ∀ m ∈ M, ¬ m * x ^ 2 ∈ Subgroup.zpowers (x ^ 4) := fun m hm h =>
      hyM ((M.mul_mem_cancel_left hm).mp (hZM h))
    have hno2 : ∀ m ∈ M, ¬ m * (a * x ^ 2) ∈ Subgroup.zpowers (x ^ 4) := fun m hm h =>
      hyM ((M.mul_mem_cancel_left haM).mp ((M.mul_mem_cancel_left hm).mp (hZM h)))
    have hZ2 : Nat.card (Subgroup.zpowers (x ^ 4)) = 2 := by
      rw [Nat.card_zpowers]; exact orderOf_eq_prime (by rw [pow_two]; exact htt) hc.t_ne_one
    have hK4 : Nat.card K ≤ 4 := by
      have h1 := card_le_two_mul_of_coset (K := Subgroup.zpowers (x ^ 4)) (L := K) a
        (fun k hk => by
          have hkM := ((hK k).mp hk).1; rcases hKF k hk with h | h
          · rcases mem_zpowers_pow_four_or h with h' | h'
            · exact Or.inl h'
            · exact absurd h' (hno1 k hkM)
          · rcases mem_zpowers_pow_four_or h with h' | h'
            · exact Or.inr h'
            · exact absurd h' (hno1 _ (M.mul_mem haM hkM)))
      omega
    have h1 := card_le_two_mul_of_coset (K := K) (L := M) k₂ (fun m hm => by
      rcases hclass m hm with h | h | h | h
      · exact Or.inl (hνK m hm h)
      · exact absurd h (hno1 _ (hνM m hm))
      · exact Or.inr (hk₂ m hm h)
      · exact absurd h (hno2 _ (hνM m hm)))
    omega
theorem O8Cfg.conj_fixed_of_three [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  (hy : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hxO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) {m : H}
  (hx : x * m * x⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4))
  (hO : ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * m * o⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4))
  (h3 : ∀ u : H, u ^ 3 = 1 -> u * m * u⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)) (g : H) :
  x * (g * m * g⁻¹) * x⁻¹ * (g * m * g⁻¹)⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
 classical
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hP : ∀ k₁ k₂ : H, k₁ * m * k₁⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) →
   k₂ * m * k₂⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) →
   (k₁ * k₂) * m * (k₁ * k₂)⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
  intro k₁ k₂ h1 h2
  have e : (k₁ * k₂) * m * (k₁ * k₂)⁻¹ * m⁻¹ =
    (k₁ * (k₂ * m * k₂⁻¹ * m⁻¹) * k₁⁻¹) * (k₁ * m * k₁⁻¹ * m⁻¹) := by group
  rw [e, hc.conj_of_mem h2]; exact Subgroup.mul_mem _ h2 h1
 obtain ⟨O, hOdef⟩ : ∃ O : Subgroup H, O = (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := ⟨_, rfl⟩
 have hOn : O.Normal := hOdef ▸ normalPCore_normal 2
 have hOp : IsPGroup 2 O := hOdef ▸ normalPCore_isPGroup 2
 have hObot : (sSup {N₉ : Subgroup (H ⧸ O) | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup (H ⧸ O)) = ⊥ := by
  subst hOdef; exact normalPCore_quotient_eq_bot 2
 have hs := hc.gc.qStr_quotient O hObot (hOdef ▸ hy) (hOdef ▸ hxO)
 obtain ⟨k, hk⟩ : ∃ k : H, k = g⁻¹ := ⟨_, rfl⟩; have hgk : g = k⁻¹ := by rw [hk, inv_inv]
 have hr := hs.commutator (QuotientGroup.mk' O k) (QuotientGroup.mk' O x)
 obtain ⟨-, hlift⟩ := exists_lift_of_pow_three O hOp ⊤ le_top (fun _ => Subgroup.mem_top _)
 obtain ⟨-, u, hu, hu3, -⟩ := hlift _ (hs.exp _ hr)
 have ho : u⁻¹ * (k * x * k⁻¹ * x⁻¹) ∈ O := by
  apply QuotientGroup.eq.mp
  change QuotientGroup.mk' O u = QuotientGroup.mk' O (k * x * k⁻¹ * x⁻¹); rw [hu]
  simp only [map_mul, map_inv]
 have hkx : k * x * k⁻¹ = u * (u⁻¹ * (k * x * k⁻¹ * x⁻¹)) * x := by group
 have hfix : (k * x * k⁻¹) * m * (k * x * k⁻¹)⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
  rw [hkx]; exact hP _ _ (hP _ _ (h3 u hu3) (hO _ (hOdef ▸ ho))) hx
 have e : x * (k⁻¹ * m * k⁻¹⁻¹) * x⁻¹ * (k⁻¹ * m * k⁻¹⁻¹)⁻¹ =
   k⁻¹ * ((k * x * k⁻¹) * m * (k * x * k⁻¹)⁻¹ * m⁻¹) * k⁻¹⁻¹ := by group
 rw [hgk, e, hc.conj_of_mem hfix]; exact hfix
theorem O8Cfg.normal_four_of_three [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
  (hy : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hxO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  (h3 : ∀ u : H, u ^ 3 = 1 -> u * a * u⁻¹ = a ∨ u * a * u⁻¹ = a * x ^ 4) (g : H) :
  g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * x ^ 4 := by
 have hPof : ∀ k : H, (k * a * k⁻¹ = a ∨ k * a * k⁻¹ = a * x ^ 4) →
   k * a * k⁻¹ * a⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
  rintro k (h | h)
  ·rw [h, mul_inv_cancel]
   exact Subgroup.one_mem _
  ·rw [h, mul_assoc, <- hc.central a⁻¹, <- mul_assoc, mul_inv_cancel, one_mul]
   exact Subgroup.mem_zpowers _
 have hfix := hc.conj_fixed_of_three hy hxO (hPof x (Or.inr hc.x_conj_a))
  (fun o ho => hPof o (hc.conj_a_of_mem ho)) (fun u hu => hPof u (h3 u hu)) g
 refine hc.eq_of_conj_x (by rw [conj_pow, hc.sq, mul_one, mul_inv_cancel])
  (fun h => hc.a_ne_one (conj_eq_one_iff.mp h))
  (fun h => hc.a_ne_t (conj_eq_of_central hc.central h)) ?_
 rcases (mem_zpowers_iff_of_mul_self hc.t_mul_t _).mp hfix with h | h
 ·exact Or.inl (mul_inv_eq_one.mp h)
 ·right
  rw [mul_inv_eq_iff_eq_mul.mp h]; exact (hc.central _).symm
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
theorem card_chain_ge {G : Type*} [Group G] [Finite G] {S : Subgroup G} {a a' m₃ a₅ : G}
  (hS : ∀ w : G, w = a ∨ w = a' ∨ w = m₃ ∨ w = a₅ -> ∀ s ∈ S, Commute s w)
  (h1 : ¬ Commute a a') (h2 : Commute m₃ a)
  (h3 : Commute m₃ a') (h4 : Commute a₅ a) (h5 : Commute a₅ a') (h6 : ¬ Commute m₃ a₅) :
  16 * Nat.card S ≤ Nat.card (S ⊔ Subgroup.zpowers a ⊔ Subgroup.zpowers a' ⊔
   Subgroup.zpowers m₃ ⊔ Subgroup.zpowers a₅ : Subgroup G) := by
 have step : ∀ (T : Subgroup G) (e w : G), (∀ s ∈ T, Commute s w) -> ¬ Commute e w →
   T < T ⊔ Subgroup.zpowers e := by
  intro T e w hT he; refine lt_of_le_of_ne le_sup_left (fun h => he (hT e ?_))
  rw [h]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers e)
 have ext : ∀ (T : Subgroup G) (e w : G), (∀ s ∈ T, Commute s w) -> Commute e w →
   ∀ s ∈ T ⊔ Subgroup.zpowers e, Commute s w := by
  intro T e w hT he s hs
  have hle : T ⊔ Subgroup.zpowers e ≤ Subgroup.centralizer ({w} : Set G) :=
   sup_le (fun s hs => Subgroup.mem_centralizer_singleton_iff.mpr (hT s hs).eq)
    (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr he.eq))
  exact Subgroup.mem_centralizer_singleton_iff.mp (hle hs)
 have hSa := hS a (Or.inl rfl); have hSa' := hS a' (Or.inr (Or.inl rfl))
 have hSm := hS m₃ (Or.inr (Or.inr (Or.inl rfl))); have hS5 := hS a₅ (Or.inr (Or.inr (Or.inr rfl)))
 have c1 := two_mul_card_le_of_lt (step S a a' hSa' h1)
 have c2 := two_mul_card_le_of_lt (step _ a' a (ext S a a hSa (Commute.refl a))
  (fun h => h1 h.symm))
 have c3 := two_mul_card_le_of_lt (step _ m₃ a₅
  (ext _ a' a₅ (ext S a a₅ hS5 h4.symm) h5.symm) h6)
 have c4 := two_mul_card_le_of_lt (step _ a₅ m₃
  (ext _ m₃ m₃ (ext _ a' m₃ (ext S a m₃ hSm h2.symm) h3.symm) (Commute.refl m₃))
  (fun h => h6 h.symm))
 omega
theorem O8Cfg.exists_shape_of_not_commute [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
    (hy : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hxO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) {g₀ : H}
    (hg₀ : a * (g₀ * a * g₀⁻¹) ≠ g₀ * a * g₀⁻¹ * a) :
    (∃ M : Subgroup H, M.Normal ∧ Nat.card M = 32 ∧ a ∈ M ∧ x ^ 2 ∈ M ∧ M ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧
      (∀ m ∈ M, ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * m * o⁻¹ = m ∨ o * m * o⁻¹ = m * x ^ 4) ∧
      (∀ m ∈ M, m ^ 2 = 1 ∨ m ^ 2 = x ^ 4) ∧
      (∀ m ∈ M, (∀ n ∈ M, m * n = n * m) -> m = 1 ∨ m = x ^ 4) ∧
      (∀ K : Subgroup H, K.Normal -> a ∈ K -> M ≤ K)) ∨
    (∃ (c : H) (Q : Subgroup H), Q.Normal ∧ Nat.card Q = 8 ∧ Q ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧
      (c = x ^ 2 ∨ c = x ^ 2 * a) ∧ (∀ g : H, g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹) ∧
      (∀ q ∈ Q, c * q = q * c) ∧ c⁻¹ * a ∈ Q ∧ x ^ 4 ∈ Q ∧
      (∀ q ∈ Q, q ^ 2 = 1 -> q = 1 ∨ q = x ^ 4) ∧ ∃ u : H, u ^ 3 = 1 ∧ ∃ q ∈ Q, u * q * u⁻¹ ≠ q) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨M, hM⟩ : ∃ M : Subgroup H, M = Subgroup.normalClosure ({a} : Set H) := ⟨_, rfl⟩
  have hMn : M.Normal := hM ▸ Subgroup.normalClosure_normal
  have haM : a ∈ M := hM ▸ Subgroup.subset_normalClosure (Set.mem_singleton a)
  have hf : ∀ m ∈ M, m ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧
      (∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * m * o⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)) ∧
      m ^ 2 ∈ Subgroup.zpowers (x ^ 4) := fun m hm => hc.normalClosure_facts (hM ▸ hm)
  have hcard := hc.card_normalClosure_le hy; rw [<- hM] at hcard; have htt := hc.t_mul_t
  have htne := hc.t_ne_one
  have haa : a * a = 1 := by
    rw [<- pow_two]; exact hc.sq
  have htM : x ^ 4 ∈ M := by
    have e : x ^ 4 = a * (x * a * x⁻¹) := by rw [hc.x_conj_a, <- mul_assoc, haa, one_mul]
    rw [e]; exact M.mul_mem haM (hMn.conj_mem a haM x)
  have hZM : Subgroup.zpowers (x ^ 4) ≤ M := Subgroup.zpowers_le.mpr htM
  have hZt := mem_zpowers_iff_of_mul_self htt
  have hcen : ∀ z ∈ Subgroup.zpowers (x ^ 4), ∀ w : H, Commute w z :=
    fun z hz w => hc.central_of_mem hz w
  have hsq1 : ∀ z ∈ Subgroup.zpowers (x ^ 4), z * z = 1 := by
    intro z hz; rcases (hZt z).mp hz with h | h
    · rw [h, one_mul]
    · rw [h, htt]
  have hZ2 : Nat.card (Subgroup.zpowers (x ^ 4)) = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by rw [pow_two]; exact htt) htne
  have hay : a * x ^ 2 = x ^ 2 * a := by
    have e : a * x ^ 2 * a⁻¹ = x ^ 2 := by
      rw [<- conj_pow, hc.conj, <- pow_mul, show 5 * 2 = 8 + 2 from rfl, pow_add, hc.pow_eight,
        one_mul]
    exact mul_inv_eq_iff_eq_mul.mp e
  obtain ⟨a', ha'⟩ : ∃ a' : H, a' = g₀ * a * g₀⁻¹ := ⟨_, rfl⟩; rw [<- ha'] at hg₀
  have ha'M : a' ∈ M := ha' ▸ hMn.conj_mem a haM g₀
  have ha'2 : a' ^ 2 = 1 := by rw [ha', conj_pow, hc.sq, mul_one, mul_inv_cancel]
  have ha'inv : a'⁻¹ = a' := inv_eq_of_mul_eq_one_left (by rw [<- pow_two]; exact ha'2)
  have ha'a' : a' * a' = 1 := by
    rw [<- pow_two]; exact ha'2
  have hd4 : (a' * a) * (a * a') = 1 := by
    rw [mul_assoc, <- mul_assoc a, haa, one_mul, ha'a']
  have hnc : ¬ Commute a a' := hg₀
  have hκ : ∀ m ∈ M, ∀ e ∈ M, m * e * m⁻¹ * e⁻¹ ∈ Subgroup.zpowers (x ^ 4) :=
    fun m hm e he => (hf e he).2.1 m (hf m hm).1
  have hκ1 : ∀ m e : H, m * e * m⁻¹ * e⁻¹ = 1 ↔ Commute m e := fun m e =>
    ⟨fun h => mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h), fun h => by
      rw [h.eq, mul_inv_cancel_right, mul_inv_cancel]⟩
  have hκmul : ∀ m ∈ M, ∀ n ∈ M, ∀ e ∈ M, (m * n) * e * (m * n)⁻¹ * e⁻¹ =
      (m * e * m⁻¹ * e⁻¹) * (n * e * n⁻¹ * e⁻¹) := by
    intro m hm n hn e he
    have e1 : (m * n) * e * (m * n)⁻¹ * e⁻¹ =
        (m * (n * e * n⁻¹ * e⁻¹) * m⁻¹) * (m * e * m⁻¹ * e⁻¹) := by group
    rw [e1, hc.conj_of_mem (hκ n hn e he)]; exact ((hcen _ (hκ n hn e he) _).eq).symm
  have hκaa' : a * a' * a⁻¹ * a'⁻¹ = x ^ 4 :=
    ((hZt _).mp (hκ a haM a' ha'M)).resolve_left (fun h => hnc ((hκ1 a a').mp h))
  have hκa'a : a' * a * a'⁻¹ * a⁻¹ = x ^ 4 :=
    ((hZt _).mp (hκ a' ha'M a haM)).resolve_left (fun h => hnc ((hκ1 a' a).mp h).symm)
  have hsqaa' : (a * a') ^ 2 = x ^ 4 := by
    rw [hc.a_inv, ha'inv] at hκaa'; rw [pow_two, <- hκaa']; simp only [mul_assoc]
  have hdM : ∀ d : H, (d = 1 ∨ d = a ∨ d = a' ∨ d = a' * a) -> d ∈ M := by
    rintro d (h | h | h | h)
    · exact h ▸ M.one_mem
    · exact h ▸ haM
    · exact h ▸ ha'M
    · exact h ▸ M.mul_mem ha'M haM
  have hdcomm : ∀ d : H, (d = 1 ∨ d = a ∨ d = a' ∨ d = a' * a) -> ∀ w : H, Commute w a →
      Commute w a' -> Commute w d := by
    rintro d (h | h | h | h) w hw hw'
    · exact h ▸ Commute.one_right w
    · exact h ▸ hw
    · exact h ▸ hw'
    · exact h ▸ hw'.mul_right hw
  have hadj : ∀ m ∈ M, ∃ d : H, (d = 1 ∨ d = a ∨ d = a' ∨ d = a' * a) ∧ Commute (m * d) a ∧
      Commute (m * d) a' := by
    intro m hm
    have key : ∀ d ∈ M, m * a * m⁻¹ * a⁻¹ = d * a * d⁻¹ * a⁻¹ →
        m * a' * m⁻¹ * a'⁻¹ = d * a' * d⁻¹ * a'⁻¹ -> Commute (m * d) a ∧ Commute (m * d) a' := by
      intro d hd h1 h2; refine ⟨(hκ1 _ _).mp ?_, (hκ1 _ _).mp ?_⟩
      · rw [hκmul m hm d hd a haM, h1]
        exact hsq1 _ (hκ d hd a haM)
      · rw [hκmul m hm d hd a' ha'M, h2]
        exact hsq1 _ (hκ d hd a' ha'M)
    rcases (hZt _).mp (hκ m hm a haM) with h1 | h1 <;>
      rcases (hZt _).mp (hκ m hm a' ha'M) with h2 | h2
    · exact ⟨1, Or.inl rfl, key 1 M.one_mem (by rw [h1]; group) (by rw [h2]; group)⟩
    · exact ⟨a, Or.inr (Or.inl rfl), key a haM (by rw [h1]; group) (by rw [h2, hκaa'])⟩
    · exact ⟨a', Or.inr (Or.inr (Or.inl rfl)), key a' ha'M (by rw [h1, hκa'a])
        (by rw [h2]; group)⟩
    · refine ⟨a' * a, Or.inr (Or.inr (Or.inr rfl)), key _ (M.mul_mem ha'M haM) ?_ ?_⟩
      · rw [h1, hκmul a' ha'M a haM a haM, hκa'a]
        group
      · rw [h2, hκmul a' ha'M a haM a' ha'M, hκaa']
        group
  obtain ⟨Z, hZ⟩ : ∃ Z : Subgroup H, ∀ m : H, m ∈ Z ↔ m ∈ M ∧ ∀ n ∈ M, Commute m n := by
    refine ⟨{ carrier := {m | m ∈ M ∧ ∀ n ∈ M, Commute m n}
              one_mem' := ⟨M.one_mem, fun n _ => Commute.one_left n⟩
              mul_mem' := fun h1 h2 => ⟨M.mul_mem h1.1 h2.1, fun n hn =>
                (h1.2 n hn).mul_left (h2.2 n hn)⟩
              inv_mem' := fun h1 => ⟨M.inv_mem h1.1, fun n hn => (h1.2 n hn).inv_left⟩ },
      fun m => Iff.rfl⟩
  have hZn : ∀ z ∈ Z, ∀ g : H, g * z * g⁻¹ ∈ Z := by
    intro z hz g; refine (hZ _).mpr ⟨hMn.conj_mem z ((hZ z).mp hz).1 g, fun n hn => ?_⟩
    have h1 := ((hZ z).mp hz).2 _ (hMn.conj_mem n hn g⁻¹)
    change g * z * g⁻¹ * n = n * (g * z * g⁻¹)
    calc g * z * g⁻¹ * n = g * (z * (g⁻¹ * n * g⁻¹⁻¹)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * n * g⁻¹⁻¹) * z) * g⁻¹ := by rw [h1.eq]
      _ = n * (g * z * g⁻¹) := by group
  have hZtZ : Subgroup.zpowers (x ^ 4) ≤ Z := fun z hz =>
    (hZ z).mpr ⟨hZM hz, fun n _ => (hcen z hz n).symm⟩
  have haZ : a ∉ Z := fun h => hnc (((hZ a).mp h).2 a' ha'M)
  have hZfix : ∀ d ∈ Z, d ^ 2 = 1 -> x * d * x⁻¹ * d⁻¹ ∈ Subgroup.zpowers (x ^ 4) →
      d ∈ Subgroup.zpowers (x ^ 4) := by
    intro d hd hd2 hfix
    rcases hc.mem_of_fixed (by rw [hd2]; exact Subgroup.one_mem _) hfix with h | h
    · rcases mem_zpowers_pow_four_or h with h' | h'
      · exact h'
      · exfalso
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
        have hcm : Commute ((x ^ 2) ^ k) (x ^ 2) := (Commute.refl (x ^ 2)).zpow_left k
        have e : ((x ^ 2) ^ k * x ^ 2) ^ 2 = x ^ 4 := by
          rw [hcm.mul_pow, hd2, one_mul, <- pow_mul]
        have e' : ((x ^ 2) ^ k * x ^ 2) ^ 2 = 1 := by
          rw [pow_two]; exact hsq1 _ h'
        exact htne (e.symm.trans e')
    · rcases mem_zpowers_pow_four_or h with h' | h'
      · exact absurd ((Z.mul_mem_cancel_right hd).mp (hZtZ h')) haZ
      · exfalso
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
        have hcm : Commute (a * d) (x ^ 2) := hk ▸ (Commute.refl (x ^ 2)).zpow_left k
        have had : Commute a d := (((hZ d).mp hd).2 a haM).symm
        have e : (a * d * x ^ 2) ^ 2 = x ^ 4 := by
          rw [hcm.mul_pow, had.mul_pow, hc.sq, hd2, one_mul, one_mul, <- pow_mul]
        have e' : (a * d * x ^ 2) ^ 2 = 1 := by
          rw [pow_two]; exact hsq1 _ h'
        exact htne (e.symm.trans e')
  have hZinv : ∀ d ∈ Z, d ^ 2 = 1 -> d ∈ Subgroup.zpowers (x ^ 4) := by
    intro d hd hd2; by_cases hfix : x * d * x⁻¹ * d⁻¹ ∈ Subgroup.zpowers (x ^ 4)
    · exact hZfix d hd hd2 hfix
    · exfalso
      have hdM := ((hZ d).mp hd).1; have hxd : x * d * x⁻¹ ∈ Z := hZn d hd x
      have hcm : Commute d (x * d * x⁻¹) := ((hZ d).mp hd).2 _ ((hZ _).mp hxd).1
      have h2 : (d * (x * d * x⁻¹)) ^ 2 = 1 := by
        rw [hcm.mul_pow, hd2, conj_pow, hd2, mul_one, mul_inv_cancel, one_mul]
      have h3 := hZfix _ (Z.mul_mem hd hxd) h2 (hc.nu_fixed hy (hM ▸ hdM)); apply hfix
      have e : x * d * x⁻¹ * d⁻¹ = (d⁻¹ * (d * (x * d * x⁻¹)) * d⁻¹⁻¹) * (d ^ 2)⁻¹ := by
        rw [pow_two]; group
      rw [e, hc.conj_of_mem h3, hd2, inv_one, mul_one]; exact h3
  have hexn : ∀ m₃ ∈ M, m₃ ∉ Z -> ∃ n ∈ M, ¬ Commute m₃ n := by
    intro m₃ hm₃ hm₃Z; by_contra h
    push Not at h
    exact hm₃Z ((hZ m₃).mpr ⟨hm₃, h⟩)
  by_cases hZc : ∃ c₀ ∈ Z, c₀ ∉ Subgroup.zpowers (x ^ 4)
  swap
  · left
    push Not at hZc
    obtain ⟨m₃, hm₃M, hm₃a, hm₃a', hm₃Z⟩ : ∃ m₃ ∈ M, Commute m₃ a ∧ Commute m₃ a' ∧ m₃ ∉ Z := by
      by_contra hcon
      push Not at hcon
      have hxa'M : x * a' * x⁻¹ ∈ M := hMn.conj_mem a' ha'M x
      obtain ⟨d, hd, hda, hda'⟩ := hadj _ hxa'M
      have hz := hZc _ (hcon _ (M.mul_mem hxa'M (hdM d hd)) hda hda')
      rcases hd with h | h | h | h <;> rw [h] at hz
      · rw [mul_one] at hz
        have e : a' = x⁻¹ * (x * a' * x⁻¹) * x⁻¹⁻¹ := by group
        rw [e, hc.conj_of_mem hz] at hnc; exact hnc (hcen _ hz a)
      · have e : x * a' * x⁻¹ = (x * a' * x⁻¹ * a) * a⁻¹ := by group
        have h1 : Commute (x * a' * x⁻¹) (x * a * x⁻¹) := by
          rw [e, hc.x_conj_a]
          exact ((hcen _ hz (a * x ^ 4)).symm).mul_left
            ((Commute.refl a).inv_left.mul_right (hcen _ (Subgroup.mem_zpowers _) a⁻¹))
        exact hnc ((Commute.conj_iff x).mp h1).symm
      · have hfix : x * a' * x⁻¹ = a' ∨ x * a' * x⁻¹ = a' * x ^ 4 := by
          have e : x * a' * x⁻¹ = (x * a' * x⁻¹ * a') * a'⁻¹ := by group
          rcases (hZt _).mp hz with h | h
          · left
            rw [e, h, one_mul, ha'inv]
          · right
            rw [e, h, ha'inv]; exact (hc.central a').symm
        have h1 : a' ≠ 1 := fun h => hnc (h ▸ Commute.one_right a)
        have h2 : a' ≠ x ^ 4 := fun h => hnc (h ▸ hc.central a)
        rcases hc.eq_of_conj_x ha'2 h1 h2 hfix with h | h
        · exact hnc (h ▸ Commute.refl a)
        · exact hnc (h ▸ (Commute.refl a).mul_right (hc.central a))
      · have e : x * a' * x⁻¹ = (x * a' * x⁻¹ * (a' * a)) * (a * a') := by
          rw [mul_assoc (x * a' * x⁻¹), hd4, mul_one]
        have h1 : (x * a' * x⁻¹) ^ 2 = 1 := by rw [conj_pow, ha'2, mul_one, mul_inv_cancel]
        rw [e, ((hcen _ hz (a * a')).symm).mul_pow, pow_two, hsq1 _ hz, one_mul, hsqaa'] at h1
        exact htne h1
    obtain ⟨n, hnM, hn⟩ := hexn m₃ hm₃M hm₃Z; obtain ⟨d', hd', hna, hna'⟩ := hadj n hnM
    have h6 : ¬ Commute m₃ (n * d') := fun h => hn (by
      have h' := h.mul_right (hdcomm d' hd' m₃ hm₃a hm₃a').inv_right
      rwa [mul_inv_cancel_right] at h')
    have hch := card_chain_ge (S := Subgroup.zpowers (x ^ 4))
      (fun w _ s hs => (hcen s hs w).symm) hnc hm₃a hm₃a' hna hna' h6
    have hle := Subgroup.card_le_of_le (sup_le (sup_le (sup_le (sup_le hZM
      (Subgroup.zpowers_le.mpr haM)) (Subgroup.zpowers_le.mpr ha'M))
      (Subgroup.zpowers_le.mpr hm₃M)) (Subgroup.zpowers_le.mpr (M.mul_mem hnM (hdM d' hd'))))
    have h32 : Nat.card M = 32 := by omega
    have hyM : x ^ 2 ∈ M := by
      by_contra h; have h8 := hcard.2 h; omega
    refine ⟨M, hMn, h32, haM, hyM, fun m hm => (hf m hm).1, ?_, ?_, ?_, fun K hK haK => ?_⟩
    · intro m hm o ho
      rcases (hZt _).mp ((hf m hm).2.1 o ho) with h | h
      · exact Or.inl (mul_inv_eq_one.mp h)
      · right
        rw [mul_inv_eq_iff_eq_mul.mp h]; exact (hc.central m).symm
    · intro m hm
      exact (hZt _).mp (hf m hm).2.2
    · intro m hm hcomm
      exact (hZt m).mp (hZc m ((hZ m).mpr ⟨hm, hcomm⟩))
    · rw [hM]
      have := hK; exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr haK)
  · right
    obtain ⟨c₀, hc₀, hc₀'⟩ := hZc
    obtain ⟨c₁, hc₁, hc₁', hc₁fix⟩ : ∃ c₁ ∈ Z, c₁ ∉ Subgroup.zpowers (x ^ 4) ∧
        x * c₁ * x⁻¹ * c₁⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
      by_cases hfix : x * c₀ * x⁻¹ * c₀⁻¹ ∈ Subgroup.zpowers (x ^ 4)
      · exact ⟨c₀, hc₀, hc₀', hfix⟩
      · have hc₀M := ((hZ c₀).mp hc₀).1
        refine ⟨c₀ * (x * c₀ * x⁻¹), Z.mul_mem hc₀ (hZn c₀ hc₀ x), fun h => hfix ?_,
          hc.nu_fixed hy (hM ▸ hc₀M)⟩
        have e : x * c₀ * x⁻¹ * c₀⁻¹ = (c₀⁻¹ * (c₀ * (x * c₀ * x⁻¹)) * c₀⁻¹⁻¹) * (c₀ ^ 2)⁻¹ := by
          rw [pow_two]; group
        rw [e, hc.conj_of_mem h]; exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ (hf c₀ hc₀M).2.2)
    have hc₁M := ((hZ c₁).mp hc₁).1
    obtain ⟨c, hcZ, hcy⟩ : ∃ c ∈ Z, c = x ^ 2 ∨ c = x ^ 2 * a := by
      rcases hc.mem_of_fixed (hf c₁ hc₁M).2.2 hc₁fix with h | h
      · rcases mem_zpowers_pow_four_or h with h' | h'
        · exact absurd h' hc₁'
        · exact ⟨x ^ 2, (Z.mul_mem_cancel_left hc₁).mp (hZtZ h'), Or.inl rfl⟩
      · rcases mem_zpowers_pow_four_or h with h' | h'
        · exact absurd ((Z.mul_mem_cancel_right hc₁).mp (hZtZ h')) haZ
        · refine ⟨x ^ 2 * a, ?_, Or.inr rfl⟩
          have e : x ^ 2 * a = c₁⁻¹ * (a⁻¹ * (a * c₁ * x ^ 2) * a⁻¹⁻¹) := by group
          rw [e, hc.conj_of_mem h']; exact Z.mul_mem (Z.inv_mem hc₁) (hZtZ h')
    have hcM := ((hZ c).mp hcZ).1; have hcc : ∀ n ∈ M, Commute c n := ((hZ c).mp hcZ).2
    have hc2 : c ^ 2 = x ^ 4 := by
      rcases hcy with rfl | rfl
      · rw [<- pow_mul]
      · rw [(show Commute (x ^ 2) a from hay.symm).mul_pow, hc.sq, mul_one, <- pow_mul]
    have hc2ne : c ^ 2 ≠ 1 := hc2 ▸ htne
    have hc4 : c ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hc2, pow_two, htt]
    have hcinv : c⁻¹ = x ^ 4 * c := by
      apply inv_eq_of_mul_eq_one_right
      rw [<- mul_assoc, hc.central c, mul_assoc, <- pow_two, hc2, htt]
    have hccl : ∀ g : H, g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹ := by
      intro g; have hgZ := hZn c hcZ g
      have hcm : Commute c (g * c * g⁻¹)⁻¹ := (hcc _ ((hZ _).mp hgZ).1).inv_right
      have h2 : (c * (g * c * g⁻¹)⁻¹) ^ 2 = 1 := by
        rw [hcm.mul_pow, hc2, inv_pow, conj_pow, hc2, hc.conj_of_mem (Subgroup.mem_zpowers _),
          mul_inv_cancel]
      rcases (hZt _).mp (hZinv _ (Z.mul_mem hcZ (Z.inv_mem hgZ)) h2) with h | h
      · exact Or.inl (mul_inv_eq_one.mp h).symm
      · right
        have e : g * c * g⁻¹ = (c * (g * c * g⁻¹)⁻¹)⁻¹ * c := by group
        rw [e, h, hcinv, inv_eq_of_mul_eq_one_left htt]
    have hZtc : Subgroup.zpowers (x ^ 4) ≤ Subgroup.zpowers c :=
      Subgroup.zpowers_le.mpr (hc2 ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers c) 2)
    have hZc' : ∀ z ∈ Z, z ∈ Subgroup.zpowers c := by
      intro z hz; have hzM := ((hZ z).mp hz).1; rcases (hZt _).mp (hf z hzM).2.2 with h | h
      · exact hZtc (hZinv z hz h)
      · have hcm : Commute z c⁻¹ := (hcc z hzM).symm.inv_right
        have h2 : (z * c⁻¹) ^ 2 = 1 := by rw [hcm.mul_pow, h, inv_pow, hc2, mul_inv_cancel]
        have h3 := hZtc (hZinv _ (Z.mul_mem hz (Z.inv_mem hcZ)) h2)
        exact (Subgroup.mul_mem_cancel_right _
          (Subgroup.inv_mem _ (Subgroup.mem_zpowers c))).mp h3
    have hc4card : Nat.card (Subgroup.zpowers c) = 4 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime_pow (p := 2) (n := 1) (by rw [pow_one]; exact hc2ne) hc4
    have hcZle : Subgroup.zpowers c ≤ Z := Subgroup.zpowers_le.mpr hcZ
    have hMD : ∀ m₃ ∈ M, Commute m₃ a -> Commute m₃ a' -> m₃ ∈ Z := by
      intro m₃ hm₃M hm₃a hm₃a'; by_contra hm₃Z; obtain ⟨n, hnM, hn⟩ := hexn m₃ hm₃M hm₃Z
      obtain ⟨d', hd', hna, hna'⟩ := hadj n hnM; have hndM := M.mul_mem hnM (hdM d' hd')
      have h6 : ¬ Commute m₃ (n * d') := fun h => hn (by
        have h' := h.mul_right (hdcomm d' hd' m₃ hm₃a hm₃a').inv_right
        rwa [mul_inv_cancel_right] at h')
      have hch := card_chain_ge (S := Subgroup.zpowers c) (fun w hw s hs => by
        have hwM : w ∈ M := by
          rcases hw with h | h | h | h
          · exact h ▸ haM
          · exact h ▸ ha'M
          · exact h ▸ hm₃M
          · exact h ▸ hndM
        exact ((hZ s).mp (hcZle hs)).2 w hwM) hnc hm₃a hm₃a' hna hna' h6
      have hle := Subgroup.card_le_of_le (sup_le (sup_le (sup_le (sup_le
        (hcZle.trans (fun z hz => ((hZ z).mp hz).1))
        (Subgroup.zpowers_le.mpr haM)) (Subgroup.zpowers_le.mpr ha'M))
        (Subgroup.zpowers_le.mpr hm₃M)) (Subgroup.zpowers_le.mpr hndM))
      omega
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : H, q₁ = c⁻¹ * a := ⟨_, rfl⟩
    obtain ⟨q₂, hq₂⟩ : ∃ q₂ : H, q₂ = c⁻¹ * a' := ⟨_, rfl⟩
    have hca : Commute c⁻¹ a := (hcc a haM).inv_left
    have hca' : Commute c⁻¹ a' := (hcc a' ha'M).inv_left
    have htinv : (x ^ 4)⁻¹ = x ^ 4 := inv_eq_of_mul_eq_one_left htt
    have hci2 : c⁻¹ ^ 2 = x ^ 4 := by rw [inv_pow, hc2, htinv]
    have hq₁2 : q₁ ^ 2 = x ^ 4 := by rw [hq₁, hca.mul_pow, hci2, hc.sq, mul_one]
    have hq₂2 : q₂ ^ 2 = x ^ 4 := by rw [hq₂, hca'.mul_pow, hci2, ha'2, mul_one]
    have hq₁M : q₁ ∈ M := hq₁ ▸ M.mul_mem (M.inv_mem hcM) haM
    have hq₂M : q₂ ∈ M := hq₂ ▸ M.mul_mem (M.inv_mem hcM) ha'M
    have hq₁4 : q₁ ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hq₁2, pow_two, htt]
    have hq₁inv : q₁⁻¹ = q₁ * x ^ 4 := by
      apply inv_eq_of_mul_eq_one_right; rw [<- mul_assoc, <- pow_two, hq₁2, htt]
    have hrel : q₂ * q₁ = q₁ * q₂ * x ^ 4 := by
      have ha'a : a' * a = a * a' * x ^ 4 := by
        have h1 := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_iff_eq_mul.mp hκa'a); rw [h1, mul_assoc]
        exact (hc.central (a * a')).symm
      rw [hq₁, hq₂]
      calc c⁻¹ * a' * (c⁻¹ * a) = c⁻¹ * (a' * c⁻¹) * a := by simp only [mul_assoc]
        _ = c⁻¹ * (c⁻¹ * a') * a := by rw [hca'.eq]
        _ = c⁻¹ * c⁻¹ * (a' * a) := by simp only [mul_assoc]
        _ = c⁻¹ * c⁻¹ * (a * a' * x ^ 4) := by rw [ha'a]
        _ = c⁻¹ * (c⁻¹ * a) * a' * x ^ 4 := by simp only [mul_assoc]
        _ = c⁻¹ * (a * c⁻¹) * a' * x ^ 4 := by rw [hca.eq]
        _ = c⁻¹ * a * (c⁻¹ * a') * x ^ 4 := by simp only [mul_assoc]
    have hq21 : q₂ * q₁ * q₂⁻¹ = q₁⁻¹ := by
      rw [hrel, mul_assoc (q₁ * q₂), <- hc.central q₂⁻¹, <- mul_assoc, mul_inv_cancel_right, hq₁inv]
    have hconj : ∀ r ∈ Subgroup.zpowers q₁, q₂ * r * q₂⁻¹ = r⁻¹ := by
      intro r hr; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hr
      rw [<- conj_zpow, hq21, inv_zpow]
    have htR : x ^ 4 ∈ Subgroup.zpowers q₁ := hq₁2 ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers q₁) 2
    obtain ⟨Q, hQ⟩ := exists_subgroup_union_coset_of_mul_self_mem (Subgroup.zpowers q₁)
      (z := q₂) (by rw [<- pow_two, hq₂2]; exact htR)
      (fun r hr => by
        rw [hconj r hr]
        exact Subgroup.inv_mem _ hr)
      (fun r hr => by
        have h1 := hconj r⁻¹ (Subgroup.inv_mem _ hr); rw [inv_inv] at h1
        have e : q₂⁻¹ * r * q₂ = r⁻¹ := by
          have e' : q₂⁻¹ * (q₂ * r⁻¹ * q₂⁻¹) * q₂ = r⁻¹ := by group
          rw [h1] at e'; exact e'
        rw [e]
        exact Subgroup.inv_mem _ hr)
    have hRQ : Subgroup.zpowers q₁ ≤ Q := fun r hr => (hQ r).mpr (Or.inl hr)
    have hR4 : Nat.card (Subgroup.zpowers q₁) = 4 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime_pow (p := 2) (n := 1) (by rw [pow_one, hq₁2]; exact htne) hq₁4
    have hRM : Subgroup.zpowers q₁ ≤ M := Subgroup.zpowers_le.mpr hq₁M
    have hQM : Q ≤ M := by
      intro g hg; rcases (hQ g).mp hg with h | h
      · exact hRM h
      · exact (M.mul_mem_cancel_left hq₂M).mp (hRM h)
    have hq₂nc : ¬ Commute q₂ q₁ := fun h => by
      rw [h.eq] at hrel; exact htne (mul_left_cancel (hrel.symm.trans (mul_one _).symm))
    have hRc : ∀ r ∈ Subgroup.zpowers q₁, Commute r q₁ := by
      intro r hr; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hr
      exact (Commute.refl q₁).zpow_left k
    have hq₂Q : q₂ ∈ Q := (hQ q₂).mpr (Or.inr (by rw [<- pow_two, hq₂2]; exact htR))
    have hQ8 : Nat.card Q = 8 := by
      have h1 := card_le_two_mul_of_coset (K := Subgroup.zpowers q₁) (L := Q) q₂
        (fun g hg => (hQ g).mp hg)
      have h2 := two_mul_card_le_of_lt (lt_of_le_of_ne hRQ (fun e => hq₂nc (hRc q₂ (e ▸ hq₂Q))))
      omega
    have hsqQ : ∀ q ∈ Q, q ∉ Subgroup.zpowers q₁ -> q ^ 2 = x ^ 4 := by
      intro q hq hqR; have hr := ((hQ q).mp hq).resolve_left hqR
      have e : q ^ 2 = (q₂ ^ 2)⁻¹ * (q₂ * (q₂ * q) * q₂⁻¹) * (q₂ * q) := by
        rw [pow_two, pow_two]; group
      rw [e, hconj _ hr, inv_mul_cancel_right, hq₂2, htinv]
    have hRel : ∀ r ∈ Subgroup.zpowers q₁, r ∈ Subgroup.zpowers (x ^ 4) ∨
        (r ^ 2 = x ^ 4 ∧ (r = q₁ ∨ r = q₁⁻¹)) := by
      intro r hr
      obtain ⟨k, hk4, rfl⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by
        rw [orderOf_eq_prime_pow (p := 2) (n := 1) (by rw [pow_one, hq₁2]; exact htne) hq₁4]
        decide) hr
      rw [orderOf_eq_prime_pow (p := 2) (n := 1) (by rw [pow_one, hq₁2]; exact htne) hq₁4] at hk4
      interval_cases k
      · exact Or.inl (by rw [pow_zero]; exact Subgroup.one_mem _)
      · exact Or.inr ⟨by rw [pow_one]; exact hq₁2, Or.inl (pow_one q₁)⟩
      · exact Or.inl (by rw [hq₁2]; exact Subgroup.mem_zpowers _)
      · refine Or.inr ⟨?_, Or.inr ?_⟩
        · rw [<- pow_mul, show 3 * 2 = 4 + 2 from rfl, pow_add, hq₁4, one_mul, hq₁2]
        · apply eq_inv_of_mul_eq_one_left
          rw [<- pow_succ]; exact hq₁4
    have hq₁Z : q₁ ∉ Z := fun h => haZ (by
      have e : a = c * q₁ := by rw [hq₁, mul_inv_cancel_left]
      rw [e]
      exact Z.mul_mem hcZ h)
    have hQT1 : ∀ q ∈ Q, q ∈ Subgroup.zpowers (x ^ 4) ∨ (q ^ 2 = x ^ 4 ∧ q ∉ Z) := by
      intro q hq; by_cases hqR : q ∈ Subgroup.zpowers q₁
      · rcases hRel q hqR with h | ⟨h2, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨h2, h ▸ hq₁Z⟩
        · exact Or.inr ⟨h2, fun hz => hq₁Z (by
            have h' := Z.inv_mem hz
            rwa [h, inv_inv] at h')⟩
      · refine Or.inr ⟨hsqQ q hq hqR, fun hz => hq₂nc ?_⟩
        have h1 : Commute (q₂ * q) q₁ := hRc _ (((hQ q).mp hq).resolve_left hqR)
        have h2 : Commute q q₁ := ((hZ q).mp hz).2 q₁ hq₁M; have h3 := h1.mul_left h2.inv_left
        rwa [mul_inv_cancel_right] at h3
    have haa'Q : a * a' ∈ Q := by
      have e : a * a' = q₁ * q₂⁻¹ := by
        rw [hq₁, hq₂, mul_inv_rev, inv_inv, ha'inv]
        have h1 : Commute c (a * a') := hcc _ (M.mul_mem haM ha'M)
        calc a * a' = c⁻¹ * (c * (a * a')) := by rw [inv_mul_cancel_left]
          _ = c⁻¹ * ((a * a') * c) := by rw [h1.eq]
          _ = c⁻¹ * a * (a' * c) := by simp only [mul_assoc]
      rw [e]; exact Q.mul_mem (hRQ (Subgroup.mem_zpowers q₁)) (Q.inv_mem hq₂Q)
    have hZtQ : Subgroup.zpowers (x ^ 4) ≤ Q := fun z hz => hRQ (Subgroup.zpowers_le.mpr htR hz)
    have hzc : ∀ z ∈ Z, z ^ 2 = x ^ 4 -> z * c ∈ Subgroup.zpowers (x ^ 4) := by
      intro z hz hz2; have hcm : Commute z c := (hcc z ((hZ z).mp hz).1).symm
      exact hZinv _ (Z.mul_mem hz hcZ) (by rw [hcm.mul_pow, hz2, hc2, htt])
    have hQT2 : ∀ m ∈ M, (m ∈ Subgroup.zpowers (x ^ 4) ∨ (m ^ 2 = x ^ 4 ∧ m ∉ Z)) -> m ∈ Q := by
      rintro m hm (h | ⟨hm2, hmZ⟩)
      · exact hZtQ h
      · obtain ⟨d, hd, hda, hda'⟩ := hadj m hm
        have hzZ := hMD _ (M.mul_mem hm (hdM d hd)) hda hda'
        rcases hd with h | h | h | h <;> rw [h] at hzZ
        · rw [mul_one] at hzZ
          exact absurd hzZ hmZ
        · have e : m = (m * a) * a := by rw [mul_assoc, haa, mul_one]
          have hcm : Commute (m * a) a := ((hZ _).mp hzZ).2 a haM
          have hz2 : (m * a) ^ 2 = x ^ 4 := by
            rw [e, hcm.mul_pow, hc.sq, mul_one] at hm2; exact hm2
          have e' : m = (m * a * c) * q₁ := by
            rw [hq₁, mul_assoc (m * a), mul_inv_cancel_left]; exact e
          rw [e']; exact Q.mul_mem (hZtQ (hzc _ hzZ hz2)) (hRQ (Subgroup.mem_zpowers q₁))
        · have e : m = (m * a') * a' := by rw [mul_assoc, ha'a', mul_one]
          have hcm : Commute (m * a') a' := ((hZ _).mp hzZ).2 a' ha'M
          have hz2 : (m * a') ^ 2 = x ^ 4 := by
            rw [e, hcm.mul_pow, ha'2, mul_one] at hm2; exact hm2
          have e' : m = (m * a' * c) * q₂ := by
            rw [hq₂, mul_assoc (m * a'), mul_inv_cancel_left]; exact e
          rw [e']; exact Q.mul_mem (hZtQ (hzc _ hzZ hz2)) hq₂Q
        · have e : m = (m * (a' * a)) * (a * a') := by
            rw [mul_assoc m, hd4, mul_one]
          have hcm : Commute (m * (a' * a)) (a * a') :=
            ((hZ _).mp hzZ).2 _ (M.mul_mem haM ha'M)
          have hz2 : (m * (a' * a)) ^ 2 = 1 := by
            rw [e, hcm.mul_pow, hsqaa'] at hm2
            have h1 : (m * (a' * a)) ^ 2 * x ^ 4 = 1 * x ^ 4 := by rw [one_mul, hm2]
            exact mul_right_cancel h1
          rw [e]; exact Q.mul_mem (hZtQ (hZinv _ hzZ hz2)) haa'Q
    have hQn : Q.Normal := by
      refine ⟨fun q hq g => hQT2 _ (hMn.conj_mem q (hQM hq) g) ?_⟩
      rcases hQT1 q hq with h | ⟨h2, hz⟩
      · left
        rw [hc.conj_of_mem h]; exact h
      · refine Or.inr ⟨by rw [conj_pow, h2, hc.conj_of_mem (Subgroup.mem_zpowers _)],
          fun h' => hz ?_⟩
        have h1 := hZn _ h' g⁻¹; have e : g⁻¹ * (g * q * g⁻¹) * g⁻¹⁻¹ = q := by group
        rwa [e] at h1
    obtain ⟨u, hu3, hua⟩ : ∃ u : H, u ^ 3 = 1 ∧ ¬ (u * a * u⁻¹ = a ∨ u * a * u⁻¹ = a * x ^ 4) := by
      by_contra h
      push Not at h
      rcases hc.normal_four_of_three hy hxO h g₀ with h' | h'
      · rw [<- ha'] at h'
        exact hnc (h' ▸ Commute.refl a)
      · rw [<- ha'] at h'
        exact hnc (h' ▸ (Commute.refl a).mul_right (hc.central a))
    have huc : u * c * u⁻¹ = c := by
      rcases hccl u with h | h
      · exact h
      · exfalso
        have h1 : u * c⁻¹ * u⁻¹ = c := by
          have e : u * c⁻¹ * u⁻¹ = (u * c * u⁻¹)⁻¹ := by group
          rw [e, h, inv_inv]
        have h2 : u ^ 2 * c * (u ^ 2)⁻¹ = c := by rw [sq_conj, h, h1]
        have h3 : u ^ 3 * c * (u ^ 3)⁻¹ = c⁻¹ := by
          have e : u ^ 3 * c * (u ^ 3)⁻¹ = u ^ 2 * (u * c * u⁻¹) * (u ^ 2)⁻¹ := by
            rw [pow_succ u 2]; group
          have e2 : u ^ 2 * c⁻¹ * (u ^ 2)⁻¹ = (u ^ 2 * c * (u ^ 2)⁻¹)⁻¹ := by group
          rw [e, h, e2, h2]
        rw [hu3, one_mul, inv_one, mul_one] at h3; apply hc2ne; rw [pow_two]; nth_rewrite 1 [h3]
        exact inv_mul_cancel c
    refine ⟨c, Q, hQn, hQ8, fun q hq => (hf q (hQM hq)).1, hcy, hccl,
      fun q hq => (hcc q (hQM hq)).eq, hq₁ ▸ hRQ (Subgroup.mem_zpowers q₁), hZtQ
        (Subgroup.mem_zpowers _), ?_, u, hu3, q₁, hRQ (Subgroup.mem_zpowers q₁), fun h => hua ?_⟩
    · intro q hq hq2
      rcases hQT1 q hq with h | ⟨h2, -⟩
      · exact (hZt q).mp h
      · exact absurd (h2.symm.trans hq2) htne
    · left
      have e : u * q₁ * u⁻¹ = (u * c * u⁻¹)⁻¹ * (u * a * u⁻¹) := by
        rw [hq₁]; group
      rw [e, huc, hq₁] at h; exact mul_left_cancel h
theorem O8Cfg.eq_of_three_fixed [Finite H] [Group.IsSolvable H] (hc : O8Cfg H x a)
    (hy : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hxO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (M : Subgroup H) (hMn : M.Normal)
    (haM : a ∈ M) (hMZ : ∀ m ∈ M, (∀ n ∈ M, m * n = n * m) -> m = 1 ∨ m = x ^ 4)
    (hgen : ∀ K : Subgroup H, K.Normal -> a ∈ K -> M ≤ K) {m : H} (hm : m ∈ M)
    (h3 : ∀ u : H, u ^ 3 = 1 -> u * m * u⁻¹ = m ∨ u * m * u⁻¹ = m * x ^ 4) :
    m = 1 ∨ m = x ^ 4 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hMeq : M = Subgroup.normalClosure ({a} : Set H) :=
    le_antisymm (hgen _ Subgroup.normalClosure_normal
      (Subgroup.subset_normalClosure (Set.mem_singleton a)))
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr haM))
  have hf : ∀ m ∈ M, m ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧
      (∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * m * o⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)) ∧
      m ^ 2 ∈ Subgroup.zpowers (x ^ 4) := fun m hm => hc.normalClosure_facts (hMeq ▸ hm)
  have htt := hc.t_mul_t; have htne := hc.t_ne_one; have hZt := mem_zpowers_iff_of_mul_self htt
  have haa : a * a = 1 := by
    rw [<- pow_two]; exact hc.sq
  have htM : x ^ 4 ∈ M := by
    have e : x ^ 4 = a * (x * a * x⁻¹) := by rw [hc.x_conj_a, <- mul_assoc, haa, one_mul]
    rw [e]; exact M.mul_mem haM (hMn.conj_mem a haM x)
  have hZM : Subgroup.zpowers (x ^ 4) ≤ M := Subgroup.zpowers_le.mpr htM
  have hay : Commute a (x ^ 2) := by
    have e : a * x ^ 2 * a⁻¹ = x ^ 2 := by
      rw [<- conj_pow, hc.conj, <- pow_mul, show 5 * 2 = 8 + 2 from rfl, pow_add, hc.pow_eight,
        one_mul]
    exact mul_inv_eq_iff_eq_mul.mp e
  obtain ⟨W, hW⟩ : ∃ W : Subgroup H, ∀ m : H, m ∈ W ↔
      ∀ u : H, u ^ 3 = 1 -> u * m * u⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
    refine ⟨{ carrier := {m | ∀ u : H, u ^ 3 = 1 -> u * m * u⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)}
              one_mem' := fun u _ => by
                rw [mul_one, mul_inv_cancel, inv_one, mul_one]; exact Subgroup.one_mem _
              mul_mem' := ?_
              inv_mem' := ?_ }, fun m => Iff.rfl⟩
    · intro m n hm hn u hu
      have e : u * (m * n) * u⁻¹ * (m * n)⁻¹ =
          (u * m * u⁻¹ * m⁻¹) * (m * (u * n * u⁻¹ * n⁻¹) * m⁻¹) := by group
      rw [e, hc.conj_of_mem (hn u hu)]; exact Subgroup.mul_mem _ (hm u hu) (hn u hu)
    · intro m hm u hu
      have e : u * m⁻¹ * u⁻¹ * m⁻¹⁻¹ = (m⁻¹ * (u * m * u⁻¹ * m⁻¹) * m⁻¹⁻¹)⁻¹ := by group
      rw [e, hc.conj_of_mem (hm u hu)]; exact Subgroup.inv_mem _ (hm u hu)
  have hWn : ∀ w ∈ W, ∀ g : H, g * w * g⁻¹ ∈ W := by
    intro w hw g; refine (hW _).mpr (fun u hu => ?_)
    have hv : (g⁻¹ * u * g⁻¹⁻¹) ^ 3 = 1 := by rw [conj_pow, hu, mul_one, mul_inv_cancel]
    have e : u * (g * w * g⁻¹) * u⁻¹ * (g * w * g⁻¹)⁻¹ =
        g * ((g⁻¹ * u * g⁻¹⁻¹) * w * (g⁻¹ * u * g⁻¹⁻¹)⁻¹ * w⁻¹) * g⁻¹ := by group
    rw [e, hc.conj_of_mem ((hW w).mp hw _ hv)]; exact (hW w).mp hw _ hv
  have hZW : Subgroup.zpowers (x ^ 4) ≤ W := fun z hz => (hW z).mpr (fun u _ => by
    rw [hc.conj_of_mem hz, mul_inv_cancel]
    exact Subgroup.one_mem _)
  have haW : a ∉ W := by
    intro h
    have h3a : ∀ u : H, u ^ 3 = 1 -> u * a * u⁻¹ = a ∨ u * a * u⁻¹ = a * x ^ 4 := by
      intro u hu; rcases (hZt _).mp ((hW a).mp h u hu) with h' | h'
      · exact Or.inl (mul_inv_eq_one.mp h')
      · right
        rw [mul_inv_eq_iff_eq_mul.mp h']; exact (hc.central a).symm
    have hA := hc.normal_four_of_three hy hxO h3a
    have hcen : ∀ n ∈ M, Commute a n := by
      intro n hn; rw [hMeq] at hn
      refine normalClosure_singleton_induction (P := fun n => Commute a n) (Commute.one_right a)
        (fun g => ?_) (fun _ _ h h' => h.mul_right h') (fun _ h => h.inv_right) hn
      rcases hA g with h' | h'
      · rw [h']
      · rw [h']
        exact (Commute.refl a).mul_right (hc.central a)
    rcases hMZ a haM (fun n hn => (hcen n hn).eq) with h' | h'
    · exact hc.a_ne_one h'
    · exact hc.a_ne_t h'
  apply (hZt m).mp; by_contra hmZ
  have hmW : m ∈ W := (hW m).mpr (fun u hu => by
    rcases h3 u hu with h | h
    · rw [h, mul_inv_cancel]
      exact Subgroup.one_mem _
    · rw [h, mul_assoc, <- hc.central m⁻¹, <- mul_assoc, mul_inv_cancel, one_mul]
      exact Subgroup.mem_zpowers _)
  obtain ⟨n, hnM, hnW, hnZ, hnfix⟩ : ∃ n ∈ M, n ∈ W ∧ n ∉ Subgroup.zpowers (x ^ 4) ∧
      x * n * x⁻¹ * n⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
    by_cases hfix : x * m * x⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4)
    · exact ⟨m, hm, hmW, hmZ, hfix⟩
    · refine ⟨m * (x * m * x⁻¹), M.mul_mem hm (hMn.conj_mem m hm x),
        W.mul_mem hmW (hWn m hmW x), fun h => hfix ?_, hc.nu_fixed hy (hMeq ▸ hm)⟩
      have e : x * m * x⁻¹ * m⁻¹ = (m⁻¹ * (m * (x * m * x⁻¹)) * m⁻¹⁻¹) * (m ^ 2)⁻¹ := by
        rw [pow_two]; group
      rw [e, hc.conj_of_mem h]; exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ (hf m hm).2.2)
  obtain ⟨c, hcy, hcM, hcW⟩ : ∃ c : H, (c = x ^ 2 ∨ c = x ^ 2 * a) ∧ c ∈ M ∧ c ∈ W := by
    rcases hc.mem_of_fixed (hf n hnM).2.2 hnfix with h | h
    · rcases mem_zpowers_pow_four_or h with h' | h'
      · exact absurd h' hnZ
      · have e : x ^ 2 = n⁻¹ * (n * x ^ 2) := by rw [inv_mul_cancel_left]
        exact ⟨x ^ 2, Or.inl rfl, e ▸ M.mul_mem (M.inv_mem hnM) (hZM h'),
          e ▸ W.mul_mem (W.inv_mem hnW) (hZW h')⟩
    · rcases mem_zpowers_pow_four_or h with h' | h'
      · exact absurd ((W.mul_mem_cancel_right hnW).mp (hZW h')) haW
      · have e : x ^ 2 * a = n⁻¹ * (a⁻¹ * (a * n * x ^ 2) * a⁻¹⁻¹) := by group
        refine ⟨x ^ 2 * a, Or.inr rfl, ?_, ?_⟩
        · rw [e, hc.conj_of_mem h']
          exact M.mul_mem (M.inv_mem hnM) (hZM h')
        · rw [e, hc.conj_of_mem h']
          exact W.mul_mem (W.inv_mem hnW) (hZW h')
  have hc2 : c ^ 2 = x ^ 4 := by
    rcases hcy with rfl | rfl
    · rw [<- pow_mul]
    · rw [hay.symm.mul_pow, hc.sq, mul_one, <- pow_mul]
  have hcx : x * c * x⁻¹ * c⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
    rcases hcy with rfl | rfl
    · have e : x * x ^ 2 * x⁻¹ * (x ^ 2)⁻¹ = 1 := by group
      rw [e]; exact Subgroup.one_mem _
    · have e : x * (x ^ 2 * a) * x⁻¹ * (x ^ 2 * a)⁻¹ =
          x ^ 2 * (x * a * x⁻¹ * a⁻¹) * (x ^ 2)⁻¹ := by group
      have e' : x * a * x⁻¹ * a⁻¹ = x ^ 4 := by
        rw [hc.x_conj_a, mul_assoc, <- hc.central a⁻¹, <- mul_assoc, mul_inv_cancel, one_mul]
      rw [e, e', hc.conj_of_mem (Subgroup.mem_zpowers _)]; exact Subgroup.mem_zpowers _
  have hyW : x ^ 2 ∈ W -> x ^ 2 * a ∈ W -> False := fun h1 h2 =>
    haW ((W.mul_mem_cancel_left h1).mp h2)
  have hcl : ∀ g : H, g * c * g⁻¹ * c ∈ Subgroup.zpowers (x ^ 4) := by
    intro g; obtain ⟨w, hw⟩ : ∃ w : H, w = g * c * g⁻¹ := ⟨_, rfl⟩; rw [<- hw]
    have hwM : w ∈ M := hw ▸ hMn.conj_mem c hcM g; have hwW : w ∈ W := hw ▸ hWn c hcW g
    have hw2 : w ^ 2 = x ^ 4 := by
      rw [hw, conj_pow, hc2, hc.conj_of_mem (Subgroup.mem_zpowers _)]
    have hwfix : x * w * x⁻¹ * w⁻¹ ∈ Subgroup.zpowers (x ^ 4) :=
      hw ▸ hc.conj_fixed_of_three hy hxO hcx (hf c hcM).2.1 ((hW c).mp hcW) g
    have hsq1 : ∀ z ∈ Subgroup.zpowers (x ^ 4), z ^ 2 = 1 := by
      intro z hz; rcases (hZt z).mp hz with h | h
      · rw [h, one_pow]
      · rw [h, pow_two, htt]
    have key : w * x ^ 2 ∈ Subgroup.zpowers (x ^ 4) ∨ a * w * x ^ 2 ∈ Subgroup.zpowers (x ^ 4) := by
      rcases hc.mem_of_fixed (by rw [hw2]; exact Subgroup.mem_zpowers _) hwfix with h | h
      · rcases mem_zpowers_pow_four_or h with h' | h'
        · exact absurd ((hsq1 w h').symm.trans hw2).symm htne
        · exact Or.inl h'
      · rcases mem_zpowers_pow_four_or h with h' | h'
        · exfalso
          have e : w = a * (a * w) := by rw [<- mul_assoc, haa, one_mul]
          have hcm : Commute a (a * w) := (hc.central_of_mem h' a)
          rw [e, hcm.mul_pow, hc.sq, one_mul, hsq1 _ h'] at hw2; exact htne hw2.symm
        · exact Or.inr h'
    rcases hcy with rfl | rfl
    · rcases key with h | h
      · exact h
      · exfalso
        have e : a = (a * w * x ^ 2) * (w * x ^ 2)⁻¹ := by group
        have h' : (a * w * x ^ 2) * (w * x ^ 2)⁻¹ ∈ W :=
          W.mul_mem (hZW h) (W.inv_mem (W.mul_mem hwW hcW))
        rw [<- e] at h'; exact haW h'
    · rcases key with h | h
      · exfalso
        apply hyW ?_ hcW; have e : x ^ 2 = w⁻¹ * (w * x ^ 2) := by rw [inv_mul_cancel_left]
        rw [e]; exact W.mul_mem (W.inv_mem hwW) (hZW h)
      · have e : w * (x ^ 2 * a) = a⁻¹ * (a * w * x ^ 2) * a⁻¹⁻¹ := by group
        rw [e, hc.conj_of_mem h]; exact h
  obtain ⟨C, hC⟩ : ∃ C : Subgroup H, ∀ n : H, n ∈ C ↔ n ∈ M ∧ Commute n c := by
    refine ⟨{ carrier := {n | n ∈ M ∧ Commute n c}
              one_mem' := ⟨M.one_mem, Commute.one_left c⟩
              mul_mem' := fun h1 h2 => ⟨M.mul_mem h1.1 h2.1, h1.2.mul_left h2.2⟩
              inv_mem' := fun h1 => ⟨M.inv_mem h1.1, h1.2.inv_left⟩ }, fun n => Iff.rfl⟩
  have hCn : C.Normal := by
    refine ⟨fun n hn g => (hC _).mpr ⟨hMn.conj_mem n ((hC n).mp hn).1 g, ?_⟩⟩
    have hz := hcl g⁻¹
    have h1 : Commute n (g⁻¹ * c * g⁻¹⁻¹) := by
      have e : g⁻¹ * c * g⁻¹⁻¹ = (g⁻¹ * c * g⁻¹⁻¹ * c) * c⁻¹ := by group
      rw [e]
      exact (show Commute n (g⁻¹ * c * g⁻¹⁻¹ * c) from hc.central_of_mem hz n).mul_right
        ((hC n).mp hn).2.inv_right
    have h2 := (Commute.conj_iff g).mpr h1; have e : g * (g⁻¹ * c * g⁻¹⁻¹) * g⁻¹ = c := by group
    rwa [e] at h2
  have haC : a ∈ C := (hC a).mpr ⟨haM, by
    rcases hcy with rfl | rfl
    · exact hay
    · exact hay.mul_right (Commute.refl a)⟩
  rcases hMZ c hcM (fun n hn => (((hC n).mp (hgen C hCn haC hn)).2).eq.symm) with h | h
  · rw [h, one_pow] at hc2
    exact htne hc2.symm
  · rw [h, pow_two, htt] at hc2
    exact htne hc2.symm
end O8f

-- ===== O8e =====

section O8e
def nx {H : Type*} [Group H] (x m : H) : H := m⁻¹ * (x * m * x⁻¹)
theorem conj_eq_mul_nx {H : Type*} [Group H] (x m : H) : x * m * x⁻¹ = m * nx x m := by
 unfold nx; group
theorem nx_one {H : Type*} [Group H] (x : H) : nx x 1 = 1 := by
 unfold nx; group
theorem mul_mul_of_mul_eq {G : Type*} [Semigroup G] {p q r : G} (h : p * q = r) (w : G) :
  p * (q * w) = r * w := by rw [<- mul_assoc, h]
def cm {H : Type*} [Group H] (m n : H) : H := m * n * m⁻¹ * n⁻¹
theorem cm_eq_one_iff {H : Type*} [Group H] {m n : H} : cm m n = 1 ↔ m * n = n * m := by
 unfold cm; rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
theorem card_le_two_mul_inf_centralizer {G : Type*} [Group G] [Finite G] {t : G}
  (_ht : ∀ g : G, g * t = t * g) (L : Subgroup G) (e : G)
  (hL : ∀ g ∈ L, cm g e = 1 ∨ cm g e = t) :
  Nat.card L ≤ 2 * Nat.card (L ⊓ Subgroup.centralizer {e} : Subgroup G) := by
 have hmem : ∀ g ∈ L, g * e = e * g -> g ∈ L ⊓ Subgroup.centralizer {e} := fun g hg hc =>
  ⟨hg, Subgroup.mem_centralizer_singleton_iff.mpr hc⟩
 by_cases hall : ∀ g ∈ L, cm g e = 1
 ·exact card_le_two_mul_of_coset 1 (fun g hg => Or.inl (hmem g hg
   (cm_eq_one_iff.mp (hall g hg))))
 ·push Not at hall
  obtain ⟨k, hk, hk1⟩ := hall
  have hkt : k * e * k⁻¹ = t * e := by
   have h1 := (hL k hk).resolve_left hk1; exact mul_inv_eq_iff_eq_mul.mp h1
  refine card_le_two_mul_of_coset k⁻¹ (fun g hg => ?_)
  rcases hL g hg with h1 | h1
  ·exact Or.inl (hmem g hg (cm_eq_one_iff.mp h1))
  ·right
   have h2 : g * e * g⁻¹ = t * e := mul_inv_eq_iff_eq_mul.mp h1
   refine hmem _ (L.mul_mem (L.inv_mem hk) hg) ?_
   have h3 : k⁻¹ * (t * e) * k = e := by
    rw [<- hkt]; group
   calc k⁻¹ * g * e = k⁻¹ * (g * e * g⁻¹) * g := by group
    _ = k⁻¹ * (t * e) * k * (k⁻¹ * g) := by
     rw [h2]; group
    _ = e * (k⁻¹ * g) := by rw [h3]
theorem mem_zpowers_sq_of_mem {H : Type*} [Group H] {x w : H} {O : Subgroup H} (hy : x ^ 2 ∈ O)
  (hx : x ∉ O) (hw : w ∈ Subgroup.zpowers x) (hwO : w ∈ O) : w ∈ Subgroup.zpowers (x ^ 2) := by
 obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw; rcases Int.even_or_odd' k with ⟨j, hj | hj⟩
 ·rw [hj, zpow_mul, zpow_ofNat]
  exact Subgroup.zpow_mem_zpowers _ j
 ·exfalso
  apply hx
  have h1 : x = x ^ k * ((x ^ 2) ^ j)⁻¹ := by
   rw [hj, zpow_add, zpow_mul, zpow_ofNat, zpow_one]; group
  rw [h1]; exact O.mul_mem hwO (O.inv_mem (O.zpow_mem hy j))
variable {H K : Type} [Group H] [Group K] {x a : H} {M Z : Subgroup H} {π : H →* K}

structure ESp (x a : H) (M Z : Subgroup H) (π : H →* K) : Prop where
 cfg : O8Cfg H x a
 hZ : Z = Subgroup.zpowers (x ^ 4)
 ker : ∀ g : H, π g = 1 ↔ g ∈ Z
 nM : M.Normal
 aM : a ∈ M
 yM : x ^ 2 ∈ M
 comm : ∀ m ∈ M, ∀ n ∈ M, cm m n ∈ Z
 sq : ∀ m ∈ M, m * m ∈ Z
 center : ∀ m ∈ M, (∀ n ∈ M, m * n = n * m) -> m ∈ Z
 card : Nat.card M = 32
theorem ESp.tt (h : ESp x a M Z π) : x ^ 4 * x ^ 4 = 1 := h.cfg.t_mul_t
theorem ESp.mem_Z (h : ESp x a M Z π) (g : H) : g ∈ Z ↔ g = 1 ∨ g = x ^ 4 := by
 rw [h.hZ]; exact mem_zpowers_iff_of_mul_self h.tt g
theorem ESp.tZ (h : ESp x a M Z π) : x ^ 4 ∈ Z := (h.mem_Z _).mpr (Or.inr rfl)
theorem ESp.zc (h : ESp x a M Z π) {z : H} (hz : z ∈ Z) (g : H) : g * z = z * g :=
 h.cfg.central_of_mem (h.hZ ▸ hz) g
theorem ESp.zz (h : ESp x a M Z π) {z : H} (hz : z ∈ Z) : z * z = 1 := by
 rcases (h.mem_Z z).mp hz with rfl | rfl
 ·exact one_mul 1
 ·exact h.tt
theorem ESp.z_inv (h : ESp x a M Z π) {z : H} (hz : z ∈ Z) : z⁻¹ = z :=
 inv_eq_of_mul_eq_one_left (h.zz hz)
theorem ESp.yy (_h : ESp x a M Z π) : x ^ 2 * x ^ 2 = x ^ 4 := by rw [<- pow_add]
theorem ESp.ZM (h : ESp x a M Z π) : Z ≤ M := fun z hz => by
 rcases (h.mem_Z z).mp hz with rfl | rfl
 ·exact M.one_mem
 ·rw [<- h.yy]
  exact M.mul_mem h.yM h.yM
theorem ESp.pi_eq (h : ESp x a M Z π) {g k : H} : π g = π k ↔ g * k⁻¹ ∈ Z := by
 rw [<- h.ker, map_mul, map_inv, mul_inv_eq_one]
theorem ESp.pi_Z (h : ESp x a M Z π) {z : H} (hz : z ∈ Z) : π z = 1 := (h.ker z).mpr hz
theorem ESp.exists_of_pi_eq (h : ESp x a M Z π) {g k : H} (he : π g = π k) :
  ∃ ζ ∈ Z, g = ζ * k :=
 ⟨g * k⁻¹, h.pi_eq.mp he, by group⟩
theorem ESp.pi_comm (h : ESp x a M Z π) {m n : H} (hm : m ∈ M) (hn : n ∈ M) :
  π m * π n = π n * π m := by
 have h1 := h.pi_Z (h.comm m hm n hn); unfold cm at h1
 rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
 exact mul_inv_eq_one.mp (by
  rw [mul_inv_rev, <- mul_assoc]
  exact h1)
theorem ESp.pi_sq (h : ESp x a M Z π) {m : H} (hm : m ∈ M) : π m * π m = 1 := by
 rw [<- map_mul]; exact h.pi_Z (h.sq m hm)
theorem ESp.pi_inv (h : ESp x a M Z π) {m : H} (hm : m ∈ M) : (π m)⁻¹ = π m :=
 inv_eq_of_mul_eq_one_left (h.pi_sq hm)
theorem ESp.pi_y_ne (h : ESp x a M Z π) : π (x ^ 2) ≠ 1 := fun e => by
 have h2 : x ^ 2 = 1 := by
  rcases (h.mem_Z _).mp ((h.ker _).mp e) with e1 | e1
  ·exact e1
  ·exact mul_left_cancel (a := x ^ 2) (by rw [h.yy, mul_one, e1])
 have hd := orderOf_dvd_of_pow_eq_one h2; rw [h.cfg.ord] at hd; omega
theorem ESp.aa (h : ESp x a M Z π) : a * a = 1 := by
 rw [<- pow_two]; exact h.cfg.sq
theorem ESp.ay (h : ESp x a M Z π) : a * x ^ 2 = x ^ 2 * a := by
 have h1 : a * x ^ 2 * a⁻¹ = x ^ 2 := by
  rw [<- conj_pow, h.cfg.conj, <- pow_mul, show 5 * 2 = 2 + 8 from rfl, pow_add, h.cfg.pow_eight,
   mul_one]
 exact mul_inv_eq_iff_eq_mul.mp h1
theorem ESp.pi_a_ne (h : ESp x a M Z π) : π a ≠ 1 := fun e => by
 rcases (h.mem_Z _).mp ((h.ker _).mp e) with e1 | e1
 ·exact h.cfg.a_ne_one e1
 ·exact h.cfg.a_ne_t e1
theorem ESp.pi_a_ne_y (h : ESp x a M Z π) : π a ≠ π (x ^ 2) := fun e => by
 obtain ⟨ζ, hζ, e1⟩ := h.exists_of_pi_eq e
 have h1 : a * a = x ^ 4 := by
  rw [e1, mul_assoc, <- mul_assoc (x ^ 2), h.zc hζ (x ^ 2), mul_assoc, <- mul_assoc, h.zz hζ,
   one_mul, h.yy]
 rw [h.aa] at h1; exact h.cfg.t_ne_one h1.symm
theorem ESp.pi_xa (h : ESp x a M Z π) : π x * π a * (π x)⁻¹ = π a := by
 rw [<- map_inv, <- map_mul, <- map_mul, h.cfg.x_conj_a, map_mul, h.pi_Z h.tZ, mul_one]
theorem ESp.pi_xy (_h : ESp x a M Z π) : π x * π (x ^ 2) * (π x)⁻¹ = π (x ^ 2) := by
 rw [<- map_inv, <- map_mul, <- map_mul]; congr 1; group
theorem ESp.fixed_cases [Finite H] (h : ESp x a M Z π) {m : H} (hm : m ∈ M)
  (hx : π x * π m * (π x)⁻¹ = π m) :
  π m = 1 ∨ π m = π (x ^ 2) ∨ π m = π a ∨ π m = π a * π (x ^ 2) := by
 have h1 : x * m * x⁻¹ * m⁻¹ ∈ Subgroup.zpowers (x ^ 4) := by
  rw [<- h.hZ, <- h.pi_eq, map_mul, map_mul, map_inv]; exact hx
 have h2 : m ^ 2 ∈ Subgroup.zpowers (x ^ 4) := by
  rw [<- h.hZ, pow_two]; exact h.sq m hm
 have hy := h.pi_inv h.yM; have ha := h.pi_inv h.aM; rcases h.cfg.mem_of_fixed h2 h1 with h3 | h3
 ·rcases mem_zpowers_pow_four_or h3 with h4 | h4
  ·exact Or.inl (h.pi_Z (h.hZ ▸ h4))
  ·have h5 := h.pi_Z (h.hZ ▸ h4)
   rw [map_mul] at h5; exact Or.inr (Or.inl (by rw [eq_inv_of_mul_eq_one_left h5, hy]))
 ·rcases mem_zpowers_pow_four_or h3 with h4 | h4
  ·have h5 := h.pi_Z (h.hZ ▸ h4)
   rw [map_mul] at h5; exact Or.inr (Or.inr (Or.inl (by rw [eq_inv_of_mul_eq_one_right h5, ha])))
  ·have h5 := h.pi_Z (h.hZ ▸ h4)
   rw [map_mul, map_mul] at h5; refine Or.inr (Or.inr (Or.inr ?_))
   have h6 : π m = (π a)⁻¹ * (π a * π m * π (x ^ 2)) * (π (x ^ 2))⁻¹ := by group
   rw [h6, h5, mul_one, hy, ha]
theorem ESp.pi_xx_conj (h : ESp x a M Z π) {m : H} (hm : m ∈ M) :
  π x * (π x * π m * (π x)⁻¹) * (π x)⁻¹ = π m := by
 have h1 : π x * π x = π (x ^ 2) := by rw [<- map_mul, <- pow_two]
 calc π x * (π x * π m * (π x)⁻¹) * (π x)⁻¹ = π x * π x * π m * (π x * π x)⁻¹ := by group
  _ = π m := by rw [h1, h.pi_comm h.yM hm, mul_inv_cancel_right]
theorem ESp.nx_mem (h : ESp x a M Z π) {m : H} (hm : m ∈ M) : nx x m ∈ M :=
 M.mul_mem (M.inv_mem hm) (h.nM.conj_mem m hm x)
theorem ESp.pi_nx (h : ESp x a M Z π) {m : H} (hm : m ∈ M) :
  π (nx x m) = π m * (π x * π m * (π x)⁻¹) := by
 unfold nx; rw [map_mul, map_inv, h.pi_inv hm, map_mul, map_mul, map_inv]
theorem ESp.nx_fixed (h : ESp x a M Z π) {m : H} (hm : m ∈ M) :
  π x * π (nx x m) * (π x)⁻¹ = π (nx x m) := by
 rw [h.pi_nx hm]
 have h1 : π x * π m * (π x)⁻¹ = π (x * m * x⁻¹) := by rw [map_mul, map_mul, map_inv]
 calc π x * (π m * (π x * π m * (π x)⁻¹)) * (π x)⁻¹
   = π x * π m * (π x)⁻¹ * (π x * (π x * π m * (π x)⁻¹) * (π x)⁻¹) := by group
  _ = π x * π m * (π x)⁻¹ * π m := by rw [h.pi_xx_conj hm]
  _ = π m * (π x * π m * (π x)⁻¹) := by rw [h1, h.pi_comm (h.nM.conj_mem m hm x) hm]
theorem ESp.pi_nx_mul (h : ESp x a M Z π) {m m' : H} (hm : m ∈ M) (hm' : m' ∈ M) :
  π (nx x (m * m')) = π (nx x m) * π (nx x m') := by
 rw [h.pi_nx (M.mul_mem hm hm'), h.pi_nx hm, h.pi_nx hm', map_mul]
 have h1 : π x * π m * (π x)⁻¹ = π (x * m * x⁻¹) := by rw [map_mul, map_mul, map_inv]
 have h2 := h.pi_comm hm' (h.nM.conj_mem m hm x)
 calc π m * π m' * (π x * (π m * π m') * (π x)⁻¹)
   = π m * (π m' * (π x * π m * (π x)⁻¹)) * (π x * π m' * (π x)⁻¹) := by group
  _ = π m * (π x * π m * (π x)⁻¹ * π m') * (π x * π m' * (π x)⁻¹) := by rw [h1, h2]
  _ = π m * (π x * π m * (π x)⁻¹) * (π m' * (π x * π m' * (π x)⁻¹)) := by group
theorem ESp.pi_nx_eq_one (h : ESp x a M Z π) {m : H} (hm : m ∈ M) :
  π (nx x m) = 1 ↔ π x * π m * (π x)⁻¹ = π m := by
 rw [h.pi_nx hm]; constructor
 ·intro e
  rw [eq_inv_of_mul_eq_one_right e, h.pi_inv hm]
 ·intro e
  rw [e]; exact h.pi_sq hm
theorem ESp.pi_nx_inv (h : ESp x a M Z π) {m : H} (hm : m ∈ M) :
  π (nx x m⁻¹) = π (nx x m) := by
 have h1 := h.pi_nx_mul (M.inv_mem hm) hm; rw [inv_mul_cancel, nx_one, map_one] at h1
 rw [eq_inv_of_mul_eq_one_left h1.symm, h.pi_inv (h.nx_mem hm)]
theorem ESp.nx_cases [Finite H] (h : ESp x a M Z π) {m : H} (hm : m ∈ M) :
  π (nx x m) = 1 ∨ π (nx x m) = π (x ^ 2) ∨ π (nx x m) = π a ∨
   π (nx x m) = π a * π (x ^ 2) :=
 h.fixed_cases (h.nx_mem hm) (h.nx_fixed hm)
theorem ESp.fixed_of_nx_eq (h : ESp x a M Z π) {m m₀ : H} (hm : m ∈ M) (hm₀ : m₀ ∈ M)
  (he : π (nx x m) = π (nx x m₀)) :
  π x * π (m₀⁻¹ * m) * (π x)⁻¹ = π (m₀⁻¹ * m) := by
 rw [<- h.pi_nx_eq_one (M.mul_mem (M.inv_mem hm₀) hm), h.pi_nx_mul (M.inv_mem hm₀) hm,
  h.pi_nx_inv hm₀, he]
 exact h.pi_sq (h.nx_mem hm₀)
theorem ESp.nx_comm (h : ESp x a M Z π) {m : H} (hm : m ∈ M) :
  cm (nx x m) m = nx x m * nx x m := by
 have hee := h.sq _ (h.nx_mem hm)
 have h1 : x * m * x⁻¹ * (x * m * x⁻¹) = m * m := by
  have h0 := h.zc (h.sq m hm) x
  calc x * m * x⁻¹ * (x * m * x⁻¹) = x * (m * m) * x⁻¹ := by group
   _ = m * m := by rw [h0, mul_inv_cancel_right]
 rw [conj_eq_mul_nx] at h1
 have h2 : nx x m * m * nx x m = m := by
  apply mul_left_cancel (a := m); rw [<- h1]; group
 have h3 : nx x m * m = m * (nx x m)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]; exact h2
 unfold cm
 rw [h3, mul_assoc m, <- mul_inv_rev, h.zc (Z.inv_mem hee) m,
  mul_inv_cancel_right, h.z_inv hee]
theorem ESp.fixed_forms [Finite H] (h : ESp x a M Z π) {m : H} (hm : m ∈ M)
  (hx : π x * π m * (π x)⁻¹ = π m) :
  ∃ ζ ∈ Z, m = ζ ∨ m = ζ * x ^ 2 ∨ m = ζ * a ∨ m = ζ * (a * x ^ 2) := by
 rcases h.fixed_cases hm hx with e | e | e | e
 ·exact ⟨m, (h.ker m).mp e, Or.inl rfl⟩
 ·obtain ⟨ζ, hζ, e1⟩ := h.exists_of_pi_eq e
  exact ⟨ζ, hζ, Or.inr (Or.inl e1)⟩
 ·obtain ⟨ζ, hζ, e1⟩ := h.exists_of_pi_eq e
  exact ⟨ζ, hζ, Or.inr (Or.inr (Or.inl e1))⟩
 ·rw [<- map_mul] at e
  obtain ⟨ζ, hζ, e1⟩ := h.exists_of_pi_eq e; exact ⟨ζ, hζ, Or.inr (Or.inr (Or.inr e1))⟩
theorem ESp.fixed_comm [Finite H] (h : ESp x a M Z π) {m g : H} (hm : m ∈ M)
  (hx : π x * π m * (π x)⁻¹ = π m) (hga : Commute g a) (hgy : Commute g (x ^ 2)) :
  Commute g m := by
 obtain ⟨ζ, hζ, e | e | e | e⟩ := h.fixed_forms hm hx
 all_goals rw [e]
 ·exact h.zc hζ g
 ·exact (show Commute g ζ from h.zc hζ g).mul_right hgy
 ·exact (show Commute g ζ from h.zc hζ g).mul_right hga
 ·exact (show Commute g ζ from h.zc hζ g).mul_right (hga.mul_right hgy)
theorem ESp.card_Z [Finite H] (h : ESp x a M Z π) : Nat.card Z = 2 := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; rw [h.hZ, Nat.card_zpowers]
 exact orderOf_eq_prime (by rw [pow_two]; exact h.tt) h.cfg.t_ne_one
theorem ESp.exists_nx [Finite H] (h : ESp x a M Z π) :
  ∃ m₁ ∈ M, ∃ m₂ ∈ M, π (nx x m₁) = π (x ^ 2) ∧ π (nx x m₂) = π a := by
 obtain ⟨W, hW⟩ : ∃ W : Subgroup H, ∀ g : H, g ∈ W ↔ g ∈ M ∧ π x * π g * (π x)⁻¹ = π g :=
  ⟨M ⊓ (Subgroup.centralizer {π x}).comap π, fun g => by
   rw [Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff,
    mul_inv_eq_iff_eq_mul, eq_comm]⟩
 have hAA := h.pi_sq h.aM; have hYY := h.pi_sq h.yM; have hAY := h.pi_comm h.aM h.yM
 have hW8 : Nat.card W ≤ 8 := by
  have h1 : Nat.card W ≤ 4 * Nat.card Z :=
   card_le_four_mul_of_cosets (x ^ 2) a (a * x ^ 2) (fun g hg => by
    obtain ⟨hgM, hgx⟩ := (hW g).mp hg; rcases h.fixed_cases hgM hgx with e | e | e | e
    ·exact Or.inl ((h.ker g).mp e)
    ·exact Or.inr (Or.inl ((h.ker _).mp (by rw [map_mul, e, hYY])))
    ·exact Or.inr (Or.inr (Or.inl ((h.ker _).mp (by rw [map_mul, e, hAA]))))
    ·exact Or.inr (Or.inr (Or.inr ((h.ker _).mp (by
      rw [map_mul, map_mul, e, mul_assoc, <- mul_assoc (π (x ^ 2)), <- hAY, mul_assoc,
       hYY, mul_one, hAA]))))
   )
  rw [h.card_Z] at h1; exact h1
 have hM := h.card
 obtain ⟨m₃, hm₃, hm₃W⟩ : ∃ m₃ ∈ M, m₃ ∉ W := by
  by_contra hcon
  push Not at hcon
  have h1 := Subgroup.card_le_of_le (show M ≤ W from hcon)
  omega
 have h3 : π (nx x m₃) ≠ 1 := fun e => hm₃W ((hW _).mpr ⟨hm₃, (h.pi_nx_eq_one hm₃).mp e⟩)
 obtain ⟨m₄, hm₄, h4, h34⟩ : ∃ m₄ ∈ M, π (nx x m₄) ≠ 1 ∧ π (nx x m₄) ≠ π (nx x m₃) := by
  by_contra hcon
  push Not at hcon
  have h1 : Nat.card M ≤ 2 * Nat.card W := card_le_two_mul_of_coset m₃⁻¹ (fun g hg => by
   by_cases hg1 : π (nx x g) = 1
   ·exact Or.inl ((hW _).mpr ⟨hg, (h.pi_nx_eq_one hg).mp hg1⟩)
   ·exact Or.inr ((hW _).mpr ⟨M.mul_mem (M.inv_mem hm₃) hg,
     h.fixed_of_nx_eq hg hm₃ (hcon g hg hg1)⟩))
  omega
 have e1 : π (x ^ 2) * (π a * π (x ^ 2)) = π a := by rw [hAY, <- mul_assoc, hYY, one_mul]
 have e2 : π a * (π a * π (x ^ 2)) = π (x ^ 2) := by rw [<- mul_assoc, hAA, one_mul]
 have e3 : π a * π (x ^ 2) * π (x ^ 2) = π a := by rw [mul_assoc, hYY, mul_one]
 have e4 : π a * π (x ^ 2) * π a = π (x ^ 2) := by rw [hAY, mul_assoc, hAA, mul_one]
 have h34m := h.pi_nx_mul hm₃ hm₄; have hm34 := M.mul_mem hm₃ hm₄
 rcases h.nx_cases hm₃ with p | p | p | p
 ·exact absurd p h3
 ·rcases h.nx_cases hm₄ with q | q | q | q
  ·exact absurd q h4
  ·exact absurd (q.trans p.symm) h34
  ·exact ⟨m₃, hm₃, m₄, hm₄, p, q⟩
  ·exact ⟨m₃, hm₃, m₃ * m₄, hm34, p, by rw [h34m, p, q, e1]⟩
 ·rcases h.nx_cases hm₄ with q | q | q | q
  ·exact absurd q h4
  ·exact ⟨m₄, hm₄, m₃, hm₃, q, p⟩
  ·exact absurd (q.trans p.symm) h34
  ·exact ⟨m₃ * m₄, hm34, m₃, hm₃, by rw [h34m, p, q, e2], p⟩
 ·rcases h.nx_cases hm₄ with q | q | q | q
  ·exact absurd q h4
  ·exact ⟨m₄, hm₄, m₃ * m₄, hm34, q, by rw [h34m, p, q, e3]⟩
  ·exact ⟨m₃ * m₄, hm34, m₄, hm₄, by rw [h34m, p, q, e4], q⟩
  ·exact absurd (q.trans p.symm) h34
theorem ESp.exists_rep [Finite H] (h : ESp x a M Z π) {m₁ m₂ : H} (hm₁ : m₁ ∈ M) (hm₂ : m₂ ∈ M)
  (h1 : π (nx x m₁) = π (x ^ 2)) (h2 : π (nx x m₂) = π a) {m : H} (hm : m ∈ M) :
  ∃ m₀ : H, (m₀ = 1 ∨ m₀ = m₁ ∨ m₀ = m₂ ∨ m₀ = m₁ * m₂) ∧ π (nx x m) = π (nx x m₀) := by
 rcases h.nx_cases hm with e | e | e | e
 ·exact ⟨1, Or.inl rfl, by rw [e, nx_one, map_one]⟩
 ·exact ⟨m₁, Or.inr (Or.inl rfl), e.trans h1.symm⟩
 ·exact ⟨m₂, Or.inr (Or.inr (Or.inl rfl)), e.trans h2.symm⟩
 ·exact ⟨m₁ * m₂, Or.inr (Or.inr (Or.inr rfl)), by
   rw [e, h.pi_nx_mul hm₁ hm₂, h1, h2, h.pi_comm h.aM h.yM]⟩
theorem ESp.eq_core [Finite H] [Group.IsSolvable H] (h : ESp x a M Z π)
  (hxO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hMO : M ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  (hMc : ∀ m ∈ M, ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), cm o m ∈ Z) : M = (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have hOn := normalPCore_normal (G := H) 2
 have hO2 := normalPCore_isPGroup (G := H) 2; have hnM := h.nM; have hyO := hMO h.yM
 have hC : (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ⊓ Subgroup.centralizer (M : Set H) ≤ Z := by
  by_contra hcon
  have hZC : Z < (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ⊓ Subgroup.centralizer (M : Set H) :=
   lt_of_le_of_ne (fun z hz => ⟨hMO (h.ZM hz), Subgroup.mem_centralizer_iff.mpr
    (fun m _ => (h.zc hz m))⟩) (fun e => hcon e.ge)
  have hG : IsPGroup 2 (Subgroup.zpowers x ⊔ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) : Subgroup H) :=
   (IsPGroup.of_card_dvd_pow (n := 3) (by
    rw [Nat.card_zpowers, h.cfg.ord]
    norm_num)).to_sup_of_normal_right hO2
  obtain ⟨e, he, heZ, hfix⟩ := exists_mem_not_mem_mod_fixed hG hZC
   (inf_le_left.trans le_sup_right)
   (fun g _ z hz => by
    rw [h.zc hz g, mul_inv_cancel_right]
    exact hz)
   (fun g _ n hn => ⟨hOn.conj_mem n hn.1 g, Subgroup.mem_centralizer_iff.mpr (fun m hm => by
    have h1 := Subgroup.mem_centralizer_iff.mp hn.2 _ (hnM.conj_mem m hm g⁻¹)
    rw [inv_inv] at h1
    calc m * (g * n * g⁻¹) = g * (g⁻¹ * m * g * n) * g⁻¹ := by group
     _ = g * (n * (g⁻¹ * m * g)) * g⁻¹ := by rw [h1]
     _ = g * n * g⁻¹ * m := by group)⟩)
  have hx := hfix x (Subgroup.mem_sup_left (Subgroup.mem_zpowers x))
  have hxe : x * e * x⁻¹ = e ∨ x * e * x⁻¹ = e * x ^ 4 := by
   rcases (h.mem_Z _).mp hx with e1 | e1
   ·exact Or.inl (mul_inv_eq_one.mp e1)
   ·exact Or.inr (by rw [h.zc h.tZ e, <- e1, inv_mul_cancel_right])
  have hyM' : Subgroup.zpowers (x ^ 2) ≤ M := Subgroup.zpowers_le.mpr h.yM
  have heM : e ∈ M := by
   rcases h.cfg.mem_zpowers_of_conj_x hxe with h1 | h1
   ·exact hyM' (mem_zpowers_sq_of_mem hyO hxO h1 he.1)
   ·have h2 := hyM' (mem_zpowers_sq_of_mem hyO hxO h1 (((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).mul_mem
     (hMO h.aM) he.1))
    have h3 : e = a⁻¹ * (a * e) := by group
    rw [h3]; exact M.mul_mem (M.inv_mem h.aM) h2
  exact heZ (h.center e heM (fun n hn => (Subgroup.mem_centralizer_iff.mp he.2 n hn).symm))
 obtain ⟨m₁, hm₁, m₂, hm₂, h1, h2⟩ := h.exists_nx
 have hstep : ∀ (L : Subgroup H) (e : H), L ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) -> e ∈ M →
   Nat.card L ≤ 2 * Nat.card (L ⊓ Subgroup.centralizer {e} : Subgroup H) := fun L e hL he =>
  card_le_two_mul_inf_centralizer (fun g => h.zc h.tZ g) L e
   (fun g hg => (h.mem_Z _).mp (hMc e he g (hL hg)))
 have hs1 := hstep ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) a le_rfl h.aM
 have hs2 := hstep _ (x ^ 2) (inf_le_left : (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ⊓ Subgroup.centralizer {a} ≤ _) h.yM
 have hs3 := hstep _ m₁ ((inf_le_left.trans inf_le_left :
  (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ⊓ Subgroup.centralizer {a} ⊓ Subgroup.centralizer {x ^ 2} ≤ _)) hm₁
 have hs4 := hstep _ m₂ ((inf_le_left.trans (inf_le_left.trans inf_le_left) :
  (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ⊓ Subgroup.centralizer {a} ⊓ Subgroup.centralizer {x ^ 2} ⊓
   Subgroup.centralizer {m₁} ≤ _)) hm₂
 have hK : (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ⊓ Subgroup.centralizer {a} ⊓ Subgroup.centralizer {x ^ 2} ⊓
   Subgroup.centralizer {m₁} ⊓ Subgroup.centralizer {m₂} ≤ Z := by
  intro g hg; obtain ⟨hg, hg2⟩ := Subgroup.mem_inf.mp hg
  obtain ⟨hg, hg1⟩ := Subgroup.mem_inf.mp hg; obtain ⟨hg, hgy⟩ := Subgroup.mem_inf.mp hg
  obtain ⟨hgO, hga⟩ := Subgroup.mem_inf.mp hg
  rw [Subgroup.mem_centralizer_singleton_iff] at hga hgy hg1 hg2
  refine hC ⟨hgO, Subgroup.mem_centralizer_iff.mpr (fun m hm => ?_)⟩
  obtain ⟨m₀, hm₀, e⟩ := h.exists_rep hm₁ hm₂ h1 h2 hm
  have hm₀M : m₀ ∈ M := by
   rcases hm₀ with rfl | rfl | rfl | rfl
   ·exact M.one_mem
   ·exact hm₁
   ·exact hm₂
   ·exact M.mul_mem hm₁ hm₂
  have hgm₀ : Commute g m₀ := by
   rcases hm₀ with rfl | rfl | rfl | rfl
   ·exact Commute.one_right g
   ·exact hg1
   ·exact hg2
   ·exact (show Commute g m₁ from hg1).mul_right hg2
  have hw := h.fixed_comm (M.mul_mem (M.inv_mem hm₀M) hm) (h.fixed_of_nx_eq hm hm₀M e) hga hgy
  have h3 : m = m₀ * (m₀⁻¹ * m) := by group
  rw [h3]; exact (hgm₀.mul_right hw).eq.symm
 have hcK := Subgroup.card_le_of_le hK; rw [h.card_Z] at hcK
 refine Subgroup.eq_of_le_of_card_ge hMO ?_; rw [h.card]; omega
theorem ESp.mul_self_of_eq (h : ESp x a M Z π) {g k ζ : H} (hζ : ζ ∈ Z) (e : g = ζ * k) :
  g * g = k * k := by
 rw [e, mul_assoc, <- mul_assoc k, h.zc hζ k, mul_assoc, <- mul_assoc, h.zz hζ, one_mul]
theorem ESp.nx_mul_a [Finite H] (h : ESp x a M Z π) {m : H} (hm : m ∈ M) :
  nx x (m * a) = x ^ 4 * nx x m := by
 have hc : Commute a (nx x m) :=
  h.fixed_comm (h.nx_mem hm) (h.nx_fixed hm) (Commute.refl a) h.ay
 calc nx x (m * a) = a⁻¹ * nx x m * (x * a * x⁻¹) := by
       unfold nx; group
  _ = a⁻¹ * (nx x m * a) * x ^ 4 := by
    rw [h.cfg.x_conj_a]; group
  _ = nx x m * x ^ 4 := by
    rw [<- hc.eq]; group
  _ = x ^ 4 * nx x m := h.zc h.tZ _
theorem ESp.exists_nx_eq [Finite H] (h : ESp x a M Z π) {w : H} (hw : w ∈ M)
  (hx : π x * π w * (π x)⁻¹ = π w) : ∃ m ∈ M, nx x m = w := by
 obtain ⟨m₁, hm₁, m₂, hm₂, h1, h2⟩ := h.exists_nx
 obtain ⟨m₀, hm₀, e⟩ : ∃ m₀ ∈ M, π w = π (nx x m₀) := by
  rcases h.fixed_cases hw hx with e | e | e | e
  ·exact ⟨1, M.one_mem, by rw [e, nx_one, map_one]⟩
  ·exact ⟨m₁, hm₁, e.trans h1.symm⟩
  ·exact ⟨m₂, hm₂, e.trans h2.symm⟩
  ·exact ⟨m₁ * m₂, M.mul_mem hm₁ hm₂, by
    rw [e, h.pi_nx_mul hm₁ hm₂, h1, h2, h.pi_comm h.aM h.yM]⟩
 obtain ⟨ζ, hζ, e1⟩ := h.exists_of_pi_eq e; rcases (h.mem_Z ζ).mp hζ with rfl | rfl
 ·exact ⟨m₀, hm₀, by rw [e1, one_mul]⟩
 ·exact ⟨m₀ * a, M.mul_mem hm₀ h.aM, by rw [e1, h.nx_mul_a hm₀]⟩
theorem ESp.nx_of_comm_a [Finite H] (h : ESp x a M Z π) {k : H} (hk : k ∈ M)
  (hka : k * a = a * k) : π (nx x k) = 1 ∨ π (nx x k) = π a := by
 obtain ⟨m₁, hm₁, m₂, hm₂, h1, h2⟩ := h.exists_nx
 have hm₂a : Commute m₂ a := by
  obtain ⟨ζ, hζ, e⟩ := h.exists_of_pi_eq h2; have h3 := h.nx_comm hm₂
  rw [h.mul_self_of_eq hζ e, h.aa, cm_eq_one_iff, e] at h3
  have h4 : ζ * (a * m₂) = ζ * (m₂ * a) := by
   rw [<- mul_assoc, h3, <- mul_assoc, h.zc hζ m₂, mul_assoc]
  exact (mul_left_cancel h4).symm
 have hAA := h.pi_sq h.aM; have hAY := h.pi_comm h.aM h.yM
 have key : ∀ k₁ ∈ M, k₁ * a = a * k₁ -> π (nx x k₁) = π (x ^ 2) -> False := by
  intro k₁ hk₁ hk₁a hk₁y; apply h.pi_a_ne; refine h.pi_Z (h.center a h.aM (fun m hm => ?_))
  obtain ⟨m₀, hm₀, e⟩ := h.exists_rep hk₁ hm₂ hk₁y h2 hm
  have hm₀M : m₀ ∈ M := by
   rcases hm₀ with rfl | rfl | rfl | rfl
   ·exact M.one_mem
   ·exact hk₁
   ·exact hm₂
   ·exact M.mul_mem hk₁ hm₂
  have ha₀ : Commute a m₀ := by
   rcases hm₀ with rfl | rfl | rfl | rfl
   ·exact Commute.one_right a
   ·exact hk₁a.symm
   ·exact hm₂a.symm
   ·exact (show Commute a k₁ from hk₁a.symm).mul_right hm₂a.symm
  have hw := h.fixed_comm (M.mul_mem (M.inv_mem hm₀M) hm) (h.fixed_of_nx_eq hm hm₀M e)
   (Commute.refl a) h.ay
  have h3 : m = m₀ * (m₀⁻¹ * m) := by group
  rw [h3]; exact (ha₀.mul_right hw).eq
 rcases h.nx_cases hk with e | e | e | e
 ·exact Or.inl e
 ·exact (key k hk hka e).elim
 ·exact Or.inr e
 ·refine (key (k * m₂) (M.mul_mem hk hm₂)
   ((show Commute k a from hka).mul_left hm₂a).eq ?_).elim
  rw [h.pi_nx_mul hk hm₂, e, h2, hAY, mul_assoc, hAA, mul_one]
theorem ESp.comm_or (h : ESp x a M Z π) {m n : H} (hm : m ∈ M) (hn : n ∈ M) :
  m * n = n * m ∨ m * n = x ^ 4 * (n * m) := by
 rcases (h.mem_Z _).mp (h.comm m hm n hn) with e | e
 ·exact Or.inl (cm_eq_one_iff.mp e)
 ·right
  unfold cm at e; rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul] at e; rw [e, mul_assoc]
theorem ESp.exists_nx_y [Finite H] (h : ESp x a M Z π) :
  ∃ m₁ ∈ M, m₁ * a = x ^ 4 * (a * m₁) ∧ x ^ 2 * m₁ = x ^ 4 * (m₁ * x ^ 2) ∧
   π (nx x m₁) = π (x ^ 2) := by
 obtain ⟨m₁, hm₁, -, -, h1, -⟩ := h.exists_nx; refine ⟨m₁, hm₁, ?_, ?_, h1⟩
 ·rcases h.comm_or hm₁ h.aM with e | e
  ·exfalso
   rcases h.nx_of_comm_a hm₁ e with e1 | e1
   ·exact h.pi_y_ne (h1.symm.trans e1)
   ·exact h.pi_a_ne_y (e1.symm.trans h1)
  ·exact e
 ·obtain ⟨ζ, hζ, e⟩ := h.exists_of_pi_eq h1
  have h3 := h.nx_comm hm₁; rw [h.mul_self_of_eq hζ e, h.yy, e] at h3; unfold cm at h3
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul] at h3; apply mul_left_cancel (a := ζ)
  calc ζ * (x ^ 2 * m₁) = x ^ 4 * m₁ * (ζ * x ^ 2) := by rw [<- mul_assoc, h3]
   _ = ζ * (x ^ 4 * (m₁ * x ^ 2)) := by
    rw [<- mul_assoc (x ^ 4 * m₁), mul_assoc (x ^ 4) m₁ ζ, h.zc hζ m₁, <- mul_assoc (x ^ 4),
     h.zc hζ (x ^ 4)]
    simp only [mul_assoc]
theorem eq_one_of_pow_three_of_pow_two_pow {G : Type*} [Group G] {q : G} {k : ℕ} (h3 : q ^ 3 = 1)
  (h2 : q ^ 2 ^ k = 1) : q = 1 := by
 have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h3) (orderOf_dvd_of_pow_eq_one h2)
 have hcop : Nat.gcd 3 (2 ^ k) = 1 := Nat.Coprime.pow_right k (by decide)
 rw [hcop] at hd; exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
variable {Q : Type} [Group Q] {ρ : H →* Q} {R : Subgroup Q}

structure ES (x a : H) (M Z : Subgroup H) (π : H →* K) (ρ : H →* Q) (R : Subgroup Q) : Prop where
 pre : ESp x a M Z π
 core : M = (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)
 xM : x ∉ M
 e0 : ∀ m ∈ M, (∀ u : H, u ^ 3 = 1 -> π (u * m * u⁻¹) = π m) -> m ∈ Z
 kerρ : ∀ g : H, ρ g = 1 ↔ g ∈ M
 surj : Function.Surjective ρ
 qs : QStr Q (ρ x) R
def FG (M : Subgroup H) (t : H) (F : Subgroup H) : Prop :=
 F ≤ M ∧ t ∉ F ∧ ∀ m ∈ M, (∀ f ∈ F, m * f = f * m) -> m ∈ F ∨ m * t ∈ F
theorem O8Cfg.exists_es {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {x a : H}
  (hc : O8Cfg H x a) (hy : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  (hxO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (M : Subgroup H) (hMn : M.Normal) (hM : Nat.card M = 32)
  (haM : a ∈ M) (hyM : x ^ 2 ∈ M) (hMO : M ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  (hMc : ∀ m ∈ M, ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * m * o⁻¹ = m ∨ o * m * o⁻¹ = m * x ^ 4)
  (hMsq : ∀ m ∈ M, m ^ 2 = 1 ∨ m ^ 2 = x ^ 4)
  (hMZ : ∀ m ∈ M, (∀ n ∈ M, m * n = n * m) -> m = 1 ∨ m = x ^ 4)
  (hgen : ∀ K : Subgroup H, K.Normal -> a ∈ K -> M ≤ K) :
  ∃ (K Q : Type) (_ : Group K) (_ : Group Q) (π : H →* K) (ρ : H →* Q) (R : Subgroup Q),
   ES x a M (Subgroup.zpowers (x ^ 4)) π ρ R := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hZn : (Subgroup.zpowers (x ^ 4)).Normal := ⟨fun n hn g => by
  rw [hc.conj_of_mem hn g]
  exact hn⟩
 have hOn := normalPCore_normal (G := H) 2; have hzmem := mem_zpowers_iff_of_mul_self hc.t_mul_t
 have hp : ESp x a M (Subgroup.zpowers (x ^ 4)) (QuotientGroup.mk' (Subgroup.zpowers (x ^ 4))) :=
  {cfg := hc
   hZ := rfl
   ker := fun g => QuotientGroup.eq_one_iff g
   nM := hMn
   aM := haM
   yM := hyM
   comm := fun m hm n hn => by
    unfold cm; rcases hMc n hn m (hMO hm) with e | e
    ·rw [e, mul_inv_cancel]
     exact Subgroup.one_mem _
    ·rw [e, hc.conj_of_mem (Subgroup.mem_zpowers _) n]
     exact Subgroup.mem_zpowers _
   sq := fun m hm => by
    rw [<- pow_two]; exact (hzmem _).mpr (hMsq m hm)
   center := fun m hm hmc => (hzmem _).mpr (hMZ m hm hmc)
   card := hM }
 have hcore := hp.eq_core hxO hMO (fun m hm o ho => by
  unfold cm; rcases hMc m hm o ho with e | e
  ·rw [e, mul_inv_cancel]
   exact Subgroup.one_mem _
  ·rw [e, mul_assoc, <- hc.central (m⁻¹), <- mul_assoc, mul_inv_cancel, one_mul]
   exact Subgroup.mem_zpowers _)
 refine ⟨_, _, inferInstance, inferInstance, QuotientGroup.mk' (Subgroup.zpowers (x ^ 4)),
  QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)), (sSup {N₉ : Subgroup (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))), ?_⟩
 exact
  {pre := hp
   core := hcore
   xM := hcore ▸ hxO
   e0 := fun m hm h3 => by
    refine (hzmem m).mpr (hc.eq_of_three_fixed hy hxO M hMn haM hMZ hgen hm (fun u hu => ?_))
    rcases (hzmem _).mp (hp.pi_eq.mp (h3 u hu)) with e | e
    ·exact Or.inl (mul_inv_eq_one.mp e)
    ·exact Or.inr (by rw [hc.central m, <- e, inv_mul_cancel_right])
   kerρ := fun g => by
    rw [hcore]; exact QuotientGroup.eq_one_iff g
   surj := QuotientGroup.mk'_surjective _
   qs := hc.gc.qStr_quotient ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (normalPCore_quotient_eq_bot 2) hy hxO }
theorem ES.pow_four (h : ES x a M Z π ρ R) {m : H} (hm : m ∈ M) : m ^ 4 = 1 := by
 rw [show m ^ 4 = m * m * (m * m) by simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
 exact h.pre.zz (h.pre.sq m hm)
theorem ES.mem_of_centralizes [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {g : H}
  (hg : ∀ m ∈ M, g * m = m * g) : g ∈ Z := by
 have hgM : g ∈ M := by
  rw [h.core]; exact h.pre.cfg.mem_of_centralizes (fun o ho => hg o (h.core ▸ ho))
 exact h.pre.center g hgM hg
theorem ES.rho_sq (h : ES x a M Z π ρ R) {g : H} {k : ℕ} (hg : g ^ 2 ^ k = 1) :
  ρ g * ρ g = 1 := by
 rw [<- pow_two]
 exact eq_one_of_pow_three_of_pow_two_pow (h.qs.exp _ (h.qs.sq (ρ g))) (k := k) (by
  rw [<- pow_mul, mul_comm, pow_mul, <- map_pow, hg, map_one, one_pow])
theorem ES.rho_mem (h : ES x a M Z π ρ R) {u : H} (hu : u ^ 3 = 1) : ρ u ∈ R := by
 have h1 : ρ u = (ρ u ^ 2) ^ 2 := by
  rw [<- pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, <- map_pow, hu, map_one, one_mul]
 rw [h1]; exact R.pow_mem (h.qs.sq (ρ u)) 2
theorem ES.exists_lift (h : ES x a M Z π ρ R) {r : Q} (hr : r ∈ R) :
  ∃ u : H, u ^ 3 = 1 ∧ ρ u = r := by
 obtain ⟨g, rfl⟩ := h.surj r
 have h3 : g ^ 3 ∈ M := (h.kerρ _).mp (by
  rw [map_pow]
  exact h.qs.exp _ hr)
 refine ⟨g ^ 4, ?_, ?_⟩
 ·rw [<- pow_mul, mul_comm, pow_mul]
  exact h.pow_four h3
 ·rw [map_pow, show 4 = 3 + 1 from rfl, pow_succ, h.qs.exp _ hr, one_mul]
theorem ES.exists_conj_comm (h : ES x a M Z π ρ R) {q : Q} (hq : q * q = 1) :
  ∃ r ∈ R, r * q * r⁻¹ * ρ x = ρ x * (r * q * r⁻¹) := by
 have hzz := h.qs.z_mul_z; have hzi := h.qs.z_inv
 have hqi : q⁻¹ = q := inv_eq_of_mul_eq_one_left hq
 obtain ⟨w, hw⟩ : ∃ w : Q, w = ρ x * q := ⟨_, rfl⟩
 have hq' : q = ρ x * w := by rw [hw, <- mul_assoc, hzz, one_mul]
 have hr : ρ x * q * (ρ x)⁻¹ * q⁻¹ = w * w := by rw [hzi, hqi, hw, mul_assoc]
 have hrR : w * w ∈ R := hr ▸ h.qs.commutator (ρ x) q
 have h1 : ρ x * w = w⁻¹ * ρ x := by
  rw [hw, mul_inv_rev, hqi, hzi, <- mul_assoc, hzz, one_mul, mul_assoc, hzz, mul_one]
 have h2 : ρ x * w⁻¹ = w * ρ x := by
  rw [hw, mul_inv_rev, hqi, hzi, mul_assoc]
 have h6 : w ^ 3 = (w ^ 3)⁻¹ := by
  have e := h.qs.exp _ hrR
  exact eq_inv_of_mul_eq_one_left (by
   rw [<- pow_add, show 3 + 3 = 2 * 3 from rfl, pow_mul, pow_two]
   exact e)
 refine ⟨w * w, hrR, ?_⟩
 have hA : w * w * q * (w * w)⁻¹ * ρ x = w ^ 3 := by
  rw [hq']
  calc w * w * (ρ x * w) * (w * w)⁻¹ * ρ x = w * w * (ρ x * w⁻¹) * ρ x := by group
   _ = w * w * (w * ρ x) * ρ x := by rw [h2]
   _ = w ^ 3 * (ρ x * ρ x) := by
     rw [pow_succ, pow_two]; group
   _ = w ^ 3 := by rw [hzz, mul_one]
 have hB : ρ x * (w * w * q * (w * w)⁻¹) = (w ^ 3)⁻¹ := by
  rw [hq']
  calc ρ x * (w * w * (ρ x * w) * (w * w)⁻¹) = ρ x * w * w * (ρ x * w⁻¹) := by group
   _ = w⁻¹ * ρ x * w * (w * ρ x) := by rw [h1, h2]
   _ = w⁻¹ * (ρ x * w) * w * ρ x := by group
   _ = w⁻¹ * (w⁻¹ * ρ x) * w * ρ x := by rw [h1]
   _ = w⁻¹ * w⁻¹ * (ρ x * w) * ρ x := by group
   _ = w⁻¹ * w⁻¹ * (w⁻¹ * ρ x) * ρ x := by rw [h1]
   _ = (w ^ 3)⁻¹ * (ρ x * ρ x) := by
     rw [pow_succ, pow_two]; group
   _ = (w ^ 3)⁻¹ := by rw [hzz, mul_one]
 rw [hA, hB]; exact h6
theorem ES.exists_decomp (h : ES x a M Z π ρ R) (q : Q) :
  ∃ c r : Q, c * ρ x = ρ x * c ∧ r ∈ R ∧ q = c * r := by
 have hs := h.qs.sq q; obtain ⟨p, hp⟩ : ∃ p : Q, p = q ^ 3 := ⟨_, rfl⟩
 have hpp : p * p = 1 := by
  rw [hp, <- pow_add, show 3 + 3 = 2 * 3 from rfl, pow_mul]
  exact h.qs.exp _ hs
 have hqs : q = (q ^ 2)⁻¹ * p := by
  rw [hp, show q ^ 3 = q ^ 2 * q from pow_succ q 2, inv_mul_cancel_left]
 obtain ⟨r, hr, hc⟩ := h.exists_conj_comm hpp
 refine ⟨r * p * r⁻¹, (r * p * r⁻¹)⁻¹ * ((q ^ 2)⁻¹ * r⁻¹) * (r * p * r⁻¹)⁻¹⁻¹ * r, hc,
  R.mul_mem (h.qs.normal.conj_mem _ (R.mul_mem (R.inv_mem hs) (R.inv_mem hr)) _) hr, ?_⟩
 obtain ⟨s, hs'⟩ : ∃ s : Q, s = q ^ 2 := ⟨_, rfl⟩
 rw [<- hs'] at hqs ⊢
 rw [hqs]; group
theorem ES.rho_eq_of_fix [Finite H] (h : ES x a M Z π ρ R) {c : H}
  (hc : ρ c * ρ x = ρ x * ρ c) (hy : π (c * x ^ 2 * c⁻¹) = π (x ^ 2)) :
  ρ c = 1 ∨ ρ c = ρ x := by
 have hp := h.pre; obtain ⟨w, hw⟩ : ∃ w : H, w = c * x * c⁻¹ * x⁻¹ := ⟨_, rfl⟩
 have hwM : w ∈ M := (h.kerρ _).mp (by
  rw [hw, map_mul, map_mul, map_mul, map_inv, map_inv, hc]
  group)
 have hsq : c * x ^ 2 * c⁻¹ = w * (x * w * x⁻¹) * x ^ 2 := by
  rw [hw, pow_two]; group
 have hfix : π x * π w * (π x)⁻¹ = π w := by
  rw [hsq, map_mul, map_mul, map_mul, map_mul, map_inv, mul_eq_right] at hy
  rw [eq_inv_of_mul_eq_one_right hy, hp.pi_inv hwM]
 obtain ⟨m, hm, e⟩ := hp.exists_nx_eq hwM hfix
 have hcx : m * c ∈ Subgroup.zpowers x := by
  rw [<- hp.cfg.centralizer_eq, Subgroup.mem_centralizer_singleton_iff]
  have e1 : m⁻¹ * (x * m * x⁻¹) = c * x * c⁻¹ * x⁻¹ := by
   rw [<- hw, <- e]; rfl
  have e2 : x * m = m * (c * x * c⁻¹) := by
   calc x * m = m * (m⁻¹ * (x * m * x⁻¹)) * x := by group
    _ = m * (c * x * c⁻¹) := by
     rw [e1]; group
  calc m * c * x = m * (c * x * c⁻¹) * c := by group
   _ = x * (m * c) := by rw [<- e2, mul_assoc]
 obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hcx
 have h1 : ρ c = ρ x ^ k := by
  rw [<- map_zpow, hk, map_mul, (h.kerρ m).mpr hm, one_mul]
 have h2 : ρ x ^ (2 : ℤ) = 1 := by
  rw [zpow_ofNat]; exact h.qs.zsq
 rcases Int.even_or_odd' k with ⟨j, hj | hj⟩
 ·exact Or.inl (by rw [h1, hj, zpow_mul, h2, one_zpow])
 ·exact Or.inr (by rw [h1, hj, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one])
theorem ES.conj_classes [Finite H] (h : ES x a M Z π ρ R) {c : H}
  (hc : ρ c * ρ x = ρ x * ρ c) :
  π (c * a * c⁻¹) = π a ∧
   (π (c * x ^ 2 * c⁻¹) = π (x ^ 2) ∨ π (c * x ^ 2 * c⁻¹) = π a * π (x ^ 2)) := by
 have hp := h.pre
 obtain ⟨o, ho, hxc⟩ : ∃ o ∈ M, x * c = c * x * o :=
  ⟨x⁻¹ * c⁻¹ * x * c, (h.kerρ _).mp (by
   rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_assoc, <- hc]
   group), by group⟩
 have hfix : ∀ e ∈ M, π x * π e * (π x)⁻¹ = π e →
   π x * π (c * e * c⁻¹) * (π x)⁻¹ = π (c * e * c⁻¹) := by
  intro e he hx
  have e1 : x * (c * e * c⁻¹) * x⁻¹ = c * (x * (o * e * o⁻¹) * x⁻¹) * c⁻¹ := by
   calc x * (c * e * c⁻¹) * x⁻¹ = x * c * e * (x * c)⁻¹ := by group
    _ = c * (x * (o * e * o⁻¹) * x⁻¹) * c⁻¹ := by
     rw [hxc]; group
  have e2 : π (o * e * o⁻¹) = π e := by
   rw [map_mul, map_mul, map_inv, hp.pi_comm ho he, mul_inv_cancel_right]
  calc π x * π (c * e * c⁻¹) * (π x)⁻¹ = π (x * (c * e * c⁻¹) * x⁻¹) := by
        simp only [map_mul, map_inv]
   _ = π c * (π x * π e * (π x)⁻¹) * (π c)⁻¹ := by
     rw [e1, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, e2]
   _ = π (c * e * c⁻¹) := by rw [hx, map_mul, map_mul, map_inv]
 have hy4 : x ^ 2 * x ^ 2 ≠ 1 := by
  rw [hp.yy]; exact hp.cfg.t_ne_one
 have hay : a * x ^ 2 * (a * x ^ 2) ≠ 1 := by
  rw [mul_assoc, <- mul_assoc (x ^ 2), <- hp.ay, mul_assoc, <- mul_assoc, hp.aa, one_mul]; exact hy4
 constructor
 ·have hcM := hp.nM.conj_mem a hp.aM c
  have hsq : c * a * c⁻¹ * (c * a * c⁻¹) = 1 := by
   calc c * a * c⁻¹ * (c * a * c⁻¹) = c * (a * a) * c⁻¹ := by group
    _ = 1 := by
     rw [hp.aa]; group
  rcases hp.fixed_cases hcM (hfix a hp.aM hp.pi_xa) with e | e | e | e
  ·exfalso
   have h1 := (hp.ker _).mp e; have h2 : a = c⁻¹ * (c * a * c⁻¹) * c := by group
   apply hp.pi_a_ne; rw [h2, mul_assoc, <- hp.zc h1 c, inv_mul_cancel_left]; exact hp.pi_Z h1
  ·obtain ⟨ζ, hζ, e1⟩ := hp.exists_of_pi_eq e
   rw [hp.mul_self_of_eq hζ e1] at hsq; exact absurd hsq hy4
  ·exact e
  ·rw [<- map_mul] at e
   obtain ⟨ζ, hζ, e1⟩ := hp.exists_of_pi_eq e; rw [hp.mul_self_of_eq hζ e1] at hsq
   exact absurd hsq hay
 ·have hcM := hp.nM.conj_mem (x ^ 2) hp.yM c
  have hsq : c * x ^ 2 * c⁻¹ * (c * x ^ 2 * c⁻¹) ≠ 1 := by
   intro e; apply hy4
   have e1 : x ^ 2 * x ^ 2 = c⁻¹ * (c * x ^ 2 * c⁻¹ * (c * x ^ 2 * c⁻¹)) * c := by group
   rw [e1, e]; group
  rcases hp.fixed_cases hcM (hfix _ hp.yM hp.pi_xy) with e | e | e | e
  ·exfalso
   exact hsq (hp.zz ((hp.ker _).mp e))
  ·exact Or.inl e
  ·exfalso
   obtain ⟨ζ, hζ, e1⟩ := hp.exists_of_pi_eq e; rw [hp.mul_self_of_eq hζ e1, hp.aa] at hsq
   exact hsq rfl
  ·exact Or.inr e
theorem ES.eq_one_of_comm_a [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {u : H}
  (hu : u ^ 3 = 1) (hua : u * a = a * u) : u = 1 := by
 have hp := h.pre; have hnM := hp.nM; have hcu : Commute u a := hua
 have huinv : u⁻¹ * a * u = a := by rw [hcu.inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]
 have hu3 : u * u * u = 1 := by
  rw [<- pow_two, <- pow_succ]; exact hu
 have hu2 : u * u = u⁻¹ := eq_inv_of_mul_eq_one_left hu3
 have hcube : ∀ g : H, g = u * (u * (u * g * u⁻¹) * u⁻¹) * u⁻¹ := fun g => by
  calc g = u * u * u * g * (u * u * u)⁻¹ := by
        rw [hu3]; group
   _ = u * (u * (u * g * u⁻¹) * u⁻¹) * u⁻¹ := by group
 obtain ⟨o, ho, hxu⟩ : ∃ o ∈ M, x * u * x⁻¹ = o * u⁻¹ :=
  ⟨x * u * x⁻¹ * u, (h.kerρ _).mp (by
   rw [map_mul, map_mul, map_mul, map_inv, h.qs.inv _ (h.rho_mem hu), inv_mul_cancel]),
   by group⟩
 have hAA := hp.pi_sq hp.aM
 have hfixA : ∀ e : H, (π e = 1 ∨ π e = π a) -> Commute u e ∧ e * e = 1 := by
  rintro e (he | he)
  ·have hz := (hp.ker e).mp he
   exact ⟨hp.zc hz u, hp.zz hz⟩
  ·obtain ⟨ζ, hζ, e1⟩ := hp.exists_of_pi_eq he
   refine ⟨?_, by rw [hp.mul_self_of_eq hζ e1, hp.aa]⟩
   rw [e1]; exact (show Commute u ζ from hp.zc hζ u).mul_right hcu
 have hconjK : ∀ k : H, k * a = a * k -> u * k * u⁻¹ * a = a * (u * k * u⁻¹) := fun k hka =>
  ((hcu.mul_left (show Commute k a from hka)).mul_left hcu.inv_left).eq
 have hstep : ∀ k ∈ M, k * a = a * k →
   ∃ ε : K, (ε = 1 ∨ ε = π a) ∧ π (u⁻¹ * k * u) = π (u * k * u⁻¹) * ε := by
  intro k hk hka; have hk' : u * k * u⁻¹ ∈ M := hnM.conj_mem k hk u
  have h1 := hp.nx_of_comm_a hk hka; have h2 := hp.nx_of_comm_a hk' (hconjK k hka)
  obtain ⟨hc1, -⟩ := hfixA _ h1
  have e1 : x * (u * k * u⁻¹) * x⁻¹ = o * (u⁻¹ * (x * k * x⁻¹) * u) * o⁻¹ := by
   calc x * (u * k * u⁻¹) * x⁻¹ = x * u * x⁻¹ * (x * k * x⁻¹) * (x * u * x⁻¹)⁻¹ := by group
    _ = o * (u⁻¹ * (x * k * x⁻¹) * u) * o⁻¹ := by
     rw [hxu]; group
  rw [conj_eq_mul_nx x k, conj_eq_mul_nx x (u * k * u⁻¹)] at e1
  have e2 : u⁻¹ * (k * nx x k) * u = u⁻¹ * k * u * nx x k := by
   calc u⁻¹ * (k * nx x k) * u = u⁻¹ * k * (nx x k * u) := by group
    _ = u⁻¹ * k * u * nx x k := by
     rw [<- hc1.eq]; group
  have hm1 : u⁻¹ * k * u ∈ M := by
   have := hnM.conj_mem k hk u⁻¹; rwa [inv_inv] at this
  have hm2 : u⁻¹ * k * u * nx x k ∈ M := M.mul_mem hm1 (hp.nx_mem hk)
  have e3 : π (u * k * u⁻¹) * π (nx x (u * k * u⁻¹)) = π (u⁻¹ * k * u) * π (nx x k) := by
   calc π (u * k * u⁻¹) * π (nx x (u * k * u⁻¹))
     = π (o * (u⁻¹ * k * u * nx x k) * o⁻¹) := by rw [<- map_mul, e1, e2]
    _ = π o * π (u⁻¹ * k * u * nx x k) * (π o)⁻¹ := by rw [map_mul, map_mul, map_inv]
    _ = π (u⁻¹ * k * u * nx x k) := by rw [hp.pi_comm ho hm2, mul_inv_cancel_right]
    _ = π (u⁻¹ * k * u) * π (nx x k) := map_mul _ _ _
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at e3
  ·exact ⟨1, Or.inl rfl, by rw [mul_one, mul_one] at e3; rw [mul_one]; exact e3.symm⟩
  ·exact ⟨π a, Or.inr rfl, by rw [mul_one] at e3; exact e3.symm⟩
  ·refine ⟨π a, Or.inr rfl, ?_⟩
   rw [mul_one] at e3; rw [e3, mul_assoc _ (π a) (π a), hAA, mul_one]
  ·exact ⟨1, Or.inl rfl, by rw [mul_one]; exact (mul_right_cancel e3).symm⟩
 have hK : ∀ k ∈ M, k * a = a * k -> u * k * u⁻¹ = k := by
  intro k hk hka; have hk' : u * k * u⁻¹ ∈ M := hnM.conj_mem k hk u
  obtain ⟨ε, hε, e⟩ := hstep k hk hka
  obtain ⟨ε', hε', e'⟩ := hstep (u * k * u⁻¹) hk' (hconjK k hka)
  have e4 : u⁻¹ * (u * k * u⁻¹) * u = k := by group
  have e5 : u * (u * k * u⁻¹) * u⁻¹ = u⁻¹ * k * u := by
   calc u * (u * k * u⁻¹) * u⁻¹ = u * u * k * (u * u)⁻¹ := by group
    _ = u⁻¹ * k * u := by rw [hu2, inv_inv]
  rw [e4, e5, e] at e'
  have hcls : π (u * k * u⁻¹) = π k ∨ π (u * k * u⁻¹) = π k * π a := by
   rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
   ·left
    rw [e', mul_one, mul_one]
   ·right
    rw [e', mul_one, mul_assoc _ (π a) (π a), hAA, mul_one]
   ·right
    rw [e', mul_one, mul_assoc _ (π a) (π a), hAA, mul_one]
   ·left
    rw [e', mul_assoc _ (π a) (π a), hAA, mul_one]
  obtain ⟨β, hβcls, hkβ⟩ : ∃ β : H, (π β = 1 ∨ π β = π a) ∧ u * k * u⁻¹ = k * β := by
   rcases hcls with e0 | e0
   ·obtain ⟨ζ, hζ, e1⟩ := hp.exists_of_pi_eq e0
    exact ⟨ζ, Or.inl (hp.pi_Z hζ), by rw [e1, hp.zc hζ k]⟩
   ·rw [<- map_mul] at e0
    obtain ⟨ζ, hζ, e1⟩ := hp.exists_of_pi_eq e0
    exact ⟨ζ * a, Or.inr (by rw [map_mul, hp.pi_Z hζ, one_mul]), by
     rw [e1, <- mul_assoc, <- mul_assoc, hp.zc hζ k]⟩
  obtain ⟨hcβ, hββ⟩ := hfixA β hβcls
  have e6 : u * (k * β) * u⁻¹ = k * β * β := by
   calc u * (k * β) * u⁻¹ = u * k * u⁻¹ * (u * β * u⁻¹) := by group
    _ = k * β * β := by rw [hkβ, hcβ.eq, mul_inv_cancel_right]
  have e7 : u * (k * β * β) * u⁻¹ = k * β * β * β := by
   calc u * (k * β * β) * u⁻¹ = u * (k * β) * u⁻¹ * (u * β * u⁻¹) := by group
    _ = k * β * β * β := by rw [e6, hcβ.eq, mul_inv_cancel_right]
  have e8 : k = k * β * β * β := by
   calc k = u * (u * (u * k * u⁻¹) * u⁻¹) * u⁻¹ := hcube k
    _ = k * β * β * β := by rw [hkβ, e6, e7]
  rw [mul_assoc k β β, hββ, mul_one] at e8; rw [hkβ, mul_eq_left.mp e8.symm, mul_one]
 have hcent : ∀ m ∈ M, u * m = m * u := by
  intro m hm; obtain ⟨β, hβ⟩ : ∃ β : H, β = u * m * u⁻¹ * m⁻¹ := ⟨_, rfl⟩
  have hβM : β ∈ M := hβ ▸ M.mul_mem (hnM.conj_mem m hm u) (M.inv_mem hm)
  obtain ⟨ζ, hζ, e1⟩ : ∃ ζ ∈ Z, m * a * m⁻¹ = ζ * a := ⟨cm m a, hp.comm m hm a hp.aM, by
   unfold cm
   group⟩
  have hcζ : Commute u (ζ * a) := (show Commute u ζ from hp.zc hζ u).mul_right hcu
  have e2 : u * m * u⁻¹ * a * (u * m * u⁻¹)⁻¹ = ζ * a := by
   calc u * m * u⁻¹ * a * (u * m * u⁻¹)⁻¹ = u * (m * (u⁻¹ * a * u) * m⁻¹) * u⁻¹ := by group
    _ = ζ * a := by rw [huinv, e1, hcζ.eq, mul_inv_cancel_right]
  have e3 : m⁻¹ * (ζ * a) * m = a := by
   rw [<- e1]; group
  have e4 : m⁻¹ * a * m = ζ * a := by
   calc m⁻¹ * a * m = ζ * (m⁻¹ * (ζ * a) * m) := by
         rw [<- mul_assoc m⁻¹ ζ a, hp.zc hζ m⁻¹, mul_assoc ζ, mul_assoc ζ, <- mul_assoc ζ ζ,
          hp.zz hζ, one_mul, mul_assoc]
    _ = ζ * a := by rw [e3]
  have hβa : β * a = a * β := by
   apply mul_inv_eq_iff_eq_mul.mp
   calc β * a * β⁻¹ = u * m * u⁻¹ * (m⁻¹ * a * m) * (u * m * u⁻¹)⁻¹ := by
         rw [hβ]; group
    _ = ζ * (u * m * u⁻¹ * a * (u * m * u⁻¹)⁻¹) := by
      rw [e4, <- mul_assoc (u * m * u⁻¹) ζ a, hp.zc hζ (u * m * u⁻¹), mul_assoc ζ,
       mul_assoc ζ]
    _ = a := by rw [e2, <- mul_assoc, hp.zz hζ, one_mul]
  have hβu := hK β hβM hβa
  have hm1 : u * m * u⁻¹ = β * m := by
   rw [hβ]; group
  have e6 : u * (β * m) * u⁻¹ = β * β * m := by
   calc u * (β * m) * u⁻¹ = u * β * u⁻¹ * (u * m * u⁻¹) := by group
    _ = β * β * m := by rw [hβu, hm1, mul_assoc]
  have e7 : u * (β * β * m) * u⁻¹ = β * β * β * m := by
   calc u * (β * β * m) * u⁻¹ = u * β * u⁻¹ * (u * (β * m) * u⁻¹) := by group
    _ = β * β * β * m := by rw [hβu, e6, mul_assoc, mul_assoc, mul_assoc]
  have e8 : m = β * β * β * m := by
   calc m = u * (u * (u * m * u⁻¹) * u⁻¹) * u⁻¹ := hcube m
    _ = β * β * β * m := by rw [hm1, e6, e7]
  have hβ3 : β * β * β = 1 := mul_eq_right.mp e8.symm; have hβ4 := h.pow_four hβM
  rw [show β ^ 4 = β * β * β * β by simp only [pow_succ, pow_zero, one_mul], hβ3,
   one_mul] at hβ4
  rw [hβ4, one_mul] at hm1; exact mul_inv_eq_iff_eq_mul.mp hm1
 rcases (hp.mem_Z u).mp (h.mem_of_centralizes hcent) with e | e
 ·exact e
 ·exfalso
  rw [e] at hu3; rw [hp.tt, one_mul] at hu3; exact hp.cfg.t_ne_one hu3
theorem ES.exists_involution [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) :
    ∃ v ∈ M, v * v = 1 ∧ v * a = a * v ∧ π v ≠ 1 ∧ π v ≠ π a := by
  by_contra hcon
  push Not at hcon
  have hp := h.pre; have hnM := hp.nM; have hT := hp.cfg.t_ne_one
  have tc : ∀ g : H, g * x ^ 4 = x ^ 4 * g := fun g => hp.zc hp.tZ g
  obtain ⟨r, hr, hr1⟩ : ∃ r ∈ R, r ≠ 1 := by
    by_contra hc
    push Not at hc
    exact h.qs.ne_bot ((Subgroup.eq_bot_iff_forall R).mpr hc)
  obtain ⟨u, hu, hur⟩ := h.exists_lift hr
  have hu1 : u ≠ 1 := fun e => hr1 (by rw [<- hur, e, map_one])
  have hu3 : u * u * u = 1 := by
    rw [<- pow_two, <- pow_succ]; exact hu
  have hcube : ∀ g : H, u * (u * (u * g * u⁻¹) * u⁻¹) * u⁻¹ = g := fun g => by
    calc u * (u * (u * g * u⁻¹) * u⁻¹) * u⁻¹ = u * u * u * g * (u * u * u)⁻¹ := by group
      _ = g := by
        rw [hu3]; group
  have hconj3 : ∀ p q : H, u * (p * q) * u⁻¹ = u * p * u⁻¹ * (u * q * u⁻¹) := fun p q => by group
  have hTu : ∀ g : H, u * (x ^ 4 * g) * u⁻¹ = x ^ 4 * (u * g * u⁻¹) := fun g => by
    rw [<- mul_assoc, tc u]; simp only [mul_assoc]
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : H, a₁ = u * a * u⁻¹ := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : H, a₂ = u * a₁ * u⁻¹ := ⟨_, rfl⟩
  have ha₀ : u * a₂ * u⁻¹ = a := by
    rw [ha₂, ha₁]; exact hcube a
  have ha₁M : a₁ ∈ M := ha₁ ▸ hnM.conj_mem a hp.aM u
  have ha₂M : a₂ ∈ M := ha₂ ▸ hnM.conj_mem a₁ ha₁M u
  have h11 : a₁ * a₁ = 1 := by
    rw [ha₁, <- hconj3, hp.aa]; group
  have h22 : a₂ * a₂ = 1 := by
    rw [ha₂, <- hconj3, h11]; group
  have hna : a₁ * a ≠ a * a₁ := by
    intro hc
    have hcls : π a₁ = 1 ∨ π a₁ = π a := by
      by_cases h1 : π a₁ = 1
      · exact Or.inl h1
      · exact Or.inr (hcon a₁ ha₁M h11 hc h1)
    rcases hcls with e | e
    · have hz := (hp.ker _).mp e
      apply hp.pi_a_ne
      have e1 : a = u⁻¹ * a₁ * u := by
        rw [ha₁]; group
      rw [e1, mul_assoc, <- hp.zc hz u, inv_mul_cancel_left]; exact e
    · obtain ⟨ζ, hζ, e1⟩ := hp.exists_of_pi_eq e
      rcases (hp.mem_Z ζ).mp hζ with rfl | rfl
      · rw [one_mul, ha₁] at e1
        exact hu1 (h.eq_one_of_comm_a hu (mul_inv_eq_iff_eq_mul.mp e1))
      · rw [ha₁] at e1
        have e2 : u * (x ^ 4 * a) * u⁻¹ = a := by
          rw [hTu, e1, <- mul_assoc, hp.tt, one_mul]
        have e3 := hcube a; rw [e1, e2, e1] at e3; exact hT (mul_eq_right.mp e3)
  have h01 : a₁ * a = x ^ 4 * (a * a₁) := (hp.comm_or ha₁M hp.aM).resolve_left hna
  have h12 : a₂ * a₁ = x ^ 4 * (a₁ * a₂) := by
    calc a₂ * a₁ = u * (a₁ * a) * u⁻¹ := by rw [hconj3, <- ha₂, <- ha₁]
      _ = x ^ 4 * (u * (a * a₁) * u⁻¹) := by rw [h01, hTu]
      _ = x ^ 4 * (a₁ * a₂) := by rw [hconj3, <- ha₁, <- ha₂]
  have h20 : a₂ * a = x ^ 4 * (a * a₂) := by
    have e1 : a * a₂ = x ^ 4 * (a₂ * a) := by
      calc a * a₂ = u * (a₂ * a₁) * u⁻¹ := by rw [hconj3, ha₀, <- ha₂]
        _ = x ^ 4 * (u * (a₁ * a₂) * u⁻¹) := by rw [h12, hTu]
        _ = x ^ 4 * (a₂ * a) := by rw [hconj3, <- ha₂, ha₀]
    rw [e1, <- mul_assoc, hp.tt, one_mul]
  obtain ⟨s, hs⟩ : ∃ s : H, s = a * a₁ * a₂ := ⟨_, rfl⟩
  have hsM : s ∈ M := hs ▸ M.mul_mem (M.mul_mem hp.aM ha₁M) ha₂M
  have hss : s * s = x ^ 4 := by
    rw [hs]
    simp only [mul_assoc, mul_mul_of_mul_eq h01, mul_mul_of_mul_eq h12, 
      mul_mul_of_mul_eq h20, mul_mul_of_mul_eq (tc a),
      mul_mul_of_mul_eq hp.tt,
      hp.aa, h11, h22, 
      one_mul, mul_one]
  have hsu : u * s * u⁻¹ = s := by
    calc u * s * u⁻¹ = a₁ * a₂ * a := by rw [hs, hconj3, hconj3, <- ha₁, <- ha₂, ha₀]
      _ = s := by
        rw [hs]
        simp only [mul_assoc, mul_mul_of_mul_eq h01, h20,
          mul_mul_of_mul_eq (tc a₁), mul_mul_of_mul_eq hp.tt,
          one_mul]
  have hsa : s * a = a * s := by
    rw [hs]
    simp only [mul_assoc, mul_mul_of_mul_eq h01, h20,
      mul_mul_of_mul_eq (tc a₁), mul_mul_of_mul_eq hp.tt,
      mul_mul_of_mul_eq hp.aa, one_mul]
  have hsa₁ : s * a₁ = a₁ * s := by
    calc s * a₁ = u * (s * a) * u⁻¹ := by rw [hconj3, hsu, <- ha₁]
      _ = a₁ * s := by rw [hsa, hconj3, hsu, <- ha₁]
  have hcl : ∀ p ∈ M, p * p = x ^ 4 -> π (u * p * u⁻¹) = π p -> π p = π s := by
    intro p hpM hpp hpu; obtain ⟨ζ', hζ', e⟩ := hp.exists_of_pi_eq hpu
    have hconj : ∀ b : H, (p * b = b * p -> p * (u * b * u⁻¹) = u * b * u⁻¹ * p) ∧
        (p * b = x ^ 4 * (b * p) -> p * (u * b * u⁻¹) = x ^ 4 * (u * b * u⁻¹ * p)) := by
      intro b
      have h1 : ζ' * p * (u * b * u⁻¹) = u * (p * b) * u⁻¹ := by
        rw [<- e]; group
      have h2 : u * b * u⁻¹ * (ζ' * p) = u * (b * p) * u⁻¹ := by
        rw [<- e]; group
      have h3 : u * b * u⁻¹ * (ζ' * p) = ζ' * (u * b * u⁻¹ * p) := by
        rw [<- mul_assoc, hp.zc hζ' (u * b * u⁻¹), mul_assoc]
      constructor
      · intro hb
        apply mul_left_cancel (a := ζ'); rw [<- mul_assoc, h1, hb, <- h2, h3]
      · intro hb
        apply mul_left_cancel (a := ζ')
        calc ζ' * (p * (u * b * u⁻¹)) = u * (p * b) * u⁻¹ := by rw [<- mul_assoc, h1]
          _ = x ^ 4 * (u * b * u⁻¹ * (ζ' * p)) := by rw [hb, hTu, h2]
          _ = ζ' * (x ^ 4 * (u * b * u⁻¹ * p)) := by
            rw [h3, <- mul_assoc, <- mul_assoc ζ', hp.zc hp.tZ ζ']
    rcases hp.comm_or hpM hp.aM with hpa | hpa
    · have hpa₁ : p * a₁ = a₁ * p := by
        rw [ha₁]; exact (hconj a).1 hpa
      have hpa₂ : p * a₂ = a₂ * p := by
        rw [ha₂]; exact (hconj a₁).1 hpa₁
      have hps : Commute p s := by
        rw [hs]; exact ((show Commute p a from hpa).mul_right hpa₁).mul_right hpa₂
      have hww : p * s * (p * s) = 1 := by
        calc p * s * (p * s) = p * (s * p) * s := by group
          _ = p * p * (s * s) := by
            rw [<- hps.eq]; group
          _ = 1 := by rw [hpp, hss, hp.tt]
      have hwa : p * s * a = a * (p * s) :=
        ((show Commute p a from hpa).mul_left (show Commute s a from hsa)).eq
      by_cases h1 : π (p * s) = 1
      · rw [map_mul] at h1
        rw [eq_inv_of_mul_eq_one_left h1, hp.pi_inv hsM]
      · exfalso
        have h2 := hcon _ (M.mul_mem hpM hsM) hww hwa h1
        obtain ⟨ζ, hζ, e1⟩ := hp.exists_of_pi_eq h2
        have hwa₁ : Commute (p * s) a₁ :=
          (show Commute p a₁ from hpa₁).mul_left (show Commute s a₁ from hsa₁)
        rw [e1] at hwa₁; apply hna; apply mul_left_cancel (a := ζ)
        rw [<- mul_assoc, <- hp.zc hζ a₁, mul_assoc, <- hwa₁.eq, mul_assoc]
    · exfalso
      have hpa₁ : p * a₁ = x ^ 4 * (a₁ * p) := by
        rw [ha₁]; exact (hconj a).2 hpa
      have hvv : p * a₁ * (p * a₁) = 1 := by
        simp only [mul_assoc, hpa₁, mul_mul_of_mul_eq hpa₁, tc a₁, mul_mul_of_mul_eq (tc p),
          mul_mul_of_mul_eq (tc a₁), hpp, h11, 
          hp.tt, mul_mul_of_mul_eq hp.tt, one_mul, mul_one]
      have hva : p * a₁ * a = a * (p * a₁) := by
        simp only [mul_assoc, mul_mul_of_mul_eq hpa, h01, 
          mul_mul_of_mul_eq (tc p), mul_mul_of_mul_eq hp.tt,
          one_mul]
      by_cases h1 : π (p * a₁) = 1
      · rw [map_mul] at h1
        have h2 : π p = π a₁ := by rw [eq_inv_of_mul_eq_one_left h1, hp.pi_inv ha₁M]
        obtain ⟨ζ, hζ, e1⟩ := hp.exists_of_pi_eq h2; have h3 := hp.mul_self_of_eq hζ e1
        rw [hpp, h11] at h3; exact hT h3
      · have h2 := hcon _ (M.mul_mem hpM ha₁M) hvv hva h1
        rw [map_mul] at h2
        have h3 : π p = π a * π a₁ := by
          calc π p = π p * π a₁ * π a₁ := by rw [mul_assoc, hp.pi_sq ha₁M, mul_one]
            _ = π a * π a₁ := by rw [h2]
        have ea₁ : π a₁ = π u * π a * (π u)⁻¹ := by rw [ha₁, map_mul, map_mul, map_inv]
        have ea₂ : π a₂ = π u * π a₁ * (π u)⁻¹ := by rw [ha₂, map_mul, map_mul, map_inv]
        have h4 : π (u * p * u⁻¹) = π a₁ * π a₂ := by
          calc π (u * p * u⁻¹) = π u * (π a * π a₁) * (π u)⁻¹ := by
                rw [map_mul, map_mul, map_inv, h3]
            _ = π u * π a * (π u)⁻¹ * (π u * π a₁ * (π u)⁻¹) := by group
            _ = π a₁ * π a₂ := by rw [<- ea₁, <- ea₂]
        rw [hpu, h3, hp.pi_comm hp.aM ha₁M] at h4
        obtain ⟨ζ, hζ, e1⟩ := hp.exists_of_pi_eq (mul_left_cancel h4).symm
        have e2 : a = ζ * a₁ := by
          calc a = u * a₂ * u⁻¹ := ha₀.symm
            _ = ζ * (u * a * u⁻¹) := by
              rw [e1, <- mul_assoc, hp.zc hζ u]; simp only [mul_assoc]
            _ = ζ * a₁ := by rw [<- ha₁]
        apply hna; have e3 : a₁ * (ζ * a₁) = ζ * a₁ * a₁ := by rw [<- mul_assoc, hp.zc hζ a₁]
        rw [e2]; exact e3
  have hfix : ∀ u' : H, u' ^ 3 = 1 -> π (u' * s * u'⁻¹) = π s := by
    intro u' hu'; refine hcl _ (hnM.conj_mem s hsM u') ?_ ?_
    · calc u' * s * u'⁻¹ * (u' * s * u'⁻¹) = u' * (s * s) * u'⁻¹ := by group
        _ = x ^ 4 := by rw [hss, tc u', mul_inv_cancel_right]
    · obtain ⟨o', ho', e⟩ : ∃ o' ∈ M, u * u' = u' * u * o' :=
        ⟨(u' * u)⁻¹ * (u * u'), (h.kerρ _).mp (by
          rw [map_mul, map_inv, map_mul, map_mul,
            h.qs.comm _ (h.rho_mem hu) _ (h.rho_mem hu'), inv_mul_cancel]), by group⟩
      have e1 : u * (u' * s * u'⁻¹) * u⁻¹ = u' * (u * (o' * s * o'⁻¹) * u⁻¹) * u'⁻¹ := by
        calc u * (u' * s * u'⁻¹) * u⁻¹ = u * u' * s * (u * u')⁻¹ := by group
          _ = u' * (u * (o' * s * o'⁻¹) * u⁻¹) * u'⁻¹ := by
            rw [e]; group
      have e2 : π (o' * s * o'⁻¹) = π s := by
        rw [map_mul, map_mul, map_inv, hp.pi_comm ho' hsM, mul_inv_cancel_right]
      have e3 : π u * π s * (π u)⁻¹ = π s := by rw [<- map_inv, <- map_mul, <- map_mul, hsu]
      calc π (u * (u' * s * u'⁻¹) * u⁻¹)
          = π u' * (π u * π (o' * s * o'⁻¹) * (π u)⁻¹) * (π u')⁻¹ := by
            rw [e1, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
        _ = π (u' * s * u'⁻¹) := by rw [e2, e3, map_mul, map_mul, map_inv]
  have hsZ := hp.zz (h.e0 s hsM hfix); rw [hss] at hsZ; exact hT hsZ
theorem ES.involution_facts [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {v : H}
  (hv : v ∈ M) (hvv : v * v = 1) (hva : v * a = a * v) (hv1 : π v ≠ 1) (hv2 : π v ≠ π a) :
  π (nx x v) = π a ∧ x ^ 2 * v = x ^ 4 * (v * x ^ 2) := by
 have hp := h.pre; have hT := hp.cfg.t_ne_one
 have tc : ∀ g : H, g * x ^ 4 = x ^ 4 * g := fun g => hp.zc hp.tZ g
 have hayay : a * x ^ 2 * (a * x ^ 2) = x ^ 4 := by
  rw [mul_assoc, <- mul_assoc (x ^ 2), <- hp.ay, mul_assoc, <- mul_assoc, hp.aa, one_mul, hp.yy]
 have hfirst : π (nx x v) = π a := by
  rcases hp.nx_of_comm_a hv hva with e | e
  ·exfalso
   rcases hp.fixed_cases hv ((hp.pi_nx_eq_one hv).mp e) with e1 | e1 | e1 | e1
   ·exact hv1 e1
   ·obtain ⟨ζ, hζ, e2⟩ := hp.exists_of_pi_eq e1
    have h3 := hp.mul_self_of_eq hζ e2; rw [hvv, hp.yy] at h3; exact hT h3.symm
   ·exact hv2 e1
   ·rw [<- map_mul] at e1
    obtain ⟨ζ, hζ, e2⟩ := hp.exists_of_pi_eq e1; have h3 := hp.mul_self_of_eq hζ e2
    rw [hvv, hayay] at h3; exact hT h3.symm
  ·exact e
 refine ⟨hfirst, ?_⟩; obtain ⟨m₁, hm₁, ham, hym, hn1⟩ := hp.exists_nx_y
 rcases hp.comm_or hp.yM hv with e | e
 swap
 ·exact e
 exfalso; have hvm := M.mul_mem hv hm₁
 have hcls : π (nx x (v * m₁)) = π (a * x ^ 2) := by
  rw [hp.pi_nx_mul hv hm₁, hfirst, hn1, map_mul]
 obtain ⟨ζ, hζ, e2⟩ := hp.exists_of_pi_eq hcls; have h3 := hp.nx_comm hvm
 rw [hp.mul_self_of_eq hζ e2, hayay, e2] at h3; unfold cm at h3
 rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul] at h3
 have h4 : a * x ^ 2 * (v * m₁) = x ^ 4 * (v * m₁ * (a * x ^ 2)) := by
  apply mul_left_cancel (a := ζ)
  calc ζ * (a * x ^ 2 * (v * m₁)) = x ^ 4 * (v * m₁) * (ζ * (a * x ^ 2)) := by
        rw [<- mul_assoc, h3]
   _ = ζ * (x ^ 4 * (v * m₁ * (a * x ^ 2))) := by
     rw [<- mul_assoc (x ^ 4 * (v * m₁)), mul_assoc (x ^ 4) (v * m₁) ζ, hp.zc hζ (v * m₁),
      <- mul_assoc (x ^ 4), hp.zc hζ (x ^ 4)]
     simp only [mul_assoc]
 have ham' : a * m₁ = x ^ 4 * (m₁ * a) := by rw [ham, <- mul_assoc, hp.tt, one_mul]
 have hav : a * v = v * a := hva.symm
 have h5 : a * x ^ 2 * (v * m₁) = v * m₁ * (a * x ^ 2) := by
  simp only [mul_assoc, mul_mul_of_mul_eq e, hym, 
   mul_mul_of_mul_eq ham', mul_mul_of_mul_eq hav, 
   mul_mul_of_mul_eq (tc a), mul_mul_of_mul_eq (tc v), 
   mul_mul_of_mul_eq hp.tt, one_mul]
 rw [h5] at h4; exact hT (mul_eq_right.mp h4.symm)
end O8e

-- ===== O8eA =====

section O8eA
variable {H K Q : Type} [Group H] [Group K] [Group Q] {x a : H} {M Z : Subgroup H} {π : H →* K}
  {ρ : H →* Q} {R : Subgroup Q}

theorem ES.centralizer_cases [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {v : H}
  (hv : v ∈ M) (hvv : v * v = 1) (hva : v * a = a * v) (hv1 : π v ≠ 1) (hv2 : π v ≠ π a)
  {m : H} (hm : m ∈ M) (hma : m * a = a * m) (hmv : m * v = v * m) :
  π m = 1 ∨ π m = π a ∨ π m = π v ∨ π m = π a * π v := by
 have hp := h.pre; obtain ⟨hnv, hyv⟩ := h.involution_facts hv hvv hva hv1 hv2
 have hyv' : ¬ x ^ 2 * v = v * x ^ 2 := fun e => hp.cfg.t_ne_one (by
  rw [e] at hyv
  have h1 : 1 * (v * x ^ 2) = x ^ 4 * (v * x ^ 2) := by
   rw [one_mul]; exact hyv
  exact (mul_right_cancel h1).symm)
 have claim : ∀ k ∈ M, k * v = v * k -> π (nx x k) = 1 -> π k = 1 ∨ π k = π a := by
  intro k hk hkv hnk; rcases hp.fixed_cases hk ((hp.pi_nx_eq_one hk).mp hnk) with e | e | e | e
  ·exact Or.inl e
  ·exfalso
   obtain ⟨ζ, hζ, rfl⟩ := hp.exists_of_pi_eq e
   have h1 : ζ * (x ^ 2 * v) = ζ * (v * x ^ 2) := by
    calc ζ * (x ^ 2 * v) = ζ * x ^ 2 * v := (mul_assoc _ _ _).symm
     _ = v * (ζ * x ^ 2) := hkv
     _ = (v * ζ) * x ^ 2 := (mul_assoc _ _ _).symm
     _ = ζ * (v * x ^ 2) := by rw [hp.zc hζ v, mul_assoc]
   exact hyv' (mul_left_cancel h1)
  ·exact Or.inr e
  ·exfalso
   rw [<- map_mul] at e; obtain ⟨ζ, hζ, rfl⟩ := hp.exists_of_pi_eq e
   have h1 : ζ * (a * (x ^ 2 * v)) = ζ * (a * (v * x ^ 2)) := by
    calc ζ * (a * (x ^ 2 * v)) = ζ * (a * x ^ 2) * v := by simp only [mul_assoc]
     _ = v * (ζ * (a * x ^ 2)) := hkv
     _ = (v * ζ) * a * x ^ 2 := by simp only [mul_assoc]
     _ = ζ * (v * a) * x ^ 2 := by rw [hp.zc hζ v, mul_assoc ζ v a]
     _ = ζ * (a * (v * x ^ 2)) := by
       rw [hva]; simp only [mul_assoc]
   exact hyv' (mul_left_cancel (mul_left_cancel h1))
 rcases hp.nx_of_comm_a hm hma with e | e
 ·rcases claim m hm hmv e with e1 | e1
  ·exact Or.inl e1
  ·exact Or.inr (Or.inl e1)
 ·have h1 : π (nx x (v * m)) = 1 := by rw [hp.pi_nx_mul hv hm, hnv, e, hp.pi_sq hp.aM]
  have h3 : (v * m) * v = v * (v * m) := by rw [mul_assoc, hmv]
  rcases claim (v * m) (M.mul_mem hv hm) h3 h1 with e1 | e1
  ·rw [map_mul] at e1
   refine Or.inr (Or.inr (Or.inl ?_)); rw [<- hp.pi_inv hv]; exact eq_inv_of_mul_eq_one_right e1
  ·rw [map_mul] at e1
   refine Or.inr (Or.inr (Or.inr ?_))
   have h4 : π m = (π v)⁻¹ * π a := by rw [<- e1, inv_mul_cancel_left]
   rw [h4, hp.pi_inv hv, hp.pi_comm hv hp.aM]
theorem ES.exists_anticomm [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {v : H}
  (hv : v ∈ M) (hvv : v * v = 1) (hva : v * a = a * v) (hv1 : π v ≠ 1) (hv2 : π v ≠ π a) :
  ∃ m ∈ M, m * a = x ^ 4 * (a * m) ∧ m * v = v * m := by
 have hp := h.pre; obtain ⟨-, hyv⟩ := h.involution_facts hv hvv hva hv1 hv2
 obtain ⟨m₁, hm₁, hm₁a, -, -⟩ := hp.exists_nx_y; rcases hp.comm_or hm₁ hv with e | e
 ·exact ⟨m₁, hm₁, hm₁a, e⟩
 ·refine ⟨m₁ * x ^ 2, M.mul_mem hm₁ hp.yM, ?_, ?_⟩
  ·calc m₁ * x ^ 2 * a = m₁ * (a * x ^ 2) := by rw [mul_assoc, <- hp.ay]
    _ = (m₁ * a) * x ^ 2 := (mul_assoc _ _ _).symm
    _ = x ^ 4 * (a * (m₁ * x ^ 2)) := by
      rw [hm₁a]; simp only [mul_assoc]
  ·calc m₁ * x ^ 2 * v = m₁ * (x ^ 2 * v) := mul_assoc _ _ _
    _ = m₁ * (x ^ 4 * (v * x ^ 2)) := by rw [hyv]
    _ = x ^ 4 * (m₁ * v) * x ^ 2 := by
      rw [<- mul_assoc m₁, hp.zc hp.tZ m₁]; simp only [mul_assoc]
    _ = x ^ 4 * (x ^ 4 * (v * m₁)) * x ^ 2 := by rw [e]
    _ = v * (m₁ * x ^ 2) := by
      rw [<- mul_assoc (x ^ 4), hp.tt, one_mul]; simp only [mul_assoc]
end O8eA

-- ===== O8eB =====

section O8eB
variable {H K Q : Type} [Group H] [Group K] [Group Q] {x a : H} {M Z : Subgroup H} {π : H →* K}
  {ρ : H →* Q} {R : Subgroup Q}

theorem ES.fG_of_mem [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {v : H}
  (hv : v ∈ M) (hvv : v * v = 1) (hva : v * a = a * v) (hv1 : π v ≠ 1) (hv2 : π v ≠ π a)
  {F : Subgroup H} (hFM : F ≤ M) (htF : x ^ 4 ∉ F) (haF : a ∈ F)
  (hvF : v ∈ F ∨ v * x ^ 4 ∈ F) :
  FG M (x ^ 4) F ∧ (∀ f ∈ F, π f = 1 ∨ π f = π a ∨ π f = π v ∨ π f = π a * π v) ∧
   ∀ m ∈ M, (π m = 1 ∨ π m = π a ∨ π m = π v ∨ π m = π a * π v) -> m ∈ F ∨ m * x ^ 4 ∈ F := by
 have hp := h.pre
 obtain ⟨v', hv'F, hπv', hcv⟩ : ∃ v' ∈ F, π v' = π v ∧ ∀ m : H, m * v' = v' * m -> m * v = v * m := by
  rcases hvF with h1 | h1
  ·exact ⟨v, h1, rfl, fun m hm => hm⟩
  ·refine ⟨v * x ^ 4, h1, by rw [map_mul, hp.pi_Z hp.tZ, mul_one], fun m hm => ?_⟩
   have e : m * v * x ^ 4 = v * m * x ^ 4 := by
    calc m * v * x ^ 4 = m * (v * x ^ 4) := mul_assoc _ _ _
     _ = v * x ^ 4 * m := hm
     _ = v * (x ^ 4 * m) := mul_assoc _ _ _
     _ = v * (m * x ^ 4) := by rw [hp.zc hp.tZ m]
     _ = v * m * x ^ 4 := (mul_assoc _ _ _).symm
   exact mul_right_cancel e
 have hFcomm : ∀ f ∈ F, ∀ f' ∈ F, f * f' = f' * f := by
  intro f hf f' hf'
  have hcF : cm f f' ∈ F := by
   unfold cm; exact F.mul_mem (F.mul_mem (F.mul_mem hf hf') (F.inv_mem hf)) (F.inv_mem hf')
  rcases (hp.mem_Z _).mp (hp.comm f (hFM hf) f' (hFM hf')) with e | e
  ·exact cm_eq_one_iff.mp e
  ·exact absurd (e ▸ hcF) htF
 have hcases : ∀ m ∈ M, m * a = a * m -> m * v' = v' * m →
   π m = 1 ∨ π m = π a ∨ π m = π v ∨ π m = π a * π v := fun m hm hma hmv =>
  h.centralizer_cases hv hvv hva hv1 hv2 hm hma (hcv m hmv)
 have hrep : ∀ m ∈ M, ∀ f₀ ∈ F, π m = π f₀ -> m ∈ F ∨ m * x ^ 4 ∈ F := by
  intro m _ f₀ hf₀ he; obtain ⟨ζ, hζ, e⟩ := hp.exists_of_pi_eq he
  rcases (hp.mem_Z ζ).mp hζ with e1 | e1
  ·left
   rw [e, e1, one_mul]; exact hf₀
  ·right
   rw [e, e1, <- hp.zc hp.tZ f₀, mul_assoc, hp.tt, mul_one]; exact hf₀
 have h3 : ∀ m ∈ M, (π m = 1 ∨ π m = π a ∨ π m = π v ∨ π m = π a * π v) →
   m ∈ F ∨ m * x ^ 4 ∈ F := by
  rintro m hm (e | e | e | e)
  ·exact hrep m hm 1 F.one_mem (by rw [e, map_one])
  ·exact hrep m hm a haF e
  ·exact hrep m hm v' hv'F (by rw [e, hπv'])
  ·exact hrep m hm (a * v') (F.mul_mem haF hv'F) (by rw [e, map_mul, hπv'])
 refine ⟨?_, fun f hf => hcases f (hFM hf) (hFcomm f hf a haF) (hFcomm f hf v' hv'F), h3⟩
 unfold FG; exact ⟨hFM, htF, fun m hm hmF => h3 m hm (hcases m hm (hmF a haF) (hmF v' hv'F))⟩
theorem ES.fG_mul_self (h : ES x a M Z π ρ R) {F : Subgroup H} (hF : FG M (x ^ 4) F) {f : H}
  (hf : f ∈ F) : f * f = 1 := by
 unfold FG at hF; rcases (h.pre.mem_Z _).mp (h.pre.sq f (hF.1 hf)) with e | e
 ·exact e
 ·exact absurd (e ▸ F.mul_mem hf hf) hF.2.1
theorem ES.fG_comm (h : ES x a M Z π ρ R) {F : Subgroup H} (hF : FG M (x ^ 4) F) {f f' : H}
  (hf : f ∈ F) (hf' : f' ∈ F) : f * f' = f' * f := by
 unfold FG at hF
 have hcF : cm f f' ∈ F := by
  unfold cm; exact F.mul_mem (F.mul_mem (F.mul_mem hf hf') (F.inv_mem hf)) (F.inv_mem hf')
 rcases (h.pre.mem_Z _).mp (h.pre.comm f (hF.1 hf) f' (hF.1 hf')) with e | e
 ·exact cm_eq_one_iff.mp e
 ·exact absurd (e ▸ hcF) hF.2.1
theorem ES.fG_mem_of_normalizes (h : ES x a M Z π ρ R) {F : Subgroup H} (hF : FG M (x ^ 4) F)
  {m : H} (hm : m ∈ M) (hmF : ∀ f ∈ F, m * f * m⁻¹ ∈ F) : m ∈ F ∨ m * x ^ 4 ∈ F := by
 have hF' := hF; unfold FG at hF'; refine hF'.2.2 m hm (fun f hf => ?_)
 have hcF : cm m f ∈ F := by
  unfold cm; exact F.mul_mem (hmF f hf) (F.inv_mem hf)
 rcases (h.pre.mem_Z _).mp (h.pre.comm m hm f (hF'.1 hf)) with e | e
 ·exact cm_eq_one_iff.mp e
 ·exact absurd (e ▸ hcF) hF'.2.1
theorem ESp.conj_Z_mul (h : ESp x a M Z π) {ζ : H} (hζ : ζ ∈ Z) (g w : H) :
  g * (ζ * w) * g⁻¹ = ζ * (g * w * g⁻¹) := by
 calc g * (ζ * w) * g⁻¹ = g * ζ * w * g⁻¹ := by group
  _ = ζ * g * w * g⁻¹ := by rw [h.zc hζ g]
  _ = ζ * (g * w * g⁻¹) := by group
theorem ESp.ay_sq (h : ESp x a M Z π) : a * x ^ 2 * (a * x ^ 2) = x ^ 4 := by
 rw [mul_assoc, <- mul_assoc (x ^ 2), <- h.ay, mul_assoc, <- mul_assoc, h.aa, one_mul, h.yy]
theorem ESp.fixed_involution [Finite H] (h : ESp x a M Z π) {e : H} (he : e ∈ M)
  (hee : e * e = 1) (hx : π x * π e * (π x)⁻¹ = π e) (h1 : π e ≠ 1) : π e = π a := by
 rcases h.fixed_cases he hx with e1 | e1 | e1 | e1
 ·exact absurd e1 h1
 ·obtain ⟨ζ, hζ, e2⟩ := h.exists_of_pi_eq e1
  rw [h.mul_self_of_eq hζ e2, h.yy] at hee; exact absurd hee h.cfg.t_ne_one
 ·exact e1
 ·rw [<- map_mul] at e1
  obtain ⟨ζ, hζ, e2⟩ := h.exists_of_pi_eq e1; rw [h.mul_self_of_eq hζ e2, h.ay_sq] at hee
  exact absurd hee h.cfg.t_ne_one
theorem ES.pi_conj_of_rho_eq (h : ES x a M Z π ρ R) {g : H} (hg : ρ g = ρ x) {e : H}
  (he : e ∈ M) : π (g * e * g⁻¹) = π x * π e * (π x)⁻¹ := by
 obtain ⟨m, hmdef⟩ : ∃ m : H, m = x⁻¹ * g := ⟨_, rfl⟩
 have hm : m ∈ M := (h.kerρ _).mp (by rw [hmdef, map_mul, map_inv, hg, inv_mul_cancel])
 have e1 : g * e * g⁻¹ = x * (m * e * m⁻¹) * x⁻¹ := by
  rw [hmdef]; group
 rw [e1]; simp only [map_mul, map_inv]; rw [h.pre.pi_comm hm he, mul_inv_cancel_right]
theorem ES.no_inverter_core [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R)
  {F : Subgroup H} (hF : FG M (x ^ 4) F) {g f₀ f₁ : H} (hg : ρ g = ρ x)
  (hgg : g * g = x ^ 4 * f₀) (hf₀ : f₀ ∈ F) (hf₀1 : f₀ ≠ 1) (hgf₀ : g * f₀ * g⁻¹ = f₀)
  (hf₁ : f₁ ∈ F) (hgf₁ : g * f₁ * g⁻¹ = f₁ * f₀) {o : H} (ho : o ∈ M)
  (hinv : o * g * o⁻¹ = g⁻¹) : False := by
 have hp := h.pre; have hF' := hF; unfold FG at hF'; have hFM := hF'.1; have htF := hF'.2.1
 have hf₀M := hFM hf₀; have hf₀sq := h.fG_mul_self hF hf₀
 have hct : ∀ w : H, w * x ^ 4 = x ^ 4 * w := fun w => hp.zc hp.tZ w
 have hf₀Z : f₀ ∉ Z := fun hz => by
  rcases (hp.mem_Z _).mp hz with e | e
  ·exact hf₀1 e
  ·exact htF (e ▸ hf₀)
 have hπf₀ : π f₀ = π a := by
  refine hp.fixed_involution hf₀M hf₀sq ?_ (fun e => hf₀Z ((hp.ker _).mp e))
  rw [<- h.pi_conj_of_rho_eq hg hf₀M, hgf₀]
 obtain ⟨ζ₀, hζ₀, e₀⟩ := hp.exists_of_pi_eq hπf₀
 have hga : g * a * g⁻¹ = a := by
  have e1 := hgf₀; rw [e₀, hp.conj_Z_mul hζ₀] at e1; exact mul_left_cancel e1
 have h0 : o⁻¹ * g⁻¹ * o = g := by
  rw [<- hinv]; group
 have h1 : o⁻¹ * g * o = g⁻¹ := by
  have e : o⁻¹ * g * o = (o⁻¹ * g⁻¹ * o)⁻¹ := by group
  rw [e, h0]
 have hgo : g * o * g⁻¹ = o * (f₀ * x ^ 4) := by
  calc g * o * g⁻¹ = o * (o⁻¹ * g * o) * g⁻¹ := by group
   _ = o * (g * g)⁻¹ := by
     rw [h1]; group
   _ = o * (f₀ * x ^ 4) := by
     rw [hgg, mul_inv_rev, hp.z_inv hp.tZ, inv_eq_of_mul_eq_one_left hf₀sq]
 have hc01 : f₀ * f₁ = f₁ * f₀ := h.fG_comm hF hf₀ hf₁
 have hgc : g * (o * f₁) * g⁻¹ = o * f₁ * x ^ 4 := by
  have e1 : f₀ * x ^ 4 * (f₁ * f₀) = f₁ * x ^ 4 := by
   calc f₀ * x ^ 4 * (f₁ * f₀) = f₀ * (x ^ 4 * f₁) * f₀ := by simp only [mul_assoc]
    _ = f₀ * (f₁ * x ^ 4) * f₀ := by rw [hct f₁]
    _ = f₀ * f₁ * (x ^ 4 * f₀) := by simp only [mul_assoc]
    _ = f₁ * f₀ * (f₀ * x ^ 4) := by rw [hc01, hct f₀]
    _ = f₁ * (f₀ * f₀) * x ^ 4 := by simp only [mul_assoc]
    _ = f₁ * x ^ 4 := by rw [hf₀sq, mul_one]
  calc g * (o * f₁) * g⁻¹ = g * o * g⁻¹ * (g * f₁ * g⁻¹) := by group
   _ = o * (f₀ * x ^ 4 * (f₁ * f₀)) := by rw [hgo, hgf₁, mul_assoc]
   _ = o * f₁ * x ^ 4 := by rw [e1, mul_assoc]
 have hcM : o * f₁ ∈ M := M.mul_mem ho (hFM hf₁)
 have hπc : π x * π (o * f₁) * (π x)⁻¹ = π (o * f₁) := by
  rw [<- h.pi_conj_of_rho_eq hg hcM, hgc, map_mul, hp.pi_Z hp.tZ, mul_one]
 have hne : ∀ w : H, g * w * g⁻¹ = w -> w * x ^ 4 ≠ w := fun w _ e =>
  hp.cfg.t_ne_one (mul_left_cancel (e.trans (mul_one w).symm))
 have hgy : g * x ^ 2 * g⁻¹ = x ^ 2 * x ^ 4 := by
  obtain ⟨ζ, hζ, e | e | e | e⟩ := hp.fixed_forms hcM hπc
  ·exfalso
   have e1 : g * (o * f₁) * g⁻¹ = o * f₁ := by rw [e, hp.zc hζ g, mul_inv_cancel_right]
   exact hne _ e1 (hgc.symm.trans e1)
  ·have e1 := hgc
   rw [e, hp.conj_Z_mul hζ, mul_assoc ζ] at e1; exact mul_left_cancel e1
  ·exfalso
   have e1 : g * (o * f₁) * g⁻¹ = o * f₁ := by rw [e, hp.conj_Z_mul hζ, hga]
   exact hne _ e1 (hgc.symm.trans e1)
  ·have e1 := hgc
   have e2 : g * (a * x ^ 2) * g⁻¹ = a * (g * x ^ 2 * g⁻¹) := by
    calc g * (a * x ^ 2) * g⁻¹ = g * a * g⁻¹ * (g * x ^ 2 * g⁻¹) := by group
     _ = a * (g * x ^ 2 * g⁻¹) := by rw [hga]
   rw [e, hp.conj_Z_mul hζ, e2, mul_assoc ζ, mul_assoc a] at e1
   exact mul_left_cancel (mul_left_cancel e1)
 have hstep : ∀ ζ ∈ Z, ∀ w τ : H, g * w * g⁻¹ = w * τ →
   ζ * w * (g * (ζ * w) * g⁻¹) = w * w * τ := by
  intro ζ hζ w τ hw; rw [hp.conj_Z_mul hζ, hw]
  calc ζ * w * (ζ * (w * τ)) = ζ * (w * ζ) * (w * τ) := by simp only [mul_assoc]
   _ = ζ * (ζ * w) * (w * τ) := by rw [hp.zc hζ w]
   _ = ζ * ζ * (w * w * τ) := by simp only [mul_assoc]
   _ = w * w * τ := by rw [hp.zz hζ, one_mul]
 have hcent : ∀ m ∈ M, g * g * m = m * (g * g) := by
  intro m hm; obtain ⟨n, hndef⟩ : ∃ n : H, n = m⁻¹ * (g * m * g⁻¹) := ⟨_, rfl⟩
  have hnM : n ∈ M := by
   rw [hndef]; refine M.mul_mem (M.inv_mem hm) ?_
   have e : g * m * g⁻¹ = x * ((x⁻¹ * g) * m * (x⁻¹ * g)⁻¹) * x⁻¹ := by group
   rw [e]; exact hp.nM.conj_mem _ (hp.nM.conj_mem m hm _) x
  have hπn : π n = π (nx x m) := by
   rw [hndef, map_mul, h.pi_conj_of_rho_eq hg hm]; unfold nx; simp only [map_mul, map_inv]
  have hfixn : π x * π n * (π x)⁻¹ = π n := by
   rw [hπn]; exact hp.nx_fixed hm
  have hprod : n * (g * n * g⁻¹) = 1 := by
   obtain ⟨ζ, hζ, e | e | e | e⟩ := hp.fixed_forms hnM hfixn
   ·have e1 := hstep ζ hζ 1 1 (by group)
    rw [mul_one, mul_one, mul_one] at e1; rw [e]; exact e1
   ·rw [e, hstep ζ hζ _ _ hgy, hp.yy, hp.tt]
   ·have e1 := hstep ζ hζ a 1 (by rw [hga, mul_one])
    rw [mul_one, hp.aa] at e1; rw [e]; exact e1
   ·have e2 : g * (a * x ^ 2) * g⁻¹ = a * x ^ 2 * x ^ 4 := by
     calc g * (a * x ^ 2) * g⁻¹ = g * a * g⁻¹ * (g * x ^ 2 * g⁻¹) := by group
      _ = a * x ^ 2 * x ^ 4 := by rw [hga, hgy, mul_assoc]
    rw [e, hstep ζ hζ _ _ e2, hp.ay_sq, hp.tt]
  apply mul_inv_eq_iff_eq_mul.mp
  have e : g * g * m * (g * g)⁻¹ =
    m * ((m⁻¹ * (g * m * g⁻¹)) * (g * (m⁻¹ * (g * m * g⁻¹)) * g⁻¹)) := by group
  rw [e, <- hndef, hprod, mul_one]
 have hz := h.mem_of_centralizes hcent; rw [hgg] at hz
 exact hf₀Z ((Z.mul_mem_cancel_left hp.tZ).mp hz)
theorem ES.no_inverter_aux [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R)
  {F : Subgroup H} (hF : FG M (x ^ 4) F) {g : H} (hg : ρ g = ρ x)
  (hgF : ∀ f ∈ F, g * f * g⁻¹ ∈ F) (hg2 : g ^ 2 ∉ F) :
  ∃ f ∈ F, ∀ o ∈ M, o * (g * f) * o⁻¹ ≠ (g * f)⁻¹ := by
 classical
 have hp := h.pre; have hF' := hF; unfold FG at hF'; have hFM := hF'.1; have htF := hF'.2.1
 have hct : ∀ w : H, w * x ^ 4 = x ^ 4 * w := fun w => hp.zc hp.tZ w
 have hggM : g * g ∈ M := (h.kerρ _).mp (by rw [map_mul, hg, h.qs.z_mul_z])
 have hggF : ∀ f ∈ F, g * g * f * (g * g)⁻¹ ∈ F := by
  intro f hf; have e : g * g * f * (g * g)⁻¹ = g * (g * f * g⁻¹) * g⁻¹ := by group
  rw [e]; exact hgF _ (hgF f hf)
 have hf₀ : g * g * x ^ 4 ∈ F := by
  rcases h.fG_mem_of_normalizes hF hggM hggF with h1 | h1
  ·exact absurd (by rw [pow_two]; exact h1) hg2
  ·exact h1
 have hgg : g * g = x ^ 4 * (g * g * x ^ 4) := by
  rw [<- hct (g * g * x ^ 4), mul_assoc, hp.tt, mul_one]
 have hgf₀ : g * (g * g * x ^ 4) * g⁻¹ = g * g * x ^ 4 := by
  calc g * (g * g * x ^ 4) * g⁻¹ = g * g * (g * x ^ 4) * g⁻¹ := by group
   _ = g * g * (x ^ 4 * g) * g⁻¹ := by rw [hct g]
   _ = g * g * x ^ 4 := by group
 have hggc : ∀ f ∈ F, g * g * f * (g * g)⁻¹ = f := by
  intro f hf; apply mul_inv_eq_iff_eq_mul.mpr; rw [hgg]
  calc x ^ 4 * (g * g * x ^ 4) * f = x ^ 4 * (g * g * x ^ 4 * f) := mul_assoc _ _ _
   _ = x ^ 4 * (f * (g * g * x ^ 4)) := by rw [h.fG_comm hF hf₀ hf]
   _ = x ^ 4 * f * (g * g * x ^ 4) := (mul_assoc _ _ _).symm
   _ = f * (x ^ 4 * (g * g * x ^ 4)) := by rw [<- hct f, mul_assoc]
 have hFa : ∀ f ∈ F, f ≠ 1 -> g * f * g⁻¹ = f -> π f = π a := by
  intro f hf hf1 hgf; refine hp.fixed_involution (hFM hf) (h.fG_mul_self hF hf) ?_ (fun e => ?_)
  ·rw [<- h.pi_conj_of_rho_eq hg (hFM hf), hgf]
  ·rcases (hp.mem_Z _).mp ((hp.ker _).mp e) with e1 | e1
   ·exact hf1 e1
   ·exact htF (e1 ▸ hf)
 obtain ⟨f₁, hf₁, hmv⟩ : ∃ f₁ ∈ F, g * f₁ * g⁻¹ ≠ f₁ := by
  by_contra hcon
  push Not at hcon
  have hyF : ∀ f ∈ F, x ^ 2 * f = f * x ^ 2 := by
   intro f hf; by_cases hf1 : f = 1
   ·rw [hf1, mul_one, one_mul]
   ·obtain ⟨ζ, hζ, e⟩ := hp.exists_of_pi_eq (hFa f hf hf1 (hcon f hf))
    rw [e, mul_assoc, hp.ay, <- mul_assoc, hp.zc hζ (x ^ 2), mul_assoc]
  rcases hF'.2.2 _ hp.yM hyF with h1 | h1
  ·have e := h.fG_mul_self hF h1
   rw [hp.yy] at e; exact hp.cfg.t_ne_one e
  ·have e := h.fG_mul_self hF h1
   rw [hp.mul_self_of_eq hp.tZ (hct (x ^ 2)), hp.yy] at e; exact hp.cfg.t_ne_one e
 have hf₁sq := h.fG_mul_self hF hf₁
 obtain ⟨f₂, hf₂def⟩ : ∃ f₂ : H, f₂ = f₁ * (g * f₁ * g⁻¹) := ⟨_, rfl⟩
 have hf₂ : f₂ ∈ F := hf₂def ▸ F.mul_mem hf₁ (hgF f₁ hf₁)
 have hgf₁ : g * f₁ * g⁻¹ = f₁ * f₂ := by
  rw [hf₂def, <- mul_assoc, hf₁sq, one_mul]
 have hf₂1 : f₂ ≠ 1 := fun e => hmv (by rw [hgf₁, e, mul_one])
 have hgf₂ : g * f₂ * g⁻¹ = f₂ := by
  have e : g * (f₁ * (g * f₁ * g⁻¹)) * g⁻¹ = g * f₁ * g⁻¹ * (g * g * f₁ * (g * g)⁻¹) := by group
  rw [hf₂def, e, hggc f₁ hf₁]; exact h.fG_comm hF (hgF f₁ hf₁) hf₁
 have hπf₂ := hFa f₂ hf₂ hf₂1 hgf₂; by_cases hf₀1 : g * g * x ^ 4 = 1
 ·
  have hgt : g * g = x ^ 4 := by rw [hgg, hf₀1, mul_one]
  refine ⟨f₁, hf₁, fun o ho hinv => ?_⟩
  have hg' : ρ (g * f₁) = ρ x := by rw [map_mul, (h.kerρ f₁).mpr (hFM hf₁), mul_one, hg]
  have hgg' : g * f₁ * (g * f₁) = x ^ 4 * f₂ := by
   calc g * f₁ * (g * f₁) = g * f₁ * g⁻¹ * (g * g) * f₁ := by group
    _ = f₁ * f₂ * x ^ 4 * f₁ := by rw [hgf₁, hgt]
    _ = f₁ * (f₂ * (x ^ 4 * f₁)) := by simp only [mul_assoc]
    _ = f₁ * (f₂ * (f₁ * x ^ 4)) := by rw [hct f₁]
    _ = f₁ * (f₂ * f₁) * x ^ 4 := by simp only [mul_assoc]
    _ = f₁ * (f₁ * f₂) * x ^ 4 := by rw [h.fG_comm hF hf₂ hf₁]
    _ = f₁ * f₁ * f₂ * x ^ 4 := by simp only [mul_assoc]
    _ = x ^ 4 * f₂ := by rw [hf₁sq, one_mul, hct f₂]
  have hg'f₂ : g * f₁ * f₂ * (g * f₁)⁻¹ = f₂ := by
   have e : g * f₁ * f₂ * (g * f₁)⁻¹ = g * (f₁ * f₂ * f₁⁻¹) * g⁻¹ := by group
   rw [e, h.fG_comm hF hf₁ hf₂, mul_inv_cancel_right, hgf₂]
  have hg'f₁ : g * f₁ * f₁ * (g * f₁)⁻¹ = f₁ * f₂ := by
   have e : g * f₁ * f₁ * (g * f₁)⁻¹ = g * f₁ * g⁻¹ := by group
   rw [e, hgf₁]
  exact h.no_inverter_core hF hg' hgg' hf₂ hf₂1 hg'f₂ hf₁ hg'f₁ ho hinv
 ·
  have hπf₀ := hFa _ hf₀ hf₀1 hgf₀
  have heq : g * g * x ^ 4 = f₂ := by
   have hz : g * g * x ^ 4 * f₂⁻¹ ∈ Z := hp.pi_eq.mp (hπf₀.trans hπf₂.symm)
   rcases (hp.mem_Z _).mp hz with e | e
   ·exact mul_inv_eq_one.mp e
   ·exact absurd (e ▸ F.mul_mem hf₀ (F.inv_mem hf₂)) htF
  refine ⟨1, F.one_mem, fun o ho hinv => ?_⟩
  rw [mul_one] at hinv
  exact h.no_inverter_core hF hg hgg hf₀ hf₀1 hgf₀ hf₁ (by rw [heq]; exact hgf₁) ho hinv
theorem ES.no_inverter [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {F : Subgroup H}
  (hF : FG M (x ^ 4) F) {g : H} (hg : ρ x * ρ g ∈ R) (hgF : ∀ f ∈ F, g * f * g⁻¹ ∈ F)
  (hg2 : g ^ 2 ∉ F) : ∃ f ∈ F, ∀ o ∈ M, o * (g * f) * o⁻¹ ≠ (g * f)⁻¹ := by
 have hp := h.pre; have hMn := hp.nM; have hF' := hF; unfold FG at hF'
 have hct : ∀ w : H, w * x ^ 4 * w⁻¹ = x ^ 4 := fun w => by
  rw [hp.zc hp.tZ w, mul_inv_cancel_right]
 obtain ⟨r, hrdef⟩ : ∃ r : Q, r = ρ x * ρ g := ⟨_, rfl⟩; have hr : r ∈ R := hrdef ▸ hg
 have hρg : ρ g = ρ x * r := by rw [hrdef, <- mul_assoc, h.qs.z_mul_z, one_mul]
 have h1 : r⁻¹ * ρ x = ρ x * r := by rw [<- h.qs.inv r hr, inv_mul_cancel_right]
 have h3 : r * r * r = 1 := by
  have e := h.qs.exp r hr; rwa [pow_succ, pow_two] at e
 obtain ⟨c, hc⟩ := h.surj r
 have hg' : ρ (c⁻¹ * g * c) = ρ x := by
  rw [map_mul, map_mul, map_inv, hc, hρg]
  calc r⁻¹ * (ρ x * r) * r = r⁻¹ * ρ x * r * r := by simp only [mul_assoc]
   _ = ρ x * (r * r * r) := by
     rw [h1]; simp only [mul_assoc]
   _ = ρ x := by rw [h3, mul_one]
 obtain ⟨F', hFmem⟩ : ∃ F' : Subgroup H, ∀ f : H, f ∈ F' ↔ c * f * c⁻¹ ∈ F :=
  ⟨F.comap (MulAut.conj c).toMonoidHom, fun f => Iff.rfl⟩
 have hFG' : FG M (x ^ 4) F' := by
  unfold FG
  refine ⟨fun f hf => ?_, fun ht => hF'.2.1 (by
   have h2 := (hFmem _).mp ht
   rwa [hct c] at h2), fun m hm hmF => ?_⟩
  ·have e : f = c⁻¹ * (c * f * c⁻¹) * c⁻¹⁻¹ := by group
   rw [e]; exact hMn.conj_mem _ (hF'.1 ((hFmem f).mp hf)) c⁻¹
  ·have hcm : ∀ f ∈ F, c * m * c⁻¹ * f = f * (c * m * c⁻¹) := by
    intro f hf; have e : c * (c⁻¹ * f * c) * c⁻¹ = f := by group
    have hf' : c⁻¹ * f * c ∈ F' := (hFmem _).mpr (by rw [e]; exact hf)
    have h2 := (Commute.conj_iff c).mpr (show Commute m (c⁻¹ * f * c) from hmF _ hf')
    rw [e] at h2; exact h2.eq
   rcases hF'.2.2 _ (hMn.conj_mem m hm c) hcm with h2 | h2
   ·exact Or.inl ((hFmem m).mpr h2)
   ·refine Or.inr ((hFmem _).mpr ?_)
    have e : c * (m * x ^ 4) * c⁻¹ = c * m * c⁻¹ * (c * x ^ 4 * c⁻¹) := by group
    rw [e, hct c]; exact h2
 have hgF' : ∀ f ∈ F', c⁻¹ * g * c * f * (c⁻¹ * g * c)⁻¹ ∈ F' := by
  intro f hf; refine (hFmem _).mpr ?_
  have e : c * (c⁻¹ * g * c * f * (c⁻¹ * g * c)⁻¹) * c⁻¹ = g * (c * f * c⁻¹) * g⁻¹ := by group
  rw [e]; exact hgF _ ((hFmem f).mp hf)
 have hg2' : (c⁻¹ * g * c) ^ 2 ∉ F' := by
  intro h2; apply hg2; have h4 := (hFmem _).mp h2
  have e : c * (c⁻¹ * g * c) ^ 2 * c⁻¹ = g ^ 2 := by
   rw [pow_two, pow_two]; group
  rwa [e] at h4
 obtain ⟨f', hf', hno⟩ := h.no_inverter_aux hFG' hg' hgF' hg2'
 refine ⟨c * f' * c⁻¹, (hFmem f').mp hf', fun o ho hinv => ?_⟩
 refine hno (c⁻¹ * o * c) ?_ ?_
 ·have e : c⁻¹ * o * c = c⁻¹ * o * c⁻¹⁻¹ := by group
  rw [e]; exact hMn.conj_mem o ho c⁻¹
 ·have e : c⁻¹ * o * c * (c⁻¹ * g * c * f') * (c⁻¹ * o * c)⁻¹ =
    c⁻¹ * (o * (g * (c * f' * c⁻¹)) * o⁻¹) * c := by group
  have e' : (c⁻¹ * g * c * f')⁻¹ = c⁻¹ * (g * (c * f' * c⁻¹))⁻¹ * c := by group
  rw [e, e', hinv]
end O8eB

-- ===== O8eC =====

section O8eC
variable {H K Q : Type} [Group H] [Group K] [Group Q] {x a : H} {M Z : Subgroup H} {π : H →* K}
  {ρ : H →* Q} {R : Subgroup Q}

theorem ES.false_of_centralizer [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R)
  (hd : Dbl H (x ^ 4)) (hA : ∀ q : Q, q * ρ x = ρ x * q -> q = 1 ∨ q = ρ x) : False := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have hp := h.pre; have hqs := h.qs
 obtain ⟨v, hv, hvv, hva, hv1, hv2⟩ := h.exists_involution
 have hM2 : IsPGroup 2 M := h.core ▸ normalPCore_isPGroup 2
 obtain ⟨F, g, hFM, htF, haF, hvF, ⟨k, hk⟩, hgF, hg2⟩ := hd M hp.nM hM2 (hp.ZM hp.tZ) a v hp.aM hv
  hp.cfg.sq (by rw [pow_two]; exact hvv) hva.symm hp.cfg.a_ne_t
 obtain ⟨hFG, -, -⟩ := h.fG_of_mem hv hvv hva hv1 hv2 hFM htF haF hvF
 have hgM : g ∉ M := by
  intro hg; apply hg2; rcases h.fG_mem_of_normalizes hFG hg hgF with h1 | h1
  ·rw [pow_two, h.fG_mul_self hFG h1]
   exact F.one_mem
  ·have e : g * g = (g * x ^ 4) * (g * x ^ 4) := by
    calc g * g = g * g * (x ^ 4 * x ^ 4) := by rw [hp.tt, mul_one]
     _ = g * (g * x ^ 4) * x ^ 4 := by simp only [mul_assoc]
     _ = g * (x ^ 4 * g) * x ^ 4 := by rw [hp.zc hp.tZ g]
     _ = (g * x ^ 4) * (g * x ^ 4) := by simp only [mul_assoc]
   rw [pow_two, e, h.fG_mul_self hFG h1]; exact F.one_mem
 have hρg2 : ρ g * ρ g = 1 := h.rho_sq hk; obtain ⟨r, hr, hrc⟩ := h.exists_conj_comm hρg2
 have hrg : r * ρ g * r⁻¹ = ρ x := by
  rcases hA _ hrc with e | e
  ·exfalso
   apply hgM; apply (h.kerρ g).mp
   calc ρ g = r⁻¹ * (r * ρ g * r⁻¹) * r := by group
    _ = 1 := by rw [e]; group
  ·exact e
 have hg' : ρ x * ρ g ∈ R := by
  have e1 : ρ x * ρ g = (ρ x * r⁻¹ * (ρ x)⁻¹) * r := by
   rw [hqs.z_inv]
   calc ρ x * ρ g = ρ x * (r⁻¹ * (r * ρ g * r⁻¹) * r) := by group
    _ = ρ x * r⁻¹ * ρ x * r := by rw [hrg]; simp only [mul_assoc]
  rw [e1, hqs.inv r⁻¹ (R.inv_mem hr), inv_inv]; exact R.mul_mem hr hr
 obtain ⟨f, hfF, hno⟩ := h.no_inverter hFG hg' hgF hg2
 obtain ⟨h', hh'⟩ := isConj_iff.mp (isConj_inv_of_rational hp.cfg.gc.rat (g * f))
 have hρf : ρ f = 1 := (h.kerρ f).mpr (hFM hfF)
 have hρ : ρ h' * ρ g = ρ g * ρ h' := by
  have h1 := congrArg ρ hh'; simp only [map_mul, map_inv, hρf, mul_one] at h1
  rw [inv_eq_of_mul_eq_one_left hρg2] at h1; exact mul_inv_eq_iff_eq_mul.mp h1
 have hq : (r * ρ h' * r⁻¹) * ρ x = ρ x * (r * ρ h' * r⁻¹) := by
  rw [<- hrg]
  calc (r * ρ h' * r⁻¹) * (r * ρ g * r⁻¹) = r * (ρ h' * ρ g) * r⁻¹ := by group
   _ = r * (ρ g * ρ h') * r⁻¹ := by rw [hρ]
   _ = (r * ρ g * r⁻¹) * (r * ρ h' * r⁻¹) := by group
 rcases hA _ hq with e3 | e3
 ·have e4 : ρ h' = 1 := by
   calc ρ h' = r⁻¹ * (r * ρ h' * r⁻¹) * r := by group
    _ = 1 := by rw [e3]; group
  exact hno h' ((h.kerρ h').mp e4) hh'
 ·have e4 : ρ h' = ρ g := by
   calc ρ h' = r⁻¹ * (r * ρ h' * r⁻¹) * r := by group
    _ = r⁻¹ * (r * ρ g * r⁻¹) * r := by rw [e3, hrg]
    _ = ρ g := by group
  refine hno ((g * f)⁻¹ * h') ((h.kerρ _).mp ?_) ?_
  ·rw [map_mul, map_inv, map_mul, hρf, mul_one, e4, inv_mul_cancel]
  ·calc (g * f)⁻¹ * h' * (g * f) * ((g * f)⁻¹ * h')⁻¹ =
     (g * f)⁻¹ * (h' * (g * f) * h'⁻¹) * (g * f) := by group
    _ = (g * f)⁻¹ := by rw [hh']; group
end O8eC

-- ===== O8e2a =====

section O8e2a
variable {H K Q : Type} [Group H] [Group K] [Group Q] {x a : H} {M Z : Subgroup H} {π : H →* K}
  {ρ : H →* Q} {R : Subgroup Q}

theorem ES.sw_pi_conj (h : ES x a M Z π ρ R) {g g' m : H} (hg : ρ g = ρ g') (hm : m ∈ M) :
  π g * π m * (π g)⁻¹ = π g' * π m * (π g')⁻¹ := by
 have hn : g⁻¹ * g' ∈ M := (h.kerρ _).mp (by rw [map_mul, map_inv, hg, inv_mul_cancel])
 obtain ⟨n, hnM, rfl⟩ : ∃ n ∈ M, g' = g * n := ⟨g⁻¹ * g', hn, (mul_inv_cancel_left g g').symm⟩
 have h1 := h.pre.pi_comm hnM hm; rw [map_mul]
 calc π g * π m * (π g)⁻¹ = π g * (π m * π n * (π n)⁻¹) * (π g)⁻¹ := by group
  _ = π g * (π n * π m * (π n)⁻¹) * (π g)⁻¹ := by rw [h1]
  _ = π g * π n * π m * (π g * π n)⁻¹ := by group
theorem ES.sw_conj_t_mul (h : ES x a M Z π ρ R) (g k : H) :
  g * (x ^ 4 * k) * g⁻¹ = x ^ 4 * (g * k * g⁻¹) := by
 rw [<- mul_assoc, h.pre.zc h.pre.tZ g]; simp only [mul_assoc]
theorem ES.sw_eq_one_of_comm (h : ES x a M Z π ρ R) {r : Q} (hr : r ∈ R)
  (hc : r * ρ x = ρ x * r) : r = 1 := by
 apply eq_one_of_eq_inv_of_pow_three (h.qs.exp r hr)
 rw [<- h.qs.inv r hr, <- hc, mul_inv_cancel_right]
theorem ES.sw_sq_of_comm (h : ES x a M Z π ρ R) {q : Q} (hc : q * ρ x = ρ x * q) :
  q * q = 1 := by
 have h1 := h.qs.sq q; rw [pow_two] at h1
 exact h.sw_eq_one_of_comm h1 (by rw [mul_assoc, hc, <- mul_assoc, hc, mul_assoc])
theorem ES.sw_inv_of_mem (h : ES x a M Z π ρ R) {s r : Q} (hs : ρ x * s ∈ R) (hr : r ∈ R) :
  s * r * s⁻¹ = r⁻¹ := by
 have h1 := h.qs.comm _ hs r hr; have h2 := h.qs.inv r hr; rw [h.qs.z_inv] at h2
 calc s * r * s⁻¹ = (ρ x)⁻¹ * ((ρ x * s) * r * (ρ x * s)⁻¹) * ρ x := by group
  _ = (ρ x)⁻¹ * r * ρ x := by rw [h1, mul_inv_cancel_right]
  _ = r⁻¹ := by rw [h.qs.z_inv, h2]
theorem ES.sw_sq_of_mem (h : ES x a M Z π ρ R) {s : Q} (hs : ρ x * s ∈ R) : s * s = 1 := by
 have h1 := h.sw_inv_of_mem hs hs
 rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_inv_rev, h.qs.z_inv] at h1
 exact mul_eq_one_iff_eq_inv.mpr (mul_right_cancel h1)
theorem ES.sw_classes [Finite H] (h : ES x a M Z π ρ R) {c : H}
  (hc : ρ c * ρ x = ρ x * ρ c) (h1 : ρ c ≠ 1) (hz : ρ c ≠ ρ x) :
  π c * π a * (π c)⁻¹ = π a ∧ π c * π (x ^ 2) * (π c)⁻¹ = π a * π (x ^ 2) := by
 obtain ⟨ha, hy⟩ := h.conj_classes hc; rw [map_mul, map_mul, map_inv] at ha; refine ⟨ha, ?_⟩
 rcases hy with hy | hy
 ·rcases h.rho_eq_of_fix hc hy with e | e
  ·exact absurd e h1
  ·exact absurd e hz
 ·rw [map_mul, map_mul, map_inv] at hy
  exact hy
theorem ES.sw_cent [Finite H] (h : ES x a M Z π ρ R) {γ : Q} (hγ : γ * ρ x = ρ x * γ)
  (h1 : γ ≠ 1) (hz : γ ≠ ρ x) {q : Q} (hq : q * ρ x = ρ x * q) :
  q = 1 ∨ q = ρ x ∨ q = γ ∨ q = ρ x * γ := by
 by_cases e1 : q = 1
 ·exact Or.inl e1
 by_cases e2 : q = ρ x
 ·exact Or.inr (Or.inl e2)
 right; right; obtain ⟨c, rfl⟩ := h.surj γ; obtain ⟨c', rfl⟩ := h.surj q
 have hci : ρ c⁻¹ * ρ x = ρ x * ρ c⁻¹ := by
  rw [map_inv]; exact (Commute.inv_left (show Commute (ρ c) (ρ x) from hγ)).eq
 have hci1 : ρ c⁻¹ ≠ 1 := by
  rw [map_inv]; exact inv_ne_one.mpr h1
 have hciz : ρ c⁻¹ ≠ ρ x := by
  rw [map_inv]; intro e; apply hz; rw [<- h.qs.z_inv, <- e, inv_inv]
 obtain ⟨ha', hy'⟩ := h.sw_classes hci hci1 hciz; obtain ⟨-, hy⟩ := h.sw_classes hq e1 e2
 rw [map_inv, inv_inv] at ha' hy'
 have hfix : π ((c⁻¹ * c') * x ^ 2 * (c⁻¹ * c')⁻¹) = π (x ^ 2) := by
  rw [map_mul, map_mul, map_inv, map_mul, map_inv]
  calc (π c)⁻¹ * π c' * π (x ^ 2) * ((π c)⁻¹ * π c')⁻¹
    = (π c)⁻¹ * (π c' * π (x ^ 2) * (π c')⁻¹) * π c := by group
   _ = ((π c)⁻¹ * π a * π c) * ((π c)⁻¹ * π (x ^ 2) * π c) := by
     rw [hy]; group
   _ = π a * (π a * π (x ^ 2)) := by rw [ha', hy']
   _ = π (x ^ 2) := by rw [<- mul_assoc, h.pre.pi_sq h.pre.aM, one_mul]
 have hcomm : ρ (c⁻¹ * c') * ρ x = ρ x * ρ (c⁻¹ * c') := by
  rw [map_mul, mul_assoc, hq, <- mul_assoc, hci, mul_assoc]
 rcases h.rho_eq_of_fix hcomm hfix with e | e
 ·left
  rw [map_mul, map_inv, inv_mul_eq_one] at e; exact e.symm
 ·right
  rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul] at e; rw [e, hγ]
theorem ES.sw_exists_fixed (h : ES x a M Z π ρ R) {γ : Q} (hγ : γ * ρ x = ρ x * γ)
  (hz : γ ≠ ρ x) : ∃ r ∈ R, r ≠ 1 ∧ γ * r = r * γ := by
 by_contra hcon
 push Not at hcon
 have hγγ := h.sw_sq_of_comm hγ; have hγi : γ⁻¹ = γ := inv_eq_of_mul_eq_one_left hγγ
 have hinv : ∀ r ∈ R, γ * r * γ⁻¹ = r⁻¹ := by
  intro s hs; by_contra hne; have hsγ : γ * s * γ⁻¹ ∈ R := h.qs.normal.conj_mem s hs γ
  refine hcon (s * (γ * s * γ⁻¹)) (R.mul_mem hs hsγ) ?_ ?_
  ·intro e
   exact hne (eq_inv_of_mul_eq_one_right e)
  ·rw [hγi] at hsγ ⊢
   have hc := h.qs.comm _ hs _ hsγ
   calc γ * (s * (γ * s * γ)) = γ * ((γ * s * γ) * s) := by rw [hc]
    _ = (γ * γ) * s * γ * s := by simp only [mul_assoc]
    _ = s * γ * s := by rw [hγγ, one_mul]
    _ = s * γ * s * (γ * γ) := by rw [hγγ, mul_one]
    _ = s * (γ * s * γ) * γ := by simp only [mul_assoc]
 have h2 := h.qs.mul_mem_of_inverts hinv
 have h3 := h.sw_eq_one_of_comm h2 (by rw [hγ, mul_assoc, <- hγ, <- mul_assoc])
 exact hz (by rw [<- h.qs.z_inv]; exact eq_inv_of_mul_eq_one_left h3)
theorem ES.sw_lemmaV [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {c u : H}
  (hc : ρ c * ρ x = ρ x * ρ c) (hc1 : ρ c ≠ 1) (hcz : ρ c ≠ ρ x) (hu3 : u ^ 3 = 1)
  (hu1 : ρ u ≠ 1) (huc : ρ c * ρ u = ρ u * ρ c) {m : H} (hm : m ∈ M)
  (hfix : π u * π m * (π u)⁻¹ = π m) : m ∈ Z := by
 by_contra hmZ; have hmne : π m ≠ 1 := fun e => hmZ ((h.pre.ker m).mp e)
 obtain ⟨hca, hcy⟩ := h.sw_classes hc hc1 hcz; have huR := h.rho_mem hu3
 have hux : ∀ k ∈ M, π u * π k * (π u)⁻¹ = π k →
   π u * (π x * π k * (π x)⁻¹) * (π u)⁻¹ = π x * π k * (π x)⁻¹ := by
  intro k hk hf
  have hρ : ρ (u * x) = ρ (x * u⁻¹) := by
   rw [map_mul, map_mul, map_inv]; have h1 := h.qs.inv _ (R.inv_mem huR); rw [inv_inv] at h1
   exact (mul_inv_eq_iff_eq_mul.mp h1).symm
  have e1 := h.sw_pi_conj hρ hk; rw [map_mul, map_mul, map_inv] at e1
  have hf' : (π u)⁻¹ * π k * π u = π k := by
   calc (π u)⁻¹ * π k * π u = (π u)⁻¹ * (π u * π k * (π u)⁻¹) * π u := by rw [hf]
    _ = π k := by group
  calc π u * (π x * π k * (π x)⁻¹) * (π u)⁻¹ = π u * π x * π k * (π u * π x)⁻¹ := by group
   _ = π x * (π u)⁻¹ * π k * (π x * (π u)⁻¹)⁻¹ := e1
   _ = π x * ((π u)⁻¹ * π k * π u) * (π x)⁻¹ := by group
   _ = π x * π k * (π x)⁻¹ := by rw [hf']
 have hucc : ∀ k ∈ M, π u * π k * (π u)⁻¹ = π k →
   π u * (π c * π k * (π c)⁻¹) * (π u)⁻¹ = π c * π k * (π c)⁻¹ := by
  intro k hk hf; have hρ : ρ (u * c) = ρ (c * u) := by rw [map_mul, map_mul, huc]
  have e1 := h.sw_pi_conj hρ hk; rw [map_mul, map_mul] at e1
  calc π u * (π c * π k * (π c)⁻¹) * (π u)⁻¹ = π u * π c * π k * (π u * π c)⁻¹ := by group
   _ = π c * π u * π k * (π c * π u)⁻¹ := e1
   _ = π c * (π u * π k * (π u)⁻¹) * (π c)⁻¹ := by group
   _ = π c * π k * (π c)⁻¹ := by rw [hf]
 obtain ⟨e, heM, hefix, hene, hex⟩ : ∃ e ∈ M, π u * π e * (π u)⁻¹ = π e ∧ π e ≠ 1 ∧
   π x * π e * (π x)⁻¹ = π e := by
  by_cases hn : π (nx x m) = 1
  ·exact ⟨m, hm, hfix, hmne, (h.pre.pi_nx_eq_one hm).mp hn⟩
  ·refine ⟨nx x m, h.pre.nx_mem hm, ?_, hn, h.pre.nx_fixed hm⟩
   rw [h.pre.pi_nx hm]
   calc π u * (π m * (π x * π m * (π x)⁻¹)) * (π u)⁻¹
     = (π u * π m * (π u)⁻¹) * (π u * (π x * π m * (π x)⁻¹) * (π u)⁻¹) := by group
    _ = π m * (π x * π m * (π x)⁻¹) := by rw [hfix, hux m hm hfix]
 have hsplit : ∀ p q : K, π u * (p * q) * (π u)⁻¹ = p * q -> π u * q * (π u)⁻¹ = q →
   π u * p * (π u)⁻¹ = p := by
  intro p q h1 h2
  calc π u * p * (π u)⁻¹ = (π u * (p * q) * (π u)⁻¹) * (π u * q * (π u)⁻¹)⁻¹ := by group
   _ = p := by rw [h1, h2, mul_inv_cancel_right]
 have hA : π u * π a * (π u)⁻¹ = π a := by
  rcases h.pre.fixed_cases heM hex with e1 | e1 | e1 | e1
  ·exact absurd e1 hene
  ·have h2 := hucc e heM hefix
   rw [e1, hcy] at h2; rw [e1] at hefix; exact hsplit _ _ h2 hefix
  ·rw [e1] at hefix
   exact hefix
  ·have h2 := hucc e heM hefix
   have h3 : π c * (π a * π (x ^ 2)) * (π c)⁻¹ = π (x ^ 2) := by
    calc π c * (π a * π (x ^ 2)) * (π c)⁻¹
      = (π c * π a * (π c)⁻¹) * (π c * π (x ^ 2) * (π c)⁻¹) := by group
     _ = π (x ^ 2) := by rw [hca, hcy, <- mul_assoc, h.pre.pi_sq h.pre.aM, one_mul]
   rw [e1, h3] at h2; rw [e1] at hefix; exact hsplit _ _ hefix h2
 have hZ : u * a * u⁻¹ * a⁻¹ ∈ Z := (h.pre.ker _).mp (by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, hA, mul_inv_cancel])
 have hua : u * a = a * u := by
  rcases (h.pre.mem_Z _).mp hZ with e1 | e1
  ·exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e1)
  ·exfalso
   have e2 : u * a * u⁻¹ = x ^ 4 * a := mul_inv_eq_iff_eq_mul.mp e1
   have e3 : u ^ 3 * a * (u ^ 3)⁻¹ = x ^ 4 * a := by
    calc u ^ 3 * a * (u ^ 3)⁻¹ = u * (u * (u * a * u⁻¹) * u⁻¹) * u⁻¹ := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_inv_rev]
     _ = u * (u * (x ^ 4 * a) * u⁻¹) * u⁻¹ := by rw [e2]
     _ = u * (x ^ 4 * (u * a * u⁻¹)) * u⁻¹ := by rw [h.sw_conj_t_mul]
     _ = u * (x ^ 4 * (x ^ 4 * a)) * u⁻¹ := by rw [e2]
     _ = u * a * u⁻¹ := by rw [<- mul_assoc (x ^ 4), h.pre.tt, one_mul]
     _ = x ^ 4 * a := e2
   rw [hu3, one_mul, inv_one, mul_one] at e3
   exact h.pre.cfg.t_ne_one (mul_right_cancel (e3.symm.trans (one_mul a).symm))
 exact hu1 (by rw [h.eq_one_of_comm_a hu3 hua, map_one])
theorem ES.sw_conj_z_mul (h : ES x a M Z π ρ R) {ζ : H} (hζ : ζ ∈ Z) (g k : H) :
  g * (ζ * k) * g⁻¹ = ζ * (g * k * g⁻¹) := by
 rw [<- mul_assoc, h.pre.zc hζ g]; simp only [mul_assoc]
theorem ES.sw_exists_v [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {c : H}
  (hc : ρ c * ρ x = ρ x * ρ c) (hc1 : ρ c ≠ 1) (hcz : ρ c ≠ ρ x) :
  ∃ v ∈ M, v * v = 1 ∧ v * a = a * v ∧ π v ≠ 1 ∧ π v ≠ π a ∧ π c * π v * (π c)⁻¹ = π v ∧
   ∀ m ∈ M, π c * π m * (π c)⁻¹ = π m →
    π m = 1 ∨ π m = π a ∨ π m = π v ∨ π m = π a * π v := by
 obtain ⟨hca, hcy⟩ := h.sw_classes hc hc1 hcz; have hcc : ρ c * ρ c = 1 := h.sw_sq_of_comm hc
 have hC2 : ∀ k ∈ M, π c * (π c * π k * (π c)⁻¹) * (π c)⁻¹ = π k := by
  intro k hk; have e := h.sw_pi_conj (g := c * c) (g' := 1) (by rw [map_mul, hcc, map_one]) hk
  rw [map_mul, map_one, one_mul, inv_one, mul_one] at e
  calc π c * (π c * π k * (π c)⁻¹) * (π c)⁻¹ = π c * π c * π k * (π c * π c)⁻¹ := by group
   _ = π k := e
 have hCX : ∀ k ∈ M, π c * (π x * π k * (π x)⁻¹) * (π c)⁻¹ =
   π x * (π c * π k * (π c)⁻¹) * (π x)⁻¹ := by
  intro k hk; have e := h.sw_pi_conj (g := c * x) (g' := x * c) (by rw [map_mul, map_mul, hc]) hk
  rw [map_mul, map_mul] at e
  calc π c * (π x * π k * (π x)⁻¹) * (π c)⁻¹ = π c * π x * π k * (π c * π x)⁻¹ := by group
   _ = π x * π c * π k * (π x * π c)⁻¹ := e
   _ = π x * (π c * π k * (π c)⁻¹) * (π x)⁻¹ := by group
 have hcay : π c * (π a * π (x ^ 2)) * (π c)⁻¹ = π (x ^ 2) := by
  calc π c * (π a * π (x ^ 2)) * (π c)⁻¹
    = (π c * π a * (π c)⁻¹) * (π c * π (x ^ 2) * (π c)⁻¹) := by group
   _ = π (x ^ 2) := by rw [hca, hcy, <- mul_assoc, h.pre.pi_sq h.pre.aM, one_mul]
 have hXC : ∀ k ∈ M, π x * π k * (π x)⁻¹ = π k -> π c * π k * (π c)⁻¹ = π k →
   π k = 1 ∨ π k = π a := by
  intro k hk hx hck; rcases h.pre.fixed_cases hk hx with e | e | e | e
  ·exact Or.inl e
  ·exfalso
   rw [e, hcy] at hck; exact h.pre.pi_a_ne (mul_right_cancel (hck.trans (one_mul _).symm))
  ·exact Or.inr e
  ·exfalso
   rw [e, hcay] at hck; exact h.pre.pi_a_ne (mul_right_cancel ((one_mul _).trans hck)).symm
 have hfixgen : ∀ v₁ ∈ M, π (nx x v₁) = π a -> π c * π v₁ * (π c)⁻¹ = π v₁ →
   ∀ m ∈ M, π c * π m * (π c)⁻¹ = π m →
    π m = 1 ∨ π m = π a ∨ π m = π v₁ ∨ π m = π a * π v₁ := by
  intro v₁ hv₁ hn₁ hcv₁ m hm hcm
  have hnc : π c * π (nx x m) * (π c)⁻¹ = π (nx x m) := by
   rw [h.pre.pi_nx hm]
   calc π c * (π m * (π x * π m * (π x)⁻¹)) * (π c)⁻¹
     = (π c * π m * (π c)⁻¹) * (π c * (π x * π m * (π x)⁻¹) * (π c)⁻¹) := by group
    _ = π m * (π x * π m * (π x)⁻¹) := by rw [hCX m hm, hcm]
  rcases hXC _ (h.pre.nx_mem hm) (h.pre.nx_fixed hm) hnc with e | e
  ·rcases hXC m hm ((h.pre.pi_nx_eq_one hm).mp e) hcm with e' | e'
   ·exact Or.inl e'
   ·exact Or.inr (Or.inl e')
  ·have hW' := h.pre.fixed_of_nx_eq hm hv₁ (e.trans hn₁.symm)
   have hC' : π c * π (v₁⁻¹ * m) * (π c)⁻¹ = π (v₁⁻¹ * m) := by
    rw [map_mul, map_inv]
    calc π c * ((π v₁)⁻¹ * π m) * (π c)⁻¹
      = (π c * π v₁ * (π c)⁻¹)⁻¹ * (π c * π m * (π c)⁻¹) := by group
     _ = (π v₁)⁻¹ * π m := by rw [hcv₁, hcm]
   rcases hXC _ (M.mul_mem (M.inv_mem hv₁) hm) hW' hC' with e' | e'
   ·right
    right; left; rw [map_mul, map_inv, inv_mul_eq_one] at e'; exact e'.symm
   ·right
    right; right; rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul] at e'
    rw [e', h.pre.pi_comm hv₁ h.pre.aM]
 obtain ⟨v, hv, hvv, hva, hv1, hv2⟩ := h.exists_involution
 obtain ⟨hnv, hyv⟩ := h.involution_facts hv hvv hva hv1 hv2
 have hv₂M : c * v * c⁻¹ ∈ M := h.pre.nM.conj_mem v hv c
 have hv₂v₂ : (c * v * c⁻¹) * (c * v * c⁻¹) = 1 := by
  rw [conj_mul, hvv, mul_one, mul_inv_cancel]
 have hv₂a : (c * v * c⁻¹) * a = a * (c * v * c⁻¹) := by
  obtain ⟨ζ, hζ, e⟩ := h.pre.exists_of_pi_eq (g := c * a * c⁻¹) (k := a)
   (by rw [map_mul, map_mul, map_inv, hca])
  have h1 : (c * v * c⁻¹) * (c * a * c⁻¹) = (c * a * c⁻¹) * (c * v * c⁻¹) := by
   rw [conj_mul, conj_mul, hva]
  rw [e] at h1
  have h2 : ζ * ((c * v * c⁻¹) * a) = ζ * (a * (c * v * c⁻¹)) := by
   calc ζ * ((c * v * c⁻¹) * a) = ζ * (c * v * c⁻¹) * a := (mul_assoc _ _ _).symm
    _ = (c * v * c⁻¹) * ζ * a := by rw [h.pre.zc hζ (c * v * c⁻¹)]
    _ = (c * v * c⁻¹) * (ζ * a) := mul_assoc _ _ _
    _ = ζ * a * (c * v * c⁻¹) := h1
    _ = ζ * (a * (c * v * c⁻¹)) := mul_assoc _ _ _
  exact mul_left_cancel h2
 have hv₂1 : π (c * v * c⁻¹) ≠ 1 := by
  rw [map_mul, map_mul, map_inv]; intro e; exact hv1 (conj_eq_one_iff.mp e)
 have hv₂2 : π (c * v * c⁻¹) ≠ π a := by
  rw [map_mul, map_mul, map_inv]; intro e; rw [<- hca] at e
  exact hv2 (mul_left_cancel (mul_right_cancel e))
 obtain ⟨hnv₂, -⟩ := h.involution_facts hv₂M hv₂v₂ hv₂a hv₂1 hv₂2
 have hW := h.pre.fixed_of_nx_eq hv₂M hv (hnv₂.trans hnv.symm)
 have hWM : v⁻¹ * (c * v * c⁻¹) ∈ M := M.mul_mem (M.inv_mem hv) hv₂M
 have hWeq : π (v⁻¹ * (c * v * c⁻¹)) = π v * (π c * π v * (π c)⁻¹) := by
  rw [map_mul, map_inv, h.pre.pi_inv hv, map_mul, map_mul, map_inv]
 have hCW : π c * π (v⁻¹ * (c * v * c⁻¹)) * (π c)⁻¹ = π (v⁻¹ * (c * v * c⁻¹)) := by
  rw [hWeq]; have hcomm := h.pre.pi_comm hv hv₂M; rw [map_mul, map_mul, map_inv] at hcomm
  calc π c * (π v * (π c * π v * (π c)⁻¹)) * (π c)⁻¹
    = (π c * π v * (π c)⁻¹) * (π c * (π c * π v * (π c)⁻¹) * (π c)⁻¹) := by group
   _ = (π c * π v * (π c)⁻¹) * π v := by rw [hC2 v hv]
   _ = π v * (π c * π v * (π c)⁻¹) := hcomm.symm
 rcases hXC _ hWM hW hCW with e | e
 ·rw [hWeq] at e
  have hcv : π c * π v * (π c)⁻¹ = π v :=
   (eq_inv_of_mul_eq_one_right e).trans (h.pre.pi_inv hv)
  exact ⟨v, hv, hvv, hva, hv1, hv2, hcv, hfixgen v hv hnv hcv⟩
 ·rw [hWeq] at e
  have hcv : π c * π v * (π c)⁻¹ = π v * π a := by
   calc π c * π v * (π c)⁻¹ = (π v)⁻¹ * (π v * (π c * π v * (π c)⁻¹)) := by group
    _ = π v * π a := by rw [e, h.pre.pi_inv hv]
  have hvfix : π x * π v * (π x)⁻¹ = π v -> False := fun e' =>
   h.pre.pi_a_ne (hnv.symm.trans ((h.pre.pi_nx_eq_one hv).mpr e'))
  have hv₁v₁ : (v * x ^ 2) * (v * x ^ 2) = 1 := by
   calc v * x ^ 2 * (v * x ^ 2) = v * (x ^ 2 * v) * x ^ 2 := by simp only [mul_assoc]
    _ = v * (x ^ 4 * (v * x ^ 2)) * x ^ 2 := by rw [hyv]
    _ = x ^ 4 * ((v * v) * (x ^ 2 * x ^ 2)) := by
      rw [<- mul_assoc v, h.pre.zc h.pre.tZ v]; simp only [mul_assoc]
    _ = 1 := by rw [hvv, one_mul, h.pre.yy, h.pre.tt]
  have hv₁a : (v * x ^ 2) * a = a * (v * x ^ 2) := by
   calc v * x ^ 2 * a = v * (x ^ 2 * a) := mul_assoc _ _ _
    _ = v * (a * x ^ 2) := by rw [h.pre.ay]
    _ = v * a * x ^ 2 := (mul_assoc _ _ _).symm
    _ = a * v * x ^ 2 := by rw [hva]
    _ = a * (v * x ^ 2) := mul_assoc _ _ _
  have hv₁1 : π (v * x ^ 2) ≠ 1 := by
   intro e'; rw [map_mul] at e'; apply hvfix
   rw [eq_inv_of_mul_eq_one_left e', <- conj_inv, h.pre.pi_xy]
  have hv₁2 : π (v * x ^ 2) ≠ π a := by
   intro e'; rw [map_mul] at e'; apply hvfix; rw [eq_mul_inv_of_mul_eq e']
   calc π x * (π a * (π (x ^ 2))⁻¹) * (π x)⁻¹
     = (π x * π a * (π x)⁻¹) * (π x * π (x ^ 2) * (π x)⁻¹)⁻¹ := by group
    _ = π a * (π (x ^ 2))⁻¹ := by rw [h.pre.pi_xa, h.pre.pi_xy]
  have hcv₁ : π c * π (v * x ^ 2) * (π c)⁻¹ = π (v * x ^ 2) := by
   rw [map_mul]
   calc π c * (π v * π (x ^ 2)) * (π c)⁻¹
     = (π c * π v * (π c)⁻¹) * (π c * π (x ^ 2) * (π c)⁻¹) := by group
    _ = π v * π a * (π a * π (x ^ 2)) := by rw [hcv, hcy]
    _ = π v * π (x ^ 2) := by
      rw [mul_assoc, <- mul_assoc (π a), h.pre.pi_sq h.pre.aM, one_mul]
  have hn₁ : π (nx x (v * x ^ 2)) = π a := by
   rw [h.pre.pi_nx_mul hv h.pre.yM, hnv, (h.pre.pi_nx_eq_one h.pre.yM).mpr h.pre.pi_xy,
    mul_one]
  have hv₁M : v * x ^ 2 ∈ M := M.mul_mem hv h.pre.yM
  exact ⟨v * x ^ 2, hv₁M, hv₁v₁, hv₁a, hv₁1, hv₁2, hcv₁, hfixgen _ hv₁M hn₁ hcv₁⟩
structure SwF (x a : H) (M : Subgroup H) (π : H →* K) (c : H) (F : Subgroup H) : Prop where
 fg : FG M (x ^ 4) F
 aF : a ∈ F
 cF : ∀ f ∈ F, π c * π f * (π c)⁻¹ = π f
 mem : ∀ m ∈ M, π c * π m * (π c)⁻¹ = π m -> m ∈ F ∨ m * x ^ 4 ∈ F
 compl : ∀ h₀ : H, (∀ f ∈ F, h₀ * f * h₀⁻¹ ∈ F ∨ h₀ * f * h₀⁻¹ * x ^ 4 ∈ F) →
  ∃ o ∈ M, ∀ f ∈ F, (h₀ * o) * f * (h₀ * o)⁻¹ ∈ F
theorem ES.sw_exists_F [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R)
  (hd : Dbl H (x ^ 4)) {c : H} (hc : ρ c * ρ x = ρ x * ρ c) (hc1 : ρ c ≠ 1)
  (hcz : ρ c ≠ ρ x) :
  ∃ (F : Subgroup H) (g : H), SwF x a M π c F ∧ (∃ k : ℕ, g ^ 2 ^ k = 1) ∧
   (∀ f ∈ F, g * f * g⁻¹ ∈ F) ∧ g ^ 2 ∉ F := by
 obtain ⟨v, hv, hvv, hva, hv1, hv2, hcv, hfix⟩ := h.sw_exists_v hc hc1 hcz
 obtain ⟨hca, -⟩ := h.sw_classes hc hc1 hcz
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hM2 : IsPGroup 2 M := IsPGroup.of_card (n := 5) (by rw [h.pre.card]; norm_num)
 obtain ⟨F, g, hFM, htF, haF, hvF, hg2, hgF, hgsq⟩ := hd M h.pre.nM hM2 (h.pre.ZM h.pre.tZ) a v
  h.pre.aM hv (by rw [pow_two]; exact h.pre.aa) (by rw [pow_two]; exact hvv) hva.symm
  h.pre.cfg.a_ne_t
 obtain ⟨hFG, hFcl, hFmem⟩ := h.fG_of_mem hv hvv hva hv1 hv2 hFM htF haF hvF
 have ht := h.pre.zc h.pre.tZ
 refine ⟨F, g, ⟨hFG, haF, ?_, fun m hm hcm => hFmem m hm (hfix m hm hcm), ?_⟩, hg2, hgF, hgsq⟩
 ·intro f hf
  rcases hFcl f hf with e | e | e | e
  ·rw [e, mul_one, mul_inv_cancel]
  ·rw [e, hca]
  ·rw [e, hcv]
  ·rw [e]
   calc π c * (π a * π v) * (π c)⁻¹ = (π c * π a * (π c)⁻¹) * (π c * π v * (π c)⁻¹) := by
         group
    _ = π a * π v := by rw [hca, hcv]
 ·have hZF : ∀ ζ ∈ Z, ζ ∈ F -> ζ = 1 := by
   intro ζ hζ hζF; rcases (h.pre.mem_Z ζ).mp hζ with e | e
   ·exact e
   ·exact absurd (e ▸ hζF) htF
  have hFeq : ∀ f ∈ F, ∀ f' ∈ F, π f = π f' -> f = f' := by
   intro f hf f' hf' e
   exact mul_inv_eq_one.mp (hZF _ (h.pre.pi_eq.mp e) (F.mul_mem hf (F.inv_mem hf')))
  obtain ⟨v', hv'F, hv'π, hv'cases⟩ : ∃ v' ∈ F, π v' = π v ∧ (v' = v ∨ v' = x ^ 4 * v) := by
   rcases hvF with e | e
   ·exact ⟨v, e, rfl, Or.inl rfl⟩
   ·rw [ht v] at e
    exact ⟨x ^ 4 * v, e, by rw [map_mul, h.pre.pi_Z h.pre.tZ, one_mul], Or.inr rfl⟩
  have hFcases : ∀ f ∈ F, f = 1 ∨ f = a ∨ f = v' ∨ f = a * v' := by
   intro f hf; rcases hFcl f hf with e | e | e | e
   ·exact Or.inl (hFeq f hf 1 F.one_mem (by rw [e, map_one]))
   ·exact Or.inr (Or.inl (hFeq f hf a haF e))
   ·exact Or.inr (Or.inr (Or.inl (hFeq f hf v' hv'F (by rw [e, hv'π]))))
   ·exact Or.inr (Or.inr (Or.inr (hFeq f hf _ (F.mul_mem haF hv'F)
     (by rw [e, map_mul, hv'π]))))
  obtain ⟨-, hyv⟩ := h.involution_facts hv hvv hva hv1 hv2
  obtain ⟨m₀, hm₀, hm₀a, hm₀v⟩ := h.exists_anticomm hv hvv hva hv1 hv2
  have hyv' : x ^ 2 * v' * (x ^ 2)⁻¹ = x ^ 4 * v' := by
   have h1 : x ^ 2 * v * (x ^ 2)⁻¹ = x ^ 4 * v := by
    rw [hyv, mul_assoc, mul_inv_cancel_right]
   rcases hv'cases with e | e
   ·rw [e, h1]
   ·rw [e, h.sw_conj_z_mul h.pre.tZ, h1]
  have hmv' : m₀ * v' * m₀⁻¹ = v' := by
   have h1 : m₀ * v * m₀⁻¹ = v := by rw [hm₀v, mul_inv_cancel_right]
   rcases hv'cases with e | e
   ·rw [e, h1]
   ·rw [e, h.sw_conj_z_mul h.pre.tZ, h1]
  have hya : x ^ 2 * a * (x ^ 2)⁻¹ = a := by rw [<- h.pre.ay, mul_inv_cancel_right]
  have hma : m₀ * a * m₀⁻¹ = x ^ 4 * a := by rw [hm₀a, mul_assoc, mul_inv_cancel_right]
  have ho₁ : ∀ ζ ∈ Z, ∃ o ∈ M, o * a * o⁻¹ = ζ * a ∧ o * v' * o⁻¹ = v' := by
   intro ζ hζ; rcases (h.pre.mem_Z ζ).mp hζ with e | e
   ·exact ⟨1, M.one_mem, by rw [e]; group, by group⟩
   ·exact ⟨m₀, hm₀, by rw [e, hma], hmv'⟩
  have ho₂ : ∀ ζ ∈ Z, ∃ o ∈ M, o * a * o⁻¹ = a ∧ o * v' * o⁻¹ = ζ * v' := by
   intro ζ hζ; rcases (h.pre.mem_Z ζ).mp hζ with e | e
   ·exact ⟨1, M.one_mem, by group, by rw [e]; group⟩
   ·exact ⟨x ^ 2, h.pre.yM, hya, by rw [e, hyv']⟩
  have hFT : ∀ k : H, (k ∈ F ∨ k * x ^ 4 ∈ F) -> ∃ ζ ∈ Z, ∃ f ∈ F, k = ζ * f := by
   intro k hk; rcases hk with hk | hk
   ·exact ⟨1, Z.one_mem, k, hk, (one_mul k).symm⟩
   ·refine ⟨x ^ 4, h.pre.tZ, k * x ^ 4, hk, ?_⟩
    rw [<- ht (k * x ^ 4), mul_assoc, h.pre.tt, mul_one]
  intro h₀ hh₀; obtain ⟨ζa, hζa, fa, hfa, ea⟩ := hFT _ (hh₀ a haF)
  obtain ⟨ζv, hζv, fv, hfv, ev⟩ := hFT _ (hh₀ v' hv'F)
  obtain ⟨o₁, ho₁M, ho₁a, ho₁v⟩ := ho₁ ζa hζa; obtain ⟨o₂, ho₂M, ho₂a, ho₂v⟩ := ho₂ ζv hζv
  have hconj : ∀ k : H, (h₀ * (o₁ * o₂)) * k * (h₀ * (o₁ * o₂))⁻¹ =
    h₀ * (o₁ * (o₂ * k * o₂⁻¹) * o₁⁻¹) * h₀⁻¹ := fun k => by group
  have hA : (h₀ * (o₁ * o₂)) * a * (h₀ * (o₁ * o₂))⁻¹ = fa := by
   rw [hconj, ho₂a, ho₁a, h.sw_conj_z_mul hζa, ea, <- mul_assoc, h.pre.zz hζa, one_mul]
  have hV : (h₀ * (o₁ * o₂)) * v' * (h₀ * (o₁ * o₂))⁻¹ = fv := by
   rw [hconj, ho₂v, h.sw_conj_z_mul hζv, ho₁v, h.sw_conj_z_mul hζv, ev, <- mul_assoc,
    h.pre.zz hζv, one_mul]
  refine ⟨o₁ * o₂, M.mul_mem ho₁M ho₂M, fun f hf => ?_⟩
  rcases hFcases f hf with e | e | e | e
  ·rw [e, mul_one, mul_inv_cancel]
   exact F.one_mem
  ·rw [e, hA]
   exact hfa
  ·rw [e, hV]
   exact hfv
  ·rw [e, <- conj_mul, hA, hV]
   exact F.mul_mem hfa hfv
theorem ES.sw_pi_conj_comm (h : ES x a M Z π ρ R) {g g' k : H}
  (hgg : ρ g * ρ g' = ρ g' * ρ g) (hk : k ∈ M) (hf : π g * π k * (π g)⁻¹ = π k) :
  π g * (π g' * π k * (π g')⁻¹) * (π g)⁻¹ = π g' * π k * (π g')⁻¹ := by
 have e1 := h.sw_pi_conj (g := g * g') (g' := g' * g) (by rw [map_mul, map_mul, hgg]) hk
 rw [map_mul, map_mul] at e1
 calc π g * (π g' * π k * (π g')⁻¹) * (π g)⁻¹ = π g * π g' * π k * (π g * π g')⁻¹ := by group
  _ = π g' * π g * π k * (π g' * π g)⁻¹ := e1
  _ = π g' * (π g * π k * (π g)⁻¹) * (π g')⁻¹ := by group
  _ = π g' * π k * (π g')⁻¹ := by rw [hf]
theorem ES.sw_F_one (h : ES x a M Z π ρ R) {F : Subgroup H} (hF : FG M (x ^ 4) F) {ζ : H}
  (hζ : ζ ∈ Z) (hζF : ζ ∈ F) : ζ = 1 := by
 rcases (h.pre.mem_Z ζ).mp hζ with e | e
 ·exact e
 ·exact absurd (e ▸ hζF) hF.2.1
theorem ES.sw_F_inj (h : ES x a M Z π ρ R) {F : Subgroup H} (hF : FG M (x ^ 4) F) {f f' : H}
  (hf : f ∈ F) (hf' : f' ∈ F) (e : π f = π f') : f = f' :=
 mul_inv_eq_one.mp (h.sw_F_one hF (h.pre.pi_eq.mp e) (F.mul_mem hf (F.inv_mem hf')))
theorem ES.sw_ft (h : ES x a M Z π ρ R) {F : Subgroup H} (hF : FG M (x ^ 4) F) {k : H}
  (hkM : k ∈ M) (hkN : k ∈ Subgroup.normalizer (F : Set H)) : ∃ ζ ∈ Z, ∃ f ∈ F, k = ζ * f := by
 rcases h.fG_mem_of_normalizes hF hkM
  (fun f hf => (Subgroup.mem_normalizer_iff.mp hkN f).mp hf) with e | e
 ·exact ⟨1, Z.one_mem, k, e, (one_mul k).symm⟩
 ·exact ⟨x ^ 4, h.pre.tZ, _, e, by rw [<- h.pre.zc h.pre.tZ, mul_assoc, h.pre.tt, mul_one]⟩
theorem ES.sw_ft_comm_F (h : ES x a M Z π ρ R) {F : Subgroup H} (hF : FG M (x ^ 4) F) {k : H}
  (hkM : k ∈ M) (hkN : k ∈ Subgroup.normalizer (F : Set H)) {f : H} (hf : f ∈ F) :
  k * f = f * k := by
 obtain ⟨ζ, hζ, f₀, hf₀, rfl⟩ := h.sw_ft hF hkM hkN
 rw [mul_assoc, h.fG_comm hF hf₀ hf, <- mul_assoc, <- h.pre.zc hζ f, mul_assoc]
theorem ES.sw_ft_sq (h : ES x a M Z π ρ R) {F : Subgroup H} (hF : FG M (x ^ 4) F) {k : H}
  (hkM : k ∈ M) (hkN : k ∈ Subgroup.normalizer (F : Set H)) : k * k = 1 := by
 obtain ⟨ζ, hζ, f₀, hf₀, rfl⟩ := h.sw_ft hF hkM hkN
 calc ζ * f₀ * (ζ * f₀) = ζ * (f₀ * ζ) * f₀ := by simp only [mul_assoc]
  _ = (ζ * ζ) * (f₀ * f₀) := by
    rw [h.pre.zc hζ f₀]; simp only [mul_assoc]
  _ = 1 := by rw [h.pre.zz hζ, h.fG_mul_self hF hf₀, one_mul]
theorem ES.sw_ft_comm_of (h : ES x a M Z π ρ R) {F : Subgroup H} (hF : FG M (x ^ 4) F) {k : H}
  (hkM : k ∈ M) (hkN : k ∈ Subgroup.normalizer (F : Set H)) {g : H}
  (hg : ∀ f ∈ F, g * f = f * g) : g * k = k * g := by
 obtain ⟨ζ, hζ, f₀, hf₀, rfl⟩ := h.sw_ft hF hkM hkN
 rw [<- mul_assoc, h.pre.zc hζ g, mul_assoc, hg f₀ hf₀, mul_assoc]
theorem ES.sw_ft_comm (h : ES x a M Z π ρ R) {F : Subgroup H} (hF : FG M (x ^ 4) F) {k k' : H}
  (hkM : k ∈ M) (hkN : k ∈ Subgroup.normalizer (F : Set H)) (hkM' : k' ∈ M)
  (hkN' : k' ∈ Subgroup.normalizer (F : Set H)) : k * k' = k' * k :=
 h.sw_ft_comm_of hF hkM' hkN' (fun _ hf => h.sw_ft_comm_F hF hkM hkN hf)
theorem ES.sw_exists_u [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {c : H}
  (hc : ρ c * ρ x = ρ x * ρ c) (hcz : ρ c ≠ ρ x) {F : Subgroup H} (hS : SwF x a M π c F) :
  ∃ u : H, u ^ 3 = 1 ∧ ρ u ≠ 1 ∧ ρ c * ρ u = ρ u * ρ c ∧
   u ∈ Subgroup.normalizer (F : Set H) := by
 obtain ⟨r, hr, hr1, hγr⟩ := h.sw_exists_fixed hc hcz; obtain ⟨u₀, -, hu₀⟩ := h.exists_lift hr
 have hcu₀ : ρ c * ρ u₀ = ρ u₀ * ρ c := by
  rw [hu₀]; exact hγr
 obtain ⟨o, hoM, ho⟩ := hS.compl u₀ (fun f hf =>
  hS.mem _ (h.pre.nM.conj_mem f (hS.fg.1 hf) u₀) (by
   rw [map_mul, map_mul, map_inv]
   exact h.sw_pi_conj_comm hcu₀ (hS.fg.1 hf) (hS.cF f hf)))
 have hρu₁ : ρ (u₀ * o) = r := by rw [map_mul, (h.kerρ o).mpr hoM, mul_one, hu₀]
 have hr3 := h.qs.exp r hr
 have h3M : (u₀ * o) ^ 3 ∈ M := (h.kerρ _).mp (by rw [map_pow, hρu₁, hr3])
 refine ⟨(u₀ * o) ^ 4, ?_, ?_, ?_, Subgroup.pow_mem _ (mem_normalizer_of_forall_conj_mem ho) 4⟩
 ·have h4 := h.pow_four h3M
  rw [<- pow_mul] at h4 ⊢
  exact h4
 ·rw [map_pow, hρu₁, pow_succ, hr3, one_mul]
  exact hr1
 ·rw [map_pow, hρu₁, pow_succ, hr3, one_mul]
  exact hγr
theorem ES.sw_surj [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {c : H}
    (hc : ρ c * ρ x = ρ x * ρ c) (hc1 : ρ c ≠ 1) (hcz : ρ c ≠ ρ x) {F : Subgroup H}
    (hF : FG M (x ^ 4) F) {u : H} (hu3 : u ^ 3 = 1) (hu1 : ρ u ≠ 1)
    (huc : ρ c * ρ u = ρ u * ρ c) (huN : u ∈ Subgroup.normalizer (F : Set H)) {f : H}
    (hf : f ∈ F) : ∃ w ∈ F, f = w * (u * w * u⁻¹) := by
  have hfp : ∀ k ∈ F, u * k * u⁻¹ = k -> k = 1 := fun k hk e =>
    h.sw_F_one hF (h.sw_lemmaV hc hc1 hcz hu3 hu1 huc (hF.1 hk)
      (by rw [<- map_inv, <- map_mul, <- map_mul, e])) hk
  have hun : ∀ k ∈ F, u * k * u⁻¹ ∈ F := fun k hk =>
    (Subgroup.mem_normalizer_iff.mp huN k).mp hk
  obtain ⟨φ, hφ⟩ : ∃ φ : F -> F, ∀ w : F, ((φ w : F) : H) = w * (u * w * u⁻¹) :=
    ⟨fun w => ⟨w * (u * w * u⁻¹), F.mul_mem w.2 (hun w w.2)⟩, fun w => rfl⟩
  have hinj : Function.Injective φ := by
    intro w w' e; have e1 : (w : H) * (u * w * u⁻¹) = w' * (u * w' * u⁻¹) := by rw [<- hφ, <- hφ, e]
    have hww := h.fG_mul_self hF w'.2; have hpp := h.fG_mul_self hF (hun w w.2)
    have e2 : u * ((w : H) * w') * u⁻¹ = (w : H) * w' := by
      have e3 : u * w' * u⁻¹ = (w' : H) * (w * (u * w * u⁻¹)) := by
        rw [e1, <- mul_assoc, hww, one_mul]
      rw [<- conj_mul, e3]
      calc u * w * u⁻¹ * ((w' : H) * (w * (u * w * u⁻¹)))
          = ((w' : H) * w) * ((u * w * u⁻¹) * (u * w * u⁻¹)) := by
            rw [h.fG_comm hF (hun w w.2) (F.mul_mem w'.2 (F.mul_mem w.2 (hun w w.2)))]
            simp only [mul_assoc]
        _ = w * w' := by rw [hpp, mul_one, h.fG_comm hF w'.2 w.2]
    have e4 := hfp _ (F.mul_mem w.2 w'.2) e2; apply Subtype.ext; rw [eq_inv_of_mul_eq_one_left e4]
    exact inv_eq_of_mul_eq_one_left hww
  obtain ⟨w, hw⟩ := Finite.surjective_of_injective hinj ⟨f, hf⟩; exact ⟨w, w.2, by rw [<- hφ, hw]⟩
theorem ES.sw_exists_c₁ [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {c : H}
    (hc : ρ c * ρ x = ρ x * ρ c) (hc1 : ρ c ≠ 1) (hcz : ρ c ≠ ρ x) {F : Subgroup H}
    (hS : SwF x a M π c F) {u : H} (hu3 : u ^ 3 = 1) (hu1 : ρ u ≠ 1)
    (huc : ρ c * ρ u = ρ u * ρ c) (huN : u ∈ Subgroup.normalizer (F : Set H)) :
    ∃ c₁ : H, ρ c₁ = ρ c ∧ (∀ f ∈ F, c₁ * f = f * c₁) ∧ c₁ * u = u * c₁ ∧ c₁ * c₁ = 1 := by
  have hF := hS.fg; have hcc := h.sw_sq_of_comm hc; have huR := h.rho_mem hu3
  obtain ⟨o, hoM, ho⟩ := hS.compl c (fun f hf =>
    hS.mem _ (h.pre.nM.conj_mem f (hF.1 hf) c) (by
      rw [map_mul, map_mul, map_inv, hS.cF f hf, hS.cF f hf]))
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : H, c₀ = c * o := ⟨_, rfl⟩; rw [<- hc₀] at ho
  have hρc₀ : ρ c₀ = ρ c := by rw [hc₀, map_mul, (h.kerρ o).mpr hoM, mul_one]
  have hc₀N := mem_normalizer_of_forall_conj_mem ho
  have hc₀F : ∀ f ∈ F, c₀ * f = f * c₀ := by
    intro f hf
    have e : c₀ * f * c₀⁻¹ = f := h.sw_F_inj hF (ho f hf) hf (by
      rw [map_mul, map_mul, map_inv, h.sw_pi_conj hρc₀ (hF.1 hf), hS.cF f hf])
    exact mul_inv_eq_iff_eq_mul.mp e
  obtain ⟨e, he⟩ : ∃ e : H, e = c₀⁻¹ * u * c₀ * u⁻¹ := ⟨_, rfl⟩
  have heM : e ∈ M := (h.kerρ e).mp (by
    rw [he, map_mul, map_mul, map_mul, map_inv, map_inv, hρc₀]
    calc (ρ c)⁻¹ * ρ u * ρ c * (ρ u)⁻¹ = (ρ c)⁻¹ * (ρ u * ρ c) * (ρ u)⁻¹ := by group
      _ = (ρ c)⁻¹ * (ρ c * ρ u) * (ρ u)⁻¹ := by rw [huc]
      _ = 1 := by group)
  have heN : e ∈ Subgroup.normalizer (F : Set H) := by
    rw [he]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.inv_mem _ hc₀N) huN) hc₀N) (Subgroup.inv_mem _ huN)
  have hconj : ∀ k : H, k ∈ M -> k ∈ Subgroup.normalizer (F : Set H) →
      u * k * u⁻¹ ∈ M ∧ u * k * u⁻¹ ∈ Subgroup.normalizer (F : Set H) := fun k hkM hkN =>
    ⟨h.pre.nM.conj_mem k hkM u,
      Subgroup.mul_mem _ (Subgroup.mul_mem _ huN hkN) (Subgroup.inv_mem _ huN)⟩
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : H, e₁ = u * e * u⁻¹ := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : H, e₂ = u * e₁ * u⁻¹ := ⟨_, rfl⟩
  obtain ⟨he₁M, he₁N⟩ : e₁ ∈ M ∧ e₁ ∈ Subgroup.normalizer (F : Set H) := he₁ ▸ hconj e heM heN
  obtain ⟨he₂M, he₂N⟩ : e₂ ∈ M ∧ e₂ ∈ Subgroup.normalizer (F : Set H) :=
    he₂ ▸ hconj e₁ he₁M he₁N
  have huuu : u * u * u = 1 := by
    rw [<- hu3]; simp only [pow_succ, pow_zero, one_mul]
  have h1 : e * u = c₀⁻¹ * u * c₀ := by
    rw [he]; simp only [mul_assoc, inv_mul_cancel, mul_one]
  have h2 : (e * u) * (e * u) * (e * u) = 1 := by
    rw [h1]
    calc (c₀⁻¹ * u * c₀) * (c₀⁻¹ * u * c₀) * (c₀⁻¹ * u * c₀) = c₀⁻¹ * (u * u * u) * c₀ := by
          simp only [mul_assoc, mul_inv_cancel_left]
      _ = 1 := by rw [huuu, mul_one, inv_mul_cancel]
  have h3 : e * e₁ * e₂ = 1 := by
    rw [he₂, he₁]
    calc e * (u * e * u⁻¹) * (u * (u * e * u⁻¹) * u⁻¹)
        = (e * u) * (e * u) * (e * u) * (u * u * u)⁻¹ := by
          simp only [mul_assoc, mul_inv_rev, inv_mul_cancel_left, mul_inv_cancel_left]
      _ = 1 := by rw [h2, one_mul, huuu, inv_one]
  have h12 := h.sw_ft_comm hF he₁M he₁N he₂M he₂N
  have h4 : e * e₂ = e₁ := by
    have h5 : e * e₂ * e₁ = 1 := by
      rw [mul_assoc, <- h12, <- mul_assoc]; exact h3
    rw [eq_inv_of_mul_eq_one_left h5]; exact inv_eq_of_mul_eq_one_left (h.sw_ft_sq hF he₁M he₁N)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : H, c₁ = c₀ * e₁ := ⟨_, rfl⟩
  have hc₁u : c₁ * u = u * c₁ := by
    have h5 : u * c₀ * u⁻¹ = c₀ * e := by
      rw [he]; simp only [mul_assoc, mul_inv_cancel_left]
    have h6 : u * c₁ * u⁻¹ = c₁ := by
      calc u * c₁ * u⁻¹ = (u * c₀ * u⁻¹) * (u * e₁ * u⁻¹) := by
            rw [hc₁]; simp only [mul_assoc, inv_mul_cancel_left]
        _ = c₀ * (e * e₂) := by rw [h5, <- he₂, mul_assoc]
        _ = c₁ := by rw [h4, hc₁]
    exact (mul_inv_eq_iff_eq_mul.mp h6).symm
  have hρc₁ : ρ c₁ = ρ c := by rw [hc₁, map_mul, hρc₀, (h.kerρ e₁).mpr he₁M, mul_one]
  have hc₁F : ∀ f ∈ F, c₁ * f = f * c₁ := by
    intro f hf
    rw [hc₁, mul_assoc, h.sw_ft_comm_F hF he₁M he₁N hf, <- mul_assoc, hc₀F f hf, mul_assoc]
  have hc₁N : c₁ ∈ Subgroup.normalizer (F : Set H) :=
    mem_normalizer_of_forall_conj_mem (fun f hf => by
      rw [hc₁F f hf, mul_inv_cancel_right]
      exact hf)
  refine ⟨c₁, hρc₁, hc₁F, hc₁u, ?_⟩
  have hsqM : c₁ * c₁ ∈ M := (h.kerρ _).mp (by rw [map_mul, hρc₁, hcc])
  have h44 : c₁ ^ 4 = 1 := by
    rw [<- h.sw_ft_sq hF hsqM (Subgroup.mul_mem _ hc₁N hc₁N)]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  obtain ⟨h₀, hh₀u, hh₀c⟩ := exists_commute_conj_pow_of_rational h.pre.cfg.gc.rat
    (show Commute u c₁ from hc₁u.symm) (a := 1) (b := 2) (by rw [pow_one]; exact hu3) h44
    (k := 3) ⟨1, rfl⟩
  have hinv : c₁ ^ 3 = c₁⁻¹ := eq_inv_of_mul_eq_one_left ((pow_succ c₁ 3).symm.trans h44)
  rw [hinv] at hh₀c; obtain ⟨c', r', hc'z, hr', hη⟩ := h.exists_decomp (ρ h₀)
  have hηγ : ρ h₀ * ρ c = ρ c * ρ h₀ := by
    have h7 := congrArg ρ hh₀c
    rw [map_mul, map_mul, map_inv, map_inv, hρc₁, inv_eq_of_mul_eq_one_left hcc] at h7
    exact mul_inv_eq_iff_eq_mul.mp h7
  have hηr : ρ h₀ * ρ u = ρ u * ρ h₀ := by rw [<- map_mul, <- map_mul, hh₀u]
  have hc'r : c' * ρ u = ρ u * c' := by
    rw [hη] at hηr; have h7 := h.qs.comm r' hr' (ρ u) huR
    have h8 : c' * ρ u * r' = ρ u * c' * r' := by
      calc c' * ρ u * r' = c' * (r' * ρ u) := by rw [h7, mul_assoc]
        _ = c' * r' * ρ u := (mul_assoc _ _ _).symm
        _ = ρ u * (c' * r') := hηr
        _ = ρ u * c' * r' := (mul_assoc _ _ _).symm
    exact mul_right_cancel h8
  have hc'cases : c' = 1 ∨ c' = ρ c := by
    rcases h.sw_cent hc hc1 hcz hc'z with e1 | e1 | e1 | e1
    · exact Or.inl e1
    · exfalso
      rw [e1] at hc'r; exact hu1 (h.sw_eq_one_of_comm huR hc'r.symm)
    · exact Or.inr e1
    · exfalso
      rw [e1] at hc'r
      have h9 : ρ x * ρ u * ρ c = ρ u * ρ x * ρ c := by
        calc ρ x * ρ u * ρ c = ρ x * (ρ c * ρ u) := by rw [huc, mul_assoc]
          _ = ρ x * ρ c * ρ u := (mul_assoc _ _ _).symm
          _ = ρ u * (ρ x * ρ c) := hc'r
          _ = ρ u * ρ x * ρ c := (mul_assoc _ _ _).symm
      exact hu1 (h.sw_eq_one_of_comm huR (mul_right_cancel h9).symm)
  have hr'γ : r' * ρ c = ρ c * r' := by
    rw [hη] at hηγ; rcases hc'cases with e1 | e1
    · rw [e1, one_mul] at hηγ
      exact hηγ
    · rw [e1, mul_assoc] at hηγ
      exact mul_left_cancel hηγ
  have hρh₁ : ρ (h₀ ^ 3) = c' := by
    have hcomm : Commute c' r' := by
      rcases hc'cases with e1 | e1
      · rw [e1]
        exact Commute.one_left r'
      · rw [e1]
        exact hr'γ.symm
    rw [map_pow, hη, hcomm.mul_pow, h.qs.exp r' hr', mul_one]; rcases hc'cases with e1 | e1
    · rw [e1, one_pow]
    · rw [e1, pow_succ, pow_two, hcc, one_mul]
  have hh₁u : h₀ ^ 3 * u = u * h₀ ^ 3 := ((show Commute h₀ u from hh₀u).pow_left 3).eq
  have hh₁c : h₀ ^ 3 * c₁ * (h₀ ^ 3)⁻¹ = c₁⁻¹ := by
    have hh' : h₀ * c₁⁻¹ * h₀⁻¹ = c₁ := by rw [<- conj_inv, hh₀c, inv_inv]
    calc h₀ ^ 3 * c₁ * (h₀ ^ 3)⁻¹ = h₀ * (h₀ * (h₀ * c₁ * h₀⁻¹) * h₀⁻¹) * h₀⁻¹ := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_inv_rev]
      _ = c₁⁻¹ := by rw [hh₀c, hh', hh₀c]
  obtain ⟨o', ho'M, ho'u, ho'c⟩ : ∃ o' ∈ M, o' * u = u * o' ∧ o' * c₁ * o'⁻¹ = c₁⁻¹ := by
    rcases hc'cases with e1 | e1
    · exact ⟨h₀ ^ 3, (h.kerρ _).mp (hρh₁.trans e1), hh₁u, hh₁c⟩
    · refine ⟨c₁⁻¹ * h₀ ^ 3, (h.kerρ _).mp (by
        rw [map_mul, map_inv, hρh₁, e1, hρc₁, inv_mul_cancel]), ?_, ?_⟩
      · have h7 : c₁⁻¹ * u = u * c₁⁻¹ := (Commute.inv_left (show Commute c₁ u from hc₁u)).eq
        rw [mul_assoc, hh₁u, <- mul_assoc, h7, mul_assoc]
      · calc c₁⁻¹ * h₀ ^ 3 * c₁ * (c₁⁻¹ * h₀ ^ 3)⁻¹
            = c₁⁻¹ * (h₀ ^ 3 * c₁ * (h₀ ^ 3)⁻¹) * c₁ := by
              simp only [mul_assoc, mul_inv_rev, inv_inv]
          _ = c₁⁻¹ := by rw [hh₁c, inv_mul_cancel_right]
  have ho'Z := h.sw_lemmaV hc hc1 hcz hu3 hu1 huc ho'M
    (by rw [<- map_inv, <- map_mul, <- map_mul, <- ho'u, mul_inv_cancel_right])
  rw [<- h.pre.zc ho'Z c₁, mul_inv_cancel_right] at ho'c; exact mul_eq_one_iff_eq_inv.mpr ho'c
theorem ES.sw_exists_σ [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {c : H}
  (hc : ρ c * ρ x = ρ x * ρ c) (hc1 : ρ c ≠ 1) (hcz : ρ c ≠ ρ x) {F : Subgroup H}
  (hS : SwF x a M π c F) {u : H} (hu3 : u ^ 3 = 1) (hu1 : ρ u ≠ 1)
  (huc : ρ c * ρ u = ρ u * ρ c) (huN : u ∈ Subgroup.normalizer (F : Set H)) {c₁ : H}
  (hρc₁ : ρ c₁ = ρ c) (hc₁F : ∀ f ∈ F, c₁ * f = f * c₁) (hc₁u : c₁ * u = u * c₁)
  (hc₁c₁ : c₁ * c₁ = 1) :
  ∃ σ : H, σ ∈ Subgroup.normalizer (F : Set H) ∧ σ * c₁ = c₁ * σ ∧ ρ x * ρ σ ∈ R := by
 have hF := hS.fg; have hcc := h.sw_sq_of_comm hc; have huR := h.rho_mem hu3
 have hc₁N : c₁ ∈ Subgroup.normalizer (F : Set H) :=
  mem_normalizer_of_forall_conj_mem (fun f hf => by
   rw [hc₁F f hf, mul_inv_cancel_right]
   exact hf)
 obtain ⟨s, hsc, hsu⟩ := exists_commute_conj_inv_of_rational h.pre.cfg.gc.rat
  (show Commute u c₁ from hc₁u.symm) (a := 1) (b := 1) (by rw [pow_one]; exact hu3)
  (by rw [pow_one, pow_two]; exact hc₁c₁)
 have hsF : ∀ f ∈ F, ∃ ζ ∈ Z, ∃ f' ∈ F, s * f * s⁻¹ = ζ * f' := by
  intro f hf; have hM : s * f * s⁻¹ ∈ M := h.pre.nM.conj_mem f (hF.1 hf) s
  have hcomm : c₁ * (s * f * s⁻¹) * c₁⁻¹ = s * f * s⁻¹ := by
   rw [mul_inv_eq_iff_eq_mul]
   calc c₁ * (s * f * s⁻¹) = (c₁ * s) * f * s⁻¹ := by simp only [mul_assoc]
    _ = s * (c₁ * f) * s⁻¹ := by
      rw [<- hsc]; simp only [mul_assoc]
    _ = s * f * (c₁ * s⁻¹) := by
      rw [hc₁F f hf]; simp only [mul_assoc]
    _ = s * f * s⁻¹ * c₁ := by
      rw [(Commute.inv_right (show Commute c₁ s from hsc.symm)).eq]
      simp only [mul_assoc]
  rcases hS.mem _ hM (by
   rw [h.sw_pi_conj hρc₁.symm hM, <- map_inv, <- map_mul, <- map_mul, hcomm]) with e | e
  ·exact ⟨1, Z.one_mem, _, e, (one_mul _).symm⟩
  ·exact ⟨x ^ 4, h.pre.tZ, _, e, by
    rw [<- h.pre.zc h.pre.tZ (s * f * s⁻¹ * x ^ 4), mul_assoc (s * f * s⁻¹), h.pre.tt,
     mul_one]⟩
 have hsN : s ∈ Subgroup.normalizer (F : Set H) := by
  apply mem_normalizer_of_forall_conj_mem; intro f hf
  obtain ⟨w, hw, rfl⟩ := h.sw_surj hc hc1 hcz hF hu3 hu1 huc huN hf
  obtain ⟨ζ, hζ, w', hw', e⟩ := hsF w hw
  have huw' : u⁻¹ * w' * u⁻¹⁻¹ ∈ F :=
   (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ huN) w').mp hw'
  have e2 : s * (w * (u * w * u⁻¹)) * s⁻¹ = w' * (u⁻¹ * w' * u⁻¹⁻¹) := by
   calc s * (w * (u * w * u⁻¹)) * s⁻¹
     = (s * w * s⁻¹) * ((s * u * s⁻¹) * (s * w * s⁻¹) * (s * u * s⁻¹)⁻¹) := by group
    _ = (ζ * w') * (u⁻¹ * (ζ * w') * u⁻¹⁻¹) := by rw [hsu, e]
    _ = ζ * w' * (ζ * (u⁻¹ * w' * u⁻¹⁻¹)) := by rw [h.sw_conj_z_mul hζ]
    _ = (ζ * ζ) * (w' * (u⁻¹ * w' * u⁻¹⁻¹)) := by
      rw [mul_assoc ζ w', <- mul_assoc w' ζ, h.pre.zc hζ w']; simp only [mul_assoc]
    _ = w' * (u⁻¹ * w' * u⁻¹⁻¹) := by rw [h.pre.zz hζ, one_mul]
  rw [e2]; exact F.mul_mem hw' huw'
 obtain ⟨c', r', hc'z, hr', hη⟩ := h.exists_decomp (ρ s)
 have hinvu : ρ s * ρ u * (ρ s)⁻¹ = (ρ u)⁻¹ := by
  rw [<- map_inv, <- map_mul, <- map_mul, hsu, map_inv]
 have hc'u : c' * ρ u * c'⁻¹ = (ρ u)⁻¹ := by
  rw [hη] at hinvu; have h7 := h.qs.comm r' hr' (ρ u) huR
  calc c' * ρ u * c'⁻¹ = c' * (r' * ρ u * r'⁻¹) * c'⁻¹ := by rw [h7, mul_inv_cancel_right]
   _ = c' * r' * ρ u * (c' * r')⁻¹ := by group
   _ = (ρ u)⁻¹ := hinvu
 have hune : ρ u ≠ (ρ u)⁻¹ := fun e =>
  hu1 (eq_one_of_eq_inv_of_pow_three (h.qs.exp _ huR) e)
 rcases h.sw_cent hc hc1 hcz hc'z with e1 | e1 | e1 | e1
 ·exfalso
  rw [e1, one_mul, inv_one, mul_one] at hc'u; exact hune hc'u
 ·refine ⟨s, hsN, hsc, ?_⟩
  rw [hη, e1, <- mul_assoc, h.qs.z_mul_z, one_mul]; exact hr'
 ·exfalso
  rw [e1, huc, mul_inv_cancel_right] at hc'u; exact hune hc'u
 ·refine ⟨s * c₁, Subgroup.mul_mem _ hsN hc₁N, by rw [<- mul_assoc, <- hsc], ?_⟩
  have h7 : ρ x * (ρ x * ρ c * r' * ρ c) = ρ c * r' * (ρ c)⁻¹ := by
   rw [inv_eq_of_mul_eq_one_left hcc]
   calc ρ x * (ρ x * ρ c * r' * ρ c) = (ρ x * ρ x) * (ρ c * r' * ρ c) := by
         simp only [mul_assoc]
    _ = ρ c * r' * ρ c := by rw [h.qs.z_mul_z, one_mul]
  rw [map_mul, hη, e1, hρc₁, h7]; exact h.qs.normal.conj_mem r' hr' _
theorem ES.sw_cent_of_mem [Finite H] (h : ES x a M Z π ρ R) {γ : Q} (hγ : γ * ρ x = ρ x * γ)
  (h1 : γ ≠ 1) (hz : γ ≠ ρ x) {s : Q} (hs : ρ x * s ∈ R) (hγs : γ * s = s * γ) {η : Q}
  (hη : η * s = s * η) : η = 1 ∨ η = s ∨ η = γ ∨ η = s * γ := by
 have hss := h.sw_sq_of_mem hs; have hγγ := h.sw_sq_of_comm hγ
 have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_left hss
 have hγi : γ⁻¹ = γ := inv_eq_of_mul_eq_one_left hγγ
 have hA1 : ∀ r ∈ R, r * s = s * r -> r = 1 := by
  intro r hr hrs; apply eq_one_of_eq_inv_of_pow_three (h.qs.exp r hr)
  rw [<- h.sw_inv_of_mem hs hr, <- hrs, mul_inv_cancel_right]
 have hA2 : ∀ q : Q, ρ x * q ∈ R -> q * s = s * q -> q = s := by
  intro q hq hqs
  have h2 : s * q ∈ R := by
   have h3 := R.mul_mem (R.inv_mem hs) hq
   rw [mul_inv_rev, hsi, mul_assoc, inv_mul_cancel_left] at h3; exact h3
  have h4 := hA1 _ h2 (by rw [mul_assoc, hqs, <- mul_assoc])
  rw [<- hsi]; exact eq_inv_of_mul_eq_one_right h4
 obtain ⟨c', r', hc'z, hr', e⟩ := h.exists_decomp η
 rcases h.sw_cent hγ h1 hz hc'z with e1 | e1 | e1 | e1
 ·left
  rw [e, e1, one_mul] at hη ⊢
  exact hA1 r' hr' hη
 ·right
  left; refine hA2 η ?_ hη; rw [e, e1, <- mul_assoc, h.qs.z_mul_z, one_mul]; exact hr'
 ·right
  right; left
  rw [e, e1] at hη ⊢
  have h5 : r' * s = s * r' := by
   have h6 : γ * (r' * s) = γ * (s * r') := by
    rw [<- mul_assoc, hη, <- mul_assoc, <- hγs, mul_assoc]
   exact mul_left_cancel h6
  rw [hA1 r' hr' h5, mul_one]
 ·right
  right; right
  have h7 : ρ x * (η * γ) ∈ R := by
   have h10 : ρ x * (ρ x * γ * r' * γ) = γ * r' * γ⁻¹ := by
    rw [hγi]
    calc ρ x * (ρ x * γ * r' * γ) = (ρ x * ρ x) * (γ * r' * γ) := by
          simp only [mul_assoc]
     _ = γ * r' * γ := by rw [h.qs.z_mul_z, one_mul]
   rw [e, e1, h10]; exact h.qs.normal.conj_mem r' hr' γ
  have h8 : (η * γ) * s = s * (η * γ) := by rw [mul_assoc, hγs, <- mul_assoc, hη, mul_assoc]
  have h9 := hA2 _ h7 h8; rw [<- h9, mul_assoc, hγγ, mul_one]
end O8e2a

-- ===== O8e2b =====

section O8e2b
variable {H K Q : Type} [Group H] [Group K] [Group Q] {x a : H} {M Z : Subgroup H} {π : H →* K}
  {ρ : H →* Q} {R : Subgroup Q}

theorem ES.sw_false_of_gamma [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {c : H}
  (hc : ρ c * ρ x = ρ x * ρ c) {F : Subgroup H} (hF : FG M (x ^ 4) F) (haF : a ∈ F) {c₁ : H}
  (hρc₁ : ρ c₁ = ρ c) (hc₁F : ∀ f ∈ F, c₁ * f = f * c₁) (hc₁c₁ : c₁ * c₁ = 1) {g : H}
  (hgN : g ∈ Subgroup.normalizer (F : Set H)) (hgsq : g ^ 2 ∉ F) {r' : Q} (hr' : r' ∈ R)
  (hq : ρ g = ρ c * r') (hqq : ρ g * ρ g = 1) : False := by
 have hp := h.pre; have hγγ : ρ c * ρ c = 1 := h.sw_sq_of_comm hc
 have hc₁N : c₁ ∈ Subgroup.normalizer (F : Set H) :=
  mem_normalizer_of_forall_conj_mem (fun f hf => by
   rw [hc₁F f hf, mul_inv_cancel_right]
   exact hf)
 obtain ⟨d, hd⟩ : ∃ d : H, d = c₁⁻¹ * g := ⟨_, rfl⟩
 have hdN : d ∈ Subgroup.normalizer (F : Set H) :=
  hd ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ hc₁N) hgN
 have hρd : ρ d = r' := by rw [hd, map_mul, map_inv, hρc₁, hq, inv_mul_cancel_left]
 obtain ⟨m, hm⟩ : ∃ m : H, m = d * (c₁ * d * c₁⁻¹) := ⟨_, rfl⟩
 have hmM : m ∈ M := by
  apply (h.kerρ m).mp; rw [hm, map_mul, map_mul, map_mul, map_inv, hρd, hρc₁]; rw [hq] at hqq
  calc r' * (ρ c * r' * (ρ c)⁻¹) = (ρ c)⁻¹ * ((ρ c * r') * (ρ c * r')) * (ρ c)⁻¹ := by group
   _ = (ρ c * ρ c)⁻¹ := by rw [hqq]; group
   _ = 1 := by rw [hγγ, inv_one]
 have hca : c₁ * a * c₁⁻¹ = a := by rw [hc₁F a haF, mul_inv_cancel_right]
 have hbF : d * a * d⁻¹ ∈ F := (Subgroup.mem_normalizer_iff.mp hdN a).mp haF
 have hb : c₁ * (d * a * d⁻¹) * c₁⁻¹ = d * a * d⁻¹ := by
  rw [hc₁F _ hbF, mul_inv_cancel_right]
 have key : d * d * a * (d * d)⁻¹ = m * a * m⁻¹ := by
  calc d * d * a * (d * d)⁻¹ = d * (d * a * d⁻¹) * d⁻¹ := by group
   _ = d * (c₁ * (d * a * d⁻¹) * c₁⁻¹) * d⁻¹ := by rw [hb]
   _ = (d * (c₁ * d * c₁⁻¹)) * (c₁ * a * c₁⁻¹) * (d * (c₁ * d * c₁⁻¹))⁻¹ := by group
   _ = m * a * m⁻¹ := by rw [hca, <- hm]
 have hddN : d * d ∈ Subgroup.normalizer (F : Set H) := Subgroup.mul_mem _ hdN hdN
 have hdda : d * d * a = a * (d * d) := by
  have h1 : cm m a ∈ F := by
   have h2 : d * d * a * (d * d)⁻¹ ∈ F := (Subgroup.mem_normalizer_iff.mp hddN a).mp haF
   have h3 := F.mul_mem h2 (F.inv_mem haF); rw [key] at h3; exact h3
  have h4 : cm m a = 1 := h.sw_F_one hF (hp.comm m hmM a hp.aM) h1
  have h5 : m * a * m⁻¹ = a := mul_inv_eq_one.mp h4; rw [h5] at key
  exact mul_inv_eq_iff_eq_mul.mp key
 have hd3M : d ^ 3 ∈ M := by
  apply (h.kerρ _).mp; rw [map_pow, hρd]; exact h.qs.exp r' hr'
 have hd6 : d ^ 3 * d ^ 3 = 1 := h.sw_ft_sq hF hd3M (Subgroup.pow_mem _ hdN 3)
 have hd4 : d ^ 4 = 1 := by
  apply h.eq_one_of_comm_a
  ·rw [<- pow_mul, show 4 * 3 = 3 * 2 + 3 * 2 from rfl, pow_add, pow_mul, pow_two, hd6,
    mul_one]
  ·have h1 : Commute ((d * d) ^ 2) a := (show Commute (d * d) a from hdda).pow_left 2
   rw [<- pow_two, <- pow_mul] at h1; exact h1.eq
 have hr1 : r' = 1 := by
  have h1 : ρ d ^ 4 = 1 := by rw [<- map_pow, hd4, map_one]
  rw [hρd, show 4 = 3 + 1 from rfl, pow_add, h.qs.exp r' hr', one_mul, pow_one] at h1
  exact h1
 have hdM : d ∈ M := (h.kerρ d).mp (by rw [hρd, hr1])
 have hdd : d * d = 1 := h.sw_ft_sq hF hdM hdN
 have hcd : c₁ * d = d * c₁ := h.sw_ft_comm_of hF hdM hdN hc₁F; apply hgsq
 have hg : g = c₁ * d := by rw [hd, <- mul_assoc, mul_inv_cancel, one_mul]
 have e : g ^ 2 = 1 := by
  rw [pow_two, hg]
  calc c₁ * d * (c₁ * d) = c₁ * (d * c₁) * d := by simp only [mul_assoc]
   _ = c₁ * (c₁ * d) * d := by rw [<- hcd]
   _ = (c₁ * c₁) * (d * d) := by simp only [mul_assoc]
   _ = 1 := by rw [hc₁c₁, hdd, mul_one]
 rw [e]; exact F.one_mem
end O8e2b

-- ===== O8e2c =====

section O8e2c
variable {H K Q : Type} [Group H] [Group K] [Group Q] {x a : H} {M Z : Subgroup H} {π : H →* K}
  {ρ : H →* Q} {R : Subgroup Q}

theorem ES.sw_exists_g₁ [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {c : H}
  (hc : ρ c * ρ x = ρ x * ρ c) {F : Subgroup H} (hF : FG M (x ^ 4) F) {c₁ : H}
  (hρc₁ : ρ c₁ = ρ c) (hc₁F : ∀ f ∈ F, c₁ * f = f * c₁) (hc₁c₁ : c₁ * c₁ = 1) {σ : H}
  (hσN : σ ∈ Subgroup.normalizer (F : Set H)) (hσc : σ * c₁ = c₁ * σ)
  (hσR : ρ x * ρ σ ∈ R) {g : H} (hgN : g ∈ Subgroup.normalizer (F : Set H))
  (hgsq : g ^ 2 ∉ F) (hqq : ρ g * ρ g = 1) {κ : H} (hκ : κ = 1 ∨ κ = c₁)
  (hτ : ρ (σ * κ) * ρ g ∈ R) :
  ∃ g₁ : H, g₁ ∈ Subgroup.normalizer (F : Set H) ∧ ρ g₁ = ρ σ ∧ g₁ ^ 2 ∉ F ∧
   c₁ * g₁ = g₁ * c₁ := by
 have hp := h.pre; have _hc := hc
 have hκF : ∀ f ∈ F, κ * f = f * κ := by
  rcases hκ with rfl | rfl
  ·intro f _
   rw [one_mul, mul_one]
  ·exact hc₁F
 have hκN : κ ∈ Subgroup.normalizer (F : Set H) :=
  mem_normalizer_of_forall_conj_mem (fun f hf => by
   rw [hκF f hf, mul_inv_cancel_right]
   exact hf)
 have hκκ : κ * κ = 1 := by
  rcases hκ with rfl | rfl
  ·exact one_mul 1
  ·exact hc₁c₁
 have hκσ : κ * σ = σ * κ := by
  rcases hκ with rfl | rfl
  ·rw [one_mul, mul_one]
  ·exact hσc.symm
 have hσσ := h.sw_sq_of_mem hσR; obtain ⟨s', hs'⟩ : ∃ s' : H, s' = σ * κ := ⟨_, rfl⟩
 have hs'N : s' ∈ Subgroup.normalizer (F : Set H) := by
  rw [hs']; exact Subgroup.mul_mem _ hσN hκN
 have hττ : ρ s' * ρ s' = 1 := by
  have e : σ * κ * (σ * κ) = σ * σ * (κ * κ) := by
   calc σ * κ * (σ * κ) = σ * (κ * σ) * κ := by group
    _ = σ * (σ * κ) * κ := by rw [hκσ]
    _ = σ * σ * (κ * κ) := by group
  rw [<- map_mul, hs', e, hκκ, mul_one, map_mul]; exact hσσ
 have hτi : (ρ s')⁻¹ = ρ s' := inv_eq_of_mul_eq_one_left hττ
 obtain ⟨r, hr⟩ : ∃ r : Q, r = ρ s' * ρ g := ⟨_, rfl⟩
 have hrR : r ∈ R := by
  rw [hr, hs']; exact hτ
 have hg : ρ g = ρ s' * r := by rw [hr, <- mul_assoc, hττ, one_mul]
 have hinv : ρ s' * r * ρ s' = r⁻¹ := by
  rw [hg] at hqq
  exact eq_inv_of_mul_eq_one_left (by
   rw [<- hqq]
   group)
 have hr3 := h.qs.exp r hrR; obtain ⟨d, hd⟩ : ∃ d : H, d = s'⁻¹ * g := ⟨_, rfl⟩
 have hdN : d ∈ Subgroup.normalizer (F : Set H) := by
  rw [hd]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hs'N) hgN
 have hρd : ρ d = r := by rw [hd, map_mul, map_inv, hτi, hr]
 have hρ1 : ρ (d * s' * d⁻¹) = ρ g := by
  have e1 : r * ρ s' = ρ s' * r⁻¹ := by
   calc r * ρ s' = ρ s' * (ρ s' * r * ρ s') := by
         rw [<- mul_assoc, <- mul_assoc, hττ, one_mul]
    _ = ρ s' * r⁻¹ := by rw [hinv]
  have e2 : r⁻¹ * r⁻¹ = r := by
   rw [<- mul_inv_rev]
   exact inv_eq_of_mul_eq_one_left (by
    rw [<- hr3, pow_succ, pow_two, mul_assoc])
  rw [map_mul, map_mul, map_inv, hρd, hg, e1, mul_assoc, e2]
 obtain ⟨w, hw⟩ : ∃ w : H, w = (d * s' * d⁻¹)⁻¹ * g := ⟨_, rfl⟩
 have hwM : w ∈ M := (h.kerρ _).mp (by rw [hw, map_mul, map_inv, hρ1, inv_mul_cancel])
 have hwN : w ∈ Subgroup.normalizer (F : Set H) := by
  rw [hw]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hdN
   hs'N) (Subgroup.inv_mem _ hdN))) hgN
 obtain ⟨w', hw'⟩ : ∃ w' : H, w' = d⁻¹ * w * d := ⟨_, rfl⟩
 have hw'M : w' ∈ M := by
  have h1 := hp.nM.conj_mem w hwM d⁻¹; rw [inv_inv] at h1; rw [hw']; exact h1
 have hw'N : w' ∈ Subgroup.normalizer (F : Set H) := by
  rw [hw']; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hdN) hwN) hdN
 have hgd : g = d * (s' * w') * d⁻¹ := by
  rw [hw', hw]; group
 have hκw : κ * w' = w' * κ := h.sw_ft_comm_of hF hw'M hw'N hκF
 have hsq : s' * w' * (s' * w') = σ * w' * (σ * w') := by
  rw [hs']
  calc σ * κ * w' * (σ * κ * w') = σ * (κ * w') * σ * (κ * w') := by group
   _ = σ * (w' * κ) * σ * (w' * κ) := by rw [hκw]
   _ = σ * w' * (κ * σ) * w' * κ := by group
   _ = σ * w' * (σ * κ) * w' * κ := by rw [hκσ]
   _ = σ * w' * σ * (κ * w') * κ := by group
   _ = σ * w' * σ * (w' * κ) * κ := by rw [hκw]
   _ = σ * w' * (σ * w') * (κ * κ) := by group
   _ = σ * w' * (σ * w') := by rw [hκκ, mul_one]
 refine ⟨σ * w', Subgroup.mul_mem _ hσN hw'N, by
  rw [map_mul, (h.kerρ w').mpr hw'M, mul_one], ?_, ?_⟩
 ·intro hmem
  apply hgsq
  have e : g ^ 2 = d * (σ * w') ^ 2 * d⁻¹ := by
   rw [pow_two, pow_two, <- hsq]
   calc g * g = d * (s' * w') * d⁻¹ * (d * (s' * w') * d⁻¹) := by rw [<- hgd]
    _ = d * (s' * w' * (s' * w')) * d⁻¹ := by group
  rw [e]; exact (Subgroup.mem_normalizer_iff.mp hdN _).mp hmem
 ·have h1 := h.sw_ft_comm_of hF hw'M hw'N hc₁F
  calc c₁ * (σ * w') = c₁ * σ * w' := by group
   _ = σ * (c₁ * w') := by
    rw [<- hσc]; group
   _ = σ * w' * c₁ := by
    rw [h1]; group
end O8e2c

-- ===== O8e2d =====

section O8e2d
variable {H K Q : Type} [Group H] [Group K] [Group Q] {x a : H} {M Z : Subgroup H} {π : H →* K}
  {ρ : H →* Q} {R : Subgroup Q}

theorem ES.sw_false_of_g₁ [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R) {c : H}
    (hc : ρ c * ρ x = ρ x * ρ c) (hc1 : ρ c ≠ 1) (hcz : ρ c ≠ ρ x) {F : Subgroup H}
    (hF : FG M (x ^ 4) F) {c₁ : H} (hρc₁ : ρ c₁ = ρ c) (hc₁F : ∀ f ∈ F, c₁ * f = f * c₁)
    {g₁ : H} (hg₁N : g₁ ∈ Subgroup.normalizer (F : Set H)) (hg₁R : ρ x * ρ g₁ ∈ R)
    (hg₁sq : g₁ ^ 2 ∉ F) (hc₁g₁ : c₁ * g₁ = g₁ * c₁) : False := by
  obtain ⟨f, hf, hno⟩ := h.no_inverter hF hg₁R
    (fun f hf => (Subgroup.mem_normalizer_iff.mp hg₁N f).mp hf) hg₁sq
  obtain ⟨g₂, hg₂⟩ : ∃ g₂ : H, g₂ = g₁ * f := ⟨_, rfl⟩; rw [<- hg₂] at hno
  have hc₁g₂ : c₁ * g₂ = g₂ * c₁ := by
    calc c₁ * g₂ = c₁ * g₁ * f := by rw [hg₂, mul_assoc]
      _ = g₁ * (c₁ * f) := by rw [hc₁g₁, mul_assoc]
      _ = g₁ * (f * c₁) := by rw [hc₁F f hf]
      _ = g₂ * c₁ := by rw [hg₂, mul_assoc]
  have hs : ρ x * ρ g₂ ∈ R := by
    rw [hg₂, map_mul, (h.kerρ f).mpr (hF.1 hf), mul_one]; exact hg₁R
  have hss := h.sw_sq_of_mem hs
  obtain ⟨h₀, hh₀⟩ := isConj_iff.mp (isConj_inv_of_rational h.pre.cfg.gc.rat g₂)
  have hη : ρ h₀ * ρ g₂ = ρ g₂ * ρ h₀ := by
    have h1 := congrArg ρ hh₀
    rw [map_mul, map_mul, map_inv, map_inv, inv_eq_of_mul_eq_one_left hss] at h1
    exact mul_inv_eq_iff_eq_mul.mp h1
  have hγs : ρ c * ρ g₂ = ρ g₂ * ρ c := by rw [<- hρc₁, <- map_mul, <- map_mul, hc₁g₂]
  have hc₁inv : c₁⁻¹ * g₂⁻¹ * c₁ = g₂⁻¹ := by
    have h1 : c₁ * g₂⁻¹ = g₂⁻¹ * c₁ := (Commute.inv_right (show Commute c₁ g₂ from hc₁g₂)).eq
    rw [mul_assoc, <- h1, inv_mul_cancel_left]
  rcases h.sw_cent_of_mem hc hc1 hcz hs hγs hη with e | e | e | e
  · exact hno h₀ ((h.kerρ h₀).mp e) hh₀
  · refine hno (g₂⁻¹ * h₀) ((h.kerρ _).mp (by rw [map_mul, map_inv, e, inv_mul_cancel])) ?_
    calc g₂⁻¹ * h₀ * g₂ * (g₂⁻¹ * h₀)⁻¹ = g₂⁻¹ * (h₀ * g₂ * h₀⁻¹) * g₂ := by
          simp only [mul_assoc, mul_inv_rev, inv_inv]
      _ = g₂⁻¹ := by rw [hh₀, inv_mul_cancel_right]
  · refine hno (c₁⁻¹ * h₀) ((h.kerρ _).mp (by
      rw [map_mul, map_inv, e, hρc₁, inv_mul_cancel])) ?_
    calc c₁⁻¹ * h₀ * g₂ * (c₁⁻¹ * h₀)⁻¹ = c₁⁻¹ * (h₀ * g₂ * h₀⁻¹) * c₁ := by
          simp only [mul_assoc, mul_inv_rev, inv_inv]
      _ = g₂⁻¹ := by rw [hh₀, hc₁inv]
  · refine hno (c₁⁻¹ * (g₂⁻¹ * h₀)) ((h.kerρ _).mp (by
      rw [map_mul, map_mul, map_inv, map_inv, e, hρc₁]
      group)) ?_
    calc c₁⁻¹ * (g₂⁻¹ * h₀) * g₂ * (c₁⁻¹ * (g₂⁻¹ * h₀))⁻¹
        = c₁⁻¹ * (g₂⁻¹ * (h₀ * g₂ * h₀⁻¹) * g₂) * c₁ := by
          simp only [mul_assoc, mul_inv_rev, inv_inv]
      _ = g₂⁻¹ := by rw [hh₀, inv_mul_cancel_right, hc₁inv]
end O8e2d

-- ===== O8e2 =====

section O8e2
variable {H K Q : Type} [Group H] [Group K] [Group Q] {x a : H} {M Z : Subgroup H} {π : H →* K}
  {ρ : H →* Q} {R : Subgroup Q}

theorem ES.false_of_swap [Finite H] [Group.IsSolvable H] (h : ES x a M Z π ρ R)
  (hd : Dbl H (x ^ 4)) {γ : Q} (hγ : γ * ρ x = ρ x * γ) (h1 : γ ≠ 1) (hz : γ ≠ ρ x) :
  False := by
 obtain ⟨c, rfl⟩ := h.surj γ; obtain ⟨F, g, hS, ⟨k, hk⟩, hgF, hgsq⟩ := h.sw_exists_F hd hγ h1 hz
 obtain ⟨u, hu3, hu1, huc, huN⟩ := h.sw_exists_u hγ hz hS
 obtain ⟨c₁, hρc₁, hc₁F, hc₁u, hc₁c₁⟩ := h.sw_exists_c₁ hγ h1 hz hS hu3 hu1 huc huN
 obtain ⟨σ, hσN, hσc, hσR⟩ :=
  h.sw_exists_σ hγ h1 hz hS hu3 hu1 huc huN hρc₁ hc₁F hc₁u hc₁c₁
 have hF := hS.fg; have hgN := mem_normalizer_of_forall_conj_mem hgF; have hqq := h.rho_sq hk
 have hcc := h.sw_sq_of_comm hγ; have hσσ := h.sw_sq_of_mem hσR
 have hσz : ρ σ * ρ x ∈ R := by
  have h2 := R.inv_mem hσR; rw [mul_inv_rev, h.qs.z_inv, inv_eq_of_mul_eq_one_left hσσ] at h2
  exact h2
 have hend : ∀ κ : H, κ = 1 ∨ κ = c₁ -> ρ (σ * κ) * ρ g ∈ R -> False := by
  intro κ hκ hτ
  obtain ⟨g₁, hg₁N, hρg₁, hg₁sq, hc₁g₁⟩ :=
   h.sw_exists_g₁ hγ hF hρc₁ hc₁F hc₁c₁ hσN hσc hσR hgN hgsq hqq hκ hτ
  exact h.sw_false_of_g₁ hγ h1 hz hF hρc₁ hc₁F hg₁N (by rw [hρg₁]; exact hσR) hg₁sq hc₁g₁
 obtain ⟨c', r', hc'z, hr', hq⟩ := h.exists_decomp (ρ g)
 rcases h.sw_cent hγ h1 hz hc'z with e1 | e1 | e1 | e1
 ·rw [e1, one_mul] at hq
  rw [hq] at hqq
  have h2 : r' = 1 := by
   have h3 := h.qs.exp r' hr'; rw [pow_succ, pow_two, hqq, one_mul] at h3; exact h3
  have hgM : g ∈ M := (h.kerρ g).mp (hq.trans h2)
  exact hgsq (by
   rw [pow_two, h.sw_ft_sq hF hgM hgN]
   exact F.one_mem)
 ·refine hend 1 (Or.inl rfl) ?_
  rw [mul_one, hq, e1, <- mul_assoc]; exact R.mul_mem hσz hr'
 ·rw [e1] at hq
  exact h.sw_false_of_gamma hγ hF hS.aF hρc₁ hc₁F hc₁c₁ hgN hgsq hr' hq hqq
 ·refine hend c₁ (Or.inr rfl) ?_
  have h2 : ρ (σ * c₁) * ρ g = ρ σ * ρ x * r' := by
   rw [map_mul, hρc₁, hq, e1]
   calc ρ σ * ρ c * (ρ x * ρ c * r') = ρ σ * (ρ c * ρ x) * ρ c * r' := by
         simp only [mul_assoc]
    _ = ρ σ * ρ x * (ρ c * ρ c) * r' := by
      rw [hγ]; simp only [mul_assoc]
    _ = ρ σ * ρ x * r' := by rw [hcc, mul_one]
  rw [h2]; exact R.mul_mem hσz hr'
theorem O8Cfg.false_of_extraspecial {H : Type} [Group H] [Finite H] [Group.IsSolvable H]
  {x a : H} (hc : O8Cfg H x a) (hd : Dbl H (x ^ 4))
  (hy : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hxO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (M : Subgroup H) (hMn : M.Normal)
  (hM : Nat.card M = 32) (haM : a ∈ M) (hyM : x ^ 2 ∈ M) (hMO : M ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  (hMc : ∀ m ∈ M, ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * m * o⁻¹ = m ∨ o * m * o⁻¹ = m * x ^ 4)
  (hMsq : ∀ m ∈ M, m ^ 2 = 1 ∨ m ^ 2 = x ^ 4)
  (hMZ : ∀ m ∈ M, (∀ n ∈ M, m * n = n * m) -> m = 1 ∨ m = x ^ 4)
  (hgen : ∀ K : Subgroup H, K.Normal -> a ∈ K -> M ≤ K) : False := by
 obtain ⟨K, Q, _, _, π, ρ, R, h⟩ :=
  hc.exists_es hy hxO M hMn hM haM hyM hMO hMc hMsq hMZ hgen
 by_cases hA : ∀ q : Q, q * ρ x = ρ x * q -> q = 1 ∨ q = ρ x
 ·exact h.false_of_centralizer hd hA
 ·push Not at hA
  obtain ⟨γ, hγ, h1, hz⟩ := hA; exact h.false_of_swap hd hγ h1 hz
end O8e2

-- ===== FlatStep3 =====

/-- `FlatH3` holds: the chain files `O8b`, `O8c`, `O8f`, `O8g` and `O8e`, …, `O8e2`. -/
theorem flatStep3 : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.H3 := by
 intro K _ _ _ y b hrat hprimes hcent hcomm hord hcen hcore hb hby hd hy g
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 have hOn : ((sSup {N₉ : Subgroup K | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup K)).Normal := normalPCore_normal 2
 have hc : O8Cfg K y b := ⟨⟨hrat, hprimes, hcent, hcomm⟩, hord, hcen,
  hcore _ (normalPCore_normal 3) (normalPCore_isPGroup 3), hb, hby⟩
 obtain ⟨N, hN, hN2, hyN⟩ := hy
 have hy' : y ^ 2 ∈ (sSup {N₉ : Subgroup K | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup K) := le_normalPCore hN hN2 hyN
 by_cases hxO : y ∈ (sSup {N₉ : Subgroup K | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup K)
 ·exact hc.normal_four_of_isPGroup
   (hc.gc.isPGroup_two hc.x_ne_one ((sSup {N₉ : Subgroup K | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup K)) (normalPCore_isPGroup 2) hxO) g
 by_contra hnn; by_cases hab : ∀ g : K, b * (g * b * g⁻¹) = g * b * g⁻¹ * b
 ·obtain ⟨B, hBn, hB, hB2, htB⟩ :=
   hc.exists_normal_eight_of_commute hy' hxO hab fun h => hnn (h g)
  exact hnn (hc.normal_four_of_normal_eight hd hy' hxO B hBn hB hB2 htB g)
 ·push Not at hab
  obtain ⟨g₀, hg₀⟩ := hab
  rcases hc.exists_shape_of_not_commute hy' hxO hg₀ with
   ⟨M, hMn, hM, haM, hyM, hMO, hMc, hMsq, hMZ, hgen⟩ |
   ⟨c, Q, hQn, hQ, hQO, hcy, hccl, hcQ, haQ, htQ, hQinv, u, hu, q, hq, huq⟩
  ·exact hc.false_of_extraspecial hd hy' hxO M hMn hM haM hyM hMO hMc hMsq hMZ hgen
  ·exact hc.false_of_central_product hy' hxO c Q hQn hQ hQO hcy hccl hcQ haQ htQ hQinv u q hu
    hq huq
end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.H3 :=
  OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.flatStep3
