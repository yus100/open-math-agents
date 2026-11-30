import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2_H1_R1

/-!
# Step `K2` of the reduction `R2.H3.R2.H1.R1`

We prove `OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2_H1_R1.H2`. Parts, in order: Prelude, Cut8Defs, MC, Counting, BR, Cfg, NC, CaseQ, Mod, ModTools, QR, Block, M8, PG, O8a, O8b, M4, Three, M4Three, O8c, O8g, O8f, Step8K2.

The file continues the module of `R2.H3.R2` in its namespace: the lemmas on module configurations are stated
for the predicate variable `Cfg` (components `Cfg.1`, `Cfg.2.1`, `Cfg.2.2`) with the instance `Cfg_def`, as
there.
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
end O8f

-- ===== Step8K2 =====

/-- `K2` holds: the chain files `O8b`, `O8c`, `O8f`, `O8g`. -/
theorem step8K2 : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2_H1_R1.H2 := by
  intro K _ _ _ y b hrat hprimes hcent hcomm hord hcen hcore hb hby hd hy hE g
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hOn : ((sSup {N₉ : Subgroup K | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup K)).Normal := normalPCore_normal 2
  have hc : O8Cfg K y b := ⟨⟨hrat, hprimes, hcent, hcomm⟩, hord, hcen,
    hcore _ (normalPCore_normal 3) (normalPCore_isPGroup 3), hb, hby⟩
  obtain ⟨N, hN, hN2, hyN⟩ := hy
  have hy' : y ^ 2 ∈ (sSup {N₉ : Subgroup K | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup K) := le_normalPCore hN hN2 hyN
  by_cases hxO : y ∈ (sSup {N₉ : Subgroup K | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup K)
  · exact hc.normal_four_of_isPGroup
      (hc.gc.isPGroup_two hc.x_ne_one ((sSup {N₉ : Subgroup K | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup K)) (normalPCore_isPGroup 2) hxO) g
  by_contra hnn
  by_cases hab : ∀ g : K, b * (g * b * g⁻¹) = g * b * g⁻¹ * b
  · obtain ⟨B, hBn, hB, hB2, htB⟩ :=
      hc.exists_normal_eight_of_commute hy' hxO hab fun h => hnn (h g)
    exact hnn (hc.normal_four_of_normal_eight hd hy' hxO B hBn hB hB2 htB g)
  · push Not at hab
    obtain ⟨g₀, hg₀⟩ := hab
    rcases hc.exists_shape_of_not_commute hy' hxO hg₀ with
      ⟨M, hMn, hM, haM, hyM, -, hMc, hMsq, hMZ, hgen⟩ |
      ⟨c, Q, hQn, hQ, hQO, hcy, hccl, hcQ, haQ, htQ, hQinv, u, hu, q, hq, huq⟩
    · rcases hE with ⟨N', hN', hN'2, hyN'⟩ | hE
      · exact hxO (le_normalPCore hN' hN'2 hyN')
      · exact hE ⟨M, hMn, hM, haM, hyM,
          fun m hm N' hN' hN'2 o ho => hMc m hm o (le_normalPCore hN' hN'2 ho), hMsq, hMZ, hgen⟩
    · exact hc.false_of_central_product hy' hxO c Q hQn hQ hQO hcy hccl hcQ haQ htQ hQinv u q hu
        hq huq

end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2_H1_R1.H2 :=
  OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.step8K2
