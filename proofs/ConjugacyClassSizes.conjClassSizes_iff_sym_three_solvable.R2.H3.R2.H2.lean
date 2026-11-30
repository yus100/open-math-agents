import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2

/-!
# Step `H2` of the reduction `R2.H3.R2`

We prove `OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.H2`. Parts, in order: Prelude, MC, Counting, BR, Roots, Top, Counting2, CaseQ, Mod, IrrS, PG, ModTools, QR, M4, Block, M8, M8TwoC5, M8Two, Cfg, NC, O1, Red, StepCommon, Three, O8a, M4Three, M4ThreeB, M4ThreeC, M4ThreeD, M4ThreeD12, M4ThreeD3, M4Base3, M4ThreeE, StepH2.

The file continues the reduction module in its namespace: the lemmas on module configurations are stated
for the predicate variable `Cfg` (components `Cfg.1`, `Cfg.2.1`, `Cfg.2.2`) with the instance `Cfg_def`, as
there; `stepH2` instantiates them with `cfg_exists`.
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
theorem isPGroup_exists_orderOf_eq_pow {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]
  (hG : IsPGroup p G) (g : G) : ∃ k : ℕ, orderOf g = p ^ k := by
 obtain ⟨m, hm⟩ := hG g
 obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hm); exact ⟨k, hk⟩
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

-- ===== Roots =====

section Roots
theorem map_ne_one_of_card_centralizer_eq_eight {G : Type} [Group G] [Fintype G]
  (h16 : 16 ∣ Nat.card G) {x : G}
  (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 8)
  {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
  (hq : Nat.card (Subgroup.centralizer ({f x} : Set Q)) = 8) : f x ≠ 1 := by
 intro e; have h1 : IsConj (1 : G) x := isConj_of_isConj_map hc f hf hq 1 (by rw [map_one, e])
 exact ne_one_of_card_centralizer_eq_eight h16 hc (isConj_one_right.mp h1)
theorem not_sq_map {G : Type} [Group G] [Fintype G]
  (h : HasDistinctConjClassSizes G) (h16 : 16 ∣ Nat.card G) {x : G}
  (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 8)
  {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
  (hq : Nat.card (Subgroup.centralizer ({f x} : Set Q)) = 8) (q : Q) : q ^ 2 ≠ f x := by
 intro hsq
 obtain ⟨u, hu⟩ : IsConj q (f x) :=
  isConj_of_pow_isConj_map h h16 hc f hf hq q 2 (hsq ▸ IsConj.refl _)
 have ho : orderOf q = orderOf (f x) := SemiconjBy.orderOf_eq _ hu
 have h8 : orderOf q ∣ 8 := by
  rw [ho, <- hc]; exact (orderOf_map_dvd f x).trans (orderOf_dvd_card_centralizer x)
 have hodd : ¬ 2 ∣ orderOf q := by
  rintro ⟨m, hm⟩; have hpos : 0 < orderOf q := Nat.pos_of_dvd_of_pos h8 (by norm_num)
  have h1 : (q ^ 2) ^ m = 1 := by rw [<- pow_mul, <- hm, pow_orderOf_eq_one]
  have h2 := orderOf_dvd_of_pow_eq_one h1; rw [hsq, <- ho, hm] at h2
  have h3 := Nat.le_of_dvd (by omega) h2
  omega
 have key : ∀ m ≤ 8, m ∣ 8 -> ¬ 2 ∣ m -> m = 1 := by decide
 have hq1 : q = 1 := orderOf_eq_one_iff.mp (key _ (Nat.le_of_dvd (by norm_num) h8) h8 hodd)
 rw [hq1, one_pow] at hsq; exact map_ne_one_of_card_centralizer_eq_eight h16 hc f hf hq hsq.symm
theorem card_normal_index_le_six_of_mem {G : Type} [Group G] [Fintype G]
  (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) (h16 : 16 ∣ Nat.card G) {x : G}
  (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 8)
  {M : Subgroup G} [M.Normal] (hx : x ∈ M) : M.index ≤ 6 := by
 have hx1 : x ≠ 1 := ne_one_of_card_centralizer_eq_eight h16 hc
 have hsub : (ConjClasses.mk x).carrier ⊆ (M : Set G) \ {1} := by
  intro y hy; obtain ⟨c, rfl⟩ := isConj_iff.mp (show IsConj x y from hy)
  refine ⟨Subgroup.Normal.conj_mem inferInstance x hx c, ?_⟩; intro e
  rw [Set.mem_singleton_iff, conj_eq_one_iff] at e; exact hx1 e
 have h1 : (ConjClasses.mk x).carrier.ncard ≤ ((M : Set G) \ {1}).ncard :=
  Set.ncard_le_ncard hsub
 rw [Set.ncard_sdiff_singleton_of_mem (show (1 : G) ∈ (M : Set G) from M.one_mem),
  <- Nat.card_coe_set_eq, <- Nat.card_coe_set_eq] at h1
 have h2 : conjClassCard (ConjClasses.mk x) ≤ Nat.card M - 1 := h1
 have h3 := conjClassCard_mk_mul_card_centralizer x; rw [hc] at h3; have h4 := M.card_mul_index
 have hMpos : 0 < Nat.card M := Nat.card_pos
 have h5 : Nat.card M * M.index < Nat.card M * 8 := by
  rw [h4, <- h3]; have : conjClassCard (ConjClasses.mk x) < Nat.card M := by omega
  omega
 have h6 : M.index < 8 := lt_of_mul_lt_mul_left h5 (Nat.zero_le _)
 have h7 : M.index ≠ 7 := by
  intro e; obtain ⟨a, b, c, hn⟩ := hs; have hd := M.index_dvd_card; rw [e, hn] at hd
  exact not_dvd_smooth (by norm_num) (by norm_num) (by norm_num) (by norm_num) a b c hd
 omega
end Roots

-- ===== Top =====

section Top
theorem index_eq_one_or_two_dvd_index_of_rational {Q : Type*} [Group Q] [Finite Q]
  (hr : (∀ (r₉ : Q) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) (N : Subgroup Q) [N.Normal] : N.index = 1 ∨ 2 ∣ N.index := by
 by_cases hnt : Nontrivial (Q ⧸ N)
 ·right
  exact two_dvd_card_of_all_real (fun q => isConj_inv_of_rational (isRational_quotient hr N) q)
 ·left
  rw [not_nontrivial_iff_subsingleton] at hnt
  exact Subgroup.index_eq_one.mpr (QuotientGroup.subgroup_eq_top_of_subsingleton N hnt)
theorem mem_of_card_eq_four {Q : Type*} [Group Q] [Finite Q] {B : Subgroup Q}
  (hb : Nat.card B = 4) {y u : Q} (hy : y ∈ B) (hu : u ∈ B) (hy1 : y ≠ 1) (hu1 : u ≠ 1)
  (huy : u ≠ y) (hy2 : y ^ 2 = 1) {v : Q} (hv : v ∈ B) :
  v = 1 ∨ v = y ∨ v = u ∨ v = y * u := by
 classical
 have hyinv : y⁻¹ = y := inv_eq_of_mul_eq_one_left (by rw [<- sq]; exact hy2)
 have hyu1 : y * u ≠ 1 := fun e => huy (by rw [<- hyinv]; exact eq_inv_of_mul_eq_one_right e)
 have hyuy : y * u ≠ y := fun e => hu1 (mul_left_cancel (e.trans (mul_one y).symm))
 have hyuu : y * u ≠ u := fun e => hy1 (mul_right_cancel (e.trans (one_mul u).symm))
 let F : Finset Q := {1, y, u, y * u}
 have hF : F.card = 4 := by
  have h1 : (1 : Q) ∉ ({y, u, y * u} : Finset Q) := by
   simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
   exact ⟨fun e => hy1 e.symm, fun e => hu1 e.symm, fun e => hyu1 e.symm⟩
  have h2 : y ∉ ({u, y * u} : Finset Q) := by
   simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
   exact ⟨fun e => huy e.symm, fun e => hyuy e.symm⟩
  have h3 : u ∉ ({y * u} : Finset Q) := by
   simp only [Finset.mem_singleton]; exact fun e => hyuu e.symm
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
   Finset.card_insert_of_notMem h3, Finset.card_singleton]
 have hsub : (F : Set Q) ⊆ (B : Set Q) := by
  intro z hz
  simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
   Set.mem_singleton_iff] at hz
  rcases hz with h | h | h | h
  ·rw [h]; exact B.one_mem
  ·rw [h]; exact hy
  ·rw [h]; exact hu
  ·rw [h]; exact B.mul_mem hy hu
 have heq : (F : Set Q) = (B : Set Q) := Set.eq_of_subset_of_ncard_le hsub (by
  rw [Set.ncard_coe_finset, hF, <- Nat.card_coe_set_eq]
  exact hb.le)
 have hvF : v ∈ (F : Set Q) := heq ▸ hv
 simpa only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
  Set.mem_singleton_iff] using hvF
theorem exists_normal_elementary_two_of_minimal {Q : Type*} [Group Q] [Finite Q]
  [Group.IsSolvable Q] {y : Q} (hy1 : y ≠ 1) (hy8 : y ^ 8 = 1)
  (hmin : ∀ N : Subgroup Q, N.Normal -> N ≠ ⊥ -> y ∈ N) :
  ∃ B : Subgroup Q, B.Normal ∧ y ∈ B ∧ (∀ a ∈ B, a ^ 2 = 1) ∧
   ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
 have hnt : Nontrivial Q := ⟨⟨y, 1, hy1⟩⟩
 obtain ⟨A, hAn, hAc, hA⟩ := exists_abelian_normal_nontrivial_of_solvable (G := Q)
 have hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := fun a ha b hb =>
  congrArg Subtype.val (isMulCommutative_iff.mp hAc (⟨a, ha⟩ : A) ⟨b, hb⟩)
 have hyA : y ∈ A := hmin A hAn hA
 let B : Subgroup Q :=
  {carrier := {a | a ∈ A ∧ a ^ 2 = 1}
   mul_mem' := by
    rintro a b ⟨ha, ha2⟩ ⟨hb, hb2⟩
    exact ⟨A.mul_mem ha hb, by
     rw [(show Commute a b from hcomm a ha b hb).mul_pow, ha2, hb2, mul_one]⟩
   one_mem' := ⟨A.one_mem, one_pow 2⟩
   inv_mem' := by
    rintro a ⟨ha, ha2⟩
    exact ⟨A.inv_mem ha, by rw [inv_pow, ha2, inv_one]⟩ }
 have hBn : B.Normal := ⟨fun a ha g =>
  ⟨hAn.conj_mem a ha.1 g, by rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩⟩
 have key : ∀ a ∈ A, a ^ 2 = 1 -> a ≠ 1 -> y ^ 2 = 1 := by
  intro a ha ha2 ha1
  have hne : B ≠ ⊥ := fun hb =>
   ha1 (Subgroup.mem_bot.mp (hb ▸ (show a ∈ B from ⟨ha, ha2⟩)))
  exact (hmin B hBn hne).2
 have hy2 : y ^ 2 = 1 := by
  by_contra h2
  have h4 : y ^ 4 = 1 := by
   by_contra h4; exact h2 (key (y ^ 4) (A.pow_mem hyA 4) (by rw [<- pow_mul]; exact hy8) h4)
  exact h2 (key (y ^ 2) (A.pow_mem hyA 2) (by rw [<- pow_mul]; exact h4) h2)
 exact ⟨B, hBn, ⟨hyA, hy2⟩, fun a ha => ha.2, fun a ha b hb => hcomm a ha.1 b hb.1⟩
theorem card_eq_two_of_central {Q : Type*} [Group Q] [Finite Q] (hr : (∀ (r₉ : Q) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) {y : Q}
  (hy1 : y ≠ 1) (hy2 : y ^ 2 = 1) (hcen : ∀ g : Q, g * y = y * g)
  (hmin : ∀ N : Subgroup Q, N.Normal -> N ≠ ⊥ -> y ∈ N) (hcard : Nat.card Q ≤ 8)
  (hsq : Nat.card Q = 8 -> ∀ q : Q, q ^ 2 ≠ y) : Nat.card Q = 2 := by
 classical
 have hoy : orderOf y = 2 := orderOf_eq_prime hy2 hy1
 have h2 : 2 ∣ Nat.card Q := hoy ▸ orderOf_dvd_natCard y
 have htot : ∀ q : Q, orderOf q * (orderOf q).totient ∣ Nat.card Q :=
  orderOf_mul_totient_dvd_card_of_rational hr
 have h6 : Nat.card Q ≠ 6 := by
  intro h6; obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := Q) 3 (by rw [h6]; norm_num)
  have hco : Commute a y := hcen a
  have ho : orderOf (a * y) = 6 := by
   rw [hco.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hoy]; norm_num), ha, hoy]
  have hd := htot (a * y); rw [ho, h6] at hd; have ht : Nat.totient 6 = 2 := by decide
  rw [ht] at hd; omega
 by_contra hne
 have h48 : Nat.card Q = 4 ∨ Nat.card Q = 8 := by
  have hpos : 0 < Nat.card Q := Nat.card_pos; obtain ⟨m, hm⟩ := h2; omega
 have hex : ∃ a : Q, a ≠ 1 ∧ a ≠ y := by
  by_contra hall
  push Not at hall
  have hinj : Function.Injective (fun a : Q => decide (a = 1)) := by
   intro a b hab; by_cases ha : a = 1
   ·by_cases hb : b = 1
    ·rw [ha, hb]
    ·simp [ha, hb] at hab
   ·by_cases hb : b = 1
    ·simp [ha, hb] at hab
    ·rw [hall a ha, hall b hb]
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hle; omega
 obtain ⟨a, ha1, hay⟩ := hex; by_cases hexp : ∀ q : Q, q ^ 2 = 1
 ·have hinv : ∀ q : Q, q⁻¹ = q := fun q =>
   inv_eq_of_mul_eq_one_left (by rw [<- sq]; exact hexp q)
  have hcomm : ∀ p q : Q, p * q = q * p := by
   intro p q; rw [<- hinv (p * q), mul_inv_rev, hinv p, hinv q]
  have hN : (Subgroup.zpowers a).Normal :=
   ⟨fun n hn g => by rw [hcomm g n, mul_inv_cancel_right]; exact hn⟩
  have hmem := hmin _ hN (by rw [Ne, Subgroup.zpowers_eq_bot]; exact ha1)
  have hcard2 : Nat.card (Subgroup.zpowers a) = 2 := by
   rw [Nat.card_zpowers]; exact orderOf_eq_prime (hexp a) ha1
  rcases eq_one_or_eq_of_mem_of_card_eq_two hcard2 (Subgroup.mem_zpowers a) ha1 hmem
   with h | h
  ·exact hy1 h
  ·exact hay h.symm
 ·push Not at hexp
  obtain ⟨q, hq⟩ := hexp; have hod : orderOf q ∣ Nat.card Q := orderOf_dvd_natCard q
  have ht := htot q
  have hq1 : orderOf q ≠ 1 := fun e => hq (by rw [orderOf_eq_one_iff.mp e, one_pow])
  have hq2 : orderOf q ≠ 2 := fun e => hq (e ▸ pow_orderOf_eq_one q)
  have ho4 : orderOf q = 4 ∧ Nat.card Q = 8 := by
   rcases h48 with h4 | h8
   ·rw [h4] at hod ht
    have key : ∀ m ≤ 4, m ∣ 4 -> m * m.totient ∣ 4 -> m = 1 ∨ m = 2 := by decide
    rcases key _ (Nat.le_of_dvd (by norm_num) hod) hod ht with h | h
    ·exact absurd h hq1
    ·exact absurd h hq2
   ·rw [h8] at hod ht
    have key : ∀ m ≤ 8, m ∣ 8 -> m * m.totient ∣ 8 -> m = 1 ∨ m = 2 ∨ m = 4 := by decide
    rcases key _ (Nat.le_of_dvd (by norm_num) hod) hod ht with h | h | h
    ·exact absurd h hq1
    ·exact absurd h hq2
    ·exact ⟨h, h8⟩
  have hidx : (Subgroup.zpowers q).index = 2 := by
   have e := (Subgroup.zpowers q).card_mul_index; rw [Nat.card_zpowers, ho4.1, ho4.2] at e; omega
  have hN := Subgroup.normal_of_index_eq_two hidx
  have hmem := hmin _ hN (by
   rw [Ne, Subgroup.zpowers_eq_bot]; rintro rfl
   exact hq (one_pow 2))
  rw [mem_zpowers_iff_mem_range_orderOf, ho4.1] at hmem
  obtain ⟨k, hk, hky⟩ := Finset.mem_image.mp hmem; have hk4 := Finset.mem_range.mp hk
  have hky' : q ^ k = y := hky; have hq4 : q ^ 4 = 1 := ho4.1 ▸ pow_orderOf_eq_one q
  interval_cases k
  ·exact hy1 (by rw [<- hky', pow_zero])
  ·exact hq (by rw [<- hy2, <- hky', pow_one])
  ·exact hsq ho4.2 q hky'
  ·apply hq
   calc q ^ 2 = q ^ 4 * q ^ 2 := by rw [hq4, one_mul]
    _ = (q ^ 3) ^ 2 := by rw [<- pow_add, <- pow_mul]
    _ = 1 := by rw [hky', hy2]
theorem top_numeric (b c n i k : ℕ) (e : b * i = n * c) (hbc : b ∣ c) (hc8 : c ≤ 8)
  (hc0 : 0 < c) (hb2 : b = 2 ^ k) (hnb : n + 1 ≤ b) (hn2 : 2 ≤ n) (hi : i = 1 ∨ 2 ∣ i)
  (hN2 : ∀ j, n * c ≠ 2 ^ j) : (b = 8 ∧ c = 8 ∧ n = 6) ∨ (b = 4 ∧ c = 8 ∧ n = 3) := by
 have hb8 : b ≤ 8 := (Nat.le_of_dvd hc0 hbc).trans hc8
 have hk : k ≤ 3 := by
  by_contra hk; have h16 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at h16; omega
 obtain ⟨m, hm⟩ := hbc; have p3 := hN2 3; have p4 := hN2 4; have p5 := hN2 5; norm_num at p3 p4 p5
 interval_cases k
 ·norm_num at hb2
  omega
 ·norm_num at hb2
  omega
 ·norm_num at hb2
  subst hb2; have hm12 : m = 1 ∨ m = 2 := by omega
  have hn3 : n = 2 ∨ n = 3 := by omega
  rcases hm12 with rfl | rfl <;> rcases hn3 with rfl | rfl <;> subst hm <;> omega
 ·norm_num at hb2
  subst hb2; have hm1 : m = 1 := by omega
  subst hm1; subst hm; have hn7 : n ≤ 7 := by omega
  interval_cases n <;> omega
theorem card_eq_two_of_minimal_normal {Q : Type*} [Group Q] [Finite Q] [Group.IsSolvable Q]
  (hr : (∀ (r₉ : Q) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) {y : Q} (hy1 : y ≠ 1) (hy8 : y ^ 8 = 1)
  (hcy : Nat.card (Subgroup.centralizer ({y} : Set Q)) ≤ 8)
  (hmin : ∀ N : Subgroup Q, N.Normal -> N ≠ ⊥ -> y ∈ N)
  (hsq : Nat.card (Subgroup.centralizer ({y} : Set Q)) = 8 -> ∀ q : Q, q ^ 2 ≠ y) :
  Nat.card Q = 2 := by
 classical
 have hnt : Nontrivial Q := ⟨⟨y, 1, hy1⟩⟩
 obtain ⟨B, hBn, hyB, hB2, hBc⟩ := exists_normal_elementary_two_of_minimal hy1 hy8 hmin
 have hy2 := hB2 y hyB; have hcls := conjClassCard_mk_mul_card_centralizer y
 by_cases hcen : ∀ g : Q, g * y = y * g
 ·have htop : Subgroup.centralizer ({y} : Set Q) = ⊤ := by
   rw [eq_top_iff]; intro g _; exact Subgroup.mem_centralizer_singleton_iff.mpr (hcen g)
  have hcQ : Nat.card (Subgroup.centralizer ({y} : Set Q)) = Nat.card Q := by
   rw [htop, Subgroup.card_top]
  exact card_eq_two_of_central hr hy1 hy2 hcen hmin (hcQ ▸ hcy)
   (fun h8 => hsq (hcQ.trans h8))
 ·exfalso
  have hZ : Subgroup.center Q = ⊥ := by
   by_contra hZ; exact hcen (fun g => Subgroup.mem_center_iff.mp (hmin _ inferInstance hZ) g)
  have hBC : B ≤ Subgroup.centralizer ({y} : Set Q) := fun a ha =>
   Subgroup.mem_centralizer_singleton_iff.mpr (hBc a ha y hyB)
  have hbc : Nat.card B ∣ Nat.card (Subgroup.centralizer ({y} : Set Q)) :=
   Subgroup.card_dvd_of_le hBC
  have hBp : IsPGroup 2 B := fun a =>
   ⟨1, by rw [pow_one]; exact Subtype.ext (hB2 a a.2)⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hBp; have h1B : (1 : Q) ∈ (B : Set Q) := B.one_mem
  have hclsB : (ConjClasses.mk y).carrier ⊆ (B : Set Q) \ {1} := by
   intro z hz; obtain ⟨g, rfl⟩ := isConj_iff.mp (show IsConj y z from hz)
   exact ⟨hBn.conj_mem y hyB g,
    fun e => hy1 (conj_eq_one_iff.mp (Set.mem_singleton_iff.mp e))⟩
  have hBpos : 0 < Nat.card B := Nat.card_pos
  have hnpos : 0 < conjClassCard (ConjClasses.mk y) := Nat.pos_of_ne_zero (fun h0 => by
   rw [h0, zero_mul] at hcls
   exact Nat.card_pos.ne' hcls.symm)
  have hnb : conjClassCard (ConjClasses.mk y) + 1 ≤ Nat.card B := by
   have h1 := Set.ncard_le_ncard hclsB
   rw [Set.ncard_sdiff_singleton_of_mem h1B, <- Nat.card_coe_set_eq,
    <- Nat.card_coe_set_eq] at h1
   have h2 : conjClassCard (ConjClasses.mk y) ≤ Nat.card B - 1 := h1; omega
  have hn2 : 2 ≤ conjClassCard (ConjClasses.mk y) := by
   by_contra hlt; have hn1 : conjClassCard (ConjClasses.mk y) = 1 := by omega
   rw [hn1, one_mul] at hcls; have htop := Subgroup.eq_top_of_card_eq _ hcls
   exact hcen (fun g => Subgroup.mem_centralizer_singleton_iff.mp
    (htop ▸ Subgroup.mem_top g))
  have hi := index_eq_one_or_two_dvd_index_of_rational hr B; have hbi := B.card_mul_index
  have hN2 : ∀ j, conjClassCard (ConjClasses.mk y) *
    Nat.card (Subgroup.centralizer ({y} : Set Q)) ≠ 2 ^ j := by
   intro j hj; have hp : IsPGroup 2 Q := IsPGroup.of_card (hcls.symm.trans hj)
   have hlt := hp.bot_lt_center; rw [hZ] at hlt; exact lt_irrefl _ hlt
  obtain ⟨hb, hc, hn⟩ | ⟨hb, hc, hn⟩ := top_numeric _ _ _ _ k (hbi.trans hcls.symm) hbc hcy
   Nat.card_pos hk hnb hn2 hi hN2
  ·
   have hD : (((B : Set Q) \ {1}) \ (ConjClasses.mk y).carrier).ncard = 1 := by
    rw [Set.ncard_sdiff hclsB, Set.ncard_sdiff_singleton_of_mem h1B, <- Nat.card_coe_set_eq,
     <- Nat.card_coe_set_eq]
    change Nat.card B - 1 - conjClassCard (ConjClasses.mk y) = 1; omega
   obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hD
   have hwD : w ∈ ((B : Set Q) \ {1}) \ (ConjClasses.mk y).carrier :=
    hw ▸ Set.mem_singleton w
   obtain ⟨⟨hwB, hw1⟩, hwc⟩ := hwD
   have hwcen : w ∈ Subgroup.center Q := by
    rw [Subgroup.mem_center_iff]; intro g
    have hg : g * w * g⁻¹ ∈ ((B : Set Q) \ {1}) \ (ConjClasses.mk y).carrier := by
     refine ⟨⟨hBn.conj_mem w hwB g, fun e => hw1 (conj_eq_one_iff.mp e)⟩,
      fun hmem => hwc ?_⟩
     exact (show IsConj y (g * w * g⁻¹) from hmem).trans
      (isConj_iff.mpr ⟨g⁻¹, by group⟩)
    rw [hw] at hg; exact mul_inv_eq_iff_eq_mul.mp (Set.mem_singleton_iff.mp hg)
   rw [hZ, Subgroup.mem_bot] at hwcen; exact hw1 (Set.mem_singleton_iff.mpr hwcen)
  ·
   have hsq' := hsq hc
   have hZle : Subgroup.centralizer (B : Set Q) ≤ Subgroup.centralizer ({y} : Set Q) :=
    fun g hg => Subgroup.mem_centralizer_singleton_iff.mpr
     (Subgroup.mem_centralizer_iff.mp hg y hyB).symm
   have hex : ∃ τ ∈ Subgroup.centralizer ({y} : Set Q), ∃ u ∈ B, τ * u ≠ u * τ := by
    by_contra hall
    push Not at hall
    have hZB : Subgroup.centralizer (B : Set Q) = Subgroup.centralizer ({y} : Set Q) := by
     refine le_antisymm hZle (fun g hg => ?_)
     rw [Subgroup.mem_centralizer_iff]; intro u hu; exact (hall g hg u hu).symm
    have hCn : (Subgroup.centralizer ({y} : Set Q)).Normal :=
     hZB ▸ normal_centralizer_of_normal B
    have hCi := index_eq_one_or_two_dvd_index_of_rational hr
     (Subgroup.centralizer ({y} : Set Q))
    have hci := (Subgroup.centralizer ({y} : Set Q)).card_mul_index; rw [<- hcls, hc, hn] at hci
    omega
   obtain ⟨τ, hτC, u, huB, hτu⟩ := hex
   have hτy : τ * y = y * τ := Subgroup.mem_centralizer_singleton_iff.mp hτC
   have hu1 : u ≠ 1 := by
    rintro rfl; exact hτu (by rw [mul_one, one_mul])
   have huy : u ≠ y := by
    rintro rfl; exact hτu hτy
   have hmem4 : ∀ v ∈ B, v = 1 ∨ v = y ∨ v = u ∨ v = y * u := fun v hv =>
    mem_of_card_eq_four hb hyB huB hy1 hu1 huy hy2 hv
   have hu2 := hB2 u huB
   have hv : τ * u * τ⁻¹ = y * u := by
    rcases hmem4 _ (hBn.conj_mem u huB τ) with h | h | h | h
    ·exact absurd (conj_eq_one_iff.mp h) hu1
    ·exfalso
     apply huy; have h' : τ * u = y * τ := mul_inv_eq_iff_eq_mul.mp h; rw [<- hτy] at h'
     exact mul_left_cancel h'
    ·exact absurd (mul_inv_eq_iff_eq_mul.mp h) hτu
    ·exact h
   have hτu' : τ * u = y * u * τ := mul_inv_eq_iff_eq_mul.mp hv
   have hτ2u : τ ^ 2 * u = u * τ ^ 2 := by
    calc τ ^ 2 * u = τ * (τ * u) := by rw [sq, mul_assoc]
     _ = τ * y * u * τ := by rw [hτu']; simp only [mul_assoc]
     _ = y * (τ * u) * τ := by rw [hτy]; simp only [mul_assoc]
     _ = y * y * u * (τ * τ) := by rw [hτu']; simp only [mul_assoc]
     _ = u * τ ^ 2 := by rw [<- sq, hy2, one_mul, <- sq]
   have hτ2y : τ ^ 2 * y = y * τ ^ 2 := (Commute.pow_left (show Commute τ y from hτy) 2).eq
   have hτ2B : τ ^ 2 ∈ B := by
    have hBZ : B ≤ Subgroup.centralizer (B : Set Q) := fun a ha =>
     Subgroup.mem_centralizer_iff.mpr (fun w hw => hBc w hw a ha)
    have hτZ : τ ∉ Subgroup.centralizer (B : Set Q) := fun hmem =>
     hτu (Subgroup.mem_centralizer_iff.mp hmem u huB).symm
    have hτ2Z : τ ^ 2 ∈ Subgroup.centralizer (B : Set Q) := by
     rw [Subgroup.mem_centralizer_iff]; intro w hw; rcases hmem4 w hw with h | h | h | h
     ·rw [h, one_mul, mul_one]
     ·rw [h]; exact hτ2y.symm
     ·rw [h]; exact hτ2u.symm
     ·rw [h, mul_assoc, <- hτ2u, <- mul_assoc, <- hτ2y, mul_assoc]
    have hcZ : Nat.card (Subgroup.centralizer (B : Set Q)) = 4 := by
     have d1 : Nat.card B ∣ Nat.card (Subgroup.centralizer (B : Set Q)) :=
      Subgroup.card_dvd_of_le hBZ
     have d2 : Nat.card (Subgroup.centralizer (B : Set Q)) ∣
       Nat.card (Subgroup.centralizer ({y} : Set Q)) := Subgroup.card_dvd_of_le hZle
     have hne8 : Nat.card (Subgroup.centralizer (B : Set Q)) ≠ 8 := fun e =>
      hτZ ((Subgroup.eq_of_le_of_card_ge hZle (by rw [e, hc])) ▸ hτC)
     rw [hb] at d1; rw [hc] at d2
     have key : ∀ m ≤ 8, 4 ∣ m -> m ∣ 8 -> m ≠ 8 -> m = 4 := by decide
     exact key _ (Nat.le_of_dvd (by norm_num) d2) d1 d2 hne8
    have hBZeq : B = Subgroup.centralizer (B : Set Q) :=
     Subgroup.eq_of_le_of_card_ge hBZ (by rw [hcZ, hb])
    exact (SetLike.ext_iff.mp hBZeq (τ ^ 2)).mpr hτ2Z
   have hττ : τ * τ ^ 2 = τ ^ 2 * τ := (Commute.pow_right (Commute.refl τ) 2).eq
   rcases hmem4 _ hτ2B with h | h | h | h
   ·apply hsq' (u * τ)
    calc (u * τ) ^ 2 = u * (τ * u) * τ := by rw [sq]; simp only [mul_assoc]
     _ = u * y * u * (τ * τ) := by rw [hτu']; simp only [mul_assoc]
     _ = y * (u * u) * τ ^ 2 := by rw [hBc u huB y hyB, sq]; simp only [mul_assoc]
     _ = y := by rw [h, mul_one, <- sq, hu2, mul_one]
   ·exact hsq' τ h
   ·rw [h] at hττ
    exact hτu hττ
   ·rw [h] at hττ
    apply hτu; apply mul_left_cancel (a := y)
    calc y * (τ * u) = τ * (y * u) := by rw [<- mul_assoc, <- hτy, mul_assoc]
     _ = y * u * τ := hττ
     _ = y * (u * τ) := mul_assoc _ _ _
theorem exists_maximal_normal_not_mem {G : Type*} [Group G] [Finite G] {x : G} :
  ∀ (d : ℕ) (M : Subgroup G), M.Normal -> x ∉ M -> Nat.card G - Nat.card M ≤ d →
   ∃ K : Subgroup G, K.Normal ∧ M ≤ K ∧ x ∉ K ∧
    ∀ K' : Subgroup G, K'.Normal -> K ≤ K' -> x ∉ K' -> K' = K := by
 intro d
 induction d with
 | zero =>
  intro M _ hx hd; have htop : M = ⊤ := Subgroup.eq_top_of_le_card _ (by omega)
  exact absurd (htop ▸ Subgroup.mem_top x) hx
 | succ d ih =>
  intro M hM hx hd; by_cases hmax : ∀ K' : Subgroup G, K'.Normal -> M ≤ K' -> x ∉ K' -> K' = M
  ·exact ⟨M, hM, le_refl M, hx, hmax⟩
  ·push Not at hmax
   obtain ⟨K', hK'n, hle, hx', hne⟩ := hmax
   have hlt : Nat.card M < Nat.card K' := by
    by_contra hge; exact hne (Subgroup.eq_of_le_of_card_ge hle (by omega)).symm
   have hK'le : Nat.card K' ≤ Nat.card G :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card K')
   obtain ⟨K, hKn, hK'K, hxK, hKmax⟩ := ih K' hK'n hx' (by omega)
   exact ⟨K, hKn, hle.trans hK'K, hxK, hKmax⟩
theorem exists_index_two_not_mem {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]
  (h : HasDistinctConjClassSizes G) (h16 : 16 ∣ Nat.card G) {x : G}
  (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 8)
  {M : Subgroup G} [hM : M.Normal] (hxM : x ∉ M) :
  ∃ K : Subgroup G, K.Normal ∧ M ≤ K ∧ x ∉ K ∧ K.index = 2 := by
 obtain ⟨K, hKn, hMK, hxK, hmaxK⟩ :=
  exists_maximal_normal_not_mem (Nat.card G - Nat.card M) M hM hxM (le_refl _)
 refine ⟨K, hKn, hMK, hxK, ?_⟩
 have hf : Function.Surjective (QuotientGroup.mk' K) := QuotientGroup.mk'_surjective K
 have hy1 : QuotientGroup.mk' K x ≠ 1 := fun e => hxK ((QuotientGroup.eq_one_iff x).mp e)
 have hx8 : x ^ 8 = 1 := by
  have hd := orderOf_dvd_card_centralizer x; rw [hc] at hd; exact orderOf_dvd_iff_pow_eq_one.mp hd
 have hy8 : QuotientGroup.mk' K x ^ 8 = 1 := by rw [<- map_pow, hx8, map_one]
 have hcy : Nat.card (Subgroup.centralizer ({QuotientGroup.mk' K x} : Set (G ⧸ K))) ≤ 8 :=
  hc ▸ card_centralizer_quotient_le K x
 have hmin : ∀ N : Subgroup (G ⧸ K), N.Normal -> N ≠ ⊥ -> QuotientGroup.mk' K x ∈ N := by
  intro N hN hNb; by_contra hxN
  have hcomap : N.comap (QuotientGroup.mk' K) = K :=
   hmaxK (N.comap (QuotientGroup.mk' K)) (hN.comap _) (by
    intro k hk; rw [Subgroup.mem_comap]
    have hk1 : QuotientGroup.mk' K k = 1 := (QuotientGroup.eq_one_iff k).mpr hk; rw [hk1]
    exact N.one_mem) hxN
  apply hNb; rw [eq_bot_iff]; intro q hq; obtain ⟨g, rfl⟩ := hf q
  have hg : g ∈ N.comap (QuotientGroup.mk' K) := hq; rw [hcomap] at hg
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hg)
 have hr : (∀ (r₉ : (G ⧸ K)) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)) := isRational_quotient (isRational_of_ah h) K
 exact card_eq_two_of_minimal_normal hr hy1 hy8 hcy hmin
  (fun h8 q => not_sq_map h h16 hc (QuotientGroup.mk' K) hf h8 q)
theorem commutator_le_of_index_two {G : Type*} [Group G] {K : Subgroup G} (hK : K.index = 2) :
  commutator G ≤ K := by
 have hKn := Subgroup.normal_of_index_eq_two hK; rw [commutator_def, Subgroup.commutator_le]
 intro a _ b _; rw [commutatorElement_def, Subgroup.mul_mem_iff_of_index_two hK, K.inv_mem_iff]
 refine ⟨fun hab => ?_, fun hb => hKn.conj_mem b hb a⟩
 have h1 := hKn.conj_mem _ hab a⁻¹; have e : a⁻¹ * (a * b * a⁻¹) * a⁻¹⁻¹ = b := by group
 rwa [e] at h1
theorem map_not_mem_commutator {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]
  (h : HasDistinctConjClassSizes G) (h16 : 16 ∣ Nat.card G) {x : G}
  (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 8)
  {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f) (hfx : f x ≠ 1) :
  f x ∉ commutator Q := by
 intro hx
 obtain ⟨K, -, hkerK, hxK, hK2⟩ := exists_index_two_not_mem h h16 hc (M := f.ker)
  (fun hm => hfx (MonoidHom.mem_ker.mp hm))
 have hmap : commutator Q = (commutator G).map f := by
  rw [commutator_def, commutator_def, Subgroup.map_commutator,
   Subgroup.map_top_of_surjective f hf]
 rw [hmap] at hx; obtain ⟨c, hcG, hcx⟩ := Subgroup.mem_map.mp hx
 have hcK : c ∈ K := commutator_le_of_index_two hK2 hcG
 have hker : x * c⁻¹ ∈ f.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, hcx, mul_inv_cancel]
 have hmem := K.mul_mem (hkerK hker) hcK; rw [inv_mul_cancel_right] at hmem; exact hxK hmem
end Top

-- ===== Counting2 =====

section Counting2
theorem card_lt_of_centralizer_multiples {G : Type*} [Group G] [Fintype G]
  (h : HasDistinctConjClassSizes G) (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c)
  (S : Finset G) {d : ℕ} (hd : 0 < d)
  (hS : ∀ g ∈ S, d ∣ Nat.card (Subgroup.centralizer ({g} : Set G))) :
  4 * d * S.card < 15 * Nat.card G := by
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
  obtain ⟨m₁, e₁⟩ := hS g₁ hg₁; obtain ⟨m₂, e₂⟩ := hS g₂ hg₂; change κ g₁ / d = κ g₂ / d at e
  change κ g₁ = d * m₁ at e₁; change κ g₂ = d * m₂ at e₂
  rw [e₁, e₂, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd] at e; rw [e₁, e₂, e]
 have hsub : t.image (fun k : ℕ => k / d) ⊆ n.divisors := by
  intro m hm; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hk; obtain ⟨m, e⟩ := hS g hg; change κ g = d * m at e
  rw [e, Nat.mul_div_cancel_left _ hd, Nat.mem_divisors]
  exact ⟨(Dvd.intro_left d e.symm).trans (hκdvd g), hn0⟩
 have hsum : ∑ k ∈ t, (1 : ℚ) / k =
   ∑ m ∈ t.image (fun k : ℕ => k / d), (1 : ℚ) / d * ((1 : ℚ) / m) := by
  rw [Finset.sum_image hinj]; apply Finset.sum_congr rfl; intro k hk
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hk; obtain ⟨m, e⟩ := hS g hg; change κ g = d * m at e
  rw [e, Nat.mul_div_cancel_left _ hd, Nat.cast_mul, one_div_mul_one_div]
 have hσ : (ArithmeticFunction.sigma 1 n : ℚ) / n < 15 / 4 := by
  rw [div_lt_div_iff₀ hnq (by norm_num)]
  have hb := sigma_bound a b c; rw [<- hn] at hb
  have h' : ((4 * ArithmeticFunction.sigma 1 n : ℕ) : ℚ) < ((15 * n : ℕ) : ℚ) := by
   exact_mod_cast hb
  push_cast at h'; linarith
 have hbound : ∑ k ∈ t, (1 : ℚ) / k ≤ (1 : ℚ) / d * ((ArithmeticFunction.sigma 1 n : ℚ) / n) := by
  rw [hsum, <- Finset.mul_sum, <- sum_inv_divisors n hn0]
  exact mul_le_mul_of_nonneg_left
   (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)
 have hcard : (S.card : ℚ) ≤ (n : ℚ) * ∑ k ∈ t, (1 : ℚ) / k := by
  rw [Finset.card_eq_sum_card_fiberwise (f := κ) (s := S) (t := t)
   (fun x hx => Finset.mem_coe.mpr (Finset.mem_image_of_mem κ (Finset.mem_coe.mp hx))),
   Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum hfib
 have hfinal : (4 : ℚ) * d * S.card < 15 * n := by
  have h1 : (S.card : ℚ) ≤ (n : ℚ) * ((1 : ℚ) / d * ((ArithmeticFunction.sigma 1 n : ℚ) / n)) :=
   hcard.trans (mul_le_mul_of_nonneg_left hbound hnq.le)
  have h2 : (d : ℚ) * S.card ≤ (n : ℚ) * ((ArithmeticFunction.sigma 1 n : ℚ) / n) := by
   have h3 := mul_le_mul_of_nonneg_left h1 hdq.le
   have h4 : (d : ℚ) * ((n : ℚ) * ((1 : ℚ) / d * ((ArithmeticFunction.sigma 1 n : ℚ) / n))) =
     (n : ℚ) * ((ArithmeticFunction.sigma 1 n : ℚ) / n) := by
    field_simp
   rw [h4] at h3; exact h3
  have h5 : (n : ℚ) * ((ArithmeticFunction.sigma 1 n : ℚ) / n) < (n : ℚ) * (15 / 4) :=
   mul_lt_mul_of_pos_left (by linarith) hnq
  linarith
 exact_mod_cast hfinal
theorem card_orderOf_dvd_eight_lt {G : Type} [Group G] [Fintype G]
  (h : HasDistinctConjClassSizes G) (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c)
  {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f) :
  32 * Nat.card {q : Q // 8 ∣ orderOf q} < 15 * Nat.card Q := by
 classical
 let S : Finset G := Finset.univ.filter (fun g => 8 ∣ orderOf (f g))
 have hS := card_lt_of_centralizer_multiples h hs S (d := 8) (by norm_num) (by
  intro g hg; have hg' : 8 ∣ orderOf (f g) := (Finset.mem_filter.mp hg).2
  exact hg'.trans ((orderOf_map_dvd f g).trans (orderOf_dvd_card_centralizer g)))
 have hcard : S.card = Nat.card f.ker * Nat.card {q : Q // 8 ∣ orderOf q} := by
  exact (Nat.subtype_card S (fun x => by simp [S])).symm.trans
   (card_preimage_of_surjective f hf {q : Q | 8 ∣ orderOf q})
 have hG : Nat.card G = Nat.card f.ker * Nat.card Q := by
  have h1 := card_preimage_of_surjective f hf (Set.univ : Set Q)
  rw [Set.preimage_univ, Nat.card_congr (Equiv.Set.univ G), Nat.card_congr (Equiv.Set.univ Q)]
   at h1
  exact h1
 rw [hcard, hG] at hS; have hk : 0 < Nat.card f.ker := Nat.card_pos
 refine lt_of_mul_lt_mul_left (a := Nat.card f.ker) ?_ (Nat.zero_le _); linarith
end Counting2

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

-- ===== M4 =====

section M4
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end M4

-- ===== Cfg =====

def ModCfgX (H : Type) [Group H] (V : Type) [CommGroup V] (act : H →* MulAut V) (x : H) : Prop :=
 Cfg.1 H V act x ∧
 (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f →
  Nat.card (Subgroup.centralizer ({f x} : Set Q)) = 8 →
  ∀ (q : Q) (k : ℕ), IsConj (q ^ k) (f x) -> IsConj q (f x)) ∧
 (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f -> f x ≠ 1 -> f x ∉ commutator Q) ∧
 (∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f →
  32 * Nat.card {q : Q // 8 ∣ orderOf q} < 15 * Nat.card Q) ∧
 (∀ M : Subgroup H, M.Normal -> x ∈ M -> M.index ≤ 6)
-- ===== NC =====

section NC
theorem ModCfgX.not_mem_commutator {H : Type} [Group H] {V : Type} [CommGroup V]
  {act : H →* MulAut V} {x : H} (hcfg : ModCfgX (Cfg := Cfg) H V act x) : x ∉ commutator H := by
 unfold ModCfgX at hcfg; obtain ⟨hM, -, hX3, -, -⟩ := hcfg
 exact hX3 H (MonoidHom.id H) Function.surjective_id (ModCfg.out hM).2.2.2.2.2.1
theorem ModCfgX.isPGroup_two_of_mem_normal {H : Type} [Group H] [Finite H] {V : Type}
  [CommGroup V] {act : H →* MulAut V} {x : H} (hcfg : ModCfgX (Cfg := Cfg) H V act x) (M : Subgroup H)
  [M.Normal] (hM : IsPGroup 2 M) (hxM : x ∈ M) : IsPGroup 2 H := by
 have hx' := hcfg.not_mem_commutator; unfold ModCfgX at hcfg; have hMc := hcfg.1
 exact isPGroup_two_of_mem_normal_two_subgroup (ModCfg.out hMc).2.2.1 (ModCfg.out hMc).2.1 (ModCfg.out hMc).2.2.2.2.2.2.2.2.1 hx' M hM hxM
theorem ModCfgX.not_mem_normal_two_subgroup_of_three_dvd {H : Type} [Group H] [Finite H]
  {V : Type} [CommGroup V] {act : H →* MulAut V} {x : H} (hcfg : ModCfgX (Cfg := Cfg) H V act x)
  (h3 : 3 ∣ Nat.card H) (M : Subgroup H) (hMn : M.Normal) (hM : IsPGroup 2 M) : x ∉ M := by
 intro hxM; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hcfg.isPGroup_two_of_mem_normal M hM hxM); rw [hn] at h3
 exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3) (by decide)
end NC

-- ===== StepCommon =====

/-- **The extended configuration, rebuilt from the hypotheses of the two steps.** The arguments are
the binders of `H1` and `H2` in order (without the minimality hypothesis), followed by `π x ≠ 1`. -/
theorem modCfgX_of_surjective {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]
  (h : HasDistinctConjClassSizes G)
  (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) (h3600 : 3600 ∣ Nat.card G) (x : G)
  (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 8)
  (H : Type) [Group H] [Finite H] (π : G →* H) (hπ : Function.Surjective π)
  (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card H -> p = 2 ∨ p = 3)
  (V : Type) [CommGroup V] [Finite V] (act : H →* MulAut V) (hinj : Function.Injective act)
  (h5 : ∀ v : V, v ^ 5 = 1) (hfpf : ∀ v : V, act (π x) v = v -> v = 1)
  (hRAT : ∀ (h : H) (v : V), act h v = v -> ∀ k : ℕ, k.Coprime (orderOf h) -> ∀ l : ℕ,
   l.Coprime 5 -> ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l)
  (hx1 : π x ≠ 1) : ModCfgX (Cfg := Cfg) H V act (π x) := by
 have h16 : 16 ∣ Nat.card G := Dvd.dvd.trans (by norm_num) h3600
 unfold ModCfgX
 refine ⟨modCfg_of_surjective h hs h3600 x hc H π hπ hprimes V act hinj h5 hfpf hRAT hx1,
  ?_, ?_, ?_, ?_⟩
 ·intro Q _ f hf hq q k hqk
  exact isConj_of_pow_isConj_map h h16 hc (f.comp π) (hf.comp hπ) hq q k hqk
 ·intro Q _ f hf hfx
  exact map_not_mem_commutator h h16 hc (f.comp π) (hf.comp hπ) hfx
 ·intro Q _ f hf
  exact card_orderOf_dvd_eight_lt h hs (f.comp π) (hf.comp hπ)
 ·intro M hM hxM
  have hMn : (M.comap π).Normal := hM.comap π
  have hidx := card_normal_index_le_six_of_mem hs h16 hc (M := M.comap π)
   (Subgroup.mem_comap.mpr hxM)
  rwa [Subgroup.index_comap_of_surjective M hπ] at hidx
-- ===== Three =====

section Three
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

theorem act_eq_inv_of_sq_fixed (hfpf : ∀ v : V, act x v = v -> v = 1) {v : V}
  (hv : act (x ^ 2) v = v) : act x v = v⁻¹ := by
 have hfix : act x (v * act x v) = v * act x v := by
  rw [map_mul, <- act_mul_apply, <- pow_two, hv, mul_comm]
 exact eq_inv_of_mul_eq_one_right (hfpf _ hfix)
theorem act_sq_eq_inv_of_blocks (hfpf : ∀ v : V, act x v = v -> v = 1) (hx4 : x ^ 4 = 1)
  (U₁ U₂ : Subgroup V) (hd : ∀ v ∈ U₁, v ∈ U₂ -> v = 1) (hx12 : ∀ v ∈ U₁, act x v ∈ U₂)
  (hz : ∀ v ∈ U₁, act (x ^ 2) v ∈ U₁) {v : V} (hv : v ∈ U₁) : act (x ^ 2) v = v⁻¹ := by
 have hu : v * act (x ^ 2) v ∈ U₁ := U₁.mul_mem hv (hz v hv)
 have hfix : act (x ^ 2) (v * act (x ^ 2) v) = v * act (x ^ 2) v := by
  rw [map_mul, <- act_mul_apply, <- pow_add, hx4, act_one_apply, mul_comm]
 have h1 := act_eq_inv_of_sq_fixed hfpf hfix
 have h2 : (v * act (x ^ 2) v)⁻¹ ∈ U₂ := h1 ▸ hx12 _ hu; have h3 := hd _ (U₁.inv_mem hu) h2
 exact eq_inv_of_mul_eq_one_right (inv_eq_one.mp h3)
theorem eq_of_fixed_inverted {V : Type*} [CommGroup V] (h5 : ∀ v : V, v ^ 5 = 1) (φ : MulAut V)
  {A B C D : V} (hA : φ A = A) (hB : φ B = B⁻¹) (hC : φ C = C) (hD : φ D = D⁻¹)
  (h : A * B = C * D) : A = C ∧ B = D := by
 have h2 := congrArg φ h; rw [map_mul, map_mul, hA, hB, hC, hD] at h2
 have hsq : A * A = C * C := by
  calc A * A = (A * B) * (A * B⁻¹) := by rw [mul_mul_mul_comm, mul_inv_cancel, mul_one]
   _ = (C * D) * (C * D⁻¹) := by rw [h, h2]
   _ = C * C := by rw [mul_mul_mul_comm, mul_inv_cancel, mul_one]
 have h6 : ∀ u : V, u = (u * u) ^ 3 := fun u => by
  rw [<- pow_two, <- pow_mul]; exact (pow_six_eq_self (h5 u)).symm
 have hAC : A = C := (h6 A).trans ((congrArg (· ^ 3) hsq).trans (h6 C).symm); rw [hAC] at h
 exact ⟨hAC, mul_left_cancel h⟩
theorem M4Base.false_of_normal_four_moved [Finite H] (h : Cfg.2.1 H V act x s) {e : H}
  (he2 : e ^ 2 = 1) (hne : x * e * x⁻¹ ≠ e) (hcomm : e * (x * e * x⁻¹) = x * e * x⁻¹ * e)
  (hn : ∀ g : H, g * e * g⁻¹ = e ∨ g * e * g⁻¹ = x * e * x⁻¹ ∨
   g * e * g⁻¹ = e * (x * e * x⁻¹)) : False := by
 have hinj := ModCfg.injective (M4Base.cfg h); have h5 := ModCfg.pow_five (M4Base.cfg h)
 have hx4 := M4Base.pow_four h; obtain ⟨e', he'⟩ : ∃ e' : H, e' = x * e * x⁻¹ := ⟨_, rfl⟩
 rw [<- he'] at hne hcomm hn
 have hee : e * e = 1 := by
  rw [<- pow_two]; exact he2
 have he'e' : e' * e' = 1 := by rw [he', <- pow_two, conj_pow, he2, mul_one, mul_inv_cancel]
 have hne23 : ∀ u : V, u ≠ 1 -> u ^ 2 ≠ u ^ 3 := fun u hu e1 =>
  hu (eq_one_of_pow_eq_pow_of_pow_five (h5 u) (m := 2) (n := 3) (by decide) e1)
 have hinvne : ∀ u : V, u ≠ 1 -> u⁻¹ ≠ u := fun u hu e1 =>
  hu (eq_one_of_inv_eq_self_of_pow_five (h5 u) e1)
 have hxe' : x * e' * x⁻¹ = e := by
  have hx2 : (x * x) * e * (x * x)⁻¹ = x * e' * x⁻¹ := by
   rw [he']; group
  rcases hn (x * x) with h1 | h1 | h1
  ·rw [<- hx2, h1]
  ·exfalso
   rw [hx2] at h1; apply hne
   calc e' = x⁻¹ * (x * e' * x⁻¹) * x := by group
    _ = x⁻¹ * e' * x := by rw [h1]
    _ = x⁻¹ * (x * e * x⁻¹) * x := by rw [he']
    _ = e := by group
  ·exfalso
   rw [hx2] at h1
   have h2 : x * (x * e' * x⁻¹) * x⁻¹ = e := by
    rw [h1]
    calc x * (e * e') * x⁻¹ = (x * e * x⁻¹) * (x * e' * x⁻¹) := by group
     _ = e' * (e * e') := by rw [<- he', h1]
     _ = e := by rw [hcomm, <- mul_assoc, he'e', one_mul]
   have h3 : (x * x * x) * e * (x * x * x)⁻¹ = e := by
    calc (x * x * x) * e * (x * x * x)⁻¹ = x * (x * (x * e * x⁻¹) * x⁻¹) * x⁻¹ := by group
     _ = x * (x * e' * x⁻¹) * x⁻¹ := by rw [<- he']
     _ = e := h2
   have h4 : x * x * x = x⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; have h5' := hx4
    rw [pow_succ, pow_succ, pow_succ, pow_one] at h5'; exact h5'
   rw [h4] at h3; apply hne; rw [he']
   calc x * e * x⁻¹ = x * (x⁻¹ * e * x⁻¹⁻¹) * x⁻¹ := by rw [h3]
    _ = e := by group
 have hex : e * x = x * e' := (mul_inv_eq_iff_eq_mul.mp hxe').symm
 have he'x : e' * x = x * e := by
  rw [he']; group
 have hE : ∀ v : V, act e (act e v) = v := fun v => by
  rw [<- act_mul_apply, hee, act_one_apply]
 have hE' : ∀ v : V, act e' (act e' v) = v := fun v => by
  rw [<- act_mul_apply, he'e', act_one_apply]
 have hcv : ∀ v : V, act e (act e' v) = act e' (act e v) := fun v => by
  rw [<- act_mul_apply, hcomm, act_mul_apply]
 have hxs1 : ∀ v : V, act e (act x v) = act x (act e' v) := fun v => by
  rw [<- act_mul_apply, hex, act_mul_apply]
 have hxs2 : ∀ v : V, act e' (act x v) = act x (act e v) := fun v => by
  rw [<- act_mul_apply, he'x, act_mul_apply]
 have hconj : ∀ (g t : H) (v : V), act (g * t * g⁻¹) (act g v) = act g (act t v) :=
  fun g t v => act_conj_apply act g t v
 obtain ⟨a, ha1, hea, he'a⟩ : ∃ a : V, a ≠ 1 ∧ act e a = a ∧ act e' a = a⁻¹ := by
  by_contra hno
  have hno' : ∀ a : V, act e a = a -> act e' a = a⁻¹ -> a = 1 := fun a h1 h2 => by
   by_contra ha; exact hno ⟨a, ha, h1, h2⟩
  have c1 : ∀ v : V, act e' (v * act e v) = v * act e v := by
   intro v; obtain ⟨u, hu0⟩ : ∃ u : V, u = v * act e v := ⟨_, rfl⟩
   have hu : act e u = u := by rw [hu0, map_mul, hE, mul_comm]
   have h1 := hno' (u * (act e' u)⁻¹)
    (by rw [map_mul, map_inv, hcv, hu]) (by rw [map_mul, map_inv, hE', mul_inv_rev, inv_inv])
   rw [<- hu0]; exact (mul_inv_eq_one.mp h1).symm
  have c2 : ∀ v : V, act e (v * act e' v) = v * act e' v := by
   intro v; obtain ⟨u, hu0⟩ : ∃ u : V, u = v * act e' v := ⟨_, rfl⟩
   have hu : act e' u = u := by rw [hu0, map_mul, hE', mul_comm]
   obtain ⟨b, hb⟩ : ∃ b : V, b = u * (act e u)⁻¹ := ⟨_, rfl⟩
   have hb1 : act e' b = b := by rw [hb, map_mul, map_inv, <- hcv, hu]
   have hb2 : act e b = b⁻¹ := by rw [hb, map_mul, map_inv, hE, mul_inv_rev, inv_inv]
   have h1 := hno' (act x⁻¹ b)
    (by
     have e1 : e * x⁻¹ = x⁻¹ * e' := by
      rw [he']; group
     rw [<- act_mul_apply, e1, act_mul_apply, hb1])
    (by
     have e1 : e' * x⁻¹ = x⁻¹ * e := by
      rw [<- hxe']; group
     rw [<- act_mul_apply, e1, act_mul_apply, hb2, map_inv])
   have hb0 : b = 1 := (act x⁻¹).injective (h1.trans (map_one _).symm); rw [hb] at hb0
   rw [<- hu0]; exact (mul_inv_eq_one.mp hb0).symm
  apply hne; apply hinj; apply MulEquiv.ext; intro v; have h1 := c1 v; have h2 := c2 v
  rw [map_mul] at h1 h2; rw [hcv] at h2
  have hsq : act e' v * act e' v = act e v * act e v := by
   have h3 : (act e' v * act e' (act e v)) * (v * act e' v) =
     (v * act e v) * (act e v * act e' (act e v)) := by rw [h1, h2]
   have h4 : (act e' v * act e' v) * (v * act e' (act e v)) =
     (act e v * act e v) * (v * act e' (act e v)) := by
    calc (act e' v * act e' v) * (v * act e' (act e v))
      = (act e' v * act e' (act e v)) * (v * act e' v) := by ac_rfl
     _ = (v * act e v) * (act e v * act e' (act e v)) := h3
     _ = (act e v * act e v) * (v * act e' (act e v)) := by ac_rfl
   exact mul_right_cancel h4
  have h6 : ∀ u : V, u = (u * u) ^ 3 := fun u => by
   rw [<- pow_two, <- pow_mul]; exact (pow_six_eq_self (h5 u)).symm
  exact (h6 _).trans ((congrArg (· ^ 3) hsq).trans (h6 _).symm)
 have hx2e : x ^ 2 * e = e * x ^ 2 := by
  rw [pow_two, mul_assoc, <- he'x, <- mul_assoc, <- hex, mul_assoc]
 have hx2e' : x ^ 2 * e' = e' * x ^ 2 := by
  rw [pow_two, mul_assoc, <- hex, <- mul_assoc, <- he'x, mul_assoc]
 have hW : ∀ v : V, act e v = v -> act e' v = v⁻¹ -> act (x ^ 2) v = v⁻¹ := by
  intro v h1 h2
  have hu1 : act e (v * act (x ^ 2) v) = v * act (x ^ 2) v := by
   rw [map_mul, <- act_mul_apply, <- hx2e, act_mul_apply, h1]
  have hfix : act (x ^ 2) (v * act (x ^ 2) v) = v * act (x ^ 2) v := by
   rw [map_mul, <- act_mul_apply, <- pow_add, hx4, act_one_apply, mul_comm]
  have h3 := act_eq_inv_of_sq_fixed (fun w hw => M4Base.fpf h hw) hfix
  have hu2 : act e' (v * act (x ^ 2) v) = (v * act (x ^ 2) v)⁻¹ := by
   rw [map_mul, <- act_mul_apply, <- hx2e', act_mul_apply, h2, map_inv, mul_inv]
  have h4 : act e (act x (v * act (x ^ 2) v)) = (act x (v * act (x ^ 2) v))⁻¹ := by
   rw [hxs1, hu2, map_inv]
  rw [h3, map_inv, hu1, inv_inv] at h4
  exact eq_inv_of_mul_eq_one_right
   (eq_one_of_inv_eq_self_of_pow_five (h5 _) h4)
 obtain ⟨f, hf⟩ : ∃ f : H, f = x * s := ⟨_, rfl⟩
 have hfx : f * x = x * f := by rw [hf, mul_assoc, M4Base.s_comm h, <- mul_assoc]
 have hkey : ∀ a : V, a ≠ 1 -> act e a = a -> act e' a = a⁻¹ →
   (act f a = a ^ 2 ∨ act f a = a ^ 3) ∧ f * e = e * f := by
  intro a ha1 hea he'a; obtain ⟨xa, hxa⟩ : ∃ xa : V, xa = act x a := ⟨_, rfl⟩
  have hexa : act e xa = xa⁻¹ := by rw [hxa, hxs1, he'a, map_inv]
  have he'xa : act e' xa = xa := by rw [hxa, hxs2, hea]
  have hxxa : act x xa = a⁻¹ := by
   rw [hxa, <- act_mul_apply, <- pow_two]; exact hW a hea he'a
  have hxa1 : xa ≠ 1 := fun e1 => ha1 ((act x).injective ((hxa.symm.trans e1).trans
   (map_one _).symm))
  have hτa : act (e' * x) a = xa := by rw [act_mul_apply, <- hxa, he'xa]
  have hτxa : act (e' * x) xa = a := by rw [act_mul_apply, hxxa, map_inv, he'a, inv_inv]
  have hτv : act (e' * x) (a * xa) = a * xa := by rw [map_mul, hτa, hτxa, mul_comm]
  obtain ⟨c, hc, hcv'⟩ := ModCfg.exists_conj_pow_act_pow (M4Base.cfg h) hτv (k := 1) (Nat.coprime_one_left _)
   (l := 2) (by decide)
  rw [pow_one] at hc; have hcτ : c * (e' * x) = (e' * x) * c := mul_inv_eq_iff_eq_mul.mp hc
  rw [map_mul, mul_pow] at hcv'
  obtain ⟨c', hc'τ, hc'a, hc'xa⟩ : ∃ c' : H, c' * (e' * x) = (e' * x) * c' ∧
    act c' a = a ^ 2 ∧ act c' xa = xa ^ 2 := by
   rcases hn c with h1 | h1 | h1
   ·have hA : act e (act c a) = act c a := by rw [<- h1, hconj, hea]
    have hB : act e (act c xa) = (act c xa)⁻¹ := by rw [<- h1, hconj, hexa, map_inv]
    obtain ⟨e1, e2⟩ := eq_of_fixed_inverted h5 (act e) hA hB
     (by rw [map_pow, hea]) (by rw [map_pow, hexa, inv_pow]) hcv'
    exact ⟨c, hcτ, e1, e2⟩
   ·have hA : act e' (act c a) = act c a := by rw [<- h1, hconj, hea]
    have hB : act e' (act c xa) = (act c xa)⁻¹ := by rw [<- h1, hconj, hexa, map_inv]
    obtain ⟨e1, e2⟩ := eq_of_fixed_inverted h5 (act e') hA hB
     (show act e' (xa ^ 2) = xa ^ 2 by rw [map_pow, he'xa])
     (show act e' (a ^ 2) = (a ^ 2)⁻¹ by rw [map_pow, he'a, inv_pow])
     (hcv'.trans (mul_comm _ _))
    refine ⟨c * (e' * x), by rw [<- mul_assoc (e' * x) c, <- hcτ], ?_, ?_⟩
    ·rw [act_mul_apply, hτa, e2]
    ·rw [act_mul_apply, hτxa, e1]
   ·exfalso
    have hA : act (e * e') (act c a) = act c a := by rw [<- h1, hconj, hea]
    have hB : act (e * e') (act c xa) = (act c xa)⁻¹ := by rw [<- h1, hconj, hexa, map_inv]
    have hD : act (e * e') (a ^ 2 * xa ^ 2) = (a ^ 2 * xa ^ 2)⁻¹ := by
     rw [act_mul_apply, map_mul, map_pow, map_pow, he'a, he'xa, map_mul, map_pow, map_pow,
      map_inv, hea, hexa, mul_inv, inv_pow, inv_pow]
    obtain ⟨e1, -⟩ := eq_of_fixed_inverted h5 (act (e * e')) hA hB (map_one _) hD
     (hcv'.trans (one_mul _).symm)
    exact ha1 ((act c).injective (e1.trans (map_one _).symm))
  have ha2 : a ^ 2 ≠ 1 := fun e1 =>
   ha1 (eq_one_of_pow_eq_pow_of_pow_five (h5 a) (m := 2) (n := 0) (by decide)
    (e1.trans (pow_zero a).symm))
  have hxa2 : xa ^ 2 ≠ 1 := fun e1 =>
   hxa1 (eq_one_of_pow_eq_pow_of_pow_five (h5 xa) (m := 2) (n := 0) (by decide)
    (e1.trans (pow_zero xa).symm))
  have hc'e : c' * e * c'⁻¹ = e := by
   have hfix : ∀ t : H, c' * e * c'⁻¹ = t -> act t (a ^ 2) = a ^ 2 := fun t ht => by
    rw [<- ht, <- hc'a, hconj, hea]
   rcases hn c' with h1 | h1 | h1
   ·exact h1
   ·exfalso
    have h2 := hfix _ h1; rw [map_pow, he'a, inv_pow] at h2; exact hinvne _ ha2 h2
   ·exfalso
    have h2 := hfix _ h1
    rw [act_mul_apply, map_pow, he'a, inv_pow, map_inv, map_pow, hea] at h2
    exact hinvne _ ha2 h2
  have hc'e' : c' * e' * c'⁻¹ = e' := by
   have hfix : ∀ t : H, c' * e' * c'⁻¹ = t -> act t (xa ^ 2) = xa ^ 2 := fun t ht => by
    rw [<- ht, <- hc'xa, hconj, he'xa]
   have hcx : (c' * x) * e * (c' * x)⁻¹ = c' * e' * c'⁻¹ := by
    rw [he']; group
   rcases hn (c' * x) with h1 | h1 | h1
   ·exfalso
    have h2 := hfix _ (hcx.symm.trans h1); rw [map_pow, hexa, inv_pow] at h2
    exact hinvne _ hxa2 h2
   ·exact hcx.symm.trans h1
   ·exfalso
    have h2 := hfix _ (hcx.symm.trans h1)
    rw [act_mul_apply, map_pow, he'xa, map_pow, hexa, inv_pow] at h2; exact hinvne _ hxa2 h2
  have hc'x : c' * x = x * c' := by
   have h1 : c' * e' = e' * c' := mul_inv_eq_iff_eq_mul.mp hc'e'
   have h2 : e' * (c' * x) = e' * (x * c') := by
    rw [<- mul_assoc, <- h1, mul_assoc, hc'τ, mul_assoc]
   exact mul_left_cancel h2
  have hc'ecomm : c' * e = e * c' := mul_inv_eq_iff_eq_mul.mp hc'e
  have hxne : x * e ≠ e * x := fun e1 => hne (by
   rw [he', e1, mul_inv_cancel_right])
  obtain ⟨i, hi, e1 | e1⟩ := M4Base.mem_centralizer_cases h hc'x
  ·exfalso
   rw [e1] at hc'a hc'ecomm; interval_cases i
   ·rw [pow_zero, act_one_apply] at hc'a
    exact ha1 (eq_one_of_pow_eq_pow_of_pow_five (h5 a) (m := 1) (n := 2) (by decide)
     ((pow_one a).trans hc'a))
   ·rw [pow_one] at hc'ecomm
    exact hxne hc'ecomm
   ·rw [hW a hea he'a] at hc'a
    exact ha1 (eq_one_of_pow_eq_pow_of_pow_five (h5 a) (m := 4) (n := 2) (by decide)
     ((inv_eq_pow_four (h5 a)).symm.trans hc'a))
   ·have h3 : x ^ 3 = x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [<- pow_succ]; exact hx4)
    rw [h3] at hc'ecomm; apply hxne
    calc x * e = x * (e * x⁻¹) * x := by group
     _ = x * (x⁻¹ * e) * x := by rw [hc'ecomm]
     _ = e * x := by group
  ·have hsq : ∀ t : H, t * t = 1 -> act t a = a ^ 2 -> False := by
    intro t ht hta; have h1 : act t (act t a) = a := by rw [<- act_mul_apply, ht, act_one_apply]
    rw [hta, map_pow, hta, <- pow_mul] at h1
    exact ha1 (eq_one_of_pow_eq_pow_of_pow_five (h5 a) (m := 2 * 2) (n := 1) (by decide)
     (h1.trans (pow_one a).symm))
   interval_cases i
   ·exfalso
    rw [pow_zero, one_mul] at e1; exact hsq s (M4Base.s_mul_s h) (e1 ▸ hc'a)
   ·rw [pow_one, <- hf] at e1
    rw [e1] at hc'a hc'ecomm; exact ⟨Or.inl hc'a, hc'ecomm⟩
   ·exfalso
    exact hsq (x ^ 2 * s) (by rw [M4Base.pow_mul_s_sq h]; exact M4Base.sq_mul_sq h) (e1 ▸ hc'a)
   ·have h3 : x ^ 3 * s = f⁻¹ := by
     apply eq_inv_of_mul_eq_one_left
     rw [hf, mul_assoc, <- mul_assoc s, M4Base.s_comm h, mul_assoc, M4Base.s_mul_s h, mul_one, <- pow_succ]
     exact hx4
    rw [e1, h3] at hc'a hc'ecomm; refine ⟨Or.inr (act_eq_cube_of_act_inv_eq_sq (h5 a) hc'a), ?_⟩
    calc f * e = f * (e * f⁻¹) * f := by group
     _ = f * (f⁻¹ * e) * f := by rw [hc'ecomm]
     _ = e * f := by group
 have hfe : f * e = e * f := (hkey a ha1 hea he'a).2
 have hfe' : f * e' = e' * f := by
  rw [he']
  calc f * (x * e * x⁻¹) = x * (f * e) * x⁻¹ := by
        rw [<- mul_assoc, <- mul_assoc, hfx]; simp only [mul_assoc]
   _ = x * e * x⁻¹ * f := by
     have e1 : f * x⁻¹ = x⁻¹ * f := by
      calc f * x⁻¹ = x⁻¹ * (x * f) * x⁻¹ := by group
       _ = x⁻¹ * (f * x) * x⁻¹ := by rw [hfx]
       _ = x⁻¹ * f := by group
     rw [hfe, mul_assoc, mul_assoc, mul_assoc, e1]; simp only [mul_assoc]
 obtain ⟨l, hl, hlam⟩ : ∃ l : ℕ, (l = 2 ∨ l = 3) ∧
   ∀ v : V, act e v = v -> act e' v = v⁻¹ -> act f v = v ^ l := by
  by_cases h2 : ∀ v : V, act e v = v -> act e' v = v⁻¹ -> act f v = v ^ 2
  ·exact ⟨2, Or.inl rfl, h2⟩
  ·refine ⟨3, Or.inr rfl, ?_⟩
   have h2' : ∃ b : V, act e b = b ∧ act e' b = b⁻¹ ∧ act f b ≠ b ^ 2 := by
    by_contra hcon; apply h2; intro v hv1 hv2; by_contra hv3; exact hcon ⟨v, hv1, hv2, hv3⟩
   obtain ⟨b, hb1, hb2, hb3⟩ := h2'
   have hb0 : b ≠ 1 := fun e1 => hb3 (by rw [e1, map_one, one_pow])
   have hfb : act f b = b ^ 3 := ((hkey b hb0 hb1 hb2).1).resolve_left hb3; intro v hv1 hv2
   by_cases hv0 : v = 1
   ·rw [hv0, map_one, one_pow]
   ·rcases (hkey v hv0 hv1 hv2).1 with hfv | hfv
    ·exfalso
     have hvb1 : act e (v * b) = v * b := by rw [map_mul, hv1, hb1]
     have hvb2 : act e' (v * b) = (v * b)⁻¹ := by rw [map_mul, hv2, hb2, mul_inv]
     have hfvb : act f (v * b) = v ^ 2 * b ^ 3 := by rw [map_mul, hfv, hfb]
     by_cases hvb0 : v * b = 1
     ·have hbv : b = v⁻¹ := eq_inv_of_mul_eq_one_right hvb0
      rw [hbv, map_inv, hfv, inv_pow] at hfb; exact hne23 v hv0 (inv_injective hfb)
     ·rcases (hkey _ hvb0 hvb1 hvb2).1 with h3 | h3
      ·rw [hfvb, mul_pow] at h3
       exact hne23 b hb0 (mul_left_cancel h3).symm
      ·rw [hfvb, mul_pow] at h3
       exact hne23 v hv0 (mul_right_cancel h3)
    ·exact hfv
 have hll : ∀ w : V, w ≠ 1 -> w ^ (l * l) ≠ w := by
  intro w hw e1; rcases hl with rfl | rfl
  ·exact hw (eq_one_of_pow_eq_pow_of_pow_five (h5 w) (m := 2 * 2) (n := 1) (by decide)
    (e1.trans (pow_one w).symm))
  ·exact hw (eq_one_of_pow_eq_pow_of_pow_five (h5 w) (m := 3 * 3) (n := 1) (by decide)
    (e1.trans (pow_one w).symm))
 have hlam' : ∀ q : V, act e q = q⁻¹ -> act e' q = q -> act f q = q ^ l := by
  intro q hq1 hq2
  have e1 : e * x⁻¹ = x⁻¹ * e' := by
   rw [he']; group
  have e2 : e' * x⁻¹ = x⁻¹ * e := by
   rw [<- hxe']; group
  have h1 := hlam (act x⁻¹ q) (by rw [<- act_mul_apply, e1, act_mul_apply, hq2])
   (by rw [<- act_mul_apply, e2, act_mul_apply, hq1, map_inv])
  have h2 : act f q = act x (act f (act x⁻¹ q)) := by
   rw [<- act_mul_apply, <- act_mul_apply, <- hfx, mul_assoc, mul_inv_cancel, mul_one]
  rw [h2, h1, map_pow, <- act_mul_apply, mul_inv_cancel, act_one_apply]
 have hlamB : ∀ w : V, act (e * e') w = w⁻¹ -> act f w = w ^ l := by
  intro w hw; obtain ⟨p, q, hp, hq, hpq⟩ := exists_fixed_inverted_decomposition act h5 hee w
  have he'w : act e' w = p⁻¹ * q := by
   have h1 : act e (act (e * e') w) = act e' w := by
    rw [<- act_mul_apply, <- mul_assoc, hee, one_mul]
   rw [<- h1, hw, map_inv, hpq, map_mul, hp, hq, mul_inv, inv_inv]
  rw [hpq, map_mul] at he'w
  obtain ⟨e1, e2⟩ := eq_of_fixed_inverted h5 (act e)
   (show act e (act e' p) = act e' p by rw [hcv, hp])
   (show act e (act e' q) = (act e' q)⁻¹ by rw [hcv, hq, map_inv])
   (show act e p⁻¹ = p⁻¹ by rw [map_inv, hp]) hq he'w
  rw [hpq, map_mul, hlam p hp e1, hlam' q hq e2, mul_pow]
 obtain ⟨xa, hxa⟩ : ∃ xa : V, xa = act x a := ⟨_, rfl⟩
 have hexa : act e xa = xa⁻¹ := by rw [hxa, hxs1, he'a, map_inv]
 have he'xa : act e' xa = xa := by rw [hxa, hxs2, hea]
 have hxa1 : xa ≠ 1 := fun e1 => ha1 ((act x).injective ((hxa.symm.trans e1).trans
  (map_one _).symm))
 obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_inv_of_rational (ModCfg.isRational (M4Base.cfg h)) f)
 have hfin : ∀ w₀ : V, w₀ ≠ 1 -> act f w₀ = w₀ ^ l -> act (e * e') (act g w₀) = (act g w₀)⁻¹ →
   False := by
  intro w₀ hw₀ hfw₀ hB; have h1 := hlamB _ hB
  have h2 : act f⁻¹ (act g w₀) = (act g w₀) ^ l := by
   rw [<- hg, hconj, hfw₀, map_pow]
  have h3 : act f (act f⁻¹ (act g w₀)) = act g w₀ := by
   rw [<- act_mul_apply, mul_inv_cancel, act_one_apply]
  rw [h2, map_pow, h1, <- pow_mul] at h3
  exact hll _ (fun e1 => hw₀ ((act g).injective (e1.trans (map_one _).symm))) h3
 have hgx : (g * x) * e * (g * x)⁻¹ = g * e' * g⁻¹ := by
  rw [he']; group
 have hBa : ∀ t : H, g * e' * g⁻¹ = t -> act t (act g a) = (act g a)⁻¹ := fun t ht => by
  rw [<- ht, hconj, he'a, map_inv]
 rcases hn g with h1 | h1 | h1
 ·
  have hA : act e (act g a) = act g a := by rw [<- h1, hconj, hea]
  refine hfin a ha1 (hlam a hea he'a) ?_; rcases hn (g * x) with h2 | h2 | h2
  ·exfalso
   have h3 : g * e * g⁻¹ = g * e' * g⁻¹ := h1.trans (h2.symm.trans hgx)
   have h4 : e = e' := by
    calc e = g⁻¹ * (g * e * g⁻¹) * g := by group
     _ = g⁻¹ * (g * e' * g⁻¹) * g := by rw [h3]
     _ = e' := by group
   exact hne h4.symm
  ·rw [act_mul_apply, hBa _ (hgx.symm.trans h2), map_inv, hA]
  ·exact hBa _ (hgx.symm.trans h2)
 ·
  have hA : act e' (act g a) = act g a := by rw [<- h1, hconj, hea]
  refine hfin a ha1 (hlam a hea he'a) ?_; rcases hn (g * x) with h2 | h2 | h2
  ·rw [act_mul_apply, hA]
   exact hBa _ (hgx.symm.trans h2)
  ·exfalso
   have h3 : g * e * g⁻¹ = g * e' * g⁻¹ := h1.trans (h2.symm.trans hgx)
   have h4 : e = e' := by
    calc e = g⁻¹ * (g * e * g⁻¹) * g := by group
     _ = g⁻¹ * (g * e' * g⁻¹) * g := by rw [h3]
     _ = e' := by group
   exact hne h4.symm
  ·exact hBa _ (hgx.symm.trans h2)
 ·
  refine hfin xa hxa1 (hlam' xa hexa he'xa) ?_; rw [<- h1, hconj, hexa, map_inv]
theorem conj_mul_cases_of_normal_four {G : Type*} [Group G] {a b : G} (ha : a * a = 1)
  (hb : b * b = 1) (hab : a * b = b * a) (hne : a ≠ b)
  (hna : ∀ h : G, h * a * h⁻¹ = a ∨ h * a * h⁻¹ = b ∨ h * a * h⁻¹ = a * b)
  (hnb : ∀ h : G, h * b * h⁻¹ = b ∨ h * b * h⁻¹ = a * b ∨ h * b * h⁻¹ = a) (h : G) :
  h * (a * b) * h⁻¹ = a * b ∨ h * (a * b) * h⁻¹ = b ∨ h * (a * b) * h⁻¹ = a := by
 have hc : h * (a * b) * h⁻¹ = (h * a * h⁻¹) * (h * b * h⁻¹) := by group
 have hinj : h * a * h⁻¹ ≠ h * b * h⁻¹ := fun e => hne (by
  calc a = h⁻¹ * (h * a * h⁻¹) * h := by group
   _ = h⁻¹ * (h * b * h⁻¹) * h := by rw [e]
   _ = b := by group)
 rw [hc]; rcases hna h with h1 | h1 | h1 <;> rcases hnb h with h2 | h2 | h2
 ·left
  rw [h1, h2]
 ·right
  left; rw [h1, h2, <- mul_assoc, ha, one_mul]
 ·exact absurd (h1.trans h2.symm) hinj
 ·exact absurd (h1.trans h2.symm) hinj
 ·right
  right; rw [h1, h2, hab, <- mul_assoc, hb, one_mul]
 ·left
  rw [h1, h2, hab]
 ·right
  right; rw [h1, h2, mul_assoc, hb, mul_one]
 ·exact absurd (h1.trans h2.symm) hinj
 ·right
  left; rw [h1, h2, hab, mul_assoc, ha, mul_one]
theorem exists_joint_decomposition (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1) {a b : H}
  (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a) (v : V) :
  ∃ p₁ p₂ p₃ p₄ : V, (act a p₁ = p₁ ∧ act b p₁ = p₁) ∧ (act a p₂ = p₂ ∧ act b p₂ = p₂⁻¹) ∧
   (act a p₃ = p₃⁻¹ ∧ act b p₃ = p₃) ∧ (act a p₄ = p₄⁻¹ ∧ act b p₄ = p₄⁻¹) ∧
   v = p₁ * p₂ * p₃ * p₄ := by
 have hcv : ∀ w : V, act a (act b w) = act b (act a w) := fun w => by
  rw [<- act_mul_apply, hab, act_mul_apply]
 obtain ⟨p, q, hp, hq, hpq⟩ := exists_fixed_inverted_decomposition act h5 ha v
 obtain ⟨p₁, p₂, hp₁, hp₂, hp12⟩ := exists_fixed_inverted_decomposition act h5 hb p
 obtain ⟨q₁, q₂, hq₁, hq₂, hq12⟩ := exists_fixed_inverted_decomposition act h5 hb q
 have hP : act a p₁ * act a p₂ = p₁ * p₂ := by rw [<- map_mul, <- hp12, hp]
 obtain ⟨e1, e2⟩ := eq_of_fixed_inverted h5 (act b)
  (show act b (act a p₁) = act a p₁ by rw [<- hcv, hp₁])
  (show act b (act a p₂) = (act a p₂)⁻¹ by rw [<- hcv, hp₂, map_inv]) hp₁ hp₂ hP
 have hQ : act a q₁ * act a q₂ = q₁⁻¹ * q₂⁻¹ := by rw [<- map_mul, <- hq12, hq, hq12, mul_inv]
 obtain ⟨e3, e4⟩ := eq_of_fixed_inverted h5 (act b)
  (show act b (act a q₁) = act a q₁ by rw [<- hcv, hq₁])
  (show act b (act a q₂) = (act a q₂)⁻¹ by rw [<- hcv, hq₂, map_inv])
  (show act b q₁⁻¹ = q₁⁻¹ by rw [map_inv, hq₁])
  (show act b q₂⁻¹ = q₂⁻¹⁻¹ by rw [map_inv, hq₂]) hQ
 exact ⟨p₁, p₂, q₁, q₂, ⟨e1, hp₁⟩, ⟨e2, hp₂⟩, ⟨e3, hq₁⟩, ⟨e4, hq₂⟩,
  by rw [hpq, hp12, hq12, <- mul_assoc]⟩
theorem M4Base.false_of_conj_sq_eq_s [Finite H] (h : Cfg.2.1 H V act x s)
  (hirr : ∀ W : Subgroup V, (∀ (g : H) (w : V), w ∈ W -> act g w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (hn : ∀ g : H, g * s * g⁻¹ = s ∨ g * s * g⁻¹ = x ^ 2 * s ∨ g * s * g⁻¹ = x ^ 2)
  (hn' : ∀ g : H, g * x ^ 2 * g⁻¹ = x ^ 2 ∨ g * x ^ 2 * g⁻¹ = s ∨ g * x ^ 2 * g⁻¹ = x ^ 2 * s)
  {u : H} (hu : u * x ^ 2 * u⁻¹ = s) : False := by
 have hinj := ModCfg.injective (M4Base.cfg h); have h5 := ModCfg.pow_five (M4Base.cfg h)
 obtain ⟨z, hz⟩ : ∃ z : H, z = x ^ 2 := ⟨_, rfl⟩; rw [<- hz] at hn hn' hu
 have hzz : z * z = 1 := by
  rw [hz]; exact M4Base.sq_mul_sq h
 have hss := M4Base.s_mul_s h
 have hzs : z * s = s * z := by
  rw [hz]; exact (M4Base.s_comm_pow h 2).symm
 have hzx : z * x = x * z := by rw [hz, pow_two, mul_assoc]
 have hsc := M4Base.s_comm h
 have hzne : z ≠ s := fun e => M4Base.hsx h (by
  rw [<- e, hz]
  exact Subgroup.npow_mem_zpowers x 2)
 have hnt := conj_mul_cases_of_normal_four hzz hss hzs hzne hn' hn
 have hzsx : (z * s) * x = x * (z * s) := by rw [mul_assoc, hsc, <- mul_assoc, hzx, mul_assoc]
 obtain ⟨x', hx'⟩ : ∃ x' : H, x' = u * x * u⁻¹ := ⟨_, rfl⟩
 have hx'2 : x' * x' = s := by
  rw [hx', <- hu, hz, pow_two]; group
 have hcz : ∀ g : H, (g * z * g⁻¹) * x = x * (g * z * g⁻¹) := fun g => by
  rcases hn' g with e | e | e <;> rw [e]
  ·exact hzx
  ·exact hsc
  ·exact hzsx
 have hcs : ∀ g : H, (g * s * g⁻¹) * x = x * (g * s * g⁻¹) := fun g => by
  rcases hn g with e | e | e <;> rw [e]
  ·exact hsc
  ·exact hzsx
  ·exact hzx
 have hx'z : x' * z = z * x' := by
  have e := hcz u⁻¹; rw [inv_inv] at e; rw [hx']
  calc u * x * u⁻¹ * z = u * (x * (u⁻¹ * z * u)) * u⁻¹ := by group
   _ = u * ((u⁻¹ * z * u) * x) * u⁻¹ := by rw [e]
   _ = z * (u * x * u⁻¹) := by group
 have hx's : x' * s = s * x' := by
  have e := hcs u⁻¹; rw [inv_inv] at e; rw [hx']
  calc u * x * u⁻¹ * s = u * (x * (u⁻¹ * s * u)) * u⁻¹ := by group
   _ = u * ((u⁻¹ * s * u) * x) * u⁻¹ := by rw [e]
   _ = s * (u * x * u⁻¹) := by group
 have hfpf' : ∀ v : V, act x' v = v -> v = 1 := fun v hv => by
  have h1 : act x (act u⁻¹ v) = act u⁻¹ v := by
   have e : x * u⁻¹ = u⁻¹ * x' := by
    rw [hx']; group
   rw [<- act_mul_apply, e, act_mul_apply, hv]
  exact (act u⁻¹).injective ((M4Base.fpf h h1).trans (map_one _).symm)
 have hWx : ∀ v : V, act z v = v -> act x v = v⁻¹ := fun v hv =>
  act_eq_inv_of_sq_fixed (fun w hw => M4Base.fpf h hw) (by
   rw [<- hz]
   exact hv)
 have hWx' : ∀ v : V, act s v = v -> act x' v = v⁻¹ := fun v hv =>
  act_eq_inv_of_sq_fixed hfpf' (by
   rw [pow_two, hx'2]
   exact hv)
 have hxx'z : ∀ v : V, act z v = v -> act (x * x') v = act (x' * x) v := fun v hv => by
  have h1 : act z (act x' v) = act x' v := by rw [<- act_mul_apply, <- hx'z, act_mul_apply, hv]
  rw [act_mul_apply, act_mul_apply, hWx _ h1, hWx v hv, map_inv]
 have hxx's : ∀ v : V, act s v = v -> act (x * x') v = act (x' * x) v := fun v hv => by
  have h1 : act s (act x v) = act x v := by rw [<- act_mul_apply, hsc, act_mul_apply, hv]
  rw [act_mul_apply, act_mul_apply, hWx' _ h1, hWx' v hv, map_inv]
 have hnc : x * x' ≠ x' * x := fun e => by
  obtain ⟨i, -, e1 | e1⟩ := M4Base.mem_centralizer_cases h e.symm
  ·apply M4Base.hsx h
   rw [<- hx'2, e1, <- pow_add]; exact Subgroup.npow_mem_zpowers x _
  ·apply M4Base.hsx h
   rw [<- hx'2, e1, M4Base.pow_mul_s_sq h, <- pow_add]; exact Subgroup.npow_mem_zpowers x _
 obtain ⟨v₀, hv₀z, hv₀s, hv₀⟩ : ∃ v₀ : V, act z v₀ = v₀⁻¹ ∧ act s v₀ = v₀⁻¹ ∧ v₀ ≠ 1 := by
  by_contra hno; apply hnc; apply hinj; apply MulEquiv.ext; intro v
  obtain ⟨p₁, p₂, p₃, p₄, ⟨h1z, -⟩, ⟨h2z, -⟩, ⟨-, h3s⟩, ⟨h4z, h4s⟩, hv⟩ :=
   exists_joint_decomposition act h5 hzz hss hzs v
  have hp4 : p₄ = 1 := by
   by_contra h4; exact hno ⟨p₄, h4z, h4s, h4⟩
  have e : ∀ φ : MulAut V, φ (p₁ * p₂ * p₃) = φ p₁ * φ p₂ * φ p₃ := fun φ => by
   rw [map_mul, map_mul]
  rw [hv, hp4, mul_one, e, e, hxx'z p₁ h1z, hxx'z p₂ h2z, hxx's p₃ h3s]
 have ht0 : act (z * s) v₀ = v₀ := by rw [act_mul_apply, hv₀s, map_inv, hv₀z, inv_inv]
 obtain ⟨g, hg⟩ : ∃ g : H, g * (z * s) * g⁻¹ = z := by
  by_contra hno
  have hcen : ∀ k : H, k * (z * s) = (z * s) * k := by
   intro k; rcases hnt k with e | e | e
   ·exact mul_inv_eq_iff_eq_mul.mp e
   ·exfalso
    apply hno; refine ⟨u⁻¹ * k, ?_⟩
    calc u⁻¹ * k * (z * s) * (u⁻¹ * k)⁻¹ = u⁻¹ * (k * (z * s) * k⁻¹) * u := by group
     _ = u⁻¹ * (u * z * u⁻¹) * u := by rw [e, hu]
     _ = z := by group
   ·exact absurd ⟨k, e⟩ hno
  have hne1 : z * s ≠ 1 := fun e => hzne (by
   calc z = z * (s * s) := by rw [hss, mul_one]
    _ = s := by rw [<- mul_assoc, e, one_mul])
  have h2 : (z * s) ^ 2 = 1 := by
   rw [pow_two, mul_assoc, <- mul_assoc s, <- hzs, mul_assoc, hss, mul_one, hzz]
  have h3 := act_eq_inv_of_central_involution hinj hirr hne1 h2 hcen v₀; rw [ht0] at h3
  exact hv₀ (eq_one_of_inv_eq_self_of_pow_five (h5 v₀) h3.symm)
 have hgs : g⁻¹ * s * g = z ∨ g⁻¹ * s * g = s := by
  have e := hn g⁻¹; rw [inv_inv] at e; rcases e with e | e | e
  ·exact Or.inr e
  ·exfalso
   apply hzne
   calc z = g * (z * s) * g⁻¹ := hg.symm
    _ = g * (g⁻¹ * s * g) * g⁻¹ := by rw [e]
    _ = s := by group
  ·exact Or.inl e
 have hgt : g⁻¹ * (z * s) * g = z ∨ g⁻¹ * (z * s) * g = s := by
  have e := hnt g⁻¹; rw [inv_inv] at e; rcases e with e | e | e
  ·exfalso
   apply M4Base.s_ne_one h
   have e2 : z * s = z := by
    calc z * s = g * (g⁻¹ * (z * s) * g) * g⁻¹ := by group
     _ = g * (z * s) * g⁻¹ := by rw [e]
     _ = z := hg
   exact mul_left_cancel (e2.trans (mul_one z).symm)
  ·exact Or.inr e
  ·exact Or.inl e
 obtain ⟨y, hy⟩ : ∃ y : H, y = g * x * g⁻¹ := ⟨_, rfl⟩
 obtain ⟨y', hy'⟩ : ∃ y' : H, y' = g * x' * g⁻¹ := ⟨_, rfl⟩
 have hCz : ∀ t : H, (g⁻¹ * t * g = z ∨ g⁻¹ * t * g = s) -> ∀ v : V, act t v = v →
   act (y * y') v = act (y' * y) v := by
  intro t ht v hv
  have e1 : y * y' = g * (x * x') * g⁻¹ := by
   rw [hy, hy']; group
  have e2 : y' * y = g * (x' * x) * g⁻¹ := by
   rw [hy, hy']; group
  have hw : ∀ r : H, g⁻¹ * t * g = r -> act r (act g⁻¹ v) = act g⁻¹ v := by
   intro r hr; have e3 : g⁻¹ * t * g * g⁻¹ = g⁻¹ * t := by group
   rw [<- hr, <- act_mul_apply, e3, act_mul_apply, hv]
  have h3 : act (x * x') (act g⁻¹ v) = act (x' * x) (act g⁻¹ v) := by
   rcases ht with ht | ht
   ·exact hxx'z _ (hw z ht)
   ·exact hxx's _ (hw s ht)
  have key : ∀ m : H, act (g * m * g⁻¹) v = act g (act m (act g⁻¹ v)) := fun m => by
   rw [act_mul_apply, act_mul_apply]
  rw [e1, e2, key, key, h3]
 have hx'zs : x' * (z * s) = (z * s) * x' := by
  rw [<- mul_assoc, hx'z, mul_assoc, hx's, <- mul_assoc]
 have hyz : y * z = z * y := by
  rw [hy]
  calc g * x * g⁻¹ * z = g * x * g⁻¹ * (g * (z * s) * g⁻¹) := by rw [hg]
   _ = g * (x * (z * s)) * g⁻¹ := by group
   _ = g * ((z * s) * x) * g⁻¹ := by rw [hzsx]
   _ = g * (z * s) * g⁻¹ * (g * x * g⁻¹) := by group
   _ = z * (g * x * g⁻¹) := by rw [hg]
 have hy'z : y' * z = z * y' := by
  rw [hy']
  calc g * x' * g⁻¹ * z = g * x' * g⁻¹ * (g * (z * s) * g⁻¹) := by rw [hg]
   _ = g * (x' * (z * s)) * g⁻¹ := by group
   _ = g * ((z * s) * x') * g⁻¹ := by rw [hx'zs]
   _ = g * (z * s) * g⁻¹ * (g * x' * g⁻¹) := by group
   _ = z * (g * x' * g⁻¹) := by rw [hg]
 obtain ⟨cz, hcz'⟩ : ∃ cz : H, cz = (y' * y)⁻¹ * (y * y') := ⟨_, rfl⟩
 have hczz : cz * z = z * cz := by
  have e1 : (y * y') * z = z * (y * y') := by rw [mul_assoc, hy'z, <- mul_assoc, hyz, mul_assoc]
  have e2 : (y' * y) * z = z * (y' * y) := by rw [mul_assoc, hyz, <- mul_assoc, hy'z, mul_assoc]
  have e3 : (y' * y)⁻¹ * z = z * (y' * y)⁻¹ := by
   calc (y' * y)⁻¹ * z = (y' * y)⁻¹ * (z * (y' * y)) * (y' * y)⁻¹ := by group
    _ = (y' * y)⁻¹ * ((y' * y) * z) * (y' * y)⁻¹ := by rw [e2]
    _ = z * (y' * y)⁻¹ := by group
  rw [hcz', mul_assoc, e1, <- mul_assoc, e3, mul_assoc]
 have hfix : ∀ v : V, act (y * y') v = act (y' * y) v -> act cz v = v := fun v hv => by
  rw [hcz', act_mul_apply, hv, <- act_mul_apply, inv_mul_cancel, act_one_apply]
 have hfs : ∀ v : V, act s v = v -> act cz v = v := fun v hv => hfix v (hCz s hgs v hv)
 have hft : ∀ v : V, act (z * s) v = v -> act cz v = v := fun v hv =>
  hfix v (hCz (z * s) hgt v hv)
 have hczx : cz * x = x * cz := by
  apply hinj; apply MulEquiv.ext; intro v
  obtain ⟨p₁, p₂, p₃, p₄, ⟨-, h1s⟩, ⟨h2z, -⟩, ⟨-, h3s⟩, ⟨h4z, h4s⟩, hv⟩ :=
   exists_joint_decomposition act h5 hzz hss hzs v
  have hsx' : ∀ w : V, act s w = w -> act s (act x w) = act x w := fun w hw => by
   rw [<- act_mul_apply, hsc, act_mul_apply, hw]
  have htx' : ∀ w : V, act (z * s) w = w -> act (z * s) (act x w) = act x w := fun w hw => by
   rw [<- act_mul_apply, hzsx, act_mul_apply, hw]
  have a1 : act cz (act x p₁) = act x (act cz p₁) := by rw [hfs _ (hsx' _ h1s), hfs _ h1s]
  have a3 : act cz (act x p₃) = act x (act cz p₃) := by rw [hfs _ (hsx' _ h3s), hfs _ h3s]
  have h4t : act (z * s) p₄ = p₄ := by rw [act_mul_apply, h4s, map_inv, h4z, inv_inv]
  have a4 : act cz (act x p₄) = act x (act cz p₄) := by rw [hft _ (htx' _ h4t), hft _ h4t]
  have a2 : act cz (act x p₂) = act x (act cz p₂) := by
   have e1 : act z (act cz p₂) = act cz p₂ := by
    rw [<- act_mul_apply, <- hczz, act_mul_apply, h2z]
   rw [hWx _ h2z, hWx _ e1, map_inv]
  have e : ∀ (φ : MulAut V) (a b c d : V), φ (a * b * c * d) = φ a * φ b * φ c * φ d :=
   fun φ a b c d => by rw [map_mul, map_mul, map_mul]
  rw [act_mul_apply, act_mul_apply, hv]; simp only [e]; rw [a1, a2, a3, a4]
 have hcz1 : cz ≠ 1 := fun e => by
  apply hnc
  have e1 : y * y' = y' * y := by
   rw [hcz'] at e; exact (inv_mul_eq_one.mp e).symm
  calc x * x' = g⁻¹ * (g * x * g⁻¹ * (g * x' * g⁻¹)) * g := by group
   _ = g⁻¹ * (y * y') * g := by rw [hy, hy']
   _ = g⁻¹ * (y' * y) * g := by rw [e1]
   _ = g⁻¹ * (g * x' * g⁻¹ * (g * x * g⁻¹)) * g := by rw [hy, hy']
   _ = x' * x := by group
 obtain ⟨k, hk⟩ : ∃ k : H, k = u * g := ⟨_, rfl⟩
 have hks : k * (z * s) * k⁻¹ = s := by
  calc k * (z * s) * k⁻¹ = u * (g * (z * s) * g⁻¹) * u⁻¹ := by
        rw [hk]; group
   _ = s := by rw [hg, hu]
 have hkz : k⁻¹ * z * k = z ∨ k⁻¹ * z * k = s := by
  have e := hn' k⁻¹; rw [inv_inv] at e; rcases e with e | e | e
  ·exact Or.inl e
  ·exact Or.inr e
  ·exfalso
   apply hzne
   calc z = k * (k⁻¹ * z * k) * k⁻¹ := by group
    _ = k * (z * s) * k⁻¹ := by rw [e]
    _ = s := hks
 obtain ⟨v₁, hv₁⟩ : ∃ v₁ : V, v₁ = act k v₀ := ⟨_, rfl⟩
 have hv₁1 : v₁ ≠ 1 := fun e =>
  hv₀ ((act k).injective ((hv₁.symm.trans e).trans (map_one _).symm))
 have hv₁s : act s v₁ = v₁ := by
  have e1 : s * k = k * (z * s) := (mul_inv_eq_iff_eq_mul.mp hks).symm
  rw [hv₁, <- act_mul_apply, e1, act_mul_apply, ht0]
 have hv₁z : act z v₁ = v₁⁻¹ := by
  have e : ∀ r : H, k⁻¹ * z * k = r -> act r v₀ = v₀⁻¹ -> act z v₁ = v₁⁻¹ := by
   intro r hr hrv
   have e1 : z * k = k * r := by
    rw [<- hr]; group
   rw [hv₁, <- act_mul_apply, e1, act_mul_apply, hrv, map_inv]
  rcases hkz with e1 | e1
  ·exact e z e1 hv₀z
  ·exact e s e1 hv₀s
 have hxi : ∀ i : ℕ, i < 4 -> act (x ^ i) v₁ = v₁ -> i = 0 := by
  intro i hi hv; interval_cases i
  ·rfl
  ·exfalso
   rw [pow_one] at hv; exact hv₁1 (M4Base.fpf h hv)
  ·exfalso
   rw [<- hz, hv₁z] at hv; exact hv₁1 (eq_one_of_inv_eq_self_of_pow_five (h5 v₁) hv)
  ·exfalso
   have e3 : x * x ^ 3 = 1 := by
    rw [<- pow_succ']; exact M4Base.pow_four h
   have e2 : act x (act (x ^ 3) v₁) = v₁ := by rw [<- act_mul_apply, e3, act_one_apply]
   rw [hv] at e2; exact hv₁1 (M4Base.fpf h e2)
 have hcv₁ : act cz v₁ = v₁ := hfs v₁ hv₁s
 obtain ⟨i, hi, e1⟩ := M4Base.mem_centralizer_cases h hczx
 have hi0 : i = 0 := by
  apply hxi i hi; rcases e1 with e1 | e1
  ·rw [<- e1]
   exact hcv₁
  ·rw [e1, act_mul_apply, hv₁s] at hcv₁
   exact hcv₁
 subst hi0; rw [pow_zero] at e1; rcases e1 with e1 | e1
 ·exact hcz1 e1
 ·rw [one_mul] at e1
  have e2 := hft v₀ ht0; rw [e1, hv₀s] at e2
  exact hv₀ (eq_one_of_inv_eq_self_of_pow_five (h5 v₀) e2)
theorem M4Base.sq_central_of_normal_four [Finite H] (h : Cfg.2.1 H V act x s)
  (hirr : ∀ W : Subgroup V, (∀ (g : H) (w : V), w ∈ W -> act g w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (hn : ∀ g : H, g * s * g⁻¹ = s ∨ g * s * g⁻¹ = x ^ 2 * s ∨ g * s * g⁻¹ = x ^ 2)
  (hn' : ∀ g : H, g * x ^ 2 * g⁻¹ = x ^ 2 ∨ g * x ^ 2 * g⁻¹ = s ∨ g * x ^ 2 * g⁻¹ = x ^ 2 * s)
  (g : H) : g * x ^ 2 * g⁻¹ = x ^ 2 := by
 rcases hn' g with e | e | e
 ·exact e
 ·exact (M4Base.false_of_conj_sq_eq_s h hirr hn hn' e).elim
 ·exfalso
  have hzz := M4Base.sq_mul_sq h; have hss := M4Base.s_mul_s h
  have hzs : x ^ 2 * s = s * x ^ 2 := (M4Base.s_comm_pow h 2).symm
  have hzne : x ^ 2 ≠ s := fun e1 => M4Base.hsx h (by
   rw [<- e1]
   exact Subgroup.npow_mem_zpowers x 2)
  have hnt := conj_mul_cases_of_normal_four hzz hss hzs hzne hn' hn
  have e0 : x ^ 2 * (x ^ 2 * s) = s := by rw [<- mul_assoc, hzz, one_mul]
  refine M4Base.false_of_conj_sq_eq_s (M4Base.swap h) hirr (fun k => ?_) (fun k => ?_) e
  ·rw [e0]
   exact hnt k
  ·rw [e0]
   rcases hn' k with e1 | e1 | e1
   ·exact Or.inl e1
   ·exact Or.inr (Or.inr e1)
   ·exact Or.inr (Or.inl e1)
end Three

-- ===== O8a =====

section O8a
structure GCfg (H : Type) [Group H] (x : H) : Prop where
 rat : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))
 primes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card H -> p = 2 ∨ p = 3
 cent : Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 8
 comm : ∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f -> f x ≠ 1 →
  f x ∉ commutator Q
theorem ModCfgX.gCfg {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x : H}
  (hcfg : ModCfgX (Cfg := Cfg) H V act x) : GCfg H x := by
 unfold ModCfgX at hcfg; obtain ⟨hM, -, hX3, -, -⟩ := hcfg
 obtain ⟨-, hr, h23, -, -, -, -, -, hc, -, -, -⟩ := ModCfg.out hM; exact ⟨hr, h23, hc, hX3⟩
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
theorem mem_of_sq_mem_of_pow_three {G : Type*} [Group G] {b : G} {k : ℕ} (hb : b ^ 3 ^ k = 1)
  (K : Subgroup G) (h : b ^ 2 ∈ K) : b ∈ K := by
 obtain ⟨m, hm⟩ : Odd (3 ^ k) := Odd.pow (by decide)
 have e : (b ^ 2) ^ (m + 1) = b := by
  rw [<- pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ, <- hm, hb, one_mul]
 rw [<- e]; exact K.pow_mem h _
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
end O8a

-- ===== M4Three =====

section GroupLemmas
theorem eq_one_or_eq_of_commute_of_class_preserving {S : Type*} [Group S] [Finite S]
  [Group.IsSolvable S] (α : MulAut S) (hα2 : ∀ a : S, α (α a) = a)
  (hconj : ∀ a : S, IsConj a (α a)) (hrat : ∀ a : S, IsConj a a⁻¹) {σ : S} (hσ1 : σ ≠ 1)
  (hσ : α σ = σ) (hfix : ∀ a : S, α a = a -> a = 1 ∨ a = σ) {c : S} (hc : c * σ = σ * c) :
  c = 1 ∨ c = σ := by
 classical
 let : Fintype S := Fintype.ofFinite S; have hnt : Nontrivial S := ⟨⟨σ, 1, hσ1⟩⟩
 obtain ⟨Y, hY⟩ : ∃ Y : Subgroup S, Y = commutator S := ⟨_, rfl⟩
 have hYn : Y.Normal := hY ▸ inferInstance
 have hYtop : Y ≠ ⊤ := hY ▸ (Group.IsSolvable.commutator_lt_top_of_nontrivial S).ne
 have hφY : ∀ a : S, a⁻¹ * α a ∈ Y := by
  intro a; obtain ⟨d, hd⟩ := isConj_iff.mp (hconj a)
  have hm := Subgroup.commutator_mem_commutator (g₁ := a⁻¹) (g₂ := d)
   (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [commutatorElement_def, inv_inv] at hm; rw [hY, commutator_def, <- hd]
  have e : a⁻¹ * (d * a * d⁻¹) = a⁻¹ * d * a * d⁻¹ := by simp only [mul_assoc]
  rw [e]; exact hm
 have hfib : ∀ b ∈ (Finset.univ : Finset S).image (fun a => a⁻¹ * α a),
   ((Finset.univ : Finset S).filter fun a => a⁻¹ * α a = b).card ≤ 2 := by
  intro b hb; obtain ⟨a₀, -, ha₀⟩ := Finset.mem_image.mp hb
  have hsub : ((Finset.univ : Finset S).filter fun a => a⁻¹ * α a = b) ⊆ {a₀, σ * a₀} := by
   intro a ha; have hab : a⁻¹ * α a = a₀⁻¹ * α a₀ := (Finset.mem_filter.mp ha).2.trans ha₀.symm
   have h1 : α (a * a₀⁻¹) = a * a₀⁻¹ := by
    rw [map_mul, map_inv]
    calc α a * (α a₀)⁻¹ = a * (a⁻¹ * α a) * (α a₀)⁻¹ := by group
     _ = a * (a₀⁻¹ * α a₀) * (α a₀)⁻¹ := by rw [hab]
     _ = a * a₀⁻¹ := by group
   rcases hfix _ h1 with e1 | e1
   ·rw [Finset.mem_insert]
    exact Or.inl (mul_inv_eq_one.mp e1)
   ·rw [Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr (mul_inv_eq_iff_eq_mul.mp e1)
  exact (Finset.card_le_card hsub).trans Finset.card_le_two
 have h1 := Finset.card_le_mul_card_image (Finset.univ : Finset S) 2 hfib
 have hsubY : (Finset.univ : Finset S).image (fun a => a⁻¹ * α a) ⊆
   (Finset.univ : Finset S).filter (fun a => a ∈ Y) := by
  intro b hb; obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφY a⟩
 have hYcard : Nat.card Y = ((Finset.univ : Finset S).filter (fun a => a ∈ Y)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
 have h2 := Finset.card_le_card hsubY; have h3 := Y.card_mul_index
 have hidx1 : Y.index ≠ 1 := fun h => hYtop (Subgroup.index_eq_one.mp h)
 have hidx0 : Y.index ≠ 0 := Subgroup.index_ne_zero_of_finite
 have hYpos : 0 < Nat.card Y := Nat.card_pos
 rw [Finset.card_univ, <- Nat.card_eq_fintype_card, <- h3] at h1; rw [<- hYcard] at h2
 have hidx : Y.index = 2 := by
  have h4 : Nat.card Y * Y.index ≤ Nat.card Y * 2 := by
   calc Nat.card Y * Y.index
     ≤ 2 * ((Finset.univ : Finset S).image (fun a => a⁻¹ * α a)).card := h1
    _ ≤ 2 * Nat.card Y := Nat.mul_le_mul_left 2 h2
    _ = Nat.card Y * 2 := Nat.mul_comm _ _
  have h5 := Nat.le_of_mul_le_mul_left h4 hYpos; omega
 have himg : (Finset.univ : Finset S).image (fun a => a⁻¹ * α a) =
   (Finset.univ : Finset S).filter (fun a => a ∈ Y) := by
  apply Finset.eq_of_subset_of_card_le hsubY; rw [<- hYcard]; rw [hidx] at h1; omega
 have hinv : ∀ y ∈ Y, α y = y⁻¹ := by
  intro y hy
  have hy' : y ∈ (Finset.univ : Finset S).image (fun a => a⁻¹ * α a) := by
   rw [himg]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy'; rw [map_mul, map_inv, hα2, mul_inv_rev, inv_inv]
 have hcomm : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ * y₂ = y₂ * y₁ := by
  intro y₁ h₁ y₂ h₂; have e := hinv _ (Y.mul_mem h₁ h₂)
  rw [map_mul, hinv _ h₁, hinv _ h₂, mul_inv_rev] at e; have e2 := congrArg Inv.inv e
  rw [mul_inv_rev, inv_inv, inv_inv, mul_inv_rev, inv_inv, inv_inv] at e2; exact e2.symm
 have hσinv : σ⁻¹ = σ := by
  rcases hfix σ⁻¹ (by rw [map_inv, hσ]) with e | e
  ·exact absurd (inv_eq_one.mp e) hσ1
  ·exact e
 have hinvol : ∀ y ∈ Y, y⁻¹ = y -> y = 1 ∨ y = σ := fun y hy e => hfix y ((hinv y hy).trans e)
 have hout : ∀ t : S, t ∉ Y -> ∀ y ∈ Y, t * y * t⁻¹ = y⁻¹ := by
  intro t ht y hy; obtain ⟨d, hd⟩ := isConj_iff.mp (hrat y); by_cases hdY : d ∈ Y
  ·have e1 : y⁻¹ = y := by
    rw [<- hd, hcomm d hdY y hy, mul_inv_cancel_right]
   rcases hinvol y hy e1 with e | e
   ·rw [e, mul_one, mul_inv_cancel, inv_one]
   ·have h4 : t * y * t⁻¹ ∈ Y := hYn.conj_mem y hy t
    have h5 : (t * y * t⁻¹)⁻¹ = t * y * t⁻¹ := by
     rw [mul_inv_rev, mul_inv_rev, inv_inv, e1, mul_assoc]
    rcases hinvol _ h4 h5 with e' | e'
    ·exfalso
     apply hσ1; rw [<- e]; have h6 : y = t⁻¹ * (t * y * t⁻¹) * t := by group
     rw [h6, e', mul_one, inv_mul_cancel]
    ·rw [e', e1, e]
  ·have hm : t * d⁻¹ ∈ Y := by
    rw [Subgroup.mul_mem_iff_of_index_two hidx]
    exact ⟨fun h => absurd h ht, fun h => absurd (Y.inv_mem_iff.mp h) hdY⟩
   have hyi : y⁻¹ ∈ Y := Y.inv_mem hy
   calc t * y * t⁻¹ = (t * d⁻¹) * (d * y * d⁻¹) * (t * d⁻¹)⁻¹ := by group
    _ = (t * d⁻¹) * y⁻¹ * (t * d⁻¹)⁻¹ := by rw [hd]
    _ = y⁻¹ := by rw [hcomm _ hm _ hyi, mul_inv_cancel_right]
 have hσY : σ ∉ Y := by
  intro hσm
  obtain ⟨t, ht⟩ : ∃ t : S, t ∉ Y := by
   by_contra hall
   push_neg at hall
   exact hYtop (eq_top_iff.mpr fun a _ => hall a)
  let K : Subgroup S :=
   {carrier := {k | ∃ y ∈ Y, k = y * y}
    mul_mem' := by
     rintro _ _ ⟨y₁, h₁, rfl⟩ ⟨y₂, h₂, rfl⟩; refine ⟨y₁ * y₂, Y.mul_mem h₁ h₂, ?_⟩
     calc y₁ * y₁ * (y₂ * y₂) = y₁ * (y₁ * y₂) * y₂ := by group
      _ = y₁ * (y₂ * y₁) * y₂ := by rw [hcomm y₁ h₁ y₂ h₂]
      _ = y₁ * y₂ * (y₁ * y₂) := by group
    one_mem' := ⟨1, Y.one_mem, (mul_one 1).symm⟩
    inv_mem' := by
     rintro _ ⟨y, hy, rfl⟩
     exact ⟨y⁻¹, Y.inv_mem hy, by group⟩ }
  have hYK : Y ≤ K := by
   rw [hY, commutator_def, Subgroup.commutator_le]; intro g _ h _; rw [commutatorElement_def]
   by_cases hg : g ∈ Y <;> by_cases hh : h ∈ Y
   ·refine ⟨1, Y.one_mem, ?_⟩
    rw [hcomm g hg h hh, mul_inv_cancel_right, mul_inv_cancel, mul_one]
   ·refine ⟨g, hg, ?_⟩
    have e := hout h hh g⁻¹ (Y.inv_mem hg); rw [inv_inv] at e
    calc g * h * g⁻¹ * h⁻¹ = g * (h * g⁻¹ * h⁻¹) := by group
     _ = g * g := by rw [e]
   ·refine ⟨h⁻¹, Y.inv_mem hh, ?_⟩
    rw [hout g hg h hh]
   ·have hm : g * h ∈ Y := by
     rw [Subgroup.mul_mem_iff_of_index_two hidx]
     exact ⟨fun h' => absurd h' hg, fun h' => absurd h' hh⟩
    refine ⟨g * h, hm, ?_⟩; have hgi : g⁻¹ ∉ Y := fun h' => hg (Y.inv_mem_iff.mp h')
    have e := hout g⁻¹ hgi (g * h) hm; rw [inv_inv] at e
    calc g * h * g⁻¹ * h⁻¹ = g * h * (g⁻¹ * (g * h) * g)⁻¹ := by group
     _ = g * h * (g * h) := by rw [e, inv_inv]
  have hsurj : Function.Surjective (fun y : Y => y * y) := by
   intro y; obtain ⟨y', hy', e⟩ := hYK y.2; exact ⟨⟨y', hy'⟩, Subtype.ext e.symm⟩
  have hinj := (Finite.injective_iff_surjective.mpr hsurj)
  have e : (⟨σ, hσm⟩ : Y) = 1 := by
   apply hinj; apply Subtype.ext; change σ * σ = 1 * 1; rw [mul_one]; nth_rewrite 1 [<- hσinv]
   exact inv_mul_cancel σ
  exact hσ1 (congrArg Subtype.val e)
 have key : ∀ y ∈ Y, y * σ = σ * y -> y = 1 ∨ y = σ := by
  intro y hy hyc; have e := hout σ hσY y hy; apply hinvol y hy
  rw [<- e, <- hyc, mul_inv_cancel_right]
 by_cases hcY : c ∈ Y
 ·exact key c hcY hc
 ·have hm : c * σ ∈ Y := by
   rw [Subgroup.mul_mem_iff_of_index_two hidx]
   exact ⟨fun h' => absurd h' hcY, fun h' => absurd h' hσY⟩
  have hcc : c * σ * σ = σ * (c * σ) :=
   (congrArg (· * σ) hc).trans (mul_assoc σ c σ)
  rcases key _ hm hcc with e | e
  ·right
   rw [<- hσinv]; exact eq_inv_of_mul_eq_one_left e
  ·exact absurd (e ▸ hm) hσY
end GroupLemmas

section M4Three
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

theorem M4Base.sq_comm_of_act_sq (hb : Cfg.2.1 H V act x s)
  (hz : ∀ v : V, act (x ^ 2) v = v⁻¹) (g : H) : g * x ^ 2 = x ^ 2 * g := by
 apply (ModCfg.injective (M4Base.cfg hb)); apply MulEquiv.ext; intro v
 rw [act_mul_apply, act_mul_apply, hz, hz, map_inv]
theorem M4Base.act_act_of_act_sq (hb : Cfg.2.1 H V act x s)
  (hz : ∀ v : V, act (x ^ 2) v = v⁻¹) (v : V) : act x (act x v) = v⁻¹ := by
 rw [<- act_mul_apply, <- pow_two, hz]
theorem M4Base.act_inv_sq_of_act_sq (hb : Cfg.2.1 H V act x s)
  (hz : ∀ v : V, act (x ^ 2) v = v⁻¹) (v : V) : act (x⁻¹ ^ 2) v = v⁻¹ := by
 rw [inv_pow, (M4Base.sq_inv hb), hz]
theorem M4Base.xs_mul_xs (hb : Cfg.2.1 H V act x s)
  (hz : ∀ v : V, act (x ^ 2) v = v⁻¹) : (x * s) * (x * s) = x ^ 2 := by
 rw [pow_two]
 calc x * s * (x * s) = x * (s * x) * s := by group
  _ = x * (x * s) * s := by rw [(M4Base.s_comm hb)]
  _ = x * x * (s * s) := by group
  _ = x * x := by rw [(M4Base.s_mul_s hb), mul_one]
theorem M4Base.exists_eigen_neg_of_act_sq [Finite H] (hb : Cfg.2.1 H V act x s)
  (hz : ∀ v : V, act (x ^ 2) v = v⁻¹) :
  ∃ w : V, w ≠ 1 ∧ act x w = w ^ 2 ∧ act s w = w⁻¹ := by
 by_contra hno; have hinj := (ModCfg.injective (M4Base.cfg hb))
 have h5 := (ModCfg.pow_five (M4Base.cfg hb))
 have hss : ∀ v : V, act s (act s v) = v := fun v => by
  rw [<- act_mul_apply, (M4Base.s_mul_s hb), act_one_apply]
 have hV2 : ∀ v : V, act x v = v ^ 2 -> act s v = v := by
  intro v hv; by_contra hne; apply hno
  refine ⟨v * (act s v)⁻¹, fun e => hne (mul_inv_eq_one.mp e).symm, ?_, ?_⟩
  ·rw [map_mul, map_inv, hv, <- act_mul_apply, <- (M4Base.s_comm hb), act_mul_apply, hv, map_pow,
    mul_pow, inv_pow]
  ·rw [map_mul, map_inv, hss, mul_inv_rev, inv_inv]
 obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_inv_of_rational (ModCfg.isRational (M4Base.cfg hb)) x)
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
    _ = g * (x * s) * g⁻¹ := by rw [(M4Base.s_comm hb)]
    _ = g * x * g⁻¹ * (g * s * g⁻¹) := by group
  calc s' * x = x * (x⁻¹ * s') * x := by group
   _ = x * (s' * x⁻¹) * x := by rw [e1]
   _ = x * s' := by group
 have hs'2 : s' * s' = 1 := by
  rw [hs', <- pow_two, conj_pow, (M4Base.hs2 hb), mul_one, mul_inv_cancel]
 have hs'1 : s' ≠ 1 := fun e => (M4Base.s_ne_one hb) (conj_eq_one_iff.mp (hs'.symm.trans e))
 have hdec : ∀ v : V, ∃ p q : V, act x p = p ^ 2 ∧ act x q = q ^ 3 ∧ v = p * q := fun v =>
  exists_two_three_decomposition h5 (e := act x) (M4Base.act_act_of_act_sq hb hz) v
 obtain ⟨i, hi, e | e⟩ := (M4Base.mem_centralizer_cases hb) hs'x
 ·rw [e, <- pow_add] at hs'2
  interval_cases i
  ·exact hs'1 (by rw [e, pow_zero])
  ·exact (M4Base.sq_ne_one hb) hs'2
  ·apply (M4Base.hsx hb)
   have h1 : s = x ^ 2 := by
    have h2 : g * s * g⁻¹ = x ^ 2 := hs'.symm.trans e
    calc s = g⁻¹ * (g * s * g⁻¹) * g := by group
     _ = g⁻¹ * (x ^ 2 * g) := by rw [h2, mul_assoc]
     _ = x ^ 2 := by rw [<- (M4Base.sq_comm_of_act_sq hb hz) g, inv_mul_cancel_left]
   rw [h1]; exact Subgroup.npow_mem_zpowers x 2
  ·exact (M4Base.sq_ne_one hb) ((M4Base.pow_eq hb (show 2 ≡ 3 + 3 [MOD 4] by decide)).trans hs'2)
 ·rw [e, (M4Base.pow_mul_s_sq hb), <- pow_add] at hs'2
  interval_cases i
  ·rw [pow_zero, one_mul] at e
   apply (M4Base.s_ne_one hb); apply hinj; apply MulEquiv.ext; intro v
   obtain ⟨p, q, hp, hq, rfl⟩ := hdec v
   rw [map_one, MulAut.one_apply, map_mul, hV2 p hp, <- e, hV3 q hq]
  ·exact (M4Base.sq_ne_one hb) hs'2
  ·have hV3' : ∀ y : V, act x y = y ^ 3 -> act s y = y⁻¹ := by
    intro y hy; have h1 := hV3 y hy; rw [e, act_mul_apply, hz] at h1
    exact inv_eq_iff_eq_inv.mp h1
   have hsc : ∀ v : V, act (x * s) v = v ^ 2 := by
    intro v; obtain ⟨p, q, hp, hq, rfl⟩ := hdec v
    rw [act_mul_apply, map_mul, hV2 p hp, hV3' q hq, map_mul, hp, map_inv, hq, mul_pow]; congr 1
    exact inv_eq_of_mul_eq_one_right (by rw [<- pow_add]; exact h5 q)
   have hcen : ∀ k : H, k * (x * s) = (x * s) * k := by
    intro k; apply hinj; apply MulEquiv.ext; intro v
    rw [act_mul_apply act k, act_mul_apply act (x * s) k, hsc, hsc, map_pow]
   obtain ⟨g', hg'⟩ := isConj_iff.mp (isConj_inv_of_rational (ModCfg.isRational (M4Base.cfg hb)) (x * s))
   have h1 : (x * s)⁻¹ = x * s := by rw [<- hg', hcen g', mul_inv_cancel_right]
   apply (M4Base.sq_ne_one hb); rw [<- (M4Base.xs_mul_xs hb hz)]
   calc x * s * (x * s) = (x * s)⁻¹ * (x * s) := by rw [h1]
    _ = 1 := inv_mul_cancel _
  ·exact (M4Base.sq_ne_one hb) ((M4Base.pow_eq hb (show 2 ≡ 3 + 3 [MOD 4] by decide)).trans hs'2)
theorem M4Base.exists_eigen_pos_of_act_sq [Finite H] (hb : Cfg.2.1 H V act x s)
  (hz : ∀ v : V, act (x ^ 2) v = v⁻¹) :
  ∃ w : V, w ≠ 1 ∧ act x w = w ^ 2 ∧ act s w = w := by
 obtain ⟨w, hw1, hxw, hsw⟩ := (M4Base.exists_eigen_neg_of_act_sq (M4Base.swap hb) hz)
 refine ⟨w, hw1, hxw, ?_⟩; rw [act_mul_apply, hz] at hsw; exact inv_injective hsw
theorem M4Base.eq_one_or_eq_s_of_act_eq_of_commute [Finite H] [Group.IsSolvable H]
  (hb : Cfg.2.1 H V act x s)
  (hz : ∀ v : V, act (x ^ 2) v = v⁻¹) {w : V} (hw1 : w ≠ 1) (hxw : act x w = w ^ 2) (hsw : act s w = w)
  {t : H} (ht : act t w = w) (hts : t * s = s * t) : t = 1 ∨ t = s := by
 have h5 := (ModCfg.pow_five (M4Base.cfg hb))
 have key : ∀ i : ℕ, i < 4 -> w ^ 2 ^ i = w -> i = 0 := by
  intro i hi e; by_contra hi0
  have hmod : 2 ^ i % 5 ≠ 1 % 5 := by
   interval_cases i <;> first | exact absurd rfl hi0 | decide
  exact hw1 (eq_one_of_pow_eq_pow_of_pow_five (h5 w) hmod (e.trans (pow_one w).symm))
 let α : MulAut ((Subgroup.comap act (MulAction.stabilizer (MulAut _) w))) :=
  {toFun := fun a => ⟨x * a * x⁻¹, conj_mem_stab_of_act_eq_sq (h5 w) hxw a.2⟩
   invFun := fun a => ⟨x⁻¹ * a * x, inv_mul_mul_mem_stab hxw a.2⟩
   left_inv := fun a => Subtype.ext (by
    change x⁻¹ * (x * (a : H) * x⁻¹) * x = (a : H)
    group)
   right_inv := fun a => Subtype.ext (by
    change x * (x⁻¹ * (a : H) * x) * x⁻¹ = (a : H)
    group)
   map_mul' := fun a b => Subtype.ext (by
    change x * ((a : H) * (b : H)) * x⁻¹ = x * (a : H) * x⁻¹ * (x * (b : H) * x⁻¹)
    group) }
 have hα : ∀ a : (Subgroup.comap act (MulAction.stabilizer (MulAut _) w)), ((α a : (Subgroup.comap act (MulAction.stabilizer (MulAut _) w))) : H) = x * (a : H) * x⁻¹ := fun _ => rfl
 have hα2 : ∀ a : (Subgroup.comap act (MulAction.stabilizer (MulAut _) w)), α (α a) = a := by
  intro a; apply Subtype.ext; rw [hα, hα]
  calc x * (x * (a : H) * x⁻¹) * x⁻¹ = x ^ 2 * (a : H) * (x ^ 2)⁻¹ := by
        rw [pow_two]; group
   _ = (a : H) := by rw [<- (M4Base.sq_comm_of_act_sq hb hz), mul_inv_cancel_right]
 have hfix : ∀ a : (Subgroup.comap act (MulAction.stabilizer (MulAut _) w)), α a = a -> a = 1 ∨ a = ⟨s, hsw⟩ := by
  intro a ha; have h1 : x * (a : H) * x⁻¹ = (a : H) := (hα a).symm.trans (congrArg Subtype.val ha)
  have hcm : (a : H) * x = x * (a : H) := (mul_inv_eq_iff_eq_mul.mp h1).symm
  have ha' : act (a : H) w = w := a.2
  obtain ⟨i, hi, e | e⟩ := (M4Base.mem_centralizer_cases hb) hcm
  ·left
   apply Subtype.ext; have h2 : act (x ^ i) w = w ^ 2 ^ i := act_pow_eq act hxw i
   rw [<- e, ha'] at h2; rw [e, key i hi h2.symm, pow_zero]; rfl
  ·right
   apply Subtype.ext; have h2 : act (x ^ i) w = w ^ 2 ^ i := act_pow_eq act hxw i
   have h3 : act (a : H) w = act (x ^ i) w := by rw [e, act_mul_apply, hsw]
   rw [h3] at ha'; rw [e, key i hi (h2.symm.trans ha'), pow_zero, one_mul]
 have hσ1 : (⟨s, hsw⟩ : (Subgroup.comap act (MulAction.stabilizer (MulAut _) w))) ≠ 1 := fun e => (M4Base.s_ne_one hb) (congrArg Subtype.val e)
 have hσ : α ⟨s, hsw⟩ = ⟨s, hsw⟩ := by
  apply Subtype.ext; rw [hα]; change x * s * x⁻¹ = s
  rw [<- (M4Base.s_comm hb), mul_inv_cancel_right]
 have hc : (⟨t, ht⟩ : (Subgroup.comap act (MulAction.stabilizer (MulAut _) w))) * ⟨s, hsw⟩ = ⟨s, hsw⟩ * ⟨t, ht⟩ := Subtype.ext hts
 rcases eq_one_or_eq_of_commute_of_class_preserving α hα2
  (fun a => isConj_conj_of_act_eq_sq (M4Base.cfg hb) hxw a)
  (fun a => isConj_inv_of_rational (isRational_stab (M4Base.cfg hb) w) a) hσ1 hσ hfix hc with e | e
 ·exact Or.inl (congrArg Subtype.val e)
 ·exact Or.inr (congrArg Subtype.val e)
theorem M4Base.commute_x_of_act_eq_of_commute [Finite H] [Group.IsSolvable H]
  (hb : Cfg.2.1 H V act x s)
  (hz : ∀ v : V, act (x ^ 2) v = v⁻¹) {w : V} (hw1 : w ≠ 1) (hxw : act x w = w ^ 2) (hsw : act s w = w)
  {t : H} (ht : act t w = w) (hts : t * s = s * t) : t * x = x * t := by
 rcases (M4Base.eq_one_or_eq_s_of_act_eq_of_commute hb hz) hw1 hxw hsw ht hts with e | e
 ·rw [e, one_mul, mul_one]
 ·rw [e]
  exact (M4Base.s_comm hb)
theorem M4Base.false_of_conj_eq_mul_s [Finite H] [Group.IsSolvable H] (hb : Cfg.2.1 H V act x s)
  (hz : ∀ v : V, act (x ^ 2) v = v⁻¹) {o : H}
  (hos : o * s = s * o) (hxo : x * o * x⁻¹ = o * s) : False := by
 have h5 := (ModCfg.pow_five (M4Base.cfg hb))
 have hno : o * x ≠ x * o := by
  intro e; apply (M4Base.s_ne_one hb)
  have h1 : x * o * x⁻¹ = o := by rw [<- e, mul_inv_cancel_right]
  rw [h1] at hxo; exact (mul_eq_left.mp hxo.symm)
 have hxo' : x * o = o * s * x := by rw [<- hxo, inv_mul_cancel_right]
 obtain ⟨w, hw1, hxw, hsw⟩ := (M4Base.exists_eigen_pos_of_act_sq hb hz)
 have hpres : ∀ v : V, act x v = v ^ 2 -> act s v = v →
   act x (act o v) = (act o v) ^ 2 ∧ act s (act o v) = act o v := by
  intro v hv hs; refine ⟨?_, ?_⟩
  ·rw [<- act_mul_apply, hxo', act_mul_apply, act_mul_apply, hv, map_pow, map_pow, hs]
  ·rw [<- act_mul_apply, <- hos, act_mul_apply, hs]
 obtain ⟨hxow, hsow⟩ := hpres w hxw hsw
 have hfin : ∀ g : H, g * s = s * g -> (g * x = x * g -> o * x = x * o) -> ∀ v : V, v ≠ 1 →
   act x v = v ^ 2 -> act s v = v -> act g v = v -> False := fun g hgs himp v hv1 hxv hsv hgv =>
  hno (himp (M4Base.commute_x_of_act_eq_of_commute hb hz hv1 hxv hsv hgv hgs))
 have hsz : s * x ^ 2 = x ^ 2 * s := (M4Base.s_comm_pow hb) 2
 have hsxi : s * x⁻¹ = x⁻¹ * s := by
  calc s * x⁻¹ = x⁻¹ * (x * s) * x⁻¹ := by group
   _ = x⁻¹ * (s * x) * x⁻¹ := by rw [(M4Base.s_comm hb)]
   _ = x⁻¹ * s := by group
 have case1 : act o (act o w) = w -> False := by
  intro e; by_cases hp : w * act o w = 1
  ·
   have e1 : act o w = w⁻¹ := eq_inv_of_mul_eq_one_right hp
   refine hfin (o * x ^ 2) ?_ ?_ w hw1 hxw hsw ?_
   ·rw [mul_assoc, <- hsz, <- mul_assoc, hos, mul_assoc]
   ·intro e2
    have e3 : o * x ^ 2 * x = x * (o * x ^ 2) := e2
    have e4 : o * x * x ^ 2 = x * o * x ^ 2 := by
     calc o * x * x ^ 2 = o * x ^ 2 * x := by rw [pow_two]; group
      _ = x * (o * x ^ 2) := e3
      _ = x * o * x ^ 2 := by group
    exact mul_right_cancel e4
   ·rw [act_mul_apply, hz, map_inv, e1, inv_inv]
  ·refine hfin o hos (fun e2 => e2) (w * act o w) hp ?_ ?_ ?_
   ·rw [map_mul, hxw, hxow, mul_pow]
   ·rw [map_mul, hsw, hsow]
   ·rw [map_mul, e, mul_comm]
 have case2 : act o (act o w) = w⁻¹ -> False := by
  intro e; by_cases hp : w ^ 2 * act o w = 1
  ·
   have e1 : act o w = w ^ 3 := by
    have e2 : act o w = (w ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hp; rw [e2]
    exact inv_eq_of_mul_eq_one_right (by rw [<- pow_add]; exact h5 w)
   refine hfin (x * o) ?_ ?_ w hw1 hxw hsw ?_
   ·rw [mul_assoc, hos, <- mul_assoc, <- (M4Base.s_comm hb), mul_assoc]
   ·intro e2
    have e3 : x * (o * x) = x * (x * o) := by rw [<- mul_assoc, e2]
    exact mul_left_cancel e3
   ·rw [act_mul_apply, e1, map_pow, hxw, <- pow_mul]
    exact pow_six_eq_self (h5 w)
  ·have e4 : w⁻¹ = (w ^ 2) ^ 2 := by
    rw [<- pow_mul]; exact inv_eq_pow_four (h5 w)
   have hop : act o (w ^ 2 * act o w) = (w ^ 2 * act o w) ^ 2 := by
    rw [map_mul, map_pow, e, mul_pow, e4, mul_comm]
   have hxp : act x (w ^ 2 * act o w) = (w ^ 2 * act o w) ^ 2 := by
    rw [map_mul, map_pow, hxw, hxow, mul_pow]
   refine hfin (x⁻¹ * o) ?_ ?_ (w ^ 2 * act o w) hp hxp ?_ ?_
   ·rw [mul_assoc, hos, <- mul_assoc, <- hsxi, mul_assoc]
   ·intro e2
    have e3 : x * (x⁻¹ * o * x) = x * (x * (x⁻¹ * o)) := by rw [e2]
    have e4 : o * x = x * o := by
     calc o * x = x * (x⁻¹ * o * x) := by group
      _ = x * (x * (x⁻¹ * o)) := e3
      _ = x * o := by group
    exact e4
   ·rw [map_mul, map_pow, hsw, hsow]
   ·rw [act_mul_apply, hop, map_pow, act_inv_eq_cube_of_act_eq_sq (h5 _) hxp, <- pow_mul]
    exact pow_six_eq_self (h5 _)
 have hsq : (o * o) * x = x * (o * o) := by
  have e1 : x * (o * o) * x⁻¹ = o * o := by
   calc x * (o * o) * x⁻¹ = (x * o * x⁻¹) * (x * o * x⁻¹) := by group
    _ = o * s * (o * s) := by rw [hxo]
    _ = o * (s * o) * s := by group
    _ = o * (o * s) * s := by rw [hos]
    _ = o * o * (s * s) := by group
    _ = o * o := by rw [(M4Base.s_mul_s hb), mul_one]
  exact (mul_inv_eq_iff_eq_mul.mp e1).symm
 have hoo : ∀ v : V, act (o * o) v = act o (act o v) := fun v => act_mul_apply act o o v
 have hcomm_of : ∀ g : H, o * g = g * o -> g * s = s * g -> ∀ j : ℕ, (o * o = x ^ j * g) →
   o * x ^ j = x ^ j * o := by
  intro g hog _ j e; have e1 : o * (o * o) = (o * o) * o := (mul_assoc o o o).symm; rw [e] at e1
  have e2 : o * x ^ j * g = x ^ j * o * g := by
   calc o * x ^ j * g = o * (x ^ j * g) := mul_assoc _ _ _
    _ = x ^ j * g * o := e1
    _ = x ^ j * (g * o) := mul_assoc _ _ _
    _ = x ^ j * (o * g) := by rw [hog]
    _ = x ^ j * o * g := (mul_assoc _ _ _).symm
  exact mul_right_cancel e2
 have hx3 : o * x ^ 3 = x ^ 3 * o -> o * x = x * o := by
  intro e
  have e1 : x = (x ^ 3) ^ 3 := by
   rw [<- pow_mul]
   exact (M4Base.pow_eq hb (show 3 * 3 ≡ 1 [MOD 4] by decide)).trans (pow_one x) |>.symm
  have e2 : o * (x ^ 3) ^ 3 = (x ^ 3) ^ 3 * o :=
   (show Commute o (x ^ 3) from e).pow_right 3
  rw [<- e1] at e2; exact e2
 obtain ⟨i, hi, e | e⟩ := (M4Base.mem_centralizer_cases hb) hsq
 ·interval_cases i
  ·apply case1
   rw [<- hoo, e, pow_zero, act_one_apply]
  ·apply hno
   have e1 := hcomm_of 1 (by rw [one_mul, mul_one]) (by rw [one_mul, mul_one]) 1
    (by rw [mul_one]; exact e)
   rwa [pow_one] at e1
  ·apply case2
   rw [<- hoo, e, hz]
  ·apply hno
   exact hx3 (hcomm_of 1 (by rw [one_mul, mul_one]) (by rw [one_mul, mul_one]) 3
    (by rw [mul_one]; exact e))
 ·interval_cases i
  ·apply case1
   rw [<- hoo, e, pow_zero, one_mul, hsw]
  ·apply hno
   have e1 := hcomm_of s hos rfl 1 e; rwa [pow_one] at e1
  ·apply case2
   rw [<- hoo, e, act_mul_apply, hsw, hz]
  ·apply hno
   exact hx3 (hcomm_of s hos rfl 3 e)
theorem M4Base.conj_eq_or_of_involution [Finite H] [Group.IsSolvable H] (hb : Cfg.2.1 H V act x s)
  (hz : ∀ v : V, act (x ^ 2) v = v⁻¹)
  {b : H} (hbb : b * b = 1) (hcomm : b * (x * b * x⁻¹) = x * b * x⁻¹ * b) :
  x * b * x⁻¹ = b ∨ x * b * x⁻¹ = b * x ^ 2 := by
 obtain ⟨b', hb'⟩ : ∃ b' : H, b' = x * b * x⁻¹ := ⟨_, rfl⟩
 rw [<- hb'] at hcomm ⊢
 have hb'2 : b' * b' = 1 := by
  rw [hb']
  calc x * b * x⁻¹ * (x * b * x⁻¹) = x * (b * b) * x⁻¹ := by group
   _ = 1 := by rw [hbb, mul_one, mul_inv_cancel]
 have hxb' : x * b' * x⁻¹ = b := by
  rw [hb']
  calc x * (x * b * x⁻¹) * x⁻¹ = x ^ 2 * b * (x ^ 2)⁻¹ := by
        rw [pow_two]; group
   _ = b := by rw [<- (M4Base.sq_comm_of_act_sq hb hz), mul_inv_cancel_right]
 have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_left hbb
 have hcx : (b * b') * x = x * (b * b') := by
  have e1 : x * (b * b') * x⁻¹ = b * b' := by
   calc x * (b * b') * x⁻¹ = (x * b * x⁻¹) * (x * b' * x⁻¹) := by group
    _ = b' * b := by rw [<- hb', hxb']
    _ = b * b' := hcomm.symm
  exact (mul_inv_eq_iff_eq_mul.mp e1).symm
 have hcc : (b * b') * (b * b') = 1 := by
  calc b * b' * (b * b') = b * (b' * b) * b' := by group
   _ = b * (b * b') * b' := by rw [hcomm]
   _ = (b * b) * (b' * b') := by group
   _ = 1 := by rw [hbb, hb'2, mul_one]
 have hb'eq : ∀ c : H, b * b' = c -> b' = b * c := by
  intro c e; rw [<- e, <- mul_assoc, hbb, one_mul]
 have hbc : b * (b * b') = (b * b') * b := by
  rw [mul_assoc, <- hcomm, <- mul_assoc]
 obtain ⟨i, hi, e | e⟩ := (M4Base.mem_centralizer_cases hb) hcx
 ·rw [e, <- pow_add] at hcc
  interval_cases i
  ·left
   rw [hb'eq _ e, pow_zero, mul_one]
  ·exact absurd hcc (M4Base.sq_ne_one hb)
  ·right
   exact hb'eq _ e
  ·exact absurd ((M4Base.pow_eq hb (show 2 ≡ 3 + 3 [MOD 4] by decide)).trans hcc) (M4Base.sq_ne_one hb)
 ·rw [e, (M4Base.pow_mul_s_sq hb), <- pow_add] at hcc
  interval_cases i
  ·exfalso
   rw [pow_zero, one_mul] at e; refine M4Base.false_of_conj_eq_mul_s hb hz (o := b) ?_ ?_
   ·rw [<- e]
    exact hbc
   ·rw [<- hb']
    exact hb'eq _ e
  ·exact absurd hcc (M4Base.sq_ne_one hb)
  ·exfalso
   refine M4Base.false_of_conj_eq_mul_s (M4Base.swap hb) hz (o := b) ?_ ?_
   ·rw [<- e]
    exact hbc
   ·rw [<- hb']
    exact hb'eq _ e
  ·exact absurd ((M4Base.pow_eq hb (show 2 ≡ 3 + 3 [MOD 4] by decide)).trans hcc) (M4Base.sq_ne_one hb)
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
theorem exists_mem_not_mem_conj_mul_inv_mem {H : Type*} [Group H] [Finite H] {G M N : Subgroup H}
  (hG : IsPGroup 2 G) (hMN : M < N) (hNG : N ≤ G)
  (hM : ∀ g ∈ G, ∀ m ∈ M, g * m * g⁻¹ ∈ M) (hN : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) :
  ∃ e ∈ N, e ∉ M ∧ ∀ g ∈ G, g * e * g⁻¹ * e⁻¹ ∈ M := by
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 haveI hMn : (M.subgroupOf G).Normal := ⟨fun n hn g => by
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  exact hM g g.2 n hn⟩
 haveI hNn : (N.subgroupOf G).Normal := ⟨fun n hn g => by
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
theorem GCfg.exists_three_mul {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {x : H}
  (h : GCfg H x) (hx2 : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (hx : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) {u u' : H}
  (hu : u ^ 3 = 1) (hu' : u' ^ 3 = 1) :
  ∃ u'' : H, u'' ^ 3 = 1 ∧ u''⁻¹ * (u * u') ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 haveI hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have hO2 : IsPGroup 2 ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) := normalPCore_isPGroup 2
 have hQ := GCfg.qStr_quotient h ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (normalPCore_quotient_eq_bot 2) hx2 hx
 have hR : ∀ w : H, w ^ 3 = 1 →
   QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) w ∈ (sSup {N₉ : Subgroup (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))) := by
  intro w hw; refine mem_of_sq_mem_of_pow_three (k := 1) ?_ _ (QStr.sq hQ _)
  rw [pow_one, <- map_pow, hw, map_one]
 have hm : QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (u * u') ∈
   (sSup {N₉ : Subgroup (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))) := by
  rw [map_mul]; exact Subgroup.mul_mem _ (hR u hu) (hR u' hu')
 obtain ⟨-, hlift⟩ := exists_lift_of_pow_three ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) hO2 ⊤ le_top
  (fun _ => Subgroup.mem_top _)
 obtain ⟨-, u'', hu'', hu''3, -⟩ := hlift _ (QStr.exp hQ _ hm)
 refine ⟨u'', hu''3, (QuotientGroup.eq_one_iff _).mp ?_⟩
 change QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) (u''⁻¹ * (u * u')) = 1
 rw [map_mul, map_inv, hu'', inv_mul_cancel]
end Tools3

-- ===== M4ThreeB =====

section Crit
variable {H : Type} [Group H] {x s : H}

structure M4G (H : Type) [Group H] (x s : H) : Prop where
 gcfg : GCfg H x
 sq_ne : x ^ 2 ≠ 1
 pow4 : x ^ 4 = 1
 zc : ∀ a : H, a * x ^ 2 = x ^ 2 * a
 ss : s * s = 1
 sx : s * x = x * s
 cent : ∀ a : H, a * x = x * a -> ∃ i : ℕ, i < 4 ∧ (a = x ^ i ∨ a = x ^ i * s)
 xO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)
 b8 : ∀ b : H, b * b = 1 -> b * (x * b * x⁻¹) = x * b * x⁻¹ * b →
  x * b * x⁻¹ = b ∨ x * b * x⁻¹ = b * x ^ 2
 olem : ∀ o : H, o * s = s * o -> x * o * x⁻¹ ≠ o * s
 olem' : ∀ o : H, o * (x ^ 2 * s) = x ^ 2 * s * o -> x * o * x⁻¹ ≠ o * (x ^ 2 * s)
 four : ∀ e : H, e * e = 1 -> e ≠ 1 -> e ≠ x ^ 2 →
  ¬ ∀ a : H, a * e * a⁻¹ = e ∨ a * e * a⁻¹ = e * x ^ 2
 cz : ∀ c : H, (∀ a : H, a * c = c * a) -> c = 1 ∨ c = x ^ 2
 p3 : ∃ u u' : H, u ^ 3 = 1 ∧ u' ^ 3 = 1 ∧ u * u' ≠ u' * u
theorem normal_centralizer_three (H : Type*) [Group H] :
  (Subgroup.centralizer {u : H | u ^ 3 = 1}).Normal := by
 constructor; intro m hm g
 rw [Subgroup.mem_centralizer_iff] at hm ⊢
 intro u hu; have h1 : (g⁻¹ * u * g⁻¹⁻¹) ^ 3 = 1 := by rw [conj_pow, hu, mul_one, mul_inv_cancel]
 have h2 := hm _ h1; rw [inv_inv] at h2
 calc u * (g * m * g⁻¹) = g * ((g⁻¹ * u * g) * m) * g⁻¹ := by group
  _ = g * (m * (g⁻¹ * u * g)) * g⁻¹ := by rw [h2]
  _ = g * m * g⁻¹ * u := by group
structure HCrit {H : Type} [Group H] (D : Subgroup H) : Prop where
 normal : D.Normal
 le : D ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)
 nle : ¬ D ≤ Subgroup.centralizer {u : H | u ^ 3 = 1}
 min : ∀ D' : Subgroup H, D'.Normal -> D' ≤ D →
  ¬ D' ≤ Subgroup.centralizer {u : H | u ^ 3 = 1} -> D' = D
theorem exists_pow_two_pow_eq_one_of_mem_normalPCore [Finite H] {g : H}
  (hg : g ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) : ∃ k : ℕ, g ^ 2 ^ k = 1 := by
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨k, hk⟩ := (normalPCore_isPGroup (G := H) 2) ⟨g, hg⟩
 exact ⟨k, by simpa using congrArg Subtype.val hk⟩
theorem HCrit.comm [Finite H] {D : Subgroup H} (hD : HCrit D) :
  ∀ d ∈ D, ∀ m ∈ D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1}, d * m = m * d := by
 haveI := hD.normal
 haveI hK := normal_centralizer_three H
 obtain ⟨S, hS⟩ : ∃ S : Set H, S = {g | ∃ d ∈ D, ∃ u : H, u ^ 3 = 1 ∧ g = d * u * d⁻¹ * u⁻¹} :=
  ⟨_, rfl⟩
 have hSD : S ⊆ D := by
  rw [hS]; rintro _ ⟨d, hd, u, -, rfl⟩
  have e : d * u * d⁻¹ * u⁻¹ = d * (u * d⁻¹ * u⁻¹) := by group
  rw [e]; exact D.mul_mem hd (hD.normal.conj_mem _ (D.inv_mem hd) u)
 have h1 : Subgroup.normalClosure S ≤ D := Subgroup.normalClosure_le_normal hSD
 have h2 : ¬ Subgroup.normalClosure S ≤ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
  intro hle; apply hD.nle; intro d hd; rw [Subgroup.mem_centralizer_iff]; intro u hu
  have hcS : d⁻¹ * u * d⁻¹⁻¹ * u⁻¹ ∈ S := by
   rw [hS]; exact ⟨d⁻¹, D.inv_mem hd, u, hu, rfl⟩
  have hcK := hle (Subgroup.subset_normalClosure hcS); have hcD := hD.le (hSD hcS)
  rw [inv_inv] at hcK hcD
  have hcu : u * (d⁻¹ * u * d * u⁻¹) = (d⁻¹ * u * d * u⁻¹) * u :=
   Subgroup.mem_centralizer_iff.mp hcK u hu
  have hconj : u * d * u⁻¹ = d * (d⁻¹ * u * d * u⁻¹) := by group
  obtain ⟨k, hk⟩ := exists_pow_two_pow_eq_one_of_mem_normalPCore hcD
  have hc1 := eq_one_of_conj_eq_mul_of_pow_three hu hconj hcu hk; rw [hc1, mul_one] at hconj
  exact mul_inv_eq_iff_eq_mul.mp hconj
 have h3 := hD.min _ Subgroup.normalClosure_normal h1 h2
 have hle : Subgroup.normalClosure S ≤ Subgroup.centralizer
   ((D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} : Subgroup H) : Set H) := by
  haveI := normal_centralizer_of_normal (D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1})
  apply Subgroup.normalClosure_le_normal; rw [hS]; rintro _ ⟨d', hd', u, hu, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]; intro m' hm'
  have hm3 := Subgroup.mem_centralizer_iff.mp hm'.2
  have e1 : (d' * u * d'⁻¹) * m' = m' * (d' * u * d'⁻¹) :=
   hm3 _ (by rw [Set.mem_setOf_eq, conj_pow, hu, mul_one, mul_inv_cancel])
  have e2 : u * m' = m' * u := hm3 u hu
  have e3 : u⁻¹ * m' = m' * u⁻¹ := by
   calc u⁻¹ * m' = u⁻¹ * (m' * u) * u⁻¹ := by group
    _ = u⁻¹ * (u * m') * u⁻¹ := by rw [e2]
    _ = m' * u⁻¹ := by group
  calc m' * (d' * u * d'⁻¹ * u⁻¹) = (m' * (d' * u * d'⁻¹)) * u⁻¹ := by group
   _ = (d' * u * d'⁻¹) * (m' * u⁻¹) := by rw [<- e1]; group
   _ = (d' * u * d'⁻¹) * (u⁻¹ * m') := by rw [e3]
   _ = d' * u * d'⁻¹ * u⁻¹ * m' := by group
 intro d hd m hm; rw [<- h3] at hd; exact (Subgroup.mem_centralizer_iff.mp (hle hd) m hm).symm
theorem HCrit.conj_mul_inv_mem [Finite H] {D : Subgroup H} (hD : HCrit D) :
  ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), ∀ d ∈ D,
   o * d * o⁻¹ * d⁻¹ ∈ D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 haveI := hD.normal
 haveI hK := normal_centralizer_three H
 haveI hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have hMn : (D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1}).Normal := inferInstance
 let D₂ : Subgroup H :=
  {carrier := {d | d ∈ D ∧ ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H),
    o * d * o⁻¹ * d⁻¹ ∈ D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1}}
   mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; refine ⟨D.mul_mem ha hb, fun o ho => ?_⟩
    have e : o * (a * b) * o⁻¹ * (a * b)⁻¹ =
      (o * a * o⁻¹ * a⁻¹) * (a * (o * b * o⁻¹ * b⁻¹) * a⁻¹) := by group
    rw [e]; exact Subgroup.mul_mem _ (ha' o ho) (hMn.conj_mem _ (hb' o ho) a)
   one_mem' := ⟨D.one_mem, fun o _ => by
    rw [mul_one, mul_inv_cancel, inv_one, mul_one]
    exact Subgroup.one_mem _⟩
   inv_mem' := by
    rintro a ⟨ha, ha'⟩; refine ⟨D.inv_mem ha, fun o ho => ?_⟩
    have e : o * a⁻¹ * o⁻¹ * a⁻¹⁻¹ = a⁻¹ * (o * a * o⁻¹ * a⁻¹)⁻¹ * a⁻¹⁻¹ := by group
    rw [e]
    exact hMn.conj_mem _ (Subgroup.inv_mem _ (ha' o ho)) a⁻¹ }
 have hD₂n : D₂.Normal := by
  constructor; rintro d ⟨hd, hd'⟩ g; refine ⟨hD.normal.conj_mem d hd g, fun o ho => ?_⟩
  have e : o * (g * d * g⁻¹) * o⁻¹ * (g * d * g⁻¹)⁻¹ =
    g * ((g⁻¹ * o * g⁻¹⁻¹) * d * (g⁻¹ * o * g⁻¹⁻¹)⁻¹ * d⁻¹) * g⁻¹ := by group
  rw [e]; exact hMn.conj_mem _ (hd' _ (hOn.conj_mem o ho g⁻¹)) g
 have hle : D₂ ≤ D := fun d hd => hd.1
 have hlt : D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} < D :=
  lt_of_le_of_ne inf_le_left (fun e => hD.nle (e ▸ inf_le_right))
 obtain ⟨e, heD, heM, hcomm⟩ := exists_mem_not_mem_conj_mul_inv_mem
  (normalPCore_isPGroup (G := H) 2) hlt hD.le
  (fun g _ m hm => hMn.conj_mem m hm g) (fun g _ n hn => hD.normal.conj_mem n hn g)
 have hnle : ¬ D₂ ≤ Subgroup.centralizer {u : H | u ^ 3 = 1} := fun h =>
  heM ⟨heD, h (show e ∈ D₂ from ⟨heD, hcomm⟩)⟩
 have h3 := hD.min D₂ hD₂n hle hnle; intro o ho d hd; rw [<- h3] at hd; exact hd.2 o ho
theorem HCrit.sq_mem [Finite H] {D : Subgroup H} (hD : HCrit D) :
  ∀ d ∈ D, d * d ∈ D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
 classical
 haveI := hD.normal
 haveI hK := normal_centralizer_three H
 have hMn : (D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1}).Normal := inferInstance
 have hc3 := hD.conj_mul_inv_mem
 let D₃ : Subgroup H :=
  {carrier := {d | d ∈ D ∧ d * d ∈ D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1}}
   mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; refine ⟨D.mul_mem ha hb, ?_⟩
    have e : a * b * (a * b) = a * a * (a⁻¹ * b * a⁻¹⁻¹ * b⁻¹) * (b * b) := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ha'
     (hc3 a⁻¹ (hD.le (D.inv_mem ha)) b hb)) hb'
   one_mem' := ⟨D.one_mem, by
    rw [mul_one]
    exact Subgroup.one_mem _⟩
   inv_mem' := by
    rintro a ⟨ha, ha'⟩; refine ⟨D.inv_mem ha, ?_⟩; have e : a⁻¹ * a⁻¹ = (a * a)⁻¹ := by group
    rw [e]
    exact Subgroup.inv_mem _ ha' }
 have hD₃n : D₃.Normal := by
  constructor; rintro d ⟨hd, hd'⟩ g; refine ⟨hD.normal.conj_mem d hd g, ?_⟩
  have e : g * d * g⁻¹ * (g * d * g⁻¹) = g * (d * d) * g⁻¹ := by group
  rw [e]; exact hMn.conj_mem _ hd' g
 have hle : D₃ ≤ D := fun d hd => hd.1
 obtain ⟨e, heD, heK⟩ := SetLike.not_le_iff_exists.mp hD.nle
 obtain ⟨k, hk⟩ := exists_pow_two_pow_eq_one_of_mem_normalPCore (hD.le heD)
 have hex : ∃ n : ℕ, e ^ 2 ^ n ∈ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
  refine ⟨k, ?_⟩; rw [hk]; exact Subgroup.one_mem _
 have hj0 : Nat.find hex ≠ 0 := by
  intro h0; have h1 := Nat.find_spec hex; rw [h0, pow_zero, pow_one] at h1; exact heK h1
 obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj0
 have hmin : e ^ 2 ^ j ∉ Subgroup.centralizer {u : H | u ^ 3 = 1} :=
  Nat.find_min hex (by rw [hj]; exact Nat.lt_succ_self j)
 have hsq : e ^ 2 ^ j * e ^ 2 ^ j ∈ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
  have h1 := Nat.find_spec hex; rw [hj, pow_succ, pow_mul, pow_two] at h1; exact h1
 have hnle : ¬ D₃ ≤ Subgroup.centralizer {u : H | u ^ 3 = 1} := fun h =>
  hmin (h (show e ^ 2 ^ j ∈ D₃ from
   ⟨D.pow_mem heD _, D.mul_mem (D.pow_mem heD _) (D.pow_mem heD _), hsq⟩))
 have h3 := hD.min D₃ hD₃n hle hnle; intro d hd; rw [<- h3] at hd; exact hd.2
theorem exists_subgroup_one_pair {G : Type*} [Group G] {z : G} (hz : z * z = 1) :
  ∃ Z : Subgroup G, ∀ g : G, g ∈ Z ↔ g = 1 ∨ g = z := by
 have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_left hz
 let Z : Subgroup G :=
  {carrier := {g | g = 1 ∨ g = z}
   mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    ·exact Or.inl (mul_one 1)
    ·exact Or.inr (one_mul _)
    ·exact Or.inr (mul_one _)
    ·exact Or.inl hz
   one_mem' := Or.inl rfl
   inv_mem' := by
    rintro a (rfl | rfl)
    ·exact Or.inl inv_one
    ·exact Or.inr hzi }
 exact ⟨Z, fun g => Iff.rfl⟩
theorem M4G.z_mul_z (hG : M4G H x s) : x ^ 2 * x ^ 2 = 1 := by
 rw [<- pow_add]; exact hG.pow4
theorem M4G.sq_mem_core [Finite H] (hG : M4G H x s) : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨Z, hZ⟩ := exists_subgroup_one_pair hG.z_mul_z
 have hZn : Z.Normal := by
  constructor; intro n hn g; rcases (hZ n).mp hn with rfl | rfl
  ·rw [mul_one, mul_inv_cancel]
   exact (hZ 1).mpr (Or.inl rfl)
  ·rw [hG.zc g, mul_inv_cancel_right]
   exact (hZ _).mpr (Or.inr rfl)
 have hZp : IsPGroup 2 Z := by
  intro g; refine ⟨1, Subtype.ext ?_⟩; rcases (hZ g).mp g.2 with e | e
  ·simp [e]
  ·simp only [pow_one, Subgroup.coe_pow, Subgroup.coe_one]
   rw [e, pow_two, hG.z_mul_z]
 exact le_normalPCore hZn hZp ((hZ _).mpr (Or.inr rfl))
theorem M4G.s_comm_pow (hG : M4G H x s) (i : ℕ) : s * x ^ i = x ^ i * s :=
 (show Commute s x from hG.sx).pow_right i
theorem M4G.sq_mem_centralizer_three (hG : M4G H x s) :
  x ^ 2 ∈ Subgroup.centralizer {u : H | u ^ 3 = 1} :=
 Subgroup.mem_centralizer_iff.mpr fun u _ => hG.zc u
theorem M4G.involution_cases (hG : M4G H x s) {b : H} (hb : b * b = 1) (hbx : b * x = x * b) :
  b = 1 ∨ b = x ^ 2 ∨ b = s ∨ b = x ^ 2 * s := by
 have h6 : x ^ 6 = x ^ 2 := by
  rw [show 6 = 4 + 2 from rfl, pow_add, hG.pow4, one_mul]
 have hsq : ∀ i : ℕ, x ^ i * s * (x ^ i * s) = x ^ i * x ^ i := by
  intro i
  calc x ^ i * s * (x ^ i * s) = x ^ i * (s * x ^ i) * s := by group
   _ = x ^ i * (x ^ i * s) * s := by rw [hG.s_comm_pow]
   _ = x ^ i * x ^ i * (s * s) := by group
   _ = x ^ i * x ^ i := by rw [hG.ss, mul_one]
 obtain ⟨i, hi, e | e⟩ := hG.cent b hbx
 ·rw [e, <- pow_add] at hb
  interval_cases i
  ·left
   rw [e, pow_zero]
  ·exact absurd hb hG.sq_ne
  ·right
   left; exact e
  ·exact absurd (h6.symm.trans hb) hG.sq_ne
 ·rw [e, hsq, <- pow_add] at hb
  interval_cases i
  ·right
   right; left; rw [e, pow_zero, one_mul]
  ·exact absurd hb hG.sq_ne
  ·right
   right; right; exact e
  ·exact absurd (h6.symm.trans hb) hG.sq_ne
theorem HCrit.sq_mem_inf [Finite H] [Group.IsSolvable H] (hG : M4G H x s) {D : Subgroup H}
  (hD : HCrit D) :
  x ^ 2 ∈ D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} ∧
   ∀ m ∈ D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1}, m * m = 1 -> m = 1 ∨ m = x ^ 2 := by
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 haveI := hD.normal
 haveI hK := normal_centralizer_three H
 have hMn : (D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1}).Normal := inferInstance
 have h3el := (GCfg.three_elements hG.gcfg hG.sq_mem_core hG.xO).1
 have hzK := hG.sq_mem_centralizer_three; have hprimes := hG.gcfg.primes
 have hne : D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} ≠ ⊥ := by
  intro hbot
  have hsq1 : ∀ b ∈ D, b * b = 1 := fun b hb => by
   have h1 := hD.sq_mem b hb; rw [hbot] at h1; exact Subgroup.mem_bot.mp h1
  have hcom : ∀ a ∈ D, ∀ b ∈ D, a * b = b * a := fun a ha b hb => by
   have h1 := hD.conj_mul_inv_mem a (hD.le ha) b hb; rw [hbot] at h1
   exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp (Subgroup.mem_bot.mp h1))
  have hzD : x ^ 2 ∉ D := fun h => hG.sq_ne (by
   have h1 : x ^ 2 ∈ D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := ⟨h, hzK⟩; rw [hbot] at h1
   exact Subgroup.mem_bot.mp h1)
  have hxc : ∀ b ∈ D, b * x = x * b := by
   intro b hb; have hb' : x * b * x⁻¹ ∈ D := hD.normal.conj_mem b hb x
   rcases hG.b8 b (hsq1 b hb) (hcom b hb _ hb') with e | e
   ·exact (mul_inv_eq_iff_eq_mul.mp e).symm
   ·exfalso
    apply hzD; have e2 : x ^ 2 = b⁻¹ * (x * b * x⁻¹) := by rw [e, inv_mul_cancel_left]
    rw [e2]; exact D.mul_mem (D.inv_mem hb) hb'
  have hcases : ∀ b ∈ D, b = 1 ∨ b = s ∨ b = x ^ 2 * s := by
   intro b hb; rcases hG.involution_cases (hsq1 b hb) (hxc b hb) with e | e | e | e
   ·exact Or.inl e
   ·exact absurd (e ▸ hb) hzD
   ·exact Or.inr (Or.inl e)
   ·exact Or.inr (Or.inr e)
  have hnot : ¬ (s ∈ D ∧ x ^ 2 * s ∈ D) := by
   rintro ⟨h1, h2⟩; apply hzD
   have e : x ^ 2 = x ^ 2 * s * s := by rw [mul_assoc, hG.ss, mul_one]
   rw [e]; exact D.mul_mem h2 h1
  have huniq : ∀ b ∈ D, ∀ c ∈ D, b ≠ 1 -> c ≠ 1 -> b = c := by
   intro b hb c hc hb1 hc1; rcases hcases b hb with e | e | e
   ·exact absurd e hb1
   ·rcases hcases c hc with e' | e' | e'
    ·exact absurd e' hc1
    ·rw [e, e']
    ·exact absurd ⟨e ▸ hb, e' ▸ hc⟩ hnot
   ·rcases hcases c hc with e' | e' | e'
    ·exact absurd e' hc1
    ·exact absurd ⟨e' ▸ hc, e ▸ hb⟩ hnot
    ·rw [e, e']
  apply hD.nle; intro b hb; rw [Subgroup.mem_centralizer_iff]; intro u _; by_cases hb1 : b = 1
  ·rw [hb1, mul_one, one_mul]
  ·have hc : u * b * u⁻¹ ∈ D := hD.normal.conj_mem b hb u
   have hc1 : u * b * u⁻¹ ≠ 1 := fun e => hb1 (conj_eq_one_iff.mp e)
   have e := huniq b hb _ hc hb1 hc1; exact mul_inv_eq_iff_eq_mul.mp e.symm
 obtain ⟨P, hP⟩ := IsPGroup.exists_le_sylow (normalPCore_isPGroup (G := H) 2)
 have hgen : ∀ C : Subgroup H, (P : Subgroup H) ≤ C →
   (∀ w : H, w ^ 3 = 1 -> w ∈ C) -> ∀ a : H, a ∈ C := by
  intro C hPC hT a
  have h1 := eq_top_of_sylow_two_le_of_three_mem hprimes C P hPC (fun w hw => hT w (h3el w hw))
  rw [h1]; exact Subgroup.mem_top a
 have hzM : x ^ 2 ∈ D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
  obtain ⟨e₁, he₁, he₁b, hc⟩ := exists_mem_not_mem_conj_mul_inv_mem P.isPGroup'
   (bot_lt_iff_ne_bot.mpr hne) (inf_le_left.trans (hD.le.trans hP))
   (fun g _ m hm => by
    rw [Subgroup.mem_bot] at hm ⊢
    rw [hm, mul_one, mul_inv_cancel])
   (fun g _ n hn => hMn.conj_mem n hn g)
  have hall := hgen (Subgroup.centralizer {e₁})
   (fun g hg => by
    rw [Subgroup.mem_centralizer_iff]; intro h hh; rw [Set.mem_singleton_iff] at hh; rw [hh]
    exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hc g hg)))).symm)
   (fun w hw => by
    rw [Subgroup.mem_centralizer_iff]; intro h hh; rw [Set.mem_singleton_iff] at hh; rw [hh]
    exact (Subgroup.mem_centralizer_iff.mp he₁.2 w hw).symm)
  have hcen : ∀ a : H, a * e₁ = e₁ * a := fun a =>
   (Subgroup.mem_centralizer_iff.mp (hall a) e₁ rfl).symm
  rcases hG.cz e₁ hcen with e | e
  ·exact absurd (Subgroup.mem_bot.mpr e) he₁b
  ·exact e ▸ he₁
 refine ⟨hzM, ?_⟩; intro m hm hmm; by_contra hne2; have hm1 : m ≠ 1 := fun e => hne2 (Or.inl e)
 have hmz : m ≠ x ^ 2 := fun e => hne2 (Or.inr e)
 obtain ⟨Z, hZ⟩ := exists_subgroup_one_pair hG.z_mul_z; have hcomm := hD.comm
 let E : Subgroup H :=
  {carrier := {m | m ∈ D ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} ∧ m * m = 1}
   mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; refine ⟨Subgroup.mul_mem _ ha hb, ?_⟩
    calc a * b * (a * b) = a * (b * a) * b := by group
     _ = a * (a * b) * b := by rw [hcomm b hb.1 a ha]
     _ = (a * a) * (b * b) := by group
     _ = 1 := by rw [ha', hb', mul_one]
   one_mem' := ⟨Subgroup.one_mem _, mul_one 1⟩
   inv_mem' := by
    rintro a ⟨ha, ha'⟩; refine ⟨Subgroup.inv_mem _ ha, ?_⟩
    have e : a⁻¹ * a⁻¹ = (a * a)⁻¹ := by group
    rw [e, ha', inv_one] }
 have hZE : Z < E := by
  have hmE : m ∈ E := ⟨hm, hmm⟩
  refine SetLike.lt_iff_le_and_exists.mpr ⟨fun g hg => ?_, m, hmE, fun h => ?_⟩
  ·rcases (hZ g).mp hg with e | e
   ·rw [e]
    exact E.one_mem
   ·rw [e]
    exact ⟨hzM, hG.z_mul_z⟩
  ·exact hne2 ((hZ m).mp h)
 obtain ⟨m₁, hm₁E, hm₁Z, hc⟩ := exists_mem_not_mem_conj_mul_inv_mem P.isPGroup' hZE
  (fun g hg => inf_le_left.trans (hD.le.trans hP) hg.1)
  (fun g _ n hn => by
   rcases (hZ n).mp hn with e | e
   ·rw [e, mul_one, mul_inv_cancel]
    exact (hZ 1).mpr (Or.inl rfl)
   ·rw [e, hG.zc g, mul_inv_cancel_right]
    exact (hZ _).mpr (Or.inr rfl))
  (fun g _ n hn => ⟨hMn.conj_mem n hn.1 g, by
   calc g * n * g⁻¹ * (g * n * g⁻¹) = g * (n * n) * g⁻¹ := by group
    _ = 1 := by rw [hn.2, mul_one, mul_inv_cancel]⟩)
 have hZc : ∀ a : H, ∀ n ∈ Z, a * n * a⁻¹ = n := by
  intro a n hn; rcases (hZ n).mp hn with e | e
  ·rw [e, mul_one, mul_inv_cancel]
  ·rw [e, hG.zc a, mul_inv_cancel_right]
 let C : Subgroup H :=
  {carrier := {a | a * m₁ * a⁻¹ * m₁⁻¹ ∈ Z}
   mul_mem' := by
    intro a b ha hb
    have e : a * b * m₁ * (a * b)⁻¹ * m₁⁻¹ =
      (a * (b * m₁ * b⁻¹ * m₁⁻¹) * a⁻¹) * (a * m₁ * a⁻¹ * m₁⁻¹) := by group
    change a * b * m₁ * (a * b)⁻¹ * m₁⁻¹ ∈ Z; rw [e, hZc a _ hb]; exact Z.mul_mem hb ha
   one_mem' := by
    change 1 * m₁ * 1⁻¹ * m₁⁻¹ ∈ Z; rw [one_mul, inv_one, mul_one, mul_inv_cancel]
    exact Z.one_mem
   inv_mem' := by
    intro a ha
    have e : a⁻¹ * m₁ * a⁻¹⁻¹ * m₁⁻¹ = a⁻¹ * (a * m₁ * a⁻¹ * m₁⁻¹)⁻¹ * a⁻¹⁻¹ := by group
    change a⁻¹ * m₁ * a⁻¹⁻¹ * m₁⁻¹ ∈ Z; rw [e, hZc a⁻¹ _ (Z.inv_mem ha)]
    exact Z.inv_mem ha }
 have hall := hgen C (fun g hg => hc g hg) (fun w hw => by
  change w * m₁ * w⁻¹ * m₁⁻¹ ∈ Z; have e := Subgroup.mem_centralizer_iff.mp hm₁E.1.2 w hw
  rw [e, mul_inv_cancel_right, mul_inv_cancel]
  exact Z.one_mem)
 apply hG.four m₁ hm₁E.2 (fun e => hm₁Z (e ▸ Z.one_mem))
  (fun e => hm₁Z ((hZ m₁).mpr (Or.inr e)))
 intro a; have h1 : a * m₁ * a⁻¹ * m₁⁻¹ ∈ Z := hall a; rcases (hZ _).mp h1 with e | e
 ·exact Or.inl (mul_inv_eq_one.mp e)
 ·right
  have e2 := mul_inv_eq_iff_eq_mul.mp e; rw [e2, hG.zc m₁]
structure Inv3 {H : Type} [Group H] (x : H) (E : Subgroup H) : Prop where
 cx : ∀ e ∈ E, x * e * x⁻¹ ∈ E
 co : ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), ∀ e ∈ E, o * e * o⁻¹ ∈ E
 cu : ∀ u : H, u ^ 3 = 1 -> ∀ e ∈ E, u * e * u⁻¹ ∈ E
theorem exists_quotient_map {G : Type} [Group G] (L M : Subgroup G)
  (hcen : ∀ l ∈ L, ∀ m ∈ M, l * m = m * l)
  (hcomm : ∀ a ∈ L, ∀ b ∈ L, a * b * a⁻¹ * b⁻¹ ∈ M) (hsq : ∀ l ∈ L, l * l ∈ M) :
  ∃ (Q : Type) (_ : CommGroup Q) (ρ : G -> Q) (Φ : G -> Q →* Q), (∀ q : Q, q * q = 1) ∧
   (∀ a ∈ L, ∀ b ∈ L, ρ (a * b) = ρ a * ρ b) ∧ (∀ a ∈ L, ρ a = 1 ↔ a ∈ M) ∧
   (∀ q : Q, ∃ a ∈ L, ρ a = q) ∧
   (∀ g : G, (∀ l ∈ L, g * l * g⁻¹ ∈ L) -> (∀ m ∈ M, g * m * g⁻¹ ∈ M) →
    ∀ a ∈ L, Φ g (ρ a) = ρ (g * a * g⁻¹)) := by
 classical
 haveI hN : (M.subgroupOf L).Normal := ⟨fun n hn g => by
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  change (g : G) * (n : G) * (g : G)⁻¹ ∈ M; rw [hcen g g.2 n hn, mul_inv_cancel_right]
  exact hn⟩
 have hc : ∀ a b : L ⧸ M.subgroupOf L, a * b = b * a := by
  intro a b
  induction a using QuotientGroup.induction_on with
  | _ a =>
   induction b using QuotientGroup.induction_on with
   | _ b =>
    rw [<- QuotientGroup.mk_mul, <- QuotientGroup.mk_mul, QuotientGroup.eq,
     Subgroup.mem_subgroupOf]
    have e : (((a * b)⁻¹ * (b * a) : L) : G) =
      (b : G)⁻¹ * (a : G)⁻¹ * (b : G)⁻¹⁻¹ * (a : G)⁻¹⁻¹ := by
     simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [e]; exact hcomm _ (L.inv_mem b.2) _ (L.inv_mem a.2)
 have h1 : ∀ q : L ⧸ M.subgroupOf L, q * q = 1 := by
  intro q
  induction q using QuotientGroup.induction_on with
  | _ a =>
   rw [<- QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
   exact hsq a a.2
 let ρ : G -> L ⧸ M.subgroupOf L := fun a =>
  if h : a ∈ L then (QuotientGroup.mk ⟨a, h⟩ : L ⧸ M.subgroupOf L) else 1
 have hρ : ∀ a (h : a ∈ L), ρ a = (QuotientGroup.mk ⟨a, h⟩ : L ⧸ M.subgroupOf L) :=
  fun a h => dif_pos h
 have h2 : ∀ a ∈ L, ∀ b ∈ L, ρ (a * b) = ρ a * ρ b := by
  intro a ha b hb; rw [hρ _ (L.mul_mem ha hb), hρ _ ha, hρ _ hb, <- QuotientGroup.mk_mul]; rfl
 have h3 : ∀ a ∈ L, ρ a = 1 ↔ a ∈ M := by
  intro a ha; rw [hρ _ ha, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
 have h4 : ∀ q : L ⧸ M.subgroupOf L, ∃ a ∈ L, ρ a = q := by
  intro q
  induction q using QuotientGroup.induction_on with
  | _ a => exact ⟨a, a.2, hρ _ a.2⟩
 let conjHom : ∀ g : G, (∀ l ∈ L, g * l * g⁻¹ ∈ L) -> (L →* L) := fun g hg =>
  {toFun := fun l => ⟨g * l * g⁻¹, hg l l.2⟩
   map_one' := Subtype.ext (by
    change g * 1 * g⁻¹ = 1
    rw [mul_one, mul_inv_cancel])
   map_mul' := fun a b => Subtype.ext (by
    change g * ((a : G) * (b : G)) * g⁻¹ = g * (a : G) * g⁻¹ * (g * (b : G) * g⁻¹)
    group) }
 let Φ : G -> (L ⧸ M.subgroupOf L) →* (L ⧸ M.subgroupOf L) := fun g =>
  if h : (∀ l ∈ L, g * l * g⁻¹ ∈ L) ∧ (∀ m ∈ M, g * m * g⁻¹ ∈ M) then
   QuotientGroup.map (M.subgroupOf L) (M.subgroupOf L) (conjHom g h.1) (fun n hn => by
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    exact h.2 _ (Subgroup.mem_subgroupOf.mp hn))
  else MonoidHom.id _
 have h5 : ∀ g : G, (∀ l ∈ L, g * l * g⁻¹ ∈ L) -> (∀ m ∈ M, g * m * g⁻¹ ∈ M) →
   ∀ a ∈ L, Φ g (ρ a) = ρ (g * a * g⁻¹) := by
  intro g hg hgM a ha
  have hΦ : Φ g = QuotientGroup.map (M.subgroupOf L) (M.subgroupOf L) (conjHom g hg)
    (fun n hn => by
     rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
     exact hgM _ (Subgroup.mem_subgroupOf.mp hn)) := dif_pos ⟨hg, hgM⟩
  rw [hΦ, hρ _ ha, hρ _ (hg a ha)]; rfl
 exact ⟨L ⧸ M.subgroupOf L,
  {(inferInstance : Group (L ⧸ M.subgroupOf L)) with mul_comm := hc }, ρ, Φ, h1, h2, h3, h4,
  h5⟩
theorem eq_one_of_five_relations {Q : Type*} [CommGroup Q] (hsq : ∀ q : Q, q * q = 1)
  {F P₁ P₂ Q₁ Q₂ R₁ R₂ : Q} (n0 : F * P₁ * P₂ = 1) (n1 : F * Q₁ * R₂ = 1)
  (n2 : F * R₁ * Q₂ = 1) (d1 : P₁ * Q₁ * R₁ = 1) (d2 : P₂ * Q₂ * R₂ = 1) : F = 1 := by
 have key : ∀ a b c : Q, a * b * c = 1 -> c = a * b := by
  intro a b c h
  calc c = (a * b) * (a * b) * c := by rw [hsq, one_mul]
   _ = (a * b) * (a * b * c) := by rw [mul_assoc]
   _ = a * b := by rw [h, mul_one]
 have e1 := key _ _ _ n0; have e2 := key _ _ _ d1; have e3 := key _ _ _ n2; have e4 := key _ _ _ d2
 rw [e4, e1, e3, e2] at n1
 have e5 : F * Q₁ * (F * P₁ * (F * (P₁ * Q₁))) = F * ((F * F) * (P₁ * P₁) * (Q₁ * Q₁)) := by
  simp only [mul_assoc, mul_comm, mul_left_comm]
 rw [e5] at n1; simp only [hsq, mul_one] at n1; exact n1
theorem exists_four_group_of_irreducible {Q : Type*} [CommGroup Q] (hsq : ∀ q : Q, q * q = 1)
  (X : Q →* Q) (T : Set (Q →* Q)) (hX : ∀ q, X (X q) = q)
  (hT3 : ∀ A ∈ T, ∀ q, A (A (A q)) = q) (hXA : ∀ A ∈ T, ∀ q, X (A (X q)) = A (A q))
  (hcomm : ∀ A ∈ T, ∀ A' ∈ T, ∀ q, A (A' q) = A' (A q))
  (hcl : ∀ A ∈ T, ∀ A' ∈ T, ∃ A'' ∈ T, ∀ q, A'' q = A (A' q))
  (hirr : ∀ S : Subgroup Q, (∀ q ∈ S, X q ∈ S) -> (∀ A ∈ T, ∀ q ∈ S, A q ∈ S) →
   S = ⊥ ∨ S = ⊤)
  {B : Q →* Q} (hB : B ∈ T) (hB1 : ∃ q, B q ≠ q) :
  ∃ F : Q, F ≠ 1 ∧ X F = F ∧ F * B F * B (B F) = 1 ∧
   ∀ q : Q, q = 1 ∨ q = F ∨ q = B F ∨ q = B (B F) := by
 have hinv : ∀ q : Q, q⁻¹ = q := fun q => inv_eq_of_mul_eq_one_left (hsq q)
 have hfix : ∀ A ∈ T, (∀ q, A q = q) ∨ (∀ q, A q = q -> q = 1) := by
  intro A hA
  let S : Subgroup Q :=
   {carrier := {q | A q = q}
    mul_mem' := by
     intro a b ha hb; change A (a * b) = a * b
     rw [map_mul, show A a = a from ha, show A b = b from hb]
    one_mem' := map_one A
    inv_mem' := by
     intro a ha; change A a⁻¹ = a⁻¹
     rw [map_inv, show A a = a from ha] }
  have hSX : ∀ q ∈ S, X q ∈ S := by
   intro q hq; change A (X q) = X q; have h1 := hXA A hA (X q)
   rw [hX, show A q = q from hq] at h1
   have h2 := congrArg A h1; rw [hT3 A hA] at h2; exact h2
  have hST : ∀ A' ∈ T, ∀ q ∈ S, A' q ∈ S := by
   intro A' hA' q hq; change A (A' q) = A' q; rw [hcomm A hA A' hA', show A q = q from hq]
  rcases hirr S hSX hST with e | e
  ·right
   intro q hq; have h1 : q ∈ S := hq; rw [e] at h1; exact Subgroup.mem_bot.mp h1
  ·left
   intro q
   have h1 : q ∈ S := by
    rw [e]; exact Subgroup.mem_top q
   exact h1
 have hnorm : ∀ A ∈ T, (∀ q, A q = q -> q = 1) -> ∀ q, q * A q * A (A q) = 1 := by
  intro A hA hf q; apply hf
  rw [map_mul, map_mul, hT3 A hA, mul_comm (A q * A (A q)) q, mul_assoc]
 obtain ⟨q₀, hq₀⟩ := hB1
 have hBf : ∀ q, B q = q -> q = 1 := by
  rcases hfix B hB with h | h
  ·exact absurd (h q₀) hq₀
  ·exact h
 have hNB := hnorm B hB hBf; have hq₀1 : q₀ ≠ 1 := fun e => hq₀ (by rw [e, map_one])
 obtain ⟨F, hF1, hXF⟩ : ∃ F : Q, F ≠ 1 ∧ X F = F := by
  by_cases h : q₀ * X q₀ = 1
  ·refine ⟨q₀, hq₀1, ?_⟩
   exact (inv_eq_of_mul_eq_one_right h).symm.trans (hinv q₀)
  ·refine ⟨q₀ * X q₀, h, ?_⟩
   rw [map_mul, hX, mul_comm]
 have hrel := hNB F
 have key : ∀ a b c : Q, a * b * c = 1 -> c = a * b := by
  intro a b c h
  calc c = (a * b) * (a * b) * c := by rw [hsq, one_mul]
   _ = (a * b) * (a * b * c) := by rw [mul_assoc]
   _ = a * b := by rw [h, mul_one]
 have hab : F * B F = B (B F) := (key _ _ _ hrel).symm
 have hac : F * B (B F) = B F := by
  rw [<- hab, <- mul_assoc, hsq, one_mul]
 have hbc : B F * B (B F) = F := by
  rw [<- hab, mul_comm F (B F), <- mul_assoc, hsq, one_mul]
 let S : Subgroup Q :=
  {carrier := {q | q = 1 ∨ q = F ∨ q = B F ∨ q = B (B F)}
   mul_mem' := by
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
    ·exact Or.inl (mul_one 1)
    ·exact Or.inr (Or.inl (one_mul _))
    ·exact Or.inr (Or.inr (Or.inl (one_mul _)))
    ·exact Or.inr (Or.inr (Or.inr (one_mul _)))
    ·exact Or.inr (Or.inl (mul_one _))
    ·exact Or.inl (hsq _)
    ·exact Or.inr (Or.inr (Or.inr hab))
    ·exact Or.inr (Or.inr (Or.inl hac))
    ·exact Or.inr (Or.inr (Or.inl (mul_one _)))
    ·exact Or.inr (Or.inr (Or.inr ((mul_comm _ _).trans hab)))
    ·exact Or.inl (hsq _)
    ·exact Or.inr (Or.inl hbc)
    ·exact Or.inr (Or.inr (Or.inr (mul_one _)))
    ·exact Or.inr (Or.inr (Or.inl ((mul_comm _ _).trans hac)))
    ·exact Or.inr (Or.inl ((mul_comm _ _).trans hbc))
    ·exact Or.inl (hsq _)
   one_mem' := Or.inl rfl
   inv_mem' := by
    intro a ha; rw [hinv a]
    exact ha }
 have hXBF : X (B F) = B (B F) := by
  have h1 := hXA B hB F; rwa [hXF] at h1
 have hSX : ∀ q ∈ S, X q ∈ S := by
  rintro q (rfl | rfl | rfl | rfl)
  ·exact Or.inl (map_one X)
  ·exact Or.inr (Or.inl hXF)
  ·exact Or.inr (Or.inr (Or.inr hXBF))
  ·refine Or.inr (Or.inr (Or.inl ?_))
   rw [<- hXBF, hX]
 have hAF : ∀ A ∈ T, A F = F ∨ A F = B F ∨ A F = B (B F) := by
  intro A hA; obtain ⟨A₁, hA₁, hA₁e⟩ := hcl A hA B hB; obtain ⟨A₂, hA₂, hA₂e⟩ := hcl A₁ hA₁ B hB
  rcases hfix A hA with h0 | h0
  ·exact Or.inl (h0 F)
  rcases hfix A₁ hA₁ with h1 | h1
  ·right
   right; have e := h1 (B (B F)); rw [hA₁e, hT3 B hB] at e; exact e
  rcases hfix A₂ hA₂ with h2 | h2
  ·right
   left; have e := h2 (B F); rw [hA₂e, hA₁e, hT3 B hB] at e; exact e
  exfalso; apply hF1; have n0 := hnorm A hA h0 F; have n1 := hnorm A₁ hA₁ h1 F
  have n2 := hnorm A₂ hA₂ h2 F; have hBA : ∀ q, B (A q) = A (B q) := fun q => hcomm B hB A hA q
  simp only [hA₁e, hBA] at n1; simp only [hA₂e, hA₁e, hBA, hT3 B hB] at n2
  have d1 : A F * A (B F) * A (B (B F)) = 1 := by
   rw [<- map_mul, <- map_mul, hrel, map_one]
  have d2 : A (A F) * A (A (B F)) * A (A (B (B F))) = 1 := by
   rw [<- map_mul, <- map_mul, <- map_mul, <- map_mul, hrel, map_one, map_one]
  exact eq_one_of_five_relations hsq n0 n1 n2 d1 d2
 have hST : ∀ A ∈ T, ∀ q ∈ S, A q ∈ S := by
  intro A hA; have hBA : ∀ q, A (B q) = B (A q) := fun q => hcomm A hA B hB q
  rintro q (rfl | rfl | rfl | rfl)
  ·exact Or.inl (map_one A)
  ·rcases hAF A hA with e | e | e
   ·exact Or.inr (Or.inl e)
   ·exact Or.inr (Or.inr (Or.inl e))
   ·exact Or.inr (Or.inr (Or.inr e))
  ·rw [hBA]
   rcases hAF A hA with e | e | e
   ·exact Or.inr (Or.inr (Or.inl (by rw [e])))
   ·exact Or.inr (Or.inr (Or.inr (by rw [e])))
   ·exact Or.inr (Or.inl (by rw [e, hT3 B hB]))
  ·rw [hBA, hBA]
   rcases hAF A hA with e | e | e
   ·exact Or.inr (Or.inr (Or.inr (by rw [e])))
   ·exact Or.inr (Or.inl (by rw [e, hT3 B hB]))
   ·exact Or.inr (Or.inr (Or.inl (by rw [e, hT3 B hB])))
 refine ⟨F, hF1, hXF, hrel, fun q => ?_⟩
 rcases hirr S hSX hST with e | e
 ·exfalso
  apply hF1; have h1 : F ∈ S := Or.inr (Or.inl rfl); rw [e] at h1; exact Subgroup.mem_bot.mp h1
 ·have h1 : q ∈ S := by
   rw [e]; exact Subgroup.mem_top q
  exact h1
theorem exists_four_group_section [Finite H] [Group.IsSolvable H] (hG : M4G H x s)
  {D L : Subgroup H} (hD : HCrit D) (hLi : Inv3 x L) (hLD : L ≤ D)
  (hLK : ¬ L ≤ Subgroup.centralizer {u : H | u ^ 3 = 1})
  (hLmin : ∀ L' : Subgroup H, Inv3 x L' -> L' ≤ L -> ¬ L' ≤ Subgroup.centralizer {u : H | u ^ 3 = 1} -> L' = L) :
  ∃ f u₀ : H, u₀ ^ 3 = 1 ∧ f ∈ L ∧ f ∉ Subgroup.centralizer {u : H | u ^ 3 = 1} ∧
   x * f * x⁻¹ * f⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} ∧
   x * (u₀ * f * u₀⁻¹) * x⁻¹ * (f * (u₀ * f * u₀⁻¹))⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} ∧
   u₀ * (u₀ * f * u₀⁻¹) * u₀⁻¹ * (f * (u₀ * f * u₀⁻¹))⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} ∧
   ∀ l ∈ L, l ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} ∨ l * f⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} ∨ l * (u₀ * f * u₀⁻¹)⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} ∨
    l * (f * (u₀ * f * u₀⁻¹))⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 haveI hKn := normal_centralizer_three H
 haveI hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 obtain ⟨-, hSi, hSii, -⟩ := GCfg.three_elements hG.gcfg hG.sq_mem_core hG.xO
 have hScl := fun (u u' : H) (hu : u ^ 3 = 1) (hu' : u' ^ 3 = 1) =>
  GCfg.exists_three_mul hG.gcfg hG.sq_mem_core hG.xO hu hu'
 have hLO : L ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := hLD.trans hD.le
 have hcen : ∀ l ∈ L, ∀ m ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1}, l * m = m * l := fun l hl m hm =>
  hD.comm l (hLD hl) m ⟨hLD hm.1, hm.2⟩
 have hcommLM : ∀ a ∈ L, ∀ b ∈ L, a * b * a⁻¹ * b⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := fun a ha b hb =>
  ⟨L.mul_mem (L.mul_mem (L.mul_mem ha hb) (L.inv_mem ha)) (L.inv_mem hb),
   (hD.conj_mul_inv_mem a (hLO ha) b (hLD hb)).2⟩
 have hsqLM : ∀ l ∈ L, l * l ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := fun l hl =>
  ⟨L.mul_mem hl hl, (hD.sq_mem l (hLD hl)).2⟩
 obtain ⟨Q, instQ, ρ, Φ, hQsq, hρmul, hρone, hρsurj, hΦ0⟩ :=
  exists_quotient_map L (L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1}) hcen hcommLM hsqLM
 have hQinv : ∀ q : Q, q⁻¹ = q := fun q => inv_eq_of_mul_eq_one_left (hQsq q)
 have hρ1 : ρ 1 = 1 := (hρone 1 L.one_mem).mpr (Subgroup.one_mem _)
 have hρinv : ∀ b ∈ L, ρ b⁻¹ = ρ b := by
  intro b hb; have h1 := hρmul b⁻¹ (L.inv_mem hb) b hb; rw [inv_mul_cancel, hρ1] at h1
  exact (eq_inv_of_mul_eq_one_left h1.symm).trans (hQinv _)
 have hρeq : ∀ a ∈ L, ∀ b ∈ L, ρ a = ρ b -> a * b⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
  intro a ha b hb e
  rw [<- hρone _ (L.mul_mem ha (L.inv_mem hb)), hρmul a ha _ (L.inv_mem hb), hρinv b hb, e]
  exact hQsq _
 have hΦ : ∀ g : H, (∀ l ∈ L, g * l * g⁻¹ ∈ L) -> ∀ a ∈ L, Φ g (ρ a) = ρ (g * a * g⁻¹) :=
  fun g hg a ha => hΦ0 g hg (fun m hm => ⟨hg m hm.1, hKn.conj_mem m hm.2 g⟩) a ha
 have hxL : ∀ l ∈ L, x * l * x⁻¹ ∈ L := hLi.cx
 have huL : ∀ u : H, u ^ 3 = 1 -> ∀ l ∈ L, u * l * u⁻¹ ∈ L := hLi.cu
 have hE2 : ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), ∀ a ∈ L, ρ (o * a * o⁻¹) = ρ a := by
  intro o ho a ha
  have h1 : o * a * o⁻¹ * a⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} :=
   ⟨L.mul_mem (hLi.co o ho a ha) (L.inv_mem ha), (hD.conj_mul_inv_mem o ho a (hLD ha)).2⟩
  have e : o * a * o⁻¹ = (o * a * o⁻¹ * a⁻¹) * a := by group
  rw [e, hρmul _ h1.1 a ha, (hρone _ h1.1).mpr h1, one_mul]
 have hu2 : ∀ u : H, u ^ 3 = 1 -> u⁻¹ = u * u := fun u hu =>
  inv_eq_of_mul_eq_one_right (by rw [<- hu, pow_succ, pow_two, mul_assoc])
 have hui : ∀ u : H, u ^ 3 = 1 -> u⁻¹ ^ 3 = 1 := fun u hu => by rw [inv_pow, hu, inv_one]
 have hxx : ∀ a : H, x * (x * a * x⁻¹) * x⁻¹ = a := by
  intro a
  have e : x * (x * a * x⁻¹) * x⁻¹ = x ^ 2 * a * (x ^ 2)⁻¹ := by
   rw [pow_two]; group
  rw [e, <- hG.zc a, mul_inv_cancel_right]
 have hX : ∀ q, Φ x (Φ x q) = q := by
  intro q; obtain ⟨a, ha, rfl⟩ := hρsurj q; rw [hΦ x hxL a ha, hΦ x hxL _ (hxL a ha), hxx]
 have hT3 : ∀ A ∈ {A : Q →* Q | ∃ u : H, u ^ 3 = 1 ∧ A = Φ u}, ∀ q, A (A (A q)) = q := by
  rintro A ⟨u, hu, rfl⟩ q; obtain ⟨a, ha, rfl⟩ := hρsurj q
  rw [hΦ u (huL u hu) a ha, hΦ u (huL u hu) _ (huL u hu a ha),
   hΦ u (huL u hu) _ (huL u hu _ (huL u hu a ha))]
  have e : u * (u * (u * a * u⁻¹) * u⁻¹) * u⁻¹ = u ^ 3 * a * (u ^ 3)⁻¹ := by
   rw [pow_succ, pow_two]; group
  rw [e, hu, one_mul, inv_one, mul_one]
 have hXA : ∀ A ∈ {A : Q →* Q | ∃ u : H, u ^ 3 = 1 ∧ A = Φ u}, ∀ q,
   Φ x (A (Φ x q)) = A (A q) := by
  rintro A ⟨u, hu, rfl⟩ q; obtain ⟨a, ha, rfl⟩ := hρsurj q
  rw [hΦ x hxL a ha, hΦ u (huL u hu) _ (hxL a ha), hΦ x hxL _ (huL u hu _ (hxL a ha)),
   hΦ u (huL u hu) a ha, hΦ u (huL u hu) _ (huL u hu a ha)]
  have ho := hSi u hu
  have e1 : x * a * x⁻¹ = x⁻¹ * a * x := by
   calc x * a * x⁻¹ = x⁻¹ * (x * (x * a * x⁻¹) * x⁻¹) * x := by group
    _ = x⁻¹ * a * x := by rw [hxx]
  have e2 : x * (u * (x * a * x⁻¹) * u⁻¹) * x⁻¹ =
    (x * u * x⁻¹ * u) * (u⁻¹ * a * u⁻¹⁻¹) * (x * u * x⁻¹ * u)⁻¹ := by
   rw [e1]; group
  have e3 : u * (u * a * u⁻¹) * u⁻¹ = u⁻¹ * a * u⁻¹⁻¹ := by
   have e4 : u * (u * a * u⁻¹) * u⁻¹ = (u * u) * a * (u * u)⁻¹ := by group
   rw [e4, <- hu2 u hu]
  rw [e2, e3, hE2 _ ho _ (huL u⁻¹ (hui u hu) a ha)]
 have hcomm : ∀ A ∈ {A : Q →* Q | ∃ u : H, u ^ 3 = 1 ∧ A = Φ u},
   ∀ A' ∈ {A : Q →* Q | ∃ u : H, u ^ 3 = 1 ∧ A = Φ u}, ∀ q, A (A' q) = A' (A q) := by
  rintro A ⟨u, hu, rfl⟩ A' ⟨u', hu', rfl⟩ q; obtain ⟨a, ha, rfl⟩ := hρsurj q
  rw [hΦ u' (huL u' hu') a ha, hΦ u (huL u hu) _ (huL u' hu' a ha), hΦ u (huL u hu) a ha,
   hΦ u' (huL u' hu') _ (huL u hu a ha)]
  have e : u * (u' * a * u'⁻¹) * u⁻¹ =
    (u * u' * u⁻¹ * u'⁻¹) * (u' * (u * a * u⁻¹) * u'⁻¹) * (u * u' * u⁻¹ * u'⁻¹)⁻¹ := by
   group
  rw [e, hE2 _ (hSii u u' hu hu') _ (huL u' hu' _ (huL u hu a ha))]
 have hcl : ∀ A ∈ {A : Q →* Q | ∃ u : H, u ^ 3 = 1 ∧ A = Φ u},
   ∀ A' ∈ {A : Q →* Q | ∃ u : H, u ^ 3 = 1 ∧ A = Φ u},
   ∃ A'' ∈ {A : Q →* Q | ∃ u : H, u ^ 3 = 1 ∧ A = Φ u}, ∀ q, A'' q = A (A' q) := by
  rintro A ⟨u, hu, rfl⟩ A' ⟨u', hu', rfl⟩; obtain ⟨u'', hu'', ho⟩ := hScl u u' hu hu'
  refine ⟨Φ u'', ⟨u'', hu'', rfl⟩, fun q => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hρsurj q
  rw [hΦ u' (huL u' hu') a ha, hΦ u (huL u hu) _ (huL u' hu' a ha)]
  have e : u * (u' * a * u'⁻¹) * u⁻¹ =
    u'' * ((u''⁻¹ * (u * u')) * a * (u''⁻¹ * (u * u'))⁻¹) * u''⁻¹ := by group
  rw [e, <- hΦ u'' (huL u'' hu'') _ (hLi.co _ ho a ha), hE2 _ ho a ha]
 have hirr : ∀ S : Subgroup Q, (∀ q ∈ S, Φ x q ∈ S) →
   (∀ A ∈ {A : Q →* Q | ∃ u : H, u ^ 3 = 1 ∧ A = Φ u}, ∀ q ∈ S, A q ∈ S) →
   S = ⊥ ∨ S = ⊤ := by
  intro S hSX hST
  let LS : Subgroup H :=
   {carrier := {l | l ∈ L ∧ ρ l ∈ S}
    mul_mem' := by
     rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; refine ⟨L.mul_mem ha hb, ?_⟩; rw [hρmul a ha b hb]
     exact S.mul_mem ha' hb'
    one_mem' := ⟨L.one_mem, by
     rw [hρ1]
     exact S.one_mem⟩
    inv_mem' := by
     rintro a ⟨ha, ha'⟩; refine ⟨L.inv_mem ha, ?_⟩; rw [hρinv a ha]
     exact ha' }
  have hLSi : Inv3 x LS :=
   {cx := fun e he => ⟨hxL e he.1, by
     rw [<- hΦ x hxL e he.1]
     exact hSX _ he.2⟩
    co := fun o ho e he => ⟨hLi.co o ho e he.1, by
     rw [hE2 o ho e he.1]
     exact he.2⟩
    cu := fun u hu e he => ⟨huL u hu e he.1, by
     rw [<- hΦ u (huL u hu) e he.1]
     exact hST _ ⟨u, hu, rfl⟩ _ he.2⟩ }
  by_cases hle : LS ≤ Subgroup.centralizer {u : H | u ^ 3 = 1}
  ·left
   rw [eq_bot_iff]; intro q hq; obtain ⟨a, ha, rfl⟩ := hρsurj q; have h1 : a ∈ LS := ⟨ha, hq⟩
   exact Subgroup.mem_bot.mpr ((hρone a ha).mpr ⟨ha, hle h1⟩)
  ·right
   have h1 := hLmin LS hLSi (fun l hl => hl.1) hle
   rw [eq_top_iff]; intro q _; obtain ⟨a, ha, rfl⟩ := hρsurj q; rw [<- h1] at ha; exact ha.2
 obtain ⟨l₀, hl₀L, hl₀K⟩ := SetLike.not_le_iff_exists.mp hLK
 obtain ⟨u₀, hu₀, hu₀l⟩ : ∃ u₀ : H, u₀ ^ 3 = 1 ∧ u₀ * l₀ ≠ l₀ * u₀ := by
  by_contra hno
  push_neg at hno
  exact hl₀K (Subgroup.mem_centralizer_iff.mpr fun u hu => hno u hu)
 have hB1 : ∃ q, Φ u₀ q ≠ q := by
  refine ⟨ρ l₀, fun e => hu₀l ?_⟩
  rw [hΦ u₀ (huL u₀ hu₀) l₀ hl₀L] at e; have hc := hρeq _ (huL u₀ hu₀ l₀ hl₀L) l₀ hl₀L e
  have hc' : l₀⁻¹ * (u₀ * l₀ * u₀⁻¹) ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
   have e2 : l₀⁻¹ * (u₀ * l₀ * u₀⁻¹) = u₀ * l₀ * u₀⁻¹ * l₀⁻¹ := by
    calc l₀⁻¹ * (u₀ * l₀ * u₀⁻¹) = l₀⁻¹ * ((u₀ * l₀ * u₀⁻¹ * l₀⁻¹) * l₀) := by group
     _ = l₀⁻¹ * (l₀ * (u₀ * l₀ * u₀⁻¹ * l₀⁻¹)) := by rw [hcen l₀ hl₀L _ hc]
     _ = u₀ * l₀ * u₀⁻¹ * l₀⁻¹ := by group
   rw [e2]; exact hc
  obtain ⟨k, hk⟩ := exists_pow_two_pow_eq_one_of_mem_normalPCore (hLO hc'.1)
  have hconj : u₀ * l₀ * u₀⁻¹ = l₀ * (l₀⁻¹ * (u₀ * l₀ * u₀⁻¹)) := by group
  have h1 := eq_one_of_conj_eq_mul_of_pow_three hu₀ hconj
   (Subgroup.mem_centralizer_iff.mp hc'.2 u₀ hu₀) hk
  rw [h1, mul_one] at hconj; exact mul_inv_eq_iff_eq_mul.mp hconj
 obtain ⟨F, hF1, hXF, hrel, hall⟩ := exists_four_group_of_irreducible hQsq (Φ x)
  {A : Q →* Q | ∃ u : H, u ^ 3 = 1 ∧ A = Φ u} hX hT3 hXA hcomm hcl hirr
  (B := Φ u₀) ⟨u₀, hu₀, rfl⟩ hB1
 obtain ⟨f, hfL, rfl⟩ := hρsurj F; have hjL : u₀ * f * u₀⁻¹ ∈ L := huL u₀ hu₀ f hfL
 have hkL : u₀ * (u₀ * f * u₀⁻¹) * u₀⁻¹ ∈ L := huL u₀ hu₀ _ hjL
 have hρj : Φ u₀ (ρ f) = ρ (u₀ * f * u₀⁻¹) := hΦ u₀ (huL u₀ hu₀) f hfL
 have hρk : Φ u₀ (ρ (u₀ * f * u₀⁻¹)) = ρ (u₀ * (u₀ * f * u₀⁻¹) * u₀⁻¹) :=
  hΦ u₀ (huL u₀ hu₀) _ hjL
 rw [hρj, hρk] at hrel hall; have hfjL : f * (u₀ * f * u₀⁻¹) ∈ L := L.mul_mem hfL hjL
 have hkfj : ρ (u₀ * (u₀ * f * u₀⁻¹) * u₀⁻¹) = ρ (f * (u₀ * f * u₀⁻¹)) := by
  rw [hρmul f hfL _ hjL]
  have h1 : ρ (u₀ * (u₀ * f * u₀⁻¹) * u₀⁻¹) = (ρ f * ρ (u₀ * f * u₀⁻¹))⁻¹ :=
   eq_inv_of_mul_eq_one_right hrel
  rw [h1, hQinv]
 refine ⟨f, u₀, hu₀, hfL, fun hfK => hF1 ((hρone f hfL).mpr ⟨hfL, hfK⟩), ?_, ?_, ?_, ?_⟩
 ·rw [hΦ x hxL f hfL] at hXF
  exact hρeq _ (hxL f hfL) f hfL hXF
 ·have h1 := hXA (Φ u₀) ⟨u₀, hu₀, rfl⟩ (ρ f)
  rw [hXF, hρj, hρk, hΦ x hxL _ hjL, hkfj] at h1; exact hρeq _ (hxL _ hjL) _ hfjL h1
 ·exact hρeq _ hkL _ hfjL hkfj
 ·intro l hl
  rcases hall (ρ l) with e | e | e | e
  ·exact Or.inl ((hρone l hl).mp e)
  ·exact Or.inr (Or.inl (hρeq l hl f hfL e))
  ·exact Or.inr (Or.inr (Or.inl (hρeq l hl _ hjL e)))
  ·exact Or.inr (Or.inr (Or.inr (hρeq l hl _ hfjL (e.trans hkfj))))
theorem exists_subgroup_quaternion {G : Type*} [Group G] {f j : G} (hf4 : f ^ 4 = 1)
  (hjj : j * j = f ^ 2) (hjf : j * f = f ^ 3 * j) :
  ∃ Qs : Subgroup G, ∀ l : G, l ∈ Qs ↔ ∃ n : ℕ, l = f ^ n ∨ l = f ^ n * j := by
 have hjfn : ∀ n : ℕ, j * f ^ n = f ^ (3 * n) * j := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
   rw [pow_succ, <- mul_assoc, ih, mul_assoc, hjf, <- mul_assoc, <- pow_add]; rfl
 have hjinv : j⁻¹ = f ^ 2 * j := by
  apply inv_eq_of_mul_eq_one_left; rw [mul_assoc, hjj, <- pow_add]; exact hf4
 have hfinv : ∀ n : ℕ, (f ^ n)⁻¹ = f ^ (3 * n) := by
  intro n; apply inv_eq_of_mul_eq_one_left
  rw [<- pow_add, show 3 * n + n = n * 4 by omega, mul_comm, pow_mul, hf4, one_pow]
 let Qs : Subgroup G :=
  {carrier := {l | ∃ n : ℕ, l = f ^ n ∨ l = f ^ n * j}
   mul_mem' := by
    rintro a b ⟨n, rfl | rfl⟩ ⟨m, rfl | rfl⟩
    ·exact ⟨n + m, Or.inl (pow_add f n m).symm⟩
    ·exact ⟨n + m, Or.inr (by rw [<- mul_assoc, <- pow_add])⟩
    ·exact ⟨n + 3 * m, Or.inr (by rw [mul_assoc, hjfn, <- mul_assoc, <- pow_add])⟩
    ·refine ⟨n + 3 * m + 2, Or.inl ?_⟩
     calc f ^ n * j * (f ^ m * j) = f ^ n * (j * f ^ m) * j := by group
      _ = f ^ n * (f ^ (3 * m) * j) * j := by rw [hjfn]
      _ = f ^ n * f ^ (3 * m) * (j * j) := by group
      _ = f ^ (n + 3 * m + 2) := by rw [hjj, <- pow_add, <- pow_add]
   one_mem' := ⟨0, Or.inl (pow_zero f).symm⟩
   inv_mem' := by
    rintro a ⟨n, rfl | rfl⟩
    ·exact ⟨3 * n, Or.inl (hfinv n)⟩
    ·refine ⟨2 + 3 * (3 * n), Or.inr ?_⟩
     rw [mul_inv_rev, hjinv, hfinv, mul_assoc, hjfn, <- mul_assoc, <- pow_add] }
 exact ⟨Qs, fun l => Iff.rfl⟩
theorem exists_quaternion_of_inv_critical [Finite H] [Group.IsSolvable H] (hG : M4G H x s)
  {D L : Subgroup H} (hD : HCrit D) (hLi : Inv3 x L) (hLD : L ≤ D)
  (hLK : ¬ L ≤ Subgroup.centralizer {u : H | u ^ 3 = 1})
  (hLmin : ∀ L' : Subgroup H, Inv3 x L' -> L' ≤ L -> ¬ L' ≤ Subgroup.centralizer {u : H | u ^ 3 = 1} -> L' = L) :
  ∃ f j u₀ : H, u₀ ^ 3 = 1 ∧ f * f = x ^ 2 ∧ j * j = x ^ 2 ∧ j * f = x ^ 2 * (f * j) ∧
   u₀ * f * u₀⁻¹ = j ∧ u₀ * j * u₀⁻¹ = f * j ∧ x * f * x⁻¹ = x ^ 2 * f ∧
   (x * j * x⁻¹ = f * j ∨ x * j * x⁻¹ = x ^ 2 * (f * j)) ∧
   ∀ l : H, l ∈ L ↔ ∃ n : ℕ, l = f ^ n ∨ l = f ^ n * j := by
 haveI hKn := normal_centralizer_three H
 obtain ⟨a, u₀, hu₀, haL, haK, hxa, hxb, hub, hall⟩ :=
  exists_four_group_section hG hD hLi hLD hLK hLmin
 have hzz := hG.z_mul_z; have hzK := hG.sq_mem_centralizer_three
 have hLO : L ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := hLD.trans hD.le
 have hcen : ∀ l ∈ L, ∀ m ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1}, l * m = m * l := fun l hl m hm =>
  hD.comm l (hLD hl) m ⟨hLD hm.1, hm.2⟩
 have hinvol : ∀ m ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1}, m * m = 1 -> m = 1 ∨ m = x ^ 2 := fun m hm =>
  (hD.sq_mem_inf hG).2 m ⟨hLD hm.1, hm.2⟩
 have hu₀M : ∀ m ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1}, u₀ * m * u₀⁻¹ = m := fun m hm => by
  rw [Subgroup.mem_centralizer_iff.mp hm.2 u₀ hu₀, mul_inv_cancel_right]
 have hsqmw : ∀ m ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1}, ∀ w ∈ L, (m * w) * (m * w) = (m * m) * (w * w) := by
  intro m hm w hw
  calc m * w * (m * w) = m * (w * m) * w := by group
   _ = m * (m * w) * w := by rw [hcen w hw m hm]
   _ = m * m * (w * w) := by group
 obtain ⟨b, hb⟩ : ∃ b : H, b = u₀ * a * u₀⁻¹ := ⟨_, rfl⟩; rw [<- hb] at hxb hub hall
 have hbL : b ∈ L := hb ▸ hLi.cu u₀ hu₀ a haL; obtain ⟨q, hq⟩ : ∃ q : H, q = a * a := ⟨_, rfl⟩
 have hqM : q ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := hq ▸ ⟨L.mul_mem haL haL, (hD.sq_mem a (hLD haL)).2⟩
 have hbb : b * b = q := by
  rw [hb, hq]
  calc u₀ * a * u₀⁻¹ * (u₀ * a * u₀⁻¹) = u₀ * (a * a) * u₀⁻¹ := by group
   _ = a * a := hu₀M _ (hq ▸ hqM)
 obtain ⟨ε, hε⟩ : ∃ ε : H, ε = a * b * a⁻¹ * b⁻¹ := ⟨_, rfl⟩
 have hεM : ε ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := hε ▸
  ⟨L.mul_mem (L.mul_mem (L.mul_mem haL hbL) (L.inv_mem haL)) (L.inv_mem hbL),
   (hD.conj_mul_inv_mem a (hLO haL) b (hLD hbL)).2⟩
 have hεε : ε * ε = 1 := by
  calc ε * ε = a * b * a⁻¹ * (b⁻¹ * ε) := by rw [hε]; group
   _ = a * b * a⁻¹ * (ε * b⁻¹) := by rw [hcen b⁻¹ (L.inv_mem hbL) ε hεM]
   _ = a * (b * b) * a⁻¹ * (b * b)⁻¹ := by rw [hε]; group
   _ = a * q * a⁻¹ * q⁻¹ := by rw [hbb]
   _ = 1 := by rw [hcen a haL q hqM, mul_inv_cancel_right, mul_inv_cancel]
 obtain ⟨δ, hδ⟩ : ∃ δ : H, δ = u₀ * b * u₀⁻¹ * (a * b)⁻¹ := ⟨_, rfl⟩
 have hδM : δ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := hδ ▸ hub
 have habL : a * b ∈ L := L.mul_mem haL hbL
 have hc : u₀ * b * u₀⁻¹ = δ * (a * b) := by rw [hδ, inv_mul_cancel_right]
 have hba : b * a = ε⁻¹ * (a * b) := by rw [hε]; group
 have hεi : ε⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := Subgroup.inv_mem _ hεM
 have habab : (a * b) * (a * b) = ε⁻¹ * (q * q) := by
  calc a * b * (a * b) = a * (b * a) * b := by group
   _ = a * (ε⁻¹ * (a * b)) * b := by rw [hba]
   _ = (a * ε⁻¹) * a * (b * b) := by group
   _ = (ε⁻¹ * a) * a * (b * b) := by rw [hcen a haL ε⁻¹ hεi]
   _ = ε⁻¹ * (q * q) := by rw [hbb, hq]; group
 have hcc : u₀ * b * u₀⁻¹ * (u₀ * b * u₀⁻¹) = q := by
  calc u₀ * b * u₀⁻¹ * (u₀ * b * u₀⁻¹) = u₀ * (b * b) * u₀⁻¹ := by group
   _ = q := by rw [hbb]; exact hu₀M q hqM
 have hq2 : q = ε * (δ⁻¹ * δ⁻¹) := by
  have h1 : q = δ * δ * (ε⁻¹ * (q * q)) := by
   calc q = u₀ * b * u₀⁻¹ * (u₀ * b * u₀⁻¹) := hcc.symm
    _ = δ * (a * b) * (δ * (a * b)) := by rw [hc]
    _ = δ * δ * ((a * b) * (a * b)) := hsqmw δ hδM _ habL
    _ = δ * δ * (ε⁻¹ * (q * q)) := by rw [habab]
  have h2 : δ * δ * ε⁻¹ * q = 1 := by
   have h3 : δ * δ * ε⁻¹ * q * q = 1 * q := by
    rw [one_mul]
    calc δ * δ * ε⁻¹ * q * q = δ * δ * (ε⁻¹ * (q * q)) := by group
     _ = q := h1.symm
   exact mul_right_cancel h3
  rw [eq_inv_of_mul_eq_one_right h2]; group
 obtain ⟨f, hf⟩ : ∃ f : H, f = a * δ := ⟨_, rfl⟩; obtain ⟨j, hj⟩ : ∃ j : H, j = b * δ := ⟨_, rfl⟩
 have hfL : f ∈ L := hf ▸ L.mul_mem haL hδM.1; have hjL : j ∈ L := hj ▸ L.mul_mem hbL hδM.1
 have hfK : f ∉ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
  intro h; apply haK; have e : a = f * δ⁻¹ := by rw [hf, mul_inv_cancel_right]
  rw [e]; exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ hδM.2)
 have hδδq : δ * δ * q = ε := by
  rw [hq2]; have h1 := hcen ε hεM.1 (δ * δ) (Subgroup.mul_mem _ hδM hδM)
  calc δ * δ * (ε * (δ⁻¹ * δ⁻¹)) = (δ * δ * ε) * (δ⁻¹ * δ⁻¹) := by group
   _ = (ε * (δ * δ)) * (δ⁻¹ * δ⁻¹) := by rw [h1]
   _ = ε := by group
 have hff : f * f = ε := by
  rw [hf]
  calc a * δ * (a * δ) = a * (δ * a) * δ := by group
   _ = a * (a * δ) * δ := by rw [<- hcen a haL δ hδM]
   _ = (a * a) * (δ * δ) := by group
   _ = (δ * δ) * q := by rw [<- hq, hcen q hqM.1 (δ * δ) (Subgroup.mul_mem _ hδM hδM)]
   _ = ε := hδδq
 have hjj : j * j = ε := by
  rw [hj]
  calc b * δ * (b * δ) = b * (δ * b) * δ := by group
   _ = b * (b * δ) * δ := by rw [<- hcen b hbL δ hδM]
   _ = (b * b) * (δ * δ) := by group
   _ = (δ * δ) * q := by rw [hbb, hcen q hqM.1 (δ * δ) (Subgroup.mul_mem _ hδM hδM)]
   _ = ε := hδδq
 have hufj : u₀ * f * u₀⁻¹ = j := by
  rw [hf, hj, hb]
  calc u₀ * (a * δ) * u₀⁻¹ = (u₀ * a * u₀⁻¹) * (u₀ * δ * u₀⁻¹) := by group
   _ = u₀ * a * u₀⁻¹ * δ := by rw [hu₀M δ hδM]
 have hfj : f * j = δ * δ * (a * b) := by
  rw [hf, hj]
  calc a * δ * (b * δ) = a * (δ * b) * δ := by group
   _ = a * (b * δ) * δ := by rw [<- hcen b hbL δ hδM]
   _ = (a * b) * (δ * δ) := by group
   _ = δ * δ * (a * b) := hcen _ habL _ (Subgroup.mul_mem _ hδM hδM)
 have hujfj : u₀ * j * u₀⁻¹ = f * j := by
  rw [hfj, hj]
  calc u₀ * (b * δ) * u₀⁻¹ = (u₀ * b * u₀⁻¹) * (u₀ * δ * u₀⁻¹) := by group
   _ = δ * (a * b) * δ := by rw [hu₀M δ hδM, hc]
   _ = δ * ((a * b) * δ) := by group
   _ = δ * (δ * (a * b)) := by rw [hcen _ habL δ hδM]
   _ = δ * δ * (a * b) := by group
 have hjf : j * f = ε⁻¹ * (f * j) := by
  have h1 : f * j * f⁻¹ * j⁻¹ = ε := by
   rw [hf, hj, hε]
   calc a * δ * (b * δ) * (a * δ)⁻¹ * (b * δ)⁻¹
     = a * (δ * b) * a⁻¹ * δ⁻¹ * b⁻¹ := by group
    _ = a * (b * δ) * a⁻¹ * δ⁻¹ * b⁻¹ := by rw [<- hcen b hbL δ hδM]
    _ = a * b * (δ * a⁻¹) * δ⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * δ) * δ⁻¹ * b⁻¹ := by rw [<- hcen a⁻¹ (L.inv_mem haL) δ hδM]
    _ = a * b * a⁻¹ * b⁻¹ := by group
  rw [<- h1]; group
 have hδi : δ⁻¹ ∈ Subgroup.centralizer {u : H | u ^ 3 = 1} := Subgroup.inv_mem _ hδM.2
 have hX1 : x * f * x⁻¹ * f⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
  refine ⟨L.mul_mem (hLi.cx f hfL) (L.inv_mem hfL), ?_⟩
  have e : x * f * x⁻¹ * f⁻¹ =
    (x * a * x⁻¹ * a⁻¹) * (a * ((x * δ * x⁻¹) * δ⁻¹) * a⁻¹) := by
   rw [hf]; group
  rw [e]
  exact Subgroup.mul_mem _ hxa.2 (hKn.conj_mem _
   (Subgroup.mul_mem _ (hKn.conj_mem δ hδM.2 x) hδi) a)
 have hX2 : x * j * x⁻¹ * (f * j)⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
  refine ⟨L.mul_mem (hLi.cx j hjL) (L.inv_mem (L.mul_mem hfL hjL)), ?_⟩
  have e : x * j * x⁻¹ * (f * j)⁻¹ =
    (x * b * x⁻¹ * (a * b)⁻¹) * ((a * b) * (x * δ * x⁻¹) * (a * b)⁻¹) * (δ * δ)⁻¹ := by
   rw [hfj, hj]; group
  rw [e]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hxb.2
   (hKn.conj_mem _ (hKn.conj_mem δ hδM.2 x) (a * b)))
   (Subgroup.inv_mem _ (Subgroup.mul_mem _ hδM.2 hδM.2))
 have hALL : ∀ l ∈ L, l ∉ Subgroup.centralizer {u : H | u ^ 3 = 1} →
   l * f⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} ∨ l * j⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} ∨ l * (f * j)⁻¹ ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
  intro l hl hlK; rcases hall l hl with h | h | h | h
  ·exact absurd h.2 hlK
  ·left
   refine ⟨L.mul_mem hl (L.inv_mem hfL), ?_⟩
   have e : l * f⁻¹ = (l * a⁻¹) * (a * δ⁻¹ * a⁻¹) := by
    rw [hf]; group
   rw [e]; exact Subgroup.mul_mem _ h.2 (hKn.conj_mem _ hδi a)
  ·right
   left; refine ⟨L.mul_mem hl (L.inv_mem hjL), ?_⟩
   have e : l * j⁻¹ = (l * b⁻¹) * (b * δ⁻¹ * b⁻¹) := by
    rw [hj]; group
   rw [e]; exact Subgroup.mul_mem _ h.2 (hKn.conj_mem _ hδi b)
  ·right
   right; refine ⟨L.mul_mem hl (L.inv_mem (L.mul_mem hfL hjL)), ?_⟩
   have e : l * (f * j)⁻¹ = (l * (a * b)⁻¹) * (δ * δ)⁻¹ := by
    rw [hfj]; group
   rw [e]; exact Subgroup.mul_mem _ h.2 (Subgroup.inv_mem _ (Subgroup.mul_mem _ hδM.2 hδM.2))
 have hxjeq : x * j * x⁻¹ = (x * j * x⁻¹ * (f * j)⁻¹) * (f * j) := by group
 have hfjL : f * j ∈ L := L.mul_mem hfL hjL; rcases hinvol ε hεM hεε with e1 | ez
 ·
  exfalso; rw [e1] at hff hjj; rw [e1, inv_one, one_mul] at hjf
  obtain ⟨m₃, hm₃⟩ : ∃ m₃ : H, m₃ = x * j * x⁻¹ * (f * j)⁻¹ := ⟨_, rfl⟩; rw [<- hm₃] at hX2 hxjeq
  have hcomm : j * (x * j * x⁻¹) = x * j * x⁻¹ * j := by
   rw [hxjeq]
   calc j * (m₃ * (f * j)) = (j * m₃) * f * j := by group
    _ = (m₃ * j) * f * j := by rw [hcen j hjL m₃ hX2]
    _ = m₃ * (j * f) * j := by group
    _ = m₃ * (f * j) * j := by rw [hjf]
  rcases hG.b8 j hjj hcomm with e | e
  ·apply hfK
   rw [hxjeq] at e
   have e2 : m₃ * f = 1 := by
    have e3 : m₃ * f * j = 1 * j := by rw [one_mul, mul_assoc, e]
    exact mul_right_cancel e3
   rw [eq_inv_of_mul_eq_one_right e2]; exact Subgroup.inv_mem _ hX2.2
  ·apply hfK
   rw [hxjeq, hG.zc j] at e
   have e2 : m₃ * f = x ^ 2 := by
    have e3 : m₃ * f * j = x ^ 2 * j := by rw [mul_assoc, e]
    exact mul_right_cancel e3
   have e4 : f = m₃⁻¹ * x ^ 2 := by rw [<- e2, inv_mul_cancel_left]
   rw [e4]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hX2.2) hzK
 ·
  have hzi : (x ^ 2)⁻¹ = x ^ 2 := inv_eq_of_mul_eq_one_left hzz; rw [ez] at hff hjj
  rw [ez, hzi] at hjf
  have hfjfj : (f * j) * (f * j) = x ^ 2 := by
   calc f * j * (f * j) = f * (j * f) * j := by group
    _ = f * (x ^ 2 * (f * j)) * j := by rw [hjf]
    _ = (f * x ^ 2) * f * (j * j) := by group
    _ = (x ^ 2 * f) * f * (j * j) := by rw [hG.zc f]
    _ = x ^ 2 * (f * f) * (j * j) := by group
    _ = x ^ 2 := by rw [hff, hjj, hzz, one_mul]
  have hmz : ∀ m ∈ L ⊓ Subgroup.centralizer {u : H | u ^ 3 = 1}, ∀ w ∈ L, w * w = x ^ 2 →
    (m * w) * (m * w) = x ^ 2 -> m = 1 ∨ m = x ^ 2 := by
   intro m hm w hw hww h; rw [hsqmw m hm w hw, hww] at h; exact hinvol m hm (mul_eq_right.mp h)
  have hconjsq : ∀ g w : H, w * w = x ^ 2 -> (g * w * g⁻¹) * (g * w * g⁻¹) = x ^ 2 := by
   intro g w hww
   calc g * w * g⁻¹ * (g * w * g⁻¹) = g * (w * w) * g⁻¹ := by group
    _ = x ^ 2 := by rw [hww, hG.zc g, mul_inv_cancel_right]
  have hxfeq : x * f * x⁻¹ = (x * f * x⁻¹ * f⁻¹) * f := by group
  have hm₅ := hmz _ hX1 f hfL hff (by rw [<- hxfeq]; exact hconjsq x f hff)
  have hm₃ := hmz _ hX2 _ hfjL hfjfj (by rw [<- hxjeq]; exact hconjsq x j hjj)
  have hxx : ∀ c : H, x * (x * c * x⁻¹) * x⁻¹ = c := by
   intro c
   have e : x * (x * c * x⁻¹) * x⁻¹ = x ^ 2 * c * (x ^ 2)⁻¹ := by
    rw [pow_two]; group
   rw [e, <- hG.zc c, mul_inv_cancel_right]
  have hxj : x * j * x⁻¹ = f * j ∨ x * j * x⁻¹ = x ^ 2 * (f * j) := by
   rcases hm₃ with e | e
   ·left
    rw [hxjeq, e, one_mul]
   ·right
    rw [hxjeq, e]
  have hxf : x * f * x⁻¹ = x ^ 2 * f := by
   rcases hm₅ with e | e
   ·exfalso
    rw [e, one_mul] at hxfeq; apply hG.sq_ne; have h0 := hxx j
    have h1 : x * (x * j * x⁻¹) * x⁻¹ = x ^ 2 * j := by
     rcases hxj with e' | e'
     ·rw [e']
      calc x * (f * j) * x⁻¹ = (x * f * x⁻¹) * (x * j * x⁻¹) := by group
       _ = f * (f * j) := by rw [hxfeq, e']
       _ = x ^ 2 * j := by rw [<- mul_assoc, hff]
     ·rw [e']
      calc x * (x ^ 2 * (f * j)) * x⁻¹
        = (x * x ^ 2 * x⁻¹) * ((x * f * x⁻¹) * (x * j * x⁻¹)) := by group
       _ = x ^ 2 * (f * (x ^ 2 * (f * j))) := by
        rw [hG.zc x, mul_inv_cancel_right, hxfeq, e']
       _ = x ^ 2 * ((f * x ^ 2) * (f * j)) := by group
       _ = x ^ 2 * ((x ^ 2 * f) * (f * j)) := by rw [hG.zc f]
       _ = (x ^ 2 * x ^ 2) * ((f * f) * j) := by group
       _ = x ^ 2 * j := by rw [hzz, one_mul, hff]
    have h2 : x ^ 2 * j = 1 * j := by rw [one_mul, <- h1, h0]
    exact mul_right_cancel h2
   ·rw [hxfeq, e]
  have hf4 : f ^ 4 = 1 := by
   rw [show 4 = 2 + 2 from rfl, pow_add, pow_two, hff, hzz]
  have hz2 : x ^ 2 = f ^ 2 := by rw [pow_two f, hff]
  have hjj' : j * j = f ^ 2 := by rw [<- hz2, hjj]
  have hjf' : j * f = f ^ 3 * j := by
   rw [hjf, hz2, show f ^ 3 = f ^ 2 * f from pow_succ f 2, mul_assoc]
  obtain ⟨Qs, hQs⟩ := exists_subgroup_quaternion hf4 hjj' hjf'
  have hstar : ∀ l ∈ L, l ∉ Subgroup.centralizer {u : H | u ^ 3 = 1} -> l * l = x ^ 2 -> l ∈ Qs := by
   intro l hl hlK hll; rw [hQs]; rcases hALL l hl hlK with h | h | h
   ·obtain ⟨m, hm⟩ : ∃ m : H, m = l * f⁻¹ := ⟨_, rfl⟩
    rw [<- hm] at h; have e : l = m * f := by rw [hm, inv_mul_cancel_right]
    rcases hmz m h f hfL hff (by rw [<- e]; exact hll) with e' | e'
    ·exact ⟨1, Or.inl (by rw [e, e', one_mul, pow_one])⟩
    ·exact ⟨3, Or.inl (by rw [e, e', hz2, <- pow_succ])⟩
   ·obtain ⟨m, hm⟩ : ∃ m : H, m = l * j⁻¹ := ⟨_, rfl⟩
    rw [<- hm] at h; have e : l = m * j := by rw [hm, inv_mul_cancel_right]
    rcases hmz m h j hjL hjj (by rw [<- e]; exact hll) with e' | e'
    ·exact ⟨0, Or.inr (by rw [e, e', pow_zero])⟩
    ·exact ⟨2, Or.inr (by rw [e, e', hz2])⟩
   ·obtain ⟨m, hm⟩ : ∃ m : H, m = l * (f * j)⁻¹ := ⟨_, rfl⟩
    rw [<- hm] at h; have e : l = m * (f * j) := by rw [hm, inv_mul_cancel_right]
    rcases hmz m h _ hfjL hfjfj (by rw [<- e]; exact hll) with e' | e'
    ·exact ⟨1, Or.inr (by rw [e, e', one_mul, pow_one])⟩
    ·exact ⟨3, Or.inr (by rw [e, e', hz2, <- mul_assoc, <- pow_succ])⟩
  have hKc : ∀ g w : H, w ∉ Subgroup.centralizer {u : H | u ^ 3 = 1} -> g * w * g⁻¹ ∉ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
   intro g w hw h; apply hw; have e : w = g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ := by group
   rw [e]; exact hKn.conj_mem _ h g⁻¹
  have hjK : j ∉ Subgroup.centralizer {u : H | u ^ 3 = 1} := hufj ▸ hKc u₀ f hfK
  have hconjQ : ∀ g : H, (∀ l ∈ L, g * l * g⁻¹ ∈ L) -> ∀ l ∈ Qs, g * l * g⁻¹ ∈ Qs := by
   intro g hg l hl
   have hgf : g * f * g⁻¹ ∈ Qs := hstar _ (hg f hfL) (hKc g f hfK) (hconjsq g f hff)
   have hgj : g * j * g⁻¹ ∈ Qs := hstar _ (hg j hjL) (hKc g j hjK) (hconjsq g j hjj)
   obtain ⟨n, rfl | rfl⟩ := (hQs l).mp hl
   ·rw [<- conj_pow]
    exact Qs.pow_mem hgf n
   ·have e : g * (f ^ n * j) * g⁻¹ = (g * f * g⁻¹) ^ n * (g * j * g⁻¹) := by
     rw [conj_pow]; group
    rw [e]; exact Qs.mul_mem (Qs.pow_mem hgf n) hgj
  have hQL : Qs ≤ L := by
   intro l hl; obtain ⟨n, rfl | rfl⟩ := (hQs l).mp hl
   ·exact L.pow_mem hfL n
   ·exact L.mul_mem (L.pow_mem hfL n) hjL
  have hQi : Inv3 x Qs :=
   {cx := hconjQ x hLi.cx
    co := fun o ho => hconjQ o (hLi.co o ho)
    cu := fun u hu => hconjQ u (hLi.cu u hu) }
  have hQK : ¬ Qs ≤ Subgroup.centralizer {u : H | u ^ 3 = 1} :=
   fun h => hfK (h ((hQs f).mpr ⟨1, Or.inl (pow_one f).symm⟩))
  have hQeq := hLmin Qs hQi hQL hQK
  refine ⟨f, j, u₀, hu₀, hff, hjj, hjf, hufj, hujfj, hxf, hxj, fun l => ?_⟩
  rw [<- hQeq]; exact hQs l
theorem exists_minimal_subgroup {G : Type*} [Group G] [Finite G] (p : Subgroup G -> Prop)
  (E₀ : Subgroup G) (h₀ : p E₀) :
  ∃ E : Subgroup G, p E ∧ E ≤ E₀ ∧ ∀ E' : Subgroup G, p E' -> E' ≤ E -> E' = E := by
 classical
 have hex : ∃ n : ℕ, ∃ E : Subgroup G, (p E ∧ E ≤ E₀) ∧ Nat.card E = n :=
  ⟨_, E₀, ⟨h₀, le_rfl⟩, rfl⟩
 obtain ⟨E, ⟨hpE, hle⟩, hcard⟩ := Nat.find_spec hex; refine ⟨E, hpE, hle, fun E' hp' hle' => ?_⟩
 apply Subgroup.eq_of_le_of_card_ge hle'; rw [hcard]
 exact Nat.find_min' hex ⟨E', ⟨hp', hle'.trans hle⟩, rfl⟩
theorem M4G.not_core_le [Finite H] [Group.IsSolvable H] (hG : M4G H x s) :
  ¬ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ≤ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 haveI hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 intro hle; obtain ⟨u, u', hu, hu', hne⟩ := hG.p3; apply hne
 obtain ⟨-, -, hSii, -⟩ := GCfg.three_elements hG.gcfg hG.sq_mem_core hG.xO
 have ho := hSii u u' hu hu'
 have hc : u'⁻¹ * (u * u' * u⁻¹ * u'⁻¹) * u'⁻¹⁻¹ ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := hOn.conj_mem _ ho u'⁻¹
 have hconj : u * u' * u⁻¹ = u' * (u'⁻¹ * (u * u' * u⁻¹ * u'⁻¹) * u'⁻¹⁻¹) := by group
 obtain ⟨k, hk⟩ := exists_pow_two_pow_eq_one_of_mem_normalPCore hc
 have h1 := eq_one_of_conj_eq_mul_of_pow_three hu hconj
  (Subgroup.mem_centralizer_iff.mp (hle hc) u hu) hk
 rw [h1, mul_one] at hconj; exact mul_inv_eq_iff_eq_mul.mp hconj
theorem M4G.exists_critical_quaternion [Finite H] [Group.IsSolvable H] (hG : M4G H x s) :
  ∃ (D L : Subgroup H) (f j u₀ : H), HCrit D ∧ Inv3 x L ∧ L ≤ D ∧ u₀ ^ 3 = 1 ∧
   f * f = x ^ 2 ∧ j * j = x ^ 2 ∧ j * f = x ^ 2 * (f * j) ∧
   u₀ * f * u₀⁻¹ = j ∧ u₀ * j * u₀⁻¹ = f * j ∧ x * f * x⁻¹ = x ^ 2 * f ∧
   (x * j * x⁻¹ = f * j ∨ x * j * x⁻¹ = x ^ 2 * (f * j)) ∧
   ∀ l : H, l ∈ L ↔ ∃ n : ℕ, l = f ^ n ∨ l = f ^ n * j := by
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 haveI hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 obtain ⟨D, ⟨hDn, hDO, hDK⟩, -, hDmin⟩ := exists_minimal_subgroup
  (fun D : Subgroup H => D.Normal ∧ D ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧ ¬ D ≤ Subgroup.centralizer {u : H | u ^ 3 = 1})
  ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) ⟨hOn, le_rfl, hG.not_core_le⟩
 have hD : HCrit D :=
  {normal := hDn
   le := hDO
   nle := hDK
   min := fun D' hn hle hK => hDmin D' ⟨hn, hle.trans hDO, hK⟩ hle }
 have hDi : Inv3 x D :=
  {cx := fun e he => hDn.conj_mem e he x
   co := fun o _ e he => hDn.conj_mem e he o
   cu := fun u _ e he => hDn.conj_mem e he u }
 obtain ⟨L, ⟨hLi, hLK⟩, hLD, hLmin⟩ := exists_minimal_subgroup
  (fun L : Subgroup H => Inv3 x L ∧ ¬ L ≤ Subgroup.centralizer {u : H | u ^ 3 = 1}) D ⟨hDi, hDK⟩
 obtain ⟨f, j, u₀, h⟩ := exists_quaternion_of_inv_critical hG hD hLi hLD hLK
  (fun L' hi hle hK => hLmin L' ⟨hi, hK⟩ hle)
 exact ⟨D, L, f, j, u₀, hD, hLi, hLD, h⟩
end Crit

-- ===== M4ThreeC =====

section Quat
variable {H : Type} [Group H] {x s : H}

structure TQ {H : Type} [Group H] (x : H) (L : Subgroup H) (f j u₀ : H) : Prop where
 hu : u₀ ^ 3 = 1
 ff : f * f = x ^ 2
 jj : j * j = x ^ 2
 jf : j * f = x ^ 2 * (f * j)
 uf : u₀ * f * u₀⁻¹ = j
 uj : u₀ * j * u₀⁻¹ = f * j
 xf : x * f * x⁻¹ = x ^ 2 * f
 xj : x * j * x⁻¹ = f * j ∨ x * j * x⁻¹ = x ^ 2 * (f * j)
 mem : ∀ l : H, l ∈ L ↔ ∃ n : ℕ, l = f ^ n ∨ l = f ^ n * j
theorem TQ.f_mem {L : Subgroup H} {f j u₀ : H} (t : TQ x L f j u₀) : f ∈ L :=
 (t.mem f).mpr ⟨1, Or.inl (pow_one f).symm⟩
theorem TQ.j_mem {L : Subgroup H} {f j u₀ : H} (t : TQ x L f j u₀) : j ∈ L :=
 (t.mem j).mpr ⟨0, Or.inr (by rw [pow_zero, one_mul])⟩
structure ZC {H : Type} [Group H] (x : H) : Prop where
 ne : x ^ 2 ≠ 1
 zz : x ^ 2 * x ^ 2 = 1
 zc : ∀ a : H, a * x ^ 2 = x ^ 2 * a
theorem M4G.zC (hG : M4G H x s) : ZC x := ⟨hG.sq_ne, hG.z_mul_z, hG.zc⟩
theorem TQ.cases (hG : ZC x) {L : Subgroup H} {f j u₀ : H} (t : TQ x L f j u₀) {l : H}
  (hl : l ∈ L) : l = 1 ∨ l = f ∨ l = x ^ 2 ∨ l = x ^ 2 * f ∨ l = j ∨ l = f * j ∨
   l = x ^ 2 * j ∨ l = x ^ 2 * (f * j) := by
 have hf2 : f ^ 2 = x ^ 2 := by rw [pow_two f, t.ff]
 have hf4 : f ^ 4 = 1 := by
  rw [show 4 = 2 + 2 from rfl, pow_add, hf2, hG.zz]
 have hmod : ∀ n : ℕ, f ^ n = f ^ (n % 4) := fun n =>
  pow_eq_pow_of_modEq_of_pow_eq_one hf4 (Nat.mod_modEq n 4).symm
 have hpow : ∀ n : ℕ, f ^ n = 1 ∨ f ^ n = f ∨ f ^ n = x ^ 2 ∨ f ^ n = x ^ 2 * f := by
  intro n; rw [hmod n]; have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases (n % 4)
  ·exact Or.inl (pow_zero f)
  ·exact Or.inr (Or.inl (pow_one f))
  ·exact Or.inr (Or.inr (Or.inl hf2))
  ·exact Or.inr (Or.inr (Or.inr (by rw [show 3 = 2 + 1 from rfl, pow_succ, hf2])))
 obtain ⟨n, e | e⟩ := (t.mem l).mp hl
 ·rcases hpow n with h | h | h | h
  ·exact Or.inl (e.trans h)
  ·exact Or.inr (Or.inl (e.trans h))
  ·exact Or.inr (Or.inr (Or.inl (e.trans h)))
  ·exact Or.inr (Or.inr (Or.inr (Or.inl (e.trans h))))
 ·rcases hpow n with h | h | h | h
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [e, h, one_mul])))))
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [e, h]))))))
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [e, h])))))))
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (by rw [e, h, mul_assoc])))))))
theorem TQ.not_comm (hG : ZC x) {L : Subgroup H} {f j u₀ : H} (t : TQ x L f j u₀) :
  j * f ≠ f * j := by
 intro e; apply hG.ne; have h1 := t.jf; rw [e] at h1; exact (mul_eq_right.mp h1.symm)
theorem false_of_commuting_quaternion_pair (hG : M4G H x s) {L₁ L₃ : Subgroup H}
  {f₁ j₁ u₁ f₃ j₃ u₃ : H} (t₁ : TQ x L₁ f₁ j₁ u₁) (t₃ : TQ x L₃ f₃ j₃ u₃)
  (hc2 : f₃ * j₁ = j₁ * f₃) (hc3 : j₃ * f₁ = f₁ * j₃) (hc4 : j₃ * j₁ = j₁ * j₃) : False := by
 have hzz := hG.z_mul_z; have hzc := hG.zc
 obtain ⟨p₁, hp₁, hx1⟩ : ∃ p : H, (∀ a : H, a * p = p * a) ∧ x * j₁ * x⁻¹ = p * (f₁ * j₁) := by
  rcases t₁.xj with e | e
  ·exact ⟨1, fun a => by rw [mul_one, one_mul], by rw [e, one_mul]⟩
  ·exact ⟨x ^ 2, hzc, e⟩
 obtain ⟨p₃, hp₃, hx3⟩ : ∃ p : H, (∀ a : H, a * p = p * a) ∧ x * j₃ * x⁻¹ = p * (f₃ * j₃) := by
  rcases t₃.xj with e | e
  ·exact ⟨1, fun a => by rw [mul_one, one_mul], by rw [e, one_mul]⟩
  ·exact ⟨x ^ 2, hzc, e⟩
 have hbb : (j₁ * j₃) * (j₁ * j₃) = 1 := by
  calc j₁ * j₃ * (j₁ * j₃) = j₁ * (j₃ * j₁) * j₃ := by simp only [mul_assoc]
   _ = j₁ * (j₁ * j₃) * j₃ := by rw [hc4]
   _ = (j₁ * j₁) * (j₃ * j₃) := by simp only [mul_assoc]
   _ = 1 := by rw [t₁.jj, t₃.jj, hzz]
 have hxb : x * (j₁ * j₃) * x⁻¹ = (p₁ * p₃) * (f₁ * f₃) * (j₁ * j₃) := by
  calc x * (j₁ * j₃) * x⁻¹ = (x * j₁ * x⁻¹) * (x * j₃ * x⁻¹) := by group
   _ = p₁ * (f₁ * j₁) * (p₃ * (f₃ * j₃)) := by rw [hx1, hx3]
   _ = p₁ * ((f₁ * j₁) * p₃) * (f₃ * j₃) := by simp only [mul_assoc]
   _ = p₁ * (p₃ * (f₁ * j₁)) * (f₃ * j₃) := by rw [hp₃ (f₁ * j₁)]
   _ = (p₁ * p₃) * f₁ * (j₁ * f₃) * j₃ := by simp only [mul_assoc]
   _ = (p₁ * p₃) * f₁ * (f₃ * j₁) * j₃ := by rw [hc2]
   _ = (p₁ * p₃) * (f₁ * f₃) * (j₁ * j₃) := by simp only [mul_assoc]
 have hPc : ∀ a : H, a * (p₁ * p₃) = (p₁ * p₃) * a := fun a => by
  rw [<- mul_assoc, hp₁ a, mul_assoc, hp₃ a, mul_assoc]
 have hbf : (j₁ * j₃) * (f₁ * f₃) = (f₁ * f₃) * (j₁ * j₃) := by
  calc j₁ * j₃ * (f₁ * f₃) = j₁ * (j₃ * f₁) * f₃ := by simp only [mul_assoc]
   _ = j₁ * (f₁ * j₃) * f₃ := by rw [hc3]
   _ = (j₁ * f₁) * (j₃ * f₃) := by simp only [mul_assoc]
   _ = x ^ 2 * (f₁ * j₁) * (x ^ 2 * (f₃ * j₃)) := by rw [t₁.jf, t₃.jf]
   _ = x ^ 2 * ((f₁ * j₁) * x ^ 2) * (f₃ * j₃) := by simp only [mul_assoc]
   _ = x ^ 2 * (x ^ 2 * (f₁ * j₁)) * (f₃ * j₃) := by rw [hzc (f₁ * j₁)]
   _ = (x ^ 2 * x ^ 2) * f₁ * (j₁ * f₃) * j₃ := by simp only [mul_assoc]
   _ = f₁ * (f₃ * j₁) * j₃ := by rw [hzz, one_mul, hc2]
   _ = (f₁ * f₃) * (j₁ * j₃) := by simp only [mul_assoc]
 have hcomm : (j₁ * j₃) * (x * (j₁ * j₃) * x⁻¹) = x * (j₁ * j₃) * x⁻¹ * (j₁ * j₃) := by
  rw [hxb]
  calc j₁ * j₃ * (p₁ * p₃ * (f₁ * f₃) * (j₁ * j₃))
    = ((j₁ * j₃) * (p₁ * p₃)) * (f₁ * f₃) * (j₁ * j₃) := by simp only [mul_assoc]
   _ = ((p₁ * p₃) * (j₁ * j₃)) * (f₁ * f₃) * (j₁ * j₃) := by rw [hPc]
   _ = (p₁ * p₃) * ((j₁ * j₃) * (f₁ * f₃)) * (j₁ * j₃) := by simp only [mul_assoc]
   _ = (p₁ * p₃) * ((f₁ * f₃) * (j₁ * j₃)) * (j₁ * j₃) := by rw [hbf]
   _ = p₁ * p₃ * (f₁ * f₃) * (j₁ * j₃) * (j₁ * j₃) := by simp only [mul_assoc]
 obtain ⟨c, hcc, hff⟩ : ∃ c : H, (∀ a : H, a * c = c * a) ∧ f₁ * f₃ = c := by
  rcases hG.b8 _ hbb hcomm with e | e
  ·rw [hxb] at e
   have e2 : p₁ * p₃ * (f₁ * f₃) = 1 := by
    have e3 : p₁ * p₃ * (f₁ * f₃) * (j₁ * j₃) = 1 * (j₁ * j₃) := by rw [one_mul, e]
    exact mul_right_cancel e3
   refine ⟨(p₁ * p₃)⁻¹, fun a => ?_, eq_inv_of_mul_eq_one_right e2⟩
   calc a * (p₁ * p₃)⁻¹ = (p₁ * p₃)⁻¹ * ((p₁ * p₃) * a) * (p₁ * p₃)⁻¹ := by group
    _ = (p₁ * p₃)⁻¹ * (a * (p₁ * p₃)) * (p₁ * p₃)⁻¹ := by rw [hPc a]
    _ = (p₁ * p₃)⁻¹ * a := by group
  ·rw [hxb, hzc (j₁ * j₃)] at e
   have e2 : p₁ * p₃ * (f₁ * f₃) = x ^ 2 := mul_right_cancel e
   refine ⟨(p₁ * p₃)⁻¹ * x ^ 2, fun a => ?_, ?_⟩
   ·calc a * ((p₁ * p₃)⁻¹ * x ^ 2)
      = (p₁ * p₃)⁻¹ * ((p₁ * p₃) * a) * (p₁ * p₃)⁻¹ * x ^ 2 := by group
     _ = (p₁ * p₃)⁻¹ * (a * (p₁ * p₃)) * (p₁ * p₃)⁻¹ * x ^ 2 := by rw [hPc a]
     _ = (p₁ * p₃)⁻¹ * (a * x ^ 2) := by group
     _ = (p₁ * p₃)⁻¹ * (x ^ 2 * a) := by rw [hzc a]
     _ = (p₁ * p₃)⁻¹ * x ^ 2 * a := by simp only [mul_assoc]
   ·rw [<- e2, inv_mul_cancel_left]
 apply t₁.not_comm hG.zC; have hf3 : f₃ = f₁⁻¹ * c := by rw [<- hff, inv_mul_cancel_left]
 rw [hf3] at hc2
 have h1 : f₁⁻¹ * j₁ = j₁ * f₁⁻¹ := by
  have h2 : f₁⁻¹ * j₁ * c = j₁ * f₁⁻¹ * c := by
   calc f₁⁻¹ * j₁ * c = f₁⁻¹ * (j₁ * c) := by simp only [mul_assoc]
    _ = f₁⁻¹ * (c * j₁) := by rw [hcc j₁]
    _ = f₁⁻¹ * c * j₁ := by simp only [mul_assoc]
    _ = j₁ * (f₁⁻¹ * c) := hc2
    _ = j₁ * f₁⁻¹ * c := by simp only [mul_assoc]
  exact mul_right_cancel h2
 calc j₁ * f₁ = f₁ * (f₁⁻¹ * j₁) * f₁ := by group
  _ = f₁ * (j₁ * f₁⁻¹) * f₁ := by rw [h1]
  _ = f₁ * j₁ := by group
theorem exists_tq_of_inv_critical [Finite H] [Group.IsSolvable H] (hG : M4G H x s)
  {D L : Subgroup H} (hD : HCrit D) (hLi : Inv3 x L) (hLD : L ≤ D)
  (hLK : ¬ L ≤ Subgroup.centralizer {u : H | u ^ 3 = 1})
  (hLmin : ∀ L' : Subgroup H, Inv3 x L' -> L' ≤ L -> ¬ L' ≤ Subgroup.centralizer {u : H | u ^ 3 = 1} -> L' = L) :
  ∃ f j u₀ : H, TQ x L f j u₀ := by
 obtain ⟨f, j, u₀, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
  exists_quaternion_of_inv_critical hG hD hLi hLD hLK hLmin
 exact ⟨f, j, u₀, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
theorem TQ.sq_cases (hG : ZC x) {L : Subgroup H} {f j u₀ : H} (t : TQ x L f j u₀) {l : H}
  (hl : l ∈ L) : (l * l = 1 ∧ (l = 1 ∨ l = x ^ 2)) ∨ l * l = x ^ 2 := by
 have hzz := hG.zz; have hzc := hG.zc
 have hfjfj : (f * j) * (f * j) = x ^ 2 := by
  calc f * j * (f * j) = f * (j * f) * j := by simp only [mul_assoc]
   _ = f * (x ^ 2 * (f * j)) * j := by rw [t.jf]
   _ = (f * x ^ 2) * f * (j * j) := by simp only [mul_assoc]
   _ = (x ^ 2 * f) * f * (j * j) := by rw [hzc f]
   _ = x ^ 2 * (f * f) * (j * j) := by simp only [mul_assoc]
   _ = x ^ 2 := by rw [t.ff, t.jj, hzz, one_mul]
 have hzw : ∀ w : H, w * w = x ^ 2 -> (x ^ 2 * w) * (x ^ 2 * w) = x ^ 2 := by
  intro w hw
  calc x ^ 2 * w * (x ^ 2 * w) = x ^ 2 * (w * x ^ 2) * w := by simp only [mul_assoc]
   _ = x ^ 2 * (x ^ 2 * w) * w := by rw [hzc w]
   _ = (x ^ 2 * x ^ 2) * (w * w) := by simp only [mul_assoc]
   _ = x ^ 2 := by rw [hzz, one_mul, hw]
 rcases t.cases hG hl with e | e | e | e | e | e | e | e
 ·exact Or.inl ⟨by rw [e, mul_one], Or.inl e⟩
 ·exact Or.inr (by rw [e, t.ff])
 ·exact Or.inl ⟨by rw [e, hzz], Or.inr e⟩
 ·exact Or.inr (by rw [e]; exact hzw f t.ff)
 ·exact Or.inr (by rw [e, t.jj])
 ·exact Or.inr (by rw [e, hfjfj])
 ·exact Or.inr (by rw [e]; exact hzw j t.jj)
 ·exact Or.inr (by rw [e]; exact hzw _ hfjfj)
theorem TQ.mem_centralizer_three (hG : M4G H x s) {L : Subgroup H} {f j u₀ : H}
  (t : TQ x L f j u₀) {l : H} (hl : l ∈ L) (hlK : l ∈ Subgroup.centralizer {u : H | u ^ 3 = 1}) : l = 1 ∨ l = x ^ 2 := by
 have hzc := hG.zc
 have hu : u₀ * l * u₀⁻¹ = l := by
  rw [Subgroup.mem_centralizer_iff.mp hlK u₀ t.hu, mul_inv_cancel_right]
 have hf1 : f ≠ 1 := fun e => hG.sq_ne (by rw [<- t.ff, e, mul_one])
 have hj1 : j ≠ 1 := fun e => hG.sq_ne (by rw [<- t.jj, e, mul_one])
 have hjf : j ≠ f := fun e => t.not_comm hG.zC (by rw [e])
 have huz : ∀ w : H, u₀ * (x ^ 2 * w) * u₀⁻¹ = x ^ 2 * (u₀ * w * u₀⁻¹) := by
  intro w
  calc u₀ * (x ^ 2 * w) * u₀⁻¹ = (u₀ * x ^ 2) * w * u₀⁻¹ := by simp only [mul_assoc]
   _ = (x ^ 2 * u₀) * w * u₀⁻¹ := by rw [hzc u₀]
   _ = x ^ 2 * (u₀ * w * u₀⁻¹) := by simp only [mul_assoc]
 have hufj : u₀ * (f * j) * u₀⁻¹ = j * (f * j) := by
  calc u₀ * (f * j) * u₀⁻¹ = (u₀ * f * u₀⁻¹) * (u₀ * j * u₀⁻¹) := by group
   _ = j * (f * j) := by rw [t.uf, t.uj]
 rcases t.cases hG.zC hl with e | e | e | e | e | e | e | e
 ·exact Or.inl e
 ·exfalso
  rw [e, t.uf] at hu; exact hjf hu
 ·exact Or.inr e
 ·exfalso
  rw [e, huz, t.uf] at hu; exact hjf (mul_left_cancel hu)
 ·exfalso
  rw [e, t.uj] at hu; exact hf1 (mul_eq_right.mp hu)
 ·exfalso
  rw [e, hufj] at hu; exact hj1 (mul_eq_right.mp hu)
 ·exfalso
  rw [e, huz, t.uj] at hu; exact hf1 (mul_eq_right.mp (mul_left_cancel hu))
 ·exfalso
  rw [e, huz, hufj] at hu; exact hj1 (mul_eq_right.mp (mul_left_cancel hu))
theorem TQ.f_not_mem (hG : M4G H x s) {L : Subgroup H} {f j u₀ : H} (t : TQ x L f j u₀) :
  f ∉ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
 intro h; apply hG.sq_ne; rcases t.mem_centralizer_three hG t.f_mem h with e | e
 ·rw [<- t.ff, e, mul_one]
 ·have h1 := t.ff
  rw [e, hG.z_mul_z] at h1; exact h1.symm
theorem TQ.j_not_mem (hG : M4G H x s) {L : Subgroup H} {f j u₀ : H} (t : TQ x L f j u₀) :
  j ∉ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
 intro h; apply hG.sq_ne; rcases t.mem_centralizer_three hG t.j_mem h with e | e
 ·rw [<- t.jj, e, mul_one]
 ·have h1 := t.jj
  rw [e, hG.z_mul_z] at h1; exact h1.symm
theorem TQ.commute_of_commute {L : Subgroup H} {f j u₀ : H} (t : TQ x L f j u₀) {c : H}
  (hf : c * f = f * c) (hj : c * j = j * c) {l : H} (hl : l ∈ L) : c * l = l * c := by
 obtain ⟨n, rfl | rfl⟩ := (t.mem l).mp hl
 ·exact (show Commute c f from hf).pow_right n
 ·exact ((show Commute c f from hf).pow_right n).mul_right hj
theorem TQ.conj_mem {L : Subgroup H} {f j u₀ : H} (t : TQ x L f j u₀) {g : H}
  (hf : g * f * g⁻¹ ∈ L) (hj : g * j * g⁻¹ ∈ L) {l : H} (hl : l ∈ L) : g * l * g⁻¹ ∈ L := by
 obtain ⟨n, rfl | rfl⟩ := (t.mem l).mp hl
 ·rw [<- conj_pow]
  exact L.pow_mem hf n
 ·have e : g * (f ^ n * j) * g⁻¹ = (g * f * g⁻¹) ^ n * (g * j * g⁻¹) := by
   rw [conj_pow]; group
  rw [e]; exact L.mul_mem (L.pow_mem hf n) hj
theorem TQ.normal [Finite H] [Group.IsSolvable H] (hG : M4G H x s) {D L : Subgroup H}
  {f j u₀ : H} (hD : HCrit D) (hLi : Inv3 x L) (hLD : L ≤ D) (t : TQ x L f j u₀) :
  ∀ g : H, ∀ l ∈ L, g * l * g⁻¹ ∈ L := by
 haveI hKn := normal_centralizer_three H
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hDn := hD.normal; have hzz := hG.z_mul_z; have hzc := hG.zc
 have hzL : x ^ 2 ∈ L := t.ff ▸ L.mul_mem t.f_mem t.f_mem
 have hLO : L ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := hLD.trans hD.le
 have hfj : f * j * f⁻¹ = x ^ 2 * j := by
  have h1 : f * j = x ^ 2 * (j * f) := by
   rw [t.jf, <- mul_assoc, hzz, one_mul]
  rw [h1]; simp only [mul_assoc, mul_inv_cancel, mul_one]
 have hjf : j * f * j⁻¹ = x ^ 2 * f := by
  rw [t.jf]; simp only [mul_assoc, mul_inv_cancel, mul_one]
 have hfjf : (f * j) * f * (f * j)⁻¹ = x ^ 2 * f := by
  calc f * j * f * (f * j)⁻¹ = f * (j * f * j⁻¹) * f⁻¹ := by group
   _ = f * (x ^ 2 * f) * f⁻¹ := by rw [hjf]
   _ = (f * x ^ 2) := by simp only [mul_assoc, mul_inv_cancel, mul_one]
   _ = x ^ 2 * f := hzc f
 have hfjj : (f * j) * j * (f * j)⁻¹ = x ^ 2 * j := by
  calc f * j * j * (f * j)⁻¹ = f * j * f⁻¹ := by group
   _ = x ^ 2 * j := hfj
 have hcases : ∀ d ∈ D, ∀ w ∈ L, d * w * d⁻¹ = w ∨ d * w * d⁻¹ = x ^ 2 * w := by
  intro d hd w hw
  have h1 : d * w * d⁻¹ * w⁻¹ ∈ L :=
   L.mul_mem (hLi.co d (hD.le hd) w hw) (L.inv_mem hw)
  have h2 := (hD.conj_mul_inv_mem d (hD.le hd) w (hLD hw)).2
  rcases t.mem_centralizer_three hG h1 h2 with e | e
  ·exact Or.inl (mul_inv_eq_one.mp e)
  ·exact Or.inr (mul_inv_eq_iff_eq_mul.mp e)
 have hadj : ∀ d w g : H, d * g * d⁻¹ = w * g * w⁻¹ -> (w⁻¹ * d) * g = g * (w⁻¹ * d) := by
  intro d w g h
  calc w⁻¹ * d * g = w⁻¹ * (d * g * d⁻¹) * d := by group
   _ = w⁻¹ * (w * g * w⁻¹) * d := by rw [h]
   _ = g * (w⁻¹ * d) := by group
 have hN1 : ∀ d ∈ D, ∃ w ∈ L, (w⁻¹ * d) * f = f * (w⁻¹ * d) ∧
   (w⁻¹ * d) * j = j * (w⁻¹ * d) := by
  intro d hd
  rcases hcases d hd f t.f_mem with ef | ef <;> rcases hcases d hd j t.j_mem with ej | ej
  ·exact ⟨1, L.one_mem, hadj d 1 f (by rw [ef, one_mul, inv_one, mul_one]),
    hadj d 1 j (by rw [ej, one_mul, inv_one, mul_one])⟩
  ·exact ⟨f, t.f_mem, hadj d f f (by rw [ef, mul_inv_cancel_right]),
    hadj d f j (by rw [ej, hfj])⟩
  ·exact ⟨j, t.j_mem, hadj d j f (by rw [ef, hjf]),
    hadj d j j (by rw [ej, mul_inv_cancel_right])⟩
  ·exact ⟨f * j, L.mul_mem t.f_mem t.j_mem, hadj d (f * j) f (by rw [ef, hfjf]),
    hadj d (f * j) j (by rw [ej, hfjj])⟩
 have hxinv : ∀ l ∈ L, x⁻¹ * l * x⁻¹⁻¹ ∈ L := by
  intro l hl
  have e : x⁻¹ * l * x⁻¹⁻¹ = x * ((x ^ 2)⁻¹ * l * x ^ 2) * x⁻¹ := by
   rw [pow_two]; group
  rw [e, mul_assoc (x ^ 2)⁻¹ l (x ^ 2), hzc l, inv_mul_cancel_left]; exact hLi.cx l hl
 let C₁ : Subgroup H :=
  {carrier := {c | c ∈ D ∧ ∀ l ∈ L, c * l = l * c}
   mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; refine ⟨D.mul_mem ha hb, fun l hl => ?_⟩
    rw [mul_assoc, hb' l hl, <- mul_assoc, ha' l hl, mul_assoc]
   one_mem' := ⟨D.one_mem, fun l _ => by rw [one_mul, mul_one]⟩
   inv_mem' := by
    rintro a ⟨ha, ha'⟩; refine ⟨D.inv_mem ha, fun l hl => ?_⟩
    calc a⁻¹ * l = a⁻¹ * (l * a) * a⁻¹ := by group
     _ = a⁻¹ * (a * l) * a⁻¹ := by rw [ha' l hl]
     _ = l * a⁻¹ := by group }
 have hC₁conj : ∀ g : H, (∀ l ∈ L, g⁻¹ * l * g⁻¹⁻¹ ∈ L) -> ∀ c ∈ C₁, g * c * g⁻¹ ∈ C₁ := by
  rintro g hg c ⟨hc, hc'⟩; refine ⟨hDn.conj_mem c hc g, fun l hl => ?_⟩
  have h1 := hc' _ (hg l hl); rw [inv_inv] at h1
  calc g * c * g⁻¹ * l = g * (c * (g⁻¹ * l * g)) * g⁻¹ := by group
   _ = g * ((g⁻¹ * l * g) * c) * g⁻¹ := by rw [h1]
   _ = l * (g * c * g⁻¹) := by group
 have hC₁K : C₁ ≤ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
  by_contra hnot
  have hC₁i : Inv3 x C₁ :=
   {cx := hC₁conj x hxinv
    co := fun o ho => hC₁conj o (fun l hl => hLi.co o⁻¹ (Subgroup.inv_mem _ ho) l hl)
    cu := fun u hu => hC₁conj u
     (fun l hl => hLi.cu u⁻¹ (by rw [inv_pow, hu, inv_one]) l hl) }
  obtain ⟨L₃, ⟨hL₃i, hL₃K⟩, hL₃C, hL₃min⟩ := exists_minimal_subgroup
   (fun L' : Subgroup H => Inv3 x L' ∧ ¬ L' ≤ Subgroup.centralizer {u : H | u ^ 3 = 1}) C₁ ⟨hC₁i, hnot⟩
  obtain ⟨f₃, j₃, u₃, t₃⟩ := exists_tq_of_inv_critical hG hD hL₃i
   (fun l hl => (hL₃C hl).1) hL₃K (fun L' hi hle hK => hL₃min L' ⟨hi, hK⟩ hle)
  exact false_of_commuting_quaternion_pair hG t t₃
   ((hL₃C t₃.f_mem).2 j t.j_mem) ((hL₃C t₃.j_mem).2 f t.f_mem)
   ((hL₃C t₃.j_mem).2 j t.j_mem)
 have hN3 : ∀ d ∈ D, d ∉ Subgroup.centralizer {u : H | u ^ 3 = 1} -> d * d = x ^ 2 -> d ∈ L := by
  intro d hd hdK hdd; obtain ⟨w, hwL, hcf, hcj⟩ := hN1 d hd
  obtain ⟨c, hc⟩ : ∃ c : H, c = w⁻¹ * d := ⟨_, rfl⟩; rw [<- hc] at hcf hcj
  have hcD : c ∈ D := hc ▸ D.mul_mem (D.inv_mem (hLD hwL)) hd
  have hcC : c ∈ C₁ := ⟨hcD, fun l hl => t.commute_of_commute hcf hcj hl⟩
  have hcK := hC₁K hcC; have hdw : d = w * c := by rw [hc, mul_inv_cancel_left]
  have hsq : d * d = (w * w) * (c * c) := by
   rw [hdw]
   calc w * c * (w * c) = w * (c * w) * c := by simp only [mul_assoc]
    _ = w * (w * c) * c := by rw [hcC.2 w hwL]
    _ = w * w * (c * c) := by simp only [mul_assoc]
  rcases t.sq_cases hG.zC hwL with ⟨-, e | e⟩ | e
  ·exfalso
   apply hdK; rw [hdw, e, one_mul]; exact hcK
  ·exfalso
   apply hdK; rw [hdw, e]; exact Subgroup.mul_mem _ hG.sq_mem_centralizer_three hcK
  ·rw [hsq, e] at hdd
   rcases (hD.sq_mem_inf hG).2 c ⟨hcD, hcK⟩ (mul_eq_left.mp hdd) with e' | e'
   ·rw [hdw, e', mul_one]
    exact hwL
   ·rw [hdw, e']
    exact L.mul_mem hwL hzL
 have hKc : ∀ g w : H, w ∉ Subgroup.centralizer {u : H | u ^ 3 = 1} -> g * w * g⁻¹ ∉ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
  intro g w hw h; apply hw; have e : w = g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ := by group
  rw [e]; exact hKn.conj_mem _ h g⁻¹
 have hconjsq : ∀ g w : H, w * w = x ^ 2 -> (g * w * g⁻¹) * (g * w * g⁻¹) = x ^ 2 := by
  intro g w hww
  calc g * w * g⁻¹ * (g * w * g⁻¹) = g * (w * w) * g⁻¹ := by group
   _ = x ^ 2 := by rw [hww, hzc g, mul_inv_cancel_right]
 intro g l hl
 exact t.conj_mem
  (hN3 _ (hDn.conj_mem f (hLD t.f_mem) g) (hKc g f (t.f_not_mem hG)) (hconjsq g f t.ff))
  (hN3 _ (hDn.conj_mem j (hLD t.j_mem) g) (hKc g j (t.j_not_mem hG)) (hconjsq g j t.jj)) hl
theorem TQ.core_conj_cases [Finite H] (hG : M4G H x s) {D L : Subgroup H} {f j u₀ : H}
  (hD : HCrit D) (hLi : Inv3 x L) (hLD : L ≤ D) (t : TQ x L f j u₀) :
  ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), ∀ l ∈ L, o * l * o⁻¹ = l ∨ o * l * o⁻¹ = x ^ 2 * l := by
 intro o ho l hl; have h1 : o * l * o⁻¹ * l⁻¹ ∈ L := L.mul_mem (hLi.co o ho l hl) (L.inv_mem hl)
 have h2 := (hD.conj_mul_inv_mem o ho l (hLD hl)).2
 rcases t.mem_centralizer_three hG h1 h2 with e | e
 ·exact Or.inl (mul_inv_eq_one.mp e)
 ·exact Or.inr (mul_inv_eq_iff_eq_mul.mp e)
theorem TQ.core_centralizer_le [Finite H] [Group.IsSolvable H] (hG : M4G H x s)
  {L : Subgroup H} {f j u₀ : H} (t : TQ x L f j u₀)
  (hLn : ∀ g : H, ∀ l ∈ L, g * l * g⁻¹ ∈ L) :
  ∀ c ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), (∀ l ∈ L, c * l = l * c) -> c ∈ Subgroup.centralizer {u : H | u ^ 3 = 1} := by
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 haveI hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 intro c₀ hc₀O hc₀L; by_contra hc₀K
 let OC : Subgroup H :=
  {carrier := {c | c ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧ ∀ l ∈ L, c * l = l * c}
   mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; refine ⟨Subgroup.mul_mem _ ha hb, fun l hl => ?_⟩
    rw [mul_assoc, hb' l hl, <- mul_assoc, ha' l hl, mul_assoc]
   one_mem' := ⟨Subgroup.one_mem _, fun l _ => by rw [one_mul, mul_one]⟩
   inv_mem' := by
    rintro a ⟨ha, ha'⟩; refine ⟨Subgroup.inv_mem _ ha, fun l hl => ?_⟩
    calc a⁻¹ * l = a⁻¹ * (l * a) * a⁻¹ := by group
     _ = a⁻¹ * (a * l) * a⁻¹ := by rw [ha' l hl]
     _ = l * a⁻¹ := by group }
 have hOCn : OC.Normal := by
  constructor; rintro c ⟨hc, hc'⟩ g; refine ⟨hOn.conj_mem c hc g, fun l hl => ?_⟩
  have h1 := hc' _ (hLn g⁻¹ l hl); rw [inv_inv] at h1
  calc g * c * g⁻¹ * l = g * (c * (g⁻¹ * l * g)) * g⁻¹ := by group
   _ = g * ((g⁻¹ * l * g) * c) * g⁻¹ := by rw [h1]
   _ = l * (g * c * g⁻¹) := by group
 have hOCK : ¬ OC ≤ Subgroup.centralizer {u : H | u ^ 3 = 1} := fun h => hc₀K (h (show c₀ ∈ OC from ⟨hc₀O, hc₀L⟩))
 obtain ⟨D₂, ⟨hD₂n, hD₂O, hD₂K⟩, hD₂C, hD₂min⟩ := exists_minimal_subgroup
  (fun D : Subgroup H => D.Normal ∧ D ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧ ¬ D ≤ Subgroup.centralizer {u : H | u ^ 3 = 1}) OC
  ⟨hOCn, fun c hc => hc.1, hOCK⟩
 have hD₂ : HCrit D₂ :=
  {normal := hD₂n
   le := hD₂O
   nle := hD₂K
   min := fun D' hn hle hK => hD₂min D' ⟨hn, hle.trans hD₂O, hK⟩ hle }
 have hD₂i : Inv3 x D₂ :=
  {cx := fun e he => hD₂n.conj_mem e he x
   co := fun o _ e he => hD₂n.conj_mem e he o
   cu := fun u _ e he => hD₂n.conj_mem e he u }
 obtain ⟨L₃, ⟨hL₃i, hL₃K⟩, hL₃D, hL₃min⟩ := exists_minimal_subgroup
  (fun L' : Subgroup H => Inv3 x L' ∧ ¬ L' ≤ Subgroup.centralizer {u : H | u ^ 3 = 1}) D₂ ⟨hD₂i, hD₂K⟩
 obtain ⟨f₃, j₃, u₃, t₃⟩ := exists_tq_of_inv_critical hG hD₂ hL₃i hL₃D hL₃K
  (fun L' hi hle hK => hL₃min L' ⟨hi, hK⟩ hle)
 exact false_of_commuting_quaternion_pair hG t t₃
  ((hD₂C (hL₃D t₃.f_mem)).2 j t.j_mem) ((hD₂C (hL₃D t₃.j_mem)).2 f t.f_mem)
  ((hD₂C (hL₃D t₃.j_mem)).2 j t.j_mem)
theorem M4G.exists_normal_quaternion [Finite H] [Group.IsSolvable H] (hG : M4G H x s) :
  ∃ (L : Subgroup H) (f j u₀ : H), TQ x L f j u₀ ∧ L ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧
   (∀ g : H, ∀ l ∈ L, g * l * g⁻¹ ∈ L) ∧
   (∀ c ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), (∀ l ∈ L, c * l = l * c) -> c ∈ Subgroup.centralizer {u : H | u ^ 3 = 1}) ∧
   ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), ∀ l ∈ L, o * l * o⁻¹ = l ∨ o * l * o⁻¹ = x ^ 2 * l := by
 obtain ⟨D, L, f, j, u₀, hD, hLi, hLD, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
  hG.exists_critical_quaternion
 have t : TQ x L f j u₀ := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩; have hLn := t.normal hG hD hLi hLD
 exact ⟨L, f, j, u₀, t, hLD.trans hD.le, hLn, t.core_centralizer_le hG hLn,
  t.core_conj_cases hG hD hLi hLD⟩
theorem TQ.conj_formulas (hG : ZC x) {L : Subgroup H} {f j u₀ : H} (t : TQ x L f j u₀) :
  f * j * f⁻¹ = x ^ 2 * j ∧ j * f * j⁻¹ = x ^ 2 * f ∧
   (f * j) * f * (f * j)⁻¹ = x ^ 2 * f ∧ (f * j) * j * (f * j)⁻¹ = x ^ 2 * j := by
 have hzz := hG.zz; have hzc := hG.zc
 have hfj : f * j * f⁻¹ = x ^ 2 * j := by
  have h1 : f * j = x ^ 2 * (j * f) := by
   rw [t.jf, <- mul_assoc, hzz, one_mul]
  rw [h1]; simp only [mul_assoc, mul_inv_cancel, mul_one]
 have hjf : j * f * j⁻¹ = x ^ 2 * f := by
  rw [t.jf]; simp only [mul_assoc, mul_inv_cancel, mul_one]
 refine ⟨hfj, hjf, ?_, ?_⟩
 ·calc f * j * f * (f * j)⁻¹ = f * (j * f * j⁻¹) * f⁻¹ := by group
   _ = f * (x ^ 2 * f) * f⁻¹ := by rw [hjf]
   _ = (f * x ^ 2) := by simp only [mul_assoc, mul_inv_cancel, mul_one]
   _ = x ^ 2 * f := hzc f
 ·calc f * j * j * (f * j)⁻¹ = f * j * f⁻¹ := by group
   _ = x ^ 2 * j := hfj
theorem TQ.exists_inner (hG : ZC x) {L : Subgroup H} {f j u₀ : H} (t : TQ x L f j u₀)
  {d : H} (hf : d * f * d⁻¹ = f ∨ d * f * d⁻¹ = x ^ 2 * f)
  (hj : d * j * d⁻¹ = j ∨ d * j * d⁻¹ = x ^ 2 * j) :
  ∃ w ∈ L, (w⁻¹ * d) * f = f * (w⁻¹ * d) ∧ (w⁻¹ * d) * j = j * (w⁻¹ * d) := by
 obtain ⟨hfj, hjf, hfjf, hfjj⟩ := t.conj_formulas hG
 have hadj : ∀ w g : H, d * g * d⁻¹ = w * g * w⁻¹ -> (w⁻¹ * d) * g = g * (w⁻¹ * d) := by
  intro w g h
  calc w⁻¹ * d * g = w⁻¹ * (d * g * d⁻¹) * d := by group
   _ = w⁻¹ * (w * g * w⁻¹) * d := by rw [h]
   _ = g * (w⁻¹ * d) := by group
 rcases hf with ef | ef <;> rcases hj with ej | ej
 ·exact ⟨1, L.one_mem, hadj 1 f (by rw [ef, one_mul, inv_one, mul_one]),
   hadj 1 j (by rw [ej, one_mul, inv_one, mul_one])⟩
 ·exact ⟨f, t.f_mem, hadj f f (by rw [ef, mul_inv_cancel_right]), hadj f j (by rw [ej, hfj])⟩
 ·exact ⟨j, t.j_mem, hadj j f (by rw [ef, hjf]), hadj j j (by rw [ej, mul_inv_cancel_right])⟩
 ·exact ⟨f * j, L.mul_mem t.f_mem t.j_mem, hadj (f * j) f (by rw [ef, hfjf]),
   hadj (f * j) j (by rw [ej, hfjj])⟩
end Quat

-- ===== M4ThreeD =====

section Ending
structure EndCfg (G : Type) [Group G] (x s f j u : G) (L : Subgroup G) : Prop where
 rat : (∀ (r₉ : G) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))
 sq_ne : x ^ 2 ≠ 1
 pow4 : x ^ 4 = 1
 zc : ∀ a : G, a * x ^ 2 = x ^ 2 * a
 ss : s * s = 1
 sx : s * x = x * s
 cent : ∀ a : G, a * x = x * a -> ∃ i : ℕ, i < 4 ∧ (a = x ^ i ∨ a = x ^ i * s)
 olem : ∀ o : G, o * s = s * o -> x * o * x⁻¹ ≠ o * s
 olem' : ∀ o : G, o * (x ^ 2 * s) = x ^ 2 * s * o -> x * o * x⁻¹ ≠ o * (x ^ 2 * s)
 tq : TQ x L f j u
 two : ∀ c : G, c * f = f * c -> c * j = j * c -> ∃ k : ℕ, c ^ 2 ^ k = 1
 cu : ∀ c : G, c * f = f * c -> c * j = j * c -> u * c = c * u
 cover : ∀ g : G, ∃ (i e : ℕ) (w c : G), i < 3 ∧ e < 2 ∧ w ∈ L ∧ c * f = f * c ∧ c * j = j * c ∧
  g = u ^ i * x ^ e * w * c
variable {G : Type} [Group G] {x s f j u : G} {L : Subgroup G}

theorem EndCfg.zC (h : EndCfg G x s f j u L) : ZC x :=
 ⟨h.sq_ne, by rw [<- pow_add]; exact h.pow4, h.zc⟩
theorem EndCfg.conj_mem' (h : EndCfg G x s f j u L) (g : G) {l : G} (hl : l ∈ L) :
  g * l * g⁻¹ ∈ L := by
 have t := h.tq; have hzL : x ^ 2 ∈ L := t.ff ▸ L.mul_mem t.f_mem t.f_mem
 have hfj : f * j ∈ L := L.mul_mem t.f_mem t.j_mem
 have hu : ∀ l ∈ L, u * l * u⁻¹ ∈ L := fun l hl =>
  t.conj_mem (by rw [t.uf]; exact t.j_mem) (by rw [t.uj]; exact hfj) hl
 have hxj : x * j * x⁻¹ ∈ L := by
  rcases t.xj with e | e
  ·rw [e]
   exact hfj
  ·rw [e]
   exact L.mul_mem hzL hfj
 have hx : ∀ l ∈ L, x * l * x⁻¹ ∈ L := fun l hl =>
  t.conj_mem (by rw [t.xf]; exact L.mul_mem hzL t.f_mem) hxj hl
 have hpow : ∀ a : G, (∀ l ∈ L, a * l * a⁻¹ ∈ L) →
   ∀ n : ℕ, ∀ l ∈ L, a ^ n * l * (a ^ n)⁻¹ ∈ L := by
  intro a ha n
  induction n with
  | zero =>
   intro l hl; rw [pow_zero, one_mul, inv_one, mul_one]; exact hl
  | succ n ih =>
   intro l hl
   have e : a ^ (n + 1) * l * (a ^ (n + 1))⁻¹ = a * (a ^ n * l * (a ^ n)⁻¹) * a⁻¹ := by
    rw [pow_succ']; group
   rw [e]; exact ha _ (ih l hl)
 obtain ⟨i, e, w, c, -, -, hw, hcf, hcj, rfl⟩ := h.cover g
 have e1 : c * l * c⁻¹ = l := by rw [t.commute_of_commute hcf hcj hl, mul_inv_cancel_right]
 have e2 : u ^ i * x ^ e * w * c * l * (u ^ i * x ^ e * w * c)⁻¹ =
   u ^ i * (x ^ e * (w * (c * l * c⁻¹) * w⁻¹) * (x ^ e)⁻¹) * (u ^ i)⁻¹ := by group
 rw [e2, e1]; exact hpow u hu i _ (hpow x hx e _ (L.mul_mem (L.mul_mem hw hl) (L.inv_mem hw)))
theorem EndCfg.mem_centralizer_iff (h : EndCfg G x s f j u L) (c : G) :
  c ∈ Subgroup.centralizer (L : Set G) ↔ c * f = f * c ∧ c * j = j * c := by
 constructor
 ·intro hc
  exact ⟨(Subgroup.mem_centralizer_iff.mp hc f h.tq.f_mem).symm,
   (Subgroup.mem_centralizer_iff.mp hc j h.tq.j_mem).symm⟩
 ·rintro ⟨hf, hj⟩
  exact Subgroup.mem_centralizer_iff.mpr fun l hl => (h.tq.commute_of_commute hf hj hl).symm
theorem EndCfg.normal_centralizer (h : EndCfg G x s f j u L) :
  (Subgroup.centralizer (L : Set G)).Normal := by
 constructor; intro c hc g
 rw [Subgroup.mem_centralizer_iff] at hc ⊢
 intro l hl; have h1 := hc _ (h.conj_mem' g⁻¹ hl); rw [inv_inv] at h1
 calc l * (g * c * g⁻¹) = g * ((g⁻¹ * l * g) * c) * g⁻¹ := by group
  _ = g * (c * (g⁻¹ * l * g)) * g⁻¹ := by rw [h1]
  _ = g * c * g⁻¹ * l := by group
theorem EndCfg.x_mul_f_ne (h : EndCfg G x s f j u L) : x * f ≠ f * x := by
 intro e; apply h.sq_ne; have h1 := h.tq.xf; rw [e, mul_inv_cancel_right] at h1
 exact mul_eq_right.mp h1.symm
theorem EndCfg.kinds (h : EndCfg G x s f j u L) :
  ∃ c₀ : G, c₀ * f = f * c₀ ∧ c₀ * j = j * c₀ ∧
   (c₀ = s ∨ c₀ = x * s ∨ c₀ = s * f⁻¹ ∨ c₀ = x * s * f⁻¹) := by
 have t := h.tq; have hZ := h.zC; have hzc := h.zc; have hzz := hZ.zz
 have hcs : ∀ q : G, q = 1 ∨ q = x ^ 2 -> (∀ g : G, g * q = q * g) ∧ q * q = 1 := by
  rintro q (rfl | rfl)
  ·exact ⟨fun g => by rw [mul_one, one_mul], mul_one 1⟩
  ·exact ⟨hzc, hzz⟩
 have hnos : ∀ a b : G, ((∀ g : G, g * a = a * g) ∧ a * a = 1) →
   ((∀ g : G, g * b = b * g) ∧ b * b = 1) -> a * f ≠ b := by
  rintro a b ⟨ha, ha2⟩ ⟨-, hb2⟩ e; apply h.sq_ne
  calc x ^ 2 = (a * a) * (f * f) := by rw [ha2, one_mul, t.ff]
   _ = a * (a * f) * f := by simp only [mul_assoc]
   _ = a * (f * a) * f := by rw [ha f]
   _ = (a * f) * (a * f) := by simp only [mul_assoc]
   _ = 1 := by rw [e, hb2]
 have hmulcs : ∀ a b : G, ((∀ g : G, g * a = a * g) ∧ a * a = 1) →
   ((∀ g : G, g * b = b * g) ∧ b * b = 1) -> (∀ g : G, g * (a * b) = a * b * g) ∧
    a * b * (a * b) = 1 := by
  rintro a b ⟨ha, ha2⟩ ⟨hb, hb2⟩
  refine ⟨fun g => by rw [<- mul_assoc, ha g, mul_assoc, hb g, mul_assoc], ?_⟩
  calc a * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
   _ = a * (a * b) * b := by rw [hb a]
   _ = (a * a) * (b * b) := by simp only [mul_assoc]
   _ = 1 := by rw [ha2, hb2, one_mul]
 have hshape : ∀ l ∈ L, ∃ q : G, (q = 1 ∨ q = x ^ 2) ∧
   (l = q ∨ l = q * f ∨ l = q * j ∨ l = q * (f * j)) := by
  intro l hl; rcases t.cases hZ hl with e | e | e | e | e | e | e | e
  ·exact ⟨1, Or.inl rfl, Or.inl e⟩
  ·exact ⟨1, Or.inl rfl, Or.inr (Or.inl (by rw [e, one_mul]))⟩
  ·exact ⟨x ^ 2, Or.inr rfl, Or.inl e⟩
  ·exact ⟨x ^ 2, Or.inr rfl, Or.inr (Or.inl e)⟩
  ·exact ⟨1, Or.inl rfl, Or.inr (Or.inr (Or.inl (by rw [e, one_mul])))⟩
  ·exact ⟨1, Or.inl rfl, Or.inr (Or.inr (Or.inr (by rw [e, one_mul])))⟩
  ·exact ⟨x ^ 2, Or.inr rfl, Or.inr (Or.inr (Or.inl e))⟩
  ·exact ⟨x ^ 2, Or.inr rfl, Or.inr (Or.inr (Or.inr e))⟩
 obtain ⟨p, hp, hxj⟩ : ∃ p : G, (p = 1 ∨ p = x ^ 2) ∧ x * j * x⁻¹ = p * (f * j) := by
  rcases t.xj with e | e
  ·exact ⟨1, Or.inl rfl, by rw [e, one_mul]⟩
  ·exact ⟨x ^ 2, Or.inr rfl, e⟩
 obtain ⟨hpc, hp2⟩ := hcs p hp
 have hxq : ∀ q m : G, (∀ g : G, g * q = q * g) -> x * (q * m) * x⁻¹ = q * (x * m * x⁻¹) := by
  intro q m hq
  calc x * (q * m) * x⁻¹ = (x * q) * m * x⁻¹ := by simp only [mul_assoc]
   _ = (q * x) * m * x⁻¹ := by rw [hq x]
   _ = q * (x * m * x⁻¹) := by simp only [mul_assoc]
 have hxfj : x * (f * j) * x⁻¹ = p * j := by
  calc x * (f * j) * x⁻¹ = (x * f * x⁻¹) * (x * j * x⁻¹) := by group
   _ = x ^ 2 * f * (p * (f * j)) := by rw [t.xf, hxj]
   _ = x ^ 2 * (f * p) * (f * j) := by simp only [mul_assoc]
   _ = x ^ 2 * (p * f) * (f * j) := by rw [hpc f]
   _ = (x ^ 2 * p) * (f * f) * j := by simp only [mul_assoc]
   _ = (p * x ^ 2) * x ^ 2 * j := by rw [t.ff, hpc (x ^ 2)]
   _ = p * (x ^ 2 * x ^ 2) * j := by simp only [mul_assoc]
   _ = p * j := by rw [hzz, mul_one]
 have hxs : ∀ l : G, x * (s * l * s⁻¹) * x⁻¹ = s * (x * l * x⁻¹) * s⁻¹ := by
  intro l
  calc x * (s * l * s⁻¹) * x⁻¹ = (x * s) * l * (x * s)⁻¹ := by group
   _ = (s * x) * l * (s * x)⁻¹ := by rw [h.sx]
   _ = s * (x * l * x⁻¹) * s⁻¹ := by group
 obtain ⟨q₁, hq₁, hF⟩ : ∃ q : G, (q = 1 ∨ q = x ^ 2) ∧ s * f * s⁻¹ = q * f := by
  have hxF : x * (s * f * s⁻¹) * x⁻¹ = x ^ 2 * (s * f * s⁻¹) := by
   rw [hxs, t.xf]
   calc s * (x ^ 2 * f) * s⁻¹ = (s * x ^ 2) * f * s⁻¹ := by simp only [mul_assoc]
    _ = (x ^ 2 * s) * f * s⁻¹ := by rw [hzc s]
    _ = x ^ 2 * (s * f * s⁻¹) := by simp only [mul_assoc]
  obtain ⟨q, hq, e | e | e | e⟩ := hshape _ (h.conj_mem' s t.f_mem)
  ·exfalso
   obtain ⟨hqc, -⟩ := hcs q hq; rw [e] at hxF
   have h1 : x * q * x⁻¹ = q := by rw [hqc x, mul_inv_cancel_right]
   rw [h1] at hxF; exact h.sq_ne (mul_eq_right.mp hxF.symm)
  ·exact ⟨q, hq, e⟩
  ·exfalso
   obtain ⟨hqc, hq2⟩ := hcs q hq; rw [e, hxq q j hqc, hxj] at hxF
   apply hnos (q * p) (x ^ 2 * q) (hmulcs q p ⟨hqc, hq2⟩ ⟨hpc, hp2⟩)
    (hmulcs _ q ⟨hzc, hzz⟩ ⟨hqc, hq2⟩)
   have h1 : q * p * f * j = x ^ 2 * q * j := by
    calc q * p * f * j = q * (p * (f * j)) := by simp only [mul_assoc]
     _ = x ^ 2 * (q * j) := hxF
     _ = x ^ 2 * q * j := by simp only [mul_assoc]
   exact mul_right_cancel h1
  ·exfalso
   obtain ⟨hqc, hq2⟩ := hcs q hq; rw [e, hxq q (f * j) hqc, hxfj] at hxF
   apply hnos (x ^ 2 * q) (q * p) (hmulcs _ q ⟨hzc, hzz⟩ ⟨hqc, hq2⟩)
    (hmulcs q p ⟨hqc, hq2⟩ ⟨hpc, hp2⟩)
   have h1 : x ^ 2 * q * f * j = q * p * j := by
    calc x ^ 2 * q * f * j = x ^ 2 * (q * (f * j)) := by simp only [mul_assoc]
     _ = q * (p * j) := hxF.symm
     _ = q * p * j := by simp only [mul_assoc]
   exact mul_right_cancel h1
 obtain ⟨hq₁c, hq₁2⟩ := hcs q₁ hq₁
 have hxJ : x * (s * j * s⁻¹) * x⁻¹ = p * q₁ * f * (s * j * s⁻¹) := by
  rw [hxs, hxj]
  calc s * (p * (f * j)) * s⁻¹ = (s * p) * (f * j) * s⁻¹ := by simp only [mul_assoc]
   _ = (p * s) * (f * j) * s⁻¹ := by rw [hpc s]
   _ = p * (s * f * s⁻¹) * (s * j * s⁻¹) := by group
   _ = p * (q₁ * f) * (s * j * s⁻¹) := by rw [hF]
   _ = p * q₁ * f * (s * j * s⁻¹) := by simp only [mul_assoc]
 have hpq := hmulcs p q₁ ⟨hpc, hp2⟩ ⟨hq₁c, hq₁2⟩
 obtain ⟨r, hr, hrf, hrj⟩ : ∃ r : G, (r = s ∨ r = x * s) ∧ r * f * r⁻¹ = f ∧
   (r * j * r⁻¹ = j ∨ r * j * r⁻¹ = x ^ 2 * j) := by
  obtain ⟨q, hq, e | e | e | e⟩ := hshape _ (h.conj_mem' s t.j_mem)
  ·exfalso
   obtain ⟨hqc, -⟩ := hcs q hq; rw [e] at hxJ
   have h1 : x * q * x⁻¹ = q := by rw [hqc x, mul_inv_cancel_right]
   rw [h1] at hxJ
   exact hnos (p * q₁) 1 hpq ⟨fun g => by rw [mul_one, one_mul], mul_one 1⟩
    (mul_eq_right.mp hxJ.symm)
  ·exfalso
   obtain ⟨hqc, hq2⟩ := hcs q hq; rw [e, hxq q f hqc, t.xf] at hxJ
   apply hnos (p * q₁) (x ^ 2) hpq ⟨hzc, hzz⟩
   have h1 : p * q₁ * f * (q * f) = x ^ 2 * (q * f) := by
    calc p * q₁ * f * (q * f) = q * (x ^ 2 * f) := hxJ.symm
     _ = (q * x ^ 2) * f := by simp only [mul_assoc]
     _ = (x ^ 2 * q) * f := by rw [hqc (x ^ 2)]
     _ = x ^ 2 * (q * f) := by simp only [mul_assoc]
   exact mul_right_cancel h1
  ·
   obtain ⟨hqc, hq2⟩ := hcs q hq
   have hq1 : q₁ = 1 := by
    rw [e, hxq q j hqc, hxj] at hxJ
    have h1 : q₁ * (q * p * (f * j)) = q * p * (f * j) := by
     calc q₁ * (q * p * (f * j)) = (q₁ * q) * (p * (f * j)) := by simp only [mul_assoc]
      _ = (q * q₁) * (p * (f * j)) := by rw [hqc q₁]
      _ = q * (q₁ * p) * (f * j) := by simp only [mul_assoc]
      _ = q * (p * q₁) * (f * j) := by rw [hpc q₁]
      _ = p * q₁ * (q * f) * j := by
       rw [<- hqc (p * q₁)]; simp only [mul_assoc]
      _ = p * q₁ * (f * q) * j := by rw [hqc f]
      _ = p * q₁ * f * (q * j) := by simp only [mul_assoc]
      _ = q * (p * (f * j)) := hxJ.symm
      _ = q * p * (f * j) := by simp only [mul_assoc]
    exact mul_eq_right.mp h1
   refine ⟨s, Or.inl rfl, by rw [hF, hq1, one_mul], ?_⟩
   rcases hq with rfl | rfl
   ·exact Or.inl (by rw [e, one_mul])
   ·exact Or.inr e
  ·
   obtain ⟨hqc, hq2⟩ := hcs q hq
   have hq1 : q₁ = x ^ 2 := by
    rw [e, hxq q (f * j) hqc, hxfj] at hxJ
    have h1 : (q₁ * x ^ 2) * (q * p * j) = q * p * j := by
     calc (q₁ * x ^ 2) * (q * p * j) = q₁ * (x ^ 2 * q) * (p * j) := by simp only [mul_assoc]
      _ = q₁ * (q * x ^ 2) * (p * j) := by rw [hqc (x ^ 2)]
      _ = (q₁ * q) * (x ^ 2 * p) * j := by simp only [mul_assoc]
      _ = (q * q₁) * (p * x ^ 2) * j := by rw [hqc q₁, hpc (x ^ 2)]
      _ = q * (q₁ * p) * x ^ 2 * j := by simp only [mul_assoc]
      _ = q * (p * q₁) * (f * f) * j := by rw [hpc q₁, t.ff]
      _ = (q * (p * q₁)) * f * (f * j) := by simp only [mul_assoc]
      _ = ((p * q₁) * q) * f * (f * j) := by rw [hqc (p * q₁)]
      _ = p * q₁ * (q * f) * (f * j) := by simp only [mul_assoc]
      _ = p * q₁ * (f * q) * (f * j) := by rw [hqc f]
      _ = p * q₁ * f * (q * (f * j)) := by simp only [mul_assoc]
      _ = q * (p * j) := hxJ.symm
      _ = q * p * j := by simp only [mul_assoc]
    have h2 : q₁ * x ^ 2 = 1 := mul_eq_right.mp h1
    calc q₁ = q₁ * (x ^ 2 * x ^ 2) := by rw [hzz, mul_one]
     _ = (q₁ * x ^ 2) * x ^ 2 := by simp only [mul_assoc]
     _ = x ^ 2 := by rw [h2, one_mul]
   have hrf : x * s * f * (x * s)⁻¹ = f := by
    calc x * s * f * (x * s)⁻¹ = x * (s * f * s⁻¹) * x⁻¹ := by group
     _ = x * (x ^ 2 * f) * x⁻¹ := by rw [hF, hq1]
     _ = x ^ 2 * (x * f * x⁻¹) := hxq _ f hzc
     _ = (x ^ 2 * x ^ 2) * f := by rw [t.xf, mul_assoc]
     _ = f := by rw [hzz, one_mul]
   have hrj : x * s * j * (x * s)⁻¹ = q * p * j := by
    calc x * s * j * (x * s)⁻¹ = x * (s * j * s⁻¹) * x⁻¹ := by group
     _ = x * (q * (f * j)) * x⁻¹ := by rw [e]
     _ = q * (x * (f * j) * x⁻¹) := hxq _ _ hqc
     _ = q * p * j := by rw [hxfj, mul_assoc]
   refine ⟨x * s, Or.inr rfl, hrf, ?_⟩; rw [hrj]
   rcases hq with rfl | rfl <;> rcases hp with rfl | rfl
   ·exact Or.inl (by rw [one_mul, one_mul])
   ·exact Or.inr (by rw [one_mul])
   ·exact Or.inr (by rw [mul_one])
   ·exact Or.inl (by rw [hzz, one_mul])
 have hrf' : r * f = f * r := by
  calc r * f = (r * f * r⁻¹) * r := by group
   _ = f * r := by rw [hrf]
 rcases hrj with e | e
 ·have hrj' : r * j = j * r := by
   calc r * j = (r * j * r⁻¹) * r := by group
    _ = j * r := by rw [e]
  refine ⟨r, hrf', hrj', ?_⟩; rcases hr with rfl | rfl
  ·exact Or.inl rfl
  ·exact Or.inr (Or.inl rfl)
 ·have hrj' : r * j = x ^ 2 * j * r := by
   calc r * j = (r * j * r⁻¹) * r := by group
    _ = x ^ 2 * j * r := by rw [e]
  have hfj : f⁻¹ * j = x ^ 2 * j * f⁻¹ := by
   have h1 := (t.conj_formulas hZ).1
   calc f⁻¹ * j = (x ^ 2 * x ^ 2) * (f⁻¹ * j) := by rw [hzz, one_mul]
    _ = x ^ 2 * (x ^ 2 * f⁻¹) * j := by simp only [mul_assoc]
    _ = x ^ 2 * (f⁻¹ * x ^ 2) * j := by rw [hzc f⁻¹]
    _ = x ^ 2 * (f⁻¹ * (x ^ 2 * j)) := by simp only [mul_assoc]
    _ = x ^ 2 * (f⁻¹ * (f * j * f⁻¹)) := by rw [h1]
    _ = x ^ 2 * j * f⁻¹ := by group
  refine ⟨r * f⁻¹, ?_, ?_, ?_⟩
  ·calc r * f⁻¹ * f = r := by group
    _ = (r * f) * f⁻¹ := by group
    _ = f * (r * f⁻¹) := by rw [hrf', mul_assoc]
  ·calc r * f⁻¹ * j = r * (f⁻¹ * j) := by simp only [mul_assoc]
    _ = r * (x ^ 2 * j * f⁻¹) := by rw [hfj]
    _ = (r * x ^ 2) * j * f⁻¹ := by simp only [mul_assoc]
    _ = x ^ 2 * (r * j) * f⁻¹ := by rw [hzc r, mul_assoc (x ^ 2)]
    _ = x ^ 2 * (x ^ 2 * j * r) * f⁻¹ := by rw [hrj']
    _ = (x ^ 2 * x ^ 2) * j * r * f⁻¹ := by simp only [mul_assoc]
    _ = j * (r * f⁻¹) := by rw [hzz, one_mul, mul_assoc]
  ·rcases hr with rfl | rfl
   ·exact Or.inr (Or.inr (Or.inl rfl))
   ·exact Or.inr (Or.inr (Or.inr rfl))
theorem EndCfg.false_of_kind_three_four [Finite G] (h : EndCfg G x s f j u L) {c₀ : G}
    (hf : c₀ * f = f * c₀) (hj : c₀ * j = j * c₀) {i : ℕ} (hs : s = x ^ i * c₀ * f) : False := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have t := h.tq; have hZ := h.zC; have hzc := h.zc; have hzz := hZ.zz; have hxf := h.x_mul_f_ne
  obtain ⟨C, hCdef⟩ : ∃ C : Subgroup G, C = Subgroup.centralizer (L : Set G) := ⟨_, rfl⟩
  have hCmem : ∀ c : G, c ∈ C ↔ c * f = f * c ∧ c * j = j * c := fun c => by
    rw [hCdef]; exact h.mem_centralizer_iff c
  haveI hCn : C.Normal := hCdef ▸ h.normal_centralizer
  have hCL : ∀ c ∈ C, ∀ l ∈ L, l * c = c * l := fun c hc l hl => by
    rw [hCdef] at hc; exact Subgroup.mem_centralizer_iff.mp hc l hl
  have hC2 : IsPGroup 2 C := by
    rintro ⟨c, hc⟩; obtain ⟨k, hk⟩ := h.two c ((hCmem c).mp hc).1 ((hCmem c).mp hc).2
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  haveI : Group.IsSolvable C := by
    haveI := hC2.isNilpotent
    infer_instance
  have hCu : ∀ c ∈ C, ∀ n : ℕ, u ^ n * c * (u ^ n)⁻¹ = c := by
    intro c hc n; have h1 : Commute u c := h.cu c ((hCmem c).mp hc).1 ((hCmem c).mp hc).2
    rw [(h1.pow_left n).eq, mul_inv_cancel_right]
  have hzC : x ^ 2 ∈ C := (hCmem _).mpr ⟨(hzc f).symm, (hzc j).symm⟩
  have hc₀C : c₀ ∈ C := (hCmem c₀).mpr ⟨hf, hj⟩
  have hgc : ∀ (n e : ℕ) (w c c' : G), w ∈ L -> c ∈ C -> c' ∈ C →
      (u ^ n * x ^ e * w * c) * c' * (u ^ n * x ^ e * w * c)⁻¹ =
        x ^ e * (c * c' * c⁻¹) * (x ^ e)⁻¹ := by
    intro n e w c c' hw hc hc'
    have h1 : c * c' * c⁻¹ ∈ C := C.mul_mem (C.mul_mem hc hc') (C.inv_mem hc)
    have h2 : w * (c * c' * c⁻¹) * w⁻¹ = c * c' * c⁻¹ := by
      rw [hCL _ h1 w hw, mul_inv_cancel_right]
    have h3 : x ^ e * (c * c' * c⁻¹) * (x ^ e)⁻¹ ∈ C := hCn.conj_mem _ h1 _
    calc u ^ n * x ^ e * w * c * c' * (u ^ n * x ^ e * w * c)⁻¹
        = u ^ n * (x ^ e * (w * (c * c' * c⁻¹) * w⁻¹) * (x ^ e)⁻¹) * (u ^ n)⁻¹ := by group
      _ = x ^ e * (c * c' * c⁻¹) * (x ^ e)⁻¹ := by rw [h2, hCu _ h3 n]
  have hu1 : u ≠ 1 := by
    intro e; apply t.not_comm hZ; have h1 := t.uf; rw [e, one_mul, inv_one, mul_one] at h1; rw [h1]
  have huL : u ∉ L := by
    intro hu; apply hu1
    have h4 : u ^ 4 = 1 := by
      rcases t.sq_cases hZ hu with ⟨e, -⟩ | e
      · rw [show 4 = 2 + 2 from rfl, pow_add, pow_two, e, one_mul]
      · rw [show 4 = 2 + 2 from rfl, pow_add, pow_two, e, hzz]
    calc u = u ^ 4 * (u ^ 3)⁻¹ := by group
      _ = 1 := by rw [h4, t.hu, inv_one, mul_one]
  have hA : ∀ c' ∈ C, ∃ d ∈ C, d * c' * d⁻¹ = x * c' * x⁻¹ := by
    intro c' hc'; obtain ⟨k, hk⟩ := h.two c' ((hCmem c').mp hc').1 ((hCmem c').mp hc').2
    have huc : Commute u c' := h.cu c' ((hCmem c').mp hc').1 ((hCmem c').mp hc').2
    obtain ⟨g, hg1, hg2⟩ := exists_commute_conj_inv_of_rational h.rat huc (a := 1)
      (by rw [pow_one]; exact t.hu) hk
    obtain ⟨n, e, w, c, -, he, hw, hcf, hcj, rfl⟩ := h.cover g
    have hc : c ∈ C := (hCmem c).mpr ⟨hcf, hcj⟩; have h1 := hgc n e w c c' hw hc hc'
    rw [hg1, mul_inv_cancel_right] at h1; interval_cases e
    · exfalso
      have hcu : c * u * c⁻¹ = u := by rw [<- h.cu c hcf hcj, mul_inv_cancel_right]
      have h5 : w * u * w⁻¹ = u⁻¹ := by
        calc w * u * w⁻¹ = w * (c * u * c⁻¹) * w⁻¹ := by rw [hcu]
          _ = (u ^ n)⁻¹ * (u ^ n * x ^ 0 * w * c * u * (u ^ n * x ^ 0 * w * c)⁻¹) * u ^ n := by
            group
          _ = u⁻¹ := by
            rw [hg2]; group
      have h6 : u = w⁻¹ * u⁻¹ * w := by
        rw [<- h5]; group
      have h7 : u⁻¹ = u * w⁻¹ * u⁻¹ * w := by
        calc u⁻¹ = u * u * (u ^ 3)⁻¹ := by group
          _ = u * u := by rw [t.hu, inv_one, mul_one]
          _ = u * (w⁻¹ * u⁻¹ * w) := by rw [<- h6]
          _ = u * w⁻¹ * u⁻¹ * w := by simp only [mul_assoc]
      have h8 : u⁻¹ ∈ L := by
        rw [h7]; exact L.mul_mem (h.conj_mem' u (L.inv_mem hw)) hw
      exact huL (by simpa using L.inv_mem h8)
    · rw [pow_one] at h1
      refine ⟨(x * c * x⁻¹)⁻¹, C.inv_mem (hCn.conj_mem c hc x), ?_⟩
      calc (x * c * x⁻¹)⁻¹ * c' * (x * c * x⁻¹)⁻¹⁻¹
          = (x * c * x⁻¹)⁻¹ * (x * (c * c' * c⁻¹) * x⁻¹) * (x * c * x⁻¹) := by
            rw [<- h1, inv_inv]
        _ = x * c' * x⁻¹ := by group
  have hB : ∀ c' ∈ C, ∃ d ∈ C, d * c' * d⁻¹ = c'⁻¹ := by
    intro c' hc'; obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_inv_of_rational h.rat c')
    obtain ⟨n, e, w, c, -, he, hw, hcf, hcj, rfl⟩ := h.cover g
    have hc : c ∈ C := (hCmem c).mpr ⟨hcf, hcj⟩; have h1 := hgc n e w c c' hw hc hc'; rw [hg] at h1
    interval_cases e
    · refine ⟨c, hc, ?_⟩
      rw [h1]; group
    · rw [pow_one] at h1
      obtain ⟨d, hd, hd'⟩ := hA (c * c' * c⁻¹) (C.mul_mem (C.mul_mem hc hc') (C.inv_mem hc))
      refine ⟨d * c, C.mul_mem hd hc, ?_⟩; rw [h1, <- hd']; group
  have hpowx : ∀ m : ℕ, x ^ m * f = f * x ^ m -> x ^ m = 1 ∨ x ^ m = x ^ 2 := by
    intro m hm
    have e : x ^ m = x ^ (m % 4) :=
      pow_eq_pow_of_modEq_of_pow_eq_one h.pow4 (Nat.mod_modEq m 4).symm
    rw [e] at hm ⊢
    clear e; have hlt : m % 4 < 4 := Nat.mod_lt m (by norm_num)
    interval_cases (m % 4)
    · exact Or.inl (pow_zero x)
    · rw [pow_one] at hm
      exact absurd hm hxf
    · exact Or.inr rfl
    · exfalso
      apply hxf; have e3 : x ^ 3 = x ^ 2 * x := pow_succ x 2
      have h1 : x ^ 2 * (x * f) = x ^ 2 * (f * x) := by
        calc x ^ 2 * (x * f) = x ^ 3 * f := by rw [e3, mul_assoc]
          _ = f * x ^ 3 := hm
          _ = f * x ^ 2 * x := by rw [e3, mul_assoc]
          _ = x ^ 2 * (f * x) := by rw [hzc f, mul_assoc]
      exact mul_left_cancel h1
  have hfixG : ∀ a ∈ C, a * x = x * a -> a = 1 ∨ a = x ^ 2 := by
    intro a ha hax; obtain ⟨n, -, e | e⟩ := h.cent a hax
    · rcases hpowx n (by rw [<- e]; exact ((hCmem a).mp ha).1) with h1 | h1
      · exact Or.inl (e.trans h1)
      · exact Or.inr (e.trans h1)
    · exfalso
      have hy : a = x ^ (n + i) * c₀ * f := by
        rw [e, hs, pow_add]; simp only [mul_assoc]
      have hyf : x ^ (n + i) * f ∈ C := by
        have h1 : x ^ (n + i) * f = a * c₀⁻¹ := by
          rw [hy]
          calc x ^ (n + i) * f = x ^ (n + i) * (c₀ * f) * c₀⁻¹ := by
                rw [hf]; group
            _ = x ^ (n + i) * c₀ * f * c₀⁻¹ := by simp only [mul_assoc]
        rw [h1]; exact C.mul_mem ha (C.inv_mem hc₀C)
      have h1 := ((hCmem _).mp hyf).1
      have h2 : x ^ (n + i) * f = f * x ^ (n + i) := by
        have h3 : x ^ (n + i) * f * f = f * x ^ (n + i) * f := by rw [h1, mul_assoc]
        exact mul_right_cancel h3
      have h3 := ((hCmem _).mp hyf).2; apply t.not_comm hZ; rcases hpowx _ h2 with h4 | h4
      · rw [h4, one_mul] at h3
        exact h3.symm
      · rw [h4] at h3
        have h5 : x ^ 2 * (f * j) = x ^ 2 * (j * f) := by
          calc x ^ 2 * (f * j) = x ^ 2 * f * j := (mul_assoc _ _ _).symm
            _ = j * (x ^ 2 * f) := h3
            _ = j * x ^ 2 * f := (mul_assoc _ _ _).symm
            _ = x ^ 2 * j * f := by rw [hzc j]
            _ = x ^ 2 * (j * f) := mul_assoc _ _ _
        exact (mul_left_cancel h5).symm
  have hall : ∀ c ∈ C, c = 1 ∨ c = x ^ 2 := by
    intro c hc
    have hα2 : ∀ a : C, MulAut.conjNormal x (MulAut.conjNormal x a) = a := by
      intro a; apply Subtype.ext; rw [MulAut.conjNormal_apply, MulAut.conjNormal_apply]
      calc x * (x * (a : G) * x⁻¹) * x⁻¹ = x ^ 2 * a * (x ^ 2)⁻¹ := by
            rw [pow_two]; group
        _ = a := by rw [<- hzc, mul_inv_cancel_right]
    have hconj : ∀ a : C, IsConj a (MulAut.conjNormal x a) := by
      intro a; obtain ⟨d, hd, hd'⟩ := hA a a.2; refine isConj_iff.mpr ⟨⟨d, hd⟩, Subtype.ext ?_⟩
      rw [MulAut.conjNormal_apply]; exact hd'
    have hrat : ∀ a : C, IsConj a a⁻¹ := by
      intro a; obtain ⟨d, hd, hd'⟩ := hB a a.2; exact isConj_iff.mpr ⟨⟨d, hd⟩, Subtype.ext hd'⟩
    have hfix : ∀ a : C, MulAut.conjNormal x a = a -> a = 1 ∨ a = ⟨x ^ 2, hzC⟩ := by
      intro a ha; have h1 : x * (a : G) * x⁻¹ = a := by rw [<- MulAut.conjNormal_apply, ha]
      have h2 : (a : G) * x = x * a := by
        calc (a : G) * x = (x * a * x⁻¹) * x := by rw [h1]
          _ = x * a := inv_mul_cancel_right _ _
      rcases hfixG a a.2 h2 with e | e
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr (Subtype.ext e)
    have hσ1 : (⟨x ^ 2, hzC⟩ : C) ≠ 1 := fun e => h.sq_ne (congrArg Subtype.val e)
    have hσ : MulAut.conjNormal x (⟨x ^ 2, hzC⟩ : C) = ⟨x ^ 2, hzC⟩ := by
      apply Subtype.ext; rw [MulAut.conjNormal_apply]; show x * x ^ 2 * x⁻¹ = x ^ 2
      rw [hzc x, mul_inv_cancel_right]
    rcases eq_one_or_eq_of_commute_of_class_preserving (MulAut.conjNormal x : MulAut C) hα2 hconj
      hrat hσ1 hσ hfix (c := ⟨c, hc⟩) (Subtype.ext (hzc c)) with e | e
    · exact Or.inl (congrArg Subtype.val e)
    · exact Or.inr (congrArg Subtype.val e)
  have hcx : Commute c₀ x := by
    rcases hall c₀ hc₀C with e | e
    · rw [e]
      exact Commute.one_left x
    · rw [e]
      exact (Commute.refl x).pow_left 2
  have hyx : Commute (x ^ i * c₀) x := ((Commute.refl x).pow_left i).mul_left hcx; apply hxf
  have h1 := h.sx; rw [hs] at h1
  have h2 : (x ^ i * c₀) * (f * x) = (x ^ i * c₀) * (x * f) := by
    calc (x ^ i * c₀) * (f * x) = x ^ i * c₀ * f * x := by simp only [mul_assoc]
      _ = x * (x ^ i * c₀ * f) := h1
      _ = x * (x ^ i * c₀) * f := by simp only [mul_assoc]
      _ = (x ^ i * c₀) * x * f := by rw [hyx.eq]
      _ = (x ^ i * c₀) * (x * f) := by simp only [mul_assoc]
  exact (mul_left_cancel h2).symm
end Ending

-- ===== M4ThreeD12 =====

section Kinds12
variable {G : Type} [Group G] {x s f j u : G} {L : Subgroup G}

theorem EndCfg.pow_eq_of_commute (h : EndCfg G x s f j u L) {k : ℕ}
  (hk' : x ^ k * f = f * x ^ k) : x ^ k = 1 ∨ x ^ k = x ^ 2 := by
 have hxf : x * f ≠ f * x := fun e => by
  have h1 := h.tq.xf; rw [e, mul_inv_cancel_right] at h1
  exact h.sq_ne (mul_right_cancel (b := f) (by rw [one_mul]; exact h1.symm))
 obtain ⟨r, hr, hk⟩ : ∃ r < 4, x ^ k = x ^ r :=
  ⟨k % 4, Nat.mod_lt _ (by norm_num), pow_eq_pow_mod k h.pow4⟩
 rw [hk] at hk' ⊢
 interval_cases r
 ·exact Or.inl (pow_zero x)
 ·rw [pow_one] at hk'
  exact absurd hk' hxf
 ·exact Or.inr rfl
 ·exfalso
  rw [pow_succ x 2] at hk'
  exact hxf (mul_left_cancel (a := x ^ 2) (by
   rw [<- mul_assoc, hk', <- mul_assoc, h.zc f, mul_assoc]))
theorem EndCfg.exists_pow_mul_of_commute (hE : EndCfg G x s f j u L) {c₀ : G}
  (hc₀ : c₀ = s ∨ c₀ = x * s) {c : G} (hc : c * x = x * c) :
  ∃ k : ℕ, c = x ^ k ∨ c = x ^ k * c₀ := by
 obtain ⟨i, -, h | h⟩ := hE.cent c hc
 ·exact ⟨i, Or.inl h⟩
 ·rcases hc₀ with rfl | rfl
  ·exact ⟨i, Or.inr h⟩
  ·have h4 : x ^ 3 * x = 1 := by
    rw [<- pow_succ]; exact hE.pow4
   exact ⟨i + 3, Or.inr (by rw [h, pow_add, mul_assoc, <- mul_assoc (x ^ 3), h4, one_mul])⟩
theorem EndCfg.eq_of_commute_x (hE : EndCfg G x s f j u L) {c₀ : G} (hc₀ : c₀ = s ∨ c₀ = x * s)
  (hc₀f : c₀ * f = f * c₀) {c : G} (hcx : c * x = x * c) (hcf : c * f = f * c) :
  c = 1 ∨ c = x ^ 2 ∨ c = c₀ ∨ c = x ^ 2 * c₀ := by
 obtain ⟨k, h | h⟩ := hE.exists_pow_mul_of_commute hc₀ hcx
 ·rcases hE.pow_eq_of_commute (k := k) (by rw [<- h]; exact hcf) with e | e
  ·exact Or.inl (h.trans e)
  ·exact Or.inr (Or.inl (h.trans e))
 ·have hk : x ^ k * f = f * x ^ k := by
   have e : x ^ k = c * c₀⁻¹ := by rw [h, mul_inv_cancel_right]
   rw [e]; exact ((show Commute c f from hcf).mul_left (show Commute c₀ f from hc₀f).inv_left).eq
  rcases hE.pow_eq_of_commute hk with e | e
  ·exact Or.inr (Or.inr (Or.inl (by rw [h, e, one_mul])))
  ·exact Or.inr (Or.inr (Or.inr (by rw [h, e])))
theorem EndCfg.false_of_conj_x (hE : EndCfg G x s f j u L) {c₀ : G} (hc₀ : c₀ = s ∨ c₀ = x * s)
  (hc₀f : c₀ * f = f * c₀) (hc₀j : c₀ * j = j * c₀) {c : G} (hcf : c * f = f * c)
  (hcj : c * j = j * c) (hx : x * c * x⁻¹ = c * x ^ 2) : False := by
 have hzz := hE.zC.zz
 have h1 : f * c * x = x * (f * c) := by
  have e : x ^ 2 * f * (c * x ^ 2) = f * c := by
   rw [<- mul_assoc, mul_assoc (x ^ 2), <- hE.zc (f * c), mul_assoc, hzz, mul_one]
  calc f * c * x = x ^ 2 * f * (c * x ^ 2) * x := by rw [e]
   _ = x * f * x⁻¹ * (x * c * x⁻¹) * x := by rw [hE.tq.xf, hx]
   _ = x * (f * c) := by group
 have hfin : ∀ (k : ℕ) (d : G), d * f = f * d -> d * j = j * d -> f * c = x ^ k * d -> False := by
  intro k d hdf hdj h
  have hk : x ^ k * f = f * x ^ k := by
   have e : x ^ k = f * c * d⁻¹ := by rw [h, mul_inv_cancel_right]
   rw [e]
   exact (((Commute.refl f).mul_left (show Commute c f from hcf)).mul_left
    (show Commute d f from hdf).inv_left).eq
  have hfj : Commute (x ^ k * d * c⁻¹) j :=
   (((show Commute (x ^ k) j from by
    rcases hE.pow_eq_of_commute hk with e | e
    ·rw [e]
     exact Commute.one_left j
    ·rw [e]
     exact (hE.zc j).symm).mul_left (show Commute d j from hdj)).mul_left
    (show Commute c j from hcj).inv_left)
  rw [<- h, mul_inv_cancel_right] at hfj; exact hE.tq.not_comm hE.zC hfj.eq.symm
 obtain ⟨k, h | h⟩ := hE.exists_pow_mul_of_commute hc₀ h1
 ·exact hfin k 1 (by rw [one_mul, mul_one]) (by rw [one_mul, mul_one]) (by rw [h, mul_one])
 ·exact hfin k c₀ hc₀f hc₀j h
theorem EndCfg.commute_x_of_mem_two_subgroup [Finite G] (hE : EndCfg G x s f j u L)
  (hLn : ∀ g : G, ∀ l ∈ L, g * l * g⁻¹ ∈ L) {c₀ : G} (hc₀ : c₀ = s ∨ c₀ = x * s)
  (hc₀f : c₀ * f = f * c₀) (hc₀j : c₀ * j = j * c₀) {P : Subgroup G} (hP : IsPGroup 2 P)
  (hxP : x ∈ P) {c : G} (hcP : c ∈ P) (hcf : c * f = f * c) (hcj : c * j = j * c) :
  c * x = x * c := by
 have hzz := hE.zC.zz; have hzc := hE.zc
 have hc₀x : c₀ * x = x * c₀ := by
  rcases hc₀ with rfl | rfl
  ·exact hE.sx
  ·rw [mul_assoc, hE.sx]
 obtain ⟨Z, hZ⟩ := exists_subgroup_one_pair hzz
 obtain ⟨S, hS⟩ : ∃ S : Subgroup G, ∀ g : G, g ∈ S ↔ g ∈ P ∧ g * f = f * g ∧ g * j = j * g :=
  ⟨P ⊓ (Subgroup.centralizer {f} ⊓ Subgroup.centralizer {j}), fun g => by
   rw [Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]⟩
 obtain ⟨B, hB⟩ : ∃ B : Subgroup G, ∀ g : G, g ∈ B ↔ g ∈ S ∧ g * x = x * g :=
  ⟨S ⊓ Subgroup.centralizer {x}, fun g => by
   rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]⟩
 have hconj : ∀ g d : G, d * f = f * d -> d * j = j * d →
   g * d * g⁻¹ * f = f * (g * d * g⁻¹) ∧ g * d * g⁻¹ * j = j * (g * d * g⁻¹) := by
  intro g d hdf hdj
  have key : ∀ l ∈ L, g * d * g⁻¹ * l = l * (g * d * g⁻¹) := fun l hl => by
   have h1 := hE.tq.commute_of_commute hdf hdj (hLn g⁻¹ l hl); rw [inv_inv] at h1
   calc g * d * g⁻¹ * l = g * (d * (g⁻¹ * l * g)) * g⁻¹ := by group
    _ = g * (g⁻¹ * l * g * d) * g⁻¹ := by rw [h1]
    _ = l * (g * d * g⁻¹) := by group
  exact ⟨key f hE.tq.f_mem, key j hE.tq.j_mem⟩
 have hSP : ∀ g ∈ P, ∀ n ∈ S, g * n * g⁻¹ ∈ S := fun g hg n hn => by
  obtain ⟨h1, h2, h3⟩ := (hS n).mp hn
  exact (hS _).mpr ⟨P.mul_mem (P.mul_mem hg h1) (P.inv_mem hg), hconj g n h2 h3⟩
 have hSleP : S ≤ P := fun g hg => ((hS g).mp hg).1
 have hzS : x ^ 2 ∈ S := (hS _).mpr ⟨P.pow_mem hxP 2, (hzc f).symm, (hzc j).symm⟩
 have hZS : Z ≤ S := fun g hg => by
  rcases (hZ g).mp hg with rfl | rfl
  ·exact S.one_mem
  ·exact hzS
 have hZP : ∀ g ∈ P, ∀ m ∈ Z, g * m * g⁻¹ ∈ Z := fun g _ m hm => by
  rcases (hZ m).mp hm with rfl | rfl
  ·rw [mul_one, mul_inv_cancel]
   exact Z.one_mem
  ·rw [hzc g, mul_inv_cancel_right]
   exact (hZ _).mpr (Or.inr rfl)
 have hF0 : ∀ d : G, d * f = f * d -> d * j = j * d -> x * d * x⁻¹ ≠ d * x ^ 2 :=
  fun d h1 h2 h3 => hE.false_of_conj_x hc₀ hc₀f hc₀j h1 h2 h3
 have hZconj : ∀ g d : G, g * (x ^ 2 * d) * g⁻¹ * (x ^ 2 * d)⁻¹ = g * d * g⁻¹ * d⁻¹ := by
  intro g d
  calc g * (x ^ 2 * d) * g⁻¹ * (x ^ 2 * d)⁻¹
    = g * x ^ 2 * g⁻¹ * (g * d * g⁻¹ * d⁻¹) * (x ^ 2)⁻¹ := by group
   _ = g * d * g⁻¹ * d⁻¹ := by
    rw [hzc g, mul_inv_cancel_right, <- hzc (g * d * g⁻¹ * d⁻¹), mul_inv_cancel_right]
 by_cases hSZ : S ≤ Z
 ·rcases (hZ c).mp (hSZ ((hS c).mpr ⟨hcP, hcf, hcj⟩)) with rfl | rfl
  ·rw [one_mul, mul_one]
  ·exact (hzc x).symm
 obtain ⟨e₁, he₁S, he₁Z, he₁⟩ :=
  exists_mem_not_mem_conj_mul_inv_mem hP (lt_of_le_not_ge hZS hSZ) hSleP hZP hSP
 obtain ⟨-, he₁f, he₁j⟩ := (hS e₁).mp he₁S
 have he₁x : e₁ * x = x * e₁ := by
  rcases (hZ _).mp (he₁ x hxP) with h | h
  ·exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)).symm
  ·exact absurd (by rw [hzc e₁]; exact mul_inv_eq_iff_eq_mul.mp h) (hF0 e₁ he₁f he₁j)
 have hc₀S : c₀ ∈ S ∧ ∀ g ∈ P, g * c₀ * g⁻¹ * c₀⁻¹ ∈ Z := by
  rcases hE.eq_of_commute_x hc₀ hc₀f he₁x he₁f with h | h | h | h
  ·exact absurd ((hZ _).mpr (Or.inl h)) he₁Z
  ·exact absurd ((hZ _).mpr (Or.inr h)) he₁Z
  ·rw [<- h]
   exact ⟨he₁S, he₁⟩
  ·have e : c₀ = x ^ 2 * e₁ := by rw [h, <- mul_assoc, hzz, one_mul]
   rw [e]; exact ⟨S.mul_mem hzS he₁S, fun g hg => by rw [hZconj]; exact he₁ g hg⟩
 have hBcases : ∀ d ∈ B, d = 1 ∨ d = x ^ 2 ∨ d = c₀ ∨ d = x ^ 2 * c₀ := fun d hd =>
  hE.eq_of_commute_x hc₀ hc₀f ((hB d).mp hd).2 ((hS d).mp ((hB d).mp hd).1).2.1
 have hBZ : ∀ g ∈ P, ∀ m ∈ B, g * m * g⁻¹ * m⁻¹ ∈ Z := by
  intro g hg m hm; rcases hBcases m hm with rfl | rfl | rfl | rfl
  ·rw [mul_one, mul_inv_cancel, inv_one, mul_one]
   exact Z.one_mem
  ·rw [hzc g, mul_inv_cancel_right, mul_inv_cancel]
   exact Z.one_mem
  ·exact hc₀S.2 g hg
  ·rw [hZconj]
   exact hc₀S.2 g hg
 have hBP : ∀ g ∈ P, ∀ m ∈ B, g * m * g⁻¹ ∈ B := fun g hg m hm => by
  have e : g * m * g⁻¹ = g * m * g⁻¹ * m⁻¹ * m := (inv_mul_cancel_right _ _).symm; rw [e]
  refine B.mul_mem ((hB _).mpr ⟨hZS (hBZ g hg m hm), ?_⟩) hm
  rcases (hZ _).mp (hBZ g hg m hm) with h | h
  ·rw [h, one_mul, mul_one]
  ·rw [h]
   exact (hzc x).symm
 by_cases hSB : S ≤ B
 ·exact ((hB c).mp (hSB ((hS c).mpr ⟨hcP, hcf, hcj⟩))).2
 exfalso
 obtain ⟨e, heS, heB, he⟩ := exists_mem_not_mem_conj_mul_inv_mem hP
  (lt_of_le_not_ge (fun g hg => ((hB g).mp hg).1) hSB) hSleP hBP hSP
 obtain ⟨heP, hef, hej⟩ := (hS e).mp heS
 obtain ⟨b, hbB, hb⟩ : ∃ b ∈ B, x * e * x⁻¹ = b * e :=
  ⟨_, he x hxP, (inv_mul_cancel_right _ _).symm⟩
 have hbx : b * x = x * b := ((hB b).mp hbB).2; have hbe := hBZ e heP b hbB
 have hfin : (b = c₀ ∨ b = x ^ 2 * c₀) -> False := by
  intro hbc; rcases hc₀ with rfl | rfl
  ·have hbb : b * b = 1 := by
    rcases hbc with rfl | rfl
    ·exact hE.ss
    ·rw [mul_assoc, <- mul_assoc c₀, hzc c₀, mul_assoc (x ^ 2) c₀, hE.ss, mul_one, hzz]
   rcases (hZ _).mp hbe with h | h
   ·have hcomm : e * b = b * e := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)
    rcases hbc with rfl | rfl
    ·exact hE.olem e hcomm (by rw [hb, hcomm])
    ·exact hE.olem' e hcomm (by rw [hb, hcomm])
   ·have h2 : e * b * e⁻¹ = x ^ 2 * b := mul_inv_eq_iff_eq_mul.mp h
    refine hF0 (e * e) ((show Commute e f from hef).mul_left hef).eq
     ((show Commute e j from hej).mul_left hej).eq ?_
    calc x * (e * e) * x⁻¹ = x * e * x⁻¹ * (x * e * x⁻¹) := by group
     _ = b * (e * b * e⁻¹) * e * e := by
      rw [hb]; group
     _ = e * e * x ^ 2 := by
      rw [h2, <- mul_assoc, hzc b, mul_assoc (x ^ 2) b, hbb, mul_one, mul_assoc,
       <- hzc (e * e)]
  ·have hbb : b * b = x ^ 2 := by
    have h0 : x * s * (x * s) = x ^ 2 := by
     rw [mul_assoc, <- mul_assoc s, hE.sx, mul_assoc, hE.ss, mul_one, pow_two]
    rcases hbc with rfl | rfl
    ·exact h0
    ·rw [mul_assoc, <- mul_assoc (x * s), hzc (x * s), mul_assoc (x ^ 2) (x * s), h0,
      <- mul_assoc, hzz, one_mul]
   have h1 : x * (x * e * x⁻¹) * x⁻¹ = x ^ 2 * e := by
    rw [hb]
    calc x * (b * e) * x⁻¹ = x * b * x⁻¹ * (x * e * x⁻¹) := by group
     _ = x ^ 2 * e := by rw [<- hbx, mul_inv_cancel_right, hb, <- mul_assoc, hbb]
   have h2 : x * (x * e * x⁻¹) * x⁻¹ = e := by
    calc x * (x * e * x⁻¹) * x⁻¹ = x ^ 2 * e * (x ^ 2)⁻¹ := by
          rw [pow_two]; group
     _ = e := by rw [<- hzc e, mul_inv_cancel_right]
   exact hE.sq_ne (mul_right_cancel (b := e) (by rw [one_mul, <- h1, h2]))
 rcases hBcases b hbB with rfl | rfl | rfl | rfl
 ·rw [one_mul] at hb
  exact heB ((hB e).mpr ⟨heS, (mul_inv_eq_iff_eq_mul.mp hb).symm⟩)
 ·exact hF0 e hef hej (by rw [hb, hzc e])
 ·exact hfin (Or.inl rfl)
 ·exact hfin (Or.inr rfl)
theorem EndCfg.conj_mem (hE : EndCfg G x s f j u L) (g : G) {l : G} (hl : l ∈ L) :
  g * l * g⁻¹ ∈ L := by
 have t := hE.tq; have hzL : x ^ 2 ∈ L := t.ff ▸ L.mul_mem t.f_mem t.f_mem
 have hfjL : f * j ∈ L := L.mul_mem t.f_mem t.j_mem
 have hmul : ∀ a b : G, (∀ l ∈ L, a * l * a⁻¹ ∈ L) -> (∀ l ∈ L, b * l * b⁻¹ ∈ L) →
   ∀ l ∈ L, a * b * l * (a * b)⁻¹ ∈ L := fun a b ha hb l hl => by
  have e : a * b * l * (a * b)⁻¹ = a * (b * l * b⁻¹) * a⁻¹ := by group
  rw [e]; exact ha _ (hb l hl)
 have hpow : ∀ (a : G) (n : ℕ), (∀ l ∈ L, a * l * a⁻¹ ∈ L) -> ∀ l ∈ L, a ^ n * l * (a ^ n)⁻¹ ∈ L := by
  intro a n ha
  induction n with
  | zero =>
   intro l hl; rwa [pow_zero, one_mul, inv_one, mul_one]
  | succ n ih =>
   rw [pow_succ]; exact hmul _ _ ih ha
 have hu : ∀ l ∈ L, u * l * u⁻¹ ∈ L := fun l hl =>
  t.conj_mem (t.uf ▸ t.j_mem) (t.uj ▸ hfjL) hl
 have hx : ∀ l ∈ L, x * l * x⁻¹ ∈ L := fun l hl =>
  t.conj_mem (t.xf ▸ L.mul_mem hzL t.f_mem)
   (t.xj.elim (fun e => e ▸ hfjL) (fun e => e ▸ L.mul_mem hzL hfjL)) hl
 obtain ⟨i, e, w, c, -, -, hw, hcf, hcj, rfl⟩ := hE.cover g
 refine hmul _ c (hmul _ w (hmul _ _ (hpow u i hu) (hpow x e hx)) (fun l hl => ?_))
  (fun l hl => ?_) l hl
 ·exact L.mul_mem (L.mul_mem hw hl) (L.inv_mem hw)
 ·rw [t.commute_of_commute hcf hcj hl, mul_inv_cancel_right]
  exact hl
theorem EndCfg.commute_x_of_commute [Finite G] (hE : EndCfg G x s f j u L) {c₀ : G}
  (hc₀ : c₀ = s ∨ c₀ = x * s) (hc₀f : c₀ * f = f * c₀) (hc₀j : c₀ * j = j * c₀) {c : G}
  (hcf : c * f = f * c) (hcj : c * j = j * c) : c * x = x * c := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨C, hC⟩ : ∃ C : Subgroup G, ∀ g : G, g ∈ C ↔ g * f = f * g ∧ g * j = j * g :=
  ⟨Subgroup.centralizer {f} ⊓ Subgroup.centralizer {j}, fun g => by
   rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]⟩
 have hCn : C.Normal := ⟨fun d hd g => by
  obtain ⟨hdf, hdj⟩ := (hC d).mp hd
  have key : ∀ l ∈ L, g * d * g⁻¹ * l = l * (g * d * g⁻¹) := fun l hl => by
   have h1 := hE.tq.commute_of_commute hdf hdj (hE.conj_mem g⁻¹ hl); rw [inv_inv] at h1
   calc g * d * g⁻¹ * l = g * (d * (g⁻¹ * l * g)) * g⁻¹ := by group
    _ = g * (g⁻¹ * l * g * d) * g⁻¹ := by rw [h1]
    _ = l * (g * d * g⁻¹) := by group
  exact (hC _).mpr ⟨key f hE.tq.f_mem, key j hE.tq.j_mem⟩⟩
 have hC2 : IsPGroup 2 C := fun d => by
  obtain ⟨k, hk⟩ := hE.two d ((hC _).mp d.2).1 ((hC _).mp d.2).2; exact ⟨k, Subtype.ext hk⟩
 have hx2 : IsPGroup 2 (Subgroup.zpowers x) := IsPGroup.of_card_dvd_pow (n := 2) (by
  rw [Nat.card_zpowers]
  exact orderOf_dvd_of_pow_eq_one hE.pow4)
 exact hE.commute_x_of_mem_two_subgroup (fun g l hl => hE.conj_mem g hl) hc₀ hc₀f hc₀j
  (hx2.to_sup_of_normal_right hC2) (Subgroup.mem_sup_left (Subgroup.mem_zpowers x))
  (Subgroup.mem_sup_right ((hC c).mpr ⟨hcf, hcj⟩)) hcf hcj
theorem EndCfg.central (hE : EndCfg G x s f j u L) {d : G} (hdf : d * f = f * d)
  (hdj : d * j = j * d) (hdx : d * x = x * d)
  (hdC : ∀ c : G, c * f = f * c -> c * j = j * c -> d * c = c * d) (g : G) : d * g = g * d := by
 obtain ⟨i, e, w, c, -, -, hw, hcf, hcj, rfl⟩ := hE.cover g
 have h1 : Commute d u := (hE.cu d hdf hdj).symm
 exact (((h1.pow_right i).mul_right ((show Commute d x from hdx).pow_right e)).mul_right
  (hE.tq.commute_of_commute hdf hdj hw)).mul_right (hdC c hcf hcj)
theorem EndCfg.false_of_kind_two [Finite G] (h : EndCfg G x s f j u L)
  (hf : x * s * f = f * (x * s)) (hj : x * s * j = j * (x * s)) : False := by
 have hzz := h.zC.zz; have hc₀x : x * s * x = x * (x * s) := by rw [mul_assoc, h.sx]
 have h0 : x * s * (x * s) = x ^ 2 := by
  rw [mul_assoc, <- mul_assoc s, h.sx, mul_assoc, h.ss, mul_one, pow_two]
 have hcen := h.central hf hj hc₀x (fun c hcf hcj => by
  rcases h.eq_of_commute_x (Or.inr rfl) hf (h.commute_x_of_commute (Or.inr rfl) hf hj hcf hcj)
   hcf with e | e | e | e
  ·rw [e, one_mul, mul_one]
  ·rw [e]
   exact h.zc _
  ·rw [e]
  ·rw [e, <- mul_assoc, h.zc (x * s), mul_assoc])
 obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_inv_of_rational h.rat (x * s))
 rw [<- hcen g, mul_inv_cancel_right] at hg
 exact h.sq_ne (h0.symm.trans (mul_eq_one_iff_eq_inv.mpr hg))
theorem card_centralizer_mul_totient_dvd_card_of_rational {Q : Type*} [Group Q] [Finite Q]
  (hr : (∀ (r₉ : Q) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) (g : Q) :
  Nat.card (Subgroup.centralizer ({g} : Set Q)) * (orderOf g).totient ∣ Nat.card Q := by
 have hi : (Subgroup.zpowers g).normalizerMonoidHom.ker.index = (orderOf g).totient := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr
   (normalizer_zpowers_surjective_of_rational hr g), Subgroup.card_top, IsCyclic.card_mulAut,
   Nat.card_zpowers]
 have hCN : Subgroup.centralizer ((Subgroup.zpowers g : Subgroup Q) : Set Q) ≤
   Subgroup.normalizer ((Subgroup.zpowers g : Subgroup Q) : Set Q) :=
  Subgroup.centralizer_le_normalizer _
 have hcard : Nat.card (Subgroup.zpowers g).normalizerMonoidHom.ker =
   Nat.card (Subgroup.centralizer ({g} : Set Q)) := by
  rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCN).toEquiv]
  congr 2; ext c; rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_singleton_iff]
  refine ⟨fun hc => (hc g (Subgroup.mem_zpowers g)).symm, fun hc d hd => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hd
  exact ((show Commute c g from hc).zpow_right k).eq.symm
 have h1 := (Subgroup.zpowers g).normalizerMonoidHom.ker.card_mul_index; rw [hcard, hi] at h1
 rw [h1]; exact Subgroup.card_subgroup_dvd_card _
theorem EndCfg.false_of_kind_one [Finite G] (h : EndCfg G x s f j u L) (hf : s * f = f * s)
  (hj : s * j = j * s) : False := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 have t := h.tq; have hzz := h.zC.zz
 have hs1 : s ≠ 1 := fun e => h.olem 1 (by rw [one_mul, mul_one]) (by
  rw [mul_one, mul_inv_cancel, one_mul, e])
 have hsz : s ≠ x ^ 2 := fun e => h.olem' 1 (by rw [one_mul, mul_one]) (by
  rw [mul_one, mul_inv_cancel, one_mul, e, hzz])
 have hCc : ∀ c : G, c * f = f * c -> c * j = j * c →
   c = 1 ∨ c = x ^ 2 ∨ c = s ∨ c = x ^ 2 * s := fun c hcf hcj =>
  h.eq_of_commute_x (Or.inl rfl) hf (h.commute_x_of_commute (Or.inl rfl) hf hj hcf hcj) hcf
 have hcen := h.central hf hj h.sx (fun c hcf hcj => by
  rcases hCc c hcf hcj with e | e | e | e
  ·rw [e, one_mul, mul_one]
  ·rw [e]
   exact h.zc _
  ·rw [e]
  ·rw [e, <- mul_assoc, h.zc s, mul_assoc])
 have hLc : ∀ w ∈ L, ∃ p q r : ℕ, p < 2 ∧ q < 2 ∧ r < 2 ∧ w = f ^ p * j ^ q * (x ^ 2) ^ r := by
  intro w hw; rcases t.cases h.zC hw with e | e | e | e | e | e | e | e
  ·exact ⟨0, 0, 0, by norm_num, by norm_num, by norm_num, by rw [e]; group⟩
  ·exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by rw [e]; group⟩
  ·exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by rw [e]; group⟩
  ·exact ⟨1, 0, 1, by norm_num, by norm_num, by norm_num, by
    rw [e, pow_zero, mul_one, pow_one, pow_one, h.zc f]⟩
  ·exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by rw [e]; group⟩
  ·exact ⟨1, 1, 0, by norm_num, by norm_num, by norm_num, by rw [e]; group⟩
  ·exact ⟨0, 1, 1, by norm_num, by norm_num, by norm_num, by
    rw [e, pow_zero, one_mul, pow_one, pow_one, h.zc j]⟩
  ·exact ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by
    rw [e, pow_one, pow_one, pow_one, h.zc (f * j)]⟩
 have hcard : Nat.card G ≤ 96 := by
  have hsurj : Function.Surjective (fun a : Fin 3 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 =>
    u ^ (a.1 : ℕ) * x ^ (a.2.1 : ℕ) * (f ^ (a.2.2.1 : ℕ) * j ^ (a.2.2.2.1 : ℕ)) *
     ((x ^ 2) ^ (a.2.2.2.2.1 : ℕ) * s ^ (a.2.2.2.2.2 : ℕ))) := by
   intro g; obtain ⟨i, e, w, c, hi, he, hw, hcf, hcj, rfl⟩ := h.cover g
   obtain ⟨p, q, r, hp, hq, hr, rfl⟩ := hLc w hw
   obtain ⟨r', t', hr', ht', hc⟩ : ∃ r' t' : ℕ, r' < 2 ∧ t' < 2 ∧
     (x ^ 2) ^ r * c = (x ^ 2) ^ r' * s ^ t' := by
    have hr2 : r = 0 ∨ r = 1 := by omega
    rcases hCc c hcf hcj with e | e | e | e <;> rcases hr2 with rfl | rfl
    ·exact ⟨0, 0, by norm_num, by norm_num, by rw [e]; group⟩
    ·exact ⟨1, 0, by norm_num, by norm_num, by rw [e]; group⟩
    ·exact ⟨1, 0, by norm_num, by norm_num, by rw [e]; group⟩
    ·exact ⟨0, 0, by norm_num, by norm_num, by rw [e, pow_one, hzz]; group⟩
    ·exact ⟨0, 1, by norm_num, by norm_num, by rw [e]; group⟩
    ·exact ⟨1, 1, by norm_num, by norm_num, by rw [e]; group⟩
    ·exact ⟨1, 1, by norm_num, by norm_num, by rw [e]; group⟩
    ·exact ⟨0, 1, by norm_num, by norm_num, by
      rw [e, pow_one, <- mul_assoc, hzz, pow_zero, pow_one]⟩
   refine ⟨(⟨i, hi⟩, ⟨e, he⟩, ⟨p, hp⟩, ⟨q, hq⟩, ⟨r', hr'⟩, ⟨t', ht'⟩), ?_⟩
   change u ^ i * x ^ e * (f ^ p * j ^ q) * ((x ^ 2) ^ r' * s ^ t') =
    u ^ i * x ^ e * (f ^ p * j ^ q * (x ^ 2) ^ r) * c
   rw [<- hc]; simp only [mul_assoc]
  have h1 := Nat.card_le_card_of_surjective _ hsurj; simpa [Nat.card_eq_fintype_card] using h1
 have hin : f * j * x ^ 2 * j = f := by
  rw [mul_assoc (f * j), <- h.zc j, <- mul_assoc, mul_assoc f j j, t.jj, mul_assoc, hzz, mul_one]
 have h2 : x * j * (x * j) = f ∨ x * j * (x * j) = x ^ 2 * f := by
  have e : x * j * (x * j) = x * j * x⁻¹ * x ^ 2 * j := by
   rw [pow_two]; group
  rcases t.xj with h1 | h1
  ·exact Or.inl (by rw [e, h1, hin])
  ·exact Or.inr (by rw [e, h1, mul_assoc (x ^ 2) (f * j), mul_assoc (x ^ 2), hin])
 have h4 : (x * j) ^ 4 = x ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two (x * j), pow_two (x * j * (x * j))]
  rcases h2 with e | e <;> rw [e]
  ·exact t.ff
  ·rw [mul_assoc, <- mul_assoc f, h.zc f, mul_assoc (x ^ 2) f f, t.ff, <- mul_assoc, hzz, one_mul]
 have ho : orderOf (x * j) = 8 := orderOf_eq_prime_pow (p := 2) (n := 2)
  (by
   change ¬ (x * j) ^ 4 = 1; rw [h4]
   exact h.sq_ne)
  (by
   change (x * j) ^ (4 * 2) = 1
   rw [pow_mul, h4, pow_two, hzz])
 have hsn : s ∉ Subgroup.zpowers (x * j) := by
  intro hmem
  obtain ⟨k, hk8, hk⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [ho]; norm_num) hmem
  rw [ho] at hk8
  have hd : 8 ∣ k + k := by
   rw [<- ho]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_add, hk, h.ss])
  interval_cases k
  ·exact hs1 (by rw [<- hk, pow_zero])
  ·omega
  ·omega
  ·omega
  ·exact hsz (by rw [<- hk, h4])
  ·omega
  ·omega
  ·omega
 have hsN : (Subgroup.zpowers s).Normal := ⟨fun n hn g => by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  rw [((show Commute g s from (hcen g).symm).zpow_right k).eq, mul_inv_cancel_right]
  exact hn⟩
 have hD2 : IsPGroup 2 (Subgroup.zpowers (x * j) ⊔ Subgroup.zpowers s : Subgroup G) :=
  (IsPGroup.of_card_dvd_pow (n := 3) (by rw [Nat.card_zpowers, ho]; norm_num)).to_sup_of_normal_right
   (IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h.ss)))
 have h16 : 16 ∣ Nat.card (Subgroup.centralizer ({x * j} : Set G)) := by
  obtain ⟨n, hn⟩ := hD2.exists_card_eq
  have hle : Subgroup.zpowers (x * j) ⊔ Subgroup.zpowers s ≤ Subgroup.centralizer {x * j} :=
   sup_le (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
    (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr (hcen _)))
  have hn4 : 4 ≤ n := by
   by_contra hlt
   have h8 : Nat.card (Subgroup.zpowers (x * j) ⊔ Subgroup.zpowers s : Subgroup G) ≤
     Nat.card (Subgroup.zpowers (x * j)) := by
    rw [hn, Nat.card_zpowers, ho]
    exact (Nat.pow_le_pow_right (by norm_num) (show n ≤ 3 by omega)).trans (by norm_num)
   have heq := Subgroup.eq_of_le_of_card_ge (le_sup_left : Subgroup.zpowers (x * j) ≤
    Subgroup.zpowers (x * j) ⊔ Subgroup.zpowers s) h8
   exact hsn (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers s))
  exact ((pow_dvd_pow 2 hn4).trans (dvd_of_eq hn.symm)).trans (Subgroup.card_dvd_of_le hle)
 have h64 : 64 ∣ Nat.card G := by
  have h1 := card_centralizer_mul_totient_dvd_card_of_rational h.rat (x * j)
  rw [ho, show Nat.totient 8 = 4 by decide] at h1
  exact (Nat.mul_dvd_mul_right h16 4).trans h1
 have h3 : 3 ∣ Nat.card G := by
  have hu1 : u ≠ 1 := fun e => t.not_comm h.zC (by
   have h1 := t.uf; rw [e, one_mul, inv_one, mul_one] at h1
   rw [h1])
  rw [<- orderOf_eq_prime t.hu hu1]; exact orderOf_dvd_natCard u
 have h192 := Nat.le_of_dvd Nat.card_pos
  (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 64) h3 h64)
 omega
end Kinds12

-- ===== M4ThreeD3 =====

section Common
theorem exists_two_pow_three_pow_of_primes {H : Type*} [Group H] [Finite H]
  (hp : ∀ p : ℕ, p.Prime -> p ∣ Nat.card H -> p = 2 ∨ p = 3) (c : H) :
  ∃ a b : ℕ, (c ^ 2 ^ a) ^ 3 ^ b = 1 := by
 obtain ⟨a, m, hm, ho⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos c).ne'
 have hm0 : m ≠ 0 := fun e => by
  rw [e] at hm; exact (by decide : ¬ Odd 0) hm
 have h3 := Nat.eq_prime_pow_of_unique_prime_dvd hm0 (p := 3) (fun {d} hd hdm =>
  (hp d hd ((hdm.trans (Dvd.intro_left _ ho.symm)).trans (orderOf_dvd_natCard c))).resolve_left
   (fun e => by
    subst e
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hdm)))
 refine ⟨a, m.primeFactorsList.length, ?_⟩; rw [<- h3, <- pow_mul, <- ho, pow_orderOf_eq_one]
theorem conj_mul_eq_of_pow_three {H : Type*} [Group H] {y a g t : H}
  (ht : t = y⁻¹ * (g⁻¹ * a * g)) (ht3 : t ^ 3 = 1) (hsq : g⁻¹ * (a * a) * g = y * y) :
  (g * t)⁻¹ * a * (g * t) = y := by
 have h1 : g⁻¹ * a * g = y * t := by
  rw [ht]; group
 have h2 : y * t * (y * t) = y * y := by
  rw [<- h1, <- hsq]; group
 have h3 : t * y * t = y := mul_left_cancel (a := y) (by
  rw [<- h2]
  group)
 calc (g * t)⁻¹ * a * (g * t) = t⁻¹ * (g⁻¹ * a * g) * t := by group
  _ = t⁻¹ * (y * t) * t := by rw [h1]
  _ = t⁻¹ * (t * y * t * t) * t := by rw [h3]
  _ = y * t ^ 3 := by
   rw [pow_succ, pow_two]; group
  _ = y := by rw [ht3, mul_one]
theorem exists_conj_eq_mul_of_map {H G : Type*} [Group H] [Group G] (π : H →* G)
  (hker : ∀ a : H, π a = 1 -> a ^ 3 = 1) {x s : H} (hzc : ∀ a : H, a * x ^ 2 = x ^ 2 * a)
  (hss : s * s = 1) (hsx : s * x = x * s) {o : H} (h1 : π o * π s = π s * π o)
  (h2 : π x * π o * (π x)⁻¹ = π o * π s) :
  ∃ o₂ : H, o₂ * s = s * o₂ ∧ x * o₂ * x⁻¹ = o₂ * s := by
 have hsxπ : π s * π x = π x * π s := by rw [<- map_mul, hsx, map_mul]
 obtain ⟨t₁, ht₁⟩ : ∃ t₁ : H, t₁ = (x * s)⁻¹ * (o⁻¹ * x * o) := ⟨_, rfl⟩
 have hπt₁ : π t₁ = 1 := by
  have e : π x * π o = π o * π s * π x := by
   rw [<- h2]; group
  rw [ht₁]; simp only [map_mul, map_inv]; rw [mul_assoc (π o)⁻¹, e, <- hsxπ]; group
 have hsq1 : o⁻¹ * (x * x) * o = x * s * (x * s) := by
  have e1 : x * s * (x * s) = x * x := by
   rw [mul_assoc, <- mul_assoc s, hsx, mul_assoc x s s, hss, mul_one]
  rw [e1, <- pow_two, hzc o⁻¹, inv_mul_cancel_right]
 obtain ⟨o₁, ho₁⟩ : ∃ o₁ : H, o₁ = o * t₁ := ⟨_, rfl⟩
 have key1 : o₁⁻¹ * x * o₁ = x * s := by
  rw [ho₁]; exact conj_mul_eq_of_pow_three ht₁ (hker _ hπt₁) hsq1
 have hπo₁ : π o₁ = π o := by rw [ho₁, map_mul, hπt₁, mul_one]
 obtain ⟨t₂, ht₂⟩ : ∃ t₂ : H, t₂ = s⁻¹ * (o₁⁻¹ * s * o₁) := ⟨_, rfl⟩
 have hπt₂ : π t₂ = 1 := by
  rw [ht₂]; simp only [map_mul, map_inv]; rw [hπo₁, mul_assoc (π o)⁻¹, <- h1]; group
 obtain ⟨o₂, ho₂⟩ : ∃ o₂ : H, o₂ = o₁ * t₂ := ⟨_, rfl⟩
 have key2 : o₂⁻¹ * s * o₂ = s := by
  rw [ho₂]
  exact conj_mul_eq_of_pow_three ht₂ (hker _ hπt₂) (by
   rw [hss]
   group)
 have c1 : Commute s⁻¹ (x * s) :=
  ((show Commute s x from hsx).mul_right (Commute.refl s)).inv_left
 have c2 : Commute (o₁⁻¹ * s * o₁) (x * s) := by
  have e : (o₁⁻¹ * s * o₁) * (o₁⁻¹ * x * o₁) = (o₁⁻¹ * x * o₁) * (o₁⁻¹ * s * o₁) := by
   calc (o₁⁻¹ * s * o₁) * (o₁⁻¹ * x * o₁) = o₁⁻¹ * (s * x) * o₁ := by group
    _ = o₁⁻¹ * (x * s) * o₁ := by rw [hsx]
    _ = (o₁⁻¹ * x * o₁) * (o₁⁻¹ * s * o₁) := by group
  rw [key1] at e; exact e
 have c3 : Commute t₂ (x * s) := by
  rw [ht₂]; exact c1.mul_left c2
 have key3 : o₂⁻¹ * x * o₂ = x * s := by
  calc o₂⁻¹ * x * o₂ = t₂⁻¹ * (o₁⁻¹ * x * o₁) * t₂ := by
        rw [ho₂]; group
   _ = t₂⁻¹ * (x * s) * t₂ := by rw [key1]
   _ = x * s := by rw [mul_assoc, <- c3.eq, inv_mul_cancel_left]
 refine ⟨o₂, ?_, ?_⟩
 ·calc o₂ * s = o₂ * (o₂⁻¹ * s * o₂) := by rw [key2]
   _ = s * o₂ := by group
 ·calc x * o₂ * x⁻¹ = o₂ * (o₂⁻¹ * x * o₂) * x⁻¹ := by group
   _ = o₂ * (x * s) * x⁻¹ := by rw [key3]
   _ = o₂ * (s * x) * x⁻¹ := by rw [hsx]
   _ = o₂ * s := by group
variable {H : Type} [Group H] {x s : H}

theorem TQ.exists_cover (hZ : ZC x) {L : Subgroup H} {f j u₀ : H} (t : TQ x L f j u₀)
  (hLn : ∀ g : H, ∀ l ∈ L, g * l * g⁻¹ ∈ L) (g : H) :
  ∃ (i e : ℕ) (w c : H), i < 3 ∧ e < 2 ∧ w ∈ L ∧ c * f = f * c ∧ c * j = j * c ∧
   g = u₀ ^ i * x ^ e * w * c := by
 have hzc := hZ.zc; have hzz := hZ.zz
 have hsix : ∀ l ∈ L, l * l = x ^ 2 -> (l = f ∨ l = x ^ 2 * f) ∨ (l = j ∨ l = x ^ 2 * j) ∨
   (l = f * j ∨ l = x ^ 2 * (f * j)) := by
  intro l hl hsq; rcases t.cases hZ hl with e | e | e | e | e | e | e | e
  ·exfalso
   rw [e, one_mul] at hsq; exact hZ.ne hsq.symm
  ·exact Or.inl (Or.inl e)
  ·exfalso
   rw [e, hzz] at hsq; exact hZ.ne hsq.symm
  ·exact Or.inl (Or.inr e)
  ·exact Or.inr (Or.inl (Or.inl e))
  ·exact Or.inr (Or.inr (Or.inl e))
  ·exact Or.inr (Or.inl (Or.inr e))
  ·exact Or.inr (Or.inr (Or.inr e))
 have hconjsq : ∀ g l : H, l * l = x ^ 2 -> (g * l * g⁻¹) * (g * l * g⁻¹) = x ^ 2 :=
  fun g l h => by
   calc (g * l * g⁻¹) * (g * l * g⁻¹) = g * (l * l) * g⁻¹ := by group
    _ = x ^ 2 := by rw [h, hzc g, mul_inv_cancel_right]
 have hA : ∀ v g m : H, (g * m * g⁻¹ = v * m * v⁻¹ ∨ g * m * g⁻¹ = x ^ 2 * (v * m * v⁻¹)) →
   ((v⁻¹ * g) * m * (v⁻¹ * g)⁻¹ = m ∨ (v⁻¹ * g) * m * (v⁻¹ * g)⁻¹ = x ^ 2 * m) := by
  intro v g m h; have e : (v⁻¹ * g) * m * (v⁻¹ * g)⁻¹ = v⁻¹ * (g * m * g⁻¹) * v := by group
  rw [e]; rcases h with h | h
  ·left
   rw [h]; group
  ·right
   rw [h, <- mul_assoc, hzc v⁻¹]; group
 have hstepA : ∃ i < 3, (((u₀ ^ i)⁻¹ * g) * f * ((u₀ ^ i)⁻¹ * g)⁻¹ = f ∨
   ((u₀ ^ i)⁻¹ * g) * f * ((u₀ ^ i)⁻¹ * g)⁻¹ = x ^ 2 * f) := by
  rcases hsix _ (hLn g f t.f_mem) (hconjsq g f t.ff) with h | h | h
  ·refine ⟨0, by norm_num, hA _ g f ?_⟩
   rw [pow_zero, one_mul, inv_one, mul_one]; exact h
  ·refine ⟨1, by norm_num, hA _ g f ?_⟩
   rw [pow_one, t.uf]; exact h
  ·refine ⟨2, by norm_num, hA _ g f ?_⟩
   have e : u₀ ^ 2 * f * (u₀ ^ 2)⁻¹ = f * j := by
    calc u₀ ^ 2 * f * (u₀ ^ 2)⁻¹ = u₀ * (u₀ * f * u₀⁻¹) * u₀⁻¹ := by
          rw [pow_two]; group
     _ = f * j := by rw [t.uf, t.uj]
   rw [e]; exact h
 obtain ⟨i, hi, hg₁⟩ := hstepA; obtain ⟨g₁, hg₁def⟩ : ∃ g₁ : H, g₁ = (u₀ ^ i)⁻¹ * g := ⟨_, rfl⟩
 rw [<- hg₁def] at hg₁
 have hcf : ∀ a : H, (a = f ∨ a = x ^ 2 * f) -> Commute a f := by
  rintro a (rfl | rfl)
  ·exact Commute.refl a
  ·exact (show Commute (x ^ 2) f from (hzc f).symm).mul_left (Commute.refl f)
 have hstepB : ∃ e < 2, (((x ^ e)⁻¹ * g₁) * f * ((x ^ e)⁻¹ * g₁)⁻¹ = f ∨
   ((x ^ e)⁻¹ * g₁) * f * ((x ^ e)⁻¹ * g₁)⁻¹ = x ^ 2 * f) ∧
   (((x ^ e)⁻¹ * g₁) * j * ((x ^ e)⁻¹ * g₁)⁻¹ = j ∨
    ((x ^ e)⁻¹ * g₁) * j * ((x ^ e)⁻¹ * g₁)⁻¹ = x ^ 2 * j) := by
  rcases hsix _ (hLn g₁ j t.j_mem) (hconjsq g₁ j t.jj) with h | h | h
  ·exfalso
   have h1 : Commute (g₁ * j * g₁⁻¹) f := hcf _ h
   have h2 : Commute (g₁ * j * g₁⁻¹) (g₁ * f * g₁⁻¹) := by
    rcases hg₁ with h' | h'
    ·rw [h']
     exact h1
    ·rw [h']
     exact (show Commute (g₁ * j * g₁⁻¹) (x ^ 2) from hzc _).mul_right h1
   apply t.not_comm hZ
   have h3 : g₁ * (j * f) * g₁⁻¹ = g₁ * (f * j) * g₁⁻¹ := by
    calc g₁ * (j * f) * g₁⁻¹ = (g₁ * j * g₁⁻¹) * (g₁ * f * g₁⁻¹) := by group
     _ = (g₁ * f * g₁⁻¹) * (g₁ * j * g₁⁻¹) := h2.eq
     _ = g₁ * (f * j) * g₁⁻¹ := by group
   exact mul_left_cancel (mul_right_cancel h3)
  ·refine ⟨0, by norm_num, ?_⟩
   rw [pow_zero, inv_one, one_mul]; exact ⟨hg₁, h⟩
  ·refine ⟨1, by norm_num, ?_⟩
   rw [pow_one]; refine ⟨hA x g₁ f ?_, hA x g₁ j ?_⟩
   ·rw [t.xf]
    rcases hg₁ with h' | h'
    ·right
     rw [h', <- mul_assoc, hzz, one_mul]
    ·left
     exact h'
   ·rcases t.xj with h' | h'
    ·rw [h']
     exact h
    ·rw [h']
     rcases h with h | h
     ·right
      rw [h, <- mul_assoc, hzz, one_mul]
     ·left
      exact h
 obtain ⟨e, he, hdf, hdj⟩ := hstepB; obtain ⟨w, hw, hcf, hcj⟩ := t.exists_inner hZ hdf hdj
 refine ⟨i, e, w, w⁻¹ * ((x ^ e)⁻¹ * g₁), hi, he, hw, hcf, hcj, ?_⟩; rw [hg₁def]; group
theorem M4G.exists_three_subgroup [Finite H] [Group.IsSolvable H] (hG : M4G H x s)
    {L : Subgroup H} {f j u₀ : H} (t : TQ x L f j u₀) (hLO : L ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
    (hLn : ∀ g : H, ∀ l ∈ L, g * l * g⁻¹ ∈ L)
    (hQC : ∀ c ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), (∀ l ∈ L, c * l = l * c) →
      c ∈ Subgroup.centralizer {u : H | u ^ 3 = 1})
    (hOL : ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), ∀ l ∈ L, o * l * o⁻¹ = l ∨ o * l * o⁻¹ = x ^ 2 * l) :
    ∃ T : Subgroup H, T.Normal ∧ ∀ g : H, g ∈ T ↔ g * f = f * g ∧ g * j = j * g ∧ g ^ 3 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have hO2 := normalPCore_isPGroup (G := H) 2
  have hzO : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := hLO (t.ff ▸ L.mul_mem t.f_mem t.f_mem)
  obtain ⟨-, -, hE3, -⟩ := hG.gcfg.three_elements hzO hG.xO
  have hcO : ∀ a : H, a * f = f * a -> a * j = j * a -> a ^ 3 = 1 →
      ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), a * o = o * a := by
    intro a haf haj ha3 o ho
    obtain ⟨w, hw, hwf, hwj⟩ := t.exists_inner hG.zC (hOL o ho f t.f_mem) (hOL o ho j t.j_mem)
    have hwO : w⁻¹ * o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
      ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).mul_mem (((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).inv_mem (hLO hw)) ho
    have h1 := hQC _ hwO (fun l hl => t.commute_of_commute hwf hwj hl)
    have h2 : a * (w⁻¹ * o) = (w⁻¹ * o) * a := Subgroup.mem_centralizer_iff.mp h1 a ha3
    have h3 : a * w = w * a := t.commute_of_commute haf haj hw
    calc a * o = a * w * (w⁻¹ * o) := by group
      _ = w * (a * (w⁻¹ * o)) := by rw [h3, mul_assoc]
      _ = w * (w⁻¹ * o * a) := by rw [h2]
      _ = o * a := by group
  have hcomm : ∀ a b : H, (a * f = f * a ∧ a * j = j * a ∧ a ^ 3 = 1) →
      (b * f = f * b ∧ b * j = j * b ∧ b ^ 3 = 1) -> a * b = b * a := by
    rintro a b ⟨haf, haj, ha3⟩ ⟨-, -, hb3⟩; have hb3' : b⁻¹ ^ 3 = 1 := by rw [inv_pow, hb3, inv_one]
    have hc := hE3 b⁻¹ a hb3' ha3; rw [inv_inv] at hc
    have h1 : a * b * a⁻¹ = b * (b⁻¹ * a * b * a⁻¹) := by group
    obtain ⟨k, hk⟩ := hO2 ⟨_, hc⟩
    have hk' : (b⁻¹ * a * b * a⁻¹) ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
    have hc1 := eq_one_of_conj_eq_mul_of_pow_three ha3 h1 (hcO a haf haj ha3 _ hc) hk'
    calc a * b = b * (b⁻¹ * a * b * a⁻¹) * a := by group
      _ = b * a := by rw [hc1, mul_one]
  refine ⟨{ carrier := {g : H | g * f = f * g ∧ g * j = j * g ∧ g ^ 3 = 1}
            mul_mem' := ?_
            one_mem' := ⟨by rw [one_mul, mul_one], by rw [one_mul, mul_one], one_pow 3⟩
            inv_mem' := ?_ }, ⟨?_⟩, fun g => Iff.rfl⟩
  · rintro a b ⟨haf, haj, ha3⟩ ⟨hbf, hbj, hb3⟩
    exact ⟨((show Commute a f from haf).mul_left hbf).eq,
      ((show Commute a j from haj).mul_left hbj).eq, by
        rw [(show Commute a b from hcomm a b ⟨haf, haj, ha3⟩ ⟨hbf, hbj, hb3⟩).mul_pow, ha3, hb3,
          one_mul]⟩
  · rintro a ⟨haf, haj, ha3⟩
    exact ⟨(show Commute a f from haf).inv_left.eq, (show Commute a j from haj).inv_left.eq, by
      rw [inv_pow, ha3, inv_one]⟩
  · rintro n ⟨hnf, hnj, hn3⟩ g
    have key : ∀ l ∈ L, g * n * g⁻¹ * l = l * (g * n * g⁻¹) := fun l hl => by
      have h1 := t.commute_of_commute hnf hnj (hLn g⁻¹ l hl); rw [inv_inv] at h1
      calc g * n * g⁻¹ * l = g * (n * (g⁻¹ * l * g)) * g⁻¹ := by group
        _ = g * (g⁻¹ * l * g * n) * g⁻¹ := by rw [h1]
        _ = l * (g * n * g⁻¹) := by group
    exact ⟨key f t.f_mem, key j t.j_mem, by rw [conj_pow, hn3, mul_one, mul_inv_cancel]⟩
theorem M4G.exists_endCfg' {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {x s : H}
  (hG : M4G H x s) :
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (x' s' f j u : G) (L : Subgroup G),
   EndCfg G x' s' f j u L := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨L, f, j, u₀, t, hLO, hLn, hQC, hOL⟩ := hG.exists_normal_quaternion
 obtain ⟨T, hTn, hT⟩ := hG.exists_three_subgroup t hLO hLn hQC hOL; have := hTn
 have hO2 := normalPCore_isPGroup (G := H) 2; have hOn := normalPCore_normal (G := H) 2
 have hzO : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := hLO (t.ff ▸ L.mul_mem t.f_mem t.f_mem)
 obtain ⟨hE1, -, hE3, -⟩ := hG.gcfg.three_elements hzO hG.xO
 have hT3 : ∀ a ∈ T, a ^ 3 = 1 := fun a ha => ((hT a).mp ha).2.2
 obtain ⟨π, hπs, hπ⟩ : ∃ π : H →* H ⧸ T, Function.Surjective π ∧ ∀ g : H, π g = 1 ↔ g ∈ T :=
  ⟨QuotientGroup.mk' T, QuotientGroup.mk'_surjective T, fun g => QuotientGroup.eq_one_iff g⟩
 obtain ⟨ρ, hρ⟩ : ∃ ρ : H →* H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), ∀ g : H, ρ g = 1 ↔ g ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
  ⟨QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)), fun g => QuotientGroup.eq_one_iff g⟩
 have hker : ∀ a : H, π a = 1 -> a ^ 3 = 1 := fun a ha => hT3 a ((hπ a).mp ha)
 obtain ⟨C, hC⟩ : ∃ C : Subgroup H, ∀ g : H, g ∈ C ↔ g * f = f * g ∧ g * j = j * g :=
  ⟨Subgroup.centralizer {f} ⊓ Subgroup.centralizer {j}, fun g => by
   rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]⟩
 have hCn : ∀ c ∈ C, ∀ g : H, g * c * g⁻¹ ∈ C := by
  intro c hc g; obtain ⟨hcf, hcj⟩ := (hC c).mp hc
  have key : ∀ l ∈ L, g * c * g⁻¹ * l = l * (g * c * g⁻¹) := fun l hl => by
   have h1 := t.commute_of_commute hcf hcj (hLn g⁻¹ l hl); rw [inv_inv] at h1
   calc g * c * g⁻¹ * l = g * (c * (g⁻¹ * l * g)) * g⁻¹ := by group
    _ = g * (g⁻¹ * l * g * c) * g⁻¹ := by rw [h1]
    _ = l * (g * c * g⁻¹) := by group
  exact (hC _).mpr ⟨key f t.f_mem, key j t.j_mem⟩
 have hTC : ∀ a ∈ C, a ^ 3 = 1 -> a ∈ T := fun a ha h3 =>
  (hT a).mpr ⟨((hC a).mp ha).1, ((hC a).mp ha).2, h3⟩
 have hTL : ∀ a ∈ L, π a = 1 -> a = 1 := fun a haL ha => by
  obtain ⟨k, hk⟩ := hO2 ⟨a, hLO haL⟩
  exact eq_one_of_pow_two_pow_of_pow_three_pow (m := k) (k := 1)
   (by simpa using congrArg Subtype.val hk) (by
    rw [pow_one]
    exact hker a ha)
 have hlift : ∀ g : H, π g * π f = π f * π g -> π g * π j = π j * π g -> g ∈ C := by
  intro g hf hj
  have key : ∀ l ∈ L, π g * π l = π l * π g -> g * l = l * g := fun l hl h => by
   have h1 : g * l * g⁻¹ * l⁻¹ = 1 := hTL _ (L.mul_mem (hLn g l hl) (L.inv_mem hl)) (by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, h]
    group)
   calc g * l = g * l * g⁻¹ * l⁻¹ * (l * g) := by group
    _ = l * g := by rw [h1, one_mul]
  exact (hC g).mpr ⟨key f t.f_mem hf, key j t.j_mem hj⟩
 have htwo : ∀ c ∈ C, ∃ k : ℕ, π c ^ 2 ^ k = 1 := by
  intro c hc; obtain ⟨a, b, hab⟩ := exists_two_pow_three_pow_of_primes hG.gcfg.primes c
  refine ⟨a, ?_⟩; rw [<- map_pow]; exact (hπ _).mpr (hTC _ (C.pow_mem hc _) (hE1 _ ⟨b, hab⟩))
 have hcu : ∀ c ∈ C, π u₀ * π c = π c * π u₀ := by
  intro c hc; obtain ⟨y, hy⟩ : ∃ y : H, y = c⁻¹ * u₀ * c * u₀⁻¹ := ⟨_, rfl⟩
  have hyC : y ∈ C := by
   have e : y = c⁻¹ * (u₀ * c * u₀⁻¹) := by
    rw [hy]; group
   rw [e]; exact C.mul_mem (C.inv_mem hc) (hCn c hc u₀)
  have hcube1 : (c⁻¹ * u₀ * c) ^ 3 = 1 := by
   calc (c⁻¹ * u₀ * c) ^ 3 = c⁻¹ * u₀ ^ 3 * c := by
         rw [pow_succ, pow_two, pow_succ, pow_two]; group
    _ = 1 := by
     rw [t.hu]; group
  have hcube2 : u₀⁻¹ ^ 3 = 1 := by rw [inv_pow, t.hu, inv_one]
  have hy3O : y ^ 3 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
   have h1 : Commute (ρ (c⁻¹ * u₀ * c)) (ρ u₀⁻¹) :=
    commutatorElement_eq_one_iff_commute.mp (by
     rw [<- map_commutatorElement]
     exact (hρ _).mpr (by
      rw [commutatorElement_def]
      exact hE3 _ _ hcube1 hcube2))
   apply (hρ _).mp
   rw [hy, map_pow, map_mul, h1.mul_pow, <- map_pow, <- map_pow, hcube1, hcube2, map_one,
    one_mul]
  obtain ⟨k, hk⟩ := hO2 ⟨y ^ 3, hy3O⟩
  have hk' : (y ^ 3) ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 ^ k = 3 * m + 1 := ⟨4 ^ k / 3, by
   have h1 := Nat.div_add_mod (4 ^ k) 3
   have h2 : 4 ^ k % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
   omega⟩
  have h4 : (y ^ 3) ^ 4 ^ k = 1 := by
   rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow, pow_mul, hk', one_pow]
  have hyT : y ^ 4 ^ k ∈ T := hTC _ (C.pow_mem hyC _) (by
   rw [<- pow_mul, mul_comm, pow_mul]
   exact h4)
  obtain ⟨d, hd⟩ : ∃ d : H, d = ((y ^ 3) ^ m)⁻¹ := ⟨_, rfl⟩
  have hπd : π y = π d := by
   have h5 := (hπ _).mpr hyT; rw [hm, pow_succ, pow_mul, map_mul] at h5; rw [hd, map_inv]
   exact eq_inv_of_mul_eq_one_right h5
  have hdO : d ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
   rw [hd]
   exact ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).inv_mem (((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).pow_mem hy3O m)
  have hdC : d ∈ C := by
   rw [hd]; exact C.inv_mem (C.pow_mem (C.pow_mem hyC 3) m)
  have hdu : u₀ * d = d * u₀ :=
   Subgroup.mem_centralizer_iff.mp (hQC _ hdO (fun l hl =>
    t.commute_of_commute ((hC _).mp hdC).1 ((hC _).mp hdC).2 hl)) u₀ t.hu
  obtain ⟨k₂, hk₂⟩ := hO2 ⟨d, hdO⟩
  have hk₂' : d ^ 2 ^ k₂ = 1 := by simpa using congrArg Subtype.val hk₂
  have h6 : π u₀ * π c * (π u₀)⁻¹ = π c * π d := by
   rw [<- hπd, hy]; simp only [map_mul, map_inv]; group
  have h7 := eq_one_of_conj_eq_mul_of_pow_three (by rw [<- map_pow, t.hu, map_one]) h6
   (by rw [<- map_mul, hdu, map_mul]) (k := k₂) (by rw [<- map_pow, hk₂', map_one])
  rw [h7, mul_one] at h6
  calc π u₀ * π c = π u₀ * π c * (π u₀)⁻¹ * π u₀ := by group
   _ = π c * π u₀ := by rw [h6]
 have hss' : x ^ 2 * s * (x ^ 2 * s) = 1 := by
  rw [mul_assoc, <- mul_assoc s, hG.zc s, mul_assoc (x ^ 2) s s, hG.ss, mul_one, hG.z_mul_z]
 have hsx' : x ^ 2 * s * x = x * (x ^ 2 * s) :=
  (((Commute.refl x).pow_left 2).mul_left (show Commute s x from hG.sx)).eq
 refine ⟨H ⧸ T, inferInstance, inferInstance, π x, π s, π f, π j, π u₀, L.map π, ?_⟩
 exact
  {rat := isRational_quotient hG.gcfg.rat T
   sq_ne := fun e => by
    rw [<- map_pow] at e; have h1 := hker _ e
    rw [<- pow_mul, show 2 * 3 = 4 + 2 from rfl, pow_add, hG.pow4, one_mul] at h1
    exact hG.sq_ne h1
   pow4 := by rw [<- map_pow, hG.pow4, map_one]
   zc := fun a => by
    obtain ⟨a, rfl⟩ := hπs a; rw [<- map_pow, <- map_mul, hG.zc, map_mul]
   ss := by rw [<- map_mul, hG.ss, map_one]
   sx := by rw [<- map_mul, hG.sx, map_mul]
   cent := fun a ha => by
    obtain ⟨n, rfl⟩ := hπs a; obtain ⟨t₁, ht₁⟩ : ∃ t₁ : H, t₁ = x⁻¹ * (n⁻¹ * x * n) := ⟨_, rfl⟩
    have h1 : π t₁ = 1 := by
     rw [ht₁]; simp only [map_mul, map_inv]; rw [mul_assoc (π n)⁻¹, <- ha]; group
    have h2 : (n * t₁)⁻¹ * x * (n * t₁) = x :=
     conj_mul_eq_of_pow_three ht₁ (hker _ h1) (by
      rw [<- pow_two, hG.zc n⁻¹, inv_mul_cancel_right])
    have h3 : n * t₁ * x = x * (n * t₁) := by
     calc n * t₁ * x = n * t₁ * ((n * t₁)⁻¹ * x * (n * t₁)) := by rw [h2]
      _ = x * (n * t₁) := by group
    have h4 : π n = π (n * t₁) := by rw [map_mul, h1, mul_one]
    obtain ⟨i, hi, e | e⟩ := hG.cent _ h3
    ·exact ⟨i, hi, Or.inl (by rw [h4, e, map_pow])⟩
    ·exact ⟨i, hi, Or.inr (by rw [h4, e, map_mul, map_pow])⟩
   olem := fun o hos hx => by
    obtain ⟨o, rfl⟩ := hπs o
    obtain ⟨o₂, h1, h2⟩ := exists_conj_eq_mul_of_map π hker hG.zc hG.ss hG.sx hos hx
    exact hG.olem o₂ h1 h2
   olem' := fun o hos hx => by
    obtain ⟨o, rfl⟩ := hπs o; rw [<- map_pow, <- map_mul π (x ^ 2) s] at hos hx
    obtain ⟨o₂, h1, h2⟩ := exists_conj_eq_mul_of_map π hker hG.zc hss' hsx' hos hx
    exact hG.olem' o₂ h1 h2
   tq :=
    {hu := by rw [<- map_pow, t.hu, map_one]
     ff := by simpa only [map_mul, map_pow] using congrArg π t.ff
     jj := by simpa only [map_mul, map_pow] using congrArg π t.jj
     jf := by simpa only [map_mul, map_pow] using congrArg π t.jf
     uf := by simpa only [map_mul, map_inv] using congrArg π t.uf
     uj := by simpa only [map_mul, map_inv] using congrArg π t.uj
     xf := by simpa only [map_mul, map_inv, map_pow] using congrArg π t.xf
     xj := t.xj.imp
      (fun e => by simpa only [map_mul, map_inv] using congrArg π e)
      (fun e => by simpa only [map_mul, map_inv, map_pow] using congrArg π e)
     mem := fun l => by
      constructor
      ·intro hl
       obtain ⟨l₀, hl₀, rfl⟩ := Subgroup.mem_map.mp hl
       obtain ⟨n, e | e⟩ := (t.mem l₀).mp hl₀
       ·exact ⟨n, Or.inl (by rw [e, map_pow])⟩
       ·exact ⟨n, Or.inr (by rw [e, map_mul, map_pow])⟩
      ·rintro ⟨n, e | e⟩
       ·rw [e, <- map_pow]
        exact Subgroup.mem_map_of_mem π (L.pow_mem t.f_mem n)
       ·rw [e, <- map_pow, <- map_mul]
        exact Subgroup.mem_map_of_mem π (L.mul_mem (L.pow_mem t.f_mem n) t.j_mem) }
   two := fun c hcf hcj => by
    obtain ⟨c, rfl⟩ := hπs c; exact htwo c (hlift c hcf hcj)
   cu := fun c hcf hcj => by
    obtain ⟨c, rfl⟩ := hπs c; exact hcu c (hlift c hcf hcj)
   cover := fun g => by
    obtain ⟨g, rfl⟩ := hπs g
    obtain ⟨i, e, w, c, hi, he, hw, hcf, hcj, rfl⟩ := t.exists_cover hG.zC hLn g
    exact ⟨i, e, π w, π c, hi, he, Subgroup.mem_map_of_mem π hw,
     by rw [<- map_mul, hcf, map_mul], by rw [<- map_mul, hcj, map_mul],
     by simp only [map_mul, map_pow]⟩ }
end Common

-- ===== M4Base3 =====

section Averaging
variable {H : Type*} [Group H] {V : Type*} [CommGroup V] {act : H →* MulAut V} {x : H}

theorem mul_act_pow_eq_one_of_fpf (hx4 : x ^ 4 = 1) (hfpf : ∀ v : V, act x v = v -> v = 1)
  (v : V) : v * act x v * act (x ^ 2) v * act (x ^ 3) v = 1 := by
 apply hfpf; have e2 : x * x = x ^ 2 := (pow_two x).symm
 have e3 : x * x ^ 2 = x ^ 3 := (pow_succ' x 2).symm
 have e4 : x * x ^ 3 = 1 := by rw [<- pow_succ']; exact hx4
 rw [map_mul, map_mul, map_mul, <- act_mul_apply, <- act_mul_apply, <- act_mul_apply, e2, e3, e4,
  act_one_apply]
 ac_rfl
theorem commute_sq_of_normalizes_abelian [Finite H] (hinj : Function.Injective act)
  (h5 : ∀ v : V, v ^ 5 = 1) (hx4 : x ^ 4 = 1) (hfpf : ∀ v : V, act x v = v -> v = 1)
  (K : Subgroup H) (hKc : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a) (hxK : ∀ k ∈ K, x * k * x⁻¹ ∈ K)
  (h5K : ¬ 5 ∣ Nat.card K) {k₁ : H} (hk₁ : k₁ ∈ K) : x ^ 2 * k₁ = k₁ * x ^ 2 := by
 classical
 let : Fintype K := Fintype.ofFinite K
 have hxxxx : x * x * x * x = 1 := by
  rw [<- hx4]; simp only [pow_succ, pow_zero, one_mul]
 have hx3 : x⁻¹ = x * x * x :=
  inv_eq_of_mul_eq_one_right (by rw [<- hxxxx]; simp only [mul_assoc])
 have hxi2 : x⁻¹ * x⁻¹ = x * x := by
  have e : x * x * (x * x) = 1 := by rw [<- hxxxx]; simp only [mul_assoc]
  rw [<- mul_inv_rev]; exact inv_eq_of_mul_eq_one_right e
 have hxK' : ∀ k ∈ K, x⁻¹ * k * x ∈ K := by
  intro k hk
  have e : x⁻¹ * k * x = x * (x * (x * k * x⁻¹) * x⁻¹) * x⁻¹ := by
   calc x⁻¹ * k * x = x⁻¹ * k * x⁻¹⁻¹ := by rw [inv_inv]
    _ = (x * x * x) * k * (x * x * x)⁻¹ := by rw [<- hx3]
    _ = x * (x * (x * k * x⁻¹) * x⁻¹) * x⁻¹ := by simp only [mul_inv_rev, mul_assoc]
  rw [e]; exact hxK _ (hxK _ (hxK _ hk))
 obtain ⟨F, hF⟩ : ∃ F : H -> V -> V, ∀ g v, F g v = ∏ k : K, act ((k : H) * g * (k : H)⁻¹) v :=
  ⟨fun g v => ∏ k : K, act ((k : H) * g * (k : H)⁻¹) v, fun _ _ => rfl⟩
 have key1 : ∀ v : V, v ^ Nat.card K * F x v * F (x ^ 2) v * F (x ^ 3) v = 1 := by
  intro v
  have h1 : ∏ k : K, (v * act ((k : H) * x * (k : H)⁻¹) v * act ((k : H) * x ^ 2 * (k : H)⁻¹) v *
    act ((k : H) * x ^ 3 * (k : H)⁻¹) v) = 1 := by
   apply Finset.prod_eq_one; intro k _
   have e0 : v = act (k : H) (act (k : H)⁻¹ v) := by
    rw [<- act_mul_apply, mul_inv_cancel, act_one_apply]
   have e : ∀ g : H, act ((k : H) * g * (k : H)⁻¹) v =
     act (k : H) (act g (act (k : H)⁻¹ v)) := fun g => by
    rw [act_mul_apply, act_mul_apply]
   rw [e, e, e]; nth_rewrite 1 [e0]
   rw [<- map_mul, <- map_mul, <- map_mul, mul_act_pow_eq_one_of_fpf hx4 hfpf, map_one]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
   Finset.prod_const, Finset.card_univ, <- Nat.card_eq_fintype_card] at h1
  rw [hF, hF, hF]; exact h1
 have hFdiv : ∀ (g : H) (v w : V), F g w = F g v -> F g (v * w⁻¹) = 1 := by
  intro g v w hvw
  rw [hF] at hvw ⊢
  rw [hF] at hvw
  have e : ∀ k : K, act ((k : H) * g * (k : H)⁻¹) (v * w⁻¹) =
    act ((k : H) * g * (k : H)⁻¹) v * (act ((k : H) * g * (k : H)⁻¹) w)⁻¹ := fun k => by
   rw [map_mul, map_inv]
  rw [Finset.prod_congr rfl (fun k _ => e k), Finset.prod_mul_distrib, Finset.prod_inv_distrib,
   hvw, mul_inv_cancel]
 have key2 : ∀ (g m : H), m ∈ K -> (∀ k ∈ K, g⁻¹ * k * g ∈ K) -> ∀ v : V,
   F g (act (g⁻¹ * m * g * m⁻¹) v) = F g v := by
  intro g m hm hg v; rw [hF, hF]; refine Fintype.prod_equiv (Equiv.mulRight (⟨m, hm⟩ : K)) _ _ ?_
  intro k; rw [<- act_mul_apply]; congr 2
  have hj : g⁻¹ * m * g * m⁻¹ ∈ K := K.mul_mem (hg m hm) (K.inv_mem hm)
  have hc := hKc _ hj _ (K.inv_mem k.2)
  change (k : H) * g * (k : H)⁻¹ * (g⁻¹ * m * g * m⁻¹) = (k : H) * m * g * ((k : H) * m)⁻¹
  calc (k : H) * g * (k : H)⁻¹ * (g⁻¹ * m * g * m⁻¹)
    = (k : H) * g * ((k : H)⁻¹ * (g⁻¹ * m * g * m⁻¹)) := by group
   _ = (k : H) * g * ((g⁻¹ * m * g * m⁻¹) * (k : H)⁻¹) := by rw [hc]
   _ = (k : H) * m * g * ((k : H) * m)⁻¹ := by group
 obtain ⟨a, ha⟩ : ∃ a : H, a = x⁻¹ * k₁ * x := ⟨_, rfl⟩
 obtain ⟨c, hc⟩ : ∃ c : H, c = x * k₁ * x⁻¹ := ⟨_, rfl⟩
 obtain ⟨b, hb⟩ : ∃ b : H, b = x * c * x⁻¹ := ⟨_, rfl⟩; have haK : a ∈ K := ha ▸ hxK' _ hk₁
 have hcK : c ∈ K := hc ▸ hxK _ hk₁; have hbK : b ∈ K := hb ▸ hxK _ hcK
 have hb' : x⁻¹ * a * x = b := by
  rw [ha, hb, hc]
  calc x⁻¹ * (x⁻¹ * k₁ * x) * x = (x⁻¹ * x⁻¹) * k₁ * (x * x) := by simp only [mul_assoc]
   _ = (x * x) * k₁ * (x⁻¹ * x⁻¹) := by rw [hxi2]
   _ = x * (x * k₁ * x⁻¹) * x⁻¹ := by simp only [mul_assoc]
 have hb2 : b = (x ^ 2)⁻¹ * k₁ * x ^ 2 := by
  rw [<- hb', ha, pow_two, mul_inv_rev]; simp only [mul_assoc]
 have hbk : b⁻¹ * k₁ = k₁ * b⁻¹ := hKc _ (K.inv_mem hbK) _ hk₁
 have hfix : ∀ v : V, act (k₁ * b⁻¹) v = v := by
  intro v
  have hinvK : ∀ (i : ℕ), ∀ k ∈ K, (x ^ i)⁻¹ * k * x ^ i ∈ K := by
   intro i
   induction i with
   | zero =>
    intro k hk; rw [pow_zero, inv_one, one_mul, mul_one]; exact hk
   | succ n ih =>
    intro k hk
    have e : (x ^ (n + 1))⁻¹ * k * x ^ (n + 1) = x⁻¹ * ((x ^ n)⁻¹ * k * x ^ n) * x := by
     rw [pow_succ, mul_inv_rev]; simp only [mul_assoc]
    rw [e]; exact hxK' _ (ih k hk)
  have e1 : x⁻¹ * (k₁ * a)⁻¹ * x * (k₁ * a)⁻¹⁻¹ = k₁ * b⁻¹ := by
   have hak : a⁻¹ * k₁ = k₁ * a⁻¹ := hKc _ (K.inv_mem haK) _ hk₁
   calc x⁻¹ * (k₁ * a)⁻¹ * x * (k₁ * a)⁻¹⁻¹
     = (x⁻¹ * a * x)⁻¹ * (x⁻¹ * k₁ * x)⁻¹ * (k₁ * a) := by group
    _ = b⁻¹ * (a⁻¹ * k₁) * a := by rw [hb', <- ha]; group
    _ = b⁻¹ * (k₁ * a⁻¹) * a := by rw [hak]
    _ = b⁻¹ * k₁ := by group
    _ = k₁ * b⁻¹ := hbk
  have e2 : (x ^ 2)⁻¹ * k₁⁻¹ * x ^ 2 * k₁⁻¹⁻¹ = k₁ * b⁻¹ := by
   calc (x ^ 2)⁻¹ * k₁⁻¹ * x ^ 2 * k₁⁻¹⁻¹ = ((x ^ 2)⁻¹ * k₁ * x ^ 2)⁻¹ * k₁ := by group
    _ = b⁻¹ * k₁ := by rw [<- hb2]
    _ = k₁ * b⁻¹ := hbk
  have hx3' : x ^ 3 = x⁻¹ := by
   rw [hx3]; simp only [pow_succ, pow_zero, one_mul]
  have e3 : (x ^ 3)⁻¹ * (k₁ * c)⁻¹ * x ^ 3 * (k₁ * c)⁻¹⁻¹ = k₁ * b⁻¹ := by
   have hck : c⁻¹ * k₁ = k₁ * c⁻¹ := hKc _ (K.inv_mem hcK) _ hk₁; rw [hx3']
   calc x⁻¹⁻¹ * (k₁ * c)⁻¹ * x⁻¹ * (k₁ * c)⁻¹⁻¹
     = (x * c * x⁻¹)⁻¹ * (x * k₁ * x⁻¹)⁻¹ * (k₁ * c) := by group
    _ = b⁻¹ * (c⁻¹ * k₁) * c := by rw [<- hb, <- hc]; group
    _ = b⁻¹ * (k₁ * c⁻¹) * c := by rw [hck]
    _ = b⁻¹ * k₁ := by group
    _ = k₁ * b⁻¹ := hbk
  have f1 : F x (act (k₁ * b⁻¹) v) = F x v := by
   have h := key2 x (k₁ * a)⁻¹ (K.inv_mem (K.mul_mem hk₁ haK)) hxK' v; rwa [e1] at h
  have f2 : F (x ^ 2) (act (k₁ * b⁻¹) v) = F (x ^ 2) v := by
   have h := key2 (x ^ 2) k₁⁻¹ (K.inv_mem hk₁) (hinvK 2) v; rwa [e2] at h
  have f3 : F (x ^ 3) (act (k₁ * b⁻¹) v) = F (x ^ 3) v := by
   have h := key2 (x ^ 3) (k₁ * c)⁻¹ (K.inv_mem (K.mul_mem hk₁ hcK)) (hinvK 3) v; rwa [e3] at h
  have h1 := key1 (v * (act (k₁ * b⁻¹) v)⁻¹)
  rw [hFdiv _ _ _ f1, hFdiv _ _ _ f2, hFdiv _ _ _ f3, mul_one, mul_one, mul_one] at h1
  have hd : orderOf (v * (act (k₁ * b⁻¹) v)⁻¹) ∣ Nat.gcd (Nat.card K) 5 :=
   Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one (h5 _))
  have hcop : Nat.gcd (Nat.card K) 5 = 1 :=
   Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5K)
  rw [hcop] at hd; have h2 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
  exact (mul_inv_eq_one.mp h2).symm
 have hkb : k₁ * b⁻¹ = 1 := by
  apply hinj; apply MulEquiv.ext; intro v; rw [hfix, map_one, MulAut.one_apply]
 have hkb' : k₁ = b := mul_inv_eq_one.mp hkb
 have e : x ^ 2 * k₁ * (x ^ 2)⁻¹ = k₁ := by
  nth_rewrite 2 [hkb']; rw [hb, hc, pow_two, mul_inv_rev]; simp only [mul_assoc]
 exact mul_inv_eq_iff_eq_mul.mp e
end Averaging

section WeightVectors
variable {H : Type*} [Group H] {V : Type*} [CommGroup V]

def fixSub (e : MulAut V) : Subgroup V where
 carrier := {v | e v = v}
 one_mem' := map_one e
 mul_mem' := fun {a b} ha hb => by
  change e (a * b) = a * b; rw [map_mul, show e a = a from ha, show e b = b from hb]
 inv_mem' := fun {a} ha => by
  change e a⁻¹ = a⁻¹; rw [map_inv, show e a = a from ha]
def invSub (e : MulAut V) : Subgroup V where
 carrier := {v | e v = v⁻¹}
 one_mem' := by
  change e 1 = 1⁻¹; rw [map_one, inv_one]
 mul_mem' := fun {a b} ha hb => by
  change e (a * b) = (a * b)⁻¹
  rw [map_mul, show e a = a⁻¹ from ha, show e b = b⁻¹ from hb, mul_inv]
 inv_mem' := fun {a} ha => by
  change e a⁻¹ = a⁻¹⁻¹; rw [map_inv, show e a = a⁻¹ from ha]
theorem exists_weight_vector_gen [Finite V] (act : H →* MulAut V) (m : ℕ)
  (hm : ∀ v : V, v ^ (2 * m) = v) (B : Subgroup H)
  (hBc : ∀ a ∈ B, ∀ b ∈ B, ∀ w : V, act a (act b w) = act b (act a w))
  (hB2 : ∀ b ∈ B, ∀ w : V, act b (act b w) = w) (n : ℕ) :
  ∀ U : Subgroup V, Nat.card U = n -> U ≠ ⊥ -> (∀ b ∈ B, ∀ v ∈ U, act b v ∈ U) →
   ∃ a ∈ U, a ≠ 1 ∧ ∀ b ∈ B, act b a = a ∨ act b a = a⁻¹ := by
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro U hcard hU hinv
  obtain ⟨v, hvU, hv1⟩ : ∃ v ∈ U, v ≠ 1 := by
   obtain ⟨a, ha⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp hU
   exact ⟨a, a.2, fun e => ha (Subtype.ext e)⟩
  by_cases hall : ∀ b ∈ B, (∀ v ∈ U, act b v = v) ∨ (∀ v ∈ U, act b v = v⁻¹)
  ·exact ⟨v, hvU, hv1, fun b hb => (hall b hb).imp (fun h => h v hvU) (fun h => h v hvU)⟩
  ·push Not at hall
   obtain ⟨b, hb, ⟨w₁, hw₁U, hw₁⟩, ⟨w₂, hw₂U, hw₂⟩⟩ := hall
   have hbb : ∀ w : V, act b (act b w) = w := hB2 b hb
   have hcomm : ∀ b' ∈ B, ∀ w : V, act b (act b' w) = act b' (act b w) := fun b' hb' w =>
    hBc b hb b' hb' w
   have hsub : ∀ U' : Subgroup V, U' ≤ U -> U' ≠ U -> U' ≠ ⊥ →
     (∀ b' ∈ B, ∀ w ∈ U', act b' w ∈ U') →
     ∃ a ∈ U, a ≠ 1 ∧ ∀ b ∈ B, act b a = a ∨ act b a = a⁻¹ := by
    intro U' hle hne hbot hinv'
    have hlt : Nat.card U' < n := by
     by_contra hge
     push Not at hge
     exact hne (Subgroup.eq_of_le_of_card_ge hle (hcard ▸ hge))
    obtain ⟨a, haU', ha⟩ := ih _ hlt U' rfl hbot hinv'; exact ⟨a, hle haU', ha⟩
   obtain ⟨p, hp⟩ : ∃ p : V, p = (v * act b v) ^ m := ⟨_, rfl⟩
   obtain ⟨q, hq⟩ : ∃ q : V, q = (v * (act b v)⁻¹) ^ m := ⟨_, rfl⟩
   have hpU : p ∈ U := hp ▸ U.pow_mem (U.mul_mem hvU (hinv b hb v hvU)) m
   have hqU : q ∈ U := hq ▸ U.pow_mem (U.mul_mem hvU (U.inv_mem (hinv b hb v hvU))) m
   have hpf : act b p = p := by rw [hp, map_pow, map_mul, hbb, mul_comm]
   have hqi : act b q = q⁻¹ := by
    rw [hq, map_pow, map_mul, map_inv, hbb, <- inv_pow, mul_inv_rev, inv_inv]
   have hpq : v = p * q := by
    rw [hp, hq, <- mul_pow, mul_mul_mul_comm, mul_inv_cancel, mul_one, <- pow_two, <- pow_mul]
    exact (hm v).symm
   by_cases hp1 : p = 1
   ·have hq1 : q ≠ 1 := fun e => hv1 (by rw [hpq, hp1, e, mul_one])
    refine hsub (U ⊓ invSub (act b)) inf_le_left (fun e => hw₂ ?_) (fun e => hq1 ?_) ?_
    ·have h1 : w₂ ∈ U ⊓ invSub (act b) := by
      rw [e]; exact hw₂U
     exact h1.2
    ·have h1 : q ∈ U ⊓ invSub (act b) := ⟨hqU, hqi⟩
     rw [e] at h1; exact Subgroup.mem_bot.mp h1
    ·intro b' hb' w hw
     refine ⟨hinv b' hb' w hw.1, ?_⟩; change act b (act b' w) = (act b' w)⁻¹
     rw [hcomm b' hb', show act b w = w⁻¹ from hw.2, map_inv]
   ·refine hsub (U ⊓ fixSub (act b)) inf_le_left (fun e => hw₁ ?_) (fun e => hp1 ?_) ?_
    ·have h1 : w₁ ∈ U ⊓ fixSub (act b) := by
      rw [e]; exact hw₁U
     exact h1.2
    ·have h1 : p ∈ U ⊓ fixSub (act b) := ⟨hpU, hpf⟩
     rw [e] at h1; exact Subgroup.mem_bot.mp h1
    ·intro b' hb' w hw
     refine ⟨hinv b' hb' w hw.1, ?_⟩; change act b (act b' w) = act b' w
     rw [hcomm b' hb', show act b w = w from hw.2]
theorem exists_weight_vector [Finite V] (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1)
  (B : Subgroup H) (hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hB2 : ∀ b ∈ B, b * b = 1)
  (U : Subgroup V) (hU : U ≠ ⊥) (hinv : ∀ b ∈ B, ∀ v ∈ U, act b v ∈ U) :
  ∃ a ∈ U, a ≠ 1 ∧ ∀ b ∈ B, act b a = a ∨ act b a = a⁻¹ :=
 exists_weight_vector_gen act 3 (fun v => pow_six_eq_self (h5 v)) B
  (fun a ha b hb w => by rw [<- act_mul_apply, hBc a ha b hb, act_mul_apply])
  (fun b hb w => by rw [<- act_mul_apply, hB2 b hb, act_one_apply]) _ U rfl hU hinv
end WeightVectors

section M4R1
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

theorem ModCfg.not_five_dvd_card_subgroup [Finite H] (hcfg : Cfg.1 H V act x) (K : Subgroup H) :
  ¬ 5 ∣ Nat.card K := by
 intro h; obtain ⟨-, -, hprimes, -⟩ := ModCfg.out hcfg
 rcases hprimes 5 (by norm_num) (h.trans (Subgroup.card_subgroup_dvd_card K)) with e | e <;>
  omega
theorem M4Base.false_of_s_central [Finite H] (h : Cfg.2.1 H V act x s)
  (hirr : ∀ W : Subgroup V, (∀ (g : H) (w : V), w ∈ W -> act g w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (hsc : ∀ g : H, g * s = s * g) : False := by
 have hinj := ModCfg.injective (M4Base.cfg h); have h5 := ModCfg.pow_five (M4Base.cfg h)
 have hsinv : ∀ v : V, act s v = v⁻¹ :=
  act_eq_inv_of_central_involution hinj hirr (M4Base.s_ne_one h) (M4Base.hs2 h) hsc
 by_cases hz : ∀ v : V, act (x ^ 2) v = v⁻¹
 ·apply (M4Base.hsx h)
  have e : s = x ^ 2 := by
   apply hinj; apply MulEquiv.ext; intro v; rw [hsinv, hz]
  rw [e]; exact Subgroup.npow_mem_zpowers x 2
 ·push Not at hz
  obtain ⟨v₁, hv₁⟩ := hz; obtain ⟨v, hv⟩ : ∃ v : V, v = v₁ * act (x ^ 2) v₁ := ⟨_, rfl⟩
  have hv1 : v ≠ 1 := fun e => hv₁ (eq_inv_of_mul_eq_one_right (hv.symm.trans e))
  have hzv : act (x ^ 2) v = v := by
   rw [hv, map_mul, <- act_mul_apply, M4Base.sq_mul_sq h, act_one_apply, mul_comm]
  have hxv : act x v = v⁻¹ := act_eq_inv_of_sq_fixed (fun w hw => M4Base.fpf h hw) hzv
  have hfix : act (x * s) v = v := by rw [act_mul_apply, hsinv, map_inv, hxv, inv_inv]
  obtain ⟨g, hg, hgv⟩ := ModCfg.exists_conj_pow_act_pow (M4Base.cfg h) hfix (k := 1)
   (Nat.coprime_one_left _) (l := 2) (by decide)
  rw [pow_one] at hg
  have hgx : g * x = x * g := by
   have e1 : g * (x * s) = x * s * g := mul_inv_eq_iff_eq_mul.mp hg
   have e2 : g * x * s = x * g * s := by rw [mul_assoc, e1, mul_assoc, <- hsc g, <- mul_assoc]
   exact mul_right_cancel e2
  have hpm : ∀ i : ℕ, act (x ^ i) v = v ∨ act (x ^ i) v = v⁻¹ := by
   intro i
   induction i with
   | zero =>
    left; rw [pow_zero, act_one_apply]
   | succ n ih =>
    rw [pow_succ', act_mul_apply]; rcases ih with e | e
    ·right
     rw [e, hxv]
    ·left
     rw [e, map_inv, hxv, inv_inv]
  have hgpm : act g v = v ∨ act g v = v⁻¹ := by
   obtain ⟨i, -, e | e⟩ := M4Base.mem_centralizer_cases h hgx
   ·rw [e]
    exact hpm i
   ·rw [e, act_mul_apply, hsinv, map_inv]
    rcases hpm i with e' | e'
    ·right
     rw [e']
    ·left
     rw [e', inv_inv]
  rcases hgpm with e | e
  ·exact hv1 (eq_one_of_pow_eq_pow_of_pow_five (h5 v) (m := 2) (n := 1) (by decide)
    (by rw [<- hgv, e, pow_one]))
  ·exact hv1 (eq_one_of_pow_eq_pow_of_pow_five (h5 v) (m := 2) (n := 4) (by decide)
    (by rw [<- hgv, e, inv_eq_pow_four (h5 v)]))
theorem M4Base.act_sq_eq_inv_of_normal_three [Finite H] (h : Cfg.2.1 H V act x s)
  (hirr : ∀ W : Subgroup V, (∀ (g : H) (w : V), w ∈ W -> act g w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (M : Subgroup H) [hMn : M.Normal] (hM1 : M ≠ ⊥) (hMc : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
  (hM3 : ∀ m ∈ M, ∃ k : ℕ, m ^ 3 ^ k = 1) (v : V) : act (x ^ 2) v = v⁻¹ := by
 have hinj := ModCfg.injective (M4Base.cfg h); have h5 := ModCfg.pow_five (M4Base.cfg h)
 have hx4 := M4Base.pow_four h
 have hfpf : ∀ w : V, act x w = w -> w = 1 := fun w hw => M4Base.fpf h hw
 have hzM : ∀ m ∈ M, x ^ 2 * m = m * x ^ 2 := fun m hm =>
  commute_sq_of_normalizes_abelian hinj h5 hx4 hfpf M hMc (fun k hk => hMn.conj_mem k hk x)
   (ModCfg.not_five_dvd_card_subgroup (M4Base.cfg h) M) hm
 have hinvM : ∀ m ∈ M, x * m * x⁻¹ = m⁻¹ := by
  intro m hm; obtain ⟨c, hc⟩ : ∃ c : H, c = m * (x * m * x⁻¹) := ⟨_, rfl⟩
  have hcM : c ∈ M := hc ▸ M.mul_mem hm (hMn.conj_mem m hm x)
  have hcx : c * x = x * c := by
   have e1 : x * (x * m * x⁻¹) * x⁻¹ = m := by
    calc x * (x * m * x⁻¹) * x⁻¹ = x ^ 2 * m * (x ^ 2)⁻¹ := by
          rw [pow_two, mul_inv_rev]; simp only [mul_assoc]
     _ = m := by rw [hzM m hm, mul_inv_cancel_right]
   have e2 : x * c * x⁻¹ = c := by
    calc x * c * x⁻¹ = (x * m * x⁻¹) * (x * (x * m * x⁻¹) * x⁻¹) := by rw [hc]; group
     _ = (x * m * x⁻¹) * m := by rw [e1]
     _ = c := by rw [hc, hMc _ (hMn.conj_mem m hm x) _ hm]
   exact (mul_inv_eq_iff_eq_mul.mp e2).symm
  have hc8 : c ^ 8 = 1 := by
   have h1 := pow_card_eq_one' (G := Subgroup.centralizer ({x} : Set H))
    (x := ⟨c, Subgroup.mem_centralizer_singleton_iff.mpr hcx⟩)
   rw [(M4Base.hc h)] at h1; exact congrArg Subtype.val h1
  obtain ⟨k, hk⟩ := hM3 c hcM
  have hd : orderOf c ∣ Nat.gcd 8 (3 ^ k) :=
   Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hc8) (orderOf_dvd_of_pow_eq_one hk)
  have hcop : Nat.gcd 8 (3 ^ k) = 1 := Nat.Coprime.pow_right k (by decide)
  rw [hcop] at hd; have hc1 : c = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd); rw [hc] at hc1
  exact (eq_inv_of_mul_eq_one_right hc1)
 have key : ∀ w : V, act (x ^ 2) w = w -> ∀ m ∈ M, act m w = w := by
  intro w hw m hm; have hxw : act x w = w⁻¹ := act_eq_inv_of_sq_fixed hfpf hw
  have hzm : act (x ^ 2) (act m w) = act m w := by
   rw [<- act_mul_apply, hzM m hm, act_mul_apply, hw]
  have h1 : act x (act m w) = (act m w)⁻¹ := act_eq_inv_of_sq_fixed hfpf hzm
  have h2 : act x (act m w) = (act m⁻¹ w)⁻¹ := by
   have e : x * m = m⁻¹ * x := by rw [<- hinvM m hm, inv_mul_cancel_right]
   rw [<- act_mul_apply, e, act_mul_apply, hxw, map_inv]
  have h3 : act m w = act m⁻¹ w := inv_injective (h1.symm.trans h2)
  have h4 : act (m * m) w = w := by
   rw [act_mul_apply, h3, <- act_mul_apply, mul_inv_cancel, act_one_apply]
  obtain ⟨k, hk⟩ := hM3 m hm
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 3 ^ k + 1 = j + j := (Odd.pow (by decide : Odd 3)).add_one
  have h5' : (m * m) ^ j = m := by
   rw [<- pow_two, <- pow_mul, two_mul, <- hj, pow_succ, hk, one_mul]
  rw [<- h5']; exact act_pow_eq_self act h4 j
 let W : Subgroup V :=
  {carrier := {w | ∀ m ∈ M, act m w = w}
   one_mem' := fun m _ => map_one (act m)
   mul_mem' := fun {a b} ha hb m hm => by
    rw [map_mul, ha m hm, hb m hm]
   inv_mem' := fun {a} ha m hm => by
    rw [map_inv, ha m hm] }
 have hWinv : ∀ (g : H) (w : V), w ∈ W -> act g w ∈ W := by
  intro g w hw m hm
  have hm' : g⁻¹ * m * g ∈ M := by
   have := hMn.conj_mem m hm g⁻¹; rwa [inv_inv] at this
  have e : m * g = g * (g⁻¹ * m * g) := by group
  rw [<- act_mul_apply, e, act_mul_apply, hw _ hm']
 rcases hirr W hWinv with hW | hW
 ·have hfix : act (x ^ 2) (v * act (x ^ 2) v) = v * act (x ^ 2) v := by
   rw [map_mul, <- act_mul_apply, M4Base.sq_mul_sq h, act_one_apply, mul_comm]
  have hmem : v * act (x ^ 2) v ∈ W := fun m hm => key _ hfix m hm
  rw [hW] at hmem; exact eq_inv_of_mul_eq_one_right (Subgroup.mem_bot.mp hmem)
 ·exfalso
  obtain ⟨m, hm⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp hM1; apply hm; apply Subtype.ext
  apply hinj; apply MulEquiv.ext; intro w; have hw : w ∈ W := hW ▸ Subgroup.mem_top w
  rw [hw _ m.2, Subgroup.coe_one, act_one_apply]
end M4R1

section Twisted
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

theorem act_conj_eq_of_act_eq_sq_of_fixed {c b : H} {w : V} (h5 : w ^ 5 = 1)
  (hc : act c w = w ^ 2) (hb : act b w = w) : act (c * b * c⁻¹) w = w := by
 rw [act_mul_apply, act_mul_apply, act_inv_eq_cube_of_act_eq_sq h5 hc, map_pow, hb, map_pow, hc,
  <- pow_mul]
 exact pow_six_eq_self h5
theorem act_conj_eq_inv_of_act_eq_sq_of_inverted {c b : H} {w : V} (h5 : w ^ 5 = 1)
  (hc : act c w = w ^ 2) (hb : act b w = w⁻¹) : act (c * b * c⁻¹) w = w⁻¹ := by
 rw [act_mul_apply, act_mul_apply, act_inv_eq_cube_of_act_eq_sq h5 hc, map_pow, hb, map_pow,
  map_inv, hc, inv_pow, <- pow_mul]
 exact congrArg Inv.inv (pow_six_eq_self h5)
theorem act_conj_swap (act : H →* MulAut V) (g b : H) (w : V) :
  act b (act g w) = act g (act (g⁻¹ * b * g) w) := by
 rw [<- act_mul_apply, <- act_mul_apply]; congr 2; group
theorem M4Base.involution_centralizer_cases [Finite H] (h : Cfg.2.1 H V act x s) {b : H}
  (hb : b * b = 1) (hbx : b * x = x * b) : b = 1 ∨ b = x ^ 2 ∨ b = s ∨ b = x ^ 2 * s := by
 obtain ⟨i, hi, e | e⟩ := M4Base.mem_centralizer_cases h hbx
 ·rw [e, <- pow_add] at hb
  interval_cases i
  ·left
   rw [e, pow_zero]
  ·exact absurd hb (M4Base.sq_ne_one h)
  ·right
   left; exact e
  ·exact absurd ((M4Base.pow_eq h (show 2 ≡ 3 + 3 [MOD 4] by decide)).trans hb)
    (M4Base.sq_ne_one h)
 ·rw [e, M4Base.pow_mul_s_sq h, <- pow_add] at hb
  interval_cases i
  ·right
   right; left; rw [e, pow_zero, one_mul]
  ·exact absurd hb (M4Base.sq_ne_one h)
  ·right
   right; right; exact e
  ·exact absurd ((M4Base.pow_eq h (show 2 ≡ 3 + 3 [MOD 4] by decide)).trans hb)
    (M4Base.sq_ne_one h)
theorem M4Base.exists_conj_of_normal_abelian [Finite H] [Finite V] (h : Cfg.2.1 H V act x s)
  (B : Subgroup H) [hBn : B.Normal] (hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
  (hB2 : ∀ b ∈ B, b * b = 1) (hzB : x ^ 2 ∈ B) (hsB : s ∈ B) {e : H} (heB : e ∈ B)
  (hne : x * e * x⁻¹ ≠ e) :
  ∃ c t : H, (t = s ∨ t = x ^ 2 * s) ∧ c * x * c⁻¹ = t * x ∧ c * e * c⁻¹ = t * e ∧
   c * (x * e * x⁻¹) * c⁻¹ = t * (x * e * x⁻¹) ∧
   (e * (x * e * x⁻¹) = x ^ 2 ∨ e * (x * e * x⁻¹) = x ^ 2 * t) := by
 have hinj := ModCfg.injective (M4Base.cfg h); have h5 := ModCfg.pow_five (M4Base.cfg h)
 have hx4 := M4Base.pow_four h
 have hfpf : ∀ w : V, act x w = w -> w = 1 := fun w hw => M4Base.fpf h hw
 have hzz := M4Base.sq_mul_sq h; obtain ⟨e', he'⟩ : ∃ e' : H, e' = x * e * x⁻¹ := ⟨_, rfl⟩
 rw [<- he'] at hne ⊢
 have he'B : e' ∈ B := he' ▸ hBn.conj_mem e heB x
 have hzc : ∀ b ∈ B, x ^ 2 * b = b * x ^ 2 := fun b hb => hBc _ hzB b hb
 have hxx : ∀ b ∈ B, x * (x * b * x⁻¹) * x⁻¹ = b := by
  intro b hb
  calc x * (x * b * x⁻¹) * x⁻¹ = x ^ 2 * b * (x ^ 2)⁻¹ := by
        rw [pow_two, mul_inv_rev]; simp only [mul_assoc]
   _ = b := by rw [hzc b hb, mul_inv_cancel_right]
 have hxe' : x * e' * x⁻¹ = e := by
  rw [he']; exact hxx e heB
 have hxie : x⁻¹ * e * x = e' := by
  rw [<- hxe']; group
 have hxie' : x⁻¹ * e' * x = e := by
  rw [he']; group
 have hee : e * e = 1 := hB2 e heB; have he'e' : e' * e' = 1 := hB2 e' he'B
 have hcomm : e * e' = e' * e := hBc e heB e' he'B
 have hconjB : ∀ (g b : H), b ∈ B -> g⁻¹ * b * g ∈ B := by
  intro g b hb; have := hBn.conj_mem b hb g⁻¹; rwa [inv_inv] at this
 obtain ⟨U₁, hU₁⟩ : ∃ U : Subgroup V, U = fixSub (act e) ⊓ invSub (act e') := ⟨_, rfl⟩
 obtain ⟨U₂, hU₂⟩ : ∃ U : Subgroup V, U = invSub (act e) ⊓ fixSub (act e') := ⟨_, rfl⟩
 have hmem₁ : ∀ w : V, w ∈ U₁ ↔ act e w = w ∧ act e' w = w⁻¹ := fun w => by
  rw [hU₁]; exact Iff.rfl
 have hmem₂ : ∀ w : V, w ∈ U₂ ↔ act e w = w⁻¹ ∧ act e' w = w := fun w => by
  rw [hU₂]; exact Iff.rfl
 have hx12 : ∀ w ∈ U₁, act x w ∈ U₂ := by
  intro w hw; obtain ⟨h1, h2⟩ := (hmem₁ w).mp hw; refine (hmem₂ _).mpr ⟨?_, ?_⟩
  ·rw [act_conj_swap, hxie, h2, map_inv]
  ·rw [act_conj_swap, hxie', h1]
 have hd12 : ∀ w ∈ U₁, w ∈ U₂ -> w = 1 := by
  intro w hw hw'; have h1 := ((hmem₁ w).mp hw).1; have h2 := ((hmem₂ w).mp hw').1
  exact eq_one_of_inv_eq_self_of_pow_five (h5 w) (h2.symm.trans h1)
 have hBU : ∀ b ∈ B, ∀ w ∈ U₁, act b w ∈ U₁ := by
  intro b hb w hw; obtain ⟨h1, h2⟩ := (hmem₁ w).mp hw; refine (hmem₁ _).mpr ⟨?_, ?_⟩
  ·rw [<- act_mul_apply, hBc e heB b hb, act_mul_apply, h1]
  ·rw [<- act_mul_apply, hBc e' he'B b hb, act_mul_apply, h2, map_inv]
 have hzU : ∀ w ∈ U₁, act (x ^ 2) w = w⁻¹ := fun w hw =>
  act_sq_eq_inv_of_blocks hfpf hx4 U₁ U₂ hd12 hx12 (fun u hu => hBU _ hzB u hu) hw
 have hU₁ne : U₁ ≠ ⊥ := by
  intro hbot; apply hne.symm; apply hinj; apply MulEquiv.ext; intro w
  obtain ⟨p₁, p₂, p₃, p₄, ⟨h11, h12⟩, ⟨h21, h22⟩, ⟨h31, h32⟩, ⟨h41, h42⟩, hw⟩ :=
   exists_joint_decomposition act h5 hee he'e' hcomm w
  have hp₂ : p₂ = 1 := by
   have : p₂ ∈ U₁ := (hmem₁ _).mpr ⟨h21, h22⟩; rw [hbot] at this; exact Subgroup.mem_bot.mp this
  have hp₃ : p₃ = 1 := by
   have h1 : act x⁻¹ p₃ ∈ U₁ := by
    refine (hmem₁ _).mpr ⟨?_, ?_⟩
    ·rw [act_conj_swap, inv_inv, <- he', h32]
    ·rw [act_conj_swap, inv_inv, hxe', h31, map_inv]
   rw [hbot] at h1; have h2 : act x⁻¹ p₃ = 1 := Subgroup.mem_bot.mp h1
   have h3 := act_inv_apply_eq h2; rw [inv_inv, map_one] at h3; exact h3.symm
  rw [hw, hp₂, hp₃, mul_one, mul_one, map_mul, map_mul, h11, h12, h41, h42]
 obtain ⟨a, haU, ha1, hwt⟩ := exists_weight_vector act h5 B hBc hB2 U₁ hU₁ne hBU
 obtain ⟨hea, he'a⟩ := (hmem₁ a).mp haU; have hza : act (x ^ 2) a = a⁻¹ := hzU a haU
 obtain ⟨xa, hxa⟩ : ∃ xa : V, xa = act x a := ⟨_, rfl⟩
 have hxa1 : xa ≠ 1 := by
  intro e1; rw [hxa] at e1; have h3 := act_inv_apply_eq e1; rw [map_one] at h3; exact ha1 h3.symm
 obtain ⟨hexa, he'xa⟩ := (hmem₂ xa).mp (hxa ▸ hx12 a haU)
 have hxxa : act x xa = a⁻¹ := by rw [hxa, <- act_mul_apply, <- pow_two, hza]
 have hwt' : ∀ b ∈ B, act b xa = xa ∨ act b xa = xa⁻¹ := by
  intro b hb; rw [hxa, act_conj_swap]; rcases hwt _ (hconjB x b hb) with e1 | e1
  ·left
   rw [e1]
  ·right
   rw [e1, map_inv]
 obtain ⟨τ, hτ⟩ : ∃ τ : H, τ = e' * x := ⟨_, rfl⟩
 have hτa : act τ a = xa := by rw [hτ, act_mul_apply, <- hxa, he'xa]
 have hτxa : act τ xa = a := by rw [hτ, act_mul_apply, hxxa, map_inv, he'a, inv_inv]
 have hτv : act τ (a * xa) = a * xa := by rw [map_mul, hτa, hτxa, mul_comm]
 obtain ⟨c₀, hc₀, hc₀v⟩ := ModCfg.exists_conj_pow_act_pow (M4Base.cfg h) hτv (k := 1)
  (Nat.coprime_one_left _) (l := 2) (by decide)
 rw [pow_one] at hc₀
 obtain ⟨c, hcτ, hca, hcxa⟩ : ∃ c : H, c * τ * c⁻¹ = τ ∧ act c a = a ^ 2 ∧ act c xa = xa ^ 2 := by
  have hpq : act c₀ a * act c₀ xa = a ^ 2 * xa ^ 2 := by rw [<- map_mul, hc₀v, mul_pow]
  have hfa : act e (a ^ 2) = a ^ 2 := by rw [map_pow, hea]
  have hfxa : act e (xa ^ 2) = (xa ^ 2)⁻¹ := by rw [map_pow, hexa, inv_pow]
  have hep : act e (act c₀ a) = act c₀ a ∨ act e (act c₀ a) = (act c₀ a)⁻¹ := by
   rw [act_conj_swap]; rcases hwt _ (hconjB c₀ e heB) with e1 | e1
   ·left
    rw [e1]
   ·right
    rw [e1, map_inv]
  have heq : act e (act c₀ xa) = act c₀ xa ∨ act e (act c₀ xa) = (act c₀ xa)⁻¹ := by
   rw [act_conj_swap]; rcases hwt' _ (hconjB c₀ e heB) with e1 | e1
   ·left
    rw [e1]
   ·right
    rw [e1, map_inv]
  have hsq1 : ∀ u : V, u ^ 2 = 1 -> u = 1 := fun u hu => by
   rw [<- pow_six_eq_self (h5 u), show 6 = 2 * 3 from rfl, pow_mul, hu, one_pow]
  rcases hep with hp | hp <;> rcases heq with hq | hq
  ·exfalso
   have h1 := eq_of_fixed_inverted h5 (act e) (A := act c₀ a * act c₀ xa) (B := 1)
    (by rw [map_mul, hp, hq]) (by rw [map_one, inv_one]) hfa hfxa (by rw [mul_one, hpq])
   exact hxa1 (hsq1 _ h1.2.symm)
  ·have h1 := eq_of_fixed_inverted h5 (act e) hp hq hfa hfxa hpq
   exact ⟨c₀, hc₀, h1.1, h1.2⟩
  ·have h1 := eq_of_fixed_inverted h5 (act e) hq hp hfa hfxa (by rw [mul_comm, hpq])
   refine ⟨c₀ * τ, ?_, ?_, ?_⟩
   ·calc c₀ * τ * τ * (c₀ * τ)⁻¹ = c₀ * τ * c₀⁻¹ := by group
     _ = τ := hc₀
   ·rw [act_mul_apply, hτa, h1.1]
   ·rw [act_mul_apply, hτxa, h1.2]
  ·exfalso
   have h1 := eq_of_fixed_inverted h5 (act e) (A := 1) (B := act c₀ a * act c₀ xa)
    (map_one _) (by rw [map_mul, hp, hq, mul_inv]) hfa hfxa (by rw [one_mul, hpq])
   exact ha1 (hsq1 _ h1.1.symm)
 obtain ⟨e₁, he₁⟩ : ∃ e₁ : H, e₁ = c * e' * c⁻¹ := ⟨_, rfl⟩
 obtain ⟨b₀, hb₀⟩ : ∃ b₀ : H, b₀ = e₁ * e' := ⟨_, rfl⟩
 have he₁B : e₁ ∈ B := he₁ ▸ hBn.conj_mem e' he'B c
 have hb₀B : b₀ ∈ B := hb₀ ▸ B.mul_mem he₁B he'B
 have hcx : c * x * c⁻¹ = b₀ * x := by
  have e1 : x = e' * τ := by rw [hτ, <- mul_assoc, he'e', one_mul]
  calc c * x * c⁻¹ = c * (e' * τ) * c⁻¹ := by rw [<- e1]
   _ = (c * e' * c⁻¹) * (c * τ * c⁻¹) := by group
   _ = e₁ * (e' * x) := by rw [<- he₁, hcτ, hτ]
   _ = b₀ * x := by rw [hb₀, mul_assoc]
 have he₁a : act e₁ a = a⁻¹ := by
  rw [he₁]; exact act_conj_eq_inv_of_act_eq_sq_of_inverted (h5 a) hca he'a
 have he₁xa : act e₁ xa = xa := by
  rw [he₁]; exact act_conj_eq_of_act_eq_sq_of_fixed (h5 xa) hcxa he'xa
 have hb₀a : act b₀ a = a := by rw [hb₀, act_mul_apply, he'a, map_inv, he₁a, inv_inv]
 have hb₀xa : act b₀ xa = xa := by rw [hb₀, act_mul_apply, he'xa, he₁xa]
 have hb₀b₀ : b₀ * b₀ = 1 := hB2 b₀ hb₀B
 obtain ⟨w, hw⟩ : ∃ w : H, w = b₀ * (x * b₀ * x⁻¹) := ⟨_, rfl⟩
 have hxb₀B : x * b₀ * x⁻¹ ∈ B := hBn.conj_mem b₀ hb₀B x
 have hwB : w ∈ B := hw ▸ B.mul_mem hb₀B hxb₀B
 have hcz : c * x ^ 2 * c⁻¹ = w * x ^ 2 := by
  rw [<- conj_pow, hcx, hw, pow_two, pow_two]; simp only [mul_assoc, inv_mul_cancel_left]
 have hwfix : ∀ u : V, act (x ^ 2) u = u -> act w u = u := by
  intro u hu; have hxu : act x u = u⁻¹ := act_eq_inv_of_sq_fixed hfpf hu
  have hxiu : act x⁻¹ u = u⁻¹ := by
   have h1 := act_inv_apply_eq hxu; rw [map_inv] at h1; exact inv_eq_iff_eq_inv.mp h1
  have hzb : act (x ^ 2) (act b₀ u) = act b₀ u := by
   rw [<- act_mul_apply, hzc b₀ hb₀B, act_mul_apply, hu]
  have hxb : act x (act b₀ u) = (act b₀ u)⁻¹ := act_eq_inv_of_sq_fixed hfpf hzb
  rw [hw, act_mul_apply, act_mul_apply, act_mul_apply, hxiu, map_inv, map_inv, hxb, inv_inv,
   <- act_mul_apply, hb₀b₀, act_one_apply]
 have hw1 : w = 1 := by
  obtain ⟨z', hz'⟩ : ∃ z' : H, z' = w * x ^ 2 := ⟨_, rfl⟩; rw [<- hz'] at hcz
  have hz'z' : z' * z' = 1 := by
   rw [hz']
   calc w * x ^ 2 * (w * x ^ 2) = w * (x ^ 2 * w) * x ^ 2 := by simp only [mul_assoc]
    _ = w * (w * x ^ 2) * x ^ 2 := by rw [hzc w hwB]
    _ = (w * w) * (x ^ 2 * x ^ 2) := by simp only [mul_assoc]
    _ = 1 := by rw [hB2 w hwB, hzz, mul_one]
  have hz'z : z' * x ^ 2 = x ^ 2 * z' := by
   rw [hz', mul_assoc, <- mul_assoc (x ^ 2), hzc w hwB, mul_assoc]
  have hle : fixSub (act (x ^ 2)) ≤ fixSub (act z') := by
   intro u hu; change act z' u = u; rw [hz', act_mul_apply, show act (x ^ 2) u = u from hu]
   exact hwfix u hu
  have hcard : Nat.card (fixSub (act z')) ≤ Nat.card (fixSub (act (x ^ 2))) := by
   have hmap : ∀ u : fixSub (act z'), act c⁻¹ (u : V) ∈ fixSub (act (x ^ 2)) := by
    intro u; change act (x ^ 2) (act c⁻¹ (u : V)) = act c⁻¹ (u : V)
    rw [act_conj_swap, inv_inv, hcz, show act z' (u : V) = (u : V) from u.2]
   refine Nat.card_le_card_of_injective (fun u => (⟨act c⁻¹ (u : V), hmap u⟩ :
    fixSub (act (x ^ 2)))) ?_
   intro u u' huu; apply Subtype.ext; exact (act c⁻¹).injective (congrArg Subtype.val huu)
  have heqF := Subgroup.eq_of_le_of_card_ge hle hcard
  have hzeq : z' = x ^ 2 := by
   apply hinj; apply MulEquiv.ext; intro v
   obtain ⟨p, q, hp, hq, hpq⟩ := exists_fixed_inverted_decomposition act h5 hzz v
   have h1 : act z' p = p := hle (show p ∈ fixSub (act (x ^ 2)) from hp)
   have h2 : act z' q = q⁻¹ := by
    have h3 : q * act z' q ∈ fixSub (act z') := by
     change act z' (q * act z' q) = q * act z' q
     rw [map_mul, <- act_mul_apply, hz'z', act_one_apply, mul_comm]
    rw [<- heqF] at h3; have h4 : act (x ^ 2) (q * act z' q) = q * act z' q := h3
    have h5' : act (x ^ 2) (q * act z' q) = (q * act z' q)⁻¹ := by
     rw [map_mul, hq, <- act_mul_apply, <- hz'z, act_mul_apply, hq, map_inv, mul_inv]
    exact eq_inv_of_mul_eq_one_right
     (eq_one_of_inv_eq_self_of_pow_five (h5 _) (h5'.symm.trans h4))
   rw [hpq, map_mul, map_mul, h1, h2, hp, hq]
  rw [hz'] at hzeq; exact mul_eq_right.mp hzeq
 have hb₀inv : b₀⁻¹ = b₀ := inv_eq_of_mul_eq_one_left hb₀b₀
 have hb₀x : b₀ * x = x * b₀ := by
  rw [hw1] at hw; have e1 : x * b₀ * x⁻¹ = b₀ := (eq_inv_of_mul_eq_one_right hw.symm).trans hb₀inv
  exact (mul_inv_eq_iff_eq_mul.mp e1).symm
 have hsinv : s⁻¹ = s := M4Base.s_inv h; have hss := M4Base.s_mul_s h
 have hne' : e ≠ e' := fun e1 => hne e1.symm
 have hx2a : ∀ b : H, act b a = a -> b ≠ x ^ 2 := by
  intro b hb e1; rw [e1, hza] at hb; exact ha1 (eq_one_of_inv_eq_self_of_pow_five (h5 a) hb)
 have hnotdouble : ∀ b ∈ B, act b a ≠ a ^ 2 := by
  intro b hb e1; rcases hwt b hb with e2 | e2
  ·exact ha1 (eq_one_of_pow_eq_pow_of_pow_five (h5 a) (m := 2) (n := 1) (by decide)
    (by rw [<- e1, e2, pow_one]))
  ·exact ha1 (eq_one_of_pow_eq_pow_of_pow_five (h5 a) (m := 2) (n := 4) (by decide)
    (by rw [<- e1, e2, inv_eq_pow_four (h5 a)]))
 have hb₀ne1 : b₀ ≠ 1 := by
  intro hb1
  have he₁e' : e₁ = e' := by
   rw [hb1] at hb₀; rw [<- inv_eq_of_mul_eq_one_left hb₀.symm]
   exact inv_eq_of_mul_eq_one_left he'e'
  have hcxc : c * x = x * c := by
   rw [hb1, one_mul] at hcx; exact mul_inv_eq_iff_eq_mul.mp hcx
  have hce' : c * e' * c⁻¹ = e' := he₁.symm.trans he₁e'
  obtain ⟨i, hi, e1 | e1⟩ := M4Base.mem_centralizer_cases h hcxc
  ·have hxi : x ^ i * e' * (x ^ i)⁻¹ = e' := by rw [<- e1]; exact hce'
   interval_cases i
   ·exact hnotdouble c (by rw [e1, pow_zero]; exact B.one_mem) hca
   ·rw [pow_one, hxe'] at hxi
    exact hne' hxi
   ·exact hnotdouble c (by rw [e1]; exact hzB) hca
   ·apply hne'
    have e2 : x ^ 3 * e' * (x ^ 3)⁻¹ = x ^ 2 * (x * e' * x⁻¹) * (x ^ 2)⁻¹ := by
     rw [show x ^ 3 = x ^ 2 * x from pow_succ x 2, mul_inv_rev]
     simp only [mul_assoc]
    rw [e2, hxe', hzc e heB, mul_inv_cancel_right] at hxi; exact hxi
  ·have hxi : x ^ i * e' * (x ^ i)⁻¹ = e' := by
    have e2 : c * e' * c⁻¹ = x ^ i * (s * e' * s⁻¹) * (x ^ i)⁻¹ := by
     rw [e1, mul_inv_rev]; simp only [mul_assoc]
    have e3 := e2.symm.trans hce'; rw [hBc s hsB e' he'B, mul_inv_cancel_right] at e3; exact e3
   interval_cases i
   ·exact hnotdouble c (by rw [e1, pow_zero, one_mul]; exact hsB) hca
   ·rw [pow_one, hxe'] at hxi
    exact hne' hxi
   ·exact hnotdouble c (by rw [e1]; exact B.mul_mem hzB hsB) hca
   ·apply hne'
    have e2 : x ^ 3 * e' * (x ^ 3)⁻¹ = x ^ 2 * (x * e' * x⁻¹) * (x ^ 2)⁻¹ := by
     rw [show x ^ 3 = x ^ 2 * x from pow_succ x 2, mul_inv_rev]
     simp only [mul_assoc]
    rw [e2, hxe', hzc e heB, mul_inv_cancel_right] at hxi; exact hxi
 have hb₀t : b₀ = s ∨ b₀ = x ^ 2 * s := by
  rcases M4Base.involution_centralizer_cases h hb₀b₀ hb₀x with e1 | e1 | e1 | e1
  ·exact absurd e1 hb₀ne1
  ·exact absurd e1 (hx2a b₀ hb₀a)
  ·exact Or.inl e1
  ·exact Or.inr e1
 obtain ⟨d, hd⟩ : ∃ d : H, d = e * e' := ⟨_, rfl⟩; have hdB : d ∈ B := hd ▸ B.mul_mem heB he'B
 have hda : act d a = a⁻¹ := by rw [hd, act_mul_apply, he'a, map_inv, hea]
 have hdd : d * d = 1 := hB2 d hdB
 have hdx : d * x = x * d := by
  have e1 : x * d * x⁻¹ = d := by
   calc x * d * x⁻¹ = (x * e * x⁻¹) * (x * e' * x⁻¹) := by rw [hd]; group
    _ = d := by rw [<- he', hxe', hd, hcomm]
  exact (mul_inv_eq_iff_eq_mul.mp e1).symm
 have hd1 : d ≠ 1 := by
  intro e1; rw [hd] at e1
  exact hne' ((eq_inv_of_mul_eq_one_left e1).trans (inv_eq_of_mul_eq_one_left he'e'))
 have hce₁ : c * e' * c⁻¹ = b₀ * e' := by
  rw [<- he₁, hb₀, mul_assoc, he'e', mul_one]
 have hcd : c * d * c⁻¹ = d := by
  have hττ : τ * τ = d * x ^ 2 := by
   rw [hτ, hd, pow_two]
   calc e' * x * (e' * x) = e' * (x * e' * x⁻¹) * (x * x) := by
         simp only [mul_assoc, inv_mul_cancel_left]
    _ = e * e' * (x * x) := by rw [hxe', hcomm]
  have hcc : c * (τ * τ) * c⁻¹ = τ * τ := by
   calc c * (τ * τ) * c⁻¹ = (c * τ * c⁻¹) * (c * τ * c⁻¹) := by group
    _ = τ * τ := by rw [hcτ]
  have hczz : c * x ^ 2 * c⁻¹ = x ^ 2 := by rw [hcz, hw1, one_mul]
  have e1 : c * (d * x ^ 2) * c⁻¹ = (c * d * c⁻¹) * (c * x ^ 2 * c⁻¹) := by group
  rw [hττ, e1, hczz] at hcc; exact mul_right_cancel hcc
 have hce : c * e * c⁻¹ = b₀ * e := by
  have e1 : e = d * e' := by rw [hd, mul_assoc, he'e', mul_one]
  calc c * e * c⁻¹ = c * (d * e') * c⁻¹ := by rw [<- e1]
   _ = (c * d * c⁻¹) * (c * e' * c⁻¹) := by group
   _ = d * (b₀ * e') := by rw [hcd, hce₁]
   _ = b₀ * (d * e') := by rw [<- mul_assoc, hBc d hdB b₀ hb₀B, mul_assoc]
   _ = b₀ * e := by rw [<- e1]
 have hdcases : d = x ^ 2 ∨ d = x ^ 2 * b₀ := by
  have hdb₀ : d ≠ b₀ := by
   intro e1; rw [e1, hb₀a] at hda; exact ha1 (eq_one_of_inv_eq_self_of_pow_five (h5 a) hda.symm)
  rcases M4Base.involution_centralizer_cases h hdd hdx with e1 | e1 | e1 | e1
  ·exact absurd e1 hd1
  ·exact Or.inl e1
  ·rcases hb₀t with e2 | e2
   ·exact absurd (e1.trans e2.symm) hdb₀
   ·right
    rw [e1, e2, <- mul_assoc, hzz, one_mul]
  ·rcases hb₀t with e2 | e2
   ·right
    rw [e1, e2]
   ·exact absurd (e1.trans e2.symm) hdb₀
 exact ⟨c, b₀, hb₀t, hcx, hce, hce₁, hd ▸ hdcases⟩
end Twisted

section ThreeAlg
theorem three_alg {B : Type*} [CommGroup B] (h2 : ∀ b : B, b * b = 1) (φ ψ : B →* B)
  (hc : ∀ b, φ (ψ b) = ψ (φ b)) (h3 : ∀ b, φ (φ (φ b)) = b) {z t : B} (ht1 : t ≠ 1)
  (hψd : ψ (φ z * φ (φ z)) = t * (φ (φ z) * z))
  (hψte : ψ (t * (φ (φ z) * z)) = t * (z * φ z))
  (hψte' : ψ (t * (z * φ z)) = φ z * φ (φ z))
  (hd : φ z * φ (φ z) = z ∨ φ z * φ (φ z) = z * t) :
  z * φ z * φ (φ z) = 1 ∧ t * φ t * φ (φ t) = 1 ∧
   (z * t) * φ (z * t) * φ (φ (z * t)) = 1 ∧ ψ (φ t) = t ∧ (ψ (φ z) = z -> t = z) := by
 obtain ⟨z₁, hz₁⟩ : ∃ z₁ : B, z₁ = φ z := ⟨_, rfl⟩
 obtain ⟨z₂, hz₂⟩ : ∃ z₂ : B, z₂ = φ z₁ := ⟨_, rfl⟩
 obtain ⟨t₁, ht₁⟩ : ∃ t₁ : B, t₁ = φ t := ⟨_, rfl⟩
 obtain ⟨t₂, ht₂⟩ : ∃ t₂ : B, t₂ = φ t₁ := ⟨_, rfl⟩
 rw [<- hz₁, <- hz₂] at hψd hψte hψte' hd ⊢
 rw [<- ht₁, <- ht₂]; have hφz₂ : φ z₂ = z := by rw [hz₂, hz₁, h3]
 have hφt₂ : φ t₂ = t := by rw [ht₂, ht₁, h3]
 have e2 : ∀ a b : B, a * (a * b) = b := fun a b => by rw [<- mul_assoc, h2, one_mul]
 have eqof : ∀ a b : B, a * b = 1 -> a = b := fun a b hab => by
  calc a = a * (b * b) := by rw [h2, mul_one]
   _ = (a * b) * b := (mul_assoc a b b).symm
   _ = b := by rw [hab, one_mul]
 have hψe : ψ (z₂ * z) = ψ t * (t * (z * z₁)) := by
  rw [<- hψte, <- map_mul, e2]
 have hψe' : ψ (z * z₁) = ψ t * (z₁ * z₂) := by
  rw [<- hψte', <- map_mul, e2]
 have h1 : ψ t = t * t₁ := by
  have hφd : φ (z₁ * z₂) = z₂ * z := by rw [map_mul, <- hz₂, hφz₂]
  have hl : φ (t * (z₂ * z)) = t₁ * (z * z₁) := by rw [map_mul, map_mul, <- ht₁, hφz₂, <- hz₁]
  have e0 := hc (z₁ * z₂); rw [hψd, hφd, hl, hψe] at e0
  have e : t₁ * (z * z₁) = ψ t * (t * (z * z₁)) := e0
  have e' : t₁ = ψ t * t := by
   have e3 : t₁ * (z * z₁) = (ψ t * t) * (z * z₁) := by rw [e, mul_assoc]
   exact mul_right_cancel e3
  rw [e', mul_comm (ψ t) t, e2]
 have h2' : t₂ = t * t₁ := by
  have hφe : φ (z₂ * z) = z * z₁ := by rw [map_mul, hφz₂, <- hz₁]
  have hl : φ (ψ t * (t * (z * z₁))) = t₁ * t₂ * (t₁ * (z₁ * z₂)) := by
   rw [h1, map_mul, map_mul, map_mul, map_mul, <- ht₁, <- ht₂, <- hz₁, <- hz₂]
  have e0 := hc (z₂ * z); rw [hψe, hφe, hl, hψe', h1] at e0
  have e : t₁ * t₂ * (t₁ * (z₁ * z₂)) = t * t₁ * (z₁ * z₂) := e0
  have e3 : t₂ * (z₁ * z₂) = (t * t₁) * (z₁ * z₂) := by
   rw [<- e]
   calc t₂ * (z₁ * z₂) = t₁ * (t₁ * (t₂ * (z₁ * z₂))) := (e2 _ _).symm
    _ = t₁ * t₂ * (t₁ * (z₁ * z₂)) := by
     simp only [mul_comm, mul_left_comm, mul_assoc]
  exact mul_right_cancel e3
 have hnt : t * t₁ * t₂ = 1 := by rw [h2', h2]
 have hψφt : ψ t₁ = t := by
  rw [ht₁, <- hc, h1, map_mul, <- ht₁, <- ht₂, h2', mul_comm t t₁, e2]
 have hdz : z₁ * z₂ = z := by
  rcases hd with e | e
  ·exact e
  ·exfalso
   have e1 : z₂ * z = z₁ * t₁ := by
    have := congrArg φ e; rwa [map_mul, map_mul, <- hz₂, hφz₂, <- hz₁, <- ht₁] at this
   have e3 : z * z₁ = z₂ * t₂ := by
    have := congrArg φ e1; rwa [map_mul, map_mul, hφz₂, <- hz₁, <- hz₂, <- ht₂] at this
   have e4 : (z₁ * z₂) * (z₂ * z) * (z * z₁) = 1 := by
    calc (z₁ * z₂) * (z₂ * z) * (z * z₁) = (z₁ * z₁) * ((z₂ * z₂) * (z * z)) := by
          simp only [mul_comm, mul_left_comm, mul_assoc]
     _ = 1 := by rw [h2, h2, h2, mul_one, mul_one]
   rw [e, e1, e3] at e4
   have e5 : (z * t) * (z₁ * t₁) * (z₂ * t₂) = (z * (z₁ * z₂)) * (t * t₁ * t₂) := by
    simp only [mul_comm, mul_left_comm, mul_assoc]
   rw [e5, hnt, mul_one, e, e2] at e4; exact ht1 e4
 have hnz : z * z₁ * z₂ = 1 := by rw [mul_assoc, hdz, h2]
 refine ⟨hnz, hnt, ?_, hψφt, ?_⟩
 ·rw [map_mul, map_mul, <- hz₁, <- hz₂, <- ht₁, <- ht₂]
  calc z * t * (z₁ * t₁) * (z₂ * t₂) = (z * z₁ * z₂) * (t * t₁ * t₂) := by
        simp only [mul_comm, mul_left_comm, mul_assoc]
   _ = 1 := by rw [hnz, hnt, mul_one]
 ·intro hy
  have hψz : ψ z = t * z₁ := by
   have e := hψd; rw [hdz] at e; rw [e]; congr 1; apply eqof
   calc z₂ * z * z₁ = z * z₁ * z₂ := by simp only [mul_comm, mul_left_comm, mul_assoc]
    _ = 1 := hnz
  have hψz₁ : ψ z₁ = t₁ * z₂ := by
   rw [hz₁, <- hc, hψz, map_mul, <- ht₁, <- hz₂]
  rw [hψz₁] at hy
  have e1 : t₁ = z₁ := by
   apply eqof
   calc t₁ * z₁ = (t₁ * z₂) * (z₁ * z₂) := by
         rw [mul_comm z₁ z₂, mul_assoc, e2]
    _ = z * z := by rw [hy, hdz]
    _ = 1 := h2 z
  have e3 := congrArg φ (congrArg φ e1); rw [<- ht₂, hφt₂, <- hz₂, hφz₂] at e3; exact e3
end ThreeAlg

section MovedSq
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

theorem M4Base.conj_sq_eq_of_core_data [Finite H] [Finite V] (h : Cfg.2.1 H V act x s)
  (B : Subgroup H) [hBn : B.Normal] (hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
  (hB2 : ∀ b ∈ B, b * b = 1) (hzB : x ^ 2 ∈ B) (hsB : s ∈ B)
  (O L : Subgroup H) [hLn : L.Normal] (hOB : ∀ o ∈ O, ∀ b ∈ B, o * b = b * o)
  (hL3 : ∀ u ∈ L, u ^ 3 ∈ O) (hLx : ∀ u ∈ L, x * u * x⁻¹ * u ∈ O)
  (hLc : ∀ u ∈ L, ∀ u' ∈ L, u * u' * u⁻¹ * u'⁻¹ ∈ O) {u : H} (hu : u ∈ L) :
  u * x ^ 2 * u⁻¹ = x ^ 2 := by
 classical
 by_contra huz; have hzz := M4Base.sq_mul_sq h; have hss := M4Base.s_mul_s h
 have hcB : ∀ (g b : H), b ∈ B -> g * b * g⁻¹ ∈ B := fun g b hb => hBn.conj_mem b hb g
 have hzc : ∀ b ∈ B, x ^ 2 * b = b * x ^ 2 := fun b hb => hBc _ hzB b hb
 have hxx : ∀ b ∈ B, x * (x * b * x⁻¹) * x⁻¹ = b := by
  intro b hb
  calc x * (x * b * x⁻¹) * x⁻¹ = x ^ 2 * b * (x ^ 2)⁻¹ := by
        rw [pow_two, mul_inv_rev]; simp only [mul_assoc]
   _ = b := by rw [hzc b hb, mul_inv_cancel_right]
 have hxz : x * x ^ 2 * x⁻¹ = x ^ 2 := by
  rw [pow_two]; simp only [mul_assoc, mul_inv_cancel, mul_one]
 have hcj3 : ∀ g ∈ L, ∀ b ∈ B, g * (g * (g * b * g⁻¹) * g⁻¹) * g⁻¹ = b := by
  intro g hg b hb
  calc g * (g * (g * b * g⁻¹) * g⁻¹) * g⁻¹ = g ^ 3 * b * (g ^ 3)⁻¹ := by
        rw [pow_succ, pow_two, mul_inv_rev, mul_inv_rev]; simp only [mul_assoc]
   _ = b := by rw [hOB _ (hL3 g hg) b hb, mul_inv_cancel_right]
 have hcjx : ∀ g ∈ L, ∀ b ∈ B,
   x * (g * b * g⁻¹) * x⁻¹ = g * (g * (x * b * x⁻¹) * g⁻¹) * g⁻¹ := by
  intro g hg b hb; obtain ⟨R, hR⟩ : ∃ R : H, R = g * (g * (x * b * x⁻¹) * g⁻¹) * g⁻¹ := ⟨_, rfl⟩
  have hRB : R ∈ B := hR ▸ hcB _ _ (hcB _ _ (hcB _ _ hb))
  have e3 : g * R * g⁻¹ = x * b * x⁻¹ := by
   rw [hR]; exact hcj3 g hg _ (hcB _ _ hb)
  have e1 : x * (g * b * g⁻¹) * x⁻¹ =
    (x * g * x⁻¹ * g) * (g⁻¹ * (x * b * x⁻¹) * g) * (x * g * x⁻¹ * g)⁻¹ := by group
  have e2 : g⁻¹ * (x * b * x⁻¹) * g = R := by
   rw [<- e3]; group
  rw [<- hR, e1, e2, hOB _ (hLx g hg) R hRB, mul_inv_cancel_right]
 have hcjc : ∀ g ∈ L, ∀ g' ∈ L, ∀ b ∈ B,
   g * (g' * b * g'⁻¹) * g⁻¹ = g' * (g * b * g⁻¹) * g'⁻¹ := by
  intro g hg g' hg' b hb
  have e1 : g * (g' * b * g'⁻¹) * g⁻¹ =
    (g * g' * g⁻¹ * g'⁻¹) * (g' * (g * b * g⁻¹) * g'⁻¹) * (g * g' * g⁻¹ * g'⁻¹)⁻¹ := by group
  rw [e1, hOB _ (hLc g hg g' hg') _ (hcB _ _ (hcB _ _ hb)), mul_inv_cancel_right]
 have hzzs : x ^ 2 * (x ^ 2 * s) = s := by rw [<- mul_assoc, hzz, one_mul]
 have key : ∀ u ∈ L, u * x ^ 2 * u⁻¹ ≠ x ^ 2 →
   x ^ 2 * (u * x ^ 2 * u⁻¹) * (u * (u * x ^ 2 * u⁻¹) * u⁻¹) = 1 ∧
   s * (u * s * u⁻¹) * (u * (u * s * u⁻¹) * u⁻¹) = 1 ∧
   x ^ 2 * s * (u * (x ^ 2 * s) * u⁻¹) * (u * (u * (x ^ 2 * s) * u⁻¹) * u⁻¹) = 1 ∧
   ∃ y ∈ L, y * x ^ 2 * y⁻¹ ≠ x ^ 2 ∧ (y * s * y⁻¹ = s ∨ y * (x ^ 2 * s) * y⁻¹ = x ^ 2 * s) := by
  intro u hu huz; obtain ⟨z₁, hz₁⟩ : ∃ z₁ : H, z₁ = u * x ^ 2 * u⁻¹ := ⟨_, rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : H, z₂ = u * z₁ * u⁻¹ := ⟨_, rfl⟩
  have hz₁B : z₁ ∈ B := hz₁ ▸ hcB _ _ hzB; have hz₂B : z₂ ∈ B := hz₂ ▸ hcB _ _ hz₁B
  have huz₂ : u * z₂ * u⁻¹ = x ^ 2 := by
   rw [hz₂, hz₁]; exact hcj3 u hu _ hzB
  have hxz₁ : x * z₁ * x⁻¹ = z₂ := by
   rw [hz₁, hcjx u hu _ hzB, hxz, <- hz₁, <- hz₂]
  have hxz₂ : x * z₂ * x⁻¹ = z₁ := by
   rw [<- hxz₁]; exact hxx z₁ hz₁B
  obtain ⟨e, he⟩ : ∃ e : H, e = z₂ * x ^ 2 := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e' : H, e' = x ^ 2 * z₁ := ⟨_, rfl⟩
  have heB : e ∈ B := he ▸ B.mul_mem hz₂B hzB; have he'B : e' ∈ B := he' ▸ B.mul_mem hzB hz₁B
  have hxe : x * e * x⁻¹ = e' := by
   calc x * e * x⁻¹ = (x * z₂ * x⁻¹) * (x * x ^ 2 * x⁻¹) := by rw [he]; group
    _ = e' := by rw [hxz₂, hxz, he', hBc _ hz₁B _ hzB]
  have hne : x * e * x⁻¹ ≠ e := by
   rw [hxe, he', he, hBc _ hz₂B _ hzB]; intro e1; have e2 : z₁ = z₂ := mul_left_cancel e1
   rw [hz₂] at e2; nth_rewrite 1 [hz₁] at e2
   exact huz (hz₁ ▸ (mul_left_cancel (mul_right_cancel e2)).symm)
  obtain ⟨c, t, ht, -, hce, hce', hdd⟩ :=
   M4Base.exists_conj_of_normal_abelian h B hBc hB2 hzB hsB heB hne
  rw [hxe] at hce' hdd
  have htB : t ∈ B := by
   rcases ht with e1 | e1
   ·exact e1 ▸ hsB
   ·exact e1 ▸ B.mul_mem hzB hsB
  have hs_ne_z : s ≠ x ^ 2 := fun e1 => (M4Base.hsx h) (e1 ▸ Subgroup.npow_mem_zpowers x 2)
  have hzs1 : x ^ 2 * s ≠ 1 := by
   intro e1; apply (M4Base.hsx h); rw [eq_inv_of_mul_eq_one_right e1]
   exact (Subgroup.zpowers x).inv_mem (Subgroup.npow_mem_zpowers x 2)
  have ht1 : t ≠ 1 := by
   rcases ht with e1 | e1
   ·exact e1 ▸ M4Base.s_ne_one h
   ·exact e1 ▸ hzs1
  have htz : t ≠ x ^ 2 := by
   rcases ht with e1 | e1
   ·exact e1 ▸ hs_ne_z
   ·rw [e1]
    intro e2; exact M4Base.s_ne_one h (mul_eq_left.mp e2)
  have hd_eq : e * e' = z₁ * z₂ := by
   rw [he, he']
   calc z₂ * x ^ 2 * (x ^ 2 * z₁) = z₂ * (x ^ 2 * x ^ 2) * z₁ := by simp only [mul_assoc]
    _ = z₁ * z₂ := by rw [hzz, mul_one, hBc _ hz₂B _ hz₁B]
  rw [hd_eq] at hdd
  have hcd : c * (z₁ * z₂) * c⁻¹ = z₁ * z₂ := by
   rw [<- hd_eq]
   calc c * (e * e') * c⁻¹ = (c * e * c⁻¹) * (c * e' * c⁻¹) := by group
    _ = t * e * (t * e') := by rw [hce, hce']
    _ = e * (t * t) * e' := by rw [hBc t htB e heB]; simp only [mul_assoc]
    _ = e * e' := by rw [hB2 t htB, mul_one]
  obtain ⟨u', hu'⟩ : ∃ u' : H, u' = c * u * c⁻¹ := ⟨_, rfl⟩
  have hu'L : u' ∈ L := hu' ▸ hLn.conj_mem u hu c
  have hu'cj : ∀ b : H, u' * b * u'⁻¹ = c * (u * (c⁻¹ * b * c) * u⁻¹) * c⁻¹ := by
   intro b; rw [hu']; group
  have hinvconj : ∀ a b : H, c * a * c⁻¹ = b -> c⁻¹ * b * c = a := by
   intro a b hab; rw [<- hab]; group
  have hue : u * (z₁ * z₂) * u⁻¹ = e := by
   calc u * (z₁ * z₂) * u⁻¹ = (u * z₁ * u⁻¹) * (u * z₂ * u⁻¹) := by group
    _ = e := by rw [<- hz₂, huz₂, he]
  have hue₂ : u * e * u⁻¹ = e' := by
   calc u * e * u⁻¹ = (u * z₂ * u⁻¹) * (u * x ^ 2 * u⁻¹) := by rw [he]; group
    _ = e' := by rw [huz₂, <- hz₁, he']
  have hue₃ : u * e' * u⁻¹ = z₁ * z₂ := by
   calc u * e' * u⁻¹ = (u * x ^ 2 * u⁻¹) * (u * z₁ * u⁻¹) := by rw [he']; group
    _ = z₁ * z₂ := by rw [<- hz₁, <- hz₂]
  have hψd : u' * (z₁ * z₂) * u'⁻¹ = t * e := by
   rw [hu'cj, hinvconj _ _ hcd, hue, hce]
  have hψte : u' * (t * e) * u'⁻¹ = t * e' := by
   rw [hu'cj, hinvconj _ _ hce, hue₂, hce']
  have hψte' : u' * (t * e') * u'⁻¹ = z₁ * z₂ := by
   rw [hu'cj, hinvconj _ _ hce', hue₃, hcd]
  obtain ⟨r1, r2, r3, r4, r5⟩ :
    x ^ 2 * z₁ * z₂ = 1 ∧ t * (u * t * u⁻¹) * (u * (u * t * u⁻¹) * u⁻¹) = 1 ∧
    x ^ 2 * t * (u * (x ^ 2 * t) * u⁻¹) * (u * (u * (x ^ 2 * t) * u⁻¹) * u⁻¹) = 1 ∧
    u' * (u * t * u⁻¹) * u'⁻¹ = t ∧ (u' * (u * x ^ 2 * u⁻¹) * u'⁻¹ = x ^ 2 -> t = x ^ 2) := by
   subst he he' hz₂ hz₁
   let cj : H -> B →* B := fun g =>
    {toFun := fun b => ⟨g * b * g⁻¹, hBn.conj_mem b b.2 g⟩
     map_one' := Subtype.ext (by
      change g * ((1 : B) : H) * g⁻¹ = ((1 : B) : H)
      rw [Subgroup.coe_one, mul_one, mul_inv_cancel])
     map_mul' := fun a b => Subtype.ext (by
      change g * ((a : H) * (b : H)) * g⁻¹ = g * (a : H) * g⁻¹ * (g * (b : H) * g⁻¹)
      group) }
   have hB2' : ∀ b : B, b * b = 1 := fun b => Subtype.ext (hB2 b b.2)
   have hc' : ∀ b : B, cj u (cj u' b) = cj u' (cj u b) :=
    fun b => Subtype.ext (hcjc u hu u' hu'L b b.2)
   have h3' : ∀ b : B, cj u (cj u (cj u b)) = b := fun b => Subtype.ext (hcj3 u hu b b.2)
   have ht1' : (⟨t, htB⟩ : B) ≠ 1 := fun e1 => ht1 (congrArg Subtype.val e1)
   have a1 : cj u' (cj u ⟨x ^ 2, hzB⟩ * cj u (cj u ⟨x ^ 2, hzB⟩)) =
     ⟨t, htB⟩ * (cj u (cj u ⟨x ^ 2, hzB⟩) * ⟨x ^ 2, hzB⟩) := Subtype.ext hψd
   have a2 : cj u' (⟨t, htB⟩ * (cj u (cj u ⟨x ^ 2, hzB⟩) * ⟨x ^ 2, hzB⟩)) =
     ⟨t, htB⟩ * (⟨x ^ 2, hzB⟩ * cj u ⟨x ^ 2, hzB⟩) := Subtype.ext hψte
   have a3 : cj u' (⟨t, htB⟩ * (⟨x ^ 2, hzB⟩ * cj u ⟨x ^ 2, hzB⟩)) =
     cj u ⟨x ^ 2, hzB⟩ * cj u (cj u ⟨x ^ 2, hzB⟩) := Subtype.ext hψte'
   have a4 : cj u ⟨x ^ 2, hzB⟩ * cj u (cj u ⟨x ^ 2, hzB⟩) = ⟨x ^ 2, hzB⟩ ∨
     cj u ⟨x ^ 2, hzB⟩ * cj u (cj u ⟨x ^ 2, hzB⟩) = ⟨x ^ 2, hzB⟩ * ⟨t, htB⟩ :=
    hdd.imp (fun e1 => Subtype.ext e1) (fun e1 => Subtype.ext e1)
   have res : (⟨x ^ 2, hzB⟩ : B) * cj u ⟨x ^ 2, hzB⟩ * cj u (cj u ⟨x ^ 2, hzB⟩) = 1 ∧
     (⟨t, htB⟩ : B) * cj u ⟨t, htB⟩ * cj u (cj u ⟨t, htB⟩) = 1 ∧
     ((⟨x ^ 2, hzB⟩ : B) * ⟨t, htB⟩) * cj u (⟨x ^ 2, hzB⟩ * ⟨t, htB⟩) *
      cj u (cj u (⟨x ^ 2, hzB⟩ * ⟨t, htB⟩)) = 1 ∧
     cj u' (cj u ⟨t, htB⟩) = ⟨t, htB⟩ ∧
     (cj u' (cj u ⟨x ^ 2, hzB⟩) = ⟨x ^ 2, hzB⟩ -> (⟨t, htB⟩ : B) = ⟨x ^ 2, hzB⟩) := by
    let : CommGroup B :=
     {(inferInstance : Group B) with mul_comm := fun a b => Subtype.ext (hBc a a.2 b b.2) }
    exact three_alg hB2' (cj u) (cj u') hc' h3' ht1' a1 a2 a3 a4
   obtain ⟨q1, q2, q3, q4, q5⟩ := res
   exact ⟨congrArg Subtype.val q1, congrArg Subtype.val q2, congrArg Subtype.val q3,
    congrArg Subtype.val q4, fun e1 => congrArg Subtype.val (q5 (Subtype.ext e1))⟩
  rw [hz₂, hz₁] at r1; refine ⟨r1, ?_, ?_, u' * u, L.mul_mem hu'L hu, ?_, ?_⟩
  ·rcases ht with e1 | e1
   ·rw [e1] at r2
    exact r2
   ·rw [e1, hzzs] at r3
    exact r3
  ·rcases ht with e1 | e1
   ·rw [e1] at r3
    exact r3
   ·rw [e1] at r2
    exact r2
  ·intro e1
   apply htz; apply r5
   have e0 : u' * (u * x ^ 2 * u⁻¹) * u'⁻¹ = u' * u * x ^ 2 * (u' * u)⁻¹ := by group
   rw [e0]; exact e1
  ·have e1 : u' * u * t * (u' * u)⁻¹ = t := by
    have e0 : u' * u * t * (u' * u)⁻¹ = u' * (u * t * u⁻¹) * u'⁻¹ := by group
    rw [e0]; exact r4
   rcases ht with e2 | e2
   ·left
    rw [e2] at e1; exact e1
   ·right
    rw [e2] at e1; exact e1
 obtain ⟨-, -, -, y, hyL, hyz, hys⟩ := key u hu huz; obtain ⟨-, hNs, hNzs, -⟩ := key y hyL hyz
 rcases hys with hys | hys
 ·rw [hys, hys, hss, one_mul] at hNs
  exact M4Base.s_ne_one h hNs
 ·rw [hys, hys, M4Base.pow_mul_s_sq h 2, hzz, one_mul] at hNzs
  apply (M4Base.hsx h); rw [eq_inv_of_mul_eq_one_right hNzs]
  exact (Subgroup.zpowers x).inv_mem (Subgroup.npow_mem_zpowers x 2)
end MovedSq

section GroupTools
variable {G : Type*} [Group G]

def centreInvolutions (O : Subgroup G) : Subgroup G where
 carrier := {m | m ∈ O ∧ (∀ o ∈ O, o * m = m * o) ∧ m * m = 1}
 one_mem' := ⟨O.one_mem, fun o _ => by rw [mul_one, one_mul], mul_one 1⟩
 mul_mem' := fun {a b} ha hb => by
  refine ⟨O.mul_mem ha.1 hb.1, fun o ho => ?_, ?_⟩
  ·rw [<- mul_assoc, ha.2.1 o ho, mul_assoc, hb.2.1 o ho, mul_assoc]
  ·calc a * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
    _ = a * (a * b) * b := by rw [ha.2.1 b hb.1]
    _ = (a * a) * (b * b) := by simp only [mul_assoc]
    _ = 1 := by rw [ha.2.2, hb.2.2, mul_one]
 inv_mem' := fun {a} ha => by
  have e : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha.2.2; rw [Set.mem_setOf_eq, e]; exact ha
theorem centreInvolutions_normal (O : Subgroup G) [hO : O.Normal] :
  (centreInvolutions O).Normal := by
 constructor; intro m hm g; refine ⟨hO.conj_mem m hm.1 g, fun o ho => ?_, ?_⟩
 ·have ho' : g⁻¹ * o * g ∈ O := by
   have := hO.conj_mem o ho g⁻¹; rwa [inv_inv] at this
  calc o * (g * m * g⁻¹) = g * ((g⁻¹ * o * g) * m) * g⁻¹ := by group
   _ = g * (m * (g⁻¹ * o * g)) * g⁻¹ := by rw [hm.2.1 _ ho']
   _ = g * m * g⁻¹ * o := by group
 ·calc g * m * g⁻¹ * (g * m * g⁻¹) = g * (m * m) * g⁻¹ := by group
   _ = 1 := by rw [hm.2.2, mul_one, mul_inv_cancel]
theorem exists_central_involution_commute [Finite G] (O : Subgroup G) [hOn : O.Normal]
  (hO2 : IsPGroup 2 O) (hO : O ≠ ⊥) {x : G} {n : ℕ} (hx : x ^ 2 ^ n = 1) :
  ∃ c ∈ centreInvolutions O, c ≠ 1 ∧ c * x = x * c := by
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hzp : IsPGroup 2 (Subgroup.zpowers x) := by
  rintro ⟨g, hg⟩; refine ⟨n, Subtype.ext ?_⟩; obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  change (x ^ i) ^ 2 ^ n = 1
  rw [<- zpow_natCast, <- zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]
 have hP : IsPGroup 2 (O ⊔ Subgroup.zpowers x : Subgroup G) := isPGroup_sup_of_normal hO2 hzp
 have hN1 : O.subgroupOf (O ⊔ Subgroup.zpowers x) ≠ ⊥ := by
  intro hbot; apply hO; rw [eq_bot_iff]; intro o ho
  have h1 : (⟨o, le_sup_left (a := O) ho⟩ : (O ⊔ Subgroup.zpowers x : Subgroup G)) ∈
    O.subgroupOf (O ⊔ Subgroup.zpowers x) := Subgroup.mem_subgroupOf.mpr ho
  rw [hbot] at h1; exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp h1))
 obtain ⟨c, hcN, hcZ, hc2⟩ := exists_mem_center_orderOf_eq_of_normal hP hN1
 have hcc : ∀ g : (O ⊔ Subgroup.zpowers x : Subgroup G), g * c = c * g :=
  fun g => Subgroup.mem_center_iff.mp hcZ g
 refine ⟨c, ⟨Subgroup.mem_subgroupOf.mp hcN, fun o ho => ?_, ?_⟩, ?_, ?_⟩
 ·exact congrArg Subtype.val (hcc ⟨o, le_sup_left (a := O) ho⟩)
 ·have h1 : c ^ 2 = 1 := by rw [<- hc2, pow_orderOf_eq_one]
  rw [pow_two] at h1; exact congrArg Subtype.val h1
 ·intro e
  have h1 : c = 1 := Subtype.ext e; rw [h1, orderOf_one] at hc2; omega
 ·exact (congrArg Subtype.val
   (hcc ⟨x, le_sup_right (a := O) (Subgroup.mem_zpowers x)⟩)).symm
theorem exists_abelian_normal_three_of_core_eq_bot [Finite G] [Group.IsSolvable G] [Nontrivial G]
  (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card G -> p = 2 ∨ p = 3)
  (hO : (sSup {N₉ : Subgroup G | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup G) = ⊥) :
  ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ (∀ a ∈ M, ∀ b ∈ M, a * b = b * a) ∧
   ∃ k : ℕ, ∀ m ∈ M, m ^ 3 ^ k = 1 := by
 obtain ⟨A, hAn, hAc, hA1⟩ := exists_abelian_normal_nontrivial_of_solvable (G := G)
 obtain ⟨a, m, hm, hcard⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := G)).ne'
 have hm0 : m ≠ 0 := fun e => by
  rw [e] at hm; exact (by decide : ¬ Odd 0) hm
 obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 3 ^ k := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hm0 ?_⟩; intro d hd hdvd
  rcases hprimes d hd (hcard ▸ Dvd.dvd.mul_left hdvd _) with e | e
  ·rw [e] at hdvd
   have := Nat.odd_iff.mp hm; omega
  ·exact e
 have hAcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := fun a ha b hb =>
  congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : A) ⟨b, hb⟩)
 let M : Subgroup G :=
  {carrier := {g | g ∈ A ∧ g ^ 3 ^ k = 1}
   one_mem' := ⟨A.one_mem, one_pow _⟩
   mul_mem' := fun {g g'} hg hg' => by
    refine ⟨A.mul_mem hg.1 hg'.1, ?_⟩
    rw [(show Commute g g' from hAcomm g hg.1 g' hg'.1).mul_pow, hg.2, hg'.2, mul_one]
   inv_mem' := fun {g} hg => ⟨A.inv_mem hg.1, by rw [inv_pow, hg.2, inv_one]⟩ }
 refine ⟨M, ⟨fun g hg c => ⟨hAn.conj_mem g hg.1 c, by rw [conj_pow, hg.2, mul_one,
  mul_inv_cancel]⟩⟩, ?_, fun a ha b hb => hAcomm a ha.1 b hb.1, k, fun g hg => hg.2⟩
 intro hM; apply hA1
 have hp : IsPGroup 2 A := by
  intro g; refine ⟨a, Subtype.ext ?_⟩
  have h1 : (g : G) ^ 2 ^ a ∈ M := by
   refine ⟨A.pow_mem g.2 _, ?_⟩; rw [<- pow_mul, <- hk, <- hcard]; exact pow_card_eq_one'
  rw [hM] at h1; exact Subgroup.mem_bot.mp h1
 have hle := le_normalPCore hAn hp; rw [hO] at hle; exact eq_bot_iff.mpr hle
end GroupTools

section R1
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

theorem M4Base.act_sq_eq_inv_of_three_dvd [Finite H] [Group.IsSolvable H] [Finite V]
  (hX : ModCfgX (Cfg := Cfg) H V act x) (h : Cfg.2.1 H V act x s)
  (hirr : ∀ W : Subgroup V, (∀ (g : H) (w : V), w ∈ W -> act g w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (h3 : 3 ∣ Nat.card H) (v : V) : act (x ^ 2) v = v⁻¹ := by
 classical
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hinj := ModCfg.injective (M4Base.cfg h); have h5 := ModCfg.pow_five (M4Base.cfg h)
 have hx4 := M4Base.pow_four h
 have hfpf : ∀ w : V, act x w = w -> w = 1 := fun w hw => M4Base.fpf h hw
 have hzz := M4Base.sq_mul_sq h; have hz1 := M4Base.sq_ne_one h; have hss := M4Base.s_mul_s h
 obtain ⟨-, -, hprimes, -⟩ := ModCfg.out (M4Base.cfg h)
 have hzzs : x ^ 2 * (x ^ 2 * s) = s := by rw [<- mul_assoc, hzz, one_mul]
 have hxz : x * x ^ 2 * x⁻¹ = x ^ 2 := by
  rw [pow_two]; simp only [mul_assoc, mul_inv_cancel, mul_one]
 have hcentral : (∀ g : H, g * x ^ 2 = x ^ 2 * g) -> act (x ^ 2) v = v⁻¹ := fun hc =>
  act_eq_inv_of_central_involution hinj hirr hz1 (by rw [pow_two]; exact hzz) hc v
 obtain ⟨O, hOdef⟩ : ∃ O : Subgroup H, O = (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := ⟨_, rfl⟩
 haveI hOn : O.Normal := hOdef ▸ normalPCore_normal 2
 have hO2 : IsPGroup 2 O := hOdef ▸ normalPCore_isPGroup 2; by_cases hObot : O = ⊥
 ·haveI : Nontrivial H := ⟨⟨x, 1, fun e => hz1 (by rw [e, one_pow])⟩⟩
  obtain ⟨M, hMn, hM1, hMc, k, hMk⟩ :=
   exists_abelian_normal_three_of_core_eq_bot hprimes (hOdef ▸ hObot)
  haveI := hMn
  exact M4Base.act_sq_eq_inv_of_normal_three h hirr M hM1 hMc (fun m hm => ⟨k, hMk m hm⟩) v
 obtain ⟨c₁, hc₁Z, hc₁1, hc₁x⟩ :=
  exists_central_involution_commute O hO2 hObot (x := x) (n := 2) hx4
 obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁ : Subgroup H, Z₁ = centreInvolutions O := ⟨_, rfl⟩
 haveI hZn : Z₁.Normal := hZ₁ ▸ centreInvolutions_normal O
 rw [<- hZ₁] at hc₁Z
 have hZO : ∀ b ∈ Z₁, b ∈ O := fun b hb => (hZ₁ ▸ hb : b ∈ centreInvolutions O).1
 have hOZ : ∀ o ∈ O, ∀ b ∈ Z₁, o * b = b * o := fun o ho b hb =>
  (hZ₁ ▸ hb : b ∈ centreInvolutions O).2.1 o ho
 have hZ2 : ∀ b ∈ Z₁, b * b = 1 := fun b hb => (hZ₁ ▸ hb : b ∈ centreInvolutions O).2.2
 have hZc : ∀ a ∈ Z₁, ∀ b ∈ Z₁, a * b = b * a := fun a ha b hb => hOZ a (hZO a ha) b hb
 have hcZ : ∀ (g b : H), b ∈ Z₁ -> g * b * g⁻¹ ∈ Z₁ := fun g b hb => hZn.conj_mem b hb g
 have hc₁cases := M4Base.involution_centralizer_cases h (hZ2 c₁ hc₁Z) hc₁x
 by_cases hmain : x ^ 2 ∈ Z₁ ∧ s ∈ Z₁
 ·
  obtain ⟨hzZ₁, hsZ₁⟩ := hmain; have hx2O : x ^ 2 ∈ O := hZO _ hzZ₁
  have hxO : x ∉ O :=
   ModCfgX.not_mem_normal_two_subgroup_of_three_dvd hX h3 O hOn hO2
  have hObot' : (sSup {N₉ : Subgroup (H ⧸ O) | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup (H ⧸ O)) = ⊥ := by
   subst hOdef; exact normalPCore_quotient_eq_bot 2
  have hQ := GCfg.qStr_quotient (ModCfgX.gCfg hX) O hObot' hx2O hxO
  haveI hRn : ((sSup {N₉ : Subgroup (H ⧸ O) | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup (H ⧸ O))).Normal := QStr.normal hQ
  obtain ⟨L, hL⟩ : ∃ L : Subgroup H,
    L = ((sSup {N₉ : Subgroup (H ⧸ O) | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup (H ⧸ O))).comap (QuotientGroup.mk' O) := ⟨_, rfl⟩
  haveI hLn : L.Normal := hL ▸ inferInstance
  have hmemL : ∀ g : H, g ∈ L ↔ QuotientGroup.mk' O g ∈ (sSup {N₉ : Subgroup (H ⧸ O) | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup (H ⧸ O)) := fun g => by
   rw [hL]; exact Subgroup.mem_comap
  have hmk : ∀ g : H, QuotientGroup.mk' O g = 1 -> g ∈ O :=
   fun g e => (QuotientGroup.eq_one_iff g).mp e
  have hL3 : ∀ u ∈ L, u ^ 3 ∈ O := by
   intro u hu; apply hmk; rw [map_pow]; exact QStr.exp hQ _ ((hmemL u).mp hu)
  have hLx : ∀ u ∈ L, x * u * x⁻¹ * u ∈ O := by
   intro u hu; apply hmk
   rw [map_mul, map_mul, map_mul, map_inv, QStr.inv hQ _ ((hmemL u).mp hu), inv_mul_cancel]
  have hLc : ∀ u ∈ L, ∀ u' ∈ L, u * u' * u⁻¹ * u'⁻¹ ∈ O := by
   intro u hu u' hu'; apply hmk
   rw [map_mul, map_mul, map_mul, map_inv, map_inv,
    QStr.comm hQ _ ((hmemL u).mp hu) _ ((hmemL u').mp hu'), mul_inv_cancel_right,
    mul_inv_cancel]
  have hLz : ∀ u ∈ L, u * x ^ 2 * u⁻¹ = x ^ 2 := fun u hu =>
   M4Base.conj_sq_eq_of_core_data h Z₁ hZc hZ2 hzZ₁ hsZ₁ O L hOZ hL3 hLx hLc hu
  have hconjx : ∀ g : H, (g * x ^ 2 * g⁻¹) * x = x * (g * x ^ 2 * g⁻¹) := by
   intro g
   have hl : g⁻¹ * x * g * x⁻¹ ∈ L := by
    rw [hmemL, map_mul, map_mul, map_mul, map_inv, map_inv]
    have := QStr.commutator hQ (QuotientGroup.mk' O g)⁻¹ (QuotientGroup.mk' O x)
    rwa [inv_inv] at this
   have e0 : ∀ w : H, x * (g * w * g⁻¹) * x⁻¹ =
     g * ((g⁻¹ * x * g * x⁻¹) * (x * w * x⁻¹) * (g⁻¹ * x * g * x⁻¹)⁻¹) * g⁻¹ := by
    intro w; group
   have e1 := e0 (x ^ 2); rw [hxz, hLz _ hl] at e1; exact (mul_inv_eq_iff_eq_mul.mp e1).symm
  have hcases : ∀ g : H, g * x ^ 2 * g⁻¹ = x ^ 2 ∨ g * x ^ 2 * g⁻¹ = s ∨
    g * x ^ 2 * g⁻¹ = x ^ 2 * s := by
   intro g
   have hsq : (g * x ^ 2 * g⁻¹) * (g * x ^ 2 * g⁻¹) = 1 := by
    calc (g * x ^ 2 * g⁻¹) * (g * x ^ 2 * g⁻¹) = g * (x ^ 2 * x ^ 2) * g⁻¹ := by group
     _ = 1 := by rw [hzz, mul_one, mul_inv_cancel]
   rcases M4Base.involution_centralizer_cases h hsq (hconjx g) with e | e | e | e
   ·exact absurd (conj_eq_one_iff.mp e) hz1
   ·exact Or.inl e
   ·exact Or.inr (Or.inl e)
   ·exact Or.inr (Or.inr e)
  by_cases hc : ∀ g : H, g * x ^ 2 * g⁻¹ = x ^ 2
  ·exact hcentral (fun g => mul_inv_eq_iff_eq_mul.mp (hc g))
  ·exfalso
   push Not at hc
   obtain ⟨g₀, hg₀⟩ := hc; rcases hcases g₀ with e | e | e
   ·exact hg₀ e
   ·have hn : ∀ g : H, g * s * g⁻¹ = s ∨ g * s * g⁻¹ = x ^ 2 * s ∨ g * s * g⁻¹ = x ^ 2 := by
     intro g
     have e2 : g * s * g⁻¹ = (g * g₀) * x ^ 2 * (g * g₀)⁻¹ := by
      rw [<- e]; group
     rw [e2]; rcases hcases (g * g₀) with e3 | e3 | e3
     ·exact Or.inr (Or.inr e3)
     ·exact Or.inl e3
     ·exact Or.inr (Or.inl e3)
    exact hg₀ (M4Base.sq_central_of_normal_four h hirr hn hcases g₀)
   ·have hn : ∀ g : H, g * (x ^ 2 * s) * g⁻¹ = x ^ 2 * s ∨
      g * (x ^ 2 * s) * g⁻¹ = x ^ 2 * (x ^ 2 * s) ∨ g * (x ^ 2 * s) * g⁻¹ = x ^ 2 := by
     intro g
     have e2 : g * (x ^ 2 * s) * g⁻¹ = (g * g₀) * x ^ 2 * (g * g₀)⁻¹ := by
      rw [<- e]; group
     rw [e2, hzzs]; rcases hcases (g * g₀) with e3 | e3 | e3
     ·exact Or.inr (Or.inr e3)
     ·exact Or.inr (Or.inl e3)
     ·exact Or.inl e3
    have hn' : ∀ g : H, g * x ^ 2 * g⁻¹ = x ^ 2 ∨ g * x ^ 2 * g⁻¹ = x ^ 2 * s ∨
      g * x ^ 2 * g⁻¹ = x ^ 2 * (x ^ 2 * s) := by
     intro g; rw [hzzs]; rcases hcases g with e3 | e3 | e3
     ·exact Or.inl e3
     ·exact Or.inr (Or.inr e3)
     ·exact Or.inr (Or.inl e3)
    exact hg₀ (M4Base.sq_central_of_normal_four (M4Base.swap h) hirr hn hn' g₀)
 ·
  have hfixed : ∀ b ∈ Z₁, b * x = x * b -> b = 1 ∨ b = c₁ := by
   intro b hb hbx
   have key : ∀ p q : H, p ∈ Z₁ -> q ∈ Z₁ →
     (p = x ^ 2 ∧ q = s) ∨ (p = x ^ 2 ∧ q = x ^ 2 * s) ∨ (p = s ∧ q = x ^ 2 * s) -> False := by
    intro p q hp hq hpq; apply hmain; rcases hpq with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    ·exact ⟨e1 ▸ hp, e2 ▸ hq⟩
    ·refine ⟨e1 ▸ hp, ?_⟩
     have := Z₁.mul_mem hp hq; rwa [e1, e2, hzzs] at this
    ·refine ⟨?_, e1 ▸ hp⟩
     have := Z₁.mul_mem hq hp; rwa [e1, e2, mul_assoc, hss, mul_one] at this
   rcases M4Base.involution_centralizer_cases h (hZ2 b hb) hbx with e | e | e | e
   ·exact Or.inl e
   ·rcases hc₁cases with e' | e' | e' | e'
    ·exact absurd e' hc₁1
    ·exact Or.inr (e.trans e'.symm)
    ·exact (key b c₁ hb hc₁Z (Or.inl ⟨e, e'⟩)).elim
    ·exact (key b c₁ hb hc₁Z (Or.inr (Or.inl ⟨e, e'⟩))).elim
   ·rcases hc₁cases with e' | e' | e' | e'
    ·exact absurd e' hc₁1
    ·exact (key c₁ b hc₁Z hb (Or.inl ⟨e', e⟩)).elim
    ·exact Or.inr (e.trans e'.symm)
    ·exact (key b c₁ hb hc₁Z (Or.inr (Or.inr ⟨e, e'⟩))).elim
   ·rcases hc₁cases with e' | e' | e' | e'
    ·exact absurd e' hc₁1
    ·exact (key c₁ b hc₁Z hb (Or.inr (Or.inl ⟨e', e⟩))).elim
    ·exact (key c₁ b hc₁Z hb (Or.inr (Or.inr ⟨e', e⟩))).elim
    ·exact Or.inr (e.trans e'.symm)
  have hzZ : ∀ b ∈ Z₁, x ^ 2 * b = b * x ^ 2 := fun b hb =>
   commute_sq_of_normalizes_abelian hinj h5 hx4 hfpf Z₁ hZc (fun k hk => hcZ x k hk)
    (ModCfg.not_five_dvd_card_subgroup (M4Base.cfg h) Z₁) hb
  have hxx : ∀ b ∈ Z₁, x * (x * b * x⁻¹) * x⁻¹ = b := by
   intro b hb
   calc x * (x * b * x⁻¹) * x⁻¹ = x ^ 2 * b * (x ^ 2)⁻¹ := by
         rw [pow_two, mul_inv_rev]; simp only [mul_assoc]
    _ = b := by rw [hzZ b hb, mul_inv_cancel_right]
  have hinvZ : ∀ b ∈ Z₁, b⁻¹ = b := fun b hb => inv_eq_of_mul_eq_one_left (hZ2 b hb)
  have hmove : ∀ b ∈ Z₁, x * b * x⁻¹ = b ∨ x * b * x⁻¹ = b * c₁ := by
   intro b hb; have hb' := hcZ x b hb
   have hw : (b * (x * b * x⁻¹)) * x = x * (b * (x * b * x⁻¹)) := by
    have e1 : x * (b * (x * b * x⁻¹)) * x⁻¹ = b * (x * b * x⁻¹) := by
     calc x * (b * (x * b * x⁻¹)) * x⁻¹ = (x * b * x⁻¹) * (x * (x * b * x⁻¹) * x⁻¹) := by
           group
      _ = b * (x * b * x⁻¹) := by rw [hxx b hb, hZc _ hb' _ hb]
    exact (mul_inv_eq_iff_eq_mul.mp e1).symm
   rcases hfixed _ (Z₁.mul_mem hb hb') hw with e | e
   ·left
    rw [eq_inv_of_mul_eq_one_right e, hinvZ b hb]
   ·right
    rw [<- e, <- mul_assoc, hZ2 b hb, one_mul]
  by_cases hall : ∀ b ∈ Z₁, x * b * x⁻¹ = b
  ·have hc₁cen : ∀ g : H, g * c₁ = c₁ * g := by
    intro g; have hb := hcZ g c₁ hc₁Z
    rcases hfixed _ hb (mul_inv_eq_iff_eq_mul.mp (hall _ hb)).symm with e | e
    ·exact absurd (conj_eq_one_iff.mp e) hc₁1
    ·exact mul_inv_eq_iff_eq_mul.mp e
   rcases hc₁cases with e | e | e | e
   ·exact absurd e hc₁1
   ·exact hcentral (e ▸ hc₁cen)
   ·exact (M4Base.false_of_s_central h hirr (e ▸ hc₁cen)).elim
   ·exact (M4Base.false_of_s_central (M4Base.swap h) hirr (e ▸ hc₁cen)).elim
  ·exfalso
   push Not at hall
   obtain ⟨e, heZ, hne⟩ := hall
   have he' : x * e * x⁻¹ = e * c₁ := (hmove e heZ).resolve_left hne; have hc₁2 := hZ2 c₁ hc₁Z
   refine M4Base.false_of_normal_four_moved h (e := e) (by rw [pow_two]; exact hZ2 e heZ) hne
    (hZc e heZ _ (hcZ x e heZ)) ?_
   intro g; have hb := hcZ g e heZ; rcases hmove _ hb with hb1 | hb1
   ·right
    right; rcases hfixed _ hb (mul_inv_eq_iff_eq_mul.mp hb1).symm with e1 | e1
    ·exfalso
     apply hne; rw [conj_eq_one_iff.mp e1, mul_one, mul_inv_cancel]
    ·rw [e1, he', <- mul_assoc, hZ2 e heZ, one_mul]
   ·have hw : (e * (g * e * g⁻¹)) * x = x * (e * (g * e * g⁻¹)) := by
     have e1 : x * (e * (g * e * g⁻¹)) * x⁻¹ = e * (g * e * g⁻¹) := by
      calc x * (e * (g * e * g⁻¹)) * x⁻¹ = (x * e * x⁻¹) * (x * (g * e * g⁻¹) * x⁻¹) := by
            group
       _ = e * c₁ * (g * e * g⁻¹ * c₁) := by rw [he', hb1]
       _ = e * (c₁ * (g * e * g⁻¹)) * c₁ := by simp only [mul_assoc]
       _ = e * ((g * e * g⁻¹) * c₁) * c₁ := by rw [hZc c₁ hc₁Z _ hb]
       _ = e * (g * e * g⁻¹) * (c₁ * c₁) := by simp only [mul_assoc]
       _ = e * (g * e * g⁻¹) := by rw [hc₁2, mul_one]
     exact (mul_inv_eq_iff_eq_mul.mp e1).symm
    rcases hfixed _ (Z₁.mul_mem heZ hb) hw with e1 | e1
    ·left
     rw [eq_inv_of_mul_eq_one_right e1, hinvZ e heZ]
    ·right
     left; rw [he', <- e1, <- mul_assoc, hZ2 e heZ, one_mul]
end R1

section Centre
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

theorem M4Base.eq_one_or_eq_sq_of_central [Finite H] (h : Cfg.2.1 H V act x s)
  (hirr : ∀ W : Subgroup V, (∀ (g : H) (w : V), w ∈ W -> act g w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (c : H) (hc : ∀ a : H, a * c = c * a) : c = 1 ∨ c = x ^ 2 := by
 obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_inv_of_rational (ModCfg.isRational (M4Base.cfg h)) c)
 have h1 : c⁻¹ = c := by rw [<- hg, hc g, mul_inv_cancel_right]
 have h2 : c * c = 1 := by
  nth_rewrite 1 [<- h1]; exact inv_mul_cancel c
 rcases M4Base.involution_centralizer_cases h h2 (hc x).symm with e | e | e | e
 ·exact Or.inl e
 ·exact Or.inr e
 ·exact (M4Base.false_of_s_central h hirr (e ▸ hc)).elim
 ·exact (M4Base.false_of_s_central (M4Base.swap h) hirr (e ▸ hc)).elim
end Centre

section NormalFour
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

structure M4N (H : Type) [Group H] (V : Type) [CommGroup V] (act : H →* MulAut V)
  (x s : H) : Prop where
 base : Cfg.2.1 H V act x s
 hz : ∀ v : V, act (x ^ 2) v = v⁻¹
 hn : ∀ g : H, g * s * g⁻¹ = s ∨ g * s * g⁻¹ = x ^ 2 * s
theorem M4N.zc (hN : M4N (Cfg := Cfg) H V act x s) (g : H) : g * x ^ 2 = x ^ 2 * g :=
 M4Base.sq_comm_of_act_sq hN.base hN.hz g
theorem M4N.inv (hN : M4N (Cfg := Cfg) H V act x s) : M4N (Cfg := Cfg) H V act x⁻¹ s :=
 {base := M4Base.inv hN.base
  hz := M4Base.act_inv_sq_of_act_sq hN.base hN.hz
  hn := fun g => by
   rw [inv_pow, M4Base.sq_inv hN.base]
   exact hN.hn g }
theorem M4N.swap (hN : M4N (Cfg := Cfg) H V act x s) : M4N (Cfg := Cfg) H V act x (x ^ 2 * s) :=
 {base := M4Base.swap hN.base
  hz := hN.hz
  hn := fun g => by
   have e : g * (x ^ 2 * s) * g⁻¹ = x ^ 2 * (g * s * g⁻¹) := by
    rw [<- mul_assoc, hN.zc g]; simp only [mul_assoc]
   rw [e]; rcases hN.hn g with e1 | e1
   ·left
    rw [e1]
   ·right
    rw [e1] }
theorem M4N.conj_inv_s (hN : M4N (Cfg := Cfg) H V act x s) {g : H} (hg : g * s * g⁻¹ = x ^ 2 * s) :
  g⁻¹ * s * g = x ^ 2 * s := by
 have e1 : g⁻¹ * (x ^ 2 * s) * g = s := by
  rw [<- hg]; group
 have e2 : g⁻¹ * (x ^ 2 * s) * g = x ^ 2 * (g⁻¹ * s * g) := by
  rw [<- mul_assoc, hN.zc g⁻¹]; simp only [mul_assoc]
 rw [e2] at e1
 calc g⁻¹ * s * g = (x ^ 2)⁻¹ * (x ^ 2 * (g⁻¹ * s * g)) := (inv_mul_cancel_left _ _).symm
  _ = x ^ 2 * s := by rw [e1, M4Base.sq_inv hN.base]
theorem M4N.act_s_act_of_commute (hN : M4N (Cfg := Cfg) H V act x s) {c : H} (hc : c * s = s * c) (r : V) :
  act s (act c r) = act c (act s r) := by
 rw [<- act_mul_apply, <- hc, act_mul_apply]
theorem M4N.act_s_act_of_conj (hN : M4N (Cfg := Cfg) H V act x s) {g : H} (hg : g * s * g⁻¹ = x ^ 2 * s)
  (r : V) : act s (act g r) = (act g (act s r))⁻¹ := by
 rw [act_conj_swap, hN.conj_inv_s hg, act_mul_apply, hN.hz, map_inv]
theorem M4N.commute_of_act_eq (hN : M4N (Cfg := Cfg) H V act x s) {r : V} (hr1 : r ≠ 1)
  (hsr : act s r = r ∨ act s r = r⁻¹) {t : H} (ht : act t r = r) : t * s = s * t := by
 have h5 := ModCfg.pow_five (M4Base.cfg hN.base); rcases hN.hn t with e | e
 ·exact mul_inv_eq_iff_eq_mul.mp e
 ·exfalso
  have h1 := hN.act_s_act_of_conj e r; rw [ht] at h1; rcases hsr with e1 | e1
  ·rw [e1, ht] at h1
   exact hr1 (eq_one_of_inv_eq_self_of_pow_five (h5 r) h1.symm)
  ·rw [e1, map_inv, ht, inv_inv] at h1
   exact hr1 (eq_one_of_inv_eq_self_of_pow_five (h5 r) h1)
theorem M4N.stab_eigen [Finite H] [Group.IsSolvable H] (hN : M4N (Cfg := Cfg) H V act x s) {w : V}
  (hw1 : w ≠ 1) (hxw : act x w = w ^ 2) (hsw : act s w = w) {t : H} (ht : act t w = w) :
  t = 1 ∨ t = s :=
 M4Base.eq_one_or_eq_s_of_act_eq_of_commute hN.base hN.hz hw1 hxw hsw ht
  (hN.commute_of_act_eq hw1 (Or.inl hsw) ht)
theorem M4N.conj_of_eigen [Finite H] [Group.IsSolvable H] (hN : M4N (Cfg := Cfg) H V act x s) {c : H}
  (hc : c * s = s * c) {w : V} (hw1 : w ≠ 1) (hxw : act x w = w ^ 2) (hsw : act s w = w) :
  (act x (act c w) = (act c w) ^ 2 -> c * x = x * c) ∧
   (act x (act c w) = (act c w) ^ 3 -> c * x * c⁻¹ = x⁻¹) := by
 have h5 := ModCfg.pow_five (M4Base.cfg hN.base)
 have hsc : act s (act c w) = act c w := by rw [hN.act_s_act_of_commute hc, hsw]
 have hcw1 : act c w ≠ 1 := fun e => hw1 ((map_eq_one_iff (act c) (MulEquiv.injective _)).mp e)
 have hcs : c⁻¹ * s = s * c⁻¹ := by
  calc c⁻¹ * s = c⁻¹ * (s * c) * c⁻¹ := by group
   _ = c⁻¹ * (c * s) * c⁻¹ := by rw [hc]
   _ = s * c⁻¹ := by group
 have hconj : act (c * x * c⁻¹) (act c w) = (act c w) ^ 2 := by
  rw [act_conj_apply, hxw, map_pow]
 refine ⟨fun hx => ?_, fun hx => ?_⟩
 ·have hfix : act (x⁻¹ * (c * x * c⁻¹)) (act c w) = act c w := by
   rw [act_mul_apply, hconj, map_pow, act_inv_eq_cube_of_act_eq_sq (h5 _) hx, <- pow_mul]
   exact pow_six_eq_self (h5 _)
  rcases hN.stab_eigen hcw1 hx hsc hfix with e | e
  ·have e1 : c * x * c⁻¹ = x := (inv_mul_eq_one.mp e).symm
   exact mul_inv_eq_iff_eq_mul.mp e1
  ·exfalso
   have e1 : c * x * c⁻¹ = x * s := inv_mul_eq_iff_eq_mul.mp e
   refine M4Base.false_of_conj_eq_mul_s hN.base hN.hz (o := c⁻¹) hcs ?_
   calc x * c⁻¹ * x⁻¹ = c⁻¹ * (c * x * c⁻¹) * x⁻¹ := by group
    _ = c⁻¹ * (x * s) * x⁻¹ := by rw [e1]
    _ = c⁻¹ * (s * x) * x⁻¹ := by rw [M4Base.s_comm hN.base]
    _ = c⁻¹ * s := by group
 ·have hx' : act x⁻¹ (act c w) = (act c w) ^ 2 := act_inv_eq_sq_of_act_eq_cube (h5 _) hx
  have hfix : act (x * (c * x * c⁻¹)) (act c w) = act c w := by
   rw [act_mul_apply, hconj, map_pow, hx, <- pow_mul]; exact pow_six_eq_self (h5 _)
  rcases hN.inv.stab_eigen hcw1 hx' hsc hfix with e | e
  ·exact eq_inv_of_mul_eq_one_right e
  ·exfalso
   have e1 : c * x * c⁻¹ = x⁻¹ * s := by
    rw [<- e]; group
   have hxi2 : x⁻¹ * x⁻¹ = x ^ 2 := by
    rw [<- M4Base.sq_inv hN.base, pow_two, mul_inv_rev]
   have hcs' : c⁻¹ * (x ^ 2 * s) = x ^ 2 * s * c⁻¹ := by
    rw [<- mul_assoc, hN.zc c⁻¹, mul_assoc, hcs, mul_assoc]
   refine M4Base.false_of_conj_eq_mul_s (M4Base.swap hN.base) hN.hz (o := c⁻¹) hcs' ?_
   calc x * c⁻¹ * x⁻¹ = c⁻¹ * (c * x * c⁻¹) * x⁻¹ := by group
    _ = c⁻¹ * (x⁻¹ * s) * x⁻¹ := by rw [e1]
    _ = c⁻¹ * (x⁻¹ * (s * x⁻¹)) := by simp only [mul_assoc]
    _ = c⁻¹ * (x⁻¹ * (x⁻¹ * s)) := by rw [M4Base.s_comm (M4Base.inv hN.base)]
    _ = c⁻¹ * (x ^ 2 * s) := by rw [<- mul_assoc x⁻¹, hxi2]
theorem M4N.exists_conj_act_eq_of_generic [Finite H] [Group.IsSolvable H] (hN : M4N (Cfg := Cfg) H V act x s)
  {w : V} (hw1 : w ≠ 1) (hxw : act x w = w ^ 2) (hsw : act s w = w⁻¹) {r : V}
  (hsr : act s r = r) (hr2 : act x r ≠ r ^ 2) (hr3 : act x r ≠ r ^ 3) :
  ∃ d : H, d * s * d⁻¹ = x ^ 2 * s ∧ act d w = r ^ 2 := by
 have h5 := ModCfg.pow_five (M4Base.cfg hN.base)
 obtain ⟨d, hd⟩ := ModCfg.exists_act_eq_pow (M4Base.cfg hN.base) (r * w) (l := 2) (by decide)
 rw [map_mul, mul_pow] at hd; have hC : act s (r ^ 2) = r ^ 2 := by rw [map_pow, hsr]
 have hD : act s (w ^ 2) = (w ^ 2)⁻¹ := by rw [map_pow, hsw, inv_pow]
 rcases hN.hn d with e | e
 ·exfalso
  have hdc : d * s = s * d := mul_inv_eq_iff_eq_mul.mp e
  obtain ⟨e1, e2⟩ := eq_of_fixed_inverted h5 (act s)
   (show act s (act d r) = act d r by rw [hN.act_s_act_of_commute hdc, hsr])
   (show act s (act d w) = (act d w)⁻¹ by rw [hN.act_s_act_of_commute hdc, hsw, map_inv])
   hC hD hd
  have hsw' : act (x ^ 2 * s) w = w := by rw [act_mul_apply, hsw, hN.hz, inv_inv]
  have hfix : act (x⁻¹ * d) w = w := by
   rw [act_mul_apply, e2, map_pow, act_inv_eq_cube_of_act_eq_sq (h5 w) hxw, <- pow_mul]
   exact pow_six_eq_self (h5 w)
  rcases hN.swap.stab_eigen hw1 hxw hsw' hfix with e3 | e3
  ·have e4 : d = x := (inv_mul_eq_one.mp e3).symm
   rw [e4] at e1; exact hr2 e1
  ·have e4 : d = x * (x ^ 2 * s) := inv_mul_eq_iff_eq_mul.mp e3
   rw [e4, act_mul_apply, act_mul_apply, hsr, hN.hz, map_inv] at e1; apply hr3
   rw [<- inv_inv (act x r), e1]; exact inv_eq_of_mul_eq_one_right (by rw [<- pow_add]; exact h5 r)
 ·refine ⟨d, e, ?_⟩
  have h1 := eq_of_fixed_inverted h5 (act s)
   (show act s (act d w) = act d w by rw [hN.act_s_act_of_conj e, hsw, map_inv, inv_inv])
   (show act s (act d r) = (act d r)⁻¹ by rw [hN.act_s_act_of_conj e, hsr])
   hC hD (by rw [mul_comm, hd])
  exact h1.1
theorem M4N.stab_pos [Finite H] [Group.IsSolvable H] (hN : M4N (Cfg := Cfg) H V act x s) {r : V}
  (hr1 : r ≠ 1) (hsr : act s r = r) {t : H} (ht : act t r = r) : t = 1 ∨ t = s := by
 have h5 := ModCfg.pow_five (M4Base.cfg hN.base); by_cases hr2 : act x r = r ^ 2
 ·exact hN.stab_eigen hr1 hr2 hsr ht
 by_cases hr3 : act x r = r ^ 3
 ·exact hN.inv.stab_eigen hr1 (act_inv_eq_sq_of_act_eq_cube (h5 r) hr3) hsr ht
 obtain ⟨w, hw1, hxw, hsw⟩ := M4Base.exists_eigen_neg_of_act_sq hN.base hN.hz
 obtain ⟨d, hds, hdw⟩ := hN.exists_conj_act_eq_of_generic hw1 hxw hsw hsr hr2 hr3
 have hsw' : act (x ^ 2 * s) w = w := by rw [act_mul_apply, hsw, hN.hz, inv_inv]
 have hfix : act (d⁻¹ * t * d) w = w := by
  rw [act_mul_apply, act_mul_apply, hdw, map_pow, ht]; exact act_inv_apply_eq hdw
 rcases hN.swap.stab_eigen hw1 hxw hsw' hfix with e | e
 ·left
  have e1 : t = d * (d⁻¹ * t * d) * d⁻¹ := by group
  rw [e1, e, mul_one, mul_inv_cancel]
 ·right
  have e1 : t = d * (d⁻¹ * t * d) * d⁻¹ := by group
  have e2 : d * (x ^ 2 * s) * d⁻¹ = x ^ 2 * (d * s * d⁻¹) := by
   rw [<- mul_assoc, hN.zc d]; simp only [mul_assoc]
  rw [e1, e, e2, hds, <- mul_assoc, M4Base.sq_mul_sq hN.base, one_mul]
theorem M4N.exists_commute_act_eq_of_generic [Finite H] [Group.IsSolvable H]
  (hN : M4N (Cfg := Cfg) H V act x s) {r r' : V} (hsr : act s r = r) (hr2 : act x r ≠ r ^ 2)
  (hr3 : act x r ≠ r ^ 3) (hsr' : act s r' = r') (hr2' : act x r' ≠ r' ^ 2)
  (hr3' : act x r' ≠ r' ^ 3) : ∃ c : H, c * s = s * c ∧ act c r = r' := by
 have h5 := ModCfg.pow_five (M4Base.cfg hN.base)
 obtain ⟨w, hw1, hxw, hsw⟩ := M4Base.exists_eigen_neg_of_act_sq hN.base hN.hz
 obtain ⟨d, hds, hdw⟩ := hN.exists_conj_act_eq_of_generic hw1 hxw hsw hsr hr2 hr3
 obtain ⟨d', hds', hdw'⟩ := hN.exists_conj_act_eq_of_generic hw1 hxw hsw hsr' hr2' hr3'
 refine ⟨d' * d⁻¹, ?_, ?_⟩
 ·have e1 : d' * d⁻¹ * s * (d' * d⁻¹)⁻¹ = d' * (d⁻¹ * s * d) * d'⁻¹ := by group
  have e2 : d' * (x ^ 2 * s) * d'⁻¹ = x ^ 2 * (d' * s * d'⁻¹) := by
   rw [<- mul_assoc, hN.zc d']; simp only [mul_assoc]
  have e3 : d' * d⁻¹ * s * (d' * d⁻¹)⁻¹ = s := by
   rw [e1, hN.conj_inv_s hds, e2, hds', <- mul_assoc, M4Base.sq_mul_sq hN.base, one_mul]
  exact mul_inv_eq_iff_eq_mul.mp e3
 ·have e1 : act (d' * d⁻¹) (r ^ 2) = r' ^ 2 := by
   rw [act_mul_apply, act_inv_apply_eq hdw, hdw']
  rw [map_pow] at e1
  calc act (d' * d⁻¹) r = ((act (d' * d⁻¹) r) ^ 2) ^ 3 := by
        rw [<- pow_mul]; exact (pow_six_eq_self (h5 _)).symm
   _ = (r' ^ 2) ^ 3 := by rw [e1]
   _ = r' := by
     rw [<- pow_mul]; exact pow_six_eq_self (h5 _)
end NormalFour

section NormalFourThree
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

def signNormalizer (x s : H) : Subgroup H where
 carrier := {n | n * s = s * n ∧ (n * x * n⁻¹ = x ∨ n * x * n⁻¹ = x⁻¹)}
 one_mem' := ⟨by rw [one_mul, mul_one], Or.inl (by group)⟩
 mul_mem' := fun {a b} ha hb => by
  refine ⟨by rw [mul_assoc, hb.1, <- mul_assoc, ha.1, mul_assoc], ?_⟩
  have e : a * b * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group
  have e' : a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ := by group
  rw [e]; rcases hb.2 with hb2 | hb2 <;> rcases ha.2 with ha2 | ha2
  ·left
   rw [hb2, ha2]
  ·right
   rw [hb2, ha2]
  ·right
   rw [hb2, e', ha2]
  ·left
   rw [hb2, e', ha2, inv_inv]
 inv_mem' := fun {a} ha => by
  refine ⟨?_, ?_⟩
  ·calc a⁻¹ * s = a⁻¹ * (s * a) * a⁻¹ := by group
    _ = a⁻¹ * (a * s) * a⁻¹ := by rw [ha.1]
    _ = s * a⁻¹ := by group
  ·rcases ha.2 with ha2 | ha2
   ·left
    calc a⁻¹ * x * a⁻¹⁻¹ = a⁻¹ * (a * x * a⁻¹) * a := by rw [ha2, inv_inv]
     _ = x := by group
   ·right
    have e : a⁻¹ * x⁻¹ * a = x := by
     calc a⁻¹ * x⁻¹ * a = a⁻¹ * (a * x * a⁻¹) * a := by rw [ha2]
      _ = x := by group
    calc a⁻¹ * x * a⁻¹⁻¹ = (a⁻¹ * x⁻¹ * a)⁻¹ := by group
     _ = x⁻¹ := by rw [e]
theorem exists_inv_mul_mem_of_card_lt {G : Type*} [Group G] [Finite G] (C N : Subgroup G)
  (hNC : N ≤ C) (hcard : Nat.card C < 4 * Nat.card N) {a b c d : G} (ha : a ∈ C) (hb : b ∈ C)
  (hc : c ∈ C) (hd : d ∈ C) :
  a⁻¹ * b ∈ N ∨ a⁻¹ * c ∈ N ∨ a⁻¹ * d ∈ N ∨ b⁻¹ * c ∈ N ∨ b⁻¹ * d ∈ N ∨ c⁻¹ * d ∈ N := by
 by_contra hcon
 push Not at hcon
 obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcon
 obtain ⟨sel, hsel⟩ : ∃ sel : Bool -> Bool -> G,
   sel = fun p q => cond p (cond q a b) (cond q c d) := ⟨_, rfl⟩
 have hselC : ∀ p q, sel p q ∈ C := by
  intro p q; rw [hsel]
  cases p <;> cases q <;> assumption
 have hinj : Function.Injective (fun t : (Bool × Bool) × N =>
   (⟨sel t.1.1 t.1.2 * (t.2 : G), C.mul_mem (hselC _ _) (hNC t.2.2)⟩ : C)) := by
  rintro ⟨⟨p, q⟩, n⟩ ⟨⟨p', q'⟩, n'⟩ ht
  have ht' : sel p q * (n : G) = sel p' q' * (n' : G) := congrArg Subtype.val ht
  have hm : (sel p q)⁻¹ * sel p' q' ∈ N := by
   have e : (sel p q)⁻¹ * sel p' q' = (n : G) * (n' : G)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, <- mul_assoc, ht', mul_inv_cancel_right]
   rw [e]; exact N.mul_mem n.2 (N.inv_mem n'.2)
  have hm' : (sel p' q')⁻¹ * sel p q ∈ N := by
   have := N.inv_mem hm; rwa [mul_inv_rev, inv_inv] at this
  have hsame : sel p q = sel p' q' -> n = n' := fun e => by
   rw [e] at ht'; exact Subtype.ext (mul_left_cancel ht')
  rw [hsel] at hm hm' hsame
  cases p <;> cases q <;> cases p' <;> cases q' <;>
   first
   | exact congrArg _ (hsame rfl)
   | exact absurd hm h1
   | exact absurd hm h2
   | exact absurd hm h3
   | exact absurd hm h4
   | exact absurd hm h5
   | exact absurd hm h6
   | exact absurd hm' h1
   | exact absurd hm' h2
   | exact absurd hm' h3
   | exact absurd hm' h4
   | exact absurd hm' h5
   | exact absurd hm' h6
 have hle := Nat.card_le_card_of_injective _ hinj
 have hb2 : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
 rw [Nat.card_prod, Nat.card_prod, hb2] at hle; omega
theorem M4Base.eq_one_of_pow_three_of_commute [Finite H] (h : Cfg.2.1 H V act x s) {w : H}
  (hw3 : w ^ 3 = 1) (hwx : w * x = x * w) : w = 1 := by
 have h8 : w ^ 8 = 1 := by
  have h1 := pow_card_eq_one' (G := Subgroup.centralizer ({x} : Set H))
   (x := ⟨w, Subgroup.mem_centralizer_singleton_iff.mpr hwx⟩)
  rw [(M4Base.hc h)] at h1; exact congrArg Subtype.val h1
 have hd : orderOf w ∣ Nat.gcd 8 3 :=
  Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h8) (orderOf_dvd_of_pow_eq_one hw3)
 rw [show Nat.gcd 8 3 = 1 by norm_num] at hd
 exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
theorem M4Base.not_normalize_of_pow_three [Finite H] (h : Cfg.2.1 H V act x s) {u : H}
  (hu3 : u ^ 3 = 1) (hu1 : u ≠ 1) : ¬ u * x = x * u ∧ ¬ u * x * u⁻¹ = x⁻¹ := by
 refine ⟨fun e => hu1 (M4Base.eq_one_of_pow_three_of_commute h hu3 e), fun e => ?_⟩
 have e2 : (u * u) * x = x * (u * u) := by
  have e3 : u * u * x * (u * u)⁻¹ = x := by
   calc u * u * x * (u * u)⁻¹ = u * (u * x * u⁻¹) * u⁻¹ := by
         rw [mul_inv_rev]; simp only [mul_assoc]
    _ = u * x⁻¹ * u⁻¹ := by rw [e]
    _ = (u * x * u⁻¹)⁻¹ := by group
    _ = x := by rw [e, inv_inv]
  exact mul_inv_eq_iff_eq_mul.mp e3
 have e4 : (u * u) ^ 3 = 1 := by
  rw [<- pow_two, <- pow_mul, mul_comm, pow_mul, hu3, one_pow]
 have e5 := M4Base.eq_one_of_pow_three_of_commute h e4 e2; apply hu1; have h3 := hu3
 rw [pow_succ, pow_two, e5, one_mul] at h3; exact h3
theorem M4N.commute_of_pow_three (hN : M4N (Cfg := Cfg) H V act x s) {u : H} (hu3 : u ^ 3 = 1) :
  u * s = s * u := by
 rcases hN.hn u with e | e
 ·exact mul_inv_eq_iff_eq_mul.mp e
 ·exfalso
  have e2 : ∀ t : H, u * (x ^ 2 * t) * u⁻¹ = x ^ 2 * (u * t * u⁻¹) := by
   intro t; rw [<- mul_assoc, hN.zc u]; simp only [mul_assoc]
  have a1 : u * (x ^ 2 * s) * u⁻¹ = s := by
   rw [e2, e, <- mul_assoc, M4Base.sq_mul_sq hN.base, one_mul]
  have e3 : u * (u * (u * s * u⁻¹) * u⁻¹) * u⁻¹ = x ^ 2 * s := by
   rw [e, a1, e]
  have e4 : u * (u * (u * s * u⁻¹) * u⁻¹) * u⁻¹ = s := by
   calc u * (u * (u * s * u⁻¹) * u⁻¹) * u⁻¹ = u ^ 3 * s * (u ^ 3)⁻¹ := by
         rw [pow_succ, pow_two, mul_inv_rev, mul_inv_rev]; simp only [mul_assoc]
    _ = s := by rw [hu3, one_mul, inv_one, mul_one]
  rw [e4] at e3; exact M4Base.sq_ne_one hN.base (mul_eq_right.mp e3.symm)
theorem M4N.act_three_generic [Finite H] [Group.IsSolvable H] (hN : M4N (Cfg := Cfg) H V act x s) {u : H}
  (hu3 : u ^ 3 = 1) (hu1 : u ≠ 1) {w : V} (hw1 : w ≠ 1) (hsw : act s w = w)
  (hxw : act x w = w ^ 2 ∨ act x w = w ^ 3) :
  act x (act u w) ≠ (act u w) ^ 2 ∧ act x (act u w) ≠ (act u w) ^ 3 := by
 have h5 := ModCfg.pow_five (M4Base.cfg hN.base); have hus := hN.commute_of_pow_three hu3
 obtain ⟨hn1, hn2⟩ := M4Base.not_normalize_of_pow_three hN.base hu3 hu1; rcases hxw with hxw | hxw
 ·obtain ⟨c1, c2⟩ := hN.conj_of_eigen hus hw1 hxw hsw
  exact ⟨fun e => hn1 (c1 e), fun e => hn2 (c2 e)⟩
 ·obtain ⟨c1, c2⟩ := hN.inv.conj_of_eigen hus hw1
   (act_inv_eq_sq_of_act_eq_cube (h5 w) hxw) hsw
  refine ⟨fun e => ?_, fun e => ?_⟩
  ·have e1 := c2 (act_inv_eq_cube_of_act_eq_sq (h5 _) e)
   rw [inv_inv] at e1; apply hn2
   calc u * x * u⁻¹ = (u * x⁻¹ * u⁻¹)⁻¹ := by group
    _ = x⁻¹ := by rw [e1]
  ·have e1 := c1 (act_inv_eq_sq_of_act_eq_cube (h5 _) e)
   apply hn1
   calc u * x = x * (x⁻¹ * u) * x := by group
    _ = x * (u * x⁻¹) * x := by rw [e1]
    _ = x * u := by group
theorem M4N.exists_commute_act_eq [Finite H] [Group.IsSolvable H] (hN : M4N (Cfg := Cfg) H V act x s) {u : H}
  (hu3 : u ^ 3 = 1) (hu1 : u ≠ 1) {w : V} (hw1 : w ≠ 1) (hxw : act x w = w ^ 2)
  (hsw : act s w = w) {r : V} (hr1 : r ≠ 1) (hsr : act s r = r) :
  ∃ c : H, c * s = s * c ∧ act c w = r := by
 have hus := hN.commute_of_pow_three hu3
 have husi : u⁻¹ * s = s * u⁻¹ := by
  calc u⁻¹ * s = u⁻¹ * (s * u) * u⁻¹ := by group
   _ = u⁻¹ * (u * s) * u⁻¹ := by rw [hus]
   _ = s * u⁻¹ := by group
 obtain ⟨g1, g2⟩ := hN.act_three_generic hu3 hu1 hw1 hsw (Or.inl hxw)
 have hsuw : act s (act u w) = act u w := by rw [hN.act_s_act_of_commute hus, hsw]
 by_cases hr : act x r = r ^ 2 ∨ act x r = r ^ 3
 ·obtain ⟨g3, g4⟩ := hN.act_three_generic hu3 hu1 hr1 hsr hr
  have hsur : act s (act u r) = act u r := by rw [hN.act_s_act_of_commute hus, hsr]
  obtain ⟨c, hc, hcw⟩ := hN.exists_commute_act_eq_of_generic hsuw g1 g2 hsur g3 g4
  refine ⟨u⁻¹ * c * u, ?_, ?_⟩
  ·rw [mul_assoc, mul_assoc, hus, <- mul_assoc c, hc, mul_assoc, <- mul_assoc, husi]
   simp only [mul_assoc]
  ·rw [act_mul_apply, act_mul_apply, hcw]
   exact act_inv_apply_eq rfl
 ·push Not at hr
  obtain ⟨c, hc, hcw⟩ := hN.exists_commute_act_eq_of_generic hsuw g1 g2 hsr hr.1 hr.2
  refine ⟨c * u, ?_, ?_⟩
  ·rw [mul_assoc, hus, <- mul_assoc, hc, mul_assoc]
  ·rw [act_mul_apply, hcw]
theorem M4N.exists_commute_conj_inv [Finite H] [Group.IsSolvable H] (hN : M4N (Cfg := Cfg) H V act x s)
  {u : H} (hu3 : u ^ 3 = 1) (hu1 : u ≠ 1) : ∃ g : H, g * s = s * g ∧ g * x * g⁻¹ = x⁻¹ := by
 have h5 := ModCfg.pow_five (M4Base.cfg hN.base)
 obtain ⟨w, hw1, hxw, hsw⟩ := M4Base.exists_eigen_pos_of_act_sq hN.base hN.hz
 obtain ⟨y, hy1, hxy, hsy⟩ := M4Base.exists_eigen_pos_of_act_sq hN.inv.base hN.inv.hz
 obtain ⟨c, hc, hcw⟩ := hN.exists_commute_act_eq hu3 hu1 hw1 hxw hsw hy1 hsy
 refine ⟨c, hc, (hN.conj_of_eigen hc hw1 hxw hsw).2 ?_⟩; rw [hcw]
 exact act_eq_cube_of_act_inv_eq_sq (h5 y) hxy
theorem M4N.mem_zpowers_of_eigen [Finite H] [Group.IsSolvable H] (hN : M4N (Cfg := Cfg) H V act x s) {u : H}
  (hu3 : u ^ 3 = 1) (hu1 : u ≠ 1) {w : V} (hw1 : w ≠ 1) (hxw : act x w = w ^ 2)
  (hsw : act s w = w) {p : V} (hxp : act x p = p ^ 2) (hsp : act s p = p) :
  p ∈ Subgroup.zpowers w := by
 by_cases hp1 : p = 1
 ·rw [hp1]
  exact Subgroup.one_mem _
 obtain ⟨c, hc, hcw⟩ := hN.exists_commute_act_eq hu3 hu1 hw1 hxw hsw hp1 hsp
 have hcx := (hN.conj_of_eigen hc hw1 hxw hsw).1 (by rw [hcw]; exact hxp)
 obtain ⟨i, -, e | e⟩ := M4Base.mem_centralizer_cases hN.base hcx
 ·rw [<- hcw, e, act_pow_eq act hxw i]
  exact Subgroup.npow_mem_zpowers w _
 ·rw [<- hcw, e, act_mul_apply, hsw, act_pow_eq act hxw i]
  exact Subgroup.npow_mem_zpowers w _
theorem M4N.card_fix_le [Finite H] [Group.IsSolvable H] [Finite V] (hN : M4N (Cfg := Cfg) H V act x s)
  {u : H} (hu3 : u ^ 3 = 1) (hu1 : u ≠ 1) : Nat.card (fixSub (act s)) ≤ 25 := by
 have h5 := ModCfg.pow_five (M4Base.cfg hN.base)
 obtain ⟨w, hw1, hxw, hsw⟩ := M4Base.exists_eigen_pos_of_act_sq hN.base hN.hz
 obtain ⟨y, hy1, hxy, hsy⟩ := M4Base.exists_eigen_pos_of_act_sq hN.inv.base hN.inv.hz
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 have ho : ∀ v : V, v ≠ 1 -> Nat.card (Subgroup.zpowers v) = 5 := fun v hv => by
  rw [Nat.card_zpowers, orderOf_eq_prime (h5 v) hv]
 have hwle : Subgroup.zpowers w ≤ fixSub (act s) := Subgroup.zpowers_le.mpr hsw
 have hyle : Subgroup.zpowers y ≤ fixSub (act s) := Subgroup.zpowers_le.mpr hsy
 have hsurj : Function.Surjective (fun t : Subgroup.zpowers w × Subgroup.zpowers y =>
   (⟨(t.1 : V) * (t.2 : V), (fixSub (act s)).mul_mem (hwle t.1.2) (hyle t.2.2)⟩ :
    fixSub (act s))) := by
  rintro ⟨r, hr⟩; have hsr : act s r = r := hr
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_two_three_decomposition h5 (e := act x)
   (M4Base.act_act_of_act_sq hN.base hN.hz) r
  have hsx : ∀ v : V, act x (act s v) = act s (act x v) := fun v => by
   rw [<- act_mul_apply, <- M4Base.s_comm hN.base, act_mul_apply]
  obtain ⟨e1, e2⟩ := eq_of_mul_eq_mul_of_disjoint (((act x).toMonoidHom.eqLocus (powMonoidHom 2))) (((act x).toMonoidHom.eqLocus (powMonoidHom 3)))
   (fun v hv2 hv3 => eq_one_of_pow_eq_pow_of_pow_five (h5 v) (m := 2) (n := 3) (by decide)
    (hv2.symm.trans hv3))
   (show act s p ∈ ((act x).toMonoidHom.eqLocus (powMonoidHom 2)) by
    change act x (act s p) = (act s p) ^ 2
    rw [hsx, hp, map_pow])
   (show p ∈ ((act x).toMonoidHom.eqLocus (powMonoidHom 2)) from hp)
   (show act s q ∈ ((act x).toMonoidHom.eqLocus (powMonoidHom 3)) by
    change act x (act s q) = (act s q) ^ 3
    rw [hsx, hq, map_pow])
   (show q ∈ ((act x).toMonoidHom.eqLocus (powMonoidHom 3)) from hq)
   (by rw [<- map_mul, <- hpq, hsr])
  have hpm := hN.mem_zpowers_of_eigen hu3 hu1 hw1 hxw hsw hp e1
  have hqm := hN.inv.mem_zpowers_of_eigen hu3 hu1 hy1 hxy hsy
   (act_inv_eq_sq_of_act_eq_cube (h5 q) hq) e2
  exact ⟨(⟨p, hpm⟩, ⟨q, hqm⟩), Subtype.ext hpq.symm⟩
 have hle := Nat.card_le_card_of_surjective _ hsurj; rw [Nat.card_prod, ho w hw1, ho y hy1] at hle
 exact hle
theorem M4N.card_centralizer_le [Finite H] [Group.IsSolvable H] [Finite V]
  (hN : M4N (Cfg := Cfg) H V act x s) {u : H} (hu3 : u ^ 3 = 1) (hu1 : u ≠ 1) :
  Nat.card (Subgroup.centralizer ({s} : Set H)) ≤ 48 := by
 obtain ⟨w, hw1, hxw, hsw⟩ := M4Base.exists_eigen_pos_of_act_sq hN.base hN.hz
 have hmem : ∀ g : H, g ∈ Subgroup.centralizer ({s} : Set H) ↔ g * s = s * g := fun g =>
  Subgroup.mem_centralizer_singleton_iff
 have hcount := card_eq_card_orbit_mul_two act (Subgroup.centralizer ({s} : Set H)) (w := w)
  (σ := s) ((hmem s).mpr rfl) (M4Base.s_ne_one hN.base) hsw
  (fun t _ ht => hN.stab_pos hw1 hsw ht) (fun v => v ∈ fixSub (act s) ∧ v ≠ 1)
  (fun g hg => ⟨by
   change act s (act g w) = act g w
   rw [hN.act_s_act_of_commute ((hmem g).mp hg), hsw],
   fun e => hw1 ((map_eq_one_iff (act g) (MulEquiv.injective _)).mp e)⟩)
  (fun v hv => by
   obtain ⟨c, hc, hcw⟩ := hN.exists_commute_act_eq hu3 hu1 hw1 hxw hsw hv.2 hv.1
   exact ⟨c, (hmem c).mpr hc, hcw⟩)
 have h1 := card_subtype_mem_ne_one (fixSub (act s)); have h2 := hN.card_fix_le hu3 hu1; omega
theorem M4N.card_signNormalizer_ge [Finite H] [Group.IsSolvable H] (hN : M4N (Cfg := Cfg) H V act x s)
  {u : H} (hu3 : u ^ 3 = 1) (hu1 : u ≠ 1) : 16 ≤ Nat.card (signNormalizer x s) := by
 obtain ⟨g, hgs, hgx⟩ := hN.exists_commute_conj_inv hu3 hu1
 have hle : Subgroup.centralizer ({x} : Set H) ≤ signNormalizer x s := by
  intro a ha; have hax : a * x = x * a := Subgroup.mem_centralizer_singleton_iff.mp ha
  refine ⟨?_, Or.inl (mul_inv_eq_iff_eq_mul.mpr hax)⟩
  obtain ⟨i, -, e | e⟩ := M4Base.mem_centralizer_cases hN.base hax
  ·rw [e]
   exact (M4Base.s_comm_pow hN.base i).symm
  ·rw [e, mul_assoc, M4Base.s_mul_s hN.base, <- mul_assoc, M4Base.s_comm_pow hN.base i,
    mul_assoc, M4Base.s_mul_s hN.base]
 have hdvd := Subgroup.card_dvd_of_le hle; rw [(M4Base.hc hN.base)] at hdvd
 have hne : Nat.card (signNormalizer x s) ≠ 8 := by
  intro e; have heq := Subgroup.eq_of_le_of_card_ge hle (by rw [e, (M4Base.hc hN.base)])
  have hg : g ∈ Subgroup.centralizer ({x} : Set H) := by
   rw [heq]; exact ⟨hgs, Or.inr hgx⟩
  have hgx' : g * x * g⁻¹ = x :=
   mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_singleton_iff.mp hg)
  rw [hgx] at hgx'; apply M4Base.sq_ne_one hN.base; rw [pow_two]; nth_rewrite 1 [<- hgx']
  exact inv_mul_cancel x
 have hpos : 0 < Nat.card (signNormalizer x s) := Nat.card_pos; omega
theorem M4N.mem_coset_signNormalizer [Finite H] [Group.IsSolvable H] [Finite V]
  (hN : M4N (Cfg := Cfg) H V act x s) {u : H} (hu3 : u ^ 3 = 1) (hu1 : u ≠ 1) {c : H}
  (hc : c * s = s * c) :
  c ∈ signNormalizer x s ∨ u⁻¹ * c ∈ signNormalizer x s ∨ u * c ∈ signNormalizer x s := by
 have hus := hN.commute_of_pow_three hu3
 have hmem : ∀ g : H, g ∈ Subgroup.centralizer ({s} : Set H) ↔ g * s = s * g := fun g =>
  Subgroup.mem_centralizer_singleton_iff
 have hNC : signNormalizer x s ≤ Subgroup.centralizer ({s} : Set H) :=
  fun n hn => (hmem n).mpr hn.1
 have h48 := hN.card_centralizer_le hu3 hu1; have h16 := hN.card_signNormalizer_ge hu3 hu1
 obtain ⟨hn1, hn2⟩ := M4Base.not_normalize_of_pow_three hN.base hu3 hu1
 have huN : u ∉ signNormalizer x s := by
  rintro ⟨-, e | e⟩
  ·exact hn1 (mul_inv_eq_iff_eq_mul.mp e)
  ·exact hn2 e
 have huiC : u⁻¹ ∈ Subgroup.centralizer ({s} : Set H) :=
  (Subgroup.centralizer ({s} : Set H)).inv_mem ((hmem u).mpr hus)
 have huu : u⁻¹ = u * u := by
  apply inv_eq_of_mul_eq_one_right; rw [<- hu3, pow_succ, pow_two, mul_assoc]
 rcases exists_inv_mul_mem_of_card_lt _ _ hNC (by omega)
  (Subgroup.one_mem _) ((hmem u).mpr hus) huiC ((hmem c).mpr hc) with h | h | h | h | h | h
 ·rw [inv_one, one_mul] at h
  exact absurd h huN
 ·rw [inv_one, one_mul] at h
  exact absurd ((signNormalizer x s).inv_mem_iff.mp h) huN
 ·rw [inv_one, one_mul] at h
  exact Or.inl h
 ·have e : u⁻¹ * u⁻¹ = u := by rw [<- mul_inv_rev, <- huu, inv_inv]
  rw [e] at h; exact absurd h huN
 ·exact Or.inr (Or.inl h)
 ·rw [inv_inv] at h
  exact Or.inr (Or.inr h)
end NormalFourThree

section NormalFourEnd
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

theorem M4N.false_of_pow_three [Finite H] [Group.IsSolvable H] [Finite V] (hN : M4N (Cfg := Cfg) H V act x s)
  {u : H} (hu3 : u ^ 3 = 1) (hu1 : u ≠ 1) : False := by
 have hb := hN.base; have h5 := ModCfg.pow_five (M4Base.cfg hb); have hzz := M4Base.sq_mul_sq hb
 have hss := M4Base.s_mul_s hb; have hus := hN.commute_of_pow_three hu3
 obtain ⟨hn1, hn2⟩ := M4Base.not_normalize_of_pow_three hb hu3 hu1
 obtain ⟨N, hNdef⟩ : ∃ N : Subgroup H, N = signNormalizer x s := ⟨_, rfl⟩
 have hmemN : ∀ n : H, n ∈ N ↔ n * s = s * n ∧ (n * x * n⁻¹ = x ∨ n * x * n⁻¹ = x⁻¹) :=
  fun n => by
   rw [hNdef]; exact Iff.rfl
 have huN : u ∉ N := by
  intro h; rcases ((hmemN u).mp h).2 with e | e
  ·exact hn1 (mul_inv_eq_iff_eq_mul.mp e)
  ·exact hn2 e
 have huiN : u⁻¹ ∉ N := fun h => huN (N.inv_mem_iff.mp h)
 have huu : u⁻¹ = u * u := by
  apply inv_eq_of_mul_eq_one_right; rw [<- hu3, pow_succ, pow_two, mul_assoc]
 have huiui : u⁻¹ * u⁻¹ = u := by rw [<- mul_inv_rev, <- huu, inv_inv]
 have hcos : ∀ c : H, c * s = s * c -> c ∈ N ∨ u⁻¹ * c ∈ N ∨ u * c ∈ N := fun c hc => by
  rw [hNdef]; exact hN.mem_coset_signNormalizer hu3 hu1 hc
 have hNs : ∀ n ∈ N, n * s = s * n := fun n hn => ((hmemN n).mp hn).1
 have hxN : x ∈ N := (hmemN x).mpr ⟨(M4Base.s_comm hb).symm, Or.inl (by group)⟩
 have hsN : s ∈ N := (hmemN s).mpr ⟨rfl, Or.inl (by
  rw [M4Base.s_comm hb, mul_inv_cancel_right])⟩
 have hzN : x ^ 2 ∈ N := N.pow_mem hxN 2; have hzu : x ^ 2 * u = u * x ^ 2 := (hN.zc u).symm
 obtain ⟨q, hqs, hqu⟩ := exists_commute_conj_inv_of_rational (ModCfg.isRational (M4Base.cfg hb))
  (show Commute u s from hus) (a := 1) (b := 1) (by rw [pow_one]; exact hu3)
  (by rw [pow_one]; exact (M4Base.hs2 hb))
 obtain ⟨n₀, hn₀N, hn₀u⟩ : ∃ n₀ ∈ N, n₀ * u * n₀⁻¹ = u⁻¹ := by
  rcases hcos q hqs with h | h | h
  ·exact ⟨q, h, hqu⟩
  ·refine ⟨u⁻¹ * q, h, ?_⟩
   calc u⁻¹ * q * u * (u⁻¹ * q)⁻¹ = u⁻¹ * (q * u * q⁻¹) * u := by group
    _ = u⁻¹ := by rw [hqu, inv_mul_cancel_right]
  ·refine ⟨u * q, h, ?_⟩
   calc u * q * u * (u * q)⁻¹ = u * (q * u * q⁻¹) * u⁻¹ := by group
    _ = u⁻¹ := by rw [hqu, mul_inv_cancel, one_mul]
 obtain ⟨P, hP⟩ : ∃ P : H -> Prop, ∀ n : H, P n ↔ ∃ m ∈ N, n * u = u * m :=
  ⟨fun n => ∃ m ∈ N, n * u = u * m, fun _ => Iff.rfl⟩
 have hPmul : ∀ a b : H, P a -> P b -> P (a * b) := by
  intro a b ha hb'; obtain ⟨m, hm, e⟩ := (hP a).mp ha; obtain ⟨m', hm', e'⟩ := (hP b).mp hb'
  exact (hP _).mpr ⟨m * m', N.mul_mem hm hm', by
   rw [mul_assoc, e', <- mul_assoc, e, mul_assoc]⟩
 have hPinv : ∀ a : H, P a -> P a⁻¹ := by
  intro a ha; obtain ⟨m, hm, e⟩ := (hP a).mp ha; refine (hP _).mpr ⟨m⁻¹, N.inv_mem hm, ?_⟩
  calc a⁻¹ * u = a⁻¹ * (u * m) * m⁻¹ := by group
   _ = a⁻¹ * (a * u) * m⁻¹ := by rw [e]
   _ = u * m⁻¹ := by group
 have hPs : P s := (hP s).mpr ⟨s, hsN, hus.symm⟩
 have hPz : P (x ^ 2) := (hP _).mpr ⟨x ^ 2, hzN, hzu⟩
 have hnP₀ : ¬ P n₀ := by
  intro h; obtain ⟨m, hm, e⟩ := (hP n₀).mp h
  have e1 : n₀ * u = u⁻¹ * n₀ := mul_inv_eq_iff_eq_mul.mp hn₀u; apply huiN
  have e2 : u⁻¹ = n₀ * m⁻¹ := by
   rw [huu]
   calc u * u = u * (u * m) * m⁻¹ := by group
    _ = u * (n₀ * u) * m⁻¹ := by rw [e]
    _ = u * (u⁻¹ * n₀) * m⁻¹ := by rw [e1]
    _ = n₀ * m⁻¹ := by group
  rw [e2]; exact N.mul_mem hn₀N (N.inv_mem hm)
 have hD : ∀ n ∈ N, P n ∨ ∃ m ∈ N, n * u = u⁻¹ * m := by
  intro n hn
  have hc : n * u * s = s * (n * u) := by
   rw [mul_assoc, hus, <- mul_assoc, hNs n hn, mul_assoc]
  rcases hcos (n * u) hc with h | h | h
  ·exfalso
   apply huN; have e : u = n⁻¹ * (n * u) := by group
   rw [e]; exact N.mul_mem (N.inv_mem hn) h
  ·exact Or.inl ((hP n).mpr ⟨u⁻¹ * (n * u), h, (mul_inv_cancel_left _ _).symm⟩)
  ·exact Or.inr ⟨u * (n * u), h, (inv_mul_cancel_left _ _).symm⟩
 have hQ : ∀ n ∈ N, ¬ P n -> ∃ m ∈ N, n * u⁻¹ = u * m := by
  intro n hn hnP; obtain ⟨m, hm, e⟩ := (hD n hn).resolve_left hnP
  have e0 : n * u⁻¹ = u⁻¹ * (m * u) := by
   rw [huu, <- mul_assoc, e, huu]; simp only [mul_assoc]
  rcases hD m hm with h | ⟨m', hm', e'⟩
  ·exfalso
   obtain ⟨m', hm', e'⟩ := (hP m).mp h; rw [e', inv_mul_cancel_left] at e0; apply huiN
   have e1 : u⁻¹ = n⁻¹ * m' := by rw [<- e0, inv_mul_cancel_left]
   rw [e1]; exact N.mul_mem (N.inv_mem hn) hm'
  ·refine ⟨m', hm', ?_⟩
   rw [e0, e', <- mul_assoc, huiui]
 have hQQ : ∀ a ∈ N, ∀ b ∈ N, ¬ P a -> ¬ P b -> P (a * b) := by
  intro a ha b hb' hPa hPb; obtain ⟨m, hm, e⟩ := (hD b hb').resolve_left hPb
  obtain ⟨m', hm', e'⟩ := hQ a ha hPa
  exact (hP _).mpr ⟨m' * m, N.mul_mem hm' hm, by
   rw [mul_assoc, e, <- mul_assoc, e', mul_assoc]⟩
 obtain ⟨w, hw1, hxw, hsw⟩ := M4Base.exists_eigen_pos_of_act_sq hb hN.hz
 have hx3 : x ^ 3 = x⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [<- pow_succ]; exact M4Base.pow_four hb
 have hnPx : ¬ P x := by
  intro h; obtain ⟨m, hm, e⟩ := (hP x).mp h
  have hmeq : m = u⁻¹ * x * u := by rw [mul_assoc, e, inv_mul_cancel_left]
  rcases ((hmemN m).mp hm).2 with hmx | hmx
  ·
   have hui3 : u⁻¹ ^ 3 = 1 := by rw [inv_pow, hu3, inv_one]
   obtain ⟨g1, g2⟩ := hN.act_three_generic hui3 (fun e1 => hu1 (inv_eq_one.mp e1)) hw1 hsw
    (Or.inl hxw)
   obtain ⟨r, hr⟩ : ∃ r : V, r = act u⁻¹ w := ⟨_, rfl⟩; rw [<- hr] at g1 g2
   have hr1 : r ≠ 1 := fun e1 => hw1 (by
    rw [hr] at e1
    exact (map_eq_one_iff (act u⁻¹) (MulEquiv.injective _)).mp e1)
   have hsr : act s r = r := by
    have husi : u⁻¹ * s = s * u⁻¹ := by
     calc u⁻¹ * s = u⁻¹ * (s * u) * u⁻¹ := by group
      _ = u⁻¹ * (u * s) * u⁻¹ := by rw [hus]
      _ = s * u⁻¹ := by group
    rw [hr, hN.act_s_act_of_commute husi, hsw]
   have hmr : act m r = r ^ 2 := by
    rw [hmeq, hr, act_mul_apply, act_mul_apply, <- act_mul_apply act u, mul_inv_cancel,
     act_one_apply, hxw, map_pow]
   obtain ⟨i, hi, e1 | e1⟩ := M4Base.mem_centralizer_cases hb (mul_inv_eq_iff_eq_mul.mp hmx)
   all_goals
    have hir : act (x ^ i) r = r ^ 2 := by
     first
     | rw [<- e1]; exact hmr
     | rw [e1, act_mul_apply, hsr] at hmr; exact hmr
    interval_cases i
    ·rw [pow_zero, act_one_apply] at hir
     exact hr1 (eq_one_of_pow_eq_pow_of_pow_five (h5 r) (m := 1) (n := 2) (by decide)
      (by rw [pow_one]; exact hir))
    ·rw [pow_one] at hir
     exact g1 hir
    ·rw [hN.hz, inv_eq_pow_four (h5 r)] at hir
     exact hr1 (eq_one_of_pow_eq_pow_of_pow_five (h5 r) (m := 4) (n := 2) (by decide) hir)
    ·rw [hx3] at hir
     exact g2 (act_eq_cube_of_act_inv_eq_sq (h5 r) hir)
  ·
   have hxm : x * m * x⁻¹ = x ^ 2 * m := by
    have e1 : m * x = x⁻¹ * m := mul_inv_eq_iff_eq_mul.mp hmx
    calc x * m * x⁻¹ = x * (x * (x⁻¹ * m)) * x⁻¹ := by group
     _ = x * (x * (m * x)) * x⁻¹ := by rw [e1]
     _ = x ^ 2 * m := by
      rw [pow_two]; simp only [mul_assoc, mul_inv_cancel, mul_one]
   have hzm : x ^ 2 * m * (x ^ 2)⁻¹ = m := by
    rw [<- hN.zc m, mul_inv_cancel_right]
   have hsm : s * m * s⁻¹ = m := by rw [<- hNs m hm, mul_inv_cancel_right]
   have hA : ∀ a : H, a * x = x * a -> a * m * a⁻¹ = m ∨ a * m * a⁻¹ = x ^ 2 * m := by
    intro a hax
    have hpow : ∀ i : ℕ, i < 4 -> x ^ i * m * (x ^ i)⁻¹ = m ∨
      x ^ i * m * (x ^ i)⁻¹ = x ^ 2 * m := by
     intro i hi; interval_cases i
     ·left
      rw [pow_zero, one_mul, inv_one, mul_one]
     ·right
      rw [pow_one]; exact hxm
     ·exact Or.inl hzm
     ·right
      have e2 : x ^ 3 * m * (x ^ 3)⁻¹ = x ^ 2 * (x * m * x⁻¹) * (x ^ 2)⁻¹ := by
       rw [show x ^ 3 = x ^ 2 * x from pow_succ x 2, mul_inv_rev]
       simp only [mul_assoc]
      rw [e2, hxm, mul_assoc, hzm]
    obtain ⟨i, hi, e1 | e1⟩ := M4Base.mem_centralizer_cases hb hax
    ·rw [e1]
     exact hpow i hi
    ·have e2 : a * m * a⁻¹ = x ^ i * (s * m * s⁻¹) * (x ^ i)⁻¹ := by
      rw [e1, mul_inv_rev]; simp only [mul_assoc]
     rw [e2, hsm]; exact hpow i hi
   have hNm : ∀ n ∈ N, n * m * n⁻¹ = m ∨ n * m * n⁻¹ = x ^ 2 * m := by
    intro n hn; rcases ((hmemN n).mp hn).2 with hnx | hnx
    ·exact hA n (mul_inv_eq_iff_eq_mul.mp hnx)
    ·have hax : (m⁻¹ * n) * x = x * (m⁻¹ * n) := by
      have e1 : m⁻¹ * n * x * (m⁻¹ * n)⁻¹ = x := by
       calc m⁻¹ * n * x * (m⁻¹ * n)⁻¹ = m⁻¹ * (n * x * n⁻¹) * m := by group
        _ = m⁻¹ * (m * x * m⁻¹) * m := by rw [hnx, hmx]
        _ = x := by group
      exact mul_inv_eq_iff_eq_mul.mp e1
     have e2 : n * m * n⁻¹ = m * ((m⁻¹ * n) * m * (m⁻¹ * n)⁻¹) * m⁻¹ := by group
     rw [e2]; rcases hA _ hax with e3 | e3
     ·left
      rw [e3, mul_inv_cancel_right]
     ·right
      rw [e3, <- mul_assoc, hN.zc m, mul_inv_cancel_right]
   have hn₀m : n₀ * m * n₀⁻¹ = u * (n₀ * x * n₀⁻¹) * u⁻¹ := by
    rw [hmeq]
    calc n₀ * (u⁻¹ * x * u) * n₀⁻¹ = (n₀ * u * n₀⁻¹)⁻¹ * (n₀ * x * n₀⁻¹) * (n₀ * u * n₀⁻¹) := by
          group
     _ = u * (n₀ * x * n₀⁻¹) * u⁻¹ := by rw [hn₀u, inv_inv]
   have key : ∀ y : H, (y = x ∨ y = x⁻¹) →
     (u * y * u⁻¹ = m ∨ u * y * u⁻¹ = x ^ 2 * m) -> False := by
    intro y hy hcase
    have hyc : ∀ t : H, u * y * u⁻¹ = u⁻¹ * t * u -> y = u * t * u⁻¹ := by
     intro t e1
     calc y = u⁻¹ * (u * y * u⁻¹) * u := by group
      _ = u⁻¹ * (u⁻¹ * t * u) * u := by rw [e1]
      _ = (u⁻¹ * u⁻¹) * t * (u * u) := by simp only [mul_assoc]
      _ = u * t * u⁻¹ := by rw [huiui, <- huu]
    have hinvc : u * x⁻¹ * u⁻¹ = (u * x * u⁻¹)⁻¹ := by group
    rcases hcase with e1 | e1
    ·rw [hmeq] at e1
     have e2 := hyc x e1; rcases hy with e3 | e3
     ·exact hn1 (mul_inv_eq_iff_eq_mul.mp (e2.symm.trans e3))
     ·exact hn2 (e2.symm.trans e3)
    ·have e4 : x ^ 2 * m = u⁻¹ * x⁻¹ * u := by
      rw [hmeq, <- hx3, show x ^ 3 = x ^ 2 * x from pow_succ x 2]
      calc x ^ 2 * (u⁻¹ * x * u) = (x ^ 2 * u⁻¹) * x * u := by simp only [mul_assoc]
       _ = (u⁻¹ * x ^ 2) * x * u := by rw [hN.zc u⁻¹]
       _ = u⁻¹ * (x ^ 2 * x) * u := by simp only [mul_assoc]
     rw [e4] at e1; have e2 := hyc x⁻¹ e1; rw [hinvc] at e2; rcases hy with e3 | e3
     ·apply hn2
      rw [<- inv_inv (u * x * u⁻¹), <- e2, e3]
     ·apply hn1
      apply mul_inv_eq_iff_eq_mul.mp; rw [<- inv_inv (u * x * u⁻¹), <- e2, e3, inv_inv]
   refine key (n₀ * x * n₀⁻¹) ((hmemN n₀).mp hn₀N).2 ?_; rw [<- hn₀m]; exact hNm n₀ hn₀N
 obtain ⟨g, hgs, hgx⟩ := hN.exists_commute_conj_inv hu3 hu1
 have hgN : g ∈ N := (hmemN g).mpr ⟨hgs, Or.inr hgx⟩
 obtain ⟨k, hkN, hkx, hPk⟩ : ∃ k ∈ N, k * x * k⁻¹ = x⁻¹ ∧ P k := by
  by_cases hPg : P g
  ·exact ⟨g, hgN, hgx, hPg⟩
  ·refine ⟨x * g, N.mul_mem hxN hgN, ?_, hQQ x hxN g hgN hnPx hPg⟩
   calc x * g * x * (x * g)⁻¹ = x * (g * x * g⁻¹) * x⁻¹ := by group
    _ = x⁻¹ := by rw [hgx, mul_inv_cancel, one_mul]
 have hxx : x⁻¹ ≠ x := fun e => M4Base.sq_ne_one hb (by
  rw [pow_two]; nth_rewrite 1 [<- e]
  exact inv_mul_cancel x)
 have hknx : ¬ k * x = x * k := fun e =>
  hxx (hkx.symm.trans (mul_inv_eq_iff_eq_mul.mpr e))
 have hks := hNs k hkN; obtain ⟨m, hmN, hku⟩ := (hP k).mp hPk
 have hPm : P m := by
  rcases hD m hmN with h | ⟨m', hm', e'⟩
  ·exact h
  ·exfalso
   apply huiN
   have e1 : k * u⁻¹ = m' := by
    rw [huu, <- mul_assoc, hku, mul_assoc, e', mul_inv_cancel_left]
   have e2 : u⁻¹ = k⁻¹ * m' := by rw [<- e1, inv_mul_cancel_left]
   rw [e2]; exact N.mul_mem (N.inv_mem hkN) hm'
 have hAP : ∀ a : H, a * x = x * a -> P a -> a = 1 ∨ a = x ^ 2 ∨ a = s ∨ a = x ^ 2 * s := by
  intro a hax hPa
  have hodd : ∀ i : ℕ, i < 4 -> P (x ^ i) -> i = 0 ∨ i = 2 := by
   intro i hi hPi; interval_cases i
   ·exact Or.inl rfl
   ·rw [pow_one] at hPi
    exact absurd hPi hnPx
   ·exact Or.inr rfl
   ·rw [hx3] at hPi
    have := hPinv _ hPi; rw [inv_inv] at this; exact absurd this hnPx
  obtain ⟨i, hi, e | e⟩ := M4Base.mem_centralizer_cases hb hax
  ·have hPi : P (x ^ i) := by
    rw [<- e]; exact hPa
   rcases hodd i hi hPi with e1 | e1
   ·left
    rw [e, e1, pow_zero]
   ·right
    left; rw [e, e1]
  ·have hPi : P (x ^ i) := by
    have e1 : x ^ i = a * s := by rw [e, mul_assoc, hss, mul_one]
    rw [e1]; exact hPmul _ _ hPa hPs
   rcases hodd i hi hPi with e1 | e1
   ·right
    right; left; rw [e, e1, pow_zero, one_mul]
   ·right
    right; right; rw [e, e1]
 have hBu : ∀ a : H, (a = 1 ∨ a = x ^ 2 ∨ a = s ∨ a = x ^ 2 * s) →
   a * u = u * a ∧ a * a = 1 ∧ ∀ c : H, c * s = s * c -> c * a = a * c := by
  intro a ha; rcases ha with e | e | e | e
  ·rw [e]
   exact ⟨by rw [one_mul, mul_one], mul_one 1, fun c _ => by rw [one_mul, mul_one]⟩
  ·rw [e]
   exact ⟨hzu, hzz, fun c _ => hN.zc c⟩
  ·rw [e]
   exact ⟨hus.symm, hss, fun c hc => hc⟩
  ·rw [e]
   refine ⟨by rw [mul_assoc, <- hus, <- mul_assoc, hzu, mul_assoc], M4Base.pow_mul_s_sq hb 2 ▸ hzz,
    fun c hc => by rw [<- mul_assoc, hN.zc c, mul_assoc, hc, mul_assoc]⟩
 have hmx : m * x * m⁻¹ = x⁻¹ := by
  rcases ((hmemN m).mp hmN).2 with e | e
  ·exfalso
   obtain ⟨e1, -, -⟩ := hBu m (hAP m (mul_inv_eq_iff_eq_mul.mp e) hPm); rw [<- e1] at hku
   have e2 : k = m := mul_right_cancel hku; rw [e2] at hknx
   exact hknx (mul_inv_eq_iff_eq_mul.mp e)
  ·exact e
 obtain ⟨a, ha⟩ : ∃ a : H, a = k⁻¹ * m := ⟨_, rfl⟩
 have hax : a * x = x * a := by
  have e1 : a * x * a⁻¹ = x := by
   rw [ha]
   calc k⁻¹ * m * x * (k⁻¹ * m)⁻¹ = k⁻¹ * (m * x * m⁻¹) * k := by group
    _ = k⁻¹ * (k * x * k⁻¹) * k := by rw [hmx, hkx]
    _ = x := by group
  exact mul_inv_eq_iff_eq_mul.mp e1
 have hPa : P a := ha ▸ hPmul _ _ (hPinv k hPk) hPm
 obtain ⟨hau, haa, hac⟩ := hBu a (hAP a hax hPa)
 have hma : m = k * a := by rw [ha, mul_inv_cancel_left]
 have hkuc : k * u = u * k := by
  have e1 : k * (u * u) = (u * u) * k := by
   calc k * (u * u) = (k * u) * u := (mul_assoc _ _ _).symm
    _ = u * (k * a) * u := by rw [hku, hma]
    _ = u * k * (a * u) := by simp only [mul_assoc]
    _ = u * k * (u * a) := by rw [hau]
    _ = u * (k * u) * a := by simp only [mul_assoc]
    _ = u * (u * (k * a)) * a := by rw [hku, hma]
    _ = u * u * k * (a * a) := by simp only [mul_assoc]
    _ = u * u * k := by rw [haa, mul_one]
  rw [<- huu] at e1
  calc k * u = u * (u⁻¹ * k) * u := by group
   _ = u * (k * u⁻¹) * u := by rw [e1]
   _ = u * k := by group
 have hkk : ∀ r : V, act s r = r -> act k (act k r) = r⁻¹ := by
  have hkkx : (k * k) * x = x * (k * k) := by
   have e1 : k * k * x * (k * k)⁻¹ = x := by
    calc k * k * x * (k * k)⁻¹ = k * (k * x * k⁻¹) * k⁻¹ := by
          rw [mul_inv_rev]; simp only [mul_assoc]
     _ = k * x⁻¹ * k⁻¹ := by rw [hkx]
     _ = (k * x * k⁻¹)⁻¹ := by group
     _ = x := by rw [hkx, inv_inv]
   exact mul_inv_eq_iff_eq_mul.mp e1
  have hkconj : ∀ i : ℕ, k * x ^ i * k⁻¹ = (x ^ i)⁻¹ := fun i => by
   rw [<- conj_pow, hkx, inv_pow]
  have hkkk : k * (k * k) * k⁻¹ = k * k := by
   rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  have hcases : k * k = 1 ∨ k * k = s ∨ k * k = x ^ 2 ∨ k * k = x ^ 2 * s := by
   have heven : ∀ i : ℕ, i < 4 -> (x ^ i)⁻¹ = x ^ i -> i = 0 ∨ i = 2 := by
    intro i hi hxi
    have hsq : x ^ i * x ^ i = 1 := by
     nth_rewrite 1 [<- hxi]; exact inv_mul_cancel _
    rw [<- pow_add] at hsq; interval_cases i
    ·exact Or.inl rfl
    ·exact absurd hsq (M4Base.sq_ne_one hb)
    ·exact Or.inr rfl
    ·exact absurd ((M4Base.pow_eq hb (show 2 ≡ 3 + 3 [MOD 4] by decide)).trans hsq)
      (M4Base.sq_ne_one hb)
   obtain ⟨i, hi, e | e⟩ := M4Base.mem_centralizer_cases hb hkkx
   ·have hxi : (x ^ i)⁻¹ = x ^ i := by
     rw [e, hkconj] at hkkk; exact hkkk
    rcases heven i hi hxi with e1 | e1
    ·left
     rw [e, e1, pow_zero]
    ·right
     right; left; rw [e, e1]
   ·have hxi : (x ^ i)⁻¹ = x ^ i := by
     have e1 : k * (x ^ i * s) * k⁻¹ = (k * x ^ i * k⁻¹) * (k * s * k⁻¹) := by group
     rw [e, e1, hkconj, hks, mul_inv_cancel_right] at hkkk; exact mul_right_cancel hkkk
    rcases heven i hi hxi with e1 | e1
    ·right
     left; rw [e, e1, pow_zero, one_mul]
    ·right
     right; right; rw [e, e1]
  have hbad : (∀ r : V, act s r = r -> act k (act k r) = r) -> False := by
   intro hfix; have hskw : act s (act k w) = act k w := by rw [hN.act_s_act_of_commute hks, hsw]
   by_cases hv : w * act k w = 1
   ·have e1 : act k w = w⁻¹ := eq_inv_of_mul_eq_one_right hv
    have e2 : act (x ^ 2 * k) w = w := by rw [act_mul_apply, e1, hN.hz, inv_inv]
    rcases hN.stab_pos hw1 hsw e2 with e3 | e3
    ·apply hknx
     have e4 : k = x ^ 2 := by
      rw [<- M4Base.sq_inv hb]; exact eq_inv_of_mul_eq_one_right e3
     rw [e4, <- pow_succ, <- pow_succ']
    ·apply hknx
     have e4 : k = x ^ 2 * s := by
      calc k = (x ^ 2)⁻¹ * (x ^ 2 * k) := (inv_mul_cancel_left _ _).symm
       _ = x ^ 2 * s := by rw [e3, M4Base.sq_inv hb]
     rw [e4, mul_assoc, M4Base.s_comm hb, <- mul_assoc, <- pow_succ, <- mul_assoc, <- pow_succ']
   ·have e2 : act k (w * act k w) = w * act k w := by
     rw [map_mul, hfix w hsw, mul_comm]
    have e3 : act s (w * act k w) = w * act k w := by rw [map_mul, hsw, hskw]
    rcases hN.stab_pos hv e3 e2 with e4 | e4
    ·apply hknx
     rw [e4, one_mul, mul_one]
    ·apply hknx
     rw [e4]; exact M4Base.s_comm hb
  intro r hsr; rcases hcases with e | e | e | e
  ·exact (hbad fun r' _ => by rw [<- act_mul_apply, e, act_one_apply]).elim
  ·exact (hbad fun r' hr' => by rw [<- act_mul_apply, e, hr']).elim
  ·rw [<- act_mul_apply, e, hN.hz]
  ·rw [<- act_mul_apply, e, act_mul_apply, hsr, hN.hz]
 have fin : ∀ k' : H, k' * s = s * k' -> k' * u = u * k' -> ¬ k' * x = x * k' -> ∀ p : V, p ≠ 1 →
   act s p = p -> act k' p = p ^ 2 -> False := by
  intro k' hk's hk'u hk'x p hp1 hsp hk'p
  obtain ⟨c, hc, hcw⟩ := hN.exists_commute_act_eq hu3 hu1 hw1 hxw hsw hp1 hsp
  have main : ∀ e n : H, n ∈ N -> k' * e = e * k' -> act e (act n w) = p -> False := by
   intro e n hn hke hen; obtain ⟨w', hw'⟩ : ∃ w' : V, w' = act n w := ⟨_, rfl⟩; rw [<- hw'] at hen
   have hw'1 : w' ≠ 1 := fun e1 => hw1 (by
    rw [hw'] at e1
    exact (map_eq_one_iff (act n) (MulEquiv.injective _)).mp e1)
   have hsw' : act s w' = w' := by rw [hw', hN.act_s_act_of_commute (hNs n hn), hsw]
   have hk'w' : act k' w' = w' ^ 2 := by
    apply (act e).injective; rw [<- act_mul_apply, <- hke, act_mul_apply, hen, hk'p, map_pow, hen]
   rcases ((hmemN n).mp hn).2 with hnx | hnx
   ·have hxw' : act x w' = w' ^ 2 := by
     rw [hw', <- act_mul_apply, <- mul_inv_eq_iff_eq_mul.mp hnx, act_mul_apply, hxw, map_pow]
    have hfix : act (x⁻¹ * k') w' = w' := by
     rw [act_mul_apply, hk'w', map_pow, act_inv_eq_cube_of_act_eq_sq (h5 w') hxw', <- pow_mul]
     exact pow_six_eq_self (h5 w')
    rcases hN.stab_eigen hw'1 hxw' hsw' hfix with e1 | e1
    ·apply hk'x
     rw [(inv_mul_eq_one.mp e1).symm]
    ·apply hk'x
     rw [inv_mul_eq_iff_eq_mul.mp e1, mul_assoc, M4Base.s_comm hb, <- mul_assoc]
   ·have hxn : x * n = n * x⁻¹ := by
     have e0 : n * x⁻¹ * n⁻¹ = x := by
      have e00 : n * x⁻¹ * n⁻¹ = (n * x * n⁻¹)⁻¹ := by group
      rw [e00, hnx, inv_inv]
     exact (mul_inv_eq_iff_eq_mul.mp e0).symm
    have hxw' : act x w' = w' ^ 3 := by
     rw [hw', <- act_mul_apply, hxn, act_mul_apply,
      act_inv_eq_cube_of_act_eq_sq (h5 w) hxw, map_pow]
    have hfix : act (x * k') w' = w' := by
     rw [act_mul_apply, hk'w', map_pow, hxw', <- pow_mul]; exact pow_six_eq_self (h5 w')
    rcases hN.inv.stab_eigen hw'1 (act_inv_eq_sq_of_act_eq_cube (h5 w') hxw') hsw' hfix with
     e1 | e1
    ·apply hk'x
     rw [eq_inv_of_mul_eq_one_right e1, mul_inv_cancel, inv_mul_cancel]
    ·apply hk'x
     have e2 : k' = x⁻¹ * s := by rw [<- e1, inv_mul_cancel_left]
     rw [e2, mul_assoc, M4Base.s_comm hb, <- mul_assoc, inv_mul_cancel, <- mul_assoc,
      mul_inv_cancel]
  rcases hcos c hc with h | h | h
  ·exact main 1 c h (by rw [mul_one, one_mul]) (by rw [act_one_apply]; exact hcw)
  ·exact main u (u⁻¹ * c) h hk'u (by
    rw [<- act_mul_apply, mul_inv_cancel_left]
    exact hcw)
  ·refine main u⁻¹ (u * c) h ?_ (by
    rw [<- act_mul_apply, inv_mul_cancel_left]
    exact hcw)
   calc k' * u⁻¹ = u⁻¹ * (u * k') * u⁻¹ := by group
    _ = u⁻¹ * (k' * u) * u⁻¹ := by rw [hk'u]
    _ = u⁻¹ * k' := by group
 have hskw : act s (act k w) = act k w := by rw [hN.act_s_act_of_commute hks, hsw]
 have hk4 : act k (act k w) = w ^ 4 := (hkk w hsw).trans (inv_eq_pow_four (h5 w))
 obtain ⟨p, hp⟩ : ∃ p : V, p = w ^ 3 * act k w ^ 4 := ⟨_, rfl⟩
 obtain ⟨q, hq⟩ : ∃ q : V, q = act k w * w ^ 3 := ⟨_, rfl⟩
 have hkp : act k p = p ^ 2 := by
  rw [hp, map_mul, map_pow, map_pow, hk4, <- pow_mul, mul_pow, <- pow_mul, <- pow_mul, mul_comm]
  exact pow2_congr (h5 _) (h5 _) (by decide) (by decide)
 have hkq : act k q = q ^ 3 := by
  rw [hq, map_mul, map_pow, hk4, mul_pow, <- pow_mul, mul_comm]
  exact pow2_congr (h5 _) (h5 _) (by decide) (by decide)
 have hpq : w = p * q := by
  rw [hp, hq]; symm
  calc w ^ 3 * act k w ^ 4 * (act k w * w ^ 3) = (w ^ 3 * w ^ 3) * (act k w ^ 4 * act k w) := by
        ac_rfl
   _ = w := by
    rw [<- pow_add, <- pow_succ, h5 (act k w), mul_one]; exact pow_six_eq_self (h5 w)
 have hsp : act s p = p := by rw [hp, map_mul, map_pow, map_pow, hsw, hskw]
 have hsq : act s q = q := by rw [hq, map_mul, map_pow, hsw, hskw]
 by_cases hp1 : p = 1
 ·have hq1 : q ≠ 1 := fun e => hw1 (by rw [hpq, hp1, e, mul_one])
  have hkis : k⁻¹ * s = s * k⁻¹ := by
   calc k⁻¹ * s = k⁻¹ * (s * k) * k⁻¹ := by group
    _ = k⁻¹ * (k * s) * k⁻¹ := by rw [hks]
    _ = s * k⁻¹ := by group
  have hkiu : k⁻¹ * u = u * k⁻¹ := by
   calc k⁻¹ * u = k⁻¹ * (u * k) * k⁻¹ := by group
    _ = k⁻¹ * (k * u) * k⁻¹ := by rw [hkuc]
    _ = u * k⁻¹ := by group
  refine fin k⁻¹ hkis hkiu (fun e => hknx ?_) q hq1 hsq
   (act_inv_eq_sq_of_act_eq_cube (h5 q) hkq)
  calc k * x = k * (x * k⁻¹) * k := by group
   _ = k * (k⁻¹ * x) * k := by rw [e]
   _ = x * k := by group
 ·exact fin k hks hkuc hknx p hp1 hsp hkp
theorem M4Base.not_normal_four_of_three_dvd [Finite H] [Group.IsSolvable H] [Finite V]
  (hX : ModCfgX (Cfg := Cfg) H V act x) (h : Cfg.2.1 H V act x s)
  (hirr : ∀ W : Subgroup V, (∀ (g : H) (w : V), w ∈ W -> act g w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (h3 : 3 ∣ Nat.card H) :
  ∀ e : H, e * e = 1 -> e ≠ 1 -> e ≠ x ^ 2 →
   ¬ ∀ a : H, a * e * a⁻¹ = e ∨ a * e * a⁻¹ = e * x ^ 2 := by
 intro e hee he1 hez hn; have hz := M4Base.act_sq_eq_inv_of_three_dvd hX h hirr h3
 have hzc := M4Base.sq_comm_of_act_sq h hz; have hzz := M4Base.sq_mul_sq h
 haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 h3
 have hu3 : u ^ 3 = 1 := hu ▸ pow_orderOf_eq_one u
 have hu1 : u ≠ 1 := fun e1 => by
  rw [e1, orderOf_one] at hu; omega
 rcases hn x with hx | hx
 ·rcases M4Base.involution_centralizer_cases h hee (mul_inv_eq_iff_eq_mul.mp hx).symm with
   e1 | e1 | e1 | e1
  ·exact he1 e1
  ·exact hez e1
  ·refine M4N.false_of_pow_three (x := x) (s := s) ⟨h, hz, fun g => ?_⟩ hu3 hu1
   rw [<- e1, <- hzc e]; exact hn g
  ·refine M4N.false_of_pow_three (x := x) (s := x ^ 2 * s) ⟨M4Base.swap h, hz, fun g => ?_⟩
    hu3 hu1
   rw [<- e1, <- hzc e]; exact hn g
 ·refine M4Base.false_of_normal_four_moved h (e := e) (by rw [pow_two]; exact hee) ?_ ?_ ?_
  ·rw [hx]
   intro e1; exact M4Base.sq_ne_one h (mul_eq_left.mp e1)
  ·rw [hx, <- mul_assoc, hee, one_mul, mul_assoc, <- hzc e, <- mul_assoc, hee, one_mul]
  ·intro g
   rw [hx]; rcases hn g with e1 | e1
   ·exact Or.inl e1
   ·exact Or.inr (Or.inl e1)
end NormalFourEnd

section P16
theorem p16_two_mul_card_le_of_lt {G : Type*} [Group G] [Finite G] {K L : Subgroup G}
  (h : K < L) : 2 * Nat.card K ≤ Nat.card L := by
 obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le h.le; have hL : 0 < Nat.card L := Nat.card_pos
 have hm1 : m ≠ 1 := by
  intro e; rw [e, mul_one] at hm; exact absurd (Subgroup.eq_of_le_of_card_ge h.le hm.le) h.ne
 have hm0 : m ≠ 0 := by
  rintro rfl; omega
 rw [hm, mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
theorem inv_mul_mem_of_card_lt_three {G : Type*} [Group G] [Finite G] (C N : Subgroup G)
  (hNC : N ≤ C) (hcard : Nat.card C < 3 * Nat.card N) {b c : G} (hb : b ∈ C) (hc : c ∈ C)
  (hbN : b ∉ N) (hcN : c ∉ N) : b⁻¹ * c ∈ N := by
 have e1 : Nat.card (N.subgroupOf C) = Nat.card N :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNC).toEquiv
 have e := (N.subgroupOf C).card_mul_index; rw [e1] at e; have hC : 0 < Nat.card C := Nat.card_pos
 have hidx : (N.subgroupOf C).index = 2 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (N.subgroupOf C).index := ⟨_, rfl⟩
  rw [<- hk] at e ⊢
  have hk0 : k ≠ 0 := by
   rintro rfl; omega
  have hk1 : k ≠ 1 := by
   intro e2; have h1 : N.subgroupOf C = ⊤ := Subgroup.index_eq_one.mp (hk ▸ e2)
   exact hbN (Subgroup.subgroupOf_eq_top.mp h1 hb)
  by_contra hk2; have h3 : Nat.card N * 3 ≤ Nat.card N * k := Nat.mul_le_mul_left _ (by omega)
  omega
 have h2 := Subgroup.mul_mem_iff_of_index_two hidx (a := (⟨b, hb⟩ : C)⁻¹) (b := ⟨c, hc⟩)
 have h3 : (⟨b, hb⟩ : C)⁻¹ * ⟨c, hc⟩ ∈ N.subgroupOf C := by
  rw [h2]; constructor
  ·intro h4
   exact absurd (Subgroup.mem_subgroupOf.mp ((Subgroup.inv_mem_iff _).mp h4)) hbN
  ·intro h4
   exact absurd (Subgroup.mem_subgroupOf.mp h4) hcN
 exact Subgroup.mem_subgroupOf.mp h3
structure P16Cfg (G : Type) [Group G] (G₁ : Subgroup G) (x : G) : Prop where
 rat : (∀ (r₉ : G) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))
 two : IsPGroup 2 G
 idx : G₁.index = 2
 hx : x ∉ G₁
 cent : Nat.card (Subgroup.centralizer ({x} : Set G)) ≤ 8
 comm : ∀ a ∈ G₁, ∃ g : G, g ∉ G₁ ∧ g * a = a * g
variable {G : Type} [Group G] {G₁ : Subgroup G} {x : G}

theorem P16Cfg.exists_conj (h : P16Cfg G G₁ x) {a : G} (ha : a ∈ G₁) :
  ∃ b ∈ G₁, x⁻¹ * a * x = b * a * b⁻¹ := by
 obtain ⟨g, hg, hga⟩ := h.comm a ha; have hxi : x⁻¹ ∉ G₁ := fun e => h.hx (G₁.inv_mem_iff.mp e)
 refine ⟨x⁻¹ * g, (Subgroup.mul_mem_iff_of_index_two h.idx).mpr
  ⟨fun e => absurd e hxi, fun e => absurd e hg⟩, ?_⟩
 have e1 : g * a * g⁻¹ = a := by rw [hga, mul_inv_cancel_right]
 calc x⁻¹ * a * x = x⁻¹ * (g * a * g⁻¹) * x := by rw [e1]
  _ = x⁻¹ * g * a * (x⁻¹ * g)⁻¹ := by simp only [mul_assoc, mul_inv_rev, inv_inv]
theorem P16Cfg.quotient [Finite G] (h : P16Cfg G G₁ x) (N : Subgroup G) [N.Normal]
  (hN : N ≤ G₁) :
  P16Cfg (G ⧸ N) (G₁.map (QuotientGroup.mk' N)) (QuotientGroup.mk' N x) := by
 classical
 letI : Fintype G := Fintype.ofFinite G
 have hmem : ∀ g : G, QuotientGroup.mk' N g ∈ G₁.map (QuotientGroup.mk' N) -> g ∈ G₁ := by
  intro g hg; obtain ⟨a, ha, e⟩ := Subgroup.mem_map.mp hg
  have h1 : a⁻¹ * g ∈ N := QuotientGroup.eq.mp e; have h2 := G₁.mul_mem ha (hN h1)
  rwa [mul_inv_cancel_left] at h2
 refine ⟨isRational_quotient h.rat N, h.two.to_quotient N, ?_, fun e => h.hx (hmem x e),
  (card_centralizer_quotient_le N x).trans h.cent, ?_⟩
 ·rw [Subgroup.index_map_eq G₁ (QuotientGroup.mk'_surjective N)
   (by rw [QuotientGroup.ker_mk']; exact hN)]
  exact h.idx
 ·intro q hq
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hq; obtain ⟨g, hg, hga⟩ := h.comm a ha
  exact ⟨QuotientGroup.mk' N g, fun e => hg (hmem g e), by rw [<- map_mul, <- map_mul, hga]⟩
theorem P16Cfg.false_of_orderOf_eight [Finite G] (h : P16Cfg G G₁ x) (hcard : Nat.card G = 32)
  {r : G} (hr : r ∈ G₁) (ho : orderOf r = 8) : False := by
 obtain ⟨y, hy, hyr⟩ := h.comm r hr
 obtain ⟨C, hC⟩ : ∃ C : Subgroup G, C = Subgroup.centralizer {r} := ⟨_, rfl⟩
 have hmemC : ∀ g, g ∈ C ↔ g * r = r * g := fun g => by
  rw [hC]; exact Subgroup.mem_centralizer_singleton_iff
 have h16 : 16 ≤ Nat.card C := by
  have hlt : C ⊓ G₁ < C := by
   refine lt_of_le_of_ne inf_le_left (fun e => hy ?_)
   have h1 : y ∈ C ⊓ G₁ := by
    rw [e]; exact (hmemC y).mpr hyr
   exact h1.2
  have h1 := p16_two_mul_card_le_of_lt hlt
  have h2 : Subgroup.zpowers r ≤ C ⊓ G₁ := by
   rw [Subgroup.zpowers_le]; exact ⟨(hmemC r).mpr rfl, hr⟩
  have h3 := Subgroup.card_le_of_le h2; rw [Nat.card_zpowers, ho] at h3; omega
 have hr4 : r ^ 4 ≠ 1 := fun e => by
  have h1 := orderOf_dvd_of_pow_eq_one e; rw [ho] at h1; exact absurd h1 (by decide)
 have hr2 : r ^ 2 ≠ 1 := fun e => hr4 (by rw [show 4 = 2 * 2 from rfl, pow_mul, e, one_pow])
 obtain ⟨g₃, hg₃⟩ := isConj_iff.mp (h.rat r 3 (by rw [ho]; decide))
 obtain ⟨g₅, hg₅⟩ := isConj_iff.mp (h.rat r 5 (by rw [ho]; decide))
 have hn₃ : g₃ ∉ C := fun e => by
  rw [hmemC] at e; rw [e, mul_inv_cancel_right] at hg₃; apply hr2
  have h1 : r * r ^ 2 = r * 1 := by
   rw [mul_one, <- pow_succ']; exact hg₃.symm
  exact mul_left_cancel h1
 have hn₅ : g₅ ∉ C := fun e => by
  rw [hmemC] at e; rw [e, mul_inv_cancel_right] at hg₅; apply hr4
  have h1 : r * r ^ 4 = r * 1 := by
   rw [mul_one, <- pow_succ']; exact hg₅.symm
  exact mul_left_cancel h1
 have hp := inv_mul_mem_of_card_lt_three ⊤ C le_top (by rw [Subgroup.card_top]; omega)
  (Subgroup.mem_top g₃) (Subgroup.mem_top g₅) hn₃ hn₅
 rw [hmemC] at hp
 have h1 : g₅ * r * g₅⁻¹ = g₃ * r * g₃⁻¹ := by
  have h2 : g₅ * r = g₃ * r * g₃⁻¹ * g₅ := by
   calc g₅ * r = g₃ * (g₃⁻¹ * g₅ * r) := by simp only [mul_assoc, mul_inv_cancel_left]
    _ = g₃ * (r * (g₃⁻¹ * g₅)) := by rw [hp]
    _ = g₃ * r * g₃⁻¹ * g₅ := by simp only [mul_assoc]
  rw [h2, mul_inv_cancel_right]
 rw [hg₃, hg₅] at h1; apply hr2
 have h2 : r ^ 3 * r ^ 2 = r ^ 3 * 1 := by
  rw [mul_one, <- pow_add]; exact h1
 exact mul_left_cancel h2
theorem P16Cfg.false_of_card [Finite G] (h : P16Cfg G G₁ x) (hcard : Nat.card G = 32) :
  False := by
 classical
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hG₁ : Nat.card G₁ = 16 := by
  have h1 := G₁.card_mul_index; rw [h.idx, hcard] at h1; omega
 by_cases hsmall : ∃ b ∈ G₁, Nat.card (Subgroup.centralizer {b} ⊓ G₁ : Subgroup G) ≤ 4
 ·obtain ⟨b, hb, hbc⟩ := hsmall
  letI : Fintype G₁ := Fintype.ofFinite G₁
  have hc : Nat.card (Subgroup.centralizer ({(⟨b, hb⟩ : G₁)} : Set G₁)) ≤ 4 := by
   refine le_trans (Nat.card_le_card_of_injective
    (fun y => (⟨((y : G₁) : G), ⟨Subgroup.mem_centralizer_singleton_iff.mpr
     (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp y.2)), (y : G₁).2⟩⟩ :
      (Subgroup.centralizer {b} ⊓ G₁ : Subgroup G))) ?_) hbc
   intro y₁ y₂ e
   have e' := congrArg
    (fun z : (Subgroup.centralizer {b} ⊓ G₁ : Subgroup G) => (z : G)) e
   exact Subtype.ext (Subtype.ext e')
  obtain ⟨r, hr⟩ := exists_half_order_of_small_centralizer_aux 1 (h.two.to_subgroup G₁)
   (hG₁.trans (by norm_num)) ⟨b, hb⟩ hc
  exact h.false_of_orderOf_eight hcard r.2
   (by rw [Subgroup.orderOf_coe]; exact hr.trans (by norm_num))
 ·push Not at hsmall
  have hcs : ∀ a ∈ G₁, ∀ g ∈ G₁, ∀ g' ∈ G₁, g * a ≠ a * g -> g' * a ≠ a * g' →
    g * a * g⁻¹ = g' * a * g'⁻¹ := by
   intro a ha g hg g' hg' hne hne'
   have hlt : Nat.card G₁ < 3 * Nat.card (Subgroup.centralizer {a} ⊓ G₁ : Subgroup G) := by
    have h1 := hsmall a ha
    have h2 := Subgroup.card_dvd_of_le (inf_le_right : Subgroup.centralizer {a} ⊓ G₁ ≤ G₁)
    rw [hG₁] at h2 ⊢
    obtain ⟨c, hc⟩ : ∃ c : ℕ, c = Nat.card (Subgroup.centralizer {a} ⊓ G₁ : Subgroup G) :=
     ⟨_, rfl⟩
    rw [<- hc] at h1 h2 ⊢
    by_contra hcon; have hc5 : c = 5 := by omega
    rw [hc5] at h2; exact absurd h2 (by decide)
   have hp := inv_mul_mem_of_card_lt_three G₁ (Subgroup.centralizer {a} ⊓ G₁) inf_le_right
    hlt hg hg' (fun e => hne (Subgroup.mem_centralizer_singleton_iff.mp e.1))
    (fun e => hne' (Subgroup.mem_centralizer_singleton_iff.mp e.1))
   have hp' := Subgroup.mem_centralizer_singleton_iff.mp hp.1
   have h1 : g' * a = g * a * g⁻¹ * g' := by
    calc g' * a = g * (g⁻¹ * g' * a) := by simp only [mul_assoc, mul_inv_cancel_left]
     _ = g * (a * (g⁻¹ * g')) := by rw [hp']
     _ = g * a * g⁻¹ * g' := by simp only [mul_assoc]
   rw [h1, mul_inv_cancel_right]
  have hkey : ∀ a ∈ G₁, ∀ b ∈ G₁, x⁻¹ * a * x ≠ a -> x⁻¹ * b * x ≠ b -> b * a ≠ a * b →
    x⁻¹ * (a * b) * x = a * b := by
   intro a ha b hb hxa hxb hab; obtain ⟨a₀, ha₀, ea⟩ := h.exists_conj ha
   obtain ⟨b₀, hb₀, eb⟩ := h.exists_conj hb
   have ha₀' : a₀ * a ≠ a * a₀ := fun e => hxa (by rw [ea, e, mul_inv_cancel_right])
   have hb₀' : b₀ * b ≠ b * b₀ := fun e => hxb (by rw [eb, e, mul_inv_cancel_right])
   have e1 : x⁻¹ * a * x = b * a * b⁻¹ := ea.trans (hcs a ha a₀ ha₀ b hb ha₀' hab)
   have e2 : x⁻¹ * b * x = a * b * a⁻¹ :=
    eb.trans (hcs b hb b₀ hb₀ a ha hb₀' (fun e => hab e.symm))
   have hab' : a * b * a ≠ a * (a * b) := fun e =>
    hab (mul_left_cancel (by simpa only [mul_assoc] using e))
   have e3 : b * a * b⁻¹ = a * b * a * (a * b)⁻¹ :=
    hcs a ha b hb (a * b) (G₁.mul_mem ha hb) hab hab'
   calc x⁻¹ * (a * b) * x = (x⁻¹ * a * x) * (x⁻¹ * b * x) := by
         simp only [mul_assoc, mul_inv_cancel_left]
    _ = a * b * a * (a * b)⁻¹ * (a * b * a⁻¹) := by rw [e1, e2, e3]
    _ = a * b := by
      simp only [mul_assoc, mul_inv_rev, inv_mul_cancel_left, mul_inv_cancel, mul_one]
  obtain ⟨F, hF⟩ : ∃ F : Subgroup G, F = Subgroup.centralizer {x} ⊓ G₁ := ⟨_, rfl⟩
  have hmemF : ∀ g : G, g ∈ F ↔ g * x = x * g ∧ g ∈ G₁ := fun g => by
   rw [hF, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  have hcomm_of : ∀ g : G, x⁻¹ * g * x = g -> g * x = x * g := fun g e => by
   calc g * x = x * (x⁻¹ * g * x) := by simp only [mul_assoc, mul_inv_cancel_left]
    _ = x * g := by rw [e]
  have hFcard : Nat.card F ≤ 4 := by
   have hlt : F < Subgroup.centralizer {x} := by
    refine lt_of_le_of_ne (hF ▸ inf_le_left) (fun e => h.hx ?_)
    have h1 : x ∈ F := by
     rw [e]; exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
    exact ((hmemF x).mp h1).2
   have h1 := p16_two_mul_card_le_of_lt hlt; have h2 := h.cent; omega
  obtain ⟨a, ha, hxa⟩ : ∃ a ∈ G₁, x⁻¹ * a * x ≠ a := by
   by_contra hcon
   push Not at hcon
   have hle : G₁ ≤ F := fun g hg => (hmemF g).mpr ⟨hcomm_of g (hcon g hg), hg⟩
   have h1 := Subgroup.card_le_of_le hle; omega
  obtain ⟨N, hN⟩ : ∃ N : Subgroup G, N = Subgroup.centralizer {a} ⊓ G₁ := ⟨_, rfl⟩
  have hmemN : ∀ g : G, g ∈ N ↔ g * a = a * g ∧ g ∈ G₁ := fun g => by
   rw [hN, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  have hNcard : Nat.card N ≤ 8 := by
   obtain ⟨a₀, ha₀, ea⟩ := h.exists_conj ha
   have hlt : N < G₁ := by
    refine lt_of_le_of_ne (hN ▸ inf_le_right) (fun e => hxa ?_)
    have h1 : a₀ ∈ N := by
     rw [e]; exact ha₀
    rw [ea, ((hmemN a₀).mp h1).1, mul_inv_cancel_right]
   have h1 := p16_two_mul_card_le_of_lt hlt; omega
  have hcover : (G₁ : Set G) ⊆
    ((N : Set G) ∪ ((F : Set G) \ {1})) ∪ ((fun f => a⁻¹ * f) '' (F : Set G)) := by
   intro b hb; by_cases h1 : b * a = a * b
   ·exact Or.inl (Or.inl ((hmemN b).mpr ⟨h1, hb⟩))
   by_cases h2 : x⁻¹ * b * x = b
   ·refine Or.inl (Or.inr ⟨(hmemF b).mpr ⟨hcomm_of b h2, hb⟩, fun e => h1 ?_⟩)
    rw [Set.mem_singleton_iff.mp e, one_mul, mul_one]
   ·exact Or.inr ⟨a * b, (hmemF _).mpr ⟨hcomm_of _ (hkey a ha b hb hxa h2 h1),
     G₁.mul_mem ha hb⟩, inv_mul_cancel_left a b⟩
  have h1 := Set.ncard_le_ncard hcover (Set.toFinite _)
  have h2 := Set.ncard_union_le ((N : Set G) ∪ ((F : Set G) \ {1}))
   ((fun f => a⁻¹ * f) '' (F : Set G))
  have h3 := Set.ncard_union_le (N : Set G) ((F : Set G) \ {1})
  have h4 := Set.ncard_image_le (f := fun f => a⁻¹ * f) (Set.toFinite (F : Set G))
  have h5 := Set.ncard_sdiff_singleton_of_mem (show (1 : G) ∈ (F : Set G) from F.one_mem)
  have e1 : (G₁ : Set G).ncard = Nat.card G₁ := rfl
  have e2 : (N : Set G).ncard = Nat.card N := rfl; have e3 : (F : Set G).ncard = Nat.card F := rfl
  omega
theorem P16Cfg.card_le_aux (n : ℕ) :
  ∀ (G : Type) [Group G] [Finite G] (G₁ : Subgroup G) (x : G), P16Cfg G G₁ x →
   Nat.card G = n -> n ≤ 16 := by
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro G _ _ G₁ x h hcard; by_contra hgt
  push Not at hgt
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI hn : G₁.Normal := Subgroup.normal_of_index_eq_two h.idx
  have hG₁ : Nat.card G₁ * 2 = n := by rw [<- h.idx, G₁.card_mul_index, hcard]
  have hne : G₁ ≠ ⊥ := by
   intro e; rw [e, Subgroup.card_bot] at hG₁; omega
  obtain ⟨c, hcG₁, hcZ, hc2⟩ := exists_mem_center_orderOf_eq_of_normal h.two hne
  obtain ⟨N, hN⟩ : ∃ N : Subgroup G, N = Subgroup.zpowers c := ⟨_, rfl⟩
  have hNG₁ : N ≤ G₁ := by
   rw [hN, Subgroup.zpowers_le]; exact hcG₁
  haveI hNn : N.Normal := by
   refine ⟨fun m hm g => ?_⟩
   have hmZ : m ∈ Subgroup.center G := (Subgroup.zpowers_le.mpr hcZ) (hN ▸ hm)
   rw [Subgroup.mem_center_iff] at hmZ; rw [hmZ g, mul_inv_cancel_right]; exact hm
  have hNc : Nat.card N = 2 := by rw [hN, Nat.card_zpowers, hc2]
  have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup N; rw [hNc, hcard] at hq
  have h16 := ih (Nat.card (G ⧸ N)) (by omega) (G ⧸ N) _ _ (h.quotient N hNG₁) rfl
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp h.two; rw [hcard] at hk
  have hk5 : k = 5 := by
   by_contra hk5; rcases Nat.lt_or_gt_of_ne hk5 with h1 | h1
   ·have h2 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k ≤ 4 by omega)
    norm_num at h2; omega
   ·have h2 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 6 ≤ k by omega)
    norm_num at h2; omega
  exact h.false_of_card (by rw [hcard, hk, hk5]; norm_num)
theorem P16Cfg.card_le [Finite G] (h : P16Cfg G G₁ x) : Nat.card G ≤ 16 :=
 P16Cfg.card_le_aux _ G G₁ x h rfl
end P16

section P3End
structure P3End (G : Type) [Group G] (X S : G) : Prop where
 card : Nat.card G ≤ 16
 rat : (∀ (r₉ : G) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))
 two : IsPGroup 2 G
 x4 : X ^ 4 = 1
 x2 : X ^ 2 ≠ 1
 zc : ∀ g : G, g * X ^ 2 = X ^ 2 * g
 ss : S * S = 1
 sx : S * X = X * S
 s1 : S ≠ 1
 sz : S ≠ X ^ 2
 cent : ∀ q : G, q * X = X * q -> ∃ i : ℕ, i < 4 ∧ (q = X ^ i ∨ q = X ^ i * S)
 cent8 : 8 ≤ Nat.card (Subgroup.centralizer ({X} : Set G))
 t3 : 16 * Nat.card {q : G // 4 ∣ orderOf q} < 11 * Nat.card G
variable {G : Type} [Group G] {X S : G}

theorem P3End.exists_involution [Finite G] (h : P3End G X S) :
  ∃ r : G, r * r = 1 ∧ r * X ≠ X * r ∧ ∀ c : G, c * r = r * c -> c * c = 1 := by
 classical
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hXS : Commute X S := (show Commute S X from h.sx).symm
 have hXX : X * X ≠ 1 := fun e => h.x2 (by rw [pow_two]; exact e)
 have hmemA : ∀ g : G, g ∈ Subgroup.centralizer ({X} : Set G) ↔ g * X = X * g := fun g =>
  Subgroup.mem_centralizer_singleton_iff
 have hpig : ∀ b c : G, b * X ≠ X * b -> c * X ≠ X * c -> (b⁻¹ * c) * X = X * (b⁻¹ * c) := by
  intro b c hb hc; have h1 := h.card; have h2 := h.cent8
  exact (hmemA _).mp (inv_mul_mem_of_card_lt_three ⊤ _ le_top
   (by rw [Subgroup.card_top]; omega) (Subgroup.mem_top b) (Subgroup.mem_top c)
   (fun e => hb ((hmemA b).mp e)) (fun e => hc ((hmemA c).mp e)))
 obtain ⟨q₀, hq₀⟩ := isConj_iff.mp (isConj_inv_of_rational h.rat X)
 have hXinv : X⁻¹ ≠ X := fun e => hXX (by
  have h1 := mul_inv_cancel X; rw [e] at h1
  exact h1)
 have hq₀X : q₀ * X ≠ X * q₀ := fun e => hXinv (by rw [<- hq₀, e, mul_inv_cancel_right])
 have hinv : ∀ r : G, r * X ≠ X * r -> r * X * r⁻¹ = X⁻¹ := by
  intro r hr; have hp := hpig q₀ r hq₀X hr
  calc r * X * r⁻¹ = q₀ * (q₀⁻¹ * r * X) * r⁻¹ := by
        simp only [mul_assoc, mul_inv_cancel_left]
   _ = q₀ * (X * (q₀⁻¹ * r)) * r⁻¹ := by rw [hp]
   _ = q₀ * X * q₀⁻¹ := by simp only [mul_assoc, mul_inv_cancel, mul_one]
   _ = X⁻¹ := hq₀
 have hform : ∀ q : G, q * X = X * q -> ∃ i j : ℕ, q = X ^ i * S ^ j := by
  intro q hq; obtain ⟨i, -, e | e⟩ := h.cent q hq
  ·exact ⟨i, 0, by rw [pow_zero, mul_one]; exact e⟩
  ·exact ⟨i, 1, by rw [pow_one]; exact e⟩
 have hsq : ∀ i j : ℕ, (X ^ i * S ^ j) * (X ^ i * S ^ j) = X ^ i * X ^ i := by
  intro i j
  rw [((hXS.pow_pow i j).symm).mul_mul_mul_comm, <- (Commute.refl S).mul_pow, h.ss, one_pow,
   mul_one]
 have hcommS : ∀ q : G, q * X = X * q -> q * S = S * q := by
  intro q hq; obtain ⟨i, j, rfl⟩ := hform q hq
  exact ((hXS.pow_left i).mul_left ((Commute.refl S).pow_left j)).eq
 have hi02 : ∀ i : ℕ, i < 4 -> X ^ i * X ^ i = 1 -> i = 0 ∨ i = 2 := by
  intro i hi e; interval_cases i
  ·exact Or.inl rfl
  ·rw [pow_one] at e
   exact absurd e hXX
  ·exact Or.inr rfl
  ·have h1 : X ^ 3 * X ^ 3 = X ^ 4 * X ^ 2 := by rw [<- pow_add, <- pow_add]
   rw [h1, h.x4, one_mul] at e; exact absurd e h.x2
 have hS' : ∀ r : G, r * X ≠ X * r -> r * S * r⁻¹ = S ∨ r * S * r⁻¹ = X ^ 2 * S := by
  intro r hr; have hrX := hinv r hr
  have hrX' : r * X⁻¹ * r⁻¹ = X := by rw [<- conj_inv, hrX, inv_inv]
  have h1 : (r * S * r⁻¹) * X = X * (r * S * r⁻¹) := by
   have h2 : S * X⁻¹ = X⁻¹ * S := (hXS.inv_left.symm).eq
   calc r * S * r⁻¹ * X = r * S * r⁻¹ * (r * X⁻¹ * r⁻¹) := by rw [hrX']
    _ = r * (S * X⁻¹) * r⁻¹ := by simp only [mul_assoc, inv_mul_cancel_left]
    _ = r * (X⁻¹ * S) * r⁻¹ := by rw [h2]
    _ = (r * X⁻¹ * r⁻¹) * (r * S * r⁻¹) := by simp only [mul_assoc, inv_mul_cancel_left]
    _ = X * (r * S * r⁻¹) := by rw [hrX']
  have h2 : (r * S * r⁻¹) * (r * S * r⁻¹) = 1 := by
   rw [conj_mul, h.ss, mul_one, mul_inv_cancel]
  have hback : S = r⁻¹ * (r * S * r⁻¹) * r := by
   simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  obtain ⟨i, hi, e | e⟩ := h.cent _ h1
  ·have h3 : X ^ i * X ^ i = 1 := by
    rw [<- e]; exact h2
   rcases hi02 i hi h3 with rfl | rfl
   ·rw [pow_zero] at e
    refine absurd ?_ h.s1; rw [hback, e, mul_one, inv_mul_cancel]
   ·refine absurd ?_ h.sz
    rw [hback, e, mul_assoc, <- h.zc r, inv_mul_cancel_left]
  ·have h3 : X ^ i * X ^ i = 1 := by
    rw [<- hsq i 1, pow_one, <- e]; exact h2
   rcases hi02 i hi h3 with rfl | rfl
   ·rw [pow_zero, one_mul] at e
    exact Or.inl e
   ·exact Or.inr e
 have hA : ∀ a : G, a * X = X * a -> a * (X * S) = (X * S) * a := fun a ha =>
  ((show Commute a X from ha).mul_right (show Commute a S from hcommS a ha)).eq
 have hS : ∀ r : G, r * X ≠ X * r -> r * S * r⁻¹ = S := by
  intro r hr; refine (hS' r hr).resolve_right (fun hSr => ?_)
  have h1 : r * (X * S) * r⁻¹ = X * S := by
   rw [<- conj_mul, hinv r hr, hSr, <- mul_assoc, pow_two, inv_mul_cancel_left]
  have hrW : r * (X * S) = (X * S) * r := mul_inv_eq_iff_eq_mul.mp h1
  have hcen : ∀ g : G, g * (X * S) = (X * S) * g := by
   intro g; by_cases hg : g * X = X * g
   ·exact hA g hg
   ·have hp := hA _ (hpig r g hr hg)
    calc g * (X * S) = r * (r⁻¹ * g * (X * S)) := by
          simp only [mul_assoc, mul_inv_cancel_left]
     _ = r * ((X * S) * (r⁻¹ * g)) := by rw [hp]
     _ = (r * (X * S)) * (r⁻¹ * g) := (mul_assoc _ _ _).symm
     _ = (X * S) * r * (r⁻¹ * g) := by rw [hrW]
     _ = (X * S) * g := by simp only [mul_assoc, mul_inv_cancel_left]
  obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_inv_of_rational h.rat (X * S))
  rw [hcen g, mul_inv_cancel_right] at hg; have h2 := mul_inv_cancel (X * S); rw [<- hg] at h2
  have h3 := hsq 1 1; rw [pow_one, pow_one] at h3; exact hXX (h3.symm.trans h2)
 have hInv : ∀ r : G, r * r = 1 -> r * X ≠ X * r -> ∀ c : G, c * r = r * c -> c * c = 1 := by
  intro r hrr hr c hc; have hrX := hinv r hr; have hrS := hS r hr
  have key : ∀ a : G, a * X = X * a -> a * r = r * a -> a * a = 1 := by
   intro a ha har; obtain ⟨i, j, rfl⟩ := hform a ha
   have e1 : r * (X ^ i * S ^ j) * r⁻¹ = X⁻¹ ^ i * S ^ j := by
    rw [<- conj_mul, <- conj_pow, <- conj_pow, hrX, hrS]
   have e2 : r * (X ^ i * S ^ j) * r⁻¹ = X ^ i * S ^ j := by
    rw [<- har, mul_inv_cancel_right]
   have e3 : X⁻¹ ^ i = X ^ i := mul_right_cancel (e1.symm.trans e2); rw [hsq]; rw [inv_pow] at e3
   have h1 := inv_mul_cancel (X ^ i); rw [e3] at h1; exact h1
  by_cases hcX : c * X = X * c
  ·exact key c hcX hc
  ·have hp := hpig r c hr hcX
   have har : (r⁻¹ * c) * r = r * (r⁻¹ * c) := by
    rw [mul_assoc, hc, inv_mul_cancel_left, mul_inv_cancel_left]
   have haa := key _ hp har
   calc c * c = r * ((r⁻¹ * c) * r) * (r⁻¹ * c) := by
         simp only [mul_assoc, mul_inv_cancel_left]
    _ = r * (r * (r⁻¹ * c)) * (r⁻¹ * c) := by rw [har]
    _ = (r * r) * ((r⁻¹ * c) * (r⁻¹ * c)) := by simp only [mul_assoc]
    _ = 1 := by rw [hrr, haa, one_mul]
 by_contra hno
 have hnoinv : ∀ r : G, r * X ≠ X * r -> r * r ≠ 1 := fun r hr hrr =>
  hno ⟨r, hrr, hr, hInv r hrr hr⟩
 have h4 : ∀ q : G, q * q ≠ 1 -> 4 ∣ orderOf q := by
  intro q hq; obtain ⟨k, hk⟩ := isPGroup_exists_orderOf_eq_pow h.two q; rw [hk]
  have hk2 : 2 ≤ k := by
   by_contra hlt; apply hq; rw [<- pow_two]; apply orderOf_dvd_iff_pow_eq_one.mp; rw [hk]
   exact pow_dvd_pow 2 (show k ≤ 1 by omega)
  exact pow_dvd_pow 2 hk2
 have hD : {q : G | ¬ 4 ∣ orderOf q} ⊆ ((({1, X ^ 2, S, X ^ 2 * S} : Finset G)) : Set G) := by
  intro q hq
  have hqq : q * q = 1 := by
   by_contra e; exact hq (h4 q e)
  have hqX : q * X = X * q := by
   by_contra e; exact hnoinv q e hqq
  rw [Finset.mem_coe]; simp only [Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨i, hi, e | e⟩ := h.cent q hqX
  ·have h1 : X ^ i * X ^ i = 1 := by
    rw [<- e]; exact hqq
   rcases hi02 i hi h1 with rfl | rfl
   ·rw [pow_zero] at e
    exact Or.inl e
   ·exact Or.inr (Or.inl e)
  ·have h1 : X ^ i * X ^ i = 1 := by
    rw [<- hsq i 1, pow_one, <- e]; exact hqq
   rcases hi02 i hi h1 with rfl | rfl
   ·rw [pow_zero, one_mul] at e
    exact Or.inr (Or.inr (Or.inl e))
   ·exact Or.inr (Or.inr (Or.inr e))
 have h1 := Set.ncard_le_ncard hD (Set.toFinite _); rw [Set.ncard_coe_finset] at h1
 have h2 := Finset.card_le_four (a := (1 : G)) (b := X ^ 2) (c := S) (d := X ^ 2 * S)
 have h3 := Set.ncard_add_ncard_compl {q : G | 4 ∣ orderOf q}
 have e1 : {q : G | 4 ∣ orderOf q}.ncard = Nat.card {q : G // 4 ∣ orderOf q} := rfl
 have e2 : {q : G | 4 ∣ orderOf q}ᶜ = {q : G | ¬ 4 ∣ orderOf q} := rfl; rw [e2] at h3
 have h5 : 16 ≤ Nat.card G := by
  have hlt : Subgroup.centralizer ({X} : Set G) < ⊤ :=
   lt_of_le_of_ne le_top (fun e => hq₀X ((hmemA q₀).mp (e ▸ Subgroup.mem_top q₀)))
  have h6 := p16_two_mul_card_le_of_lt hlt; rw [Subgroup.card_top] at h6; have h7 := h.cent8
  omega
 have h6 := h.t3; have h7 := h.card; omega
end P3End

section P3Prime
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

theorem M4Base.conj_eq_inv_of_normal_three [Finite H] (hb : Cfg.2.1 H V act x s)
  (hzc : ∀ g : H, g * x ^ 2 = x ^ 2 * g) (T : Subgroup H) [hTn : T.Normal]
  (hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (hT3 : ∀ t ∈ T, t ^ 3 = 1) {t : H} (ht : t ∈ T) :
  x * t * x⁻¹ = t⁻¹ := by
 have hxt : x * t * x⁻¹ ∈ T := hTn.conj_mem t ht x
 have h1 : x * (x * t * x⁻¹) = t * x := by
  calc x * (x * t * x⁻¹) = x ^ 2 * t * x⁻¹ := by
        rw [pow_two]; simp only [mul_assoc]
   _ = t * x ^ 2 * x⁻¹ := by rw [hzc t]
   _ = t * x := by
     rw [pow_two]; simp only [mul_assoc, mul_inv_cancel, mul_one]
 have hw : (t * (x * t * x⁻¹)) * x = x * (t * (x * t * x⁻¹)) := by
  symm
  calc x * (t * (x * t * x⁻¹)) = (x * t * x⁻¹) * (x * (x * t * x⁻¹)) := by
        simp only [mul_assoc, inv_mul_cancel_left]
   _ = (x * t * x⁻¹) * (t * x) := by rw [h1]
   _ = ((x * t * x⁻¹) * t) * x := (mul_assoc _ _ _).symm
   _ = (t * (x * t * x⁻¹)) * x := by rw [hTc _ hxt t ht]
 exact eq_inv_of_mul_eq_one_right
  (M4Base.eq_one_of_pow_three_of_commute hb (hT3 _ (T.mul_mem ht hxt)) hw)
theorem isPGroup_two_quotient_of_three_mem [Finite H]
  (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card H -> p = 2 ∨ p = 3) (T : Subgroup H) [T.Normal]
  (hT : ∀ w : H, (∃ k : ℕ, w ^ 3 ^ k = 1) -> w ∈ T) : IsPGroup 2 (H ⧸ T) := by
 haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 obtain ⟨P⟩ : Nonempty (Sylow 3 H) := inferInstance
 have hle : (P : Subgroup H) ≤ T := by
  intro g hg; obtain ⟨k, hk⟩ := P.isPGroup' ⟨g, hg⟩; exact hT g ⟨k, congrArg Subtype.val hk⟩
 have h3n : ¬ 3 ∣ Nat.card (H ⧸ T) := by
  rw [<- Subgroup.index_eq_card]
  exact fun hd => P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le hle))
 refine IsPGroup.of_card (n := (Nat.card (H ⧸ T)).primeFactorsList.length)
  (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_)
 intro d hd hdvd; rcases hprimes d hd (hdvd.trans (Subgroup.card_quotient_dvd_card T)) with h | h
 ·exact h
 ·exact absurd (h ▸ hdvd) h3n
theorem commute_of_pow_three_mem_two_subgroup (O T : Subgroup H) [hOn : O.Normal]
  [hTn : T.Normal] (hO : IsPGroup 2 O) (hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
  (hT3 : ∀ t ∈ T, t ^ 3 = 1) (h2 : IsPGroup 2 (H ⧸ T)) {c : H} (hc : c ^ 3 ∈ O) {t : H}
  (ht : t ∈ T) : c * t = t * c := by
 have hOT : ∀ o ∈ O, ∀ t ∈ T, o * t = t * o := by
  intro o ho t ht
  have h1 : o * t * o⁻¹ * t⁻¹ ∈ O := by
   have h2 := O.mul_mem ho (hOn.conj_mem o⁻¹ (O.inv_mem ho) t); simpa only [mul_assoc] using h2
  have h2 : o * t * o⁻¹ * t⁻¹ ∈ T := T.mul_mem (hTn.conj_mem t ht o) (T.inv_mem ht)
  obtain ⟨k, hk⟩ := hO ⟨_, h1⟩
  have hk' : (o * t * o⁻¹ * t⁻¹) ^ 2 ^ k = 1 := congrArg Subtype.val hk
  have h3 := eq_one_of_pow_two_pow_of_pow_three_pow hk' (k := 1)
   (by rw [pow_one]; exact hT3 _ h2)
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h3)
 obtain ⟨k, hk⟩ := h2 (QuotientGroup.mk' T c)
 have hck : c ^ 2 ^ k ∈ T := by
  rw [<- map_pow] at hk; exact (QuotientGroup.eq_one_iff _).mp hk
 obtain ⟨γ, hγ⟩ : ∃ γ : MulAut T, γ = MulAut.conjNormal c := ⟨_, rfl⟩
 have e2 : γ ^ 2 ^ k = 1 := by
  rw [hγ, <- map_pow]; refine MulEquiv.ext (fun t' => Subtype.ext ?_)
  rw [MulAut.conjNormal_apply, MulAut.one_apply, hTc _ hck _ t'.2, mul_inv_cancel_right]
 have e3 : γ ^ 3 ^ 1 = 1 := by
  rw [hγ, pow_one, <- map_pow]; refine MulEquiv.ext (fun t' => Subtype.ext ?_)
  rw [MulAut.conjNormal_apply, MulAut.one_apply, hOT _ hc _ t'.2, mul_inv_cancel_right]
 have e := eq_one_of_pow_two_pow_of_pow_three_pow e2 e3
 have e' : ((γ ⟨t, ht⟩ : T) : H) = t := by rw [e, MulAut.one_apply]
 rw [hγ, MulAut.conjNormal_apply] at e'; exact mul_inv_eq_iff_eq_mul.mp e'
theorem exists_conj_eq_or_inv_of_normal_three [Finite H] (T : Subgroup H) [hTn : T.Normal]
    (hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (hT3 : ∀ t ∈ T, t ^ 3 = 1) (hT1 : T ≠ ⊥)
    (hsq : ∀ g : H, ∀ t ∈ T, (g * g) * t = t * (g * g))
    (hcm : ∀ g k : H, ∀ t ∈ T, (g * k * g⁻¹ * k⁻¹) * t = t * (g * k * g⁻¹ * k⁻¹)) :
    ∃ u ∈ T, u ≠ 1 ∧ ∀ g : H, g * u * g⁻¹ = u ∨ g * u * g⁻¹ = u⁻¹ := by
  letI : CommGroup T := ({ (inferInstance : Group T) with mul_comm := fun a b => Subtype.ext (hTc a.1 a.2 b.1 b.2) } : CommGroup T)
  haveI : Nontrivial T := (Subgroup.nontrivial_iff_ne_bot T).mpr hT1
  have hm : ∀ v : T, v ^ (2 * 2) = v := by
    intro v; apply Subtype.ext
    have h1 : ((v : H)) ^ (2 * 2) = v := by
      rw [show 2 * 2 = 3 + 1 from rfl, pow_succ, hT3 _ v.2, one_mul]
    exact h1
  have hBc : ∀ a ∈ (⊤ : Subgroup H), ∀ b ∈ (⊤ : Subgroup H), ∀ w : T,
      (MulAut.conjNormal a : MulAut T) (MulAut.conjNormal b w) =
        (MulAut.conjNormal b : MulAut T) (MulAut.conjNormal a w) := by
    intro a _ b _ w; apply Subtype.ext
    rw [MulAut.conjNormal_apply, MulAut.conjNormal_apply, MulAut.conjNormal_apply,
      MulAut.conjNormal_apply]
    have h1 := hcm a b (b * (a * w * a⁻¹) * b⁻¹) (hTn.conj_mem _ (hTn.conj_mem _ w.2 a) b)
    calc a * (b * w * b⁻¹) * a⁻¹
        = (a * b * a⁻¹ * b⁻¹) * (b * (a * w * a⁻¹) * b⁻¹) * (a * b * a⁻¹ * b⁻¹)⁻¹ := by
          simp only [mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left]
      _ = b * (a * w * a⁻¹) * b⁻¹ := by rw [h1, mul_inv_cancel_right]
  have hB2 : ∀ b ∈ (⊤ : Subgroup H), ∀ w : T,
      (MulAut.conjNormal b : MulAut T) (MulAut.conjNormal b w) = w := by
    intro b _ w; apply Subtype.ext; rw [MulAut.conjNormal_apply, MulAut.conjNormal_apply]
    have h1 := hsq b w w.2
    calc b * (b * w * b⁻¹) * b⁻¹ = (b * b) * w * (b * b)⁻¹ := by
          simp only [mul_assoc, mul_inv_rev]
      _ = w := by rw [h1, mul_inv_cancel_right]
  obtain ⟨a, -, ha1, ha⟩ := exists_weight_vector_gen (V := T)
    (MulAut.conjNormal : H →* MulAut T) 2 hm ⊤ hBc hB2 _ ⊤ rfl top_ne_bot
    (fun _ _ _ _ => Subgroup.mem_top _)
  refine ⟨a, a.2, fun e => ha1 (Subtype.ext e), fun g => ?_⟩
  rcases ha g (Subgroup.mem_top g) with e | e
  · left
    have h1 := congrArg Subtype.val e; rwa [MulAut.conjNormal_apply] at h1
  · right
    have h1 := congrArg Subtype.val e; rwa [MulAut.conjNormal_apply] at h1
theorem p16Cfg_quotient_of_normal_three [Finite H] (hr : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)))
  (hc8 : Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 8) (T : Subgroup H) [T.Normal]
  (hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (hT3 : ∀ t ∈ T, t ^ 3 = 1)
  (h2 : IsPGroup 2 (H ⧸ T)) {u : H} (huT : u ∈ T) (hu1 : u ≠ 1)
  (hu : ∀ g : H, g * u * g⁻¹ = u ∨ g * u * g⁻¹ = u⁻¹) (hxu : x * u * x⁻¹ = u⁻¹) :
  P16Cfg (H ⧸ T) ((Subgroup.centralizer ({u} : Set H)).map (QuotientGroup.mk' T))
   (QuotientGroup.mk' T x) := by
 classical
 letI : Fintype H := Fintype.ofFinite H
 have hu3 := hT3 u huT
 have hmemC : ∀ g : H, g ∈ Subgroup.centralizer ({u} : Set H) ↔ g * u * g⁻¹ = u := fun g => by
  rw [Subgroup.mem_centralizer_singleton_iff, mul_inv_eq_iff_eq_mul]
 have hTC : T ≤ Subgroup.centralizer ({u} : Set H) := fun t ht =>
  Subgroup.mem_centralizer_singleton_iff.mpr (hTc t ht u huT)
 have huinv : u⁻¹ ≠ u := by
  intro e; apply hu1
  have h1 : u * u = 1 := by
   have h3 := mul_inv_cancel u; rw [e] at h3; exact h3
  have h3 : u ^ 3 = u := by rw [pow_succ, pow_two, h1, one_mul]
  rw [<- h3, hu3]
 have hmem : ∀ g : H, QuotientGroup.mk' T g ∈
   (Subgroup.centralizer ({u} : Set H)).map (QuotientGroup.mk' T) →
   g ∈ Subgroup.centralizer ({u} : Set H) := by
  intro g hg; obtain ⟨a, ha, e⟩ := Subgroup.mem_map.mp hg
  have h1 : a⁻¹ * g ∈ T := QuotientGroup.eq.mp e
  have h3 := (Subgroup.centralizer ({u} : Set H)).mul_mem ha (hTC h1)
  rwa [mul_inv_cancel_left] at h3
 have hxC : x ∉ Subgroup.centralizer ({u} : Set H) := fun e =>
  huinv (by rw [<- hxu]; exact (hmemC x).mp e)
 have hidx : (Subgroup.centralizer ({u} : Set H)).index = 2 := by
  rw [Subgroup.index_eq_two_iff]; refine ⟨x, fun b => ?_⟩
  have hbx : b * x * u * (b * x)⁻¹ = (b * u * b⁻¹)⁻¹ := by
   calc b * x * u * (b * x)⁻¹ = b * (x * u * x⁻¹) * b⁻¹ := by
         simp only [mul_assoc, mul_inv_rev]
    _ = b * u⁻¹ * b⁻¹ := by rw [hxu]
    _ = (b * u * b⁻¹)⁻¹ := conj_inv.symm
  rcases hu b with e | e
  ·right
   refine ⟨(hmemC b).mpr e, fun h1 => huinv ?_⟩
   have h3 := (hmemC _).mp h1; rw [hbx, e] at h3; exact h3
  ·left
   refine ⟨(hmemC _).mpr (by rw [hbx, e, inv_inv]), fun h1 => huinv ?_⟩
   rw [<- e]; exact (hmemC b).mp h1
 refine ⟨isRational_quotient hr T, h2, ?_, fun e => hxC (hmem x e),
  (card_centralizer_quotient_le T x).trans hc8, ?_⟩
 ·rw [Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective T)
   (by rw [QuotientGroup.ker_mk']; exact hTC)]
  exact hidx
 ·intro q hq
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hq; obtain ⟨k, hk⟩ := h2 (QuotientGroup.mk' T a)
  have hak : a ^ 2 ^ k ∈ T := by
   rw [<- map_pow] at hk; exact (QuotientGroup.eq_one_iff _).mp hk
  have hcop : Nat.Coprime 3 (orderOf (QuotientGroup.mk' T a)) :=
   Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hk)
    (Nat.Coprime.pow_right k (by decide))
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  obtain ⟨c, hcdef⟩ : ∃ c : H, c = (a ^ 3) ^ m := ⟨_, rfl⟩
  have hcC : c ∈ Subgroup.centralizer ({u} : Set H) :=
   hcdef ▸ Subgroup.pow_mem _ (Subgroup.pow_mem _ ha 3) m
  have hcq : QuotientGroup.mk' T c = QuotientGroup.mk' T a := by
   rw [hcdef, map_pow, map_pow]; exact hm
  have hc2 : c ^ 2 ^ k = 1 := by
   have h1 : ((a ^ 3) ^ m) ^ 2 ^ k = ((a ^ 2 ^ k) ^ 3) ^ m := by
    rw [<- pow_mul, <- pow_mul, <- pow_mul, <- pow_mul]; congr 1; ring
   rw [hcdef, h1, hT3 _ hak, one_pow]
  have huc : Commute u c := (Subgroup.mem_centralizer_singleton_iff.mp hcC).symm
  obtain ⟨g, hgc, hgu⟩ := exists_commute_conj_inv_of_rational hr huc (a := 1) (b := k)
   (by rw [pow_one]; exact hu3) hc2
  refine ⟨QuotientGroup.mk' T g, fun e => huinv ?_, ?_⟩
  ·rw [<- hgu]
   exact (hmemC g).mp (hmem g e)
  ·rw [<- hcq, <- map_mul, <- map_mul, hgc]
theorem M4Base.p3End_quotient [Finite H] (hb : Cfg.2.1 H V act x s)
  (hzc : ∀ g : H, g * x ^ 2 = x ^ 2 * g) (T : Subgroup H) [T.Normal]
  (hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (hT3 : ∀ t ∈ T, t ^ 3 = 1)
  (h2 : IsPGroup 2 (H ⧸ T)) (hcard : Nat.card (H ⧸ T) ≤ 16) :
  P3End (H ⧸ T) (QuotientGroup.mk' T x) (QuotientGroup.mk' T s) := by
 classical
 letI : Fintype H := Fintype.ofFinite H
 obtain ⟨-, hr, -, -, -, -, -, -, -, -, -, hcount⟩ := ModCfg.out (M4Base.cfg hb)
 have hone : ∀ g : H, QuotientGroup.mk' T g = 1 -> g ^ 3 = 1 := fun g e =>
  hT3 g ((QuotientGroup.eq_one_iff g).mp e)
 have hinvT : ∀ t ∈ T, x * t * x⁻¹ = t⁻¹ := fun t ht =>
  M4Base.conj_eq_inv_of_normal_three hb hzc T hTc hT3 ht
 have hinv1 : ∀ e : H, e * e = 1 -> e ^ 3 = 1 -> e = 1 := fun e h1 h3 => by
  rw [pow_succ, pow_two, h1, one_mul] at h3; exact h3
 refine ⟨hcard, isRational_quotient hr T, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·rw [<- map_pow, M4Base.pow_four hb, map_one]
 ·intro e
  rw [<- map_pow] at e; exact M4Base.sq_ne_one hb (hinv1 _ (M4Base.sq_mul_sq hb) (hone _ e))
 ·intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective T q; rw [<- map_pow, <- map_mul, <- map_mul, hzc]
 ·rw [<- map_mul, M4Base.s_mul_s hb, map_one]
 ·rw [<- map_mul, <- map_mul, M4Base.s_comm hb]
 ·intro e
  exact M4Base.s_ne_one hb (hinv1 s (M4Base.s_mul_s hb) (hone s e))
 ·intro e
  rw [<- map_pow] at e; have h1 : s⁻¹ * x ^ 2 ∈ T := QuotientGroup.eq.mp e
  rw [M4Base.s_inv hb] at h1
  have h3 : (s * x ^ 2) * (s * x ^ 2) = 1 := by
   rw [M4Base.s_comm_pow hb 2, M4Base.pow_mul_s_sq hb 2, M4Base.sq_mul_sq hb]
  have h4 := hinv1 _ h3 (hT3 _ h1); apply M4Base.hsx hb
  have h5 : s = x ^ 2 := by
   calc s = s * (x ^ 2 * x ^ 2) := by rw [M4Base.sq_mul_sq hb, mul_one]
    _ = s * x ^ 2 * x ^ 2 := (mul_assoc _ _ _).symm
    _ = x ^ 2 := by rw [h4, one_mul]
  rw [h5]; exact Subgroup.npow_mem_zpowers x 2
 ·intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective T q; rw [<- map_mul, <- map_mul] at hq
  have ht : (g * x)⁻¹ * (x * g) ∈ T := QuotientGroup.eq.mp hq
  obtain ⟨t, htdef⟩ : ∃ t : H, t = (g * x)⁻¹ * (x * g) := ⟨_, rfl⟩; rw [<- htdef] at ht
  have h1 : x * t = g⁻¹ * x * g := by
   rw [htdef]; simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  have h3 : t * x * t⁻¹ = x * t := by
   have h4 : x * t⁻¹ * x⁻¹ = t := by rw [<- conj_inv, hinvT t ht, inv_inv]
   have h5 : t * x = x * t⁻¹ := (mul_inv_eq_iff_eq_mul.mp h4).symm
   have h6 : t⁻¹ * t⁻¹ = t := by
    rw [<- mul_inv_rev]
    exact inv_eq_of_mul_eq_one_right (by rw [<- pow_two, <- pow_succ]; exact hT3 t ht)
   rw [h5, mul_assoc, h6]
  have h6 : (g * t) * x = x * (g * t) := by
   have h7 : g * t * x * (g * t)⁻¹ = x := by
    calc g * t * x * (g * t)⁻¹ = g * (t * x * t⁻¹) * g⁻¹ := by
          simp only [mul_inv_rev, mul_assoc]
     _ = g * (g⁻¹ * x * g) * g⁻¹ := by rw [h3, h1]
     _ = x := by simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
   exact mul_inv_eq_iff_eq_mul.mp h7
  have hgt : QuotientGroup.mk' T (g * t) = QuotientGroup.mk' T g := by
   have h8 : QuotientGroup.mk' T t = 1 := (QuotientGroup.eq_one_iff t).mpr ht
   rw [map_mul, h8, mul_one]
  obtain ⟨i, hi, e | e⟩ := M4Base.mem_centralizer_cases hb h6
  ·exact ⟨i, hi, Or.inl (by rw [<- hgt, e, map_pow])⟩
  ·exact ⟨i, hi, Or.inr (by rw [<- hgt, e, map_mul, map_pow])⟩
 ·have hinj : Function.Injective (fun c : Subgroup.centralizer ({x} : Set H) =>
    (⟨QuotientGroup.mk' T (c : H), Subgroup.mem_centralizer_singleton_iff.mpr
     (by rw [<- map_mul, <- map_mul, Subgroup.mem_centralizer_singleton_iff.mp c.2])⟩ :
      Subgroup.centralizer ({QuotientGroup.mk' T x} : Set (H ⧸ T)))) := by
   intro c₁ c₂ e
   have e' : QuotientGroup.mk' T (c₁ : H) = QuotientGroup.mk' T (c₂ : H) :=
    congrArg (fun z : Subgroup.centralizer ({QuotientGroup.mk' T x} : Set (H ⧸ T)) =>
     (z : H ⧸ T)) e
   have h1 : (c₁ : H)⁻¹ * c₂ ∈ T := QuotientGroup.eq.mp e'
   have h3 : ((c₁ : H)⁻¹ * c₂) * x = x * ((c₁ : H)⁻¹ * c₂) :=
    Subgroup.mem_centralizer_singleton_iff.mp
     (Subgroup.mul_mem _ (Subgroup.inv_mem _ c₁.2) c₂.2)
   have h4 := M4Base.eq_one_of_pow_three_of_commute hb (hT3 _ h1) h3
   exact Subtype.ext (inv_mul_eq_one.mp h4)
  have h1 := Nat.card_le_card_of_injective _ hinj; rw [M4Base.hc hb] at h1; exact h1
 ·exact hcount (H ⧸ T) (QuotientGroup.mk' T) (QuotientGroup.mk'_surjective T)
theorem M4Base.exists_pow_three_not_commute [Finite H] [Group.IsSolvable H] [Finite V]
  (hX : ModCfgX (Cfg := Cfg) H V act x) (hb : Cfg.2.1 H V act x s)
  (hirr : ∀ W : Subgroup V, (∀ (g : H) (w : V), w ∈ W -> act g w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (h3 : 3 ∣ Nat.card H) :
  ∃ u u' : H, u ^ 3 = 1 ∧ u' ^ 3 = 1 ∧ u * u' ≠ u' * u := by
 by_contra hcon
 push Not at hcon
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 have hz := M4Base.act_sq_eq_inv_of_three_dvd hX hb hirr h3
 have hzc := M4Base.sq_comm_of_act_sq hb hz; have hinj := ModCfg.injective (M4Base.cfg hb)
 have h5 := ModCfg.pow_five (M4Base.cfg hb)
 obtain ⟨-, hr, hprimes, -, -, -, -, -, hc8, -, -, -⟩ := ModCfg.out (M4Base.cfg hb)
 obtain ⟨T, hTn, hT⟩ : ∃ T : Subgroup H, T.Normal ∧ ∀ t : H, t ∈ T ↔ t ^ 3 = 1 := by
  refine ⟨{ carrier := {t | t ^ 3 = 1}, one_mem' := one_pow 3, mul_mem' := ?_, inv_mem' := ?_ },
   ⟨?_⟩, fun t => Iff.rfl⟩
  ·intro a b ha hb'
   change (a * b) ^ 3 = 1
   rw [(show Commute a b from hcon a b ha hb').mul_pow, show a ^ 3 = 1 from ha,
    show b ^ 3 = 1 from hb', one_mul]
  ·intro a ha
   change a⁻¹ ^ 3 = 1; rw [inv_pow, show a ^ 3 = 1 from ha, inv_one]
  ·intro t ht g
   change (g * t * g⁻¹) ^ 3 = 1; rw [conj_pow, show t ^ 3 = 1 from ht, mul_one, mul_inv_cancel]
 haveI := hTn
 have hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a := fun a ha b hb' =>
  hcon a b ((hT a).mp ha) ((hT b).mp hb')
 have hT3 : ∀ t ∈ T, t ^ 3 = 1 := fun t ht => (hT t).mp ht
 haveI hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have hxO : x ∉ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
  ModCfgX.not_mem_normal_two_subgroup_of_three_dvd hX h3 _ hOn (normalPCore_isPGroup 2)
 have hx2O : x ^ 2 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
  have hcen : x ^ 2 ∈ Subgroup.center H := Subgroup.mem_center_iff.mpr hzc
  have hZn : (Subgroup.zpowers (x ^ 2)).Normal := ⟨fun m hm g => by
   have hmZ := Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hcen) hm)
   rw [hmZ g, mul_inv_cancel_right]
   exact hm⟩
  have hZp : IsPGroup 2 (Subgroup.zpowers (x ^ 2)) := by
   refine IsPGroup.of_card (n := 1) ?_; rw [Nat.card_zpowers, pow_one]
   exact orderOf_eq_prime (by rw [<- pow_mul]; exact M4Base.pow_four hb)
    (M4Base.sq_ne_one hb)
  exact le_normalPCore hZn hZp (Subgroup.mem_zpowers _)
 have hG := GCfg.three_elements (ModCfgX.gCfg hX) hx2O hxO
 have h2 : IsPGroup 2 (H ⧸ T) :=
  isPGroup_two_quotient_of_three_mem hprimes T (fun w hw => (hT w).mpr (hG.1 w hw))
 obtain ⟨u₀, hu₀⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 h3
 have hT1 : T ≠ ⊥ := by
  intro e; have h1 : u₀ ∈ T := (hT u₀).mpr (hu₀ ▸ pow_orderOf_eq_one u₀)
  rw [e, Subgroup.mem_bot] at h1; rw [h1, orderOf_one] at hu₀; omega
 have hQ := GCfg.qStr_quotient (ModCfgX.gCfg hX) ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
  (normalPCore_quotient_eq_bot 2) hx2O hxO
 have hmk : ∀ g : H, QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) g = 1 -> g ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
  fun g e => (QuotientGroup.eq_one_iff g).mp e
 have hcentT : ∀ c : H, c ^ 3 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) -> ∀ t ∈ T, c * t = t * c := fun c hc t ht =>
  commute_of_pow_three_mem_two_subgroup ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) T (normalPCore_isPGroup 2) hTc hT3
   h2 hc ht
 have hsq : ∀ g : H, ∀ t ∈ T, (g * g) * t = t * (g * g) := by
  intro g; apply hcentT; apply hmk; rw [map_pow, map_mul, <- pow_two]
  exact QStr.exp hQ _ (QStr.sq hQ _)
 have hcm : ∀ g k : H, ∀ t ∈ T, (g * k * g⁻¹ * k⁻¹) * t = t * (g * k * g⁻¹ * k⁻¹) := by
  intro g k; apply hcentT; apply hmk; rw [map_pow, map_mul, map_mul, map_mul, map_inv, map_inv]
  exact QStr.exp hQ _ (QStr.commutator hQ _ _)
 obtain ⟨u, huT, hu1, hu⟩ := exists_conj_eq_or_inv_of_normal_three T hTc hT3 hT1 hsq hcm
 have hxu := M4Base.conj_eq_inv_of_normal_three hb hzc T hTc hT3 huT
 have hP16 := p16Cfg_quotient_of_normal_three hr hc8 T hTc hT3 h2 huT hu1 hu hxu
 have hend := M4Base.p3End_quotient hb hzc T hTc hT3 h2 (P16Cfg.card_le hP16)
 obtain ⟨r, hrr, hrX, hrc⟩ := P3End.exists_involution hend
 obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective T r
 have hg2 : g * g ∈ T := by
  rw [<- map_mul] at hrr; exact (QuotientGroup.eq_one_iff _).mp hrr
 obtain ⟨e, he⟩ : ∃ e : H, e = g ^ 3 := ⟨_, rfl⟩
 have hee : e * e = 1 := by
  have h1 := hT3 _ hg2; rw [<- pow_two, <- pow_mul] at h1; rw [he, <- pow_add]; exact h1
 have hemk : QuotientGroup.mk' T e = QuotientGroup.mk' T g := by
  rw [he, map_pow, pow_succ, pow_two, hrr, one_mul]
 have hfix : ∃ w : V, w ≠ 1 ∧ act e w = w := by
  by_contra hno
  push Not at hno
  have hall : ∀ v : V, act e v = v⁻¹ := by
   intro v
   have h1 : act e (v * act e v) = v * act e v := by
    rw [map_mul, <- act_mul_apply, hee, act_one_apply, mul_comm]
   have h4 : v * act e v = 1 := by
    by_contra h; exact hno _ h h1
   exact eq_inv_of_mul_eq_one_right h4
  have hez : e = x ^ 2 := hinj (MulEquiv.ext (fun v => by rw [hall v, hz v]))
  apply hrX; rw [<- hemk, hez, <- map_mul, <- map_mul, hzc x]
 obtain ⟨w, hw1, hw⟩ := hfix
 obtain ⟨c, hce, hcw⟩ := ModCfg.exists_conj_pow_act_pow (M4Base.cfg hb) hw (k := 1)
  (Nat.coprime_one_left _) (l := 2) (by decide)
 rw [pow_one] at hce
 have hcc : QuotientGroup.mk' T (c * c) = 1 := by
  rw [map_mul]; apply hrc; rw [<- hemk, <- map_mul, <- map_mul, mul_inv_eq_iff_eq_mul.mp hce]
 have hc6 : c ^ 6 = 1 := by
  have h1 := hT3 _ ((QuotientGroup.eq_one_iff _).mp hcc); rw [<- pow_two, <- pow_mul] at h1
  exact h1
 have h64 := act_pow_eq act hcw 6; rw [hc6, act_one_apply] at h64; apply hw1
 have h63 : w ^ 63 = 1 := by
  have h1 : w * w ^ 63 = w * 1 := by
   rw [<- pow_succ', mul_one]; exact h64.symm
  exact mul_left_cancel h1
 have hd : orderOf w ∣ Nat.gcd 63 5 :=
  Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h63) (orderOf_dvd_of_pow_eq_one (h5 w))
 rw [show Nat.gcd 63 5 = 1 by norm_num] at hd
 exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
end P3Prime

-- ===== M4ThreeE =====

section Assembly
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

theorem m4G_of_modCfgX [Finite H] [Group.IsSolvable H] [Finite V] (hcfg : ModCfgX (Cfg := Cfg) H V act x)
  (hb : Cfg.2.1 H V act x s)
  (hirr : ∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W -> act h w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (h3 : 3 ∣ Nat.card H)
  (hp3 : ∃ u u' : H, u ^ 3 = 1 ∧ u' ^ 3 = 1 ∧ u * u' ≠ u' * u) : M4G H x s := by
 haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hz : ∀ v : V, act (x ^ 2) v = v⁻¹ := M4Base.act_sq_eq_inv_of_three_dvd hcfg hb hirr h3
 exact
  {gcfg := ModCfgX.gCfg hcfg
   sq_ne := M4Base.sq_ne_one hb
   pow4 := M4Base.pow_four hb
   zc := fun a => M4Base.sq_comm_of_act_sq hb hz a
   ss := M4Base.s_mul_s hb
   sx := M4Base.s_comm hb
   cent := fun a ha => M4Base.mem_centralizer_cases hb ha
   xO := ModCfgX.not_mem_normal_two_subgroup_of_three_dvd hcfg h3 ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
    (normalPCore_normal 2) (normalPCore_isPGroup 2)
   b8 := fun b hbb hc => M4Base.conj_eq_or_of_involution hb hz hbb hc
   olem := fun o hos hx => M4Base.false_of_conj_eq_mul_s hb hz hos hx
   olem' := fun o hos hx => M4Base.false_of_conj_eq_mul_s (M4Base.swap hb) hz hos hx
   four := M4Base.not_normal_four_of_three_dvd hcfg hb hirr h3
   cz := M4Base.eq_one_or_eq_sq_of_central hb hirr
   p3 := hp3 }
end Assembly

section Final
theorem M4G.exists_endCfg {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {x s : H}
  (hG : M4G H x s) :
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (x' s' f j u : G) (L : Subgroup G),
   EndCfg G x' s' f j u L :=
 hG.exists_endCfg'
theorem EndCfg.false {G : Type} [Group G] [Finite G] {x s f j u : G} {L : Subgroup G}
  (h : EndCfg G x s f j u L) : False := by
 obtain ⟨c₀, hf, hj, e | e | e | e⟩ := h.kinds
 ·rw [e] at hf hj
  exact h.false_of_kind_one hf hj
 ·rw [e] at hf hj
  exact h.false_of_kind_two hf hj
 ·refine h.false_of_kind_three_four hf hj (i := 0) ?_
  rw [e, pow_zero, one_mul, inv_mul_cancel_right]
 ·refine h.false_of_kind_three_four hf hj (i := 3) ?_
  have hx : x ^ 3 * x = 1 := by rw [<- pow_succ]; exact h.pow4
  rw [e]
  calc s = x ^ 3 * x * s := by rw [hx, one_mul]
   _ = x ^ 3 * (x * s * f⁻¹) * f := by simp only [mul_assoc, inv_mul_cancel, mul_one]
theorem M4G.false {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {x s : H}
  (hG : M4G H x s) : False := by
 obtain ⟨G, _, _, x', s', f, j, u, L, h⟩ := hG.exists_endCfg; exact h.false
end Final

-- ===== StepH2 =====

/-- **Target of the order-4 chain.** No extended module configuration on an irreducible module
in the M4 situation (`x` of order four, centraliser of order eight containing the involution `s`
outside `⟨x⟩`) with `3` dividing the order of `H`. -/
theorem false_of_modCfgX_orderOf_eq_four_of_three_dvd {H : Type} [Group H] [Finite H]
  [Group.IsSolvable H] {V : Type} [CommGroup V] [Finite V] {act : H →* MulAut V} {x s : H}
  (hcfg : ModCfgX (Cfg := Cfg) H V act x) (hb : Cfg.2.1 H V act x s)
  (hirr : ∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W -> act h w ∈ W) -> W = ⊥ ∨ W = ⊤)
  (h3 : 3 ∣ Nat.card H) : False :=
 M4G.false (m4G_of_modCfgX hcfg hb hirr h3 (M4Base.exists_pow_three_not_commute hcfg hb hirr h3))
/-- The step `H2` of the reduction `R2.H3.R2`. -/
theorem stepH2 : H2 := by
  intro G _ _ _ _ h ih hs h3600 x hc H _ _ π hπ hprimes V _ _ act hinj h5 hfpf hRAT hirr h4 hc8 s
    hsC hsx hs2 h3
  obtain ⟨C₀, hC₀⟩ := cfg_exists
  have : Fact _ := ⟨hC₀⟩
  have hsol : Group.IsSolvable H := Group.isSolvable_of_surjective hπ
  have hX := modCfgX_of_surjective (Cfg := C₀) h hs h3600 x hc H π hπ hprimes V act hinj h5 hfpf hRAT
    (by intro e; rw [e, orderOf_one] at h4; omega)
  have hM : C₀.1 H V act (π x) := by
    have h' := hX
    unfold ModCfgX at h'
    exact h'.1
  exact false_of_modCfgX_orderOf_eq_four_of_three_dvd hX (M4Base.intro hM h4 hc8 hsC hsx hs2) hirr h3

end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.H2 :=
  OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.stepH2
