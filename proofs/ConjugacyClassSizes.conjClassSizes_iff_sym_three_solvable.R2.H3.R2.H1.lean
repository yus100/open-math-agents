import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2

/-!
# Step `H1` of the reduction `R2.H3.R2`

We prove `OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.H1`. Parts, in order: Prelude, FlatDefs, MC, Counting, BR, CaseQ, Mod, O1, ModTools, Block, M8, QR, Cfg, IrrS, Irr, PG, M4, Three, NC, O8a, M4Three, M4Base3, TCentral, Roots, Top, Counting2, M8TwoC5, M8Two, Red, M8D, FlatStep1.

The file continues the module of `R2.H3.R2` in its namespace: the lemmas on module configurations are stated
for the predicate variable `Cfg` (components `Cfg.1`, `Cfg.2.1`, `Cfg.2.2`) with the instance `Cfg_def`, as
there; `flatStep1` instantiates them with `cfg_exists`.

Reuse: `centralizer_fitting_le_of_two_three_five` is adapted from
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

-- ===== O1 =====

section O1
theorem conj_pow_eq_inv_of_odd {G : Type*} [Group G] {g u : G} (hg : g * u * g⁻¹ = u⁻¹) {m : ℕ}
    (hm : Odd m) : g ^ m * u * (g ^ m)⁻¹ = u⁻¹ := by
  obtain ⟨k, rfl⟩ := hm
  have h2 : Commute (g ^ 2) u := by
    have e : g ^ 2 * u * (g ^ 2)⁻¹ = u := by
      have h1 : g * u⁻¹ * g⁻¹ = u := by
        have e1 : g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by group
        rw [e1, hg, inv_inv]
      calc g ^ 2 * u * (g ^ 2)⁻¹ = g * (g * u * g⁻¹) * g⁻¹ := by
            rw [pow_two]; group
        _ = u := by rw [hg, h1]
    exact mul_inv_eq_iff_eq_mul.mp e
  have h3 : Commute (g ^ (2 * k)) u := by
    rw [pow_mul]; exact h2.pow_left k
  calc g ^ (2 * k + 1) * u * (g ^ (2 * k + 1))⁻¹
      = g ^ (2 * k) * (g * u * g⁻¹) * (g ^ (2 * k))⁻¹ := by
        rw [pow_succ]; group
    _ = u⁻¹ := by
        rw [hg]; exact mul_inv_eq_iff_eq_mul.mpr h3.inv_right.eq
theorem centralizer_mul_eq_zpowers_of_rational {H : Type*} [Group H] [Finite H]
  (hr : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) {x : H} (hx : orderOf x = 8)
  (hC : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x) {b : H} (hb : b ^ 2 = 1)
  (hbx : b * x * b⁻¹ = x ^ 5) :
  Subgroup.centralizer ({x * b} : Set H) = Subgroup.zpowers (x * b) := by
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hmodeq : ∀ {i j : ℕ}, i ≡ j [MOD 8] -> x ^ i = x ^ j := fun h =>
  pow_eq_pow_of_modEq_of_pow_eq_one hx8 h
 have hxne : ∀ i : ℕ, i < 8 -> i ≠ 0 -> x ^ i ≠ 1 := by
  intro i hi hi0 e; have hd := orderOf_dvd_of_pow_eq_one e; rw [hx] at hd
  exact hi0 (Nat.eq_zero_of_dvd_of_lt hd hi)
 have hbb : b * b = 1 := by
  rw [<- pow_two]; exact hb
 have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_left hbb
 have hbxpow : ∀ j : ℕ, b * x ^ j = x ^ (5 * j) * b := by
  intro j; have h : (b * x * b⁻¹) ^ j = b * x ^ j * b⁻¹ := conj_pow; rw [hbx, <- pow_mul] at h
  exact (mul_inv_eq_iff_eq_mul.mp h.symm)
 have hbx1 : b * x = x ^ 5 * b := by
  have h := hbxpow 1; rwa [pow_one, mul_one] at h
 obtain ⟨e, he⟩ : ∃ e : H, e = x * b := ⟨_, rfl⟩; rw [<- he]
 have he2 : e * e = x ^ 6 := by
  rw [he]
  calc x * b * (x * b) = x * (b * x) * b := by simp only [mul_assoc]
   _ = x * x ^ 5 * (b * b) := by rw [hbx1]; simp only [mul_assoc]
   _ = x ^ 6 := by rw [hbb, mul_one, <- pow_succ']
 have he4 : e ^ 4 = x ^ 4 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, pow_two e, he2, <- pow_mul]
  exact hmodeq (by decide)
 have he8 : e ^ 8 = 1 := by
  rw [show 8 = 4 * 2 from rfl, pow_mul, he4, <- pow_mul]
  exact hx8
 have hepow : ∀ {i j : ℕ}, i ≡ j [MOD 8] -> e ^ i = e ^ j := fun h =>
  pow_eq_pow_of_modEq_of_pow_eq_one he8 h
 have he6 : e ^ 6 = x ^ 2 := by
  rw [show 6 = 2 * 3 from rfl, pow_mul, pow_two e, he2, <- pow_mul]
  exact hmodeq (by decide)
 have heo : orderOf e = 8 := by
  refine orderOf_eq_prime_pow (p := 2) (n := 2) ?_ he8; intro e1
  rw [show 2 ^ 2 = 4 from rfl, he4] at e1
  exact hxne 4 (by norm_num) (by norm_num) e1
 have hxe : x * e * x⁻¹ = e ^ 5 := by
  have hxb : x * b * x⁻¹ = b * x ^ 4 := by
   have h2 : x * b = b * x ^ 5 := by
    calc x * b = b * (b * x * b⁻¹) := by rw [hbinv, <- mul_assoc, <- mul_assoc, hbb, one_mul]
     _ = b * x ^ 5 := by rw [hbx]
   exact mul_inv_eq_iff_eq_mul.mpr (by rw [mul_assoc, <- pow_succ]; exact h2)
  calc x * e * x⁻¹ = x * (x * b * x⁻¹) := by rw [he]; simp only [mul_assoc]
   _ = x * b * x ^ 4 := by rw [hxb, mul_assoc]
   _ = e ^ 5 := by rw [<- he, <- he4, <- pow_succ']
 have hoddmem : ∀ j : ℕ, Odd j -> x ^ j * b ∈ Subgroup.zpowers e := by
  rintro j ⟨k, rfl⟩
  have e1 : x ^ (2 * k + 1) * b = (e ^ 6) ^ k * e := by
   rw [he6, <- pow_mul, pow_succ, mul_assoc, he]
  rw [e1]
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.npow_mem_zpowers e 6) k)
   (Subgroup.mem_zpowers e)
 have hA : ∀ c : H, c * e = e * c -> ∀ i : ℕ, x * c * x⁻¹ = e ^ i * c →
   c ∈ Subgroup.zpowers e := by
  intro c hce i hi; have hcomm : Commute c e := hce
  have hx2c : x ^ 2 * c = c * x ^ 2 := by
   rw [<- he6]; exact (hcomm.pow_right 6).symm.eq
  have hx4c : x ^ 4 * c = c * x ^ 4 := by
   rw [<- he4]; exact (hcomm.pow_right 4).symm.eq
  have h1 : x * (x * c * x⁻¹) * x⁻¹ = c := by
   calc x * (x * c * x⁻¹) * x⁻¹ = x ^ 2 * c * (x ^ 2)⁻¹ := by
         rw [pow_two]; group
    _ = c := by rw [hx2c, mul_inv_cancel_right]
  have h2 : x * (e ^ i * c) * x⁻¹ = e ^ (6 * i) * c := by
   calc x * (e ^ i * c) * x⁻¹ = (x * e * x⁻¹) ^ i * (x * c * x⁻¹) := by
         rw [conj_pow]; group
    _ = e ^ (6 * i) * c := by
      rw [hxe, hi, <- pow_mul, <- mul_assoc, <- pow_add]; congr 2; ring
  rw [hi, h2] at h1; have h3 : e ^ (6 * i) = 1 := mul_eq_right.mp h1
  have h4 : (e ^ i) ^ 2 = 1 := by
   have h5 : e ^ (2 * i) * e ^ (6 * i) = 1 := by
    rw [<- pow_add, show 2 * i + 6 * i = 8 * i by ring, pow_mul, he8, one_pow]
   rw [h3, mul_one] at h5; rw [<- pow_mul, mul_comm]; exact h5
  have h5 : e ^ i = 1 ∨ e ^ i = x ^ 4 := by
   have hr8 : i % 8 < 8 := Nat.mod_lt _ (by norm_num)
   have e1 : e ^ i = e ^ (i % 8) := hepow (Nat.mod_modEq i 8).symm
   rw [e1] at h4 ⊢
   rw [<- pow_mul] at h4
   generalize i % 8 = r at h4 hr8 ⊢
   interval_cases r
   ·exact Or.inl (pow_zero e)
   ·exfalso
    rw [show 1 * 2 = 2 from rfl, pow_two, he2] at h4
    exact hxne 6 (by norm_num) (by norm_num) h4
   ·exfalso
    rw [show 2 * 2 = 4 from rfl, he4] at h4
    exact hxne 4 (by norm_num) (by norm_num) h4
   ·exfalso
    rw [show 3 * 2 = 6 from rfl, he6] at h4
    exact hxne 2 (by norm_num) (by norm_num) h4
   ·exact Or.inr he4
   ·exfalso
    rw [hepow (show 5 * 2 ≡ 2 [MOD 8] by decide), pow_two, he2] at h4
    exact hxne 6 (by norm_num) (by norm_num) h4
   ·exfalso
    rw [hepow (show 6 * 2 ≡ 4 [MOD 8] by decide), he4] at h4
    exact hxne 4 (by norm_num) (by norm_num) h4
   ·exfalso
    rw [hepow (show 7 * 2 ≡ 6 [MOD 8] by decide), he6] at h4
    exact hxne 2 (by norm_num) (by norm_num) h4
  rcases h5 with h5 | h5
  ·
   rw [h5, one_mul] at hi
   have hcx : c ∈ Subgroup.zpowers x := by
    rw [<- hC]
    exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hi).symm
   obtain ⟨j, hj8, hj⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hx]; decide) hcx
   rw [hx] at hj8; rw [<- hj, he] at hce
   have h6 : x ^ j = x ^ (5 * j) := by
    have h7 : x ^ j * (x * b) = x * (x ^ (5 * j) * b) := by
     rw [hce, mul_assoc, hbxpow]
    have h8 : x * (x ^ j * b) = x * (x ^ (5 * j) * b) := by
     rw [<- h7, <- mul_assoc, <- mul_assoc, <- pow_succ', <- pow_succ]
    exact mul_right_cancel (mul_left_cancel h8)
   have hmod := pow_eq_pow_iff_modEq.mp h6; rw [hx] at hmod
   obtain ⟨k, hk⟩ : ∃ k : ℕ, j = 2 * k := by
    interval_cases j
    ·exact ⟨0, rfl⟩
    ·exact absurd hmod (by decide)
    ·exact ⟨1, rfl⟩
    ·exact absurd hmod (by decide)
    ·exact ⟨2, rfl⟩
    ·exact absurd hmod (by decide)
    ·exact ⟨3, rfl⟩
    ·exact absurd hmod (by decide)
   rw [<- hj, hk, pow_mul, <- he6]; exact Subgroup.pow_mem _ (Subgroup.npow_mem_zpowers e 6) k
  ·
   rw [h5] at hi
   have h6 : (c * b) * x = x * (c * b) := by
    have h7 : x * c = x ^ 4 * c * x := mul_inv_eq_iff_eq_mul.mp hi
    calc (c * b) * x = c * (b * x) := mul_assoc _ _ _
     _ = c * x ^ 4 * x * b := by
       rw [hbx1, show 5 = 4 + 1 from rfl, pow_succ]
       simp only [mul_assoc]
     _ = x ^ 4 * c * x * b := by rw [hx4c]
     _ = x * (c * b) := by rw [<- h7, mul_assoc]
   have hcb : c * b ∈ Subgroup.zpowers x := by
    rw [<- hC]; exact Subgroup.mem_centralizer_singleton_iff.mpr h6
   obtain ⟨j, hj8, hj⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [hx]; decide) hcb
   rw [hx] at hj8; have hc : c = x ^ j * b := by rw [hj, mul_assoc, hbb, mul_one]
   rw [hc, he] at hce
   have h7 : x ^ (j + 5) = x ^ (1 + 5 * j) := by
    have h8 : x ^ j * b * (x * b) = x ^ (j + 5) := by
     calc x ^ j * b * (x * b) = x ^ j * (b * x) * b := by simp only [mul_assoc]
      _ = x ^ j * x ^ 5 * (b * b) := by rw [hbx1]; simp only [mul_assoc]
      _ = x ^ (j + 5) := by rw [hbb, mul_one, <- pow_add]
    have h9 : x * b * (x ^ j * b) = x ^ (1 + 5 * j) := by
     calc x * b * (x ^ j * b) = x * (b * x ^ j) * b := by simp only [mul_assoc]
      _ = x * x ^ (5 * j) * (b * b) := by rw [hbxpow]; simp only [mul_assoc]
      _ = x ^ (1 + 5 * j) := by rw [hbb, mul_one, pow_add, pow_one]
    rw [<- h8, <- h9, hce]
   have hmod := pow_eq_pow_iff_modEq.mp h7; rw [hx] at hmod
   have hodd : Odd j := by
    interval_cases j
    ·exact absurd hmod (by decide)
    ·exact ⟨0, rfl⟩
    ·exact absurd hmod (by decide)
    ·exact ⟨1, rfl⟩
    ·exact absurd hmod (by decide)
    ·exact ⟨2, rfl⟩
    ·exact absurd hmod (by decide)
    ·exact ⟨3, rfl⟩
   rw [hc]; exact hoddmem j hodd
 have heC : e ∈ Subgroup.centralizer ({e} : Set H) :=
  Subgroup.mem_centralizer_singleton_iff.mpr rfl
 obtain ⟨Z, hZ⟩ : ∃ Z : Subgroup (Subgroup.centralizer ({e} : Set H)),
   Z = Subgroup.zpowers (⟨e, heC⟩ : Subgroup.centralizer ({e} : Set H)) := ⟨_, rfl⟩
 have hmemZ : ∀ c : Subgroup.centralizer ({e} : Set H), c ∈ Z ↔ (c : H) ∈ Subgroup.zpowers e := by
  intro c; rw [hZ]; constructor
  ·rintro ⟨k, hk⟩
   exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  ·rintro ⟨k, hk⟩
   exact ⟨k, Subtype.ext (by simpa using hk)⟩
 have hcomm_of_mem : ∀ (c : H), c ∈ Subgroup.zpowers e -> ∀ g : H, g * e = e * g →
   g * c = c * g := by
  rintro c ⟨k, rfl⟩ g hg; exact ((show Commute g e from hg).zpow_right k).eq
 have hZn : Z.Normal := by
  refine ⟨fun n hn g => ?_⟩
  have h1 : g * n * g⁻¹ = n := by
   apply Subtype.ext
   have h2 := hcomm_of_mem (n : H) ((hmemZ n).mp hn) (g : H)
    (Subgroup.mem_centralizer_singleton_iff.mp g.2)
   change (g : H) * (n : H) * (g : H)⁻¹ = (n : H); rw [h2, mul_inv_cancel_right]
  rw [h1]; exact hn
 have hnorm : ∀ c : H, c ∈ Subgroup.centralizer ({e} : Set H) →
   x * c * x⁻¹ ∈ Subgroup.centralizer ({e} : Set H) := by
  intro c hc; have hce : Commute c e := Subgroup.mem_centralizer_singleton_iff.mp hc
  have h1 : Commute (x * c * x⁻¹) (e ^ 5) := by
   rw [<- hxe]; have e1 : x * c * x⁻¹ * (x * e * x⁻¹) = x * (c * e) * x⁻¹ := by group
   have e2 : x * e * x⁻¹ * (x * c * x⁻¹) = x * (e * c) * x⁻¹ := by group
   exact e1.trans ((congrArg (fun t => x * t * x⁻¹) hce.eq).trans e2.symm)
  have h2 := h1.pow_right 5
  rw [<- pow_mul, hepow (show 5 * 5 ≡ 1 [MOD 8] by decide), pow_one] at h2
  exact Subgroup.mem_centralizer_singleton_iff.mpr h2.eq
 let φ : Subgroup.centralizer ({e} : Set H) →* Subgroup.centralizer ({e} : Set H) :=
  MonoidHom.mk' (fun c => ⟨x * (c : H) * x⁻¹, hnorm c c.2⟩) (fun a b => Subtype.ext (by
   change x * ((a : H) * (b : H)) * x⁻¹ = x * (a : H) * x⁻¹ * (x * (b : H) * x⁻¹)
   group))
 have hφ : ∀ c : Subgroup.centralizer ({e} : Set H), ((φ c : Subgroup.centralizer ({e} : Set H)) : H)
   = x * (c : H) * x⁻¹ := fun c => rfl
 have hφZ : Z ≤ Z.comap φ := by
  intro c hc; rw [Subgroup.mem_comap, hmemZ, hφ]; obtain ⟨k, hk⟩ := (hmemZ c).mp hc
  have hk' : e ^ k = (c : H) := hk; rw [<- hk', <- conj_zpow, hxe]
  exact Subgroup.zpow_mem _ (Subgroup.npow_mem_zpowers e 5) k
 let : Fintype (Subgroup.centralizer ({e} : Set H) ⧸ Z) := Fintype.ofFinite _
 obtain ⟨F, hF⟩ : ∃ F : Function.End (Subgroup.centralizer ({e} : Set H) ⧸ Z),
   ∀ q, F q = QuotientGroup.map Z Z φ hφZ q := ⟨fun q => QuotientGroup.map Z Z φ hφZ q,
  fun q => rfl⟩
 have hF2 : F ^ 2 ^ 1 = 1 := by
  rw [pow_one, pow_two]; apply funext; intro q; change F (F q) = q; rw [hF, hF]
  induction q using QuotientGroup.induction_on with
  | H c =>
   rw [QuotientGroup.map_mk, QuotientGroup.map_mk]; congr 1; apply Subtype.ext; rw [hφ, hφ]
   have hx2c : x ^ 2 * (c : H) = (c : H) * x ^ 2 := by
    rw [<- he6]
    exact ((show Commute (c : H) e from
     Subgroup.mem_centralizer_singleton_iff.mp c.2).pow_right 6).symm.eq
   calc x * (x * (c : H) * x⁻¹) * x⁻¹ = x ^ 2 * (c : H) * (x ^ 2)⁻¹ := by
         rw [pow_two]; group
    _ = (c : H) := by rw [hx2c, mul_inv_cancel_right]
 have hmod := @Equiv.Perm.card_fixedPoints_modEq _ _ (Classical.decEq _) F 2 1 _ hF2
 rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at hmod
 have hkey : ∀ q : Subgroup.centralizer ({e} : Set H) ⧸ Z, F q = q -> q = 1 := by
  intro q; rw [hF]
  induction q using QuotientGroup.induction_on with
  | H c =>
   intro hq; rw [QuotientGroup.map_mk] at hq; have h1 : (φ c)⁻¹ * c ∈ Z := QuotientGroup.eq.mp hq
   have h2 : (x * (c : H) * x⁻¹)⁻¹ * (c : H) ∈ Subgroup.zpowers e := (hmemZ _).mp h1
   have h3 : (c : H)⁻¹ * (x * (c : H) * x⁻¹) ∈ Subgroup.zpowers e := by
    have e1 : (c : H)⁻¹ * (x * (c : H) * x⁻¹) = ((x * (c : H) * x⁻¹)⁻¹ * (c : H))⁻¹ := by group
    rw [e1]; exact Subgroup.inv_mem _ h2
   obtain ⟨i, -, hi⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [heo]; decide) h3
   have hce : Commute (c : H) e := Subgroup.mem_centralizer_singleton_iff.mp c.2
   have h4 := hA (c : H) hce.eq i
    ((inv_mul_eq_iff_eq_mul.mp hi.symm).trans (hce.pow_right i).eq)
   exact (QuotientGroup.eq_one_iff c).mpr ((hmemZ c).mpr h4)
 have hfp : Nat.card (Function.fixedPoints F) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun p q => Subtype.ext ((hkey p.1 p.2).trans (hkey q.1 q.2).symm)⟩, ⟨⟨1, ?_⟩⟩⟩
  change F 1 = 1; rw [hF, map_one]
 rw [hfp] at hmod
 obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Nat.card (Subgroup.centralizer ({e} : Set H) ⧸ Z) := ⟨_, rfl⟩
 rw [<- hm] at hmod
 have hmodd : Odd m := by
  have h1 : m % 2 = 1 % 2 := hmod; exact Nat.odd_iff.mpr (by omega)
 have hpowm : ∀ c : H, c * e = e * c -> c ^ m ∈ Subgroup.zpowers e := by
  intro c hce
  have hcC : c ∈ Subgroup.centralizer ({e} : Set H) :=
   Subgroup.mem_centralizer_singleton_iff.mpr hce
  have h1 : ((⟨c, hcC⟩ : Subgroup.centralizer ({e} : Set H)) : _ ⧸ Z) ^ m = 1 := by
   rw [hm]; exact pow_card_eq_one'
  rw [<- QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hmemZ] at h1; exact h1
 apply le_antisymm
 swap
 ·exact Subgroup.zpowers_le.mpr heC
 intro c hcC; have hce : c * e = e * c := Subgroup.mem_centralizer_singleton_iff.mp hcC
 have hc8 : c ^ 8 = 1 := by
  obtain ⟨k, -, hk⟩ := exists_pow_lt_orderOf_of_mem_zpowers (by rw [heo]; decide) (hpowm c hce)
  have hum : (c ^ 8) ^ m = 1 := by
   rw [<- pow_mul, mul_comm, pow_mul, <- hk, <- pow_mul, mul_comm, pow_mul, he8, one_pow]
  have hmpos : 0 < m := hmodd.pos
  have hcop8 : Nat.Coprime 8 m := by
   have h2 : Nat.Coprime 2 m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hmodd.not_two_dvd_nat
   exact (show Nat.Coprime (2 ^ 3) m from Nat.Coprime.pow_left 3 h2)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  have hcopn : n.Coprime m := by
   rw [hn]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hav : Commute e (c ^ 8) := ((show Commute c e from hce).pow_left 8).symm
  obtain ⟨g, hg1, hg2⟩ := exists_conj_pow_pair_of_rational hr hav he8 hum hcop8
   (Nat.coprime_one_left 8) hcopn
  rw [pow_one] at hg1
  have hginv : g * c ^ 8 * g⁻¹ = (c ^ 8)⁻¹ := by
   rw [hg2]; exact eq_inv_of_mul_eq_one_left (by rw [<- pow_succ, <- hn, hum])
  have hge : g * e = e * g := mul_inv_eq_iff_eq_mul.mp hg1
  have h1 := conj_pow_eq_inv_of_odd hginv hmodd
  have h2 : g ^ m * c ^ 8 = c ^ 8 * g ^ m :=
   (hcomm_of_mem (g ^ m) (hpowm g hge) (c ^ 8) hav.symm.eq).symm
  rw [h2, mul_inv_cancel_right] at h1
  have h3 : (c ^ 8) ^ 2 = 1 := by
   rw [pow_two]
   calc c ^ 8 * c ^ 8 = (c ^ 8)⁻¹ * c ^ 8 := by rw [<- h1]
    _ = 1 := inv_mul_cancel _
  obtain ⟨k', hk'⟩ := hmodd; rw [hk', pow_succ, pow_mul, h3, one_pow, one_mul] at hum; exact hum
 have hmm : m * m ≡ 1 [MOD 8] := by
  have h1 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
   have h2 := Nat.odd_iff.mp hmodd; omega
  change m * m % 8 = 1 % 8; rw [Nat.mul_mod]; rcases h1 with h1 | h1 | h1 | h1 <;> rw [h1]
 have hcm : c = (c ^ m) ^ m := by
  rw [<- pow_mul]; exact ((pow_eq_pow_of_modEq_of_pow_eq_one hc8 hmm).trans (pow_one c)).symm
 rw [hcm]; exact Subgroup.pow_mem _ (hpowm c hce) m
end O1

-- ===== M8 =====

section M8
def restrictAct {H : Type*} [Group H] {V : Type*} [CommGroup V] (act : H →* MulAut V)
  (K : Subgroup H) (W : Subgroup V) (hKW : ∀ k ∈ K, ∀ w ∈ W, act k w ∈ W) :
  K →* MulAut W where
 toFun k :=
  {toFun := fun w => ⟨act (k : H) (w : V), hKW k k.2 w w.2⟩
   invFun := fun w => ⟨act ((k : H)⁻¹) (w : V), hKW _ (K.inv_mem k.2) w w.2⟩
   left_inv := fun w => Subtype.ext (by
    change act ((k : H)⁻¹) (act (k : H) (w : V)) = (w : V)
    exact act_inv_apply_eq rfl)
   right_inv := fun w => Subtype.ext (by
    change act (k : H) (act ((k : H)⁻¹) (w : V)) = (w : V)
    rw [<- act_mul_apply, mul_inv_cancel, act_one_apply])
   map_mul' := fun a b => Subtype.ext (map_mul (act (k : H)) (a : V) (b : V)) }
 map_one' := by
  apply MulEquiv.ext; intro w; apply Subtype.ext; change act ((1 : K) : H) (w : V) = (w : V)
  rw [Subgroup.coe_one, act_one_apply]
 map_mul' := fun a b => by
  apply MulEquiv.ext; intro w; apply Subtype.ext
  change act ((a * b : K) : H) (w : V) = act (a : H) (act (b : H) (w : V))
  rw [Subgroup.coe_mul, act_mul_apply]
end M8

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

theorem mem_eigen {V : Type*} [CommGroup V] {e : MulAut V} {n : ℕ} {v : V} :
  v ∈ (e.toMonoidHom.eqLocus (powMonoidHom n)) ↔ e v = v ^ n := Iff.rfl
end M4

-- ===== Three =====

section Three
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end Three

-- ===== O8a =====

section O8a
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

-- ===== M4Three =====

section GroupLemmas
end GroupLemmas

section M4Three
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end M4Three

section Tools3
end Tools3

-- ===== M4Base3 =====

section Averaging
variable {H : Type*} [Group H] {V : Type*} [CommGroup V] {act : H →* MulAut V} {x : H}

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
theorem mem_fixSub {e : MulAut V} {v : V} : v ∈ fixSub e ↔ e v = v := Iff.rfl
theorem mem_invSub {e : MulAut V} {v : V} : v ∈ invSub e ↔ e v = v⁻¹ := Iff.rfl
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

end M4R1

section Twisted
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end Twisted

section ThreeAlg
end ThreeAlg

section MovedSq
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end MovedSq

section GroupTools
variable {G : Type*} [Group G]

end GroupTools

section R1
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end R1

section Centre
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end Centre

section NormalFour
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end NormalFour

section NormalFourThree
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end NormalFourThree

section NormalFourEnd
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end NormalFourEnd

section P16
variable {G : Type} [Group G] {G₁ : Subgroup G} {x : G}

end P16

section P3End
variable {G : Type} [Group G] {X S : G}

end P3End

section P3Prime
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end P3Prime

-- ===== TCentral =====

section TCentral
theorem eq_of_pow_eq_pow_of_coprime_five {V : Type*} [CommGroup V] (h5 : ∀ v : V, v ^ 5 = 1)
  {k : ℕ} (hk : k.Coprime 5) {a b : V} (hab : a ^ k = b ^ k) : a = b := by
 obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hk (by norm_num)
 have key : ∀ c : V, c = (c ^ k) ^ m := fun c => by
  rw [<- pow_mul]; have h := pow_eq_pow_of_mod_five (h5 c) (a := 1) (b := k * m) (by omega)
  rw [pow_one] at h; exact h
 rw [key a, key b, hab]
theorem act_eq_of_fixed_point_free {H V : Type*} [Group H] [CommGroup V]
  (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1) {x : H}
  (hfpf : ∀ v : V, act x v = v -> v = 1)
  (B : Subgroup H) [Finite B] (h5B : (Nat.card B).Coprime 5)
  (hxB : ∀ c ∈ B, x * c * x⁻¹ ∈ B) (U : Subgroup V) (hBU : ∀ c ∈ B, ∀ u ∈ U, act c u ∈ U)
  (hxU : ∀ u ∈ U, act x u ∈ U) {n : ℕ} (hn : 0 < n) (hxn : ∀ u ∈ U, act (x ^ n) u = u)
  (hfix : ∀ j : ℕ, 0 < j -> j < n -> ∀ c ∈ B, x ^ j * c = c * x ^ j -> c = 1) :
  ∀ c ∈ B, ∀ u ∈ U, act c u = u := by
 classical
 have : Fintype B := Fintype.ofFinite B
 have hxjB : ∀ (j : ℕ) (c : H), c ∈ B -> x ^ j * c * (x ^ j)⁻¹ ∈ B := by
  intro j
  induction j with
  | zero =>
   intro c hc; rw [pow_zero, one_mul, inv_one, mul_one]; exact hc
  | succ j ih =>
   intro c hc
   have e : x ^ (j + 1) * c * (x ^ (j + 1))⁻¹ = x * (x ^ j * c * (x ^ j)⁻¹) * x⁻¹ := by
    rw [pow_succ']; group
   rw [e]; exact hxB _ (ih c hc)
 have hxjU : ∀ (j : ℕ) (u : V), u ∈ U -> act (x ^ j) u ∈ U := by
  intro j
  induction j with
  | zero =>
   intro u hu; rw [pow_zero, act_one_apply]; exact hu
  | succ j ih =>
   intro u hu; rw [pow_succ', act_mul_apply]; exact hxU _ (ih u hu)
 have hT : ∀ u ∈ U, ∏ j ∈ Finset.range n, act (x ^ j) u = 1 := by
  intro u hu; apply hfpf; rw [map_prod]
  have h1 : ∀ j : ℕ, act x (act (x ^ j) u) = act (x ^ (j + 1)) u := fun j => by
   rw [pow_succ', act_mul_apply]
  rw [Finset.prod_congr rfl (fun j _ => h1 j)]
  have h2 := Finset.prod_range_succ (fun j => act (x ^ j) u) n
  have h3 := Finset.prod_range_succ' (fun j => act (x ^ j) u) n
  rw [h2] at h3
  have h4 : act (x ^ n) u = act (x ^ 0) u := by
   rw [hxn u hu, pow_zero, act_one_apply]
  rw [h4] at h3; exact (mul_right_cancel h3).symm
 let S : V -> V := fun u => ∏ c : B, act (c : H) u
 have hSfix : ∀ c ∈ B, ∀ u : V, act c (S u) = S u := by
  intro c hc u; change act c (∏ c' : B, act (c' : H) u) = ∏ c' : B, act (c' : H) u; rw [map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft (⟨c, hc⟩ : B)) _ _ (fun c' => by
   rw [Equiv.coe_mulLeft, Subgroup.coe_mul, act_mul_apply])
 intro c hc u hu
 have hP : ∀ d : B, ∏ j ∈ Finset.range n, act ((d : H) * x ^ j * (d : H)⁻¹) u = 1 := by
  intro d
  have h1 : ∀ j : ℕ, act ((d : H) * x ^ j * (d : H)⁻¹) u =
    act (d : H) (act (x ^ j) (act (d : H)⁻¹ u)) := fun j => by
   rw [act_mul_apply, act_mul_apply]
  rw [Finset.prod_congr rfl (fun j _ => h1 j), <- map_prod,
   hT _ (hBU _ (B.inv_mem d.2) u hu), map_one]
 have hG : ∏ j ∈ Finset.range n, ∏ d : B, act ((d : H) * x ^ j * (d : H)⁻¹) u = 1 := by
  rw [Finset.prod_comm]; exact Finset.prod_eq_one (fun d _ => hP d)
 have hG0 : ∏ d : B, act ((d : H) * x ^ 0 * (d : H)⁻¹) u = u ^ Nat.card B := by
  have h1 : ∀ d : B, act ((d : H) * x ^ 0 * (d : H)⁻¹) u = u := fun d => by
   rw [pow_zero, mul_one, mul_inv_cancel, act_one_apply]
  rw [Finset.prod_congr rfl (fun d _ => h1 d), Finset.prod_const, Finset.card_univ,
   Nat.card_eq_fintype_card]
 have hGj : ∀ j : ℕ, 0 < j -> j < n →
   ∏ d : B, act ((d : H) * x ^ j * (d : H)⁻¹) u = S (act (x ^ j) u) := by
  intro j hj0 hjn
  have hmem : ∀ d : B, (d : H) * (x ^ j * (d : H)⁻¹ * (x ^ j)⁻¹) ∈ B := fun d =>
   B.mul_mem d.2 (hxjB j _ (B.inv_mem d.2))
  let φ : B -> B := fun d => ⟨(d : H) * (x ^ j * (d : H)⁻¹ * (x ^ j)⁻¹), hmem d⟩
  have hφinj : Function.Injective φ := by
   intro d d' hdd
   have h1 : (d : H) * (x ^ j * (d : H)⁻¹ * (x ^ j)⁻¹) =
     (d' : H) * (x ^ j * (d' : H)⁻¹ * (x ^ j)⁻¹) := congrArg Subtype.val hdd
   have hk : (d' : H)⁻¹ * (d : H) ∈ B := B.mul_mem (B.inv_mem d'.2) d.2
   have h2 : x ^ j * ((d' : H)⁻¹ * (d : H)) = ((d' : H)⁻¹ * (d : H)) * x ^ j := by
    have ha : x ^ j * (d : H)⁻¹ * (x ^ j)⁻¹ ∈ B := hxjB j _ (B.inv_mem d.2)
    have hb : x ^ j * (d' : H)⁻¹ * (x ^ j)⁻¹ ∈ B := hxjB j _ (B.inv_mem d'.2)
    have h3 : (d' : H)⁻¹ * (d : H) =
      (x ^ j * (d' : H)⁻¹ * (x ^ j)⁻¹) * (x ^ j * (d : H)⁻¹ * (x ^ j)⁻¹)⁻¹ := by
     have h4 : (d' : H)⁻¹ * ((d : H) * (x ^ j * (d : H)⁻¹ * (x ^ j)⁻¹)) =
       x ^ j * (d' : H)⁻¹ * (x ^ j)⁻¹ := by
      rw [h1, inv_mul_cancel_left]
     rw [<- h4]; group
    have h5' : (x ^ j * (d' : H)⁻¹ * (x ^ j)⁻¹) * (x ^ j * (d : H)⁻¹ * (x ^ j)⁻¹)⁻¹ =
      x ^ j * ((d' : H)⁻¹ * (d : H)) * (x ^ j)⁻¹ := by
     group
    rw [h5'] at h3
    calc x ^ j * ((d' : H)⁻¹ * (d : H))
      = (x ^ j * ((d' : H)⁻¹ * (d : H)) * (x ^ j)⁻¹) * x ^ j := by group
     _ = ((d' : H)⁻¹ * (d : H)) * x ^ j := by rw [<- h3]
   have h6 := hfix j hj0 hjn _ hk h2; apply Subtype.ext; exact (inv_mul_eq_one.mp h6).symm
  have hφbij : Function.Bijective φ := Finite.injective_iff_bijective.mp hφinj
  exact Fintype.prod_bijective φ hφbij _ _ (fun d => by
   change act ((d : H) * x ^ j * (d : H)⁻¹) u =
    act ((d : H) * (x ^ j * (d : H)⁻¹ * (x ^ j)⁻¹)) (act (x ^ j) u)
   rw [<- act_mul_apply]; congr 2
   group)
 obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
 rw [Finset.prod_range_succ', hG0] at hG
 have hG' : ∏ j ∈ Finset.range m, ∏ d : B, act ((d : H) * x ^ (j + 1) * (d : H)⁻¹) u =
   S (∏ j ∈ Finset.range m, act (x ^ (j + 1)) u) := by
  rw [Finset.prod_congr rfl (fun j hj => hGj (j + 1) (by omega)
   (by have := Finset.mem_range.mp hj; omega))]
  change ∏ j ∈ Finset.range m, ∏ d : B, act (d : H) (act (x ^ (j + 1)) u) =
   ∏ d : B, act (d : H) (∏ j ∈ Finset.range m, act (x ^ (j + 1)) u)
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun d _ => (map_prod (act (d : H)) _ _).symm)
 rw [hG'] at hG
 have hpow : u ^ Nat.card B = (S (∏ j ∈ Finset.range m, act (x ^ (j + 1)) u))⁻¹ :=
  eq_inv_of_mul_eq_one_right hG
 apply eq_of_pow_eq_pow_of_coprime_five h5 h5B; rw [<- map_pow, hpow, map_inv, hSfix c hc]
theorem eq_one_of_pow_three_pow_of_pow_two_pow {G : Type*} [Group G] {g : G} {k m : ℕ}
  (h3 : g ^ 3 ^ k = 1) (h2 : g ^ 2 ^ m = 1) : g = 1 := by
 have hd : orderOf g ∣ Nat.gcd (3 ^ k) (2 ^ m) :=
  Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h3) (orderOf_dvd_of_pow_eq_one h2)
 have hc : Nat.gcd (3 ^ k) (2 ^ m) = 1 := Nat.Coprime.pow k m (by norm_num)
 rw [hc, Nat.dvd_one] at hd; exact orderOf_eq_one_iff.mp hd
theorem eq_one_of_inv_eq_of_isPGroup_three {G : Type*} [Group G] (hG : IsPGroup 3 G) {g : G}
  (h : g⁻¹ = g) : g = 1 := by
 obtain ⟨k, hk⟩ := hG g; refine eq_one_of_pow_three_pow_of_pow_two_pow hk (m := 1) ?_
 rw [pow_one, pow_two]; nth_rewrite 1 [<- h]; exact inv_mul_cancel g
theorem exists_eq_sq_pow_of_pow_three_pow {G : Type*} [Group G] {g : G} {k : ℕ}
  (hg : g ^ 3 ^ k = 1) : ∃ q : ℕ, g = (g * g) ^ q := by
 obtain ⟨q, hq⟩ : Odd (3 ^ k) := Odd.pow (by decide)
 refine ⟨q + 1, ?_⟩
 rw [<- pow_two, <- pow_mul, show 2 * (q + 1) = 3 ^ k + 1 by omega, pow_succ, hg, one_mul]
theorem commute_of_commute_sq_of_isPGroup_three {G : Type*} [Group G] (hG : IsPGroup 3 G)
  {c i : G} (h : c * (i * i) = i * i * c) : c * i = i * c := by
 obtain ⟨k, hk⟩ := hG i; obtain ⟨q, hq⟩ := exists_eq_sq_pow_of_pow_three_pow hk
 have hc : Commute c ((i * i) ^ q) := Commute.pow_right h q; rw [<- hq] at hc; exact hc
theorem apply_eq_of_sq_apply_eq_of_pow_three_pow {V : Type*} [Group V] {f : MulAut V} {k : ℕ}
  (hf : f ^ 3 ^ k = 1) {v : V} (h : f (f v) = v) : f v = v := by
 obtain ⟨q, hq⟩ := exists_eq_sq_pow_of_pow_three_pow hf
 have hp : ∀ n : ℕ, ((f * f) ^ n) v = v := by
  intro n
  induction n with
  | zero => rw [pow_zero, MulAut.one_apply]
  | succ n ih => rw [pow_succ, MulAut.mul_apply, MulAut.mul_apply, h, ih]
 have h1 := hp q; rw [<- hq] at h1; exact h1
structure HCore (G V : Type*) [Group G] [CommGroup V] (ξ β : MulAut G) (ρ : G →* MulAut V)
  (X : MulAut V) : Prop where
 pgroup : IsPGroup 3 G
 xi8 : ξ ^ 8 = 1
 beta2 : ∀ g : G, β (β g) = g
 beta_xi : ∀ g : G, β (ξ g) = (ξ ^ 5) (β g)
 xi_fix : ∀ g : G, ξ g = g -> g = 1
 xi_beta_fix : ∀ g : G, ξ (β g) = g -> g = 1
 pow_five : ∀ v : V, v ^ 5 = 1
 inj : Function.Injective ρ
 fpf : ∀ v : V, X v = v -> v = 1
 X8 : X ^ 8 = 1
 compat : ∀ (g : G) (v : V), X (ρ g v) = ρ (ξ g) (X v)
 min : ∀ K : Subgroup G, K ≠ ⊤ -> (∀ k ∈ K, ξ k ∈ K) -> (∀ k ∈ K, β k ∈ K) →
  ∀ k ∈ K, (ξ ^ 4) k = k
 not_central : ∃ g : G, (ξ ^ 4) g ≠ g
section Core
universe v
variable {G : Type u} {V : Type v} [Group G] [CommGroup V] {ξ β : MulAut G} {ρ : G →* MulAut V}
  {X : MulAut V}

theorem HCore.pow_pow (_h : HCore G V ξ β ρ X) (i j : ℕ) (g : G) :
  (ξ ^ i) ((ξ ^ j) g) = (ξ ^ (i + j)) g := by
 rw [<- MulAut.mul_apply, <- pow_add]
theorem HCore.pow_mod (h : HCore G V ξ β ρ X) {i j : ℕ} (hij : i ≡ j [MOD 8]) (g : G) :
  (ξ ^ i) g = (ξ ^ j) g := by
 rw [pow_eq_pow_of_modEq_of_pow_eq_one h.xi8 hij]
theorem HCore.tau_tau (h : HCore G V ξ β ρ X) (g : G) : (ξ ^ 4) ((ξ ^ 4) g) = g := by
 rw [h.pow_pow, h.pow_mod (j := 0) (by decide), pow_zero, MulAut.one_apply]
theorem HCore.xi_pow (_h : HCore G V ξ β ρ X) (j : ℕ) (g : G) :
  ξ ((ξ ^ j) g) = (ξ ^ j) (ξ g) := by
 rw [<- MulAut.mul_apply, <- MulAut.mul_apply, <- pow_succ', <- pow_succ]
theorem HCore.beta_pow (h : HCore G V ξ β ρ X) (k : ℕ) (g : G) :
  β ((ξ ^ k) g) = (ξ ^ (5 * k)) (β g) := by
 induction k generalizing g with
 | zero => simp
 | succ k ih =>
  rw [pow_succ', MulAut.mul_apply, show 5 * (k + 1) = 5 + 5 * k by ring, <- h.pow_pow, <- ih,
   <- h.beta_xi]
theorem HCore.beta_tau (h : HCore G V ξ β ρ X) (g : G) : β ((ξ ^ 4) g) = (ξ ^ 4) (β g) := by
 rw [h.beta_pow, h.pow_mod (i := 5 * 4) (j := 4) (by decide)]
theorem HCore.xi_beta (h : HCore G V ξ β ρ X) (g : G) : ξ (β g) = β ((ξ ^ 5) g) := by
 rw [h.beta_pow, h.pow_mod (i := 5 * 5) (j := 1) (by decide), pow_one]
theorem apply_mem_closure_of_forall {G : Type*} [Group G] (φ : MulAut G) {S : Set G}
  (hS : ∀ s ∈ S, φ s ∈ S) : ∀ k ∈ Subgroup.closure S, φ k ∈ Subgroup.closure S := by
 intro k hk
 have hle : Subgroup.closure S ≤ (Subgroup.closure S).comap φ.toMonoidHom := by
  rw [Subgroup.closure_le]; intro s hs; exact Subgroup.subset_closure (hS s hs)
 exact hle hk
theorem apply_mem_commutator {G : Type*} [Group G] (φ : MulAut G) :
  ∀ k ∈ commutator G, φ k ∈ commutator G := by
 intro k hk
 have hle : commutator G ≤ (commutator G).comap φ.toMonoidHom := by
  rw [commutator_def, Subgroup.commutator_le]; intro g₁ _ g₂ _
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
 exact hle hk
theorem HCore.structure [Finite G] (h : HCore G V ξ β ρ X)
  (hab : ∀ K : Subgroup G, (∀ a ∈ K, ∀ c ∈ K, a * c = c * a) -> (∀ k ∈ K, ξ k ∈ K) →
   ∀ k ∈ K, (ξ ^ 4) k = k) :
  (∀ P : G -> Prop, P 1 -> (∀ g k, P g -> P k -> P (g * k)) -> (∀ g, P g -> P g⁻¹) →
   (∀ d, (ξ ^ 4) d = d⁻¹ -> P d) -> ∀ d, P d) ∧
  (∀ g k : G, (ξ ^ 4) (g * k * g⁻¹ * k⁻¹) = g * k * g⁻¹ * k⁻¹) ∧
  (∀ c : G, (ξ ^ 4) c = c -> ∀ g, c * g = g * c) ∧
  (∀ g : G, (∀ k, g * k = k * g) -> (ξ ^ 4) g = g) := by
 classical
 have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; obtain ⟨g₀, hg₀⟩ := h.not_central
 let I : Set G := {d | (ξ ^ 4) d = d⁻¹}
 have hIξ : ∀ d ∈ I, ξ d ∈ I := fun d hd => by
  change (ξ ^ 4) (ξ d) = (ξ d)⁻¹; rw [<- h.xi_pow, show (ξ ^ 4) d = d⁻¹ from hd, map_inv]
 have hIβ : ∀ d ∈ I, β d ∈ I := fun d hd => by
  change (ξ ^ 4) (β d) = (β d)⁻¹; rw [<- h.beta_tau, show (ξ ^ 4) d = d⁻¹ from hd, map_inv]
 have hIeq : Subgroup.closure I = ⊤ := by
  by_contra hne; apply hg₀
  have hcent := h.min (Subgroup.closure I) hne (apply_mem_closure_of_forall ξ hIξ)
   (apply_mem_closure_of_forall β hIβ)
  have hi : g₀⁻¹ * (ξ ^ 4) g₀ ∈ I := by
   change (ξ ^ 4) (g₀⁻¹ * (ξ ^ 4) g₀) = (g₀⁻¹ * (ξ ^ 4) g₀)⁻¹
   rw [map_mul, map_inv, h.tau_tau, mul_inv_rev, inv_inv]
  have h1 := hcent _ (Subgroup.subset_closure hi)
  have h2 : (g₀⁻¹ * (ξ ^ 4) g₀)⁻¹ = g₀⁻¹ * (ξ ^ 4) g₀ := by
   rw [<- show (ξ ^ 4) (g₀⁻¹ * (ξ ^ 4) g₀) = (g₀⁻¹ * (ξ ^ 4) g₀)⁻¹ from hi]
   exact h1
  have h3 := eq_one_of_inv_eq_of_isPGroup_three h.pgroup h2; exact (inv_mul_eq_one.mp h3).symm
 have hA4 : ∀ P : G -> Prop, P 1 -> (∀ g k, P g -> P k -> P (g * k)) -> (∀ g, P g -> P g⁻¹) →
   (∀ d, (ξ ^ 4) d = d⁻¹ -> P d) -> ∀ d, P d := by
  intro P h1 hmul hinv hI d
  have hd : d ∈ Subgroup.closure I := by
   rw [hIeq]; exact Subgroup.mem_top d
  induction hd using Subgroup.closure_induction with
  | mem d hd => exact hI d hd
  | one => exact h1
  | mul a c _ _ ha hc => exact hmul a c ha hc
  | inv a _ ha => exact hinv a ha
 have hA1 : ∀ g k : G, (ξ ^ 4) (g * k * g⁻¹ * k⁻¹) = g * k * g⁻¹ * k⁻¹ := by
  have : Nontrivial G := ⟨⟨(ξ ^ 4) g₀, g₀, hg₀⟩⟩
  have : Group.IsNilpotent G := h.pgroup.isNilpotent
  have hne : commutator G ≠ ⊤ := (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have hcent := h.min (commutator G) hne (apply_mem_commutator ξ) (apply_mem_commutator β)
  intro g k
  have hmem := Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top k)
  rw [<- commutator_def, commutatorElement_def] at hmem; exact hcent _ hmem
 have hA2 : ∀ c : G, (ξ ^ 4) c = c -> ∀ g, c * g = g * c := by
  intro c hc; apply hA4 (fun g => c * g = g * c)
  ·rw [mul_one, one_mul]
  ·intro g k hg hk
   rw [<- mul_assoc, hg, mul_assoc, hk, mul_assoc]
  ·intro g hg
   rw [eq_inv_mul_iff_mul_eq, <- mul_assoc, <- hg, mul_assoc, mul_inv_cancel, mul_one]
  ·intro i hi
   have he := hA1 c i; rw [map_mul, map_mul, map_mul, map_inv, map_inv, hc, hi, inv_inv] at he
   have h4 : i⁻¹ * c⁻¹ * i = i * c⁻¹ * i⁻¹ := by
    have he' : c * (i⁻¹ * c⁻¹ * i) = c * (i * c⁻¹ * i⁻¹) := by
     simpa only [mul_assoc] using he
    exact mul_left_cancel he'
   have h3 : c⁻¹ * (i * i) = i * i * c⁻¹ := by
    calc c⁻¹ * (i * i) = i * (i⁻¹ * c⁻¹ * i) * i := by group
     _ = i * (i * c⁻¹ * i⁻¹) * i := by rw [h4]
     _ = i * i * c⁻¹ := by group
   have h2 : c * (i * i) = i * i * c := by
    calc c * (i * i) = c * (i * i * c⁻¹) * c := by group
     _ = c * (c⁻¹ * (i * i)) * c := by rw [h3]
     _ = i * i * c := by group
   exact commute_of_commute_sq_of_isPGroup_three h.pgroup h2
 have hA3 : ∀ g : G, (∀ k, g * k = k * g) -> (ξ ^ 4) g = g := by
  intro g hg
  refine hab (Subgroup.center G) ?_ ?_ g (Subgroup.mem_center_iff.mpr fun k => (hg k).symm)
  ·intro a ha c _
   exact (Subgroup.mem_center_iff.mp ha c).symm
  ·intro k hk
   rw [Subgroup.mem_center_iff] at hk ⊢
   intro g'; have h1 := hk (ξ⁻¹ g'); have h2 := congrArg ξ h1
   rw [map_mul, map_mul, MulAut.apply_inv_self] at h2; exact h2
 exact ⟨hA4, hA1, hA2, hA3⟩
theorem exists_hom_commGroup_of_central {G : Type u} [Group G] (C : Subgroup G)
  (hcent : ∀ c ∈ C, ∀ g : G, c * g = g * c) (hcomm : ∀ g k : G, g * k * g⁻¹ * k⁻¹ ∈ C) :
  ∃ (A : Type u) (_ : CommGroup A) (π : G →* A), ∀ g : G, π g = 1 ↔ g ∈ C := by
 have hN : C.Normal := ⟨fun c hc g => by
  have e : g * c * g⁻¹ = c := by rw [<- hcent c hc g, mul_inv_cancel_right]
  rw [e]
  exact hc⟩
 let instA : CommGroup (G ⧸ C) :=
  { (inferInstance : Group (G ⧸ C)) with
   mul_comm := fun a b => by
    refine QuotientGroup.induction_on a (fun g => ?_)
    refine QuotientGroup.induction_on b (fun k => ?_)
    rw [<- QuotientGroup.mk_mul, <- QuotientGroup.mk_mul, QuotientGroup.eq]
    have hm := hcomm k⁻¹ g⁻¹; rw [inv_inv, inv_inv] at hm
    have e : (g * k)⁻¹ * (k * g) = k⁻¹ * g⁻¹ * k * g := by group
    rw [e]
    exact hm }
 exact ⟨G ⧸ C, instA, QuotientGroup.mk' C, fun g => by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]⟩
theorem HCore.exists_hom (_h : HCore G V ξ β ρ X)
  (hA1 : ∀ g k : G, (ξ ^ 4) (g * k * g⁻¹ * k⁻¹) = g * k * g⁻¹ * k⁻¹)
  (hA2 : ∀ c : G, (ξ ^ 4) c = c -> ∀ g, c * g = g * c) :
  ∃ (A : Type u) (_ : CommGroup A) (π : G →* A), ∀ g : G, π g = 1 ↔ (ξ ^ 4) g = g := by
 let C : Subgroup G :=
  {carrier := {g | (ξ ^ 4) g = g}
   mul_mem' := fun {a b} ha hb => by
    change (ξ ^ 4) (a * b) = a * b
    rw [map_mul, show (ξ ^ 4) a = a from ha, show (ξ ^ 4) b = b from hb]
   one_mem' := map_one (ξ ^ 4)
   inv_mem' := fun {a} ha => by
    change (ξ ^ 4) a⁻¹ = a⁻¹
    rw [map_inv, show (ξ ^ 4) a = a from ha] }
 obtain ⟨A, instA, π, hπ⟩ := exists_hom_commGroup_of_central C (fun c hc g => hA2 c hc g)
  (fun g k => hA1 g k)
 exact ⟨A, instA, π, fun g => (hπ g).trans Iff.rfl⟩
theorem HCore.quotient_facts (h : HCore G V ξ β ρ X) {A : Type*} [CommGroup A] (π : G →* A)
  (hπ : ∀ g : G, π g = 1 ↔ (ξ ^ 4) g = g)
  (hA1 : ∀ g k : G, (ξ ^ 4) (g * k * g⁻¹ * k⁻¹) = g * k * g⁻¹ * k⁻¹) :
  (∀ g, π ((ξ ^ 4) g) = (π g)⁻¹) ∧ (∀ g k, π g = π k -> π (ξ g) = π (ξ k)) ∧
  (∀ g k, π g = π k -> π (β g) = π (β k)) ∧ (∀ g, π g ^ 3 = 1) := by
 have hinvξ : ∀ g, π g = 1 -> π (ξ g) = 1 := fun g hg => by
  rw [hπ] at hg ⊢
  rw [<- h.xi_pow, hg]
 have hinvβ : ∀ g, π g = 1 -> π (β g) = 1 := fun g hg => by
  rw [hπ] at hg ⊢
  rw [<- h.beta_tau, hg]
 have hcong : ∀ φ : MulAut G, (∀ g, π g = 1 -> π (φ g) = 1) →
   ∀ g k, π g = π k -> π (φ g) = π (φ k) := by
  intro φ hφ g k hgk; have h1 : π (g⁻¹ * k) = 1 := by rw [map_mul, map_inv, hgk, inv_mul_cancel]
  have h2 := hφ _ h1; rw [map_mul, map_inv, map_mul, map_inv] at h2; exact inv_mul_eq_one.mp h2
 have h3 : ∀ g, π ((ξ ^ 4) g) = (π g)⁻¹ := by
  intro g
  have hc : (ξ ^ 4) ((g * (ξ ^ 4) g)⁻¹ * (ξ ^ 4) (g * (ξ ^ 4) g)) =
    (g * (ξ ^ 4) g)⁻¹ * (ξ ^ 4) (g * (ξ ^ 4) g) := by
   have e : (g * (ξ ^ 4) g)⁻¹ * (ξ ^ 4) (g * (ξ ^ 4) g) =
     ((ξ ^ 4) g)⁻¹ * g⁻¹ * (((ξ ^ 4) g)⁻¹)⁻¹ * (g⁻¹)⁻¹ := by
    rw [map_mul, h.tau_tau]; group
   rw [e]; exact hA1 _ _
  have hc' : (ξ ^ 4) ((g * (ξ ^ 4) g)⁻¹ * (ξ ^ 4) (g * (ξ ^ 4) g)) =
    ((g * (ξ ^ 4) g)⁻¹ * (ξ ^ 4) (g * (ξ ^ 4) g))⁻¹ := by
   rw [map_mul, map_inv, h.tau_tau, mul_inv_rev, inv_inv]
  have h1 := eq_one_of_inv_eq_of_isPGroup_three h.pgroup (hc'.symm.trans hc)
  have h2 : (ξ ^ 4) (g * (ξ ^ 4) g) = g * (ξ ^ 4) g := (inv_mul_eq_one.mp h1).symm
  have h4 := (hπ _).mpr h2; rw [map_mul] at h4; exact eq_inv_of_mul_eq_one_right h4
 have hcube : ∀ g, π g ^ 3 = 1 := by
  by_contra hne; let K : Subgroup G := ((powMonoidHom 3 : A →* A).comp π).ker
  have hK : ∀ g, g ∈ K ↔ π g ^ 3 = 1 := fun g => by
   rw [MonoidHom.mem_ker]; rfl
  have hKne : K ≠ ⊤ := by
   intro htop; apply hne; intro g; rw [<- hK, htop]; exact Subgroup.mem_top g
  have hKinv : ∀ φ : MulAut G, (∀ g, π g = 1 -> π (φ g) = 1) -> ∀ k ∈ K, φ k ∈ K := by
   intro φ hφ k hk; rw [hK, <- map_pow] at hk; rw [hK, <- map_pow, <- map_pow]; exact hφ _ hk
  have hfixK := h.min K hKne (hKinv ξ hinvξ) (hKinv β hinvβ)
  have hstep : ∀ g, π g ^ 3 = 1 -> π g = 1 := fun g hg =>
   (hπ g).mpr (hfixK g ((hK g).mpr hg))
  have hall : ∀ g, π g = 1 := by
   intro g; obtain ⟨m, hm⟩ := h.pgroup g
   have hm' : π g ^ 3 ^ m = 1 := by rw [<- map_pow, hm, map_one]
   clear hm
   induction m with
   | zero => rwa [pow_zero, pow_one] at hm'
   | succ m ih =>
    apply ih
    have h1 : (π g ^ 3 ^ m) ^ 3 = 1 := by
     rw [<- pow_mul, <- pow_succ]; exact hm'
    rw [<- map_pow] at h1 ⊢
    exact hstep _ h1
  obtain ⟨g₀, hg₀⟩ := h.not_central; exact hg₀ ((hπ g₀).mp (hall g₀))
 exact ⟨h3, hcong ξ hinvξ, hcong β hinvβ, hcube⟩
theorem HCore.compat_pow (h : HCore G V ξ β ρ X) (j : ℕ) (g : G) (v : V) :
  (X ^ j) (ρ g v) = ρ ((ξ ^ j) g) ((X ^ j) v) := by
 induction j generalizing g v with
 | zero => simp
 | succ j ih =>
  rw [pow_succ' X j, pow_succ' ξ j, MulAut.mul_apply, MulAut.mul_apply, MulAut.mul_apply, ih,
   h.compat]
theorem HCore.fixed_points [Finite G] (h : HCore G V ξ β ρ X)
    (hA4 : ∀ P : G -> Prop, P 1 -> (∀ g k, P g -> P k -> P (g * k)) -> (∀ g, P g -> P g⁻¹) →
      (∀ d, (ξ ^ 4) d = d⁻¹ -> P d) -> ∀ d, P d)
    (hA2 : ∀ c : G, (ξ ^ 4) c = c -> ∀ g, c * g = g * c) :
    ∀ c : G, (ξ ^ 4) c = c -> (ξ ^ 2) c = c ∧ ξ c = c⁻¹ ∧ β c = c := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hξ2 : ∀ g : G, (ξ ^ 2) g = ξ (ξ g) := fun g => by rw [pow_two, MulAut.mul_apply]
  have hτfixξ : ∀ c, (ξ ^ 4) c = c -> (ξ ^ 4) (ξ c) = ξ c := fun c hc => by
    rw [<- h.xi_pow, hc]
  let B₂ : Subgroup G :=
    { carrier := {c | (ξ ^ 4) c = c ∧ (ξ ^ 2) c = c⁻¹}
      mul_mem' := fun {a c} ha hc => by
        refine ⟨by rw [map_mul, ha.1, hc.1], ?_⟩
        rw [map_mul, ha.2, hc.2, mul_inv_rev]; exact hA2 _ (by rw [map_inv, ha.1]) _
      one_mem' := ⟨map_one _, by rw [map_one, inv_one]⟩
      inv_mem' := fun {a} ha => ⟨by rw [map_inv, ha.1], by rw [map_inv, ha.2]⟩ }
  have hB₂ : ∀ c, c ∈ B₂ ↔ (ξ ^ 4) c = c ∧ (ξ ^ 2) c = c⁻¹ := fun c => Iff.rfl
  have hB₂ξ : ∀ g ∈ B₂, ξ g ∈ B₂ := by
    intro g hg; obtain ⟨h1, h2⟩ := (hB₂ g).mp hg; refine (hB₂ _).mpr ⟨hτfixξ g h1, ?_⟩
    rw [<- h.xi_pow, h2, map_inv]
  have hXpow : ∀ (j : ℕ) (g : G), X ^ j * ρ g = ρ ((ξ ^ j) g) * X ^ j := fun j g => by
    apply MulEquiv.ext; intro v; rw [MulAut.mul_apply, MulAut.mul_apply, h.compat_pow]
  have hfrob : ∀ g ∈ B₂, ∀ u : V, (X ^ 4) u = u -> ρ g u = u := by
    let B : Subgroup (MulAut V) := B₂.map ρ
    have hBfin : Finite B :=
      Finite.of_surjective (fun c : B₂ => (⟨ρ c, Subgroup.mem_map_of_mem ρ c.2⟩ : B)) (by
        rintro ⟨_, c, hc, rfl⟩
        exact ⟨⟨c, hc⟩, rfl⟩)
    have hBp : IsPGroup 3 B := (h.pgroup.to_subgroup B₂).map ρ; obtain ⟨n, hn⟩ := hBp.exists_card_eq
    let U : Subgroup V :=
      { carrier := {u | (X ^ 4) u = u}
        mul_mem' := fun {a c} ha hc => by
          change (X ^ 4) (a * c) = a * c
          rw [map_mul, show (X ^ 4) a = a from ha, show (X ^ 4) c = c from hc]
        one_mem' := map_one (X ^ 4)
        inv_mem' := fun {a} ha => by
          change (X ^ 4) a⁻¹ = a⁻¹
          rw [map_inv, show (X ^ 4) a = a from ha] }
    have key : ∀ c ∈ B, ∀ u ∈ U, (MonoidHom.id (MulAut V)) c u = u := by
      refine act_eq_of_fixed_point_free (MonoidHom.id (MulAut V)) h.pow_five (x := X) h.fpf B
        ?_ ?_ U ?_ ?_ (n := 4) (by norm_num) ?_ ?_
      · rw [hn]
        exact Nat.Coprime.pow_left n (by norm_num)
      · rintro _ ⟨g, hg, rfl⟩
        have e : X * ρ g * X⁻¹ = ρ (ξ g) := by
          have h1 := hXpow 1 g; rw [pow_one, pow_one] at h1; rw [h1, mul_inv_cancel_right]
        rw [e]; exact Subgroup.mem_map_of_mem ρ (hB₂ξ g hg)
      · rintro _ ⟨g, hg, rfl⟩ u hu
        change (X ^ 4) (ρ g u) = ρ g u
        rw [h.compat_pow, ((hB₂ g).mp hg).1, show (X ^ 4) u = u from hu]
      · intro u hu
        change (X ^ 4) (X u) = X u
        rw [<- MulAut.mul_apply, <- pow_succ, pow_succ', MulAut.mul_apply,
          show (X ^ 4) u = u from hu]
      · intro u hu
        exact hu
      · rintro j hj0 hj4 _ ⟨g, hg, rfl⟩ hcomm
        have h1 : ρ ((ξ ^ j) g) = ρ g := by
          have h2 := hXpow j g; rw [hcomm] at h2; exact (mul_right_cancel h2).symm
        have h2 : (ξ ^ j) g = g := h.inj h1; obtain ⟨-, hg2⟩ := (hB₂ g).mp hg
        have hg1 : g = 1 := by
          interval_cases j
          · rw [pow_one] at h2
            exact h.xi_fix g h2
          · rw [hg2] at h2
            exact eq_one_of_inv_eq_of_isPGroup_three h.pgroup h2
          · have h3 : (ξ ^ 9) g = g := by
              rw [show 9 = 3 + (3 + 3) by norm_num, <- h.pow_pow, <- h.pow_pow, h2, h2, h2]
            rw [h.pow_mod (j := 1) (by decide), pow_one] at h3
            exact h.xi_fix g h3
        rw [hg1, map_one]
    intro g hg u hu; exact key (ρ g) (Subgroup.mem_map_of_mem ρ hg) u hu
  have hB₂triv : ∀ g ∈ B₂, g = 1 := by
    intro g hg; obtain ⟨hgτ, -⟩ := (hB₂ g).mp hg; apply h.inj; rw [map_one]; apply MulEquiv.ext
    intro v; rw [MulAut.one_apply]
    have hN_T : ∀ w : V, (X ^ 4) (ρ g w * w⁻¹) = (ρ g w * w⁻¹)⁻¹ := by
      intro w
      have hs : (X ^ 4) (w * (X ^ 4) w) = w * (X ^ 4) w := by
        rw [map_mul, <- MulAut.mul_apply, <- pow_add, h.X8, MulAut.one_apply, mul_comm]
      have h1 := hfrob g hg _ hs; rw [map_mul] at h1
      rw [map_mul, map_inv, h.compat_pow, hgτ, eq_inv_iff_mul_eq_one]
      calc ρ g ((X ^ 4) w) * ((X ^ 4) w)⁻¹ * (ρ g w * w⁻¹)
          = (ρ g w * ρ g ((X ^ 4) w)) * (w * (X ^ 4) w)⁻¹ := by
            rw [mul_inv]; ac_rfl
        _ = 1 := by rw [h1, mul_inv_cancel]
    have hNfix : ∀ k : G, ∀ w : V, ρ k (ρ g w * w⁻¹) = ρ g w * w⁻¹ := by
      apply hA4 (fun k => ∀ w : V, ρ k (ρ g w * w⁻¹) = ρ g w * w⁻¹)
      · intro w
        rw [map_one, MulAut.one_apply]
      · intro a c ha hc w
        rw [map_mul ρ a c, MulAut.mul_apply, hc, ha]
      · intro a ha w
        rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq]; exact (ha w).symm
      · intro i hi w
        have hgi : g * i = i * g := hA2 g hgτ i
        have hNi : ρ i (ρ g w * w⁻¹) = ρ g (ρ i w) * (ρ i w)⁻¹ := by
          rw [map_mul, map_inv, <- MulAut.mul_apply, <- map_mul, <- hgi, map_mul,
            MulAut.mul_apply]
        have hT1 : (X ^ 4) (ρ i (ρ g w * w⁻¹)) = (ρ i (ρ g w * w⁻¹))⁻¹ := by
          rw [hNi]; exact hN_T _
        have hT2 : (X ^ 4) (ρ i (ρ g w * w⁻¹)⁻¹) = ρ i⁻¹ (ρ g w * w⁻¹) := by
          rw [h.compat_pow, hi, map_inv (X ^ 4), hN_T, inv_inv]
        rw [map_inv, map_inv, hT1, inv_inv] at hT2
        have hsq : ρ i (ρ i (ρ g w * w⁻¹)) = ρ g w * w⁻¹ := by
          rw [hT2, <- MulAut.mul_apply, <- map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
        obtain ⟨k, hk⟩ := h.pgroup i
        exact apply_eq_of_sq_apply_eq_of_pow_three_pow (f := ρ i) (k := k)
          (by rw [<- map_pow, hk, map_one]) hsq
    have hpow : ∀ m : ℕ, (ρ g ^ m) v = v * (ρ g v * v⁻¹) ^ m := by
      intro m
      induction m with
      | zero => rw [pow_zero, MulAut.one_apply, pow_zero, mul_one]
      | succ m ih =>
        rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hNfix g v, pow_succ]
        have e : ρ g v = (ρ g v * v⁻¹) * v := by rw [inv_mul_cancel_right]
        nth_rewrite 1 [e]; ac_rfl
    obtain ⟨k, hk⟩ := h.pgroup g; have h1 := hpow (3 ^ k)
    rw [<- map_pow, hk, map_one, MulAut.one_apply] at h1
    have h2 : (ρ g v * v⁻¹) ^ 3 ^ k = (1 : V) ^ 3 ^ k := by
      rw [one_pow]; have h3 : v * 1 = v * (ρ g v * v⁻¹) ^ 3 ^ k := by rw [mul_one]; exact h1
      exact (mul_left_cancel h3).symm
    have h3 := eq_of_pow_eq_pow_of_coprime_five h.pow_five
      (Nat.Coprime.pow_left k (by norm_num : Nat.Coprime 3 5)) h2
    exact mul_inv_eq_one.mp h3
  have hall2 : ∀ c : G, (ξ ^ 4) c = c -> (ξ ^ 2) c = c := by
    intro c hc
    have hmem : c⁻¹ * (ξ ^ 2) c ∈ B₂ := by
      refine (hB₂ _).mpr ⟨?_, ?_⟩
      · rw [map_mul, map_inv, hc, h.pow_pow 4 2, show 4 + 2 = 2 + 4 from rfl, <- h.pow_pow 2 4,
          hc]
      · rw [map_mul, map_inv, h.pow_pow 2 2, show 2 + 2 = 4 from rfl, hc, mul_inv_rev, inv_inv]
    exact (inv_mul_eq_one.mp (hB₂triv _ hmem)).symm
  have hallξ : ∀ c : G, (ξ ^ 4) c = c -> ξ c = c⁻¹ := by
    intro c hc; have hξc : (ξ ^ 4) (ξ c) = ξ c := hτfixξ c hc
    have hfix : ξ (c * ξ c) = c * ξ c := by
      rw [map_mul, <- hξ2, hall2 c hc]; exact hA2 _ hξc c
    exact eq_inv_of_mul_eq_one_right (h.xi_fix _ hfix)
  intro c hc; refine ⟨hall2 c hc, hallξ c hc, ?_⟩
  have hβc : (ξ ^ 4) (β c) = β c := by rw [<- h.beta_tau, hc]
  have hfix : ξ (β (c⁻¹ * β c)) = c⁻¹ * β c := by
    rw [map_mul, map_inv, h.beta2, map_mul, map_inv, hallξ _ hβc, inv_inv, hallξ c hc]
    exact hA2 _ hβc _
  exact (inv_mul_eq_one.mp (h.xi_beta_fix _ hfix)).symm
theorem comm_group_poly_aux {A : Type*} [CommGroup A] (a0 a1 a2 a3 : A) :
    a0⁻¹ * a3⁻¹ * a2⁻¹ * (a3 * a2⁻¹ * a1⁻¹) * (a2 * a1⁻¹ * a0⁻¹)⁻¹ = (a2 ^ 3)⁻¹ := by
  have e : a0⁻¹ * a3⁻¹ * a2⁻¹ * (a3 * a2⁻¹ * a1⁻¹) * (a2 * a1⁻¹ * a0⁻¹)⁻¹ * a2 ^ 3 = 1 := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, pow_succ, pow_succ, pow_one]
    calc a0⁻¹ * a3⁻¹ * a2⁻¹ * (a3 * a2⁻¹ * a1⁻¹) * (a0 * (a1 * a2⁻¹)) * (a2 * a2 * a2)
        = (a0⁻¹ * a0) * (a3⁻¹ * a3) * (a1⁻¹ * a1) * (a2⁻¹ * a2) * (a2⁻¹ * a2) * (a2⁻¹ * a2) := by
          ac_rfl
      _ = 1 := by simp
  exact eq_inv_of_mul_eq_one_left e
theorem HCore.exists_pure (h : HCore G V ξ β ρ X) {A : Type*} [CommGroup A] (π : G →* A)
    (hπ : ∀ g : G, π g = 1 ↔ (ξ ^ 4) g = g) (hπτ : ∀ g, π ((ξ ^ 4) g) = (π g)⁻¹)
    (hπξ : ∀ g k, π g = π k -> π (ξ g) = π (ξ k))
    (hπβ : ∀ g k, π g = π k -> π (β g) = π (β k)) (hπ3 : ∀ g, π g ^ 3 = 1) :
    ∃ d : G, (ξ ^ 4) d = d⁻¹ ∧ d ≠ 1 ∧ π ((ξ ^ 2) d * ξ d * d⁻¹) = 1 := by
  obtain ⟨g₀, hg₀⟩ := h.not_central
  have hξ2 : ∀ g : G, (ξ ^ 2) g = ξ (ξ g) := fun g => by rw [pow_two, MulAut.mul_apply]
  have hπξ2 : ∀ g k, π g = π k -> π ((ξ ^ 2) g) = π ((ξ ^ 2) k) := fun g k hgk => by
    rw [hξ2, hξ2]; exact hπξ _ _ (hπξ _ _ hgk)
  obtain ⟨g, hgτ, hg1⟩ : ∃ g : G, (ξ ^ 4) g = g⁻¹ ∧ g ≠ 1 := by
    refine ⟨g₀⁻¹ * (ξ ^ 4) g₀, ?_, fun e => hg₀ (inv_mul_eq_one.mp e).symm⟩
    rw [map_mul, map_inv, h.tau_tau, mul_inv_rev, inv_inv]
  by_cases hcase : π ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹) = 1
  · have hτβg : (ξ ^ 4) (β g) = (β g)⁻¹ := by rw [<- h.beta_tau, hgτ, map_inv]
    refine ⟨β g, hτβg, ?_, ?_⟩
    · intro e
      apply hg1; have h1 := congrArg β e; rw [h.beta2, map_one] at h1; exact h1
    · have h5 : (ξ ^ 5) (β g) = (ξ (β g))⁻¹ := by
        rw [show 5 = 1 + 4 from rfl, <- h.pow_pow, hτβg, map_inv, pow_one]
      have e : (ξ ^ 2) (β g) * ξ (β g) * (β g)⁻¹ = β ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹) := by
        rw [map_mul, map_mul, map_inv, map_inv, h.beta_pow, h.beta_pow,
          h.pow_mod (i := 5 * 2) (j := 2) (by decide), show 5 * 1 = 5 from rfl, h5, inv_inv]
      rw [e]; have h1 := hπβ _ 1 (by rw [hcase, map_one])
      rw [map_one, map_one] at h1; exact h1
  · have hu0 : π ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹) =
        π ((ξ ^ 2) g) * (π ((ξ ^ 1) g))⁻¹ * (π g)⁻¹ := by
      rw [map_mul, map_mul, map_inv, map_inv]
    have hu1 : π (ξ ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹)) =
        π ((ξ ^ 3) g) * (π ((ξ ^ 2) g))⁻¹ * (π ((ξ ^ 1) g))⁻¹ := by
      rw [map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_inv, map_inv]; congr 3
    have hu2 : π ((ξ ^ 2) ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹)) =
        (π g)⁻¹ * (π ((ξ ^ 3) g))⁻¹ * (π ((ξ ^ 2) g))⁻¹ := by
      rw [map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_inv, map_inv, h.pow_pow,
        h.pow_pow, show 2 + 2 = 4 from rfl, show 2 + 1 = 3 from rfl, hgτ, map_inv]
    have hd : π (((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹)⁻¹ *
        (ξ ^ 4) ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹)) = π ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹) := by
      rw [map_mul, map_inv, hπτ]; have h3 := hπ3 ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹)
      have h4 : π ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹) *
          (π ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹) * π ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹)) = 1 := by
        rw [<- pow_two, <- pow_succ']; exact h3
      calc (π ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹))⁻¹ * (π ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹))⁻¹
          = (π ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹))⁻¹ * (π ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹))⁻¹ *
            (π ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹) *
              (π ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹) * π ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹))) := by
            rw [h4, mul_one]
        _ = π ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹) := by group
    refine ⟨((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹)⁻¹ * (ξ ^ 4) ((ξ ^ 2) g * ((ξ ^ 1) g)⁻¹ * g⁻¹),
      ?_, ?_, ?_⟩
    · rw [map_mul, map_inv, h.tau_tau, mul_inv_rev, inv_inv]
    · intro e
      exact hcase ((hπ _).mpr (inv_mul_eq_one.mp e).symm)
    · rw [map_mul, map_mul, map_inv, hπξ2 _ _ hd, hπξ _ _ hd, hd, hu2, hu1, hu0,
        comm_group_poly_aux, hπ3, inv_one]
def centralComm {G : Type*} [Group G]
  (hc : ∀ a k g : G, (a * k * a⁻¹ * k⁻¹) * g = g * (a * k * a⁻¹ * k⁻¹)) (a k : G) :
  Subgroup.center G :=
 ⟨a * k * a⁻¹ * k⁻¹, Subgroup.mem_center_iff.mpr (fun g => (hc a k g).symm)⟩
theorem centralComm_coe {G : Type*} [Group G]
  (hc : ∀ a k g : G, (a * k * a⁻¹ * k⁻¹) * g = g * (a * k * a⁻¹ * k⁻¹)) (a k : G) :
  ((centralComm hc a k : Subgroup.center G) : G) = a * k * a⁻¹ * k⁻¹ := rfl
theorem centralComm_mul_left {G : Type*} [Group G]
  (hc : ∀ a k g : G, (a * k * a⁻¹ * k⁻¹) * g = g * (a * k * a⁻¹ * k⁻¹)) (a b k : G) :
  centralComm hc (a * b) k = centralComm hc a k * centralComm hc b k := by
 apply Subtype.ext
 change (a * b) * k * (a * b)⁻¹ * k⁻¹ = (a * k * a⁻¹ * k⁻¹) * (b * k * b⁻¹ * k⁻¹)
 calc (a * b) * k * (a * b)⁻¹ * k⁻¹ = a * (b * k * b⁻¹ * k⁻¹) * (k * a⁻¹ * k⁻¹) := by group
  _ = (b * k * b⁻¹ * k⁻¹) * a * (k * a⁻¹ * k⁻¹) := by rw [<- hc b k a]
  _ = (b * k * b⁻¹ * k⁻¹) * (a * k * a⁻¹ * k⁻¹) := by group
  _ = (a * k * a⁻¹ * k⁻¹) * (b * k * b⁻¹ * k⁻¹) := hc b k _
theorem centralComm_mul_right {G : Type*} [Group G]
  (hc : ∀ a k g : G, (a * k * a⁻¹ * k⁻¹) * g = g * (a * k * a⁻¹ * k⁻¹)) (a b k : G) :
  centralComm hc a (b * k) = centralComm hc a b * centralComm hc a k := by
 apply Subtype.ext
 change a * (b * k) * a⁻¹ * (b * k)⁻¹ = (a * b * a⁻¹ * b⁻¹) * (a * k * a⁻¹ * k⁻¹)
 calc a * (b * k) * a⁻¹ * (b * k)⁻¹ = (a * b * a⁻¹) * ((a * k * a⁻¹ * k⁻¹) * b⁻¹) := by group
  _ = (a * b * a⁻¹) * (b⁻¹ * (a * k * a⁻¹ * k⁻¹)) := by rw [hc a k b⁻¹]
  _ = (a * b * a⁻¹ * b⁻¹) * (a * k * a⁻¹ * k⁻¹) := by group
theorem centralComm_one_left {G : Type*} [Group G]
  (hc : ∀ a k g : G, (a * k * a⁻¹ * k⁻¹) * g = g * (a * k * a⁻¹ * k⁻¹)) (k : G) :
  centralComm hc 1 k = 1 := by
 apply Subtype.ext; change 1 * k * 1⁻¹ * k⁻¹ = 1; group
theorem centralComm_one_right {G : Type*} [Group G]
  (hc : ∀ a k g : G, (a * k * a⁻¹ * k⁻¹) * g = g * (a * k * a⁻¹ * k⁻¹)) (a : G) :
  centralComm hc a 1 = 1 := by
 apply Subtype.ext; change a * 1 * a⁻¹ * 1⁻¹ = 1; group
theorem centralComm_inv_left {G : Type*} [Group G]
  (hc : ∀ a k g : G, (a * k * a⁻¹ * k⁻¹) * g = g * (a * k * a⁻¹ * k⁻¹)) (a k : G) :
  centralComm hc a⁻¹ k = (centralComm hc a k)⁻¹ := by
 apply eq_inv_of_mul_eq_one_left; rw [<- centralComm_mul_left, inv_mul_cancel, centralComm_one_left]
theorem centralComm_inv_right {G : Type*} [Group G]
  (hc : ∀ a k g : G, (a * k * a⁻¹ * k⁻¹) * g = g * (a * k * a⁻¹ * k⁻¹)) (a k : G) :
  centralComm hc a k⁻¹ = (centralComm hc a k)⁻¹ := by
 apply eq_inv_of_mul_eq_one_left
 rw [<- centralComm_mul_right, inv_mul_cancel, centralComm_one_right]
theorem centralComm_self {G : Type*} [Group G]
  (hc : ∀ a k g : G, (a * k * a⁻¹ * k⁻¹) * g = g * (a * k * a⁻¹ * k⁻¹)) (a : G) :
  centralComm hc a a = 1 := by
 apply Subtype.ext; change a * a * a⁻¹ * a⁻¹ = 1; group
theorem centralComm_swap {G : Type*} [Group G]
  (hc : ∀ a k g : G, (a * k * a⁻¹ * k⁻¹) * g = g * (a * k * a⁻¹ * k⁻¹)) (a k : G) :
  centralComm hc k a = (centralComm hc a k)⁻¹ := by
 apply Subtype.ext; change k * a * k⁻¹ * a⁻¹ = (a * k * a⁻¹ * k⁻¹)⁻¹; group
theorem centralComm_eq_one_iff {G : Type*} [Group G]
  (hc : ∀ a k g : G, (a * k * a⁻¹ * k⁻¹) * g = g * (a * k * a⁻¹ * k⁻¹)) (a k : G) :
  centralComm hc a k = 1 ↔ a * k = k * a := by
 constructor
 ·intro h1
  have h2 : a * k * a⁻¹ * k⁻¹ = 1 := congrArg Subtype.val h1
  calc a * k = (a * k * a⁻¹ * k⁻¹) * (k * a) := by group
   _ = k * a := by rw [h2, one_mul]
 ·intro h1
  apply Subtype.ext; change a * k * a⁻¹ * k⁻¹ = 1; rw [h1]; group
theorem HCore.exists_elements (h : HCore G V ξ β ρ X)
  (hA1 : ∀ g k : G, (ξ ^ 4) (g * k * g⁻¹ * k⁻¹) = g * k * g⁻¹ * k⁻¹)
  (hA2 : ∀ c : G, (ξ ^ 4) c = c -> ∀ g, c * g = g * c)
  (hA3 : ∀ g : G, (∀ k, g * k = k * g) -> (ξ ^ 4) g = g)
  (hfp : ∀ c : G, (ξ ^ 4) c = c -> (ξ ^ 2) c = c ∧ ξ c = c⁻¹ ∧ β c = c)
  {d : G} (hdτ : (ξ ^ 4) d = d⁻¹) (hd1 : d ≠ 1)
  (hpure : (ξ ^ 4) ((ξ ^ 2) d * ξ d * d⁻¹) = (ξ ^ 2) d * ξ d * d⁻¹)
  (hd3 : d * d * d = 1) :
  ∃ e z : G, (ξ ^ 4) e = e⁻¹ ∧ z ≠ 1 ∧ (ξ ^ 4) z = z ∧ z * z * z = 1 ∧
   d * (ξ ^ 2) d * d⁻¹ * ((ξ ^ 2) d)⁻¹ = z ∧ e * (ξ ^ 2) e * e⁻¹ * ((ξ ^ 2) e)⁻¹ = z ∧
   d * e = e * d ∧ d * (ξ ^ 2) e = (ξ ^ 2) e * d := by
 classical
 have hξ2 : ∀ g : G, (ξ ^ 2) g = ξ (ξ g) := fun g => by rw [pow_two, MulAut.mul_apply]
 have hcen : ∀ a k g : G, (a * k * a⁻¹ * k⁻¹) * g = g * (a * k * a⁻¹ * k⁻¹) :=
  fun a k g => hA2 _ (hA1 a k) g
 have hκξ : ∀ a k : G, centralComm hcen (ξ a) (ξ k) = (centralComm hcen a k)⁻¹ := by
  intro a k; apply Subtype.ext
  rw [Subgroup.coe_inv, centralComm_coe, centralComm_coe, <- (hfp _ (hA1 a k)).2.1, map_mul,
   map_mul, map_mul, map_inv, map_inv]
 have hκβ : ∀ a k : G, centralComm hcen (β a) (β k) = centralComm hcen a k := by
  intro a k; apply Subtype.ext; have h1 := (hfp _ (hA1 a k)).2.2
  rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1; exact h1
 have hκcl : ∀ c k : G, (ξ ^ 4) c = c -> centralComm hcen c k = 1 := fun c k hc =>
  (centralComm_eq_one_iff hcen c k).mpr (hA2 c hc k)
 have hκcr : ∀ a c : G, (ξ ^ 4) c = c -> centralComm hcen a c = 1 := fun a c hc =>
  (centralComm_eq_one_iff hcen a c).mpr (hA2 c hc a).symm
 have hcenter3 : ∀ w : Subgroup.center G, w⁻¹ = w -> w = 1 := fun w hw =>
  eq_one_of_inv_eq_of_isPGroup_three (h.pgroup.to_subgroup _) hw
 have hκβself : ∀ a : G, centralComm hcen a (β a) = 1 := by
  intro a; apply hcenter3; rw [<- centralComm_swap, <- hκβ (β a) a, h.beta2]
 obtain ⟨d₁, hd₁⟩ : ∃ d₁, d₁ = ξ d := ⟨_, rfl⟩; obtain ⟨e, he⟩ : ∃ e, e = β d := ⟨_, rfl⟩
 obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = β d₁ := ⟨_, rfl⟩
 obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = (ξ ^ 2) d * ξ d * d⁻¹ := ⟨_, rfl⟩
 have hc₀τ : (ξ ^ 4) c₀ = c₀ := by
  rw [hc₀]; exact hpure
 have hd₁τ : (ξ ^ 4) d₁ = d₁⁻¹ := by rw [hd₁, <- h.xi_pow, hdτ, map_inv]
 have hξd₁ : ξ d₁ = c₀ * d * d₁⁻¹ := by
  rw [hc₀, hd₁, <- hξ2]; group
 have hξe : ξ e = e₁⁻¹ := by
  rw [he, he₁, h.xi_beta, show 5 = 1 + 4 from rfl, <- h.pow_pow, hdτ, pow_one, map_inv,
   map_inv, hd₁]
 have hξe₁ : ξ e₁ = (c₀ * e * e₁⁻¹)⁻¹ := by
  have h1 : (ξ ^ 5) d₁ = (ξ d₁)⁻¹ := by
   rw [show 5 = 1 + 4 from rfl, <- h.pow_pow, hd₁τ, pow_one, map_inv]
  rw [he₁, h.xi_beta, h1, hξd₁, map_inv, map_mul, map_mul, map_inv, (hfp c₀ hc₀τ).2.2, <- he]
 have hk1 : centralComm hcen d e = 1 := by
  rw [he]; exact hκβself d
 have hk4 : centralComm hcen d₁ e₁ = 1 := by
  rw [he₁]; exact hκβself d₁
 have hk23 : centralComm hcen d e₁ = centralComm hcen d₁ e := by
  have h1 := hκξ d e₁
  rw [<- hd₁, hξe₁, centralComm_inv_right, centralComm_mul_right, centralComm_mul_right,
   centralComm_inv_right, hκcr d₁ c₀ hc₀τ, hk4, inv_one, one_mul, mul_one, inv_inj] at h1
  exact h1.symm
 have hk2 : centralComm hcen d e₁ = 1 := by
  have h1 := hκξ d₁ e₁; rw [hξd₁, hξe₁, hk4, inv_one] at h1
  simp only [centralComm_inv_right, centralComm_mul_right, centralComm_mul_left,
   centralComm_inv_left, hκcl _ _ hc₀τ, hκcr _ _ hc₀τ, hk1, hk4, <- hk23, one_mul, mul_one,
   inv_one] at h1
  rw [inv_eq_one] at h1; apply hcenter3; have h2 := eq_inv_of_mul_eq_one_left h1
  rw [inv_inv] at h2; exact h2
 let K : Subgroup G :=
  {carrier := {g | centralComm hcen g d = 1 ∧ centralComm hcen g d₁ = 1 ∧
    centralComm hcen g e = 1 ∧ centralComm hcen g e₁ = 1}
   mul_mem' := fun {a c} ha hc =>
    ⟨by rw [centralComm_mul_left, ha.1, hc.1, one_mul],
     by rw [centralComm_mul_left, ha.2.1, hc.2.1, one_mul],
     by rw [centralComm_mul_left, ha.2.2.1, hc.2.2.1, one_mul],
     by rw [centralComm_mul_left, ha.2.2.2, hc.2.2.2, one_mul]⟩
   one_mem' := ⟨centralComm_one_left hcen _, centralComm_one_left hcen _,
    centralComm_one_left hcen _, centralComm_one_left hcen _⟩
   inv_mem' := fun {a} ha =>
    ⟨by rw [centralComm_inv_left, ha.1, inv_one],
     by rw [centralComm_inv_left, ha.2.1, inv_one],
     by rw [centralComm_inv_left, ha.2.2.1, inv_one],
     by rw [centralComm_inv_left, ha.2.2.2, inv_one]⟩ }
 have hK : ∀ g, g ∈ K ↔ (centralComm hcen g d = 1 ∧ centralComm hcen g d₁ = 1 ∧
   centralComm hcen g e = 1 ∧ centralComm hcen g e₁ = 1) := fun g => Iff.rfl
 have hd_eq : d = c₀⁻¹ * ξ (d₁ * d) := by
  rw [map_mul, hξd₁, <- hd₁]; group
 have he₁_eq : e₁ = ξ e⁻¹ := by rw [map_inv, hξe, inv_inv]
 have he_eq : e = c₀⁻¹ * ξ (e₁⁻¹ * e⁻¹) := by
  rw [map_mul, map_inv, map_inv, hξe₁, hξe]; group
 have hKξ : ∀ g ∈ K, ξ g ∈ K := by
  intro g hg; obtain ⟨g1, g2, g3, g4⟩ := (hK g).mp hg; refine (hK _).mpr ⟨?_, ?_, ?_, ?_⟩
  ·rw [hd_eq, centralComm_mul_right, centralComm_inv_right, hκcr _ _ hc₀τ, inv_one, one_mul,
    hκξ, centralComm_mul_right, g2, g1, one_mul, inv_one]
  ·rw [hd₁, hκξ, g1, inv_one]
  ·rw [he_eq, centralComm_mul_right, centralComm_inv_right, hκcr _ _ hc₀τ, inv_one, one_mul,
    hκξ, centralComm_mul_right, centralComm_inv_right, centralComm_inv_right, g4, g3,
    inv_one, one_mul, inv_one]
  ·rw [he₁_eq, hκξ, centralComm_inv_right, g3, inv_one, inv_one]
 have hβe : β e = d := by rw [he, h.beta2]
 have hβe₁ : β e₁ = d₁ := by rw [he₁, h.beta2]
 have hKβ : ∀ g ∈ K, β g ∈ K := by
  intro g hg; obtain ⟨g1, g2, g3, g4⟩ := (hK g).mp hg; refine (hK _).mpr ⟨?_, ?_, ?_, ?_⟩
  ·rw [<- hβe, hκβ]
   exact g3
  ·rw [<- hβe₁, hκβ]
   exact g4
  ·rw [he, hκβ]
   exact g1
  ·rw [he₁, hκβ]
   exact g2
 have hKne : K ≠ ⊤ := by
  intro htop; apply hd1
  have hcentral : ∀ k, d * k = k * d := by
   intro k
   have hk : k ∈ K := by
    rw [htop]; exact Subgroup.mem_top k
   exact ((centralComm_eq_one_iff hcen k d).mp ((hK k).mp hk).1).symm
  have h2 := hA3 d hcentral; rw [hdτ] at h2; exact eq_one_of_inv_eq_of_isPGroup_three h.pgroup h2
 have hKfix := h.min K hKne hKξ hKβ
 have hz_eq : centralComm hcen d ((ξ ^ 2) d) = (centralComm hcen d d₁)⁻¹ := by
  rw [hξ2, <- hd₁, hξd₁, centralComm_mul_right, centralComm_mul_right, centralComm_inv_right,
   hκcr _ _ hc₀τ, centralComm_self, one_mul, one_mul]
 have hzne : centralComm hcen d ((ξ ^ 2) d) ≠ 1 := by
  intro hz1; rw [hz_eq, inv_eq_one] at hz1
  have hdK : d ∈ K := (hK d).mpr ⟨centralComm_self hcen d, hz1, hk1, hk2⟩; have h2 := hKfix d hdK
  rw [hdτ] at h2; exact hd1 (eq_one_of_inv_eq_of_isPGroup_three h.pgroup h2)
 have heτ : (ξ ^ 4) e = e⁻¹ := by rw [he, <- h.beta_tau, hdτ, map_inv]
 have hξ2e : (ξ ^ 2) e = c₀ * e * e₁⁻¹ := by rw [hξ2, hξe, map_inv, hξe₁, inv_inv]
 refine ⟨e, d * (ξ ^ 2) d * d⁻¹ * ((ξ ^ 2) d)⁻¹, heτ, ?_, hA1 _ _, ?_, rfl, ?_, ?_, ?_⟩
 ·intro hz
  apply hzne; apply Subtype.ext; exact hz
 ·have h1 : centralComm hcen (d * d * d) ((ξ ^ 2) d) =
    centralComm hcen d ((ξ ^ 2) d) * centralComm hcen d ((ξ ^ 2) d) *
     centralComm hcen d ((ξ ^ 2) d) := by
   rw [centralComm_mul_left, centralComm_mul_left]
  rw [hd3, centralComm_one_left] at h1; have h2 := congrArg Subtype.val h1
  rw [Subgroup.coe_mul, Subgroup.coe_mul, centralComm_coe] at h2; exact h2.symm
 ·have h2 : (ξ ^ 2) e = β ((ξ ^ 2) d) := by
   rw [he, h.beta_pow, h.pow_mod (i := 5 * 2) (j := 2) (by decide)]
  have h1 : centralComm hcen e ((ξ ^ 2) e) = centralComm hcen d ((ξ ^ 2) d) := by
   rw [h2, he, hκβ]
  exact congrArg Subtype.val h1
 ·exact (centralComm_eq_one_iff hcen d e).mp hk1
 ·apply (centralComm_eq_one_iff hcen d _).mp
  rw [hξ2e, centralComm_mul_right, centralComm_mul_right, centralComm_inv_right,
   hκcr _ _ hc₀τ, hk1, hk2, inv_one, one_mul, one_mul]
theorem orbit_prod_eq_one {V : Type*} [CommGroup V] (f : MulAut V)
  (hf3 : ∀ v : V, f (f (f v)) = v) (U : Subgroup V) (hfU : ∀ u ∈ U, f u ∈ U)
  (hfix : ∀ u ∈ U, f u = u -> u = 1) : ∀ u ∈ U, u * f u * f (f u) = 1 := by
 intro u hu; apply hfix _ (U.mul_mem (U.mul_mem hu (hfU u hu)) (hfU _ (hfU u hu)))
 rw [map_mul, map_mul, hf3]; ac_rfl
theorem mul_inv_cycle_eq_one {V : Type*} [CommGroup V] (a b c : V) :
  a * c⁻¹ * (b * a⁻¹) * (c * b⁻¹) = 1 := by
 calc a * c⁻¹ * (b * a⁻¹) * (c * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) * (c * c⁻¹) := by ac_rfl
  _ = 1 := by simp
theorem HCore.false_of_elements (h : HCore G V ξ β ρ X)
    (hA2 : ∀ c : G, (ξ ^ 4) c = c -> ∀ g, c * g = g * c)
    (hfp : ∀ c : G, (ξ ^ 4) c = c -> (ξ ^ 2) c = c ∧ ξ c = c⁻¹ ∧ β c = c)
    {d e z : G} (hdτ : (ξ ^ 4) d = d⁻¹) (heτ : (ξ ^ 4) e = e⁻¹) (hz1 : z ≠ 1)
    (hzτ : (ξ ^ 4) z = z) (hz3 : z * z * z = 1) (hd3 : d * d * d = 1)
    (hzd : d * (ξ ^ 2) d * d⁻¹ * ((ξ ^ 2) d)⁻¹ = z)
    (hze : e * (ξ ^ 2) e * e⁻¹ * ((ξ ^ 2) e)⁻¹ = z)
    (hde : d * e = e * d) (hde' : d * (ξ ^ 2) e = (ξ ^ 2) e * d) : False := by
  classical
  have hzc : ∀ g, z * g = g * z := hA2 z hzτ
  have hzzc : ∀ g, (z * z) * g = g * (z * z) := fun g => by
    rw [mul_assoc, hzc g, <- mul_assoc, hzc g, mul_assoc]
  have hzξ : ξ z = z⁻¹ := (hfp z hzτ).2.1; have hz2 : (ξ ^ 2) z = z := (hfp z hzτ).1
  have hX2 : ∀ v : V, (X ^ 2) v = X (X v) := fun v => by rw [pow_two, MulAut.mul_apply]
  have hX4 : ∀ v : V, (X ^ 4) ((X ^ 4) v) = v := fun v => by
    rw [<- MulAut.mul_apply, <- pow_add, h.X8, MulAut.one_apply]
  have hX24 : ∀ v : V, (X ^ 2) ((X ^ 2) v) = (X ^ 4) v := fun v => by
    rw [<- MulAut.mul_apply, <- pow_add]
  have hρ3 : ∀ g : G, g * g * g = 1 -> ∀ v : V, ρ g (ρ g (ρ g v)) = v := fun g hg v => by
    rw [<- MulAut.mul_apply, <- MulAut.mul_apply, <- map_mul, <- map_mul, hg, map_one,
      MulAut.one_apply]
  have hZ3 := hρ3 z hz3
  have hρinv : ∀ (g : G) (v w : V), ρ g v = w -> ρ g⁻¹ w = v := fun g v w hgv => by
    rw [<- hgv, <- MulAut.mul_apply, <- map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  let Vz : Subgroup V :=
    { carrier := {u | ∃ v : V, ρ z v * v⁻¹ = u}
      mul_mem' := by
        rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; refine ⟨v * w, ?_⟩; rw [map_mul, mul_inv]; ac_rfl
      one_mem' := ⟨1, by rw [map_one, inv_one, mul_one]⟩
      inv_mem' := by
        rintro _ ⟨v, rfl⟩
        exact ⟨v⁻¹, by rw [map_inv, mul_inv]⟩ }
  have hF1 : ∀ u ∈ Vz, u * ρ z u * ρ z (ρ z u) = 1 := by
    rintro _ ⟨v, rfl⟩; simp only [map_mul, map_inv, hZ3]; exact mul_inv_cycle_eq_one _ _ _
  have hF2 : ∀ u ∈ Vz, ρ z u = u -> u = 1 := by
    intro u hu hzu; have h1 := hF1 u hu; rw [hzu, hzu] at h1
    apply eq_of_pow_eq_pow_of_coprime_five h.pow_five (k := 3) (by norm_num)
    rw [one_pow, pow_succ, pow_two]; exact h1
  have hVzρ : ∀ (g : G) (u : V), u ∈ Vz -> ρ g u ∈ Vz := by
    rintro g _ ⟨v, rfl⟩; refine ⟨ρ g v, ?_⟩
    rw [map_mul, map_inv, <- MulAut.mul_apply, <- map_mul ρ, hzc, map_mul ρ, MulAut.mul_apply]
  have hVzX : ∀ u ∈ Vz, X u ∈ Vz := by
    rintro _ ⟨v, rfl⟩; refine ⟨(ρ z⁻¹ (X v))⁻¹, ?_⟩
    have e1 : ρ z (ρ z⁻¹ (X v)) = X v := by
      rw [<- MulAut.mul_apply, <- map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    rw [map_inv (ρ z), e1, inv_inv, map_mul X, map_inv X, h.compat, hzξ, mul_comm]
  have hVzXpow : ∀ (j : ℕ) (u : V), u ∈ Vz -> (X ^ j) u ∈ Vz := by
    intro j
    induction j with
    | zero =>
      intro u hu; rw [pow_zero, MulAut.one_apply]; exact hu
    | succ j ih =>
      intro u hu; rw [pow_succ', MulAut.mul_apply]; exact hVzX _ (ih u hu)
  have hXinv : ∀ u : V, (X ^ 2) u = u -> X u = u⁻¹ := by
    intro u hu; have hfix : X (u * X u) = u * X u := by rw [map_mul, <- hX2, hu, mul_comm]
    exact eq_inv_of_mul_eq_one_right (h.fpf _ hfix)
  have hH7 : ∀ u ∈ Vz, (X ^ 2) u = u -> u = 1 := by
    intro u hu hYu; have h1 := hXinv u hYu
    have h2 : (X ^ 2) (ρ z u) = ρ z u := by rw [h.compat_pow, hz2, hYu]
    have h3 := hXinv _ h2; rw [h.compat, hzξ, h1, map_inv (ρ z⁻¹) u, inv_inj] at h3
    have h4 : ρ z (ρ z u) = u := by
      rw [<- h3, <- MulAut.mul_apply, <- map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    have h5 : ρ z u = u := apply_eq_of_sq_apply_eq_of_pow_three_pow (f := ρ z) (k := 1)
      (by rw [pow_one, <- map_pow, pow_succ, pow_two, hz3, map_one]) h4
    exact hF2 u hu h5
  have hH7' : ∀ u ∈ Vz, (X ^ 4) u = u -> (X ^ 2) u = u⁻¹ := by
    intro u hu hTu; have hw : u * (X ^ 2) u ∈ Vz := Vz.mul_mem hu (hVzXpow 2 u hu)
    have hfix : (X ^ 2) (u * (X ^ 2) u) = u * (X ^ 2) u := by
      rw [map_mul, hX24, hTu, mul_comm]
    exact eq_inv_of_mul_eq_one_right (hH7 _ hw hfix)
  obtain ⟨d', hd'⟩ : ∃ d', d' = (ξ ^ 2) d := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e', e' = (ξ ^ 2) e := ⟨_, rfl⟩; rw [<- hd'] at hzd; rw [<- he'] at hze hde'
  have hdd' : d * d' = d' * (d * z) := by
    calc d * d' = (d * d' * d⁻¹ * d'⁻¹) * (d' * d) := by group
      _ = z * (d' * d) := by rw [hzd]
      _ = d' * d * z := hzc _
      _ = d' * (d * z) := by group
  have hdd'inv : d * d'⁻¹ = d'⁻¹ * (d * z * z) := by
    have h1 : d'⁻¹ * (d * d') = d * z := by
      rw [hdd']; group
    calc d * d'⁻¹ = d * (z * z * z) * d'⁻¹ := by rw [hz3, mul_one]
      _ = (d * z) * (z * z) * d'⁻¹ := by group
      _ = (d'⁻¹ * (d * d')) * (z * z) * d'⁻¹ := by rw [h1]
      _ = d'⁻¹ * d * (d' * (z * z)) * d'⁻¹ := by group
      _ = d'⁻¹ * d * ((z * z) * d') * d'⁻¹ := by rw [<- hzzc d']
      _ = d'⁻¹ * (d * z * z) := by group
  have hi : ∃ u ∈ Vz, ρ d u = u ∧ u ≠ 1 := by
    by_contra hno
    have hno' : ∀ u ∈ Vz, ρ d u = u -> u = 1 := by
      intro u hu hdu; by_contra hu1; exact hno ⟨u, hu, hdu, hu1⟩
    have hno1 : ∀ u ∈ Vz, ρ (d * z) u = u -> u = 1 := by
      intro u hu hfu
      have h1 : ρ d (ρ d' u) = ρ d' u := by
        rw [<- MulAut.mul_apply, <- map_mul, hdd', map_mul, MulAut.mul_apply, hfu]
      exact (MulEquiv.map_eq_one_iff (ρ d')).mp (hno' _ (hVzρ d' u hu) h1)
    have hno2 : ∀ u ∈ Vz, ρ (d * z * z) u = u -> u = 1 := by
      intro u hu hfu
      have h1 : ρ d (ρ d'⁻¹ u) = ρ d'⁻¹ u := by
        rw [<- MulAut.mul_apply, <- map_mul, hdd'inv, map_mul, MulAut.mul_apply, hfu]
      exact (MulEquiv.map_eq_one_iff (ρ d'⁻¹)).mp (hno' _ (hVzρ d'⁻¹ u hu) h1)
    have hdz3 : (d * z) * (d * z) * (d * z) = 1 := by
      have h1 : (d * z) ^ 3 = d ^ 3 * z ^ 3 :=
        Commute.mul_pow (show Commute d z from (hzc d).symm) 3
      rw [pow_succ, pow_two, pow_succ, pow_two, pow_succ, pow_two, hd3, hz3, mul_one] at h1
      exact h1
    have hdzz3 : (d * z * z) * (d * z * z) * (d * z * z) = 1 := by
      have hzz3 : (z * z) * (z * z) * (z * z) = 1 := by
        calc (z * z) * (z * z) * (z * z) = (z * z * z) * (z * z * z) := by group
          _ = 1 := by rw [hz3, mul_one]
      have h1 : (d * (z * z)) ^ 3 = d ^ 3 * (z * z) ^ 3 :=
        Commute.mul_pow (show Commute d (z * z) from (hzzc d).symm) 3
      rw [pow_succ, pow_two, pow_succ, pow_two, pow_succ, pow_two, hd3, hzz3, mul_one] at h1
      rw [mul_assoc d z z]; exact h1
    have hcz : ∀ v : V, ρ z (ρ d v) = ρ d (ρ z v) := fun v => by
      rw [<- MulAut.mul_apply, <- map_mul, hzc, map_mul, MulAut.mul_apply]
    have key : ∀ u ∈ Vz, u * u * u = 1 := by
      intro u hu; have P0 := orbit_prod_eq_one (ρ d) (hρ3 d hd3) Vz (hVzρ d) hno' u hu
      have P1 := orbit_prod_eq_one (ρ (d * z)) (hρ3 _ hdz3) Vz (hVzρ _) hno1 u hu
      have P2 := orbit_prod_eq_one (ρ (d * z * z)) (hρ3 _ hdzz3) Vz (hVzρ _) hno2 u hu
      simp only [map_mul ρ, MulAut.mul_apply] at P1 P2; rw [hcz] at P1; rw [hcz, hcz, hZ3] at P2
      have Q1 : ρ d u * ρ d (ρ z u) * ρ d (ρ z (ρ z u)) = 1 := by
        rw [<- map_mul, <- map_mul, hF1 u hu, map_one]
      have Q2 : ρ d (ρ d u) * ρ d (ρ d (ρ z (ρ z u))) * ρ d (ρ d (ρ z u)) = 1 := by
        rw [<- map_mul, <- map_mul, <- map_mul, <- map_mul]
        have h1 : u * ρ z (ρ z u) * ρ z u = 1 := by
          rw [<- hF1 u hu]; ac_rfl
        rw [h1, map_one, map_one]
      calc u * u * u
          = (u * u * u) * (ρ d u * ρ d (ρ z u) * ρ d (ρ z (ρ z u))) *
            (ρ d (ρ d u) * ρ d (ρ d (ρ z (ρ z u))) * ρ d (ρ d (ρ z u))) := by
            rw [Q1, Q2, mul_one, mul_one]
        _ = (u * ρ d u * ρ d (ρ d u)) * (u * ρ d (ρ z u) * ρ d (ρ d (ρ z (ρ z u)))) *
            (u * ρ d (ρ z (ρ z u)) * ρ d (ρ d (ρ z u))) := by ac_rfl
        _ = 1 := by rw [P0, P1, P2, mul_one, mul_one]
    apply hz1; apply h.inj; rw [map_one]; apply MulEquiv.ext; intro v; rw [MulAut.one_apply]
    have h1 := key (ρ z v * v⁻¹) ⟨v, rfl⟩
    have h2 : ρ z v * v⁻¹ = 1 := by
      apply eq_of_pow_eq_pow_of_coprime_five h.pow_five (k := 3) (by norm_num)
      rw [one_pow, pow_succ, pow_two]; exact h1
    exact mul_inv_eq_one.mp h2
  obtain ⟨u, hu, hdu, hu1⟩ := hi
  have hii : ∀ w ∈ Vz, ρ d w = w -> (X ^ 4) w = w -> w = 1 := by
    intro w hw hdw hTw; have hYw := hH7' w hw hTw
    have hd'w : ρ d' w = w := by
      have h1 := h.compat_pow 2 d w⁻¹
      rw [map_inv (ρ d) w, hdw, map_inv (X ^ 2) w, hYw, inv_inv, <- hd'] at h1; exact h1.symm
    apply hF2 w hw
    rw [<- hzd, map_mul, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, MulAut.mul_apply,
      hρinv d' w w hd'w, hρinv d w w hdw, hd'w, hdw]
  have hT : ∀ w ∈ Vz, ρ d w = w -> (X ^ 4) w = w⁻¹ := by
    intro w hw hdw
    have hdTw : ρ d ((X ^ 4) w) = (X ^ 4) w := by
      have h1 := h.compat_pow 4 d⁻¹ w; rw [hρinv d w w hdw, map_inv (ξ ^ 4) d, hdτ, inv_inv] at h1
      exact h1.symm
    have hfix : (X ^ 4) (w * (X ^ 4) w) = w * (X ^ 4) w := by rw [map_mul, hX4, mul_comm]
    have h2 := hii _ (Vz.mul_mem hw (hVzXpow 4 w hw)) (by rw [map_mul, hdw, hdTw]) hfix
    exact eq_inv_of_mul_eq_one_right h2
  have hiii : ∀ g : G, (ξ ^ 4) g = g⁻¹ -> d * g = g * d -> ∀ w ∈ Vz, ρ d w = w -> ρ g w = w := by
    intro g hgτ hdg w hw hdw
    have hdgw : ρ d (ρ g w) = ρ g w := by
      rw [<- MulAut.mul_apply, <- map_mul, hdg, map_mul, MulAut.mul_apply, hdw]
    have h1 := hT _ (hVzρ g w hw) hdgw
    rw [h.compat_pow, hgτ, hT w hw hdw, map_inv (ρ g⁻¹) w, inv_inj] at h1
    have h2 : ρ g (ρ g w) = w := by
      rw [<- h1, <- MulAut.mul_apply, <- map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    obtain ⟨k, hk⟩ := h.pgroup g
    exact apply_eq_of_sq_apply_eq_of_pow_three_pow (f := ρ g) (k := k)
      (by rw [<- map_pow, hk, map_one]) h2
  have he'τ : (ξ ^ 4) e' = e'⁻¹ := by
    rw [he', h.pow_pow, show 4 + 2 = 2 + 4 from rfl, <- h.pow_pow, heτ, map_inv]
  have heu := hiii e heτ hde u hu hdu; have he'u := hiii e' he'τ hde' u hu hdu; apply hu1
  apply hF2 u hu
  rw [<- hze, map_mul, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, MulAut.mul_apply,
    hρinv e' u u he'u, hρinv e u u heu, he'u, heu]
theorem HCore.false [Finite G] (h : HCore G V ξ β ρ X) : False := by
 classical
 have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 have hab : ∀ K : Subgroup G, (∀ a ∈ K, ∀ c ∈ K, a * c = c * a) -> (∀ k ∈ K, ξ k ∈ K) →
   ∀ k ∈ K, (ξ ^ 4) k = k := by
  intro K hKab hKξ
  have hKpow : ∀ (j : ℕ) (k : G), k ∈ K -> (ξ ^ j) k ∈ K := by
   intro j
   induction j with
   | zero =>
    intro k hk; rw [pow_zero, MulAut.one_apply]; exact hk
   | succ j ih =>
    intro k hk; rw [pow_succ', MulAut.mul_apply]; exact hKξ _ (ih k hk)
  let B₁ : Subgroup G :=
   {carrier := {k | k ∈ K ∧ (ξ ^ 4) k = k⁻¹}
    mul_mem' := fun {a c} ha hc => by
     refine ⟨K.mul_mem ha.1 hc.1, ?_⟩; rw [map_mul, ha.2, hc.2, mul_inv_rev]
     exact hKab _ (K.inv_mem ha.1) _ (K.inv_mem hc.1)
    one_mem' := ⟨K.one_mem, by rw [map_one, inv_one]⟩
    inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1, by rw [map_inv, ha.2]⟩ }
  have hB₁ : ∀ k, k ∈ B₁ ↔ k ∈ K ∧ (ξ ^ 4) k = k⁻¹ := fun k => Iff.rfl
  have hXpow : ∀ (j : ℕ) (g : G), X ^ j * ρ g = ρ ((ξ ^ j) g) * X ^ j := fun j g => by
   apply MulEquiv.ext; intro v; rw [MulAut.mul_apply, MulAut.mul_apply, h.compat_pow]
  have hB₁triv : ∀ g ∈ B₁, g = 1 := by
   have hBfin : Finite (B₁.map ρ) :=
    Finite.of_surjective
     (fun c : B₁ => (⟨ρ c, Subgroup.mem_map_of_mem ρ c.2⟩ : B₁.map ρ)) (by
      rintro ⟨_, c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, rfl⟩)
   have hBp : IsPGroup 3 (B₁.map ρ) := (h.pgroup.to_subgroup B₁).map ρ
   obtain ⟨n, hn⟩ := hBp.exists_card_eq
   have key : ∀ c ∈ B₁.map ρ, ∀ u ∈ (⊤ : Subgroup V),
     (MonoidHom.id (MulAut V)) c u = u := by
    refine act_eq_of_fixed_point_free (MonoidHom.id (MulAut V)) h.pow_five (x := X) h.fpf
     (B₁.map ρ) ?_ ?_ ⊤ ?_ ?_ (n := 8) (by norm_num) ?_ ?_
    ·rw [hn]
     exact Nat.Coprime.pow_left n (by norm_num)
    ·rintro _ ⟨g, hg, rfl⟩
     have e : X * ρ g * X⁻¹ = ρ (ξ g) := by
      have h1 := hXpow 1 g; rw [pow_one, pow_one] at h1; rw [h1, mul_inv_cancel_right]
     rw [e]; obtain ⟨hgK, hgτ⟩ := (hB₁ g).mp hg
     exact Subgroup.mem_map_of_mem ρ ((hB₁ _).mpr ⟨hKξ g hgK, by
      rw [<- h.xi_pow, hgτ, map_inv]⟩)
    ·intro c _ u _
     exact Subgroup.mem_top _
    ·intro u _
     exact Subgroup.mem_top _
    ·intro u _
     change (X ^ 8) u = u; rw [h.X8, MulAut.one_apply]
    ·rintro j hj0 hj8 _ ⟨g, hg, rfl⟩ hcomm
     have h1 : ρ ((ξ ^ j) g) = ρ g := by
      have h2 := hXpow j g; rw [hcomm] at h2; exact (mul_right_cancel h2).symm
     have h2 : (ξ ^ j) g = g := h.inj h1; obtain ⟨-, hg2⟩ := (hB₁ g).mp hg
     have hiter : ∀ m : ℕ, (ξ ^ (j * m)) g = g := by
      intro m
      induction m with
      | zero => rw [mul_zero, pow_zero, MulAut.one_apply]
      | succ m ih => rw [Nat.mul_succ, <- h.pow_pow, h2, ih]
     have hfix1 : ∀ m : ℕ, j * m ≡ 1 [MOD 8] -> g = 1 := fun m hm => by
      have h3 := hiter m; rw [h.pow_mod hm, pow_one] at h3; exact h.xi_fix g h3
     have hfix4 : ∀ m : ℕ, j * m ≡ 4 [MOD 8] -> g = 1 := fun m hm => by
      have h3 := hiter m; rw [h.pow_mod hm, hg2] at h3
      exact eq_one_of_inv_eq_of_isPGroup_three h.pgroup h3
     have hg1 : g = 1 := by
      interval_cases j
      ·exact hfix1 1 (by decide)
      ·exact hfix4 2 (by decide)
      ·exact hfix1 3 (by decide)
      ·exact hfix4 1 (by decide)
      ·exact hfix1 5 (by decide)
      ·exact hfix4 2 (by decide)
      ·exact hfix1 7 (by decide)
     rw [hg1, map_one]
   intro g hg; apply h.inj; rw [map_one]; apply MulEquiv.ext; intro v; rw [MulAut.one_apply]
   exact key (ρ g) (Subgroup.mem_map_of_mem ρ hg) v (Subgroup.mem_top v)
  intro k hk
  have hmem : k⁻¹ * (ξ ^ 4) k ∈ B₁ :=
   (hB₁ _).mpr ⟨K.mul_mem (K.inv_mem hk) (hKpow 4 k hk), by
    rw [map_mul, map_inv, h.tau_tau, mul_inv_rev, inv_inv]⟩
  exact (inv_mul_eq_one.mp (hB₁triv _ hmem)).symm
 obtain ⟨hA4, hA1, hA2, hA3⟩ := h.structure hab; obtain ⟨A, instA, π, hπ⟩ := h.exists_hom hA1 hA2
 obtain ⟨hπτ, hπξ, hπβ, hπ3⟩ := h.quotient_facts π hπ hA1; have hfp := h.fixed_points hA4 hA2
 obtain ⟨d, hdτ, hd1, hpure⟩ := h.exists_pure π hπ hπτ hπξ hπβ hπ3
 have hcube : ∀ g : G, (ξ ^ 4) g = g⁻¹ -> g * g * g = 1 := by
  intro g hg
  have h1 : (ξ ^ 4) (g * g * g) = g * g * g := by
   apply (hπ _).mp; rw [map_mul, map_mul, <- pow_two, <- pow_succ]; exact hπ3 g
  rw [map_mul, map_mul, hg] at h1; apply eq_one_of_inv_eq_of_isPGroup_three h.pgroup
  calc (g * g * g)⁻¹ = g⁻¹ * g⁻¹ * g⁻¹ := by group
   _ = g * g * g := h1
 obtain ⟨e, z, heτ, hz1, hzτ, hz3, hzd, hze, hde, hde'⟩ :=
  h.exists_elements hA1 hA2 hA3 hfp hdτ hd1 ((hπ _).mp hpure) (hcube d hdτ)
 exact h.false_of_elements hA2 hfp hdτ heτ hz1 hzτ hz3 (hcube d hdτ) hzd hze hde hde'
end Core

def conjAut {H : Type*} [Group H] (D : Subgroup H) (g : H) (hg : ∀ d ∈ D, g * d * g⁻¹ ∈ D)
  (hg' : ∀ d ∈ D, g⁻¹ * d * g ∈ D) : MulAut D where
 toFun d := ⟨g * d * g⁻¹, hg d d.2⟩
 invFun d := ⟨g⁻¹ * d * g, hg' d d.2⟩
 left_inv d := Subtype.ext (by
  change g⁻¹ * (g * (d : H) * g⁻¹) * g = d
  group)
 right_inv d := Subtype.ext (by
  change g * (g⁻¹ * (d : H) * g) * g⁻¹ = d
  group)
 map_mul' a c := Subtype.ext (by
  change g * ((a : H) * (c : H)) * g⁻¹ = g * (a : H) * g⁻¹ * (g * (c : H) * g⁻¹)
  group)
theorem conjAut_coe {H : Type*} [Group H] (D : Subgroup H) (g : H)
  (hg : ∀ d ∈ D, g * d * g⁻¹ ∈ D) (hg' : ∀ d ∈ D, g⁻¹ * d * g ∈ D) (d : D) :
  ((conjAut D g hg hg' d : D) : H) = g * d * g⁻¹ := rfl
theorem conjAut_pow_coe {H : Type*} [Group H] (D : Subgroup H) (g : H)
  (hg : ∀ d ∈ D, g * d * g⁻¹ ∈ D) (hg' : ∀ d ∈ D, g⁻¹ * d * g ∈ D) (n : ℕ) (d : D) :
  (((conjAut D g hg hg') ^ n) d : H) = g ^ n * d * (g ^ n)⁻¹ := by
 induction n generalizing d with
 | zero => simp
 | succ n ih =>
  rw [pow_succ', MulAut.mul_apply, conjAut_coe, ih, pow_succ']; group
theorem pow_conj_mem_of_conj_mem {G : Type*} [Group G] {K : Subgroup G} {x : G}
  (hK : ∀ d ∈ K, x * d * x⁻¹ ∈ K) (j : ℕ) : ∀ d ∈ K, x ^ j * d * (x ^ j)⁻¹ ∈ K := by
 induction j with
 | zero =>
  intro d hd; rw [pow_zero, one_mul, inv_one, mul_one]; exact hd
 | succ j ih =>
  intro d hd
  have e : x ^ (j + 1) * d * (x ^ (j + 1))⁻¹ = x * (x ^ j * d * (x ^ j)⁻¹) * x⁻¹ := by
   rw [pow_succ']; group
  rw [e]; exact hK _ (ih d hd)
theorem inv_conj_mem_of_conj_mem {G : Type*} [Group G] {K : Subgroup G} {x : G} {n : ℕ}
  (hn : x ^ (n + 1) = 1) (hK : ∀ d ∈ K, x * d * x⁻¹ ∈ K) : ∀ d ∈ K, x⁻¹ * d * x ∈ K := by
 intro d hd; have hinv : x⁻¹ = x ^ n := inv_eq_of_mul_eq_one_left (by rw [<- pow_succ]; exact hn)
 have h := pow_conj_mem_of_conj_mem hK n d hd; rw [<- hinv, inv_inv] at h; exact h
theorem eq_one_of_mem_zpowers_of_pow_three_pow {G : Type*} [Group G] {g y : G}
  (hy : y ^ 8 = 1) (hg : g ∈ Subgroup.zpowers y) {k : ℕ} (h3 : g ^ 3 ^ k = 1) : g = 1 := by
 obtain ⟨i, rfl⟩ := hg; refine eq_one_of_pow_three_pow_of_pow_two_pow h3 (m := 3) ?_
 change (y ^ i) ^ 2 ^ 3 = 1
 rw [show (2 : ℕ) ^ 3 = 8 from rfl, <- zpow_natCast, <- zpow_mul, mul_comm, zpow_mul,
  zpow_natCast, hy, one_zpow]
theorem commute_pow_four_of_isPGroup_three {H V : Type*} [Group H] [Finite H] [CommGroup V]
  (act : H →* MulAut V) (hinj : Function.Injective act) (h5 : ∀ v : V, v ^ 5 = 1) {x b : H}
  (hx : orderOf x = 8) (hC : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x)
  (hfpf : ∀ v : V, act x v = v -> v = 1) (hb : b ^ 2 = 1) (hbx : b * x * b⁻¹ = x ^ 5)
  (hO1 : Subgroup.centralizer ({x * b} : Set H) = Subgroup.zpowers (x * b))
  (D : Subgroup H) (hD : IsPGroup 3 D) (hxD : ∀ d ∈ D, x * d * x⁻¹ ∈ D)
  (hbD : ∀ d ∈ D, b * d * b⁻¹ ∈ D) : ∀ d ∈ D, x ^ 4 * d = d * x ^ 4 := by
 classical
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hbb : b * b = 1 := by
  rw [<- pow_two]; exact hb
 have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_left hbb
 have hxb8 : (x * b) ^ 8 = 1 := by
  have h2 : (x * b) ^ 2 = x ^ 6 := by
   rw [pow_two]
   calc x * b * (x * b) = x * (b * x * b) := by group
    _ = x * (b * x * b⁻¹) := by rw [hbinv]
    _ = x ^ 6 := by rw [hbx, <- pow_succ']
  rw [show 8 = 2 * 4 from rfl, pow_mul, h2, <- pow_mul, show 6 * 4 = 8 * 3 from rfl, pow_mul,
   hx8, one_pow]
 induction hn : Nat.card D using Nat.strong_induction_on generalizing D with
 | _ n ih =>
 by_contra hnot; have hxD' : ∀ d ∈ D, x⁻¹ * d * x ∈ D := inv_conj_mem_of_conj_mem (n := 7) hx8 hxD
 have hbD' : ∀ d ∈ D, b⁻¹ * d * b ∈ D := fun d hd => by
  have h1 := hbD d hd
  rw [hbinv] at h1 ⊢
  exact h1
 have hcore : HCore D V (conjAut D x hxD hxD') (conjAut D b hbD hbD')
   (act.comp D.subtype) (act x) :=
  {pgroup := hD
   xi8 := by
    apply MulEquiv.ext; intro d; apply Subtype.ext; rw [conjAut_pow_coe, hx8, MulAut.one_apply]
    group
   beta2 := fun d => Subtype.ext (by
    change b * (b * (d : H) * b⁻¹) * b⁻¹ = d
    calc b * (b * (d : H) * b⁻¹) * b⁻¹ = (b * b) * d * (b * b)⁻¹ := by group
     _ = d := by rw [hbb, one_mul, inv_one, mul_one])
   beta_xi := fun d => Subtype.ext (by
    rw [conjAut_pow_coe]
    change b * (x * (d : H) * x⁻¹) * b⁻¹ = x ^ 5 * (b * (d : H) * b⁻¹) * (x ^ 5)⁻¹; rw [<- hbx]
    group)
   xi_fix := fun d hd => by
    have h1 : x * (d : H) * x⁻¹ = d := congrArg Subtype.val hd
    have h2 : (d : H) ∈ Subgroup.zpowers x := by
     rw [<- hC, Subgroup.mem_centralizer_singleton_iff]
     exact (mul_inv_eq_iff_eq_mul.mp h1).symm
    obtain ⟨k, hk⟩ := hD d
    have hk' : (d : H) ^ 3 ^ k = 1 := by
     rw [<- Subgroup.coe_pow, hk, Subgroup.coe_one]
    exact Subtype.ext (eq_one_of_mem_zpowers_of_pow_three_pow hx8 h2 hk')
   xi_beta_fix := fun d hd => by
    have h1 : x * (b * (d : H) * b⁻¹) * x⁻¹ = d := congrArg Subtype.val hd
    have h2 : (d : H) ∈ Subgroup.zpowers (x * b) := by
     rw [<- hO1, Subgroup.mem_centralizer_singleton_iff]
     have h3 : x * b * (d : H) * (x * b)⁻¹ = d := by
      calc x * b * (d : H) * (x * b)⁻¹ = x * (b * (d : H) * b⁻¹) * x⁻¹ := by group
       _ = d := h1
     exact (mul_inv_eq_iff_eq_mul.mp h3).symm
    obtain ⟨k, hk⟩ := hD d
    have hk' : (d : H) ^ 3 ^ k = 1 := by
     rw [<- Subgroup.coe_pow, hk, Subgroup.coe_one]
    exact Subtype.ext (eq_one_of_mem_zpowers_of_pow_three_pow hxb8 h2 hk')
   pow_five := h5
   inj := fun a c hac => Subtype.ext (hinj hac)
   fpf := hfpf
   X8 := by rw [<- map_pow, hx8, map_one]
   compat := fun d v => by
    change act x (act (d : H) v) = act (x * (d : H) * x⁻¹) (act x v)
    rw [<- act_mul_apply, <- act_mul_apply, inv_mul_cancel_right]
   min := by
    intro K hKne hKξ hKβ k hk
    have hlt : Nat.card (K.map D.subtype) < n := by
     rw [<- hn, Subgroup.card_map_of_injective D.subtype_injective]; by_contra hge
     exact hKne (Subgroup.eq_top_of_le_card K (not_lt.mp hge))
    have hres := ih _ hlt (K.map D.subtype) ((hD.to_subgroup K).map D.subtype)
     (by
      rintro _ ⟨k', hk', rfl⟩
      exact ⟨_, hKξ k' hk', rfl⟩)
     (by
      rintro _ ⟨k', hk', rfl⟩
      exact ⟨_, hKβ k' hk', rfl⟩) rfl (k : H) ⟨k, hk, rfl⟩
    apply Subtype.ext; rw [conjAut_pow_coe, hres, mul_inv_cancel_right]
   not_central := by
    by_contra hall; apply hnot; intro d hd
    have h1 : ((conjAut D x hxD hxD') ^ 4) ⟨d, hd⟩ = ⟨d, hd⟩ := by
     by_contra hne; exact hall ⟨⟨d, hd⟩, hne⟩
    have h2 := congrArg Subtype.val h1; rw [conjAut_pow_coe] at h2
    exact mul_inv_eq_iff_eq_mul.mp h2 }
 exact hcore.false
theorem ModCfg.pow_four_commute_normalPCore_three {H : Type} [Group H] [Finite H] {V : Type}
  [CommGroup V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x)
  (hx : orderOf x = 8) : ∀ u ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H), x ^ 4 * u = u * x ^ 4 := by
 have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; have hC := ModCfg.centralizer_eq_zpowers hcfg hx
 have hr := ModCfg.isRational hcfg
 have hfpf : ∀ v : V, act x v = v -> v = 1 := (ModCfg.out hcfg).2.2.2.2.2.2.2.1
 obtain ⟨b, -, hb, hbx, -, -⟩ :=
  exists_involution_conj_pow_five hx hC (hr x 5 (by rw [hx]; decide))
 have hN : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)).Normal := normalPCore_normal 3
 exact commute_pow_four_of_isPGroup_three act (ModCfg.injective hcfg) (ModCfg.pow_five hcfg) hx
  hC hfpf hb hbx (centralizer_mul_eq_zpowers_of_rational hr hx hC hb hbx) ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H))
  (normalPCore_isPGroup 3) (fun d hd => hN.conj_mem d hd x) (fun d hd => hN.conj_mem d hd b)
theorem normalPCore_five_eq_bot_of_two_three {H : Type*} [Group H] [Finite H]
  (hprimes : ∀ p : ℕ, p.Prime -> p ∣ Nat.card H -> p = 2 ∨ p = 3) : (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 5 N₉} : Subgroup H) = ⊥ := by
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (normalPCore_isPGroup (G := H) 5)
 have hdvd := Subgroup.card_subgroup_dvd_card ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 5 N₉} : Subgroup H))
 rw [hn] at hdvd; rcases Nat.eq_zero_or_pos n with h0 | h0
 ·rw [h0, pow_zero] at hn
  exact Subgroup.eq_bot_of_card_eq _ hn
 ·exfalso
  have h5d : 5 ∣ Nat.card H := (dvd_pow_self 5 h0.ne').trans hdvd
  rcases hprimes 5 (by norm_num) h5d with h' | h' <;> omega
theorem ModCfg.pow_four_mem_center_normalPCore_two {H : Type} [Group H] [Finite H]
  [Group.IsSolvable H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x : H}
  (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8)
  (hT : ∀ u ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H), x ^ 4 * u = u * x ^ 4) :
  x ^ 4 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧ ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), x ^ 4 * o = o * x ^ 4 := by
 classical
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 have hprimes := (ModCfg.out hcfg).2.2.1; have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have ht1 : x ^ 4 ≠ 1 := fun h => by
  have hd := orderOf_dvd_of_pow_eq_one h; rw [hx] at hd; omega
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have hOp : IsPGroup 2 ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) := normalPCore_isPGroup 2
 have hO2 : (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ≠ ⊥ := by
  intro hbot
  have h1 := centralizer_fitting_le_of_two_three_five (G := H)
   (fun p hp hd => (hprimes p hp hd).elim Or.inl (fun h => Or.inr (Or.inl h))) hbot
  rw [normalPCore_five_eq_bot_of_two_three hprimes, sup_bot_eq] at h1
  have ht3 : x ^ 4 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H) :=
   h1 (Subgroup.mem_centralizer_iff.mpr (fun u hu => (hT u hu).symm))
  obtain ⟨k, hk⟩ := (normalPCore_isPGroup (G := H) 3) ⟨x ^ 4, ht3⟩
  have hk' : (x ^ 4) ^ 3 ^ k = 1 := congrArg Subtype.val hk
  exact ht1 (eq_one_of_pow_three_pow_of_pow_two_pow hk' (m := 1)
   (by rw [pow_one, <- pow_mul]; exact hx8))
 have hdvd : ∀ K : Subgroup H, K ≤ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) -> K ≠ ⊥ -> 2 ∣ Nat.card K := by
  intro K hK hne; have hKp : IsPGroup 2 K := hOp.to_le hK
  have hnt : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hne
  obtain ⟨n, hn0, hn⟩ := (IsPGroup.nontrivial_iff_card hKp).mp hnt; rw [hn]
  exact dvd_pow_self 2 hn0.ne'
 have htO : x ^ 4 ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) :=
  ModCfg.pow_four_mem_of_two_dvd_card hcfg hx ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H))
   (fun s hs => hOn.conj_mem s hs x) (hdvd _ le_rfl hO2)
 refine ⟨htO, ?_⟩
 obtain ⟨K, hKdef⟩ : ∃ K : Subgroup H,
   K = (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ⊓ Subgroup.centralizer ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) : Set H) := ⟨_, rfl⟩
 have hKmem : ∀ s : H, s ∈ K ↔ s ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧ ∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * s = s * o :=
  fun s => by
   rw [hKdef, Subgroup.mem_inf, Subgroup.mem_centralizer_iff]; rfl
 have hKx : ∀ s ∈ K, x * s * x⁻¹ ∈ K := by
  intro s hs; obtain ⟨hs1, hs2⟩ := (hKmem s).mp hs
  refine (hKmem _).mpr ⟨hOn.conj_mem s hs1 x, fun o ho => ?_⟩
  have ho' : x⁻¹ * o * x ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
   have h := hOn.conj_mem o ho x⁻¹; rwa [inv_inv] at h
  have h1 := hs2 _ ho'
  calc o * (x * s * x⁻¹) = x * ((x⁻¹ * o * x) * s) * x⁻¹ := by group
   _ = x * (s * (x⁻¹ * o * x)) * x⁻¹ := by rw [h1]
   _ = x * s * x⁻¹ * o := by group
 have hKne : K ≠ ⊥ := by
  have hnt : Nontrivial ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) := (Subgroup.nontrivial_iff_ne_bot _).mpr hO2
  have hcn := hOp.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)))
  intro hbot
  have hmem : ((z : (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)) : H) ∈ K :=
   (hKmem _).mpr ⟨(z : (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).2, fun o ho =>
    congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 ⟨o, ho⟩)⟩
  rw [hbot, Subgroup.mem_bot] at hmem; exact hz (Subtype.ext (Subtype.ext hmem))
 have htK : x ^ 4 ∈ K := ModCfg.pow_four_mem_of_two_dvd_card hcfg hx K hKx
  (hdvd K (fun s hs => ((hKmem s).mp hs).1) hKne)
 intro o ho; exact (((hKmem _).mp htK).2 o ho).symm
theorem ncard_conj_eq_index_centralizer {G : Type*} [Group G] (t : G) :
  {s : G | ∃ g : G, g * t * g⁻¹ = s}.ncard = (Subgroup.centralizer ({t} : Set G)).index := by
 have h1 := MulAction.index_stabilizer (ConjAct G) t
 have h2 : MulAction.orbit (ConjAct G) t = {s : G | ∃ g : G, g * t * g⁻¹ = s} := by
  ext s; rw [ConjAct.mem_orbit_conjAct, isConj_comm, isConj_iff]; rfl
 rw [<- h2, <- h1, ConjAct.stabilizer_eq_centralizer]; rfl
theorem ModCfg.ncard_conj_pow_four {H : Type} [Group H] [Finite H] {V : Type} [CommGroup V]
  {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8) :
  ∃ j : ℕ, {s : H | ∃ g : H, g * x ^ 4 * g⁻¹ = s}.ncard = 3 ^ j := by
 classical
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have hprimes := (ModCfg.out hcfg).2.2.1
 have hx1 : x ≠ 1 := (ModCfg.out hcfg).2.2.2.2.2.1
 have hxp : IsPGroup 2 (Subgroup.zpowers x) :=
  IsPGroup.of_card (n := 3) (by rw [Nat.card_zpowers, hx]; norm_num)
 obtain ⟨P, hP⟩ := hxp.exists_le_sylow
 have hxP : x ∈ (P : Subgroup H) := hP (Subgroup.mem_zpowers x)
 have hnt : Nontrivial (P : Subgroup H) :=
  ⟨⟨⟨x, hxP⟩, 1, fun e => hx1 (congrArg Subtype.val e)⟩⟩
 have hcn := P.isPGroup'.center_nontrivial
 obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center (P : Subgroup H))
 obtain ⟨z', hz'⟩ : ∃ z' : H, z' = ((z : (P : Subgroup H)) : H) := ⟨_, rfl⟩
 have hzc : ∀ p ∈ (P : Subgroup H), Commute p z' := fun p hp => by
  rw [hz']; exact congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 ⟨p, hp⟩)
 have hz1 : z' ≠ 1 := fun e => hz (Subtype.ext (Subtype.ext (hz' ▸ e)))
 have htz : x ^ 4 ∈ Subgroup.zpowers z' := by
  apply ModCfg.pow_four_mem_of_two_dvd_card hcfg hx (Subgroup.zpowers z')
  ·rintro _ ⟨i, rfl⟩
   have h1 : x * z' ^ i = z' ^ i * x := (hzc x hxP).zpow_right i
   change x * z' ^ i * x⁻¹ ∈ Subgroup.zpowers z'; rw [h1, mul_inv_cancel_right]
   exact Subgroup.zpow_mem_zpowers z' i
  ·rw [Nat.card_zpowers]
   obtain ⟨k, hk⟩ := P.isPGroup' (z : (P : Subgroup H))
   have hk' : z' ^ 2 ^ k = 1 := by
    rw [hz']; exact congrArg Subtype.val hk
   obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk')
   rw [hm]; refine dvd_pow_self 2 (fun h0 => hz1 ?_)
   rw [h0, pow_zero] at hm; exact orderOf_eq_one_iff.mp hm
 have hle : (P : Subgroup H) ≤ Subgroup.centralizer ({x ^ 4} : Set H) := by
  intro p hp; obtain ⟨i, hi⟩ := htz; rw [Subgroup.mem_centralizer_singleton_iff, <- hi]
  exact (hzc p hp).zpow_right i
 have hidx := Subgroup.index_dvd_of_le hle
 have hodd : ¬ 2 ∣ (Subgroup.centralizer ({x ^ 4} : Set H)).index :=
  fun h2 => P.not_dvd_index (h2.trans hidx)
 refine ⟨(Subgroup.centralizer ({x ^ 4} : Set H)).index.primeFactorsList.length, ?_⟩
 rw [ncard_conj_eq_index_centralizer]
 refine Nat.eq_prime_pow_of_unique_prime_dvd Subgroup.index_ne_zero_of_finite ?_; intro d hd hdvd
 rcases hprimes d hd (hdvd.trans (Subgroup.index_dvd_card _)) with h | h
 ·exact absurd (h ▸ hdvd) hodd
 ·exact h
theorem conj_eq_of_act_eq_inv {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
  (hinj : Function.Injective act) {t : H} (hneg : ∀ v : V, act t v = v⁻¹) (g : H) :
  g * t * g⁻¹ = t := by
 apply hinj; apply MulEquiv.ext; intro v
 rw [act_mul_apply, act_mul_apply, hneg, map_inv, <- act_mul_apply, mul_inv_cancel,
  act_one_apply, hneg]
theorem ModCfg.false_of_ncard_conj_eq_three {H : Type} [Group H] [Finite H] {V : Type}
  [CommGroup V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8)
  (A : Subgroup H) (hAn : A.Normal) (hA2 : ∀ a ∈ A, a * a = 1)
  (hAc : ∀ a ∈ A, ∀ c ∈ A, a * c = c * a) (htA : x ^ 4 ∈ A)
  (h3 : {s : H | ∃ g : H, g * x ^ 4 * g⁻¹ = s}.ncard = 3) : False := by
 classical
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have ht1 : x ^ 4 ≠ 1 := fun h => by
  have hd := orderOf_dvd_of_pow_eq_one h; rw [hx] at hd; omega
 have hC := ModCfg.centralizer_eq_zpowers hcfg hx; have hr := ModCfg.isRational hcfg
 obtain ⟨b, -, hb, hbx, -, -⟩ :=
  exists_involution_conj_pow_five hx hC (hr x 5 (by rw [hx]; decide))
 obtain ⟨Cl, hCldef⟩ : ∃ Cl : Set H, Cl = {s : H | ∃ g : H, g * x ^ 4 * g⁻¹ = s} := ⟨_, rfl⟩
 rw [<- hCldef] at h3
 have hCl : ∀ s, s ∈ Cl ↔ ∃ g : H, g * x ^ 4 * g⁻¹ = s := fun s => by
  rw [hCldef]; rfl
 have htCl : x ^ 4 ∈ Cl := (hCl _).mpr ⟨1, by group⟩
 have hClA : ∀ s ∈ Cl, s ∈ A := fun s hs => by
  obtain ⟨g, rfl⟩ := (hCl s).mp hs; exact hAn.conj_mem _ htA g
 have hClx : ∀ s ∈ Cl, x * s * x⁻¹ ∈ Cl := fun s hs => by
  obtain ⟨g, rfl⟩ := (hCl s).mp hs; exact (hCl _).mpr ⟨x * g, by group⟩
 have hCl1 : ∀ s ∈ Cl, s ≠ 1 := fun s hs h1 => by
  obtain ⟨g, rfl⟩ := (hCl s).mp hs; apply ht1
  calc x ^ 4 = g⁻¹ * (g * x ^ 4 * g⁻¹) * g := by group
   _ = 1 := by rw [h1]; group
 have key : ∀ s₁ s₂ : H, s₁ ≠ x ^ 4 -> s₂ ≠ x ^ 4 -> s₁ ≠ s₂ -> Cl = {x ^ 4, s₁, s₂} -> False := by
  intro s₁ s₂ h1t h2t h12 hset; have hs₁ : s₁ ∈ Cl := by rw [hset]; simp
  have hs₂ : s₂ ∈ Cl := by rw [hset]; simp
  have hfix : ∀ s ∈ Cl, x * s * x⁻¹ = s -> s = x ^ 4 := by
   intro s hs hxs
   have hm : s ∈ Subgroup.zpowers x := by
    rw [<- hC, Subgroup.mem_centralizer_singleton_iff]; exact (mul_inv_eq_iff_eq_mul.mp hxs).symm
   rcases eq_one_or_eq_pow_four_of_mem_zpowers hx hm
    (by rw [pow_two]; exact hA2 s (hClA s hs)) with h | h
   ·exact absurd h (hCl1 s hs)
   ·exact h
  have hnt : ∀ s : H, x * s * x⁻¹ = x ^ 4 -> s = x ^ 4 := by
   intro s hs
   calc s = x⁻¹ * (x * s * x⁻¹) * x := by group
    _ = x ^ 4 := by rw [hs]; group
  have h1 : x * s₁ * x⁻¹ = s₂ := by
   have hm := hClx s₁ hs₁; rw [hset] at hm
   simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; rcases hm with h | h | h
   ·exact absurd (hnt s₁ h) h1t
   ·exact absurd (hfix s₁ hs₁ h) h1t
   ·exact h
  have h2 : x * s₂ * x⁻¹ = s₁ := by
   have hm := hClx s₂ hs₂; rw [hset] at hm
   simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; rcases hm with h | h | h
   ·exact absurd (hnt s₂ h) h2t
   ·exact h
   ·exact absurd (hfix s₂ hs₂ h) h2t
  have hcomm := hAc s₁ (hClA s₁ hs₁) s₂ (hClA s₂ hs₂)
  have hq : s₁ * s₂ ∈ Subgroup.zpowers x := by
   rw [<- hC, Subgroup.mem_centralizer_singleton_iff]
   have e : x * (s₁ * s₂) * x⁻¹ = s₁ * s₂ := by
    calc x * (s₁ * s₂) * x⁻¹ = (x * s₁ * x⁻¹) * (x * s₂ * x⁻¹) := by group
     _ = s₁ * s₂ := by rw [h1, h2, hcomm]
   exact (mul_inv_eq_iff_eq_mul.mp e).symm
  have hs₁inv : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_left (hA2 s₁ (hClA s₁ hs₁))
  have hs₂eq : s₂ = s₁ * x ^ 4 := by
   rcases eq_one_or_eq_pow_four_of_mem_zpowers hx hq
    (by rw [pow_two]; exact hA2 _ (A.mul_mem (hClA s₁ hs₁) (hClA s₂ hs₂))) with h | h
   ·exfalso
    apply h12; rw [<- hs₁inv]; exact inv_eq_of_mul_eq_one_right h
   ·rw [<- h, <- mul_assoc, hA2 s₁ (hClA s₁ hs₁), one_mul]
  have hb₁ := eq_or_eq_mul_pow_four_of_conj_eq hx hC hb hbx
   (by rw [pow_two]; exact hA2 s₁ (hClA s₁ hs₁)) (hCl1 s₁ hs₁) h1t
   (Or.inr (by rw [h1, hs₂eq]))
  have ht2 : x ^ 4 * x ^ 4 = 1 := by rw [<- pow_add]; exact hx8
  have hsetb : Cl = {x ^ 4, b, b * x ^ 4} := by
   rcases hb₁ with h | h
   ·rw [hset, hs₂eq, h]
   ·rw [hset, hs₂eq, h, mul_assoc, ht2, mul_one]
    ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hbCl : b ∈ Cl := by rw [hsetb]; simp
  have hE : ∀ g : H,
    (g * x ^ 4 * g⁻¹ = x ^ 4 ∨ g * x ^ 4 * g⁻¹ = b ∨ g * x ^ 4 * g⁻¹ = b * x ^ 4) ∧
    (g * b * g⁻¹ = x ^ 4 ∨ g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * x ^ 4) := by
   intro g; have hm1 : g * x ^ 4 * g⁻¹ ∈ Cl := (hCl _).mpr ⟨g, rfl⟩
   have hm2 : g * b * g⁻¹ ∈ Cl := by
    obtain ⟨k, rfl⟩ := (hCl b).mp hbCl; exact (hCl _).mpr ⟨g * k, by group⟩
   rw [hsetb] at hm1 hm2; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2
   exact ⟨hm1, hm2⟩
  have hneg := act_pow_four_eq_inv_of_normal_four hcfg hx hb hbx hE
  obtain ⟨g, hg⟩ := (hCl s₁).mp hs₁
  exact h1t (hg ▸ conj_eq_of_act_eq_inv act (ModCfg.injective hcfg) hneg g)
 obtain ⟨p, q, r, hpq, hpr, hqr, hset⟩ := Set.ncard_eq_three.mp h3
 have hm : x ^ 4 ∈ ({p, q, r} : Set H) := hset ▸ htCl
 simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; rcases hm with h | h | h
 ·exact key q r (h ▸ hpq.symm) (h ▸ hpr.symm) hqr (by rw [hset, h])
 ·refine key p r (h ▸ hpq) (h ▸ hqr.symm) hpr ?_
  rw [hset, h]; exact Set.insert_comm p q {r}
 ·refine key p q (h ▸ hpr) (h ▸ hqr) hpq ?_
  rw [hset, h]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto
theorem eq_one_and_eq_one_of_mul_eq_one_of_mul_inv_eq_one {V : Type*} [CommGroup V]
  (h5 : ∀ v : V, v ^ 5 = 1) {Y Z : V} (h2 : Y * Z = 1) (h1 : Y * Z⁻¹ = 1) : Y = 1 ∧ Z = 1 := by
 have hZ : Z⁻¹ = Z := mul_left_cancel (h1.trans h2.symm)
 have hZ1 : Z = 1 := eq_one_of_inv_eq_self_of_pow_five (h5 Z) hZ; rw [hZ1, mul_one] at h2
 exact ⟨h2, hZ1⟩
theorem ne_inv_of_ne_one_of_pow_five {V : Type*} [CommGroup V] (h5 : ∀ v : V, v ^ 5 = 1) {c : V}
  (hc : c ≠ 1) : c ≠ c⁻¹ :=
 fun h => hc (eq_one_of_inv_eq_self_of_pow_five (h5 c) h.symm)
theorem eq_of_mul_self_eq_mul_self_of_pow_five {V : Type*} [CommGroup V]
  (h5 : ∀ v : V, v ^ 5 = 1) {a b : V} (h : a * a = b * b) : a = b := by
 apply eq_of_pow_eq_pow_of_coprime_five h5 (k := 2) (by norm_num)
 rw [pow_two, pow_two, h]
theorem eq_one_of_mul_self_eq_one_of_pow_five {V : Type*} [CommGroup V]
  (h5 : ∀ v : V, v ^ 5 = 1) {c : V} (h : c * c = 1) : c = 1 :=
 eq_of_mul_self_eq_mul_self_of_pow_five h5 (by rw [h, mul_one])
theorem pow_sixty_four_eq_inv {V : Type*} [Group V] {d : V} (h5 : d ^ 5 = 1) : d ^ 64 = d⁻¹ := by
 apply eq_inv_of_mul_eq_one_left
 rw [<- pow_succ, show 64 + 1 = 5 * 13 from rfl, pow_mul, h5, one_pow]
theorem mulAut_pow_six_apply {V : Type*} [Group V] (f : MulAut V) (d : V) :
  (f ^ 6) d = f (f (f (f (f (f d))))) := by
 simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply]
theorem pow_six_apply_of_perm_two {V : Type*} [CommGroup V] (h5 : ∀ v : V, v ^ 5 = 1)
  (f : MulAut V) {c₁ c₂ : V} (h12 : c₁ ≠ c₂) (h₁ : f c₁ = c₁ ^ 2 ∨ f c₁ = c₂ ^ 2)
  (h₂ : f c₂ = c₁ ^ 2 ∨ f c₂ = c₂ ^ 2) : (f ^ 6) c₁ = c₁⁻¹ ∧ (f ^ 6) c₂ = c₂⁻¹ := by
 rcases h₁ with a | a <;> rcases h₂ with b | b <;>
 first
  | exact absurd (f.injective (a.trans b.symm)) h12
  | (refine ⟨?_, ?_⟩ <;> rw [mulAut_pow_six_apply] <;>
    simp only [a, b, map_pow, <- pow_mul] <;> exact pow_sixty_four_eq_inv (h5 _))
theorem pow_six_apply_of_perm_three {V : Type*} [CommGroup V] (h5 : ∀ v : V, v ^ 5 = 1)
  (f : MulAut V) {d₁ d₂ d₃ : V} (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
  (h₁ : f d₁ = d₁ ^ 2 ∨ f d₁ = d₂ ^ 2 ∨ f d₁ = d₃ ^ 2)
  (h₂ : f d₂ = d₁ ^ 2 ∨ f d₂ = d₂ ^ 2 ∨ f d₂ = d₃ ^ 2)
  (h₃ : f d₃ = d₁ ^ 2 ∨ f d₃ = d₂ ^ 2 ∨ f d₃ = d₃ ^ 2) :
  (f ^ 6) d₁ = d₁⁻¹ ∧ (f ^ 6) d₂ = d₂⁻¹ ∧ (f ^ 6) d₃ = d₃⁻¹ := by
 rcases h₁ with a | a | a <;> rcases h₂ with b | b | b <;> rcases h₃ with c | c | c <;>
 first
  | exact absurd (f.injective (a.trans b.symm)) h12
  | exact absurd (f.injective (a.trans c.symm)) h13
  | exact absurd (f.injective (b.trans c.symm)) h23
  | (refine ⟨?_, ?_, ?_⟩ <;> rw [mulAut_pow_six_apply] <;>
    simp only [a, b, c, map_pow, <- pow_mul] <;> exact pow_sixty_four_eq_inv (h5 _))
theorem act_sq_eq_of_act_eq_of_weight {H V : Type*} [Group H] [CommGroup V]
  (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1) {x : H}
  (hfpf : ∀ v : V, act x v = v -> v = 1) (A : Subgroup H) (hAn : A.Normal) {u : V}
  (hut : act (x ^ 4) u = u) (huw : ∀ a ∈ A, act a u = u ∨ act a u = u⁻¹) {a : H}
  (ha : a ∈ A) (hau : act a u = u) : act a (act (x ^ 2) u) = act (x ^ 2) u := by
 have hw : ∀ n : ℕ, act a (act (x ^ n) u) = act (x ^ n) u ∨
   act a (act (x ^ n) u) = (act (x ^ n) u)⁻¹ := by
  intro n
  have hc : (x ^ n)⁻¹ * a * x ^ n ∈ A := by
   have h := hAn.conj_mem a ha (x ^ n)⁻¹; rwa [inv_inv] at h
  have e : act a (act (x ^ n) u) = act (x ^ n) (act ((x ^ n)⁻¹ * a * x ^ n) u) := by
   rw [<- act_mul_apply, <- act_mul_apply]; congr 2; group
  rcases huw _ hc with h | h
  ·left
   rw [e, h]
  ·right
   rw [e, h, map_inv]
 have e1 : act x (act x u) = act (x ^ 2) u := by rw [<- act_mul_apply, <- pow_two]
 have e2 : act x (act (x ^ 2) u) = act (x ^ 3) u := by rw [<- act_mul_apply, <- pow_succ']
 have e3 : act x (act (x ^ 3) u) = u := by rw [<- act_mul_apply, <- pow_succ', hut]
 have hP : u * act x u * act (x ^ 2) u * act (x ^ 3) u = 1 := by
  apply hfpf; rw [map_mul, map_mul, map_mul, e1, e2, e3]; ac_rfl
 have h1 := hw 1; rw [pow_one] at h1; rcases hw 2 with h2 | h2
 ·exact h2
 ·have haP : act a (u * act x u * act (x ^ 2) u * act (x ^ 3) u) = 1 := by rw [hP, map_one]
  rw [map_mul, map_mul, map_mul, hau, h2] at haP
  rcases h1 with h1 | h1 <;> rcases hw 3 with h3 | h3
  ·rw [h1, h3] at haP
   have hz := (eq_one_and_eq_one_of_mul_eq_one_of_mul_inv_eq_one h5
    (Y := u * act x u * act (x ^ 3) u) (Z := act (x ^ 2) u)
    (by rw [<- hP]; ac_rfl) (by rw [<- haP]; ac_rfl)).2
   rw [hz, map_one]
  ·rw [h1, h3] at haP
   have hy := (eq_one_and_eq_one_of_mul_eq_one_of_mul_inv_eq_one h5
    (Y := u * act x u) (Z := act (x ^ 2) u * act (x ^ 3) u)
    (by rw [<- hP]; ac_rfl) (by rw [<- haP, mul_inv]; ac_rfl)).1
   have hxu : act x u = u⁻¹ := eq_inv_of_mul_eq_one_right hy
   have hx2 : act (x ^ 2) u = u := by rw [<- e1, hxu, map_inv, hxu, inv_inv]
   rw [hx2]; exact hau
  ·rw [h1, h3] at haP
   have hy := (eq_one_and_eq_one_of_mul_eq_one_of_mul_inv_eq_one h5
    (Y := u * act (x ^ 3) u) (Z := act x u * act (x ^ 2) u)
    (by rw [<- hP]; ac_rfl) (by rw [<- haP, mul_inv]; ac_rfl)).1
   have hx3 : act (x ^ 3) u = u⁻¹ := eq_inv_of_mul_eq_one_right hy
   have h6 : act (x ^ 6) u = u := by
    rw [show 6 = 3 + 3 from rfl, pow_add, act_mul_apply, hx3, map_inv, hx3, inv_inv]
   rw [show 6 = 2 + 4 from rfl, pow_add, act_mul_apply, hut] at h6
   rw [h6]; exact hau
  ·rw [h1, h3] at haP
   have hu := (eq_one_and_eq_one_of_mul_eq_one_of_mul_inv_eq_one h5
    (Y := u) (Z := act x u * act (x ^ 2) u * act (x ^ 3) u)
    (by rw [<- hP]; ac_rfl) (by rw [<- haP, mul_inv, mul_inv]; ac_rfl)).1
   rw [hu, map_one, map_one]
theorem act_pow_add_four {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {x : H}
  {v : V} (hvt : act (x ^ 4) v = v⁻¹) (n : ℕ) :
  act (x ^ (n + 4)) v = (act (x ^ n) v)⁻¹ := by
 rw [pow_add, act_mul_apply, hvt, map_inv]
theorem not_two_dvd_orderOf_of_fixes_orbit {H V : Type*} [Group H] [Finite H] [CommGroup V]
  (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1) {x : H} (hx : orderOf x = 8)
  (hC : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x) {v : V} (hv1 : v ≠ 1)
  (hvt : act (x ^ 4) v = v⁻¹) {h : H}
  (hh : ∀ i : ℕ, i < 4 -> act h (act (x ^ i) v) = act (x ^ i) v) : ¬ 2 ∣ orderOf h := by
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hxinv : x⁻¹ = x ^ 7 := inv_eq_of_mul_eq_one_right (by rw [<- pow_succ', hx8])
 let D : Subgroup H :=
  {carrier := {d | ∀ n : ℕ, act d (act (x ^ n) v) = act (x ^ n) v}
   mul_mem' := fun {a b} ha hb n => by rw [act_mul_apply, hb n, ha n]
   one_mem' := fun n => act_one_apply act _
   inv_mem' := fun {a} ha n => act_inv_apply_eq (ha n) }
 have hDx : ∀ d ∈ D, x * d * x⁻¹ ∈ D := by
  intro d hd n
  rw [act_mul_apply, act_mul_apply, <- act_mul_apply act x⁻¹, hxinv, <- pow_add, hd (7 + n),
   <- act_mul_apply, <- pow_succ', show 7 + n + 1 = n + 8 by omega, pow_add, hx8, mul_one]
 have ht : x ^ 4 ∉ D := by
  intro h4; have h0 := h4 0; rw [pow_zero, act_one_apply, hvt] at h0
  exact ne_inv_of_ne_one_of_pow_five h5 hv1 h0.symm
 have hall : ∀ n : ℕ, act h (act (x ^ n) v) = act (x ^ n) v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
   rcases lt_or_ge n 4 with hn | hn
   ·exact hh n hn
   ·obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [act_pow_add_four act hvt, map_inv, ih m (by omega)]
 have hodd := not_two_dvd_card_of_conj_invariant hx hC D hDx ht; intro h2; apply hodd
 have hd := orderOf_dvd_natCard (⟨h, hall⟩ : D); rw [<- Subgroup.orderOf_coe] at hd
 exact h2.trans hd
theorem ModCfg.false_of_weight_vectors {H : Type} [Group H] [Finite H] {V : Type} [CommGroup V]
  {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8)
  (A : Subgroup H) (hAn : A.Normal) (hA2 : ∀ a ∈ A, a * a = 1) {v u : V} {e : H}
  (hv1 : v ≠ 1) (hvt : act (x ^ 4) v = v⁻¹) (hvw : ∀ a ∈ A, act a v = v ∨ act a v = v⁻¹)
  (heA : e ∈ A) (he0 : act e v = v⁻¹)
  (he : ∀ i : ℕ, 0 < i -> i < 4 -> act e (act (x ^ i) v) = act (x ^ i) v)
  (hu1 : u ≠ 1) (hut : act (x ^ 4) u = u) (huw : ∀ a ∈ A, act a u = u ∨ act a u = u⁻¹)
  (heu : act e u = u⁻¹) (heu' : act (x * e * x⁻¹) u = u) : False := by
 classical
 have h5 := ModCfg.pow_five hcfg
 have hfpf : ∀ w : V, act x w = w -> w = 1 := (ModCfg.out hcfg).2.2.2.2.2.2.2.1
 have hRAT := (ModCfg.out hcfg).2.2.2.2.2.2.2.2.2.1
 have hC := ModCfg.centralizer_eq_zpowers hcfg hx
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 obtain ⟨vv, hvv⟩ : ∃ vv : ℕ -> V, ∀ n, vv n = act (x ^ n) v := ⟨_, fun _ => rfl⟩
 have hvv0 : vv 0 = v := by rw [hvv, pow_zero, act_one_apply]
 have hvv4 : ∀ n, vv (n + 4) = (vv n)⁻¹ := fun n => by
  rw [hvv, hvv, act_pow_add_four act hvt]
 have hxvv : ∀ m n, act (x ^ m) (vv n) = vv (m + n) := fun m n => by
  rw [hvv, hvv, <- act_mul_apply, <- pow_add]
 have hne1 : ∀ n, vv n ≠ 1 := fun n h => by
  rw [hvv] at h; exact hv1 ((MulEquiv.map_eq_one_iff _).mp h)
 have hne : ∀ n, vv n ≠ (vv n)⁻¹ := fun n => ne_inv_of_ne_one_of_pow_five h5 (hne1 n)
 have hconjA : ∀ a ∈ A, ∀ g : H, g⁻¹ * a * g ∈ A := fun a ha g => by
  have h := hAn.conj_mem a ha g⁻¹; rwa [inv_inv] at h
 have hwt : ∀ a ∈ A, ∀ n, act a (vv n) = vv n ∨ act a (vv n) = (vv n)⁻¹ := by
  intro a ha n
  have e1 : act a (vv n) = act (x ^ n) (act ((x ^ n)⁻¹ * a * x ^ n) v) := by
   rw [hvv, <- act_mul_apply, <- act_mul_apply]; congr 2; group
  rcases hvw _ (hconjA a ha (x ^ n)) with h | h
  ·left
   rw [e1, h, <- hvv]
  ·right
   rw [e1, h, map_inv, <- hvv]
 obtain ⟨ee, hee⟩ : ∃ ee : ℕ -> H, ∀ i, ee i = x ^ i * e * (x ^ i)⁻¹ := ⟨_, fun _ => rfl⟩
 have heeA : ∀ i, ee i ∈ A := fun i => by
  rw [hee]; exact hAn.conj_mem e heA _
 have hesign : ∀ n, (n % 4 = 0 -> act e (vv n) = (vv n)⁻¹) ∧
   (n % 4 ≠ 0 -> act e (vv n) = vv n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
   rcases lt_or_ge n 4 with hn | hn
   ·constructor
    ·intro h0
     have hn0 : n = 0 := by omega
     rw [hn0, hvv0]; exact he0
    ·intro h0
     rw [hvv]; exact he n (by omega) hn
   ·obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    obtain ⟨i1, i2⟩ := ih m (by omega)
    constructor
    ·intro h0
     rw [hvv4, map_inv, i1 (by omega)]
    ·intro h0
     rw [hvv4, map_inv, i2 (by omega)]
 have hxinv : ∀ i, (x ^ i)⁻¹ = x ^ (7 * i) := fun i => by
  apply inv_eq_of_mul_eq_one_right
  rw [<- pow_add, show i + 7 * i = 8 * i by ring, pow_mul, hx8, one_pow]
 have htab : ∀ i j, ((7 * i + j) % 4 = 0 -> act (ee i) (vv j) = (vv j)⁻¹) ∧
   ((7 * i + j) % 4 ≠ 0 -> act (ee i) (vv j) = vv j) := by
  intro i j
  have e1 : act (ee i) (vv j) = act (x ^ i) (act e (vv (7 * i + j))) := by
   rw [hee, act_mul_apply, act_mul_apply, hxinv, hxvv]
  have e2 : vv (i + (7 * i + j)) = vv j := by
   rw [hvv, hvv, show i + (7 * i + j) = j + 8 * i by ring, pow_add, pow_mul, hx8, one_pow,
    mul_one]
  constructor
  ·intro h0
   rw [e1, (hesign _).1 h0, map_inv, hxvv, e2]
  ·intro h0
   rw [e1, (hesign _).2 h0, hxvv, e2]
 have t00 : act (ee 0) (vv 0) = (vv 0)⁻¹ := (htab 0 0).1 (by decide)
 have t01 : act (ee 0) (vv 1) = vv 1 := (htab 0 1).2 (by decide)
 have t02 : act (ee 0) (vv 2) = vv 2 := (htab 0 2).2 (by decide)
 have t03 : act (ee 0) (vv 3) = vv 3 := (htab 0 3).2 (by decide)
 have t10 : act (ee 1) (vv 0) = vv 0 := (htab 1 0).2 (by decide)
 have t11 : act (ee 1) (vv 1) = (vv 1)⁻¹ := (htab 1 1).1 (by decide)
 have t12 : act (ee 1) (vv 2) = vv 2 := (htab 1 2).2 (by decide)
 have t13 : act (ee 1) (vv 3) = vv 3 := (htab 1 3).2 (by decide)
 have t20 : act (ee 2) (vv 0) = vv 0 := (htab 2 0).2 (by decide)
 have t21 : act (ee 2) (vv 1) = vv 1 := (htab 2 1).2 (by decide)
 have t22 : act (ee 2) (vv 2) = (vv 2)⁻¹ := (htab 2 2).1 (by decide)
 have t23 : act (ee 2) (vv 3) = vv 3 := (htab 2 3).2 (by decide)
 have t30 : act (ee 3) (vv 0) = vv 0 := (htab 3 0).2 (by decide)
 have t31 : act (ee 3) (vv 1) = vv 1 := (htab 3 1).2 (by decide)
 have t32 : act (ee 3) (vv 2) = vv 2 := (htab 3 2).2 (by decide)
 have t33 : act (ee 3) (vv 3) = (vv 3)⁻¹ := (htab 3 3).1 (by decide)
 have hinjA : ∀ a ∈ A, act a (vv 0) = vv 0 -> act a (vv 1) = vv 1 -> act a (vv 2) = vv 2 →
   act a (vv 3) = vv 3 -> a = 1 := by
  intro a ha h0 h1 h2 h3
  have hodd := not_two_dvd_orderOf_of_fixes_orbit act h5 hx hC hv1 hvt (h := a) (fun i hi => by
   rw [<- hvv]
   interval_cases i <;> assumption)
  have hd := orderOf_dvd_of_pow_eq_one (show a ^ 2 = 1 by rw [pow_two]; exact hA2 a ha)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  ·exact orderOf_eq_one_iff.mp h
  ·exact absurd (dvd_of_eq h.symm) hodd
 have hinvA : ∀ a ∈ A, a⁻¹ = a := fun a ha => inv_eq_of_mul_eq_one_left (hA2 a ha)
 have hu0 : act (ee 0) u = u⁻¹ := by
  rw [hee, pow_zero, one_mul, inv_one, mul_one]; exact heu
 have hu1' : act (ee 1) u = u := by
  rw [hee, pow_one]; exact heu'
 have hx2u : act ((x ^ 2)⁻¹) u = act (x ^ 2) u := by
  conv_lhs => rw [<- hut]
  rw [<- act_mul_apply]; congr 2; group
 have hx2x2 : act (x ^ 2) (act (x ^ 2) u) = u := by
  rw [<- act_mul_apply, <- pow_add]; exact hut
 have hut2 : act (x ^ 4) (act (x ^ 2) u) = act (x ^ 2) u := by
  rw [<- act_mul_apply, <- pow_add, show 4 + 2 = 2 + 4 from rfl, pow_add, act_mul_apply, hut]
 have huw2 : ∀ a ∈ A, act a (act (x ^ 2) u) = act (x ^ 2) u ∨
   act a (act (x ^ 2) u) = (act (x ^ 2) u)⁻¹ := by
  intro a ha
  have e1 : act a (act (x ^ 2) u) = act (x ^ 2) (act ((x ^ 2)⁻¹ * a * x ^ 2) u) := by
   rw [<- act_mul_apply, <- act_mul_apply]; congr 2; group
  rcases huw _ (hconjA a ha (x ^ 2)) with h | h
  ·left
   rw [e1, h]
  ·right
   rw [e1, h, map_inv]
 have hU2 : ∀ a ∈ A, (act a u = u -> act (x ^ 2 * a * (x ^ 2)⁻¹) u = u) ∧
   (act a u = u⁻¹ -> act (x ^ 2 * a * (x ^ 2)⁻¹) u = u⁻¹) := by
  intro a ha; constructor
  ·intro h
   rw [act_mul_apply, act_mul_apply, hx2u,
    act_sq_eq_of_act_eq_of_weight act h5 hfpf A hAn hut huw ha h, hx2x2]
  ·intro h
   rw [act_mul_apply, act_mul_apply, hx2u]; rcases huw2 a ha with h' | h'
   ·have h'' := act_sq_eq_of_act_eq_of_weight act h5 hfpf A hAn hut2 huw2 ha h'
    rw [hx2x2] at h''; exact absurd (h''.symm.trans h) (ne_inv_of_ne_one_of_pow_five h5 hu1)
   ·rw [h', map_inv, hx2x2]
 have hu2 : act (ee 2) u = u⁻¹ := by
  have h := (hU2 (ee 0) (heeA 0)).2 hu0
  have e1 : x ^ 2 * ee 0 * (x ^ 2)⁻¹ = ee 2 := by
   rw [hee, hee]; group
  rwa [e1] at h
 have hu3 : act (ee 3) u = u := by
  have h := (hU2 (ee 1) (heeA 1)).1 hu1'
  have e1 : x ^ 2 * ee 1 * (x ^ 2)⁻¹ = ee 3 := by
   rw [hee, hee]; group
  rwa [e1] at h
 have hind : ∀ yu y0 y1 y2 y3 : V, (∃ k : ℕ, yu = u ^ k) -> (∃ k : ℕ, y0 = vv 0 ^ k) →
   (∃ k : ℕ, y1 = vv 1 ^ k) -> (∃ k : ℕ, y2 = vv 2 ^ k) -> (∃ k : ℕ, y3 = vv 3 ^ k) →
   yu * y0 * y1 * y2 * y3 = 1 -> yu = 1 ∧ y0 = 1 ∧ y1 = 1 ∧ y2 = 1 ∧ y3 = 1 := by
  rintro yu y0 y1 y2 y3 ⟨ku, rfl⟩ ⟨k0, rfl⟩ ⟨k1, rfl⟩ ⟨k2, rfl⟩ ⟨k3, rfl⟩ hP
  have h1 := congrArg (act (ee 1)) hP
  simp only [map_mul, map_pow, map_one, hu1', t10, t11, t12, t13, inv_pow] at h1
  have z1 := (eq_one_and_eq_one_of_mul_eq_one_of_mul_inv_eq_one h5
   (Y := u ^ ku * vv 0 ^ k0 * vv 2 ^ k2 * vv 3 ^ k3) (Z := vv 1 ^ k1)
   (by rw [<- hP]; ac_rfl) (by rw [<- h1]; ac_rfl)).2
  have h3 := congrArg (act (ee 3)) hP
  simp only [map_mul, map_pow, map_one, hu3, t30, t31, t32, t33, inv_pow] at h3
  have z3 := (eq_one_and_eq_one_of_mul_eq_one_of_mul_inv_eq_one h5
   (Y := u ^ ku * vv 0 ^ k0 * vv 1 ^ k1 * vv 2 ^ k2) (Z := vv 3 ^ k3)
   (by rw [<- hP]) (by rw [<- h3])).2
  rw [z1, z3, mul_one, mul_one] at hP; have h0 := congrArg (act (ee 0)) hP
  simp only [map_mul, map_pow, map_one, hu0, t00, t02, inv_pow] at h0
  have z2 := eq_one_and_eq_one_of_mul_eq_one_of_mul_inv_eq_one h5
   (Y := vv 2 ^ k2) (Z := u ^ ku * vv 0 ^ k0)
   (by rw [<- hP]; ac_rfl) (by rw [<- h0, mul_inv]; ac_rfl)
  have h2 := congrArg (act (ee 2)) z2.2
  simp only [map_mul, map_pow, map_one, hu2, t20, inv_pow] at h2
  have z0 := eq_one_and_eq_one_of_mul_eq_one_of_mul_inv_eq_one h5
   (Y := vv 0 ^ k0) (Z := u ^ ku)
   (by rw [<- z2.2]; ac_rfl) (by rw [<- h2]; ac_rfl)
  exact ⟨z0.2, z0.1, z1, z2.1, z3⟩
 have hpow0 : ∀ c : V, ∃ k : ℕ, (1 : V) = c ^ k := fun c => ⟨0, (pow_zero c).symm⟩
 have hpow1 : ∀ c : V, ∃ k : ℕ, c = c ^ k := fun c => ⟨1, (pow_one c).symm⟩
 obtain ⟨w, hw⟩ : ∃ w : V, w = u * vv 0 * vv 1 * vv 2 * vv 3 := ⟨_, rfl⟩
 obtain ⟨g, -, hg⟩ := hRAT 1 w (act_one_apply act w) 1 (Nat.coprime_one_left _) 2 (by norm_num)
 obtain ⟨Fw, hFw⟩ : ∃ Fw : H -> V, ∀ a, Fw a = w * (act a w)⁻¹ := ⟨_, fun _ => rfl⟩
 have hFg : ∀ a, act g (Fw a) = Fw (g * a * g⁻¹) ^ 2 := by
  intro a
  have e1 : act g (act a w) = act (g * a * g⁻¹) (act g w) := by
   rw [<- act_mul_apply, <- act_mul_apply]; congr 2; group
  rw [hFw, hFw, map_mul, map_inv, e1, hg, map_pow, mul_pow, inv_pow]
 have hFexp : ∀ a, Fw a = (u * (act a u)⁻¹) * (vv 0 * (act a (vv 0))⁻¹) *
   (vv 1 * (act a (vv 1))⁻¹) * (vv 2 * (act a (vv 2))⁻¹) * (vv 3 * (act a (vv 3))⁻¹) := by
  intro a; rw [hFw, hw]; simp only [map_mul, mul_inv]; ac_rfl
 have hy_fix : ∀ {c : V} {a : H}, act a c = c -> c * (act a c)⁻¹ = 1 := fun {c a} h => by
  rw [h, mul_inv_cancel]
 have hy_inv : ∀ {c : V} {a : H}, act a c = c⁻¹ -> c * (act a c)⁻¹ = c * c := fun {c a} h => by
  rw [h, inv_inv]
 have hF1 : Fw (ee 1) = vv 1 * vv 1 := by
  rw [hFexp, hy_fix hu1', hy_fix t10, hy_inv t11, hy_fix t12, hy_fix t13]
  simp only [one_mul, mul_one]
 have hF3 : Fw (ee 3) = vv 3 * vv 3 := by
  rw [hFexp, hy_fix hu3, hy_fix t30, hy_fix t31, hy_fix t32, hy_inv t33]
  simp only [one_mul, mul_one]
 have hF0 : Fw (ee 0) = (u * vv 0) * (u * vv 0) := by
  rw [hFexp, hy_inv hu0, hy_inv t00, hy_fix t01, hy_fix t02, hy_fix t03]; simp only [mul_one]
  ac_rfl
 have hF2 : Fw (ee 2) = (u * vv 2) * (u * vv 2) := by
  rw [hFexp, hy_inv hu2, hy_fix t20, hy_fix t21, hy_inv t22, hy_fix t23]; simp only [mul_one]
  ac_rfl
 have s02u : act (ee 0 * ee 2) u = u := by rw [act_mul_apply, hu2, map_inv, hu0, inv_inv]
 have s020 : act (ee 0 * ee 2) (vv 0) = (vv 0)⁻¹ := by rw [act_mul_apply, t20, t00]
 have s021 : act (ee 0 * ee 2) (vv 1) = vv 1 := by rw [act_mul_apply, t21, t01]
 have s022 : act (ee 0 * ee 2) (vv 2) = (vv 2)⁻¹ := by rw [act_mul_apply, t22, map_inv, t02]
 have s023 : act (ee 0 * ee 2) (vv 3) = vv 3 := by rw [act_mul_apply, t23, t03]
 have hF02 : Fw (ee 0 * ee 2) = (vv 0 * vv 2) * (vv 0 * vv 2) := by
  rw [hFexp, hy_fix s02u, hy_inv s020, hy_fix s021, hy_inv s022, hy_fix s023]
  simp only [one_mul, mul_one]; ac_rfl
 have hWV : ∀ a' ∈ A, Fw a' ≠ 1 →
   (∀ b ∈ A, act b (Fw a') = Fw a' ∨ act b (Fw a') = (Fw a')⁻¹) →
   Fw a' = vv 1 * vv 1 ∨ Fw a' = vv 3 * vv 3 := by
  intro a' ha' hne1' hwt'
  have hcomp : ∀ c : V, (act a' c = c ∨ act a' c = c⁻¹) →
    (act a' c = c ∧ c * (act a' c)⁻¹ = 1) ∨ (act a' c = c⁻¹ ∧ c * (act a' c)⁻¹ = c * c) := by
   intro c hc; rcases hc with h | h
   ·exact Or.inl ⟨h, hy_fix h⟩
   ·exact Or.inr ⟨h, hy_inv h⟩
  obtain ⟨yu, hyu⟩ : ∃ yu, yu = u * (act a' u)⁻¹ := ⟨_, rfl⟩
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 = vv 0 * (act a' (vv 0))⁻¹ := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 = vv 1 * (act a' (vv 1))⁻¹ := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y2, y2 = vv 2 * (act a' (vv 2))⁻¹ := ⟨_, rfl⟩
  obtain ⟨y3, hy3⟩ : ∃ y3, y3 = vv 3 * (act a' (vv 3))⁻¹ := ⟨_, rfl⟩
  have hy : Fw a' = yu * y0 * y1 * y2 * y3 := by rw [hFexp, hyu, hy0, hy1, hy2, hy3]
  have cu := hcomp u (huw a' ha'); have c0 := hcomp (vv 0) (hwt a' ha' 0)
  have c1 := hcomp (vv 1) (hwt a' ha' 1); have c2 := hcomp (vv 2) (hwt a' ha' 2)
  have c3 := hcomp (vv 3) (hwt a' ha' 3); rw [<- hyu] at cu; rw [<- hy0] at c0; rw [<- hy1] at c1
  rw [<- hy2] at c2; rw [<- hy3] at c3
  have hk : ∀ c y : V, (act a' c = c ∧ y = 1) ∨ (act a' c = c⁻¹ ∧ y = c * c) →
    ∃ k : ℕ, y = c ^ k := by
   rintro c y (⟨-, h⟩ | ⟨-, h⟩)
   ·exact ⟨0, by rw [h, pow_zero]⟩
   ·exact ⟨2, by rw [h, pow_two]⟩
  have hfx : ∀ c y : V, (act a' c = c ∧ y = 1) ∨ (act a' c = c⁻¹ ∧ y = c * c) -> c ≠ 1 →
    y = 1 -> act a' c = c := by
   rintro c y (⟨h, -⟩ | ⟨-, h⟩) hc hy1
   ·exact h
   ·rw [h] at hy1
    exact absurd (eq_one_of_mul_self_eq_one_of_pow_five h5 hy1) hc
  have hiv : ∀ c y : V, (act a' c = c ∧ y = 1) ∨ (act a' c = c⁻¹ ∧ y = c * c) →
    y ≠ 1 -> act a' c = c⁻¹ := by
   rintro c y (⟨-, h⟩ | ⟨h, -⟩) hy1
   ·exact absurd h hy1
   ·exact h
  have kyu := hk _ _ cu; have k0 := hk _ _ c0; have k1 := hk _ _ c1; have k2 := hk _ _ c2
  have k3 := hk _ _ c3
  have act_fix : ∀ (f : H) (c y : V), act f c = c -> (∃ k : ℕ, y = c ^ k) -> act f y = y := by
   rintro f c y h ⟨k, rfl⟩; rw [map_pow, h]
  have act_inv : ∀ (f : H) (c y : V), act f c = c⁻¹ -> (∃ k : ℕ, y = c ^ k) →
    act f y = y⁻¹ := by
   rintro f c y h ⟨k, rfl⟩; rw [map_pow, h, inv_pow]
  have E1 : act (ee 1) (Fw a') = yu * y0 * y1⁻¹ * y2 * y3 := by
   rw [hy, map_mul, map_mul, map_mul, map_mul, act_fix _ _ _ hu1' kyu, act_fix _ _ _ t10 k0,
    act_inv _ _ _ t11 k1, act_fix _ _ _ t12 k2, act_fix _ _ _ t13 k3]
  have E3 : act (ee 3) (Fw a') = yu * y0 * y1 * y2 * y3⁻¹ := by
   rw [hy, map_mul, map_mul, map_mul, map_mul, act_fix _ _ _ hu3 kyu, act_fix _ _ _ t30 k0,
    act_fix _ _ _ t31 k1, act_fix _ _ _ t32 k2, act_inv _ _ _ t33 k3]
  have E0 : act (ee 0) (Fw a') = yu⁻¹ * y0⁻¹ * y1 * y2 * y3 := by
   rw [hy, map_mul, map_mul, map_mul, map_mul, act_inv _ _ _ hu0 kyu, act_inv _ _ _ t00 k0,
    act_fix _ _ _ t01 k1, act_fix _ _ _ t02 k2, act_fix _ _ _ t03 k3]
  have E2 : act (ee 2) (Fw a') = yu⁻¹ * y0 * y1 * y2⁻¹ * y3 := by
   rw [hy, map_mul, map_mul, map_mul, map_mul, act_inv _ _ _ hu2 kyu, act_fix _ _ _ t20 k0,
    act_fix _ _ _ t21 k1, act_inv _ _ _ t22 k2, act_fix _ _ _ t23 k3]
  have d1 : Fw a' = vv 1 * vv 1 ∨ y1 = 1 := by
   rcases hwt' (ee 1) (heeA 1) with h | h
   ·right
    rw [E1, hy] at h
    have h' : (yu * y0 * y2 * y3) * y1⁻¹ = (yu * y0 * y2 * y3) * y1 := by
     calc (yu * y0 * y2 * y3) * y1⁻¹ = yu * y0 * y1⁻¹ * y2 * y3 := by ac_rfl
      _ = yu * y0 * y1 * y2 * y3 := h
      _ = (yu * y0 * y2 * y3) * y1 := by ac_rfl
    exact eq_one_of_inv_eq_self_of_pow_five (h5 y1) (mul_left_cancel h')
   ·left
    rw [E1, hy] at h
    have h' : (yu * y0 * y2 * y3) * y1⁻¹ = (yu * y0 * y2 * y3)⁻¹ * y1⁻¹ := by
     calc (yu * y0 * y2 * y3) * y1⁻¹ = yu * y0 * y1⁻¹ * y2 * y3 := by ac_rfl
      _ = (yu * y0 * y1 * y2 * y3)⁻¹ := h
      _ = (yu * y0 * y2 * y3)⁻¹ * y1⁻¹ := by
       rw [<- mul_inv]; congr 1; ac_rfl
    have hR1 := eq_one_of_inv_eq_self_of_pow_five (h5 _) (mul_right_cancel h').symm
    obtain ⟨a1, a2, -, a4, a5⟩ := hind yu y0 1 y2 y3 kyu k0 (hpow0 _) k2 k3
     (by rw [mul_one]; exact hR1)
    have hF : Fw a' = y1 := by
     rw [hy, a1, a2, a4, a5]; simp only [one_mul, mul_one]
    rcases c1 with ⟨-, h1⟩ | ⟨-, h1⟩
    ·exact absurd (hF.trans h1) hne1'
    ·exact hF.trans h1
  have d3 : Fw a' = vv 3 * vv 3 ∨ y3 = 1 := by
   rcases hwt' (ee 3) (heeA 3) with h | h
   ·right
    rw [E3, hy] at h; exact eq_one_of_inv_eq_self_of_pow_five (h5 y3) (mul_left_cancel h)
   ·left
    rw [E3, hy] at h
    have h' : (yu * y0 * y1 * y2) * y3⁻¹ = (yu * y0 * y1 * y2)⁻¹ * y3⁻¹ := by
     rw [h, mul_inv]
    have hR1 := eq_one_of_inv_eq_self_of_pow_five (h5 _) (mul_right_cancel h').symm
    obtain ⟨a1, a2, a3, a4, -⟩ := hind yu y0 y1 y2 1 kyu k0 k1 k2 (hpow0 _)
     (by rw [mul_one]; exact hR1)
    have hF : Fw a' = y3 := by
     rw [hy, a1, a2, a3, a4]; simp only [one_mul]
    rcases c3 with ⟨-, h3⟩ | ⟨-, h3⟩
    ·exact absurd (hF.trans h3) hne1'
    ·exact hF.trans h3
  rcases d1 with h | hy1z
  ·exact Or.inl h
  rcases d3 with h | hy3z
  ·exact Or.inr h
  exfalso; have hy' : Fw a' = yu * y0 * y2 := by rw [hy, hy1z, hy3z, mul_one, mul_one]
  have d0 : (yu = 1 ∧ y0 = 1) ∨ y2 = 1 := by
   rcases hwt' (ee 0) (heeA 0) with h | h
   ·left
    rw [E0, hy, hy1z, hy3z, mul_one, mul_one, mul_one, mul_one] at h
    have h' : (yu * y0)⁻¹ * y2 = (yu * y0) * y2 := by
     rw [mul_inv]; exact h
    have hR1 := eq_one_of_inv_eq_self_of_pow_five (h5 _) (mul_right_cancel h')
    obtain ⟨a1, a2, -, -, -⟩ := hind yu y0 1 1 1 kyu k0 (hpow0 _) (hpow0 _) (hpow0 _)
     (by rw [mul_one, mul_one, mul_one]; exact hR1)
    exact ⟨a1, a2⟩
   ·right
    rw [E0, hy, hy1z, hy3z, mul_one, mul_one, mul_one, mul_one] at h
    have h' : (yu⁻¹ * y0⁻¹) * y2 = (yu⁻¹ * y0⁻¹) * y2⁻¹ := by
     rw [h, mul_inv, mul_inv]
    exact eq_one_of_inv_eq_self_of_pow_five (h5 y2) (mul_left_cancel h').symm
  have d2 : (yu = 1 ∧ y2 = 1) ∨ y0 = 1 := by
   rcases hwt' (ee 2) (heeA 2) with h | h
   ·left
    rw [E2, hy, hy1z, hy3z, mul_one, mul_one, mul_one, mul_one] at h
    have h' : (yu * y2)⁻¹ * y0 = (yu * y2) * y0 := by
     rw [mul_inv]
     calc yu⁻¹ * y2⁻¹ * y0 = yu⁻¹ * y0 * y2⁻¹ := by ac_rfl
      _ = yu * y0 * y2 := h
      _ = yu * y2 * y0 := by ac_rfl
    have hR1 := eq_one_of_inv_eq_self_of_pow_five (h5 _) (mul_right_cancel h')
    obtain ⟨a1, -, -, a4, -⟩ := hind yu 1 1 y2 1 kyu (hpow0 _) (hpow0 _) k2 (hpow0 _)
     (by rw [mul_one, mul_one, mul_one]; exact hR1)
    exact ⟨a1, a4⟩
   ·right
    rw [E2, hy, hy1z, hy3z, mul_one, mul_one, mul_one, mul_one] at h
    have h' : (yu⁻¹ * y2⁻¹) * y0 = (yu⁻¹ * y2⁻¹) * y0⁻¹ := by
     calc (yu⁻¹ * y2⁻¹) * y0 = yu⁻¹ * y0 * y2⁻¹ := by ac_rfl
      _ = (yu * y0 * y2)⁻¹ := h
      _ = (yu⁻¹ * y2⁻¹) * y0⁻¹ := by
       rw [mul_inv, mul_inv]; ac_rfl
    exact eq_one_of_inv_eq_self_of_pow_five (h5 y0) (mul_left_cancel h').symm
  have a'1 : act a' (vv 1) = vv 1 := hfx _ _ c1 (hne1 1) hy1z
  have a'3 : act a' (vv 3) = vv 3 := hfx _ _ c3 (hne1 3) hy3z
  rcases d0 with ⟨a1, a2⟩ | b2 <;> rcases d2 with ⟨a1', a3⟩ | b0
  ·exact hne1' (by rw [hy', a1, a2, a3, mul_one, mul_one])
  ·have h2ne : y2 ≠ 1 := fun h => hne1' (by rw [hy', a1, a2, h, mul_one, mul_one])
   have hm : a' * ee 2 = 1 := hinjA _ (A.mul_mem ha' (heeA 2))
    (by rw [act_mul_apply, t20, hfx _ _ c0 (hne1 0) a2])
    (by rw [act_mul_apply, t21, a'1])
    (by rw [act_mul_apply, t22, map_inv, hiv _ _ c2 h2ne, inv_inv])
    (by rw [act_mul_apply, t23, a'3])
   have ha'e : a' = ee 2 := by rw [eq_inv_of_mul_eq_one_left hm, hinvA _ (heeA 2)]
   have hfu := hfx _ _ cu hu1 a1; rw [ha'e, hu2] at hfu
   exact ne_inv_of_ne_one_of_pow_five h5 hu1 hfu.symm
  ·have h0ne : y0 ≠ 1 := fun h => hne1' (by rw [hy', a1', h, b2, mul_one, mul_one])
   have hm : a' * ee 0 = 1 := hinjA _ (A.mul_mem ha' (heeA 0))
    (by rw [act_mul_apply, t00, map_inv, hiv _ _ c0 h0ne, inv_inv])
    (by rw [act_mul_apply, t01, a'1])
    (by rw [act_mul_apply, t02, hfx _ _ c2 (hne1 2) b2])
    (by rw [act_mul_apply, t03, a'3])
   have ha'e : a' = ee 0 := by rw [eq_inv_of_mul_eq_one_left hm, hinvA _ (heeA 0)]
   have hfu := hfx _ _ cu hu1 a1'; rw [ha'e, hu0] at hfu
   exact ne_inv_of_ne_one_of_pow_five h5 hu1 hfu.symm
  ·have hune : yu ≠ 1 := fun h => hne1' (by rw [hy', h, b0, b2, mul_one, mul_one])
   have ha'e : a' = 1 := hinjA _ ha' (hfx _ _ c0 (hne1 0) b0) a'1 (hfx _ _ c2 (hne1 2) b2) a'3
   have hiu := hiv _ _ cu hune; rw [ha'e, act_one_apply] at hiu
   exact ne_inv_of_ne_one_of_pow_five h5 hu1 hiu
 have hgv : ∀ i, (i = 1 ∨ i = 3) -> act g (vv i) = vv 1 * vv 1 ∨ act g (vv i) = vv 3 * vv 3 := by
  intro i hi
  have hF : Fw (ee i) = vv i * vv i := by
   rcases hi with rfl | rfl
   ·exact hF1
   ·exact hF3
  have hgi : act g (vv i) = Fw (g * ee i * g⁻¹) := by
   apply eq_of_mul_self_eq_mul_self_of_pow_five h5; have h := hFg (ee i)
   rw [hF, map_mul, pow_two] at h; exact h
  rw [hgi]; apply hWV _ (hAn.conj_mem _ (heeA i) g)
  ·rw [<- hgi]
   intro h; exact hne1 i ((MulEquiv.map_eq_one_iff _).mp h)
  ·intro b hb
   rw [<- hgi]
   have e1 : act b (act g (vv i)) = act g (act (g⁻¹ * b * g) (vv i)) := by
    rw [<- act_mul_apply, <- act_mul_apply]; congr 2; group
   rcases hwt _ (hconjA b hb g) i with h | h
   ·left
    rw [e1, h]
   ·right
    rw [e1, h, map_inv]
 have hv13 : vv 1 ≠ vv 3 := by
  intro h; have h' := t13; rw [<- h] at h'; exact hne 1 (h'.symm.trans t11)
 obtain ⟨z1, z3⟩ := pow_six_apply_of_perm_two h5 (act g) hv13
  ((hgv 1 (Or.inl rfl)).imp (fun h => by rw [pow_two]; exact h)
   (fun h => by rw [pow_two]; exact h))
  ((hgv 3 (Or.inr rfl)).imp (fun h => by rw [pow_two]; exact h)
   (fun h => by rw [pow_two]; exact h))
 have hq : ∀ q ∈ A, act q (vv 1) = vv 1 -> act q (vv 3) = vv 3 →
   act (g * q * g⁻¹) (vv 1) = vv 1 ∧ act (g * q * g⁻¹) (vv 3) = vv 3 := by
  intro q hqA q1 q3; have hq'A := hAn.conj_mem q hqA g
  have k1 : act (g * q * g⁻¹) (act g (vv 1)) = act g (vv 1) := by
   rw [<- act_mul_apply, inv_mul_cancel_right, act_mul_apply, q1]
  have k3 : act (g * q * g⁻¹) (act g (vv 3)) = act g (vv 3) := by
   rw [<- act_mul_apply, inv_mul_cancel_right, act_mul_apply, q3]
  have hsq : ∀ i, act (g * q * g⁻¹) (vv i * vv i) = vv i * vv i →
    act (g * q * g⁻¹) (vv i) = vv i := by
   intro i h; rcases hwt _ hq'A i with h' | h'
   ·exact h'
   ·exfalso
    rw [map_mul, h', <- mul_inv] at h
    exact hne1 i (eq_one_of_mul_self_eq_one_of_pow_five h5
     (eq_one_of_inv_eq_self_of_pow_five (h5 _) h))
  rcases hgv 1 (Or.inl rfl) with a | a <;> rcases hgv 3 (Or.inr rfl) with b | b
  ·exact absurd ((act g).injective (a.trans b.symm)) hv13
  ·rw [a] at k1
   rw [b] at k3; exact ⟨hsq 1 k1, hsq 3 k3⟩
  ·rw [a] at k1
   rw [b] at k3; exact ⟨hsq 1 k3, hsq 3 k1⟩
  ·exact absurd ((act g).injective (a.trans b.symm)) hv13
 have hQ : ∀ q' ∈ A, act q' (vv 1) = vv 1 -> act q' (vv 3) = vv 3 →
   Fw q' = 1 ∨ Fw q' = (u * vv 0) * (u * vv 0) ∨ Fw q' = (u * vv 2) * (u * vv 2) ∨
    Fw q' = (vv 0 * vv 2) * (vv 0 * vv 2) := by
  intro q' hq' q1 q3; rcases hwt q' hq' 0 with q0 | q0 <;> rcases hwt q' hq' 2 with q2 | q2
  ·left
   rw [hinjA q' hq' q0 q1 q2 q3, hFw, act_one_apply, mul_inv_cancel]
  ·right
   right; left
   have hm : q' * ee 2 = 1 := hinjA _ (A.mul_mem hq' (heeA 2))
    (by rw [act_mul_apply, t20, q0]) (by rw [act_mul_apply, t21, q1])
    (by rw [act_mul_apply, t22, map_inv, q2, inv_inv]) (by rw [act_mul_apply, t23, q3])
   rw [eq_inv_of_mul_eq_one_left hm, hinvA _ (heeA 2), hF2]
  ·right
   left
   have hm : q' * ee 0 = 1 := hinjA _ (A.mul_mem hq' (heeA 0))
    (by rw [act_mul_apply, t00, map_inv, q0, inv_inv]) (by rw [act_mul_apply, t01, q1])
    (by rw [act_mul_apply, t02, q2]) (by rw [act_mul_apply, t03, q3])
   rw [eq_inv_of_mul_eq_one_left hm, hinvA _ (heeA 0), hF0]
  ·right
   right; right; have h02A : ee 0 * ee 2 ∈ A := A.mul_mem (heeA 0) (heeA 2)
   have hm : q' * (ee 0 * ee 2) = 1 := hinjA _ (A.mul_mem hq' h02A)
    (by rw [act_mul_apply, s020, map_inv, q0, inv_inv]) (by rw [act_mul_apply, s021, q1])
    (by rw [act_mul_apply, s022, map_inv, q2, inv_inv]) (by rw [act_mul_apply, s023, q3])
   rw [eq_inv_of_mul_eq_one_left hm, hinvA _ h02A, hF02]
 obtain ⟨d1, hd1⟩ : ∃ d1 : V, d1 = u * vv 0 := ⟨_, rfl⟩
 obtain ⟨d2, hd2⟩ : ∃ d2 : V, d2 = u * vv 2 := ⟨_, rfl⟩
 obtain ⟨d3, hd3⟩ : ∃ d3 : V, d3 = vv 0 * vv 2 := ⟨_, rfl⟩
 have hgd : ∀ q ∈ A, act q (vv 1) = vv 1 -> act q (vv 3) = vv 3 -> ∀ d : V, d ≠ 1 →
   Fw q = d * d -> act g d = d1 ^ 2 ∨ act g d = d2 ^ 2 ∨ act g d = d3 ^ 2 := by
  intro q hqA q1 q3 d hd hFq; obtain ⟨q1', q3'⟩ := hq q hqA q1 q3
  have hgd : act g d = Fw (g * q * g⁻¹) := by
   apply eq_of_mul_self_eq_mul_self_of_pow_five h5; have h := hFg q
   rw [hFq, map_mul, pow_two] at h; exact h
  rcases hQ _ (hAn.conj_mem q hqA g) q1' q3' with h | h | h | h
  ·exfalso
   rw [h] at hgd; exact hd ((MulEquiv.map_eq_one_iff _).mp hgd)
  ·left
   rw [hgd, h, hd1, pow_two]
  ·right
   left; rw [hgd, h, hd2, pow_two]
  ·right
   right; rw [hgd, h, hd3, pow_two]
 have hd1ne : d1 ≠ 1 := fun h => by
  rw [hd1] at h
  exact hu1 (hind u (vv 0) 1 1 1 (hpow1 _) (hpow1 _) (hpow0 _) (hpow0 _) (hpow0 _)
   (by rw [mul_one, mul_one, mul_one]; exact h)).1
 have hd2ne : d2 ≠ 1 := fun h => by
  rw [hd2] at h
  exact hu1 (hind u 1 1 (vv 2) 1 (hpow1 _) (hpow0 _) (hpow0 _) (hpow1 _) (hpow0 _)
   (by rw [mul_one, mul_one, mul_one]; exact h)).1
 have hd3ne : d3 ≠ 1 := fun h => by
  rw [hd3] at h
  exact hne1 0 (hind 1 (vv 0) 1 (vv 2) 1 (hpow0 _) (hpow1 _) (hpow0 _) (hpow1 _) (hpow0 _)
   (by rw [one_mul, mul_one, mul_one]; exact h)).2.1
 have hd12 : d1 ≠ d2 := by
  intro h; rw [hd1, hd2] at h; have h' := t02; rw [<- mul_left_cancel h] at h'
  exact hne 0 (h'.symm.trans t00)
 have hd13 : d1 ≠ d3 := by
  intro h; rw [hd1, hd3, mul_comm (vv 0) (vv 2)] at h; have h' := t02
  rw [<- mul_right_cancel h] at h'; exact ne_inv_of_ne_one_of_pow_five h5 hu1 (h'.symm.trans hu0)
 have hd23 : d2 ≠ d3 := by
  intro h; rw [hd2, hd3] at h; have h' := t20; rw [<- mul_right_cancel h] at h'
  exact ne_inv_of_ne_one_of_pow_five h5 hu1 (h'.symm.trans hu2)
 obtain ⟨Z1, Z2, Z3⟩ := pow_six_apply_of_perm_three h5 (act g) hd12 hd13 hd23
  (hgd (ee 0) (heeA 0) t01 t03 d1 hd1ne (by rw [hF0, hd1]))
  (hgd (ee 2) (heeA 2) t21 t23 d2 hd2ne (by rw [hF2, hd2]))
  (hgd (ee 0 * ee 2) (A.mul_mem (heeA 0) (heeA 2)) s021 s023 d3 hd3ne (by rw [hF02, hd3]))
 have hpow6 : act (g ^ 6) = act g ^ 6 := map_pow act g 6
 have hzu : act (g ^ 6) u = u⁻¹ := by
  apply eq_of_mul_self_eq_mul_self_of_pow_five h5
  have e1 : u * u = d1 * d2 * d3⁻¹ := by
   rw [hd1, hd2, hd3, eq_mul_inv_iff_mul_eq]; ac_rfl
  rw [<- map_mul, e1, map_mul, map_mul, map_inv, hpow6, Z1, Z2, Z3, <- mul_inv, <- mul_inv,
   <- mul_inv, <- e1]
 have hzv0 : act (g ^ 6) (vv 0) = (vv 0)⁻¹ := by
  apply eq_of_mul_self_eq_mul_self_of_pow_five h5
  have e1 : vv 0 * vv 0 = d1 * d3 * d2⁻¹ := by
   rw [hd1, hd2, hd3, eq_mul_inv_iff_mul_eq]; ac_rfl
  rw [<- map_mul, e1, map_mul, map_mul, map_inv, hpow6, Z1, Z2, Z3, <- mul_inv, <- mul_inv,
   <- mul_inv, <- e1]
 have hzv2 : act (g ^ 6) (vv 2) = (vv 2)⁻¹ := by
  apply eq_of_mul_self_eq_mul_self_of_pow_five h5
  have e1 : vv 2 * vv 2 = d2 * d3 * d1⁻¹ := by
   rw [hd1, hd2, hd3, eq_mul_inv_iff_mul_eq]; ac_rfl
  rw [<- map_mul, e1, map_mul, map_mul, map_inv, hpow6, Z1, Z2, Z3, <- mul_inv, <- mul_inv,
   <- mul_inv, <- e1]
 have hzv1 : act (g ^ 6) (vv 1) = (vv 1)⁻¹ := by rw [hpow6, z1]
 have hzv3 : act (g ^ 6) (vv 3) = (vv 3)⁻¹ := by rw [hpow6, z3]
 have hzv : ∀ i, i < 4 -> act (x ^ 4 * g ^ 6) (vv i) = vv i := by
  intro i hi
  have hz : act (g ^ 6) (vv i) = (vv i)⁻¹ := by
   interval_cases i
   ·exact hzv0
   ·exact hzv1
   ·exact hzv2
   ·exact hzv3
  rw [act_mul_apply, hz, map_inv, hxvv, add_comm, hvv4, inv_inv]
 have hodd := not_two_dvd_orderOf_of_fixes_orbit act h5 hx hC hv1 hvt (h := x ^ 4 * g ^ 6)
  (fun i hi => by
   rw [<- hvv]
   exact hzv i hi)
 have hzu' : act (x ^ 4 * g ^ 6) u = u⁻¹ := by rw [act_mul_apply, hzu, map_inv, hut]
 have hfin := act_pow_eq_inv_of_odd act hzu' hodd; rw [pow_orderOf_eq_one, act_one_apply] at hfin
 exact ne_inv_of_ne_one_of_pow_five h5 hu1 hfin
noncomputable def actSign {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) (c : V)
  (a : H) : Bool :=
 @decide (act a c = c⁻¹) (Classical.propDecidable _)
theorem actSign_eq_true {H V : Type*} [Group H] [CommGroup V] {act : H →* MulAut V} {c : V}
  {a : H} : actSign act c a = true ↔ act a c = c⁻¹ := by
 unfold actSign; exact @decide_eq_true_iff _ (Classical.propDecidable _)
theorem actSign_eq_false {H V : Type*} [Group H] [CommGroup V] {act : H →* MulAut V} {c : V}
  {a : H} : actSign act c a = false ↔ ¬ act a c = c⁻¹ := by
 unfold actSign; exact @decide_eq_false_iff_not _ (Classical.propDecidable _)
theorem actSign_one {H V : Type*} [Group H] [CommGroup V] {act : H →* MulAut V} {c : V}
  (hc : c ≠ c⁻¹) : actSign act c 1 = false :=
 actSign_eq_false.mpr (by rw [act_one_apply]; exact hc)
theorem act_eq_of_actSign_eq_false {H V : Type*} [Group H] [CommGroup V] {act : H →* MulAut V}
  {c : V} {a : H} (hw : act a c = c ∨ act a c = c⁻¹) (h : actSign act c a = false) :
  act a c = c :=
 hw.resolve_right (actSign_eq_false.mp h)
theorem actSign_mul {H V : Type*} [Group H] [CommGroup V] {act : H →* MulAut V} {c : V}
  {a b : H} (hc : c ≠ c⁻¹) (ha : act a c = c ∨ act a c = c⁻¹)
  (hb : act b c = c ∨ act b c = c⁻¹) :
  actSign act c (a * b) = xor (actSign act c a) (actSign act c b) := by
 rcases ha with ha | ha <;> rcases hb with hb | hb
 ·have h1 : actSign act c a = false := actSign_eq_false.mpr (by rw [ha]; exact hc)
  have h2 : actSign act c b = false := actSign_eq_false.mpr (by rw [hb]; exact hc)
  have h3 : actSign act c (a * b) = false :=
   actSign_eq_false.mpr (by rw [act_mul_apply, hb, ha]; exact hc)
  rw [h1, h2, h3]; rfl
 ·have h1 : actSign act c a = false := actSign_eq_false.mpr (by rw [ha]; exact hc)
  have h2 : actSign act c b = true := actSign_eq_true.mpr hb
  have h3 : actSign act c (a * b) = true :=
   actSign_eq_true.mpr (by rw [act_mul_apply, hb, map_inv, ha])
  rw [h1, h2, h3]; rfl
 ·have h1 : actSign act c a = true := actSign_eq_true.mpr ha
  have h2 : actSign act c b = false := actSign_eq_false.mpr (by rw [hb]; exact hc)
  have h3 : actSign act c (a * b) = true :=
   actSign_eq_true.mpr (by rw [act_mul_apply, hb, ha])
  rw [h1, h2, h3]; rfl
 ·have h1 : actSign act c a = true := actSign_eq_true.mpr ha
  have h2 : actSign act c b = true := actSign_eq_true.mpr hb
  have h3 : actSign act c (a * b) = false :=
   actSign_eq_false.mpr (by rw [act_mul_apply, hb, map_inv, ha, inv_inv]; exact hc)
  rw [h1, h2, h3]; rfl
noncomputable def actPat {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) (x : H)
  (v : V) (a : H) : Bool × Bool × Bool × Bool :=
 (actSign act (act (x ^ 0) v) a, actSign act (act (x ^ 1) v) a, actSign act (act (x ^ 2) v) a,
  actSign act (act (x ^ 3) v) a)
def evenPats : Finset (Bool × Bool × Bool × Bool) :=
 Finset.univ.filter (fun p => xor p.1 (xor p.2.1 (xor p.2.2.1 p.2.2.2)) = false ∧
  p ≠ (false, false, false, false))
def oddPats : Finset (Bool × Bool × Bool × Bool) :=
 Finset.univ.filter (fun p => xor p.1 (xor p.2.1 (xor p.2.2.1 p.2.2.2)) = true ∨
  p = (true, true, true, true))
theorem card_evenPats : evenPats.card = 7 := by decide
theorem card_oddPats : oddPats.card = 9 := by decide
theorem mem_oddPats_unit : (true, false, false, false) ∈ oddPats := by decide
theorem exists_unit_of_odd : ∀ b0 b1 b2 b3 : Bool, xor b0 (xor b1 (xor b2 b3)) = true →
  ∃ c : Bool, (xor b0 c = true ∧ xor b1 c = false ∧ xor b2 c = false ∧ xor b3 c = false) ∨
   (xor b0 c = false ∧ xor b1 c = true ∧ xor b2 c = false ∧ xor b3 c = false) ∨
   (xor b0 c = false ∧ xor b1 c = false ∧ xor b2 c = true ∧ xor b3 c = false) ∨
   (xor b0 c = false ∧ xor b1 c = false ∧ xor b2 c = false ∧ xor b3 c = true) := by
 decide
theorem eq_of_xor_eq_false : ∀ a b : Bool, xor a b = false -> b = a := by decide
theorem odd_of_xor_and : ∀ k b0 b1 b2 b3 : Bool,
  xor (xor (xor (xor true (b0 && k)) (b1 && k)) (b2 && k)) (b3 && k) = false →
  xor b0 (xor b1 (xor b2 b3)) = true := by
 decide
theorem eq_one_of_fixes_orbit_of_mul_self {H V : Type*} [Group H] [Finite H] [CommGroup V]
  (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1) {x : H} (hx : orderOf x = 8)
  (hC : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x) {v : V} (hv1 : v ≠ 1)
  (hvt : act (x ^ 4) v = v⁻¹) {a : H} (ha2 : a * a = 1)
  (h : ∀ i : ℕ, i < 4 -> act a (act (x ^ i) v) = act (x ^ i) v) : a = 1 := by
 have hodd := not_two_dvd_orderOf_of_fixes_orbit act h5 hx hC hv1 hvt h
 have hd := orderOf_dvd_of_pow_eq_one (show a ^ 2 = 1 by rw [pow_two]; exact ha2)
 rcases (Nat.dvd_prime Nat.prime_two).mp hd with h' | h'
 ·exact orderOf_eq_one_iff.mp h'
 ·exact absurd (dvd_of_eq h'.symm) hodd
theorem ncard_le_card_of_actPat {H V : Type*} [Group H] [Finite H] [CommGroup V]
  (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1) {x : H} (hx : orderOf x = 8)
  (hC : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x) (A : Subgroup H)
  (hA2 : ∀ a ∈ A, a * a = 1) {v : V} (hv1 : v ≠ 1) (hvt : act (x ^ 4) v = v⁻¹)
  (hwt : ∀ a ∈ A, ∀ n : ℕ, act a (act (x ^ n) v) = act (x ^ n) v ∨
   act a (act (x ^ n) v) = (act (x ^ n) v)⁻¹)
  (Cl : Set H) (hClA : ∀ s ∈ Cl, s ∈ A) (S : Finset (Bool × Bool × Bool × Bool))
  (hS : ∀ s ∈ Cl, actPat act x v s ∈ S) :
  Cl.ncard ≤ S.card ∧ (S.card ≤ Cl.ncard -> ∀ p ∈ S, ∃ s ∈ Cl, actPat act x v s = p) := by
 have hne : ∀ n : ℕ, act (x ^ n) v ≠ (act (x ^ n) v)⁻¹ := fun n =>
  ne_inv_of_ne_one_of_pow_five h5 (fun h => hv1 ((MulEquiv.map_eq_one_iff _).mp h))
 have hinj : Set.InjOn (actPat act x v) Cl := by
  intro s hs s' hs' hp; have hsA := hClA s hs; have hs'A := hClA s' hs'
  have hfix : ∀ i : ℕ, i < 4 -> act (s * s') (act (x ^ i) v) = act (x ^ i) v := by
   intro i hi; apply act_eq_of_actSign_eq_false (hwt _ (A.mul_mem hsA hs'A) i)
   rw [actSign_mul (hne i) (hwt s hsA i) (hwt s' hs'A i)]
   have he : actSign act (act (x ^ i) v) s = actSign act (act (x ^ i) v) s' := by
    interval_cases i
    ·exact congrArg (fun p => p.1) hp
    ·exact congrArg (fun p => p.2.1) hp
    ·exact congrArg (fun p => p.2.2.1) hp
    ·exact congrArg (fun p => p.2.2.2) hp
   rw [he, Bool.xor_self]
  have h1 : s * s' = 1 := eq_one_of_fixes_orbit_of_mul_self act h5 hx hC hv1 hvt
   (hA2 _ (A.mul_mem hsA hs'A)) hfix
  rw [eq_inv_of_mul_eq_one_left h1]; exact inv_eq_of_mul_eq_one_left (hA2 s' hs'A)
 have hSfin : (↑S : Set (Bool × Bool × Bool × Bool)).Finite := S.finite_toSet; constructor
 ·have h := Set.ncard_le_ncard_of_injOn (actPat act x v)
   (fun a ha => Finset.mem_coe.mpr (hS a ha)) hinj hSfin
  rwa [Set.ncard_coe_finset] at h
 ·intro hcard p hp
  have hsub : actPat act x v '' Cl ⊆ ↑S := by
   rintro _ ⟨s, hs, rfl⟩; exact Finset.mem_coe.mpr (hS s hs)
  have heq := Set.eq_of_subset_of_ncard_le hsub
   (by rw [hinj.ncard_image, Set.ncard_coe_finset]; exact hcard) hSfin
  have hm : p ∈ actPat act x v '' Cl := by
   rw [heq]; exact Finset.mem_coe.mpr hp
  obtain ⟨s, hs, rfl⟩ := hm; exact ⟨s, hs, rfl⟩
theorem act_orbit_sign {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {x : H}
  {v : V} (hvt : act (x ^ 4) v = v⁻¹) {e : H} {j : ℕ} (hj : j < 4)
  (h0 : act e (act (x ^ j) v) = (act (x ^ j) v)⁻¹)
  (h1 : ∀ i : ℕ, i < 4 -> i ≠ j -> act e (act (x ^ i) v) = act (x ^ i) v) (n : ℕ) :
  (n % 4 = j -> act e (act (x ^ n) v) = (act (x ^ n) v)⁻¹) ∧
   (n % 4 ≠ j -> act e (act (x ^ n) v) = act (x ^ n) v) := by
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  rcases lt_or_ge n 4 with hn | hn
  ·constructor
   ·intro hm
    have hnj : n = j := by omega
    rw [hnj]; exact h0
   ·intro hm
    exact h1 n hn (by omega)
  ·obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
   obtain ⟨i1, i2⟩ := ih m (by omega)
   constructor
   ·intro hm
    rw [act_pow_add_four act hvt, map_inv, i1 (by omega)]
   ·intro hm
    rw [act_pow_add_four act hvt, map_inv, i2 (by omega)]
theorem act_conj_orbit_sign {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {x : H}
  (hx8 : x ^ 8 = 1) {v : V} (hvt : act (x ^ 4) v = v⁻¹) {e : H} (h0 : act e v = v⁻¹)
  (h1 : ∀ i : ℕ, 0 < i -> i < 4 -> act e (act (x ^ i) v) = act (x ^ i) v) (i j : ℕ) :
  ((7 * i + j) % 4 = 0 →
   act (x ^ i * e * (x ^ i)⁻¹) (act (x ^ j) v) = (act (x ^ j) v)⁻¹) ∧
  ((7 * i + j) % 4 ≠ 0 -> act (x ^ i * e * (x ^ i)⁻¹) (act (x ^ j) v) = act (x ^ j) v) := by
 have hs := act_orbit_sign act hvt (e := e) (j := 0) (by norm_num)
  (by rw [pow_zero, act_one_apply]; exact h0) (fun k hk hk0 => h1 k (by omega) hk)
  (7 * i + j)
 have hxinv : (x ^ i)⁻¹ = x ^ (7 * i) := by
  apply inv_eq_of_mul_eq_one_right
  rw [<- pow_add, show i + 7 * i = 8 * i by ring, pow_mul, hx8, one_pow]
 have e1 : act (x ^ i * e * (x ^ i)⁻¹) (act (x ^ j) v) =
   act (x ^ i) (act e (act (x ^ (7 * i + j)) v)) := by
  rw [act_mul_apply, act_mul_apply, hxinv, <- act_mul_apply act (x ^ (7 * i)), <- pow_add]
 have e2 : act (x ^ i) (act (x ^ (7 * i + j)) v) = act (x ^ j) v := by
  rw [<- act_mul_apply, <- pow_add, show i + (7 * i + j) = j + 8 * i by ring, pow_add, pow_mul,
   hx8, one_pow, mul_one]
 constructor
 ·intro hm
  rw [e1, hs.1 hm, map_inv, e2]
 ·intro hm
  rw [e1, hs.2 hm, e2]
theorem act_conj_sq_eq_of_weight {H V : Type*} [Group H] [CommGroup V]
  (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1) {x : H}
  (hfpf : ∀ v : V, act x v = v -> v = 1) (A : Subgroup H) (hAn : A.Normal) {u : V}
  (hut : act (x ^ 4) u = u) (huw : ∀ a ∈ A, act a u = u ∨ act a u = u⁻¹) {a : H}
  (ha : a ∈ A) (hau : act a u = u) : act (x ^ 2 * a * (x ^ 2)⁻¹) u = u := by
 have hx2u : act ((x ^ 2)⁻¹) u = act (x ^ 2) u := by
  conv_lhs => rw [<- hut]
  rw [<- act_mul_apply]; congr 2; group
 rw [act_mul_apply, act_mul_apply, hx2u,
  act_sq_eq_of_act_eq_of_weight act h5 hfpf A hAn hut huw ha hau, <- act_mul_apply, <- pow_add]
 exact hut
theorem exists_fixed_inverted_of_conj {H V : Type*} [Group H] [Finite H] [CommGroup V]
  (act : H →* MulAut V) (hinj : Function.Injective act) (h5 : ∀ v : V, v ^ 5 = 1) {t g : H}
  (ht2 : t * t = 1) (hne : g * t * g⁻¹ ≠ t)
  (hcomm : (g * t * g⁻¹) * t = t * (g * t * g⁻¹)) :
  ∃ u : V, u ≠ 1 ∧ act t u = u ∧ act (g * t * g⁻¹) u = u⁻¹ := by
 by_contra hno
 push Not at hno
 obtain ⟨s, hs⟩ : ∃ s : H, s = g * t * g⁻¹ := ⟨_, rfl⟩; rw [<- hs] at hno hne hcomm
 have hs2 : s * s = 1 := by
  rw [hs]
  calc g * t * g⁻¹ * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by group
   _ = 1 := by rw [ht2]; group
 have hst : ∀ y : V, act s (act t y) = act t (act s y) := fun y => by
  rw [<- act_mul_apply, <- act_mul_apply, hcomm]
 have h1 : ∀ u : V, act t u = u -> act s u = u := by
  intro u hu; by_contra hsu
  have hy1 : u * (act s u)⁻¹ ≠ 1 := fun h => hsu (mul_inv_eq_one.mp h).symm
  exact hno _ hy1 (by rw [map_mul, map_inv, <- hst, hu])
   (by rw [map_mul, map_inv, <- act_mul_apply, hs2, act_one_apply, mul_inv_rev, inv_inv])
 have e1 : t * g⁻¹ = g⁻¹ * s := by
  rw [hs]; group
 have h2 : ∀ u : V, act t u = u -> act t (act g⁻¹ u) = act g⁻¹ u := by
  intro u hu; rw [<- act_mul_apply, e1, act_mul_apply, h1 u hu]
 have h3 : ∀ n : ℕ, ∀ u : V, act t u = u -> act t (act (g⁻¹ ^ n) u) = act (g⁻¹ ^ n) u := by
  intro n
  induction n with
  | zero =>
   intro u hu; rw [pow_zero, act_one_apply]; exact hu
  | succ n ih =>
   intro u hu; rw [pow_succ', act_mul_apply]; exact h2 _ (ih u hu)
 have h4 : ∀ u : V, act t u = u -> act t (act g u) = act g u := by
  intro u hu; have hpos : 0 < orderOf g⁻¹ := orderOf_pos _
  have e2 : g⁻¹ ^ (orderOf g⁻¹ - 1) = g := by
   have h' : g⁻¹ ^ (orderOf g⁻¹ - 1) * g⁻¹ = 1 := by
    rw [<- pow_succ, Nat.sub_add_cancel hpos]; exact pow_orderOf_eq_one g⁻¹
   rw [eq_inv_of_mul_eq_one_left h', inv_inv]
  have h := h3 (orderOf g⁻¹ - 1) u hu; rwa [e2] at h
 have h5' : ∀ u : V, act s u = u -> act t u = u := by
  intro u hu
  have e3 : act t (act g⁻¹ u) = act g⁻¹ u := by
   rw [<- act_mul_apply, e1, act_mul_apply, hu]
  have h := h4 _ e3; rwa [<- act_mul_apply act g g⁻¹, mul_inv_cancel, act_one_apply] at h
 apply hne; apply hinj; apply MulEquiv.ext; intro y
 have hp : act s (y * act t y) = y * act t y :=
  h1 _ (by rw [map_mul, <- act_mul_apply, ht2, act_one_apply, mul_comm])
 have hn : act s (y * (act t y)⁻¹) = (y * (act t y)⁻¹)⁻¹ := by
  obtain ⟨n, hn⟩ : ∃ n : V, n = y * (act t y)⁻¹ := ⟨_, rfl⟩; rw [<- hn]
  have htn : act t n = n⁻¹ := by
   rw [hn, map_mul, map_inv, <- act_mul_apply, ht2, act_one_apply, mul_inv_rev, inv_inv]
  have hfix : act s (n * act s n) = n * act s n := by
   rw [map_mul, <- act_mul_apply, hs2, act_one_apply, mul_comm]
  have h6 := h5' _ hfix; rw [map_mul, <- hst, htn, map_inv, <- mul_inv] at h6
  exact eq_inv_of_mul_eq_one_right (eq_one_of_inv_eq_self_of_pow_five (h5 _) h6)
 apply eq_of_mul_self_eq_mul_self_of_pow_five h5
 have e4 : y * y = (y * act t y) * (y * (act t y)⁻¹) := by
  rw [mul_mul_mul_comm, mul_inv_cancel, mul_one]
 have hsyy : act s (y * y) = (y * act t y) * (y * (act t y)⁻¹)⁻¹ := by
  rw [e4, map_mul, hp, hn]
 rw [<- map_mul, hsyy, mul_inv_rev, inv_inv]
 calc y * act t y * (act t y * y⁻¹) = (act t y * act t y) * (y * y⁻¹) := by ac_rfl
  _ = act t y * act t y := by rw [mul_inv_cancel, mul_one]
theorem ModCfg.false_of_nine_le_ncard_conj {H : Type} [Group H] [Finite H] {V : Type}
  [CommGroup V] [Finite V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x)
  (hx : orderOf x = 8) (A : Subgroup H) (hAn : A.Normal) (hA2 : ∀ a ∈ A, a * a = 1)
  (hAc : ∀ a ∈ A, ∀ c ∈ A, a * c = c * a) (htA : x ^ 4 ∈ A)
  (h9 : 9 ≤ {s : H | ∃ g : H, g * x ^ 4 * g⁻¹ = s}.ncard) : False := by
 classical
 have h5 := ModCfg.pow_five hcfg; have hinj := ModCfg.injective hcfg
 have hfpf : ∀ w : V, act x w = w -> w = 1 := (ModCfg.out hcfg).2.2.2.2.2.2.2.1
 have hC := ModCfg.centralizer_eq_zpowers hcfg hx
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x; obtain ⟨t, ht⟩ : ∃ t : H, t = x ^ 4 := ⟨_, rfl⟩
 rw [<- ht] at htA h9
 have ht1 : t ≠ 1 := fun h => by
  rw [ht] at h; have hd := orderOf_dvd_of_pow_eq_one h; rw [hx] at hd; omega
 have ht2 : t * t = 1 := by
  rw [ht, <- pow_add]; exact hx8
 have htx : ∀ n : ℕ, t * x ^ n = x ^ n * t := fun n => by
  rw [ht, <- pow_add, <- pow_add, add_comm]
 obtain ⟨Cl, hCldef⟩ : ∃ Cl : Set H, Cl = {s : H | ∃ g : H, g * t * g⁻¹ = s} := ⟨_, rfl⟩
 rw [<- hCldef] at h9
 have hCl : ∀ s, s ∈ Cl ↔ ∃ g : H, g * t * g⁻¹ = s := fun s => by
  rw [hCldef]; rfl
 have hClA : ∀ s ∈ Cl, s ∈ A := fun s hs => by
  obtain ⟨g, rfl⟩ := (hCl s).mp hs; exact hAn.conj_mem _ htA g
 have hCl1 : ∀ s ∈ Cl, s ≠ 1 := fun s hs h1 => by
  obtain ⟨g, rfl⟩ := (hCl s).mp hs; apply ht1
  calc t = g⁻¹ * (g * t * g⁻¹) * g := by group
   _ = 1 := by rw [h1]; group
 have htA' : ∀ a ∈ A, ∀ y : V, act t (act a y) = act a (act t y) := fun a ha y => by
  rw [<- act_mul_apply, <- act_mul_apply, hAc t htA a ha]
 have hconjA : ∀ a ∈ A, ∀ g : H, g⁻¹ * a * g ∈ A := fun a ha g => by
  have h := hAn.conj_mem a ha g⁻¹; rwa [inv_inv] at h
 have hinvA : ∀ a ∈ A, a⁻¹ = a := fun a ha => inv_eq_of_mul_eq_one_left (hA2 a ha)
 have hgen : ∀ v : V, v ≠ 1 -> act t v = v⁻¹ -> (∀ a ∈ A, act a v = v ∨ act a v = v⁻¹) →
   (∀ n : ℕ, act (x ^ n) v ≠ 1) ∧
   (∀ n : ℕ, act t (act (x ^ n) v) = (act (x ^ n) v)⁻¹) ∧
   (∀ a ∈ A, ∀ n : ℕ, act a (act (x ^ n) v) = act (x ^ n) v ∨
    act a (act (x ^ n) v) = (act (x ^ n) v)⁻¹) := by
  intro v hv1 hvt hvw
  refine ⟨fun n h => hv1 ((MulEquiv.map_eq_one_iff _).mp h), fun n => ?_, fun a ha n => ?_⟩
  ·rw [<- act_mul_apply, htx, act_mul_apply, hvt, map_inv]
  ·have e1 : act a (act (x ^ n) v) = act (x ^ n) (act ((x ^ n)⁻¹ * a * x ^ n) v) := by
    rw [<- act_mul_apply, <- act_mul_apply]; congr 2; group
   rcases hvw _ (hconjA a ha (x ^ n)) with h | h
   ·left
    rw [e1, h]
   ·right
    rw [e1, h, map_inv]
 obtain ⟨v, hv1, hvt, hvw⟩ : ∃ v : V, v ≠ 1 ∧ act t v = v⁻¹ ∧
   ∀ a ∈ A, act a v = v ∨ act a v = v⁻¹ := by
  have hW : invSub (act t) ≠ ⊥ := by
   obtain ⟨y, hy⟩ : ∃ y : V, act t y ≠ y := by
    by_contra hall
    push Not at hall
    apply ht1; apply hinj; apply MulEquiv.ext; intro y; rw [hall y, map_one, MulAut.one_apply]
   intro hbot
   have hm : y * (act t y)⁻¹ ∈ invSub (act t) := by
    rw [mem_invSub, map_mul, map_inv, <- act_mul_apply, ht2, act_one_apply, mul_inv_rev,
     inv_inv]
   rw [hbot, Subgroup.mem_bot] at hm; exact hy (mul_inv_eq_one.mp hm).symm
  obtain ⟨v, hvW, hv1, hvw⟩ := exists_weight_vector act h5 A hAc hA2 (invSub (act t)) hW
   (fun b hb y hy => by
    rw [mem_invSub] at hy ⊢
    rw [htA' b hb, hy, map_inv])
  exact ⟨v, hv1, mem_invSub.mp hvW, hvw⟩
 obtain ⟨hv_ne1, hv_t, hv_w⟩ := hgen v hv1 hvt hvw
 have hvt4 : act (x ^ 4) v = v⁻¹ := by
  rw [<- ht]; exact hvt
 obtain ⟨s₀, hs₀Cl, hs₀odd⟩ : ∃ s ∈ Cl, xor (actSign act (act (x ^ 0) v) s)
   (xor (actSign act (act (x ^ 1) v) s) (xor (actSign act (act (x ^ 2) v) s)
    (actSign act (act (x ^ 3) v) s))) = true := by
  by_contra hno
  push Not at hno
  have hS : ∀ s ∈ Cl, actPat act x v s ∈ evenPats := by
   intro s hs; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
   ·exact Bool.eq_false_iff.mpr (hno s hs)
   ·intro hp
    apply hCl1 s hs
    apply eq_one_of_fixes_orbit_of_mul_self act h5 hx hC hv1 hvt4 (hA2 s (hClA s hs))
    intro i hi; apply act_eq_of_actSign_eq_false (hv_w s (hClA s hs) i); interval_cases i
    ·exact congrArg (fun p => p.1) hp
    ·exact congrArg (fun p => p.2.1) hp
    ·exact congrArg (fun p => p.2.2.1) hp
    ·exact congrArg (fun p => p.2.2.2) hp
  have hle := (ncard_le_card_of_actPat act h5 hx hC A hA2 hv1 hvt4 hv_w Cl hClA evenPats hS).1
  rw [card_evenPats] at hle; omega
 obtain ⟨e, heA, j, hj, hej, hei⟩ : ∃ e ∈ A, ∃ j : ℕ, j < 4 ∧
   act e (act (x ^ j) v) = (act (x ^ j) v)⁻¹ ∧
   ∀ i : ℕ, i < 4 -> i ≠ j -> act e (act (x ^ i) v) = act (x ^ i) v := by
  have hne : ∀ n : ℕ, act (x ^ n) v ≠ (act (x ^ n) v)⁻¹ := fun n =>
   ne_inv_of_ne_one_of_pow_five h5 (hv_ne1 n)
  obtain ⟨c, hc⟩ := exists_unit_of_odd _ _ _ _ hs₀odd
  obtain ⟨e, heA, hsg⟩ : ∃ e ∈ A, ∀ i : ℕ,
    actSign act (act (x ^ i) v) e = xor (actSign act (act (x ^ i) v) s₀) c := by
   cases c
   ·exact ⟨s₀, hClA s₀ hs₀Cl, fun i => (Bool.xor_false _).symm⟩
   ·refine ⟨s₀ * t, A.mul_mem (hClA s₀ hs₀Cl) htA, fun i => ?_⟩
    rw [actSign_mul (hne i) (hv_w s₀ (hClA s₀ hs₀Cl) i) (hv_w t htA i),
     actSign_eq_true.mpr (hv_t i)]
  have hT : ∀ i : ℕ, xor (actSign act (act (x ^ i) v) s₀) c = true →
    act e (act (x ^ i) v) = (act (x ^ i) v)⁻¹ := fun i h =>
   actSign_eq_true.mp ((hsg i).trans h)
  have hF : ∀ i : ℕ, xor (actSign act (act (x ^ i) v) s₀) c = false →
    act e (act (x ^ i) v) = act (x ^ i) v := fun i h =>
   act_eq_of_actSign_eq_false (hv_w e heA i) ((hsg i).trans h)
  refine ⟨e, heA, ?_⟩
  rcases hc with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  ·refine ⟨0, by norm_num, hT 0 h0, fun i hi hij => ?_⟩
   interval_cases i
   ·exact absurd rfl hij
   ·exact hF 1 h1
   ·exact hF 2 h2
   ·exact hF 3 h3
  ·refine ⟨1, by norm_num, hT 1 h1, fun i hi hij => ?_⟩
   interval_cases i
   ·exact hF 0 h0
   ·exact absurd rfl hij
   ·exact hF 2 h2
   ·exact hF 3 h3
  ·refine ⟨2, by norm_num, hT 2 h2, fun i hi hij => ?_⟩
   interval_cases i
   ·exact hF 0 h0
   ·exact hF 1 h1
   ·exact absurd rfl hij
   ·exact hF 3 h3
  ·refine ⟨3, by norm_num, hT 3 h3, fun i hi hij => ?_⟩
   interval_cases i
   ·exact hF 0 h0
   ·exact hF 1 h1
   ·exact hF 2 h2
   ·exact absurd rfl hij
 obtain ⟨v', hv'⟩ : ∃ v' : V, v' = act (x ^ j) v := ⟨_, rfl⟩
 have hv'1 : v' ≠ 1 := by
  rw [hv']; exact hv_ne1 j
 have hv't : act t v' = v'⁻¹ := by
  rw [hv']; exact hv_t j
 have hv'w : ∀ a ∈ A, act a v' = v' ∨ act a v' = v'⁻¹ := fun a ha => by
  rw [hv']; exact hv_w a ha j
 have hv't4 : act (x ^ 4) v' = v'⁻¹ := by
  rw [<- ht]; exact hv't
 have he0 : act e v' = v'⁻¹ := by
  rw [hv']; exact hej
 have he : ∀ i : ℕ, 0 < i -> i < 4 -> act e (act (x ^ i) v') = act (x ^ i) v' := by
  intro i hi0 hi4; rw [hv', <- act_mul_apply act (x ^ i) (x ^ j), <- pow_add]
  exact (act_orbit_sign act hvt4 hj hej hei (i + j)).2 (by omega)
 obtain ⟨hv'_ne1, hv'_t, hv'_w⟩ := hgen v' hv'1 hv't hv'w
 have hne' : ∀ n : ℕ, act (x ^ n) v' ≠ (act (x ^ n) v')⁻¹ := fun n =>
  ne_inv_of_ne_one_of_pow_five h5 (hv'_ne1 n)
 have he₁A : x * e * x⁻¹ ∈ A := hAn.conj_mem e heA x
 have hf₀A : e * (x * e * x⁻¹) ∈ A := A.mul_mem heA he₁A
 have htab := act_conj_orbit_sign act hx8 hv't4 he0 he
 by_cases hM : ∃ u : V, act t u = u ∧ act (e * (x * e * x⁻¹)) u ≠ u
 ·
  obtain ⟨u₀, hu₀t, hu₀f⟩ := hM
  have hU : fixSub (act t) ⊓ invSub (act (e * (x * e * x⁻¹))) ≠ ⊥ := by
   intro hbot
   have hm : u₀ * (act (e * (x * e * x⁻¹)) u₀)⁻¹ ∈
     fixSub (act t) ⊓ invSub (act (e * (x * e * x⁻¹))) := by
    refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
    ·rw [mem_fixSub, map_mul, map_inv, htA' _ hf₀A, hu₀t]
    ·rw [mem_invSub, map_mul, map_inv, <- act_mul_apply act (e * (x * e * x⁻¹)),
      hA2 _ hf₀A, act_one_apply, mul_inv_rev, inv_inv]
   rw [hbot, Subgroup.mem_bot] at hm; exact hu₀f (mul_inv_eq_one.mp hm).symm
  obtain ⟨u, huU, hu1, huw⟩ := exists_weight_vector act h5 A hAc hA2 _ hU
   (fun b hb y hy => by
    obtain ⟨hy1, hy2⟩ := Subgroup.mem_inf.mp hy; rw [mem_fixSub] at hy1; rw [mem_invSub] at hy2
    refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
    ·rw [mem_fixSub, htA' b hb, hy1]
    ·rw [mem_invSub, <- act_mul_apply, hAc _ hf₀A b hb, act_mul_apply, hy2, map_inv])
  obtain ⟨hut, huf⟩ := Subgroup.mem_inf.mp huU; rw [mem_fixSub] at hut
  rw [mem_invSub, act_mul_apply] at huf
  have hut4 : act (x ^ 4) u = u := by
   rw [<- ht]; exact hut
  have hune := ne_inv_of_ne_one_of_pow_five h5 hu1; rcases huw e heA with h | h
  ·have h1 : act (x * e * x⁻¹) u = u⁻¹ := by
    rcases huw _ he₁A with h' | h'
    ·rw [h', h] at huf
     exact absurd huf hune
    ·exact h'
   refine ModCfg.false_of_weight_vectors hcfg hx A hAn hA2 (v := act x v') (u := u)
    (e := x * e * x⁻¹) ?_ ?_ ?_ he₁A ?_ ?_ hu1 hut4 huw h1 ?_
   ·have h' := hv'_ne1 1
    rwa [pow_one] at h'
   ·have h' := hv'_t 1
    rw [pow_one] at h'; rw [<- ht]; exact h'
   ·intro a ha
    have h' := hv'_w a ha 1; rwa [pow_one] at h'
   ·rw [<- act_mul_apply, inv_mul_cancel_right, act_mul_apply, he0, map_inv]
   ·intro i hi0 hi4
    have e1 : act (x ^ i) (act x v') = act x (act (x ^ i) v') := by
     rw [<- act_mul_apply, <- act_mul_apply, <- pow_succ, <- pow_succ']
    rw [e1, <- act_mul_apply, inv_mul_cancel_right, act_mul_apply, he i hi0 hi4]
   ·have h' := act_conj_sq_eq_of_weight act h5 hfpf A hAn hut4 huw heA h
    have e2 : x * (x * e * x⁻¹) * x⁻¹ = x ^ 2 * e * (x ^ 2)⁻¹ := by
     rw [pow_two, mul_inv_rev]; simp only [mul_assoc]
    rw [e2]; exact h'
  ·have h1 : act (x * e * x⁻¹) u = u := by
    rcases huw _ he₁A with h' | h'
    ·exact h'
    ·rw [h', map_inv, h, inv_inv] at huf
     exact absurd huf hune
   exact ModCfg.false_of_weight_vectors hcfg hx A hAn hA2 hv'1 hv't4 hv'w heA he0 he hu1 hut4
    huw h h1
 ·
  push Not at hM
  obtain ⟨ee, hee⟩ : ∃ ee : ℕ -> H, ∀ i, ee i = x ^ i * e * (x ^ i)⁻¹ := ⟨_, fun _ => rfl⟩
  have heeA : ∀ i, ee i ∈ A := fun i => by
   rw [hee]; exact hAn.conj_mem e heA _
  have hee0 : ee 0 = e := by rw [hee, pow_zero, one_mul, inv_one, mul_one]
  have hee1 : ee 1 = x * e * x⁻¹ := by rw [hee, pow_one]
  have hfk : ∀ k : ℕ, ∀ u : V, act t u = u -> act (ee k * ee (k + 1)) u = u := by
   intro k u hu
   have e1 : ee k * ee (k + 1) = x ^ k * (e * (x * e * x⁻¹)) * (x ^ k)⁻¹ := by
    rw [hee, hee, pow_succ]; group
   have hc : t * (x ^ k)⁻¹ = (x ^ k)⁻¹ * t :=
    (Commute.inv_right (show Commute t (x ^ k) from htx k)).eq
   have h1 : act t (act ((x ^ k)⁻¹) u) = act ((x ^ k)⁻¹) u := by
    rw [<- act_mul_apply, hc, act_mul_apply, hu]
   rw [e1, act_mul_apply, act_mul_apply, hM _ h1, <- act_mul_apply, mul_inv_cancel,
    act_one_apply]
  have tinv : ∀ i : ℕ, i < 4 -> act (ee i) (act (x ^ i) v') = (act (x ^ i) v')⁻¹ := by
   intro i hi; rw [hee]; exact (htab i i).1 (by omega)
  have tfix : ∀ i j : ℕ, i < 4 -> j < 4 -> i ≠ j →
    act (ee j) (act (x ^ i) v') = act (x ^ i) v' := by
   intro i j hi hj hij; rw [hee]; exact (htab j i).2 (by omega)
  have hodd : ∀ s ∈ Cl, s ≠ t -> xor (actSign act (act (x ^ 0) v') s)
    (xor (actSign act (act (x ^ 1) v') s) (xor (actSign act (act (x ^ 2) v') s)
     (actSign act (act (x ^ 3) v') s))) = true := by
   intro s hs hst; have hsA := hClA s hs; obtain ⟨g, hg⟩ := (hCl s).mp hs
   obtain ⟨u₀, hu₀1, hu₀t, hu₀s⟩ := exists_fixed_inverted_of_conj act hinj h5 (t := t)
    (g := g) ht2 (by rw [hg]; exact hst) (by rw [hg]; exact hAc s hsA t htA)
   rw [hg] at hu₀s
   have hU : fixSub (act t) ⊓ invSub (act s) ≠ ⊥ := by
    intro hbot
    have hm : u₀ ∈ fixSub (act t) ⊓ invSub (act s) :=
     Subgroup.mem_inf.mpr ⟨mem_fixSub.mpr hu₀t, mem_invSub.mpr hu₀s⟩
    rw [hbot, Subgroup.mem_bot] at hm; exact hu₀1 hm
   obtain ⟨u, huU, hu1, huw⟩ := exists_weight_vector act h5 A hAc hA2 _ hU
    (fun b hb y hy => by
     obtain ⟨hy1, hy2⟩ := Subgroup.mem_inf.mp hy; rw [mem_fixSub] at hy1
     rw [mem_invSub] at hy2; refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
     ·rw [mem_fixSub, htA' b hb, hy1]
     ·rw [mem_invSub, <- act_mul_apply, hAc s hsA b hb, act_mul_apply, hy2, map_inv])
   obtain ⟨hut, hus⟩ := Subgroup.mem_inf.mp huU; rw [mem_fixSub] at hut; rw [mem_invSub] at hus
   have hune := ne_inv_of_ne_one_of_pow_five h5 hu1
   have hχ : ∀ a ∈ A, ∀ b ∈ A,
     actSign act u (a * b) = xor (actSign act u a) (actSign act u b) :=
    fun a ha b hb => actSign_mul hune (huw a ha) (huw b hb)
   obtain ⟨κ, hκ⟩ : ∃ κ : Bool, κ = actSign act u (ee 0) := ⟨_, rfl⟩
   have hκs : ∀ k : ℕ, actSign act u (ee k) = κ -> actSign act u (ee (k + 1)) = κ := by
    intro k hk
    have h1 : actSign act u (ee k * ee (k + 1)) = false :=
     actSign_eq_false.mpr (by rw [hfk k u hut]; exact hune)
    rw [hχ _ (heeA k) _ (heeA (k + 1)), hk] at h1; exact eq_of_xor_eq_false _ _ h1
   have hκ0 : actSign act u (ee 0) = κ := hκ.symm; have hκ1 := hκs 0 hκ0; have hκ2 := hκs 1 hκ1
   have hκ3 := hκs 2 hκ2
   obtain ⟨b0, hb0⟩ : ∃ b : Bool, b = actSign act (act (x ^ 0) v') s := ⟨_, rfl⟩
   obtain ⟨b1, hb1⟩ : ∃ b : Bool, b = actSign act (act (x ^ 1) v') s := ⟨_, rfl⟩
   obtain ⟨b2, hb2⟩ : ∃ b : Bool, b = actSign act (act (x ^ 2) v') s := ⟨_, rfl⟩
   obtain ⟨b3, hb3⟩ : ∃ b : Bool, b = actSign act (act (x ^ 3) v') s := ⟨_, rfl⟩
   rw [<- hb0, <- hb1, <- hb2, <- hb3]
   have hpA : ∀ (b : Bool) (j : ℕ), cond b (ee j) 1 ∈ A := by
    intro b j
    cases b
    ·exact A.one_mem
    ·exact heeA j
   have hσp : ∀ (b : Bool) (i j : ℕ), i < 4 -> j < 4 →
     actSign act (act (x ^ i) v') (cond b (ee j) 1) = (b && decide (i = j)) := by
    intro b i j hi hj
    cases b
    ·rw [cond_false, Bool.false_and]
     exact actSign_one (hne' i)
    ·rw [cond_true, Bool.true_and]
     by_cases hij : i = j
     ·rw [decide_eq_true hij, <- hij]
      exact actSign_eq_true.mpr (tinv i hi)
     ·rw [decide_eq_false hij]
      exact actSign_eq_false.mpr (by rw [tfix i j hi hj hij]; exact hne' i)
   have hχp : ∀ (b : Bool) (j : ℕ), j < 4 →
     actSign act u (cond b (ee j) 1) = (b && κ) := by
    intro b j hj
    cases b
    ·rw [cond_false, Bool.false_and]
     exact actSign_one hune
    ·rw [cond_true, Bool.true_and]
     interval_cases j
     ·exact hκ0
     ·exact hκ1
     ·exact hκ2
     ·exact hκ3
   have hm1 : s * cond b0 (ee 0) 1 ∈ A := A.mul_mem hsA (hpA _ _)
   have hm2 : s * cond b0 (ee 0) 1 * cond b1 (ee 1) 1 ∈ A := A.mul_mem hm1 (hpA _ _)
   have hm3 : s * cond b0 (ee 0) 1 * cond b1 (ee 1) 1 * cond b2 (ee 2) 1 ∈ A :=
    A.mul_mem hm2 (hpA _ _)
   have hm4 : s * cond b0 (ee 0) 1 * cond b1 (ee 1) 1 * cond b2 (ee 2) 1 *
     cond b3 (ee 3) 1 ∈ A := A.mul_mem hm3 (hpA _ _)
   have hσr : ∀ i : ℕ, i < 4 -> actSign act (act (x ^ i) v')
     (s * cond b0 (ee 0) 1 * cond b1 (ee 1) 1 * cond b2 (ee 2) 1 * cond b3 (ee 3) 1) =
     false := by
    intro i hi
    rw [actSign_mul (hne' i) (hv'_w _ hm3 i) (hv'_w _ (hpA _ _) i),
     actSign_mul (hne' i) (hv'_w _ hm2 i) (hv'_w _ (hpA _ _) i),
     actSign_mul (hne' i) (hv'_w _ hm1 i) (hv'_w _ (hpA _ _) i),
     actSign_mul (hne' i) (hv'_w _ hsA i) (hv'_w _ (hpA _ _) i),
     hσp b0 i 0 hi (by norm_num), hσp b1 i 1 hi (by norm_num), hσp b2 i 2 hi (by norm_num),
     hσp b3 i 3 hi (by norm_num)]
    interval_cases i
    ·rw [<- hb0]
     simp
    ·rw [<- hb1]
     simp
    ·rw [<- hb2]
     simp
    ·rw [<- hb3]
     simp
   have hr1 : s * cond b0 (ee 0) 1 * cond b1 (ee 1) 1 * cond b2 (ee 2) 1 * cond b3 (ee 3) 1 =
     1 :=
    eq_one_of_fixes_orbit_of_mul_self act h5 hx hC hv'1 hv't4 (hA2 _ hm4)
     (fun i hi => act_eq_of_actSign_eq_false (hv'_w _ hm4 i) (hσr i hi))
   have hχr : actSign act u
     (s * cond b0 (ee 0) 1 * cond b1 (ee 1) 1 * cond b2 (ee 2) 1 * cond b3 (ee 3) 1) =
     false := by
    rw [hr1]; exact actSign_one hune
   rw [hχ _ hm3 _ (hpA _ _), hχ _ hm2 _ (hpA _ _), hχ _ hm1 _ (hpA _ _), hχ _ hsA _ (hpA _ _),
    hχp b0 0 (by norm_num), hχp b1 1 (by norm_num), hχp b2 2 (by norm_num),
    hχp b3 3 (by norm_num), actSign_eq_true.mpr hus] at hχr
   exact odd_of_xor_and κ b0 b1 b2 b3 hχr
  have hS : ∀ s ∈ Cl, actPat act x v' s ∈ oddPats := by
   intro s hs; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; by_cases hst : s = t
   ·right
    rw [hst]
    unfold actPat
    rw [actSign_eq_true.mpr (hv'_t 0), actSign_eq_true.mpr (hv'_t 1),
     actSign_eq_true.mpr (hv'_t 2), actSign_eq_true.mpr (hv'_t 3)]
   ·left
    exact hodd s hs hst
  obtain ⟨s, hsCl, hsp⟩ := (ncard_le_card_of_actPat act h5 hx hC A hA2 hv'1 hv't4 hv'_w Cl hClA
   oddPats hS).2 (by rw [card_oddPats]; exact h9) _ mem_oddPats_unit
  have hse : s = e := by
   have hsA := hClA s hsCl
   have hm : s * e = 1 := by
    apply eq_one_of_fixes_orbit_of_mul_self act h5 hx hC hv'1 hv't4
     (hA2 _ (A.mul_mem hsA heA))
    intro i hi; apply act_eq_of_actSign_eq_false (hv'_w _ (A.mul_mem hsA heA) i)
    rw [actSign_mul (hne' i) (hv'_w s hsA i) (hv'_w e heA i)]; interval_cases i
    ·have h1 : actSign act (act (x ^ 0) v') s = true := congrArg (fun p => p.1) hsp
     have h2 : actSign act (act (x ^ 0) v') e = true := by
      have h' := tinv 0 (by norm_num)
      rw [hee0] at h'; exact actSign_eq_true.mpr h'
     rw [h1, h2]; rfl
    ·have h1 : actSign act (act (x ^ 1) v') s = false := congrArg (fun p => p.2.1) hsp
     have h2 : actSign act (act (x ^ 1) v') e = false := by
      have h' := tfix 1 0 (by norm_num) (by norm_num) (by norm_num)
      rw [hee0] at h'; exact actSign_eq_false.mpr (by rw [h']; exact hne' 1)
     rw [h1, h2]; rfl
    ·have h1 : actSign act (act (x ^ 2) v') s = false := congrArg (fun p => p.2.2.1) hsp
     have h2 : actSign act (act (x ^ 2) v') e = false := by
      have h' := tfix 2 0 (by norm_num) (by norm_num) (by norm_num)
      rw [hee0] at h'; exact actSign_eq_false.mpr (by rw [h']; exact hne' 2)
     rw [h1, h2]; rfl
    ·have h1 : actSign act (act (x ^ 3) v') s = false := congrArg (fun p => p.2.2.2) hsp
     have h2 : actSign act (act (x ^ 3) v') e = false := by
      have h' := tfix 3 0 (by norm_num) (by norm_num) (by norm_num)
      rw [hee0] at h'; exact actSign_eq_false.mpr (by rw [h']; exact hne' 3)
     rw [h1, h2]; rfl
   rw [eq_inv_of_mul_eq_one_left hm, hinvA e heA]
  rw [hse] at hsCl; obtain ⟨h, hh⟩ := (hCl e).mp hsCl
  obtain ⟨a'', ha''⟩ : ∃ a'' : H, a'' = h * (e * (x * e * x⁻¹)) * h⁻¹ := ⟨_, rfl⟩
  have ha''A : a'' ∈ A := by
   rw [ha'']; exact hAn.conj_mem _ hf₀A h
  have hfixe : ∀ y : V, act e y = y -> act a'' y = y := by
   intro y hy
   have e1 : t * h⁻¹ = h⁻¹ * e := by
    rw [<- hh]; group
   have h1 : act t (act h⁻¹ y) = act h⁻¹ y := by
    rw [<- act_mul_apply, e1, act_mul_apply, hy]
   rw [ha'', act_mul_apply, act_mul_apply, hM _ h1, <- act_mul_apply, mul_inv_cancel,
    act_one_apply]
  have e_fix : ∀ i : ℕ, 0 < i -> i < 4 -> act e (act (x ^ i) v') = act (x ^ i) v' := he
  have e_inv : act e (act (x ^ 0) v') = (act (x ^ 0) v')⁻¹ := by
   rw [pow_zero, act_one_apply]; exact he0
  have e₁_0 : act (x * e * x⁻¹) (act (x ^ 0) v') = act (x ^ 0) v' := by
   have h' := tfix 0 1 (by norm_num) (by norm_num) (by norm_num)
   rwa [hee1] at h'
  have e₁_2 : act (x * e * x⁻¹) (act (x ^ 2) v') = act (x ^ 2) v' := by
   have h' := tfix 2 1 (by norm_num) (by norm_num) (by norm_num)
   rwa [hee1] at h'
  rcases hv'_w a'' ha''A 0 with h0 | h0
  ·have h1 : a'' = 1 := by
    apply eq_one_of_fixes_orbit_of_mul_self act h5 hx hC hv'1 hv't4 (hA2 _ ha''A); intro i hi
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    ·rw [hi0]
     exact h0
    ·exact hfixe _ (e_fix i hi0 hi)
   have hf1 : e * (x * e * x⁻¹) = 1 := by
    calc e * (x * e * x⁻¹) = h⁻¹ * (h * (e * (x * e * x⁻¹)) * h⁻¹) * h := by group
     _ = 1 := by rw [<- ha'', h1]; group
   have h2 : act (e * (x * e * x⁻¹)) (act (x ^ 0) v') = (act (x ^ 0) v')⁻¹ := by
    rw [act_mul_apply, e₁_0, e_inv]
   rw [hf1, act_one_apply] at h2; exact hne' 0 h2
  ·have h1 : a'' * e = 1 := by
    apply eq_one_of_fixes_orbit_of_mul_self act h5 hx hC hv'1 hv't4
     (hA2 _ (A.mul_mem ha''A heA))
    intro i hi; rcases Nat.eq_zero_or_pos i with hi0 | hi0
    ·rw [hi0, act_mul_apply, e_inv, map_inv, h0, inv_inv]
    ·rw [act_mul_apply, e_fix i hi0 hi, hfixe _ (e_fix i hi0 hi)]
   have ha''e : a'' = e := by rw [eq_inv_of_mul_eq_one_left h1, hinvA e heA]
   have hft : e * (x * e * x⁻¹) = t := by
    calc e * (x * e * x⁻¹) = h⁻¹ * (h * (e * (x * e * x⁻¹)) * h⁻¹) * h := by group
     _ = h⁻¹ * (h * t * h⁻¹) * h := by rw [<- ha'', ha''e, hh]
     _ = t := by group
   have h2 : act (e * (x * e * x⁻¹)) (act (x ^ 2) v') = act (x ^ 2) v' := by
    rw [act_mul_apply, e₁_2, e_fix 2 (by norm_num) (by norm_num)]
   rw [hft, hv'_t 2] at h2; exact hne' 2 h2.symm
theorem ModCfg.pow_four_central_of_mem_abelian_normal {H : Type} [Group H] [Finite H]
  {V : Type} [CommGroup V] [Finite V] {act : H →* MulAut V} {x : H}
  (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8) (A : Subgroup H) (hAn : A.Normal)
  (hA2 : ∀ a ∈ A, a * a = 1) (hAc : ∀ a ∈ A, ∀ c ∈ A, a * c = c * a) (htA : x ^ 4 ∈ A)
  (g : H) : g * x ^ 4 * g⁻¹ = x ^ 4 := by
 by_contra hg; obtain ⟨j, hj⟩ := ModCfg.ncard_conj_pow_four hcfg hx; rcases j with _ | _ | j
 ·rw [pow_zero] at hj
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hj
  have h1 : x ^ 4 ∈ ({a} : Set H) := by
   rw [<- ha]; exact ⟨1, by group⟩
  have h2 : g * x ^ 4 * g⁻¹ ∈ ({a} : Set H) := by
   rw [<- ha]; exact ⟨g, rfl⟩
  rw [Set.mem_singleton_iff] at h1 h2; exact hg (h2.trans h1.symm)
 ·exact ModCfg.false_of_ncard_conj_eq_three hcfg hx A hAn hA2 hAc htA
   (by rw [hj]; norm_num)
 ·refine ModCfg.false_of_nine_le_ncard_conj hcfg hx A hAn hA2 hAc htA ?_
  rw [hj]; have h := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show 2 ≤ j + 1 + 1 by omega)
  norm_num at h; exact h
theorem ModCfg.pow_four_central_of_commute_normalPCore_three {H : Type} [Group H] [Finite H]
  [Group.IsSolvable H] {V : Type} [CommGroup V] [Finite V] {act : H →* MulAut V} {x : H}
  (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8)
  (hT : ∀ u ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H), x ^ 4 * u = u * x ^ 4) (g : H) : g * x ^ 4 = x ^ 4 * g := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hOn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).Normal := normalPCore_normal 2
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 obtain ⟨htO, htc⟩ := ModCfg.pow_four_mem_center_normalPCore_two hcfg hx hT
 let A : Subgroup H :=
  {carrier := {a | a ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧ (∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * a = a * o) ∧ a * a = 1}
   mul_mem' := fun {a b} ha hb => by
    refine ⟨((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).mul_mem ha.1 hb.1, fun o ho => ?_, ?_⟩
    ·rw [<- mul_assoc, ha.2.1 o ho, mul_assoc, hb.2.1 o ho, mul_assoc]
    ·have h1 := ha.2.1 b hb.1
     calc a * b * (a * b) = a * (b * a) * b := by group
      _ = a * (a * b) * b := by rw [h1]
      _ = (a * a) * (b * b) := by group
      _ = 1 := by rw [ha.2.2, hb.2.2, mul_one]
   one_mem' := ⟨((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H)).one_mem, fun o _ => by rw [mul_one, one_mul], mul_one 1⟩
   inv_mem' := fun {a} ha => by
    have h1 : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha.2.2
    change a⁻¹ ∈ {a | a ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧ (∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * a = a * o) ∧
     a * a = 1}
    rw [h1]
    exact ha }
 have hAmem : ∀ a : H, a ∈ A ↔
   a ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) ∧ (∀ o ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H), o * a = a * o) ∧ a * a = 1 := fun a => Iff.rfl
 have hAn : A.Normal := by
  refine ⟨fun a ha k => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (hAmem a).mp ha
  refine (hAmem _).mpr ⟨hOn.conj_mem a h1 k, fun o ho => ?_, ?_⟩
  ·have ho' : k⁻¹ * o * k ∈ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 2 N₉} : Subgroup H) := by
    have h := hOn.conj_mem o ho k⁻¹; rwa [inv_inv] at h
   have h4 := h2 _ ho'
   calc o * (k * a * k⁻¹) = k * ((k⁻¹ * o * k) * a) * k⁻¹ := by group
    _ = k * (a * (k⁻¹ * o * k)) * k⁻¹ := by rw [h4]
    _ = k * a * k⁻¹ * o := by group
  ·calc k * a * k⁻¹ * (k * a * k⁻¹) = k * (a * a) * k⁻¹ := by group
    _ = 1 := by rw [h3]; group
 have hA2 : ∀ a ∈ A, a * a = 1 := fun a ha => ((hAmem a).mp ha).2.2
 have hAc : ∀ a ∈ A, ∀ c ∈ A, a * c = c * a := fun a ha c hc =>
  (((hAmem a).mp ha).2.1 c ((hAmem c).mp hc).1).symm
 have htA : x ^ 4 ∈ A :=
  (hAmem _).mpr ⟨htO, fun o ho => (htc o ho).symm, by rw [<- pow_add]; exact hx8⟩
 have h := ModCfg.pow_four_central_of_mem_abelian_normal hcfg hx A hAn hA2 hAc htA g
 exact mul_inv_eq_iff_eq_mul.mp h
theorem ModCfg.pow_four_central_and_act_inv {H : Type} [Group H] [Finite H]
  [Group.IsSolvable H] {V : Type} [CommGroup V] [Finite V] {act : H →* MulAut V} {x : H}
  (hcfg : Cfg.1 H V act x) (hx : orderOf x = 8)
  (hirr : ∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W -> act h w ∈ W) -> W = ⊥ ∨ W = ⊤) :
  (∀ g : H, g * x ^ 4 = x ^ 4 * g) ∧ ∀ v : V, act (x ^ 4) v = v⁻¹ := by
 have hc : ∀ g : H, g * x ^ 4 = x ^ 4 * g :=
  ModCfg.pow_four_central_of_commute_normalPCore_three hcfg hx
   (ModCfg.pow_four_commute_normalPCore_three hcfg hx)
 exact ⟨hc, ModCfg.act_pow_four_eq_inv_of_central hcfg hirr hx hc⟩
end TCentral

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
 rcases scalar_or_card_eq_eight_of_cyclic_centralizer_aux (restrictAct act Ψ V₁ hinv)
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

-- ===== M8D =====

section M8D
def invertedOf {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) (b : H) :
  Subgroup V where
 carrier := {v | act b v = v⁻¹}
 mul_mem' := fun {a c} ha hc => by
  change act b (a * c) = (a * c)⁻¹
  rw [map_mul, show act b a = a⁻¹ from ha, show act b c = c⁻¹ from hc, mul_inv]
 one_mem' := by
  change act b 1 = 1⁻¹; rw [map_one, inv_one]
 inv_mem' := fun {a} ha => by
  change act b a⁻¹ = a⁻¹⁻¹; rw [map_inv, show act b a = a⁻¹ from ha]
theorem eq_one_of_two_pow_of_three_pow {G : Type*} [Group G] {g : G} {j k : ℕ}
  (h2 : g ^ 2 ^ j = 1) (h3 : g ^ 3 ^ k = 1) : g = 1 :=
 orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow j k (by decide))
  (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h3))
theorem conj_eq_inv_of_commute_imp_eq_one {H : Type*} [Group H] (N : Subgroup H) [Finite N]
  {f : H} (hfN : ∀ n ∈ N, f * n * f⁻¹ ∈ N) (hff : ∀ n ∈ N, f * f * n = n * (f * f))
  (hfix : ∀ n ∈ N, f * n = n * f -> n = 1) : ∀ n ∈ N, f * n * f⁻¹ = n⁻¹ := by
 have hinj : Function.Injective (fun n : N =>
   (⟨(n : H)⁻¹ * (f * n * f⁻¹), N.mul_mem (N.inv_mem n.2) (hfN n n.2)⟩ : N)) := by
  intro n m h
  have h1 : (n : H)⁻¹ * (f * n * f⁻¹) = (m : H)⁻¹ * (f * m * f⁻¹) := congrArg Subtype.val h
  have h2 : (m : H) * (n : H)⁻¹ = f * (m * (n : H)⁻¹) * f⁻¹ := by
   calc (m : H) * (n : H)⁻¹ = m * ((n : H)⁻¹ * (f * n * f⁻¹)) * (f * n * f⁻¹)⁻¹ := by group
    _ = m * ((m : H)⁻¹ * (f * m * f⁻¹)) * (f * n * f⁻¹)⁻¹ := by rw [h1]
    _ = f * (m * (n : H)⁻¹) * f⁻¹ := by group
  exact Subtype.ext (mul_inv_eq_one.mp (hfix _ (N.mul_mem m.2 (N.inv_mem n.2))
   (eq_mul_inv_iff_mul_eq.mp h2).symm)).symm
 intro n hn; obtain ⟨m, hm⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨n, hn⟩
 have hm' : (m : H)⁻¹ * (f * m * f⁻¹) = n := congrArg Subtype.val hm
 have h4 : f * f * m * (f * f)⁻¹ = m := by rw [hff m m.2, mul_inv_cancel_right]
 rw [<- hm']
 calc f * ((m : H)⁻¹ * (f * m * f⁻¹)) * f⁻¹
   = f * (m : H)⁻¹ * f⁻¹ * (f * f * m * (f * f)⁻¹) := by group
  _ = ((m : H)⁻¹ * (f * m * f⁻¹))⁻¹ := by
   rw [h4]; group
theorem exists_two_subgroup_conj_of_normal_three {G : Type*} [Group G] [Finite G]
  {M K : Subgroup G} [M.Normal] (hM : IsPGroup 3 M)
  (hMK : ∀ g : G, ∃ τ ∈ M, ∃ h ∈ K, g = τ * h) {w : G} (hwK : w ∈ K)
  (hw : IsPGroup 2 (Subgroup.zpowers w)) :
  ∃ S₀ : Subgroup G, S₀ ≤ K ∧ IsPGroup 2 S₀ ∧ w ∈ S₀ ∧
   ∀ Q : Subgroup G, IsPGroup 2 Q -> ∃ k : G, ∀ q ∈ Q, k * q * k⁻¹ ∈ S₀ := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨Q₀, hQ₀⟩ := (hw.comap_subtype (K := K)).exists_le_sylow
 have hS : IsPGroup 2 ((Q₀ : Subgroup K).map K.subtype) := Q₀.isPGroup'.map _
 have hKidx : K.index ∣ Nat.card M := by
  have : MulAction.IsPretransitive M (G ⧸ K) := ⟨fun a c => by
   obtain ⟨ga, rfl⟩ := QuotientGroup.mk_surjective a
   obtain ⟨gc, rfl⟩ := QuotientGroup.mk_surjective c; obtain ⟨τ₁, hτ₁, h₁, hh₁, rfl⟩ := hMK ga
   obtain ⟨τ₂, hτ₂, h₂, hh₂, rfl⟩ := hMK gc
   refine ⟨⟨τ₂ * τ₁⁻¹, M.mul_mem hτ₂ (M.inv_mem hτ₁)⟩, ?_⟩
   change ((τ₂ * τ₁⁻¹ * (τ₁ * h₁) : G) : G ⧸ K) = ((τ₂ * h₂ : G) : G ⧸ K); rw [QuotientGroup.eq]
   have e : (τ₂ * τ₁⁻¹ * (τ₁ * h₁))⁻¹ * (τ₂ * h₂) = h₁⁻¹ * h₂ := by group
   rw [e]
   exact K.mul_mem (K.inv_mem hh₁) hh₂⟩
  have h := MulAction.index_stabilizer_of_transitive (G := M) (x := ((1 : G) : G ⧸ K))
  change Nat.card (G ⧸ K) ∣ Nat.card M; rw [<- h]; exact Subgroup.index_dvd_card _
 have hodd : ¬ 2 ∣ ((Q₀ : Subgroup K).map K.subtype).index := by
  rw [Subgroup.index_map_subtype]; intro h
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h | h
  ·exact Q₀.not_dvd_index h
  ·obtain ⟨k, hk⟩ := hM.exists_card_eq
   rw [hk] at hKidx; have h3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (h.trans hKidx); omega
 refine ⟨_, ?_, hS, ⟨⟨w, hwK⟩, hQ₀ (show (⟨w, hwK⟩ : K) ∈ (Subgroup.zpowers w).comap K.subtype
  from Subgroup.mem_zpowers w), rfl⟩, fun Q hQ => exists_conj_le_sylow (hS.toSylow hodd) hQ⟩
 rintro _ ⟨k, -, rfl⟩; exact k.2
theorem exists_zpowers_of_le_zpowers {G : Type*} [Group G] {S : Subgroup G} {r₁ : G}
  (h : ∀ g ∈ S, g ∈ Subgroup.zpowers r₁) : ∃ r ∈ S, ∀ g ∈ S, g ∈ Subgroup.zpowers r := by
 obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := S.subgroupOf (Subgroup.zpowers r₁))
 refine ⟨g, g.2, fun s hs => ?_⟩
 obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨⟨s, h s hs⟩, hs⟩)
 exact Subgroup.mem_zpowers_iff.mpr ⟨i,
  congrArg (fun y : S.subgroupOf (Subgroup.zpowers r₁) => ((y : Subgroup.zpowers r₁) : G)) hi⟩
theorem eq_of_fixed_mul_inverted {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
  (h5 : ∀ v : V, v ^ 5 = 1) {b : H} {a a' c c' : V} (ha : act b a = a) (ha' : act b a' = a')
  (hc : act b c = c⁻¹) (hc' : act b c' = c'⁻¹) (h : a * c = a' * c') : a = a' ∧ c = c' := by
 have h2 : a * c⁻¹ = a' * c'⁻¹ := by
  have h3 := congrArg (act b) h; rwa [map_mul, map_mul, ha, ha', hc, hc'] at h3
 have h3 : a ^ 2 = a' ^ 2 := by
  calc a ^ 2 = a * c * (a * c⁻¹) := by rw [mul_mul_mul_comm, mul_inv_cancel, mul_one, pow_two]
   _ = a' * c' * (a' * c'⁻¹) := by rw [h, h2]
   _ = a' ^ 2 := by rw [mul_mul_mul_comm, mul_inv_cancel, mul_one, pow_two]
 have h4 : a = a' := by
  rw [<- pow_six_eq_self (h5 a), <- pow_six_eq_self (h5 a'), show 6 = 2 * 3 from rfl, pow_mul,
   pow_mul, h3]
 rw [h4] at h; exact ⟨h4, mul_left_cancel h⟩
theorem two_element_facts {P W : Type*} [Group P] [Finite P] [CommGroup W] [Nontrivial W]
  (act : P →* MulAut W) (h5 : ∀ v : W, v ^ 5 = 1) {w : P}
  (hw2 : ∀ v : W, act (w * w) v = v⁻¹) (hzc : ∀ g : P, g * (w * w) = w * w * g)
  (hzz : w * w * (w * w) = 1) {S₀ : Subgroup P} (hS₀ : IsPGroup 2 S₀) (hwS : w ∈ S₀)
  (hcyc : ∃ r : P, ∀ g ∈ S₀, g * w = w * g -> g ∈ Subgroup.zpowers r)
  (hSyl : ∀ Q : Subgroup P, IsPGroup 2 Q -> ∃ k : P, ∀ q ∈ Q, k * q * k⁻¹ ∈ S₀) :
  (∀ g : P, IsPGroup 2 (Subgroup.zpowers g) -> ∀ v : W, v ≠ 1 →
   (act (g * g) v = v -> g * g = 1) ∧ (act (g * g) v = v⁻¹ -> g * g = w * w)) ∧
  ∀ a c : P, a * c = c * a -> a * a = 1 -> a ≠ 1 -> a ≠ w * w -> (c * c = 1 ∨ c * c = w * w) →
   c = 1 ∨ c = w * w ∨ c = a ∨ c = a * (w * w) := by
 classical
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; obtain ⟨v₀, hv₀⟩ := exists_ne (1 : W)
 have hz1 : w * w ≠ 1 := fun h =>
  hv₀ (eq_one_of_inv_eq_self_of_pow_five (h5 v₀) (by rw [<- hw2 v₀, h, act_one_apply]))
 have hw4 : w ^ 2 ^ 2 = 1 := by
  change w ^ (2 * 2) = 1; rw [pow_mul, pow_two w, pow_two, hzz]
 have how : orderOf w = 4 := orderOf_eq_prime_pow (p := 2) (n := 1)
  (by rw [pow_one, pow_two]; exact hz1) hw4
 have hcen : ∀ k y : P, k * y * k⁻¹ = w * w -> y = w * w := fun k y h => by
  calc y = k⁻¹ * (k * y * k⁻¹) * k := by group
   _ = w * w := by rw [h, hzc k⁻¹, inv_mul_cancel_right]
 have hconj : ∀ k y₁ y₂ : P, k * y₁ * k⁻¹ * (k * y₂ * k⁻¹) = k * (y₁ * y₂) * k⁻¹ :=
  fun k y₁ y₂ => by group
 obtain ⟨r₁, hr₁⟩ := hcyc
 obtain ⟨r, hr, hrgen⟩ := exists_zpowers_of_le_zpowers (S := S₀ ⊓ Subgroup.centralizer {w})
  (r₁ := r₁) (fun g hg => hr₁ g hg.1 (Subgroup.mem_centralizer_singleton_iff.mp hg.2))
 obtain ⟨c₀, w₀, hw₀C, hw₀z, hcase⟩ := exists_cyclic_index_two_of_cyclic_centralizer
  hS₀ (w := ⟨w, hwS⟩) (r := ⟨r, hr.1⟩) ((Subgroup.orderOf_mk w hwS).trans how)
  (fun g => Subtype.ext (hzc g)) (fun g hg => by
   obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hrgen g ⟨g.2,
    Subgroup.mem_centralizer_singleton_iff.mpr (congrArg Subtype.val hg)⟩)
   exact Subgroup.mem_zpowers_iff.mpr ⟨i, Subtype.ext ((Subgroup.coe_zpow _ _ _).trans hi)⟩)
 have hz₀ : ((w₀ * w₀ : (S₀ : Subgroup P)) : P) = w * w := congrArg Subtype.val hw₀z
 have hz₀z : w₀ * w₀ * (w₀ * w₀) = 1 := by
  rw [hw₀z]; exact Subtype.ext hzz
 have hz₀1 : w₀ * w₀ ≠ 1 := fun h => hz1 (hz₀.symm.trans (congrArg Subtype.val h))
 have hfree : ∀ d : (S₀ : Subgroup P), d ∈ Subgroup.zpowers c₀ -> d ≠ 1 -> ∀ v : W,
   act (d : P) v = v -> v = 1 := fun d hd hd1 v hv =>
  eq_one_of_act_eq_of_mem_zpowers (act.comp (S₀ : Subgroup P).subtype) h5 hS₀
   (Subgroup.mul_mem _ hw₀C hw₀C) hz₀z (fun u => (congrArg (fun y => act y u) hz₀).trans (hw2 u))
   hd hd1 hv
 have hsq : ∀ d : (S₀ : Subgroup P), d * d ∈ Subgroup.zpowers c₀ := fun d => by
  rcases hcase with hall | ⟨hidx, -⟩
  ·exact hall _
  ·exact (Subgroup.mul_mem_iff_of_index_two hidx).mpr Iff.rfl
 refine ⟨fun g hg v hv => ?_, fun a c hac haa ha1 haz hcc => ?_⟩
 ·obtain ⟨k, hk⟩ := hSyl _ hg
  obtain ⟨g', hg'⟩ : ∃ g' : (S₀ : Subgroup P), (g' : P) = k * g * k⁻¹ :=
   ⟨⟨_, hk g (Subgroup.mem_zpowers g)⟩, rfl⟩
  have hkv : act k v ≠ 1 := fun h => hv ((map_eq_one_iff (act k) (act k).injective).mp h)
  have hgg : ((g' * g' : (S₀ : Subgroup P)) : P) = k * (g * g) * k⁻¹ := by
   have h1 : (g' : P) * g' = k * (g * g) * k⁻¹ := by rw [hg', hconj]
   exact h1
  refine ⟨fun h => ?_, fun h => ?_⟩
  ·have h1 : g' * g' = 1 := by
    by_contra hne; exact hkv (hfree _ (hsq g') hne _ (by rw [hgg, act_conj_apply, h]))
   exact conj_eq_one_iff.mp (hgg.symm.trans (congrArg Subtype.val h1))
  ·have hd : ((g' * g' * (w₀ * w₀) : (S₀ : Subgroup P)) : P) = k * (g * g) * k⁻¹ * (w * w) :=
    congrArg₂ (· * ·) hgg hz₀
   have h1 : g' * g' * (w₀ * w₀) = 1 := by
    by_contra hne
    exact hkv (hfree _ (Subgroup.mul_mem _ (hsq g') (Subgroup.mul_mem _ hw₀C hw₀C)) hne _ (by
     rw [hd, act_mul_apply, hw2, map_inv, act_conj_apply, h, map_inv, inv_inv]))
   have h2 : k * (g * g) * k⁻¹ * (w * w) = 1 := hd.symm.trans (congrArg Subtype.val h1)
   refine hcen k _ ?_
   calc k * (g * g) * k⁻¹ = k * (g * g) * k⁻¹ * (w * w) * (w * w) := by
         rw [mul_assoc _ (w * w), hzz, mul_one]
    _ = w * w := by rw [h2, one_mul]
 ·have hc4 : c ^ 2 ^ 2 = 1 := by
   change c ^ (2 * 2) = 1; rw [pow_mul, pow_two c, pow_two]; rcases hcc with h | h
   ·rw [h, mul_one]
   ·rw [h, hzz]
  obtain ⟨k, hk⟩ := hSyl _
   ((isPGroup_zpowers_of_pow_eq_one (g := a) (k := 1) (by rw [pow_one, pow_two]; exact haa)
    ).to_sup_of_normal_right' (isPGroup_zpowers_of_pow_eq_one hc4) (Subgroup.zpowers_le.mpr
     (mem_normalizer_zpowers_of_conj_mem (by
      rw [hac, mul_inv_cancel_right]
      exact Subgroup.mem_zpowers c))))
  obtain ⟨a', ha'⟩ : ∃ a' : (S₀ : Subgroup P), (a' : P) = k * a * k⁻¹ :=
   ⟨⟨_, hk a (Subgroup.mem_sup_left (Subgroup.mem_zpowers a))⟩, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : (S₀ : Subgroup P), (c' : P) = k * c * k⁻¹ :=
   ⟨⟨_, hk c (Subgroup.mem_sup_right (Subgroup.mem_zpowers c))⟩, rfl⟩
  have ha'a' : a' * a' = 1 := Subtype.ext (by
   rw [Subgroup.coe_mul, Subgroup.coe_one, ha', hconj, haa, mul_one, mul_inv_cancel])
  have ha'1 : a' ≠ 1 := fun h => ha1 (conj_eq_one_iff.mp (ha'.symm.trans (congrArg Subtype.val h)))
  have ha'z : a' ≠ w₀ * w₀ := fun h =>
   haz (hcen k a (ha'.symm.trans ((congrArg Subtype.val h).trans hz₀)))
  have hcomm' : a' * c' = c' * a' := Subtype.ext (by
   rw [Subgroup.coe_mul, Subgroup.coe_mul, ha', hc', hconj, hconj, hac])
  have hc'c' : c' * c' = 1 ∨ c' * c' = w₀ * w₀ := by
   rcases hcc with h | h
   ·exact Or.inl (Subtype.ext (by
     rw [Subgroup.coe_mul, Subgroup.coe_one, hc', hconj, h, mul_one, mul_inv_cancel]))
   ·exact Or.inr (Subtype.ext (by
     rw [hz₀, Subgroup.coe_mul, hc', hconj, h, hzc k, mul_inv_cancel_right]))
  have hoz : orderOf (w₀ * w₀) = 2 := orderOf_eq_prime (by rw [pow_two]; exact hz₀z) hz₀1
  have hinvC : ∀ d ∈ Subgroup.zpowers c₀, d * d = 1 -> d = 1 ∨ d = w₀ * w₀ := by
   intro d hd hdd
   have hmem := mem_zpowers_of_pow_orderOf_eq_one (Subgroup.mul_mem _ hw₀C hw₀C) hd
    (by rw [hoz, pow_two]; exact hdd)
   rw [mem_zpowers_iff_mem_range_orderOf, hoz] at hmem
   obtain ⟨i, hi, hdi⟩ := Finset.mem_image.mp hmem; have hdi' : (w₀ * w₀) ^ i = d := hdi
   have hi2 := Finset.mem_range.mp hi; interval_cases i
   ·exact Or.inl (hdi'.symm.trans (pow_zero _))
   ·exact Or.inr (hdi'.symm.trans (pow_one _))
  have ha'C : a' ∉ Subgroup.zpowers c₀ := fun h => (hinvC a' h ha'a').elim ha'1 ha'z
  rcases hcase with hall | ⟨hidx, hinv⟩
  ·exact absurd (hall a') ha'C
  have how₀ : orderOf w₀ = 4 := orderOf_eq_prime_pow (p := 2) (n := 1)
   (by rw [pow_one, pow_two]; exact hz₀1) (by
    change w₀ ^ (2 * 2) = 1
    rw [pow_mul, pow_two w₀, pow_two, hz₀z])
  have hkey : ∀ u ∈ Subgroup.zpowers c₀, a' * u = u * a' →
    (u * u = 1 ∨ u * u = w₀ * w₀) -> u = 1 ∨ u = w₀ * w₀ := by
   intro u hu hau huu
   have hu4 : u ^ orderOf w₀ = 1 := by
    rw [how₀]; change u ^ (2 * 2) = 1; rw [pow_mul, pow_two u, pow_two]; rcases huu with h | h
    ·rw [h, mul_one]
    ·rw [h, hz₀z]
   obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp
    (mem_zpowers_of_pow_orderOf_eq_one hw₀C hu hu4)
   have h1 : a' * w₀ ^ i * a'⁻¹ = (w₀ ^ i)⁻¹ := by rw [<- conj_zpow, hinv a' ha'C, inv_zpow]
   rw [hau, mul_inv_cancel_right] at h1; exact hinvC _ hu (mul_eq_one_iff_eq_inv.mpr h1)
  have hfin : c' = 1 ∨ c' = w₀ * w₀ ∨ c' = a' ∨ c' = a' * (w₀ * w₀) := by
   by_cases hc'C : c' ∈ Subgroup.zpowers c₀
   ·rcases hkey c' hc'C hcomm' hc'c' with h | h
    ·exact Or.inl h
    ·exact Or.inr (Or.inl h)
   ·have hprod : a' * c' ∈ Subgroup.zpowers c₀ :=
     (Subgroup.mul_mem_iff_of_index_two hidx).mpr
      ⟨fun h => absurd h ha'C, fun h => absurd h hc'C⟩
    have hsq' : a' * c' * (a' * c') = c' * c' := by
     rw [<- pow_two, (show Commute a' c' from hcomm').mul_pow, pow_two, ha'a', one_mul,
      pow_two]
    rcases hkey _ hprod (by
     rw [<- mul_assoc, ha'a', one_mul, hcomm', mul_assoc, ha'a', mul_one])
     (by rw [hsq']; exact hc'c') with h | h
    ·exact Or.inr (Or.inr (Or.inl ((eq_inv_of_mul_eq_one_right h).trans
      (inv_eq_of_mul_eq_one_left ha'a'))))
    ·exact Or.inr (Or.inr (Or.inr (by rw [<- h, <- mul_assoc, ha'a', one_mul])))
  rcases hfin with h | h | h | h
  ·exact Or.inl (conj_eq_one_iff.mp (hc'.symm.trans (congrArg Subtype.val h)))
  ·exact Or.inr (Or.inl (hcen k c (hc'.symm.trans ((congrArg Subtype.val h).trans hz₀))))
  ·have h1 : k * c * k⁻¹ = k * a * k⁻¹ := hc'.symm.trans ((congrArg Subtype.val h).trans ha')
   exact Or.inr (Or.inr (Or.inl (mul_left_cancel (mul_right_cancel h1))))
  ·have h1 : k * c * k⁻¹ = k * a * k⁻¹ * (w * w) :=
    hc'.symm.trans ((congrArg Subtype.val h).trans (congrArg₂ (· * ·) ha' hz₀))
   refine Or.inr (Or.inr (Or.inr ?_))
   calc c = k⁻¹ * (k * c * k⁻¹) * k := by group
    _ = a * (k⁻¹ * (w * w) * k) := by rw [h1]; group
    _ = a * (w * w) := by rw [hzc k⁻¹, inv_mul_cancel_right]
theorem eq_one_of_act_eq_of_cyclic_two_subgroups {P W : Type*} [Group P] [Finite P]
  [CommGroup W] (act : P →* MulAut W) (h5 : ∀ v : W, v ^ 5 = 1)
  (hdbl : ∀ v : W, ∃ g : P, act g v = v ^ 2) {w : P} (hw2 : ∀ v : W, act (w * w) v = v⁻¹)
  (hzc : ∀ g : P, g * (w * w) = w * w * g) (hzz : w * w * (w * w) = 1) {S₀ : Subgroup P}
  (hS₀ : IsPGroup 2 S₀) (hwS : w ∈ S₀)
  (hcyc : ∃ r : P, ∀ g ∈ S₀, g * w = w * g -> g ∈ Subgroup.zpowers r)
  (hSyl : ∀ Q : Subgroup P, IsPGroup 2 Q -> ∃ k : P, ∀ q ∈ Q, k * q * k⁻¹ ∈ S₀)
  (hD2 : ∀ (h : P) (v : W), Odd (orderOf h) -> act h v = v →
   ∃ ψ : P, act ψ v = v ∧ ψ * h * ψ⁻¹ = h⁻¹)
  {g : P} {v : W} (hv : v ≠ 1) (hgv : act g v = v) : g = 1 := by
 classical
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Nontrivial W := ⟨⟨v, 1, hv⟩⟩
 obtain ⟨hF12, hF34⟩ := two_element_facts act h5 hw2 hzc hzz hS₀ hwS hcyc hSyl
 have hneinv : ∀ u : W, u ≠ 1 -> u⁻¹ ≠ u := fun u hu h =>
  hu (eq_one_of_inv_eq_self_of_pow_five (h5 u) h)
 have hz1 : w * w ≠ 1 := fun h => hneinv v hv (by rw [<- hw2 v, h, act_one_apply])
 have hcz : ∀ y : P, y * (w * w) * (y * (w * w)) = y * y := fun y => by
  rw [mul_assoc, <- mul_assoc (w * w), <- hzc y, mul_assoc y, hzz, mul_one]
 have hA : ∀ σ : P, σ * σ = 1 -> σ ≠ 1 -> ∀ v' : W, v' ≠ 1 -> act σ v' ≠ v' := by
  intro σ hσσ hσ1 v' hv'1 hσv'; obtain ⟨ψ₀, hψ₀⟩ := hdbl v'
  obtain ⟨ψ, a, n, hψo, hψv, hψ2⟩ := exists_two_power_element_of_act_eq_sq act (h5 v') hψ₀
  have hψa : ψ ^ 2 ^ a = 1 := hψo ▸ pow_orderOf_eq_one ψ
  have hψψ : ψ * ψ = w * w := (hF12 ψ (isPGroup_zpowers_of_pow_eq_one hψa) v' hv'1).2
   (by rw [<- pow_two]; exact hψ2)
  have hu : act ψ⁻¹ v' = (v' ^ n)⁻¹ := act_inv_apply_eq (by
   rw [map_inv, <- hψv, <- act_mul_apply, <- pow_two, hψ2, inv_inv])
  set N : Subgroup P := Subgroup.normalizer ((Subgroup.comap act (MulAction.stabilizer (MulAut _) v')) : Set P) with hN
  have hψN : ψ ∈ N := mem_normalizer_of_conj_mem (fun k hk => by
   have hk' : act k v' = v' := hk; change act (ψ * k * ψ⁻¹) v' = v'
   rw [act_mul_apply, act_mul_apply, hu, map_inv, map_pow, hk', <- hu, <- act_mul_apply,
    mul_inv_cancel, act_one_apply])
  obtain ⟨Q, hQ⟩ := (isPGroup_zpowers_of_pow_eq_one (g := (⟨ψ, hψN⟩ : N)) (k := a)
   (Subtype.ext hψa)).exists_le_sylow
  have hψQ : (⟨ψ, hψN⟩ : N) ∈ Q := hQ (Subgroup.mem_zpowers _)
  have hQ2 : ∀ q : N, q ∈ Q -> IsPGroup 2 (Subgroup.zpowers (q : P)) := fun q hq => by
   obtain ⟨k, hk⟩ := Q.isPGroup' ⟨q, hq⟩
   exact isPGroup_zpowers_of_pow_eq_one (k := k)
    (congrArg (fun y : (Q : Subgroup N) => ((y : N) : P)) hk)
  by_cases hQK : ∃ s : N, s ∈ Q ∧ act (s : P) v' = v' ∧ s ≠ 1
  ·obtain ⟨s, hsQ, hsv, hs1⟩ := hQK
   have hs1' : (s : P) ≠ 1 := fun h => hs1 (Subtype.ext h)
   have hsz : (s : P) ≠ w * w := fun h => hneinv v' hv'1 (by
    rw [<- hw2 v', <- h]
    exact hsv)
   have hss : (s : P) * s = 1 :=
    (hF12 _ (hQ2 s hsQ) v' hv'1).1 (by rw [act_mul_apply, hsv, hsv])
   have hbv : act (ψ * s * ψ⁻¹) v' = v' := (Subgroup.mem_normalizer_iff.mp hψN s).mp hsv
   have hbb : ψ * s * ψ⁻¹ * (ψ * s * ψ⁻¹) = 1 := by
    calc ψ * s * ψ⁻¹ * (ψ * s * ψ⁻¹) = ψ * ((s : P) * s) * ψ⁻¹ := by group
     _ = 1 := by rw [hss, mul_one, mul_inv_cancel]
   have hsb : act ((s : P) * (ψ * s * ψ⁻¹)) v' = v' := by rw [act_mul_apply, hbv, hsv]
   have hprod : (s : P) * (ψ * s * ψ⁻¹) * (s * (ψ * s * ψ⁻¹)) = 1 :=
    (hF12 _ (hQ2 (s * (⟨ψ, hψN⟩ * s * (⟨ψ, hψN⟩ : N)⁻¹))
     (Q.mul_mem hsQ (Q.mul_mem (Q.mul_mem hψQ hsQ) (Q.inv_mem hψQ)))) v' hv'1).1
     (by
      change act ((s : P) * (ψ * s * ψ⁻¹) * (s * (ψ * s * ψ⁻¹))) v' = v'
      rw [act_mul_apply, hsb, hsb])
   have hcomm : (s : P) * (ψ * s * ψ⁻¹) = ψ * s * ψ⁻¹ * s := by
    have e1 := inv_eq_of_mul_eq_one_left hprod
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left hbb, inv_eq_of_mul_eq_one_left hss] at e1
    exact e1.symm
   rcases hF34 _ _ hcomm hss hs1' hsz (Or.inl hbb) with h | h | h | h
   ·exact hs1' (conj_eq_one_iff.mp h)
   ·exact hneinv v' hv'1 (by
     rw [<- hw2 v', <- h]
     exact hbv)
   ·have hψs : (s : P) * ψ = ψ * s := (mul_inv_eq_iff_eq_mul.mp h).symm
    rcases hF34 _ ψ hψs hss hs1' hsz (Or.inr hψψ) with h' | h' | h' | h'
    ·exact hz1 (hψψ.symm.trans (by rw [h', mul_one]))
    ·exact hz1 (hψψ.symm.trans (by rw [h', hzz]))
    ·exact hz1 (hψψ.symm.trans (by rw [h', hss]))
    ·exact hz1 (hψψ.symm.trans (by rw [h', hcz, hss]))
   ·exact hneinv v' hv'1 (by
     have h1 := hbv; rw [h, act_mul_apply, hw2, map_inv, hsv] at h1
     exact h1)
  ·refine hQK ?_
   obtain ⟨k, hk⟩ := exists_conj_mem_sylow Q (g := (⟨σ, Subgroup.le_normalizer hσv'⟩ : N))
    (isPGroup_zpowers_of_pow_eq_one (k := 1) (Subtype.ext (by
     rw [pow_one, pow_two]
     exact hσσ)))
   exact ⟨_, hk, (Subgroup.mem_normalizer_iff.mp k.2 σ).mp hσv',
    fun h => hσ1 (congrArg Subtype.val (conj_eq_one_iff.mp h))⟩
 have hodd : ∀ (h : P) (u : W), u ≠ 1 -> act h u = u -> Odd (orderOf h) := by
  intro h u hu hhu; by_contra hne; obtain ⟨n, hn⟩ := Nat.not_odd_iff_even.mp hne
  have hpos := orderOf_pos h
  have hσ : h ^ n * h ^ n = 1 := by rw [<- pow_add, <- hn, pow_orderOf_eq_one]
  exact hA _ hσ (pow_ne_one_of_lt_orderOf (by omega) (by omega)) u hu
   (((Subgroup.comap act (MulAction.stabilizer (MulAut _) u))).pow_mem hhu n)
 obtain ⟨ψ, hψv, hψg⟩ := hD2 g v (hodd g v hv hgv) hgv
 exact eq_one_of_odd_of_conj_eq_inv (hodd ψ v hv hψv) (hodd g v hv hgv) hψg
theorem card_eigen_mul_card_eigen {W : Type*} [CommGroup W] (h5 : ∀ v : W, v ^ 5 = 1)
  {e : MulAut W} (he : ∀ v : W, e (e v) = v⁻¹) :
  Nat.card ((e.toMonoidHom.eqLocus (powMonoidHom 2))) * Nat.card ((e.toMonoidHom.eqLocus (powMonoidHom 3))) = Nat.card W := by
 have hdisj : Disjoint ((e.toMonoidHom.eqLocus (powMonoidHom 2))) ((e.toMonoidHom.eqLocus (powMonoidHom 3))) := Subgroup.disjoint_def.mpr (fun {v} h2 h3 => by
  have h : v ^ 2 = v ^ 3 := (show e v = v ^ 2 from h2).symm.trans h3
  exact mul_left_cancel (a := v ^ 2) (by rw [mul_one, <- pow_succ]; exact h.symm))
 rw [<- Nat.card_prod]
 exact Nat.card_congr (Equiv.ofBijective (fun g : (e.toMonoidHom.eqLocus (powMonoidHom 2)) × (e.toMonoidHom.eqLocus (powMonoidHom 3)) => (g.1 * g.2 : W))
  ⟨Subgroup.mul_injective_of_disjoint hdisj, fun v => by
   obtain ⟨p, q, hp, hq, rfl⟩ := exists_two_three_decomposition h5 he v
   exact ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, rfl⟩⟩)
theorem card_dvd_card_sub_one_of_free {P W : Type*} [Group P] [Finite P] [CommGroup W] [Finite W]
  (act : P →* MulAut W) (hfree : ∀ (g : P) (v : W), v ≠ 1 -> act g v = v -> g = 1) :
  Nat.card P ∣ Nat.card W - 1 := by
 classical
 have : Fintype P := Fintype.ofFinite P; have : Fintype W := Fintype.ofFinite W
 let _ : MulAction P W := MulAction.compHom W act
 have key := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group P W
 have h1 : ∀ g : P, g ≠ 1 -> Fintype.card (MulAction.fixedBy W g) = 1 := fun g hg =>
  Fintype.card_eq_one_iff.mpr ⟨⟨1, map_one (act g)⟩, fun y =>
   Subtype.ext (by_contra fun hy => hg (hfree g y hy y.2))⟩
 have h2 : Fintype.card (MulAction.fixedBy W (1 : P)) = Fintype.card W :=
  Fintype.card_congr (Equiv.subtypeUnivEquiv (fun v => one_smul P v))
 rw [<- Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : P)), h2,
  Finset.sum_congr rfl (fun g hg => h1 g (Finset.ne_of_mem_erase hg)), Finset.sum_const,
  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul, mul_one] at key
 rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
 have hW : 0 < Fintype.card W := Fintype.card_pos; have hP : 0 < Fintype.card P := Fintype.card_pos
 have key' : Fintype.card W + (Fintype.card P - 1) =
   Fintype.card (MulAction.orbitRel.Quotient P W) * Fintype.card P := key
 have e : Fintype.card W - 1 + Fintype.card P =
   Fintype.card (MulAction.orbitRel.Quotient P W) * Fintype.card P := by
  omega
 exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr (e ▸ dvd_mul_left _ _)
theorem three_pow_dvd_of_dvd_twenty_five_pow_sub_one {k f : ℕ} (hf : 1 ≤ f)
  (h : 3 ^ (k + 1) ∣ 25 ^ f - 1) : 3 ^ k ∣ f := by
 have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 have h1 := padicValNat.pow_sub_pow (p := 3) (by decide) (show 1 < 25 by norm_num)
  (show 3 ∣ 25 - 1 by norm_num) (show ¬ 3 ∣ 25 by norm_num) (n := f) (by omega)
 rw [one_pow] at h1
 have a1 := (padicValNat_dvd_iff_le (p := 3) (a := 25 - 1) (n := 1) (by norm_num)).mp
  (by norm_num)
 have a2 := mt (padicValNat_dvd_iff_le (p := 3) (a := 25 - 1) (n := 2) (by norm_num)).mpr
  (by norm_num)
 have h25 : 1 < 25 ^ f := Nat.one_lt_pow (by omega) (by norm_num)
 have h2 := (padicValNat_dvd_iff_le (by omega)).mp h
 exact (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
theorem le_of_dvd_twenty_five_pow_sub_one {N f : ℕ} (hf : 1 ≤ f)
  (h23 : ∀ p : ℕ, p.Prime -> p ∣ N -> p = 2 ∨ p = 3) (hN : N ∣ 25 ^ f - 1) : N ≤ 24 * f := by
 have h25 : 1 < 25 ^ f := Nat.one_lt_pow (by omega) (by norm_num)
 have hN0 : N ≠ 0 := fun h => by
  rw [h, zero_dvd_iff] at hN; omega
 obtain ⟨α, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 2 (by norm_num)
 obtain ⟨β, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m)
  (fun h => hm (h ▸ dvd_zero 2)) 3 (by norm_num)
 have hm1 : m' = 1 := Nat.eq_one_iff_not_exists_prime_dvd.mpr (fun p hp hpm => by
  rcases h23 p hp (Dvd.dvd.mul_left (Dvd.dvd.mul_left hpm _) _) with rfl | rfl
  ·exact hm (Dvd.dvd.mul_left hpm _)
  ·exact hm' hpm)
 subst hm1
 rw [mul_one] at hN ⊢
 have hA : 2 ^ (α - 2) ∣ 2 * f := by
  by_cases hα : 3 ≤ α
  ·refine two_pow_dvd_of_two_pow_dvd_five_pow_sub_one hα (by omega) ?_
   rw [pow_mul]; exact (Dvd.intro _ rfl).trans hN
  ·rw [show α - 2 = 0 by omega, pow_zero]
   exact one_dvd _
 have hB : 3 ^ (β - 1) ∣ 2 * f := by
  rcases β with _ | β
  ·simp
  ·rw [Nat.add_sub_cancel]
   exact Dvd.dvd.mul_left (three_pow_dvd_of_dvd_twenty_five_pow_sub_one hf
    ((Dvd.intro_left _ rfl).trans hN)) 2
 have hle := Nat.le_of_dvd (by omega)
  ((Nat.Coprime.pow (α - 2) (β - 1) (by decide : Nat.Coprime 2 3)).mul_dvd_of_dvd_of_dvd hA hB)
 have h2 : 2 ^ α ≤ 4 * 2 ^ (α - 2) := by
  by_cases hα : 2 ≤ α
  ·rw [show (4 : ℕ) = 2 ^ 2 from rfl, <- pow_add, show 2 + (α - 2) = α by omega]
  ·have h : α = 0 ∨ α = 1 := by omega
   rcases h with rfl | rfl <;> norm_num
 have h3 : 3 ^ β ≤ 3 * 3 ^ (β - 1) := by
  rcases β with _ | β
  ·norm_num
  ·rw [Nat.add_sub_cancel, pow_succ']
 calc 2 ^ α * 3 ^ β ≤ 4 * 2 ^ (α - 2) * (3 * 3 ^ (β - 1)) := Nat.mul_le_mul h2 h3
  _ = 12 * (2 ^ (α - 2) * 3 ^ (β - 1)) := by ring
  _ ≤ 12 * (2 * f) := Nat.mul_le_mul_left _ hle
  _ = 24 * f := by ring
theorem twenty_four_mul_lt_five_pow {f : ℕ} (hf : 3 ≤ f) : 24 * f < 5 ^ f := by
 induction f, hf using Nat.le_induction with
 | base => norm_num
 | succ f hf ih =>
  rw [pow_succ]; omega
theorem false_of_card_eq_forty_eight {P : Type*} [Group P] [Fintype P] [DecidableEq P]
  (h48 : Fintype.card P = 48) {t : P} (htc : ∀ g : P, g * t = t * g) (htt : t * t = 1)
  (ht1 : t ≠ 1) (hinvo : ∀ σ : P, σ * σ = 1 -> σ = 1 ∨ σ = t)
  {Tf : Finset P} (hmemT : ∀ s : P, s ∈ Tf ↔ s * s = t) (hT : Tf.card = 26)
  (hD4 : ∀ p c : P, p ^ 3 = 1 -> p ≠ 1 -> c ^ 4 = t -> p * c = c * p -> False) : False := by
 classical
 have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 have hNat : Nat.card P = 48 := by rw [Nat.card_eq_fintype_card, h48]
 have hpow48 : ∀ g : P, g ^ 48 = 1 := fun g => by
  rw [<- h48]; exact pow_card_eq_one
 obtain ⟨p, hp⟩ := exists_prime_orderOf_dvd_card 3
  (show 3 ∣ Fintype.card P by rw [h48]; norm_num)
 have hp3 : p ^ 3 = 1 := hp ▸ pow_orderOf_eq_one p
 have hp1 : p ≠ 1 := fun h => by
  rw [h, orderOf_one] at hp; omega
 have hpp : p * p ≠ 1 := fun h => by
  rw [pow_succ, pow_two, h, one_mul] at hp3; exact hp1 hp3
 obtain ⟨A, hA⟩ : ∃ A : Finset P, ∀ s : P, s ∈ A ↔ s * s = t ∧ s * p = p * s :=
  ⟨Tf.filter (fun s => s * p = p * s), fun s => by rw [Finset.mem_filter, hmemT]⟩
 obtain ⟨Cf, hCf⟩ : ∃ Cf : Finset P, ∀ g : P, g ∈ Cf ↔ g * p = p * g :=
  ⟨Finset.univ.filter (fun g => g * p = p * g), fun g => by
   rw [Finset.mem_filter]
   exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩⟩
 have hexcl : ∀ g : P, g ^ 3 = 1 -> g * p = p * g -> g ∈ Subgroup.zpowers p := by
  intro g hg hgp
  have hZ : IsPGroup 3 (Subgroup.zpowers g ⊔ Subgroup.zpowers p : Subgroup P) :=
   (IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_of_pow_eq_one hg)).to_sup_of_normal_right'
    (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hp, pow_one]))
    (Subgroup.zpowers_le.mpr (mem_normalizer_zpowers_of_conj_mem (by
     rw [hgp, mul_inv_cancel_right]
     exact Subgroup.mem_zpowers p)))
  obtain ⟨k, hk⟩ := hZ.exists_card_eq
  have hdvd := Subgroup.card_subgroup_dvd_card (Subgroup.zpowers g ⊔ Subgroup.zpowers p)
  rw [hk, hNat] at hdvd
  have hk1 : k ≤ 1 := by
   by_contra h; have h9 : 3 ^ 2 ∣ 48 := (pow_dvd_pow 3 (by omega)).trans hdvd
   omega
  have heq : Subgroup.zpowers p = Subgroup.zpowers g ⊔ Subgroup.zpowers p :=
   Subgroup.eq_of_le_of_card_ge le_sup_right (by
    rw [hk, Nat.card_zpowers, hp]
    exact (Nat.pow_le_pow_right (by norm_num) hk1).trans (by norm_num))
  rw [heq]; exact Subgroup.mem_sup_left (Subgroup.mem_zpowers g)
 have hpowers : ∀ y : P, y ∈ Subgroup.zpowers p -> y ≠ 1 -> y = p ∨ y = p⁻¹ := by
  intro y hy hy1; rw [mem_zpowers_iff_mem_range_orderOf, hp] at hy
  obtain ⟨i, hi, hyi⟩ := Finset.mem_image.mp hy; have hyi' : p ^ i = y := hyi
  have hi3 := Finset.mem_range.mp hi; interval_cases i
  ·exact absurd (hyi'.symm.trans (pow_zero p)) hy1
  ·exact Or.inl (hyi'.symm.trans (pow_one p))
  ·exact Or.inr (hyi'.symm.trans (eq_inv_of_mul_eq_one_left (by rw [<- pow_succ]; exact hp3)))
 obtain ⟨j, hjp⟩ : ∃ j : P, j * p * j⁻¹ = p⁻¹ := by
  have hgu : ∀ g : P, g ^ 3 = 1 -> g ≠ 1 -> ∀ u : P, u = 1 ∨ u = t →
    ¬ (g * u * (g * u) = 1 ∨ g * u * (g * u) = t) := by
   intro g hg hg1 u hu
   have h1 : g * u * (g * u) = g * g := by
    rcases hu with h | h
    ·rw [h, mul_one]
    ·rw [h, mul_assoc, <- mul_assoc t, <- htc g, mul_assoc g, htt, mul_one]
   rw [h1]; rintro (h | h)
   ·rw [pow_succ, pow_two, h, one_mul] at hg
    exact hg1 hg
   ·have h4 : g ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, pow_two g, h, pow_two, htt]
    rw [pow_succ, hg, one_mul] at h4; exact hg1 h4
  have hpi3 : p⁻¹ ^ 3 = 1 := by rw [inv_pow, hp3, inv_one]
  have hpi1 : p⁻¹ ≠ 1 := fun h => hp1 (inv_eq_one.mp h)
  have hJmem : ∀ g : P, g ∈ insert 1 (insert t Tf) ↔ g = 1 ∨ g = t ∨ g * g = t := fun g => by
   rw [Finset.mem_insert, Finset.mem_insert, hmemT]
  have hJsq : ∀ g : P, (g = 1 ∨ g = t ∨ g * g = t) -> g * g = 1 ∨ g * g = t := by
   rintro g (h | h | h)
   ·exact Or.inl (by rw [h, mul_one])
   ·exact Or.inl (by rw [h, htt])
   ·exact Or.inr h
  have hJcard : (insert 1 (insert t Tf)).card = 28 := by
   rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hT]
   ·rw [hmemT, htt]
    exact fun h => ht1 h.symm
   ·rw [Finset.mem_insert, hmemT, mul_one]
    rintro (h | h)
    ·exact ht1 h.symm
    ·exact ht1 h.symm
  obtain ⟨a, ha⟩ : ((insert 1 (insert t Tf)).image (p * ·) ∩ insert 1 (insert t Tf)).Nonempty := by
   rw [<- Finset.card_pos]
   have h1 := Finset.card_union_add_card_inter ((insert 1 (insert t Tf)).image (p * ·))
    (insert 1 (insert t Tf))
   rw [Finset.card_image_of_injective _ (mul_right_injective p), hJcard] at h1
   have h2 := Finset.card_le_univ ((insert 1 (insert t Tf)).image (p * ·) ∪ insert 1 (insert t Tf))
   rw [h48] at h2; omega
  obtain ⟨haI, haJ⟩ := Finset.mem_inter.mp ha; obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.mp haI
  have haJ' := hJsq _ ((hJmem _).mp haJ); rcases (hJmem j).mp hjJ with h0 | h0 | hjj
  ·exact absurd haJ' (h0 ▸ hgu p hp3 hp1 1 (Or.inl rfl))
  ·exact absurd haJ' (h0 ▸ hgu p hp3 hp1 t (Or.inr rfl))
  ·rcases (hJmem (p * j)).mp haJ with h | h | h
   ·have h1 := hgu p⁻¹ hpi3 hpi1 1 (Or.inl rfl)
    rw [mul_one, <- eq_inv_of_mul_eq_one_right h] at h1; exact absurd (Or.inr hjj) h1
   ·have h1 := hgu p⁻¹ hpi3 hpi1 t (Or.inr rfl)
    rw [<- eq_inv_mul_of_mul_eq h] at h1; exact absurd (Or.inr hjj) h1
   ·refine ⟨j, ?_⟩
    have h1 : p * j * p = j := mul_right_cancel (b := j) (by rw [mul_assoc (p * j), h, hjj])
    rw [mul_inv_eq_iff_eq_mul]
    calc j * p = p⁻¹ * (p * j * p) := by group
     _ = p⁻¹ * j := by rw [h1]
 have hcls : ∀ u : P, u * p = p * u -> u ^ 16 = 1 -> u = 1 ∨ u = t ∨ u * u = t := by
  intro u hup hu; have hc : Commute p u := hup.symm
  rcases hinvo (u ^ 8) (by rw [<- pow_add]; exact hu) with h8 | h8
  ·rcases hinvo (u ^ 4) (by rw [<- pow_add]; exact h8) with h4 | h4
   ·rcases hinvo (u * u) (by
     rw [<- pow_two, <- pow_two, <- pow_mul]
     exact h4) with h2 | h2
    ·rcases hinvo u h2 with h | h
     ·exact Or.inl h
     ·exact Or.inr (Or.inl h)
    ·exact Or.inr (Or.inr h2)
   ·exact (hD4 p u hp3 hp1 h4 hc.eq).elim
  ·exact (hD4 p (u * u) hp3 hp1 (by
    rw [<- pow_two, <- pow_mul]
    exact h8) (hc.mul_right hc).eq).elim
 have hU : ∀ u : P, (u = 1 ∨ u = t ∨ (u * u = t ∧ u * p = p * u)) →
   u * p = p * u ∧ u ^ 16 = 1 := by
  rintro u (h | h | ⟨h, h'⟩)
  ·exact ⟨by rw [h, one_mul, mul_one], by rw [h, one_pow]⟩
  ·exact ⟨by rw [h, htc p], by rw [h, show 16 = 2 * 8 from rfl, pow_mul, pow_two, htt, one_pow]⟩
  ·exact ⟨h', by
    rw [show 16 = 2 * (2 * 4) from rfl, pow_mul, pow_two, h, pow_mul, pow_two, htt, one_pow]⟩
 have hp16 : ∀ i : ℕ, (p ^ i) ^ 16 = p ^ i := fun i => by
  rw [<- pow_mul, show i * 16 = 3 * (i * 5) + i by ring, pow_add, pow_mul, hp3, one_pow, one_mul]
 have hAmod : A.card % 3 = 2 := by
  have hconj : ∀ s : P, s * s = t -> p * s * p⁻¹ * (p * s * p⁻¹) = t := fun s hs => by
   calc p * s * p⁻¹ * (p * s * p⁻¹) = p * (s * s) * p⁻¹ := by group
    _ = t := by rw [hs, htc p, mul_inv_cancel_right]
  have key := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1)
   (f := (fun s : {s : P // s * s = t} => ⟨p * s * p⁻¹, hconj s s.2⟩)) (by
    funext s; apply Subtype.ext; change p * (p * (p * s * p⁻¹) * p⁻¹) * p⁻¹ = s
    calc p * (p * (p * (s : P) * p⁻¹) * p⁻¹) * p⁻¹ = p * p * p * s * (p * p * p)⁻¹ := by
          group
     _ = s := by rw [<- pow_two, <- pow_succ, hp3, one_mul, inv_one, mul_one])
  rw [Fintype.card_of_subtype Tf hmemT, hT] at key
  have hfix : Fintype.card (Function.fixedPoints fun s : {s : P // s * s = t} =>
    (⟨p * s * p⁻¹, hconj s s.2⟩ : {s : P // s * s = t})) = A.card := by
   rw [<- Fintype.card_coe]
   exact Fintype.card_congr
    {toFun := fun x => ⟨x.1.1, (hA _).mpr ⟨x.1.2,
      (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val x.2)).symm⟩⟩
     invFun := fun y => ⟨⟨y.1, ((hA _).mp y.2).1⟩, Subtype.ext (by
      change p * y.1 * p⁻¹ = y.1
      rw [<- ((hA _).mp y.2).2, mul_inv_cancel_right])⟩
     left_inv := fun x => rfl
     right_inv := fun y => rfl }
  rw [hfix] at key; unfold Nat.ModEq at key; omega
 have hCcard : Cf.card = 3 * (A.card + 2) := by
  have hUmem : ∀ u : P, u ∈ insert 1 (insert t A) ↔
    u = 1 ∨ u = t ∨ (u * u = t ∧ u * p = p * u) := fun u => by
   rw [Finset.mem_insert, Finset.mem_insert, hA]
  have hUc : (insert 1 (insert t A)).card = A.card + 2 := by
   rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
   ·rw [hA, htt]
    exact fun h => ht1 h.1.symm
   ·rw [Finset.mem_insert, hA, mul_one]
    rintro (h | h)
    ·exact ht1 h.symm
    ·exact ht1 h.1.symm
  have e : ∀ (i : ℕ) (u : P), u * p = p * u ∧ u ^ 16 = 1 -> (p ^ i * u) ^ 16 = p ^ i :=
   fun i u h => by
    rw [((show Commute u p from h.1).pow_right i).symm.mul_pow, h.2, mul_one, hp16]
  rw [<- hUc, <- Finset.card_range 3, <- Finset.card_product]; symm
  refine Finset.card_bij (fun x _ => p ^ x.1 * x.2) (fun x hx => ?_) (fun x hx y hy h => ?_)
   (fun g hg => ?_)
  ·exact (hCf _).mpr (((Commute.refl p).pow_left x.1).mul_left (show Commute x.2 p from
    (hU _ ((hUmem _).mp (Finset.mem_product.mp hx).2)).1)).eq
  ·obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
   obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
   have h16 : (p ^ x.1 * x.2) ^ 16 = (p ^ y.1 * y.2) ^ 16 := congrArg (· ^ 16) h
   rw [e _ _ (hU _ ((hUmem _).mp hx2)), e _ _ (hU _ ((hUmem _).mp hy2))] at h16
   have hi : x.1 = y.1 := (pow_eq_pow_iff_modEq.mp h16).eq_of_lt_of_lt
    (by rw [hp]; exact Finset.mem_range.mp hx1) (by rw [hp]; exact Finset.mem_range.mp hy1)
   exact Prod.ext hi (mul_left_cancel (a := p ^ x.1) (h.trans (by rw [hi])))
  ·have hgc : Commute g p := (hCf g).mp hg
   have h16 := hexcl (g ^ 16) (by rw [<- pow_mul]; exact hpow48 g) (hgc.pow_left 16).eq
   rw [mem_zpowers_iff_mem_range_orderOf, hp] at h16
   obtain ⟨i, hi, hgi⟩ := Finset.mem_image.mp h16; have hgi' : p ^ i = g ^ 16 := hgi
   refine ⟨(i, g ^ 33), Finset.mem_product.mpr ⟨hi, (hUmem _).mpr ?_⟩, ?_⟩
   ·rcases hcls (g ^ 33) (hgc.pow_left 33).eq (by
     rw [<- pow_mul, show 33 * 16 = 48 * 11 from rfl, pow_mul, hpow48, one_pow]) with h | h | h
    ·exact Or.inl h
    ·exact Or.inr (Or.inl h)
    ·exact Or.inr (Or.inr ⟨h, (hgc.pow_left 33).eq⟩)
   ·change p ^ i * g ^ 33 = g
    rw [hgi', <- pow_add, show 16 + 33 = 48 + 1 from rfl, pow_add, hpow48, one_mul, pow_one]
 have hjC : ∀ c : P, c * p = p * c -> ¬ (j * c * p = p * (j * c)) := by
  intro c hc h; rw [mul_assoc, hc, <- mul_assoc, <- mul_assoc] at h; have h1 := mul_right_cancel h
  rw [h1, mul_inv_cancel_right] at hjp; exact hpp (mul_eq_one_iff_eq_inv.mpr hjp)
 have hunion : (Cf ∪ Cf.image (j * ·)).card = 2 * Cf.card := by
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (mul_right_injective j),
   two_mul]
  refine Finset.disjoint_left.mpr (fun g hg hg' => ?_)
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hg'; exact hjC c ((hCf c).mp hc) ((hCf _).mp hg)
 have hC12 : Cf.card = 12 := by
  have h1 : Cf.card ∣ 48 := by
   have h0 : Nat.card (Subgroup.centralizer ({p} : Set P)) = Cf.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype Cf (fun g => by
     rw [hCf, Subgroup.mem_centralizer_singleton_iff])
   rw [<- hNat, <- h0]; exact Subgroup.card_subgroup_dvd_card _
  have h2 := Finset.card_le_univ (Cf ∪ Cf.image (j * ·)); rw [hunion, h48] at h2
  rw [hCcard] at h1 h2 ⊢
  obtain ⟨d, hd⟩ := h1; have h3 : A.card ≤ 6 := by omega
  interval_cases A.card <;> omega
 have hnorm : ∀ h : P, h * p * h⁻¹ = p ∨ h * p * h⁻¹ = p⁻¹ := by
  intro h; have hy3 : (h * p * h⁻¹) ^ 3 = 1 := by rw [conj_pow, hp3, mul_one, mul_inv_cancel]
  refine hpowers _ ?_ (fun h0 => hp1 (conj_eq_one_iff.mp h0))
  by_contra hmem
  have hhN : h ∉ Subgroup.normalizer (Subgroup.zpowers p : Set P) := fun h0 =>
   hmem ((Subgroup.mem_normalizer_iff.mp h0 p).mp (Subgroup.mem_zpowers p))
  have hidx : (Subgroup.normalizer (Subgroup.zpowers p : Set P)).index = 2 := by
   have h1 := (Subgroup.normalizer (Subgroup.zpowers p : Set P)).card_mul_index; rw [hNat] at h1
   have h24 : 24 ≤ Nat.card (Subgroup.normalizer (Subgroup.zpowers p : Set P)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.filter
     (· ∈ Subgroup.normalizer (Subgroup.zpowers p : Set P))) (fun g => by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)]
    refine le_trans (by rw [hunion, hC12]) (Finset.card_le_card (fun g hg => ?_))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_normalizer_zpowers_of_conj_mem ?_⟩
    rcases Finset.mem_union.mp hg with h0 | h0
    ·rw [(hCf g).mp h0, mul_inv_cancel_right]
     exact Subgroup.mem_zpowers p
    ·obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h0
     have h1 : j * c * p * (j * c)⁻¹ = p⁻¹ := by
      calc j * c * p * (j * c)⁻¹ = j * (c * p * c⁻¹) * j⁻¹ := by group
       _ = p⁻¹ := by rw [(hCf c).mp hc, mul_inv_cancel_right, hjp]
     rw [h1]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers p)
   have hne1 : (Subgroup.normalizer (Subgroup.zpowers p : Set P)).index ≠ 1 := fun h0 =>
    hhN (by rw [Subgroup.index_eq_one.mp h0]; exact Subgroup.mem_top h)
   by_contra hne2
   have h3 : 3 ≤ (Subgroup.normalizer (Subgroup.zpowers p : Set P)).index := by
    have hpos : (Subgroup.normalizer (Subgroup.zpowers p : Set P)).index ≠ 0 := fun h0 => by
     rw [h0, mul_zero] at h1; omega
    omega
   have h4 := Nat.mul_le_mul h24 h3; omega
  have hqN : h * p * h⁻¹ ∈ Subgroup.normalizer (Subgroup.zpowers p : Set P) := by
   have h1 := Subgroup.mul_mem _ (Subgroup.mul_self_mem_of_index_two hidx (h * p * h⁻¹))
    (Subgroup.mul_self_mem_of_index_two hidx (h * p * h⁻¹))
   have h2 : h * p * h⁻¹ * (h * p * h⁻¹) * (h * p * h⁻¹ * (h * p * h⁻¹)) = h * p * h⁻¹ := by
    rw [<- pow_two, <- pow_two, <- pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, hy3, one_mul]
   rwa [h2] at h1
  have hqp := (Subgroup.mem_normalizer_iff.mp hqN p).mp (Subgroup.mem_zpowers p)
  rw [mem_zpowers_iff_mem_range_orderOf, hp] at hqp
  obtain ⟨i, hi, hqi⟩ := Finset.mem_image.mp hqp
  have hqi' : h * p * h⁻¹ * p * (h * p * h⁻¹)⁻¹ = p ^ i := hqi.symm
  have h3 := conj_pow_eq_pow_pow hqi' 3; rw [hy3, one_mul, inv_one, mul_one] at h3
  have hmod := pow_eq_pow_iff_modEq.mp ((pow_one p).trans h3); rw [hp] at hmod
  have hi3 := Finset.mem_range.mp hi
  have hi1 : i = 1 := by
   interval_cases i
   ·exact absurd hmod (by decide)
   ·rfl
   ·exact absurd hmod (by decide)
  rw [hi1, pow_one] at hqi'; exact hmem (hexcl _ hy3 (mul_inv_eq_iff_eq_mul.mp hqi'))
 have hall : Finset.univ ⊆ Cf ∪ Cf.image (j * ·) := by
  intro g _; rcases hnorm g with h | h
  ·exact Finset.mem_union_left _ ((hCf g).mpr (mul_inv_eq_iff_eq_mul.mp h))
  ·refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j⁻¹ * g, (hCf _).mpr ?_,
    mul_inv_cancel_left j g⟩)
   have h1 : j⁻¹ * g * p * (j⁻¹ * g)⁻¹ = p := by
    calc j⁻¹ * g * p * (j⁻¹ * g)⁻¹ = j⁻¹ * (g * p * g⁻¹) * j := by group
     _ = j⁻¹ * (j * p * j⁻¹) * j := by rw [h, hjp]
     _ = p := by group
   exact mul_inv_eq_iff_eq_mul.mp h1
 have hfin := Finset.card_le_card hall; rw [Finset.card_univ, h48, hunion, hC12] at hfin; omega
theorem card_eq_twenty_five_of_free_of_doubling {P W : Type*} [Group P] [Finite P] [CommGroup W]
  [Finite W] [Nontrivial W] (act : P →* MulAut W) (h5 : ∀ v : W, v ^ 5 = 1)
  (h23 : ∀ p : ℕ, p.Prime -> p ∣ Nat.card P -> p = 2 ∨ p = 3)
  (hfree : ∀ (g : P) (v : W), v ≠ 1 -> act g v = v -> g = 1) {t : P}
  (hneg : ∀ v : W, act t v = v⁻¹) (hdbl : ∀ v : W, ∃ g : P, act g v = v ^ 2)
  (hD3 : ∀ s : P, s * s = t -> Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 2))) = Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 3))))
  (hD4 : ∀ p c : P, p ^ 3 = 1 -> p ≠ 1 -> c ^ 4 = t -> p * c = c * p →
   Nat.card (((act (c * c)).toMonoidHom.eqLocus (powMonoidHom 2))) ≠ 25) :
  Nat.card W = 25 ∧ ∀ v : W, v ≠ 1 -> ∃ s : P, s * s = t ∧ act s v = v ^ 2 := by
 classical
 have : Fintype P := Fintype.ofFinite P; have : Fintype W := Fintype.ofFinite W
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 obtain ⟨v₀, hv₀⟩ := exists_ne (1 : W)
 obtain ⟨htc, htt⟩ := central_of_act_eq_inv act (fun g hg => hfree g v₀ hv₀ (hg v₀)) hneg
 have hneinv : ∀ u : W, u ≠ 1 -> u⁻¹ ≠ u := fun u hu h =>
  hu (eq_one_of_inv_eq_self_of_pow_five (h5 u) h)
 have ht1 : t ≠ 1 := fun h => hneinv v₀ hv₀ (by rw [<- hneg v₀, h, act_one_apply])
 have hT : ∀ (g : P) (v : W), v ≠ 1 -> act g v = v ^ 2 -> g * g = t := by
  intro g v hv hg
  have h1 : g * g * t = 1 := hfree _ v hv (by
   rw [act_mul_apply, hneg, map_inv, <- pow_two, act_sq_eq_inv_of_act_eq_sq (h5 v) hg, inv_inv])
  calc g * g = g * g * t * t := by rw [mul_assoc, htt, mul_one]
   _ = t := by rw [h1, one_mul]
 have hdbl' : ∀ v : W, v ≠ 1 -> ∃ s : P, s * s = t ∧ act s v = v ^ 2 := fun v hv => by
  obtain ⟨g, hg⟩ := hdbl v; exact ⟨g, hT g v hv hg, hg⟩
 refine ⟨?_, hdbl'⟩
 have hinvo : ∀ σ : P, σ * σ = 1 -> σ = 1 ∨ σ = t := by
  intro σ hσ; by_cases h1 : σ = 1
  ·exact Or.inl h1
  ·have hfix : act σ (v₀ * act σ v₀) = v₀ * act σ v₀ := by
    rw [map_mul, <- act_mul_apply, hσ, act_one_apply, mul_comm]
   have h2 : v₀ * act σ v₀ = 1 := by_contra fun h => h1 (hfree σ _ h hfix)
   have h3 : σ * t = 1 := hfree _ v₀ hv₀ (by
    rw [act_mul_apply, hneg, map_inv]
    exact inv_eq_of_mul_eq_one_left h2)
   exact Or.inr (by
    calc σ = σ * t * t := by rw [mul_assoc, htt, mul_one]
     _ = t := by rw [h3, one_mul])
 have hsq : ∀ s : P, s * s = t →
   Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 2))) * Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 2))) = Nat.card W := by
  intro s hs; nth_rewrite 2 [hD3 s hs]
  exact card_eigen_mul_card_eigen h5 (fun v => by rw [<- act_mul_apply, hs, hneg])
 obtain ⟨s₀, hs₀, hs₀v⟩ := hdbl' v₀ hv₀
 obtain ⟨q, hq⟩ : ∃ q, q = Nat.card (((act s₀).toMonoidHom.eqLocus (powMonoidHom 2))) := ⟨_, rfl⟩
 have hqs : ∀ s : P, s * s = t -> Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 2))) = q := fun s hs =>
  hq ▸ Nat.mul_self_inj.mp ((hsq s hs).trans (hsq s₀ hs₀).symm)
 have hqq : q * q = Fintype.card W := by rw [hq, hsq s₀ hs₀, Nat.card_eq_fintype_card]
 have hq2 : 2 ≤ q := by
  rw [hq]
  have : Nontrivial (((act s₀).toMonoidHom.eqLocus (powMonoidHom 2))) :=
   ⟨⟨⟨v₀, hs₀v⟩, 1, fun h => hv₀ (congrArg Subtype.val h)⟩⟩
  exact Finite.one_lt_card
 obtain ⟨Tf, hTf⟩ : ∃ Tf : Finset P, ∀ s : P, s ∈ Tf ↔ s * s = t :=
  ⟨Finset.univ.filter (fun s => s * s = t), fun s => by
   rw [Finset.mem_filter]
   exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩⟩
 obtain ⟨F, hF⟩ : ∃ F : P -> Finset W, ∀ s v, v ∈ F s ↔ v ≠ 1 ∧ act s v = v ^ 2 :=
  ⟨fun s => (Finset.univ.filter (fun v => act s v = v ^ 2)).erase 1, fun s v => by
   rw [Finset.mem_erase, Finset.mem_filter]
   exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Finset.mem_univ _, h.2⟩⟩⟩
 have hFcard : ∀ s : P, s * s = t -> (F s).card + 1 = q := fun s hs => by
  rw [<- hqs s hs, Nat.card_eq_fintype_card, Fintype.card_of_subtype (insert 1 (F s)) (fun v => by
   rw [Finset.mem_insert, hF, mem_eigen]
   exact ⟨fun h => h.elim (fun h1 => by rw [h1, map_one, one_pow]) (fun h1 => h1.2),
    fun h => (em (v = 1)).imp id (fun h1 => ⟨h1, h⟩)⟩),
   Finset.card_insert_of_notMem (fun h => ((hF s 1).mp h).1 rfl)]
 have hcover : Finset.univ.erase (1 : W) = Tf.biUnion F := Finset.ext (fun v => by
  rw [Finset.mem_erase, Finset.mem_biUnion]; constructor
  ·rintro ⟨hv, -⟩
   obtain ⟨s, hs, hsv⟩ := hdbl' v hv; exact ⟨s, (hTf s).mpr hs, (hF s v).mpr ⟨hv, hsv⟩⟩
  ·rintro ⟨s, -, hsv⟩
   exact ⟨((hF s v).mp hsv).1, Finset.mem_univ _⟩)
 have hcount : Fintype.card W - 1 = Tf.card * (q - 1) := by
  rw [<- Finset.card_univ, <- Finset.card_erase_of_mem (Finset.mem_univ (1 : W)), hcover,
   Finset.card_biUnion (fun s _ s' _ hne => Finset.disjoint_left.mpr (fun v hv hv' => hne (by
    obtain ⟨hv1, hsv⟩ := (hF s v).mp hv; refine inv_mul_eq_one.mp (hfree _ v hv1 ?_)
    rw [act_mul_apply, ((hF s' v).mp hv').2, <- hsv]
    exact act_inv_apply_eq rfl))),
   Finset.sum_congr rfl (fun s hs => (by
    have h := hFcard s ((hTf s).mp hs)
    omega : (F s).card = q - 1)), Finset.sum_const, smul_eq_mul]
 have hTcard : Tf.card = q + 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have e : (r + 2) * (r + 2) = (r + 3) * (r + 1) + 1 := by ring
  rw [<- hqq, e, Nat.add_sub_cancel, show r + 2 - 1 = r + 1 from rfl] at hcount
  exact (Nat.eq_of_mul_eq_mul_right (by omega) hcount).symm
 have hPge : q + 3 ≤ Fintype.card P := by
  have h1 : (insert 1 (insert t Tf)).card = Tf.card + 2 := by
   rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
   ·rw [hTf, htt]
    exact fun h => ht1 h.symm
   ·rw [Finset.mem_insert, hTf, mul_one]
    rintro (h | h)
    ·exact ht1 h.symm
    ·exact ht1 h.symm
  have h2 := Finset.card_le_univ (insert 1 (insert t Tf)); omega
 obtain ⟨n, hn⟩ := (show IsPGroup 5 W from fun v => ⟨1, by rw [pow_one]; exact h5 v⟩).exists_card_eq
 rw [Nat.card_eq_fintype_card] at hn
 obtain ⟨f, -, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp
  (show q ∣ 5 ^ n from ⟨q, by rw [<- hn, hqq]⟩)
 have hf1 : 1 ≤ f := by
  by_contra h; rw [show f = 0 by omega, pow_zero] at hq2
  omega
 have hdvd : Fintype.card P ∣ 25 ^ f - 1 := by
  have h := card_dvd_card_sub_one_of_free act hfree
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, <- hqq, <- mul_pow] at h
 have hle := le_of_dvd_twenty_five_pow_sub_one hf1
  (fun p hp hpd => h23 p hp (by rwa [Nat.card_eq_fintype_card])) hdvd
 have hf2 : f ≤ 2 := by
  by_contra h; have h3 := twenty_four_mul_lt_five_pow (show 3 ≤ f by omega)
  omega
 interval_cases f
 ·rw [Nat.card_eq_fintype_card, <- hqq]
  norm_num
 ·exfalso
  have h13 : ¬ 13 ∣ Fintype.card P := fun h => by
   rcases h23 13 (by norm_num) (by rwa [Nat.card_eq_fintype_card]) with h | h <;> omega
  have h48 : Fintype.card P = 48 := by
   norm_num at hdvd hle hPge
   generalize Fintype.card P = N at hdvd hle hPge h13
   interval_cases N <;> omega
  exact false_of_card_eq_forty_eight h48 htc htt ht1 hinvo hTf
   (hTcard.trans (by norm_num)) (fun p c hp hp1 hc hpc => hD4 p c hp hp1 hc hpc
    ((hqs (c * c) (by
     rw [<- pow_two, <- pow_two, <- pow_mul]
     exact hc)).trans (by norm_num)))
def mm5 (m n : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 :=
 (m.1 * n.1 + m.2.1 * n.2.2.1, m.1 * n.2.1 + m.2.1 * n.2.2.2,
  m.2.2.1 * n.1 + m.2.2.2 * n.2.2.1, m.2.2.1 * n.2.1 + m.2.2.2 * n.2.2.2)
abbrev dbl5 (m : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) (i j : ZMod 5) : Prop :=
 m.1 * i + m.2.1 * j = 2 * i ∧ m.2.2.1 * i + m.2.2.2 * j = 2 * j
def tset5 : List (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
 [(2, 0, 0, 3), (3, 0, 0, 2), (0, 2, 2, 0), (0, 3, 3, 0), (0, 1, 4, 0), (0, 4, 1, 0)]
def qset5 : List (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
 (1, 0, 0, 1) :: (4, 0, 0, 4) :: tset5
def six5 (x y w : ZMod 5) : List (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
 [(2, 0, 0, 3), (3, 0, 0, 2), (x, y, w, -x), (-x, -y, -w, x), (x, -y, -w, -x), (-x, y, w, x)]
abbrev norm5 (m : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : Prop :=
 m ≠ (0, 0, 0, 0) ∧ (∃ X ∈ tset5, mm5 m (2, 0, 0, 3) = mm5 X m) ∧
  ∃ X ∈ tset5, mm5 m (0, 2, 2, 0) = mm5 X m
set_option maxRecDepth 100000 in
theorem mm5_antidiag : ∀ m : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5,
  mm5 m (2, 0, 0, 3) = mm5 (3, 0, 0, 2) m -> m.1 = 0 ∧ m.2.2.2 = 0 := by decide
set_option maxRecDepth 100000 in
theorem mm5_sq_eq_neg_one : ∀ m : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5, mm5 m m = (4, 0, 0, 4) →
  m = (2, 0, 0, 2) ∨ m = (3, 0, 0, 3) ∨
   (m.2.2.2 = -m.1 ∧ m.1 * m.1 + m.2.1 * m.2.2.1 = 4) := by decide
set_option maxRecDepth 100000 in
theorem mm5_inv : ∀ m : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5,
  (mm5 (3, 0, 0, 3) m = (1, 0, 0, 1) -> m = (2, 0, 0, 2)) ∧
  (mm5 (2, 0, 0, 3) m = (1, 0, 0, 1) -> m = (3, 0, 0, 2)) ∧
  mm5 (0, 0, 0, 0) m ≠ (1, 0, 0, 1) := by decide
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem mm5_trace_zero : ∀ x y w : ZMod 5,
  mm5 (x, y, w, -x) (4, 0, 0, 4) = (-x, -y, -w, x) ∧
  mm5 (mm5 (2, 0, 0, 3) (x, y, w, -x)) (3, 0, 0, 2) = (x, -y, -w, -x) ∧
  mm5 (mm5 (2, 0, 0, 3) (-x, -y, -w, x)) (3, 0, 0, 2) = (-x, y, w, x) ∧
  (x * x + y * w = 4 -> w = 0 -> dbl5 (x, y, w, -x) 1 0 ∨ dbl5 (-x, -y, -w, x) 1 0) ∧
  (x * x + y * w = 4 -> y = 0 -> dbl5 (x, y, w, -x) 0 1 ∨ dbl5 (-x, -y, -w, x) 0 1) ∧
  (x * x + y * w = 4 -> x = 0 -> (x, y, w, -x) ∈ tset5) ∧
  mm5 (0, y, w, 0) (0, y, w, 0) = (w * y, 0, 0, w * y) := by decide
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem exists_six5_dbl5 : ∀ x y w i j : ZMod 5, x * x + y * w = 4 -> x ≠ 0 -> y ≠ 0 -> w ≠ 0 →
  (i ≠ 0 ∨ j ≠ 0) -> ∃ X ∈ six5 x y w, dbl5 X i j := by decide
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem not_mm5_antidiag_six5 : ∀ x y w α β : ZMod 5, x * x + y * w = 4 -> x ≠ 0 -> y ≠ 0 →
  w ≠ 0 -> (α * β = 1 ∨ α * β = 4) →
  ¬ ∃ X ∈ six5 x y w, mm5 (0, β, α, 0) (x, y, w, -x) = mm5 X (0, β, α, 0) := by decide
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem norm5_cases : ∀ m : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5, norm5 m →
  m.1 * m.2.2.2 - m.2.1 * m.2.2.1 = 1 ∨
  (∃ q ∈ qset5, mm5 (mm5 m m) q = (2, 0, 0, 2) ∨ mm5 (mm5 m m) q = (3, 0, 0, 3) ∨
   mm5 m q = (2, 0, 0, 2) ∨ mm5 m q = (3, 0, 0, 3)) ∨
  mm5 (mm5 m m) m = (2, 0, 0, 2) ∨ mm5 (mm5 m m) m = (3, 0, 0, 3) := by decide
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem norm5_det_one : ∀ m : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5, norm5 m →
  m.1 * m.2.2.2 - m.2.1 * m.2.2.1 = 1 →
  (mm5 (mm5 m m) (mm5 m m) = (1, 0, 0, 1) ∨
   mm5 (mm5 (mm5 m m) (mm5 m m)) (mm5 m m) = (1, 0, 0, 1)) ∧
  (mm5 m m = (1, 0, 0, 1) -> m = (1, 0, 0, 1) ∨ m = (4, 0, 0, 4)) := by decide
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem qset5_facts : (∀ X ∈ qset5, ∀ Y ∈ qset5, mm5 X Y ∈ qset5) ∧
  (∀ X ∈ qset5, mm5 (mm5 X X) (mm5 X X) = (1, 0, 0, 1)) ∧
  (∀ X ∈ tset5, dbl5 X 1 1 -> X = (0, 2, 2, 0)) ∧ (∀ X ∈ tset5, dbl5 X 1 2 -> X = (0, 1, 4, 0)) ∧
  (∀ k : ZMod 5, k ≠ 0 -> k ≠ 2 -> k ≠ 3 -> k = 1 ∨ k = 4) ∧
  (dbl5 (2, 0, 0, 3) 1 0 ∧ dbl5 (3, 0, 0, 2) 0 1) ∧
  ((2, 0, 0, 3) ∈ tset5 ∧ (3, 0, 0, 2) ∈ tset5) ∧
  mm5 (2, 0, 0, 3) (2, 0, 0, 3) = (4, 0, 0, 4) ∧
  mm5 (0, 2, 2, 0) (4, 0, 0, 4) = (0, 3, 3, 0) ∧
  mm5 (0, 1, 4, 0) (4, 0, 0, 4) = (0, 4, 1, 0) ∧ (1 : ZMod 5) ≠ 0 := by decide
theorem card_eigen_eq_five {L W : Type*} [Group L] [CommGroup W] (act : L →* MulAut W)
  (h5 : ∀ v : W, v ^ 5 = 1) (h25 : Nat.card W = 25)
  (hsc : ∀ g : L, ¬ ∀ v : W, act g v = v ^ 2) {s : L} (hs : ∀ u : W, act (s * s) u = u⁻¹) :
  Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 2))) = 5 ∧ Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 3))) = 5 := by
 have hss : ∀ v : W, act s (act s v) = v⁻¹ := fun v => by rw [<- act_mul_apply, hs]
 have hprod := card_eigen_mul_card_eigen h5 hss; rw [h25] at hprod
 have h2 : Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 2))) ≠ 1 := fun h => hsc s⁻¹ (fun v => by
  obtain ⟨p, q, hp, hq, rfl⟩ := exists_two_three_decomposition h5 hss v
  have := (Nat.card_eq_one_iff_unique.mp h).1
  rw [show p = 1 from congrArg Subtype.val (Subsingleton.elim (⟨p, hp⟩ : ((act s).toMonoidHom.eqLocus (powMonoidHom 2))) 1),
   one_mul]
  exact act_inv_eq_sq_of_act_eq_cube (h5 q) hq)
 have h3 : Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 3))) ≠ 1 := fun h => hsc s (fun v => by
  obtain ⟨p, q, hp, hq, rfl⟩ := exists_two_three_decomposition h5 hss v
  have := (Nat.card_eq_one_iff_unique.mp h).1
  rw [show q = 1 from congrArg Subtype.val (Subsingleton.elim (⟨q, hq⟩ : ((act s).toMonoidHom.eqLocus (powMonoidHom 3))) 1),
   mul_one]
  exact hp)
 have hle := Nat.le_of_dvd (by norm_num) (Dvd.intro _ hprod)
 generalize Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 2))) = a at *
 generalize Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 3))) = c at *
 interval_cases a <;> omega
theorem eq_of_act_eq_sq_of_card_eq_twenty_five {L W : Type*} [Group L] [CommGroup W]
  (act : L →* MulAut W) (h5 : ∀ v : W, v ^ 5 = 1)
  (hfaith : ∀ g : L, (∀ v : W, act g v = v) -> g = 1) (h25 : Nat.card W = 25)
  (hsc : ∀ g : L, ¬ ∀ v : W, act g v = v ^ 2) (hord : ∀ g : L, g ^ 5 = 1 -> g = 1) {s s' : L}
  (hs : ∀ u : W, act (s * s) u = u⁻¹) (hs' : ∀ u : W, act (s' * s') u = u⁻¹) {v : W}
  (hv : v ≠ 1) (hsv : act s v = v ^ 2) (hs'v : act s' v = v ^ 2) : s = s' := by
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 have : Finite W := Nat.finite_of_card_ne_zero (by rw [h25]; norm_num)
 have hss : ∀ u : W, act s (act s u) = u⁻¹ := fun u => by rw [<- act_mul_apply, hs]
 have hss' : ∀ u : W, act s' (act s' u) = u⁻¹ := fun u => by rw [<- act_mul_apply, hs']
 have hline : ∀ r : L, (∀ u : W, act (r * r) u = u⁻¹) -> act r v = v ^ 2 -> ∀ u : W,
   act r u = u ^ 2 -> act s u = u ^ 2 ∧ act s' u = u ^ 2 := by
  intro r hr hrv u hu
  have heq := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
   (show v ∈ ((act r).toMonoidHom.eqLocus (powMonoidHom 2)) from hrv)) (by
    rw [(card_eigen_eq_five act h5 h25 hsc hr).1, Nat.card_zpowers,
     orderOf_eq_prime (h5 v) hv])
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr
   (heq ▸ (show u ∈ ((act r).toMonoidHom.eqLocus (powMonoidHom 2)) from hu)))
  exact ⟨by rw [map_pow, hsv, <- pow_mul, <- pow_mul, mul_comm],
   by rw [map_pow, hs'v, <- pow_mul, <- pow_mul, mul_comm]⟩
 have hfix : ∀ u : W, act s u = u ^ 2 ∧ act s' u = u ^ 2 -> act (s'⁻¹ * s) u = u := fun u hu => by
  rw [act_mul_apply, hu.1, map_pow, act_inv_eq_cube_of_act_eq_sq (h5 u) hu.2, <- pow_mul]
  exact pow_six_eq_self (h5 u)
 have h5fix : ∀ w : W, act ((s'⁻¹ * s) ^ 5) w = w := by
  intro w; obtain ⟨p, q, hp, hq, rfl⟩ := exists_two_three_decomposition h5 hss w
  obtain ⟨u₀, u₁, hu₀, hu₁, rfl⟩ := exists_two_three_decomposition h5 hss' q
  have hp' : act ((s'⁻¹ * s) ^ 5) p = p := ((Subgroup.comap act (MulAction.stabilizer (MulAut _) p))).pow_mem (hfix p (hline s hs hsv p hp)) 5
  have hu₀' := hfix u₀ (hline s' hs' hs'v u₀ hu₀)
  have hstep : act (s'⁻¹ * s) (u₀ * u₁) = u₀ * u₁ * u₀ ^ 3 := by
   rw [act_mul_apply, hq, map_pow, map_mul, act_inv_eq_cube_of_act_eq_sq (h5 u₀) hu₀,
    act_inv_eq_sq_of_act_eq_cube (h5 u₁) hu₁, mul_pow, <- pow_mul, <- pow_mul]
   calc u₀ ^ (3 * 3) * u₁ ^ (2 * 3) = u₀ ^ 4 * u₁ ^ 1 :=
      pow2_congr (h5 u₀) (h5 u₁) (by decide) (by decide)
    _ = u₀ * u₁ * u₀ ^ 3 := by rw [pow_one, mul_right_comm, <- pow_succ']
  have hn : ∀ n : ℕ, act ((s'⁻¹ * s) ^ n) (u₀ * u₁) = u₀ * u₁ * u₀ ^ (3 * n) := by
   intro n
   induction n with
   | zero => rw [pow_zero, act_one_apply, mul_zero, pow_zero, mul_one]
   | succ n ih =>
    rw [pow_succ', act_mul_apply, ih, map_mul, hstep, map_pow, hu₀', mul_assoc, <- pow_add,
     show 3 * (n + 1) = 3 + 3 * n by ring]
  rw [map_mul, hp', hn 5, show (3 * 5 : ℕ) = 5 * 3 from rfl, pow_mul, h5, one_pow, mul_one]
 exact (inv_mul_eq_one.mp (hord _ (hfaith _ h5fix))).symm
theorem exists_coordinates {L W : Type*} [Group L] [CommGroup W] (act : L →* MulAut W)
  (h5 : ∀ v : W, v ^ 5 = 1) (hfaith : ∀ g : L, (∀ v : W, act g v = v) -> g = 1)
  (h25 : Nat.card W = 25) (hsc : ∀ g : L, ¬ ∀ v : W, act g v = v ^ 2) {s₁ : L}
  (hs₁ : ∀ u : W, act (s₁ * s₁) u = u⁻¹) :
  ∃ (φ : L -> ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) (vec : ZMod 5 -> ZMod 5 -> W),
   (∀ g h : L, φ (g * h) = mm5 (φ g) (φ h)) ∧ Function.Injective φ ∧ φ 1 = (1, 0, 0, 1) ∧
   φ s₁ = (2, 0, 0, 3) ∧ (∀ w : W, ∃ i j : ZMod 5, w = vec i j) ∧
   (∀ i j i' j' : ZMod 5, vec i j = vec i' j' -> i = i' ∧ j = j') ∧ vec 0 0 = 1 ∧
   (∀ i j : ZMod 5, vec i j ^ 2 = vec (2 * i) (2 * j)) ∧
   ∀ (g : L) (i j : ZMod 5), act g (vec i j) =
    vec ((φ g).1 * i + (φ g).2.1 * j) ((φ g).2.2.1 * i + (φ g).2.2.2 * j) := by
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 have : Finite W := Nat.finite_of_card_ne_zero (by rw [h25]; norm_num)
 have hss : ∀ u : W, act s₁ (act s₁ u) = u⁻¹ := fun u => by rw [<- act_mul_apply, hs₁]
 obtain ⟨hc2, hc3⟩ := card_eigen_eq_five act h5 h25 hsc hs₁
 have hnt2 : Nontrivial (((act s₁).toMonoidHom.eqLocus (powMonoidHom 2))) :=
  Finite.one_lt_card_iff_nontrivial.mp (by rw [hc2]; norm_num)
 have hnt3 : Nontrivial (((act s₁).toMonoidHom.eqLocus (powMonoidHom 3))) :=
  Finite.one_lt_card_iff_nontrivial.mp (by rw [hc3]; norm_num)
 obtain ⟨⟨e, he⟩, he1⟩ := exists_ne (1 : ((act s₁).toMonoidHom.eqLocus (powMonoidHom 2)))
 obtain ⟨⟨e', he'⟩, he'1⟩ := exists_ne (1 : ((act s₁).toMonoidHom.eqLocus (powMonoidHom 3)))
 have hoe : orderOf e = 5 := orderOf_eq_prime (h5 e) (fun h => he1 (Subtype.ext h))
 have hoe' : orderOf e' = 5 := orderOf_eq_prime (h5 e') (fun h => he'1 (Subtype.ext h))
 have hze : Subgroup.zpowers e = ((act s₁).toMonoidHom.eqLocus (powMonoidHom 2)) := Subgroup.eq_of_le_of_card_ge
  (Subgroup.zpowers_le.mpr he) (by rw [hc2, Nat.card_zpowers, hoe])
 have hze' : Subgroup.zpowers e' = ((act s₁).toMonoidHom.eqLocus (powMonoidHom 3)) := Subgroup.eq_of_le_of_card_ge
  (Subgroup.zpowers_le.mpr he') (by rw [hc3, Nat.card_zpowers, hoe'])
 have hz1 : ∀ (x : W) (k l : ZMod 5), x ^ (k + l).val = x ^ k.val * x ^ l.val := fun x k l => by
  rw [<- pow_add]; exact pow_eq_pow_of_mod_five (h5 x) (by rw [ZMod.val_add, Nat.mod_mod])
 have hz2 : ∀ (x : W) (k l : ZMod 5), x ^ (k * l).val = (x ^ k.val) ^ l.val := fun x k l => by
  rw [<- pow_mul]; exact pow_eq_pow_of_mod_five (h5 x) (by rw [ZMod.val_mul, Nat.mod_mod])
 have hz3 : ∀ (x : W) (n : ℕ), x ^ (n : ZMod 5).val = x ^ n := fun x n =>
  pow_eq_pow_of_mod_five (h5 x) (by rw [ZMod.val_natCast, Nat.mod_mod])
 obtain ⟨vec, hvec⟩ : ∃ vec : ZMod 5 -> ZMod 5 -> W, ∀ i j, vec i j = e ^ i.val * e' ^ j.val :=
  ⟨fun i j => e ^ i.val * e' ^ j.val, fun i j => rfl⟩
 have hvmul : ∀ i j i' j' : ZMod 5, vec i j * vec i' j' = vec (i + i') (j + j') :=
  fun i j i' j' => by rw [hvec, hvec, hvec, hz1, hz1, mul_mul_mul_comm]
 have hvpow : ∀ i j k : ZMod 5, vec i j ^ k.val = vec (i * k) (j * k) := fun i j k => by
  rw [hvec, hvec, mul_pow, hz2, hz2]
 have hvinj : ∀ i j i' j' : ZMod 5, vec i j = vec i' j' -> i = i' ∧ j = j' := by
  intro i j i' j' h; rw [hvec, hvec] at h
  obtain ⟨h1, h2⟩ := eq_of_mul_eq_mul_of_disjoint (((act s₁).toMonoidHom.eqLocus (powMonoidHom 2))) (((act s₁).toMonoidHom.eqLocus (powMonoidHom 3)))
   (fun v h2 h3 => mul_left_cancel (a := v ^ 2) (by
    rw [mul_one, <- pow_succ]
    exact ((show act s₁ v = v ^ 2 from h2).symm.trans h3).symm))
   (Subgroup.pow_mem _ he _) (Subgroup.pow_mem _ he _) (Subgroup.pow_mem _ he' _)
   (Subgroup.pow_mem _ he' _) h
  have key : ∀ (y : W) (k l : ZMod 5), orderOf y = 5 -> y ^ k.val = y ^ l.val -> k = l := by
   intro y k l hy hkl; have hm := pow_eq_pow_iff_modEq.mp hkl; rw [hy] at hm
   exact ZMod.val_injective 5 (hm.eq_of_lt_of_lt (ZMod.val_lt k) (ZMod.val_lt l))
  exact ⟨key e i i' hoe h1, key e' j j' hoe' h2⟩
 have hvsurj : ∀ w : W, ∃ i j : ZMod 5, w = vec i j := by
  intro w; obtain ⟨p, q, hp, hq, rfl⟩ := exists_two_three_decomposition h5 hss w
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr
   (hze ▸ (show p ∈ ((act s₁).toMonoidHom.eqLocus (powMonoidHom 2)) from hp)))
  obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr
   (hze' ▸ (show q ∈ ((act s₁).toMonoidHom.eqLocus (powMonoidHom 3)) from hq)))
  exact ⟨n, m, by rw [hvec, hz3, hz3]⟩
 have hv00 : vec 0 0 = 1 := by
  rw [hvec, show (0 : ZMod 5).val = 0 from rfl, pow_zero, pow_zero, mul_one]
 have hvsq : ∀ i j : ZMod 5, vec i j ^ 2 = vec (2 * i) (2 * j) := fun i j => by
  have h := hvpow i j 2; rwa [show (2 : ZMod 5).val = 2 from rfl, mul_comm i, mul_comm j] at h
 have hex : ∀ g : L, ∃ m : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5,
   act g (vec 1 0) = vec m.1 m.2.2.1 ∧ act g (vec 0 1) = vec m.2.1 m.2.2.2 := fun g => by
  obtain ⟨a, c, h1⟩ := hvsurj (act g (vec 1 0)); obtain ⟨b, d, h2⟩ := hvsurj (act g (vec 0 1))
  exact ⟨(a, b, c, d), h1, h2⟩
 choose φ hφ using hex
 have hact : ∀ (g : L) (i j : ZMod 5), act g (vec i j) =
   vec ((φ g).1 * i + (φ g).2.1 * j) ((φ g).2.2.1 * i + (φ g).2.2.2 * j) := by
  intro g i j
  have h1 : vec i j = vec 1 0 ^ i.val * vec 0 1 ^ j.val := by
   rw [hvpow, hvpow, hvmul, one_mul, zero_mul, zero_mul, one_mul, add_zero, zero_add]
  rw [h1, map_mul, map_pow, map_pow, (hφ g).1, (hφ g).2, hvpow, hvpow, hvmul]
 have hvec10 : vec 1 0 = e := by
  rw [hvec, show (1 : ZMod 5).val = 1 from rfl, show (0 : ZMod 5).val = 0 from rfl, pow_one,
   pow_zero, mul_one]
 have hvec01 : vec 0 1 = e' := by
  rw [hvec, show (1 : ZMod 5).val = 1 from rfl, show (0 : ZMod 5).val = 0 from rfl, pow_one,
   pow_zero, one_mul]
 have hcol : ∀ (g : L) (a b c d : ZMod 5), act g (vec 1 0) = vec a c -> act g (vec 0 1) = vec b d →
   φ g = (a, b, c, d) := by
  intro g a b c d h1 h2; obtain ⟨e1, e3⟩ := hvinj _ _ _ _ ((hφ g).1.symm.trans h1)
  obtain ⟨e2, e4⟩ := hvinj _ _ _ _ ((hφ g).2.symm.trans h2)
  exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
 refine ⟨φ, vec, fun g h => ?_, fun g h hgh => ?_, ?_, ?_, hvsurj, hvinj, hv00, hvsq, hact⟩
 ·refine hcol _ _ _ _ _ ?_ ?_
  ·rw [act_mul_apply, (hφ h).1, hact]
  ·rw [act_mul_apply, (hφ h).2, hact]
 ·refine inv_mul_eq_one.mp (hfaith _ (fun w => ?_))
  obtain ⟨i, j, rfl⟩ := hvsurj w; rw [act_mul_apply, hact h, <- hgh, <- hact g]
  exact act_inv_apply_eq rfl
 ·exact hcol 1 1 0 0 1 (act_one_apply act _) (act_one_apply act _)
 ·refine hcol s₁ 2 0 0 3 ?_ ?_
  ·rw [hvec10, show act s₁ e = e ^ 2 from he, hvec, show (2 : ZMod 5).val = 2 from rfl,
    show (0 : ZMod 5).val = 0 from rfl, pow_zero, mul_one]
  ·rw [hvec01, show act s₁ e' = e' ^ 3 from he', hvec, show (3 : ZMod 5).val = 3 from rfl,
    show (0 : ZMod 5).val = 0 from rfl, pow_zero, one_mul]
theorem orderOf_ne_three_of_card_eq_twenty_five {L W : Type*} [Group L] [Finite L] [CommGroup W]
  (act : L →* MulAut W) (hfaith : ∀ g : L, (∀ v : W, act g v = v) -> g = 1)
  (h25 : Nat.card W = 25) (h5 : ∀ v : W, v ^ 5 = 1)
  (h23 : ∀ p : ℕ, p.Prime -> p ∣ Nat.card L -> p = 2 ∨ p = 3)
  (hsc : ∀ g : L, ¬ ∀ v : W, act g v = v ^ 2)
  (hdbl : ∀ v : W, ∃ s : L, (∀ u : W, act (s * s) u = u⁻¹) ∧ act s v = v ^ 2) {s₁ n : L}
  (hs₁ : ∀ u : W, act (s₁ * s₁) u = u⁻¹) (hn : n * s₁ * n⁻¹ = s₁⁻¹)
  (hinv : ∀ p : L, orderOf p = 3 -> ∃ g : L, g * p * g⁻¹ = p⁻¹) (p : L) : orderOf p ≠ 3 := by
 intro hp; have : Finite W := Nat.finite_of_card_ne_zero (by rw [h25]; norm_num)
 obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11⟩ := qset5_facts
 have hord : ∀ g : L, g ^ 5 = 1 -> g = 1 := fun g hg => by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  by_contra hne; have h1 := orderOf_dvd_natCard g; rw [orderOf_eq_prime hg hne] at h1
  rcases h23 5 (by norm_num) h1 with h | h <;> omega
 obtain ⟨φ, vec, hmul, hinj, hone, hφs₁, hsurj, hvinj, hv00, hvsq, hact⟩ :=
  exists_coordinates act h5 hfaith h25 hsc hs₁
 obtain ⟨hzc, hzz⟩ := central_of_act_eq_inv act hfaith hs₁
 have hφz : φ (s₁ * s₁) = (4, 0, 0, 4) := by rw [hmul, hφs₁, hq8]
 have hTact : ∀ s : L, s * s = s₁ * s₁ -> ∀ u : W, act (s * s) u = u⁻¹ := fun s hs u => by
  rw [hs, hs₁]
 have hsqz : ∀ s : L, (∀ u : W, act (s * s) u = u⁻¹) -> s * s = s₁ * s₁ := fun s hs =>
  inv_mul_eq_one.mp (hfaith _ (fun u => by
   rw [act_mul_apply, hs₁]
   exact act_inv_apply_eq (hs u)))
 have hdblc : ∀ (g : L) (i j : ZMod 5), act g (vec i j) = vec i j ^ 2 ↔ dbl5 (φ g) i j :=
  fun g i j => by
   rw [hact, hvsq]; exact ⟨fun h => hvinj _ _ _ _ h, fun h => by rw [h.1, h.2]⟩
 have hvne : ∀ i j : ZMod 5, (i ≠ 0 ∨ j ≠ 0) -> vec i j ≠ 1 := fun i j h h1 => by
  obtain ⟨e1, e2⟩ := hvinj i j 0 0 (h1.trans hv00.symm)
  exact h.elim (fun h => h e1) (fun h => h e2)
 have hL1 : ∀ s s' : L, s * s = s₁ * s₁ -> s' * s' = s₁ * s₁ -> ∀ i j : ZMod 5,
   (i ≠ 0 ∨ j ≠ 0) -> dbl5 (φ s) i j -> dbl5 (φ s') i j -> s = s' :=
  fun s s' hs hs' i j hij h h' => eq_of_act_eq_sq_of_card_eq_twenty_five act h5 hfaith h25 hsc
   hord (hTact s hs) (hTact s' hs') (hvne i j hij) ((hdblc s i j).mpr h) ((hdblc s' i j).mpr h')
 have hEx : ∀ r : L, r * r = s₁ * s₁ -> ∃ i j : ZMod 5, (i ≠ 0 ∨ j ≠ 0) ∧ dbl5 (φ r) i j := by
  intro r hr
  have hnt : Nontrivial (((act r).toMonoidHom.eqLocus (powMonoidHom 2))) := Finite.one_lt_card_iff_nontrivial.mp (by
   rw [(card_eigen_eq_five act h5 h25 hsc (hTact r hr)).1]
   norm_num)
  obtain ⟨⟨v, hv⟩, hv1⟩ := exists_ne (1 : ((act r).toMonoidHom.eqLocus (powMonoidHom 2)))
  obtain ⟨i, j, rfl⟩ := hsurj v; refine ⟨i, j, ?_, (hdblc r i j).mp hv⟩; by_contra h
  push Not at h
  exact hv1 (Subtype.ext ((congrArg₂ vec h.1 h.2).trans hv00))
 have hinvmul : ∀ g : L, mm5 (φ g) (φ g⁻¹) = (1, 0, 0, 1) := fun g => by
  rw [<- hmul, mul_inv_cancel, hone]
 have hno2 : ∀ g : L, φ g ≠ (2, 0, 0, 2) := fun g h => hsc g (fun v => by
  obtain ⟨i, j, rfl⟩ := hsurj v; rw [hact, hvsq, h]
  change vec (2 * i + 0 * j) (0 * i + 2 * j) = vec (2 * i) (2 * j)
  rw [zero_mul, zero_mul, add_zero, zero_add])
 have hno3 : ∀ g : L, φ g ≠ (3, 0, 0, 3) := fun g h =>
  hno2 g⁻¹ ((mm5_inv _).1 (by rw [<- h]; exact hinvmul g))
 have hno0 : ∀ g : L, φ g ≠ (0, 0, 0, 0) := fun g h =>
  (mm5_inv (φ g⁻¹)).2.2 (by rw [<- h]; exact hinvmul g)
 have hφs₁i : φ s₁⁻¹ = (3, 0, 0, 2) := (mm5_inv _).2.1 (by rw [<- hφs₁]; exact hinvmul s₁)
 have hconjz : ∀ g s : L, s * s = s₁ * s₁ -> g * s * g⁻¹ * (g * s * g⁻¹) = s₁ * s₁ :=
  fun g s hs => by
   calc g * s * g⁻¹ * (g * s * g⁻¹) = g * (s * s) * g⁻¹ := by group
    _ = s₁ * s₁ := by rw [hs, hzc g, mul_inv_cancel_right]
 have hsinv : ∀ s : L, s * s = s₁ * s₁ -> s⁻¹ = s * (s₁ * s₁) ∧ s⁻¹ * s⁻¹ = s₁ * s₁ :=
  fun s hs => ⟨inv_eq_of_mul_eq_one_right (by rw [<- mul_assoc, hs, hzz]), by
   rw [<- mul_inv_rev, hs]
   exact inv_eq_of_mul_eq_one_right hzz⟩
 obtain ⟨α, β, hφn, hαβ⟩ : ∃ α β : ZMod 5, φ n = (0, β, α, 0) ∧ (α * β = 1 ∨ α * β = 4) := by
  have h1 : mm5 (φ n) (2, 0, 0, 3) = mm5 (3, 0, 0, 2) (φ n) := by
   rw [<- hφs₁, <- hφs₁i, <- hmul, <- hmul, <- hn, inv_mul_cancel_right]
  obtain ⟨h2, h3⟩ := mm5_antidiag _ h1; obtain ⟨⟨a', β, α, d'⟩, hm⟩ : ∃ m, φ n = m := ⟨_, rfl⟩
  rw [hm] at h2 h3; change a' = 0 at h2; change d' = 0 at h3; subst h2 h3
  have hnn : φ (n * n) = (α * β, 0, 0, α * β) := by
   rw [hmul, hm]; exact (mm5_trace_zero 0 β α).2.2.2.2.2.2
  refine ⟨α, β, hm, hq5 _ (fun h => hno0 (n * n) ?_) (fun h => hno2 (n * n) ?_)
   (fun h => hno3 (n * n) ?_)⟩ <;> rw [hnn, h]
 have hTcls : ∀ s : L, s * s = s₁ * s₁ -> φ s ∈ tset5 := by
  intro s hs; obtain ⟨hsi, hsi2⟩ := hsinv s hs
  rcases mm5_sq_eq_neg_one (φ s) (by rw [<- hmul, hs, hφz]) with h | h | ⟨hd, hq⟩
  ·exact absurd h (hno2 s)
  ·exact absurd h (hno3 s)
  obtain ⟨⟨x, y, w, d⟩, hm⟩ : ∃ m, φ s = m := ⟨_, rfl⟩; rw [hm] at hd hq; change d = -x at hd
  change x * x + y * w = 4 at hq; subst hd
  obtain ⟨t1, t2, t3, t4, t5, t6, -⟩ := mm5_trace_zero x y w
  have hmi : φ s⁻¹ = (-x, -y, -w, x) := by rw [hsi, hmul, hm, hφz, t1]
  have hD : dbl5 (φ s₁) 1 0 ∧ dbl5 (φ s₁⁻¹) 0 1 := by
   rw [hφs₁, hφs₁i]; exact hq6
  by_cases hw : w = 0
  ·rcases t4 hq hw with h | h
   ·rw [<- hm] at h
    rw [hL1 s s₁ hs rfl 1 0 (Or.inl hq11) h hD.1, hφs₁]; exact hq7.1
   ·rw [<- hmi] at h
    rw [<- inv_inv s, hL1 s⁻¹ s₁ hsi2 rfl 1 0 (Or.inl hq11) h hD.1, hφs₁i]; exact hq7.2
  by_cases hy : y = 0
  ·rcases t5 hq hy with h | h
   ·rw [<- hm] at h
    rw [hL1 s s₁⁻¹ hs (hsinv s₁ rfl).2 0 1 (Or.inr hq11) h hD.2, hφs₁i]; exact hq7.2
   ·rw [<- hmi] at h
    rw [<- inv_inv s, hL1 s⁻¹ s₁⁻¹ hsi2 (hsinv s₁ rfl).2 0 1 (Or.inr hq11) h hD.2,
     inv_inv, hφs₁]
    exact hq7.1
  by_cases hx : x = 0
  ·rw [hm]
   exact t6 hq hx
  exfalso; obtain ⟨i, j, hij, hN⟩ := hEx (n * s * n⁻¹) (hconjz n s hs)
  obtain ⟨X, hX, hXd⟩ := exists_six5_dbl5 x y w i j hq hx hy hw hij
  obtain ⟨r, hr, rfl⟩ : ∃ r : L, r * r = s₁ * s₁ ∧ φ r = X := by
   have hX' := hX; simp only [six5, List.mem_cons, List.mem_nil_iff, or_false] at hX'
   rcases hX' with h | h | h | h | h | h
   ·exact ⟨s₁, rfl, hφs₁.trans h.symm⟩
   ·exact ⟨s₁⁻¹, (hsinv s₁ rfl).2, hφs₁i.trans h.symm⟩
   ·exact ⟨s, hs, hm.trans h.symm⟩
   ·exact ⟨s⁻¹, hsi2, hmi.trans h.symm⟩
   ·exact ⟨s₁ * s * s₁⁻¹, hconjz s₁ s hs, by rw [hmul, hmul, hφs₁, hφs₁i, hm, t2, h]⟩
   ·exact ⟨s₁ * s⁻¹ * s₁⁻¹, hconjz s₁ s⁻¹ hsi2, by rw [hmul, hmul, hφs₁, hφs₁i, hmi, t3, h]⟩
  have hNr := hL1 _ r (hconjz n s hs) hr i j hij hN hXd
  refine not_mm5_antidiag_six5 x y w α β hq hx hy hw hαβ ⟨φ r, hX, ?_⟩
  rw [<- hφn, <- hm, <- hmul, <- hmul, <- hNr, inv_mul_cancel_right]
 obtain ⟨sA, hsA, hφsA⟩ : ∃ r : L, r * r = s₁ * s₁ ∧ φ r = (0, 2, 2, 0) := by
  obtain ⟨r, hr, hrv⟩ := hdbl (vec 1 1)
  exact ⟨r, hsqz r hr, hq3 _ (hTcls r (hsqz r hr)) ((hdblc r 1 1).mp hrv)⟩
 obtain ⟨sB, hsB, hφsB⟩ : ∃ r : L, r * r = s₁ * s₁ ∧ φ r = (0, 1, 4, 0) := by
  obtain ⟨r, hr, hrv⟩ := hdbl (vec 1 2)
  exact ⟨r, hsqz r hr, hq4 _ (hTcls r (hsqz r hr)) ((hdblc r 1 2).mp hrv)⟩
 have hQ : ∀ q ∈ qset5, ∃ r : L, φ r = q := by
  intro q hq; simp only [qset5, tset5, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h
  ·exact ⟨1, hone.trans h.symm⟩
  ·exact ⟨s₁ * s₁, hφz.trans h.symm⟩
  ·exact ⟨s₁, hφs₁.trans h.symm⟩
  ·exact ⟨s₁⁻¹, hφs₁i.trans h.symm⟩
  ·exact ⟨sA, hφsA.trans h.symm⟩
  ·exact ⟨sA * (s₁ * s₁), by rw [hmul, hφsA, hφz, h, hq9]⟩
  ·exact ⟨sB, hφsB.trans h.symm⟩
  ·exact ⟨sB * (s₁ * s₁), by rw [hmul, hφsB, hφz, h, hq10]⟩
 have hnorm : ∀ g : L, norm5 (φ g) := fun g =>
  ⟨hno0 g, ⟨φ (g * s₁ * g⁻¹), hTcls _ (hconjz g s₁ rfl), by
   rw [<- hφs₁, <- hmul, <- hmul, inv_mul_cancel_right]⟩,
   ⟨φ (g * sA * g⁻¹), hTcls _ (hconjz g sA hsA), by
    rw [<- hφsA, <- hmul, <- hmul, inv_mul_cancel_right]⟩⟩
 have hdet : ∀ g : L, (φ g).1 * (φ g).2.2.2 - (φ g).2.1 * (φ g).2.2.1 = 1 := by
  intro g; rcases norm5_cases (φ g) (hnorm g) with h | ⟨q, hq, h⟩ | h
  ·exact h
  ·obtain ⟨r, rfl⟩ := hQ q hq
   rw [<- hmul, <- hmul, <- hmul] at h; rcases h with h | h | h | h
   ·exact absurd h (hno2 _)
   ·exact absurd h (hno3 _)
   ·exact absurd h (hno2 _)
   ·exact absurd h (hno3 _)
  ·rw [<- hmul, <- hmul] at h
   rcases h with h | h
   ·exact absurd h (hno2 _)
   ·exact absurd h (hno3 _)
 have hpow : ∀ g : L, g ^ 4 = 1 ∨ g ^ 6 = 1 := by
  intro g; rcases (norm5_det_one (φ g) (hnorm g) (hdet g)).1 with h | h
  ·exact Or.inl (hinj (by
    rw [hone, <- h, <- hmul, <- hmul, show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]))
  ·exact Or.inr (hinj (by
    rw [hone, <- h, <- hmul, <- hmul, <- hmul, show (6 : ℕ) = 2 + 2 + 2 from rfl, pow_add,
     pow_add, pow_two]))
 have hinvo : ∀ g : L, g * g = 1 -> g = 1 ∨ g = s₁ * s₁ := fun g hg => by
  rcases (norm5_det_one (φ g) (hnorm g) (hdet g)).2 (by rw [<- hmul, hg, hone]) with h | h
  ·exact Or.inl (hinj (h.trans hone.symm))
  ·exact Or.inr (hinj (h.trans hφz.symm))
 have hp3 : p ^ 3 = 1 := hp ▸ pow_orderOf_eq_one p
 have hp1 : p ≠ 1 := fun h => by
  rw [h, orderOf_one] at hp; omega
 have hpp : p * p ≠ p := fun h => hp1 (mul_left_cancel (a := p) (by rw [mul_one]; exact h))
 obtain ⟨g, hg⟩ := hinv p hp
 have hg' : g * p * g⁻¹ = p ^ 2 :=
  hg.trans (inv_eq_of_mul_eq_one_left (by rw [<- pow_succ]; exact hp3))
 have hcen : ∀ c : L, (c = 1 ∨ c = s₁ * s₁) -> c * p * c⁻¹ = p := by
  rintro c (h | h)
  ·rw [h, one_mul, inv_one, mul_one]
  ·rw [h, <- hzc p, mul_inv_cancel_right]
 rcases hpow g with h4 | h6
 ·rcases hinvo (g * g) (by rw [<- pow_two, <- pow_two, <- pow_mul]; exact h4) with h2 | h2
  ·exact hpp ((hcen g (hinvo g h2)).symm.trans (hg'.trans (pow_two p))).symm
  ·have hgp : g * p * (g * p) = s₁ * s₁ := by
    have h1 : p * g * p = g := by
     rw [mul_assoc, mul_inv_eq_iff_eq_mul.mp hg, mul_inv_cancel_left]
    rw [mul_assoc, <- mul_assoc p, h1, h2]
   have hφp : φ p ∈ qset5 := by
    have e : p = g⁻¹ * (g * p) := by rw [inv_mul_cancel_left]
    rw [e, hmul]
    exact hq1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
     (hTcls _ (hsinv g h2).2))) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
     (hTcls _ hgp)))
   have h4' := hq2 _ hφp; rw [<- hmul, <- hmul, <- hone] at h4'
   have hp4 : p * p * (p * p) = 1 := hinj h4'
   rw [<- pow_two, <- pow_two, <- pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, hp3,
    one_mul] at hp4
   exact hp1 hp4
 ·have h8 := (hcen (g ^ 3) (hinvo (g ^ 3) (by rw [<- pow_add]; exact h6))).symm.trans
   (conj_pow_eq_pow_pow hg' 3)
  rw [show 2 ^ 3 = 3 * 2 + 2 from rfl, pow_add, pow_mul, hp3, one_pow, one_mul, pow_two] at h8
  exact hpp h8.symm
theorem exists_involution_conj_mul_pow_four {H : Type*} [Group H] {x : H} (hx : orderOf x = 8)
  (hC : Subgroup.centralizer ({x} : Set H) = Subgroup.zpowers x) (h3 : IsConj x (x ^ 3))
  {b : H} (hb : b ^ 2 = 1) (hbx : b * x * b⁻¹ = x ^ 5) :
  ∃ e : H, e ^ 2 = 1 ∧ e * b * e⁻¹ = b * x ^ 4 ∧
   (e * x * e⁻¹ = x ^ 3 ∨ e * x * e⁻¹ = x⁻¹) := by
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
 have h8 : x ^ 4 * x ^ 4 = 1 := by
  rw [<- pow_add]; exact hx8
 have hbx4 : x ^ 4 * b = b * x ^ 4 := by
  have h : (b * x * b⁻¹) ^ 4 = b * x ^ 4 * b⁻¹ := conj_pow
  rw [hbx, <- pow_mul, hmodeq (show 5 * 4 ≡ 4 [MOD 8] by decide)] at h
  exact (mul_inv_eq_iff_eq_mul.mp h.symm).symm
 obtain ⟨g, hg⟩ := isConj_iff.mp h3
 have hg4 : ∀ m : H, m * x * m⁻¹ = x ^ 3 -> m * x ^ 4 * m⁻¹ = x ^ 4 := fun m hm => by
  rw [<- conj_pow, hm, <- pow_mul]; exact hmodeq (by decide)
 obtain ⟨m, hmb, hm⟩ : ∃ m : H, m * b = b * m ∧ m * x * m⁻¹ = x ^ 3 := by
  obtain ⟨b₀, -, -, -, -, huniq⟩ :=
   exists_involution_conj_pow_five hx hC (isConj_iff.mpr ⟨b, hbx⟩)
  have h1 : g * x ^ 3 * g⁻¹ = x := by
   rw [<- conj_pow, hg, <- pow_mul]
   exact (hmodeq (show 3 * 3 ≡ 1 [MOD 8] by decide)).trans (pow_one x)
  have h2 : g⁻¹ * x * g = x ^ 3 := by
   calc g⁻¹ * x * g = g⁻¹ * (g * x ^ 3 * g⁻¹) * g := by rw [h1]
    _ = x ^ 3 := by group
  have hgbx : g * b * g⁻¹ * x * (g * b * g⁻¹)⁻¹ = x ^ 5 := by
   calc g * b * g⁻¹ * x * (g * b * g⁻¹)⁻¹ = g * (b * (g⁻¹ * x * g) * b⁻¹) * g⁻¹ := by group
    _ = g * (b * x * b⁻¹) ^ 3 * g⁻¹ := by rw [h2, conj_pow]
    _ = (g * x * g⁻¹) ^ 15 := by rw [hbx, <- pow_mul, conj_pow]
    _ = x ^ 5 := by
     rw [hg, <- pow_mul]; exact hmodeq (by decide)
  have hgb : g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * x ^ 4 := by
   rcases huniq _ (by rw [conj_pow, hb, mul_one, mul_inv_cancel]) hgbx with h | h <;>
    rcases huniq b hb hbx with h' | h'
   ·exact Or.inl (h.trans h'.symm)
   ·exact Or.inr (by rw [h, h', mul_assoc, h8, mul_one])
   ·exact Or.inr (by rw [h, h'])
   ·exact Or.inl (h.trans h'.symm)
  rcases hgb with hgb | hgb
  ·exact ⟨g, mul_inv_eq_iff_eq_mul.mp hgb, hg⟩
  ·refine ⟨g * x, ?_, by rw [<- hg]; group⟩
   calc g * x * b = g * (x * b * x⁻¹) * x := by group
    _ = g * b * g⁻¹ * (g * x ^ 4 * g⁻¹) * (g * x) := by
     rw [hxb]; group
    _ = b * (g * x) := by rw [hgb, hg4 g hg, mul_assoc b, h8, mul_one]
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
 have hmconj : m * (b * x ^ 4) * m⁻¹ = b * x ^ 4 := by
  calc m * (b * x ^ 4) * m⁻¹ = m * b * m⁻¹ * (m * x ^ 4 * m⁻¹) := by group
   _ = b * x ^ 4 := by rw [hmb, mul_inv_cancel_right, hg4 m hm]
 rcases hmm with hmm | hmm
 ·
  refine ⟨m * b * x, ?_, ?_, Or.inr ?_⟩
  ·have hb3 : b * x ^ 3 * b = x ^ 7 := by
    have h : (b * x * b⁻¹) ^ 3 = b * x ^ 3 * b⁻¹ := conj_pow
    rw [hbx, <- pow_mul, hbinv, hmodeq (show 5 * 3 ≡ 7 [MOD 8] by decide)] at h
    exact h.symm
   calc (m * b * x) ^ 2 = m * b * (x * m) * b * x := by
         rw [pow_two]; simp only [mul_assoc]
    _ = m * (b * m) * x ^ 3 * b * x := by rw [hxm]; simp only [mul_assoc]
    _ = (m * m) * (b * x ^ 3 * b) * x := by rw [<- hmb]; simp only [mul_assoc]
    _ = 1 := by rw [hmm, one_mul, hb3, <- pow_succ]; exact hx8
  ·have hy : b * (x * b * x⁻¹) * b⁻¹ = b * x ^ 4 := by
    rw [hxb, <- mul_assoc, hbb, one_mul, hbinv, hbx4]
   calc m * b * x * b * (m * b * x)⁻¹ = m * (b * (x * b * x⁻¹) * b⁻¹) * m⁻¹ := by group
    _ = b * x ^ 4 := by rw [hy, hmconj]
  ·calc m * b * x * x * (m * b * x)⁻¹ = m * (b * x * b⁻¹) * m⁻¹ := by group
    _ = (m * x * m⁻¹) ^ 5 := by rw [hbx, conj_pow]
    _ = x⁻¹ := by
     rw [hm, <- pow_mul, hmodeq (show 3 * 5 ≡ 7 [MOD 8] by decide)]
     exact eq_inv_of_mul_eq_one_left (by rw [<- pow_succ]; exact hx8)
 ·
  refine ⟨m * x, ?_, ?_, Or.inl ?_⟩
  ·calc (m * x) ^ 2 = m * (x * m) * x := by
         rw [pow_two]; simp only [mul_assoc]
    _ = (m * m) * (x ^ 3 * x) := by rw [hxm]; simp only [mul_assoc]
    _ = 1 := by rw [hmm, <- pow_succ, <- pow_add]; exact hx8
  ·calc m * x * b * (m * x)⁻¹ = m * (x * b * x⁻¹) * m⁻¹ := by group
    _ = b * x ^ 4 := by rw [hxb, hmconj]
  ·rw [<- hm]
   group
theorem inv_eq_pow_iff {V : Type*} [CommGroup V] {u v : V} (h5 : v ^ 5 = 1) {i j : ℕ}
  (hij : i + j = 5) : u⁻¹ = v ^ i ↔ u = v ^ j := by
 have h : (v ^ i)⁻¹ = v ^ j := inv_eq_of_mul_eq_one_right (by rw [<- pow_add, hij, h5])
 exact ⟨fun e => by rw [<- h, <- e, inv_inv], fun e => by rw [e, <- h, inv_inv]⟩
theorem card_inf_fixed_mul_card_inf_inverted {H V : Type*} [Group H] [CommGroup V]
  (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1) {f : H} (hf : f * f = 1) (U : Subgroup V)
  (hU : ∀ v ∈ U, act f v ∈ U) :
  Nat.card (U ⊓ ((act f).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) * Nat.card (U ⊓ invertedOf act f : Subgroup V) =
   Nat.card U := by
 rw [<- Nat.card_prod]
 refine Nat.card_congr (Equiv.ofBijective
  (fun g : (U ⊓ ((act f).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) × (U ⊓ invertedOf act f : Subgroup V) =>
   (⟨g.1 * g.2, U.mul_mem (Subgroup.mem_inf.mp g.1.2).1 (Subgroup.mem_inf.mp g.2.2).1⟩ : U))
  ⟨fun g g' h => ?_, fun v => ?_⟩)
 ·obtain ⟨h1, h2⟩ := eq_of_fixed_mul_inverted act h5 (Subgroup.mem_inf.mp g.1.2).2
   (Subgroup.mem_inf.mp g'.1.2).2 (Subgroup.mem_inf.mp g.2.2).2 (Subgroup.mem_inf.mp g'.2.2).2
   (congrArg Subtype.val h)
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
 ·have aff : act f (act f (v : V)) = v := by rw [<- act_mul_apply, hf, act_one_apply]
  have hfv := hU v v.2
  refine ⟨⟨⟨((v : V) * act f v) ^ 3, Subgroup.mem_inf.mpr
   ⟨U.pow_mem (U.mul_mem v.2 hfv) 3, ?_⟩⟩, ⟨((v : V) * (act f v)⁻¹) ^ 3, Subgroup.mem_inf.mpr
   ⟨U.pow_mem (U.mul_mem v.2 (U.inv_mem hfv)) 3, ?_⟩⟩⟩, Subtype.ext ?_⟩
  ·change act f (((v : V) * act f v) ^ 3) = ((v : V) * act f v) ^ 3
   rw [map_pow, map_mul, aff, mul_comm]
  ·change act f (((v : V) * (act f v)⁻¹) ^ 3) = (((v : V) * (act f v)⁻¹) ^ 3)⁻¹
   rw [map_pow, map_mul, map_inv, aff, <- inv_pow, mul_inv_rev, inv_inv]
  ·change ((v : V) * act f v) ^ 3 * ((v : V) * (act f v)⁻¹) ^ 3 = v
   rw [<- mul_pow, mul_mul_mul_comm, mul_inv_cancel, mul_one, <- pow_two, <- pow_mul]
   exact pow_six_eq_self (h5 v)
theorem card_inf_fixed_eq_of_twist {H V : Type*} [Group H] [CommGroup V] [Finite V]
  (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1) {f : H} (hf : f * f = 1)
  {A B A' B' : Subgroup V} (hA : ∀ v ∈ A, act f v ∈ A) (hB : ∀ v ∈ B, act f v ∈ B)
  (hA' : ∀ v ∈ A', act f v ∈ A') (hB' : ∀ v ∈ B', act f v ∈ B')
  (hAB : Nat.card A = Nat.card B) (hAB' : Nat.card A' = Nat.card B')
  (h1 : ∀ v : V, act f v = v -> (v ∈ A' ↔ v ∈ A)) (h2 : ∀ v : V, act f v = v -> (v ∈ B' ↔ v ∈ B))
  (h3 : ∀ v : V, act f v = v⁻¹ -> (v ∈ A' ↔ v ∈ B))
  (h4 : ∀ v : V, act f v = v⁻¹ -> (v ∈ B' ↔ v ∈ A)) :
  Nat.card (A ⊓ ((act f).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) = Nat.card (B ⊓ ((act f).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) := by
 have eA := card_inf_fixed_mul_card_inf_inverted act h5 hf A hA
 have eB := card_inf_fixed_mul_card_inf_inverted act h5 hf B hB
 have eA' := card_inf_fixed_mul_card_inf_inverted act h5 hf A' hA'
 have eB' := card_inf_fixed_mul_card_inf_inverted act h5 hf B' hB'
 have hext : ∀ (C D : Subgroup V) (F : Subgroup V), (∀ v ∈ F, (v ∈ C ↔ v ∈ D)) →
   C ⊓ F = D ⊓ F := fun C D F h => Subgroup.ext fun v => by
  rw [Subgroup.mem_inf, Subgroup.mem_inf]
  exact ⟨fun hv => ⟨(h v hv.2).mp hv.1, hv.2⟩, fun hv => ⟨(h v hv.2).mpr hv.1, hv.2⟩⟩
 rw [hext A' A _ h1, hext A' B (invertedOf act f) h3] at eA'
 rw [hext B' B _ h2, hext B' A (invertedOf act f) h4] at eB'
 have hqA : 0 < Nat.card (A ⊓ invertedOf act f : Subgroup V) := Nat.card_pos
 have hqB : 0 < Nat.card (B ⊓ invertedOf act f : Subgroup V) := Nat.card_pos
 obtain ⟨pA, hpA⟩ : ∃ n, Nat.card (A ⊓ ((act f).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) = n := ⟨_, rfl⟩
 obtain ⟨pB, hpB⟩ : ∃ n, Nat.card (B ⊓ ((act f).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) = n := ⟨_, rfl⟩
 obtain ⟨qA, hqA'⟩ : ∃ n, Nat.card (A ⊓ invertedOf act f : Subgroup V) = n := ⟨_, rfl⟩
 obtain ⟨qB, hqB'⟩ : ∃ n, Nat.card (B ⊓ invertedOf act f : Subgroup V) = n := ⟨_, rfl⟩
 rw [hpA, hpB]; rw [hpA, hqA'] at eA; rw [hpB, hqB'] at eB; rw [hpA, hqB'] at eA'
 rw [hpB, hqA'] at eB'; rw [hqA'] at hqA; rw [hqB'] at hqB
 refine Nat.mul_self_inj.mp (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hqA hqB) ?_)
 calc pA * pA * (qA * qB) = pA * qA * (pA * qB) := by ring
  _ = pB * qB * (pB * qA) := by rw [eA, eA', eB, eB', hAB, hAB']
  _ = pB * pB * (qA * qB) := by ring
theorem card_eigen_two_eq_card_eigen_three {H V : Type} [Group H] [Finite H] [CommGroup V]
  [Finite V] (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1) (hr : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) (s : H) :
  Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 2))) = Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 3))) := by
 obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_inv_of_rational hr s)
 have h23 : ∀ v : V, v ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 2)) -> act g v ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 3)) := fun v hv =>
  act_eq_cube_of_act_inv_eq_sq (h5 _) (act_mem_eigen_of_conj act hg hv)
 have h32 : ∀ v : V, v ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 3)) -> act g v ∈ ((act s).toMonoidHom.eqLocus (powMonoidHom 2)) := fun v hv => by
  have h1 := act_inv_eq_sq_of_act_eq_cube (h5 _) (act_mem_eigen_of_conj act hg hv)
  rwa [inv_inv] at h1
 exact le_antisymm
  (Nat.card_le_card_of_injective (fun v => ⟨act g v, h23 _ v.2⟩)
   (fun v v' h => Subtype.ext ((act g).injective (congrArg Subtype.val h))))
  (Nat.card_le_card_of_injective (fun v => ⟨act g v, h32 _ v.2⟩)
   (fun v v' h => Subtype.ext ((act g).injective (congrArg Subtype.val h))))
theorem card_eigen_inf_fixed_two_eq {H V : Type} [Group H] [Finite H] [CommGroup V] [Finite V]
  (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1) (hr : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉))) {f s : H}
  (hf : f * f = 1) (hsf : s * f = f * s) :
  Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act f).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) =
   Nat.card (((act s).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ ((act f).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) := by
 have hinv : ∀ (r : H) (n : ℕ), r * f = f * r -> ∀ v ∈ ((act r).toMonoidHom.eqLocus (powMonoidHom n)),
   act f v ∈ ((act r).toMonoidHom.eqLocus (powMonoidHom n)) := fun r n hr' v hv => by
  change act r (act f v) = act f v ^ n
  rw [<- act_mul_apply, hr', act_mul_apply, show act r v = v ^ n from hv, map_pow]
 have hsff : s * f * f = f * (s * f) := by
  rw [mul_assoc, hf, mul_one, hsf, <- mul_assoc, hf, one_mul]
 exact card_inf_fixed_eq_of_twist act h5 hf (hinv s 2 hsf) (hinv s 3 hsf)
  (hinv (s * f) 2 hsff) (hinv (s * f) 3 hsff) (card_eigen_two_eq_card_eigen_three act h5 hr s)
  (card_eigen_two_eq_card_eigen_three act h5 hr (s * f))
  (fun v hv => by rw [mem_eigen, mem_eigen, act_mul_apply, hv])
  (fun v hv => by rw [mem_eigen, mem_eigen, act_mul_apply, hv])
  (fun v hv => by
   rw [mem_eigen, mem_eigen, act_mul_apply, hv, map_inv]
   exact inv_eq_pow_iff (h5 v) rfl)
  (fun v hv => by
   rw [mem_eigen, mem_eigen, act_mul_apply, hv, map_inv]
   exact inv_eq_pow_iff (h5 v) rfl)
structure DPlus {H V : Type} [Group H] [CommGroup V] (act : H →* MulAut V) (x b e : H)
  (N : Subgroup H) : Prop where
 cfg : Cfg.1 H V act x
 hx : orderOf x = 8
 hneg : ∀ v : V, act (x ^ 4) v = v⁻¹
 hb : b ^ 2 = 1
 hbx : b * x * b⁻¹ = x ^ 5
 he : e ^ 2 = 1
 hebt : e * b * e⁻¹ = b * x ^ 4
 hex : e * x * e⁻¹ = x ^ 3 ∨ e * x * e⁻¹ = x⁻¹
 hN : IsPGroup 3 N
 hAN : ∀ g : H, ∃ n ∈ N, g * b * g⁻¹ = n * b * n⁻¹ ∨ g * b * g⁻¹ = n * (b * x ^ 4) * n⁻¹
def psiPlus {H : Type*} [Group H] (N : Subgroup H) (b e : H) : Subgroup H :=
 (N ⊔ Subgroup.centralizer {b}) ⊓ Subgroup.centralizer {e}
theorem mem_psiPlus {H : Type*} [Group H] {N : Subgroup H} [N.Normal] {b e g : H} :
  g ∈ psiPlus N b e ↔ (∃ n ∈ N, ∃ h : H, h * b = b * h ∧ n * h = g) ∧ g * e = e * g := by
 unfold psiPlus
 simp only [Subgroup.mem_inf, Subgroup.mem_sup_of_normal_left,
  Subgroup.mem_centralizer_singleton_iff]
theorem mem_psiPlus_of_commute {H : Type*} [Group H] {N : Subgroup H} [N.Normal] {b e g : H}
  (hgb : g * b = b * g) (hge : g * e = e * g) : g ∈ psiPlus N b e :=
 mem_psiPlus.mpr ⟨⟨1, N.one_mem, g, hgb, one_mul g⟩, hge⟩
section DPlus
variable {H V : Type} [Group H] [CommGroup V] {act : H →* MulAut V} {x b e : H}
  {N : Subgroup H}

theorem DPlus.basic (h : DPlus (Cfg := Cfg) act x b e N) :
  x ^ 8 = 1 ∧ (∀ g : H, g * x ^ 4 * g⁻¹ = x ^ 4) ∧ x ^ 4 * x ^ 4 = 1 ∧ x ^ 4 ≠ 1 ∧
   b * b = 1 ∧ e * e = 1 ∧ e * (b * x ^ 4) * e⁻¹ = b ∧ b * e = e * (b * x ^ 4) := by
 have hx8 : x ^ 8 = 1 := h.hx ▸ pow_orderOf_eq_one x
 have htc : ∀ g : H, g * x ^ 4 * g⁻¹ = x ^ 4 := fun g =>
  mul_inv_eq_iff_eq_mul.mpr (ModCfg.injective h.cfg (MulEquiv.ext fun v => by
   rw [act_mul_apply, act_mul_apply, h.hneg, h.hneg, map_inv]))
 have htt : x ^ 4 * x ^ 4 = 1 := by
  rw [<- pow_add]; exact hx8
 have hee : e * e = 1 := by
  rw [<- pow_two]; exact h.he
 have h2 : e * (b * x ^ 4) * e⁻¹ = b := by
  calc e * (b * x ^ 4) * e⁻¹ = e * b * e⁻¹ * (e * x ^ 4 * e⁻¹) := by group
   _ = b := by rw [h.hebt, htc e, mul_assoc, htt, mul_one]
 refine ⟨hx8, htc, htt, fun h4 => ?_, by rw [<- pow_two]; exact h.hb, hee, h2,
  (mul_inv_eq_iff_eq_mul.mp h2).symm⟩
 have hd := orderOf_dvd_of_pow_eq_one h4; rw [h.hx] at hd; omega
theorem DPlus.act_swap (h : DPlus (Cfg := Cfg) act x b e N) :
  (∀ u : V, act b u = u -> act b (act e u) = (act e u)⁻¹) ∧
   ∀ c : V, act b c = c⁻¹ -> act b (act e c) = act e c := by
 obtain ⟨-, -, -, -, -, -, -, hbe⟩ := h.basic
 have key : ∀ u : V, act b (act e u) = act e ((act b u)⁻¹) := fun u => by
  rw [<- act_mul_apply, hbe, act_mul_apply, act_mul_apply, h.hneg, map_inv]
 exact ⟨fun u hu => by rw [key, hu, map_inv], fun c hc => by rw [key, hc, inv_inv]⟩
theorem DPlus.mem_psiPlus_or [N.Normal] (h : DPlus (Cfg := Cfg) act x b e N) {g : H} (hge : g * e = e * g) :
  g ∈ psiPlus N b e ∨ g * e ∈ psiPlus N b e := by
 obtain ⟨-, htc, htt, -, -, hee, -, -⟩ := h.basic; obtain ⟨n, hn, hg | hg⟩ := h.hAN g
 ·refine Or.inl (mem_psiPlus.mpr ⟨⟨n, hn, n⁻¹ * g, ?_, mul_inv_cancel_left n g⟩, hge⟩)
  refine mul_inv_eq_iff_eq_mul.mp ?_
  calc n⁻¹ * g * b * (n⁻¹ * g)⁻¹ = n⁻¹ * (g * b * g⁻¹) * n := by group
   _ = b := by
    rw [hg]; group
 ·refine Or.inr (mem_psiPlus.mpr ⟨⟨n, hn, n⁻¹ * (g * e), ?_, mul_inv_cancel_left n (g * e)⟩,
   by rw [mul_assoc, hee, mul_one, <- mul_assoc, <- hge, mul_assoc, hee, mul_one]⟩)
  refine mul_inv_eq_iff_eq_mul.mp ?_
  calc n⁻¹ * (g * e) * b * (n⁻¹ * (g * e))⁻¹ = n⁻¹ * (g * (e * b * e⁻¹) * g⁻¹) * n := by group
   _ = n⁻¹ * (g * b * g⁻¹ * (g * x ^ 4 * g⁻¹)) * n := by
    rw [h.hebt]; group
   _ = b * x ^ 4 * (n⁻¹ * x ^ 4 * n⁻¹⁻¹) := by
    rw [hg, htc g]; group
   _ = b := by rw [htc n⁻¹, mul_assoc, htt, mul_one]
theorem DPlus.exists_mul_of_mem_psiPlus [N.Normal] (h : DPlus (Cfg := Cfg) act x b e N) {g : H}
  (hg : g ∈ psiPlus N b e) :
  ∃ τ ∈ N, τ * e = e * τ ∧ ∃ h' : H, h' * b = b * h' ∧ h' * e = e * h' ∧ g = τ * h' := by
 obtain ⟨-, htc, -, -, -, hee, hebt2, -⟩ := h.basic
 obtain ⟨⟨τ₀, hτ₀, h₀, hh₀, rfl⟩, hge⟩ := mem_psiPlus.mp hg
 have hconjN : ∀ n ∈ N, ∀ k : H, k * n * k⁻¹ ∈ N := fun n hn k =>
  Subgroup.Normal.conj_mem inferInstance n hn k
 have heinv : e⁻¹ = e := inv_eq_of_mul_eq_one_left hee
 have hebt' : e⁻¹ * b * e = b * x ^ 4 := by
  have h1 := h.hebt
  rw [heinv] at h1 ⊢
  exact h1
 have hc1 : e * h₀ * e⁻¹ = (e * τ₀ * e⁻¹)⁻¹ * τ₀ * h₀ := by
  have h1 : e * (τ₀ * h₀) * e⁻¹ = τ₀ * h₀ := by rw [<- hge, mul_inv_cancel_right]
  calc e * h₀ * e⁻¹ = (e * τ₀ * e⁻¹)⁻¹ * (e * (τ₀ * h₀) * e⁻¹) := by group
   _ = (e * τ₀ * e⁻¹)⁻¹ * τ₀ * h₀ := by rw [h1, <- mul_assoc]
 obtain ⟨n, hn⟩ : ∃ n : H, n = h₀⁻¹ * (e * h₀ * e⁻¹) := ⟨_, rfl⟩
 have hnN : n ∈ N := by
  have h1 := hconjN _ (N.mul_mem (N.inv_mem (hconjN τ₀ hτ₀ e)) hτ₀) h₀⁻¹
  have h2 : n = h₀⁻¹ * ((e * τ₀ * e⁻¹)⁻¹ * τ₀) * h₀⁻¹⁻¹ := by
   rw [hn, hc1]; group
  rw [h2]; exact h1
 have hcb : e * h₀ * e⁻¹ * b = b * (e * h₀ * e⁻¹) := by
  refine mul_inv_eq_iff_eq_mul.mp ?_
  calc e * h₀ * e⁻¹ * b * (e * h₀ * e⁻¹)⁻¹ = e * (h₀ * (e⁻¹ * b * e) * h₀⁻¹) * e⁻¹ := by group
   _ = e * (h₀ * b * h₀⁻¹ * (h₀ * x ^ 4 * h₀⁻¹)) * e⁻¹ := by
    rw [hebt']; group
   _ = b := by rw [hh₀, mul_inv_cancel_right, htc h₀, hebt2]
 have hen : e * n * e⁻¹ = n⁻¹ := by
  rw [hn]
  calc e * (h₀⁻¹ * (e * h₀ * e⁻¹)) * e⁻¹ = (e * h₀ * e⁻¹)⁻¹ * (e * e * h₀ * (e * e)⁻¹) := by
        group
   _ = (h₀⁻¹ * (e * h₀ * e⁻¹))⁻¹ := by
    rw [hee]; group
 have hnb : n * b = b * n := by
  rw [hn]
  exact ((show Commute h₀ b from hh₀).inv_left.mul_left
   (show Commute (e * h₀ * e⁻¹) b from hcb)).eq
 obtain ⟨k, hk⟩ := h.hN ⟨n, hnN⟩; have hk' : n ^ 3 ^ k = 1 := congrArg Subtype.val hk
 obtain ⟨j, hj⟩ := Odd.pow (n := k) (show Odd 3 by decide)
 have hr2 : n ^ (j + 1) * n ^ (j + 1) = n := by
  rw [<- pow_add, show j + 1 + (j + 1) = 2 * j + 1 + 1 by ring, <- hj, pow_succ, hk', one_mul]
 have her : e * n ^ (j + 1) * e⁻¹ = (n ^ (j + 1))⁻¹ := by rw [<- conj_pow, hen, inv_pow]
 have h'e : e * (h₀ * n ^ (j + 1)) * e⁻¹ = h₀ * n ^ (j + 1) := by
  have h1 : e * h₀ * e⁻¹ = h₀ * n := by rw [hn, mul_inv_cancel_left]
  have h2 : n * (n ^ (j + 1))⁻¹ = n ^ (j + 1) := mul_inv_eq_iff_eq_mul.mpr hr2.symm
  calc e * (h₀ * n ^ (j + 1)) * e⁻¹ = e * h₀ * e⁻¹ * (e * n ^ (j + 1) * e⁻¹) := by group
   _ = h₀ * n ^ (j + 1) := by rw [her, h1, mul_assoc, h2]
 have h'e' : h₀ * n ^ (j + 1) * e = e * (h₀ * n ^ (j + 1)) :=
  (mul_inv_eq_iff_eq_mul.mp h'e).symm
 refine ⟨τ₀ * h₀ * (h₀ * n ^ (j + 1))⁻¹, ?_, ?_, h₀ * n ^ (j + 1),
  ((show Commute h₀ b from hh₀).mul_left ((show Commute n b from hnb).pow_left _)).eq, h'e',
  (inv_mul_cancel_right _ _).symm⟩
 ·have h2 : τ₀ * h₀ * (h₀ * n ^ (j + 1))⁻¹ = τ₀ * (h₀ * (n ^ (j + 1))⁻¹ * h₀⁻¹) := by group
  rw [h2]; exact N.mul_mem hτ₀ (hconjN _ (N.inv_mem (N.pow_mem hnN _)) h₀)
 ·exact ((show Commute (τ₀ * h₀) e from hge).mul_left
   (show Commute (h₀ * n ^ (j + 1)) e from h'e').inv_left).eq
theorem DPlus.exists_two_subgroup [Finite H] [N.Normal] (h : DPlus (Cfg := Cfg) act x b e N)
  (hw : x ^ 2 * b ∈ psiPlus N b e) :
  ∃ S₀ : Subgroup (psiPlus N b e), IsPGroup 2 S₀ ∧ (⟨x ^ 2 * b, hw⟩ : psiPlus N b e) ∈ S₀ ∧
   (∃ r : psiPlus N b e, ∀ g ∈ S₀, g * ⟨x ^ 2 * b, hw⟩ = ⟨x ^ 2 * b, hw⟩ * g →
    g ∈ Subgroup.zpowers r) ∧
   ∀ Q : Subgroup (psiPlus N b e), IsPGroup 2 Q →
    ∃ k : psiPlus N b e, ∀ q ∈ Q, k * q * k⁻¹ ∈ S₀ := by
 obtain ⟨hx8, -, htt, -, -, -, -, -⟩ := h.basic
 obtain ⟨_, _, -, -, -, -, hwb, -, hww, -, -, -, -⟩ :=
  relations_of_involutions hx8 h.hb h.hbx h.he h.hebt h.hex
 obtain ⟨S₀, hS₀K, hS₀, hwS, hSyl⟩ := exists_two_subgroup_conj_of_normal_three
  (M := N.subgroupOf (psiPlus N b e))
  (K := (Subgroup.centralizer {b}).subgroupOf (psiPlus N b e)) h.hN.comap_subtype
  (fun g => by
   obtain ⟨τ, hτ, hτe, h', hh'b, hh'e, hg⟩ := h.exists_mul_of_mem_psiPlus g.2
   exact ⟨⟨τ, mem_psiPlus.mpr ⟨⟨τ, hτ, 1, by rw [one_mul, mul_one], mul_one τ⟩, hτe⟩⟩, hτ,
    ⟨h', mem_psiPlus_of_commute hh'b hh'e⟩, Subgroup.mem_centralizer_singleton_iff.mpr hh'b,
    Subtype.ext hg⟩)
  (w := ⟨x ^ 2 * b, hw⟩) (Subgroup.mem_centralizer_singleton_iff.mpr hwb)
  (isPGroup_zpowers_of_pow_eq_one (k := 2) (Subtype.ext (by
   change (x ^ 2 * b) ^ (2 * 2) = 1
   rw [pow_mul, pow_two (x ^ 2 * b), hww, pow_two, htt])))
 refine ⟨S₀, hS₀, hwS, ?_, hSyl⟩
 obtain ⟨r, hrb, hre, hr⟩ := exists_zpowers_of_isPGroup_of_commute_three h.hx
  (ModCfg.centralizer_eq_zpowers h.cfg h.hx) h.hb h.hbx h.he h.hebt h.hex
  (S := (S₀ ⊓ Subgroup.centralizer {(⟨x ^ 2 * b, hw⟩ : psiPlus N b e)}).map
   (Subgroup.subtype _))
  ((hS₀.to_le inf_le_left).map _) (fun g hg => by
   obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.mp hg
   exact ⟨Subgroup.mem_centralizer_singleton_iff.mp (hS₀K (Subgroup.mem_inf.mp hs).1),
    (mem_psiPlus.mp s.2).2,
    congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_inf.mp hs).2)⟩)
 refine ⟨⟨r, mem_psiPlus_of_commute hrb hre⟩, fun g hg hgw => ?_⟩
 obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hr g (Subgroup.mem_map_of_mem _
  (Subgroup.mem_inf.mpr ⟨hg, Subgroup.mem_centralizer_singleton_iff.mpr hgw⟩)))
 exact Subgroup.mem_zpowers_iff.mpr ⟨i, Subtype.ext ((Subgroup.coe_zpow _ _ _).trans hi)⟩
theorem DPlus.exists_fix_conj_inv_of_odd [N.Normal] (h : DPlus (Cfg := Cfg) act x b e N) {k : H}
  (hk : k ∈ psiPlus N b e) (hodd : Odd (orderOf k)) {v : V} (hv : act e v = v)
  (hkv : act k v = v) : ∃ ψ ∈ psiPlus N b e, act ψ v = v ∧ ψ * k * ψ⁻¹ = k⁻¹ := by
 have hke : k * e = e * k := (mem_psiPlus.mp hk).2; have hc : Commute k e := hke
 obtain ⟨n, hn⟩ := hodd; have hh : k ^ (2 * n + 1) = 1 := hn ▸ pow_orderOf_eq_one k
 have hepow : ∀ m : ℕ, e ^ (2 * m) = 1 := fun m => by rw [pow_mul, h.he, one_pow]
 have hfix : act (k * e) v = v := by rw [act_mul_apply, hv, hkv]
 have hord : orderOf (k * e) ∣ 2 * (2 * n + 1) := orderOf_dvd_of_pow_eq_one (by
  rw [hc.mul_pow, hepow, mul_comm 2, pow_mul, hh, one_pow, mul_one])
 have hcop : (4 * n + 1).Coprime (orderOf (k * e)) := Nat.Coprime.coprime_dvd_right hord (by
  rw [show 2 * (2 * n + 1) = 4 * n + 1 + 1 by ring]
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
 obtain ⟨g, hg, hgv⟩ := ModCfg.exists_conj_pow_act_pow h.cfg hfix hcop (l := 1) (by decide)
 rw [pow_one] at hgv
 have hpow : (k * e) ^ (4 * n + 1) = k⁻¹ * e := by
  rw [hc.mul_pow, show 4 * n + 1 = 2 * (2 * n) + 1 by ring, pow_succ e, hepow, one_mul]
  congr 1
  exact eq_inv_of_mul_eq_one_left (by
   rw [<- pow_succ, show 2 * (2 * n) + 1 + 1 = (2 * n + 1) * 2 by ring, pow_mul, hh, one_pow])
 rw [hpow] at hg
 have hge : g * e * g⁻¹ = e := by
  have h1 : (k * e) ^ (2 * n + 1) = e := by
   rw [hc.mul_pow, hh, one_mul, pow_succ, hepow, one_mul]
  have h2 : (k⁻¹ * e) ^ (2 * n + 1) = e := by
   rw [hc.inv_left.mul_pow, inv_pow, hh, inv_one, one_mul, pow_succ, hepow, one_mul]
  calc g * e * g⁻¹ = g * (k * e) ^ (2 * n + 1) * g⁻¹ := by rw [h1]
   _ = (g * (k * e) * g⁻¹) ^ (2 * n + 1) := conj_pow.symm
   _ = e := by rw [hg, h2]
 have hge' : g * e = e * g := mul_inv_eq_iff_eq_mul.mp hge
 have hgh : g * k * g⁻¹ = k⁻¹ := by
  calc g * k * g⁻¹ = g * (k * e) * g⁻¹ * (g * e * g⁻¹)⁻¹ := by group
   _ = k⁻¹ := by rw [hg, hge, mul_inv_cancel_right]
 rcases h.mem_psiPlus_or hge' with hg1 | hg1
 ·exact ⟨g, hg1, hgv, hgh⟩
 ·refine ⟨g * e, hg1, by rw [act_mul_apply, hv, hgv], ?_⟩
  calc g * e * k * (g * e)⁻¹ = g * (e * k) * e⁻¹ * g⁻¹ := by group
   _ = k⁻¹ := by rw [<- hke, mul_assoc g, mul_inv_cancel_right, hgh]
end DPlus

theorem card_eigen_sq_inf_fixed_ne_twenty_five {H V : Type} [Group H] [Finite H] [CommGroup V]
    [Finite V] (act : H →* MulAut V) (h5 : ∀ v : V, v ^ 5 = 1) (hr : (∀ (r₉ : H) (k₉ : ℕ), k₉.Coprime (orderOf r₉) -> IsConj r₉ (r₉ ^ k₉)))
    {t e p c : H} (hneg : ∀ v : V, act t v = v⁻¹) (htt : t * t = 1) (hee : e * e = 1)
    (hpe : p * e = e * p) (hce : c * e = e * c) (hp3 : p ^ 3 = 1)
    (hpfree : ∀ v : V, act e v = v -> act p v = v -> v = 1) (hc4 : c ^ 4 = t)
    (hpc : p * c = c * p) :
    Nat.card (((act (c * c)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) ≠ 25 := by
  classical
  intro h25; have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : V →* V, ∀ v : V, ζ v = v * act p v * act p v :=
    ⟨MonoidHom.id V * (act p).toMonoidHom * (act p).toMonoidHom, fun v => rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : V →* V, ∀ v : V, ν v = v * act p v * act p (act p v) :=
    ⟨MonoidHom.id V * (act p).toMonoidHom *
      ((act p).toMonoidHom.comp (act p).toMonoidHom), fun v => rfl⟩
  have hcomm : ∀ {g : H}, g * p = p * g -> ∀ v : V, act g (act p v) = act p (act g v) :=
    fun {g} hg v => by rw [<- act_mul_apply, hg, act_mul_apply]
  have hcζ : ∀ {g : H}, g * p = p * g -> ∀ v : V, act g (ζ v) = ζ (act g v) := fun {g} hg v => by
    rw [hζ, hζ, map_mul, map_mul, hcomm hg]
  have hcν : ∀ {g : H}, g * p = p * g -> ∀ v : V, act g (ν v) = ν (act g v) := fun {g} hg v => by
    rw [hν, hν, map_mul, map_mul, hcomm hg, hcomm hg, hcomm hg]
  have hp3v : ∀ v : V, act p (act p (act p v)) = v := fun v => by
    have h := act_one_apply act v; rwa [<- hp3, pow_succ, pow_two, act_mul_apply, act_mul_apply] at h
  have hnorm : ∀ v : V, act e v = v -> ν v = 1 := by
    intro v hv; refine hpfree _ (by rw [hcν hpe.symm, hv]) ?_
    rw [hcν rfl, hν, hν, hp3v]; exact (mul_rotate v (act p v) (act p (act p v))).symm
  have hζζ : ∀ v : V, ν v = 1 -> ζ (ζ v) = v ^ 2 := by
    intro v hv
    have hqr : act p v * act p (act p v) = v⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [<- mul_assoc, <- hν]; exact hv)
    rw [hζ, hζ, map_mul, map_mul]
    calc v * act p v * act p v * (act p v * act p (act p v) * act p (act p v)) *
          (act p v * act p (act p v) * act p (act p v))
        = v * (act p v * act p (act p v)) ^ 4 := by
          rw [pow_succ, pow_succ, pow_succ, pow_one]; ac_rfl
      _ = v ^ 2 := by
          rw [hqr, inv_pow, mul_inv_eq_iff_eq_mul, <- pow_add]; exact (pow_six_eq_self (h5 v)).symm
  have hζinj : ∀ v : V, ν v = 1 -> ζ v = 1 -> v = 1 := fun v hv h => by
    have h2 := hζζ v hv; rw [h, map_one] at h2
    rw [<- pow_six_eq_self (h5 v), show 6 = 2 * 3 from rfl, pow_mul, <- h2, one_pow]
  obtain ⟨X, hX⟩ : ∃ X : H -> Subgroup V, ∀ c' v, v ∈ X c' ↔ ν v = 1 ∧ act c' v = ζ v :=
    ⟨fun c' => ν.ker ⊓ (act c').toMonoidHom.eqLocus ζ, fun c' v => Iff.rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : H -> Subgroup V, ∀ c' v, v ∈ Y c' ↔ ν v = 1 ∧ act c' v = (ζ v)⁻¹ :=
    ⟨fun c' => ν.ker ⊓ (act c').toMonoidHom.eqLocus ζ⁻¹, fun c' v => Iff.rfl⟩
  have hXY : ∀ c' : H, p * c' = c' * p -> c' ^ 2 ^ 3 = 1 →
      (∀ u : V, act (c' ^ 5) u = (act c' u)⁻¹) -> Nat.card (X c') = Nat.card (Y c') := by
    intro c' hpc' hc8 hc5
    obtain ⟨g, hgp, hgc⟩ := exists_commute_conj_pow_of_rational hr
      (show Commute p c' from hpc') (a := 1) (b := 3) (by rw [pow_one]; exact hp3) hc8 (k := 5)
      (by decide)
    have h1 : ∀ v ∈ X c', act g v ∈ Y c' := fun v hv => by
      obtain ⟨hv1, hvc⟩ := (hX c' v).mp hv; have h1 := act_conj_apply act g c' v
      rw [hgc, hc5, hvc, hcζ hgp] at h1
      exact (hY c' _).mpr ⟨by rw [<- hcν hgp, hv1, map_one], by rw [<- h1, inv_inv]⟩
    have h2 : ∀ v ∈ Y c', act g v ∈ X c' := fun v hv => by
      obtain ⟨hv1, hvc⟩ := (hY c' v).mp hv; have h1 := act_conj_apply act g c' v
      rw [hgc, hc5, hvc, map_inv, hcζ hgp] at h1
      exact (hX c' _).mpr ⟨by rw [<- hcν hgp, hv1, map_one], inv_injective h1⟩
    exact le_antisymm
      (Nat.card_le_card_of_injective (fun v => ⟨act g v, h1 _ v.2⟩)
        (fun v v' h => Subtype.ext ((act g).injective (congrArg Subtype.val h))))
      (Nat.card_le_card_of_injective (fun v => ⟨act g v, h2 _ v.2⟩)
        (fun v v' h => Subtype.ext ((act g).injective (congrArg Subtype.val h))))
  have hc8 : c ^ 2 ^ 3 = 1 := by
    change c ^ (4 * 2) = 1; rw [pow_mul, hc4, pow_two, htt]
  have hc5 : ∀ u : V, act (c ^ 5) u = (act c u)⁻¹ := fun u => by
    rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ, hc4, act_mul_apply, hneg]
  have hce4 : (c * e) ^ 4 = t := by
    rw [(show Commute c e from hce).mul_pow, hc4, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
      pow_two e, hee, one_pow, mul_one]
  have hce8 : (c * e) ^ 2 ^ 3 = 1 := by
    change (c * e) ^ (4 * 2) = 1; rw [pow_mul, hce4, pow_two, htt]
  have hce5 : ∀ u : V, act ((c * e) ^ 5) u = (act (c * e) u)⁻¹ := fun u => by
    rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ, hce4, act_mul_apply, hneg]
  have hpce : p * (c * e) = c * e * p := by rw [<- mul_assoc, hpc, mul_assoc, hpe, mul_assoc]
  have hcee : c * e * e = e * (c * e) := by
    rw [mul_assoc, hee, mul_one, hce, <- mul_assoc, hee, one_mul]
  have hinvX : ∀ c' : H, c' * e = e * c' -> ∀ v ∈ X c', act e v ∈ X c' := fun c' hc' v hv => by
    obtain ⟨hv1, hvc⟩ := (hX c' v).mp hv
    exact (hX c' _).mpr ⟨by rw [<- hcν hpe.symm, hv1, map_one],
      by rw [<- act_mul_apply, hc', act_mul_apply, hvc, hcζ hpe.symm]⟩
  have hinvY : ∀ c' : H, c' * e = e * c' -> ∀ v ∈ Y c', act e v ∈ Y c' := fun c' hc' v hv => by
    obtain ⟨hv1, hvc⟩ := (hY c' v).mp hv
    exact (hY c' _).mpr ⟨by rw [<- hcν hpe.symm, hv1, map_one],
      by rw [<- act_mul_apply, hc', act_mul_apply, hvc, map_inv, hcζ hpe.symm]⟩
  have hU := card_inf_fixed_eq_of_twist act h5 hee (hinvX c hce) (hinvY c hce)
    (hinvX (c * e) hcee) (hinvY (c * e) hcee) (hXY c hpc hc8 hc5) (hXY (c * e) hpce hce8 hce5)
    (fun v hv => by rw [hX, hX, act_mul_apply, hv])
    (fun v hv => by rw [hY, hY, act_mul_apply, hv])
    (fun v hv => by rw [hX, hY, act_mul_apply, hv, map_inv, inv_eq_iff_eq_inv])
    (fun v hv => by rw [hY, hX, act_mul_apply, hv, map_inv, inv_inj])
  have hU₁ : ∀ v : V, v ∈ (X c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) ↔ act e v = v ∧ act c v = ζ v :=
    fun v => by
      rw [Subgroup.mem_inf, hX]; exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hnorm v h.1, h.2⟩, h.1⟩⟩
  have hU₅ : ∀ v : V, v ∈ (Y c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) ↔
      act e v = v ∧ act c v = (ζ v)⁻¹ := fun v => by
    rw [Subgroup.mem_inf, hY]; exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hnorm v h.1, h.2⟩, h.1⟩⟩
  have hMmem : ∀ v : V, v ∈ (((act (c * c)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) ↔
      act e v = v ∧ act c (act c v) = v ^ 2 := fun v => by
    rw [Subgroup.mem_inf, mem_eigen, act_mul_apply]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hpresE : ∀ {g : H}, g * e = e * g -> ∀ {v : V}, act e v = v -> act e (act g v) = act g v :=
    fun {g} hg {v} hv => by rw [<- act_mul_apply, <- hg, act_mul_apply, hv]
  have hU₁M : (X c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) ≤ ((act (c * c)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) :=
    fun v hv => by
      obtain ⟨hve, hvc⟩ := (hU₁ v).mp hv
      exact (hMmem v).mpr ⟨hve, by rw [hvc, hcζ hpc.symm, hvc, hζζ v (hnorm v hve)]⟩
  have hU₅M : (Y c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) ≤ ((act (c * c)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) :=
    fun v hv => by
      obtain ⟨hve, hvc⟩ := (hU₅ v).mp hv
      exact (hMmem v).mpr ⟨hve, by
        rw [hvc, map_inv, hcζ hpc.symm, hvc, map_inv, inv_inv, hζζ v (hnorm v hve)]⟩
  have hdisj : Disjoint (X c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) (Y c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _))) :=
    Subgroup.disjoint_def.mpr (fun {v} h1 h2 => by
      obtain ⟨hve, hvc⟩ := (hU₁ v).mp h1; have h3 := ((hU₅ v).mp h2).2; rw [hvc] at h3
      exact hζinj v (hnorm v hve) (eq_one_of_inv_eq_self_of_pow_five (h5 _) h3.symm))
  have hprod : Nat.card (X c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) *
      Nat.card (Y c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) ≤ 25 := by
    rw [<- h25, <- Nat.card_prod]
    exact Nat.card_le_card_of_injective
      (fun g : (X c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) × (Y c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) =>
        (⟨g.1 * g.2, Subgroup.mul_mem _ (hU₁M g.1.2) (hU₅M g.2.2)⟩ :
          (((act (c * c)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V)))
      (fun a a' h => Subgroup.mul_injective_of_disjoint hdisj (congrArg Subtype.val h))
  have hnt : Nontrivial (((act (c * c)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [h25]; norm_num)
  obtain ⟨⟨v, hvM⟩, hv1⟩ :=
    exists_ne (1 : (((act (c * c)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V))
  obtain ⟨hve, hvcc⟩ := (hMmem v).mp hvM; have hne1 : v ≠ 1 := fun h => hv1 (Subtype.ext h)
  have hu₁ : act c v * ζ v ∈ (X c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) := (hU₁ _).mpr
    ⟨by rw [map_mul, hpresE hce hve, hcζ hpe.symm, hve], by
      rw [map_mul, map_mul, hvcc, hcζ hpc.symm, hζζ v (hnorm v hve), mul_comm]⟩
  have hge : ∀ (U : Subgroup V) (y : V), y ∈ U -> y ≠ 1 -> 5 ≤ Nat.card U := fun U y hy hy1 => by
    have h := Subgroup.card_le_of_le (Subgroup.zpowers_le.mpr hy)
    rwa [Nat.card_zpowers, orderOf_eq_prime (h5 y) hy1] at h
  have h55 : 5 ≤ Nat.card (X c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) ∧
      5 ≤ Nat.card (Y c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) := by
    by_cases h : act c v * ζ v = 1
    · have h1 := hge _ v ((hU₅ v).mpr ⟨hve, eq_inv_of_mul_eq_one_left h⟩) hne1
      exact ⟨by rw [hU]; exact h1, h1⟩
    · have h1 := hge _ _ hu₁ h
      exact ⟨h1, by rw [<- hU]; exact h1⟩
  have hc5' : Nat.card (X c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) = 5 := by
    have h3 := (Nat.mul_le_mul_left _ h55.2).trans hprod; have h4 := h55.1; omega
  have hnt₁ : Nontrivial (X c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hc5']; norm_num)
  obtain ⟨⟨u, hu⟩, hu1'⟩ := exists_ne (1 : (X c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V))
  have hu1 : u ≠ 1 := fun h => hu1' (Subtype.ext h)
  have hou : orderOf u = 5 := orderOf_eq_prime (h5 u) hu1
  have hzp : Subgroup.zpowers u = X c ⊓ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr hu) (by rw [Nat.card_zpowers, hou, hc5'])
  obtain ⟨hue, huc⟩ := (hU₁ u).mp hu
  have hpu : act p u ∈ Subgroup.zpowers u := by
    rw [hzp]
    exact (hU₁ _).mpr ⟨hpresE hpe hue, by
      rw [<- act_mul_apply, <- hpc, act_mul_apply, huc, hcζ (rfl : p * p = p * p)]⟩
  rw [mem_zpowers_iff_mem_range_orderOf, hou] at hpu; obtain ⟨i, hi, hui⟩ := Finset.mem_image.mp hpu
  have hui' : u ^ i = act p u := hui; have hN := (hν u).symm.trans (hnorm u hue)
  rw [<- hui', map_pow, <- hui', <- pow_mul, <- pow_succ', <- pow_add] at hN
  have hd := orderOf_dvd_of_pow_eq_one hN; rw [hou] at hd; have hi5 := Finset.mem_range.mp hi
  interval_cases i <;> omega
theorem card_eigen_restrictAct {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
  (K : Subgroup H) (W : Subgroup V) (hKW : ∀ k ∈ K, ∀ w ∈ W, act k w ∈ W) (k : K) (n : ℕ) :
  Nat.card (((restrictAct act K W hKW k).toMonoidHom.eqLocus (powMonoidHom n))) =
   Nat.card (((act (k : H)).toMonoidHom.eqLocus (powMonoidHom n)) ⊓ W : Subgroup V) :=
 Nat.card_congr
  {toFun := fun v => ⟨((v : W) : V), Subgroup.mem_inf.mpr
    ⟨congrArg Subtype.val v.2, (v : W).2⟩⟩
   invFun := fun v => ⟨⟨v, (Subgroup.mem_inf.mp v.2).2⟩,
    Subtype.ext (Subgroup.mem_inf.mp v.2).1⟩
   left_inv := fun _ => rfl
   right_inv := fun _ => rfl }
section DPlusCount
variable {H V : Type} [Group H] [Finite H] [CommGroup V] [Finite V] {act : H →* MulAut V}
  {x b e : H} {N : Subgroup H} [N.Normal]

theorem DPlus.card_fixedOf_e (h : DPlus (Cfg := Cfg) act x b e N) : Nat.card (((act e).toMonoidHom.eqLocus (MonoidHom.id _))) = 25 := by
 obtain ⟨hx8, htc, htt, ht1, -, hee, -, -⟩ := h.basic; have h5 := ModCfg.pow_five h.cfg
 have hr := ModCfg.isRational h.cfg
 obtain ⟨_, _, -, -, -, -, hwb, hwe, hww, -, -, -, -⟩ :=
  relations_of_involutions hx8 h.hb h.hbx h.he h.hebt h.hex
 have hw : x ^ 2 * b ∈ psiPlus N b e := mem_psiPlus_of_commute hwb hwe
 have hcomm : ∀ g : H, g * x ^ 4 = x ^ 4 * g := fun g => mul_inv_eq_iff_eq_mul.mp (htc g)
 have ht : x ^ 4 ∈ psiPlus N b e := mem_psiPlus_of_commute (hcomm b).symm (hcomm e).symm
 have hinv : ∀ g ∈ psiPlus N b e, ∀ v ∈ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)), act g v ∈ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) :=
  fun g hg v hv => by
   change act e (act g v) = act g v
   rw [<- act_mul_apply, <- (mem_psiPlus.mp hg).2, act_mul_apply, show act e v = v from hv]
 have hnt : Nontrivial (((act e).toMonoidHom.eqLocus (MonoidHom.id _))) := by
  by_contra hno; rw [not_nontrivial_iff_subsingleton] at hno
  have h1 : ∀ v : V, act e v = act (x ^ 4) v := fun v => by
   have h2 : v * act e v ∈ ((act e).toMonoidHom.eqLocus (MonoidHom.id _)) := by
    change act e (v * act e v) = v * act e v
    rw [map_mul, <- act_mul_apply, hee, act_one_apply, mul_comm]
   have h3 : v * act e v = 1 :=
    congrArg Subtype.val (Subsingleton.elim (⟨_, h2⟩ : ((act e).toMonoidHom.eqLocus (MonoidHom.id _))) 1)
   rw [h.hneg]; exact (inv_eq_of_mul_eq_one_right h3).symm
  have h4 : e = x ^ 4 := ModCfg.injective h.cfg (MulEquiv.ext h1); have h6 := h.hebt
  rw [h4, <- hcomm b, mul_inv_cancel_right] at h6
  exact ht1 (mul_left_cancel (a := b) (by rw [mul_one]; exact h6.symm))
 have h5' : ∀ v : ((act e).toMonoidHom.eqLocus (MonoidHom.id _)), v ^ 5 = 1 := fun v =>
  Subtype.ext ((Subgroup.coe_pow _ _ _).trans (h5 _))
 have hdbl : ∀ v : ((act e).toMonoidHom.eqLocus (MonoidHom.id _)), ∃ g : psiPlus N b e,
   restrictAct act _ _ hinv g v = v ^ 2 := fun v => by
  obtain ⟨g, hg, hgv⟩ := ModCfg.exists_conj_pow_act_pow h.cfg (h := e) (v := (v : V)) v.2
   (k := 1) (Nat.coprime_one_left _) (l := 2) (by decide)
  rw [pow_one] at hg; rcases h.mem_psiPlus_or (mul_inv_eq_iff_eq_mul.mp hg) with hg1 | hg1
  ·exact ⟨⟨g, hg1⟩, Subtype.ext hgv⟩
  ·exact ⟨⟨g * e, hg1⟩, Subtype.ext (by
    change act (g * e) (v : V) = (v : V) ^ 2
    rw [act_mul_apply, show act e (v : V) = v from v.2, hgv])⟩
 obtain ⟨S₀, hS₀, hwS, hcyc, hSyl⟩ := h.exists_two_subgroup hw
 have hfree : ∀ (g : psiPlus N b e) (v : ((act e).toMonoidHom.eqLocus (MonoidHom.id _))), v ≠ 1 →
   restrictAct act _ _ hinv g v = v -> g = 1 := fun g v hv hgv =>
  eq_one_of_act_eq_of_cyclic_two_subgroups (restrictAct act _ _ hinv) h5' hdbl
   (w := ⟨x ^ 2 * b, hw⟩)
   (fun v => Subtype.ext (by
    change act (x ^ 2 * b * (x ^ 2 * b)) v = (v : V)⁻¹
    rw [hww, h.hneg]))
   (fun g => Subtype.ext (by
    change (g : H) * (x ^ 2 * b * (x ^ 2 * b)) = x ^ 2 * b * (x ^ 2 * b) * g
    rw [hww, hcomm]))
   (Subtype.ext (by
    change x ^ 2 * b * (x ^ 2 * b) * (x ^ 2 * b * (x ^ 2 * b)) = 1
    rw [hww, htt]))
   hS₀ hwS hcyc hSyl
   (fun k v hodd hkv => by
    obtain ⟨ψ, hψ, hψv, hψk⟩ := h.exists_fix_conj_inv_of_odd k.2
     ((Subgroup.orderOf_coe k).symm ▸ hodd) v.2 (congrArg Subtype.val hkv)
    exact ⟨⟨ψ, hψ⟩, Subtype.ext hψv, Subtype.ext hψk⟩)
   hv hgv
 have hbridge := card_eigen_restrictAct act (psiPlus N b e) (((act e).toMonoidHom.eqLocus (MonoidHom.id _))) hinv
 exact (card_eq_twenty_five_of_free_of_doubling (restrictAct act _ _ hinv) h5'
  (fun p hp hpd => (ModCfg.out h.cfg).2.2.1 p hp
   (hpd.trans (Subgroup.card_subgroup_dvd_card _)))
  hfree (t := ⟨x ^ 4, ht⟩) (fun v => Subtype.ext (h.hneg v)) hdbl
  (fun s hs => by
   rw [hbridge, hbridge]
   exact card_eigen_inf_fixed_two_eq act h5 hr hee (mem_psiPlus.mp s.2).2)
  (fun p c hp hp1 hc hpc => by
   rw [hbridge]
   exact card_eigen_sq_inf_fixed_ne_twenty_five act h5 hr h.hneg htt hee
    (mem_psiPlus.mp p.2).2 (mem_psiPlus.mp c.2).2 (congrArg Subtype.val hp)
    (fun v hv hpv => by
     by_contra hne
     exact hp1 (hfree p ⟨v, hv⟩ (fun h0 => hne (congrArg Subtype.val h0))
      (Subtype.ext hpv)))
    (congrArg Subtype.val hc) (congrArg Subtype.val hpc))).1
theorem DPlus.card_fixedOf_b (h : DPlus (Cfg := Cfg) act x b e N) : Nat.card (((act b).toMonoidHom.eqLocus (MonoidHom.id _))) = 25 := by
 obtain ⟨-, -, -, -, hbb, hee, -, -⟩ := h.basic; have h5 := ModCfg.pow_five h.cfg
 obtain ⟨hFI, hIF⟩ := h.act_swap
 have hmem : ∀ u : V, act e (u * act e u) = u * act e u := fun u => by
  rw [map_mul, <- act_mul_apply, hee, act_one_apply, mul_comm]
 rw [<- h.card_fixedOf_e]
 refine Nat.card_congr (Equiv.ofBijective
  (fun u : ((act b).toMonoidHom.eqLocus (MonoidHom.id _)) => (⟨(u : V) * act e u, hmem u⟩ : ((act e).toMonoidHom.eqLocus (MonoidHom.id _))))
  ⟨fun u u' huu => ?_, fun v => ?_⟩)
 ·exact Subtype.ext (eq_of_fixed_mul_inverted act h5 u.2 u'.2 (hFI _ u.2) (hFI _ u'.2)
   (congrArg Subtype.val huu)).1
 ·obtain ⟨a, c, ha, hc, hv⟩ := exists_fixed_mul_inverted act h5 hbb (v : V)
  have h1 : act e c * act e a = a * c := by
   rw [<- map_mul, mul_comm c a, <- hv]; exact v.2
  obtain ⟨-, h3⟩ := eq_of_fixed_mul_inverted act h5 (hIF c hc) ha (hFI a ha) hc h1
  exact ⟨⟨a, ha⟩, Subtype.ext (by
   change a * act e a = (v : V)
   rw [h3, hv])⟩
end DPlusCount

section DPlusFinal
variable {H V : Type} [Group H] [Finite H] [CommGroup V] [Finite V] {act : H →* MulAut V}
  {x b e : H} {N : Subgroup H} [N.Normal]

theorem DPlus.eq_one_of_commute_of_pow_three_pow (h : DPlus (Cfg := Cfg) act x b e N) {u : H}
  (hub : u * b = b * u) {k : ℕ} (hu : u ^ 3 ^ k = 1) : u = 1 := by
 obtain ⟨hx8, htc, -, -, hbb, -, -, -⟩ := h.basic; have h5 := ModCfg.pow_five h.cfg
 have hr := ModCfg.isRational h.cfg; have h25 := h.card_fixedOf_b
 obtain ⟨k₀, _, hk₀, -, hbxn, hexn, -, -, -, hmb, -, -, -⟩ :=
  relations_of_involutions hx8 h.hb h.hbx h.he h.hebt h.hex
 have hmodeq : ∀ {i j : ℕ}, i ≡ j [MOD 8] -> x ^ i = x ^ j := fun hij =>
  pow_eq_pow_of_modEq_of_pow_eq_one hx8 hij
 have hyb : x ^ 2 * b = b * x ^ 2 :=
  ((hbxn 2).trans (congrArg (· * b) (hmodeq (show 5 * 2 ≡ 2 [MOD 8] by decide)))).symm
 have hxb : x * b * x⁻¹ = b * x ^ 4 := by
  have h1 : x * b = b * x ^ 5 := ((hbxn 5).trans (congrArg (· * b)
   ((hmodeq (show 5 * 5 ≡ 1 [MOD 8] by decide)).trans (pow_one x)))).symm
  exact mul_inv_eq_iff_eq_mul.mpr (by rw [mul_assoc, <- pow_succ]; exact h1)
 have hmy : e * x ^ 7 * x ^ 2 * (e * x ^ 7)⁻¹ = (x ^ 2)⁻¹ := by
  have h1 : e * x ^ 2 * e⁻¹ = x ^ 6 := by
   rw [hexn 2, mul_inv_cancel_right]; rcases hk₀ with rfl | rfl <;> exact hmodeq (by decide)
  calc e * x ^ 7 * x ^ 2 * (e * x ^ 7)⁻¹ = e * x ^ 2 * e⁻¹ := by group
   _ = (x ^ 2)⁻¹ := by
    rw [h1]; exact eq_inv_of_mul_eq_one_left (by rw [<- pow_add]; exact hx8)
 have hinvb : ∀ g ∈ Subgroup.centralizer ({b} : Set H), ∀ v ∈ ((act b).toMonoidHom.eqLocus (MonoidHom.id _)),
   act g v ∈ ((act b).toMonoidHom.eqLocus (MonoidHom.id _)) := fun g hg v hv => by
  change act b (act g v) = act g v
  rw [<- act_mul_apply, <- Subgroup.mem_centralizer_singleton_iff.mp hg, act_mul_apply,
   show act b v = v from hv]
 have hcen : ∀ {g : H}, g * b = b * g -> g ∈ Subgroup.centralizer ({b} : Set H) := fun hg =>
  Subgroup.mem_centralizer_singleton_iff.mpr hg
 obtain ⟨ρ, hρ⟩ : ∃ ρ : Subgroup.centralizer ({b} : Set H) →* MulAut (((act b).toMonoidHom.eqLocus (MonoidHom.id _))),
   ∀ (g : Subgroup.centralizer ({b} : Set H)) (v : ((act b).toMonoidHom.eqLocus (MonoidHom.id _))),
    ((ρ g v : ((act b).toMonoidHom.eqLocus (MonoidHom.id _))) : V) = act (g : H) (v : V) :=
  ⟨restrictAct act _ _ hinvb, fun g v => rfl⟩
 have : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
 have h5' : ∀ v : ((act b).toMonoidHom.eqLocus (MonoidHom.id _)), v ^ 5 = 1 := fun v =>
  Subtype.ext ((Subgroup.coe_pow _ _ _).trans (h5 _))
 have hD3 : ∀ g : H, g * b = b * g -> Nat.card (((act g).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act b).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) =
   Nat.card (((act g).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ ((act b).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) := fun g hg =>
  card_eigen_inf_fixed_two_eq act h5 hr hbb hg
 have hs₁ : ∀ u : ((act b).toMonoidHom.eqLocus (MonoidHom.id _)), ρ.range.subtype
   (ρ.rangeRestrict ⟨x ^ 2, hcen hyb⟩ * ρ.rangeRestrict ⟨x ^ 2, hcen hyb⟩) u = u⁻¹ :=
  fun u => by
   rw [<- map_mul]
   exact Subtype.ext ((hρ _ u).trans (by
    change act (x ^ 2 * x ^ 2) (u : V) = (u : V)⁻¹
    rw [<- pow_add, h.hneg]))
 have hsq : ∀ g : H, g * b = b * g -> ∀ v : V, act b v = v -> v ≠ 1 -> act g v = v ^ 2 →
   ∀ u : V, act b u = u -> act g (act g u) = u⁻¹ := by
  intro g hg v hv hv1 hgv; have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hge : ∀ (U : Subgroup V) (y : V), y ∈ U -> y ≠ 1 -> 5 ≤ Nat.card U :=
   fun U y hy hy1 => by
    have h := Subgroup.card_le_of_le (Subgroup.zpowers_le.mpr hy)
    rwa [Nat.card_zpowers, orderOf_eq_prime (h5 y) hy1] at h
  have ha2 := hge (((act g).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act b).toMonoidHom.eqLocus (MonoidHom.id _))) v (Subgroup.mem_inf.mpr ⟨hgv, hv⟩) hv1
  have ha3 : 5 ≤ Nat.card (((act g).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ ((act b).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) := by
   rw [<- hD3 g hg]; exact ha2
  have hdisj : Disjoint (((act g).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act b).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V)
    (((act g).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ ((act b).toMonoidHom.eqLocus (MonoidHom.id _))) := Subgroup.disjoint_def.mpr (fun {y} h2 h3 => by
   have h : y ^ 2 = y ^ 3 := (show act g y = y ^ 2 from (Subgroup.mem_inf.mp h2).1).symm.trans
    (Subgroup.mem_inf.mp h3).1
   exact mul_left_cancel (a := y ^ 2) (by rw [mul_one, <- pow_succ]; exact h.symm))
  have hbij := Function.Injective.bijective_of_nat_card_le
   (f := fun q : (((act g).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act b).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) ×
     (((act g).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ ((act b).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) =>
    (⟨q.1 * q.2, (((act b).toMonoidHom.eqLocus (MonoidHom.id _))).mul_mem (Subgroup.mem_inf.mp q.1.2).2
     (Subgroup.mem_inf.mp q.2.2).2⟩ : ((act b).toMonoidHom.eqLocus (MonoidHom.id _))))
   (fun q q' hq => Subgroup.mul_injective_of_disjoint hdisj (congrArg Subtype.val hq))
   (by
    rw [Nat.card_prod, h25]
    exact Nat.mul_le_mul ha2 ha3)
  intro u hu; obtain ⟨⟨a₂, a₃⟩, hq⟩ := hbij.2 ⟨u, hu⟩
  have hq' : (a₂ : V) * a₃ = u := congrArg Subtype.val hq
  have h2 : act g (a₂ : V) = (a₂ : V) ^ 2 := (Subgroup.mem_inf.mp a₂.2).1
  have h3 : act g (a₃ : V) = (a₃ : V) ^ 3 := (Subgroup.mem_inf.mp a₃.2).1
  rw [<- hq', map_mul, map_mul, h2, h3, map_pow, map_pow, h2, h3, <- pow_mul, <- pow_mul,
   mul_inv, inv_eq_pow_four (h5 _), inv_eq_pow_four (h5 _)]
  exact pow2_congr (h5 _) (h5 _) (by decide) (by decide)
 have hL : ∀ p : ρ.range, orderOf p ≠ 3 := fun p =>
  orderOf_ne_three_of_card_eq_twenty_five ρ.range.subtype
   (fun α hα => Subtype.ext (MulEquiv.ext hα)) h25 h5'
   (fun p hp hpd => (ModCfg.out h.cfg).2.2.1 p hp
    (hpd.trans ((Subgroup.card_range_dvd ρ).trans (Subgroup.card_subgroup_dvd_card _))))
   (fun α hα => by
    obtain ⟨g, rfl⟩ := ρ.rangeRestrict_surjective α
    have hg2 : ∀ v : V, act b v = v -> act (g : H) v = v ^ 2 := fun v hv =>
     (hρ g ⟨v, hv⟩).symm.trans (congrArg Subtype.val (hα ⟨v, hv⟩))
    have e2 : (((act (g : H)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act b).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) = ((act b).toMonoidHom.eqLocus (MonoidHom.id _)) :=
     inf_eq_right.mpr (fun v hv => hg2 v hv)
    have e3 : (((act (g : H)).toMonoidHom.eqLocus (powMonoidHom 3)) ⊓ ((act b).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) = ⊥ :=
     (Subgroup.eq_bot_iff_forall _).mpr (fun v hv => by
      have h1 : v ^ 2 = v ^ 3 := (hg2 v (Subgroup.mem_inf.mp hv).2).symm.trans
       (Subgroup.mem_inf.mp hv).1
      exact mul_left_cancel (a := v ^ 2) (by rw [mul_one, <- pow_succ]; exact h1.symm))
    have h1 := hD3 g (Subgroup.mem_centralizer_singleton_iff.mp g.2)
    rw [e2, e3, h25, Subgroup.card_bot] at h1
    omega)
   (fun v => by
    by_cases hv : v = 1
    ·exact ⟨_, hs₁, by rw [hv, map_one, one_pow]⟩
    ·obtain ⟨g, hg, hgv⟩ := ModCfg.exists_conj_pow_act_pow h.cfg (h := b) (v := (v : V))
      v.2 (k := 1) (Nat.coprime_one_left _) (l := 2) (by decide)
     rw [pow_one] at hg; have hgb : g * b = b * g := mul_inv_eq_iff_eq_mul.mp hg
     refine ⟨ρ.rangeRestrict ⟨g, hcen hgb⟩, fun u => ?_, Subtype.ext ((hρ _ v).trans hgv)⟩
     rw [<- map_mul]
     exact Subtype.ext ((hρ _ u).trans (by
      change act (g * g) (u : V) = (u : V)⁻¹; rw [act_mul_apply]
      exact hsq g hgb v v.2 (fun h0 => hv (Subtype.ext h0)) hgv u u.2)))
   (s₁ := ρ.rangeRestrict ⟨x ^ 2, hcen hyb⟩) (n := ρ.rangeRestrict ⟨e * x ^ 7, hcen hmb⟩) hs₁
   (by
    rw [<- map_inv, <- map_mul, <- map_mul, <- map_inv]
    exact congrArg _ (Subtype.ext hmy))
   (fun p hp => by
    obtain ⟨c₀, rfl⟩ := ρ.rangeRestrict_surjective p
    have hp3 : ρ.rangeRestrict c₀ ^ 3 = 1 := hp ▸ pow_orderOf_eq_one _
    obtain ⟨a, m', hm', hom⟩ := Nat.exists_eq_pow_mul_and_not_dvd
     (n := orderOf (c₀ : H)) (orderOf_pos _).ne' 3 (by norm_num)
    have hu3 : ((c₀ : H) ^ (m' * m')) ^ 3 ^ a = 1 := by
     rw [<- pow_mul, show m' * m' * 3 ^ a = 3 ^ a * m' * m' by ring, <- hom, pow_mul,
      pow_orderOf_eq_one, one_pow]
    obtain ⟨g, hgb, hgu⟩ := exists_commute_conj_inv_of_rational hr
     ((show Commute (c₀ : H) b from Subgroup.mem_centralizer_singleton_iff.mp c₀.2).pow_left
      (m' * m')) hu3 (b := 1) (by rw [pow_one]; exact h.hb)
    have hmod : m' * m' ≡ 1 [MOD 3] := by
     have h1 : m' % 3 = 1 ∨ m' % 3 = 2 := by omega
     unfold Nat.ModEq; rw [Nat.mul_mod]; rcases h1 with h1 | h1 <;> rw [h1]
    have hπ1 : ρ.rangeRestrict (c₀ ^ (m' * m')) = ρ.rangeRestrict c₀ := by
     rw [map_pow]; exact (pow_eq_pow_of_modEq_of_pow_eq_one hp3 hmod).trans (pow_one _)
    refine ⟨ρ.rangeRestrict ⟨g, hcen hgb⟩, ?_⟩
    rw [<- hπ1, <- map_inv, <- map_mul, <- map_mul, <- map_inv]
    exact congrArg _ (Subtype.ext hgu)) p
 have hLp : ∀ (j : ℕ) (z : ρ.range), z ^ 3 ^ j = 1 -> z = 1 := by
  intro j
  induction j with
  | zero =>
   intro z hz; rwa [pow_zero, pow_one] at hz
  | succ j ih =>
   intro z hz; have h3 : z ^ 3 = 1 := ih (z ^ 3) (by rw [<- pow_mul, <- pow_succ']; exact hz)
   by_contra hne; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
   exact hL z (orderOf_eq_prime h3 hne)
 have hker : ∀ c : H, c * b = b * c -> c ^ 3 ^ k = 1 -> ∀ v : V, act b v = v -> act c v = v := by
  intro c hc hc3 v hv
  have h1 : ρ.rangeRestrict ⟨c, hcen hc⟩ = 1 := hLp k _ (by
   rw [<- map_pow]
   exact (congrArg _ (Subtype.ext hc3)).trans (map_one _))
  exact (hρ ⟨c, hcen hc⟩ ⟨v, hv⟩).symm.trans
   (congrArg (fun α : ρ.range => (((α : MulAut (((act b).toMonoidHom.eqLocus (MonoidHom.id _)))) ⟨v, hv⟩ : ((act b).toMonoidHom.eqLocus (MonoidHom.id _))) : V))
    h1)
 have hu' : x⁻¹ * u * x⁻¹⁻¹ * b = b * (x⁻¹ * u * x⁻¹⁻¹) := by
  refine mul_inv_eq_iff_eq_mul.mp ?_
  calc x⁻¹ * u * x⁻¹⁻¹ * b * (x⁻¹ * u * x⁻¹⁻¹)⁻¹ = x⁻¹ * (u * (x * b * x⁻¹) * u⁻¹) * x := by
        group
   _ = x⁻¹ * (u * b * u⁻¹ * (u * x ^ 4 * u⁻¹)) * x := by
    rw [hxb]; group
   _ = x⁻¹ * (x * b * x⁻¹) * x := by rw [hub, mul_inv_cancel_right, htc u, hxb]
   _ = b := by group
 have hbx' : b * x⁻¹ = x⁻¹ * (b * x ^ 4) := by
  rw [<- hxb]; group
 refine ModCfg.injective h.cfg (MulEquiv.ext fun v => ?_)
 obtain ⟨a, c, ha, hc, rfl⟩ := exists_fixed_mul_inverted act h5 hbb v
 have hxc : act b (act x⁻¹ c) = act x⁻¹ c := by
  rw [<- act_mul_apply, hbx', act_mul_apply, act_mul_apply, h.hneg, map_inv (act b), hc,
   inv_inv]
 have h1 := hker _ hu' (by rw [conj_pow, hu, mul_one, mul_inv_cancel]) _ hxc
 rw [act_conj_apply] at h1; rw [act_one_apply, map_mul, hker u hub hu a ha, (act x⁻¹).injective h1]
theorem DPlus.eq_bot (h : DPlus (Cfg := Cfg) act x b e N) : N = ⊥ := by
 classical
 obtain ⟨hx8, htc, -, -, hbb, -, -, -⟩ := h.basic; have h5 := ModCfg.pow_five h.cfg
 have hr := ModCfg.isRational h.cfg; have hinj := ModCfg.injective h.cfg
 have hC := ModCfg.centralizer_eq_zpowers h.cfg h.hx
 have hconjN : ∀ n ∈ N, ∀ k : H, k * n * k⁻¹ ∈ N := fun n hn k =>
  Subgroup.Normal.conj_mem inferInstance n hn k
 have hN3 : ∀ n ∈ N, ∃ k : ℕ, n ^ 3 ^ k = 1 := fun n hn => by
  obtain ⟨k, hk⟩ := h.hN ⟨n, hn⟩; exact ⟨k, congrArg Subtype.val hk⟩
 have hmodeq : ∀ {i j : ℕ}, i ≡ j [MOD 8] -> x ^ i = x ^ j := fun hij =>
  pow_eq_pow_of_modEq_of_pow_eq_one hx8 hij
 have hcomm : ∀ g : H, g * x ^ 4 = x ^ 4 * g := fun g => mul_inv_eq_iff_eq_mul.mp (htc g)
 have hz2 : ∀ z m : H, m ∈ Subgroup.zpowers z -> z ^ 8 = 1 -> m ^ 2 ^ 3 = 1 := by
  intro z m hm hz; obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm; change (z ^ i) ^ (8 : ℕ) = 1
  rw [<- zpow_natCast, <- zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz, one_zpow]
 have hbN : ∀ n ∈ N, b * n * b⁻¹ = n⁻¹ := conj_eq_inv_of_commute_imp_eq_one N
  (fun n hn => hconjN n hn b) (fun n _ => by rw [hbb, one_mul, mul_one]) (fun n hn hbn => by
   obtain ⟨k, hk⟩ := hN3 n hn
   exact h.eq_one_of_commute_of_pow_three_pow hbn.symm hk)
 have hxb8 : (x * b) ^ 8 = 1 := by
  have h2 : x * b * (x * b) = x ^ 6 := by
   calc x * b * (x * b) = x * (b * x * b⁻¹) * (b * b) := by group
    _ = x ^ 6 := by rw [h.hbx, hbb, mul_one, <- pow_succ']
  rw [show 8 = 2 * 4 from rfl, pow_mul, pow_two, h2, <- pow_mul]
  exact (hmodeq (show 6 * 4 ≡ 0 [MOD 8] by decide)).trans (pow_zero x)
 have hyN0 : ∀ n ∈ N, x ^ 2 * n = n * x ^ 2 -> n = 1 := by
  intro n hn hyn; obtain ⟨k, hk⟩ := hN3 n hn
  have hxinv : ∀ m ∈ N ⊓ Subgroup.centralizer {x ^ 2}, x * m * x⁻¹ = m⁻¹ :=
   conj_eq_inv_of_commute_imp_eq_one (N ⊓ Subgroup.centralizer {x ^ 2})
    (fun m hm => Subgroup.mem_inf.mpr ⟨hconjN m (Subgroup.mem_inf.mp hm).1 x,
     Subgroup.mem_centralizer_singleton_iff.mpr
      ((((Commute.refl x).pow_right 2).mul_left (show Commute m (x ^ 2) from
       Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_inf.mp hm).2)).mul_left
       ((Commute.refl x).pow_right 2).inv_left).eq⟩)
    (fun m hm => by
     rw [<- pow_two]
     exact (Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_inf.mp hm).2).symm)
    (fun m hm hxm => by
     obtain ⟨j, hj⟩ := hN3 m (Subgroup.mem_inf.mp hm).1
     have hmem : m ∈ Subgroup.zpowers x := by
      rw [<- hC]; exact Subgroup.mem_centralizer_singleton_iff.mpr hxm.symm
     exact eq_one_of_two_pow_of_three_pow (hz2 x m hmem hx8) hj)
  have h1 := hxinv n (Subgroup.mem_inf.mpr
   ⟨hn, Subgroup.mem_centralizer_singleton_iff.mpr hyn.symm⟩)
  have h2 : x * b * n * (x * b)⁻¹ = n := by
   calc x * b * n * (x * b)⁻¹ = x * (b * n * b⁻¹) * x⁻¹ := by group
    _ = (x * n * x⁻¹)⁻¹ := by
     rw [hbN n hn]; group
    _ = n := by rw [h1, inv_inv]
  have hmem : n ∈ Subgroup.zpowers (x * b) := by
   rw [<- centralizer_mul_eq_zpowers_of_rational hr h.hx hC h.hb h.hbx]
   exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h2).symm
  exact eq_one_of_two_pow_of_three_pow (hz2 _ n hmem hxb8) hk
 have hyN : ∀ n ∈ N, x ^ 2 * n * (x ^ 2)⁻¹ = n⁻¹ := conj_eq_inv_of_commute_imp_eq_one N
  (fun n hn => hconjN n hn _) (fun n _ => by rw [<- pow_add]; exact (hcomm n).symm) hyN0
 have hcN : ∀ n ∈ N, x ^ 2 * b * n = n * (x ^ 2 * b) := fun n hn => by
  refine mul_inv_eq_iff_eq_mul.mp ?_
  calc x ^ 2 * b * n * (x ^ 2 * b)⁻¹ = x ^ 2 * (b * n * b⁻¹) * (x ^ 2)⁻¹ := by group
   _ = n := by rw [hbN n hn, hyN _ (N.inv_mem hn), inv_inv]
 obtain ⟨_, _, -, -, -, -, -, -, hww, -, -, -, -⟩ :=
  relations_of_involutions hx8 h.hb h.hbx h.he h.hebt h.hex
 have hss : ∀ v : V, act (x ^ 2 * b) (act (x ^ 2 * b) v) = v⁻¹ := fun v => by
  rw [<- act_mul_apply, hww, h.hneg]
 obtain ⟨hFI, hIF⟩ := h.act_swap
 have hV : Nat.card V = 625 := by
  have h1 := card_inf_fixed_mul_card_inf_inverted act h5 hbb ⊤ (fun v _ => Subgroup.mem_top _)
  rw [top_inf_eq, top_inf_eq, h.card_fixedOf_b, Subgroup.card_top] at h1
  have h2 : Nat.card (invertedOf act b) = Nat.card (((act b).toMonoidHom.eqLocus (MonoidHom.id _))) := le_antisymm
   (Nat.card_le_card_of_injective (fun v => (⟨act e v, hIF _ v.2⟩ : ((act b).toMonoidHom.eqLocus (MonoidHom.id _))))
    (fun v v' hv => Subtype.ext ((act e).injective (congrArg Subtype.val hv))))
   (Nat.card_le_card_of_injective (fun v => (⟨act e v, hFI _ v.2⟩ : invertedOf act b))
    (fun v v' hv => Subtype.ext ((act e).injective (congrArg Subtype.val hv))))
  rw [h2, h.card_fixedOf_b] at h1; exact h1.symm
 have hE : Nat.card (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2))) = 25 ∧
   Nat.card (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 3))) = 25 := by
  have h1 := card_eigen_mul_card_eigen h5 (e := act (x ^ 2 * b)) hss
  have h2 := card_eigen_two_eq_card_eigen_three act h5 hr (x ^ 2 * b); rw [hV, <- h2] at h1
  have h3 : Nat.card (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2))) = 25 :=
   Nat.mul_self_inj.mp (h1.trans (by norm_num))
  exact ⟨h3, h2 ▸ h3⟩
 have hd23 : ∀ (g : H) (v : V), v ∈ ((act g).toMonoidHom.eqLocus (powMonoidHom 2)) -> v ∈ ((act g).toMonoidHom.eqLocus (powMonoidHom 3)) -> v = 1 :=
  fun g v h2 h3 => by
   have h : v ^ 2 = v ^ 3 := (show act g v = v ^ 2 from h2).symm.trans h3
   exact mul_left_cancel (a := v ^ 2) (by rw [mul_one, <- pow_succ]; exact h.symm)
 have hNE : ∀ n ∈ N, ∀ (i : ℕ) (v : V), v ∈ ((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom i)) →
   act n v ∈ ((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom i)) := fun n hn i v hv => by
  change act (x ^ 2 * b) (act n v) = act n v ^ i
  rw [<- act_mul_apply, hcN n hn, act_mul_apply, show act (x ^ 2 * b) v = v ^ i from hv,
   map_pow]
 have hkey : ∀ n ∈ N, (∀ v ∈ ((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)), act n v = v) -> n = 1 := by
  intro n hn hn2
  have hsub : ((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)) ≤ ((act (n * (x ^ 2 * b))).toMonoidHom.eqLocus (powMonoidHom 2)) := fun v hv => by
   change act (n * (x ^ 2 * b)) v = v ^ 2
   rw [act_mul_apply, show act (x ^ 2 * b) v = v ^ 2 from hv, map_pow, hn2 v hv]
  have h2 := Subgroup.card_le_of_le hsub; rw [hE.1] at h2
  have h23 := card_eigen_two_eq_card_eigen_three act h5 hr (n * (x ^ 2 * b))
  have hle : Nat.card (((act (n * (x ^ 2 * b))).toMonoidHom.eqLocus (powMonoidHom 2))) *
    Nat.card (((act (n * (x ^ 2 * b))).toMonoidHom.eqLocus (powMonoidHom 3))) ≤ 625 := by
   rw [<- hV, <- Nat.card_prod]
   exact Nat.card_le_card_of_injective _ (Subgroup.mul_injective_of_disjoint
    (Subgroup.disjoint_def.mpr (fun {v} h2 h3 => hd23 _ v h2 h3)))
  have h3 : Nat.card (((act (n * (x ^ 2 * b))).toMonoidHom.eqLocus (powMonoidHom 3))) = 25 := by
   rw [<- h23] at hle ⊢
   exact le_antisymm (Nat.mul_self_le_mul_self_iff.mp (show _ ≤ 25 * 25 from hle)) h2
  have hsub3 : ∀ v ∈ ((act (n * (x ^ 2 * b))).toMonoidHom.eqLocus (powMonoidHom 3)),
    v ∈ ((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 3)) ∧ act n v = v := by
   intro v hv; obtain ⟨p, q, hp, hq, rfl⟩ := exists_two_three_decomposition h5 hss v
   have hv' : act n p ^ 2 * act n q ^ 3 = p ^ 3 * q ^ 3 := by
    have h1 : act (n * (x ^ 2 * b)) (p * q) = (p * q) ^ 3 := hv
    rwa [act_mul_apply, map_mul, hp, hq, map_mul, map_pow, map_pow, mul_pow] at h1
   rw [hn2 p hp] at hv'
   obtain ⟨h1, h2⟩ := eq_of_mul_eq_mul_of_disjoint (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)))
    (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 3))) (hd23 _) (Subgroup.pow_mem _ hp 2) (Subgroup.pow_mem _ hp 3)
    (Subgroup.pow_mem _ (hNE n hn 3 q hq) 3) (Subgroup.pow_mem _ hq 3) hv'
   have hp1 : p = 1 := mul_left_cancel (a := p ^ 2) (by rw [mul_one, <- pow_succ]; exact h1.symm)
   have hq1 : act n q = q := by
    calc act n q = act n q ^ 6 := (pow_six_eq_self (h5 _)).symm
     _ = (act n q ^ 3) ^ 2 := pow_mul _ 3 2
     _ = (q ^ 3) ^ 2 := by rw [h2]
     _ = q ^ 6 := (pow_mul q 3 2).symm
     _ = q := pow_six_eq_self (h5 q)
   rw [hp1, one_mul]; exact ⟨hq, hq1⟩
  have heq : ((act (n * (x ^ 2 * b))).toMonoidHom.eqLocus (powMonoidHom 3)) = ((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 3)) :=
   Subgroup.eq_of_le_of_card_ge (fun v hv => (hsub3 v hv).1) (by rw [hE.2, h3])
  refine hinj (MulEquiv.ext fun v => ?_)
  obtain ⟨p, q, hp, hq, rfl⟩ := exists_two_three_decomposition h5 hss v
  rw [act_one_apply, map_mul, hn2 p hp, (hsub3 q (by rw [heq]; exact hq)).2]
 have hfix : ∀ n ∈ N, ∀ v₀ ∈ ((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)), v₀ ≠ 1 -> act n v₀ = v₀ →
   ∀ v ∈ ((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)), act n v = v := by
  intro n hn v₀ hv₀ hv₀1 hnv₀; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hZ : IsPGroup 3 (Subgroup.zpowers n) := h.hN.to_le (Subgroup.zpowers_le.mpr hn)
  have hinvZ : ∀ g ∈ Subgroup.zpowers n, ∀ v ∈ ((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)),
    act g v ∈ ((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)) := fun g hg v hv =>
   hNE g (Subgroup.zpowers_le.mpr hn hg) 2 v hv
  let _ : MulAction (Subgroup.zpowers n) (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2))) :=
   MulAction.compHom _ (restrictAct act _ _ hinvZ)
  have key := hZ.card_modEq_card_fixedPoints (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)))
  have hF : Nat.card (MulAction.fixedPoints (Subgroup.zpowers n)
    (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)))) =
    Nat.card (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act n).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) :=
   Nat.card_congr
    {toFun := fun v => ⟨((v : ((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2))) : V), Subgroup.mem_inf.mpr
      ⟨(v : ((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2))).2,
       congrArg Subtype.val (v.2 ⟨n, Subgroup.mem_zpowers n⟩)⟩⟩
     invFun := fun v => ⟨⟨v, (Subgroup.mem_inf.mp v.2).1⟩, fun g => Subtype.ext
      ((Subgroup.zpowers_le (H := (Subgroup.comap act (MulAction.stabilizer (MulAut _) (v : V))))).mpr (Subgroup.mem_inf.mp v.2).2 g.2)⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }
  rw [hE.1, hF] at key
  have hdvd := Subgroup.card_dvd_of_le (inf_le_left :
   (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act n).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) ≤ ((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)))
  rw [hE.1] at hdvd
  have hge5 : 5 ≤ Nat.card (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act n).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) := by
   have h1 := Subgroup.card_le_of_le (Subgroup.zpowers_le.mpr (show v₀ ∈
    (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act n).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) from
    Subgroup.mem_inf.mpr ⟨hv₀, hnv₀⟩))
   rwa [Nat.card_zpowers, orderOf_eq_prime (h5 v₀) hv₀1] at h1
  obtain ⟨j, hj, hcard⟩ := (Nat.dvd_prime_pow (show Nat.Prime 5 by norm_num)).mp
   (show _ ∣ 5 ^ 2 from hdvd)
  have h25' : Nat.card (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act n).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) = 25 := by
   rw [hcard] at key hge5 ⊢
   unfold Nat.ModEq at key; interval_cases j
   ·norm_num at hge5
   ·norm_num at key
   ·norm_num
  have heq : (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act n).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) =
    ((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)) :=
   Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hE.1, h25'])
  intro v hv
  have hv' : v ∈ (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2)) ⊓ ((act n).toMonoidHom.eqLocus (MonoidHom.id _)) : Subgroup V) := by
   rw [heq]; exact hv
  exact (Subgroup.mem_inf.mp hv').2
 have hdvd := card_dvd_card_sub_one_of_free
  (restrictAct act N (((act (x ^ 2 * b)).toMonoidHom.eqLocus (powMonoidHom 2))) (fun n hn v hv => hNE n hn 2 v hv))
  (fun n v hv hnv => Subtype.ext (hkey n n.2 (hfix n n.2 v v.2
   (fun h0 => hv (Subtype.ext h0)) (congrArg Subtype.val hnv))))
 rw [hE.1] at hdvd; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 obtain ⟨k, hk⟩ := h.hN.exists_card_eq; rw [hk] at hdvd
 have hk1 : k ≤ 1 := by
  by_contra hne; exact absurd ((pow_dvd_pow 3 (show 2 ≤ k by omega)).trans hdvd) (by norm_num)
 by_contra hNbot
 have hk0 : k = 1 := by
  by_contra hne; rw [show k = 0 by omega, pow_zero] at hk
  exact hNbot (Subgroup.card_eq_one.mp hk)
 rw [hk0, pow_one] at hk
 obtain ⟨n, hn, hn1⟩ : ∃ n ∈ N, n ≠ 1 := by
  by_contra hno
  exact hNbot ((Subgroup.eq_bot_iff_forall N).mpr (fun n hn => by_contra fun h1 =>
   hno ⟨n, hn, h1⟩))
 have hn3 : n ^ 3 = 1 := by
  have h1 := pow_card_eq_one' (G := N) (x := ⟨n, hn⟩); rw [hk] at h1
  exact congrArg Subtype.val h1
 have hon : orderOf n = 3 := orderOf_eq_prime hn3 hn1
 have hzp : Subgroup.zpowers n = N := Subgroup.eq_of_le_of_card_ge
  (Subgroup.zpowers_le.mpr hn) (by rw [Nat.card_zpowers, hon, hk])
 have hxn : x * n * x⁻¹ ∈ Subgroup.zpowers n := by
  rw [hzp]; exact hconjN n hn x
 rw [mem_zpowers_iff_mem_range_orderOf, hon] at hxn; obtain ⟨i, hi, hxi⟩ := Finset.mem_image.mp hxn
 have hxi' : x * n * x⁻¹ = n ^ i := hxi.symm; have h2 := conj_pow_eq_pow_pow hxi' 2
 rw [hyN n hn] at h2; have h4 : n ^ (i ^ 2 + 1) = 1 := by rw [pow_succ, <- h2, inv_mul_cancel]
 have hd := orderOf_dvd_of_pow_eq_one h4; rw [hon] at hd; have hi3 := Finset.mem_range.mp hi
 interval_cases i <;> norm_num at hd
end DPlusFinal

theorem exists_conj_eq_of_inv_mul_mem {H : Type*} [Group H] {N : Subgroup H} (hN : IsPGroup 3 N)
  {b c : H} (hbb : b * b = 1) (hcc : c * c = 1) (hm : b⁻¹ * c ∈ N) :
  ∃ n ∈ N, c = n * b * n⁻¹ := by
 have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_left hbb
 obtain ⟨m, hmd⟩ : ∃ m : H, m = b⁻¹ * c := ⟨_, rfl⟩; rw [<- hmd] at hm
 have hbmc : b * m = c := by rw [hmd, mul_inv_cancel_left]
 have hbm : b * m * b⁻¹ = m⁻¹ := by
  rw [hbinv]; refine eq_inv_of_mul_eq_one_left ?_
  calc b * m * b * m = b * m * (b * m) := by group
   _ = 1 := by rw [hbmc, hcc]
 obtain ⟨k, hk⟩ := hN ⟨m, hm⟩; have hk' : m ^ 3 ^ k = 1 := congrArg Subtype.val hk
 obtain ⟨j, hj⟩ := Odd.pow (n := k) (show Odd 3 by decide)
 have hr2 : m ^ (j + 1) * m ^ (j + 1) = m := by
  rw [<- pow_add, show j + 1 + (j + 1) = 2 * j + 1 + 1 by ring, <- hj, pow_succ, hk', one_mul]
 have hbr : b * m ^ (j + 1) * b = (m ^ (j + 1))⁻¹ := by
  have h1 : b * m ^ (j + 1) * b⁻¹ = (m ^ (j + 1))⁻¹ := by rw [<- conj_pow, hbm, inv_pow]
  rwa [hbinv] at h1
 have h1 : b⁻¹ * (m ^ (j + 1))⁻¹ * b = m ^ (j + 1) := by
  calc b⁻¹ * (m ^ (j + 1))⁻¹ * b = (b⁻¹ * m ^ (j + 1) * b)⁻¹ := by group
   _ = m ^ (j + 1) := by rw [hbinv, hbr, inv_inv]
 refine ⟨(m ^ (j + 1))⁻¹, N.inv_mem (N.pow_mem hm _), ?_⟩; symm
 calc (m ^ (j + 1))⁻¹ * b * (m ^ (j + 1))⁻¹⁻¹
   = b * (b⁻¹ * (m ^ (j + 1))⁻¹ * b) * m ^ (j + 1) := by group
  _ = c := by rw [h1, mul_assoc, hr2, hbmc]
theorem isPGroup_two_of_normal_four_mod_three {H : Type} [Group H] [Finite H] {V : Type}
  [CommGroup V] [Finite V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x)
  (hx : orderOf x = 8) (hneg : ∀ v : V, act (x ^ 4) v = v⁻¹) {b : H} (hb : b ^ 2 = 1)
  (hbx : b * x * b⁻¹ = x ^ 5) (N : Subgroup H) [N.Normal] (hN : IsPGroup 3 N)
  (hAN : ∀ g : H, b⁻¹ * (g * b * g⁻¹) ∈ N ∨ (b * x ^ 4)⁻¹ * (g * b * g⁻¹) ∈ N) :
  IsPGroup 2 H ∧ N = ⊥ := by
 classical
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 have hbb : b * b = 1 := by
  rw [<- pow_two]; exact hb
 have hbt : b * x ^ 4 * (b * x ^ 4) = 1 := by
  have h1 : b * x ^ 4 * b⁻¹ = x ^ 4 := by
   rw [<- conj_pow, hbx, <- pow_mul]
   exact pow_eq_pow_of_modEq_of_pow_eq_one hx8 (show 5 * 4 ≡ 4 [MOD 8] by decide)
  calc b * x ^ 4 * (b * x ^ 4) = b * x ^ 4 * b⁻¹ * (b * b) * x ^ 4 := by group
   _ = 1 := by
    rw [h1, hbb, mul_one, <- pow_add]; exact hx8
 have hAN : ∀ g : H, ∃ n ∈ N, g * b * g⁻¹ = n * b * n⁻¹ ∨
   g * b * g⁻¹ = n * (b * x ^ 4) * n⁻¹ := fun g => by
  have hcc : g * b * g⁻¹ * (g * b * g⁻¹) = 1 := by
   calc g * b * g⁻¹ * (g * b * g⁻¹) = g * (b * b) * g⁻¹ := by group
    _ = 1 := by rw [hbb, mul_one, mul_inv_cancel]
  rcases hAN g with h0 | h0
  ·obtain ⟨n, hn, h1⟩ := exists_conj_eq_of_inv_mul_mem hN hbb hcc h0
   exact ⟨n, hn, Or.inl h1⟩
  ·obtain ⟨n, hn, h1⟩ := exists_conj_eq_of_inv_mul_mem hN hbt hcc h0
   exact ⟨n, hn, Or.inr h1⟩
 obtain ⟨e, he, hebt, hex⟩ := exists_involution_conj_mul_pow_four hx
  (ModCfg.centralizer_eq_zpowers hcfg hx) (ModCfg.isRational hcfg x 3 (by rw [hx]; decide))
  hb hbx
 have h : DPlus (Cfg := Cfg) act x b e N := ⟨hcfg, hx, hneg, hb, hbx, he, hebt, hex, hN, hAN⟩
 have hbot := h.eq_bot
 refine ⟨isPGroup_two_of_not_three_dvd (ModCfg.out hcfg).2.2.1 (fun h3 => ?_), hbot⟩
 obtain ⟨-, htc, htt, ht1, -, -, -, -⟩ := h.basic; have : Fintype H := Fintype.ofFinite H
 have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3
  (show 3 ∣ Fintype.card H by rw [<- Nat.card_eq_fintype_card]; exact h3)
 have hu3 : u ^ 3 = 1 := hu ▸ pow_orderOf_eq_one u
 have hu1 : u ≠ 1 := fun h0 => by
  rw [h0, orderOf_one] at hu; omega
 have hub : u * b = b * u := by
  obtain ⟨n, hn, hg | hg⟩ := hAN u
  ·rw [hbot, Subgroup.mem_bot] at hn
   rw [hn, one_mul, inv_one, mul_one] at hg; exact mul_inv_eq_iff_eq_mul.mp hg
  ·exfalso
   rw [hbot, Subgroup.mem_bot] at hn; rw [hn, one_mul, inv_one, mul_one] at hg
   have h2 : u * u * b * (u * u)⁻¹ = b := by
    calc u * u * b * (u * u)⁻¹ = u * (u * b * u⁻¹) * u⁻¹ := by group
     _ = u * (b * x ^ 4) * u⁻¹ := by rw [hg]
     _ = u * b * u⁻¹ * (u * x ^ 4 * u⁻¹) := by group
     _ = b := by rw [hg, htc u, mul_assoc, htt, mul_one]
   have h4 : u = u * u * (u * u) := by
    rw [<- pow_two, <- pow_two, <- pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, hu3, one_mul]
   have hc0 : Commute (u * u) b := mul_inv_eq_iff_eq_mul.mp h2; have hc := hc0.mul_left hc0
   rw [<- h4] at hc; have h6 : b * x ^ 4 = b := by rw [<- hg, hc.eq, mul_inv_cancel_right]
   exact ht1 (mul_left_cancel (a := b) (by rw [h6, mul_one]))
 exact hu1 (h.eq_one_of_commute_of_pow_three_pow hub (k := 1) (by rw [pow_one]; exact hu3))
end M8D

-- ===== FlatStep1 =====

/-- `FlatH1` holds: `M8Two.lean` (the 2-group case), `TCentral.lean` and `M8D.lean`. -/
theorem flatStep1 : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.H1 := by
 intro G _ _ _ h hs h3600 x hc H _ _ π hπ hprimes V _ _ act hinj h5 hfpf hRAT hirr h8
 obtain ⟨C₀, hC₀⟩ := cfg_exists; have : Fact _ := ⟨hC₀⟩
 have hsol : Group.IsSolvable H := Group.isSolvable_of_surjective hπ
 have hM := modCfg_of_surjective (Cfg := C₀) h hs h3600 x hc H π hπ hprimes V act hinj h5 hfpf hRAT
  (by intro e; rw [e, orderOf_one] at h8; omega)
 obtain ⟨hcen, hneg⟩ := ModCfg.pow_four_central_and_act_inv hM h8 hirr
 exact ⟨by_contra fun h3 => false_of_modCfg_orderOf_eq_eight_of_isPGroup hM h8 h3, hcen, hneg,
  fun b hb hbx N hNn hN hAN =>
   (isPGroup_two_of_normal_four_mod_three hM h8 hneg hb hbx N hN hAN).1⟩
end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.H1 :=
  OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.flatStep1
