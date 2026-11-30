import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2

/-!
# Reduction `R2.H3.R2.H1.R1`

`main : H1 → H2 → H3 → H4 → OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.H1`. Parts, in order: Prelude, MC, Counting, BR, Cfg, NC, CaseQ, Mod, ModTools, QR, Block, M8, PG, O8a, O8b, Roots, Top, Counting2, IrrS, M4, M8TwoC5, M8Two, O1, Red, M8D, Irr, Three, M4Three, M4Base3, TCentral, O8d, StepCommon, Cut8Defs, Cut8, Cut8Main.

The file has no definitions besides the hypotheses. The lemmas continue the module of `R2.H3.R2` in its
namespace: the module configuration is the component `Cfg.1` of the predicate variable `Cfg`, with
`Cfg_def` as there; `cut8_main` instantiates the lemmas with `cfg_exists`.
-/

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2_H1_R1

/-- Module side: under the hypotheses of the step, `x ^ 4` is central, acts as inversion, and a
normal 3-subgroup `N` with `A N` normal forces a 2-group (Theorem D⁺). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G],
    ConjugacyClassSizes.HasDistinctConjClassSizes (G := G) →
    (∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) → 3600 ∣ Nat.card G →
    ∀ x : G, Nat.card (Subgroup.centralizer ({x} : Set G)) = 8 →
    ∀ (H : Type) [Group H] [Finite H] (π : G →* H), Function.Surjective π →
      (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3) →
    ∀ (V : Type) [CommGroup V] [Finite V] (act : H →* MulAut V), Function.Injective act →
      (∀ v : V, v ^ 5 = 1) → (∀ v : V, act (π x) v = v → v = 1) →
      (∀ (h : H) (v : V), act h v = v → ∀ k : ℕ, k.Coprime (orderOf h) → ∀ l : ℕ, l.Coprime 5 →
        ∃ g : H, g * h * g⁻¹ = h ^ k ∧ act g v = v ^ l) →
      (∀ W : Subgroup V, (∀ (h : H) (w : V), w ∈ W → act h w ∈ W) → W = ⊥ ∨ W = ⊤) →
      orderOf (π x) = 8 →
      (∀ g : H, g * π x ^ 4 = π x ^ 4 * g) ∧ (∀ v : V, act (π x ^ 4) v = v⁻¹) ∧
      ∀ b : H, b ^ 2 = 1 → b * π x * b⁻¹ = π x ^ 5 → ∀ N : Subgroup H, N.Normal → IsPGroup 3 N →
        (∀ g : H, b⁻¹ * (g * b * g⁻¹) ∈ N ∨ (b * π x ^ 4)⁻¹ * (g * b * g⁻¹) ∈ N) → IsPGroup 2 H

/-- The interface theorem when `x ^ 2 ∈ O₂(K)` and, unless `x ∈ O₂(K)`, there is no extraspecial
shape. -/
def H2 : Prop :=
  ∀ (K : Type) [Group K] [Finite K] [Group.IsSolvable K] (y b : K),
    (∀ (h : K) (k : ℕ), k.Coprime (orderOf h) → IsConj h (h ^ k)) →
    (∀ p : ℕ, p.Prime → p ∣ Nat.card K → p = 2 ∨ p = 3) →
    Nat.card (Subgroup.centralizer ({y} : Set K)) ≤ 8 →
    (∀ (Q : Type) [Group Q] (f : K →* Q), Function.Surjective f → f y ≠ 1 → f y ∉ commutator Q) →
    orderOf y = 8 → (∀ g : K, g * y ^ 4 = y ^ 4 * g) →
    (∀ N : Subgroup K, N.Normal → IsPGroup 3 N → N = ⊥) →
    b ^ 2 = 1 → b * y * b⁻¹ = y ^ 5 →
    (∀ N : Subgroup K, N.Normal → IsPGroup 2 N → y ^ 4 ∈ N → ∀ e₁ e₂ : K, e₁ ∈ N → e₂ ∈ N →
      e₁ ^ 2 = 1 → e₂ ^ 2 = 1 → e₁ * e₂ = e₂ * e₁ → e₁ ≠ y ^ 4 →
      ∃ (F : Subgroup K) (g : K), F ≤ N ∧ y ^ 4 ∉ F ∧ e₁ ∈ F ∧ (e₂ ∈ F ∨ e₂ * y ^ 4 ∈ F) ∧
        (∃ k : ℕ, g ^ 2 ^ k = 1) ∧ (∀ f ∈ F, g * f * g⁻¹ ∈ F) ∧ g ^ 2 ∉ F) →
    (∃ N : Subgroup K, N.Normal ∧ IsPGroup 2 N ∧ y ^ 2 ∈ N) →
    ((∃ N : Subgroup K, N.Normal ∧ IsPGroup 2 N ∧ y ∈ N) ∨
      ¬ ∃ M : Subgroup K, M.Normal ∧ Nat.card M = 32 ∧ b ∈ M ∧ y ^ 2 ∈ M ∧
        (∀ m ∈ M, ∀ N : Subgroup K, N.Normal → IsPGroup 2 N → ∀ o ∈ N,
          o * m * o⁻¹ = m ∨ o * m * o⁻¹ = m * y ^ 4) ∧
        (∀ m ∈ M, m ^ 2 = 1 ∨ m ^ 2 = y ^ 4) ∧
        (∀ m ∈ M, (∀ n ∈ M, m * n = n * m) → m = 1 ∨ m = y ^ 4) ∧
        ∀ L : Subgroup K, L.Normal → b ∈ L → M ≤ L) →
    ∀ g : K, g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * y ^ 4

/-- The extraspecial shape is impossible when `x ∉ O₂(K)`. -/
def H3 : Prop :=
  ∀ (K : Type) [Group K] [Finite K] [Group.IsSolvable K] (y b : K),
    (∀ (h : K) (k : ℕ), k.Coprime (orderOf h) → IsConj h (h ^ k)) →
    (∀ p : ℕ, p.Prime → p ∣ Nat.card K → p = 2 ∨ p = 3) →
    Nat.card (Subgroup.centralizer ({y} : Set K)) ≤ 8 →
    (∀ (Q : Type) [Group Q] (f : K →* Q), Function.Surjective f → f y ≠ 1 → f y ∉ commutator Q) →
    orderOf y = 8 → (∀ g : K, g * y ^ 4 = y ^ 4 * g) →
    (∀ N : Subgroup K, N.Normal → IsPGroup 3 N → N = ⊥) →
    b ^ 2 = 1 → b * y * b⁻¹ = y ^ 5 →
    (∀ N : Subgroup K, N.Normal → IsPGroup 2 N → y ^ 4 ∈ N → ∀ e₁ e₂ : K, e₁ ∈ N → e₂ ∈ N →
      e₁ ^ 2 = 1 → e₂ ^ 2 = 1 → e₁ * e₂ = e₂ * e₁ → e₁ ≠ y ^ 4 →
      ∃ (F : Subgroup K) (g : K), F ≤ N ∧ y ^ 4 ∉ F ∧ e₁ ∈ F ∧ (e₂ ∈ F ∨ e₂ * y ^ 4 ∈ F) ∧
        (∃ k : ℕ, g ^ 2 ^ k = 1) ∧ (∀ f ∈ F, g * f * g⁻¹ ∈ F) ∧ g ^ 2 ∉ F) →
    (¬ ∃ N : Subgroup K, N.Normal ∧ IsPGroup 2 N ∧ y ∈ N) →
    ¬ ∃ M : Subgroup K, M.Normal ∧ Nat.card M = 32 ∧ b ∈ M ∧ y ^ 2 ∈ M ∧
      (∀ m ∈ M, ∀ N : Subgroup K, N.Normal → IsPGroup 2 N → ∀ o ∈ N,
        o * m * o⁻¹ = m ∨ o * m * o⁻¹ = m * y ^ 4) ∧
      (∀ m ∈ M, m ^ 2 = 1 ∨ m ^ 2 = y ^ 4) ∧
      (∀ m ∈ M, (∀ n ∈ M, m * n = n * m) → m = 1 ∨ m = y ^ 4) ∧
      ∀ L : Subgroup K, L.Normal → b ∈ L → M ≤ L

/-- The interface theorem when `x ^ 2 ∉ O₂(K)`. -/
def H4 : Prop :=
  ∀ (K : Type) [Group K] [Finite K] [Group.IsSolvable K] (y b : K),
    (∀ (h : K) (k : ℕ), k.Coprime (orderOf h) → IsConj h (h ^ k)) →
    (∀ p : ℕ, p.Prime → p ∣ Nat.card K → p = 2 ∨ p = 3) →
    Nat.card (Subgroup.centralizer ({y} : Set K)) ≤ 8 →
    (∀ (Q : Type) [Group Q] (f : K →* Q), Function.Surjective f → f y ≠ 1 → f y ∉ commutator Q) →
    orderOf y = 8 → (∀ g : K, g * y ^ 4 = y ^ 4 * g) →
    (∀ N : Subgroup K, N.Normal → IsPGroup 3 N → N = ⊥) →
    b ^ 2 = 1 → b * y * b⁻¹ = y ^ 5 →
    (¬ ∃ N : Subgroup K, N.Normal ∧ IsPGroup 2 N ∧ y ^ 2 ∈ N) →
    ∀ g : K, g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * y ^ 4

end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2_H1_R1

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
theorem mem_centralizer_quotient_of_coprime_prime {G : Type*} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] {p : ℕ} [hp : Fact p.Prime]
  (hcop : ¬ p ∣ Nat.card N) {x : G} (hx : orderOf x = p)
  {g : G} (hg : QuotientGroup.mk' N g ∈ Subgroup.centralizer ({QuotientGroup.mk' N x} : Set (G ⧸ N))) :
  ∃ n ∈ N, n * g ∈ Subgroup.centralizer ({x} : Set G) := by
 classical
 let q := QuotientGroup.mk' N
 have hgx_q : q (g * x * g⁻¹) = q x := by
  have hc := Subgroup.mem_centralizer_singleton_iff.mp hg; change q g * q x = q x * q g at hc
  rw [map_mul, map_mul, map_inv, hc, mul_inv_cancel_right]
 let X := Subgroup.zpowers x; let H := N ⊔ X
 have hNX : N ⊓ X = ⊥ := by
  apply eq_bot_iff.mpr; intro a ⟨haN, haX⟩
  have hdN : orderOf a ∣ Nat.card N := by
   have := orderOf_dvd_natCard (⟨a, haN⟩ : N); rwa [Subgroup.orderOf_mk] at this
  have hdX : orderOf a ∣ p := by
   have := orderOf_dvd_natCard (⟨a, haX⟩ : X)
   rwa [Subgroup.orderOf_mk, Nat.card_zpowers, hx] at this
  rcases (Nat.dvd_prime hp.out).mp hdX with h1 | hp'
  ·exact orderOf_eq_one_iff.mp h1
  ·exact (hcop (hp' ▸ hdN)).elim
 have hHcard : Nat.card H = Nat.card N * p := by
  have hd1 : Nat.card H ∣ Nat.card N * p := by
   simpa [X, Nat.card_zpowers, hx] using card_sup_dvd_mul_of_normal N X
  have hN_dvd : Nat.card N ∣ Nat.card H := Subgroup.card_dvd_of_le le_sup_left
  have hp_dvd : p ∣ Nat.card H := by
   have := Subgroup.card_dvd_of_le (le_sup_right : X ≤ H); rwa [Nat.card_zpowers, hx] at this
  have hcop' : (Nat.card N).Coprime p := (hp.out.coprime_iff_not_dvd.mpr hcop).symm
  have hd2 : Nat.card N * p ∣ Nat.card H := hcop'.mul_dvd_of_dvd_of_dvd hN_dvd hp_dvd
  exact Nat.dvd_antisymm hd1 hd2
 have hgx_mem : g * x * g⁻¹ ∈ H := by
  have hdiff : (g * x * g⁻¹) * x⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp (by
   change q ((g * x * g⁻¹) * x⁻¹) = 1
   rw [map_mul, map_inv, hgx_q, mul_inv_cancel])
  have heq : g * x * g⁻¹ = ((g * x * g⁻¹) * x⁻¹) * x := by group
  rw [heq]
  exact H.mul_mem (Subgroup.mem_sup_left hdiff) (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
 let xH : H := ⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩
 let yH : H := ⟨g * x * g⁻¹, hgx_mem⟩
 have hoxH : orderOf xH = p := (Subgroup.orderOf_mk _ _).trans hx
 have hoyH : orderOf yH = p := by
  rw [Subgroup.orderOf_mk]; exact ((MulAut.conj g).orderOf_eq x).trans hx
 have hpX : IsPGroup p (Subgroup.zpowers xH) :=
  IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hoxH, pow_one])
 have hpY : IsPGroup p (Subgroup.zpowers yH) :=
  IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hoyH, pow_one])
 obtain ⟨P1, hP1⟩ := hpX.exists_le_sylow; obtain ⟨P2, hP2⟩ := hpY.exists_le_sylow
 have hP1card : Nat.card (P1 : Subgroup H) = p := by
  obtain ⟨k, hk⟩ := P1.isPGroup'.exists_card_eq
  have hd : p ^ k ∣ Nat.card N * p := by
   rw [<- hHcard, <- hk]; exact P1.1.card_subgroup_dvd_card
  have hge : p ≤ p ^ k := by
   have := Subgroup.card_le_of_le hP1; rwa [Nat.card_zpowers, hoxH, hk] at this
  have hk0 : k ≠ 0 := by
   rintro rfl; rw [pow_zero] at hge; exact (hp.out.one_lt.not_ge hge)
  have hklt : k < 2 := by
   by_contra! h2
   have hp2 : p * p ∣ Nat.card N * p :=
    (show p * p ∣ p ^ k by rw [<- pow_two]; exact pow_dvd_pow p h2).trans hd
   exact hcop (Nat.dvd_of_mul_dvd_mul_right hp.out.pos hp2)
  rw [hk, show k = 1 by omega, pow_one]
 have hP1eq : (P1 : Subgroup H) = Subgroup.zpowers xH :=
  (Subgroup.eq_of_le_of_card_ge hP1 (by rw [Nat.card_zpowers, hoxH, hP1card])).symm
 obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H P2 P1
 have hy_in : h * yH * h⁻¹ ∈ Subgroup.zpowers xH := by
  rw [<- hP1eq]; have hyP2 : yH ∈ (P2 : Subgroup H) := hP2 (Subgroup.mem_zpowers yH)
  have hmem : h * yH * h⁻¹ ∈ ((h • P2 : Sylow p H) : Set H) := by
   rw [Sylow.coe_smul]; exact ⟨yH, hyP2, rfl⟩
  rwa [hh] at hmem
 obtain ⟨n, hnN, z, hzX, hnz⟩ := sup_eq_mul_of_normal N X h.2; obtain ⟨j, rfl⟩ := hzX
 let n' : G := (x ^ j)⁻¹ * n * x ^ j
 have hn'N : n' ∈ N := by
  simpa [n', inv_inv] using Subgroup.Normal.conj_mem ‹N.Normal› n hnN (x ^ j)⁻¹
 have hconj_X : n' * (g * x * g⁻¹) * n'⁻¹ ∈ X := by
  obtain ⟨i, hi⟩ := hy_in
  have hval : h.1 * (g * x * g⁻¹) * h.1⁻¹ = x ^ i := (congrArg Subtype.val hi).symm
  have heq : n' * (g * x * g⁻¹) * n'⁻¹ = (x ^ j)⁻¹ * (h.1 * (g * x * g⁻¹) * h.1⁻¹) * x ^ j := by
   dsimp [n']; rw [hnz]; group
  rw [heq, hval]
  have : (x ^ j)⁻¹ * x ^ i * x ^ j = x ^ i := by
   rw [<- zpow_neg, <- zpow_add, <- zpow_add]; congr 1; ring
  rw [this]; exact ⟨i, rfl⟩
 have hq_eq : q (n' * (g * x * g⁻¹) * n'⁻¹) = q x := by
  have hqn' : q n' = 1 := (QuotientGroup.eq_one_iff n').mpr hn'N
  rw [map_mul, map_mul, map_inv, hqn', one_mul, inv_one, mul_one, hgx_q]
 have heq_x : n' * (g * x * g⁻¹) * n'⁻¹ = x := by
  have hdiff : (n' * (g * x * g⁻¹) * n'⁻¹) * x⁻¹ ∈ N ⊓ X :=
   ⟨(QuotientGroup.eq_one_iff _).mp (by
    change q ((n' * (g * x * g⁻¹) * n'⁻¹) * x⁻¹) = 1
    rw [map_mul, map_inv, hq_eq, mul_inv_cancel]),
       X.mul_mem hconj_X (X.inv_mem (Subgroup.mem_zpowers x))⟩
  rw [hNX] at hdiff; exact mul_inv_eq_one.mp hdiff
 refine ⟨n', hn'N, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
 have h1 : (n' * g) * x * (n' * g)⁻¹ = x := by
  calc (n' * g) * x * (n' * g)⁻¹ = n' * (g * x * g⁻¹) * n'⁻¹ := by group
   _ = x := heq_x
 exact mul_inv_eq_iff_eq_mul.mp h1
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

-- ===== ModTools =====

section ModTools
theorem two_pow_modEq_two_pow_mod_four (n : ℕ) : 2 ^ n ≡ 2 ^ (n % 4) [MOD 5] := by
 have h1 : (2 ^ 4) ^ (n / 4) ≡ 1 ^ (n / 4) [MOD 5] := Nat.ModEq.pow _ (by decide)
 have h2 := h1.mul_right (2 ^ (n % 4))
 rw [one_pow, one_mul, <- pow_mul, <- pow_add, Nat.div_add_mod] at h2; exact h2
theorem exists_two_pow_orderOf_act_eq_sq {H : Type} [Group H] [Finite H] {V : Type}
  [CommGroup V] {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) {v : V}
  (hv : v ≠ 1) :
  ∃ g : H, (∃ a : ℕ, orderOf g = 2 ^ a) ∧ 4 ∣ orderOf g ∧ act g v = v ^ 2 := by
 obtain ⟨g₁, -, hg₁⟩ := ModCfg.exists_conj_pow_act_pow hcfg (h := 1) (v := v) (act_one_apply act v)
  (k := 1) (Nat.coprime_one_left _) (l := 2) (by decide)
 obtain ⟨a, m, hm, hom⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos g₁).ne'
 have hact : act (g₁ ^ m ^ 2) v = v ^ 2 := by
  rw [act_pow_eq act hg₁]; apply pow_eq_pow_of_modEq_of_pow_eq_one (ModCfg.pow_five hcfg v)
  have hmod : m ^ 2 % 4 = 1 := by
   obtain ⟨j, rfl⟩ := hm; have he : (2 * j + 1) ^ 2 = 4 * (j * j + j) + 1 := by ring
   rw [he]; exact Nat.mul_add_mod 4 (j * j + j) 1
  have h := two_pow_modEq_two_pow_mod_four (m ^ 2); rwa [hmod] at h
 have hpow : (g₁ ^ m ^ 2) ^ 2 ^ a = 1 := by
  rw [<- pow_mul]; apply orderOf_dvd_iff_pow_eq_one.mp; rw [hom]; exact ⟨m, by ring⟩
 obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hpow)
 exact ⟨g₁ ^ m ^ 2, ⟨b, hb⟩, four_dvd_orderOf_of_act_eq_sq act (ModCfg.pow_five hcfg v) hv hact, hact⟩
end ModTools

-- ===== PG =====

universe u
section TG0
end TG0

section PGroups
variable {H : Type*} [Group H] [Finite H]

end PGroups

-- ===== O8a =====

section O8a
theorem mem_of_sq_mem_of_pow_three {G : Type*} [Group G] {b : G} {k : ℕ} (hb : b ^ 3 ^ k = 1)
  (K : Subgroup G) (h : b ^ 2 ∈ K) : b ∈ K := by
 obtain ⟨m, hm⟩ : Odd (3 ^ k) := Odd.pow (by decide)
 have e : (b ^ 2) ^ (m + 1) = b := by
  rw [<- pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ, <- hm, hb, one_mul]
 rw [<- e]; exact K.pow_mem h _
theorem orderOf_mk_eq_eight_of_isPGroup_three {H : Type*} [Group H] {x : H} (hx : orderOf x = 8)
  (N : Subgroup H) [N.Normal] (hN : IsPGroup 3 N) : orderOf (QuotientGroup.mk' N x) = 8 := by
 have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
 refine orderOf_eq_prime_pow (p := 2) (n := 2) ?_ ?_
 ·intro e
  rw [<- map_pow] at e; have hmem : x ^ 2 ^ 2 ∈ N := (QuotientGroup.eq_one_iff _).mp e
  obtain ⟨k, hk⟩ := hN ⟨x ^ 2 ^ 2, hmem⟩
  have hk' : (x ^ 2 ^ 2) ^ 3 ^ k = 1 := congrArg Subtype.val hk
  have h1 := mem_of_sq_mem_of_pow_three hk' ⊥ (by
   rw [<- pow_mul]
   exact Subgroup.mem_bot.mpr hx8)
  have hd := orderOf_dvd_of_pow_eq_one (Subgroup.mem_bot.mp h1); rw [hx] at hd; omega
 ·rw [<- map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (by
   have e : x ^ 2 ^ (2 + 1) = 1 := hx8; rw [e]
   exact N.one_mem)
theorem mk_central_of_central {H : Type*} [Group H] (N : Subgroup H) [N.Normal] {t : H}
  (ht : ∀ g : H, g * t = t * g) (q : H ⧸ N) :
  q * QuotientGroup.mk' N t = QuotientGroup.mk' N t * q := by
 obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q; rw [<- map_mul, <- map_mul, ht g]
end O8a

-- ===== O8b =====

section O8b
variable {H : Type} [Group H] {x a : H}

end O8b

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

-- ===== M4 =====

section M4
variable {H : Type} [Group H] {V : Type} [CommGroup V] {act : H →* MulAut V} {x s : H}

end M4

-- ===== M8D =====

section M8D
section DPlus
variable {H V : Type} [Group H] [CommGroup V] {act : H →* MulAut V} {x b e : H}
  {N : Subgroup H}

end DPlus

section DPlusCount
variable {H V : Type} [Group H] [Finite H] [CommGroup V] [Finite V] {act : H →* MulAut V}
  {x b e : H} {N : Subgroup H} [N.Normal]

end DPlusCount

section DPlusFinal
variable {H V : Type} [Group H] [Finite H] [CommGroup V] [Finite V] {act : H →* MulAut V}
  {x b e : H} {N : Subgroup H} [N.Normal]

end DPlusFinal

end M8D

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
end Tools3

-- ===== M4Base3 =====

section Averaging
variable {H : Type*} [Group H] {V : Type*} [CommGroup V] {act : H →* MulAut V} {x : H}

end Averaging

section WeightVectors
variable {H : Type*} [Group H] {V : Type*} [CommGroup V]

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
section Core
universe v
variable {G : Type u} {V : Type v} [Group G] [CommGroup V] {ξ β : MulAut G} {ρ : G →* MulAut V}
  {X : MulAut V}

end Core

end TCentral

-- ===== Cut8Main =====

theorem cut8_dbl_quotient {H : Type} [Group H] [Finite H] {V : Type} [CommGroup V]
  {act : H →* MulAut V} {x : H} (hcfg : Cfg.1 H V act x) {t : H}
  (hneg : ∀ v : V, act t v = v⁻¹) (T : Subgroup H) [T.Normal] (hT : IsPGroup 3 T) :
  ∀ N : Subgroup (H ⧸ T), N.Normal -> IsPGroup 2 N -> QuotientGroup.mk' T t ∈ N →
   ∀ e₁ e₂ : H ⧸ T, e₁ ∈ N -> e₂ ∈ N -> e₁ ^ 2 = 1 -> e₂ ^ 2 = 1 -> e₁ * e₂ = e₂ * e₁ →
   e₁ ≠ QuotientGroup.mk' T t →
   ∃ (F : Subgroup (H ⧸ T)) (g : H ⧸ T), F ≤ N ∧ QuotientGroup.mk' T t ∉ F ∧ e₁ ∈ F ∧
    (e₂ ∈ F ∨ e₂ * QuotientGroup.mk' T t ∈ F) ∧ (∃ k : ℕ, g ^ 2 ^ k = 1) ∧
    (∀ f ∈ F, g * f * g⁻¹ ∈ F) ∧ g ^ 2 ∉ F := by
 classical
 have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 intro N hNn hN2 htN e₁ e₂ he₁N he₂N he₁2 he₂2 hcomm he₁t; have h5 := ModCfg.pow_five hcfg
 obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hT
 have hodd : ¬ 2 ∣ 3 ^ n := fun h2 =>
  absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2) (by decide)
 have hexp : ∀ τ ∈ T, τ ^ 3 ^ n = 1 := fun τ hτ => by
  have h1 := congrArg Subtype.val (pow_card_eq_one' (G := T) (x := ⟨τ, hτ⟩)); rwa [hn] at h1
 have hTinv : ∀ τ ∈ T, ∀ w : V, act τ w = w⁻¹ -> w = 1 := by
  intro τ hτ w h; have h1 := act_pow_eq_inv_of_odd act h hodd; rw [hexp τ hτ, act_one_apply] at h1
  exact eq_one_of_inv_eq_self_of_pow_five (h5 w) h1.symm
 obtain ⟨a₁, ha₁, ha₁2⟩ := exists_lift_pow_eq_one T hexp e₁ he₁2
  (Nat.Coprime.pow_right n (by decide))
 obtain ⟨v₁, hv₁, hv₁1⟩ : ∃ v : V, act a₁ v = v ∧ v ≠ 1 := by
  by_contra hcon
  push Not at hcon
  apply he₁t; rw [<- ha₁]; congr 1; apply ModCfg.injective hcfg; ext v
  rw [act_eq_inv_of_sq_eq_one act ha₁2 hcon v, hneg]
 obtain ⟨a₂, ha₂, ha₂2, ha₁₂⟩ : ∃ a₂ : H, QuotientGroup.mk' T a₂ = e₂ ∧ a₂ ^ 2 = 1 ∧
   a₁ * a₂ = a₂ * a₁ := by
  obtain ⟨c, hc, hca⟩ : ∃ c : H, QuotientGroup.mk' T c = e₂ ∧ a₁ * c = c * a₁ := by
   obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk'_surjective T e₂; by_cases h1 : a₁ = 1
   ·exact ⟨g₂, hg₂, by rw [h1, one_mul, mul_one]⟩
   ·have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨τ, hτ, hτc⟩ := mem_centralizer_quotient_of_coprime_prime T (hn ▸ hodd)
     (orderOf_eq_prime ha₁2 h1) (g := g₂) (by
      rw [ha₁, hg₂]
      exact Subgroup.mem_centralizer_singleton_iff.mpr hcomm.symm)
    refine ⟨τ * g₂, ?_, (Subgroup.mem_centralizer_singleton_iff.mp hτc).symm⟩
    have hτ1 : QuotientGroup.mk' T τ = 1 := (QuotientGroup.eq_one_iff τ).mpr hτ
    rw [map_mul, hτ1, one_mul, hg₂]
  refine ⟨c ^ 3 ^ n, ?_, ?_, (Commute.pow_right (show Commute a₁ c from hca) _).eq⟩
  ·obtain ⟨m, hm⟩ : Odd (3 ^ n) := Odd.pow (by decide)
   rw [map_pow, hc, hm, pow_succ, pow_mul, he₂2, one_pow, one_mul]
  ·rw [<- pow_mul, mul_comm, pow_mul]
   apply hexp; apply (QuotientGroup.eq_one_iff _).mp; change QuotientGroup.mk' T (c ^ 2) = 1
   rw [map_pow, hc]; exact he₂2
 obtain ⟨w, a₂', hw1, hw₁, hw₂, ha₂'⟩ : ∃ (w : V) (a₂' : H), w ≠ 1 ∧ act a₁ w = w ∧
   act a₂' w = w ∧ (QuotientGroup.mk' T a₂' = e₂ ∨
    QuotientGroup.mk' T a₂' = e₂ * QuotientGroup.mk' T t) := by
  by_cases hu : v₁ * act a₂ v₁ = 1
  ·refine ⟨v₁, a₂ * t, hv₁1, hv₁, ?_, Or.inr (by rw [map_mul, ha₂])⟩
   rw [act_mul_apply, hneg, map_inv, eq_inv_of_mul_eq_one_right hu, inv_inv]
  ·refine ⟨v₁ * act a₂ v₁, a₂, hu, ?_, ?_, Or.inl ha₂⟩
   ·rw [map_mul, hv₁, <- act_mul_apply, ha₁₂, act_mul_apply, hv₁]
   ·rw [map_mul, <- act_mul_apply, <- pow_two, ha₂2, act_one_apply, mul_comm]
 obtain ⟨g, ⟨k, hk⟩, -, hg⟩ := exists_two_pow_orderOf_act_eq_sq hcfg hw1
 obtain ⟨S, hS⟩ : ∃ S : Subgroup H, S = (Subgroup.comap act (MulAction.stabilizer (MulAut _) w)) ⊓ N.comap (QuotientGroup.mk' T) := ⟨_, rfl⟩
 have hSmem : ∀ s : H, s ∈ S ↔ act s w = w ∧ QuotientGroup.mk' T s ∈ N := fun s => by
  rw [hS]; rfl
 refine ⟨S.map (QuotientGroup.mk' T), QuotientGroup.mk' T g, ?_, ?_, ?_, ?_, ⟨k, ?_⟩, ?_, ?_⟩
 ·rintro _ ⟨s, hs, rfl⟩
  exact ((hSmem s).mp hs).2
 ·rintro ⟨s, hs, hst⟩
  have hτ : t⁻¹ * s ∈ T := QuotientGroup.eq.mp hst.symm; refine hw1 (hTinv _ hτ w ?_)
  rw [act_mul_apply, ((hSmem s).mp hs).1]; exact act_inv_apply_eq ((hneg w⁻¹).trans (inv_inv w))
 ·exact ⟨a₁, (hSmem a₁).mpr ⟨hw₁, ha₁ ▸ he₁N⟩, ha₁⟩
 ·rcases ha₂' with h | h
  ·exact Or.inl ⟨a₂', (hSmem a₂').mpr ⟨hw₂, h ▸ he₂N⟩, h⟩
  ·exact Or.inr ⟨a₂', (hSmem a₂').mpr ⟨hw₂, h ▸ N.mul_mem he₂N htN⟩, h⟩
 ·rw [<- map_pow, <- hk, pow_orderOf_eq_one, map_one]
 ·rintro _ ⟨s, hs, rfl⟩
  obtain ⟨hsw, hsN⟩ := (hSmem s).mp hs
  refine ⟨g * s * g⁻¹, (hSmem _).mpr ⟨?_, ?_⟩, by rw [map_mul, map_mul, map_inv]⟩
  ·have e : w ^ (2 * 3) = w ^ 5 * w := pow_succ w 5
   rw [act_mul_apply, act_mul_apply, act_inv_eq_cube_of_act_eq_sq (h5 w) hg, map_pow, hsw,
    map_pow, hg, <- pow_mul, e, h5 w, one_mul]
  ·rw [map_mul, map_mul, map_inv]
   exact hNn.conj_mem _ hsN _
 ·rintro ⟨s, hs, hsg⟩
  have hτ : (g ^ 2)⁻¹ * s ∈ T := QuotientGroup.eq.mp (by
   rw [<- map_pow] at hsg
   exact hsg.symm)
  refine hw1 (hTinv _ hτ w ?_); rw [act_mul_apply, ((hSmem s).mp hs).1]
  exact act_inv_apply_eq (by
   rw [map_inv, act_sq_eq_inv_of_act_eq_sq (h5 w) hg, inv_inv])
/-- **The cut.** `K1 → K2 → K3 → K4 → H1`, without definitions. -/
theorem cut8_main : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2_H1_R1.H1 -> OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2_H1_R1.H2 -> OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2_H1_R1.H3 -> OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2_H1_R1.H4 -> H1 := by
 intro k1 k2 k3 k4; obtain ⟨C₀, hC₀⟩ := cfg_exists; have : Fact _ := ⟨hC₀⟩
 intro G _ _ _ _ h _ hs h3600 x hc H _ _ π hπ hprimes V _ _ act hinj h5 hfpf hRAT hirr h8 h3
 classical
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
 have hsol : Group.IsSolvable H := Group.isSolvable_of_surjective hπ
 have h16 : 16 ∣ Nat.card G := Dvd.dvd.trans (by norm_num) h3600
 -- the module side
 obtain ⟨hcen, hneg, hXB⟩ := k1 G h hs h3600 x hc H π hπ hprimes V act hinj h5 hfpf hRAT hirr h8
 have hx1 : π x ≠ 1 := by
  intro e; rw [e, orderOf_one] at h8; omega
 have hM := modCfg_of_surjective (Cfg := C₀) h hs h3600 x hc H π hπ hprimes V act hinj h5 hfpf hRAT hx1
 -- the group-level clauses for `H`
 obtain ⟨-, hr, -, -, -, -, -, -, hc8, -, -, -⟩ := ModCfg.out hM
 have hcomm : ∀ (Q : Type) [Group Q] (f : H →* Q), Function.Surjective f -> f (π x) ≠ 1 →
   f (π x) ∉ commutator Q := fun Q _ f hf hfx =>
  map_not_mem_commutator h h16 hc (f.comp π) (hf.comp hπ) hfx
 have hC : Subgroup.centralizer ({π x} : Set H) = Subgroup.zpowers (π x) :=
  (Subgroup.eq_of_le_of_card_ge
   (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
   (by rw [Nat.card_zpowers, h8]; exact hc8)).symm
 obtain ⟨a, -, ha2, hax, -, -⟩ := exists_involution_conj_pow_five h8 hC
  (hr (π x) 5 (by rw [h8]; decide))
 -- the quotient by `O₃(H)`
 have hTn : ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)).Normal := normalPCore_normal 3
 have hT : IsPGroup 3 ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) := normalPCore_isPGroup 3
 have hbot : (sSup {N₉ : Subgroup (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H))) = ⊥ := normalPCore_quotient_eq_bot 3
 have q1 : ∀ (q : H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) (k : ℕ), k.Coprime (orderOf q) -> IsConj q (q ^ k) :=
  isRational_quotient hr ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H))
 have q2 : ∀ p : ℕ, p.Prime -> p ∣ Nat.card (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) -> p = 2 ∨ p = 3 :=
  fun p hp hd => hprimes p hp (hd.trans (Subgroup.card_quotient_dvd_card ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H))))
 have q3 : Nat.card (Subgroup.centralizer
   ({QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) (π x)} : Set (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)))) ≤ 8 := by
  let : Fintype H := Fintype.ofFinite H
  exact (card_centralizer_quotient_le ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) (π x)).trans hc8
 have q4 : ∀ (Q : Type) [Group Q] (f : H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H) →* Q), Function.Surjective f →
   f (QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) (π x)) ≠ 1 →
   f (QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) (π x)) ∉ commutator Q := fun Q _ f hf hne =>
  hcomm Q (f.comp (QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H))))
   (hf.comp (QuotientGroup.mk'_surjective ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)))) hne
 have q5 : orderOf (QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) (π x)) = 8 :=
  orderOf_mk_eq_eight_of_isPGroup_three h8 ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) hT
 have q6 : ∀ g : H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H), g * QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) (π x) ^ 4 =
   QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) (π x) ^ 4 * g := fun q => by
  rw [<- map_pow]
  exact mk_central_of_central ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) hcen q
 have q7 : ∀ N : Subgroup (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)), N.Normal -> IsPGroup 3 N -> N = ⊥ :=
  fun N hN hN3 => le_bot_iff.mp (hbot ▸ le_normalPCore hN hN3)
 have q8 : QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) a ^ 2 = 1 := by rw [<- map_pow, ha2, map_one]
 have q9 : QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) a * QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) (π x) *
   (QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) a)⁻¹ = QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) (π x) ^ 5 := by
  rw [<- map_inv, <- map_mul, <- map_mul, hax, map_pow]
 have qd := cut8_dbl_quotient hM hneg ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) hT
 rw [map_pow] at qd
 -- the interface from `K2`, `K3`, `K4`
 have hI : ∀ g : H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H),
   g * QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) a * g⁻¹ = QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) a ∨
   g * QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) a * g⁻¹ = QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) a *
    QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) (π x) ^ 4 := by
  intro g
  by_cases hy : ∃ N : Subgroup (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)), N.Normal ∧ IsPGroup 2 N ∧
    QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) (π x) ^ 2 ∈ N
  ·refine k2 _ _ _ q1 q2 q3 q4 q5 q6 q7 q8 q9 qd hy ?_ g
   by_cases hx : ∃ N : Subgroup (H ⧸ (sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)), N.Normal ∧ IsPGroup 2 N ∧
     QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) (π x) ∈ N
   ·exact Or.inl hx
   ·exact Or.inr (k3 _ _ _ q1 q2 q3 q4 q5 q6 q7 q8 q9 qd hx)
  ·exact k4 _ _ _ q1 q2 q3 q4 q5 q6 q7 q8 q9 hy g
 -- Theorem D⁺
 have hP := hXB a ha2 hax ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) hTn hT (fun g => by
  rcases hI (QuotientGroup.mk' ((sSup {N₉ : Subgroup H | N₉.Normal ∧ IsPGroup 3 N₉} : Subgroup H)) g) with h | h
  ·left
   apply QuotientGroup.eq.mp; exact h.symm
  ·right
   apply QuotientGroup.eq.mp; rw [<- map_pow] at h
   exact h.symm)
 obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP; rw [hk] at h3
 exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3) (by decide)
end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2_H1_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.H1 :=
  OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2.cut8_main

end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R2_H1_R1
