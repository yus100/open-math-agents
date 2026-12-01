import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# The trace expansion of a pair of binary forms

For a form (a, b) with a coprime to N the shifted theta series with shift u is the sum of
exp(2πi·z·k·f(y)/(a·N²)) over the points y of the plane congruent to u·(−b, a) modulo N, and these
classes together are the points with N ∣ a·y₁ + b·y₂. So the traced theta of a pair of forms is a
sum over pairs of points of the two lattices, each weighted by the number of root families t with
a′·x₂ = t·a·y₂ modulo every prime of N. On these points the value f(x)/a + 8·f′(y)/a′ is N² times a
natural number, and collecting the triples by that number gives the series.
-/

section
namespace TunnellTraceExpansion
open Complex
open scoped Classical UpperHalfPlane
noncomputable section

/- The form of a pair (a, b) and the weight of a point of the plane. -/
def form (N a : ℕ) (b : ℤ) (x : ℤ×ℤ) : ℤ := (a*x.1+b*x.2)^2+N*x.2^2

def wt (N a k : ℕ) (b : ℤ) (z : ℂ) (y : ℤ×ℤ) : ℂ :=
  Complex.exp (2*Real.pi*Complex.I*z*k*(form N a b y:ℂ)/(a*(N:ℂ)^2))

def term (N a k : ℕ) (b u : ℤ) (z : ℂ) (x : ℤ×ℤ) : ℂ :=
  Complex.exp (2*Real.pi*Complex.I*z*k*((a*x.1+b*x.2:ℤ)^2+(N:ℂ)*((x.2:ℂ)+(a:ℂ)*u/N)^2)/a)

def shiftPt (N a : ℕ) (b u : ℤ) (x : ℤ×ℤ) : ℤ×ℤ := (N*x.1-b*u,N*x.2+a*u)

lemma gauss_summable {τ : ℂ} (hτ : 0<τ.im) :
    Summable (fun n : ℤ => ‖Complex.exp (Real.pi*Complex.I*(n:ℂ)^2*τ)‖) := by
  refine (hasSum_jacobiTheta₂_term 0 hτ).summable.norm.congr (fun n => ?_)
  rw [jacobiTheta₂_term]
  congr 2
  ring

lemma wt_summable {N a k : ℕ} (hN : 0<N) (ha : 0<a) (hk : 0<k) (b : ℤ) {z : ℂ} (hz : 0<z.im) :
    Summable (fun y : ℤ×ℤ => ‖wt N a k b z y‖) := by
  have hN' : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have ha' : (0:ℝ)<a := Nat.cast_pos.mpr ha
  have hk' : (0:ℝ)<k := Nat.cast_pos.mpr hk
  let τ₁ : ℂ := ((2*(k:ℝ)/(a*(N:ℝ)^2):ℝ):ℂ)*z
  let τ₂ : ℂ := ((2*(k:ℝ)*N/(a*(N:ℝ)^2):ℝ):ℂ)*z
  have h₁ : 0<τ₁.im := by rw [Complex.im_ofReal_mul]; exact mul_pos (by positivity) hz
  have h₂ : 0<τ₂.im := by rw [Complex.im_ofReal_mul]; exact mul_pos (by positivity) hz
  have H := (gauss_summable h₁).mul_of_nonneg (gauss_summable h₂) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)
  let φ (y : ℤ×ℤ) : ℤ×ℤ := (a*y.1+b*y.2,y.2)
  have hφ : Function.Injective φ := by
    rintro ⟨x₁,x₂⟩ ⟨y₁,y₂⟩ h
    simp only [φ,Prod.mk.injEq] at h
    obtain ⟨h1,rfl⟩ := h
    have e : (a:ℤ)*x₁=a*y₁ := by linarith
    rw [mul_left_cancel₀ (by exact_mod_cast ha.ne' : (a:ℤ)≠0) e]
  refine (H.comp_injective hφ).congr (fun y => ?_)
  simp only [Function.comp_apply,φ]
  rw [←norm_mul,←Complex.exp_add,wt,form]
  congr 2
  simp only [τ₁,τ₂]
  push_cast
  ring

lemma shift_injective {N : ℕ} (hN : 0<N) (a : ℕ) (b u : ℤ) :
    Function.Injective (shiftPt N a b u) := by
  rintro ⟨x₁,x₂⟩ ⟨y₁,y₂⟩ h
  simp only [shiftPt,Prod.mk.injEq] at h
  have hN' : (N:ℤ)≠0 := by exact_mod_cast hN.ne'
  rw [mul_left_cancel₀ hN' (by linarith [h.1] : (N:ℤ)*x₁=N*y₁),
    mul_left_cancel₀ hN' (by linarith [h.2] : (N:ℤ)*x₂=N*y₂)]

lemma term_eq {N a k : ℕ} (hN : 0<N) (ha : 0<a) (b u : ℤ) (z : ℂ) (x : ℤ×ℤ) :
    term N a k b u z x=wt N a k b z (shiftPt N a b u x) := by
  have hN' : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  have ha' : (a:ℂ)≠0 := by exact_mod_cast ha.ne'
  unfold term wt form shiftPt
  congr 1
  push_cast
  field_simp
  ring

/- The class of the plane modulo N attached to a residue w. -/
def inCls (N a : ℕ) (b : ℤ) (w : ZMod N) (y : ℤ×ℤ) : Prop :=
  (y.1:ZMod N)= -(b:ZMod N)*w ∧ (y.2:ZMod N)=(a:ZMod N)*w

def ind (N a k : ℕ) (b : ℤ) (w : ZMod N) (z : ℂ) (y : ℤ×ℤ) : ℂ :=
  if inCls N a b w y then wt N a k b z y else 0

lemma R_hasSum {N a k : ℕ} [NeZero N] (ha : 0<a) (hk : 0<k) (b : ℤ) (w : ZMod N) {z : ℂ}
    (hz : 0<z.im) :
    HasSum (ind N a k b w z) (∑' x : ℤ×ℤ, term N a k b (w.val:ℤ) z x) := by
  have hN : 0<N := NeZero.pos N
  obtain ⟨u,hu⟩ : ∃ u : ℤ, u=(w.val:ℤ) := ⟨_,rfl⟩
  have hw : (u:ZMod N)=w := by rw [hu,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [←hu]
  have hinj := shift_injective hN a b u
  have hsum : Summable (term N a k b u z) := by
    apply Summable.of_norm
    exact ((wt_summable hN ha hk b hz).comp_injective hinj).congr
      (fun x => by rw [term_eq hN ha]; rfl)
  apply (hinj.hasSum_iff ?_).mp
  · apply hsum.hasSum.congr_fun
    intro x
    have hc : inCls N a b w (shiftPt N a b u x) := by
      constructor
      · simp only [shiftPt]; push_cast; rw [hw,ZMod.natCast_self]; ring
      · simp only [shiftPt]; push_cast; rw [hw,ZMod.natCast_self]; ring
    simp only [Function.comp_apply,ind,if_pos hc,term_eq hN ha]
  · intro y hy
    unfold ind
    rw [if_neg]
    rintro ⟨h1,h2⟩
    apply hy
    have d1 : (N:ℤ)∣y.1+b*u := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast; rw [hw,h1]; ring
    have d2 : (N:ℤ)∣y.2-a*u := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast; rw [hw,h2]; ring
    obtain ⟨x₁,e1⟩ := d1
    obtain ⟨x₂,e2⟩ := d2
    exact ⟨(x₁,x₂),Prod.ext (by simp only [shiftPt]; linarith) (by simp only [shiftPt]; linarith)⟩

lemma K_hasSum {N a₁ a₂ : ℕ} [NeZero N] (h₁ : 0<a₁) (h₂ : 0<a₂) (b₁ b₂ : ℤ)
    (w : ZMod N×ZMod N) {z : ℂ} (hz : 0<z.im) :
    HasSum (fun p : (ℤ×ℤ)×(ℤ×ℤ) => ind N a₁ 1 b₁ w.1 z p.1*ind N a₂ 8 b₂ w.2 z p.2)
      ((∑' x : ℤ×ℤ, term N a₁ 1 b₁ (w.1.val:ℤ) z x)*
        (∑' x : ℤ×ℤ, term N a₂ 8 b₂ (w.2.val:ℤ) z x)) := by
  have A := R_hasSum (k:=1) h₁ one_pos b₁ w.1 hz
  have B := R_hasSum (k:=8) h₂ (by norm_num) b₂ w.2 hz
  exact A.mul B (summable_mul_of_summable_norm A.summable.norm B.summable.norm)

lemma inCls_iff {N a : ℕ} [NeZero N] (c : a.Coprime N) (b : ℤ) (w : ZMod N) (y : ℤ×ℤ) :
    inCls N a b w y ↔ (N:ℤ)∣a*y.1+b*y.2 ∧ (a:ZMod N)*w=(y.2:ZMod N) := by
  have hu : IsUnit (a:ZMod N) := (ZMod.isUnit_iff_coprime a N).mpr c
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold inCls
  push_cast
  constructor
  · rintro ⟨h1,h2⟩; exact ⟨by rw [h1,h2]; ring,h2.symm⟩
  · rintro ⟨h1,h2⟩
    refine ⟨hu.mul_left_cancel ?_,h2.symm⟩
    rw [←h2] at h1
    linear_combination h1

/- Root families modulo the primes of N. -/
abbrev TT (N : ℕ) := (p : ↥N.primeFactors) → ZMod p.val

instance prime {N : ℕ} (p : ↥N.primeFactors) : Fact p.val.Prime :=
  ⟨Nat.prime_of_mem_primeFactors p.property⟩

instance nonzero {N : ℕ} (p : ↥N.primeFactors) : NeZero p.val :=
  ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩

def cond (N a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (x y : ℤ×ℤ) (t : TT N) : Prop :=
  (N:ℤ)∣a₁*x.1+b₁*x.2 ∧ (N:ℤ)∣a₂*y.1+b₂*y.2 ∧
    ∀ p, (a₁:ZMod p.val)*t p^2= -8*a₂ ∧ (a₂:ZMod p.val)*x.2=t p*a₁*y.2

lemma unit_at {N a : ℕ} (c : a.Coprime N) (p : ↥N.primeFactors) : (a:ZMod p.val)≠0 := by
  intro h
  have hp := Nat.prime_of_mem_primeFactors p.property
  have h1 := (ZMod.natCast_eq_zero_iff a p.val).mp h
  have h2 := Nat.dvd_gcd h1 (Nat.dvd_of_mem_primeFactors p.property)
  rw [Nat.Coprime.gcd_eq_one c] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h2)

lemma line_iff {N a₁ a₂ : ℕ} [NeZero N] (c₁ : a₁.Coprime N) (c₂ : a₂.Coprime N)
    (p : ↥N.primeFactors) (w : ZMod N×ZMod N) (x₂ y₂ : ℤ)
    (e₁ : (a₁:ZMod N)*w.1=(x₂:ZMod N)) (e₂ : (a₂:ZMod N)*w.2=(y₂:ZMod N)) (t : ZMod p.val) :
    ((w.1.val:ℕ):ZMod p.val)=t*((w.2.val:ℕ):ZMod p.val) ↔
      (a₂:ZMod p.val)*(x₂:ZMod p.val)=t*a₁*y₂ := by
  let φ := ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val)
  have hv (v : ZMod N) : ((v.val:ℕ):ZMod p.val)=φ v := by
    rw [ZMod.natCast_val,ZMod.castHom_apply]
  have f₁ : (a₁:ZMod p.val)*φ w.1=(x₂:ZMod p.val) := by simpa using congrArg φ e₁
  have f₂ : (a₂:ZMod p.val)*φ w.2=(y₂:ZMod p.val) := by simpa using congrArg φ e₂
  have n₁ := unit_at c₁ p
  have n₂ := unit_at c₂ p
  rw [hv,hv,←f₁,←f₂]
  constructor
  · intro h; rw [h]; ring
  · intro h
    apply mul_left_cancel₀ (mul_ne_zero n₁ n₂)
    linear_combination h

/- The weighted sum over the residues collapses to the number of root families of a pair. -/
lemma collapse {N a₁ a₂ : ℕ} [NeZero N] (c₁ : a₁.Coprime N) (c₂ : a₂.Coprime N) (b₁ b₂ : ℤ)
    (z : ℂ) (p : (ℤ×ℤ)×(ℤ×ℤ)) :
    ∑ w : ZMod N×ZMod N, (∏ p : ↥N.primeFactors, (Nat.card {t : ZMod p.val //
        (a₁:ZMod p.val)*t^2= -8*a₂ ∧ (w.1.val:ZMod p.val)=t*w.2.val}:ℂ))*
        (ind N a₁ 1 b₁ w.1 z p.1*ind N a₂ 8 b₂ w.2 z p.2) =
      (Nat.card {t : TT N // cond N a₁ a₂ b₁ b₂ p.1 p.2 t}:ℂ)*
        (wt N a₁ 1 b₁ z p.1*wt N a₂ 8 b₂ z p.2) := by
  obtain ⟨x,y⟩ := p
  have hu₁ : IsUnit (a₁:ZMod N) := (ZMod.isUnit_iff_coprime a₁ N).mpr c₁
  have hu₂ : IsUnit (a₂:ZMod N) := (ZMod.isUnit_iff_coprime a₂ N).mpr c₂
  by_cases hd : (N:ℤ)∣a₁*x.1+b₁*x.2 ∧ (N:ℤ)∣a₂*y.1+b₂*y.2
  · obtain ⟨v₁,hv₁⟩ := hu₁.exists_right_inv
    obtain ⟨v₂,hv₂⟩ := hu₂.exists_right_inv
    let w₀ : ZMod N×ZMod N := (v₁*x.2,v₂*y.2)
    have e₁ : (a₁:ZMod N)*w₀.1=(x.2:ZMod N) := by
      simp only [w₀]; rw [←mul_assoc,hv₁,one_mul]
    have e₂ : (a₂:ZMod N)*w₀.2=(y.2:ZMod N) := by
      simp only [w₀]; rw [←mul_assoc,hv₂,one_mul]
    rw [Finset.sum_eq_single w₀]
    · have i₁ : inCls N a₁ b₁ w₀.1 x := (inCls_iff c₁ b₁ _ _).mpr ⟨hd.1,e₁⟩
      have i₂ : inCls N a₂ b₂ w₀.2 y := (inCls_iff c₂ b₂ _ _).mpr ⟨hd.2,e₂⟩
      have hc : (∏ p : ↥N.primeFactors, Nat.card {t : ZMod p.val //
          (a₁:ZMod p.val)*t^2= -8*a₂ ∧ ((w₀.1.val:ℕ):ZMod p.val)=t*((w₀.2.val:ℕ):ZMod p.val)})=
          Nat.card {t : TT N // cond N a₁ a₂ b₁ b₂ x y t} := by
        rw [←Nat.card_pi]
        refine Nat.card_congr (Equiv.subtypePiEquivPi.symm.trans
          (Equiv.subtypeEquivRight (fun t => ?_)))
        unfold cond
        constructor
        · intro h
          exact ⟨hd.1,hd.2,fun p =>
            ⟨(h p).1,(line_iff c₁ c₂ p w₀ x.2 y.2 e₁ e₂ (t p)).mp (h p).2⟩⟩
        · intro h p
          exact ⟨(h.2.2 p).1,(line_iff c₁ c₂ p w₀ x.2 y.2 e₁ e₂ (t p)).mpr (h.2.2 p).2⟩
      simp only [ind,if_pos i₁,if_pos i₂]
      rw [←Nat.cast_prod,hc]
    · intro w _ hw
      have hn : ¬(inCls N a₁ b₁ w.1 x ∧ inCls N a₂ b₂ w.2 y) := by
        rintro ⟨j₁,j₂⟩
        apply hw
        have k₁ := ((inCls_iff c₁ b₁ _ _).mp j₁).2
        have k₂ := ((inCls_iff c₂ b₂ _ _).mp j₂).2
        exact Prod.ext (hu₁.mul_left_cancel (k₁.trans e₁.symm))
          (hu₂.mul_left_cancel (k₂.trans e₂.symm))
      simp only [ind]
      by_cases j₁ : inCls N a₁ b₁ w.1 x
      · rw [if_neg (fun j₂ => hn ⟨j₁,j₂⟩),mul_zero,mul_zero]
      · rw [if_neg j₁,zero_mul,mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have he : IsEmpty {t : TT N // cond N a₁ a₂ b₁ b₂ x y t} :=
      ⟨fun t => hd ⟨t.property.1,t.property.2.1⟩⟩
    rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_mul]
    apply Finset.sum_eq_zero
    intro w _
    simp only [ind]
    by_cases j₁ : inCls N a₁ b₁ w.1 x
    · have j₂ : ¬inCls N a₂ b₂ w.2 y := fun j₂ =>
        hd ⟨((inCls_iff c₁ b₁ _ _).mp j₁).1,((inCls_iff c₂ b₂ _ _).mp j₂).1⟩
      rw [if_neg j₂,mul_zero,mul_zero]
    · rw [if_neg j₁,zero_mul,mul_zero]

/- The traced theta series of a pair of forms. -/
def Tf (N a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (z : ℂ) : ℂ := ∑' w : ZMod N×ZMod N,
  (∏ p : ↥N.primeFactors, (Nat.card {t : ZMod p.val //
    (a₁:ZMod p.val)*t^2= -8*a₂ ∧ (w.1.val:ZMod p.val)=t*w.2.val}:ℂ))*
    ((∑' x : ℤ×ℤ, term N a₁ 1 b₁ (w.1.val:ℤ) z x)*(∑' x : ℤ×ℤ, term N a₂ 8 b₂ (w.2.val:ℤ) z x))

lemma pairs_hasSum {N a₁ a₂ : ℕ} [NeZero N] (h₁ : 0<a₁) (h₂ : 0<a₂) (c₁ : a₁.Coprime N)
    (c₂ : a₂.Coprime N) (b₁ b₂ : ℤ) {z : ℂ} (hz : 0<z.im) :
    HasSum (fun p : (ℤ×ℤ)×(ℤ×ℤ) => (Nat.card {t : TT N // cond N a₁ a₂ b₁ b₂ p.1 p.2 t}:ℂ)*
      (wt N a₁ 1 b₁ z p.1*wt N a₂ 8 b₂ z p.2)) (Tf N a₁ a₂ b₁ b₂ z) := by
  unfold Tf
  rw [tsum_fintype]
  have H := hasSum_sum (s:=Finset.univ) (fun (w : ZMod N×ZMod N) _ =>
    (K_hasSum h₁ h₂ b₁ b₂ w hz).mul_left
      (∏ p : ↥N.primeFactors, (Nat.card {t : ZMod p.val //
        (a₁:ZMod p.val)*t^2= -8*a₂ ∧ (w.1.val:ZMod p.val)=t*w.2.val}:ℂ)))
  exact H.congr_fun (fun p => (collapse c₁ c₂ b₁ b₂ z p).symm)

/- A sum with finite multiplicities is a sum over the pairs of a point and a witness. -/
lemma hasSum_fiber {α τ : Type*} [Fintype τ] (c : α → τ → Prop) (F : α → ℂ) {S : ℂ}
    (h : HasSum (fun p => (Nat.card {t // c p t}:ℂ)*F p) S) (hF : Summable (fun p => ‖F p‖)) :
    HasSum (Set.indicator {u : α×τ | c u.1 u.2} (fun u => F u.1)) S := by
  let f : α×τ → ℂ := Set.indicator {u : α×τ | c u.1 u.2} (fun u => F u.1)
  have hs : Summable f := by
    apply (hF.mul_of_nonneg (hasSum_fintype (fun _ : τ => (1:ℝ))).summable
      (fun _ => norm_nonneg _) (fun _ => zero_le_one)).of_norm_bounded
    intro u
    rw [mul_one]
    exact norm_indicator_le_norm_self _ _
  have hf' (b : α) : HasSum (fun t => f (b,t)) ((Nat.card {t // c b t}:ℂ)*F b) := by
    have e : (Nat.card {t // c b t}:ℂ)*F b=∑ t, f (b,t) := by
      simp only [f,Set.indicator_apply,Set.mem_setOf_eq]
      rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
        Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [e]
    exact hasSum_fintype _
  have e := (hs.hasSum.prod_fiberwise hf').unique h
  exact e ▸ hs.hasSum

lemma triples_hasSum {N a₁ a₂ : ℕ} [NeZero N] (h₁ : 0<a₁) (h₂ : 0<a₂) (c₁ : a₁.Coprime N)
    (c₂ : a₂.Coprime N) (b₁ b₂ : ℤ) {z : ℂ} (hz : 0<z.im) :
    HasSum (Set.indicator {u : (ℤ×ℤ)×(ℤ×ℤ)×TT N | cond N a₁ a₂ b₁ b₂ u.1 u.2.1 u.2.2}
      (fun u => wt N a₁ 1 b₁ z u.1*wt N a₂ 8 b₂ z u.2.1)) (Tf N a₁ a₂ b₁ b₂ z) := by
  have hN := NeZero.pos N
  have hF : Summable (fun p : (ℤ×ℤ)×(ℤ×ℤ) => ‖wt N a₁ 1 b₁ z p.1*wt N a₂ 8 b₂ z p.2‖) := by
    simp only [norm_mul]
    exact (wt_summable hN h₁ one_pos b₁ hz).mul_of_nonneg
      (wt_summable hN h₂ (by norm_num) b₂ hz) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have H := hasSum_fiber (fun (p : (ℤ×ℤ)×(ℤ×ℤ)) (t : TT N) => cond N a₁ a₂ b₁ b₂ p.1 p.2 t)
    (fun p => wt N a₁ 1 b₁ z p.1*wt N a₂ 8 b₂ z p.2) (pairs_hasSum h₁ h₂ c₁ c₂ b₁ b₂ hz) hF
  refine ((Equiv.hasSum_iff (Equiv.prodAssoc (ℤ×ℤ) (ℤ×ℤ) (TT N)).symm).mpr H).congr_fun
    (fun u => ?_)
  simp only [Function.comp_apply,Set.indicator_apply,Set.mem_setOf_eq,Equiv.prodAssoc_symm_apply]

/- Integrality of the value on the root lines. -/
lemma form_dvd {N a : ℕ} {b : ℤ} (hb : (a:ℤ)∣b^2+N) (x : ℤ×ℤ) : (a:ℤ)∣form N a b x := by
  obtain ⟨e,he⟩ := hb
  exact ⟨a*x.1^2+2*b*x.1*x.2+e*x.2^2,by unfold form; linear_combination x.2^2*he⟩

lemma value_dvd {N a₁ a₂ : ℕ} (hs : Squarefree N) (c₁ : a₁.Coprime N) (c₂ : a₂.Coprime N)
    {b₁ b₂ : ℤ} (hb₁ : (a₁:ℤ)∣b₁^2+N) (hb₂ : (a₂:ℤ)∣b₂^2+N) {x y : ℤ×ℤ} {t : TT N}
    (h : cond N a₁ a₂ b₁ b₂ x y t) :
    (N:ℤ)^2*a₁*a₂∣form N a₁ b₁ x*a₂+8*form N a₂ b₂ y*a₁ := by
  obtain ⟨⟨s₁,e₁⟩,⟨s₂,e₂⟩,hl⟩ := h
  have hp (p : ↥N.primeFactors) : ((p.val:ℕ):ℤ)∣a₂*x.2^2+8*a₁*y.2^2 := by
    obtain ⟨l₁,l₂⟩ := hl p
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    apply mul_left_cancel₀ (unit_at c₂ p)
    push_cast
    linear_combination ((a₂:ZMod p.val)*(x.2:ZMod p.val)+t p*a₁*y.2)*l₂+
      (a₁:ZMod p.val)*(y.2:ZMod p.val)^2*l₁
  have hN : (N:ℤ)∣a₂*x.2^2+8*a₁*y.2^2 := by
    apply Int.natCast_dvd.mpr
    rw [←Nat.prod_primeFactors_of_squarefree hs]
    apply Finset.prod_primes_dvd
    · intro p hp'; exact (Nat.prime_of_mem_primeFactors hp').prime
    · intro p hp'; exact Int.natCast_dvd.mp (hp ⟨p,hp'⟩)
  obtain ⟨r,hr⟩ := hN
  have h1 : (N:ℤ)^2∣form N a₁ b₁ x*a₂+8*form N a₂ b₂ y*a₁ :=
    ⟨s₁^2*a₂+8*s₂^2*a₁+r,by unfold form; rw [e₁,e₂]; linear_combination (N:ℤ)*hr⟩
  have h2 : (a₁:ℤ)*a₂∣form N a₁ b₁ x*a₂+8*form N a₂ b₂ y*a₁ := by
    obtain ⟨f₁,g₁⟩ := form_dvd hb₁ x
    obtain ⟨f₂,g₂⟩ := form_dvd hb₂ y
    exact ⟨f₁+8*f₂,by rw [g₁,g₂]; ring⟩
  have hc : IsCoprime ((N:ℤ)^2) ((a₁:ℤ)*a₂) :=
    IsCoprime.pow_left (IsCoprime.mul_right (Nat.isCoprime_iff_coprime.mpr c₁.symm)
      (Nat.isCoprime_iff_coprime.mpr c₂.symm))
  rw [mul_assoc]
  exact hc.mul_dvd h1 h2

lemma value_eq {N a₁ a₂ : ℕ} (hs : Squarefree N) (hN : 0<N) (h₁ : 0<a₁) (h₂ : 0<a₂)
    (c₁ : a₁.Coprime N) (c₂ : a₂.Coprime N) {b₁ b₂ : ℤ} (hb₁ : (a₁:ℤ)∣b₁^2+N)
    (hb₂ : (a₂:ℤ)∣b₂^2+N) {x y : ℤ×ℤ} {t : TT N} (h : cond N a₁ a₂ b₁ b₂ x y t) :
    ∃ m : ℕ, form N a₁ b₁ x*a₂+8*form N a₂ b₂ y*a₁=(N:ℤ)^2*m*a₁*a₂ := by
  obtain ⟨r,hr⟩ := value_dvd hs c₁ c₂ hb₁ hb₂ h
  have hN' : (0:ℤ)<N := by exact_mod_cast hN
  have h₁' : (0:ℤ)<a₁ := by exact_mod_cast h₁
  have h₂' : (0:ℤ)<a₂ := by exact_mod_cast h₂
  have hpos : (0:ℤ)<(N:ℤ)^2*a₁*a₂ := by positivity
  have hnn : (0:ℤ)≤form N a₁ b₁ x*a₂+8*form N a₂ b₂ y*a₁ := by unfold form; positivity
  have hr0 : 0≤r := le_of_mul_le_mul_left (by rw [mul_zero,←hr]; exact hnn) hpos
  exact ⟨r.toNat,by rw [Int.toNat_of_nonneg hr0,hr]; ring⟩

/- The expansion of the traced theta series. -/
theorem expansion {N a₁ a₂ : ℕ} (hs : Squarefree N) (h₁ : 0<a₁) (h₂ : 0<a₂)
    (c₁ : a₁.Coprime N) (c₂ : a₂.Coprime N) {b₁ b₂ : ℤ} (hb₁ : (a₁:ℤ)∣b₁^2+N)
    (hb₂ : (a₂:ℤ)∣b₂^2+N) {z : ℂ} (hz : 0<z.im) :
    HasSum (fun m : ℕ => (Nat.card {u : (ℤ×ℤ)×(ℤ×ℤ)×TT N //
        (N:ℤ)∣a₁*u.1.1+b₁*u.1.2 ∧ (N:ℤ)∣a₂*u.2.1.1+b₂*u.2.1.2 ∧
        form N a₁ b₁ u.1*a₂+8*form N a₂ b₂ u.2.1*a₁=(N:ℤ)^2*m*a₁*a₂ ∧
        ∀ p, (a₁:ZMod p.val)*u.2.2 p^2= -8*a₂ ∧ (a₂:ZMod p.val)*u.1.2=u.2.2 p*a₁*u.2.1.2}:ℂ)*
          Function.Periodic.qParam 1 z^m) (Tf N a₁ a₂ b₁ b₂ z) := by
  haveI : NeZero N := ⟨hs.ne_zero⟩
  have hN := NeZero.pos N
  have nN : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  have n₁ : (a₁:ℂ)≠0 := by exact_mod_cast h₁.ne'
  have n₂ : (a₂:ℂ)≠0 := by exact_mod_cast h₂.ne'
  let X := {u : (ℤ×ℤ)×(ℤ×ℤ)×TT N // cond N a₁ a₂ b₁ b₂ u.1 u.2.1 u.2.2}
  let el (u : (ℤ×ℤ)×(ℤ×ℤ)×TT N) : ℂ := wt N a₁ 1 b₁ z u.1*wt N a₂ 8 b₂ z u.2.1
  have hv (x : X) := value_eq hs hN h₁ h₂ c₁ c₂ hb₁ hb₂ x.property
  let g (x : X) : ℕ := (hv x).choose
  have hg (x : X) : form N a₁ b₁ x.val.1*a₂+8*form N a₂ b₂ x.val.2.1*a₁=
      (N:ℤ)^2*(g x:ℕ)*a₁*a₂ := (hv x).choose_spec
  let q := Function.Periodic.qParam 1 z
  have hq (x : X) : el x.val=q^g x := by
    have e := congrArg (fun r : ℤ => (r:ℂ)) (hg x)
    push_cast at e
    have key : (form N a₁ b₁ x.val.1:ℂ)/(a₁*(N:ℂ)^2)+8*(form N a₂ b₂ x.val.2.1:ℂ)/(a₂*(N:ℂ)^2)=
        g x := by
      rw [div_add_div _ _ (mul_ne_zero n₁ (pow_ne_zero 2 nN)) (mul_ne_zero n₂ (pow_ne_zero 2 nN)),
        div_eq_iff (mul_ne_zero (mul_ne_zero n₁ (pow_ne_zero 2 nN))
          (mul_ne_zero n₂ (pow_ne_zero 2 nN)))]
      linear_combination (N:ℂ)^2*e
    simp only [el,wt,q,Function.Periodic.qParam,←Complex.exp_add,←Complex.exp_nat_mul]
    congr 1
    push_cast
    linear_combination (2*Real.pi*Complex.I*z)*key
  have h : HasSum (fun x : X => el x.val) (Tf N a₁ a₂ b₁ b₂ z) := by
    apply (hasSum_subtype_iff_indicator (f:=el)
      (s:={u | cond N a₁ a₂ b₁ b₂ u.1 u.2.1 u.2.2})).mpr
    exact triples_hasSum h₁ h₂ c₁ c₂ b₁ b₂ hz
  have H := ((Equiv.sigmaFiberEquiv g).hasSum_iff).mpr h
  apply H.sigma
  intro m
  let F := {x : X // g x=m}
  have hF (x : F) : el x.val.val=q^m := (hq x.val).trans (congrArg (q^·) x.property)
  have hf : Finite F := by
    have hconstant : Summable (fun _ : F => q^m) :=
      (h.summable.comp_injective (i:=fun x : F => x.val) Subtype.val_injective).congr hF
    have hq0 : q≠0 := Complex.exp_ne_zero _
    exact Finite.of_summable_const (norm_pos_iff.mpr (pow_ne_zero m hq0)) hconstant.norm
  letI := Fintype.ofFinite F
  have hfin := hasSum_fintype (fun _ : F => q^m)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card] at hfin
  have eqv : F ≃ {u : (ℤ×ℤ)×(ℤ×ℤ)×TT N //
      (N:ℤ)∣a₁*u.1.1+b₁*u.1.2 ∧ (N:ℤ)∣a₂*u.2.1.1+b₂*u.2.1.2 ∧
      form N a₁ b₁ u.1*a₂+8*form N a₂ b₂ u.2.1*a₁=(N:ℤ)^2*m*a₁*a₂ ∧
      ∀ p, (a₁:ZMod p.val)*u.2.2 p^2= -8*a₂ ∧ (a₂:ZMod p.val)*u.1.2=u.2.2 p*a₁*u.2.1.2} :=
    { toFun := fun x => ⟨x.val.val,x.val.property.1,x.val.property.2.1,
        by have e := hg x.val; rw [x.property] at e; exact e,x.val.property.2.2⟩
      invFun := fun u => ⟨⟨u.val,u.property.1,u.property.2.1,u.property.2.2.2⟩,by
        have e1 := hg ⟨u.val,u.property.1,u.property.2.1,u.property.2.2.2⟩
        have e2 := e1.symm.trans u.property.2.2.1
        have z₁ : (a₁:ℤ)≠0 := by exact_mod_cast h₁.ne'
        have z₂ : (a₂:ℤ)≠0 := by exact_mod_cast h₂.ne'
        have zN : ((N:ℤ)^2)≠0 := pow_ne_zero 2 (by exact_mod_cast hN.ne')
        exact_mod_cast mul_left_cancel₀ zN (mul_right_cancel₀ z₁ (mul_right_cancel₀ z₂ e2))⟩
      left_inv := fun x => rfl
      right_inv := fun u => rfl }
  rw [←Nat.card_congr eqv]
  exact hfin.congr_fun hF

end
end TunnellTraceExpansion
end

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N i hs h8 hG z
  obtain ⟨h₁,h₂,c₁,c₂,hb₁,hb₂⟩ := hG
  exact TunnellTraceExpansion.expansion hs h₁ h₂ c₁ c₂ hb₁ hb₂ z.im_pos
