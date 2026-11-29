import OMADev.Geo3.G13

/- TunnellRamifiedPlane -/
section
namespace TunnellRamifiedPlane
open Finset ZMod
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def form (a t : (ZMod p)) (v : (ZMod p)×(ZMod p)) := a*(v.1^2-t*v.2^2)
end
end TunnellRamifiedPlane
end

/- TunnellOddDiscriminant -/
section
namespace TunnellOddDiscriminant
open TunnellIdealHNF TunnellIdealGenerators TunnellGenusCharacter TunnellIdealThetaExpansion
noncomputable section
variable {n p : ℕ} [Fact p.Prime]
def quad {K : Type*} [CommRing K] (A B C : K) (x : K×K) := A*x.1^2+2*B*x.1*x.2+C*x.2^2
def pairing {K : Type*} [CommRing K] (A B C : K) (x : K×K) := (A*x.1+B*x.2,B*x.1+C*x.2)
lemma radical {A B C : (ZMod p)} (ha : A≠0) (h : A*C-B^2=0) (x : (ZMod p)×(ZMod p)) :
    pairing A B C x=0 ↔ ∃ r:(ZMod p), x=(-B*r,A*r) := by
  constructor
  · intro e; have e₁ := congrArg Prod.fst e
    change A*x.1+B*x.2=0 at e₁
    refine ⟨x.2/A,Prod.ext ?_ ?_⟩
    · dsimp only; field_simp; linear_combination e₁
    · dsimp only; field_simp
  · rintro ⟨r,rfl⟩; apply Prod.ext <;> dsimp [pairing]
    · ring
    · linear_combination r*h
lemma quotient_nonzero (hn : Squarefree n) (hp : p∣n) : ((n/p:ℕ):(ZMod p))≠0 := by
  intro e; have he := (ZMod.natCast_eq_zero_iff _ _).mp e
  have hh : p*p∣n := by
    have hmul := Nat.mul_dvd_mul_left p he
    rwa [Nat.mul_div_cancel' hp] at hmul
  exact (Fact.out:p.Prime).ne_one (Nat.isUnit_iff.mp (hn p hh))
theorem plane_parameter (hn : Squarefree n) (hp : p∣n) (hp2 : p≠2) {A D : (ZMod p)} (ha : A≠0) (hd : D≠0) :
    let a := ((n/p:ℕ):(ZMod p))*A
    let t := -(8:(ZMod p))*D/A
    a≠0 ∧ t≠0 ∧ (quadraticChar (ZMod p)) t=(quadraticChar (ZMod p)) (-2)*(quadraticChar (ZMod p)) D*(quadraticChar (ZMod p)) A ∧
    ∀ v:(ZMod p)×(ZMod p), TunnellRamifiedPlane.form a t v=((n/p:ℕ):(ZMod p))*(A*v.1^2+8*D*v.2^2) := by
  have h₂ : (2:(ZMod p))≠0 := by
    intro e; exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out:p.Prime) Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp e))
  have h₄ : (8:(ZMod p))≠0 := by simpa only [show (8:(ZMod p))=2^3 by norm_num] using pow_ne_zero 3 h₂
  refine ⟨mul_ne_zero (quotient_nonzero hn hp) ha,div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₄) hd) ha,?_,?_⟩
  · change (quadraticChar (ZMod p)) (-8*D/A)=_
    rw [div_eq_mul_inv,show -(8:(ZMod p))=(-2)*2^2 by ring,map_mul,map_mul,map_mul,quadraticChar_sq_one' h₂,mul_one]
    have hinv : (quadraticChar (ZMod p)) A⁻¹=(quadraticChar (ZMod p)) A := by
      have h := quadraticChar_sq_one ha
      have e : (quadraticChar (ZMod p)) A*(quadraticChar (ZMod p)) A⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ ha,map_one]
      have hc : (quadraticChar (ZMod p)) A ≠ 0 := fun h₀ => ha (quadraticChar_eq_zero_iff.mp h₀)
      apply mul_left_cancel₀ hc
      rw [e,←pow_two,h]
    rw [hinv]
  · intro v; dsimp only [TunnellRamifiedPlane.form]; field_simp; ring
end
end TunnellOddDiscriminant
end

/- TunnellRamifiedLines -/
section
namespace TunnellRamifiedLines
open Finset
noncomputable section
variable {F : Type*} [Field F]
lemma unique_slope (h2 : (2:F)≠0) {t : F} {x : F×F} (hx : x≠0) (hQ : x.1^2=t*x.2^2) :
    let r := x.1/x.2
    r^2=t ∧ ∀ y : F×F, y.1^2=t*y.2^2 → (x.1+y.1)^2=t*(x.2+y.2)^2 → y.1=r*y.2 := by
  have h : x.2≠0 := by
    intro hz; rw [hz,zero_pow (by decide),mul_zero] at hQ
    exact hx (Prod.ext (sq_eq_zero_iff.mp hQ) hz)
  constructor
  · rw [div_pow,hQ,mul_div_cancel_right₀ _ (pow_ne_zero _ h)]
  · intro y hy hxy
    have e : (2:F)*(x.1*y.1-t*x.2*y.2)=0 := by linear_combination hxy - hQ - hy
    have ez := (mul_eq_zero.mp e).resolve_left h2
    field_simp
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination x.2^2*hy + y.2^2*hQ - (2*x.2*y.2)*ez
variable {d : ℕ}
abbrev P (d : ℕ) := ↥d.primeFactors
abbrev Packet (d : ℕ) := (p : P d) → ZMod p.val × ZMod p.val
private instance prime (p : P d) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
lemma selector (r : (p : P d) → ZMod p.val) : ∃ a : ℕ, ∀ p : P d, (a:ZMod p.val)=r p := by
  classical
  have hpair : Set.Pairwise (univ : Finset (P d)) (fun a b : P d => Nat.Coprime a.val b.val) := by
    intro i _ j _ e; exact (Nat.coprime_primes (prime i).out (prime j).out).mpr (fun h => e (Subtype.ext h))
  let A := Nat.chineseRemainderOfFinset (fun p : P d => (r p).val) Subtype.val univ (fun p _ => (prime p).out.ne_zero) hpair
  refine ⟨A.val,fun p => ?_⟩
  have e := A.property p (mem_univ p)
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr e |>.trans (ZMod.natCast_zmod_val _)
lemma independent (S : AddSubgroup (Packet d)) (x : Packet d)
    (hx : ∀ p : P d, ∃ y∈S, y p=x p) : x∈S := by
  classical
  choose y hy e using hx
  have he (p : P d) : ∃ a : ℕ, ∀ q : P d, (a:ZMod q.val)=if q=p then 1 else 0 :=
    selector (fun q => if q=p then 1 else 0)
  choose a ha using he
  have h : (∑ p, a p • y p)=x := by
    funext q; rw [Finset.sum_apply]; simp only [Pi.smul_apply]
    rw [Finset.sum_eq_single q]
    · apply Prod.ext <;> simp [nsmul_eq_mul,ha,e]
    · intro b _ hb; apply Prod.ext <;> simp [nsmul_eq_mul,ha,Ne.symm hb]
    · simp
  exact h ▸ S.sum_mem (fun p _ => S.nsmul_mem (hy p) _)
def linePacket (r : (p : P d) → ZMod p.val) : AddSubgroup (Packet d) where
  carrier := {x | ∀ p, (x p).1=r p*(x p).2}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy p; change (x p).1+(y p).1=r p*((x p).2+(y p).2); rw [hx p,hy p,mul_add]
  neg_mem' := by intro x hx p; change -(x p).1=r p*(-(x p).2); rw [hx p,mul_neg]
theorem classification (hd : Odd d) (S : AddSubgroup (Packet d)) (t : (p : P d) → ZMod p.val)
    (hQ : ∀ x∈S, ∀ p : P d, (x p).1^2=t p*(x p).2^2)
    (hS : ∀ p : P d, ∃ x∈S, x p≠0) :
    ∃ r : (p : P d) → ZMod p.val, (∀ p, r p^2=t p) ∧ S=linePacket r := by
  classical
  choose u hu h0 using hS
  let r (p : P d) := (u p p).1/(u p p).2
  have h2 (p : P d) : (2:ZMod p.val)≠0 := by
    intro hh; have e := (Nat.prime_dvd_prime_iff_eq (prime p).out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p.val).mp hh)
    have hv := Nat.dvd_of_mem_primeFactors p.property; rw [e] at hv; exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hv)
  have hsl (p : P d) := unique_slope (h2 p) (h0 p) (hQ _ (hu p) p)
  have he (x : Packet d) (hx : x∈S) (p : P d) : (x p).1=r p*(x p).2 :=
    (hsl p).2 _ (hQ x hx p) (hQ (u p+x) (S.add_mem (hu p) hx) p)
  refine ⟨r,fun p => (hsl p).1,le_antisymm (fun x hx p => he x hx p) ?_⟩
  intro x hx; apply independent S x; intro p
  have h₂ : (u p p).2≠0 := by intro ez; apply h0 p; exact Prod.ext (by rw [he _ (hu p) p,ez,mul_zero]; rfl) ez
  let m := ((x p).2/(u p p).2).val
  refine ⟨m • u p,S.nsmul_mem (hu p) m,?_⟩
  have em : (m:ZMod p.val)=(x p).2/(u p p).2 := ZMod.natCast_zmod_val _
  apply Prod.ext
  · change m • (u p p).1=(x p).1; rw [nsmul_eq_mul,em,he _ (hu p) p,hx p]; field_simp
  · change m • (u p p).2=(x p).2; rw [nsmul_eq_mul,em,div_mul_cancel₀ _ h₂]
end
end TunnellRamifiedLines
end

/- TunnellAllRamifiedLines -/
section
namespace TunnellAllRamifiedLines
open TunnellRamifiedLines
noncomputable section
variable {d : ℕ}
private instance prime (p : P d) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
def signed (r : (p : P d) → ZMod p.val) (e : P d → Bool) (p : P d) := if e p then -(r p) else r p
theorem exhaustive (hs : Squarefree d) (hd : Odd d) (t : (p : P d) → ZMod p.val) (ht : ∀ p, t p≠0)
    (S : ↥d.divisors → AddSubgroup (Packet d)) (hi : Function.Injective S)
    (hQ : ∀ a x, x∈S a → ∀ p : P d, (x p).1^2=t p*(x p).2^2)
    (hS : ∀ a (p : P d), ∃ x∈S a, x p≠0) :
    ∃ r : (p : P d) → ZMod p.val, (∀ p, r p^2=t p) ∧
      ∃ E : ↥d.divisors ≃ (P d → Bool), ∀ a, S a=linePacket (signed r (E a)) := by
  classical
  choose f hf he using fun a => classification hd (S a) t (hQ a) (hS a)
  let one : ↥d.divisors := ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hs.ne_zero⟩⟩
  let r := f one
  let g (a : ↥d.divisors) (p : P d) := decide (f a p≠r p)
  have hg (a : ↥d.divisors) : f a=signed r (g a) := by
    funext p
    have h : (f a p)^2=(r p)^2 := (hf a p).trans (hf one p).symm
    have e := sq_eq_sq_iff_eq_or_eq_neg.mp h
    rcases e with e|e
    · simp [signed,g,e]
    · by_cases h' : f a p=r p
      · simp [signed,g,h']
      · simp [signed,g,h',e]
  have H (a : ↥d.divisors) : S a=linePacket (signed r (g a)) := (he a).trans (congrArg linePacket (hg a))
  have hI : Function.Injective g := by intro a b e; apply hi; rw [H a,H b,e]
  have hc : Fintype.card ↥d.divisors=Fintype.card (P d→Bool) := by
    rw [Fintype.card_coe,TunnellPrincipalGenus.divisor_card hs,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  have hB := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hI,hc⟩
  exact ⟨r,hf one,Equiv.ofBijective g hB,H⟩
end
end TunnellAllRamifiedLines
end
