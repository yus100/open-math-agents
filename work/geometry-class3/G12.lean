import OMADev.Geo3.G11

/- TunnellGenusPrimes -/
section
namespace TunnellGenusPrimes
open Finset
noncomputable section
def eps (b : Bool) : ℤ := if b then -1 else 1
lemma local_value {p : ℕ} (hp : p.Prime) (h2 : p≠2) (b : Bool) :
    ∃ a : ℕ, ¬p∣a ∧ jacobiSym (a:ℤ) p=eps b := by
  letI : Fact p.Prime := ⟨hp⟩
  cases b
  · exact ⟨1,hp.not_dvd_one,by simp [eps]⟩
  · obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' (F:=ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using h2)
    refine ⟨u.val.val,fun H => u.ne_zero ((ZMod.natCast_zmod_val u.val).symm.trans ((ZMod.natCast_eq_zero_iff _ p).mpr H)),?_⟩
    rw [←jacobiSym.legendreSym.to_jacobiSym p]
    change quadraticChar (ZMod p) (((u.val.val:ℤ):ZMod p))= -1
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hu
lemma prescribe {d : ℕ} (hd : d%2=1) (f : ↥d.primeFactors→Bool) :
    ∃ a : ℕ, a.Coprime d ∧ ∀ p : ↥d.primeFactors, jacobiSym (a:ℤ) p.val=eps (f p) := by
  classical
  have prime (p : ↥d.primeFactors) := Nat.prime_of_mem_primeFactors p.property
  have odd (p : ↥d.primeFactors) : p.val≠2 := by intro h; have k:=Nat.dvd_of_mem_primeFactors p.property; rw [h] at k; omega
  choose r hr hs using fun p : ↥d.primeFactors => local_value (prime p) (odd p) (f p)
  let s (p : ↥d.primeFactors) := p.val
  have hpair : Set.Pairwise (univ : Finset ↥d.primeFactors) (fun a b => Nat.Coprime (s a) (s b)) := by
    intro i _ j _ e; exact (Nat.coprime_primes (prime i) (prime j)).mpr (fun h => e (Subtype.ext h))
  let A := Nat.chineseRemainderOfFinset r s univ (fun p _ => (prime p).ne_zero) hpair
  have he (p : ↥d.primeFactors) : A.val ≡ r p [MOD p.val] := A.property p (mem_univ _)
  refine ⟨A.val,?_ ,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp ha hd'
    let i : ↥d.primeFactors := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd',by omega⟩⟩
    apply hr i
    exact Nat.modEq_zero_iff_dvd.mp ((he i).symm.trans (Nat.modEq_zero_iff_dvd.mpr ha))
  · intro p
    rw [←hs p]
    exact jacobiSym.mod_left' (by exact_mod_cast he p)
/-- The Jacobi symbol modulo a squarefree number is the product of the symbols at its primes. -/
lemma jacobi_prod {n : ℕ} (hs : Squarefree n) (a : ℤ) :
    jacobiSym a n=∏ p : ↥n.primeFactors, jacobiSym a p.val := by
  have gen (s : Finset ℕ) (h : ∀ p∈s, p≠0) : jacobiSym a (∏ p∈s, p)=∏ p∈s, jacobiSym a p := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      have hx0 : x≠0 := h x (mem_insert_self _ _)
      have hs0 : ∏ p∈s, p≠0 := prod_ne_zero_iff.mpr (fun p hp => h p (mem_insert_of_mem hp))
      have : NeZero x := ⟨hx0⟩
      have : NeZero (∏ p∈s, p) := ⟨hs0⟩
      rw [prod_insert hx,prod_insert hx,jacobiSym.mul_right,ih (fun p hp => h p (mem_insert_of_mem hp))]
  have e := gen n.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [Nat.prod_primeFactors_of_squarefree hs] at e
  rw [e,←Finset.prod_coe_sort]
/-- A split prime with prescribed characters at the primes of n; the characters must have product one. -/
theorem split_prime {n : ℕ} (hs : Squarefree n) (h8 : n%8=3) (f : ↥n.primeFactors→Bool)
    (hf : ∏ p : ↥n.primeFactors, eps (f p)=1) :
    ∃ q u : ℕ, q.Prime ∧ n<q ∧ u<q ∧ (q:ℤ)∣(u:ℤ)^2+n ∧
      ∀ p : ↥n.primeFactors, jacobiSym (q:ℤ) p.val=eps (f p) := by
  obtain ⟨r,hr,hsr⟩ := prescribe (show n%2=1 by omega) f
  obtain ⟨q,hqgt,hq,hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq n (q:=n) (a:=(r:ℤ)) (by omega) (by exact_mod_cast hr.isCoprime)
  letI : Fact q.Prime := ⟨hq⟩
  have hqd : q ≡ r [MOD n] := by exact_mod_cast hmod
  have ho : Odd q := hq.odd_of_ne_two (by omega)
  have hchar (p : ↥n.primeFactors) : jacobiSym (q:ℤ) p.val=eps (f p) := by
    rw [←hsr p]
    exact jacobiSym.mod_left' (by exact_mod_cast hqd.of_dvd (Nat.dvd_of_mem_primeFactors p.property))
  have hnn : ((-(n:ℤ):ℤ):ZMod q)≠0 := by
    have he : (n:ZMod q)≠0 := by
      intro he; exact (not_le_of_gt hqgt) (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ q).mp he))
    push_cast; simpa using he
  have hj : legendreSym q (-(n:ℤ))=1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym,TunnellRankin.recip (show n%4=3 by omega) ho,jacobi_prod hs]
    simp_rw [hchar]; exact hf
  obtain ⟨u,hu⟩ := (legendreSym.eq_one_iff q hnn).mp hj
  refine ⟨q,u.val,hq,hqgt,ZMod.val_lt _,?_,hchar⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  push_cast; rw [ZMod.natCast_zmod_val]; push_cast at hu; linear_combination -hu
end
end TunnellGenusPrimes
end

/- TunnellRamifiedClasses -/
section
namespace TunnellRamifiedClasses
open TunnellIdealHNF TunnellIdealGenerators TunnellClassThetaCount TunnellToricClass TunnellShell TunnellEmbeddedIdeals
open TunnellProperClassGroup TunnellAmbiguousClass
noncomputable section
def ram (n a : ℕ) : Ideal (R n) := principal (a:R n) ⊔ principal Zsqrtd.sqrtd
lemma root_ne_zero (n : ℕ) : (Zsqrtd.sqrtd:R n)≠0 := by intro h; exact one_ne_zero (congrArg Zsqrtd.im h : (1:ℤ)=0)
lemma ram_ne_bot (n a : ℕ) : ram n a≠⊥ := by
  intro h; have he : principal (Zsqrtd.sqrtd:R n) ≤ ram n a := le_sup_right
  rw [h] at he
  exact root_ne_zero n (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp he))
lemma hnf_eq {n : ℕ} (s : Data n) (hb : s.b=0) : ideal s = principal (s.c:R n)*ram n s.a := by
  rw [ram,Ideal.mul_sup,←principal_mul,←principal_mul]
  let x : R n := ⟨s.c*s.a,0⟩
  let y : R n := ⟨0,s.c⟩
  have ex : (s.c:R n)*s.a=x := by change (⟨s.c,0⟩:R n)*⟨s.a,0⟩=x; apply Zsqrtd.ext <;> simp [x,Zsqrtd.re_mul,Zsqrtd.im_mul]
  have ey : (s.c:R n)*Zsqrtd.sqrtd=y := by change (⟨s.c,0⟩:R n)*⟨0,1⟩=y; apply Zsqrtd.ext <;> simp [y,Zsqrtd.re_mul,Zsqrtd.im_mul]
  rw [ex,ey]
  apply le_antisymm
  · intro z hz
    obtain ⟨u,v,e⟩ := basis_expansion s hz
    have q : z=(u:R n)*x+(v:R n)*y := by
      rw [e,hb]; apply Zsqrtd.ext <;> simp [x,y,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
    rw [q]
    apply add_mem
    · exact (show principal x≤principal x ⊔ principal y from le_sup_left) (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x))
    · exact (show principal y≤principal x ⊔ principal y from le_sup_right) (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self y))
  · apply sup_le
    · rw [principal,Ideal.span_singleton_le_iff_mem]; exact real_basis s
    · rw [principal,Ideal.span_singleton_le_iff_mem]
      simpa only [hb,Nat.cast_zero,mul_zero] using lift_basis s
lemma complement {n a b : ℕ} (e : n=a*b) :
    principal (Zsqrtd.sqrtd:R n)*ram n a=principal (a:R n)*ram n b := by
  rw [ram,ram,Ideal.mul_sup,Ideal.mul_sup,←principal_mul,←principal_mul,←principal_mul,←principal_mul]
  have he : (Zsqrtd.sqrtd:R n)*Zsqrtd.sqrtd= -((a:R n)*(b:R n)) := by
    rw [←Nat.cast_mul,←e]; apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]
  rw [he,mul_comm (Zsqrtd.sqrtd:R n)]; simp only [principal,Ideal.span_singleton_neg,sup_comm]
def ramData {n a : ℕ} (ha : 0<a) (h : a∣n) : Data n :=
  ⟨1,a,0,by decide,ha,ha,by simpa using (show (a:ℤ)∣n by exact_mod_cast h)⟩
lemma ram_as_hnf {n a : ℕ} (ha : 0<a) (h : a∣n) : ram n a=ideal (ramData ha h) := by
  simpa [ramData,principal] using (hnf_eq (ramData ha h) rfl).symm
lemma ram_conj {n a : ℕ} (ha : 0<a) (h : a∣n) : conjugate (ram n a)=ram n a := by
  rw [ram_as_hnf ha h]; ext z; change star z∈ideal (ramData ha h) ↔ _
  simp [mem_ideal,ramData]
lemma ram_norm {n a : ℕ} (ha : 0<a) (h : a∣n) : normI (ram n a)=a := by
  rw [ram_as_hnf ha h]; simpa [normI,ramData] using quotient_card (ramData ha h)
variable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
include hn h2 in
/-- The ramified ideals are invertible: their norms are odd. -/
lemma ram_inv {a : ℕ} (ha : a∈n.divisors) : IsInv (ram n a) := by
  obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp ha
  have hpos := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h0)
  apply isInv_of_odd hn h2 (ram_ne_bot n a)
  rw [ram_norm hpos hd]
  obtain ⟨k,rfl⟩ := hd
  have : (a*k)%2=1 := by omega
  rw [Nat.odd_iff]
  by_contra h
  have h0' : a%2=0 := by omega
  rw [Nat.mul_mod,h0'] at this; simp at this
include hn h2 in
lemma ram_square {a : ℕ} (ha : a∈n.divisors) : ram n a*ram n a=principal (a:TunnellIdealHNF.R n) := by
  obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp ha
  have hpos := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h0)
  have h := (ram_inv hn h2 ha).2
  rwa [ram_conj hpos hd,ram_norm hpos hd] at h
theorem inv_cls {I : Ideal (R n)} (hI : IsInv I) : letI := group hn h2 hv
    (cls hn h2 hv hI)⁻¹=cls hn h2 hv (isInv_conjugate hn h2 hI) := by
  letI := group hn h2 hv
  have he : conjugate I*I=principal (normI I:R n) := (mul_comm ..).trans (hI.2)
  have hc : cls hn h2 hv (isInv_conjugate hn h2 hI)*cls hn h2 hv hI=1 := by
    change mul hn h2 hv _ _=one hn h2 hv
    rw [cls_mul]
    have hN : (normI I:R n)≠0 := Nat.cast_ne_zero.mpr (normI_positive (by omega) I hI.1).ne'
    exact (cls_congr hn h2 hv he).trans (cls_principal hn h2 hv hN (isInv_principal hn h2 hN))
  exact (eq_inv_of_mul_eq_one_left hc).symm
/-- Complementary ramified ideals are in the same class. -/
theorem ram_complement {a b : ℕ} (ha : a∈n.divisors) (hb : b∈n.divisors) (e : n=a*b) :
    cls hn h2 hv (ram_inv hn h2 ha)=cls hn h2 hv (ram_inv hn h2 hb) := by
  have hA : (a:R n)≠0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors ha).ne'
  exact (scalar_class hn h2 hv (ram_inv hn h2 ha) (root_ne_zero _)).symm.trans
    ((cls_congr hn h2 hv (complement e)).trans (scalar_class hn h2 hv (ram_inv hn h2 hb) hA))
theorem ram_classes_cover (c : ProperIdealClass v) : letI := group hn h2 hv
    c⁻¹=c → ∃ (a : ℕ) (ha : a∈n.divisors), c=cls hn h2 hv (ram_inv hn h2 ha) := by
  letI := group hn h2 hv
  obtain ⟨I,hI,rfl⟩ := TunnellProperClassGroup.exists_rep hn h2 hv c
  rw [inv_cls hn h2 hv hI]; intro e
  obtain ⟨B,hB,hstable,e⟩ := stable_rep hn h2 hv hI e.symm
  obtain ⟨s,rfl⟩ := normal_form (by omega) hB.1
  obtain ⟨hb,ha⟩ := stable_hnf h2 s hB hstable
  have hc : (s.c:R n)≠0 := Nat.cast_ne_zero.mpr s.pos_c.ne'
  have hmem : s.a∈n.divisors := Nat.mem_divisors.mpr ⟨ha,by omega⟩
  exact ⟨s.a,hmem,e.symm.trans ((cls_congr hn h2 hv (hnf_eq s hb)).trans (scalar_class hn h2 hv (ram_inv hn h2 hmem) hc))⟩
end
end TunnellRamifiedClasses
end

/- TunnellGenusMap -/
section
namespace TunnellGenusMap
open TunnellIdealHNF TunnellIdealGenerators TunnellClassThetaCount TunnellToricClass TunnellShell TunnellEmbeddedIdeals
open TunnellProperClassGroup TunnellAmbiguousClass TunnellGenusCharacter TunnellGenusPrimes TunnellIdealThetaExpansion
noncomputable section
variable {n p : ℕ} [hpFact : Fact p.Prime] (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
def charClass (c : ProperIdealClass v) : ℤ := charI (p:=p) hn h2 (preimage_inv hn h2 hv c.out)
lemma charClass_cls (hp : p∣n) {I : Ideal (R n)} (hI : IsInv I) : charClass (p:=p) hn h2 hv (cls hn h2 hv hI)=charI (p:=p) hn h2 hI := by
  apply charI_congr hn h2 hv hp
  let c := cls hn h2 hv hI
  calc _=Quotient.mk (idealSetoid v) c.out := congrArg _ (Subtype.ext (image_preimage hn h2 hv c.out))
       _=_ := Quotient.out_eq _
def charHom (hp : p∣n) : letI := group hn h2 hv
    ProperIdealClass v →* ℤ := by
  letI := group hn h2 hv
  refine { toFun := charClass (p:=p) hn h2 hv, map_one' := ?_, map_mul' := ?_ }
  · have e : (1:ProperIdealClass v)=cls hn h2 hv (isInv_principal hn h2 (one_ne_zero : (1:R n)≠0)) := (cls_principal hn h2 hv one_ne_zero (isInv_principal hn h2 one_ne_zero)).symm
    rw [e,charClass_cls hn h2 hv hp,charI_principal hn h2 hp one_ne_zero]
  · intro a b
    obtain ⟨A,hA,rfl⟩ := TunnellProperClassGroup.exists_rep hn h2 hv a
    obtain ⟨B,hB,rfl⟩ := TunnellProperClassGroup.exists_rep hn h2 hv b
    change charClass (p:=p) hn h2 hv (mul hn h2 hv _ _)=_
    rw [cls_mul,charClass_cls hn h2 hv hp,charClass_cls hn h2 hv hp,charClass_cls hn h2 hv hp,charI_mul hn h2 hp]
def genus : letI := group hn h2 hv
    ProperIdealClass v →* (↥n.primeFactors → ℤˣ) := by
  letI := group hn h2 hv
  letI (p : ↥n.primeFactors) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  exact MonoidHom.pi (fun p : ↥n.primeFactors =>
    (charHom (p:=p.val) hn h2 hv (Nat.dvd_of_mem_primeFactors p.property)).toHomUnits)
lemma genus_eval {I : Ideal (R n)} (hI : IsInv I) (p : ↥n.primeFactors) :
    letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    ((genus hn h2 hv (cls hn h2 hv hI) p:ℤˣ):ℤ)=charI (p:=p.val) hn h2 hI := by
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  exact charClass_cls hn h2 hv (Nat.dvd_of_mem_primeFactors p.property) hI
/-- The genus map reaches every family of signs of product one. -/
theorem genus_onto (f : ↥n.primeFactors → ℤˣ) (hf : ∏ p, f p=1) : ∃ c, genus hn h2 hv c=f := by
  let s (p : ↥n.primeFactors) : Bool := decide ((f p:ℤ) = -1)
  have hs (p : ↥n.primeFactors) : eps (s p)=(f p:ℤ) := by
    unfold eps s
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (f p).val_inv with h|h <;> rw [h] <;> decide
  have hprod : ∏ p : ↥n.primeFactors, eps (s p)=1 := by
    simp_rw [hs]
    have := congrArg (fun u : ℤˣ => (u:ℤ)) hf
    simpa only [Units.coe_prod,Units.val_one] using this
  obtain ⟨q,u,hq,hq',hu,he,hf'⟩ := split_prime hn h2 s hprod
  let S : Data n := ⟨1,q,u,one_pos,hq.pos,hu,by simpa using he⟩
  let I := ideal S
  let z : I := ⟨(q:R n),by change (⟨(q:ℤ),0⟩:R n)∈ideal S; simpa only [S,Nat.cast_one,one_mul] using real_basis S⟩
  have e : normI I=q := by rw [normI,quotient_card]; simp [S]
  have hI : IsInv I := isInv_of_odd hn h2 (ideal_ne_bot S) (e ▸ hq.odd_of_ne_two (by omega))
  have hZ : valence z=q := by
    change ((q:R n)).norm.toNat/normI I=q
    have eq : (q:R n).norm=(q:ℤ)*q := by change (q:ℤ)*q- -(↑n:ℤ)*0*0=_; ring
    rw [eq,e,←Nat.cast_mul,Int.toNat_natCast,Nat.mul_div_cancel _ hq.pos]
  refine ⟨cls hn h2 hv hI,?_⟩
  funext p; apply Units.ext
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  have hnp : p.val∣n := Nat.dvd_of_mem_primeFactors p.property
  have he : (valence z:ZMod p.val)≠0 := by
    intro hh
    have h := (ZMod.natCast_eq_zero_iff q p.val).mp (by simpa only [hZ] using hh)
    have h' := ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.val.Prime) hq).mp h)
    have e := Nat.le_of_dvd (show 0<n by omega) hnp
    omega
  rw [genus_eval,charI_eq hn h2 hnp hI z he,hZ,←hs,←hf']
  rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast]
end
end TunnellGenusMap
end

/- TunnellPrincipalGenus -/
section
namespace TunnellPrincipalGenus
open TunnellProperClassGroup TunnellGenusMap TunnellRamifiedClasses TunnellToricClass TunnellToric TunnellShell
noncomputable section
variable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
include hn in
lemma divisor_card : n.divisors.card=2^n.primeFactors.card := by
  rw [Nat.card_divisors hn.ne_zero]
  calc _=∏ _p∈n.primeFactors, 2 := by
         apply Finset.prod_congr rfl
         intro p hp; rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
       _=_ := Finset.prod_const _
include hn h2 in
lemma not_self_complement {a : ℕ} (e : n=a*a) : False := by
  have h1 := Nat.isUnit_iff.mp (hn a ⟨1,by rw [e,mul_one]⟩)
  rw [h1] at e; omega
/-- Two divisors a and n/a for every class of order at most two. -/
lemma bound_two_torsion : letI := group hn h2 hv
    2*Nat.card (powMonoidHom (α:=ProperIdealClass v) 2).ker ≤ 2^n.primeFactors.card := by
  letI := group hn h2 hv
  let P := powMonoidHom (α:=ProperIdealClass v) 2
  letI := Fintype.ofEquiv ↥(representatives n) (idealEquiv hn h2 hv).symm
  have cover (x : P.ker) : ∃ a : ↥n.divisors, x.val=cls hn h2 hv (ram_inv hn h2 a.property) := by
    have H : x.val*x.val=1 := by simpa only [P,powMonoidHom_apply,pow_two] using MonoidHom.mem_ker.mp x.property
    obtain ⟨a,ha,e⟩ := ram_classes_cover hn h2 hv x.val (eq_inv_of_mul_eq_one_left H).symm
    exact ⟨⟨a,ha⟩,e⟩
  choose f hf using cover
  have compl (a : ↥n.divisors) : n/a.val∈n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors a.property),hn.ne_zero⟩
  have hprod (a : ↥n.divisors) : n=a.val*(n/a.val) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors a.property)).symm
  let g (x : P.ker) : ↥n.divisors := ⟨n/(f x).val,compl (f x)⟩
  have hg (x : P.ker) : x.val=cls hn h2 hv (ram_inv hn h2 (g x).property) :=
    (hf x).trans (ram_complement hn h2 hv (f x).property (compl (f x)) (hprod (f x)))
  let F : P.ker ⊕ P.ker → ↥n.divisors := Sum.elim f g
  have hi : Function.Injective F := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext ((hf x).trans ((show f x=f y from h) ▸ (hf y).symm)))
    · exfalso
      have hxy : f x=g y := h
      have e : x=y := Subtype.ext ((hf x).trans (hxy ▸ (hg y).symm))
      subst e
      have := congrArg Subtype.val hxy
      change (f x).val=n/(f x).val at this
      have hp := hprod (f x); rw [←this] at hp
      exact not_self_complement hn h2 hp
    · exfalso
      have hxy : g x=f y := h
      have e : x=y := Subtype.ext ((hg x).trans (hxy ▸ (hf y).symm))
      subst e
      have := congrArg Subtype.val hxy
      change n/(f x).val=(f x).val at this
      have hp := hprod (f x); rw [this] at hp
      exact not_self_complement hn h2 hp
    · exact congrArg Sum.inr (Subtype.ext ((hg x).trans ((show g x=g y from h) ▸ (hg y).symm)))
  have hle := Nat.card_le_card_of_injective F hi
  rw [Nat.card_sum,Nat.card_eq_finsetCard,divisor_card hn] at hle
  change 2*Nat.card P.ker≤_
  omega
lemma units_sq (a : ℤˣ) : a^2=1 := by
  apply Units.ext
  rcases Int.eq_one_or_neg_one_of_mul_eq_one a.val_inv with h|h <;> simp [h]
/-- A homomorphism to a group of exponent two whose image has at least half of the elements that twice the
2-torsion allows: squares are exactly its kernel. -/
theorem finite_group_argument {G H : Type*} [CommGroup G] [Group H] [Finite G] [Finite H]
    (Γ : G →* H) (hH : ∀ x:H, x^2=1)
    (hbd : 2*Nat.card (powMonoidHom (α:=G) 2).ker ≤ Nat.card H) (himg : Nat.card H ≤ 2*Nat.card Γ.range) :
    (powMonoidHom (α:=G) 2).range=Γ.ker ∧ 2*Nat.card (powMonoidHom (α:=G) 2).ker=Nat.card H := by
  let P := powMonoidHom (α:=G) 2
  have hbd' : 2*Nat.card P.ker≤Nat.card H := hbd
  have hle : P.range≤Γ.ker := by
    rintro _ ⟨x,rfl⟩
    change Γ (x^2)=1
    rw [map_pow,hH]
  have hΓ : Nat.card Γ.ker*Nat.card Γ.range=Nat.card G := by
    rw [←Subgroup.index_ker]; exact Γ.ker.card_mul_index
  have hP : Nat.card P.ker*Nat.card P.range=Nat.card G := by rw [←Subgroup.index_ker]; exact P.ker.card_mul_index
  have h₁ : Nat.card P.ker≤Nat.card Γ.range := by omega
  have h₂ : Nat.card P.range≤Nat.card Γ.ker := Subgroup.card_le_of_le hle
  have pk : 0<Nat.card P.ker := Nat.card_pos
  have pr : 0<Nat.card P.range := Nat.card_pos
  have e₁ : Nat.card P.ker=Nat.card Γ.range := by
    by_contra hne
    have hlt : Nat.card P.ker<Nat.card Γ.range := lt_of_le_of_ne h₁ hne
    have : Nat.card P.ker*Nat.card P.range<Nat.card Γ.ker*Nat.card Γ.range := by
      calc _<Nat.card Γ.range*Nat.card P.range := Nat.mul_lt_mul_of_pos_right hlt pr
           _≤Nat.card Γ.range*Nat.card Γ.ker := Nat.mul_le_mul_left _ h₂
           _=_ := mul_comm _ _
    omega
  have e₂ : Nat.card P.range=Nat.card Γ.ker := by
    rw [e₁] at hP
    have := hP.trans hΓ.symm
    rw [mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_right (e₁ ▸ pk) this
  have he : P.range=Γ.ker := SetLike.ext' (Set.eq_of_subset_of_ncard_le hle (by
    simpa only [←Nat.card_coe_set_eq,SetLike.coe_sort_coe] using e₂.ge))
  exact ⟨he,show 2*Nat.card P.ker=Nat.card H by omega⟩
/-- The signs of product one are half of all signs. -/
lemma product_one_card {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Nat.card (ι → ℤˣ)=2*Nat.card (MonoidHom.ker (∏ i : ι, Pi.evalMonoidHom (fun _ : ι => ℤˣ) i)) := by
  let Pr := ∏ i : ι, Pi.evalMonoidHom (fun _ : ι => ℤˣ) i
  have hs : Function.Surjective Pr := by
    intro u
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    refine ⟨Pi.mulSingle i u,?_⟩
    change (∏ j : ι, Pi.evalMonoidHom (fun _ : ι => ℤˣ) j) (Pi.mulSingle i u)=u
    rw [MonoidHom.finset_prod_apply]
    simp [Pi.mulSingle_apply]
  have e := Pr.ker.card_mul_index
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hs,Nat.card_congr (Subgroup.topEquiv.toEquiv),
    Nat.card_eq_fintype_card (α:=ℤˣ),Fintype.card_units_int] at e
  change _=2*Nat.card Pr.ker
  omega
include hn h2 in
theorem principal_genus : letI := group hn h2 hv
    (powMonoidHom (α:=ProperIdealClass v) 2).range=(genus hn h2 hv).ker ∧
    2*Nat.card (powMonoidHom (α:=ProperIdealClass v) 2).ker=2^n.primeFactors.card := by
  classical
  letI := group hn h2 hv
  letI := Fintype.ofEquiv ↥(representatives n) (idealEquiv hn h2 hv).symm
  have hH : Nat.card (↥n.primeFactors → ℤˣ)=2^n.primeFactors.card := by
    rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=ℤˣ),Fintype.card_units_int,Nat.card_eq_finsetCard]
  have hne : Nonempty ↥n.primeFactors := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    exact ⟨⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩⟩
  rw [←hH]
  refine finite_group_argument (genus hn h2 hv) (fun f => funext fun p => units_sq (f p))
    ((bound_two_torsion hn h2 hv).trans_eq hH.symm) ?_
  rw [product_one_card]
  apply Nat.mul_le_mul_left
  apply Subgroup.card_le_of_le
  intro f hf
  have hf' : ∏ p, f p=1 := by
    have := MonoidHom.mem_ker.mp hf
    rwa [MonoidHom.finset_prod_apply] at this
  obtain ⟨c,hc⟩ := genus_onto hn h2 hv f hf'
  exact ⟨c,hc⟩
end
end TunnellPrincipalGenus
end
