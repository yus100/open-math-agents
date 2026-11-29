import OMADev.Geo3.W2

/-! # The ideal layer of ℤ[√−n], n ≡ 3 mod 8, continued: primitive Hermite forms and the count of
invertible ideals of given norm.

By bc-aa12eec6. Imports `W2` = bc-f51faa76's `class-number-class3/W2.lean` with its last theorem (the
`sorry` stub of `inv_ideal_count`) deleted; the definitions `rcount` and `InvIdeals` there are kept.
Main statements: `TunnellIdealHNF.isInv_iff_prim`, `TunnellIdealHNF.ideal_norm_gcd`,
`TunnellIdealHNF.inv_ideal_count`, `TunnellRankin.primRoots_convolution`. -/

/- TunnellPrimitiveIdeals -/
section
namespace TunnellIdealHNF
/-- No prime divides all three coefficients a, 2b, C of the norm form of an ideal. -/
def Prim (a b C : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬((p:ℤ)∣a ∧ (p:ℤ)∣2*b ∧ (p:ℤ)∣C)
lemma prim_of_mul_principal {n : ℕ} (hn : 0<n) {s : Data n} {J : Ideal (R n)} {x : R n} (hx : x≠0)
    (h : ideal s*J=principal x) {C : ℤ} (hC : (s.b:ℤ)^2+n=s.a*C) : Prim s.a s.b C := by
  rintro p hp ⟨⟨A,hA⟩,⟨B,hB⟩,⟨D,hD⟩⟩
  let ν : R n := ⟨s.b,1⟩
  have step : ∀ w∈ideal s*J, ∃ w'∈ideal s*J, ν*w=(p:R n)*w' := by
    intro w hw
    refine Submodule.mul_induction_on (C := fun w => ∃ w'∈ideal s*J, ν*w=(p:R n)*w') hw ?_ ?_
    · intro y hy z hz
      obtain ⟨u,v,rfl⟩ := basis_expansion s hy
      let y' : R n := ((-(D*v):ℤ):R n)*⟨s.c*s.a,0⟩+((A*u+B*v:ℤ):R n)*⟨s.c*s.b,s.c⟩
      have hy' : y'∈ideal s :=
        (ideal s).add_mem ((ideal s).mul_mem_left _ (real_basis s)) ((ideal s).mul_mem_left _ (lift_basis s))
      refine ⟨y'*z,Ideal.mul_mem_mul hy' hz,?_⟩
      rw [←mul_assoc,←mul_assoc]
      congr 1
      apply Zsqrtd.ext
      · simp only [ν,y',Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add,cast_int,Zsqrtd.re_natCast,
          Zsqrtd.im_natCast]
        linear_combination -(s.c:ℤ)*v*hC+(s.c:ℤ)*u*(s.b:ℤ)*hA+(s.c:ℤ)*v*(s.b:ℤ)*hB-(s.c:ℤ)*v*(s.a:ℤ)*hD
      · simp only [ν,y',Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add,cast_int,Zsqrtd.re_natCast,
          Zsqrtd.im_natCast]
        linear_combination (s.c:ℤ)*u*hA+(s.c:ℤ)*v*hB
    · rintro a b ⟨a',ha',ea⟩ ⟨b',hb',eb⟩
      exact ⟨a'+b',add_mem ha' hb',by rw [mul_add,mul_add,ea,eb]⟩
  obtain ⟨w',hw',e⟩ := step x (by rw [h]; exact Ideal.mem_span_singleton_self _)
  rw [h] at hw'
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hw'
  have e2 : (ν-(p:R n)*t)*x=0 := by linear_combination e
  have hz : ν-(p:R n)*t=0 := by
    by_contra hne
    have h1 := positive_norm hn hne
    have h2 := positive_norm hn hx
    have h3 := congrArg Zsqrtd.norm e2
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero] at h3
    nlinarith
  have him := congrArg Zsqrtd.im hz
  simp only [ν,Zsqrtd.im_sub,Zsqrtd.im_mul,Zsqrtd.re_natCast,Zsqrtd.im_natCast,Zsqrtd.im_zero] at him
  have hdvd : (p:ℤ)∣1 := ⟨t.im,by linarith⟩
  have := Int.natCast_dvd_natCast.mp (show ((p:ℕ):ℤ)∣((1:ℕ):ℤ) by simpa using hdvd)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)
lemma isInv_iff_prim {n : ℕ} (hn : 0<n) (s : Data n) {C : ℤ} (hC : (s.b:ℤ)^2+n=s.a*C) :
    IsInv (ideal s) ↔ Prim s.a s.b C := by
  constructor
  · intro hI
    have hN : ((normI (ideal s):ℕ):R n)≠0 := Nat.cast_ne_zero.mpr (normI_positive hn _ hI.1).ne'
    exact prim_of_mul_principal hn hN hI.2 hC
  · intro h; exact isInv_data s hC (bezout3 _ _ _ h)
/-- The norm of an invertible ideal is the gcd of the norms of its elements. -/
lemma ideal_norm_gcd {n : ℕ} (hs : Squarefree n) (h8 : n%8=3) {I : Ideal (R n)} (hI : IsInv I)
    (g : ℤ) (h : ∀ x∈I, g∣Zsqrtd.norm x) : g∣(normI I:ℤ) := by
  have hn : 0<n := by omega
  obtain ⟨s,rfl⟩ := normal_form hn hI.1
  obtain ⟨C,hC⟩ := s.divides
  obtain ⟨A,B,D,e⟩ := bezout3 _ _ _ ((isInv_iff_prim hn s hC).mp hI)
  let N : ℤ := (s.c:ℤ)^2*s.a
  let u : R n := ⟨s.c*s.a,0⟩
  let t : R n := ⟨s.c*s.b,s.c⟩
  have hu : u∈ideal s := real_basis s
  have ht : t∈ideal s := lift_basis s
  have h₁ : u.norm=N*s.a := by dsimp [u,N,Zsqrtd.norm]; ring
  have h₂ : t.norm=N*C := by dsimp [t,N,Zsqrtd.norm]; linear_combination (s.c:ℤ)^2*hC
  have h₃ : (u+t).norm-u.norm-t.norm=N*(2*s.b) := by dsimp [t,u,N,Zsqrtd.norm]; ring
  have ha := h u hu
  have hc := h t ht
  have hb := dvd_sub (dvd_sub (h _ ((ideal s).add_mem hu ht)) ha) hc
  rw [h₁] at ha; rw [h₂] at hc; rw [h₃] at hb
  obtain ⟨a,ha⟩ := ha; obtain ⟨b,hb⟩ := hb; obtain ⟨c,hc⟩ := hc
  refine ⟨a*A+b*B+c*D,?_⟩
  rw [normI,quotient_card]; push_cast
  change N=_
  linear_combination -N*e+A*ha+B*hb+D*hc
open scoped Classical in
/-- The primitive roots of x² ≡ −n modulo a: none for a ≡ 2 mod 4, all of them otherwise. -/
lemma prim_roots {n a : ℕ} (hs : Squarefree n) (h8 : n%8=3) (ha : 0<a) :
    ((roots n a).filter (fun b : ℕ => Prim (a:ℤ) (b:ℤ) (((b:ℤ)^2+n)/a))).card=if a%4=2 then 0 else (roots n a).card := by
  classical
  have quot {b : ℕ} (hb : b∈roots n a) : ∃ C : ℤ, (b:ℤ)^2+n=a*C ∧ ((b:ℤ)^2+n)/a=C := by
    obtain ⟨C,hC⟩ := (Finset.mem_filter.mp hb).2
    exact ⟨C,hC,by rw [hC]; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast ha.ne')⟩
  split_ifs with h4
  · rw [Finset.card_eq_zero]
    apply Finset.filter_false_of_mem
    intro b hb hP
    obtain ⟨C,hC,e⟩ := quot hb
    rw [e] at hP
    apply hP 2 Nat.prime_two
    refine ⟨by exact_mod_cast (show (2:ℕ)∣a by omega),dvd_mul_right _ _,?_⟩
    have chk : ∀ b C : ZMod 4, b^2+3=2*C → C.val%2=0 := by decide
    have hc := congrArg (fun x:ℤ => (x:ZMod 4)) hC
    push_cast at hc
    rw [show (n:ZMod 4)=3 from by exact_mod_cast (ZMod.natCast_eq_natCast_iff' n 3 4).mpr (by omega),
      show (a:ZMod 4)=2 from by exact_mod_cast (ZMod.natCast_eq_natCast_iff' a 2 4).mpr (by omega)] at hc
    have hv := chk _ _ hc
    have hC4 := ZMod.val_intCast (n:=4) C
    exact Int.dvd_of_emod_eq_zero (by omega)
  · congr 1
    apply Finset.filter_true_of_mem
    intro b hb
    obtain ⟨C,hC,e⟩ := quot hb
    rw [e]
    rintro p hp ⟨⟨A,hA⟩,h2b,⟨D,hD⟩⟩
    by_cases hp2 : p=2
    · subst hp2
      have h2a : (2:ℕ)∣a := Int.natCast_dvd_natCast.mp ⟨A,by exact_mod_cast hA⟩
      obtain ⟨a',ha'⟩ : 4∣a := by omega
      have chk : ∀ b : ZMod 8, b^2+3≠0 := by decide
      have hc := congrArg (fun x:ℤ => (x:ZMod 8)) hC
      rw [hD,ha'] at hc
      push_cast at hc
      rw [show (n:ZMod 8)=3 from by exact_mod_cast (ZMod.natCast_eq_natCast_iff' n 3 8).mpr (by omega)] at hc
      apply chk _
      rw [hc]
      calc (4:ZMod 8)*a'*(2*D)=(8:ZMod 8)*(a'*D) := by ring
           _=0 := by rw [show (8:ZMod 8)=0 by decide,zero_mul]
    · have hpn : ¬(p:ℤ)∣2 := by
        intro h; have ht : p∣2 := by exact_mod_cast h
        rcases (Nat.dvd_prime Nat.prime_two).mp ht with h|h
        · exact hp.ne_one h
        · exact hp2 h
      obtain ⟨B,hB⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h2b).resolve_left hpn
      have he : (p:ℤ)*p∣n := ⟨A*D-B^2,by rw [hA,hD,hB] at hC; linear_combination hC⟩
      have ht : p*p∣n := by exact_mod_cast he
      exact hp.ne_one (Nat.isUnit_iff.mp (hs p ht))
open scoped Classical in
/-- Invertible ideals of norm m by their Hermite normal forms. -/
lemma card_invIdeals {n m : ℕ} (hn : 0<n) (hm : 0 < m) :
    Nat.card (InvIdeals n m)=
      ∑ a∈divisors m, ((roots n a).filter (fun b : ℕ => Prim (a:ℤ) (b:ℤ) (((b:ℤ)^2+n)/a))).card := by
  classical
  let P (x : Σ _ : ℕ, ℕ) : Prop := Prim (x.1:ℤ) (x.2:ℤ) (((x.2:ℤ)^2+n)/x.1)
  let e₁ : InvIdeals n m ≃ {B : NormIdeals n m // IsInv B.val} :=
    { toFun := fun I => ⟨⟨I.val,I.property.1.1,I.property.2⟩,I.property.1⟩
      invFun := fun B => ⟨B.val.val,B.property,B.val.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have key (s : indexed n m) : IsInv (ideal s.val) ↔ P (divisorEquiv hm s).val := by
    obtain ⟨C,hC⟩ := s.val.divides
    have e : ((s.val.b:ℤ)^2+n)/s.val.a=C := by
      rw [hC]; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast s.val.pos_a.ne')
    change _ ↔ Prim (s.val.a:ℤ) (s.val.b:ℤ) (((s.val.b:ℤ)^2+n)/s.val.a)
    rw [e]; exact isInv_iff_prim hn s.val hC
  let e₂ : {s : indexed n m // IsInv (ideal s.val)} ≃ {B : NormIdeals n m // IsInv B.val} :=
    Equiv.subtypeEquiv (indexedEquiv hn) (fun s => Iff.rfl)
  let e₃ : {s : indexed n m // IsInv (ideal s.val)} ≃ {x : finiteRoot n m // P x.val} :=
    Equiv.subtypeEquiv (divisorEquiv hm) key
  let S := (divisors m).sigma (roots n)
  rw [Nat.card_congr (e₁.trans (e₂.symm.trans e₃)),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S) P),
    Nat.card_congr (Equiv.subtypeEquivRight (fun x => (Finset.mem_filter (s:=S) (p:=P)).symm)),
    Nat.card_eq_finsetCard]
  have hS : S.filter P=(divisors m).sigma (fun a => (roots n a).filter (fun b : ℕ => Prim (a:ℤ) (b:ℤ) (((b:ℤ)^2+n)/a))) := by
    ext ⟨a,b⟩; simp [S,P,Finset.mem_sigma,Finset.mem_filter,and_assoc]
  rw [hS,Finset.card_sigma]
end TunnellIdealHNF
end

/- TunnellInvertibleRoots -/
section
namespace TunnellRankin
open Finset
abbrev rootSet (n a : ℕ) := {x : ZMod a // x^2 = -((n:ℕ) : ZMod a)}
noncomputable def rho (n a : ℕ) : ℕ := if a = 0 then 0 else Nat.card (rootSet n a)
lemma rho_eq_card (n a : ℕ) [NeZero a] : rho n a =
    Fintype.card {x : ZMod a // x^2 = -((n:ℕ) : ZMod a)} := by
  simp only [rho,if_neg (NeZero.ne a),Nat.card_eq_fintype_card]
lemma rho_zero (n : ℕ) : rho n 0 = 0 := by simp [rho]
lemma rho_one (n : ℕ) : rho n 1 = 1 := by
  rw [rho_eq_card]
  have : Unique (rootSet n 1) := ⟨⟨⟨0,Subsingleton.elim _ _⟩⟩,fun _ => Subsingleton.elim _ _⟩
  exact Fintype.card_unique
lemma rho_mul (n : ℕ) {a b : ℕ} (h : a.Coprime b) :
    rho n (a*b) = rho n a * rho n b := by
  classical
  rcases eq_or_ne a 0 with rfl|ha
  · simp [rho_zero]
  rcases eq_or_ne b 0 with rfl|hb
  · simp [rho_zero]
  let : NeZero a := ⟨ha⟩
  let : NeZero b := ⟨hb⟩
  let e := ZMod.chineseRemainder h
  have he (x : ZMod (a*b)) : x^2 = -((n:ℕ):ZMod (a*b)) ↔
      (e x).1^2 = -((n:ℕ):ZMod a) ∧ (e x).2^2 = -((n:ℕ):ZMod b) := by
    rw [← e.injective.eq_iff, map_pow,map_neg,map_natCast,Prod.ext_iff]
    rfl
  let E : rootSet n (a*b) ≃ rootSet n a × rootSet n b := {
    toFun := fun x => (⟨(e x.val).1,((he _).mp x.property).1⟩,⟨(e x.val).2,((he _).mp x.property).2⟩)
    invFun := fun x => ⟨e.symm (x.1.val,x.2.val),(he _).mpr (by simp [x.1.property,x.2.property])⟩
    left_inv := fun _ => Subtype.ext (by simp)
    right_inv := fun _ => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }
  simp only [rho_eq_card,← Fintype.card_prod]
  exact Fintype.card_congr E
theorem roots_lift {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (hk : ∀ x, f x = 0 → x^2 = 0)
    (n : R) (hn : IsUnit n) (h₂ : IsUnit (2:R)) :
    Function.Bijective (fun x : {x:R // x^2=n} => (⟨f x,by rw [← map_pow,x.property]⟩ : {x:S // x^2=f n})) := by
  have liftUnit (x : R) (h : IsUnit (f x)) : IsUnit x := by
    obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨t,rfl⟩ := hf s
    have he := hk (1-x*t) (by simp [hs])
    exact isUnit_iff_exists_inv.mpr ⟨t*(2-x*t),by linear_combination -he⟩
  have rootUnit (x : {x:S // x^2=f n}) : IsUnit x.val :=
    (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (x.property ▸ hn.map f)
  constructor
  · intro x y hxy
    have h : f x.val = f y.val := congrArg Subtype.val hxy
    have hu : IsUnit (x.val+y.val) := liftUnit _ (by
      rw [map_add,←h,←two_mul]
      exact (by simpa only [map_ofNat] using h₂.map f : IsUnit (2:S)).mul
        (rootUnit ⟨f x.val,by rw [←map_pow,x.property]⟩))
    obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hu
    apply Subtype.ext
    linear_combination t*(x.property - y.property) - (x.val-y.val)*ht
  · intro x
    obtain ⟨y,hy⟩ := hf x.val
    have hu : IsUnit (2*y) := h₂.mul (liftUnit _ (hy ▸ rootUnit x))
    obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hu
    have hε : f (y^2-n) = 0 := by simp [hy,x.property]
    have hε₂ := hk _ hε
    refine ⟨⟨y-(y^2-n)*t,?_⟩,Subtype.ext ?_⟩
    · linear_combination t^2*hε₂ - (y^2-n)*ht
    · simpa [hε] using (show f (y-(y^2-n)*t) = x.val by rw [map_sub,map_mul,hε,zero_mul,sub_zero,hy])
lemma rho_good_lift {n p k : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) (h2 : ¬p∣2) (hk : 0 < k) :
    rho n (p^(k+1)) = rho n (p^k) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (pow_dvd_pow p (show k ≤ k+1 by omega)) (ZMod (p^k))
  have ker (x : ZMod (p^(k+1))) (hx : f x = 0) : x^2=0 := by
    rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff] at hx
    rw [←ZMod.natCast_zmod_val x,←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact dvd_trans (pow_dvd_pow p (show k+1 ≤ k*2 by omega))
      (by simpa [pow_mul] using pow_dvd_pow_of_dvd hx 2)
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=n) hp (by omega : 0<k+1)).mpr hn
  have h₂ := (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2) hp (by omega : 0<k+1)).mpr h2
  have h := roots_lift f (ZMod.ringHom_surjective f) ker _ hu.neg (by simpa using h₂)
  have e := Equiv.ofBijective _ h
  simpa only [rho_eq_card,map_neg,map_natCast] using Fintype.card_congr e
lemma rho_good_pow {n p : ℕ} (hp : p.Prime) (hn : ¬p ∣ n) (h2 : ¬p∣2) (k : ℕ) :
    rho n (p^(k+1)) = rho n p := by
  induction k with
  | zero => simp
  | succ k ih => exact (rho_good_lift hp hn h2 (Nat.succ_pos _)).trans ih
lemma rho_ramified_pow {n p : ℕ} (hp : p.Prime) (hn : p ∣ n)
    (hs : Squarefree n) (k : ℕ) : rho n (p^(k+2)) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [rho_eq_card,Fintype.card_eq_zero_iff]
  refine ⟨fun x => ?_⟩
  have hx : p^(k+2) ∣ x.val.val^2+n := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    simpa only [ZMod.natCast_zmod_val] using (add_eq_zero_iff_eq_neg.mpr x.property))
  have h2 : p^2 ∣ x.val.val^2+n := dvd_trans (pow_dvd_pow p (by omega : 2≤k+2)) hx
  have h1 : p ∣ x.val.val^2 := (Nat.dvd_add_iff_left hn).mpr
    ((dvd_pow_self p (by decide : 2≠0)).trans h2)
  have hx2 := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h1) 2
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (by
    simpa [sq] using (Nat.dvd_add_iff_right hx2).mpr h2)
lemma rho_prime (n p : ℕ) (hp : p.Prime) (h₂ : p≠2) :
    (rho n p : ℤ) = 1+jacobiSym (-((n:ℕ):ℤ)) p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [←jacobiSym.legendreSym.to_jacobiSym,add_comm,rho_eq_card]
  simpa [Fintype.card_subtype] using legendreSym.card_sqrts p h₂ (-((n:ℕ):ℤ))
lemma rho_four {n : ℕ} (h : n%4=3) : rho n 4=2 := by
  rw [rho_eq_card,show ((n:ℕ):ZMod 4)=3 from by exact_mod_cast (ZMod.natCast_eq_natCast_iff' n 3 4).mpr (by omega)]
  decide
lemma rho_eight {n : ℕ} (h : n%8=3) (k : ℕ) : rho n (2^(k+3))=0 := by
  rw [rho_eq_card,Fintype.card_eq_zero_iff]
  refine ⟨fun x => ?_⟩
  let f := ZMod.castHom (show 8∣2^(k+3) from ⟨2^k,by ring⟩) (ZMod 8)
  have e := congrArg f x.property
  rw [map_pow,map_neg,map_natCast,show ((n:ℕ):ZMod 8)=3 from by exact_mod_cast (ZMod.natCast_eq_natCast_iff' n 3 8).mpr (by omega)] at e
  exact (show ∀ y : ZMod 8, y^2≠ -3 by decide) _ e
/-- Reciprocity for the character of ℚ(√−n), n ≡ 3 mod 4. -/
lemma recip {n p : ℕ} (hn : n%4=3) (hp : Odd p) : jacobiSym (-((n:ℕ):ℤ)) p=jacobiSym p n := by
  have h4 : p%4=1 ∨ p%4=3 := by have := Nat.odd_iff.mp hp; omega
  rw [jacobiSym.neg _ hp,ZMod.χ₄_nat_eq_if_mod_four]
  rcases h4 with h|h
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h (Nat.odd_iff.mpr (by omega))]
    simp [h,Nat.odd_iff.mp hp]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four hn h]
    simp [h,Nat.odd_iff.mp hp]
def squareIndicator : ArithmeticFunction ℤ :=
  ⟨fun m => if m ≠ 0 ∧ IsSquare m then 1 else 0,by simp⟩
lemma coprime_square_iff {a b : ℕ} (hc : a.Coprime b) :
    IsSquare (a*b) ↔ IsSquare a ∧ IsSquare b := by
  have left {x y : ℕ} (hh : x.Coprime y) (hs : IsSquare (x*y)) : IsSquare x := by
    obtain ⟨r,hr⟩ := hs
    obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow
      (by change IsUnit (x.gcd y); rw [hh.gcd_eq_one]; simp : IsUnit (gcd x y))
      (by simpa [sq] using hr : x*y=r^2)
    exact ⟨t,by simpa [sq] using ht⟩
  exact ⟨fun h => ⟨left hc h,left hc.symm (mul_comm a b ▸ h)⟩,fun h => h.1.mul h.2⟩
lemma squareIndicator_mult : squareIndicator.IsMultiplicative := by
  refine ⟨by simp [squareIndicator],?_⟩
  intro a b h
  simp only [squareIndicator,ArithmeticFunction.coe_mk,mul_ne_zero_iff,coprime_square_iff h]
  split_ifs <;> simp_all
lemma square_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    IsSquare (p^j) ↔ Even j := by
  constructor
  · rintro ⟨b,hb⟩
    rw [←sq] at hb
    have hv := congrArg (fun n : ℕ => n.factorization p) hb
    change (p^j).factorization p = (b^2).factorization p at hv
    rw [Nat.factorization_pow_self hp,Nat.factorization_pow] at hv
    simp only [Finsupp.smul_apply,smul_eq_mul] at hv
    exact ⟨b.factorization p,by omega⟩
  · rintro ⟨k,rfl⟩
    exact ⟨p^k,pow_add p k k⟩
/-- The number of primitive roots of x² ≡ −n modulo m. -/
noncomputable def primRoots (n : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun m => if m%4=2 then 0 else (rho n m:ℤ),by simp [rho_zero]⟩
lemma primRoots_mult (n : ℕ) : (primRoots n).IsMultiplicative := by
  refine ⟨by simp [primRoots,rho_one],?_⟩
  intro a b h
  simp only [primRoots,ArithmeticFunction.coe_mk]
  have odd_of {x y : ℕ} (hc : x.Coprime y) (hx : x%4=2) : y%4=1 ∨ y%4=3 := by
    by_contra hy
    have h2a : 2∣x := by omega
    have h2b : 2∣y := by omega
    have := Nat.dvd_gcd h2a h2b
    rw [hc.gcd_eq_one] at this; omega
  by_cases ha : a%4=2
  · have hb := odd_of h ha
    have : (a*b)%4=2 := by rw [Nat.mul_mod,ha]; rcases hb with e|e <;> rw [e]
    simp [ha,this]
  by_cases hb : b%4=2
  · have ha' := odd_of h.symm hb
    have : (a*b)%4=2 := by rw [Nat.mul_mod,hb]; rcases ha' with e|e <;> rw [e]
    simp [hb,this]
  have : (a*b)%4≠2 := by
    rw [Nat.mul_mod]
    have ea : a%4=0 ∨ a%4=1 ∨ a%4=3 := by omega
    have eb : b%4=0 ∨ b%4=1 ∨ b%4=3 := by omega
    rcases ea with e|e|e <;> rcases eb with e'|e'|e' <;> rw [e,e'] <;> decide
  simp [ha,hb,this,rho_mul n h]
noncomputable def localRoots (n p k : ℕ) : ℤ :=
  ∑ j ∈ range (k+1),if Even j then primRoots n (p^(k-j)) else 0
lemma convolution_pow (n p k : ℕ) (hp : p.Prime) :
    (primRoots n*squareIndicator) (p^k)=localRoots n p k := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal' (fun x y => primRoots n x*squareIndicator y),
    Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro j hj
  have hjk : j≤k := by simpa using hj
  simp [squareIndicator,Nat.pow_div hjk hp.pos,hp.ne_zero,square_prime_pow hp,mul_ite]
lemma localRoots_step (n p k : ℕ) :
    localRoots n p (k+2) = primRoots n (p^(k+2)) + localRoots n p k := by
  unfold localRoots
  rw [sum_range_succ',sum_range_succ']
  simp only [Even.zero,if_true,Nat.sub_zero,zero_add,Nat.not_even_one,if_false,add_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp [Nat.even_add]
lemma localRoots_zero (n p : ℕ) : localRoots n p 0=1 := by
  unfold localRoots
  rw [sum_range_one]
  simp [primRoots,rho_one]
lemma localRoots_one (n p : ℕ) : localRoots n p 1=primRoots n p := by
  simp [localRoots,sum_range_succ]
lemma primRoots_odd (n : ℕ) {a : ℕ} (ha : Odd a) : primRoots n a=rho n a := by
  have := Nat.odd_iff.mp ha
  simp only [primRoots,ArithmeticFunction.coe_mk]
  rw [if_neg (by omega)]
/-- The character (·/n) and the divisor sums of the reduction. -/
def chi (n : ℕ) (hn : 1<n) : ArithmeticFunction ℤ := ⟨fun e => jacobiSym e n,by simp [jacobiSym.zero_left hn]⟩
lemma chi_mult (n : ℕ) (hn : 1<n) : (chi n hn).IsMultiplicative :=
  ⟨by simp [chi],fun _ => by simp [chi,jacobiSym.mul_left]⟩
lemma rcount_eq (n : ℕ) (hn : 1<n) (m : ℕ) :
    (chi n hn*(ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m=TunnellIdealHNF.rcount n m := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]; rfl
lemma rcount_prime_pow (n p k : ℕ) (hp : p.Prime) :
    TunnellIdealHNF.rcount n (p^k)=∑ j∈range (k+1),(jacobiSym p n)^j := by
  rw [TunnellIdealHNF.rcount,Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro j _
  rw [Nat.cast_pow,jacobiSym.pow_left]
lemma localRoots_eq {n : ℕ} (hs : Squarefree n) (h8 : n%8=3) (p k : ℕ) (hp : p.Prime) (h2 : p≠2) :
    localRoots n p k = ∑ j ∈ range (k+1),(jacobiSym p n)^j := by
  have ho := hp.odd_of_ne_two h2
  have hw : jacobiSym (-((n:ℕ):ℤ)) p=jacobiSym p n := recip (by omega) ho
  have hp2 : ¬p∣2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  induction k using Nat.twoStepInduction with
  | zero => simp [localRoots_zero]
  | one => rw [localRoots_one,primRoots_odd n ho,rho_prime n p hp h2,hw]; simp [sum_range_succ]
  | more k ih _ =>
    rw [localRoots_step,ih,sum_range_succ (n:=k+2),sum_range_succ (n:=k+1)]
    suffices h : (primRoots n (p^(k+2)):ℤ) = (jacobiSym p n)^(k+1) * (1+jacobiSym p n) by
      rw [h,pow_succ (jacobiSym (p:ℤ) n) (k+1)]
      ring
    rw [primRoots_odd n ho.pow]
    by_cases hz : p∣n
    · have h0 : jacobiSym (p:ℤ) n=0 := by
        haveI : NeZero n := ⟨by omega⟩
        apply jacobiSym.eq_zero_iff_not_coprime.mpr
        rw [Int.gcd_natCast_natCast,Nat.gcd_eq_left hz]; exact hp.ne_one
      simp [rho_ramified_pow hp hz hs,h0]
    · have hc : Int.gcd (p:ℤ) n=1 := by
        rw [Int.gcd_natCast_natCast]; exact (hp.coprime_iff_not_dvd.mpr hz)
      rw [rho_good_pow hp hz hp2 (k+1),rho_prime n p hp h2,hw]
      rcases jacobiSym.eq_one_or_neg_one hc with h|h <;> rw [h] <;> simp
/-- The 2-adic factor: 1 + 2·4^(−s). -/
def tw : ArithmeticFunction ℤ := ⟨fun m => if m=1 then 1 else if m=4 then 2 else 0,by simp⟩
lemma tw_mult : tw.IsMultiplicative := by
  refine ⟨by simp [tw],?_⟩
  intro a b h
  simp only [tw,ArithmeticFunction.coe_mk]
  by_cases ha : a=1
  · subst ha; simp
  by_cases hb : b=1
  · subst hb; simp
  have h1 : a*b≠1 := fun e => ha (Nat.eq_one_of_mul_eq_one_right e)
  have h4 : a*b≠4 := by
    intro e
    have hd : a∣4 := ⟨b,e.symm⟩
    have hle := Nat.le_of_dvd (by norm_num) hd
    interval_cases a
    · omega
    · omega
    · have : b=2 := by omega
      subst this; revert h; decide
    · omega
    · omega
  have h44 : ¬(a=4 ∧ b=4) := by rintro ⟨rfl,rfl⟩; revert h; decide
  rw [if_neg h1,if_neg h4,if_neg ha,if_neg hb]
  by_cases a4 : a=4 <;> by_cases b4 : b=4 <;> simp [a4,b4]
  exact h44 ⟨a4,b4⟩
lemma twist_apply (n : ℕ) (hn : 1<n) {m : ℕ} (hm : 0 < m) :
    (tw*(chi n hn*(ArithmeticFunction.zeta : ArithmeticFunction ℤ))) m=
      TunnellIdealHNF.rcount n m+if 4∣m then 2*TunnellIdealHNF.rcount n (m/4) else 0 := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
    (fun x y => tw x*(chi n hn*(ArithmeticFunction.zeta : ArithmeticFunction ℤ)) y)]
  simp_rw [rcount_eq]
  have hterm (x : ℕ) : tw x*TunnellIdealHNF.rcount n (m/x)=
      (if x=1 then TunnellIdealHNF.rcount n m else 0)+(if x=4 then 2*TunnellIdealHNF.rcount n (m/4) else 0) := by
    by_cases h1 : x=1
    · subst h1; simp [tw]
    by_cases h4 : x=4
    · subst h4; simp [tw]
    simp [tw,h1,h4]
  simp_rw [hterm]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
  simp [Nat.mem_divisors,hm.ne']
lemma alternating (k : ℕ) : ∑ j∈range (k+1),(-1:ℤ)^j=if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    by_cases h : Even k
    · have h' : ¬Even (k+1) := by rw [Nat.even_add_one]; exact not_not.mpr h
      rw [if_pos h,if_neg h',Odd.neg_one_pow (Nat.not_even_iff_odd.mp h')]; norm_num
    · have h' : Even (k+1) := by rw [Nat.even_add_one]; exact h
      rw [if_neg h,if_pos h',Even.neg_one_pow h']; norm_num
lemma two_weight {n : ℕ} (h8 : n%8=3) : jacobiSym ((2:ℕ):ℤ) n= -1 := by
  have h := jacobiSym.at_two (b:=n) (Nat.odd_iff.mpr (by omega))
  rw [ZMod.χ₈_nat_eq_if_mod_eight] at h
  rw [Nat.cast_ofNat,h]; simp [show n%2≠0 by omega,show ¬(n%8=1 ∨ n%8=7) by omega]
lemma local_two {n : ℕ} (h8 : n%8=3) (k : ℕ) :
    localRoots n 2 k=TunnellIdealHNF.rcount n (2^k)+if 4∣2^k then 2*TunnellIdealHNF.rcount n (2^k/4) else 0 := by
  have r (j : ℕ) : TunnellIdealHNF.rcount n (2^j)=if Even j then 1 else 0 := by
    rw [rcount_prime_pow n 2 j Nat.prime_two,two_weight h8,alternating]
  have L (j : ℕ) : localRoots n 2 (j+2)=if Even j then 3 else 0 := by
    induction j using Nat.twoStepInduction with
    | zero =>
      rw [localRoots_step,localRoots_zero]
      simp [primRoots,rho_four (show n%4=3 by omega)]
    | one =>
      rw [localRoots_step,localRoots_one]
      have e8 := rho_eight h8 0
      simp only [primRoots,ArithmeticFunction.coe_mk]
      norm_num at e8 ⊢
      rw [e8]
    | more j ih _ =>
      rw [localRoots_step,ih]
      have e8 := rho_eight h8 (j+1)
      have hm : (2^(j+2+2))%4≠2 := by
        have : 2^(j+2+2)=4*2^(j+2) := by ring
        omega
      simp only [primRoots,ArithmeticFunction.coe_mk,if_neg hm]
      rw [show j+2+2=j+1+3 by ring,e8]
      simp [Nat.even_add]
  rcases k with _|_|k
  · rw [localRoots_zero]; simp [TunnellIdealHNF.rcount]
  · have r1 := r 1
    rw [pow_one] at r1
    rw [localRoots_one]; simp [primRoots,r1]
  · have hd : 4∣2^(k+2) := ⟨2^k,by ring⟩
    have hq : 2^(k+2)/4=2^k := by rw [show 2^(k+2)=4*2^k by ring]; exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [L,if_pos hd,hq,r,r]
    by_cases h : Even k <;> simp [h,Nat.even_add]
theorem primRoots_convolution {n : ℕ} (hs : Squarefree n) (h8 : n%8=3) :
    primRoots n*squareIndicator=tw*(chi n (by omega)*(ArithmeticFunction.zeta : ArithmeticFunction ℤ)) := by
  have hn1 : 1<n := by omega
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ ((primRoots_mult n).mul squareIndicator_mult) _
    (tw_mult.mul ((chi_mult n hn1).mul ArithmeticFunction.isMultiplicative_zeta.natCast))).mpr
  intro p k hp
  rw [convolution_pow n p k hp,twist_apply n hn1 (pow_pos hp.pos k)]
  by_cases h2 : p=2
  · subst h2; exact local_two h8 k
  · have h4 : ¬4∣p^k := by
      intro h
      have : 2∣p^k := (show 2∣4 by norm_num).trans h
      exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow this)).symm
    rw [if_neg h4,add_zero,localRoots_eq hs h8 p k hp h2,rcount_prime_pow n p k hp]
end TunnellRankin
end

/- TunnellInvertibleIdealCount -/
section
namespace TunnellIdealHNF
open Finset TunnellRankin
/-- The number of invertible ideals of norm m of the order of conductor 2. -/
theorem inv_ideal_count {n m : ℕ} (hs : Squarefree n) (h8 : n%8=3) (hm : 0 < m) :
    (Nat.card (InvIdeals n m):ℤ)=rcount n m+if 4∣m then 2*rcount n (m/4) else 0 := by
  classical
  have hn : 0<n := by omega
  rw [←twist_apply n (by omega) hm,←primRoots_convolution hs h8,card_invIdeals hn hm,
    ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => primRoots n x*squareIndicator y),
    divisors,sum_filter]
  push_cast
  apply sum_congr rfl
  intro a ha
  have hap := Nat.pos_of_mem_divisors ha
  obtain ⟨hdiv,hm0⟩ := Nat.mem_divisors.mp ha
  have hq : 0 < m / a := Nat.div_pos (Nat.le_of_dvd hm hdiv) hap
  letI : NeZero a := ⟨hap.ne'⟩
  have h : (roots n a).card=rho n a := by
    rw [roots_zmod _ _ hap,rho_eq_card,Fintype.card_subtype]
  rw [prim_roots hs h8 hap,h]
  simp only [primRoots,squareIndicator,ArithmeticFunction.coe_mk]
  by_cases hsq : IsSquare (m/a) <;> by_cases h4 : a%4=2 <;> simp [hsq,h4,hq.ne']
end TunnellIdealHNF
end
