import OMADev.Geo3.G24

/- TunnellWeightCount -/
section
namespace TunnellWeightCount
open TunnellIdealHNF TunnellIdealFormBasis TunnellOddDiscriminant TunnellOddGlueCoordinates TunnellRamifiedLines
open TunnellGluePacket TunnellIntegralPacket TunnellLineCoefficient TunnellTraceChoices TunnellUniformBasis
open TunnellIdealThetaExpansion TunnellGenusCharacter
noncomputable section
variable {n : ℕ}
private instance prime (i : P n) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
/-- The conditions of the count of the statement for two forms (a, b), (a′, b′), a point of each form
lattice and a family of roots. -/
def Cond (N : ℕ) (i : ℕ×ℤ×ℕ×ℤ) (m : ℕ) (u : (ℤ×ℤ)×(ℤ×ℤ)×((p : ↥N.primeFactors) → ZMod p.val)) : Prop :=
  (N:ℤ)∣i.1*u.1.1+i.2.1*u.1.2 ∧ (N:ℤ)∣i.2.2.1*u.2.1.1+i.2.2.2*u.2.1.2 ∧
  ((i.1*u.1.1+i.2.1*u.1.2)^2+N*u.1.2^2)*i.2.2.1+8*((i.2.2.1*u.2.1.1+i.2.2.2*u.2.1.2)^2+N*u.2.1.2^2)*i.1=(N:ℤ)^2*m*i.1*i.2.2.1 ∧
  ∀ p, (i.1:ZMod p.val)*u.2.2 p^2= -8*i.2.2.1 ∧ (i.2.2.1:ZMod p.val)*u.1.2=u.2.2 p*i.1*u.2.1.2
def W (N : ℕ) (i : ℕ×ℤ×ℕ×ℤ) (m : ℕ) : ℕ := Nat.card {u // Cond N i m u}
variable {I J : Ideal (R n)}
lemma unit_a (L : Basis n I) (i : P n) : ((L.a:ℕ):ZMod i.val)≠0 := by
  have h := (L.atPrime i).unit
  change (((L.a:ℕ):ℤ):ZMod i.val)≠0 at h
  rwa [Int.cast_natCast] at h
lemma admissible_iff (hn : Squarefree n) (L : Basis n I) (X : ℤ×ℤ) :
    (∀ i : P n, admissible (L.atPrime i) (L.basis X)) ↔ (n:ℤ)∣L.a*X.1+L.b*X.2 := by
  have key (i : P n) : admissible (L.atPrime i) (L.basis X) ↔
      (((L.a:ℤ)*X.1+L.b*X.2:ℤ):ZMod i.val)=0 ∧ ((L.b*X.1+L.c*X.2:ℤ):ZMod i.val)=0 := by
    change pairing (((L.a:ℕ):ℤ):ZMod i.val) L.b L.c (redPair (L.basis.symm (L.basis X)))=0 ↔ _
    rw [L.basis.symm_apply_apply]
    unfold pairing redPair
    rw [Prod.mk_eq_zero]; push_cast; rfl
  constructor
  · intro h
    apply int_dvd hn
    intro i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((key i).mp (h i)).1
  · intro h i
    have hp : ((i.val:ℕ):ℤ)∣(n:ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors i.property
    have h1 : (((L.a:ℤ)*X.1+L.b*X.2:ℤ):ZMod i.val)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hp.trans h)
    refine (key i).mpr ⟨h1,?_⟩
    have hn0 : ((n:ℤ):ZMod i.val)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp
    have e : (L.a:ℤ)*(L.b*X.1+L.c*X.2)=L.b*((L.a:ℤ)*X.1+L.b*X.2)+(n:ℤ)*X.2 := by linear_combination X.2*L.det
    have e' := congrArg (fun z:ℤ => (z:ZMod i.val)) e
    simp only [Int.cast_mul,Int.cast_add] at e' h1 ⊢
    rw [h1,hn0] at e'
    have hu : ((L.a:ℤ):ZMod i.val)≠0 := by rw [Int.cast_natCast]; exact unit_a L i
    have hz : ((L.a:ℤ):ZMod i.val)*((L.b:ZMod i.val)*X.1+L.c*X.2)=0 := by rw [e']; ring
    exact (mul_eq_zero.mp hz).resolve_left hu
lemma val_quad (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I) (L : Basis n I) (X : ℤ×ℤ) :
    (L.a:ℤ)*(valence (L.basis X):ℤ)=((L.a:ℤ)*X.1+L.b*X.2)^2+(n:ℤ)*X.2^2 := by
  have e := L.norm X
  rw [norm_valZ hn h2 hI,mul_comm] at e
  have h : (valence (L.basis X):ℤ)=quad (L.a:ℤ) L.b L.c X :=
    mul_left_cancel₀ (show (normI I:ℤ)≠0 by exact_mod_cast (normI_positive (by omega) I hI.1).ne') e
  rw [h]; unfold quad; linear_combination X.2^2*L.det
/-- The conditions of the statement are the conditions on the root family and the point of I × J. -/
theorem cond_iff (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I) (hJ : IsInv J) (U : Basis n I) (V : Basis n J)
    (m : ℕ) (X Y : ℤ×ℤ) (t : (i : P n) → ZMod i.val) :
    Cond n (U.a,U.b,V.a,V.b) m (X,Y,t) ↔ (∀ i, t i^2=parameter U.atPrime V.atPrime i) ∧
      good U.atPrime V.atPrime (U.basis X,V.basis Y) ∧
      packet U.atPrime V.atPrime (U.basis X,V.basis Y)∈linePacket t ∧ value (U.basis X,V.basis Y)=(n:ℤ)^2*m := by
  have ha : (U.a:ℤ)≠0 := by exact_mod_cast U.pos.ne'
  have ha' : (V.a:ℤ)≠0 := by exact_mod_cast V.pos.ne'
  have hgood : good U.atPrime V.atPrime (U.basis X,V.basis Y) ↔
      (n:ℤ)∣U.a*X.1+U.b*X.2 ∧ (n:ℤ)∣V.a*Y.1+V.b*Y.2 := by
    rw [←admissible_iff hn U X,←admissible_iff hn V Y]
    exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩
  have hval : value (U.basis X,V.basis Y)=(n:ℤ)^2*m ↔
      (((U.a:ℤ)*X.1+U.b*X.2)^2+(n:ℤ)*X.2^2)*V.a+8*(((V.a:ℤ)*Y.1+V.b*Y.2)^2+(n:ℤ)*Y.2^2)*U.a=(n:ℤ)^2*m*U.a*V.a := by
    have e₁ := val_quad hn h2 hI U X
    have e₂ := val_quad hn h2 hJ V Y
    unfold value
    constructor
    · intro h; rw [←e₁,←e₂]; linear_combination (U.a:ℤ)*V.a*h
    · intro h
      apply mul_left_cancel₀ (mul_ne_zero ha ha')
      rw [←e₁,←e₂] at h; linear_combination h
  have hroot (i : P n) : t i^2=parameter U.atPrime V.atPrime i ↔ (U.a:ZMod i.val)*t i^2= -8*V.a := by
    change t i^2= -(8:ZMod i.val)*(((V.a:ℕ):ℤ):ZMod i.val)/(((U.a:ℕ):ℤ):ZMod i.val) ↔ _
    rw [Int.cast_natCast,Int.cast_natCast,eq_div_iff (unit_a U i),mul_comm]
  have hline (i : P n) : (packet U.atPrime V.atPrime (U.basis X,V.basis Y) i).1=t i*(packet U.atPrime V.atPrime (U.basis X,V.basis Y) i).2 ↔
      (V.a:ZMod i.val)*X.2=t i*U.a*Y.2 := by
    change coord (((U.a:ℕ):ℤ)) (U.basis.symm (U.basis X))=t i*coord (((V.a:ℕ):ℤ)) (V.basis.symm (V.basis Y)) ↔ _
    rw [U.basis.symm_apply_apply,V.basis.symm_apply_apply]
    unfold coord
    rw [Int.cast_natCast,Int.cast_natCast]
    have hu := unit_a U i; have hv := unit_a V i
    constructor
    · intro h; field_simp at h; linear_combination h
    · intro h; field_simp; linear_combination h
  unfold Cond
  dsimp only
  rw [hgood,hval]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨fun i => (hroot i).mpr (h₄ i).1,⟨h₁,h₂⟩,fun i => (hline i).mpr (h₄ i).2,h₃⟩
  · rintro ⟨h₁,⟨h₂,h₃⟩,h₄,h₅⟩
    exact ⟨h₂,h₃,h₅,fun i => ⟨(hroot i).mp (h₁ i),(hline i).mp (h₄ i)⟩⟩
lemma sq_bound {x K : ℤ} (h : x^2≤K) : abs (x)≤K := by
  have h1 := Int.le_self_sq x
  have h2 := Int.le_self_sq (-x)
  rw [neg_sq] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma form_bound {a : ℕ} {b x₁ x₂ N K : ℤ} (ha : 0<a) (hN : 1≤N) (hK : ((a:ℤ)*x₁+b*x₂)^2+N*x₂^2≤K) :
    abs (x₁)≤K*(1+abs (b)) ∧ abs (x₂)≤K := by
  have h2 : x₂^2≤K := by nlinarith [sq_nonneg x₂,sq_nonneg ((a:ℤ)*x₁+b*x₂)]
  have hs : ((a:ℤ)*x₁+b*x₂)^2≤K := by nlinarith [sq_nonneg x₂]
  have b2 := sq_bound h2
  have bs := sq_bound hs
  refine ⟨?_,b2⟩
  have ha1 : (1:ℤ)≤a := by exact_mod_cast ha
  have e : (a:ℤ)*x₁=((a:ℤ)*x₁+b*x₂)-b*x₂ := by ring
  have h3 : abs ((a:ℤ)*x₁)≤K+abs (b)*K := by
    rw [e]
    calc abs (((a:ℤ)*x₁+b*x₂)-b*x₂)≤abs ((a:ℤ)*x₁+b*x₂)+abs (b*x₂) := abs_sub _ _
         _≤K+abs (b)*K := by rw [abs_mul]; exact add_le_add bs (mul_le_mul_of_nonneg_left b2 (abs_nonneg b))
  have h4 : abs (x₁)≤abs ((a:ℤ)*x₁) := by
    rw [abs_mul,abs_of_pos (by linarith : (0:ℤ)<a)]
    nlinarith [abs_nonneg x₁]
  linarith
lemma finite_cond (hn : 0<n) (i : ℕ×ℤ×ℕ×ℤ) (h1 : 0 < i.1) (h2 : 0 < i.2.2.1) (m : ℕ) : Finite {u // Cond n i m u} := by
  let K : ℤ := (n:ℤ)^2*m*i.1*i.2.2.1
  let B : ℤ := K*(1+abs (i.2.1))+K*(1+abs (i.2.2.2))
  have hfin : (((Set.Icc (-B) B ×ˢ Set.Icc (-B) B) ×ˢ ((Set.Icc (-B) B ×ˢ Set.Icc (-B) B) ×ˢ
      (Set.univ : Set ((p : ↥n.primeFactors) → ZMod p.val)))) : Set ((ℤ×ℤ)×(ℤ×ℤ)×((p : ↥n.primeFactors) → ZMod p.val))).Finite :=
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).prod (((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).prod Set.finite_univ)
  apply Set.finite_coe_iff.mpr
  apply hfin.subset
  rintro ⟨⟨x₁,x₂⟩,⟨y₁,y₂⟩,t⟩ ⟨_,_,he,_⟩
  dsimp only at he
  have ha : (1:ℤ) ≤ i.1 := by exact_mod_cast h1
  have ha' : (1:ℤ) ≤ i.2.2.1 := by exact_mod_cast h2
  have hN : (1:ℤ)≤n := by exact_mod_cast hn
  have p₁ : 0≤((i.1:ℤ)*x₁+i.2.1*x₂)^2+(n:ℤ)*x₂^2 := by positivity
  have p₂ : 0≤((i.2.2.1:ℤ)*y₁+i.2.2.2*y₂)^2+(n:ℤ)*y₂^2 := by positivity
  have e₁ : ((i.1:ℤ)*x₁+i.2.1*x₂)^2+(n:ℤ)*x₂^2≤K := by nlinarith
  have e₂ : ((i.2.2.1:ℤ)*y₁+i.2.2.2*y₂)^2+(n:ℤ)*y₂^2≤K := by nlinarith
  obtain ⟨bx₁,bx₂⟩ := form_bound h1 hN e₁
  obtain ⟨by₁,by₂⟩ := form_bound h2 hN e₂
  have hK : 0≤K := le_trans (abs_nonneg _) bx₂
  have c₁ : 0≤K*(1+abs (i.2.1)) := mul_nonneg hK (by positivity)
  have c₂ : 0≤K*(1+abs (i.2.2.2)) := mul_nonneg hK (by positivity)
  have d₁ : K≤K*(1+abs (i.2.1)) := by nlinarith [abs_nonneg i.2.1]
  have d₂ : K≤K*(1+abs (i.2.2.2)) := by nlinarith [abs_nonneg i.2.2.2]
  refine ⟨⟨?_,?_⟩,⟨⟨?_,?_⟩,Set.mem_univ _⟩⟩
  · exact Set.mem_Icc.mpr (abs_le.mp (by linarith))
  · exact Set.mem_Icc.mpr (abs_le.mp (by linarith))
  · exact Set.mem_Icc.mpr (abs_le.mp (by linarith))
  · exact Set.mem_Icc.mpr (abs_le.mp (by linarith))
/-- The weight of a pair of ideals with uniform bases is the count of the statement for their forms. -/
theorem weight_eq_W (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I) (hJ : IsInv J) (U : Basis n I) (V : Basis n J)
    (m : ℕ) : weight U.atPrime V.atPrime m=W n (U.a,U.b,V.a,V.b) m := by
  classical
  have hfin : Finite {u // Cond n (U.a,U.b,V.a,V.b) m u} := finite_cond (show 0<n by omega) (U.a,U.b,V.a,V.b) U.pos V.pos m
  let E : {u // Cond n (U.a,U.b,V.a,V.b) m u} ≃
      Σ r : Roots (parameter U.atPrime V.atPrime), lineShell U.atPrime V.atPrime m r.val :=
    { toFun := fun u => ⟨⟨u.val.2.2,((cond_iff hn h2 hI hJ U V m u.val.1 u.val.2.1 u.val.2.2).mp u.property).1⟩,
        ⟨(U.basis u.val.1,V.basis u.val.2.1),((cond_iff hn h2 hI hJ U V m u.val.1 u.val.2.1 u.val.2.2).mp u.property).2⟩⟩
      invFun := fun x => ⟨(U.basis.symm x.2.val.1,V.basis.symm x.2.val.2,x.1.val),
        (cond_iff hn h2 hI hJ U V m _ _ _).mpr ⟨x.1.property,by
          rw [U.basis.apply_symm_apply,V.basis.apply_symm_apply]; exact x.2.property⟩⟩
      left_inv := by
        rintro ⟨⟨X,Y,t⟩,hu⟩
        apply Subtype.ext
        simp only [AddEquiv.symm_apply_apply]
      right_inv := by
        rintro ⟨⟨t,ht⟩,⟨⟨x₁,x₂⟩,hx⟩⟩
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext ?_ ?_)))
        · exact U.basis.apply_symm_apply x₁
        · exact V.basis.apply_symm_apply x₂ }
  have hF (r : Roots (parameter U.atPrime V.atPrime)) : Finite (lineShell U.atPrime V.atPrime m r.val) :=
    Finite.of_injective (fun x => E.symm ⟨r,x⟩) (fun x y h => by
      have h' := E.symm.injective h
      exact eq_of_heq (Sigma.mk.inj h').2)
  unfold weight W
  rw [Nat.card_congr E,Nat.card_sigma]
end
end TunnellWeightCount
end
