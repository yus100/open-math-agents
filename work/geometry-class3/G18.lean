import OMADev.Geo3.G17

/- TunnellQuarterTurnFrames -/
section
namespace TunnellReferenceGenus
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellPairComponents
noncomputable section
lemma conj_gq' {a' : Q} (ha : a'∈O) : ∃ a∈O, a*gq=gq*a' := by
  obtain ⟨⟨a₀,a₁,a₂,a₃⟩,rfl⟩ := ha
  refine ⟨lip (a₀,a₁,-a₃,a₂),⟨_,rfl⟩,?_⟩
  rw [gq_lip,lip_mul,lip_mul]
  congr 1
  simp only [Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩
/-- Conjugation by 1 + i carries intertwiners to intertwiners of the quarter turns. -/
lemma J_gq_eq (v t : Triple) : J v t*line gq=line gq*J (tau v) (tau t) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Submodule.mem_mul_span_singleton.mp hx
    obtain ⟨a',ha',e⟩ := conj_gq ha.1
    rw [e]
    refine Submodule.mem_span_singleton_mul.mpr ⟨a',⟨ha',?_⟩,rfl⟩
    apply mul_left_cancel₀ gq_ne
    have hc : TunnellHurwitz.pure (-t)*a=a*TunnellHurwitz.pure (-v) := by rw [pure_neg,pure_neg,neg_mul,mul_neg,ha.2]
    calc gq*(TunnellHurwitz.pure (tau t)*a')=TunnellHurwitz.pure (-t)*(gq*a') := by rw [←mul_assoc,←gq_tau,mul_assoc]
         _=a*(TunnellHurwitz.pure (-v)*gq) := by rw [←e,←mul_assoc,hc,mul_assoc]
         _=gq*(a'*TunnellHurwitz.pure (tau v)) := by rw [gq_tau,←mul_assoc,e,mul_assoc]
  · intro x hx
    obtain ⟨a',ha',rfl⟩ := Submodule.mem_span_singleton_mul.mp hx
    obtain ⟨a,ha,e⟩ := conj_gq' ha'.1
    rw [←e]
    refine Submodule.mem_mul_span_singleton.mpr ⟨a,⟨ha,?_⟩,rfl⟩
    apply mul_right_cancel₀ gq_ne
    calc TunnellHurwitz.pure t*a*gq=TunnellHurwitz.pure t*(gq*a') := by rw [mul_assoc,e]
         _= -(gq*(TunnellHurwitz.pure (tau t)*a')) := by rw [←mul_assoc,gq_anti t,neg_mul,mul_assoc]
         _= -(gq*(a'*TunnellHurwitz.pure (tau v))) := by rw [ha'.2]
         _=a*TunnellHurwitz.pure v*gq := by rw [←mul_assoc,←e,mul_assoc a,mul_assoc a,gq_anti v,mul_neg]
lemma J_Ja {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v t : Triple} (hv : v∈shell n) : J v t*Ja v v=Ja v t := by
  calc J v t*(line gq*J v (tau v))=(J v t*line gq)*J v (tau v) := (mul_assoc ..).symm
       _=line gq*(J (tau v) (tau t)*J v (tau v)) := by rw [J_gq_eq,mul_assoc]
       _=_ := by rw [J_comp hn h2 hv (tau_shell hv)]
lemma Ja_J {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {s v t : Triple} (hs : s∈shell n) (hv : v∈shell n) :
    Ja v t*J s v=Ja s t := by
  change line gq*J v (tau t)*J s v=line gq*J s (tau t)
  rw [mul_assoc,J_comp hn h2 hs hv]
end
end TunnellReferenceGenus
end

/- TunnellFramedGlue -/
section
namespace TunnellFramedGlue
open TunnellHurwitz TunnellToricClass TunnellShell TunnellToricLocal TunnellPairComponents TunnellRamifiedSwitch
open TunnellIdealGluings TunnellSwitchComponents TunnellFilteredGlue TunnellGlueMaximal TunnellEmbeddedIdeals
open TunnellIdealHNF TunnellRamifiedClasses TunnellCMGluing TunnellReferenceGenus
noncomputable section
variable {n : ℕ} {v : Triple} (hv : v∈shell n)
lemma inf_twist (hn : Squarefree n) (h2 : n%8=3) {A B : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B)
    {D E : Lattice} (hD : bimod v D) (hE : bimod v E) :
    sandwich hv A B (D ⊓ E)=sandwich hv A B D ⊓ sandwich hv A B E := by
  obtain ⟨A',hA',eA⟩ := (image_isIdeal hn h2 hv A hA).2.2.2
  obtain ⟨B',hB',eB⟩ := (image_isIdeal hn h2 hv B hB).2.2.2
  have eA' := (ideals_comm hn hv hA' (center_image hv A)).trans eA
  have eB' := (ideals_comm hn hv hB' (center_image hv B)).trans eB
  have tr (X : Lattice) (hX : bimod v X) : A'*sandwich hv A B X*B'=X := by
    calc _=(A'*image hv A)*X*(image hv B*B') := by simp only [sandwich,mul_assoc]
         _=_ := by rw [eA',eB,hX]
  let Y := sandwich hv A B D ⊓ sandwich hv A B E
  have hb : A'*Y*B'≤D ⊓ E := le_inf ((mul_le_mul_left (mul_le_mul_right inf_le_left _) _).trans_eq (tr D hD))
      ((mul_le_mul_left (mul_le_mul_right inf_le_right _) _).trans_eq (tr E hE))
  refine le_antisymm (le_inf (mul_le_mul_left (mul_le_mul_right inf_le_left _) _) (mul_le_mul_left (mul_le_mul_right inf_le_right _) _)) ?_
  have hR : 1≤J v v := Submodule.one_le.mpr (one_J v)
  calc Y=1*Y*1 := by rw [one_mul,mul_one]
       _≤J v v*Y*J v v := mul_le_mul' (mul_le_mul_left hR _) hR
       _=sandwich hv A B (A'*Y*B') := by
         calc _=(image hv A*A')*Y*(B'*image hv B) := by rw [eA,eB']
              _=_ := by simp only [sandwich,mul_assoc]
       _≤_ := mul_le_mul_left (mul_le_mul_right hb _) _
lemma scalar_twist (A B : Ideal (TunnellIdealHNF.R n)) (u : Q) (hu : ∀ q:Q,u*q=q*u) (D : Lattice) :
    sandwich hv A B (line u*D)=line u*sandwich hv A B D := by
  unfold sandwich; rw [←mul_assoc (image hv A),←line_central u hu]; simp only [mul_assoc]
lemma frame {a b : Q} {A B : Ideal (TunnellIdealHNF.R n)} {s t : Triple} (hn : Squarefree n) (h2 : n%8=3) (hs : s∈shell n)
    (eA : image hv A=line a*J v s) (eB : image hv B=line b*J v t) :
    sandwich hv B (conjugate A) (binary v)=line b*pairL s t*line (star a) := by
  have one (L : Lattice) : sandwich hv B (conjugate A) L=line b*(J v t*L*J s v)*line (star a) := by
    simp only [sandwich,eB,conj_frame hv eA,mul_assoc]
  have e₁ : J v t*J v v*J s v=J s t := by rw [J_comp hn h2 hv hv,J_comp hn h2 hs hv]
  have h₁ : J v t*Ja v v=Ja v t := J_Ja hn h2 hv
  have h₂ : Ja v t*J s v=Ja s t := Ja_J hn h2 hs hv
  have H (L : Lattice) : line b*(line 2*L)*line (star a)=line 2*(line b*L*line (star a)) := by
    rw [←mul_assoc (line b),←line_central (2:Q) (fun q => by noncomm_ring)]; simp only [mul_assoc]
  have hdist (D E : Lattice) : sandwich hv B (conjugate A) (D ⊔ E)=sandwich hv B (conjugate A) D ⊔ sandwich hv B (conjugate A) E := by
    unfold sandwich; rw [Submodule.mul_sup,Submodule.sup_mul]
  unfold binary pairL
  rw [hdist,scalar_twist hv _ _ (2:Q) (fun q => by noncomm_ring),one,one,e₁,h₁,h₂,Submodule.mul_sup,Submodule.sup_mul,H]
lemma ram_pass {a : ℕ} (hn : Squarefree n) (h2 : n%8=3) (ha : 0<a) (hd : a∣n) :
    image hv (ram n a)*binary v*image hv (ram n a)=line (a:Q)*binary v := by
  let I := image hv (ram n a)
  have hI := center_image hv (ram n a)
  have Rleft : J v v*I=I := by rw [←image_order hn h2 hv,←image_mul,Ideal.top_mul]
  have Rright : I*J v v=I := by rw [←image_order hn h2 hv,←image_mul,Ideal.mul_top]
  have hanti : Ja v v≤anti v := (Ja_le v v).trans (by rw [←anti_order]; exact inf_le_right)
  have hcomm : Ja v v*I=I*Ja v v := by simpa only [ram_conj ha hd] using anti_ideal (Ja v v) hv hanti (ram n a)
  have ec : binary v*I=I*binary v := by
    unfold binary; rw [Submodule.sup_mul,Submodule.mul_sup,Rleft,Rright,mul_assoc,hcomm,←mul_assoc,←mul_assoc I (line 2),line_central (2:Q) (fun q => by noncomm_ring) I]
  have hII : I*I=line (a:Q)*J v v := by rw [←image_mul,ram_square hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩),principal,image_principal hn h2 hv,map_natCast]
  have hact : J v v*binary v=binary v := by
    have hR : 1≤J v v := Submodule.one_le.mpr (one_J v)
    have e := binary_stable hn h2 hv
    apply le_antisymm
    · calc J v v*binary v=J v v*binary v*1 := (mul_one _).symm
           _≤_ := (mul_le_mul_right hR _).trans e.le
    · simpa only [one_mul] using mul_le_mul_left hR (binary v)
  change I*binary v*I=_
  rw [mul_assoc,ec,←mul_assoc,hII,mul_assoc,hact]
lemma ram_binary {a : ℕ} (hn : Squarefree n) (h2 : n%8=3) (ha : 0<a) (hd : a∣n) (B A : Ideal (TunnellIdealHNF.R n)) :
    sandwich hv (B*ram n a) (conjugate (A*ram n a)) (binary v)=line (a:Q)*sandwich hv B (conjugate A) (binary v) := by
  have h : sandwich hv (B*ram n a) (conjugate (A*ram n a)) (binary v)=sandwich hv B (conjugate A) (image hv (ram n a)*binary v*image hv (ram n a)) := by
    rw [conjugate_mul,ram_conj ha hd,mul_comm (conjugate A)]; simp only [sandwich,image_mul,mul_assoc]
  rw [h,ram_pass hv hn h2 ha hd,scalar_twist hv _ _ _ (Nat.cast_comm a)]
lemma ram_full {a : ℕ} (ha : 0<a) (hd : a∣n) (B A : Ideal (TunnellIdealHNF.R n)) :
    sandwich hv B (conjugate A) (glue hv a)=line (a:Q)⁻¹*sandwich hv (B*ram n a) (conjugate (A*ram n a)) O := by
  rw [base_change,conjugate_mul,ram_conj ha hd,mul_comm (conjugate A)]
end
end TunnellFramedGlue
end

/- TunnellGluePacket -/
section
namespace TunnellGluePacket
open TunnellIdealHNF TunnellIdealFormBasis TunnellOddDiscriminant TunnellOddGlueCoordinates TunnellRamifiedLines
noncomputable section
variable {n d : ℕ} {p : ℕ} [Fact p.Prime] {I J : Ideal (R n)}
def coordinate (L : LocalBasis p I) : I →+ ZMod p where
  toFun x := coord L.A (L.basis.symm x)
  map_zero' := by simp [coord]
  map_add' x y := by simp [coord,add_div]
def admissible (L : LocalBasis p I) (x : I) :=
  pairing (L.A:ZMod p) L.B L.C (redPair (L.basis.symm x))=0
lemma red_zero (x : ℤ×ℤ) : redPair (p:=p) x=0 ↔ ∃ y : ℤ×ℤ, x=(p:ℤ) • y := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.1 p).mp (congrArg Prod.fst h)
    obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.2 p).mp (congrArg Prod.snd h)
    exact ⟨(u,v),Prod.ext hu hv⟩
  · rintro ⟨⟨u,v⟩,rfl⟩; apply Prod.ext <;> simp [redPair,zsmul_eq_mul]
lemma no_coordinate (hp : p∣n) (L : LocalBasis p I) {x : I} (hx : admissible L x) :
    coordinate L x=0 ↔ ∃ y : I, x=(p:ℤ) • y := by
  have hr : (L.A:ZMod p)*(L.C:ZMod p)-(L.B:ZMod p)^2=0 := by
    have e := congrArg (fun x:ℤ => (x:ZMod p)) L.det; push_cast at e; rw [e]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hp
  obtain ⟨r,er⟩ := (radical L.unit hr _).mp hx
  have e : coordinate L x=r := by
    change ((L.basis.symm x).2:ZMod p)/(L.A:ZMod p)=r
    have H := congrArg Prod.snd er
    change ((L.basis.symm x).2:ZMod p)=(L.A:ZMod p)*r at H
    rw [H]; field_simp [L.unit]
  constructor
  · intro he
    rw [←e,he] at er
    obtain ⟨y,hy⟩ := (red_zero (p:=p) _).mp (by change redPair (p:=p) (L.basis.symm x)=(0,0); simpa using er)
    exact ⟨L.basis y,by rw [←map_zsmul,←hy,L.basis.apply_symm_apply]⟩
  · rintro ⟨y,rfl⟩; rw [map_zsmul,zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
lemma admissible_sub (L : LocalBasis p I) {x y : I} (hx : admissible L x) (hy : admissible L y) : admissible L (x-y) := by
  apply Prod.ext
  · have ex := congrArg Prod.fst hx; have ey := congrArg Prod.fst hy
    change _=0; unfold pairing redPair; rw [map_sub]; simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
    change (L.A:ZMod p)*(_-_)+(L.B:ZMod p)*(_-_)=0
    change (L.A:ZMod p)*_+(L.B:ZMod p)*_=0 at ex ey; dsimp only [redPair] at ex ey; linear_combination ex - ey
  · have ex := congrArg Prod.snd hx; have ey := congrArg Prod.snd hy
    change _=0; unfold pairing redPair; rw [map_sub]; simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
    change (L.B:ZMod p)*(_-_)+(L.C:ZMod p)*(_-_)=0
    change (L.B:ZMod p)*_+(L.C:ZMod p)*_=0 at ex ey; dsimp only [redPair] at ex ey; linear_combination ex - ey
private instance prime (i : P d) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
lemma int_dvd (hs : Squarefree d) {z : ℤ} (h : ∀ i : P d, (i.val:ℤ)∣z) : (d:ℤ)∣z := by
  rw [←Nat.prod_primeFactors_of_squarefree hs,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hpq).isCoprime
  · intro p hp; exact h ⟨p,hp⟩
lemma ideal_dvd (hs : Squarefree d) (hn : 0<n) (hI : I≠⊥) {x : I} (h : ∀ i : P d, ∃ y : I, x=(i.val:ℤ) • y) :
    ∃ y : I, x=(d:ℤ) • y := by
  obtain ⟨s,rfl⟩ := normal_form hn hI
  let E := basis s
  have H (i : P d) : ∃ y : ℤ×ℤ, E.symm x=(i.val:ℤ) • y := by
    obtain ⟨y,hy⟩ := h i
    exact ⟨E.symm y,by rw [hy,map_zsmul]⟩
  obtain ⟨u,hu⟩ := int_dvd hs (z:=(E.symm x).1) (fun i => by obtain ⟨y,hy⟩ := H i; exact ⟨y.1,congrArg Prod.fst hy⟩)
  obtain ⟨v,hv⟩ := int_dvd hs (z:=(E.symm x).2) (fun i => by obtain ⟨y,hy⟩ := H i; exact ⟨y.2,congrArg Prod.snd hy⟩)
  have he : E.symm x=(d:ℤ) • (u,v) := Prod.ext hu hv
  exact ⟨E (u,v),by rw [←map_zsmul,←he,E.apply_symm_apply]⟩
variable (U : (i : P d) → LocalBasis i.val I) (V : (i : P d) → LocalBasis i.val J)
def packet : (I×J) →+ Packet d where
  toFun x i := (coordinate (U i) x.1,coordinate (V i) x.2)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp
def good (x : I×J) := ∀ i : P d, admissible (U i) x.1 ∧ admissible (V i) x.2
theorem distinguish (hs : Squarefree d) (hn : 0<n) (hd : d∣n) (hI : I≠⊥) (hJ : J≠⊥) {S T : AddSubgroup (I×J)}
    (hS : ∀ x∈S, good U V x) (hT : ∀ x∈T, good U V x) (hD : ∀ y:I×J, (d:ℤ) • y∈T)
    (he : S.map (packet U V)≤T.map (packet U V)) : S≤T := by
  intro x hx
  obtain ⟨y,hy,ey⟩ := he (show packet U V x∈S.map (packet U V) from ⟨x,hx,rfl⟩)
  have H (i : P d) := congrFun ey i
  have hδ (i : P d) := (Nat.dvd_of_mem_primeFactors i.property).trans hd
  have h₁ := ideal_dvd hs hn hI (x:=x.1-y.1) (fun i => (no_coordinate (hδ i) (U i) (admissible_sub _ (hS x hx i).1 (hT y hy i).1)).mp (by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst (H i)).symm))
  have h₂ := ideal_dvd hs hn hJ (x:=x.2-y.2) (fun i => (no_coordinate (hδ i) (V i) (admissible_sub _ (hS x hx i).2 (hT y hy i).2)).mp (by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.snd (H i)).symm))
  obtain ⟨u,eu⟩ := h₁; obtain ⟨v,ev⟩ := h₂
  have e : x-y=(d:ℤ) • (u,v) := Prod.ext eu ev
  have hxy : x-y∈T := e ▸ hD (u,v)
  simpa only [sub_add_cancel] using T.add_mem hxy hy
end
end TunnellGluePacket
end

/- TunnellIntegralPacket -/
section
namespace TunnellIntegralPacket
open TunnellIdealHNF TunnellOddDiscriminant TunnellOddGlueCoordinates TunnellRamifiedLines
open TunnellIdealFormBasis TunnellGluePacket TunnellIdealThetaExpansion TunnellGenusCharacter
noncomputable section
variable {n : ℕ} {I J : Ideal (R n)}
private instance prime (i : P n) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
def value (x : I×J) : ℤ := (valence x.1:ℤ)+8*(valence x.2:ℤ)
lemma chart_value {p : ℕ} [Fact p.Prime] (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I)
    (L : LocalBasis p I) (x : I) : (valence x:ℤ)=quad L.A L.B L.C (L.basis.symm x) := by
  have e := L.norm (L.basis.symm x)
  rw [L.basis.apply_symm_apply,norm_valZ hn h2 hI,mul_comm] at e
  exact mul_left_cancel₀ (show (normI I:ℤ)≠0 by exact_mod_cast (normI_positive (by omega) I hI.1).ne') e
variable (U : (i : P n) → LocalBasis i.val I) (V : (i : P n) → LocalBasis i.val J)
lemma valid (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I) (hJ : IsInv J) (hd : Odd n)
    (X : AddSubgroup (I×J)) (hD : ∀ y : I×J, (n:ℤ) • y∈X) (hN : ∀ x∈X, (n:ℤ)^2∣value x)
    {x : I×J} (hx : x∈X) : good U V x := by
  intro i
  have hp := Nat.dvd_of_mem_primeFactors i.property
  have hodd : i.val≠2 := by intro h; rw [h] at hp; exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hp)
  have hu : (2:ZMod i.val)≠0 := by
    intro ee; exact hodd ((Nat.prime_dvd_prime_iff_eq (prime i).out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 i.val).mp ee))
  have he (z : I×J) := congrArg₂ (fun (a b : ℤ) => a+8*b) (chart_value hn h2 hI (U i) z.1) (chart_value hn h2 hJ (V i) z.2)
  have addD (y : I×J) := dvd_sub (hN (x+(n:ℤ) • y) (X.add_mem hx (hD y))) (hN x hx)
  constructor
  · apply radical_of_values 1 n (by omega) hp (by simpa using hu)
    intro y; have h := addD ((U i).basis y,0)
    change (n:ℤ)^2 ∣ ((valence _ :ℤ)+8*_)-((valence _ :ℤ)+8*_) at h
    change (n:ℤ)^2 ∣ value (x+(n:ℤ) • ((U i).basis y,0))-value x at h
    rw [show value (x+(n:ℤ) • ((U i).basis y,0))=_ from he _,show value x=_ from he x] at h
    simpa [map_add,map_zsmul] using h
  · apply radical_of_values 8 n (by omega) hp (by simpa [show (16:ZMod i.val)=2^4 by norm_num] using pow_ne_zero 4 hu)
    intro y; have h := addD (0,(V i).basis y)
    rw [show value (x+(n:ℤ) • (0,(V i).basis y))=_ from he _,show value x=_ from he x] at h
    simpa only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero,map_add,map_zsmul,
      AddEquiv.symm_apply_apply,Nat.cast_ofNat,mul_sub,add_sub_add_left_eq_sub] using h
def parameter (i : P n) := -(8:ZMod i.val)*(V i).A/(U i).A
theorem trace (hn : Squarefree n) (h2 : n%8=3) (hI : IsInv I) (hJ : IsInv J) (hd : Odd n)
    (X : ↥n.divisors → AddSubgroup (I×J)) (hi : Function.Injective X)
    (hD : ∀ a (y : I×J), (n:ℤ) • y∈X a) (hN : ∀ a x, x∈X a → (n:ℤ)^2∣value x)
    (hmax : ∀ a (i : P n), ∃ x∈X a, ¬∃ y : I×J, x=(i.val:ℤ) • y) :
    ∃ r : (i : P n) → ZMod i.val, (∀ i, r i^2=parameter U V i) ∧
      ∃ E : ↥n.divisors ≃ (P n → Bool), ∀ a, (X a).map (packet U V)=linePacket (TunnellAllRamifiedLines.signed r (E a)) := by
  classical
  let S a := (X a).map (packet U V)
  have hgood a x := valid U V hn h2 hI hJ hd (X a) (hD a) (hN a) (x:=x)
  have hin : Function.Injective S := by
    intro a b e; apply hi
    exact le_antisymm (distinguish U V hn (by omega) dvd_rfl hI.1 hJ.1 (hgood a) (hgood b) (hD b) e.le)
      (distinguish U V hn (by omega) dvd_rfl hI.1 hJ.1 (hgood b) (hgood a) (hD a) e.ge)
  have hpd (i : P n) := Nat.dvd_of_mem_primeFactors i.property
  have hxQ a (x : Packet n) (hx : x∈S a) (i : P n) : (x i).1^2=parameter U V i*(x i).2^2 := by
    obtain ⟨z,hz,rfl⟩ := hx
    have hh := hgood a z hz i
    apply square_condition (U i).det (V i).det hn (hpd i) (U i).unit (V i).unit _ _ hh.1 hh.2
    rw [←chart_value hn h2 hI,←chart_value hn h2 hJ]
    exact (pow_dvd_pow_of_dvd (by exact_mod_cast Nat.dvd_of_mem_primeFactors i.property : (i.val:ℤ)∣n) 2).trans (hN a z hz)
  have hnon a (i : P n) : ∃ x∈S a, x i≠0 := by
    obtain ⟨x,hx,hnx⟩ := hmax a i
    refine ⟨_,⟨x,hx,rfl⟩,fun he => hnx ?_⟩
    obtain ⟨u,eu⟩ := (no_coordinate (hpd i) (U i) (hgood a x hx i).1).mp (congrArg Prod.fst he)
    obtain ⟨v,ev⟩ := (no_coordinate (hpd i) (V i) (hgood a x hx i).2).mp (congrArg Prod.snd he)
    exact ⟨(u,v),Prod.ext eu ev⟩
  apply TunnellAllRamifiedLines.exhaustive hn hd (parameter U V) _ S hin hxQ hnon
  intro i
  have hp := Nat.dvd_of_mem_primeFactors i.property
  have hu : (2:ZMod i.val)≠0 := by
    intro e; have eq := (Nat.prime_dvd_prime_iff_eq (prime i).out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 i.val).mp e)
    rw [eq] at hp; exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hp)
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by simpa [show (8:ZMod i.val)=2^3 by norm_num] using pow_ne_zero 3 hu)) (V i).unit) (U i).unit
end
end TunnellIntegralPacket
end
