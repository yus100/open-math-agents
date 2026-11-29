import OMADev.Geo3.G14

/- TunnellRamifiedSwitch -/
section
namespace TunnellRamifiedSwitch
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellEmbeddedIdeals TunnellRamifiedClasses
open TunnellIdealHNF TunnellQuaternion
noncomputable section
lemma middle_matrix {F : Type*} [Field F] {V : M2 F} (hV : V≠0) :
    ∃ X : M2 F, V*X*V≠0 := by
  classical
  obtain ⟨i,j,hh⟩ : ∃ i j, V i j≠0 := by by_contra! h; exact hV (Matrix.ext h)
  refine ⟨Matrix.single j i 1,?_⟩
  intro he
  have e := congrArg (fun M : M2 F => M i j) he
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.single] at e <;> aesop
lemma middle_nonzero {n p : ℕ} [Fact p.Prime] (hp : p≠2) (hn : Squarefree n) {v : Triple} (hv : v∈shell n) :
    ∃ x : Quaternion ℤ, red p (TunnellQuaternion.pure v*x*TunnellQuaternion.pure v)≠0 := by
  let M := localModel hp
  obtain ⟨X,h⟩ := middle_matrix (residue_nonzero M hn hv)
  refine ⟨lift p (M.f.symm X),?_⟩
  intro e; apply h
  rw [←residue_surj M X,←map_mul,←map_mul,residue_zero]; exact e
def glue {n : ℕ} {v : Triple} (hv : v∈shell n) (a : ℕ) : Lattice :=
  line (a:Q)⁻¹*(image hv (ram n a)*O*image hv (ram n a))
lemma nat_nonzero {a : ℕ} (h : a≠0) : (a:Q)≠0 := by
  intro e; have hh := congrArg QuaternionAlgebra.re e; exact h (by exact_mod_cast (hh : (a:ℚ)=0))
lemma clear_denom {n : ℕ} {v : Triple} (hv : v∈shell n) {a : ℕ} (ha : a≠0) {x : Q} (hx : x∈glue hv a) :
    (a:Q)*x∈O := by
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_span_singleton_mul.mp hx
  rw [←mul_assoc,mul_inv_cancel₀ (nat_nonzero ha),one_mul]
  have hi : image hv (ram n a) ≤ O := by rintro _ ⟨z,_,rfl⟩; exact embed_integral n v hv z
  have hle : image hv (ram n a)*O*image hv (ram n a) ≤ O*O*O := mul_le_mul' (mul_le_mul_left hi O) hi
  rw [mul_O,mul_O] at hle
  exact hle hy
lemma contains_middle {n : ℕ} {v : Triple} (hv : v∈shell n) (a : ℕ) (x : Quaternion ℤ) :
    (a:Q)⁻¹*rat (TunnellQuaternion.pure v*x*TunnellQuaternion.pure v)∈glue hv a := by
  have h : TunnellHurwitz.pure v∈image hv (ram n a) :=
    ⟨Zsqrtd.sqrtd, (show principal (Zsqrtd.sqrtd:R n) ≤ ram n a from le_sup_right)
      (Ideal.mem_span_singleton_self _),embed_root n v hv⟩
  have hx : rat x∈O := integer_coords _ _ _ _
  apply Submodule.mem_span_singleton_mul.mpr
  refine ⟨_,Submodule.mul_mem_mul (Submodule.mul_mem_mul h hx) h,?_⟩
  simp only [rat_mul]; rfl
lemma double_rat {x : Q} (hx : x∈O) : ∃ y : Quaternion ℤ, (2:Q)*x=rat y := by
  obtain ⟨y,rfl⟩ := mem_rat hx
  refine ⟨y+y,?_⟩
  rw [two_mul]; apply QuaternionAlgebra.ext <;>
    simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add] <;>
    simp [rat]
lemma rat_injective : Function.Injective rat := by
  intro x y h; apply QuaternionAlgebra.ext
  · have e := congrArg QuaternionAlgebra.re h; change (x.re:ℚ)=y.re at e; exact_mod_cast e
  · have e := congrArg QuaternionAlgebra.imI h; change (x.imI:ℚ)=y.imI at e; exact_mod_cast e
  · have e := congrArg QuaternionAlgebra.imJ h; change (x.imJ:ℚ)=y.imJ at e; exact_mod_cast e
  · have e := congrArg QuaternionAlgebra.imK h; change (x.imK:ℚ)=y.imK at e; exact_mod_cast e
lemma rat_smul (a : ℤ) (x : Quaternion ℤ) : rat (a • x)=(a:Q)*rat x := by
  rw [zsmul_eq_mul,rat_mul]; rfl
lemma only_if_prime {n p a b : ℕ} [Fact p.Prime] (hp : p≠2) (hn : Squarefree n) {v : Triple} (hv : v∈shell n)
    (ha : a≠0) (hb : b≠0) (hd : p∣a) (e : glue hv a ≤ glue hv b) : p∣b := by
  obtain ⟨x,hx⟩ := middle_nonzero hp hn hv
  let z := TunnellQuaternion.pure v*x*TunnellQuaternion.pure v
  obtain ⟨y,ey⟩ := double_rat (clear_denom hv hb (e (contains_middle hv a x)))
  change 2*((b:Q)*((a:Q)⁻¹*rat z))=rat y at ey
  have H : rat (((2*b:ℕ):ℤ) • z)=rat ((a:ℤ) • y) := by
    rw [rat_smul,rat_smul,←ey]; push_cast
    have hc := Nat.cast_comm a (b:Q)
    have hcancel : (a:Q)*((a:Q)⁻¹*rat z)=rat z := by rw [←mul_assoc,mul_inv_cancel₀ (nat_nonzero ha),one_mul]
    have hs (q : Q) : (a:Q)*(2*((b:Q)*q))=2*((b:Q)*((a:Q)*q)) := by
      rw [←mul_assoc,Nat.cast_comm a (2:Q),mul_assoc,←mul_assoc (a:Q),hc,mul_assoc (b:Q)]
    rw [hs,hcancel,mul_assoc]
  have he := congrArg (red p) (rat_injective H)
  rw [red_smul,red_smul] at he; push_cast at he
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_smul] at he
  have h2 : (2:ZMod p)≠0 := by
    intro h; exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out:p.Prime) Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hx)).resolve_left h2)
theorem injective {n : ℕ} (hn : Squarefree n) (hd : Odd n) {v : Triple} (hv : v∈shell n) :
    Function.Injective (fun a : ↥n.divisors => glue hv a.val) := by
  intro a b he
  obtain ⟨ha,hd0⟩ := Nat.mem_divisors.mp a.property
  obtain ⟨hb,_⟩ := Nat.mem_divisors.mp b.property
  have sa := hn.squarefree_of_dvd ha
  have sb := hn.squarefree_of_dvd hb
  have hp (p : ℕ) (h : p.Prime) (hh : p∣n) : p≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hh)
  have eq : a.val.primeFactors=b.val.primeFactors := by
    ext p; rw [Nat.mem_primeFactors,Nat.mem_primeFactors]
    constructor
    · rintro ⟨hh,had,_⟩; letI : Fact p.Prime := ⟨hh⟩
      exact ⟨hh,only_if_prime (hp p hh (had.trans ha)) hn hv sa.ne_zero sb.ne_zero had he.le,sb.ne_zero⟩
    · rintro ⟨hh,hbd,_⟩; letI : Fact p.Prime := ⟨hh⟩
      exact ⟨hh,only_if_prime (hp p hh (hbd.trans hb)) hn hv sb.ne_zero sa.ne_zero hbd he.ge,sa.ne_zero⟩
  apply Subtype.ext
  rw [←Nat.prod_primeFactors_of_squarefree sa,←Nat.prod_primeFactors_of_squarefree sb,eq]
end
end TunnellRamifiedSwitch
end

/- TunnellQuarterTurn -/
section
namespace TunnellReferenceGenus
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellPairComponents
noncomputable section
lemma lip_mul (a b c d e f g h : ℤ) : lip (a,b,c,d)*lip (e,f,g,h)=
    lip (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e) := by
  apply QuaternionAlgebra.ext
  · rw [Quaternion.re_mul]; dsimp only [lip]; push_cast; ring
  · rw [Quaternion.imI_mul]; dsimp only [lip]; push_cast; ring
  · rw [Quaternion.imJ_mul]; dsimp only [lip]; push_cast; ring
  · rw [Quaternion.imK_mul]; dsimp only [lip]; push_cast; ring
lemma gq_lip : gq=lip (1,1,0,0) := by
  apply QuaternionAlgebra.ext <;> simp [gq,lip]
lemma gq_star (r : Q) : gq*(star gq*r)=2*r := by
  have hn : Quaternion.normSq gq=2 := by rw [Quaternion.normSq_def']; norm_num [gq]
  rw [←mul_assoc,Quaternion.self_mul_star,hn,Quaternion.coe_mul_eq_smul,two_smul,two_mul]
lemma star_gq_mem : star gq∈O := star_order (integer_coords 1 1 0 0)
/-- 1 + i normalises the Lipschitz order. -/
lemma conj_gq {a : Q} (ha : a∈O) : ∃ a'∈O, a*gq=gq*a' := by
  obtain ⟨⟨a₀,a₁,a₂,a₃⟩,rfl⟩ := ha
  refine ⟨lip (a₀,a₁,a₃,-a₂),⟨_,rfl⟩,?_⟩
  rw [gq_lip,lip_mul,lip_mul]
  congr 1
  simp only [Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩
/-- Anti-intertwiners come back to intertwiners of the quarter turn after multiplication by 1 − i. -/
lemma anti_back {v w : Triple} {r : Q} (hr : r∈J v (-w)) : star gq*r∈J v (tau w) := by
  refine ⟨order.mul_mem star_gq_mem hr.1,?_⟩
  have h := congrArg star (gq_tau w)
  rw [star_mul,star_mul,pure_star,pure_star,mul_neg,neg_mul,neg_inj] at h
  rw [←mul_assoc,←h,mul_assoc,hr.2,mul_assoc]
lemma two_anti {v w : Triple} {r : Q} (hr : r∈J v (-w)) : 2*r∈line gq*J v (tau w) := by
  apply Submodule.mem_span_singleton_mul.mpr
  exact ⟨star gq*r,anti_back hr,gq_star r⟩
/-- The anti-part of the gluing at v and w. -/
abbrev Ja (v w : Triple) : Lattice := line gq*J v (tau w)
lemma Ja_le (v w : Triple) : Ja v w≤J v (-w) := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := Submodule.mem_span_singleton_mul.mp hx
  exact anti_mem hq
lemma J_gq {n : ℕ} {v : Triple} : J v v*line gq≤line gq*J (tau v) (tau v) := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Submodule.mem_mul_span_singleton.mp hx
  obtain ⟨a',ha',e⟩ := conj_gq ha.1
  rw [e]
  refine Submodule.mem_span_singleton_mul.mpr ⟨a',⟨ha',?_⟩,rfl⟩
  apply mul_left_cancel₀ gq_ne
  have hc : TunnellHurwitz.pure (-v)*a=a*TunnellHurwitz.pure (-v) := by rw [pure_neg,neg_mul,mul_neg,ha.2]
  calc gq*(TunnellHurwitz.pure (tau v)*a')=TunnellHurwitz.pure (-v)*(gq*a') := by rw [←mul_assoc,←gq_tau,mul_assoc]
       _=a*(TunnellHurwitz.pure (-v)*gq) := by rw [←e,←mul_assoc,hc,mul_assoc]
       _=gq*(a'*TunnellHurwitz.pure (tau v)) := by rw [gq_tau,←mul_assoc,e,mul_assoc]
lemma Ja_stable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) :
    J v v*Ja v v*J v v≤Ja v v := by
  have hw := tau_shell hv
  calc J v v*(line gq*J v (tau v))*J v v=(J v v*line gq)*(J v (tau v)*J v v) := by simp only [mul_assoc]
       _≤(line gq*J (tau v) (tau v))*(J v (tau v)*J v v) := mul_le_mul_left (J_gq (n:=n)) _
       _=line gq*(J (tau v) (tau v)*(J v (tau v)*J v v)) := by simp only [mul_assoc]
       _=_ := by rw [J_comp hn h2 hv hv,J_comp hn h2 hv hw]
end
end TunnellReferenceGenus
end

/- TunnellSwitchComponents -/
section
namespace TunnellSwitchComponents
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellEmbeddedIdeals TunnellRamifiedClasses
open TunnellIdealHNF TunnellPairComponents TunnellCMGluing TunnellRamifiedSwitch TunnellIdealGenerators
noncomputable section
lemma line_central (u : Q) (hu : ∀ x:Q, u*x=x*u) (L : Lattice) : line u*L=L*line u := by
  ext q; rw [Submodule.mem_span_singleton_mul,Submodule.mem_mul_span_singleton]
  exact exists_congr fun x => and_congr_right fun _ => by rw [hu x]
lemma scalar_inf (u : Q) (hu : u≠0) (D W : Lattice) (h₁ : line u*W≤W) (h₂ : line u⁻¹*W≤W) :
    line u*D ⊓ W=line u*(D ⊓ W) := by
  ext q; simp only [Submodule.mem_inf,Submodule.mem_span_singleton_mul]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hW⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    have h := h₂ (Submodule.mem_span_singleton_mul.mpr ⟨u*x,hW,rfl⟩)
    simpa only [←mul_assoc,inv_mul_cancel₀ hu,one_mul] using h
  · rintro ⟨x,⟨hx,hW⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,h₁ (Submodule.mem_span_singleton_mul.mpr ⟨x,hW,rfl⟩)⟩
lemma scalar_C {v : Triple} (a : ℕ) : line (a:Q)≤C v := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_C.mpr (Nat.cast_comm a _).symm))
lemma invscalar_C {v : Triple} (a : ℕ) : line (a:Q)⁻¹≤C v := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (mem_C.mpr (show Commute ((TunnellHurwitz.pure) v) (a:Q) from (Nat.cast_comm a _).symm).inv_right₀))
lemma anti_ideal (J : Lattice) {n : ℕ} {v : Triple} (hv : v∈shell n) (hJ : J≤anti v) (I : Ideal (TunnellIdealHNF.R n)) :
    J*image hv I=image hv (conjugate I)*J := by
  have e (x : Q) (hx : x∈J) := anti_scalar hv (mem_anti.mp (hJ hx)) I
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    intro x hx y hy
    have he : x*y∈line x*image hv I := Submodule.mem_span_singleton_mul.mpr ⟨y,hy,rfl⟩
    rw [e x hx] at he
    exact mul_le_mul_right (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) _ he
  · apply Submodule.mul_le.mpr
    intro y hy x hx
    have he : y*x∈image hv (conjugate I)*line x := Submodule.mem_mul_span_singleton.mpr ⟨y,hy,rfl⟩
    rw [←e x hx] at he
    exact mul_le_mul_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) _ he
theorem fixed_components {n a : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
    (ha : 0<a) (hd : a∣n) :
    glue hv a ⊓ C v=J v v ∧ glue hv a ⊓ anti v=J v (-v) := by
  let I := image hv (ram n a)
  let U := line (a:Q)⁻¹
  have hu := nat_nonzero ha.ne'
  have hU : U≤C v := invscalar_C _
  have hI : I≤C v := center_image hv _
  have hII : I*I=line (a:Q)*J v v := by
    change image hv _*image hv _=_
    rw [←image_mul,ram_square hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩),principal,image_principal hn h2 hv,map_natCast]
  have hU₁ : U*line (a:Q)=1 := two_sided_inverse hu
  have hRI : I*J v v=I := by rw [←image_order hn h2 hv,←image_mul,Ideal.mul_top]
  let K := U*I
  have hK : K≤C v := (mul_le_mul' hU hI).trans (mul_C v)
  have hKI : K*I=J v v := by change U*I*I=_; rw [mul_assoc,hII,←mul_assoc,hU₁,one_mul]
  have hIK := (ideals_comm hn hv hI hK).trans hKI
  obtain ⟨e₁,e₂⟩ := inter_components hI hK hI hK hIK hKI hIK hKI hRI
  have s₁ := scalar_inf (a:Q)⁻¹ (inv_ne_zero hu) (I*O*I) (C v)
    ((mul_le_mul_left hU _).trans (mul_C v)) (by rw [inv_inv]; exact (mul_le_mul_left (scalar_C a) _).trans (mul_C v))
  have s₂ := scalar_inf (a:Q)⁻¹ (inv_ne_zero hu) (I*O*I) (anti v)
    ((mul_le_mul_left hU _).trans (C_anti v)) (by rw [inv_inv]; exact (mul_le_mul_left (scalar_C a) _).trans (C_anti v))
  change U*(I*O*I) ⊓ C v=_ ∧ U*(I*O*I) ⊓ anti v=_
  rw [s₁,s₂,e₁,e₂]
  have hanti : J v (-v)≤anti v := by rw [←anti_order]; exact inf_le_right
  have hcomm : J v (-v)*I=I*J v (-v) := by simpa only [ram_conj ha hd] using anti_ideal (J v (-v)) hv hanti (ram n a)
  have hR : J v v*J v (-v)=J v (-v) := by
    apply le_antisymm
    · apply Submodule.mul_le.mpr
      intro x hx y hy
      refine ⟨order.mul_mem hx.1 hy.1,?_⟩
      have h1 : TunnellHurwitz.pure (-v)*x=x*TunnellHurwitz.pure (-v) := by rw [pure_neg,neg_mul,mul_neg,hx.2]
      rw [←mul_assoc,h1,mul_assoc,hy.2,mul_assoc]
    · intro x hx; simpa using Submodule.mul_mem_mul (one_J v) hx
  constructor
  · exact (mul_assoc ..).symm.trans hKI
  · change U*(I*J v (-v)*I)=_
    rw [mul_assoc I,hcomm,←mul_assoc I,←mul_assoc U,←mul_assoc U,hKI,hR]
end
end TunnellSwitchComponents
end
