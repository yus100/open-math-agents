import OMADev.Geo3.G12

/- TunnellPairComponents -/
section
namespace TunnellPairComponents
open TunnellShell TunnellHurwitz TunnellIdealHNF TunnellEmbeddedIdeals TunnellToricClass TunnellToricLocal
open TunnellClassThetaCount TunnellFrameNorm TunnellIntertwinerTheta TunnellIdealGenerators
noncomputable section
lemma pure_neg (v : Triple) : (TunnellHurwitz.pure) (-v)= -(TunnellHurwitz.pure) v := by
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg] <;> simp [TunnellHurwitz.pure]
lemma J_neg (s t : Triple) : J (-s) (-t)=J s t := by
  ext q; simp only [mem_J,pure_neg,neg_mul,mul_neg,neg_inj]
lemma J_opposite (s t : Triple) : J (-s) t=J s (-t) := by rw [←J_neg (-s) t,neg_neg]
lemma embed_star {n : ℕ} {v : Triple} (hv : v∈shell n) (x : R n) :
    embed n v hv (star x)=star (embed n v hv x) := by
  apply QuaternionAlgebra.ext
  all_goals first | rw [Quaternion.re_star] | rw [Quaternion.imI_star] | rw [Quaternion.imJ_star] | rw [Quaternion.imK_star]
  all_goals change _=_
  · rfl
  all_goals change ((-x.im:ℤ):ℚ)*_= -((x.im:ℚ)*_); push_cast; ring
lemma image_conj_star {n : ℕ} {v : Triple} (hv : v∈shell n) (A : Ideal (R n)) (q : Q) :
    q∈image hv (conjugate A) ↔ star q∈image hv A := by
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨star x,hx,embed_star hv x⟩
  · rintro ⟨x,hx,e⟩; change embed n v hv x=star q at e
    exact ⟨star x,conj_mem A hx,by change embed n v hv (star x)=q; rw [embed_star,e,star_star]⟩
lemma conj_frame {n : ℕ} {v w : Triple} (hv : v∈shell n) {A : Ideal (R n)} {a : Q}
    (e : image hv A=line a*J v w) : image hv (conjugate A)=J w v*line (star a) := by
  ext q; rw [image_conj_star,e]
  constructor
  · intro h; obtain ⟨z,hz,he⟩ := Submodule.mem_span_singleton_mul.mp h
    exact Submodule.mem_mul_span_singleton.mpr ⟨star z,star_intertwines hz,by rw [←star_mul,he,star_star]⟩
  · intro h; obtain ⟨z,hz,rfl⟩ := Submodule.mem_mul_span_singleton.mp h
    exact Submodule.mem_span_singleton_mul.mpr ⟨star z,star_intertwines hz,by rw [star_mul,star_star]⟩
lemma embed_expand {n : ℕ} {v : Triple} (hv : v∈shell n) (x : R n) :
    embed n v hv x=(x.re:Q)+(x.im:Q)*(TunnellHurwitz.pure) v := by
  apply QuaternionAlgebra.ext
  all_goals simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,Quaternion.re_intCast,Quaternion.imI_intCast,Quaternion.imJ_intCast,Quaternion.imK_intCast]
  all_goals change _=_; dsimp [TunnellHurwitz.pure]; simp <;> rfl
lemma anti_scalar {n : ℕ} {v : Triple} (hv : v∈shell n) {u : Q}
    (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (B : Ideal (R n)) : line u*image hv B=image hv (conjugate B)*line u := by
  have he (x : R n) : u*(embed n v hv x)=embed n v hv (star x)*u := by
    rw [embed_expand hv,embed_expand hv,Zsqrtd.re_star,Zsqrtd.im_star,Int.cast_neg,mul_add,add_mul,←mul_assoc,
      ←Int.cast_comm x.re u,←Int.cast_comm x.im u,neg_mul,neg_mul]
    rw [mul_assoc (x.im:Q),mul_assoc (x.im:Q),hu,mul_neg,neg_neg]
  ext q
  constructor
  · intro h; obtain ⟨y,hy,rfl⟩ := Submodule.mem_span_singleton_mul.mp h; obtain ⟨x,hx,rfl⟩ := (mem_image _).mp hy
    exact Submodule.mem_mul_span_singleton.mpr ⟨_,⟨star x,conj_mem _ hx,rfl⟩,(he x).symm⟩
  · intro h; obtain ⟨y,hy,rfl⟩ := Submodule.mem_mul_span_singleton.mp h; obtain ⟨x,hx,rfl⟩ := (mem_image _).mp hy
    exact Submodule.mem_span_singleton_mul.mpr ⟨_,⟨star x,hx,rfl⟩,by change u*embed n v hv (star x)=embed n v hv x*u; rw [he,star_star]⟩
end
end TunnellPairComponents
end

/- TunnellAntiGenus -/
section
namespace TunnellAntiGenus
open TunnellShell TunnellToricLocal TunnellHurwitz TunnellToricClass TunnellQuaternion Matrix
noncomputable section
lemma anti_det {K : Type*} [Field K] (h2 : (2:K)≠0) (V X : M2 K)
    (hn : V≠0) (ht : V.trace=0) (hd : V.det=0) (e : V*X= -(X*V)) : ∃ r : K, X.det= -r^2 := by
  obtain ⟨x,y,hB⟩ := cyclic_exists V h2 hn ht
  let B := cyclicBasis x y V
  let D : M2 K := !![0,0;1,0]
  let Y := B⁻¹*X*B
  have hD : V*B=B*D := by simpa [D,hd] using cyclic_action V ht x y
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hIB : D*B⁻¹=B⁻¹*V := by
    calc _=B⁻¹*(B*D)*B⁻¹ := by simp [←mul_assoc,Matrix.nonsing_inv_mul B hu]
         _=_ := by rw [←hD]; simp [mul_assoc,Matrix.mul_nonsing_inv B hu]
  have hy : D*Y= -(Y*D) := by
    dsimp only [Y]
    rw [←mul_assoc,←mul_assoc,hIB,mul_assoc B⁻¹,e,mul_neg,neg_mul]
    simp only [mul_assoc]; rw [hD]
  have e₀ := congrArg (fun t:M2 K => t 0 0) hy
  have e₁ := congrArg (fun t:M2 K => t 1 0) hy
  simp only [D,mul_apply,Fin.sum_univ_two,of_apply,cons_val_zero,cons_val_one,cons_val_fin_one,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,Matrix.neg_apply,zero_eq_neg] at e₀ e₁
  have hdet : Y.det=X.det := by dsimp only [Y]; rw [det_mul,det_mul,det_nonsing_inv,Ring.inverse_eq_inv]; field_simp [hu.ne_zero]
  refine ⟨Y 0 0,?_⟩
  have hy0 : Y 0 1=0 := by simpa using e₀
  rw [←hdet,det_fin_two,hy0]; linear_combination (Y 0 0)*e₁
lemma rat_injective : Function.Injective rat := by
  intro x y e; apply QuaternionAlgebra.ext
  · exact_mod_cast (show ((x.re:ℤ):ℚ)=y.re from congrArg QuaternionAlgebra.re e)
  · exact_mod_cast (show ((x.imI:ℤ):ℚ)=y.imI from congrArg QuaternionAlgebra.imI e)
  · exact_mod_cast (show ((x.imJ:ℤ):ℚ)=y.imJ from congrArg QuaternionAlgebra.imJ e)
  · exact_mod_cast (show ((x.imK:ℤ):ℚ)=y.imK from congrArg QuaternionAlgebra.imK e)
lemma rat_neg (x : Quaternion ℤ) : rat (-x)= -(rat x) := by
  apply QuaternionAlgebra.ext
  all_goals simp only [Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg] <;> dsimp [rat] <;> simp
/-- The norm of an integral quaternion anticommuting with a sphere vector is minus a square at the primes of n. -/
lemma anti_char {p n : ℕ} [Fact p.Prime] (hp2 : p≠2) (hn : Squarefree n) (hp : p∣n)
    {v : Triple} (hv : v∈shell n) {x : Quaternion ℤ} (e : TunnellHurwitz.pure v*rat x= -(rat x*TunnellHurwitz.pure v))
    (hq : ((Quaternion.normSq x:ℤ):ZMod p)≠0) :
    quadraticChar (ZMod p) ((Quaternion.normSq x:ℤ):ZMod p)=quadraticChar (ZMod p) (-1) := by
  let M := localModel hp2
  let V := residue M (TunnellQuaternion.pure v)
  let X := residue M x
  have hV : V.trace=0 := by rw [residue_trace]; simp [TunnellQuaternion.pure]
  have hD : V.det=0 := by rw [residue_det,norm_pure,(mem_shell.mp hv).1,Int.cast_natCast,ZMod.natCast_eq_zero_iff]; exact hp
  have h2 : (2:ZMod p)≠0 := by
    intro h; have ht := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out:p.Prime) Nat.prime_two).mp ht)
  have hqZ : TunnellQuaternion.pure v*x= -(x*TunnellQuaternion.pure v) := by
    apply rat_injective; rw [rat_mul,rat_neg,rat_mul]
    exact e
  have hX : V*X= -(X*V) := by simpa only [map_mul,map_neg,V,X] using congrArg (residue M) hqZ
  obtain ⟨r,hr⟩ := anti_det h2 V X (residue_nonzero M hn hv) hV hD hX
  rw [show X.det=((Quaternion.normSq x:ℤ):ZMod p) from residue_det _ _] at hr
  have hr0 : r≠0 := fun h => hq (by simpa [h] using hr)
  rw [hr,←neg_one_mul,map_mul,quadraticChar_sq_one' hr0,mul_one]
end
end TunnellAntiGenus
end
/- TunnellReferenceGenus -/
section
namespace TunnellReferenceGenus
open TunnellShell TunnellHurwitz TunnellIdealHNF TunnellEmbeddedIdeals TunnellToricClass TunnellToricLocal
open TunnellClassThetaCount TunnellFrameNorm TunnellIntertwinerTheta TunnellIdealGenerators TunnellPairComponents
open TunnellProperClassGroup TunnellGenusMap TunnellGenusCharacter TunnellIdealThetaExpansion TunnellToric
noncomputable section
/-- Minus the quarter turn about the first axis: it preserves the orientation. -/
def tau (v : Triple) : Triple := (-v.1,-v.2.2,v.2.1)
lemma tau_shell {n : ℕ} {v : Triple} (hv : v∈shell n) : tau v∈shell n := by
  rw [mem_shell] at hv ⊢
  obtain ⟨h1,h2⟩ := hv
  change v.1^2+v.2.1^2+v.2.2^2=(n:ℤ) at h1
  refine ⟨?_,?_⟩
  · change (-v.1)^2+(-v.2.2)^2+v.2.1^2=(n:ℤ); rw [neg_sq,neg_sq]; linarith
  · change ((-v.1)*(-v.2.2)*v.2.1)%4=1; rw [show (-v.1)*(-v.2.2)*v.2.1=v.1*v.2.1*v.2.2 by ring]; exact h2
/-- The quaternion 1 + i; it normalises the Lipschitz order and generates the two-sided ideal (1+i). -/
def gq : Q := ⟨1,1,0,0⟩
def gz : Quaternion ℤ := ⟨1,1,0,0⟩
lemma rat_gz : rat gz=gq := rfl
lemma gz_norm : Quaternion.normSq gz=2 := by rw [Quaternion.normSq_def']; norm_num [gz]
lemma gq_ne : gq≠0 := by
  intro h; have := congrArg QuaternionAlgebra.re h
  change (1:ℚ)=0 at this; norm_num at this
/-- Conjugation by 1 + i takes the quarter-turned vector to the opposite vector. -/
lemma gq_tau (v : Triple) : TunnellHurwitz.pure (-v)*gq=gq*TunnellHurwitz.pure (tau v) := by
  obtain ⟨a,b,c⟩ := v
  apply QuaternionAlgebra.ext
  · rw [Quaternion.re_mul,Quaternion.re_mul]; simp [TunnellHurwitz.pure,gq,tau] <;> ring
  · rw [Quaternion.imI_mul,Quaternion.imI_mul]; simp [TunnellHurwitz.pure,gq,tau] <;> ring
  · rw [Quaternion.imJ_mul,Quaternion.imJ_mul]; simp [TunnellHurwitz.pure,gq,tau] <;> ring
  · rw [Quaternion.imK_mul,Quaternion.imK_mul]; simp [TunnellHurwitz.pure,gq,tau] <;> ring
lemma gq_anti (v : Triple) : TunnellHurwitz.pure v*gq= -(gq*TunnellHurwitz.pure (tau v)) := by
  rw [←gq_tau,pure_neg,neg_mul,neg_neg]
/-- The part of the anti-intertwiners lying in (1+i)·L is (1+i) times the intertwiners to the quarter turn. -/
lemma anti_mem {v w : Triple} {q : Q} (hq : q∈J v (tau w)) : gq*q∈J v (-w) := by
  refine ⟨order.mul_mem (integer_coords 1 1 0 0) hq.1,?_⟩
  rw [←mul_assoc,gq_tau,mul_assoc,hq.2,mul_assoc]
/-- The reference class: the class of the quarter turn; its genus characters are (−2/p). -/
theorem reference {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) :
    ∃ (C : Ideal (R n)) (hC : IsInv C) (a : Q), a≠0 ∧ a∈J (tau v) v ∧
      image hv C=line a*J v (tau v) ∧
      ∀ p : ↥n.primeFactors, letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      ((genus hn h2 hv (cls hn h2 hv hC) p:ℤˣ):ℤ)=quadraticChar (ZMod p.val) (-2) := by
  have hw := tau_shell hv
  obtain ⟨a,ha,h0,e⟩ := intertwine (tau v) v hw hv
  have hA : a∈J (tau v) v := ⟨ha,e⟩
  let A : IntegralIdeal v := ⟨line a*J v (tau v),from_embedding hn h2 hv hw hA h0⟩
  let C := preimage hv A
  have hC : IsInv C := preimage_inv hn h2 hv _
  have H : image hv C=line a*J v (tau v) := image_preimage hn h2 hv A
  refine ⟨C,hC,a,h0,hA,H,?_⟩
  intro p
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  have hpd := Nat.dvd_of_mem_primeFactors p.property
  have hp2 : p.val≠2 := by intro e; rw [e] at hpd; omega
  have h2ne : (2:ZMod p.val)≠0 := by
    intro h; have ht := (ZMod.natCast_eq_zero_iff 2 p.val).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out:p.val.Prime) Nat.prime_two).mp ht)
  let x := good (p:=p.val) hn h2 hC
  have hx : (valence x:ZMod p.val)≠0 := good_nonzero hn h2 hC
  have xmem : embed n v hv x.val∈line a*J v (tau v) := H ▸ ⟨x.val,x.property,rfl⟩
  obtain ⟨q,hq,he⟩ := Submodule.mem_span_singleton_mul.mp xmem
  obtain ⟨y,rfl⟩ := mem_rat (show q∈J v (tau v) from hq).1
  have hint := (show rat y∈J v (tau v) from hq).2
  have ee := congrArg Quaternion.normSq he
  rw [map_mul,rat_norm,frame_norm hn h2 hv hw hC hA H,norm_embed hv,norm_valZ hn h2 hC x] at ee
  have eZ : (normI C:ℤ)*Quaternion.normSq y=valence x*(normI C:ℤ) := by exact_mod_cast ee
  have eq : (Quaternion.normSq y:ℤ)=valence x := by
    rw [mul_comm (valence x:ℤ)] at eZ
    exact mul_left_cancel₀ (show (normI C:ℤ)≠0 by exact_mod_cast (normI_positive (by omega) C hC.1).ne') eZ
  have hanti : TunnellHurwitz.pure v*rat (gz*y)= -(rat (gz*y)*TunnellHurwitz.pure v) := by
    rw [rat_mul,rat_gz,←mul_assoc,gq_anti,neg_mul,mul_assoc,hint,mul_assoc]
  have hnorm : Quaternion.normSq (gz*y)=2*Quaternion.normSq y := by rw [map_mul,gz_norm]
  have hq0 : ((Quaternion.normSq (gz*y):ℤ):ZMod p.val)≠0 := by
    rw [hnorm,eq]; push_cast; exact mul_ne_zero h2ne hx
  have key := TunnellAntiGenus.anti_char hp2 hn hpd hv hanti hq0
  rw [hnorm,eq] at key; push_cast at key; rw [map_mul] at key
  have h22 : quadraticChar (ZMod p.val) 2*quadraticChar (ZMod p.val) 2=1 := by
    rw [←map_mul,←pow_two]; exact quadraticChar_sq_one' h2ne
  rw [genus_eval,charI_eq hn h2 hpd hC x hx,show (-2:ZMod p.val)=(-1)*2 by ring,map_mul,←key]
  linear_combination (-(quadraticChar (ZMod p.val) (valence x:ZMod p.val)))*h22
end
end TunnellReferenceGenus
end
