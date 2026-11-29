import OMADev.Geo3.G18

/- TunnellReferenceFrame -/
section
namespace TunnellReferenceGenus
open TunnellShell TunnellHurwitz TunnellIdealHNF TunnellEmbeddedIdeals TunnellToricClass TunnellToricLocal
open TunnellFrameNorm TunnellProperClassGroup TunnellGenusMap
noncomputable section
/-- The reference class with an anticommuting frame: `image hv C = u·(anti-part)`, and u has half the norm of C. -/
theorem reference_frame {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) :
    ∃ (C : Ideal (R n)) (hC : IsInv C) (u : Q), u≠0 ∧
      (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v) ∧ Quaternion.normSq u*2=(normI C:ℚ) ∧
      image hv C=line u*Ja v v ∧
      ∀ p : ↥n.primeFactors, letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      ((genus hn h2 hv (cls hn h2 hv hC) p:ℤˣ):ℤ)=quadraticChar (ZMod p.val) (-2) := by
  obtain ⟨C,hC,a,h0,hA,H,hχ⟩ := reference hn h2 hv
  have hg := gq_ne
  refine ⟨C,hC,a*gq⁻¹,mul_ne_zero h0 (inv_ne_zero hg),?_,?_,?_,hχ⟩
  · apply mul_right_cancel₀ hg
    have e₁ : (TunnellHurwitz.pure v*(a*gq⁻¹))*gq=a*TunnellHurwitz.pure (tau v) := by
      rw [mul_assoc,mul_assoc,inv_mul_cancel₀ hg,mul_one,hA.2]
    have e₂ : (-(a*gq⁻¹*TunnellHurwitz.pure v))*gq=a*TunnellHurwitz.pure (tau v) := by
      rw [neg_mul,mul_assoc,gq_anti,mul_neg,neg_neg,mul_assoc,←mul_assoc gq⁻¹,inv_mul_cancel₀ hg,one_mul]
    rw [e₁,e₂]
  · have na := frame_norm hn h2 hv (tau_shell hv) hC hA H
    have ng : Quaternion.normSq gq=2 := by rw [Quaternion.normSq_def']; norm_num [gq]
    rw [map_mul,map_inv₀,na,ng]; field_simp
  · rw [H,←mul_assoc,line_mul,mul_assoc,inv_mul_cancel₀ hg,mul_one]
end
end TunnellReferenceGenus
end

/- TunnellGlueIsometry -/
section
namespace TunnellGlueIsometry
open TunnellHurwitz TunnellToricClass TunnellShell TunnellToricLocal TunnellPairComponents TunnellRamifiedSwitch
open TunnellIdealGluings TunnellSwitchComponents TunnellFilteredGlue TunnellGlueMaximal TunnellEmbeddedIdeals
open TunnellIdealHNF TunnellRamifiedClasses TunnellFramedGlue TunnellTwoProjection TunnellBinaryPairModel
open TunnellClassThetaCount TunnellFrameNorm TunnellIntertwinerTheta TunnellIdealThetaExpansion TunnellGenusCharacter TunnellReferenceGenus
noncomputable section
def action (b c : Q) (x : Q) := b*x*c
def transport (b c : Q) (D : Lattice) := line b*D*line c
lemma mem_transport {b c x : Q} {D : Lattice} : x∈transport b c D ↔ ∃ y∈D, action b c y=x := by
  rw [transport,Submodule.mem_mul_span_singleton]
  constructor
  · rintro ⟨j,hj,rfl⟩; obtain ⟨y,hy,rfl⟩ := Submodule.mem_span_singleton_mul.mp hj; exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩; exact ⟨_,Submodule.mem_span_singleton_mul.mpr ⟨_,hy,rfl⟩,rfl⟩
lemma action_inj {b c : Q} (hb : b≠0) (hc : c≠0) : Function.Injective (action b c) :=
  fun _ _ e => mul_left_cancel₀ hb (mul_right_cancel₀ hc e)
lemma action_mem {b c : Q} (hb : b≠0) (hc : c≠0) (D : Lattice) (x : Q) : action b c x∈transport b c D ↔ x∈D := by
  rw [mem_transport]; exact ⟨fun ⟨y,hy,e⟩ => (action_inj hb hc e) ▸ hy,fun h => ⟨_,h,rfl⟩⟩
lemma action_nat (b c : Q) (k : ℕ) (x : Q) : (k:Q)*action b c x=action b c ((k:Q)*x) := by
  unfold action; rw [←mul_assoc,←mul_assoc,Nat.cast_comm k b,mul_assoc b]
lemma transport_scale {a : ℕ} (b c : Q) (D : Lattice) : line (a:Q)⁻¹*transport b c D=transport ((a:Q)⁻¹*b) c D := by
  unfold transport; rw [←mul_assoc,←mul_assoc,line_mul]
lemma admits_mem (n : ℕ) (s t : Triple) (q : Q) : admits n s t q ↔ (n:Q)*q∈pairL s t := by
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    rw [e]; exact Submodule.add_mem_sup hx (Submodule.mem_span_singleton_mul.mpr ⟨y,hy,rfl⟩)
  · intro he; obtain ⟨x,hx,z,hz,e⟩ := Submodule.mem_sup.mp he
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_span_singleton_mul.mp hz
    exact ⟨x,hx,y,hy,e.symm⟩
variable {n : ℕ} {v : Triple} (hv : v∈shell n)
def rep (hn : Squarefree n) (h2 : n%8=3) {I : Ideal (TunnellIdealHNF.R n)} (hI : IsInv I) :=
  representative hn h2 hv ⟨image hv I,image_isIdeal hn h2 hv I hI⟩
theorem frames (hn : Squarefree n) (h2 : n%8=3) {A B : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B)
    {r : ℕ} (hr : 0<r) (hd : r∣n) :
    let hA' := isInv_mul hn h2 hA (ram_inv hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩))
    let hB' := isInv_mul hn h2 hB (ram_inv hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩))
    let s := (rep hv hn h2 hA').val
    let t := (rep hv hn h2 hB').val
    ∃ b c : Q, b≠0 ∧ c≠0 ∧
      Quaternion.normSq b*Quaternion.normSq c=(normI B:ℚ)*normI A ∧
      sandwich hv B (conjugate A) (glue hv r)=transport b c O ∧
      sandwich hv B (conjugate A) (binary v)=transport b c (pairL s t) := by
  classical
  dsimp only
  let A' := A*ram n r; let B' := B*ram n r
  have ha0 : IsInv (A') := isInv_mul hn h2 hA (ram_inv hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩))
  have hb0 : IsInv (B') := isInv_mul hn h2 hB (ram_inv hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩))
  let s := rep hv hn h2 ha0; let t := rep hv hn h2 hb0
  have hs := (Finset.mem_filter.mp s.property).1; have ht := (Finset.mem_filter.mp t.property).1
  obtain ⟨c,hc,hc0,ec⟩ := representative_frame hn h2 hv ⟨image hv A',image_isIdeal hn h2 hv A' ha0⟩
  obtain ⟨b,hb,hb0',eb⟩ := representative_frame hn h2 hv ⟨image hv B',image_isIdeal hn h2 hv B' hb0⟩
  change image hv A'=line c*J v s.val at ec; change image hv B'=line b*J v t.val at eb
  have hfull := framed hn h2 hv hs ht eb ec
  have hL := frame hv hn h2 hs ec eb
  have ea := nat_nonzero hr.ne'
  have eC : star c≠0 := by simpa using hc0
  refine ⟨(r:Q)⁻¹*b,star c,mul_ne_zero (inv_ne_zero ea) hb0',eC,?_,?_,?_⟩
  · have nB := frame_norm hn h2 hv ht hb0 hb eb
    have nA := frame_norm hn h2 hv hs ha0 hc ec
    rw [show normI B'=normI B*r by dsimp only [B']; rw [normI_mul hn h2 hB (ram_inv hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩)),ram_norm hr hd]] at nB
    rw [show normI A'=normI A*r by dsimp only [A']; rw [normI_mul hn h2 hA (ram_inv hn h2 (Nat.mem_divisors.mpr ⟨hd,by omega⟩)),ram_norm hr hd]] at nA
    rw [map_mul,map_inv₀,Quaternion.normSq_star,nB,nA]
    have e : Quaternion.normSq (r:Q)=(r:ℚ)^2 := by simpa only [Quaternion.coe_natCast] using Quaternion.normSq_coe (r:ℚ)
    rw [e]; push_cast; field_simp
  · rw [ram_full hv hr hd B A,hfull,←transport_scale]; rfl
  · have h := ram_binary hv hn h2 hr hd B A
    change sandwich hv B' (conjugate A') (binary v)=_ at h
    have e : line (r:Q)⁻¹*(line (r:Q)*sandwich hv B (conjugate A) (binary v))=sandwich hv B (conjugate A) (binary v) := by
      rw [←mul_assoc,two_sided_inverse ea,one_mul]
    rw [←e,←h,hL]; exact transport_scale ..
theorem filtered (hn : Squarefree n) (h2 : n%8=3) {A B : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B) (r : ℕ) (q : Q) :
    q∈sandwich hv B (conjugate A) (TunnellFilteredGlue.filt n v (glue hv r)) ↔
      q∈sandwich hv B (conjugate A) (glue hv r) ∧ (n:Q)*q∈sandwich hv B (conjugate A) (binary v) := by
  have hd : n≠0 := by omega
  have hw : bimod v (line (n:Q)⁻¹*binary v) := bimod_scalar (binary_stable hn h2 hv) _
    (fun q => (show Commute (n:Q) q from Nat.cast_comm n q).inv_left₀)
  rw [cutoff hd,inf_twist hv hn h2 hB (isInv_conjugate hn h2 hA) (stable hn h2 hv) hw,
    scalar_twist hv _ _ _ (fun q => (show Commute (n:Q) q from Nat.cast_comm n q).inv_left₀),Submodule.mem_inf,Submodule.mem_span_singleton_mul]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨y,hy,rfl⟩; rw [←mul_assoc,mul_inv_cancel₀ (nat_nonzero hd),one_mul]; exact hy
  · intro h; exact ⟨_,h,by rw [←mul_assoc,inv_mul_cancel₀ (nat_nonzero hd),one_mul]⟩
end
end TunnellGlueIsometry
end

/- TunnellGlueNorms -/
section
namespace TunnellGlueNorms
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellEmbeddedIdeals
open TunnellIdealHNF TunnellPairComponents TunnellCMGluing TunnellSwitchComponents TunnellIdealGluings TunnellBinaryPairModel
open TunnellFrameNorm TunnellIntertwinerTheta TunnellGlueIsometry TunnellGenusCharacter TunnellClassThetaCount TunnellIdealThetaExpansion TunnellReferenceGenus
noncomputable section
variable {n : ℕ} {v : Triple} (hv : v∈shell n)
lemma norm_plusI (hn : Squarefree n) (h2 : n%8=3) {A B : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B) :
    normI (plusI B A)=normI B*normI A := by rw [plusI,normI_mul hn h2 hB (isInv_conjugate hn h2 hA),conj_norm hn h2 hA]
lemma norm_minusI (hn : Squarefree n) (h2 : n%8=3) {A B C₀ : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B) (hC : IsInv C₀) :
    normI (minusI B A C₀)=normI B*normI C₀*normI A := by
  rw [minusI,normI_mul hn h2 (isInv_mul hn h2 (isInv_conjugate hn h2 hB) hC) (isInv_conjugate hn h2 hA),
    normI_mul hn h2 (isInv_conjugate hn h2 hB) hC,conj_norm hn h2 hA,conj_norm hn h2 hB]
theorem eval_norm (hn : Squarefree n) (h2 : n%8=3) {A B C₀ : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B) (hC : IsInv C₀)
    {u : Q} (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (hu0 : u≠0) (nC : Quaternion.normSq u*2=(normI C₀:ℚ)) (ec : image hv C₀=line u*Ja v v) (x : (plusI B A)×(minusI B A C₀)) :
    Quaternion.normSq (eval hv u _ _ x)=(normI B:ℚ)*normI A*(TunnellIntegralPacket.value x:ℤ) := by
  have nC : Quaternion.normSq u=(normI C₀:ℚ)/2 := by linarith
  have hc0 : (normI C₀:ℚ)≠0 := by exact_mod_cast (normI_positive (by omega) C₀ hC.1).ne'
  have hu' := hu
  have hc (L : Ideal (TunnellIdealHNF.R n)) (y : L) : embed n v hv y.val∈C v := center_image hv L ⟨_,y.property,rfl⟩
  have hright := scale_anti hu' hu0 (hc _ x.2)
  have hright' : 2*(u⁻¹*embed n v hv x.2.val)∈anti v := by simpa only [zsmul_eq_mul,Int.cast_ofNat] using (anti v).smul_mem (2:ℤ) hright
  change Quaternion.normSq (embed _ _ hv x.1.val+2*(u⁻¹*embed _ _ hv x.2.val))=_
  have n2 : Quaternion.normSq (2:Q)=4 := by
    have e (k : ℕ) : Quaternion.normSq (k:Q)=(k:ℚ)^2 := by simpa only [Quaternion.coe_natCast] using Quaternion.normSq_coe (k:ℚ)
    exact (e 2).trans (by norm_num)
  have hI : IsInv (plusI B A) := isInv_mul hn h2 hB (isInv_conjugate hn h2 hA)
  have hJ : IsInv (minusI B A C₀) := isInv_mul hn h2 (isInv_mul hn h2 (isInv_conjugate hn h2 hB) hC) (isInv_conjugate hn h2 hA)
  rw [orthogonal (by omega) hv (hc _ x.1) hright',map_mul,map_mul,map_inv₀,n2,nC,norm_embed,norm_embed,
    norm_valZ hn h2 hI,norm_valZ hn h2 hJ,norm_plusI hn h2 hA hB,norm_minusI hn h2 hA hB hC]
  unfold TunnellIntegralPacket.value; push_cast; field_simp <;> ring
lemma act_norm (b c : Q) (N : ℚ) (hn : Quaternion.normSq b*Quaternion.normSq c=N) (x : Q) :
    Quaternion.normSq (action b c x)=N*Quaternion.normSq x := by
  unfold action; rw [map_mul,map_mul,←hn]; ring
end
end TunnellGlueNorms
end

/- TunnellGeometricPacket -/
section
namespace TunnellGeometricPacket
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellEmbeddedIdeals
open TunnellIdealHNF TunnellPairComponents TunnellSwitchComponents TunnellIdealGluings TunnellBinaryPairModel
open TunnellFrameNorm TunnellIntertwinerTheta TunnellGlueIsometry TunnellGenusCharacter TunnellClassThetaCount TunnellIdealThetaExpansion
open TunnellRamifiedSwitch TunnellFilteredGlue TunnellGlueMaximal TunnellRamifiedClasses TunnellGlueNorms TunnellIntegralPacket
open TunnellIdealFormBasis TunnellRamifiedLines TunnellGluePacket TunnellFramedGlue TunnellReferenceGenus
noncomputable section
variable {M : Type*} [AddCommGroup M]
def numerator (n : ℕ) (e : M →+ Q) (D : Lattice) : AddSubgroup M :=
  (line (n:Q)*D).toAddSubgroup.comap e
lemma mem_num (n : ℕ) (e : M →+ Q) (D : Lattice) (x : M) :
    x∈numerator n e D ↔ ∃ q∈D, (n:Q)*q=e x := Submodule.mem_span_singleton_mul
lemma range_in (n : ℕ) {e : M →+ Q} {D L : Lattice} (he : e.range.toIntSubmodule=L) (hle : L≤D) (x : M) :
    (n:ℤ) • x∈numerator n e D := by
  rw [mem_num,map_zsmul,zsmul_eq_mul,Int.cast_natCast]
  exact ⟨e x,hle (he ▸ (show e x∈e.range.toIntSubmodule from ⟨x,rfl⟩)),rfl⟩
lemma pairL_le (s t : Triple) : pairL s t≤O := by
  apply sup_le (fun _ h => h.1)
  intro x hx; obtain ⟨y,hy,rfl⟩ := Submodule.mem_span_singleton_mul.mp hx
  simpa only [zsmul_eq_mul,Int.cast_ofNat] using O.smul_mem (2:ℤ) (Ja_le s t hy).1
lemma recover {n : ℕ} (hd : n≠0) {e : M →+ Q} {D D' K K' L : Lattice} (eL : e.range.toIntSubmodule=L)
    (hK : ∀ q, q∈K ↔ q∈D ∧ (n:Q)*q∈L) (hK' : ∀ q, q∈K' ↔ q∈D' ∧ (n:Q)*q∈L)
    (h : numerator n e D ≤ numerator n e D') : K≤K' := by
  intro q hq; obtain ⟨hx,hy⟩ := (hK _).mp hq
  obtain ⟨x,ex⟩ : ∃ x, e x=(n:Q)*q := by rw [←eL] at hy; exact hy
  obtain ⟨q',hq',eq⟩ := (mem_num _ _ _ _).mp (h ((mem_num _ _ _ _).mpr ⟨q,hx,ex.symm⟩))
  exact (hK' _).mpr ⟨(mul_left_cancel₀ (nat_nonzero hd) (eq.trans ex)) ▸ hq',hy⟩
lemma maximal {n p : ℕ} [Fact p.Prime] (hp : p∣n) (hp2 : p≠2) (hn : Squarefree n) (hd : 0<n)
    {s t : Triple} (hs : s∈shell n) (ht : t∈shell n) {e : M →+ Q} {D L : Lattice} (eL : e.range.toIntSubmodule=L)
    {b c : Q} (hb : b≠0) (hc : c≠0) (hD : D=transport b c O) (hL : L=transport b c (pairL s t)) :
    ∃ x∈numerator n e D, ¬∃ y:M, x=(p:ℤ) • y := by
  obtain ⟨q,hq,ha,h₀⟩ := nonzero hp hp2 hn hd hs ht
  have hq' : action b c q∈D := hD ▸ (action_mem hb hc O q).mpr hq
  have hqL : (n:Q)*action b c q∈L := by rw [hL,action_nat,action_mem hb hc]; exact (admits_mem ..).mp ha
  obtain ⟨x,ex⟩ : ∃ x, e x=(n:Q)*action b c q := by rw [←eL] at hqL; exact hqL
  refine ⟨x,(mem_num _ _ _ _).mpr ⟨_,hq',ex.symm⟩,?_⟩
  rintro ⟨y,rfl⟩
  rw [map_zsmul,zsmul_eq_mul,Int.cast_natCast] at ex
  have hdv : (n:Q)=(p:Q)*((n/p:ℕ):Q) := by rw [←Nat.cast_mul,Nat.mul_div_cancel' hp]
  rw [hdv,mul_assoc] at ex
  have her := mul_left_cancel₀ (nat_nonzero (Fact.out:p.Prime).ne_zero) ex
  have hmem : e y∈L := eL ▸ (show e y∈e.range.toIntSubmodule from ⟨y,rfl⟩)
  rw [her,action_nat,hL,action_mem hb hc] at hmem
  exact h₀ hmem
variable {n : ℕ} {v : Triple} (hv : v∈shell n)
private instance prime (i : P n) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
def orders (A B : Ideal (TunnellIdealHNF.R n)) (r : ↥n.divisors) := sandwich hv B (conjugate A) (glue hv r.val)
def gluing (u : Q) (A B C₀ : Ideal (TunnellIdealHNF.R n)) (r : ↥n.divisors) := numerator n (eval hv u (plusI B A) (minusI B A C₀)) (orders hv A B r)
theorem properties (hn : Squarefree n) (h2 : n%8=3) (hodd : Odd n)
    {A B C₀ : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B) (hC : IsInv C₀)
    {u : Q} (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (hu0 : u≠0) (nC : Quaternion.normSq u*2=(normI C₀:ℚ)) (ec : image hv C₀=line u*Ja v v)
    : let X := gluing hv u A B C₀
      Function.Injective X ∧ (∀ r (y : (plusI B A)×(minusI B A C₀)), (n:ℤ) • y∈X r) ∧
      (∀ r x, x∈X r → (n:ℤ)^2∣value x) ∧ (∀ r (i : P n), ∃ x∈X r, ¬∃ y : (plusI B A)×(minusI B A C₀), x=(i.val:ℤ) • y) := by
  classical
  let e := eval hv u (plusI B A) (minusI B A C₀)
  let L := sandwich hv B (conjugate A) (binary v)
  let D := orders hv A B
  let X := gluing hv u A B C₀
  let K (r : ↥n.divisors) := sandwich hv B (conjugate A) (TunnellFilteredGlue.filt n v (glue hv r.val))
  have h₀ : 0<n := by omega
  have hI : IsInv (plusI B A) := isInv_mul hn h2 hB (isInv_conjugate hn h2 hA)
  have hJ : IsInv (minusI B A C₀) := isInv_mul hn h2 (isInv_mul hn h2 (isInv_conjugate hn h2 hB) hC) (isInv_conjugate hn h2 hA)
  have eL : e.range.toIntSubmodule=L := range_eq hv hn h2 hu hu0 ec B A
  have hK (r : ↥n.divisors) (q : Q) : q∈K r ↔ q∈D r ∧ (n:Q)*q∈L := filtered hv hn h2 hA hB r.val q
  have hi : Function.Injective X := by
    intro a b eq; apply distinct hn hodd h2 hv hB (isInv_conjugate hn h2 hA)
    exact le_antisymm (recover h₀.ne' eL (hK a) (hK b) eq.le) (recover h₀.ne' eL (hK b) (hK a) eq.ge)
  have F (r : ↥n.divisors) : ∃ s∈shell n, ∃ t∈shell n, ∃ b c : Q, b≠0 ∧ c≠0 ∧
      Quaternion.normSq b*Quaternion.normSq c=(normI B:ℚ)*normI A ∧ D r=transport b c O ∧ L=transport b c (pairL s t) := by
    obtain ⟨hr,hd0⟩ := Nat.mem_divisors.mp r.property
    obtain ⟨b,c,hb,hc,hnr,hD,hL⟩ := frames hv hn h2 hA hB (Nat.pos_of_dvd_of_pos hr h₀) hr
    refine ⟨_,(Finset.mem_filter.mp (rep hv hn h2 (isInv_mul hn h2 hA (ram_inv hn h2 r.property))).property).1,
      _,(Finset.mem_filter.mp (rep hv hn h2 (isInv_mul hn h2 hB (ram_inv hn h2 r.property))).property).1,b,c,hb,hc,hnr,hD,hL⟩
  refine ⟨hi,?_,?_,?_⟩
  · intro r x; obtain ⟨s,_,t,_,b,c,hb,hc,_,hD,hL⟩ := F r
    apply range_in n eL _ x
    change L≤D r; rw [hL,hD]; exact mul_le_mul_left (mul_le_mul_right (pairL_le s t) _) _
  · intro r x hx; obtain ⟨s,_,t,_,b,c,hb,hc,hNr,hD,_⟩ := F r
    obtain ⟨q,hq,eq⟩ := (mem_num n e (D r) x).mp hx
    obtain ⟨y,hy,rfl⟩ := mem_transport.mp (hD ▸ hq)
    obtain ⟨k,hk⟩ := norm_int hy
    have ee := congrArg Quaternion.normSq eq
    rw [map_mul,act_norm b c _ hNr,hk,eval_norm hv hn h2 hA hB hC hu hu0 nC ec] at ee
    have eN : Quaternion.normSq (n:Q)=(n:ℚ)^2 := by simpa only [Quaternion.coe_natCast] using Quaternion.normSq_coe (n:ℚ)
    rw [eN] at ee
    have hp : (normI B:ℚ)*normI A≠0 := mul_ne_zero (by exact_mod_cast (normI_positive (by omega) B hB.1).ne') (by exact_mod_cast (normI_positive (by omega) A hA.1).ne')
    refine ⟨k,?_⟩
    have h : (value x:ℚ)=(n:ℚ)^2*k := by apply mul_left_cancel₀ hp; linear_combination -ee
    exact_mod_cast h
  · intro r i; obtain ⟨s,hs',t,ht',b,c,hb,hc,_,hD,hL⟩ := F r
    have hp := Nat.dvd_of_mem_primeFactors i.property
    have hp2 : i.val≠2 := by intro he; rw [he] at hp; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp)
    exact maximal hp hp2 hn h₀ hs' ht' eL hb hc hD hL
theorem geometric (hn : Squarefree n) (h2 : n%8=3) (hodd : Odd n)
    {A B C₀ : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B) (hC : IsInv C₀)
    {u : Q} (hu : (TunnellHurwitz.pure) v*u= -(u*(TunnellHurwitz.pure) v)) (hu0 : u≠0) (nC : Quaternion.normSq u*2=(normI C₀:ℚ)) (ec : image hv C₀=line u*Ja v v)
    (U : (i : P n) → LocalBasis i.val (plusI B A)) (V : (i : P n) → LocalBasis i.val (minusI B A C₀)) :
    ∃ z : (i : P n) → ZMod i.val, (∀ i, z i^2=parameter U V i) ∧
      ∃ E : ↥n.divisors ≃ (P n → Bool), ∀ r, (gluing hv u A B C₀ r).map (packet U V)=linePacket (TunnellAllRamifiedLines.signed z (E r)) := by
  obtain ⟨hi,hD,hN,hmax⟩ := properties hv hn h2 hodd hA hB hC hu hu0 nC ec
  exact TunnellIntegralPacket.trace U V hn h2 (isInv_mul hn h2 hB (isInv_conjugate hn h2 hA))
    (isInv_mul hn h2 (isInv_mul hn h2 (isInv_conjugate hn h2 hB) hC) (isInv_conjugate hn h2 hA)) hodd _ hi hD hN hmax
end
end TunnellGeometricPacket
end
