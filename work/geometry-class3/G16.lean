import OMADev.Geo3.G15

/- TunnellFilteredGlue -/
section
namespace TunnellFilteredGlue
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellEmbeddedIdeals TunnellRamifiedClasses
open TunnellIdealHNF TunnellPairComponents TunnellCMGluing TunnellRamifiedSwitch TunnellSwitchComponents TunnellReferenceGenus
noncomputable section
/-- The intertwiners of v together with twice the anti-part. -/
def binary (v : Triple) : Lattice := J v v ⊔ line 2*Ja v v
def filt (n : ℕ) (v : Triple) (D : Lattice) : Lattice :=
  D ⊓ (binary v).comap ((AddMonoidHom.mulLeft (n:Q)).toIntLinearMap)
lemma mem_filt (n : ℕ) (v : Triple) (D : Lattice) (x : Q) :
    x∈filt n v D ↔ x∈D ∧ (n:Q)*x∈binary v := Iff.rfl
lemma stable {n a : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) :
    J v v*glue hv a*J v v=glue hv a := by
  let I := image hv (ram n a)
  let U := line (a:Q)⁻¹
  have he : I*J v v=I := by rw [←image_order hn h2 hv,←image_mul,Ideal.mul_top]
  have he' : J v v*I=I := by rw [←image_order hn h2 hv,←image_mul,Ideal.top_mul]
  have hc : J v v*U=U*J v v := ideals_comm hn hv (fun _ h => mem_C.mpr h.2) (invscalar_C a)
  change J v v*(U*(I*O*I))*J v v=_
  calc _=U*((J v v*I)*O*(I*J v v)) := by rw [←mul_assoc (J v v),hc]; simp only [mul_assoc]
       _=_ := by rw [he,he']; rfl
lemma eight_mem {n a : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
    (ha : 0<a) (had : a∣n) {x : Q} (hx : x∈glue hv a) : (8:Q)*x∈filt n v (glue hv a) := by
  obtain ⟨l,hl,r,hr,e⟩ := integral_projectors hv (stable hn h2 hv).le hx
  have hc := fixed_components hn h2 hv ha had
  rw [hc.1] at hl; rw [hc.2] at hr
  have el : 4*l∈J v v := by simpa only [zsmul_eq_mul,Int.cast_ofNat] using (J v v).smul_mem (4:ℤ) hl
  have er : 2*(2*r)∈line 2*Ja v v := Submodule.mem_span_singleton_mul.mpr ⟨2*r,two_anti hr,rfl⟩
  have e' : (n:Q)*(8*x)=4*l+2*(2*r) := by
    calc _=4*(((2*n:ℕ):Q)*x) := by push_cast; noncomm_ring
         _=_ := by rw [e,mul_add]; noncomm_ring
  rw [mem_filt]; constructor
  · simpa only [zsmul_eq_mul,Int.cast_ofNat] using (glue hv a).smul_mem (8:ℤ) hx
  · rw [e']; exact Submodule.add_mem_sup el er
lemma contains_scalar {n a : ℕ} {v : Triple} (hv : v∈shell n) (ha : a≠0) {x : Q} (hx : x∈O) : (a:Q)*x∈glue hv a := by
  have h : (a:Q)∈image hv (ram n a) := ⟨a,(show principal (a:TunnellIdealHNF.R n) ≤ ram n a from le_sup_left)
    (Ideal.mem_span_singleton_self _),map_natCast (embed n v hv) a⟩
  apply Submodule.mem_span_singleton_mul.mpr
  refine ⟨_,Submodule.mul_mem_mul (Submodule.mul_mem_mul h hx) h,?_⟩
  rw [←mul_assoc,←mul_assoc,inv_mul_cancel₀ (nat_nonzero ha),one_mul,Nat.cast_comm a]
lemma recover {n a b : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
    (ha : 0<a) (hb : 0<b) (had : a∣n) (hab : Odd (a*b))
    (h : filt n v (glue hv a) ≤ filt n v (glue hv b)) : glue hv a ≤ glue hv b := by
  obtain ⟨u,w,eh⟩ := ((Nat.coprime_two_right.mpr hab).pow_right 3 : Nat.Coprime (a*b) 8).isCoprime
  intro x hx
  have h8 := (h (eight_mem hn h2 hv ha had hx)).1
  have h₁ := contains_scalar hv hb.ne' (clear_denom hv ha.ne' hx)
  have e : (u:ℤ)*(a*b)+w*8=1 := by exact_mod_cast eh
  have e' := congrArg (fun k:ℤ => (k:Q)) e
  push_cast at e'
  have eQ : x=(u:Q)*((b:Q)*((a:Q)*x))+(w:Q)*(8*x) := by
    calc x=(((u:Q)*(a*b)+w*8)*x) := by rw [e',one_mul]
         _=_ := by rw [Nat.cast_comm a (b:Q)]; noncomm_ring
  rw [eQ]
  exact (glue hv b).add_mem (by simpa only [zsmul_eq_mul] using (glue hv b).smul_mem u h₁)
    (by simpa only [zsmul_eq_mul] using (glue hv b).smul_mem w h8)
theorem injective {n : ℕ} (hn : Squarefree n) (hd : Odd n) (h2 : n%8=3)
    {v : Triple} (hv : v∈shell n) : Function.Injective (fun a : ↥n.divisors => filt n v (glue hv a.val)) := by
  intro a b e
  obtain ⟨ha,h0⟩ := Nat.mem_divisors.mp a.property
  obtain ⟨hb,_⟩ := Nat.mem_divisors.mp b.property
  have ha0 := Nat.pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero h0)
  have hb0 := Nat.pos_of_dvd_of_pos hb (Nat.pos_of_ne_zero h0)
  have hO {k : ℕ} (hk : k∣n) : Odd k := Nat.not_even_iff_odd.mp fun hh => (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hh).trans hk))
  apply TunnellRamifiedSwitch.injective hn hd hv
  exact le_antisymm (recover hn h2 hv ha0 hb0 ha ((hO ha).mul (hO hb)) e.le)
    (recover hn h2 hv hb0 ha0 hb ((hO hb).mul (hO ha)) e.ge)
end
end TunnellFilteredGlue
end

/- TunnellIdealGluings -/
section
namespace TunnellIdealGluings
open TunnellShell TunnellHurwitz TunnellToricClass TunnellToricLocal TunnellEmbeddedIdeals TunnellRamifiedClasses
open TunnellIdealHNF TunnellPairComponents TunnellCMGluing TunnellRamifiedSwitch TunnellSwitchComponents TunnellFilteredGlue TunnellReferenceGenus
noncomputable section
def bimod (v : Triple) (D : Lattice) := J v v*D*J v v=D
lemma bimod_iff {v : Triple} {D : Lattice} : bimod v D ↔ J v v*D*J v v≤D := by
  refine ⟨fun h => h.le,fun h => le_antisymm h ?_⟩
  have hR : 1≤J v v := Submodule.one_le.mpr (one_J v)
  calc D=1*D*1 := by rw [one_mul,mul_one]
       _≤_ := mul_le_mul' (mul_le_mul_left hR D) hR
lemma bimod_inf {v : Triple} {D E : Lattice} (hd : bimod v D) (he : bimod v E) : bimod v (D ⊓ E) := by
  apply bimod_iff.mpr; apply le_inf
  · exact (mul_le_mul_left (mul_le_mul_right inf_le_left _) _).trans hd.le
  · exact (mul_le_mul_left (mul_le_mul_right inf_le_right _) _).trans he.le
lemma bimod_sup {v : Triple} {D E : Lattice} (hd : bimod v D) (he : bimod v E) : bimod v (D ⊔ E) := by
  change _=_; rw [Submodule.mul_sup,Submodule.sup_mul,hd,he]
lemma bimod_scalar {v : Triple} {D : Lattice} (hd : bimod v D) (u : Q) (hu : ∀ q:Q,u*q=q*u) : bimod v (line u*D) := by
  unfold bimod
  rw [←mul_assoc,←line_central u hu (J v v)]
  simpa only [mul_assoc] using congrArg (line u*·) hd
lemma cutoff {n : ℕ} (hd : n≠0) (v : Triple) (D : Lattice) :
    filt n v D=D ⊓ line (n:Q)⁻¹*binary v := by
  ext x; rw [mem_filt,Submodule.mem_inf,Submodule.mem_span_singleton_mul]
  apply and_congr_right; intro _
  constructor
  · intro h; exact ⟨(n:Q)*x,h,by rw [←mul_assoc,inv_mul_cancel₀ (nat_nonzero hd),one_mul]⟩
  · rintro ⟨y,hy,rfl⟩; rw [←mul_assoc,mul_inv_cancel₀ (nat_nonzero hd),one_mul]; exact hy
lemma binary_stable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) :
    bimod v (binary v) := by
  have hr : bimod v (J v v) := by unfold bimod; rw [J_comp hn h2 hv hv,J_comp hn h2 hv hv]
  have hs : bimod v (Ja v v) := bimod_iff.mpr (Ja_stable hn h2 hv)
  exact bimod_sup hr (bimod_scalar hs 2 (fun q => by noncomm_ring))
lemma filt_stable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) {D : Lattice} (hD : bimod v D) :
    bimod v (filt n v D) := by
  rw [cutoff (by omega)]
  exact bimod_inf hD (bimod_scalar (binary_stable hn h2 hv) _ (fun q => (show Commute (n:Q) q from Nat.cast_comm n q).inv_left₀))
def sandwich {n : ℕ} {v : Triple} (hv : v∈shell n) (A B : Ideal (TunnellIdealHNF.R n)) (D : Lattice) :=
  image hv A*D*image hv B
lemma cancel {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) {A B : Ideal (TunnellIdealHNF.R n)}
    (hA : IsInv A) (hB : IsInv B) {D E : Lattice} (hD : bimod v D) (hE : bimod v E)
    (eq : sandwich hv A B D=sandwich hv A B E) : D=E := by
  obtain ⟨A',hA',eA⟩ := (image_isIdeal hn h2 hv A hA).2.2.2
  obtain ⟨B',_,eB⟩ := (image_isIdeal hn h2 hv B hB).2.2.2
  have eA' := (ideals_comm hn hv hA' (center_image hv A)).trans eA
  have tr (L : Lattice) : A'*sandwich hv A B L*B'=J v v*L*J v v := by
    calc _=(A'*image hv A)*L*(image hv B*B') := by simp only [sandwich,mul_assoc]
         _=_ := by rw [eA',eB]
  exact hD.symm.trans ((tr D).symm.trans ((congrArg (fun L => A'*L*B') eq).trans ((tr E).trans hE)))
theorem distinct {n : ℕ} (hn : Squarefree n) (hd : Odd n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
    {A B : Ideal (TunnellIdealHNF.R n)} (hA : IsInv A) (hB : IsInv B) :
    Function.Injective (fun a : ↥n.divisors => sandwich hv A B (filt n v (glue hv a.val))) := by
  intro a b he
  apply TunnellFilteredGlue.injective hn hd h2 hv
  exact cancel hn h2 hv hA hB (filt_stable hn h2 hv (stable hn h2 hv)) (filt_stable hn h2 hv (stable hn h2 hv)) he
theorem base_change {n : ℕ} {v : Triple} (hv : v∈shell n) (a : ℕ) (A B : Ideal (TunnellIdealHNF.R n)) :
    sandwich hv A B (glue hv a)=line (a:Q)⁻¹*sandwich hv (A*ram n a) (ram n a*B) O := by
  have hc (q : Q) : (a:Q)⁻¹*q=q*(a:Q)⁻¹ := (show Commute (a:Q) q from Nat.cast_comm a q).inv_left₀
  unfold sandwich glue; rw [image_mul,image_mul]
  rw [←mul_assoc (image hv A),←line_central _ hc (image hv A)]
  simp only [mul_assoc]
lemma O_extends {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v s : Triple} (hv : v∈shell n) (hs : s∈shell n) :
    O*J v s=O := by
  have hle : (1:Lattice)≤J s v*J v s := by rw [J_comp hn h2 hv hs]; exact Submodule.one_le.mpr (one_J _)
  have hle' : (1:Lattice)≤O*J v s := hle.trans (mul_le_mul_left (show J s v≤O from fun _ h => h.1) _)
  apply le_antisymm ((mul_le_mul_right (show J v s≤O from fun _ h => h.1) _).trans mul_O.le)
  calc O=O*1 := (mul_one _).symm
       _≤O*(O*J v s) := mul_le_mul_right hle' _
       _=_ := by rw [←mul_assoc,mul_O]
theorem framed {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v s t : Triple} (hv : v∈shell n) (hs : s∈shell n) (ht : t∈shell n)
    {A B : Ideal (TunnellIdealHNF.R n)} {a b : Q} (eB : image hv B=line b*J v t) (eA : image hv A=line a*J v s) :
    sandwich hv B (conjugate A) O=line b*O*line (star a) := by
  unfold sandwich; rw [eB,conj_frame hv eA,mul_assoc (line b) (J v t),J_extends hn h2 hv ht]
  calc _=line b*(O*J s v)*line (star a) := by simp only [mul_assoc]
       _=_ := by rw [O_extends hn h2 hs hv]
end
end TunnellIdealGluings
end
