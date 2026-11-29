/- TunnellBrandtTranslate -/
section
namespace TunnellBrandtTranslate
open TunnellHurwitzFour TunnellHurwitz TunnellToric TunnellToricSign TunnellShell TunnellQuaternion TunnellBrandt TunnellBrandtDoubleCoset Finset
lemma nr_mul {R : Type*} [CommRing R] (x y : H R) : nr (prod x y)=nr x*nr y := by
  obtain ⟨a,b,c,d⟩ := x; obtain ⟨u,v,w,t⟩ := y; dsimp [nr,prod]; ring
lemma units_mul {x y : H4} (hx : x∈units) (hy : y∈units) : prod x y∈units := by
  have t : ∀ a b : Z4, a.val%2=1 → b.val%2=1 → (a*b).val%2=1 := by decide
  simp only [units,mem_filter,mem_univ,true_and] at *
  rw [nr_mul]; exact t _ _ hx hy
lemma exists_lift {u : H4} (hu : u∈units) : ∃ W : H ℤ, modFour W=u ∧ Odd (nr W) := by
  obtain ⟨a,b,c,d⟩ := u
  let W : H ℤ := ((a.val:ℤ),(b.val:ℤ),(c.val:ℤ),(d.val:ℤ))
  have e : modFour W=(a,b,c,d) := by simp [modFour,W]
  refine ⟨W,e,?_⟩
  have h : nr (modFour W)=((nr W:ℤ):Z4) := by simp [nr,modFour,W]
  rw [e] at h
  have hh := ZMod.val_intCast (n:=4) (nr W)
  have hv := (mem_filter.mp hu).2
  rw [h] at hv
  exact Int.odd_iff.mpr (by omega)
def cw8 (v : Vec Z8) : ℤ :=
  if v.1.val%2=1 ∧ v.2.1.val%2=1 then (if v.2.2=0 then 1 else if v.2.2=4 then -1 else 0) else 0
def wt8 (v : Vec Z8) : ℤ := cw8 v+cw8 (v.2.1,v.2.2,v.1)+cw8 (v.2.2,v.1,v.2.1)
lemma cw8_eq (v : Triple) : coordWeight v=cw8 (redVec v) := by
  obtain ⟨x,y,z⟩ := v
  have hA := ZMod.val_intCast (n:=8) x
  have hB := ZMod.val_intCast (n:=8) y
  have hC := ZMod.val_intCast (n:=8) z
  have hx : Odd x ↔ (x:Z8).val%2=1 := by rw [Int.odd_iff]; omega
  have hy : Odd y ↔ (y:Z8).val%2=1 := by rw [Int.odd_iff]; omega
  have h0 : (z:Z8)=0 ↔ z%8=0 := by rw [←(ZMod.val_injective 8).eq_iff]; change _=0 ↔ _; omega
  have h4 : (z:Z8)=4 ↔ z%8=4 := by rw [←(ZMod.val_injective 8).eq_iff]; change _=4 ↔ _; omega
  simp only [coordWeight_eq,cw8,redVec,hx,hy,h0,h4,lastWeight]
lemma weight_wt8 (v : Triple) : weight v=wt8 (redVec v) := by
  simp only [weight,cw8_eq,wt8,rot,redVec]
set_option maxRecDepth 100000 in
lemma wt_table : ∀ Q : H Z8, (nr Q).val%2=1 → wt8 (rotate Q (1,1,0))=color (rotate Q (1,1,0)) := by decide +kernel
lemma odd8 {Q : H ℤ} (h : Odd (nr Q)) : (nr (redH Q)).val%2=1 := by
  have e : nr (redH Q)=((nr Q:ℤ):Z8) := by obtain ⟨a,b,c,d⟩ := Q; simp [nr,redH]
  rw [e]
  have hh := ZMod.val_intCast (n:=8) (nr Q)
  have he := Int.odd_iff.mp h
  omega
lemma char_weight {Q : H ℤ} (hQ : Odd (nr Q)) :
    character (modFour Q)=weight (TunnellToricSign.rotate Q (1,1,0)) := by
  have hc := color_rotate (v:=(1,1,0)) (by decide) (by decide) (by decide) hQ
  rw [show color (redVec (1,1,0))=1 by decide,mul_one] at hc
  rw [←hc,weight_wt8,red_rot,show redVec ((1,1,0):Triple)=((1,1,0):Vec Z8) by decide]
  exact (wt_table _ (odd8 hQ)).symm
lemma rotate_mul (q r : H ℤ) (v : Triple) :
    TunnellToricSign.rotate (prod q r) v=TunnellToricSign.rotate q (TunnellToricSign.rotate r v) := by
  apply TunnellHurwitz.pure_injective
  simp only [rotate_eq,act,hamZ_mul,star_mul,mul_assoc]
theorem translate_lipschitz {m : ℕ} (hm : Odd m) {u : H4} (hu : u∈units) :
    ∑ q∈quatShell m, character (prod (modFour (integral q)) u)=8*etaCoeff m*character u := by
  obtain ⟨W,rfl,hW⟩ := exists_lift hu
  have h (q : QInt) (hq : q∈quatShell m) : character (prod (modFour (integral q)) (modFour W))=
      weight (TunnellQuaternion.rotate q (TunnellToricSign.rotate W (1,1,0))) := by
    have ho : Odd (nr (prod (integral q) W)) := by
      rw [nr_mul,integral_norm,mem_quatShell.mp hq]; exact (by exact_mod_cast hm : Odd (m:ℤ)).mul hW
    rw [←modFour_mul,char_weight ho,rotate_mul,integral_rot]
  rw [sum_congr rfl h,raw_eigenvalue m hm,char_weight hW]
theorem translate_hurwitz {m : ℕ} (hm : Odd m) {u : H4} (hu : u∈units) :
    ∑ q∈normShell m, character (prod (modFour q) u)=24*etaCoeff m*character u := by
  rw [normShell,sum_image (encode_inj hm),sum_product]
  have h (i : Fin 3) : (∑ q∈quatShell m, character (prod (modFour (TunnellBrandt.encode (i,q))) u))=
      8*etaCoeff m*character u := by
    rw [←translate_lipschitz hm hu]
    apply sum_congr rfl; intro q hq
    have he : modFour (TunnellBrandt.U i)=TunnellBrandt.U i := by fin_cases i <;> rfl
    rw [TunnellBrandt.encode,modFour_mul,he,hmul_assoc]
    exact char_U_table _ (units_mul (odd_units _ (by rw [integral_norm,mem_quatShell.mp hq]; exact_mod_cast hm)) hu) i
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
end TunnellBrandtTranslate
end
