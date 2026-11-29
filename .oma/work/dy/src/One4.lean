/- TunnellDyadicOne, S4: class of a sphere point from its residues modulo 8 -/
section
namespace TunnellDyadicOne
open TunnellHurwitzFour TunnellShell TunnellToricSign TunnellTwoProjectionTransport Finset
def phi (i : Fin 4) : ℤ := ![1,-1,0,0] i
def phi' (i : Fin 4) : ℤ := ![0,0,1,-1] i
def chi (x : Z8) : ℤ := if x.val%4=1 then 1 else -1
def Phi (w : Vec Z8) : ℤ :=
  if w.2.1.val%4=0 ∧ w.2.2.val%4=0 then (if w.2.1+w.2.2=0 then 1 else -1) else 0
def Phi' (w : Vec Z8) : ℤ :=
  if w.2.1.val%4=2 ∧ w.2.2.val%4=2 then (if (w.2.1=w.2.2 ↔ w.1.val%4=3) then 1 else -1) else 0
set_option maxRecDepth 100000 in
lemma class_table : ∀ q∈units, ∀ x : Z8, x.val%2=1 → ∀ k l : ZMod 2,
    let v : Vec Z8 := (x,4*(k.val:Z8),4*(l.val:Z8))
    let w := rotate (lift4 q) v
    w.1.val%2=1 → Phi w=phi (cl q)*Phi v ∧ Phi' w=phi' (cl q)*(Phi v*chi x) := by decide +kernel
set_option maxRecDepth 100000 in
lemma shift_table : ∀ (w : Vec Z8) (t : Z8), let w' : Vec Z8 := (w.1+4*t,w.2.1+4*t,w.2.2+4*t)
    w'.1.val%2=w.1.val%2 ∧ Phi w'=Phi w ∧ Phi' w'=Phi' w := by decide +kernel
set_option maxRecDepth 100000 in
lemma scale_table : ∀ t : Z8, t.val%2=1 → ∀ w : Vec Z8, w.1.val%2=1 → let w' : Vec Z8 := (t*w.1,t*w.2.1,t*w.2.2)
    w'.1.val%2=1 ∧ Phi w'=Phi w ∧ Phi' w'=chi t*Phi' w := by decide +kernel
set_option maxRecDepth 100000 in
lemma symm_table : ∀ w : Vec Z8, w.1.val%2=1 → Phi (w.1,-w.2.1,-w.2.2)=Phi w ∧ Phi (-w.1,w.2.1,-w.2.2)=Phi w ∧
    Phi' (w.1,-w.2.1,-w.2.2)=Phi' w ∧ Phi' (-w.1,w.2.1,-w.2.2)=Phi' w ∧ Phi' (w.1,w.2.1,-w.2.2)= -Phi' w := by
  decide +kernel
lemma base_table : ∀ x : Z8, x.val%2=1 → ∀ k l : ZMod 2, Phi (x,4*(k.val:Z8),4*(l.val:Z8))^2=1 := by decide
lemma periodic (q u : H Z8) (y k l : Z8) : ∃ t : Z8,
    rotate (shift4 q u) (2*y+1,4*k,4*l)=
      ((rotate q (2*y+1,4*k,4*l)).1+4*t,(rotate q (2*y+1,4*k,4*l)).2.1+4*t,(rotate q (2*y+1,4*k,4*l)).2.2+4*t) := by
  obtain ⟨a,b,c,d⟩ := q
  obtain ⟨A,B,C,D⟩ := u
  refine ⟨(prod (prod (A,B,C,D) (0,1,0,0)) (bar (a,b,c,d))).2.2.2,?_⟩
  change rotate (a+4*A,b+4*B,c+4*C,d+4*D) (2*y+1,4*k,4*l)=_
  simp only [rotate,prod,bar,Prod.mk.injEq]
  have e8 : (8:Z8)=0 := by decide
  have e16 : (16:Z8)=0 := by decide
  have e32 : (32:Z8)=0 := by decide
  have e64 : (64:Z8)=0 := by decide
  have e128 : (128:Z8)=0 := by decide
  refine ⟨?_,?_,?_⟩ <;> rw [←sub_eq_zero] <;> ring_nf <;> simp [e8,e16,e32,e64,e128]
lemma odd8 {x : ℤ} (hx : Odd x) : (x:Z8).val%2=1 := by
  have h := ZMod.val_intCast (n:=8) x
  have e := Int.odd_iff.mp hx
  omega
theorem class_of_rotation {v : Triple} (hx : Odd v.1) (hy : 4∣v.2.1) (hz : 4∣v.2.2) {q : H ℤ} (hq : Odd (nr q))
    (hw : Odd (rotate q v).1) :
    Phi (redVec (rotate q v))=phi (cl (modFour q))*Phi (redVec v) ∧
    Phi' (redVec (rotate q v))=phi' (cl (modFour q))*(Phi (redVec v)*chi (v.1:Z8)) := by
  obtain ⟨x,y,z⟩ := v
  change Odd x at hx; change (4:ℤ)∣y at hy; change (4:ℤ)∣z at hz
  obtain ⟨j,rfl⟩ := hx; obtain ⟨k,rfl⟩ := hy; obtain ⟨l,rfl⟩ := hz
  dsimp only
  have hc : ((2*j+1:ℤ):Z8)=2*(j:Z8)+1 := by push_cast; rfl
  have hv : redVec (2*j+1,4*k,4*l)=(2*(j:Z8)+1,4*(k:Z8),4*(l:Z8)) := by simp [redVec]
  obtain ⟨u,hu⟩ := redH_shift q
  obtain ⟨t,ht⟩ := periodic (lift4 (modFour q)) u (j:Z8) (k:Z8) (l:Z8)
  have hT := class_table (modFour q) (odd_units q hq) (2*(j:Z8)+1) (hc ▸ odd8 ⟨j,rfl⟩) (k:ZMod 2) (l:ZMod 2)
  dsimp only at hT
  rw [←red4 k,←red4 l] at hT
  obtain ⟨W,hW⟩ : ∃ W, W=rotate (lift4 (modFour q)) (2*(j:Z8)+1,4*(k:Z8),4*(l:Z8)) := ⟨_,rfl⟩
  rw [←hW] at ht hT
  have hS := shift_table W t
  dsimp only at hS
  have E : redVec (rotate q (2*j+1,4*k,4*l))=(W.1+4*t,W.2.1+4*t,W.2.2+4*t) := by rw [red_rot,hu,hv,ht]
  have h8 : (redVec (rotate q (2*j+1,4*k,4*l))).1.val%2=1 := odd8 hw
  rw [E] at h8 ⊢
  obtain ⟨h₁,h₂⟩ := hT (hS.1 ▸ h8)
  rw [hS.2.1,hS.2.2,hv]
  exact ⟨h₁,hc ▸ h₂⟩
lemma Phi_eq (w : Triple) : Phi (redVec w)=
    if w.2.1%4=0 ∧ w.2.2%4=0 then (if (w.2.1+w.2.2)%8=0 then 1 else -1) else 0 := by
  obtain ⟨x,y,z⟩ := w
  have hy := ZMod.val_intCast (n:=8) y
  have hz := ZMod.val_intCast (n:=8) z
  have h₁ : (y:Z8).val%4=0 ↔ y%4=0 := by omega
  have h₂ : (z:Z8).val%4=0 ↔ z%4=0 := by omega
  have h₃ : (y:Z8)+(z:Z8)=0 ↔ (y+z)%8=0 := by
    rw [←Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat]; omega
  simp only [Phi,redVec,h₁,h₂,h₃]
lemma Phi'_eq (w : Triple) : Phi' (redVec w)=
    if w.2.1%4=2 ∧ w.2.2%4=2 then (if ((w.2.1-w.2.2)%8=0 ↔ w.1%4=3) then 1 else -1) else 0 := by
  obtain ⟨x,y,z⟩ := w
  have hx := ZMod.val_intCast (n:=8) x
  have hy := ZMod.val_intCast (n:=8) y
  have hz := ZMod.val_intCast (n:=8) z
  have h₀ : (x:Z8).val%4=3 ↔ x%4=3 := by omega
  have h₁ : (y:Z8).val%4=2 ↔ y%4=2 := by omega
  have h₂ : (z:Z8).val%4=2 ↔ z%4=2 := by omega
  have h₃ : (y:Z8)=(z:Z8) ↔ (y-z)%8=0 := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Nat.cast_ofNat]; omega
  simp only [Phi',redVec,h₀,h₁,h₂,h₃]
theorem class_of_point {v w : Triple} (hx : Odd v.1) (hy : 4∣v.2.1) (hz : 4∣v.2.2) {q : H ℤ} (hq : Odd (nr q))
    (hw : Odd w.1) (h : rotate q v=nr q • w) :
    Phi (redVec w)=phi (cl (modFour q))*Phi (redVec v) ∧
    chi ((nr q:ℤ):Z8)*Phi' (redVec w)=phi' (cl (modFour q))*(Phi (redVec v)*chi (v.1:Z8)) := by
  have ho : Odd (rotate q v).1 := by rw [h]; exact hq.mul hw
  have hh : redVec (nr q • w)=(((nr q:ℤ):Z8)*(w.1:Z8),((nr q:ℤ):Z8)*(w.2.1:Z8),((nr q:ℤ):Z8)*(w.2.2:Z8)) := by
    simp [redVec]
  have hs := scale_table ((nr q:ℤ):Z8) (odd8 hq) (redVec w) (odd8 hw)
  have hc := class_of_rotation hx hy hz hq ho
  rw [h,hh] at hc
  exact ⟨hs.2.1 ▸ hc.1,hs.2.2 ▸ hc.2⟩
def r4 (v : Triple) : Vec Z4 := (v.1,v.2.1,v.2.2)
lemma r4_rot (q : H ℤ) (v : Triple) : r4 (rotate q v)=rotate (modFour q) (r4 v) := by
  obtain ⟨a,b,c,d⟩ := q
  obtain ⟨x,y,z⟩ := v
  simp [r4,modFour,rotate]
set_option maxRecDepth 100000 in
lemma norm_table : ∀ q∈units, ∀ v : Vec Z4, v.1.val%2=1 → (v.2.1=0 ∧ v.2.2=0 ∨ v.2.1=2 ∧ v.2.2=2) →
    (rotate q v).1.val%2=1 → (((rotate q v).2.1=0 ↔ v.2.1=0) ↔ nr q=1) := by decide +kernel
theorem norm_class {v w : Triple} (hv : Odd v.1) (hv' : v.2.1%4=0 ∧ v.2.2%4=0 ∨ v.2.1%4=2 ∧ v.2.2%4=2)
    (hw : Odd w.1) {q : H ℤ} (hq : Odd (nr q)) (h : rotate q v=nr q • w) :
    ((4:ℤ)∣w.2.1 ↔ (4:ℤ)∣v.2.1) ↔ nr q%4=1 := by
  have val (a : ℤ) := ZMod.val_intCast (n:=4) a
  have z0 (a : ℤ) : (a:Z4)=0 ↔ a%4=0 := by rw [←(ZMod.val_injective 4).eq_iff]; change _=0 ↔ _; have := val a; omega
  have z1 (a : ℤ) : (a:Z4)=1 ↔ a%4=1 := by rw [←(ZMod.val_injective 4).eq_iff]; change _=1 ↔ _; have := val a; omega
  have z2 (a : ℤ) : (a:Z4)=2 ↔ a%4=2 := by rw [←(ZMod.val_injective 4).eq_iff]; change _=2 ↔ _; have := val a; omega
  have od {a : ℤ} (ha : Odd a) : (a:Z4).val%2=1 := by have := val a; have := Int.odd_iff.mp ha; omega
  have tab : ∀ t y : Z4, t.val%2=1 → ((t*y=0 ↔ y=0) ∧ (y.val%2=1 → (t*y).val%2=1)) := by decide
  have hn : nr (modFour q)=((nr q:ℤ):Z4) := by obtain ⟨a,b,c,d⟩ := q; simp [nr,modFour]
  have hh : r4 (nr q • w)=(((nr q:ℤ):Z4)*(w.1:Z4),((nr q:ℤ):Z4)*(w.2.1:Z4),((nr q:ℤ):Z4)*(w.2.2:Z4)) := by
    simp [r4]
  have hr := r4_rot q v
  rw [h,hh] at hr
  have T := norm_table (modFour q) (odd_units q hq) (r4 v) (od hv)
    (by simpa only [r4,z0,z2] using hv')
  rw [←hr,hn,z1] at T
  have T' := T ((tab _ _ (od hq)).2 (od hw))
  rw [(tab _ (w.2.1:Z4) (od hq)).1,z0] at T'
  have e : (r4 v).2.1=0 ↔ v.2.1%4=0 := z0 _
  rw [e] at T'
  rw [←T']
  constructor <;> intro H <;> constructor <;> intro G <;> have := H.1 <;> have := H.2 <;> omega
end TunnellDyadicOne
end
