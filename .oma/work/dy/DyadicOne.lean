import Mathlib

/- Verbatim declarations of the merged even proof used below (line numbers of
   proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean). Not part of the module. -/
section
namespace TunnellHurwitzFour
open Finset
abbrev H (R : Type*) := R × R × R × R
def prod {R : Type*} [CommRing R] (x y : H R) : H R :=
  let (a,b,c,d) := x
  let (u,v,w,t) := y
  (a*u-b*v-c*w-d*t-b*w+c*v-b*t-d*w,
   a*v+b*u-b*w+c*v+d*v+c*t-d*w,
   a*w+c*u-b*w+c*v-b*t+d*v+c*t,
   a*t+d*u+2*b*w-2*c*v+b*t-d*v-c*t+d*w+d*t)
def nr {R : Type*} [CommRing R] (x : H R) : R :=
  let (a,b,c,d) := x
  a^2+b^2+c^2+d^2+(a+b+c)*d
abbrev Z4 := ZMod 4
abbrev H4 := H Z4
def units : Finset H4 := univ.filter (fun x => (nr x).val%2=1)
def lipschitz : Finset H4 :=
  {(1,0,0,0),(-1,0,0,0),(0,1,0,0),(0,-1,0,0),(0,0,1,0),(0,0,-1,0),(-1,-1,-1,2),(1,1,1,-2)}
def globalUnits : Finset H4 :=
  let S : Finset Z4 := {0,-1}
  let T : Finset Z4 := {0,1}
  lipschitz ∪ (S ×ˢ (S ×ˢ (S ×ˢ {1}))) ∪ (T ×ˢ (T ×ˢ (T ×ˢ {-1})))
def e : H4 := (1,0,0,0)
lemma global_units_card : globalUnits.card=24 := by decide
def modFour (x : H ℤ) : H4 := (x.1,x.2.1,x.2.2.1,x.2.2.2)
lemma modFour_mul (x y : H ℤ) : modFour (prod x y)=prod (modFour x) (modFour y) := by
  obtain ⟨a,b,c,d⟩ := x
  obtain ⟨q,r,s,t⟩ := y
  simp [modFour,prod]
end TunnellHurwitzFour
namespace TunnellShell
abbrev Triple := ℤ × ℤ × ℤ
end TunnellShell
namespace TunnellToricSign
open TunnellHurwitzFour TunnellShell
abbrev Z8 := ZMod 8
abbrev Vec (R : Type*) := R × R × R
def rotate {R : Type*} [CommRing R] (q : H R) (v : Vec R) : Vec R :=
  let (a,b,c,d) := q
  let (x,y,z) := v
  let l := (a+b+c)*d+d^2
  ((a^2+b^2-c^2+(a+b-c)*d)*x+(2*b*c+(b+c-a)*d)*y+(2*a*c+l)*z,
   (2*b*c+l)*x+(a^2-b^2+c^2+(a-b+c)*d)*y+(-2*a*b+(c-a-b)*d)*z,
   (-2*a*c+(b-a-c)*d)*x+(2*a*b+l)*y+(a^2-b^2-c^2+(a-b-c)*d)*z)
def lift4 (q : H4) : H Z8 := (q.1.val,q.2.1.val,q.2.2.1.val,q.2.2.2.val)
def shift4 (q u : H Z8) : H Z8 := (q.1+4*u.1,q.2.1+4*u.2.1,q.2.2.1+4*u.2.2.1,q.2.2.2+4*u.2.2.2)
def redVec (v : Triple) : Vec Z8 := (v.1,v.2.1,v.2.2)
def redH (q : H ℤ) : H Z8 := (q.1,q.2.1,q.2.2.1,q.2.2.2)
lemma red_rot (q : H ℤ) (v : Triple) : redVec (rotate q v)=rotate (redH q) (redVec v) := by
  obtain ⟨a,b,c,d⟩ := q
  obtain ⟨x,y,z⟩ := v
  simp [redVec, redH, rotate]
lemma redH_shift (q : H ℤ) : ∃ u, redH q=shift4 (lift4 (modFour q)) u := by
  have e (a : ℤ) : (a:Z8)=((a:Z4).val:Z8)+4*((a/4:ℤ):Z8) := by
    have hh := ZMod.val_intCast (n:=4) a
    have he : a=(((a:Z4).val:ℕ):ℤ)+4*(a/4) := by omega
    exact_mod_cast congrArg (fun z:ℤ => (z:Z8)) he
  exact ⟨(↑(q.1/4:ℤ),↑(q.2.1/4:ℤ),↑(q.2.2.1/4:ℤ),↑(q.2.2.2/4:ℤ)),
    Prod.ext (e _) (Prod.ext (e _) (Prod.ext (e _) (e _)))⟩
lemma red4 (k : ℤ) : 4*(k:Z8)=4*((k:ZMod 2).val:Z8) := by
  have hh := ZMod.val_intCast (n:=2) k
  have he : 4*k=4*(((k:ZMod 2).val:ℕ):ℤ)+8*(k/2) := by omega
  have ht := congrArg (fun z:ℤ => (z:Z8)) he
  push_cast at ht
  simpa [show (8:Z8)=0 by decide] using ht
lemma odd_units (q : H ℤ) (hn : Odd (nr q)) : modFour q ∈ units := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have h : (nr (modFour q))=((nr q:ℤ):Z4) := by obtain ⟨a,b,c,d⟩ := q; simp [nr,modFour]
  rw [h]
  have hh := ZMod.val_intCast (n:=4) (nr q)
  have he := Int.odd_iff.mp hn
  omega
end TunnellToricSign
namespace TunnellRamifiedTwoTable
open TunnellHurwitzFour
abbrev Z8 := ZMod 8
def V {R : Type*} [CommRing R] (x y z : R) : H R := (-z,x-z,y-z,2*z)
def four (x : Z8) : Z4 := (x.val:Z4)
end TunnellRamifiedTwoTable
namespace TunnellRamifiedTwoOrder
open TunnellHurwitzFour TunnellRamifiedTwoTable
lemma four_int (a : ℤ) : four (a:TunnellToricSign.Z8)=(a:Z4) := by
  apply ZMod.val_injective 4
  simp [four,ZMod.val_natCast,ZMod.val_intCast]
end TunnellRamifiedTwoOrder
namespace TunnellTwoProjectionTransport
open TunnellHurwitzFour
def bar {R : Type*} [CommRing R] (q : H R) : H R := (q.1+q.2.2.2,-q.2.1,-q.2.2.1,-q.2.2.2)
end TunnellTwoProjectionTransport
namespace TunnellBrandtDoubleCoset
open TunnellHurwitzFour TunnellTwoProjectionTransport
lemma hmul_assoc {R : Type*} [CommRing R] (s t u : H R) : prod (prod s t) u=prod s (prod t u) := by
  rcases s with ⟨a,b,c,d⟩; rcases t with ⟨e,f,g,h⟩; rcases u with ⟨i,j,k,l⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)); all_goals dsimp [prod]; ring
lemma bar_mul {R : Type*} [CommRing R] (s t : H R) : bar (prod s t)=prod (bar t) (bar s) := by
  rcases s with ⟨a,b,c,d⟩; rcases t with ⟨e,f,g,h⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)); all_goals dsimp [bar,prod]; ring
lemma one_mul4 (q : H4) : prod e q=q := by rcases q with ⟨a,b,c,d⟩; simp [e,prod]
lemma mul_one4 (q : H4) : prod q e=q := by rcases q with ⟨a,b,c,d⟩; simp [e,prod]
end TunnellBrandtDoubleCoset
end


/- TunnellDyadicOne: finite tables for the level order at 2, class N ≡ 1 mod 8 (statements S1 to S4) -/
section
namespace TunnellDyadicOne
open TunnellHurwitzFour TunnellShell TunnellToricSign TunnellTwoProjectionTransport TunnellBrandtDoubleCoset Finset
/- S1 -/
def orderUnits : Finset H4 := univ.filter fun x => x.2.2.1=0 ∧ x.2.2.2=0 ∧ (x.1.val+x.2.1.val)%2=1
set_option maxRecDepth 100000 in
lemma order_card : orderUnits.card=8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma order_units : ∀ a∈orderUnits, a∈units := by decide +kernel
set_option maxRecDepth 100000 in
lemma order_nr : ∀ a∈orderUnits, nr a=1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma order_closed : ∀ a∈orderUnits, ∀ b∈orderUnits, prod a b∈orderUnits := by decide +kernel
set_option maxRecDepth 100000 in
lemma order_inverse : ∀ a∈orderUnits, ∃ b∈orderUnits, prod a b=e ∧ prod b a=e := by decide +kernel
set_option maxRecDepth 100000 in
lemma order_bar : ∀ a∈orderUnits, bar a∈orderUnits := by decide +kernel
set_option maxRecDepth 100000 in
lemma order_iff : ∀ t∈units, (t.2.2.1=0 ∧ t.2.2.2=0 ↔ t∈orderUnits) := by decide +kernel
lemma coset_action (u : H4) (hu : u∈orderUnits) (x : H4) :
    (prod (bar u) x∈orderUnits ↔ x∈orderUnits) ∧ (prod x u∈orderUnits ↔ x∈orderUnits) := by
  obtain ⟨v,hv,e,_⟩ := order_inverse u hu
  obtain ⟨w,hw,_,e'⟩ := order_inverse (bar u) (order_bar u hu)
  constructor
  · refine ⟨fun h => ?_,order_closed _ (order_bar u hu) _⟩
    have H := order_closed _ hw _ h
    rwa [←hmul_assoc,e',one_mul4] at H
  · refine ⟨fun h => ?_,fun h => order_closed _ h _ hu⟩
    have H := order_closed _ h _ hv
    rwa [hmul_assoc,e,mul_one4] at H
/- S2 -/
def crit {R : Type*} [CommRing R] (v q : H R) : H R := prod ((1,0,0,0)+v) (q+prod (prod v q) v)
lemma linear_crit {R : Type*} [CommRing R] (s : H R) (a b c d : R) :
    crit s (a,b,c,d)=a • crit s (1,0,0,0)+b • crit s (0,1,0,0)+c • crit s (0,0,1,0)+d • crit s (0,0,0,1) := by
  rcases s with ⟨s,t,u,v⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals dsimp [crit,prod]; ring
set_option maxRecDepth 100000 in
lemma crit_table : ∀ x : Z8, x.val%2=1 → ∀ k l : ZMod 2,
    let A := crit (TunnellRamifiedTwoTable.V x (4*(k.val:Z8)) (4*(l.val:Z8)))
    A (1,0,0,0)=0 ∧ A (0,1,0,0)=0 ∧ ∀ c d : Z8, (c • A (0,0,1,0)+d • A (0,0,0,1)=0 ↔
      TunnellRamifiedTwoTable.four c=0 ∧ TunnellRamifiedTwoTable.four d=0) := by decide +kernel
theorem kernel (q : H Z8) (x : Z8) (hx : x.val%2=1) (k l : ZMod 2) :
    crit (TunnellRamifiedTwoTable.V x (4*(k.val:Z8)) (4*(l.val:Z8))) q=0 ↔
      TunnellRamifiedTwoTable.four q.2.2.1=0 ∧ TunnellRamifiedTwoTable.four q.2.2.2=0 := by
  rcases q with ⟨a,b,c,d⟩
  obtain ⟨h₀,h₁,h₂⟩ := crit_table x hx k l
  rw [linear_crit,h₀,h₁,smul_zero,smul_zero,zero_add,zero_add]
  exact h₂ c d
/- S3 -/
def code : ℕ := 9473421217493707348619427415584657658776136174201174810887438067562336654426219916319581914958601457524558325077439572829294524618756336361169734797885440
def cl (x : H4) : Fin 4 := ⟨code/4^(x.1.val+4*x.2.1.val+16*x.2.2.1.val+64*x.2.2.2.val)%4,Nat.mod_lt _ (by decide)⟩
def rep (i : Fin 4) : H4 := ![(1,0,0,0),(1,0,2,0),(1,0,0,1),(0,0,1,1)] i
lemma rep_cl : ∀ i, rep i∈units ∧ cl (rep i)=i := by decide +kernel
set_option maxRecDepth 100000 in
lemma orbit_rep : ∀ s∈units, ∃ a∈globalUnits, ∃ u∈orderUnits, prod (prod a (rep (cl s))) u=s := by decide +kernel
set_option maxRecDepth 100000 in
lemma orbit_cl : ∀ a∈globalUnits, ∀ u∈orderUnits, ∀ i,
    prod (prod a (rep i)) u∈units ∧ cl (prod (prod a (rep i)) u)=i := by decide +kernel
set_option maxRecDepth 100000 in
lemma cl_norm : ∀ s∈units, (cl s=0 ∨ cl s=1 ↔ nr s=1) := by decide +kernel
set_option maxRecDepth 100000 in
lemma class_card : ∀ i, (units.filter fun s => cl s=i).card=48 := by decide +kernel
set_option maxRecDepth 100000 in
lemma stabilizer : ∀ i j, (globalUnits.filter fun a => prod (prod (bar (rep i)) a) (rep j)∈orderUnits).card=
    if i=j then 4 else 0 := by decide +kernel
end TunnellDyadicOne
end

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
