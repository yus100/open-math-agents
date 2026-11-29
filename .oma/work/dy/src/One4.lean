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
lemma scale_table : ∀ t : Z8, t.val%2=1 → ∀ w : Vec Z8, let w' : Vec Z8 := (t*w.1,t*w.2.1,t*w.2.2)
    w'.1.val%2=w.1.val%2 ∧ Phi w'=Phi w ∧ Phi' w'=chi t*Phi' w := by decide +kernel
set_option maxRecDepth 100000 in
lemma symm_table : ∀ w : Vec Z8, Phi (w.1,-w.2.1,-w.2.2)=Phi w ∧ Phi (-w.1,w.2.1,-w.2.2)=Phi w ∧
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
  refine ⟨?_,?_,?_⟩ <;> rw [←sub_eq_zero] <;> ring_nf <;> reduce_mod_char
end TunnellDyadicOne
end
