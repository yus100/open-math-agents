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

