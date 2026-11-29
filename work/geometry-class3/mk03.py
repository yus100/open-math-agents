# G03: oriented shell, embeddings into the Lipschitz order, optimality, intertwiners
import re
E='even/'
def rd(n): return open(E+n).read()
def body(txt,a,b):
    i=txt.index(a); j=txt.index(b,i); return txt[i:j]
out=["import OMADev.Geo3.G02\n"]
# --- shell
out.append('''/- TunnellShell -/
section
namespace TunnellShell
open Finset
abbrev Triple := ℤ × ℤ × ℤ
def normSq (v : Triple) : ℤ := v.1^2+v.2.1^2+v.2.2^2
/-- The oriented sphere: vectors of square length N whose coordinates have product 1 modulo 4. -/
noncomputable def shell (N : ℕ) : Finset Triple :=
  let I := Finset.Icc (-(N:ℤ)-1) (N+1:ℤ)
  (I ×ˢ (I ×ˢ I)).filter (fun v => normSq v=N ∧ (v.1*v.2.1*v.2.2)%4=1)
lemma mem_shell {N : ℕ} {v : Triple} : v ∈ shell N ↔ normSq v=N ∧ (v.1*v.2.1*v.2.2)%4=1 := by
  obtain ⟨x,y,z⟩ := v
  simp only [shell,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have h' := h.1
  change x^2+y^2+z^2=(N:ℤ) at h'
  have hbound (a:ℤ) (ha:a^2≤N) : -(N:ℤ)-1 ≤ a ∧ a ≤ N+1 :=
    ⟨by nlinarith [sq_nonneg (a+1)],by nlinarith [sq_nonneg (a-1)]⟩
  exact ⟨hbound x (by nlinarith [sq_nonneg y,sq_nonneg z]), hbound y (by nlinarith [sq_nonneg x,sq_nonneg z]),
    hbound z (by nlinarith [sq_nonneg x,sq_nonneg y])⟩
lemma shell_norm {N : ℕ} {v : Triple} (hv : v∈shell N) : v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) := (mem_shell.mp hv).1
lemma square_mod_eight (x : ℤ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  have h : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> (rw [pow_two,Int.mul_emod,h]; norm_num)
lemma odd_of_square (x : ℤ) (h : x^2%8=1) : x%2=1 := by
  by_contra hh
  obtain ⟨k,rfl⟩ : ∃ k, x=2*k := ⟨x/2,by omega⟩
  have e : (2*k)^2=4*k^2 := by ring
  omega
/-- On the sphere of a number congruent to 3 modulo 8 every coordinate is odd. -/
lemma odd_coordinates {N : ℕ} (hN : N%8=3) {v : Triple} (hv : v.1^2+v.2.1^2+v.2.2^2=(N:ℤ)) :
    v.1%2=1 ∧ v.2.1%2=1 ∧ v.2.2%2=1 := by
  have hN' : ((N:ℤ))%8=3 := by omega
  rcases square_mod_eight v.1 with a|a|a <;> rcases square_mod_eight v.2.1 with b|b|b <;>
    rcases square_mod_eight v.2.2 with c|c|c <;> first
    | exact ⟨odd_of_square _ a,odd_of_square _ b,odd_of_square _ c⟩
    | (exfalso; omega)
end TunnellShell
end
''')
# --- embeddings
t=rd('006_TunnellHurwitzEmbeddings.lean')
old_tz=body(t,"lemma trace_zero_integral","lemma pure_norm")
new_tz='''lemma trace_zero_integral {q : Q} (hq : q∈order) (hr : q.re=0) : ∃ v, q=pure v := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := hq
  change (a:ℚ)=0 at hr
  refine ⟨(b,c,d),?_⟩
  apply QuaternionAlgebra.ext <;> dsimp [lip,pure]
  exact hr
'''
assert old_tz in t; t=t.replace(old_tz,new_tz)
old=body(t,"  map_mul' x y := by","lemma embed_root")
new=old.replace("    have hn := mem_shell.mp hv\n    change _^2+_^2+_^2=(d:ℤ) at hn\n","    have hn := shell_norm hv\n")
assert new!=old; t=t.replace(old,new)
out.append(t)
# --- optimal
t=rd('007_TunnellHurwitzOptimal.lean')
t=t.replace("open Quaternion TunnellShell TunnellHurwitzFour","open Quaternion TunnellShell")
old=body(t,"  have hn := mem_shell.mp hv\n  change x^2+y^2+z^2=(n:ℤ) at hn","  have hdiv")
t=t.replace(old,"  have hn : x^2+y^2+z^2=(n:ℤ) := shell_norm hv\n")
old=body(t,"  have h := mem_shell.mp hv\n  change v.1^2+v.2.1^2+v.2.2^2=(n:ℤ) at h","  have hh : (v.1:ℚ)^2")
t=t.replace(old,"  have h := shell_norm hv\n")
old=body(t,"lemma doubled_coords","lemma centralizer")
new='''lemma int_coords {q : Q} (hq : q∈order) :
    ∃ A B C D : ℤ, (A:ℚ)=q.re ∧ (B:ℚ)=q.imI ∧ (C:ℚ)=q.imJ ∧ (D:ℚ)=q.imK := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := hq
  exact ⟨a,b,c,d,rfl,rfl,rfl,rfl⟩
/-- The embedding of ℤ[√−n] given by a primitive vector is optimal in the Lipschitz order. -/
lemma optimal {n : ℕ} (hs : Squarefree n) {v : Triple} (hv : v∈shell n) (a b : ℚ) :
    evalRat v a b∈order ↔ (∃ x : ℤ, a=x) ∧ (∃ y : ℤ, b=y) := by
  constructor
  · intro h
    obtain ⟨i,j,k,hi⟩ := primitive hs hv
    obtain ⟨A,B,C,D,hA,hB,hC,hD⟩ := int_coords h
    dsimp only [evalRat] at hA hB hC hD
    have hi' : (v.1:ℚ)*i+(v.2.1:ℚ)*j+(v.2.2:ℚ)*k=1 := by exact_mod_cast hi
    refine ⟨⟨A,hA.symm⟩,⟨i*B+j*C+k*D,?_⟩⟩
    push_cast
    linear_combination -(i:ℚ)*hB-(j:ℚ)*hC-(k:ℚ)*hD-b*hi'
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    exact embed_integral n v hv ⟨a,b⟩
'''
t=t.replace(old,new)
t=t.replace("lemma integral_centralizer {n : ℕ} (hs : Squarefree n) (h2 : n%4=2) {v : Triple}","lemma integral_centralizer {n : ℕ} (hs : Squarefree n) {v : Triple}")
t=t.replace("(optimal hs h2 hv q.re b).mp hl","(optimal hs hv q.re b).mp hl")
out.append(t)
out.append(rd('008_TunnellToricIntertwiners.lean'))
open('/agent/repos/open-math-agents/.oma/formal-conjectures/OMADev/Geo3/G03.lean','w').write('\n'.join(out))
