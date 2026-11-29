# G05: the intertwiner of odd norm between two oriented vectors, and composition of intertwiner ideals
from common import *
out=["import OMADev.Geo3.G04\n"]
t=rd('018_TunnellIdealGroupoid.lean')
head='''/- TunnellToricTwoLocal -/
section
namespace TunnellToricLocal
open TunnellHurwitz TunnellShell Quaternion
def rat (a : Quaternion ℤ) : Q := ⟨a.re,a.imI,a.imJ,a.imK⟩
lemma rat_mul (a b : Quaternion ℤ) : rat (a*b)=rat a*rat b := by
  apply QuaternionAlgebra.ext
  all_goals
    first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] | rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]
    dsimp only [rat]
    simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,Int.cast_sub,Int.cast_mul,Int.cast_add]
lemma rat_norm (a : Quaternion ℤ) : Quaternion.normSq (rat a)=((Quaternion.normSq a:ℤ):ℚ) := by
  rw [Quaternion.normSq_def',Quaternion.normSq_def']; simp [rat]
lemma rat_mem (a : Quaternion ℤ) : rat a∈order := integer_coords _ _ _ _
lemma mem_rat {q : Q} (hq : q∈order) : ∃ a : Quaternion ℤ, rat a=q := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := hq
  exact ⟨⟨a,b,c,d⟩,rfl⟩
/-- Three odd numbers with product 1 modulo 4: an even number of them is 3 modulo 4. -/
lemma orientation_residues (a b c : ℤ) (ha : a%2=1) (hb : b%2=1) (hc : c%2=1) (h : (a*b*c)%4=1) :
    a%4+b%4+c%4=3 ∨ a%4+b%4+c%4=7 := by
  have e : (a*b*c)%4=((a%4)*(b%4)%4*(c%4))%4 := by rw [Int.mul_emod,Int.mul_emod a b]
  have ha' : a%4=1 ∨ a%4=3 := by omega
  have hb' : b%4=1 ∨ b%4=3 := by omega
  have hc' : c%4=1 ∨ c%4=3 := by omega
  rw [e] at h
  rcases ha' with x|x <;> rcases hb' with y|y <;> rcases hc' with z|z <;> rw [x,y,z] at h ⊢ <;> omega
/-- Two sphere vectors of the same orientation have an intertwiner of odd norm in the Lipschitz order:
half the sum of the two pure quaternions. -/
theorem odd_intertwiner {n : ℕ} (hn : n%8=3) (v w : Triple) (hv : v∈shell n) (hw : w∈shell n) :
    ∃ q∈intertwiner v w, ∃ N : ℕ, Quaternion.normSq q=N ∧ Odd N := by
  obtain ⟨v₁,v₂,v₃⟩ := odd_coordinates hn (shell_norm hv)
  obtain ⟨w₁,w₂,w₃⟩ := odd_coordinates hn (shell_norm hw)
  have ov := orientation_residues _ _ _ v₁ v₂ v₃ (mem_shell.mp hv).2
  have ow := orientation_residues _ _ _ w₁ w₂ w₃ (mem_shell.mp hw).2
  let a := (v.1+w.1)/2
  let b := (v.2.1+w.2.1)/2
  let c := (v.2.2+w.2.2)/2
  have ea : 2*a=v.1+w.1 := by dsimp only [a]; omega
  have eb : 2*b=v.2.1+w.2.1 := by dsimp only [b]; omega
  have ec : 2*c=v.2.2+w.2.2 := by dsimp only [c]; omega
  have hodd : (a+b+c)%2=1 := by omega
  let q : Q := ⟨0,a,b,c⟩
  have hq : q∈order := integer_coords 0 a b c
  have h2q : (2:ℚ) • q=TunnellHurwitz.pure w+TunnellHurwitz.pure v := by
    have ea' : (2:ℚ)*a=v.1+w.1 := by exact_mod_cast ea
    have eb' : (2:ℚ)*b=v.2.1+w.2.1 := by exact_mod_cast eb
    have ec' : (2:ℚ)*c=v.2.2+w.2.2 := by exact_mod_cast ec
    apply QuaternionAlgebra.ext <;>
      simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
        Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,smul_eq_mul] <;>
      dsimp only [q,TunnellHurwitz.pure] <;> push_cast <;> linarith
  have hint : TunnellHurwitz.pure w*q=q*TunnellHurwitz.pure v := by
    apply smul_right_injective Q (by norm_num : (2:ℚ)≠0)
    change (2:ℚ) • (TunnellHurwitz.pure w*q)=(2:ℚ) • (q*TunnellHurwitz.pure v)
    rw [←Algebra.mul_smul_comm,←smul_mul_assoc,h2q,mul_add,add_mul,pure_square hw,pure_square hv,add_comm]
  refine ⟨q,⟨hq,hint⟩,(a^2+b^2+c^2).toNat,?_,?_⟩
  · rw [Quaternion.normSq_def']
    have h0 : 0≤a^2+b^2+c^2 := by positivity
    have e : ((a^2+b^2+c^2).toNat:ℤ)=a^2+b^2+c^2 := Int.toNat_of_nonneg h0
    have e' := congrArg (fun t:ℤ => (t:ℚ)) e
    push_cast at e'
    dsimp only [q]
    linarith
  · have h0 : 0≤a^2+b^2+c^2 := by positivity
    have par (x : ℤ) : x^2%2=x%2 := by
      rcases Int.emod_two_eq_zero_or_one x with h|h <;> rw [pow_two,Int.mul_emod,h] <;> norm_num
    have hp : (a^2+b^2+c^2)%2=1 := by have := par a; have := par b; have := par c; omega
    rw [Nat.odd_iff]; omega
'''
i=t.index("lemma local_prime"); j=t.index("end TunnellToricLocal")
rest=t[i:j]
rest=rest.replace("n%4=2","n%8=3")
old=body(rest,"lemma star_order","lemma pure_star")
new='''lemma star_order {q : Q} (hq : q∈order) : star q∈order := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := hq
  refine ⟨(a,-b,-c,-d),?_⟩
  apply QuaternionAlgebra.ext
  all_goals simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;> simp [lip]
'''
rest=rest.replace(old,new)
out.append(head+rest+"end TunnellToricLocal\nend\n")
write('G05.lean',out)
