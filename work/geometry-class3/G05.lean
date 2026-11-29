import OMADev.Geo3.G04

/- TunnellToricTwoLocal -/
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
lemma local_prime (p n : ℕ) (hp : p.Prime) (hn : Squarefree n) (h2 : n%8=3)
    (v w : Triple) (hv : v∈shell n) (hw : w∈shell n) :
    ∃ q∈intertwiner v w, ∃ N : ℤ, Quaternion.normSq q=(N:ℚ) ∧ ¬(p:ℤ)∣N := by
  by_cases hp2 : p=2
  · subst p
    obtain ⟨q,hq,N,hN,ho⟩ := odd_intertwiner h2 v w hv hw
    exact ⟨q,hq,N,by simpa using hN,by exact_mod_cast (Nat.not_even_iff_odd.mpr ho : ¬Even N) ∘ (fun h : (2:ℕ)∣N => even_iff_two_dvd.mpr h)⟩
  · letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨q,he,hd⟩ := coprime_intertwiner hp2 hn v w hv hw
    refine ⟨rat q,⟨integer_coords _ _ _ _,?_⟩,_,rat_norm _,hd⟩
    have h := congrArg rat he
    simp only [rat_mul] at h
    exact h
def norms (v w : Triple) : Set ℤ := {N | ∃ q∈intertwiner v w, Quaternion.normSq q=(N:ℚ)}
lemma norm_ideal_top {n : ℕ} (hn : Squarefree n) (h2 : n%8=3)
    (v w : Triple) (hv : v∈shell n) (hw : w∈shell n) : Ideal.span (norms v w)=⊤ := by
  let I := Ideal.span (norms v w)
  let g := Submodule.IsPrincipal.generator I
  suffices h : IsUnit g from I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I) h
  by_contra h
  have hg : g.natAbs ≠ 1 := by intro hh; exact h (by simpa [Int.isUnit_iff_natAbs_eq] using hh)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hg
  obtain ⟨q,hq,N,hN,he⟩ := local_prime p n hp hn h2 v w hv hw
  have him : N∈I := Ideal.subset_span (show N∈norms v w from ⟨q,hq,hN⟩)
  exact he ((Int.natCast_dvd.mpr hd).trans ((Submodule.IsPrincipal.mem_iff_generator_dvd I).mp him))
lemma star_order {q : Q} (hq : q∈order) : star q∈order := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := hq
  refine ⟨(a,-b,-c,-d),?_⟩
  apply QuaternionAlgebra.ext
  all_goals simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;> simp [lip]
lemma pure_star (v : Triple) : star (TunnellHurwitz.pure v)= -TunnellHurwitz.pure v := by
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;> simp [TunnellHurwitz.pure]
lemma star_intertwines {v w : Triple} {q : Q} (hq : q∈intertwiner v w) : star q∈intertwiner w v := by
  have he := congrArg star hq.2
  simp only [star_mul,pure_star,mul_neg,neg_mul,neg_inj] at he
  exact ⟨star_order hq.1,he.symm⟩
def idealProd (A B : AddSubgroup Q) : Submodule ℤ Q := Submodule.span ℤ {x | ∃ a∈A, ∃ b∈B, x=a*b}
lemma idealProd_mem {A B : AddSubgroup Q} {a b : Q} (ha : a∈A) (hb : b∈B) :
    a*b∈idealProd A B := Submodule.subset_span ⟨a,ha,b,hb,rfl⟩
lemma idealProd_one {n : ℕ} (hn : Squarefree n) (h2 : n%8=3)
    (v w : Triple) (hv : v∈shell n) (hw : w∈shell n) : (1:Q)∈idealProd (intertwiner w v) (intertwiner v w) := by
  let f : ℤ →ₗ[ℤ] Q := (Int.castRingHom Q).toAddMonoidHom.toIntLinearMap
  let I := idealProd (intertwiner w v) (intertwiner v w)
  have hle : Ideal.span (norms v w) ≤ I.comap f := by
    apply Submodule.span_le.mpr
    rintro N ⟨q,hq,hn⟩
    change (N:Q)∈I
    have he : star q*q=(N:Q) := by rw [star_mul_self,hn]; rfl
    rw [←he]
    exact idealProd_mem (star_intertwines hq) hq
  have h := hle (show (1:ℤ) ∈ Ideal.span (norms v w) by rw [norm_ideal_top hn h2 v w hv hw]; exact Submodule.mem_top)
  change ((1:ℤ):Q)∈I at h
  simpa using h
lemma compose_ideals {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) (u v w : Triple)
    (hu : u∈shell n) (hv : v∈shell n) :
    idealProd (intertwiner v w) (intertwiner u v)=(intertwiner u w).toIntSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact intertwiner_comp ha hb
  · intro x hx
    let f : Q →ₗ[ℤ] Q := (AddMonoidHom.mulLeft x).toIntLinearMap
    let I := idealProd (intertwiner v w) (intertwiner u v)
    have hle : idealProd (intertwiner v u) (intertwiner u v) ≤ I.comap f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,b,hb,rfl⟩
      change x*(a*b)∈I
      rw [←mul_assoc]
      exact idealProd_mem (intertwiner_comp hx ha) hb
    have he := hle (idealProd_one hn h2 u v hu hv)
    change x*1∈I at he
    simpa using he
end TunnellToricLocal
end
