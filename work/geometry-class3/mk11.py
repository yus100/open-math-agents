# G11: the class group of invertible ideals, stable classes, genus characters
from common import *
out=["import OMADev.Geo3.G10\n"]
out.append(inv2(rd('043_TunnellProperClassGroup.lean')))
t=rd('044_TunnellAmbiguousClass.lean')
old=body(t,"lemma nonzero_principal","include hn h2 in")
t=t.replace(old,"")
old=body(t,"theorem stable_hnf","end\nend TunnellAmbiguousClass")
t=inv2(t.replace(old,"@@STABLE@@"))
t=t.replace("@@STABLE@@",'''/-- A conjugation-stable invertible ideal is a multiple of a ramified one: for n ≡ 3 mod 8 the Hermite
form with a = 2b is never primitive. -/
theorem stable_hnf {n : ℕ} (h2 : n%8=3) (s : Data n) (hI : IsInv (ideal s)) (h : conjugate (ideal s)=ideal s) :
    s.b=0 ∧ s.a∣n := by
  have H := conj_mem _ (lift_basis s)
  rw [h] at H
  obtain ⟨k,hk⟩ := ((mem_ideal s _).mp H).2
  change (s.c:ℤ)*s.b-s.b*(-(s.c:ℤ))=s.c*s.a*k at hk
  have hc : (s.c:ℤ)≠0 := by exact_mod_cast s.pos_c.ne'
  have e : (2:ℤ)*s.b=s.a*k := mul_left_cancel₀ hc (by linear_combination hk)
  have hpos : (0:ℤ)<s.a := by exact_mod_cast s.pos_a
  have hlt : (s.b:ℤ)<s.a := by exact_mod_cast s.lt_b
  have hk0 : 0≤k := nonneg_of_mul_nonneg_right (by rw [←e]; positivity) hpos
  have hk2 : k<2 := by by_contra! hh; nlinarith [mul_le_mul_of_nonneg_left hh hpos.le]
  obtain ⟨C,hC⟩ := s.divides
  have hb : s.b=0 := by
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · simp at e; exact e
    · simp only [mul_one] at e
      exfalso
      apply (isInv_iff_prim (by omega) s hC).mp hI 2 Nat.prime_two
      refine ⟨⟨s.b,by push_cast; linarith⟩,dvd_mul_right _ _,?_⟩
      have chk : ∀ b C : ZMod 8, b^2+3=2*b*C → C.val%2=0 := by decide
      have hc' := congrArg (fun x:ℤ => (x:ZMod 8)) hC
      rw [←e] at hc'
      push_cast at hc'
      rw [show (n:ZMod 8)=3 from by exact_mod_cast (ZMod.natCast_eq_natCast_iff' n 3 8).mpr (by omega)] at hc'
      have hv := chk _ _ hc'
      have hC8 := ZMod.val_intCast (n:=8) C
      exact Int.dvd_of_emod_eq_zero (by omega)
  refine ⟨hb,Int.natCast_dvd_natCast.mp ⟨C,?_⟩⟩
  simpa [hb] using hC
''')
out.append(t)
out.append(inv2(rd('045_TunnellGenusCharacter.lean')))
write('G11.lean',out)
