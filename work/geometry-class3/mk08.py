# G08: ideals of ℤ[√−n] embedded along an oriented vector; invertible ideals <-> invertible lattices
from common import *
t=rd('024_TunnellEmbeddedIdeals.lean').replace("n%4=2","n%8=3")
t=sub1(t,"integral_centralizer hn h2 hv hq he.symm","integral_centralizer hn hv hq he.symm")
t=sub1(t,"integral_centralizer hn h2 hv (A.property.1 hq)","integral_centralizer hn hv (A.property.1 hq)")
old=body(t,"lemma image_isIdeal","def preimage")
new='''lemma image_isIdeal {n : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n) (I : Ideal (R n)) (hI : IsInv I) :
    isIdeal v (image hv I) := by
  let N : Q := normI I
  have hpos := normI_positive (show 0<n by omega) I hI.1
  have hN : N≠0 := by intro h; have H := congrArg QuaternionAlgebra.re h; change ((normI I:ℕ):ℚ)=0 at H; exact hpos.ne' (by exact_mod_cast H)
  have his : ∀ x : Q, x*N=N*x := fun x => (Nat.cast_comm (normI I) x).symm
  have hN' : N⁻¹∈C v := mem_C.mpr (show Commute ((TunnellHurwitz.pure) v) N from his _).inv_right₀
  let K := image hv (conjugate I)*line N⁻¹
  have hline : line N⁻¹ ≤ C v := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hN')
  have hK : K≤C v := (mul_le_mul' (center_image hv _) hline).trans (mul_C v)
  refine ⟨fun q hq => by obtain ⟨x,_,rfl⟩ := (mem_image _).mp hq; exact embed_integral _ _ _ _,center_image hv _,?_,K,hK,?_⟩
  · rw [←image_order hn h2 hv,←image_mul,Ideal.mul_top]
  · change image hv I*(image hv (conjugate I)*line N⁻¹)=_
    rw [←mul_assoc,←image_mul,hI.2,principal,image_principal hn h2 hv,map_natCast]
    change line N * J v v * line N⁻¹ = _
    rw [mul_assoc,ideals_comm hn hv (show J v v ≤ C v from fun _ h => mem_C.mpr h.2) hline,
      ←mul_assoc,line_mul,mul_inv_cancel₀ hN,line_one,one_mul]
'''
t=t.replace(old,new)
old=body(t,"noncomputable def integralEquiv","end TunnellEmbeddedIdeals")
new='''/-- The ideal behind an invertible lattice is invertible. -/
lemma preimage_inv {n : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n) (A : IntegralIdeal v) :
    IsInv (preimage hv A) := by
  have hne := preimage_ne_bot hn h2 hv A
  obtain ⟨t,ht,htI⟩ := int_pos_mem (show 0<n by omega) _ hne
  obtain ⟨_,hAC,hAR,B,hB,hAB⟩ := A.property
  have hco : J v v ≤ C v := fun _ h => mem_C.mpr h.2
  let B' := B*J v v
  have hB' : B'≤C v := (mul_le_mul' hB hco).trans (mul_C v)
  have hAB' : A.val*B'=J v v := by
    change A.val*(B*J v v)=_; rw [←mul_assoc,hAB,J_comp hn h2 hv hv]
  let T : Lattice := line (t:Q)*B'
  have hT : T≤J v v := by
    have hmem : (t:Q)∈A.val := by
      have := htI; change embed n v hv (t:R n)∈A.val at this; rwa [map_natCast] at this
    calc T ≤ A.val*B' := mul_le_mul_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)) _
         _ = J v v := hAB'
  have hTJ : T*J v v=T := by change line (t:Q)*(B*J v v)*J v v=_; rw [mul_assoc,mul_assoc,J_comp hn h2 hv hv]
  let K : Ideal (R n) :=
    { carrier := {x | embed n v hv x∈T}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy; change embed n v hv (x+y)∈T; rw [map_add]; exact T.add_mem hx hy
      smul_mem' := by
        intro x y hy
        have hx : embed n v hv x∈J v v := ⟨embed_integral _ _ _ _,by rw [←embed_root n v hv,←map_mul,←map_mul,mul_comm]⟩
        change embed n v hv (x*y)∈T
        rw [mul_comm,map_mul,←hTJ]
        exact Submodule.mul_mem_mul hy hx }
  have hK : image hv K=T := by
    ext q; constructor
    · rintro ⟨a,ha,rfl⟩; exact ha
    · intro hq
      have hq' := hT hq
      rw [←image_order hn h2 hv] at hq'
      obtain ⟨z,_,rfl⟩ := (mem_image _).mp hq'
      exact (mem_image _).mpr ⟨z,hq,rfl⟩
  have ht0 : (t:R n)≠0 := by
    intro e; have := congrArg Zsqrtd.re e; simp at this; omega
  apply isInv_of_mul_principal hn h2 ht0 (J:=K)
  apply image_injective hn hv
  rw [image_mul,image_preimage hn h2 hv,hK,principal,image_principal hn h2 hv,map_natCast]
  change A.val*(line (t:Q)*B')=_
  have hl : line (t:Q)≤C v := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_C.mpr (Nat.cast_comm t _).symm))
  rw [←mul_assoc,ideals_comm hn hv hAC hl,mul_assoc,hAB']
noncomputable def integralEquiv {n : ℕ} {v : Triple} (hn : Squarefree n) (h2 : n%8=3) (hv : v∈shell n) :
    {I : Ideal (R n) // IsInv I} ≃ IntegralIdeal v where
  toFun I := ⟨image hv I.val,image_isIdeal hn h2 hv I.val I.property⟩
  invFun A := ⟨preimage hv A,preimage_inv hn h2 hv A⟩
  left_inv I := Subtype.ext (image_injective hn hv (image_preimage hn h2 hv _))
  right_inv A := Subtype.ext (image_preimage hn h2 hv A)
'''
t=t.replace(old,new)
write("G08.lean",["import OMADev.Geo3.G07\nimport OMADev.Geo3.W3\n",t])
