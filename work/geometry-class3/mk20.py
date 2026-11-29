# G20: the coefficient of a glue lattice as a count of quaternions; divisors of n against the 2-torsion
from common import *
out=["import OMADev.Geo3.G19\n"]
t=rd('086_TunnellGeometricCoefficient.lean')
t=sub1(t,"open TunnellGlueNorms TunnellIntegralPacket TunnellGeometricPacket TunnellTwoProjection TunnellDyadicGluing\nopen TunnellBrandt TunnellHurwitzFour TunnellRamifiedTwoOrder TunnellToric\n",
         "open TunnellGlueNorms TunnellIntegralPacket TunnellGeometricPacket TunnellTwoProjection TunnellReferenceGenus\nopen TunnellToric\n")
old=body(t,"lemma geom_card","variable {M : Type*} [AddCommGroup M]")
t=t.replace(old,'''/-- The number of Lipschitz quaternions of norm m satisfying the gluing condition from s to t. -/
def geom (d m : ℕ) (t s : Triple) : ℕ := Nat.card (HShell d m s t)
''')
t=sub1(t,"theorem coeff {d m : ℕ} (hm : Odd m) (hn","theorem coeff {d m : ℕ} (hn")
t=sub1(t,"{u : Q} (hu : u∈J (-v) v) (hu0 : u≠0)\n    (ec : image hv C₀=line u*J v (-v)) (r : ↥d.divisors) :",HU_NEW+" (r : ↥d.divisors) :")
t=t.replace("mul_ne_bot (by omega : 0<2*d) hA (ram_ne_bot (2*d) r.val)","isInv_mul hn h2 hA (ram_inv hn h2 r.property)")
t=t.replace("mul_ne_bot (by omega : 0<2*d) hB (ram_ne_bot (2*d) r.val)","isInv_mul hn h2 hB (ram_inv hn h2 r.property)")
t=sub1(t,"frames hv hn h2 hA hB (Nat.pos_of_dvd_of_pos hr (by omega)) (hr.trans (dvd_mul_left ..))","frames hv hn h2 hA hB (Nat.pos_of_dvd_of_pos hr (by omega)) hr")
t=sub1(t,"injective hv hn (by omega) (by simpa [pure_neg] using hu.2) hu0","injective hv hn (by omega) hu hu0")
t=sub1(t,"(eval_norm hv hn h2 hA hB hC hu hu0 ec) (range_eq hv hn h2 (by simpa [pure_neg] using hu.2) hu0 ec B A)","(eval_norm hv hn h2 hA hB hC hu hu0 nC ec) (range_eq hv hn h2 hu hu0 ec B A)")
t=sub1(t,"  exact (Nat.card_congr E).trans (geom_card hm _ _)","  exact Nat.card_congr E")
out.append(inv2(dn(t)))
t=rd('087_TunnellRamifiedFrameFiber.lean')
head=body(t,"/- TunnellRamifiedFrameFiber -/","variable {d : ℕ} (hs : Squarefree d)")
classes=inv2(dn(body(t,"theorem classes","end\nend TunnellRamifiedFrameFiber")))
head=sub1(head,"TunnellSwitchComponents TunnellComponentFibers TunnellBinaryPairModel","TunnellSwitchComponents TunnellBinaryPairModel")
out.append(head+'''variable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
/-- The class of a ramified ideal, as an element of order at most two. -/
def ramK (a : ↥n.divisors) : letI := group hn h2 hv
    (powMonoidHom (α:=ProperIdealClass v) 2).ker := by
  letI := group hn h2 hv
  refine ⟨cls hn h2 hv (ram_inv hn h2 a.property),?_⟩
  have h := ram_square hn h2 a.property
  change (cls hn h2 hv (ram_inv hn h2 a.property))^2=1
  rw [pow_two]
  change mul hn h2 hv _ _=one hn h2 hv
  have hne : (a.val:R n)≠0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors a.property).ne'
  rw [cls_mul]; exact (cls_congr hn h2 hv h).trans (cls_principal hn h2 hv hne (isInv_principal hn h2 hne))
open scoped Classical in
/-- Every class of order at most two is the class of exactly two ramified ideals. -/
theorem ram_fibers : letI := group hn h2 hv
    letI := TunnellFullClassTheta.classFintype hn h2 hv
    ∀ k : (powMonoidHom (α:=ProperIdealClass v) 2).ker,
      (Finset.univ.filter (fun a : ↥n.divisors => ramK hn h2 hv a=k)).card=2 := by
  classical
  letI := group hn h2 hv
  letI := TunnellFullClassTheta.classFintype hn h2 hv
  let K := (powMonoidHom (α:=ProperIdealClass v) 2).ker
  let c (k : K) := (Finset.univ.filter (fun a : ↥n.divisors => ramK hn h2 hv a=k)).card
  have hge (k : K) : 2≤c k := by
    obtain ⟨kc,hk⟩ := k
    have hk' : kc*kc=1 := by simpa only [powMonoidHom_apply,pow_two] using MonoidHom.mem_ker.mp hk
    obtain ⟨a,ha,e⟩ := ram_classes_cover hn h2 hv kc (eq_inv_of_mul_eq_one_left hk').symm
    have hd := Nat.dvd_of_mem_divisors ha
    have hb : n/a∈n.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,hn.ne_zero⟩
    have hprod : n=a*(n/a) := (Nat.mul_div_cancel' hd).symm
    have hne : (⟨a,ha⟩ : ↥n.divisors)≠⟨n/a,hb⟩ := by
      intro h
      have h' : a=n/a := congrArg Subtype.val h
      rw [←h'] at hprod
      exact TunnellPrincipalGenus.not_self_complement hn h2 hprod
    have e₁ : ramK hn h2 hv ⟨a,ha⟩=⟨kc,hk⟩ := Subtype.ext e.symm
    have e₂ : ramK hn h2 hv ⟨n/a,hb⟩=⟨kc,hk⟩ := Subtype.ext ((ram_complement hn h2 hv ha hb hprod).symm.trans e.symm)
    calc 2=({⟨a,ha⟩,⟨n/a,hb⟩} : Finset ↥n.divisors).card := (Finset.card_pair hne).symm
         _≤_ := Finset.card_le_card (by
           intro x hx
           rcases Finset.mem_insert.mp hx with rfl|hx
           · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e₁⟩
           · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e₂⟩)
  have htot : ∑ k : K, c k=∑ _k : K, 2 := by
    have h1 : ∑ k : K, c k=Fintype.card ↥n.divisors := by
      rw [←Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise (f:=ramK hn h2 hv) (fun _ _ => Finset.mem_univ _)).symm
    rw [h1,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_coe,TunnellPrincipalGenus.divisor_card hn,
      ←(TunnellPrincipalGenus.principal_genus hn h2 hv).2,Nat.card_eq_fintype_card,mul_comm]
  intro k
  exact ((Finset.sum_eq_sum_iff_of_le (fun k _ => hge k)).mp htot.symm k (Finset.mem_univ _)).symm
open scoped Classical in
/-- Summing over the divisors of n counts every class of order at most two twice. -/
theorem ram_sum {β : Type*} [AddCommMonoid β] : letI := group hn h2 hv
    letI := TunnellFullClassTheta.classFintype hn h2 hv
    ∀ g : (powMonoidHom (α:=ProperIdealClass v) 2).ker → β,
      ∑ a : ↥n.divisors, g (ramK hn h2 hv a)=2 • ∑ k, g k := by
  classical
  letI := group hn h2 hv
  letI := TunnellFullClassTheta.classFintype hn h2 hv
  intro g
  rw [←Finset.sum_fiberwise (s:=Finset.univ) (g:=ramK hn h2 hv) (f:=fun a => g (ramK hn h2 hv a)),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_congr rfl (fun a ha => congrArg g (Finset.mem_filter.mp ha).2),Finset.sum_const,ram_fibers hn h2 hv k]
'''+classes+"end\nend TunnellRamifiedFrameFiber\nend\n")
write('G20.lean',out)
