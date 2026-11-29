# G16: filtered glue lattices and gluings of ideals
from common import *
out=["import OMADev.Geo3.G15\n"]
t=rd('061_TunnellFilteredGlue.lean')
t=sub1(t,"open TunnellIdealHNF TunnellPairComponents TunnellCMGluing TunnellRamifiedSwitch TunnellSwitchComponents\nnoncomputable section\ndef binary",
         "open TunnellIdealHNF TunnellPairComponents TunnellCMGluing TunnellRamifiedSwitch TunnellSwitchComponents TunnellReferenceGenus\nnoncomputable section\ndef binary")
t=sub1(t,"def binary (v : Triple) : Lattice := J v v ⊔ line 2*J v (-v)","/-- The intertwiners of v together with twice the anti-part. -/\ndef binary (v : Triple) : Lattice := J v v ⊔ line 2*Ja v v")
old=body(t,"lemma eight_mem","lemma contains_scalar")
t=t.replace(old,'''lemma eight_mem {n a : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n)
    (ha : 0<a) (had : a∣n) {x : Q} (hx : x∈glue hv a) : (8:Q)*x∈filt n v (glue hv a) := by
  obtain ⟨l,hl,r,hr,e⟩ := integral_projectors hv (stable hn h2 hv).le hx
  have hc := fixed_components hn h2 hv ha had
  rw [hc.1] at hl; rw [hc.2] at hr
  have el : 4*l∈J v v := by simpa only [zsmul_eq_mul,Int.cast_ofNat] using (J v v).smul_mem (4:ℤ) hl
  have er : 2*(2*r)∈line 2*Ja v v := Submodule.mem_span_singleton_mul.mpr ⟨2*r,two_anti hr,rfl⟩
  have e' : (n:Q)*(8*x)=4*l+2*(2*r) := by
    calc _=4*(((2*n:ℕ):Q)*x) := by push_cast; noncomm_ring
         _=_ := by rw [e,mul_add]; noncomm_ring
  rw [mem_filt]; constructor
  · simpa only [zsmul_eq_mul,Int.cast_ofNat] using (glue hv a).smul_mem (8:ℤ) hx
  · rw [e']; exact Submodule.add_mem_sup el er
''')
t=d2n(t)
for a,b in [("filt d v","filt n v"),("(d : ℕ)","(n : ℕ)"),("(d:Q)","(n:Q)"),("(hk : k∣d)","(hk : k∣n)")]: t=t.replace(a,b)
t=sub1(t,"  apply TunnellRamifiedSwitch.injective hs hn hd hv","  apply TunnellRamifiedSwitch.injective hn hd hv")
t=sub1(t,"(recover hn h2 hv ha0 hb0 (ha.trans (dvd_mul_left ..)) ((hO ha).mul (hO hb)) e.le)","(recover hn h2 hv ha0 hb0 ha ((hO ha).mul (hO hb)) e.le)")
t=sub1(t,"(recover hn h2 hv hb0 ha0 (hb.trans (dvd_mul_left ..)) ((hO hb).mul (hO ha)) e.ge)","(recover hn h2 hv hb0 ha0 hb ((hO hb).mul (hO ha)) e.ge)")
out.append(t)
t=rd('062_TunnellIdealGluings.lean')
t=sub1(t,"open TunnellIdealHNF TunnellPairComponents TunnellCMGluing TunnellRamifiedSwitch TunnellSwitchComponents TunnellFilteredGlue\n","open TunnellIdealHNF TunnellPairComponents TunnellCMGluing TunnellRamifiedSwitch TunnellSwitchComponents TunnellFilteredGlue TunnellReferenceGenus\n")
old=body(t,"lemma binary_stable","lemma filt_stable")
t=t.replace(old,'''lemma binary_stable {n : ℕ} (hn : Squarefree n) (h2 : n%8=3) {v : Triple} (hv : v∈shell n) :
    bimod v (binary v) := by
  have hr : bimod v (J v v) := by unfold bimod; rw [J_comp hn h2 hv hv,J_comp hn h2 hv hv]
  have hs : bimod v (Ja v v) := bimod_iff.mpr (Ja_stable hn h2 hv)
  exact bimod_sup hr (bimod_scalar hs 2 (fun q => by noncomm_ring))
''')
t=inv2(d2n(t))
for a,b in [("filt d v","filt n v"),("(d : ℕ)","(n : ℕ)"),("(d:Q)","(n:Q)"),("d≠0","n≠0"),("Nat.cast_comm d q","Nat.cast_comm n q")]: t=t.replace(a,b)
t=sub1(t,"  apply TunnellFilteredGlue.injective hs hn hd h2 hv","  apply TunnellFilteredGlue.injective hn hd h2 hv")
out.append(t)
write('G16.lean',out)
