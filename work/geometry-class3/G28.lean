import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R1_H2_R1
import OMADev.Geo3.G27

open TunnellGlobalCount in
theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro N hs h8 _
  obtain ⟨n,D,hG,hQ,hW⟩ := final N hs h8
  exact ⟨n,D,hG,hQ,hW⟩
#print axioms OMA.solution
