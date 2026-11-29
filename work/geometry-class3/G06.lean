import OMADev.Geo3.G05

/- TunnellToricOrbits -/
section
namespace TunnellToric
open TunnellShell TunnellHurwitz TunnellToricLocal Finset Quaternion
/-- The double sign changes: the conjugations by the units of the Lipschitz order. -/
def signs (s : Fin 4) (v : Triple) : Triple :=
  ![v, (v.1,-v.2.1,-v.2.2),(-v.1,v.2.1,-v.2.2),(-v.1,-v.2.1,v.2.2)] s
def act (q : Q) (v : Triple) : Q := q*pure v*star q
lemma act_rat (u : Quaternion ℤ) (v : Triple) : act (rat u) v=pure (TunnellQuaternion.rotate u v) := by
  obtain ⟨x,y,z⟩ := v
  have e : TunnellQuaternion.rotate u (x,y,z)=_ := TunnellQuaternion.rotate_apply u.re u.imI u.imJ u.imK x y z
  rw [e]
  apply QuaternionAlgebra.ext
  all_goals
    simp only [act,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
      Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
    dsimp [TunnellHurwitz.pure,rat]
    push_cast
    ring
lemma unit_cases (u : Quaternion ℤ) (h : Quaternion.normSq u=1) :
    (u.re=1 ∧ u.imI=0 ∧ u.imJ=0 ∧ u.imK=0) ∨ (u.re= -1 ∧ u.imI=0 ∧ u.imJ=0 ∧ u.imK=0) ∨
    (u.re=0 ∧ u.imI=1 ∧ u.imJ=0 ∧ u.imK=0) ∨ (u.re=0 ∧ u.imI= -1 ∧ u.imJ=0 ∧ u.imK=0) ∨
    (u.re=0 ∧ u.imI=0 ∧ u.imJ=1 ∧ u.imK=0) ∨ (u.re=0 ∧ u.imI=0 ∧ u.imJ= -1 ∧ u.imK=0) ∨
    (u.re=0 ∧ u.imI=0 ∧ u.imJ=0 ∧ u.imK=1) ∨ (u.re=0 ∧ u.imI=0 ∧ u.imJ=0 ∧ u.imK= -1) := by
  rw [Quaternion.normSq_def'] at h
  have bd (x : ℤ) (hx : x^2≤1) : x= -1 ∨ x=0 ∨ x=1 := by
    have h₁ : -1≤x := by nlinarith
    have h₂ : x≤1 := by nlinarith
    omega
  have ha := bd u.re (by nlinarith [sq_nonneg u.imI,sq_nonneg u.imJ,sq_nonneg u.imK])
  have hb := bd u.imI (by nlinarith [sq_nonneg u.re,sq_nonneg u.imJ,sq_nonneg u.imK])
  have hc := bd u.imJ (by nlinarith [sq_nonneg u.re,sq_nonneg u.imI,sq_nonneg u.imK])
  have hd := bd u.imK (by nlinarith [sq_nonneg u.re,sq_nonneg u.imI,sq_nonneg u.imJ])
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> rcases hc with hc|hc|hc <;>
    rcases hd with hd|hd|hd <;> rw [ha,hb,hc,hd] at h <;>
    first | (exfalso; norm_num at h; done) | simp [ha,hb,hc,hd]
lemma conjugate_iff (v w : Triple) :
    (∃ q∈order, Quaternion.normSq q=1 ∧ act q v=pure w) ↔ ∃ s, signs s v=w := by
  constructor
  · rintro ⟨q,hq,hn,hact⟩
    obtain ⟨u,rfl⟩ := mem_rat hq
    rw [rat_norm] at hn
    have hu : Quaternion.normSq u=1 := by exact_mod_cast hn
    rw [act_rat] at hact
    have e := pure_injective hact
    obtain ⟨x,y,z⟩ := v
    have e2 : TunnellQuaternion.rotate u (x,y,z)=_ := TunnellQuaternion.rotate_apply u.re u.imI u.imJ u.imK x y z
    rw [e2] at e
    rcases unit_cases u hu with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩ <;>
      rw [a,b,c,d] at e
    · exact ⟨0,by rw [←e]; simp [signs]⟩
    · exact ⟨0,by rw [←e]; simp [signs]⟩
    · exact ⟨1,by rw [←e]; simp [signs]⟩
    · exact ⟨1,by rw [←e]; simp [signs]⟩
    · exact ⟨2,by rw [←e]; simp [signs]⟩
    · exact ⟨2,by rw [←e]; simp [signs]⟩
    · exact ⟨3,by rw [←e]; simp [signs]⟩
    · exact ⟨3,by rw [←e]; simp [signs]⟩
  · rintro ⟨s,rfl⟩
    obtain ⟨x,y,z⟩ := v
    have key (u : Quaternion ℤ) : act (rat u) (x,y,z)=pure (_:Triple) :=
      (act_rat u (x,y,z)).trans (congrArg pure (TunnellQuaternion.rotate_apply u.re u.imI u.imJ u.imK x y z))
    have nrm (u : Quaternion ℤ) : Quaternion.normSq (rat u)=((u.re^2+u.imI^2+u.imJ^2+u.imK^2:ℤ):ℚ) := by
      rw [rat_norm,Quaternion.normSq_def']
    fin_cases s
    · exact ⟨rat 1,rat_mem _,by rw [nrm]; simp,by rw [key]; simp [signs]⟩
    · exact ⟨rat (TunnellQuaternion.pure (1,0,0)),rat_mem _,by rw [nrm]; simp [TunnellQuaternion.pure],
        by rw [key]; simp [signs,TunnellQuaternion.pure]⟩
    · exact ⟨rat (TunnellQuaternion.pure (0,1,0)),rat_mem _,by rw [nrm]; simp [TunnellQuaternion.pure],
        by rw [key]; simp [signs,TunnellQuaternion.pure]⟩
    · exact ⟨rat (TunnellQuaternion.pure (0,0,1)),rat_mem _,by rw [nrm]; simp [TunnellQuaternion.pure],
        by rw [key]; simp [signs,TunnellQuaternion.pure]⟩
end TunnellToric
end

/- TunnellToricPeriod -/
section
namespace TunnellToric
open TunnellShell TunnellHurwitz Finset
open scoped Classical
/-- One vector in each orbit of the double sign changes on the oriented sphere. -/
def isRep (v : Triple) : Prop := 0<v.2.1 ∧ 0<v.2.2
noncomputable def representatives (n : ℕ) : Finset Triple := (shell n).filter isRep
lemma signs_shell (s : Fin 4) {n : ℕ} {v : Triple} (hv : v∈shell n) : signs s v∈shell n := by
  rw [mem_shell] at hv ⊢
  obtain ⟨a,b,c⟩ := v
  obtain ⟨h₁,h₂⟩ := hv
  change a^2+b^2+c^2=(n:ℤ) at h₁
  dsimp only at h₂
  fin_cases s
  · exact ⟨h₁,h₂⟩
  · refine ⟨by change a^2+(-b)^2+(-c)^2=(n:ℤ); rw [neg_sq,neg_sq]; exact h₁,?_⟩
    change (a*(-b)*(-c))%4=1; rw [show a*(-b)*(-c)=a*b*c by ring]; exact h₂
  · refine ⟨by change (-a)^2+b^2+(-c)^2=(n:ℤ); rw [neg_sq,neg_sq]; exact h₁,?_⟩
    change ((-a)*b*(-c))%4=1; rw [show (-a)*b*(-c)=a*b*c by ring]; exact h₂
  · refine ⟨by change (-a)^2+(-b)^2+c^2=(n:ℤ); rw [neg_sq,neg_sq]; exact h₁,?_⟩
    change ((-a)*(-b)*c)%4=1; rw [show (-a)*(-b)*c=a*b*c by ring]; exact h₂
lemma exists_rep {n : ℕ} (hn : n%8=3) {v : Triple} (hv : v∈shell n) : ∃ s, isRep (signs s v) := by
  obtain ⟨_,o₂,o₃⟩ := odd_coordinates hn (shell_norm hv)
  obtain ⟨a,b,c⟩ := v
  dsimp only at o₂ o₃
  by_cases hB : 0<b <;> by_cases hC : 0<c
  · exact ⟨0,by simp [isRep,signs,hB,hC]⟩
  · exact ⟨2,by simp [isRep,signs,hB]; omega⟩
  · exact ⟨3,by simp [isRep,signs,hC]; omega⟩
  · exact ⟨1,by simp [isRep,signs]; omega⟩
lemma represents_once {v : Triple} (hv : isRep v) (s : Fin 4) : isRep (signs s v) ↔ s=0 := by
  rcases v with ⟨a,b,c⟩
  obtain ⟨hp,hq⟩ := hv
  dsimp only at hp hq
  fin_cases s <;> simp [isRep,signs,hp,hq] <;> omega
lemma rep_unique {n : ℕ} {v w : Triple} (hv : v∈representatives n) (hw : w∈representatives n)
    (he : ∃ q∈order, Quaternion.normSq q=1 ∧ act q v=pure w) : v=w := by
  obtain ⟨s,h⟩ := (conjugate_iff v w).mp he
  have hm : isRep (signs s v) := h ▸ (mem_filter.mp hw).2
  have hs := (represents_once (mem_filter.mp hv).2 s).mp hm
  subst hs
  exact h
lemma rep_exists {n : ℕ} (hn : n%8=3) {v : Triple} (hv : v∈shell n) :
    ∃ w∈representatives n, ∃ q∈order, Quaternion.normSq q=1 ∧ act q v=pure w := by
  obtain ⟨s,he⟩ := exists_rep hn hv
  exact ⟨signs s v,mem_filter.mpr ⟨signs_shell s hv,he⟩,(conjugate_iff v _).mpr ⟨s,rfl⟩⟩
end TunnellToric
end
