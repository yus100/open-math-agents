import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R1
import Mathlib

namespace TunnellDyadicThree
open Finset
abbrev T4 (R : Type*) := R × R × R × R
abbrev T3 (R : Type*) := R × R × R
abbrev Z4 := ZMod 4
def E {R : Type*} [CommRing R] (d u : T3 R) (q : T4 R) : T4 R :=
  (-(d.1*q.2.1+d.2.1*q.2.2.1+d.2.2*q.2.2.2),
   q.1*d.1+u.2.1*q.2.2.2-u.2.2*q.2.2.1,
   q.1*d.2.1+u.2.2*q.2.1-u.1*q.2.2.2,
   q.1*d.2.2+u.1*q.2.2.1-u.2.1*q.2.1)
def mulw {R : Type*} [CommRing R] (w : T3 R) (x : T4 R) : T4 R :=
  (-(w.1*x.2.1+w.2.1*x.2.2.1+w.2.2*x.2.2.2),
   w.1*x.1+w.2.1*x.2.2.2-w.2.2*x.2.2.1,
   w.2.1*x.1+w.2.2*x.2.1-w.1*x.2.2.2,
   w.2.2*x.1+w.1*x.2.2.1-w.2.1*x.2.1)
abbrev lam (x : T4 Z4) : Prop :=
  x.1.val%2=0 ∧ x.2.1.val%2=0 ∧ x.2.2.1.val%2=0 ∧ x.2.2.2.val%2=0 ∧ x.1+x.2.1=0
abbrev Cz (d u : T3 Z4) (q : T4 Z4) : Prop := lam (E d u q)
def lamZ (x : T4 ℤ) : Prop := 2∣x.1 ∧ 2∣x.2.1 ∧ 2∣x.2.2.1 ∧ 2∣x.2.2.2 ∧ 4∣x.1+x.2.1
def c3 (v : T3 ℤ) : T3 Z4 := (v.1,v.2.1,v.2.2)
def c4 (x : T4 ℤ) : T4 Z4 := (x.1,x.2.1,x.2.2.1,x.2.2.2)
def tq (q : Quaternion ℤ) : T4 ℤ := (q.re,q.imI,q.imJ,q.imK)
def ofT (x : T4 ℤ) : Quaternion ℤ := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
def ev (v : T3 ℤ) : Quaternion ℤ := ⟨0,v.1,v.2.1,v.2.2⟩
lemma ev_proj (v : T3 ℤ) : (ev v).re=0 ∧ (ev v).imI=v.1 ∧ (ev v).imJ=v.2.1 ∧ (ev v).imK=v.2.2 := ⟨rfl,rfl,rfl,rfl⟩
lemma ofT_proj (x : T4 ℤ) : (ofT x).re=x.1 ∧ (ofT x).imI=x.2.1 ∧ (ofT x).imJ=x.2.2.1 ∧ (ofT x).imK=x.2.2.2 :=
  ⟨rfl,rfl,rfl,rfl⟩
lemma c4_mulw (w : T3 ℤ) (x : T4 ℤ) : c4 (mulw w x)=mulw (c3 w) (c4 x) := by simp [c4,c3,mulw]
lemma c4_E (d u : T3 ℤ) (q : T4 ℤ) : c4 (E d u q)=E (c3 d) (c3 u) (c4 q) := by simp [c4,c3,E]
lemma lamZ_iff (x : T4 ℤ) : lamZ x ↔ lam (c4 x) := by
  obtain ⟨a,b,c,d⟩ := x
  have h (t : ℤ) : (2:ℤ)∣t ↔ (t:Z4).val%2=0 := by have := ZMod.val_intCast (n:=4) t; omega
  have h4 : (4:ℤ)∣a+b ↔ (a:Z4)+(b:Z4)=0 := by
    rw [←Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl
  simp only [lamZ,lam,c4,h,h4]
set_option maxRecDepth 100000 in
lemma mulw_table : ∀ w : T3 Z4, w.1.val%2=1 → w.2.1.val%2=1 → w.2.2.val%2=1 →
    ∀ x : T4 Z4, lam (mulw w x) ↔ lam x := by decide +kernel
lemma key (N : ℤ) (d u : T3 ℤ) (q : Quaternion ℤ)
    (hN : (u.1+d.1)^2+(u.2.1+d.2.1)^2+(u.2.2+d.2.2)^2=N) :
    N•q+ev (u.1+d.1,u.2.1+d.2.1,u.2.2+d.2.2)*q*ev (u.1-d.1,u.2.1-d.2.1,u.2.2-d.2.2)=
      (-2:ℤ)•ofT (mulw (u.1+d.1,u.2.1+d.2.1,u.2.2+d.2.2) (E d u (tq q))) := by
  subst hN
  obtain ⟨d1,d2,d3⟩ := d
  obtain ⟨u1,u2,u3⟩ := u
  apply QuaternionAlgebra.ext
  all_goals simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
    Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,(ev_proj _).1,(ev_proj _).2.1,
    (ev_proj _).2.2.1,(ev_proj _).2.2.2,(ofT_proj _).1,(ofT_proj _).2.1,(ofT_proj _).2.2.1,(ofT_proj _).2.2.2,mulw,E,tq,smul_eq_mul]
  all_goals ring
lemma odd4 {t : ℤ} (h : Odd t) : (t:Z4).val%2=1 := by
  have := ZMod.val_intCast (n:=4) t
  have := Int.odd_iff.mp h
  omega
lemma cond_iff (N : ℤ) (d u : T3 ℤ) (q : Quaternion ℤ)
    (hN : (u.1+d.1)^2+(u.2.1+d.2.1)^2+(u.2.2+d.2.2)^2=N)
    (h1 : Odd (u.1+d.1)) (h2 : Odd (u.2.1+d.2.1)) (h3 : Odd (u.2.2+d.2.2)) :
    (∃ y : Quaternion ℤ, N•q+ev (u.1+d.1,u.2.1+d.2.1,u.2.2+d.2.2)*q*
      ev (u.1-d.1,u.2.1-d.2.1,u.2.2-d.2.2)=(4:ℤ)•y ∧ Even (y.re+y.imI)) ↔ Cz (c3 d) (c3 u) (c4 (tq q)) := by
  rw [key N d u q hN]
  have hl (X : T4 ℤ) : (∃ y : Quaternion ℤ, (-2:ℤ)•ofT X=(4:ℤ)•y ∧ Even (y.re+y.imI)) ↔ lamZ X := by
    obtain ⟨a,b,c,e⟩ := X
    constructor
    · rintro ⟨y,hy,t,ht⟩
      have r := congrArg QuaternionAlgebra.re hy
      have i := congrArg QuaternionAlgebra.imI hy
      have j := congrArg QuaternionAlgebra.imJ hy
      have k := congrArg QuaternionAlgebra.imK hy
      simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,(ofT_proj _).1,(ofT_proj _).2.1,
        (ofT_proj _).2.2.1,(ofT_proj _).2.2.2,smul_eq_mul] at r i j k
      refine ⟨?_,?_,?_,?_,?_⟩ <;> dsimp only <;> omega
    · rintro ⟨⟨a',ha⟩,⟨b',hb⟩,⟨c',hc⟩,⟨e',he⟩,⟨t,ht⟩⟩
      dsimp only at ha hb hc he ht
      refine ⟨ofT (-a',-b',-c',-e'),?_,⟨-t,by change -a'+ -b'= -t+ -t; omega⟩⟩
      apply QuaternionAlgebra.ext
      all_goals simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,(ofT_proj _).1,
        (ofT_proj _).2.1,(ofT_proj _).2.2.1,(ofT_proj _).2.2.2,smul_eq_mul]
      all_goals omega
  rw [hl,lamZ_iff,c4_mulw,c4_E]
  exact mulw_table _ (odd4 h1) (odd4 h2) (odd4 h3) _
def pick {R : Type*} (x : T4 R) (i : Fin 4) : R := ![x.1,x.2.1,x.2.2.1,x.2.2.2] i
def tup {R : Type*} (f : Fin 4 → R) : T4 R := (f 0,f 1,f 2,f 3)
lemma pick_tup {R : Type*} (f : Fin 4 → R) (i : Fin 4) : pick (tup f) i=f i := by fin_cases i <;> rfl
def sg {R : Type*} [Ring R] (b : Bool) (x : R) : R := if b then -x else x
lemma sg_sg {R : Type*} [Ring R] (b : Bool) (x : R) : sg b (sg b x)=x := by cases b <;> simp [sg]
lemma sg_sq {R : Type*} [Ring R] (b : Bool) (x : R) : sg b x^2=x^2 := by cases b <;> simp [sg]
def act {R : Type*} [Ring R] (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) (x : T4 R) : T4 R :=
  tup fun i => sg (s i) (pick x (p i))
def gp (k : Fin 16) : Fin 4 → Fin 4 := ((![![2,3,0,1],![2,3,1,0],![0,1,2,3],![0,1,3,2],![2,3,0,1],![2,3,1,0],![0,1,2,3],![0,1,3,2],![0,1,2,3],![1,0,2,3],![2,3,0,1],![3,2,0,1],![0,1,2,3],![1,0,2,3],![2,3,0,1],![3,2,0,1]] : Fin 16 → Fin 4 → Fin 4)) k
def gi (k : Fin 16) : Fin 4 → Fin 4 := ((![![2,3,0,1],![3,2,0,1],![0,1,2,3],![0,1,3,2],![2,3,0,1],![3,2,0,1],![0,1,2,3],![0,1,3,2],![0,1,2,3],![1,0,2,3],![2,3,0,1],![2,3,1,0],![0,1,2,3],![1,0,2,3],![2,3,0,1],![2,3,1,0]] : Fin 16 → Fin 4 → Fin 4)) k
def gs (k : Fin 16) : Fin 4 → Bool := ((![![true,false,false,false],![false,false,false,false],![false,false,false,false],![true,false,false,false],![false,false,false,false],![true,false,false,false],![true,false,false,false],![false,false,false,false],![false,false,false,false],![false,false,true,false],![false,false,true,false],![false,false,false,false],![false,false,true,false],![false,false,false,false],![false,false,false,false],![false,false,true,false]] : Fin 16 → Fin 4 → Bool)) k
lemma gp_inv : ∀ k i, gi k (gp k i)=i ∧ gp k (gi k i)=i := by decide
def actE (k : Fin 16) : T4 ℤ ≃ T4 ℤ where
  toFun := act (gp k) (gs k)
  invFun x := tup fun i => sg (gs k (gi k i)) (pick x (gi k i))
  left_inv x := by simp only [act,pick_tup,(gp_inv k _).2,sg_sg]; rfl
  right_inv x := by simp only [act,pick_tup,(gp_inv k _).1,sg_sg]; rfl
def nsq (x : T4 ℤ) : ℤ := x.1^2+x.2.1^2+x.2.2.1^2+x.2.2.2^2
lemma nsq_sum (x : T4 ℤ) : nsq x=∑ i, pick x i^2 := by rw [Fin.sum_univ_four]; rfl
lemma nsq_act (k : Fin 16) (x : T4 ℤ) : nsq (act (gp k) (gs k) x)=nsq x := by
  rw [nsq_sum,nsq_sum]
  simp only [act,pick_tup,sg_sq]
  exact Equiv.sum_comp ⟨gp k,gi k,fun i => (gp_inv k i).1,fun i => (gp_inv k i).2⟩ (fun i => pick x i^2)
lemma c4_act (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) (x : T4 ℤ) : c4 (act p s x)=act p s (c4 x) := by
  have h (i : Fin 4) : ((pick x i:ℤ):Z4)=pick (c4 x) i := by fin_cases i <;> rfl
  have hs (b : Bool) (t : ℤ) : ((sg b t:ℤ):Z4)=sg b (t:Z4) := by cases b <;> simp [sg]
  simp only [act,tup,c4,hs,h]
abbrev adm (d u : T3 Z4) : Prop :=
  (u.1-d.1).val%2=1 ∧ (u.2.1-d.2.1).val%2=1 ∧ (u.2.2-d.2.2).val%2=1 ∧
  (u.1-d.1)*(u.2.1-d.2.1)*(u.2.2-d.2.2)=(u.1+d.1)*(u.2.1+d.2.1)*(u.2.2+d.2.2) ∧
  d.1*u.1+d.2.1*u.2.1+d.2.2*u.2.2=0
def sgb (d u : T3 Z4) : Bool := decide (u.2.1*d.2.1-u.2.2*d.2.2=0)
def idx (d u : T3 Z4) : Fin 16 :=
  ⟨((if sgb d u then 8 else 0)+4*(((u.2.1-d.2.1)-(u.2.2-d.2.2)).val/2%2)+2*(d.1.val%2)+d.2.1.val%2)%16,
    Nat.mod_lt _ (by decide)⟩
def rd (s : Bool) : T3 Z4 := if s then (0,0,0) else (1,0,1)
def ru (s : Bool) : T3 Z4 := if s then (1,1,1) else (2,1,2)
abbrev MT (d : T3 Z4) : Prop := ∀ u : T3 Z4, adm d u → ∀ q : T4 Z4,
    (Cz d u q ↔ Cz (rd (sgb d u)) (ru (sgb d u)) (act (gp (idx d u)) (gs (idx d u)) q))
-- The sixteen parts of `main_table`. They are `def`s on purpose: the body of a `lemma` is elaborated as a
-- background task, and then the memory of the kernel checks adds up from one part to the next.
set_option maxRecDepth 100000 in
def mt00 : ∀ c : Z4, MT (0,0,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt01 : ∀ c : Z4, MT (0,1,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt02 : ∀ c : Z4, MT (0,2,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt03 : ∀ c : Z4, MT (0,3,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt10 : ∀ c : Z4, MT (1,0,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt11 : ∀ c : Z4, MT (1,1,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt12 : ∀ c : Z4, MT (1,2,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt13 : ∀ c : Z4, MT (1,3,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt20 : ∀ c : Z4, MT (2,0,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt21 : ∀ c : Z4, MT (2,1,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt22 : ∀ c : Z4, MT (2,2,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt23 : ∀ c : Z4, MT (2,3,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt30 : ∀ c : Z4, MT (3,0,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt31 : ∀ c : Z4, MT (3,1,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt32 : ∀ c : Z4, MT (3,2,c) := by decide +kernel
set_option maxRecDepth 100000 in
def mt33 : ∀ c : Z4, MT (3,3,c) := by decide +kernel
lemma z4_cases (a : Z4) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by revert a; decide
lemma main_table : ∀ d u : T3 Z4, adm d u → ∀ q : T4 Z4,
    (Cz d u q ↔ Cz (rd (sgb d u)) (ru (sgb d u)) (act (gp (idx d u)) (gs (idx d u)) q)) := by
  rintro ⟨a,b,c⟩
  rcases z4_cases a with rfl|rfl|rfl|rfl
  · rcases z4_cases b with rfl|rfl|rfl|rfl
    · exact mt00 c
    · exact mt01 c
    · exact mt02 c
    · exact mt03 c
  · rcases z4_cases b with rfl|rfl|rfl|rfl
    · exact mt10 c
    · exact mt11 c
    · exact mt12 c
    · exact mt13 c
  · rcases z4_cases b with rfl|rfl|rfl|rfl
    · exact mt20 c
    · exact mt21 c
    · exact mt22 c
    · exact mt23 c
  · rcases z4_cases b with rfl|rfl|rfl|rfl
    · exact mt30 c
    · exact mt31 c
    · exact mt32 c
    · exact mt33 c
set_option maxRecDepth 100000 in
lemma neg_table : ∀ (s : Bool) (q : T4 Z4), Cz (rd s) (ru s) (-q) ↔ Cz (rd s) (ru s) q := by decide +kernel
noncomputable def A (s : Bool) (m : ℕ) : ℕ := Nat.card {x : T4 ℤ // nsq x=(m:ℤ) ∧ Cz (rd s) (ru s) (c4 x)}
lemma count_eq (m : ℕ) (d u : T3 Z4) (h : adm d u) :
    Nat.card {x : T4 ℤ // nsq x=(m:ℤ) ∧ Cz d u (c4 x)}=A (sgb d u) m := by
  refine Nat.card_congr ((actE (idx d u)).subtypeEquiv fun x => ?_)
  change _ ↔ nsq (act _ _ x)=_ ∧ Cz _ _ (c4 (act _ _ x))
  rw [nsq_act,c4_act,←main_table d u h]
lemma A_even (s : Bool) {m : ℕ} (hm : Odd m) : Even (A s m) := by
  classical
  unfold A
  by_cases hf : Finite {x : T4 ℤ // nsq x=(m:ℤ) ∧ Cz (rd s) (ru s) (c4 x)}
  · have := Fintype.ofFinite {x : T4 ℤ // nsq x=(m:ℤ) ∧ Cz (rd s) (ru s) (c4 x)}
    rw [Nat.card_eq_fintype_card]
    have hneg (x : T4 ℤ) : nsq (-x)=nsq x ∧ c4 (-x)= -c4 x := by
      obtain ⟨a,b,c,e⟩ := x
      exact ⟨by simp [nsq],by simp [c4]⟩
    have hmem (x : T4 ℤ) (hx : nsq x=(m:ℤ) ∧ Cz (rd s) (ru s) (c4 x)) :
        nsq (-x)=(m:ℤ) ∧ Cz (rd s) (ru s) (c4 (-x)) := by
      rw [(hneg x).1,(hneg x).2,neg_table]; exact hx
    let σ : Equiv.Perm {x : T4 ℤ // nsq x=(m:ℤ) ∧ Cz (rd s) (ru s) (c4 x)} :=
      ⟨fun x => ⟨-x.1,hmem x.1 x.2⟩,fun x => ⟨-x.1,hmem x.1 x.2⟩,
        fun x => Subtype.ext (neg_neg _),fun x => Subtype.ext (neg_neg _)⟩
    have h2 : σ^2=1 := by
      ext1 x
      exact Subtype.ext (neg_neg _)
    have hs : σ.support=Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      rw [Equiv.Perm.mem_support]
      intro he
      have h0 : -x.1=x.1 := congrArg Subtype.val he
      obtain ⟨⟨a,b,c,e⟩,hx,_⟩ := x
      simp only [Prod.neg_mk,Prod.mk.injEq] at h0
      have ha : a=0 := by omega
      have hb : b=0 := by omega
      have hc : c=0 := by omega
      have he' : e=0 := by omega
      subst ha hb hc he'
      obtain ⟨k,hk⟩ := hm
      simp only [nsq] at hx
      omega
    have h := Equiv.Perm.two_dvd_card_support h2
    rw [hs,Finset.card_univ] at h
    exact even_iff_two_dvd.mpr h
  · rw [not_finite_iff_infinite] at hf
    rw [Nat.card_eq_zero_of_infinite]
    exact ⟨0,rfl⟩
lemma sq_cases (t : ℤ) : (Odd t ∧ ∃ k, t^2=8*k+1) ∨ (¬Odd t ∧ ∃ k, t^2=4*k) := by
  obtain ⟨k,rfl|rfl⟩ := Int.even_or_odd' t
  · exact Or.inr ⟨by simp,k^2,by ring⟩
  · refine Or.inl ⟨⟨k,rfl⟩,?_⟩
    obtain ⟨j,rfl|rfl⟩ := Int.even_or_odd' k
    · exact ⟨2*j^2+j,by ring⟩
    · exact ⟨2*j^2+3*j+1,by ring⟩
lemma odd3 {x y z : ℤ} {N : ℕ} (h : x^2+y^2+z^2=(N:ℤ)) (hN : N%8=3) : Odd x ∧ Odd y ∧ Odd z := by
  rcases sq_cases x with ⟨hx,a,ha⟩|⟨hx,a,ha⟩ <;> rcases sq_cases y with ⟨hy,b,hb⟩|⟨hy,b,hb⟩ <;>
    rcases sq_cases z with ⟨hz,c,hc⟩|⟨hz,c,hc⟩ <;> first | exact ⟨hx,hy,hz⟩ | (exfalso; omega)
def tqE : Quaternion ℤ ≃ T4 ℤ := ⟨tq,ofT,fun _ => rfl,fun _ => rfl⟩
theorem main (N m : ℕ) (v w : T3 ℤ) (hN : N%8=3) (hm : Odd m)
    (hv : v.1^2+v.2.1^2+v.2.2^2=(N:ℤ)) (hw : w.1^2+w.2.1^2+w.2.2^2=(N:ℤ))
    (hor : (v.1*v.2.1*v.2.2)%4=(w.1*w.2.1*w.2.2)%4) :
    ∃ b : Bool, Nat.card {q : Quaternion ℤ // Quaternion.normSq q=(m:ℤ) ∧
        ∃ y : Quaternion ℤ, (N:ℤ)•q+ev w*q*ev v=(4:ℤ)•y ∧ Even (y.re+y.imI)}=A b m ∧
      (b=true ↔ ((v.2.1^2-v.2.2^2)%16=0 ↔ (w.2.1^2-w.2.2^2)%16=0)) := by
  obtain ⟨hv1,hv2,hv3⟩ := odd3 hv hN
  obtain ⟨hw1,hw2,hw3⟩ := odd3 hw hN
  obtain ⟨v1,v2,v3⟩ := v
  obtain ⟨w1,w2,w3⟩ := w
  dsimp only at hv hw hor hv1 hv2 hv3 hw1 hw2 hw3 ⊢
  have split (a b : ℤ) (ha : Odd a) (hb : Odd b) : ∃ d u : ℤ, b=u+d ∧ a=u-d := by
    have := Int.odd_iff.mp ha
    have := Int.odd_iff.mp hb
    exact ⟨(b-a)/2,(b+a)/2,by omega,by omega⟩
  obtain ⟨d1,u1,rfl,rfl⟩ := split v1 w1 hv1 hw1
  obtain ⟨d2,u2,rfl,rfl⟩ := split v2 w2 hv2 hw2
  obtain ⟨d3,u3,rfl,rfl⟩ := split v3 w3 hv3 hw3
  have hdu : d1*u1+d2*u2+d3*u3=0 := by
    have h4 : 4*(d1*u1+d2*u2+d3*u3)=0 := by linear_combination hw-hv
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  have hadm : adm (c3 (d1,d2,d3)) (c3 (u1,u2,u3)) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · have := odd4 hv1; simpa [c3] using this
    · have := odd4 hv2; simpa [c3] using this
    · have := odd4 hv3; simpa [c3] using this
    · have := (ZMod.intCast_eq_intCast_iff _ _ 4).mpr hor
      simpa [c3] using this
    · have := congrArg (Int.cast : ℤ → Z4) hdu
      simpa [c3] using this
  refine ⟨sgb (c3 (d1,d2,d3)) (c3 (u1,u2,u3)),?_,?_⟩
  · rw [←count_eq m _ _ hadm]
    refine Nat.card_congr (tqE.subtypeEquiv fun q => and_congr ?_ ?_)
    · rw [Quaternion.normSq_def']; rfl
    · exact cond_iff (N:ℤ) (d1,d2,d3) (u1,u2,u3) q hw hw1 hw2 hw3
  · have hb : sgb (c3 (d1,d2,d3)) (c3 (u1,u2,u3))=true ↔ (4:ℤ)∣u2*d2-u3*d3 := by
      have hz := ZMod.intCast_zmod_eq_zero_iff_dvd (u2*d2-u3*d3) 4
      push_cast at hz
      rw [sgb,decide_eq_true_iff]
      exact hz
    rw [hb]
    obtain ⟨_,a,ha⟩|⟨h,_⟩ := sq_cases (u2-d2)
    swap; · exact absurd hv2 h
    obtain ⟨_,b,hb'⟩|⟨h,_⟩ := sq_cases (u3-d3)
    swap; · exact absurd hv3 h
    obtain ⟨_,c,hc⟩|⟨h,_⟩ := sq_cases (u2+d2)
    swap; · exact absurd hw2 h
    obtain ⟨_,e,he⟩|⟨h,_⟩ := sq_cases (u3+d3)
    swap; · exact absurd hw3 h
    have hX : (u2+d2)^2-(u3+d3)^2-((u2-d2)^2-(u3-d3)^2)=4*(u2*d2-u3*d3) := by ring
    rw [ha,hb',hc,he] at hX ⊢
    generalize u2*d2-u3*d3=X at hX ⊢
    omega
end TunnellDyadicThree

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_CongruentNumber_Tunnell_odd_R3_H4_R1_H2_R1_H2_R1.H1
  intro e s cnt
  refine ⟨fun m => ((TunnellDyadicThree.A true m:ℤ)+TunnellDyadicThree.A false m)/2,
    fun m => ((TunnellDyadicThree.A true m:ℤ)-TunnellDyadicThree.A false m)/2,?_⟩
  intro N m v w hN hm hv hw hor
  obtain ⟨b,hc,hb⟩ := TunnellDyadicThree.main N m v w hN hm hv hw hor
  have hcnt : cnt N m v w=TunnellDyadicThree.A b m := hc
  obtain ⟨t,ht⟩ := TunnellDyadicThree.A_even true hm
  obtain ⟨t',ht'⟩ := TunnellDyadicThree.A_even false hm
  have hs : s v*s w=if b then 1 else -1 := by
    dsimp only [s]
    by_cases h1 : (v.2.1^2-v.2.2^2)%16=0 <;> by_cases h2 : (w.2.1^2-w.2.2^2)%16=0 <;> cases b <;> simp_all
  rw [hcnt,hs]
  cases b
  · simp only [Bool.false_eq_true,if_false,ht,ht']; push_cast; omega
  · simp only [if_true,ht,ht']; push_cast; omega
