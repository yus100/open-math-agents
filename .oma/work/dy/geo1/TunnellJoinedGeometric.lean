/- TunnellJoinedGeometric -/
section
namespace TunnellBrandt
open TunnellHurwitzFour Finset
noncomputable def normShell (m : ℕ) : Finset (H ℤ) :=
  let I := Icc (-(2*(m:ℤ))) (2*m)
  (I ×ˢ (I ×ˢ (I ×ˢ I))).filter (fun q => nr q=(m:ℤ))
lemma mem_normShell {m : ℕ} (q : H ℤ) : q∈normShell m ↔ nr q=(m:ℤ) := by
  simp only [normShell,mem_filter,mem_product,mem_Icc]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨a,b,c,d⟩ := q
  change a^2+b^2+c^2+d^2+(a+b+c)*d=(m:ℤ) at h
  have hm : (0:ℤ) ≤ m := Nat.cast_nonneg m
  have hb (x : ℤ) (hx : x^2 ≤ 4*m) : -(2*(m:ℤ)) ≤ x ∧ x ≤ 2*m := by
    constructor <;> by_contra! he
    · nlinarith [mul_nonneg (show (0:ℤ) ≤ -x-(2*m+1) by omega) (show (0:ℤ) ≤ -x+(2*m+1) by omega),mul_nonneg hm hm]
    · nlinarith [mul_nonneg (show (0:ℤ) ≤ x-(2*m+1) by omega) (show (0:ℤ) ≤ x+(2*m+1) by omega),mul_nonneg hm hm]
  have h4 : (2*a+d)^2+(2*b+d)^2+(2*c+d)^2+d^2=4*m := by linear_combination 4*h
  have hd : d^2 ≤ 4*m := by nlinarith [sq_nonneg (2*a+d),sq_nonneg (2*b+d),sq_nonneg (2*c+d)]
  have hx (x : ℤ) (h : (2*x+d)^2+d^2 ≤ 4*m) : x^2 ≤ 4*m := by nlinarith [sq_nonneg (2*x+2*d),sq_nonneg x]
  exact ⟨hb a (hx a (by nlinarith [sq_nonneg (2*b+d),sq_nonneg (2*c+d)])),hb b (hx b (by nlinarith [sq_nonneg (2*a+d),sq_nonneg (2*c+d)])),
    hb c (hx c (by nlinarith [sq_nonneg (2*a+d),sq_nonneg (2*b+d)])),hb d hd⟩
end TunnellBrandt
namespace TunnellBrandtDoubleCoset
open TunnellBrandt TunnellHurwitzFour TunnellTwoProjectionTransport TunnellDyadicOne Finset
noncomputable section
def indicator (s x t : H4) : ℕ := if prod (prod (bar s) x) t∈orderUnits then 1 else 0
def raw (m : ℕ) (s t : H4) := ∑ q∈normShell m,indicator s (modFour q) t
def psi (i : Fin 4) : ℤ := ![1,1,-1,-1] i
lemma red_bar (q : H ℤ) : modFour (bar q)=bar (modFour q) := by simp [modFour,bar]
lemma bar_bar {R : Type*} [CommRing R] (q : H R) : bar (bar q)=q := by rcases q with ⟨a,b,c,d⟩; simp [bar]
lemma bcancel {u : H ℤ} (hu : nr u=1) (x : H ℤ) : prod (bar u) (prod u x)=x ∧ prod (prod x u) (bar u)=x := by
  have h : ∀ u x : H ℤ, prod (bar u) (prod u x)=(nr u*x.1,nr u*x.2.1,nr u*x.2.2.1,nr u*x.2.2.2) ∧
      prod (prod x u) (bar u)=(nr u*x.1,nr u*x.2.1,nr u*x.2.2.1,nr u*x.2.2.2) := by
    rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩
    constructor <;> refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp [prod,bar,nr] <;> ring
  have := h u x
  rw [hu] at this
  simpa using this
lemma global_bar {a : H4} (ha : a∈globalUnits) : bar a∈globalUnits := by
  obtain ⟨A,hA,rfl⟩ := (global_iff a).mp ha
  exact (global_iff _).mpr ⟨bar A,(nr_bar A).trans hA,red_bar A⟩
lemma global_prod {a b : H4} (ha : a∈globalUnits) (hb : b∈globalUnits) : prod a b∈globalUnits := by
  obtain ⟨A,hA,rfl⟩ := (global_iff a).mp ha; obtain ⟨B,hB,rfl⟩ := (global_iff b).mp hb
  exact (global_iff _).mpr ⟨prod A B,by rw [nr_prod,hA,hB,one_mul],modFour_mul _ _⟩
lemma global_two {a b : H4} (ha : a∈globalUnits) (hb : b∈globalUnits) (f : H4→ℕ) :
    (∑ h∈globalUnits, f (prod (prod a h) b))=∑ h∈globalUnits, f h := by
  have ha' := global_bar ha
  have hb' := global_bar hb
  obtain ⟨A,hA,rfl⟩ := (global_iff a).mp ha; obtain ⟨B,hB,rfl⟩ := (global_iff b).mp hb
  have hA' := (nr_bar A).trans hA
  have hB' := (nr_bar B).trans hB
  apply sum_nbij' (fun h => prod (prod (modFour A) h) (modFour B)) (fun h => prod (prod (bar (modFour A)) h) (bar (modFour B)))
  · exact fun _ hh => global_prod (global_prod ha hh) hb
  · exact fun _ hh => global_prod (global_prod ha' hh) hb'
  · intro h hh; obtain ⟨C,_,rfl⟩ := (global_iff _).mp hh
    rw [←red_bar,←red_bar,←modFour_mul,←modFour_mul,←modFour_mul,←modFour_mul,hmul_assoc (bar A),(bcancel hB _).2,(bcancel hA _).1]
  · intro h hh; obtain ⟨C,_,rfl⟩ := (global_iff _).mp hh
    have e1 := (bcancel hB' (prod (bar A) C)).2; rw [bar_bar] at e1
    have e2 := (bcancel hA' C).1; rw [bar_bar] at e2
    rw [←red_bar,←red_bar,←modFour_mul,←modFour_mul,←modFour_mul,←modFour_mul,hmul_assoc A,e1,e2]
  · exact fun _ _ => rfl
lemma sum_unit {m : ℕ} {u : H ℤ} (hu : nr u=1) (f : H4→ℕ) :
    (∑ q∈normShell m,f (prod (modFour u) (modFour q)))=∑ q∈normShell m,f (modFour q) := by
  have h₁ := (nr_bar u).trans hu
  apply sum_nbij' (prod u) (prod (bar u))
  · intro q hq; rw [mem_normShell,nr_prod,hu,one_mul]; exact (mem_normShell q).mp hq
  · intro q hq; rw [mem_normShell,nr_prod,h₁,one_mul]; exact (mem_normShell q).mp hq
  · exact fun q _ => (bcancel hu q).1
  · intro q _; simpa only [bar_bar] using (bcancel h₁ q).1
  · intro q _; rw [modFour_mul]
lemma raw_symm (m : ℕ) (s t : H4) : raw m s t=raw m t s := by
  unfold raw
  apply sum_nbij' bar bar
  · intro q hq; rw [mem_normShell,nr_bar]; exact (mem_normShell q).mp hq
  · intro q hq; rw [mem_normShell,nr_bar]; exact (mem_normShell q).mp hq
  · exact fun q _ => bar_bar q
  · exact fun q _ => bar_bar q
  · intro q _
    unfold indicator
    have e : prod (prod (bar t) (modFour (bar q))) s=bar (prod (prod (bar s) (modFour q)) t) := by
      rw [red_bar]; simp only [bar_mul,bar_bar,hmul_assoc]
    have hb (x : H4) : bar x∈orderUnits ↔ x∈orderUnits :=
      ⟨fun h => by simpa only [bar_bar] using order_bar _ h,order_bar x⟩
    simp only [e,hb]
lemma average' (i k : Fin 4) {a u b v : H4} (ha : a∈globalUnits) (hu : u∈orderUnits) (hb : b∈globalUnits)
    (hv : v∈orderUnits) (x t : H4) (hz : prod x t=prod (prod b (rep k)) v) :
    (∑ h∈globalUnits, indicator (prod (prod a (rep i)) u) (prod h x) t)=if i=k then 4 else 0 := by
  have he (h : H4) : indicator (prod (prod a (rep i)) u) (prod h x) t=
      if prod (prod (bar (rep i)) (prod (prod (bar a) h) b)) (rep k)∈orderUnits then 1 else 0 := by
    unfold indicator
    have hh : prod (prod (bar (prod (prod a (rep i)) u)) (prod h x)) t=
        prod (bar u) (prod (prod (prod (bar (rep i)) (prod (prod (bar a) h) b)) (rep k)) v) := by
      rw [hmul_assoc _ (prod h x) t,hmul_assoc h x t,hz]; simp only [bar_mul,hmul_assoc]
    simp only [hh,(coset_action u hu _).1,(coset_action v hv _).2]
  simp_rw [he]
  rw [global_two (global_bar ha) hb (fun h => if prod (prod (bar (rep i)) h) (rep k)∈orderUnits then 1 else 0),
    ←card_filter,stabilizer]
lemma units_mul {x y : H4} (hx : x∈units) (hy : y∈units) : prod x y∈units := by
  have t : ∀ a b : Z4, a.val%2=1 → b.val%2=1 → (a*b).val%2=1 := by decide
  simp only [units,mem_filter,mem_univ,true_and] at *
  rw [nr_prod]; exact t _ _ hx hy
lemma key {m : ℕ} (hm : Odd m) {s t : H4} (hs : s∈units) (ht : t∈units) :
    6*raw m s t=((normShell m).filter fun q => cl (prod (modFour q) t)=cl s).card := by
  have h : 24*raw m s t=∑ q∈normShell m, ∑ a∈globalUnits, indicator s (prod a (modFour q)) t := by
    rw [sum_comm]
    have e (a : H4) (ha : a∈globalUnits) : (∑ q∈normShell m, indicator s (prod a (modFour q)) t)=raw m s t := by
      obtain ⟨b,hb,rfl⟩ := (global_iff a).mp ha
      exact sum_unit hb (fun x => indicator s x t)
    rw [sum_congr rfl e,sum_const,global_units_card,smul_eq_mul]
  have h' : (∑ q∈normShell m, ∑ a∈globalUnits, indicator s (prod a (modFour q)) t)=
      4*((normShell m).filter fun q => cl (prod (modFour q) t)=cl s).card := by
    rw [card_filter,mul_sum]
    apply sum_congr rfl
    intro q hq
    have ho : Odd (nr q) := by rw [(mem_normShell q).mp hq]; exact_mod_cast hm
    have hz := units_mul (TunnellToricSign.odd_units q ho) ht
    obtain ⟨a,ha,u,hu,ea⟩ := orbit_rep s hs
    obtain ⟨b,hb,v,hv,eb⟩ := orbit_rep _ hz
    have := average' (cl s) (cl (prod (modFour q) t)) ha hu hb hv (modFour q) t eb.symm
    rw [ea] at this
    rw [this]; simp only [eq_comm,mul_ite,mul_one,mul_zero]
  omega
lemma raw_cl {m : ℕ} (hm : Odd m) {s t : H4} (hs : s∈units) (ht : t∈units) :
    raw m s t=raw m (rep (cl s)) (rep (cl t)) := by
  have h (s t : H4) (hs : s∈units) (ht : t∈units) : raw m s t=raw m (rep (cl s)) t := by
    have a := key hm hs ht
    have b := key hm (rep_cl (cl s)).1 ht
    rw [(rep_cl (cl s)).2] at b
    omega
  rw [h s t hs ht,raw_symm m _ t,h t _ ht (rep_cl _).1,raw_symm m _ _]
lemma raw_zero {m : ℕ} {s t : H4} (h : nr s*(m:Z4)*nr t≠1) : raw m s t=0 := by
  apply sum_eq_zero
  intro q hq
  unfold indicator
  rw [if_neg]
  intro hm'
  apply h
  have h1 := order_nr _ hm'
  rw [nr_prod,nr_prod,nr_bar] at h1
  have e : nr (modFour q)=(m:Z4) := by
    have e' : nr (modFour q)=((nr q:ℤ):Z4) := by obtain ⟨a,b,c,d⟩ := q; simp [nr,modFour]
    rw [e',(mem_normShell q).mp hq]; simp
  rwa [e] at h1
lemma zero_table : ∀ i j : Fin 4, ∀ μ : Z4, μ.val%2=1 → psi i*psi j*(if μ=1 then 1 else -1)= -1 →
    nr (rep i)*μ*nr (rep j)≠1 := by decide
lemma spectral (B : Fin 4→Fin 4→ℚ) (n : ℚ) (χ : ℤ) (hχ : χ=1 ∨ χ= -1) (hsym : ∀ i j, B i j=B j i)
    (hcol : ∀ j, B 0 j+B 1 j+B 2 j+B 3 j=n) (hz : ∀ i j, psi i*psi j*χ= -1 → B i j=0) (i j : Fin 4) :
    B i j=n/4*(1+psi i*psi j*χ)+(B 0 0-B 0 1)/2*(phi i*phi j)+(B 2 2-B 2 3)/2*(phi' i*phi' j)+
      (B 0 2-B 0 3)/2*(phi i*phi' j+phi' i*phi j) := by
  have s01 := hsym 0 1; have s02 := hsym 0 2; have s03 := hsym 0 3
  have s12 := hsym 1 2; have s13 := hsym 1 3; have s23 := hsym 2 3
  have c0 := hcol 0; have c1 := hcol 1; have c2 := hcol 2; have c3 := hcol 3
  rcases hχ with rfl|rfl
  · have z1 := hz 0 2 (by decide); have z2 := hz 0 3 (by decide)
    have z3 := hz 1 2 (by decide); have z4 := hz 1 3 (by decide)
    fin_cases i <;> fin_cases j <;> simp [psi,phi,phi'] <;> linarith
  · have z1 := hz 0 0 (by decide); have z2 := hz 0 1 (by decide); have z3 := hz 1 1 (by decide)
    have z4 := hz 2 2 (by decide); have z5 := hz 2 3 (by decide); have z6 := hz 3 3 (by decide)
    fin_cases i <;> fin_cases j <;> simp [psi,phi,phi'] <;> linarith
lemma cm_height (B : Fin 4→Fin 4→ℚ) (n : ℚ) (χ : ℤ) (hχ : χ=1 ∨ χ= -1) (hsym : ∀ i j, B i j=B j i)
    (hcol : ∀ j, B 0 j+B 1 j+B 2 j+B 3 j=n) (hz : ∀ i j, psi i*psi j*χ= -1 → B i j=0)
    {T : Type*} [Fintype T] (c : T→Fin 4) (h₁ : ∑ a, (psi (c a):ℚ)=0) (h₂ : ∑ a, (phi' (c a):ℚ)=0) :
    ∑ a, ∑ b, B (c a) (c b)=(Fintype.card T:ℚ)^2*(n/4)+(∑ a, (phi (c a):ℚ))^2*((B 0 0-B 0 1)/2) := by
  have e (a b : T) : B (c a) (c b)=n/4+n/4*χ*((psi (c a):ℚ)*psi (c b))+(B 0 0-B 0 1)/2*((phi (c a):ℚ)*phi (c b))+
      (B 2 2-B 2 3)/2*((phi' (c a):ℚ)*phi' (c b))+(B 0 2-B 0 3)/2*((phi (c a):ℚ)*phi' (c b))+
      (B 0 2-B 0 3)/2*((phi' (c a):ℚ)*phi (c b)) := by
    rw [spectral B n χ hχ hsym hcol hz]; ring
  have Q (k : ℚ) (f g : T→ℚ) : ∑ a, ∑ b, k*(f a*g b)=k*((∑ a, f a)*∑ b, g b) := by
    rw [sum_mul_sum]; simp only [mul_sum]
  simp only [e,sum_add_distrib,Q,sum_const,card_univ,nsmul_eq_mul,h₁,h₂]
  ring
end
end TunnellBrandtDoubleCoset
namespace TunnellDyadicGluing
open TunnellHurwitzFour TunnellToricSign TunnellToric TunnellShell TunnellToricClass TunnellBrandt TunnellBrandtDoubleCoset
open TunnellTwoProjection TunnellTwoProjectionTransport TunnellHurwitz TunnellDyadicOne
noncomputable section
open scoped Classical
def geom (d m : ℕ) (s t : Triple) := ((normShell m).filter fun q => admits d t s (hamZ q)).card
def U0 (m : ℕ) : ℚ := ((normShell m).card:ℚ)/24
def V0 (m : ℕ) : ℚ := ((raw m (rep 0) (rep 0):ℚ)-(raw m (rep 0) (rep 1):ℚ))/2
lemma geom_raw {d m : ℕ} (h8 : d%8=1) (hm : Odd m) {v s t : Triple} (hv : v∈shell d) (hs : s∈shell d)
    (ht : t∈shell d) (hx : Odd v.1) (hy : (4:ℤ)∣v.2.1) (hz : (4:ℤ)∣v.2.2) {a b : H ℤ}
    (ha : LocalGenerator v s a) (hb : LocalGenerator v t b) : geom d m s t=raw m (modFour a) (modFour b) := by
  rw [geom,Finset.card_filter,raw]
  apply Finset.sum_congr rfl
  intro q hq
  have ho : Odd (nr q) := by rw [(mem_normShell q).mp hq]; exact_mod_cast hm
  have e := pair_criterion h8 hv hs ht hx hy hz ha hb ho
  simp only [modFour_mul,red_bar] at e
  simp only [indicator,e]
set_option maxRecDepth 100000 in
lemma flip_table : ∀ w : Vec Z8, Phi' (w.1,w.2.1,-w.2.2)= -Phi' w ∧ Phi' (w.1,-w.2.1,-w.2.2)=Phi' w := by
  decide +kernel
lemma Phi'_flip (w : Triple) : Phi' (redVec (w.1,w.2.1,-w.2.2))= -Phi' (redVec w) ∧
    Phi' (redVec (w.1,-w.2.1,-w.2.2))=Phi' (redVec w) := by
  have := flip_table (redVec w)
  simpa [redVec] using this
/-- The class of the local generator of a sphere point with odd first coordinate, for an aligned base point. -/
lemma class_signs {v w : Triple} (hx : Odd v.1) (hy : (4:ℤ)∣v.2.1) (hz : (4:ℤ)∣v.2.2) (hw : Odd w.1)
    {q : H ℤ} (hq : LocalGenerator v w q) :
    psi (cl (modFour q))=TunnellNormBalance.tau w ∧ phi (cl (modFour q))=Phi (redVec v)*TunnellSphere.Phi w ∧
    phi' (cl (modFour q))= -(Phi (redVec v)*chi (v.1:Z8))*Phi' (redVec w) := by
  have hr := smul_rotate hq.2
  obtain ⟨h₁,h₂⟩ := class_of_point hx hy hz hq.1 hw hr
  have hn := norm_class hx (Or.inl ⟨by omega,by omega⟩) hw hq.1 hr
  have hc := cl_norm (modFour q) (odd_units q hq.1)
  have s₁ : Phi (redVec v)^2=1 := by
    obtain ⟨x,y,z⟩ := v
    obtain ⟨k,rfl⟩ := hy; obtain ⟨l,rfl⟩ := hz
    have hv : redVec (x,4*k,4*l)=((x:Z8),4*(k:Z8),4*(l:Z8)) := by simp [redVec]
    rw [hv,red4 k,red4 l]; exact base_table _ (odd8 hx) _ _
  have s₂ : chi (v.1:Z8)^2=1 := by unfold chi; split <;> rfl
  have e : nr (modFour q)=((nr q:ℤ):Z4) := by obtain ⟨a,b,c,d⟩ := q; simp [nr,modFour]
  have v4 := ZMod.val_intCast (n:=4) (nr q)
  have v8 := ZMod.val_intCast (n:=8) (nr q)
  have ho := Int.odd_iff.mp hq.1
  have e1 : nr (modFour q)=1 ↔ nr q%4=1 := by
    rw [e,←(ZMod.val_injective 4).eq_iff]; change _=1 ↔ _; omega
  have key : (cl (modFour q)=0 ∨ cl (modFour q)=1) ↔ (4:ℤ)∣w.2.1 := by rw [hc,e1,←hn]; simp [hy]
  rw [show TunnellSphere.Phi w=Phi (redVec w) from (Phi_eq w).symm]
  refine ⟨?_,by linear_combination -(Phi (redVec v))*h₁-phi (cl (modFour q))*s₁,?_⟩
  · unfold TunnellNormBalance.tau
    by_cases h : (4:ℤ)∣w.2.1
    · rw [if_pos h]; rcases key.mpr h with h|h <;> rw [h] <;> rfl
    · rw [if_neg h]
      have := mt key.mp h
      generalize cl (modFour q)=i at this ⊢
      fin_cases i <;> simp_all [psi]
  · by_cases hcl : cl (modFour q)=0 ∨ cl (modFour q)=1
    · have h0 : phi' (cl (modFour q))=0 := by rcases hcl with h|h <;> rw [h] <;> rfl
      rw [h0,zero_mul] at h₂
      have hchi : chi ((nr q:ℤ):Z8)=1 ∨ chi ((nr q:ℤ):Z8)= -1 := by unfold chi; split <;> simp
      have hP : Phi' (redVec w)=0 := by rcases hchi with h|h <;> rw [h] at h₂ <;> linarith
      rw [h0,hP,mul_zero]
    · have hne : nr q%4≠1 := fun h => hcl (hc.mpr (e1.mpr h))
      have hchi : chi ((nr q:ℤ):Z8)= -1 := by unfold chi; rw [if_neg]; omega
      rw [hchi] at h₂
      linear_combination (-(Phi (redVec v)*chi (v.1:Z8)))*h₂-phi' (cl (modFour q))*(chi (v.1:Z8)^2*s₁+s₂)
theorem geom_height (d : ℕ) (hsq : Squarefree d) (h8 : d%8=1) (h1 : 1<d) {m : ℕ} (hm : Odd m) :
    (∑ a : ↥(representatives d), ∑ b : ↥(representatives d), (geom d m a.val b.val:ℚ)) =
    (Fintype.card ↥(representatives d):ℚ)^2*U0 m+((∑ w∈representatives d, TunnellSphere.Phi w:ℤ):ℚ)^2*V0 m := by
  have h2 : d%4=1 ∧ 1<d := ⟨by omega,h1⟩
  obtain ⟨v,hvR,hy⟩ : ∃ v∈representatives d, (4:ℤ)∣v.2.1 := by
    by_contra hne
    push_neg at hne
    have hb := TunnellNormBalance.tau_balance hsq h8 h1
    have ht : ∀ w∈representatives d, TunnellNormBalance.tau w= -1 := fun w hw => if_neg (hne w hw)
    rw [Finset.sum_congr rfl ht,Finset.sum_const,nsmul_eq_mul] at hb
    obtain ⟨t,ht⟩ := TunnellThreeSquares.shell_nonempty d h2.1
    obtain ⟨w,hw,_⟩ := rep_exists hsq h2 ht
    have := Finset.card_pos.mpr ⟨w,hw⟩
    omega
  obtain ⟨hv,hx,_⟩ := Finset.mem_filter.mp hvR
  have hz : (4:ℤ)∣v.2.2 := by have := TunnellNormBalance.parity8 h8 hv hx; omega
  have H (a : ↥(representatives d)) := local_generator_exists h2 hv (Finset.mem_filter.mp a.property).1
  choose g hg using H
  let c (a : ↥(representatives d)) := cl (modFour (g a))
  let B (i j : Fin 4) : ℚ := raw m (rep i) (rep j)
  let χ : ℤ := if (m:Z4)=1 then 1 else -1
  have he (a b : ↥(representatives d)) : (geom d m a.val b.val:ℚ)=B (c a) (c b) := by
    rw [geom_raw h8 hm hv (Finset.mem_filter.mp a.property).1 (Finset.mem_filter.mp b.property).1 hx hy hz (hg a) (hg b),
      raw_cl hm (odd_units _ (hg a).1) (odd_units _ (hg b).1)]
  have hs (a : ↥(representatives d)) := class_signs hx hy hz (Finset.mem_filter.mp a.property).2.1 (hg a)
  have hcol (j : Fin 4) : B 0 j+B 1 j+B 2 j+B 3 j=((normShell m).card:ℚ)/6 := by
    have k (i : Fin 4) := key hm (rep_cl i).1 (rep_cl j).1
    simp only [(rep_cl _).2] at k
    have hc := Finset.card_eq_sum_card_fiberwise (s:=normShell m) (t:=Finset.univ)
      (f:=fun q => cl (prod (modFour q) (rep j))) (fun _ _ => Finset.mem_univ _)
    rw [Fin.sum_univ_four,←k 0,←k 1,←k 2,←k 3] at hc
    have := congrArg (fun x:ℕ => (x:ℚ)) hc
    push_cast at this
    simp only [B]; linarith
  have hm4 : (m:Z4).val%2=1 := by rw [ZMod.val_natCast]; have := Nat.odd_iff.mp hm; omega
  have hzero (i j : Fin 4) (h : psi i*psi j*χ= -1) : B i j=0 := by
    simp only [B,raw_zero (zero_table i j (m:Z4) hm4 h),Nat.cast_zero]
  have h₁ : ∑ a, (psi (c a):ℚ)=0 := by
    have : ∑ a : ↥(representatives d), psi (c a)=0 := by
      rw [Finset.sum_congr rfl (fun a _ => (hs a).1),Finset.sum_coe_sort (representatives d) TunnellNormBalance.tau]
      exact TunnellNormBalance.tau_balance hsq h8 h1
    exact_mod_cast this
  have h₂ : ∑ a, (phi' (c a):ℚ)=0 := by
    have : ∑ a : ↥(representatives d), phi' (c a)=0 := by
      rw [Finset.sum_congr rfl (fun a _ => (hs a).2.2),←Finset.mul_sum,
        Finset.sum_coe_sort (representatives d) (fun w => Phi' (redVec w)),
        TunnellSphere.odd_sum d (fun w => Phi' (redVec w)) (fun w => (Phi'_flip w).1)
          (fun w => (Phi'_flip w).2),mul_zero]
    exact_mod_cast this
  have h₃ : (∑ a, (phi (c a):ℚ))^2=((∑ w∈representatives d, TunnellSphere.Phi w:ℤ):ℚ)^2 := by
    have s₁ : Phi (redVec v)^2=1 := by
      obtain ⟨x,y,z⟩ := v
      obtain ⟨k,rfl⟩ := hy; obtain ⟨l,rfl⟩ := hz
      have hv' : redVec (x,4*k,4*l)=((x:Z8),4*(k:Z8),4*(l:Z8)) := by simp [redVec]
      rw [hv',red4 k,red4 l]; exact base_table _ (odd8 hx) _ _
    have : (∑ a : ↥(representatives d), phi (c a))^2=(∑ w∈representatives d, TunnellSphere.Phi w)^2 := by
      rw [Finset.sum_congr rfl (fun a _ => (hs a).2.1),←Finset.mul_sum,
        Finset.sum_coe_sort (representatives d) TunnellSphere.Phi,mul_pow,s₁,one_mul]
    exact_mod_cast this
  simp_rw [he]
  rw [cm_height B _ χ (by simp only [χ]; split <;> simp) (fun i j => congrArg (Nat.cast : ℕ→ℚ) (raw_symm m _ _)) hcol hzero c h₁ h₂,
    h₃,U0,V0]
  ring

end
end TunnellDyadicGluing
end


