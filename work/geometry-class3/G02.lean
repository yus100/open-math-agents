import OMADev.Geo3.G01

/- TunnellLipschitzOrder -/
section
namespace TunnellHurwitz
open Quaternion
abbrev Q := Quaternion ℚ
def lip (x : ℤ×ℤ×ℤ×ℤ) : Q := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
def order : Subring Q where
  carrier := Set.range lip
  zero_mem' := ⟨(0,0,0,0),by apply QuaternionAlgebra.ext <;> simp [lip]⟩
  one_mem' := ⟨(1,0,0,0),by apply QuaternionAlgebra.ext <;> simp [lip]⟩
  add_mem' := by
    rintro _ _ ⟨⟨a,b,c,d⟩,rfl⟩ ⟨⟨e,f,g,h⟩,rfl⟩
    exact ⟨(a+e,b+f,c+g,d+h),by apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add] <;> simp [lip]⟩
  neg_mem' := by
    rintro _ ⟨⟨a,b,c,d⟩,rfl⟩
    exact ⟨(-a,-b,-c,-d),by apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_neg,Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg] <;> simp [lip]⟩
  mul_mem' := by
    rintro _ _ ⟨⟨a,b,c,d⟩,rfl⟩ ⟨⟨e,f,g,h⟩,rfl⟩
    refine ⟨(a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e),?_⟩
    apply QuaternionAlgebra.ext
    · rw [Quaternion.re_mul]; dsimp only [lip]; push_cast; ring
    · rw [Quaternion.imI_mul]; dsimp only [lip]; push_cast; ring
    · rw [Quaternion.imJ_mul]; dsimp only [lip]; push_cast; ring
    · rw [Quaternion.imK_mul]; dsimp only [lip]; push_cast; ring
lemma integer_coords (a b c d : ℤ) : (⟨a,b,c,d⟩:Q)∈order := ⟨(a,b,c,d),rfl⟩
lemma norm_int {q : Q} (hq : q∈order) : ∃ n : ℕ, normSq q=n := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := hq
  refine ⟨(a^2+b^2+c^2+d^2).toNat,?_⟩
  rw [normSq_def']
  have h : 0≤a^2+b^2+c^2+d^2 := by positivity
  have e : ((a^2+b^2+c^2+d^2).toNat:ℤ)=a^2+b^2+c^2+d^2 := Int.toNat_of_nonneg h
  have e' := congrArg (fun t:ℤ => (t:ℚ)) e
  push_cast at e'
  dsimp only [lip]
  linarith
/-- The Hurwitz unit with four half coordinates. -/
def half : Q := ⟨1/2,1/2,1/2,1/2⟩
lemma half_not_mem : half∉order := by
  rintro ⟨⟨a,b,c,d⟩,h⟩
  have e := (congrArg QuaternionAlgebra.re h).symm
  change (1/2:ℚ)=(a:ℚ) at e
  have e2 : (2*a:ℤ)=1 := by
    have : (2:ℚ)*a=1 := by linarith
    exact_mod_cast this
  omega
lemma half_sq : half*half=half-1 := by
  apply QuaternionAlgebra.ext
  · rw [Quaternion.re_sub,Quaternion.re_mul,Quaternion.re_one]; norm_num [half]
  · rw [Quaternion.imI_sub,Quaternion.imI_mul,Quaternion.imI_one]; norm_num [half]
  · rw [Quaternion.imJ_sub,Quaternion.imJ_mul,Quaternion.imJ_one]; norm_num [half]
  · rw [Quaternion.imK_sub,Quaternion.imK_mul,Quaternion.imK_one]; norm_num [half]
lemma mul_half {r : Q} (hr : r∈order) : r*half∈order ∨ r*half-half∈order := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := hr
  by_cases h : (a+b+c+d)%2=0
  · left
    refine ⟨((a-b-c-d)/2,(a+b+c-d)/2,(a-b+c+d)/2,(a+b-c+d)/2),?_⟩
    have e₁ : (((a-b-c-d)/2:ℤ):ℚ)=((a:ℚ)-b-c-d)/2 := by
      have : (a-b-c-d)/2*2=a-b-c-d := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    have e₂ : (((a+b+c-d)/2:ℤ):ℚ)=((a:ℚ)+b+c-d)/2 := by
      have : (a+b+c-d)/2*2=a+b+c-d := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    have e₃ : (((a-b+c+d)/2:ℤ):ℚ)=((a:ℚ)-b+c+d)/2 := by
      have : (a-b+c+d)/2*2=a-b+c+d := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    have e₄ : (((a+b-c+d)/2:ℤ):ℚ)=((a:ℚ)+b-c+d)/2 := by
      have : (a+b-c+d)/2*2=a+b-c+d := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    apply QuaternionAlgebra.ext
    · rw [Quaternion.re_mul]; dsimp only [half,lip]; rw [e₁]; ring
    · rw [Quaternion.imI_mul]; dsimp only [half,lip]; rw [e₂]; ring
    · rw [Quaternion.imJ_mul]; dsimp only [half,lip]; rw [e₃]; ring
    · rw [Quaternion.imK_mul]; dsimp only [half,lip]; rw [e₄]; ring
  · right
    refine ⟨((a-b-c-d-1)/2,(a+b+c-d-1)/2,(a-b+c+d-1)/2,(a+b-c+d-1)/2),?_⟩
    have e₁ : (((a-b-c-d-1)/2:ℤ):ℚ)=((a:ℚ)-b-c-d-1)/2 := by
      have : (a-b-c-d-1)/2*2=a-b-c-d-1 := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    have e₂ : (((a+b+c-d-1)/2:ℤ):ℚ)=((a:ℚ)+b+c-d-1)/2 := by
      have : (a+b+c-d-1)/2*2=a+b+c-d-1 := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    have e₃ : (((a-b+c+d-1)/2:ℤ):ℚ)=((a:ℚ)-b+c+d-1)/2 := by
      have : (a-b+c+d-1)/2*2=a-b+c+d-1 := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    have e₄ : (((a+b-c+d-1)/2:ℤ):ℚ)=((a:ℚ)+b-c+d-1)/2 := by
      have : (a+b-c+d-1)/2*2=a+b-c+d-1 := by omega
      have t := congrArg (fun t:ℤ => (t:ℚ)) this; push_cast at t; linarith
    apply QuaternionAlgebra.ext
    · rw [Quaternion.re_sub,Quaternion.re_mul]; dsimp only [half,lip]; rw [e₁]; ring
    · rw [Quaternion.imI_sub,Quaternion.imI_mul]; dsimp only [half,lip]; rw [e₂]; ring
    · rw [Quaternion.imJ_sub,Quaternion.imJ_mul]; dsimp only [half,lip]; rw [e₃]; ring
    · rw [Quaternion.imK_sub,Quaternion.imK_mul]; dsimp only [half,lip]; rw [e₄]; ring
/-- Rounding into the Lipschitz order: the error has norm below 1 unless all four coordinates are half-odd. -/
lemma approximate (q : Q) : ∃ r∈order, normSq (q-r)<1 ∨ q=r-half := by
  let r : Q := ⟨round q.re,round q.imI,round q.imJ,round q.imK⟩
  have hr : r∈order := integer_coords _ _ _ _
  by_cases h : normSq (q-r)<1
  · exact ⟨r,hr,Or.inl h⟩
  let err (t : ℚ) := t-round t
  have bound (t : ℚ) : err t ^ 2 ≤ 1/4 := by
    have hl := round_le_add_half t
    have hh := sub_half_lt_round t
    dsimp [err]
    nlinarith [mul_nonneg (show 0≤t-round t+1/2 by linarith) (show 0≤1/2-(t-round t) by linarith)]
  have eqn (t : ℚ) (ht : 1/4 ≤ err t^2) : err t = -1/2 := by
    have he := le_antisymm (bound t) ht
    have hlt : err t<1/2 := by dsimp [err]; linarith [sub_half_lt_round t]
    have hf : (err t-1/2)*(err t+1/2)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with ha|ha <;> linarith
  have he : ¬err q.re^2+err q.imI^2+err q.imJ^2+err q.imK^2<1 := by
    rw [normSq_def'] at h
    exact h
  have a := eqn q.re (by linarith [bound q.imI,bound q.imJ,bound q.imK])
  have b := eqn q.imI (by linarith [bound q.re,bound q.imJ,bound q.imK])
  have c := eqn q.imJ (by linarith [bound q.re,bound q.imI,bound q.imK])
  have d := eqn q.imK (by linarith [bound q.re,bound q.imI,bound q.imJ])
  refine ⟨r,hr,Or.inr ?_⟩
  dsimp only [err] at a b c d
  apply QuaternionAlgebra.ext
  · change q.re=(round q.re:ℚ)-1/2; linarith
  · change q.imI=(round q.imI:ℚ)-1/2; linarith
  · change q.imJ=(round q.imJ:ℚ)-1/2; linarith
  · change q.imK=(round q.imK:ℚ)-1/2; linarith
/-- A right ideal of the Lipschitz order is generated by an element of least norm, unless it is stable
under right multiplication by the half unit. -/
theorem right_ideal_dichotomy (S : Set Q) (hin : S⊆order)
    (hsub : ∀ a∈S, ∀ b∈S, a-b∈S) (hmul : ∀ a∈S, ∀ b∈order, a*b∈S)
    (hne : ∃ a∈S, a≠0) :
    ∃ a∈S, a≠0 ∧ (S={x | ∃ b∈order, x=a*b} ∨ ∀ x∈S, x*half∈S) := by
  classical
  let P (n : ℕ) := ∃ a∈S, a≠0 ∧ normSq a = n
  obtain ⟨q,hq,hq0⟩ := hne
  obtain ⟨n,hn⟩ := norm_int (hin hq)
  have hP : ∃ n, P n := ⟨n,q,hq,hq0,hn⟩
  obtain ⟨a,ha,ha0,han⟩ := Nat.find_spec hP
  have hzero : (0:Q)∈S := by simpa using hsub a ha a ha
  have hneg (x : Q) (hx : x∈S) : -x∈S := by simpa using hsub 0 hzero x hx
  have hadd (x y : Q) (hx : x∈S) (hy : y∈S) : x+y∈S := by simpa using hsub x hx (-y) (hneg y hy)
  -- every element is a times a Lipschitz or a shifted Lipschitz quaternion
  have shape (x : Q) (hx : x∈S) : (∃ r∈order, x=a*r) ∨ ∃ r∈order, x=a*r-a*half := by
    obtain ⟨r,hr,ht⟩ := approximate (a⁻¹*x)
    rcases ht with ht|ht
    · left
      have hv : x-a*r∈S := hsub x hx _ (hmul a ha r hr)
      have he : x-a*r=a*(a⁻¹*x-r) := by rw [mul_sub,←mul_assoc,mul_inv_cancel₀ ha0,one_mul]
      have ha' : 0<normSq a := lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr ha0).symm
      have hlt : normSq (x-a*r)<normSq a := by
        rw [he,map_mul]; simpa using mul_lt_mul_of_pos_left ht ha'
      have hz : x-a*r=0 := by
        by_contra h0
        obtain ⟨k,hk⟩ := norm_int (hin hv)
        have hmin := Nat.find_min' hP (show P k from ⟨x-a*r,hv,h0,hk⟩)
        rw [hk,han] at hlt
        exact (not_lt_of_ge hmin) (by exact_mod_cast hlt)
      exact ⟨r,hr,sub_eq_zero.mp hz⟩
    · right
      refine ⟨r,hr,?_⟩
      have e : x=a*(a⁻¹*x) := by rw [←mul_assoc,mul_inv_cancel₀ ha0,one_mul]
      rw [e,ht,mul_sub]
  refine ⟨a,ha,ha0,?_⟩
  by_cases hh : a*half∈S
  · right
    have step (r : Q) (hr : r∈order) : a*r*half∈S := by
      rcases mul_half hr with h|h
      · rw [mul_assoc]; exact hmul a ha _ h
      · have e : a*r*half=a*(r*half-half)+a*half := by rw [mul_sub,mul_assoc]; abel
        rw [e]; exact hadd _ _ (hmul a ha _ h) hh
    have hsq : a*half*half∈S := by
      rw [mul_assoc,half_sq,mul_sub,mul_one]; exact hsub _ hh _ ha
    intro x hx
    rcases shape x hx with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩
    · exact step r hr
    · rw [sub_mul]; exact hsub _ (step r hr) _ hsq
  · left
    ext x
    constructor
    · intro hx
      rcases shape x hx with h|⟨r,hr,e⟩
      · exact h
      · exfalso; apply hh
        have : a*half=a*r-x := by rw [e]; abel
        rw [this]; exact hsub _ (hmul a ha r hr) _ hx
    · rintro ⟨r,hr,rfl⟩; exact hmul a ha r hr
end TunnellHurwitz
end
