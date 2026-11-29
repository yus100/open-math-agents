import OMADev.Geo3.G25
import OMADev.Geo3.T1

section
/- The oriented sphere representatives are counted by the points of the sphere with positive
coordinates, and the sphere of a number congruent to 3 modulo 8 is not empty. -/
namespace TunnellSphereCount
open TunnellShell TunnellToric Finset
open scoped Classical
noncomputable section

def positive (N : ℕ) : Finset Triple :=
  let b := Icc (-(N:ℤ)-1) ((N:ℤ)+1)
  let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=(N:ℤ))
  s.filter (fun v => 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2)

lemma sq_mod (a : ℤ) : a^2%4=0 ∧ a%2=0 ∨ a^2%4=1 ∧ a%2=1 := by
  have h : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  rcases h with h|h|h|h <;> simp [pow_two,Int.mul_emod,h] <;> omega

lemma all_odd {N : ℕ} (h8 : N%8=3) {a b c : ℤ} (h : a^2+b^2+c^2=(N:ℤ)) :
    a%2=1 ∧ b%2=1 ∧ c%2=1 := by
  have ha := sq_mod a
  have hb := sq_mod b
  have hc := sq_mod c
  omega

lemma product_odd {a b c : ℤ} (ha : a%2=1) (hb : b%2=1) (hc : c%2=1) : (a*b*c)%2=1 :=
  Int.odd_iff.mp (Int.odd_mul.mpr ⟨Int.odd_mul.mpr ⟨Int.odd_iff.mpr ha,Int.odd_iff.mpr hb⟩,
    Int.odd_iff.mpr hc⟩)

lemma in_box {N : ℕ} {a b c : ℤ} (h : a^2+b^2+c^2=(N:ℤ)) :
    a∈Icc (-(N:ℤ)-1) ((N:ℤ)+1) := by
  rw [mem_Icc]
  constructor <;> nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg (a-1),sq_nonneg (a+1)]

lemma mem_positive {N : ℕ} {v : Triple} :
    v∈positive N ↔ v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) ∧ 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2 := by
  obtain ⟨a,b,c⟩ := v
  simp only [positive,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨-,h⟩,hp⟩; exact ⟨h,hp⟩
  · rintro ⟨h,hp⟩
    exact ⟨⟨⟨in_box h,in_box (by linarith : b^2+a^2+c^2=(N:ℤ)),
      in_box (by linarith : c^2+a^2+b^2=(N:ℤ))⟩,h⟩,hp⟩

lemma mem_rep {N : ℕ} {v : Triple} :
    v∈representatives N ↔ (v.1^2+v.2.1^2+v.2.2^2=(N:ℤ) ∧ (v.1*v.2.1*v.2.2)%4=1) ∧
      0<v.2.1 ∧ 0<v.2.2 := by
  rw [representatives,mem_filter,mem_shell]
  rfl

theorem card_representatives {N : ℕ} (h8 : N%8=3) : (representatives N).card=(positive N).card := by
  apply card_bij (fun v _ => ((|v.1|,v.2.1,v.2.2) : Triple))
  · rintro ⟨a,b,c⟩ hv
    obtain ⟨⟨h,hm⟩,hb,hc⟩ := mem_rep.mp hv
    dsimp only at h hm hb hc
    rw [mem_positive]
    dsimp only
    have ha : a≠0 := by rintro rfl; have := all_odd h8 h; omega
    exact ⟨by rw [sq_abs]; exact h,abs_pos.mpr ha,hb,hc⟩
  · rintro ⟨a,b,c⟩ hv ⟨a',b',c'⟩ hv' he
    obtain ⟨⟨h,hm⟩,-,-⟩ := mem_rep.mp hv
    obtain ⟨⟨h',hm'⟩,-,-⟩ := mem_rep.mp hv'
    dsimp only at h hm h' hm'
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1,rfl,rfl⟩ := he
    rcases abs_eq_abs.mp e1 with rfl|rfl
    · rfl
    · exfalso
      rw [show -a'*b*c= -(a'*b*c) by ring] at hm
      omega
  · rintro ⟨a,b,c⟩ hv
    obtain ⟨h,ha,hb,hc⟩ := mem_positive.mp hv
    dsimp only at h ha hb hc
    obtain ⟨oa,ob,oc⟩ := all_odd h8 h
    have hp := product_odd oa ob oc
    by_cases h1 : (a*b*c)%4=1
    · exact ⟨(a,b,c),mem_rep.mpr ⟨⟨h,h1⟩,hb,hc⟩,by simp [abs_of_pos ha]⟩
    · refine ⟨(-a,b,c),mem_rep.mpr ⟨⟨by dsimp only; rw [neg_sq]; exact h,?_⟩,hb,hc⟩,
        by simp [abs_of_pos ha]⟩
      dsimp only
      rw [show -a*b*c= -(a*b*c) by ring]
      omega

theorem shell_nonempty {N : ℕ} (h8 : N%8=3) : ∃ v : Triple, v∈shell N := by
  obtain ⟨a,b,c,h⟩ := TunnellThreeSquaresThree.three_squares_three N h8
  obtain ⟨oa,ob,oc⟩ := all_odd h8 h
  have hp := product_odd oa ob oc
  by_cases h1 : (a*b*c)%4=1
  · exact ⟨(a,b,c),mem_shell.mpr ⟨h,h1⟩⟩
  · refine ⟨(-a,b,c),mem_shell.mpr ⟨?_,?_⟩⟩
    · unfold TunnellShell.normSq; dsimp only; rw [neg_sq]; exact h
    · dsimp only
      rw [show -a*b*c= -(a*b*c) by ring]
      omega

end
end TunnellSphereCount
end

/- TunnellThetaSeries -/
section
namespace TunnellThetaSeries
open TunnellIdealHNF TunnellRankin TunnellUniformBasis TunnellClassThetaExpansion TunnellIdealFormBasis TunnellIdealThetaExpansion
open TunnellRamifiedLines TunnellSphereCount TunnellFullClassTheta TunnellShell TunnellToric TunnellToricClass TunnellOddDiscriminant
open scoped UpperHalfPlane Classical
noncomputable section
lemma norm_rcount (n m : ℕ) : ‖(rcount n m:ℂ)‖≤(m:ℝ) := by
  rw [rcount,Int.cast_sum]
  calc
    _ ≤ ∑ e∈m.divisors,‖((jacobiSym e n:ℤ):ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _e∈m.divisors,(1:ℝ) := Finset.sum_le_sum (fun e _ => by
        rcases jacobiSym.trichotomy (e:ℤ) n with h|h|h <;> rw [h] <;> norm_num)
    _ = m.divisors.card := by simp
    _ ≤ m := by
      exact_mod_cast (show m.divisors.card ≤ m by
        have h : m.divisors ⊆ Finset.Icc 1 m := by
          intro e he
          obtain ⟨hdiv,hm⟩ := Nat.mem_divisors.mp he
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hm),
            Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdiv⟩
        simpa using Finset.card_le_card h)

def thetaK (N : ℕ) (z : ℂ) : ℂ := ((positive N).card:ℂ)/3 + 2*∑' m : ℕ,
  (∑ e ∈ m.divisors, (jacobiSym e N:ℂ))*Function.Periodic.qParam 1 z^m
def theta (N : ℕ) (z : ℂ) : ℂ := thetaK N z+2*thetaK N (4*z)
lemma series_summable (N : ℕ) {q : ℂ} (hq : ‖q‖<1) : Summable (fun m : ℕ => (rcount N m:ℂ)*q^m) := by
  apply Summable.of_norm_bounded (summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖(‖q‖:ℝ)‖<1 by simpa using hq))
  intro m
  rw [norm_mul,norm_pow,pow_one]
  exact mul_le_mul_of_nonneg_right (norm_rcount N m) (by positivity)
lemma coeff_cast (N m : ℕ) : (∑ e ∈ m.divisors, (jacobiSym e N:ℂ))=(rcount N m:ℂ) := by
  rw [rcount,Int.cast_sum]
/-- The series of the statement is the class number plus twice the series of the invertible ideals. -/
theorem theta_series (N : ℕ) (z : ℍ) :
    theta N z=((positive N).card:ℂ)+2*TunnellRankin.theta N z := by
  let q := Function.Periodic.qParam 1 (z:ℂ)
  have hq : ‖q‖<1 := by
    exact Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
  have hq4 : ‖q^4‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have e4 : Function.Periodic.qParam 1 (4*(z:ℂ))=q^4 := by
    simp only [q,Function.Periodic.qParam,←Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have h1 := (series_summable N hq).hasSum
  have h4 := (series_summable N hq4).hasSum
  let g (m : ℕ) : ℂ := if 4∣m then (rcount N (m/4):ℂ) else 0
  have hι : Function.Injective (fun m : ℕ => 4*m) := mul_right_injective₀ (by norm_num)
  have hz : ∀ k : ℕ, k∉Set.range (fun m : ℕ => 4*m) → g k*q^k=0 := by
    intro k hk
    have h4n : ¬ 4∣k := fun ⟨c,hc⟩ => hk ⟨c,hc.symm⟩
    simp [g,h4n]
  have hg : HasSum (fun k : ℕ => g k*q^k) (∑' m : ℕ, (rcount N m:ℂ)*(q^4)^m) := by
    refine (hι.hasSum_iff hz).mp ?_
    refine h4.congr_fun (fun m => ?_)
    simp only [Function.comp_apply,g,dvd_mul_right,if_true,Nat.mul_div_cancel_left m (show 0<4 by norm_num)]
    rw [pow_mul]
  have hsum : HasSum (fun m : ℕ => (invCoeff N m:ℂ)*q^m)
      ((∑' m : ℕ, (rcount N m:ℂ)*q^m)+2*∑' m : ℕ, (rcount N m:ℂ)*(q^4)^m) := by
    refine (h1.add (hg.mul_left 2)).congr_fun (fun m => ?_)
    by_cases h : 4∣m
    · simp only [invCoeff,g,if_pos h]; push_cast; ring
    · simp only [invCoeff,g,if_neg h]; push_cast; ring
  have e := hsum.tsum_eq
  change TunnellRankin.theta N z=_ at e
  unfold theta thetaK
  rw [e4,e]
  simp only [coeff_cast]
  change _+2*(∑' m : ℕ, (rcount N m:ℂ)*q^m)+_=_
  ring
def Rser (N a k : ℕ) (b u : ℤ) (z : ℂ) : ℂ := ∑' x : ℤ×ℤ,
  Complex.exp (2*Real.pi*Complex.I*z*k*((a*x.1+b*x.2:ℤ)^2+(N:ℂ)*((x.2:ℂ)+(a:ℂ)*u/N)^2)/a)
variable {n : ℕ} {I : Ideal (R n)}
/-- The theta series of an ideal with a uniform basis is the series of its form. -/
theorem thetaI_Rser (hn : 0<n) (hI : IsInv I) (U : Basis n I) (k : ℕ) (z : ℂ) :
    thetaI I (k*z)=Rser n U.a k U.b 0 z := by
  unfold thetaI Rser
  rw [←U.basis.toEquiv.tsum_eq]
  refine tsum_congr (fun X => ?_)
  change normTerm I (k*z) (U.basis X)=_
  unfold normTerm
  congr 1
  have hN : (normI I:ℂ)≠0 := by exact_mod_cast (normI_positive hn I hI.1).ne'
  have ha : ((U.a:ℕ):ℂ)≠0 := by exact_mod_cast U.pos.ne'
  have hd : ((U.a:ℕ):ℂ)*(U.c:ℂ)-(U.b:ℂ)^2=(n:ℂ) := by exact_mod_cast congrArg (fun t:ℤ => (t:ℂ)) U.det
  have e : ((quad (U.a:ℤ) U.b U.c X:ℤ):ℂ)=
      ((((U.a:ℕ):ℤ)*X.1+U.b*X.2:ℤ)^2+(n:ℂ)*((X.2:ℂ)+((U.a:ℕ):ℂ)*((0:ℤ):ℂ)/n)^2)/((U.a:ℕ):ℂ) := by
    rw [eq_div_iff ha]
    unfold quad
    push_cast
    linear_combination (X.2:ℂ)^2*hd
  rw [U.norm X,Int.cast_mul,Int.cast_natCast,e]
  field_simp
end
end TunnellThetaSeries
end
