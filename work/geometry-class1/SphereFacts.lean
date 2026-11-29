import Mathlib

/-! Elementary facts on the sphere x² + y² + z² = N: one representative per class, the signed count as four
times a sum over representatives, and the vanishing of sums of functions odd in the last coordinate. -/

namespace TunnellShell
abbrev Triple := ℤ × ℤ × ℤ
def normSq (v : Triple) : ℤ := v.1^2+v.2.1^2+v.2.2^2
noncomputable def shell (N : ℕ) : Finset Triple :=
  let I := Finset.Icc (-(N:ℤ)-1) (N+1:ℤ)
  (I ×ˢ (I ×ˢ I)).filter (fun v => normSq v=N)
@[simp] lemma mem_shell {N : ℕ} {v : Triple} : v ∈ shell N ↔ normSq v=N := by
  obtain ⟨x,y,z⟩ := v
  simp only [shell,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  change x^2+y^2+z^2=(N:ℤ) at h
  have hbound (a:ℤ) (ha:a^2≤N) : -(N:ℤ)-1 ≤ a ∧ a ≤ N+1 :=
    ⟨by nlinarith [sq_nonneg (a+1)],by nlinarith [sq_nonneg (a-1)]⟩
  exact ⟨hbound x (by nlinarith [sq_nonneg y,sq_nonneg z]), hbound y (by nlinarith [sq_nonneg x,sq_nonneg z]),
    hbound z (by nlinarith [sq_nonneg x,sq_nonneg y])⟩
end TunnellShell

namespace TunnellSphere
open TunnellShell Finset

lemma residues : ∀ a b c : ZMod 8, a^2+b^2+c^2=1 →
    (a.val%2=1 → b.val%2=0 ∧ c.val%2=0 ∧ b.val%4=c.val%4) ∧
    (a.val%2=0 → (b.val+c.val)%2=1) := by decide

lemma parity {N : ℕ} (h8 : N%8=1) {v : Triple} (hv : normSq v=(N:ℤ)) :
    (v.1%2=1 → v.2.1%2=0 ∧ v.2.2%2=0 ∧ v.2.1%4=v.2.2%4) ∧ (v.1%2=0 → (v.2.1+v.2.2)%2=1) := by
  have e := congrArg (Int.cast : ℤ → ZMod 8) hv
  have hN : ((N:ℤ) : ZMod 8) = 1 := by
    rw [Int.cast_natCast, ← ZMod.natCast_mod, h8]; rfl
  rw [hN] at e
  simp only [normSq] at e
  push_cast at e
  have h := residues _ _ _ e
  have ha := ZMod.val_intCast (n:=8) v.1
  have hb := ZMod.val_intCast (n:=8) v.2.1
  have hc := ZMod.val_intCast (n:=8) v.2.2
  constructor
  · intro h1
    have := h.1 (by omega)
    omega
  · intro h0
    have := h.2 (by omega)
    omega

open scoped Classical
def isRep (v : Triple) : Prop := Odd v.1 ∧ 0<v.1 ∧ (0<v.2.1 ∨ (v.2.1=0 ∧ 0<v.2.2))
noncomputable def representatives (n : ℕ) : Finset Triple := (shell n).filter isRep
/-- sign on the points with even coordinates divisible by 4 -/
def Phi (v : Triple) : ℤ :=
  if v.2.1%4=0 ∧ v.2.2%4=0 then (if (v.2.1+v.2.2)%8=0 then 1 else -1) else 0
def gP (v : Triple) : ℤ := (if (v.2.1-v.2.2)%8=0 then 1 else 0) - (if (v.2.1-v.2.2)%8=4 then 1 else 0)

variable {s : Finset Triple} {N : ℕ}

lemma sum_reflect (hs : ∀ v, v∈s ↔ normSq v=(N:ℤ)) (ρ : Triple → Triple) (hρ : ∀ v, ρ (ρ v)=v)
    (hn : ∀ v, normSq (ρ v)=normSq v) (p q : Triple → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ v∈s, p (ρ v) ↔ q v) (f : Triple → ℤ) (hf : ∀ v∈s, q v → f (ρ v)=f v) :
    ∑ v∈s.filter q, f v=∑ v∈s.filter p, f v := by
  have hm : ∀ v, v∈s → ρ v∈s := fun v h => (hs _).mpr ((hn v).trans ((hs v).mp h))
  apply sum_nbij' ρ ρ
  · intro v hv
    rw [mem_filter] at hv ⊢
    exact ⟨hm v hv.1, (hpq v hv.1).mpr hv.2⟩
  · intro v hv
    rw [mem_filter] at hv ⊢
    refine ⟨hm v hv.1, ?_⟩
    have := hpq (ρ v) (hm v hv.1)
    rw [hρ] at this
    exact this.mp hv.2
  · intro v _; exact hρ v
  · intro v _; exact hρ v
  · intro v hv
    rw [mem_filter] at hv
    exact (hf v hv.1 hv.2).symm

/-- One representative per class: the points with odd positive first coordinate are twice the representatives. -/
theorem card_rep (hs : ∀ v, v∈s ↔ normSq v=(N:ℤ)) (hns : ∀ x : ℤ, x^2≠(N:ℤ)) :
    2*(s.filter isRep).card=(s.filter (fun v => Odd v.1 ∧ 0<v.1)).card := by
  have hsplit : (s.filter (fun v => Odd v.1 ∧ 0<v.1)).card =
      (s.filter isRep).card + (s.filter (fun v => (Odd v.1 ∧ 0<v.1) ∧ ¬(0<v.2.1 ∨ (v.2.1=0 ∧ 0<v.2.2)))).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext v
      simp only [mem_filter, mem_union, isRep]
      tauto
    · rw [disjoint_filter]
      intro v _ h1 h2
      exact h2.2 h1.2.2
  have hrefl := sum_reflect hs (fun v => (v.1,-v.2.1,-v.2.2)) (by intro v; simp) (by intro v; simp [normSq])
    (fun v => (Odd v.1 ∧ 0<v.1) ∧ ¬(0<v.2.1 ∨ (v.2.1=0 ∧ 0<v.2.2))) isRep (by
      intro v hv
      have hne : ¬(v.2.1=0 ∧ v.2.2=0) := by
        rintro ⟨h1, h2⟩
        have := (hs v).mp hv
        simp only [normSq, h1, h2] at this
        exact hns v.1 (by linarith)
      simp only [isRep]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1.1, h1.2, ?_⟩
        by_contra hc
        apply hne
        constructor <;> omega
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        omega) (fun _ => 1) (fun _ _ _ => rfl)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hrefl
  have : (s.filter isRep).card = (s.filter (fun v => (Odd v.1 ∧ 0<v.1) ∧ ¬(0<v.2.1 ∨ (v.2.1=0 ∧ 0<v.2.2)))).card := by
    exact_mod_cast hrefl
  omega

lemma sum_reflect_all (hs : ∀ v, v∈s ↔ normSq v=(N:ℤ)) (ρ : Triple → Triple) (hρ : ∀ v, ρ (ρ v)=v)
    (hn : ∀ v, normSq (ρ v)=normSq v) (f : Triple → ℤ) : ∑ v∈s, f (ρ v)=∑ v∈s, f v := by
  have hm : ∀ v, v∈s → ρ v∈s := fun v h => (hs _).mpr ((hn v).trans ((hs v).mp h))
  exact sum_nbij' ρ ρ (fun v hv => hm v hv) (fun v hv => hm v hv) (fun v _ => hρ v) (fun v _ => hρ v)
    (fun v _ => rfl)

lemma flip_iff (hs : ∀ v, v∈s ↔ normSq v=(N:ℤ)) (hns : ∀ x : ℤ, x^2≠(N:ℤ)) (v : Triple) (hv : v∈s) :
    ((Odd v.1 ∧ 0<v.1) ∧ ¬(0< -v.2.1 ∨ (-v.2.1=0 ∧ 0< -v.2.2))) ↔ isRep v := by
  have hne : ¬(v.2.1=0 ∧ v.2.2=0) := by
    rintro ⟨h1, h2⟩
    have := (hs v).mp hv
    simp only [normSq, h1, h2] at this
    exact hns v.1 (by linarith)
  simp only [isRep]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.1, h1.2, ?_⟩
    by_contra hc
    apply hne
    constructor <;> omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    omega

lemma Phi_flip (v : Triple) : Phi (v.1,-v.2.1,-v.2.2)=Phi v := by
  simp only [Phi]
  split_ifs <;> omega

/-- The signed count P is four times the sum of Φ over the representatives. -/
theorem period_eq (hs : ∀ v, v∈s ↔ normSq v=(N:ℤ)) (h8 : N%8=1) (hns : ∀ x : ℤ, x^2≠(N:ℤ)) :
    4*∑ v∈s.filter isRep, Phi v=
      ((s.filter (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ)-(s.filter (fun v => (v.2.1-v.2.2)%8=4)).card := by
  have hP : ((s.filter (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ)-(s.filter (fun v => (v.2.1-v.2.2)%8=4)).card=
      ∑ v∈s, gP v := by
    rw [card_filter, card_filter]
    push_cast
    rw [← sum_sub_distrib]
    rfl
  have pt : ∀ v∈s, gP v+gP (v.1,v.2.1,-v.2.2)=2*(if v.1%2=1 then Phi v else 0) := by
    intro v hv
    have hp := parity h8 ((hs v).mp hv)
    simp only [gP, Phi]
    rcases Int.emod_two_eq_zero_or_one v.1 with h | h
    · have h2 := hp.2 h
      split_ifs <;> omega
    · have h1 := hp.1 h
      split_ifs <;> omega
  have hι := sum_reflect_all hs (fun v => (v.1,v.2.1,-v.2.2)) (by intro v; simp) (by intro v; simp [normSq]) gP
  have h2 : ∑ v∈s, gP v=∑ v∈s, (if v.1%2=1 then Phi v else 0) := by
    have e : ∑ v∈s, (gP v+gP (v.1,v.2.1,-v.2.2))=∑ v∈s, 2*(if v.1%2=1 then Phi v else 0) :=
      sum_congr rfl pt
    rw [sum_add_distrib, hι, ← mul_sum] at e
    linarith
  have h3 : ∑ v∈s, (if v.1%2=1 then Phi v else 0)=∑ v∈s.filter (fun v => v.1%2=1), Phi v := by
    rw [sum_filter]
  -- split by the sign of the first coordinate
  have h4 : ∑ v∈s.filter (fun v => v.1%2=1), Phi v=
      ∑ v∈s.filter (fun v => Odd v.1 ∧ 0<v.1), Phi v+∑ v∈s.filter (fun v => Odd v.1 ∧ ¬0<v.1), Phi v := by
    rw [← sum_filter_add_sum_filter_not (s.filter (fun v => v.1%2=1)) (fun v => 0<v.1), filter_filter,
      filter_filter]
    simp only [Int.odd_iff]
  have h5 : ∑ v∈s.filter (fun v => Odd v.1 ∧ ¬0<v.1), Phi v=∑ v∈s.filter (fun v => Odd v.1 ∧ 0<v.1), Phi v :=
    sum_reflect hs (fun v => (-v.1,v.2.1,v.2.2)) (by intro v; simp) (by intro v; simp [normSq])
      (fun v => Odd v.1 ∧ 0<v.1) (fun v => Odd v.1 ∧ ¬0<v.1) (by
        intro v _
        simp only [Int.odd_iff]
        constructor <;> rintro ⟨a, b⟩ <;> constructor <;> omega) Phi (fun _ _ _ => rfl)
  have h6 : ∑ v∈s.filter (fun v => Odd v.1 ∧ 0<v.1), Phi v=
      ∑ v∈s.filter isRep, Phi v+
        ∑ v∈s.filter (fun v => (Odd v.1 ∧ 0<v.1) ∧ ¬(0<v.2.1 ∨ (v.2.1=0 ∧ 0<v.2.2))), Phi v := by
    rw [← sum_filter_add_sum_filter_not (s.filter (fun v => Odd v.1 ∧ 0<v.1))
      (fun v => 0<v.2.1 ∨ (v.2.1=0 ∧ 0<v.2.2)), filter_filter, filter_filter]
    congr 2
    ext v
    simp only [mem_filter, isRep, and_assoc]
  have h7 : ∑ v∈s.filter (fun v => (Odd v.1 ∧ 0<v.1) ∧ ¬(0<v.2.1 ∨ (v.2.1=0 ∧ 0<v.2.2))), Phi v=
      ∑ v∈s.filter isRep, Phi v := by
    refine (sum_reflect hs (fun v => (v.1,-v.2.1,-v.2.2)) (by intro v; simp) (by intro v; simp [normSq])
      (fun v => (Odd v.1 ∧ 0<v.1) ∧ ¬(0<v.2.1 ∨ (v.2.1=0 ∧ 0<v.2.2))) isRep
      (fun v hv => flip_iff hs hns v hv) Phi (fun v _ _ => Phi_flip v)).symm
  rw [hP, h2, h3, h4, h5, h6, h7]
  ring


lemma not_square {N : ℕ} (hs : Squarefree N) (h1 : 1<N) (x : ℤ) : x^2≠(N:ℤ) := by
  intro h
  have hN : N=x.natAbs*x.natAbs := by
    have : ((x.natAbs*x.natAbs : ℕ):ℤ)=(N:ℤ) := by
      rw [Nat.cast_mul, Int.natAbs_mul_self']; linarith [h, sq x]
    exact_mod_cast this.symm
  have hu := hs x.natAbs ⟨1, by rw [mul_one]; exact hN⟩
  rw [Nat.isUnit_iff] at hu
  rw [hu] at hN
  omega

/-- (a) the public mass is twice the number of representatives -/
theorem mass_eq (N : ℕ) (hs : Squarefree N) (h1 : 1<N) :
    2*(representatives N).card=((shell N).filter (fun v => Odd v.1 ∧ 0<v.1)).card :=
  card_rep (fun _ => mem_shell) (not_square hs h1)

/-- (b) the signed count of H2 is four times the sum of Phi over the representatives -/
theorem phi_sum (N : ℕ) (hs : Squarefree N) (h8 : N%8=1) (h1 : 1<N) :
    4*∑ v∈representatives N, Phi v=
      (((shell N).filter (fun v => (v.2.1-v.2.2)%8=0)).card:ℤ)-((shell N).filter (fun v => (v.2.1-v.2.2)%8=4)).card :=
  period_eq (fun _ => mem_shell) h8 (not_square hs h1)

/-- (c) an odd function of the last coordinate that is even under (v₁,−v₂,−v₃) sums to zero -/
theorem odd_sum (N : ℕ) (F : Triple → ℤ)
    (hodd : ∀ v : Triple, F (v.1,v.2.1,-v.2.2)= -F v) (heven : ∀ v : Triple, F (v.1,-v.2.1,-v.2.2)=F v) :
    ∑ v∈representatives N, F v=0 := by
  have hz : ∀ v : Triple, v.2.1=0 → F v=0 := by
    intro v h0
    have h1 := hodd v
    have h2 := heven v
    have e : (v.1,-v.2.1,-v.2.2)=(v.1,v.2.1,-v.2.2) := by rw [h0]; simp
    rw [e, h1] at h2
    linarith
  have hz3 : ∀ v : Triple, v.2.2=0 → F v=0 := by
    intro v h0
    have h1 := hodd v
    have e : (v.1,v.2.1,-v.2.2)=v := by
      obtain ⟨x,y,z⟩ := v
      change z=0 at h0
      subst h0
      simp
    rw [e] at h1
    linarith
  apply sum_involution (fun v _ => if 0<v.2.1 then (v.1,v.2.1,-v.2.2) else v)
  · intro v hv
    by_cases hc : 0<v.2.1
    · rw [if_pos hc, hodd]; ring
    · rw [if_neg hc]
      have hr := (mem_filter.mp hv).2
      have h0 : v.2.1=0 := by
        rcases hr.2.2 with h | h
        · exact absurd h hc
        · exact h.1
      rw [hz v h0]; ring
  · intro v hv hne
    by_cases hc : 0<v.2.1
    · rw [if_pos hc]
      intro heq
      have h3 : -v.2.2=v.2.2 := congrArg (fun t : Triple => t.2.2) heq
      exact hne (hz3 v (by omega))
    · have hr := (mem_filter.mp hv).2
      have h0 : v.2.1=0 := by
        rcases hr.2.2 with h | h
        · exact absurd h hc
        · exact h.1
      exact absurd (hz v h0) hne
  · intro v hv
    by_cases hc : 0<v.2.1
    · simp [hc]
    · simp [hc]
  · intro v hv
    by_cases hc : 0<v.2.1
    · rw [if_pos hc]
      have hm := mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_shell.mpr ?_, hm.2.1, hm.2.2.1, Or.inl hc⟩
      have := mem_shell.mp hm.1
      simpa [normSq] using this
    · rw [if_neg hc]; exact hv

end TunnellSphere
