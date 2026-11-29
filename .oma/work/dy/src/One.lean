/- TunnellDyadicOne: finite tables for the level order at 2, class N ≡ 1 mod 8 (statements S1 to S4) -/
section
namespace TunnellDyadicOne
open TunnellHurwitzFour TunnellShell TunnellToricSign TunnellTwoProjectionTransport TunnellBrandtDoubleCoset Finset
/- S1 -/
def orderUnits : Finset H4 := univ.filter fun x => x.2.2.1=0 ∧ x.2.2.2=0 ∧ (x.1.val+x.2.1.val)%2=1
set_option maxRecDepth 100000 in
lemma order_card : orderUnits.card=8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma order_units : ∀ a∈orderUnits, a∈units := by decide +kernel
set_option maxRecDepth 100000 in
lemma order_nr : ∀ a∈orderUnits, nr a=1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma order_closed : ∀ a∈orderUnits, ∀ b∈orderUnits, prod a b∈orderUnits := by decide +kernel
set_option maxRecDepth 100000 in
lemma order_inverse : ∀ a∈orderUnits, ∃ b∈orderUnits, prod a b=e ∧ prod b a=e := by decide +kernel
set_option maxRecDepth 100000 in
lemma order_bar : ∀ a∈orderUnits, bar a∈orderUnits := by decide +kernel
set_option maxRecDepth 100000 in
lemma order_iff : ∀ t∈units, (t.2.2.1=0 ∧ t.2.2.2=0 ↔ t∈orderUnits) := by decide +kernel
lemma coset_action (u : H4) (hu : u∈orderUnits) (x : H4) :
    (prod (bar u) x∈orderUnits ↔ x∈orderUnits) ∧ (prod x u∈orderUnits ↔ x∈orderUnits) := by
  obtain ⟨v,hv,e,_⟩ := order_inverse u hu
  obtain ⟨w,hw,_,e'⟩ := order_inverse (bar u) (order_bar u hu)
  constructor
  · refine ⟨fun h => ?_,order_closed _ (order_bar u hu) _⟩
    have H := order_closed _ hw _ h
    rwa [←hmul_assoc,e',one_mul4] at H
  · refine ⟨fun h => ?_,fun h => order_closed _ h _ hu⟩
    have H := order_closed _ h _ hv
    rwa [hmul_assoc,e,mul_one4] at H
/- S2 -/
def crit {R : Type*} [CommRing R] (v q : H R) : H R := prod ((1,0,0,0)+v) (q+prod (prod v q) v)
lemma linear_crit {R : Type*} [CommRing R] (s : H R) (a b c d : R) :
    crit s (a,b,c,d)=a • crit s (1,0,0,0)+b • crit s (0,1,0,0)+c • crit s (0,0,1,0)+d • crit s (0,0,0,1) := by
  rcases s with ⟨s,t,u,v⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals dsimp [crit,prod]; ring
set_option maxRecDepth 100000 in
lemma crit_table : ∀ x : Z8, x.val%2=1 → ∀ k l : ZMod 2,
    let A := crit (TunnellRamifiedTwoTable.V x (4*(k.val:Z8)) (4*(l.val:Z8)))
    A (1,0,0,0)=0 ∧ A (0,1,0,0)=0 ∧ ∀ c d : Z8, (c • A (0,0,1,0)+d • A (0,0,0,1)=0 ↔
      TunnellRamifiedTwoTable.four c=0 ∧ TunnellRamifiedTwoTable.four d=0) := by decide +kernel
theorem kernel (q : H Z8) (x : Z8) (hx : x.val%2=1) (k l : ZMod 2) :
    crit (TunnellRamifiedTwoTable.V x (4*(k.val:Z8)) (4*(l.val:Z8))) q=0 ↔
      TunnellRamifiedTwoTable.four q.2.2.1=0 ∧ TunnellRamifiedTwoTable.four q.2.2.2=0 := by
  rcases q with ⟨a,b,c,d⟩
  obtain ⟨h₀,h₁,h₂⟩ := crit_table x hx k l
  rw [linear_crit,h₀,h₁,smul_zero,smul_zero,zero_add,zero_add]
  exact h₂ c d
/- S3 -/
def code : ℕ := 9473421217493707348619427415584657658776136174201174810887438067562336654426219916319581914958601457524558325077439572829294524618756336361169734797885440
def cl (x : H4) : Fin 4 := ⟨code/4^(x.1.val+4*x.2.1.val+16*x.2.2.1.val+64*x.2.2.2.val)%4,Nat.mod_lt _ (by decide)⟩
def rep (i : Fin 4) : H4 := ![(1,0,0,0),(1,0,2,0),(1,0,0,1),(0,0,1,1)] i
lemma rep_cl : ∀ i, rep i∈units ∧ cl (rep i)=i := by decide +kernel
set_option maxRecDepth 100000 in
lemma orbit_rep : ∀ s∈units, ∃ a∈globalUnits, ∃ u∈orderUnits, prod (prod a (rep (cl s))) u=s := by decide +kernel
set_option maxRecDepth 100000 in
lemma orbit_cl : ∀ a∈globalUnits, ∀ u∈orderUnits, ∀ i,
    prod (prod a (rep i)) u∈units ∧ cl (prod (prod a (rep i)) u)=i := by decide +kernel
set_option maxRecDepth 100000 in
lemma cl_norm : ∀ s∈units, (cl s=0 ∨ cl s=1 ↔ nr s=1) := by decide +kernel
set_option maxRecDepth 100000 in
lemma class_card : ∀ i, (units.filter fun s => cl s=i).card=48 := by decide +kernel
set_option maxRecDepth 100000 in
lemma stabilizer : ∀ i j, (globalUnits.filter fun a => prod (prod (bar (rep i)) a) (rep j)∈orderUnits).card=
    if i=j then 4 else 0 := by decide +kernel
end TunnellDyadicOne
end
