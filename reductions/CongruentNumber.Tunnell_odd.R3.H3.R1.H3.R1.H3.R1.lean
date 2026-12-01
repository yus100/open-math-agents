import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1
import Mathlib

/-!
The statement is a conjunction of two lemmas that are proved separately; this step only splits it.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H3_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical
def H1 : Prop :=
  (∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let G := Gal(Ω/k)
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∃ (d : G →* Multiplicative Z) (v : B T →+ Z), Continuous d ∧ Function.Surjective d ∧
    (∀ m : ℤ, (m : Z) ∈ v.range) ∧
    (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) ∧
    ∀ (H : S) [(U H).FiniteIndex] (z : Z),
      (∃ a : B T, (∃ b : B H, ∑ᶠ q : U T ⧸ (U H).subgroupOf (U T), A.ρ q.out.val b.val = a.val) ∧ v a = z) ↔
      ∃ a, ((U H).map d).index • v a = z
  ) ∧
  ((∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (Y : Type) [Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsGalois L Y] [IsCyclic Gal(Y/L)],
    Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S := Y))).range) = Module.finrank L Y) →
  ∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let S := ClosedSubgroup Gal(Ω/k)
  let U := fun H : S => H.toSubgroup
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [((U J).subgroupOf (U H)).Normal]
    [Fintype (U H ⧸ (U J).subgroupOf (U H))] [IsCyclic (U H ⧸ (U J).subgroupOf (U H))],
    let P := (Rep.res (U H).subtype A).quotientToInvariants ((U J).subgroupOf (U H))
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ (U J).subgroupOf (U H)) ∧
      Subsingleton (tateCohomology P (-1))
  )

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H3_R1
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
def H2 : Prop :=
  ∀ (O:Type) [CommRing O] [IsDomain O] [HenselianLocalRing O] (p:ℕ),p.Prime →
  Nonempty (ResidueField O≃+*ZMod p) →
  ∀ (s:O) (u:Oˣ),maximalIdeal O=Ideal.span {s} → (u:O)*s^(p-1)=(p:O) → residue O (u:O)≠ -1 →
  ∀t:O,maximalIdeal O=Ideal.span {t} → ∀c:O,∃y:O,(1+t*y)^p=1+t^p*c

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H3_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1.H3 :=
  fun h1 h2 =>
    ⟨h1, h2⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H3_R1
