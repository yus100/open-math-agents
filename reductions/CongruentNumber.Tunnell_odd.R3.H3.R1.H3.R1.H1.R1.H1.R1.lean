import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1
import Mathlib

/-!
The statement is a conjunction of two lemmas that are proved separately; this step only splits it.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1_H1_R1
section
open NumberField IsDedekindDomain
open scoped Classical NumberField
def H1 : Prop :=
  ∀(K:Type)[Field K][ValuativeRel K][TopologicalSpace K][IsNonarchimedeanLocalField K]
   (L:Type)[Field L][Algebra K L][FiniteDimensional K L](Y:Type)[Field Y][Algebra L Y]
   [FiniteDimensional L Y][IsGalois L Y][IsCyclic Gal(Y/L)],
   Nat.card (Lˣ ⧸ (Units.map (Algebra.norm L (S:=Y))).range)=Module.finrank L Y

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1_H1_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical
def H2 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
  let L := w.adicCompletion F
  ∃ p : HeightOneSpectrum (𝓞 ℚ), ∃ i : p.adicCompletion ℚ →+* L,
    Continuous i ∧ (letI := i.toAlgebra; FiniteDimensional (p.adicCompletion ℚ) L) ∧
    ∀ (d : L ≃+* L), (∀ z : L, Valued.v (d z) = Valued.v z) →
      ∀ z : p.adicCompletion ℚ, d (i z) = i z
  ) ∧
  (∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let G := Gal(Ω/k)
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)], let Q := U H ⧸ M H J
    ∃ f : B H →+ Additive Q, Function.Surjective f ∧
      (∀ a, f a = 0 ↔ ∃ b : B J, ∑ᶠ q : Q, A.ρ q.out.val b.val = a.val) ∧
      ∀ s : G, (U H).map (MulAut.conj s) = U H → (U J).map (MulAut.conj s) = U J →
        ∀ (x y : B H) (a b : U H), y.val = A.ρ s x.val → b.val = s * a.val * s⁻¹ →
        f x = Additive.ofMul (a : Q) → f y = Additive.ofMul (b : Q)) →
  ∀ (L Y : Type) [Field L] [Algebra k L] [FiniteDimensional k L]
    [Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsAbelianGalois L Y]
    [Algebra k Y] [IsScalarTower k L Y],
    ∃ f : Lˣ →* Gal(Y/L), Function.Surjective f ∧
      f.ker = (Units.map (Algebra.norm L (S := Y))).range ∧
      ∀ (d : Gal(L/k)) (s : Gal(Y/k)), (∀ z : L, s (algebraMap L Y z) = algebraMap L Y (d z)) →
        ∀ (u : Lˣ) (z : Y), s (f u z) = f (Units.map d.toMonoidHom u) (s z)
  )

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1_H1_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1.H1 :=
  fun h1 h2 =>
    ⟨h1, h2⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H3_R1_H1_R1_H1_R1
