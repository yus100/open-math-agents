import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1
import Mathlib

/-!
Local norm reciprocity gives a common automorphism. Scalar extension embeds its field of definition into the global abelian extension, where cyclic intermediate fields detect the identity.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

The intermediate statements of the argument are proved here from the hypotheses below, with the original arguments.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1
section
open Set MeasureTheory
open scoped ComplexConjugate Classical
open NumberField IsDedekindDomain
open scoped NumberField IsMulCommutative
open scoped TensorProduct
def H1 : Prop :=
  (∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let f : ℂ := (4*n:ℕ)
  let a : ℂ := (1+3*(4*n):ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n),
    let b : GaussianInt := ⟨v.1.val,v.2.val⟩
    let m := b.norm.natAbs
    let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
      (if Odd m then jacobiSym n m else 0) else 0
    (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
  ∀ L : ℂ→ℂ, AnalyticOnNhd ℂ L Set.univ → (∀ s : ℝ, 2<s →
    HasProd (fun p : Nat.Primes => if p.val ∣ 2*n then (1:ℂ) else
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      let t : ℤ := (p.val:ℤ)-(Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2=xy.1^3-(n:ZMod p.val)^2*xy.1)).card
      let T : ℂ := (p.val:ℂ)^(-(s:ℂ))
      (1-(t:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → (a^2-a)*L 1=U) ∧
((
(∀ (D : Type) [Field D] [NumberField D] (p : HeightOneSpectrum (𝓞 D)), let k := p.adicCompletion D
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let S := ClosedSubgroup Gal(Ω/k)
  let U := fun H : S => H.toSubgroup
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [((U J).subgroupOf (U H)).Normal]
    [Fintype (U H ⧸ (U J).subgroupOf (U H))] [IsCyclic (U H ⧸ (U J).subgroupOf (U H))],
    let P := (Rep.res (U H).subtype A).quotientToInvariants ((U J).subgroupOf (U H))
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ (U J).subgroupOf (U H)) ∧
      Subsingleton (tateCohomology P (-1))) ∧
  (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y)
))

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open scoped NumberField TensorProduct
def H2 : Prop :=
  (
∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  let T : S := ⟨⊤,isClosed_univ⟩
  let M := fun H J : S => (U J).subgroupOf (U H)
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J : S) (b : A.V) => ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z), let e := fun H : S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  let P := {p : S × S // (U p.1).FiniteIndex ∧ p.2 ≤ p.1 ∧ (M p.1 p.2).Normal ∧ Finite (U p.1 ⧸ M p.1 p.2)}
  let H (p : P) := p.val.1
  let J (p : P) := p.val.2
  letI (p : P) : (M (H p) (J p)).Normal := p.property.2.2.1
  let Q := fun p : P => U (H p) ⧸ M (H p) (J p)
  let W := fun p : P => AddSubgroup.closure {x : B (H p) | ∃ b : B (J p), tr (H p) (J p) b.val = x.val}
  (∀ p : P, ∀ [Fintype (Q p)] [IsCyclic (Q p)],
    let C := (Rep.res (U (H p)).subtype A).quotientToInvariants (M (H p) (J p))
    Nat.card (tateCohomology C 0) = Nat.card (Q p) ∧ Subsingleton (tateCohomology C (-1))) →
  ∃ r : ∀ p : P, Additive (Q p) →+ B (H p) ⧸ W p,
  (∀ (p : P) (t : U (H p)) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B (H p)),
    let l := QuotientGroup.mk' (M (H p) (J p) ⊓ (d.comp (U (H p)).subtype).ker)
    (d t.val).toAdd = e (H p) • ((n : ℕ) : Z) →
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype) →
    tr T F b.val = a.val → v a = (e F : Z) → tr (H p) F b.val = x.val →
    r p (Additive.ofMul (t : Q p)) = x) ∧
  ∀ p : P, IsCyclic (Q p) → Function.Injective (r p)
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open scoped NumberField TensorProduct
def H3 : Prop :=
  (
∀(k:Type) [Field k], let Ω:=SeparableClosure k
  let I:=IntermediateField k Ω
  let G:=Gal(Ω/k)
  let A:=Rep.ofAlgebraAutOnUnits k Ω
  let S:=ClosedSubgroup G
  let U(H:S):=H.toSubgroup
  let T:S:=⟨⊤,isClosed_univ⟩
  let M(H J:S):=(U J).subgroupOf (U H)
  letI:Module ℤ A.V:=A.hV2
  let B(H:S):=(Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr(H J:S)(b:A.V):=∑ᶠ q:U H⧸M H J, A.ρ q.out.val b
  let Z:=(Int.castRingHom (∀ n:ℕ+, ZMod (n:ℕ))).range.topologicalClosure
  ∀(d:G →* Multiplicative Z)(v:B T →+ Z), let e(H:S):=((U H).map d).index
  Continuous d→Function.Surjective d→(∀ m:ℤ, (m:Z) ∈ v.range)→
  (∀(n:ℕ+)(x:B T), (v x).1 n=0→∃ y:B T, (n:ℕ)•v y=v x)→
  (∀(H:S) [(U H).FiniteIndex] (z:Z),
    (∃(a:B T)(b:B H), tr T H b.1=a.1∧v a=z)↔∃ a, e H•v a=z)→
  let P:={p:S × S // (U p.1).FiniteIndex∧p.2 ≤ p.1∧(M p.1 p.2).Normal∧Finite (U p.1⧸M p.1 p.2)}
  let H (p:P):=p.1.1
  let J (p:P):=p.1.2
  let m(p:P):=M (H p) (J p)
  let u(p:P):=U (H p)
  letI (p:P):(m p).Normal:=p.2.2.2.1
  let Q(p:P):=u p⧸m p
  let W(p:P):=AddSubgroup.closure {x:B (H p) | ∃ b:B (J p), tr (H p) (J p) b.1=x.1}
  (∀ p:P, ∀ [Fintype (Q p)][IsCyclic (Q p)],
    let C:=(Rep.res (u p).subtype A).quotientToInvariants (m p)
    Nat.card (tateCohomology C 0)=Nat.card (Q p)∧Subsingleton (tateCohomology C (-1)))→
  ∀ r:∀ p:P, Additive (Q p) →+ B (H p)⧸W p,
  (∀(p:P)(t:u p)(n:ℕ+)(F:S)(b:B F)(a:B T)(x:B (H p)),
    let l:=QuotientGroup.mk' (m p ⊓ (d.comp (u p).subtype).ker)
    (d t.1).toAdd=e (H p)•((n:ℕ):Z)→
    U F=(((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (u p).subtype)→
    tr T F b.1=a.1→v a=(e F:Z)→tr (H p) F b.1=x.1→
    r p (Additive.ofMul (t:Q p))=x)→
  (∀ p:P, IsCyclic (Q p)→Function.Injective (r p))→
  ∀(x:kˣ)(L:I) [FiniteDimensional k L][IsAbelianGalois k L],
    ∃ σ:Gal(L/k), ∀(E:I)(h:E ≤ L) [FiniteDimensional k E][IsAbelianGalois k E],
      (∀ y:E, (σ (IntermediateField.inclusion h y):Ω)=y)↔x ∈ (Units.map (Algebra.norm k (S:=E))).range
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open scoped NumberField TensorProduct
def H4 : Prop :=
  (
∀ (D : Type) [Field D] [NumberField D] (p : HeightOneSpectrum (𝓞 D)), let k := p.adicCompletion D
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
  (
∀ (D N K : Type) [Field D] [Field N] [Field K] [Algebra D N] [Algebra D K]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  let C := SeparableClosure K
  ∀ x : Kˣ,
  (∀ (L : IntermediateField K C) [FiniteDimensional K L] [IsAbelianGalois K L],
    ∃ σ : Gal(L/K), ∀ (E : IntermediateField K C) (h : E ≤ L)
      [FiniteDimensional K E] [IsAbelianGalois K E],
      (∀ y : E, (σ (IntermediateField.inclusion h y) : C) = y) ↔
        x ∈ (Units.map (Algebra.norm K (S := E))).range) →
  (x ∈ (Units.map (Algebra.norm K (S := K ⊗[D] N))).range ↔
    ∀ E : IntermediateField D N, IsCyclic Gal(E/D) →
      x ∈ (Units.map (Algebra.norm K (S := K ⊗[D] E))).range)
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1.G1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative
open scoped NumberField TensorProduct
section


section
end

end

section


section
end

end

section


section
end

end

section


section
end

end

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1.G1

section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open scoped NumberField TensorProduct

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1.G1.I2
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct




theorem deriveCyclicNormWitness : (
(∀ (D : Type) [Field D] [NumberField D] (v : HeightOneSpectrum (𝓞 D)),
  let K := v.adicCompletion D
  let C := SeparableClosure K
  ∀ (x : Kˣ) (L : IntermediateField K C) [FiniteDimensional K L] [IsAbelianGalois K L],
    ∃ σ : Gal(L/K), ∀ (E : IntermediateField K C) (h : E ≤ L)
      [FiniteDimensional K E] [IsAbelianGalois K E],
      (∀ y : E, (σ (IntermediateField.inclusion h y) : C) = y) ↔
        x ∈ (Units.map (Algebra.norm K (S := E))).range) ∧ (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y)
) → (
∀ (D N K : Type) [Field D] [Field N] [Field K] [Algebra D N] [Algebra D K]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  let C := SeparableClosure K
  ∀ x : Kˣ,
  (∀ (L : IntermediateField K C) [FiniteDimensional K L] [IsAbelianGalois K L],
    ∃ σ : Gal(L/K), ∀ (E : IntermediateField K C) (h : E ≤ L)
      [FiniteDimensional K E] [IsAbelianGalois K E],
      (∀ y : E, (σ (IntermediateField.inclusion h y) : C) = y) ↔
        x ∈ (Units.map (Algebra.norm K (S := E))).range) →
  (x ∈ (Units.map (Algebra.norm K (S := K ⊗[D] N))).range ↔
    ∀ E : IntermediateField D N, IsCyclic Gal(E/D) →
      x ∈ (Units.map (Algebra.norm K (S := K ⊗[D] E))).range)
) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
  let V:=v.adicCompletion D
  ∀ x:Vˣ,(∀ (E:IntermediateField D N),IsCyclic Gal(E/D) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]E))).range) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) ∧ (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y))) := by
  intro witness scalar
  refine ⟨?_,witness.2⟩
  intro D N _ _ _ _ _ _ _ v K x
  exact (scalar D N K x (witness.1 D v x)).mpr

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1.G1.I2

end

section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct
open scoped NumberField Classical IsMulCommutative

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1.G1.I1
open NumberField IsDedekindDomain
open scoped NumberField Classical IsMulCommutative





open scoped Classical

set_option maxHeartbeats 2200000 in
theorem deriveCompletionNormWitness : (
∀ (D : Type) [Field D] [NumberField D] (p : HeightOneSpectrum (𝓞 D)), let k := p.adicCompletion D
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
) → (
(∀ (D : Type) [Field D] [NumberField D] (p : HeightOneSpectrum (𝓞 D)), let k := p.adicCompletion D
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let S := ClosedSubgroup Gal(Ω/k)
  let U := fun H : S => H.toSubgroup
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [((U J).subgroupOf (U H)).Normal]
    [Fintype (U H ⧸ (U J).subgroupOf (U H))] [IsCyclic (U H ⧸ (U J).subgroupOf (U H))],
    let P := (Rep.res (U H).subtype A).quotientToInvariants ((U J).subgroupOf (U H))
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ (U J).subgroupOf (U H)) ∧
      Subsingleton (tateCohomology P (-1))) ∧
  (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y)
) → (
∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  let T : S := ⟨⊤,isClosed_univ⟩
  let M := fun H J : S => (U J).subgroupOf (U H)
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J : S) (b : A.V) => ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z), let e := fun H : S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  let P := {p : S × S // (U p.1).FiniteIndex ∧ p.2 ≤ p.1 ∧ (M p.1 p.2).Normal ∧ Finite (U p.1 ⧸ M p.1 p.2)}
  let H (p : P) := p.val.1
  let J (p : P) := p.val.2
  letI (p : P) : (M (H p) (J p)).Normal := p.property.2.2.1
  let Q := fun p : P => U (H p) ⧸ M (H p) (J p)
  let W := fun p : P => AddSubgroup.closure {x : B (H p) | ∃ b : B (J p), tr (H p) (J p) b.val = x.val}
  (∀ p : P, ∀ [Fintype (Q p)] [IsCyclic (Q p)],
    let C := (Rep.res (U (H p)).subtype A).quotientToInvariants (M (H p) (J p))
    Nat.card (tateCohomology C 0) = Nat.card (Q p) ∧ Subsingleton (tateCohomology C (-1))) →
  ∃ r : ∀ p : P, Additive (Q p) →+ B (H p) ⧸ W p,
  (∀ (p : P) (t : U (H p)) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B (H p)),
    let l := QuotientGroup.mk' (M (H p) (J p) ⊓ (d.comp (U (H p)).subtype).ker)
    (d t.val).toAdd = e (H p) • ((n : ℕ) : Z) →
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype) →
    tr T F b.val = a.val → v a = (e F : Z) → tr (H p) F b.val = x.val →
    r p (Additive.ofMul (t : Q p)) = x) ∧
  ∀ p : P, IsCyclic (Q p) → Function.Injective (r p)
) → (
∀(k:Type) [Field k], let Ω:=SeparableClosure k
  let I:=IntermediateField k Ω
  let G:=Gal(Ω/k)
  let A:=Rep.ofAlgebraAutOnUnits k Ω
  let S:=ClosedSubgroup G
  let U(H:S):=H.toSubgroup
  let T:S:=⟨⊤,isClosed_univ⟩
  let M(H J:S):=(U J).subgroupOf (U H)
  letI:Module ℤ A.V:=A.hV2
  let B(H:S):=(Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr(H J:S)(b:A.V):=∑ᶠ q:U H⧸M H J, A.ρ q.out.val b
  let Z:=(Int.castRingHom (∀ n:ℕ+, ZMod (n:ℕ))).range.topologicalClosure
  ∀(d:G →* Multiplicative Z)(v:B T →+ Z), let e(H:S):=((U H).map d).index
  Continuous d→Function.Surjective d→(∀ m:ℤ, (m:Z) ∈ v.range)→
  (∀(n:ℕ+)(x:B T), (v x).1 n=0→∃ y:B T, (n:ℕ)•v y=v x)→
  (∀(H:S) [(U H).FiniteIndex] (z:Z),
    (∃(a:B T)(b:B H), tr T H b.1=a.1∧v a=z)↔∃ a, e H•v a=z)→
  let P:={p:S × S // (U p.1).FiniteIndex∧p.2 ≤ p.1∧(M p.1 p.2).Normal∧Finite (U p.1⧸M p.1 p.2)}
  let H (p:P):=p.1.1
  let J (p:P):=p.1.2
  let m(p:P):=M (H p) (J p)
  let u(p:P):=U (H p)
  letI (p:P):(m p).Normal:=p.2.2.2.1
  let Q(p:P):=u p⧸m p
  let W(p:P):=AddSubgroup.closure {x:B (H p) | ∃ b:B (J p), tr (H p) (J p) b.1=x.1}
  (∀ p:P, ∀ [Fintype (Q p)][IsCyclic (Q p)],
    let C:=(Rep.res (u p).subtype A).quotientToInvariants (m p)
    Nat.card (tateCohomology C 0)=Nat.card (Q p)∧Subsingleton (tateCohomology C (-1)))→
  ∀ r:∀ p:P, Additive (Q p) →+ B (H p)⧸W p,
  (∀(p:P)(t:u p)(n:ℕ+)(F:S)(b:B F)(a:B T)(x:B (H p)),
    let l:=QuotientGroup.mk' (m p ⊓ (d.comp (u p).subtype).ker)
    (d t.1).toAdd=e (H p)•((n:ℕ):Z)→
    U F=(((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (u p).subtype)→
    tr T F b.1=a.1→v a=(e F:Z)→tr (H p) F b.1=x.1→
    r p (Additive.ofMul (t:Q p))=x)→
  (∀ p:P, IsCyclic (Q p)→Function.Injective (r p))→
  ∀(x:kˣ)(L:I) [FiniteDimensional k L][IsAbelianGalois k L],
    ∃ σ:Gal(L/k), ∀(E:I)(h:E ≤ L) [FiniteDimensional k E][IsAbelianGalois k E],
      (∀ y:E, (σ (IntermediateField.inclusion h y):Ω)=y)↔x ∈ (Units.map (Algebra.norm k (S:=E))).range
) → (
(∀ (D : Type) [Field D] [NumberField D] (v : HeightOneSpectrum (𝓞 D)),
  let K := v.adicCompletion D
  let C := SeparableClosure K
  ∀ (x : Kˣ) (L : IntermediateField K C) [FiniteDimensional K L] [IsAbelianGalois K L],
    ∃ σ : Gal(L/K), ∀ (E : IntermediateField K C) (h : E ≤ L)
      [FiniteDimensional K E] [IsAbelianGalois K E],
      (∀ y : E, (σ (IntermediateField.inclusion h y) : C) = y) ↔
        x ∈ (Units.map (Algebra.norm K (S := E))).range) ∧ (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y)
) := by
  intro values joint formation test
  refine ⟨?_,joint.2⟩
  have tate := joint.1
  intro F _ _ p k Ω x L _ _
  let G := Gal(Ω/k)
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let S := ClosedSubgroup G
  let U (H : S) := H.toSubgroup
  let M (H J : S) := (U J).subgroupOf (U H)
  let P := {z : S × S // (U z.1).FiniteIndex ∧ z.2 ≤ z.1 ∧ (M z.1 z.2).Normal ∧ Finite (U z.1 ⧸ M z.1 z.2)}
  letI (z : P) : (M z.val.1 z.val.2).Normal := z.property.2.2.1
  have obg_1 := values F p
  obtain ⟨d,v,hd,ds,vi,vd,vr⟩ := obg_1
  let cf (z : P) [ft : Fintype (U z.val.1 ⧸ M z.val.1 z.val.2)] [cc : IsCyclic (U z.val.1 ⧸ M z.val.1 z.val.2)] :=
    letI : (U z.val.1).FiniteIndex := z.property.1
    tate F p z.val.1 z.val.2 z.property.2.1
  have normed := formation (ProfiniteGrp.of G) A d v hd ds vi vd (fun H _ z => by
    constructor
    · rintro ⟨a,b,hb,ha⟩
      exact (vr H z).mp ⟨a,⟨b,hb⟩,ha⟩
    · intro hz
      have obg_2 := (vr H z).mpr hz
      obtain ⟨a,⟨b,hb⟩,ha⟩ := obg_2
      exact ⟨a,b,hb,ha⟩) cf
  obtain ⟨r,hr,hi⟩ := normed
  exact test k d v hd ds vi vd (fun H _ z => by
    constructor
    · rintro ⟨a,b,hb,ha⟩
      exact (vr H z).mp ⟨a,⟨b,hb⟩,ha⟩
    · intro hz
      have obg_3 := (vr H z).mpr hz
      obtain ⟨a,⟨b,hb⟩,ha⟩ := obg_3
      exact ⟨a,b,hb,ha⟩) cf r hr hi x L

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1.G1.I1

end

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1.G1
section
set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1 : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
  (
(∀ (D : Type) [Field D] [NumberField D] (p : HeightOneSpectrum (𝓞 D)), let k := p.adicCompletion D
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let S := ClosedSubgroup Gal(Ω/k)
  let U := fun H : S => H.toSubgroup
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [((U J).subgroupOf (U H)).Normal]
    [Fintype (U H ⧸ (U J).subgroupOf (U H))] [IsCyclic (U H ⧸ (U J).subgroupOf (U H))],
    let P := (Rep.res (U H).subtype A).quotientToInvariants ((U J).subgroupOf (U H))
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ (U J).subgroupOf (U H)) ∧
      Subsingleton (tateCohomology P (-1))) ∧
  (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
  (
∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  let T : S := ⟨⊤,isClosed_univ⟩
  let M := fun H J : S => (U J).subgroupOf (U H)
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J : S) (b : A.V) => ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z), let e := fun H : S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  let P := {p : S × S // (U p.1).FiniteIndex ∧ p.2 ≤ p.1 ∧ (M p.1 p.2).Normal ∧ Finite (U p.1 ⧸ M p.1 p.2)}
  let H (p : P) := p.val.1
  let J (p : P) := p.val.2
  letI (p : P) : (M (H p) (J p)).Normal := p.property.2.2.1
  let Q := fun p : P => U (H p) ⧸ M (H p) (J p)
  let W := fun p : P => AddSubgroup.closure {x : B (H p) | ∃ b : B (J p), tr (H p) (J p) b.val = x.val}
  (∀ p : P, ∀ [Fintype (Q p)] [IsCyclic (Q p)],
    let C := (Rep.res (U (H p)).subtype A).quotientToInvariants (M (H p) (J p))
    Nat.card (tateCohomology C 0) = Nat.card (Q p) ∧ Subsingleton (tateCohomology C (-1))) →
  ∃ r : ∀ p : P, Additive (Q p) →+ B (H p) ⧸ W p,
  (∀ (p : P) (t : U (H p)) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B (H p)),
    let l := QuotientGroup.mk' (M (H p) (J p) ⊓ (d.comp (U (H p)).subtype).ker)
    (d t.val).toAdd = e (H p) • ((n : ℕ) : Z) →
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype) →
    tr T F b.val = a.val → v a = (e F : Z) → tr (H p) F b.val = x.val →
    r p (Additive.ofMul (t : Q p)) = x) ∧
  ∀ p : P, IsCyclic (Q p) → Function.Injective (r p)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
  (
∀(k:Type) [Field k], let Ω:=SeparableClosure k
  let I:=IntermediateField k Ω
  let G:=Gal(Ω/k)
  let A:=Rep.ofAlgebraAutOnUnits k Ω
  let S:=ClosedSubgroup G
  let U(H:S):=H.toSubgroup
  let T:S:=⟨⊤,isClosed_univ⟩
  let M(H J:S):=(U J).subgroupOf (U H)
  letI:Module ℤ A.V:=A.hV2
  let B(H:S):=(Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr(H J:S)(b:A.V):=∑ᶠ q:U H⧸M H J, A.ρ q.out.val b
  let Z:=(Int.castRingHom (∀ n:ℕ+, ZMod (n:ℕ))).range.topologicalClosure
  ∀(d:G →* Multiplicative Z)(v:B T →+ Z), let e(H:S):=((U H).map d).index
  Continuous d→Function.Surjective d→(∀ m:ℤ, (m:Z) ∈ v.range)→
  (∀(n:ℕ+)(x:B T), (v x).1 n=0→∃ y:B T, (n:ℕ)•v y=v x)→
  (∀(H:S) [(U H).FiniteIndex] (z:Z),
    (∃(a:B T)(b:B H), tr T H b.1=a.1∧v a=z)↔∃ a, e H•v a=z)→
  let P:={p:S × S // (U p.1).FiniteIndex∧p.2 ≤ p.1∧(M p.1 p.2).Normal∧Finite (U p.1⧸M p.1 p.2)}
  let H (p:P):=p.1.1
  let J (p:P):=p.1.2
  let m(p:P):=M (H p) (J p)
  let u(p:P):=U (H p)
  letI (p:P):(m p).Normal:=p.2.2.2.1
  let Q(p:P):=u p⧸m p
  let W(p:P):=AddSubgroup.closure {x:B (H p) | ∃ b:B (J p), tr (H p) (J p) b.1=x.1}
  (∀ p:P, ∀ [Fintype (Q p)][IsCyclic (Q p)],
    let C:=(Rep.res (u p).subtype A).quotientToInvariants (m p)
    Nat.card (tateCohomology C 0)=Nat.card (Q p)∧Subsingleton (tateCohomology C (-1)))→
  ∀ r:∀ p:P, Additive (Q p) →+ B (H p)⧸W p,
  (∀(p:P)(t:u p)(n:ℕ+)(F:S)(b:B F)(a:B T)(x:B (H p)),
    let l:=QuotientGroup.mk' (m p ⊓ (d.comp (u p).subtype).ker)
    (d t.1).toAdd=e (H p)•((n:ℕ):Z)→
    U F=(((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (u p).subtype)→
    tr T F b.1=a.1→v a=(e F:Z)→tr (H p) F b.1=x.1→
    r p (Additive.ofMul (t:Q p))=x)→
  (∀ p:P, IsCyclic (Q p)→Function.Injective (r p))→
  ∀(x:kˣ)(L:I) [FiniteDimensional k L][IsAbelianGalois k L],
    ∃ σ:Gal(L/k), ∀(E:I)(h:E ≤ L) [FiniteDimensional k E][IsAbelianGalois k E],
      (∀ y:E, (σ (IntermediateField.inclusion h y):Ω)=y)↔x ∈ (Units.map (Algebra.norm k (S:=E))).range
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
  (
∀ (D : Type) [Field D] [NumberField D] (p : HeightOneSpectrum (𝓞 D)), let k := p.adicCompletion D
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
  (
∀ (D N K : Type) [Field D] [Field N] [Field K] [Algebra D N] [Algebra D K]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  let C := SeparableClosure K
  ∀ x : Kˣ,
  (∀ (L : IntermediateField K C) [FiniteDimensional K L] [IsAbelianGalois K L],
    ∃ σ : Gal(L/K), ∀ (E : IntermediateField K C) (h : E ≤ L)
      [FiniteDimensional K E] [IsAbelianGalois K E],
      (∀ y : E, (σ (IntermediateField.inclusion h y) : C) = y) ↔
        x ∈ (Units.map (Algebra.norm K (S := E))).range) →
  (x ∈ (Units.map (Algebra.norm K (S := K ⊗[D] N))).range ↔
    ∀ E : IntermediateField D N, IsCyclic Gal(E/D) →
      x ∈ (Units.map (Algebra.norm K (S := K ⊗[D] E))).range)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
  let V:=v.adicCompletion D
  ∀ x:Vˣ,(∀ (E:IntermediateField D N),IsCyclic Gal(E/D) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]E))).range) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) ∧ (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y))) :=
  fun v1 v2 v3 v4 =>
    (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1.G1.I2.deriveCyclicNormWitness (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1.G1.I1.deriveCompletionNormWitness v4.1 v1 v2 v3) v4.2)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1.G1

set_option maxHeartbeats 4000000 in
theorem glue : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
  (
(∀ (D : Type) [Field D] [NumberField D] (p : HeightOneSpectrum (𝓞 D)), let k := p.adicCompletion D
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let S := ClosedSubgroup Gal(Ω/k)
  let U := fun H : S => H.toSubgroup
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [((U J).subgroupOf (U H)).Normal]
    [Fintype (U H ⧸ (U J).subgroupOf (U H))] [IsCyclic (U H ⧸ (U J).subgroupOf (U H))],
    let P := (Rep.res (U H).subtype A).quotientToInvariants ((U J).subgroupOf (U H))
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ (U J).subgroupOf (U H)) ∧
      Subsingleton (tateCohomology P (-1))) ∧
  (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
  (
∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  let T : S := ⟨⊤,isClosed_univ⟩
  let M := fun H J : S => (U J).subgroupOf (U H)
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J : S) (b : A.V) => ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z), let e := fun H : S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  let P := {p : S × S // (U p.1).FiniteIndex ∧ p.2 ≤ p.1 ∧ (M p.1 p.2).Normal ∧ Finite (U p.1 ⧸ M p.1 p.2)}
  let H (p : P) := p.val.1
  let J (p : P) := p.val.2
  letI (p : P) : (M (H p) (J p)).Normal := p.property.2.2.1
  let Q := fun p : P => U (H p) ⧸ M (H p) (J p)
  let W := fun p : P => AddSubgroup.closure {x : B (H p) | ∃ b : B (J p), tr (H p) (J p) b.val = x.val}
  (∀ p : P, ∀ [Fintype (Q p)] [IsCyclic (Q p)],
    let C := (Rep.res (U (H p)).subtype A).quotientToInvariants (M (H p) (J p))
    Nat.card (tateCohomology C 0) = Nat.card (Q p) ∧ Subsingleton (tateCohomology C (-1))) →
  ∃ r : ∀ p : P, Additive (Q p) →+ B (H p) ⧸ W p,
  (∀ (p : P) (t : U (H p)) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B (H p)),
    let l := QuotientGroup.mk' (M (H p) (J p) ⊓ (d.comp (U (H p)).subtype).ker)
    (d t.val).toAdd = e (H p) • ((n : ℕ) : Z) →
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype) →
    tr T F b.val = a.val → v a = (e F : Z) → tr (H p) F b.val = x.val →
    r p (Additive.ofMul (t : Q p)) = x) ∧
  ∀ p : P, IsCyclic (Q p) → Function.Injective (r p)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
  (
∀(k:Type) [Field k], let Ω:=SeparableClosure k
  let I:=IntermediateField k Ω
  let G:=Gal(Ω/k)
  let A:=Rep.ofAlgebraAutOnUnits k Ω
  let S:=ClosedSubgroup G
  let U(H:S):=H.toSubgroup
  let T:S:=⟨⊤,isClosed_univ⟩
  let M(H J:S):=(U J).subgroupOf (U H)
  letI:Module ℤ A.V:=A.hV2
  let B(H:S):=(Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr(H J:S)(b:A.V):=∑ᶠ q:U H⧸M H J, A.ρ q.out.val b
  let Z:=(Int.castRingHom (∀ n:ℕ+, ZMod (n:ℕ))).range.topologicalClosure
  ∀(d:G →* Multiplicative Z)(v:B T →+ Z), let e(H:S):=((U H).map d).index
  Continuous d→Function.Surjective d→(∀ m:ℤ, (m:Z) ∈ v.range)→
  (∀(n:ℕ+)(x:B T), (v x).1 n=0→∃ y:B T, (n:ℕ)•v y=v x)→
  (∀(H:S) [(U H).FiniteIndex] (z:Z),
    (∃(a:B T)(b:B H), tr T H b.1=a.1∧v a=z)↔∃ a, e H•v a=z)→
  let P:={p:S × S // (U p.1).FiniteIndex∧p.2 ≤ p.1∧(M p.1 p.2).Normal∧Finite (U p.1⧸M p.1 p.2)}
  let H (p:P):=p.1.1
  let J (p:P):=p.1.2
  let m(p:P):=M (H p) (J p)
  let u(p:P):=U (H p)
  letI (p:P):(m p).Normal:=p.2.2.2.1
  let Q(p:P):=u p⧸m p
  let W(p:P):=AddSubgroup.closure {x:B (H p) | ∃ b:B (J p), tr (H p) (J p) b.1=x.1}
  (∀ p:P, ∀ [Fintype (Q p)][IsCyclic (Q p)],
    let C:=(Rep.res (u p).subtype A).quotientToInvariants (m p)
    Nat.card (tateCohomology C 0)=Nat.card (Q p)∧Subsingleton (tateCohomology C (-1)))→
  ∀ r:∀ p:P, Additive (Q p) →+ B (H p)⧸W p,
  (∀(p:P)(t:u p)(n:ℕ+)(F:S)(b:B F)(a:B T)(x:B (H p)),
    let l:=QuotientGroup.mk' (m p ⊓ (d.comp (u p).subtype).ker)
    (d t.1).toAdd=e (H p)•((n:ℕ):Z)→
    U F=(((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (u p).subtype)→
    tr T F b.1=a.1→v a=(e F:Z)→tr (H p) F b.1=x.1→
    r p (Additive.ofMul (t:Q p))=x)→
  (∀ p:P, IsCyclic (Q p)→Function.Injective (r p))→
  ∀(x:kˣ)(L:I) [FiniteDimensional k L][IsAbelianGalois k L],
    ∃ σ:Gal(L/k), ∀(E:I)(h:E ≤ L) [FiniteDimensional k E][IsAbelianGalois k E],
      (∀ y:E, (σ (IntermediateField.inclusion h y):Ω)=y)↔x ∈ (Units.map (Algebra.norm k (S:=E))).range
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
  (
∀ (D : Type) [Field D] [NumberField D] (p : HeightOneSpectrum (𝓞 D)), let k := p.adicCompletion D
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
  (
∀ (D N K : Type) [Field D] [Field N] [Field K] [Algebra D N] [Algebra D K]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  let C := SeparableClosure K
  ∀ x : Kˣ,
  (∀ (L : IntermediateField K C) [FiniteDimensional K L] [IsAbelianGalois K L],
    ∃ σ : Gal(L/K), ∀ (E : IntermediateField K C) (h : E ≤ L)
      [FiniteDimensional K E] [IsAbelianGalois K E],
      (∀ y : E, (σ (IntermediateField.inclusion h y) : C) = y) ↔
        x ∈ (Units.map (Algebra.norm K (S := E))).range) →
  (x ∈ (Units.map (Algebra.norm K (S := K ⊗[D] N))).range ↔
    ∀ E : IntermediateField D N, IsCyclic Gal(E/D) →
      x ∈ (Units.map (Algebra.norm K (S := K ⊗[D] E))).range)
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
  let V:=v.adicCompletion D
  ∀ x:Vˣ,(∀ (E:IntermediateField D N),IsCyclic Gal(E/D) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]E))).range) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) ∧ (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y))) :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1 h1 h2 h3 h4

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1.H1 :=
  fun h1 h2 h3 h4 =>
    ⟨h1.1, (G1.glue h1.2 h2 h3 h4)⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1
