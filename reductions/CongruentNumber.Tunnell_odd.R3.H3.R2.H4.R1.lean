-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean of this repository (pull request 37164); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.lean of this repository (pull request 32570); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R2
import Mathlib

/-!
At a finite place, restrict a global norm class to each cyclic subextension. Cyclic detection then recovers the full local norm. A local tensor norm extends to a supported adelic norm.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

Local norm reciprocity gives a common automorphism. Scalar extension embeds its field of definition into the global abelian extension, where cyclic intermediate fields detect the identity.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

Several statements of the argument are carried by one hypothesis where they are needed together; each such
hypothesis is equivalent to the conjunction of the statements it replaces, and the lemmas `provider` and
`consumer` in the `B` namespaces below prove the equivalence in both directions.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1
section
open NumberField IsDedekindDomain
open Module (finrank)
open scoped NumberField Classical TensorProduct IsMulCommutative
def H1 : Prop :=
  let P (D B:Type) [Field D] [NumberField D] [Field B] [Algebra D B]:=let A:=AdeleRing (𝓞 D) D;(Units.map (algebraMap D A).toMonoidHom).range⊔(Units.map (Algebra.norm A (S:=A⊗[D]B))).range
((∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] [IsAbelianGalois D M],(P D M).index=finrank D M∧∀ E F:IntermediateField D M,E⊔F=⊤→P D M=P D E⊓P D F)→
(∀ m>2,∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),let q:=v.asIdeal.absNorm;∀ z∈P ℚ (CyclotomicField m ℚ),z.1.1=1→(∀ w≠v,z.1.2 w=1)→q.Coprime m→-WithZero.log (Valued.v (z.1.2 v))=n→m∣q^n-1)→
∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N] [IsGalois D N] [IsCyclic Gal(N/D)] (v:HeightOneSpectrum (𝓞 D)),
let V:=v.adicCompletion D
∀ x:Vˣ,∀ z∈P D N,z.1.1=1→z.1.2 v=x→(∀ w≠v,z.1.2 w=1)→x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)∧
(∀ (D:Type) [Field D] [NumberField D] (p:HeightOneSpectrum (𝓞 D)),
let k:=p.adicCompletion D
let Ω:=SeparableClosure k
let A:=Rep.ofAlgebraAutOnUnits k Ω
let S:=ClosedSubgroup Gal(Ω/k)
let U (H:S):=H.toSubgroup
∀ (H J:S) [(U H).FiniteIndex],J≤H→
let W:=(U J).subgroupOf (U H)
∀ [W.Normal] [Fintype (U H⧸W)] [IsCyclic (U H⧸W)],
let P:=(Rep.res (U H).subtype A).quotientToInvariants W
Nat.card (tateCohomology P 0)=Nat.card (U H⧸W)∧Subsingleton (tateCohomology P (-1)))∧
∀ (F:Type) [Field F] [NumberField F] (w:HeightOneSpectrum (𝓞 F)),let k:=w.adicCompletion F;∀ (Y:Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],(Units.map (Algebra.norm k (S:=Y))).range.index=finrank k Y

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1
section
open NumberField IsDedekindDomain Function Subgroup QuotientGroup Representation IntermediateField
open scoped NumberField Classical IsMulCommutative TensorProduct
def H2 : Prop :=
  (∀(G:ProfiniteGrp)(A:Rep ℤ G),let S:=ClosedSubgroup G
let T:S:=⟨⊤,isClosed_univ⟩
let M(H J:S):=J.1.subgroupOf H.1
letI:=A.hV2
let B(H:S):=(invariants (A.ρ.comp H.1.subtype)).toAddSubgroup
let tr(H J:S)(b:A.V):=∑ᶠ q:H.1⧸M H J,A.ρ q.out.1 b
let Z:=(Int.castRingHom (∀ n:ℕ+,ZMod n)).range.topologicalClosure
let c(d:G→*Multiplicative Z)(v:B T→+Z):=Continuous d∧Surjective d∧(∃ a,v a=1)∧(∀(n:ℕ+) x,(v x).1 n=0→∃ y,n.1•v y=v x)∧∀(H:S)[H.1.FiniteIndex](z:Z),(∃ a,v a=z∧∃ b:B H,tr T H b.1=a.1)↔∃ a,(H.1.map d).index•v a=z
(∀ d v,c d v→let P:={p:S×S//p.1.1.FiniteIndex∧p.2≤p.1∧(M p.1 p.2).Normal∧Finite (p.1.1⧸M p.1 p.2)}
let N(p:P):=M p.1.1 p.1.2
letI(p:P):(N p).Normal:=p.2.2.2.1
let Q(p:P):=p.1.1.1⧸N p
let W(p:P):=AddSubgroup.closure {x:B p.1.1|∃ b:B p.1.2,tr p.1.1 p.1.2 b.1=x.1}
(∀(p:P)[Fintype (Q p)][IsCyclic (Q p)],let C:=(Rep.res p.1.1.1.subtype A).quotientToInvariants (N p)
Nat.card (tateCohomology C 0)=Nat.card (Q p)∧Subsingleton (tateCohomology C (-1)))→∃ r:∀ p:P,Additive (Q p)→+B p.1.1⧸W p,(∀(p:P)(t:p.1.1.1)(n:ℕ+)(F:S)(b:B F)(a:B T)(x:B p.1.1),let l:=mk' (N p⊓(d.comp p.1.1.1.subtype).ker)
(d t.1).toAdd=(p.1.1.1.map d).index•(n:Z)→F.1=((zpowers (l t)).topologicalClosure.comap l).map p.1.1.1.subtype→tr T F b.1=a.1→v a=((F.1.map d).index:Z)→tr p.1.1 F b.1=x.1→ r p (.ofMul (t:Q p))=x)∧∀ p:P,IsCyclic (Q p)→Injective (r p))∧∀(D:Type)[Field D][NumberField D](p:HeightOneSpectrum (𝓞 D)),let k:=p.adicCompletion D
let Ω:=SeparableClosure k
G=.of Gal(Ω/k)→HEq A (Rep.ofAlgebraAutOnUnits k Ω)→∃ d v,c d v)∧∀(D N K:Type)[Field D][Field N][Field K][Algebra D N][Algebra D K][FiniteDimensional D N][IsAbelianGalois D N],let C:=SeparableClosure K
let ν(E:Type)[Ring E][Algebra K E]:=(Units.map (Algebra.norm K (S:=E))).range
∀ x:Kˣ,(∀(L:IntermediateField K C)[FiniteDimensional K L][IsAbelianGalois K L],∃ σ:Gal(L/K),∀(E:IntermediateField K C)(h:E≤L),(∀ y,(σ (inclusion h y):C)=y)↔x∈ν E)→(x∈ν (K⊗[D]N)↔∀ E:IntermediateField D N,IsCyclic Gal(E/D)→x∈ν (K⊗[D]E))

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
def H4 : Prop :=
  ((∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
[FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
let A:=AdeleRing (𝓞 D) D
let P:=(Units.map (algebraMap D A).toMonoidHom).range⊔(Units.map (Algebra.norm A (S:=A⊗[D]N))).range
let V:=v.adicCompletion D
∀(x:Vˣ)(z:Aˣ),z.val.1=1→ z.val.2 v=x.val→ (∀w:HeightOneSpectrum (𝓞 D),w≠v→ z.val.2 w=1)→
z∈P→ x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)→
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
[FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
let V:=v.adicCompletion D
∀x:Vˣ,(∀(E:IntermediateField D N),IsCyclic Gal(E/D)→
x∈(Units.map (Algebra.norm V (S:=V⊗[D]E))).range)→
x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)→
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
[FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
let A:=AdeleRing (𝓞 D) D
let P:=(Units.map (algebraMap D A).toMonoidHom).range⊔(Units.map (Algebra.norm A (S:=A⊗[D] N))).range
let V:=v.adicCompletion D
∃t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal∧∃f:V→+*t.adicCompletion N,
Continuous f∧(∀c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N))∧
letI:Algebra V (t.adicCompletion N):=f.toAlgebra
∀(x:Vˣ)(z:Aˣ),z.val.1=1→ z.val.2 v=x.val→
(∀w:HeightOneSpectrum (𝓞 D),w≠v→ z.val.2 w=1)→
(z∈P↔∃y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val)) ∧
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
[FiniteDimensional D N][IsAbelianGalois D N],(∀i:InfinitePlace D,i.IsComplex)→
let A:=AdeleRing (𝓞 D) D
let P:=(Units.map (algebraMap D A).toMonoidHom).range⊔(Units.map (Algebra.norm A (S:=A⊗[D] N))).range
∀j:∀v:HeightOneSpectrum (𝓞 D),(v.adicCompletion D)ˣ→*Aˣ,
(∀v x,(j v x).val.1=1∧(j v x).val.2 v=x.val∧
∀w:HeightOneSpectrum (𝓞 D),w≠v→ (j v x).val.2 w=1)→
∀x:Dˣ,∏ᶠ v,QuotientGroup.mk' P (j v (Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom x))=1)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G1
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative

section
end


section
end


section
end

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1 : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) → (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
  let V:=v.adicCompletion D
  ∀ x:Vˣ,(∀ (E:IntermediateField D N),IsCyclic Gal(E/D) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]E))).range) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) ∧ (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) →
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
  let V:=v.adicCompletion D
  ∀ x:Vˣ,(∀ (E:IntermediateField D N),IsCyclic Gal(E/D) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]E))).range) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v : HeightOneSpectrum (𝓞 D)),
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v : HeightOneSpectrum (𝓞 D)),
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val))) := fun makeCyclic detect assemble lattice rational => assemble (makeCyclic lattice rational detect.2) detect.1

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G1

set_option maxHeartbeats 4000000 in
theorem glue : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) → (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
  let V:=v.adicCompletion D
  ∀ x:Vˣ,(∀ (E:IntermediateField D N),IsCyclic Gal(E/D) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]E))).range) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) ∧ (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) →
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
  let V:=v.adicCompletion D
  ∀ x:Vˣ,(∀ (E:IntermediateField D N),IsCyclic Gal(E/D) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]E))).range) →
    x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v : HeightOneSpectrum (𝓞 D)),
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v : HeightOneSpectrum (𝓞 D)),
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val))) :=
  fun h1 h2 h3 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1 h1 h2 h3

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G2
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G2

section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
open scoped NumberField TensorProduct

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G2.I2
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

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G2.I2

end

section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct
open scoped NumberField Classical IsMulCommutative

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G2.I1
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

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G2.I1

end

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G2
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
    (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G2.I2.deriveCyclicNormWitness (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G2.I1.deriveCompletionNormWitness v4.1 v1 v2 v3) v4.2)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G2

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

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.B1

lemma fd (D M : Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] :
    FiniteDimensional D M := Module.Finite.of_restrictScalars_finite ℚ D M

set_option maxHeartbeats 16000000 in
theorem provider : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) → (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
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
))) → H1 := by
  intro h1 h2
  unfold H1
  intro P
  refine ⟨?_,h2.1,h2.2⟩
  intro hY hZ D N _ _ _ _ _ _ _ v V x z hz hz1 hx hw
  have := fd D N
  exact h1 (fun D M _ _ _ _ _ _ _ => hY D M)
    (fun m hm v n z h1 hw hq hl hz => hZ m hm v n z hz h1 hw hq hl) h2.2 D N v x z hz1 hx hw hz

set_option maxHeartbeats 16000000 in
theorem consumer : H1 → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) → (∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)), let k := w.adicCompletion F
  ∀ (Y : Type) [Field Y] [Algebra k Y] [FiniteDimensional k Y] [IsGalois k Y] [IsCyclic Gal(Y/k)],
    (Units.map (Algebra.norm k (S := Y))).range.index = Module.finrank k Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
    [FiniteDimensional D N][IsGalois D N][IsCyclic Gal(N/D)](v:HeightOneSpectrum (𝓞 D)),
  let A:=AdeleRing (𝓞 D) D
  let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A⊗[D]N))).range
  let V:=v.adicCompletion D
  ∀(x:Vˣ)(z:Aˣ),z.val.1=1 → z.val.2 v=x.val → (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
    z∈P → x∈(Units.map (Algebra.norm V (S:=V⊗[D]N))).range)) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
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
))) := by
  intro h
  unfold H1 at h
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨?_,h2,h3⟩
  intro hY hZ _ D N _ _ _ _ _ _ _ _ v A P V x z hz1 hx hw hz
  exact h1 (fun D M _ _ _ _ _ _ => have := fd D M; hY D M)
    (fun m hm v n z hz h1 hw hq hl => hZ m hm v n z h1 hw hq hl hz) D N v x z hz hz1 hx hw
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.B1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.B2

lemma swap_left {α β : Type} {P : α → Prop} {Q : α → β → Prop} :
    (∃ a, P a ∧ ∃ b, Q a b) ↔ ∃ a b, Q a b ∧ P a :=
  ⟨fun ⟨a,ha,b,hb⟩ => ⟨a,b,hb,ha⟩,fun ⟨a,b,hb,ha⟩ => ⟨a,ha,b,hb⟩⟩

lemma swap_right {α β : Type} {P : α → Prop} {Q : α → β → Prop} :
    (∃ a, P a ∧ ∃ b, Q a b) ↔ ∃ a, (∃ b, Q a b) ∧ P a :=
  ⟨fun ⟨a,ha,b,hb⟩ => ⟨a,⟨b,hb⟩,ha⟩,fun ⟨a,⟨b,hb⟩,ha⟩ => ⟨a,ha,b,hb⟩⟩

set_option maxHeartbeats 16000000 in
theorem provider : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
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
))) → H2 := by
  intro h1 h2
  unfold H2
  refine ⟨?_,?_⟩
  on_goal 2 =>
    intro D N K _ _ _ _ _ _ _ C ν x hx
    exact h2.2 D N K x (fun L _ _ => by
      have obg_4 := hx L
      obtain ⟨σ,hσ⟩ := obg_4
      exact ⟨σ,fun E h _ _ => hσ E h⟩)
  intro G A S T M B tr Z c
  refine ⟨fun d v hc => h1 G A d v hc.1 hc.2.1 ?_ hc.2.2.2.1 (fun H _ z => Iff.trans
    swap_left.symm (hc.2.2.2.2 H z)),?_⟩
  · obtain ⟨a,ha⟩ := hc.2.2.1
    intro m
    exact ⟨m • a,by rw [map_zsmul,ha]; exact zsmul_one m⟩
  intro D _ _ p k Ω hG hA
  subst hG
  have hA' := eq_of_heq hA
  subst hA'
  have obg_5 := h2.1 D p
  obtain ⟨d,v,g1,g2,g3,g4,g5⟩ := obg_5
  refine ⟨d,v,g1,g2,?_,g4,fun H _ z => ?_⟩
  · have obg_6 := g3 1
    obtain ⟨a,ha⟩ := obg_6
    exact ⟨a,ha.trans Int.cast_one⟩
  exact Iff.trans swap_right (g5 H z)

set_option maxHeartbeats 16000000 in
theorem consumer : H2 → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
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
))) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.IsMulCommutative in open scoped _root_.NumberField _root_.TensorProduct in (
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
))) := by
  intro h
  unfold H2 at h
  refine ⟨?_,?_,?_⟩
  · intro G A S U T M B tr Z d v e g1 g2 g3 g4 g5
    refine (h.1 G A).1 d v ⟨g1,g2,?_,g4,fun H _ z => Iff.trans
      swap_left (g5 H z)⟩
    have obg_7 := g3 1
    obtain ⟨a,ha⟩ := obg_7
    exact ⟨a,ha.trans Int.cast_one⟩
  · intro D _ _ p k Ω A G S T U B R Z
    have obg_8 := (h.1 (.of G) A).2 D p rfl HEq.rfl
    obtain ⟨d,v,g1,g2,⟨a0,ha0⟩,g4,g5⟩ := obg_8
    refine ⟨d,v,g1,g2,?_,g4,fun H _ z => ?_⟩
    · intro m
      exact ⟨m • a0,by rw [map_zsmul,ha0]; exact zsmul_one m⟩
    exact Iff.trans swap_right.symm (g5 H z)
  · intro D N K _ _ _ _ _ _ _ C x hx
    exact h.2 D N K x (fun L _ _ => by
      have obg_9 := hx L
      obtain ⟨σ,hσ⟩ := obg_9
      refine ⟨σ,fun E hE => ?_⟩
      haveI : FiniteDimensional K E :=
        Module.Finite.of_injective (IntermediateField.inclusion hE).toLinearMap (IntermediateField.inclusion_injective hE)
      haveI : IsAbelianGalois K E := IsAbelianGalois.of_algHom (IntermediateField.inclusion hE)
      exact hσ E hE)
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1.B2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.H4 :=
  fun h1 h2 h3 h4 =>
    ⟨(G1.glue (B1.consumer h1).1 (G2.glue (B1.consumer h1).2 (B2.consumer h2).1 h3 (B2.consumer h2).2) h4.1), h4.2⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H4_R1
