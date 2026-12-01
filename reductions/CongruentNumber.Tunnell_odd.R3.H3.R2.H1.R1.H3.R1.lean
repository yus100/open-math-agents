-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.lean of this repository (pull request 32509); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.lean of this repository (pull request 44461); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean of this repository (pull request 37212); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.lean of this repository (pull request 37032); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean of this repository (pull request 44400); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean of this repository (pull request 37164); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean of this repository (pull request 28642); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1
import Mathlib

/-!
The abelian reciprocity map from automorphisms to norm classes is an isomorphism once it is injective and the norm index divides the relative degree.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

Positive-degree lifts factor through a finite quotient when three prime norms add there. The Frobenius power-sum formula computes their difference, and inertia descent puts its trace in the relative norm subgroup.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

Several statements of the argument are carried by one hypothesis where they are needed together; each such
hypothesis is equivalent to the conjunction of the statements it replaces, and the lemmas `provider` and
`consumer` in the `B` namespaces below prove the equivalence in both directions.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1
section
open IsLocalRing
open scoped Classical
def H1 : Prop :=
  (∀(O:Type)[CommRing O][IsDomain O][HenselianLocalRing O](p:ℕ),p.Prime→Nonempty (ResidueField O≃+*ZMod p)→∀(s:O)(u:Oˣ),maximalIdeal O=.span {s}→u*s^(p-1)=p→ residue O u≠-1→∀ t:O,maximalIdeal O=.span {t}→∀ c:O,∃ y:O,(1+t*y)^p=1+t^p*c)∧∀ (G:ProfiniteGrp.{0}) (A:Rep.{0} ℤ G),let S:=ClosedSubgroup G;let U:=fun H:S=>H.toSubgroup;let T:S:=⟨⊤,isClosed_univ⟩;let M:=fun H J:S=>(U J).subgroupOf (U H);letI:Module ℤ A.V:=A.hV2;let B:=fun H:S=>(Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup;let tr:=fun (H J:S) (b:A.V)=>∑ᶠ q:U H⧸M H J,A.ρ q.out.1 b;let Z:=(Int.castRingHom (∀ n:ℕ+,ZMod n)).range.topologicalClosure;∀ (d:G→*Multiplicative Z) (v:B T→+Z),let e:=fun H:S=>((U H).map d).index;Continuous d→Function.Surjective d→(∀ m:ℤ,(m:Z)∈v.range)→(∀ (n:ℕ+) (x:B T),(v x).1 n=0→∃ y:B T,(n:ℕ)•v y=v x)→(∀ (H:S) [(U H).FiniteIndex] (z:Z),(∃ (a:B T) (b:B H),tr T H b.1=a.1∧v a=z)↔∃ a,e H•v a=z)→∀ (H J:S) [(U H).FiniteIndex],J≤H→∀ [(M H J).Normal] [Fintype (U H⧸M H J)],let Q:=U H⧸M H J;let l:=QuotientGroup.mk' (M H J⊓(d.comp (U H).subtype).ker);let R (t:U H) (x:A.V):=∃ (n:ℕ+) (F:S) (b:B F) (a:B T),(d t.1).toAdd=e H•((n:ℕ):Z)∧U F=(((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype)∧tr T F b.1=a.1∧v a=(e F:Z)∧tr H F b.1=x;(∀ W:AddSubgroup (B H),(∀ x,x∈W↔∃ b:B J,tr H J b.1=x.1)→(∀ (s t:U H) (x y z:B H),R s x.1→R t y.1→R (s*t) z.1→z-x-y∈W)→∃ r:Additive Q→+B H⧸W,∀ (s:U H) (x:B H),R s x.1→ r (Additive.ofMul (s:Q))=x)∧∀ I L:S,U I=U H⊓d.ker→U L=U J⊓d.ker→let unit (x:A.V):=∃ F:S,L≤F∧F≤H∧(U F).FiniteIndex∧∃ (w:B F) (a:B T),w.1=x∧tr T F x=a.1∧v a=0;∀ (s t:U H) (a b c:A.V),R s a→R t b→R (s*t) c→∃ (f:U H) (g:Fin 3→U H) (x:A.V) (y:Fin 3→A.V),(d f.1).toAdd=(e H:Z)∧(∀ i,d (g i).1=1)∧unit x∧(∀ i,unit (y i))∧A.ρ f.1 x-x=∑ i,(A.ρ (g i).1 (y i)-y i)∧tr I L x=a+b-c

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1
section
open scoped Classical
def H2 : Prop :=
  ∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  let T : S := ⟨⊤, isClosed_univ⟩
  let M := fun H J : S => (U J).subgroupOf (U H)
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J : S) (b : A.V) => ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z), let e := fun H : S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z), (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J I L : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Finite (U H ⧸ M H J)],
  U I = U H ⊓ d.ker → U L = U J ⊓ d.ker →
  let unit := fun x : A.V => ∃ F : S, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
    ∃ (w : B F) (a : B T), w.val = x ∧ tr T F x = a.val ∧ v a = 0
  ∀ (f : U H) (g : Fin 3 → U H) (x : A.V) (y : Fin 3 → A.V),
  (d f.val).toAdd = (e H : Z) → (∀ i, d (g i).val = 1) → unit x → (∀ i, unit (y i)) →
  A.ρ f.val x - x = ∑ i, (A.ρ (g i).val (y i) - y i) →
  ∃ b : B J, tr H J b.val = tr I L x

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1
section
open scoped Classical
open scoped Classical
open scoped Classical
open scoped Classical IsMulCommutative
def H3 : Prop :=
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
  ∀ r : ∀ p : P, Additive (Q p) →+ B (H p) ⧸ W p,
  (∀ (p : P) (t : U (H p)) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B (H p)),
    let l := QuotientGroup.mk' (M (H p) (J p) ⊓ (d.comp (U (H p)).subtype).ker)
    (d t.val).toAdd = e (H p) • ((n : ℕ) : Z) →
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype) →
    tr T F b.val = a.val → v a = (e F : Z) → tr (H p) F b.val = x.val →
    r p (Additive.ofMul (t : Q p)) = x) →
  ∀ p : P, IsCyclic (Q p) → Function.Injective (r p)
)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1
section
open Function Subgroup QuotientGroup Representation Additive
open scoped Classical IsMulCommutative
def H4 : Prop :=
  ∀ (G:ProfiniteGrp.{0}) (A:Rep.{0} ℤ G),let S:=ClosedSubgroup G;let U:=fun H:S=>H.toSubgroup;let T:S:=⟨⊤,isClosed_univ⟩;let M:=fun H J:S=>(U J).subgroupOf (U H);letI:Module ℤ A.V:=A.hV2;let B:=fun H:S=>(invariants (A.ρ.comp (U H).subtype)).toAddSubgroup;let tr:=fun (H J:S) (b:A.V)=>∑ᶠ q:U H⧸M H J,A.ρ q.out.1 b;let Z:=(Int.castRingHom (∀ n:ℕ+,ZMod n)).range.topologicalClosure;(∀ (d:G→*Multiplicative Z) (v:B T→+Z),let e:=fun H:S=>((U H).map d).index;Continuous d→Surjective d→(∀ m:ℤ,(m:Z)∈v.range)→(∀ (n:ℕ+) (x:B T),(v x).1 n=0→∃ y:B T,(n:ℕ)•v y=v x)→(∀ (H:S) [(U H).FiniteIndex] (z:Z),(∃ (a:B T) (b:B H),tr T H b.1=a.1∧v a=z)↔∃ a,e H•v a=z)→let P:={p:S×S//(U p.1).FiniteIndex∧p.2≤p.1∧(M p.1 p.2).Normal∧Finite (U p.1⧸M p.1 p.2)};let H (p:P):=p.1.1;let J (p:P):=p.1.2;letI (p:P):(M (H p) (J p)).Normal:=p.2.2.2.1;let Q (p:P):=U (H p)⧸M (H p) (J p);let W (p:P):=AddSubgroup.closure {x:B (H p)|∃ b:B (J p),tr (H p) (J p) b.1=x.1};∀ r:∀ p,Additive (Q p)→+B (H p)⧸W p,(∀ p (t:U (H p)) (n:ℕ+) (F:S) (b:B F) (a:B T) (x:B (H p)),let l:=mk' (M (H p) (J p)⊓(d.comp (U (H p)).subtype).ker);(d t.1).toAdd=e (H p)•((n:ℕ):Z)→U F=(((zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype)→tr T F b.1=a.1→v a=(e F:Z)→tr (H p) F b.1=x.1→ r p (ofMul (t:Q p))=x)→(∀ p,IsCyclic (Q p)→Injective (r p))→∀ p,IsMulCommutative (Q p)→Injective (r p)∧∀ s∈normalizer (H p:Set G)⊓normalizer (J p:Set G),∀ (a b:U (H p)) (x y:B (H p)),b.1=s*a.1*s⁻¹→y.1=A.ρ s x.1→ r p (ofMul (a:Q p))=x→ r p (ofMul (b:Q p))=y)∧((∀ (H J:S) [(U H).FiniteIndex],J≤H→∀ [(M H J).Normal] [Fintype (U H⧸M H J)] [IsCyclic (U H⧸M H J)],let P:=(Rep.res (U H).subtype A).quotientToInvariants (M H J);Nat.card (tateCohomology P 0)=Nat.card (U H⧸M H J)∧Subsingleton (tateCohomology P (-1)))→∀ (H J:S) [(U H).FiniteIndex],J≤H→∀ [(M H J).Normal] [Fintype (U H⧸M H J)] [IsMulCommutative (U H⧸M H J)],∃ W:AddSubgroup (B H),(∀ x,x∈W↔∃ b:B J,tr H J b.1=x.1)∧W.index∣Nat.card (U H⧸M H J))

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G1
section
open scoped Classical
open scoped Classical
open scoped Classical
open scoped Classical IsMulCommutative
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
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G1

section
open NumberField IsDedekindDomain
open scoped NumberField Classical
open scoped Classical IsMulCommutative

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G1.I2
open scoped Classical IsMulCommutative



theorem deriveNormalizerReciprocityIndex : (
∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  let N := fun (H J : S) (a : A.V) =>
    ∃ b : B J, ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b.val = a
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z),
  Continuous d → Function.Surjective d →
  (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ a : B T, N T H a ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)],
    let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧
      Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)],
    let Q := U H ⧸ M H J
    ∀ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ N H J x.val) →
    ∃ j : Additive Q →+ B H ⧸ W, Function.Injective j ∧
      ∀ s : G, (U H).map (MulAut.conj s) = U H → (U J).map (MulAut.conj s) = U J →
        ∀ (x y : B H) (a b : U H), y.val = A.ρ s x.val → b.val = s * a.val * s⁻¹ →
        j (Additive.ofMul (a : Q)) = x → j (Additive.ofMul (b : Q)) = y
) → (
∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)], let Q := U H ⧸ M H J
    ∃ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, ∑ᶠ q : Q, A.ρ q.out.val b.val = x.val) ∧
      W.index ∣ Nat.card Q
) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  let N := fun (H J : S) (a : A.V) =>
    ∃ b : B J, ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b.val = a
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z),
  Continuous d → Function.Surjective d →
  (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ a : B T, N T H a ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)],
    let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧
      Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)],
    let Q := U H ⧸ M H J
    ∃ f : B H →+ Additive Q, Function.Surjective f ∧
      (∀ a, f a = 0 ↔ N H J a) ∧
      ∀ s : G, (U H).map (MulAut.conj s) = U H → (U J).map (MulAut.conj s) = U J →
        ∀ (x y : B H) (a b : U H), y.val = A.ρ s x.val → b.val = s * a.val * s⁻¹ →
        f x = Additive.ofMul (a : Q) → f y = Additive.ofMul (b : Q))) := by
  intro injective bound
  intro G _ _ _ _ _ _ A
  dsimp only
  intro d v hd hs vi vd vr cf H J hH hJ hnorm hfin hcomm
  let U := fun K : ClosedSubgroup G => K.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun K : ClosedSubgroup G => (Representation.invariants (A.ρ.comp (U K).subtype)).toAddSubgroup
  let Q := U H ⧸ (U J).subgroupOf (U H)
  have obg_1 := bound G A cf H J hJ
  obtain ⟨W,hW,dvd⟩ := obg_1
  have obg_2 := injective G A d v hd hs vi vd vr cf H J hJ W hW
  obtain ⟨j,hj,conj⟩ := obg_2
  have hp : 0 < Nat.card Q := Nat.card_pos
  haveI : Finite (B H ⧸ W) := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero hp.ne' dvd)
  have hle : Nat.card (B H ⧸ W) ≤ Nat.card (Additive Q) := Nat.le_of_dvd hp dvd
  let e := AddEquiv.ofBijective j (hj.bijective_of_nat_card_le hle)
  let f := e.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' W)
  refine ⟨f,e.symm.surjective.comp (QuotientAddGroup.mk'_surjective W),?_,?_⟩
  · intro x
    change e.symm (QuotientAddGroup.mk x) = 0 ↔ _
    rw [e.symm.map_eq_zero_iff,QuotientAddGroup.eq_zero_iff]
    exact hW x
  · intro s hH hJ x y a b hy hb hx
    have hax : j (Additive.ofMul (a : Q)) = QuotientAddGroup.mk x := by
      exact ((congrArg e hx).symm.trans (e.apply_symm_apply _))
    exact (congrArg e.symm (conj s hH hJ x y a b hy hb hax)).symm.trans (e.symm_apply_apply _)

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G1.I2

end

section
open scoped Classical IsMulCommutative
open scoped Classical

 
namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G1.I1
open scoped Classical




theorem deriveNormalizedFrobeniusReciprocity : (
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
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
    let Q := U H ⧸ M H J
    let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
    ∀ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, tr H J b.val = x.val) →
    ∃ r : Additive Q →+ B H ⧸ W, ∀ (t : U H) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B H),
      (d t.val).toAdd = e H • ((n : ℕ) : Z) →
      U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) →
      tr T F b.val = a.val → v a = (e F : Z) → tr H F b.val = x.val →
      r (Additive.ofMul (t : Q)) = x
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
  ∀ r : ∀ p : P, Additive (Q p) →+ B (H p) ⧸ W p,
  (∀ (p : P) (t : U (H p)) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B (H p)),
    let l := QuotientGroup.mk' (M (H p) (J p) ⊓ (d.comp (U (H p)).subtype).ker)
    (d t.val).toAdd = e (H p) • ((n : ℕ) : Z) →
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype) →
    tr T F b.val = a.val → v a = (e F : Z) → tr (H p) F b.val = x.val →
    r p (Additive.ofMul (t : Q p)) = x) →
  ∀ p : P, IsCyclic (Q p) → Function.Injective (r p)
) → (
∀ (G : ProfiniteGrp.{0}) (A : Rep.{0} ℤ G),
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
  let Q (p : P) := U (H p) ⧸ M (H p) (J p)
  let W (p : P) := AddSubgroup.closure {x : B (H p) | ∃ b : B (J p), tr (H p) (J p) b.val = x.val}
  ∀ r : ∀ p, Additive (Q p) →+ B (H p) ⧸ W p,
  (∀ p (t : U (H p)) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B (H p)),
    let l := QuotientGroup.mk' (M (H p) (J p) ⊓ (d.comp (U (H p)).subtype).ker)
    (d t.val).toAdd = e (H p) • ((n : ℕ) : Z) →
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype) →
    tr T F b.val = a.val → v a = (e F : Z) → tr (H p) F b.val = x.val →
    r p (Additive.ofMul (t : Q p)) = x) →
  (∀ p, IsCyclic (Q p) → Function.Injective (r p)) →
  ∀ p, IsMulCommutative (Q p) → Function.Injective (r p) ∧
    ∀ s ∈ Subgroup.normalizer (H p : Set G) ⊓ Subgroup.normalizer (J p : Set G),
    ∀ (a b : U (H p)) (x y : B (H p)), b.val = s*a.val*s⁻¹ → y.val = A.ρ s x.val →
    r p (Additive.ofMul (a : Q p)) = x → r p (Additive.ofMul (b : Q p)) = y
) → (
∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  let N := fun (H J : S) (a : A.V) =>
    ∃ b : B J, ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b.val = a
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z),
  Continuous d → Function.Surjective d →
  (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ a : B T, N T H a ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)],
    let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧
      Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)],
    let Q := U H ⧸ M H J
    ∀ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ N H J x.val) →
    ∃ j : Additive Q →+ B H ⧸ W, Function.Injective j ∧
      ∀ s : G, (U H).map (MulAut.conj s) = U H → (U J).map (MulAut.conj s) = U J →
        ∀ (x y : B H) (a b : U H), y.val = A.ρ s x.val → b.val = s * a.val * s⁻¹ →
        j (Additive.ofMul (a : Q)) = x → j (Additive.ofMul (b : Q)) = y
) := by
  intro evaluation cyclic descent
  intro G _ _ _ _ _ _ A
  dsimp only
  intro d v cd ds vi vd vr cf
  let U := fun h : ClosedSubgroup G => h.toSubgroup
  let M := fun h j : ClosedSubgroup G => (U j).subgroupOf (U h)
  letI : Module ℤ A.V := A.hV2
  let B := fun h : ClosedSubgroup G => (Representation.invariants (A.ρ.comp (U h).subtype)).toAddSubgroup
  let tr := fun (h j : ClosedSubgroup G) (b : A.V) => ∑ᶠ q : U h ⧸ M h j, A.ρ q.out.val b
  let P := {p : ClosedSubgroup G × ClosedSubgroup G //
      (U p.1).FiniteIndex ∧ p.2 ≤ p.1 ∧ (M p.1 p.2).Normal ∧ Finite (U p.1 ⧸ M p.1 p.2)}
  let H (p : P) := p.val.1
  let J (p : P) := p.val.2
  letI (p : P) : (M (H p) (J p)).Normal := p.property.2.2.1
  letI (p : P) : Fintype (U (H p) ⧸ M (H p) (J p)) := @Fintype.ofFinite _ p.property.2.2.2
  letI (p : P) : (U (H p)).FiniteIndex := p.property.1
  let Q (p : P) := U (H p) ⧸ M (H p) (J p)
  let W (p : P) := AddSubgroup.closure {x : B (H p) | ∃ b : B (J p), tr (H p) (J p) b.val = x.val}
  have mem (p : P) (x : B (H p)) :
      x ∈ W p ↔ ∃ b : B (J p), tr (H p) (J p) b.val = x.val := by
    let f : A.V →ₗ[ℤ] A.V := ∑ q : Q p, A.ρ q.out.val
    have eq (b : A.V) : f b = tr (H p) (J p) b := by
      simp only [f,tr,finsum_eq_sum_of_fintype,LinearMap.sum_apply]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext q
      simp
    let D := ((f.toAddMonoidHom.comp (B (J p)).subtype).range.comap (B (H p)).subtype)
    have hD (a : B (H p)) : a ∈ D ↔ ∃ b : B (J p), tr (H p) (J p) b.val = a.val := by
      change (∃ b : B (J p), f b.val = a.val) ↔ _
      simp only [eq]
    have he : W p = D := by
      change AddSubgroup.closure _ = D
      rw [show {a : B (H p) | ∃ b : B (J p), tr (H p) (J p) b.val = a.val} = (D : Set _) from
        Set.ext fun a => (hD a).symm, AddSubgroup.closure_eq]
    exact he ▸ hD x
  let T : ClosedSubgroup G := ⟨⊤,isClosed_univ⟩
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  have hn (H : ClosedSubgroup G) [(U H).FiniteIndex] (z : Z) :
      (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z := by
    constructor
    · rintro ⟨a,b,ha,he⟩
      exact (vr H z).mp ⟨a,⟨b,ha⟩,he⟩
    · intro hz
      have obg_3 := (vr H z).mpr hz
      obtain ⟨a,⟨b,ha⟩,he⟩ := obg_3
      exact ⟨a,b,ha,he⟩
  let ev := evaluation (ProfiniteGrp.of G) A d v cd ds vi vd hn cf
  let normed (p : P) := ev (H p) (J p) p.property.2.1 (W p) (mem p)
  let r (p : P) : Additive (Q p) →+ B (H p) ⧸ W p := Classical.choose (normed p)
  have normalized := fun p => Classical.choose_spec (normed p)
  have hc := cyclic (ProfiniteGrp.of G) A d v cd ds vi vd hn
    (fun p _ _ => cf (H p) (J p) p.property.2.1) r normalized
  have good := descent (ProfiniteGrp.of G) A d v cd ds vi vd hn r normalized hc
  intro h j finite le normal card comm w hw
  let p : P := ⟨⟨h,j⟩,finite,le,normal,@Finite.of_fintype _ card⟩
  have hW : W p = w := AddSubgroup.ext fun x => (mem p x).trans (hw x).symm
  subst w
  refine ⟨r p,(good p comm).1,?_⟩
  intro s sh sj x y a b hxy hab hx
  exact (good p comm).2 s ⟨Subgroup.mem_normalizer_iff_map_conj_eq.mpr sh,
    Subgroup.mem_normalizer_iff_map_conj_eq.mpr sj⟩ a b x y hab hxy hx

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G1.I1

end

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G1
section
set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1 : (open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical _root_.IsMulCommutative in (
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
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
    let Q := U H ⧸ M H J
    let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
    ∀ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, tr H J b.val = x.val) →
    ∃ r : Additive Q →+ B H ⧸ W, ∀ (t : U H) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B H),
      (d t.val).toAdd = e H • ((n : ℕ) : Z) →
      U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) →
      tr T F b.val = a.val → v a = (e F : Z) → tr H F b.val = x.val →
      r (Additive.ofMul (t : Q)) = x
))) → (open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical _root_.IsMulCommutative in (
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
  ∀ r : ∀ p : P, Additive (Q p) →+ B (H p) ⧸ W p,
  (∀ (p : P) (t : U (H p)) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B (H p)),
    let l := QuotientGroup.mk' (M (H p) (J p) ⊓ (d.comp (U (H p)).subtype).ker)
    (d t.val).toAdd = e (H p) • ((n : ℕ) : Z) →
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype) →
    tr T F b.val = a.val → v a = (e F : Z) → tr (H p) F b.val = x.val →
    r p (Additive.ofMul (t : Q p)) = x) →
  ∀ p : P, IsCyclic (Q p) → Function.Injective (r p)
))) → (open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical _root_.IsMulCommutative in (
  (
∀ (G: ProfiniteGrp.{0}) (A: Rep.{0} ℤ G),
  let S := ClosedSubgroup G
  let U := fun H: S => H.toSubgroup
  let T: S := ⟨⊤,isClosed_univ⟩
  let M := fun H J: S => (U J).subgroupOf (U H)
  letI: Module ℤ A.V := A.hV2
  let B := fun H: S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J: S) (b: A.V) => ∑ᶠ q: U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n: ℕ+, ZMod (n: ℕ))).range.topologicalClosure
  ∀ (d: G →* Multiplicative Z) (v: B T →+ Z), let e := fun H: S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m: ℤ, (m: Z) ∈ v.range) →
  (∀ (n: ℕ+) (x: B T), (v x).val n = 0 → ∃ y: B T, (n: ℕ) • v y = v x) →
  (∀ (H: S) [(U H).FiniteIndex] (z: Z),
    (∃ (a: B T) (b: B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  let P := {p: S × S // (U p.1).FiniteIndex ∧ p.2 ≤ p.1 ∧ (M p.1 p.2).Normal ∧ Finite (U p.1 ⧸ M p.1 p.2)}
  let H (p: P) := p.val.1
  let J (p: P) := p.val.2
  letI (p: P): (M (H p) (J p)).Normal := p.property.2.2.1
  let Q (p: P) := U (H p) ⧸ M (H p) (J p)
  let W (p: P) := AddSubgroup.closure {x: B (H p) | ∃ b: B (J p), tr (H p) (J p) b.val = x.val}
  ∀ r: ∀ p, Additive (Q p) →+ B (H p) ⧸ W p,
  (∀ p (t: U (H p)) (n: ℕ+) (F: S) (b: B F) (a: B T) (x: B (H p)),
    let l := QuotientGroup.mk' (M (H p) (J p) ⊓ (d.comp (U (H p)).subtype).ker)
    (d t.val).toAdd = e (H p) • ((n: ℕ): Z) →
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype) →
    tr T F b.val = a.val → v a = (e F: Z) → tr (H p) F b.val = x.val →
    r p (Additive.ofMul (t: Q p)) = x) →
  (∀ p, IsCyclic (Q p) → Function.Injective (r p)) →
  ∀ p, IsMulCommutative (Q p) → Function.Injective (r p) ∧
    ∀ s ∈ Subgroup.normalizer (H p: Set G) ⊓ Subgroup.normalizer (J p: Set G),
    ∀ (a b: U (H p)) (x y: B (H p)), b.val = s*a.val*s⁻¹ → y.val = A.ρ s x.val →
    r p (Additive.ofMul (a: Q p)) = x → r p (Additive.ofMul (b: Q p)) = y
))) → (open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical _root_.IsMulCommutative in (
  (
∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)], let Q := U H ⧸ M H J
    ∃ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, ∑ᶠ q : Q, A.ρ q.out.val b.val = x.val) ∧
      W.index ∣ Nat.card Q
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  let N := fun (H J : S) (a : A.V) =>
    ∃ b : B J, ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b.val = a
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z),
  Continuous d → Function.Surjective d →
  (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ a : B T, N T H a ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)],
    let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧
      Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)],
    let Q := U H ⧸ M H J
    ∃ f : B H →+ Additive Q, Function.Surjective f ∧
      (∀ a, f a = 0 ↔ N H J a) ∧
      ∀ s : G, (U H).map (MulAut.conj s) = U H → (U J).map (MulAut.conj s) = U J →
        ∀ (x y : B H) (a b : U H), y.val = A.ρ s x.val → b.val = s * a.val * s⁻¹ →
        f x = Additive.ofMul (a : Q) → f y = Additive.ofMul (b : Q))) :=
  fun v1 v2 v3 v4 =>
    (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G1.I2.deriveNormalizerReciprocityIndex (OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G1.I1.deriveNormalizedFrobeniusReciprocity v1 v2 v3) v4)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G1

set_option maxHeartbeats 4000000 in
theorem glue : (open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical _root_.IsMulCommutative in (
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
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
    let Q := U H ⧸ M H J
    let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
    ∀ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, tr H J b.val = x.val) →
    ∃ r : Additive Q →+ B H ⧸ W, ∀ (t : U H) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B H),
      (d t.val).toAdd = e H • ((n : ℕ) : Z) →
      U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) →
      tr T F b.val = a.val → v a = (e F : Z) → tr H F b.val = x.val →
      r (Additive.ofMul (t : Q)) = x
))) → (open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical _root_.IsMulCommutative in (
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
  ∀ r : ∀ p : P, Additive (Q p) →+ B (H p) ⧸ W p,
  (∀ (p : P) (t : U (H p)) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B (H p)),
    let l := QuotientGroup.mk' (M (H p) (J p) ⊓ (d.comp (U (H p)).subtype).ker)
    (d t.val).toAdd = e (H p) • ((n : ℕ) : Z) →
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype) →
    tr T F b.val = a.val → v a = (e F : Z) → tr (H p) F b.val = x.val →
    r p (Additive.ofMul (t : Q p)) = x) →
  ∀ p : P, IsCyclic (Q p) → Function.Injective (r p)
))) → (open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical _root_.IsMulCommutative in (
  (
∀ (G: ProfiniteGrp.{0}) (A: Rep.{0} ℤ G),
  let S := ClosedSubgroup G
  let U := fun H: S => H.toSubgroup
  let T: S := ⟨⊤,isClosed_univ⟩
  let M := fun H J: S => (U J).subgroupOf (U H)
  letI: Module ℤ A.V := A.hV2
  let B := fun H: S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J: S) (b: A.V) => ∑ᶠ q: U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n: ℕ+, ZMod (n: ℕ))).range.topologicalClosure
  ∀ (d: G →* Multiplicative Z) (v: B T →+ Z), let e := fun H: S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m: ℤ, (m: Z) ∈ v.range) →
  (∀ (n: ℕ+) (x: B T), (v x).val n = 0 → ∃ y: B T, (n: ℕ) • v y = v x) →
  (∀ (H: S) [(U H).FiniteIndex] (z: Z),
    (∃ (a: B T) (b: B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  let P := {p: S × S // (U p.1).FiniteIndex ∧ p.2 ≤ p.1 ∧ (M p.1 p.2).Normal ∧ Finite (U p.1 ⧸ M p.1 p.2)}
  let H (p: P) := p.val.1
  let J (p: P) := p.val.2
  letI (p: P): (M (H p) (J p)).Normal := p.property.2.2.1
  let Q (p: P) := U (H p) ⧸ M (H p) (J p)
  let W (p: P) := AddSubgroup.closure {x: B (H p) | ∃ b: B (J p), tr (H p) (J p) b.val = x.val}
  ∀ r: ∀ p, Additive (Q p) →+ B (H p) ⧸ W p,
  (∀ p (t: U (H p)) (n: ℕ+) (F: S) (b: B F) (a: B T) (x: B (H p)),
    let l := QuotientGroup.mk' (M (H p) (J p) ⊓ (d.comp (U (H p)).subtype).ker)
    (d t.val).toAdd = e (H p) • ((n: ℕ): Z) →
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype) →
    tr T F b.val = a.val → v a = (e F: Z) → tr (H p) F b.val = x.val →
    r p (Additive.ofMul (t: Q p)) = x) →
  (∀ p, IsCyclic (Q p) → Function.Injective (r p)) →
  ∀ p, IsMulCommutative (Q p) → Function.Injective (r p) ∧
    ∀ s ∈ Subgroup.normalizer (H p: Set G) ⊓ Subgroup.normalizer (J p: Set G),
    ∀ (a b: U (H p)) (x y: B (H p)), b.val = s*a.val*s⁻¹ → y.val = A.ρ s x.val →
    r p (Additive.ofMul (a: Q p)) = x → r p (Additive.ofMul (b: Q p)) = y
))) → (open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical _root_.IsMulCommutative in (
  (
∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)], let Q := U H ⧸ M H J
    ∃ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, ∑ᶠ q : Q, A.ρ q.out.val b.val = x.val) ∧
      W.index ∣ Nat.card Q
))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical in (
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let T : S := ⟨⊤, isClosed_univ⟩
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  let N := fun (H J : S) (a : A.V) =>
    ∃ b : B J, ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b.val = a
  let R := ∀ n : ℕ+, ZMod (n : ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z),
  Continuous d → Function.Surjective d →
  (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ a : B T, N T H a ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)],
    let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧
      Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)],
    let Q := U H ⧸ M H J
    ∃ f : B H →+ Additive Q, Function.Surjective f ∧
      (∀ a, f a = 0 ↔ N H J a) ∧
      ∀ s : G, (U H).map (MulAut.conj s) = U H → (U J).map (MulAut.conj s) = U J →
        ∀ (x y : B H) (a b : U H), y.val = A.ρ s x.val → b.val = s * a.val * s⁻¹ →
        f x = Additive.ofMul (a : Q) → f y = Additive.ofMul (b : Q))) :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1 h1 h2 h3 h4

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G2
section
open scoped Classical

section
end


section
end


section
end

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1 : (open scoped _root_.Classical in (
  ∀ (G : ProfiniteGrp.{0}) (A : Rep.{0} ℤ G),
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
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
  let Q := U H ⧸ M H J
  let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
  let R (t : U H) (x : A.V) := ∃ (n : ℕ+) (F : S) (b : B F) (a : B T),
    (d t.val).toAdd = e H • ((n : ℕ) : Z) ∧
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) ∧
    tr T F b.val = a.val ∧ v a = (e F : Z) ∧ tr H F b.val = x
  ∀ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, tr H J b.val = x.val) →
  (∀ (s t : U H) (x y z : B H), R s x.val → R t y.val → R (s*t) z.val →
    z - x - y ∈ W) →
  ∃ r : Additive Q →+ B H ⧸ W, ∀ (s : U H) (x : B H), R s x.val → r (Additive.ofMul (s : Q)) = x)) → (open scoped _root_.Classical in (
  ∀ (G : ProfiniteGrp.{0}) (A : Rep.{0} ℤ G),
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
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
  let Q := U H ⧸ M H J
  let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
  let R (t : U H) (x : A.V) := ∃ (n : ℕ+) (F : S) (b : B F) (a : B T),
    (d t.val).toAdd = e H • ((n : ℕ) : Z) ∧
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) ∧
    tr T F b.val = a.val ∧ v a = (e F : Z) ∧ tr H F b.val = x
  ∀ I L : S, U I = U H ⊓ d.ker → U L = U J ⊓ d.ker →
  let unit (x : A.V) := ∃ F : S, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
    ∃ (w : B F) (a : B T), w.val = x ∧ tr T F x = a.val ∧ v a = 0
  ∀ (s t : U H) (a b c : A.V), R s a → R t b → R (s*t) c →
  ∃ (f : U H) (g : Fin 3 → U H) (x : A.V) (y : Fin 3 → A.V), (d f.val).toAdd = (e H : Z) ∧
    (∀ i, d (g i).val = 1) ∧ unit x ∧ (∀ i, unit (y i)) ∧
    A.ρ f.val x - x = ∑ i, (A.ρ (g i).val (y i) - y i) ∧ tr I L x = a+b-c)) → (open scoped _root_.Classical in (
  ∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  let T : S := ⟨⊤, isClosed_univ⟩
  let M := fun H J : S => (U J).subgroupOf (U H)
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J : S) (b : A.V) => ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z), let e := fun H : S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z), (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J I L : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Finite (U H ⧸ M H J)],
  U I = U H ⊓ d.ker → U L = U J ⊓ d.ker →
  let unit := fun x : A.V => ∃ F : S, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
    ∃ (w : B F) (a : B T), w.val = x ∧ tr T F x = a.val ∧ v a = 0
  ∀ (f : U H) (g : Fin 3 → U H) (x : A.V) (y : Fin 3 → A.V),
  (d f.val).toAdd = (e H : Z) → (∀ i, d (g i).val = 1) → unit x → (∀ i, unit (y i)) →
  A.ρ f.val x - x = ∑ i, (A.ρ (g i).val (y i) - y i) →
  ∃ b : B J, tr H J b.val = tr I L x)) → (open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical _root_.IsMulCommutative in (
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
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
    let Q := U H ⧸ M H J
    let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
    ∀ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, tr H J b.val = x.val) →
    ∃ r : Additive Q →+ B H ⧸ W, ∀ (t : U H) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B H),
      (d t.val).toAdd = e H • ((n : ℕ) : Z) →
      U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) →
      tr T F b.val = a.val → v a = (e F : Z) → tr H F b.val = x.val →
      r (Additive.ofMul (t : Q)) = x
))) := by
  intro lift correction descent
  intro G A
  dsimp only
  intro d v hd ds vi vd vr cf H J fi hj normal fin W hW
  let K : ClosedSubgroup G := ⟨d.ker,isClosed_singleton.preimage hd⟩
  let I := H ⊓ K
  let L := J ⊓ K
  have obg_4 := lift G A d v hd ds vi vd vr H J hj W hW (by
    intro s t x y z hx hy hz
    obtain ⟨f,g,u,w,df,dg,uu,uw,star,eq⟩ :=
      correction G A d v hd ds vi vd vr H J hj I L rfl rfl s t x.val y.val z.val hx hy hz
    obtain ⟨b,hb⟩ := descent G A d v hd ds vi vd vr cf H J I L hj rfl rfl f g u w df dg uu uw star
    have hxyz : x+y-z ∈ W := (hW _).mpr ⟨b,hb.trans eq⟩
    simpa only [neg_sub,sub_add_eq_sub_sub] using W.neg_mem hxyz)
  obtain ⟨r,hr⟩ := obg_4
  refine ⟨r,?_⟩
  intro s n F b a x de sh tb va th
  exact hr s x ⟨n,F,b,a,de,sh,tb,va,th⟩

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G2

set_option maxHeartbeats 4000000 in
theorem glue : (open scoped _root_.Classical in (
  ∀ (G : ProfiniteGrp.{0}) (A : Rep.{0} ℤ G),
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
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
  let Q := U H ⧸ M H J
  let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
  let R (t : U H) (x : A.V) := ∃ (n : ℕ+) (F : S) (b : B F) (a : B T),
    (d t.val).toAdd = e H • ((n : ℕ) : Z) ∧
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) ∧
    tr T F b.val = a.val ∧ v a = (e F : Z) ∧ tr H F b.val = x
  ∀ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, tr H J b.val = x.val) →
  (∀ (s t : U H) (x y z : B H), R s x.val → R t y.val → R (s*t) z.val →
    z - x - y ∈ W) →
  ∃ r : Additive Q →+ B H ⧸ W, ∀ (s : U H) (x : B H), R s x.val → r (Additive.ofMul (s : Q)) = x)) → (open scoped _root_.Classical in (
  ∀ (G : ProfiniteGrp.{0}) (A : Rep.{0} ℤ G),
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
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
  let Q := U H ⧸ M H J
  let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
  let R (t : U H) (x : A.V) := ∃ (n : ℕ+) (F : S) (b : B F) (a : B T),
    (d t.val).toAdd = e H • ((n : ℕ) : Z) ∧
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) ∧
    tr T F b.val = a.val ∧ v a = (e F : Z) ∧ tr H F b.val = x
  ∀ I L : S, U I = U H ⊓ d.ker → U L = U J ⊓ d.ker →
  let unit (x : A.V) := ∃ F : S, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
    ∃ (w : B F) (a : B T), w.val = x ∧ tr T F x = a.val ∧ v a = 0
  ∀ (s t : U H) (a b c : A.V), R s a → R t b → R (s*t) c →
  ∃ (f : U H) (g : Fin 3 → U H) (x : A.V) (y : Fin 3 → A.V), (d f.val).toAdd = (e H : Z) ∧
    (∀ i, d (g i).val = 1) ∧ unit x ∧ (∀ i, unit (y i)) ∧
    A.ρ f.val x - x = ∑ i, (A.ρ (g i).val (y i) - y i) ∧ tr I L x = a+b-c)) → (open scoped _root_.Classical in (
  ∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  let T : S := ⟨⊤, isClosed_univ⟩
  let M := fun H J : S => (U J).subgroupOf (U H)
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J : S) (b : A.V) => ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z), let e := fun H : S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z), (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J I L : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Finite (U H ⧸ M H J)],
  U I = U H ⊓ d.ker → U L = U J ⊓ d.ker →
  let unit := fun x : A.V => ∃ F : S, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
    ∃ (w : B F) (a : B T), w.val = x ∧ tr T F x = a.val ∧ v a = 0
  ∀ (f : U H) (g : Fin 3 → U H) (x : A.V) (y : Fin 3 → A.V),
  (d f.val).toAdd = (e H : Z) → (∀ i, d (g i).val = 1) → unit x → (∀ i, unit (y i)) →
  A.ρ f.val x - x = ∑ i, (A.ρ (g i).val (y i) - y i) →
  ∃ b : B J, tr H J b.val = tr I L x)) → (open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical _root_.IsMulCommutative in (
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
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
    let Q := U H ⧸ M H J
    let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
    ∀ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, tr H J b.val = x.val) →
    ∃ r : Additive Q →+ B H ⧸ W, ∀ (t : U H) (n : ℕ+) (F : S) (b : B F) (a : B T) (x : B H),
      (d t.val).toAdd = e H • ((n : ℕ) : Z) →
      U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) →
      tr T F b.val = a.val → v a = (e F : Z) → tr H F b.val = x.val →
      r (Additive.ofMul (t : Q)) = x
))) :=
  fun h1 h2 h3 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1 h1 h2 h3

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.B1

set_option maxHeartbeats 16000000 in
theorem provider : (open scoped _root_.Classical in (
  ∀ (G : ProfiniteGrp.{0}) (A : Rep.{0} ℤ G),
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
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
  let Q := U H ⧸ M H J
  let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
  let R (t : U H) (x : A.V) := ∃ (n : ℕ+) (F : S) (b : B F) (a : B T),
    (d t.val).toAdd = e H • ((n : ℕ) : Z) ∧
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) ∧
    tr T F b.val = a.val ∧ v a = (e F : Z) ∧ tr H F b.val = x
  ∀ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, tr H J b.val = x.val) →
  (∀ (s t : U H) (x y z : B H), R s x.val → R t y.val → R (s*t) z.val →
    z - x - y ∈ W) →
  ∃ r : Additive Q →+ B H ⧸ W, ∀ (s : U H) (x : B H), R s x.val → r (Additive.ofMul (s : Q)) = x)) → (open scoped _root_.Classical in (
  ∀ (G : ProfiniteGrp.{0}) (A : Rep.{0} ℤ G),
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
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
  let Q := U H ⧸ M H J
  let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
  let R (t : U H) (x : A.V) := ∃ (n : ℕ+) (F : S) (b : B F) (a : B T),
    (d t.val).toAdd = e H • ((n : ℕ) : Z) ∧
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) ∧
    tr T F b.val = a.val ∧ v a = (e F : Z) ∧ tr H F b.val = x
  ∀ I L : S, U I = U H ⊓ d.ker → U L = U J ⊓ d.ker →
  let unit (x : A.V) := ∃ F : S, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
    ∃ (w : B F) (a : B T), w.val = x ∧ tr T F x = a.val ∧ v a = 0
  ∀ (s t : U H) (a b c : A.V), R s a → R t b → R (s*t) c →
  ∃ (f : U H) (g : Fin 3 → U H) (x : A.V) (y : Fin 3 → A.V), (d f.val).toAdd = (e H : Z) ∧
    (∀ i, d (g i).val = 1) ∧ unit x ∧ (∀ i, unit (y i)) ∧
    A.ρ f.val x - x = ∑ i, (A.ρ (g i).val (y i) - y i) ∧ tr I L x = a+b-c)) → (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (O:Type) [CommRing O] [IsDomain O] [HenselianLocalRing O] (p:ℕ),p.Prime →
  Nonempty (ResidueField O≃+*ZMod p) →
  ∀ (s:O) (u:Oˣ),maximalIdeal O=Ideal.span {s} → (u:O)*s^(p-1)=(p:O) → residue O (u:O)≠ -1 →
  ∀t:O,maximalIdeal O=Ideal.span {t} → ∀c:O,∃y:O,(1+t*y)^p=1+t^p*c)) → H1 := by
  intro h1 h2 h3
  refine ⟨h3, ?_⟩
  intro G A S U T M B tr Z d v e hd hs hv hn hx H J _ hJ _ _ Q l R
  exact ⟨h1 G A d v hd hs hv hn hx H J hJ, h2 G A d v hd hs hv hn hx H J hJ⟩

set_option maxHeartbeats 16000000 in
theorem consumer : H1 → (open scoped _root_.Classical in (
  ∀ (G : ProfiniteGrp.{0}) (A : Rep.{0} ℤ G),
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
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
  let Q := U H ⧸ M H J
  let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
  let R (t : U H) (x : A.V) := ∃ (n : ℕ+) (F : S) (b : B F) (a : B T),
    (d t.val).toAdd = e H • ((n : ℕ) : Z) ∧
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) ∧
    tr T F b.val = a.val ∧ v a = (e F : Z) ∧ tr H F b.val = x
  ∀ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, tr H J b.val = x.val) →
  (∀ (s t : U H) (x y z : B H), R s x.val → R t y.val → R (s*t) z.val →
    z - x - y ∈ W) →
  ∃ r : Additive Q →+ B H ⧸ W, ∀ (s : U H) (x : B H), R s x.val → r (Additive.ofMul (s : Q)) = x)) ∧ (open scoped _root_.Classical in (
  ∀ (G : ProfiniteGrp.{0}) (A : Rep.{0} ℤ G),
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
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
  let Q := U H ⧸ M H J
  let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
  let R (t : U H) (x : A.V) := ∃ (n : ℕ+) (F : S) (b : B F) (a : B T),
    (d t.val).toAdd = e H • ((n : ℕ) : Z) ∧
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) ∧
    tr T F b.val = a.val ∧ v a = (e F : Z) ∧ tr H F b.val = x
  ∀ I L : S, U I = U H ⊓ d.ker → U L = U J ⊓ d.ker →
  let unit (x : A.V) := ∃ F : S, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
    ∃ (w : B F) (a : B T), w.val = x ∧ tr T F x = a.val ∧ v a = 0
  ∀ (s t : U H) (a b c : A.V), R s a → R t b → R (s*t) c →
  ∃ (f : U H) (g : Fin 3 → U H) (x : A.V) (y : Fin 3 → A.V), (d f.val).toAdd = (e H : Z) ∧
    (∀ i, d (g i).val = 1) ∧ unit x ∧ (∀ i, unit (y i)) ∧
    A.ρ f.val x - x = ∑ i, (A.ρ (g i).val (y i) - y i) ∧ tr I L x = a+b-c)) ∧ (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (O:Type) [CommRing O] [IsDomain O] [HenselianLocalRing O] (p:ℕ),p.Prime →
  Nonempty (ResidueField O≃+*ZMod p) →
  ∀ (s:O) (u:Oˣ),maximalIdeal O=Ideal.span {s} → (u:O)*s^(p-1)=(p:O) → residue O (u:O)≠ -1 →
  ∀t:O,maximalIdeal O=Ideal.span {t} → ∀c:O,∃y:O,(1+t*y)^p=1+t^p*c)) := by
  intro h
  obtain ⟨h3, h⟩ := h
  exact ⟨fun G A d v hd hs hv hn hx H J _ hJ _ _ => (h G A d v hd hs hv hn hx H J hJ).1,
    fun G A d v hd hs hv hn hx H J _ hJ _ _ => (h G A d v hd hs hv hn hx H J hJ).2, h3⟩
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.B1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.B4

set_option maxHeartbeats 16000000 in
theorem provider : (open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical _root_.IsMulCommutative in (
  (
∀ (G: ProfiniteGrp.{0}) (A: Rep.{0} ℤ G),
  let S := ClosedSubgroup G
  let U := fun H: S => H.toSubgroup
  let T: S := ⟨⊤,isClosed_univ⟩
  let M := fun H J: S => (U J).subgroupOf (U H)
  letI: Module ℤ A.V := A.hV2
  let B := fun H: S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J: S) (b: A.V) => ∑ᶠ q: U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n: ℕ+, ZMod (n: ℕ))).range.topologicalClosure
  ∀ (d: G →* Multiplicative Z) (v: B T →+ Z), let e := fun H: S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m: ℤ, (m: Z) ∈ v.range) →
  (∀ (n: ℕ+) (x: B T), (v x).val n = 0 → ∃ y: B T, (n: ℕ) • v y = v x) →
  (∀ (H: S) [(U H).FiniteIndex] (z: Z),
    (∃ (a: B T) (b: B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  let P := {p: S × S // (U p.1).FiniteIndex ∧ p.2 ≤ p.1 ∧ (M p.1 p.2).Normal ∧ Finite (U p.1 ⧸ M p.1 p.2)}
  let H (p: P) := p.val.1
  let J (p: P) := p.val.2
  letI (p: P): (M (H p) (J p)).Normal := p.property.2.2.1
  let Q (p: P) := U (H p) ⧸ M (H p) (J p)
  let W (p: P) := AddSubgroup.closure {x: B (H p) | ∃ b: B (J p), tr (H p) (J p) b.val = x.val}
  ∀ r: ∀ p, Additive (Q p) →+ B (H p) ⧸ W p,
  (∀ p (t: U (H p)) (n: ℕ+) (F: S) (b: B F) (a: B T) (x: B (H p)),
    let l := QuotientGroup.mk' (M (H p) (J p) ⊓ (d.comp (U (H p)).subtype).ker)
    (d t.val).toAdd = e (H p) • ((n: ℕ): Z) →
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype) →
    tr T F b.val = a.val → v a = (e F: Z) → tr (H p) F b.val = x.val →
    r p (Additive.ofMul (t: Q p)) = x) →
  (∀ p, IsCyclic (Q p) → Function.Injective (r p)) →
  ∀ p, IsMulCommutative (Q p) → Function.Injective (r p) ∧
    ∀ s ∈ Subgroup.normalizer (H p: Set G) ⊓ Subgroup.normalizer (J p: Set G),
    ∀ (a b: U (H p)) (x y: B (H p)), b.val = s*a.val*s⁻¹ → y.val = A.ρ s x.val →
    r p (Additive.ofMul (a: Q p)) = x → r p (Additive.ofMul (b: Q p)) = y
))) → (open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical _root_.IsMulCommutative in (
  (
∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)], let Q := U H ⧸ M H J
    ∃ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, ∑ᶠ q : Q, A.ρ q.out.val b.val = x.val) ∧
      W.index ∣ Nat.card Q
))) → H4 := by
  intro h1 h2
  unfold H4
  intro G A S U T M B tr Z
  exact ⟨h1 G A,h2 G A⟩

set_option maxHeartbeats 16000000 in
theorem consumer : H4 → (open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical _root_.IsMulCommutative in (
  (
∀ (G: ProfiniteGrp.{0}) (A: Rep.{0} ℤ G),
  let S := ClosedSubgroup G
  let U := fun H: S => H.toSubgroup
  let T: S := ⟨⊤,isClosed_univ⟩
  let M := fun H J: S => (U J).subgroupOf (U H)
  letI: Module ℤ A.V := A.hV2
  let B := fun H: S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J: S) (b: A.V) => ∑ᶠ q: U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n: ℕ+, ZMod (n: ℕ))).range.topologicalClosure
  ∀ (d: G →* Multiplicative Z) (v: B T →+ Z), let e := fun H: S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m: ℤ, (m: Z) ∈ v.range) →
  (∀ (n: ℕ+) (x: B T), (v x).val n = 0 → ∃ y: B T, (n: ℕ) • v y = v x) →
  (∀ (H: S) [(U H).FiniteIndex] (z: Z),
    (∃ (a: B T) (b: B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  let P := {p: S × S // (U p.1).FiniteIndex ∧ p.2 ≤ p.1 ∧ (M p.1 p.2).Normal ∧ Finite (U p.1 ⧸ M p.1 p.2)}
  let H (p: P) := p.val.1
  let J (p: P) := p.val.2
  letI (p: P): (M (H p) (J p)).Normal := p.property.2.2.1
  let Q (p: P) := U (H p) ⧸ M (H p) (J p)
  let W (p: P) := AddSubgroup.closure {x: B (H p) | ∃ b: B (J p), tr (H p) (J p) b.val = x.val}
  ∀ r: ∀ p, Additive (Q p) →+ B (H p) ⧸ W p,
  (∀ p (t: U (H p)) (n: ℕ+) (F: S) (b: B F) (a: B T) (x: B (H p)),
    let l := QuotientGroup.mk' (M (H p) (J p) ⊓ (d.comp (U (H p)).subtype).ker)
    (d t.val).toAdd = e (H p) • ((n: ℕ): Z) →
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U (H p)).subtype) →
    tr T F b.val = a.val → v a = (e F: Z) → tr (H p) F b.val = x.val →
    r p (Additive.ofMul (t: Q p)) = x) →
  (∀ p, IsCyclic (Q p) → Function.Injective (r p)) →
  ∀ p, IsMulCommutative (Q p) → Function.Injective (r p) ∧
    ∀ s ∈ Subgroup.normalizer (H p: Set G) ⊓ Subgroup.normalizer (J p: Set G),
    ∀ (a b: U (H p)) (x y: B (H p)), b.val = s*a.val*s⁻¹ → y.val = A.ρ s x.val →
    r p (Additive.ofMul (a: Q p)) = x → r p (Additive.ofMul (b: Q p)) = y
))) ∧ (open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical in open scoped _root_.Classical _root_.IsMulCommutative in (
  (
∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)], let Q := U H ⧸ M H J
    ∃ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, ∑ᶠ q : Q, A.ρ q.out.val b.val = x.val) ∧
      W.index ∣ Nat.card Q
))) := by
  intro h
  unfold H4 at h
  exact ⟨fun G A => (h G A).1,fun G _ _ _ _ _ _ A => (h (ProfiniteGrp.of G) A).2⟩
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1.B4

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1.H3 :=
  fun h1 h2 h3 h4 =>
    ⟨(G1.glue (G2.glue (B1.consumer h1).1 (B1.consumer h1).2.1 h2) h3 (B4.consumer h4).1 (B4.consumer h4).2), (B1.consumer h1).2.2⟩

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2_H1_R1_H3_R1
