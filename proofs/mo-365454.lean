import OMAStatements.S_mo_365454

/-!
# The coordinate Hopf algebra of the affine group of the line

`Aff k` is the commutative algebra `k[a, a⁻¹, b]`, realised as the monoid algebra of
`Multiplicative ℤ × Multiplicative ℕ` behind a type synonym (so that it does not pick up Mathlib's
bialgebra structure on a monoid algebra, in which every monomial is group-like), with
`Δ a = a ⊗ a`, `Δ b = a ⊗ b + b ⊗ 1`, `ε a = 1`, `ε b = 0`, `S a = a⁻¹`, `S b = -(a⁻¹ b)`.
For every group `Q`, every `t : Q` and every `c : k` there is a bialgebra homomorphism
`Aff.phi k t c : Aff k →ₐc[k] MonoidAlgebra k Q` with `a ↦ t` and `b ↦ c • (1 - t)`.
-/

open scoped TensorProduct

namespace Mo365454

universe u

/-- The monoid of monomials: `(i, j)` stands for `a ^ i * b ^ j`. -/
abbrev AffM : Type := Multiplicative ℤ × Multiplicative ℕ

/-- Carrier of the Hopf algebra `k[a, a⁻¹, b]` (functions on the affine group of the line). -/
def Aff (k : Type u) [Field k] : Type u := MonoidAlgebra k AffM

variable (k : Type u) [Field k]

noncomputable instance : CommRing (Aff k) := inferInstanceAs (CommRing (MonoidAlgebra k AffM))
noncomputable instance : Algebra k (Aff k) := inferInstanceAs (Algebra k (MonoidAlgebra k AffM))

namespace Aff

/-- The generator `a`. -/
noncomputable def a : Aff k := MonoidAlgebra.of k AffM (Multiplicative.ofAdd 1, 1)

/-- The inverse of `a`. -/
noncomputable def a' : Aff k := MonoidAlgebra.of k AffM (Multiplicative.ofAdd (-1), 1)

/-- The generator `b`. -/
noncomputable def b : Aff k := MonoidAlgebra.of k AffM (1, Multiplicative.ofAdd 1)

theorem a_mul_a' : a k * a' k = 1 := by
  change MonoidAlgebra.of k AffM _ * MonoidAlgebra.of k AffM _ = 1
  rw [← map_mul, ← map_one (MonoidAlgebra.of k AffM)]
  congr 1

theorem a'_mul_a : a' k * a k = 1 := by rw [mul_comm, a_mul_a']

/-- `a` as a unit. -/
noncomputable def aUnit : (Aff k)ˣ := ⟨a k, a' k, a_mul_a' k, a'_mul_a k⟩

variable {k}

section homOut
variable {B : Type*} [Semiring B] [Algebra k B]

/-- The algebra homomorphism out of `Aff k` sending `a` to the unit `x` and `b` to `y`, for
commuting `x` and `y`. -/
noncomputable def homOut (x : Bˣ) (y : B) (h : Commute (x : B) y) : Aff k →ₐ[k] B :=
  MonoidAlgebra.lift k B AffM
    (MonoidHom.noncommCoprod ((Units.coeHom B).comp (zpowersHom Bˣ x)) (powersHom B y)
      (fun m n => by
        change Commute ((x ^ (Multiplicative.toAdd m) : Bˣ) : B) (y ^ (Multiplicative.toAdd n))
        exact (h.units_zpow_left _).pow_right _))

@[simp] theorem homOut_a (x : Bˣ) (y : B) (h : Commute (x : B) y) : homOut x y h (a k) = x := by
  change MonoidAlgebra.lift k B AffM _ (MonoidAlgebra.of k AffM _) = _
  rw [MonoidAlgebra.lift_of]; simp

@[simp] theorem homOut_b (x : Bˣ) (y : B) (h : Commute (x : B) y) : homOut x y h (b k) = y := by
  change MonoidAlgebra.lift k B AffM _ (MonoidAlgebra.of k AffM _) = _
  rw [MonoidAlgebra.lift_of]; simp

/-- Two algebra homomorphisms out of `Aff k` that agree on `a` and on `b` are equal. -/
theorem hom_ext_ab {f g : Aff k →ₐ[k] B} (ha : f (a k) = g (a k)) (hb : f (b k) = g (b k)) :
    f = g := by
  have key : ((f : Aff k →* B).comp (MonoidAlgebra.of k AffM)) =
      ((g : Aff k →* B).comp (MonoidAlgebra.of k AffM)) := by
    apply MonoidHom.ext
    rintro ⟨x, y⟩
    have hx : ((f : Aff k →* B).comp (MonoidAlgebra.of k AffM)).comp (MonoidHom.inl _ _) =
        ((g : Aff k →* B).comp (MonoidAlgebra.of k AffM)).comp (MonoidHom.inl _ _) :=
      MonoidHom.ext_mint ha
    have hy : ((f : Aff k →* B).comp (MonoidAlgebra.of k AffM)).comp (MonoidHom.inr _ _) =
        ((g : Aff k →* B).comp (MonoidAlgebra.of k AffM)).comp (MonoidHom.inr _ _) :=
      MonoidHom.ext_mnat hb
    have hxy : ((x, y) : AffM) = (x, 1) * (1, y) := by simp
    rw [hxy, map_mul, map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hx x) (DFunLike.congr_fun hy y)
  exact MonoidAlgebra.algHom_ext' key (Subsingleton.elim _ _)

end homOut

/-! ### The bialgebra structure -/

/-- The unit `a ⊗ a` of `Aff k ⊗ Aff k`. -/
noncomputable def aa : (Aff k ⊗[k] Aff k)ˣ :=
  ⟨a k ⊗ₜ a k, a' k ⊗ₜ a' k,
    by rw [Algebra.TensorProduct.tmul_mul_tmul, a_mul_a', Algebra.TensorProduct.one_def],
    by rw [Algebra.TensorProduct.tmul_mul_tmul, a'_mul_a, Algebra.TensorProduct.one_def]⟩

/-- The comultiplication as an algebra homomorphism: `a ↦ a ⊗ a`, `b ↦ a ⊗ b + b ⊗ 1`. -/
noncomputable def comulHom : Aff k →ₐ[k] Aff k ⊗[k] Aff k :=
  homOut aa (a k ⊗ₜ b k + b k ⊗ₜ 1) (Commute.all _ _)

/-- The counit as an algebra homomorphism: `a ↦ 1`, `b ↦ 0`. -/
noncomputable def counitHom : Aff k →ₐ[k] k := homOut 1 0 (Commute.all _ _)

@[simp] theorem comulHom_a : comulHom (a k) = a k ⊗ₜ a k := by simp [comulHom, aa]
@[simp] theorem comulHom_b : comulHom (b k) = a k ⊗ₜ b k + b k ⊗ₜ 1 := by simp [comulHom]
@[simp] theorem counitHom_a : counitHom (a k) = 1 := by simp [counitHom]
@[simp] theorem counitHom_b : counitHom (b k) = 0 := by simp [counitHom]

end Aff

open Aff in
noncomputable instance instBialgebraAff : Bialgebra k (Aff k) :=
  Bialgebra.ofAlgHom comulHom counitHom
    (by
      apply hom_ext_ab
      · simp
      · simp [TensorProduct.tmul_add, TensorProduct.add_tmul, Algebra.TensorProduct.one_def,
          add_assoc])
    (by
      apply hom_ext_ab
      · simp
      · simp)
    (by
      apply hom_ext_ab
      · simp
      · simp)

namespace Aff

variable {k}

@[simp] theorem comul_a : Coalgebra.comul (R := k) (a k) = a k ⊗ₜ[k] a k := comulHom_a
@[simp] theorem counit_a : Coalgebra.counit (R := k) (a k) = 1 := counitHom_a
@[simp] theorem counit_b : Coalgebra.counit (R := k) (b k) = 0 := counitHom_b

variable (k) in
theorem comul_b :
    Coalgebra.comul (R := k) (b k) = a k ⊗ₜ[k] b k + b k ⊗ₜ[k] (1 : Aff k) := comulHom_b

/-! ### The antipode -/

/-- The antipode as an algebra homomorphism: `a ↦ a⁻¹`, `b ↦ -(a⁻¹ b)`. -/
noncomputable def antipodeHom : Aff k →ₐ[k] Aff k :=
  homOut (aUnit k)⁻¹ (-(a' k * b k)) (Commute.all _ _)

@[simp] theorem antipodeHom_a : antipodeHom (a k) = a' k := by simp [antipodeHom, aUnit]
@[simp] theorem antipodeHom_b : antipodeHom (b k) = -(a' k * b k) := by simp [antipodeHom]

end Aff

open Aff in
noncomputable instance instHopfAlgebraAff : HopfAlgebra k (Aff k) :=
  HopfAlgebra.ofAlgHom antipodeHom
    (by
      apply hom_ext_ab
      · simp
        erw [Algebra.TensorProduct.lift_tmul]
        simp [a'_mul_a]
      · simp [comul_b]
        erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
        simp)
    (by
      apply hom_ext_ab
      · simp [a_mul_a']
      · simp [comul_b, ← mul_assoc, a_mul_a'])

namespace Aff

variable {k}

/-! ### Bialgebra homomorphisms to a group algebra -/

section phi
variable {Q : Type u} [Group Q]

/-- The group element `t` as a unit of the group algebra. -/
noncomputable def tUnit (t : Q) : (MonoidAlgebra k Q)ˣ :=
  ⟨MonoidAlgebra.of k Q t, MonoidAlgebra.of k Q t⁻¹,
    by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩

/-- The algebra homomorphism `a ↦ t`, `b ↦ c • (1 - t)`. -/
noncomputable def phiHom (t : Q) (c : k) : Aff k →ₐ[k] MonoidAlgebra k Q :=
  homOut (tUnit t) (c • (1 - MonoidAlgebra.of k Q t))
    (by
      change Commute (MonoidAlgebra.of k Q t) (c • (1 - MonoidAlgebra.of k Q t))
      exact ((Commute.one_right _).sub_right (Commute.refl _)).smul_right c)

variable (k) in
/-- The bialgebra map `a ↦ t`, `b ↦ c • (1 - t)` into a group algebra. -/
noncomputable def phi (t : Q) (c : k) : Aff k →ₐc[k] MonoidAlgebra k Q :=
  BialgHom.ofAlgHom (phiHom t c)
    (by
      apply hom_ext_ab
      · simp [phiHom, tUnit]
      · simp [phiHom, tUnit])
    (by
      apply hom_ext_ab
      · simp [phiHom, tUnit]
      · simp [phiHom, tUnit, comul_b, TensorProduct.tmul_sub, TensorProduct.sub_tmul,
          TensorProduct.smul_tmul', smul_sub, Algebra.TensorProduct.one_def])

variable (k) in
theorem phi_a (t : Q) (c : k) : phi k t c (a k) = MonoidAlgebra.of k Q t := by
  simp [phi, phiHom, tUnit]

variable (k) in
theorem phi_b (t : Q) (c : k) : phi k t c (b k) = c • (1 - MonoidAlgebra.of k Q t) := by
  simp [phi, phiHom]

end phi

end Aff

end Mo365454

namespace Mo365454

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidAlgebra OMA.S_mo_365454

universe u

/-- The coefficient of the identity element of the group, as a linear functional. -/
noncomputable def coeffOne (k : Type u) [Field k] (Q : Type u) [Group Q] :
    MonoidAlgebra k Q →ₗ[k] k :=
  (Finsupp.lapply (1 : Q)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

lemma coeffOne_one (k : Type u) [Field k] (Q : Type u) [Group Q] :
    coeffOne k Q 1 = 1 := by
  classical
  simp [coeffOne, MonoidAlgebra.one_def]

lemma coeffOne_of (k : Type u) [Field k] (Q : Type u) [Group Q] {t : Q} (ht : t ≠ 1) :
    coeffOne k Q (MonoidAlgebra.of k Q t) = 0 := by
  classical
  simp [coeffOne, MonoidAlgebra.of_apply, ht]

/-- The algebraic core: a bialgebra map into `k[Q × Q]` cannot project to the two given maps. -/
theorem no_lift (k : Type u) [Field k] (A : Type u) [Ring A] [HopfAlgebra k A] (a b : A)
    (hb : Coalgebra.comul (R := k) b = a ⊗ₜ[k] b + b ⊗ₜ[k] (1 : A))
    (Q : Type u) [Group Q] (t : Q) (ht : t ≠ 1)
    (Ψ : A →ₐc[k] MonoidAlgebra k (Q × Q))
    (h1a : mapDomainBialgHom k (MonoidHom.fst Q Q) (Ψ a) = MonoidAlgebra.of k Q t)
    (h1b : mapDomainBialgHom k (MonoidHom.fst Q Q) (Ψ b) = 0)
    (h2a : mapDomainBialgHom k (MonoidHom.snd Q Q) (Ψ a) = MonoidAlgebra.of k Q t)
    (h2b : mapDomainBialgHom k (MonoidHom.snd Q Q) (Ψ b) = 1 - MonoidAlgebra.of k Q t) :
    False := by
  set π₁ := mapDomainBialgHom k (MonoidHom.fst Q Q) with hπ₁
  set π₂ := mapDomainBialgHom k (MonoidHom.snd Q Q) with hπ₂
  have hβ : Coalgebra.comul (R := k) (Ψ b) = Ψ a ⊗ₜ[k] Ψ b + Ψ b ⊗ₜ[k] 1 := by
    have h := congrArg (fun f => f b) (CoalgHomClass.map_comp_comul (R := k) Ψ)
    simp only [LinearMap.coe_comp, Function.comp_apply, hb, map_add, TensorProduct.map_tmul] at h
    simpa using h.symm
  have e1 : TensorProduct.map (π₁ : MonoidAlgebra k (Q × Q) →ₗ[k] MonoidAlgebra k Q)
      (π₂ : MonoidAlgebra k (Q × Q) →ₗ[k] MonoidAlgebra k Q) (Coalgebra.comul (R := k) (Ψ b))
      = MonoidAlgebra.of k Q t ⊗ₜ[k] (1 - MonoidAlgebra.of k Q t) := by
    rw [hβ]
    simp [h1a, h1b, h2b]
  have e2 : TensorProduct.map (π₂ : MonoidAlgebra k (Q × Q) →ₗ[k] MonoidAlgebra k Q)
      (π₁ : MonoidAlgebra k (Q × Q) →ₗ[k] MonoidAlgebra k Q) (Coalgebra.comul (R := k) (Ψ b))
      = (1 - MonoidAlgebra.of k Q t) ⊗ₜ[k] (1 : MonoidAlgebra k Q) := by
    rw [hβ]
    simp [h2a, h1b, h2b]
  have hc : TensorProduct.comm k _ _ (Coalgebra.comul (R := k) (Ψ b))
      = Coalgebra.comul (R := k) (Ψ b) := Coalgebra.comm_comul k (Ψ b)
  have e3 : (1 - MonoidAlgebra.of k Q t) ⊗ₜ[k] (1 : MonoidAlgebra k Q)
      = (1 - MonoidAlgebra.of k Q t) ⊗ₜ[k] MonoidAlgebra.of k Q t := by
    rw [← e2, ← hc, TensorProduct.map_comm, e1, TensorProduct.comm_tmul]
  have h := congrArg (fun x => LinearMap.mul' k k
    (TensorProduct.map (coeffOne k Q) (coeffOne k Q) x)) e3
  have h0 : coeffOne k Q (MonoidAlgebra.single t (1 : k)) = 0 := by
    simpa [MonoidAlgebra.of_apply] using coeffOne_of k Q ht
  simp [coeffOne_one, h0] at h

/-- The product of two copies of a group in `GrpCat`, as a limit binary fan. -/
noncomputable def prodIsLimit (Q : Type u) [Group Q] :
    IsLimit (BinaryFan.mk (GrpCat.ofHom (MonoidHom.fst Q Q)) (GrpCat.ofHom (MonoidHom.snd Q Q))) :=
  BinaryFan.isLimitMk
    (fun s => GrpCat.ofHom (MonoidHom.prod s.fst.hom s.snd.hom))
    (fun s => by ext x; rfl)
    (fun s => by ext x; rfl)
    (fun s m h₁ h₂ => by
      have e₁ := fun x => congrArg (fun f => f.hom x) h₁
      have e₂ := fun x => congrArg (fun f => f.hom x) h₂
      ext x
      · simpa using e₁ x
      · simpa using e₂ x)

/-- If a Hopf algebra `A` has an element `b` with `Δ b = a ⊗ b + b ⊗ 1` and two bialgebra maps to
`k[Q]` sending `a` to the same non-identity group element `t`, and `b` to `0` and to `1 - t`,
then `G ↦ k[G]` is not a right adjoint. -/
theorem core (k : Type u) [Field k] (A : Type u) [Ring A] [HopfAlgebra k A] (a b : A)
    (hb : Coalgebra.comul (R := k) b = a ⊗ₜ[k] b + b ⊗ₜ[k] (1 : A))
    (Q : Type u) [Group Q] (t : Q) (ht : t ≠ 1)
    (φ₀ φ₁ : A →ₐc[k] MonoidAlgebra k Q)
    (h0a : φ₀ a = MonoidAlgebra.of k Q t) (h0b : φ₀ b = 0)
    (h1a : φ₁ a = MonoidAlgebra.of k Q t) (h1b : φ₁ b = 1 - MonoidAlgebra.of k Q t) :
    ¬ (groupHopfAlgebra k).IsRightAdjoint := by
  intro h
  have := h
  have hlim := mapIsLimitOfPreservesOfIsLimit (groupHopfAlgebra k) _ _ (prodIsLimit Q)
  obtain ⟨Φ, hΦ₁, hΦ₂⟩ := BinaryFan.IsLimit.lift' hlim (HopfAlgCat.ofHom φ₀) (HopfAlgCat.ofHom φ₁)
  have e₁ : ∀ x : A, mapDomainBialgHom k (MonoidHom.fst Q Q) (Φ.toBialgHom x) = φ₀ x := fun x =>
    congrArg (fun f => f.toBialgHom x) hΦ₁
  have e₂ : ∀ x : A, mapDomainBialgHom k (MonoidHom.snd Q Q) (Φ.toBialgHom x) = φ₁ x := fun x =>
    congrArg (fun f => f.toBialgHom x) hΦ₂
  exact no_lift k A a b hb Q t ht Φ.toBialgHom
    ((e₁ a).trans h0a) ((e₁ b).trans h0b) ((e₂ a).trans h1a) ((e₂ b).trans h1b)

end Mo365454

namespace Mo365454

open CategoryTheory OMA.S_mo_365454

universe u

/-- The group with two elements, in the universe `u`. -/
abbrev Q2 : Type u := ULift.{u} (Multiplicative (ZMod 2))

theorem t_ne_one : (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : Q2.{u}) ≠ 1 := by
  intro h
  have h' := congrArg ULift.down h
  revert h'
  decide

/-- For every field `k`, the functor `G ↦ k[G]` from groups to Hopf algebras is not a right
adjoint: it does not preserve the product of two copies of the group with two elements. -/
theorem not_isRightAdjoint (k : Type u) [Field k] : ¬ (groupHopfAlgebra k).IsRightAdjoint :=
  core k (Aff k) (Aff.a k) (Aff.b k) (Aff.comul_b k) Q2 _ t_ne_one
    (Aff.phi k _ 0) (Aff.phi k _ 1)
    (Aff.phi_a k _ 0) (by rw [Aff.phi_b]; simp) (Aff.phi_a k _ 1) (by rw [Aff.phi_b]; simp)

theorem not_forall : ¬ (∀ (k : Type u) [Field k], (groupHopfAlgebra k).IsRightAdjoint) :=
  fun h => not_isRightAdjoint (ULift.{u} ℚ) (h (ULift.{u} ℚ))

end Mo365454

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365454.main) := Mo365454.not_forall
