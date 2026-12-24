import Catalogue.GaussianIntegers
import Catalogue.Properties.Support.Rings
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! The properties of the Gaussian integers `ℤ[i] = ℤ[x]/(x^2 + 1)` that the record O000959 asserts.

The ring `ℤ[x]/(x^2 + 1)` is isomorphic to Mathlib's Gaussian integers `GaussianInt`, the ring
`ℤ√-1`, by the isomorphism that sends the class of `x` to `√-1` (`equivGaussianInt`), and Mathlib
proves that `GaussianInt` is a Euclidean domain, with the norm `N(a + bi) = a^2 + b^2` as Euclidean
function.

* `ℤ[i]` is unital, associative, and commutative (`isUnital`, `isAssociative`, `isCommutative`).
* `ℤ[i]` is an integral domain (`isIntegralDomain`), a Euclidean domain (`isEuclideanDomain`), and
  hence a principal ideal domain (`isPrincipalIdealDomain`), a unique factorization domain
  (`isUniqueFactorizationDomain`), a Dedekind domain (`isDedekindDomain`), noetherian
  (`isNoetherianRing`), and reduced (`isReducedRing`).
* `ℤ[i]` is not a field (`not_isField`), hence not Artinian (`not_isArtinianRing`), not local, since
  `3 + (-2) = 1` and neither `3` nor `-2` is a unit (`not_isLocal`), and infinite
  (`not_isFiniteRing`). -/

namespace Catalogue.GaussianIntegers

open Polynomial Properties

/-- The class of `x` in `ℤ[x]/(x^2 + 1)` squares to `-1`. -/
private theorem root_mul_root :
    AdjoinRoot.root (X ^ 2 + 1 : ℤ[X]) * AdjoinRoot.root (X ^ 2 + 1 : ℤ[X]) =
      ((-1 : ℤ) : AdjoinRoot (X ^ 2 + 1 : ℤ[X])) := by
  have := AdjoinRoot.isRoot_root (X ^ 2 + 1 : ℤ[X])
  simp only [IsRoot, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one, eval_add,
    eval_pow, eval_X, eval_one] at this
  push_cast
  linear_combination this

/-- The homomorphism `ℤ[x]/(x^2 + 1) → ℤ√-1` that sends the class of `x` to `√-1`. -/
noncomputable def toGaussianInt : GaussianIntegers →+* GaussianInt :=
  AdjoinRoot.lift (Int.castRingHom GaussianInt) Zsqrtd.sqrtd (by simp [sq])

/-- The homomorphism `ℤ√-1 → ℤ[x]/(x^2 + 1)` that sends `√-1` to the class of `x`. -/
noncomputable def ofGaussianInt : GaussianInt →+* GaussianIntegers :=
  Zsqrtd.lift ⟨AdjoinRoot.root _, root_mul_root⟩

/-- The Gaussian integers `ℤ[x]/(x^2 + 1)` are isomorphic to Mathlib's `ℤ√-1`, by the isomorphism
that sends the class of `x` to `√-1`. -/
noncomputable def equivGaussianInt : GaussianIntegers ≃+* GaussianInt :=
  RingEquiv.ofRingHom toGaussianInt ofGaussianInt
    (Zsqrtd.lift.symm.injective (Subtype.ext (by
      change toGaussianInt (ofGaussianInt Zsqrtd.sqrtd) = Zsqrtd.sqrtd
      simp [ofGaussianInt, toGaussianInt])))
    (by
      have h := AdjoinRoot.algHom_ext (g₁ := (ofGaussianInt.comp toGaussianInt).toIntAlgHom)
        (g₂ := AlgHom.id ℤ GaussianIntegers) (by
          change ofGaussianInt (toGaussianInt (AdjoinRoot.root _)) = AdjoinRoot.root _
          simp [ofGaussianInt, toGaussianInt])
      exact congrArg AlgHom.toRingHom h)

/-- The Gaussian integers `ℤ[i]` are unital, with identity `1`. -/
theorem isUnital : Properties.IsUnital GaussianIntegers :=
  isUnital_of_mulOneClass

/-- The Gaussian integers `ℤ[i]` are associative. -/
theorem isAssociative : IsAssociative GaussianIntegers :=
  isAssociative_of_semigroup

/-- The Gaussian integers `ℤ[i]` are commutative. -/
theorem isCommutative : IsCommutative GaussianIntegers :=
  isCommutative_of_commMagma

instance : IsDomain GaussianIntegers :=
  MulEquiv.isDomain GaussianInt equivGaussianInt.toMulEquiv

instance : IsPrincipalIdealRing GaussianIntegers :=
  IsPrincipalIdealRing.of_surjective equivGaussianInt.symm.toRingHom equivGaussianInt.symm.surjective

/-- The Gaussian integers `ℤ[i]` form an integral domain. -/
theorem isIntegralDomain : IsIntegralDomain GaussianIntegers :=
  ⟨isCommutative, inferInstance⟩

/-- The Gaussian integers `ℤ[i]` form a Euclidean domain, being isomorphic to Mathlib's Euclidean
domain `ℤ√-1`. -/
theorem isEuclideanDomain : IsEuclideanDomain GaussianIntegers :=
  isEuclideanDomain_of_ringEquiv equivGaussianInt

/-- The Gaussian integers `ℤ[i]` form a principal ideal domain. -/
theorem isPrincipalIdealDomain : IsPrincipalIdealDomain GaussianIntegers :=
  ⟨inferInstance, inferInstance⟩

/-- The Gaussian integers `ℤ[i]` form a unique factorization domain. -/
theorem isUniqueFactorizationDomain : IsUniqueFactorizationDomain GaussianIntegers :=
  ⟨inferInstance, inferInstance⟩

/-- The Gaussian integers `ℤ[i]` form a Dedekind domain. -/
theorem isDedekindDomain : IsDedekindDomain GaussianIntegers :=
  inferInstance

/-- The Gaussian integers `ℤ[i]` form a noetherian ring. -/
theorem isNoetherianRing : IsNoetherianRing GaussianIntegers :=
  inferInstance

/-- The Gaussian integers `ℤ[i]` form a reduced ring. -/
theorem isReducedRing : IsReducedRing GaussianIntegers :=
  inferInstanceAs (IsReduced GaussianIntegers)

/-- The Gaussian integers `ℤ[i]` do not form a field, since `2` is not a unit. -/
theorem not_isField : ¬Properties.IsField GaussianIntegers :=
  not_isField_of_basis GaussianIntegers.basis

/-- The Gaussian integers `ℤ[i]` do not form an Artinian ring. -/
theorem not_isArtinianRing : ¬IsArtinianRing GaussianIntegers :=
  not_isArtinianRing_of_not_isField not_isField

/-- The Gaussian integers `ℤ[i]` do not form a local ring, since `3 + (-2) = 1` and neither `3`
nor `-2` is a unit. -/
theorem not_isLocal : ¬IsLocal GaussianIntegers :=
  not_isLocal_of_add_eq_one (a := ((3 : ℕ) : GaussianIntegers)) (b := -((2 : ℕ) : GaussianIntegers))
    (by push_cast; ring) (not_isUnit_natCast_of_basis GaussianIntegers.basis (by norm_num))
    (fun h => not_isUnit_natCast_of_basis GaussianIntegers.basis (le_refl 2) (by simpa using h.neg))

/-- The Gaussian integers `ℤ[i]` are infinite. -/
theorem not_isFiniteRing : ¬IsFiniteRing GaussianIntegers :=
  not_finite_of_basis_int GaussianIntegers.basis

end Catalogue.GaussianIntegers
