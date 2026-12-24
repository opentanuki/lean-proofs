import Catalogue.DualNumbers
import Catalogue.Properties.Support.Hypercomplex

/-! The properties of the dual numbers `R[ε]/(ε^2)` that the record O000305 asserts.

* The dual numbers are a commutative ring, so they are unital, associative, and commutative over
  every commutative ring (`isUnital`, `isAssociative`, `isCommutative`).
* `ε ≠ 0` and `εε = 0` (`epsilon_mul_self`), so they are not a division algebra over any
  commutative ring (`not_isDivisionAlgebra`) and not semisimple over any field
  (`not_isSemisimple`).
* Over a field, `a + bε` with `a ≠ 0` has the inverse `a⁻¹ - a⁻² b ε`
  (`isUnit_of_constantCoeff_ne_zero`), so the dual numbers are local (`isLocal`), and the linear
  form taking the coefficient of `ε` makes them Frobenius (`isFrobenius`). -/

namespace Catalogue

open OpenTanuki Properties Polynomial

namespace DualNumbers

/-- The polynomial `X ^ 2` has degree at most `2`. -/
private theorem hdeg (R : Type*) [CommRing R] : (X ^ 2 : R[X]).degree ≤ 2 := by compute_degree!

/-- The polynomial `X ^ 2` has coefficient `1` at `X^2`. -/
private theorem hcoeff (R : Type*) [CommRing R] : (X ^ 2 : R[X]).coeff 2 = 1 := by simp

/-- The dual numbers are unital, with identity `1`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (DualNumbers R) :=
  ⟨⟨1, fun x => ⟨one_mul x, mul_one x⟩⟩⟩

/-- The dual numbers are associative over every commutative ring. -/
theorem isAssociative (R : Type*) [CommRing R] : Properties.IsAssociative (DualNumbers R) :=
  isAssociative_iff.2 mul_assoc

/-- The dual numbers are commutative over every commutative ring. -/
theorem isCommutative (R : Type*) [CommRing R] : Properties.IsCommutative (DualNumbers R) :=
  isCommutative_iff.2 mul_comm

/-- The class `ε` of `X` satisfies `εε = 0`. -/
theorem epsilon_mul_self (R : Type*) [CommRing R] :
    AdjoinRoot.root (X ^ 2 : R[X]) * AdjoinRoot.root (X ^ 2 : R[X]) = 0 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 : R[X])
  simp only [eval₂_X_pow] at h
  rw [← sq]
  exact h

/-- Over a nonzero ring, `ε ≠ 0`. -/
theorem epsilon_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    AdjoinRoot.root (X ^ 2 : R[X]) ≠ 0 := by
  rw [show AdjoinRoot.root (X ^ 2 : R[X]) = AdjoinRoot.of (X ^ 2 : R[X]) 0 +
    AdjoinRoot.of (X ^ 2 : R[X]) 1 * AdjoinRoot.root (X ^ 2 : R[X]) by simp, Ne,
    AdjoinRootTwo.add_mul_root_eq_zero (hdeg R) (hcoeff R)]
  exact fun h => one_ne_zero h.2

/-- The dual numbers are not a division algebra over any commutative ring. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] :
    ¬Properties.IsDivisionAlgebra (DualNumbers R) := by
  intro h
  have : Nontrivial (DualNumbers R) := h.1
  have : Nontrivial R := Module.nontrivial R (DualNumbers R)
  exact not_isDivisionAlgebra_of_mul_eq_zero (epsilon_ne_zero R) (epsilon_ne_zero R)
    (epsilon_mul_self R) h

/-- The dual numbers are not semisimple over any field. -/
theorem not_isSemisimple (K : Type*) [Field K] : ¬Properties.IsSemisimple (DualNumbers K) :=
  not_isSemisimple_of_mul_self_eq_zero (epsilon_ne_zero K) (epsilon_mul_self K)

/-- The constant coefficient `a + bε ↦ a`, a ring homomorphism to `R`. -/
noncomputable def constantCoeff (R : Type*) [CommRing R] : DualNumbers R →+* R :=
  AdjoinRoot.lift (RingHom.id R) 0 (by simp)

/-- The constant coefficient of `a + bε` is `a`. -/
theorem constantCoeff_add_mul_root {R : Type*} [CommRing R] (a b : R) :
    constantCoeff R (AdjoinRoot.of (X ^ 2 : R[X]) a + AdjoinRoot.of (X ^ 2 : R[X]) b *
      AdjoinRoot.root (X ^ 2 : R[X])) = a := by
  simp [constantCoeff]

/-- Over a field, a dual number `a + bε` with `a ≠ 0` is a unit, with inverse `a⁻¹ - a⁻² b ε`. -/
theorem isUnit_of_constantCoeff_ne_zero {K : Type*} [Field K] (x : DualNumbers K)
    (hx : constantCoeff K x ≠ 0) : IsUnit x := by
  rw [AdjoinRootTwo.eq_add_mul_root (hdeg K) (hcoeff K) x] at hx ⊢
  rw [constantCoeff_add_mul_root] at hx
  set a := (monicQuotientBasis (X ^ 2 : K[X]) 2 (hdeg K) (hcoeff K)).repr x 0
  set b := (monicQuotientBasis (X ^ 2 : K[X]) 2 (hdeg K) (hcoeff K)).repr x 1
  set r := AdjoinRoot.root (X ^ 2 : K[X])
  set f := AdjoinRoot.of (X ^ 2 : K[X])
  refine IsUnit.of_mul_eq_one (f a⁻¹ - f a⁻¹ * f a⁻¹ * f b * r) ?_
  have ha : f a * f a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  linear_combination (1 - f a⁻¹ * f b * r) * ha - (f a⁻¹ * f a⁻¹ * f b * f b) * epsilon_mul_self K

/-- The dual numbers are local over every field. -/
theorem isLocal (K : Type*) [Field K] : Properties.IsLocal (DualNumbers K) := by
  have : Nontrivial (DualNumbers K) := nontrivial_of_ne 0 1 fun h => by
    have := congrArg (constantCoeff K) h
    rw [map_zero, map_one] at this
    exact zero_ne_one this
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_cases hx : constantCoeff K x = 0
  · right
    refine isUnit_of_constantCoeff_ne_zero _ ?_
    rw [map_sub, map_one, hx, sub_zero]
    exact one_ne_zero
  · exact Or.inl (isUnit_of_constantCoeff_ne_zero x hx)

/-- The dual numbers are Frobenius over every field: the coefficient of `ε` is a linear form `φ`
for which `(a, b) ↦ φ(ab)` is nondegenerate. -/
theorem isFrobenius (K : Type*) [Field K] : Properties.IsFrobenius K (DualNumbers K) := by
  have : Module.Finite K (DualNumbers K) := Module.Finite.of_basis (DualNumbers.basis K)
  refine isFrobenius_of_left ((DualNumbers.basis K).coord 1) fun x hx => ?_
  have h1 := hx 1
  have hr := hx (AdjoinRoot.root (X ^ 2 : K[X]))
  rw [AdjoinRootTwo.eq_add_mul_root (hdeg K) (hcoeff K) x] at h1 hr ⊢
  set a := (monicQuotientBasis (X ^ 2 : K[X]) 2 (hdeg K) (hcoeff K)).repr x 0
  set b := (monicQuotientBasis (X ^ 2 : K[X]) 2 (hdeg K) (hcoeff K)).repr x 1
  have e : (AdjoinRoot.of (X ^ 2 : K[X]) a + AdjoinRoot.of (X ^ 2 : K[X]) b *
      AdjoinRoot.root (X ^ 2 : K[X])) * AdjoinRoot.root (X ^ 2 : K[X]) =
      AdjoinRoot.of (X ^ 2 : K[X]) 0 + AdjoinRoot.of (X ^ 2 : K[X]) a *
        AdjoinRoot.root (X ^ 2 : K[X]) := by
    rw [map_zero]
    linear_combination (AdjoinRoot.of (X ^ 2 : K[X]) b) * epsilon_mul_self K
  rw [mul_one, Module.Basis.coord_apply, DualNumbers.basis,
    (AdjoinRootTwo.repr_add_mul_root (hdeg K) (hcoeff K) a b).2] at h1
  rw [e, Module.Basis.coord_apply, DualNumbers.basis,
    (AdjoinRootTwo.repr_add_mul_root (hdeg K) (hcoeff K) 0 a).2] at hr
  rw [AdjoinRootTwo.add_mul_root_eq_zero (hdeg K) (hcoeff K)]
  exact ⟨hr, h1⟩

end DualNumbers

end Catalogue
